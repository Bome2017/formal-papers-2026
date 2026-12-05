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

public import Papers.arxiv_2605_19089.ConvexityAndReachability
public import Papers.arxiv_2605_19089.GoppDcAndSlater

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# RDDP for GOPP: Exact and Conservative DC KKT Convergence (`ε_q ≡ 0`) and COPP Optimality

Formalizes the exact-subproblem (`ε_q ≡ 0`, Remark at `document.tex:692-694`) specialization of
Section 4 (`subsec:GOPP_KKT`), Algorithm 2 (`alg:ardp_gopp`), Definitions `def:slater` and
`def:local_exactness`, and Theorem 3 (`thm:general_KKT`) of `arXiv:2605.19089v2` (`2026-10-30`)
under standard Lean axioms:

1. **Exact-reachable-set DC iteration (`IsExactDcSequence`, `ε_q ≡ 0`)**:
   `exists_exactDcSequence`, feasibility and cost monotonicity for `q ≥ 1` (and `q ≥ 0` from
   GOPP-feasible initialization), `eventually_mem_convexified_feasibleSet_of_refinedSlater`,
   `isMinOn_convexified_of_mapClusterPt_refinedSlater`, and KKT stationarity under refined Slater
   (`def:slater`), strong Slater, MFCQ, or LICQ (`thm_kkt_exact_*`).
2. **Conservative-reachable-set DC iteration (`IsConservativeDcSequence`, `ε_q ≡ 0`)**:
   `OppProgram.oneStepExactWithExtraStateCon` (`\widehat{\mathcal{B}}_{\text{e}k}`,
   `def:local_exactness`), `withExtraStateCon_feasibleSetJoint_inter_ball_eq_of_oneStep`,
   `HasLocalReachableExactness`, `exists_conservativeDcSequence`, local minimality on
   `Metric.ball zStar (δ / 2)`
   (`isLocalMinOn_convexified_of_mapClusterPt_conservative_refinedSlater`), and KKT convergence
   (`thm_kkt_approximate_*`).
3. **Global optimality for convex COPP (`cor_global_optimal_approximate_reachable_set*`)**:
   general `IsCOPP` optimality and `C^1` convex `GoppProgram` reduction (`document.tex:693`).
4. **Sharpness witness for the `q ≥ 1` monotonicity restriction**:
   `exists_gopp_infeasible_init_cost_increases_at_zero` witnesses why `eq:non_increasing_KKT`
   (`document.tex:684, 690`) restricts monotonicity to `q ≥ 1` under infeasible initialization.

## Source correspondence

`document.tex` (`arXiv:2605.19089v2`, `2026-10-30`):
- Section 4 (`subsec:GOPP_KKT`), Definitions `\label{def:slater}` & `\label{def:local_exactness}`
  (`eq:KKT_approximate_reachable_set_condition`), Theorem `\label{thm:general_KKT}`
  (`eq:non_increasing_KKT`), Remark (`ε_q ≡ 0` & convex case, lines 692–694), and proof (lines
  1165–1181).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Finset
open scoped Topology BigOperators

namespace Papers.arxiv_2605_19089

/-! ### Private Subsequence, Continuity & Slater Perturbation Helpers -/

section Helpers

variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*}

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
    P.totalCost x u ≤ P.totalCost x' u' :=
  ((P.isGlobalOptimalTrajectory_iff x u).1 h).2 x' u' hf

private lemma mapClusterPt_of_strictMono_tendsto {X : Type*} [TopologicalSpace X]
    {u : ℕ → X} {φ : ℕ → ℕ} {x : X} (hφ : StrictMono φ) (htend : Tendsto (u ∘ φ) atTop (𝓝 x)) :
    MapClusterPt x atTop u :=
  ((mapClusterPt_comp (φ := φ) (u := u)).1 htend.mapClusterPt).mono hφ.tendsto_atTop

private lemma exists_pos_strictMono_tendsto_of_mapClusterPt {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {u : ℕ → X} {x : X} (hacc : MapClusterPt x atTop u) :
    ∃ α : ℕ → ℕ, StrictMono α ∧ (∀ j, 1 ≤ α j) ∧ Tendsto (u ∘ α) atTop (𝓝 x) := by
  rcases hacc.tendsto_subseq with ⟨ψ, hψ, htend⟩
  exact ⟨fun j ↦ ψ (j + 1), hψ.comp (fun _ _ h ↦ Nat.add_lt_add_right h 1),
    fun j ↦ (Nat.succ_le_succ (Nat.zero_le j)).trans (hψ.id_le (j + 1)),
    htend.comp (tendsto_add_atTop_nat 1)⟩

private lemma tendsto_pred_of_strictMono {α : ℕ → ℕ} (hα : StrictMono α) :
    Tendsto (fun j ↦ α j - 1) atTop atTop :=
  tendsto_atTop_mono (fun j ↦ Nat.sub_le_sub_right (hα.id_le j) 1)
    (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h 1)
      fun b ↦ ⟨b + 1, by simp⟩)

private lemma tendsto_of_antitone_of_subseq_tendsto {c : ℕ → ℝ} {β : ℕ → ℕ} {L : ℝ}
    (hanti : Antitone c) (hβ : Tendsto β atTop atTop) (hsub : Tendsto (c ∘ β) atTop (𝓝 L)) :
    Tendsto c atTop (𝓝 L) := by
  have hlow : ∀ q, L ≤ c q := fun q ↦
    le_of_tendsto hsub ((hβ.eventually (eventually_ge_atTop q)).mono fun _ hj ↦ hanti hj)
  rw [Metric.tendsto_atTop] at hsub ⊢
  intro ε hε; obtain ⟨j₀, hj₀⟩ := hsub ε hε
  refine ⟨β j₀, fun q hq ↦ ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hlow q))]
  linarith [hanti hq, (abs_lt.1 (by simpa [Real.dist_eq] using hj₀ j₀ le_rfl)).2]

private lemma exists_mapClusterPt_of_isCompact {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {K : Set X} (hK : IsCompact K) {u : ℕ → X}
    (hu : ∀ q, u (q + 1) ∈ K) : ∃ z ∈ K, MapClusterPt z atTop u := by
  rcases hK.tendsto_subseq hu with ⟨z, hz, φ, hφ, htend⟩
  exact ⟨z, hz,
    mapClusterPt_of_strictMono_tendsto (fun _ _ h ↦ Nat.add_lt_add_right (hφ h) 1) htend⟩

private lemma mem_of_mapClusterPt_of_isClosed {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {K : Set X} (hK : IsClosed K) {u : ℕ → X}
    (hu : ∀ q ≥ 1, u q ∈ K) {z : X} (hacc : MapClusterPt z atTop u) : z ∈ K := by
  rcases exists_pos_strictMono_tendsto_of_mapClusterPt hacc with ⟨α, _, hpos, htend⟩
  exact hK.mem_of_tendsto htend (Filter.Eventually.of_forall fun j ↦ hu (α j) (hpos j))

private lemma continuous_convexified_obj_prod
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) :
    Continuous (fun p : JointTrajSpace d N × JointTrajSpace d N ↦
      (G.convexifiedNonlinearProgram p.2).obj p.1) := by
  simpa only [GoppProgram.convexifiedNonlinearProgram_obj] using G.continuous_convexifyAt_totalCost

private lemma continuous_toOppProgram_totalCost
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) :
    Continuous (fun z : JointTrajSpace d N ↦
      G.toOppProgram.totalCost (jointTrajState z) (jointTrajControl z)) := by
  rw [show (fun z ↦ G.toOppProgram.totalCost (jointTrajState z) (jointTrajControl z)) =
    fun z ↦ (G.convexifyAt (jointTrajState z) (jointTrajControl z)).totalCost
      (jointTrajState z) (jointTrajControl z) from funext fun _ ↦
        (G.totalCost_convexifyAt_self _ _).symm]
  exact G.continuous_convexifyAt_totalCost.comp (continuous_id.prodMk continuous_id)

private lemma continuous_oppProgram_totalCost {P : OppProgram d N ιf ιh}
    (hsm : HasSmoothCompactAssumptions P) :
    Continuous (fun z : JointTrajSpace d N ↦
      P.totalCost (jointTrajState z) (jointTrajControl z)) := by
  have heq : (fun z : JointTrajSpace d N ↦ P.totalCost (jointTrajState z) (jointTrajControl z)) =
      fun z ↦ (∑ k : Fin N, P.stageCost k (jointTrajStateCLM d N k.castSucc z)
        (jointTrajControlCLM d N k z)) +
        P.termCost (jointTrajStateCLM d N (Fin.last N) z) := by
    ext z; simp [OppProgram.totalCost_def]
  rw [heq]
  have hsum : Continuous (fun z : JointTrajSpace d N ↦
      ∑ k : Fin N, P.stageCost k (jointTrajStateCLM d N k.castSucc z)
        (jointTrajControlCLM d N k z)) := by
    classical
    refine Finset.induction_on Finset.univ (by simpa using continuous_const) fun k s hks ih ↦ ?_
    have hins : (fun z : JointTrajSpace d N ↦
        ∑ j ∈ insert k s, P.stageCost j (jointTrajStateCLM d N j.castSucc z)
          (jointTrajControlCLM d N j z)) =
        fun z ↦ P.stageCost k (jointTrajStateCLM d N k.castSucc z) (jointTrajControlCLM d N k z) +
          ∑ j ∈ s, P.stageCost j (jointTrajStateCLM d N j.castSucc z)
            (jointTrajControlCLM d N j z) := funext fun _ ↦ Finset.sum_insert hks
    rw [hins]
    exact ((continuous_iff_continuousAt.2 fun p ↦ (hsm.stageCost_locLip k p).continuousAt).comp
      ((jointTrajStateCLM d N k.castSucc).continuous.prodMk
        (jointTrajControlCLM d N k).continuous)).add ih
  exact hsum.add ((continuous_iff_continuousAt.2
    fun x ↦ (hsm.termCost_locLip x).continuousAt).comp
      (jointTrajStateCLM d N (Fin.last N)).continuous)

private lemma convexOn_oppProgram_totalCost {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) :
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

private lemma tendsto_convex_segment_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w zHat : E) : Tendsto (fun t : ℝ ↦ (1 - t) • w + t • zHat) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) • w + t • zHat) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

private lemma exists_totalCost_tendsto_of_succ_le
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hG : IsGOPP G) (hfeas : ∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q))
    (hle : ∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q)) :
    ∃ L : ℝ, Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)))
      atTop (𝓝 L) := by
  let c : ℕ → ℝ := fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1))
  refine ⟨⨅ q, c q, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun q ↦ hle (q + 1) (by omega))
    ⟨G.toOppProgram.optimalValue, ?_⟩⟩
  rintro _ ⟨q, rfl⟩
  exact optimalValue_le_totalCost (isGOPP_iff.1 hG) (hfeas (q + 1) (by omega))

private lemma toNonlinearProgram_isFeasible_of_mapClusterPt
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hfeas : ∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q))
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) :
    G.toNonlinearProgram.IsFeasible zStar := by
  have hz_mem := mem_of_mapClusterPt_of_isClosed
    (isCompact_feasibleSetJoint (isGOPP_iff.1 hG)).isClosed
    (fun q hq ↦ by
      rw [OppProgram.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq]
      exact hfeas q hq) hacc
  exact (G.toNonlinearProgram_isFeasible_iff zStar).2
    ((G.toOppProgram.mem_feasibleSetJoint_iff).1 hz_mem)

private lemma exists_cluster_pair_obj_eq
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    {zStar : JointTrajSpace d N}
    (hG : IsGOPP G)
    (hfeas : ∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q))
    (hstep_le : ∀ q ≥ 1,
      (G.convexifyAt (xSeq q) (uSeq q)).totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
        G.toOppProgram.totalCost (xSeq q) (uSeq q))
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) :
    zStar ∈ G.toOppProgram.feasibleSetJoint ∧
      ∃ (zNext : JointTrajSpace d N) (r : ℕ → ℕ),
        StrictMono r ∧ (∀ j, 1 ≤ r j) ∧
        Tendsto (fun j ↦ jointTrajMk (xSeq (r j)) (uSeq (r j))) atTop (𝓝 zStar) ∧
        Tendsto (fun j ↦ jointTrajMk (xSeq (r j + 1)) (uSeq (r j + 1))) atTop (𝓝 zNext) ∧
        (G.convexifiedNonlinearProgram zStar).obj zNext =
          (G.convexifiedNonlinearProgram zStar).obj zStar := by
  let zSeq : ℕ → JointTrajSpace d N := fun q ↦ jointTrajMk (xSeq q) (uSeq q)
  have hz_mem : ∀ q ≥ 1, zSeq q ∈ G.toOppProgram.feasibleSetJoint := fun q hq ↦ by
    rw [OppProgram.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq]
    exact hfeas q hq
  have hcpt : IsCompact G.toOppProgram.feasibleSetJoint :=
    isCompact_feasibleSetJoint (isGOPP_iff.1 hG)
  have hzStar_mem := mem_of_mapClusterPt_of_isClosed hcpt.isClosed hz_mem hacc
  rcases exists_pos_strictMono_tendsto_of_mapClusterPt hacc with ⟨α, hα, hα_pos, hα_tend⟩
  rcases hcpt.tendsto_subseq (fun j ↦ hz_mem (α j + 1) (by omega)) with
    ⟨zNext, _, ψ, hψ, hψ_tend⟩
  let r : ℕ → ℕ := α ∘ ψ
  have hr_mono : StrictMono r := hα.comp hψ
  have hr_pos : ∀ j, 1 ≤ r j := fun j ↦ hα_pos (ψ j)
  have hr_tend : Tendsto (fun j ↦ zSeq (r j)) atTop (𝓝 zStar) := hα_tend.comp hψ.tendsto_atTop
  let c : ℕ → ℝ := fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1))
  have hc_anti : Antitone c := antitone_nat_of_succ_le fun q ↦
    (G.totalCost_toOppProgram_le_convexifyAt _ _ _ _).trans (hstep_le (q + 1) (by omega))
  let L : ℝ := G.toOppProgram.totalCost (jointTrajState zStar) (jointTrajControl zStar)
  have hc_sub : Tendsto (c ∘ fun j ↦ r j - 1) atTop (𝓝 L) :=
    (((continuous_toOppProgram_totalCost G).tendsto zStar).comp hr_tend).congr fun j ↦ by
      simp only [Function.comp_apply, c, Nat.sub_add_cancel (hr_pos j), zSeq,
        jointTrajState_mk_eq, jointTrajControl_mk_eq]
  have hc_r_tend : Tendsto (fun j ↦ c (r j)) atTop (𝓝 L) :=
    (tendsto_of_antitone_of_subseq_tendsto hc_anti (tendsto_pred_of_strictMono hr_mono) hc_sub).comp
      hr_mono.tendsto_atTop
  have hmid_tend : Tendsto (fun j ↦
      (G.convexifyAt (xSeq (r j)) (uSeq (r j))).totalCost (xSeq (r j + 1)) (uSeq (r j + 1)))
      atTop (𝓝 ((G.convexifiedNonlinearProgram zStar).obj zNext)) :=
    (((continuous_convexified_obj_prod G).tendsto (zNext, zStar)).comp
      (hψ_tend.prodMk_nhds hr_tend)).congr fun j ↦ by
      simp only [Function.comp_apply, GoppProgram.convexifiedNonlinearProgram_obj, zSeq, r,
        jointTrajState_mk_eq, jointTrajControl_mk_eq]
  have hle1 : L ≤ (G.convexifiedNonlinearProgram zStar).obj zNext :=
    le_of_tendsto_of_tendsto hc_r_tend hmid_tend
      (Filter.Eventually.of_forall fun j ↦ G.totalCost_toOppProgram_le_convexifyAt _ _ _ _)
  have hle2 : (G.convexifiedNonlinearProgram zStar).obj zNext ≤ L :=
    le_of_tendsto_of_tendsto hmid_tend hc_sub (Filter.Eventually.of_forall fun j ↦ by
      simpa [Function.comp_apply, c, Nat.sub_add_cancel (hr_pos j)] using hstep_le (r j) (hr_pos j))
  have hL : (G.convexifiedNonlinearProgram zStar).obj zStar = L := by
    simp [GoppProgram.convexifiedNonlinearProgram_obj, GoppProgram.totalCost_convexifyAt_self, L]
  exact ⟨hzStar_mem, zNext, r, hr_mono, hr_pos, hr_tend, hψ_tend, by linarith⟩

private lemma convexified_obj_le_of_eventually_le
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {zSeq zNextSeq : ℕ → JointTrajSpace d N} {zStar zNext wt : JointTrajSpace d N}
    (hr_tend : Tendsto zSeq atTop (𝓝 zStar))
    (hr_next_tend : Tendsto zNextSeq atTop (𝓝 zNext))
    (hobj_eq : (G.convexifiedNonlinearProgram zStar).obj zNext =
      (G.convexifiedNonlinearProgram zStar).obj zStar)
    (hle : ∀ᶠ j in atTop,
      (G.convexifiedNonlinearProgram (zSeq j)).obj (zNextSeq j) ≤
        (G.convexifiedNonlinearProgram (zSeq j)).obj wt) :
    (G.convexifiedNonlinearProgram zStar).obj zStar ≤
      (G.convexifiedNonlinearProgram zStar).obj wt := by
  rw [← hobj_eq]
  exact le_of_tendsto_of_tendsto
    (((continuous_convexified_obj_prod G).tendsto (zNext, zStar)).comp
      (hr_next_tend.prodMk_nhds hr_tend))
    (((continuous_convexified_obj_prod G).tendsto (wt, zStar)).comp
      (tendsto_const_nhds.prodMk_nhds hr_tend)) hle

end Helpers

/-- Under the refined Slater condition at `zStar` (`def:slater`, `document.tex:659-661`), if
`zSeq → zStar`, `w` is feasible in `G.convexifiedNonlinearProgram zStar`, and `t ∈ (0, 1)`, then
`(1 - t) • w + t • zHat` is eventually feasible in `G.convexifiedNonlinearProgram (zSeq j)`. -/
theorem eventually_mem_convexified_feasibleSet_of_refinedSlater
    {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*}
    [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)] [Finite ιX0Ineq] [Finite ιXfIneq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {zSeq : ℕ → JointTrajSpace d N} {zStar zHat w : JointTrajSpace d N}
    (htend : Tendsto zSeq atTop (𝓝 zStar))
    (hzHat_feas : (G.convexifiedNonlinearProgram zStar).IsFeasible zHat)
    (hzHat_strict : ∀ j, ¬ G.IsRefIndepAffineIneq j →
      0 < (G.convexifiedNonlinearProgram zStar).ineqCon j zHat)
    (hw : w ∈ (G.convexifiedNonlinearProgram zStar).feasibleSet)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ᶠ j in atTop,
      ((1 - t) • w + t • zHat) ∈ (G.convexifiedNonlinearProgram (zSeq j)).feasibleSet := by
  have hw_f := (Optimization.NonlinearProgram.isFeasible_iff _ _).1
    ((Optimization.NonlinearProgram.mem_feasibleSet_iff _).1 hw)
  let wt : JointTrajSpace d N := (1 - t) • w + t • zHat
  have heq : ∀ zRef i, (G.convexifiedNonlinearProgram zRef).eqCon i wt = 0 := fun zRef i ↦ by
    have h1 : G.eqConCLM i w + G.eqConConst i = 0 := by
      simpa [GoppProgram.convexifiedNonlinearProgram_eqCon,
        G.toNonlinearProgram_eqCon_eq_affine] using hw_f.1 i
    have h2 : G.eqConCLM i zHat + G.eqConConst i = 0 := by
      simpa [GoppProgram.convexifiedNonlinearProgram_eqCon,
        G.toNonlinearProgram_eqCon_eq_affine] using hzHat_feas.1 i
    simp only [GoppProgram.convexifiedNonlinearProgram_eqCon,
      G.toNonlinearProgram_eqCon_eq_affine, wt, map_add, map_smul, smul_eq_mul]
    calc (1 - t) * G.eqConCLM i w + t * G.eqConCLM i zHat + G.eqConConst i
        = (1 - t) * (G.eqConCLM i w + G.eqConConst i) +
            t * (G.eqConCLM i zHat + G.eqConConst i) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hineq : ∀ idx, ∀ᶠ j in atTop,
      0 ≤ (G.convexifiedNonlinearProgram (zSeq j)).ineqCon idx wt := fun idx ↦ by
    by_cases haff : G.IsRefIndepAffineIneq idx
    · rcases (G.isRefIndepAffineIneq_iff idx).1 haff with ⟨L, c, hLc⟩
      refine Filter.Eventually.of_forall fun j ↦ ?_
      rw [hLc (zSeq j) wt, show L wt + c = (1 - t) * (L w + c) + t * (L zHat + c) by
        simp only [wt, map_add, map_smul, smul_eq_mul]; ring]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 ht1.le) (by simpa [hLc zStar w] using hw_f.2 idx))
        (mul_nonneg ht0.le (by simpa [hLc zStar zHat] using hzHat_feas.2 idx))
    · have hcc := (G.concaveOn_convexifiedNonlinearProgram_ineqCon zStar idx).2
        (mem_univ w) (mem_univ zHat) (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hcc
      have hstrict : 0 < (G.convexifiedNonlinearProgram zStar).ineqCon idx wt :=
        lt_of_lt_of_le (add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.2 ht1.le) (hw_f.2 idx))
          (mul_pos ht0 (hzHat_strict idx haff))) hcc
      have hlim := ((G.continuous_convexifiedNonlinearProgram_ineqCon idx).tendsto (wt, zStar)).comp
        (tendsto_const_nhds.prodMk_nhds htend)
      exact (hlim.eventually (Ioi_mem_nhds hstrict)).mono fun _ hj ↦ hj.le
  filter_upwards [Filter.eventually_all.2 hineq] with j hj
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff]
  exact ⟨heq (zSeq j), hj⟩

/-! ### 1. Exact-Reachable-Set DC Sequence (Algorithm 2 & Theorem 3) -/

section ExactDc

variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*}

/-- Exact-reachable-set DC iterate sequence: for every iteration `q`, `(xSeq (q + 1), uSeq (q + 1))`
is a globally optimal trajectory of the convexified subproblem `G.convexifyAt (xSeq q) (uSeq q)`. -/
def IsExactDcSequence (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) : Prop :=
  ∀ q : ℕ, (G.convexifyAt (xSeq q) (uSeq q)).IsGlobalOptimalTrajectory
    (xSeq (q + 1)) (uSeq (q + 1))

theorem isExactDcSequence_def (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) :
    IsExactDcSequence G xSeq uSeq =
      (∀ q : ℕ, (G.convexifyAt (xSeq q) (uSeq q)).IsGlobalOptimalTrajectory
        (xSeq (q + 1)) (uSeq (q + 1))) := by rfl

@[simp, grind =] theorem isExactDcSequence_iff
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ} :
    IsExactDcSequence G xSeq uSeq ↔
      ∀ q : ℕ, (G.convexifyAt (xSeq q) (uSeq q)).IsGlobalOptimalTrajectory
        (xSeq (q + 1)) (uSeq (q + 1)) := Iff.rfl

/-- Well-posedness of exact-reachable-set DC iteration: if `G` is a GOPP instance and the initial
convexified subproblem at `(x0, u0)` is feasible, then an infinite exact DC sequence starting at
`(x0, u0)` exists. -/
theorem exists_exactDcSequence {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u0 : Fin N → ℝ}
    (hG : IsGOPP G) (hfeas0 : ∃ x u, (G.convexifyAt x0 u0).IsFeasibleTrajectory x u) :
    ∃ (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ),
      xSeq 0 = x0 ∧ uSeq 0 = u0 ∧ IsExactDcSequence G xSeq uSeq := by
  let State := { p : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) //
    ∃ x u, (G.convexifyAt p.1 p.2).IsFeasibleTrajectory x u }
  have step : ∀ s : State,
      { s' : State // (G.convexifyAt s.1.1 s.1.2).IsGlobalOptimalTrajectory s'.1.1 s'.1.2 } :=
    fun s ↦ by
      let hopt := exists_isGlobalOptimalTrajectory (G.isCOPP_convexifyAt hG s.2)
      let x' := hopt.choose; let u' := hopt.choose_spec.choose
      have hu' := hopt.choose_spec.choose_spec.1
      have hfeasG := G.isFeasibleTrajectory_toOppProgram_of_convexifyAt
        (isFeasible_of_isGlobalOptimal hu')
      exact ⟨⟨(x', u'), ⟨x', u', (G.isFeasibleTrajectory_convexifyAt_self_iff x' u').2 hfeasG⟩⟩,
        hu'⟩
  let seq : ℕ → State := Nat.rec ⟨(x0, u0), hfeas0⟩ (fun _ s ↦ (step s).1)
  exact ⟨fun q ↦ (seq q).1.1, fun q ↦ (seq q).1.2, rfl, rfl, fun q ↦ (step (seq q)).2⟩

variable {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
  {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}

/-- Every iterate `(xSeq q, uSeq q)` with `q ≥ 1` of an exact DC sequence is feasible for
`G.toOppProgram`. -/
theorem thm_kkt_exact_feasible (hseq : IsExactDcSequence G xSeq uSeq) {q : ℕ} (hq : 1 ≤ q) :
    G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q) := by
  rw [← Nat.sub_add_cancel hq]
  exact G.isFeasibleTrajectory_toOppProgram_of_convexifyAt
    (isFeasible_of_isGlobalOptimal (hseq (q - 1)))

/-- Real-cost monotonicity along an exact DC sequence for all `q ≥ 1`. -/
theorem thm_kkt_exact_cost_le_succ (hseq : IsExactDcSequence G xSeq uSeq) {q : ℕ} (hq : 1 ≤ q) :
    G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q) :=
  (G.totalCost_toOppProgram_le_convexifyAt _ _ _ _).trans
    ((totalCost_le_of_isGlobalOptimal (hseq q)
      ((G.isFeasibleTrajectory_convexifyAt_self_iff _ _).2
        (thm_kkt_exact_feasible hseq hq))).trans_eq (G.totalCost_convexifyAt_self _ _))

/-- Real-cost monotonicity for all `q ≥ 0` when the initial reference `(xSeq 0, uSeq 0)` is
feasible for `G.toOppProgram`. -/
theorem thm_kkt_exact_cost_antitone_of_init_feasible (hseq : IsExactDcSequence G xSeq uSeq)
    (hinit : G.toOppProgram.IsFeasibleTrajectory (xSeq 0) (uSeq 0)) :
    Antitone (fun q ↦ G.toOppProgram.totalCost (xSeq q) (uSeq q)) := by
  refine antitone_nat_of_succ_le fun q ↦ ?_
  rcases q with _ | q
  · exact (G.totalCost_toOppProgram_le_convexifyAt _ _ _ _).trans
      ((totalCost_le_of_isGlobalOptimal (hseq 0)
        ((G.isFeasibleTrajectory_convexifyAt_self_iff _ _).2 hinit)).trans_eq
        (G.totalCost_convexifyAt_self _ _))
  · exact thm_kkt_exact_cost_le_succ hseq (Nat.succ_le_succ (Nat.zero_le q))

/-- Convergence of the real objective values along an exact DC sequence. -/
theorem thm_kkt_exact_cost_tendsto (hG : IsGOPP G) (hseq : IsExactDcSequence G xSeq uSeq) :
    ∃ L : ℝ, Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)))
      atTop (𝓝 L) :=
  exists_totalCost_tendsto_of_succ_le hG
    (fun _ hq ↦ thm_kkt_exact_feasible hseq hq) (fun _ hq ↦ thm_kkt_exact_cost_le_succ hseq hq)

/-- Existence of a feasible accumulation point for an exact DC sequence under compactness. -/
theorem thm_kkt_exact_exists_clusterPt (hG : IsGOPP G) (hseq : IsExactDcSequence G xSeq uSeq) :
    ∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
      MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) :=
  exists_mapClusterPt_of_isCompact (isCompact_feasibleSetJoint (isGOPP_iff.1 hG)) fun q ↦ by
    rw [OppProgram.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq]
    exact thm_kkt_exact_feasible hseq (Nat.succ_le_succ (Nat.zero_le q))

/-- Global minimality of an accumulation point `zStar` of an exact DC sequence for
`G.convexifiedNonlinearProgram zStar` under the refined Slater condition (`def:slater`). -/
theorem isMinOn_convexified_of_mapClusterPt_refinedSlater
    [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)] [Finite ιX0Ineq] [Finite ιXfIneq]
    {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsExactDcSequence G xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasRefinedConvexifiedSlaterAt zStar) :
    zStar ∈ (G.convexifiedNonlinearProgram zStar).feasibleSet ∧
      IsMinOn (G.convexifiedNonlinearProgram zStar).obj
        (G.convexifiedNonlinearProgram zStar).feasibleSet zStar := by
  have hstep_le : ∀ q ≥ 1,
      (G.convexifyAt (xSeq q) (uSeq q)).totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
        G.toOppProgram.totalCost (xSeq q) (uSeq q) := fun q hq ↦ by
    simpa [GoppProgram.totalCost_convexifyAt_self] using totalCost_le_of_isGlobalOptimal (hseq q)
      ((G.isFeasibleTrajectory_convexifyAt_self_iff _ _).2 (thm_kkt_exact_feasible hseq hq))
  rcases exists_cluster_pair_obj_eq hG (fun q hq ↦ thm_kkt_exact_feasible hseq hq) hstep_le hacc
    with ⟨hzStar_mem, zNext, r, _, _, hr_tend, hr_next_tend, hobj_eq⟩
  have hzStar_feas : zStar ∈ (G.convexifiedNonlinearProgram zStar).feasibleSet := by
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      G.convexifiedNonlinearProgram_isFeasible_iff, G.isFeasibleTrajectory_convexifyAt_self_iff]
    exact (G.toOppProgram.mem_feasibleSetJoint_iff).1 hzStar_mem
  refine ⟨hzStar_feas, fun w hw ↦ ?_⟩
  rcases (G.hasRefinedConvexifiedSlaterAt_iff zStar).1 hslater with
    ⟨zHat, hzHat_feas, hzHat_strict⟩
  refine ge_of_tendsto ((((continuous_convexified_obj_prod G).comp
    (continuous_id.prodMk continuous_const)).tendsto w).comp (tendsto_convex_segment_right w zHat))
    ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  refine convexified_obj_le_of_eventually_le hr_tend hr_next_tend hobj_eq ?_
  filter_upwards [eventually_mem_convexified_feasibleSet_of_refinedSlater
    hr_tend hzHat_feas hzHat_strict hw ht0 ht1] with j hj
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    G.convexifiedNonlinearProgram_isFeasible_iff,
    jointTrajState_mk_eq, jointTrajControl_mk_eq] at hj
  simpa only [GoppProgram.convexifiedNonlinearProgram_obj, id_eq, jointTrajState_mk_eq,
    jointTrajControl_mk_eq] using totalCost_le_of_isGlobalOptimal (hseq (r j)) hj

/-- Global minimality under strong Slater's condition for an exact DC sequence. -/
theorem isMinOn_convexified_of_mapClusterPt_slater
    [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)] [Finite ιX0Ineq] [Finite ιXfIneq]
    {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsExactDcSequence G xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasConvexifiedSlaterAt zStar) :
    zStar ∈ (G.convexifiedNonlinearProgram zStar).feasibleSet ∧
      IsMinOn (G.convexifiedNonlinearProgram zStar).obj
        (G.convexifiedNonlinearProgram zStar).feasibleSet zStar :=
  isMinOn_convexified_of_mapClusterPt_refinedSlater
    hG hseq hacc hslater.hasRefinedConvexifiedSlaterAt

section ExactKKT

variable [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
  [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]

/-- KKT convergence for exact-reachable-set DC iteration under `def:slater`. -/
theorem thm_kkt_exact_isKKTPoint_of_hasRefinedConvexifiedSlaterAt {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsExactDcSequence G xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasRefinedConvexifiedSlaterAt zStar) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint zStar μ lam := by
  rcases isMinOn_convexified_of_mapClusterPt_refinedSlater hG hseq hacc hslater with ⟨hmem, hmin⟩
  have hfeas : G.toNonlinearProgram.IsFeasible zStar :=
    (Optimization.NonlinearProgram.mem_feasibleSet_iff _).1
      (G.convexifiedNonlinearProgram_feasibleSet_subset zStar hmem)
  exact G.exists_isKKTPoint_of_isLocalMinOn_convexified_refinedSlater
    hfeas hslater hmin.isLocalMinOn

/-- KKT convergence for exact-reachable-set DC iteration under strong Slater. -/
theorem thm_kkt_exact_isKKTPoint_of_hasConvexifiedSlaterAt {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsExactDcSequence G xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasConvexifiedSlaterAt zStar) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint zStar μ lam :=
  thm_kkt_exact_isKKTPoint_of_hasRefinedConvexifiedSlaterAt
    hG hseq hacc hslater.hasRefinedConvexifiedSlaterAt

/-- KKT convergence for exact-reachable-set DC iteration under MFCQ at `zStar`. -/
theorem thm_kkt_exact_isKKTPoint_of_hasMFCQ {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsExactDcSequence G xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hmfcq : G.toNonlinearProgram.HasMFCQ zStar) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint zStar μ lam :=
  thm_kkt_exact_isKKTPoint_of_hasConvexifiedSlaterAt hG hseq hacc
    (G.hasConvexifiedSlaterAt_of_hasMFCQ
      (toNonlinearProgram_isFeasible_of_mapClusterPt
        hG (fun _ hq ↦ thm_kkt_exact_feasible hseq hq) hacc) hmfcq)

/-- KKT convergence for exact-reachable-set DC iteration under LICQ at `zStar`. -/
theorem thm_kkt_exact_isKKTPoint_of_hasLICQ {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsExactDcSequence G xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hlicq : G.toNonlinearProgram.HasLICQ zStar) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint zStar μ lam :=
  thm_kkt_exact_isKKTPoint_of_hasMFCQ hG hseq hacc hlicq.hasMFCQ

/-- Bundled KKT convergence for exact-reachable-set DC iteration (`ε_q ≡ 0`) under refined Slater
(`def:slater`), MFCQ, or LICQ. -/
theorem thm_kkt_exact_reachable_set_refinedSlater (hG : IsGOPP G)
    (hseq : IsExactDcSequence G xSeq uSeq) :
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
        G.toNonlinearProgram.IsKKTPoint zStar μ lam) :=
  ⟨fun _ hq ↦ thm_kkt_exact_feasible hseq hq,
   fun _ hq ↦ thm_kkt_exact_cost_le_succ hseq hq,
   thm_kkt_exact_cost_tendsto hG hseq,
   thm_kkt_exact_exists_clusterPt hG hseq,
   fun _ hacc hcq ↦ by
     rcases hcq with hslater | hmfcq | hlicq
     · exact thm_kkt_exact_isKKTPoint_of_hasRefinedConvexifiedSlaterAt hG hseq hacc hslater
     · exact thm_kkt_exact_isKKTPoint_of_hasMFCQ hG hseq hacc hmfcq
     · exact thm_kkt_exact_isKKTPoint_of_hasLICQ hG hseq hacc hlicq⟩

/-- Bundled KKT convergence for exact-reachable-set DC iteration under strong Slater. -/
theorem thm_kkt_exact_reachable_set (hG : IsGOPP G) (hseq : IsExactDcSequence G xSeq uSeq) :
    (∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q)) ∧
    (∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q)) ∧
    (∃ L : ℝ, Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)))
      atTop (𝓝 L)) ∧
    (∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
      MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) ∧
    (∀ zStar, MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) →
      (G.HasConvexifiedSlaterAt zStar ∨ G.toNonlinearProgram.HasMFCQ zStar ∨
        G.toNonlinearProgram.HasLICQ zStar) →
      ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
        G.toNonlinearProgram.IsKKTPoint zStar μ lam) := by
  rcases thm_kkt_exact_reachable_set_refinedSlater hG hseq with ⟨hf, hc, ht, hcl, hkkt⟩
  exact ⟨hf, hc, ht, hcl,
    fun z hacc hcq ↦ hkkt z hacc (hcq.imp_left (·.hasRefinedConvexifiedSlaterAt))⟩

end ExactKKT

end ExactDc

/-! ### 2. Conservative-Reachable-Set DC Sequence (Eq. 21 & Theorem 4) -/

section ConservativeDc

variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*} {ιr : ℕ → Fin N → Type*}

/-- Conservative-reachable-set DC iterate sequence: for every iteration `q`,
`(xSeq (q + 1), uSeq (q + 1))` is a globally optimal trajectory of the conservative convexified
subproblem `G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)`. -/
def IsConservativeDcSequence (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) : Prop :=
  ∀ q : ℕ, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsGlobalOptimalTrajectory
    (xSeq (q + 1)) (uSeq (q + 1))

theorem isConservativeDcSequence_def (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) :
    IsConservativeDcSequence G rCon xSeq uSeq =
      (∀ q : ℕ, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsGlobalOptimalTrajectory
        (xSeq (q + 1)) (uSeq (q + 1))) := by rfl

@[simp, grind =] theorem isConservativeDcSequence_iff
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ} :
    IsConservativeDcSequence G rCon xSeq uSeq ↔
      ∀ q : ℕ, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsGlobalOptimalTrajectory
        (xSeq (q + 1)) (uSeq (q + 1)) := Iff.rfl

/-- Uniform local exactness of conservative backward reachable sets along a DC iterate sequence:
there exists `δ > 0` independent of `q` such that for all `q ≥ 1` and every stage `k`, the
conservative and exact backward reachable sets coincide inside `Metric.ball (xSeq q k) δ`. -/
def HasLocalReachableExactness (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) : Prop :=
  ∃ δ > 0, ∀ q ≥ 1, ∀ k : Fin (N + 1),
    (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).backwardReachableSet k ∩
      Metric.ball (xSeq q k) δ =
      (G.convexifyAt (xSeq q) (uSeq q)).backwardReachableSet k ∩ Metric.ball (xSeq q k) δ

theorem hasLocalReachableExactness_def (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) :
    HasLocalReachableExactness G rCon xSeq uSeq = (∃ δ > 0, ∀ q ≥ 1, ∀ k : Fin (N + 1),
      (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).backwardReachableSet k ∩
        Metric.ball (xSeq q k) δ =
        (G.convexifyAt (xSeq q) (uSeq q)).backwardReachableSet k ∩ Metric.ball (xSeq q k) δ) := by
  rfl

@[simp, grind =] theorem hasLocalReachableExactness_iff
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ} :
    HasLocalReachableExactness G rCon xSeq uSeq ↔ ∃ δ > 0, ∀ q ≥ 1, ∀ k : Fin (N + 1),
      (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).backwardReachableSet k ∩
        Metric.ball (xSeq q k) δ =
        (G.convexifyAt (xSeq q) (uSeq q)).backwardReachableSet k ∩ Metric.ball (xSeq q k) δ :=
  Iff.rfl

/-- One-step exact backward reachable set (`\widehat{\mathcal{B}}_{\text{e}k}`,
`def:local_exactness`, `document.tex:664-668`) relative to `P.withExtraStateCon rCon`: states
satisfying stage-`k` constraints of `P` from which some admissible control steers into
`(P.withExtraStateCon rCon).backwardReachableSet k.succ`. -/
def OppProgram.oneStepExactWithExtraStateCon {ιr₀ : Fin N → Type*} (P : OppProgram d N ιf ιh)
    (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ) (k : Fin N) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x | (∀ i : ιf k, P.stateCon k x i ≤ 0) ∧
    ∃ u : ℝ, (∀ j : ιh k, P.mixCon k x u j ≤ 0) ∧
      P.dynMat k x + u • P.dynVec k ∈ (P.withExtraStateCon rCon).backwardReachableSet k.succ }

theorem OppProgram.oneStepExactWithExtraStateCon_def {ιr₀ : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ)
    (k : Fin N) :
    P.oneStepExactWithExtraStateCon rCon k =
      { x | (∀ i : ιf k, P.stateCon k x i ≤ 0) ∧ ∃ u : ℝ, (∀ j : ιh k, P.mixCon k x u j ≤ 0) ∧
        P.dynMat k x +
          u • P.dynVec k ∈ (P.withExtraStateCon rCon).backwardReachableSet k.succ } := by
  rfl

@[simp, grind =] theorem OppProgram.mem_oneStepExactWithExtraStateCon_iff {ιr₀ : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ)
    {k : Fin N} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.oneStepExactWithExtraStateCon rCon k ↔
      (∀ i : ιf k, P.stateCon k x i ≤ 0) ∧ ∃ u : ℝ, (∀ j : ιh k, P.mixCon k x u j ≤ 0) ∧
        P.dynMat k x + u • P.dynVec k ∈ (P.withExtraStateCon rCon).backwardReachableSet k.succ := by
  exact Iff.rfl

/-- Every state in `(P.withExtraStateCon rCon).backwardReachableSet k.castSucc` belongs to
`P.oneStepExactWithExtraStateCon rCon k`. -/
theorem OppProgram.withExtraStateCon_backwardReachableSet_subset_oneStepExact
    {ιr₀ : Fin N → Type*} (P : OppProgram d N ιf ιh)
    (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ) (k : Fin N) :
    (P.withExtraStateCon rCon).backwardReachableSet k.castSucc ⊆
      P.oneStepExactWithExtraStateCon rCon k := by
  intro x hx
  rcases ((P.withExtraStateCon rCon).mem_backwardReachableSet_castSucc_iff k x).1 hx with
    ⟨hstate, u, hadm⟩
  rw [OppProgram.mem_admissibleControlSet_iff, OppProgram.withExtraStateCon_mixCon,
    OppProgram.withExtraStateCon_dynMat, OppProgram.withExtraStateCon_dynVec] at hadm
  exact ⟨fun i ↦ by simpa only [OppProgram.withExtraStateCon_stateCon_inl] using hstate (Sum.inl i),
    u, hadm⟩

/-- Equivalence between the one-step local exactness equality
(`eq:KKT_approximate_reachable_set_condition`, `document.tex:671`) and its nontrivial inclusion. -/
theorem OppProgram.withExtraStateCon_backwardReachableSet_inter_ball_eq_oneStep_iff
    {ιr₀ : Fin N → Type*} (P : OppProgram d N ιf ιh)
    (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ)
    (k : Fin N) (xRef : EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    (P.withExtraStateCon rCon).backwardReachableSet k.castSucc ∩ Metric.ball xRef δ =
        P.oneStepExactWithExtraStateCon rCon k ∩ Metric.ball xRef δ ↔
      P.oneStepExactWithExtraStateCon rCon k ∩ Metric.ball xRef δ ⊆
        (P.withExtraStateCon rCon).backwardReachableSet k.castSucc :=
  ⟨fun h _ hx ↦ (h ▸ hx).1, fun h ↦ Subset.antisymm (inter_subset_inter_left _
    (P.withExtraStateCon_backwardReachableSet_subset_oneStepExact rCon k))
    (subset_inter h inter_subset_right)⟩

/-- Trajectory-level local exactness from the one-step local exactness condition
(`def:local_exactness`, `document.tex:664-672`): backward induction from `N` to `0` shows that
every `P`-feasible trajectory inside `Metric.ball zRef δ` satisfies `rCon` at every stage. -/
theorem withExtraStateCon_feasibleSetJoint_inter_ball_eq_of_oneStep {ιr₀ : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ)
    (zRef : JointTrajSpace d N) (δ : ℝ)
    (hloc : ∀ k : Fin N,
      P.oneStepExactWithExtraStateCon rCon k ∩ Metric.ball (jointTrajState zRef k.castSucc) δ ⊆
        (P.withExtraStateCon rCon).backwardReachableSet k.castSucc) :
    (P.withExtraStateCon rCon).feasibleSetJoint ∩ Metric.ball zRef δ =
      P.feasibleSetJoint ∩ Metric.ball zRef δ := by
  ext z
  simp only [mem_inter_iff, OppProgram.mem_feasibleSetJoint_iff,
    P.isFeasibleTrajectory_withExtraStateCon_iff rCon]
  refine ⟨fun ⟨⟨hP, _⟩, hball⟩ ↦ ⟨hP, hball⟩, fun ⟨hP, hball⟩ ↦ ⟨⟨hP, ?_⟩, hball⟩⟩
  have hdist : ∀ m : Fin (N + 1),
      jointTrajState z m ∈ Metric.ball (jointTrajState zRef m) δ := fun m ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
    exact (norm_jointTrajState_sub_le z zRef m).trans_lt hball
  rcases (P.isFeasibleTrajectory_iff _ _).1 hP with ⟨hdyn, hstate, hmix, _, hterm⟩
  have hreach : ∀ n : ℕ, ∀ hk : n ≤ N, jointTrajState z ⟨N - n, by omega⟩ ∈
      (P.withExtraStateCon rCon).backwardReachableSet ⟨N - n, by omega⟩ := by
    intro n; induction n with
    | zero =>
      intro _
      rw [show (⟨N - 0, by omega⟩ : Fin (N + 1)) = Fin.last N from by ext; simp [Fin.last],
        OppProgram.backwardReachableSet_last, OppProgram.withExtraStateCon_termSet]
      exact hterm
    | succ n ih =>
      intro hn; let k : Fin N := ⟨N - (n + 1), by omega⟩
      have hcast : k.castSucc = ⟨N - (n + 1), by omega⟩ := by ext; rfl
      have hsucc : k.succ = ⟨N - n, by omega⟩ := by ext; simp [k]; omega
      have hone : jointTrajState z k.castSucc ∈ P.oneStepExactWithExtraStateCon rCon k := by
        rw [OppProgram.mem_oneStepExactWithExtraStateCon_iff]
        refine ⟨hstate k, jointTrajControl z k, hmix k, ?_⟩
        rw [← hdyn k]; simpa only [hsucc] using ih (by omega)
      simpa only [hcast] using hloc k ⟨hone, hdist k.castSucc⟩
  intro k i
  have hfin : (⟨N - (N - k.1), by omega⟩ : Fin (N + 1)) = k.castSucc := by ext; simp; omega
  have hst := ((P.withExtraStateCon rCon).mem_backwardReachableSet_castSucc_iff k _).1
    (by simpa only [hfin] using hreach (N - k.1) (Nat.sub_le N k.1))
  simpa only [OppProgram.withExtraStateCon_stateCon_inr] using hst.1 (Sum.inr i)

/-- Trajectory-level local exactness: if adding stage state constraints `rCon` preserves the
backward reachable set of `P` inside `Metric.ball (jointTrajState zRef k) δ` at every stage `k`,
then it preserves the joint feasible trajectory set inside `Metric.ball zRef δ`. -/
theorem withExtraStateCon_feasibleSetJoint_inter_ball_eq {ιr₀ : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ)
    (zRef : JointTrajSpace d N) (δ : ℝ)
    (hloc : ∀ k : Fin (N + 1),
      (P.withExtraStateCon rCon).backwardReachableSet k ∩ Metric.ball (jointTrajState zRef k) δ =
        P.backwardReachableSet k ∩ Metric.ball (jointTrajState zRef k) δ) :
    (P.withExtraStateCon rCon).feasibleSetJoint ∩ Metric.ball zRef δ =
      P.feasibleSetJoint ∩ Metric.ball zRef δ := by
  refine withExtraStateCon_feasibleSetJoint_inter_ball_eq_of_oneStep P rCon zRef δ ?_
  rintro k x ⟨hx1, hxball⟩
  rw [OppProgram.mem_oneStepExactWithExtraStateCon_iff] at hx1
  rcases hx1 with ⟨hstate, u, hmix, hsucc⟩
  have hreach := (P.mem_backwardReachableSet_castSucc_iff k x).2
    ⟨hstate, ⟨u, (P.mem_admissibleControlSet_iff).2
      ⟨hmix, P.backwardReachableSet_subset rCon k.succ hsucc⟩⟩⟩
  have hmem : x ∈ P.backwardReachableSet k.castSucc ∩
      Metric.ball (jointTrajState zRef k.castSucc) δ := ⟨hreach, hxball⟩
  rw [← hloc k.castSucc] at hmem; exact hmem.1

/-- Specialization of trajectory-level local exactness to `G.conservativeConvexifyAt`. -/
theorem conservative_feasibleSetJoint_inter_ball_eq {ιr₀ : Fin N → Type*}
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uRef : Fin N → ℝ)
    (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ) (δ : ℝ)
    (hloc : ∀ k : Fin (N + 1),
      (G.conservativeConvexifyAt xRef uRef rCon).backwardReachableSet k ∩
          Metric.ball (xRef k) δ =
        (G.convexifyAt xRef uRef).backwardReachableSet k ∩ Metric.ball (xRef k) δ) :
    (G.conservativeConvexifyAt xRef uRef rCon).feasibleSetJoint ∩
        Metric.ball (jointTrajMk xRef uRef) δ =
      (G.convexifyAt xRef uRef).feasibleSetJoint ∩ Metric.ball (jointTrajMk xRef uRef) δ := by
  rw [G.conservativeConvexifyAt_def xRef uRef rCon]
  refine withExtraStateCon_feasibleSetJoint_inter_ball_eq
    (G.convexifyAt xRef uRef) rCon (jointTrajMk xRef uRef) δ fun k ↦ ?_
  simpa only [jointTrajState_jointTrajMk, G.conservativeConvexifyAt_def xRef uRef rCon] using hloc k

/-- Under local reachable exactness with radius `δ > 0`, any GOPP-feasible reference trajectory
`(xRef, uRef)` is feasible for the conservative convexified subproblem at `(xRef, uRef)`. -/
theorem isFeasibleTrajectory_conservative_self_of_localExact {ιr₀ : Fin N → Type*}
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uRef : Fin N → ℝ}
    {rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hfeas : G.toOppProgram.IsFeasibleTrajectory xRef uRef)
    (hloc : ∀ k : Fin (N + 1),
      (G.conservativeConvexifyAt xRef uRef rCon).backwardReachableSet k ∩
          Metric.ball (xRef k) δ =
        (G.convexifyAt xRef uRef).backwardReachableSet k ∩ Metric.ball (xRef k) δ) :
    (G.conservativeConvexifyAt xRef uRef rCon).IsFeasibleTrajectory xRef uRef := by
  have hmem : jointTrajMk xRef uRef ∈
      (G.convexifyAt xRef uRef).feasibleSetJoint ∩ Metric.ball (jointTrajMk xRef uRef) δ := by
    refine ⟨?_, Metric.mem_ball_self hδ⟩
    rw [OppProgram.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq,
      G.isFeasibleTrajectory_convexifyAt_self_iff]
    exact hfeas
  rw [← conservative_feasibleSetJoint_inter_ball_eq G xRef uRef rCon δ hloc, mem_inter_iff,
    OppProgram.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq] at hmem
  exact hmem.1

/-- Well-posedness of conservative-reachable-set DC iteration: given convex locally Lipschitz
conservative state-constraint constructors that are feasible at `q = 0` and satisfy uniform local
reachable exactness at every GOPP-feasible iterate for `q ≥ 1`, an infinite conservative DC
sequence starting at `(x0, u0)` exists and satisfies `HasLocalReachableExactness`. -/
theorem exists_conservativeDcSequence {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u0 : Fin N → ℝ}
    (rConFn : ∀ q, (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ) →
      (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr q k → ℝ)
    (hG : IsGOPP G)
    (hr_conv : ∀ q xRef uRef (k : Fin N) (i : ιr q k),
      ConvexOn ℝ Set.univ (fun z ↦ rConFn q xRef uRef k z i))
    (hr_lip : ∀ q xRef uRef (k : Fin N) (i : ιr q k) (x : EuclideanSpace ℝ (Fin d)),
      VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ rConFn q xRef uRef k z i) x)
    (hfeas0 : ∃ x u,
      (G.conservativeConvexifyAt x0 u0 (rConFn 0 x0 u0)).IsFeasibleTrajectory x u)
    (hloc : ∃ δ > 0, ∀ q ≥ 1, ∀ xRef uRef, G.toOppProgram.IsFeasibleTrajectory xRef uRef →
      ∀ k : Fin (N + 1),
        (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)).backwardReachableSet k ∩
            Metric.ball (xRef k) δ =
          (G.convexifyAt xRef uRef).backwardReachableSet k ∩ Metric.ball (xRef k) δ) :
    ∃ (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ),
      xSeq 0 = x0 ∧ uSeq 0 = u0 ∧
      IsConservativeDcSequence G (fun q ↦ rConFn q (xSeq q) (uSeq q)) xSeq uSeq ∧
      HasLocalReachableExactness G (fun q ↦ rConFn q (xSeq q) (uSeq q)) xSeq uSeq := by
  rcases hloc with ⟨δ, hδ, hloc⟩
  let State : ℕ → Type _ := fun q ↦
    { p : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) //
      (1 ≤ q → G.toOppProgram.IsFeasibleTrajectory p.1 p.2) ∧
      ∃ x u, (G.conservativeConvexifyAt p.1 p.2 (rConFn q p.1 p.2)).IsFeasibleTrajectory x u }
  have step : ∀ (q : ℕ) (s : State q),
      { s' : State (q + 1) //
        (G.conservativeConvexifyAt s.1.1 s.1.2 (rConFn q s.1.1 s.1.2)).IsGlobalOptimalTrajectory
          s'.1.1 s'.1.2 } := fun q s ↦ by
    let hopt := exists_isGlobalOptimalTrajectory
      (G.isCOPP_conservativeConvexifyAt hG (hr_conv q s.1.1 s.1.2) (hr_lip q s.1.1 s.1.2) s.2.2)
    let x' := hopt.choose; let u' := hopt.choose_spec.choose; have hu' :=
      hopt.choose_spec.choose_spec.1
    have h1 : ((G.convexifyAt s.1.1 s.1.2).withExtraStateCon
        (rConFn q s.1.1 s.1.2)).IsFeasibleTrajectory x' u' := by
      rw [← G.conservativeConvexifyAt_def]; exact isFeasible_of_isGlobalOptimal hu'
    have hfeasG := G.isFeasibleTrajectory_toOppProgram_of_convexifyAt
      ((OppProgram.isFeasibleTrajectory_withExtraStateCon_iff _ _ x' u').1 h1).1
    exact ⟨⟨(x', u'), fun _ ↦ hfeasG, ⟨x', u',
      isFeasibleTrajectory_conservative_self_of_localExact hδ hfeasG
        (hloc (q + 1) (Nat.succ_le_succ (Nat.zero_le q)) x' u' hfeasG)⟩⟩, hu'⟩
  let seq : ∀ q : ℕ, State q :=
    Nat.rec ⟨(x0, u0), fun h ↦ absurd h (by decide), hfeas0⟩ (fun q s ↦ (step q s).1)
  exact ⟨fun q ↦ (seq q).1.1, fun q ↦ (seq q).1.2, rfl, rfl,
    fun q ↦ (step q (seq q)).2, ⟨δ, hδ, fun q hq k ↦ hloc q hq _ _ ((seq q).2.1 hq) k⟩⟩

variable {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
  {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ}
  {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}

/-- Every iterate `(xSeq q, uSeq q)` with `q ≥ 1` of a conservative DC sequence is feasible for
`G.toOppProgram`. -/
theorem thm_kkt_approximate_feasible (hseq : IsConservativeDcSequence G rCon xSeq uSeq) {q : ℕ}
    (hq : 1 ≤ q) : G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q) := by
  rw [← Nat.sub_add_cancel hq]
  have h1 := isFeasible_of_isGlobalOptimal (hseq (q - 1))
  rw [G.conservativeConvexifyAt_def] at h1
  exact G.isFeasibleTrajectory_toOppProgram_of_convexifyAt
    ((OppProgram.isFeasibleTrajectory_withExtraStateCon_iff _ _ _ _).1 h1).1

/-- Real-cost monotonicity along a conservative DC sequence for all `q ≥ 1` under local reachable
exactness. -/
theorem thm_kkt_approximate_cost_le_succ (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq) {q : ℕ} (hq : 1 ≤ q) :
    G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q) := by
  rcases hloc with ⟨δ, hδ, hloc⟩
  have hopt := totalCost_le_of_isGlobalOptimal (hseq q)
    (isFeasibleTrajectory_conservative_self_of_localExact hδ
      (thm_kkt_approximate_feasible hseq hq) (hloc q hq))
  rw [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_totalCost,
    OppProgram.withExtraStateCon_totalCost, G.totalCost_convexifyAt_self] at hopt
  exact (G.totalCost_toOppProgram_le_convexifyAt _ _ _ _).trans hopt

/-- Real-cost monotonicity for all `q ≥ 0` along a conservative DC sequence when the initial
reference `(xSeq 0, uSeq 0)` is feasible for the `q = 0` conservative convexified subproblem. -/
theorem thm_kkt_approximate_cost_antitone_of_init_feasible
    (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq)
    (hinit : (G.conservativeConvexifyAt (xSeq 0) (uSeq 0) (rCon 0)).IsFeasibleTrajectory
      (xSeq 0) (uSeq 0)) :
    Antitone (fun q ↦ G.toOppProgram.totalCost (xSeq q) (uSeq q)) := by
  refine antitone_nat_of_succ_le fun q ↦ ?_
  rcases q with _ | q
  · have hopt := totalCost_le_of_isGlobalOptimal (hseq 0) hinit
    rw [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_totalCost,
      OppProgram.withExtraStateCon_totalCost, G.totalCost_convexifyAt_self] at hopt
    exact (G.totalCost_toOppProgram_le_convexifyAt _ _ _ _).trans hopt
  · exact thm_kkt_approximate_cost_le_succ hseq hloc (Nat.succ_le_succ (Nat.zero_le q))

/-- Convergence of the real objective values along a conservative DC sequence. -/
theorem thm_kkt_approximate_cost_tendsto (hG : IsGOPP G)
    (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq) :
    ∃ L : ℝ, Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)))
      atTop (𝓝 L) :=
  exists_totalCost_tendsto_of_succ_le hG
    (fun _ hq ↦ thm_kkt_approximate_feasible hseq hq)
    (fun _ hq ↦ thm_kkt_approximate_cost_le_succ hseq hloc hq)

/-- Existence of a feasible accumulation point for a conservative DC sequence under compactness. -/
theorem thm_kkt_approximate_exists_clusterPt (hG : IsGOPP G)
    (hseq : IsConservativeDcSequence G rCon xSeq uSeq) :
    ∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
      MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) :=
  exists_mapClusterPt_of_isCompact (isCompact_feasibleSetJoint (isGOPP_iff.1 hG)) fun q ↦ by
    rw [OppProgram.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq]
    exact thm_kkt_approximate_feasible hseq (Nat.succ_le_succ (Nat.zero_le q))

/-- Local minimality of an accumulation point `zStar` of a conservative DC sequence for
`G.convexifiedNonlinearProgram zStar` under local exactness and refined Slater (`def:slater`). -/
theorem isLocalMinOn_convexified_of_mapClusterPt_conservative_refinedSlater
    [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)] [Finite ιX0Ineq] [Finite ιXfIneq]
    {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasRefinedConvexifiedSlaterAt zStar) :
    zStar ∈ (G.convexifiedNonlinearProgram zStar).feasibleSet ∧
      IsLocalMinOn (G.convexifiedNonlinearProgram zStar).obj
        (G.convexifiedNonlinearProgram zStar).feasibleSet zStar := by
  rcases hloc with ⟨δ, hδ, hloc⟩
  have hstep_le : ∀ q ≥ 1,
      (G.convexifyAt (xSeq q) (uSeq q)).totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
        G.toOppProgram.totalCost (xSeq q) (uSeq q) := fun q hq ↦ by
    simpa [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_totalCost,
      G.totalCost_convexifyAt_self] using totalCost_le_of_isGlobalOptimal (hseq q)
      (isFeasibleTrajectory_conservative_self_of_localExact hδ
        (thm_kkt_approximate_feasible hseq hq) (hloc q hq))
  rcases exists_cluster_pair_obj_eq hG (fun q hq ↦ thm_kkt_approximate_feasible hseq hq)
      hstep_le hacc with
    ⟨hzStar_mem, zNext, r, _, hr_pos, hr_tend, hr_next_tend, hobj_eq⟩
  have hzStar_feas : zStar ∈ (G.convexifiedNonlinearProgram zStar).feasibleSet := by
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      G.convexifiedNonlinearProgram_isFeasible_iff, G.isFeasibleTrajectory_convexifyAt_self_iff]
    exact (G.toOppProgram.mem_feasibleSetJoint_iff).1 hzStar_mem
  refine ⟨hzStar_feas, ?_⟩
  rcases (G.hasRefinedConvexifiedSlaterAt_iff zStar).1 hslater with
    ⟨zHat, hzHat_feas, hzHat_strict⟩
  have hlocal : ∀ w ∈ (G.convexifiedNonlinearProgram zStar).feasibleSet ∩
      Metric.ball zStar (δ / 2),
      (G.convexifiedNonlinearProgram zStar).obj zStar ≤
        (G.convexifiedNonlinearProgram zStar).obj w := by
    rintro w ⟨hw, hw_ball⟩
    have hline_tend := tendsto_convex_segment_right w zHat
    refine ge_of_tendsto ((((continuous_convexified_obj_prod G).comp
      (continuous_id.prodMk continuous_const)).tendsto w).comp hline_tend) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      hline_tend.eventually (Metric.isOpen_ball.mem_nhds hw_ball)] with t ⟨ht0, ht1⟩ hwt_ball
    let wt : JointTrajSpace d N := (1 - t) • w + t • zHat
    refine convexified_obj_le_of_eventually_le hr_tend hr_next_tend hobj_eq ?_
    filter_upwards [eventually_mem_convexified_feasibleSet_of_refinedSlater
      hr_tend hzHat_feas hzHat_strict hw ht0 ht1,
      hr_tend.eventually (Metric.ball_mem_nhds zStar (half_pos hδ))] with j hj hnear
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      G.convexifiedNonlinearProgram_isFeasible_iff,
      jointTrajState_mk_eq, jointTrajControl_mk_eq] at hj
    have hwt_near : wt ∈ Metric.ball (jointTrajMk (xSeq (r j)) (uSeq (r j))) δ := by
      rw [Metric.mem_ball]
      linarith [dist_triangle wt zStar (jointTrajMk (xSeq (r j)) (uSeq (r j))),
        dist_comm zStar (jointTrajMk (xSeq (r j)) (uSeq (r j))),
        Metric.mem_ball.1 hwt_ball, Metric.mem_ball.1 hnear]
    have hmem' : wt ∈ (G.convexifyAt (xSeq (r j)) (uSeq (r j))).feasibleSetJoint ∩
        Metric.ball (jointTrajMk (xSeq (r j)) (uSeq (r j))) δ :=
      ⟨(OppProgram.mem_feasibleSetJoint_iff _).2 hj, hwt_near⟩
    rw [← conservative_feasibleSetJoint_inter_ball_eq G
      (xSeq (r j)) (uSeq (r j)) (rCon (r j)) δ (hloc (r j) (hr_pos j))] at hmem'
    simpa only [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_totalCost,
      GoppProgram.convexifiedNonlinearProgram_obj, id_eq, jointTrajState_mk_eq,
      jointTrajControl_mk_eq] using totalCost_le_of_isGlobalOptimal (hseq (r j))
      ((OppProgram.mem_feasibleSetJoint_iff _).1 hmem'.1)
  exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds zStar (half_pos hδ)))
    fun w hw ↦ hlocal w ⟨hw.1, hw.2⟩

/-- Local minimality under strong Slater's condition for a conservative DC sequence. -/
theorem isLocalMinOn_convexified_of_mapClusterPt_conservative_slater
    [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)] [Finite ιX0Ineq] [Finite ιXfIneq]
    {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasConvexifiedSlaterAt zStar) :
    zStar ∈ (G.convexifiedNonlinearProgram zStar).feasibleSet ∧
      IsLocalMinOn (G.convexifiedNonlinearProgram zStar).obj
        (G.convexifiedNonlinearProgram zStar).feasibleSet zStar :=
  isLocalMinOn_convexified_of_mapClusterPt_conservative_refinedSlater
    hG hseq hloc hacc hslater.hasRefinedConvexifiedSlaterAt

section ConservativeKKT

variable [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
  [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]

/-- KKT convergence for conservative-reachable-set DC iteration under `def:slater`. -/
theorem thm_kkt_approximate_isKKTPoint_of_hasRefinedConvexifiedSlaterAt
    {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasRefinedConvexifiedSlaterAt zStar) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint zStar μ lam := by
  rcases isLocalMinOn_convexified_of_mapClusterPt_conservative_refinedSlater
      hG hseq hloc hacc hslater with ⟨hmem, hmin⟩
  have hfeas : G.toNonlinearProgram.IsFeasible zStar :=
    (Optimization.NonlinearProgram.mem_feasibleSet_iff _).1
      (G.convexifiedNonlinearProgram_feasibleSet_subset zStar hmem)
  exact G.exists_isKKTPoint_of_isLocalMinOn_convexified_refinedSlater hfeas hslater hmin

/-- KKT convergence for conservative-reachable-set DC iteration under strong Slater. -/
theorem thm_kkt_approximate_isKKTPoint_of_hasConvexifiedSlaterAt {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasConvexifiedSlaterAt zStar) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint zStar μ lam :=
  thm_kkt_approximate_isKKTPoint_of_hasRefinedConvexifiedSlaterAt
    hG hseq hloc hacc hslater.hasRefinedConvexifiedSlaterAt

/-- KKT convergence for conservative-reachable-set DC iteration under MFCQ at `zStar`. -/
theorem thm_kkt_approximate_isKKTPoint_of_hasMFCQ {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hmfcq : G.toNonlinearProgram.HasMFCQ zStar) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint zStar μ lam :=
  thm_kkt_approximate_isKKTPoint_of_hasConvexifiedSlaterAt hG hseq hloc hacc
    (G.hasConvexifiedSlaterAt_of_hasMFCQ
      (toNonlinearProgram_isFeasible_of_mapClusterPt
        hG (fun _ hq ↦ thm_kkt_approximate_feasible hseq hq) hacc) hmfcq)

/-- KKT convergence for conservative-reachable-set DC iteration under LICQ at `zStar`. -/
theorem thm_kkt_approximate_isKKTPoint_of_hasLICQ {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hlicq : G.toNonlinearProgram.HasLICQ zStar) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint zStar μ lam :=
  thm_kkt_approximate_isKKTPoint_of_hasMFCQ hG hseq hloc hacc hlicq.hasMFCQ

/-- Bundled KKT convergence for conservative-reachable-set DC iteration (`ε_q ≡ 0`) under refined
Slater (`def:slater`), MFCQ, or LICQ. -/
theorem thm_kkt_approximate_reachable_set_refinedSlater (hG : IsGOPP G)
    (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq) :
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
        G.toNonlinearProgram.IsKKTPoint zStar μ lam) :=
  ⟨fun _ hq ↦ thm_kkt_approximate_feasible hseq hq,
   fun _ hq ↦ thm_kkt_approximate_cost_le_succ hseq hloc hq,
   thm_kkt_approximate_cost_tendsto hG hseq hloc,
   thm_kkt_approximate_exists_clusterPt hG hseq,
   fun _ hacc hcq ↦ by
     rcases hcq with hslater | hmfcq | hlicq
     · exact thm_kkt_approximate_isKKTPoint_of_hasRefinedConvexifiedSlaterAt
         hG hseq hloc hacc hslater
     · exact thm_kkt_approximate_isKKTPoint_of_hasMFCQ hG hseq hloc hacc hmfcq
     · exact thm_kkt_approximate_isKKTPoint_of_hasLICQ hG hseq hloc hacc hlicq⟩

/-- Bundled KKT convergence for conservative-reachable-set DC iteration under strong Slater. -/
theorem thm_kkt_approximate_reachable_set (hG : IsGOPP G)
    (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq) :
    (∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q)) ∧
    (∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q)) ∧
    (∃ L : ℝ, Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)))
      atTop (𝓝 L)) ∧
    (∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
      MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) ∧
    (∀ zStar, MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) →
      (G.HasConvexifiedSlaterAt zStar ∨ G.toNonlinearProgram.HasMFCQ zStar ∨
        G.toNonlinearProgram.HasLICQ zStar) →
      ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
        G.toNonlinearProgram.IsKKTPoint zStar μ lam) := by
  rcases thm_kkt_approximate_reachable_set_refinedSlater hG hseq hloc with
    ⟨hf, hc, ht, hcl, hkkt⟩
  exact ⟨hf, hc, ht, hcl,
    fun z hacc hcq ↦ hkkt z hacc (hcq.imp_left (·.hasRefinedConvexifiedSlaterAt))⟩

end ConservativeKKT

end ConservativeDc

/-! ### 3. Global Optimality for COPP with Conservative Reachable Sets (Corollary 1) -/

section CorollaryOne

variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*} {ιr : ℕ → Fin N → Type*}

/-- Global optimality for a general COPP instance under conservative backward reachable sets with
uniform local reachable exactness (requiring neither differentiability nor constraint
qualifications): an accumulation point exists, and every accumulation point is globally optimal. -/
theorem cor_global_optimal_approximate_reachable_set {P : OppProgram d N ιf ιh}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hcopp : IsCOPP P)
    (hseq : ∀ q : ℕ,
      (P.withExtraStateCon (rCon q)).IsGlobalOptimalTrajectory (xSeq (q + 1)) (uSeq (q + 1)))
    (hloc : ∃ δ > 0, ∀ q ≥ 1, ∀ k : Fin (N + 1),
      (P.withExtraStateCon (rCon q)).backwardReachableSet k ∩ Metric.ball (xSeq q k) δ =
        P.backwardReachableSet k ∩ Metric.ball (xSeq q k) δ) :
    (∃ zStar ∈ P.feasibleSetJoint,
      MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) ∧
    (∀ zStar, MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) →
      P.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar)) := by
  rcases hloc with ⟨δ, hδ, hloc⟩
  let zSeq : ℕ → JointTrajSpace d N := fun q ↦ jointTrajMk (xSeq q) (uSeq q)
  have hfeas : ∀ q ≥ 1, P.IsFeasibleTrajectory (xSeq q) (uSeq q) := fun q hq ↦ by
    rw [← Nat.sub_add_cancel hq]
    exact ((P.isFeasibleTrajectory_withExtraStateCon_iff _ _ _).1
      (isFeasible_of_isGlobalOptimal (hseq (q - 1)))).1
  have hz_mem : ∀ q ≥ 1, zSeq q ∈ P.feasibleSetJoint := fun q hq ↦ by
    rw [OppProgram.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq]
    exact hfeas q hq
  have hcpt := isCompact_feasibleSetJoint hcopp.toHasSmoothCompactAssumptions
  have hball_eq : ∀ q ≥ 1,
      (P.withExtraStateCon (rCon q)).feasibleSetJoint ∩ Metric.ball (zSeq q) δ =
        P.feasibleSetJoint ∩ Metric.ball (zSeq q) δ := fun q hq ↦
    withExtraStateCon_feasibleSetJoint_inter_ball_eq P (rCon q) (zSeq q) δ fun k ↦ by
      simpa only [zSeq, jointTrajState_jointTrajMk] using hloc q hq k
  have hself_c : ∀ q ≥ 1, (P.withExtraStateCon (rCon q)).IsFeasibleTrajectory (xSeq q) (uSeq q) :=
    fun q hq ↦ by
      have hmem : zSeq q ∈ P.feasibleSetJoint ∩ Metric.ball (zSeq q) δ :=
        ⟨hz_mem q hq, Metric.mem_ball_self hδ⟩
      rw [← hball_eq q hq, mem_inter_iff, OppProgram.mem_feasibleSetJoint_iff,
        jointTrajState_mk_eq, jointTrajControl_mk_eq] at hmem
      exact hmem.1
  let c : ℕ → ℝ := fun q ↦ P.totalCost (xSeq (q + 1)) (uSeq (q + 1))
  have hc_anti : Antitone c := antitone_nat_of_succ_le fun q ↦ by
    simpa only [OppProgram.withExtraStateCon_totalCost] using
      totalCost_le_of_isGlobalOptimal (hseq (q + 1))
        (hself_c (q + 1) (Nat.succ_le_succ (Nat.zero_le q)))
  refine ⟨exists_mapClusterPt_of_isCompact hcpt (fun q ↦ hz_mem (q + 1) (by omega)),
    fun zStar hacc ↦ ?_⟩
  have hzStar_mem := mem_of_mapClusterPt_of_isClosed hcpt.isClosed hz_mem hacc
  rcases exists_pos_strictMono_tendsto_of_mapClusterPt hacc with ⟨α, hα, hα_pos, hα_tend⟩
  let J : JointTrajSpace d N → ℝ := fun z ↦ P.totalCost (jointTrajState z) (jointTrajControl z)
  have hJ_cont := continuous_oppProgram_totalCost hcopp.toHasSmoothCompactAssumptions
  have hc_sub : Tendsto (c ∘ fun j ↦ α j - 1) atTop (𝓝 (J zStar)) :=
    ((hJ_cont.tendsto zStar).comp hα_tend).congr fun j ↦ by
      simp only [Function.comp_apply, c, Nat.sub_add_cancel (hα_pos j),
        jointTrajState_mk_eq, jointTrajControl_mk_eq]
  have hc_α_tend : Tendsto (fun j ↦ c (α j)) atTop (𝓝 (J zStar)) :=
    (tendsto_of_antitone_of_subseq_tendsto hc_anti (tendsto_pred_of_strictMono hα) hc_sub).comp
      hα.tendsto_atTop
  have hlocal : ∀ w ∈ P.feasibleSetJoint ∩ Metric.ball zStar δ, J zStar ≤ J w := by
    rintro w ⟨hw, hw_ball⟩
    have hnear : ∀ᶠ j in atTop, w ∈ Metric.ball (zSeq (α j)) δ :=
      (((continuous_const.dist continuous_id).tendsto zStar).comp hα_tend).eventually
        (Iio_mem_nhds (Metric.mem_ball.1 hw_ball))
    refine le_of_tendsto hc_α_tend ?_
    filter_upwards [hnear] with j hj
    have h1 : w ∈ P.feasibleSetJoint ∩ Metric.ball (zSeq (α j)) δ := ⟨hw, hj⟩
    rw [← hball_eq (α j) (hα_pos j)] at h1
    simpa only [c, J, OppProgram.withExtraStateCon_totalCost] using
      totalCost_le_of_isGlobalOptimal (hseq (α j)) ((OppProgram.mem_feasibleSetJoint_iff _).1 h1.1)
  rw [OppProgram.isGlobalOptimalTrajectory_iff]
  refine ⟨(P.mem_feasibleSetJoint_iff).1 hzStar_mem, fun x' u' hfeas' ↦ ?_⟩
  let w : JointTrajSpace d N := jointTrajMk x' u'
  have hw_mem : w ∈ P.feasibleSetJoint := by
    rw [OppProgram.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq]
    exact hfeas'
  obtain ⟨t, ⟨ht0, ht1⟩, ht_ball⟩ := Filter.Eventually.exists (Filter.inter_mem
    (Ioo_mem_nhdsGT zero_lt_one)
    ((tendsto_convex_segment_right zStar w).eventually (Metric.ball_mem_nhds zStar hδ)))
  have h1 := hlocal ((1 - t) • zStar + t • w) ⟨(convex_feasibleSetJoint hcopp)
    hzStar_mem hw_mem (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t), ht_ball⟩
  have h2 : J ((1 - t) • zStar + t • w) ≤ (1 - t) * J zStar + t * J w := by
    simpa [smul_eq_mul] using (convexOn_oppProgram_totalCost hcopp).2
      (mem_univ zStar) (mem_univ w) (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
  have h3 : J zStar ≤ J w := by nlinarith
  simpa only [J, w, jointTrajState_mk_eq, jointTrajControl_mk_eq] using h3

/-- Global optimality for a purely convex `GoppProgram` (`f₂ = 0`) under refined Slater
(`def:slater`, Remark `document.tex:693`). -/
theorem cor_global_optimal_approximate_reachable_set_via_kkt_refinedSlater
    [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)]
    [Finite ιX0Ineq] [Finite ιX0Eq] [Finite ιXfIneq] [Finite ιXfEq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    {zStar : JointTrajSpace d N} (hG : IsGOPP G)
    (hStage : ∀ k, (G.stageCostDc k).f₂ = 0) (hTerm : G.termCostDc.f₂ = 0)
    (hState : ∀ k i, (G.stateConDc k i).f₂ = 0) (hMix : ∀ k j, (G.mixConDc k j).f₂ = 0)
    (hInit : ∀ j, (G.initDcSet.ineq j).f₂ = 0) (hFinal : ∀ j, (G.termDcSet.ineq j).f₂ = 0)
    (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasRefinedConvexifiedSlaterAt zStar) :
    G.toOppProgram.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) := by
  let _ : ∀ k, Fintype (ιf k) := fun k ↦ Fintype.ofFinite (ιf k)
  let _ : ∀ k, Fintype (ιh k) := fun k ↦ Fintype.ofFinite (ιh k)
  let _ := Fintype.ofFinite ιX0Ineq; let _ := Fintype.ofFinite ιX0Eq
  let _ := Fintype.ofFinite ιXfIneq; let _ := Fintype.ofFinite ιXfEq
  rcases thm_kkt_approximate_isKKTPoint_of_hasRefinedConvexifiedSlaterAt
      hG hseq hloc hacc hslater with ⟨μ, lam, hkkt⟩
  exact G.isGlobalOptimalTrajectory_of_isKKTPoint_of_f₂_zero
    hStage hTerm hState hMix hInit hFinal hkkt

/-- Global optimality for a purely convex `GoppProgram` (`f₂ = 0`) under strong Slater. -/
theorem cor_global_optimal_approximate_reachable_set_via_kkt
    [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)]
    [Finite ιX0Ineq] [Finite ιX0Eq] [Finite ιXfIneq] [Finite ιXfEq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    {zStar : JointTrajSpace d N} (hG : IsGOPP G)
    (hStage : ∀ k, (G.stageCostDc k).f₂ = 0) (hTerm : G.termCostDc.f₂ = 0)
    (hState : ∀ k i, (G.stateConDc k i).f₂ = 0) (hMix : ∀ k j, (G.mixConDc k j).f₂ = 0)
    (hInit : ∀ j, (G.initDcSet.ineq j).f₂ = 0) (hFinal : ∀ j, (G.termDcSet.ineq j).f₂ = 0)
    (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hloc : HasLocalReachableExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasConvexifiedSlaterAt zStar) :
    G.toOppProgram.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) :=
  cor_global_optimal_approximate_reachable_set_via_kkt_refinedSlater hG hStage hTerm hState hMix
    hInit hFinal hseq hloc hacc hslater.hasRefinedConvexifiedSlaterAt

end CorollaryOne

/-! ### 4. Sharpness Witness for the `q ≥ 1` Monotonicity Restriction -/

private def affineDcFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) (c : ℝ) : DcFun (Set.univ : Set E) where
  f₁ := fun x ↦ L x + c
  f₂ := fun _ ↦ 0
  f₁_convex := ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    simp only [map_add, map_smul, smul_eq_mul]
    have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith⟩
  f₂_convex := convexOn_const 0 convex_univ
  f₁_diff := fun _ _ ↦ (L.hasFDerivAt.add_const c).differentiableAt
  f₂_diff := fun _ _ ↦ differentiableAt_const 0
  f₁_fderiv_cont := by
    rw [show fderiv ℝ (fun x : E ↦ L x + c) = fun _ ↦ L from
      funext fun _ ↦ (L.hasFDerivAt.add_const c).fderiv]
    exact continuousOn_const
  f₂_fderiv_cont := by
    have heq : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext x v; simp
    rw [heq]; exact continuousOn_const

private lemma affineDcFun_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) (c : ℝ) (x : E) : (affineDcFun L c).val x = L x + c := by
  rw [DcFun.val_apply]; simp [affineDcFun]

private lemma affineDcFun_convexify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) (c : ℝ) (xRef x : E) :
    (affineDcFun L c).convexify xRef x = L x + c := by
  have hf2 : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) xRef = 0 := (hasFDerivAt_const (0 : ℝ) xRef).fderiv
  rw [DcFun.convexify_apply]
  change (L x + c) - ((0 : ℝ) + fderiv ℝ (fun _ : E ↦ (0 : ℝ)) xRef (x - xRef)) = L x + c
  rw [hf2, zero_apply, add_zero, sub_zero]

/-- Sharpness witness for the `q ≥ 1` cost-monotonicity restriction in Theorem 3
(`thm:general_KKT`, `eq:non_increasing_KKT`, `document.tex:684, 690`): when the initial reference
`(x^{(0)}, u^{(0)})` is not GOPP-feasible (only the `q = 0` subproblem is feasible),
`J_0(x^{(0)}, u^{(0)}) < J_0(x^{(1)}, u^{(1)})` can occur even when `G` satisfies `IsGOPP`, the
`q = 0` convexified subproblem is strictly Slater-feasible, and `(xSeq, uSeq)` is an exact DC
sequence. Hence `q ≥ 1` is necessary without initial GOPP feasibility. -/
theorem exists_gopp_infeasible_init_cost_increases_at_zero :
    ∃ (G : GoppProgram 1 1 (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Empty Unit Empty Unit)
      (xSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)) (uSeq : ℕ → Fin 1 → ℝ),
      IsGOPP G ∧
      (∃ x u, (G.convexifyAt (xSeq 0) (uSeq 0)).IsFeasibleTrajectory x u ∧
        (∀ k i, (G.convexifyAt (xSeq 0) (uSeq 0)).stateCon k (x k.castSucc) i < 0) ∧
        (∀ k j, (G.convexifyAt (xSeq 0) (uSeq 0)).mixCon k (x k.castSucc) (u k) j < 0)) ∧
      IsExactDcSequence G xSeq uSeq ∧
      G.toOppProgram.totalCost (xSeq 0) (uSeq 0) <
        G.toOppProgram.totalCost (xSeq 1) (uSeq 1) := by
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let xProj : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (0 : Fin 1)
  let uProj : StrongDual ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).toContinuousLinearMap
  have hxProj : ∀ x : EuclideanSpace ℝ (Fin 1), xProj x = x.ofLp 0 := fun _ ↦ rfl
  have huProj : ∀ p : EuclideanSpace ℝ (Fin 1) × ℝ, uProj (WithLp.toLp 2 p) = p.2 := fun _ ↦ rfl
  let G : GoppProgram 1 1 (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Empty Unit Empty Unit :=
    { dynMat := fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
      dynVec := fun _ ↦ e1
      stageCostDc := fun _ ↦ affineDcFun 0 0
      termCostDc := affineDcFun xProj 0
      stateConDc := fun _ i ↦ match i.1 with
        | 0 => affineDcFun xProj (-2) | _ => affineDcFun (-xProj) (-2)
      mixConDc := fun _ j ↦ match j.1 with
        | 0 => affineDcFun uProj (-2) | _ => affineDcFun (-uProj) (-2)
      initDcSet := { ineq := Empty.elim, eqLin := fun _ ↦ xProj, eqConst := fun _ ↦ 0 }
      termDcSet := { ineq := Empty.elim, eqLin := fun _ ↦ xProj, eqConst := fun _ ↦ -1 } }
  let xOpt : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, e1]
  let uOpt : Fin 1 → ℝ := fun _ ↦ 1
  let xSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun q ↦ if q = 0 then (fun _ ↦ 0) else xOpt
  let uSeq : ℕ → Fin 1 → ℝ := fun q ↦ if q = 0 then (fun _ ↦ 0) else uOpt
  have hG : IsGOPP G := by
    refine isGOPP_of_compact G ?_ ?_ ?_
    · have hinit : G.initDcSet.toSet = {0} := by
        ext x; simp only [DcSet.mem_toSet_iff, mem_singleton_iff, G, hxProj]
        exact ⟨fun ⟨_, h⟩ ↦ by ext i; fin_cases i; simpa using h (),
          by rintro rfl; exact ⟨fun i ↦ Empty.elim i, fun _ ↦ by simp⟩⟩
      rw [hinit]; exact isCompact_singleton
    · have hterm : G.termDcSet.toSet = {e1} := by
        ext x; simp only [DcSet.mem_toSet_iff, mem_singleton_iff, G, hxProj]
        refine ⟨fun ⟨_, h⟩ ↦ by
            ext i; fin_cases i
            have h1 : x.ofLp 0 + -1 = 0 := by simpa using h ()
            simpa [e1] using (show x.ofLp 0 = 1 by linarith),
          by rintro rfl; exact ⟨fun i ↦ Empty.elim i, fun _ ↦ by simp [e1]⟩⟩
      rw [hterm]; exact isCompact_singleton
    · intro k
      have hsub :
          { p : EuclideanSpace ℝ (Fin 1) × ℝ |
            (∀ i : Fin 2, (G.stateConDc k i).val p.1 ≤ 0) ∧
              (∀ j : Fin 2, (G.mixConDc k j).val (WithLp.toLp 2 (p.1, p.2)) ≤ 0) } ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 ×ˢ Icc (-2 : ℝ) 2 := by
        rintro ⟨x, u⟩ ⟨hs, hm⟩
        have hs0 : x.ofLp 0 + -2 ≤ 0 := by
          have h : (affineDcFun xProj (-2)).val x ≤ 0 := hs 0
          rwa [affineDcFun_val, hxProj] at h
        have hs1 : -x.ofLp 0 + -2 ≤ 0 := by
          have h : (affineDcFun (-xProj) (-2)).val x ≤ 0 := hs 1
          rwa [affineDcFun_val, neg_apply, hxProj] at h
        have hm0 : u + -2 ≤ 0 := by
          have h : (affineDcFun uProj (-2)).val (WithLp.toLp 2 (x, u)) ≤ 0 := hm 0
          rwa [affineDcFun_val, huProj] at h
        have hm1 : -u + -2 ≤ 0 := by
          have h : (affineDcFun (-uProj) (-2)).val (WithLp.toLp 2 (x, u)) ≤ 0 := hm 1
          rwa [affineDcFun_val, neg_apply, huProj] at h
        refine ⟨?_, by linarith, by linarith⟩
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
        have hsq : ∑ i : Fin 1, ‖x.ofLp i‖ ^ 2 = |x.ofLp 0| ^ 2 := by simp [Real.norm_eq_abs]
        rw [hsq, Real.sqrt_sq (abs_nonneg _)]; exact abs_le.2 ⟨by linarith, by linarith⟩
      have hcl : IsClosed { p : EuclideanSpace ℝ (Fin 1) × ℝ |
            (∀ i : Fin 2, (G.stateConDc k i).val p.1 ≤ 0) ∧
              (∀ j : Fin 2, (G.mixConDc k j).val (WithLp.toLp 2 (p.1, p.2)) ≤ 0) } := by
        let toLp := (WithLp.prodContinuousLinearEquiv 2 ℝ
          (EuclideanSpace ℝ (Fin 1)) ℝ).symm.toContinuousLinearMap
        simp only [Set.ofPred_and, Set.ofPred_forall]
        exact (isClosed_iInter fun i ↦ isClosed_le
            ((G.stateConDc k i).continuous_val_univ.comp continuous_fst) continuous_const).inter
          (isClosed_iInter fun j ↦ isClosed_le
            ((G.mixConDc k j).continuous_val_univ.comp toLp.continuous) continuous_const)
      exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2).prod
        isCompact_Icc).of_isClosed_subset hcl hsub
  have hstate_strict : ∀ xRef uRef k i,
      (G.convexifyAt xRef uRef).stateCon k (xOpt k.castSucc) i < 0 := fun xRef uRef k i ↦ by
    fin_cases k; fin_cases i
    · rw [GoppProgram.convexifyAt_stateCon]
      change (affineDcFun xProj (-2)).convexify (xRef 0) (xOpt 0) < 0
      rw [affineDcFun_convexify, hxProj]; simp [xOpt]
    · rw [GoppProgram.convexifyAt_stateCon]
      change (affineDcFun (-xProj) (-2)).convexify (xRef 0) (xOpt 0) < 0
      rw [affineDcFun_convexify, neg_apply, hxProj]; simp [xOpt]
  have hmix_strict : ∀ xRef uRef k j,
      (G.convexifyAt xRef uRef).mixCon k (xOpt k.castSucc) (uOpt k) j < 0 := fun xRef uRef k j ↦ by
    fin_cases k; fin_cases j
    · rw [GoppProgram.convexifyAt_mixCon]
      change (affineDcFun uProj (-2)).convexify _ (WithLp.toLp 2 (xOpt 0, uOpt 0)) < 0
      rw [affineDcFun_convexify, huProj]; norm_num [uOpt]
    · rw [GoppProgram.convexifyAt_mixCon]
      change (affineDcFun (-uProj) (-2)).convexify _ (WithLp.toLp 2 (xOpt 0, uOpt 0)) < 0
      rw [affineDcFun_convexify, neg_apply, huProj]; norm_num [uOpt]
  have hconv_feas_opt : ∀ xRef uRef,
      (G.convexifyAt xRef uRef).IsFeasibleTrajectory xOpt uOpt := fun xRef uRef ↦ by
    rw [OppProgram.isFeasibleTrajectory_iff]
    refine ⟨fun k ↦ by fin_cases k; ext m; fin_cases m; simp [G, xOpt, uOpt, e1],
      fun k i ↦ (hstate_strict xRef uRef k i).le, fun k j ↦ (hmix_strict xRef uRef k j).le,
      ?_, ?_⟩
    · rw [GoppProgram.convexifyAt_initSet, DcSet.mem_convexify_iff]
      exact ⟨fun i ↦ Empty.elim i, fun _ ↦ by simp [G, xOpt, hxProj]⟩
    · rw [GoppProgram.convexifyAt_termSet, DcSet.mem_convexify_iff]
      exact ⟨fun i ↦ Empty.elim i, fun _ ↦ by simp [G, xOpt, hxProj, e1]⟩
  have hconv_opt : ∀ xRef uRef,
      (G.convexifyAt xRef uRef).IsGlobalOptimalTrajectory xOpt uOpt := fun xRef uRef ↦ by
    rw [OppProgram.isGlobalOptimalTrajectory_iff]
    refine ⟨hconv_feas_opt xRef uRef, fun x' u' hfeas' ↦ ?_⟩
    have h1 := ((OppProgram.isFeasibleTrajectory_iff _ _ _).1 hfeas').2.2.2.2
    rw [GoppProgram.convexifyAt_termSet, DcSet.mem_convexify_iff] at h1
    have hterm' : (x' (Fin.last 1)).ofLp 0 = 1 := by
      linarith [show (x' (Fin.last 1)).ofLp 0 + -1 = 0 by simpa [G, hxProj] using h1.2 ()]
    simp only [OppProgram.totalCost_def, GoppProgram.convexifyAt_stageCost,
      GoppProgram.convexifyAt_termCost, G, affineDcFun_convexify, zero_apply, add_zero,
      Finset.sum_const_zero, zero_add, hxProj, hterm', xOpt, e1]
    rfl
  refine ⟨G, xSeq, uSeq, hG,
    ⟨xOpt, uOpt, hconv_feas_opt _ _, hstate_strict _ _, hmix_strict _ _⟩,
    fun q ↦ by simpa [xSeq, uSeq] using hconv_opt (xSeq q) (uSeq q), ?_⟩
  simp only [OppProgram.totalCost_def, GoppProgram.toOppProgram_stageCost,
    GoppProgram.toOppProgram_termCost, G, affineDcFun_val, zero_apply, add_zero,
    Finset.sum_const_zero, zero_add, hxProj, xSeq, ite_true, Nat.one_ne_zero, ite_false, xOpt, e1]
  norm_num

end Papers.arxiv_2605_19089
