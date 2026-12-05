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
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Forward Propagation, Bellman Optimality, and Parametric Infimal Convexity

Formalizes Section 2.3 (`subsec:preliminary_dp`), Lemma 1 reachability/value-function convexity
(`lemma:convexity_reachset_valfunc`), and Appendix B (`app:proofs`, citing Boyd & Vandenberghe,
Sec. 3.2.5) of `arXiv:2605.19089v2` (2026-10-30) under standard Lean axioms:

1. **Forward propagation & compact trajectory sets**:
   `isFeasibleTrajectory_iff_forward_propagation`, `isCompact_tailFeasibleSet`, and
   `isCompact_feasibleSetJoint`.
2. **Parametric marginal infimal convexity (Boyd & Vandenberghe, Sec. 3.2.5)**: convexity of
   `parametricDom` and `parametricInf` (`convex_parametricDom`, `convexOn_parametricInf`,
   `convexOn_parametricInf_of_exists_isLeast`).
3. **Reachable sets, value functions & control intervals (Lemma 1)**: nonemptiness, convexity, and
   compactness of `backwardReachableSet` and `admissibleControlSet`, attainment and convexity of
   `valueFunction`, strict `k < j` indexing (`valueFunction_eq_sInf_strict_stateCon`), and interval
   form (`admissibleControlSet_eq_Icc_sInf_sSup`, `admissibleControlSet_eq_Icc`).
4. **Bellman equation & principle of optimality (Eq. 7)**: `valueFunction_castSucc_eq_sInf`,
   `exists_mem_admissibleControlSet_eq_valueFunction`, `optimalValue_eq_sInf_valueFunction_zero`,
   `isGlobalOptimalTrajectory_of_bellman_greedy`, and
   `isGlobalOptimalTrajectory_iff_bellman_greedy`.

Polytopic backward reachable sets (Minkowski-Weyl and the Lemma 1 necessity witness) are built on
top of this module in `Papers.arxiv_2605_19089.ConvexityAndReachability`.

## Main declarations

- `Papers.arxiv_2605_19089.isFeasibleTrajectory_iff_forward_propagation`,
  `isCompact_tailFeasibleSet`, `isCompact_feasibleSetJoint`
- `Papers.arxiv_2605_19089.parametricDom`, `parametricInf`, `convex_parametricDom`,
  `convexOn_parametricInf`, `convexOn_parametricInf_of_exists_isLeast`
- `Papers.arxiv_2605_19089.backwardReachableSet_nonempty`, `convex_backwardReachableSet`,
  `isCompact_backwardReachableSet`, `exists_tailFeasible_eq_valueFunction`,
  `convexOn_valueFunction`, `convex_admissibleControlSet`, `admissibleControlSet_eq_Icc`
- `Papers.arxiv_2605_19089.exists_mem_admissibleControlSet_eq_valueFunction`,
  `valueFunction_castSucc_eq_sInf`, `optimalValue_eq_sInf_valueFunction_zero`,
  `isGlobalOptimalTrajectory_of_bellman_greedy`, `isGlobalOptimalTrajectory_iff_bellman_greedy`

## Source correspondence

`document.tex` (`arXiv:2605.19089v2`, 2026-10-30): Section 2.3
(`subsec:preliminary_dp`, lines 343–409), Definition `\label{eq:def_value_function}` (Eq. 6,
lines 390–398), Eq. (7) (`eq:bellman_value_function`, line 403), Lemma
`\label{lemma:convexity_reachset_valfunc}` (lines 421–423), and Appendix B (`app:proofs`,
lines 1100–1108, citing Boyd & Vandenberghe, Sec. 3.2.5).
-/

public section

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2605_19089

/-! ### 1. Forward Propagation & Compact Feasible Trajectory Sets -/

section ForwardPropagationAndCompactness

namespace OppProgram

/-- Zero-padded lifted tail-feasible set `\widehat{\mathcal{B}}_k` in `JointTrajSpace d N` for
stage `k : Fin (N + 1)`, fixing prefix states and controls (`j < k`) to `0`. -/
def tailFeasibleSet {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (k : Fin (N + 1)) : Set (JointTrajSpace d N) :=
  { z | P.IsTailFeasibleFrom (k : ℕ) (jointTrajState z) (jointTrajControl z) ∧
    ∀ j : Fin N, (j : ℕ) < (k : ℕ) →
      jointTrajState z j.castSucc = 0 ∧ jointTrajControl z j = 0 }

theorem tailFeasibleSet_def {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (k : Fin (N + 1)) :
    P.tailFeasibleSet k =
      { z | P.IsTailFeasibleFrom (k : ℕ) (jointTrajState z) (jointTrajControl z) ∧
        ∀ j : Fin N, (j : ℕ) < (k : ℕ) →
          jointTrajState z j.castSucc = 0 ∧ jointTrajControl z j = 0 } := by rfl

@[simp, grind =] theorem mem_tailFeasibleSet_iff {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh) {k : Fin (N + 1)} {z : JointTrajSpace d N} :
    z ∈ P.tailFeasibleSet k ↔
      P.IsTailFeasibleFrom (k : ℕ) (jointTrajState z) (jointTrajControl z) ∧
        ∀ j : Fin N, (j : ℕ) < (k : ℕ) →
          jointTrajState z j.castSucc = 0 ∧ jointTrajControl z j = 0 := by
  rw [tailFeasibleSet_def]; rfl

end OppProgram

private lemma jointTrajState_jointTrajMk_eq {d N : ℕ}
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    jointTrajState (jointTrajMk x u) = x :=
  funext (jointTrajState_jointTrajMk x u)

private lemma jointTrajControl_jointTrajMk_eq {d N : ℕ}
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    jointTrajControl (jointTrajMk x u) = u :=
  funext (jointTrajControl_jointTrajMk x u)

private lemma continuous_jointTrajState (d N : ℕ) (t : Fin (N + 1)) :
    Continuous (fun z : JointTrajSpace d N ↦ jointTrajState z t) := by
  rw [show (fun z : JointTrajSpace d N ↦ jointTrajState z t) = jointTrajStateCLM d N t from
    funext fun z ↦ (jointTrajStateCLM_apply t z).symm]
  exact (jointTrajStateCLM d N t).continuous

private lemma continuous_jointTrajControl (d N : ℕ) (j : Fin N) :
    Continuous (fun z : JointTrajSpace d N ↦ jointTrajControl z j) := by
  rw [show (fun z : JointTrajSpace d N ↦ jointTrajControl z j) = jointTrajControlCLM d N j from
    funext fun z ↦ (jointTrajControlCLM_apply j z).symm]
  exact (jointTrajControlCLM d N j).continuous

private lemma jointTrajState_combo {d N : ℕ} (z₁ z₂ : JointTrajSpace d N) (a b : ℝ)
    (t : Fin (N + 1)) :
    jointTrajState (a • z₁ + b • z₂) t = a • jointTrajState z₁ t + b • jointTrajState z₂ t := by
  rw [← jointTrajStateCLM_apply, map_add, map_smul, map_smul, jointTrajStateCLM_apply,
    jointTrajStateCLM_apply]

private lemma jointTrajControl_combo {d N : ℕ} (z₁ z₂ : JointTrajSpace d N) (a b : ℝ)
    (j : Fin N) :
    jointTrajControl (a • z₁ + b • z₂) j =
      a * jointTrajControl z₁ j + b * jointTrajControl z₂ j := by
  rw [← jointTrajControlCLM_apply, map_add, map_smul, map_smul, jointTrajControlCLM_apply,
    jointTrajControlCLM_apply, smul_eq_mul, smul_eq_mul]

/-- Forward propagation characterization of trajectory feasibility (Sec. 2.3): `(x, u)` is feasible
if and only if `x 0 ∈ \mathcal{B}_0 ∩ \mathcal{X}_0` and each step selects an admissible control
`u k ∈ \mathcal{C}_k(x_k)` updating `x_{k+1} = A_k x_k + u_k b_k`. -/
theorem isFeasibleTrajectory_iff_forward_propagation
    {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.IsFeasibleTrajectory x u ↔
      x 0 ∈ P.backwardReachableSet 0 ∩ P.initSet ∧
        ∀ k : Fin N, u k ∈ P.admissibleControlSet k (x k.castSucc) ∧
          x k.succ = P.dynMat k (x k.castSucc) + u k • P.dynVec k := by
  constructor
  · intro hfeas
    rcases (P.isFeasibleTrajectory_iff x u).1 hfeas with ⟨hd, _, hm, hi, _⟩
    refine ⟨⟨OppProgram.IsFeasibleTrajectory.mem_backwardReachableSet P hfeas 0, hi⟩,
      fun k ↦ ⟨P.mem_admissibleControlSet_iff.2 ⟨hm k, ?_⟩, hd k⟩⟩
    rw [← hd k]
    exact OppProgram.IsFeasibleTrajectory.mem_backwardReachableSet P hfeas k.succ
  · rintro ⟨⟨hx0B, hx0I⟩, hfp⟩
    have hmemB : ∀ t : Fin (N + 1), x t ∈ P.backwardReachableSet t :=
      Fin.cases hx0B fun k ↦ (hfp k).2 ▸ (P.mem_admissibleControlSet_iff.1 (hfp k).1).2
    rw [P.isFeasibleTrajectory_iff]
    refine ⟨fun k ↦ (hfp k).2,
      fun k ↦ ((P.mem_backwardReachableSet_castSucc_iff k (x k.castSucc)).1 (hmemB k.castSucc)).1,
      fun k ↦ (P.mem_admissibleControlSet_iff.1 (hfp k).1).1, hx0I, ?_⟩
    simpa [P.backwardReachableSet_last] using hmemB (Fin.last N)

private lemma continuous_of_forall_isLocallyLipschitzAt {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} (hf : ∀ x : E, VariationalAnalysis.IsLocallyLipschitzAt f x) :
    Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt

private def stageSplitUnpack {d N : ℕ}
    (p : (∀ _ : Fin N, EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :
    JointTrajSpace d N :=
  jointTrajMk (Fin.lastCases p.2 (fun j ↦ (p.1 j).1)) (fun j ↦ (p.1 j).2)

private lemma continuous_stageSplitUnpack (d N : ℕ) :
    Continuous (stageSplitUnpack (d := d) (N := N)) := by
  let L : ((∀ _ : Fin N, EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      JointTrajSpace d N :=
    { toFun := stageSplitUnpack
      map_add' := fun p q ↦ by
        ext idx; rcases idx with ⟨t, _⟩ | _
        · refine Fin.lastCases ?_ (fun _ ↦ ?_) t <;> simp [stageSplitUnpack]
        · simp [stageSplitUnpack]
      map_smul' := fun c p ↦ by
        ext idx; rcases idx with ⟨t, _⟩ | _
        · refine Fin.lastCases ?_ (fun _ ↦ ?_) t <;> simp [stageSplitUnpack]
        · simp [stageSplitUnpack] }
  exact L.continuous_of_finiteDimensional

private lemma stageSplitUnpack_self {d N : ℕ} (z : JointTrajSpace d N) :
    stageSplitUnpack (fun j : Fin N ↦ (jointTrajState z j.castSucc, jointTrajControl z j),
      jointTrajState z (Fin.last N)) = z := by
  have hst : Fin.lastCases (jointTrajState z (Fin.last N))
      (fun j : Fin N ↦ jointTrajState z j.castSucc) = jointTrajState z := by
    ext t i; refine Fin.lastCases ?_ (fun _ ↦ ?_) t <;> simp
  unfold stageSplitUnpack; dsimp only
  rw [hst]; exact jointTrajMk_jointTrajState_jointTrajControl z

theorem lift_to_tailFeasibleSet {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} {k : Fin (N + 1)}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (htail : P.IsTailFeasibleFrom (k : ℕ) x u) :
    ∃ z ∈ P.tailFeasibleSet k, jointTrajState z k = x k ∧
      P.tailCost (k : ℕ) (jointTrajState z) (jointTrajControl z) = P.tailCost (k : ℕ) x u := by
  let x' : Fin (N + 1) → EuclideanSpace ℝ (Fin d) := fun t ↦ if (t : ℕ) < (k : ℕ) then 0 else x t
  let u' : Fin N → ℝ := fun j ↦ if (j : ℕ) < (k : ℕ) then 0 else u j
  have hlast : ¬ ((Fin.last N : ℕ) < (k : ℕ)) := not_lt.2 (Nat.le_of_lt_succ k.isLt)
  refine ⟨jointTrajMk x' u', ?_, ?_, ?_⟩
  · rw [P.mem_tailFeasibleSet_iff, jointTrajState_jointTrajMk_eq, jointTrajControl_jointTrajMk_eq]
    rcases (P.isTailFeasibleFrom_iff _ _ _).1 htail with ⟨hd, hs, hm, hterm⟩
    refine ⟨(P.isTailFeasibleFrom_iff _ _ _).2
      ⟨fun j hj ↦ ?_, fun j hj i ↦ ?_, fun j hj m ↦ ?_, ?_⟩, fun j hj ↦ ?_⟩
    · have h1 : ¬ ((j.succ : ℕ) < (k : ℕ)) := by simp; omega
      have h2 : ¬ ((j.castSucc : ℕ) < (k : ℕ)) := by simp; omega
      have h3 : ¬ ((j : ℕ) < (k : ℕ)) := not_lt.2 hj
      simp only [x', u', h1, h2, h3, ↓reduceIte]; exact hd j hj
    · have h2 : ¬ ((j.castSucc : ℕ) < (k : ℕ)) := by simp; omega
      simp only [x', h2, ↓reduceIte]; exact hs j hj i
    · have h2 : ¬ ((j.castSucc : ℕ) < (k : ℕ)) := by simp; omega
      have h3 : ¬ ((j : ℕ) < (k : ℕ)) := not_lt.2 hj
      simp only [x', u', h2, h3, ↓reduceIte]; exact hm j hj m
    · simp only [x', hlast, ↓reduceIte]; exact hterm
    · have hjcs : j.castSucc < k := Fin.lt_def.2 (by simpa using hj)
      simp [x', u', hj, hjcs]
  · rw [jointTrajState_jointTrajMk_eq]; simp [x']
  · rw [jointTrajState_jointTrajMk_eq, jointTrajControl_jointTrajMk_eq, P.tailCost_def,
      P.tailCost_def]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : (k : ℕ) ≤ (j : ℕ)
      · have h1 : ¬ ((j.castSucc : ℕ) < (k : ℕ)) := by simp; omega
        have h2 : ¬ ((j : ℕ) < (k : ℕ)) := not_lt.2 hj
        simp only [x', u', hj, h1, h2, ↓reduceIte]
      · simp only [hj, ↓reduceIte]
    · simp only [x', hlast, ↓reduceIte]

theorem backwardReachableSet_eq_image_tailFeasibleSet {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh) (k : Fin (N + 1)) :
    P.backwardReachableSet k = (jointTrajStateCLM d N k) '' P.tailFeasibleSet k := by
  ext z
  simp only [P.mem_backwardReachableSet_iff, Set.mem_image, jointTrajStateCLM_apply]
  refine ⟨fun ⟨x, u, hxk, htail⟩ ↦ ?_, fun ⟨w, hw, hwk⟩ ↦
    ⟨jointTrajState w, jointTrajControl w, hwk, (P.mem_tailFeasibleSet_iff.1 hw).1⟩⟩
  rcases lift_to_tailFeasibleSet htail with ⟨w, hw, hwk, _⟩
  exact ⟨w, hw, hwk.trans hxk⟩

theorem tailFeasibleSet_eq_inter {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (k : Fin (N + 1)) :
    P.tailFeasibleSet k =
      ((({ z | ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
            jointTrajState z j.succ =
              P.dynMat j (jointTrajState z j.castSucc) + jointTrajControl z j • P.dynVec j } ∩
          { z | ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
            ∀ i : ιf j, P.stateCon j (jointTrajState z j.castSucc) i ≤ 0 }) ∩
        { z | ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
          ∀ m : ιh j, P.mixCon j (jointTrajState z j.castSucc) (jointTrajControl z j) m ≤ 0 }) ∩
      { z | jointTrajState z (Fin.last N) ∈ P.termSet }) ∩
      { z | ∀ j : Fin N, (j : ℕ) < (k : ℕ) →
        jointTrajState z j.castSucc = 0 ∧ jointTrajControl z j = 0 } := by
  ext z; rw [P.mem_tailFeasibleSet_iff, P.isTailFeasibleFrom_iff]
  simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]

private lemma feasibleSetJoint_eq_inter_initSet {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram d N ιf ιh) :
    P.feasibleSetJoint = P.tailFeasibleSet 0 ∩ { z | jointTrajState z 0 ∈ P.initSet } := by
  ext z; rw [mem_inter_iff, P.mem_feasibleSetJoint_iff, P.isTailFeasibleFrom_zero_iff,
    P.mem_tailFeasibleSet_iff, Fin.val_zero]; simp [and_assoc]

private lemma isClosed_tailFeasibleSet {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P) (k : Fin (N + 1)) :
    IsClosed (P.tailFeasibleSet k) := by
  have hdyn : IsClosed { z : JointTrajSpace d N | ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
      jointTrajState z j.succ =
        P.dynMat j (jointTrajState z j.castSucc) + jointTrajControl z j • P.dynVec j } := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_eq
      (continuous_jointTrajState d N j.succ)
      (((P.dynMat j).continuous.comp (continuous_jointTrajState d N j.castSucc)).add
        ((continuous_jointTrajControl d N j).smul continuous_const))
  have hstate : IsClosed { z : JointTrajSpace d N | ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
      ∀ i : ιf j, P.stateCon j (jointTrajState z j.castSucc) i ≤ 0 } := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun i ↦ isClosed_le
      ((continuous_of_forall_isLocallyLipschitzAt (hsm.stateCon_locLip j i)).comp
        (continuous_jointTrajState d N j.castSucc)) continuous_const
  have hmix : IsClosed { z : JointTrajSpace d N | ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
      ∀ m : ιh j, P.mixCon j (jointTrajState z j.castSucc) (jointTrajControl z j) m ≤ 0 } := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun m ↦ isClosed_le
      ((continuous_of_forall_isLocallyLipschitzAt (hsm.mixCon_locLip j m)).comp
        ((continuous_jointTrajState d N j.castSucc).prodMk (continuous_jointTrajControl d N j)))
      continuous_const
  have hterm : IsClosed { z : JointTrajSpace d N | jointTrajState z (Fin.last N) ∈ P.termSet } :=
    hsm.termSet_compact.isClosed.preimage (continuous_jointTrajState d N (Fin.last N))
  have hpad : IsClosed { z : JointTrajSpace d N | ∀ j : Fin N, (j : ℕ) < (k : ℕ) →
      jointTrajState z j.castSucc = 0 ∧ jointTrajControl z j = 0 } := by
    simp_rw [Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      (isClosed_eq (continuous_jointTrajState d N j.castSucc) continuous_const).inter
        (isClosed_eq (continuous_jointTrajControl d N j) continuous_const)
  rw [tailFeasibleSet_eq_inter P k]
  exact (((hdyn.inter hstate).inter hmix).inter hterm).inter hpad

/-- Under `HasSmoothCompactAssumptions P`, the zero-padded lifted tail-feasible trajectory set
`P.tailFeasibleSet k` is compact in `JointTrajSpace d N` for every `k : Fin (N + 1)`. -/
theorem isCompact_tailFeasibleSet {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P) (k : Fin (N + 1)) :
    IsCompact (P.tailFeasibleSet k) := by
  let S : Fin N → Set (EuclideanSpace ℝ (Fin d) × ℝ) := fun j ↦
    if (j : ℕ) < (k : ℕ) then {(0, 0)}
    else { p | (∀ i : ιf j, P.stateCon j p.1 i ≤ 0) ∧ (∀ m : ιh j, P.mixCon j p.1 p.2 m ≤ 0) }
  have hS_comp : ∀ j : Fin N, IsCompact (S j) := fun j ↦ by
    dsimp only [S]; split_ifs <;> [exact isCompact_singleton; exact hsm.stageSet_compact j]
  have hbox : IsCompact ((Set.univ.pi S) ×ˢ P.termSet) :=
    (isCompact_univ_pi hS_comp).prod hsm.termSet_compact
  refine IsCompact.of_isClosed_subset (hbox.image (continuous_stageSplitUnpack d N))
    (isClosed_tailFeasibleSet hsm k) fun z hz ↦ ?_
  rcases P.mem_tailFeasibleSet_iff.1 hz with ⟨htail, hpad⟩
  rcases (P.isTailFeasibleFrom_iff _ _ _).1 htail with ⟨_, hs, hm, hterm⟩
  refine ⟨(fun j : Fin N ↦ (jointTrajState z j.castSucc, jointTrajControl z j),
    jointTrajState z (Fin.last N)), ⟨fun j _ ↦ ?_, hterm⟩, stageSplitUnpack_self z⟩
  dsimp only [S]; split_ifs with hlt
  · exact mem_singleton_iff.2 (Prod.ext (hpad j hlt).1 (hpad j hlt).2)
  · exact ⟨hs j (not_lt.1 hlt), hm j (not_lt.1 hlt)⟩

/-- Under `HasSmoothCompactAssumptions P`, the joint feasible trajectory set `P.feasibleSetJoint`
is compact in `JointTrajSpace d N`. -/
theorem isCompact_feasibleSetJoint {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P) :
    IsCompact P.feasibleSetJoint := by
  rw [feasibleSetJoint_eq_inter_initSet P]
  exact (isCompact_tailFeasibleSet hsm 0).inter_right
    (hsm.initSet_compact.isClosed.preimage (continuous_jointTrajState d N 0))

end ForwardPropagationAndCompactness

/-! ### 2. Parametric Marginal Infimal Convexity (Boyd & Vandenberghe, Sec. 3.2.5) -/

section ParametricInfConvexity

variable {E₁ E₂ : Type*}

/-- Projection domain `\mathrm{dom}\,U = \{x \in E_1 \mid \exists y \in E_2,\; (x, y) \in \Omega\}`
of a joint constraint set `\Omega \subseteq E_1 \times E_2` (Appendix B; Boyd & Vandenberghe). -/
def parametricDom (Ω : Set (E₁ × E₂)) : Set E₁ := { x | ∃ y, (x, y) ∈ Ω }

theorem parametricDom_def (Ω : Set (E₁ × E₂)) :
    parametricDom Ω = { x | ∃ y, (x, y) ∈ Ω } := by rfl

@[simp, grind =] theorem mem_parametricDom_iff {Ω : Set (E₁ × E₂)} {x : E₁} :
    x ∈ parametricDom Ω ↔ ∃ y, (x, y) ∈ Ω := by rw [parametricDom_def]; rfl

/-- Parametric marginal infimum `U(x) = \inf \{V(x, y) \mid (x, y) \in \Omega\}` (Appendix B;
Boyd & Vandenberghe, Sec. 3.2.5). -/
def parametricInf (Ω : Set (E₁ × E₂)) (V : E₁ × E₂ → ℝ) (x : E₁) : ℝ :=
  sInf ((fun y ↦ V (x, y)) '' { y | (x, y) ∈ Ω })

theorem parametricInf_def (Ω : Set (E₁ × E₂)) (V : E₁ × E₂ → ℝ) (x : E₁) :
    parametricInf Ω V x = sInf ((fun y ↦ V (x, y)) '' { y | (x, y) ∈ Ω }) := by rfl

theorem parametricInf_eq_of_isLeast {Ω : Set (E₁ × E₂)} {V : E₁ × E₂ → ℝ} {x : E₁} {y : E₂}
    (hmem : (x, y) ∈ Ω) (hle : ∀ y', (x, y') ∈ Ω → V (x, y) ≤ V (x, y')) :
    parametricInf Ω V x = V (x, y) := by
  rw [parametricInf_def]
  exact IsLeast.csInf_eq ⟨⟨y, hmem, rfl⟩, by rintro _ ⟨y', hy', rfl⟩; exact hle y' hy'⟩

variable [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

/-- Projection of a convex set `\Omega \subseteq E_1 \times E_2` onto `E_1` is convex. -/
theorem convex_parametricDom {Ω : Set (E₁ × E₂)} (hΩ : Convex ℝ Ω) :
    Convex ℝ (parametricDom Ω) := by
  rintro x₁ ⟨y₁, hy₁⟩ x₂ ⟨y₂, hy₂⟩ a b ha hb hab
  exact ⟨a • y₁ + b • y₂, hΩ hy₁ hy₂ ha hb hab⟩

/-- **Parametric marginal infimal convexity (Appendix B; Boyd & Vandenberghe, Sec. 3.2.5)**:
if `V` is jointly convex on `\Omega` and each fiber is bounded below on `\mathrm{dom}\,U`,
then `parametricInf \Omega V` is convex on `parametricDom \Omega`. -/
theorem convexOn_parametricInf {Ω : Set (E₁ × E₂)} {V : E₁ × E₂ → ℝ}
    (hV : ConvexOn ℝ Ω V)
    (hbdd : ∀ x ∈ parametricDom Ω, BddBelow ((fun y ↦ V (x, y)) '' { y | (x, y) ∈ Ω })) :
    ConvexOn ℝ (parametricDom Ω) (parametricInf Ω V) := by
  refine ⟨convex_parametricDom hV.1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hxcomb : a • x₁ + b • x₂ ∈ parametricDom Ω := (convex_parametricDom hV.1) hx₁ hx₂ ha hb hab
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases hx₁ with ⟨y₁₀, hy₁₀⟩
  rcases hx₂ with ⟨y₂₀, hy₂₀⟩
  have hne₁ : ((fun y ↦ V (x₁, y)) '' { y | (x₁, y) ∈ Ω }).Nonempty :=
    Set.Nonempty.image _ ⟨y₁₀, hy₁₀⟩
  have hne₂ : ((fun y ↦ V (x₂, y)) '' { y | (x₂, y) ∈ Ω }).Nonempty :=
    Set.Nonempty.image _ ⟨y₂₀, hy₂₀⟩
  have hlt₁ : sInf ((fun y ↦ V (x₁, y)) '' { y | (x₁, y) ∈ Ω }) <
      parametricInf Ω V x₁ + ε := by rw [← parametricInf_def]; linarith
  have hlt₂ : sInf ((fun y ↦ V (x₂, y)) '' { y | (x₂, y) ∈ Ω }) <
      parametricInf Ω V x₂ + ε := by rw [← parametricInf_def]; linarith
  rcases exists_lt_of_csInf_lt hne₁ hlt₁ with ⟨_, ⟨y₁, hy₁, rfl⟩, hy₁_lt⟩
  rcases exists_lt_of_csInf_lt hne₂ hlt₂ with ⟨_, ⟨y₂, hy₂, rfl⟩, hy₂_lt⟩
  have hinf_le : parametricInf Ω V (a • x₁ + b • x₂) ≤ V (a • x₁ + b • x₂, a • y₁ + b • y₂) :=
    csInf_le (hbdd _ hxcomb) ⟨a • y₁ + b • y₂, hV.1 hy₁ hy₂ ha hb hab, rfl⟩
  have hconv := hV.2 hy₁ hy₂ ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv ⊢
  have ha_le := mul_le_mul_of_nonneg_left hy₁_lt.le ha
  have hb_le := mul_le_mul_of_nonneg_left hy₂_lt.le hb
  calc parametricInf Ω V (a • x₁ + b • x₂)
      ≤ a * (parametricInf Ω V x₁ + ε) + b * (parametricInf Ω V x₂ + ε) := by linarith
    _ = a * parametricInf Ω V x₁ + b * parametricInf Ω V x₂ + (a + b) * ε := by ring
    _ = a * parametricInf Ω V x₁ + b * parametricInf Ω V x₂ + ε := by rw [hab, one_mul]

/-- Attained-minimum corollary of `convexOn_parametricInf` (used in Appendix B proof of Lemma 1):
when the fiber minimum is attained for every `x ∈ parametricDom Ω`, `parametricInf Ω V` is convex
on `parametricDom Ω`. -/
theorem convexOn_parametricInf_of_exists_isLeast {Ω : Set (E₁ × E₂)} {V : E₁ × E₂ → ℝ}
    (hV : ConvexOn ℝ Ω V)
    (hmin : ∀ x ∈ parametricDom Ω, ∃ y, (x, y) ∈ Ω ∧ ∀ y', (x, y') ∈ Ω → V (x, y) ≤ V (x, y')) :
    ConvexOn ℝ (parametricDom Ω) (parametricInf Ω V) := by
  refine convexOn_parametricInf hV fun x hx ↦ ?_
  rcases hmin x hx with ⟨y, _, hle⟩
  exact ⟨V (x, y), by rintro _ ⟨y', hy', rfl⟩; exact hle y' hy'⟩

end ParametricInfConvexity

/-! ### 3. Lemma 1: Convexity, Compactness, Value Attainment, and Control Intervals -/

section ReachableSetAndValueConvexity

/-- In COPP, every stage backward reachable set `\mathcal{B}_k` is nonempty. -/
theorem backwardReachableSet_nonempty {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (k : Fin (N + 1)) :
    (P.backwardReachableSet k).Nonempty := by
  rcases hcopp.feasible with ⟨x, u, hfeas⟩
  exact ⟨x k, OppProgram.IsFeasibleTrajectory.mem_backwardReachableSet P hfeas k⟩

/-- In COPP, `\mathcal{B}_0 ∩ \mathcal{X}_0` is nonempty. -/
theorem backwardReachableSet_zero_inter_initSet_nonempty {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) :
    (P.backwardReachableSet 0 ∩ P.initSet).Nonempty := by
  rcases hcopp.feasible with ⟨x, u, hfeas⟩
  exact ⟨x 0, OppProgram.IsFeasibleTrajectory.mem_backwardReachableSet P hfeas 0,
    ((P.isFeasibleTrajectory_iff x u).1 hfeas).2.2.2.1⟩

/-- In COPP, the zero-padded lifted tail-feasible set `\widehat{\mathcal{B}}_k` is convex. -/
theorem convex_tailFeasibleSet {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (k : Fin (N + 1)) :
    Convex ℝ (P.tailFeasibleSet k) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [P.mem_tailFeasibleSet_iff] at hz₁ hz₂ ⊢
  rcases hz₁ with ⟨htail₁, hpad₁⟩
  rcases hz₂ with ⟨htail₂, hpad₂⟩
  rw [P.isTailFeasibleFrom_iff] at htail₁ htail₂ ⊢
  rcases htail₁ with ⟨hd₁, hs₁, hm₁, hterm₁⟩
  rcases htail₂ with ⟨hd₂, hs₂, hm₂, hterm₂⟩
  refine ⟨⟨fun j hj ↦ ?_, fun j hj i ↦ ?_, fun j hj m ↦ ?_, ?_⟩, fun j hj ↦ ?_⟩
  · rw [jointTrajState_combo, jointTrajState_combo, jointTrajControl_combo, hd₁ j hj, hd₂ j hj,
      map_add, map_smul, map_smul, smul_add, smul_add, add_smul, mul_smul, mul_smul]
    abel
  · rw [jointTrajState_combo]
    have hcv := (hcopp.stateCon_convex j i).2
      (mem_univ (jointTrajState z₁ j.castSucc))
      (mem_univ (jointTrajState z₂ j.castSucc)) ha hb hab
    simp only [smul_eq_mul] at hcv
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (hs₁ j hj i),
      mul_nonpos_of_nonneg_of_nonpos hb (hs₂ j hj i)]
  · rw [jointTrajState_combo, jointTrajControl_combo]
    have hcv := (hcopp.mixCon_convex j m).2
      (mem_univ (jointTrajState z₁ j.castSucc, jointTrajControl z₁ j))
      (mem_univ (jointTrajState z₂ j.castSucc, jointTrajControl z₂ j)) ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcv
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (hm₁ j hj m),
      mul_nonpos_of_nonneg_of_nonpos hb (hm₂ j hj m)]
  · rw [jointTrajState_combo]
    exact hcopp.termSet_convex hterm₁ hterm₂ ha hb hab
  · rw [jointTrajState_combo, jointTrajControl_combo, (hpad₁ j hj).1, (hpad₂ j hj).1,
      (hpad₁ j hj).2, (hpad₂ j hj).2]
    simp

/-- In COPP, `P.feasibleSetJoint` is convex. -/
theorem convex_feasibleSetJoint {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) :
    Convex ℝ P.feasibleSetJoint := by
  have heq : P.feasibleSetJoint =
      P.tailFeasibleSet 0 ∩ (jointTrajStateCLM d N 0) ⁻¹' P.initSet := by
    rw [feasibleSetJoint_eq_inter_initSet P]; ext z; simp
  rw [heq]
  exact (convex_tailFeasibleSet hcopp 0).inter
    (hcopp.initSet_convex.linear_preimage (jointTrajStateCLM d N 0).toLinearMap)

/-- **Lemma 1 (convexity of `\mathcal{B}_k`)**: in COPP, every stage backward reachable set is
convex. -/
theorem convex_backwardReachableSet {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (k : Fin (N + 1)) :
    Convex ℝ (P.backwardReachableSet k) := by
  rw [backwardReachableSet_eq_image_tailFeasibleSet P k]
  exact (convex_tailFeasibleSet hcopp k).linear_image (jointTrajStateCLM d N k).toLinearMap

/-- **Lemma 1 (compactness of `\mathcal{B}_k`)**: under `HasSmoothCompactAssumptions P`, every stage
backward reachable set is compact. -/
theorem isCompact_backwardReachableSet {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P) (k : Fin (N + 1)) :
    IsCompact (P.backwardReachableSet k) := by
  rw [backwardReachableSet_eq_image_tailFeasibleSet P k]
  exact (isCompact_tailFeasibleSet hsm k).image (jointTrajStateCLM d N k).continuous

/-- Under `HasSmoothCompactAssumptions P`, `\mathcal{B}_0 ∩ \mathcal{X}_0` is compact. -/
theorem isCompact_backwardReachableSet_zero_inter_initSet {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P) :
    IsCompact (P.backwardReachableSet 0 ∩ P.initSet) :=
  (isCompact_backwardReachableSet hsm 0).inter_right hsm.initSet_compact.isClosed

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_tailCost_joint {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P) (k : ℕ) :
    Continuous (fun z : JointTrajSpace d N ↦
      P.tailCost k (jointTrajState z) (jointTrajControl z)) := by
  simp_rw [P.tailCost_def]
  refine (continuous_finset_sum_real Finset.univ fun j _ ↦ ?_).add
    ((continuous_of_forall_isLocallyLipschitzAt hsm.termCost_locLip).comp
      (continuous_jointTrajState d N (Fin.last N)))
  split_ifs
  · exact (continuous_of_forall_isLocallyLipschitzAt (hsm.stageCost_locLip j)).comp
      ((continuous_jointTrajState d N j.castSucc).prodMk (continuous_jointTrajControl d N j))
  · exact continuous_const

private lemma exists_isLeast_tailCost {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {k : Fin (N + 1)} {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k) :
    ∃ x u, x k = z ∧ P.IsTailFeasibleFrom (k : ℕ) x u ∧
      IsLeast { c : ℝ | ∃ x' u', x' k = z ∧ P.IsTailFeasibleFrom (k : ℕ) x' u' ∧
        c = P.tailCost (k : ℕ) x' u' } (P.tailCost (k : ℕ) x u) := by
  let F : Set (JointTrajSpace d N) := P.tailFeasibleSet k ∩ { w | jointTrajState w k = z }
  have hF_comp : IsCompact F :=
    (isCompact_tailFeasibleSet hsm k).inter_right
      (isClosed_eq (continuous_jointTrajState d N k) continuous_const)
  have hF_ne : F.Nonempty := by
    rcases P.mem_backwardReachableSet_iff.1 hz with ⟨x₀, u₀, rfl, htail₀⟩
    rcases lift_to_tailFeasibleSet htail₀ with ⟨w₀, hw₀, hwk₀, _⟩
    exact ⟨w₀, hw₀, hwk₀⟩
  rcases hF_comp.exists_isMinOn hF_ne (continuous_tailCost_joint hsm (k : ℕ)).continuousOn with
    ⟨wStar, ⟨hwStar_tail, hwStar_eq⟩, hmin⟩
  have htailStar := (P.mem_tailFeasibleSet_iff.1 hwStar_tail).1
  refine ⟨jointTrajState wStar, jointTrajControl wStar, hwStar_eq, htailStar,
    ⟨⟨jointTrajState wStar, jointTrajControl wStar, hwStar_eq, htailStar, rfl⟩, ?_⟩⟩
  rintro _ ⟨x', u', hx'k, htail', rfl⟩
  rcases lift_to_tailFeasibleSet htail' with ⟨w', hw'_mem, hw'_st, hw'_cost⟩
  exact (isMinOn_iff.1 hmin w' ⟨hw'_mem, hw'_st.trans hx'k⟩).trans_eq hw'_cost

/-- Under `HasSmoothCompactAssumptions P`, for every `z ∈ \mathcal{B}_k` the optimal cost-to-go
`P.valueFunction k z` is attained by a tail-feasible trajectory starting at `x k = z`. -/
theorem exists_tailFeasible_eq_valueFunction {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {k : Fin (N + 1)} {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k) :
    ∃ x u, x k = z ∧ P.IsTailFeasibleFrom (k : ℕ) x u ∧
      P.tailCost (k : ℕ) x u = P.valueFunction k z := by
  rcases exists_isLeast_tailCost hsm hz with ⟨x, u, hxk, htail, hleast⟩
  exact ⟨x, u, hxk, htail, P.valueFunction_def k z ▸ hleast.csInf_eq.symm⟩

/-- Under `HasSmoothCompactAssumptions P`, `P.valueFunction k (x k)` bounds `P.tailCost k x u`
from below for every tail-feasible trajectory `(x, u)`. -/
theorem valueFunction_le_tailCost {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P) (k : Fin (N + 1))
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (htail : P.IsTailFeasibleFrom (k : ℕ) x u) :
    P.valueFunction k (x k) ≤ P.tailCost (k : ℕ) x u := by
  have hmem := OppProgram.IsTailFeasibleFrom.mem_backwardReachableSet P htail
  rcases exists_isLeast_tailCost hsm hmem with ⟨_, _, _, _, hleast⟩
  rw [P.valueFunction_def, hleast.csInf_eq]
  exact hleast.2 ⟨x, u, rfl, htail, rfl⟩

/-- Under `HasSmoothCompactAssumptions P` and feasibility, `P` admits a globally optimal trajectory
attaining `P.optimalValue`. -/
theorem exists_isGlobalOptimalTrajectory_of_feasible {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    (hfeas : ∃ x u, P.IsFeasibleTrajectory x u) :
    ∃ x u, P.IsGlobalOptimalTrajectory x u ∧ P.totalCost x u = P.optimalValue := by
  have hne : P.feasibleSetJoint.Nonempty := by
    rcases hfeas with ⟨x₀, u₀, hf₀⟩
    refine ⟨jointTrajMk x₀ u₀, ?_⟩
    rw [P.mem_feasibleSetJoint_iff, jointTrajState_jointTrajMk_eq, jointTrajControl_jointTrajMk_eq]
    exact hf₀
  have hcont : Continuous (fun z : JointTrajSpace d N ↦
      P.totalCost (jointTrajState z) (jointTrajControl z)) := by
    simpa only [P.tailCost_zero] using continuous_tailCost_joint hsm 0
  rcases (isCompact_feasibleSetJoint hsm).exists_isMinOn hne hcont.continuousOn with
    ⟨wStar, hwStar, hmin⟩
  have hfeasStar : P.IsFeasibleTrajectory (jointTrajState wStar) (jointTrajControl wStar) :=
    P.mem_feasibleSetJoint_iff.1 hwStar
  have hleStar : ∀ x' u', P.IsFeasibleTrajectory x' u' →
      P.totalCost (jointTrajState wStar) (jointTrajControl wStar) ≤ P.totalCost x' u' := by
    intro x' u' hf'
    have hmem' : jointTrajMk x' u' ∈ P.feasibleSetJoint := by
      rw [P.mem_feasibleSetJoint_iff, jointTrajState_jointTrajMk_eq,
        jointTrajControl_jointTrajMk_eq]
      exact hf'
    have hle := isMinOn_iff.1 hmin (jointTrajMk x' u') hmem'
    simpa only [jointTrajState_jointTrajMk_eq, jointTrajControl_jointTrajMk_eq] using hle
  refine ⟨jointTrajState wStar, jointTrajControl wStar,
    (P.isGlobalOptimalTrajectory_iff _ _).2 ⟨hfeasStar, hleStar⟩, ?_⟩
  rw [P.optimalValue_def]
  symm
  exact IsLeast.csInf_eq ⟨⟨_, _, hfeasStar, rfl⟩,
    by rintro _ ⟨x', u', hf', rfl⟩; exact hleStar x' u' hf'⟩

/-- Every COPP instance admits a globally optimal trajectory attaining `P.optimalValue`. -/
theorem exists_isGlobalOptimalTrajectory {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) :
    ∃ x u, P.IsGlobalOptimalTrajectory x u ∧ P.totalCost x u = P.optimalValue :=
  exists_isGlobalOptimalTrajectory_of_feasible hcopp.toHasSmoothCompactAssumptions hcopp.feasible

/-- Under `HasSmoothCompactAssumptions P`, `P.optimalValue` bounds every feasible trajectory cost
from below. -/
theorem optimalValue_le_totalCost {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hfeas : P.IsFeasibleTrajectory x u) :
    P.optimalValue ≤ P.totalCost x u := by
  rcases exists_isGlobalOptimalTrajectory_of_feasible hsm ⟨x, u, hfeas⟩ with
    ⟨xStar, uStar, hopt, hval⟩
  rw [← hval]
  exact ((P.isGlobalOptimalTrajectory_iff xStar uStar).1 hopt).2 x u hfeas

/-- Under `HasSmoothCompactAssumptions P`, a feasible trajectory `(x, u)` attains `P.optimalValue`
if and only if it is globally optimal. -/
theorem totalCost_eq_optimalValue_iff_isGlobalOptimalTrajectory {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hfeas : P.IsFeasibleTrajectory x u) :
    P.totalCost x u = P.optimalValue ↔ P.IsGlobalOptimalTrajectory x u := by
  rw [P.isGlobalOptimalTrajectory_iff]
  refine ⟨fun heq ↦ ⟨hfeas, fun x' u' hf' ↦ heq ▸ optimalValue_le_totalCost hsm hf'⟩, ?_⟩
  rintro ⟨hf, hle⟩
  rw [P.optimalValue_def]; symm
  exact IsLeast.csInf_eq ⟨⟨x, u, hf, rfl⟩, by rintro _ ⟨x', u', hf', rfl⟩; exact hle x' u' hf'⟩

/-- Equivalence with the strict `k < j` state-constraint indexing in `eq:def_value_function`
(Eq. (6c), `document.tex:394`): for any `z ∈ \mathcal{B}_k`, `P.stateCon k z ≤ 0` already holds
at stage `k`, so requiring state constraints only for `(k : ℕ) < (j : ℕ)` yields the identical
value `P.valueFunction k z`. -/
theorem valueFunction_eq_sInf_strict_stateCon {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} {k : Fin (N + 1)}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k) :
    P.valueFunction k z =
      sInf { c : ℝ | ∃ x u, x k = z ∧
        (∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
          x j.succ = P.dynMat j (x j.castSucc) + u j • P.dynVec j) ∧
        (∀ j : Fin N, (k : ℕ) < (j : ℕ) → ∀ i : ιf j, P.stateCon j (x j.castSucc) i ≤ 0) ∧
        (∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) → ∀ m : ιh j, P.mixCon j (x j.castSucc) (u j) m ≤ 0) ∧
        x (Fin.last N) ∈ P.termSet ∧ c = P.tailCost (k : ℕ) x u } := by
  rw [P.valueFunction_def]; congr 1; ext c
  simp only [mem_ofPred_eq, P.isTailFeasibleFrom_iff]
  refine exists_congr fun x ↦ exists_congr fun u ↦ and_congr_right fun hxk ↦
    ⟨fun ⟨⟨hd, hs, hm, hterm⟩, hc⟩ ↦ ⟨hd, fun j hj ↦ hs j hj.le, hm, hterm, hc⟩,
     fun ⟨hd, hs, hm, hterm, hc⟩ ↦ ⟨⟨hd, fun j hj i ↦ ?_, hm, hterm⟩, hc⟩⟩
  rcases eq_or_lt_of_le hj with hjk | hjk
  · have hkeq : k = j.castSucc := Fin.ext (by simpa using hjk)
    subst hkeq; rw [hxk]
    exact ((P.mem_backwardReachableSet_castSucc_iff j z).1 hz).1 i
  · exact hs j hjk i

private lemma convexOn_tailCost_joint {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (k : ℕ) :
    ConvexOn ℝ Set.univ (fun z : JointTrajSpace d N ↦
      P.tailCost k (jointTrajState z) (jointTrajControl z)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [P.tailCost_def, smul_eq_mul]
  have hsum : (∑ j : Fin N, if k ≤ (j : ℕ) then
      P.stageCost j (jointTrajState (a • z₁ + b • z₂) j.castSucc)
        (jointTrajControl (a • z₁ + b • z₂) j) else 0) ≤
      a * (∑ j : Fin N, if k ≤ (j : ℕ) then
        P.stageCost j (jointTrajState z₁ j.castSucc) (jointTrajControl z₁ j) else 0) +
      b * (∑ j : Fin N, if k ≤ (j : ℕ) then
        P.stageCost j (jointTrajState z₂ j.castSucc) (jointTrajControl z₂ j) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · rw [jointTrajState_combo, jointTrajControl_combo]
      have hcv := (hcopp.stageCost_convex j).2
        (mem_univ (jointTrajState z₁ j.castSucc, jointTrajControl z₁ j))
        (mem_univ (jointTrajState z₂ j.castSucc, jointTrajControl z₂ j)) ha hb hab
      simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hcv
    · simp
  have hterm : P.termCost (jointTrajState (a • z₁ + b • z₂) (Fin.last N)) ≤
      a * P.termCost (jointTrajState z₁ (Fin.last N)) +
        b * P.termCost (jointTrajState z₂ (Fin.last N)) := by
    rw [jointTrajState_combo]
    simpa [smul_eq_mul] using
      hcopp.termCost_convex.2 (mem_univ (jointTrajState z₁ (Fin.last N)))
        (mem_univ (jointTrajState z₂ (Fin.last N))) ha hb hab
  linarith

/-- **Lemma 1 (convexity of `V_k^\star`)**: in COPP, the optimal value function
`P.valueFunction k` is convex on `P.backwardReachableSet k` (via
`convexOn_parametricInf_of_exists_isLeast`, Appendix B / Boyd & Vandenberghe, Sec. 3.2.5). -/
theorem convexOn_valueFunction {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (k : Fin (N + 1)) :
    ConvexOn ℝ (P.backwardReachableSet k) (P.valueFunction k) := by
  let Ω : Set (EuclideanSpace ℝ (Fin d) × JointTrajSpace d N) :=
    { p | p.2 ∈ P.tailFeasibleSet k ∧ jointTrajState p.2 k = p.1 }
  let V : EuclideanSpace ℝ (Fin d) × JointTrajSpace d N → ℝ :=
    fun p ↦ P.tailCost (k : ℕ) (jointTrajState p.2) (jointTrajControl p.2)
  have hΩ_conv : Convex ℝ Ω := by
    rintro ⟨x₁, w₁⟩ ⟨hw₁, hx₁⟩ ⟨x₂, w₂⟩ ⟨hw₂, hx₂⟩ a b ha hb hab
    dsimp only at hw₁ hx₁ hw₂ hx₂
    refine ⟨convex_tailFeasibleSet hcopp k hw₁ hw₂ ha hb hab, ?_⟩
    change jointTrajState (a • w₁ + b • w₂) k = a • x₁ + b • x₂
    rw [jointTrajState_combo, hx₁, hx₂]
  have hV_conv : ConvexOn ℝ Ω V :=
    ⟨hΩ_conv, fun p₁ _ p₂ _ a b ha hb hab ↦ by
      simpa [V, Prod.smul_mk, Prod.mk_add_mk] using
        (convexOn_tailCost_joint hcopp (k : ℕ)).2 (mem_univ p₁.2) (mem_univ p₂.2) ha hb hab⟩
  have hdom : parametricDom Ω = P.backwardReachableSet k := by
    ext z; simp [parametricDom_def, Ω, backwardReachableSet_eq_image_tailFeasibleSet P k]
  have hmin : ∀ z ∈ parametricDom Ω,
      ∃ w, (z, w) ∈ Ω ∧ ∀ w', (z, w') ∈ Ω → V (z, w) ≤ V (z, w') := by
    intro z hz; rw [hdom] at hz
    rcases exists_isLeast_tailCost hcopp.toHasSmoothCompactAssumptions hz with
      ⟨x, u, hxk, htail, hleast⟩
    rcases lift_to_tailFeasibleSet htail with ⟨w, hw_mem, hw_st, hw_cost⟩
    refine ⟨w, ⟨hw_mem, hw_st.trans hxk⟩, fun w' ⟨hw'_mem, hw'_st⟩ ↦ ?_⟩
    exact hw_cost.le.trans (hleast.2 ⟨jointTrajState w', jointTrajControl w', hw'_st,
      (P.mem_tailFeasibleSet_iff.1 hw'_mem).1, rfl⟩)
  have hfun : parametricInf Ω V = P.valueFunction k := by
    ext z; rw [parametricInf_def, P.valueFunction_def]; congr 1; ext c
    simp only [Set.mem_image, mem_ofPred_eq, Ω, V]
    refine ⟨fun ⟨w, ⟨hw_mem, hw_st⟩, hcw⟩ ↦
      ⟨jointTrajState w, jointTrajControl w, hw_st, (P.mem_tailFeasibleSet_iff.1 hw_mem).1,
        hcw.symm⟩, ?_⟩
    rintro ⟨x, u, hxk, htail, rfl⟩
    rcases lift_to_tailFeasibleSet htail with ⟨w, hw_mem, hw_st, hw_cost⟩
    exact ⟨w, ⟨hw_mem, hw_st.trans hxk⟩, hw_cost⟩
  rw [← hdom, ← hfun]
  exact convexOn_parametricInf_of_exists_isLeast hV_conv hmin

/-- **Lemma 1 (convexity of `\mathcal{C}_k(z)`)**: in COPP, the admissible control set is convex at
every state `z`. -/
theorem convex_admissibleControlSet {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) (k : Fin N) (z : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (P.admissibleControlSet k z) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [P.mem_admissibleControlSet_iff] at hu₁ hu₂ ⊢
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hpair : (z, a • u₁ + b • u₂) = a • (z, u₁) + b • (z, u₂) := by
      ext i
      · change z.ofLp i = a * z.ofLp i + b * z.ofLp i; rw [← add_mul, hab, one_mul]
      · rfl
    have hcv := (hcopp.mixCon_convex k j).2 (mem_univ (z, u₁)) (mem_univ (z, u₂)) ha hb hab
    rw [← hpair] at hcv; simp only [smul_eq_mul] at hcv ⊢
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (hu₁.1 j),
      mul_nonpos_of_nonneg_of_nonpos hb (hu₂.1 j)]
  · have hlin : P.dynMat k z + (a • u₁ + b • u₂) • P.dynVec k =
        a • (P.dynMat k z + u₁ • P.dynVec k) + b • (P.dynMat k z + u₂ • P.dynVec k) := by
      have hz_eq : P.dynMat k z = a • P.dynMat k z + b • P.dynMat k z := by
        rw [← add_smul, hab, one_smul]
      nth_rw 1 [hz_eq]
      rw [add_smul, smul_add, smul_add, smul_smul, smul_smul, smul_eq_mul, smul_eq_mul]; abel
    rw [hlin]
    exact convex_backwardReachableSet hcopp k.succ hu₁.2 hu₂.2 ha hb hab

/-- **Lemma 1 (compactness of `\mathcal{C}_k(z)`)**: under `HasSmoothCompactAssumptions P`, for any
`z ∈ \mathcal{B}_k`, `P.admissibleControlSet k z` is compact in `ℝ`. -/
theorem isCompact_admissibleControlSet {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {k : Fin N} {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k.castSucc) :
    IsCompact (P.admissibleControlSet k z) := by
  have hstate := ((P.mem_backwardReachableSet_castSucc_iff k z).1 hz).1
  have hclosed_mix : IsClosed { u : ℝ | ∀ j : ιh k, P.mixCon k z u j ≤ 0 } := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun j ↦ ?_
    have hc : Continuous (fun u : ℝ ↦ P.mixCon k z u j) :=
      (continuous_of_forall_isLocallyLipschitzAt (hsm.mixCon_locLip k j)).comp
        (continuous_const.prodMk continuous_id)
    exact isClosed_le hc continuous_const
  have hclosed_next : IsClosed
      { u : ℝ | P.dynMat k z + u • P.dynVec k ∈ P.backwardReachableSet k.succ } :=
    (isCompact_backwardReachableSet hsm k.succ).isClosed.preimage
      (continuous_const.add (continuous_id.smul continuous_const))
  have hclosed : IsClosed (P.admissibleControlSet k z) := by
    rw [P.admissibleControlSet_def]; exact hclosed_mix.inter hclosed_next
  refine IsCompact.of_isClosed_subset ((hsm.stageSet_compact k).image continuous_snd) hclosed ?_
  intro u hu; rw [P.mem_admissibleControlSet_iff] at hu
  exact ⟨(z, u), ⟨hstate, hu.1⟩, rfl⟩

/-- **Lemma 1 (closed interval characterization of `\mathcal{C}_k(z)`)**: in COPP, for every
`z ∈ \mathcal{B}_k`, `\mathcal{C}_k(z) = [sInf \mathcal{C}_k(z), sSup \mathcal{C}_k(z)]` with
`sInf ≤ sSup`. -/
theorem admissibleControlSet_eq_Icc_sInf_sSup {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {k : Fin N} {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k.castSucc) :
    sInf (P.admissibleControlSet k z) ≤ sSup (P.admissibleControlSet k z) ∧
      P.admissibleControlSet k z =
        Set.Icc (sInf (P.admissibleControlSet k z)) (sSup (P.admissibleControlSet k z)) := by
  have hne := ((P.mem_backwardReachableSet_castSucc_iff k z).1 hz).2
  have hcomp := isCompact_admissibleControlSet hcopp.toHasSmoothCompactAssumptions hz
  have hconv := convex_admissibleControlSet hcopp k z
  refine ⟨csInf_le hcomp.bddBelow (hcomp.sSup_mem hne), Subset.antisymm
    (fun u hu ↦ ⟨csInf_le hcomp.bddBelow hu, le_csSup hcomp.bddAbove hu⟩)
    (hconv.ordConnected.out (hcomp.sInf_mem hne) (hcomp.sSup_mem hne))⟩

/-- **Lemma 1 (`\mathcal{C}_k(z) = [a, b]`)**: in COPP, for every `z ∈ \mathcal{B}_k`, the
admissible control set is a nonempty closed interval (or singleton when `a = b`). -/
theorem admissibleControlSet_eq_Icc {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    {k : Fin N} {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k.castSucc) :
    ∃ a b : ℝ, a ≤ b ∧ P.admissibleControlSet k z = Set.Icc a b := by
  rcases admissibleControlSet_eq_Icc_sInf_sSup hcopp hz with ⟨hle, heq⟩
  exact ⟨sInf (P.admissibleControlSet k z), sSup (P.admissibleControlSet k z), hle, heq⟩

end ReachableSetAndValueConvexity

/-! ### 4. Bellman Optimality Equation & Principle of Optimality (Eq. 7) -/

section BellmanOptimality

private lemma splice_tailFeasible {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} {k : Fin N} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ P.backwardReachableSet k.castSucc) {u₀ : ℝ}
    (hu₀ : u₀ ∈ P.admissibleControlSet k z)
    {x' : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u' : Fin N → ℝ}
    (hx's : x' k.succ = P.dynMat k z + u₀ • P.dynVec k)
    (htail' : P.IsTailFeasibleFrom (k.succ : ℕ) x' u') :
    ∃ x u, x k.castSucc = z ∧ P.IsTailFeasibleFrom (k.castSucc : ℕ) x u ∧
      P.tailCost (k.castSucc : ℕ) x u =
        P.stageCost k z u₀ + P.tailCost (k.succ : ℕ) x' u' := by
  classical
  have hstate := ((P.mem_backwardReachableSet_castSucc_iff k z).1 hz).1
  have hmix := (P.mem_admissibleControlSet_iff.1 hu₀).1
  rcases (P.isTailFeasibleFrom_iff _ _ _).1 htail' with ⟨hd', hs', hm', hterm'⟩
  let x : Fin (N + 1) → EuclideanSpace ℝ (Fin d) := fun t ↦ if t = k.castSucc then z else x' t
  let u : Fin N → ℝ := fun j ↦ if j = k then u₀ else u' j
  have hneq_cs_succ : k.succ ≠ k.castSucc := Fin.ne_of_gt (by simp [Fin.lt_def])
  have hxk : x k.castSucc = z := by simp [x]
  have hlast : x (Fin.last N) = x' (Fin.last N) := by
    simp [x, show Fin.last N ≠ k.castSucc from Fin.ne_of_gt (by simp [Fin.lt_def])]
  have hgt : ∀ {j : Fin N}, (k : ℕ) < (j : ℕ) →
      j ≠ k ∧ j.castSucc ≠ k.castSucc ∧ j.succ ≠ k.castSucc := fun {j} hjk ↦
    ⟨fun h ↦ absurd (congrArg Fin.val h) hjk.ne',
     fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
     fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
  refine ⟨x, u, hxk, (P.isTailFeasibleFrom_iff _ _ _).2
    ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, hlast ▸ hterm'⟩, ?_⟩
  · rcases eq_or_lt_of_le (show (k : ℕ) ≤ (j : ℕ) by simpa using hj) with hjk | hjk
    · rcases Fin.ext hjk.symm with rfl
      rw [show x j.succ = x' j.succ by simp [x, hneq_cs_succ], hx's, hxk]; simp [u]
    · rcases hgt hjk with ⟨h1, h2, h3⟩; simp only [x, u, h1, h2, h3, ↓reduceIte]; exact hd' j hjk
  · rcases eq_or_lt_of_le (show (k : ℕ) ≤ (j : ℕ) by simpa using hj) with hjk | hjk
    · rcases Fin.ext hjk.symm with rfl; rw [hxk]; exact hstate
    · rcases hgt hjk with ⟨_, h2, _⟩; simp only [x, h2, ↓reduceIte]; exact hs' j hjk
  · rcases eq_or_lt_of_le (show (k : ℕ) ≤ (j : ℕ) by simpa using hj) with hjk | hjk
    · rcases Fin.ext hjk.symm with rfl; rw [hxk]; simp [u, hmix]
    · rcases hgt hjk with ⟨h1, h2, _⟩; simp only [x, u, h1, h2, ↓reduceIte]; exact hm' j hjk
  · have hsplit := P.tailCost_succ_of_lt k.isLt x u
    simp only [Fin.eta, hxk] at hsplit
    rw [Fin.val_castSucc, hsplit, show u k = u₀ by simp [u]]
    congr 1; rw [P.tailCost_def, P.tailCost_def, Fin.val_succ, hlast]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (k : ℕ) + 1 ≤ (j : ℕ)
    · rcases hgt (Nat.lt_of_succ_le hj) with ⟨h1, h2, _⟩; simp [hj, x, u, h1, h2]
    · simp [hj]

private lemma exists_isLeast_bellman {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {k : Fin N} {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k.castSucc) :
    ∃ u ∈ P.admissibleControlSet k z,
      P.stageCost k z u + P.valueFunction k.succ (P.dynMat k z + u • P.dynVec k) =
        P.valueFunction k.castSucc z ∧
      IsLeast ((fun v ↦ P.stageCost k z v +
        P.valueFunction k.succ (P.dynMat k z + v • P.dynVec k)) '' P.admissibleControlSet k z)
        (P.valueFunction k.castSucc z) := by
  have hle_all : ∀ v ∈ P.admissibleControlSet k z,
      P.valueFunction k.castSucc z ≤
        P.stageCost k z v + P.valueFunction k.succ (P.dynMat k z + v • P.dynVec k) := by
    intro v hv
    rcases exists_tailFeasible_eq_valueFunction hsm (P.mem_admissibleControlSet_iff.1 hv).2 with
      ⟨x', u', hx's, htail', hcost'⟩
    rcases splice_tailFeasible hz hv hx's htail' with ⟨x, u, hxk, htail, hcost⟩
    calc P.valueFunction k.castSucc z
        = P.valueFunction k.castSucc (x k.castSucc) := by rw [hxk]
      _ ≤ P.tailCost (k.castSucc : ℕ) x u := valueFunction_le_tailCost hsm k.castSucc htail
      _ = P.stageCost k z v + P.valueFunction k.succ (P.dynMat k z + v • P.dynVec k) := by
          rw [hcost, hcost']
  rcases exists_tailFeasible_eq_valueFunction hsm hz with ⟨xStar, uStar, hxStar, htailStar, hval⟩
  rcases (P.isTailFeasibleFrom_iff _ _ _).1 htailStar with ⟨hdStar, _, hmStar, _⟩
  have hle_k : (k.castSucc : ℕ) ≤ (k : ℕ) := by simp
  have hdyn_k : xStar k.succ = P.dynMat k z + uStar k • P.dynVec k := by
    simpa [hxStar] using hdStar k hle_k
  have htail_succ : P.IsTailFeasibleFrom (k.succ : ℕ) xStar uStar := by
    simpa [Fin.val_succ] using OppProgram.IsTailFeasibleFrom.step_of_lt P htailStar
  have huStar : uStar k ∈ P.admissibleControlSet k z := by
    rw [P.mem_admissibleControlSet_iff]
    refine ⟨by simpa [hxStar] using hmStar k hle_k, ?_⟩
    rw [← hdyn_k]
    exact OppProgram.IsTailFeasibleFrom.mem_backwardReachableSet P htail_succ
  have hge : P.stageCost k z (uStar k) +
      P.valueFunction k.succ (P.dynMat k z + uStar k • P.dynVec k) ≤
      P.valueFunction k.castSucc z := by
    have hv_succ := valueFunction_le_tailCost hsm k.succ htail_succ
    have hsp := P.tailCost_succ_of_lt k.isLt xStar uStar
    simp only [Fin.eta, hxStar] at hsp
    rw [← hdyn_k, ← hval, Fin.val_castSucc, hsp]
    rw [Fin.val_succ] at hv_succ
    linarith
  have heq := le_antisymm hge (hle_all (uStar k) huStar)
  refine ⟨uStar k, huStar, heq, ⟨⟨uStar k, huStar, heq⟩, ?_⟩⟩
  rintro _ ⟨v, hv, rfl⟩; exact hle_all v hv

/-- Attainment of an optimal stage control in Bellman's equation (Eq. 7): under
`HasSmoothCompactAssumptions P`, for every `z ∈ \mathcal{B}_k`, there exists
`u ∈ \mathcal{C}_k(z)` achieving
`V_k^\star(z) = L_k(z, u) + V_{k+1}^\star(A_k z + u b_k)`. -/
theorem exists_mem_admissibleControlSet_eq_valueFunction {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {k : Fin N} {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k.castSucc) :
    ∃ u ∈ P.admissibleControlSet k z,
      P.stageCost k z u + P.valueFunction k.succ (P.dynMat k z + u • P.dynVec k) =
        P.valueFunction k.castSucc z := by
  rcases exists_isLeast_bellman hsm hz with ⟨u, hu, heq, _⟩; exact ⟨u, hu, heq⟩

/-- **Bellman Optimality Equation (Eq. 7, `eq:bellman_value_function`)**: under
`HasSmoothCompactAssumptions P`, for every `k : Fin N` and `z ∈ \mathcal{B}_k`,
`V_k^\star(z) = \inf_{u ∈ \mathcal{C}_k(z)} [L_k(z, u) + V_{k+1}^\star(A_k z + u b_k)]`. -/
theorem valueFunction_castSucc_eq_sInf {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {k : Fin N} {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ P.backwardReachableSet k.castSucc) :
    P.valueFunction k.castSucc z =
      sInf ((fun u ↦ P.stageCost k z u +
        P.valueFunction k.succ (P.dynMat k z + u • P.dynVec k)) '' P.admissibleControlSet k z) := by
  rcases exists_isLeast_bellman hsm hz with ⟨_, _, _, hleast⟩; exact hleast.csInf_eq.symm

private lemma sum_sub_castSucc_succ :
    ∀ {N : ℕ} (f : Fin (N + 1) → ℝ),
      (∑ k : Fin N, (f k.castSucc - f k.succ)) = f 0 - f (Fin.last N)
  | 0, f => by simp [Fin.last]
  | N + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_sub_castSucc_succ (N := N) (fun t ↦ f t.castSucc)
      have hcongr : (∑ i : Fin N, (f i.castSucc.castSucc - f i.castSucc.succ)) =
          ∑ i : Fin N, (f i.castSucc.castSucc - f i.succ.castSucc) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
      rw [hcongr, ih]; simp only [Fin.castSucc_zero, Fin.succ_last]; linarith

/-- Under `HasSmoothCompactAssumptions P` and feasibility, the globally optimal cost equals
`\inf_{x_0 ∈ \mathcal{B}_0 ∩ \mathcal{X}_0} V_0^\star(x_0)`. -/
theorem optimalValue_eq_sInf_valueFunction_zero {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    (hfeas : ∃ x u, P.IsFeasibleTrajectory x u) :
    P.optimalValue = sInf (P.valueFunction 0 '' (P.backwardReachableSet 0 ∩ P.initSet)) := by
  rcases exists_isGlobalOptimalTrajectory_of_feasible hsm hfeas with ⟨xStar, uStar, hopt, hval⟩
  have hfStar := ((P.isGlobalOptimalTrajectory_iff xStar uStar).1 hopt).1
  have hx0 : xStar 0 ∈ P.backwardReachableSet 0 ∩ P.initSet :=
    ⟨OppProgram.IsFeasibleTrajectory.mem_backwardReachableSet P hfStar 0,
      ((P.isFeasibleTrajectory_iff xStar uStar).1 hfStar).2.2.2.1⟩
  have hle_all : ∀ z ∈ P.backwardReachableSet 0 ∩ P.initSet,
      P.optimalValue ≤ P.valueFunction 0 z := by
    rintro z ⟨hzB, hzI⟩
    rcases exists_tailFeasible_eq_valueFunction hsm hzB with ⟨x, u, hxk, htail, hcost⟩
    rw [Fin.val_zero] at htail hcost
    have hf := (P.isTailFeasibleFrom_zero_iff x u).2 ⟨htail, hxk ▸ hzI⟩
    calc P.optimalValue ≤ P.totalCost x u := optimalValue_le_totalCost hsm hf
      _ = P.valueFunction 0 z := by rw [← P.tailCost_zero, hcost]
  have hge0 : P.valueFunction 0 (xStar 0) ≤ P.optimalValue := by
    have htail0 : P.IsTailFeasibleFrom ((0 : Fin (N + 1)) : ℕ) xStar uStar := by
      rw [Fin.val_zero]; exact ((P.isTailFeasibleFrom_zero_iff xStar uStar).1 hfStar).1
    calc P.valueFunction 0 (xStar 0) ≤ P.tailCost ((0 : Fin (N + 1)) : ℕ) xStar uStar :=
          valueFunction_le_tailCost hsm 0 htail0
      _ = P.optimalValue := by rw [Fin.val_zero, P.tailCost_zero, hval]
  symm
  refine IsLeast.csInf_eq ⟨⟨xStar 0, hx0, le_antisymm hge0 (hle_all _ hx0)⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; exact hle_all z hz

/-- **Bellman's Principle of Optimality (sufficiency, Sec. 2.3)**: if
`x 0 ∈ \mathcal{B}_0 ∩ \mathcal{X}_0` minimizes `V_0^\star` on `\mathcal{B}_0 ∩ \mathcal{X}_0`
and each `u k ∈ \mathcal{C}_k(x_k)` attains
`V_k^\star(x_k) = L_k(x_k, u_k) + V_{k+1}^\star(x_{k+1})` along
`x_{k+1} = A_k x_k + u_k b_k`, then `(x, u)` is globally optimal for `P`. -/
theorem isGlobalOptimalTrajectory_of_bellman_greedy {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hx0 : x 0 ∈ P.backwardReachableSet 0 ∩ P.initSet)
    (hmin0 : ∀ z ∈ P.backwardReachableSet 0 ∩ P.initSet,
      P.valueFunction 0 (x 0) ≤ P.valueFunction 0 z)
    (hu : ∀ k : Fin N, u k ∈ P.admissibleControlSet k (x k.castSucc))
    (hdyn : ∀ k : Fin N, x k.succ = P.dynMat k (x k.castSucc) + u k • P.dynVec k)
    (hbell : ∀ k : Fin N, P.valueFunction k.castSucc (x k.castSucc) =
      P.stageCost k (x k.castSucc) (u k) + P.valueFunction k.succ (x k.succ)) :
    P.IsGlobalOptimalTrajectory x u := by
  have hfeas := (isFeasibleTrajectory_iff_forward_propagation P x u).2 ⟨hx0, fun k ↦ ⟨hu k, hdyn k⟩⟩
  have hterm := ((P.isFeasibleTrajectory_iff x u).1 hfeas).2.2.2.2
  have htel : P.totalCost x u = P.valueFunction 0 (x 0) := by
    have hcongr : (∑ k : Fin N, P.stageCost k (x k.castSucc) (u k)) =
        ∑ k : Fin N, (P.valueFunction k.castSucc (x k.castSucc) -
          P.valueFunction k.succ (x k.succ)) :=
      Finset.sum_congr rfl fun k _ ↦ by linarith [hbell k]
    rw [P.totalCost_def, hcongr, sum_sub_castSucc_succ (fun t ↦ P.valueFunction t (x t)),
      P.valueFunction_last hterm]
    ring
  rw [P.isGlobalOptimalTrajectory_iff]
  refine ⟨hfeas, fun x' u' hf' ↦ ?_⟩
  have hx'0 : x' 0 ∈ P.backwardReachableSet 0 ∩ P.initSet :=
    ⟨OppProgram.IsFeasibleTrajectory.mem_backwardReachableSet P hf' 0,
      ((P.isFeasibleTrajectory_iff x' u').1 hf').2.2.2.1⟩
  have htail' : P.IsTailFeasibleFrom ((0 : Fin (N + 1)) : ℕ) x' u' := by
    rw [Fin.val_zero]; exact ((P.isTailFeasibleFrom_zero_iff x' u').1 hf').1
  calc P.totalCost x u = P.valueFunction 0 (x 0) := htel
    _ ≤ P.valueFunction 0 (x' 0) := hmin0 (x' 0) hx'0
    _ ≤ P.tailCost ((0 : Fin (N + 1)) : ℕ) x' u' := valueFunction_le_tailCost hsm 0 htail'
    _ = P.totalCost x' u' := by rw [Fin.val_zero, P.tailCost_zero]

/-- **Bellman's Principle of Optimality (full characterization, Fig. 1(b))**: under
`HasSmoothCompactAssumptions P`, `(x, u)` is globally optimal if and only if it is generated by
greedy forward propagation on `V_k^\star`. -/
theorem isGlobalOptimalTrajectory_iff_bellman_greedy {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    P.IsGlobalOptimalTrajectory x u ↔
      x 0 ∈ P.backwardReachableSet 0 ∩ P.initSet ∧
      (∀ z ∈ P.backwardReachableSet 0 ∩ P.initSet,
        P.valueFunction 0 (x 0) ≤ P.valueFunction 0 z) ∧
      (∀ k : Fin N, u k ∈ P.admissibleControlSet k (x k.castSucc)) ∧
      (∀ k : Fin N, x k.succ = P.dynMat k (x k.castSucc) + u k • P.dynVec k) ∧
      (∀ k : Fin N, P.valueFunction k.castSucc (x k.castSucc) =
        P.stageCost k (x k.castSucc) (u k) + P.valueFunction k.succ (x k.succ)) := by
  refine ⟨fun hopt ↦ ?_, fun ⟨hx0, hmin0, hu, hdyn, hbell⟩ ↦
    isGlobalOptimalTrajectory_of_bellman_greedy hsm hx0 hmin0 hu hdyn hbell⟩
  rcases (P.isGlobalOptimalTrajectory_iff x u).1 hopt with ⟨hfeas, hopt_le⟩
  rcases (P.isFeasibleTrajectory_iff x u).1 hfeas with ⟨hdF, hsF, hmF, _, htermF⟩
  rcases (isFeasibleTrajectory_iff_forward_propagation P x u).1 hfeas with ⟨hx0, hfp⟩
  have htail0 : P.IsTailFeasibleFrom ((0 : Fin (N + 1)) : ℕ) x u :=
    (P.isTailFeasibleFrom_iff _ _ _).2 ⟨fun j _ ↦ hdF j, fun j _ ↦ hsF j, fun j _ ↦ hmF j, htermF⟩
  have hv0_le : P.valueFunction 0 (x 0) ≤ P.totalCost x u := by
    simpa [Fin.val_zero, P.tailCost_zero] using valueFunction_le_tailCost hsm 0 htail0
  have hcost_le_v0 : ∀ z ∈ P.backwardReachableSet 0 ∩ P.initSet,
      P.totalCost x u ≤ P.valueFunction 0 z := by
    rintro z ⟨hzB, hzI⟩
    rcases exists_tailFeasible_eq_valueFunction hsm hzB with ⟨x', u', hx'0, htail', hcost'⟩
    rw [Fin.val_zero] at htail' hcost'
    exact (hopt_le x' u' ((P.isTailFeasibleFrom_zero_iff x' u').2 ⟨htail', hx'0 ▸ hzI⟩)).trans_eq
      (by rw [← P.tailCost_zero, hcost'])
  have hv0_eq : P.valueFunction 0 (x 0) = P.totalCost x u := le_antisymm hv0_le (hcost_le_v0 _ hx0)
  have hstep_le : ∀ k : Fin N,
      P.valueFunction k.castSucc (x k.castSucc) - P.valueFunction k.succ (x k.succ) ≤
        P.stageCost k (x k.castSucc) (u k) := by
    intro k
    have hmemk := OppProgram.IsFeasibleTrajectory.mem_backwardReachableSet P hfeas k.castSucc
    rcases exists_isLeast_bellman hsm hmemk with ⟨_, _, _, hleast⟩
    have hle := hleast.2 ⟨u k, (hfp k).1, rfl⟩
    dsimp only at hle; rw [← (hfp k).2] at hle; linarith
  have hsum_eq : (∑ k : Fin N, (P.valueFunction k.castSucc (x k.castSucc) -
        P.valueFunction k.succ (x k.succ))) =
      ∑ k : Fin N, P.stageCost k (x k.castSucc) (u k) := by
    rw [sum_sub_castSucc_succ (fun t ↦ P.valueFunction t (x t)), hv0_eq,
      P.valueFunction_last htermF, P.totalCost_def]; ring
  have hbell : ∀ k : Fin N, P.valueFunction k.castSucc (x k.castSucc) =
      P.stageCost k (x k.castSucc) (u k) + P.valueFunction k.succ (x k.succ) := by
    intro k
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 ≤ P.stageCost j (x j.castSucc) (u j) -
        (P.valueFunction j.castSucc (x j.castSucc) - P.valueFunction j.succ (x j.succ)) :=
      fun j _ ↦ by linarith [hstep_le j]
    have hs0 : ∑ j ∈ (Finset.univ : Finset (Fin N)), (P.stageCost j (x j.castSucc) (u j) -
        (P.valueFunction j.castSucc (x j.castSucc) - P.valueFunction j.succ (x j.succ))) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    linarith [(Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs0 k (Finset.mem_univ k)]
  exact ⟨hx0, fun z hz ↦ hv0_le.trans (hcost_le_v0 z hz), fun k ↦ (hfp k).1, fun k ↦ (hfp k).2,
    hbell⟩

end BellmanOptimality


end Papers.arxiv_2605_19089

end
