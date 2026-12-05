module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Michael W. Mahoney, Sen Na, "An
   Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control",
   arXiv:2609.33206, https://arxiv.org/abs/2609.33206. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33206.Assumptions

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# First-Order Lagrangian Calculus and Block Jacobian for AOTD

Develops the $C^3$ regularity and first-order block-derivative identities for the nonlinear
optimal control problem of Luke Bhan, Michael W. Mahoney, and Sen Na, *An Adaptive, Parallel,
and Inexact Newton Method for Large-scale Nonlinear Optimal Control* (`arXiv:2609.33206`),
Sections 2.1 and 4.1:

1. **$C^3$ and $C^2$ regularity**: $C^3$ regularity of `ocp.obj`, `ocp.constraint`, and
   `ocp.lagrangian`, and $C^2$ regularity of `ocp.augLagrangian` under $C^3$ stage costs,
   terminal cost, and dynamics.
2. **Exact first-order block derivatives**: directional derivative of `ocp.constraint`,
   $G(\bm{z}) = \mathrm{dynamicsJacobian}(A(\bm{z}), B(\bm{z}))$,
   $\nabla_{\bm{\lambda}}\mathcal{L}(\bm{w}) = f(\bm{z})$, and the stagewise decomposition of
   $\nabla_{\bm{z}}\mathcal{L}(\bm{z}, \bm{\lambda})$.

Second-order Lagrangian Hessian, augmented-Lagrangian gradient/Hessian formulas, and compact/local
Lipschitz bounds are developed in `Papers.arxiv_2609_33206.CalculusBounds`.

## Main declarations

- `NonlinearOCP.contDiff_obj`, `NonlinearOCP.contDiff_constraint`,
  `NonlinearOCP.contDiff_lagrangian`, `NonlinearOCP.contDiff_augLagrangian`
- `NonlinearOCP.fderiv_constraint_apply`, `NonlinearOCP.constraintJac_eq_dynamicsJacobian`
- `NonlinearOCP.gradLDual_eq_constraint`, `NonlinearOCP.inner_gradLPrimal_eq_sum_stage`
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator BigOperators ContDiff
open Filter Set Topology

namespace Papers.arxiv_2609_33206

/-! ### 1. Continuous Linear Maps for Stage Coordinates and Block Operators -/

section CoordinateCLMs

variable {N n_x n_u : ℕ}

private noncomputable def primalOfCLM :
    ((Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)) ×
        (Fin N → EuclideanSpace ℝ (Fin n_u))) →L[ℝ]
      EuclideanSpace ℝ (PrimalIdx N n_x n_u) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ primalOf p.1 p.2
      map_add' := fun p q ↦ by
        ext i; rcases i with ⟨k, j⟩ | ⟨k, j⟩ <;> simp
      map_smul' := fun c p ↦ by
        ext i; rcases i with ⟨k, j⟩ | ⟨k, j⟩ <;> simp }

private noncomputable def dualOfCLM :
    (Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)) →L[ℝ]
      EuclideanSpace ℝ (DualIdx N n_x) :=
  LinearMap.toContinuousLinearMap
    { toFun := dualOf
      map_add' := fun l₁ l₂ ↦ by ext ⟨k, j⟩; simp
      map_smul' := fun c l ↦ by ext ⟨k, j⟩; simp }

private noncomputable def kktPairCLM :
    (EuclideanSpace ℝ (PrimalIdx N n_x n_u) × EuclideanSpace ℝ (DualIdx N n_x)) →L[ℝ]
      EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ kktPair p.1 p.2
      map_add' := fun p q ↦ kktPair_add p.1 q.1 p.2 q.2
      map_smul' := fun c p ↦ kktPair_smul c p.1 p.2 }

private noncomputable def stageInlCLM :
    EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun
        | Sum.inl j => x.ofLp j
        | Sum.inr _ => 0
      map_add' := fun x y ↦ by ext c; rcases c with j | j <;> simp
      map_smul' := fun c x ↦ by ext p; rcases p with j | j <;> simp }

private noncomputable def stageInrCLM :
    EuclideanSpace ℝ (Fin n_u) →L[ℝ] EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun
        | Sum.inl _ => 0
        | Sum.inr j => u.ofLp j
      map_add' := fun x y ↦ by ext c; rcases c with j | j <;> simp
      map_smul' := fun c x ↦ by ext p; rcases p with j | j <;> simp }

private noncomputable def stagePrimalSplitCLM :
    EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) →L[ℝ]
      EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun zu ↦
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j),
          WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))
      map_add' := fun a b ↦ by ext j <;> simp
      map_smul' := fun c a ↦ by ext j <;> simp }

private noncomputable def stagePrimalCombineCLM :
    (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u)) →L[ℝ]
      EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun xu ↦ WithLp.toLp 2 fun
        | Sum.inl j => xu.1.ofLp j
        | Sum.inr j => xu.2.ofLp j
      map_add' := fun a b ↦ by ext c; rcases c with j | j <;> simp
      map_smul' := fun c a ↦ by ext p; rcases p with j | j <;> simp }

private noncomputable def embedStagePrimalCLM (k : Fin N) :
    EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) →L[ℝ] EuclideanSpace ℝ (PrimalIdx N n_x n_u) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun zu ↦ primalOf
        (fun k' ↦ if k' = k.castSucc then WithLp.toLp 2 (fun j ↦ zu.ofLp (Sum.inl j)) else 0)
        (fun k' ↦ if k' = k then WithLp.toLp 2 (fun j ↦ zu.ofLp (Sum.inr j)) else 0)
      map_add' := fun a b ↦ by
        ext i
        rcases i with ⟨k', j⟩ | ⟨k', j⟩ <;> simp <;> split_ifs <;> simp
      map_smul' := fun c a ↦ by
        ext i
        rcases i with ⟨k', j⟩ | ⟨k', j⟩ <;> simp <;> split_ifs <;> simp }

private noncomputable def embedTermStateCLM :
    EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (PrimalIdx N n_x n_u) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ primalOf (fun k' ↦ if k' = Fin.last N then x else 0) 0
      map_add' := fun a b ↦ by
        ext i
        rcases i with ⟨k', j⟩ | ⟨k', j⟩ <;> simp; split_ifs <;> simp
      map_smul' := fun c a ↦ by
        ext i
        rcases i with ⟨k', j⟩ | ⟨k', j⟩ <;> simp; split_ifs <;> simp }

private lemma primalStateCLM_embedStagePrimalCLM (k : Fin N)
    (zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u)) :
    primalStateCLM k.castSucc (embedStagePrimalCLM k zu) =
      WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j) := by
  ext j; simp [embedStagePrimalCLM]

private lemma primalStateCLM_embedStagePrimalCLM_ne {k : Fin N} {k' : Fin (N + 1)}
    (hk : k' ≠ k.castSucc) (zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u)) :
    primalStateCLM k' (embedStagePrimalCLM k zu) = 0 := by
  ext j; simp [embedStagePrimalCLM, hk]

private lemma primalCtrlCLM_embedStagePrimalCLM (k : Fin N)
    (zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u)) :
    primalCtrlCLM k (embedStagePrimalCLM k zu) =
      WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j) := by
  ext j; simp [embedStagePrimalCLM]

private lemma primalCtrlCLM_embedStagePrimalCLM_ne {k k' : Fin N} (hk : k' ≠ k)
    (zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u)) :
    primalCtrlCLM k' (embedStagePrimalCLM k zu) = 0 := by
  ext j; simp [embedStagePrimalCLM, hk]

private lemma primalStateCLM_embedTermStateCLM (x : EuclideanSpace ℝ (Fin n_x)) :
    primalStateCLM (N := N) (n_u := n_u) (Fin.last N) (embedTermStateCLM x) = x := by
  ext j; simp [embedTermStateCLM]

private lemma primalStateCLM_embedTermStateCLM_ne {k' : Fin (N + 1)} (hk : k' ≠ Fin.last N)
    (x : EuclideanSpace ℝ (Fin n_x)) :
    primalStateCLM (N := N) (n_u := n_u) k' (embedTermStateCLM x) = 0 := by
  ext j; simp [embedTermStateCLM, hk]

private lemma primalCtrlCLM_embedTermStateCLM (k' : Fin N) (x : EuclideanSpace ℝ (Fin n_x)) :
    primalCtrlCLM (N := N) (n_u := n_u) k' (embedTermStateCLM x) = 0 := by
  ext j; simp [embedTermStateCLM]

private lemma stagePrimalCLM_pair (k : Fin N) (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    stagePrimalCombineCLM (primalStateCLM k.castSucc z, primalCtrlCLM k z) =
      stagePrimal z k := by
  ext c; rcases c with j | j <;> simp [stagePrimalCombineCLM]

private lemma sum_embedStagePrimalCLM_add_embedTermStateCLM
    (v : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    (∑ k : Fin N, embedStagePrimalCLM k (stagePrimal v k)) +
      embedTermStateCLM (primalState v (Fin.last N)) = v := by
  ext idx
  rcases idx with ⟨k, j⟩ | ⟨k, j⟩
  · simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Finset.sum_apply, Pi.add_apply,
      embedStagePrimalCLM, embedTermStateCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, primalOf_ofLp_inl]
    by_cases hlt : k.val < N
    · have hk_eq : k = (⟨k.val, hlt⟩ : Fin N).castSucc := Fin.ext rfl
      have hne : k ≠ Fin.last N := by
        intro heq
        have := congrArg Fin.val heq
        simp at this; omega
      simp only [hne, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, add_zero]
      rw [Finset.sum_eq_single (⟨k.val, hlt⟩ : Fin N)]
      · rw [show (if k = (⟨k.val, hlt⟩ : Fin N).castSucc then
            (WithLp.toLp 2 fun j ↦ (stagePrimal v ⟨k.val, hlt⟩).ofLp (Sum.inl j) :
              EuclideanSpace ℝ (Fin n_x)) else 0) =
            WithLp.toLp 2 fun j ↦ (stagePrimal v ⟨k.val, hlt⟩).ofLp (Sum.inl j) from
          ite_eq_left_iff.mpr fun h ↦ (h hk_eq).elim]
        simp only [stagePrimal_ofLp_inl, primalState_ofLp]
        rw [← hk_eq]
      · intro k' _ hk'
        have hkne : k ≠ k'.castSucc := fun heq ↦ hk' (Fin.ext (by
          have := congrArg Fin.val heq
          simpa using this.symm))
        simp [hkne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hklast : k = Fin.last N := Fin.ext (by simp; omega)
      have hzero : ∀ k' : Fin N, k ≠ k'.castSucc := fun k' heq ↦ by
        have := congrArg Fin.val heq
        simp only [Fin.val_castSucc] at this
        have := k'.isLt
        omega
      have hsum0 : (∑ x : Fin N,
          (if k = x.castSucc then
            (WithLp.toLp 2 fun j ↦ (stagePrimal v x).ofLp (Sum.inl j) : EuclideanSpace ℝ (Fin n_x))
          else 0).ofLp j) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [hzero x]
      rw [hsum0, zero_add]
      simp [hklast]
  · simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Finset.sum_apply, Pi.add_apply,
      embedStagePrimalCLM, embedTermStateCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, primalOf_ofLp_inr, Pi.zero_apply, WithLp.ofLp_zero,
      add_zero]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk'.symm]
    · intro h; exact (h (Finset.mem_univ k)).elim

end CoordinateCLMs

/-! ### 2. $C^3$ Regularity and Block Derivatives of `NonlinearOCP` -/

namespace NonlinearOCP

variable {N n_x n_u : ℕ} (ocp : NonlinearOCP N n_x n_u)

private noncomputable def stagePairMap (k : Fin N)
    (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
  stagePrimalCombineCLM (primalStateCLM k.castSucc z, primalCtrlCLM k z)

private lemma contDiff_stagePairMap (k : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞ω) (stagePairMap (N := N) (n_x := n_x) (n_u := n_u) k) := by
  exact stagePrimalCombineCLM.contDiff.comp
    ((primalStateCLM k.castSucc).contDiff.prodMk (primalCtrlCLM k).contDiff)

private lemma contDiff_stageCost_comp
    (hStage : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (k : Fin N) :
    ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦
      ocp.stageCost k (primalState z k.castSucc) (primalCtrl z k)) := by
  have heq : (fun z : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦
      ocp.stageCost k (primalState z k.castSucc) (primalCtrl z k)) =
      (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
        ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
          (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))) ∘ stagePairMap k := by
    funext z
    congr 1 <;> ext j <;> simp [stagePairMap, stagePrimalCombineCLM]
  rw [heq]
  exact (hStage k).comp ((contDiff_stagePairMap k).of_le (by simp))

private lemma contDiff_dyn_comp
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (k : Fin N) :
    ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦
      ocp.dyn k (primalState z k.castSucc) (primalCtrl z k)) := by
  have heq : (fun z : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦
      ocp.dyn k (primalState z k.castSucc) (primalCtrl z k)) =
      (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
        ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
          (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))) ∘ stagePairMap k := by
    funext z
    congr 1 <;> ext j <;> simp [stagePairMap, stagePrimalCombineCLM]
  rw [heq]
  exact (hDyn k).comp ((contDiff_stagePairMap k).of_le (by simp))

/-- Total objective `ocp.obj` is $C^3$ under $C^3$ stage and terminal costs. -/
theorem contDiff_obj
    (hStage : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hTerm : ContDiff ℝ 3 ocp.termCost) :
    ContDiff ℝ 3 ocp.obj := by
  have heq : ocp.obj = fun z ↦
      (∑ k : Fin N, ocp.stageCost k (primalState z k.castSucc) (primalCtrl z k)) +
        ocp.termCost (primalStateCLM (Fin.last N) z) := by
    funext z; simp [ocp.obj_def]
  rw [heq]
  exact (ContDiff.sum fun k _ ↦ ocp.contDiff_stageCost_comp hStage k).add
    (hTerm.comp ((primalStateCLM (Fin.last N)).contDiff.of_le le_top))

/-- Equality constraint map `ocp.constraint` is $C^3$ under $C^3$ dynamics. -/
theorem contDiff_constraint
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) :
    ContDiff ℝ 3 ocp.constraint := by
  have heq : ocp.constraint = dualOfCLM ∘ fun z k ↦
      Fin.cases (primalStateCLM 0 z - ocp.xBar0)
        (fun j ↦ primalStateCLM j.succ z - ocp.dyn j (primalState z j.castSucc) (primalCtrl z j))
        k := by
    funext z
    ext ⟨k, j⟩
    rw [← dualStage_ofLp]
    refine Fin.cases ?_ (fun k' ↦ ?_) k
    · simp [dualOfCLM]
    · simp [dualOfCLM]
  rw [heq]
  refine (dualOfCLM.contDiff.of_le le_top).comp (contDiff_pi.mpr fun k ↦ ?_)
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · exact ((primalStateCLM 0).contDiff.of_le le_top).sub contDiff_const
  · exact ((primalStateCLM j.succ).contDiff.of_le le_top).sub
      (ocp.contDiff_dyn_comp hDyn j)

/-- Standard Lagrangian `ocp.lagrangian` is $C^3$ under $C^3$ problem data. -/
theorem contDiff_lagrangian
    (hStage : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hTerm : ContDiff ℝ 3 ocp.termCost)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) :
    ContDiff ℝ 3 ocp.lagrangian := by
  have heq : ocp.lagrangian = fun w ↦
      ocp.obj (kktPrimalCLM w) + ⟪kktDualCLM w, ocp.constraint (kktPrimalCLM w)⟫_ℝ := by
    funext w; simp [ocp.lagrangian_def]
  rw [heq]
  exact ((ocp.contDiff_obj hStage hTerm).comp (kktPrimalCLM.contDiff.of_le le_top)).add
    (ContDiff.inner ℝ (kktDualCLM.contDiff.of_le le_top)
      ((ocp.contDiff_constraint hDyn).comp (kktPrimalCLM.contDiff.of_le le_top)))

/-- Exact augmented Lagrangian `ocp.augLagrangian η₁ η₂` is $C^2$ under $C^3$ problem data. -/
theorem contDiff_augLagrangian
    (hStage : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hTerm : ContDiff ℝ 3 ocp.termCost)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (η₁ η₂ : ℝ) :
    ContDiff ℝ 2 (ocp.augLagrangian η₁ η₂) := by
  have hL : ContDiff ℝ 3 ocp.lagrangian := ocp.contDiff_lagrangian hStage hTerm hDyn
  have hgL : ContDiff ℝ 2 ocp.gradL := by
    have : ocp.gradL = gradient ocp.lagrangian := by funext w; exact ocp.gradL_def w
    rw [this]
    exact hL.gradient_right (m := 2) (by norm_num)
  have hgP : ContDiff ℝ 2 ocp.gradLPrimal := by
    have : ocp.gradLPrimal = kktPrimalCLM ∘ ocp.gradL := by
      funext w; rw [Function.comp_apply, kktPrimalCLM_apply, ocp.gradLPrimal_def]
    rw [this]
    exact (kktPrimalCLM.contDiff.of_le le_top).comp hgL
  have hgD : ContDiff ℝ 2 ocp.gradLDual := by
    have : ocp.gradLDual = kktDualCLM ∘ ocp.gradL := by
      funext w; rw [Function.comp_apply, kktDualCLM_apply, ocp.gradLDual_def]
    rw [this]
    exact (kktDualCLM.contDiff.of_le le_top).comp hgL
  have heq : ocp.augLagrangian η₁ η₂ = fun w ↦
      ocp.lagrangian w + (η₁ / 2) * ⟪ocp.gradLDual w, ocp.gradLDual w⟫_ℝ +
        (η₂ / 2) * ⟪ocp.gradLPrimal w, ocp.gradLPrimal w⟫_ℝ := by
    funext w
    rw [ocp.augLagrangian_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [heq]
  exact ((hL.of_le (by norm_num)).add (contDiff_const.mul (ContDiff.inner ℝ hgD hgD))).add
    (contDiff_const.mul (ContDiff.inner ℝ hgP hgP))

/-- Directional derivative of `ocp.constraint` evaluated on stage vectors. -/
theorem fderiv_constraint_apply
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (z v : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    dualStage (fderiv ℝ ocp.constraint z v) 0 = primalState v 0 ∧
      ∀ k : Fin N,
        dualStage (fderiv ℝ ocp.constraint z v) k.succ =
          primalState v k.succ -
            (ocp.stageA k (primalState z k.castSucc) (primalCtrl z k)).toEuclideanLin
              (primalState v k.castSucc) -
            (ocp.stageB k (primalState z k.castSucc) (primalCtrl z k)).toEuclideanLin
              (primalCtrl v k) := by
  have hc_diff : DifferentiableAt ℝ ocp.constraint z :=
    (ocp.contDiff_constraint hDyn).differentiable (by norm_num) z
  have hpi : ∀ k : Fin (N + 1),
      HasFDerivAt (fun z' ↦ dualStage (ocp.constraint z') k)
        ((dualStageCLM k).comp (fderiv ℝ ocp.constraint z)) z := fun k ↦ by
    have hfun : (fun z' ↦ dualStage (ocp.constraint z') k) = dualStageCLM k ∘ ocp.constraint := by
      funext z'; simp
    rw [hfun]
    exact (dualStageCLM k).hasFDerivAt.comp z hc_diff.hasFDerivAt
  constructor
  · have h0 : (fun z' ↦ dualStage (ocp.constraint z') 0) =
        fun z' ↦ primalStateCLM 0 z' - ocp.xBar0 := by
      funext z'; simp [dualStage_constraint_zero]
    have hfd0 : HasFDerivAt (fun z' ↦ primalStateCLM 0 z' - ocp.xBar0)
        (primalStateCLM 0) z :=
      (primalStateCLM 0).hasFDerivAt.sub_const ocp.xBar0
    rw [← h0] at hfd0
    have heq := (hpi 0).unique hfd0
    simpa using DFunLike.congr_fun heq v
  · intro k
    have hfk : DifferentiableAt ℝ (fun z' ↦
        ocp.dyn k (primalState z' k.castSucc) (primalCtrl z' k)) z :=
      (ocp.contDiff_dyn_comp hDyn k).differentiable (by norm_num) z
    have hx_diff : DifferentiableAt ℝ (fun x' ↦
        ocp.dyn k x' (primalCtrl z k)) (primalState z k.castSucc) := by
      let g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) := fun x' ↦
        ocp.dyn k x' (primalCtrl z k)
      have heq : g = (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
          ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
            (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))) ∘
          (fun x' ↦ stageInlCLM x' + stageInrCLM (primalCtrl z k)) := by
        funext x'
        dsimp [g, Function.comp]
        congr 1 <;> ext j <;> simp [stageInlCLM, stageInrCLM]
      rw [show (fun x' ↦ ocp.dyn k x' (primalCtrl z k)) = g from rfl, heq]
      exact ((hDyn k).differentiable (by norm_num) _).comp _
        ((stageInlCLM.differentiableAt).add_const _)
    have hu_diff : DifferentiableAt ℝ (fun u' ↦
        ocp.dyn k (primalState z k.castSucc) u') (primalCtrl z k) := by
      let g : EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x) := fun u' ↦
        ocp.dyn k (primalState z k.castSucc) u'
      have heq : g = (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
          ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
            (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))) ∘
          (fun u' ↦ stageInlCLM (primalState z k.castSucc) + stageInrCLM u') := by
        funext u'
        dsimp [g, Function.comp]
        congr 1 <;> ext j <;> simp [stageInlCLM, stageInrCLM]
      rw [show (fun u' ↦ ocp.dyn k (primalState z k.castSucc) u') = g from rfl, heq]
      exact ((hDyn k).differentiable (by norm_num) _).comp _
        ((differentiableAt_const _).add stageInrCLM.differentiableAt)
    have hsplit_eq : (fun z' ↦ ocp.dyn k (primalState z' k.castSucc) (primalCtrl z' k)) =
        (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
          ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
            (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))) ∘
          (fun z' ↦ stageInlCLM (primalStateCLM k.castSucc z') +
            stageInrCLM (primalCtrlCLM k z')) := by
      funext z'
      dsimp [Function.comp]
      congr 1 <;> ext j <;> simp [stageInlCLM, stageInrCLM]
    have hmap : fderiv ℝ (fun z' ↦
        ocp.dyn k (primalState z' k.castSucc) (primalCtrl z' k)) z v =
        (ocp.stageA k (primalState z k.castSucc) (primalCtrl z k)).toEuclideanLin
          (primalState v k.castSucc) +
        (ocp.stageB k (primalState z k.castSucc) (primalCtrl z k)).toEuclideanLin
          (primalCtrl v k) := by
      let F : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) → EuclideanSpace ℝ (Fin n_x) := fun zu ↦
        ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
          (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))
      let zu0 : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
        stageInlCLM (primalState z k.castSucc) + stageInrCLM (primalCtrl z k)
      have hFdiff : DifferentiableAt ℝ F zu0 := (hDyn k).differentiable (by norm_num) zu0
      have hfd1 : fderiv ℝ (fun z' ↦
          ocp.dyn k (primalState z' k.castSucc) (primalCtrl z' k)) z v =
          fderiv ℝ F zu0 (stageInlCLM (primalState v k.castSucc) +
            stageInrCLM (primalCtrl v k)) := by
        rw [hsplit_eq]
        let L : EuclideanSpace ℝ (PrimalIdx N n_x n_u) →L[ℝ]
            EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
          stageInlCLM.comp (primalStateCLM k.castSucc) +
            stageInrCLM.comp (primalCtrlCLM k)
        have hLz : L z = zu0 := by simp [L, zu0]
        have hFdiff' : HasFDerivAt F (fderiv ℝ F zu0) (L z) := by
          rw [hLz]; exact hFdiff.hasFDerivAt
        have hcomp : HasFDerivAt (F ∘ L) ((fderiv ℝ F zu0).comp L) z :=
          hFdiff'.comp z L.hasFDerivAt
        have hEqL : (fun z' ↦ stageInlCLM (primalStateCLM k.castSucc z') +
            stageInrCLM (primalCtrlCLM k z')) = L := by
          funext z'; rfl
        rw [hEqL, hcomp.fderiv]
        simp [L]
      have hfdA : fderiv ℝ (fun x' ↦ ocp.dyn k x' (primalCtrl z k))
          (primalState z k.castSucc) (primalState v k.castSucc) =
          fderiv ℝ F zu0 (stageInlCLM (primalState v k.castSucc)) := by
        have hEqA : (fun x' ↦ ocp.dyn k x' (primalCtrl z k)) =
            F ∘ fun x' ↦ stageInlCLM x' + stageInrCLM (primalCtrl z k) := by
          funext x'; dsimp [F, Function.comp]
          congr 1 <;> ext j <;> simp [stageInlCLM, stageInrCLM]
        rw [hEqA]
        have hlin : HasFDerivAt (fun x' ↦ stageInlCLM x' + stageInrCLM (primalCtrl z k))
            stageInlCLM (primalState z k.castSucc) :=
          stageInlCLM.hasFDerivAt.add_const _
        have hcomp : HasFDerivAt (F ∘ fun x' ↦ stageInlCLM x' + stageInrCLM (primalCtrl z k))
            ((fderiv ℝ F zu0).comp stageInlCLM) (primalState z k.castSucc) :=
          hFdiff.hasFDerivAt.comp (primalState z k.castSucc) hlin
        rw [hcomp.fderiv]
        rfl
      have hfdB : fderiv ℝ (fun u' ↦ ocp.dyn k (primalState z k.castSucc) u')
          (primalCtrl z k) (primalCtrl v k) =
          fderiv ℝ F zu0 (stageInrCLM (primalCtrl v k)) := by
        have hEqB : (fun u' ↦ ocp.dyn k (primalState z k.castSucc) u') =
            F ∘ fun u' ↦ stageInlCLM (primalState z k.castSucc) + stageInrCLM u' := by
          funext u'; dsimp [F, Function.comp]
          congr 1 <;> ext j <;> simp [stageInlCLM, stageInrCLM]
        rw [hEqB]
        have hlin : HasFDerivAt (fun u' ↦ stageInlCLM (primalState z k.castSucc) + stageInrCLM u')
            stageInrCLM (primalCtrl z k) :=
          stageInrCLM.hasFDerivAt.const_add _
        have hcomp : HasFDerivAt (F ∘ fun u' ↦ stageInlCLM (primalState z k.castSucc) +
            stageInrCLM u') ((fderiv ℝ F zu0).comp stageInrCLM) (primalCtrl z k) :=
          hFdiff.hasFDerivAt.comp (primalCtrl z k) hlin
        rw [hcomp.fderiv]
        rfl
      rw [hfd1, map_add, ← hfdA, ← hfdB, ocp.stageA_def, ocp.stageB_def,
        toEuclideanLin_linearMapToMatrix, toEuclideanLin_linearMapToMatrix]
    have hk_eq : (fun z' ↦ dualStage (ocp.constraint z') k.succ) =
        fun z' ↦ primalStateCLM k.succ z' -
          ocp.dyn k (primalState z' k.castSucc) (primalCtrl z' k) := by
      funext z'; simp [dualStage_constraint_succ]
    have hfd_k : HasFDerivAt (fun z' ↦ dualStage (ocp.constraint z') k.succ)
        (primalStateCLM k.succ -
          fderiv ℝ (fun z' ↦ ocp.dyn k (primalState z' k.castSucc) (primalCtrl z' k)) z) z := by
      rw [hk_eq]
      exact (primalStateCLM k.succ).hasFDerivAt.sub hfk.hasFDerivAt
    have heq := (hpi k.succ).unique hfd_k
    have happ := DFunLike.congr_fun heq v
    simp only [ContinuousLinearMap.comp_apply, sub_apply, dualStageCLM_apply,
      primalStateCLM_apply] at happ
    rw [happ, hmap]
    abel

/-- Exact block formula $G(\bm{z}) = \mathrm{dynamicsJacobian}(A(\bm{z}), B(\bm{z}))$ for the
full constraint Jacobian. -/
theorem constraintJac_eq_dynamicsJacobian
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    ocp.constraintJac z =
      dynamicsJacobian
        (fun k ↦ ocp.stageA k (primalState z k.castSucc) (primalCtrl z k))
        (fun k ↦ ocp.stageB k (primalState z k.castSucc) (primalCtrl z k)) := by
  let Gdyn := dynamicsJacobian
    (fun k ↦ ocp.stageA k (primalState z k.castSucc) (primalCtrl z k))
    (fun k ↦ ocp.stageB k (primalState z k.castSucc) (primalCtrl z k))
  have hlin : ∀ v : EuclideanSpace ℝ (PrimalIdx N n_x n_u),
      (ocp.constraintJac z).toEuclideanLin v = Gdyn.toEuclideanLin v := by
    intro v
    rw [ocp.constraintJac_def, toEuclideanLin_linearMapToMatrix]
    ext ⟨kr, jr⟩
    have hfd := ocp.fderiv_constraint_apply hDyn z v
    rw [← dualStage_ofLp]
    change (dualStage (fderiv ℝ ocp.constraint z v) kr).ofLp jr =
      (Gdyn.mulVec v.ofLp) (kr, jr)
    refine Fin.cases ?_ (fun k ↦ ?_) kr
    · rw [hfd.1]
      change (primalState v 0).ofLp jr = ∑ c, Gdyn (0, jr) c * v.ofLp c
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hsum1 : (∑ kc : Fin (N + 1), ∑ jc : Fin n_x,
          Gdyn (0, jr) (Sum.inl (kc, jc)) * v.ofLp (Sum.inl (kc, jc))) =
          (primalState v 0).ofLp jr := by
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single jr]
          · simp [Gdyn]
          · intro jc _ hjc; simp [Gdyn, hjc.symm]
          · intro h; exact (h (Finset.mem_univ jr)).elim
        · intro kc _ hkc
          refine Finset.sum_eq_zero fun jc _ ↦ ?_
          have h0 : (0 : Fin (N + 1)) ≠ kc := hkc.symm
          simp [Gdyn, h0]
        · intro h; exact (h (Finset.mem_univ 0)).elim
      have hsum2 : (∑ kc : Fin N, ∑ jc : Fin n_u,
          Gdyn (0, jr) (Sum.inr (kc, jc)) * v.ofLp (Sum.inr (kc, jc))) = 0 := by
        refine Finset.sum_eq_zero fun kc _ ↦ Finset.sum_eq_zero fun jc _ ↦ ?_
        simp [Gdyn]
      rw [hsum1, hsum2, add_zero]
    · rw [hfd.2 k]
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      change (primalState v k.succ).ofLp jr -
          ((ocp.stageA k (primalState z k.castSucc) (primalCtrl z k)).mulVec
            (primalState v k.castSucc).ofLp) jr -
          ((ocp.stageB k (primalState z k.castSucc) (primalCtrl z k)).mulVec
            (primalCtrl v k).ofLp) jr =
        ∑ c, Gdyn (k.succ, jr) c * v.ofLp c
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hsum1 : (∑ kc : Fin (N + 1), ∑ jc : Fin n_x,
          Gdyn (k.succ, jr) (Sum.inl (kc, jc)) * v.ofLp (Sum.inl (kc, jc))) =
          (primalState v k.succ).ofLp jr -
            ((ocp.stageA k (primalState z k.castSucc) (primalCtrl z k)).mulVec
              (primalState v k.castSucc).ofLp) jr := by
        have hsplit : k.succ ≠ k.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this
        have hsum_kc : ∀ kc : Fin (N + 1), kc ≠ k.succ → kc ≠ k.castSucc →
            (∑ jc : Fin n_x, Gdyn (k.succ, jr) (Sum.inl (kc, jc)) *
              v.ofLp (Sum.inl (kc, jc))) = 0 := fun kc h1 h2 ↦
          Finset.sum_eq_zero fun jc _ ↦ by
            have h1' : k.succ ≠ kc := h1.symm
            have h2' : kc.val + 1 ≠ k.succ.val := by
              intro heq; apply h2; ext; simpa using Nat.succ_inj.mp heq
            rw [show Gdyn (k.succ, jr) (Sum.inl (kc, jc)) = 0 by
              simp only [Gdyn, dynamicsJacobian_apply_inl, h1', ↓reduceIte, h2', ↓reduceDIte]]
            ring
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsplit.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ kc ∈ (Finset.univ.erase k.succ).erase k.castSucc,
            ∑ jc : Fin n_x, Gdyn (k.succ, jr) (Sum.inl (kc, jc)) *
              v.ofLp (Sum.inl (kc, jc)) = 0 :=
          Finset.sum_eq_zero fun kc hkc ↦ hsum_kc kc
            (Finset.mem_erase.mp (Finset.mem_erase.mp hkc).2).1
            (Finset.mem_erase.mp hkc).1
        rw [hrest, add_zero]
        have ht1 : (∑ jc : Fin n_x, Gdyn (k.succ, jr) (Sum.inl (k.succ, jc)) *
            v.ofLp (Sum.inl (k.succ, jc))) = (primalState v k.succ).ofLp jr := by
          rw [Finset.sum_eq_single jr]
          · simp [Gdyn]
          · intro jc _ hjc; simp [Gdyn, hjc.symm]
          · intro h; exact (h (Finset.mem_univ jr)).elim
        have ht2 : (∑ jc : Fin n_x, Gdyn (k.succ, jr) (Sum.inl (k.castSucc, jc)) *
            v.ofLp (Sum.inl (k.castSucc, jc))) =
            -((ocp.stageA k (primalState z k.castSucc) (primalCtrl z k)).mulVec
              (primalState v k.castSucc).ofLp) jr := by
          rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun jc _ ↦ ?_
          have hne : k.succ ≠ k.castSucc := hsplit
          have hstep : (k.castSucc : Fin (N + 1)).val + 1 = k.succ.val := by simp
          simp only [Gdyn, dynamicsJacobian_apply_inl, hne, ↓reduceIte, hstep, ↓reduceDIte,
            neg_mul, primalState_ofLp]
          have hk' : (⟨(k.castSucc : Fin (N + 1)).val, by omega⟩ : Fin N) = k := Fin.ext rfl
          rw [hk']
        rw [ht1, ht2]; ring
      have hsum2 : (∑ kc : Fin N, ∑ jc : Fin n_u,
          Gdyn (k.succ, jr) (Sum.inr (kc, jc)) * v.ofLp (Sum.inr (kc, jc))) =
          -((ocp.stageB k (primalState z k.castSucc) (primalCtrl z k)).mulVec
            (primalCtrl v k).ofLp) jr := by
        rw [Finset.sum_eq_single k]
        · rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun jc _ ↦ ?_
          have hstep : k.val + 1 = k.succ.val := by simp
          simp only [Gdyn, dynamicsJacobian_apply_inr, hstep, ↓reduceIte, neg_mul, primalCtrl_ofLp]
        · intro kc _ hkc
          refine Finset.sum_eq_zero fun jc _ ↦ ?_
          have hne : kc.val + 1 ≠ k.succ.val := fun heq ↦ hkc (Fin.ext (by
            simpa using Nat.succ_inj.mp heq))
          rw [show Gdyn (k.succ, jr) (Sum.inr (kc, jc)) = 0 by
            simp only [Gdyn, dynamicsJacobian_apply_inr, hne, ↓reduceIte]]
          ring
        · intro h; exact (h (Finset.mem_univ k)).elim
      rw [hsum1, hsum2]; ring
  ext r c
  have h1 := congrArg (fun u ↦ u.ofLp r) (hlin (EuclideanSpace.single c 1))
  change ((ocp.constraintJac z).mulVec (EuclideanSpace.single c (1 : ℝ)).ofLp) r =
    (Gdyn.mulVec (EuclideanSpace.single c (1 : ℝ)).ofLp) r at h1
  simpa [Matrix.mulVec, dotProduct, PiLp.ofLp_single] using h1

/-- Exact formula for `ocp.gradLDual w = ocp.constraint (kktPrimal w)`. -/
theorem gradLDual_eq_constraint
    (hStage : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hTerm : ContDiff ℝ 3 ocp.termCost)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ocp.gradLDual w = ocp.constraint (kktPrimal w) := by
  have hL : DifferentiableAt ℝ ocp.lagrangian w :=
    (ocp.contDiff_lagrangian hStage hTerm hDyn).differentiable (by norm_num) w
  have hg : HasGradientAt ocp.lagrangian (ocp.gradL w) w := by
    rw [gradL_def]; exact hL.hasGradientAt
  have hfd : HasFDerivAt ocp.lagrangian (InnerProductSpace.toDual ℝ _ (ocp.gradL w)) w :=
    hasGradientAt_iff_hasFDerivAt.mp hg
  ext idx
  have hdir : fderiv ℝ ocp.lagrangian w (kktPair 0 (EuclideanSpace.single idx 1)) =
      (ocp.gradLDual w).ofLp idx := by
    rw [hfd.fderiv, InnerProductSpace.toDual_apply_apply, inner_kkt, kktPrimal_kktPair,
      kktDual_kktPair, kktPrimal_gradL, kktDual_gradL, inner_zero_right, zero_add,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp
  have hslice : HasFDerivAt (fun lam : EuclideanSpace ℝ (DualIdx N n_x) ↦
      ocp.lagrangian (kktPair (kktPrimal w) lam))
      (InnerProductSpace.toDual ℝ _ (ocp.constraint (kktPrimal w))) (kktDual w) := by
    have heq : (fun lam : EuclideanSpace ℝ (DualIdx N n_x) ↦
        ocp.lagrangian (kktPair (kktPrimal w) lam)) =
        fun lam ↦ ocp.obj (kktPrimal w) + ⟪lam, ocp.constraint (kktPrimal w)⟫_ℝ := by
      funext lam; rw [lagrangian_def, kktPrimal_kktPair, kktDual_kktPair]
    rw [heq]
    have hinner : HasFDerivAt (fun lam ↦ ⟪lam, ocp.constraint (kktPrimal w)⟫_ℝ)
        (InnerProductSpace.toDual ℝ _ (ocp.constraint (kktPrimal w))) (kktDual w) := by
      have hlin : (fun lam : EuclideanSpace ℝ (DualIdx N n_x) ↦
          ⟪lam, ocp.constraint (kktPrimal w)⟫_ℝ) =
          InnerProductSpace.toDual ℝ _ (ocp.constraint (kktPrimal w)) := by
        funext lam
        rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      rw [hlin]
      exact (InnerProductSpace.toDual ℝ _ (ocp.constraint (kktPrimal w))).hasFDerivAt
    exact hinner.const_add (ocp.obj (kktPrimal w))
  have hcomp : HasFDerivAt (fun lam ↦ ocp.lagrangian (kktPair (kktPrimal w) lam))
      ((fderiv ℝ ocp.lagrangian w).comp
        (kktPairCLM.comp (ContinuousLinearMap.inr ℝ _ _))) (kktDual w) := by
    have h1 : HasFDerivAt (fun lam ↦ kktPair (kktPrimal w) lam)
        (kktPairCLM.comp (ContinuousLinearMap.inr ℝ _ _)) (kktDual w) := by
      have heq : (fun lam : EuclideanSpace ℝ (DualIdx N n_x) ↦ kktPair (kktPrimal w) lam) =
          fun lam ↦ kktPair (kktPrimal w) 0 +
            (kktPairCLM.comp (ContinuousLinearMap.inr ℝ _ _)) lam := by
        funext lam
        change kktPair (kktPrimal w) lam = kktPair (kktPrimal w) 0 + kktPair 0 lam
        rw [← kktPair_add, add_zero, zero_add]
      rw [heq]
      exact (kktPairCLM.comp (ContinuousLinearMap.inr ℝ _ _)).hasFDerivAt.const_add _
    have hfd' : HasFDerivAt ocp.lagrangian (fderiv ℝ ocp.lagrangian w)
        (kktPair (kktPrimal w) (kktDual w)) := by
      rw [kktPair_kktPrimal_kktDual, hfd.fderiv]
      exact hfd
    exact hfd'.comp (kktDual w) h1
  have huniq := hcomp.unique hslice
  have happ := DFunLike.congr_fun huniq (EuclideanSpace.single idx 1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, kktPairCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    InnerProductSpace.toDual_apply_apply] at happ
  rw [hdir] at happ
  rw [happ, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  simp

/-- Formula relating the global primal Lagrangian gradient to stagewise gradients:
for any `z`, `λ`, and perturbation `v`, `⟪ocp.gradLPrimal (kktPair z λ), v⟫` splits into the
stagewise Lagrangian derivatives plus the terminal cost derivative. -/
theorem inner_gradLPrimal_eq_sum_stage
    (hStage : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hTerm : ContDiff ℝ 3 ocp.termCost)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (z v : EuclideanSpace ℝ (PrimalIdx N n_x n_u))
    (lam : EuclideanSpace ℝ (DualIdx N n_x)) :
    ⟪ocp.gradLPrimal (kktPair z lam), v⟫_ℝ =
      (∑ k : Fin N, fderiv ℝ (ocp.stageLagrangian k (dualStage lam k.succ))
          (stagePrimal z k) (stagePrimal v k)) +
        fderiv ℝ ocp.termCost (primalState z (Fin.last N)) (primalState v (Fin.last N)) +
        ∑ k : Fin (N + 1), ⟪dualStage lam k, primalState v k⟫_ℝ := by
  have hL : DifferentiableAt ℝ ocp.lagrangian (kktPair z lam) :=
    (ocp.contDiff_lagrangian hStage hTerm hDyn).differentiable (by norm_num) (kktPair z lam)
  have hg : HasGradientAt ocp.lagrangian (ocp.gradL (kktPair z lam)) (kktPair z lam) := by
    rw [gradL_def]; exact hL.hasGradientAt
  have hfd : HasFDerivAt ocp.lagrangian
      (InnerProductSpace.toDual ℝ _ (ocp.gradL (kktPair z lam))) (kktPair z lam) :=
    hasGradientAt_iff_hasFDerivAt.mp hg
  have hlhs : ⟪ocp.gradLPrimal (kktPair z lam), v⟫_ℝ =
      fderiv ℝ (fun z' ↦ ocp.lagrangian (kktPair z' lam)) z v := by
    have hcomp : HasFDerivAt (fun z' : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦
        ocp.lagrangian (kktPair z' lam))
        ((fderiv ℝ ocp.lagrangian (kktPair z lam)).comp
          (kktPairCLM.comp (ContinuousLinearMap.inl ℝ _ _))) z := by
      have h1 : HasFDerivAt (fun z' : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦ kktPair z' lam)
          (kktPairCLM.comp (ContinuousLinearMap.inl ℝ _ _)) z := by
        have heq : (fun z' : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦ kktPair z' lam) =
            fun z' ↦ (kktPairCLM.comp (ContinuousLinearMap.inl ℝ _ _)) z' + kktPair 0 lam := by
          funext z'
          change kktPair z' lam = kktPair z' 0 + kktPair 0 lam
          rw [← kktPair_add, add_zero, zero_add]
        rw [heq]
        exact (kktPairCLM.comp (ContinuousLinearMap.inl ℝ _ _)).hasFDerivAt.add_const _
      have hfd' : HasFDerivAt ocp.lagrangian (fderiv ℝ ocp.lagrangian (kktPair z lam))
          (kktPair z lam) := by
        rw [hfd.fderiv]; exact hfd
      exact hfd'.comp z h1
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, kktPairCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      hfd.fderiv, InnerProductSpace.toDual_apply_apply, inner_kkt, kktPrimal_gradL,
      kktPrimal_kktPair, kktDual_kktPair, inner_zero_right, add_zero]
  rw [hlhs]
  have heq_L : (fun z' : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦
      ocp.lagrangian (kktPair z' lam)) =
      fun z' ↦ (∑ k : Fin N, ocp.stageLagrangian k (dualStage lam k.succ) (stagePairMap k z')) +
        ocp.termCost (primalState z' (Fin.last N)) +
        (∑ k : Fin (N + 1), ⟪dualStage lam k, primalState z' k⟫_ℝ) -
        ⟪dualStage lam 0, ocp.xBar0⟫_ℝ := by
    funext z'
    rw [lagrangian_def, kktPrimal_kktPair, kktDual_kktPair, obj_def, inner_dual]
    have hsum_split : (∑ k : Fin (N + 1), ⟪dualStage lam k, dualStage (ocp.constraint z') k⟫_ℝ) =
        ⟪dualStage lam 0, primalState z' 0 - ocp.xBar0⟫_ℝ +
          ∑ k : Fin N, ⟪dualStage lam k.succ,
            primalState z' k.succ - ocp.dyn k (primalState z' k.castSucc) (primalCtrl z' k)⟫_ℝ := by
      rw [Fin.sum_univ_succ]
      simp only [dualStage_constraint_zero, dualStage_constraint_succ]
    have hsum_state : (∑ k : Fin (N + 1), ⟪dualStage lam k, primalState z' k⟫_ℝ) =
        ⟪dualStage lam 0, primalState z' 0⟫_ℝ +
          ∑ k : Fin N, ⟪dualStage lam k.succ, primalState z' k.succ⟫_ℝ := by
      rw [Fin.sum_univ_succ]
    have hstage_eq : ∀ k : Fin N,
        ocp.stageLagrangian k (dualStage lam k.succ) (stagePairMap k z') =
          ocp.stageCost k (primalState z' k.castSucc) (primalCtrl z' k) -
            ⟪dualStage lam k.succ, ocp.dyn k (primalState z' k.castSucc) (primalCtrl z' k)⟫_ℝ := by
      intro k
      rw [ocp.stageLagrangian_def]
      have hx : (WithLp.toLp 2 fun j ↦ (stagePairMap k z').ofLp (Sum.inl j)) =
          primalState z' k.castSucc := by
        ext j; simp [stagePairMap, stagePrimalCombineCLM]
      have hu : (WithLp.toLp 2 fun j ↦ (stagePairMap k z').ofLp (Sum.inr j)) =
          primalCtrl z' k := by
        ext j; simp [stagePairMap, stagePrimalCombineCLM]
      rw [hx, hu]
    rw [hsum_split, hsum_state]
    simp_rw [hstage_eq, inner_sub_right, Finset.sum_sub_distrib]
    ring
  rw [heq_L]
  have hc_stage : ∀ k : Fin N, ContDiff ℝ 3 (ocp.stageLagrangian k (dualStage lam k.succ)) := by
    intro k
    have : ocp.stageLagrangian k (dualStage lam k.succ) = fun zu ↦
        (ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
          (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))) -
          ⟪dualStage lam k.succ, ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
            (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))⟫_ℝ := by
      funext zu; exact ocp.stageLagrangian_def k (dualStage lam k.succ) zu
    rw [this]
    exact (hStage k).sub (ContDiff.inner ℝ contDiff_const (hDyn k))
  let stagePairCLM (k : Fin N) :
      EuclideanSpace ℝ (PrimalIdx N n_x n_u) →L[ℝ] EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
    stagePrimalCombineCLM.comp ((primalStateCLM k.castSucc).prod (primalCtrlCLM k))
  have hstagePair_eq : ∀ k : Fin N, stagePairMap k = stagePairCLM k := fun k ↦ by
    funext z'; rfl
  have hstagePair_val : ∀ k : Fin N, ∀ z' : EuclideanSpace ℝ (PrimalIdx N n_x n_u),
      stagePairCLM k z' = stagePrimal z' k := fun k z' ↦ stagePrimalCLM_pair k z'
  have h1 : ∀ k : Fin N, DifferentiableAt ℝ (fun z' ↦
      ocp.stageLagrangian k (dualStage lam k.succ) (stagePairMap k z')) z := fun k ↦ by
    exact ((hc_stage k).differentiable (by norm_num) _).comp z
      ((contDiff_stagePairMap k).differentiable (by simp) z)
  have h2 : DifferentiableAt ℝ (fun z' ↦ ocp.termCost (primalState z' (Fin.last N))) z := by
    have hfun : (fun z' : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦
        ocp.termCost (primalState z' (Fin.last N))) =
        ocp.termCost ∘ (primalStateCLM (Fin.last N)) := by
      funext z'; simp
    rw [hfun]
    exact (hTerm.differentiable (by norm_num) _).comp z
      (primalStateCLM (Fin.last N)).differentiableAt
  have h3 : DifferentiableAt ℝ (fun z' ↦
      ∑ k : Fin (N + 1), ⟪dualStage lam k, primalState z' k⟫_ℝ) z := by
    refine DifferentiableAt.fun_sum fun k _ ↦ ?_
    have hfun : (fun z' : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦
        ⟪dualStage lam k, primalState z' k⟫_ℝ) =
        fun z' ↦ ⟪dualStage lam k, primalStateCLM k z'⟫_ℝ := by
      funext z'; simp
    rw [hfun]
    exact DifferentiableAt.inner ℝ (differentiableAt_const _) (primalStateCLM k).differentiableAt
  have hs1 : DifferentiableAt ℝ (fun z' ↦
      ∑ k : Fin N, ocp.stageLagrangian k (dualStage lam k.succ) (stagePairMap k z')) z :=
    DifferentiableAt.fun_sum fun k _ ↦ h1 k
  have hsum_fd : HasFDerivAt (fun z' ↦
      (∑ k : Fin N, ocp.stageLagrangian k (dualStage lam k.succ) (stagePairMap k z')) +
        ocp.termCost (primalState z' (Fin.last N)) +
        (∑ k : Fin (N + 1), ⟪dualStage lam k, primalState z' k⟫_ℝ) -
        ⟪dualStage lam 0, ocp.xBar0⟫_ℝ)
      (fderiv ℝ (fun z' ↦
          ∑ k : Fin N, ocp.stageLagrangian k (dualStage lam k.succ) (stagePairMap k z')) z +
        fderiv ℝ (fun z' ↦ ocp.termCost (primalState z' (Fin.last N))) z +
        fderiv ℝ (fun z' ↦ ∑ k : Fin (N + 1), ⟪dualStage lam k, primalState z' k⟫_ℝ) z) z :=
    ((hs1.hasFDerivAt.add h2.hasFDerivAt).add h3.hasFDerivAt).sub_const _
  rw [hsum_fd.fderiv]
  simp only [add_apply]
  have hf1 : fderiv ℝ (fun z' ↦
      ∑ k : Fin N, ocp.stageLagrangian k (dualStage lam k.succ) (stagePairMap k z')) z v =
      ∑ k : Fin N, fderiv ℝ (ocp.stageLagrangian k (dualStage lam k.succ))
        (stagePrimal z k) (stagePrimal v k) := by
    rw [fderiv_fun_sum fun k _ ↦ h1 k]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomp : HasFDerivAt
        (fun z' ↦ ocp.stageLagrangian k (dualStage lam k.succ) (stagePairMap k z'))
        ((fderiv ℝ (ocp.stageLagrangian k (dualStage lam k.succ)) (stagePairCLM k z)).comp
          (stagePairCLM k)) z := by
      rw [hstagePair_eq k]
      exact ((hc_stage k).differentiable (by norm_num) _).hasFDerivAt.comp z
        (stagePairCLM k).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hstagePair_val, hstagePair_val]
  have hf2 : fderiv ℝ (fun z' ↦ ocp.termCost (primalState z' (Fin.last N))) z v =
      fderiv ℝ ocp.termCost (primalState z (Fin.last N)) (primalState v (Fin.last N)) := by
    have hfun : (fun z' : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦
        ocp.termCost (primalState z' (Fin.last N))) =
        ocp.termCost ∘ (primalStateCLM (Fin.last N)) := by
      funext z'; simp
    have hcomp : HasFDerivAt (ocp.termCost ∘ primalStateCLM (Fin.last N))
        ((fderiv ℝ ocp.termCost (primalStateCLM (Fin.last N) z)).comp
          (primalStateCLM (Fin.last N))) z :=
      (hTerm.differentiable (by norm_num) _).hasFDerivAt.comp z
        (primalStateCLM (Fin.last N)).hasFDerivAt
    rw [hfun, hcomp.fderiv]
    simp
  have hf3 : fderiv ℝ (fun z' ↦
      ∑ k : Fin (N + 1), ⟪dualStage lam k, primalState z' k⟫_ℝ) z v =
      ∑ k : Fin (N + 1), ⟪dualStage lam k, primalState v k⟫_ℝ := by
    have hterm_diff : ∀ k : Fin (N + 1), DifferentiableAt ℝ
        (fun z' : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦
          ⟪dualStage lam k, primalState z' k⟫_ℝ) z := fun k ↦ by
      have hfun : (fun z' : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦
          ⟪dualStage lam k, primalState z' k⟫_ℝ) =
          fun z' ↦ ⟪dualStage lam k, primalStateCLM k z'⟫_ℝ := by
        funext z'; simp
      rw [hfun]
      exact DifferentiableAt.inner ℝ (differentiableAt_const _) (primalStateCLM k).differentiableAt
    rw [fderiv_fun_sum fun k _ ↦ hterm_diff k]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let L : EuclideanSpace ℝ (PrimalIdx N n_x n_u) →L[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ _ (dualStage lam k)).comp (primalStateCLM k)
    have hL_eq : (fun z' : EuclideanSpace ℝ (PrimalIdx N n_x n_u) ↦
        ⟪dualStage lam k, primalState z' k⟫_ℝ) = L := by
      funext z'
      simp [L, InnerProductSpace.toDual_apply_apply]
    rw [hL_eq, L.hasFDerivAt.fderiv]
    simp [L, InnerProductSpace.toDual_apply_apply]
  rw [hf1, hf2, hf3]

end NonlinearOCP

end Papers.arxiv_2609_33206
