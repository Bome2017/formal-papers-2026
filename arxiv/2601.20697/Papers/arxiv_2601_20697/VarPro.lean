module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Bai, Clarice Poon, Jingwei Liang,
   "Adaptive Dimension Reduction for Overlapping Group Sparsity", arXiv:2601.20697 (v1),
   https://arxiv.org/abs/2601.20697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20697.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Variable Projection and Hadamard Overparameterization

Formalization of the Variable Projection (VarPro) reformulation of overlapping group LASSO via
Hadamard overparameterization, its bilevel dual problem, lower-level KKT and linear systems, the
Woodbury equivalence between primal and dual solves, and the upper-level gradient formula.

## Main declarations

* `hadamardGroupProd`, `hadamardAttainU`, `hadamardAttainV`,
  `liftedGroupL12Norm_le_half_norm_sq_add`, `overlappingGroupNorm_eq_sInf_hadamard`:
  block-wise Hadamard product $u \odot_{\mathcal{J}} v$ and variational overparameterization.
* `varproFullObj`, `varproProjectedFn`, `sInf_varproFullObj_eq_sInf_groupLassoObj`,
  `isMinOn_varproProjectedFn_of_isMinOn_groupLassoObj`,
  `isMinOn_groupLassoObj_of_varproProjectedFn`: overparameterized and projected problems.
* `varproDualObj`, `IsVarproDualFeasible`, `IsVarproLowerKKT`,
  `varproProjectedFn_eq_varproDualObj_of_kkt`, `exists_isVarproLowerKKT_of_isDualMax`,
  `hasGradientAt_varproProjectedFn_of_kkt`, `hasGradientAt_varproProjectedFn`:
  bilevel dual reformulation, strong duality, KKT system, and upper-level gradient $\nabla f(v)$.
* `varproDiagInvSqMatrix`, `varproWeightMatrix`, `varproWeightMatrix_eq_diagonal`,
  `varproPrimalMatrix`, `varproDualMatrix`, `varproSystemPrimal_iff_isVarproLowerKKT`,
  `varproSystemWoodbury_eq_primal`, `varproStep`, `varproSeq`:
  diagonal weight matrix $W = L^\top D_v L$, primal and Woodbury linear solves, and VarPro steps.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.20697v1`, §5.3):
,
, , , ,
, and .

## Formalization notes

None.
-/

open Finset Filter Asymptotics
open scoped ComplexOrder Matrix InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2601_20697

public section

noncomputable section

section HadamardOverparameterization

variable {ι γ : Type*}

/-- Block-wise Hadamard product $u \odot_{\mathcal{J}} v \in \mathbb{R}^p$. -/
def hadamardGroupProd (G : γ → Finset ι) (u : EuclideanSpace ℝ (LiftedIdx G))
    (v : EuclideanSpace ℝ γ) : EuclideanSpace ℝ (LiftedIdx G) :=
  WithLp.toLp 2 fun k : LiftedIdx G ↦ v (groupOf k) * u k

theorem hadamardGroupProd_def (G : γ → Finset ι) (u : EuclideanSpace ℝ (LiftedIdx G))
    (v : EuclideanSpace ℝ γ) :
    hadamardGroupProd G u v = WithLp.toLp 2 fun k : LiftedIdx G ↦ v (groupOf k) * u k := by rfl

@[simp, grind =]
theorem hadamardGroupProd_apply (G : γ → Finset ι) (u : EuclideanSpace ℝ (LiftedIdx G))
    (v : EuclideanSpace ℝ γ) (k : LiftedIdx G) :
    hadamardGroupProd G u v k = v (groupOf k) * u k := by rfl

@[simp, grind =]
theorem liftedBlock_hadamardGroupProd (G : γ → Finset ι) (u : EuclideanSpace ℝ (LiftedIdx G))
    (v : EuclideanSpace ℝ γ) (t : γ) :
    liftedBlock G (hadamardGroupProd G u v) t = v t • liftedBlock G u t := by ext i; simp

@[simp, grind =]
theorem hadamardGroupProd_zero_left (G : γ → Finset ι) (v : EuclideanSpace ℝ γ) :
    hadamardGroupProd G 0 v = 0 := by ext k; simp

@[simp, grind =]
theorem hadamardGroupProd_zero_right (G : γ → Finset ι) (u : EuclideanSpace ℝ (LiftedIdx G)) :
    hadamardGroupProd G u 0 = 0 := by ext k; simp

theorem norm_sq_eq_sum_norm_sq_liftedBlock [Fintype γ] (G : γ → Finset ι)
    (z : EuclideanSpace ℝ (LiftedIdx G)) : ‖z‖ ^ 2 = ∑ t : γ, ‖liftedBlock G z t‖ ^ 2 := by
  have hsq : ‖liftedEquiv G z‖ ^ 2 = ‖z‖ ^ 2 := by rw [(liftedEquiv G).norm_map z]
  rw [← hsq, PiLp.norm_sq_eq_of_L2]; simp

theorem norm_sq_hadamardGroupProd [Fintype γ] (G : γ → Finset ι)
    (u : EuclideanSpace ℝ (LiftedIdx G)) (v : EuclideanSpace ℝ γ) :
    ‖hadamardGroupProd G u v‖ ^ 2 = ∑ t : γ, (v t) ^ 2 * ‖liftedBlock G u t‖ ^ 2 := by
  rw [norm_sq_eq_sum_norm_sq_liftedBlock]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [liftedBlock_hadamardGroupProd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem inner_hadamardGroupProd_right [Fintype γ] (G : γ → Finset ι)
    (z u : EuclideanSpace ℝ (LiftedIdx G)) (v : EuclideanSpace ℝ γ) :
    ⟪z, hadamardGroupProd G u v⟫_ℝ = ⟪hadamardGroupProd G z v, u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hadamardGroupProd_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem hadamardGroupProd_hadamardGroupProd (G : γ → Finset ι)
    (u : EuclideanSpace ℝ (LiftedIdx G)) (v : EuclideanSpace ℝ γ) :
    hadamardGroupProd G (hadamardGroupProd G u v) v =
      hadamardGroupProd G u (WithLp.toLp 2 fun t ↦ (v t) ^ 2) := by
  ext k; simp [pow_two, mul_assoc]

/-- Young/AM-GM bound on `liftedGroupL12Norm` under Hadamard factorization. -/
theorem liftedGroupL12Norm_le_half_norm_sq_add [Fintype γ] (G : γ → Finset ι)
    {z u : EuclideanSpace ℝ (LiftedIdx G)} {v : EuclideanSpace ℝ γ}
    (h : z = hadamardGroupProd G u v) :
    liftedGroupL12Norm G z ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  subst h
  rw [liftedGroupL12Norm_def, norm_sq_eq_sum_norm_sq_liftedBlock G u, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, liftedBlock_hadamardGroupProd, norm_smul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ ↦ by
    nlinarith [sq_nonneg (|v t| - ‖liftedBlock G u t‖), sq_abs (v t)]

/-- Variational upper bound on `overlappingGroupNorm` under $L x = u \odot_{\mathcal{J}} v$. -/
theorem overlappingGroupNorm_le_half_norm_sq_add [Fintype ι] [DecidableEq ι] [Fintype γ]
    (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t) {x : EuclideanSpace ℝ ι}
    {u : EuclideanSpace ℝ (LiftedIdx G)} {v : EuclideanSpace ℝ γ}
    (h : liftOp G w x = hadamardGroupProd G u v) :
    overlappingGroupNorm G w x ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  rw [overlappingGroupNorm_eq_liftedGroupL12Norm G hw x]
  exact liftedGroupL12Norm_le_half_norm_sq_add G h

section Attain

variable [Fintype ι] [DecidableEq ι] [Fintype γ]

/-- Canonical attaining factor $u_{J_t} = (Lx)_{J_t} / \sqrt{\|(Lx)_{J_t}\|}$ ($0$ if $0$). -/
def hadamardAttainU (G : γ → Finset ι) (w : γ → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (LiftedIdx G) :=
  WithLp.toLp 2 fun k : LiftedIdx G ↦
    liftOp G w x k / Real.sqrt ‖liftedBlock G (liftOp G w x) (groupOf k)‖

theorem hadamardAttainU_def (G : γ → Finset ι) (w : γ → ℝ) (x : EuclideanSpace ℝ ι) :
    hadamardAttainU G w x = WithLp.toLp 2 fun k : LiftedIdx G ↦
      liftOp G w x k / Real.sqrt ‖liftedBlock G (liftOp G w x) (groupOf k)‖ := by rfl

theorem hadamardAttainU_apply (G : γ → Finset ι) (w : γ → ℝ) (x : EuclideanSpace ℝ ι)
    (k : LiftedIdx G) : hadamardAttainU G w x k =
      liftOp G w x k / Real.sqrt ‖liftedBlock G (liftOp G w x) (groupOf k)‖ := by rfl

/-- Canonical attaining factor $v_t = \sqrt{\|(Lx)_{J_t}\|}$. -/
def hadamardAttainV (G : γ → Finset ι) (w : γ → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ γ :=
  WithLp.toLp 2 fun t : γ ↦ Real.sqrt ‖liftedBlock G (liftOp G w x) t‖

theorem hadamardAttainV_def (G : γ → Finset ι) (w : γ → ℝ) (x : EuclideanSpace ℝ ι) :
    hadamardAttainV G w x =
      WithLp.toLp 2 fun t : γ ↦ Real.sqrt ‖liftedBlock G (liftOp G w x) t‖ := by rfl

theorem hadamardAttainV_apply (G : γ → Finset ι) (w : γ → ℝ) (x : EuclideanSpace ℝ ι) (t : γ) :
    hadamardAttainV G w x t = Real.sqrt ‖liftedBlock G (liftOp G w x) t‖ := by rfl

theorem liftedBlock_hadamardAttainU (G : γ → Finset ι) (w : γ → ℝ) (x : EuclideanSpace ℝ ι)
    (t : γ) : liftedBlock G (hadamardAttainU G w x) t =
      (Real.sqrt ‖liftedBlock G (liftOp G w x) t‖)⁻¹ • liftedBlock G (liftOp G w x) t := by
  ext i; rw [liftedBlock_apply, hadamardAttainU_apply, PiLp.smul_apply, smul_eq_mul,
    liftedBlock_apply, groupOf_mk, div_eq_inv_mul, mul_comm]

/-- Exact factorization $L x = u \odot_{\mathcal{J}} v$ at the canonical attaining pair. -/
theorem liftOp_eq_hadamardGroupProd_attain (G : γ → Finset ι) (w : γ → ℝ)
    (x : EuclideanSpace ℝ ι) :
    liftOp G w x = hadamardGroupProd G (hadamardAttainU G w x) (hadamardAttainV G w x) := by
  ext ⟨t, i⟩; rw [hadamardGroupProd_apply, hadamardAttainV_apply, hadamardAttainU_apply, groupOf_mk]
  by_cases h0 : ‖liftedBlock G (liftOp G w x) t‖ = 0
  · have hent : liftOp G w x ⟨t, i⟩ = 0 := by
      simpa using congrArg (fun b : EuclideanSpace ℝ (G t) ↦ b i) (norm_eq_zero.mp h0)
    rw [hent, h0, Real.sqrt_zero, zero_div, mul_zero]
  · exact (mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)))).symm

/-- Attainment of the variational upper bound at `(hadamardAttainU, hadamardAttainV)`. -/
theorem half_norm_sq_add_hadamardAttain (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (x : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * ‖hadamardAttainU G w x‖ ^ 2 + (1 / 2 : ℝ) * ‖hadamardAttainV G w x‖ ^ 2 =
      overlappingGroupNorm G w x := by
  rw [overlappingGroupNorm_eq_liftedGroupL12Norm G hw x, liftedGroupL12Norm_def,
    norm_sq_eq_sum_norm_sq_liftedBlock G (hadamardAttainU G w x), EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, hadamardAttainV_apply, liftedBlock_hadamardAttainU,
    norm_smul, mul_pow, Real.sq_sqrt (norm_nonneg _), inv_pow, norm_inv]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h0 : ‖liftedBlock G (liftOp G w x) t‖ = 0
  · rw [h0, inv_zero]; norm_num
  · field_simp [h0]; ring

/-- Variational Hadamard overparameterization identity for `overlappingGroupNorm`. -/
theorem overlappingGroupNorm_eq_sInf_hadamard (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (x : EuclideanSpace ℝ ι) : overlappingGroupNorm G w x =
      sInf { r : ℝ | ∃ u : EuclideanSpace ℝ (LiftedIdx G), ∃ v : EuclideanSpace ℝ γ,
        liftOp G w x = hadamardGroupProd G u v ∧
          r = (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 } :=
  le_antisymm
    (le_csInf ⟨_, _, _, liftOp_eq_hadamardGroupProd_attain G w x, rfl⟩ fun _ ⟨_, _, huv, hr⟩ ↦
      hr ▸ overlappingGroupNorm_le_half_norm_sq_add G hw huv)
    (csInf_le ⟨0, by rintro _ ⟨u, v, _, rfl⟩; positivity⟩
      ⟨_, _, liftOp_eq_hadamardGroupProd_attain G w x,
        (half_norm_sq_add_hadamardAttain G hw x).symm⟩)

end Attain

end HadamardOverparameterization

section ProjectedObjective

variable {ι γ κ : Type*}

/-- Smooth overparameterized objective
$G(u, v, x) = \frac{1}{2}\|u\|^2 + \frac{1}{2}\|v\|^2 + \frac{1}{2\lambda}\|Ax - y\|^2$. -/
def varproFullObj [Fintype γ] [Fintype κ] {G : γ → Finset ι}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (u : EuclideanSpace ℝ (LiftedIdx G)) (v : EuclideanSpace ℝ γ) (x : EuclideanSpace ℝ ι) :
    ℝ := (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / (2 * lam)) * ‖A x - y‖ ^ 2

theorem varproFullObj_def [Fintype γ] [Fintype κ] {G : γ → Finset ι}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (u : EuclideanSpace ℝ (LiftedIdx G)) (v : EuclideanSpace ℝ γ) (x : EuclideanSpace ℝ ι) :
    varproFullObj A y lam u v x =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / (2 * lam)) * ‖A x - y‖ ^ 2 := by rfl

theorem varproFullObj_nonneg [Fintype γ] [Fintype κ] {G : γ → Finset ι}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 ≤ lam) (u : EuclideanSpace ℝ (LiftedIdx G)) (v : EuclideanSpace ℝ γ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ varproFullObj A y lam u v x := by
  rw [varproFullObj_def]; positivity

section ProjectedTheory

variable [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype κ]

theorem groupLassoObj_le_varproFullObj (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    {u : EuclideanSpace ℝ (LiftedIdx G)} {v : EuclideanSpace ℝ γ} {x : EuclideanSpace ℝ ι}
    (hfeas : liftOp G w x = hadamardGroupProd G u v) :
    groupLassoObj G w A y lam x ≤ varproFullObj A y lam u v x := by
  rw [groupLassoObj_def, dataFidelity_def, varproFullObj_def]
  linarith [overlappingGroupNorm_le_half_norm_sq_add G hw hfeas,
    show (1 / lam) * ((1 / 2 : ℝ) * ‖A x - y‖ ^ 2) = (1 / (2 * lam)) * ‖A x - y‖ ^ 2 by ring]

theorem varproFullObj_attain_eq_groupLassoObj (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    varproFullObj A y lam (hadamardAttainU G w x) (hadamardAttainV G w x) x =
      groupLassoObj G w A y lam x := by
  rw [varproFullObj_def, groupLassoObj_def, dataFidelity_def]
  linarith [half_norm_sq_add_hadamardAttain G hw x,
    show (1 / lam) * ((1 / 2 : ℝ) * ‖A x - y‖ ^ 2) = (1 / (2 * lam)) * ‖A x - y‖ ^ 2 by ring]

/-- Projected VarPro objective $f(v) = \inf_{Lx = u \odot_{\mathcal{J}} v} G(u, v, x)$. -/
def varproProjectedFn (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : ℝ :=
  sInf { r : ℝ | ∃ (u : EuclideanSpace ℝ (LiftedIdx G)) (x : EuclideanSpace ℝ ι),
    liftOp G w x = hadamardGroupProd G u v ∧ r = varproFullObj A y lam u v x }

theorem varproProjectedFn_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : varproProjectedFn G w A y lam v =
      sInf { r : ℝ | ∃ (u : EuclideanSpace ℝ (LiftedIdx G)) (x : EuclideanSpace ℝ ι),
        liftOp G w x = hadamardGroupProd G u v ∧ r = varproFullObj A y lam u v x } := by rfl

theorem varproProjectedFn_le_varproFullObj (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 ≤ lam) {v : EuclideanSpace ℝ γ} {u : EuclideanSpace ℝ (LiftedIdx G)}
    {x : EuclideanSpace ℝ ι} (hfeas : liftOp G w x = hadamardGroupProd G u v) :
    varproProjectedFn G w A y lam v ≤ varproFullObj A y lam u v x :=
  csInf_le ⟨0, by rintro _ ⟨u', x', _, rfl⟩; exact varproFullObj_nonneg A y hlam u' v x'⟩
    ⟨u, x, hfeas, rfl⟩

theorem le_varproProjectedFn (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    {v : EuclideanSpace ℝ γ} {c : ℝ}
    (hc : ∀ u x, liftOp G w x = hadamardGroupProd G u v → c ≤ varproFullObj A y lam u v x) :
    c ≤ varproProjectedFn G w A y lam v :=
  le_csInf ⟨varproFullObj A y lam 0 v 0, 0, 0, by simp, rfl⟩
    fun _ ⟨u, x, hfeas, hr⟩ ↦ hr ▸ hc u x hfeas

theorem varproProjectedFn_nonneg (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 ≤ lam) (v : EuclideanSpace ℝ γ) : 0 ≤ varproProjectedFn G w A y lam v :=
  le_varproProjectedFn G w A y lam fun u x _ ↦ varproFullObj_nonneg A y hlam u v x

theorem varproProjectedFn_attainV_le_groupLassoObj (G : γ → Finset ι) {w : γ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ ι) :
    varproProjectedFn G w A y lam (hadamardAttainV G w x) ≤ groupLassoObj G w A y lam x := by
  rw [← varproFullObj_attain_eq_groupLassoObj G hw A y lam x]
  exact varproProjectedFn_le_varproFullObj G w A y hlam (liftOp_eq_hadamardGroupProd_attain G w x)

/-- Equality of infimal values between projected VarPro and overlapping group LASSO. -/
theorem sInf_varproFullObj_eq_sInf_groupLassoObj (G : γ → Finset ι) {w : γ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) {lam : ℝ} (hlam : 0 < lam) :
    sInf (Set.range (varproProjectedFn G w A y lam)) =
      sInf (Set.range (groupLassoObj G w A y lam)) := by
  have hbLasso : BddBelow (Set.range (groupLassoObj G w A y lam)) := ⟨0, by
    rintro _ ⟨x, rfl⟩; rw [groupLassoObj_def, dataFidelity_def, overlappingGroupNorm_def]
    have : 0 ≤ ∑ t : γ, w t * ‖groupSlice G x t‖ :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw t) (norm_nonneg _)
    positivity⟩
  have hbVar : BddBelow (Set.range (varproProjectedFn G w A y lam)) :=
    ⟨0, by rintro _ ⟨v, rfl⟩; exact varproProjectedFn_nonneg G w A y hlam.le v⟩
  refine le_antisymm (le_csInf ⟨_, 0, rfl⟩ ?_) (le_csInf ⟨_, 0, rfl⟩ ?_)
  · rintro _ ⟨x, rfl⟩; exact (csInf_le hbVar ⟨hadamardAttainV G w x, rfl⟩).trans
      (varproProjectedFn_attainV_le_groupLassoObj G hw A y hlam.le x)
  · rintro _ ⟨v, rfl⟩; exact le_varproProjectedFn G w A y lam fun _ x hfeas ↦
      (csInf_le hbLasso ⟨x, rfl⟩).trans (groupLassoObj_le_varproFullObj G hw A y lam hfeas)

/-- Forward correspondence of minimizers from `groupLassoObj` to `varproProjectedFn` and
`varproFullObj`. -/
theorem isMinOn_varproProjectedFn_of_isMinOn_groupLassoObj (G : γ → Finset ι) {w : γ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) {lam : ℝ} (hlam : 0 ≤ lam) {x : EuclideanSpace ℝ ι}
    (hx : IsMinOn (groupLassoObj G w A y lam) Set.univ x) :
    IsMinOn (varproProjectedFn G w A y lam) Set.univ (hadamardAttainV G w x) ∧
      varproProjectedFn G w A y lam (hadamardAttainV G w x) = groupLassoObj G w A y lam x ∧
      ∀ u' v' x', liftOp G w x' = hadamardGroupProd G u' v' →
        varproFullObj A y lam (hadamardAttainU G w x) (hadamardAttainV G w x) x ≤
          varproFullObj A y lam u' v' x' := by
  have hlb : ∀ v', groupLassoObj G w A y lam x ≤ varproProjectedFn G w A y lam v' := fun _ ↦
    le_varproProjectedFn G w A y lam fun _ x' hfeas ↦
      (hx (Set.mem_univ x')).trans (groupLassoObj_le_varproFullObj G hw A y lam hfeas)
  have heq := le_antisymm (varproProjectedFn_attainV_le_groupLassoObj G hw A y hlam x) (hlb _)
  refine ⟨fun v' _ ↦ by change _ ≤ _; rw [heq]; exact hlb v', heq, fun u' v' x' hfeas ↦ ?_⟩
  rw [varproFullObj_attain_eq_groupLassoObj G hw A y lam x]
  exact (hx (Set.mem_univ x')).trans (groupLassoObj_le_varproFullObj G hw A y lam hfeas)

/-- Reverse correspondence of minimizers from `varproFullObj` back to `groupLassoObj`. -/
theorem isMinOn_groupLassoObj_of_isMinOn_varproFullObj (G : γ → Finset ι) {w : γ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (lam : ℝ) {u : EuclideanSpace ℝ (LiftedIdx G)}
    {v : EuclideanSpace ℝ γ} {x : EuclideanSpace ℝ ι}
    (hfeas : liftOp G w x = hadamardGroupProd G u v)
    (hmin : ∀ u' v' x', liftOp G w x' = hadamardGroupProd G u' v' →
      varproFullObj A y lam u v x ≤ varproFullObj A y lam u' v' x') :
    IsMinOn (groupLassoObj G w A y lam) Set.univ x ∧
      groupLassoObj G w A y lam x = varproFullObj A y lam u v x := by
  have heq : groupLassoObj G w A y lam x = varproFullObj A y lam u v x :=
    le_antisymm (groupLassoObj_le_varproFullObj G hw A y lam hfeas)
      (by rw [← varproFullObj_attain_eq_groupLassoObj G hw A y lam x]
          exact hmin _ _ _ (liftOp_eq_hadamardGroupProd_attain G w x))
  refine ⟨fun x' _ ↦ ?_, heq⟩
  change groupLassoObj G w A y lam x ≤ groupLassoObj G w A y lam x'
  rw [heq, ← varproFullObj_attain_eq_groupLassoObj G hw A y lam x']
  exact hmin _ _ _ (liftOp_eq_hadamardGroupProd_attain G w x')

/-- Reverse correspondence of minimizers from an attained minimum of `varproProjectedFn`. -/
theorem isMinOn_groupLassoObj_of_varproProjectedFn (G : γ → Finset ι) {w : γ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) {lam : ℝ} (hlam : 0 ≤ lam) {v : EuclideanSpace ℝ γ}
    {u : EuclideanSpace ℝ (LiftedIdx G)} {x : EuclideanSpace ℝ ι}
    (hfeas : liftOp G w x = hadamardGroupProd G u v)
    (hatt : varproFullObj A y lam u v x = varproProjectedFn G w A y lam v)
    (hv : IsMinOn (varproProjectedFn G w A y lam) Set.univ v) :
    IsMinOn (groupLassoObj G w A y lam) Set.univ x ∧
      groupLassoObj G w A y lam x = varproProjectedFn G w A y lam v :=
  have hres := isMinOn_groupLassoObj_of_isMinOn_varproFullObj G hw A y lam hfeas fun _ v' _ hf ↦
    hatt.le.trans ((hv (Set.mem_univ v')).trans
      (varproProjectedFn_le_varproFullObj G w A y hlam hf))
  ⟨hres.1, hres.2.trans hatt⟩

end ProjectedTheory

end ProjectedObjective

section DualReformulationAndGradient

variable {ι γ κ : Type*}

/-- Dual objective of the lower-level problem:
$\frac{1}{2}\|v\|^2 - \frac{1}{2}\|\xi \odot_{\mathcal{J}} v\|^2 - \frac{\lambda}{2}\|\alpha\|^2
- \langle \alpha, y \rangle$. -/
def varproDualObj [Fintype γ] [Fintype κ] {G : γ → Finset ι}
    (y : EuclideanSpace ℝ κ) (lam : ℝ) (v : EuclideanSpace ℝ γ) (alpha : EuclideanSpace ℝ κ)
    (xi : EuclideanSpace ℝ (LiftedIdx G)) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 - (1 / 2 : ℝ) * ‖hadamardGroupProd G xi v‖ ^ 2 -
    (lam / 2) * ‖alpha‖ ^ 2 - ⟪alpha, y⟫_ℝ

theorem varproDualObj_def [Fintype γ] [Fintype κ] {G : γ → Finset ι}
    (y : EuclideanSpace ℝ κ) (lam : ℝ) (v : EuclideanSpace ℝ γ) (alpha : EuclideanSpace ℝ κ)
    (xi : EuclideanSpace ℝ (LiftedIdx G)) : varproDualObj (G := G) y lam v alpha xi =
      (1 / 2 : ℝ) * ‖v‖ ^ 2 - (1 / 2 : ℝ) * ‖hadamardGroupProd G xi v‖ ^ 2 -
        (lam / 2) * ‖alpha‖ ^ 2 - ⟪alpha, y⟫_ℝ := by rfl

/-- Gradient vector $v - v \odot (\|\xi_{J_t}\|^2)_{t \in \gamma}$. -/
def varproGradVec (G : γ → Finset ι) (v : EuclideanSpace ℝ γ)
    (xi : EuclideanSpace ℝ (LiftedIdx G)) : EuclideanSpace ℝ γ :=
  WithLp.toLp 2 fun t ↦ v t - v t * ‖liftedBlock G xi t‖ ^ 2

theorem varproGradVec_def (G : γ → Finset ι) (v : EuclideanSpace ℝ γ)
    (xi : EuclideanSpace ℝ (LiftedIdx G)) : varproGradVec G v xi =
      WithLp.toLp 2 fun t ↦ v t - v t * ‖liftedBlock G xi t‖ ^ 2 := by rfl

@[simp, grind =]
theorem varproGradVec_apply (G : γ → Finset ι) (v : EuclideanSpace ℝ γ)
    (xi : EuclideanSpace ℝ (LiftedIdx G)) (t : γ) :
    varproGradVec G v xi t = v t - v t * ‖liftedBlock G xi t‖ ^ 2 := by rfl

private theorem varproDualObj_sub_taylor_lower [Fintype γ] [Fintype κ]
    (G : γ → Finset ι) (y : EuclideanSpace ℝ κ)
    (lam : ℝ) (v v' : EuclideanSpace ℝ γ) (alpha : EuclideanSpace ℝ κ)
    (xi : EuclideanSpace ℝ (LiftedIdx G)) :
    varproDualObj (G := G) y lam v' alpha xi -
        varproDualObj (G := G) y lam v alpha xi - ⟪varproGradVec G v xi, v' - v⟫_ℝ =
      (1 / 2 : ℝ) * ∑ t : γ, (1 - ‖liftedBlock G xi t‖ ^ 2) * (v' t - v t) ^ 2 := by
  have hcanc : ∀ a b c d e f : ℝ, (a - b - e - f) - (c - d - e - f) = (a - c) - (b - d) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [varproDualObj_def, varproDualObj_def, hcanc, norm_sq_hadamardGroupProd,
    norm_sq_hadamardGroupProd, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, varproGradVec_apply,
    PiLp.sub_apply]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

private theorem varpro_taylor_scalar_le {v v' b B : ℝ} (hb0 : 0 ≤ b) (hbB : b ≤ B)
    (hv : v ≠ 0) (hnear : |v' - v| ≤ |v| / 2) :
    ((v ^ 2 / v') ^ 2 * b - v ^ 2 * b) + (v' ^ 2 - v ^ 2) -
        2 * (v - v * b) * (v' - v) ≤ (1 + 16 * B) * (v' - v) ^ 2 := by
  have hlb : |v| / 2 ≤ |v'| := by
    have := abs_sub_abs_le_abs_sub v v'; rw [abs_sub_comm] at hnear; linarith
  have hne : v' ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlb; linarith [abs_pos.mpr hv]
  have hden : v ^ 2 / 4 ≤ v' ^ 2 := by
    have hp := pow_le_pow_left₀ (by positivity) hlb 2
    rw [div_pow, sq_abs, sq_abs] at hp; linarith
  have hnum : 3 * v ^ 2 + 2 * v * (v' - v) ≤ 4 * v ^ 2 := by
    have h2 : 2 * v * (v' - v) ≤ 2 * |v| * (|v| / 2) := by
      have := le_abs_self (2 * v * (v' - v)); rw [abs_mul, abs_mul, abs_two] at this
      exact this.trans (mul_le_mul_of_nonneg_left hnear (by positivity))
    rw [show 2 * |v| * (|v| / 2) = v ^ 2 by rw [← sq_abs v]; ring] at h2; linarith
  have hfrac : (3 * v ^ 2 + 2 * v * (v' - v)) / v' ^ 2 ≤ 16 := by
    rw [div_le_iff₀ (sq_pos_of_ne_zero hne)]; linarith
  have hcoef : 1 + ((3 * v ^ 2 + 2 * v * (v' - v)) / v' ^ 2) * b ≤ 1 + 16 * B := by
    linarith [mul_le_mul hfrac hbB hb0 (by norm_num)]
  rw [show ((v ^ 2 / v') ^ 2 * b - v ^ 2 * b) + (v' ^ 2 - v ^ 2) - 2 * (v - v * b) * (v' - v) =
      (1 + ((3 * v ^ 2 + 2 * v * (v' - v)) / v' ^ 2) * b) * (v' - v) ^ 2 by
    field_simp [hne]; ring]
  exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

section DualTheory

variable [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype κ]

/-- Dual feasibility condition $L^\top \xi + A^\top \alpha = 0$. -/
def IsVarproDualFeasible (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (alpha : EuclideanSpace ℝ κ)
    (xi : EuclideanSpace ℝ (LiftedIdx G)) : Prop :=
  (liftOp G w).adjoint xi + A.adjoint alpha = 0

theorem IsVarproDualFeasible_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (alpha : EuclideanSpace ℝ κ)
    (xi : EuclideanSpace ℝ (LiftedIdx G)) :
    IsVarproDualFeasible G w A alpha xi ↔
      (liftOp G w).adjoint xi + A.adjoint alpha = 0 := by rfl

/-- Lower-level KKT system: $\lambda \alpha = Ax - y$,
$L x = \xi \odot_{\mathcal{J}} v^2$, $L^\top \xi + A^\top \alpha = 0$. -/
def IsVarproLowerKKT (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) (x : EuclideanSpace ℝ ι) (alpha : EuclideanSpace ℝ κ)
    (xi : EuclideanSpace ℝ (LiftedIdx G)) : Prop :=
  lam • alpha = A x - y ∧
    liftOp G w x = hadamardGroupProd G xi (WithLp.toLp 2 fun t ↦ (v t) ^ 2) ∧
    (liftOp G w).adjoint xi + A.adjoint alpha = 0

theorem IsVarproLowerKKT_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) (x : EuclideanSpace ℝ ι) (alpha : EuclideanSpace ℝ κ)
    (xi : EuclideanSpace ℝ (LiftedIdx G)) : IsVarproLowerKKT G w A y lam v x alpha xi ↔
      lam • alpha = A x - y ∧
        liftOp G w x = hadamardGroupProd G xi (WithLp.toLp 2 fun t ↦ (v t) ^ 2) ∧
        (liftOp G w).adjoint xi + A.adjoint alpha = 0 := by rfl

/-- Exact primal-dual gap identity between `varproFullObj` and `varproDualObj`. -/
theorem varproFullObj_sub_varproDualObj (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : lam ≠ 0) {u : EuclideanSpace ℝ (LiftedIdx G)} {v : EuclideanSpace ℝ γ}
    {x : EuclideanSpace ℝ ι} {alpha : EuclideanSpace ℝ κ}
    {xi : EuclideanSpace ℝ (LiftedIdx G)} (hp : liftOp G w x = hadamardGroupProd G u v)
    (hd : IsVarproDualFeasible G w A alpha xi) :
    varproFullObj A y lam u v x - varproDualObj (G := G) y lam v alpha xi =
      (1 / 2 : ℝ) * ‖u - hadamardGroupProd G xi v‖ ^ 2 +
        (1 / (2 * lam)) * ‖(A x - y) - lam • alpha‖ ^ 2 := by
  have hadj : ⟪A.adjoint alpha, x⟫_ℝ + ⟪(liftOp G w).adjoint xi, x⟫_ℝ = 0 := by
    rw [← inner_add_left, add_comm, (IsVarproDualFeasible_def _ _ _ _ _).mp hd, inner_zero_left]
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hp,
    inner_hadamardGroupProd_right] at hadj
  have hinner : ⟪alpha, y⟫_ℝ = -⟪alpha, A x - y⟫_ℝ - ⟪hadamardGroupProd G xi v, u⟫_ℝ := by
    have := inner_sub_right (𝕜 := ℝ) alpha (A x) (A x - y)
    rw [show A x - (A x - y) = y by abel] at this; linarith
  rw [varproFullObj_def, varproDualObj_def, hinner,
    norm_sub_sq_real u (hadamardGroupProd G xi v), norm_sub_sq_real (A x - y) (lam • alpha),
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm u (hadamardGroupProd G xi v), real_inner_comm (A x - y) alpha]
  field_simp [hlam]; ring

/-- Weak duality against `varproFullObj`. -/
theorem varproDualObj_le_varproFullObj (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 < lam) {u : EuclideanSpace ℝ (LiftedIdx G)} {v : EuclideanSpace ℝ γ}
    {x : EuclideanSpace ℝ ι} {alpha : EuclideanSpace ℝ κ}
    {xi : EuclideanSpace ℝ (LiftedIdx G)} (hp : liftOp G w x = hadamardGroupProd G u v)
    (hd : IsVarproDualFeasible G w A alpha xi) :
    varproDualObj (G := G) y lam v alpha xi ≤ varproFullObj A y lam u v x := by
  linarith [varproFullObj_sub_varproDualObj G w A y hlam.ne' hp hd,
    show 0 ≤ (1 / 2 : ℝ) * ‖u - hadamardGroupProd G xi v‖ ^ 2 +
      (1 / (2 * lam)) * ‖(A x - y) - lam • alpha‖ ^ 2 by positivity]

/-- Weak duality against `varproProjectedFn`. -/
theorem varproDualObj_le_varproProjectedFn (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 < lam) (v : EuclideanSpace ℝ γ) {alpha : EuclideanSpace ℝ κ}
    {xi : EuclideanSpace ℝ (LiftedIdx G)} (hd : IsVarproDualFeasible G w A alpha xi) :
    varproDualObj (G := G) y lam v alpha xi ≤ varproProjectedFn G w A y lam v :=
  le_varproProjectedFn G w A y lam fun _ _ hp ↦ varproDualObj_le_varproFullObj G w A y hlam hp hd

/-- Strong duality at any KKT triple `(x, alpha, xi)`. -/
theorem varproProjectedFn_eq_varproDualObj_of_kkt (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 < lam) {v : EuclideanSpace ℝ γ} {x : EuclideanSpace ℝ ι}
    {alpha : EuclideanSpace ℝ κ} {xi : EuclideanSpace ℝ (LiftedIdx G)}
    (hkkt : IsVarproLowerKKT G w A y lam v x alpha xi) :
    varproProjectedFn G w A y lam v = varproDualObj (G := G) y lam v alpha xi := by
  rcases hkkt with ⟨h1, h2, h3⟩
  have hfeas : liftOp G w x = hadamardGroupProd G (hadamardGroupProd G xi v) v := by
    rw [hadamardGroupProd_hadamardGroupProd, h2]
  have hgap := varproFullObj_sub_varproDualObj G w A y hlam.ne' hfeas h3
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, ← h1, sub_self, norm_zero,
    zero_pow two_ne_zero, mul_zero, add_zero] at hgap
  refine le_antisymm ?_ (varproDualObj_le_varproProjectedFn G w A y hlam v h3)
  rw [← sub_eq_zero.mp hgap]
  exact varproProjectedFn_le_varproFullObj G w A y hlam.le hfeas

/-- Any KKT triple `(x, alpha, xi)` achieves `IsGreatest` of the dual problem. -/
theorem isGreatest_varproDualObj_of_kkt (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 < lam) {v : EuclideanSpace ℝ γ} {x : EuclideanSpace ℝ ι}
    {alpha : EuclideanSpace ℝ κ} {xi : EuclideanSpace ℝ (LiftedIdx G)}
    (hkkt : IsVarproLowerKKT G w A y lam v x alpha xi) : IsGreatest
      { r : ℝ | ∃ α' ξ', IsVarproDualFeasible G w A α' ξ' ∧
        r = varproDualObj (G := G) y lam v α' ξ' }
      (varproDualObj (G := G) y lam v alpha xi) := by
  refine ⟨⟨alpha, xi, hkkt.2.2, rfl⟩, ?_⟩
  rintro _ ⟨α', ξ', hd', rfl⟩
  rw [← varproProjectedFn_eq_varproDualObj_of_kkt G w A y hlam hkkt]
  exact varproDualObj_le_varproProjectedFn G w A y hlam v hd'

/-- Any dual-feasible maximizer `(alpha, xi)` admits `x` solving `IsVarproLowerKKT`. -/
theorem exists_isVarproLowerKKT_of_isDualMax (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 ≤ lam) {v : EuclideanSpace ℝ γ} {alpha : EuclideanSpace ℝ κ}
    {xi : EuclideanSpace ℝ (LiftedIdx G)} (hd : IsVarproDualFeasible G w A alpha xi)
    (hmax : ∀ α' ξ', IsVarproDualFeasible G w A α' ξ' →
      varproDualObj (G := G) y lam v α' ξ' ≤ varproDualObj (G := G) y lam v alpha xi) :
    ∃ x : EuclideanSpace ℝ ι, IsVarproLowerKKT G w A y lam v x alpha xi := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (κ ⊕ LiftedIdx G) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (Sum.elim (A x) (liftOp G w x))
        map_add' := fun _ _ ↦ by ext p; rcases p with j | k <;> simp
        map_smul' := fun _ _ ↦ by ext p; rcases p with j | k <;> simp }
  let gDual : EuclideanSpace ℝ (κ ⊕ LiftedIdx G) := WithLp.toLp 2
    (Sum.elim (lam • alpha + y) (hadamardGroupProd G xi (WithLp.toLp 2 fun t ↦ (v t) ^ 2)))
  have hTadj : ∀ z : EuclideanSpace ℝ (κ ⊕ LiftedIdx G), T.adjoint z =
      A.adjoint (WithLp.toLp 2 fun j ↦ z (Sum.inl j)) +
        (liftOp G w).adjoint (WithLp.toLp 2 fun k ↦ z (Sum.inr k)) := fun z ↦ by
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
    simp only [RCLike.inner_apply, conj_trivial, T, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr]
  have hgOrth : gDual ∈ (LinearMap.ker (T.adjoint :
      EuclideanSpace ℝ (κ ⊕ LiftedIdx G) →ₗ[ℝ] EuclideanSpace ℝ ι))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro d hdKer
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hTadj] at hdKer
    let dA : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j ↦ d (Sum.inl j)
    let dX : EuclideanSpace ℝ (LiftedIdx G) := WithLp.toLp 2 fun k ↦ d (Sum.inr k)
    have hdFeas : IsVarproDualFeasible G w A dA dX := by
      rw [IsVarproDualFeasible_def, add_comm]; exact hdKer
    let a : ℝ := (1 / 2 : ℝ) * ‖hadamardGroupProd G dX v‖ ^ 2 + (lam / 2) * ‖dA‖ ^ 2
    let b : ℝ := ⟪gDual, d⟫_ℝ
    have ha : 0 ≤ a := by positivity
    have hinnerG : b = ⟪hadamardGroupProd G xi v, hadamardGroupProd G dX v⟫_ℝ +
        lam * ⟪alpha, dA⟫_ℝ + ⟪dA, y⟫_ℝ := by
      dsimp only [b, gDual, dA, dX]
      rw [PiLp.inner_apply, Fintype.sum_sum_type, PiLp.inner_apply, PiLp.inner_apply,
        PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hadamardGroupProd_apply]
      rw [Finset.mul_sum, add_assoc]
      have hs1 : ∑ j : κ, d (Sum.inl j) * (lam * alpha j + y j) =
          ∑ j : κ, lam * (d (Sum.inl j) * alpha j) + ∑ j : κ, y j * d (Sum.inl j) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hs2 : ∑ k : LiftedIdx G, d (Sum.inr k) * ((v (groupOf k)) ^ 2 * xi k) =
          ∑ k : LiftedIdx G, (v (groupOf k) * d (Sum.inr k)) * (v (groupOf k) * xi k) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs1, hs2]; ring
    have hquad : ∀ t : ℝ, 0 ≤ t * b + t ^ 2 * a := fun t ↦ by
      have htFeas : IsVarproDualFeasible G w A (alpha + t • dA) (xi + t • dX) := by
        rw [IsVarproDualFeasible_def, map_add, map_smul, map_add, map_smul, add_add_add_comm,
          ← smul_add, hd, hdFeas, smul_zero, add_zero]
      have hprod : hadamardGroupProd G (xi + t • dX) v =
          hadamardGroupProd G xi v + t • hadamardGroupProd G dX v := by
        ext k; simp [mul_add, mul_left_comm]
      have hdiff : varproDualObj (G := G) y lam v alpha xi -
          varproDualObj (G := G) y lam v (alpha + t • dA) (xi + t • dX) =
          t * b + t ^ 2 * a := by
        rw [varproDualObj_def, varproDualObj_def, hprod, norm_add_sq_real, norm_add_sq_real,
          inner_add_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
          norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, hinnerG]
        simp only [a]; ring
      linarith [hmax (alpha + t • dA) (xi + t • dX) htFeas]
    have hb0 : b = 0 := by
      by_contra hb
      let t0 := -b / (2 * (a + 1))
      have hpos : 0 < a + 1 := by linarith
      have hlt : t0 * b + t0 ^ 2 * a < 0 := by
        rw [show t0 * b + t0 ^ 2 * a = -(b ^ 2 * (a + 2)) / (4 * (a + 1) ^ 2) by
          simp only [t0]; field_simp [hpos.ne']; ring]
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr
          (mul_pos (sq_pos_of_ne_zero hb) (by linarith))) (by positivity)
      linarith [hquad t0]
    rw [real_inner_comm]; exact hb0
  have hrange : (LinearMap.ker (T.adjoint :
      EuclideanSpace ℝ (κ ⊕ LiftedIdx G) →ₗ[ℝ] EuclideanSpace ℝ ι))ᗮ =
      LinearMap.range (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (κ ⊕ LiftedIdx G)) := by
    rw [T.adjoint.orthogonal_ker, ContinuousLinearMap.adjoint_adjoint]
    exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
  rw [hrange] at hgOrth; rcases hgOrth with ⟨x, hx⟩
  refine ⟨x, ?_, ?_, hd⟩
  · have hsum : A x = lam • alpha + y := by
      ext j; simpa [T, gDual] using
        congrArg (fun z : EuclideanSpace ℝ (κ ⊕ LiftedIdx G) ↦ z (Sum.inl j)) hx
    rw [hsum]; abel
  · ext k; simpa [T, gDual] using
      congrArg (fun z : EuclideanSpace ℝ (κ ⊕ LiftedIdx G) ↦ z (Sum.inr k)) hx

private theorem varproProjectedFn_taylor_sandwich (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 < lam) {v v' : EuclideanSpace ℝ γ} {x : EuclideanSpace ℝ ι}
    {alpha : EuclideanSpace ℝ κ} {xi : EuclideanSpace ℝ (LiftedIdx G)}
    (hkkt : IsVarproLowerKKT G w A y lam v x alpha xi)
    (hnear : ∀ t : γ, v t ≠ 0 → |v' t - v t| ≤ |v t| / 2) :
    ‖varproProjectedFn G w A y lam v' - varproProjectedFn G w A y lam v -
        ⟪varproGradVec G v xi, v' - v⟫_ℝ‖ ≤
      ((1 / 2 : ℝ) * (1 + 16 * ‖xi‖ ^ 2)) * ‖v' - v‖ ^ 2 := by
  let C : ℝ := (1 / 2 : ℝ) * (1 + 16 * ‖xi‖ ^ 2)
  have hblk_le : ∀ t : γ, ‖liftedBlock G xi t‖ ^ 2 ≤ ‖xi‖ ^ 2 := fun t ↦ by
    rw [norm_sq_eq_sum_norm_sq_liftedBlock G xi]
    exact Finset.single_le_sum (f := fun s : γ ↦ ‖liftedBlock G xi s‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t)
  have hvdiff_sq : ‖v' - v‖ ^ 2 = ∑ t : γ, (v' t - v t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [PiLp.sub_apply]
  have hf_eq := varproProjectedFn_eq_varproDualObj_of_kkt G w A y hlam hkkt
  have hlower : -(C * ‖v' - v‖ ^ 2) ≤ varproProjectedFn G w A y lam v' -
      varproProjectedFn G w A y lam v - ⟪varproGradVec G v xi, v' - v⟫_ℝ := by
    have hweak := varproDualObj_le_varproProjectedFn G w A y hlam v' hkkt.2.2
    have htay := varproDualObj_sub_taylor_lower G y lam v v' alpha xi
    have hsum : -(C * ‖v' - v‖ ^ 2) ≤
        (1 / 2 : ℝ) * ∑ t : γ, (1 - ‖liftedBlock G xi t‖ ^ 2) * (v' t - v t) ^ 2 := by
      rw [hvdiff_sq, show -(C * ∑ t : γ, (v' t - v t) ^ 2) =
          (1 / 2 : ℝ) * ∑ t : γ, (-(1 + 16 * ‖xi‖ ^ 2)) * (v' t - v t) ^ 2 by
        simp only [C]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by ring]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith [hblk_le t, sq_nonneg ‖xi‖]) (sq_nonneg _)
    linarith
  have hupper : varproProjectedFn G w A y lam v' - varproProjectedFn G w A y lam v -
      ⟪varproGradVec G v xi, v' - v⟫_ℝ ≤ C * ‖v' - v‖ ^ 2 := by
    rcases hkkt with ⟨h1, h2, h3⟩
    let uV := hadamardGroupProd G xi v
    let u' : EuclideanSpace ℝ (LiftedIdx G) := WithLp.toLp 2 fun k : LiftedIdx G ↦
      if v (groupOf k) = 0 then 0 else (v (groupOf k) / v' (groupOf k)) * uV k
    have hv'_ne : ∀ t : γ, v t ≠ 0 → v' t ≠ 0 := fun t ht h0 ↦ by
      have hle := hnear t ht; rw [h0, zero_sub, abs_neg] at hle; linarith [abs_pos.mpr ht]
    have hfeas' : liftOp G w x = hadamardGroupProd G u' v' := by
      rw [h2]; ext k; simp only [hadamardGroupProd_apply, u', uV]
      by_cases ht : v (groupOf k) = 0
      · simp [ht]
      · simp only [ht, ↓reduceIte]; field_simp [hv'_ne (groupOf k) ht]
    have hfullV : varproProjectedFn G w A y lam v = varproFullObj A y lam uV v x := by
      have hgap := varproFullObj_sub_varproDualObj G w A y hlam.ne'
        (h2.trans (hadamardGroupProd_hadamardGroupProd G xi v).symm) h3
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, ← h1, sub_self, norm_zero,
        zero_pow two_ne_zero, mul_zero, add_zero] at hgap
      linarith
    have hcanc : ∀ a b c : ℝ, (a + c) - (b + c) = a - b := fun _ _ _ ↦ by ring
    have hdiff_full : varproFullObj A y lam u' v' x - varproFullObj A y lam uV v x -
        ⟪varproGradVec G v xi, v' - v⟫_ℝ = (1 / 2 : ℝ) * ∑ t : γ,
          ((‖liftedBlock G u' t‖ ^ 2 - ‖liftedBlock G uV t‖ ^ 2) + ((v' t) ^ 2 - (v t) ^ 2) -
            2 * (v t - v t * ‖liftedBlock G xi t‖ ^ 2) * (v' t - v t)) := by
      rw [varproFullObj_def, varproFullObj_def, hcanc, norm_sq_eq_sum_norm_sq_liftedBlock G u',
        norm_sq_eq_sum_norm_sq_liftedBlock G uV, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
      simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial,
        varproGradVec_apply, PiLp.sub_apply]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hterm_le : ∀ t : γ, (‖liftedBlock G u' t‖ ^ 2 - ‖liftedBlock G uV t‖ ^ 2) +
        ((v' t) ^ 2 - (v t) ^ 2) - 2 * (v t - v t * ‖liftedBlock G xi t‖ ^ 2) * (v' t - v t) ≤
        (1 + 16 * ‖xi‖ ^ 2) * (v' t - v t) ^ 2 := fun t ↦ by
      by_cases ht : v t = 0
      · have hu'0 : liftedBlock G u' t = 0 := by ext i; simp [u', ht]
        have huV0 : liftedBlock G uV t = 0 := by simp [uV, ht]
        rw [hu'0, huV0, norm_zero, zero_pow two_ne_zero, sub_zero, ht]
        nlinarith [sq_nonneg (v' t), sq_nonneg ‖xi‖]
      · have hu'blk : liftedBlock G u' t = (v t ^ 2 / v' t) • liftedBlock G xi t := by
          ext i; simp only [liftedBlock_apply, u', uV, groupOf_mk, ht, ↓reduceIte,
            hadamardGroupProd_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have huVblk : liftedBlock G uV t = v t • liftedBlock G xi t := by simp [uV]
        rw [hu'blk, huVblk, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs]
        exact varpro_taylor_scalar_le (sq_nonneg _) (hblk_le t) ht (hnear t ht)
    have hfull_ub : varproFullObj A y lam u' v' x - varproFullObj A y lam uV v x -
        ⟪varproGradVec G v xi, v' - v⟫_ℝ ≤ C * ‖v' - v‖ ^ 2 := by
      rw [hdiff_full, hvdiff_sq]
      simpa [C, mul_assoc, Finset.mul_sum] using
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hterm_le t)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith [varproProjectedFn_le_varproFullObj G w A y hlam.le hfeas']
  rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hlower, hupper⟩

/-- Upper-level gradient formula from any KKT triple `(x, alpha, xi)`. -/
theorem hasGradientAt_varproProjectedFn_of_kkt (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 < lam) {v : EuclideanSpace ℝ γ} {x : EuclideanSpace ℝ ι}
    {alpha : EuclideanSpace ℝ κ} {xi : EuclideanSpace ℝ (LiftedIdx G)}
    (hkkt : IsVarproLowerKKT G w A y lam v x alpha xi) :
    HasGradientAt (varproProjectedFn G w A y lam)
      (WithLp.toLp 2 fun t ↦ v t - v t * ‖liftedBlock G xi t‖ ^ 2) v := by
  change HasGradientAt (varproProjectedFn G w A y lam) (varproGradVec G v xi) v
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let C : ℝ := (1 / 2 : ℝ) * (1 + 16 * ‖xi‖ ^ 2)
  have hC : 0 < C := by positivity
  have hev_coord : ∀ t : γ, ∀ᶠ v' in 𝓝 v, v t ≠ 0 → |v' t - v t| ≤ |v t| / 2 := fun t ↦ by
    by_cases ht : v t = 0
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd ht h
    · have hcont : ContinuousAt (fun z : EuclideanSpace ℝ γ ↦ |z t - v t|) v :=
        ((PiLp.continuous_apply 2 (fun _ : γ ↦ ℝ) t).continuousAt.sub continuousAt_const).abs
      have hmem : Set.Iic (|v t| / 2) ∈ 𝓝 (|v t - v t|) := by
        rw [sub_self, abs_zero]; exact Iic_mem_nhds (by positivity)
      exact Filter.Eventually.mono (hcont.preimage_mem_nhds hmem) fun _ hv' _ ↦ hv'
  have hev_norm : ∀ᶠ v' in 𝓝 v, ‖v' - v‖ ≤ c / C := by
    have hcont : ContinuousAt (fun z : EuclideanSpace ℝ γ ↦ ‖z - v‖) v :=
      (continuousAt_id.sub continuousAt_const).norm
    have hmem : Set.Iic (c / C) ∈ 𝓝 (‖v - v‖) := by
      rw [sub_self, norm_zero]; exact Iic_mem_nhds (div_pos hc hC)
    exact hcont.preimage_mem_nhds hmem
  filter_upwards [Filter.eventually_all.mpr hev_coord, hev_norm] with v' hv' hnorm'
  have hmul : C * ‖v' - v‖ ^ 2 ≤ c * ‖v' - v‖ := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hC).mp hnorm') (norm_nonneg _)
  exact (varproProjectedFn_taylor_sandwich G w A y hlam hkkt hv').trans hmul

/-- Upper-level gradient formula from any dual-feasible maximizer `(alpha, xi)`. -/
theorem hasGradientAt_varproProjectedFn (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 < lam) {v : EuclideanSpace ℝ γ} {alpha : EuclideanSpace ℝ κ}
    {xi : EuclideanSpace ℝ (LiftedIdx G)} (hd : IsVarproDualFeasible G w A alpha xi)
    (hmax : ∀ α' ξ', IsVarproDualFeasible G w A α' ξ' →
      varproDualObj (G := G) y lam v α' ξ' ≤ varproDualObj (G := G) y lam v alpha xi) :
    HasGradientAt (varproProjectedFn G w A y lam)
      (WithLp.toLp 2 fun t ↦ v t - v t * ‖liftedBlock G xi t‖ ^ 2) v := by
  rcases exists_isVarproLowerKKT_of_isDualMax G w A y hlam.le hd hmax with ⟨x, hkkt⟩
  exact hasGradientAt_varproProjectedFn_of_kkt G w A y hlam hkkt

end DualTheory

end DualReformulationAndGradient

section LowerLevelSystemsAndAlgorithm

variable {ι γ κ : Type*}

/-- Diagonal scaling matrix $D_v = \mathrm{diag}(\mathbf{1}_p \odot_{\mathcal{J}} (1 / v^2))$. -/
def varproDiagInvSqMatrix (G : γ → Finset ι) (v : EuclideanSpace ℝ γ) :
    Matrix (LiftedIdx G) (LiftedIdx G) ℝ := by
  classical exact Matrix.diagonal fun k : LiftedIdx G ↦ (v (groupOf k))⁻¹ ^ 2

theorem varproDiagInvSqMatrix_def (G : γ → Finset ι) (v : EuclideanSpace ℝ γ) :
    varproDiagInvSqMatrix G v =
      by classical exact Matrix.diagonal fun k : LiftedIdx G ↦ (v (groupOf k))⁻¹ ^ 2 := by rfl

@[simp, grind =]
theorem varproDiagInvSqMatrix_mulVec [Fintype γ] (G : γ → Finset ι) (v : EuclideanSpace ℝ γ)
    (z : LiftedIdx G → ℝ) (k : LiftedIdx G) :
    (varproDiagInvSqMatrix G v *ᵥ z) k = (v (groupOf k) ^ 2)⁻¹ * z k := by
  classical rw [varproDiagInvSqMatrix_def, Matrix.mulVec_diagonal, inv_pow]

/-- Diagonal weight matrix $W = L^\top D_v L \in \mathbb{R}^{n \times n}$. -/
def varproWeightMatrix [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ)
    (v : EuclideanSpace ℝ γ) : Matrix ι ι ℝ :=
  (liftMatrix G w)ᵀ * varproDiagInvSqMatrix G v * liftMatrix G w

theorem varproWeightMatrix_def [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ)
    (v : EuclideanSpace ℝ γ) : varproWeightMatrix G w v =
      (liftMatrix G w)ᵀ * varproDiagInvSqMatrix G v * liftMatrix G w := by rfl

/-- Explicit diagonal entries $W_{i, i} = \sum_{t : i \in G_t} (w_t / v_t)^2$. -/
theorem varproWeightMatrix_eq_diagonal [DecidableEq ι] [Fintype γ]
    (G : γ → Finset ι) (w : γ → ℝ) (v : EuclideanSpace ℝ γ) : varproWeightMatrix G w v =
      Matrix.diagonal fun i : ι ↦ ∑ t : γ, if i ∈ G t then (w t / v t) ^ 2 else 0 := by
  ext i j; classical
  rw [varproWeightMatrix_def, Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
  have hterm : ∀ k : LiftedIdx G,
      (liftMatrix G w)ᵀ i k * (varproDiagInvSqMatrix G v * liftMatrix G w) k j =
        if i = coordOf k ∧ j = coordOf k then (w (groupOf k) / v (groupOf k)) ^ 2 else 0 := by
    intro k
    rw [Matrix.transpose_apply, Matrix.mul_apply, varproDiagInvSqMatrix_def]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    by_cases hi : i = coordOf k <;> by_cases hj : j = coordOf k <;>
      simp [hi, hj, liftMatrix_apply, div_eq_mul_inv]
    ring
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij; simp only [and_self, ↓reduceIte, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hit : i ∈ G t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hit h, Finset.sum_eq_single ⟨i, hit⟩]
      · simp
      · intro s _ hs; simp [show i ≠ s.1 from fun h ↦ hs (Subtype.ext h.symm)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hit]
      exact Finset.sum_eq_zero fun s _ ↦ by simp [show i ≠ s.1 from fun h ↦ hit (h ▸ s.2)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact Finset.sum_eq_zero fun k _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2.symm) hij

theorem varproWeightMatrix_posDef [Fintype γ] (G : γ → Finset ι) {w : γ → ℝ}
    {v : EuclideanSpace ℝ γ} (hc : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t, w t ≠ 0)
    (hv : ∀ t, v t ≠ 0) : (varproWeightMatrix G w v).PosDef := by
  classical
  rw [varproWeightMatrix_eq_diagonal, Matrix.posDef_diagonal_iff]; intro i
  rcases hc i with ⟨t₀, ht₀⟩
  have hpos : 0 < (w t₀ / v t₀) ^ 2 := sq_pos_of_ne_zero (div_ne_zero (hw t₀) (hv t₀))
  have hle : (w t₀ / v t₀) ^ 2 ≤ ∑ t : γ, if i ∈ G t then (w t / v t) ^ 2 else 0 := by
    simpa [ht₀] using Finset.single_le_sum
      (f := fun t : γ ↦ if i ∈ G t then (w t / v t) ^ 2 else 0)
      (fun t _ ↦ by split_ifs <;> positivity) (Finset.mem_univ t₀)
  linarith

section MatricesAndSystems

variable [Fintype ι] [DecidableEq ι] [Fintype γ]

/-- Matrix representation of the data operator $A : \mathbb{R}^n \to \mathbb{R}^m$. -/
def varproDataMatrix (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) : Matrix κ ι ℝ :=
  Matrix.toEuclideanLin.symm (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ)

theorem varproDataMatrix_def (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    varproDataMatrix A =
      Matrix.toEuclideanLin.symm (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) := by rfl

@[simp, grind =]
theorem toEuclideanLin_varproDataMatrix (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) : Matrix.toEuclideanLin (varproDataMatrix A) x = A x := by
  rw [varproDataMatrix_def]
  exact congrArg (fun f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ ↦ f x)
    (Matrix.toEuclideanLin.apply_symm_apply _)

@[simp, grind =]
theorem toEuclideanLin_varproDataMatrix_transpose [Fintype κ] [DecidableEq κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) :
    Matrix.toEuclideanLin (varproDataMatrix A)ᵀ z = A.adjoint z := by
  rw [show (varproDataMatrix A)ᵀ = (varproDataMatrix A)ᴴ from rfl,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [LinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    toEuclideanLin_varproDataMatrix]

/-- Primal lower-level matrix $A^\top A + \lambda W \in \mathbb{R}^{n \times n}$. -/
def varproPrimalMatrix [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam : ℝ) (v : EuclideanSpace ℝ γ) :
    Matrix ι ι ℝ :=
  (varproDataMatrix A)ᵀ * varproDataMatrix A + lam • varproWeightMatrix G w v

theorem varproPrimalMatrix_def [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam : ℝ) (v : EuclideanSpace ℝ γ) :
    varproPrimalMatrix G w A lam v =
      (varproDataMatrix A)ᵀ * varproDataMatrix A + lam • varproWeightMatrix G w v := by rfl

theorem varproPrimalMatrix_posDef [Fintype κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) {lam : ℝ} (hlam : 0 < lam)
    {v : EuclideanSpace ℝ γ} (hc : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t, w t ≠ 0)
    (hv : ∀ t, v t ≠ 0) : (varproPrimalMatrix G w A lam v).PosDef := by
  rw [varproPrimalMatrix_def, add_comm]
  exact ((varproWeightMatrix_posDef G hc hw hv).smul hlam).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self (varproDataMatrix A))

theorem toEuclideanLin_varproWeightMatrix (G : γ → Finset ι) (w : γ → ℝ)
    (v : EuclideanSpace ℝ γ) (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (varproWeightMatrix G w v) x =
      (liftOp G w).adjoint (WithLp.toLp 2 (varproDiagInvSqMatrix G v *ᵥ liftOp G w x)) := by
  classical
  have h1 : Matrix.toEuclideanLin (varproWeightMatrix G w v) x =
      Matrix.toEuclideanLin (liftMatrix G w)ᵀ
        (Matrix.toEuclideanLin (varproDiagInvSqMatrix G v)
          (Matrix.toEuclideanLin (liftMatrix G w) x)) := by
    rw [varproWeightMatrix_def, Matrix.mul_assoc, Matrix.toLpLin_mul 2 2 2,
      Matrix.toLpLin_mul 2 2 2]; rfl
  rw [h1, ← liftOp_toLinearMap, ← liftOp_adjoint_toLinearMap]; rfl

theorem toEuclideanLin_varproPrimalMatrix [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam : ℝ) (v : EuclideanSpace ℝ γ)
    (x : EuclideanSpace ℝ ι) : Matrix.toEuclideanLin (varproPrimalMatrix G w A lam v) x =
      A.adjoint (A x) + lam • Matrix.toEuclideanLin (varproWeightMatrix G w v) x := by
  classical
  rw [varproPrimalMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, toEuclideanLin_varproDataMatrix,
    toEuclideanLin_varproDataMatrix_transpose]

/-- Equivalence between the primal linear system and the lower-level KKT system. -/
theorem varproSystemPrimal_iff_isVarproLowerKKT [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : lam ≠ 0) {v : EuclideanSpace ℝ γ} (hv : ∀ t, v t ≠ 0)
    (x : EuclideanSpace ℝ ι) (alpha : EuclideanSpace ℝ κ)
    (xi : EuclideanSpace ℝ (LiftedIdx G)) :
    (Matrix.toEuclideanLin (varproPrimalMatrix G w A lam v) x = A.adjoint y ∧
        alpha = lam⁻¹ • (A x - y) ∧
        xi = WithLp.toLp 2 (varproDiagInvSqMatrix G v *ᵥ liftOp G w x)) ↔
      IsVarproLowerKKT G w A y lam v x alpha xi := by
  have hxi_iff : xi = WithLp.toLp 2 (varproDiagInvSqMatrix G v *ᵥ liftOp G w x) ↔
      liftOp G w x = hadamardGroupProd G xi (WithLp.toLp 2 fun t ↦ (v t) ^ 2) :=
    ⟨fun h ↦ by
        ext k; simp only [h, hadamardGroupProd_apply, varproDiagInvSqMatrix_mulVec]
        field_simp [hv (groupOf k)],
     fun h ↦ by
        ext k; simp only [varproDiagInvSqMatrix_mulVec]
        have hk := congrArg (fun z : EuclideanSpace ℝ (LiftedIdx G) ↦ z k) h
        simp only [hadamardGroupProd_apply] at hk; rw [hk]; field_simp [hv (groupOf k)]⟩
  have halpha_iff : alpha = lam⁻¹ • (A x - y) ↔ lam • alpha = A x - y :=
    ⟨fun h ↦ by rw [h, smul_smul, mul_inv_cancel₀ hlam, one_smul],
     fun h ↦ by rw [← h, smul_smul, inv_mul_cancel₀ hlam, one_smul]⟩
  rw [IsVarproLowerKKT_def, ← hxi_iff, ← halpha_iff]
  constructor
  · rintro ⟨hsys, halpha, hxi⟩
    refine ⟨halpha, hxi, ?_⟩
    rw [toEuclideanLin_varproPrimalMatrix] at hsys
    rw [hxi, ← toEuclideanLin_varproWeightMatrix, halpha, map_smul]
    have hbal : A.adjoint (A x - y) + lam • Matrix.toEuclideanLin (varproWeightMatrix G w v) x =
        0 := by rw [map_sub, ← hsys]; abel
    calc Matrix.toEuclideanLin (varproWeightMatrix G w v) x + lam⁻¹ • A.adjoint (A x - y)
        = lam⁻¹ • (A.adjoint (A x - y) +
            lam • Matrix.toEuclideanLin (varproWeightMatrix G w v) x) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hlam, one_smul, add_comm]
      _ = 0 := by rw [hbal, smul_zero]
  · rintro ⟨halpha, hxi, hadj⟩
    refine ⟨?_, halpha, hxi⟩
    rw [hxi, ← toEuclideanLin_varproWeightMatrix, halpha, map_smul] at hadj
    rw [toEuclideanLin_varproPrimalMatrix]
    have h0 := congrArg (lam • ·) hadj
    rw [smul_add, smul_smul, mul_inv_cancel₀ hlam, one_smul, smul_zero, map_sub] at h0
    calc A.adjoint (A x) + lam • Matrix.toEuclideanLin (varproWeightMatrix G w v) x
        = A.adjoint y + (lam • Matrix.toEuclideanLin (varproWeightMatrix G w v) x +
            (A.adjoint (A x) - A.adjoint y)) := by abel
      _ = A.adjoint y := by rw [h0, add_zero]

/-- Dual capacitance matrix $\lambda I_m + A W^{-1} A^\top \in \mathbb{R}^{m \times m}$. -/
def varproDualMatrix [DecidableEq κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam : ℝ) (v : EuclideanSpace ℝ γ) :
    Matrix κ κ ℝ :=
  lam • (1 : Matrix κ κ ℝ) +
    varproDataMatrix A * (varproWeightMatrix G w v)⁻¹ * (varproDataMatrix A)ᵀ

theorem varproDualMatrix_def [DecidableEq κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam : ℝ) (v : EuclideanSpace ℝ γ) :
    varproDualMatrix G w A lam v = lam • (1 : Matrix κ κ ℝ) +
      varproDataMatrix A * (varproWeightMatrix G w v)⁻¹ * (varproDataMatrix A)ᵀ := by rfl

theorem varproDualMatrix_posDef [Finite κ] [DecidableEq κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) {lam : ℝ} (hlam : 0 < lam)
    {v : EuclideanSpace ℝ γ} (hc : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t, w t ≠ 0)
    (hv : ∀ t, v t ≠ 0) : (varproDualMatrix G w A lam v).PosDef := by
  have hW := varproWeightMatrix_posDef G hc hw hv
  rw [varproDualMatrix_def]
  exact ((Matrix.PosDef.one).smul hlam).add_posSemidef
    (hW.inv.posSemidef.mul_mul_conjTranspose_same (varproDataMatrix A))

private theorem inv_smul_posDef {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} (hc : c ≠ 0)
    {M : Matrix m m ℝ} (hM : M.PosDef) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)]

/-- Woodbury identity connecting $(A^\top A + \lambda W)^{-1} A^\top$ and
$W^{-1} A^\top (\lambda I_m + A W^{-1} A^\top)^{-1}$ via `Matrix.PosDef.woodbury_inv_eq_sub`. -/
theorem varproPrimalMatrix_inv_mul_transpose [Fintype κ] [DecidableEq κ] (G : γ → Finset ι)
    {w : γ → ℝ} (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) {lam : ℝ} (hlam : 0 < lam)
    {v : EuclideanSpace ℝ γ} (hc : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ t, w t ≠ 0)
    (hv : ∀ t, v t ≠ 0) :
    (varproPrimalMatrix G w A lam v)⁻¹ * (varproDataMatrix A)ᵀ =
      (varproWeightMatrix G w v)⁻¹ * (varproDataMatrix A)ᵀ *
        (varproDualMatrix G w A lam v)⁻¹ := by
  set W := varproWeightMatrix G w v; set M := varproDataMatrix A; set P := lam • W
  have hW : W.PosDef := varproWeightMatrix_posDef G hc hw hv
  have hP : P.PosDef := hW.smul hlam
  have hprimal_eq : varproPrimalMatrix G w A lam v = P + Mᴴ * (1 : Matrix κ κ ℝ) * M := by
    rw [varproPrimalMatrix_def]
    simp only [P, M, W, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, add_comm]
  have hwood := hP.woodbury_inv_eq_sub (Matrix.PosDef.one) M
  rw [← hprimal_eq] at hwood
  have hPinv : P⁻¹ = lam⁻¹ • W⁻¹ := inv_smul_posDef hlam.ne' hW
  have hcap_eq : (1 : Matrix κ κ ℝ)⁻¹ + M * P⁻¹ * Mᴴ = lam⁻¹ • varproDualMatrix G w A lam v := by
    simp only [inv_one, hPinv, Matrix.conjTranspose_eq_transpose_of_trivial, varproDualMatrix_def,
      smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have hD_pos := varproDualMatrix_posDef G A hlam hc hw hv
  have hcap_inv : ((1 : Matrix κ κ ℝ)⁻¹ + M * P⁻¹ * Mᴴ)⁻¹ =
      lam • (varproDualMatrix G w A lam v)⁻¹ := by
    rw [hcap_eq, inv_smul_posDef (inv_ne_zero hlam.ne') hD_pos, inv_inv]
  have hD_mul : (varproDualMatrix G w A lam v)⁻¹ * (M * W⁻¹ * Mᵀ) =
      1 - lam • (varproDualMatrix G w A lam v)⁻¹ := by
    have h1 : (varproDualMatrix G w A lam v)⁻¹ * varproDualMatrix G w A lam v = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD_pos.isUnit)
    rw [varproDualMatrix_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h1
    exact eq_sub_of_add_eq' h1
  rw [hwood, hcap_inv, hPinv]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show lam⁻¹ * (lam * lam⁻¹) = lam⁻¹ by field_simp [hlam.ne'], ← Matrix.mul_assoc M W⁻¹ Mᵀ,
    hD_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
    smul_sub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, sub_sub_cancel]

/-- Exact equality between the Woodbury dual solve and the primal solve. -/
theorem varproSystemWoodbury_eq_primal [Fintype κ] [DecidableEq κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 < lam) {v : EuclideanSpace ℝ γ} (hc : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ t, w t ≠ 0) (hv : ∀ t, v t ≠ 0) :
    Matrix.toEuclideanLin (varproPrimalMatrix G w A lam v)⁻¹ (A.adjoint y) =
      -(Matrix.toEuclideanLin (varproWeightMatrix G w v)⁻¹
        (A.adjoint (-(Matrix.toEuclideanLin (varproDualMatrix G w A lam v)⁻¹ y)))) := by
  have hlhs := congrArg (fun M ↦ Matrix.toEuclideanLin M y)
    (varproPrimalMatrix_inv_mul_transpose G A hlam hc hw hv)
  rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, Matrix.toLpLin_mul 2 2 2,
    LinearMap.comp_apply, Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply,
    toEuclideanLin_varproDataMatrix_transpose] at hlhs
  simpa [map_neg, neg_neg] using hlhs

/-- Bidirectional equivalence between the Woodbury dual system and the primal system. -/
theorem varproSystemWoodbury_iff_primal [Fintype κ] [DecidableEq κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 < lam) {v : EuclideanSpace ℝ γ} (hc : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ t, w t ≠ 0) (hv : ∀ t, v t ≠ 0)
    (x : EuclideanSpace ℝ ι) (alpha : EuclideanSpace ℝ κ) :
    (Matrix.toEuclideanLin (varproDualMatrix G w A lam v) alpha = -y ∧
        x = -(Matrix.toEuclideanLin (varproWeightMatrix G w v)⁻¹ (A.adjoint alpha))) ↔
      (Matrix.toEuclideanLin (varproPrimalMatrix G w A lam v) x = A.adjoint y ∧
        alpha = lam⁻¹ • (A x - y)) := by
  have hWdet := (Matrix.isUnit_iff_isUnit_det _).mp (varproWeightMatrix_posDef G hc hw hv).isUnit
  have hW_cancel : ∀ z : EuclideanSpace ℝ ι, Matrix.toEuclideanLin (varproWeightMatrix G w v)
      (Matrix.toEuclideanLin (varproWeightMatrix G w v)⁻¹ z) = z := fun z ↦ by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hWdet,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hW_cancel' : ∀ z : EuclideanSpace ℝ ι, Matrix.toEuclideanLin (varproWeightMatrix G w v)⁻¹
      (Matrix.toEuclideanLin (varproWeightMatrix G w v) z) = z := fun z ↦ by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hWdet,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hdual_op : Matrix.toEuclideanLin (varproDualMatrix G w A lam v) alpha =
      lam • alpha + A (Matrix.toEuclideanLin (varproWeightMatrix G w v)⁻¹ (A.adjoint alpha)) := by
    rw [varproDualMatrix_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_assoc, Matrix.toLpLin_mul 2 2 2,
      LinearMap.comp_apply, Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply,
      toEuclideanLin_varproDataMatrix_transpose, toEuclideanLin_varproDataMatrix]
  constructor
  · rintro ⟨hdual, hx⟩
    have hWx : Matrix.toEuclideanLin (varproWeightMatrix G w v) x = -(A.adjoint alpha) := by
      rw [hx, map_neg, hW_cancel]
    rw [hdual_op, show Matrix.toEuclideanLin (varproWeightMatrix G w v)⁻¹ (A.adjoint alpha) = -x
      from by rw [hx, neg_neg], map_neg] at hdual
    have hAx_eq : A x - y = lam • alpha := by rw [← neg_neg y, ← hdual]; abel
    refine ⟨?_, by rw [hAx_eq, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]⟩
    rw [toEuclideanLin_varproPrimalMatrix, hWx, smul_neg, ← map_smul, ← hAx_eq, map_sub]; abel
  · rintro ⟨hprimal, halpha⟩
    rw [toEuclideanLin_varproPrimalMatrix] at hprimal
    have hlam_alpha : lam • alpha = A x - y := by
      rw [halpha, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    have hWx : Matrix.toEuclideanLin (varproWeightMatrix G w v) x = -(A.adjoint alpha) := by
      have h1 : lam • Matrix.toEuclideanLin (varproWeightMatrix G w v) x =
          lam • -(A.adjoint alpha) := by
        rw [smul_neg, ← map_smul A.adjoint, hlam_alpha, map_sub, ← hprimal]; abel
      exact smul_right_injective (EuclideanSpace ℝ ι) hlam.ne' h1
    have hx : x = -(Matrix.toEuclideanLin (varproWeightMatrix G w v)⁻¹ (A.adjoint alpha)) := by
      rw [← hW_cancel' x, hWx, map_neg]
    refine ⟨?_, hx⟩
    rw [hdual_op, show Matrix.toEuclideanLin (varproWeightMatrix G w v)⁻¹ (A.adjoint alpha) = -x
      from by rw [hx, neg_neg], map_neg, hlam_alpha]; abel

/-- Existence and uniqueness of the lower-level KKT triple. -/
theorem existsUnique_isVarproLowerKKT [Fintype κ] (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 < lam) {v : EuclideanSpace ℝ γ} (hc : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ t, w t ≠ 0) (hv : ∀ t, v t ≠ 0) :
    ∃! p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ × EuclideanSpace ℝ (LiftedIdx G),
      IsVarproLowerKKT G w A y lam v p.1 p.2.1 p.2.2 := by
  let M := varproPrimalMatrix G w A lam v
  have hMdet := (Matrix.isUnit_iff_isUnit_det M).mp
    (varproPrimalMatrix_posDef G A hlam hc hw hv).isUnit
  let x₀ : EuclideanSpace ℝ ι := Matrix.toEuclideanLin M⁻¹ (A.adjoint y)
  refine ⟨(x₀, lam⁻¹ • (A x₀ - y),
      WithLp.toLp 2 (varproDiagInvSqMatrix G v *ᵥ liftOp G w x₀)), ?_, ?_⟩
  · refine (varproSystemPrimal_iff_isVarproLowerKKT G w A y hlam.ne' hv _ _ _).mp ⟨?_, rfl, rfl⟩
    change (Matrix.toEuclideanLin M ∘ₗ Matrix.toEuclideanLin M⁻¹) (A.adjoint y) = A.adjoint y
    rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv M hMdet, Matrix.toLpLin_one,
      LinearMap.id_apply]
  · rintro ⟨x, α, ξ⟩ hkkt
    have hsys := (varproSystemPrimal_iff_isVarproLowerKKT G w A y hlam.ne' hv x α ξ).mpr hkkt
    have hx : x = x₀ := by
      calc x = (Matrix.toEuclideanLin M⁻¹ ∘ₗ Matrix.toEuclideanLin M) x := by
            rw [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul M hMdet, Matrix.toLpLin_one,
              LinearMap.id_apply]
        _ = x₀ := by rw [LinearMap.comp_apply, hsys.1]
    subst hx; exact Prod.ext rfl (Prod.ext hsys.2.1 hsys.2.2)

/-- Primal-branch lower-level update. -/
def varproStepPrimalX [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : EuclideanSpace ℝ ι :=
  Matrix.toEuclideanLin (varproPrimalMatrix G w A lam v)⁻¹ (A.adjoint y)

theorem varproStepPrimalX_def [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : varproStepPrimalX G w A y lam v =
      Matrix.toEuclideanLin (varproPrimalMatrix G w A lam v)⁻¹ (A.adjoint y) := by rfl

section Algorithm

variable [Fintype κ] [DecidableEq κ]

/-- Woodbury-branch dual update. -/
def varproStepWoodburyAlpha (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : EuclideanSpace ℝ κ :=
  -(Matrix.toEuclideanLin (varproDualMatrix G w A lam v)⁻¹ y)

theorem varproStepWoodburyAlpha_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : varproStepWoodburyAlpha G w A y lam v =
      -(Matrix.toEuclideanLin (varproDualMatrix G w A lam v)⁻¹ y) := by rfl

/-- Woodbury-branch primal update. -/
def varproStepWoodburyX (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : EuclideanSpace ℝ ι :=
  -(Matrix.toEuclideanLin (varproWeightMatrix G w v)⁻¹
    (A.adjoint (varproStepWoodburyAlpha G w A y lam v)))

theorem varproStepWoodburyX_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : varproStepWoodburyX G w A y lam v =
      -(Matrix.toEuclideanLin (varproWeightMatrix G w v)⁻¹
        (A.adjoint (varproStepWoodburyAlpha G w A y lam v))) := by rfl

/-- Adaptive dimension-selecting lower-level update $x^{(k)}$. -/
def varproStepX (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : EuclideanSpace ℝ ι :=
  if Fintype.card ι ≤ Fintype.card κ then
    varproStepPrimalX G w A y lam v
  else
    varproStepWoodburyX G w A y lam v

theorem varproStepX_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : varproStepX G w A y lam v =
      if Fintype.card ι ≤ Fintype.card κ then varproStepPrimalX G w A y lam v
      else varproStepWoodburyX G w A y lam v := by rfl

/-- Lower-level multiplier $\xi^{(k)} = D_v L x^{(k)}$. -/
def varproStepXi (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : EuclideanSpace ℝ (LiftedIdx G) :=
  WithLp.toLp 2 (varproDiagInvSqMatrix G v *ᵥ liftOp G w (varproStepX G w A y lam v))

theorem varproStepXi_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : varproStepXi G w A y lam v = WithLp.toLp 2
      (varproDiagInvSqMatrix G v *ᵥ liftOp G w (varproStepX G w A y lam v)) := by rfl

/-- Upper-level gradient $g^{(k)} = v^{(k)} - v^{(k)} \odot (\|\xi^{(k)}_{J_t}\|^2)$. -/
def varproStepGrad (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) : EuclideanSpace ℝ γ :=
  varproGradVec G v (varproStepXi G w A y lam v)

theorem varproStepGrad_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (v : EuclideanSpace ℝ γ) :
    varproStepGrad G w A y lam v = varproGradVec G v (varproStepXi G w A y lam v) := by rfl

/-- Single gradient-descent VarPro step. -/
def varproStep (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam gamma : ℝ)
    (v : EuclideanSpace ℝ γ) : EuclideanSpace ℝ γ :=
  v - gamma • varproStepGrad G w A y lam v

theorem varproStep_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam gamma : ℝ)
    (v : EuclideanSpace ℝ γ) :
    varproStep G w A y lam gamma v = v - gamma • varproStepGrad G w A y lam v := by rfl

/-- Sequence of VarPro iterates $v^{(k)}$. -/
def varproSeq (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (gamma : ℕ → ℝ) (v0 : EuclideanSpace ℝ γ) : ℕ → EuclideanSpace ℝ γ
  | 0 => v0
  | k + 1 => varproStep G w A y lam (gamma k) (varproSeq G w A y lam gamma v0 k)

@[simp, grind =]
theorem varproSeq_zero (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (gamma : ℕ → ℝ) (v0 : EuclideanSpace ℝ γ) : varproSeq G w A y lam gamma v0 0 = v0 := by rfl

@[simp, grind =]
theorem varproSeq_succ (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (gamma : ℕ → ℝ) (v0 : EuclideanSpace ℝ γ) (k : ℕ) :
    varproSeq G w A y lam gamma v0 (k + 1) =
      varproStep G w A y lam (gamma k) (varproSeq G w A y lam gamma v0 k) := by rfl

theorem varproStepX_eq_varproStepPrimalX (G : γ → Finset ι) {w : γ → ℝ}
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) {lam : ℝ}
    (hlam : 0 < lam) {v : EuclideanSpace ℝ γ} (hc : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ t, w t ≠ 0) (hv : ∀ t, v t ≠ 0) :
    varproStepX G w A y lam v = varproStepPrimalX G w A y lam v := by
  rw [varproStepX_def]; split_ifs
  · rfl
  · rw [varproStepWoodburyX_def, varproStepWoodburyAlpha_def, varproStepPrimalX_def]
    exact (varproSystemWoodbury_eq_primal G A y hlam hc hw hv).symm

/-- Exact gradient certification for `varproStepGrad`. -/
theorem hasGradientAt_varproProjectedFn_varproStepGrad (G : γ → Finset ι)
    {w : γ → ℝ} (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) {v : EuclideanSpace ℝ γ} (hc : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ t, w t ≠ 0) (hv : ∀ t, v t ≠ 0) :
    HasGradientAt (varproProjectedFn G w A y lam) (varproStepGrad G w A y lam v) v := by
  let x₀ := varproStepX G w A y lam v
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (varproPrimalMatrix_posDef G A hlam hc hw hv).isUnit
  have hkkt : IsVarproLowerKKT G w A y lam v x₀ (lam⁻¹ • (A x₀ - y))
      (varproStepXi G w A y lam v) := by
    refine (varproSystemPrimal_iff_isVarproLowerKKT G w A y hlam.ne' hv x₀ _ _).mp
      ⟨?_, rfl, rfl⟩
    rw [show x₀ = varproStepPrimalX G w A y lam v from
      varproStepX_eq_varproStepPrimalX G A y hlam hc hw hv, varproStepPrimalX_def,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hMdet,
      Matrix.toLpLin_one, LinearMap.id_apply]
  exact hasGradientAt_varproProjectedFn_of_kkt G w A y hlam hkkt

end Algorithm

end MatricesAndSystems

end LowerLevelSystemsAndAlgorithm

section NonVacuityWitness

/-- Concrete non-vacuity witness on `Fin 2` verifying joint satisfiability of the VarPro KKT
system, strong duality, and upper-level gradient formula. -/
theorem exists_varpro_witness :
    ∃ (G : Fin 2 → Finset (Fin 2)) (w : Fin 2 → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (y : EuclideanSpace ℝ (Fin 2)) (lam : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (∀ i, ∃ t, i ∈ G t) ∧ (∀ t, 0 < w t) ∧ 0 < lam ∧ (∀ t, v t ≠ 0) ∧
      (∃ x α ξ, IsVarproLowerKKT G w A y lam v x α ξ ∧
        varproProjectedFn G w A y lam v = varproDualObj (G := G) y lam v α ξ ∧
        HasGradientAt (varproProjectedFn G w A y lam) (varproStepGrad G w A y lam v) v) := by
  let G : Fin 2 → Finset (Fin 2) := ![{0}, Finset.univ]
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let lam : ℝ := 1
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hc : ∀ i : Fin 2, ∃ t : Fin 2, i ∈ G t := fun i ↦ ⟨1, Finset.mem_univ i⟩
  have hw_pos : ∀ t, 0 < w t := fun _ ↦ zero_lt_one
  have hw_ne : ∀ t, w t ≠ 0 := fun t ↦ (hw_pos t).ne'
  have hv_ne : ∀ t, v t ≠ 0 := fun t ↦ by fin_cases t <;> simp [v]
  refine ⟨G, w, A, y, lam, v, hc, hw_pos, zero_lt_one, hv_ne, ?_⟩
  rcases existsUnique_isVarproLowerKKT G A y zero_lt_one hc hw_ne hv_ne with ⟨⟨x, α, ξ⟩, hkkt, _⟩
  exact ⟨x, α, ξ, hkkt, varproProjectedFn_eq_varproDualObj_of_kkt G w A y zero_lt_one hkkt,
    hasGradientAt_varproProjectedFn_varproStepGrad G A y zero_lt_one hc hw_ne hv_ne⟩

end NonVacuityWitness

end

end

end Papers.arxiv_2601_20697
