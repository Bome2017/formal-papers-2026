module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Jie Lu, "Robust Distributed
   Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection",
   arXiv:2602.22670, https://arxiv.org/abs/2602.22670. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Multi-Agent Carriers, Problem Equivalence, Weighted Norms, and Spectral Bounds

Core multi-agent Euclidean carriers, problem equivalence between consensus optimization and the
Laplacian-constrained reformulation, smoothness and consensus-matrix assumptions, neighbor
sparsity on simple graphs, squared weighted quadratic forms `wNorm`, and Kronecker Rayleigh bounds
for *Robust Distributed Nonconvex Optimization Enabling Communication Acceleration and Privacy
Protection* (`arXiv:2602.22670v1`), formalized under standard Lean axioms.

## Main declarations

* **Carriers & objectives**: `AgentVec`, `consensusSubspace`, `consensusOrth`, `replicateVec`,
  `globalObj`, `stackedObj`, `stackedGrad`.
* **Assumptions & problem equivalence**: `IsLocalSmooth`, `maxSmoothConst`,
  `hasLipschitzGrad_stackedObj_of_le`, `hasLipschitzGrad_stackedObj`, `IsLowerBoundedObj`,
  `optVal`, `IsConsensusMatrix`, `IsConsensusMatrix.sqrt`,
  `IsConsensusMatrix.kronIdMap_eq_zero_iff`, `IsConsensusMatrix.kronIdMap_sqrt_eq_zero_iff`,
  `IsConsensusMatrix.sInf_stackedObj_eq_optVal`, `IsConsensusMatrix.isMinOn_replicateVec_iff`,
  `IsConsensusMatrix.isMinOn_stackedObj_iff`, `isConsensusMatrix_iff_kronIdMap`,
  `isConsensusMatrix_consensusProjMatrix`, `isConsensusMatrix_lapMatrix`, `IsNeighborSparse`,
  `IsNeighborSparse.sum_eq_add_neighborFinset`, `IsNeighborSparse.sum_eq_insert_neighborFinset`,
  `isNeighborSparse_lapMatrix`.
* **Weighted norms & spectral bounds**: `wNorm`, `wNorm_nonneg`, `wNorm_mono`,
  `wNorm_add`, `wNorm_sub`, `wNorm_parallelogram`, `wNorm_add_le_two_mul`, `wNorm_sub_le_two_mul`,
  `two_mul_inner_kronIdMap_sub_eq`, `two_mul_inner_kronIdMap_sub_eq_right`,
  `two_mul_inner_kronIdMap_le_add`, `two_mul_neg_inner_kronIdMap_le_add`,
  `largestEigenvalue_eq_maxEigenvalue`, `minEigenvalue_mul_norm_sq_le_wNorm`,
  `wNorm_le_maxEigenvalue_mul_norm_sq`, `wNorm_le_largestEigenvalue_mul_norm_sq`,
  `norm_sq_kronIdMap_le_maxEigenvalue_mul_wNorm`,
  `norm_sq_kronIdMap_le_largestEigenvalue_mul_wNorm`,
  `norm_sq_kronIdMap_le_largestEigenvalue_sq_mul_norm_sq`,
  `norm_sq_le_maxEigenvalue_mul_wNorm_inv`, `norm_sq_le_largestEigenvalue_mul_wNorm_inv`,
  `secondSmallestEigenvalue_mul_wNorm_le_norm_sq_kronIdMap`,
  `wNorm_le_inv_secondSmallestEigenvalue_mul_norm_sq_kronIdMap`,
  `secondSmallestEigenvalue_mul_norm_sq_le_wNorm_of_mem_consensusOrth`.

## Source correspondence

Corresponds to `root.tex`, Section 2 and spectral preliminaries:
* Problem (1)–(2) and equivalence: `globalObj`, `stackedObj`, `consensusSubspace`,
  `IsConsensusMatrix.kronIdMap_sqrt_eq_zero_iff`, `IsConsensusMatrix.sInf_stackedObj_eq_optVal`,
  `IsConsensusMatrix.isMinOn_replicateVec_iff`, `IsConsensusMatrix.isMinOn_stackedObj_iff`.
* Assumptions 1–3 and neighbor sparsity (11): `IsLocalSmooth`, `hasLipschitzGrad_stackedObj`,
  `IsLowerBoundedObj`, `IsConsensusMatrix`, `IsNeighborSparse`,
  `IsNeighborSparse.sum_eq_insert_neighborFinset`.
* Rayleigh inequalities used in Section 4: `wNorm`,
  `secondSmallestEigenvalue_mul_wNorm_le_norm_sq_kronIdMap`,
  `wNorm_le_inv_secondSmallestEigenvalue_mul_norm_sq_kronIdMap`,
  `norm_sq_kronIdMap_le_maxEigenvalue_mul_wNorm`, `norm_sq_le_maxEigenvalue_mul_wNorm_inv`.

## Formalization Notes

None for the definitions and spectral inequalities in this module.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2602_22670

/-! ### 1. Multi-Agent Carriers, Consensus Subspaces, and Objectives -/

section Carriers

/-- Stacked multi-agent Euclidean space `ℝ^{N d} ≃ (EuclideanSpace ℝ (Fin d))^N` with `ℓ₂` norm. -/
abbrev AgentVec (N d : ℕ) := PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)

/-- Consensus subspace `S = {x : ∀ i j, x i = x j}`. -/
def consensusSubspace (N d : ℕ) : Set (AgentVec N d) := {x | ∀ i j, x i = x j}

/-- Orthogonal complement `S^⊥ = {x : ∑ i, x i = 0}` of the consensus subspace. -/
def consensusOrth (N d : ℕ) : Set (AgentVec N d) := {x | ∑ i, x i = 0}

/-- Constant consensus vector obtained by replicating `x` across `N` agents. -/
def replicateVec {N d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : AgentVec N d :=
  WithLp.toLp 2 fun _ ↦ x

/-- Global objective `f(x) = ∑ i, f_i(x)` on `ℝ^d`. -/
def globalObj {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, f i x

/-- Stacked separable objective `f̃(x) = ∑ i, f_i(x_i)` on `AgentVec N d`. -/
def stackedObj {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x : AgentVec N d) : ℝ :=
  ∑ i, f i (x i)

/-- Stacked gradient map `x ↦ (g_1(x_1), ..., g_N(x_N))` on `AgentVec N d`. -/
def stackedGrad {N d : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : AgentVec N d) : AgentVec N d :=
  WithLp.toLp 2 fun i ↦ g i (x i)

theorem consensusSubspace_def (N d : ℕ) :
    consensusSubspace N d = {x : AgentVec N d | ∀ i j, x i = x j} := rfl

@[simp, grind =] theorem mem_consensusSubspace_iff {N d : ℕ} {x : AgentVec N d} :
    x ∈ consensusSubspace N d ↔ ∀ i j, x i = x j := Iff.rfl

theorem consensusOrth_def (N d : ℕ) :
    consensusOrth N d = {x : AgentVec N d | ∑ i, x i = 0} := rfl

@[simp, grind =] theorem mem_consensusOrth_iff {N d : ℕ} {x : AgentVec N d} :
    x ∈ consensusOrth N d ↔ ∑ i, x i = 0 := Iff.rfl

theorem replicateVec_def {N d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    replicateVec (N := N) x = WithLp.toLp 2 fun _ ↦ x := rfl

@[simp, grind =] theorem replicateVec_apply {N d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (i : Fin N) : replicateVec (N := N) x i = x := rfl

@[simp] theorem replicateVec_zero (N d : ℕ) :
    replicateVec (N := N) (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

theorem replicateVec_add {N d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    replicateVec (N := N) (x + y) = replicateVec x + replicateVec y :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

theorem replicateVec_sub {N d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    replicateVec (N := N) (x - y) = replicateVec x - replicateVec y :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

theorem replicateVec_smul {N d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    replicateVec (N := N) (c • x) = c • replicateVec x :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

theorem norm_sq_replicateVec {N d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖replicateVec (N := N) x‖ ^ 2 = (N : ℝ) * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem replicateVec_injective {N d : ℕ} [NeZero N] :
    Function.Injective (replicateVec (N := N) (d := d)) := fun _ _ h ↦ by
  simpa using congrArg (fun v : AgentVec N d ↦ v 0) h

theorem replicateVec_mem_consensusSubspace {N d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    replicateVec (N := N) x ∈ consensusSubspace N d := fun _ _ ↦ rfl

theorem mem_consensusSubspace_iff_exists_replicateVec {N d : ℕ} {x : AgentVec N d} :
    x ∈ consensusSubspace N d ↔ ∃ z : EuclideanSpace ℝ (Fin d), x = replicateVec z := by
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ ↦ hz ▸ replicateVec_mem_consensusSubspace z⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, WithLp.ofLp_injective 2 <| funext fun i ↦ Fin.elim0 i⟩
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    exact ⟨x 0, WithLp.ofLp_injective 2 <| funext fun i ↦ hx i 0⟩

theorem inner_eq_zero_of_mem_consensusSubspace_of_mem_consensusOrth {N d : ℕ}
    {x y : AgentVec N d} (hx : x ∈ consensusSubspace N d) (hy : y ∈ consensusOrth N d) :
    ⟪x, y⟫_ℝ = 0 := by
  obtain ⟨z, rfl⟩ := mem_consensusSubspace_iff_exists_replicateVec.mp hx
  rw [PiLp.inner_apply]
  simp only [replicateVec_apply]
  rw [← inner_sum, mem_consensusOrth_iff.mp hy, inner_zero_right]

theorem mem_consensusOrth_iff_forall_inner_replicateVec_eq_zero {N d : ℕ} {y : AgentVec N d} :
    y ∈ consensusOrth N d ↔ ∀ z : EuclideanSpace ℝ (Fin d), ⟪replicateVec z, y⟫_ℝ = 0 := by
  refine ⟨fun hy z ↦ inner_eq_zero_of_mem_consensusSubspace_of_mem_consensusOrth
    (replicateVec_mem_consensusSubspace z) hy, fun h ↦ ?_⟩
  have hself := h (∑ i, y i)
  rw [PiLp.inner_apply] at hself
  simp only [replicateVec_apply] at hself
  rw [← inner_sum, inner_self_eq_zero] at hself
  exact hself

theorem mem_consensusSubspace_iff_forall_inner_consensusOrth_eq_zero {N d : ℕ}
    {x : AgentVec N d} :
    x ∈ consensusSubspace N d ↔ ∀ y ∈ consensusOrth N d, ⟪x, y⟫_ℝ = 0 := by
  refine ⟨fun hx _ hy ↦ inner_eq_zero_of_mem_consensusSubspace_of_mem_consensusOrth hx hy,
    fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro i; exact Fin.elim0 i
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    let xbar : EuclideanSpace ℝ (Fin d) := (N : ℝ)⁻¹ • ∑ i, x i
    let y : AgentVec N d := x - replicateVec xbar
    have hy : y ∈ consensusOrth N d := by
      simp only [mem_consensusOrth_iff, y, PiLp.sub_apply, replicateVec_apply,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      dsimp only [xbar]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN0, one_smul, sub_self]
    have hxy := h y hy
    have hrx : ⟪replicateVec xbar, y⟫_ℝ = 0 :=
      inner_eq_zero_of_mem_consensusSubspace_of_mem_consensusOrth
        (replicateVec_mem_consensusSubspace xbar) hy
    have hyy : ⟪y, y⟫_ℝ = 0 := by
      have hyx : y = x - replicateVec xbar := rfl
      rw [hyx, inner_sub_left, hxy, hrx, sub_zero]
    rw [inner_self_eq_zero] at hyy
    exact mem_consensusSubspace_iff_exists_replicateVec.mpr ⟨xbar, sub_eq_zero.mp hyy⟩

theorem globalObj_def {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : globalObj f x = ∑ i, f i x := rfl

theorem stackedObj_def {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : AgentVec N d) : stackedObj f x = ∑ i, f i (x i) := rfl

@[simp, grind =] theorem stackedObj_replicateVec {N d : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stackedObj f (replicateVec x) = globalObj f x := rfl

theorem stackedGrad_def {N d : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : AgentVec N d) : stackedGrad g x = WithLp.toLp 2 fun i ↦ g i (x i) := rfl

@[simp, grind =] theorem stackedGrad_apply {N d : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : AgentVec N d) (i : Fin N) : stackedGrad g x i = g i (x i) := rfl

end Carriers

/-! ### 2. Smoothness, Lower Boundedness, Consensus Matrix, and Neighbor Sparsity -/

section Assumptions

/-- Smoothness assumption: each local objective `f_i` has `M_i`-Lipschitz gradient `g_i` with
`0 < M_i`. -/
class IsLocalSmooth {N d : ℕ} (M : Fin N → ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  pos : ∀ i, 0 < M i
  hasLipschitzGrad : ∀ i, TauCeti.HasLipschitzGrad (M i) (f i) (g i)

/-- Uniform smoothness constant `M̄ = max_i M_i` for nonempty agent sets. -/
noncomputable def maxSmoothConst {N : ℕ} [NeZero N] (M : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty M

theorem maxSmoothConst_def {N : ℕ} [NeZero N] (M : Fin N → ℝ) :
    maxSmoothConst M = Finset.univ.sup' Finset.univ_nonempty M := rfl

theorem le_maxSmoothConst {N : ℕ} [NeZero N] (M : Fin N → ℝ) (i : Fin N) :
    M i ≤ maxSmoothConst M :=
  Finset.le_sup' M (Finset.mem_univ i)

theorem maxSmoothConst_pos {N : ℕ} [NeZero N] {M : Fin N → ℝ} (hM : ∀ i, 0 < M i) :
    0 < maxSmoothConst M :=
  (hM 0).trans_le (le_maxSmoothConst M 0)

/-- The stacked objective `stackedObj f` is `Mbar`-smooth whenever each `f_i` is `M_i`-smooth
with `M_i ≤ Mbar` and `0 ≤ Mbar`. -/
theorem hasLipschitzGrad_stackedObj_of_le {N d : ℕ} {M : Fin N → ℝ} {Mbar : ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hMbar : 0 ≤ Mbar) (hf : ∀ i, TauCeti.HasLipschitzGrad (M i) (f i) (g i))
    (hle : ∀ i, M i ≤ Mbar) :
    TauCeti.HasLipschitzGrad Mbar (stackedObj f) (stackedGrad g) := by
  refine ⟨hMbar, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hterm : ∀ i : Fin N, HasFDerivAt (fun z : AgentVec N d ↦ f i (z i))
        ((innerSL ℝ (g i (x i))).comp
          (PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i)) x := fun i ↦
      ((hf i).hasFDerivAt (x i)).comp x
        (PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).hasFDerivAt
    have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin N))) fun i _ ↦ hterm i
    have hclm : (∑ i : Fin N, (innerSL ℝ (g i (x i))).comp
        (PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i)) =
        innerSL ℝ (stackedGrad g x) := by
      ext v
      simp [PiLp.inner_apply, PiLp.proj_apply]
    rw [hclm] at hsum
    convert hsum using 1
    ext z
    simp [stackedObj_def]
  · refine le_of_sq_le_sq ?_ (mul_nonneg hMbar (norm_nonneg _))
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : ‖g i (x i) - g i (y i)‖ ≤ Mbar * ‖x i - y i‖ :=
      ((hf i).lipschitz (x i) (y i)).trans
        (mul_le_mul_of_nonneg_right (hle i) (norm_nonneg _))
    rw [PiLp.sub_apply, PiLp.sub_apply, stackedGrad_apply, stackedGrad_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hi 2

/-- Under `IsLocalSmooth M f g` on a nonempty agent network, `stackedObj f` has
`maxSmoothConst M`-Lipschitz gradient `stackedGrad g`. -/
theorem hasLipschitzGrad_stackedObj {N d : ℕ} [NeZero N] (M : Fin N → ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    [IsLocalSmooth M f g] :
    TauCeti.HasLipschitzGrad (maxSmoothConst M) (stackedObj f) (stackedGrad g) :=
  hasLipschitzGrad_stackedObj_of_le
    (maxSmoothConst_pos (@IsLocalSmooth.pos N d M f g _)).le
    IsLocalSmooth.hasLipschitzGrad (le_maxSmoothConst M)

/-- Lower boundedness assumption: the global objective `globalObj f` is bounded below. -/
class IsLowerBoundedObj {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  bddBelow : BddBelow (Set.range (globalObj f))

/-- Optimal value `f^* = inf_x f(x)` of the global optimization problem. -/
noncomputable def optVal {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf (Set.range (globalObj f))

theorem optVal_def {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    optVal f = sInf (Set.range (globalObj f)) := rfl

theorem isGLB_optVal {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    [IsLowerBoundedObj f] : IsGLB (Set.range (globalObj f)) (optVal f) :=
  isGLB_csInf (Set.range_nonempty _) IsLowerBoundedObj.bddBelow

theorem optVal_le {N d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    [IsLowerBoundedObj f] (x : EuclideanSpace ℝ (Fin d)) : optVal f ≤ globalObj f x :=
  (isGLB_optVal f).1 ⟨x, rfl⟩

theorem isLowerBoundedObj_iff_exists_isGLB {N d : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLowerBoundedObj f ↔ ∃ fStar : ℝ, IsGLB (Set.range (globalObj f)) fStar :=
  ⟨fun h ↦ ⟨optVal f, @isGLB_optVal N d f h⟩, fun ⟨_, hf⟩ ↦ ⟨hf.bddBelow⟩⟩

/-- Consensus weight matrix assumption: `P` is symmetric positive semidefinite and its kernel
consists precisely of the constant vectors. -/
structure IsConsensusMatrix {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) : Prop where
  posSemidef : P.PosSemidef
  mulVec_eq_zero_iff : ∀ x : Fin N → ℝ, P *ᵥ x = 0 ↔ ∀ i j, x i = x j

namespace IsConsensusMatrix

variable {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P)
include hP

theorem isHermitian : P.IsHermitian := hP.posSemidef.isHermitian

theorem isSymm : P.IsSymm := hP.posSemidef.isHermitian.isSymm

theorem mulVec_const (c : ℝ) : P *ᵥ (fun _ ↦ c) = 0 :=
  (hP.mulVec_eq_zero_iff _).mpr fun _ _ ↦ rfl

theorem mulVec_one : P *ᵥ (fun _ ↦ 1) = 0 := hP.mulVec_const 1

/-- The square root `CFC.sqrt P` of a consensus matrix is again a consensus matrix. -/
theorem sqrt : IsConsensusMatrix (CFC.sqrt P) := by
  have hSpsd : (CFC.sqrt P).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)
  refine ⟨hSpsd, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · have hPx : P *ᵥ x = 0 := by
      rw [← CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg, ← Matrix.mulVec_mulVec, hx,
        Matrix.mulVec_zero]
    exact (hP.mulVec_eq_zero_iff x).mp hPx
  · have hPx : P *ᵥ x = 0 := (hP.mulVec_eq_zero_iff x).mpr hx
    have hdot : (CFC.sqrt P *ᵥ x) ⬝ᵥ (CFC.sqrt P *ᵥ x) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, hSpsd.isHermitian.eq,
        Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg, hPx,
        zero_dotProduct]
    exact dotProduct_self_eq_zero.mp hdot

/-- Null space of `P ⊗ I_d` on `AgentVec N d` equals `consensusSubspace N d`. -/
theorem kronIdMap_eq_zero_iff {d : ℕ} (x : AgentVec N d) :
    Matrix.kronIdMap P x = 0 ↔ x ∈ consensusSubspace N d := by
  constructor
  · intro hx i j
    ext k
    have hcol : P *ᵥ (fun m ↦ x m k) = 0 := by
      ext r
      have hr := congrArg (fun z : AgentVec N d ↦ (z r) k) hx
      simpa [Matrix.kronIdMap_apply, Matrix.mulVec, dotProduct] using hr
    exact (hP.mulVec_eq_zero_iff _).mp hcol i j
  · intro hx
    obtain ⟨z, rfl⟩ := mem_consensusSubspace_iff_exists_replicateVec.mp hx
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    have hrow : ∑ j, P i j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hP.mulVec_one i
    simp [Matrix.kronIdMap_apply, replicateVec_apply, ← Finset.sum_smul, hrow]

/-- Null space of `L^{1/2} = (CFC.sqrt P) ⊗ I_d` on `AgentVec N d` equals `consensusSubspace`. -/
theorem kronIdMap_sqrt_eq_zero_iff {d : ℕ} (x : AgentVec N d) :
    Matrix.kronIdMap (CFC.sqrt P) x = 0 ↔ x ∈ consensusSubspace N d :=
  hP.sqrt.kronIdMap_eq_zero_iff x

private theorem image_stackedObj_eq_range_globalObj {d : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    stackedObj f '' {x | Matrix.kronIdMap (CFC.sqrt P) x = 0} = Set.range (globalObj f) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxS : x ∈ consensusSubspace N d := (hP.kronIdMap_sqrt_eq_zero_iff x).mp hx
    obtain ⟨z, rfl⟩ := mem_consensusSubspace_iff_exists_replicateVec.mp hxS
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨replicateVec z, ?_, rfl⟩
    exact (hP.kronIdMap_sqrt_eq_zero_iff (replicateVec z)).mpr
      (replicateVec_mem_consensusSubspace z)

theorem bddBelow_stackedObj_iff {d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    BddBelow (stackedObj f '' {x | Matrix.kronIdMap (CFC.sqrt P) x = 0}) ↔
      IsLowerBoundedObj f := by
  rw [hP.image_stackedObj_eq_range_globalObj]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.bddBelow⟩

/-- The constrained problem over `L^{1/2} x = 0` has the same infimal value as `globalObj f`. -/
theorem sInf_stackedObj_eq_optVal {d : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    sInf (stackedObj f '' {x | Matrix.kronIdMap (CFC.sqrt P) x = 0}) = optVal f := by
  rw [hP.image_stackedObj_eq_range_globalObj, optVal_def]

/-- Global minimizers of `globalObj f` correspond via `replicateVec` to minimizers of
`stackedObj f` over `{x | Matrix.kronIdMap (CFC.sqrt P) x = 0}`. -/
theorem isMinOn_replicateVec_iff {d : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (globalObj f) Set.univ x ↔
      IsMinOn (stackedObj f) {y | Matrix.kronIdMap (CFC.sqrt P) y = 0} (replicateVec x) := by
  refine ⟨fun hx y hy ↦ ?_, fun hx y _ ↦ ?_⟩
  · have hyS : y ∈ consensusSubspace N d := (hP.kronIdMap_sqrt_eq_zero_iff y).mp hy
    obtain ⟨z, rfl⟩ := mem_consensusSubspace_iff_exists_replicateVec.mp hyS
    simpa using hx (Set.mem_univ z)
  · simpa using hx ((hP.kronIdMap_sqrt_eq_zero_iff (replicateVec y)).mpr
      (replicateVec_mem_consensusSubspace y))

/-- Every feasible minimizer of `stackedObj f` over `{y | L^{1/2} y = 0}` is of the form
`replicateVec x` for a global minimizer `x` of `globalObj f`. -/
theorem isMinOn_stackedObj_iff {d : ℕ} [NeZero N]
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) {y : AgentVec N d}
    (hy : Matrix.kronIdMap (CFC.sqrt P) y = 0) :
    IsMinOn (stackedObj f) {z | Matrix.kronIdMap (CFC.sqrt P) z = 0} y ↔
      ∃ x, replicateVec x = y ∧ IsMinOn (globalObj f) Set.univ x := by
  obtain ⟨x, rfl⟩ := mem_consensusSubspace_iff_exists_replicateVec.mp
    ((hP.kronIdMap_sqrt_eq_zero_iff y).mp hy)
  refine ⟨fun hmin ↦ ⟨x, rfl, (hP.isMinOn_replicateVec_iff f x).mpr hmin⟩, ?_⟩
  rintro ⟨x', hx', hmin⟩
  have heq : x' = x := replicateVec_injective hx'
  subst heq
  exact (hP.isMinOn_replicateVec_iff f x').mp hmin

end IsConsensusMatrix

/-- Characterization of `IsConsensusMatrix P` via `Null(P ⊗ I_d) = S` for `d ≥ 1`. -/
theorem isConsensusMatrix_iff_kronIdMap {N d : ℕ} [NeZero d] {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) :
    IsConsensusMatrix P ↔
      ∀ x : AgentVec N d, Matrix.kronIdMap P x = 0 ↔ x ∈ consensusSubspace N d := by
  refine ⟨fun hc x ↦ hc.kronIdMap_eq_zero_iff x, fun hk ↦ ⟨hP, fun v ↦ ?_⟩⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u 0) h0
    simp [e₀] at this
  let x : AgentVec N d := WithLp.toLp 2 fun i ↦ v i • e₀
  have h1 : P *ᵥ v = 0 ↔ Matrix.kronIdMap P x = 0 := by
    constructor
    · intro hv
      refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
      have hvi : ∑ j, P i j * v j = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hv i
      simp [Matrix.kronIdMap_apply, x, smul_smul, ← Finset.sum_smul, hvi]
    · intro hx
      ext i
      have hxi := congrArg (fun z : AgentVec N d ↦ z i) hx
      simp only [Matrix.kronIdMap_apply, x, smul_smul, ← Finset.sum_smul,
        PiLp.zero_apply, smul_eq_zero] at hxi
      exact hxi.resolve_right he₀
  have h2 : x ∈ consensusSubspace N d ↔ ∀ i j, v i = v j := by
    constructor
    · intro hx i j
      exact smul_left_injective ℝ he₀ (hx i j)
    · intro hv i j
      change v i • e₀ = v j • e₀
      rw [hv i j]
  exact h1.trans ((hk x).trans h2)

/-- The centering projection matrix `Matrix.consensusProjMatrix (Fin N)` satisfies
`IsConsensusMatrix`. -/
theorem isConsensusMatrix_consensusProjMatrix (N : ℕ) :
    IsConsensusMatrix (Matrix.consensusProjMatrix (Fin N)) where
  posSemidef := Matrix.posSemidef_consensusProjMatrix
  mulVec_eq_zero_iff x := by
    rw [Matrix.consensusProjMatrix_mulVec_eq_zero_iff]
    refine ⟨fun ⟨c, hc⟩ i j ↦ by simp [hc], fun h ↦ ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨0, funext fun i ↦ Fin.elim0 i⟩
    · exact ⟨x ⟨0, hN⟩, funext fun i ↦ h i ⟨0, hN⟩⟩

/-- For a connected simple graph `G` on `Fin N`, the graph Laplacian `G.lapMatrix ℝ` satisfies
`IsConsensusMatrix`. -/
theorem isConsensusMatrix_lapMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.Connected) : IsConsensusMatrix (G.lapMatrix ℝ) where
  posSemidef := G.posSemidef_lapMatrix ℝ
  mulVec_eq_zero_iff x := by
    rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    exact ⟨fun h i j ↦ h i j (hG.preconnected i j), fun h i j _ ↦ h i j⟩

/-- Neighbor-sparsity predicate: off-diagonal entries vanish outside the graph edges `G.Adj`. -/
def IsNeighborSparse {N : ℕ} (G : SimpleGraph (Fin N)) (P : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬ G.Adj i j → P i j = 0

theorem isNeighborSparse_def {N : ℕ} (G : SimpleGraph (Fin N)) (P : Matrix (Fin N) (Fin N) ℝ) :
    IsNeighborSparse G P ↔ ∀ i j, i ≠ j → ¬ G.Adj i j → P i j = 0 := Iff.rfl

@[simp, grind =] theorem isNeighborSparse_iff {N : ℕ} (G : SimpleGraph (Fin N))
    (P : Matrix (Fin N) (Fin N) ℝ) :
    IsNeighborSparse G P ↔ ∀ i j, i ≠ j → ¬ G.Adj i j → P i j = 0 := Iff.rfl

/-- Splits a neighbor-sparse matrix sum at node `i` into its self-term and `G.neighborFinset i`. -/
theorem IsNeighborSparse.sum_eq_add_neighborFinset {N : ℕ} {G : SimpleGraph (Fin N)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hsp : IsNeighborSparse G P)
    {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (i : Fin N) [Fintype (G.neighborSet i)] (y : Fin N → M) :
    ∑ j, P i j • y j = P i i • y i + ∑ j ∈ G.neighborFinset i, P i j • y j := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ P i j • y j) (Finset.mem_univ i)]
  congr 1
  refine (Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hjn ↦ ?_)).symm
  · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
    intro hij
    rw [hij] at hj
    exact G.notMem_neighborFinset_self i hj
  · rw [Finset.mem_erase] at hj
    rw [SimpleGraph.mem_neighborFinset] at hjn
    rw [hsp i j hj.1.symm hjn, zero_smul]

/-- Writes a neighbor-sparse matrix sum at node `i` over the closed neighborhood
`insert i (G.neighborFinset i)`. -/
theorem IsNeighborSparse.sum_eq_insert_neighborFinset {N : ℕ} {G : SimpleGraph (Fin N)}
    {P : Matrix (Fin N) (Fin N) ℝ} (hsp : IsNeighborSparse G P)
    {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (i : Fin N) [Fintype (G.neighborSet i)] (y : Fin N → M) :
    ∑ j, P i j • y j = ∑ j ∈ insert i (G.neighborFinset i), P i j • y j := by
  rw [Finset.sum_insert (G.notMem_neighborFinset_self i)]
  exact hsp.sum_eq_add_neighborFinset i y

/-- The graph Laplacian `G.lapMatrix ℝ` is neighbor-sparse with respect to `G`. -/
theorem isNeighborSparse_lapMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    IsNeighborSparse G (G.lapMatrix ℝ) := fun i j hij hnot ↦ by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij, hnot]

end Assumptions

/-! ### 3. Weighted Quadratic Forms and Spectral Rayleigh Bounds -/

section WeightedNormsAndSpectral

/-- Squared `M`-weighted quadratic form `‖x‖_M^2 = ⟪x, (M ⊗ I_d) x⟫_ℝ` on `AgentVec N d`. -/
noncomputable def wNorm {N d : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (x : AgentVec N d) : ℝ :=
  ⟪x, Matrix.kronIdMap M x⟫_ℝ

theorem wNorm_def {N d : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (x : AgentVec N d) :
    wNorm M x = ⟪x, Matrix.kronIdMap M x⟫_ℝ := rfl

@[simp, grind =] theorem wNorm_zero {N d : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    wNorm M (0 : AgentVec N d) = 0 := by simp [wNorm_def]

@[simp, grind =] theorem wNorm_zero_matrix {N d : ℕ} (x : AgentVec N d) :
    wNorm (0 : Matrix (Fin N) (Fin N) ℝ) x = 0 := by simp [wNorm_def]

@[simp, grind =] theorem wNorm_neg {N d : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (x : AgentVec N d) : wNorm M (-x) = wNorm M x := by simp [wNorm_def]

@[simp, grind =] theorem wNorm_smul {N d : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (c : ℝ) (x : AgentVec N d) : wNorm M (c • x) = c ^ 2 * wNorm M x := by
  simp only [wNorm_def, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
  ring

@[simp, grind =] theorem wNorm_one {N d : ℕ} (x : AgentVec N d) :
    wNorm (1 : Matrix (Fin N) (Fin N) ℝ) x = ‖x‖ ^ 2 := by
  simp [wNorm_def]

@[simp, grind =] theorem wNorm_smul_matrix {N d : ℕ} (c : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (x : AgentVec N d) :
    wNorm (c • M) x = c * wNorm M x := by
  simp [wNorm_def, Matrix.kronIdMap_smul, inner_smul_right]

theorem wNorm_add_matrix {N d : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ) (x : AgentVec N d) :
    wNorm (M₁ + M₂) x = wNorm M₁ x + wNorm M₂ x := by
  simp [wNorm_def, Matrix.kronIdMap_add, inner_add_right]

theorem wNorm_sub_matrix {N d : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ) (x : AgentVec N d) :
    wNorm (M₁ - M₂) x = wNorm M₁ x - wNorm M₂ x := by
  simp [wNorm_def, Matrix.kronIdMap_sub, inner_sub_right]

/-- Nonnegativity of `wNorm M x` for positive semidefinite `M`. -/
theorem wNorm_nonneg {N d : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef)
    (x : AgentVec N d) : 0 ≤ wNorm M x :=
  hM.inner_kronIdMap_nonneg x

/-- Monotonicity of `wNorm` under the Löwner order `M₁ ≤ M₂`. -/
theorem wNorm_mono {N d : ℕ} {M₁ M₂ : Matrix (Fin N) (Fin N) ℝ}
    (hM : (M₂ - M₁).PosSemidef) (x : AgentVec N d) : wNorm M₁ x ≤ wNorm M₂ x := by
  have h := hM.inner_kronIdMap_nonneg x
  rw [← wNorm_def, wNorm_sub_matrix] at h
  linarith

theorem inner_kronIdMap_comm {N d : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (x y : AgentVec N d) :
    ⟪x, Matrix.kronIdMap M y⟫_ℝ = ⟪Matrix.kronIdMap M x, y⟫_ℝ := by
  rw [Matrix.inner_kronIdMap_right, hM.isSymm]

/-- Quadratic expansion of `wNorm M (x + y)` for symmetric `M`. -/
theorem wNorm_add {N d : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (x y : AgentVec N d) :
    wNorm M (x + y) = wNorm M x + 2 * ⟪x, Matrix.kronIdMap M y⟫_ℝ + wNorm M y := by
  simp only [wNorm_def, map_add, inner_add_left, inner_add_right]
  have hcross : ⟪y, Matrix.kronIdMap M x⟫_ℝ = ⟪x, Matrix.kronIdMap M y⟫_ℝ := by
    rw [real_inner_comm, inner_kronIdMap_comm hM]
  rw [hcross]
  ring

/-- Quadratic expansion of `wNorm M (x - y)` for symmetric `M`. -/
theorem wNorm_sub {N d : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (x y : AgentVec N d) :
    wNorm M (x - y) = wNorm M x - 2 * ⟪x, Matrix.kronIdMap M y⟫_ℝ + wNorm M y := by
  simpa only [sub_eq_add_neg, wNorm_neg, map_neg, inner_neg_right, mul_neg] using
    wNorm_add hM x (-y)

/-- Parallelogram law for the weighted quadratic form `wNorm M`. -/
theorem wNorm_parallelogram {N d : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (x y : AgentVec N d) :
    wNorm M (x + y) + wNorm M (x - y) = 2 * wNorm M x + 2 * wNorm M y := by
  simp only [wNorm_def, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right]
  ring

/-- Triangle bound `‖x + y‖_M^2 ≤ 2 ‖x‖_M^2 + 2 ‖y‖_M^2` for positive semidefinite `M`. -/
theorem wNorm_add_le_two_mul {N d : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef)
    (x y : AgentVec N d) : wNorm M (x + y) ≤ 2 * wNorm M x + 2 * wNorm M y := by
  linarith [wNorm_parallelogram M x y, wNorm_nonneg hM (x - y)]

/-- Triangle bound `‖x - y‖_M^2 ≤ 2 ‖x‖_M^2 + 2 ‖y‖_M^2` for positive semidefinite `M`. -/
theorem wNorm_sub_le_two_mul {N d : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef)
    (x y : AgentVec N d) : wNorm M (x - y) ≤ 2 * wNorm M x + 2 * wNorm M y := by
  linarith [wNorm_parallelogram M x y, wNorm_nonneg hM (x + y)]

/-- Three-point identity `2 ⟨(M ⊗ I)(a - b), a⟩ = ‖a‖_M^2 - ‖b‖_M^2 + ‖a - b‖_M^2`. -/
theorem two_mul_inner_kronIdMap_sub_eq {N d : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (a b : AgentVec N d) :
    2 * ⟪Matrix.kronIdMap M (a - b), a⟫_ℝ = wNorm M a - wNorm M b + wNorm M (a - b) := by
  rw [real_inner_comm, map_sub, inner_sub_right]
  change 2 * (wNorm M a - ⟪a, Matrix.kronIdMap M b⟫_ℝ) = _
  linarith [wNorm_sub hM a b]

/-- Three-point identity `2 ⟨(M ⊗ I)(a - b), b⟩ = ‖a‖_M^2 - ‖b‖_M^2 - ‖a - b‖_M^2`. -/
theorem two_mul_inner_kronIdMap_sub_eq_right {N d : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (a b : AgentVec N d) :
    2 * ⟪Matrix.kronIdMap M (a - b), b⟫_ℝ = wNorm M a - wNorm M b - wNorm M (a - b) := by
  rw [map_sub, inner_sub_left, ← inner_kronIdMap_comm hM]
  nth_rw 2 [real_inner_comm]
  change 2 * (⟪a, Matrix.kronIdMap M b⟫_ℝ - wNorm M b) = _
  linarith [wNorm_sub hM a b]

/-- Cauchy-Schwarz / Young bound `2 ⟨x, (M ⊗ I) y⟩ ≤ ‖x‖_M^2 + ‖y‖_M^2`. -/
theorem two_mul_inner_kronIdMap_le_add {N d : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosSemidef) (x y : AgentVec N d) :
    2 * ⟪x, Matrix.kronIdMap M y⟫_ℝ ≤ wNorm M x + wNorm M y := by
  linarith [wNorm_sub hM.isHermitian x y, wNorm_nonneg hM (x - y)]

/-- Cauchy-Schwarz / Young bound `-2 ⟨x, (M ⊗ I) y⟩ ≤ ‖x‖_M^2 + ‖y‖_M^2`. -/
theorem two_mul_neg_inner_kronIdMap_le_add {N d : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosSemidef) (x y : AgentVec N d) :
    -2 * ⟪x, Matrix.kronIdMap M y⟫_ℝ ≤ wNorm M x + wNorm M y := by
  linarith [wNorm_add hM.isHermitian x y, wNorm_nonneg hM (x + y)]

theorem norm_sq_kronIdMap_eq_wNorm_mul {N d : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (x : AgentVec N d) :
    ‖Matrix.kronIdMap M x‖ ^ 2 = wNorm (M * M) x := by
  rw [Matrix.norm_kronIdMap_sq_eq_inner, hM.isSymm, wNorm_def]

section SpectralBounds

theorem isHermitian_spectral_form {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) :
    P = (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      Matrix.diagonal hP.eigenvalues * star (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
  simpa [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hP.spectral_theorem

theorem posSemidef_eigenvectorUnitary_conj {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ((hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal d *
      star (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)).PosSemidef :=
  (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
    (U := (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)) Unitary.isUnit_coe).mpr
    (Matrix.posSemidef_diagonal_iff.mpr hd)

theorem posDef_eigenvectorUnitary_conj {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) :
    ((hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal d *
      star (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
  (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (U := (hP.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)) Unitary.isUnit_coe).mpr
    (Matrix.posDef_diagonal_iff.mpr hd)

/-- Equivalence between `Matrix.largestEigenvalue` and `Matrix.IsHermitian.maxEigenvalue`. -/
theorem largestEigenvalue_eq_maxEigenvalue {N : ℕ} [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) : Matrix.largestEigenvalue hM = hM.maxEigenvalue := by
  rw [Matrix.largestEigenvalue_def, Matrix.IsHermitian.maxEigenvalue_def]

/-- Lower Rayleigh bound `λ_min(M) * ‖x‖^2 ≤ ‖x‖_M^2` on `AgentVec N d`. -/
theorem minEigenvalue_mul_norm_sq_le_wNorm {N d : ℕ} [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (x : AgentVec N d) :
    hM.minEigenvalue * ‖x‖ ^ 2 ≤ wNorm M x := by
  have hpsd : (M - hM.minEigenvalue • 1).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hM.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))) fun v ↦ ?_
    simpa [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using
      hM.minEigenvalue_mul_dotProduct_le v
  have h := hpsd.inner_kronIdMap_nonneg x
  rw [← wNorm_def, wNorm_sub_matrix, wNorm_smul_matrix, wNorm_one] at h
  linarith

/-- Upper Rayleigh bound `‖x‖_M^2 ≤ λ_max(M) * ‖x‖^2` on `AgentVec N d`. -/
theorem wNorm_le_maxEigenvalue_mul_norm_sq {N d : ℕ} [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (x : AgentVec N d) :
    wNorm M x ≤ hM.maxEigenvalue * ‖x‖ ^ 2 := by
  have hpsd : (hM.maxEigenvalue • 1 - M).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub hM) fun v ↦ ?_
    simpa [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using
      hM.dotProduct_le_maxEigenvalue_mul v
  have h := hpsd.inner_kronIdMap_nonneg x
  rw [← wNorm_def, wNorm_sub_matrix, wNorm_smul_matrix, wNorm_one] at h
  linarith

/-- Upper Rayleigh bound expressed in terms of `Matrix.largestEigenvalue`. -/
theorem wNorm_le_largestEigenvalue_mul_norm_sq {N d : ℕ} [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (x : AgentVec N d) :
    wNorm M x ≤ Matrix.largestEigenvalue hM * ‖x‖ ^ 2 := by
  rw [largestEigenvalue_eq_maxEigenvalue]
  exact wNorm_le_maxEigenvalue_mul_norm_sq hM x

/-- Operator-norm bound `‖(M ⊗ I_d) x‖^2 ≤ λ_max(M) * ‖x‖_M^2` for positive semidefinite `M`. -/
theorem norm_sq_kronIdMap_le_maxEigenvalue_mul_wNorm {N d : ℕ} [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef) (x : AgentVec N d) :
    ‖Matrix.kronIdMap M x‖ ^ 2 ≤ hM.isHermitian.maxEigenvalue * wNorm M x := by
  let hMh := hM.isHermitian
  let U : Matrix (Fin N) (Fin N) ℝ := hMh.eigenvectorUnitary
  have hspec := isHermitian_spectral_form hMh
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self hMh.eigenvectorUnitary
  have hMM : M * M = U * Matrix.diagonal (fun i ↦ hMh.eigenvalues i ^ 2) * star U := by
    conv_lhs => rw [hspec]
    calc (U * Matrix.diagonal hMh.eigenvalues * star U) *
          (U * Matrix.diagonal hMh.eigenvalues * star U)
        = U * Matrix.diagonal hMh.eigenvalues * (star U * U) *
            Matrix.diagonal hMh.eigenvalues * star U := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hMh.eigenvalues * Matrix.diagonal hMh.eigenvalues) * star U := by
        simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ hMh.eigenvalues i ^ 2) * star U := by
        rw [Matrix.diagonal_mul_diagonal]; simp [sq]
  have hsmul : hMh.maxEigenvalue • M =
      U * Matrix.diagonal (fun i ↦ hMh.maxEigenvalue * hMh.eigenvalues i) * star U := by
    conv_lhs => enter [2]; rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hdiff : hMh.maxEigenvalue • M - M * M =
      U * Matrix.diagonal (fun i ↦ hMh.maxEigenvalue * hMh.eigenvalues i - hMh.eigenvalues i ^ 2) *
        star U := by
    rw [hsmul, hMM, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hpsd : (hMh.maxEigenvalue • M - M * M).PosSemidef := by
    rw [hdiff]
    refine posSemidef_eigenvectorUnitary_conj hMh fun i ↦ ?_
    have hnn := hM.eigenvalues_nonneg i
    have hle := hMh.eigenvalues_le_maxEigenvalue i
    nlinarith
  have hnonneg := hpsd.inner_kronIdMap_nonneg x
  rw [← wNorm_def, wNorm_sub_matrix, wNorm_smul_matrix, ← norm_sq_kronIdMap_eq_wNorm_mul hMh]
    at hnonneg
  linarith

/-- Operator-norm bound `‖(M ⊗ I_d) x‖^2 ≤ Matrix.largestEigenvalue hM * ‖x‖_M^2`. -/
theorem norm_sq_kronIdMap_le_largestEigenvalue_mul_wNorm {N d : ℕ} [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef) (x : AgentVec N d) :
    ‖Matrix.kronIdMap M x‖ ^ 2 ≤ Matrix.largestEigenvalue hM.isHermitian * wNorm M x := by
  rw [largestEigenvalue_eq_maxEigenvalue]
  exact norm_sq_kronIdMap_le_maxEigenvalue_mul_wNorm hM x

/-- Euclidean operator-norm bound `‖(M ⊗ I_d) x‖^2 ≤ Matrix.largestEigenvalue hM ^ 2 * ‖x‖^2`. -/
theorem norm_sq_kronIdMap_le_largestEigenvalue_sq_mul_norm_sq {N d : ℕ} [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef) (x : AgentVec N d) :
    ‖Matrix.kronIdMap M x‖ ^ 2 ≤ Matrix.largestEigenvalue hM.isHermitian ^ 2 * ‖x‖ ^ 2 := by
  have h := Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm hM x
  have hmax : 0 ≤ Matrix.largestEigenvalue hM.isHermitian :=
    (hM.eigenvalues_nonneg 0).trans (hM.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
  calc ‖Matrix.kronIdMap M x‖ ^ 2
      ≤ (Matrix.largestEigenvalue hM.isHermitian * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = Matrix.largestEigenvalue hM.isHermitian ^ 2 * ‖x‖ ^ 2 := by ring

/-- Inverse Rayleigh lower bound `‖x‖^2 ≤ λ_max(M) * ‖x‖_{M⁻¹}^2` for positive definite `M`. -/
theorem norm_sq_le_maxEigenvalue_mul_wNorm_inv {N d : ℕ} [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) (x : AgentVec N d) :
    ‖x‖ ^ 2 ≤ hM.isHermitian.maxEigenvalue * wNorm M⁻¹ x := by
  have hpos : 0 < hM.isHermitian.maxEigenvalue :=
    hM.minEigenvalue_pos.trans_le hM.isHermitian.minEigenvalue_le_maxEigenvalue
  have hlow := minEigenvalue_mul_norm_sq_le_wNorm hM.inv.isHermitian x
  rw [hM.minEigenvalue_inv] at hlow
  have hmul := mul_le_mul_of_nonneg_left hlow hpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

/-- Inverse Rayleigh lower bound expressed with `Matrix.largestEigenvalue`. -/
theorem norm_sq_le_largestEigenvalue_mul_wNorm_inv {N d : ℕ} [NeZero N]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) (x : AgentVec N d) :
    ‖x‖ ^ 2 ≤ Matrix.largestEigenvalue hM.isHermitian * wNorm M⁻¹ x := by
  rw [largestEigenvalue_eq_maxEigenvalue]
  exact norm_sq_le_maxEigenvalue_mul_wNorm_inv hM x

/-- Key spectral lower bound on `AgentVec N d` for `P`:
`λ_{N-1}(P) * ‖x‖_P^2 ≤ ‖(P ⊗ I_d) x‖^2`. -/
theorem secondSmallestEigenvalue_mul_wNorm_le_norm_sq_kronIdMap {N d : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P) (hN : 2 ≤ N)
    (x : AgentVec N d) :
    Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) * wNorm P x ≤
      ‖Matrix.kronIdMap P x‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis_fin N
  let y : AgentVec N d := Matrix.kronIdMap (CFC.sqrt P) x
  let w : PiLp 2 fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin d) := Matrix.kronIdMap Rᵀ y
  have hsandwich := (Matrix.kronIdMap_rayleigh_sandwich (E := EuclideanSpace ℝ (Fin d))
    hP.posSemidef hP.mulVec_one (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j)
    (by simpa using hN) hR w).1
  have hproj_y : Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin N)) y = y := by
    have hsqrt1 : CFC.sqrt P *ᵥ (fun _ ↦ 1) = 0 :=
      (hP.sqrt.mulVec_eq_zero_iff _).mpr fun _ _ ↦ rfl
    have hmul : Matrix.consensusProjMatrix (Fin N) * CFC.sqrt P = CFC.sqrt P := by
      ext i j
      have hsum : ∑ k, CFC.sqrt P k j = 0 := by
        have hsym := hP.sqrt.isSymm
        have hcol : ∑ k, CFC.sqrt P j k = 0 := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hsqrt1 j
        simpa [← hsym.apply] using hcol
      simp [Matrix.consensusProjMatrix_apply, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ← Finset.mul_sum, hsum]
    change Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin N)) (Matrix.kronIdMap (CFC.sqrt P) x) =
      Matrix.kronIdMap (CFC.sqrt P) x
    rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, hmul]
  have hRw : Matrix.kronIdMap R w = y := by
    change Matrix.kronIdMap R (Matrix.kronIdMap Rᵀ y) = y
    rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, hR.mul_transpose, hproj_y]
  have hw_sq : ‖w‖ ^ 2 = wNorm P x := by
    rw [← Matrix.norm_kronIdMap_eq_of_isDisagreementBasis hR w, hRw,
      norm_sq_kronIdMap_eq_wNorm_mul hP.sqrt.isHermitian,
      CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  have hsqrtP : CFC.sqrt P * P * CFC.sqrt P = P * P := by
    calc CFC.sqrt P * P * CFC.sqrt P
        = CFC.sqrt P * (CFC.sqrt P * CFC.sqrt P) * CFC.sqrt P := by
          rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
      _ = (CFC.sqrt P * CFC.sqrt P) * (CFC.sqrt P * CFC.sqrt P) := by
          simp only [Matrix.mul_assoc]
      _ = P * P := by rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  have hquad : ⟪w, Matrix.kronIdMap (Rᵀ * P * R) w⟫_ℝ = ‖Matrix.kronIdMap P x‖ ^ 2 := by
    rw [Matrix.mul_assoc, Matrix.kronIdMap_mul, LinearMap.comp_apply, Matrix.inner_kronIdMap_right,
      Matrix.transpose_transpose, Matrix.kronIdMap_mul, LinearMap.comp_apply, hRw]
    change ⟪Matrix.kronIdMap (CFC.sqrt P) x,
      Matrix.kronIdMap P (Matrix.kronIdMap (CFC.sqrt P) x)⟫_ℝ = _
    rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, Matrix.inner_kronIdMap_right,
      Matrix.transpose_mul, hP.sqrt.isSymm, hP.isSymm, ← LinearMap.comp_apply,
      ← Matrix.kronIdMap_mul, hsqrtP, norm_sq_kronIdMap_eq_wNorm_mul hP.isHermitian, wNorm_def,
      real_inner_comm]
  simpa only [hw_sq, hquad] using hsandwich

/-- Inverse form `wNorm P x ≤ (λ_{N-1}(P))⁻¹ * ‖(P ⊗ I_d) x‖^2` of the spectral lower bound. -/
theorem wNorm_le_inv_secondSmallestEigenvalue_mul_norm_sq_kronIdMap {N d : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P) (hN : 2 ≤ N)
    (x : AgentVec N d) :
    wNorm P x ≤ (Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN))⁻¹ *
      ‖Matrix.kronIdMap P x‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  have hpos : 0 < Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) :=
    Matrix.secondSmallestEigenvalue_pos hP.posSemidef hP.mulVec_one
      (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j) (by simpa using hN)
  have hle := secondSmallestEigenvalue_mul_wNorm_le_norm_sq_kronIdMap hP hN x
  have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hpos).le
  rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul

/-- Spectral lower bound on `S^⊥`: `λ_{N-1}(P) * ‖x‖^2 ≤ ‖x‖_P^2` for `x ∈ consensusOrth N d`. -/
theorem secondSmallestEigenvalue_mul_norm_sq_le_wNorm_of_mem_consensusOrth {N d : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsConsensusMatrix P) (hN : 2 ≤ N)
    {x : AgentVec N d} (hx : x ∈ consensusOrth N d) :
    Matrix.secondSmallestEigenvalue hP.isHermitian (by simpa using hN) * ‖x‖ ^ 2 ≤ wNorm P x := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis_fin N
  let w : PiLp 2 fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin d) := Matrix.kronIdMap Rᵀ x
  have hsandwich := (Matrix.kronIdMap_rayleigh_sandwich (E := EuclideanSpace ℝ (Fin d))
    hP.posSemidef hP.mulVec_one (fun v hv i j ↦ (hP.mulVec_eq_zero_iff v).mp hv i j)
    (by simpa using hN) hR w).1
  have hproj_x : Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin N)) x = x := by
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    simp [Matrix.kronIdMap_apply, Matrix.consensusProjMatrix_apply, sub_smul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ← Finset.smul_sum,
      mem_consensusOrth_iff.mp hx]
  have hRw : Matrix.kronIdMap R w = x := by
    change Matrix.kronIdMap R (Matrix.kronIdMap Rᵀ x) = x
    rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, hR.mul_transpose, hproj_x]
  have hw_sq : ‖w‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← Matrix.norm_kronIdMap_eq_of_isDisagreementBasis hR w, hRw]
  have hquad : ⟪w, Matrix.kronIdMap (Rᵀ * P * R) w⟫_ℝ = wNorm P x := by
    rw [Matrix.mul_assoc, Matrix.kronIdMap_mul, LinearMap.comp_apply, Matrix.inner_kronIdMap_right,
      Matrix.transpose_transpose, Matrix.kronIdMap_mul, LinearMap.comp_apply, hRw, wNorm_def]
  simpa only [hw_sq, hquad] using hsandwich

end SpectralBounds

end WeightedNormsAndSpectral

end Papers.arxiv_2602_22670
