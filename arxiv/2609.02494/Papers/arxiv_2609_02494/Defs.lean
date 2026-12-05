module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, Tatiana Tatarenko,
   "Learning Parametric Monotone Games", arXiv:2609.02494 (v1),
   https://arxiv.org/abs/2609.02494. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Parametric Monotone Games: Multi-Agent Block Spaces and Partitioned Matrices

Formalization of the multi-agent decision geometry and block-partitioned matrix operators of
Alberto Bemporad and Tatiana Tatarenko, *Learning Parametric Monotone Games*
(`arXiv:2609.02494v1`, Section 1.2 & Section 2):

1. **Multi-agent $\ell^2$ block product spaces and linear isometries**: `AgentSpace`, `totalDim`,
   `TotalSpace`, `agentSlice`, `otherAgents`, `insertAgent`, `agentUpdate`, `agentSingleCLM`,
   `blockEquiv`, `totalFinEquiv`, and `agentFinEquiv`.
2. **Agent-partitioned block matrices**: `OtherIdx`, `otherVec`, `agentBlock`, `matrixOfBlocks`,
   `agentOffDiagRow`, `otherSubmatrix`, and `agentMatCLM`, connecting flattened
   `totalDim n × totalDim n` matrices with per-agent diagonal and off-diagonal blocks and proving
   exact $\ell^2$ operator-norm preservation (`norm_agentMatCLM`).

## Main declarations

* **Block product spaces & isometries**: `AgentSpace`, `totalDim`, `TotalSpace`, `agentSlice`,
  `otherAgents`, `insertAgent`, `agentUpdate`, `agentSingleCLM`, `hasFDerivAt_agentUpdate`,
  `blockEquiv`, `totalFinEquiv`, `agentFinEquiv`.
* **Partitioned block matrices**: `OtherIdx`, `otherVec`, `agentBlock`, `matrixOfBlocks`,
  `agentOffDiagRow`, `otherSubmatrix`, `agentMatCLM`, `agentMatCLM_apply_block`,
  `agentMatCLM_apply_split`, `norm_agentMatCLM`.

## Source correspondence

Anchored to `main.tex` (Section 1.2 & Section 2, lines 102–151).

## Formalization Notes

None in Section 1.2 or Section 2; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_02494

open ContinuousLinearMap InnerProductSpace Matrix
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Multi-Agent Block Product Space and Isometric Equivalences -/

section BlockProductSpace

/-- Joint decision space $\prod_{i=1}^N \mathbb{R}^{n_i}$ with $\ell^2$ product inner product. -/
abbrev AgentSpace {N : ℕ} (n : Fin N → ℕ) : Type :=
  PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (n i)))

/-- Total joint decision dimension $\sum_{i=1}^N n_i$. -/
abbrev totalDim {N : ℕ} (n : Fin N → ℕ) : ℕ := ∑ i : Fin N, n i

theorem totalDim_def {N : ℕ} (n : Fin N → ℕ) : totalDim n = ∑ i : Fin N, n i := by rfl

/-- Flattened Euclidean decision space over `Σ i : Fin N, Fin (n i)`. -/
abbrev TotalSpace {N : ℕ} (n : Fin N → ℕ) : Type :=
  EuclideanSpace ℝ (Σ i : Fin N, Fin (n i))

variable {N : ℕ} {n : Fin N → ℕ}

/-- Decision vector $x_i \in \mathbb{R}^{n_i}$ of agent `i` in `x : AgentSpace n`. -/
def agentSlice (x : AgentSpace n) (i : Fin N) : EuclideanSpace ℝ (Fin (n i)) := x i

theorem agentSlice_def (x : AgentSpace n) (i : Fin N) : agentSlice x i = x i := by rfl

@[simp, grind =]
theorem agentSlice_apply (x : AgentSpace n) (i : Fin N) : agentSlice x i = x i := by rfl

/-- Decisions $x_{-i}$ of all agents other than `i` as a dependent family. -/
def otherAgents (x : AgentSpace n) (i : Fin N) :
    (j : {j : Fin N // j ≠ i}) → EuclideanSpace ℝ (Fin (n j.1)) :=
  fun j ↦ x j.1

theorem otherAgents_def (x : AgentSpace n) (i : Fin N) :
    otherAgents x i = fun j : {j : Fin N // j ≠ i} ↦ x j.1 := by rfl

@[simp, grind =]
theorem otherAgents_apply (x : AgentSpace n) (i : Fin N) (j : {j : Fin N // j ≠ i}) :
    otherAgents x i j = x j.1 := by rfl

/-- Reassemble a profile from agent `i`'s action `y` and complementary profile `xOther`. -/
def insertAgent (i : Fin N) (y : EuclideanSpace ℝ (Fin (n i)))
    (xOther : (j : {j : Fin N // j ≠ i}) → EuclideanSpace ℝ (Fin (n j.1))) : AgentSpace n :=
  WithLp.toLp 2 fun j ↦ if h : j = i then h ▸ y else xOther ⟨j, h⟩

theorem insertAgent_def (i : Fin N) (y : EuclideanSpace ℝ (Fin (n i)))
    (xOther : (j : {j : Fin N // j ≠ i}) → EuclideanSpace ℝ (Fin (n j.1))) :
    insertAgent i y xOther = WithLp.toLp 2 fun j ↦ if h : j = i then h ▸ y else xOther ⟨j, h⟩ :=
  by rfl

@[simp, grind =]
theorem insertAgent_apply_self (i : Fin N) (y : EuclideanSpace ℝ (Fin (n i)))
    (xOther : (j : {j : Fin N // j ≠ i}) → EuclideanSpace ℝ (Fin (n j.1))) :
    insertAgent i y xOther i = y := by simp [insertAgent]

@[simp, grind =]
theorem insertAgent_apply_ne {i j : Fin N} (hij : j ≠ i) (y : EuclideanSpace ℝ (Fin (n i)))
    (xOther : (k : {k : Fin N // k ≠ i}) → EuclideanSpace ℝ (Fin (n k.1))) :
    insertAgent i y xOther j = xOther ⟨j, hij⟩ := by simp [insertAgent, hij]

@[simp]
theorem insertAgent_otherAgents_self (x : AgentSpace n) (i : Fin N) :
    insertAgent i (x i) (otherAgents x i) = x := by
  apply WithLp.ofLp_injective 2; funext j
  rcases eq_or_ne j i with rfl | hne
  · exact insertAgent_apply_self j (x j) (otherAgents x j)
  · exact (insertAgent_apply_ne hne (x i) (otherAgents x i)).trans rfl

@[simp]
theorem otherAgents_insertAgent (i : Fin N) (y : EuclideanSpace ℝ (Fin (n i)))
    (xOther : (j : {j : Fin N // j ≠ i}) → EuclideanSpace ℝ (Fin (n j.1))) :
    otherAgents (insertAgent i y xOther) i = xOther := by
  funext ⟨j, hj⟩; exact insertAgent_apply_ne hj y xOther

/-- Unilateral update of agent `i`'s decision to `y` inside `x`, leaving `x_{-i}` fixed. -/
def agentUpdate (x : AgentSpace n) (i : Fin N) (y : EuclideanSpace ℝ (Fin (n i))) :
    AgentSpace n :=
  WithLp.toLp 2 (Function.update x.ofLp i y)

theorem agentUpdate_def (x : AgentSpace n) (i : Fin N) (y : EuclideanSpace ℝ (Fin (n i))) :
    agentUpdate x i y = WithLp.toLp 2 (Function.update x.ofLp i y) := by rfl

@[simp, grind =]
theorem agentUpdate_apply_self (x : AgentSpace n) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (n i))) : agentUpdate x i y i = y := by simp [agentUpdate]

@[simp, grind =]
theorem agentUpdate_apply_ne (x : AgentSpace n) {i j : Fin N} (hij : j ≠ i)
    (y : EuclideanSpace ℝ (Fin (n i))) : agentUpdate x i y j = x j := by simp [agentUpdate, hij]

@[simp]
theorem agentUpdate_self (x : AgentSpace n) (i : Fin N) : agentUpdate x i (x i) = x := by
  apply WithLp.ofLp_injective 2; exact Function.update_eq_self i x.ofLp

@[simp]
theorem agentUpdate_agentUpdate_self (x : AgentSpace n) (i : Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (n i))) :
    agentUpdate (agentUpdate x i y₁) i y₂ = agentUpdate x i y₂ := by
  apply WithLp.ofLp_injective 2; funext j
  rcases eq_or_ne j i with rfl | hne
  · simp [agentUpdate]
  · simp [agentUpdate, hne]

@[simp]
theorem otherAgents_agentUpdate_self (x : AgentSpace n) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (n i))) :
    otherAgents (agentUpdate x i y) i = otherAgents x i := by
  funext ⟨j, hj⟩; simp [hj]

/-- Reassembling `y` with `otherAgents x i` coincides with `agentUpdate x i y`. -/
theorem insertAgent_otherAgents_eq_agentUpdate (x : AgentSpace n) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (n i))) :
    insertAgent i y (otherAgents x i) = agentUpdate x i y := by
  apply WithLp.ofLp_injective 2; funext j
  rcases eq_or_ne j i with rfl | hne <;> [simp; simp [hne]]

/-- Continuous linear embedding of agent `i`'s decision space into `AgentSpace n`. -/
def agentSingleCLM (i : Fin N) : EuclideanSpace ℝ (Fin (n i)) →L[ℝ] AgentSpace n :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun j ↦ EuclideanSpace ℝ (Fin (n j)))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun j ↦ EuclideanSpace ℝ (Fin (n j))) i)

theorem agentSingleCLM_def (i : Fin N) :
    agentSingleCLM (n := n) i =
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun j ↦ EuclideanSpace ℝ (Fin (n j)))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℝ (fun j ↦ EuclideanSpace ℝ (Fin (n j))) i) := by rfl

@[simp, grind =]
theorem agentSingleCLM_apply_self (i : Fin N) (y : EuclideanSpace ℝ (Fin (n i))) :
    agentSingleCLM (n := n) i y i = y := by simp [agentSingleCLM]

@[simp, grind =]
theorem agentSingleCLM_apply_ne {i j : Fin N} (hij : j ≠ i) (y : EuclideanSpace ℝ (Fin (n i))) :
    agentSingleCLM (n := n) i y j = 0 := by simp [agentSingleCLM, hij]

/-- Inner product of `agentSingleCLM i y` against `z : AgentSpace n` reduces to block `i`. -/
theorem inner_agentSingleCLM_left (i : Fin N) (y : EuclideanSpace ℝ (Fin (n i)))
    (z : AgentSpace n) : ⟪agentSingleCLM (n := n) i y, z⟫_ℝ = ⟪y, z i⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Norm preservation of `agentSingleCLM i`. -/
@[simp]
theorem norm_agentSingleCLM (i : Fin N) (y : EuclideanSpace ℝ (Fin (n i))) :
    ‖agentSingleCLM (n := n) i y‖ = ‖y‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The unilateral update `y ↦ agentUpdate x i y` has constant Fréchet derivative
`agentSingleCLM i`. -/
theorem hasFDerivAt_agentUpdate (x : AgentSpace n) (i : Fin N) (y : EuclideanSpace ℝ (Fin (n i))) :
    HasFDerivAt (fun w ↦ agentUpdate x i w) (agentSingleCLM (n := n) i) y := by
  have hfun : (fun w ↦ agentUpdate x i w) = fun w ↦ agentUpdate x i 0 + agentSingleCLM i w := by
    funext w; apply WithLp.ofLp_injective 2; funext j
    rcases eq_or_ne j i with rfl | hne <;> [simp [PiLp.add_apply]; simp [PiLp.add_apply, hne]]
  rw [hfun]; exact (agentSingleCLM i).hasFDerivAt.const_add (agentUpdate x i 0)

omit n in
/-- Linear isometric equivalence between `AgentSpace n` and `TotalSpace n`. -/
def blockEquiv (n : Fin N → ℕ) : AgentSpace n ≃ₗᵢ[ℝ] TotalSpace n :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun i (_ : Fin (n i)) ↦ ℝ)).symm

omit n in
theorem blockEquiv_def (n : Fin N → ℕ) :
    blockEquiv n = (LinearIsometryEquiv.piLpCurry ℝ 2 (fun i (_ : Fin (n i)) ↦ ℝ)).symm := by rfl

@[simp, grind =]
theorem blockEquiv_apply (x : AgentSpace n) (p : Σ i : Fin N, Fin (n i)) :
    blockEquiv n x p = (x p.1).ofLp p.2 := by rfl

@[simp, grind =]
theorem blockEquiv_symm_apply (z : TotalSpace n) (i : Fin N) (j : Fin (n i)) :
    (blockEquiv n).symm z i j = z ⟨i, j⟩ := by rfl

theorem norm_blockEquiv (x : AgentSpace n) : ‖blockEquiv n x‖ = ‖x‖ :=
  (blockEquiv n).norm_map x

theorem inner_blockEquiv (x y : AgentSpace n) :
    ⟪blockEquiv n x, blockEquiv n y⟫_ℝ = ⟪x, y⟫_ℝ := (blockEquiv n).inner_map_map x y

omit n in
/-- Linear isometric equivalence between `TotalSpace n` and `EuclideanSpace ℝ (Fin (totalDim n))`
induced by `finSigmaFinEquiv`. -/
def totalFinEquiv (n : Fin N → ℕ) :
    TotalSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (totalDim n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSigmaFinEquiv (n := n))

omit n in
theorem totalFinEquiv_def (n : Fin N → ℕ) :
    totalFinEquiv n = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSigmaFinEquiv (n := n)) := by rfl

@[simp, grind =]
theorem totalFinEquiv_apply (z : TotalSpace n) (k : Fin (totalDim n)) :
    totalFinEquiv n z k = z (finSigmaFinEquiv.symm k) := by rfl

@[simp, grind =]
theorem totalFinEquiv_symm_apply (y : EuclideanSpace ℝ (Fin (totalDim n)))
    (p : Σ i : Fin N, Fin (n i)) :
    (totalFinEquiv n).symm y p = y (finSigmaFinEquiv p) := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin (totalDim n)) ↦ v (finSigmaFinEquiv p))
    ((totalFinEquiv n).apply_symm_apply y)
  change ((totalFinEquiv n).symm y) (finSigmaFinEquiv.symm (finSigmaFinEquiv p)) =
    y (finSigmaFinEquiv p) at h
  rwa [Equiv.symm_apply_apply] at h

omit n in
/-- Composite linear isometric equivalence from `AgentSpace n` to
`EuclideanSpace ℝ (Fin (totalDim n))`. -/
def agentFinEquiv (n : Fin N → ℕ) :
    AgentSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (totalDim n)) :=
  (blockEquiv n).trans (totalFinEquiv n)

omit n in
theorem agentFinEquiv_def (n : Fin N → ℕ) :
    agentFinEquiv n = (blockEquiv n).trans (totalFinEquiv n) := by rfl

@[simp, grind =]
theorem agentFinEquiv_apply (x : AgentSpace n) (k : Fin (totalDim n)) :
    agentFinEquiv n x k = x (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 := by rfl

theorem agentFinEquiv_apply_finSigma (x : AgentSpace n) (i : Fin N) (r : Fin (n i)) :
    agentFinEquiv n x (finSigmaFinEquiv ⟨i, r⟩) = x i r := by
  rw [agentFinEquiv_apply, finSigmaFinEquiv.symm_apply_apply]

@[simp, grind =]
theorem agentFinEquiv_symm_apply (y : EuclideanSpace ℝ (Fin (totalDim n)))
    (i : Fin N) (j : Fin (n i)) :
    (agentFinEquiv n).symm y i j = y (finSigmaFinEquiv ⟨i, j⟩) := by simp [agentFinEquiv]

theorem norm_agentFinEquiv (x : AgentSpace n) : ‖agentFinEquiv n x‖ = ‖x‖ :=
  (agentFinEquiv n).norm_map x

theorem inner_agentFinEquiv (x y : AgentSpace n) :
    ⟪agentFinEquiv n x, agentFinEquiv n y⟫_ℝ = ⟪x, y⟫_ℝ := (agentFinEquiv n).inner_map_map x y

end BlockProductSpace

/-! ### 2. Agent-Partitioned Block Matrices and Complementary Coordinates -/

section BlockMatrices

/-- Flattened coordinate index type `Σ j : {j : Fin N // j ≠ i}, Fin (n j.1)` for $x_{-i}$. -/
abbrev OtherIdx {N : ℕ} (n : Fin N → ℕ) (i : Fin N) : Type :=
  Σ j : {j : Fin N // j ≠ i}, Fin (n j.1)

variable {N : ℕ} {n : Fin N → ℕ}

/-- Flattened Euclidean vector $x_{-i} \in \mathbb{R}^{n - n_i}$ of all agents other than `i`. -/
def otherVec (x : AgentSpace n) (i : Fin N) : EuclideanSpace ℝ (OtherIdx n i) :=
  WithLp.toLp 2 fun p ↦ (x p.1.1).ofLp p.2

theorem otherVec_def (x : AgentSpace n) (i : Fin N) :
    otherVec x i = WithLp.toLp 2 fun p ↦ (x p.1.1).ofLp p.2 := by rfl

@[simp, grind =]
theorem otherVec_apply (x : AgentSpace n) (i : Fin N) (p : OtherIdx n i) :
    otherVec x i p = x p.1.1 p.2 := by rfl

@[simp]
theorem otherVec_agentUpdate_self (x : AgentSpace n) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (n i))) :
    otherVec (agentUpdate x i y) i = otherVec x i := by
  apply WithLp.ofLp_injective 2; funext p
  exact congrArg (fun v : EuclideanSpace ℝ (Fin (n p.1.1)) ↦ v.ofLp p.2)
    (agentUpdate_apply_ne x p.1.2 y)

/-- Subblock $A_{ij} \in \mathbb{R}^{n_i \times n_j}$ of a `totalDim n × totalDim n` matrix `A`. -/
def agentBlock (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i j : Fin N) :
    Matrix (Fin (n i)) (Fin (n j)) ℝ :=
  Matrix.of fun r c ↦ A (finSigmaFinEquiv ⟨i, r⟩) (finSigmaFinEquiv ⟨j, c⟩)

theorem agentBlock_def (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i j : Fin N) :
    agentBlock A i j =
      Matrix.of fun r c ↦ A (finSigmaFinEquiv ⟨i, r⟩) (finSigmaFinEquiv ⟨j, c⟩) := by rfl

@[simp, grind =]
theorem agentBlock_apply (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i j : Fin N)
    (r : Fin (n i)) (c : Fin (n j)) :
    agentBlock A i j r c = A (finSigmaFinEquiv ⟨i, r⟩) (finSigmaFinEquiv ⟨j, c⟩) := by rfl

@[simp]
theorem agentBlock_transpose (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i j : Fin N) :
    agentBlock Aᵀ i j = (agentBlock A j i)ᵀ := by ext r c; rfl

@[simp]
theorem agentBlock_add (A B : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i j : Fin N) :
    agentBlock (A + B) i j = agentBlock A i j + agentBlock B i j := by ext r c; rfl

@[simp]
theorem agentBlock_sub (A B : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i j : Fin N) :
    agentBlock (A - B) i j = agentBlock A i j - agentBlock B i j := by ext r c; rfl

@[simp]
theorem agentBlock_neg (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i j : Fin N) :
    agentBlock (-A) i j = -agentBlock A i j := by ext r c; rfl

@[simp]
theorem agentBlock_smul (c : ℝ) (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (i j : Fin N) : agentBlock (c • A) i j = c • agentBlock A i j := by ext r d; rfl

@[simp]
theorem agentBlock_zero (i j : Fin N) :
    agentBlock (0 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) i j = 0 := by ext r c; rfl

@[simp]
theorem agentBlock_one_self (i : Fin N) :
    agentBlock (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) i i = 1 := by
  ext r c
  simp only [agentBlock_apply, Matrix.one_apply, finSigmaFinEquiv.injective.eq_iff, Sigma.mk.injEq,
    true_and, heq_eq_eq]

theorem agentBlock_one_of_ne {i j : Fin N} (hij : i ≠ j) :
    agentBlock (1 : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) i j = 0 := by
  ext r c
  simp only [agentBlock_apply, Matrix.one_apply, Matrix.zero_apply,
    finSigmaFinEquiv.injective.eq_iff, Sigma.mk.injEq, hij, false_and, ↓reduceIte]

/-- Assemble a `totalDim n × totalDim n` matrix from blocks
`B i j : Matrix (Fin (n i)) (Fin (n j)) ℝ`. -/
def matrixOfBlocks (B : (i j : Fin N) → Matrix (Fin (n i)) (Fin (n j)) ℝ) :
    Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ :=
  Matrix.of fun r c ↦
    B (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm c).1
      (finSigmaFinEquiv.symm r).2 (finSigmaFinEquiv.symm c).2

theorem matrixOfBlocks_def (B : (i j : Fin N) → Matrix (Fin (n i)) (Fin (n j)) ℝ) :
    matrixOfBlocks B = Matrix.of fun r c ↦
      B (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm c).1
        (finSigmaFinEquiv.symm r).2 (finSigmaFinEquiv.symm c).2 := by rfl

@[simp, grind =]
theorem matrixOfBlocks_apply (B : (i j : Fin N) → Matrix (Fin (n i)) (Fin (n j)) ℝ)
    (r c : Fin (totalDim n)) :
    matrixOfBlocks B r c =
      B (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm c).1
        (finSigmaFinEquiv.symm r).2 (finSigmaFinEquiv.symm c).2 := by rfl

@[simp]
theorem agentBlock_matrixOfBlocks (B : (i j : Fin N) → Matrix (Fin (n i)) (Fin (n j)) ℝ)
    (i j : Fin N) : agentBlock (matrixOfBlocks B) i j = B i j := by
  ext r c
  rw [agentBlock_apply, matrixOfBlocks_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp]
theorem matrixOfBlocks_agentBlock (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    matrixOfBlocks (agentBlock A) = A := by
  ext r c
  rw [matrixOfBlocks_apply, agentBlock_apply, Sigma.eta, Sigma.eta, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- Off-diagonal row block $A_{i, -i} \in \mathbb{R}^{n_i \times (n - n_i)}$ for agent `i`. -/
def agentOffDiagRow (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i : Fin N) :
    Matrix (Fin (n i)) (OtherIdx n i) ℝ :=
  Matrix.of fun r p ↦ agentBlock A i p.1.1 r p.2

theorem agentOffDiagRow_def (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i : Fin N) :
    agentOffDiagRow A i = Matrix.of fun r p ↦ agentBlock A i p.1.1 r p.2 := by rfl

@[simp, grind =]
theorem agentOffDiagRow_apply (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i : Fin N)
    (r : Fin (n i)) (p : OtherIdx n i) :
    agentOffDiagRow A i r p = agentBlock A i p.1.1 r p.2 := by rfl

/-- Complementary principal submatrix $A_{-i, -i} \in \mathbb{R}^{(n - n_i) \times (n - n_i)}$. -/
def otherSubmatrix (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i : Fin N) :
    Matrix (OtherIdx n i) (OtherIdx n i) ℝ :=
  Matrix.of fun p q ↦ agentBlock A p.1.1 q.1.1 p.2 q.2

theorem otherSubmatrix_def (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i : Fin N) :
    otherSubmatrix A i = Matrix.of fun p q ↦ agentBlock A p.1.1 q.1.1 p.2 q.2 := by rfl

@[simp, grind =]
theorem otherSubmatrix_apply (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (i : Fin N)
    (p q : OtherIdx n i) :
    otherSubmatrix A i p q = agentBlock A p.1.1 q.1.1 p.2 q.2 := by rfl

/-- Continuous linear operator on `AgentSpace n` induced by `A : Matrix (Fin (totalDim n)) _ ℝ`. -/
def agentMatCLM (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    AgentSpace n →L[ℝ] AgentSpace n :=
  (agentFinEquiv n).symm.toContinuousLinearMap.comp
    ((Matrix.toEuclideanCLM (n := Fin (totalDim n)) (𝕜 := ℝ) A).comp
      (agentFinEquiv n).toContinuousLinearMap)

theorem agentMatCLM_def (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    agentMatCLM A =
      (agentFinEquiv n).symm.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (n := Fin (totalDim n)) (𝕜 := ℝ) A).comp
          (agentFinEquiv n).toContinuousLinearMap) := by rfl

@[simp]
theorem agentFinEquiv_agentMatCLM (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (x : AgentSpace n) :
    agentFinEquiv n (agentMatCLM A x) = A.toEuclideanLin (agentFinEquiv n x) := by
  rw [agentMatCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact (agentFinEquiv n).apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℝ) A (agentFinEquiv n x))

theorem inner_agentMatCLM (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (x y : AgentSpace n) :
    ⟪agentMatCLM A x, y⟫_ℝ = ⟪A.toEuclideanLin (agentFinEquiv n x), agentFinEquiv n y⟫_ℝ := by
  rw [← inner_agentFinEquiv, agentFinEquiv_agentMatCLM]

/-- Operator norm of `agentMatCLM A` equals the spectral norm `‖A‖` (`Matrix.Norms.L2Operator`). -/
@[simp]
theorem norm_agentMatCLM (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) :
    ‖agentMatCLM A‖ = ‖A‖ := by
  have hnorm : ‖Matrix.toEuclideanCLM (n := Fin (totalDim n)) (𝕜 := ℝ) A‖ = ‖A‖ := by
    rw [Matrix.l2_opNorm_def]; rfl
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    calc ‖agentMatCLM A x‖
        = ‖agentFinEquiv n (agentMatCLM A x)‖ := (norm_agentFinEquiv _).symm
      _ = ‖Matrix.toEuclideanCLM (n := Fin (totalDim n)) (𝕜 := ℝ) A (agentFinEquiv n x)‖ := by
          rw [agentFinEquiv_agentMatCLM]; rfl
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin (totalDim n)) (𝕜 := ℝ) A‖ * ‖agentFinEquiv n x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖A‖ * ‖x‖ := by rw [hnorm, norm_agentFinEquiv]
  · rw [← hnorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (agentMatCLM A)) fun y ↦ ?_
    let x : AgentSpace n := (agentFinEquiv n).symm y
    have hx : agentFinEquiv n x = y := (agentFinEquiv n).apply_symm_apply y
    calc ‖Matrix.toEuclideanCLM (n := Fin (totalDim n)) (𝕜 := ℝ) A y‖
        = ‖agentFinEquiv n (agentMatCLM A x)‖ := by
          rw [agentFinEquiv_agentMatCLM, hx]; rfl
      _ = ‖agentMatCLM A x‖ := norm_agentFinEquiv _
      _ ≤ ‖agentMatCLM A‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖agentMatCLM A‖ * ‖y‖ := by rw [(agentFinEquiv n).symm.norm_map y]

/-- Blockwise formula `(agentMatCLM A x) i = ∑ j, A_{ij} x_j`. -/
theorem agentMatCLM_apply_block (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (x : AgentSpace n) (i : Fin N) :
    agentMatCLM A x i = ∑ j : Fin N, (agentBlock A i j).toEuclideanLin (x j) := by
  apply WithLp.ofLp_injective 2; ext r
  have hlhs : (agentMatCLM A x i).ofLp r =
      (A.toEuclideanLin (agentFinEquiv n x)).ofLp (finSigmaFinEquiv ⟨i, r⟩) := by
    rw [← agentFinEquiv_agentMatCLM]; exact (agentFinEquiv_apply_finSigma _ i r).symm
  rw [hlhs]
  change ∑ k : Fin (totalDim n), A (finSigmaFinEquiv ⟨i, r⟩) k * agentFinEquiv n x k =
    (∑ j : Fin N, (agentBlock A i j).toEuclideanLin (x j)).ofLp r
  rw [← finSigmaFinEquiv.sum_comp]
  simp only [Fintype.sum_sigma, agentFinEquiv_apply_finSigma]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- Action of `agentOffDiagRow A i` on `otherVec x i` equals the off-diagonal sum
`∑_{j ≠ i} A_{ij} x_j`. -/
theorem agentOffDiagRow_toEuclideanLin_otherVec
    (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ) (x : AgentSpace n) (i : Fin N) :
    (agentOffDiagRow A i).toEuclideanLin (otherVec x i) =
      ∑ j ∈ Finset.univ.erase i, (agentBlock A i j).toEuclideanLin (x j) := by
  apply WithLp.ofLp_injective 2; ext r
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change ∑ p : OtherIdx n i, agentBlock A i p.1.1 r p.2 * x p.1.1 p.2 = _
  rw [Fintype.sum_sigma]
  refine (Finset.sum_subtype (Finset.univ.erase i) (fun j ↦ by simp [ne_comm])
    (fun j ↦ ∑ c : Fin (n j), agentBlock A i j r c * x j c)).symm.trans rfl

/-- Split block formula `(agentMatCLM A x) i = A_{ii} x_i + A_{i, -i} x_{-i}`. -/
theorem agentMatCLM_apply_split (A : Matrix (Fin (totalDim n)) (Fin (totalDim n)) ℝ)
    (x : AgentSpace n) (i : Fin N) :
    agentMatCLM A x i =
      (agentBlock A i i).toEuclideanLin (x i) +
        (agentOffDiagRow A i).toEuclideanLin (otherVec x i) := by
  rw [agentMatCLM_apply_block, agentOffDiagRow_toEuclideanLin_otherVec,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]

end BlockMatrices

end Papers.arxiv_2609_02494
