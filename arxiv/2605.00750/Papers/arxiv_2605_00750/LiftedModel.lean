module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Herrera-Marín, "Quenched
   Amplification and Tail Shaping in Networked Systems with Memory and Regime Switching",
   arXiv:2605.00750 (v1), https://arxiv.org/abs/2605.00750. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Lifted Switched ODE Model and Carathéodory Well-Posedness

Formalizes the finite-dimensional lifted state space `ℝ^((K + 1) * n)`, block projections, SOE and
controlled block operators `A_i^(m)`, Carathéodory existence and uniqueness of sample-path
solutions on `[0, T]`, and exact variation-of-constants on constant-regime/mode subintervals.

## Main declarations

* `Papers.«arxiv-2605.00750».LiftedIdx`, `stateBlock`, `memoryBlock`, `embedState`:
  canonical block decomposition `X = (x, y_1, ..., y_K)^T` on `EuclideanSpace ℝ (LiftedIdx n K)`.
* `liftedBlockMatrix`, `soeNominalMatrix`, `verifyBlockMatrix`, `mitigateBlockMatrix`:
  block lifted operators and verify/mitigate block designs.
* `IsLiftedODESol`, `existsUnique_isLiftedODESol`, `existsUnique_isLiftedODESol_of_bounded`,
  `IsLiftedODESol.eq_variationOfConstants_on`: Carathéodory solution concept, well-posedness on
  `[0, T]`, and variation-of-constants on constant-regime/mode intervals.

## Source correspondence

* `arxiv_Physica_mathDS.tex` (`arXiv:2605.00750v1`):
  `\label{subsec:lifted_model_solution}`, `\label{eq:lifted_switched_ode}`,
  `\label{eq:lifted_structure_nominal}`, `\label{subsec:lifted_model}`,
  `\label{eq:lifted_structure}`, `\label{subsec:design_A}`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2605_00750

/-! ### 1. Lifted State Space and Block Projections -/

/-- Canonical index type for the lifted state space `ℝ^n × (ℝ^n)^K ≃ ℝ^((K + 1) * n)`. -/
abbrev LiftedIdx (n K : ℕ) : Type := Fin n ⊕ (Fin K × Fin n)

section BlockSpace

variable {n K : ℕ}

/-- Continuous linear projection extracting the network state block `x` from a lifted state. -/
noncomputable def stateBlockCLM :
    EuclideanSpace ℝ (LiftedIdx n K) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 (fun i ↦ X (Sum.inl i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The network state block `x(t) ∈ ℝ^n` of a lifted vector `X = (x, y_1, ..., y_K)^T`. -/
noncomputable def stateBlock (X : EuclideanSpace ℝ (LiftedIdx n K)) :
    EuclideanSpace ℝ (Fin n) :=
  stateBlockCLM X

/-- Definitional unfolding of `stateBlock`. -/
theorem stateBlock_def (X : EuclideanSpace ℝ (LiftedIdx n K)) :
    stateBlock X = stateBlockCLM X := by rfl

@[simp]
theorem stateBlock_apply (X : EuclideanSpace ℝ (LiftedIdx n K)) (i : Fin n) :
    stateBlock X i = X (Sum.inl i) := by rfl

@[simp]
theorem stateBlockCLM_apply (X : EuclideanSpace ℝ (LiftedIdx n K)) :
    stateBlockCLM X = stateBlock X := by rfl

/-- Continuous linear projection extracting the `k`-th latent memory block `y_k`. -/
noncomputable def memoryBlockCLM (k : Fin K) :
    EuclideanSpace ℝ (LiftedIdx n K) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 (fun i ↦ X (Sum.inr (k, i)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The `k`-th latent memory block `y_k(t) ∈ ℝ^n` of a lifted vector `X`. -/
noncomputable def memoryBlock (X : EuclideanSpace ℝ (LiftedIdx n K)) (k : Fin K) :
    EuclideanSpace ℝ (Fin n) :=
  memoryBlockCLM k X

/-- Definitional unfolding of `memoryBlock`. -/
theorem memoryBlock_def (X : EuclideanSpace ℝ (LiftedIdx n K)) (k : Fin K) :
    memoryBlock X k = memoryBlockCLM k X := by rfl

@[simp]
theorem memoryBlock_apply (X : EuclideanSpace ℝ (LiftedIdx n K)) (k : Fin K) (i : Fin n) :
    memoryBlock X k i = X (Sum.inr (k, i)) := by rfl

@[simp]
theorem memoryBlockCLM_apply (k : Fin K) (X : EuclideanSpace ℝ (LiftedIdx n K)) :
    memoryBlockCLM k X = memoryBlock X k := by rfl

/-- Continuous linear embedding `f ↦ (f, 0, ..., 0)^T` into the lifted space. -/
noncomputable def embedStateCLM :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (LiftedIdx n K) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ WithLp.toLp 2 (Sum.elim f (fun _ ↦ 0))
      map_add' := fun _ _ ↦ by ext p; cases p <;> simp
      map_smul' := fun _ _ ↦ by ext p; cases p <;> simp }

/-- Lifted forcing embedding `f ↦ (f, 0, ..., 0)^T`. -/
noncomputable def embedState (f : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (LiftedIdx n K) :=
  embedStateCLM f

/-- Definitional unfolding of `embedState`. -/
theorem embedState_def (f : EuclideanSpace ℝ (Fin n)) :
    embedState (K := K) f = embedStateCLM f := by rfl

@[simp]
theorem embedState_apply_inl (f : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    embedState (K := K) f (Sum.inl i) = f i := by rfl

@[simp]
theorem embedState_apply_inr (f : EuclideanSpace ℝ (Fin n)) (p : Fin K × Fin n) :
    embedState (K := K) f (Sum.inr p) = 0 := by rfl

@[simp]
theorem embedStateCLM_apply (f : EuclideanSpace ℝ (Fin n)) :
    embedStateCLM (K := K) f = embedState f := by rfl

/-- Block Pythagorean decomposition `‖X‖^2 = ‖stateBlock X‖^2 + ∑_k ‖memoryBlock X k‖^2`. -/
theorem norm_sq_eq_stateBlock_add_sum_memoryBlock (X : EuclideanSpace ℝ (LiftedIdx n K)) :
    ‖X‖ ^ 2 = ‖stateBlock X‖ ^ 2 + ∑ k : Fin K, ‖memoryBlock X k‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type,
    stateBlock_apply, memoryBlock_apply]

/-- Energy domination `‖stateBlock X‖ ≤ ‖X‖`. -/
theorem norm_stateBlock_le (X : EuclideanSpace ℝ (LiftedIdx n K)) :
    ‖stateBlock X‖ ≤ ‖X‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (stateBlock X)), ← Real.sqrt_sq (norm_nonneg X)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_eq_stateBlock_add_sum_memoryBlock]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Memory-block norm domination `‖memoryBlock X k‖ ≤ ‖X‖`. -/
theorem norm_memoryBlock_le (X : EuclideanSpace ℝ (LiftedIdx n K)) (k : Fin K) :
    ‖memoryBlock X k‖ ≤ ‖X‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (memoryBlock X k)), ← Real.sqrt_sq (norm_nonneg X)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_eq_stateBlock_add_sum_memoryBlock]
  have h1 : ‖memoryBlock X k‖ ^ 2 ≤ ∑ j : Fin K, ‖memoryBlock X j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ ‖memoryBlock X j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  linarith [sq_nonneg ‖stateBlock X‖]

/-- Isometry of the lifted forcing embedding `‖embedState f‖ = ‖f‖`. -/
@[simp]
theorem norm_embedState (f : EuclideanSpace ℝ (Fin n)) :
    ‖embedState (K := K) f‖ = ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f)]
  congr 1
  simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]

/-- Adjoint identity `⟪X, embedState f⟫ = ⟪stateBlock X, f⟫`. -/
@[simp]
theorem inner_embedState (X : EuclideanSpace ℝ (LiftedIdx n K))
    (f : EuclideanSpace ℝ (Fin n)) :
    ⟪X, embedState (K := K) f⟫_ℝ = ⟪stateBlock X, f⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]

/-- `stateBlock` is nonexpansive (`1`-Lipschitz). -/
theorem lipschitzWith_stateBlockCLM : LipschitzWith 1 (stateBlockCLM (n := n) (K := K)) :=
  LipschitzWith.of_dist_le_mul fun X Y ↦ by
    rw [dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub, stateBlockCLM_apply]
    exact norm_stateBlock_le (X - Y)

/-- `memoryBlock k` is nonexpansive (`1`-Lipschitz). -/
theorem lipschitzWith_memoryBlockCLM (k : Fin K) :
    LipschitzWith 1 (memoryBlockCLM (n := n) (K := K) k) :=
  LipschitzWith.of_dist_le_mul fun X Y ↦ by
    rw [dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub, memoryBlockCLM_apply]
    exact norm_memoryBlock_le (X - Y) k

/-- Continuity on a set `s` is preserved by the state-block projection `stateBlock`. -/
theorem continuousOn_stateBlock {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)} {s : Set ℝ}
    (hX : ContinuousOn X s) : ContinuousOn (fun t ↦ stateBlock (X t)) s := by
  simpa only [Function.comp_def, stateBlockCLM_apply] using
    stateBlockCLM.continuous.comp_continuousOn hX

/-- Continuity on a set `s` is preserved by the memory-block projection `memoryBlock`. -/
theorem continuousOn_memoryBlock {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)} {s : Set ℝ}
    (hX : ContinuousOn X s) (k : Fin K) :
    ContinuousOn (fun t ↦ memoryBlock (X t) k) s := by
  simpa only [Function.comp_def, memoryBlockCLM_apply] using
    (memoryBlockCLM k).continuous.comp_continuousOn hX

/-- Absolute continuity on `[a, b]` is preserved by `memoryBlock`. -/
theorem ac_memoryBlock {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)} {a b : ℝ}
    (hX : AbsolutelyContinuousOnInterval X a b) (k : Fin K) :
    AbsolutelyContinuousOnInterval (fun t ↦ memoryBlock (X t) k) a b := by
  simpa only [Function.comp_def, memoryBlockCLM_apply] using
    (lipschitzWith_memoryBlockCLM (n := n) (K := K) k).comp_absolutelyContinuousOnInterval hX

end BlockSpace

/-! ### 2. Block Structure of Controlled and Nominal Lifted Operators -/

section LiftedOperators

variable {n K : ℕ}

/-- General controlled block lifted operator `A_i^(m)` with network block `B`, memory feedback
blocks `W_k`, and memory decay rates `r_k`. -/
def liftedBlockMatrix (B : Matrix (Fin n) (Fin n) ℝ) (W : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (r : Fin K → ℝ) : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ :=
  Matrix.fromBlocks B (fun i p ↦ W p.1 i p.2) (fun p j ↦ if p.2 = j then 1 else 0)
    (fun p q ↦ if p.1 = q.1 ∧ p.2 = q.2 then -r p.1 else 0)

/-- Definitional unfolding of `liftedBlockMatrix`. -/
theorem liftedBlockMatrix_def (B : Matrix (Fin n) (Fin n) ℝ)
    (W : Fin K → Matrix (Fin n) (Fin n) ℝ) (r : Fin K → ℝ) :
    liftedBlockMatrix B W r =
      Matrix.fromBlocks B (fun i p ↦ W p.1 i p.2) (fun p j ↦ if p.2 = j then 1 else 0)
        (fun p q ↦ if p.1 = q.1 ∧ p.2 = q.2 then -r p.1 else 0) := by rfl

/-- Entrywise evaluation of `liftedBlockMatrix` in each of the four blocks. -/
@[simp]
theorem liftedBlockMatrix_apply_inl_inl (B : Matrix (Fin n) (Fin n) ℝ)
    (W : Fin K → Matrix (Fin n) (Fin n) ℝ) (r : Fin K → ℝ) (i j : Fin n) :
    liftedBlockMatrix B W r (Sum.inl i) (Sum.inl j) = B i j := by rfl

@[simp]
theorem liftedBlockMatrix_apply_inl_inr (B : Matrix (Fin n) (Fin n) ℝ)
    (W : Fin K → Matrix (Fin n) (Fin n) ℝ) (r : Fin K → ℝ) (i : Fin n) (p : Fin K × Fin n) :
    liftedBlockMatrix B W r (Sum.inl i) (Sum.inr p) = W p.1 i p.2 := by rfl

@[simp]
theorem liftedBlockMatrix_apply_inr_inl (B : Matrix (Fin n) (Fin n) ℝ)
    (W : Fin K → Matrix (Fin n) (Fin n) ℝ) (r : Fin K → ℝ) (p : Fin K × Fin n) (j : Fin n) :
    liftedBlockMatrix B W r (Sum.inr p) (Sum.inl j) = if p.2 = j then 1 else 0 := by rfl

@[simp]
theorem liftedBlockMatrix_apply_inr_inr (B : Matrix (Fin n) (Fin n) ℝ)
    (W : Fin K → Matrix (Fin n) (Fin n) ℝ) (r : Fin K → ℝ) (p q : Fin K × Fin n) :
    liftedBlockMatrix B W r (Sum.inr p) (Sum.inr q) =
      if p.1 = q.1 ∧ p.2 = q.2 then -r p.1 else 0 := by rfl

/-- Nominal SOE lifted operator `A_i^(0)` with scalar weights `w_k > 0` and decay rates `r_k > 0`.
-/
def soeNominalMatrix (B : Matrix (Fin n) (Fin n) ℝ) (w r : Fin K → ℝ) :
    Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ :=
  liftedBlockMatrix B (fun k ↦ w k • (1 : Matrix (Fin n) (Fin n) ℝ)) r

/-- Definitional unfolding of `soeNominalMatrix`. -/
theorem soeNominalMatrix_def (B : Matrix (Fin n) (Fin n) ℝ) (w r : Fin K → ℝ) :
    soeNominalMatrix B w r =
      liftedBlockMatrix B (fun k ↦ w k • (1 : Matrix (Fin n) (Fin n) ℝ)) r := by rfl

/-- Verify-mode lifted operator `A_i^(1)` scaling feedback gains by `α ∈ (0, 1)`. -/
def verifyBlockMatrix (B : Matrix (Fin n) (Fin n) ℝ) (W : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (r : Fin K → ℝ) (α : ℝ) : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ :=
  liftedBlockMatrix B (fun k ↦ α • W k) r

/-- Definitional unfolding of `verifyBlockMatrix`. -/
theorem verifyBlockMatrix_def (B : Matrix (Fin n) (Fin n) ℝ)
    (W : Fin K → Matrix (Fin n) (Fin n) ℝ) (r : Fin K → ℝ) (α : ℝ) :
    verifyBlockMatrix B W r α = liftedBlockMatrix B (fun k ↦ α • W k) r := by rfl

/-- Mitigate-mode lifted operator `A_i^(2)` adding damping `δ I` and memory discharge `Δ_r`. -/
def mitigateBlockMatrix (B : Matrix (Fin n) (Fin n) ℝ) (W : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (r : Fin K → ℝ) (δ Δ_r : ℝ) : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ :=
  liftedBlockMatrix (B - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) W (fun k ↦ r k + Δ_r)

/-- Definitional unfolding of `mitigateBlockMatrix`. -/
theorem mitigateBlockMatrix_def (B : Matrix (Fin n) (Fin n) ℝ)
    (W : Fin K → Matrix (Fin n) (Fin n) ℝ) (r : Fin K → ℝ) (δ Δ_r : ℝ) :
    mitigateBlockMatrix B W r δ Δ_r =
      liftedBlockMatrix (B - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) W (fun k ↦ r k + Δ_r) := by rfl

/-- Action of `liftedBlockMatrix B W r` on the `x`-block of a lifted state. -/
theorem stateBlock_toLpCLM_liftedBlockMatrix (B : Matrix (Fin n) (Fin n) ℝ)
    (W : Fin K → Matrix (Fin n) (Fin n) ℝ) (r : Fin K → ℝ)
    (X : EuclideanSpace ℝ (LiftedIdx n K)) :
    stateBlock (Matrix.toLpCLM 2 (liftedBlockMatrix B W r) X) =
      Matrix.toLpCLM 2 B (stateBlock X) +
        ∑ k : Fin K, Matrix.toLpCLM 2 (W k) (memoryBlock X k) := by
  ext i
  simp only [stateBlock_apply, Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Fintype.sum_prod_type, PiLp.add_apply, WithLp.ofLp_sum,
    Finset.sum_apply, memoryBlock_apply, liftedBlockMatrix_apply_inl_inl,
    liftedBlockMatrix_apply_inl_inr]

/-- Action of `liftedBlockMatrix B W r` on the `k`-th latent memory block `y_k`. -/
theorem memoryBlock_toLpCLM_liftedBlockMatrix (B : Matrix (Fin n) (Fin n) ℝ)
    (W : Fin K → Matrix (Fin n) (Fin n) ℝ) (r : Fin K → ℝ)
    (X : EuclideanSpace ℝ (LiftedIdx n K)) (k : Fin K) :
    memoryBlock (Matrix.toLpCLM 2 (liftedBlockMatrix B W r) X) k =
      stateBlock X - r k • memoryBlock X k := by
  ext i
  simp only [memoryBlock_apply, Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Fintype.sum_prod_type, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    stateBlock_apply, liftedBlockMatrix_apply_inr_inl, liftedBlockMatrix_apply_inr_inr,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum : (∑ x : Fin K, ∑ x_1 : Fin n,
      if k = x ∧ i = x_1 then -r k * X (Sum.inr (x, x_1)) else 0) =
      -(r k * X (Sum.inr (k, i))) := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · simp
    · intro k' _ hk'; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hk'.symm]
    · simp
  rw [hsum]
  ring

end LiftedOperators

/-! ### 3. Switched Lifted ODE Solutions and Variation of Constants -/

section ODESolutions

variable {n K : ℕ}

/-- An **absolutely continuous Carathéodory solution** `X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)`
to the switched lifted ODE `X'(t) = Apath(t) X(t) + f̃(t)` on `[0, T]` starting at `X₀`. -/
def IsLiftedODESol (Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (X₀ : EuclideanSpace ℝ (LiftedIdx n K))
    (X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)) : Prop :=
  AbsolutelyContinuousOnInterval X 0 T ∧
    X 0 = X₀ ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt X (Matrix.toLpCLM 2 (Apath t) (X t) + embedState (f t)) t

/-- Definitional unfolding of `IsLiftedODESol`. -/
theorem isLiftedODESol_def (Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (X₀ : EuclideanSpace ℝ (LiftedIdx n K))
    (X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)) :
    IsLiftedODESol Apath f T X₀ X =
      (AbsolutelyContinuousOnInterval X 0 T ∧
        X 0 = X₀ ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt X (Matrix.toLpCLM 2 (Apath t) (X t) + embedState (f t)) t) := by rfl

@[simp]
theorem isLiftedODESol_iff {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)} :
    IsLiftedODESol Apath f T X₀ X ↔
      AbsolutelyContinuousOnInterval X 0 T ∧
        X 0 = X₀ ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt X (Matrix.toLpCLM 2 (Apath t) (X t) + embedState (f t)) t := by rfl

/-- DDDAS controller mode `m ∈ {0, 1, 2}` (`normal`, `verify`, `mitigate`). -/
inductive ControlMode : Type
  | normal
  | verify
  | mitigate
  deriving DecidableEq, Repr

instance : Inhabited ControlMode := ⟨.normal⟩

/-- Explicit equivalence between `ControlMode` and `Fin 3`. -/
def controlModeEquivFinThree : ControlMode ≃ Fin 3 where
  toFun
    | .normal => 0
    | .verify => 1
    | .mitigate => 2
  invFun
    | 0 => .normal
    | 1 => .verify
    | 2 => .mitigate
  left_inv m := by cases m <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ControlMode := Fintype.ofEquiv (Fin 3) controlModeEquivFinThree.symm

/-- Restriction of a Carathéodory solution `X` on `[0, T]` to `[0, T]` continuity. -/
theorem IsLiftedODESol.continuousOn {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol Apath f T X₀ X) : ContinuousOn X (Icc 0 T) :=
  hX.1.continuousOn.mono Set.Icc_subset_uIcc

/-- Absolute continuity of an `IsLiftedODESol` on `[0, T]`. -/
theorem IsLiftedODESol.ac {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol Apath f T X₀ X) : AbsolutelyContinuousOnInterval X 0 T := by
  rw [isLiftedODESol_iff] at hX
  exact hX.1

/-- Initial value `X 0 = X₀` of an `IsLiftedODESol`. -/
theorem IsLiftedODESol.initial {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol Apath f T X₀ X) : X 0 = X₀ := by
  rw [isLiftedODESol_iff] at hX
  exact hX.2.1

/-- Almost-everywhere ODE derivative identity on `[0, T]` for an `IsLiftedODESol`. -/
theorem IsLiftedODESol.ae_hasDerivAt {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol Apath f T X₀ X) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt X (Matrix.toLpCLM 2 (Apath t) (X t) + embedState (f t)) t := by
  rw [isLiftedODESol_iff] at hX
  exact hX.2.2

/-- An `L^1`-Carathéodory uniqueness and existence theorem on `[0, T]` for `IsLiftedODESol`. -/
theorem existsUnique_isLiftedODESol
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hA_meas : AEStronglyMeasurable (fun t ↦ Matrix.toLpCLM 2 (Apath t))
      (volume.restrict (Icc 0 T)))
    (hA_int : IntegrableOn (fun t ↦ ‖Matrix.toLpCLM 2 (Apath t)‖) (Icc 0 T))
    (hf_int : IntegrableOn f (Icc 0 T))
    (X₀ : EuclideanSpace ℝ (LiftedIdx n K)) :
    ∃ X : ℝ → EuclideanSpace ℝ (LiftedIdx n K),
      IsLiftedODESol Apath f T X₀ X ∧
        ∀ Y : ℝ → EuclideanSpace ℝ (LiftedIdx n K),
          IsLiftedODESol Apath f T X₀ Y → Set.EqOn Y X (Icc 0 T) := by
  let g : ℝ → EuclideanSpace ℝ (LiftedIdx n K) := fun t ↦ embedState (f t)
  have hg_int : IntegrableOn g (Icc 0 T) :=
    (embedStateCLM (n := n) (K := K)).integrable_comp hf_int
  let hf_car := ODE.isCaratheodoryLipschitzOn_linear hT hA_meas hA_int hg_int
  refine ⟨hf_car.forwardSol X₀, ⟨hf_car.absolutelyContinuousOnInterval_forwardSol X₀,
    hf_car.forwardSol_initial X₀, hf_car.ae_hasDerivAt_forwardSol X₀⟩, fun Y hY ↦ ?_⟩
  have hY_cont : ContinuousOn Y (Icc 0 T) := hY.continuousOn
  have hYg_int : IntegrableOn (fun t ↦ Matrix.toLpCLM 2 (Apath t) (Y t) + g t) (Icc 0 T) :=
    hf_car.integrableOn_comp hY_cont
  have hY_int :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
      hYg_int).mp ⟨hY.1, hY.2.2⟩
  refine hf_car.eqOn_forwardSol_of_eq_add_intervalIntegral hY_cont fun t ht ↦ ?_
  rw [← hY.2.1]
  exact hY_int t ht

/-- Existence and uniqueness when `Apath` is measurable and uniformly bounded and
`f ∈ L^∞([0, T])`. -/
theorem existsUnique_isLiftedODESol_of_bounded
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T A_star : ℝ} (hT : 0 ≤ T)
    (hA_meas : AEStronglyMeasurable (fun t ↦ Matrix.toLpCLM 2 (Apath t))
      (volume.restrict (Icc 0 T)))
    (hA_bdd : ∀ t ∈ Icc 0 T, ‖Matrix.toLpCLM 2 (Apath t)‖ ≤ A_star)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    (X₀ : EuclideanSpace ℝ (LiftedIdx n K)) :
    ∃ X : ℝ → EuclideanSpace ℝ (LiftedIdx n K),
      IsLiftedODESol Apath f T X₀ X ∧
        ∀ Y : ℝ → EuclideanSpace ℝ (LiftedIdx n K),
          IsLiftedODESol Apath f T X₀ Y → Set.EqOn Y X (Icc 0 T) := by
  have hA_int : IntegrableOn (fun t ↦ ‖Matrix.toLpCLM 2 (Apath t)‖) (Icc 0 T) := by
    have : IsFiniteMeasure (volume.restrict (Icc 0 T)) :=
      ⟨by simp [Real.volume_Icc]⟩
    refine Integrable.mono' (integrable_const (max A_star 0)) hA_meas.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (hA_bdd t ht).trans (le_max_left _ _)
  have hf_int : IntegrableOn f (Icc 0 T) := by
    have : IsFiniteMeasure (volume.restrict (Icc 0 T)) :=
      ⟨by simp [Real.volume_Icc]⟩
    exact hf_mem.integrable le_top
  exact existsUnique_isLiftedODESol hT hA_meas hA_int hf_int X₀

/-- On any interval `[a, b] ⊆ [0, T]` where `Apath` takes a constant value `A₀`, a Carathéodory
solution `X` satisfies the exact variation-of-constants formula. -/
theorem IsLiftedODESol.eq_variationOfConstants_on
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol Apath f T X₀ X)
    (hf_int : IntegrableOn f (Icc 0 T))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {A₀ : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    (hconst : ∀ t ∈ Icc a b, Apath t = A₀) :
    ∀ t ∈ Icc a b,
      X t = NormedSpace.exp ((t - a) • Matrix.toLpCLM 2 A₀) (X a) +
        ∫ s in a..t, NormedSpace.exp ((t - s) • Matrix.toLpCLM 2 A₀) (embedState (f s)) := by
  intro t ht
  have hsub_t : Icc a t ⊆ Icc 0 T := Icc_subset_Icc ha (ht.2.trans hb)
  have h_ac_sub : AbsolutelyContinuousOnInterval X a t :=
    hX.1.mono (by rw [uIcc_of_le ht.1, uIcc_of_le (ha.trans (hab.trans hb))]; exact hsub_t)
  have hg_int : IntegrableOn (fun s ↦ embedState (K := K) (f s)) (Icc a t) :=
    (embedStateCLM (n := n) (K := K)).integrable_comp (hf_int.mono_set hsub_t)
  let Aclm : EuclideanSpace ℝ (LiftedIdx n K) →L[ℝ] EuclideanSpace ℝ (LiftedIdx n K) :=
    Matrix.toLpCLM 2 A₀
  let M : ℝ → EuclideanSpace ℝ (LiftedIdx n K) →L[ℝ] EuclideanSpace ℝ (LiftedIdx n K) :=
    fun s ↦ NormedSpace.exp ((-s) • Aclm)
  let Z : ℝ → EuclideanSpace ℝ (LiftedIdx n K) := fun s ↦ M s (X s)
  have hM_cont : Continuous M :=
    (differentiable_exp_smul_const ℝ Aclm).continuous.comp continuous_neg
  have hφ_cd : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (LiftedIdx n K) ↦
      NormedSpace.exp ((-p.1) • Aclm) p.2) :=
    ((NormedSpace.contDiff_exp (𝕂 := ℝ)).comp
      (contDiff_fst.neg.smul contDiff_const)).clm_apply contDiff_snd
  have hZ_ac : AbsolutelyContinuousOnInterval Z a t :=
    ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
      h_ac_sub).comp_of_contDiffAt fun _ _ ↦ hφ_cd.contDiffAt
  have hX_ae : ∀ᵐ s ∂volume.restrict (Icc a t),
      HasDerivAt X (Aclm (X s) + embedState (f s)) s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_t hX.2.2,
      ae_restrict_mem measurableSet_Icc] with s hs hs_mem
    rwa [hconst s ⟨hs_mem.1, hs_mem.2.trans ht.2⟩] at hs
  have hZ_ae : ∀ᵐ s ∂volume.restrict (Icc a t),
      HasDerivAt Z (M s (embedState (f s))) s := by
    filter_upwards [hX_ae] with s hXs
    have hMd : HasDerivAt M (-(M s * Aclm)) s := by
      simpa only [M, Function.comp_def, neg_one_smul] using
        (hasDerivAt_exp_smul_const Aclm (-s)).scomp s (hasDerivAt_neg s)
    refine (hMd.clm_apply hXs).congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_add]
    abel
  have hMf_int : IntegrableOn (fun s ↦ M s (embedState (f s))) (Icc a t) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont.continuousOn
    have hmeas : AEStronglyMeasurable (fun s ↦ M s (embedState (f s)))
        (volume.restrict (Icc a t)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hM_cont.aestronglyMeasurable.prodMk hg_int.aestronglyMeasurable)
    refine (hg_int.norm.const_mul (max C 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖M s (embedState (f s))‖
      _ ≤ ‖M s‖ * ‖embedState (f s)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max C 0 * ‖embedState (f s)‖ :=
          mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (norm_nonneg _)
  have hZ_eq := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht.1 hMf_int).mp ⟨hZ_ac, hZ_ae⟩) t ⟨ht.1, le_rfl⟩
  let E_t := NormedSpace.exp (t • Aclm)
  have happly := congrArg (fun v ↦ E_t v) hZ_eq
  have h_iv : IntervalIntegrable (fun s ↦ M s (embedState (f s))) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hMf_int
  rw [map_add, ← E_t.intervalIntegral_comp_comm h_iv] at happly
  have hEM : ∀ r : ℝ, E_t (M r (X r)) =
      NormedSpace.exp ((t - r) • Aclm) (X r) := fun r ↦ by
    rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
  have hEM_f : (fun s ↦ E_t (M s (embedState (f s)))) =
      fun s ↦ NormedSpace.exp ((t - s) • Aclm) (embedState (f s)) := by
    funext s
    rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
  have hZ_t : E_t (Z t) = X t := by
    simpa [Z, sub_self, NormedSpace.exp_zero] using hEM t
  rw [hZ_t, show E_t (Z a) = NormedSpace.exp ((t - a) • Aclm) (X a) from hEM a,
    hEM_f] at happly
  exact happly

end ODESolutions

end Papers.arxiv_2605_00750
