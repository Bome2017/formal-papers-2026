module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31086.ConvexConvergence
public import Papers.arxiv_2609_31086.InequalityAffine

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Real.Basic

/-!
# Inequality-Constrained SPPI Dynamics, Saddle Flow, and Convex Convergence

Sections 5.0 and 5.1 (Corollary 5.1 and Corollary 5.2) of Veronica
Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros, *SPPID: Saddle-Point PID for Constrained
Optimization* (`arXiv:2609.31086v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Dynamics & augmented Lagrangian (§5.0)**: `ineqStateFinEquiv`, `ineqSPPIPrimalField`,
  `ineqSPPIField`, `ineq_dual_orthant_forward_invariant`, `ineqAugLagrangian`,
  `ineqAugLagrangian_eq_sum_relu`.
- **NLP specialization & Corollary 5.1**: `ineqFeasibleSet`,
  `ineqLagrangian`, `ineqLagrangianHessian`, `IsIneqKKT`, `HasIneqLICQ`, `ineqCriticalCone`,
  `HasIneqSOSC`, `pi_ineq_framework_item1`, `pi_ineq_framework_item2`,
  `hasDerivWithinAt_ineqSPPI_iff_ineqAugLagrangian_flow`.
- **Convex convergence (§5.1, Corollary 5.2)**: `Assumption1Ineq`, `ineqKKTStateSet`,
  `exists_isIneqKKT_of_isMinOn_of_assumption1Ineq`, `ineqLyapunov`, `gas_ineq_item1`,
  `gas_ineq_item1_of_exists_isMinOn`, `gas_ineq_item2`,
  `exists_assumption1Ineq_empty_kkt_divergent_counterexample`.

## Source correspondence

- `sections/inequality_constraints.tex`: §5.0–5.1, Corollary 5.1, and Corollary 5.2.

## Formalization Notes

- **Corollary 5.2 (`sections/inequality_constraints.tex`, lines 73–83)**:
  `Assumption1Ineq` yields KKT necessity at any feasible minimizer, but does not ensure
  `ineqKKTStateSet` is nonempty (`exists_assumption1Ineq_empty_kkt_divergent_counterexample`);
  repaired by assuming `(ineqKKTStateSet f g).Nonempty` (or a feasible minimizer).
-/

public section

namespace Papers.arxiv_2609_31086

open Filter Matrix Metric Set Topology
open scoped ContDiff MatrixOrder NNReal RealInnerProductSpace

noncomputable section

/-! ### 1. Inequality-Constrained State Space, SPPI Dynamics, and Augmented Lagrangian (§5.0) -/

section InequalityDynamics

section StateHelpers
variable {n m : ℕ}

private def ineqPackCLM (n m : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ] IneqState n m where
  toFun q := ineqPack q.1 q.2
  map_add' _ _ := by ext (i | j) <;> simp
  map_smul' _ _ := by ext (i | j) <;> simp
  cont := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ⊕ Fin m ↦ ℝ)).comp (continuous_pi ?_)
    rintro (i | j)
    · rw [show (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          (ineqPack q.1 q.2).ofLp (Sum.inl i)) =
          (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ Prod.fst from
        funext fun q ↦ ineqPack_apply_inl q.1 q.2 i]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
    · rw [show (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          (ineqPack q.1 q.2).ofLp (Sum.inr j)) =
          (EuclideanSpace.proj (𝕜 := ℝ) j) ∘ Prod.snd from
        funext fun q ↦ ineqPack_apply_inr q.1 q.2 j]
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd

theorem inner_ineqPack (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪ineqPack x₁ ξ₁, ineqPack x₂ ξ₂⟫ = ⟪x₁, x₂⟫ + ⟪ξ₁, ξ₂⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, ineqPack_apply_inl, ineqPack_apply_inr]

theorem norm_sq_ineqPack (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    ‖ineqPack x ξ‖ ^ 2 = ‖x‖ ^ 2 + ‖ξ‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_ineqPack]

theorem hasDerivWithinAt_ineqPack_iff {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin m)} {x' : EuclideanSpace ℝ (Fin n)}
    {ξ' : EuclideanSpace ℝ (Fin m)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun r ↦ ineqPack (x r) (ξ r)) (ineqPack x' ξ') s t ↔
      HasDerivWithinAt x x' s t ∧ HasDerivWithinAt ξ ξ' s t :=
  ⟨fun h ↦ ⟨by simpa only [Function.comp_def, ineqPrimal_ineqPack] using
      ineqPrimal.hasFDerivAt.comp_hasDerivWithinAt t h,
    by simpa only [Function.comp_def, ineqXi_ineqPack] using
      ineqXi.hasFDerivAt.comp_hasDerivWithinAt t h⟩,
   fun ⟨hx, hξ⟩ ↦ (ineqPackCLM n m).hasFDerivAt.comp_hasDerivWithinAt t
     (HasDerivWithinAt.prodMk hx hξ)⟩

theorem hasDerivWithinAt_ineqState_iff {z : ℝ → IneqState n m} {z' : IneqState n m}
    {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt z z' s t ↔
      HasDerivWithinAt (fun r ↦ ineqPrimal (z r)) (ineqPrimal z') s t ∧
      HasDerivWithinAt (fun r ↦ ineqXi (z r)) (ineqXi z') s t := by
  conv_lhs =>
    rw [show z = fun r ↦ ineqPack (ineqPrimal (z r)) (ineqXi (z r)) from
      funext fun _ ↦ (ineqPack_eta _).symm, ← ineqPack_eta z']
  exact hasDerivWithinAt_ineqPack_iff

/-- Linear isometry identifying `IneqState n m` with `EuclideanSpace ℝ (Fin (n + m))`. -/
def ineqStateFinEquiv (n m : ℕ) : IneqState n m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + m)) where
  toFun z := WithLp.toLp 2 (z.ofLp ∘ finSumFinEquiv.symm)
  invFun w := WithLp.toLp 2 (w.ofLp ∘ finSumFinEquiv)
  left_inv z := by ext i; simp
  right_inv w := by ext i; simp
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' z := by
    simp only [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Equiv.sum_comp finSumFinEquiv.symm fun i ↦ ‖z.ofLp i‖ ^ 2)

theorem ineqStateFinEquiv_def (z : IneqState n m) :
    ineqStateFinEquiv n m z = WithLp.toLp 2 (z.ofLp ∘ finSumFinEquiv.symm) := by rfl

@[simp, grind =] theorem ineqStateFinEquiv_apply (z : IneqState n m) (k : Fin (n + m)) :
    ineqStateFinEquiv n m z k = z (finSumFinEquiv.symm k) := by rfl

@[simp, grind =] theorem ineqStateFinEquiv_symm_apply
    (w : EuclideanSpace ℝ (Fin (n + m))) (i : Fin n ⊕ Fin m) :
    (ineqStateFinEquiv n m).symm w i = w (finSumFinEquiv i) := by rfl

end StateHelpers

section FieldsAndAugLag
variable {n m : ℕ}
variable (f : EuclideanSpace ℝ (Fin n) → ℝ)
variable (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- Primal component `-∇f(x) - J_g(x)ᵀ ReLU(ξ + k_p^in g(x))` of inequality SPPI. -/
def ineqSPPIPrimalField (kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  -gradient f x - (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x))

theorem ineqSPPIPrimalField_def (kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    ineqSPPIPrimalField f g kPin x ξ =
      -gradient f x - (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x)) := by rfl

@[simp, grind =] theorem sppidPrimalField_zero_eq
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0))
    (kPeq kDeq kPin : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin 0)) (ξ : EuclideanSpace ℝ (Fin m)) :
    sppidPrimalField f h g kPeq kDeq kPin x ν ξ = ineqSPPIPrimalField f g kPin x ξ := by
  have hJ : jacobianMatrix h x = 0 := Subsingleton.elim _ _
  have hM : sppidMetricMatrix h kDeq x = 1 := by
    rw [sppidMetricMatrix_def, hJ, Matrix.transpose_zero, Matrix.zero_mul, smul_zero, add_zero]
  rw [sppidPrimalField_def, ineqSPPIPrimalField_def, hM, inv_one, hJ, Matrix.transpose_zero,
    map_zero]
  simp only [LinearMap.zero_apply, add_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, neg_add_rev, sub_eq_add_neg, add_comm]

/-- Closed-loop SPPI vector field on `IneqState n m` (§5.0). -/
def ineqSPPIField (kPin kIin : ℝ) (z : IneqState n m) : IneqState n m :=
  ineqPack (ineqSPPIPrimalField f g kPin (ineqPrimal z) (ineqXi z))
    (antiWindupIneqField g kPin kIin (ineqPrimal z) (ineqXi z))

theorem ineqSPPIField_def (kPin kIin : ℝ) (z : IneqState n m) :
    ineqSPPIField f g kPin kIin z =
      ineqPack (ineqSPPIPrimalField f g kPin (ineqPrimal z) (ineqXi z))
        (antiWindupIneqField g kPin kIin (ineqPrimal z) (ineqXi z)) := by rfl

theorem ineqSPPIField_ineqPack (kPin kIin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    ineqSPPIField f g kPin kIin (ineqPack x ξ) =
      ineqPack (ineqSPPIPrimalField f g kPin x ξ) (antiWindupIneqField g kPin kIin x ξ) := by
  rw [ineqSPPIField_def, ineqPrimal_ineqPack, ineqXi_ineqPack]

@[simp, grind =] theorem ineqPrimal_ineqSPPIField (kPin kIin : ℝ) (z : IneqState n m) :
    ineqPrimal (ineqSPPIField f g kPin kIin z) =
      ineqSPPIPrimalField f g kPin (ineqPrimal z) (ineqXi z) := by
  rw [ineqSPPIField_def, ineqPrimal_ineqPack]

@[simp, grind =] theorem ineqXi_ineqSPPIField (kPin kIin : ℝ) (z : IneqState n m) :
    ineqXi (ineqSPPIField f g kPin kIin z) =
      antiWindupIneqField g kPin kIin (ineqPrimal z) (ineqXi z) := by
  rw [ineqSPPIField_def, ineqXi_ineqPack]

theorem ineqSPPIField_affineIneqMap (C : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (kPin kIin : ℝ) (z : IneqState n m) :
    ineqSPPIField f (affineIneqMap C d) kPin kIin z =
      affineIneqSPPIField f C d kPin kIin z := by
  rw [ineqSPPIField_def, ineqSPPIPrimalField_def, jacobianMatrix_affineIneqMap,
    antiWindupIneqField_def, affineIneqSPPIField_def, affineIneqMap_def]
  congr 1; ext j
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring

theorem ineqStateEquiv_ineqSPPIField
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0))
    (kPeq kIeq kDeq kPin kIin : ℝ) (z : IneqState n m) :
    ineqStateEquiv n m (ineqSPPIField f g kPin kIin z) =
      sppidField f h g kPeq kIeq kDeq kPin kIin (ineqStateEquiv n m z) := by
  rw [ineqSPPIField_def, ineqStateEquiv_ineqPack, sppidField_def,
    sppidPrimal_ineqStateEquiv_eq, sppidNu_ineqStateEquiv, sppidXi_ineqStateEquiv_eq,
    sppidPrimalField_zero_eq]
  exact congrArg (fun ν ↦ sppidPack _ ν _) (Subsingleton.elim _ _)

theorem continuous_ineqSPPIField {f g} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (kPin kIin : ℝ) : Continuous (ineqSPPIField (n := n) (m := m) f g kPin kIin) := by
  rw [show ineqSPPIField f g kPin kIin = fun z ↦
      (ineqStateEquiv n m).symm (sppidField f 0 g 0 1 0 kPin kIin (ineqStateEquiv n m z)) by
    ext z i
    rw [← ineqStateEquiv_ineqSPPIField f g 0 0 1 0 kPin kIin z,
      LinearIsometryEquiv.symm_apply_apply]]
  exact (ineqStateEquiv n m).symm.continuous.comp
    ((continuous_sppidField hf contDiff_const hg 0 1 le_rfl kPin kIin).comp
      (ineqStateEquiv n m).continuous)

/-- Forward invariance of `nonnegOrthant m` along inequality SPPI trajectories. -/
theorem ineq_dual_orthant_forward_invariant {kPin kIin : ℝ} (hkI : 0 ≤ kIin)
    {z : ℝ → IneqState n m} (hξ0 : ineqXi (z 0) ∈ nonnegOrthant m)
    (hz : ∀ t ≥ 0, HasDerivWithinAt z (ineqSPPIField f g kPin kIin (z t)) (Set.Ici 0) t) :
    ∀ t ≥ 0, ineqXi (z t) ∈ nonnegOrthant m :=
  forward_invariance_dual_orthant g hkI hξ0 fun t ht ↦ by
    simpa only [Function.comp_def, ineqXi_ineqSPPIField] using
      ineqXi.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)

/-- Augmented Lagrangian `L_aug^{in}(x, ξ)` (§5.0). -/
def ineqAugLagrangian (kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f x + kPin⁻¹ * ∑ j : Fin m, (halfSqRelu (ξ j + kPin * g x j) - (1 / 2 : ℝ) * (ξ j) ^ 2)

theorem ineqAugLagrangian_def (kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    ineqAugLagrangian f g kPin x ξ =
      f x + kPin⁻¹ * ∑ j : Fin m, (halfSqRelu (ξ j + kPin * g x j) - (1 / 2 : ℝ) * (ξ j) ^ 2) :=
  by rfl

theorem ineqAugLagrangian_eq_sum_relu (kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    ineqAugLagrangian f g kPin x ξ =
      f x + (2 * kPin)⁻¹ * ∑ j : Fin m, ((reluVec (ξ + kPin • g x) j) ^ 2 - (ξ j) ^ 2) := by
  rw [ineqAugLagrangian_def]
  congr 1
  have hsum : ∑ j : Fin m, (halfSqRelu (ξ j + kPin * g x j) - (1 / 2 : ℝ) * (ξ j) ^ 2) =
      (1 / 2 : ℝ) * ∑ j : Fin m, ((reluVec (ξ + kPin • g x) j) ^ 2 - (ξ j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [halfSqRelu_def, reluVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsum, ← mul_assoc, show kPin⁻¹ * (1 / 2 : ℝ) = (2 * kPin)⁻¹ by ring]

@[simp, grind =] theorem augLagrangian_zero_eq
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0))
    (kPeq kPin : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin 0)) (ξ : EuclideanSpace ℝ (Fin m)) :
    augLagrangian f h g kPeq kPin x ν ξ = ineqAugLagrangian f g kPin x ξ := by
  rw [augLagrangian_def, ineqAugLagrangian_def, show h x = 0 from Subsingleton.elim _ _]
  simp

end FieldsAndAugLag

end InequalityDynamics

/-! ### 2. Inequality NLP Bridges and Corollary 5.1 (`\label{thm:pi_ineq_framework}`) -/

section InequalityNLPAndFramework

section NLPZeroEq
variable {n m : ℕ}
variable (f : EuclideanSpace ℝ (Fin n) → ℝ)
variable (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0))
variable (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
variable (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin 0))
variable (mu : EuclideanSpace ℝ (Fin m))

/-- Feasible set `{x | ∀ j, g x j ≤ 0}` for inequality-constrained NLP. -/
def ineqFeasibleSet : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ j, g x j ≤ 0}

theorem ineqFeasibleSet_def : ineqFeasibleSet g = {x | ∀ j, g x j ≤ 0} := by rfl

@[simp, grind =] theorem mem_ineqFeasibleSet_iff : x ∈ ineqFeasibleSet g ↔ ∀ j, g x j ≤ 0 :=
  Iff.rfl

@[simp, grind =] theorem feasibleSet_zero_eq_ineqFeasibleSet :
    feasibleSet h g = ineqFeasibleSet g := by
  ext y; rw [mem_feasibleSet_iff, mem_ineqFeasibleSet_iff]
  exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨Subsingleton.elim _ _, hy⟩⟩

/-- Classical Lagrangian `L(x, μ) = f(x) + ⟪μ, g(x)⟫` for inequality-constrained NLP. -/
def ineqLagrangian : ℝ := f x + ⟪mu, g x⟫

theorem ineqLagrangian_def : ineqLagrangian f g x mu = f x + ⟪mu, g x⟫ := by rfl

@[simp, grind =] theorem lagrangian_zero_eq_ineqLagrangian :
    lagrangian f h g x ν mu = ineqLagrangian f g x mu := by
  rw [lagrangian_def, ineqLagrangian_def, show ν = 0 from Subsingleton.elim _ _, inner_zero_left,
    add_zero]

/-- Primal Hessian matrix `∇²_x L(x, μ) = ∇²f(x) + ∑_j μ_j ∇²g_j(x)` of `ineqLagrangian`. -/
def ineqLagrangianHessian : Matrix (Fin n) (Fin n) ℝ :=
  Optimization.hessianMatrix f x + ∑ j : Fin m, mu j • Optimization.hessianMatrix (fun y ↦ g y j) x

theorem ineqLagrangianHessian_def :
    ineqLagrangianHessian f g x mu = Optimization.hessianMatrix f x +
      ∑ j : Fin m, mu j • Optimization.hessianMatrix (fun y ↦ g y j) x := by rfl

@[simp, grind =] theorem lagrangianHessian_zero_eq_ineqLagrangianHessian :
    lagrangianHessian f h g x ν mu = ineqLagrangianHessian f g x mu := by
  rw [lagrangianHessian_def, ineqLagrangianHessian_def]; simp

/-- KKT optimality conditions for inequality-constrained NLP. -/
def IsIneqKKT : Prop :=
  gradient f x + (jacobianMatrix g x)ᵀ.toEuclideanLin mu = 0 ∧
    (∀ j, g x j ≤ 0) ∧ (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * g x j = 0)

theorem isIneqKKT_def : IsIneqKKT f g x mu =
    (gradient f x + (jacobianMatrix g x)ᵀ.toEuclideanLin mu = 0 ∧
      (∀ j, g x j ≤ 0) ∧ (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * g x j = 0)) := by rfl

@[simp, grind =] theorem isIneqKKT_iff : IsIneqKKT f g x mu ↔
    gradient f x + (jacobianMatrix g x)ᵀ.toEuclideanLin mu = 0 ∧
      (∀ j, g x j ≤ 0) ∧ (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * g x j = 0) := Iff.rfl

theorem isKKT_zero_eq_iff : IsKKT f h g x ν mu ↔ IsIneqKKT f g x mu := by
  rw [isKKT_iff, isIneqKKT_iff, show ν = 0 from Subsingleton.elim _ _, map_zero, add_zero]
  exact ⟨fun ⟨hs, _, hg, hm, hc⟩ ↦ ⟨hs, hg, hm, hc⟩,
    fun ⟨hs, hg, hm, hc⟩ ↦ ⟨hs, Subsingleton.elim _ _, hg, hm, hc⟩⟩

/-- Inequality LICQ: active constraint gradients `{∇g_j(x) | g_j(x) = 0}` are linearly
independent. -/
def HasIneqLICQ : Prop :=
  LinearIndependent ℝ (fun j : {j : Fin m // j ∈ activeSet g x} ↦ gradient (fun y ↦ g y j.1) x)

theorem hasIneqLICQ_def : HasIneqLICQ g x =
    LinearIndependent ℝ
      (fun j : {j : Fin m // j ∈ activeSet g x} ↦ gradient (fun y ↦ g y j.1) x) := by rfl

@[simp, grind =] theorem hasIneqLICQ_iff : HasIneqLICQ g x ↔
    LinearIndependent ℝ
      (fun j : {j : Fin m // j ∈ activeSet g x} ↦ gradient (fun y ↦ g y j.1) x) := Iff.rfl

theorem hasIneqLICQ_iff_forall_sum_eq_zero : HasIneqLICQ g x ↔
    ∀ mu' : Fin m → ℝ, (∀ j, j ∉ activeSet g x → mu' j = 0) →
      ∑ j, mu' j • gradient (fun y ↦ g y j) x = 0 → mu' = 0 := by
  classical
  let _ : Fintype {j : Fin m // j ∈ activeSet g x} := Subtype.fintype _
  let _ : Fintype {j : Fin m // j ∉ activeSet g x} := Subtype.fintype _
  rw [hasIneqLICQ_iff, Fintype.linearIndependent_iff]
  have hsum_sub : ∀ mu' : Fin m → ℝ, (∀ j, j ∉ activeSet g x → mu' j = 0) →
      ∑ j : {j : Fin m // j ∈ activeSet g x}, mu' j.1 • gradient (fun y ↦ g y j.1) x =
        ∑ j : Fin m, mu' j • gradient (fun y ↦ g y j) x := fun mu' hsupp ↦ by
    have hzero : ∑ j : {j : Fin m // j ∉ activeSet g x},
        mu' j.1 • gradient (fun y ↦ g y j.1) x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hsupp j.1 j.2, zero_smul]
    rw [← Fintype.sum_subtype_add_sum_subtype (p := (· ∈ activeSet g x))
      (fun j ↦ mu' j • gradient (fun y ↦ g y j) x), hzero, add_zero]
  refine ⟨fun hli mu' hsupp hsum ↦ funext fun j ↦ ?_, fun hzero c hc j ↦ ?_⟩
  · have hact : ∑ j : {j : Fin m // j ∈ activeSet g x},
        mu' j.1 • gradient (fun y ↦ g y j.1) x = 0 := by rwa [hsum_sub mu' hsupp]
    exact if hj : j ∈ activeSet g x then hli (fun k ↦ mu' k.1) hact ⟨j, hj⟩ else hsupp j hj
  · let mu' : Fin m → ℝ := fun k ↦ if hk : k ∈ activeSet g x then c ⟨k, hk⟩ else 0
    have hsupp : ∀ k, k ∉ activeSet g x → mu' k = 0 := fun k hk ↦ by
      dsimp only [mu']; rw [dite_eq_right_of_eq_false (eq_false hk)]
    have hmu_eq : ∀ k : {k : Fin m // k ∈ activeSet g x}, mu' k.1 = c k := fun k ↦ by
      dsimp only [mu']; rw [dite_eq_left_of_eq_true (eq_true k.2)]
    have hsum : ∑ k, mu' k • gradient (fun y ↦ g y k) x = 0 := by
      rw [← hsum_sub mu' hsupp]
      exact (Finset.sum_congr rfl fun k _ ↦ by rw [hmu_eq k]).trans hc
    simpa only [hmu_eq j, Pi.zero_apply] using congrFun (hzero mu' hsupp hsum) j.1

theorem hasLICQ_zero_eq_iff : HasLICQ h g x ↔ HasIneqLICQ g x := by
  rw [hasLICQ_iff_forall_sum_eq_zero, hasIneqLICQ_iff_forall_sum_eq_zero]
  refine ⟨fun hli mu' hsupp hsum ↦ (hli 0 mu' hsupp (by simpa using hsum)).2,
    fun hli lam' mu' hsupp hsum ↦ ⟨Subsingleton.elim _ _,
      hli mu' hsupp (by simpa using hsum)⟩⟩

/-- Critical cone at `(x, μ)` for inequality-constrained NLP. -/
def ineqCriticalCone : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | (∀ j ∈ activeSet g x, mu j = 0 → ⟪gradient (fun y ↦ g y j) x, d⟫ ≤ 0) ∧
       (∀ j ∈ activeSet g x, 0 < mu j → ⟪gradient (fun y ↦ g y j) x, d⟫ = 0)}

theorem ineqCriticalCone_def : ineqCriticalCone g x mu =
    {d | (∀ j ∈ activeSet g x, mu j = 0 → ⟪gradient (fun y ↦ g y j) x, d⟫ ≤ 0) ∧
         (∀ j ∈ activeSet g x, 0 < mu j → ⟪gradient (fun y ↦ g y j) x, d⟫ = 0)} := by rfl

@[simp, grind =] theorem mem_ineqCriticalCone_iff {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ ineqCriticalCone g x mu ↔
      (∀ j ∈ activeSet g x, mu j = 0 → ⟪gradient (fun y ↦ g y j) x, v⟫ ≤ 0) ∧
      (∀ j ∈ activeSet g x, 0 < mu j → ⟪gradient (fun y ↦ g y j) x, v⟫ = 0) := Iff.rfl

@[simp, grind =] theorem criticalCone_zero_eq_ineqCriticalCone :
    criticalCone h g x mu = ineqCriticalCone g x mu := by
  ext d; rw [mem_criticalCone_iff, mem_ineqCriticalCone_iff]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, Subsingleton.elim _ _⟩⟩

/-- Second-order sufficiency condition (SOSC) at `(x, μ)` for inequality-constrained NLP. -/
def HasIneqSOSC : Prop :=
  ∀ d ∈ ineqCriticalCone g x mu, d ≠ 0 →
    0 < ⟪d, (ineqLagrangianHessian f g x mu).toEuclideanLin d⟫

theorem hasIneqSOSC_def : HasIneqSOSC f g x mu = (∀ d ∈ ineqCriticalCone g x mu, d ≠ 0 →
    0 < ⟪d, (ineqLagrangianHessian f g x mu).toEuclideanLin d⟫) := by rfl

@[simp, grind =] theorem hasIneqSOSC_iff : HasIneqSOSC f g x mu ↔
    ∀ d ∈ ineqCriticalCone g x mu, d ≠ 0 →
      0 < ⟪d, (ineqLagrangianHessian f g x mu).toEuclideanLin d⟫ := Iff.rfl

theorem hasSOSC_zero_eq_iff : HasSOSC f h g x ν mu ↔ HasIneqSOSC f g x mu := by
  simp

end NLPZeroEq

section PiIneqFramework
variable {n m : ℕ}
variable (f : EuclideanSpace ℝ (Fin n) → ℝ)
variable (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

theorem ineqSPPIPack_eq_zero_iff_isIneqKKT {kPin kIin : ℝ} (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (xStar : EuclideanSpace ℝ (Fin n)) (ξStar : EuclideanSpace ℝ (Fin m)) :
    ineqSPPIField f g kPin kIin (ineqPack xStar ξStar) = 0 ↔ IsIneqKKT f g xStar ξStar := by
  let h₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0) := 0
  rw [← (ineqStateEquiv n m).map_eq_zero_iff,
    ineqStateEquiv_ineqSPPIField f g h₀ 0 1 0 kPin kIin, ineqStateEquiv_ineqPack,
    sppidPack_eq_zero_iff_isKKT f h₀ g one_pos le_rfl hkPin hkIin xStar 0 ξStar,
    isKKT_zero_eq_iff]

theorem ineqSPPI_eq_zero_iff_isIneqKKT {kPin kIin : ℝ} (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (zStar : IneqState n m) :
    ineqSPPIField f g kPin kIin zStar = 0 ↔
      IsIneqKKT f g (ineqPrimal zStar) (ineqXi zStar) := by
  conv_lhs => rw [← ineqPack_eta zStar]
  exact ineqSPPIPack_eq_zero_iff_isIneqKKT f g hkPin hkIin (ineqPrimal zStar) (ineqXi zStar)

/-- **Equilibria of SPPI coincide with KKT points** (Corollary 5.1(i)). -/
theorem pi_ineq_framework_item1 {kPin kIin : ℝ} (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (xStar : EuclideanSpace ℝ (Fin n)) (ξStar : EuclideanSpace ℝ (Fin m)) :
    ineqSPPIField f g kPin kIin (ineqPack xStar ξStar) = 0 ↔
      ∃ muStar : EuclideanSpace ℝ (Fin m),
        muStar ∈ nonnegOrthant m ∧ IsIneqKKT f g xStar muStar ∧ muStar = ξStar := by
  rw [ineqSPPIPack_eq_zero_iff_isIneqKKT f g hkPin hkIin]
  exact ⟨fun hk ↦ ⟨ξStar, hk.2.2.1, hk, rfl⟩, fun ⟨_, _, hk, hmu⟩ ↦ hmu ▸ hk⟩

theorem hasGradientAt_ineqAugLagrangian_x {f g} {kPin : ℝ} (hkPin : kPin ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (ξ : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasGradientAt (fun y ↦ ineqAugLagrangian f g kPin y ξ)
      (gradient f x + (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x))) x := by
  let h₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0) := 0
  have hgrad := hasGradientAt_augLagrangian_x (h := h₀) (kPeq := 0) hkPin 0 ξ hf
    (differentiableAt_const 0) hg
  have hJ0 : jacobianMatrix h₀ x = 0 := Subsingleton.elim _ _
  rw [hJ0, Matrix.transpose_zero, map_zero, LinearMap.zero_apply, add_zero] at hgrad
  exact hasGradientAt_iff_hasFDerivAt.mpr
    ((hasGradientAt_iff_hasFDerivAt.mp hgrad).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (augLagrangian_zero_eq f g h₀ 0 kPin y 0 ξ).symm))

theorem gradient_ineqAugLagrangian_x {f g} {kPin : ℝ} (hkPin : kPin ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (ξ : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ ineqAugLagrangian f g kPin y ξ) x =
      gradient f x + (jacobianMatrix g x)ᵀ.toEuclideanLin (reluVec (ξ + kPin • g x)) :=
  (hasGradientAt_ineqAugLagrangian_x hkPin ξ hf hg).gradient

theorem hasGradientAt_ineqAugLagrangian_xi (kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun ξ' ↦ ineqAugLagrangian f g kPin x ξ')
      (kPin⁻¹ • (reluVec (ξ + kPin • g x) - ξ)) ξ :=
  hasGradientAt_iff_hasFDerivAt.mpr
    ((hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_augLagrangian_xi f 0 g 0 kPin x 0 ξ)).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ' ↦ (augLagrangian_zero_eq f g 0 0 kPin x 0 ξ').symm))

theorem gradient_ineqAugLagrangian_xi (kPin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    gradient (fun ξ' ↦ ineqAugLagrangian f g kPin x ξ') ξ =
      kPin⁻¹ • (reluVec (ξ + kPin • g x) - ξ) :=
  (hasGradientAt_ineqAugLagrangian_xi f g kPin x ξ).gradient

/-- **Primal–dual gradient-flow structure of SPPI** (Corollary 5.1(ii)). -/
theorem pi_ineq_framework_item2 {f g} {kPin : ℝ} (hkPin : kPin ≠ 0) (kIin : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (ξ : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ineqSPPIPrimalField f g kPin x ξ =
        -gradient (fun y ↦ ineqAugLagrangian f g kPin y ξ) x ∧
      antiWindupIneqField g kPin kIin x ξ =
        (kIin * kPin) • gradient (fun ξ' ↦ ineqAugLagrangian f g kPin x ξ') ξ := by
  rw [ineqSPPIPrimalField_def, gradient_ineqAugLagrangian_x hkPin ξ hf hg, neg_add,
    ← sub_eq_add_neg, antiWindupIneqField_def, gradient_ineqAugLagrangian_xi f g kPin x ξ,
    smul_smul, mul_assoc, mul_inv_cancel₀ hkPin, mul_one]
  exact ⟨rfl, rfl⟩

theorem hasDerivWithinAt_ineqSPPI_iff_ineqAugLagrangian_flow {f g} {kPin : ℝ} (hkPin : kPin ≠ 0)
    (kIin : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin n)} {ξ : ℝ → EuclideanSpace ℝ (Fin m)}
    {s : Set ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f (x t)) (hg : DifferentiableAt ℝ g (x t)) :
    HasDerivWithinAt (fun r ↦ ineqPack (x r) (ξ r))
        (ineqSPPIField f g kPin kIin (ineqPack (x t) (ξ t))) s t ↔
      HasDerivWithinAt x (-gradient (fun y ↦ ineqAugLagrangian f g kPin y (ξ t)) (x t)) s t ∧
      HasDerivWithinAt ξ
        ((kIin * kPin) • gradient (fun ξ' ↦ ineqAugLagrangian f g kPin (x t) ξ') (ξ t)) s t := by
  obtain ⟨hp, hd⟩ := pi_ineq_framework_item2 hkPin kIin (ξ t) hf hg
  rw [ineqSPPIField_ineqPack, hasDerivWithinAt_ineqPack_iff, hp, hd]

end PiIneqFramework

end InequalityNLPAndFramework

/-! ### 3. Convex Convergence of SPPI (`\label{thm:gas_ineq}`, Repaired) & Counterexample -/

section InequalityConvexConvergence

section ConvexDefs
variable {n m : ℕ}

/-- Standing convex-program hypothesis (`ass:1`) specialized to inequality constraints: `f` and
each `g_j` are convex and `C¹`, and Slater's condition holds (`∃ x̄, ∀ j, g_j(x̄) < 0`). -/
def Assumption1Ineq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧ (∀ j, ConvexOn ℝ Set.univ (fun x ↦ g x j)) ∧
    ContDiff ℝ 1 g ∧ ∃ xBar, ∀ j, g xBar j < 0

theorem assumption1Ineq_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Assumption1Ineq f g = (ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧
      (∀ j, ConvexOn ℝ Set.univ (fun x ↦ g x j)) ∧ ContDiff ℝ 1 g ∧
      ∃ xBar, ∀ j, g xBar j < 0) := by rfl

@[simp, grind =] theorem assumption1Ineq_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Assumption1Ineq f g ↔ ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧
      (∀ j, ConvexOn ℝ Set.univ (fun x ↦ g x j)) ∧ ContDiff ℝ 1 g ∧
      ∃ xBar, ∀ j, g xBar j < 0 := Iff.rfl

theorem assumption1_zero_iff_assumption1Ineq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin 0) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin 0)) :
    Assumption1 f g A b ↔ Assumption1Ineq f g := by
  rw [assumption1_iff, assumption1Ineq_iff]
  refine ⟨fun ⟨hf1, hf2, hg1, hg2, xBar, _, hlt⟩ ↦ ⟨hf1, hf2, hg1, hg2, xBar, hlt⟩,
    fun ⟨hf1, hf2, hg1, hg2, xBar, hlt⟩ ↦
      ⟨hf1, hf2, hg1, hg2, xBar, Subsingleton.elim _ _, hlt⟩⟩

/-- Set `𝒦` of KKT equilibrium states `(x⋆, ξ⋆)` in `IneqState n m`. -/
def ineqKKTStateSet (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Set (IneqState n m) :=
  {z | IsIneqKKT f g (ineqPrimal z) (ineqXi z)}

theorem ineqKKTStateSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    ineqKKTStateSet f g = {z | IsIneqKKT f g (ineqPrimal z) (ineqXi z)} := by rfl

@[simp, grind =] theorem mem_ineqKKTStateSet_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {z : IneqState n m} :
    z ∈ ineqKKTStateSet f g ↔ IsIneqKKT f g (ineqPrimal z) (ineqXi z) := Iff.rfl

theorem ineqPack_mem_ineqKKTStateSet_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    ineqPack x ξ ∈ ineqKKTStateSet f g ↔ IsIneqKKT f g x ξ := by
  rw [mem_ineqKKTStateSet_iff, ineqPrimal_ineqPack, ineqXi_ineqPack]

theorem ineqStateEquiv_mem_kktStateSet_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (z : IneqState n m) :
    ineqStateEquiv n m z ∈ kktStateSet f h g ↔ z ∈ ineqKKTStateSet f g := by
  rw [mem_kktStateSet_iff, mem_ineqKKTStateSet_iff, sppidPrimal_ineqStateEquiv_eq,
    sppidXi_ineqStateEquiv_eq, isKKT_zero_eq_iff]

/-- Quadratic Lyapunov candidate `V(x, ξ) = 1/2 ‖x - x⋆‖² + 1/(2 k_i^in k_p^in) ‖ξ - ξ⋆‖²`
(`sections/inequality_constraints.tex`, line 87). -/
def ineqLyapunov (kPin kIin : ℝ) (zStar z : IneqState n m) : ℝ :=
  (1 / 2 : ℝ) * ‖ineqPrimal z - ineqPrimal zStar‖ ^ 2 +
    (1 / (2 * (kIin * kPin))) * ‖ineqXi z - ineqXi zStar‖ ^ 2

theorem ineqLyapunov_def (kPin kIin : ℝ) (zStar z : IneqState n m) :
    ineqLyapunov kPin kIin zStar z =
      (1 / 2 : ℝ) * ‖ineqPrimal z - ineqPrimal zStar‖ ^ 2 +
        (1 / (2 * (kIin * kPin))) * ‖ineqXi z - ineqXi zStar‖ ^ 2 := by rfl

theorem ineqLyapunov_eq_sppidLyapunov (kPin kIin : ℝ) (zStar z : IneqState n m) :
    ineqLyapunov kPin kIin zStar z =
      sppidLyapunov (0 : Matrix (Fin 0) (Fin n) ℝ) 0 1 kPin kIin
        (ineqStateEquiv n m zStar) (ineqStateEquiv n m z) := by
  rw [ineqLyapunov_def, sppidLyapunov_def, sppidPrimal_ineqStateEquiv_eq,
    sppidPrimal_ineqStateEquiv_eq, sppidNu_ineqStateEquiv, sppidNu_ineqStateEquiv,
    sppidXi_ineqStateEquiv_eq, sppidXi_ineqStateEquiv_eq, sub_zero, norm_zero, zero_pow two_ne_zero,
    mul_zero, add_zero, Matrix.transpose_zero, Matrix.mul_zero, smul_zero, add_zero]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

end ConvexDefs

section ConvexTheorems
variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

private lemma infDist_linearIsometryEquiv_image {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (x : E) (s : Set E) : Metric.infDist (e x) (e '' s) = Metric.infDist x s := by
  by_cases hs : s.Nonempty
  · refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist hs).mpr fun y hy ↦ ?_
      simpa only [dist_eq_norm, ← map_sub, e.norm_map] using
        Metric.infDist_le_dist_of_mem (x := e x) (Set.mem_image_of_mem e hy)
    · refine (Metric.le_infDist (hs.image e)).mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      simpa only [dist_eq_norm, ← map_sub, e.norm_map] using Metric.infDist_le_dist_of_mem hy
  · rw [Set.not_nonempty_iff_eq_empty] at hs
    simp [hs]

/-- Convex Slater KKT necessity for inequality-constrained problems. -/
theorem exists_isIneqKKT_of_isMinOn_of_assumption1Ineq (hass : Assumption1Ineq f g)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_feas : xStar ∈ ineqFeasibleSet g)
    (hmin : IsMinOn f (ineqFeasibleSet g) xStar) :
    ∃ ξStar, IsIneqKKT f g xStar ξStar := by
  have hass0 := (assumption1_zero_iff_assumption1Ineq f g 0 0).mpr hass
  rw [← feasibleSet_zero_eq_ineqFeasibleSet (affineEqMap (0 : Matrix (Fin 0) (Fin n) ℝ) 0) g]
    at hxStar_feas hmin
  obtain ⟨_, ξStar, hkkt⟩ := exists_isKKT_of_isMinOn_of_assumption1 hass0 hxStar_feas hmin
  exact ⟨ξStar, (isKKT_zero_eq_iff f _ g _ _ _).mp hkkt⟩

theorem isMinOn_iff_exists_isIneqKKT_of_assumption1Ineq (hass : Assumption1Ineq f g)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    (xStar ∈ ineqFeasibleSet g ∧ IsMinOn f (ineqFeasibleSet g) xStar) ↔
      ∃ ξStar, IsIneqKKT f g xStar ξStar := by
  have hass0 := (assumption1_zero_iff_assumption1Ineq f g 0 0).mpr hass
  rw [← feasibleSet_zero_eq_ineqFeasibleSet (affineEqMap (0 : Matrix (Fin 0) (Fin n) ℝ) 0) g,
    isMinOn_iff_exists_isKKT_of_assumption1 hass0 xStar]
  exact ⟨fun ⟨_, ξ, hk⟩ ↦ ⟨ξ, (isKKT_zero_eq_iff f _ g _ _ _).mp hk⟩,
    fun ⟨ξ, hk⟩ ↦ ⟨0, ξ, (isKKT_zero_eq_iff f _ g _ _ _).mpr hk⟩⟩

/-- Along any inequality SPPI trajectory on `[0, ∞)`, `ineqLyapunov` is antitone. -/
theorem antitoneOn_ineqLyapunov_along_trajectory (hass : Assumption1Ineq f g) {kPin kIin : ℝ}
    (hkPin : 0 < kPin) (hkIin : 0 < kIin) {zStar : IneqState n m}
    (hzStar : zStar ∈ ineqKKTStateSet f g) {z : ℝ → IneqState n m}
    (hz : ∀ t ≥ 0, HasDerivWithinAt z (ineqSPPIField f g kPin kIin (z t)) (Set.Ici 0) t) :
    AntitoneOn (fun t ↦ ineqLyapunov kPin kIin zStar (z t)) (Set.Ici 0) := by
  have hass0 := (assumption1_zero_iff_assumption1Ineq f g 0 0).mpr hass
  have hanti := antitoneOn_sppidLyapunov_along_trajectory hass0 zero_le_one one_pos le_rfl
    hkPin hkIin ((ineqStateEquiv_mem_kktStateSet_iff f (affineEqMap 0 0) g zStar).mpr hzStar)
    fun t ht ↦ by
      rw [← ineqStateEquiv_ineqSPPIField f g (affineEqMap 0 0) 1 1 0 kPin kIin (z t)]
      exact (ineqStateEquiv n m).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  simpa only [Function.comp_def, ineqLyapunov_eq_sppidLyapunov] using hanti

/-- **Convergence to the KKT set (Corollary 5.2(i), repaired)** under
`Assumption1Ineq` and nonemptiness of `ineqKKTStateSet`. -/
theorem gas_ineq_item1 (hass : Assumption1Ineq f g) {kPin kIin : ℝ}
    (hkPin : 0 < kPin) (hkIin : 0 < kIin) (hne : (ineqKKTStateSet f g).Nonempty)
    {z : ℝ → IneqState n m}
    (hz : ∀ t ≥ 0, HasDerivWithinAt z (ineqSPPIField f g kPin kIin (z t)) (Set.Ici 0) t) :
    Tendsto (fun t ↦ Metric.infDist (z t) (ineqKKTStateSet f g)) atTop (𝓝 0) ∧
      ∃ zLim ∈ ineqKKTStateSet f g, Tendsto z atTop (𝓝 zLim) := by
  have hass0 := (assumption1_zero_iff_assumption1Ineq f g 0 0).mpr hass
  let e := ineqStateEquiv n m
  let h₀ := affineEqMap (0 : Matrix (Fin 0) (Fin n) ℝ) 0
  have himg : e '' ineqKKTStateSet f g = kktStateSet f h₀ g := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    · rintro ⟨z₀, hz₀, rfl⟩; exact (ineqStateEquiv_mem_kktStateSet_iff f h₀ g z₀).mpr hz₀
    · exact (ineqStateEquiv_mem_kktStateSet_iff f h₀ g (e.symm w)).mp (by simpa [e] using hw)
  have hne0 : (kktStateSet f h₀ g).Nonempty :=
    let ⟨z₀, hz₀⟩ := hne; ⟨e z₀, (ineqStateEquiv_mem_kktStateSet_iff f h₀ g z₀).mpr hz₀⟩
  obtain ⟨hdist, wLim, hwLim, hlim⟩ := gas_eq_ineq_item1 hass0 one_pos one_pos le_rfl hkPin hkIin
    hne0 fun t ht ↦ by
      rw [← ineqStateEquiv_ineqSPPIField f g h₀ 1 1 0 kPin kIin (z t)]
      exact e.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  refine ⟨?_, e.symm wLim, (ineqStateEquiv_mem_kktStateSet_iff f h₀ g (e.symm wLim)).mp
      (by simpa only [e, h₀, LinearIsometryEquiv.apply_symm_apply] using hwLim), ?_⟩
  · have hdist' : Tendsto (fun t ↦ Metric.infDist (e (z t)) (e '' ineqKKTStateSet f g))
        atTop (𝓝 0) := by
      simpa only [e, h₀, himg] using hdist
    simpa only [infDist_linearIsometryEquiv_image] using hdist'
  · exact ((e.symm.continuous.tendsto wLim).comp hlim).congr fun t ↦ e.symm_apply_apply (z t)

theorem gas_ineq_item1_of_exists_isMinOn (hass : Assumption1Ineq f g) {kPin kIin : ℝ}
    (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (hex : ∃ xStar ∈ ineqFeasibleSet g, IsMinOn f (ineqFeasibleSet g) xStar)
    {z : ℝ → IneqState n m}
    (hz : ∀ t ≥ 0, HasDerivWithinAt z (ineqSPPIField f g kPin kIin (z t)) (Set.Ici 0) t) :
    Tendsto (fun t ↦ Metric.infDist (z t) (ineqKKTStateSet f g)) atTop (𝓝 0) ∧
      ∃ zLim ∈ ineqKKTStateSet f g, Tendsto z atTop (𝓝 zLim) :=
  let ⟨xStar, hf, hm⟩ := hex
  let ⟨ξStar, hk⟩ := exists_isIneqKKT_of_isMinOn_of_assumption1Ineq hass hf hm
  gas_ineq_item1 hass hkPin hkIin
    ⟨ineqPack xStar ξStar, (ineqPack_mem_ineqKKTStateSet_iff f g xStar ξStar).mpr hk⟩ hz

/-- **Global asymptotic stability of the unique KKT point (Corollary 5.2(ii))**. -/
theorem gas_ineq_item2 (hass : Assumption1Ineq f g) (hf_sc : StrictConvexOn ℝ Set.univ f)
    (hlicq : ∀ xStar ξStar, IsIneqKKT f g xStar ξStar → HasIneqLICQ g xStar)
    (hne : (ineqKKTStateSet f g).Nonempty)
    {kPin kIin : ℝ} (hkPin : 0 < kPin) (hkIin : 0 < kIin) :
    ∃ zStar : IneqState n m, (∀ z, z ∈ ineqKKTStateSet f g ↔ z = zStar) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → IneqState n m,
        (∀ t ≥ 0, HasDerivWithinAt z (ineqSPPIField f g kPin kIin (z t)) (Set.Ici 0) t) →
        ‖z 0 - zStar‖ < δ → ∀ t ≥ 0, ‖z t - zStar‖ < ε) ∧
      (∀ z : ℝ → IneqState n m,
        (∀ t ≥ 0, HasDerivWithinAt z (ineqSPPIField f g kPin kIin (z t)) (Set.Ici 0) t) →
        Tendsto z atTop (𝓝 zStar)) := by
  have hass0 := (assumption1_zero_iff_assumption1Ineq f g 0 0).mpr hass
  let e := ineqStateEquiv n m; let h₀ := affineEqMap (0 : Matrix (Fin 0) (Fin n) ℝ) 0
  have hlicq0 : ∀ xStar νStar ξStar, IsKKT f h₀ g xStar νStar ξStar → HasLICQ h₀ g xStar :=
    fun xStar νStar ξStar hkkt ↦
      (hasLICQ_zero_eq_iff h₀ g xStar).mpr
        (hlicq xStar ξStar ((isKKT_zero_eq_iff f h₀ g xStar νStar ξStar).mp hkkt))
  have hne0 : (kktStateSet f h₀ g).Nonempty :=
    let ⟨z₀, hz₀⟩ := hne; ⟨e z₀, (ineqStateEquiv_mem_kktStateSet_iff f h₀ g z₀).mpr hz₀⟩
  obtain ⟨wStar, huniq, hstab, hattr⟩ :=
    gas_eq_ineq_item2 hass0 hf_sc hlicq0 hne0 one_pos one_pos le_rfl hkPin hkIin
  refine ⟨e.symm wStar, fun z ↦ ?_, fun ε hε ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← ineqStateEquiv_mem_kktStateSet_iff f h₀ g z, huniq (e z)]
    exact ⟨fun h ↦ by simpa [e] using congrArg e.symm h, fun h ↦ by simp [h, e]⟩
  · obtain ⟨δ, hδ, hstab'⟩ := hstab ε hε
    refine ⟨δ, hδ, fun z hz hinit t ht ↦ ?_⟩
    have hinit' : ‖e (z 0) - wStar‖ < δ := by
      rwa [← e.apply_symm_apply wStar, ← map_sub, e.norm_map]
    have hnorm := hstab' (fun r ↦ e (z r)) (fun r hr ↦ by
      rw [← ineqStateEquiv_ineqSPPIField f g h₀ 1 1 0 kPin kIin (z r)]
      exact e.hasFDerivAt.comp_hasDerivWithinAt r (hz r hr)) hinit' t ht
    rwa [← e.apply_symm_apply wStar, ← map_sub, e.norm_map] at hnorm
  · have hlim := hattr (fun r ↦ e (z r)) fun r hr ↦ by
      rw [← ineqStateEquiv_ineqSPPIField f g h₀ 1 1 0 kPin kIin (z r)]
      exact e.hasFDerivAt.comp_hasDerivWithinAt r (hz r hr)
    exact ((e.symm.continuous.tendsto wStar).comp hlim).congr fun t ↦ by
      simp only [Function.comp_def, e.symm_apply_apply]

/-- **KKT-emptiness counterexample (Corollary 5.2)**: `f(x) = exp(x₀)`, `g(x) = -1`
satisfies `Assumption1Ineq`, strict convexity, and global LICQ, yet `ineqKKTStateSet = ∅` and
`z(t) = (-log(t + 1), 0)` diverges (`‖z(t)‖ → +∞`). -/
theorem exists_assumption1Ineq_empty_kkt_divergent_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (x 0)
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 ![-1]
    let z : ℝ → IneqState 1 1 := fun t ↦ ineqPack (WithLp.toLp 2 ![-Real.log (t + 1)]) 0
    Assumption1Ineq f g ∧ StrictConvexOn ℝ Set.univ f ∧
      (∀ x, HasIneqLICQ g x) ∧ ineqKKTStateSet f g = ∅ ∧
      (∀ t ≥ 0, HasDerivWithinAt z (ineqSPPIField f g 1 1 (z t)) (Set.Ici 0) t) ∧
      Tendsto (fun t ↦ ‖z t‖) atTop atTop := by
  intro f g z
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hf_sc : StrictConvexOn ℝ Set.univ f := by
    have hexp := StrictMono.strictConvexOn_univ_of_deriv Real.continuous_exp
      (by rw [Real.deriv_exp]; exact Real.exp_strictMono)
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hx0 : x 0 ≠ y 0 := fun h0 ↦ hxy (by ext i; fin_cases i; exact h0)
    exact hexp.2 (mem_univ (x 0)) (mem_univ (y 0)) hx0 ha hb hab
  have hgrad_f : ∀ x, gradient f x = WithLp.toLp 2 ![Real.exp (x 0)] := fun x ↦
    HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
      ((p₀.hasFDerivAt (x := x)).exp.congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by
        simp [p₀, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]))
  have hg0 : ∀ x, jacobianMatrix g x = 0 := fun x ↦ by
    ext j i; rw [jacobianMatrix_eq_fderiv_single]
    have hconst : (fun y ↦ g y j) = fun _ ↦ g 0 j := rfl
    rw [hconst, (hasFDerivAt_const ((g 0).ofLp j) x).fderiv]; simp
  refine ⟨⟨hf_sc.convexOn, Real.contDiff_exp.comp p₀.contDiff,
      fun j ↦ by
        fin_cases j; simp only [g, Matrix.cons_val_fin_one]
        exact convexOn_const (-1 : ℝ) convex_univ,
      contDiff_const, 0, fun _ ↦ by norm_num [g]⟩,
    hf_sc, fun x ↦ ?_, ?_, fun t ht ↦ ?_, tendsto_atTop_mono' atTop ?_
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))⟩
  · rw [hasIneqLICQ_iff_forall_sum_eq_zero]; intro mu hsupp _
    exact funext fun j ↦ by fin_cases j; exact hsupp 0 (by rw [mem_activeSet_iff]; norm_num [g])
  · ext w; simp only [mem_empty_iff_false, iff_false, mem_ineqKKTStateSet_iff, isIneqKKT_iff]
    rintro ⟨hstat, _, _, _⟩
    have hc0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hstat
    rw [PiLp.add_apply, hgrad_f, hg0, Matrix.transpose_zero, map_zero, LinearMap.zero_apply] at hc0
    simp only [Matrix.cons_val_fin_one, PiLp.zero_apply, add_zero] at hc0
    exact (Real.exp_pos _).ne' hc0
  · let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]; have ht1 : 0 < t + 1 := by linarith
    have hlog_d : HasDerivAt (fun s ↦ -Real.log (s + 1)) (-(t + 1)⁻¹) t :=
      (((hasDerivAt_id t).add_const (1 : ℝ)).log ht1.ne').neg.congr_deriv (by simp)
    have hx_d : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![-Real.log (s + 1)])
        (WithLp.toLp 2 ![-(t + 1)⁻¹]) t := by
      rw [show (fun s : ℝ ↦ WithLp.toLp 2 ![-Real.log (s + 1)]) =
          fun s ↦ (-Real.log (s + 1)) • e₀ by ext s i; fin_cases i; simp [e₀]]
      exact (hlog_d.smul_const e₀).congr_deriv (by ext i; fin_cases i; simp [e₀])
    have hrel0 : reluVec ((0 : EuclideanSpace ℝ (Fin 1)) +
        (1 : ℝ) • g (WithLp.toLp 2 ![-Real.log (t + 1)])) = 0 := by
      ext j; fin_cases j; simp [g]
    refine (hasDerivWithinAt_ineqPack_iff.mpr
      ⟨hx_d.hasDerivWithinAt, hasDerivWithinAt_const _ _ _⟩).congr_deriv ?_
    dsimp only [z]; rw [ineqSPPIField_ineqPack]; congr 1
    · rw [ineqSPPIPrimalField_def, hg0, Matrix.transpose_zero, map_zero, LinearMap.zero_apply,
        sub_zero, hgrad_f]
      ext i; fin_cases i; simp [Real.exp_neg, Real.exp_log ht1]
    · rw [antiWindupIneqField_def, hrel0, sub_zero, smul_zero]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, z, ineqPack_apply_inl,
      Matrix.cons_val_fin_one, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ t + 1))]
      using PiLp.norm_apply_le (z t) (Sum.inl 0)

end ConvexTheorems

end InequalityConvexConvergence

end

end Papers.arxiv_2609_31086
