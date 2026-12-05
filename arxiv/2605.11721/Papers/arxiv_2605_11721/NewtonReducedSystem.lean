module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koya Sakakibara, "A stabilized dual-SAV
   parametric finite element framework for constrained planar geometric flows with mesh
   regularization", arXiv:2605.11721, https://arxiv.org/abs/2605.11721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2605_11721.BlockReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Reduced-System Newton Iteration, Exact Fréchet Jacobian, Local Solvability, and PFEM Tests

Newton iteration on the $(K + 1)$-dimensional reduced residual, closed-form Jacobian entries,
rigorous Fréchet and partial derivatives ($L^2$ and subspace $H^{-1}$ normal metrics), local smooth
solvability via the implicit function theorem, and concrete polygonal PFEM instantiations on
`Polygon.planarRectangleOneTwo` for $K = 1$ and $K = 2$ (`arXiv:2605.11721v1`, Sections 6.6, 7.3,
and 7.5), verified under standard Lean axioms.

## Main declarations
* `newtonIncrement`, `newtonStep`, `mulVec_newtonStep_sub`, `newtonStep_eq_self_iff`,
  `newtonInitialGuess`, `constraintActionScalar`, `nodalGradCLM`, `projectedConstraintGrad`.
* `jacobianR0DerivR`, `jacobianR0DerivLambda`, `jacobianConstraintDerivR`,
  `jacobianConstraintDerivLambda`, `reducedJacobian`, `hasFDerivAt_reducedResidual`,
  `hasFDerivAt_reducedResidual_hMinusOne`, `reduced_system_local_solvability`,
  `exists_single_constraint_pfem_step_planarRectangleOneTwo`,
  `exists_two_constraint_helfrich_pfem_step_planarRectangleOneTwo`.

## Source correspondence
* `2026_S_arXiv.tex` (`arXiv:2605.11721v1`): Section 6.6
  (`\label{subsec:newton_reduced_system}`, lines 2460--2711) and Sections 7.3 & 7.5
  (lines 3041--3106, 3392--3478).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2605_11721

open Filter Topology Matrix
open scoped Real EuclideanGeometry ContDiff

/-! ### 1. Newton Iteration on the $(K + 1)$-Dimensional Reduced Residual -/

section NewtonIteration
variable {K : ℕ}
section IncrementAndStep
variable (J : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ)
  (R : (Fin (K + 1) → ℝ) → (Fin (K + 1) → ℝ)) (RXi Ξ : Fin (K + 1) → ℝ)
/-- Newton increment $\delta\bm{\Xi} = -\mathbf{J}^{-1} \bm{R}(\bm{\Xi}) \in \mathbb{R}^{K+1}$. -/
noncomputable def newtonIncrement : Fin (K + 1) → ℝ := -(J⁻¹ *ᵥ RXi)
theorem newtonIncrement_def : newtonIncrement J RXi = -(J⁻¹ *ᵥ RXi) := by rfl
@[simp] theorem newtonIncrement_apply (k : Fin (K + 1)) :
    newtonIncrement J RXi k = -(J⁻¹ *ᵥ RXi) k := by rfl
/-- One step $\bm{\Xi}^{(m+1)} = \bm{\Xi}^{(m)} + \delta\bm{\Xi}^{(m)}$ of Newton's method. -/
noncomputable def newtonStep : Fin (K + 1) → ℝ := Ξ + newtonIncrement J (R Ξ)
theorem newtonStep_def : newtonStep J R Ξ = Ξ + newtonIncrement J (R Ξ) := by rfl
@[simp] theorem newtonStep_apply (k : Fin (K + 1)) :
    newtonStep J R Ξ k = Ξ k + newtonIncrement J (R Ξ) k := by rfl
theorem newtonStep_eq_sub : newtonStep J R Ξ = Ξ - J⁻¹ *ᵥ R Ξ := by
  rw [newtonStep_def, newtonIncrement_def, sub_eq_add_neg]
end IncrementAndStep
theorem mulVec_newtonIncrement {J : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ} (hJ : IsUnit J)
    (RXi : Fin (K + 1) → ℝ) : J *ᵥ newtonIncrement J RXi = -RXi := by
  rw [newtonIncrement_def, ← normalGeomResponse_def]; exact mulVec_normalGeomResponse hJ RXi
theorem eq_newtonIncrement_iff {J : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ} (hJ : IsUnit J)
    {RXi δΞ : Fin (K + 1) → ℝ} : J *ᵥ δΞ = -RXi ↔ δΞ = newtonIncrement J RXi := by
  rw [newtonIncrement_def, ← normalGeomResponse_def]; exact eq_normalGeomResponse_iff hJ
theorem mulVec_newtonStep_sub {J : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ} (hJ : IsUnit J)
    (R : (Fin (K + 1) → ℝ) → (Fin (K + 1) → ℝ)) (Ξ : Fin (K + 1) → ℝ) :
    J *ᵥ (newtonStep J R Ξ - Ξ) = -R Ξ := by
  rw [newtonStep_def, add_sub_cancel_left, mulVec_newtonIncrement hJ]
theorem newtonStep_eq_self_iff {J : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ} (hJ : IsUnit J)
    (R : (Fin (K + 1) → ℝ) → (Fin (K + 1) → ℝ)) (Ξ : Fin (K + 1) → ℝ) :
    newtonStep J R Ξ = Ξ ↔ R Ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h0 ↦ by simp [newtonStep_def, newtonIncrement_def, h0]⟩
  have hm := mulVec_newtonStep_sub hJ R Ξ
  rw [h, sub_self, mulVec_zero] at hm; exact neg_eq_zero.mp hm.symm
/-- Cold-start Newton initial guess $\bm{\Xi}^{(0)} = (r_{\mathrm{g}}^n, 0, \ldots, 0)^\top$. -/
def newtonInitialGuess (rgn : ℝ) : Fin (K + 1) → ℝ := Fin.cons rgn 0
theorem newtonInitialGuess_def (rgn : ℝ) :
    newtonInitialGuess (K := K) rgn = Fin.cons rgn 0 := by rfl
@[simp] theorem newtonInitialGuess_zero (rgn : ℝ) :
    newtonInitialGuess (K := K) rgn 0 = rgn := by rfl
@[simp] theorem newtonInitialGuess_succ (rgn : ℝ) (i : Fin K) :
    newtonInitialGuess (K := K) rgn i.succ = 0 := by rfl
theorem newtonInitialGuess_zero_ne_zero {rgn : ℝ} (hrgn : rgn ≠ 0) :
    newtonInitialGuess (K := K) rgn 0 ≠ 0 := hrgn
end NewtonIteration

/-! ### 2. Explicit Jacobian Entries and Rigorous Fréchet / Partial Derivatives -/

section ReducedJacobian
variable {N K : ℕ}
/-- Continuous linear functional representing a nodal Fréchet gradient on $\mathbb{R}^{2N}$. -/
noncomputable def nodalGradCLM (g : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (Fin N → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δx ↦ ∑ j : Fin N, inner ℝ (g j) (δx j)
      map_add' := fun _ _ ↦ by simp_rw [Pi.add_apply, inner_add_right, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp_rw [Pi.smul_apply, real_inner_smul_right, RingHom.id_apply, smul_eq_mul,
          Finset.mul_sum] }
@[simp] theorem nodalGradCLM_apply (g δx : Fin N → EuclideanSpace ℝ (Fin 2)) :
    nodalGradCLM g δx = ∑ j : Fin N, inner ℝ (g j) (δx j) := by rfl
/-- Projected nodal constraint gradient $[\widetilde{\mathbf{G}}_{i,h}]_j =
\langle \mathbf{g}_j, \bm{\nu}_j \rangle$. -/
noncomputable def projectedConstraintGrad (gradC ν : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Fin N → ℝ := fun j ↦ inner ℝ (gradC j) (ν j)
theorem projectedConstraintGrad_def (gradC ν : Fin N → EuclideanSpace ℝ (Fin 2)) :
    projectedConstraintGrad gradC ν = fun j ↦ inner ℝ (gradC j) (ν j) := by rfl
@[simp] theorem projectedConstraintGrad_apply (gradC ν : Fin N → EuclideanSpace ℝ (Fin 2))
    (j : Fin N) : projectedConstraintGrad gradC ν j = inner ℝ (gradC j) (ν j) := by rfl
section JacobianEntries
variable (dt Sg : ℝ) (Fg : Fin N → ℝ) (G : Fin K → Fin N → ℝ) (Vg : Fin N → ℝ)
  (Vc : Fin K → Fin N → ℝ)
/-- Scalar constraint-velocity pairing $B_i(\bm{\Xi}) = \mathbf{G}_{i,h}^\top \mathbf{V}_\nu$. -/
noncomputable def constraintActionScalar (i : Fin K) (Ξ : Fin (K + 1) → ℝ) : ℝ :=
  dotProduct (G i) (synthesizedNormalVel Sg Vg Vc Ξ)
theorem constraintActionScalar_def (i : Fin K) (Ξ : Fin (K + 1) → ℝ) :
    constraintActionScalar Sg G Vg Vc i Ξ =
      dotProduct (G i) (synthesizedNormalVel Sg Vg Vc Ξ) := by rfl
/-- Closed-form partial derivative $\partial R_0 / \partial r(\bm{\Xi})$. -/
noncomputable def jacobianR0DerivR (Ξ : Fin (K + 1) → ℝ) : ℝ :=
  1 / dt - (1 / (2 * Sg ^ 2)) * dotProduct Fg Vg +
    ∑ i : Fin K, (Ξ i.succ / (2 * Ξ 0 ^ 2)) * constraintActionScalar Sg G Vg Vc i Ξ -
    ∑ i : Fin K, (Ξ i.succ / (2 * Ξ 0 * Sg)) * dotProduct (G i) Vg
theorem jacobianR0DerivR_def (Ξ : Fin (K + 1) → ℝ) :
    jacobianR0DerivR dt Sg Fg G Vg Vc Ξ = 1 / dt - (1 / (2 * Sg ^ 2)) * dotProduct Fg Vg +
      ∑ i : Fin K, (Ξ i.succ / (2 * Ξ 0 ^ 2)) * constraintActionScalar Sg G Vg Vc i Ξ -
      ∑ i : Fin K, (Ξ i.succ / (2 * Ξ 0 * Sg)) * dotProduct (G i) Vg := by rfl
/-- Closed-form partial derivative $\partial R_0 / \partial \lambda_j(\bm{\Xi})$. -/
noncomputable def jacobianR0DerivLambda (j : Fin K) (Ξ : Fin (K + 1) → ℝ) : ℝ :=
  -(1 / (2 * Sg)) * dotProduct Fg (Vc j) -
    (1 / (2 * Ξ 0)) * constraintActionScalar Sg G Vg Vc j Ξ -
    ∑ i : Fin K, (Ξ i.succ / (2 * Ξ 0)) * dotProduct (G i) (Vc j)
theorem jacobianR0DerivLambda_def (j : Fin K) (Ξ : Fin (K + 1) → ℝ) :
    jacobianR0DerivLambda Sg Fg G Vg Vc j Ξ = -(1 / (2 * Sg)) * dotProduct Fg (Vc j) -
      (1 / (2 * Ξ 0)) * constraintActionScalar Sg G Vg Vc j Ξ -
      ∑ i : Fin K, (Ξ i.succ / (2 * Ξ 0)) * dotProduct (G i) (Vc j) := by rfl
end JacobianEntries
/-- Closed-form partial derivative $\partial R_i / \partial r$. -/
noncomputable def jacobianConstraintDerivR (dt Sg : ℝ) (Gtilde Vg : Fin N → ℝ) : ℝ :=
  (dt / Sg) * dotProduct Gtilde Vg
theorem jacobianConstraintDerivR_def (dt Sg : ℝ) (Gtilde Vg : Fin N → ℝ) :
    jacobianConstraintDerivR dt Sg Gtilde Vg = (dt / Sg) * dotProduct Gtilde Vg := by rfl
/-- Closed-form partial derivative $\partial R_i / \partial \lambda_j$. -/
noncomputable def jacobianConstraintDerivLambda (dt : ℝ) (Gtilde : Fin N → ℝ)
    (Vc : Fin K → Fin N → ℝ) (j : Fin K) : ℝ := dt * dotProduct Gtilde (Vc j)
theorem jacobianConstraintDerivLambda_def (dt : ℝ) (Gtilde : Fin N → ℝ)
    (Vc : Fin K → Fin N → ℝ) (j : Fin K) :
    jacobianConstraintDerivLambda dt Gtilde Vc j = dt * dotProduct Gtilde (Vc j) := by rfl
section JacobianMatrix
variable (dt Sg : ℝ) (Fg : Fin N → ℝ) (G : Fin K → Fin N → ℝ) (Vg : Fin N → ℝ)
  (Vc Gtilde : Fin K → Fin N → ℝ) (Ξ : Fin (K + 1) → ℝ)
/-- Exact $(K + 1) \times (K + 1)$ Jacobian matrix $\mathbf{J}(\bm{\Xi})$ of `reducedResidual`. -/
noncomputable def reducedJacobian : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of (Fin.cases (Fin.cases (jacobianR0DerivR dt Sg Fg G Vg Vc Ξ)
      (fun j ↦ jacobianR0DerivLambda Sg Fg G Vg Vc j Ξ))
    (fun i ↦ Fin.cases (jacobianConstraintDerivR dt Sg (Gtilde i) Vg)
      (fun j ↦ jacobianConstraintDerivLambda dt (Gtilde i) Vc j)))
theorem reducedJacobian_def : reducedJacobian dt Sg Fg G Vg Vc Gtilde Ξ =
    Matrix.of (Fin.cases (Fin.cases (jacobianR0DerivR dt Sg Fg G Vg Vc Ξ)
        (fun j ↦ jacobianR0DerivLambda Sg Fg G Vg Vc j Ξ))
      (fun i ↦ Fin.cases (jacobianConstraintDerivR dt Sg (Gtilde i) Vg)
        (fun j ↦ jacobianConstraintDerivLambda dt (Gtilde i) Vc j))) := by rfl
@[simp] theorem reducedJacobian_zero_zero :
    reducedJacobian dt Sg Fg G Vg Vc Gtilde Ξ 0 0 = jacobianR0DerivR dt Sg Fg G Vg Vc Ξ := by rfl
@[simp] theorem reducedJacobian_zero_succ (j : Fin K) :
    reducedJacobian dt Sg Fg G Vg Vc Gtilde Ξ 0 j.succ =
      jacobianR0DerivLambda Sg Fg G Vg Vc j Ξ := by rfl
@[simp] theorem reducedJacobian_succ_zero (i : Fin K) :
    reducedJacobian dt Sg Fg G Vg Vc Gtilde Ξ i.succ 0 =
      jacobianConstraintDerivR dt Sg (Gtilde i) Vg := by rfl
@[simp] theorem reducedJacobian_succ_succ (i j : Fin K) :
    reducedJacobian dt Sg Fg G Vg Vc Gtilde Ξ i.succ j.succ =
      jacobianConstraintDerivLambda dt (Gtilde i) Vc j := by rfl
end JacobianMatrix
section VelocityDerivs
variable (Sg : ℝ) (Vg : Fin N → ℝ) (Vc : Fin K → Fin N → ℝ)
/-- Continuous linear map $\bm{\Xi} \mapsto \mathbf{V}_\nu(\bm{\Xi})$ and Fréchet derivative. -/
noncomputable def synthesizedNormalVelCLM : (Fin (K + 1) → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := synthesizedNormalVel Sg Vg Vc
      map_add' := fun _ _ ↦ by
        ext k; simp only [synthesizedNormalVel_apply, Pi.add_apply, add_div, add_mul,
          Finset.sum_add_distrib]; ring
      map_smul' := fun _ _ ↦ by
        ext k; simp only [synthesizedNormalVel_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_add, Finset.mul_sum]
        exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring) }
@[simp] theorem synthesizedNormalVelCLM_apply (Ξ : Fin (K + 1) → ℝ) :
    synthesizedNormalVelCLM Sg Vg Vc Ξ = synthesizedNormalVel Sg Vg Vc Ξ := by rfl
theorem hasFDerivAt_synthesizedNormalVel (Ξ : Fin (K + 1) → ℝ) :
    HasFDerivAt (synthesizedNormalVel Sg Vg Vc) (synthesizedNormalVelCLM Sg Vg Vc) Ξ :=
  (synthesizedNormalVelCLM Sg Vg Vc).hasFDerivAt
private lemma synthesizedNormalVel_single_zero :
    synthesizedNormalVel Sg Vg Vc (Pi.single 0 1) = (1 / Sg) • Vg := by
  ext m; simp [synthesizedNormalVel_apply, div_eq_inv_mul]
private lemma synthesizedNormalVel_single_succ (j : Fin K) :
    synthesizedNormalVel Sg Vg Vc (Pi.single j.succ 1) = Vc j := by
  ext m; simp [synthesizedNormalVel_apply, Pi.single_apply]
end VelocityDerivs
private lemma clm_pi_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ : (Fin (K + 1) → ℝ) →L[ℝ] E} (h0 : L₁ (Pi.single 0 1) = L₂ (Pi.single 0 1))
    (hs : ∀ j : Fin K, L₁ (Pi.single j.succ 1) = L₂ (Pi.single j.succ 1)) : L₁ = L₂ :=
  ContinuousLinearMap.ext fun δΞ ↦ by
    have hδ : δΞ = ∑ k : Fin (K + 1), δΞ k • Pi.single k (1 : ℝ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    rw [hδ, map_sum, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul]; exact congrArg (δΞ k • ·) (Fin.cases h0 hs k)
private lemma hasDerivAt_affine_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin (K + 1) → ℝ) → E} {f' : (Fin (K + 1) → ℝ) →L[ℝ] E} {g : ℝ → Fin (K + 1) → ℝ}
    (c v : Fin (K + 1) → ℝ) (t₀ : ℝ) (hg : ∀ t, g t = c + t • v) (hf : HasFDerivAt f f' (g t₀)) :
    HasDerivAt (fun t ↦ f (g t)) (f' v) t₀ := by
  have hg' : HasDerivAt g v t₀ := by
    rw [funext hg]; simpa using ((hasDerivAt_id t₀).smul_const v).const_add c
  have hc := hf.comp_hasDerivAt t₀ hg'; rwa [Function.comp_def] at hc
private lemma hasDerivAt_comp_cons_r {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin (K + 1) → ℝ) → E} {f' : (Fin (K + 1) → ℝ) →L[ℝ] E} {r : ℝ} {lam : Fin K → ℝ}
    (hf : HasFDerivAt f f' (Fin.cons r lam)) :
    HasDerivAt (fun t : ℝ ↦ f (Fin.cons t lam)) (f' (Pi.single 0 1)) r :=
  hasDerivAt_affine_comp (Fin.cons 0 lam) (Pi.single 0 1) r
    (fun t ↦ by ext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> simp) hf
private lemma hasDerivAt_comp_cons_lam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin (K + 1) → ℝ) → E} {f' : (Fin (K + 1) → ℝ) →L[ℝ] E} {r : ℝ} {lam : Fin K → ℝ}
    {j : Fin K} (hf : HasFDerivAt f f' (Fin.cons r (Function.update lam j (lam j)))) :
    HasDerivAt (fun t : ℝ ↦ f (Fin.cons r (Function.update lam j t))) (f' (Pi.single j.succ 1))
      (lam j) :=
  hasDerivAt_affine_comp (Function.update (Fin.cons r lam) j.succ 0) (Pi.single j.succ 1) (lam j)
    (fun t ↦ by ext k; rw [Fin.cons_update]; by_cases hk : k = j.succ <;> simp [hk]) hf
/-- Partial derivatives $\frac{\partial \mathbf{V}_\nu}{\partial r} = \frac{1}{S_{\mathrm{g}}}
\mathbf{V}_{\mathrm{g}}$ and $\frac{\partial \mathbf{V}_\nu}{\partial \lambda_j} = \mathbf{V}_j$. -/
theorem hasDerivAt_synthesizedNormalVel_r (Sg : ℝ) (Vg : Fin N → ℝ) (Vc : Fin K → Fin N → ℝ)
    (r : ℝ) (lam : Fin K → ℝ) :
    HasDerivAt (fun t : ℝ ↦ synthesizedNormalVel Sg Vg Vc (Fin.cons t lam)) ((1 / Sg) • Vg) r :=
  (hasDerivAt_comp_cons_r (hasFDerivAt_synthesizedNormalVel Sg Vg Vc _)).congr_deriv
    (synthesizedNormalVel_single_zero Sg Vg Vc)
theorem hasDerivAt_synthesizedNormalVel_lam (Sg : ℝ) (Vg : Fin N → ℝ) (Vc : Fin K → Fin N → ℝ)
    (r : ℝ) (lam : Fin K → ℝ) (j : Fin K) :
    HasDerivAt (fun t : ℝ ↦ synthesizedNormalVel Sg Vg Vc (Fin.cons r (Function.update lam j t)))
      (Vc j) (lam j) :=
  (hasDerivAt_comp_cons_lam (hasFDerivAt_synthesizedNormalVel Sg Vg Vc _)).congr_deriv
    (synthesizedNormalVel_single_succ Sg Vg Vc j)
private noncomputable def dotProductCLM (w : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := dotProduct w, map_add' := dotProduct_add w
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
@[simp] private lemma dotProductCLM_apply (w u : Fin N → ℝ) : dotProductCLM w u = dotProduct w u :=
  rfl
section SAVResidualDerivs
variable (rgn dt Sg : ℝ) (Fg : Fin N → ℝ) (G : Fin K → Fin N → ℝ) (Vg : Fin N → ℝ)
  (Vc : Fin K → Fin N → ℝ)
/-- Exact Fréchet derivative of `reducedSAVResidual` at $\Xi_0 \neq 0$ (row `0` of $\mathbf{J}$). -/
theorem hasFDerivAt_reducedSAVResidual (Gtilde : Fin K → Fin N → ℝ)
    {Ξ : Fin (K + 1) → ℝ} (hΞ0 : Ξ 0 ≠ 0) :
    HasFDerivAt (reducedSAVResidual rgn dt Sg Fg G Vg Vc)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin (K + 1))).comp
        (reducedJacobian dt Sg Fg G Vg Vc Gtilde Ξ).mulVecLin.toContinuousLinearMap) Ξ := by
  let p0 : (Fin (K + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let B (i : Fin K) : ℝ := constraintActionScalar Sg G Vg Vc i Ξ
  have hp0 : HasFDerivAt (fun x : Fin (K + 1) → ℝ ↦ x 0) p0 Ξ := p0.hasFDerivAt
  have hterm1 : HasFDerivAt (fun x : Fin (K + 1) → ℝ ↦ (x 0 - rgn) / dt) (dt⁻¹ • p0) Ξ := by
    simpa [div_eq_mul_inv] using (hp0.sub_const rgn).mul_const dt⁻¹
  let Lfg := (dotProductCLM Fg).comp (synthesizedNormalVelCLM Sg Vg Vc)
  have hterm2 : HasFDerivAt
      (fun x ↦ (1 / (2 * Sg)) * dotProduct Fg (synthesizedNormalVel Sg Vg Vc x))
      ((1 / (2 * Sg)) • Lfg) Ξ := Lfg.hasFDerivAt.const_mul (1 / (2 * Sg))
  have hinv0 : HasFDerivAt (fun x : Fin (K + 1) → ℝ ↦ (x 0)⁻¹) ((-(Ξ 0 ^ 2)⁻¹) • p0) Ξ :=
    HasDerivAt.comp_hasFDerivAt Ξ (hasDerivAt_inv hΞ0) hp0
  let LBi (i : Fin K) := (dotProductCLM (G i)).comp (synthesizedNormalVelCLM Sg Vg Vc)
  have hsum : HasFDerivAt (fun x : Fin (K + 1) → ℝ ↦
      ∑ i : Fin K, (x i.succ / (2 * x 0)) * dotProduct (G i) (synthesizedNormalVel Sg Vg Vc x))
      (∑ i : Fin K, ((Ξ i.succ * ((2 : ℝ)⁻¹ * (Ξ 0)⁻¹)) • LBi i +
        B i • (((2 : ℝ)⁻¹ * (Ξ 0)⁻¹) • ContinuousLinearMap.proj i.succ +
          Ξ i.succ • ((2 : ℝ)⁻¹ • ((-(Ξ 0 ^ 2)⁻¹) • p0))))) Ξ := by
    have hsum_eq : (fun x : Fin (K + 1) → ℝ ↦
        ∑ i : Fin K, (x i.succ / (2 * x 0)) * dotProduct (G i) (synthesizedNormalVel Sg Vg Vc x)) =
        ∑ i : Fin K, fun x ↦ (x i.succ * ((2 : ℝ)⁻¹ * (x 0)⁻¹)) * LBi i x := by
      ext x; simp only [Finset.sum_apply, LBi, ContinuousLinearMap.comp_apply, dotProductCLM_apply,
        synthesizedNormalVelCLM_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq]; refine HasFDerivAt.sum fun i _ ↦ ?_
    have hcoef : HasFDerivAt (fun x : Fin (K + 1) → ℝ ↦ x i.succ * ((2 : ℝ)⁻¹ * (x 0)⁻¹))
        (Ξ i.succ • ((2 : ℝ)⁻¹ • ((-(Ξ 0 ^ 2)⁻¹) • p0)) +
          ((2 : ℝ)⁻¹ * (Ξ 0)⁻¹) • ContinuousLinearMap.proj i.succ) Ξ :=
      (ContinuousLinearMap.proj i.succ).hasFDerivAt.mul (hinv0.const_mul (2 : ℝ)⁻¹)
    have hprod := hcoef.mul (LBi i).hasFDerivAt
    have hfn : ((fun x : Fin (K + 1) → ℝ ↦ x i.succ * ((2 : ℝ)⁻¹ * (x 0)⁻¹)) * ⇑(LBi i)) =
        fun x ↦ x i.succ * ((2 : ℝ)⁻¹ * (x 0)⁻¹) * LBi i x := rfl
    rw [hfn] at hprod
    exact hprod.congr_fderiv (by ext δΞ; simp [B, constraintActionScalar_def, LBi]; ring)
  have hall : HasFDerivAt (reducedSAVResidual rgn dt Sg Fg G Vg Vc) _ Ξ :=
    ((hterm1.sub hterm2).sub hsum).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ reducedSAVResidual_def rgn dt Sg Fg G Vg Vc x)
  refine hall.congr_fderiv (clm_pi_ext ?_ fun j ↦ ?_)
  · simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_apply, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply,
      mulVec, dotProduct_single, mul_one, reducedJacobian_zero_zero, jacobianR0DerivR_def,
      p0, Lfg, LBi, dotProductCLM_apply, synthesizedNormalVelCLM_apply,
      synthesizedNormalVel_single_zero, dotProduct_smul, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_zero, zero_add]
    have hs : ∑ i : Fin K, (Ξ i.succ * ((2 : ℝ)⁻¹ * (Ξ 0)⁻¹) * (1 / Sg * (G i ⬝ᵥ Vg)) +
        B i * (Ξ i.succ * ((2 : ℝ)⁻¹ * -(Ξ 0 ^ 2)⁻¹))) =
        ∑ i : Fin K, (Ξ i.succ / (2 * Ξ 0 * Sg)) * (G i ⬝ᵥ Vg) -
          ∑ i : Fin K, (Ξ i.succ / (2 * Ξ 0 ^ 2)) * B i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [B, div_eq_mul_inv, mul_inv]; ring
    rw [hs]; simp only [B, div_eq_mul_inv, mul_inv]; ring
  · simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_apply, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply,
      mulVec, dotProduct_single, mul_one, reducedJacobian_zero_succ, jacobianR0DerivLambda_def,
      p0, Lfg, LBi, dotProductCLM_apply, synthesizedNormalVelCLM_apply,
      synthesizedNormalVel_single_succ, smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm,
      mul_zero, add_zero, zero_sub]
    let e : Fin (K + 1) → ℝ := Pi.single j.succ 1
    have h1 : ∑ i : Fin K, Ξ i.succ * ((2 : ℝ)⁻¹ * (Ξ 0)⁻¹) * (G i ⬝ᵥ Vc j) =
        ∑ i : Fin K, (Ξ i.succ / (2 * Ξ 0)) * (G i ⬝ᵥ Vc j) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp only [div_eq_mul_inv, mul_inv]
    have h2 : ∑ i : Fin K, B i * ((2 : ℝ)⁻¹ * (Ξ 0)⁻¹ * e i.succ) = (1 / (2 * Ξ 0)) * B j := by
      have hsingle : ∀ i : Fin K, e i.succ = if i = j then 1 else 0 := fun i ↦ by
        simp [e, Pi.single_apply, Fin.succ_inj]
      simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, div_eq_mul_inv, mul_inv]; ring
    rw [Finset.sum_add_distrib, h1, h2]; simp only [B]; ring
/-- Partial derivatives of `reducedSAVResidual` with respect to $r$ and $\lambda_j$. -/
theorem hasDerivAt_reducedSAVResidual_r {r : ℝ} (hr : r ≠ 0) (lam : Fin K → ℝ) :
    HasDerivAt (fun t : ℝ ↦ reducedSAVResidual rgn dt Sg Fg G Vg Vc (Fin.cons t lam))
      (jacobianR0DerivR dt Sg Fg G Vg Vc (Fin.cons r lam)) r := by
  simpa [mulVec, dotProduct_single] using hasDerivAt_comp_cons_r
    (hasFDerivAt_reducedSAVResidual rgn dt Sg Fg G Vg Vc (fun _ ↦ 0) (by simpa using hr))
theorem hasDerivAt_reducedSAVResidual_lam {r : ℝ} (hr : r ≠ 0) (lam : Fin K → ℝ) (j : Fin K) :
    HasDerivAt (fun t ↦
        reducedSAVResidual rgn dt Sg Fg G Vg Vc (Fin.cons r (Function.update lam j t)))
      (jacobianR0DerivLambda Sg Fg G Vg Vc j (Fin.cons r lam)) (lam j) := by
  simpa [mulVec, dotProduct_single] using hasDerivAt_comp_cons_lam
    (hasFDerivAt_reducedSAVResidual rgn dt Sg Fg G Vg Vc (fun _ ↦ 0) (by simpa using hr))
end SAVResidualDerivs
section FullResidualDerivs
variable (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (ν τ : Fin N → EuclideanSpace ℝ (Fin 2))
  (C : Fin K → Polygon (EuclideanSpace ℝ (Fin 2)) N → ℝ) (rgn dt Sg : ℝ)
  (Fg : Fin N → ℝ) (G : Fin K → Fin N → ℝ) (Vg : Fin N → ℝ) (Vc : Fin K → Fin N → ℝ)
  (VτNext : Fin N → ℝ) (gradC : Fin K → Fin N → EuclideanSpace ℝ (Fin 2))
omit rgn in
/-- Exact Fréchet derivative of the $i$-th constraint residual (row `i.succ` of $\mathbf{J}$). -/
theorem hasFDerivAt_constraintResidual (Ξ : Fin (K + 1) → ℝ) (i : Fin K)
    (hCi : HasFDerivAt (fun verts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ C i ⟨verts⟩)
      (nodalGradCLM (gradC i)) (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext Ξ).vertices) :
    HasFDerivAt (fun x ↦ C i (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext x))
      ((ContinuousLinearMap.proj (R := ℝ) i.succ).comp (reducedJacobian dt Sg Fg G Vg Vc
        (fun m ↦ projectedConstraintGrad (gradC m) ν) Ξ).mulVecLin.toContinuousLinearMap) Ξ := by
  let Lk (k : Fin N) : (Fin (K + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    dt • (((ContinuousLinearMap.proj (R := ℝ) k).comp
      (synthesizedNormalVelCLM Sg Vg Vc)).smulRight (ν k))
  have hverts : HasFDerivAt (fun x ↦ (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext x).vertices)
      (ContinuousLinearMap.pi Lk) Ξ := hasFDerivAt_pi'' fun k ↦ by
    have hk : (fun x ↦ (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext x).vertices k) =
        fun x ↦ (poly k + dt • (VτNext k • τ k)) + Lk k x := by
      ext x; rw [intermediatePolygon_vertices]
      simp only [Lk, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        synthesizedNormalVelCLM_apply, smul_add]
      rw [add_assoc, add_comm (dt • (VτNext k • τ k)), ← add_assoc]
    rw [ContinuousLinearMap.proj_pi, hk]; exact (Lk k).hasFDerivAt.const_add _
  have hcomp := hCi.comp Ξ hverts; rw [Function.comp_def] at hcomp
  refine hcomp.congr_fderiv (clm_pi_ext ?_ fun j ↦ ?_)
  · simp only [ContinuousLinearMap.comp_apply, nodalGradCLM_apply, ContinuousLinearMap.pi_apply,
      Lk, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      synthesizedNormalVelCLM_apply, synthesizedNormalVel_single_zero, Pi.smul_apply, smul_eq_mul,
      real_inner_smul_right, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec,
      dotProduct_single, mul_one, reducedJacobian_succ_zero, jacobianConstraintDerivR_def]
    simp only [dotProduct, projectedConstraintGrad_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [ContinuousLinearMap.comp_apply, nodalGradCLM_apply, ContinuousLinearMap.pi_apply,
      Lk, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      synthesizedNormalVelCLM_apply, synthesizedNormalVel_single_succ, real_inner_smul_right,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec, dotProduct_single, mul_one,
      reducedJacobian_succ_succ, jacobianConstraintDerivLambda_def]
    simp only [dotProduct, projectedConstraintGrad_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- **Exact Fréchet derivative of the $(K + 1)$-dimensional reduced residual**: whenever
$\Xi_0 \neq 0$ and each constraint $C_i$ has nodal Fréchet gradient `gradC i`, `reducedResidual`
is Fréchet differentiable at $\bm{\Xi}$ with derivative `reducedJacobian`. -/
theorem hasFDerivAt_reducedResidual {Ξ : Fin (K + 1) → ℝ} (hΞ0 : Ξ 0 ≠ 0)
    (hC : ∀ i : Fin K, HasFDerivAt (fun verts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ C i ⟨verts⟩)
      (nodalGradCLM (gradC i)) (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext Ξ).vertices) :
    HasFDerivAt (reducedResidual poly ν τ C rgn dt Sg Fg G Vg Vc VτNext)
      (reducedJacobian dt Sg Fg G Vg Vc
        (fun i ↦ projectedConstraintGrad (gradC i) ν) Ξ).mulVecLin.toContinuousLinearMap Ξ := by
  refine hasFDerivAt_pi'' (Fin.cases ?_ fun i ↦ ?_)
  · simpa [reducedResidual_zero] using hasFDerivAt_reducedSAVResidual rgn dt Sg Fg G Vg Vc
      (fun m ↦ projectedConstraintGrad (gradC m) ν) hΞ0
  · simpa [reducedResidual_succ] using hasFDerivAt_constraintResidual poly ν τ C dt Sg Fg G Vg Vc
      VτNext gradC Ξ i (hC i)
omit rgn Fg G in
/-- Partial derivatives of the $i$-th constraint residual with respect to $r$ and $\lambda_j$. -/
theorem hasDerivAt_constraintResidual_r (r : ℝ) (lam : Fin K → ℝ) (i : Fin K)
    (hCi : HasFDerivAt (fun verts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ C i ⟨verts⟩)
      (nodalGradCLM (gradC i))
      (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext (Fin.cons r lam)).vertices) :
    HasDerivAt (fun t : ℝ ↦ C i (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext (Fin.cons t lam)))
      (jacobianConstraintDerivR dt Sg (projectedConstraintGrad (gradC i) ν) Vg) r := by
  simpa [mulVec, dotProduct_single] using hasDerivAt_comp_cons_r
    (hasFDerivAt_constraintResidual poly ν τ C dt Sg 0 (fun _ ↦ 0) Vg Vc VτNext gradC _ i hCi)
omit rgn Fg G in
theorem hasDerivAt_constraintResidual_lam (r : ℝ) (lam : Fin K → ℝ) (i j : Fin K)
    (hCi : HasFDerivAt (fun verts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ C i ⟨verts⟩)
      (nodalGradCLM (gradC i))
      (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext (Fin.cons r lam)).vertices) :
    HasDerivAt (fun t : ℝ ↦ C i
        (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext (Fin.cons r (Function.update lam j t))))
      (jacobianConstraintDerivLambda dt (projectedConstraintGrad (gradC i) ν) Vc j) (lam j) := by
  have hCi' : HasFDerivAt (fun verts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ C i ⟨verts⟩)
      (nodalGradCLM (gradC i)) (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext
        (Fin.cons r (Function.update lam j (lam j)))).vertices := by simpa using hCi
  simpa [mulVec, dotProduct_single] using hasDerivAt_comp_cons_lam
    (hasFDerivAt_constraintResidual poly ν τ C dt Sg 0 (fun _ ↦ 0) Vg Vc VτNext gradC _ i hCi')
end FullResidualDerivs
/-- **Discrete $H^{-1}$ Jacobian invariance**: when normal response vectors are computed in
`discreteZeroMeanSubspace m` against `dualZeroMeanProj m`, the synthesized normal velocity remains
in `discreteZeroMeanSubspace m` and `reducedResidual` has the exact same `reducedJacobian`. -/
theorem hasFDerivAt_reducedResidual_hMinusOne (m : Fin N → ℝ) {Mν : Matrix (Fin N) (Fin N) ℝ}
    (hMν : ∀ u ∈ discreteZeroMeanSubspace m, u ≠ 0 → 0 < dotProduct u (Mν *ᵥ u))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (ν τ : Fin N → EuclideanSpace ℝ (Fin 2))
    (C : Fin K → Polygon (EuclideanSpace ℝ (Fin 2)) N → ℝ) (rgn dt Sg : ℝ)
    (Fg : Fin N → ℝ) (G : Fin K → Fin N → ℝ) (VτNext : Fin N → ℝ)
    (gradC : Fin K → Fin N → EuclideanSpace ℝ (Fin 2)) {Ξ : Fin (K + 1) → ℝ} (hΞ0 : Ξ 0 ≠ 0)
    (hC : ∀ i : Fin K, HasFDerivAt (fun verts : Fin N → EuclideanSpace ℝ (Fin 2) ↦ C i ⟨verts⟩)
      (nodalGradCLM (gradC i)) (intermediatePolygon poly ν τ dt Sg
        (subspaceResponse (discreteZeroMeanSubspace m) hMν (dualZeroMeanProj m Fg))
        (fun i ↦ subspaceResponse (discreteZeroMeanSubspace m) hMν (dualZeroMeanProj m (G i)))
        VτNext Ξ).vertices) :
    let Vg := subspaceResponse (discreteZeroMeanSubspace m) hMν (dualZeroMeanProj m Fg)
    let Vc := fun i ↦ subspaceResponse (discreteZeroMeanSubspace m) hMν (dualZeroMeanProj m (G i))
    synthesizedNormalVel Sg Vg Vc Ξ ∈ discreteZeroMeanSubspace m ∧
      HasFDerivAt (reducedResidual poly ν τ C rgn dt Sg Fg G Vg Vc VτNext)
        (reducedJacobian dt Sg Fg G Vg Vc
          (fun i ↦ projectedConstraintGrad (gradC i) ν) Ξ).mulVecLin.toContinuousLinearMap Ξ :=
  ⟨synthesizedNormalVel_mem_subspace Sg (subspaceResponse_mem _ hMν _)
      (fun _ ↦ subspaceResponse_mem _ hMν _) Ξ,
    hasFDerivAt_reducedResidual poly ν τ C rgn dt Sg Fg G _ _ VτNext gradC hΞ0 hC⟩
end ReducedJacobian

/-! ### 3. Local Solvability and Smooth Dependence via the Implicit Function Theorem -/

section LocalSolvability
private lemma isInvertible_mulVecLin_clm {K : ℕ} {J : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ}
    (hJ : IsUnit J) : (J.mulVecLin.toContinuousLinearMap).IsInvertible := by
  have hdet : IsUnit J.det := (isUnit_iff_isUnit_det J).mp hJ
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := (J⁻¹).mulVecLin.toContinuousLinearMap)
    (by ext x k; simp [mulVec_mulVec, J.mul_nonsing_inv hdet])
    (by ext x k; simp [mulVec_mulVec, J.nonsing_inv_mul hdet])
/-- **Local well-posedness and smooth parameter dependence of the $(K + 1)$-dimensional reduced
nonlinear system** via the implicit function theorem around a root $(p_0, \bm{\Xi}_0)$ with
invertible Jacobian $\mathbf{J}$. -/
theorem reduced_system_local_solvability
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {K : ℕ} {m : ℕ∞ω}
    (hm : m ≠ 0) {R : P → (Fin (K + 1) → ℝ) → (Fin (K + 1) → ℝ)} {p₀ : P} {Ξ₀ : Fin (K + 1) → ℝ}
    {J : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ} (hroot : R p₀ Ξ₀ = 0)
    (hsmooth : ContDiffAt ℝ m (Function.uncurry R) (p₀, Ξ₀))
    (hfderiv : HasFDerivAt (R p₀) J.mulVecLin.toContinuousLinearMap Ξ₀) (hJ : IsUnit J) :
    ∃ sol : P → (Fin (K + 1) → ℝ),
      ContDiffAt ℝ m sol p₀ ∧ sol p₀ = Ξ₀ ∧ (∀ᶠ p in 𝓝 p₀, R p (sol p) = 0) ∧
        ∀ᶠ q : P × (Fin (K + 1) → ℝ) in 𝓝 (p₀, Ξ₀), R q.1 q.2 = 0 ↔ q.2 = sol q.1 := by
  have hpart : HasFDerivAt (R p₀)
      (fderiv ℝ (Function.uncurry R) (p₀, Ξ₀) ∘L .inr ℝ P (Fin (K + 1) → ℝ)) Ξ₀ := by
    simpa [Function.comp_def] using
      (hsmooth.differentiableAt hm).hasFDerivAt.comp Ξ₀ (hasFDerivAt_prodMk_right p₀ Ξ₀)
  have hinv : (fderiv ℝ (Function.uncurry R) (p₀, Ξ₀) ∘L .inr ℝ P (Fin (K + 1) → ℝ)).IsInvertible :=
    (hpart.unique hfderiv) ▸ isInvertible_mulVecLin_clm hJ
  refine ⟨hsmooth.implicitFunction hm hinv, hsmooth.contDiffAt_implicitFunction hm hinv,
    hsmooth.implicitFunction_apply_self hm hinv, ?_, ?_⟩
  · filter_upwards [hsmooth.eventually_apply_implicitFunction hm hinv] with p hp
    simpa [hroot] using hp
  · filter_upwards [hsmooth.eventually_apply_eq_iff_implicitFunction hm hinv] with ⟨p, Ξ⟩ hq
    simpa [Function.uncurry, hroot, eq_comm] using hq
end LocalSolvability

/-! ### 4. Concrete Constrained Polygonal PFEM Instantiations (`K = 1` and `K = 2`) -/

section ConcretePolygonalInstantiations
/-- Weighted nodal-normal displacement constraint functional on $N$-gons relative to `polyRef`. -/
noncomputable def linearNormalConstraint {N : ℕ} (w : Fin N → ℝ)
    (ν : Fin N → EuclideanSpace ℝ (Fin 2)) (polyRef poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    ℝ := ∑ j : Fin N, w j * inner ℝ (poly j - polyRef j) (ν j)
theorem linearNormalConstraint_def {N : ℕ} (w : Fin N → ℝ)
    (ν : Fin N → EuclideanSpace ℝ (Fin 2)) (polyRef poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    linearNormalConstraint w ν polyRef poly =
      ∑ j : Fin N, w j * inner ℝ (poly j - polyRef j) (ν j) := by rfl
@[simp] theorem linearNormalConstraint_self {N : ℕ} (w : Fin N → ℝ)
    (ν : Fin N → EuclideanSpace ℝ (Fin 2)) (polyRef : Polygon (EuclideanSpace ℝ (Fin 2)) N) :
    linearNormalConstraint w ν polyRef polyRef = 0 := by simp [linearNormalConstraint_def]
theorem hasFDerivAt_linearNormalConstraint {N : ℕ} (w : Fin N → ℝ)
    (ν : Fin N → EuclideanSpace ℝ (Fin 2)) (polyRef : Polygon (EuclideanSpace ℝ (Fin 2)) N)
    (verts₀ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun verts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
        linearNormalConstraint w ν polyRef ⟨verts⟩) (nodalGradCLM (fun j ↦ w j • ν j)) verts₀ := by
  have heq : (fun verts : Fin N → EuclideanSpace ℝ (Fin 2) ↦
        linearNormalConstraint w ν polyRef ⟨verts⟩) = fun verts ↦
      nodalGradCLM (fun j ↦ w j • ν j) verts - ∑ j : Fin N, w j * inner ℝ (polyRef j) (ν j) := by
    ext verts; simp only [linearNormalConstraint_def, nodalGradCLM_apply, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm (ν _) (verts _), mul_sub,
      Finset.sum_sub_distrib]
  rw [heq]; exact (nodalGradCLM (fun j ↦ w j • ν j)).hasFDerivAt.sub_const _
private lemma projectedConstraintGrad_smul_normal {N : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N} (hreg : IsRegularPolygonCurve poly)
    (w : Fin N → ℝ) : projectedConstraintGrad (fun j ↦ w j • polygonalNodalNormal poly j)
      (polygonalNodalNormal poly) = w := by
  ext j; rw [projectedConstraintGrad_apply, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hreg.norm_polygonalNodalNormal j, one_pow, mul_one]
private lemma rect_lumpedMass_mulVec (u : Fin 4 → ℝ) :
    lumpedMassMatrix Polygon.planarRectangleOneTwo *ᵥ u = (3 : ℝ) • u := by
  ext j; rw [lumpedMassMatrix_def, mulVec_diagonal, lumpedMassVec_planarRectangleOneTwo]; simp
private lemma rect_stiffness_e0 :
    stiffnessMatrix Polygon.planarRectangleOneTwo *ᵥ (![1, 1, 1, 1] : Fin 4 → ℝ) = 0 :=
  (stiffnessMatrix_mulVec_eq_zero_iff hasNondegenerateEdges_planarRectangleOneTwo _).mpr
    ⟨1, by ext j; fin_cases j <;> rfl⟩
private lemma rect_stiffness_mulVec (u : Fin 4 → ℝ) :
    stiffnessMatrix Polygon.planarRectangleOneTwo *ᵥ u = (periodicDiffMatrix 4)ᵀ *ᵥ fun k ↦
      (Polygon.planarRectangleOneTwo.edgeLength k)⁻¹ * (periodicDiffMatrix 4 *ᵥ u) k := by
  rw [stiffnessMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1; ext k; rw [mulVec_diagonal]
private lemma rect_stiffness_e2 :
    stiffnessMatrix Polygon.planarRectangleOneTwo *ᵥ (![1, -1, 1, -1] : Fin 4 → ℝ) =
      (3 / 2 : ℝ) • (![1, -1, 1, -1] : Fin 4 → ℝ) := by
  rw [rect_stiffness_mulVec]; ext j; simp only [mulVec, dotProduct, transpose_apply,
    periodicDiffMatrix_apply, Polygon.edgeLength_planarRectangleOneTwo, Fin.sum_univ_four]
  fin_cases j <;> simp [finRotate_apply] <;> norm_num
private lemma rect_stiffness_e3 :
    stiffnessMatrix Polygon.planarRectangleOneTwo *ᵥ (![1, -1, -1, 1] : Fin 4 → ℝ) =
      ![1, -1, -1, 1] := by
  rw [rect_stiffness_mulVec]; ext j; simp only [mulVec, dotProduct, transpose_apply,
    periodicDiffMatrix_apply, Polygon.edgeLength_planarRectangleOneTwo, Fin.sum_univ_four]
  fin_cases j <;> simp [finRotate_apply] <;> norm_num
private lemma rect_tangent_mesh_e2 :
    let poly := Polygon.planarRectangleOneTwo
    let Mτ := lumpedMassMatrix poly + (1 : ℝ) • stiffnessMatrix poly
    let Fm : Fin 4 → ℝ := ![-(9 / 2 : ℝ), 9 / 2, -(9 / 2), 9 / 2]
    let Vm := tangentMeshResponse Mτ Fm; let rm := meshSAVUpdate 10 1 1 Fm Vm
    Fm ≠ 0 ∧ Vm = ![1, -1, 1, -1] ∧ rm = 1 ∧ synthesizedTangentVel rm 1 Vm ≠ 0 := by
  intro poly Mτ Fm Vm rm
  have hMτ : Mτ.PosDef := (posDef_lumpedMassMatrix
    hasNondegenerateEdges_planarRectangleOneTwo).add_posSemidef
    ((posSemidef_stiffnessMatrix poly).smul zero_le_one)
  let e₂ : Fin 4 → ℝ := ![1, -1, 1, -1]
  have hFm : Fm ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [Fm] at h0
  have hVm : Vm = e₂ := by
    symm; rw [← eq_tangentMeshResponse_iff hMτ.isUnit]
    change (lumpedMassMatrix poly + (1 : ℝ) • stiffnessMatrix poly) *ᵥ e₂ = -Fm
    rw [add_mulVec, one_smul, rect_lumpedMass_mulVec, rect_stiffness_e2]
    ext k; fin_cases k <;> norm_num [e₂, Fm]
  have hrm : rm = 1 := by
    change meshSAVUpdate 10 1 1 Fm Vm = 1; rw [hVm, meshSAVUpdate_def, meshSAVDenom_def]
    simp [dotProduct, Fin.sum_univ_four, Fm, e₂]; norm_num
  refine ⟨hFm, hVm, hrm, ?_⟩
  rw [hrm, hVm]; intro h0; have hc := congrFun h0 0; simp [synthesizedTangentVel_apply, e₂] at hc
private lemma rect_linearNormal_root_fderiv {K : ℕ} (rgn : ℝ) (Fg : Fin 4 → ℝ)
    (G wVec : Fin K → Fin 4 → ℝ) (Vg : Fin 4 → ℝ) (Vc : Fin K → Fin 4 → ℝ) (Vτ : Fin 4 → ℝ)
    {Ξ : Fin (K + 1) → ℝ} (hΞ0 : Ξ 0 ≠ 0) (hR0 : reducedSAVResidual rgn 1 1 Fg G Vg Vc Ξ = 0) :
    let poly := Polygon.planarRectangleOneTwo
    let ν := polygonalNodalNormal poly; let τ := polygonalNodalTangent poly
    let polyNext := intermediatePolygon poly ν τ 1 1 Vg Vc Vτ Ξ
    let C := fun i p ↦ linearNormalConstraint (wVec i) ν polyNext p
    let gradC := fun i j ↦ wVec i j • ν j
    reducedResidual poly ν τ C rgn 1 1 Fg G Vg Vc Vτ Ξ = 0 ∧
      HasFDerivAt (reducedResidual poly ν τ C rgn 1 1 Fg G Vg Vc Vτ)
        (reducedJacobian 1 1 Fg G Vg Vc (fun i ↦ projectedConstraintGrad (gradC i) ν)
          Ξ).mulVecLin.toContinuousLinearMap Ξ ∧
      (fun i : Fin K ↦ projectedConstraintGrad (gradC i) ν) = wVec := by
  intro poly ν τ polyNext C gradC
  refine ⟨(reducedResidual_eq_zero_iff ..).mpr
      ⟨hR0, fun i ↦ linearNormalConstraint_self (wVec i) ν polyNext⟩,
    hasFDerivAt_reducedResidual poly ν τ C rgn 1 1 Fg G Vg Vc Vτ gradC hΞ0
      (fun i ↦ hasFDerivAt_linearNormalConstraint (wVec i) ν polyNext _), ?_⟩
  ext i j; exact congrFun
    (projectedConstraintGrad_smul_normal isRegularPolygonCurve_planarRectangleOneTwo (wVec i)) j

/-- **Single-constraint ($K = 1$, reduced dimension $2$) polygonal PFEM instantiation** on
`Polygon.planarRectangleOneTwo` ($N = 4$, $1 < Q_{\mathrm{mesh}}$), verifying exact reduced root,
nonsingular $2 \times 2$ Jacobian, `IsFullyDiscreteDualSAVStep`, and strict dual-SAV decay. -/
theorem exists_single_constraint_pfem_step_planarRectangleOneTwo :
    let poly := Polygon.planarRectangleOneTwo
    let ν := polygonalNodalNormal poly; let τ := polygonalNodalTangent poly
    let Aν := lumpedMassMatrix poly; let Dν := stiffnessMatrix poly; let Mν := Aν + (1 : ℝ) • Dν
    ∃ (Fg Fm : Fin 4 → ℝ) (G : Fin 1 → Fin 4 → ℝ)
      (C : Fin 1 → Polygon (EuclideanSpace ℝ (Fin 2)) 4 → ℝ)
      (gradC : Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 2)) (rgn rmn : ℝ) (Ξ : Fin 2 → ℝ),
      1 < meshQualityRatio poly ∧ Fm ≠ 0 ∧ Ξ 0 ≠ 0 ∧ Ξ 1 ≠ 0 ∧
        let Vg := normalGeomResponse Mν Fg; let Vc := normalConstraintResponse Mν G
        let Vm := tangentMeshResponse Mν Fm; let rm := meshSAVUpdate rmn 1 1 Fm Vm
        let Vτ := synthesizedTangentVel rm 1 Vm; let Vν := synthesizedNormalVel 1 Vg Vc Ξ
        let polyNext := intermediatePolygon poly ν τ 1 1 Vg Vc Vτ Ξ
        reducedResidual poly ν τ C rgn 1 1 Fg G Vg Vc Vτ Ξ = 0 ∧
          HasFDerivAt (reducedResidual poly ν τ C rgn 1 1 Fg G Vg Vc Vτ)
            (reducedJacobian 1 1 Fg G Vg Vc (fun i ↦ projectedConstraintGrad (gradC i) ν)
              Ξ).mulVecLin.toContinuousLinearMap Ξ ∧
          IsUnit
            (reducedJacobian 1 1 Fg G Vg Vc (fun i ↦ projectedConstraintGrad (gradC i) ν) Ξ) ∧
          IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aν Dν Fg Fm G C 1 1 rgn rmn 1
            Vν Vτ (Ξ 0) rm (Fin.tail Ξ) polyNext ∧
          Vν ≠ 0 ∧ Vτ ≠ 0 ∧ Ξ 0 ^ 2 < rgn ^ 2 ∧ rm ^ 2 < rmn ^ 2 := by
  intro poly ν τ Aν Dν Mν
  have hAν : Aν.PosDef := posDef_lumpedMassMatrix hasNondegenerateEdges_planarRectangleOneTwo
  have hDν : Dν.PosSemidef := posSemidef_stiffnessMatrix poly
  have hMν : Mν.PosDef := hAν.add_posSemidef (hDν.smul zero_le_one)
  obtain ⟨hFg_ne, hVm, hrm, hVτ_ne⟩ := rect_tangent_mesh_e2
  let e₀ : Fin 4 → ℝ := ![1, 1, 1, 1]; let e₂ : Fin 4 → ℝ := ![1, -1, 1, -1]
  let Fg : Fin 4 → ℝ := ![-(9 / 2 : ℝ), 9 / 2, -(9 / 2), 9 / 2]
  let G : Fin 1 → Fin 4 → ℝ := fun _ ↦ ![-3, -3, -3, -3]; let Ξ : Fin 2 → ℝ := ![1, 1]
  set Vg := normalGeomResponse Mν Fg; set Vc := normalConstraintResponse Mν G
  have hVg : Vg = e₂ := by dsimp only [Vg]; rwa [normalGeomResponse_def, ← tangentMeshResponse_def]
  have hVc : Vc = fun _ ↦ e₀ := by
    have h0 : Vc 0 = e₀ := by
      symm; rw [← eq_normalConstraintResponse_iff hMν.isUnit]
      change (Aν + (1 : ℝ) • Dν) *ᵥ e₀ = -G 0
      rw [add_mulVec, one_smul, rect_lumpedMass_mulVec, rect_stiffness_e0, add_zero]
      ext k; fin_cases k <;> norm_num [e₀, G]
    ext i j; fin_cases i; exact congrFun h0 j
  let Vm := tangentMeshResponse Mν Fg; let rm := meshSAVUpdate 10 1 1 Fg Vm
  let Vτ := synthesizedTangentVel rm 1 Vm; let wVec : Fin 1 → Fin 4 → ℝ := fun _ ↦ e₀
  have hR0 : reducedSAVResidual 16 1 1 Fg G Vg Vc Ξ = 0 := by
    rw [hVg, hVc, reducedSAVResidual_def]
    simp [dotProduct, Fin.sum_univ_four, Fg, G, e₀, e₂, Ξ]; norm_num
  obtain ⟨hroot, hfd, hGt⟩ :=
    rect_linearNormal_root_fderiv 16 Fg G wVec Vg Vc Vτ (by simp [Ξ]) hR0
  have hJ : IsUnit (reducedJacobian 1 1 Fg G Vg Vc wVec Ξ) := by
    have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
    rw [hVg, hVc, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two, h1,
      reducedJacobian_zero_zero, reducedJacobian_zero_succ, reducedJacobian_succ_zero,
      reducedJacobian_succ_succ]
    simp [jacobianR0DerivR_def, jacobianR0DerivLambda_def, jacobianConstraintDerivR_def,
      jacobianConstraintDerivLambda_def, constraintActionScalar_def, dotProduct,
      Fin.sum_univ_four, Fg, G, wVec, e₀, e₂, Ξ]; norm_num
  have hdiss := algorithm_one_step_dissipation hAν hDν hAν hDν zero_lt_one zero_lt_one zero_lt_one
    (by simp [Ξ]) hroot
  have hVν_ne : synthesizedNormalVel 1 Vg Vc Ξ ≠ 0 := fun h0 ↦ by
    rw [hVg, hVc] at h0; simpa [synthesizedNormalVel_apply, e₀, e₂, Ξ] using congrFun h0 0
  refine ⟨Fg, Fg, G, _, _, 16, 10, Ξ, one_lt_meshQualityRatio_planarRectangleOneTwo, hFg_ne,
    by simp [Ξ], by simp [Ξ], hroot, hfd, hGt.symm ▸ hJ, hdiss.1, hVν_ne, hVτ_ne, by norm_num [Ξ],
    by change rm ^ 2 < 10 ^ 2; rw [show rm = _ from hrm]; norm_num⟩

/-- **Two-constraint Helfrich-type ($K = 2$, reduced dimension $3$) polygonal PFEM instantiation**
on `Polygon.planarRectangleOneTwo` ($N = 4$) with fourth-order `biharmonicStabMatrix` normal
stabilization, verifying exact reduced root, nonsingular $3 \times 3$ Jacobian, and SAV decay. -/
theorem exists_two_constraint_helfrich_pfem_step_planarRectangleOneTwo :
    let poly := Polygon.planarRectangleOneTwo
    let ν := polygonalNodalNormal poly; let τ := polygonalNodalTangent poly
    let Aν := lumpedMassMatrix poly; let Kmat := stiffnessMatrix poly
    let Dν := biharmonicStabMatrix 1 Aν Kmat
    let Mν := Aν + (1 : ℝ) • Dν; let Mτ := Aν + (1 : ℝ) • Kmat
    ∃ (Fg Fm : Fin 4 → ℝ) (G : Fin 2 → Fin 4 → ℝ)
      (C : Fin 2 → Polygon (EuclideanSpace ℝ (Fin 2)) 4 → ℝ)
      (gradC : Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) (rgn rmn : ℝ) (Ξ : Fin 3 → ℝ),
      Module.finrank ℝ (Fin 3 → ℝ) = 3 ∧ 1 < meshQualityRatio poly ∧ Fm ≠ 0 ∧ Ξ 0 ≠ 0 ∧
        let Vg := normalGeomResponse Mν Fg; let Vc := normalConstraintResponse Mν G
        let Vm := tangentMeshResponse Mτ Fm; let rm := meshSAVUpdate rmn 1 1 Fm Vm
        let Vτ := synthesizedTangentVel rm 1 Vm; let Vν := synthesizedNormalVel 1 Vg Vc Ξ
        let polyNext := intermediatePolygon poly ν τ 1 1 Vg Vc Vτ Ξ
        reducedResidual poly ν τ C rgn 1 1 Fg G Vg Vc Vτ Ξ = 0 ∧
          HasFDerivAt (reducedResidual poly ν τ C rgn 1 1 Fg G Vg Vc Vτ)
            (reducedJacobian 1 1 Fg G Vg Vc (fun i ↦ projectedConstraintGrad (gradC i) ν)
              Ξ).mulVecLin.toContinuousLinearMap Ξ ∧
          IsUnit
            (reducedJacobian 1 1 Fg G Vg Vc (fun i ↦ projectedConstraintGrad (gradC i) ν) Ξ) ∧
          IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aν Kmat Fg Fm G C 1 1 rgn rmn 1
            Vν Vτ (Ξ 0) rm (Fin.tail Ξ) polyNext ∧
          Vν ≠ 0 ∧ Vτ ≠ 0 ∧ Ξ 0 ^ 2 < rgn ^ 2 ∧ rm ^ 2 < rmn ^ 2 := by
  intro poly ν τ Aν Kmat Dν Mν Mτ
  have hAν : Aν.PosDef := posDef_lumpedMassMatrix hasNondegenerateEdges_planarRectangleOneTwo
  have hKpsd : Kmat.PosSemidef := posSemidef_stiffnessMatrix poly
  have hDν : Dν.PosSemidef := posSemidef_biharmonicStabMatrix zero_le_one hAν hKpsd
  have hMν : Mν.PosDef := hAν.add_posSemidef (hDν.smul zero_le_one)
  obtain ⟨hFm_ne, _, hrm, hVτ_ne⟩ := rect_tangent_mesh_e2
  have hMν_mul (u : Fin 4 → ℝ) : Mν *ᵥ u = (3 : ℝ) • u + (1 / 3 : ℝ) • (Kmat *ᵥ (Kmat *ᵥ u)) := by
    have hdet : IsUnit Aν.det := (isUnit_iff_isUnit_det Aν).mp hAν.isUnit
    have hAinv (w : Fin 4 → ℝ) : Aν⁻¹ *ᵥ w = (1 / 3 : ℝ) • w := by
      have hm : Aν *ᵥ ((1 / 3 : ℝ) • w) = w := by
        rw [mulVec_smul, rect_lumpedMass_mulVec, smul_smul]; norm_num
      simpa [mulVec_mulVec, Aν.nonsing_inv_mul hdet] using congrArg (Aν⁻¹ *ᵥ ·) hm.symm
    change (Aν + (1 : ℝ) • biharmonicStabMatrix 1 Aν Kmat) *ᵥ u = _
    rw [add_mulVec, one_smul, rect_lumpedMass_mulVec, biharmonicStabMatrix_def, one_smul,
      Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hAinv, mulVec_smul]
  let e₀ : Fin 4 → ℝ := ![1, 1, 1, 1]; let e₂ : Fin 4 → ℝ := ![1, -1, 1, -1]
  let e₃ : Fin 4 → ℝ := ![1, -1, -1, 1]; let wVec : Fin 2 → Fin 4 → ℝ := ![e₀, e₃]
  let Fg : Fin 4 → ℝ := ![-(15 / 4 : ℝ), 15 / 4, -(15 / 4), 15 / 4]
  let Fm : Fin 4 → ℝ := ![-(9 / 2 : ℝ), 9 / 2, -(9 / 2), 9 / 2]
  let G : Fin 2 → Fin 4 → ℝ := ![![-3, -3, -3, -3], ![-(10 / 3 : ℝ), 10 / 3, 10 / 3, -(10 / 3)]]
  set Vg := normalGeomResponse Mν Fg; set Vc := normalConstraintResponse Mν G
  have hVg : Vg = e₂ := by
    symm; rw [← eq_normalGeomResponse_iff hMν.isUnit, hMν_mul, rect_stiffness_e2, mulVec_smul,
      rect_stiffness_e2, smul_smul, smul_smul]; ext k; fin_cases k <;> norm_num [e₂, Fg]
  have hVc0 : Vc 0 = e₀ := by
    symm; rw [← eq_normalConstraintResponse_iff hMν.isUnit, hMν_mul, rect_stiffness_e0,
      mulVec_zero, smul_zero, add_zero]; ext k; fin_cases k <;> norm_num [e₀, G]
  have hVc1 : Vc 1 = e₃ := by
    symm; rw [← eq_normalConstraintResponse_iff hMν.isUnit, hMν_mul, rect_stiffness_e3,
      rect_stiffness_e3]; ext k; fin_cases k <;> norm_num [e₃, G]
  have hVc : Vc = wVec := by
    ext i j; fin_cases i <;> [exact congrFun hVc0 j; exact congrFun hVc1 j]
  let Vm := tangentMeshResponse Mτ Fm; let rm := meshSAVUpdate 10 1 1 Fm Vm
  let Vτ := synthesizedTangentVel rm 1 Vm; let Ξ : Fin 3 → ℝ := ![4, 1, 3]
  have hR0 : reducedSAVResidual (101 / 2) 1 1 Fg G Vg Vc Ξ = 0 := by
    rw [hVg, hVc, reducedSAVResidual_def]
    simp [dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, Fg, G, wVec, e₀, e₂, e₃, Ξ]; norm_num
  obtain ⟨hroot, hfd, hGt⟩ :=
    rect_linearNormal_root_fderiv (101 / 2) Fg G wVec Vg Vc Vτ (by simp [Ξ]) hR0
  have hJ : IsUnit (reducedJacobian 1 1 Fg G Vg Vc wVec Ξ) := by
    have h1 : (1 : Fin 3) = Fin.succ 0 := rfl; have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
    rw [hVg, hVc, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_three]
    simp only [h1, h2, reducedJacobian_zero_zero, reducedJacobian_zero_succ,
      reducedJacobian_succ_zero, reducedJacobian_succ_succ]
    simp [jacobianR0DerivR_def, jacobianR0DerivLambda_def, jacobianConstraintDerivR_def,
      jacobianConstraintDerivLambda_def, constraintActionScalar_def, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_four, Fg, G, wVec, e₀, e₂, e₃, Ξ]; norm_num
  have hdiss := algorithm_one_step_dissipation hAν hDν hAν hKpsd zero_lt_one zero_lt_one
    zero_lt_one (by simp [Ξ]) hroot
  have hVν_ne : synthesizedNormalVel 1 Vg Vc Ξ ≠ 0 := fun h0 ↦ by
    rw [hVg, hVc] at h0; have hc := congrFun h0 0
    simp [synthesizedNormalVel_apply, Fin.sum_univ_two, wVec, e₀, e₂, e₃, Ξ] at hc; norm_num at hc
  refine ⟨Fg, Fm, G, _, _, 101 / 2, 10, Ξ, finrank_reducedUnknownSpace_two,
    one_lt_meshQualityRatio_planarRectangleOneTwo, hFm_ne, by simp [Ξ], hroot, hfd,
    hGt.symm ▸ hJ, hdiss.1, hVν_ne, hVτ_ne, by norm_num [Ξ],
    by change rm ^ 2 < 10 ^ 2; rw [show rm = _ from hrm]; norm_num⟩
end ConcretePolygonalInstantiations

end Papers.arxiv_2605_11721
