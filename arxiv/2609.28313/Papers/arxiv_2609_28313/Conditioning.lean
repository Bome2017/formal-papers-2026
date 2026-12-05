module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Duprez, Vanessa Lleras, Alexei
   Lozinski, Vincent Vigon, Lisl Weynans, "phi-FD, a second order finite difference scheme for
   geometries defined by a level-set function: the Neumann case", arXiv:2609.28313,
   https://arxiv.org/abs/2609.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2609_28313.Scheme

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Matrix Assembly, Row Scaling, Rank Deficiency, and Coupling Bounds for $\varphi$-FD

Formalization of the linear-system formulation and conditioning precautions in Section 2
(`\label{sec:scheme}`, lines 87–119 of `phiFD_neumann.tex`,
`arXiv:2609.28313`):

1. **Matrix assembly and exact equivalence to `\eqref{eq:sys}`**: `phiFDMatrix`, `phiFDRhs`,
   `phiFDMatrix_mulVec_apply`, and `phiFDMatrix_mulVec_eq_phiFDRhs_iff`.
2. **Row normalization invariance (Precaution 1)**: `rowSupNorm`, `supNormBoundaryScale`,
   `diagonal_mulVec_eq_iff`, `normalizedPhiFDMatrix_mulVec_eq_iff`,
   `rowSupNorm_normalizedPhiFDMatrix_bdry`, `rowSupNorm_laplacian_interior`, and
   `rowSupNorm_phiFDMatrix_bdry_le`.
3. **Rank deficiency under shared zero-level coupling (Precaution 2)**:
   `phiFDMatrix_bdry_row_linear_comb`, `phiFDMatrix_det_eq_zero_of_shared_zero`, and
   `not_isUnit_phiFDMatrix_of_shared_zero`.
4. **Geometric `O(h)` coupling bounds**: `norm_gridPt_sub_nearestInteriorNode_eq`,
   `exists_mem_tauCoupledSet_and_norm_le`, and `tauCoupledNode_norm_sub_le_of_compact`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2609_28313

open Filter InnerProductSpace Metric Set
open scoped ContDiff Gradient Matrix

/-! ### 1. Matrix Assembly and Equivalence to `\eqref{eq:sys}` -/

section MatrixAssembly

/-- Extension of `u : ↥Ω → ℝ` by `0` outside `Ω ⊆ ℤ²`. -/
noncomputable def extendByZero (Ω : Set (Fin 2 → ℤ)) (u : ↥Ω → ℝ) (α : Fin 2 → ℤ) : ℝ :=
  @dite _ (α ∈ Ω) (Classical.propDecidable _) (fun hα ↦ u ⟨α, hα⟩) (fun _ ↦ 0)

lemma extendByZero_def (Ω : Set (Fin 2 → ℤ)) (u : ↥Ω → ℝ) : extendByZero Ω u = fun α ↦
    @dite _ (α ∈ Ω) (Classical.propDecidable _) (fun hα ↦ u ⟨α, hα⟩) (fun _ ↦ 0) := by
  unfold extendByZero; rfl

@[simp] lemma extendByZero_of_mem {Ω : Set (Fin 2 → ℤ)} (u : ↥Ω → ℝ) {α : Fin 2 → ℤ}
    (hα : α ∈ Ω) : extendByZero Ω u α = u ⟨α, hα⟩ := by
  classical
  unfold extendByZero; rw [dite_eq_left_of_eq_true (eq_true hα)]

@[simp] lemma extendByZero_of_notMem {Ω : Set (Fin 2 → ℤ)} (u : ↥Ω → ℝ) {α : Fin 2 → ℤ}
    (hα : α ∉ Ω) : extendByZero Ω u α = 0 := by
  classical
  unfold extendByZero; rw [dite_eq_right_of_eq_false (eq_false hα)]

/-- Restriction of a grid function `v : ℤ² → ℝ` to the subtype `↥Ω`. -/
def restrictToSet (Ω : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℝ) : ↥Ω → ℝ := fun α ↦ v α.1

lemma restrictToSet_def (Ω : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℝ) :
    restrictToSet Ω v = fun α ↦ v α.1 := by unfold restrictToSet; rfl

@[simp, grind =] lemma restrictToSet_apply (Ω : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℝ)
    (α : ↥Ω) : restrictToSet Ω v α = v α.1 := by unfold restrictToSet; rfl

lemma extendByZero_restrictToSet_of_mem {Ω : Set (Fin 2 → ℤ)} (v : (Fin 2 → ℤ) → ℝ)
    {α : Fin 2 → ℤ} (hα : α ∈ Ω) : extendByZero Ω (restrictToSet Ω v) α = v α := by
  rw [extendByZero_of_mem _ hα, restrictToSet_apply]

@[simp] lemma restrictToSet_extendByZero {Ω : Set (Fin 2 → ℤ)} (u : ↥Ω → ℝ) :
    restrictToSet Ω (extendByZero Ω u) = u := by
  ext α; rw [restrictToSet_apply, extendByZero_of_mem u α.2]

/-- Canonical grid basis vector `e_β(γ) = δ_{γ,β}` on `ℤ²`. -/
def basisVec (β γ : Fin 2 → ℤ) : ℝ := if γ = β then 1 else 0

lemma basisVec_def (β : Fin 2 → ℤ) :
    basisVec β = fun γ ↦ if γ = β then 1 else 0 := by unfold basisVec; rfl

lemma basisVec_apply (β γ : Fin 2 → ℤ) :
    basisVec β γ = if γ = β then 1 else 0 := by unfold basisVec; rfl

@[simp] lemma basisVec_self (β : Fin 2 → ℤ) : basisVec β β = 1 := by simp [basisVec]

@[simp] lemma basisVec_of_ne {β γ : Fin 2 → ℤ} (h : γ ≠ β) : basisVec β γ = 0 := by
  simp [basisVec, h]

lemma basisVec_nonneg (β γ : Fin 2 → ℤ) : 0 ≤ basisVec β γ := by by_cases h : γ = β <;> simp [h]

lemma basisVec_le_one (β γ : Fin 2 → ℤ) : basisVec β γ ≤ 1 := by by_cases h : γ = β <;> simp [h]

/-- Expansion of `extendByZero Ω u` in the canonical basis `{basisVec β.1}` on `↥Ω`. -/
lemma extendByZero_eq_sum_basisVec {Ω : Set (Fin 2 → ℤ)} [Fintype Ω] (u : ↥Ω → ℝ)
    (γ : Fin 2 → ℤ) : extendByZero Ω u γ = ∑ β : ↥Ω, u β * basisVec β.1 γ := by
  by_cases hγ : γ ∈ Ω
  · rw [extendByZero_of_mem u hγ, Finset.sum_eq_single (⟨γ, hγ⟩ : ↥Ω)
      (fun β _ hne ↦ mul_eq_zero.mpr (Or.inr
        (basisVec_of_ne fun (heq : γ = β.1) ↦ hne (Subtype.ext heq.symm))))
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _))), basisVec_self, mul_one]
  · rw [extendByZero_of_notMem u hγ]
    exact (Finset.sum_eq_zero fun β _ ↦ mul_eq_zero.mpr
      (Or.inr (basisVec_of_ne fun (heq : γ = β.1) ↦ hγ (heq ▸ β.2)))).symm

/-- Specialization of `extendByZero_eq_sum_basisVec` to `γ ∈ omegaH φ h`. -/
lemma extendByZero_omegaH_eq_sum_basisVec {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h : ℝ}
    [Fintype (omegaH φ h)] (u : ↥(omegaH φ h) → ℝ) {γ : Fin 2 → ℤ}
    (hγ : γ ∈ omegaH φ h) :
    extendByZero (omegaH φ h) u γ = ∑ β : ↥(omegaH φ h), u β * basisVec β.1 γ := by
  rw [extendByZero_of_mem u hγ, Finset.sum_eq_single (⟨γ, hγ⟩ : ↥(omegaH φ h))
    (fun β _ hne ↦ mul_eq_zero.mpr (Or.inr
      (basisVec_of_ne fun (heq : γ = β.1) ↦ hne (Subtype.ext heq.symm))))
    (fun hmem ↦ False.elim (hmem (Finset.mem_univ _))), basisVec_self, mul_one]

lemma discreteLaplacian_sum {ι : Type*} [Fintype ι] (h : ℝ) (c : ι → ℝ)
    (v : ι → (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discreteLaplacian h (fun γ ↦ ∑ β : ι, c β * v β γ) α =
      ∑ β : ι, c β * discreteLaplacian h (v β) α := by
  classical
  suffices ∀ s : Finset ι, discreteLaplacian h (fun γ ↦ ∑ β ∈ s, c β * v β γ) α =
      ∑ β ∈ s, c β * discreteLaplacian h (v β) α from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert _ s ha ih =>
      simp only [Finset.sum_insert ha, discreteLaplacian_add, discreteLaplacian_smul, ih]

lemma discretePartial_sum {ι : Type*} [Fintype ι] (Ω : Set (Fin 2 → ℤ))
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) (k : Fin 2) (c : ι → ℝ)
    (v : ι → (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discretePartial Ω α₀ h k (fun γ ↦ ∑ β : ι, c β * v β γ) α =
      ∑ β : ι, c β * discretePartial Ω α₀ h k (v β) α := by
  classical
  suffices ∀ s : Finset ι, discretePartial Ω α₀ h k (fun γ ↦ ∑ β ∈ s, c β * v β γ) α =
      ∑ β ∈ s, c β * discretePartial Ω α₀ h k (v β) α from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert _ s ha ih =>
      simp only [Finset.sum_insert ha, discretePartial_add, discretePartial_smul, ih]

lemma discreteGrad_sum {ι : Type*} [Fintype ι] (Ω : Set (Fin 2 → ℤ))
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) (c : ι → ℝ)
    (v : ι → (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) :
    discreteGrad Ω α₀ h (fun γ ↦ ∑ β : ι, c β * v β γ) α =
      ∑ β : ι, c β • discreteGrad Ω α₀ h (v β) α := by
  ext k; simp [discreteGrad_apply, discretePartial_sum]

lemma inner_discreteGrad_sum_left {ι : Type*} [Fintype ι] (Ω : Set (Fin 2 → ℤ))
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) (c : ι → ℝ)
    (v : ι → (Fin 2 → ℤ) → ℝ) (α : Fin 2 → ℤ) (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪discreteGrad Ω α₀ h (fun γ ↦ ∑ β : ι, c β * v β γ) α, w⟫_ℝ =
      ∑ β : ι, c β * ⟪discreteGrad Ω α₀ h (v β) α, w⟫_ℝ := by
  rw [discreteGrad_sum, sum_inner]
  exact Finset.sum_congr rfl fun _ _ ↦ real_inner_smul_left _ _ _

/-- Interior nodes `γ ∈ Ω_h^{in}` only read `v` on `Ω_h` in `discreteGrad`, independent of
`α₀ γ`. -/
lemma discreteGrad_congr_of_mem_omegaIn {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} {v w : (Fin 2 → ℤ) → ℝ} {γ : Fin 2 → ℤ}
    (hγ : γ ∈ omegaIn φ h) (hvw : ∀ β ∈ omegaH φ h, v β = w β) :
    discreteGrad (omegaH φ h) α₀ h v γ = discreteGrad (omegaH φ h) α₀ h w γ := by
  ext k; simp only [discreteGrad_apply]
  have hp := mem_omegaH_add_unitDir_of_mem_omegaIn φ h hγ k
  have hm := mem_omegaH_sub_unitDir_of_mem_omegaIn φ h hγ k
  rw [discretePartial_centered v hp hm, discretePartial_centered w hp hm, hvw _ hp, hvw _ hm]

/-- Directional Neumann operator `⟪∇_h v_β, ∇_h φ_β⟫` on the computational domain `Ω_h`. -/
noncomputable def gradPhiInner (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) (v : (Fin 2 → ℤ) → ℝ) (β : Fin 2 → ℤ) : ℝ :=
  ⟪discreteGrad (omegaH φ h) α₀ h v β, discreteGrad (omegaH φ h) α₀ h (φ ∘ gridPt h) β⟫_ℝ

lemma gradPhiInner_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h : ℝ) (v : (Fin 2 → ℤ) → ℝ) : gradPhiInner φ α₀ h v = fun β ↦
    ⟪discreteGrad (omegaH φ h) α₀ h v β, discreteGrad (omegaH φ h) α₀ h (φ ∘ gridPt h) β⟫_ℝ :=
  by unfold gradPhiInner; rfl

lemma gradPhiInner_apply (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    (h : ℝ) (v : (Fin 2 → ℤ) → ℝ) (β : Fin 2 → ℤ) : gradPhiInner φ α₀ h v β =
    ⟪discreteGrad (omegaH φ h) α₀ h v β, discreteGrad (omegaH φ h) α₀ h (φ ∘ gridPt h) β⟫_ℝ :=
  by unfold gradPhiInner; rfl

@[simp] lemma gradPhiInner_const (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h c : ℝ) (β : Fin 2 → ℤ) :
    gradPhiInner φ α₀ h (fun _ ↦ c) β = 0 := by simp [gradPhiInner]

@[simp] lemma gradPhiInner_add (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) (v w : (Fin 2 → ℤ) → ℝ) (β : Fin 2 → ℤ) :
    gradPhiInner φ α₀ h (fun γ ↦ v γ + w γ) β =
      gradPhiInner φ α₀ h v β + gradPhiInner φ α₀ h w β := by simp [gradPhiInner, inner_add_left]

@[simp] lemma gradPhiInner_sub (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) (v w : (Fin 2 → ℤ) → ℝ) (β : Fin 2 → ℤ) :
    gradPhiInner φ α₀ h (fun γ ↦ v γ - w γ) β =
      gradPhiInner φ α₀ h v β - gradPhiInner φ α₀ h w β := by simp [gradPhiInner, inner_sub_left]

@[simp] lemma gradPhiInner_smul (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h c : ℝ) (v : (Fin 2 → ℤ) → ℝ) (β : Fin 2 → ℤ) :
    gradPhiInner φ α₀ h (fun γ ↦ c * v γ) β = c * gradPhiInner φ α₀ h v β := by
  simp [gradPhiInner, real_inner_smul_left]

lemma gradPhiInner_sum {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) (c : ι → ℝ)
    (v : ι → (Fin 2 → ℤ) → ℝ) (β : Fin 2 → ℤ) :
    gradPhiInner φ α₀ h (fun γ ↦ ∑ i : ι, c i * v i γ) β =
      ∑ i : ι, c i * gradPhiInner φ α₀ h (v i) β := by
  simpa only [gradPhiInner_apply] using inner_discreteGrad_sum_left (omegaH φ h) α₀ h c v β
    (discreteGrad (omegaH φ h) α₀ h (φ ∘ gridPt h) β)

/-- Assembled `N × N` matrix of the $\varphi$-FD system `\eqref{eq:sys}` indexed by
`↥(omegaH φ h)`. -/
noncomputable def phiFDMatrix (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) : Matrix ↥(omegaH φ h) ↥(omegaH φ h) ℝ :=
  Matrix.of fun α β ↦ @ite _ (α.1 ∈ omegaIn φ h) (Classical.propDecidable _)
    (-discreteLaplacian h (basisVec β.1) α.1 + basisVec β.1 α.1)
    (φ (gridPt h α.1) * gradPhiInner φ α₀ h (basisVec β.1) (α₀ α.1) -
      φ (gridPt h (α₀ α.1)) * gradPhiInner φ α₀ h (basisVec β.1) α.1)

lemma phiFDMatrix_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) : phiFDMatrix φ α₀ h = Matrix.of fun α β ↦
    @ite _ (α.1 ∈ omegaIn φ h) (Classical.propDecidable _)
      (-discreteLaplacian h (basisVec β.1) α.1 + basisVec β.1 α.1)
      (φ (gridPt h α.1) * gradPhiInner φ α₀ h (basisVec β.1) (α₀ α.1) -
        φ (gridPt h (α₀ α.1)) * gradPhiInner φ α₀ h (basisVec β.1) α.1) := by
  unfold phiFDMatrix; rfl

lemma phiFDMatrix_apply (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) (α β : ↥(omegaH φ h)) :
    phiFDMatrix φ α₀ h α β = @ite _ (α.1 ∈ omegaIn φ h) (Classical.propDecidable _)
      (-discreteLaplacian h (basisVec β.1) α.1 + basisVec β.1 α.1)
      (φ (gridPt h α.1) * gradPhiInner φ α₀ h (basisVec β.1) (α₀ α.1) -
        φ (gridPt h (α₀ α.1)) * gradPhiInner φ α₀ h (basisVec β.1) α.1) := by
  unfold phiFDMatrix; rfl

lemma phiFDMatrix_apply_of_mem_omegaIn {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} {α β : ↥(omegaH φ h)}
    (hα : α.1 ∈ omegaIn φ h) :
    phiFDMatrix φ α₀ h α β = -discreteLaplacian h (basisVec β.1) α.1 + basisVec β.1 α.1 := by
  classical
  unfold phiFDMatrix; simp only [Matrix.of_apply]; split_ifs; rfl

lemma phiFDMatrix_apply_of_mem_bdryOmega {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} {α β : ↥(omegaH φ h)}
    (hα : α.1 ∈ bdryOmega φ h) : phiFDMatrix φ α₀ h α β =
      φ (gridPt h α.1) * gradPhiInner φ α₀ h (basisVec β.1) (α₀ α.1) -
        φ (gridPt h (α₀ α.1)) * gradPhiInner φ α₀ h (basisVec β.1) α.1 := by
  classical
  have hnot := not_mem_omegaIn_of_mem_bdryOmega φ h hα
  unfold phiFDMatrix; simp only [Matrix.of_apply]; split_ifs; rfl

/-- Right-hand side vector of the $\varphi$-FD linear system `\eqref{eq:sys}` on
`↥(omegaH φ h)`. -/
noncomputable def phiFDRhs (φ g f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) : ↥(omegaH φ h) → ℝ := fun α ↦
  @ite _ (α.1 ∈ omegaIn φ h) (Classical.propDecidable _) (f (gridPt h α.1))
    (φ (gridPt h α.1) * discreteBoundaryData (omegaH φ h) α₀ h g φ (α₀ α.1) -
      φ (gridPt h (α₀ α.1)) * discreteBoundaryData (omegaH φ h) α₀ h g φ α.1)

lemma phiFDRhs_def (φ g f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) : phiFDRhs φ g f α₀ h = fun α ↦
    @ite _ (α.1 ∈ omegaIn φ h) (Classical.propDecidable _) (f (gridPt h α.1))
      (φ (gridPt h α.1) * discreteBoundaryData (omegaH φ h) α₀ h g φ (α₀ α.1) -
        φ (gridPt h (α₀ α.1)) * discreteBoundaryData (omegaH φ h) α₀ h g φ α.1) := by
  unfold phiFDRhs; rfl

lemma phiFDRhs_apply (φ g f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) (α : ↥(omegaH φ h)) :
    phiFDRhs φ g f α₀ h α = @ite _ (α.1 ∈ omegaIn φ h) (Classical.propDecidable _)
      (f (gridPt h α.1))
      (φ (gridPt h α.1) * discreteBoundaryData (omegaH φ h) α₀ h g φ (α₀ α.1) -
        φ (gridPt h (α₀ α.1)) * discreteBoundaryData (omegaH φ h) α₀ h g φ α.1) := by
  unfold phiFDRhs; rfl

lemma phiFDRhs_apply_of_mem_omegaIn {φ g f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} {α : ↥(omegaH φ h)}
    (hα : α.1 ∈ omegaIn φ h) : phiFDRhs φ g f α₀ h α = f (gridPt h α.1) := by
  classical
  unfold phiFDRhs; split_ifs; rfl

lemma phiFDRhs_apply_of_mem_bdryOmega {φ g f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} {α : ↥(omegaH φ h)}
    (hα : α.1 ∈ bdryOmega φ h) : phiFDRhs φ g f α₀ h α =
      φ (gridPt h α.1) * discreteBoundaryData (omegaH φ h) α₀ h g φ (α₀ α.1) -
        φ (gridPt h (α₀ α.1)) * discreteBoundaryData (omegaH φ h) α₀ h g φ α.1 := by
  classical
  have hnot := not_mem_omegaIn_of_mem_bdryOmega φ h hα
  unfold phiFDRhs; split_ifs; rfl

/-- Matrix-vector action `(phiFDMatrix φ α₀ h *ᵥ u) α` equals the LHS operator of
`\eqref{eq:sys}` applied to `extendByZero (omegaH φ h) u`. -/
theorem phiFDMatrix_mulVec_apply (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) [Fintype (omegaH φ h)]
    (u : ↥(omegaH φ h) → ℝ) (α : ↥(omegaH φ h)) :
    (phiFDMatrix φ α₀ h *ᵥ u) α = @ite _ (α.1 ∈ omegaIn φ h) (Classical.propDecidable _)
      (-discreteLaplacian h (extendByZero (omegaH φ h) u) α.1 + extendByZero (omegaH φ h) u α.1)
      (φ (gridPt h α.1) * gradPhiInner φ α₀ h (extendByZero (omegaH φ h) u) (α₀ α.1) -
        φ (gridPt h (α₀ α.1)) * gradPhiInner φ α₀ h (extendByZero (omegaH φ h) u) α.1) := by
  classical
  have hext : extendByZero (omegaH φ h) u = fun γ ↦ ∑ β : ↥(omegaH φ h), u β * basisVec β.1 γ :=
    funext fun γ ↦ extendByZero_eq_sum_basisVec u γ
  rw [Matrix.mulVec_apply_eq_sum]
  by_cases hα : α.1 ∈ omegaIn φ h
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hα)]
    have hsum : (∑ β : ↥(omegaH φ h), phiFDMatrix φ α₀ h α β * u β) = ∑ β : ↥(omegaH φ h),
        (-(u β * discreteLaplacian h (basisVec β.1) α.1) + u β * basisVec β.1 α.1) :=
      Finset.sum_congr rfl fun β _ ↦ by rw [phiFDMatrix_apply_of_mem_omegaIn hα]; ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← discreteLaplacian_sum h u (fun β ↦ basisVec β.1) α.1, ← hext, ← congr_fun hext α.1]
  · have hbd : α.1 ∈ bdryOmega φ h := (mem_omegaH_iff φ h).mp α.2 |>.resolve_left hα
    rw [ite_eq_right_iff.mpr fun hin ↦ False.elim (hα hin)]
    have hsum : (∑ β : ↥(omegaH φ h), phiFDMatrix φ α₀ h α β * u β) = ∑ β : ↥(omegaH φ h),
        (φ (gridPt h α.1) * (u β * gradPhiInner φ α₀ h (basisVec β.1) (α₀ α.1)) -
          φ (gridPt h (α₀ α.1)) * (u β * gradPhiInner φ α₀ h (basisVec β.1) α.1)) :=
      Finset.sum_congr rfl fun β _ ↦ by rw [phiFDMatrix_apply_of_mem_bdryOmega hbd]; ring
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← gradPhiInner_sum φ α₀ h u (fun β ↦ basisVec β.1) (α₀ α.1),
      ← gradPhiInner_sum φ α₀ h u (fun β ↦ basisVec β.1) α.1, ← hext]

/-- Componentwise difference `(phiFDMatrix φ α₀ h *ᵥ u) α - phiFDRhs φ g f α₀ h α` expressed
via `interiorEquationResidual` and `boundaryEquationResidual` of `extendByZero`. -/
theorem phiFDMatrix_mulVec_sub_phiFDRhs_apply (φ g f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) [Fintype (omegaH φ h)]
    (u : ↥(omegaH φ h) → ℝ) (α : ↥(omegaH φ h)) :
    (phiFDMatrix φ α₀ h *ᵥ u) α - phiFDRhs φ g f α₀ h α =
      @ite _ (α.1 ∈ omegaIn φ h) (Classical.propDecidable _)
        (interiorEquationResidual h f (extendByZero (omegaH φ h) u) α.1)
        (boundaryEquationResidual φ g α₀ h (extendByZero (omegaH φ h) u) α.1) := by
  classical
  rw [phiFDMatrix_mulVec_apply]
  by_cases hα : α.1 ∈ omegaIn φ h
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hα)),
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hα)),
      phiFDRhs_apply_of_mem_omegaIn hα, interiorEquationResidual_apply]
  · have hbd : α.1 ∈ bdryOmega φ h := (mem_omegaH_iff φ h).mp α.2 |>.resolve_left hα
    rw [ite_eq_right_iff.mpr (fun hin ↦ False.elim (hα hin)),
      ite_eq_right_iff.mpr (fun hin ↦ False.elim (hα hin)),
      phiFDRhs_apply_of_mem_bdryOmega hbd, boundaryEquationResidual_apply,
      discreteNeumannResidual_apply, discreteNeumannResidual_apply,
      ← gradPhiInner_apply, ← gradPhiInner_apply]; ring

/-- Equivalence between the matrix equation `phiFDMatrix φ α₀ h *ᵥ restrictToSet (omegaH φ h) v
= phiFDRhs φ g f α₀ h` and vanishing of all interior and boundary residuals in `\eqref{eq:sys}`.
-/
theorem phiFDMatrix_mulVec_eq_phiFDRhs_iff (φ g f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) [Fintype (omegaH φ h)]
    (hα₀ : ∀ α ∈ bdryOmega φ h, α₀ α ∈ omegaIn φ h) (v : (Fin 2 → ℤ) → ℝ) :
    phiFDMatrix φ α₀ h *ᵥ restrictToSet (omegaH φ h) v = phiFDRhs φ g f α₀ h ↔
      (∀ α ∈ omegaIn φ h, interiorEquationResidual h f v α = 0) ∧
        (∀ α ∈ bdryOmega φ h, boundaryEquationResidual φ g α₀ h v α = 0) := by
  let w := extendByZero (omegaH φ h) (restrictToSet (omegaH φ h) v)
  have hw_eq : ∀ β ∈ omegaH φ h, w β = v β := fun _ hβ ↦ extendByZero_restrictToSet_of_mem v hβ
  have hint_eq : ∀ α ∈ omegaIn φ h,
      interiorEquationResidual h f w α = interiorEquationResidual h f v α := fun α hα ↦ by
    have h0 := hw_eq α (mem_omegaH_of_mem_omegaIn φ h hα)
    simp only [interiorEquationResidual_apply]
    rw [discreteLaplacian_congr h0 fun δ hδ ↦
      hw_eq (α + δ) (mem_omegaH_add_of_mem_omegaIn φ h hα hδ), h0]
  have hbd_eq : ∀ α ∈ bdryOmega φ h,
      boundaryEquationResidual φ g α₀ h w α = boundaryEquationResidual φ g α₀ h v α :=
    fun α hα ↦ by
      simp only [boundaryEquationResidual_apply, discreteNeumannResidual_apply]
      rw [discreteGrad_congr_of_mem_omegaIn (hα₀ α hα) hw_eq,
        discreteGrad_congr_on_omegaH (mem_omegaH_of_mem_bdryOmega φ h hα) (hα₀ α hα) hw_eq]
  have hiteL : ∀ {P : Prop} {a b : ℝ},
      P → @ite ℝ P (Classical.propDecidable _) a b = a := fun hP ↦
    (@ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ False.elim (hn hP)
  have hiteR : ∀ {P : Prop} {a b : ℝ},
      ¬P → @ite ℝ P (Classical.propDecidable _) a b = b := fun hnP ↦
    (@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun hP ↦ False.elim (hnP hP)
  have hsub_eq : ∀ α : ↥(omegaH φ h),
      (phiFDMatrix φ α₀ h *ᵥ restrictToSet (omegaH φ h) v) α = phiFDRhs φ g f α₀ h α ↔
        @ite _ (α.1 ∈ omegaIn φ h) (Classical.propDecidable _)
          (interiorEquationResidual h f v α.1)
          (boundaryEquationResidual φ g α₀ h v α.1) = 0 := fun α ↦ by
    rw [← sub_eq_zero, phiFDMatrix_mulVec_sub_phiFDRhs_apply]
    rcases (mem_omegaH_iff φ h).mp α.2 with hα | hα
    · rw [hiteL hα, hiteL hα, hint_eq α.1 hα]
    · have hnot := not_mem_omegaIn_of_mem_bdryOmega φ h hα
      rw [hiteR hnot, hiteR hnot, hbd_eq α.1 hα]
  rw [funext_iff]; simp only [hsub_eq]; constructor
  · intro hmat; refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
    · have h1 := hmat ⟨α, mem_omegaH_of_mem_omegaIn φ h hα⟩; rwa [hiteL hα] at h1
    · have h1 := hmat ⟨α, mem_omegaH_of_mem_bdryOmega φ h hα⟩
      rwa [hiteR (not_mem_omegaIn_of_mem_bdryOmega φ h hα)] at h1
  · rintro ⟨hint, hbd⟩ α; rcases (mem_omegaH_iff φ h).mp α.2 with hα | hα
    · rw [hiteL hα]; exact hint α.1 hα
    · rw [hiteR (not_mem_omegaIn_of_mem_bdryOmega φ h hα)]; exact hbd α.1 hα

end MatrixAssembly

/-! ### 2. Row Normalization Invariance (`Precaution 1`) -/

section RowNormalization

/-- Row sup-norm `max_j |A i j|` of a matrix row (returning `0` when the column index type `n`
is empty). -/
noncomputable def rowSupNorm {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) : ℝ :=
  @dite _ (Nonempty n) (Classical.propDecidable _)
    (fun hn ↦ (Finset.univ : Finset n).sup' (@Finset.univ_nonempty n _ hn) fun j ↦ |A i j|)
    (fun _ ↦ 0)

lemma rowSupNorm_of_nonempty {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m)
    (hn : Nonempty n) : rowSupNorm A i =
      (Finset.univ : Finset n).sup' (@Finset.univ_nonempty n _ hn) fun j ↦ |A i j| := by
  classical
  unfold rowSupNorm; rw [dite_eq_left_of_eq_true (eq_true hn)]

lemma rowSupNorm_of_isEmpty {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m)
    (hn : IsEmpty n) : rowSupNorm A i = 0 := by
  classical
  unfold rowSupNorm; rw [dite_eq_right_of_eq_false (eq_false (not_nonempty_iff.mpr hn))]

lemma abs_entry_le_rowSupNorm {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) (j : n) :
    |A i j| ≤ rowSupNorm A i := by
  rw [rowSupNorm_of_nonempty A i ⟨j⟩]
  exact Finset.le_sup' (fun k : n ↦ |A i k|) (Finset.mem_univ j)

lemma rowSupNorm_nonneg {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    0 ≤ rowSupNorm A i := by
  by_cases hn : Nonempty n
  · obtain ⟨j⟩ := hn; exact (abs_nonneg (A i j)).trans (abs_entry_le_rowSupNorm A i j)
  · rw [rowSupNorm_of_isEmpty A i (not_nonempty_iff.mp hn)]

lemma exists_eq_rowSupNorm {m n : Type*} [Fintype n] [Nonempty n] (A : Matrix m n ℝ) (i : m) :
    ∃ j : n, |A i j| = rowSupNorm A i := by
  have hn : Nonempty n := inferInstance
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (@Finset.univ_nonempty n _ hn)
    (fun k : n ↦ |A i k|)
  exact ⟨j, by rw [rowSupNorm_of_nonempty A i hn, hj]⟩

lemma rowSupNorm_pos_iff {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    0 < rowSupNorm A i ↔ ∃ j : n, A i j ≠ 0 := by
  constructor
  · intro hpos
    have hn : Nonempty n := by
      by_contra hne
      rw [rowSupNorm_of_isEmpty A i (not_nonempty_iff.mp hne)] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨j, hj⟩ := exists_eq_rowSupNorm A i
    exact ⟨j, fun h0 ↦ by rw [h0, abs_zero] at hj; linarith⟩
  · rintro ⟨j, hj⟩; exact lt_of_lt_of_le (abs_pos.mpr hj) (abs_entry_le_rowSupNorm A i j)

lemma rowSupNorm_diagonal_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (w : m → ℝ) (A : Matrix m n ℝ) (i : m) :
    rowSupNorm (Matrix.diagonal w * A) i = |w i| * rowSupNorm A i := by
  by_cases hn : Nonempty n
  · apply le_antisymm
    · rw [rowSupNorm_of_nonempty (Matrix.diagonal w * A) i hn]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [Matrix.diagonal_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_entry_le_rowSupNorm A i j) (abs_nonneg (w i))
    · obtain ⟨j, hj⟩ := exists_eq_rowSupNorm A i
      rw [← hj, ← abs_mul, ← Matrix.diagonal_mul w A i j]
      exact abs_entry_le_rowSupNorm (Matrix.diagonal w * A) i j
  · have he := not_nonempty_iff.mp hn
    rw [rowSupNorm_of_isEmpty _ i he, rowSupNorm_of_isEmpty _ i he, mul_zero]

/-- Row-wise boundary scaling factor (`Precaution 1`): scales every nonzero boundary row by
`h⁻² / rowSupNorm A i` (leaving interior rows and zero boundary rows unscaled by `1`). -/
noncomputable def supNormBoundaryScale (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) [Fintype (omegaH φ h)]
    (i : ↥(omegaH φ h)) : ℝ :=
  @ite _ (i.1 ∈ bdryOmega φ h) (Classical.propDecidable _)
    (@ite _ (rowSupNorm (phiFDMatrix φ α₀ h) i ≠ 0) (Classical.propDecidable _)
      ((h ^ 2)⁻¹ / rowSupNorm (phiFDMatrix φ α₀ h) i) 1) 1

lemma supNormBoundaryScale_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) [Fintype (omegaH φ h)] :
    supNormBoundaryScale φ α₀ h = fun i ↦ @ite _ (i.1 ∈ bdryOmega φ h) (Classical.propDecidable _)
      (@ite _ (rowSupNorm (phiFDMatrix φ α₀ h) i ≠ 0) (Classical.propDecidable _)
        ((h ^ 2)⁻¹ / rowSupNorm (phiFDMatrix φ α₀ h) i) 1) 1 := by
  unfold supNormBoundaryScale; rfl

lemma supNormBoundaryScale_apply (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (h : ℝ) [Fintype (omegaH φ h)] (i : ↥(omegaH φ h)) :
    supNormBoundaryScale φ α₀ h i = @ite _ (i.1 ∈ bdryOmega φ h) (Classical.propDecidable _)
      (@ite _ (rowSupNorm (phiFDMatrix φ α₀ h) i ≠ 0) (Classical.propDecidable _)
        ((h ^ 2)⁻¹ / rowSupNorm (phiFDMatrix φ α₀ h) i) 1) 1 := by
  unfold supNormBoundaryScale; rfl

lemma supNormBoundaryScale_of_mem_bdryOmega_of_ne_zero {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} [Fintype (omegaH φ h)] {i : ↥(omegaH φ h)}
    (hi : i.1 ∈ bdryOmega φ h) (hrow : rowSupNorm (phiFDMatrix φ α₀ h) i ≠ 0) :
    supNormBoundaryScale φ α₀ h i = (h ^ 2)⁻¹ / rowSupNorm (phiFDMatrix φ α₀ h) i := by
  classical
  unfold supNormBoundaryScale; split_ifs; rfl

lemma supNormBoundaryScale_of_notMem_bdryOmega {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} [Fintype (omegaH φ h)]
    {i : ↥(omegaH φ h)} (hi : i.1 ∉ bdryOmega φ h) :
    supNormBoundaryScale φ α₀ h i = 1 := by
  classical
  unfold supNormBoundaryScale; split_ifs; rfl

/-- Left multiplication of a linear system `A *ᵥ u = b` by an invertible diagonal matrix
`Matrix.diagonal w` preserves the exact solution set. -/
theorem diagonal_mulVec_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, w i ≠ 0) (A : Matrix ι ι ℝ) (u b : ι → ℝ) :
    (Matrix.diagonal w * A) *ᵥ u = Matrix.diagonal w *ᵥ b ↔ A *ᵥ u = b := by
  rw [← Matrix.mulVec_mulVec]; constructor
  · intro heq; ext i; have hi := congrFun heq i
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at hi; exact mul_left_cancel₀ (hw i) hi
  · intro heq; rw [heq]

lemma supNormBoundaryScale_ne_zero (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) {h : ℝ} (hh : h ≠ 0) [Fintype (omegaH φ h)]
    (i : ↥(omegaH φ h)) : supNormBoundaryScale φ α₀ h i ≠ 0 := by
  classical
  unfold supNormBoundaryScale; split_ifs with _ hrow
  · exact div_ne_zero (inv_ne_zero (pow_ne_zero 2 hh)) hrow
  · exact one_ne_zero
  · exact one_ne_zero

/-- Row-wise sup-norm boundary normalization leaves the discrete $\varphi$-FD solution
completely unchanged. -/
theorem normalizedPhiFDMatrix_mulVec_eq_iff (φ g f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) {h : ℝ} (hh : h ≠ 0) [Fintype (omegaH φ h)]
    (u : ↥(omegaH φ h) → ℝ) :
    (Matrix.diagonal (supNormBoundaryScale φ α₀ h) * phiFDMatrix φ α₀ h) *ᵥ u =
        Matrix.diagonal (supNormBoundaryScale φ α₀ h) *ᵥ phiFDRhs φ g f α₀ h ↔
      phiFDMatrix φ α₀ h *ᵥ u = phiFDRhs φ g f α₀ h :=
  diagonal_mulVec_eq_iff (supNormBoundaryScale φ α₀ h)
    (supNormBoundaryScale_ne_zero φ α₀ hh) (phiFDMatrix φ α₀ h) u (phiFDRhs φ g f α₀ h)

/-- Every nonzero boundary row normalized by `supNormBoundaryScale` has row sup-norm
identically equal to `h⁻²`, matching the magnitude of the interior Laplacian rows. -/
theorem rowSupNorm_normalizedPhiFDMatrix_bdry (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)) {h : ℝ} (hh : h ≠ 0) [Fintype (omegaH φ h)]
    {i : ↥(omegaH φ h)} (hi : i.1 ∈ bdryOmega φ h)
    (hrow : rowSupNorm (phiFDMatrix φ α₀ h) i ≠ 0) :
    rowSupNorm (Matrix.diagonal (supNormBoundaryScale φ α₀ h) * phiFDMatrix φ α₀ h) i =
      (h ^ 2)⁻¹ := by
  have hpos := lt_of_le_of_ne (rowSupNorm_nonneg _ _) hrow.symm
  have hinv := inv_pos.mpr (sq_pos_of_ne_zero hh)
  rw [rowSupNorm_diagonal_mul, supNormBoundaryScale_of_mem_bdryOmega_of_ne_zero hi hrow,
    abs_of_pos (div_pos hinv hpos), div_mul_cancel₀ _ hrow]

/-- Exact value of `rowSupNorm (phiFDMatrix φ α₀ h) α` on an interior row `α.1 ∈ Ω_h^{in}`. -/
theorem rowSupNorm_phiFDMatrix_interior_eq {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} (hh : 0 < h) [Fintype (omegaH φ h)]
    {α : ↥(omegaH φ h)} (hα : α.1 ∈ omegaIn φ h) :
    rowSupNorm (phiFDMatrix φ α₀ h) α = 4 * (h ^ 2)⁻¹ + 1 := by
  have hne_dir : ∀ δ ∈ unitDirs, α.1 + δ ≠ α.1 := fun δ hδ heq ↦ by
    have hnorm := norm_gridPt_add_unitDir_sub (h := h) (α := α.1) hδ
    rw [heq, sub_self, norm_zero, abs_of_pos hh] at hnorm; linarith
  have hdiag : phiFDMatrix φ α₀ h α α = 4 * (h ^ 2)⁻¹ + 1 := by
    rw [phiFDMatrix_apply_of_mem_omegaIn hα, discreteLaplacian_def]; dsimp only
    rw [basisVec_self, Finset.sum_eq_zero fun δ hδ ↦ basisVec_of_ne (hne_dir δ hδ)]; ring
  apply le_antisymm
  · rw [rowSupNorm_of_nonempty _ α ⟨α⟩]
    refine Finset.sup'_le _ _ fun β _ ↦ ?_
    by_cases hβα : β = α
    · subst hβα; rw [hdiag, abs_of_pos (by positivity)]
    · have hne : α.1 ≠ β.1 := fun h1 ↦ hβα (Subtype.ext h1.symm)
      rw [phiFDMatrix_apply_of_mem_omegaIn hα, discreteLaplacian_def]; dsimp only
      rw [basisVec_of_ne hne, mul_zero, sub_zero, add_zero, abs_neg, abs_div,
        abs_of_pos (sq_pos_of_pos hh)]
      have hsum_le : |∑ δ ∈ unitDirs, basisVec β.1 (α.1 + δ)| ≤ 4 := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun δ _ ↦ basisVec_nonneg β.1 (α.1 + δ))]
        exact (Finset.sum_le_sum fun δ _ ↦ basisVec_le_one β.1 (α.1 + δ)).trans_eq
          (by rw [sum_unitDirs]; norm_num)
      calc |∑ δ ∈ unitDirs, basisVec β.1 (α.1 + δ)| / h ^ 2
          ≤ 4 / h ^ 2 := div_le_div_of_nonneg_right hsum_le (sq_nonneg h)
        _ ≤ 4 * (h ^ 2)⁻¹ + 1 := by linarith [show (4 : ℝ) / h ^ 2 = 4 * (h ^ 2)⁻¹ by ring]
  · rw [← abs_of_pos (by positivity : 0 < 4 * (h ^ 2)⁻¹ + 1), ← hdiag]
    exact abs_entry_le_rowSupNorm (phiFDMatrix φ α₀ h) α α

/-- Interior rows of `phiFDMatrix` have `Θ(h⁻²)` sup-norm in `[(h²)⁻¹, 4(h²)⁻¹ + 1]`. -/
theorem rowSupNorm_laplacian_interior {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} (hh : 0 < h) [Fintype (omegaH φ h)]
    {α : ↥(omegaH φ h)} (hα : α.1 ∈ omegaIn φ h) :
    (h ^ 2)⁻¹ ≤ rowSupNorm (phiFDMatrix φ α₀ h) α ∧
      rowSupNorm (phiFDMatrix φ α₀ h) α ≤ 4 * (h ^ 2)⁻¹ + 1 := by
  rw [rowSupNorm_phiFDMatrix_interior_eq hh hα]
  exact ⟨by linarith [inv_pos.mpr (sq_pos_of_pos hh)], le_rfl⟩

lemma abs_discretePartial_basisVec_le (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    {h : ℝ} (hh : 0 < h) (k : Fin 2) (β γ : Fin 2 → ℤ) :
    |discretePartial Ω α₀ h k (basisVec β) γ| ≤ 2 / h := by
  have hbd : ∀ v : Fin 2 → ℤ, 0 ≤ basisVec β v ∧ basisVec β v ≤ 1 := fun v ↦
    ⟨basisVec_nonneg β v, basisVec_le_one β v⟩
  have h2h : 0 < 2 * h := by positivity
  have hdiv : ∀ x : ℝ, |x| ≤ 4 → |x / (2 * h)| ≤ 2 / h := fun x hx ↦ by
    rw [abs_div, abs_of_pos h2h, div_le_div_iff₀ h2h hh]; nlinarith
  rcases discretePartial_cases Ω k γ with
    ⟨hp, hm⟩ | ⟨hp, hp2, hm⟩ | ⟨hm, hm2, hp⟩ | hIso
  · rw [discretePartial_centered _ hp hm]
    obtain ⟨_, _⟩ := hbd (γ + unitDir k); obtain ⟨_, _⟩ := hbd (γ - unitDir k)
    exact hdiv _ (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [discretePartial_forward _ hp hp2 hm]
    obtain ⟨_, _⟩ := hbd γ; obtain ⟨_, _⟩ := hbd (γ + unitDir k)
    obtain ⟨_, _⟩ := hbd (γ + (2 : ℤ) • unitDir k)
    exact hdiv _ (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [discretePartial_backward _ hm hm2 hp]
    obtain ⟨_, _⟩ := hbd γ; obtain ⟨_, _⟩ := hbd (γ - unitDir k)
    obtain ⟨_, _⟩ := hbd (γ - (2 : ℤ) • unitDir k)
    exact hdiv _ (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [discretePartial_isolated _ hIso]
    obtain ⟨_, _⟩ := hbd (α₀ γ + unitDir k); obtain ⟨_, _⟩ := hbd (α₀ γ - unitDir k)
    exact hdiv _ (abs_le.mpr ⟨by linarith, by linarith⟩)

lemma norm_discreteGrad_basisVec_le (Ω : Set (Fin 2 → ℤ)) (α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ))
    {h : ℝ} (hh : 0 < h) (β γ : Fin 2 → ℤ) :
    ‖discreteGrad Ω α₀ h (basisVec β) γ‖ ≤ 2 * Real.sqrt 2 / h := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ k : Fin 2, ‖discreteGrad Ω α₀ h (basisVec β) γ k‖ ^ 2) ≤ 2 * (2 / h) ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ : Fin 2 ↦ (2 / h) ^ 2) fun k _ ↦ ?_).trans_eq (by simp)
    rw [discreteGrad_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_discretePartial_basisVec_le Ω α₀ hh k β γ) 2
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring

/-- Bound on boundary row sup-norms of `phiFDMatrix` in terms of `|φ(x_α)|` and
`|φ(x_{α₀ α})|`: without row-by-row normalization, rows where `|φ_α|, |φ_{α₀}| ≪ h` receive
artificially small weight compared to the `O(h⁻²)` interior rows. -/
theorem rowSupNorm_phiFDMatrix_bdry_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} (hh : 0 < h) [Fintype (omegaH φ h)]
    {α : ↥(omegaH φ h)} (hα : α.1 ∈ bdryOmega φ h) :
    rowSupNorm (phiFDMatrix φ α₀ h) α ≤
      (2 * Real.sqrt 2 / h) *
        (|φ (gridPt h α.1)| * ‖discreteGrad (omegaH φ h) α₀ h (φ ∘ gridPt h) (α₀ α.1)‖ +
          |φ (gridPt h (α₀ α.1))| * ‖discreteGrad (omegaH φ h) α₀ h (φ ∘ gridPt h) α.1‖) := by
  rw [rowSupNorm_of_nonempty _ α ⟨α⟩]
  refine Finset.sup'_le _ _ fun β _ ↦ ?_
  rw [phiFDMatrix_apply_of_mem_bdryOmega hα]
  have hbd : ∀ γ : Fin 2 → ℤ, |gradPhiInner φ α₀ h (basisVec β.1) γ| ≤
      (2 * Real.sqrt 2 / h) * ‖discreteGrad (omegaH φ h) α₀ h (φ ∘ gridPt h) γ‖ := fun γ ↦
    (abs_real_inner_le_norm _ _).trans <|
      mul_le_mul_of_nonneg_right (norm_discreteGrad_basisVec_le (omegaH φ h) α₀ hh β.1 γ)
        (norm_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (hbd (α₀ α.1)) (abs_nonneg (φ (gridPt h α.1)))
  have h2 := mul_le_mul_of_nonneg_left (hbd α.1) (abs_nonneg (φ (gridPt h (α₀ α.1))))
  have htri : |φ (gridPt h α.1) * gradPhiInner φ α₀ h (basisVec β.1) (α₀ α.1) -
      φ (gridPt h (α₀ α.1)) * gradPhiInner φ α₀ h (basisVec β.1) α.1| ≤
      |φ (gridPt h α.1)| * |gradPhiInner φ α₀ h (basisVec β.1) (α₀ α.1)| +
        |φ (gridPt h (α₀ α.1))| * |gradPhiInner φ α₀ h (basisVec β.1) α.1| :=
    (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
  linarith

end RowNormalization

/-! ### 3. Rank Deficiency When `φ(x_{α₀}) = 0` (`Precaution 2`) -/

section RankDeficiency

/-- Linear combination of two boundary rows sharing the coupled interior node `β₀`: the leading
`β₀`-gradient terms cancel, leaving only a multiple of `φ(x_{β₀})`. -/
theorem phiFDMatrix_bdry_row_linear_comb {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ}
    {α₁ α₂ : ↥(omegaH φ h)} (hα₁ : α₁.1 ∈ bdryOmega φ h) (hα₂ : α₂.1 ∈ bdryOmega φ h)
    {β₀ : Fin 2 → ℤ} (h₁ : α₀ α₁.1 = β₀) (h₂ : α₀ α₂.1 = β₀) (β : ↥(omegaH φ h)) :
    φ (gridPt h α₂.1) * phiFDMatrix φ α₀ h α₁ β -
        φ (gridPt h α₁.1) * phiFDMatrix φ α₀ h α₂ β =
      φ (gridPt h β₀) *
        (φ (gridPt h α₁.1) * gradPhiInner φ α₀ h (basisVec β.1) α₂.1 -
          φ (gridPt h α₂.1) * gradPhiInner φ α₀ h (basisVec β.1) α₁.1) := by
  rw [phiFDMatrix_apply_of_mem_bdryOmega hα₁, phiFDMatrix_apply_of_mem_bdryOmega hα₂, h₁, h₂]
  ring

/-- If two distinct boundary nodes `α₁ ≠ α₂` share the coupled interior node `α₀ α₁ = α₀ α₂`
where `φ(x_{α₀}) = 0`, then `phiFDMatrix φ α₀ h` is singular (`det = 0`). -/
theorem phiFDMatrix_det_eq_zero_of_shared_zero {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} [Fintype (omegaH φ h)]
    {α₁ α₂ : ↥(omegaH φ h)} (hα₁ : α₁.1 ∈ bdryOmega φ h) (hα₂ : α₂.1 ∈ bdryOmega φ h)
    (hne : α₁ ≠ α₂) (hα₀ : α₀ α₁.1 = α₀ α₂.1)
    (hzero : φ (gridPt h (α₀ α₁.1)) = 0) : (phiFDMatrix φ α₀ h).det = 0 := by
  by_cases hφ₁ : φ (gridPt h α₁.1) = 0
  · refine Matrix.det_eq_zero_of_row_eq_zero α₁ fun β ↦ ?_
    rw [phiFDMatrix_apply_of_mem_bdryOmega hα₁, hφ₁, hzero]; ring
  · let c := -(φ (gridPt h α₂.1) / φ (gridPt h α₁.1))
    let B := (phiFDMatrix φ α₀ h).updateRow α₂
      (phiFDMatrix φ α₀ h α₂ + c • phiFDMatrix φ α₀ h α₁)
    have hdet := Matrix.det_updateRow_add_smul_self (phiFDMatrix φ α₀ h) hne.symm c
    have hB0 : B.det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero α₂ fun β ↦ ?_
      have hcomb := phiFDMatrix_bdry_row_linear_comb hα₁ hα₂ rfl hα₀.symm β
      rw [hzero, zero_mul] at hcomb
      simp only [B, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
      rw [show phiFDMatrix φ α₀ h α₂ β +
            -(φ (gridPt h α₂.1) / φ (gridPt h α₁.1)) * phiFDMatrix φ α₀ h α₁ β =
          -(φ (gridPt h α₂.1) * phiFDMatrix φ α₀ h α₁ β -
              φ (gridPt h α₁.1) * phiFDMatrix φ α₀ h α₂ β) / φ (gridPt h α₁.1) by
        field_simp [hφ₁]; ring, hcomb, neg_zero, zero_div]
    rw [← hdet, hB0]

/-- Non-invertibility corollary of `phiFDMatrix_det_eq_zero_of_shared_zero`. -/
theorem not_isUnit_phiFDMatrix_of_shared_zero {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α₀ : (Fin 2 → ℤ) → (Fin 2 → ℤ)} {h : ℝ} [Fintype (omegaH φ h)]
    {α₁ α₂ : ↥(omegaH φ h)} (hα₁ : α₁.1 ∈ bdryOmega φ h) (hα₂ : α₂.1 ∈ bdryOmega φ h)
    (hne : α₁ ≠ α₂) (hα₀ : α₀ α₁.1 = α₀ α₂.1)
    (hzero : φ (gridPt h (α₀ α₁.1)) = 0) : ¬ IsUnit (phiFDMatrix φ α₀ h) := by
  rw [Matrix.isUnit_iff_isUnit_det, phiFDMatrix_det_eq_zero_of_shared_zero hα₁ hα₂ hne hα₀ hzero]
  exact not_isUnit_zero

end RankDeficiency

/-! ### 4. Geometric `O(h)` Coupling Bounds (`nearestGridNode` and `tauCoupledNode`) -/

section CouplingBounds

/-- For `h > 0` and any boundary node `α ∈ ∂Ω_h`, the nearest interior node lies at exact
Euclidean distance `h`. -/
theorem norm_gridPt_sub_nearestInteriorNode_eq {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h : ℝ}
    (hh : 0 < h) {α : Fin 2 → ℤ} (hα : α ∈ bdryOmega φ h) :
    ‖gridPt h α - gridPt h (nearestGridNode (omegaIn φ h) α)‖ = h := by
  obtain ⟨δ, hδ_mem, hδ_in⟩ := (mem_bdryOmega_iff φ h).mp hα |>.2
  let β := nearestGridNode (omegaIn φ h) α
  have hβ_in := nearestGridNode_mem ⟨α + δ, hδ_in⟩ α
  have hne : α ≠ β := fun h_eq ↦ not_mem_omegaIn_of_mem_bdryOmega φ h hα (h_eq ▸ hβ_in)
  have hsq_pos : 1 ≤ sqGridDist α β := by
    by_contra hlt; have h0 : sqGridDist α β = 0 := by omega
    rw [sqGridDist_def] at h0
    have hz0 : (α 0 - β 0).natAbs = 0 := by nlinarith
    have hz1 : (α 1 - β 1).natAbs = 0 := by nlinarith
    exact hne (by ext k; fin_cases k <;> exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp ‹_›))
  have hsq_δ : sqGridDist α (α + δ) = 1 := by
    rcases mem_unitDirs_iff.mp hδ_mem with rfl | rfl | rfl | rfl <;>
      first | (rw [← unitDir_zero]; simp [sqGridDist_def]) |
        (rw [← unitDir_one]; simp [sqGridDist_def])
  have hsq_le : sqGridDist α β ≤ 1 := (sqGridDist_nearestGridNode_le α hδ_in).trans_eq hsq_δ
  have hsq_eq : sqGridDist α β = 1 := by omega
  rw [norm_gridPt_sub_eq_sqrt, hsq_eq, Nat.cast_one, Real.sqrt_one, one_mul, abs_of_pos hh]

private theorem exists_mem_tauCoupledSet_and_norm_le_of_closedBall
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h τ r₀ m₁ M₂ : ℝ} {α : Fin 2 → ℤ}
    {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hh : 0 < h) (hτ : 0 < τ) (hα : α ∈ bdryOmega φ h) (hU : IsOpen U)
    (hball : Metric.closedBall (gridPt h α) r₀ ⊆ U) (hφ : ContDiffOn ℝ 2 φ U) (hm₁ : 0 < m₁)
    (hgrad : ∀ x ∈ Metric.closedBall (gridPt h α) r₀, φ x = 0 → m₁ ≤ ‖gradient φ x‖)
    (hM₂ : 0 ≤ M₂)
    (hhess : ∀ x ∈ Metric.closedBall (gridPt h α) r₀, ‖fderiv ℝ (gradient φ) x‖ ≤ M₂)
    (hr₀_le : (2 + τ / m₁ + 2) * h ≤ r₀) (hm₁_le : h * M₂ * (2 + τ / m₁ + 1) ^ 2 ≤ m₁) :
    (∃ γ ∈ tauCoupledSet φ h τ, ‖gridPt h α - gridPt h γ‖ ≤ (2 + τ / m₁ + 2) * h) ∧
    (tauCoupledSet φ h τ).Nonempty ∧ tauCoupledNode φ h τ α ∈ omegaIn φ h ∧
    τ * h ≤ |φ (gridPt h (tauCoupledNode φ h τ α))| ∧
    ‖gridPt h α - gridPt h (tauCoupledNode φ h τ α)‖ ≤ (2 + τ / m₁ + 2) * h := by
  let K : ℝ := 2 + τ / m₁
  have hK_gt : 2 < K := by dsimp [K]; linarith [div_pos hτ hm₁]
  let xα := gridPt h α
  obtain ⟨δ, hδ_mem, hδ_in⟩ := (mem_bdryOmega_iff φ h).mp hα |>.2
  let xnb := gridPt h (α + δ)
  have hxnb_dist : ‖xnb - xα‖ = h := (norm_gridPt_add_unitDir_sub hδ_mem).trans (abs_of_pos hh)
  let line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ xα + t • (xnb - xα)
  have hline_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, line t ∈ Metric.closedBall xα r₀ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show line t - xα = t • (xnb - xα) by dsimp [line]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hxnb_dist]
    nlinarith [ht.2, hr₀_le, div_pos hτ hm₁]
  have hline_cont : ContinuousOn (φ ∘ line) (Set.Icc 0 1) :=
    hφ.continuousOn.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun t ht ↦ hball (hline_mem t ht)
  have hivt : (0 : ℝ) ∈ Set.Icc ((φ ∘ line) 1) ((φ ∘ line) 0) := by
    simp only [Function.comp_apply, line, one_smul, add_sub_cancel, zero_smul, add_zero]
    exact ⟨((mem_omegaIn_iff φ h).mp hδ_in).le, nonneg_of_mem_bdryOmega φ h hα⟩
  obtain ⟨tstar, htstar, hφ_star⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hline_cont hivt
  let xstar := line tstar; have hxstar_ball := hline_mem tstar htstar
  have hxstar_dist : ‖xstar - xα‖ ≤ h := by
    rw [show xstar - xα = tstar • (xnb - xα) by dsimp [xstar, line]; abel, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg htstar.1, hxnb_dist]; nlinarith [htstar.2]
  have hgrad_pos : 0 < ‖gradient φ xstar‖ :=
    lt_of_lt_of_le hm₁ (hgrad xstar hxstar_ball hφ_star)
  let nstar := -(‖gradient φ xstar‖⁻¹ • gradient φ xstar)
  let p := xstar + (K * h) • nstar; let γ : Fin 2 → ℤ := fun k ↦ Int.floor (p k / h + 1 / 2)
  let xγ := gridPt h γ
  have hxγ_p : ‖xγ - p‖ ≤ h := by
    have hc : ∀ k : Fin 2, |xγ k - p k| ≤ h / 2 := fun k ↦ by
      have hu : |(γ k : ℝ) - p k / h| ≤ 1 / 2 := abs_le.mpr
        ⟨by linarith [Int.lt_floor_add_one (p k / h + 1 / 2)],
         by linarith [Int.floor_le (p k / h + 1 / 2)]⟩
      rw [show xγ k - p k = ((γ k : ℝ) - p k / h) * h by
        simp only [xγ, gridPt_apply]; field_simp [hh.ne'], abs_mul, abs_of_pos hh]
      nlinarith
    have hsq : ‖xγ - p‖ ^ 2 ≤ h ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h2 : ∀ k : Fin 2, (xγ - p) k ^ 2 ≤ (h / 2) ^ 2 := fun k ↦ by
        rw [← sq_abs ((xγ - p) k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc k) 2
      nlinarith [h2 0, h2 1]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hh.le]; exact Real.sqrt_le_sqrt hsq
  have hnstar_norm : ‖nstar‖ = 1 := by
    simp only [nstar, norm_neg, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hgrad_pos.ne'
  have hxγ_star : ‖xγ - xstar‖ ≤ (K + 1) * h := by
    have h1 := norm_add_le (xγ - p) (p - xstar)
    rw [sub_add_sub_cancel, show p - xstar = (K * h) • nstar by dsimp [p]; abel, norm_smul,
      hnstar_norm, Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith) hh), mul_one] at h1
    linarith
  have hxγ_α : ‖xγ - xα‖ ≤ (K + 2) * h :=
    (norm_sub_le_norm_sub_add_norm_sub xγ xstar xα).trans
      ((add_le_add hxγ_star hxstar_dist).trans_eq (by ring))
  have hxγ_ball : xγ ∈ Metric.closedBall xα r₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hxγ_α.trans hr₀_le
  have hseg_sub := (convex_closedBall xα r₀).segment_subset hxstar_ball hxγ_ball
  have hdiff_ball : ∀ y ∈ Metric.closedBall xα r₀,
      DifferentiableAt ℝ φ y ∧ DifferentiableAt ℝ (gradient φ) y := fun y hy ↦ by
    have hcd := hφ.contDiffAt (hU.mem_nhds (hball hy))
    exact ⟨hcd.differentiableAt (by norm_num),
      (hcd.eventually_differentiableAt_gradient (by norm_num)).self_of_nhds⟩
  have hfderiv_bd : ∀ y ∈ segment ℝ xstar xγ,
      ‖fderiv ℝ φ y - fderiv ℝ φ xstar‖ ≤ M₂ * ‖xγ - xstar‖ := fun y hy ↦ by
    rw [← toDual_gradient, ← toDual_gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    exact ((convex_closedBall xα r₀).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hdiff_ball z hz).2) hhess hxstar_ball (hseg_sub hy)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hy) hM₂)
  have htaylor : ‖φ xγ - φ xstar - fderiv ℝ φ xstar (xγ - xstar)‖ ≤ M₂ * ‖xγ - xstar‖ ^ 2 := by
    have hbound := (convex_segment xstar xγ).norm_image_sub_le_of_norm_fderiv_le'
      (fun y hy ↦ (hdiff_ball y (hseg_sub hy)).1) hfderiv_bd
      (left_mem_segment ℝ xstar xγ) (right_mem_segment ℝ xstar xγ)
    simpa [sq] using hbound.trans_eq (by ring)
  have hlin_term : ⟪gradient φ xstar, xγ - xstar⟫_ℝ ≤ -(m₁ + τ) * h := by
    have hinner_nstar : ⟪gradient φ xstar, nstar⟫_ℝ = -‖gradient φ xstar‖ := by
      simp only [nstar, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hgrad_pos.ne']
    have hsplit : ⟪gradient φ xstar, xγ - xstar⟫_ℝ =
        ⟪gradient φ xstar, xγ - p⟫_ℝ + (K * h) * ⟪gradient φ xstar, nstar⟫_ℝ := by
      rw [show xγ - xstar = (xγ - p) + (K * h) • nstar by dsimp only [p]; abel,
        inner_add_right, inner_smul_right]
    have hcs : ⟪gradient φ xstar, xγ - p⟫_ℝ ≤ ‖gradient φ xstar‖ * h :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hxγ_p (norm_nonneg _))
    rw [hsplit, hinner_nstar]; have hK_sub : K - 1 = 1 + τ / m₁ := by dsimp [K]; ring
    calc ⟪gradient φ xstar, xγ - p⟫_ℝ + (K * h) * (-‖gradient φ xstar‖)
        ≤ -((K - 1) * h) * ‖gradient φ xstar‖ := by linarith
      _ ≤ -((K - 1) * h) * m₁ := by
          have hKh : 0 ≤ (K - 1) * h := by nlinarith
          nlinarith [hgrad xstar hxstar_ball hφ_star]
      _ = -((1 + τ / m₁) * m₁) * h := by rw [hK_sub]; ring
      _ = -(m₁ + τ) * h := by field_simp [hm₁.ne']
  have hrem_le : φ xγ - ⟪gradient φ xstar, xγ - xstar⟫_ℝ ≤ m₁ * h := by
    have hφ_xstar : φ xstar = 0 := hφ_star
    have h1 : φ xγ - ⟪gradient φ xstar, xγ - xstar⟫_ℝ ≤
        ‖φ xγ - φ xstar - fderiv ℝ φ xstar (xγ - xstar)‖ := by
      rw [hφ_xstar, sub_zero, inner_gradient_left, Real.norm_eq_abs]; exact le_abs_self _
    have h2 : M₂ * ‖xγ - xstar‖ ^ 2 ≤ (h * M₂ * (K + 1) ^ 2) * h :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxγ_star 2) hM₂).trans_eq
        (by ring)
    linarith [htaylor, mul_le_mul_of_nonneg_right hm₁_le hh.le]
  have hφ_xγ : φ xγ ≤ -(τ * h) := by linarith
  have hγ_in : γ ∈ omegaIn φ h := by rw [mem_omegaIn_iff]; change φ xγ < 0; nlinarith
  have hγ_τ : γ ∈ tauCoupledSet φ h τ := by
    rw [mem_tauCoupledSet_iff]; refine ⟨hγ_in, ?_⟩; change τ * h ≤ |φ xγ|
    rw [abs_of_neg (by nlinarith)]; linarith
  have hnorm_γ : ‖gridPt h α - gridPt h γ‖ ≤ (2 + τ / m₁ + 2) * h := by
    rw [norm_sub_rev]; exact hxγ_α
  exact ⟨⟨γ, hγ_τ, hnorm_γ⟩, ⟨γ, hγ_τ⟩, tauCoupledNode_mem_omegaIn ⟨γ, hγ_in⟩ α,
    tauCoupledNode_abs_ge ⟨γ, hγ_τ⟩ α,
    (norm_gridPt_sub_tauCoupledNode_le hh α hγ_τ).trans hnorm_γ⟩

/-- Existence and `O(h)` proximity of a `τ`-coupled interior node near any boundary node
`α ∈ ∂Ω_h` when `φ` is `C²` with `‖∇φ‖ ≥ m₁ > 0` on `{φ = 0}` and `‖D(∇φ)‖ ≤ M₂` on `U`. -/
theorem exists_mem_tauCoupledSet_and_norm_le
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {h τ r₀ m₁ M₂ : ℝ} {α : Fin 2 → ℤ}
    {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hh : 0 < h) (hτ : 0 < τ) (hα : α ∈ bdryOmega φ h) (hU : IsOpen U)
    (hball : Metric.closedBall (gridPt h α) r₀ ⊆ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hm₁ : 0 < m₁) (hgrad : ∀ x ∈ U, φ x = 0 → m₁ ≤ ‖gradient φ x‖)
    (hM₂ : 0 ≤ M₂) (hhess : ∀ x ∈ U, ‖fderiv ℝ (gradient φ) x‖ ≤ M₂)
    (hr₀_le : (2 + τ / m₁ + 2) * h ≤ r₀) (hm₁_le : h * M₂ * (2 + τ / m₁ + 1) ^ 2 ≤ m₁) :
    (∃ γ ∈ tauCoupledSet φ h τ, ‖gridPt h α - gridPt h γ‖ ≤ (2 + τ / m₁ + 2) * h) ∧
    (tauCoupledSet φ h τ).Nonempty ∧ tauCoupledNode φ h τ α ∈ omegaIn φ h ∧
    τ * h ≤ |φ (gridPt h (tauCoupledNode φ h τ α))| ∧
    ‖gridPt h α - gridPt h (tauCoupledNode φ h τ α)‖ ≤ (2 + τ / m₁ + 2) * h :=
  exists_mem_tauCoupledSet_and_norm_le_of_closedBall hh hτ hα hU hball hφ hm₁
    (fun x hx hφ0 ↦ hgrad x (hball hx) hφ0) hM₂ (fun x hx ↦ hhess x (hball hx)) hr₀_le hm₁_le

/-- Uniform `O(h)` bound for `tauCoupledNode φ h τ α` across a compact boundary band
`K_bdry ⊆ U` with uniform ball radius `r₀ > 0` inside `U`. -/
theorem tauCoupledNode_norm_sub_le_of_compact
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {U K_bdry : Set (EuclideanSpace ℝ (Fin 2))}
    {r₀ τ : ℝ} (hU : IsOpen U) (hK : IsCompact K_bdry) (hr₀ : 0 < r₀)
    (hball : ∀ x ∈ K_bdry, Metric.closedBall x r₀ ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hgrad : ∀ x ∈ U, φ x = 0 → gradient φ x ≠ 0) (hτ : 0 < τ) :
    ∃ C₀ > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀, ∀ α ∈ bdryOmega φ h, gridPt h α ∈ K_bdry →
      (tauCoupledSet φ h τ).Nonempty ∧ tauCoupledNode φ h τ α ∈ omegaIn φ h ∧
      τ * h ≤ |φ (gridPt h (tauCoupledNode φ h τ α))| ∧
      ‖gridPt h α - gridPt h (tauCoupledNode φ h τ α)‖ ≤ C₀ * h := by
  by_cases hK_ne : K_bdry.Nonempty
  · let K_ext : Set (EuclideanSpace ℝ (Fin 2)) :=
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 + p.2) ''
        (K_bdry ×ˢ Metric.closedBall 0 (r₀ / 2))
    have hK_ext : IsCompact K_ext :=
      (hK.prod (isCompact_closedBall 0 (r₀ / 2))).image continuous_add
    have hK_ext_ne : K_ext.Nonempty := by
      obtain ⟨x, hx⟩ := hK_ne
      exact ⟨x + 0, ⟨x, 0⟩, ⟨hx, Metric.mem_closedBall_self (by positivity)⟩, rfl⟩
    have hK_ext_sub : K_ext ⊆ U := by
      rintro z ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩; refine hball x hx ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      rw [Metric.mem_closedBall, dist_zero_right] at hv; linarith
    have hball_ext : ∀ x ∈ K_bdry, Metric.closedBall x (r₀ / 2) ⊆ K_ext := fun x hx y hy ↦
      ⟨⟨x, y - x⟩, ⟨hx, by rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]⟩,
        add_sub_cancel x y⟩
    have hcont_hess : ContinuousOn (fun y ↦ ‖fderiv ℝ (gradient φ) y‖) K_ext :=
      continuousOn_of_forall_continuousAt fun y hy ↦
        ((hφ.contDiffAt (hU.mem_nhds (hK_ext_sub hy))).continuousAt_fderiv_gradient
          (by norm_num)).norm
    obtain ⟨y_max, _, hy_max⟩ := hK_ext.exists_isMaxOn hK_ext_ne hcont_hess
    let M₂ := ‖fderiv ℝ (gradient φ) y_max‖; have hM₂ : 0 ≤ M₂ := norm_nonneg _
    let Z := K_ext ∩ φ ⁻¹' {0}
    have hm₁_ex : ∃ m₁ > 0, ∀ y ∈ Z, m₁ ≤ ‖gradient φ y‖ := by
      by_cases hZ : Z.Nonempty
      · have hZ_cpt : IsCompact Z := hK_ext.of_isClosed_subset
          ((hφ.continuousOn.mono hK_ext_sub).preimage_isClosed_of_isClosed
            hK_ext.isClosed isClosed_singleton) Set.inter_subset_left
        have hcont_grad : ContinuousOn (fun y ↦ ‖gradient φ y‖) Z :=
          continuousOn_of_forall_continuousAt fun y hy ↦
            (((hφ.contDiffAt (hU.mem_nhds (hK_ext_sub hy.1))).gradient_right (m := 0)
              (by norm_num)).continuousAt).norm
        obtain ⟨y_min, hy_min_mem, hy_min⟩ := hZ_cpt.exists_isMinOn hZ hcont_grad
        exact ⟨‖gradient φ y_min‖,
          norm_pos_iff.mpr (hgrad y_min (hK_ext_sub hy_min_mem.1) hy_min_mem.2),
          fun y hy ↦ hy_min hy⟩
      · exact ⟨1, one_pos, fun y hy ↦ False.elim (hZ ⟨y, hy⟩)⟩
    obtain ⟨m₁, hm₁_pos, hgrad_bd⟩ := hm₁_ex
    let K := 2 + τ / m₁; let C₀ := K + 2
    let h₀ := min ((r₀ / 2) / C₀) (m₁ / ((M₂ + 1) * (K + 1) ^ 2))
    have hK_pos : 0 < K := by dsimp [K]; positivity
    have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
    have hh₀_pos : 0 < h₀ := lt_min (div_pos (half_pos hr₀) hC₀_pos) (by positivity)
    refine ⟨C₀, hC₀_pos, h₀, hh₀_pos, fun h hh α hα hmem ↦ ?_⟩
    have hr₀_le : (2 + τ / m₁ + 2) * h ≤ r₀ / 2 := by
      have h2 : C₀ * h ≤ r₀ / 2 := by
        rw [mul_comm]; exact (le_div_iff₀ hC₀_pos).mp (hh.2.le.trans (min_le_left _ _))
      simpa [C₀, K] using h2
    have hm₁_le : h * M₂ * (2 + τ / m₁ + 1) ^ 2 ≤ m₁ := by
      have hden : 0 < (M₂ + 1) * (K + 1) ^ 2 := by positivity
      have h1 : h * ((M₂ + 1) * (K + 1) ^ 2) ≤ m₁ :=
        (le_div_iff₀ hden).mp (hh.2.le.trans (min_le_right _ _))
      have h2 : h * M₂ * (K + 1) ^ 2 ≤ h * ((M₂ + 1) * (K + 1) ^ 2) := by
        nlinarith [hh.1, sq_nonneg (K + 1)]
      exact h2.trans h1
    obtain ⟨_, hne_τ, hmem_in, hge_τ, hnorm⟩ :=
      exists_mem_tauCoupledSet_and_norm_le_of_closedBall hh.1 hτ hα hU
        ((hball_ext _ hmem).trans hK_ext_sub) hφ hm₁_pos
        (fun y hy hφ0 ↦ hgrad_bd y ⟨hball_ext _ hmem hy, hφ0⟩)
        hM₂ (fun y hy ↦ hy_max (hball_ext _ hmem hy)) hr₀_le hm₁_le
    exact ⟨hne_τ, hmem_in, hge_τ, hnorm⟩
  · exact ⟨1, one_pos, 1, one_pos, fun h _ α _ hmem ↦ False.elim (hK_ne ⟨gridPt h α, hmem⟩)⟩

end CouplingBounds

end Papers.arxiv_2609_28313
