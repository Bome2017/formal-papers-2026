module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick E. Farrell, Michael Neilan,
   Charles Parker, L. Ridgway Scott, "On the convergence of iterated penalty methods for
   structure-preserving discretizations of saddle point problems", arXiv:2605.27069 (v1),
   https://arxiv.org/abs/2605.27069v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2605_27069.Defs

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Key Saddle-Point Examples, Hodge Decompositions, and Witnesses

Formalization of the key examples and witnesses in `arXiv:2605.27069v1`:

1. **Surjective closed-range LBB inf–sup stability**: automatic LBB inf–sup stability for
   surjective continuous linear maps between real Hilbert spaces (Section 2).
2. **Hodge decompositions via saddle-point systems** (Section 2.1.1 & Section 5.1): graph inner
   product, harmonic forms, orthogonal complement of the kernel, Hodge decomposition theorem,
   mixed saddle-point characterizations connected directly to `IsSaddleSolution`,
   `SatisfiesA1`, and `IsSaddleWellPosed`, plus a nontrivial
   three-term discrete Hilbert complex witness.
3. **Fourth-order gradient-coupled saddle-point reduction and indefinite frequency-shifted
   witness** (Section 2.1.2 & Section 5.2): product Hilbert-space formulation, kernel identity,
   continuity bound, well-posedness and primal equivalence, and a concrete indefinite harmonic
   Kirchhoff-type witness off generalized eigenvalues.
4. **Incompressible flow skew-symmetric convection coercivity** (Section 2.1.3): Assumption `(A2)`
   for coercive symmetric plus skew-symmetric bilinear forms.
5. **Indefinite $3 \times 3$ penalized counterexample** (Section 3, Example 3.1): decoupled Schur
   complement and non-invertibility at $\epsilon = -\beta^2 / \alpha_1 > 0$.

## Main declarations

- **Surjective LBB stability**: `dStar_satisfiesInfSupWith_of_surjective`.
- **Hodge subspaces, decomposition, and saddle-point bridge**: `graphInner`,
  `graphInner_constants`, `harmonicForms`,
  `kerOrth`, `kerOrthEquivRange`,
  `hodge_decomposition`, `hodge_decomposition_starProjection`,
  `hodge_potential_mixed_iff`, `existsUnique_hodge_potential_mixed`,
  `hodge_dk_mixed_iff`, `existsUnique_hodge_dk_mixed`,
  `hodge_decomposition_of_mixed_solutions`,
  `hodgeSurjOp`, `hodgeInnerForm`,
  `hodge_satisfiesA1_inner`, `hodge_isSaddleWellPosed`,
  `hodge_potential_isSaddleSolution_iff`,
  `hodge_dk_isSaddleSolution_iff`.
- **Fourth-order saddle-point reduction & indefinite witness**:
  `fourthOrderD`, `fourthOrderSurjD`,
  `mem_kerD_fourthOrderSurjD_iff`, `fourthOrderForm`,
  `fourthOrderRhs`, `norm_fourthOrderForm_le`,
  `fourthOrder_isSaddleWellPosed`,
  `fourthOrder_isSaddleSolution_iff`,
  `kirchhoffWitnessForm`, `kirchhoffWitnessD`,
  `kirchhoffWitness_indefinite_and_wellPosed`.
- **Incompressible flow coercivity**:
  `satisfiesA2_of_symm_coercive_add_skew`,
  `not_isSymmForm_of_symm_add_skew_ne_zero`.
- **Indefinite $3 \times 3$ penalized system**: `examplePenaltyMatrix`,
  `exampleDecoupledMatrix`, `examplePenaltyMatrix_mulVec_iff`,
  `det_examplePenaltyMatrix`, `det_exampleDecoupledMatrix`,
  `not_isUnit_examplePenaltyMatrix_of_neg`,
  `isUnit_examplePenaltyMatrix_zero`.
- **Concrete three-term Hilbert complex witness**: `witnessD0`,
  `witnessD1`, `witnessD1_comp_witnessD0`,
  `harmonicForms_witness_eq`, `harmonicForms_witness_ne_bot`,
  `finrank_harmonicForms_witness`, `witness_hodge_decomposition`,
  `witness_potential_mixed_sol`, `witness_dk_mixed_sol`,
  `witness_hodge_from_mixed`, `witness_saddle_wellPosed_and_sols`.

## Source correspondence

Read against `paper-ima.tex` (`arXiv:2605.27069v1`):

- Section 2, lines 442–446:
  - `dStar_satisfiesInfSupWith_of_surjective`.
- Section 2.1.1, lines 485–602:
  - Harmonic forms `\label{eqn:hodge-harmonic-forms-def}` (lines 510–517):
    `harmonicForms`, `mem_harmonicForms_iff`,
    `mem_harmonicForms_iff_graphInner`.
  - Orthogonal complement of kernel (lines 518–525):
    `kerOrth`, `mem_kerOrth_iff`,
    `mem_kerOrth_iff_graphInner`.
  - Hodge decomposition `\label{eqn:hodge-decomp}` (lines 530–546):
    `hodge_decomposition`, `hodge_decomposition_starProjection`.
  - Mixed system for the potential `\label{eqn:hodge-potential-mixed}` (lines 562–578):
    `hodge_potential_mixed_iff`,
    `hodge_potential_isSaddleSolution_iff`.
  - Mixed system for the coexact component `\label{eqn:hodge-dk-mixed}` (lines 582–601):
    `hodge_dk_mixed_iff`,
    `hodge_dk_isSaddleSolution_iff`,
    `hodge_decomposition_of_mixed_solutions`.
- Section 2.1.2, lines 603–705:
  - `fourthOrderD`, `fourthOrderSurjD`,
    `mem_kerD_fourthOrderSurjD_iff`, `fourthOrderForm`,
    `fourthOrderRhs`, `norm_fourthOrderForm_le`,
    `fourthOrder_isSaddleWellPosed`,
    `fourthOrder_isSaddleSolution_iff`.
- Section 2.1.3, lines 728–756:
  - `satisfiesA2_of_symm_coercive_add_skew`,
    `not_isSymmForm_of_symm_add_skew_ne_zero`.
- Section 3, Example 3.1 (lines 836–865):
  - `examplePenaltyMatrix`, `exampleDecoupledMatrix`,
    `examplePenaltyMatrix_mulVec_iff`,
    `det_examplePenaltyMatrix`,
    `not_isUnit_examplePenaltyMatrix_of_neg`,
    `isUnit_examplePenaltyMatrix_zero`.
- Section 5.1, lines 2261–2377:
  - `graphInner_constants`, `hodge_satisfiesA1_inner`,
    `hodge_isSaddleWellPosed`, `witness_saddle_wellPosed_and_sols`.
- Section 5.2, lines 2381–2442:
  - `kirchhoffWitnessForm`, `kirchhoffWitnessD`,
    `kirchhoffWitness_indefinite_and_wellPosed`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_27069

open scoped InnerProductSpace

section GraphInner

variable {W₁ W₂ : Type*}
variable [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
variable [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

/-- The graph inner product `⟪u, v⟫_ℝ + ⟪d u, d v⟫_ℝ` induced on `W₁` by a bounded linear
operator `d : W₁ →L[ℝ] W₂`. -/
def graphInner (d : W₁ →L[ℝ] W₂) (u v : W₁) : ℝ :=
  ⟪u, v⟫_ℝ + ⟪d u, d v⟫_ℝ

/-- Definitional unfolding lemma for `graphInner`. -/
theorem graphInner_def (d : W₁ →L[ℝ] W₂) (u v : W₁) :
    graphInner d u v = ⟪u, v⟫_ℝ + ⟪d u, d v⟫_ℝ := by rfl

@[simp]
theorem graphInner_zero_left (d : W₁ →L[ℝ] W₂) (v : W₁) : graphInner d 0 v = 0 := by
  simp [graphInner]

@[simp]
theorem graphInner_zero_right (d : W₁ →L[ℝ] W₂) (u : W₁) : graphInner d u 0 = 0 := by
  simp [graphInner]

@[simp]
theorem graphInner_neg_left (d : W₁ →L[ℝ] W₂) (u v : W₁) :
    graphInner d (-u) v = -graphInner d u v := by simp [graphInner]; ring

@[simp]
theorem graphInner_neg_right (d : W₁ →L[ℝ] W₂) (u v : W₁) :
    graphInner d u (-v) = -graphInner d u v := by simp [graphInner]; ring

/-- Symmetry of `graphInner`. -/
theorem graphInner_symm (d : W₁ →L[ℝ] W₂) (u v : W₁) :
    graphInner d u v = graphInner d v u := by simp only [graphInner, real_inner_comm]

/-- Left additivity of `graphInner`. -/
theorem graphInner_add_left (d : W₁ →L[ℝ] W₂) (u₁ u₂ v : W₁) :
    graphInner d (u₁ + u₂) v = graphInner d u₁ v + graphInner d u₂ v := by
  simp only [graphInner, map_add, inner_add_left]; ring

/-- Right additivity of `graphInner`. -/
theorem graphInner_add_right (d : W₁ →L[ℝ] W₂) (u v₁ v₂ : W₁) :
    graphInner d u (v₁ + v₂) = graphInner d u v₁ + graphInner d u v₂ := by
  simp only [graphInner, map_add, inner_add_right]; ring

/-- Left subtraction linearity of `graphInner`. -/
theorem graphInner_sub_left (d : W₁ →L[ℝ] W₂) (u₁ u₂ v : W₁) :
    graphInner d (u₁ - u₂) v = graphInner d u₁ v - graphInner d u₂ v := by
  simp only [graphInner, map_sub, inner_sub_left]; ring

/-- Right subtraction linearity of `graphInner`. -/
theorem graphInner_sub_right (d : W₁ →L[ℝ] W₂) (u v₁ v₂ : W₁) :
    graphInner d u (v₁ - v₂) = graphInner d u v₁ - graphInner d u v₂ := by
  simp only [graphInner, map_sub, inner_sub_right]; ring

/-- Left scalar homogeneity of `graphInner`. -/
theorem graphInner_smul_left (d : W₁ →L[ℝ] W₂) (c : ℝ) (u v : W₁) :
    graphInner d (c • u) v = c * graphInner d u v := by
  simp only [graphInner, map_smul, real_inner_smul_left]; ring

/-- Right scalar homogeneity of `graphInner`. -/
theorem graphInner_smul_right (d : W₁ →L[ℝ] W₂) (c : ℝ) (u v : W₁) :
    graphInner d u (c • v) = c * graphInner d u v := by
  simp only [graphInner, map_smul, real_inner_smul_right]; ring

/-- The diagonal value `graphInner d u u` equals the squared graph norm `‖u‖ ^ 2 + ‖d u‖ ^ 2`. -/
theorem graphInner_self_eq_norm_sq (d : W₁ →L[ℝ] W₂) (u : W₁) :
    graphInner d u u = ‖u‖ ^ 2 + ‖d u‖ ^ 2 := by
  simp only [graphInner, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `graphInner d u u`. -/
theorem graphInner_self_nonneg (d : W₁ →L[ℝ] W₂) (u : W₁) : 0 ≤ graphInner d u u := by
  rw [graphInner_self_eq_norm_sq]; positivity

@[simp]
theorem graphInner_self_eq_zero (d : W₁ →L[ℝ] W₂) (u : W₁) : graphInner d u u = 0 ↔ u = 0 := by
  rw [graphInner_self_eq_norm_sq]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖d u‖]))

/-- When `u ∈ d.ker`, `graphInner d u v` reduces to `⟪u, v⟫_ℝ`. -/
theorem graphInner_eq_inner_of_ker_left (d : W₁ →L[ℝ] W₂) {u : W₁} (hu : u ∈ d.ker) (v : W₁) :
    graphInner d u v = ⟪u, v⟫_ℝ := by
  have hdu : d u = 0 := hu; simp [graphInner, hdu]

/-- When `v ∈ d.ker`, `graphInner d u v` reduces to `⟪u, v⟫_ℝ`. -/
theorem graphInner_eq_inner_of_ker_right (d : W₁ →L[ℝ] W₂) (u : W₁) {v : W₁} (hv : v ∈ d.ker) :
    graphInner d u v = ⟪u, v⟫_ℝ := by
  have hdv : d v = 0 := hv; simp [graphInner, hdv]

/-- Graph-norm constants for the base inner product `⟪·, ·⟫_ℝ` and differential `d`:
symmetry, nonnegativity, exact coercivity constant `1` on `d.ker`, and continuity constants
`M_a = 1` and `M_D = 1` with respect to the graph norm `√(graphInner d u u)`. -/
theorem graphInner_constants (d : W₁ →L[ℝ] W₂) :
    (∀ u v : W₁, ⟪u, v⟫_ℝ = ⟪v, u⟫_ℝ) ∧
    (∀ u : W₁, 0 ≤ ⟪u, u⟫_ℝ) ∧
    (∀ z ∈ d.ker, ⟪z, z⟫_ℝ = graphInner d z z) ∧
    (∀ u v : W₁, |⟪u, v⟫_ℝ| ≤ √(graphInner d u u) * √(graphInner d v v)) ∧
    (∀ v : W₁, ‖d v‖ ≤ √(graphInner d v v)) := by
  have hle (x : W₁) : ‖x‖ ≤ √(graphInner d x x) := by
    calc ‖x‖ = √(‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ √(‖x‖ ^ 2 + ‖d x‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      _ = √(graphInner d x x) := by rw [graphInner_self_eq_norm_sq]
  refine ⟨fun u v ↦ (real_inner_comm u v).symm, fun _ ↦ real_inner_self_nonneg,
    fun z hz ↦ (graphInner_eq_inner_of_ker_left d hz z).symm,
    fun u v ↦ (abs_real_inner_le_norm u v).trans
      (mul_le_mul (hle u) (hle v) (norm_nonneg _) (Real.sqrt_nonneg _)), fun v ↦ ?_⟩
  calc ‖d v‖ = √(‖d v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (d v))).symm
    _ ≤ √(‖v‖ ^ 2 + ‖d v‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    _ = √(graphInner d v v) := by rw [graphInner_self_eq_norm_sq]

end GraphInner

section HodgeSubspaces

variable {W₀ W₁ W₂ : Type*}
variable [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
variable [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
variable [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

/-- The subspace of harmonic forms `d₁.ker ⊓ d₀.rangeᗮ` in `W₁` for consecutive operators
`d₀ : W₀ →L[ℝ] W₁` and `d₁ : W₁ →L[ℝ] W₂`. -/
def harmonicForms (d₀ : W₀ →L[ℝ] W₁) (d₁ : W₁ →L[ℝ] W₂) : Submodule ℝ W₁ :=
  d₁.ker ⊓ d₀.rangeᗮ

@[simp]
theorem mem_harmonicForms_iff (d₀ : W₀ →L[ℝ] W₁) (d₁ : W₁ →L[ℝ] W₂) (h : W₁) :
    h ∈ harmonicForms d₀ d₁ ↔ d₁ h = 0 ∧ ∀ v : W₀, ⟪h, d₀ v⟫_ℝ = 0 := by
  simp only [harmonicForms, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Submodule.mem_orthogonal', LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Characterization of `harmonicForms d₀ d₁` in terms of the graph inner product
`graphInner d₁`. -/
theorem mem_harmonicForms_iff_graphInner (d₀ : W₀ →L[ℝ] W₁) (d₁ : W₁ →L[ℝ] W₂) (h : W₁) :
    h ∈ harmonicForms d₀ d₁ ↔ d₁ h = 0 ∧ ∀ v : W₀, graphInner d₁ h (d₀ v) = 0 := by
  rw [mem_harmonicForms_iff]
  refine and_congr_right fun hh ↦ forall_congr' fun v ↦ ?_
  simp [graphInner, hh]

/-- The orthogonal complement `d.kerᗮ` of the kernel of a bounded linear operator `d`. -/
def kerOrth (d : W₁ →L[ℝ] W₂) : Submodule ℝ W₁ :=
  d.kerᗮ

/-- In a Hilbert space, `kerOrth d` is complete since it is closed. -/
instance instCompleteSpaceKerOrth [CompleteSpace W₁] (d : W₁ →L[ℝ] W₂) :
    CompleteSpace (kerOrth d) :=
  d.ker.isClosed_orthogonal.completeSpace_coe

@[simp]
theorem mem_kerOrth_iff (d : W₁ →L[ℝ] W₂) (v : W₁) :
    v ∈ kerOrth d ↔ ∀ z : W₁, d z = 0 → ⟪v, z⟫_ℝ = 0 := by
  simp only [kerOrth, Submodule.mem_orthogonal', LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- Characterization of `kerOrth d` in terms of the graph inner product `graphInner d`. -/
theorem mem_kerOrth_iff_graphInner (d : W₁ →L[ℝ] W₂) (v : W₁) :
    v ∈ kerOrth d ↔ ∀ z : W₁, d z = 0 → graphInner d v z = 0 := by
  rw [mem_kerOrth_iff]
  refine forall₂_congr fun z hz ↦ ?_
  simp [graphInner, hz]

/-- Any vector lying in both `kerOrth d` and `d.ker` is zero. -/
theorem eq_zero_of_mem_kerOrth_of_map_eq_zero (d : W₁ →L[ℝ] W₂) {σ : W₁}
    (hσ : σ ∈ kerOrth d) (hker : d σ = 0) : σ = 0 := by
  have hmem : σ ∈ d.ker ⊓ d.kerᗮ := ⟨hker, hσ⟩
  rwa [d.ker.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem

/-- A bounded linear operator `d` is injective on `kerOrth d`. -/
theorem eq_of_mem_kerOrth_of_map_eq (d : W₁ →L[ℝ] W₂) {σ₁ σ₂ : W₁}
    (h₁ : σ₁ ∈ kerOrth d) (h₂ : σ₂ ∈ kerOrth d) (heq : d σ₁ = d σ₂) : σ₁ = σ₂ := by
  have hsub : σ₁ - σ₂ ∈ kerOrth d := (kerOrth d).sub_mem h₁ h₂
  have hker : d (σ₁ - σ₂) = 0 := by simp [heq]
  exact sub_eq_zero.mp (eq_zero_of_mem_kerOrth_of_map_eq_zero d hsub hker)

/-- Pairwise orthogonality of the three Hodge decomposition components `d₀ σ_perp`, `h`, and
`u_perp` for both `⟪·, ·⟫_ℝ` and `graphInner d₁`. -/
theorem hodge_decomposition_pairwise_ortho (d₀ : W₀ →L[ℝ] W₁) (d₁ : W₁ →L[ℝ] W₂)
    (hd : ∀ x : W₀, d₁ (d₀ x) = 0)
    (σ_perp : W₀) {h u_perp : W₁}
    (hh : h ∈ harmonicForms d₀ d₁) (hu : u_perp ∈ kerOrth d₁) :
    ⟪d₀ σ_perp, h⟫_ℝ = 0 ∧
    ⟪d₀ σ_perp, u_perp⟫_ℝ = 0 ∧
    ⟪h, u_perp⟫_ℝ = 0 ∧
    graphInner d₁ (d₀ σ_perp) h = 0 ∧
    graphInner d₁ (d₀ σ_perp) u_perp = 0 ∧
    graphInner d₁ h u_perp = 0 := by
  have hd₀_h : ⟪d₀ σ_perp, h⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact ((mem_harmonicForms_iff d₀ d₁ h).mp hh).2 σ_perp
  have hd₀_u : ⟪d₀ σ_perp, u_perp⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (mem_kerOrth_iff d₁ u_perp).mp hu (d₀ σ_perp) (hd σ_perp)
  have hh_u : ⟪h, u_perp⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (mem_kerOrth_iff d₁ u_perp).mp hu h ((mem_harmonicForms_iff d₀ d₁ h).mp hh).1
  have hd₀_ker : d₀ σ_perp ∈ d₁.ker := hd σ_perp
  have hh_ker : h ∈ d₁.ker := ((mem_harmonicForms_iff d₀ d₁ h).mp hh).1
  refine ⟨hd₀_h, hd₀_u, hh_u, ?_, ?_, ?_⟩
  · rw [graphInner_eq_inner_of_ker_left d₁ hd₀_ker h, hd₀_h]
  · rw [graphInner_eq_inner_of_ker_left d₁ hd₀_ker u_perp, hd₀_u]
  · rw [graphInner_eq_inner_of_ker_left d₁ hh_ker u_perp, hh_u]

/-- Uniqueness of the Hodge decomposition `u = d₀ σ_perp + h + u_perp` with
`σ_perp ∈ kerOrth d₀`, `h ∈ harmonicForms d₀ d₁`, and `u_perp ∈ kerOrth d₁`. -/
theorem hodge_decomposition_unique (d₀ : W₀ →L[ℝ] W₁) (d₁ : W₁ →L[ℝ] W₂)
    (hd : ∀ x : W₀, d₁ (d₀ x) = 0)
    {σ₁ σ₂ : W₀} {h₁ h₂ u₁ u₂ : W₁}
    (hσ₁ : σ₁ ∈ kerOrth d₀) (hσ₂ : σ₂ ∈ kerOrth d₀)
    (hh₁ : h₁ ∈ harmonicForms d₀ d₁) (hh₂ : h₂ ∈ harmonicForms d₀ d₁)
    (hu₁ : u₁ ∈ kerOrth d₁) (hu₂ : u₂ ∈ kerOrth d₁)
    (heq : d₀ σ₁ + h₁ + u₁ = d₀ σ₂ + h₂ + u₂) :
    σ₁ = σ₂ ∧ h₁ = h₂ ∧ u₁ = u₂ := by
  let δσ := σ₁ - σ₂; let δh := h₁ - h₂; let δu := u₁ - u₂
  have hsum : d₀ δσ + δh + δu = 0 := by
    have : d₀ (σ₁ - σ₂) + (h₁ - h₂) + (u₁ - u₂) =
        (d₀ σ₁ + h₁ + u₁) - (d₀ σ₂ + h₂ + u₂) := by rw [map_sub]; abel
    rw [this, heq, sub_self]
  obtain ⟨o₁₂, o₁₃, o₂₃, _, _, _⟩ := hodge_decomposition_pairwise_ortho d₀ d₁ hd δσ
    ((harmonicForms d₀ d₁).sub_mem hh₁ hh₂) ((kerOrth d₁).sub_mem hu₁ hu₂)
  have h_dσ_zero : d₀ δσ = 0 := inner_self_eq_zero.mp <| by
    have h0 : ⟪d₀ δσ + δh + δu, d₀ δσ⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
    rwa [inner_add_left, inner_add_left, real_inner_comm (d₀ δσ) δh,
      real_inner_comm (d₀ δσ) δu, o₁₂, o₁₃, add_zero, add_zero] at h0
  have h_δh_zero : δh = 0 := inner_self_eq_zero.mp <| by
    have h0 : ⟪d₀ δσ + δh + δu, δh⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
    rwa [inner_add_left, inner_add_left, o₁₂, real_inner_comm δh δu, o₂₃, zero_add, add_zero] at h0
  have h_δu_zero : δu = 0 := inner_self_eq_zero.mp <| by
    have h0 : ⟪d₀ δσ + δh + δu, δu⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
    rwa [inner_add_left, inner_add_left, o₁₃, o₂₃, zero_add, zero_add] at h0
  exact ⟨eq_of_mem_kerOrth_of_map_eq d₀ hσ₁ hσ₂
    (sub_eq_zero.mp (by simpa [δσ, map_sub] using h_dσ_zero)),
    sub_eq_zero.mp h_δh_zero, sub_eq_zero.mp h_δu_zero⟩

private lemma mix_inner_eq_zero_of_kerOrth {d : W₀ →L[ℝ] W₁} {σ : W₀} {v : W₁}
    (hEq : ∀ τ : W₀, ⟪σ, τ⟫_ℝ + ⟪d τ, v⟫_ℝ = 0) : σ ∈ kerOrth d := by
  rw [mem_kerOrth_iff]; intro z hz; have h := hEq z; rwa [hz, inner_zero_left, add_zero] at h

private lemma range_multiplier_eq {d : W₀ →L[ℝ] W₁} {σ : W₀} {v₁ v₂ : W₁}
    (hv₁ : v₁ ∈ d.range) (hv₂ : v₂ ∈ d.range)
    (h1 : ∀ τ : W₀, ⟪σ, τ⟫_ℝ + ⟪d τ, v₁⟫_ℝ = 0)
    (h2 : ∀ τ : W₀, ⟪σ, τ⟫_ℝ + ⟪d τ, v₂⟫_ℝ = 0) : v₁ = v₂ := by
  obtain ⟨τ₁, hτ₁⟩ := hv₁; obtain ⟨τ₂, hτ₂⟩ := hv₂
  change d τ₁ = v₁ at hτ₁; change d τ₂ = v₂ at hτ₂
  have hdiff (z : W₀) : ⟪d z, v₁ - v₂⟫_ℝ = 0 := by
    rw [inner_sub_right]; linarith [h1 z, h2 z]
  have hr : d (τ₁ - τ₂) = v₁ - v₂ := by rw [map_sub, hτ₁, hτ₂]
  have hself : ⟪v₁ - v₂, v₁ - v₂⟫_ℝ = 0 := by simpa [hr] using hdiff (τ₁ - τ₂)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- Combining solutions `(σ_perp, v)` and `(u_perp, p)` of the two mixed Hodge saddle point
systems produces the unique Hodge decomposition of `u`, with harmonic component
`h := u - d₀ σ_perp - u_perp`. -/
theorem hodge_decomposition_of_mixed_solutions (d₀ : W₀ →L[ℝ] W₁) (d₁ : W₁ →L[ℝ] W₂)
    (hd : ∀ x : W₀, d₁ (d₀ x) = 0)
    (u : W₁) {σ_perp : W₀} {v u_perp : W₁} {p : W₂}
    (h1 : ∀ τ : W₀, ⟪σ_perp, τ⟫_ℝ + ⟪d₀ τ, v⟫_ℝ = 0)
    (h2 : ∀ w ∈ d₀.range, ⟪d₀ σ_perp, w⟫_ℝ = ⟪u, w⟫_ℝ)
    (h3 : ∀ w : W₁, ⟪u_perp, w⟫_ℝ + ⟪d₁ w, p⟫_ℝ = 0)
    (h4 : ∀ q ∈ d₁.range, ⟪d₁ u_perp, q⟫_ℝ = ⟪d₁ u, q⟫_ℝ) :
    let h : W₁ := u - d₀ σ_perp - u_perp
    σ_perp ∈ kerOrth d₀ ∧
    h ∈ harmonicForms d₀ d₁ ∧
    u_perp ∈ kerOrth d₁ ∧
    u = d₀ σ_perp + h + u_perp ∧
    ⟪d₀ σ_perp, h⟫_ℝ = 0 ∧
    ⟪d₀ σ_perp, u_perp⟫_ℝ = 0 ∧
    ⟪h, u_perp⟫_ℝ = 0 ∧
    graphInner d₁ (d₀ σ_perp) h = 0 ∧
    graphInner d₁ (d₀ σ_perp) u_perp = 0 ∧
    graphInner d₁ h u_perp = 0 ∧
    (∀ σ' ∈ kerOrth d₀, ∀ h' ∈ harmonicForms d₀ d₁, ∀ u' ∈ kerOrth d₁,
      u = d₀ σ' + h' + u' → σ' = σ_perp ∧ h' = h ∧ u' = u_perp) := by
  intro h
  have hσ_mem : σ_perp ∈ kerOrth d₀ := mix_inner_eq_zero_of_kerOrth h1
  have hu_mem : u_perp ∈ kerOrth d₁ := mix_inner_eq_zero_of_kerOrth h3
  have hdu : d₁ u_perp = d₁ u := by
    have h0 := h4 (d₁ (u_perp - u)) (LinearMap.mem_range_self _ _)
    have h1' : ⟪d₁ (u_perp - u), d₁ (u_perp - u)⟫_ℝ = 0 := by
      calc ⟪d₁ (u_perp - u), d₁ (u_perp - u)⟫_ℝ
          = ⟪d₁ u_perp - d₁ u, d₁ (u_perp - u)⟫_ℝ := by rw [map_sub]
        _ = ⟪d₁ u_perp, d₁ (u_perp - u)⟫_ℝ - ⟪d₁ u, d₁ (u_perp - u)⟫_ℝ := inner_sub_left _ _ _
        _ = 0 := by rw [h0, sub_self]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact inner_self_eq_zero.mp h1')
  have hh_mem : h ∈ harmonicForms d₀ d₁ := by
    rw [mem_harmonicForms_iff]
    refine ⟨by dsimp [h]; rw [map_sub, map_sub, hd σ_perp, hdu, sub_zero, sub_self], fun τ ↦ ?_⟩
    dsimp [h]; rw [inner_sub_left, inner_sub_left]
    have a1 : ⟪u, d₀ τ⟫_ℝ - ⟪d₀ σ_perp, d₀ τ⟫_ℝ = 0 := by
      rw [h2 (d₀ τ) (LinearMap.mem_range_self _ τ), sub_self]
    have a2 : ⟪u_perp, d₀ τ⟫_ℝ = 0 := (mem_kerOrth_iff d₁ u_perp).mp hu_mem (d₀ τ) (hd τ)
    linarith
  have hsum : u = d₀ σ_perp + h + u_perp := by dsimp [h]; abel
  have hortho := hodge_decomposition_pairwise_ortho d₀ d₁ hd σ_perp hh_mem hu_mem
  exact ⟨hσ_mem, hh_mem, hu_mem, hsum, hortho.1, hortho.2.1, hortho.2.2.1,
    hortho.2.2.2.1, hortho.2.2.2.2.1, hortho.2.2.2.2.2,
    fun σ' hσ' h' hh' u' hu' heq' ↦
      hodge_decomposition_unique d₀ d₁ hd hσ' hσ_mem hh' hh_mem hu' hu_mem (heq'.symm.trans hsum)⟩

end HodgeSubspaces

/-- Orthogonal projection onto `kerOrth d` expressed via `d.ker.starProjection`. -/
@[simp]
theorem kerOrth_starProjection {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
    (d : W₁ →L[ℝ] W₂) (x : W₁) :
    (kerOrth d).starProjection x = x - d.ker.starProjection x := by
  have h1 : x - d.ker.starProjection x ∈ kerOrth d := Submodule.sub_starProjection_mem_orthogonal x
  have h2 : x - (x - d.ker.starProjection x) ∈ (kerOrth d)ᗮ := by
    rw [sub_sub_cancel]
    exact Submodule.le_orthogonal_orthogonal d.ker (Submodule.starProjection_apply_mem _ x)
  exact Submodule.eq_starProjection_of_mem_orthogonal h1 h2

/-- Every element in the range of `d` has a preimage in `kerOrth d`. -/
theorem exists_kerOrth_map_eq {W₀ W₁ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
    (d : W₀ →L[ℝ] W₁) {w : W₁} (hw : w ∈ d.range) :
    ∃ σ ∈ kerOrth d, d σ = w := by
  obtain ⟨x, rfl⟩ := hw
  refine ⟨(kerOrth d).starProjection x, Submodule.starProjection_apply_mem _ x, ?_⟩
  rw [kerOrth_starProjection, map_sub]
  have h0 : d (d.ker.starProjection x) = 0 := Submodule.starProjection_apply_mem d.ker x
  rw [h0, sub_zero]; rfl

section ClosedRange

variable {W₀ W₁ : Type*}
variable [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
variable [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]

/-- When a bounded linear operator `d : W₀ →L[ℝ] W₁` between real Hilbert spaces has closed range,
its restriction `kerOrth d →L[ℝ] d.range` is a continuous linear equivalence by the Bounded
Inverse Theorem. -/
def kerOrthEquivRange (d : W₀ →L[ℝ] W₁) (hd : IsClosed (d.range : Set W₁)) :
    kerOrth d ≃L[ℝ] d.range := by
  have hcRange : CompleteSpace d.range := hd.completeSpace_coe
  let T : kerOrth d →L[ℝ] d.range :=
    d.restrict (p := kerOrth d) (q := d.range) fun x _ ↦ LinearMap.mem_range_self _ x
  have hinj : T.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    exact Subtype.ext (eq_zero_of_mem_kerOrth_of_map_eq_zero d x.2 (congrArg Subtype.val hx))
  have hsurj : T.range = ⊤ := by
    rw [Submodule.eq_top_iff']; intro y
    obtain ⟨σ, hσ, hσy⟩ := exists_kerOrth_map_eq d y.2
    exact ⟨⟨σ, hσ⟩, Subtype.ext (by simpa [T] using hσy)⟩
  exact ContinuousLinearEquiv.ofBijective T hinj hsurj

@[simp]
theorem coe_kerOrthEquivRange_apply (d : W₀ →L[ℝ] W₁) (hd : IsClosed (d.range : Set W₁))
    (x : kerOrth d) : ((kerOrthEquivRange d hd x : d.range) : W₁) = d x := by rfl

/-- Applying `d` to `(kerOrthEquivRange d hd).symm y` recovers `y`. -/
theorem map_kerOrthEquivRange_symm (d : W₀ →L[ℝ] W₁) (hd : IsClosed (d.range : Set W₁))
    (y : d.range) : d ((kerOrthEquivRange d hd).symm y) = y :=
  congrArg Subtype.val ((kerOrthEquivRange d hd).apply_symm_apply y)

/-- Closed-range Lagrange-multiplier characterization of `kerOrth d`: an element `σ : W₀` lies
in `kerOrth d` if and only if there exists a unique `v ∈ d.range` such that
`⟪σ, τ⟫_ℝ + ⟪d τ, v⟫_ℝ = 0` for all `τ : W₀`. -/
theorem mem_kerOrth_iff_existsUnique_mixed (d : W₀ →L[ℝ] W₁) (hd : IsClosed (d.range : Set W₁))
    (σ : W₀) :
    σ ∈ kerOrth d ↔ ∃! v : W₁, v ∈ d.range ∧ ∀ τ : W₀, ⟪σ, τ⟫_ℝ + ⟪d τ, v⟫_ℝ = 0 := by
  have hcRange : CompleteSpace d.range := hd.completeSpace_coe
  constructor
  · intro hσ
    let e := kerOrthEquivRange d hd
    let φ : d.range →L[ℝ] ℝ :=
      -((innerSL ℝ σ).comp ((kerOrth d).subtypeL.comp e.symm.toContinuousLinearMap))
    let v₀ : d.range := (InnerProductSpace.toDual ℝ d.range).symm φ
    have hvEq (τ : W₀) : ⟪σ, τ⟫_ℝ + ⟪d τ, (v₀ : W₁)⟫_ℝ = 0 := by
      let τKer : W₀ := d.ker.starProjection τ
      let τPerp : W₀ := (kerOrth d).starProjection τ
      have hτ_eq : τKer + τPerp = τ := by
        dsimp [τKer, τPerp]; rw [kerOrth_starProjection, add_sub_cancel]
      have hτKer_mem : τKer ∈ d.ker := Submodule.starProjection_apply_mem _ _
      have hτPerp_mem : τPerp ∈ kerOrth d := Submodule.starProjection_apply_mem _ _
      have hdτ : d τ = d τPerp := by
        have h1 : d τKer = 0 := hτKer_mem; rw [← hτ_eq, map_add, h1, zero_add]
      have hσ_τ : ⟪σ, τ⟫_ℝ = ⟪σ, τPerp⟫_ℝ := by
        rw [← hτ_eq, inner_add_right, (mem_kerOrth_iff d σ).mp hσ τKer hτKer_mem, zero_add]
      let w : d.range := e ⟨τPerp, hτPerp_mem⟩
      have hw_val : (w : W₁) = d τ := by rw [hdτ]; exact coe_kerOrthEquivRange_apply d hd _
      have hdual : ⟪v₀, w⟫_ℝ = φ w := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := d.range)
      have hφ : φ w = -⟪σ, τPerp⟫_ℝ := by
        change -⟪σ, ((e.symm w : kerOrth d) : W₀)⟫_ℝ = -⟪σ, τPerp⟫_ℝ
        dsimp [w]; rw [e.symm_apply_apply]
      have hv₀_eval : ⟪(v₀ : W₁), d τ⟫_ℝ = -⟪σ, τPerp⟫_ℝ := by
        rw [← hw_val]; change ⟪v₀, w⟫_ℝ = _; rw [hdual, hφ]
      rw [hσ_τ, real_inner_comm (v₀ : W₁) (d τ), hv₀_eval, add_neg_cancel]
    exact ⟨(v₀ : W₁), ⟨v₀.2, hvEq⟩,
      fun v' ⟨hv'Range, hv'Eq⟩ ↦ range_multiplier_eq hv'Range v₀.2 hv'Eq hvEq⟩
  · rintro ⟨_, ⟨_, hvEq⟩, _⟩; exact mix_inner_eq_zero_of_kerOrth hvEq

/-- Existence and uniqueness of `σ_perp ∈ kerOrth d₀` with
`d₀ σ_perp = d₀.range.starProjection u`. -/
theorem existsUnique_kerOrth_map_eq_starProjection (d₀ : W₀ →L[ℝ] W₁)
    (hd₀ : IsClosed (d₀.range : Set W₁)) (u : W₁) :
    ∃! σ_perp : W₀, σ_perp ∈ kerOrth d₀ ∧
      d₀ σ_perp =
        @Submodule.starProjection ℝ W₁ _ _ _ d₀.range
          (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ W₁ _ _ _ _
            hd₀.completeSpace_coe) u := by
  have hd₀range : d₀.range.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ W₁ _ _ _ _ hd₀.completeSpace_coe
  obtain ⟨σ_perp, hσ_mem, hσ_eq⟩ :=
    exists_kerOrth_map_eq d₀ (Submodule.starProjection_apply_mem d₀.range u)
  exact ⟨σ_perp, ⟨hσ_mem, hσ_eq⟩,
    fun σ' ⟨hσ', hσ'_eq⟩ ↦ eq_of_mem_kerOrth_of_map_eq d₀ hσ' hσ_mem (hσ'_eq.trans hσ_eq.symm)⟩

/-- Saddle point characterization of `σ_perp`: `σ_perp ∈ kerOrth d₀` with
`d₀ σ_perp = d₀.range.starProjection u` if and only if there exists a unique `v ∈ d₀.range`
such that `(σ_perp, v)` solves the mixed potential system. -/
theorem hodge_potential_mixed_iff (d₀ : W₀ →L[ℝ] W₁)
    (hd₀ : IsClosed (d₀.range : Set W₁)) (u : W₁) (σ_perp : W₀) :
    (σ_perp ∈ kerOrth d₀ ∧
      d₀ σ_perp =
        @Submodule.starProjection ℝ W₁ _ _ _ d₀.range
          (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ W₁ _ _ _ _
            hd₀.completeSpace_coe) u) ↔
    ∃! v : W₁, v ∈ d₀.range ∧
      (∀ τ : W₀, ⟪σ_perp, τ⟫_ℝ + ⟪d₀ τ, v⟫_ℝ = 0) ∧
      (∀ w ∈ d₀.range, ⟪d₀ σ_perp, w⟫_ℝ = ⟪u, w⟫_ℝ) := by
  have hd₀range : d₀.range.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ W₁ _ _ _ _ hd₀.completeSpace_coe
  have hproj_iff :
      d₀ σ_perp = d₀.range.starProjection u ↔ ∀ w ∈ d₀.range, ⟪d₀ σ_perp, w⟫_ℝ = ⟪u, w⟫_ℝ := by
    refine ⟨fun h w hw ↦ ?_, fun h ↦ (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (⟨σ_perp, rfl⟩ : d₀ σ_perp ∈ d₀.range) fun w hw ↦ by
        rw [inner_sub_left]; change ⟪u, w⟫_ℝ - ⟪d₀ σ_perp, w⟫_ℝ = 0; rw [h w hw, sub_self]).symm⟩
    have h0 := Submodule.starProjection_inner_eq_zero (K := d₀.range) u w hw
    rw [← h, inner_sub_left, sub_eq_zero] at h0; exact h0.symm
  rw [hproj_iff, mem_kerOrth_iff_existsUnique_mixed d₀ hd₀ σ_perp]
  exact ⟨fun ⟨⟨v, ⟨hvR, hvE⟩, hvU⟩, hp⟩ ↦ ⟨v, ⟨hvR, hvE, hp⟩, fun v' ⟨hR, hE, _⟩ ↦ hvU v' ⟨hR, hE⟩⟩,
    fun ⟨v, ⟨hvR, hvE, hp⟩, hvU⟩ ↦ ⟨⟨v, ⟨hvR, hvE⟩, fun v' ⟨hR, hE⟩ ↦ hvU v' ⟨hR, hE, hp⟩⟩, hp⟩⟩

/-- Existence and uniqueness of the mixed solution `(σ_perp, v)` to the Hodge potential
saddle point system. -/
theorem existsUnique_hodge_potential_mixed (d₀ : W₀ →L[ℝ] W₁)
    (hd₀ : IsClosed (d₀.range : Set W₁)) (u : W₁) :
    ∃! s : W₀ × d₀.range,
      (∀ τ : W₀, ⟪s.1, τ⟫_ℝ + ⟪d₀ τ, (s.2 : W₁)⟫_ℝ = 0) ∧
      (∀ w ∈ d₀.range, ⟪d₀ s.1, w⟫_ℝ = ⟪u, w⟫_ℝ) := by
  obtain ⟨σ_perp, hσ, hσ_uniq⟩ := existsUnique_kerOrth_map_eq_starProjection d₀ hd₀ u
  obtain ⟨v, ⟨hvRange, hvEq, hvProj⟩, hv_uniq⟩ := (hodge_potential_mixed_iff d₀ hd₀ u σ_perp).mp hσ
  refine ⟨(σ_perp, ⟨v, hvRange⟩), ⟨hvEq, hvProj⟩, ?_⟩
  rintro ⟨σ', ⟨v', hv'Range⟩⟩ ⟨hEq', hProj'⟩
  have hσ_eq : σ' = σ_perp := hσ_uniq σ' <| (hodge_potential_mixed_iff d₀ hd₀ u σ').mpr
    ⟨v', ⟨hv'Range, hEq', hProj'⟩, fun v'' ⟨hR, hE, _⟩ ↦ range_multiplier_eq hR hv'Range hE hEq'⟩
  subst hσ_eq; have hv_eq : v' = v := hv_uniq v' ⟨hv'Range, hEq', hProj'⟩; subst hv_eq; rfl

/-- Saddle point characterization of `u_perp`: `u_perp` equals the `kerOrth d₁` projection
`(kerOrth d₁).starProjection u` if and only if there exists a unique `p ∈ d₁.range` such that
`(u_perp, p)` solves the mixed `d₁` saddle point system. -/
theorem hodge_dk_mixed_iff {W₂ : Type*} [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
    [CompleteSpace W₂] (d₁ : W₁ →L[ℝ] W₂)
    (hd₁ : IsClosed (d₁.range : Set W₂)) (u u_perp : W₁) :
    u_perp = (kerOrth d₁).starProjection u ↔
    ∃! p : W₂, p ∈ d₁.range ∧
      (∀ v : W₁, ⟪u_perp, v⟫_ℝ + ⟪d₁ v, p⟫_ℝ = 0) ∧
      (∀ q ∈ d₁.range, ⟪d₁ u_perp, q⟫_ℝ = ⟪d₁ u, q⟫_ℝ) := by
  have hker_eq_iff : d₁ u_perp = d₁ u ↔ ∀ q ∈ d₁.range, ⟪d₁ u_perp, q⟫_ℝ = ⟪d₁ u, q⟫_ℝ := by
    refine ⟨fun h q _ ↦ by rw [h], fun h ↦ ?_⟩
    have h0 := h (d₁ (u_perp - u)) (LinearMap.mem_range_self _ _)
    have h1 : ⟪d₁ (u_perp - u), d₁ (u_perp - u)⟫_ℝ = 0 := by
      calc ⟪d₁ (u_perp - u), d₁ (u_perp - u)⟫_ℝ
          = ⟪d₁ u_perp - d₁ u, d₁ (u_perp - u)⟫_ℝ := by rw [map_sub]
        _ = ⟪d₁ u_perp, d₁ (u_perp - u)⟫_ℝ - ⟪d₁ u, d₁ (u_perp - u)⟫_ℝ := inner_sub_left _ _ _
        _ = 0 := by rw [h0, sub_self]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact inner_self_eq_zero.mp h1)
  have hproj_iff :
      u_perp = (kerOrth d₁).starProjection u ↔ u_perp ∈ kerOrth d₁ ∧ d₁ u_perp = d₁ u := by
    refine ⟨?_, fun ⟨hu_mem, hdu⟩ ↦ (Submodule.eq_starProjection_of_mem_orthogonal hu_mem <| by
      rw [kerOrth, Submodule.orthogonal_orthogonal]; change d₁ (u - u_perp) = 0
      rw [map_sub, hdu, sub_self]).symm⟩
    rintro rfl
    refine ⟨Submodule.starProjection_apply_mem _ u, ?_⟩
    rw [kerOrth_starProjection, map_sub]
    have h0 : d₁ (d₁.ker.starProjection u) = 0 := Submodule.starProjection_apply_mem d₁.ker u
    rw [h0, sub_zero]
  rw [hproj_iff, hker_eq_iff, mem_kerOrth_iff_existsUnique_mixed d₁ hd₁ u_perp]
  exact ⟨fun ⟨⟨p, ⟨hpR, hpE⟩, hpU⟩, hk⟩ ↦ ⟨p, ⟨hpR, hpE, hk⟩, fun p' ⟨hR, hE, _⟩ ↦ hpU p' ⟨hR, hE⟩⟩,
    fun ⟨p, ⟨hpR, hpE, hk⟩, hpU⟩ ↦ ⟨⟨p, ⟨hpR, hpE⟩, fun p' ⟨hR, hE⟩ ↦ hpU p' ⟨hR, hE, hk⟩⟩, hk⟩⟩

/-- Existence and uniqueness of the mixed solution `(u_perp, p)` to the `d₁` saddle point
system. -/
theorem existsUnique_hodge_dk_mixed {W₂ : Type*} [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
    [CompleteSpace W₂] (d₁ : W₁ →L[ℝ] W₂)
    (hd₁ : IsClosed (d₁.range : Set W₂)) (u : W₁) :
    ∃! s : W₁ × d₁.range,
      (∀ v : W₁, ⟪s.1, v⟫_ℝ + ⟪d₁ v, (s.2 : W₂)⟫_ℝ = 0) ∧
      (∀ q ∈ d₁.range, ⟪d₁ s.1, q⟫_ℝ = ⟪d₁ u, q⟫_ℝ) := by
  let u_perp := (kerOrth d₁).starProjection u
  obtain ⟨p, ⟨hpRange, hpEq, hpProj⟩, hp_uniq⟩ := (hodge_dk_mixed_iff d₁ hd₁ u u_perp).mp rfl
  refine ⟨(u_perp, ⟨p, hpRange⟩), ⟨hpEq, hpProj⟩, ?_⟩
  rintro ⟨u', ⟨p', hp'Range⟩⟩ ⟨hEq', hProj'⟩
  have hu'_eq : u' = u_perp := (hodge_dk_mixed_iff d₁ hd₁ u u').mpr
    ⟨p', ⟨hp'Range, hEq', hProj'⟩, fun p'' ⟨hR, hE, _⟩ ↦ range_multiplier_eq hR hp'Range hE hEq'⟩
  subst hu'_eq; have hp_eq : p' = p := hp_uniq p' ⟨hp'Range, hEq', hProj'⟩; subst hp_eq; rfl

end ClosedRange

section HodgeDecompComplete

variable {W₀ W₁ W₂ : Type*}
variable [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
variable [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
variable [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

/-- **Hodge decomposition theorem**: if `d₀.range` is closed and `d₁ ∘ d₀ = 0`, every `u : W₁`
decomposes uniquely as `u = d₀ σ_perp + h + u_perp` with `σ_perp ∈ kerOrth d₀`,
`h ∈ harmonicForms d₀ d₁`, and `u_perp ∈ kerOrth d₁`, and the three components are pairwise
orthogonal for both `⟪·, ·⟫_ℝ` and `graphInner d₁`. -/
theorem hodge_decomposition [CompleteSpace W₀] (d₀ : W₀ →L[ℝ] W₁) (d₁ : W₁ →L[ℝ] W₂)
    (hd₀ : IsClosed (d₀.range : Set W₁)) (hd : ∀ x : W₀, d₁ (d₀ x) = 0) (u : W₁) :
    ∃! p : kerOrth d₀ × harmonicForms d₀ d₁ × kerOrth d₁,
      u = d₀ p.1 + (p.2.1 : W₁) + (p.2.2 : W₁) ∧
      ⟪d₀ p.1, (p.2.1 : W₁)⟫_ℝ = 0 ∧
      ⟪d₀ p.1, (p.2.2 : W₁)⟫_ℝ = 0 ∧
      ⟪(p.2.1 : W₁), (p.2.2 : W₁)⟫_ℝ = 0 ∧
      graphInner d₁ (d₀ p.1) (p.2.1 : W₁) = 0 ∧
      graphInner d₁ (d₀ p.1) (p.2.2 : W₁) = 0 ∧
      graphInner d₁ (p.2.1 : W₁) (p.2.2 : W₁) = 0 := by
  have hd₀range : d₀.range.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ W₁ _ _ _ _ hd₀.completeSpace_coe
  let u₀ : W₁ := d₁.ker.starProjection u
  let u_perp : W₁ := (kerOrth d₁).starProjection u
  have hu_split : u = u₀ + u_perp := by
    dsimp [u₀, u_perp]; rw [kerOrth_starProjection, add_sub_cancel]
  let w : W₁ := d₀.range.starProjection u₀
  obtain ⟨σ_perp, hσ_mem, hσ_eq⟩ :=
    exists_kerOrth_map_eq d₀ (Submodule.starProjection_apply_mem _ u₀)
  let h : W₁ := u₀ - w
  have hh_mem : h ∈ harmonicForms d₀ d₁ :=
    ⟨d₁.ker.sub_mem (Submodule.starProjection_apply_mem _ u)
      (by dsimp [w]; rw [← hσ_eq]; exact hd σ_perp),
      Submodule.sub_starProjection_mem_orthogonal u₀⟩
  have hu_perp_mem : u_perp ∈ kerOrth d₁ := Submodule.starProjection_apply_mem _ u
  have hu_decomp : u = d₀ σ_perp + h + u_perp := by
    rw [hσ_eq]; dsimp [h]; rw [add_sub_cancel, ← hu_split]
  refine ⟨(⟨σ_perp, hσ_mem⟩, ⟨h, hh_mem⟩, ⟨u_perp, hu_perp_mem⟩),
    ⟨hu_decomp, hodge_decomposition_pairwise_ortho d₀ d₁ hd σ_perp hh_mem hu_perp_mem⟩, ?_⟩
  rintro ⟨⟨σ', hσ'⟩, ⟨h', hh'⟩, ⟨u', hu'⟩⟩ ⟨heq', _⟩
  rcases hodge_decomposition_unique d₀ d₁ hd hσ' hσ_mem hh' hh_mem hu' hu_perp_mem
    (heq'.symm.trans hu_decomp) with ⟨rfl, rfl, rfl⟩
  rfl

/-- Identification of the Hodge decomposition components via orthogonal projections onto
`d₀.range` and `kerOrth d₁`. -/
theorem hodge_decomposition_starProjection (d₀ : W₀ →L[ℝ] W₁) (d₁ : W₁ →L[ℝ] W₂)
    (hd₀ : IsClosed (d₀.range : Set W₁)) (hd : ∀ x : W₀, d₁ (d₀ x) = 0)
    (u : W₁) {σ_perp : W₀} {h u_perp : W₁}
    (hh : h ∈ harmonicForms d₀ d₁) (hu : u_perp ∈ kerOrth d₁)
    (hsum : u = d₀ σ_perp + h + u_perp) :
    d₀ σ_perp =
      @Submodule.starProjection ℝ W₁ _ _ _ d₀.range
        (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ W₁ _ _ _ _
          hd₀.completeSpace_coe) u ∧
    u_perp = (kerOrth d₁).starProjection u ∧
    h = u - d₀ σ_perp - u_perp := by
  have hd₀range : d₀.range.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ W₁ _ _ _ _ hd₀.completeSpace_coe
  have hu_sub : u - d₀ σ_perp ∈ d₀.rangeᗮ := by
    rw [show u - d₀ σ_perp = h + u_perp by rw [hsum]; abel]
    exact d₀.rangeᗮ.add_mem hh.2 (Submodule.orthogonal_le (by rintro _ ⟨x, rfl⟩; exact hd x) hu)
  have h_orth_mem : u - u_perp ∈ (kerOrth d₁)ᗮ := by
    rw [kerOrth, Submodule.orthogonal_orthogonal,
      show u - u_perp = d₀ σ_perp + h by rw [hsum]; abel]
    exact d₁.ker.add_mem (hd σ_perp) hh.1
  exact ⟨(Submodule.eq_starProjection_of_mem_orthogonal (⟨σ_perp, rfl⟩ : d₀ σ_perp ∈ d₀.range)
      hu_sub).symm,
    (Submodule.eq_starProjection_of_mem_orthogonal hu h_orth_mem).symm, by rw [hsum]; abel⟩

end HodgeDecompComplete

section SurjectiveLBB

variable {V Q : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Any surjective continuous linear map `D : V →L[ℝ] Q` between real Hilbert spaces
automatically satisfies the LBB inf–sup condition `(DStar D).SatisfiesInfSupWith β` for a
positive constant `β`. -/
theorem dStar_satisfiesInfSupWith_of_surjective {D : V →L[ℝ] Q}
    (hsurj : Function.Surjective D) :
    ∃ β > 0, (DStar D).SatisfiesInfSupWith β := by
  have hrange : D.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hclosed : IsClosed (D.range : Set Q) := by rw [hrange]; exact isClosed_univ
  let e : kerOrth D ≃L[ℝ] D.range := kerOrthEquivRange D hclosed
  let C : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, ContinuousLinearMap.satisfiesInfSupWith_iff.mpr
    ⟨inv_pos.mpr hC_pos, fun q ↦ ?_⟩⟩
  by_cases hq : ‖q‖ = 0
  · rw [hq, mul_zero]; exact norm_nonneg _
  · have hq_pos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq)
    have hmem : q ∈ D.range := hrange.symm ▸ Submodule.mem_top
    let v : V := (e.symm ⟨q, hmem⟩ : kerOrth D)
    have hDv : D v = q := map_kerOrthEquivRange_symm D hclosed ⟨q, hmem⟩
    have hv_norm : ‖v‖ ≤ C * ‖q‖ := by
      have h1 : ‖e.symm ⟨q, hmem⟩‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖(⟨q, hmem⟩ : D.range)‖ :=
        e.symm.toContinuousLinearMap.le_opNorm ⟨q, hmem⟩
      have h2 : ‖e.symm.toContinuousLinearMap‖ * ‖q‖ ≤ C * ‖q‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg q)
      exact h1.trans h2
    have hinner : ‖q‖ ^ 2 ≤ ‖DStar D q‖ * ‖v‖ := by
      calc ‖q‖ ^ 2 = ⟪D v, q⟫_ℝ := by rw [hDv, real_inner_self_eq_norm_sq]
        _ = DStar D q v := (DStar_apply D q v).symm
        _ ≤ ‖DStar D q v‖ := (Real.norm_eq_abs _).symm ▸ le_abs_self _
        _ ≤ ‖DStar D q‖ * ‖v‖ := (DStar D q).le_opNorm v
    have hmul : ‖q‖ ^ 2 ≤ ‖DStar D q‖ * (C * ‖q‖) :=
      hinner.trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
    have hdiv : ‖q‖ ≤ C * ‖DStar D q‖ :=
      le_of_mul_le_mul_right (by nlinarith : ‖q‖ * ‖q‖ ≤ (C * ‖DStar D q‖) * ‖q‖) hq_pos
    rw [inv_mul_eq_div, div_le_iff₀ hC_pos]; linarith

end SurjectiveLBB

section HodgeSaddleBridge

variable {W₀ W₁ : Type*}
variable [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
variable [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]

/-- Surjective codomain restriction `W₀ →L[ℝ] d.range` of a bounded linear operator `d`. -/
def hodgeSurjOp (d : W₀ →L[ℝ] W₁) : W₀ →L[ℝ] d.range :=
  d.codRestrict d.range (fun x ↦ LinearMap.mem_range_self _ x)

@[simp]
theorem coe_hodgeSurjOp_apply (d : W₀ →L[ℝ] W₁) (x : W₀) :
    ((hodgeSurjOp d x : d.range) : W₁) = d x := by rfl

/-- `hodgeSurjOp d` is surjective onto `d.range`. -/
theorem hodgeSurjOp_surjective (d : W₀ →L[ℝ] W₁) : Function.Surjective (hodgeSurjOp d) := by
  rintro ⟨_, ⟨x, rfl⟩⟩; exact ⟨x, rfl⟩

/-- The underlying inner product on `W` packaged as a continuous bilinear form. -/
def hodgeInnerForm (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] :
    W →L[ℝ] W →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ W).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem hodgeInnerForm_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (u v : W) : hodgeInnerForm W u v = ⟪u, v⟫_ℝ := by rfl

/-- The inner-product form `hodgeInnerForm W₀` satisfies `(A1)` with constant `1` (in fact `(A3)`)
and has operator norm at most `1`. -/
theorem hodge_satisfiesA1_inner [CompleteSpace W₀] (d : W₀ →L[ℝ] W₁) :
    SatisfiesA1 (hodgeInnerForm W₀) (hodgeSurjOp d) 1 ∧ ‖hodgeInnerForm W₀‖ ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [satisfiesA1_def, isSymmForm_def]
    refine ⟨fun u v ↦ real_inner_comm v u, one_pos, fun u ↦ real_inner_self_nonneg,
      fun z _ ↦ by simp⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm u v

/-- Whenever `d : W₀ →L[ℝ] W₁` has closed range, the Hodge saddle-point operator pair
`(hodgeInnerForm W₀, hodgeSurjOp d)` is well-posed (`IsSaddleWellPosed`) for some `β > 0`. -/
theorem hodge_isSaddleWellPosed [CompleteSpace W₀] [CompleteSpace W₁]
    (d : W₀ →L[ℝ] W₁) (hd : IsClosed (d.range : Set W₁)) :
    ∃ β > 0, IsSaddleWellPosed (hodgeInnerForm W₀) (hodgeSurjOp d) 1 β := by
  have hc : CompleteSpace d.range := hd.completeSpace_coe
  obtain ⟨β, hβpos, hβ⟩ := dStar_satisfiesInfSupWith_of_surjective (hodgeSurjOp_surjective d)
  exact ⟨β, hβpos, (hodge_satisfiesA1_inner d).1.isSaddleWellPosed hβ⟩

/-- Direct bridge between the mixed potential system for `u : W₁` and `IsSaddleSolution` on
`(W₀, d₀.range)`. -/
theorem hodge_potential_isSaddleSolution_iff [CompleteSpace W₀] (d₀ : W₀ →L[ℝ] W₁) (u : W₁)
    (σ_perp : W₀) (v : d₀.range) :
    IsSaddleSolution (hodgeInnerForm W₀) (hodgeSurjOp d₀) 0
      ((innerSL ℝ u).comp d₀.range.subtypeL) σ_perp v ↔
    (∀ τ : W₀, ⟪σ_perp, τ⟫_ℝ + ⟪d₀ τ, (v : W₁)⟫_ℝ = 0) ∧
    (∀ w ∈ d₀.range, ⟪d₀ σ_perp, w⟫_ℝ = ⟪u, w⟫_ℝ) := by
  rw [isSaddleSolution_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun w hw ↦ h2 ⟨w, hw⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun q ↦ h2 q.1 q.2⟩⟩

/-- Direct bridge between the mixed `d₁` system for `u : W₁` and `IsSaddleSolution` on
`(W₁, d₁.range)`. -/
theorem hodge_dk_isSaddleSolution_iff {W₂ : Type*} [NormedAddCommGroup W₂]
    [InnerProductSpace ℝ W₂] [CompleteSpace W₁] (d₁ : W₁ →L[ℝ] W₂) (u u_perp : W₁)
    (p : d₁.range) :
    IsSaddleSolution (hodgeInnerForm W₁) (hodgeSurjOp d₁) 0
      ((innerSL ℝ (d₁ u)).comp d₁.range.subtypeL) u_perp p ↔
    (∀ v : W₁, ⟪u_perp, v⟫_ℝ + ⟪d₁ v, (p : W₂)⟫_ℝ = 0) ∧
    (∀ q ∈ d₁.range, ⟪d₁ u_perp, q⟫_ℝ = ⟪d₁ u, q⟫_ℝ) := by
  rw [isSaddleSolution_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun q hq ↦ h2 ⟨q, hq⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun q ↦ h2 q.1 q.2⟩⟩

end HodgeSaddleBridge

section FourthOrder

variable {X Y H_Q : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable [NormedAddCommGroup H_Q] [InnerProductSpace ℝ H_Q]

/-- Gradient-coupling constraint operator `D (v₀, v₁) = gradOp v₀ - inclOp v₁` on the product
Hilbert space `WithLp 2 (X × Y)`. -/
def fourthOrderD (gradOp : X →L[ℝ] H_Q) (inclOp : Y →L[ℝ] H_Q) :
    WithLp 2 (X × Y) →L[ℝ] H_Q :=
  gradOp.comp (WithLp.fstL 2 ℝ X Y) - inclOp.comp (WithLp.sndL 2 ℝ X Y)

@[simp]
theorem fourthOrderD_apply (gradOp : X →L[ℝ] H_Q) (inclOp : Y →L[ℝ] H_Q)
    (v : WithLp 2 (X × Y)) :
    fourthOrderD gradOp inclOp v = gradOp (WithLp.ofLp v).1 - inclOp (WithLp.ofLp v).2 := by rfl

/-- Surjective range restriction of `fourthOrderD gradOp inclOp` onto its closed range. -/
def fourthOrderSurjD (gradOp : X →L[ℝ] H_Q) (inclOp : Y →L[ℝ] H_Q) :
    WithLp 2 (X × Y) →L[ℝ] (fourthOrderD gradOp inclOp).range :=
  (fourthOrderD gradOp inclOp).codRestrict (fourthOrderD gradOp inclOp).range
    (fun v ↦ LinearMap.mem_range_self _ v)

@[simp]
theorem coe_fourthOrderSurjD_apply (gradOp : X →L[ℝ] H_Q) (inclOp : Y →L[ℝ] H_Q)
    (v : WithLp 2 (X × Y)) :
    ((fourthOrderSurjD gradOp inclOp v : (fourthOrderD gradOp inclOp).range) : H_Q) =
      gradOp (WithLp.ofLp v).1 - inclOp (WithLp.ofLp v).2 := by rfl

/-- `fourthOrderSurjD` is surjective onto the range of `fourthOrderD`. -/
theorem fourthOrderSurjD_surjective (gradOp : X →L[ℝ] H_Q) (inclOp : Y →L[ℝ] H_Q) :
    Function.Surjective (fourthOrderSurjD gradOp inclOp) := by
  rintro ⟨_, ⟨v, rfl⟩⟩; exact ⟨v, rfl⟩

/-- Kernel characterization: `v ∈ kerD (fourthOrderSurjD gradOp inclOp)` if and only if
`gradOp v.1 = inclOp v.2`. -/
theorem mem_kerD_fourthOrderSurjD_iff (gradOp : X →L[ℝ] H_Q) (inclOp : Y →L[ℝ] H_Q)
    (v : WithLp 2 (X × Y)) :
    v ∈ kerD (fourthOrderSurjD gradOp inclOp) ↔
      gradOp (WithLp.ofLp v).1 = inclOp (WithLp.ofLp v).2 := by
  rw [mem_kerD_iff, Subtype.ext_iff, coe_fourthOrderSurjD_apply, Submodule.coe_zero, sub_eq_zero]

/-- Decoupled product bilinear form `a((u₀, u₁), (v₀, v₁)) = a₀(u₀, v₀) + a₁(u₁, v₁)` on
`WithLp 2 (X × Y)`. -/
def fourthOrderForm (a₀ : X →L[ℝ] X →L[ℝ] ℝ) (a₁ : Y →L[ℝ] Y →L[ℝ] ℝ) :
    WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y) →L[ℝ] ℝ :=
  a₀.bilinearComp (WithLp.fstL 2 ℝ X Y) (WithLp.fstL 2 ℝ X Y) +
    a₁.bilinearComp (WithLp.sndL 2 ℝ X Y) (WithLp.sndL 2 ℝ X Y)

@[simp]
theorem fourthOrderForm_apply (a₀ : X →L[ℝ] X →L[ℝ] ℝ) (a₁ : Y →L[ℝ] Y →L[ℝ] ℝ)
    (u v : WithLp 2 (X × Y)) :
    fourthOrderForm a₀ a₁ u v =
      a₀ (WithLp.ofLp u).1 (WithLp.ofLp v).1 + a₁ (WithLp.ofLp u).2 (WithLp.ofLp v).2 := by rfl

/-- Product linear functional `F(v₀, v₁) = L₀(v₀) + L₁(v₁)` on `WithLp 2 (X × Y)`. -/
def fourthOrderRhs (L₀ : StrongDual ℝ X) (L₁ : StrongDual ℝ Y) :
    StrongDual ℝ (WithLp 2 (X × Y)) :=
  L₀.comp (WithLp.fstL 2 ℝ X Y) + L₁.comp (WithLp.sndL 2 ℝ X Y)

@[simp]
theorem fourthOrderRhs_apply (L₀ : StrongDual ℝ X) (L₁ : StrongDual ℝ Y)
    (v : WithLp 2 (X × Y)) :
    fourthOrderRhs L₀ L₁ v = L₀ (WithLp.ofLp v).1 + L₁ (WithLp.ofLp v).2 := by rfl

/-- Operator-norm continuity bound `‖fourthOrderForm a₀ a₁‖ ≤ max ‖a₀‖ ‖a₁‖` on
`WithLp 2 (X × Y)`. -/
theorem norm_fourthOrderForm_le (a₀ : X →L[ℝ] X →L[ℝ] ℝ) (a₁ : Y →L[ℝ] Y →L[ℝ] ℝ) :
    ‖fourthOrderForm a₀ a₁‖ ≤ max ‖a₀‖ ‖a₁‖ := by
  have hM : 0 ≤ max ‖a₀‖ ‖a₁‖ := le_max_of_le_left (norm_nonneg a₀)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg u)) fun v ↦ ?_
  have h0 : |a₀ u.fst v.fst| ≤ max ‖a₀‖ ‖a₁‖ * (‖u.fst‖ * ‖v.fst‖) := by
    have hle := a₀.le_opNorm₂ u.fst v.fst
    rw [Real.norm_eq_abs] at hle
    exact hle.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (norm_nonneg _))
  have h1 : |a₁ u.snd v.snd| ≤ max ‖a₀‖ ‖a₁‖ * (‖u.snd‖ * ‖v.snd‖) := by
    have hle := a₁.le_opNorm₂ u.snd v.snd
    rw [Real.norm_eq_abs] at hle
    exact hle.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _))
  have hcs : ‖u.fst‖ * ‖v.fst‖ + ‖u.snd‖ * ‖v.snd‖ ≤ ‖u‖ * ‖v‖ := by
    have hsq : (‖u.fst‖ * ‖v.fst‖ + ‖u.snd‖ * ‖v.snd‖) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2 u, WithLp.prod_norm_sq_eq_of_L2 v]
      nlinarith [sq_nonneg (‖u.fst‖ * ‖v.snd‖ - ‖u.snd‖ * ‖v.fst‖)]
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  rw [Real.norm_eq_abs, fourthOrderForm_apply]
  calc |a₀ u.fst v.fst + a₁ u.snd v.snd|
      ≤ |a₀ u.fst v.fst| + |a₁ u.snd v.snd| := abs_add_le _ _
    _ ≤ max ‖a₀‖ ‖a₁‖ * (‖u.fst‖ * ‖v.fst‖ + ‖u.snd‖ * ‖v.snd‖) := by linarith
    _ ≤ max ‖a₀‖ ‖a₁‖ * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs hM
    _ = max ‖a₀‖ ‖a₁‖ * ‖u‖ * ‖v‖ := by ring

/-- Well-posedness of the fourth-order gradient-coupled saddle-point formulation: inf–sup
stability of `fourthOrderForm a₀ a₁` and its transpose on `kerD` plus closed range of
`fourthOrderD` implies `IsSaddleWellPosed`. -/
theorem fourthOrder_isSaddleWellPosed [CompleteSpace X] [CompleteSpace Y] [CompleteSpace H_Q]
    (gradOp : X →L[ℝ] H_Q) (inclOp : Y →L[ℝ] H_Q)
    (hd : IsClosed ((fourthOrderD gradOp inclOp).range : Set H_Q))
    (a₀ : X →L[ℝ] X →L[ℝ] ℝ) (a₁ : Y →L[ℝ] Y →L[ℝ] ℝ) {α : ℝ}
    (hα : (aOnKer (fourthOrderForm a₀ a₁) (fourthOrderSurjD gradOp inclOp)).SatisfiesInfSupWith α)
    (hα' : (aOnKer (fourthOrderForm a₀ a₁)
      (fourthOrderSurjD gradOp inclOp)).flip.SatisfiesInfSupWith α) :
    ∃ β > 0, IsSaddleWellPosed (fourthOrderForm a₀ a₁) (fourthOrderSurjD gradOp inclOp) α β := by
  have hc : CompleteSpace (fourthOrderD gradOp inclOp).range := hd.completeSpace_coe
  obtain ⟨β, hβpos, hβ⟩ :=
    dStar_satisfiesInfSupWith_of_surjective (fourthOrderSurjD_surjective gradOp inclOp)
  exact ⟨β, hβpos, (isSaddleWellPosed_def _ _ _ _).mpr ⟨hα, hα', hβ⟩⟩

/-- Equivalence between the homogeneous fourth-order saddle-point problem on `WithLp 2 (X × Y)`
and the conforming primal variational problem restricted to `kerD (fourthOrderSurjD gradOp inclOp)`:
`u` solves the conforming primal problem if and only if there exists a unique multiplier `p` such
that `(u, p)` satisfies `IsSaddleSolution`. -/
theorem fourthOrder_isSaddleSolution_iff [CompleteSpace X] [CompleteSpace Y] [CompleteSpace H_Q]
    (gradOp : X →L[ℝ] H_Q) (inclOp : Y →L[ℝ] H_Q)
    (hd : IsClosed ((fourthOrderD gradOp inclOp).range : Set H_Q))
    (a₀ : X →L[ℝ] X →L[ℝ] ℝ) (a₁ : Y →L[ℝ] Y →L[ℝ] ℝ)
    (L₀ : StrongDual ℝ X) (L₁ : StrongDual ℝ Y) (u : WithLp 2 (X × Y)) :
    (gradOp (WithLp.ofLp u).1 = inclOp (WithLp.ofLp u).2 ∧
      ∀ v : WithLp 2 (X × Y), gradOp (WithLp.ofLp v).1 = inclOp (WithLp.ofLp v).2 →
        a₀ (WithLp.ofLp u).1 (WithLp.ofLp v).1 + a₁ (WithLp.ofLp u).2 (WithLp.ofLp v).2 =
          L₀ (WithLp.ofLp v).1 + L₁ (WithLp.ofLp v).2) ↔
    ∃! p : (fourthOrderD gradOp inclOp).range,
      IsSaddleSolution (fourthOrderForm a₀ a₁) (fourthOrderSurjD gradOp inclOp)
        (fourthOrderRhs L₀ L₁) 0 u p := by
  have hc : CompleteSpace (fourthOrderD gradOp inclOp).range := hd.completeSpace_coe
  let D := fourthOrderSurjD gradOp inclOp
  let D₀ := fourthOrderD gradOp inclOp
  let a := fourthOrderForm a₀ a₁
  let F := fourthOrderRhs L₀ L₁
  constructor
  · rintro ⟨hu_ker_eq, hprimal⟩
    have hu_ker : D u = 0 := mem_kerD_iff.mp
      ((mem_kerD_fourthOrderSurjD_iff gradOp inclOp u).mpr hu_ker_eq)
    let r : StrongDual ℝ (WithLp 2 (X × Y)) := F - a u
    have hr_ker (z : WithLp 2 (X × Y)) (hz : D₀ z = 0) : r z = 0 := by
      have hzeq : gradOp (WithLp.ofLp z).1 = inclOp (WithLp.ofLp z).2 := sub_eq_zero.mp hz
      change F z - a u z = 0
      rw [fourthOrderRhs_apply, fourthOrderForm_apply, hprimal z hzeq, sub_self]
    let e : kerOrth D₀ ≃L[ℝ] D₀.range := kerOrthEquivRange D₀ hd
    let φ : StrongDual ℝ D₀.range :=
      r.comp ((kerOrth D₀).subtypeL.comp e.symm.toContinuousLinearMap)
    let p₀ : D₀.range := (InnerProductSpace.toDual ℝ D₀.range).symm φ
    have hp₀_eq (v : WithLp 2 (X × Y)) : a u v + ⟪D v, p₀⟫_ℝ = F v := by
      let vKer := D₀.ker.starProjection v
      let vPerp := (kerOrth D₀).starProjection v
      have hv_split : vKer + vPerp = v := by
        dsimp [vKer, vPerp]; rw [kerOrth_starProjection, add_sub_cancel]
      have hvKer_mem : D₀ vKer = 0 := Submodule.starProjection_apply_mem D₀.ker v
      have hvPerp_mem : vPerp ∈ kerOrth D₀ := Submodule.starProjection_apply_mem _ v
      have hDv : D v = e ⟨vPerp, hvPerp_mem⟩ := Subtype.ext <| by
        change D₀ v = D₀ vPerp; rw [← hv_split, map_add, hvKer_mem, zero_add]
      have hrv : r v = r vPerp := by rw [← hv_split, map_add, hr_ker vKer hvKer_mem, zero_add]
      have hdual : ⟪p₀, D v⟫_ℝ = φ (D v) := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      have hφ : φ (D v) = r vPerp := by
        change r ((e.symm (D v) : kerOrth D₀) : WithLp 2 (X × Y)) = r vPerp
        rw [hDv, e.symm_apply_apply]
      have hinner : ⟪D v, p₀⟫_ℝ = r v := by rw [real_inner_comm, hdual, hφ, hrv]
      have : r v = F v - a u v := rfl
      linarith
    refine ⟨p₀, (isSaddleSolution_def a D F 0 u p₀).mpr ⟨hp₀_eq, fun q ↦ by simp [hu_ker]⟩,
      fun p' hp' ↦ ?_⟩
    dsimp only at hp'
    rw [isSaddleSolution_def] at hp'
    have hdiff (v : WithLp 2 (X × Y)) : ⟪D v, p' - p₀⟫_ℝ = 0 := by
      rw [inner_sub_right]; linarith [hp'.1 v, hp₀_eq v]
    obtain ⟨v₀, hv₀⟩ := fourthOrderSurjD_surjective gradOp inclOp (p' - p₀)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (by have h := hdiff v₀; rwa [hv₀] at h))
  · rintro ⟨p, hp, -⟩
    rw [isSaddleSolution_def] at hp
    have hu_ker : D u = 0 := inner_self_eq_zero.mp (by exact hp.2 (D u))
    refine ⟨(mem_kerD_fourthOrderSurjD_iff gradOp inclOp u).mp (mem_kerD_iff.mpr hu_ker),
      fun v hveq ↦ ?_⟩
    have hv_ker : D v = 0 := mem_kerD_iff.mp
      ((mem_kerD_fourthOrderSurjD_iff gradOp inclOp v).mpr hveq)
    have h := hp.1 v; rwa [hv_ker, inner_zero_left, add_zero] at h

end FourthOrder

section KirchhoffWitness

/-- Concrete frequency-shifted bilinear form on `WithLp 2 (ℝ × ℝ)`:
`a((u₀, u₁), (v₀, v₁)) = -ω² * u₀ * v₀ + u₁ * v₁`. -/
def kirchhoffWitnessForm (ω : ℝ) :
    WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  fourthOrderForm ((-(ω ^ 2)) • hodgeInnerForm ℝ) (hodgeInnerForm ℝ)

/-- Concrete gradient-coupling operator `D(v₀, v₁) = v₀ - v₁` on `WithLp 2 (ℝ × ℝ)`. -/
def kirchhoffWitnessD : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  fourthOrderD (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)

/-- For every frequency `ω > 0` with `ω ≠ 1`, the frequency-shifted form `kirchhoffWitnessForm ω`
is genuinely indefinite on `WithLp 2 (ℝ × ℝ)`, while the saddle-point system
`(kirchhoffWitnessForm ω, kirchhoffWitnessD)` is well-posed with explicit kernel inf–sup constant
`|1 - ω ^ 2| / 2` and LBB constant `√2`. -/
theorem kirchhoffWitness_indefinite_and_wellPosed {ω : ℝ} (hω : 0 < ω) (hne : ω ≠ 1) :
    (∃ u : WithLp 2 (ℝ × ℝ), kirchhoffWitnessForm ω u u < 0) ∧
    (∃ v : WithLp 2 (ℝ × ℝ), 0 < kirchhoffWitnessForm ω v v) ∧
    IsSaddleWellPosed (kirchhoffWitnessForm ω) kirchhoffWitnessD
      (|1 - ω ^ 2| / 2) (Real.sqrt 2) := by
  refine ⟨⟨WithLp.toLp 2 (1, 0), ?_⟩, ⟨WithLp.toLp 2 (0, 1), ?_⟩, ?_⟩
  · change (-(ω ^ 2)) * (1 * 1) + (0 * 0) < 0; nlinarith
  · change (-(ω ^ 2)) * (0 * 0) + (1 * 1) > 0; norm_num
  · have hdiff_ne : 1 - ω ^ 2 ≠ 0 := by
      intro h0
      rcases sq_eq_one_iff.mp (by linarith : ω ^ 2 = 1) with rfl | hneg
      · exact hne rfl
      · linarith
    have hα_pos : 0 < |1 - ω ^ 2| / 2 := div_pos (abs_pos.mpr hdiff_ne) two_pos
    have hker_eval (z w : kerD kirchhoffWitnessD) :
        aOnKer (kirchhoffWitnessForm ω) kirchhoffWitnessD z w =
          ((1 - ω ^ 2) / 2) * ⟪z, w⟫_ℝ := by
      have hz : (WithLp.ofLp z.1).1 = (WithLp.ofLp z.1).2 := sub_eq_zero.mp (mem_kerD_iff.mp z.2)
      have hw : (WithLp.ofLp w.1).1 = (WithLp.ofLp w.1).2 := sub_eq_zero.mp (mem_kerD_iff.mp w.2)
      rw [aOnKer_apply, kirchhoffWitnessForm, fourthOrderForm_apply, smul_apply, smul_apply,
        smul_eq_mul, hodgeInnerForm_apply, hodgeInnerForm_apply]
      change -(ω ^ 2) * ((WithLp.ofLp w.1).1 * (WithLp.ofLp z.1).1) +
        (WithLp.ofLp w.1).2 * (WithLp.ofLp z.1).2 =
        ((1 - ω ^ 2) / 2) *
          ((WithLp.ofLp w.1).1 * (WithLp.ofLp z.1).1 + (WithLp.ofLp w.1).2 * (WithLp.ofLp z.1).2)
      rw [hz, hw]; ring
    have hinf_aux (B : kerD kirchhoffWitnessD →L[ℝ] kerD kirchhoffWitnessD →L[ℝ] ℝ)
        (hB : ∀ z w, B z w = ((1 - ω ^ 2) / 2) * ⟪z, w⟫_ℝ) :
        B.SatisfiesInfSupWith (|1 - ω ^ 2| / 2) := by
      rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
      refine ⟨hα_pos, fun z ↦ ?_⟩
      by_cases hz : ‖z‖ = 0
      · rw [hz, mul_zero]; exact norm_nonneg _
      · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
        have h1 : (|1 - ω ^ 2| / 2) * ‖z‖ ^ 2 ≤ ‖B z‖ * ‖z‖ := by
          calc (|1 - ω ^ 2| / 2) * ‖z‖ ^ 2
              = |(1 - ω ^ 2) / 2| * |⟪z, z⟫_ℝ| := by
                rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), real_inner_self_eq_norm_sq,
                  abs_of_nonneg (sq_nonneg ‖z‖)]
            _ = |((1 - ω ^ 2) / 2) * ⟪z, z⟫_ℝ| := (abs_mul _ _).symm
            _ = ‖B z z‖ := by rw [hB z z, Real.norm_eq_abs]
            _ ≤ ‖B z‖ * ‖z‖ := (B z).le_opNorm z
        exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h1) hzpos
    rw [isSaddleWellPosed_def]
    refine ⟨hinf_aux _ hker_eval, hinf_aux _ (fun z w ↦ by
      change aOnKer (kirchhoffWitnessForm ω) kirchhoffWitnessD w z = _
      rw [hker_eval w z, real_inner_comm]), ?_⟩
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨Real.sqrt_pos.mpr two_pos, fun q ↦ ?_⟩
    let v : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, -1)
    have hv_norm : ‖v‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg v), WithLp.prod_norm_sq_eq_of_L2]; norm_num [v]
    have hDv : kirchhoffWitnessD v = 2 := by change (1 : ℝ) - (-1 : ℝ) = 2; norm_num
    have h1 : 2 * ‖q‖ ≤ ‖DStar kirchhoffWitnessD q‖ * Real.sqrt 2 := by
      calc 2 * ‖q‖ = |2 * q| := by rw [abs_mul, abs_of_pos two_pos, Real.norm_eq_abs]
        _ = ‖DStar kirchhoffWitnessD q v‖ := by
          rw [DStar_apply, hDv, Real.norm_eq_abs, real_inner_eq_re_inner, RCLike.inner_apply]
          simp [mul_comm]
        _ ≤ ‖DStar kirchhoffWitnessD q‖ * ‖v‖ := (DStar kirchhoffWitnessD q).le_opNorm v
        _ = ‖DStar kirchhoffWitnessD q‖ * Real.sqrt 2 := by rw [hv_norm]
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have h2 : (Real.sqrt 2 * ‖q‖) * Real.sqrt 2 ≤ ‖DStar kirchhoffWitnessD q‖ * Real.sqrt 2 := by
      calc (Real.sqrt 2 * ‖q‖) * Real.sqrt 2 = (Real.sqrt 2 ^ 2) * ‖q‖ := by ring
        _ = 2 * ‖q‖ := by rw [Real.sq_sqrt (by norm_num)]
        _ ≤ ‖DStar kirchhoffWitnessD q‖ * Real.sqrt 2 := h1
    exact le_of_mul_le_mul_right h2 hsqrt_pos

end KirchhoffWitness

section IncompressibleFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Coercivity (Assumption `(A2)`) of an Oseen-type incompressible flow bilinear form
`ν • s + b`, where `s` is Korn-coercive with constant `c_K > 0`, `ν > 0`, and `b` is
skew-symmetric (`b u v = -b v u`). -/
theorem satisfiesA2_of_symm_coercive_add_skew {ν c_K : ℝ} (hν : 0 < ν) (hcK : 0 < c_K)
    (s b : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ v : V, c_K * ‖v‖ ^ 2 ≤ s v v)
    (hb : ∀ u v : V, b u v = -b v u) :
    SatisfiesA2 (ν • s + b) (ν * c_K) := by
  rw [satisfiesA2_def]
  refine ⟨mul_pos hν hcK, fun u ↦ ?_⟩
  have hbuu : b u u = 0 := by linarith [hb u u]
  have hmul : ν * (c_K * ‖u‖ ^ 2) ≤ ν * s u u := mul_le_mul_of_nonneg_left (hs u) hν.le
  change ν * c_K * ‖u‖ ^ 2 ≤ ν * s u u + b u u
  linarith

/-- Adding a nonzero skew-symmetric convection form `b` to a symmetric viscous form `ν • s`
yields a genuinely nonsymmetric bilinear form. -/
theorem not_isSymmForm_of_symm_add_skew_ne_zero (ν : ℝ)
    (s b : V →L[ℝ] V →L[ℝ] ℝ)
    (hsymm : IsSymmForm s) (hb : ∀ u v : V, b u v = -b v u) (hb_ne : b ≠ 0) :
    ¬ IsSymmForm (ν • s + b) := by
  rw [isSymmForm_def] at hsymm ⊢
  intro h
  apply hb_ne
  ext u v
  have h1 : ν * s u v + b u v = ν * s v u + b v u := h u v
  have h2 : s u v = s v u := hsymm u v
  have h3 : b u v = -b v u := hb u v
  rw [h2] at h1
  change b u v = 0
  linarith

end IncompressibleFlow

section Example31

/-- The $3 \times 3$ indefinite penalized saddle point matrix from the counterexample showing
non-invertibility for positive penalty parameter $\epsilon = -\beta^2 / \alpha_1$ when
$\alpha_1 < 0$. -/
def examplePenaltyMatrix (α₀ α₁ β ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => α₀
    | 1, 1 => α₁
    | 1, 2 => β
    | 2, 1 => β
    | 2, 2 => -ε
    | _, _ => 0

/-- Definitional unfolding lemma for `examplePenaltyMatrix`. -/
theorem examplePenaltyMatrix_def (α₀ α₁ β ε : ℝ) :
    examplePenaltyMatrix α₀ α₁ β ε = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => α₀ | 1, 1 => α₁ | 1, 2 => β | 2, 1 => β | 2, 2 => -ε | _, _ => 0 := by rfl

@[simp]
theorem examplePenaltyMatrix_apply (α₀ α₁ β ε : ℝ) (i j : Fin 3) :
    examplePenaltyMatrix α₀ α₁ β ε i j =
      match i, j with
      | 0, 0 => α₀ | 1, 1 => α₁ | 1, 2 => β | 2, 1 => β | 2, 2 => -ε | _, _ => 0 := by rfl

/-- The $2 \times 2$ decoupled Schur-complement matrix obtained after eliminating the multiplier
when $\epsilon \neq 0$. -/
def exampleDecoupledMatrix (α₀ α₁ β ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => α₀ | 1, 1 => α₁ + β ^ 2 / ε | _, _ => 0

/-- Definitional unfolding lemma for `exampleDecoupledMatrix`. -/
theorem exampleDecoupledMatrix_def (α₀ α₁ β ε : ℝ) :
    exampleDecoupledMatrix α₀ α₁ β ε =
      Matrix.of fun i j ↦
        match i, j with | 0, 0 => α₀ | 1, 1 => α₁ + β ^ 2 / ε | _, _ => 0 := by rfl

@[simp]
theorem exampleDecoupledMatrix_apply (α₀ α₁ β ε : ℝ) (i j : Fin 2) :
    exampleDecoupledMatrix α₀ α₁ β ε i j =
      match i, j with | 0, 0 => α₀ | 1, 1 => α₁ + β ^ 2 / ε | _, _ => 0 := by rfl

/-- Equivalence between the $3 \times 3$ penalized linear system and its $2 \times 2$ decoupled
Schur-complement reduction when $\epsilon \neq 0$. -/
theorem examplePenaltyMatrix_mulVec_iff
    {α₀ α₁ β ε : ℝ} (hε : ε ≠ 0) (u₁ u₂ p f₁ f₂ g : ℝ) :
    (examplePenaltyMatrix α₀ α₁ β ε).mulVec ![u₁, u₂, p] = ![f₁, f₂, g] ↔
      p = (β * u₂ - g) / ε ∧
      (exampleDecoupledMatrix α₀ α₁ β ε).mulVec ![u₁, u₂] = ![f₁, f₂ + β / ε * g] := by
  have h3 (a b : Fin 3 → ℝ) : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 :=
    ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
      fun ⟨h0, h1, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
  have h2 (a b : Fin 2 → ℝ) : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 :=
    ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
      fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
  rw [h3, h2]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    examplePenaltyMatrix_apply, exampleDecoupledMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [zero_mul, add_zero, zero_add, neg_mul]
  constructor
  · rintro ⟨e0, e1, e2⟩
    have hp : p = (β * u₂ - g) / ε := by field_simp; linarith
    refine ⟨hp, e0, ?_⟩
    rw [hp] at e1; field_simp at e1 ⊢; linarith
  · rintro ⟨hp, e0, e1⟩
    refine ⟨e0, ?_, ?_⟩
    · rw [hp]; field_simp at e1 ⊢; linarith
    · rw [hp]; field_simp; ring

/-- Determinant of the $3 \times 3$ penalized matrix `examplePenaltyMatrix α₀ α₁ β ε`. -/
theorem det_examplePenaltyMatrix (α₀ α₁ β ε : ℝ) :
    (examplePenaltyMatrix α₀ α₁ β ε).det = -α₀ * (α₁ * ε + β ^ 2) := by
  rw [Matrix.det_fin_three]; simp only [examplePenaltyMatrix_apply, Fin.isValue]; ring

/-- Determinant of the $2 \times 2$ decoupled matrix `exampleDecoupledMatrix α₀ α₁ β ε`. -/
theorem det_exampleDecoupledMatrix (α₀ α₁ β ε : ℝ) :
    (exampleDecoupledMatrix α₀ α₁ β ε).det = α₀ * (α₁ + β ^ 2 / ε) := by
  rw [Matrix.det_fin_two]; simp only [exampleDecoupledMatrix_apply, Fin.isValue]; ring

/-- When `α₁ < 0` and `0 < β`, the positive penalty parameter `ε = -β ^ 2 / α₁` makes both
`examplePenaltyMatrix α₀ α₁ β ε` and `exampleDecoupledMatrix α₀ α₁ β ε` non-invertible. -/
theorem not_isUnit_examplePenaltyMatrix_of_neg
    {α₀ α₁ β ε : ℝ} (hα₁ : α₁ < 0) (hβ : 0 < β) (hε : ε = -β ^ 2 / α₁) :
    0 < ε ∧ ¬ IsUnit (examplePenaltyMatrix α₀ α₁ β ε) ∧
      ¬ IsUnit (exampleDecoupledMatrix α₀ α₁ β ε) := by
  have hε_pos : 0 < ε := by
    rw [hε]; exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (sq_pos_of_pos hβ)) hα₁
  have hdet1 : (examplePenaltyMatrix α₀ α₁ β ε).det = 0 := by
    rw [det_examplePenaltyMatrix, hε]; have hα₁_ne : α₁ ≠ 0 := ne_of_lt hα₁; field_simp; ring
  have hdet2 : (exampleDecoupledMatrix α₀ α₁ β ε).det = 0 := by
    rw [det_exampleDecoupledMatrix, hε]
    have hα₁_ne : α₁ ≠ 0 := ne_of_lt hα₁; have hβ_ne : β ≠ 0 := ne_of_gt hβ; field_simp; ring
  refine ⟨hε_pos, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, hdet1]; exact not_isUnit_zero
  · rw [Matrix.isUnit_iff_isUnit_det, hdet2]; exact not_isUnit_zero

/-- At `ε = 0`, the unpenalized $3 \times 3$ saddle point matrix is invertible whenever
`α₀ ≠ 0` and `β ≠ 0`, regardless of the sign of `α₁`. -/
theorem isUnit_examplePenaltyMatrix_zero
    {α₀ α₁ β : ℝ} (hα₀ : α₀ ≠ 0) (hβ : β ≠ 0) :
    IsUnit (examplePenaltyMatrix α₀ α₁ β 0) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_examplePenaltyMatrix]
  have hdet_ne : -α₀ * (α₁ * 0 + β ^ 2) ≠ 0 := by simp [hα₀, hβ]
  exact hdet_ne.isUnit

end Example31

section ConcreteWitness

/-- First differential `d₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)` mapping `t ↦ (t, 0, 0)`. -/
def witnessD0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

@[simp]
theorem witnessD0_apply (t : ℝ) :
    witnessD0 t = t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by rfl

/-- Second differential `d₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ` mapping `(x, y, z) ↦ z`. -/
def witnessD1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)

@[simp]
theorem witnessD1_apply (v : EuclideanSpace ℝ (Fin 3)) : witnessD1 v = v 2 := by rfl

/-- Complex property `d₁ (d₀ t) = 0` for the concrete three-term discrete Hilbert complex. -/
theorem witnessD1_comp_witnessD0 (t : ℝ) : witnessD1 (witnessD0 t) = 0 := by
  simp [witnessD0_apply, witnessD1_apply]

/-- The range of `witnessD0` is closed. -/
theorem witnessD0_range_isClosed :
    IsClosed (witnessD0.range : Set (EuclideanSpace ℝ (Fin 3))) :=
  Submodule.isClosed_of_finiteDimensional _

/-- The range of `witnessD1` is closed. -/
theorem witnessD1_range_isClosed : IsClosed (witnessD1.range : Set ℝ) :=
  Submodule.isClosed_of_finiteDimensional _

/-- The harmonic forms of `(witnessD0, witnessD1)` form the $1$-dimensional subspace spanned
by `(0, 1, 0)`. -/
theorem harmonicForms_witness_eq :
    harmonicForms witnessD0 witnessD1 = ℝ ∙ EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  ext h
  rw [mem_harmonicForms_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hh2, hh0⟩
    have h0_eq : h 0 = 0 := by
      have h1 := hh0 1; simpa [witnessD0_apply, EuclideanSpace.inner_single_right] using h1
    have h2_eq : h 2 = 0 := by simpa [witnessD1_apply] using hh2
    refine ⟨h 1, ?_⟩
    ext i; fin_cases i
    · simp [h0_eq]
    · simp
    · simp [h2_eq]
  · rintro ⟨c, rfl⟩
    refine ⟨by simp [witnessD1_apply], fun t ↦ by
      simp [witnessD0_apply, real_inner_smul_left, real_inner_smul_right,
        EuclideanSpace.inner_single_left]⟩

/-- The harmonic subspace of the concrete complex is nontrivial. -/
theorem harmonicForms_witness_ne_bot : harmonicForms witnessD0 witnessD1 ≠ ⊥ := by
  rw [harmonicForms_witness_eq, ne_eq, Submodule.span_singleton_eq_bot]
  intro hzero
  have h1 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = (0 : ℝ) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hzero
  simp at h1

/-- The harmonic subspace of the concrete complex has dimension `1`. -/
theorem finrank_harmonicForms_witness :
    Module.finrank ℝ (harmonicForms witnessD0 witnessD1) = 1 := by
  rw [harmonicForms_witness_eq]
  refine finrank_span_singleton fun hzero ↦ ?_
  have h1 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = (0 : ℝ) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hzero
  simp at h1

/-- Witness vector `u = (1, 2, 3)` in `EuclideanSpace ℝ (Fin 3)`. -/
def witnessU : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 3]

/-- Potential component `σ_perp = 1` for the Hodge decomposition of `witnessU`. -/
def witnessSigmaPerp : ℝ := 1

/-- Harmonic component `h = (0, 2, 0)` for the Hodge decomposition of `witnessU`. -/
def witnessH : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 0]

/-- Coexact component `u_perp = (0, 0, 3)` for the Hodge decomposition of `witnessU`. -/
def witnessUPerp : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 3]

/-- Lagrange multiplier `v = (-1, 0, 0) ∈ witnessD0.range` for the potential mixed system. -/
def witnessPotentialMultiplier : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]

/-- Lagrange multiplier `p = -3 ∈ witnessD1.range` for the `d₁` mixed system. -/
def witnessDkMultiplier : ℝ := -3

/-- Verification of the Hodge decomposition `u = d₀ σ_perp + h + u_perp` on `witnessU = (1, 2, 3)`
with three nonzero pairwise orthogonal components. -/
theorem witness_hodge_decomposition :
    witnessSigmaPerp ∈ kerOrth witnessD0 ∧
    witnessH ∈ harmonicForms witnessD0 witnessD1 ∧
    witnessUPerp ∈ kerOrth witnessD1 ∧
    witnessSigmaPerp ≠ 0 ∧
    witnessH ≠ 0 ∧
    witnessUPerp ≠ 0 ∧
    witnessU = witnessD0 witnessSigmaPerp + witnessH + witnessUPerp ∧
    ⟪witnessD0 witnessSigmaPerp, witnessH⟫_ℝ = 0 ∧
    ⟪witnessD0 witnessSigmaPerp, witnessUPerp⟫_ℝ = 0 ∧
    ⟪witnessH, witnessUPerp⟫_ℝ = 0 ∧
    graphInner witnessD1 (witnessD0 witnessSigmaPerp) witnessH = 0 ∧
    graphInner witnessD1 (witnessD0 witnessSigmaPerp) witnessUPerp = 0 ∧
    graphInner witnessD1 witnessH witnessUPerp = 0 := by
  have hσ_mem : witnessSigmaPerp ∈ kerOrth witnessD0 := by
    rw [mem_kerOrth_iff]; intro z hz
    have h0 : z = 0 := by
      have hz0 : (witnessD0 z) 0 = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hz
      simpa [witnessD0_apply] using hz0
    simp [h0]
  have hh_mem : witnessH ∈ harmonicForms witnessD0 witnessD1 := by
    rw [mem_harmonicForms_iff]
    exact ⟨by simp [witnessD1_apply, witnessH], fun t ↦ by
      simp [witnessD0_apply, witnessH, PiLp.inner_apply]⟩
  have hu_mem : witnessUPerp ∈ kerOrth witnessD1 := by
    rw [mem_kerOrth_iff]; intro z hz
    have hz2 : z 2 = 0 := by simpa [witnessD1_apply] using hz
    simp [witnessUPerp, PiLp.inner_apply, Fin.sum_univ_three, hz2]
  have hσ_ne : witnessSigmaPerp ≠ 0 := by norm_num [witnessSigmaPerp]
  have hh_ne : witnessH ≠ 0 := fun hzero ↦ by
    have h1 : witnessH 1 = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hzero
    norm_num [witnessH] at h1
  have hu_ne : witnessUPerp ≠ 0 := fun hzero ↦ by
    have h2 : witnessUPerp 2 = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hzero
    norm_num [witnessUPerp] at h2
  have hsum : witnessU = witnessD0 witnessSigmaPerp + witnessH + witnessUPerp := by
    ext i
    fin_cases i <;> simp [witnessU, witnessD0_apply, witnessSigmaPerp, witnessH, witnessUPerp]
  exact ⟨hσ_mem, hh_mem, hu_mem, hσ_ne, hh_ne, hu_ne, hsum,
    hodge_decomposition_pairwise_ortho witnessD0 witnessD1 witnessD1_comp_witnessD0
      witnessSigmaPerp hh_mem hu_mem⟩

/-- Verification that `(witnessSigmaPerp, witnessPotentialMultiplier)` solves the potential
mixed system for `witnessU` and identifies `witnessD0 witnessSigmaPerp` with the orthogonal
projection onto `witnessD0.range`. -/
theorem witness_potential_mixed_sol :
    witnessPotentialMultiplier ∈ witnessD0.range ∧
    (∀ τ : ℝ, ⟪witnessSigmaPerp, τ⟫_ℝ + ⟪witnessD0 τ, witnessPotentialMultiplier⟫_ℝ = 0) ∧
    (∀ w ∈ witnessD0.range, ⟪witnessD0 witnessSigmaPerp, w⟫_ℝ = ⟪witnessU, w⟫_ℝ) ∧
    witnessD0 witnessSigmaPerp = witnessD0.range.starProjection witnessU := by
  have hv_mem : witnessPotentialMultiplier ∈ witnessD0.range := by
    refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp [witnessD0_apply, witnessPotentialMultiplier]
  have h1 : ∀ τ : ℝ, ⟪witnessSigmaPerp, τ⟫_ℝ + ⟪witnessD0 τ, witnessPotentialMultiplier⟫_ℝ = 0 :=
    fun τ ↦ by
      simp [witnessSigmaPerp, witnessD0_apply, witnessPotentialMultiplier, PiLp.inner_apply]
  have h2 : ∀ w ∈ witnessD0.range, ⟪witnessD0 witnessSigmaPerp, w⟫_ℝ = ⟪witnessU, w⟫_ℝ := by
    rintro w ⟨t, rfl⟩; simp [witnessD0_apply, witnessSigmaPerp, witnessU, PiLp.inner_apply]
  have hproj : witnessD0 witnessSigmaPerp = witnessD0.range.starProjection witnessU := by
    have hm := (hodge_potential_mixed_iff witnessD0 witnessD0_range_isClosed witnessU
      witnessSigmaPerp).mpr
    refine (hm ⟨witnessPotentialMultiplier, ⟨hv_mem, h1, h2⟩, ?_⟩).2
    rintro v' ⟨⟨t, ht⟩, hv'1, _⟩
    have hv0 : v' 0 = -1 := by
      simpa [witnessSigmaPerp, witnessD0_apply, PiLp.inner_apply] using
        eq_neg_of_add_eq_zero_right (hv'1 1)
    have ht_eq : t = -1 := by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ht
      simpa [witnessD0_apply, hv0] using h0
    subst ht_eq; ext i; fin_cases i
    · simpa [witnessPotentialMultiplier] using hv0
    · rw [← ht]; simp [witnessD0_apply, witnessPotentialMultiplier]
    · rw [← ht]; simp [witnessD0_apply, witnessPotentialMultiplier]
  exact ⟨hv_mem, h1, h2, hproj⟩

/-- Verification that `(witnessUPerp, witnessDkMultiplier)` solves the `d₁` mixed system for
`witnessU` and identifies `witnessUPerp` with `(kerOrth witnessD1).starProjection witnessU`. -/
theorem witness_dk_mixed_sol :
    witnessDkMultiplier ∈ witnessD1.range ∧
    (∀ v : EuclideanSpace ℝ (Fin 3),
      ⟪witnessUPerp, v⟫_ℝ + ⟪witnessD1 v, witnessDkMultiplier⟫_ℝ = 0) ∧
    (∀ q ∈ witnessD1.range, ⟪witnessD1 witnessUPerp, q⟫_ℝ = ⟪witnessD1 witnessU, q⟫_ℝ) ∧
    witnessUPerp = (kerOrth witnessD1).starProjection witnessU := by
  have hp_mem : witnessDkMultiplier ∈ witnessD1.range :=
    ⟨WithLp.toLp 2 ![0, 0, -3], by simp [witnessD1_apply, witnessDkMultiplier]⟩
  have h1 : ∀ v : EuclideanSpace ℝ (Fin 3),
      ⟪witnessUPerp, v⟫_ℝ + ⟪witnessD1 v, witnessDkMultiplier⟫_ℝ = 0 := fun v ↦ by
    simp [witnessUPerp, witnessD1_apply, witnessDkMultiplier, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have h2 : ∀ q ∈ witnessD1.range, ⟪witnessD1 witnessUPerp, q⟫_ℝ = ⟪witnessD1 witnessU, q⟫_ℝ :=
    fun q _ ↦ by simp [witnessD1_apply, witnessUPerp, witnessU]
  have hproj : witnessUPerp = (kerOrth witnessD1).starProjection witnessU := by
    refine (hodge_dk_mixed_iff witnessD1 witnessD1_range_isClosed witnessU witnessUPerp).mpr
      ⟨witnessDkMultiplier, ⟨hp_mem, h1, h2⟩, ?_⟩
    rintro p' ⟨_, hp'1, _⟩
    have h' : 3 + p' = 0 := by
      simpa [witnessUPerp, witnessD1_apply, PiLp.inner_apply, Fin.sum_univ_three] using
        hp'1 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    have : p' = -3 := by linarith
    simpa [witnessDkMultiplier] using this
  exact ⟨hp_mem, h1, h2, hproj⟩

/-- Combining `witness_potential_mixed_sol` and `witness_dk_mixed_sol` via
`hodge_decomposition_of_mixed_solutions` yields `witnessH` as the unique harmonic component. -/
theorem witness_hodge_from_mixed :
    witnessU - witnessD0 witnessSigmaPerp - witnessUPerp = witnessH ∧
    ∀ σ' ∈ kerOrth witnessD0, ∀ h' ∈ harmonicForms witnessD0 witnessD1,
      ∀ u' ∈ kerOrth witnessD1,
      witnessU = witnessD0 σ' + h' + u' →
      σ' = witnessSigmaPerp ∧ h' = witnessH ∧ u' = witnessUPerp := by
  have hm := hodge_decomposition_of_mixed_solutions witnessD0 witnessD1
    witnessD1_comp_witnessD0 witnessU
    witness_potential_mixed_sol.2.1 witness_potential_mixed_sol.2.2.1
    witness_dk_mixed_sol.2.1 witness_dk_mixed_sol.2.2.1
  have h_eq : witnessU - witnessD0 witnessSigmaPerp - witnessUPerp = witnessH := by
    rw [witness_hodge_decomposition.2.2.2.2.2.2.1]; abel
  refine ⟨h_eq, fun σ' hσ' h' hh' u' hu' heq' ↦ ?_⟩
  have hres := hm.2.2.2.2.2.2.2.2.2.2 σ' hσ' h' hh' u' hu' heq'
  rwa [h_eq] at hres

/-- Direct connection of the concrete three-term discrete Hilbert complex witness to
`SatisfiesA1`, `IsSaddleWellPosed`, and `IsSaddleSolution` for both Hodge mixed systems. -/
theorem witness_saddle_wellPosed_and_sols :
    SatisfiesA1 (hodgeInnerForm ℝ) (hodgeSurjOp witnessD0) 1 ∧
    SatisfiesA1 (hodgeInnerForm (EuclideanSpace ℝ (Fin 3))) (hodgeSurjOp witnessD1) 1 ∧
    (∃ β₀ > 0, IsSaddleWellPosed (hodgeInnerForm ℝ) (hodgeSurjOp witnessD0) 1 β₀) ∧
    (∃ β₁ > 0, IsSaddleWellPosed (hodgeInnerForm (EuclideanSpace ℝ (Fin 3)))
      (hodgeSurjOp witnessD1) 1 β₁) ∧
    IsSaddleSolution (hodgeInnerForm ℝ) (hodgeSurjOp witnessD0) 0
      ((innerSL ℝ witnessU).comp witnessD0.range.subtypeL) witnessSigmaPerp
      ⟨witnessPotentialMultiplier, witness_potential_mixed_sol.1⟩ ∧
    IsSaddleSolution (hodgeInnerForm (EuclideanSpace ℝ (Fin 3))) (hodgeSurjOp witnessD1) 0
      ((innerSL ℝ (witnessD1 witnessU)).comp witnessD1.range.subtypeL) witnessUPerp
      ⟨witnessDkMultiplier, witness_dk_mixed_sol.1⟩ :=
  ⟨(hodge_satisfiesA1_inner witnessD0).1,
   (hodge_satisfiesA1_inner witnessD1).1,
   hodge_isSaddleWellPosed witnessD0 witnessD0_range_isClosed,
   hodge_isSaddleWellPosed witnessD1 witnessD1_range_isClosed,
   (hodge_potential_isSaddleSolution_iff witnessD0 witnessU witnessSigmaPerp
     ⟨witnessPotentialMultiplier, witness_potential_mixed_sol.1⟩).mpr
     ⟨witness_potential_mixed_sol.2.1, witness_potential_mixed_sol.2.2.1⟩,
   (hodge_dk_isSaddleSolution_iff witnessD1 witnessU witnessUPerp
     ⟨witnessDkMultiplier, witness_dk_mixed_sol.1⟩).mpr
     ⟨witness_dk_mixed_sol.2.1, witness_dk_mixed_sol.2.2.1⟩⟩

end ConcreteWitness

end Papers.arxiv_2605_27069
