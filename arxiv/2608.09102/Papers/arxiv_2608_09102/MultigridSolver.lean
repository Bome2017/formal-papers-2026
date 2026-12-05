module

/- Source paper attribution (adapted work):
   Adapted from: Changjian Xie, "Efficient Multigrid Methods for Semi-implicit
   Landau-Lifshitz Schemes in Micromagnetic Simulations", arXiv:2608.09102 (v1),
   https://arxiv.org/abs/2608.09102v1. Copyright (c) 2026 Changjian Xie, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Aggregation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.PreconditionedGCR
public import Papers.arxiv_2608_09102.BDF1Scheme
public import Papers.arxiv_2608_09102.InitialConditions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aggregation-Based Algebraic Multigrid and Variable-Preconditioned GCR for BDF1 Landau-Lifshitz

Under standard Lean axioms, this module formalizes the aggregation-based algebraic multigrid
(AMG) coarsening, two-grid / V-cycle complexity bounds, economical variable-preconditioned
Generalized Conjugate Residual (GCR / GMRESR) solver, and spatial-vs-temporal conditioning
properties for the BDF1 semi-implicit Landau-Lifshitz-Gilbert (LLG) linear systems from
`arXiv:2608.09102v1` (Section 3 and Section 4.1).

## Main declarations

- **Aggregation-based AMG coarsening**: `Papers.arxiv_2608_09102.bdf1CoarseMatrix`,
  `Papers.arxiv_2608_09102.bdf1CoarseMatrix_apply`,
  `Papers.arxiv_2608_09102.card_filter_aggProlongation_bdf1_le_one`,
  `Papers.arxiv_2608_09102.card_filter_aggProlongation_bdf1_eq_one`,
  `Papers.arxiv_2608_09102.blockAggregates`,
  `Papers.arxiv_2608_09102.isAggregateFamily_blockAggregates`,
  `Papers.arxiv_2608_09102.isAggregatePartition_blockAggregates`,
  `Papers.arxiv_2608_09102.bdf1CoarseMatrix_blockAggregates_undamped_const`,
  `Papers.arxiv_2608_09102.dotProduct_bdf1CoarseMatrix_undamped_const`,
  `Papers.arxiv_2608_09102.coercive_bdf1CoarseMatrix_damped_const`,
  `Papers.arxiv_2608_09102.isUnit_bdf1CoarseMatrix_undamped_const`,
  `Papers.arxiv_2608_09102.isUnit_bdf1CoarseMatrix_damped_const`,
  `Papers.arxiv_2608_09102.isUnit_bdf1CoarseMatrix_fullLLG_const`.
- **Two-grid error propagation and V-cycle work**: `Papers.arxiv_2608_09102.bdf1TwoGridError`,
  `Papers.arxiv_2608_09102.bdf1TwoGridError_mul_aggProlongation_zero`,
  `Papers.arxiv_2608_09102.bdf1TwoGridError_post_mul_aggProlongation`,
  `Papers.arxiv_2608_09102.transpose_mul_bdf1TwoGridError_pre`,
  `Papers.arxiv_2608_09102.isGeometricCoarsening_bdf1Dofs`,
  `Papers.arxiv_2608_09102.vCycleWork_bdf1_le`,
  `Papers.arxiv_2608_09102.vCycleWork_bdf1_factor_four_le`,
  `Papers.arxiv_2608_09102.vCycleWork_bdf1_factor_ge_three_le`.
- **Economical variable-preconditioned GCR / GMRESR**:
  `Papers.arxiv_2608_09102.IsVariablePreconGCR`,
  `Papers.arxiv_2608_09102.IsVariablePreconGCR.prefix`,
  `Papers.arxiv_2608_09102.preconGCRNextZ`,
  `Papers.arxiv_2608_09102.preconGCRNextC`, `Papers.arxiv_2608_09102.preconGCRNextGamma`,
  `Papers.arxiv_2608_09102.IsVariablePreconGCR.step`,
  `Papers.arxiv_2608_09102.bdf1PreconGCRSolve`,
  `Papers.arxiv_2608_09102.bdf1StopsWithinTol`,
  `Papers.arxiv_2608_09102.bdf1PreconGCRSolve_residual_eq`,
  `Papers.arxiv_2608_09102.bdf1PreconGCRSolve_eq_standardGCR`,
  `Papers.arxiv_2608_09102.isLeast_norm_residual_bdf1PreconGCRSolve`,
  `Papers.arxiv_2608_09102.antitone_norm_bdf1PreconGCR_resStep`,
  `Papers.arxiv_2608_09102.bdf1PreconGCRSolve_stopsWithinTol_of_prefix`,
  `Papers.arxiv_2608_09102.bdf1PreconGCRSolve_unit_sphere_projection`,
  `Papers.arxiv_2608_09102.bdf1EconUpdate_omitted_init_residual_eq`.
- **Krylov contraction, conditioning, and concrete witnesses**:
  `Papers.arxiv_2608_09102.exists_oneStep_preconGCR_contraction`,
  `Papers.arxiv_2608_09102.exists_oneStep_bdf1Damped_gcr_contraction`,
  `Papers.arxiv_2608_09102.norm_sub_gmresIterate_bdf1Damped_const_le`,
  `Papers.arxiv_2608_09102.sqrt_one_add_sq_le_opNorm_and_cond_bdf1Undamped_const`,
  `Papers.arxiv_2608_09102.sqrt_le_opNorm_and_cond_bdf1Undamped_dirichlet2`,
  `Papers.arxiv_2608_09102.opNorm_sub_one_bdf1UndampedMatrix_le`,
  `Papers.arxiv_2608_09102.exists_bdf1CoarseMatrix_neumann4_not_symm_and_isUnit`,
  `Papers.arxiv_2608_09102.exists_bdf1CoarseMatrix_nonconst_dirichlet2_not_symm_and_isUnit`,
  `Papers.arxiv_2608_09102.exists_bdf1CoarseMatrix_nonconst_neumann2_unagg`,
  `Papers.arxiv_2608_09102.exists_endToEnd_bdf1_variablePreconGCR_neumann2`,
  `Papers.arxiv_2608_09102.bdf1EconUpdate_omitted_init_ne_residual_neumann2`.

## Source correspondence

From `draft1_simulation_v1.tex` (`arXiv:2608.09102v1`):
- Section 3, Section 3.1.1: `bdf1CoarseMatrix`, `bdf1CoarseMatrix_apply`,
  `card_filter_aggProlongation_bdf1_le_one`, `card_filter_aggProlongation_bdf1_eq_one`,
  `blockAggregates`, `coercive_bdf1CoarseMatrix_damped_const`,
  `isUnit_bdf1CoarseMatrix_damped_const`, `bdf1TwoGridError`, `vCycleWork_bdf1_le`,
  `vCycleWork_bdf1_factor_four_le`, `vCycleWork_bdf1_factor_ge_three_le`.
- Section 3.1.2: `IsVariablePreconGCR`, `bdf1PreconGCRSolve`,
  `bdf1PreconGCRSolve_residual_eq`, `bdf1PreconGCRSolve_eq_standardGCR`,
  `isLeast_norm_residual_bdf1PreconGCRSolve`, `bdf1PreconGCRSolve_stopsWithinTol_of_prefix`.
- Section 4.1: `exists_oneStep_preconGCR_contraction`,
  `norm_sub_gmresIterate_bdf1Damped_const_le`, `sqrt_le_opNorm_and_cond_bdf1Undamped_dirichlet2`,
  `opNorm_sub_one_bdf1UndampedMatrix_le`.

## Formalization Notes

- Section 3.1.2, Algorithm 1: Step 1 initializes `r₀ = b - A u₀`
  for a general initial approximation `u₀`, whereas Step 13 writes `u_m = Z (Γ⁻¹ a)` without adding
  `u₀`. Since `r₀ - A Z (Γ⁻¹ a) = b - A (u₀ + Z (Γ⁻¹ a))`, the postcondition `r_m = b - A u_m`
  holds for `u_m = u₀ + Z (Γ⁻¹ a)` (`Matrix.gcrEconUpdate`), while omitting `u₀` shifts the
  residual by `A u₀` (`bdf1EconUpdate_omitted_init_residual_eq`) and fails `r_m = b - A u_m` when
  `A u₀ ≠ 0` (`bdf1EconUpdate_omitted_init_ne_residual_neumann2`).
-/

@[expose] public section

namespace Papers.arxiv_2608_09102

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Aggregation-Based AMG Coarsening for BDF1 Landau-Lifshitz Systems -/

section AggregationCoarsening

section GeneralFineGrid
variable {I J : Type*} [Fintype I]

/-- The Galerkin coarse-grid matrix `A_c = Pᵀ A P` for an aggregate
collection `G : J → Finset (Fin 3 × I)` and a `3`-component BDF1 system matrix `A`. -/
noncomputable def bdf1CoarseMatrix (G : J → Finset (Fin 3 × I))
    (A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) : Matrix J J ℝ :=
  Matrix.amgCoarseMatrix (Matrix.aggProlongation G)ᵀ A (Matrix.aggProlongation G)

/-- Definitional unfolding of `bdf1CoarseMatrix`. -/
theorem bdf1CoarseMatrix_def (G : J → Finset (Fin 3 × I))
    (A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) :
    bdf1CoarseMatrix G A =
      Matrix.amgCoarseMatrix (Matrix.aggProlongation G)ᵀ A (Matrix.aggProlongation G) := rfl

/-- **Direct block-sum Galerkin coarse matrix formula**: each `(i, j)`
entry of `bdf1CoarseMatrix G A` sums `A k l` over `k ∈ G i` and `l ∈ G j` without forming `P`. -/
@[simp, grind =]
theorem bdf1CoarseMatrix_apply (G : J → Finset (Fin 3 × I))
    (A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) (i j : J) :
    bdf1CoarseMatrix G A i j = ∑ k ∈ G i, ∑ l ∈ G j, A k l :=
  Matrix.amgCoarseMatrix_aggProlongation_apply G A i j

@[simp, grind =]
theorem bdf1CoarseMatrix_zero_right (G : J → Finset (Fin 3 × I)) : bdf1CoarseMatrix G 0 = 0 := by
  rw [bdf1CoarseMatrix_def, Matrix.amgCoarseMatrix_zero_mid]

/-- Conservation of total matrix entry sum under a full aggregate partition of `Fin 3 × I`. -/
theorem sum_bdf1CoarseMatrix_of_partition [Fintype J] {G : J → Finset (Fin 3 × I)}
    (hG : Matrix.IsAggregatePartition G) (A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) :
    ∑ i : J, ∑ j : J, bdf1CoarseMatrix G A i j = ∑ k : Fin 3 × I, ∑ l : Fin 3 × I, A k l :=
  hG.sum_amgCoarseMatrix_aggProlongation A

/-- Quadratic-form Galerkin identity `u ⬝ᵥ (bdf1CoarseMatrix G A *ᵥ u) = (P u) ⬝ᵥ (A (P u))`. -/
theorem dotProduct_bdf1CoarseMatrix_mulVec [Fintype J] (G : J → Finset (Fin 3 × I))
    (A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) (u : J → ℝ) :
    dotProduct u (bdf1CoarseMatrix G A *ᵥ u) =
      dotProduct ((Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ) *ᵥ u)
        (A *ᵥ ((Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ) *ᵥ u)) :=
  Matrix.dotProduct_amgCoarseMatrix_aggProlongation_mulVec G A u

end GeneralFineGrid

section ProlongationSparsity
variable {I J : Type*} [Fintype J]

/-- **Row-sparsity under disjoint aggregates**: for any aggregate family `G` on
`Fin 3 × I`, every row of `Matrix.aggProlongation G` has at most one nonzero entry, and every entry
is Boolean (`0` or `1`). -/
theorem card_filter_aggProlongation_bdf1_le_one {G : J → Finset (Fin 3 × I)}
    (hG : Matrix.IsAggregateFamily G) (p : Fin 3 × I) :
    (by classical exact (Finset.univ.filter fun j : J ↦
      (Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ) p j ≠ 0).card) ≤ 1 ∧
      ∀ j : J, (Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ) p j = 0 ∨
        (Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ) p j = 1 := by
  classical
  refine ⟨hG.card_filter_aggProlongation_ne_zero_le_one p, fun j ↦ ?_⟩
  rw [Matrix.aggProlongation_apply]; split_ifs <;> simp

/-- **Exact unit row-support under an aggregate partition**: when `G` partitions
`Fin 3 × I`, `Matrix.aggProlongation G` is a Boolean `(0, 1)` matrix with **exactly one** nonzero
entry in every fine row `p : Fin 3 × I`. -/
theorem card_filter_aggProlongation_bdf1_eq_one {G : J → Finset (Fin 3 × I)}
    (hG : Matrix.IsAggregatePartition G) (p : Fin 3 × I) :
    (by classical exact (Finset.univ.filter fun j : J ↦
      (Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ) p j ≠ 0).card) = 1 ∧
      ∀ j : J, (Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ) p j = 0 ∨
        (Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ) p j = 1 := by
  classical
  have hfam := (Matrix.isAggregatePartition_iff G).mp hG
  refine ⟨?_, (card_filter_aggProlongation_bdf1_le_one hfam.1 p).2⟩
  rcases hfam.2 p with ⟨j₀, hj₀⟩
  have hle := hfam.1.card_filter_aggProlongation_ne_zero_le_one (R := ℝ) p
  have hpos : 0 < (Finset.univ.filter fun j : J ↦
      (Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ) p j ≠ 0).card :=
    Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀,
      by rw [Matrix.aggProlongation_apply_of_mem hj₀]; exact one_ne_zero⟩⟩
  omega

end ProlongationSparsity

section BlockAggregates
variable {I J_sp : Type*}

/-- **Component-preserving blockwise aggregation**: lifts `G_sp : J_sp → Finset I` to
`Fin 3 × J_sp → Finset (Fin 3 × I)` by aggregating spatial nodes within each component `Fin 3`. -/
def blockAggregates (G_sp : J_sp → Finset I) : Fin 3 × J_sp → Finset (Fin 3 × I) :=
  fun p ↦ (G_sp p.2).map ⟨Prod.mk p.1, Prod.mk_right_injective p.1⟩

/-- Definitional unfolding of `blockAggregates`. -/
theorem blockAggregates_def (G_sp : J_sp → Finset I) (p : Fin 3 × J_sp) :
    blockAggregates G_sp p = (G_sp p.2).map ⟨Prod.mk p.1, Prod.mk_right_injective p.1⟩ := rfl

@[simp, grind =]
theorem mem_blockAggregates (G_sp : J_sp → Finset I) (p : Fin 3 × J_sp) (q : Fin 3 × I) :
    q ∈ blockAggregates G_sp p ↔ q.1 = p.1 ∧ q.2 ∈ G_sp p.2 := by
  rcases p with ⟨c, j⟩; rcases q with ⟨c', i⟩
  simp only [blockAggregates_def, Finset.mem_map]
  constructor
  · rintro ⟨k, hk, heq⟩
    change (c, k) = (c', i) at heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨rfl, hk⟩
  · rintro ⟨rfl, hi⟩; exact ⟨i, hi, rfl⟩

/-- `Finset.image` characterization of `blockAggregates`. -/
theorem blockAggregates_eq_image [DecidableEq I] (G_sp : J_sp → Finset I)
    (c : Fin 3) (j : J_sp) :
    blockAggregates G_sp (c, j) = (G_sp j).image (fun i ↦ (c, i)) := by
  ext ⟨c', i⟩
  simp only [mem_blockAggregates, Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨hc, hi⟩ ↦ ⟨i, hi, hc.symm, rfl⟩, fun ⟨k, hk, hc, hi⟩ ↦ ⟨hc.symm, hi ▸ hk⟩⟩

@[simp, grind =]
theorem card_blockAggregates (G_sp : J_sp → Finset I) (p : Fin 3 × J_sp) :
    (blockAggregates G_sp p).card = (G_sp p.2).card := Finset.card_map _

@[simp, grind =]
theorem nonempty_blockAggregates (G_sp : J_sp → Finset I) (p : Fin 3 × J_sp) :
    (blockAggregates G_sp p).Nonempty ↔ (G_sp p.2).Nonempty := Finset.map_nonempty

private lemma sum_blockAggregates {M : Type*} [AddCommMonoid M] (G_sp : J_sp → Finset I)
    (p : Fin 3 × J_sp) (f : Fin 3 × I → M) :
    ∑ q ∈ blockAggregates G_sp p, f q = ∑ i ∈ G_sp p.2, f (p.1, i) :=
  Finset.sum_map (G_sp p.2) ⟨Prod.mk p.1, Prod.mk_right_injective p.1⟩ f

/-- Lifting a disjoint spatial aggregate family via `blockAggregates` preserves
`Matrix.IsAggregateFamily`. -/
theorem isAggregateFamily_blockAggregates {G_sp : J_sp → Finset I}
    (hG : Matrix.IsAggregateFamily G_sp) :
    Matrix.IsAggregateFamily (blockAggregates G_sp) := by
  rw [Matrix.isAggregateFamily_iff] at hG ⊢
  intro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro ⟨c, i⟩ h₁ h₂
  rw [mem_blockAggregates] at h₁ h₂
  have hc : c₁ = c₂ := h₁.1.symm.trans h₂.1
  subst hc
  exact Finset.disjoint_left.mp (hG fun hj ↦ hne (Prod.ext rfl hj)) h₁.2 h₂.2

/-- Lifting a spatial aggregate partition via `blockAggregates` preserves
`Matrix.IsAggregatePartition`. -/
theorem isAggregatePartition_blockAggregates {G_sp : J_sp → Finset I}
    (hG : Matrix.IsAggregatePartition G_sp) :
    Matrix.IsAggregatePartition (blockAggregates G_sp) := by
  rw [Matrix.isAggregatePartition_iff] at hG ⊢
  refine ⟨isAggregateFamily_blockAggregates hG.1, fun ⟨c, i⟩ ↦ ?_⟩
  rcases hG.2 i with ⟨j, hj⟩
  exact ⟨(c, j), (mem_blockAggregates G_sp (c, j) (c, i)).mpr ⟨rfl, hj⟩⟩

/-- **Exact coarse block structure of undamped BDF1 under componentwise spatial aggregation**:
coarsening `bdf1UndampedMatrix dt (fun _ ↦ m₀) L` by `blockAggregates G_sp` yields diagonal mass
blocks `diag(|G_sp j|)` and off-diagonal coarse cross-Laplacian blocks `dt • (m₀ × L_c)`. -/
theorem bdf1CoarseMatrix_blockAggregates_undamped_const [Fintype I] [DecidableEq I]
    [Fintype J_sp] [DecidableEq J_sp] {G_sp : J_sp → Finset I}
    (hG : Matrix.IsAggregateFamily G_sp) (dt : ℝ) (m₀ : Fin 3 → ℝ) (L : Matrix I I ℝ) :
    let L_c := Matrix.amgCoarseMatrix (Matrix.aggProlongation G_sp : Matrix I J_sp ℝ)ᵀ L
      (Matrix.aggProlongation G_sp : Matrix I J_sp ℝ)
    bdf1CoarseMatrix (blockAggregates G_sp) (bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L) =
      Matrix.diagonal (fun p : Fin 3 × J_sp ↦ ((G_sp p.2).card : ℝ)) +
        dt • (discreteCrossMatrix (fun _ : J_sp ↦ m₀) * blockLaplacian L_c) := by
  intro L_c; ext ⟨c₁, j₁⟩ ⟨c₂, j₂⟩
  rw [bdf1CoarseMatrix_apply, sum_blockAggregates, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, discreteCrossMatrix_mul_blockLaplacian_apply]
  simp_rw [sum_blockAggregates]
  simp only [L_c, Matrix.amgCoarseMatrix_aggProlongation_apply]
  by_cases hc : c₁ = c₂
  · subst hc
    have hcr : TauCeti.crossProductMatrix ℝ m₀ c₁ c₁ = 0 := by
      fin_cases c₁ <;> simp [TauCeti.crossProductMatrix_apply]
    rw [hcr, zero_mul, mul_zero, add_zero]
    have hdiag_entry := congr_fun (congr_fun (hG.transpose_mul_aggProlongation (R := ℝ)) j₁) j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] at hdiag_entry
    have hsum_eq :
        (∑ x ∈ G_sp j₁, ∑ y ∈ G_sp j₂,
          bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L (c₁, x) (c₁, y)) =
        ∑ i : I, (Matrix.aggProlongation G_sp : Matrix I J_sp ℝ) i j₁ *
          (Matrix.aggProlongation G_sp : Matrix I J_sp ℝ) i j₂ := by
      simp only [bdf1UndampedMatrix_diag, Matrix.aggProlongation_apply]
      calc ∑ x ∈ G_sp j₁, ∑ y ∈ G_sp j₂, (if x = y then (1 : ℝ) else 0)
          = ∑ x : I, if x ∈ G_sp j₁ then ∑ y ∈ G_sp j₂, (if x = y then (1 : ℝ) else 0) else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ x : I, (if x ∈ G_sp j₁ then (1 : ℝ) else 0) *
              (if x ∈ G_sp j₂ then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun x _ ↦ by by_cases hx1 : x ∈ G_sp j₁ <;> simp [hx1]
    rw [hsum_eq, hdiag_entry]; simp [Prod.ext_iff]
  · simp only [Prod.mk.injEq, hc, false_and, ↓reduceIte, zero_add]
    have hoff : ∀ x y : I,
        bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L (c₁, x) (c₂, y) =
          dt * (TauCeti.crossProductMatrix ℝ m₀ c₁ c₂ * L x y) := fun x y ↦ by
      simp [bdf1UndampedMatrix_def, hc, discreteCrossMatrix_mul_blockLaplacian_apply]
    simp_rw [hoff, ← Finset.mul_sum]

end BlockAggregates

section CoarseAccretivityAndInvertibility
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- **Exact coarse quadratic-form identity for undamped BDF1 with constant magnetization**:
`u ⬝ᵥ (bdf1CoarseMatrix G A *ᵥ u) = ∑ j, |G j| * u_j²` whenever `L` is symmetric. -/
theorem dotProduct_bdf1CoarseMatrix_undamped_const {G : J → Finset (Fin 3 × I)}
    (hG : Matrix.IsAggregateFamily G) (dt : ℝ) (m₀ : Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : L.IsSymm) (u : J → ℝ) :
    dotProduct u (bdf1CoarseMatrix G (bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L) *ᵥ u) =
      ∑ j : J, ((G j).card : ℝ) * (u j * u j) := by
  rw [dotProduct_bdf1CoarseMatrix_mulVec, dotProduct_bdf1UndampedMatrix_const_mulVec dt m₀ hL,
    hG.dotProduct_aggProlongation_mulVec]

/-- **Coarse coercivity amplification for undamped BDF1** by minimum aggregate size `s`. -/
theorem coercive_bdf1CoarseMatrix_undamped_const {G : J → Finset (Fin 3 × I)}
    (hG : Matrix.IsAggregateFamily G) {s : ℕ} (hs : ∀ j : J, s ≤ (G j).card)
    (dt : ℝ) (m₀ : Fin 3 → ℝ) {L : Matrix I I ℝ} (hL : L.IsSymm) (u : J → ℝ) :
    (s : ℝ) * dotProduct u u ≤
      dotProduct u (bdf1CoarseMatrix G (bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L) *ᵥ u) := by
  have h := hG.coercive_amgCoarseMatrix_aggProlongation hs zero_le_one
    (fun v ↦ by rw [one_mul, dotProduct_bdf1UndampedMatrix_const_mulVec dt m₀ hL]) u
  simpa [bdf1CoarseMatrix_def] using h

/-- **Coarse coercivity amplification for damped BDF1**: under minimum aggregate size `s`,
`0 ≤ α * dt`, and `(-L).PosSemidef`, `bdf1CoarseMatrix G (bdf1DampedMatrix ...)` is `s`-coercive. -/
theorem coercive_bdf1CoarseMatrix_damped_const {G : J → Finset (Fin 3 × I)}
    (hG : Matrix.IsAggregateFamily G) {s : ℕ} (hs : ∀ j : J, s ≤ (G j).card)
    {dt α : ℝ} (hαdt : 0 ≤ α * dt) (m₀ : Fin 3 → ℝ) {L : Matrix I I ℝ} (hL : (-L).PosSemidef)
    (u : J → ℝ) :
    (s : ℝ) * dotProduct u u ≤
      dotProduct u (bdf1CoarseMatrix G (bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L) *ᵥ u) := by
  have h := hG.coercive_amgCoarseMatrix_aggProlongation hs zero_le_one
    (fun v ↦ by simpa only [one_mul] using le_dotProduct_bdf1DampedMatrix_const_mulVec hαdt m₀ hL v)
    u
  simpa [bdf1CoarseMatrix_def] using h

private lemma dotProduct_self_pos_of_ne_zero_gen {K : Type*} [Fintype K] {v : K → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
    ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩

/-- **Unconditional coarse-grid invertibility for undamped BDF1** under nonempty aggregates. -/
theorem isUnit_bdf1CoarseMatrix_undamped_const [DecidableEq J] {G : J → Finset (Fin 3 × I)}
    (hG : Matrix.IsAggregateFamily G) (hne : ∀ j : J, (G j).Nonempty)
    (dt : ℝ) (m₀ : Fin 3 → ℝ) {L : Matrix I I ℝ} (hL : L.IsSymm) :
    IsUnit (bdf1CoarseMatrix G (bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L)) := by
  rw [bdf1CoarseMatrix_def]
  refine hG.isUnit_amgCoarseMatrix_aggProlongation_of_pos hne fun v hv ↦ ?_
  rw [dotProduct_bdf1UndampedMatrix_const_mulVec dt m₀ hL]
  exact dotProduct_self_pos_of_ne_zero_gen hv

/-- **Unconditional coarse-grid invertibility for damped BDF1** under nonempty aggregates,
`0 ≤ α * dt`, and `(-L).PosSemidef`. -/
theorem isUnit_bdf1CoarseMatrix_damped_const [DecidableEq J] {G : J → Finset (Fin 3 × I)}
    (hG : Matrix.IsAggregateFamily G) (hne : ∀ j : J, (G j).Nonempty)
    {dt α : ℝ} (hαdt : 0 ≤ α * dt) (m₀ : Fin 3 → ℝ) {L : Matrix I I ℝ} (hL : (-L).PosSemidef) :
    IsUnit (bdf1CoarseMatrix G (bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L)) := by
  rw [bdf1CoarseMatrix_def]
  refine hG.isUnit_amgCoarseMatrix_aggProlongation_of_pos hne fun v hv ↦
    lt_of_lt_of_le (dotProduct_self_pos_of_ne_zero_gen hv)
      (le_dotProduct_bdf1DampedMatrix_const_mulVec hαdt m₀ hL v)

/-- **Unconditional coarse-grid invertibility for full LLG BDF1** under nonempty aggregates,
`0 ≤ α * (ε * dt)`, and `(-L).PosSemidef`. -/
theorem isUnit_bdf1CoarseMatrix_fullLLG_const [DecidableEq J] {G : J → Finset (Fin 3 × I)}
    (hG : Matrix.IsAggregateFamily G) (hne : ∀ j : J, (G j).Nonempty)
    {dt α ε : ℝ} (hαεdt : 0 ≤ α * (ε * dt)) (m₀ : Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : (-L).PosSemidef) :
    IsUnit (bdf1CoarseMatrix G (bdf1FullLLGMatrix dt α ε (fun _ : I ↦ m₀) L)) := by
  rw [bdf1FullLLGMatrix_def]; exact isUnit_bdf1CoarseMatrix_damped_const hG hne hαεdt m₀ hL

end CoarseAccretivityAndInvertibility
end AggregationCoarsening

/-! ### 2. Two-Grid Error Propagation and Geometric Coarsening Complexity -/

section TwoGridAndComplexity

section TwoGrid
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The `ν`-step smoothed aggregation two-grid error propagation matrix for a `3`-component BDF1
system `A` with aggregate collection `G` and pre/post-smoothers `S_pre`, `S_post`. -/
noncomputable def bdf1TwoGridError (A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ)
    (G : J → Finset (Fin 3 × I)) (S_pre S_post : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) (ν : ℕ) :
    Matrix (Fin 3 × I) (Fin 3 × I) ℝ :=
  Matrix.twoGridErrorMatrix A (Matrix.aggProlongation G) S_pre S_post ν

/-- Definitional unfolding of `bdf1TwoGridError`. -/
theorem bdf1TwoGridError_def (A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ)
    (G : J → Finset (Fin 3 × I)) (S_pre S_post : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) (ν : ℕ) :
    bdf1TwoGridError A G S_pre S_post ν =
      Matrix.twoGridErrorMatrix A (Matrix.aggProlongation G) S_pre S_post ν := rfl

@[simp, grind =]
theorem bdf1TwoGridError_zero (A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ)
    (G : J → Finset (Fin 3 × I)) (S_pre S_post : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) :
    bdf1TwoGridError A G S_pre S_post 0 =
      Matrix.amgErrorPropagation (Matrix.aggProlongation G)ᵀ A (Matrix.aggProlongation G) := by
  rw [bdf1TwoGridError_def, Matrix.twoGridErrorMatrix_zero]

@[simp, grind =]
theorem bdf1TwoGridError_one (A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ)
    (G : J → Finset (Fin 3 × I)) (S_pre S_post : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) :
    bdf1TwoGridError A G S_pre S_post 1 =
      S_post * Matrix.amgErrorPropagation (Matrix.aggProlongation G)ᵀ A (Matrix.aggProlongation G) *
        S_pre := by
  rw [bdf1TwoGridError_def, Matrix.twoGridErrorMatrix_one]

/-- Inductive smoothing recurrence for `bdf1TwoGridError`. -/
theorem bdf1TwoGridError_succ (A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ)
    (G : J → Finset (Fin 3 × I)) (S_pre S_post : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) (ν : ℕ) :
    bdf1TwoGridError A G S_pre S_post (ν + 1) =
      S_post * bdf1TwoGridError A G S_pre S_post ν * S_pre := by
  rw [bdf1TwoGridError_def, bdf1TwoGridError_def, Matrix.twoGridErrorMatrix_succ]

/-- Unsmoothed coarse-grid correction (`ν = 0`) annihilates `Matrix.aggProlongation G` whenever
`bdf1CoarseMatrix G A` is a unit. -/
theorem bdf1TwoGridError_mul_aggProlongation_zero {A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ}
    {G : J → Finset (Fin 3 × I)} (hAc : IsUnit (bdf1CoarseMatrix G A))
    (S_pre S_post : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) :
    bdf1TwoGridError A G S_pre S_post 0 *
      (Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ) = 0 := by
  rw [bdf1TwoGridError_zero]; rw [bdf1CoarseMatrix_def] at hAc
  exact Matrix.amgErrorPropagation_mul_prolongation hAc

/-- Post-smoothed coarse-grid correction (`S_pre = 1`) annihilates every coarse mode in
`range(aggProlongation G)` whenever `bdf1CoarseMatrix G A` is a unit. -/
theorem bdf1TwoGridError_post_mul_aggProlongation {A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ}
    {G : J → Finset (Fin 3 × I)} (hAc : IsUnit (bdf1CoarseMatrix G A))
    (S_post : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) (ν : ℕ) :
    bdf1TwoGridError A G 1 S_post ν *
      (Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ) = 0 := by
  rw [bdf1TwoGridError_def, Matrix.twoGridErrorMatrix_def, one_pow, Matrix.mul_one,
    Matrix.mul_assoc]
  rw [bdf1CoarseMatrix_def] at hAc
  rw [Matrix.amgErrorPropagation_mul_prolongation hAc, Matrix.mul_zero]

/-- Galerkin coarse-residual orthogonality after pre-smoothing and coarse-grid correction
(`S_post = 1`): `(aggProlongation G)ᵀ * A * bdf1TwoGridError A G S_pre 1 ν = 0`. -/
theorem transpose_mul_bdf1TwoGridError_pre {A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ}
    {G : J → Finset (Fin 3 × I)} (hAc : IsUnit (bdf1CoarseMatrix G A))
    (S_pre : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) (ν : ℕ) :
    (Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ)ᵀ * A *
      bdf1TwoGridError A G S_pre 1 ν = 0 := by
  rw [bdf1TwoGridError_def, Matrix.twoGridErrorMatrix_def, one_pow, Matrix.one_mul]
  rw [bdf1CoarseMatrix_def] at hAc
  calc (Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ)ᵀ * A *
        (Matrix.amgErrorPropagation (Matrix.aggProlongation G)ᵀ A (Matrix.aggProlongation G) *
          S_pre ^ ν)
      = ((Matrix.aggProlongation G : Matrix (Fin 3 × I) J ℝ)ᵀ * A *
          Matrix.amgErrorPropagation (Matrix.aggProlongation G)ᵀ A (Matrix.aggProlongation G)) *
          S_pre ^ ν := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [Matrix.restriction_mul_mul_amgErrorPropagation hAc, Matrix.zero_mul]

end TwoGrid

section Complexity

/-- Lifting a spatial node hierarchy `n_sp : ℕ → ℕ` to `3`-component BDF1 unknowns `k ↦ 3 * n_sp k`
preserves `Matrix.IsGeometricCoarsening` with the same factor `C_m`. -/
theorem isGeometricCoarsening_bdf1Dofs {C_m : ℝ} {D : ℕ} {n_sp : ℕ → ℕ}
    (h : Matrix.IsGeometricCoarsening C_m D n_sp) :
    Matrix.IsGeometricCoarsening C_m D (fun k ↦ 3 * n_sp k) :=
  h.mul_const (by decide : 0 < 3)

/-- **Linear `O(n₀)` V-cycle arithmetic complexity for `3`-component BDF1 hierarchies** under
geometric spatial coarsening with factor `C_m > 1`. -/
theorem vCycleWork_bdf1_le {C_m : ℝ} {D : ℕ} {n_sp : ℕ → ℕ}
    (h : Matrix.IsGeometricCoarsening C_m D n_sp) {w_smooth w_coarse : ℝ}
    (hw : 0 ≤ max w_smooth w_coarse) :
    Matrix.vCycleWork D (fun k ↦ 3 * n_sp k) w_smooth w_coarse ≤
      (C_m / (C_m - 1)) * max w_smooth w_coarse * (3 * (n_sp 0 : ℝ)) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    (isGeometricCoarsening_bdf1Dofs h).vCycleWork_le hw

/-- **Two-pass pairwise-matching complexity (`C_m = 4`)**: V-cycle work is bounded by `4 / 3` times
the fine-level cost `max w_smooth w_coarse * (3 * n_sp 0)`. -/
theorem vCycleWork_bdf1_factor_four_le {D : ℕ} {n_sp : ℕ → ℕ}
    (h : Matrix.IsGeometricCoarsening 4 D n_sp) {w_smooth w_coarse : ℝ}
    (hw : 0 ≤ max w_smooth w_coarse) :
    Matrix.vCycleWork D (fun k ↦ 3 * n_sp k) w_smooth w_coarse ≤
      (4 / 3 : ℝ) * max w_smooth w_coarse * (3 * (n_sp 0 : ℝ)) := by
  have hle := vCycleWork_bdf1_le h hw
  have h4 : (4 : ℝ) / ((4 : ℝ) - 1) = 4 / 3 := by norm_num
  rwa [h4] at hle

/-- **Slightly-less-than-four pairwise-matching complexity (`3 ≤ C_m`, Section 3.1)**: V-cycle work
is bounded by `3 / 2` times the fine-level cost whenever `3 ≤ C_m`. -/
theorem vCycleWork_bdf1_factor_ge_three_le {C_m : ℝ} {D : ℕ} {n_sp : ℕ → ℕ}
    (h : Matrix.IsGeometricCoarsening C_m D n_sp) (hC3 : 3 ≤ C_m) {w_smooth w_coarse : ℝ}
    (hw : 0 ≤ max w_smooth w_coarse) :
    Matrix.vCycleWork D (fun k ↦ 3 * n_sp k) w_smooth w_coarse ≤
      (3 / 2 : ℝ) * max w_smooth w_coarse * (3 * (n_sp 0 : ℝ)) := by
  have hratio : C_m / (C_m - 1) ≤ 3 / 2 := by
    rw [div_le_iff₀ (by linarith : 0 < C_m - 1)]; linarith
  have hnonneg : 0 ≤ max w_smooth w_coarse * (3 * (n_sp 0 : ℝ)) := mul_nonneg hw (by positivity)
  calc Matrix.vCycleWork D (fun k ↦ 3 * n_sp k) w_smooth w_coarse
      ≤ (C_m / (C_m - 1)) * (max w_smooth w_coarse * (3 * (n_sp 0 : ℝ))) := by
          simpa only [mul_assoc] using vCycleWork_bdf1_le h hw
    _ ≤ (3 / 2 : ℝ) * (max w_smooth w_coarse * (3 * (n_sp 0 : ℝ))) :=
          mul_le_mul_of_nonneg_right hratio hnonneg
    _ = (3 / 2 : ℝ) * max w_smooth w_coarse * (3 * (n_sp 0 : ℝ)) := by ring

end Complexity
end TwoGridAndComplexity

/-! ### 3. Economical Variable-Preconditioned GCR / GMRESR on BDF1 Systems -/

section PreconditionedGCRSolver

section VariablePreconGCR
variable {n : Type*} [Fintype n]

/-- A `k`-step **variable-preconditioned GCR run** for `A u = b`
from initial approximation `u₀` with step-dependent preconditioners
`prec : ℕ → (n → ℝ) → (n → ℝ)`: `A Z = C Γ` with `z_j = prec j r_j`. -/
def IsVariablePreconGCR (A : Matrix n n ℝ) (b u₀ : n → ℝ)
    (prec : ℕ → (n → ℝ) → (n → ℝ)) {k : ℕ} (Z C : Matrix n (Fin k) ℝ)
    (Γ : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  A.IsGCRFactorization Z C Γ ∧
    ∀ j : Fin k, (fun p ↦ Z p j) = prec j.1 (Matrix.gcrResStep C (b - A *ᵥ u₀) j.1)

/-- Definitional unfolding of `IsVariablePreconGCR`. -/
theorem isVariablePreconGCR_def (A : Matrix n n ℝ) (b u₀ : n → ℝ)
    (prec : ℕ → (n → ℝ) → (n → ℝ)) {k : ℕ} (Z C : Matrix n (Fin k) ℝ)
    (Γ : Matrix (Fin k) (Fin k) ℝ) :
    IsVariablePreconGCR A b u₀ prec Z C Γ ↔
      A.IsGCRFactorization Z C Γ ∧
        ∀ j : Fin k, (fun p ↦ Z p j) = prec j.1 (Matrix.gcrResStep C (b - A *ᵥ u₀) j.1) := Iff.rfl

@[simp, grind =]
theorem isVariablePreconGCR_iff {A : Matrix n n ℝ} {b u₀ : n → ℝ}
    {prec : ℕ → (n → ℝ) → (n → ℝ)} {k : ℕ} {Z C : Matrix n (Fin k) ℝ}
    {Γ : Matrix (Fin k) (Fin k) ℝ} :
    IsVariablePreconGCR A b u₀ prec Z C Γ ↔
      A.IsGCRFactorization Z C Γ ∧
        ∀ j : Fin k, (fun p ↦ Z p j) = prec j.1 (Matrix.gcrResStep C (b - A *ᵥ u₀) j.1) := Iff.rfl

/-- Base `0`-step initialization of Algorithm 1. -/
theorem isVariablePreconGCR_zero (A : Matrix n n ℝ) (b u₀ : n → ℝ)
    (prec : ℕ → (n → ℝ) → (n → ℝ)) :
    IsVariablePreconGCR A b u₀ prec (0 : Matrix n (Fin 0) ℝ) (0 : Matrix n (Fin 0) ℝ)
      (0 : Matrix (Fin 0) (Fin 0) ℝ) := by
  rw [isVariablePreconGCR_iff, Matrix.isGCRFactorization_iff_transpose]
  exact ⟨⟨by ext i; exact i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0, by ext _ j; exact j.elim0⟩,
    fun j ↦ j.elim0⟩

private lemma gcrResStep_submatrix_eq {j k : ℕ} (hjk : j ≤ k) (C : Matrix n (Fin k) ℝ)
    (r₀ : n → ℝ) :
    ∀ t : ℕ, t ≤ j →
      Matrix.gcrResStep (C.submatrix id (Fin.castLE hjk)) r₀ t = Matrix.gcrResStep C r₀ t := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Matrix.gcrResStep_succ_of_lt _ r₀ ht,
      Matrix.gcrResStep_succ_of_lt C r₀ (lt_of_lt_of_le ht hjk), ih (Nat.le_of_succ_le ht)]
    rfl

/-- **Early-exit prefix closure (`\label{alg:precon_gcr_econ}`, Step 6: "reset `m = j`")**:
truncating a `k`-step variable-preconditioned GCR run at `j ≤ k` yields a valid `j`-step run. -/
theorem IsVariablePreconGCR.prefix {A : Matrix n n ℝ} {b u₀ : n → ℝ}
    {prec : ℕ → (n → ℝ) → (n → ℝ)} {j k : ℕ} (hjk : j ≤ k)
    {Z C : Matrix n (Fin k) ℝ} {Γ : Matrix (Fin k) (Fin k) ℝ}
    (h : IsVariablePreconGCR A b u₀ prec Z C Γ) :
    IsVariablePreconGCR A b u₀ prec
      (Z.submatrix id (Fin.castLE hjk))
      (C.submatrix id (Fin.castLE hjk))
      (Γ.submatrix (Fin.castLE hjk) (Fin.castLE hjk)) := by
  rcases h with ⟨hfact, hprec⟩
  refine ⟨hfact.prefix hjk, fun idx ↦ ?_⟩
  have hres := gcrResStep_submatrix_eq hjk C (b - A *ᵥ u₀) idx.1 (le_of_lt idx.isLt)
  simpa only [Matrix.submatrix_apply, id_eq, Fin.val_castLE, hres] using
    hprec (Fin.castLE hjk idx)

/-- Next search-direction matrix `Z'` appending `z_k` (Algorithm 1, Step 1). -/
def preconGCRNextZ {k : ℕ} (Z : Matrix n (Fin k) ℝ) (z : n → ℝ) : Matrix n (Fin (k + 1)) ℝ :=
  Matrix.of fun p j ↦ Fin.lastCases (z p) (fun j' ↦ Z p j') j

/-- Next orthonormal basis matrix `C'` appending Modified Gram-Schmidt normalized `c_k`. -/
noncomputable def preconGCRNextC (A : Matrix n n ℝ) {k : ℕ} (C : Matrix n (Fin k) ℝ)
    (z : n → ℝ) : Matrix n (Fin (k + 1)) ℝ :=
  let c_rem := Matrix.gcrOrthogStep C (A *ᵥ z) k
  let γ_diag := ‖(WithLp.toLp 2 c_rem : EuclideanSpace ℝ n)‖
  Matrix.of fun p j ↦ Fin.lastCases ((γ_diag⁻¹ • c_rem) p) (fun j' ↦ C p j') j

/-- Next upper-triangular matrix `Γ'` appending Modified Gram-Schmidt coefficients and norm. -/
noncomputable def preconGCRNextGamma (A : Matrix n n ℝ) {k : ℕ} (C : Matrix n (Fin k) ℝ)
    (Γ : Matrix (Fin k) (Fin k) ℝ) (z : n → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let w := A *ᵥ z
  let c_rem := Matrix.gcrOrthogStep C w k
  let γ_col := Matrix.gcrOrthogCoeff C w
  let γ_diag := ‖(WithLp.toLp 2 c_rem : EuclideanSpace ℝ n)‖
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases γ_diag (fun _ ↦ (0 : ℝ)) j)
      (fun i' ↦ Fin.lastCases (γ_col i') (fun j' ↦ Γ i' j') j) i

/-- **One-step Modified Gram-Schmidt advance of Algorithm 1**:
appending `z_k = prec k r_k` when `gcrOrthogStep C (A *ᵥ z_k) k ≠ 0` yields a `(k + 1)`-step run. -/
theorem IsVariablePreconGCR.step {A : Matrix n n ℝ} {b u₀ : n → ℝ}
    {prec : ℕ → (n → ℝ) → (n → ℝ)} {k : ℕ} {Z C : Matrix n (Fin k) ℝ}
    {Γ : Matrix (Fin k) (Fin k) ℝ} (h : IsVariablePreconGCR A b u₀ prec Z C Γ)
    (hrem : Matrix.gcrOrthogStep C
      (A *ᵥ prec k (Matrix.gcrResStep C (b - A *ᵥ u₀) k)) k ≠ 0) :
    let z_k := prec k (Matrix.gcrResStep C (b - A *ᵥ u₀) k)
    IsVariablePreconGCR A b u₀ prec (preconGCRNextZ Z z_k) (preconGCRNextC A C z_k)
      (preconGCRNextGamma A C Γ z_k) := by
  intro z_k; rcases h with ⟨hfact, hprec⟩
  have hsub : (preconGCRNextC A C z_k).submatrix id (Fin.castLE (Nat.le_succ k)) = C := by
    ext p j
    change Fin.lastCases _ (fun j' ↦ C p j') j.castSucc = C p j
    rw [Fin.lastCases_castSucc]
  refine ⟨hfact.extend_mgs z_k hrem, fun j ↦ ?_⟩
  cases j using Fin.lastCases with
  | last =>
    have hres_eq := gcrResStep_submatrix_eq (Nat.le_succ k) (preconGCRNextC A C z_k)
      (b - A *ᵥ u₀) k le_rfl
    rw [hsub] at hres_eq
    ext p; simp only [preconGCRNextZ, Matrix.of_apply, Fin.lastCases_last, Fin.val_last, ← hres_eq]
    rfl
  | cast j' =>
    have hres_eq := gcrResStep_submatrix_eq (Nat.le_succ k) (preconGCRNextC A C z_k)
      (b - A *ᵥ u₀) j'.1 (le_of_lt j'.isLt)
    rw [hsub] at hres_eq
    ext p; have hp := congr_fun (hprec j') p
    simpa only [preconGCRNextZ, Matrix.of_apply, Fin.lastCases_castSucc, Fin.val_castSucc,
      ← hres_eq] using hp

/-- **Residual shift when `u₀` is omitted in Step 13**:
`b - A (Z (Γ⁻¹ a)) = gcrResidual C r₀ + A u₀`, agreeing with `gcrResidual C r₀` iff `A u₀ = 0`. -/
theorem bdf1EconUpdate_omitted_init_residual_eq {A : Matrix n n ℝ} {k : ℕ}
    {Z C : Matrix n (Fin k) ℝ} {Γ : Matrix (Fin k) (Fin k) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : n → ℝ) :
    let r₀ := b - A *ᵥ u₀
    let u_omit := Z *ᵥ (Γ⁻¹ *ᵥ Matrix.gcrCoeff C r₀)
    b - A *ᵥ u_omit = Matrix.gcrResidual C r₀ + A *ᵥ u₀ ∧
      (b - A *ᵥ u_omit = Matrix.gcrResidual C r₀ ↔ A *ᵥ u₀ = 0) := by
  intro r₀ u_omit
  have hexact := h.residual_gcrEconUpdate_eq b u₀
  rw [Matrix.gcrEconUpdate_def, mulVec_add] at hexact
  have hshift : b - A *ᵥ u_omit = Matrix.gcrResidual C r₀ + A *ᵥ u₀ := by
    ext p; have hp := congr_fun hexact p
    simp only [u_omit, r₀, Pi.sub_apply, Pi.add_apply] at hp ⊢; linarith
  refine ⟨hshift, ?_⟩
  rw [hshift]
  exact ⟨fun heq ↦ by
      ext p; have hp := congr_fun heq p
      simp only [Pi.add_apply, Pi.zero_apply] at hp ⊢; linarith,
    fun h0 ↦ by rw [h0, add_zero]⟩

end VariablePreconGCR

section BDF1SystemGCR
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Economical preconditioned GCR solver applied directly to the full LLG BDF1 system
`bdf1FullLLGMatrix dt α ε m L *ᵥ toVecField u = bdf1FullLLGRhs dt α m f`. -/
noncomputable def bdf1PreconGCRSolve (dt α ε : ℝ) (m f u₀ : I → Fin 3 → ℝ) (L : Matrix I I ℝ)
    {k : ℕ} (Z C : Matrix (Fin 3 × I) (Fin k) ℝ) (Γ : Matrix (Fin k) (Fin k) ℝ) :
    I → Fin 3 → ℝ :=
  toVecField.symm (Matrix.gcrEconUpdate (toVecField u₀) Z C Γ
    (bdf1FullLLGRhs dt α m f - bdf1FullLLGMatrix dt α ε m L *ᵥ toVecField u₀))

/-- Definitional unfolding of `bdf1PreconGCRSolve`. -/
theorem bdf1PreconGCRSolve_def (dt α ε : ℝ) (m f u₀ : I → Fin 3 → ℝ) (L : Matrix I I ℝ)
    {k : ℕ} (Z C : Matrix (Fin 3 × I) (Fin k) ℝ) (Γ : Matrix (Fin k) (Fin k) ℝ) :
    bdf1PreconGCRSolve dt α ε m f u₀ L Z C Γ =
      toVecField.symm (Matrix.gcrEconUpdate (toVecField u₀) Z C Γ
        (bdf1FullLLGRhs dt α m f - bdf1FullLLGMatrix dt α ε m L *ᵥ toVecField u₀)) := rfl

@[simp, grind =]
theorem toVecField_bdf1PreconGCRSolve (dt α ε : ℝ) (m f u₀ : I → Fin 3 → ℝ) (L : Matrix I I ℝ)
    {k : ℕ} (Z C : Matrix (Fin 3 × I) (Fin k) ℝ) (Γ : Matrix (Fin k) (Fin k) ℝ) :
    toVecField (bdf1PreconGCRSolve dt α ε m f u₀ L Z C Γ) =
      Matrix.gcrEconUpdate (toVecField u₀) Z C Γ
        (bdf1FullLLGRhs dt α m f - bdf1FullLLGMatrix dt α ε m L *ᵥ toVecField u₀) :=
  Equiv.apply_symm_apply toVecField _

omit [DecidableEq I] in
/-- Relative residual stopping predicate `‖r‖₂ < tol * ‖b‖₂` (Algorithm 1, Step 6). -/
def bdf1StopsWithinTol (b r : Fin 3 × I → ℝ) (tol : ℝ) : Prop :=
  ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin 3 × I))‖ <
    tol * ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 3 × I))‖

omit [DecidableEq I] in
/-- Definitional unfolding of `bdf1StopsWithinTol`. -/
theorem bdf1StopsWithinTol_def (b r : Fin 3 × I → ℝ) (tol : ℝ) :
    bdf1StopsWithinTol b r tol ↔
      ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin 3 × I))‖ <
        tol * ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 3 × I))‖ := Iff.rfl

omit [DecidableEq I] in
@[simp, grind =]
theorem bdf1StopsWithinTol_iff {b r : Fin 3 × I → ℝ} {tol : ℝ} :
    bdf1StopsWithinTol b r tol ↔
      ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Fin 3 × I))‖ <
        tol * ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 3 × I))‖ := Iff.rfl

/-- **Exact residual equivalence for BDF1 economical GCR**:
the true BDF1 linear residual equals both `gcrResidual C r₀` and `gcrResStep C r₀ k`. -/
theorem bdf1PreconGCRSolve_residual_eq {dt α ε : ℝ} {m f u₀ : I → Fin 3 → ℝ}
    {L : Matrix I I ℝ} {k : ℕ} {Z C : Matrix (Fin 3 × I) (Fin k) ℝ}
    {Γ : Matrix (Fin k) (Fin k) ℝ}
    (h : (bdf1FullLLGMatrix dt α ε m L).IsGCRFactorization Z C Γ) :
    let A := bdf1FullLLGMatrix dt α ε m L
    let b := bdf1FullLLGRhs dt α m f
    let r₀ := b - A *ᵥ toVecField u₀
    b - A *ᵥ toVecField (bdf1PreconGCRSolve dt α ε m f u₀ L Z C Γ) = Matrix.gcrResidual C r₀ ∧
      b - A *ᵥ toVecField (bdf1PreconGCRSolve dt α ε m f u₀ L Z C Γ) =
        Matrix.gcrResStep C r₀ k := by
  intro A b r₀; rw [toVecField_bdf1PreconGCRSolve]
  exact ⟨h.residual_gcrEconUpdate_eq b (toVecField u₀),
    (h.gcrStep_recursive_eq b (toVecField u₀)).2.1.symm⟩

/-- **Equivalence between economical GCR and standard recursive GCR/GMRESR on BDF1 systems**. -/
theorem bdf1PreconGCRSolve_eq_standardGCR {dt α ε : ℝ} {m f u₀ : I → Fin 3 → ℝ}
    {L : Matrix I I ℝ} {k : ℕ} {Z C : Matrix (Fin 3 × I) (Fin k) ℝ}
    {Γ : Matrix (Fin k) (Fin k) ℝ}
    (h : (bdf1FullLLGMatrix dt α ε m L).IsGCRFactorization Z C Γ) :
    let A := bdf1FullLLGMatrix dt α ε m L
    let b := bdf1FullLLGRhs dt α m f
    toVecField (bdf1PreconGCRSolve dt α ε m f u₀ L Z C Γ) =
      Matrix.gcrStandardUpdate (toVecField u₀) Z C Γ (b - A *ᵥ toVecField u₀) k := by
  rw [toVecField_bdf1PreconGCRSolve]; exact (h.gcrEconUpdate_eq_standardGCR _ _).1

/-- **Global minimal-residual optimality of `bdf1PreconGCRSolve`** over `toVecField u₀ + range(Z)`.
-/
theorem isLeast_norm_residual_bdf1PreconGCRSolve {dt α ε : ℝ} {m f u₀ : I → Fin 3 → ℝ}
    {L : Matrix I I ℝ} {k : ℕ} {Z C : Matrix (Fin 3 × I) (Fin k) ℝ}
    {Γ : Matrix (Fin k) (Fin k) ℝ}
    (h : (bdf1FullLLGMatrix dt α ε m L).IsGCRFactorization Z C Γ) :
    let A := bdf1FullLLGMatrix dt α ε m L
    let b := bdf1FullLLGRhs dt α m f
    IsLeast
      (Set.range fun y : Fin k → ℝ ↦
        ‖(WithLp.toLp 2 (b - A *ᵥ (toVecField u₀ + Z *ᵥ y)) : EuclideanSpace ℝ (Fin 3 × I))‖)
      ‖(WithLp.toLp 2 (b - A *ᵥ toVecField (bdf1PreconGCRSolve dt α ε m f u₀ L Z C Γ)) :
        EuclideanSpace ℝ (Fin 3 × I))‖ := by
  rw [toVecField_bdf1PreconGCRSolve]; exact h.isLeast_norm_residual_gcrEconUpdate _ _

/-- **Monotone Euclidean residual decrease** across all steps of preconditioned GCR on BDF1. -/
theorem antitone_norm_bdf1PreconGCR_resStep {dt α ε : ℝ} {m f u₀ : I → Fin 3 → ℝ}
    {L : Matrix I I ℝ} {k : ℕ} {Z C : Matrix (Fin 3 × I) (Fin k) ℝ}
    {Γ : Matrix (Fin k) (Fin k) ℝ}
    (h : (bdf1FullLLGMatrix dt α ε m L).IsGCRFactorization Z C Γ) :
    let r₀ := bdf1FullLLGRhs dt α m f - bdf1FullLLGMatrix dt α ε m L *ᵥ toVecField u₀
    Antitone fun t ↦ ‖(WithLp.toLp 2 (Matrix.gcrResStep C r₀ t) : EuclideanSpace ℝ (Fin 3 × I))‖ :=
  (h.gcrStep_recursive_eq _ _).2.2.2

/-- **Early-stopping correctness (`\label{alg:precon_gcr_econ}`, Step 6)**: if `gcrResStep C r₀ j`
(`j ≤ k`) meets `bdf1StopsWithinTol`, both the `j`-prefix iterate and the `k`-step iterate satisfy
`bdf1StopsWithinTol` for their true BDF1 linear residuals. -/
theorem bdf1PreconGCRSolve_stopsWithinTol_of_prefix {dt α ε tol : ℝ} {m f u₀ : I → Fin 3 → ℝ}
    {L : Matrix I I ℝ} {j k : ℕ} (hjk : j ≤ k) {Z C : Matrix (Fin 3 × I) (Fin k) ℝ}
    {Γ : Matrix (Fin k) (Fin k) ℝ}
    (h : (bdf1FullLLGMatrix dt α ε m L).IsGCRFactorization Z C Γ)
    (htol : bdf1StopsWithinTol (bdf1FullLLGRhs dt α m f)
      (Matrix.gcrResStep C
        (bdf1FullLLGRhs dt α m f - bdf1FullLLGMatrix dt α ε m L *ᵥ toVecField u₀) j) tol) :
    let A := bdf1FullLLGMatrix dt α ε m L
    let b := bdf1FullLLGRhs dt α m f
    let u_j := bdf1PreconGCRSolve dt α ε m f u₀ L (Z.submatrix id (Fin.castLE hjk))
      (C.submatrix id (Fin.castLE hjk)) (Γ.submatrix (Fin.castLE hjk) (Fin.castLE hjk))
    let u_k := bdf1PreconGCRSolve dt α ε m f u₀ L Z C Γ
    bdf1StopsWithinTol b (b - A *ᵥ toVecField u_j) tol ∧
      bdf1StopsWithinTol b (b - A *ᵥ toVecField u_k) tol := by
  intro A b u_j u_k; set r₀ := b - A *ᵥ toVecField u₀
  have hres_j := (bdf1PreconGCRSolve_residual_eq (m := m) (f := f) (u₀ := u₀) (h.prefix hjk)).2
  have hres_k := (bdf1PreconGCRSolve_residual_eq (m := m) (f := f) (u₀ := u₀) h).2
  have hsub_eq := gcrResStep_submatrix_eq hjk C r₀ j le_rfl
  refine ⟨by rwa [bdf1StopsWithinTol_iff, hres_j, hsub_eq, ← bdf1StopsWithinTol_iff], ?_⟩
  rw [bdf1StopsWithinTol_iff, hres_k]; rw [bdf1StopsWithinTol_iff] at htol
  exact lt_of_le_of_lt (antitone_norm_bdf1PreconGCR_resStep h hjk) htol

/-- **Exact GCR solve + unit-sphere renormalization**: when `bdf1PreconGCRSolve` attains zero
residual on damped BDF1 (`ε = 1`, `f = 0`) from unit-length `m`, `normalizeVec (u i)` lies on `S²`.
-/
theorem bdf1PreconGCRSolve_unit_sphere_projection {dt α : ℝ} {m u₀ : I → Fin 3 → ℝ}
    {L : Matrix I I ℝ} {k : ℕ} {Z C : Matrix (Fin 3 × I) (Fin k) ℝ}
    {Γ : Matrix (Fin k) (Fin k) ℝ}
    (hres : bdf1FullLLGRhs dt α m 0 -
      bdf1FullLLGMatrix dt α 1 m L *ᵥ toVecField (bdf1PreconGCRSolve dt α 1 m 0 u₀ L Z C Γ) = 0)
    {i : I} (hm : dotProduct (m i) (m i) = 1) :
    let u := bdf1PreconGCRSolve dt α 1 m 0 u₀ L Z C Γ
    1 ≤ dotProduct (u i) (u i) ∧ dotProduct (normalizeVec (u i)) (normalizeVec (u i)) = 1 := by
  intro u
  have hsol : bdf1DampedMatrix dt α m L *ᵥ toVecField u = toVecField m := by
    have heq := (sub_eq_zero.mp hres).symm
    rwa [bdf1FullLLGMatrix_one_exchange, bdf1FullLLGRhs_zero_field] at heq
  obtain ⟨hge, hne⟩ := bdf1Damped_unit_norm_ge_one dt α m u L hsol hm
  exact ⟨hge, dotProduct_self_normalizeVec hne⟩

end BDF1SystemGCR
end PreconditionedGCRSolver

/-! ### 4. Accretive Krylov Contraction and Spatial/Temporal Conditioning Growth -/

section ConvergenceAndConditioning

private lemma norm_toLp_sq_eq_dot {K : Type*} [Fintype K] (v : K → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ K)‖ ^ 2 = dotProduct v v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, abs_mul_abs_self, sq]

/-- **One-step preconditioned GCR residual contraction for accretive preconditioned operators**:
if `A * B` is `ν`-coercive (`0 < ν`) and `M`-bounded (`0 < M`), then for `r₀ = b - A *ᵥ u₀ ≠ 0`,
`z₀ = B *ᵥ r₀` never breaks down and `‖r₁‖₂² ≤ (1 - ν² / M²) * ‖r₀‖₂²`. -/
theorem exists_oneStep_preconGCR_contraction {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} {ν M : ℝ} (hν : 0 < ν) (hM : 0 < M)
    (hcoerc : ∀ v : n → ℝ, ν * dotProduct v v ≤ dotProduct v ((A * B) *ᵥ v))
    (hbnd : ∀ v : n → ℝ, dotProduct ((A * B) *ᵥ v) ((A * B) *ᵥ v) ≤ M ^ 2 * dotProduct v v)
    {b u₀ : n → ℝ} (hr₀ : b - A *ᵥ u₀ ≠ 0) :
    let r₀ := b - A *ᵥ u₀
    let z₀ := B *ᵥ r₀
    A *ᵥ z₀ ≠ 0 ∧
      ∃ (Z C : Matrix n (Fin 1) ℝ) (Γ : Matrix (Fin 1) (Fin 1) ℝ),
        IsVariablePreconGCR A b u₀ (fun _ r ↦ B *ᵥ r) Z C Γ ∧
        ‖(WithLp.toLp 2 (b - A *ᵥ Matrix.gcrEconUpdate u₀ Z C Γ r₀) :
            EuclideanSpace ℝ n)‖ ^ 2 ≤
          (1 - ν ^ 2 / M ^ 2) * ‖(WithLp.toLp 2 r₀ : EuclideanSpace ℝ n)‖ ^ 2 := by
  intro r₀ z₀
  have hr₀_pos : 0 < dotProduct r₀ r₀ := dotProduct_self_pos_of_ne_zero_gen hr₀
  have hAB : (A * B) *ᵥ r₀ = A *ᵥ z₀ := by rw [mulVec_mulVec]
  have hinner_ge : ν * dotProduct r₀ r₀ ≤ dotProduct r₀ (A *ᵥ z₀) := by rw [← hAB]; exact hcoerc r₀
  have hAz_ne : A *ᵥ z₀ ≠ 0 := fun h0 ↦ by
    rw [h0, dotProduct_zero] at hinner_ge; linarith [mul_pos hν hr₀_pos]
  have hAz_pos : 0 < dotProduct (A *ᵥ z₀) (A *ᵥ z₀) := dotProduct_self_pos_of_ne_zero_gen hAz_ne
  have hAz_le : dotProduct (A *ᵥ z₀) (A *ᵥ z₀) ≤ M ^ 2 * dotProduct r₀ r₀ := by
    rw [← hAB]; exact hbnd r₀
  have h0 : IsVariablePreconGCR A b u₀ (fun _ r ↦ B *ᵥ r)
      (0 : Matrix n (Fin 0) ℝ) (0 : Matrix n (Fin 0) ℝ) (0 : Matrix (Fin 0) (Fin 0) ℝ) :=
    isVariablePreconGCR_zero A b u₀ _
  have hrem0 : Matrix.gcrOrthogStep (0 : Matrix n (Fin 0) ℝ)
      (A *ᵥ ((fun _ r ↦ B *ᵥ r) 0 (Matrix.gcrResStep (0 : Matrix n (Fin 0) ℝ) r₀ 0))) 0 ≠ 0 := by
    simpa [z₀] using hAz_ne
  let Z₁ := preconGCRNextZ (0 : Matrix n (Fin 0) ℝ) z₀
  let C₁ := preconGCRNextC A (0 : Matrix n (Fin 0) ℝ) z₀
  let Γ₁ := preconGCRNextGamma A (0 : Matrix n (Fin 0) ℝ) (0 : Matrix (Fin 0) (Fin 0) ℝ) z₀
  have hstep : IsVariablePreconGCR A b u₀ (fun _ r ↦ B *ᵥ r) Z₁ C₁ Γ₁ := by
    simpa [Z₁, C₁, Γ₁, z₀] using IsVariablePreconGCR.step h0 hrem0
  refine ⟨hAz_ne, Z₁, C₁, Γ₁, hstep, ?_⟩
  have hrec := hstep.1.gcrStep_recursive_eq b u₀
  have hpyth := hrec.2.2.1 0 (by decide : 0 < 1)
  rw [Matrix.gcrResStep_zero] at hpyth
  rw [hrec.2.1.symm, hpyth, norm_toLp_sq_eq_dot r₀]
  set γ := ‖(WithLp.toLp 2 (A *ᵥ z₀) : EuclideanSpace ℝ n)‖
  have hγ_sq : γ ^ 2 = dotProduct (A *ᵥ z₀) (A *ᵥ z₀) := norm_toLp_sq_eq_dot (A *ᵥ z₀)
  have hα : Matrix.gcrCoeff C₁ r₀ ⟨0, by decide⟩ = γ⁻¹ * dotProduct r₀ (A *ᵥ z₀) := by
    rw [Matrix.gcrCoeff_apply]
    have hCcol : (fun p ↦ C₁ p ⟨0, by decide⟩) = γ⁻¹ • (A *ᵥ z₀) := by
      ext p
      have hj : (⟨0, by decide⟩ : Fin 1) = Fin.last 0 := rfl
      simp only [C₁, preconGCRNextC, hj, Matrix.of_apply, Fin.lastCases_last,
        Matrix.gcrOrthogStep_zero, γ]
    rw [hCcol, smul_dotProduct, smul_eq_mul, dotProduct_comm (A *ᵥ z₀) r₀]
  have hα_sq_ge : (ν ^ 2 / M ^ 2) * dotProduct r₀ r₀ ≤
      (Matrix.gcrCoeff C₁ r₀ ⟨0, by decide⟩) ^ 2 := by
    rw [hα, mul_pow, inv_pow, hγ_sq]
    have hnum : (ν * dotProduct r₀ r₀) ^ 2 ≤ (dotProduct r₀ (A *ᵥ z₀)) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by linarith [mul_pos hν hr₀_pos])).mpr hinner_ge
    calc (ν ^ 2 / M ^ 2) * dotProduct r₀ r₀
        = (ν * dotProduct r₀ r₀) ^ 2 / (M ^ 2 * dotProduct r₀ r₀) := by
            field_simp [hr₀_pos.ne', hM.ne']
      _ ≤ (dotProduct r₀ (A *ᵥ z₀)) ^ 2 / (M ^ 2 * dotProduct r₀ r₀) :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (dotProduct r₀ (A *ᵥ z₀)) ^ 2 / dotProduct (A *ᵥ z₀) (A *ᵥ z₀) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hAz_pos hAz_le
      _ = (dotProduct (A *ᵥ z₀) (A *ᵥ z₀))⁻¹ * (dotProduct r₀ (A *ᵥ z₀)) ^ 2 := by ring
  linarith

/-- **Unconditional 1-step GCR contraction for damped/undamped constant-magnetization BDF1**. -/
theorem exists_oneStep_bdf1Damped_gcr_contraction {I : Type*} [Fintype I] [DecidableEq I]
    {dt α M : ℝ} (hαdt : 0 ≤ α * dt) (hM : 0 < M) (m₀ : Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : (-L).PosSemidef)
    (hbnd : ∀ v : Fin 3 × I → ℝ,
      dotProduct (bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L *ᵥ v)
        (bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L *ᵥ v) ≤ M ^ 2 * dotProduct v v)
    {b u₀ : Fin 3 × I → ℝ}
    (hr₀ : b - bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L *ᵥ u₀ ≠ 0) :
    let A := bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L
    let r₀ := b - A *ᵥ u₀
    ∃ (Z C : Matrix (Fin 3 × I) (Fin 1) ℝ) (Γ : Matrix (Fin 1) (Fin 1) ℝ),
      IsVariablePreconGCR A b u₀ (fun _ r ↦ (1 : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) *ᵥ r) Z C Γ ∧
      ‖(WithLp.toLp 2 (b - A *ᵥ Matrix.gcrEconUpdate u₀ Z C Γ r₀) :
          EuclideanSpace ℝ (Fin 3 × I))‖ ^ 2 ≤
        (1 - 1 / M ^ 2) * ‖(WithLp.toLp 2 r₀ : EuclideanSpace ℝ (Fin 3 × I))‖ ^ 2 := by
  set A := bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L
  have h1 : A * 1 = A := Matrix.mul_one A
  obtain ⟨_, Z, C, Γ, hrun, hle⟩ := exists_oneStep_preconGCR_contraction
    (A := A) (B := 1) zero_lt_one hM
    (fun v ↦ by rw [h1, one_mul]; exact le_dotProduct_bdf1DampedMatrix_const_mulVec hαdt m₀ hL v)
    (fun v ↦ by rw [h1]; exact hbnd v) hr₀
  exact ⟨Z, C, Γ, hrun, by simpa only [one_pow] using hle⟩

/-- **Multi-step Elman GMRES / GCR convergence rate for damped/undamped constant-`m₀` BDF1**:
`1 ≤ ‖A‖` and `‖b - A x_k‖₂ ≤ √(1 - 1 / ‖A‖²) ^ k * ‖b - A x₀‖₂`. -/
theorem norm_sub_gmresIterate_bdf1Damped_const_le {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {dt α : ℝ} (hαdt : 0 ≤ α * dt) (m₀ : Fin 3 → ℝ)
    {L : Matrix I I ℝ} (hL : (-L).PosSemidef)
    (b x₀ : EuclideanSpace ℝ (Fin 3 × I)) (k : ℕ) :
    let A := bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L
    1 ≤ ‖A‖ ∧
      ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
        Real.sqrt (1 - 1 / ‖A‖ ^ 2) ^ k * ‖b - A.toEuclideanLin x₀‖ := by
  set A := bdf1DampedMatrix dt α (fun _ : I ↦ m₀) L
  have hA : IsUnit A := isUnit_bdf1DampedMatrix_const hαdt m₀ hL
  have hacc : ∀ v : EuclideanSpace ℝ (Fin 3 × I),
      1 * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_ℝ := fun v ↦ by
    have hv_norm : ‖v‖ ^ 2 = dotProduct v.ofLp v.ofLp := norm_toLp_sq_eq_dot v.ofLp
    have hinner : RCLike.re ⟪v, A.toEuclideanLin v⟫_ℝ = dotProduct v.ofLp (A *ᵥ v.ofLp) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [one_mul, hv_norm, hinner]
    exact le_dotProduct_bdf1DampedMatrix_const_mulVec hαdt m₀ hL v.ofLp
  simpa only [one_pow] using
    Matrix.le_opNorm_and_norm_sub_gmresIterate_le_of_re_inner_ge hA zero_lt_one hacc b x₀ k

private lemma norm_toEuclideanLin_le_l2 {K : Type*} [Fintype K] [DecidableEq K]
    (M : Matrix K K ℝ) (v : EuclideanSpace ℝ K) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  have h := M.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv K ℝ).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v := rfl
  rwa [heq] at h

/-- **Spectral-mode lower bound on operator norm and `ℓ²` condition number of undamped BDF1**:
for unit `m₀`, symmetric `L`, and real eigenpair `L *ᵥ w = lam • w` (`w ≠ 0`), both `‖A‖` and
`A.l2CondNumber` are bounded below by `√(1 + (dt * lam)²)`. -/
theorem sqrt_one_add_sq_le_opNorm_and_cond_bdf1Undamped_const {I : Type*} [Fintype I]
    [DecidableEq I] (dt : ℝ) {m₀ : Fin 3 → ℝ} (hm₀ : dotProduct m₀ m₀ = 1)
    {L : Matrix I I ℝ} (hL : L.IsSymm) {w : I → ℝ} {lam : ℝ}
    (hw : L *ᵥ w = lam • w) (hw0 : w ≠ 0) :
    let A := bdf1UndampedMatrix dt (fun _ : I ↦ m₀) L
    Real.sqrt (1 + (dt * lam) ^ 2) ≤ ‖A‖ ∧ Real.sqrt (1 + (dt * lam) ^ 2) ≤ A.l2CondNumber := by
  intro A
  have he1_ex : ∃ e₁ : Fin 3 → ℝ, e₁ ≠ 0 ∧ dotProduct m₀ e₁ = 0 := by
    by_cases h0 : m₀ 0 = 0
    · exact ⟨![1, 0, 0], fun h ↦ by have := congrFun h 0; norm_num at this,
        by simp [dotProduct, Fin.sum_univ_three, h0]⟩
    · exact ⟨![-m₀ 1, m₀ 0, 0], fun h ↦ by have := congrFun h 1; simp [h0] at this,
        by simp [dotProduct, Fin.sum_univ_three]; ring⟩
  obtain ⟨e₁, he₁, horth⟩ := he1_ex
  have he₁_pos : 0 < dotProduct e₁ e₁ := dotProduct_self_pos_of_ne_zero_gen he₁
  have hw_pos : 0 < dotProduct w w := dotProduct_self_pos_of_ne_zero_gen hw0
  let u_perp : Fin 3 × I → ℝ := toVecField fun i ↦ w i • e₁
  let u_par : Fin 3 × I → ℝ := toVecField fun i ↦ w i • m₀
  have hnorm_sep : ∀ e : Fin 3 → ℝ,
      dotProduct (toVecField fun i : I ↦ w i • e) (toVecField fun i : I ↦ w i • e) =
        dotProduct w w * dotProduct e e := fun e ↦ by
    rw [dotProduct_toVecField]; simp only [dotProduct, smul_eq_mul, Pi.smul_apply]
    calc ∑ i : I, ∑ c : Fin 3, w i * e c * (w i * e c)
        = ∑ i : I, (w i * w i) * ∑ c : Fin 3, e c * e c := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = (∑ i : I, w i * w i) * ∑ c : Fin 3, e c * e c := (Finset.sum_mul _ _ _).symm
  have hLap_sep : ∀ e : Fin 3 → ℝ, ∀ i : I,
      applyLaplacian L (fun j ↦ w j • e) i = (lam * w i) • e := fun e i ↦ by
    ext c; rw [applyLaplacian_apply]
    have hcol : (fun j : I ↦ (w j • e) c) = e c • w := by ext j; simp [mul_comm]
    rw [hcol, mulVec_smul, hw]; simp [mul_comm]
  have hcross_norm : dotProduct (m₀ ⨯₃ e₁) (m₀ ⨯₃ e₁) = dotProduct e₁ e₁ := by
    have hm : m₀ 0 * m₀ 0 + m₀ 1 * m₀ 1 + m₀ 2 * m₀ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hm₀
    have ho : m₀ 0 * e₁ 0 + m₀ 1 * e₁ 1 + m₀ 2 * e₁ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using horth
    simp [dotProduct, Fin.sum_univ_three, cross_apply]
    linear_combination (e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1 + e₁ 2 * e₁ 2) * hm -
      (m₀ 0 * e₁ 0 + m₀ 1 * e₁ 1 + m₀ 2 * e₁ 2) * ho
  have hcross_orth : dotProduct e₁ (m₀ ⨯₃ e₁) = 0 := by
    simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
  have hA_perp : dotProduct (A *ᵥ u_perp) (A *ᵥ u_perp) =
      (1 + (dt * lam) ^ 2) * dotProduct u_perp u_perp := by
    have hmul : A *ᵥ u_perp = toVecField (fun i ↦ w i • e₁ + (dt * lam * w i) • (m₀ ⨯₃ e₁)) := by
      rw [bdf1UndampedMatrix_mulVec_toVecField]
      congr 1; ext i c; rw [hLap_sep e₁ i, map_smul, smul_smul]; simp [mul_assoc]
    rw [hmul, dotProduct_toVecField, hnorm_sep e₁]
    have hpt : ∀ i : I, dotProduct (w i • e₁ + (dt * lam * w i) • (m₀ ⨯₃ e₁))
          (w i • e₁ + (dt * lam * w i) • (m₀ ⨯₃ e₁)) =
          (1 + (dt * lam) ^ 2) * (w i * w i * dotProduct e₁ e₁) := fun i ↦ by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
        dotProduct_smul, dotProduct_comm (m₀ ⨯₃ e₁) e₁, hcross_orth, hcross_norm]
      simp only [smul_eq_mul, mul_zero]; ring
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
  let x_perp : EuclideanSpace ℝ (Fin 3 × I) := WithLp.toLp 2 u_perp
  have hx_perp_pos : 0 < ‖x_perp‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq_eq_dot, hnorm_sep e₁]
    exact Real.sqrt_pos.mpr (mul_pos hw_pos he₁_pos)
  have hop : Real.sqrt (1 + (dt * lam) ^ 2) ≤ ‖A‖ := by
    have h1 := norm_toEuclideanLin_le_l2 A x_perp
    have hAx_sq : ‖A.toEuclideanLin x_perp‖ ^ 2 = (1 + (dt * lam) ^ 2) * ‖x_perp‖ ^ 2 := by
      change ‖(WithLp.toLp 2 (A *ᵥ u_perp) : EuclideanSpace ℝ (Fin 3 × I))‖ ^ 2 = _
      rw [norm_toLp_sq_eq_dot, norm_toLp_sq_eq_dot, hA_perp]
    have h2 : ‖A.toEuclideanLin x_perp‖ = Real.sqrt (1 + (dt * lam) ^ 2) * ‖x_perp‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (A.toEuclideanLin x_perp)), hAx_sq,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg x_perp)]
    rw [h2] at h1; exact le_of_mul_le_mul_right h1 hx_perp_pos
  have hinv_ge : 1 ≤ ‖A⁻¹‖ := by
    have hdet := A.isUnit_iff_isUnit_det.mp (isUnit_bdf1UndampedMatrix_const dt m₀ hL)
    have hA_par : A *ᵥ u_par = u_par := by
      rw [bdf1UndampedMatrix_mulVec_toVecField]
      congr 1; ext i c; rw [hLap_sep m₀ i, map_smul, cross_self, smul_zero, smul_zero, add_zero]
    have hinv_par : A⁻¹ *ᵥ u_par = u_par := by
      calc A⁻¹ *ᵥ u_par = A⁻¹ *ᵥ (A *ᵥ u_par) := by rw [hA_par]
        _ = (A⁻¹ * A) *ᵥ u_par := by rw [mulVec_mulVec]
        _ = u_par := by rw [Matrix.nonsing_inv_mul A hdet, one_mulVec]
    let x_par : EuclideanSpace ℝ (Fin 3 × I) := WithLp.toLp 2 u_par
    have hx_par_pos : 0 < ‖x_par‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq_eq_dot, hnorm_sep m₀, hm₀, mul_one]
      exact Real.sqrt_pos.mpr hw_pos
    have hbd := norm_toEuclideanLin_le_l2 A⁻¹ x_par
    have heq : A⁻¹.toEuclideanLin x_par = x_par := WithLp.ofLp_injective 2 hinv_par
    rw [heq] at hbd; exact le_of_mul_le_mul_right (by linarith) hx_par_pos
  refine ⟨hop, ?_⟩; rw [Matrix.l2CondNumber_def]
  calc Real.sqrt (1 + (dt * lam) ^ 2)
      = Real.sqrt (1 + (dt * lam) ^ 2) * 1 := (mul_one _).symm
    _ ≤ ‖A‖ * ‖A⁻¹‖ := mul_le_mul hop hinv_ge zero_le_one (norm_nonneg _)

/-- **Spatial mesh-refinement `O(|dt| / h²)` conditioning growth**: for
`-Matrix.dirichletLaplacian1D 2 h` (`h ≠ 0`) and constant unit `m₀`, both `‖A‖` and
`A.l2CondNumber` exceed `√(1 + (3 * dt / h²)²) ≥ 3 * |dt| / h²`. -/
theorem sqrt_le_opNorm_and_cond_bdf1Undamped_dirichlet2 (dt : ℝ) {h : ℝ} (hh : h ≠ 0)
    {m₀ : Fin 3 → ℝ} (hm₀ : dotProduct m₀ m₀ = 1) :
    let A := bdf1UndampedMatrix dt (fun _ : Fin 2 ↦ m₀) (-Matrix.dirichletLaplacian1D 2 h)
    0 < h ^ 2 ∧ Real.sqrt (1 + (3 * dt / h ^ 2) ^ 2) ≤ ‖A‖ ∧
      Real.sqrt (1 + (3 * dt / h ^ 2) ^ 2) ≤ A.l2CondNumber ∧
      3 * |dt| / h ^ 2 ≤ A.l2CondNumber := by
  intro A; have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hsym : (-Matrix.dirichletLaplacian1D 2 h).IsSymm :=
    (Matrix.isSymm_dirichletLaplacian1D 2 h).neg
  have hw : (-Matrix.dirichletLaplacian1D 2 h) *ᵥ (![1, -1] : Fin 2 → ℝ) =
      (-3 / h ^ 2 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.dirichletLaplacian1D_apply,
        Matrix.poissonTridiag_apply] <;> ring
  have hw0 : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num at this
  obtain ⟨hop, hcond⟩ := sqrt_one_add_sq_le_opNorm_and_cond_bdf1Undamped_const dt hm₀ hsym hw hw0
  have hrew : (dt * (-3 / h ^ 2)) ^ 2 = (3 * dt / h ^ 2) ^ 2 := by ring
  rw [hrew] at hop hcond
  have hlin : 3 * |dt| / h ^ 2 ≤ Real.sqrt (1 + (3 * dt / h ^ 2) ^ 2) := by
    rw [← Real.sqrt_sq (div_nonneg (by positivity) hh2.le)]
    apply Real.sqrt_le_sqrt
    have hsq : (3 * |dt| / h ^ 2) ^ 2 = (3 * dt / h ^ 2) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
    linarith
  exact ⟨hh2, hop, hcond, hlin.trans hcond⟩

/-- **Temporal refinement compression**:
shrinking `dt → 0` on a fixed spatial mesh compresses `bdf1UndampedMatrix dt m L` linearly toward
`1` in operator norm. -/
theorem opNorm_sub_one_bdf1UndampedMatrix_le {I : Type*} [Fintype I] [DecidableEq I]
    (dt : ℝ) (m : I → Fin 3 → ℝ) (L : Matrix I I ℝ) :
    ‖bdf1UndampedMatrix dt m L - 1‖ = |dt| * ‖discreteCrossMatrix m * blockLaplacian L‖ ∧
      ‖bdf1UndampedMatrix dt m L‖ ≤ 1 + |dt| * ‖discreteCrossMatrix m * blockLaplacian L‖ := by
  have hsub : bdf1UndampedMatrix dt m L - 1 = dt • (discreteCrossMatrix m * blockLaplacian L) := by
    rw [bdf1UndampedMatrix_def, add_sub_cancel_left]
  have h1 : ‖bdf1UndampedMatrix dt m L - 1‖ =
      |dt| * ‖discreteCrossMatrix m * blockLaplacian L‖ := by rw [hsub, norm_smul, Real.norm_eq_abs]
  have hone : ‖(1 : Matrix (Fin 3 × I) (Fin 3 × I) ℝ)‖ ≤ 1 := by
    change ‖(1 : Matrix (Fin 3 × I) (Fin 3 × I) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hid : (1 : Matrix (Fin 3 × I) (Fin 3 × I) ℝ).toEuclideanLin v = v :=
      WithLp.ofLp_injective 2 (one_mulVec v.ofLp)
    change ‖(1 : Matrix (Fin 3 × I) (Fin 3 × I) ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖; rw [hid, one_mul]
  refine ⟨h1, ?_⟩
  calc ‖bdf1UndampedMatrix dt m L‖
      = ‖(1 : Matrix (Fin 3 × I) (Fin 3 × I) ℝ) + (bdf1UndampedMatrix dt m L - 1)‖ := by
          rw [add_sub_cancel]
    _ ≤ ‖(1 : Matrix (Fin 3 × I) (Fin 3 × I) ℝ)‖ + ‖bdf1UndampedMatrix dt m L - 1‖ :=
          norm_add_le _ _
    _ ≤ 1 + |dt| * ‖discreteCrossMatrix m * blockLaplacian L‖ := by linarith

end ConvergenceAndConditioning

/-! ### 5. End-to-End Concrete Execution Witnesses (`InitialConditions` → `BDF1` → `AMG` → `GCR`) -/

section EndToEndWitnesses

private def pairAggFin4 : Fin 2 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {2, 3}

private lemma isAggregatePartition_pairAggFin4 : Matrix.IsAggregatePartition pairAggFin4 := by
  rw [Matrix.isAggregatePartition_iff, Matrix.isAggregateFamily_iff]
  refine ⟨fun j₁ j₂ hne ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide
  · fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩

private def fullAggFin2 : Fin 1 → Finset (Fin 2) | ⟨0, _⟩ => {0, 1}
private def singleAggFin2 : Fin 1 → Finset (Fin 2) | ⟨0, _⟩ => {0}

private lemma isUnit_of_pos_quad {K : Type*} [Fintype K] [DecidableEq K] {M : Matrix K K ℝ}
    {c : ℝ} (hc : 0 < c) (hq : ∀ v : K → ℝ, dotProduct v (M *ᵥ v) = c * dotProduct v v) :
    IsUnit M := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  have hsub : M *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have h0 := hq (x - y); rw [hsub, dotProduct_zero] at h0
  by_contra hne
  linarith [mul_pos hc (dotProduct_self_pos_of_ne_zero_gen (sub_ne_zero.mpr hne))]

/-- **End-to-end AMG coarsening witness (`InitialConditions` → `BDF1Scheme` → `Aggregation`)**:
for `m i = initTrivial1D i` on `Fin 4` with `-Matrix.neumannLaplacian1D 4` and `dt ≠ 0`, pairwise
spatial aggregation induces a partition of `Fin 3 × Fin 4` into `Fin 3 × Fin 2` whose Galerkin
coarse matrix is **non-symmetric**, `2`-coercive, and **invertible** (`IsUnit`). -/
theorem exists_bdf1CoarseMatrix_neumann4_not_symm_and_isUnit {dt : ℝ} (hdt : dt ≠ 0) :
    let m : Fin 4 → Fin 3 → ℝ := fun i ↦ initTrivial1D (i : ℝ)
    let A := bdf1UndampedMatrix dt m (-Matrix.neumannLaplacian1D 4)
    ∃ G_sp : Fin 2 → Finset (Fin 4),
      let G := blockAggregates G_sp
      Matrix.IsAggregatePartition G ∧ bdf1CoarseMatrix G A ≠ (bdf1CoarseMatrix G A)ᵀ ∧
        IsUnit (bdf1CoarseMatrix G A) ∧
        ∀ u : Fin 3 × Fin 2 → ℝ, 2 * dotProduct u u ≤ dotProduct u (bdf1CoarseMatrix G A *ᵥ u) := by
  intro m A; refine ⟨pairAggFin4, ?_⟩; dsimp only; set G := blockAggregates pairAggFin4
  have hm_eq : m = fun _ : Fin 4 ↦ ![0, 0, 1] := by ext i c; simp [m]
  have hpart := isAggregatePartition_blockAggregates isAggregatePartition_pairAggFin4
  have hfam := ((Matrix.isAggregatePartition_iff G).mp hpart).1
  have hcard : ∀ p : Fin 3 × Fin 2, 2 ≤ (G p).card := fun ⟨_, j⟩ ↦ by
    rw [card_blockAggregates]; dsimp only; fin_cases j <;> decide
  have hne : ∀ p : Fin 3 × Fin 2, (G p).Nonempty := fun p ↦
    Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hcard p))
  have hsymL : (-Matrix.neumannLaplacian1D 4).IsSymm := (Matrix.isSymm_neumannLaplacian1D 4).neg
  have hnotSymm : bdf1CoarseMatrix G A ≠ (bdf1CoarseMatrix G A)ᵀ := by
    intro hsym
    have hentry := congrFun (congrFun hsym (0, (0 : Fin 2))) (1, (0 : Fin 2))
    rw [Matrix.transpose_apply, bdf1CoarseMatrix_apply, bdf1CoarseMatrix_apply] at hentry
    dsimp only [G] at hentry
    rw [sum_blockAggregates, sum_blockAggregates] at hentry
    simp_rw [sum_blockAggregates] at hentry
    dsimp only [pairAggFin4] at hentry
    simp [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), A, hm_eq] at hentry
    exact hdt (by linarith)
  have hA_eq :
      A = bdf1UndampedMatrix dt (fun _ : Fin 4 ↦ ![0, 0, 1]) (-Matrix.neumannLaplacian1D 4) := by
    rw [← hm_eq]
  exact ⟨hpart, hnotSymm,
    by rw [hA_eq]; exact isUnit_bdf1CoarseMatrix_undamped_const hfam hne dt ![0, 0, 1] hsymL,
    fun u ↦ by rw [hA_eq]; simpa using
      coercive_bdf1CoarseMatrix_undamped_const hfam hcard dt ![0, 0, 1] hsymL u⟩

/-- **Spatially varying magnetization coarsening witness (`nonconstUnitMag2` + Dirichlet)**:
coarsening `bdf1UndampedMatrix 1 nonconstUnitMag2 (-Matrix.dirichletLaplacian1D 2 1)` onto
`Fin 3 × Fin 1` yields a `3 × 3` Galerkin coarse matrix that is non-symmetric and invertible. -/
theorem exists_bdf1CoarseMatrix_nonconst_dirichlet2_not_symm_and_isUnit :
    let A := bdf1UndampedMatrix 1 nonconstUnitMag2 (-Matrix.dirichletLaplacian1D 2 1)
    ∃ G_sp : Fin 1 → Finset (Fin 2),
      let G := blockAggregates G_sp
      Matrix.IsAggregatePartition G ∧ bdf1CoarseMatrix G A ≠ (bdf1CoarseMatrix G A)ᵀ ∧
        IsUnit (bdf1CoarseMatrix G A) := by
  intro A; refine ⟨fullAggFin2, ?_⟩; dsimp only; set G := blockAggregates fullAggFin2
  have hpart_sp : Matrix.IsAggregatePartition fullAggFin2 := by
    rw [Matrix.isAggregatePartition_iff, Matrix.isAggregateFamily_iff]
    exact ⟨fun j₁ j₂ hne ↦ by fin_cases j₁; fin_cases j₂; exact absurd rfl hne,
      fun i ↦ ⟨0, by fin_cases i <;> decide⟩⟩
  have hnotSymm : bdf1CoarseMatrix G A ≠ (bdf1CoarseMatrix G A)ᵀ := by
    intro hsym
    have hentry := congrFun (congrFun hsym (0, (0 : Fin 1))) (1, (0 : Fin 1))
    rw [Matrix.transpose_apply, bdf1CoarseMatrix_apply, bdf1CoarseMatrix_apply] at hentry
    dsimp only [G] at hentry; rw [sum_blockAggregates, sum_blockAggregates] at hentry
    simp_rw [sum_blockAggregates] at hentry; dsimp only [fullAggFin2] at hentry
    simp [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), A, Matrix.poissonTridiag_apply] at hentry
    linarith
  refine ⟨isAggregatePartition_blockAggregates hpart_sp, hnotSymm,
    isUnit_of_pos_quad (c := 2) two_pos fun v ↦ ?_⟩
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one,
    bdf1CoarseMatrix_apply, G, sum_blockAggregates]
  dsimp only [fullAggFin2]
  simp [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), A, Matrix.poissonTridiag_apply]
  ring

/-- **Unaggregated-node coarsening witness (`nonconstUnitMag2` + Neumann, Section 3.1.1)**:
leaving spatial node `1 : Fin 2` unaggregated produces zero prolongation rows on `(c, 1)` and a
non-symmetric invertible Galerkin coarse matrix. -/
theorem exists_bdf1CoarseMatrix_nonconst_neumann2_unagg :
    let A := bdf1UndampedMatrix 1 nonconstUnitMag2 (-Matrix.neumannLaplacian1D 2)
    ∃ G_sp : Fin 1 → Finset (Fin 2),
      let G := blockAggregates G_sp
      Matrix.IsAggregateFamily G ∧ ¬ Matrix.IsAggregatePartition G ∧
        (∀ (c : Fin 3) (u : Fin 3 × Fin 1 → ℝ),
          ((Matrix.aggProlongation G : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 1) ℝ) *ᵥ u) (c, 1) =
            0) ∧
        bdf1CoarseMatrix G A ≠ (bdf1CoarseMatrix G A)ᵀ ∧ IsUnit (bdf1CoarseMatrix G A) := by
  intro A; refine ⟨singleAggFin2, ?_⟩; dsimp only; set G := blockAggregates singleAggFin2
  have hfam_sp : Matrix.IsAggregateFamily singleAggFin2 := by
    rw [Matrix.isAggregateFamily_iff]
    intro j₁ j₂ hne; fin_cases j₁; fin_cases j₂; exact absurd rfl hne
  have hfam := isAggregateFamily_blockAggregates hfam_sp
  have hnotpart : ¬ Matrix.IsAggregatePartition G := by
    rw [Matrix.isAggregatePartition_iff]; rintro ⟨_, hcov⟩
    rcases hcov (0, 1) with ⟨⟨_, j⟩, hmem⟩; rw [mem_blockAggregates] at hmem
    have hj := hmem.2; dsimp only at hj; fin_cases j; exact absurd hj (by decide)
  have hzero_row : ∀ (c : Fin 3) (u : Fin 3 × Fin 1 → ℝ),
      ((Matrix.aggProlongation G : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 1) ℝ) *ᵥ u) (c, 1) = 0 := by
    intro c u; refine hfam.aggProlongation_mulVec_of_forall_notMem u fun ⟨_, j⟩ hmem ↦ ?_
    rw [mem_blockAggregates] at hmem
    have hj := hmem.2; dsimp only at hj; fin_cases j; exact absurd hj (by decide)
  have hnotSymm : bdf1CoarseMatrix G A ≠ (bdf1CoarseMatrix G A)ᵀ := by
    intro hsym
    have hentry := congrFun (congrFun hsym (0, (0 : Fin 1))) (1, (0 : Fin 1))
    rw [Matrix.transpose_apply, bdf1CoarseMatrix_apply, bdf1CoarseMatrix_apply] at hentry
    dsimp only [G] at hentry; rw [sum_blockAggregates, sum_blockAggregates] at hentry
    simp_rw [sum_blockAggregates] at hentry; dsimp only [singleAggFin2] at hentry
    simp [A] at hentry
    linarith
  refine ⟨hfam, hnotpart, hzero_row, hnotSymm, isUnit_of_pos_quad (c := 1) zero_lt_one fun v ↦ ?_⟩
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one,
    bdf1CoarseMatrix_apply, G, sum_blockAggregates]
  dsimp only [singleAggFin2]; simp [A]; ring

private def altFin2 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1

private noncomputable def witB0 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ := Matrix.of fun p q ↦
  if p = q then (if p.1 = 0 then 1 / 8 else 1)
  else if p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2 then -11 / 8 else 0

private noncomputable def witB1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.diagonal fun p ↦ if p.1 = 0 then 10 / 17 else if p.1 = 1 then 10 / 119 else 1

private def witZ : Matrix (Fin 3 × Fin 2) (Fin 2) ℝ := Matrix.of fun p j ↦
  if j = 0 then (if p.1 = 0 then altFin2 p.2 else 0)
  else (if p.1 = 0 ∨ p.1 = 1 then altFin2 p.2 else 0)

private noncomputable def witC : Matrix (Fin 3 × Fin 2) (Fin 2) ℝ := Matrix.of fun p j ↦
  if j = 0 then
    (if p.1 = 0 then (7 / 10 : ℝ) * altFin2 p.2
     else if p.1 = 1 then (-1 / 10 : ℝ) * altFin2 p.2 else 0)
  else
    (if p.1 = 0 then (1 / 10 : ℝ) * altFin2 p.2
     else if p.1 = 1 then (7 / 10 : ℝ) * altFin2 p.2 else 0)

private def witGamma : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≤ j then 10 else 0

private lemma isUnit_witB0 : IsUnit witB0 := by
  let B₀_inv : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ := Matrix.of fun p q ↦
    if p = q then (if p.1 = 0 then 8 else 1)
    else if p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2 then 11 else 0
  refine isUnit_iff_exists_inv.mpr ⟨B₀_inv, ?_⟩
  ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
  fin_cases c₁ <;> fin_cases i₁ <;> fin_cases c₂ <;> fin_cases i₂ <;>
    norm_num [witB0, B₀_inv, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two]

private lemma isUnit_witB1 : IsUnit witB1 := by
  let B₁_inv : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ := Matrix.diagonal fun p ↦
    if p.1 = 0 then 17 / 10 else if p.1 = 1 then 119 / 10 else 1
  refine isUnit_iff_exists_inv.mpr ⟨B₁_inv, ?_⟩
  rw [witB1, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext ⟨c, _⟩; fin_cases c <;> norm_num

private lemma isGCRFactorization_wit :
    (bdf1DampedMatrix (1 / 2) 6 (fun _ : Fin 2 ↦ ![0, 0, 1])
      (-Matrix.neumannLaplacian1D 2)).IsGCRFactorization witZ witC witGamma := by
  refine Matrix.IsGCRFactorization.of_cols ?_ ?_ ?_ ?_
  · ext j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;>
      norm_num [witC, altFin2, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_two]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [witGamma]
  · intro j; fin_cases j <;> norm_num [witGamma]
  · intro j; ext ⟨c, i⟩
    fin_cases j <;> fin_cases c <;> fin_cases i <;>
      norm_num [bdf1DampedMatrix_def, witZ, witC, witGamma, altFin2, mulVec, dotProduct,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        discreteCrossMatrix_apply, blockLaplacian_apply, TauCeti.crossProductMatrix_apply,
        Matrix.neumannLaplacian1D_apply]

private lemma ne_zero_of_fullLLG_sol {I : Type*} [Fintype I] [DecidableEq I]
    {dt α ε : ℝ} {m f u : I → Fin 3 → ℝ} {L : Matrix I I ℝ}
    (hsol : bdf1FullLLGMatrix dt α ε m L *ᵥ toVecField u = bdf1FullLLGRhs dt α m f)
    {i : I} (hm : dotProduct (m i) (m i) = 1) : u i ≠ 0 := by
  intro h0
  have hge := bdf1FullLLG_dotProduct_self_eq dt α ε m f u L hsol i
  rw [h0, dotProduct_zero, zero_sub, neg_dotProduct, dotProduct_neg, neg_neg, hm] at hge
  linarith

/-- **End-to-end 2-step variable-preconditioned GCR execution on damped BDF1 LLG (`Fin 2`)**:
starting from `m i = initTrivial1D i` (`u₀ = m`) and `f = ![![2, 4, 0], ![-2, -4, 0]]` on
`-Matrix.neumannLaplacian1D 2` (`dt = 1 / 2`, `α = 6`), distinct invertible preconditioners
`B₀ ≠ B₁` yield a `2`-step variable-preconditioned GCR run with `Γ 0 1 = 10 ≠ 0`, strict step-`1`
residual drop, exact step-`2` solution recovery, and unit-sphere normalized output on `S²`. -/
theorem exists_endToEnd_bdf1_variablePreconGCR_neumann2 :
    let m : Fin 2 → Fin 3 → ℝ := fun i ↦ initTrivial1D (i : ℝ)
    let f : Fin 2 → Fin 3 → ℝ := ![![2, 4, 0], ![-2, -4, 0]]
    let L : Matrix (Fin 2) (Fin 2) ℝ := -Matrix.neumannLaplacian1D 2
    let A := bdf1FullLLGMatrix (1 / 2) 6 1 m L
    let b := bdf1FullLLGRhs (1 / 2) 6 m f
    ∃ (B₀ B₁ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ)
      (Z C : Matrix (Fin 3 × Fin 2) (Fin 2) ℝ) (Γ : Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ Aᵀ ∧ B₀ ≠ B₁ ∧ IsUnit B₀ ∧ IsUnit B₁ ∧ Γ 0 1 ≠ 0 ∧
      IsVariablePreconGCR A b (toVecField m)
        (fun k r ↦ if k = 0 then B₀ *ᵥ r else B₁ *ᵥ r) Z C Γ ∧
      ‖(WithLp.toLp 2 (Matrix.gcrResStep C (b - A *ᵥ toVecField m) 1) :
          EuclideanSpace ℝ (Fin 3 × Fin 2))‖ <
        ‖(WithLp.toLp 2 (b - A *ᵥ toVecField m) : EuclideanSpace ℝ (Fin 3 × Fin 2))‖ ∧
      b - A *ᵥ toVecField (bdf1PreconGCRSolve (1 / 2) 6 1 m f m L Z C Γ) = 0 ∧
      (∀ i : Fin 2,
        dotProduct (normalizeVec (bdf1PreconGCRSolve (1 / 2) 6 1 m f m L Z C Γ i))
          (normalizeVec (bdf1PreconGCRSolve (1 / 2) 6 1 m f m L Z C Γ i)) = 1) := by
  intro m f L A b
  have hm_eq : m = fun _ : Fin 2 ↦ ![0, 0, 1] := by ext i c; simp [m]
  have hA_eval : A = bdf1DampedMatrix (1 / 2) 6 (fun _ : Fin 2 ↦ ![0, 0, 1]) L := by simp [A, hm_eq]
  have hAns : A ≠ Aᵀ := by
    intro hsym
    have hentry := congrFun (congrFun hsym (0, (0 : Fin 2))) (1, (0 : Fin 2))
    simp only [hA_eval, bdf1DampedMatrix_def, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two, discreteCrossMatrix_apply, blockLaplacian_apply,
      TauCeti.crossProductMatrix_apply, L, Matrix.neg_apply,
      Matrix.neumannLaplacian1D_apply] at hentry
    norm_num at hentry
  have hBne : witB0 ≠ witB1 := fun heq ↦ by
    have h00 := congrFun (congrFun heq (0, 0)) (0, 0); norm_num [witB0, witB1] at h00
  have hΓ01 : witGamma 0 1 ≠ 0 := by norm_num [witGamma]
  have hfact : A.IsGCRFactorization witZ witC witGamma := hA_eval ▸ isGCRFactorization_wit
  have hr₀_eq : b - A *ᵥ toVecField m =
      fun p ↦ if p.1 = 0 then 8 * altFin2 p.2 else if p.1 = 1 then 11 * altFin2 p.2 else 0 := by
    rw [hA_eval, bdf1DampedMatrix_mulVec_toVecField]
    ext ⟨c, i⟩; fin_cases c <;> fin_cases i <;>
      simp [b, bdf1FullLLGRhs_def, hm_eq, f, altFin2, L, applyLaplacian_apply, mulVec, dotProduct,
        Fin.sum_univ_two, cross_apply, Matrix.neumannLaplacian1D_apply] <;> norm_num
  have hrun : IsVariablePreconGCR A b (toVecField m)
      (fun k r ↦ if k = 0 then witB0 *ᵥ r else witB1 *ᵥ r) witZ witC witGamma := by
    refine ⟨hfact, fun j ↦ ?_⟩
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, Matrix.gcrResStep_zero, hr₀_eq]
      ext ⟨c, i⟩; fin_cases c <;> fin_cases i <;>
        norm_num [witZ, witB0, altFin2, mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_three, Fin.sum_univ_two]
    · simp only [Fin.mk_one, Nat.one_ne_zero, ↓reduceIte]
      rw [Matrix.gcrResStep_succ_of_lt witC _ (by decide : 0 < 2), Matrix.gcrResStep_zero, hr₀_eq]
      ext ⟨c, i⟩; fin_cases c <;> fin_cases i <;>
        norm_num [witZ, witB1, witC, altFin2, mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_three, Fin.sum_univ_two]
  have hcoeff : Matrix.gcrCoeff witC (b - A *ᵥ toVecField m) =
      fun j ↦ if j = 0 then 9 else 17 := by
    ext j; rw [Matrix.gcrCoeff_apply, hr₀_eq]
    fin_cases j <;>
      norm_num [witC, altFin2, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fin.sum_univ_two]
  have hdrop1 :
      ‖(WithLp.toLp 2 (Matrix.gcrResStep witC (b - A *ᵥ toVecField m) 1) :
          EuclideanSpace ℝ (Fin 3 × Fin 2))‖ <
        ‖(WithLp.toLp 2 (b - A *ᵥ toVecField m) : EuclideanSpace ℝ (Fin 3 × Fin 2))‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      (hfact.gcrStep_recursive_eq b (toVecField m)).2.2.1 0 (by decide : 0 < 2),
      Matrix.gcrResStep_zero, hcoeff]
    norm_num
  have hexact :
      b - A *ᵥ toVecField (bdf1PreconGCRSolve (1 / 2) 6 1 m f m L witZ witC witGamma) = 0 := by
    rw [(bdf1PreconGCRSolve_residual_eq (m := m) (f := f) (u₀ := m) hfact).1]
    change Matrix.gcrResidual witC (b - A *ᵥ toVecField m) = 0
    rw [Matrix.gcrResidual_def, hcoeff, hr₀_eq]
    ext ⟨c, i⟩; fin_cases c <;> fin_cases i <;>
      norm_num [witC, altFin2, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨witB0, witB1, witZ, witC, witGamma, hAns, hBne, isUnit_witB0, isUnit_witB1, hΓ01, hrun,
    hdrop1, hexact, fun i ↦ dotProduct_self_normalizeVec
      (ne_zero_of_fullLLG_sol (sub_eq_zero.mp hexact).symm (dotProduct_self_initTrivial1D (i : ℝ)))⟩

/-- **Counterexample for Algorithm 1 Step 13 without `u₀ +`**:
warm-starting at `u₀ = toVecField (fun i ↦ initTrivial1D i)` on `Fin 2`, `Matrix.gcrEconUpdate`
satisfies `b - A u_m = gcrResidual C r₀`, whereas `Z (Γ⁻¹ a)` violates it. -/
theorem bdf1EconUpdate_omitted_init_ne_residual_neumann2 :
    let m : Fin 2 → Fin 3 → ℝ := fun i ↦ initTrivial1D (i : ℝ)
    let f : Fin 2 → Fin 3 → ℝ := ![![2, 4, 0], ![-2, -4, 0]]
    let L : Matrix (Fin 2) (Fin 2) ℝ := -Matrix.neumannLaplacian1D 2
    let A := bdf1FullLLGMatrix (1 / 2) 6 1 m L
    let b := bdf1FullLLGRhs (1 / 2) 6 m f
    let u₀ := toVecField m
    let r₀ := b - A *ᵥ u₀
    ∃ (Z C : Matrix (Fin 3 × Fin 2) (Fin 2) ℝ) (Γ : Matrix (Fin 2) (Fin 2) ℝ),
      A.IsGCRFactorization Z C Γ ∧
      b - A *ᵥ Matrix.gcrEconUpdate u₀ Z C Γ r₀ = Matrix.gcrResidual C r₀ ∧
      b - A *ᵥ (Z *ᵥ (Γ⁻¹ *ᵥ Matrix.gcrCoeff C r₀)) ≠ Matrix.gcrResidual C r₀ := by
  intro m f L A b u₀ r₀
  obtain ⟨_, _, Z, C, Γ, _, _, _, _, _, hrun, _, _, _⟩ :=
    exists_endToEnd_bdf1_variablePreconGCR_neumann2
  have hfact : A.IsGCRFactorization Z C Γ := hrun.1
  refine ⟨Z, C, Γ, hfact, hfact.residual_gcrEconUpdate_eq b u₀,
    mt (bdf1EconUpdate_omitted_init_residual_eq hfact b u₀).2.mp ?_⟩
  intro hAu0
  have hm_eq : m = fun _ : Fin 2 ↦ ![0, 0, 1] := by ext i c; simp [m]
  have h20 : (A *ᵥ u₀) (2, 0) = 1 := by
    have hA_eval : A = bdf1DampedMatrix (1 / 2) 6 m L := by simp [A]
    rw [hA_eval, bdf1DampedMatrix_mulVec_toVecField]
    simp [hm_eq, L, applyLaplacian_apply, mulVec, dotProduct, Fin.sum_univ_two,
      cross_apply, Matrix.neumannLaplacian1D_apply]
  have h0 : (A *ᵥ u₀) (2, 0) = 0 := congrFun hAu0 (2, 0)
  linarith

end EndToEndWitnesses

end Papers.arxiv_2608_09102
