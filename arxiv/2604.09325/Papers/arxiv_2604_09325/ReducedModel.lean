module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elise Bonnet-Weill, Virginie Ehrlacher,
   and Luca Nenna, "A reduced-order model for parametrized Optimal Transport problems",
   arXiv:2604.09325v1, https://arxiv.org/abs/2604.09325v1. Original paper copyright (c) 2026
   Elise Bonnet-Weill, Virginie Ehrlacher, Luca Nenna, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09325.BasisLinearAlgebra
public import Papers.arxiv_2604_09325.HighFidelity

import PaperLib.Optimization.Conic.FinitelyGenerated

/-!
# Reduced-Order and Semi-Reduced Linear Programs for Parametrized Optimal Transport

Formalization of Sections 3.1 and 3.2 of Elise Bonnet-Weill, Virginie Ehrlacher, and Luca Nenna,
*A reduced-order model for parametrized Optimal Transport problems* (`arXiv:2604.09325v1`):
finitely generated primal reduced cones, dual reduced subspaces with constant-vector augmentation,
primal-then-dual and dual-then-primal semi-reduced linear programs, the fully reduced primal and
dual linear programs, commutation of primal and dual reductions, strong duality, and a concrete
counterexample to the literal infimum written in the reduced dual equation.

## Main declarations (in `namespace Papers.arxiv_2604_09325`)

- **Reduced primal cone, dual subspaces, and standard-form data**:
  `primalReducedCone`, `isClosed_primalReducedCone`,
  `dualSubspaceU`, `dualSubspaceV`,
  `dualBasisWithOnes`, `reducedDualBlock`,
  `reducedCost`, `reducedSource`,
  `reducedTarget`, `reducedMarginals`,
  `reducedConstraintMatrix`,
  `reducedMarginals_eq_transpose_mulVec`,
  `reducedConstraintMatrix_eq_fromBlocks`.
- **Primal-then-dual semi-reduced model**:
  `IsSemiPrimalConeFeasible`, `semiPrimalConeVal`,
  `IsSemiPrimalFeasible`, `IsSemiPrimalOptimal`,
  `semiPrimalVal`, `semiPrimalConeVal_eq_semiPrimalVal`,
  `hfPrimalVal_le_semiPrimalVal`,
  `IsSemiPrimalDualFeasible`, `IsSemiPrimalDualOptimal`,
  `semiPrimalDualVal`, `semiPrimal_weak_duality`,
  `semiPrimalVal_eq_semiPrimalDualVal`.
- **Dual-then-primal semi-reduced model**:
  `IsSemiDualSubspaceFeasible`, `semiDualSubspaceVal`,
  `IsSemiDualFeasible`, `IsSemiDualOptimal`,
  `semiDualVal`, `semiDualSubspaceVal_eq_semiDualVal`,
  `IsSemiDualPrimalFeasible`, `IsSemiDualPrimalOptimal`,
  `semiDualPrimalVal`, `semiDual_weak_duality`,
  `semiDualPrimalVal_eq_semiDualVal`.
- **Fully reduced model, commutation, strong duality, and reduced-dual infimum counterexample**:
  `IsReducedPrimalConeFeasible`, `IsReducedPrimalConeOptimal`,
  `reducedPrimalConeVal`, `IsReducedDualSubspaceFeasible`,
  `reducedDualSubspaceVal`, `IsReducedPrimalFeasible`,
  `IsReducedPrimalOptimal`, `reducedPrimalVal`,
  `IsReducedDualFeasible`, `IsReducedDualOptimal`,
  `reducedDualVal`, `reducedPrimalConeVal_eq_reducedPrimalVal`,
  `reducedDualSubspaceVal_eq_reducedDualVal`,
  `isReducedPrimalOptimal_of_isReducedPrimalConeOptimal`,
  `isReducedPrimalConeFeasible_iff_mem_and_isSemiDualPrimalFeasible`,
  `isReducedDualSubspaceFeasible_iff_mem_and_isSemiPrimalDualFeasible`,
  `reduced_weak_duality`,
  `exists_isReducedDualOptimal_of_isReducedPrimalOptimal`,
  `reducedPrimalVal_eq_reducedDualVal_of_exists_optimal`,
  `literalEqRDInfVal`, `erratum_eq_RD_inf_counterexample`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2604.09325v1`):
- `\label{eq: reduced solutions}`, and dual reduced spaces (Section 3.1):
  `primalReducedCone`, `isClosed_primalReducedCone`,
  `dualSubspaceU`, `dualSubspaceV`,
  `dualBasisWithOnes`.
- `\label{eq: S}` and standard-form reduced LP matrices/vectors (Section 3.2):
  `reducedDualBlock`, `reducedCost`,
  `reducedSource`, `reducedTarget`,
  `reducedMarginals`, `reducedConstraintMatrix`.
- `\label{eq: RPP1}`, `\label{eq: RPD}`:
  `IsSemiPrimalConeFeasible`, `semiPrimalConeVal`,
  `IsSemiPrimalFeasible`, `IsSemiPrimalOptimal`,
  `semiPrimalVal`, `semiPrimalConeVal_eq_semiPrimalVal`,
  `hfPrimalVal_le_semiPrimalVal`,
  `IsSemiPrimalDualFeasible`, `IsSemiPrimalDualOptimal`,
  `semiPrimalDualVal`, `semiPrimalVal_eq_semiPrimalDualVal`.
- `\label{eq: RDD1}`, `\label{eq: RDP}`:
  `IsSemiDualSubspaceFeasible`, `semiDualSubspaceVal`,
  `IsSemiDualFeasible`, `IsSemiDualOptimal`,
  `semiDualVal`, `semiDualSubspaceVal_eq_semiDualVal`,
  `IsSemiDualPrimalFeasible`, `IsSemiDualPrimalOptimal`,
  `semiDualPrimalVal`, `semiDualPrimalVal_eq_semiDualVal`.
- `\label{eq: RD1}`, `\label{eq: RP2}`:
  `IsReducedPrimalConeFeasible`, `IsReducedPrimalConeOptimal`,
  `reducedPrimalConeVal`, `IsReducedDualSubspaceFeasible`,
  `reducedDualSubspaceVal`, `IsReducedPrimalFeasible`,
  `IsReducedPrimalOptimal`, `reducedPrimalVal`,
  `IsReducedDualFeasible`, `IsReducedDualOptimal`,
  `reducedDualVal`, `reducedPrimalConeVal_eq_reducedPrimalVal`,
  `reducedDualSubspaceVal_eq_reducedDualVal`,
  `isReducedPrimalConeFeasible_iff_mem_and_isSemiDualPrimalFeasible`,
  `isReducedDualSubspaceFeasible_iff_mem_and_isSemiPrimalDualFeasible`,
  `reducedPrimalVal_eq_reducedDualVal_of_exists_optimal`.

## Formalization Notes

1. Equation `\label{eq: RD}` (Section 3.2 of `arXiv:2604.09325v1`): the boxed display writes
   `J_R(\alpha) := \inf` instead of `\sup` (whereas `\label{eq: RD1}` defines the same dual value
   `J_R(\alpha)` with `\sup`). Whenever the dual reduced spaces include the constant vector
   `\mathbb{1}`, shifting along `-t \mathbb{1}` as `t \to +\infty` drives the dual objective to
   `-\infty`, so the objective image is unbounded below and its infimum disagrees with the optimal
   primal value (`erratum_eq_RD_inf_counterexample`), while the supremum
   `reducedDualVal` satisfies strong duality.
2. Minor typographical notes in Section 3.2 of `arXiv:2604.09325v1`: `\label{eq: RDD}` omits the
   hats on `\widehat{\mathbf{U}}^T` and `\widehat{\mathbf{V}}^T`, and `\label{eq: RP2}` writes
   `\mathcal{W}+` for `\mathcal{W}_+` with a trailing newline inside its `\label` key.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2604_09325

open ProbabilityTheory (IsProbDist isProbDist_iff)

section SumElimLPHelpers
variable {m₁ m₂ n : Type*}

private lemma sumElim_comp_inl_inr (y : m₁ ⊕ m₂ → ℝ) :
    Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by ext s; cases s <;> rfl

variable [Fintype m₁] [Fintype m₂]

private lemma sumElim_dotProduct_sumElim (b₁ : m₁ → ℝ) (b₂ : m₂ → ℝ) (u : m₁ → ℝ) (v : m₂ → ℝ) :
    Sum.elim b₁ b₂ ⬝ᵥ Sum.elim u v = u ⬝ᵥ b₁ + v ⬝ᵥ b₂ := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma isDualOptimal_sumElim_iff {A : Matrix (m₁ ⊕ m₂) n ℝ} {b₁ : m₁ → ℝ} {b₂ : m₂ → ℝ}
    {c : n → ℝ} {u : m₁ → ℝ} {v : m₂ → ℝ} :
    LinearProgramming.IsDualOptimal A (Sum.elim b₁ b₂) c (Sum.elim u v) ↔
      LinearProgramming.IsDualFeasible A c (Sum.elim u v) ∧
        ∀ u' v', LinearProgramming.IsDualFeasible A c (Sum.elim u' v') →
          u' ⬝ᵥ b₁ + v' ⬝ᵥ b₂ ≤ u ⬝ᵥ b₁ + v ⬝ᵥ b₂ := by
  rw [LinearProgramming.isDualOptimal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u' v' h' ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa only [sumElim_dotProduct_sumElim] using h (Sum.elim u' v') h'
  · have hy' : LinearProgramming.IsDualFeasible A c (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) := by
      rwa [sumElim_comp_inl_inr]
    have hle := h (y ∘ Sum.inl) (y ∘ Sum.inr) hy'
    rwa [← sumElim_dotProduct_sumElim, ← sumElim_dotProduct_sumElim, sumElim_comp_inl_inr] at hle

private lemma dualObj_sumElim_image_eq (A : Matrix (m₁ ⊕ m₂) n ℝ) (b₁ : m₁ → ℝ) (b₂ : m₂ → ℝ)
    (c : n → ℝ) :
    ((fun uv : (m₁ → ℝ) × (m₂ → ℝ) ↦ uv.1 ⬝ᵥ b₁ + uv.2 ⬝ᵥ b₂) ''
      {uv | LinearProgramming.IsDualFeasible A c (Sum.elim uv.1 uv.2)}) =
      ((Sum.elim b₁ b₂ ⬝ᵥ ·) '' {y | LinearProgramming.IsDualFeasible A c y}) := by
  ext val
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  refine ⟨fun ⟨u, v, huv, hval⟩ ↦ ⟨Sum.elim u v, huv, by rwa [sumElim_dotProduct_sumElim]⟩,
    fun ⟨y, hy, hval⟩ ↦ ⟨y ∘ Sum.inl, y ∘ Sum.inr, by rwa [sumElim_comp_inl_inr], ?_⟩⟩
  rwa [← sumElim_dotProduct_sumElim, sumElim_comp_inl_inr]

end SumElimLPHelpers

/-! ### 1. Reduced Primal Cone, Dual Subspaces, and Standard-Form Reduced LP Data -/

section PrimalReducedCone
variable {ιx ιy ρ : Type*} [Fintype ρ]

/-- The finitely generated nonnegative primal reduced cone
$\mathcal{W}_+ = \{\widehat{\mathbf{W}}\mathbf{p} \mid \mathbf{p} \in \mathbb{R}_+^R\}$. -/
def primalReducedCone (W : Matrix (ιy × ιx) ρ ℝ) : Set (ιy × ιx → ℝ) :=
  {π | ∃ p : ρ → ℝ, (∀ r, 0 ≤ p r) ∧ W *ᵥ p = π}
theorem primalReducedCone_def (W : Matrix (ιy × ιx) ρ ℝ) :
    primalReducedCone W = {π | ∃ p : ρ → ℝ, (∀ r, 0 ≤ p r) ∧ W *ᵥ p = π} := rfl
@[simp, grind =] theorem mem_primalReducedCone_iff {W : Matrix (ιy × ιx) ρ ℝ} {π : ιy × ιx → ℝ} :
    π ∈ primalReducedCone W ↔ ∃ p : ρ → ℝ, (∀ r, 0 ≤ p r) ∧ W *ᵥ p = π := Iff.rfl

/-- Zero belongs to `primalReducedCone W`. -/
theorem zero_mem_primalReducedCone (W : Matrix (ιy × ιx) ρ ℝ) :
    (0 : ιy × ιx → ℝ) ∈ primalReducedCone W := ⟨0, fun _ ↦ le_rfl, Matrix.mulVec_zero W⟩

/-- Multiplying `W` by any nonnegative coefficient vector lands in `primalReducedCone W`. -/
theorem mulVec_mem_primalReducedCone {W : Matrix (ιy × ιx) ρ ℝ} {p : ρ → ℝ}
    (hp : ∀ r, 0 ≤ p r) : W *ᵥ p ∈ primalReducedCone W := ⟨p, hp, rfl⟩

/-- Every column of `W` belongs to `primalReducedCone W`. -/
theorem col_mem_primalReducedCone (W : Matrix (ιy × ιx) ρ ℝ) (r : ρ) :
    W.col r ∈ primalReducedCone W := by
  classical
  refine ⟨Pi.single r 1, fun r' ↦ ?_, by simp⟩
  by_cases h : r' = r <;> simp [h]

/-- `primalReducedCone W` is closed under addition. -/
theorem add_mem_primalReducedCone {W : Matrix (ιy × ιx) ρ ℝ} {π₁ π₂ : ιy × ιx → ℝ}
    (h₁ : π₁ ∈ primalReducedCone W) (h₂ : π₂ ∈ primalReducedCone W) :
    π₁ + π₂ ∈ primalReducedCone W := by
  obtain ⟨p₁, hp₁, rfl⟩ := h₁; obtain ⟨p₂, hp₂, rfl⟩ := h₂
  exact ⟨p₁ + p₂, fun r ↦ add_nonneg (hp₁ r) (hp₂ r), Matrix.mulVec_add W p₁ p₂⟩

/-- `primalReducedCone W` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_primalReducedCone {W : Matrix (ιy × ιx) ρ ℝ} {c : ℝ} (hc : 0 ≤ c)
    {π : ιy × ιx → ℝ} (hπ : π ∈ primalReducedCone W) : c • π ∈ primalReducedCone W := by
  obtain ⟨p, hp, rfl⟩ := hπ
  exact ⟨c • p, fun r ↦ mul_nonneg hc (hp r), Matrix.mulVec_smul W c p⟩

/-- `primalReducedCone W` is closed under finite nonnegative linear combinations. -/
theorem sum_smul_mem_primalReducedCone {W : Matrix (ιy × ιx) ρ ℝ} {κ : Type*} (s : Finset κ)
    {w : κ → ℝ} {f : κ → ιy × ιx → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k)
    (hf : ∀ k ∈ s, f k ∈ primalReducedCone W) :
    (∑ k ∈ s, w k • f k) ∈ primalReducedCone W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_primalReducedCone W
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_primalReducedCone
      (smul_mem_primalReducedCone (hw a (Finset.mem_insert_self a s))
        (hf a (Finset.mem_insert_self a s)))
      (ih (fun k hk ↦ hw k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)))

/-- `primalReducedCone W` is a convex set. -/
theorem convex_primalReducedCone (W : Matrix (ιy × ιx) ρ ℝ) :
    Convex ℝ (primalReducedCone W) := fun _ h₁ _ h₂ _ _ ha hb _ ↦
  add_mem_primalReducedCone (smul_mem_primalReducedCone ha h₁) (smul_mem_primalReducedCone hb h₂)

/-- Entrywise nonnegativity of `W` implies nonnegativity on `primalReducedCone W`. -/
theorem nonneg_of_mem_primalReducedCone {W : Matrix (ιy × ιx) ρ ℝ} (hW : ∀ q r, 0 ≤ W q r)
    {π : ιy × ιx → ℝ} (hπ : π ∈ primalReducedCone W) (q : ιy × ιx) : 0 ≤ π q := by
  obtain ⟨p, hp, rfl⟩ := hπ
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hW q r) (hp r)

/-- Topological closedness of the finitely generated primal reduced cone `primalReducedCone W`. -/
theorem isClosed_primalReducedCone [Finite ιx] [Finite ιy] (W : Matrix (ιy × ιx) ρ ℝ) :
    IsClosed (primalReducedCone W) := by
  let _ := Fintype.ofFinite ιx
  let _ := Fintype.ofFinite ιy
  have hEq : primalReducedCone W = W.mulVecLin '' {p : ρ → ℝ | ∀ r, 0 ≤ p r} := by
    ext π; simp [primalReducedCone_def]
  rw [hEq]; exact W.mulVecLin.isClosed_image_nonneg

end PrimalReducedCone

section DualSubspaces

/-- Dual reduced subspace $\mathcal{U} = \mathrm{Im}(\widehat{\mathbf{U}})$ spanned by `U`. -/
def dualSubspaceU {ιx νu : Type*} [Fintype νu] (U : Matrix ιx νu ℝ) : Submodule ℝ (ιx → ℝ) :=
  LinearMap.range U.mulVecLin
theorem dualSubspaceU_def {ιx νu : Type*} [Fintype νu] (U : Matrix ιx νu ℝ) :
    dualSubspaceU U = LinearMap.range U.mulVecLin := rfl
@[simp, grind =] theorem mem_dualSubspaceU_iff {ιx νu : Type*} [Fintype νu]
    {U : Matrix ιx νu ℝ} {φ : ιx → ℝ} :
    φ ∈ dualSubspaceU U ↔ ∃ a : νu → ℝ, U *ᵥ a = φ := LinearMap.mem_range
/-- Every column of `U` belongs to `dualSubspaceU U`. -/
theorem col_mem_dualSubspaceU {ιx νu : Type*} [Fintype νu] (U : Matrix ιx νu ℝ) (n : νu) :
    U.col n ∈ dualSubspaceU U := by classical exact ⟨Pi.single n 1, by simp⟩

/-- Dual reduced subspace $\mathcal{V} = \mathrm{Im}(\widehat{\mathbf{V}})$ spanned by `V`. -/
def dualSubspaceV {ιy νv : Type*} [Fintype νv] (V : Matrix ιy νv ℝ) : Submodule ℝ (ιy → ℝ) :=
  LinearMap.range V.mulVecLin
theorem dualSubspaceV_def {ιy νv : Type*} [Fintype νv] (V : Matrix ιy νv ℝ) :
    dualSubspaceV V = LinearMap.range V.mulVecLin := rfl
@[simp, grind =] theorem mem_dualSubspaceV_iff {ιy νv : Type*} [Fintype νv]
    {V : Matrix ιy νv ℝ} {ψ : ιy → ℝ} :
    ψ ∈ dualSubspaceV V ↔ ∃ b : νv → ℝ, V *ᵥ b = ψ := LinearMap.mem_range
/-- Every column of `V` belongs to `dualSubspaceV V`. -/
theorem col_mem_dualSubspaceV {ιy νv : Type*} [Fintype νv] (V : Matrix ιy νv ℝ) (m : νv) :
    V.col m ∈ dualSubspaceV V := by classical exact ⟨Pi.single m 1, by simp⟩

/-- Augmented dual basis matrix stacking `snapshots : τ → ι → ℝ` with the all-ones column at
`.inr ()`. -/
def dualBasisWithOnes {ι τ : Type*} (snapshots : τ → ι → ℝ) : Matrix ι (τ ⊕ Unit) ℝ :=
  colMatrix (Sum.elim snapshots (fun _ _ ↦ 1))
theorem dualBasisWithOnes_def {ι τ : Type*} (snapshots : τ → ι → ℝ) :
    dualBasisWithOnes snapshots = colMatrix (Sum.elim snapshots (fun _ _ ↦ 1)) := rfl
@[simp, grind =] theorem dualBasisWithOnes_apply_inl {ι τ : Type*} (snapshots : τ → ι → ℝ)
    (i : ι) (t : τ) : dualBasisWithOnes snapshots i (.inl t) = snapshots t i := by
  simp [dualBasisWithOnes_def]
@[simp, grind =] theorem dualBasisWithOnes_apply_inr {ι τ : Type*} (snapshots : τ → ι → ℝ)
    (i : ι) (u : Unit) : dualBasisWithOnes snapshots i (.inr u) = 1 := by
  simp [dualBasisWithOnes_def]
/-- Column `.inl t` of `dualBasisWithOnes snapshots` is `snapshots t`. -/
theorem col_dualBasisWithOnes_inl {ι τ : Type*} (snapshots : τ → ι → ℝ) (t : τ) :
    (dualBasisWithOnes snapshots).col (.inl t) = snapshots t := by ext i; simp
/-- Column `.inr ()` of `dualBasisWithOnes snapshots` is the all-ones vector. -/
theorem col_dualBasisWithOnes_inr {ι τ : Type*} (snapshots : τ → ι → ℝ) :
    (dualBasisWithOnes snapshots).col (.inr ()) = fun _ ↦ 1 := by ext i; simp
/-- The all-ones vector belongs to `dualSubspaceU (dualBasisWithOnes snapshots)`. -/
theorem ones_mem_dualSubspaceU_dualBasisWithOnes {ι τ : Type*} [Fintype τ]
    (snapshots : τ → ι → ℝ) :
    (fun _ : ι ↦ (1 : ℝ)) ∈ dualSubspaceU (dualBasisWithOnes snapshots) :=
  col_dualBasisWithOnes_inr snapshots ▸
    col_mem_dualSubspaceU (dualBasisWithOnes snapshots) (.inr ())

end DualSubspaces

section ReducedDualBlockAndLPData

/-- Block-diagonal reduced dual basis matrix
$\widehat{\mathbf{S}} = \mathrm{diag}(\widehat{\mathbf{U}}, \widehat{\mathbf{V}})$. -/
def reducedDualBlock {ιx ιy νu νv : Type*} (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) :
    Matrix (ιx ⊕ ιy) (νu ⊕ νv) ℝ := Matrix.fromBlocks U 0 0 V
theorem reducedDualBlock_def {ιx ιy νu νv : Type*} (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) :
    reducedDualBlock U V = Matrix.fromBlocks U 0 0 V := rfl
/-- Transpose of `reducedDualBlock U V` is `reducedDualBlock Uᵀ Vᵀ`. -/
theorem transpose_reducedDualBlock {ιx ιy νu νv : Type*} (U : Matrix ιx νu ℝ)
    (V : Matrix ιy νv ℝ) : (reducedDualBlock U V)ᵀ = reducedDualBlock Uᵀ Vᵀ := by
  simp [reducedDualBlock_def, Matrix.fromBlocks_transpose]
@[simp] theorem reducedDualBlock_mulVec_sumElim {ιx ιy νu νv : Type*} [Fintype νu] [Fintype νv]
    (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (a : νu → ℝ) (b : νv → ℝ) :
    reducedDualBlock U V *ᵥ Sum.elim a b = Sum.elim (U *ᵥ a) (V *ᵥ b) := by
  simp [reducedDualBlock_def, Matrix.fromBlocks_mulVec]
@[simp] theorem transpose_reducedDualBlock_mulVec_sumElim {ιx ιy νu νv : Type*}
    [Fintype ιx] [Fintype ιy] (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (φ : ιx → ℝ) (ψ : ιy → ℝ) :
    (reducedDualBlock U V)ᵀ *ᵥ Sum.elim φ ψ = Sum.elim (Uᵀ *ᵥ φ) (Vᵀ *ᵥ ψ) := by
  rw [transpose_reducedDualBlock, reducedDualBlock_mulVec_sumElim]

/-- Reduced primal cost vector $\widehat{\mathbf{c}} = \widehat{\mathbf{W}}^T \mathbf{c}$. -/
def reducedCost {ιx ιy ρ : Type*} [Fintype ιx] [Fintype ιy] (W : Matrix (ιy × ιx) ρ ℝ)
    (C : Matrix ιx ιy ℝ) : ρ → ℝ := Wᵀ *ᵥ Matrix.vecCol C
theorem reducedCost_def {ιx ιy ρ : Type*} [Fintype ιx] [Fintype ιy] (W : Matrix (ιy × ιx) ρ ℝ)
    (C : Matrix ιx ιy ℝ) : reducedCost W C = Wᵀ *ᵥ Matrix.vecCol C := rfl
@[simp, grind =] theorem reducedCost_apply {ιx ιy ρ : Type*} [Fintype ιx] [Fintype ιy]
    (W : Matrix (ιy × ιx) ρ ℝ) (C : Matrix ιx ιy ℝ) (r : ρ) :
    reducedCost W C r = W.col r ⬝ᵥ Matrix.vecCol C := rfl
/-- Pairing `reducedCost W C` with `p` equals pairing `Matrix.vecCol C` with `W *ᵥ p`. -/
theorem reducedCost_dotProduct {ιx ιy ρ : Type*} [Fintype ιx] [Fintype ιy] [Fintype ρ]
    (W : Matrix (ιy × ιx) ρ ℝ) (C : Matrix ιx ιy ℝ) (p : ρ → ℝ) :
    reducedCost W C ⬝ᵥ p = Matrix.vecCol C ⬝ᵥ (W *ᵥ p) := by
  rw [reducedCost_def, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Reduced source marginal $\widehat{\boldsymbol{\mu}}(\boldsymbol{\alpha}) =
\widehat{\mathbf{U}}^T \boldsymbol{\mu}(\boldsymbol{\alpha})$. -/
def reducedSource {κx κy ιx νu : Type*} [Fintype κx] [Fintype ιx] (U : Matrix ιx νu ℝ)
    (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) : νu → ℝ := Uᵀ *ᵥ paramSource μ α
theorem reducedSource_def {κx κy ιx νu : Type*} [Fintype κx] [Fintype ιx] (U : Matrix ιx νu ℝ)
    (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) : reducedSource U μ α = Uᵀ *ᵥ paramSource μ α := rfl
@[simp, grind =] theorem reducedSource_apply {κx κy ιx νu : Type*} [Fintype κx] [Fintype ιx]
    (U : Matrix ιx νu ℝ) (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) (n : νu) :
    reducedSource U μ α n = U.col n ⬝ᵥ paramSource μ α := rfl
/-- Pairing `a` with `reducedSource U μ α` equals pairing `U *ᵥ a` with `paramSource μ α`. -/
theorem dotProduct_reducedSource {κx κy ιx νu : Type*} [Fintype κx] [Fintype ιx] [Fintype νu]
    (U : Matrix ιx νu ℝ) (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) (a : νu → ℝ) :
    a ⬝ᵥ reducedSource U μ α = (U *ᵥ a) ⬝ᵥ paramSource μ α := by
  rw [reducedSource_def, dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    dotProduct_comm]

/-- Reduced target marginal $\widehat{\boldsymbol{\nu}}(\boldsymbol{\alpha}) =
\widehat{\mathbf{V}}^T \boldsymbol{\nu}(\boldsymbol{\alpha})$. -/
def reducedTarget {κx κy ιy νv : Type*} [Fintype κy] [Fintype ιy] (V : Matrix ιy νv ℝ)
    (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) : νv → ℝ := Vᵀ *ᵥ paramTarget ν α
theorem reducedTarget_def {κx κy ιy νv : Type*} [Fintype κy] [Fintype ιy] (V : Matrix ιy νv ℝ)
    (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) : reducedTarget V ν α = Vᵀ *ᵥ paramTarget ν α := rfl
@[simp, grind =] theorem reducedTarget_apply {κx κy ιy νv : Type*} [Fintype κy] [Fintype ιy]
    (V : Matrix ιy νv ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (m : νv) :
    reducedTarget V ν α m = V.col m ⬝ᵥ paramTarget ν α := rfl
/-- Pairing `b` with `reducedTarget V ν α` equals pairing `V *ᵥ b` with `paramTarget ν α`. -/
theorem dotProduct_reducedTarget {κx κy ιy νv : Type*} [Fintype κy] [Fintype ιy] [Fintype νv]
    (V : Matrix ιy νv ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (b : νv → ℝ) :
    b ⬝ᵥ reducedTarget V ν α = (V *ᵥ b) ⬝ᵥ paramTarget ν α := by
  rw [reducedTarget_def, dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    dotProduct_comm]

/-- Stacked reduced marginal vector $(\widehat{\boldsymbol{\mu}}(\boldsymbol{\alpha}),
\widehat{\boldsymbol{\nu}}(\boldsymbol{\alpha}))$. -/
def reducedMarginals {κx κy ιx ιy νu νv : Type*} [Fintype κx] [Fintype κy]
    [Fintype ιx] [Fintype ιy] (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) : νu ⊕ νv → ℝ :=
  Sum.elim (reducedSource U μ α) (reducedTarget V ν α)
theorem reducedMarginals_def {κx κy ιx ιy νu νv : Type*} [Fintype κx] [Fintype κy]
    [Fintype ιx] [Fintype ιy] (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    reducedMarginals U V μ ν α = Sum.elim (reducedSource U μ α) (reducedTarget V ν α) := rfl
@[simp, grind =] theorem reducedMarginals_apply_inl {κx κy ιx ιy νu νv : Type*}
    [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy] (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (n : νu) :
    reducedMarginals U V μ ν α (.inl n) = reducedSource U μ α n := rfl
@[simp, grind =] theorem reducedMarginals_apply_inr {κx κy ιx ιy νu νv : Type*}
    [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy] (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (m : νv) :
    reducedMarginals U V μ ν α (.inr m) = reducedTarget V ν α m := rfl
/-- `reducedMarginals` equals `(reducedDualBlock U V)ᵀ *ᵥ paramMarginals μ ν α`. -/
theorem reducedMarginals_eq_transpose_mulVec {κx κy ιx ιy νu νv : Type*}
    [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy] (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    reducedMarginals U V μ ν α = (reducedDualBlock U V)ᵀ *ᵥ paramMarginals μ ν α := by
  rw [paramMarginals_def, transpose_reducedDualBlock_mulVec_sumElim, reducedMarginals_def,
    reducedSource_def, reducedTarget_def]

/-- Standard-form reduced constraint matrix
$\widehat{\mathbf{A}} = \widehat{\mathbf{S}}^T \mathbf{A} \widehat{\mathbf{W}}$. -/
def reducedConstraintMatrix {ιx ιy νu νv ρ : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιx] [DecidableEq ιy] (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) : Matrix (νu ⊕ νv) ρ ℝ :=
  (reducedDualBlock U V)ᵀ * otConstraintMatrix ιx ιy * W
theorem reducedConstraintMatrix_def {ιx ιy νu νv ρ : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιx] [DecidableEq ιy] (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) :
    reducedConstraintMatrix U V W = (reducedDualBlock U V)ᵀ * otConstraintMatrix ιx ιy * W := rfl

/-- Block-row decomposition of `reducedConstraintMatrix U V W` into upper block
`Uᵀ * (otRowSumBlock ιx ιy * W)` and lower block `Vᵀ * (otColSumBlock ιx ιy * W)`. -/
theorem reducedConstraintMatrix_eq_fromBlocks {ιx ιy νu νv ρ : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιx] [DecidableEq ιy] (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) :
    reducedConstraintMatrix U V W =
      Matrix.of (Sum.elim (Uᵀ * (otRowSumBlock ιx ιy * W)) (Vᵀ * (otColSumBlock ιx ιy * W))) := by
  ext s r; rw [reducedConstraintMatrix_def, transpose_reducedDualBlock, Matrix.mul_assoc]
  cases s with
  | inl n =>
    change (reducedDualBlock Uᵀ Vᵀ * (otConstraintMatrix ιx ιy * W)) (.inl n) r =
      (Uᵀ * (otRowSumBlock ιx ιy * W)) n r
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, reducedDualBlock_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, otConstraintMatrix_inl]
  | inr m =>
    change (reducedDualBlock Uᵀ Vᵀ * (otConstraintMatrix ιx ιy * W)) (.inr m) r =
      (Vᵀ * (otColSumBlock ιx ιy * W)) m r
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, reducedDualBlock_def,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, otConstraintMatrix_inr]
@[simp, grind =] theorem reducedConstraintMatrix_inl {ιx ιy νu νv ρ : Type*}
    [Fintype ιx] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιy]
    (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ) (n : νu) (r : ρ) :
    reducedConstraintMatrix U V W (.inl n) r = (Uᵀ * (otRowSumBlock ιx ιy * W)) n r := by
  rw [reducedConstraintMatrix_eq_fromBlocks]; rfl
@[simp, grind =] theorem reducedConstraintMatrix_inr {ιx ιy νu νv ρ : Type*}
    [Fintype ιx] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιy]
    (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ) (m : νv) (r : ρ) :
    reducedConstraintMatrix U V W (.inr m) r = (Vᵀ * (otColSumBlock ιx ιy * W)) m r := by
  rw [reducedConstraintMatrix_eq_fromBlocks]; rfl
/-- Action of `reducedConstraintMatrix U V W` on a reduced primal vector `p`. -/
theorem reducedConstraintMatrix_mulVec {ιx ιy νu νv ρ : Type*} [Fintype ιx] [Fintype ιy]
    [Fintype ρ] [DecidableEq ιx] [DecidableEq ιy] (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) (p : ρ → ℝ) :
    reducedConstraintMatrix U V W *ᵥ p =
      (reducedDualBlock U V)ᵀ *ᵥ (otConstraintMatrix ιx ιy *ᵥ (W *ᵥ p)) := by
  rw [reducedConstraintMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
/-- Action of `(reducedConstraintMatrix U V W)ᵀ` on a stacked reduced dual vector `Sum.elim a b`. -/
theorem transpose_reducedConstraintMatrix_mulVec_sumElim {ιx ιy νu νv ρ : Type*}
    [Fintype ιx] [Fintype ιy] [Fintype νu] [Fintype νv] [DecidableEq ιx] [DecidableEq ιy]
    (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
    (a : νu → ℝ) (b : νv → ℝ) :
    (reducedConstraintMatrix U V W)ᵀ *ᵥ Sum.elim a b =
      Wᵀ *ᵥ ((otConstraintMatrix ιx ιy)ᵀ *ᵥ Sum.elim (U *ᵥ a) (V *ᵥ b)) := by
  rw [reducedConstraintMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    reducedDualBlock_mulVec_sumElim]

end ReducedDualBlockAndLPData

/-! ### 2. Primal-then-Dual Semi-Reduced Model -/

section SemiPrimalCone
variable {κx κy ιx ιy ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]

/-- The high-fidelity primal objective image is always bounded below. -/
theorem bddBelow_hfPrimalObj_image (C : Matrix ιx ιy ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (α : κx ⊕ κy → ℝ) :
    BddBelow ((Matrix.vecCol C ⬝ᵥ ·) '' {π | IsHFPrimalFeasible μ ν α π}) := by
  open scoped Matrix.Norms.Elementwise in
  refine ⟨-(‖C‖ * ∑ i : ιx, |paramSource μ α i|), ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  rw [Set.mem_ofPred_eq, isHFPrimalFeasible_iff] at hπ
  have hl1 : l1Norm π = ∑ i : ιx, paramSource μ α i := by
    rw [l1Norm_def]; simp_rw [abs_of_nonneg (hπ.1 _)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ hπ.2.1 i
  have hsum_le : ∑ i : ιx, paramSource μ α i ≤ ∑ i : ιx, |paramSource μ α i| :=
    Finset.sum_le_sum fun i _ ↦ le_abs_self _
  have habs := abs_dotProduct_le_norm_mul_l1Norm (Matrix.vecCol C) π
  rw [norm_vecCol, hl1] at habs
  exact neg_le_of_abs_le (habs.trans (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg C)))

variable [Fintype ρ] (C : Matrix ιx ιy ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
  (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ)

/-- Cone-form feasibility for the primal-then-dual semi-reduced problem. -/
def IsSemiPrimalConeFeasible (π : ιy × ιx → ℝ) : Prop :=
  π ∈ primalReducedCone W ∧ IsHFPrimalFeasible μ ν α π
theorem isSemiPrimalConeFeasible_def (π : ιy × ιx → ℝ) :
    IsSemiPrimalConeFeasible W μ ν α π =
      (π ∈ primalReducedCone W ∧ IsHFPrimalFeasible μ ν α π) := rfl
variable {C W μ ν α} in
@[simp, grind =] theorem isSemiPrimalConeFeasible_iff {π : ιy × ιx → ℝ} :
    IsSemiPrimalConeFeasible W μ ν α π ↔
      π ∈ primalReducedCone W ∧ IsHFPrimalFeasible μ ν α π := Iff.rfl
variable {C W μ ν α} in
theorem IsSemiPrimalConeFeasible.isHFPrimalFeasible {π : ιy × ιx → ℝ}
    (h : IsSemiPrimalConeFeasible W μ ν α π) : IsHFPrimalFeasible μ ν α π := h.2

/-- Optimal value $I_{R_P}(\boldsymbol{\alpha})$ of the cone-form primal semi-reduced problem. -/
noncomputable def semiPrimalConeVal : ℝ :=
  sInf ((Matrix.vecCol C ⬝ᵥ ·) '' {π | IsSemiPrimalConeFeasible W μ ν α π})
theorem semiPrimalConeVal_def :
    semiPrimalConeVal C W μ ν α =
      sInf ((Matrix.vecCol C ⬝ᵥ ·) '' {π | IsSemiPrimalConeFeasible W μ ν α π}) := rfl

end SemiPrimalCone

section SemiPrimalLP
variable {κx κy ιx ιy ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [Fintype ρ] [DecidableEq ιx] [DecidableEq ιy]
  (C : Matrix ιx ιy ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
  (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ)

/-- Coordinate standard-form LP feasibility for $(R_P P_\alpha)$. -/
def IsSemiPrimalFeasible (p : ρ → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible (otConstraintMatrix ιx ιy * W) (paramMarginals μ ν α) p
theorem isSemiPrimalFeasible_def (p : ρ → ℝ) :
    IsSemiPrimalFeasible W μ ν α p =
      LinearProgramming.IsPrimalFeasible (otConstraintMatrix ιx ιy * W)
        (paramMarginals μ ν α) p := rfl

variable {C W μ ν α}

@[simp, grind =] theorem isSemiPrimalFeasible_iff {p : ρ → ℝ} :
    IsSemiPrimalFeasible W μ ν α p ↔
      (otConstraintMatrix ιx ιy * W) *ᵥ p = paramMarginals μ ν α ∧ ∀ r, 0 ≤ p r :=
  LinearProgramming.isPrimalFeasible_iff
theorem IsSemiPrimalFeasible.mulVec_eq {p : ρ → ℝ} (hp : IsSemiPrimalFeasible W μ ν α p) :
    (otConstraintMatrix ιx ιy * W) *ᵥ p = paramMarginals μ ν α := hp.1
theorem IsSemiPrimalFeasible.nonneg {p : ρ → ℝ} (hp : IsSemiPrimalFeasible W μ ν α p) (r : ρ) :
    0 ≤ p r := hp.2 r

/-- When `W` is entrywise nonnegative, `W *ᵥ p` is cone-feasible for any feasible `p`. -/
theorem IsSemiPrimalFeasible.isSemiPrimalConeFeasible_mulVec (hW : ∀ q r, 0 ≤ W q r) {p : ρ → ℝ}
    (hp : IsSemiPrimalFeasible W μ ν α p) : IsSemiPrimalConeFeasible W μ ν α (W *ᵥ p) := by
  have hmem : W *ᵥ p ∈ primalReducedCone W := mulVec_mem_primalReducedCone hp.nonneg
  refine ⟨hmem, isHFPrimalFeasible_iff_linearProgramming.mpr ⟨?_,
    nonneg_of_mem_primalReducedCone hW hmem⟩⟩
  rw [Matrix.mulVec_mulVec, hp.mulVec_eq]

variable (C W μ ν α) in
/-- Coordinate standard-form LP optimality for $(R_P P_\alpha)$. -/
def IsSemiPrimalOptimal (p : ρ → ℝ) : Prop :=
  LinearProgramming.IsPrimalOptimal (otConstraintMatrix ιx ιy * W) (paramMarginals μ ν α)
    (reducedCost W C) p
theorem isSemiPrimalOptimal_def (C : Matrix ιx ιy ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (p : ρ → ℝ) :
    IsSemiPrimalOptimal C W μ ν α p =
      LinearProgramming.IsPrimalOptimal (otConstraintMatrix ιx ιy * W) (paramMarginals μ ν α)
        (reducedCost W C) p := rfl
@[simp, grind =] theorem isSemiPrimalOptimal_iff {p : ρ → ℝ} :
    IsSemiPrimalOptimal C W μ ν α p ↔
      IsSemiPrimalFeasible W μ ν α p ∧
        ∀ p', IsSemiPrimalFeasible W μ ν α p' → reducedCost W C ⬝ᵥ p ≤ reducedCost W C ⬝ᵥ p' :=
  LinearProgramming.isPrimalOptimal_iff

variable (C W μ ν α) in
/-- Optimal value $I_{R_P}(\boldsymbol{\alpha})$ of the coordinate semi-reduced primal problem. -/
noncomputable def semiPrimalVal : ℝ :=
  sInf ((reducedCost W C ⬝ᵥ ·) '' {p | IsSemiPrimalFeasible W μ ν α p})
theorem semiPrimalVal_def (C : Matrix ιx ιy ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    semiPrimalVal C W μ ν α =
      sInf ((reducedCost W C ⬝ᵥ ·) '' {p | IsSemiPrimalFeasible W μ ν α p}) := rfl
/-- Any optimal solution of $(R_P P_\alpha)$ attains `semiPrimalVal`. -/
theorem IsSemiPrimalOptimal.dotProduct_eq_semiPrimalVal {p : ρ → ℝ}
    (hp : IsSemiPrimalOptimal C W μ ν α p) : reducedCost W C ⬝ᵥ p = semiPrimalVal C W μ ν α :=
  LinearProgramming.IsPrimalOptimal.dotProduct_eq_sInf hp

/-- Exact equality between the cone-form and coordinate-form semi-reduced primal optimal values
when `W` is entrywise nonnegative. -/
theorem semiPrimalConeVal_eq_semiPrimalVal (C : Matrix ιx ιy ℝ) (hW : ∀ q r, 0 ≤ W q r)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    semiPrimalConeVal C W μ ν α = semiPrimalVal C W μ ν α := by
  rw [semiPrimalConeVal_def, semiPrimalVal_def]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨π, ⟨⟨p, hp0, hWp⟩, hHF⟩, hv⟩ ↦ ?_, fun ⟨p, hp, hv⟩ ↦ ?_⟩
  · have hLP := isHFPrimalFeasible_iff_linearProgramming.mp hHF
    exact ⟨p, ⟨by rw [← Matrix.mulVec_mulVec, hWp, hLP.mulVec_eq], hp0⟩,
      by rw [reducedCost_dotProduct, hWp, hv]⟩
  · exact ⟨W *ᵥ p, hp.isSemiPrimalConeFeasible_mulVec hW, by rwa [← reducedCost_dotProduct]⟩

/-- Restricting the high-fidelity primal problem to `primalReducedCone W` can only increase the
optimal value whenever $(R_P P_\alpha)$ is feasible. -/
theorem hfPrimalVal_le_semiPrimalVal (C : Matrix ιx ιy ℝ) (hW : ∀ q r, 0 ≤ W q r)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ)
    (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p) :
    hfPrimalVal C μ ν α ≤ semiPrimalVal C W μ ν α := by
  rw [← semiPrimalConeVal_eq_semiPrimalVal C hW μ ν α, hfPrimalVal_def, semiPrimalConeVal_def]
  obtain ⟨p, hp⟩ := hfeas
  refine csInf_le_csInf (bddBelow_hfPrimalObj_image C μ ν α)
    ⟨Matrix.vecCol C ⬝ᵥ (W *ᵥ p), W *ᵥ p, hp.isSemiPrimalConeFeasible_mulVec hW, rfl⟩
    (Set.image_mono fun _ hπ ↦ hπ.isHFPrimalFeasible)

end SemiPrimalLP

section SemiPrimalDualFeasible
variable {ιx ιy ρ : Type*} [Fintype ιx] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {W : Matrix (ιy × ιx) ρ ℝ}

variable (C W) in
/-- Feasibility for the dual $(R_P D_\alpha)$ of the primal semi-reduced problem. -/
def IsSemiPrimalDualFeasible (φ : ιx → ℝ) (ψ : ιy → ℝ) : Prop :=
  LinearProgramming.IsDualFeasible (otConstraintMatrix ιx ιy * W) (reducedCost W C) (Sum.elim φ ψ)
theorem isSemiPrimalDualFeasible_def (C : Matrix ιx ιy ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
    (φ : ιx → ℝ) (ψ : ιy → ℝ) :
    IsSemiPrimalDualFeasible C W φ ψ =
      LinearProgramming.IsDualFeasible (otConstraintMatrix ιx ιy * W)
        (reducedCost W C) (Sum.elim φ ψ) := rfl
@[simp, grind =] theorem isSemiPrimalDualFeasible_iff {φ : ιx → ℝ} {ψ : ιy → ℝ} :
    IsSemiPrimalDualFeasible C W φ ψ ↔
      ∀ r, ((otConstraintMatrix ιx ιy * W)ᵀ *ᵥ Sum.elim φ ψ) r ≤ reducedCost W C r :=
  LinearProgramming.isDualFeasible_iff
/-- Every high-fidelity dual feasible pair is feasible for $(R_P D_\alpha)$ when `W ≥ 0`. -/
theorem IsHFDualFeasible.isSemiPrimalDualFeasible (hW : ∀ q r, 0 ≤ W q r)
    {φ : ιx → ℝ} {ψ : ιy → ℝ} (h : IsHFDualFeasible C φ ψ) :
    IsSemiPrimalDualFeasible C W φ ψ := by
  have hLP := isHFDualFeasible_iff_linearProgramming.mp h
  intro r; rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, reducedCost_def]
  exact Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hLP.le q) (hW q r)

end SemiPrimalDualFeasible

section SemiPrimalDual
variable {κx κy ιx ιy ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {W : Matrix (ιy × ιx) ρ ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}

variable (C W μ ν α) in
/-- Optimality for the dual $(R_P D_\alpha)$ of the primal semi-reduced problem. -/
def IsSemiPrimalDualOptimal (φ : ιx → ℝ) (ψ : ιy → ℝ) : Prop :=
  IsSemiPrimalDualFeasible C W φ ψ ∧
    ∀ φ' ψ', IsSemiPrimalDualFeasible C W φ' ψ' →
      φ' ⬝ᵥ paramSource μ α + ψ' ⬝ᵥ paramTarget ν α ≤
        φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α
theorem isSemiPrimalDualOptimal_def (C : Matrix ιx ιy ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (φ : ιx → ℝ) (ψ : ιy → ℝ) :
    IsSemiPrimalDualOptimal C W μ ν α φ ψ =
      (IsSemiPrimalDualFeasible C W φ ψ ∧
        ∀ φ' ψ', IsSemiPrimalDualFeasible C W φ' ψ' →
          φ' ⬝ᵥ paramSource μ α + ψ' ⬝ᵥ paramTarget ν α ≤
            φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α) := rfl
@[simp, grind =] theorem isSemiPrimalDualOptimal_iff {φ : ιx → ℝ} {ψ : ιy → ℝ} :
    IsSemiPrimalDualOptimal C W μ ν α φ ψ ↔
      IsSemiPrimalDualFeasible C W φ ψ ∧
        ∀ φ' ψ', IsSemiPrimalDualFeasible C W φ' ψ' →
          φ' ⬝ᵥ paramSource μ α + ψ' ⬝ᵥ paramTarget ν α ≤
            φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α := Iff.rfl
/-- Exact equivalence between `IsSemiPrimalDualOptimal` and standard-form LP dual optimality. -/
theorem isSemiPrimalDualOptimal_iff_linearProgramming {φ : ιx → ℝ} {ψ : ιy → ℝ} :
    IsSemiPrimalDualOptimal C W μ ν α φ ψ ↔
      LinearProgramming.IsDualOptimal (otConstraintMatrix ιx ιy * W) (paramMarginals μ ν α)
        (reducedCost W C) (Sum.elim φ ψ) := by
  rw [paramMarginals_def, isDualOptimal_sumElim_iff, isSemiPrimalDualOptimal_iff]; rfl

variable (C W μ ν α) in
/-- Optimal value $J_{R_P}(\boldsymbol{\alpha})$ of the semi-reduced dual $(R_P D_\alpha)$. -/
noncomputable def semiPrimalDualVal : ℝ :=
  sSup ((fun p : (ιx → ℝ) × (ιy → ℝ) ↦ p.1 ⬝ᵥ paramSource μ α + p.2 ⬝ᵥ paramTarget ν α) ''
    {p | IsSemiPrimalDualFeasible C W p.1 p.2})
theorem semiPrimalDualVal_def (C : Matrix ιx ιy ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    semiPrimalDualVal C W μ ν α =
      sSup ((fun p : (ιx → ℝ) × (ιy → ℝ) ↦ p.1 ⬝ᵥ paramSource μ α + p.2 ⬝ᵥ paramTarget ν α) ''
        {p | IsSemiPrimalDualFeasible C W p.1 p.2}) := rfl
/-- Any optimal solution of $(R_P D_\alpha)$ attains `semiPrimalDualVal`. -/
theorem IsSemiPrimalDualOptimal.dotProduct_eq_semiPrimalDualVal {φ : ιx → ℝ} {ψ : ιy → ℝ}
    (hd : IsSemiPrimalDualOptimal C W μ ν α φ ψ) :
    φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α = semiPrimalDualVal C W μ ν α := by
  have hSup := (isSemiPrimalDualOptimal_iff_linearProgramming.mp hd).dotProduct_eq_sSup
  rwa [paramMarginals_def, sumElim_dotProduct_sumElim, ← dualObj_sumElim_image_eq] at hSup

end SemiPrimalDual

section SemiPrimalDuality
variable {κx κy ιx ιy ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [Fintype ρ] [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {W : Matrix (ιy × ιx) ρ ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}

/-- Weak duality between $(R_P P_\alpha)$ and $(R_P D_\alpha)$. -/
theorem semiPrimal_weak_duality {p : ρ → ℝ} {φ : ιx → ℝ} {ψ : ιy → ℝ}
    (hp : IsSemiPrimalFeasible W μ ν α p) (hd : IsSemiPrimalDualFeasible C W φ ψ) :
    φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α ≤ reducedCost W C ⬝ᵥ p := by
  simpa only [paramMarginals_def, sumElim_dotProduct_sumElim] using
    LinearProgramming.weak_duality hp hd

/-- Strong duality $I_{R_P}(\boldsymbol{\alpha}) = J_{R_P}(\boldsymbol{\alpha})$ when
$(R_P P_\alpha)$ is feasible and its objective image is bounded below. -/
theorem semiPrimalVal_eq_semiPrimalDualVal (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p)
    (hbdd : BddBelow ((reducedCost W C ⬝ᵥ ·) '' {p | IsSemiPrimalFeasible W μ ν α p})) :
    semiPrimalVal C W μ ν α = semiPrimalDualVal C W μ ν α := by
  obtain ⟨p, y, hp, hy, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hfeas hbdd
  have hy' : IsSemiPrimalDualOptimal C W μ ν α (y ∘ Sum.inl) (y ∘ Sum.inr) := by
    rwa [isSemiPrimalDualOptimal_iff_linearProgramming, sumElim_comp_inl_inr]
  have hObj : (y ∘ Sum.inl) ⬝ᵥ paramSource μ α + (y ∘ Sum.inr) ⬝ᵥ paramTarget ν α =
      paramMarginals μ ν α ⬝ᵥ y := by
    rw [paramMarginals_def, ← sumElim_dotProduct_sumElim, sumElim_comp_inl_inr]
  rw [← IsSemiPrimalOptimal.dotProduct_eq_semiPrimalVal hp,
    ← hy'.dotProduct_eq_semiPrimalDualVal, hObj, hEq]

end SemiPrimalDuality

/-! ### 3. Dual-then-Primal Semi-Reduced Model -/

section SemiDualSubspace
variable {κx κy ιx ιy νu νv : Type*} [Fintype νu] [Fintype νv]

/-- Subspace-form feasibility for the dual-then-primal semi-reduced problem. -/
def IsSemiDualSubspaceFeasible (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (φ : ιx → ℝ) (ψ : ιy → ℝ) : Prop :=
  φ ∈ dualSubspaceU U ∧ ψ ∈ dualSubspaceV V ∧ IsHFDualFeasible C φ ψ
theorem isSemiDualSubspaceFeasible_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ)
    (V : Matrix ιy νv ℝ) (φ : ιx → ℝ) (ψ : ιy → ℝ) :
    IsSemiDualSubspaceFeasible C U V φ ψ =
      (φ ∈ dualSubspaceU U ∧ ψ ∈ dualSubspaceV V ∧ IsHFDualFeasible C φ ψ) := rfl
@[simp, grind =] theorem isSemiDualSubspaceFeasible_iff {C : Matrix ιx ιy ℝ}
    {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ} {φ : ιx → ℝ} {ψ : ιy → ℝ} :
    IsSemiDualSubspaceFeasible C U V φ ψ ↔
      φ ∈ dualSubspaceU U ∧ ψ ∈ dualSubspaceV V ∧ IsHFDualFeasible C φ ψ := Iff.rfl

variable [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]

/-- Optimal value $J_{R_D}(\boldsymbol{\alpha})$ of the subspace-form semi-reduced dual problem. -/
noncomputable def semiDualSubspaceVal (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ)
    (V : Matrix ιy νv ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) : ℝ :=
  sSup ((fun p : (ιx → ℝ) × (ιy → ℝ) ↦ p.1 ⬝ᵥ paramSource μ α + p.2 ⬝ᵥ paramTarget ν α) ''
    {p | IsSemiDualSubspaceFeasible C U V p.1 p.2})
theorem semiDualSubspaceVal_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    semiDualSubspaceVal C U V μ ν α =
      sSup ((fun p : (ιx → ℝ) × (ιy → ℝ) ↦ p.1 ⬝ᵥ paramSource μ α + p.2 ⬝ᵥ paramTarget ν α) ''
        {p | IsSemiDualSubspaceFeasible C U V p.1 p.2}) := rfl

end SemiDualSubspace

section SemiDualFeasible
variable {ιx ιy νu νv : Type*} [Fintype ιx] [Fintype ιy] [Fintype νu] [Fintype νv]
  [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ}

variable (C U V) in
/-- Coordinate LP dual feasibility for $(R_D D_\alpha)$. -/
def IsSemiDualFeasible (a : νu → ℝ) (b : νv → ℝ) : Prop :=
  LinearProgramming.IsDualFeasible ((reducedDualBlock U V)ᵀ * otConstraintMatrix ιx ιy)
    (Matrix.vecCol C) (Sum.elim a b)
theorem isSemiDualFeasible_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (a : νu → ℝ) (b : νv → ℝ) :
    IsSemiDualFeasible C U V a b =
      LinearProgramming.IsDualFeasible ((reducedDualBlock U V)ᵀ * otConstraintMatrix ιx ιy)
        (Matrix.vecCol C) (Sum.elim a b) := rfl
@[simp, grind =] theorem isSemiDualFeasible_iff {a : νu → ℝ} {b : νv → ℝ} :
    IsSemiDualFeasible C U V a b ↔
      ∀ q, (((reducedDualBlock U V)ᵀ * otConstraintMatrix ιx ιy)ᵀ *ᵥ Sum.elim a b) q ≤
        Matrix.vecCol C q := LinearProgramming.isDualFeasible_iff
/-- `IsSemiDualFeasible C U V a b` holds iff `(U *ᵥ a, V *ᵥ b)` is high-fidelity dual feasible. -/
theorem isSemiDualFeasible_iff_isHFDualFeasible {a : νu → ℝ} {b : νv → ℝ} :
    IsSemiDualFeasible C U V a b ↔ IsHFDualFeasible C (U *ᵥ a) (V *ᵥ b) := by
  rw [isHFDualFeasible_iff_linearProgramming, isSemiDualFeasible_def,
    LinearProgramming.isDualFeasible_iff, LinearProgramming.isDualFeasible_iff]
  refine forall_congr' fun q ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
    reducedDualBlock_mulVec_sumElim]

end SemiDualFeasible

section SemiDualLP
variable {κx κy ιx ιy νu νv : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [Fintype νu] [Fintype νv] [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}

variable (C U V μ ν α) in
/-- Coordinate LP dual optimality for $(R_D D_\alpha)$. -/
def IsSemiDualOptimal (a : νu → ℝ) (b : νv → ℝ) : Prop :=
  IsSemiDualFeasible C U V a b ∧
    ∀ a' b', IsSemiDualFeasible C U V a' b' →
      a' ⬝ᵥ reducedSource U μ α + b' ⬝ᵥ reducedTarget V ν α ≤
        a ⬝ᵥ reducedSource U μ α + b ⬝ᵥ reducedTarget V ν α
theorem isSemiDualOptimal_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (a : νu → ℝ) (b : νv → ℝ) :
    IsSemiDualOptimal C U V μ ν α a b =
      (IsSemiDualFeasible C U V a b ∧
        ∀ a' b', IsSemiDualFeasible C U V a' b' →
          a' ⬝ᵥ reducedSource U μ α + b' ⬝ᵥ reducedTarget V ν α ≤
            a ⬝ᵥ reducedSource U μ α + b ⬝ᵥ reducedTarget V ν α) := rfl
@[simp, grind =] theorem isSemiDualOptimal_iff {a : νu → ℝ} {b : νv → ℝ} :
    IsSemiDualOptimal C U V μ ν α a b ↔
      IsSemiDualFeasible C U V a b ∧
        ∀ a' b', IsSemiDualFeasible C U V a' b' →
          a' ⬝ᵥ reducedSource U μ α + b' ⬝ᵥ reducedTarget V ν α ≤
            a ⬝ᵥ reducedSource U μ α + b ⬝ᵥ reducedTarget V ν α := Iff.rfl
/-- Exact equivalence between `IsSemiDualOptimal` and standard-form LP dual optimality. -/
theorem isSemiDualOptimal_iff_linearProgramming {a : νu → ℝ} {b : νv → ℝ} :
    IsSemiDualOptimal C U V μ ν α a b ↔
      LinearProgramming.IsDualOptimal ((reducedDualBlock U V)ᵀ * otConstraintMatrix ιx ιy)
        (reducedMarginals U V μ ν α) (Matrix.vecCol C) (Sum.elim a b) := by
  rw [reducedMarginals_def, isDualOptimal_sumElim_iff, isSemiDualOptimal_iff]; rfl

variable (C U V μ ν α) in
/-- Optimal value $J_{R_D}(\boldsymbol{\alpha})$ of $(R_D D_\alpha)$. -/
noncomputable def semiDualVal : ℝ :=
  sSup ((fun ab : (νu → ℝ) × (νv → ℝ) ↦
    ab.1 ⬝ᵥ reducedSource U μ α + ab.2 ⬝ᵥ reducedTarget V ν α) ''
      {ab | IsSemiDualFeasible C U V ab.1 ab.2})
theorem semiDualVal_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    semiDualVal C U V μ ν α =
      sSup ((fun ab : (νu → ℝ) × (νv → ℝ) ↦
        ab.1 ⬝ᵥ reducedSource U μ α + ab.2 ⬝ᵥ reducedTarget V ν α) ''
          {ab | IsSemiDualFeasible C U V ab.1 ab.2}) := rfl
/-- Any optimal solution of $(R_D D_\alpha)$ attains `semiDualVal`. -/
theorem IsSemiDualOptimal.dotProduct_eq_semiDualVal {a : νu → ℝ} {b : νv → ℝ}
    (hd : IsSemiDualOptimal C U V μ ν α a b) :
    a ⬝ᵥ reducedSource U μ α + b ⬝ᵥ reducedTarget V ν α = semiDualVal C U V μ ν α := by
  have hSup := (isSemiDualOptimal_iff_linearProgramming.mp hd).dotProduct_eq_sSup
  rwa [reducedMarginals_def, sumElim_dotProduct_sumElim, ← dualObj_sumElim_image_eq] at hSup

/-- Exact equality between the subspace-form and coordinate-form semi-reduced dual values. -/
theorem semiDualSubspaceVal_eq_semiDualVal (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ)
    (V : Matrix ιy νv ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    semiDualSubspaceVal C U V μ ν α = semiDualVal C U V μ ν α := by
  rw [semiDualSubspaceVal_def, semiDualVal_def]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, isSemiDualSubspaceFeasible_iff,
    mem_dualSubspaceU_iff, mem_dualSubspaceV_iff, isSemiDualFeasible_iff_isHFDualFeasible]
  refine ⟨fun ⟨_, _, ⟨⟨a, rfl⟩, ⟨b, rfl⟩, hHF⟩, hv⟩ ↦
      ⟨a, b, hHF, by rwa [dotProduct_reducedSource, dotProduct_reducedTarget]⟩,
    fun ⟨a, b, hHF, hv⟩ ↦
      ⟨U *ᵥ a, V *ᵥ b, ⟨⟨a, rfl⟩, ⟨b, rfl⟩, hHF⟩,
        by rwa [← dotProduct_reducedSource, ← dotProduct_reducedTarget]⟩⟩

end SemiDualLP

section SemiDualPrimal
variable {κx κy ιx ιy νu νv : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}

variable (U V μ ν α) in
/-- Primal feasibility for $(R_D P_\alpha)$ associated with $(R_D D_\alpha)$. -/
def IsSemiDualPrimalFeasible (π : ιy × ιx → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible ((reducedDualBlock U V)ᵀ * otConstraintMatrix ιx ιy)
    (reducedMarginals U V μ ν α) π
theorem isSemiDualPrimalFeasible_def (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (π : ιy × ιx → ℝ) :
    IsSemiDualPrimalFeasible U V μ ν α π =
      LinearProgramming.IsPrimalFeasible ((reducedDualBlock U V)ᵀ * otConstraintMatrix ιx ιy)
        (reducedMarginals U V μ ν α) π := rfl
@[simp, grind =] theorem isSemiDualPrimalFeasible_iff {π : ιy × ιx → ℝ} :
    IsSemiDualPrimalFeasible U V μ ν α π ↔
      ((reducedDualBlock U V)ᵀ * otConstraintMatrix ιx ιy) *ᵥ π = reducedMarginals U V μ ν α ∧
        ∀ q, 0 ≤ π q := LinearProgramming.isPrimalFeasible_iff
/-- Every high-fidelity primal feasible plan is feasible for $(R_D P_\alpha)$. -/
theorem IsHFPrimalFeasible.isSemiDualPrimalFeasible {π : ιy × ιx → ℝ}
    (hπ : IsHFPrimalFeasible μ ν α π) : IsSemiDualPrimalFeasible U V μ ν α π := by
  have hLP := isHFPrimalFeasible_iff_linearProgramming.mp hπ
  exact ⟨by rw [← Matrix.mulVec_mulVec, hLP.mulVec_eq, reducedMarginals_eq_transpose_mulVec],
    hLP.nonneg⟩

variable (C U V μ ν α) in
/-- Primal optimality for $(R_D P_\alpha)$. -/
def IsSemiDualPrimalOptimal (π : ιy × ιx → ℝ) : Prop :=
  LinearProgramming.IsPrimalOptimal ((reducedDualBlock U V)ᵀ * otConstraintMatrix ιx ιy)
    (reducedMarginals U V μ ν α) (Matrix.vecCol C) π
theorem isSemiDualPrimalOptimal_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ)
    (V : Matrix ιy νv ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ)
    (π : ιy × ιx → ℝ) :
    IsSemiDualPrimalOptimal C U V μ ν α π =
      LinearProgramming.IsPrimalOptimal ((reducedDualBlock U V)ᵀ * otConstraintMatrix ιx ιy)
        (reducedMarginals U V μ ν α) (Matrix.vecCol C) π := rfl
@[simp, grind =] theorem isSemiDualPrimalOptimal_iff {π : ιy × ιx → ℝ} :
    IsSemiDualPrimalOptimal C U V μ ν α π ↔
      IsSemiDualPrimalFeasible U V μ ν α π ∧
        ∀ π', IsSemiDualPrimalFeasible U V μ ν α π' →
          Matrix.vecCol C ⬝ᵥ π ≤ Matrix.vecCol C ⬝ᵥ π' := LinearProgramming.isPrimalOptimal_iff

variable (C U V μ ν α) in
/-- Optimal value $I_{R_D}(\boldsymbol{\alpha})$ of $(R_D P_\alpha)$. -/
noncomputable def semiDualPrimalVal : ℝ :=
  sInf ((Matrix.vecCol C ⬝ᵥ ·) '' {π | IsSemiDualPrimalFeasible U V μ ν α π})
theorem semiDualPrimalVal_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    semiDualPrimalVal C U V μ ν α =
      sInf ((Matrix.vecCol C ⬝ᵥ ·) '' {π | IsSemiDualPrimalFeasible U V μ ν α π}) := rfl
/-- Any optimal solution of $(R_D P_\alpha)$ attains `semiDualPrimalVal`. -/
theorem IsSemiDualPrimalOptimal.dotProduct_eq_semiDualPrimalVal {π : ιy × ιx → ℝ}
    (hπ : IsSemiDualPrimalOptimal C U V μ ν α π) :
    Matrix.vecCol C ⬝ᵥ π = semiDualPrimalVal C U V μ ν α :=
  LinearProgramming.IsPrimalOptimal.dotProduct_eq_sInf hπ

end SemiDualPrimal

section SemiDualDuality
variable {κx κy ιx ιy νu νv : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [Fintype νu] [Fintype νv] [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}

/-- Weak duality between $(R_D P_\alpha)$ and $(R_D D_\alpha)$. -/
theorem semiDual_weak_duality {π : ιy × ιx → ℝ} {a : νu → ℝ} {b : νv → ℝ}
    (hπ : IsSemiDualPrimalFeasible U V μ ν α π) (hd : IsSemiDualFeasible C U V a b) :
    a ⬝ᵥ reducedSource U μ α + b ⬝ᵥ reducedTarget V ν α ≤ Matrix.vecCol C ⬝ᵥ π := by
  simpa only [reducedMarginals_def, sumElim_dotProduct_sumElim] using
    LinearProgramming.weak_duality hπ hd

/-- Strong duality $I_{R_D}(\boldsymbol{\alpha}) = J_{R_D}(\boldsymbol{\alpha})$ when
$(R_D P_\alpha)$ is feasible and its objective image is bounded below. -/
theorem semiDualPrimalVal_eq_semiDualVal (hfeas : ∃ π, IsSemiDualPrimalFeasible U V μ ν α π)
    (hbdd : BddBelow ((Matrix.vecCol C ⬝ᵥ ·) '' {π | IsSemiDualPrimalFeasible U V μ ν α π})) :
    semiDualPrimalVal C U V μ ν α = semiDualVal C U V μ ν α := by
  obtain ⟨π, y, hπ, hy, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hfeas hbdd
  have hy' : IsSemiDualOptimal C U V μ ν α (y ∘ Sum.inl) (y ∘ Sum.inr) := by
    rwa [isSemiDualOptimal_iff_linearProgramming, sumElim_comp_inl_inr]
  have hObj : (y ∘ Sum.inl) ⬝ᵥ reducedSource U μ α + (y ∘ Sum.inr) ⬝ᵥ reducedTarget V ν α =
      reducedMarginals U V μ ν α ⬝ᵥ y := by
    rw [reducedMarginals_def, ← sumElim_dotProduct_sumElim, sumElim_comp_inl_inr]
  rw [← IsSemiDualPrimalOptimal.dotProduct_eq_semiDualPrimalVal hπ,
    ← hy'.dotProduct_eq_semiDualVal, hObj, hEq]

end SemiDualDuality

/-! ### 4. Fully Reduced Model $(RP_\alpha)$ & $(RD_\alpha)$, Commutation, and Strong Duality -/

section ReducedPrimal
variable {κx κy ιx ιy νu νv ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [Fintype ρ] [DecidableEq ιx] [DecidableEq ιy]
  (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
  (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ)

/-- Cone-form feasibility for the fully reduced primal problem. -/
def IsReducedPrimalConeFeasible (π : ιy × ιx → ℝ) : Prop :=
  π ∈ primalReducedCone W ∧
    (reducedDualBlock U V)ᵀ *ᵥ (otConstraintMatrix ιx ιy *ᵥ π) = reducedMarginals U V μ ν α
theorem isReducedPrimalConeFeasible_def (π : ιy × ιx → ℝ) :
    IsReducedPrimalConeFeasible U V W μ ν α π =
      (π ∈ primalReducedCone W ∧
        (reducedDualBlock U V)ᵀ *ᵥ (otConstraintMatrix ιx ιy *ᵥ π) =
          reducedMarginals U V μ ν α) := rfl
variable {C U V W μ ν α} in
@[simp, grind =] theorem isReducedPrimalConeFeasible_iff {π : ιy × ιx → ℝ} :
    IsReducedPrimalConeFeasible U V W μ ν α π ↔
      π ∈ primalReducedCone W ∧
        (reducedDualBlock U V)ᵀ *ᵥ (otConstraintMatrix ιx ιy *ᵥ π) =
          reducedMarginals U V μ ν α := Iff.rfl

/-- Cone-form optimality for the fully reduced primal problem. -/
def IsReducedPrimalConeOptimal (π : ιy × ιx → ℝ) : Prop :=
  IsReducedPrimalConeFeasible U V W μ ν α π ∧
    ∀ π', IsReducedPrimalConeFeasible U V W μ ν α π' → Matrix.vecCol C ⬝ᵥ π ≤ Matrix.vecCol C ⬝ᵥ π'
theorem isReducedPrimalConeOptimal_def (π : ιy × ιx → ℝ) :
    IsReducedPrimalConeOptimal C U V W μ ν α π =
      (IsReducedPrimalConeFeasible U V W μ ν α π ∧
        ∀ π', IsReducedPrimalConeFeasible U V W μ ν α π' →
          Matrix.vecCol C ⬝ᵥ π ≤ Matrix.vecCol C ⬝ᵥ π') := rfl
variable {C U V W μ ν α} in
@[simp, grind =] theorem isReducedPrimalConeOptimal_iff {π : ιy × ιx → ℝ} :
    IsReducedPrimalConeOptimal C U V W μ ν α π ↔
      IsReducedPrimalConeFeasible U V W μ ν α π ∧
        ∀ π', IsReducedPrimalConeFeasible U V W μ ν α π' →
          Matrix.vecCol C ⬝ᵥ π ≤ Matrix.vecCol C ⬝ᵥ π' := Iff.rfl

/-- Optimal value $I_R(\boldsymbol{\alpha})$ of the cone-form fully reduced primal problem. -/
noncomputable def reducedPrimalConeVal : ℝ :=
  sInf ((Matrix.vecCol C ⬝ᵥ ·) '' {π | IsReducedPrimalConeFeasible U V W μ ν α π})
theorem reducedPrimalConeVal_def :
    reducedPrimalConeVal C U V W μ ν α =
      sInf ((Matrix.vecCol C ⬝ᵥ ·) '' {π | IsReducedPrimalConeFeasible U V W μ ν α π}) := rfl

/-- Standard-form LP primal feasibility for $(RP_\alpha)$. -/
def IsReducedPrimalFeasible (p : ρ → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible (reducedConstraintMatrix U V W)
    (reducedMarginals U V μ ν α) p
theorem isReducedPrimalFeasible_def (p : ρ → ℝ) :
    IsReducedPrimalFeasible U V W μ ν α p =
      LinearProgramming.IsPrimalFeasible (reducedConstraintMatrix U V W)
        (reducedMarginals U V μ ν α) p := rfl

variable {C U V W μ ν α}

@[simp, grind =] theorem isReducedPrimalFeasible_iff {p : ρ → ℝ} :
    IsReducedPrimalFeasible U V W μ ν α p ↔
      reducedConstraintMatrix U V W *ᵥ p = reducedMarginals U V μ ν α ∧ ∀ r, 0 ≤ p r :=
  LinearProgramming.isPrimalFeasible_iff
theorem IsReducedPrimalFeasible.mulVec_eq {p : ρ → ℝ} (hp : IsReducedPrimalFeasible U V W μ ν α p) :
    reducedConstraintMatrix U V W *ᵥ p = reducedMarginals U V μ ν α := hp.1
theorem IsReducedPrimalFeasible.nonneg {p : ρ → ℝ} (hp : IsReducedPrimalFeasible U V W μ ν α p)
    (r : ρ) : 0 ≤ p r := hp.2 r

/-- Every feasible vector of $(R_P P_\alpha)$ is feasible for $(RP_\alpha)$. -/
theorem IsSemiPrimalFeasible.isReducedPrimalFeasible {p : ρ → ℝ}
    (hp : IsSemiPrimalFeasible W μ ν α p) : IsReducedPrimalFeasible U V W μ ν α p :=
  ⟨by rw [reducedConstraintMatrix_mulVec, Matrix.mulVec_mulVec _ (otConstraintMatrix ιx ιy) W,
      hp.mulVec_eq, reducedMarginals_eq_transpose_mulVec], hp.nonneg⟩

/-- For any reduced primal feasible `p`, `W *ᵥ p` is reduced primal cone-feasible. -/
theorem IsReducedPrimalFeasible.isReducedPrimalConeFeasible_mulVec {p : ρ → ℝ}
    (hp : IsReducedPrimalFeasible U V W μ ν α p) :
    IsReducedPrimalConeFeasible U V W μ ν α (W *ᵥ p) :=
  ⟨mulVec_mem_primalReducedCone hp.nonneg, by
    rw [← reducedConstraintMatrix_mulVec, hp.mulVec_eq]⟩

variable (C U V W μ ν α) in
/-- Standard-form LP primal optimality for $(RP_\alpha)$. -/
def IsReducedPrimalOptimal (p : ρ → ℝ) : Prop :=
  LinearProgramming.IsPrimalOptimal (reducedConstraintMatrix U V W)
    (reducedMarginals U V μ ν α) (reducedCost W C) p
theorem isReducedPrimalOptimal_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ)
    (p : ρ → ℝ) :
    IsReducedPrimalOptimal C U V W μ ν α p =
      LinearProgramming.IsPrimalOptimal (reducedConstraintMatrix U V W)
        (reducedMarginals U V μ ν α) (reducedCost W C) p := rfl
@[simp, grind =] theorem isReducedPrimalOptimal_iff {p : ρ → ℝ} :
    IsReducedPrimalOptimal C U V W μ ν α p ↔
      IsReducedPrimalFeasible U V W μ ν α p ∧
        ∀ p', IsReducedPrimalFeasible U V W μ ν α p' →
          reducedCost W C ⬝ᵥ p ≤ reducedCost W C ⬝ᵥ p' := LinearProgramming.isPrimalOptimal_iff
theorem IsReducedPrimalOptimal.isReducedPrimalFeasible {p : ρ → ℝ}
    (hp : IsReducedPrimalOptimal C U V W μ ν α p) : IsReducedPrimalFeasible U V W μ ν α p := hp.1
theorem IsReducedPrimalOptimal.le_dotProduct {p p' : ρ → ℝ}
    (hp : IsReducedPrimalOptimal C U V W μ ν α p)
    (hp' : IsReducedPrimalFeasible U V W μ ν α p') :
    reducedCost W C ⬝ᵥ p ≤ reducedCost W C ⬝ᵥ p' := hp.2 p' hp'

variable (C U V W μ ν α) in
/-- Optimal value $I_R(\boldsymbol{\alpha})$ of $(RP_\alpha)$. -/
noncomputable def reducedPrimalVal : ℝ :=
  sInf ((reducedCost W C ⬝ᵥ ·) '' {p | IsReducedPrimalFeasible U V W μ ν α p})
theorem reducedPrimalVal_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    reducedPrimalVal C U V W μ ν α =
      sInf ((reducedCost W C ⬝ᵥ ·) '' {p | IsReducedPrimalFeasible U V W μ ν α p}) := rfl
/-- Any optimal solution of $(RP_\alpha)$ attains `reducedPrimalVal`. -/
theorem IsReducedPrimalOptimal.dotProduct_eq_reducedPrimalVal {p : ρ → ℝ}
    (hp : IsReducedPrimalOptimal C U V W μ ν α p) :
    reducedCost W C ⬝ᵥ p = reducedPrimalVal C U V W μ ν α :=
  LinearProgramming.IsPrimalOptimal.dotProduct_eq_sInf hp

/-- Whenever $(RP_\alpha)$ and $(R_P P_\alpha)$ have the same feasible vectors, their optimal
values coincide. -/
theorem reducedPrimalVal_eq_semiPrimalVal_of_feasible_iff (C : Matrix ιx ιy ℝ)
    (hiff : ∀ p, IsReducedPrimalFeasible U V W μ ν α p ↔ IsSemiPrimalFeasible W μ ν α p) :
    reducedPrimalVal C U V W μ ν α = semiPrimalVal C W μ ν α := by
  rw [reducedPrimalVal_def, semiPrimalVal_def]; congr 2; ext p; exact hiff p

/-- Exact equality between the cone-form and coordinate-form reduced primal optimal values. -/
theorem reducedPrimalConeVal_eq_reducedPrimalVal (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ)
    (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (α : κx ⊕ κy → ℝ) :
    reducedPrimalConeVal C U V W μ ν α = reducedPrimalVal C U V W μ ν α := by
  rw [reducedPrimalConeVal_def, reducedPrimalVal_def]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨π, ⟨⟨p, hp0, hWp⟩, hmul⟩, hv⟩ ↦ ?_, fun ⟨p, hp, hv⟩ ↦ ?_⟩
  · exact ⟨p, ⟨by rw [reducedConstraintMatrix_mulVec, hWp, hmul], hp0⟩,
      by rw [reducedCost_dotProduct, hWp, hv]⟩
  · exact ⟨W *ᵥ p, hp.isReducedPrimalConeFeasible_mulVec, by rwa [← reducedCost_dotProduct]⟩

/-- Lifting any cone-form reduced primal minimizer `π = W *ᵥ p` with `p ≥ 0` to a coordinate
minimizer of $(RP_\alpha)$. -/
theorem isReducedPrimalOptimal_of_isReducedPrimalConeOptimal {π : ιy × ιx → ℝ} {p : ρ → ℝ}
    (hπ : IsReducedPrimalConeOptimal C U V W μ ν α π) (hp : ∀ r, 0 ≤ p r) (hWp : W *ᵥ p = π) :
    IsReducedPrimalOptimal C U V W μ ν α p := by
  refine ⟨⟨by rw [reducedConstraintMatrix_mulVec, hWp, hπ.1.2], hp⟩, fun p' hp' ↦ ?_⟩
  rw [reducedCost_dotProduct, reducedCost_dotProduct, hWp]
  exact hπ.2 (W *ᵥ p') (IsReducedPrimalFeasible.isReducedPrimalConeFeasible_mulVec hp')

/-- Every cone-form reduced primal minimizer lifts to a coordinate minimizer of $(RP_\alpha)$. -/
theorem exists_isReducedPrimalOptimal_of_isReducedPrimalConeOptimal {π : ιy × ιx → ℝ}
    (hπ : IsReducedPrimalConeOptimal C U V W μ ν α π) :
    ∃ p : ρ → ℝ, W *ᵥ p = π ∧ IsReducedPrimalOptimal C U V W μ ν α p := by
  obtain ⟨p, hp, hWp⟩ := hπ.1.1
  exact ⟨p, hWp, isReducedPrimalOptimal_of_isReducedPrimalConeOptimal hπ hp hWp⟩

/-- Commutation of reductions on the primal side: when `W ≥ 0`, restricting
`IsSemiDualPrimalFeasible` to `primalReducedCone W` yields `IsReducedPrimalConeFeasible`. -/
theorem isReducedPrimalConeFeasible_iff_mem_and_isSemiDualPrimalFeasible
    (hW : ∀ q r, 0 ≤ W q r) {π : ιy × ιx → ℝ} :
    IsReducedPrimalConeFeasible U V W μ ν α π ↔
      π ∈ primalReducedCone W ∧ IsSemiDualPrimalFeasible U V μ ν α π := by
  rw [isReducedPrimalConeFeasible_iff, isSemiDualPrimalFeasible_iff, ← Matrix.mulVec_mulVec]
  exact ⟨fun ⟨hmem, hmul⟩ ↦ ⟨hmem, hmul, nonneg_of_mem_primalReducedCone hW hmem⟩,
    fun ⟨hmem, hmul, _⟩ ↦ ⟨hmem, hmul⟩⟩

end ReducedPrimal

section ReducedDualFeasible
variable {ιx ιy νu νv ρ : Type*} [Fintype ιx] [Fintype ιy] [Fintype νu] [Fintype νv]
  [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ} {W : Matrix (ιy × ιx) ρ ℝ}

variable (C U V W) in
/-- Subspace-form feasibility for the fully reduced dual problem. -/
def IsReducedDualSubspaceFeasible (φ : ιx → ℝ) (ψ : ιy → ℝ) : Prop :=
  φ ∈ dualSubspaceU U ∧ ψ ∈ dualSubspaceV V ∧ IsSemiPrimalDualFeasible C W φ ψ
theorem isReducedDualSubspaceFeasible_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ)
    (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ) (φ : ιx → ℝ) (ψ : ιy → ℝ) :
    IsReducedDualSubspaceFeasible C U V W φ ψ =
      (φ ∈ dualSubspaceU U ∧ ψ ∈ dualSubspaceV V ∧ IsSemiPrimalDualFeasible C W φ ψ) := rfl
@[simp, grind =] theorem isReducedDualSubspaceFeasible_iff {φ : ιx → ℝ} {ψ : ιy → ℝ} :
    IsReducedDualSubspaceFeasible C U V W φ ψ ↔
      φ ∈ dualSubspaceU U ∧ ψ ∈ dualSubspaceV V ∧ IsSemiPrimalDualFeasible C W φ ψ := Iff.rfl
/-- Commutation of reductions on the dual side: restricting `IsSemiPrimalDualFeasible` to
`dualSubspaceU U × dualSubspaceV V` yields `IsReducedDualSubspaceFeasible`. -/
theorem isReducedDualSubspaceFeasible_iff_mem_and_isSemiPrimalDualFeasible
    {φ : ιx → ℝ} {ψ : ιy → ℝ} :
    IsReducedDualSubspaceFeasible C U V W φ ψ ↔
      φ ∈ dualSubspaceU U ∧ ψ ∈ dualSubspaceV V ∧ IsSemiPrimalDualFeasible C W φ ψ := Iff.rfl

variable (C U V W) in
/-- Standard-form LP dual feasibility for $(RD_\alpha)$. -/
def IsReducedDualFeasible (a : νu → ℝ) (b : νv → ℝ) : Prop :=
  LinearProgramming.IsDualFeasible (reducedConstraintMatrix U V W)
    (reducedCost W C) (Sum.elim a b)
theorem isReducedDualFeasible_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) (a : νu → ℝ) (b : νv → ℝ) :
    IsReducedDualFeasible C U V W a b =
      LinearProgramming.IsDualFeasible (reducedConstraintMatrix U V W)
        (reducedCost W C) (Sum.elim a b) := rfl
@[simp, grind =] theorem isReducedDualFeasible_iff {a : νu → ℝ} {b : νv → ℝ} :
    IsReducedDualFeasible C U V W a b ↔
      ∀ r, ((reducedConstraintMatrix U V W)ᵀ *ᵥ Sum.elim a b) r ≤ reducedCost W C r :=
  LinearProgramming.isDualFeasible_iff
/-- `IsReducedDualFeasible C U V W a b` holds iff `(U *ᵥ a, V *ᵥ b)` is feasible for
$(R_P D_\alpha)$. -/
theorem isReducedDualFeasible_iff_isSemiPrimalDualFeasible {a : νu → ℝ} {b : νv → ℝ} :
    IsReducedDualFeasible C U V W a b ↔ IsSemiPrimalDualFeasible C W (U *ᵥ a) (V *ᵥ b) := by
  rw [isReducedDualFeasible_iff, isSemiPrimalDualFeasible_iff]
  refine forall_congr' fun r ↦ ?_
  rw [transpose_reducedConstraintMatrix_mulVec_sumElim, Matrix.transpose_mul,
    ← Matrix.mulVec_mulVec]

end ReducedDualFeasible

section ReducedDual
variable {κx κy ιx ιy νu νv ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [Fintype νu] [Fintype νv] [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ} {W : Matrix (ιy × ιx) ρ ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}

variable (C U V W μ ν α) in
/-- Optimal value $J_R(\boldsymbol{\alpha})$ of the subspace-form fully reduced dual problem. -/
noncomputable def reducedDualSubspaceVal : ℝ :=
  sSup ((fun p : (ιx → ℝ) × (ιy → ℝ) ↦ p.1 ⬝ᵥ paramSource μ α + p.2 ⬝ᵥ paramTarget ν α) ''
    {p | IsReducedDualSubspaceFeasible C U V W p.1 p.2})
theorem reducedDualSubspaceVal_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    reducedDualSubspaceVal C U V W μ ν α =
      sSup ((fun p : (ιx → ℝ) × (ιy → ℝ) ↦ p.1 ⬝ᵥ paramSource μ α + p.2 ⬝ᵥ paramTarget ν α) ''
        {p | IsReducedDualSubspaceFeasible C U V W p.1 p.2}) := rfl

variable (C U V W μ ν α) in
/-- Dual optimality for $(RD_\alpha)$ (maximizing the reduced dual objective). -/
def IsReducedDualOptimal (a : νu → ℝ) (b : νv → ℝ) : Prop :=
  IsReducedDualFeasible C U V W a b ∧
    ∀ a' b', IsReducedDualFeasible C U V W a' b' →
      a' ⬝ᵥ reducedSource U μ α + b' ⬝ᵥ reducedTarget V ν α ≤
        a ⬝ᵥ reducedSource U μ α + b ⬝ᵥ reducedTarget V ν α
theorem isReducedDualOptimal_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ)
    (a : νu → ℝ) (b : νv → ℝ) :
    IsReducedDualOptimal C U V W μ ν α a b =
      (IsReducedDualFeasible C U V W a b ∧
        ∀ a' b', IsReducedDualFeasible C U V W a' b' →
          a' ⬝ᵥ reducedSource U μ α + b' ⬝ᵥ reducedTarget V ν α ≤
            a ⬝ᵥ reducedSource U μ α + b ⬝ᵥ reducedTarget V ν α) := rfl
@[simp, grind =] theorem isReducedDualOptimal_iff {a : νu → ℝ} {b : νv → ℝ} :
    IsReducedDualOptimal C U V W μ ν α a b ↔
      IsReducedDualFeasible C U V W a b ∧
        ∀ a' b', IsReducedDualFeasible C U V W a' b' →
          a' ⬝ᵥ reducedSource U μ α + b' ⬝ᵥ reducedTarget V ν α ≤
            a ⬝ᵥ reducedSource U μ α + b ⬝ᵥ reducedTarget V ν α := Iff.rfl
theorem IsReducedDualOptimal.isReducedDualFeasible {a : νu → ℝ} {b : νv → ℝ}
    (hd : IsReducedDualOptimal C U V W μ ν α a b) : IsReducedDualFeasible C U V W a b := hd.1
/-- Exact equivalence between `IsReducedDualOptimal` and standard-form LP dual optimality. -/
theorem isReducedDualOptimal_iff_linearProgramming {a : νu → ℝ} {b : νv → ℝ} :
    IsReducedDualOptimal C U V W μ ν α a b ↔
      LinearProgramming.IsDualOptimal (reducedConstraintMatrix U V W)
        (reducedMarginals U V μ ν α) (reducedCost W C) (Sum.elim a b) := by
  rw [reducedMarginals_def, isDualOptimal_sumElim_iff, isReducedDualOptimal_iff]; rfl

variable (C U V W μ ν α) in
/-- Optimal value $J_R(\boldsymbol{\alpha})$ of $(RD_\alpha)$, defined as the supremum of the
reduced dual objective. -/
noncomputable def reducedDualVal : ℝ :=
  sSup ((fun ab : (νu → ℝ) × (νv → ℝ) ↦
    ab.1 ⬝ᵥ reducedSource U μ α + ab.2 ⬝ᵥ reducedTarget V ν α) ''
      {ab | IsReducedDualFeasible C U V W ab.1 ab.2})
theorem reducedDualVal_def (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    reducedDualVal C U V W μ ν α =
      sSup ((fun ab : (νu → ℝ) × (νv → ℝ) ↦
        ab.1 ⬝ᵥ reducedSource U μ α + ab.2 ⬝ᵥ reducedTarget V ν α) ''
          {ab | IsReducedDualFeasible C U V W ab.1 ab.2}) := rfl
/-- Any optimal solution of $(RD_\alpha)$ attains `reducedDualVal`. -/
theorem IsReducedDualOptimal.dotProduct_eq_reducedDualVal {a : νu → ℝ} {b : νv → ℝ}
    (hd : IsReducedDualOptimal C U V W μ ν α a b) :
    a ⬝ᵥ reducedSource U μ α + b ⬝ᵥ reducedTarget V ν α = reducedDualVal C U V W μ ν α := by
  have hSup := (isReducedDualOptimal_iff_linearProgramming.mp hd).dotProduct_eq_sSup
  rwa [reducedMarginals_def, sumElim_dotProduct_sumElim, ← dualObj_sumElim_image_eq] at hSup
/-- Reconstructed Kantorovich potentials `(U *ᵥ a, V *ᵥ b)` of any optimal reduced dual pair
`(a, b)` attain `reducedDualVal`. -/
theorem IsReducedDualOptimal.potentials_dotProduct_eq_reducedDualVal {a : νu → ℝ} {b : νv → ℝ}
    (hd : IsReducedDualOptimal C U V W μ ν α a b) :
    (U *ᵥ a) ⬝ᵥ paramSource μ α + (V *ᵥ b) ⬝ᵥ paramTarget ν α = reducedDualVal C U V W μ ν α := by
  rw [← dotProduct_reducedSource, ← dotProduct_reducedTarget, hd.dotProduct_eq_reducedDualVal]

/-- Exact equality between the subspace-form and coordinate-form reduced dual optimal values. -/
theorem reducedDualSubspaceVal_eq_reducedDualVal (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ)
    (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (α : κx ⊕ κy → ℝ) :
    reducedDualSubspaceVal C U V W μ ν α = reducedDualVal C U V W μ ν α := by
  rw [reducedDualSubspaceVal_def, reducedDualVal_def]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, isReducedDualSubspaceFeasible_iff,
    mem_dualSubspaceU_iff, mem_dualSubspaceV_iff,
    isReducedDualFeasible_iff_isSemiPrimalDualFeasible]
  refine ⟨fun ⟨_, _, ⟨⟨a, rfl⟩, ⟨b, rfl⟩, hSP⟩, hv⟩ ↦
      ⟨a, b, hSP, by rwa [dotProduct_reducedSource, dotProduct_reducedTarget]⟩,
    fun ⟨a, b, hSP, hv⟩ ↦
      ⟨U *ᵥ a, V *ᵥ b, ⟨⟨a, rfl⟩, ⟨b, rfl⟩, hSP⟩,
        by rwa [← dotProduct_reducedSource, ← dotProduct_reducedTarget]⟩⟩

end ReducedDual

section ReducedDuality
variable {κx κy ιx ιy νu νv ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [Fintype νu] [Fintype νv] [Fintype ρ] [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ} {W : Matrix (ιy × ιx) ρ ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}

/-- Weak duality between $(RP_\alpha)$ and $(RD_\alpha)$. -/
theorem reduced_weak_duality {p : ρ → ℝ} {a : νu → ℝ} {b : νv → ℝ}
    (hp : IsReducedPrimalFeasible U V W μ ν α p) (hd : IsReducedDualFeasible C U V W a b) :
    a ⬝ᵥ reducedSource U μ α + b ⬝ᵥ reducedTarget V ν α ≤ reducedCost W C ⬝ᵥ p := by
  simpa only [reducedMarginals_def, sumElim_dotProduct_sumElim] using
    LinearProgramming.weak_duality hp hd

/-- Strong LP duality for the reduced-order model: every primal optimal `p` of $(RP_\alpha)$
admits a dual optimal pair `(a, b)` of $(RD_\alpha)$ attaining equal objective value. -/
theorem exists_isReducedDualOptimal_of_isReducedPrimalOptimal {p : ρ → ℝ}
    (hp : IsReducedPrimalOptimal C U V W μ ν α p) :
    ∃ (a : νu → ℝ) (b : νv → ℝ), IsReducedDualOptimal C U V W μ ν α a b ∧
      a ⬝ᵥ reducedSource U μ α + b ⬝ᵥ reducedTarget V ν α = reducedCost W C ⬝ᵥ p := by
  obtain ⟨y, hy, hEq⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hp
  refine ⟨y ∘ Sum.inl, y ∘ Sum.inr, ?_, ?_⟩
  · rwa [isReducedDualOptimal_iff_linearProgramming, sumElim_comp_inl_inr]
  · rw [← sumElim_dotProduct_sumElim, sumElim_comp_inl_inr, ← reducedMarginals_def]; exact hEq

/-- Strong duality $I_R(\boldsymbol{\alpha}) = J_R(\boldsymbol{\alpha})$ whenever $(RP_\alpha)$
admits an optimal solution. -/
theorem reducedPrimalVal_eq_reducedDualVal_of_exists_optimal
    (h : ∃ p, IsReducedPrimalOptimal C U V W μ ν α p) :
    reducedPrimalVal C U V W μ ν α = reducedDualVal C U V W μ ν α := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨a, b, hd, hEq⟩ := exists_isReducedDualOptimal_of_isReducedPrimalOptimal hp
  rw [← hp.dotProduct_eq_reducedPrimalVal, ← hd.dotProduct_eq_reducedDualVal, hEq]

end ReducedDuality

/-! ### 5. Counterexample to the Literal Infimum in the Reduced Dual Display -/

section Erratum2

/-- Literal `\inf` expression as printed in the boxed reduced dual display of the source paper. -/
noncomputable def literalEqRDInfVal {κx κy ιx ιy νu νv ρ : Type*}
    [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy] [Fintype νu] [Fintype νv]
    [DecidableEq ιx] [DecidableEq ιy]
    (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) : ℝ :=
  sInf ((fun ab : (νu → ℝ) × (νv → ℝ) ↦
    ab.1 ⬝ᵥ reducedSource U μ α + ab.2 ⬝ᵥ reducedTarget V ν α) ''
      {ab | IsReducedDualFeasible C U V W ab.1 ab.2})
theorem literalEqRDInfVal_def {κx κy ιx ιy νu νv ρ : Type*}
    [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy] [Fintype νu] [Fintype νv]
    [DecidableEq ιx] [DecidableEq ιy]
    (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    literalEqRDInfVal C U V W μ ν α =
      sInf ((fun ab : (νu → ℝ) × (νv → ℝ) ↦
        ab.1 ⬝ᵥ reducedSource U μ α + ab.2 ⬝ᵥ reducedTarget V ν α) ''
          {ab | IsReducedDualFeasible C U V W ab.1 ab.2}) := rfl

/-- Genuine reduced-order OT instance on `Fin 2` (with probability marginals, parameter in
`paramSet`, nonnegative quadratic cost, primal basis formed by an optimal transport snapshot, and
constant-vector augmented dual bases `dualBasisWithOnes` of optimal Kantorovich snapshots) on which
the reduced dual objective image is unbounded below, `literalEqRDInfVal ≠ reducedPrimalVal`, and
`reducedDualVal = reducedPrimalVal`. -/
theorem erratum_eq_RD_inf_counterexample :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ)
      (μ : Fin 1 → Fin 2 → ℝ) (ν : Fin 1 → Fin 2 → ℝ) (α : Fin 1 ⊕ Fin 1 → ℝ)
      (πstar : Fin 2 × Fin 2 → ℝ) (φstar ψstar : Fin 2 → ℝ),
      (∀ k, IsProbDist (μ k)) ∧ (∀ l, IsProbDist (ν l)) ∧ α ∈ paramSet (Fin 1) (Fin 1) ∧
      (∀ i j, 0 ≤ C i j) ∧ IsHFPrimalOptimal C μ ν α πstar ∧
      IsHFDualOptimal C μ ν α φstar ψstar ∧
      (let W := colMatrix (fun _ : Fin 1 ↦ πstar)
       let U := dualBasisWithOnes (fun _ : Fin 1 ↦ φstar)
       let V := dualBasisWithOnes (fun _ : Fin 1 ↦ ψstar)
       (∃ p, IsReducedPrimalOptimal C U V W μ ν α p) ∧
       0 < reducedPrimalVal C U V W μ ν α ∧
       ¬ BddBelow ((fun ab : ((Fin 1 ⊕ Unit) → ℝ) × ((Fin 1 ⊕ Unit) → ℝ) ↦
           ab.1 ⬝ᵥ reducedSource U μ α + ab.2 ⬝ᵥ reducedTarget V ν α) ''
             {ab | IsReducedDualFeasible C U V W ab.1 ab.2}) ∧
       literalEqRDInfVal C U V W μ ν α ≠ reducedPrimalVal C U V W μ ν α ∧
       reducedDualVal C U V W μ ν α = reducedPrimalVal C U V W μ ν α) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let μ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let ν : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let α : Fin 1 ⊕ Fin 1 → ℝ := fun _ ↦ 1
  let Pstar : Matrix (Fin 2) (Fin 2) ℝ := indepPlan ![1, 0] ![0, 1]
  let πstar : Fin 2 × Fin 2 → ℝ := Matrix.vecCol Pstar
  let φstar : Fin 2 → ℝ := ![0, -1]
  let ψstar : Fin 2 → ℝ := ![0, 1]
  have hp0 : IsProbDist (![1, 0] : Fin 2 → ℝ) :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have hq0 : IsProbDist (![0, 1] : Fin 2 → ℝ) :=
    isProbDist_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have hμ : ∀ k, IsProbDist (μ k) := fun _ ↦ hp0
  have hν : ∀ l, IsProbDist (ν l) := fun _ ↦ hq0
  have hα : α ∈ paramSet (Fin 1) (Fin 1) := ⟨fun _ ↦ zero_le_one, by simp [α], by simp [α]⟩
  have hC : ∀ i j, 0 ≤ C i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C]
  have hsrc : paramSource μ α = ![1, 0] := by ext i; fin_cases i <;> simp [μ, α]
  have htgt : paramTarget ν α = ![0, 1] := by ext j; fin_cases j <;> simp [ν, α]
  have hPfeas : IsHFPrimalFeasible μ ν α πstar := by
    rw [isHFPrimalFeasible_vecCol_iff, hsrc, htgt]
    exact isMatrixTransportPlan_indepPlan hp0 hq0
  have hDfeas : IsHFDualFeasible C φstar ψstar := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [C, φstar, ψstar]
  have hCostP : Matrix.vecCol C ⬝ᵥ πstar = 1 := by
    rw [← frobeniusInner_eq_vecCol_dotProduct, frobeniusInner_def]
    simp [Fin.sum_univ_two, C, Pstar]
  have hObjD : φstar ⬝ᵥ paramSource μ α + ψstar ⬝ᵥ paramTarget ν α = 1 := by
    rw [hsrc, htgt]; simp [dotProduct, Fin.sum_univ_two, φstar, ψstar]
  have hPopt : IsHFPrimalOptimal C μ ν α πstar :=
    ⟨hPfeas, fun π' hπ' ↦ by linarith [hf_weak_duality hπ' hDfeas]⟩
  have hDopt : IsHFDualOptimal C μ ν α φstar ψstar :=
    ⟨hDfeas, fun φ' ψ' hd' ↦ by linarith [hf_weak_duality hPfeas hd']⟩
  let W : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ := colMatrix (fun _ ↦ πstar)
  let U : Matrix (Fin 2) (Fin 1 ⊕ Unit) ℝ := dualBasisWithOnes (fun _ ↦ φstar)
  let V : Matrix (Fin 2) (Fin 1 ⊕ Unit) ℝ := dualBasisWithOnes (fun _ ↦ ψstar)
  have hWnn : ∀ q r, 0 ≤ W q r := fun q _ ↦ by
    simpa only [W, colMatrix_apply] using hPfeas.nonneg q
  have hWp1 : W *ᵥ (![1] : Fin 1 → ℝ) = πstar := by ext q; simp [W, Matrix.mulVec, dotProduct]
  have hSPfeas : IsSemiPrimalFeasible W μ ν α (![1] : Fin 1 → ℝ) := by
    refine ⟨?_, fun i ↦ by fin_cases i; norm_num⟩
    rw [← Matrix.mulVec_mulVec, hWp1]
    exact (isHFPrimalFeasible_iff_linearProgramming.mp hPfeas).mulVec_eq
  have hRPfeas : IsReducedPrimalFeasible U V W μ ν α (![1] : Fin 1 → ℝ) :=
    hSPfeas.isReducedPrimalFeasible
  have hrc1 : reducedCost W C ⬝ᵥ (![1] : Fin 1 → ℝ) = 1 := by
    rw [reducedCost_dotProduct, hWp1, hCostP]
  have hU1 : U *ᵥ Sum.elim (![1] : Fin 1 → ℝ) 0 = φstar := by
    ext i; simp [U, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hV1 : V *ᵥ Sum.elim (![1] : Fin 1 → ℝ) 0 = ψstar := by
    ext j; simp [V, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hRDstar : IsReducedDualFeasible C U V W (Sum.elim ![1] 0) (Sum.elim ![1] 0) := by
    rw [isReducedDualFeasible_iff_isSemiPrimalDualFeasible, hU1, hV1]
    exact hDfeas.isSemiPrimalDualFeasible hWnn
  have hRDstar_obj : Sum.elim (![1] : Fin 1 → ℝ) 0 ⬝ᵥ reducedSource U μ α +
      Sum.elim (![1] : Fin 1 → ℝ) 0 ⬝ᵥ reducedTarget V ν α = 1 := by
    rw [dotProduct_reducedSource, dotProduct_reducedTarget, hU1, hV1, hObjD]
  have hRPopt : IsReducedPrimalOptimal C U V W μ ν α (![1] : Fin 1 → ℝ) :=
    ⟨hRPfeas, fun _ hp' ↦ by linarith [reduced_weak_duality hp' hRDstar]⟩
  have hRPval : reducedPrimalVal C U V W μ ν α = 1 := by
    rw [← hRPopt.dotProduct_eq_reducedPrimalVal, hrc1]
  have hNotBdd : ¬ BddBelow ((fun ab : ((Fin 1 ⊕ Unit) → ℝ) × ((Fin 1 ⊕ Unit) → ℝ) ↦
      ab.1 ⬝ᵥ reducedSource U μ α + ab.2 ⬝ᵥ reducedTarget V ν α) ''
        {ab | IsReducedDualFeasible C U V W ab.1 ab.2}) := by
    rintro ⟨B, hB⟩
    let t : ℝ := max 0 (1 - B)
    let atVec : Fin 1 ⊕ Unit → ℝ := Sum.elim 0 (fun _ ↦ -t)
    have hUt : U *ᵥ atVec = fun _ ↦ -t := by
      ext i; simp [U, atVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hVt : V *ᵥ (0 : Fin 1 ⊕ Unit → ℝ) = 0 := Matrix.mulVec_zero V
    have hHFt : IsHFDualFeasible C (U *ᵥ atVec) (V *ᵥ 0) := fun i j ↦ by
      rw [hUt, hVt, Pi.zero_apply, add_zero]; linarith [le_max_left 0 (1 - B), hC i j]
    have hRDt : IsReducedDualFeasible C U V W atVec 0 :=
      isReducedDualFeasible_iff_isSemiPrimalDualFeasible.mpr (hHFt.isSemiPrimalDualFeasible hWnn)
    have hObjt : atVec ⬝ᵥ reducedSource U μ α + (0 : Fin 1 ⊕ Unit → ℝ) ⬝ᵥ reducedTarget V ν α =
        -t := by
      rw [dotProduct_reducedSource, zero_dotProduct, add_zero, hUt, hsrc]
      simp [dotProduct, Fin.sum_univ_two]
    linarith [hB ⟨(atVec, 0), hRDt, hObjt⟩, le_max_right 0 (1 - B)]
  have hInf0 : literalEqRDInfVal C U V W μ ν α = 0 := by
    rw [literalEqRDInfVal_def, Real.sInf_of_not_bddBelow hNotBdd]
  refine ⟨C, μ, ν, α, πstar, φstar, ψstar, hμ, hν, hα, hC, hPopt, hDopt,
    ⟨![1], hRPopt⟩, by linarith [hRPval], hNotBdd, ?_,
    (reducedPrimalVal_eq_reducedDualVal_of_exists_optimal ⟨![1], hRPopt⟩).symm⟩
  rw [hInf0, hRPval]; exact zero_ne_one

end Erratum2

end Papers.arxiv_2604_09325
