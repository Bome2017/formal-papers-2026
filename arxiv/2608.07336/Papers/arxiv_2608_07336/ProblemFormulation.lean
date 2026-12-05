module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, Tatiana Tatarenko,
   "Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic
   Programming", arXiv:2608.07336 (v1), https://arxiv.org/abs/2608.07336v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Toeplitz.PosSemidef
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Problem Formulation, Joint KKT Characterization, and Augmented Game (`arXiv:2608.07336v1`)

Formalization in Lean under standard Lean axioms of Section 2 and the joint Karush–Kuhn–Tucker
characterization opening Section 3 of Alberto Bemporad and Tatiana Tatarenko, *Solving Monotone
Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic Programming*
(`arXiv:2608.07336v1`, `main.tex`, lines 98–215).

## Main declarations

In `namespace Papers.arxiv_2608_07336`:
- `playerSlice`, `updatePlayer`, `norm_updatePlayer_sub_self`.
- `lqPlayerCost`, `sharedConstraintSet`, `isConvexPolyhedron_sharedConstraintSet`, `pseudogradMat`,
  `pseudogradVec`, `pseudogradient`, `symPart_apply`, `isSymm_symPart`,
  `dotProduct_symPart_mulVec`, `lipschitzWith_pseudogradient`.
- `IsMonotonePseudograd`, `isMonotonePseudograd_iff_dotProduct_nonneg`,
  `isMonotonePseudograd_iff_posSemidef_symPart`,
  `isMonotonePseudograd_iff_isMonotoneOperatorOn`, `playerDiagBlock`,
  `posSemidef_playerDiagBlock`, `lqPlayerCost_updatePlayer_sub`,
  `lqPlayerCost_sub_updatePlayer_le`, `convexOn_lqPlayerCost_unilateral`.
- `IsGNE`, `IsAppGNE`, `IsVGNE`, `IsVGNE.isGNE`, `isAppGNE_of_forall_inner_pseudogradient_le`.
- `IsJointKKT`, `isVGNE_iff_exists_isJointKKT`.
- `lqPlayerLagrangian`, `dualPlayerCost`, `orthantClip`, `packPrimalDual`, `unpackPrimalDual`,
  `primalDualLinearIsometryEquiv`, `augConstraintSet`, `augPseudogradMat`, `augPseudogradMat_def`,
  `augPseudogradient`, `isMonotoneOperatorOn_augPseudogradient`, `lipschitzWith_augPseudogradient`,
  `hilbertProjection_augConstraintSet_packPrimalDual`,
  `isVariationalInequalitySol_augConstraintSet_packPrimalDual_iff_isJointKKT`,
  `exists_isGNE_not_isVGNE_nonPotential`.

## Source correspondence

Anchored to `main.tex` (lines 98–215):
- `\label{eq:QPi}`: `playerSlice`, `updatePlayer`, `lqPlayerCost`.
- `\label{eq:XX}`: `sharedConstraintSet`, `convex_sharedConstraintSet`,
  `isClosed_sharedConstraintSet`, `isComplete_sharedConstraintSet`,
  `isConvexPolyhedron_sharedConstraintSet`.
- `\label{eq:pseudo-gradient}`, `\label{eq:Gg_assembly}`: `pseudogradMat`, `pseudogradVec`,
  `pseudogradient`, `symPart_apply`, `isSymm_symPart`, `dotProduct_symPart_mulVec`,
  `lipschitzWith_pseudogradient`, `continuous_pseudogradient`.
- `\label{assum:mon}`: `IsMonotonePseudograd`, `isMonotonePseudograd_iff_dotProduct_nonneg`,
  `isMonotonePseudograd_iff_posSemidef_symPart`, `isMonotonePseudograd_iff_isMonotoneOperatorOn`,
  `playerDiagBlock`, `posSemidef_playerDiagBlock`, `lqPlayerCost_updatePlayer_sub`,
  `lqPlayerCost_sub_updatePlayer_le`, `convexOn_lqPlayerCost_unilateral`.
- `\label{def:appGNE}`, `\label{eq:VI}`: `IsGNE`, `IsAppGNE`, `isAppGNE_zero_iff_isGNE`,
  `IsAppGNE.mono`, `IsVGNE`, `IsVGNE.isGNE`, `isAppGNE_of_forall_inner_pseudogradient_le`,
  `exists_isGNE_not_isVGNE_nonPotential`.
- `\label{sec:extragradient}`, `\label{eq:extragradient_aug}`: `lqPlayerLagrangian`,
  `dualPlayerCost`, `orthantClip`, `packPrimalDual`, `unpackPrimalDual`,
  `primalDualLinearIsometryEquiv`, `augConstraintSet`, `augPseudogradMat`, `augPseudogradMat_def`,
  `augPseudogradient`, `isMonotoneOperatorOn_augPseudogradient`, `lipschitzWith_augPseudogradient`,
  `hilbertProjection_augConstraintSet_packPrimalDual`,
  `isVariationalInequalitySol_augConstraintSet_packPrimalDual_iff_isJointKKT`.
- `\label{eq:KKT}`: `IsJointKKT`, `isVGNE_iff_exists_isJointKKT`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped InnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2608_07336

open GameTheory

/-! ### 1. Player Slices and Unilateral Strategy Replacement -/

section PlayerSlices
variable {ι : Type*} {ν : ι → Type*}

/-- Coordinate block $x_i \in \mathbb{R}^{n_i}$ of player `i` in a joint profile `x`. -/
def playerSlice (x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι) : EuclideanSpace ℝ (ν i) :=
  WithLp.toLp 2 (fun j ↦ x.ofLp ⟨i, j⟩)
theorem playerSlice_def (x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι) :
    playerSlice x i = WithLp.toLp 2 (fun j ↦ x.ofLp ⟨i, j⟩) := by rfl
@[simp, grind =] theorem ofLp_playerSlice (x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι) (j : ν i) :
    (playerSlice x i).ofLp j = x.ofLp ⟨i, j⟩ := by rfl
private lemma playerSlice_sub (x y : EuclideanSpace ℝ (Σ k, ν k)) (i : ι) :
    playerSlice (x - y) i = playerSlice x i - playerSlice y i := rfl

/-- Unilateral strategy replacement $(z_i, x_{-i})$ substituting `zi : EuclideanSpace ℝ (ν i)` for
player `i`'s block in `x : EuclideanSpace ℝ (Σ k, ν k)` while keeping other blocks unchanged. -/
noncomputable def updatePlayer (x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι)
    (zi : EuclideanSpace ℝ (ν i)) : EuclideanSpace ℝ (Σ k, ν k) := by
  classical
  exact WithLp.toLp 2 (fun p ↦ Function.update (fun k j ↦ x.ofLp ⟨k, j⟩) i zi.ofLp p.1 p.2)
theorem updatePlayer_def (x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι) (zi : EuclideanSpace ℝ (ν i)) :
    updatePlayer x i zi = by
      classical
      exact WithLp.toLp 2
        (fun p ↦ Function.update (fun k j ↦ x.ofLp ⟨k, j⟩) i zi.ofLp p.1 p.2) := by rfl

@[simp, grind =] theorem ofLp_updatePlayer_same (x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι)
    (zi : EuclideanSpace ℝ (ν i)) (j : ν i) : (updatePlayer x i zi).ofLp ⟨i, j⟩ = zi.ofLp j := by
  classical exact congrFun (Function.update_self i zi.ofLp (fun k j' ↦ x.ofLp ⟨k, j'⟩)) j

@[simp, grind =] theorem ofLp_updatePlayer_of_ne (x : EuclideanSpace ℝ (Σ k, ν k)) {i : ι}
    (zi : EuclideanSpace ℝ (ν i)) {p : Σ k, ν k} (hp : p.1 ≠ i) :
    (updatePlayer x i zi).ofLp p = x.ofLp p := by
  classical
  rcases p with ⟨k, j⟩
  exact congrFun (Function.update_of_ne hp zi.ofLp (fun k' j' ↦ x.ofLp ⟨k', j'⟩)) j

@[simp, grind =] theorem playerSlice_updatePlayer_same (x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι)
    (zi : EuclideanSpace ℝ (ν i)) : playerSlice (updatePlayer x i zi) i = zi := by ext j; simp

@[simp, grind =] theorem playerSlice_updatePlayer_of_ne (x : EuclideanSpace ℝ (Σ k, ν k))
    {i k : ι} (zi : EuclideanSpace ℝ (ν i)) (hk : k ≠ i) :
    playerSlice (updatePlayer x i zi) k = playerSlice x k := by ext j; simp [hk]

@[simp, grind =] theorem updatePlayer_playerSlice (x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι) :
    updatePlayer x i (playerSlice x i) = x := by
  ext ⟨k, j⟩; classical
  by_cases hk : k = i
  · subst hk; simp
  · exact ofLp_updatePlayer_of_ne x (playerSlice x i) hk

@[simp, grind =] theorem updatePlayer_updatePlayer (x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι)
    (z₁ z₂ : EuclideanSpace ℝ (ν i)) :
    updatePlayer (updatePlayer x i z₁) i z₂ = updatePlayer x i z₂ := by
  ext ⟨k, j⟩; classical
  by_cases hk : k = i
  · subst hk; simp
  · rw [ofLp_updatePlayer_of_ne _ z₂ hk, ofLp_updatePlayer_of_ne _ z₁ hk,
      ofLp_updatePlayer_of_ne _ z₂ hk]

end PlayerSlices

section PlayerSlicesNorm
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]

/-- Euclidean inner product with `updatePlayer x i zi - x` localizes to player `i`'s slice. -/
theorem inner_updatePlayer_sub_self (y x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι)
    (zi : EuclideanSpace ℝ (ν i)) :
    inner ℝ y (updatePlayer x i zi - x) = inner ℝ (playerSlice y i) (zi - playerSlice x i) := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp
  · intro k _ hk; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (⟨k, j⟩ : Σ l, ν l).1 ≠ i := hk
    simp [ofLp_updatePlayer_of_ne x zi hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma inner_self_sub_updatePlayer (y x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι)
    (zi : EuclideanSpace ℝ (ν i)) :
    inner ℝ y (x - updatePlayer x i zi) = inner ℝ (playerSlice y i) (playerSlice x i - zi) := by
  rw [show x - updatePlayer x i zi = -(updatePlayer x i zi - x) from (neg_sub _ _).symm,
    show playerSlice x i - zi = -(zi - playerSlice x i) from (neg_sub _ _).symm,
    inner_neg_right, inner_neg_right, inner_updatePlayer_sub_self]

/-- Euclidean norm preservation under unilateral strategy replacement:
`‖updatePlayer x i zi - x‖ = ‖zi - playerSlice x i‖`. -/
@[simp, grind =] theorem norm_updatePlayer_sub_self (x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι)
    (zi : EuclideanSpace ℝ (ν i)) : ‖updatePlayer x i zi - x‖ = ‖zi - playerSlice x i‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_updatePlayer_sub_self,
    playerSlice_sub, playerSlice_updatePlayer_same]

end PlayerSlicesNorm

/-! ### 2. Local Costs, Shared Polyhedral Constraints, and Affine Pseudogradient -/

section CostsAndConstraints
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]

private lemma transpose_mulVec_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : α → ℝ) (w : β → ℝ) : (Mᵀ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (M *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- Player `i`'s local quadratic cost $J_i(x) = \frac{1}{2} x^\top Q^{(i)} x + (c^{(i)})^\top x$. -/
noncomputable def lqPlayerCost (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (c : ∀ _ : ι, (Σ k, ν k) → ℝ) (i : ι) (x : EuclideanSpace ℝ (Σ k, ν k)) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q i *ᵥ x.ofLp)) + c i ⬝ᵥ x.ofLp
theorem lqPlayerCost_def (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (c : ∀ _ : ι, (Σ k, ν k) → ℝ) (i : ι) (x : EuclideanSpace ℝ (Σ k, ν k)) :
    lqPlayerCost Q c i x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q i *ᵥ x.ofLp)) + c i ⬝ᵥ x.ofLp := by rfl

/-- Shared affine constraint set $\mathcal{X} = \{x \in \mathbb{R}^n : A x \le b,\; E x = e\}$. -/
def sharedConstraintSet {μ κ : Type*} (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) : Set (EuclideanSpace ℝ (Σ k, ν k)) :=
  {x | (∀ j, (A *ᵥ x.ofLp) j ≤ b j) ∧ E *ᵥ x.ofLp = e}
theorem sharedConstraintSet_def {μ κ : Type*} (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    sharedConstraintSet A b E e =
      {x | (∀ j, (A *ᵥ x.ofLp) j ≤ b j) ∧ E *ᵥ x.ofLp = e} := by rfl
@[simp, grind =] theorem mem_sharedConstraintSet_iff {μ κ : Type*} {A : Matrix μ (Σ k, ν k) ℝ}
    {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ} {x : EuclideanSpace ℝ (Σ k, ν k)} :
    x ∈ sharedConstraintSet A b E e ↔
      (∀ j, (A *ᵥ x.ofLp) j ≤ b j) ∧ E *ᵥ x.ofLp = e := by exact Iff.rfl

private noncomputable def rowAffineMap {α : Type*} [Fintype α] (r : α → ℝ) (d : ℝ) :
    EuclideanSpace ℝ α →ᴬ[ℝ] ℝ :=
  (innerSL ℝ (WithLp.toLp 2 r)).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ α) d
private lemma rowAffineMap_apply {α : Type*} [Fintype α] (r : α → ℝ) (d : ℝ)
    (x : EuclideanSpace ℝ α) : rowAffineMap r d x = r ⬝ᵥ x.ofLp - d := by
  simp [rowAffineMap, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma sharedConstraintSet_eq_inter {μ κ : Type*} (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    sharedConstraintSet A b E e = (⋂ j : μ, rowAffineMap (A j) (b j) ⁻¹' Iic 0) ∩
      (⋂ r : κ, rowAffineMap (E r) (e r) ⁻¹' {0}) := by
  ext x; simp only [mem_sharedConstraintSet_iff, mem_inter_iff, mem_iInter, mem_preimage, mem_Iic,
    mem_singleton_iff, rowAffineMap_apply, sub_nonpos, sub_eq_zero, funext_iff]; rfl

/-- Convexity of `sharedConstraintSet A b E e`. -/
theorem convex_sharedConstraintSet {μ κ : Type*} (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) : Convex ℝ (sharedConstraintSet A b E e) := by
  rw [sharedConstraintSet_eq_inter]
  exact (convex_iInter fun j ↦
      (convex_Iic 0).affine_preimage (rowAffineMap (A j) (b j)).toAffineMap).inter
    (convex_iInter fun r ↦
      (convex_singleton 0).affine_preimage (rowAffineMap (E r) (e r)).toAffineMap)

/-- Closedness of `sharedConstraintSet A b E e`. -/
theorem isClosed_sharedConstraintSet {μ κ : Type*} (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) : IsClosed (sharedConstraintSet A b E e) := by
  rw [sharedConstraintSet_eq_inter]
  exact (isClosed_iInter fun j ↦ isClosed_Iic.preimage (rowAffineMap (A j) (b j)).continuous).inter
    (isClosed_iInter fun r ↦ isClosed_singleton.preimage (rowAffineMap (E r) (e r)).continuous)

/-- Completeness of `sharedConstraintSet A b E e`. -/
theorem isComplete_sharedConstraintSet {μ κ : Type*} (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) : IsComplete (sharedConstraintSet A b E e) :=
  (isClosed_sharedConstraintSet A b E e).isComplete

/-- For finite constraint index types, `sharedConstraintSet A b E e` is a convex polyhedron. -/
theorem isConvexPolyhedron_sharedConstraintSet {μ κ : Type*} [Finite μ] [Finite κ]
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    TauCeti.IsConvexPolyhedron (sharedConstraintSet A b E e) := by
  let g : μ ⊕ κ ⊕ κ → (EuclideanSpace ℝ (Σ k, ν k) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun j ↦ rowAffineMap (A j) (b j))
      (Sum.elim (fun r ↦ rowAffineMap (E r) (e r)) (fun r ↦ rowAffineMap (-E r) (-e r)))
  have hset : sharedConstraintSet A b E e = {x | ∀ idx : μ ⊕ κ ⊕ κ, g idx x ≤ 0} := by
    ext x; simp only [mem_sharedConstraintSet_iff, mem_ofPred_eq, Sum.forall, g, Sum.elim_inl,
      Sum.elim_inr, rowAffineMap_apply, neg_dotProduct, sub_neg_eq_add, sub_nonpos, funext_iff]
    change ((∀ j, (A *ᵥ x.ofLp) j ≤ b j) ∧ ∀ r, (E *ᵥ x.ofLp) r = e r) ↔
      (∀ j, (A *ᵥ x.ofLp) j ≤ b j) ∧ (∀ r, (E *ᵥ x.ofLp) r ≤ e r) ∧ ∀ r, -(E *ᵥ x.ofLp) r + e r ≤ 0
    refine ⟨fun ⟨hA, hE⟩ ↦ ⟨hA, fun r ↦ (hE r).le, fun r ↦ by linarith [hE r]⟩,
      fun ⟨hA, hE₁, hE₂⟩ ↦ ⟨hA, fun r ↦ le_antisymm (hE₁ r) (by linarith [hE₂ r])⟩⟩
  rw [hset]; exact TauCeti.isConvexPolyhedron_setOf_forall g

end CostsAndConstraints

section PseudogradientAndNorms

/-- Assembled pseudogradient matrix $F$ with player row blocks $F_{i,:} = Q^{(i)}_{i,:}$. -/
def pseudogradMat {ι : Type*} {ν : ι → Type*}
    (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ) : Matrix (Σ k, ν k) (Σ k, ν k) ℝ :=
  Matrix.of fun p q ↦ Q p.1 p q
theorem pseudogradMat_def {ι : Type*} {ν : ι → Type*}
    (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ) :
    pseudogradMat Q = Matrix.of fun p q ↦ Q p.1 p q := by rfl
@[simp, grind =] theorem pseudogradMat_apply {ι : Type*} {ν : ι → Type*}
    (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (p q : Σ k, ν k) :
    pseudogradMat Q p q = Q p.1 p q := by rfl

/-- Assembled pseudogradient constant term $f \in \mathbb{R}^n$ with $f_i = c^{(i)}_i$. -/
def pseudogradVec {ι : Type*} {ν : ι → Type*}
    (c : ∀ _ : ι, (Σ k, ν k) → ℝ) : (Σ k, ν k) → ℝ := fun p ↦ c p.1 p
theorem pseudogradVec_def {ι : Type*} {ν : ι → Type*} (c : ∀ _ : ι, (Σ k, ν k) → ℝ) :
    pseudogradVec c = fun p ↦ c p.1 p := by rfl
@[simp, grind =] theorem pseudogradVec_apply {ι : Type*} {ν : ι → Type*}
    (c : ∀ _ : ι, (Σ k, ν k) → ℝ) (p : Σ k, ν k) : pseudogradVec c p = c p.1 p := by rfl

/-- Affine pseudogradient mapping $\phi(x) = F x + f$ on `EuclideanSpace ℝ (Σ k, ν k)`. -/
def pseudogradient {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) : EuclideanSpace ℝ (Σ k, ν k) :=
  WithLp.toLp 2 (F *ᵥ x.ofLp + f)
theorem pseudogradient_def {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ) (x : EuclideanSpace ℝ (Σ k, ν k)) :
    pseudogradient F f x = WithLp.toLp 2 (F *ᵥ x.ofLp + f) := by rfl
@[simp, grind =] theorem ofLp_pseudogradient {ι : Type*} [Fintype ι] {ν : ι → Type*}
    [∀ i, Fintype (ν i)] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) : (pseudogradient F f x).ofLp = F *ᵥ x.ofLp + f := by rfl

private lemma pseudogradient_sub_pseudogradient {ι : Type*} [Fintype ι] {ν : ι → Type*}
    [∀ i, Fintype (ν i)] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (x y : EuclideanSpace ℝ (Σ k, ν k)) :
    pseudogradient F f x - pseudogradient F f y = WithLp.toLp 2 (F *ᵥ (x - y).ofLp) := by
  change WithLp.toLp 2 ((F *ᵥ x.ofLp + f) - (F *ᵥ y.ofLp + f)) = _
  rw [add_sub_add_right_eq_sub, ← mulVec_sub]; rfl

/-- Entrywise formula for `Matrix.symPart M`. -/
theorem symPart_apply {α : Type*} (M : Matrix α α ℝ) (i j : α) :
    Matrix.symPart M i j = (1 / 2 : ℝ) * (M i j + M j i) := by
  simp [Matrix.symPart_def]

/-- The symmetric part `Matrix.symPart M` of any real square matrix is symmetric. -/
theorem isSymm_symPart {α : Type*} (M : Matrix α α ℝ) : (Matrix.symPart M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.symPart_transpose]

/-- Quadratic forms of `Matrix.symPart M` and `M` coincide on every vector `v : α → ℝ`. -/
theorem dotProduct_symPart_mulVec {α : Type*} [Fintype α] (M : Matrix α α ℝ) (v : α → ℝ) :
    v ⬝ᵥ (Matrix.symPart M *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
  have htr : v ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
    rw [dotProduct_comm, transpose_mulVec_dotProduct]
  rw [Matrix.symPart_def, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, htr,
    smul_eq_mul]
  ring

/-- Global Lipschitz bound $\|\phi(x) - \phi(y)\|_2 \le \|F\|_2 \|x - y\|_2$ for
`pseudogradient`. -/
theorem lipschitzWith_pseudogradient {ι : Type*} [Fintype ι] {ν : ι → Type*}
    [∀ i, Fintype (ν i)] [DecidableEq (Σ k, ν k)]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (x y : EuclideanSpace ℝ (Σ k, ν k)) :
    ‖pseudogradient F f x - pseudogradient F f y‖ ≤ Matrix.spectralNorm F * ‖x - y‖ := by
  rw [pseudogradient_sub_pseudogradient]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm F (x - y)

/-- Continuity of the affine pseudogradient `pseudogradient F f`. -/
theorem continuous_pseudogradient {ι : Type*} [Fintype ι] {ν : ι → Type*}
    [∀ i, Fintype (ν i)] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ) :
    Continuous (pseudogradient F f) := by
  classical
  refine (lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_).continuous
    (K := Real.toNNReal (Matrix.spectralNorm F))
  simpa [dist_eq_norm,
    Real.coe_toNNReal (Matrix.spectralNorm F) (Matrix.spectralNorm_nonneg F)] using
    lipschitzWith_pseudogradient F f x y

end PseudogradientAndNorms

/-! ### 3. Monotone Pseudogradient Assumption and Unilateral Convexity -/

section MonotonePseudogradient

/-- Monotonicity of an affine mapping $x \mapsto F x + f$ on `EuclideanSpace ℝ α`:
$\langle (F x + f) - (F y + f),\, x - y \rangle \ge 0$ for all $x, y \in \mathbb{R}^\alpha$. -/
def IsMonotonePseudograd {α : Type*} [Fintype α] (F : Matrix α α ℝ) (f : α → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ α,
    0 ≤ inner ℝ (WithLp.toLp 2 (F *ᵥ x.ofLp + f) - WithLp.toLp 2 (F *ᵥ y.ofLp + f)) (x - y)
theorem isMonotonePseudograd_def {α : Type*} [Fintype α] (F : Matrix α α ℝ) (f : α → ℝ) :
    IsMonotonePseudograd F f = (∀ x y : EuclideanSpace ℝ α,
      0 ≤ inner ℝ (WithLp.toLp 2 (F *ᵥ x.ofLp + f) - WithLp.toLp 2 (F *ᵥ y.ofLp + f))
        (x - y)) := by rfl
@[simp, grind =] theorem isMonotonePseudograd_iff {α : Type*} [Fintype α] {F : Matrix α α ℝ}
    {f : α → ℝ} : IsMonotonePseudograd F f ↔ ∀ x y : EuclideanSpace ℝ α,
      0 ≤ inner ℝ (WithLp.toLp 2 (F *ᵥ x.ofLp + f) - WithLp.toLp 2 (F *ᵥ y.ofLp + f))
        (x - y) := by exact Iff.rfl

/-- `IsMonotonePseudograd F f` holds if and only if $v^\top F v \ge 0$ for every `v : α → ℝ`. -/
theorem isMonotonePseudograd_iff_dotProduct_nonneg {α : Type*} [Fintype α]
    (F : Matrix α α ℝ) (f : α → ℝ) :
    IsMonotonePseudograd F f ↔ ∀ v : α → ℝ, 0 ≤ v ⬝ᵥ (F *ᵥ v) := by
  have hdiff : ∀ x y : EuclideanSpace ℝ α,
      inner ℝ (WithLp.toLp 2 (F *ᵥ x.ofLp + f) - WithLp.toLp 2 (F *ᵥ y.ofLp + f)) (x - y) =
        (x - y).ofLp ⬝ᵥ (F *ᵥ (x - y).ofLp) := fun x y ↦ by
    have hsub : WithLp.toLp 2 (F *ᵥ x.ofLp + f) - WithLp.toLp 2 (F *ᵥ y.ofLp + f) =
        WithLp.toLp 2 (F *ᵥ (x - y).ofLp) := by
      change WithLp.toLp 2 ((F *ᵥ x.ofLp + f) - (F *ᵥ y.ofLp + f)) = _
      rw [add_sub_add_right_eq_sub, ← mulVec_sub]; rfl
    rw [hsub, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]
  refine ⟨fun h v ↦ ?_, fun hv x y ↦ ?_⟩
  · have h0 := h (WithLp.toLp 2 v) 0; rw [hdiff] at h0; simpa using h0
  · rw [hdiff]; exact hv (x - y).ofLp

/-- `IsMonotonePseudograd F f` holds if and only if `(Matrix.symPart F).PosSemidef`. -/
theorem isMonotonePseudograd_iff_posSemidef_symPart {α : Type*} [Fintype α]
    (F : Matrix α α ℝ) (f : α → ℝ) :
    IsMonotonePseudograd F f ↔ (Matrix.symPart F).PosSemidef := by
  rw [isMonotonePseudograd_iff_dotProduct_nonneg, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨Matrix.isHermitian_symPart F, fun v ↦ ?_⟩, fun ⟨_, h⟩ v ↦ ?_⟩ <;>
    simpa [star_trivial, dotProduct_symPart_mulVec] using h v

/-- If `IsMonotonePseudograd F f` holds, `pseudogradient F f` is monotone on any subset `K`. -/
theorem IsMonotonePseudograd.isMonotoneOperatorOn {ι : Type*} [Fintype ι] {ν : ι → Type*}
    [∀ i, Fintype (ν i)] {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    (h : IsMonotonePseudograd F f) (K : Set (EuclideanSpace ℝ (Σ k, ν k))) :
    IsMonotoneOperatorOn K (pseudogradient F f) := fun x _ y _ ↦ h x y

/-- `IsMonotonePseudograd F f` is equivalent to `IsMonotoneOperatorOn Set.univ` for
`pseudogradient F f`. -/
theorem isMonotonePseudograd_iff_isMonotoneOperatorOn {ι : Type*} [Fintype ι] {ν : ι → Type*}
    [∀ i, Fintype (ν i)] (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ) :
    IsMonotonePseudograd F f ↔ IsMonotoneOperatorOn Set.univ (pseudogradient F f) := by
  simp [IsMonotonePseudograd, isMonotoneOperatorOn_iff, pseudogradient_def]

end MonotonePseudogradient

section UnilateralIncrement

/-- Player `i`'s own diagonal Hessian block $Q^{(i)}_{ii} \in \mathbb{R}^{n_i \times n_i}$. -/
def playerDiagBlock {ι : Type*} {ν : ι → Type*}
    (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (i : ι) : Matrix (ν i) (ν i) ℝ :=
  Matrix.of fun j k ↦ Q i ⟨i, j⟩ ⟨i, k⟩
theorem playerDiagBlock_def {ι : Type*} {ν : ι → Type*}
    (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (i : ι) :
    playerDiagBlock Q i = Matrix.of fun j k ↦ Q i ⟨i, j⟩ ⟨i, k⟩ := by rfl
@[simp, grind =] theorem playerDiagBlock_apply {ι : Type*} {ν : ι → Type*}
    (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (i : ι) (j k : ν i) :
    playerDiagBlock Q i j k = Q i ⟨i, j⟩ ⟨i, k⟩ := by rfl

variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]

private lemma dotProduct_mulVec_updatePlayer_sub (M : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) (i : ι) (zi : EuclideanSpace ℝ (ν i)) :
    (updatePlayer x i zi - x).ofLp ⬝ᵥ (M *ᵥ (updatePlayer x i zi - x).ofLp) =
      (zi - playerSlice x i).ofLp ⬝ᵥ
        (Matrix.of (fun j l ↦ M ⟨i, j⟩ ⟨i, l⟩) *ᵥ (zi - playerSlice x i).ofLp) := by
  classical
  set d := (updatePlayer x i zi - x).ofLp
  have hd_same : ∀ j : ν i, d ⟨i, j⟩ = (zi - playerSlice x i).ofLp j := fun j ↦ by simp [d]
  have hd_ne : ∀ {p : Σ k, ν k}, p.1 ≠ i → d p = 0 := fun {p} hp ↦ by
    simp [d, ofLp_updatePlayer_of_ne x zi hp]
  simp only [dotProduct, mulVec, Fintype.sum_sigma, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hd_same j]; congr 1
    rw [Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun l _ ↦ by rw [hd_same l]
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ ↦ by rw [hd_ne (p := ⟨k, l⟩) hk, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hk; exact Finset.sum_eq_zero fun j _ ↦ by rw [hd_ne (p := ⟨k, j⟩) hk, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Under symmetric player Hessians `hQ` and `IsMonotonePseudograd`, every diagonal block
`playerDiagBlock Q i` is positive semidefinite. -/
theorem posSemidef_playerDiagBlock {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {c : ∀ _ : ι, (Σ k, ν k) → ℝ} (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c)) (i : ι) :
    (playerDiagBlock Q i).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (playerDiagBlock Q i).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext j k; exact congrFun (congrFun (hQ i) ⟨i, j⟩) ⟨i, k⟩
  refine ⟨hHerm, fun w ↦ ?_⟩
  have hquad := (isMonotonePseudograd_iff_dotProduct_nonneg (pseudogradMat Q) (pseudogradVec c)).mp
    hmon (updatePlayer 0 i (WithLp.toLp 2 w) - 0).ofLp
  have hp0 : playerSlice (0 : EuclideanSpace ℝ (Σ k, ν k)) i = 0 := rfl
  rw [dotProduct_mulVec_updatePlayer_sub, hp0, sub_zero] at hquad
  simpa [star_trivial, playerDiagBlock_def] using hquad

/-- Second-order unilateral Taylor identity for `lqPlayerCost` when $Q^{(i)}$ is symmetric. -/
theorem lqPlayerCost_updatePlayer_sub {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    (c : ∀ _ : ι, (Σ k, ν k) → ℝ) {i : ι} (hQi : (Q i).IsSymm)
    (x : EuclideanSpace ℝ (Σ k, ν k)) (zi : EuclideanSpace ℝ (ν i)) :
    lqPlayerCost Q c i (updatePlayer x i zi) - lqPlayerCost Q c i x =
      inner ℝ (pseudogradient (pseudogradMat Q) (pseudogradVec c) x) (updatePlayer x i zi - x) +
        (1 / 2 : ℝ) * ((zi - playerSlice x i).ofLp ⬝ᵥ
          (playerDiagBlock Q i *ᵥ (zi - playerSlice x i).ofLp)) := by
  set y := updatePlayer x i zi; set d := (y - x).ofLp
  have hy : y.ofLp = x.ofLp + d := by simp [d]
  have hsymm_quad : x.ofLp ⬝ᵥ (Q i *ᵥ d) = d ⬝ᵥ (Q i *ᵥ x.ofLp) := by
    rw [← transpose_mulVec_dotProduct, hQi.eq, dotProduct_comm]
  have hcost_diff : lqPlayerCost Q c i y - lqPlayerCost Q c i x =
      (Q i *ᵥ x.ofLp + c i) ⬝ᵥ d + (1 / 2 : ℝ) * (d ⬝ᵥ (Q i *ᵥ d)) := by
    simp only [lqPlayerCost_def, hy, mulVec_add, add_dotProduct, dotProduct_add]
    linarith [hsymm_quad, dotProduct_comm (Q i *ᵥ x.ofLp) d]
  have hlin_eq : (Q i *ᵥ x.ofLp + c i) ⬝ᵥ d =
      inner ℝ (pseudogradient (pseudogradMat Q) (pseudogradVec c) x) (y - x) := by
    classical
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [d, ofLp_pseudogradient, dotProduct]
    refine Finset.sum_congr rfl fun ⟨k, j⟩ _ ↦ ?_
    by_cases hk : k = i
    · subst hk; simp [mulVec, mul_comm]
    · have hne : (⟨k, j⟩ : Σ l, ν l).1 ≠ i := hk
      simp [y, ofLp_updatePlayer_of_ne x zi hne]
  rw [hcost_diff, hlin_eq, dotProduct_mulVec_updatePlayer_sub (Q i) x i zi]; rfl

/-- First-order unilateral subgradient bound under `(Q i).IsSymm` and `IsMonotonePseudograd`. -/
theorem lqPlayerCost_sub_updatePlayer_le {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {c : ∀ _ : ι, (Σ k, ν k) → ℝ} {i : ι} (hQi : (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    (x : EuclideanSpace ℝ (Σ k, ν k)) (zi : EuclideanSpace ℝ (ν i)) :
    lqPlayerCost Q c i x - lqPlayerCost Q c i (updatePlayer x i zi) ≤
      inner ℝ (pseudogradient (pseudogradMat Q) (pseudogradVec c) x) (x - updatePlayer x i zi) := by
  have hquad_nonneg : 0 ≤ (zi - playerSlice x i).ofLp ⬝ᵥ
      (playerDiagBlock Q i *ᵥ (zi - playerSlice x i).ofLp) := by
    have h1 := (isMonotonePseudograd_iff_dotProduct_nonneg (pseudogradMat Q) (pseudogradVec c)).mp
      hmon (updatePlayer x i zi - x).ofLp
    rwa [dotProduct_mulVec_updatePlayer_sub] at h1
  have hexp := lqPlayerCost_updatePlayer_sub c hQi x zi
  rw [show x - updatePlayer x i zi = -(updatePlayer x i zi - x) from (neg_sub _ _).symm,
    inner_neg_right]
  linarith

/-- Unilateral convexity of $z_i \mapsto J_i(z_i, x_{-i})$ under `(Q i).IsSymm` and
`IsMonotonePseudograd`. -/
theorem convexOn_lqPlayerCost_unilateral {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {c : ∀ _ : ι, (Σ k, ν k) → ℝ} {i : ι} (hQi : (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    (x : EuclideanSpace ℝ (Σ k, ν k)) :
    ConvexOn ℝ Set.univ (fun zi ↦ lqPlayerCost Q c i (updatePlayer x i zi)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hsum ↦ ?_⟩
  set w := a • u + b • v; set xw := updatePlayer x i w
  set g := playerSlice (pseudogradient (pseudogradMat Q) (pseudogradVec c) xw) i
  have hu : lqPlayerCost Q c i xw - lqPlayerCost Q c i (updatePlayer x i u) ≤
      inner ℝ g (w - u) := by
    have h := lqPlayerCost_sub_updatePlayer_le hQi hmon xw u
    rwa [inner_self_sub_updatePlayer, playerSlice_updatePlayer_same, updatePlayer_updatePlayer] at h
  have hv : lqPlayerCost Q c i xw - lqPlayerCost Q c i (updatePlayer x i v) ≤
      inner ℝ g (w - v) := by
    have h := lqPlayerCost_sub_updatePlayer_le hQi hmon xw v
    rwa [inner_self_sub_updatePlayer, playerSlice_updatePlayer_same, updatePlayer_updatePlayer] at h
  have hcomb : a • (w - u) + b • (w - v) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hsum, one_smul, sub_self]
  have h0 : a * inner ℝ g (w - u) + b * inner ℝ g (w - v) = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hlhs : a * (lqPlayerCost Q c i xw - lqPlayerCost Q c i (updatePlayer x i u)) +
      b * (lqPlayerCost Q c i xw - lqPlayerCost Q c i (updatePlayer x i v)) =
      (a + b) * lqPlayerCost Q c i xw - (a * lqPlayerCost Q c i (updatePlayer x i u) +
        b * lqPlayerCost Q c i (updatePlayer x i v)) := by ring
  rw [hsum, one_mul] at hlhs; dsimp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]

end UnilateralIncrement

/-! ### 4. Solution Concepts: GNE, $\varepsilon$-appGNE, and v-GNE -/

section SolutionConcepts
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)] {μ κ : Type*}

/-- Generalized Nash equilibrium (`IsGNE`) of the linear-quadratic game with shared constraints. -/
def IsGNE (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (c : ∀ _ : ι, (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (xStar : EuclideanSpace ℝ (Σ k, ν k)) : Prop :=
  xStar ∈ sharedConstraintSet A b E e ∧ ∀ (i : ι) (zi : EuclideanSpace ℝ (ν i)),
    updatePlayer xStar i zi ∈ sharedConstraintSet A b E e →
      lqPlayerCost Q c i xStar ≤ lqPlayerCost Q c i (updatePlayer xStar i zi)
theorem isGNE_def (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (c : ∀ _ : ι, (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (xStar : EuclideanSpace ℝ (Σ k, ν k)) : IsGNE Q c A b E e xStar =
      (xStar ∈ sharedConstraintSet A b E e ∧ ∀ (i : ι) (zi : EuclideanSpace ℝ (ν i)),
        updatePlayer xStar i zi ∈ sharedConstraintSet A b E e →
          lqPlayerCost Q c i xStar ≤ lqPlayerCost Q c i (updatePlayer xStar i zi)) := by rfl
@[simp, grind =] theorem isGNE_iff {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {c : ∀ _ : ι, (Σ k, ν k) → ℝ} {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ}
    {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ} {xStar : EuclideanSpace ℝ (Σ k, ν k)} :
    IsGNE Q c A b E e xStar ↔ xStar ∈ sharedConstraintSet A b E e ∧
      ∀ (i : ι) (zi : EuclideanSpace ℝ (ν i)),
        updatePlayer xStar i zi ∈ sharedConstraintSet A b E e →
          lqPlayerCost Q c i xStar ≤ lqPlayerCost Q c i (updatePlayer xStar i zi) := by
  exact Iff.rfl

/-- `ε`-approximated generalized Nash equilibrium (`IsAppGNE`) of the linear-quadratic game. -/
def IsAppGNE (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (c : ∀ _ : ι, (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (ε : ℝ)
    (xEps : EuclideanSpace ℝ (Σ k, ν k)) : Prop :=
  xEps ∈ sharedConstraintSet A b E e ∧ ∀ (i : ι) (zi : EuclideanSpace ℝ (ν i)),
    updatePlayer xEps i zi ∈ sharedConstraintSet A b E e →
      lqPlayerCost Q c i xEps ≤ lqPlayerCost Q c i (updatePlayer xEps i zi) + ε
theorem isAppGNE_def (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (c : ∀ _ : ι, (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (ε : ℝ)
    (xEps : EuclideanSpace ℝ (Σ k, ν k)) : IsAppGNE Q c A b E e ε xEps =
      (xEps ∈ sharedConstraintSet A b E e ∧ ∀ (i : ι) (zi : EuclideanSpace ℝ (ν i)),
        updatePlayer xEps i zi ∈ sharedConstraintSet A b E e →
          lqPlayerCost Q c i xEps ≤ lqPlayerCost Q c i (updatePlayer xEps i zi) + ε) := by rfl
@[simp, grind =] theorem isAppGNE_iff {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {c : ∀ _ : ι, (Σ k, ν k) → ℝ} {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ}
    {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ} {ε : ℝ} {xEps : EuclideanSpace ℝ (Σ k, ν k)} :
    IsAppGNE Q c A b E e ε xEps ↔ xEps ∈ sharedConstraintSet A b E e ∧
      ∀ (i : ι) (zi : EuclideanSpace ℝ (ν i)),
        updatePlayer xEps i zi ∈ sharedConstraintSet A b E e →
          lqPlayerCost Q c i xEps ≤
            lqPlayerCost Q c i (updatePlayer xEps i zi) + ε := by exact Iff.rfl

/-- At tolerance `ε = 0`, `IsAppGNE` coincides with `IsGNE`. -/
theorem isAppGNE_zero_iff_isGNE (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (c : ∀ _ : ι, (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (x : EuclideanSpace ℝ (Σ k, ν k)) :
    IsAppGNE Q c A b E e 0 x ↔ IsGNE Q c A b E e x := by simp [IsAppGNE, IsGNE]

/-- Monotonicity of `IsAppGNE` in the tolerance `ε₁ ≤ ε₂`. -/
theorem IsAppGNE.mono {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {c : ∀ _ : ι, (Σ k, ν k) → ℝ} {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ}
    {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ} {ε₁ ε₂ : ℝ} {x : EuclideanSpace ℝ (Σ k, ν k)}
    (h : IsAppGNE Q c A b E e ε₁ x) (hε : ε₁ ≤ ε₂) : IsAppGNE Q c A b E e ε₂ x :=
  ⟨h.1, fun i zi hfeas ↦ (h.2 i zi hfeas).trans (add_le_add_right hε _)⟩

/-- Variational generalized Nash equilibrium (`IsVGNE`), solving
`VI(sharedConstraintSet A b E e, pseudogradient F f)`. -/
def IsVGNE (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (xStar : EuclideanSpace ℝ (Σ k, ν k)) : Prop :=
  IsVariationalInequalitySol (sharedConstraintSet A b E e) (pseudogradient F f) xStar
theorem isVGNE_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (xStar : EuclideanSpace ℝ (Σ k, ν k)) : IsVGNE F f A b E e xStar =
      IsVariationalInequalitySol (sharedConstraintSet A b E e)
        (pseudogradient F f) xStar := by rfl
@[simp, grind =] theorem isVGNE_iff {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} : IsVGNE F f A b E e xStar ↔
      xStar ∈ sharedConstraintSet A b E e ∧
        ∀ y ∈ sharedConstraintSet A b E e, 0 ≤ inner ℝ (pseudogradient F f xStar) (y - xStar) := by
  exact Iff.rfl

/-- Approximate variational criterion: if `x ∈ sharedConstraintSet A b E e` satisfies
$\langle \phi(x),\, x - z \rangle \le \varepsilon$ for all $z \in \mathcal{X}$, then `x` is an
`ε`-appGNE under symmetric player Hessians and monotone assembled pseudogradient. -/
theorem isAppGNE_of_forall_inner_pseudogradient_le
    {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {c : ∀ _ : ι, (Σ k, ν k) → ℝ}
    {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}
    (hQ : ∀ i, (Q i).IsSymm) (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    {ε : ℝ} {x : EuclideanSpace ℝ (Σ k, ν k)} (hx : x ∈ sharedConstraintSet A b E e)
    (hvi : ∀ z ∈ sharedConstraintSet A b E e,
      inner ℝ (pseudogradient (pseudogradMat Q) (pseudogradVec c) x) (x - z) ≤ ε) :
    IsAppGNE Q c A b E e ε x :=
  ⟨hx, fun i zi hfeas ↦ by
    linarith [lqPlayerCost_sub_updatePlayer_le (hQ i) hmon x zi, hvi (updatePlayer x i zi) hfeas]⟩

/-- Every `IsVGNE` under symmetric player Hessians and monotone assembled pseudogradient is an
`IsGNE`. -/
theorem IsVGNE.isGNE {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {c : ∀ _ : ι, (Σ k, ν k) → ℝ} {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ}
    {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ} (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    {xStar : EuclideanSpace ℝ (Σ k, ν k)}
    (hvgne : IsVGNE (pseudogradMat Q) (pseudogradVec c) A b E e xStar) :
    IsGNE Q c A b E e xStar := by
  rw [← isAppGNE_zero_iff_isGNE]
  refine isAppGNE_of_forall_inner_pseudogradient_le hQ hmon hvgne.1 fun z hz ↦ ?_
  rw [show xStar - z = -(z - xStar) from (neg_sub _ _).symm, inner_neg_right]
  linarith [hvgne.2 z hz]

end SolutionConcepts

/-! ### 5. Joint Karush–Kuhn–Tucker Characterization -/

section JointKKT
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]

/-- Joint Karush–Kuhn–Tucker system with shared multipliers `lamStar : μ → ℝ` and `nuStar : κ → ℝ`:
$F x^\star + f + A^\top \lambda^\star + E^\top \nu^\star = 0$, $E x^\star = e$, $A x^\star \le b$,
$\lambda^\star \ge 0$, and $(\lambda^\star)^\top (A x^\star - b) = 0$. -/
def IsJointKKT (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (xStar : EuclideanSpace ℝ (Σ k, ν k)) (lamStar : μ → ℝ) (nuStar : κ → ℝ) : Prop :=
  (F *ᵥ xStar.ofLp + f + Aᵀ *ᵥ lamStar + Eᵀ *ᵥ nuStar = 0) ∧
    (E *ᵥ xStar.ofLp = e) ∧ (∀ j, (A *ᵥ xStar.ofLp) j ≤ b j) ∧
    (∀ j, 0 ≤ lamStar j) ∧ (lamStar ⬝ᵥ (A *ᵥ xStar.ofLp - b) = 0)
theorem isJointKKT_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (xStar : EuclideanSpace ℝ (Σ k, ν k)) (lamStar : μ → ℝ) (nuStar : κ → ℝ) :
    IsJointKKT F f A b E e xStar lamStar nuStar =
      ((F *ᵥ xStar.ofLp + f + Aᵀ *ᵥ lamStar + Eᵀ *ᵥ nuStar = 0) ∧
        (E *ᵥ xStar.ofLp = e) ∧ (∀ j, (A *ᵥ xStar.ofLp) j ≤ b j) ∧
        (∀ j, 0 ≤ lamStar j) ∧ (lamStar ⬝ᵥ (A *ᵥ xStar.ofLp - b) = 0)) := by rfl
@[simp, grind =] theorem isJointKKT_iff {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ} :
    IsJointKKT F f A b E e xStar lamStar nuStar ↔
      (F *ᵥ xStar.ofLp + f + Aᵀ *ᵥ lamStar + Eᵀ *ᵥ nuStar = 0) ∧
        (E *ᵥ xStar.ofLp = e) ∧ (∀ j, (A *ᵥ xStar.ofLp) j ≤ b j) ∧
        (∀ j, 0 ≤ lamStar j) ∧ (lamStar ⬝ᵥ (A *ᵥ xStar.ofLp - b) = 0) := by exact Iff.rfl

/-- **Polyhedral joint KKT characterization of v-GNE**: `IsVGNE F f A b E e xStar` holds if and
only if there exist shared multipliers `lamStar : μ → ℝ` and `nuStar : κ → ℝ` satisfying
`IsJointKKT F f A b E e xStar lamStar nuStar`. -/
theorem isVGNE_iff_exists_isJointKKT (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (xStar : EuclideanSpace ℝ (Σ k, ν k)) :
    IsVGNE F f A b E e xStar ↔
      ∃ (lamStar : μ → ℝ) (nuStar : κ → ℝ), IsJointKKT F f A b E e xStar lamStar nuStar := by
  refine ⟨fun ⟨hxStar, hvi⟩ ↦ ?_, fun ⟨lamStar, nuStar, hstat, heq, hprim, hdual, hcomp⟩ ↦ ?_⟩
  · set g := pseudogradient F f xStar
    let cVec : μ ⊕ κ ⊕ κ → EuclideanSpace ℝ (Σ k, ν k) :=
      Sum.elim (fun j ↦ WithLp.toLp 2 (A j))
        (Sum.elim (fun r ↦ WithLp.toLp 2 (E r)) (fun r ↦ WithLp.toLp 2 (-E r)))
    let dVec : μ ⊕ κ ⊕ κ → ℝ := Sum.elim b (Sum.elim e (-e))
    have hrow : ∀ (r : (Σ k, ν k) → ℝ) (y : EuclideanSpace ℝ (Σ k, ν k)),
        ⟪WithLp.toLp 2 r, y⟫_ℝ = r ⬝ᵥ y.ofLp := fun r y ↦ by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]
    have hS_eq : sharedConstraintSet A b E e =
        Set.univ ∩ {y | ∀ idx : μ ⊕ κ ⊕ κ, ⟪cVec idx, y⟫_ℝ ≤ dVec idx} := by
      ext y; simp only [mem_sharedConstraintSet_iff, mem_inter_iff, mem_univ, true_and,
        mem_ofPred_eq, Sum.forall, cVec, dVec, Sum.elim_inl, Sum.elim_inr, hrow, neg_dotProduct,
        Pi.neg_apply, funext_iff]
      change ((∀ j, (A *ᵥ y.ofLp) j ≤ b j) ∧ ∀ r, (E *ᵥ y.ofLp) r = e r) ↔
        (∀ j, (A *ᵥ y.ofLp) j ≤ b j) ∧ (∀ r, (E *ᵥ y.ofLp) r ≤ e r) ∧ ∀ r, -(E *ᵥ y.ofLp) r ≤ -e r
      refine ⟨fun ⟨hA, hE⟩ ↦ ⟨hA, fun r ↦ (hE r).le, fun r ↦ by linarith [hE r]⟩,
        fun ⟨hA, hE₁, hE₂⟩ ↦ ⟨hA, fun r ↦ le_antisymm (hE₁ r) (by linarith [hE₂ r])⟩⟩
    have hmin : IsLocalMinOn (fun y ↦ ⟪g, y⟫_ℝ)
        (Set.univ ∩ {y | ∀ idx : μ ⊕ κ ⊕ κ, ⟪cVec idx, y⟫_ℝ ≤ dVec idx}) xStar :=
      IsMinOn.isLocalMinOn fun y hy ↦ by
        have h := hvi y (hS_eq.symm ▸ hy); rw [inner_sub_right] at h
        change ⟪g, xStar⟫_ℝ ≤ ⟪g, y⟫_ℝ; linarith
    obtain ⟨mult, hmult_nonneg, hmult_comp, hvi_univ, -⟩ :=
      VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron
        TauCeti.isConvexPolyhedron_univ cVec dVec (hS_eq ▸ hxStar) hmin
        (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ g).hasFDerivAt)
    set v := g + ∑ idx : μ ⊕ κ ⊕ κ, mult idx • cVec idx
    have hv_zero : v = 0 := by
      have hself := hvi_univ (xStar - v) (mem_univ _)
      rw [sub_sub_cancel_left, inner_neg_right, Left.nonneg_neg_iff] at hself
      exact real_inner_self_nonpos.mp hself
    let lamStar : μ → ℝ := fun j ↦ mult (Sum.inl j)
    let nuStar : κ → ℝ := fun r ↦ mult (Sum.inr (Sum.inl r)) - mult (Sum.inr (Sum.inr r))
    refine ⟨lamStar, nuStar, ?_, hxStar.2, hxStar.1, fun j ↦ hmult_nonneg (Sum.inl j), ?_⟩
    · ext p
      have hvp : v.ofLp p = 0 := by rw [hv_zero]; rfl
      simp only [v, g, WithLp.ofLp_add, ofLp_pseudogradient, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Fintype.sum_sum_type, cVec, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hvp
      have hA_p : (Aᵀ *ᵥ lamStar) p = ∑ x : μ, mult (Sum.inl x) * A x p := by
        simp [mulVec, dotProduct, lamStar, mul_comm]
      have hE_p : (Eᵀ *ᵥ nuStar) p = (∑ x : κ, mult (Sum.inr (Sum.inl x)) * E x p) +
          (∑ x : κ, mult (Sum.inr (Sum.inr x)) * -E x p) := by
        simp only [mulVec, dotProduct, transpose_apply, nuStar, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [Pi.add_apply, Pi.zero_apply, hA_p, hE_p]; linarith
    · simp only [dotProduct, Pi.sub_apply, lamStar]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hc := hmult_comp (Sum.inl j); dsimp only [cVec, dVec, Sum.elim_inl] at hc
      rwa [hrow] at hc
  · refine ⟨⟨hprim, heq⟩, fun y ⟨hy_prim, hy_eq⟩ ↦ ?_⟩
    have hfg : F *ᵥ xStar.ofLp + f = -(Aᵀ *ᵥ lamStar + Eᵀ *ᵥ nuStar) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hstat)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_pseudogradient,
      hfg, neg_dotProduct, add_dotProduct]
    have hE_term : Eᵀ *ᵥ nuStar ⬝ᵥ (y - xStar).ofLp = 0 := by
      rw [transpose_mulVec_dotProduct, WithLp.ofLp_sub, mulVec_sub, hy_eq, heq, sub_self,
        dotProduct_zero]
    have hA_term : Aᵀ *ᵥ lamStar ⬝ᵥ (y - xStar).ofLp = lamStar ⬝ᵥ (A *ᵥ y.ofLp - b) := by
      have hcomp_eq : lamStar ⬝ᵥ (A *ᵥ xStar.ofLp) = lamStar ⬝ᵥ b := by
        rwa [dotProduct_sub, sub_eq_zero] at hcomp
      rw [transpose_mulVec_dotProduct, WithLp.ofLp_sub, mulVec_sub, dotProduct_sub, hcomp_eq,
        ← dotProduct_sub]
    have hle : lamStar ⬝ᵥ (A *ᵥ y.ofLp - b) ≤ 0 := Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hdual j) (sub_nonpos.mpr (hy_prim j))
    linarith

end JointKKT

/-! ### 6. Primal-Dual Augmented Game -/

section AugmentedPacking
variable {ι : Type*} {ν : ι → Type*} {μ κ : Type*}

/-- Coordinatewise clipping $[v]_+ = \max(v, 0)$ onto the nonnegative orthant. -/
def orthantClip {α : Type*} (v : α → ℝ) : α → ℝ := fun j ↦ max (v j) 0
theorem orthantClip_def {α : Type*} (v : α → ℝ) : orthantClip v = fun j ↦ max (v j) 0 := by rfl
@[simp, grind =] theorem orthantClip_apply {α : Type*} (v : α → ℝ) (j : α) :
    orthantClip v j = max (v j) 0 := by rfl
/-- Every coordinate of `orthantClip v` is nonnegative. -/
theorem orthantClip_nonneg {α : Type*} (v : α → ℝ) (j : α) : 0 ≤ orthantClip v j :=
  le_max_right (v j) 0

/-- Packs `(x, lam, nu)` into `EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)`. -/
def packPrimalDual (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) := WithLp.toLp 2 (Sum.elim x.ofLp (Sum.elim lam nu))
theorem packPrimalDual_def (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    packPrimalDual x lam nu = WithLp.toLp 2 (Sum.elim x.ofLp (Sum.elim lam nu)) := by rfl
@[simp, grind =] theorem ofLp_packPrimalDual_inl (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ)
    (nu : κ → ℝ) (p : Σ k, ν k) : (packPrimalDual x lam nu).ofLp (Sum.inl p) = x.ofLp p := by rfl
@[simp, grind =] theorem ofLp_packPrimalDual_inr_inl (x : EuclideanSpace ℝ (Σ k, ν k))
    (lam : μ → ℝ) (nu : κ → ℝ) (j : μ) :
    (packPrimalDual x lam nu).ofLp (Sum.inr (Sum.inl j)) = lam j := by rfl
@[simp, grind =] theorem ofLp_packPrimalDual_inr_inr (x : EuclideanSpace ℝ (Σ k, ν k))
    (lam : μ → ℝ) (nu : κ → ℝ) (r : κ) :
    (packPrimalDual x lam nu).ofLp (Sum.inr (Sum.inr r)) = nu r := by rfl

/-- Unpacks `z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)` into `(x, lam, nu)`. -/
def unpackPrimalDual (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    EuclideanSpace ℝ (Σ k, ν k) × (μ → ℝ) × (κ → ℝ) :=
  (WithLp.toLp 2 (z.ofLp ∘ Sum.inl), z.ofLp ∘ Sum.inr ∘ Sum.inl, z.ofLp ∘ Sum.inr ∘ Sum.inr)
theorem unpackPrimalDual_def (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    unpackPrimalDual z = (WithLp.toLp 2 (z.ofLp ∘ Sum.inl), z.ofLp ∘ Sum.inr ∘ Sum.inl,
      z.ofLp ∘ Sum.inr ∘ Sum.inr) := by rfl
@[simp, grind =] theorem unpackPrimalDual_packPrimalDual (x : EuclideanSpace ℝ (Σ k, ν k))
    (lam : μ → ℝ) (nu : κ → ℝ) :
    unpackPrimalDual (packPrimalDual x lam nu) = (x, lam, nu) := by rfl
@[simp, grind =] theorem packPrimalDual_unpackPrimalDual
    (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    packPrimalDual (unpackPrimalDual z).1 (unpackPrimalDual z).2.1 (unpackPrimalDual z).2.2 =
      z := by ext (p | j | r) <;> rfl

/-- Augmented constraint cone $\mathcal{K}_{\mathrm{aug}} = \mathbb{R}^n \times \mathbb{R}^m_+
\times \mathbb{R}^q$. -/
def augConstraintSet : Set (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :=
  {z | ∀ j : μ, 0 ≤ z.ofLp (Sum.inr (Sum.inl j))}
theorem augConstraintSet_def :
    (augConstraintSet : Set (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))) =
      {z | ∀ j : μ, 0 ≤ z.ofLp (Sum.inr (Sum.inl j))} := by rfl
@[simp, grind =] theorem mem_augConstraintSet_iff {z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)} :
    z ∈ augConstraintSet ↔ ∀ j : μ, 0 ≤ z.ofLp (Sum.inr (Sum.inl j)) := by exact Iff.rfl
/-- Membership of `packPrimalDual x lam nu` in `augConstraintSet` reduces to `0 ≤ lam`. -/
@[grind =] theorem mem_augConstraintSet_packPrimalDual_iff {x : EuclideanSpace ℝ (Σ k, ν k)}
    {lam : μ → ℝ} {nu : κ → ℝ} :
    packPrimalDual x lam nu ∈ augConstraintSet ↔ ∀ j : μ, 0 ≤ lam j := by exact Iff.rfl

/-- The origin belongs to `augConstraintSet`. -/
theorem zero_mem_augConstraintSet :
    (0 : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) ∈ augConstraintSet := fun _ ↦ le_rfl

/-- Convexity of `augConstraintSet`. -/
theorem convex_augConstraintSet :
    Convex ℝ (augConstraintSet : Set (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))) :=
  fun _ hz₁ _ hz₂ _ _ ha₁ ha₂ _ j ↦ add_nonneg (mul_nonneg ha₁ (hz₁ j)) (mul_nonneg ha₂ (hz₂ j))

/-- Closedness of `augConstraintSet`. -/
theorem isClosed_augConstraintSet :
    IsClosed (augConstraintSet : Set (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))) := by
  rw [augConstraintSet_def, ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const
    (PiLp.continuous_apply 2 _ (Sum.inr (Sum.inl j)))

/-- Completeness of `augConstraintSet`. -/
theorem isComplete_augConstraintSet :
    IsComplete (augConstraintSet : Set (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))) :=
  isClosed_augConstraintSet.isComplete

/-- For finite `μ`, `augConstraintSet` is a convex polyhedron. -/
theorem isConvexPolyhedron_augConstraintSet [Finite μ] :
    TauCeti.IsConvexPolyhedron
      (augConstraintSet : Set (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))) := by
  let g : μ → (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) →ᴬ[ℝ] ℝ) := fun j ↦
    (-(PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) (Sum.inr (Sum.inl j)))).toContinuousAffineMap
  have hset : (augConstraintSet : Set (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))) =
      {z | ∀ j : μ, g j z ≤ 0} := by ext z; simp [augConstraintSet_def, g]
  rw [hset]; exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Block matrix $M_{\mathrm{aug}}$ of the primal-dual augmented game's pseudogradient. -/
def augPseudogradMat (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (A : Matrix μ (Σ k, ν k) ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) : Matrix ((Σ k, ν k) ⊕ μ ⊕ κ) ((Σ k, ν k) ⊕ μ ⊕ κ) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl p, Sum.inl q => F p q
    | Sum.inl p, Sum.inr (Sum.inl j) => A j p
    | Sum.inl p, Sum.inr (Sum.inr r) => E r p
    | Sum.inr (Sum.inl j), Sum.inl q => -A j q
    | Sum.inr (Sum.inr r), Sum.inl q => -E r q
    | Sum.inr _, Sum.inr _ => 0

/-- Definitional unfolding of `augPseudogradMat`. -/
theorem augPseudogradMat_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (A : Matrix μ (Σ k, ν k) ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) :
    augPseudogradMat F A E = Matrix.of fun row col ↦ match row, col with
      | Sum.inl p, Sum.inl q => F p q
      | Sum.inl p, Sum.inr (Sum.inl j) => A j p
      | Sum.inl p, Sum.inr (Sum.inr r) => E r p
      | Sum.inr (Sum.inl j), Sum.inl q => -A j q
      | Sum.inr (Sum.inr r), Sum.inl q => -E r q
      | Sum.inr _, Sum.inr _ => 0 := by rfl

end AugmentedPacking

section AugmentedGame
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]

/-- Primal player `i`'s Lagrangian $L_i(x, \lambda, \nu) = J_i(x) + \lambda^\top(Ax - b) +
\nu^\top(Ex - e)$ in the augmented game. -/
noncomputable def lqPlayerLagrangian (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (c : ∀ _ : ι, (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (i : ι)
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) : ℝ :=
  lqPlayerCost Q c i x + lam ⬝ᵥ (A *ᵥ x.ofLp - b) + nu ⬝ᵥ (E *ᵥ x.ofLp - e)
theorem lqPlayerLagrangian_def (Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (c : ∀ _ : ι, (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (i : ι)
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    lqPlayerLagrangian Q c A b E e i x lam nu =
      lqPlayerCost Q c i x + lam ⬝ᵥ (A *ᵥ x.ofLp - b) + nu ⬝ᵥ (E *ᵥ x.ofLp - e) := by rfl

/-- Cost $g(x, \lambda, \nu) = -\lambda^\top(Ax - b) - \nu^\top(Ex - e)$ minimized by the dual
player over $\lambda \in \mathbb{R}^m_+$ and $\nu \in \mathbb{R}^q$. -/
def dualPlayerCost (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) : ℝ :=
  -(lam ⬝ᵥ (A *ᵥ x.ofLp - b)) - nu ⬝ᵥ (E *ᵥ x.ofLp - e)
theorem dualPlayerCost_def (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    dualPlayerCost A b E e x lam nu =
      -(lam ⬝ᵥ (A *ᵥ x.ofLp - b)) - nu ⬝ᵥ (E *ᵥ x.ofLp - e) := by rfl

/-- Euclidean inner product decomposition for `packPrimalDual`. -/
theorem inner_packPrimalDual (x₁ x₂ : EuclideanSpace ℝ (Σ k, ν k)) (lam₁ lam₂ : μ → ℝ)
    (nu₁ nu₂ : κ → ℝ) : inner ℝ (packPrimalDual x₁ lam₁ nu₁) (packPrimalDual x₂ lam₂ nu₂) =
      inner ℝ x₁ x₂ + lam₁ ⬝ᵥ lam₂ + nu₁ ⬝ᵥ nu₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, ofLp_packPrimalDual_inl,
    ofLp_packPrimalDual_inr_inl, ofLp_packPrimalDual_inr_inr]
  have hlam : ∑ j : μ, lam₂ j * lam₁ j = ∑ j : μ, lam₁ j * lam₂ j :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hnu : ∑ r : κ, nu₂ r * nu₁ r = ∑ r : κ, nu₁ r * nu₂ r :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

private lemma norm_packPrimalDual_sq (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ)
    (nu : κ → ℝ) : ‖packPrimalDual x lam nu‖ ^ 2 =
      ‖x‖ ^ 2 + ‖(WithLp.toLp 2 lam : EuclideanSpace ℝ μ)‖ ^ 2 +
        ‖(WithLp.toLp 2 nu : EuclideanSpace ℝ κ)‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, inner_packPrimalDual, EuclideanSpace.inner_toLp_toLp,
    star_trivial]

/-- Bundled linear isometry equivalence identifying `EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)` with
the $\ell_2$-product of the primal and dual Euclidean spaces. -/
noncomputable def primalDualLinearIsometryEquiv :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Σ k, ν k) ×
        WithLp 2 (EuclideanSpace ℝ μ × EuclideanSpace ℝ κ)) where
  toFun z := WithLp.toLp 2 ((unpackPrimalDual z).1,
    WithLp.toLp 2 (WithLp.toLp 2 (unpackPrimalDual z).2.1, WithLp.toLp 2 (unpackPrimalDual z).2.2))
  invFun w := packPrimalDual w.ofLp.1 w.ofLp.2.ofLp.1.ofLp w.ofLp.2.ofLp.2.ofLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := packPrimalDual_unpackPrimalDual z
  right_inv _ := rfl
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    conv_rhs => rw [← packPrimalDual_unpackPrimalDual z]
    rw [norm_packPrimalDual_sq, add_assoc]; rfl

/-- Hilbert metric projection onto `augConstraintSet` acts as the identity on `(x, nu)` and applies
`orthantClip` to the inequality dual vector `lam`. -/
theorem hilbertProjection_augConstraintSet_packPrimalDual
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    hilbertProjection augConstraintSet ⟨0, zero_mem_augConstraintSet⟩ isComplete_augConstraintSet
      convex_augConstraintSet (packPrimalDual x lam nu) =
      packPrimalDual x (orthantClip lam) nu := by
  refine ((eq_hilbertProjection_iff ⟨0, zero_mem_augConstraintSet⟩ isComplete_augConstraintSet
    convex_augConstraintSet).mpr
    ⟨mem_augConstraintSet_packPrimalDual_iff.mpr (orthantClip_nonneg lam), fun y hy ↦ ?_⟩).symm
  rw [← packPrimalDual_unpackPrimalDual y]
  set x' := (unpackPrimalDual y).1; set lam' := (unpackPrimalDual y).2.1
  set nu' := (unpackPrimalDual y).2.2
  have hsub₁ : packPrimalDual x lam nu - packPrimalDual x (orthantClip lam) nu =
      packPrimalDual 0 (lam - orthantClip lam) 0 := by ext (p | j | r) <;> simp
  have hsub₂ : packPrimalDual x' lam' nu' - packPrimalDual x (orthantClip lam) nu =
      packPrimalDual (x' - x) (lam' - orthantClip lam) (nu' - nu) := by ext (p | j | r) <;> simp
  rw [hsub₁, hsub₂, inner_packPrimalDual, inner_zero_left, zero_dotProduct, zero_add, add_zero]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  simp only [Pi.sub_apply, orthantClip_apply]
  rcases le_or_gt 0 (lam j) with hge | hlt
  · rw [max_eq_left hge, sub_self, zero_mul]
  · rw [max_eq_right hlt.le, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hlt.le (hy j)

/-- Pseudogradient of the primal-dual augmented game mapping $(x, \lambda, \nu)$ to
$(F x + f + A^\top \lambda + E^\top \nu,\; b - A x,\; e - E x)$. -/
def augPseudogradient (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  packPrimalDual
    (WithLp.toLp 2 (F *ᵥ (unpackPrimalDual z).1.ofLp + f +
      Aᵀ *ᵥ (unpackPrimalDual z).2.1 + Eᵀ *ᵥ (unpackPrimalDual z).2.2))
    (b - A *ᵥ (unpackPrimalDual z).1.ofLp) (e - E *ᵥ (unpackPrimalDual z).1.ofLp)
theorem augPseudogradient_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    augPseudogradient F f A b E e z = packPrimalDual
      (WithLp.toLp 2 (F *ᵥ (unpackPrimalDual z).1.ofLp + f +
        Aᵀ *ᵥ (unpackPrimalDual z).2.1 + Eᵀ *ᵥ (unpackPrimalDual z).2.2))
      (b - A *ᵥ (unpackPrimalDual z).1.ofLp) (e - E *ᵥ (unpackPrimalDual z).1.ofLp) := by rfl
@[simp, grind =] theorem augPseudogradient_packPrimalDual (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    augPseudogradient F f A b E e (packPrimalDual x lam nu) =
      packPrimalDual (WithLp.toLp 2 (F *ᵥ x.ofLp + f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu))
        (b - A *ᵥ x.ofLp) (e - E *ᵥ x.ofLp) := by rfl

private lemma augPseudogradient_eq_toLp_mulVec (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    augPseudogradient F f A b E e z =
      WithLp.toLp 2 (augPseudogradMat F A E *ᵥ z.ofLp + Sum.elim f (Sum.elim b e)) := by
  ext (p | j | r) <;>
    simp only [augPseudogradient_def, ofLp_packPrimalDual_inl, ofLp_packPrimalDual_inr_inl,
      ofLp_packPrimalDual_inr_inr, WithLp.ofLp_toLp, Pi.add_apply, Pi.sub_apply, mulVec, dotProduct,
      Fintype.sum_sum_type, augPseudogradMat, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      transpose_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib,
      unpackPrimalDual_def, Function.comp_apply] <;> ring

private lemma inner_augPseudogradient_sub (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (z₁ z₂ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    inner ℝ (augPseudogradient F f A b E e z₁ - augPseudogradient F f A b E e z₂) (z₁ - z₂) =
      inner ℝ (pseudogradient F f (unpackPrimalDual z₁).1 -
          pseudogradient F f (unpackPrimalDual z₂).1)
        ((unpackPrimalDual z₁).1 - (unpackPrimalDual z₂).1) := by
  conv_lhs => rw [← packPrimalDual_unpackPrimalDual z₁, ← packPrimalDual_unpackPrimalDual z₂]
  set x₁ := (unpackPrimalDual z₁).1; set lam₁ := (unpackPrimalDual z₁).2.1
  set nu₁ := (unpackPrimalDual z₁).2.2
  set x₂ := (unpackPrimalDual z₂).1; set lam₂ := (unpackPrimalDual z₂).2.1
  set nu₂ := (unpackPrimalDual z₂).2.2
  set dx := x₁ - x₂; set dlam := lam₁ - lam₂; set dnu := nu₁ - nu₂
  have hz_sub : packPrimalDual x₁ lam₁ nu₁ - packPrimalDual x₂ lam₂ nu₂ =
      packPrimalDual dx dlam dnu := by ext (p | j | r) <;> simp [dx, dlam, dnu]
  have haug_sub : augPseudogradient F f A b E e (packPrimalDual x₁ lam₁ nu₁) -
      augPseudogradient F f A b E e (packPrimalDual x₂ lam₂ nu₂) =
      packPrimalDual (WithLp.toLp 2 (F *ᵥ dx.ofLp + Aᵀ *ᵥ dlam + Eᵀ *ᵥ dnu))
        (-(A *ᵥ dx.ofLp)) (-(E *ᵥ dx.ofLp)) := by
    ext (p | j | r) <;>
      simp only [augPseudogradient_packPrimalDual, WithLp.ofLp_sub, ofLp_packPrimalDual_inl,
        ofLp_packPrimalDual_inr_inl, ofLp_packPrimalDual_inr_inr, dx, dlam, dnu, mulVec_sub,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring
  have hA : (Aᵀ *ᵥ dlam) ⬝ᵥ dx.ofLp = (A *ᵥ dx.ofLp) ⬝ᵥ dlam := by
    rw [transpose_mulVec_dotProduct, dotProduct_comm]
  have hE : (Eᵀ *ᵥ dnu) ⬝ᵥ dx.ofLp = (E *ᵥ dx.ofLp) ⬝ᵥ dnu := by
    rw [transpose_mulVec_dotProduct, dotProduct_comm]
  rw [hz_sub, haug_sub, inner_packPrimalDual, pseudogradient_sub_pseudogradient,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct_add, neg_dotProduct]
  linarith [dotProduct_comm dx.ofLp (F *ᵥ dx.ofLp), dotProduct_comm dx.ofLp (Aᵀ *ᵥ dlam),
    dotProduct_comm dx.ofLp (Eᵀ *ᵥ dnu)]

/-- Under `IsMonotonePseudograd F f`, `augPseudogradient F f A b E e` is monotone on any set `K`
via cancellation of the skew-symmetric `Aᵀ`/`-A` and `Eᵀ`/`-E` primal-dual terms. -/
theorem isMonotoneOperatorOn_augPseudogradient {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {f : (Σ k, ν k) → ℝ} (hmon : IsMonotonePseudograd F f)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (K : Set (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ))) :
    IsMonotoneOperatorOn K (augPseudogradient F f A b E e) := by
  intro z₁ _ z₂ _; rw [inner_augPseudogradient_sub]
  exact hmon (unpackPrimalDual z₁).1 (unpackPrimalDual z₂).1

/-- Global Lipschitz bound for `augPseudogradient` with constant
`Matrix.spectralNorm (augPseudogradMat F A E)`. -/
theorem lipschitzWith_augPseudogradient [DecidableEq ((Σ k, ν k) ⊕ μ ⊕ κ)]
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (z₁ z₂ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    ‖augPseudogradient F f A b E e z₁ - augPseudogradient F f A b E e z₂‖ ≤
      Matrix.spectralNorm (augPseudogradMat F A E) * ‖z₁ - z₂‖ := by
  have hsub : augPseudogradient F f A b E e z₁ - augPseudogradient F f A b E e z₂ =
      WithLp.toLp 2 (augPseudogradMat F A E *ᵥ (z₁ - z₂).ofLp) := by
    rw [augPseudogradient_eq_toLp_mulVec, augPseudogradient_eq_toLp_mulVec]
    change WithLp.toLp 2 ((augPseudogradMat F A E *ᵥ z₁.ofLp + Sum.elim f (Sum.elim b e)) -
      (augPseudogradMat F A E *ᵥ z₂.ofLp + Sum.elim f (Sum.elim b e))) = _
    rw [add_sub_add_right_eq_sub, ← mulVec_sub]; rfl
  rw [hsub]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm (augPseudogradMat F A E) (z₁ - z₂)

/-- Continuity of `augPseudogradient F f A b E e`. -/
theorem continuous_augPseudogradient (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ)
    (f : (Σ k, ν k) → ℝ) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) : Continuous (augPseudogradient F f A b E e) := by
  classical
  refine (lipschitzWith_iff_dist_le_mul.mpr fun z₁ z₂ ↦ ?_).continuous
    (K := Real.toNNReal (Matrix.spectralNorm (augPseudogradMat F A E)))
  simpa [dist_eq_norm,
    Real.coe_toNNReal (Matrix.spectralNorm (augPseudogradMat F A E))
      (Matrix.spectralNorm_nonneg _)] using
    lipschitzWith_augPseudogradient F f A b E e z₁ z₂

/-- **Augmented variational inequality equivalence**: `packPrimalDual x lam nu` solves
`VI(augConstraintSet, augPseudogradient F f A b E e)` if and only if
`IsJointKKT F f A b E e x lam nu`. -/
theorem isVariationalInequalitySol_augConstraintSet_packPrimalDual_iff_isJointKKT
    (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    IsVariationalInequalitySol augConstraintSet (augPseudogradient F f A b E e)
      (packPrimalDual x lam nu) ↔ IsJointKKT F f A b E e x lam nu := by
  have hvi_pack : ∀ (x' : EuclideanSpace ℝ (Σ k, ν k)) (lam' : μ → ℝ) (nu' : κ → ℝ),
      inner ℝ (augPseudogradient F f A b E e (packPrimalDual x lam nu))
        (packPrimalDual x' lam' nu' - packPrimalDual x lam nu) =
        inner ℝ (WithLp.toLp 2 (F *ᵥ x.ofLp + f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu)) (x' - x) +
          (b - A *ᵥ x.ofLp) ⬝ᵥ (lam' - lam) + (e - E *ᵥ x.ofLp) ⬝ᵥ (nu' - nu) := by
    intro x' lam' nu'
    have hsub : packPrimalDual x' lam' nu' - packPrimalDual x lam nu =
        packPrimalDual (x' - x) (lam' - lam) (nu' - nu) := by ext (p | j | r) <;> simp
    rw [augPseudogradient_packPrimalDual, hsub, inner_packPrimalDual]
  refine ⟨fun ⟨hmem, hvi⟩ ↦ ?_, fun ⟨hstat, heq, hprim, hdual, hcomp⟩ ↦ ?_⟩
  · have hlam_nonneg : ∀ j, 0 ≤ lam j := hmem
    set rStat : EuclideanSpace ℝ (Σ k, ν k) :=
      WithLp.toLp 2 (F *ᵥ x.ofLp + f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu)
    have hstat : F *ᵥ x.ofLp + f + Aᵀ *ᵥ lam + Eᵀ *ᵥ nu = 0 := by
      have htest := hvi (packPrimalDual (x - rStat) lam nu) hlam_nonneg
      simp only [hvi_pack, sub_sub_cancel_left, sub_self, dotProduct_zero, add_zero,
        inner_neg_right, Left.nonneg_neg_iff] at htest
      exact congrArg WithLp.ofLp (real_inner_self_nonpos.mp htest)
    have heq : E *ᵥ x.ofLp = e := by
      have htest := hvi (packPrimalDual x lam (nu - (e - E *ᵥ x.ofLp))) hlam_nonneg
      simp only [hvi_pack, sub_self, inner_zero_right, dotProduct_zero, zero_add,
        sub_sub_cancel_left, dotProduct_neg, Left.nonneg_neg_iff] at htest
      ext r
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦
        mul_self_nonneg ((e - E *ᵥ x.ofLp) r')).mp
          (le_antisymm htest (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
          r (Finset.mem_univ r)
      exact (sub_eq_zero.mp (mul_self_eq_zero.mp hterm)).symm
    have hprim : ∀ j : μ, (A *ᵥ x.ofLp) j ≤ b j := fun j ↦ by
      classical
      let lam' : μ → ℝ := fun k ↦ if k = j then lam k + 1 else lam k
      have hlam' : packPrimalDual x lam' nu ∈ augConstraintSet :=
        mem_augConstraintSet_packPrimalDual_iff.mpr fun k ↦ by
          dsimp only [lam']; split_ifs <;> linarith [hlam_nonneg k]
      have htest := hvi (packPrimalDual x lam' nu) hlam'
      simp only [hvi_pack, sub_self, inner_zero_right, dotProduct_zero, zero_add, add_zero] at htest
      have hdiff : lam' - lam = fun k ↦ if k = j then 1 else 0 := by
        ext k; dsimp only [lam', Pi.sub_apply]; split_ifs <;> ring
      rw [hdiff, dotProduct] at htest
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Pi.sub_apply] at htest
      linarith
    have hcomp : lam ⬝ᵥ (A *ᵥ x.ofLp - b) = 0 := by
      have htest0 := hvi (packPrimalDual x 0 nu) (fun _ ↦ le_rfl)
      simp only [hvi_pack, sub_self, inner_zero_right, dotProduct_zero, zero_add, add_zero,
        zero_sub, dotProduct_neg] at htest0
      have htest2 := hvi (packPrimalDual x ((2 : ℝ) • lam) nu)
        (fun k ↦ mul_nonneg zero_le_two (hlam_nonneg k))
      have h2sub : (2 : ℝ) • lam - lam = lam := by ext k; simp [two_smul]
      simp only [hvi_pack, sub_self, inner_zero_right, dotProduct_zero, zero_add, add_zero,
        h2sub] at htest2
      have hneg_dot : -((b - A *ᵥ x.ofLp) ⬝ᵥ lam) = lam ⬝ᵥ (A *ᵥ x.ofLp - b) := by
        simp only [dotProduct, Pi.sub_apply, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    exact ⟨hstat, heq, hprim, hlam_nonneg, hcomp⟩
  · refine ⟨hdual, fun y hy ↦ ?_⟩
    rw [← packPrimalDual_unpackPrimalDual y, hvi_pack, hstat, heq]
    simp only [WithLp.toLp_zero, inner_zero_left, zero_add, sub_self, zero_dotProduct, add_zero]
    set lam' := (unpackPrimalDual y).2.1
    have hsplit : (b - A *ᵥ x.ofLp) ⬝ᵥ (lam' - lam) =
        (b - A *ᵥ x.ofLp) ⬝ᵥ lam' + lam ⬝ᵥ (A *ᵥ x.ofLp - b) := by
      simp only [dotProduct, Pi.sub_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hcomp, add_zero]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hprim j)) (hy j)

end AugmentedGame

/-! ### 7. Non-Potential Two-Player Separation Benchmark -/

section NonPotentialBenchmark

private def npIdx0 : Σ _ : Fin 2, Fin 1 := ⟨0, 0⟩
private def npIdx1 : Σ _ : Fin 2, Fin 1 := ⟨1, 0⟩
private def npQ : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1
  | 1 => Matrix.of fun p q ↦ if p.1 = q.1 then 1 else -1
private def npC : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ := fun _ _ ↦ 0
private def npA : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
private def npB : Fin 1 → ℝ := fun _ ↦ -2
private def npE : Matrix (Fin 0) (Σ _ : Fin 2, Fin 1) ℝ := Matrix.of fun r _ ↦ Fin.elim0 r

private lemma sum_sigma_fin2_fin1 (g : (Σ _ : Fin 2, Fin 1) → ℝ) :
    (∑ p : Σ _ : Fin 2, Fin 1, g p) = g npIdx0 + g npIdx1 := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]; rfl

/-- Concrete two-player coupled linear-quadratic game on `ι = Fin 2`, `ν _ = Fin 1` demonstrating
simultaneously that each player's Hessian is symmetric while `pseudogradMat Q` is non-symmetric
(non-potential), `IsMonotonePseudograd` holds globally, `(0, 2)` with $\lambda^\star = 2$ satisfies
`IsJointKKT`, `IsVGNE`, and `IsGNE`, and `(1, 1)` satisfies `IsGNE` while failing `IsVGNE`. -/
theorem exists_isGNE_not_isVGNE_nonPotential :
    ∃ (Q : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
      (c : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ)
      (A : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ) (b : Fin 1 → ℝ)
      (E : Matrix (Fin 0) (Σ _ : Fin 2, Fin 1) ℝ) (e : Fin 0 → ℝ)
      (xVGNE xGNE : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1))
      (lamVGNE : Fin 1 → ℝ) (nuVGNE : Fin 0 → ℝ),
      (∀ i, (Q i).IsSymm) ∧ pseudogradMat Q ≠ Matrix.symPart (pseudogradMat Q) ∧
      IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c) ∧
      IsJointKKT (pseudogradMat Q) (pseudogradVec c) A b E e xVGNE lamVGNE nuVGNE ∧
      IsVGNE (pseudogradMat Q) (pseudogradVec c) A b E e xVGNE ∧
      IsGNE Q c A b E e xVGNE ∧ IsGNE Q c A b E e xGNE ∧
      ¬ IsVGNE (pseudogradMat Q) (pseudogradVec c) A b E e xGNE := by
  let xVGNE : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
    WithLp.toLp 2 fun p ↦ if p.1 = 0 then 0 else 2
  let xGNE : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let lamVGNE : Fin 1 → ℝ := fun _ ↦ 2
  have hQ : ∀ i, (npQ i).IsSymm := fun i ↦ by fin_cases i <;> ext p q <;> simp [npQ, eq_comm]
  have hnonpot : pseudogradMat npQ ≠ Matrix.symPart (pseudogradMat npQ) := fun heq ↦ by
    have h01 := congrFun (congrFun heq npIdx0) npIdx1
    norm_num [npIdx0, npIdx1, npQ, pseudogradMat_apply, symPart_apply] at h01
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have hmon : IsMonotonePseudograd (pseudogradMat npQ) (pseudogradVec npC) := by
    rw [isMonotonePseudograd_iff_dotProduct_nonneg]; intro v
    simp only [dotProduct, mulVec, sum_sigma_fin2_fin1, pseudogradMat_apply, npIdx0, npIdx1, npQ,
      Matrix.of_apply, h10, ↓reduceIte]
    nlinarith [sq_nonneg (v ⟨0, 0⟩), sq_nonneg (v ⟨1, 0⟩)]
  have hkkt : IsJointKKT (pseudogradMat npQ) (pseudogradVec npC) npA npB npE Fin.elim0 xVGNE
      lamVGNE Fin.elim0 := by
    refine ⟨?_, funext fun r ↦ Fin.elim0 r, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [xVGNE, lamVGNE, npQ, npC, npA, npE, mulVec, dotProduct, sum_sigma_fin2_fin1, npIdx0,
          npIdx1]
    · fin_cases j; simp [xVGNE, npA, npB, mulVec, dotProduct, sum_sigma_fin2_fin1, npIdx0, npIdx1]
    · fin_cases j; norm_num [lamVGNE]
    · simp [xVGNE, lamVGNE, npA, npB, mulVec, dotProduct, sum_sigma_fin2_fin1, npIdx0, npIdx1]
  have hvgne : IsVGNE (pseudogradMat npQ) (pseudogradVec npC) npA npB npE Fin.elim0 xVGNE :=
    (isVGNE_iff_exists_isJointKKT _ _ _ _ _ _ xVGNE).mpr ⟨lamVGNE, Fin.elim0, hkkt⟩
  have hphi0 : (pseudogradMat npQ *ᵥ xGNE.ofLp) npIdx0 = 2 := by
    simp [mulVec, dotProduct, npIdx0, npQ, xGNE]
  have hphi1 : (pseudogradMat npQ *ᵥ xGNE.ofLp) npIdx1 = 0 := by
    simp [mulVec, dotProduct, sum_sigma_fin2_fin1, npIdx0, npIdx1, npQ, xGNE, h10]
  have hxGNE_mem : xGNE ∈ sharedConstraintSet npA npB npE Fin.elim0 :=
    ⟨fun j ↦ by fin_cases j; simp [xGNE, npA, npB, mulVec, dotProduct], funext fun r ↦ Fin.elim0 r⟩
  have hgne_other : IsGNE npQ npC npA npB npE Fin.elim0 xGNE := by
    refine ⟨hxGNE_mem, fun i zi hfeas ↦ ?_⟩
    have hexp := lqPlayerCost_updatePlayer_sub npC (hQ i) xGNE zi
    rw [inner_updatePlayer_sub_self] at hexp
    have hquad_i : 0 ≤ (zi - playerSlice xGNE i).ofLp ⬝ᵥ
        (playerDiagBlock npQ i *ᵥ (zi - playerSlice xGNE i).ofLp) := by
      simpa using (posSemidef_playerDiagBlock hQ hmon i).dotProduct_mulVec_nonneg
        (zi - playerSlice xGNE i).ofLp
    have hcon := hfeas.1 0
    simp only [npA, npB, mulVec, dotProduct, sum_sigma_fin2_fin1, Matrix.of_apply, neg_mul,
      one_mul] at hcon
    have hlin_nonneg :
        0 ≤ inner ℝ (playerSlice (pseudogradient (pseudogradMat npQ) (pseudogradVec npC) xGNE) i)
          (zi - playerSlice xGNE i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
      fin_cases i
      · change -(updatePlayer xGNE 0 zi).ofLp npIdx0 + -(updatePlayer xGNE 0 zi).ofLp npIdx1 ≤ -2
          at hcon
        have h0 : (updatePlayer xGNE 0 zi).ofLp npIdx0 = zi.ofLp 0 :=
          ofLp_updatePlayer_same xGNE 0 zi 0
        have h1 : (updatePlayer xGNE 0 zi).ofLp npIdx1 = 1 :=
          ofLp_updatePlayer_of_ne xGNE zi (by decide)
        rw [h0, h1] at hcon
        change 0 ≤ (zi.ofLp 0 - 1) * ((pseudogradMat npQ *ᵥ xGNE.ofLp) npIdx0 + 0)
        rw [hphi0]; linarith
      · change 0 ≤ (zi.ofLp 0 - 1) * ((pseudogradMat npQ *ᵥ xGNE.ofLp) npIdx1 + 0)
        rw [hphi1]; linarith
    linarith
  have hnot_vgne : ¬ IsVGNE (pseudogradMat npQ) (pseudogradVec npC) npA npB npE Fin.elim0 xGNE := by
    intro hv
    have htest := hv.2 xVGNE hvgne.1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at htest
    simp only [WithLp.ofLp_sub, ofLp_pseudogradient, dotProduct, sum_sigma_fin2_fin1,
      Pi.add_apply, Pi.sub_apply, hphi0, hphi1, pseudogradVec_apply, npC] at htest
    have hd1 : xVGNE.ofLp npIdx1 = 2 := by simp [xVGNE, npIdx1, h10]
    rw [hd1] at htest
    norm_num [xVGNE, xGNE, npIdx0] at htest
  exact ⟨npQ, npC, npA, npB, npE, Fin.elim0, xVGNE, xGNE, lamVGNE, Fin.elim0,
    hQ, hnonpot, hmon, hkkt, hvgne, hvgne.isGNE hQ hmon, hgne_other, hnot_vgne⟩

end NonPotentialBenchmark

end Papers.arxiv_2608_07336
