module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "Towards A
   Goldfarb-Idnani Variant for Strongly Monotone Linear-Quadratic Games", arXiv:2605.16002v1,
   https://arxiv.org/abs/2605.16002v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16002.Preliminaries

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The GoldNash Dual Active-Set Algorithm (`arXiv:2605.16002v1`)

This module formalizes Section 4 of Alberto Bemporad, *Towards A Goldfarb-Idnani Variant for
Strongly Monotone Linear-Quadratic Games* (`arXiv:2605.16002v1`), establishing the structural,
algebraic, and rank-preservation invariants of Algorithm 1 (`GoldNash`):

1. **Working-set matrices, Schur complement, and Lemma `\ref{lem:schur}`**:
   - Augmented active constraint matrix `augActiveMatrix`
     $\bar{A}_W = \begin{bmatrix} A_W \\ E \end{bmatrix}$ and Schur complement
     `schurComplement` $\bar{S}_W = \bar{A}_W G^{-1} \bar{A}_W^\top$.
   - `dotProduct_schurComplement_mulVec_pos` and `isUnit_schurComplement` (Lemma `\ref{lem:schur}`):
     under Assumption `\ref{ass:strong_mono}` ($G_s \succ 0$) and full row rank of $\bar{A}_W$,
     $v^\top \bar{S}_W v > 0$ for all $v \neq 0$ and $\bar{S}_W$ is nonsingular.
   - `schurComplement_transpose` and `schurComplement_posDef_of_isSymm`: transpose identity
     $\bar{S}_W^\top = \bar{A}_W G^{-\top} \bar{A}_W^\top$ and symmetric positive definiteness in
     the symmetric QP case.
2. **Stationarity and tightness invariants `\eqref{eq:invariant-conditions}` and termination**:
   - `IsGoldNashInvariant` encoding `\eqref{eq:invariant}`–`\eqref{eq:E-tight}` together with
     nonnegative multipliers $\lambda_W \ge 0$, $\mu_p \ge 0$, and vanishing off-support
     multipliers.
   - `isJointKKT_of_isGoldNashInvariant_zero`: exact joint KKT certificate upon termination with
     $\mu_p = 0$ and primal feasibility $A x \le b$.
3. **Initialization `\eqref{eq:init}` and inner-loop step system
   `\eqref{eq:update}`–`\eqref{eq:dual_step}`**:
   - `goldNashInitX`, `goldNashInitNu`, `goldNashInit_solves_init_system`,
     `goldNashInit_isGoldNashInvariant`: block-elimination initialization at $W = \emptyset$.
   - `stepDualDir`, `stepPrimalDir`, `augActiveMatrix_mulVec_stepPrimalDir`,
     `G_mulVec_stepPrimalDir`, `stepUpdate_preserves_equations`: preservation of
     `\eqref{eq:stationarity-after}`–`\eqref{eq:E-tight-t}` for every step size $t \in \mathbb{R}$.
4. **Descent equivalence (Lemma `\ref{lem:descent}`), step sizes, and inductive rank
   preservation**:
   - `dotProduct_row_stepPrimalDir_eq_neg_quad` ($a_p^\top z = -z^\top G z = -z^\top G_s z \le 0$)
     and the three-way equivalence (`not_mem_rowSpan_augActiveMatrix_iff_stepPrimalDir_ne_zero`,
     `stepPrimalDir_ne_zero_iff_dotProduct_neg`,
     `not_mem_rowSpan_augActiveMatrix_iff_dotProduct_neg`).
   - `infeasible_of_no_step` (infeasibility detection when $t_1 = t_2 = +\infty$),
     `addStep_preserves_invariant_and_rank`, and `dropStep_preserves_invariant_and_rank`
     (inductive preservation of full row rank of $\bar{A}_W$ and all GoldNash invariants).
5. **End-to-end execution witness**: `twoPlayerCoupledExample_goldNash_trace` verifying the
   initialization, active-set add step, and exact termination of `GoldNash` on
   `twoPlayerCoupledExample`.

## Main declarations

- `LinearQuadraticGame.augActiveMatrix`, `LinearQuadraticGame.augActiveRhs`,
  `LinearQuadraticGame.schurComplement`,
  `LinearQuadraticGame.dotProduct_schurComplement_mulVec_pos`,
  `LinearQuadraticGame.isUnit_schurComplement`, `LinearQuadraticGame.schurComplement_transpose`,
  `LinearQuadraticGame.schurComplement_posDef_of_isSymm`.
- `LinearQuadraticGame.IsGoldNashInvariant`,
  `LinearQuadraticGame.isJointKKT_of_isGoldNashInvariant_zero`.
- `LinearQuadraticGame.goldNashInitX0`, `LinearQuadraticGame.goldNashInitNu`,
  `LinearQuadraticGame.goldNashInitX`, `LinearQuadraticGame.goldNashInit_solves_init_system`,
  `LinearQuadraticGame.augActiveMatrix_empty_rank`,
  `LinearQuadraticGame.goldNashInit_isGoldNashInvariant`.
- `LinearQuadraticGame.stepDualDir`, `LinearQuadraticGame.stepIneqDir`,
  `LinearQuadraticGame.stepEqDir`, `LinearQuadraticGame.stepPrimalDir`,
  `LinearQuadraticGame.augActiveMatrix_mulVec_stepPrimalDir`,
  `LinearQuadraticGame.G_mulVec_stepPrimalDir`,
  `LinearQuadraticGame.stepUpdate_preserves_equations`.
- `LinearQuadraticGame.dotProduct_row_stepPrimalDir_eq_neg_quad`,
  `LinearQuadraticGame.not_mem_rowSpan_augActiveMatrix_iff_stepPrimalDir_ne_zero`,
  `LinearQuadraticGame.stepPrimalDir_ne_zero_iff_dotProduct_neg`,
  `LinearQuadraticGame.not_mem_rowSpan_augActiveMatrix_iff_dotProduct_neg`.
- `LinearQuadraticGame.primalStepSize`, `LinearQuadraticGame.primalStepSize_pos`,
  `LinearQuadraticGame.primalStepSize_row_eq`, `LinearQuadraticGame.infeasible_of_no_step`,
  `LinearQuadraticGame.addStep_preserves_invariant_and_rank`,
  `LinearQuadraticGame.dropStep_preserves_invariant_and_rank`,
  `Papers.arxiv_2605_16002.twoPlayerCoupledExample_goldNash_trace`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.16002v1`), Section 4
(`\label{sec:algorithm}`):
- Algorithm `\ref{alg:goldnash}` & invariants `\eqref{eq:invariant-conditions}` (lines 269–342):
  `IsGoldNashInvariant`, `isJointKKT_of_isGoldNashInvariant_zero`.
- Initialization `\eqref{eq:init}` (lines 344–354): `goldNashInitX`, `goldNashInitNu`,
  `goldNashInit_solves_init_system`, `augActiveMatrix_empty_rank`,
  `goldNashInit_isGoldNashInvariant`.
- Step update `\eqref{eq:update}`–`\eqref{eq:dual_step}` (lines 356–400): `stepDualDir`,
  `stepPrimalDir`, `augActiveMatrix_mulVec_stepPrimalDir`, `G_mulVec_stepPrimalDir`,
  `stepUpdate_preserves_equations`.
- Lemma `\ref{lem:schur}` & asymmetry remark (lines 402–425):
  `dotProduct_schurComplement_mulVec_pos`, `isUnit_schurComplement`, `schurComplement_transpose`,
  `schurComplement_posDef_of_isSymm`.
- Lemma `\ref{lem:descent}` (lines 431–451): `dotProduct_row_stepPrimalDir_eq_neg_quad`,
  `not_mem_rowSpan_augActiveMatrix_iff_stepPrimalDir_ne_zero`,
  `stepPrimalDir_ne_zero_iff_dotProduct_neg`,
  `not_mem_rowSpan_augActiveMatrix_iff_dotProduct_neg`.
- Add/drop logic & inductive full row-rank preservation (lines 295–316, 453–458):
  `primalStepSize`, `infeasible_of_no_step`, `addStep_preserves_invariant_and_rank`,
  `dropStep_preserves_invariant_and_rank`.
-/

@[expose] public section

namespace Papers.arxiv_2605_16002

open Matrix Set
open scoped BigOperators InnerProductSpace Matrix

namespace LinearQuadraticGame

section GoldNashDefinitions

variable {ι : Type*} {act : ι → Type*} {κ ρ : Type*}

/-- Augmented active constraint matrix `Ā_W = [A_W; E]` from `\eqref{eq:Aw-tight-z}`. -/
def augActiveMatrix (game : LinearQuadraticGame ι act κ ρ) (W : Finset κ) :
    Matrix (W ⊕ ρ) (Σ i, act i) ℝ :=
  Matrix.of (Sum.elim (fun k : W ↦ game.A k.1) game.E)

/-- Augmented active right-hand side `[b_W; f]`. -/
def augActiveRhs (game : LinearQuadraticGame ι act κ ρ) (W : Finset κ) : W ⊕ ρ → ℝ :=
  Sum.elim (fun k : W ↦ game.b k.1) game.f

/-- Schur complement `S̄_W = Ā_W G⁻¹ Ā_Wᵀ` from `\eqref{eq:schur}`. -/
noncomputable def schurComplement (game : LinearQuadraticGame ι act κ ρ) (W : Finset κ)
    [Fintype ι] [∀ i, Fintype (act i)] [DecidableEq ι] [∀ i, DecidableEq (act i)] :
    Matrix (W ⊕ ρ) (W ⊕ ρ) ℝ :=
  game.augActiveMatrix W * game.G⁻¹ * (game.augActiveMatrix W)ᵀ

lemma transpose_augActiveMatrix_mulVec [Fintype ρ] (game : LinearQuadraticGame ι act κ ρ)
    (W : Finset κ) (v : W ⊕ ρ → ℝ) :
    (game.augActiveMatrix W)ᵀ *ᵥ v =
      (∑ k : W, v (Sum.inl k) • game.A k.1) + game.Eᵀ *ᵥ (fun r ↦ v (Sum.inr r)) := by
  ext p
  simp only [augActiveMatrix, mulVec, dotProduct, transpose_apply, of_apply,
    Fintype.sum_sum_type, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Iterate invariant `\eqref{eq:invariant-conditions}` for GoldNash with working set `W`,
tentative target constraint `p ∉ W`, multipliers `(lam, nu)`, and tentative multiplier `muP`:
- `\eqref{eq:invariant}`: `G x + g + Eᵀ nu + ∑_{k ∈ W} lam_k a_k + muP a_p = 0`,
- `\eqref{eq:Aw-tight}`: `A_W x = b_W`,
- `\eqref{eq:E-tight}`: `E x = f`,
- dual nonnegativity `lam_k ≥ 0` (`k ∈ W`), `lam_p = muP ≥ 0`, and `lam_k = 0` outside `W ∪ {p}`. -/
def IsGoldNashInvariant [Fintype ι] [∀ i, Fintype (act i)] [Fintype ρ]
    (game : LinearQuadraticGame ι act κ ρ) (W : Finset κ) (p : κ)
    (x : (Σ i, act i) → ℝ) (lam : κ → ℝ) (nu : ρ → ℝ) (muP : ℝ) : Prop :=
  p ∉ W ∧
    game.G *ᵥ x + game.g + game.Eᵀ *ᵥ nu + (∑ k ∈ W, lam k • game.A k) + muP • game.A p = 0 ∧
    (∀ k ∈ W, (game.A *ᵥ x) k = game.b k) ∧
    game.E *ᵥ x = game.f ∧
    (∀ k ∈ W, 0 ≤ lam k) ∧
    (∀ k, k ∉ W → k ≠ p → lam k = 0) ∧
    lam p = muP ∧
    0 ≤ muP

/-- **Optimality termination certificate (Algorithm `\ref{alg:goldnash}`, line 286)**: if an
iterate satisfies `IsGoldNashInvariant` with `muP = 0` and primal feasibility `A x ≤ b`, then
`(x, lam, nu)` solves the exact joint KKT system `\eqref{eq:KKT}`. -/
theorem isJointKKT_of_isGoldNashInvariant_zero [Fintype ι] [∀ i, Fintype (act i)]
    [Fintype κ] [Fintype ρ] {game : LinearQuadraticGame ι act κ ρ} {W : Finset κ} {p : κ}
    {x : (Σ i, act i) → ℝ} {lam : κ → ℝ} {nu : ρ → ℝ}
    (hinv : game.IsGoldNashInvariant W p x lam nu 0)
    (hprim : ∀ k, (game.A *ᵥ x) k ≤ game.b k) :
    game.IsJointKKT x lam nu := by
  classical
  rcases hinv with ⟨_, hstat, hAw, hE, hlamW, hlamOut, hlamP, _⟩
  have hlam_zero_notW : ∀ k ∉ W, lam k = 0 := by
    intro k hkW
    by_cases hkp : k = p
    · subst hkp; exact hlamP
    · exact hlamOut k hkW hkp
  have hAT : game.Aᵀ *ᵥ lam = ∑ k ∈ W, lam k • game.A k := by
    ext q
    have hsum : ∑ k : κ, lam k * game.A k q = ∑ k ∈ W, lam k * game.A k q :=
      (Finset.sum_subset (Finset.subset_univ W) fun k _ hkW ↦ by
        simp [hlam_zero_notW k hkW]).symm
    simpa [mulVec, dotProduct, transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using hsum
  rw [isJointKKT_iff_coord_comp]
  refine ⟨?_, hE, hprim, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [zero_smul, add_zero] at hstat
    rw [hAT]
    ext q
    have hq := congrFun hstat q
    simp only [Pi.add_apply, Pi.zero_apply] at hq ⊢
    linarith
  · by_cases hkW : k ∈ W
    · exact hlamW k hkW
    · rw [hlam_zero_notW k hkW]
  · by_cases hkW : k ∈ W
    · rw [hAw k hkW, sub_self, mul_zero]
    · rw [hlam_zero_notW k hkW, zero_mul]

end GoldNashDefinitions

section SchurComplementAndInit

variable {ι : Type*} {act : ι → Type*} {κ ρ : Type*}
variable [Fintype ι] [∀ i, Fintype (act i)] [Fintype ρ]
variable [DecidableEq ι] [∀ i, DecidableEq (act i)]

omit [DecidableEq ι] [(i : ι) → DecidableEq (act i)] in
private lemma linearIndependent_augActiveMatrix_row
    {game : LinearQuadraticGame ι act κ ρ} {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) :
    LinearIndependent ℝ (game.augActiveMatrix W).row := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  have hrk := hrank
  rw [Matrix.rank_eq_finrank_span_row] at hrk
  exact hrk.symm

/-- **Lemma (`\ref{lem:schur}`, positive quadratic form)**: under Assumption `\ref{ass:strong_mono}`
(`G_s ≻ 0`) and full row rank of `Ā_W`, `vᵀ S̄_W v > 0` for every nonzero `v`. -/
theorem dotProduct_schurComplement_mulVec_pos {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ))
    {v : W ⊕ ρ → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (game.schurComplement W *ᵥ v) := by
  have hrow_ind : LinearIndependent ℝ (game.augActiveMatrix W).row :=
    linearIndependent_augActiveMatrix_row hrank
  have hATv : (game.augActiveMatrix W)ᵀ *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    ext idx
    have hsum : ∑ i : W ⊕ ρ, v i • (game.augActiveMatrix W).row i = 0 := by
      ext p
      have hp := congrFun h0 p
      simpa [mulVec, dotProduct, mul_comm] using hp
    exact Fintype.linearIndependent_iff.mp hrow_ind v hsum idx
  have hpos := dotProduct_G_inv_mulVec_pos hG hATv
  have heq : ((game.augActiveMatrix W)ᵀ *ᵥ v) ⬝ᵥ (game.G⁻¹ *ᵥ ((game.augActiveMatrix W)ᵀ *ᵥ v)) =
      v ⬝ᵥ (game.schurComplement W *ᵥ v) := by
    calc ((game.augActiveMatrix W)ᵀ *ᵥ v) ⬝ᵥ (game.G⁻¹ *ᵥ ((game.augActiveMatrix W)ᵀ *ᵥ v))
        = (((game.augActiveMatrix W)ᵀ *ᵥ v) ᵥ* game.G⁻¹) ⬝ᵥ ((game.augActiveMatrix W)ᵀ *ᵥ v) :=
          dotProduct_mulVec _ _ _
      _ = ((v ᵥ* game.augActiveMatrix W) ᵥ* game.G⁻¹) ⬝ᵥ ((game.augActiveMatrix W)ᵀ *ᵥ v) := by
          rw [← vecMul_transpose, transpose_transpose]
      _ = (v ᵥ* (game.augActiveMatrix W * game.G⁻¹)) ⬝ᵥ ((game.augActiveMatrix W)ᵀ *ᵥ v) := by
          rw [vecMul_vecMul]
      _ = v ⬝ᵥ ((game.augActiveMatrix W * game.G⁻¹) *ᵥ ((game.augActiveMatrix W)ᵀ *ᵥ v)) := by
          rw [← dotProduct_mulVec]
      _ = v ⬝ᵥ (game.schurComplement W *ᵥ v) := by
          rw [schurComplement, mulVec_mulVec]
  rwa [← heq]

/-- **Lemma (`\ref{lem:schur}`)**: if `Ā_W` has full row rank and Assumption `\ref{ass:strong_mono}`
holds, then `S̄_W = Ā_W G⁻¹ Ā_Wᵀ` is invertible (`IsUnit S̄_W`). -/
theorem isUnit_schurComplement [DecidableEq κ] [DecidableEq ρ]
    {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) :
    IsUnit (game.schurComplement W) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hSv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := dotProduct_schurComplement_mulVec_pos hG hrank hv0
  rw [hSv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

omit [Fintype ρ] in
/-- Transpose formula `S̄_Wᵀ = Ā_W G⁻ᵀ Ā_Wᵀ` noted after Lemma `\ref{lem:schur}` (line 421). -/
theorem schurComplement_transpose (game : LinearQuadraticGame ι act κ ρ) (W : Finset κ) :
    (game.schurComplement W)ᵀ =
      game.augActiveMatrix W * (game.G⁻¹)ᵀ * (game.augActiveMatrix W)ᵀ := by
  rw [schurComplement, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- In the symmetric QP case (`G = Gᵀ`), `S̄_W` is symmetric positive definite. -/
theorem schurComplement_posDef_of_isSymm {game : LinearQuadraticGame ι act κ ρ}
    (hsymmG : game.G.IsSymm) (hG : game.symPartG.PosDef) {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) :
    (game.schurComplement W).PosDef := by
  have hGinv_symm : (game.G⁻¹).IsSymm := by
    have hdet : IsUnit game.G.det :=
      (Matrix.isUnit_iff_isUnit_det game.G).mp (isUnit_G_of_symPartG_posDef hG)
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymmG.eq]
  have hS_symm : (game.schurComplement W).IsSymm := by
    rw [Matrix.IsSymm, schurComplement_transpose, hGinv_symm.eq, schurComplement]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_symm fun v hv ↦ ?_
  simpa using dotProduct_schurComplement_mulVec_pos hG hrank hv

/-- Unconstrained primal initialization `x₀ = -G⁻¹ g` in Step 3 of Algorithm
`\ref{alg:goldnash}`. -/
noncomputable def goldNashInitX0 (game : LinearQuadraticGame ι act κ ρ) : (Σ i, act i) → ℝ :=
  -(game.G⁻¹ *ᵥ game.g)

/-- Equality multiplier initialization `ν₀ = (E G⁻¹ Eᵀ)⁻¹ (E x₀ - f)` in Step 3 of
Algorithm `\ref{alg:goldnash}`. -/
noncomputable def goldNashInitNu [DecidableEq ρ] (game : LinearQuadraticGame ι act κ ρ) : ρ → ℝ :=
  (game.E * game.G⁻¹ * game.Eᵀ)⁻¹ *ᵥ (game.E *ᵥ game.goldNashInitX0 - game.f)

/-- Equality-constrained primal initialization `x = x₀ - G⁻¹ Eᵀ ν₀` in Step 3 of
Algorithm `\ref{alg:goldnash}`. -/
noncomputable def goldNashInitX [DecidableEq ρ] (game : LinearQuadraticGame ι act κ ρ) :
    (Σ i, act i) → ℝ :=
  game.goldNashInitX0 - (game.G⁻¹ * game.Eᵀ) *ᵥ game.goldNashInitNu

/-- **Initialization correctness `\eqref{eq:init}`**: under Assumption `\ref{ass:strong_mono}` and
full row rank of `E`, `(goldNashInitX, goldNashInitNu)` solves the equality-constrained Nash
equilibrium system `[[G, Eᵀ], [E, 0]] [x; ν] = [-g; f]`. -/
theorem goldNashInit_solves_init_system [DecidableEq ρ]
    {game : LinearQuadraticGame ι act κ ρ} (hG : game.symPartG.PosDef)
    (hE : game.E.rank = Fintype.card ρ) :
    game.G *ᵥ game.goldNashInitX + game.g + game.Eᵀ *ᵥ game.goldNashInitNu = 0 ∧
      game.E *ᵥ game.goldNashInitX = game.f := by
  have hdetG : IsUnit game.G.det :=
    (Matrix.isUnit_iff_isUnit_det game.G).mp (isUnit_G_of_symPartG_posDef hG)
  have hdetS : IsUnit (game.E * game.G⁻¹ * game.Eᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_eqSchurComplement hG hE)
  have hGx0 : game.G *ᵥ game.goldNashInitX0 = -game.g := by
    rw [goldNashInitX0, mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv game.G hdetG, one_mulVec]
  have hGGinv : game.G *ᵥ ((game.G⁻¹ * game.Eᵀ) *ᵥ game.goldNashInitNu) =
      game.Eᵀ *ᵥ game.goldNashInitNu := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv game.G hdetG, Matrix.one_mul]
  have hstat : game.G *ᵥ game.goldNashInitX + game.g + game.Eᵀ *ᵥ game.goldNashInitNu = 0 := by
    rw [goldNashInitX, mulVec_sub, hGx0, hGGinv]
    ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]; ring
  have hEGinv : game.E *ᵥ ((game.G⁻¹ * game.Eᵀ) *ᵥ game.goldNashInitNu) =
      game.E *ᵥ game.goldNashInitX0 - game.f := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc]
    dsimp only [goldNashInitNu]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetS, one_mulVec]
  have heq : game.E *ᵥ game.goldNashInitX = game.f := by
    rw [goldNashInitX, mulVec_sub, hEGinv]
    ext r; simp only [Pi.sub_apply]; ring
  exact ⟨hstat, heq⟩

omit [DecidableEq ι] [(i : ι) → DecidableEq (act i)] in
/-- At initialization `W = ∅`, `Ā_∅` has full row rank whenever `E` has full row rank. -/
theorem augActiveMatrix_empty_rank {game : LinearQuadraticGame ι act κ ρ}
    (hE : game.E.rank = Fintype.card ρ) :
    (game.augActiveMatrix ∅).rank = Fintype.card ((∅ : Finset κ) ⊕ ρ) := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hrange : Set.range (game.augActiveMatrix ∅).row = Set.range game.E.row := by
    ext v
    simp only [Set.mem_range, Sum.exists, IsEmpty.exists_iff, false_or]
    rfl
  rw [hrange, ← Matrix.rank_eq_finrank_span_row, hE, Fintype.card_sum, Fintype.card_coe,
    Finset.card_empty, zero_add]

/-- Initialization satisfies `IsGoldNashInvariant` at `W = ∅`, `lam = 0`, `muP = 0`. -/
theorem goldNashInit_isGoldNashInvariant [DecidableEq ρ]
    {game : LinearQuadraticGame ι act κ ρ} (hG : game.symPartG.PosDef)
    (hE : game.E.rank = Fintype.card ρ) (p : κ) :
    game.IsGoldNashInvariant ∅ p game.goldNashInitX 0 game.goldNashInitNu 0 := by
  obtain ⟨hstat, heq⟩ := goldNashInit_solves_init_system hG hE
  refine ⟨Finset.notMem_empty p, ?_, fun _ hk ↦ (Finset.notMem_empty _ hk).elim, heq,
    fun _ hk ↦ (Finset.notMem_empty _ hk).elim, fun _ _ _ ↦ rfl, rfl, le_rfl⟩
  simpa using hstat

end SchurComplementAndInit

section InnerLoopStepAndDescent

variable {ι : Type*} {act : ι → Type*} {κ ρ : Type*}
variable [Fintype ι] [∀ i, Fintype (act i)] [Fintype ρ]
variable [DecidableEq ι] [∀ i, DecidableEq (act i)] [DecidableEq κ] [DecidableEq ρ]

/-- Dual step direction `r̄_W = S̄_W⁻¹ (Ā_W G⁻¹ a_p)` from `\eqref{eq:dual_step}`. -/
noncomputable def stepDualDir (game : LinearQuadraticGame ι act κ ρ) (W : Finset κ) (p : κ) :
    W ⊕ ρ → ℝ :=
  (game.schurComplement W)⁻¹ *ᵥ (game.augActiveMatrix W *ᵥ (game.G⁻¹ *ᵥ game.A p))

/-- Inequality multiplier step direction `r_W` (top block of `r̄_W`). -/
noncomputable def stepIneqDir (game : LinearQuadraticGame ι act κ ρ) (W : Finset κ) (p : κ)
    (k : W) : ℝ :=
  game.stepDualDir W p (Sum.inl k)

/-- Equality multiplier step direction `s` (bottom block of `r̄_W`). -/
noncomputable def stepEqDir (game : LinearQuadraticGame ι act κ ρ) (W : Finset κ) (p : κ)
    (r : ρ) : ℝ :=
  game.stepDualDir W p (Sum.inr r)

/-- Primal step direction `z = G⁻¹ (Ā_Wᵀ r̄_W - a_p)` from `\eqref{eq:step_G}`. -/
noncomputable def stepPrimalDir (game : LinearQuadraticGame ι act κ ρ) (W : Finset κ) (p : κ) :
    (Σ i, act i) → ℝ :=
  game.G⁻¹ *ᵥ ((game.augActiveMatrix W)ᵀ *ᵥ game.stepDualDir W p - game.A p)

/-- Stationarity relation `G z - Ā_Wᵀ r̄_W + a_p = 0` (line 386). -/
theorem G_mulVec_stepPrimalDir {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) (W : Finset κ) (p : κ) :
    game.G *ᵥ game.stepPrimalDir W p - (game.augActiveMatrix W)ᵀ *ᵥ game.stepDualDir W p +
      game.A p = 0 := by
  have hdetG : IsUnit game.G.det :=
    (Matrix.isUnit_iff_isUnit_det game.G).mp (isUnit_G_of_symPartG_posDef hG)
  rw [stepPrimalDir, mulVec_mulVec, Matrix.mul_nonsing_inv game.G hdetG, one_mulVec]
  ext q; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]; ring

/-- Primal step direction lies in the null space of `Ā_W`: `Ā_W z = 0` (`\eqref{eq:Aw-tight-z}`). -/
theorem augActiveMatrix_mulVec_stepPrimalDir {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) (p : κ) :
    game.augActiveMatrix W *ᵥ game.stepPrimalDir W p = 0 := by
  have hdetS : IsUnit (game.schurComplement W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_schurComplement hG hrank)
  have hS : game.augActiveMatrix W *ᵥ
      (game.G⁻¹ *ᵥ ((game.augActiveMatrix W)ᵀ *ᵥ game.stepDualDir W p)) =
      game.augActiveMatrix W *ᵥ (game.G⁻¹ *ᵥ game.A p) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← schurComplement]
    dsimp only [stepDualDir]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv (game.schurComplement W) hdetS, one_mulVec]
  rw [stepPrimalDir, mulVec_sub, mulVec_sub, hS, sub_self]

/-- **Step invariant preservation `\eqref{eq:stationarity-after}`–`\eqref{eq:E-tight-t}`**:
for any step size `t : ℝ`, updating `x' = x + t • z`, `lam_W' = lam_W - t • r_W`,
`nu' = nu - t • s`, and `muP' = muP + t` preserves stationarity, active inequality tightness,
and equality feasibility. -/
theorem stepUpdate_preserves_equations {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) {p : κ}
    {x : (Σ i, act i) → ℝ} {lam : κ → ℝ} {nu : ρ → ℝ} {muP : ℝ}
    (hinv : game.IsGoldNashInvariant W p x lam nu muP) (t : ℝ) :
    let z := game.stepPrimalDir W p
    let rW := game.stepIneqDir W p
    let s := game.stepEqDir W p
    game.G *ᵥ (x + t • z) + game.g + game.Eᵀ *ᵥ (nu - t • s) +
        (∑ k : W, (lam k.1 - t * rW k) • game.A k.1) + (muP + t) • game.A p = 0 ∧
      (∀ k ∈ W, (game.A *ᵥ (x + t • z)) k = game.b k) ∧
      game.E *ᵥ (x + t • z) = game.f := by
  intro z rW s
  rcases hinv with ⟨_, hstat, hAw, hE, _, _, _, _⟩
  have hAz : game.augActiveMatrix W *ᵥ z = 0 :=
    augActiveMatrix_mulVec_stepPrimalDir hG hrank p
  have hGz : game.G *ᵥ z - (game.augActiveMatrix W)ᵀ *ᵥ game.stepDualDir W p + game.A p = 0 :=
    G_mulVec_stepPrimalDir hG W p
  refine ⟨?_, fun k hkW ↦ ?_, ?_⟩
  · have hsumW : (∑ k : W, (lam k.1 - t * rW k) • game.A k.1) =
        (∑ k ∈ W, lam k • game.A k) - t • (∑ k : W, rW k • game.A k.1) := by
      rw [← Finset.sum_coe_sort W (fun k ↦ lam k • game.A k), Finset.smul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sub_smul, smul_smul]
    have hATr : (game.augActiveMatrix W)ᵀ *ᵥ game.stepDualDir W p =
        (∑ k : W, rW k • game.A k.1) + game.Eᵀ *ᵥ s :=
      transpose_augActiveMatrix_mulVec game W (game.stepDualDir W p)
    rw [mulVec_add, mulVec_smul, mulVec_sub, mulVec_smul, hsumW]
    ext q
    have h1 := congrFun hstat q
    have h2 := congrFun hGz q
    have h3 := congrFun hATr q
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 h3 ⊢
    linear_combination h1 + t * h2 + t * h3
  · have hk0 : (game.augActiveMatrix W *ᵥ z) (Sum.inl ⟨k, hkW⟩) = 0 := congrFun hAz _
    change (game.A *ᵥ z) k = 0 at hk0
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk0, mul_zero,
      add_zero, hAw k hkW]
  · have hEz : game.E *ᵥ z = 0 := funext fun r ↦ congrFun hAz (Sum.inr r)
    rw [mulVec_add, mulVec_smul, hEz, smul_zero, add_zero, hE]

/-- **Quadratic identity in Lemma `\ref{lem:descent}` (line 440)**:
`a_pᵀ z = -zᵀ G z = -zᵀ G_s z ≤ 0`. -/
theorem dotProduct_row_stepPrimalDir_eq_neg_quad {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) (p : κ) :
    (game.A p) ⬝ᵥ (game.stepPrimalDir W p) =
      -((game.stepPrimalDir W p) ⬝ᵥ (game.G *ᵥ game.stepPrimalDir W p)) ∧
      (game.A p) ⬝ᵥ (game.stepPrimalDir W p) =
        -((game.stepPrimalDir W p) ⬝ᵥ (game.symPartG *ᵥ game.stepPrimalDir W p)) := by
  let z := game.stepPrimalDir W p
  have hGz := G_mulVec_stepPrimalDir hG W p
  have hAz := augActiveMatrix_mulVec_stepPrimalDir hG hrank p
  have hdot : z ⬝ᵥ (game.G *ᵥ z - (game.augActiveMatrix W)ᵀ *ᵥ game.stepDualDir W p + game.A p) =
      0 := by
    rw [hGz, dotProduct_zero]
  have horth : z ⬝ᵥ ((game.augActiveMatrix W)ᵀ *ᵥ game.stepDualDir W p) = 0 := by
    calc z ⬝ᵥ ((game.augActiveMatrix W)ᵀ *ᵥ game.stepDualDir W p)
        = ((game.augActiveMatrix W)ᵀ *ᵥ game.stepDualDir W p) ⬝ᵥ z := dotProduct_comm _ _
      _ = (game.stepDualDir W p) ⬝ᵥ (game.augActiveMatrix W *ᵥ z) := by
          rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]
      _ = 0 := by rw [hAz, dotProduct_zero]
  rw [dotProduct_add, dotProduct_sub, horth, sub_zero] at hdot
  have h1 : (game.A p) ⬝ᵥ z = -(z ⬝ᵥ (game.G *ᵥ z)) := by
    rw [dotProduct_comm]
    linarith
  have h2 : (game.A p) ⬝ᵥ z = -(z ⬝ᵥ (game.symPartG *ᵥ z)) := by
    rw [h1, symPartG_def, dotProduct_symPartMatrix_mulVec]
  exact ⟨h1, h2⟩

/-- **Lemma (`\ref{lem:descent}`, `(i) ↔ (ii)`)**: `a_p ∉ rowspan(Ā_W)` if and only if `z ≠ 0`. -/
theorem not_mem_rowSpan_augActiveMatrix_iff_stepPrimalDir_ne_zero
    {game : LinearQuadraticGame ι act κ ρ} (hG : game.symPartG.PosDef) {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) (p : κ) :
    game.A p ∉ Submodule.span ℝ (Set.range (game.augActiveMatrix W).row) ↔
      game.stepPrimalDir W p ≠ 0 := by
  let z := game.stepPrimalDir W p
  constructor
  · intro hnotin hz0
    apply hnotin
    have hGz := G_mulVec_stepPrimalDir hG W p
    rw [hz0, mulVec_zero, zero_sub] at hGz
    have hap : game.A p = ∑ idx : W ⊕ ρ,
        game.stepDualDir W p idx • (game.augActiveMatrix W).row idx := by
      ext q
      have hq := congrFun hGz q
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, mulVec, dotProduct, transpose_apply,
        Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] at hq ⊢
      linarith
    rw [hap]
    exact Submodule.sum_mem _ fun idx _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  · intro hz0 hmem
    have horth : ∀ w ∈ Submodule.span ℝ (Set.range (game.augActiveMatrix W).row),
        w ⬝ᵥ z = 0 := by
      intro w hw
      have hAz := augActiveMatrix_mulVec_stepPrimalDir hG hrank p
      refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
        (fun u v _ _ hu hv ↦ by rw [add_dotProduct, hu, hv, add_zero])
        (fun a u _ hu ↦ by rw [smul_dotProduct, hu, smul_zero]) hw
      rcases hu with ⟨idx, rfl⟩
      exact congrFun hAz idx
    have hap0 : (game.A p) ⬝ᵥ z = 0 := horth (game.A p) hmem
    have hquad := (dotProduct_row_stepPrimalDir_eq_neg_quad hG hrank p).2
    have hpos : 0 < z ⬝ᵥ (game.symPartG *ᵥ z) := by
      simpa using hG.dotProduct_mulVec_pos hz0
    linarith

/-- **Lemma (`\ref{lem:descent}`, `(ii) ↔ (iii)`)**: `z ≠ 0` if and only if `a_pᵀ z < 0`. -/
theorem stepPrimalDir_ne_zero_iff_dotProduct_neg
    {game : LinearQuadraticGame ι act κ ρ} (hG : game.symPartG.PosDef) {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) (p : κ) :
    game.stepPrimalDir W p ≠ 0 ↔ (game.A p) ⬝ᵥ (game.stepPrimalDir W p) < 0 := by
  have hquad := (dotProduct_row_stepPrimalDir_eq_neg_quad hG hrank p).2
  constructor
  · intro hz0
    have hpos : 0 < (game.stepPrimalDir W p) ⬝ᵥ (game.symPartG *ᵥ game.stepPrimalDir W p) := by
      simpa using hG.dotProduct_mulVec_pos hz0
    linarith
  · intro hlt hz0
    rw [hz0, dotProduct_zero] at hlt
    exact lt_irrefl 0 hlt

/-- **Lemma (`\ref{lem:descent}`, `(i) ↔ (iii)`)**: `a_p ∉ rowspan(Ā_W)` if and only if
`a_pᵀ z < 0`. -/
theorem not_mem_rowSpan_augActiveMatrix_iff_dotProduct_neg
    {game : LinearQuadraticGame ι act κ ρ} (hG : game.symPartG.PosDef) {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) (p : κ) :
    game.A p ∉ Submodule.span ℝ (Set.range (game.augActiveMatrix W).row) ↔
      (game.A p) ⬝ᵥ (game.stepPrimalDir W p) < 0 :=
  (not_mem_rowSpan_augActiveMatrix_iff_stepPrimalDir_ne_zero hG hrank p).trans
    (stepPrimalDir_ne_zero_iff_dotProduct_neg hG hrank p)

end InnerLoopStepAndDescent

section StepSizesAndInductiveRank

variable {ι : Type*} {act : ι → Type*} {κ ρ : Type*}
variable [Fintype ι] [∀ i, Fintype (act i)] [Fintype ρ]
variable [DecidableEq ι] [∀ i, DecidableEq (act i)] [DecidableEq κ] [DecidableEq ρ]

/-- Primal blocking step size `t₂ = -(a_pᵀ x - b_p) / (a_pᵀ z)` from line 296 of
Algorithm `\ref{alg:goldnash}`. -/
noncomputable def primalStepSize (game : LinearQuadraticGame ι act κ ρ) (W : Finset κ) (p : κ)
    (x : (Σ i, act i) → ℝ) : ℝ :=
  -((game.A *ᵥ x) p - game.b p) / ((game.A p) ⬝ᵥ (game.stepPrimalDir W p))

/-- When constraint `p` is violated (`(A x)_p > b_p`) and `a_pᵀ z < 0`, `t₂ > 0`. -/
theorem primalStepSize_pos (game : LinearQuadraticGame ι act κ ρ) (W : Finset κ) (p : κ)
    (x : (Σ i, act i) → ℝ) (hviol : game.b p < (game.A *ᵥ x) p)
    (hdesc : (game.A p) ⬝ᵥ (game.stepPrimalDir W p) < 0) :
    0 < game.primalStepSize W p x := by
  rw [primalStepSize]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (sub_pos.mpr hviol)) hdesc

/-- At `t = t₂`, constraint `p` holds with equality: `(A (x + t₂ z))_p = b_p`. -/
theorem primalStepSize_row_eq (game : LinearQuadraticGame ι act κ ρ) (W : Finset κ) (p : κ)
    (x : (Σ i, act i) → ℝ) (hdesc : (game.A p) ⬝ᵥ (game.stepPrimalDir W p) < 0) :
    (game.A *ᵥ (x + game.primalStepSize W p x • game.stepPrimalDir W p)) p = game.b p := by
  have hne : (game.A p) ⬝ᵥ (game.stepPrimalDir W p) ≠ 0 := hdesc.ne
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change (game.A *ᵥ x) p + game.primalStepSize W p x * ((game.A p) ⬝ᵥ game.stepPrimalDir W p) =
    game.b p
  rw [primalStepSize, div_mul_cancel₀ _ hne]
  ring

/-- **Infeasibility detection certificate (Algorithm `\ref{alg:goldnash}`, line 302)**: if
constraint `p` is violated (`(A x)_p > b_p`), `a_pᵀ z ≥ 0` (so `z = 0`), and `r_W ≤ 0`
(`t₁ = t₂ = +∞`), then `game.feasibleSet` is empty. -/
theorem infeasible_of_no_step {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) {p : κ}
    {x : (Σ i, act i) → ℝ} {lam : κ → ℝ} {nu : ρ → ℝ} {muP : ℝ}
    (hinv : game.IsGoldNashInvariant W p x lam nu muP)
    (hviol : game.b p < (game.A *ᵥ x) p)
    (hnodesc : 0 ≤ (game.A p) ⬝ᵥ (game.stepPrimalDir W p))
    (hnodrop : ∀ k : W, game.stepIneqDir W p k ≤ 0) :
    game.feasibleSet = ∅ := by
  ext y
  simp only [mem_feasibleSet_iff, isFeasible_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hyA, hyE⟩
  rcases hinv with ⟨_, _, hAw, hE, _, _, _, _⟩
  have hz0 : game.stepPrimalDir W p = 0 := by
    by_contra hz
    have hlt := (stepPrimalDir_ne_zero_iff_dotProduct_neg hG hrank p).mp hz
    linarith
  have hGz := G_mulVec_stepPrimalDir hG W p
  rw [hz0, mulVec_zero, zero_sub] at hGz
  have hap : game.A p = (game.augActiveMatrix W)ᵀ *ᵥ game.stepDualDir W p := by
    ext q
    have hq := congrFun hGz q
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hq ⊢
    linarith
  have hdot_ge : 0 ≤ (game.A p) ⬝ᵥ (y - x) := by
    rw [hap, transpose_augActiveMatrix_mulVec, add_dotProduct, sum_dotProduct]
    have h1 : 0 ≤ ∑ k : W, (game.stepDualDir W p (Sum.inl k) • game.A k.1) ⬝ᵥ (y - x) := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul]
      have hdiff : game.A k.1 ⬝ᵥ (y - x) ≤ 0 := by
        rw [dotProduct_sub]
        change (game.A *ᵥ y) k.1 - (game.A *ᵥ x) k.1 ≤ 0
        rw [hAw k.1 k.2]
        linarith [hyA k.1]
      exact mul_nonneg_of_nonpos_of_nonpos (hnodrop k) hdiff
    have h2 : (game.Eᵀ *ᵥ fun r ↦ game.stepDualDir W p (Sum.inr r)) ⬝ᵥ (y - x) = 0 := by
      calc (game.Eᵀ *ᵥ fun r ↦ game.stepDualDir W p (Sum.inr r)) ⬝ᵥ (y - x)
          = (fun r ↦ game.stepDualDir W p (Sum.inr r)) ⬝ᵥ (game.E *ᵥ (y - x)) := by
            rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]
        _ = 0 := by rw [mulVec_sub, hyE, hE, sub_self, dotProduct_zero]
    linarith
  rw [dotProduct_sub] at hdot_ge
  change 0 ≤ (game.A *ᵥ y) p - (game.A *ᵥ x) p at hdot_ge
  linarith [hyA p]

omit [DecidableEq ι] [(i : ι) → DecidableEq (act i)] [DecidableEq ρ] in
/-- Adding a linearly independent row preserves full row rank of `augActiveMatrix (insert p W)`. -/
theorem augActiveMatrix_insert_rank
    {game : LinearQuadraticGame ι act κ ρ} {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) {p : κ} (hpW : p ∉ W)
    (hnotspan : game.A p ∉ Submodule.span ℝ (Set.range (game.augActiveMatrix W).row)) :
    (game.augActiveMatrix (insert p W)).rank = Fintype.card ((insert p W : Finset κ) ⊕ ρ) := by
  have hrow_ind : LinearIndependent ℝ (game.augActiveMatrix W).row :=
    linearIndependent_augActiveMatrix_row hrank
  have hins_ind : LinearIndependent ℝ (game.augActiveMatrix (insert p W)).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    let cP : ℝ := c (Sum.inl ⟨p, Finset.mem_insert_self p W⟩)
    let cW : W ⊕ ρ → ℝ := fun idx ↦ match idx with
      | Sum.inl k => c (Sum.inl ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
      | Sum.inr r => c (Sum.inr r)
    have hsplit : (∑ idx : (insert p W : Finset κ) ⊕ ρ,
        c idx • (game.augActiveMatrix (insert p W)).row idx) =
        cP • game.A p + ∑ idx : W ⊕ ρ, cW idx • (game.augActiveMatrix W).row idx := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
      congr 1
      have hW_eq : (∑ k : (insert p W : Finset κ),
          c (Sum.inl k) • (game.augActiveMatrix (insert p W)).row (Sum.inl k)) =
          cP • game.A p + ∑ k : W, cW (Sum.inl k) • (game.augActiveMatrix W).row (Sum.inl k) := by
        let fIns : κ → (Σ i, act i) → ℝ := fun k ↦
          if hk : k ∈ insert p W then c (Sum.inl ⟨k, hk⟩) • game.A k else 0
        have h1 : (∑ k : (insert p W : Finset κ),
            c (Sum.inl k) • (game.augActiveMatrix (insert p W)).row (Sum.inl k)) =
            ∑ k ∈ insert p W, fIns k := by
          rw [← Finset.sum_coe_sort (insert p W) fIns]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk : k.1 ∈ insert p W := k.2
          simp only [fIns, hk, ↓reduceDIte]
          rfl
        have h2 : (∑ k : W, cW (Sum.inl k) • (game.augActiveMatrix W).row (Sum.inl k)) =
            ∑ k ∈ W, fIns k := by
          rw [← Finset.sum_coe_sort W fIns]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk : k.1 ∈ insert p W := Finset.mem_insert_of_mem k.2
          simp only [fIns, cW, hk, ↓reduceDIte]
          rfl
        have hp : p ∈ insert p W := Finset.mem_insert_self p W
        rw [h1, h2, Finset.sum_insert hpW]
        simp only [fIns, cP, hp, ↓reduceDIte]
      exact hW_eq
    rw [hsplit] at hsum
    have hcP : cP = 0 := by
      by_contra hne
      apply hnotspan
      have hmem : game.A p = (-cP⁻¹) •
          ∑ idx : W ⊕ ρ, cW idx • (game.augActiveMatrix W).row idx := by
        have h1 : cP • game.A p = -(∑ idx : W ⊕ ρ, cW idx • (game.augActiveMatrix W).row idx) :=
          eq_neg_of_add_eq_zero_left hsum
        calc game.A p = (cP⁻¹ * cP) • game.A p := by rw [inv_mul_cancel₀ hne, one_smul]
          _ = cP⁻¹ • (cP • game.A p) := (smul_smul _ _ _).symm
          _ = (-cP⁻¹) • ∑ idx : W ⊕ ρ, cW idx • (game.augActiveMatrix W).row idx := by
              rw [h1, smul_neg, neg_smul]
      rw [hmem]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun idx _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩))
    rw [hcP, zero_smul, zero_add] at hsum
    have hcW : cW = 0 := funext (Fintype.linearIndependent_iff.mp hrow_ind cW hsum)
    intro idx
    rcases idx with k | r
    · by_cases hkp : k.1 = p
      · have hkeq : k = ⟨p, Finset.mem_insert_self p W⟩ := Subtype.ext hkp
        rw [hkeq]
        exact hcP
      · have hkW : k.1 ∈ W := (Finset.mem_insert.mp k.2).resolve_left hkp
        have hkeq : k = ⟨k.1, Finset.mem_insert_of_mem hkW⟩ := Subtype.ext rfl
        rw [hkeq]
        exact congrFun hcW (Sum.inl ⟨k.1, hkW⟩)
    · exact congrFun hcW (Sum.inr r)
  rw [Matrix.rank_eq_finrank_span_row]
  exact finrank_span_eq_card hins_ind

/-- **Add-step preservation theorem (Algorithm `\ref{alg:goldnash}`, line 310 & lines 456–458)**:
when `t₂ ≤ t₁` (`∀ k : W, t₂ * r_W k ≤ lam k.1`), adding target constraint `p` to `W` at step
size `t₂` preserves both full row rank of `Ā_{W ∪ {p}}` and `IsGoldNashInvariant`. -/
theorem addStep_preserves_invariant_and_rank
    {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) {p pNext : κ}
    {x : (Σ i, act i) → ℝ} {lam : κ → ℝ} {nu : ρ → ℝ} {muP : ℝ}
    (hinv : game.IsGoldNashInvariant W p x lam nu muP)
    (hviol : game.b p < (game.A *ᵥ x) p)
    (hdesc : (game.A p) ⬝ᵥ (game.stepPrimalDir W p) < 0)
    (hdual_ok : ∀ k : W, game.primalStepSize W p x * game.stepIneqDir W p k ≤ lam k.1)
    (hpNext : pNext ∉ insert p W) :
    let t := game.primalStepSize W p x
    let x' := x + t • game.stepPrimalDir W p
    let lam' : κ → ℝ := fun k ↦
      if hk : k ∈ W then lam k - t * game.stepIneqDir W p ⟨k, hk⟩
      else if k = p then muP + t else 0
    let nu' := nu - t • game.stepEqDir W p
    (game.augActiveMatrix (insert p W)).rank = Fintype.card ((insert p W : Finset κ) ⊕ ρ) ∧
      game.IsGoldNashInvariant (insert p W) pNext x' lam' nu' 0 := by
  intro t x' lam' nu'
  have hpW : p ∉ W := hinv.1
  have hnotspan : game.A p ∉ Submodule.span ℝ (Set.range (game.augActiveMatrix W).row) :=
    (not_mem_rowSpan_augActiveMatrix_iff_dotProduct_neg hG hrank p).mpr hdesc
  refine ⟨augActiveMatrix_insert_rank hrank hpW hnotspan, hpNext, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl⟩
  · obtain ⟨hstat', _, _⟩ := stepUpdate_preserves_equations hG hrank hinv t
    have hsum_ins : (∑ k ∈ insert p W, lam' k • game.A k) =
        (∑ k : W, (lam k.1 - t * game.stepIneqDir W p k) • game.A k.1) +
          (muP + t) • game.A p := by
      rw [Finset.sum_insert hpW, add_comm]
      congr 1
      · rw [← Finset.sum_coe_sort W (fun k ↦ lam' k • game.A k)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [lam', k.2]
      · simp [lam', hpW]
    rw [zero_smul, add_zero, hsum_ins, ← add_assoc]
    exact hstat'
  · intro k hk
    rcases Finset.mem_insert.mp hk with hkp | hkW
    · rw [hkp]
      exact primalStepSize_row_eq game W p x hdesc
    · exact (stepUpdate_preserves_equations hG hrank hinv t).2.1 k hkW
  · exact (stepUpdate_preserves_equations hG hrank hinv t).2.2
  · intro k hk
    rcases Finset.mem_insert.mp hk with hkp | hkW
    · rw [hkp]
      simp only [lam', hpW, ↓reduceDIte, ↓reduceIte]
      have ht_pos := primalStepSize_pos game W p x hviol hdesc
      linarith [hinv.2.2.2.2.2.2.2]
    · simp only [lam', hkW, ↓reduceDIte]
      linarith [hdual_ok ⟨k, hkW⟩]
  · intro k hk _
    have hkW : k ∉ W := fun h ↦ hk (Finset.mem_insert_of_mem h)
    have hkp : k ≠ p := fun h ↦ hk (h ▸ Finset.mem_insert_self p W)
    simp [lam', hkW, hkp]
  · have hpW' : pNext ∉ W := fun h ↦ hpNext (Finset.mem_insert_of_mem h)
    have hp_ne : pNext ≠ p := fun h ↦ hpNext (h ▸ Finset.mem_insert_self p W)
    simp [lam', hpW', hp_ne]

omit [DecidableEq ι] [(i : ι) → DecidableEq (act i)] [DecidableEq ρ] in
/-- Dropping a row from a full row-rank `augActiveMatrix W` preserves full row rank
(line 458 of `main.tex`). -/
theorem augActiveMatrix_erase_rank
    {game : LinearQuadraticGame ι act κ ρ} {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) (jStar : κ) :
    (game.augActiveMatrix (W.erase jStar)).rank =
      Fintype.card ((W.erase jStar : Finset κ) ⊕ ρ) := by
  have hrow_ind : LinearIndependent ℝ (game.augActiveMatrix W).row :=
    linearIndependent_augActiveMatrix_row hrank
  let inj : (W.erase jStar : Finset κ) ⊕ ρ → W ⊕ ρ := fun idx ↦ match idx with
    | Sum.inl k => Sum.inl ⟨k.1, Finset.mem_of_mem_erase k.2⟩
    | Sum.inr r => Sum.inr r
  have hinj : Function.Injective inj := by
    rintro (k₁ | r₁) (k₂ | r₂) h
    · simp only [inj, Sum.inl.injEq] at h
      exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj h))
    · simp only [inj, reduceCtorEq] at h
    · simp only [inj, reduceCtorEq] at h
    · simp only [inj, Sum.inr.injEq] at h
      exact congrArg Sum.inr h
  have hcomp : (game.augActiveMatrix (W.erase jStar)).row =
      (game.augActiveMatrix W).row ∘ inj := by
    ext idx q
    rcases idx with k | r <;> rfl
  rw [Matrix.rank_eq_finrank_span_row, hcomp]
  exact finrank_span_eq_card (hrow_ind.comp inj hinj)

/-- **Drop-step preservation theorem (Algorithm `\ref{alg:goldnash}`, lines 312–315 & line 458)**:
when `t₁ < t₂` (`0 ≤ t`, `∀ k : W, t * r_W k ≤ lam k.1`) and `jStar ∈ W` reaches zero multiplier
`lam jStar - t * r_W ⟨jStar, hjStar⟩ = 0`, dropping `jStar` from `W` preserves full row rank of
`Ā_{W \setminus {jStar}}` and `IsGoldNashInvariant`. -/
theorem dropStep_preserves_invariant_and_rank
    {game : LinearQuadraticGame ι act κ ρ}
    (hG : game.symPartG.PosDef) {W : Finset κ}
    (hrank : (game.augActiveMatrix W).rank = Fintype.card (W ⊕ ρ)) {p : κ}
    {x : (Σ i, act i) → ℝ} {lam : κ → ℝ} {nu : ρ → ℝ} {muP : ℝ}
    (hinv : game.IsGoldNashInvariant W p x lam nu muP)
    {t : ℝ} (ht_nonneg : 0 ≤ t)
    (hdual_ok : ∀ k : W, t * game.stepIneqDir W p k ≤ lam k.1)
    {jStar : κ} (hjStar : jStar ∈ W)
    (hdrop : lam jStar - t * game.stepIneqDir W p ⟨jStar, hjStar⟩ = 0) :
    let x' := x + t • game.stepPrimalDir W p
    let lam' : κ → ℝ := fun k ↦
      if k = jStar then 0
      else if hk : k ∈ W then lam k - t * game.stepIneqDir W p ⟨k, hk⟩
      else if k = p then muP + t else 0
    let nu' := nu - t • game.stepEqDir W p
    (game.augActiveMatrix (W.erase jStar)).rank =
        Fintype.card ((W.erase jStar : Finset κ) ⊕ ρ) ∧
      game.IsGoldNashInvariant (W.erase jStar) p x' lam' nu' (muP + t) := by
  intro x' lam' nu'
  have hpW : p ∉ W := hinv.1
  have hjne_p : jStar ≠ p := fun h ↦ hpW (h ▸ hjStar)
  refine ⟨augActiveMatrix_erase_rank hrank jStar,
    fun hmem ↦ hpW (Finset.mem_of_mem_erase hmem), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hstat', _, _⟩ := stepUpdate_preserves_equations hG hrank hinv t
    let fW : κ → (Σ i, act i) → ℝ := fun k ↦
      if hk : k ∈ W then (lam k - t * game.stepIneqDir W p ⟨k, hk⟩) • game.A k else 0
    have hsplit := Finset.add_sum_erase W fW hjStar
    have hjterm : fW jStar = 0 := by simp [fW, hjStar, hdrop]
    rw [hjterm, zero_add] at hsplit
    have hsum_er : (∑ k ∈ W.erase jStar, lam' k • game.A k) =
        ∑ k : W, (lam k.1 - t * game.stepIneqDir W p k) • game.A k.1 := by
      calc ∑ k ∈ W.erase jStar, lam' k • game.A k
          = ∑ k ∈ W.erase jStar, fW k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rcases Finset.mem_erase.mp hk with ⟨hne, hkW⟩
            simp [lam', fW, hne, hkW]
        _ = ∑ k ∈ W, fW k := hsplit
        _ = ∑ k : W, fW k.1 := (Finset.sum_coe_sort W fW).symm
        _ = ∑ k : W, (lam k.1 - t * game.stepIneqDir W p k) • game.A k.1 := by
            refine Finset.sum_congr rfl fun k _ ↦ by simp [fW, k.2]
    rw [hsum_er]
    exact hstat'
  · intro k hk
    exact (stepUpdate_preserves_equations hG hrank hinv t).2.1 k (Finset.mem_of_mem_erase hk)
  · exact (stepUpdate_preserves_equations hG hrank hinv t).2.2
  · intro k hk
    rcases Finset.mem_erase.mp hk with ⟨hne, hkW⟩
    simp only [lam', hne, ↓reduceIte, hkW, ↓reduceDIte]
    linarith [hdual_ok ⟨k, hkW⟩]
  · intro k hk_not_er hk_ne_p
    by_cases hkj : k = jStar
    · simp [lam', hkj]
    · have hkW : k ∉ W := fun h ↦ hk_not_er (Finset.mem_erase.mpr ⟨hkj, h⟩)
      simp [lam', hkj, hkW, hk_ne_p]
  · simp [lam', hjne_p.symm, hpW]
  · linarith [hinv.2.2.2.2.2.2.2]

end StepSizesAndInductiveRank

end LinearQuadraticGame

/-! ### End-to-End Execution Witness on `twoPlayerCoupledExample` -/

section GoldNashExecutionWitness

/-- End-to-end verification of `GoldNash` on `twoPlayerCoupledExample`:
1. At `W = ∅`, initialization produces `x₀ = (0, 2)` and `ν₀ = -2`, which violates constraint `1`
   (`x₂ ≤ 3/2`) while satisfying constraint `0` (`x₁ ≤ 1`).
2. Targeting `p = 1`, the step direction is `z = (1/3, -1/3)`, `s = 1/3`, with descent
   `a₁ᵀ z = -1/3 < 0` and primal step size `t₂ = 3/2`.
3. Adding `1` to `W` yields `W₁ = {1}`, `x₁ = (1/2, 3/2)`, `lam₁ = ![0, 3/2]`, `ν₁ = ![-5/2]`,
   satisfying `IsGoldNashInvariant` with `muP = 0` and full primal feasibility `A x₁ ≤ b`, hence
   terminating at the unique v-GNE. -/
theorem twoPlayerCoupledExample_goldNash_trace :
    let x₀ : (Σ _ : Fin 2, Fin 1) → ℝ := fun p ↦ if p.1 = 0 then 0 else 2
    let nu₀ : Fin 1 → ℝ := ![-2]
    let z : (Σ _ : Fin 2, Fin 1) → ℝ := fun p ↦ if p.1 = 0 then 1 / 3 else -(1 / 3)
    let x₁ : (Σ _ : Fin 2, Fin 1) → ℝ := fun p ↦ if p.1 = 0 then 1 / 2 else 3 / 2
    let lam₁ : Fin 2 → ℝ := ![0, 3 / 2]
    let nu₁ : Fin 1 → ℝ := ![-5 / 2]
    twoPlayerCoupledExample.IsGoldNashInvariant ∅ 1 x₀ 0 nu₀ 0 ∧
      twoPlayerCoupledExample.b 1 < (twoPlayerCoupledExample.A *ᵥ x₀) 1 ∧
      (twoPlayerCoupledExample.A 1) ⬝ᵥ z < 0 ∧
      twoPlayerCoupledExample.IsGoldNashInvariant {1} 0 x₁ lam₁ nu₁ 0 ∧
      (∀ k, (twoPlayerCoupledExample.A *ᵥ x₁) k ≤ twoPlayerCoupledExample.b k) ∧
      twoPlayerCoupledExample.IsJointKKT x₁ lam₁ nu₁ := by
  intro x₀ nu₀ z x₁ lam₁ nu₁
  have hinv0 : twoPlayerCoupledExample.IsGoldNashInvariant ∅ 1 x₀ 0 nu₀ 0 := by
    refine ⟨Finset.notMem_empty 1, ?_, fun _ hk ↦ (Finset.notMem_empty _ hk).elim, ?_,
      fun _ hk ↦ (Finset.notMem_empty _ hk).elim, fun _ _ _ ↦ rfl, rfl, le_rfl⟩
    · ext p
      rcases p with ⟨i, a⟩
      rw [twoPlayerCoupledExample_def]
      fin_cases i <;> fin_cases a <;>
        simp [x₀, nu₀, mulVec, dotProduct, Fintype.sum_sigma]
      norm_num
    · ext r; fin_cases r
      rw [twoPlayerCoupledExample_def]
      simp [x₀, mulVec, dotProduct, Fintype.sum_sigma]
  have hviol : twoPlayerCoupledExample.b 1 < (twoPlayerCoupledExample.A *ᵥ x₀) 1 := by
    rw [twoPlayerCoupledExample_def]
    simp [x₀, mulVec, dotProduct, Fintype.sum_sigma]
    norm_num
  have hdesc : (twoPlayerCoupledExample.A 1) ⬝ᵥ z < 0 := by
    rw [twoPlayerCoupledExample_def]
    simp [z, dotProduct, Fintype.sum_sigma]
  have hinv1 : twoPlayerCoupledExample.IsGoldNashInvariant {1} 0 x₁ lam₁ nu₁ 0 := by
    refine ⟨by simp, ?_, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, fun k hk1 hk0 ↦ ?_, rfl, le_rfl⟩
    · ext p
      rcases p with ⟨i, a⟩
      rw [twoPlayerCoupledExample_def]
      fin_cases i <;> fin_cases a <;>
        (simp [x₁, lam₁, nu₁, mulVec, dotProduct, Fintype.sum_sigma]; norm_num)
    · simp only [Finset.mem_singleton] at hk
      subst hk
      rw [twoPlayerCoupledExample_def]
      simp [x₁, mulVec, dotProduct, Fintype.sum_sigma]
    · ext r; fin_cases r
      rw [twoPlayerCoupledExample_def]
      simp [x₁, mulVec, dotProduct, Fintype.sum_sigma]
      norm_num
    · simp only [Finset.mem_singleton] at hk
      subst hk
      simp [lam₁]
      norm_num
    · fin_cases k
      · exact absurd rfl hk0
      · exact absurd (Finset.mem_singleton_self 1) hk1
  have hprim : ∀ k, (twoPlayerCoupledExample.A *ᵥ x₁) k ≤ twoPlayerCoupledExample.b k := by
    intro k
    rw [twoPlayerCoupledExample_def]
    fin_cases k
    · simp [x₁, mulVec, dotProduct, Fintype.sum_sigma]
      norm_num
    · simp [x₁, mulVec, dotProduct, Fintype.sum_sigma]
  exact ⟨hinv0, hviol, hdesc, hinv1, hprim,
    twoPlayerCoupledExample.isJointKKT_of_isGoldNashInvariant_zero hinv1 hprim⟩

end GoldNashExecutionWitness

end Papers.arxiv_2605_16002
