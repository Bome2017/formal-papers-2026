module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał P. Karpowicz and Gilbert Strang, "Generalized Inverses of Matrix Products: From Fundamental
Subspaces to Randomized Decompositions", arXiv:2602.00386 (preprint dated 2026-01-30),
https://arxiv.org/abs/2602.00386. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_00386/README.md. -/

public import Papers.arxiv_2602_00386.Basic
public import Papers.arxiv_2602_00386.Subspaces

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Non-Reflexive `{1}`-Inverse Subspace Interactions and Penrose's Matrix Equation

This module formalizes Section 4.2 and the Section 5 introduction of Karpowicz and Strang,
*Generalized Inverses of Matrix Products: From Fundamental Subspaces to Randomized Decompositions*
(`arXiv:2602.00386v1`, dated 2026-01-30): the worked `3 × 2` / `2 × 3` rank-mismatch
example where `Ag` is an inner `{1}`-inverse of `A` that fails the `{2}`-inverse identity, its
reduced row echelon factorizations, exact four-subspace descriptions, subspace inclusions,
nontrivial subspace intersections, and orthogonal-projection vector decompositions (Figure 5),
followed by the general `{1}`-inverse solution of `A *ᵥ x = b` and Penrose's solvability and
affine parametrization theorem for `Cbar * X * Rbar = A` (Theorem 3).

## Main declarations

- `Papers.arxiv_2602_00386.subspace_interaction_example_inverses_rank`,
  `Papers.arxiv_2602_00386.subspace_interaction_example_rref`,
  `Papers.arxiv_2602_00386.subspace_interaction_example_subspaces`,
  `Papers.arxiv_2602_00386.subspace_interaction_example_inclusions`,
  `Papers.arxiv_2602_00386.subspace_interaction_ker_inter_range_nonempty`,
  `Papers.arxiv_2602_00386.subspace_interaction_example_vector`,
  `Papers.arxiv_2602_00386.innerInverse_mulVec_affine_eq`,
  `Papers.arxiv_2602_00386.forall_innerInverse_mulVec_affine_eq_iff`,
  `Papers.arxiv_2602_00386.subspace_interaction_recovery_not_in_rowSpace_counterexample`:
  complete formalization of the worked `3 × 2` / `2 × 3` non-reflexive `{1}`-inverse example,
  reduced row echelon factorizations, four-subspace lattice, intersection witness,
  orthogonal-projection decompositions, exact affine recovery criterion, and row-space
  counterexample.
- `Papers.arxiv_2602_00386.mulVec_eq_iff_exists_of_isInnerInverse`: affine parametrization
  `x = G *ᵥ b + (1 - G * A) *ᵥ z` of all solutions to `A *ᵥ x = b` for `b ∈ range A` using an
  inner `{1}`-inverse `G` alone.
- `Papers.arxiv_2602_00386.exists_mul_mul_eq_iff`,
  `Papers.arxiv_2602_00386.mul_mul_eq_iff_exists`,
  `Papers.arxiv_2602_00386.isInnerInverse_iff_param`: Penrose's consistency condition and
  general solution for `Cbar * X * Rbar = A`, together with the induced affine parametrization of
  all inner `{1}`-inverses of `A`.

## Source correspondence

* Section 4.2 (lines 580–761, Figure 5):
  `subspace_interaction_example_inverses_rank`, `subspace_interaction_example_rref`,
  `subspace_interaction_example_subspaces`, `subspace_interaction_example_inclusions`,
  `subspace_interaction_ker_inter_range_nonempty`, `subspace_interaction_example_vector`,
  `innerInverse_mulVec_affine_eq`, `forall_innerInverse_mulVec_affine_eq_iff`,
  `subspace_interaction_recovery_not_in_rowSpace_counterexample`.
* Section 5 intro (Theorem 3, lines 768–813):
  `mulVec_eq_iff_exists_of_isInnerInverse`, `exists_mul_mul_eq_iff`, `mul_mul_eq_iff_exists`,
  `isInnerInverse_iff_param`.

## Formalization notes

* Section 4.2 (line 641, `arXiv:2602.00386v1`): for the worked `3 × 2` matrix `A` and `2 × 3`
  inner `{1}`-inverse `Ag`, the prose states `ker A ∩ range Ag = {0}`. Because `range Ag = ℝ²`,
  this intersection equals `ker A = span {(0, 1)}` and is nontrivial; witnessed by
  `subspace_interaction_ker_inter_range_nonempty`.
* Section 4.2 (lines 651–656, `arXiv:2602.00386v1`): the prose states that recovering `x` from
  `b = A *ᵥ x + (1 - A * G) *ᵥ w` requires `(G * A) *ᵥ x ∈ LinearMap.range Aᵀ.mulVecLin` and
  `(1 - A * G) *ᵥ w ∈ LinearMap.ker G.mulVecLin`. In fact,
  `G *ᵥ (A *ᵥ x + (1 - A * G) *ᵥ w) = (G * A) *ᵥ x + (G - G * A * G) *ᵥ w`
  (`innerInverse_mulVec_affine_eq`), so recovery holds for all `w` if and only if
  `(G * A) *ᵥ x = x` and `IsOuterInverse A G` (`forall_innerInverse_mulVec_affine_eq_iff`).
  Membership of `(G * A) *ᵥ x` in `LinearMap.range Aᵀ.mulVecLin` is not necessary: for the worked
  `3 × 2` / `2 × 3` example with `x = ![13, 39]` and `w = 0`, one has
  `Ag *ᵥ (A *ᵥ x + (1 - A * Ag) *ᵥ w) = x` and `(Ag * A) *ᵥ x = x` even though
  `(Ag * A) *ᵥ x ∉ LinearMap.range Aᵀ.mulVecLin`
  (`subspace_interaction_recovery_not_in_rowSpace_counterexample`).
-/

public section

namespace Papers.arxiv_2602_00386

open Matrix

/-! ### Worked `3 × 2` / `2 × 3` non-reflexive `{1}`-inverse subspace interactions -/

section SubspaceInteractionExample

private lemma ex42_ker_Ag_transpose_eq_bot :
    let Ag : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 3, 2], ![3, 3, 2]]
    LinearMap.ker Agᵀ.mulVecLin = ⊥ := by
  intro Ag; rw [ker_mulVecLin_eq_bot_iff]; intro v hv
  have h0 : v 0 + 3 * v 1 = 0 := by
    simpa [Ag, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
  have h1 : 3 * v 0 + 3 * v 1 = 0 := by
    simpa [Ag, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
  ext i; fin_cases i <;> simp <;> linarith

private lemma ex42_range_Ag_eq_top :
    let Ag : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 3, 2], ![3, 3, 2]]
    LinearMap.range Ag.mulVecLin = ⊤ := by
  intro Ag; rw [Submodule.eq_top_iff']; intro y
  refine ⟨![-(1 / 2) * y 0 + (1 / 2) * y 1, (1 / 2) * y 0 - (1 / 6) * y 1, 0], ?_⟩
  ext i; fin_cases i <;> simp [Ag, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma ex42_range_A_transpose :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    LinearMap.range Aᵀ.mulVecLin = Submodule.span ℝ {![1, 0]} := by
  intro A; refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩; rw [Submodule.mem_span_singleton]
    exact ⟨v 0, by ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]⟩
  · rintro _ rfl; exact ⟨![1, 0, 0], by ext i; fin_cases i <;> simp [A]⟩

private lemma ex42_range_A :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    LinearMap.range A.mulVecLin = Submodule.span ℝ {![1, 0, 0]} := by
  intro A; refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩; rw [Submodule.mem_span_singleton]
    exact ⟨v 0, by ext i; fin_cases i <;> simp [A, vecHead]⟩
  · rintro _ rfl; exact ⟨![1, 0], by ext i; fin_cases i <;> simp [A, vecHead]⟩

private lemma ex42_ker_A :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    LinearMap.ker A.mulVecLin = Submodule.span ℝ {![0, 1]} := by
  intro A; refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro v hv
    have h0 : v 0 = 0 := by
      simpa [A, LinearMap.mem_ker, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
    rw [Submodule.mem_span_singleton]; exact ⟨v 1, by ext i; fin_cases i <;> simp [h0]⟩
  · rintro _ rfl; ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]

private lemma ex42_ker_Ag :
    let Ag : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 3, 2], ![3, 3, 2]]
    LinearMap.ker Ag.mulVecLin = Submodule.span ℝ {![0, 1, -(3 / 2)]} := by
  intro Ag; refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro v hv
    have h0 : v 0 + 3 * v 1 + 2 * v 2 = 0 := by
      simpa [Ag, LinearMap.mem_ker, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 0
    have h1 : 3 * v 0 + 3 * v 1 + 2 * v 2 = 0 := by
      simpa [Ag, LinearMap.mem_ker, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 1
    rw [Submodule.mem_span_singleton]; exact ⟨v 1, by ext i; fin_cases i <;> simp <;> linarith⟩
  · rintro _ rfl
    ext i; fin_cases i <;> simp [Ag, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

private lemma ex42_ker_A_transpose :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    LinearMap.ker Aᵀ.mulVecLin = Submodule.span ℝ {![0, 1, 0], ![0, 0, 1]} := by
  intro A; refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro v hv
    have h0 : v 0 = 0 := by simpa [A, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 0
    have hvsplit : v = v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by ext i; fin_cases i <;> simp [h0]
    rw [hvsplit]; exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · intro v hv; rcases hv with rfl | rfl <;> ext i <;> fin_cases i <;> simp [A]

private lemma ex42_pinv_A_eq_transpose :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    A.pinv = Aᵀ := by
  intro A
  let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 0, 0]]
  have hAT : Aᵀ = B := by
    ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hAB : A * B = Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]] := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hBA : B * A = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A, B]
  rw [hAT]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hAB]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [A]
  · rw [hBA]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [B]
  · rw [hAB]; exact IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  · rw [hBA]; exact IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

/-- In the worked `3 × 2` / `2 × 3` example, `Ag` is a `{1}`-inverse of `A` that is not a
`{2}`-inverse, with `A.rank = 1` and `Ag.rank = 2`. -/
theorem subspace_interaction_example_inverses_rank :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    let Ag : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 3, 2], ![3, 3, 2]]
    IsInnerInverse A Ag ∧ ¬ IsOuterInverse A Ag ∧ A.rank = 1 ∧ Ag.rank = 2 := by
  intro A Ag
  have hIn : IsInnerInverse A Ag := by
    rw [isInnerInverse_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ag, Matrix.mul_apply, Fin.sum_univ_three]
  have hNotOut : ¬ IsOuterInverse A Ag := by
    rw [isOuterInverse_iff]
    intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M 1 1) h
    simp [A, Ag, Matrix.mul_apply, Fin.sum_univ_two] at h11
  have hAgrank : Ag.rank = 2 := by
    rw [Matrix.rank, ex42_range_Ag_eq_top, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  exact ⟨hIn, hNotOut, marsaglia_styan_rank_deficient_example.2.1, hAgrank⟩

/-- Reduced row echelon factorizations `Aᵀ = C₂ * R₂` and `Ag = C₃ * R₃` together with their
nullspace equalities `ker Aᵀ = ker R₂` and `ker Ag = ker R₃` in the worked `3 × 2` / `2 × 3`
example. -/
theorem subspace_interaction_example_rref :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    let C₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let R₂ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 0]]
    let Ag : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 3, 2], ![3, 3, 2]]
    let C₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 3], ![3, 3]]
    let R₃ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 2 / 3]]
    Aᵀ = C₂ * R₂ ∧
      LinearMap.ker Aᵀ.mulVecLin = LinearMap.ker R₂.mulVecLin ∧
      Ag = C₃ * R₃ ∧
      LinearMap.ker Ag.mulVecLin = LinearMap.ker R₃.mulVecLin := by
  intro A C₂ R₂ Ag C₃ R₃
  have hAT : Aᵀ = C₂ * R₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C₂, R₂, Matrix.mul_apply]
  have hC₂rank : C₂.rank = Fintype.card (Fin 1) :=
    (rank_eq_card_iff_mulVec_injective C₂).mpr fun x y hxy ↦ by
      have h0 : x 0 = y 0 := by simpa [C₂, mulVec, dotProduct] using congrFun hxy 0
      ext i; fin_cases i; exact h0
  have hkerAT : LinearMap.ker Aᵀ.mulVecLin = LinearMap.ker R₂.mulVecLin := by
    rw [hAT, ker_mul_eq_ker_iff_rank_eq]
    exact rank_mul_eq_right_of_rank_eq_card C₂ R₂ hC₂rank
  have hAg : Ag = C₃ * R₃ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ag, C₃, R₃, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hC₃det : C₃.det ≠ 0 := by rw [det_fin_two]; simp [C₃]; norm_num
  have hkerAg : LinearMap.ker Ag.mulVecLin = LinearMap.ker R₃.mulVecLin := by
    rw [hAg, ker_mul_eq_ker_iff_rank_eq]
    exact rank_mul_eq_right_of_det_ne_zero C₃ R₃ hC₃det
  exact ⟨hAT, hkerAT, hAg, hkerAg⟩

/-- Exact descriptions of all four fundamental subspaces of `A` and `Ag` in the worked
`3 × 2` / `2 × 3` `{1}`-inverse example. -/
theorem subspace_interaction_example_subspaces :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    let Ag : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 3, 2], ![3, 3, 2]]
    LinearMap.range Aᵀ.mulVecLin = Submodule.span ℝ {![1, 0]} ∧
      LinearMap.range Ag.mulVecLin = ⊤ ∧
      LinearMap.range A.mulVecLin = Submodule.span ℝ {![1, 0, 0]} ∧
      LinearMap.range Agᵀ.mulVecLin = Submodule.span ℝ {![1, 3, 2], ![3, 3, 2]} ∧
      LinearMap.ker Agᵀ.mulVecLin = ⊥ ∧
      LinearMap.ker A.mulVecLin = Submodule.span ℝ {![0, 1]} ∧
      LinearMap.ker Ag.mulVecLin = Submodule.span ℝ {![0, 1, -(3 / 2)]} ∧
      LinearMap.ker Aᵀ.mulVecLin = Submodule.span ℝ {![0, 1, 0], ![0, 0, 1]} := by
  intro A Ag
  have hrangeAgT : LinearMap.range Agᵀ.mulVecLin = Submodule.span ℝ {![1, 3, 2], ![3, 3, 2]} := by
    rw [Matrix.range_mulVecLin]
    have hcols : Set.range Agᵀ.col = ({![1, 3, 2], ![3, 3, 2]} : Set (Fin 3 → ℝ)) := by
      ext v; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor <;> rintro (rfl | rfl)
      · left; ext i; fin_cases i <;> simp [Ag]
      · right; ext i; fin_cases i <;> simp [Ag]
      · left; ext i; fin_cases i <;> simp [Ag]
      · right; ext i; fin_cases i <;> simp [Ag]
    rw [hcols]
  exact ⟨ex42_range_A_transpose, ex42_range_Ag_eq_top, ex42_range_A, hrangeAgT,
    ex42_ker_Ag_transpose_eq_bot, ex42_ker_A, ex42_ker_Ag, ex42_ker_A_transpose⟩

/-- The four subspace inclusions between `A` and `Ag` in the worked `3 × 2` / `2 × 3`
`{1}`-inverse example. -/
theorem subspace_interaction_example_inclusions :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    let Ag : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 3, 2], ![3, 3, 2]]
    LinearMap.range Aᵀ.mulVecLin ≤ LinearMap.range Ag.mulVecLin ∧
      LinearMap.range A.mulVecLin ≤ LinearMap.range Agᵀ.mulVecLin ∧
      LinearMap.ker Agᵀ.mulVecLin ≤ LinearMap.ker A.mulVecLin ∧
      LinearMap.ker Ag.mulVecLin ≤ LinearMap.ker Aᵀ.mulVecLin := by
  intro A Ag
  refine ⟨ex42_range_Ag_eq_top ▸ le_top, ?_, ex42_ker_Ag_transpose_eq_bot ▸ bot_le, ?_⟩
  · rw [ex42_range_A, Submodule.span_le]; rintro _ rfl
    refine ⟨![-(1 / 2), 1 / 2], ?_⟩; ext i; fin_cases i <;> simp [Ag]; norm_num
  · rw [ex42_ker_Ag, ex42_ker_A_transpose, Submodule.span_le]; rintro _ rfl
    have hlin : (![(0 : ℝ), 1, -(3 / 2)] : Fin 3 → ℝ) =
        ![0, 1, 0] + (-(3 / 2) : ℝ) • ![0, 0, 1] := by ext i; fin_cases i <;> simp
    rw [hlin]; exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- Witness refuting `ker A ∩ range Ag = {0}` in the worked `3 × 2` / `2 × 3` example:
`![0, 1]` lies in `ker A ⊓ range Ag` and is nonzero. -/
theorem subspace_interaction_ker_inter_range_nonempty :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    let Ag : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 3, 2], ![3, 3, 2]]
    ![(0 : ℝ), 1] ∈ LinearMap.ker A.mulVecLin ⊓ LinearMap.range Ag.mulVecLin ∧
      ![(0 : ℝ), 1] ≠ 0 := by
  intro A Ag
  refine ⟨Submodule.mem_inf.mpr ⟨?_, ?_⟩, fun h ↦ by simpa using congrFun h 1⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply]
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [ex42_range_Ag_eq_top]; exact Submodule.mem_top

/-- Explicit vector `y = ![0, 3, 2]` in `ker Aᵀ ⊓ range Agᵀ` illustrating non-invertibility of `A`
via the `{1}`-inverse `Ag`, together with the orthogonal-projection decompositions of `Ag *ᵥ y` and
`(Ag * A * Ag) *ᵥ y` onto `range Aᵀ` and `ker A`. -/
theorem subspace_interaction_example_vector :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    let Ag : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 3, 2], ![3, 3, 2]]
    let y : Fin 3 → ℝ := ![0, 3, 2]
    y ∈ LinearMap.ker Aᵀ.mulVecLin ⊓ LinearMap.range Agᵀ.mulVecLin ∧
      Ag *ᵥ y = ![13, 13] ∧
      Ag *ᵥ y ∉ LinearMap.range Aᵀ.mulVecLin ∧
      Ag *ᵥ y ∉ LinearMap.ker A.mulVecLin ∧
      (A.pinv * A) *ᵥ (Ag *ᵥ y) = ![13, 0] ∧
      (1 - A.pinv * A) *ᵥ (Ag *ᵥ y) = ![0, 13] ∧
      (A * Ag) *ᵥ y = ![13, 0, 0] ∧
      (Ag * A * Ag) *ᵥ y = ![13, 39] ∧
      (1 - A.pinv * A) *ᵥ ((Ag * A * Ag) *ᵥ y) = ![0, 39] ∧
      (A * Ag * A * Ag) *ᵥ y = (A * Ag) *ᵥ y := by
  intro A Ag y
  have hy_ker : y ∈ LinearMap.ker Aᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    ext i; fin_cases i <;> simp [A, y, mulVec, dotProduct, Fin.sum_univ_three]
  have hy_range : y ∈ LinearMap.range Agᵀ.mulVecLin := by
    refine ⟨![3 / 2, -(1 / 2)], ?_⟩
    ext i; fin_cases i <;> simp [Ag, y] <;> norm_num
  have hAgy : Ag *ᵥ y = ![13, 13] := by
    ext i; fin_cases i <;> simp [Ag, y, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hnot_range : Ag *ᵥ y ∉ LinearMap.range Aᵀ.mulVecLin := by
    rw [hAgy, ex42_range_A_transpose, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hc1 := congrFun hc.symm 1
    simp at hc1
  have hnot_ker : Ag *ᵥ y ∉ LinearMap.ker A.mulVecLin := by
    rw [hAgy, LinearMap.mem_ker, mulVecLin_apply]; intro h
    have h0 := congrFun h 0; simp [A, mulVec, dotProduct, Fin.sum_univ_two] at h0
  have hprojA : A.pinv * A = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
    rw [ex42_pinv_A_eq_transpose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hxr : (A.pinv * A) *ᵥ (Ag *ᵥ y) = ![13, 0] := by
    rw [hprojA, hAgy]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hxn : (1 - A.pinv * A) *ᵥ (Ag *ᵥ y) = ![0, 13] := by
    rw [sub_mulVec, one_mulVec, hxr, hAgy]
    ext i; fin_cases i <;> simp
  have hAAgy : (A * Ag) *ᵥ y = ![13, 0, 0] := by
    rw [← mulVec_mulVec, hAgy]
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hAgAAgy : (Ag * A * Ag) *ᵥ y = ![13, 39] := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, hAAgy]
    ext i; fin_cases i <;> simp [Ag, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hxbarn : (1 - A.pinv * A) *ᵥ ((Ag * A * Ag) *ᵥ y) = ![0, 39] := by
    rw [hprojA, hAgAAgy, sub_mulVec, one_mulVec]
    ext i; fin_cases i <;> simp
  have hidem : (A * Ag * A * Ag) *ᵥ y = (A * Ag) *ᵥ y := by
    have hIn : IsInnerInverse A Ag := subspace_interaction_example_inverses_rank.1
    rw [show A * Ag * A * Ag = (A * Ag * A) * Ag by rfl, hIn.mul_mul_eq_self]
  exact ⟨Submodule.mem_inf.mpr ⟨hy_ker, hy_range⟩, hAgy, hnot_range, hnot_ker, hxr, hxn, hAAgy,
    hAgAAgy, hxbarn, hidem⟩

/-- Algebraic expansion of `G *ᵥ (A *ᵥ x + (1 - A * G) *ᵥ w)` over any ring `R`:
`G *ᵥ (A *ᵥ x + (1 - A * G) *ᵥ w) = (G * A) *ᵥ x + (G - G * A * G) *ᵥ w`. -/
theorem innerInverse_mulVec_affine_eq {R m n : Type*} [Ring R]
    [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n R) (G : Matrix n m R) (x : n → R) (w : m → R) :
    G *ᵥ (A *ᵥ x + (1 - A * G) *ᵥ w) = (G * A) *ᵥ x + (G - G * A * G) *ᵥ w := by
  rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

/-- Exact characterization of uniform affine recovery over any ring `R`: `G` recovers `x` from
`A *ᵥ x + (1 - A * G) *ᵥ w` for every `w` if and only if `(G * A) *ᵥ x = x` and `G` is an outer
`{2}`-inverse of `A` (`G * A * G = G`). -/
theorem forall_innerInverse_mulVec_affine_eq_iff {R m n : Type*} [Ring R]
    [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n R) (G : Matrix n m R) (x : n → R) :
    (∀ w : m → R, G *ᵥ (A *ᵥ x + (1 - A * G) *ᵥ w) = x) ↔
      (G * A) *ᵥ x = x ∧ IsOuterInverse A G := by
  constructor
  · intro h
    have hx : (G * A) *ᵥ x = x := by
      have h0 := h 0
      rw [innerInverse_mulVec_affine_eq, mulVec_zero, add_zero] at h0
      exact h0
    have hw : ∀ w : m → R, (G - G * A * G) *ᵥ w = 0 := fun w ↦ by
      have hw' := h w
      rw [innerInverse_mulVec_affine_eq, hx] at hw'
      exact add_left_cancel (by simpa only [add_zero] using hw')
    refine ⟨hx, isOuterInverse_iff.mpr ?_⟩
    ext i j
    have hij := congrFun (hw (Pi.single j 1)) i
    simp only [mulVec_single_one, col_apply, Pi.zero_apply] at hij
    exact (sub_eq_zero.mp hij).symm
  · rintro ⟨hx, hOut⟩ w
    rw [innerInverse_mulVec_affine_eq, hx, hOut.mul_mul_eq_right, sub_self, zero_mulVec, add_zero]

/-- Counterexample showing that recovering `x` via `Ag *ᵥ (A *ᵥ x + (1 - A * Ag) *ᵥ w) = x` does
not require `(Ag * A) *ᵥ x` to lie in the row space `LinearMap.range Aᵀ.mulVecLin`: for the worked
`3 × 2` matrix `A`, its `2 × 3` inner `{1}`-inverse `Ag`, `x = ![13, 39]`, and `w = 0`, one has
`Ag *ᵥ (A *ᵥ x + (1 - A * Ag) *ᵥ w) = x` and `(Ag * A) *ᵥ x = x`, while
`(Ag * A) *ᵥ x ∉ LinearMap.range Aᵀ.mulVecLin`. -/
theorem subspace_interaction_recovery_not_in_rowSpace_counterexample :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
    let Ag : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 3, 2], ![3, 3, 2]]
    let x : Fin 2 → ℝ := ![13, 39]
    let w : Fin 3 → ℝ := 0
    IsInnerInverse A Ag ∧
      Ag *ᵥ (A *ᵥ x + (1 - A * Ag) *ᵥ w) = x ∧
      (Ag * A) *ᵥ x = x ∧
      (Ag * A) *ᵥ x ∉ LinearMap.range Aᵀ.mulVecLin := by
  intro A Ag x w
  have hIn : IsInnerInverse A Ag := subspace_interaction_example_inverses_rank.1
  have hAgAx : (Ag * A) *ᵥ x = x := by
    ext i; fin_cases i <;>
      simp [A, Ag, x, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  have hrec : Ag *ᵥ (A *ᵥ x + (1 - A * Ag) *ᵥ w) = x := by
    rw [innerInverse_mulVec_affine_eq, hAgAx]
    simp [w]
  have hnot_row : (Ag * A) *ᵥ x ∉ LinearMap.range Aᵀ.mulVecLin := by
    rw [hAgAx, ex42_range_A_transpose, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hc1 := congrFun hc.symm 1
    simp [x] at hc1
  exact ⟨hIn, hrec, hAgAx, hnot_row⟩

end SubspaceInteractionExample

/-! ### General `{1}`-inverse linear-system solution and Penrose's matrix equation -/

section PenroseEquation

/-- **General solution to `A *ᵥ x = b` via an inner `{1}`-inverse.** Over any commutative ring `R`,
given an inner `{1}`-inverse `G` of `A` and `b ∈ LinearMap.range A.mulVecLin`, a vector `x` solves
`A *ᵥ x = b` if and only if `x = G *ᵥ b + (1 - G * A) *ᵥ z` for some `z : n → R`. -/
theorem mulVec_eq_iff_exists_of_isInnerInverse {R m n : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n R} {G : Matrix n m R} (hG : IsInnerInverse A G)
    {b : m → R} (hb : b ∈ LinearMap.range A.mulVecLin) (x : n → R) :
    A *ᵥ x = b ↔ ∃ z : n → R, x = G *ᵥ b + (1 - G * A) *ᵥ z := by
  have hb' : A *ᵥ (G *ᵥ b) = b := hG.exists_mulVec_eq_iff.mp hb
  refine (hG.mulVec_eq_iff_exists hb').trans ⟨?_, ?_⟩ <;> rintro ⟨z, hz⟩ <;>
    exact ⟨z, by simpa only [sub_mulVec, one_mulVec, mulVec_mulVec] using hz⟩

/-- **Penrose's matrix equation solvability criterion.** Over any semiring `R`, given inner
`{1}`-inverses `G` of `Cbar` and `H` of `Rbar`, the matrix equation `Cbar * X * Rbar = A` has a
solution `X` if and only if `(Cbar * G) * A * (H * Rbar) = A`. -/
theorem exists_mul_mul_eq_iff {R m n p q : Type*} [Semiring R]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    {A : Matrix m n R} {Cbar : Matrix m p R} {G : Matrix p m R}
    {Rbar : Matrix q n R} {H : Matrix n q R}
    (hC : IsInnerInverse Cbar G) (hR : IsInnerInverse Rbar H) :
    (∃ X : Matrix p q R, Cbar * X * Rbar = A) ↔ (Cbar * G) * A * (H * Rbar) = A := by
  refine ⟨?_, fun hcons ↦ ⟨G * A * H, ?_⟩⟩
  · rintro ⟨X, rfl⟩
    calc (Cbar * G) * (Cbar * X * Rbar) * (H * Rbar)
        = (Cbar * G * Cbar) * X * (Rbar * H * Rbar) := by simp only [Matrix.mul_assoc]
      _ = Cbar * X * Rbar := by rw [hC.mul_mul_eq_self, hR.mul_mul_eq_self]
  · calc Cbar * (G * A * H) * Rbar
        = (Cbar * G) * A * (H * Rbar) := by simp only [Matrix.mul_assoc]
      _ = A := hcons

/-- **Penrose's general solution to `Cbar * X * Rbar = A`.** Over any ring `R`, under the
consistency condition `(Cbar * G) * A * (H * Rbar) = A`, a matrix `X` satisfies
`Cbar * X * Rbar = A` if and only if `X = G * A * H + Z - (G * Cbar) * Z * (Rbar * H)` for some
`Z`. -/
theorem mul_mul_eq_iff_exists {R m n p q : Type*} [Ring R]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    {A : Matrix m n R} {Cbar : Matrix m p R} {G : Matrix p m R}
    {Rbar : Matrix q n R} {H : Matrix n q R}
    (hC : IsInnerInverse Cbar G) (hR : IsInnerInverse Rbar H)
    (hcons : (Cbar * G) * A * (H * Rbar) = A) (X : Matrix p q R) :
    Cbar * X * Rbar = A ↔
      ∃ Z : Matrix p q R, X = G * A * H + Z - (G * Cbar) * Z * (Rbar * H) := by
  refine ⟨fun hX ↦ ⟨X, ?_⟩, ?_⟩
  · have hGAH : G * A * H = (G * Cbar) * X * (Rbar * H) := by
      rw [← hX]; simp only [Matrix.mul_assoc]
    rw [hGAH, add_sub_cancel_left]
  · rintro ⟨Z, rfl⟩
    calc Cbar * (G * A * H + Z - (G * Cbar) * Z * (Rbar * H)) * Rbar
        = Cbar * (G * A * H) * Rbar + Cbar * Z * Rbar -
            Cbar * ((G * Cbar) * Z * (Rbar * H)) * Rbar := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      _ = (Cbar * G) * A * (H * Rbar) + Cbar * Z * Rbar -
            (Cbar * G * Cbar) * Z * (Rbar * H * Rbar) := by simp only [Matrix.mul_assoc]
      _ = A + Cbar * Z * Rbar - Cbar * Z * Rbar := by
            rw [hcons, hC.mul_mul_eq_self, hR.mul_mul_eq_self]
      _ = A := add_sub_cancel_right A _

/-- **Parametrization of all `{1}`-inverses.** Over any ring `R`, given an inner `{1}`-inverse
`Ag` of `A`, a matrix `X` is an inner `{1}`-inverse of `A` if and only if
`X = Ag + Z - (Ag * A) * Z * (A * Ag)` for some `Z`. -/
theorem isInnerInverse_iff_param {R m n : Type*} [Ring R] [Fintype m] [Fintype n]
    {A : Matrix m n R} {Ag : Matrix n m R} (hAg : IsInnerInverse A Ag)
    (X : Matrix n m R) :
    IsInnerInverse A X ↔
      ∃ Z : Matrix n m R, X = Ag + Z - (Ag * A) * Z * (A * Ag) := by
  refine ⟨fun hX ↦ ⟨X - Ag, ?_⟩, ?_⟩
  · have hzero : (Ag * A) * (X - Ag) * (A * Ag) = 0 := by
      calc (Ag * A) * (X - Ag) * (A * Ag)
          = Ag * (A * (X - Ag) * A) * Ag := by simp only [Matrix.mul_assoc]
        _ = Ag * (A * X * A - A * Ag * A) * Ag := by simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = 0 := by
            rw [hX.mul_mul_eq_self, hAg.mul_mul_eq_self, sub_self, Matrix.mul_zero,
              Matrix.zero_mul]
    rw [hzero, sub_zero, add_sub_cancel]
  · rintro ⟨Z, rfl⟩
    rw [isInnerInverse_iff]
    calc A * (Ag + Z - (Ag * A) * Z * (A * Ag)) * A
        = A * Ag * A + A * Z * A - (A * Ag * A) * Z * (A * Ag * A) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_assoc]
      _ = A + A * Z * A - A * Z * A := by rw [hAg.mul_mul_eq_self]
      _ = A := add_sub_cancel_right A _

end PenroseEquation

end Papers.arxiv_2602_00386
