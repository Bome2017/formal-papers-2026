module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11212.MarkovCriterion
public import Papers.arxiv_2604_11212.TheoremHP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Worked Example 4.6: Reduced Linear Representation of a `1`-Step Markov Sofic Measure

This module formalizes Example 4.6 (lines 653–678) of Marie-Pierre Béal, Vincent Jugé, Eugene
Gilburg, Jean Mairesse, and Dominique Perrin, *Sofic measures* (`arXiv:2604.11212v2`), using the
canonical `TauCeti.LinearRepresentation` carrier (`ExamplesBasic.lean` formalizes Examples 3.2,
4.1, 4.2, and 4.3).

* **Example 4.6 (`example46Rep`, `example46ReducedRep`)**: a `4`-dimensional stochastic linear
  representation over `Fin 4` (`a, b, c, d`) whose `3`-dimensional reduced equivalent
  representation `example46ReducedRep` has negative entries (`λ'_2 = -1/8` and
  `φ'(d)_{1, 2} = -2/3`), yet every letter matrix `φ'(x)` has rank `1`, so any invariant sofic
  measure represented by `example46Rep` is `1`-step Markov (`example46_isOneStepMarkov`) and such
  a measure honestly exists on `(Fin 4)^ℤ` (`example46_exists_sofic_markov`).

## Source correspondence
* `soficMeasures.tex`, Section 4:
  - Example 4.6 (lines 653–678): `example46Rep`, `example46ReducedRep`,
    `example46_isStochasticPresentation`, `example46_equivalent`, `example46_isReduced`,
    `example46_not_isNonneg`, `example46_rank_le_one`, `example46_rank_eq_one`,
    `example46_isOneStepMarkov`, `example46_exists_sofic_markov`.
-/

public section

noncomputable section

open MeasureTheory SymbolicDynamics.FullShift

namespace Papers.arxiv_2604_11212

section Helpers

private lemma equivalent_of_intertwine_ex46 {A : Type*} {n₁ n₂ : ℕ}
    {rep₁ : TauCeti.LinearRepresentation A (Fin n₁) ℝ}
    {rep₂ : TauCeti.LinearRepresentation A (Fin n₂) ℝ}
    (L : Matrix (Fin n₂) (Fin n₁) ℝ)
    (hgam : rep₂.final = Matrix.mulVec L rep₁.final)
    (hlam : rep₁.init = Matrix.vecMul rep₂.init L)
    (hphi : ∀ a : A, rep₂.transition a * L = L * rep₁.transition a) :
    EquivalentRep rep₁ rep₂ := by
  ext w
  rw [eval_eq_dotProduct_colVec, eval_eq_dotProduct_colVec]
  have hcol : colVec rep₂ w = Matrix.mulVec L (colVec rep₁ w) := by
    induction w with
    | nil => rw [colVec_nil, colVec_nil, hgam]
    | cons a u ih =>
      rw [colVec_cons, colVec_cons, ih, Matrix.mulVec_mulVec, hphi a, ← Matrix.mulVec_mulVec]
  rw [hcol, Matrix.dotProduct_mulVec, ← hlam]

private lemma span_eq_top_of_single_mem_ex46 {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (hsing : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem S fun i _ ↦ S.smul_mem (x i) (hsing i)

end Helpers

/-! ### Example 4.6 (lines 653–678) -/

section Example46

/-- `4`-dimensional non-negative linear representation `(λ, φ, γ)` over `Fin 4` (`a, b, c, d`)
in Example 4.6. -/
@[expose] def example46Rep : TauCeti.LinearRepresentation (Fin 4) (Fin 4) ℝ where
  init := ![1 / 3, 5 / 24, 1 / 6, 7 / 24]
  transition
    | 0 => Matrix.of ![![2 / 3, 0, 0, 0], ![0, 0, 0, 0], ![2 / 3, 0, 0, 0], ![0, 0, 0, 0]]
    | 1 => Matrix.of ![![0, 1 / 3, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1 / 3, 0, 0]]
    | 2 => Matrix.of ![![0, 0, 0, 0], ![0, 0, 1 / 3, 0], ![0, 0, 0, 0], ![0, 0, 1 / 3, 0]]
    | 3 => Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 2 / 3], ![0, 0, 0, 1 / 3], ![0, 0, 0, 1 / 3]]
  final := ![1, 1, 1, 1]

/-- Initial vector of `example46Rep`. -/
@[simp]
theorem example46Rep_init : example46Rep.init = ![1 / 3, 5 / 24, 1 / 6, 7 / 24] := rfl

/-- Transition matrices of `example46Rep`. -/
@[simp]
theorem example46Rep_transition_zero :
    example46Rep.transition 0 =
      Matrix.of ![![2 / 3, 0, 0, 0], ![0, 0, 0, 0], ![2 / 3, 0, 0, 0], ![0, 0, 0, 0]] := rfl

/-- Transition matrix for letter `1` (`b`) in `example46Rep`. -/
@[simp]
theorem example46Rep_transition_one :
    example46Rep.transition 1 =
      Matrix.of ![![0, 1 / 3, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1 / 3, 0, 0]] := rfl

/-- Transition matrix for letter `2` (`c`) in `example46Rep`. -/
@[simp]
theorem example46Rep_transition_two :
    example46Rep.transition 2 =
      Matrix.of ![![0, 0, 0, 0], ![0, 0, 1 / 3, 0], ![0, 0, 0, 0], ![0, 0, 1 / 3, 0]] := rfl

/-- Transition matrix for letter `3` (`d`) in `example46Rep`. -/
@[simp]
theorem example46Rep_transition_three :
    example46Rep.transition 3 =
      Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 2 / 3], ![0, 0, 0, 1 / 3], ![0, 0, 0, 1 / 3]] := rfl

/-- Final vector of `example46Rep`. -/
@[simp]
theorem example46Rep_final : example46Rep.final = ![1, 1, 1, 1] := rfl

/-- Reduced `3`-dimensional linear representation `(λ', φ', γ')` of Example 4.6. -/
@[expose] def example46ReducedRep : TauCeti.LinearRepresentation (Fin 4) (Fin 3) ℝ where
  init := ![15 / 24, 1 / 2, -1 / 8]
  transition
    | 0 => Matrix.of ![![2 / 3, 0, 0], ![0, 0, 0], ![2 / 3, 0, 0]]
    | 1 => Matrix.of ![![0, 1 / 3, 0], ![0, 0, 0], ![0, 0, 0]]
    | 2 => Matrix.of ![![0, 0, 0], ![0, 0, 1 / 3], ![0, 0, 0]]
    | 3 => Matrix.of ![![0, 0, 0], ![2 / 3, 2 / 3, -2 / 3], ![1 / 3, 1 / 3, -1 / 3]]
  final := ![1, 1, 1]

/-- Initial vector of `example46ReducedRep`. -/
@[simp]
theorem example46ReducedRep_init : example46ReducedRep.init = ![15 / 24, 1 / 2, -1 / 8] := rfl

/-- Transition matrix for letter `0` (`a`) in `example46ReducedRep`. -/
@[simp]
theorem example46ReducedRep_transition_zero :
    example46ReducedRep.transition 0 =
      Matrix.of ![![2 / 3, 0, 0], ![0, 0, 0], ![2 / 3, 0, 0]] := rfl

/-- Transition matrix for letter `1` (`b`) in `example46ReducedRep`. -/
@[simp]
theorem example46ReducedRep_transition_one :
    example46ReducedRep.transition 1 =
      Matrix.of ![![0, 1 / 3, 0], ![0, 0, 0], ![0, 0, 0]] := rfl

/-- Transition matrix for letter `2` (`c`) in `example46ReducedRep`. -/
@[simp]
theorem example46ReducedRep_transition_two :
    example46ReducedRep.transition 2 =
      Matrix.of ![![0, 0, 0], ![0, 0, 1 / 3], ![0, 0, 0]] := rfl

/-- Transition matrix for letter `3` (`d`) in `example46ReducedRep`. -/
@[simp]
theorem example46ReducedRep_transition_three :
    example46ReducedRep.transition 3 =
      Matrix.of ![![0, 0, 0], ![2 / 3, 2 / 3, -2 / 3], ![1 / 3, 1 / 3, -1 / 3]] := rfl

/-- Final vector of `example46ReducedRep`. -/
@[simp]
theorem example46ReducedRep_final : example46ReducedRep.final = ![1, 1, 1] := rfl

private def example46Intertwiner : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, -1]]

/-- `example46Rep` is a stochastic linear presentation satisfying conditions (i)–(iii) of
Theorem 3.1. -/
theorem example46_isStochasticPresentation : IsStochasticPresentation example46Rep := by
  refine ⟨⟨fun i ↦ ?_, fun x i j ↦ ?_, fun j ↦ ?_⟩,
    ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ⟨fun i ↦ ?_, ?_⟩, fun j ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [example46Rep]
  · fin_cases x <;> fin_cases i <;> fin_cases j <;> norm_num [example46Rep]
  · fin_cases j <;> norm_num [example46Rep]
  · simp only [Fin.sum_univ_four, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> norm_num [example46Rep]
  · simp only [Fin.sum_univ_four, Matrix.add_apply]
    fin_cases i <;> norm_num [example46Rep]
  · fin_cases i <;> norm_num [example46Rep]
  · norm_num [Fin.sum_univ_four, example46Rep]
  · fin_cases j <;> norm_num [example46Rep]
  · ext j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.add_apply]
    fin_cases j <;> norm_num [example46Rep]

/-- `example46ReducedRep` is equivalent to `example46Rep`. -/
theorem example46_equivalent : EquivalentRep example46ReducedRep example46Rep := by
  refine equivalent_of_intertwine_ex46 example46Intertwiner ?_ ?_ fun x ↦ ?_
  · ext i
    fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num [example46Rep, example46ReducedRep, example46Intertwiner]
  · ext j
    fin_cases j <;> simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;>
      norm_num [example46Rep, example46ReducedRep, example46Intertwiner]
  · fin_cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;>
      norm_num [example46Rep, example46ReducedRep, example46Intertwiner]

/-- `example46ReducedRep` is reduced. -/
theorem example46_isReduced : IsReducedRep example46ReducedRep := by
  refine ⟨span_eq_top_of_single_mem_ex46 _ fun i ↦ ?_,
    span_eq_top_of_single_mem_ex46 _ fun i ↦ ?_⟩
  · let S := Submodule.span ℝ (Set.range example46ReducedRep.evalVec)
    have hr0 : example46ReducedRep.evalVec [] ∈ S := Submodule.subset_span ⟨[], rfl⟩
    have hra : example46ReducedRep.evalVec [0] ∈ S := Submodule.subset_span ⟨[0], rfl⟩
    have hrab : example46ReducedRep.evalVec [0, 1] ∈ S :=
      Submodule.subset_span ⟨[0, 1], rfl⟩
    have hv0 : example46ReducedRep.evalVec [] = ![15 / 24, 1 / 2, -1 / 8] := by
      ext j
      rw [TauCeti.LinearRepresentation.evalVec_nil]
      fin_cases j <;> norm_num [example46ReducedRep]
    have hva : example46ReducedRep.evalVec [0] = ![1 / 3, 0, 0] := by
      ext j
      rw [show example46ReducedRep.evalVec [0] =
        Matrix.vecMul (example46ReducedRep.evalVec []) (example46ReducedRep.transition 0) by
          simpa using evalVec_append_vecMul example46ReducedRep [] [0], hv0]
      fin_cases j <;> simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
        norm_num [example46ReducedRep]
    have hvab : example46ReducedRep.evalVec [0, 1] = ![0, 1 / 9, 0] := by
      ext j
      rw [show example46ReducedRep.evalVec [0, 1] =
        Matrix.vecMul (example46ReducedRep.evalVec [0]) (example46ReducedRep.transition 1) by
          simpa using evalVec_append_vecMul example46ReducedRep [0] [1], hva]
      fin_cases j <;> simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
        norm_num [example46ReducedRep]
    have he0_mem : Pi.single (0 : Fin 3) (1 : ℝ) ∈ S := by
      rw [show Pi.single (0 : Fin 3) (1 : ℝ) = (3 : ℝ) • example46ReducedRep.evalVec [0] by
        rw [hva]; ext j; fin_cases j <;> simp]
      exact S.smul_mem 3 hra
    have he1_mem : Pi.single (1 : Fin 3) (1 : ℝ) ∈ S := by
      rw [show Pi.single (1 : Fin 3) (1 : ℝ) = (9 : ℝ) • example46ReducedRep.evalVec [0, 1] by
        rw [hvab]; ext j; fin_cases j <;> simp]
      exact S.smul_mem 9 hrab
    fin_cases i
    · exact he0_mem
    · exact he1_mem
    · change Pi.single (2 : Fin 3) (1 : ℝ) ∈ S
      rw [show Pi.single (2 : Fin 3) (1 : ℝ) = (-8 : ℝ) • (example46ReducedRep.evalVec [] -
        (5 / 8 : ℝ) • Pi.single (0 : Fin 3) (1 : ℝ) -
        (1 / 2 : ℝ) • Pi.single (1 : Fin 3) (1 : ℝ)) by
          rw [hv0]; ext j; fin_cases j <;>
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;> simp <;> norm_num]
      exact S.smul_mem (-8) (S.sub_mem (S.sub_mem hr0 (S.smul_mem (5 / 8) he0_mem))
        (S.smul_mem (1 / 2) he1_mem))
  · let S := Submodule.span ℝ (Set.range (colVec example46ReducedRep))
    have hc0 : colVec example46ReducedRep [] ∈ S := Submodule.subset_span ⟨[], rfl⟩
    have hca : colVec example46ReducedRep [0] ∈ S := Submodule.subset_span ⟨[0], rfl⟩
    have hcb : colVec example46ReducedRep [1] ∈ S := Submodule.subset_span ⟨[1], rfl⟩
    have hv0 : colVec example46ReducedRep [] = ![1, 1, 1] := by
      ext j
      rw [colVec_nil]
      fin_cases j <;> norm_num [example46ReducedRep]
    have hva : colVec example46ReducedRep [0] = ![2 / 3, 0, 2 / 3] := by
      ext j
      rw [colVec_cons, hv0]
      fin_cases j <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num [example46ReducedRep]
    have hvb : colVec example46ReducedRep [1] = ![1 / 3, 0, 0] := by
      ext j
      rw [colVec_cons, hv0]
      fin_cases j <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num [example46ReducedRep]
    have he0_mem : Pi.single (0 : Fin 3) (1 : ℝ) ∈ S := by
      rw [show Pi.single (0 : Fin 3) (1 : ℝ) = (3 : ℝ) • colVec example46ReducedRep [1] by
        rw [hvb]; ext j; fin_cases j <;> simp]
      exact S.smul_mem 3 hcb
    fin_cases i
    · exact he0_mem
    · change Pi.single (1 : Fin 3) (1 : ℝ) ∈ S
      rw [show Pi.single (1 : Fin 3) (1 : ℝ) =
        colVec example46ReducedRep [] - (3 / 2 : ℝ) • colVec example46ReducedRep [0] by
          rw [hv0, hva]; ext j; fin_cases j <;> simp]
      exact S.sub_mem hc0 (S.smul_mem (3 / 2) hca)
    · change Pi.single (2 : Fin 3) (1 : ℝ) ∈ S
      rw [show Pi.single (2 : Fin 3) (1 : ℝ) =
        (3 / 2 : ℝ) • colVec example46ReducedRep [0] - Pi.single (0 : Fin 3) (1 : ℝ) by
          rw [hva]; ext j; fin_cases j <;> simp]
      exact S.sub_mem (S.smul_mem (3 / 2) hca) he0_mem

/-- `example46ReducedRep` is not non-negative (`λ'_2 = -1/8 < 0`). -/
theorem example46_not_isNonneg : ¬ IsNonnegRep example46ReducedRep := by
  intro hnn
  have hlam2 := hnn.1 2
  dsimp [example46ReducedRep] at hlam2
  norm_num at hlam2

/-- Every letter matrix `φ'(x)` of `example46ReducedRep` has rank at most `1`. -/
theorem example46_rank_le_one : ∀ x : Fin 4, (example46ReducedRep.transition x).rank ≤ 1 := by
  intro x
  rw [rank_le_one_iff_exists_outer]
  fin_cases x
  · refine ⟨![2 / 3, 0, 2 / 3], ![1, 0, 0], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [example46ReducedRep, Matrix.vecMulVec]
  · refine ⟨![1 / 3, 0, 0], ![0, 1, 0], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [example46ReducedRep, Matrix.vecMulVec]
  · refine ⟨![0, 1 / 3, 0], ![0, 0, 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [example46ReducedRep, Matrix.vecMulVec]
  · refine ⟨![0, 2 / 3, 1 / 3], ![1, 1, -1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [example46ReducedRep, Matrix.vecMulVec]

/-- Every letter matrix `φ'(x)` of `example46ReducedRep` has exact rank `1`. -/
theorem example46_rank_eq_one : ∀ x : Fin 4, (example46ReducedRep.transition x).rank = 1 := by
  intro x
  refine le_antisymm (example46_rank_le_one x) ?_
  rw [Nat.succ_le_iff]
  by_contra hle0
  have hrk0 : (example46ReducedRep.transition x).rank = 0 := by omega
  have hrange0 : LinearMap.range (example46ReducedRep.transition x).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hrk0
  have hzero : ∀ i j : Fin 3, example46ReducedRep.transition x i j = 0 := fun i j ↦ by
    have hmem : (example46ReducedRep.transition x).mulVecLin (Pi.single j 1) ∈
        (⊥ : Submodule ℝ (Fin 3 → ℝ)) :=
      hrange0 ▸ LinearMap.mem_range_self _ _
    have h0 := congrFun ((Submodule.mem_bot ℝ).mp hmem) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h0
  fin_cases x
  · have h0 := hzero 0 0; norm_num [example46ReducedRep] at h0
  · have h0 := hzero 0 1; norm_num [example46ReducedRep] at h0
  · have h0 := hzero 1 2; norm_num [example46ReducedRep] at h0
  · have h0 := hzero 1 0; norm_num [example46ReducedRep] at h0

/-- Consequently, by `theoremHolland_one`, any invariant sofic measure on `(Fin 4)^ℤ` represented
by `example46Rep` (equivalently `example46ReducedRep`) is a `1`-step Markov measure. -/
theorem example46_isOneStepMarkov {μ : Measure (⊤ : Subshift (Fin 4) ℤ)}
    (hμ : IsSoficMorphismMeasure (⊤ : Subshift (Fin 4) ℤ) μ)
    (hrep : ∀ w : List (Fin 4), example46Rep.eval w = wordMeasure μ w) :
    IsOneStepMarkovMeasureUnrestricted (⊤ : Subshift (Fin 4) ℤ) μ :=
  (theoremHolland_one hμ (by omega) example46ReducedRep example46_isReduced
    (fun w ↦ (congrFun example46_equivalent w).trans (hrep w))).mpr example46_rank_le_one

/-- Non-vacuity and concrete realization for Example 4.6: `example46Rep` represents an actual
unrestricted sofic measure `μ` on `(⊤ : Subshift (Fin 4) ℤ)`, which is `1`-step Markov. -/
theorem example46_exists_sofic_markov :
    ∃ μ : Measure (⊤ : Subshift (Fin 4) ℤ),
      IsSoficMeasureUnrestricted (⊤ : Subshift (Fin 4) ℤ) μ ∧
      IsOneStepMarkovMeasureUnrestricted (⊤ : Subshift (Fin 4) ℤ) μ ∧
      ∀ w : List (Fin 4), example46Rep.eval w = wordMeasure μ w := by
  have hst := example46_isStochasticPresentation
  let M : Matrix (Fin 4) (Fin 4) ℝ := ∑ a : Fin 4, example46Rep.transition a
  have hcond : WordMeasureConditions example46Rep.eval :=
    { nonneg := fun w ↦ hst.1.eval_nonneg w
      nil := by
        rw [TauCeti.LinearRepresentation.eval_nil]
        simpa [dotProduct, hst.2.2.2.1] using hst.2.2.1.sum_eq_one
      sum_append := fun w ↦ by
        have hrow : Matrix.mulVec M example46Rep.final = example46Rep.final := by
          ext i
          simp only [Matrix.mulVec, dotProduct, hst.2.2.2.1, mul_one]
          exact hst.2.1.row_sum i
        have hsum_mv :
            (∑ a : Fin 4, Matrix.mulVec (example46Rep.transition a) example46Rep.final) =
              Matrix.mulVec M example46Rep.final := by
          ext i
          simp only [M, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
            Finset.sum_mul]
          exact Finset.sum_comm
        have hstep : ∀ a : Fin 4, example46Rep.eval (w ++ [a]) =
            dotProduct (example46Rep.evalVec w)
              (Matrix.mulVec (example46Rep.transition a) example46Rep.final) := fun a ↦ by
          rw [eval_append_colVec, colVec_cons, colVec_nil]
        rw [eq_comm]
        simp_rw [hstep, ← dotProduct_sum, hsum_mv, hrow]
        rfl
      sum_prepend := fun w ↦ by
        have hsum_vm :
            (∑ a : Fin 4, Matrix.vecMul example46Rep.init (example46Rep.transition a)) =
              Matrix.vecMul example46Rep.init M := by
          ext j
          simp only [M, Finset.sum_apply, Matrix.vecMul, dotProduct, Matrix.sum_apply,
            Finset.mul_sum]
          exact Finset.sum_comm
        have hstep : ∀ a : Fin 4, example46Rep.eval (a :: w) =
            dotProduct (Matrix.vecMul example46Rep.init (example46Rep.transition a))
              (colVec example46Rep w) := fun a ↦ by
          rw [show a :: w = [a] ++ w from rfl, eval_append_colVec,
            TauCeti.LinearRepresentation.evalVec_singleton,
            TauCeti.LinearRepresentation.stepVec_def]
        have hstat : Matrix.vecMul example46Rep.init M = example46Rep.init := hst.2.2.2.2
        rw [eq_comm]
        simp_rw [hstep, ← sum_dotProduct, hsum_vm, hstat, ← eval_eq_dotProduct_colVec] }
  obtain ⟨μ₀, ⟨hμ₀_inv, hμ₀_cyl⟩, _⟩ := exists_unique_shiftInvariantMeasure_full hcond
  let toTop : (ℤ → Fin 4) → (⊤ : Subshift (Fin 4) ℤ) := fun x ↦ ⟨x, trivial⟩
  have htoTop_cont : Continuous toTop := continuous_id.subtype_mk _
  let μ : Measure (⊤ : Subshift (Fin 4) ℤ) := μ₀.map toTop
  have hμ_inv : IsShiftInvariantMeasure (⊤ : Subshift (Fin 4) ℤ) μ := by
    have := hμ₀_inv.isProbability
    refine ⟨⟨?_⟩, fun U hU ↦ ?_⟩
    · rw [Measure.map_apply htoTop_cont.measurable MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    · rw [Measure.map_apply htoTop_cont.measurable
          (((⊤ : Subshift (Fin 4) ℤ).continuous_restrictShift 1).measurable hU),
        Measure.map_apply htoTop_cont.measurable hU]
      have hpre : toTop ⁻¹' ((⊤ : Subshift (Fin 4) ℤ).restrictShift 1 ⁻¹' U) =
          shift (1 : ℤ) ⁻¹' (toTop ⁻¹' U) := rfl
      rw [hpre, hμ₀_inv.shift_invariant _ (hU.preimage htoTop_cont.measurable)]
  have hμ_word : ∀ w : List (Fin 4), example46Rep.eval w = wordMeasure μ w := fun w ↦ by
    rw [wordMeasure_def, measureReal_def,
      Measure.map_apply htoTop_cont.measurable (measurableSet_subshiftCylinder ⊤ w),
      ← measureReal_def]
    exact (hμ₀_cyl w).symm
  have htop_sofic : (⊤ : Subshift (Fin 4) ℤ).IsSofic := Subshift.isSofic_top
  have hμ_sofic : IsSoficMeasureUnrestricted (⊤ : Subshift (Fin 4) ℤ) μ :=
    theoremHP_converse_sofic htop_sofic hμ_inv example46Rep hst.1 hμ_word
  have hμ_markov := example46_isOneStepMarkov hμ_sofic.toMorphism hμ_word
  exact ⟨μ, hμ_sofic, hμ_markov, hμ_word⟩

end Example46

end Papers.arxiv_2604_11212
