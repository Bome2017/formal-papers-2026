module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhu, "On a Conjecture of D. B.
   Shapiro", arXiv:2606.10391, https://arxiv.org/abs/2606.10391. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10391/README.md.
-/

public import PaperLib.AlgebraicTopology.Sphere.RadonHurwitz
public import PaperLib.LinearAlgebra.QuadraticForm.IntercalateMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Composition Formulas, Intercalate Matrices, and Radon–Hurwitz Numbers

This module formalizes the foundational definitions and preliminary results from Section 2 of
Jun Zhu's *On a Conjecture of D. B. Shapiro* (`arXiv:2606.10391`):

- Real composition formulas `[r, s, n]_ℝ` as normed bilinear maps
  `EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)`,
  minimal target dimensions `realCompositionMin` (`r *ℝ s`), and orthogonal equivalence
  `FormulaEquiv`.
- Integer composition formulas `[r, s, n]_ℤ`, their real extensions `realOfIntBilin`, minimal
  target dimensions `intCompositionMin` (`r *ℤ s`), the bound `r *ℝ s ≤ r *ℤ s`, and the
  coefficient uniqueness and `±1` property.
- Intercalate matrix characterization via canonical `Matrix.IsIntercalate`, `Matrix.colorCount`,
  and `Matrix.IsConsistentlySigned` from
  `PaperLib.LinearAlgebra.QuadraticForm.IntercalateMatrix`:
  the equivalence between `[r, s, n]_ℤ` formulas and consistently signed `r × s` intercalate
  matrices with at most `n` colors, plus the `[4, 4, 4]_ℤ` quaternion composition example.
- Bridge from `TauCeti.radonHurwitz` to the `(4a + b)`-decomposition `8a + 2^b`.

## Main declarations

- `Papers.arxiv_2606_10391.IsNormedBilinearMap`: norm-multiplicative bilinear maps on Euclidean
  spaces, with sum-of-squares characterization `isNormedBilinearMap_iff_sq` and basis-vector
  orthogonality identities.
- `Papers.arxiv_2606_10391.FormulaEquiv`: orthogonal equivalence of `[r, s, n]_ℝ` formulas.
- `Papers.arxiv_2606_10391.IsIntComposition`, `Papers.arxiv_2606_10391.ExistsIntComposition`:
  integer composition formulas `[r, s, n]_ℤ` and their real extensions.
- `Papers.arxiv_2606_10391.coeff_pm_one_and_unique_of_isIntComposition`: every `x_i y_j` term in
  an `[r, s, n]_ℤ` formula has coefficient `±1` and appears in a unique coordinate `z_k`.
- `Papers.arxiv_2606_10391.existsIntComposition_iff_exists_consistentlySigned`: equivalence
  between `[r, s, n]_ℤ` formulas and consistently signed intercalate matrices with `≤ n` colors.
- `Papers.arxiv_2606_10391.isIntComposition_quaternionIntercalate`: the canonical `[4, 4, 4]_ℤ`
  quaternion composition formula and its four coordinate bilinear forms.
- `Papers.arxiv_2606_10391.radonHurwitz_of_two_pow_mul_odd`: evaluation of `TauCeti.radonHurwitz`
  at `2 ^ (4 * a + b) * n₀` (`Odd n₀`, `b < 4`).

## Source correspondence

- `On_a_Conjecture_of_Shapiro.tex` (Section 2, lines 38–135):
  - Lines 39–50: `IsNormedBilinearMap`, `ExistsRealComposition`, `realCompositionMin`.
  - Lines 52–61: `FormulaEquiv`.
  - Lines 63–66: `realOfIntBilin`, `IsIntComposition`, `ExistsIntComposition`, `intCompositionMin`,
    `realCompositionMin_le_intCompositionMin`.
  - Lines 68–80: `Matrix.IsIntercalate`, `Matrix.colorCount`, `Matrix.IsConsistentlySigned`,
    `existsIntComposition_iff_exists_consistentlySigned`.
  - Lines 82–108: `isIntComposition_quaternionIntercalate`, `quaternionIntercalate_eval`.
  - Lines 110–120 (Lemma 1): `coeff_pm_one_and_unique_of_isIntComposition`.
  - Lines 122–124: `radonHurwitz_of_two_pow_mul_odd`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_10391

/-! ### Real composition formulas and orthogonal equivalence -/

section RealComposition

/-- A bilinear map `f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
EuclideanSpace ℝ (Fin n)` is *normed* (an `[r, s, n]_ℝ` composition formula) if
`‖f x y‖ = ‖x‖ * ‖y‖` for all `x` and `y`. -/
def IsNormedBilinearMap {r s n : ℕ}
    (f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x y, ‖f x y‖ = ‖x‖ * ‖y‖

/-- Definitional unfolding of `IsNormedBilinearMap`. -/
theorem isNormedBilinearMap_def {r s n : ℕ}
    (f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) :
    IsNormedBilinearMap f = ∀ x y, ‖f x y‖ = ‖x‖ * ‖y‖ := rfl

/-- Characterization of `IsNormedBilinearMap` via squared Euclidean norms. -/
theorem isNormedBilinearMap_iff_norm_sq {r s n : ℕ}
    {f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)} :
    IsNormedBilinearMap f ↔ ∀ x y, ‖f x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [h x y, mul_pow]
  · have hsq : ‖f x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by rw [h x y, mul_pow]
    have hnonneg : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
    nlinarith [norm_nonneg (f x y)]

/-- Coordinatewise sum-of-squares identity characterizing `IsNormedBilinearMap`. -/
theorem isNormedBilinearMap_iff_sq {r s n : ℕ}
    {f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)} :
    IsNormedBilinearMap f ↔
      ∀ x y, (∑ i : Fin r, (x i) ^ 2) * (∑ j : Fin s, (y j) ^ 2) =
        ∑ k : Fin n, (f x y k) ^ 2 := by
  rw [isNormedBilinearMap_iff_norm_sq]
  refine forall₂_congr fun x y ↦ ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact eq_comm

/-- Existence of an `[r, s, n]_ℝ` composition formula. -/
def ExistsRealComposition (r s n : ℕ) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n), IsNormedBilinearMap f

/-- Definitional unfolding of `ExistsRealComposition`. -/
theorem existsRealComposition_def (r s n : ℕ) :
    ExistsRealComposition r s n =
      ∃ f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n), IsNormedBilinearMap f := rfl

/-- The minimal dimension `r *ℝ s` for which an `[r, s, n]_ℝ` formula exists. -/
noncomputable def realCompositionMin (r s : ℕ) : ℕ :=
  sInf {n : ℕ | ExistsRealComposition r s n}

/-- Definitional unfolding of `realCompositionMin`. -/
theorem realCompositionMin_def (r s : ℕ) :
    realCompositionMin r s = sInf {n : ℕ | ExistsRealComposition r s n} := rfl

/-- The trivial `[r, s, r * s]_ℝ` tensor-product composition formula exists for all `r, s`. -/
theorem existsRealComposition_mul (r s : ℕ) : ExistsRealComposition r s (r * s) := by
  let e : Fin r × Fin s ≃ Fin (r * s) := finProdFinEquiv
  let f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (r * s)) :=
    LinearMap.mk₂ ℝ (fun x y ↦ WithLp.toLp 2 fun k ↦ x (e.symm k).1 * y (e.symm k).2)
      (fun x₁ x₂ y ↦ by ext k; simp [add_mul])
      (fun c x y ↦ by ext k; simp [mul_assoc])
      (fun x y₁ y₂ ↦ by ext k; simp [mul_add])
      (fun c x y ↦ by ext k; simp [mul_left_comm])
  refine ⟨f, isNormedBilinearMap_iff_sq.mpr fun x y ↦ ?_⟩
  have hsum : ∑ k : Fin (r * s), (f x y k) ^ 2 =
      ∑ p : Fin r × Fin s, (x p.1 * y p.2) ^ 2 := by
    refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
    simp [f]
  rw [hsum, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `realCompositionMin r s` is bounded above by `r * s` and realizes a real composition. -/
theorem existsRealComposition_realCompositionMin (r s : ℕ) :
    ExistsRealComposition r s (realCompositionMin r s) :=
  Nat.sInf_mem (⟨r * s, existsRealComposition_mul r s⟩ :
    Set.Nonempty {n : ℕ | ExistsRealComposition r s n})

/-- Any `[r, s, n]_ℝ` formula bounds `r *ℝ s ≤ n`. -/
theorem realCompositionMin_le {r s n : ℕ} (h : ExistsRealComposition r s n) :
    realCompositionMin r s ≤ n :=
  Nat.sInf_le h

/-- Standard basis vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stdBasis (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (1 : ℝ)

@[simp]
theorem stdBasis_apply {d : ℕ} (i j : Fin d) :
    stdBasis d i j = if j = i then 1 else 0 := by
  simp [stdBasis, EuclideanSpace.single]

@[simp]
theorem norm_stdBasis {d : ℕ} (i : Fin d) : ‖stdBasis d i‖ = 1 := by
  simp [stdBasis]

theorem inner_stdBasis_same {d : ℕ} (i : Fin d) : ⟪stdBasis d i, stdBasis d i⟫ = 1 := by
  simp

@[simp]
theorem inner_stdBasis_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ⟪stdBasis d i, stdBasis d j⟫ = 0 := by
  simp [stdBasis, EuclideanSpace.single, PiLp.inner_apply, hij]

/-- Inner product of two images of standard basis vectors under a normed bilinear map:
orthogonal whenever one index agrees and the other differs. -/
theorem IsNormedBilinearMap.inner_basis_eq_zero_of_ne_right {r s n : ℕ}
    {f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}
    (hf : IsNormedBilinearMap f) (i : Fin r) {j j' : Fin s} (hjj' : j ≠ j') :
    ⟪f (stdBasis r i) (stdBasis s j), f (stdBasis r i) (stdBasis s j')⟫ = 0 := by
  have h1 : ‖f (stdBasis r i) (stdBasis s j + stdBasis s j')‖ ^ 2 = 2 := by
    rw [isNormedBilinearMap_iff_norm_sq.mp hf]
    have hnormj : ‖stdBasis s j + stdBasis s j'‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_stdBasis_same, inner_stdBasis_same, inner_stdBasis_ne hjj',
        inner_stdBasis_ne hjj'.symm]
      norm_num
    rw [norm_stdBasis, one_pow, one_mul, hnormj]
  rw [map_add, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    isNormedBilinearMap_iff_norm_sq.mp hf, isNormedBilinearMap_iff_norm_sq.mp hf,
    norm_stdBasis, norm_stdBasis, norm_stdBasis] at h1
  have hcomm : ⟪f (stdBasis r i) (stdBasis s j'), f (stdBasis r i) (stdBasis s j)⟫ =
      ⟪f (stdBasis r i) (stdBasis s j), f (stdBasis r i) (stdBasis s j')⟫ :=
    real_inner_comm _ _
  linarith

/-- Inner product of images of standard basis vectors when the second index agrees and the first
differs. -/
theorem IsNormedBilinearMap.inner_basis_eq_zero_of_ne_left {r s n : ℕ}
    {f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}
    (hf : IsNormedBilinearMap f) {i i' : Fin r} (hii' : i ≠ i') (j : Fin s) :
    ⟪f (stdBasis r i) (stdBasis s j), f (stdBasis r i') (stdBasis s j)⟫ = 0 := by
  have h1 : ‖f (stdBasis r i + stdBasis r i') (stdBasis s j)‖ ^ 2 = 2 := by
    rw [isNormedBilinearMap_iff_norm_sq.mp hf]
    have hnormi : ‖stdBasis r i + stdBasis r i'‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_stdBasis_same, inner_stdBasis_same, inner_stdBasis_ne hii',
        inner_stdBasis_ne hii'.symm]
      norm_num
    rw [hnormi, norm_stdBasis, one_pow, mul_one]
  rw [map_add, LinearMap.add_apply, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    isNormedBilinearMap_iff_norm_sq.mp hf, isNormedBilinearMap_iff_norm_sq.mp hf,
    norm_stdBasis, norm_stdBasis, norm_stdBasis] at h1
  have hcomm : ⟪f (stdBasis r i') (stdBasis s j), f (stdBasis r i) (stdBasis s j)⟫ =
      ⟪f (stdBasis r i) (stdBasis s j), f (stdBasis r i') (stdBasis s j)⟫ :=
    real_inner_comm _ _
  linarith

/-- Skew-symmetry identity on off-diagonal basis pairs for any normed bilinear map. -/
theorem IsNormedBilinearMap.inner_basis_add_flip_eq_zero {r s n : ℕ}
    {f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}
    (hf : IsNormedBilinearMap f) {i i' : Fin r} (hii' : i ≠ i') {j j' : Fin s} (hjj' : j ≠ j') :
    ⟪f (stdBasis r i) (stdBasis s j), f (stdBasis r i') (stdBasis s j')⟫ +
      ⟪f (stdBasis r i) (stdBasis s j'), f (stdBasis r i') (stdBasis s j)⟫ = 0 := by
  have hnorm : ‖f (stdBasis r i + stdBasis r i') (stdBasis s j + stdBasis s j')‖ ^ 2 = 4 := by
    rw [isNormedBilinearMap_iff_norm_sq.mp hf]
    have hi : ‖stdBasis r i + stdBasis r i'‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_stdBasis_same, inner_stdBasis_same, inner_stdBasis_ne hii',
        inner_stdBasis_ne hii'.symm]
      norm_num
    have hj : ‖stdBasis s j + stdBasis s j'‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_stdBasis_same, inner_stdBasis_same, inner_stdBasis_ne hjj',
        inner_stdBasis_ne hjj'.symm]
      norm_num
    rw [hi, hj]
    norm_num
  let u₁₁ := f (stdBasis r i) (stdBasis s j)
  let u₁₂ := f (stdBasis r i) (stdBasis s j')
  let u₂₁ := f (stdBasis r i') (stdBasis s j)
  let u₂₂ := f (stdBasis r i') (stdBasis s j')
  have hu : f (stdBasis r i + stdBasis r i') (stdBasis s j + stdBasis s j') =
      (u₁₁ + u₁₂) + (u₂₁ + u₂₂) := by
    simp only [map_add, LinearMap.add_apply, u₁₁, u₁₂, u₂₁, u₂₂]
    abel
  have h11 : ⟪u₁₁, u₁₁⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, isNormedBilinearMap_iff_norm_sq.mp hf, norm_stdBasis,
      norm_stdBasis]; norm_num
  have h12 : ⟪u₁₂, u₁₂⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, isNormedBilinearMap_iff_norm_sq.mp hf, norm_stdBasis,
      norm_stdBasis]; norm_num
  have h21 : ⟪u₂₁, u₂₁⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, isNormedBilinearMap_iff_norm_sq.mp hf, norm_stdBasis,
      norm_stdBasis]; norm_num
  have h22 : ⟪u₂₂, u₂₂⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, isNormedBilinearMap_iff_norm_sq.mp hf, norm_stdBasis,
      norm_stdBasis]; norm_num
  have o1 : ⟪u₁₁, u₁₂⟫ = 0 := hf.inner_basis_eq_zero_of_ne_right i hjj'
  have o2 : ⟪u₂₁, u₂₂⟫ = 0 := hf.inner_basis_eq_zero_of_ne_right i' hjj'
  have o3 : ⟪u₁₁, u₂₁⟫ = 0 := hf.inner_basis_eq_zero_of_ne_left hii' j
  have o4 : ⟪u₁₂, u₂₂⟫ = 0 := hf.inner_basis_eq_zero_of_ne_left hii' j'
  have o1' : ⟪u₁₂, u₁₁⟫ = 0 := by rw [real_inner_comm, o1]
  have o2' : ⟪u₂₂, u₂₁⟫ = 0 := by rw [real_inner_comm, o2]
  have o3' : ⟪u₂₁, u₁₁⟫ = 0 := by rw [real_inner_comm, o3]
  have o4' : ⟪u₂₂, u₁₂⟫ = 0 := by rw [real_inner_comm, o4]
  have hc1 : ⟪u₂₁, u₁₂⟫ = ⟪u₁₂, u₂₁⟫ := real_inner_comm _ _
  have hc2 : ⟪u₂₂, u₁₁⟫ = ⟪u₁₁, u₂₂⟫ := real_inner_comm _ _
  rw [hu, ← real_inner_self_eq_norm_sq] at hnorm
  simp only [inner_add_left, inner_add_right, h11, h12, h21, h22,
    o1, o2, o3, o4, o1', o2', o3', o4', hc1, hc2] at hnorm
  dsimp only [u₁₁, u₁₂, u₂₁, u₂₂] at hnorm
  linarith

/-- Two `[r, s, n]_ℝ` bilinear maps `f, g` are orthogonally equivalent (`FormulaEquiv f g`) if
there exist linear isometries `α, β, γ` on `ℝ^r, ℝ^s, ℝ^n` satisfying
`γ (g x y) = f (α x) (β y)`. -/
def FormulaEquiv {r s n : ℕ}
    (f g : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (α : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r))
    (β : EuclideanSpace ℝ (Fin s) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin s))
    (γ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
    ∀ x y, γ (g x y) = f (α x) (β y)

/-- Definitional unfolding of `FormulaEquiv`. -/
theorem formulaEquiv_def {r s n : ℕ}
    (f g : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) :
    FormulaEquiv f g =
      ∃ (α : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r))
        (β : EuclideanSpace ℝ (Fin s) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin s))
        (γ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
        ∀ x y, γ (g x y) = f (α x) (β y) := rfl

/-- Reflexivity of `FormulaEquiv`. -/
theorem FormulaEquiv.refl {r s n : ℕ}
    (f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) : FormulaEquiv f f :=
  ⟨LinearIsometryEquiv.refl ℝ _, LinearIsometryEquiv.refl ℝ _,
    LinearIsometryEquiv.refl ℝ _, fun _ _ ↦ rfl⟩

/-- Symmetry of `FormulaEquiv`. -/
theorem FormulaEquiv.symm {r s n : ℕ}
    {f g : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}
    (h : FormulaEquiv f g) : FormulaEquiv g f := by
  rcases h with ⟨α, β, γ, hfg⟩
  refine ⟨α.symm, β.symm, γ.symm, fun x y ↦ ?_⟩
  have h1 := hfg (α.symm x) (β.symm y)
  simp only [LinearIsometryEquiv.apply_symm_apply] at h1
  rw [← h1, LinearIsometryEquiv.symm_apply_apply]

/-- Transitivity of `FormulaEquiv`. -/
theorem FormulaEquiv.trans {r s n : ℕ}
    {f g h : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}
    (h₁ : FormulaEquiv f g) (h₂ : FormulaEquiv g h) : FormulaEquiv f h := by
  rcases h₁ with ⟨α₁, β₁, γ₁, hfg⟩
  rcases h₂ with ⟨α₂, β₂, γ₂, hgh⟩
  refine ⟨α₂.trans α₁, β₂.trans β₁, γ₂.trans γ₁, fun x y ↦ ?_⟩
  simp only [LinearIsometryEquiv.trans_apply, hgh, hfg]

/-- Orthogonal equivalence preserves `IsNormedBilinearMap`. -/
theorem FormulaEquiv.isNormedBilinearMap_iff {r s n : ℕ}
    {f g : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}
    (h : FormulaEquiv f g) : IsNormedBilinearMap f ↔ IsNormedBilinearMap g := by
  have imp : ∀ {u v : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}, FormulaEquiv u v →
      IsNormedBilinearMap u → IsNormedBilinearMap v := by
    rintro u v ⟨α, β, γ, huv⟩ hu x y
    rw [← γ.norm_map (v x y), huv x y, hu (α x) (β y), α.norm_map, β.norm_map]
  exact ⟨imp h, imp h.symm⟩

end RealComposition

/-! ### Integer composition formulas and Lemma 1 -/

section IntComposition

/-- Real bilinear extension `ℝ^r × ℝ^s → ℝ^n` of an integer bilinear map
`B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)`. -/
def realOfIntBilin {r s n : ℕ}
    (B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ WithLp.toLp 2 fun k ↦
      ∑ i : Fin r, ∑ j : Fin s, ((B (Pi.single i 1) (Pi.single j 1) k : ℤ) : ℝ) * x i * y j)
    (fun x₁ x₂ y ↦ by
      ext k
      simp only [PiLp.add_apply]
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by
      ext k
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)
    (fun x y₁ y₂ ↦ by
      ext k
      simp only [PiLp.add_apply]
      simp_rw [mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by
      ext k
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)

@[simp]
theorem realOfIntBilin_apply {r s n : ℕ}
    (B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (x : EuclideanSpace ℝ (Fin r)) (y : EuclideanSpace ℝ (Fin s)) (k : Fin n) :
    realOfIntBilin B x y k =
      ∑ i : Fin r, ∑ j : Fin s, ((B (Pi.single i 1) (Pi.single j 1) k : ℤ) : ℝ) * x i * y j :=
  rfl

theorem realOfIntBilin_stdBasis {r s n : ℕ}
    (B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (i : Fin r) (j : Fin s) (k : Fin n) :
    realOfIntBilin B (stdBasis r i) (stdBasis s j) k =
      ((B (Pi.single i 1) (Pi.single j 1) k : ℤ) : ℝ) := by
  simp [realOfIntBilin_apply]

/-- An integer bilinear map `B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)` forms an
`[r, s, n]_ℤ` composition formula if its real bilinear extension is a normed bilinear map. -/
def IsIntComposition {r s n : ℕ}
    (B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)) : Prop :=
  IsNormedBilinearMap (realOfIntBilin B)

/-- Definitional unfolding of `IsIntComposition`. -/
theorem isIntComposition_def {r s n : ℕ}
    (B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :
    IsIntComposition B = IsNormedBilinearMap (realOfIntBilin B) := rfl

private lemma int_bilin_eval_eq_sum {r s n : ℕ}
    (B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (x : Fin r → ℤ) (y : Fin s → ℤ) (k : Fin n) :
    B x y k = ∑ i : Fin r, ∑ j : Fin s, B (Pi.single i 1) (Pi.single j 1) k * x i * y j := by
  have hx : x = ∑ i : Fin r, x i • Pi.single i (1 : ℤ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hy : y = ∑ j : Fin s, y j • Pi.single j (1 : ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.sum_apply, Pi.smul_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s)))]
  refine Finset.sum_congr (M := ℤ) rfl fun i _ ↦ ?_
  refine Finset.sum_congr (M := ℤ) rfl fun j _ ↦ ?_
  ring

private lemma int_basis_sum_sq {d : ℕ} (i : Fin d) :
    ∑ a : Fin d, ((Pi.single i (1 : ℤ) : Fin d → ℤ) a) ^ 2 = 1 := by
  simp [Pi.single_apply]

private lemma int_basis_pair_sum_sq {d : ℕ} {i i' : Fin d} (hii' : i ≠ i') :
    ∑ a : Fin d, ((Pi.single i (1 : ℤ) : Fin d → ℤ) a +
      (Pi.single i' (1 : ℤ) : Fin d → ℤ) a) ^ 2 = 2 := by
  have hex : ∀ a : Fin d,
      ((Pi.single i (1 : ℤ) : Fin d → ℤ) a + (Pi.single i' (1 : ℤ) : Fin d → ℤ) a) ^ 2 =
        ((Pi.single i (1 : ℤ) : Fin d → ℤ) a) ^ 2 +
          ((Pi.single i' (1 : ℤ) : Fin d → ℤ) a) ^ 2 := by
    intro a
    by_cases hai : a = i
    · subst hai; simp [hii']
    · simp [Pi.single_apply, hai]
  simp_rw [hex, Finset.sum_add_distrib, int_basis_sum_sq]
  norm_num

/-- Characterization of `IsIntComposition` purely as an integer sum-of-squares identity on
`ℤ^r × ℤ^s`. -/
theorem isIntComposition_iff_int_sq {r s n : ℕ}
    {B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)} :
    IsIntComposition B ↔
      ∀ (x : Fin r → ℤ) (y : Fin s → ℤ),
        (∑ i : Fin r, x i ^ 2) * (∑ j : Fin s, y j ^ 2) = ∑ k : Fin n, (B x y k) ^ 2 := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · have hreal := isNormedBilinearMap_iff_sq.mp h
      (WithLp.toLp 2 fun i ↦ (x i : ℝ)) (WithLp.toLp 2 fun j ↦ (y j : ℝ))
    have hcast : ∀ k : Fin n,
        realOfIntBilin B (WithLp.toLp 2 fun i ↦ (x i : ℝ))
          (WithLp.toLp 2 fun j ↦ (y j : ℝ)) k = ((B x y k : ℤ) : ℝ) := by
      intro k
      rw [realOfIntBilin_apply, int_bilin_eval_eq_sum B x y k]
      push_cast
      rfl
    simp only [hcast] at hreal
    exact_mod_cast hreal
  · refine isNormedBilinearMap_iff_sq.mpr fun x y ↦ ?_
    let c : Fin r → Fin s → Fin n → ℤ := fun i j k ↦ B (Pi.single i 1) (Pi.single j 1) k
    have hdot_same : ∀ i j, ∑ k : Fin n, ((c i j k : ℤ) : ℝ) ^ 2 = 1 := by
      intro i j
      have h0 := h (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ))
      rw [int_basis_sum_sq, int_basis_sum_sq, one_mul] at h0
      have h2 : ∑ k : Fin n, (c i j k) ^ 2 = 1 := by
        simpa only [c] using h0.symm
      exact_mod_cast h2
    have hdot_right : ∀ i j j', j ≠ j' →
        ∑ k : Fin n, ((c i j k : ℤ) : ℝ) * ((c i j' k : ℤ) : ℝ) = 0 := by
      intro i j j' hjj'
      have h0 := h (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ) + Pi.single j' (1 : ℤ))
      simp only [Pi.add_apply] at h0
      rw [int_basis_sum_sq, int_basis_pair_sum_sq hjj', one_mul] at h0
      have hstep : ∀ k : Fin n,
          (B (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ) + Pi.single j' (1 : ℤ)) k) ^ 2 =
            c i j k ^ 2 + c i j' k ^ 2 + 2 * (c i j k * c i j' k) := by
        intro k
        simp only [map_add, Pi.add_apply, c]
        ring
      have hrhs : ∑ k : Fin n,
          (B (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ) + Pi.single j' (1 : ℤ)) k) ^ 2 =
          ∑ k : Fin n, c i j k ^ 2 + ∑ k : Fin n, c i j' k ^ 2 +
            2 * ∑ k : Fin n, c i j k * c i j' k := by
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 : ∑ k : Fin n, c i j k ^ 2 = 1 := by exact_mod_cast hdot_same i j
      have hs2 : ∑ k : Fin n, c i j' k ^ 2 = 1 := by exact_mod_cast hdot_same i j'
      rw [hrhs, hs1, hs2] at h0
      have hz : ∑ k : Fin n, c i j k * c i j' k = 0 := by omega
      exact_mod_cast hz
    have hdot_left : ∀ i i' j, i ≠ i' →
        ∑ k : Fin n, ((c i j k : ℤ) : ℝ) * ((c i' j k : ℤ) : ℝ) = 0 := by
      intro i i' j hii'
      have h0 := h (Pi.single i (1 : ℤ) + Pi.single i' (1 : ℤ)) (Pi.single j (1 : ℤ))
      simp only [Pi.add_apply] at h0
      rw [int_basis_pair_sum_sq hii', int_basis_sum_sq, mul_one] at h0
      have hstep : ∀ k : Fin n,
          (B (Pi.single i (1 : ℤ) + Pi.single i' (1 : ℤ)) (Pi.single j (1 : ℤ)) k) ^ 2 =
            c i j k ^ 2 + c i' j k ^ 2 + 2 * (c i j k * c i' j k) := by
        intro k
        simp only [map_add, LinearMap.add_apply, Pi.add_apply, c]
        ring
      have hrhs : ∑ k : Fin n,
          (B (Pi.single i (1 : ℤ) + Pi.single i' (1 : ℤ)) (Pi.single j (1 : ℤ)) k) ^ 2 =
          ∑ k : Fin n, c i j k ^ 2 + ∑ k : Fin n, c i' j k ^ 2 +
            2 * ∑ k : Fin n, c i j k * c i' j k := by
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 : ∑ k : Fin n, c i j k ^ 2 = 1 := by exact_mod_cast hdot_same i j
      have hs2 : ∑ k : Fin n, c i' j k ^ 2 = 1 := by exact_mod_cast hdot_same i' j
      rw [hrhs, hs1, hs2] at h0
      have hz : ∑ k : Fin n, c i j k * c i' j k = 0 := by omega
      exact_mod_cast hz
    have hdot_skew : ∀ i i' j j', i ≠ i' → j ≠ j' →
        ∑ k : Fin n, ((c i j k : ℤ) : ℝ) * ((c i' j' k : ℤ) : ℝ) +
          ∑ k : Fin n, ((c i j' k : ℤ) : ℝ) * ((c i' j k : ℤ) : ℝ) = 0 := by
      intro i i' j j' hii' hjj'
      have h0 := h (Pi.single i (1 : ℤ) + Pi.single i' (1 : ℤ))
        (Pi.single j (1 : ℤ) + Pi.single j' (1 : ℤ))
      simp only [Pi.add_apply] at h0
      rw [int_basis_pair_sum_sq hii', int_basis_pair_sum_sq hjj'] at h0
      have hexp : ∀ k : Fin n,
          B (Pi.single i (1 : ℤ) + Pi.single i' (1 : ℤ))
            (Pi.single j (1 : ℤ) + Pi.single j' (1 : ℤ)) k =
            c i j k + c i j' k + c i' j k + c i' j' k := by
        intro k
        simp only [map_add, LinearMap.add_apply, Pi.add_apply, c]
        ring
      simp_rw [hexp] at h0
      have hsum_sq : ∑ k : Fin n, (c i j k + c i j' k + c i' j k + c i' j' k) ^ 2 =
          (∑ k, c i j k ^ 2 + ∑ k, c i j' k ^ 2 + ∑ k, c i' j k ^ 2 + ∑ k, c i' j' k ^ 2) +
          2 * (∑ k, c i j k * c i j' k + ∑ k, c i j k * c i' j k +
            ∑ k, c i j' k * c i' j' k + ∑ k, c i' j k * c i' j' k) +
          2 * (∑ k, c i j k * c i' j' k + ∑ k, c i j' k * c i' j k) := by
        simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hs11 : ∑ k : Fin n, c i j k ^ 2 = 1 := by exact_mod_cast hdot_same i j
      have hs12 : ∑ k : Fin n, c i j' k ^ 2 = 1 := by exact_mod_cast hdot_same i j'
      have hs21 : ∑ k : Fin n, c i' j k ^ 2 = 1 := by exact_mod_cast hdot_same i' j
      have hs22 : ∑ k : Fin n, c i' j' k ^ 2 = 1 := by exact_mod_cast hdot_same i' j'
      have hr1 : ∑ k : Fin n, c i j k * c i j' k = 0 := by
        exact_mod_cast hdot_right i j j' hjj'
      have hr2 : ∑ k : Fin n, c i' j k * c i' j' k = 0 := by
        exact_mod_cast hdot_right i' j j' hjj'
      have hl1 : ∑ k : Fin n, c i j k * c i' j k = 0 := by
        exact_mod_cast hdot_left i i' j hii'
      have hl2 : ∑ k : Fin n, c i j' k * c i' j' k = 0 := by
        exact_mod_cast hdot_left i i' j' hii'
      rw [hsum_sq, hs11, hs12, hs21, hs22, hr1, hr2, hl1, hl2] at h0
      have hz : ∑ k : Fin n, c i j k * c i' j' k + ∑ k : Fin n, c i j' k * c i' j k = 0 := by
        omega
      exact_mod_cast hz
    have hdot_all : ∀ i i' j j',
        ∑ k : Fin n, ((c i j k : ℤ) : ℝ) * ((c i' j' k : ℤ) : ℝ) +
          ∑ k : Fin n, ((c i j' k : ℤ) : ℝ) * ((c i' j k : ℤ) : ℝ) =
          if i = i' ∧ j = j' then 2 else 0 := by
      intro i i' j j'
      by_cases hi : i = i' <;> by_cases hj : j = j'
      · subst hi hj
        have hs := hdot_same i j
        simp only [← sq, hs, ↓reduceIte, and_self]
        norm_num
      · subst hi
        simp [hj, hdot_right i j j' hj, mul_comm]
      · subst hj
        simp [hi, hdot_left i i' j hi]
      · simp [hi, hj, hdot_skew i i' j j' hi hj]
    calc
      (∑ i : Fin r, (x i) ^ 2) * (∑ j : Fin s, (y j) ^ 2)
          = ∑ i : Fin r, ∑ j : Fin s, (x i) ^ 2 * (y j) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
      _ = (1 / 2 : ℝ) * ∑ i : Fin r, ∑ i' : Fin r, ∑ j : Fin s, ∑ j' : Fin s,
            (x i * x i' * y j * y j') * (if i = i' ∧ j = j' then 2 else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · simp only [true_and]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_eq_single j]
              · simp; ring
              · intro j' _ hj'
                simp [hj'.symm]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            · intro i' _ hi'
              simp [hi'.symm]
            · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = (1 / 2 : ℝ) * ∑ i : Fin r, ∑ i' : Fin r, ∑ j : Fin s, ∑ j' : Fin s,
            (x i * x i' * y j * y j') *
              (∑ k : Fin n, ((c i j k : ℤ) : ℝ) * ((c i' j' k : ℤ) : ℝ) +
                ∑ k : Fin n, ((c i j' k : ℤ) : ℝ) * ((c i' j k : ℤ) : ℝ)) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [hdot_all i i' j j']
      _ = ∑ k : Fin n, (realOfIntBilin B x y k) ^ 2 := by
            have hswap : ∑ i : Fin r, ∑ i' : Fin r, ∑ j : Fin s, ∑ j' : Fin s,
                (x i * x i' * y j * y j') *
                  ∑ k : Fin n, ((c i j' k : ℤ) : ℝ) * ((c i' j k : ℤ) : ℝ) =
                ∑ i : Fin r, ∑ i' : Fin r, ∑ j : Fin s, ∑ j' : Fin s,
                  (x i * x i' * y j * y j') *
                    ∑ k : Fin n, ((c i j k : ℤ) : ℝ) * ((c i' j' k : ℤ) : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
              ring
            have hhalf : (1 / 2 : ℝ) *
                ∑ i : Fin r, ∑ i' : Fin r, ∑ j : Fin s, ∑ j' : Fin s,
                  (x i * x i' * y j * y j') *
                    (∑ k : Fin n, ((c i j k : ℤ) : ℝ) * ((c i' j' k : ℤ) : ℝ) +
                      ∑ k : Fin n, ((c i j' k : ℤ) : ℝ) * ((c i' j k : ℤ) : ℝ)) =
                ∑ i : Fin r, ∑ i' : Fin r, ∑ j : Fin s, ∑ j' : Fin s,
                  (x i * x i' * y j * y j') *
                    ∑ k : Fin n, ((c i j k : ℤ) : ℝ) * ((c i' j' k : ℤ) : ℝ) := by
              simp_rw [mul_add, Finset.sum_add_distrib, hswap]
              ring
            rw [hhalf]
            have hprod_lhs :
                ∑ i : Fin r, ∑ i' : Fin r, ∑ j : Fin s, ∑ j' : Fin s,
                  (x i * x i' * y j * y j') *
                    ∑ k : Fin n, ((c i j k : ℤ) : ℝ) * ((c i' j' k : ℤ) : ℝ) =
                ∑ p : (Fin r × Fin r) × (Fin s × Fin s), ∑ k : Fin n,
                  (((c p.1.1 p.2.1 k : ℤ) : ℝ) * x p.1.1 * y p.2.1) *
                    (((c p.1.2 p.2.2 k : ℤ) : ℝ) * x p.1.2 * y p.2.2) := by
              simp_rw [Finset.mul_sum]
              rw [Fintype.sum_prod_type]
              simp_rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦
                Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
                  Finset.sum_congr rfl fun k _ ↦ ?_
              ring
            rw [hprod_lhs, Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp_rw [realOfIntBilin_apply, sq, Finset.sum_mul, Finset.mul_sum]
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
            trans ∑ i : Fin r, ∑ j : Fin s, ∑ i' : Fin r, ∑ j' : Fin s,
                (((c i j k : ℤ) : ℝ) * x i * y j) * (((c i' j' k : ℤ) : ℝ) * x i' * y j')
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))
                (t := (Finset.univ : Finset (Fin s)))]
            · rfl

/-- Existence of an `[r, s, n]_ℤ` composition formula. -/
def ExistsIntComposition (r s n : ℕ) : Prop :=
  ∃ B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ), IsIntComposition B

/-- Definitional unfolding of `ExistsIntComposition`. -/
theorem existsIntComposition_def (r s n : ℕ) :
    ExistsIntComposition r s n =
      ∃ B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ), IsIntComposition B := rfl

/-- Every `[r, s, n]_ℤ` composition formula yields an `[r, s, n]_ℝ` composition formula. -/
theorem ExistsIntComposition.existsRealComposition {r s n : ℕ}
    (h : ExistsIntComposition r s n) : ExistsRealComposition r s n :=
  let ⟨B, hB⟩ := h
  ⟨realOfIntBilin B, hB⟩

/-- The minimal dimension `r *ℤ s` for which an `[r, s, n]_ℤ` formula exists. -/
noncomputable def intCompositionMin (r s : ℕ) : ℕ :=
  sInf {n : ℕ | ExistsIntComposition r s n}

/-- Definitional unfolding of `intCompositionMin`. -/
theorem intCompositionMin_def (r s : ℕ) :
    intCompositionMin r s = sInf {n : ℕ | ExistsIntComposition r s n} := rfl

/-- The trivial `[r, s, r * s]_ℤ` formula exists for all `r, s`. -/
theorem existsIntComposition_mul (r s : ℕ) : ExistsIntComposition r s (r * s) := by
  let e : Fin r × Fin s ≃ Fin (r * s) := finProdFinEquiv
  let B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin (r * s) → ℤ) :=
    LinearMap.mk₂ ℤ (fun x y k ↦ x (e.symm k).1 * y (e.symm k).2)
      (fun x₁ x₂ y ↦ by ext k; simp [add_mul])
      (fun c x y ↦ by ext k; simp [mul_assoc])
      (fun x y₁ y₂ ↦ by ext k; simp [mul_add])
      (fun c x y ↦ by ext k; simp [mul_left_comm])
  refine ⟨B, isIntComposition_iff_int_sq.mpr fun x y ↦ ?_⟩
  have hsum : ∑ k : Fin (r * s), (B x y k) ^ 2 =
      ∑ p : Fin r × Fin s, (x p.1 * y p.2) ^ 2 := by
    refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
    simp [B]
  rw [hsum, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `r *ℝ s ≤ r *ℤ s` for all `r, s`. -/
theorem realCompositionMin_le_intCompositionMin (r s : ℕ) :
    realCompositionMin r s ≤ intCompositionMin r s :=
  Nat.sInf_le
    (Nat.sInf_mem (⟨r * s, existsIntComposition_mul r s⟩ :
      Set.Nonempty {n : ℕ | ExistsIntComposition r s n})).existsRealComposition

/-- `intCompositionMin r s` realizes an integer composition formula. -/
theorem existsIntComposition_intCompositionMin (r s : ℕ) :
    ExistsIntComposition r s (intCompositionMin r s) :=
  Nat.sInf_mem (⟨r * s, existsIntComposition_mul r s⟩ :
    Set.Nonempty {n : ℕ | ExistsIntComposition r s n})

/-- Any `[r, s, n]_ℤ` formula bounds `r *ℤ s ≤ n`. -/
theorem intCompositionMin_le {r s n : ℕ} (h : ExistsIntComposition r s n) :
    intCompositionMin r s ≤ n :=
  Nat.sInf_le h

/-- **Lemma 1**: In any `[r, s, n]_ℤ` composition formula, each basis product `x_i y_j` appears in
a unique output coordinate `z_k`, and its coefficient there is `±1`. -/
theorem coeff_pm_one_and_unique_of_isIntComposition {r s n : ℕ}
    {B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)}
    (hB : IsIntComposition B) (i : Fin r) (j : Fin s) :
    (∃! k : Fin n, B (Pi.single i 1) (Pi.single j 1) k ≠ 0) ∧
      ∀ k : Fin n, B (Pi.single i 1) (Pi.single j 1) k ≠ 0 →
        (B (Pi.single i 1) (Pi.single j 1) k = 1 ∨
          B (Pi.single i 1) (Pi.single j 1) k = -1) := by
  have hsq := isIntComposition_iff_int_sq.mp hB (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ))
  rw [int_basis_sum_sq, int_basis_sum_sq, one_mul] at hsq
  have hex : ∃ k : Fin n, B (Pi.single i 1) (Pi.single j 1) k ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ k : Fin n, (B (Pi.single i 1) (Pi.single j 1) k) ^ 2 = 0 := by
      simp [hnone]
    omega
  obtain ⟨k₀, hk₀⟩ := hex
  have hterm_ge : 1 ≤ (B (Pi.single i 1) (Pi.single j 1) k₀) ^ 2 := by
    have hp := sq_pos_iff.mpr hk₀
    omega
  have hrest : ∀ k : Fin n, k ≠ k₀ → (B (Pi.single i 1) (Pi.single j 1) k) ^ 2 = 0 := by
    intro k hk
    have hle : (B (Pi.single i 1) (Pi.single j 1) k₀) ^ 2 +
        (B (Pi.single i 1) (Pi.single j 1) k) ^ 2 ≤
        ∑ m : Fin n, (B (Pi.single i 1) (Pi.single j 1) m) ^ 2 := by
      have hsub : ({k₀, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun m ↦ (B (Pi.single i 1) (Pi.single j 1) m) ^ 2) hsub
        fun m _ _ ↦ sq_nonneg _
      simpa [Finset.sum_pair hk.symm] using hsum_le
    nlinarith
  have hk₀_sq : (B (Pi.single i 1) (Pi.single j 1) k₀) ^ 2 = 1 := by
    have hsum_eq : ∑ m : Fin n, (B (Pi.single i 1) (Pi.single j 1) m) ^ 2 =
        (B (Pi.single i 1) (Pi.single j 1) k₀) ^ 2 :=
      Finset.sum_eq_single k₀ (fun k _ hk ↦ hrest k hk)
        (fun hmem ↦ absurd (Finset.mem_univ k₀) hmem)
    omega
  have hk₀_pm : B (Pi.single i 1) (Pi.single j 1) k₀ = 1 ∨
      B (Pi.single i 1) (Pi.single j 1) k₀ = -1 := sq_eq_one_iff.mp hk₀_sq
  have huniq_k₀ : ∀ k : Fin n, B (Pi.single i 1) (Pi.single j 1) k ≠ 0 → k = k₀ := by
    intro k hk
    by_contra hne
    exact hk (sq_eq_zero_iff.mp (hrest k hne))
  refine ⟨⟨k₀, hk₀, huniq_k₀⟩, fun k hk ↦ ?_⟩
  rw [huniq_k₀ k hk]
  exact hk₀_pm

end IntComposition

/-! ### Intercalate matrices and consistent signings -/

section Intercalate

/-- Integer bilinear map `ℤ^r × ℤ^s → ℤ^n` associated to a `Fin n`-valued color matrix
`M : Matrix (Fin r) (Fin s) (Fin n)` and a sign table `ε`. -/
def intBilinOfFinMatrix {r s n : ℕ} (M : Matrix (Fin r) (Fin s) (Fin n)) (ε : Fin r → Fin s → ℤ) :
    (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
  LinearMap.mk₂ ℤ
    (fun x y k ↦ ∑ i : Fin r, ∑ j : Fin s, if M i j = k then ε i j * x i * y j else 0)
    (fun x₁ x₂ y ↦ by
      ext k
      simp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring)
    (fun c x y ↦ by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring)
    (fun x y₁ y₂ ↦ by
      ext k
      simp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring)
    (fun c x y ↦ by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring)

@[simp]
theorem intBilinOfFinMatrix_apply {r s n : ℕ} (M : Matrix (Fin r) (Fin s) (Fin n))
    (ε : Fin r → Fin s → ℤ) (x : Fin r → ℤ) (y : Fin s → ℤ) (k : Fin n) :
    intBilinOfFinMatrix M ε x y k =
      ∑ i : Fin r, ∑ j : Fin s, if M i j = k then ε i j * x i * y j else 0 := rfl

/-- If `M : Matrix (Fin r) (Fin s) (Fin n)` is intercalate and consistently signed by `ε`, then
`intBilinOfFinMatrix M ε` is an `[r, s, n]_ℤ` composition formula. -/
theorem isIntComposition_intBilinOfFinMatrix {r s n : ℕ} (M : Matrix (Fin r) (Fin s) (Fin n))
    (ε : Fin r → Fin s → ℤ)
    (hI : M.IsIntercalate)
    (hε : M.IsConsistentlySigned ε) :
    IsIntComposition (intBilinOfFinMatrix M ε) := by
  refine isIntComposition_iff_int_sq.mpr fun x y ↦ ?_
  have hM_inj_row : ∀ i j j', M i j = M i j' → j = j' := fun i _ _ h ↦ hI.inj_row i h
  have hM_inj_col : ∀ i i' j, M i j = M i' j → i = i' := fun _ _ j h ↦ hI.inj_col j h
  have hM_inter : ∀ i j i' j', M i j = M i' j' → M i j' = M i' j :=
    fun _ _ _ _ h ↦ hI.intercalate h
  have hsum_eval : ∀ x : Fin r → ℤ, ∀ y : Fin s → ℤ,
      ∑ k : Fin n, (intBilinOfFinMatrix M ε x y k) ^ 2 =
        ∑ i : Fin r, ∑ j : Fin s, x i ^ 2 * y j ^ 2 := by
    intro x' y'
    have hsq_exp : ∀ k : Fin n,
        (intBilinOfFinMatrix M ε x' y' k) ^ 2 =
          ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin s ↦ M p.1 p.2 = k),
            ∑ q ∈ Finset.univ.filter (fun q : Fin r × Fin s ↦ M q.1 q.2 = k),
              (ε p.1 p.2 * x' p.1 * y' p.2) * (ε q.1 q.2 * x' q.1 * y' q.2) := by
      intro k
      have hterm : intBilinOfFinMatrix M ε x' y' k =
          ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin s ↦ M p.1 p.2 = k),
            ε p.1 p.2 * x' p.1 * y' p.2 := by
        rw [intBilinOfFinMatrix_apply, ← Fintype.sum_prod_type', Finset.sum_filter]
      rw [hterm, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hsq_exp]
    have hsplit : ∀ k : Fin n,
        (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin s ↦ M p.1 p.2 = k),
          ∑ q ∈ Finset.univ.filter (fun q : Fin r × Fin s ↦ M q.1 q.2 = k),
            (ε p.1 p.2 * x' p.1 * y' p.2) * (ε q.1 q.2 * x' q.1 * y' q.2)) =
        (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin s ↦ M p.1 p.2 = k),
          x' p.1 ^ 2 * y' p.2 ^ 2) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin s ↦ M p.1 p.2 = k),
          ∑ q ∈ (Finset.univ.filter (fun q : Fin r × Fin s ↦ M q.1 q.2 = k)).filter (· ≠ p),
            (ε p.1 p.2 * x' p.1 * y' p.2) * (ε q.1 q.2 * x' q.1 * y' q.2)) := by
      intro k
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have heq : (ε p.1 p.2 * x' p.1 * y' p.2) * (ε p.1 p.2 * x' p.1 * y' p.2) =
          x' p.1 ^ 2 * y' p.2 ^ 2 := by
        rcases hε.1 p.1 p.2 with h1 | h1 <;> rw [h1] <;> ring
      rw [← Finset.add_sum_erase _ _ hp, heq]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q
      simp [and_comm]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag : ∑ k : Fin n,
        ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin s ↦ M p.1 p.2 = k),
          x' p.1 ^ 2 * y' p.2 ^ 2 =
        ∑ i : Fin r, ∑ j : Fin s, x' i ^ 2 * y' j ^ 2 := by
      have hpart := Finset.sum_fiberwise (Finset.univ : Finset (Fin r × Fin s))
        (fun p ↦ M p.1 p.2) (fun p ↦ x' p.1 ^ 2 * y' p.2 ^ 2)
      rw [← Fintype.sum_prod_type']
      simpa using hpart
    have hoff : ∑ k : Fin n,
        ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin s ↦ M p.1 p.2 = k),
          ∑ q ∈ (Finset.univ.filter (fun q : Fin r × Fin s ↦ M q.1 q.2 = k)).filter (· ≠ p),
            (ε p.1 p.2 * x' p.1 * y' p.2) * (ε q.1 q.2 * x' q.1 * y' q.2) = 0 := by
      have hre : ∑ k : Fin n,
          ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin s ↦ M p.1 p.2 = k),
            ∑ q ∈ (Finset.univ.filter (fun q : Fin r × Fin s ↦ M q.1 q.2 = k)).filter (· ≠ p),
              (ε p.1 p.2 * x' p.1 * y' p.2) * (ε q.1 q.2 * x' q.1 * y' q.2) =
          ∑ p : Fin r × Fin s,
            ∑ q ∈ (Finset.univ.filter (fun q : Fin r × Fin s ↦ M q.1 q.2 = M p.1 p.2)).filter
              (· ≠ p),
              (ε p.1 p.2 * x' p.1 * y' p.2) * (ε q.1 q.2 * x' q.1 * y' q.2) := by
        have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin r × Fin s))
          (fun p ↦ M p.1 p.2)
          (fun p ↦ ∑ q ∈ (Finset.univ.filter (fun q : Fin r × Fin s ↦
            M q.1 q.2 = M p.1 p.2)).filter (· ≠ p),
            (ε p.1 p.2 * x' p.1 * y' p.2) * (ε q.1 q.2 * x' q.1 * y' q.2))
        rw [← hfib]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
        have hpk : M p.1 p.2 = k := (Finset.mem_filter.mp hp).2
        simp [hpk]
      rw [hre]
      let S := (Finset.univ : Finset ((Fin r × Fin s) × (Fin r × Fin s))).filter
        (fun pq ↦ M pq.2.1 pq.2.2 = M pq.1.1 pq.1.2 ∧ pq.2 ≠ pq.1)
      have hS : ∑ p : Fin r × Fin s,
          ∑ q ∈ (Finset.univ.filter (fun q : Fin r × Fin s ↦ M q.1 q.2 = M p.1 p.2)).filter
            (· ≠ p),
            (ε p.1 p.2 * x' p.1 * y' p.2) * (ε q.1 q.2 * x' q.1 * y' q.2) =
          ∑ pq ∈ S, (ε pq.1.1 pq.1.2 * x' pq.1.1 * y' pq.1.2) *
            (ε pq.2.1 pq.2.2 * x' pq.2.1 * y' pq.2.2) := by
        conv_rhs => rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases h1 : M q.1 q.2 = M p.1 p.2 <;> by_cases h2 : q = p <;> simp [h1, h2]
      rw [hS]
      let ι : (Fin r × Fin s) × (Fin r × Fin s) → (Fin r × Fin s) × (Fin r × Fin s) :=
        fun pq ↦ ((pq.1.1, pq.2.2), (pq.2.1, pq.1.2))
      have hι_mem : ∀ pq ∈ S, ι pq ∈ S := by
        intro pq hpq
        rcases Finset.mem_filter.mp hpq with ⟨_, hMeq, hne⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact (hM_inter pq.1.1 pq.1.2 pq.2.1 pq.2.2 hMeq.symm).symm
        · intro heq
          rcases Prod.ext_iff.mp heq with ⟨hfst, hsnd⟩
          exact hne (Prod.ext hfst hsnd.symm)
      have hι_invol : ∀ pq ∈ S, ι (ι pq) = pq := fun _ _ ↦ rfl
      have hneg : ∀ pq ∈ S,
          (ε (ι pq).1.1 (ι pq).1.2 * x' (ι pq).1.1 * y' (ι pq).1.2) *
            (ε (ι pq).2.1 (ι pq).2.2 * x' (ι pq).2.1 * y' (ι pq).2.2) =
          - ((ε pq.1.1 pq.1.2 * x' pq.1.1 * y' pq.1.2) *
              (ε pq.2.1 pq.2.2 * x' pq.2.1 * y' pq.2.2)) := by
        intro pq hpq
        rcases Finset.mem_filter.mp hpq with ⟨_, hMeq, hne⟩
        have hi : pq.1.1 ≠ pq.2.1 := by
          intro h
          apply hne
          exact Prod.ext h.symm (hM_inj_row _ _ _ (by rw [hMeq, h])).symm
        have hj : pq.1.2 ≠ pq.2.2 := by
          intro h
          apply hne
          exact Prod.ext (hM_inj_col _ _ _ (by rw [hMeq, h])).symm h.symm
        have hs := hε.rect_neg_one hi hj hMeq.symm
        have h1 : ε pq.1.1 pq.1.2 ^ 2 = 1 := by
          rcases hε.1 pq.1.1 pq.1.2 with h | h <;> rw [h] <;> norm_num
        have h2 : ε pq.2.1 pq.2.2 ^ 2 = 1 := by
          rcases hε.1 pq.2.1 pq.2.2 with h | h <;> rw [h] <;> norm_num
        have hs' : ε pq.1.1 pq.2.2 * ε pq.2.1 pq.1.2 =
            -(ε pq.1.1 pq.1.2 * ε pq.2.1 pq.2.2) := by
          calc
            ε pq.1.1 pq.2.2 * ε pq.2.1 pq.1.2
                = (ε pq.1.1 pq.1.2 * ε pq.1.1 pq.2.2 * ε pq.2.1 pq.1.2 * ε pq.2.1 pq.2.2) *
                    (ε pq.1.1 pq.1.2 * ε pq.2.1 pq.2.2) := by
                    calc
                      ε pq.1.1 pq.2.2 * ε pq.2.1 pq.1.2
                          = (ε pq.1.1 pq.1.2 ^ 2) * (ε pq.2.1 pq.2.2 ^ 2) *
                              (ε pq.1.1 pq.2.2 * ε pq.2.1 pq.1.2) := by rw [h1, h2]; ring
                      _ = _ := by ring
            _ = -1 * (ε pq.1.1 pq.1.2 * ε pq.2.1 pq.2.2) := by rw [hs]
            _ = -(ε pq.1.1 pq.1.2 * ε pq.2.1 pq.2.2) := by ring
        dsimp [ι]
        calc
          (ε pq.1.1 pq.2.2 * x' pq.1.1 * y' pq.2.2) *
              (ε pq.2.1 pq.1.2 * x' pq.2.1 * y' pq.1.2)
              = (ε pq.1.1 pq.2.2 * ε pq.2.1 pq.1.2) *
                  (x' pq.1.1 * y' pq.1.2 * x' pq.2.1 * y' pq.2.2) := by ring
          _ = -(ε pq.1.1 pq.1.2 * ε pq.2.1 pq.2.2) *
                  (x' pq.1.1 * y' pq.1.2 * x' pq.2.1 * y' pq.2.2) := by rw [hs']
          _ = -((ε pq.1.1 pq.1.2 * x' pq.1.1 * y' pq.1.2) *
                  (ε pq.2.1 pq.2.2 * x' pq.2.1 * y' pq.2.2)) := by ring
      have hsum_ι :
          ∑ pq ∈ S, (ε (ι pq).1.1 (ι pq).1.2 * x' (ι pq).1.1 * y' (ι pq).1.2) *
            (ε (ι pq).2.1 (ι pq).2.2 * x' (ι pq).2.1 * y' (ι pq).2.2) =
          ∑ pq ∈ S, (ε pq.1.1 pq.1.2 * x' pq.1.1 * y' pq.1.2) *
            (ε pq.2.1 pq.2.2 * x' pq.2.1 * y' pq.2.2) :=
        Finset.sum_bij (fun pq _ ↦ ι pq) hι_mem
          (fun a ha b hb h ↦ by
            have := congrArg ι h
            rwa [hι_invol a ha, hι_invol b hb] at this)
          (fun b hb ↦ ⟨ι b, hι_mem b hb, hι_invol b hb⟩)
          (fun _ _ ↦ rfl)
      have hsum_neg :
          ∑ pq ∈ S, (ε pq.1.1 pq.1.2 * x' pq.1.1 * y' pq.1.2) *
            (ε pq.2.1 pq.2.2 * x' pq.2.1 * y' pq.2.2) =
          - ∑ pq ∈ S, (ε pq.1.1 pq.1.2 * x' pq.1.1 * y' pq.1.2) *
            (ε pq.2.1 pq.2.2 * x' pq.2.1 * y' pq.2.2) := by
        conv_lhs => rw [← hsum_ι]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl hneg
      omega
    rw [hdiag, hoff, add_zero]
  rw [hsum_eval x y, Finset.sum_mul]
  refine Eq.symm (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Finset.mul_sum]

/-- Correspondence between `[r, s, n]_ℤ` composition formulas and consistently signed `r × s`
intercalate matrices with at most `n` colors. -/
theorem existsIntComposition_iff_exists_consistentlySigned (r s n : ℕ) :
    ExistsIntComposition r s n ↔
      ∃ (M : Matrix (Fin r) (Fin s) ℕ) (ε : Fin r → Fin s → ℤ),
        M.IsIntercalate ∧ M.colorCount ≤ n ∧ M.IsConsistentlySigned ε := by
  classical
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun ⟨M, ε, hI, hc, hε⟩ ↦ ?_⟩
  · have hlem1 := fun (i : Fin r) (j : Fin s) ↦
      coeff_pm_one_and_unique_of_isIntComposition hB i j
    let kFn : Fin r → Fin s → Fin n := fun i j ↦ (hlem1 i j).1.exists.choose
    have hkFn_ne : ∀ i j, B (Pi.single i 1) (Pi.single j 1) (kFn i j) ≠ 0 :=
      fun i j ↦ (hlem1 i j).1.exists.choose_spec
    have hkFn_spec : ∀ i j, B (Pi.single i 1) (Pi.single j 1) (kFn i j) ≠ 0 ∧
        (B (Pi.single i 1) (Pi.single j 1) (kFn i j) = 1 ∨
          B (Pi.single i 1) (Pi.single j 1) (kFn i j) = -1) :=
      fun i j ↦ ⟨hkFn_ne i j, (hlem1 i j).2 (kFn i j) (hkFn_ne i j)⟩
    have hkFn_zero : ∀ i j k, k ≠ kFn i j →
        B (Pi.single i 1) (Pi.single j 1) k = 0 := by
      intro i j k hk
      by_contra hne
      have heq1 := (hlem1 i j).1.unique hne (hkFn_ne i j)
      exact hk heq1
    let M : Matrix (Fin r) (Fin s) ℕ := Matrix.of fun i j ↦ (kFn i j).val
    let ε : Fin r → Fin s → ℤ := fun i j ↦ B (Pi.single i 1) (Pi.single j 1) (kFn i j)
    have hinner : ∀ i₁ j₁ i₂ j₂,
        ⟪realOfIntBilin B (stdBasis r i₁) (stdBasis s j₁),
          realOfIntBilin B (stdBasis r i₂) (stdBasis s j₂)⟫ =
        if kFn i₁ j₁ = kFn i₂ j₂ then ((ε i₁ j₁ * ε i₂ j₂ : ℤ) : ℝ) else 0 := by
      intro i₁ j₁ i₂ j₂
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, realOfIntBilin_stdBasis]
      rw [Finset.sum_eq_single (kFn i₁ j₁)]
      · by_cases heq : kFn i₁ j₁ = kFn i₂ j₂
        · simp only [heq, ↓reduceIte, ε]
          push_cast
          ring
        · have hz := hkFn_zero i₂ j₂ (kFn i₁ j₁) heq
          simp [heq, hz]
      · intro k _ hk
        rw [hkFn_zero i₁ j₁ k hk]
        simp
      · intro hk; exact absurd (Finset.mem_univ _) hk
    refine ⟨M, ε, ?_, ?_, ?_⟩
    · refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun i j i' j' h ↦ ?_⟩
      · by_contra hne
        have hk : kFn i j₁ = kFn i j₂ := Fin.ext h
        have ho := hB.inner_basis_eq_zero_of_ne_right i hne
        simp only [hinner, hk, ↓reduceIte] at ho
        rcases (hkFn_spec i j₁).2 with h1 | h1 <;> rcases (hkFn_spec i j₂).2 with h2 | h2 <;>
          simp [ε, h1, h2] at ho
      · by_contra hne
        have hk : kFn i₁ j = kFn i₂ j := Fin.ext h
        have ho := hB.inner_basis_eq_zero_of_ne_left hne j
        simp only [hinner, hk, ↓reduceIte] at ho
        rcases (hkFn_spec i₁ j).2 with h1 | h1 <;> rcases (hkFn_spec i₂ j).2 with h2 | h2 <;>
          simp [ε, h1, h2] at ho
      · have hk : kFn i j' = kFn i' j := by
          by_cases hi : i = i'
          · subst hi
            have hj : j = j' := by
              by_contra hne
              have hk' : kFn i j = kFn i j' := Fin.ext h
              have ho := hB.inner_basis_eq_zero_of_ne_right i hne
              simp only [hinner, hk', ↓reduceIte] at ho
              rcases (hkFn_spec i j).2 with h1 | h1 <;>
                rcases (hkFn_spec i j').2 with h2 | h2 <;> simp [ε, h1, h2] at ho
            subst hj; rfl
          · by_cases hj : j = j'
            · subst hj
              exfalso
              have hk' : kFn i j = kFn i' j := Fin.ext h
              have ho := hB.inner_basis_eq_zero_of_ne_left hi j
              simp only [hinner, hk', ↓reduceIte] at ho
              rcases (hkFn_spec i j).2 with h1 | h1 <;>
                rcases (hkFn_spec i' j).2 with h2 | h2 <;> simp [ε, h1, h2] at ho
            · have hs := hB.inner_basis_add_flip_eq_zero hi hj
              have hk' : kFn i j = kFn i' j' := Fin.ext h
              simp only [hinner, hk', ↓reduceIte] at hs
              by_cases hk2 : kFn i j' = kFn i' j
              · exact hk2
              · simp only [hk2, ↓reduceIte, add_zero] at hs
                rcases (hkFn_spec i j).2 with h1 | h1 <;>
                  rcases (hkFn_spec i' j').2 with h2 | h2 <;> simp [ε, h1, h2] at hs
        exact congrArg Fin.val hk
    · have hsub : Finset.univ.image (fun p : Fin r × Fin s ↦ M p.1 p.2) ⊆
          Finset.univ.image (fun k : Fin n ↦ k.val) := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨p, _, rfl⟩
        exact Finset.mem_image.mpr ⟨kFn p.1 p.2, Finset.mem_univ _, rfl⟩
      rw [Matrix.colorCount_def]
      calc
        (Finset.univ.image (fun p : Fin r × Fin s ↦ M p.1 p.2)).card ≤
            (Finset.univ.image (fun k : Fin n ↦ k.val)).card :=
          Finset.card_le_card hsub
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = n := Fintype.card_fin n
    · refine ⟨fun i j ↦ (hkFn_spec i j).2, fun i j i' j' hii' hjj' hMeq ↦ ?_⟩
      have hs := hB.inner_basis_add_flip_eq_zero hii' hjj'
      have hk1 : kFn i j = kFn i' j' := Fin.ext hMeq
      have hk2 : kFn i j' = kFn i' j := Fin.ext (hB.inner_basis_add_flip_eq_zero hii' hjj' |>
        fun h0 ↦ by
          simp only [hinner, hk1, ↓reduceIte] at h0
          by_contra hne
          have hnk : kFn i j' ≠ kFn i' j := fun he ↦ hne (congrArg Fin.val he)
          simp only [hnk, ↓reduceIte, add_zero] at h0
          rcases (hkFn_spec i j).2 with h1 | h1 <;>
            rcases (hkFn_spec i' j').2 with h2 | h2 <;> simp [ε, h1, h2] at h0)
      simp only [hinner, hk1, hk2, ↓reduceIte] at hs
      have hsum : ε i j * ε i' j' + ε i j' * ε i' j = 0 := by exact_mod_cast hs
      have hsq1 : ε i j' ^ 2 = 1 := by
        rcases (hkFn_spec i j').2 with h1 | h1 <;> dsimp only [ε] <;> rw [h1] <;> norm_num
      have hsq2 : ε i' j ^ 2 = 1 := by
        rcases (hkFn_spec i' j).2 with h1 | h1 <;> dsimp only [ε] <;> rw [h1] <;> norm_num
      calc
        ε i j * ε i j' * ε i' j * ε i' j'
            = (ε i j * ε i' j') * (ε i j' * ε i' j) := by ring
        _ = -(ε i j' * ε i' j) * (ε i j' * ε i' j) := by
              rw [show ε i j * ε i' j' = -(ε i j' * ε i' j) by omega]
        _ = -((ε i j' ^ 2) * (ε i' j ^ 2)) := by ring
        _ = -1 := by rw [hsq1, hsq2]; ring
  · let colors := Finset.univ.image (fun p : Fin r × Fin s ↦ M p.1 p.2)
    have hcard : colors.card ≤ n := hc
    let e := colors.equivFin
    let g : Fin r → Fin s → Fin n := fun i j ↦
      Fin.castLE hcard (e ⟨M i j, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩)
    have hg_eq : ∀ i j i' j', g i j = g i' j' ↔ M i j = M i' j' := by
      intro i j i' j'
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 : (e ⟨M i j, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩).val =
            (e ⟨M i' j', Finset.mem_image.mpr ⟨(i', j'), Finset.mem_univ _, rfl⟩⟩).val := by
          simpa [g] using congrArg Fin.val h
        have h2 := e.injective (Fin.ext h1)
        exact congrArg Subtype.val h2
      · simp only [g, h]
    have hI' : (Matrix.of g).IsIntercalate := by
      refine ⟨fun i j₁ j₂ h ↦ hI.inj_row i ((hg_eq i j₁ i j₂).mp h),
        fun j i₁ i₂ h ↦ hI.inj_col j ((hg_eq i₁ j i₂ j).mp h),
        fun i j i' j' h ↦ (hg_eq i j' i' j).mpr (hI.intercalate ((hg_eq i j i' j').mp h))⟩
    have hε' : (Matrix.of g).IsConsistentlySigned ε :=
      ⟨hε.pm_one, fun i j i' j' hi hj h ↦ hε.rect_neg_one hi hj ((hg_eq i j i' j').mp h)⟩
    exact ⟨intBilinOfFinMatrix (Matrix.of g) ε,
      isIntComposition_intBilinOfFinMatrix (Matrix.of g) ε hI' hε'⟩

/-! ### The `[4, 4, 4]_ℤ` quaternion example -/

/-- The explicit `[4, 4, 4]_ℤ` integer composition formula associated to
`Matrix.quaternionIntercalateMatrix` and `Matrix.quaternionIntercalateSign`. -/
theorem isIntComposition_quaternionIntercalate :
    IsIntComposition
      (intBilinOfFinMatrix Matrix.quaternionIntercalateMatrix Matrix.quaternionIntercalateSign) :=
  isIntComposition_intBilinOfFinMatrix Matrix.quaternionIntercalateMatrix
    Matrix.quaternionIntercalateSign Matrix.isIntercalate_quaternionIntercalateMatrix
    Matrix.isConsistentlySigned_quaternionIntercalateMatrix

/-- Explicit coordinate forms `z₁, z₂, z₃, z₄` of the `[4, 4, 4]_ℤ` quaternion formula. -/
theorem quaternionIntercalate_eval (x y : Fin 4 → ℤ) :
    let B := intBilinOfFinMatrix Matrix.quaternionIntercalateMatrix Matrix.quaternionIntercalateSign
    B x y 0 = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 ∧
    B x y 1 = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2 ∧
    B x y 2 = x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1 ∧
    B x y 3 = x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0 := by
  dsimp only
  simp only [intBilinOfFinMatrix_apply, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [Matrix.quaternionIntercalateSign_apply, Fin.ext_iff,
        Matrix.quaternionIntercalateMatrix_val]
      norm_num
      ring

end Intercalate

/-! ### Hurwitz–Radon function formula -/

section RadonHurwitz

/-- For `n = 2 ^ (4 * a + b) * n₀` with `Odd n₀` and `b < 4`, the Hurwitz–Radon function
`TauCeti.radonHurwitz n` equals `8 * a + 2 ^ b`. -/
theorem radonHurwitz_of_two_pow_mul_odd {a b n₀ : ℕ} (hb : b < 4) (hn₀ : Odd n₀) :
    TauCeti.radonHurwitz (2 ^ (4 * a + b) * n₀) = 8 * a + 2 ^ b := by
  have hodd : n₀ % 2 = 1 := Nat.odd_iff.mp hn₀
  rw [mul_comm, TauCeti.radonHurwitz_mul_odd hodd, TauCeti.radonHurwitz_two_pow,
    TauCeti.radonHurwitzOfVal_four_mul_add a hb]

end RadonHurwitz

end Papers.arxiv_2606_10391

end
