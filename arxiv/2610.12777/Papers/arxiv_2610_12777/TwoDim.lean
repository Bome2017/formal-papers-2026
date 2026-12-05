module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson Porto, Marcelo Veloso, "On the
   Isotropy Groups of Locally Finite Derivations of Laurent Polynomial Algebras",
   arXiv:2610.12777, https://arxiv.org/abs/2610.12777v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12777.Automorphisms
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Section 2: The Two-Dimensional Case

Formalization of Section 2 of Anderson Porto and Marcelo Veloso, *"On the Isotropy Groups of
Locally Finite Derivations of Laurent Polynomial Algebras"* (`arXiv:2610.12777`, 2026-10-08),
which classifies the isotropy group `Aut_{D_μ}(A_2)` of every nonzero locally finite derivation
`D_μ = μ_0 E_0 + μ_1 E_1` of the two-variable Laurent polynomial algebra
`A_2 = AddMonoidAlgebra k (Fin 2 → ℤ)` over a characteristic-zero field `k` under standard Lean
axioms:

1. **Isotropy equations in dimension two**: `laurentAut_finTwo_deriv_generators`,
   `laurentAut_finTwo_mem_isotropySubgroup_iff`,
   `laurentAut_finTwo_mem_isotropySubgroup_iff_vecMul`, `mem_isotropySubgroup_finTwo_iff`, and
   `mem_isotropySubgroup_finTwo_iff_vecMul` characterize commutation `ρ ∘ D_μ = D_μ ∘ ρ` via
   `(a - 1) μ_0 + c μ_1 = 0`, `b μ_0 + (d - 1) μ_1 = 0`, equivalently `μ^T M_ρ = μ^T`.
2. **`ℚ`-linearly independent weights**: `prop_independent_finTwo`,
   `prop_independent_finTwo_matrix`, and `prop_independent_finTwo_eq_laurentAut` prove that when
   `LinearIndependent ℚ μ`, the isotropy group consists precisely of the diagonal scalings
   `ρ(x_0) = s₁ x_0`, `ρ(x_1) = s₂ x_1` (`M_ρ = I_2`).
3. **`ℚ`-linearly dependent nonzero weights**:
   `exists_coprime_int_weights_of_not_linearIndependent` writes `μ = α (p, q)^T` with `α ∈ kˣ`
   and `Int.gcd p q = 1`, `vecMul_scaled_int_eq_iff` reduces `μ^T M = μ^T` to `(p, q) M = (p, q)`
   over `ℤ`, `dependentFinTwoMat` and `prop_dependent_finTwo` parametrize all commuting
   automorphisms by `u, v ∈ ℤ` with `q u - p v ∈ {0, -2}`, and `dependentDetOneFinTwoMat` and
   `rem_det_one_finTwo` identify the determinant-one subgroup via `u = p t`, `v = q t`.
4. **Full classification and concrete witnesses**: `thm_isotropy_LFD_finTwo_weight` and
   `thm_isotropy_LFD_finTwo` assemble the dichotomy for any nonzero locally finite derivation on
   `A_2`, followed by non-vacuity witnesses over `ℝ` (`μ = (1, √2)`) and `ℚ` (`μ = (2, 3)`).

## Main declarations

- `Papers.arxiv_2610_12777.laurentAut_finTwo_mem_isotropySubgroup_iff`,
  `Papers.arxiv_2610_12777.mem_isotropySubgroup_finTwo_iff`,
  `Papers.arxiv_2610_12777.mem_isotropySubgroup_finTwo_iff_vecMul`: scalar and matrix isotropy
  conditions in dimension two.
- `Papers.arxiv_2610_12777.prop_independent_finTwo`,
  `Papers.arxiv_2610_12777.prop_independent_finTwo_matrix`,
  `Papers.arxiv_2610_12777.prop_independent_finTwo_eq_laurentAut`: diagonal isotropy for
  `ℚ`-linearly independent weights.
- `Papers.arxiv_2610_12777.exists_coprime_int_weights_of_not_linearIndependent`,
  `Papers.arxiv_2610_12777.vecMul_scaled_int_eq_iff`,
  `Papers.arxiv_2610_12777.dependentFinTwoMat`,
  `Papers.arxiv_2610_12777.prop_dependent_finTwo`: primitive integer reduction and two-parameter
  classification in the `ℚ`-dependent case.
- `Papers.arxiv_2610_12777.dependentDetOneFinTwoMat`,
  `Papers.arxiv_2610_12777.rem_det_one_finTwo`: determinant-one one-parameter family `M_t`.
- `Papers.arxiv_2610_12777.thm_isotropy_LFD_finTwo_weight`,
  `Papers.arxiv_2610_12777.thm_isotropy_LFD_finTwo`: full two-dimensional classification
  theorem.

## Source correspondence

- `Iso-LFD-Laurent.tex` (`arXiv:2610.12777`), Section 2:
  - Proposition `\label{prop:isotropy-condition-A2}` (`lines 290–322`):
    `laurentAut_finTwo_deriv_generators`, `laurentAut_finTwo_mem_isotropySubgroup_iff`,
    `laurentAut_finTwo_mem_isotropySubgroup_iff_vecMul`, `mem_isotropySubgroup_finTwo_iff`,
    `mem_isotropySubgroup_finTwo_iff_vecMul`.
  - Subsection 2.1 & Proposition `\label{prop:independent-A2}` (`lines 324–340`):
    `prop_independent_finTwo_matrix`, `prop_independent_finTwo_eq_laurentAut`,
    `prop_independent_finTwo`.
  - Subsection 2.2 (`lines 342–351`): `exists_coprime_int_weights_of_not_linearIndependent`,
    `vecMul_scaled_int_eq_iff`.
  - Proposition `\label{prop:dependent-A2}` (`lines 353–392`):
    `int_linear_eq_zero_iff_exists_mul`, `dependentFinTwoMat`, `gl_finTwo_vecMul_int_eq_iff`,
    `prop_dependent_finTwo_matrix`, `prop_dependent_finTwo`.
  - Remark `\label{rem:det-one-A2}` (`lines 394–404`): `det_one_param_iff`,
    `dependentDetOneFinTwoMat`, `rem_det_one_finTwo_matrix`, `rem_det_one_finTwo`.
  - Theorem `\label{th:isotropy-LFD-A2}` (`lines 406–412`): `thm_isotropy_LFD_finTwo_weight`,
    `thm_isotropy_LFD_finTwo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12777

open AddMonoidAlgebra
open scoped Matrix

/-! ### 2.0 Isotropy condition in dimension two -/

section IsotropyCondition

variable {k : Type*} [Field k]

/-- Explicit action of `ρ ∘ D_μ` and `D_μ ∘ ρ` on the two coordinate generators `x_0, x_1` of
`A_2 = AddMonoidAlgebra k (Fin 2 → ℤ)`. -/
theorem laurentAut_finTwo_deriv_generators (μ : Fin 2 → k) (s₁ s₂ : kˣ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    let ρ := laurentAut ![s₁, s₂] (laurentAutFinTwoMat a b c d hdet)
    ρ (laurentWeightedEulerDeriv k μ (laurentX k 0)) = (μ 0 * (s₁ : k)) • single ![a, c] 1 ∧
      laurentWeightedEulerDeriv k μ (ρ (laurentX k 0)) =
        (((a : k) * μ 0 + (c : k) * μ 1) * (s₁ : k)) • single ![a, c] 1 ∧
      ρ (laurentWeightedEulerDeriv k μ (laurentX k 1)) = (μ 1 * (s₂ : k)) • single ![b, d] 1 ∧
      laurentWeightedEulerDeriv k μ (ρ (laurentX k 1)) =
        (((b : k) * μ 0 + (d : k) * μ 1) * (s₂ : k)) • single ![b, d] 1 := by
  intro ρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [laurentWeightedEulerDeriv_laurentX, map_smul]
    simp [ρ]
  · simp only [ρ, laurentAut_laurentX, laurentAutFinTwoMat_col_zero, Matrix.cons_val_zero,
      Derivation.map_smul, laurentWeightedEulerDeriv_single_one, Fin.sum_univ_two,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_smul]
    congr 1
    ring
  · rw [laurentWeightedEulerDeriv_laurentX, map_smul]
    simp [ρ]
  · simp only [ρ, laurentAut_laurentX, laurentAutFinTwoMat_col_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Derivation.map_smul, laurentWeightedEulerDeriv_single_one,
      Fin.sum_univ_two, Matrix.cons_val_zero, smul_smul]
    congr 1
    ring

/-- Coordinate expansion of the left-eigenvector equation `μ^T M = μ^T` for a `2 × 2` integer
matrix cast to a commutative ring `R`. -/
theorem vecMul_finTwo_eq_iff {R : Type*} [CommRing R] (μ : Fin 2 → R)
    (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix.vecMul μ (M.map Int.cast) = μ ↔
      ((M 0 0 - 1 : ℤ) : R) * μ 0 + (M 1 0 : R) * μ 1 = 0 ∧
        (M 0 1 : R) * μ 0 + ((M 1 1 - 1 : ℤ) : R) * μ 1 = 0 := by
  rw [funext_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply] at h0 h1
    push_cast
    exact ⟨by linear_combination h0, by linear_combination h1⟩
  · rintro ⟨h0, h1⟩ j
    push_cast at h0 h1
    fin_cases j <;>
      · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
          Fin.isValue, Fin.zero_eta, Fin.mk_one]
        first | linear_combination h0 | linear_combination h1

/-- Matrix form of the two-dimensional isotropy condition for an explicit unimodular automorphism
`laurentAut ![s₁, s₂] (laurentAutFinTwoMat a b c d hdet)`. -/
theorem laurentAut_finTwo_mem_isotropySubgroup_iff_vecMul (μ : Fin 2 → k) (s₁ s₂ : kˣ)
    (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    laurentAut ![s₁, s₂] (laurentAutFinTwoMat a b c d hdet) ∈
        (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      Matrix.vecMul μ ((laurentAutFinTwoMat a b c d hdet).val.map Int.cast) = μ :=
  laurentAut_mem_autIsotropySubgroup_iff_vecMul k ![s₁, s₂] (laurentAutFinTwoMat a b c d hdet) μ

/-- Scalar form of the two-dimensional isotropy condition for an explicit unimodular automorphism:
commutation with `D_μ` holds if and only if `(a - 1) μ_0 + c μ_1 = 0` and
`b μ_0 + (d - 1) μ_1 = 0`. -/
theorem laurentAut_finTwo_mem_isotropySubgroup_iff (μ : Fin 2 → k) (s₁ s₂ : kˣ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    laurentAut ![s₁, s₂] (laurentAutFinTwoMat a b c d hdet) ∈
        (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      ((a - 1 : ℤ) : k) * μ 0 + (c : k) * μ 1 = 0 ∧
        (b : k) * μ 0 + ((d - 1 : ℤ) : k) * μ 1 = 0 := by
  rw [laurentAut_finTwo_mem_isotropySubgroup_iff_vecMul, vecMul_finTwo_eq_iff]
  simp

/-- Matrix form of the two-dimensional isotropy condition for an arbitrary automorphism
`ρ ∈ Aut_k(A_2)`: `ρ` commutes with `D_μ` if and only if `μ^T M_ρ = μ^T`. -/
theorem mem_isotropySubgroup_finTwo_iff_vecMul (μ : Fin 2 → k)
    (ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      Matrix.vecMul μ ((laurentAutMatrixHom k (Fin 2) ρ).val.map Int.cast) = μ := by
  have hρ : ρ = laurentAut (laurentAutScale k (Fin 2) ρ) (laurentAutMatrixHom k (Fin 2) ρ) :=
    eq_laurentAut_scale_matrix k (Fin 2) ρ
  conv_lhs => rw [hρ]
  exact laurentAut_mem_autIsotropySubgroup_iff_vecMul k _ _ μ

/-- Scalar form of the two-dimensional isotropy condition for an arbitrary automorphism
`ρ ∈ Aut_k(A_2)` in terms of the entries of its exponent matrix `M_ρ`. -/
theorem mem_isotropySubgroup_finTwo_iff (μ : Fin 2 → k)
    (ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      (((laurentAutMatrixHom k (Fin 2) ρ).val 0 0 - 1 : ℤ) : k) * μ 0 +
          ((laurentAutMatrixHom k (Fin 2) ρ).val 1 0 : k) * μ 1 = 0 ∧
        ((laurentAutMatrixHom k (Fin 2) ρ).val 0 1 : k) * μ 0 +
          (((laurentAutMatrixHom k (Fin 2) ρ).val 1 1 - 1 : ℤ) : k) * μ 1 = 0 := by
  rw [mem_isotropySubgroup_finTwo_iff_vecMul, vecMul_finTwo_eq_iff]

end IsotropyCondition

/-! ### 2.1 The `ℚ`-linearly independent case -/

section LinearIndependentCase

variable {k : Type*} [Field k] [CharZero k]

private theorem int_linear_eq_zero_of_linearIndependent {μ : Fin 2 → k}
    (hμ : LinearIndependent ℚ μ) {r s : ℤ} (h : (r : k) * μ 0 + (s : k) * μ 1 = 0) :
    r = 0 ∧ s = 0 := by
  have hlin := Fintype.linearIndependent_iff.mp hμ ![(r : ℚ), (s : ℚ)]
  have hsum : ∑ i : Fin 2, (![(r : ℚ), (s : ℚ)] i) • μ i = 0 := by
    rw [Fin.sum_univ_two]
    simpa [Rat.smul_def] using h
  have h0 : (r : ℚ) = 0 := hlin hsum 0
  have h1 : (s : ℚ) = 0 := hlin hsum 1
  exact ⟨Int.cast_eq_zero.mp h0, Int.cast_eq_zero.mp h1⟩

/-- When `μ : Fin 2 → k` is `ℚ`-linearly independent, an automorphism `ρ ∈ Aut_k(A_2)` commutes
with `D_μ` if and only if its exponent matrix is the identity matrix. -/
theorem prop_independent_finTwo_matrix {μ : Fin 2 → k} (hμ : LinearIndependent ℚ μ)
    (ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      laurentAutMatrixHom k (Fin 2) ρ = 1 := by
  rw [mem_isotropySubgroup_finTwo_iff]
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨ha, hc⟩ := int_linear_eq_zero_of_linearIndependent hμ h0
    obtain ⟨hb, hd⟩ := int_linear_eq_zero_of_linearIndependent hμ h1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq, ↓reduceIte]
    · exact sub_eq_zero.mp ha
    · exact hb
    · exact hc
    · exact sub_eq_zero.mp hd
  · intro hM
    rw [hM]
    simp

/-- When `μ : Fin 2 → k` is `ℚ`-linearly independent, `ρ` commutes with `D_μ` if and only if
`ρ = laurentAut scale 1` for some scaling vector `scale : Fin 2 → kˣ`. -/
theorem prop_independent_finTwo_eq_laurentAut {μ : Fin 2 → k} (hμ : LinearIndependent ℚ μ)
    (ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      ∃ scale : Fin 2 → kˣ, ρ = laurentAut scale 1 := by
  rw [prop_independent_finTwo_matrix hμ]
  constructor
  · intro hM
    refine ⟨laurentAutScale k (Fin 2) ρ, ?_⟩
    conv_lhs => rw [eq_laurentAut_scale_matrix k (Fin 2) ρ, hM]
  · rintro ⟨scale, rfl⟩
    exact laurentAutMatrixHom_laurentAut k (Fin 2) scale 1

/-- When `μ_0, μ_1` are linearly independent over `ℚ`, the isotropy group of `D_μ` in `Aut_k(A_2)`
consists precisely of the diagonal scalings `ρ(x_0) = s₁ x_0`, `ρ(x_1) = s₂ x_1`. -/
theorem prop_independent_finTwo {μ : Fin 2 → k} (hμ : LinearIndependent ℚ μ)
    (ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      ∃ s₁ s₂ : kˣ,
        ρ (laurentX k 0) = (s₁ : k) • laurentX k 0 ∧
          ρ (laurentX k 1) = (s₂ : k) • laurentX k 1 := by
  rw [prop_independent_finTwo_eq_laurentAut hμ]
  constructor
  · rintro ⟨scale, rfl⟩
    refine ⟨scale 0, scale 1, ?_, ?_⟩
    · rw [laurentAut_laurentX, laurentX_def]
      congr 2; ext i; fin_cases i <;> simp
    · rw [laurentAut_laurentX, laurentX_def]
      congr 2; ext i; fin_cases i <;> simp
  · rintro ⟨s₁, s₂, h0, h1⟩
    refine ⟨![s₁, s₂], (laurentAut_eq_iff_on_laurentX k 2 ρ ![s₁, s₂] 1).mpr fun i ↦ ?_⟩
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
      rw [h0, laurentX_def]
      congr 2; ext j; fin_cases j <;> simp
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [h1, laurentX_def]
      congr 2; ext j; fin_cases j <;> simp

end LinearIndependentCase

/-! ### 2.2 The `ℚ`-linearly dependent case -/

section LinearDependentCase

/-- A nonzero `ℚ`-linearly dependent weight vector `μ : Fin 2 → k` over a characteristic-zero
field can be written as `μ = α (p, q)^T` with `α ∈ kˣ` and coprime integers `p, q : ℤ`. -/
theorem exists_coprime_int_weights_of_not_linearIndependent {k : Type*} [Field k] [CharZero k]
    {μ : Fin 2 → k} (hμ : μ ≠ 0) (hdep : ¬ LinearIndependent ℚ μ) :
    ∃ (α : kˣ) (p q : ℤ),
      Int.gcd p q = 1 ∧ μ 0 = (α : k) * (p : k) ∧ μ 1 = (α : k) * (q : k) := by
  by_cases hμ0 : μ 0 = 0
  · have hμ1 : μ 1 ≠ 0 := by
      intro h1
      apply hμ
      ext i
      fin_cases i
      · exact hμ0
      · exact h1
    refine ⟨Units.mk0 (μ 1) hμ1, 0, 1, rfl, ?_, ?_⟩
    · simp [hμ0]
    · simp
  · rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨g, hsum, i₀, hi₀⟩ := hdep
    rw [Fin.sum_univ_two] at hsum
    have hsum' : (g 0 : k) * μ 0 + (g 1 : k) * μ 1 = 0 := by
      simpa [Rat.smul_def] using hsum
    have hg1 : g 1 ≠ 0 := by
      intro hg1_zero
      rw [hg1_zero, Rat.cast_zero, zero_mul, add_zero] at hsum'
      have hg0_k : (g 0 : k) = 0 := (mul_eq_zero.mp hsum').resolve_right hμ0
      have hg0 : g 0 = 0 := Rat.cast_eq_zero.mp hg0_k
      fin_cases i₀
      · exact hi₀ hg0
      · exact hi₀ hg1_zero
    have hg1_k : (g 1 : k) ≠ 0 := by
      intro h
      exact hg1 (Rat.cast_eq_zero.mp h)
    set r : ℚ := -g 0 / g 1
    have hμ1 : μ 1 = (r : k) * μ 0 := by
      have hr : (r : k) = -(g 0 : k) / (g 1 : k) := by simp [r]
      rw [hr]
      field_simp [hg1_k]
      linear_combination hsum'
    have hden_ne : (r.den : k) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hα_ne : μ 0 / (r.den : k) ≠ 0 := div_ne_zero hμ0 hden_ne
    refine ⟨Units.mk0 (μ 0 / (r.den : k)) hα_ne, (r.den : ℤ), r.num, ?_, ?_, ?_⟩
    · rw [Int.gcd, Int.natAbs_natCast]
      exact r.reduced.symm.gcd_eq_one
    · simp only [Units.val_mk0, Int.cast_natCast]
      exact (div_mul_cancel₀ (μ 0) hden_ne).symm
    · simp only [Units.val_mk0]
      rw [hμ1, Rat.cast_def]
      ring

/-- Over a characteristic-zero field, if `μ = α (p, q)^T` with `α ∈ kˣ` and `p, q ∈ ℤ`, then the
left-eigenvector equation `μ^T M = μ^T` over `k` is equivalent to `(p, q) M = (p, q)` over `ℤ`. -/
theorem vecMul_scaled_int_eq_iff {k : Type*} [Field k] [CharZero k] {μ : Fin 2 → k} {α : kˣ}
    {p q : ℤ} (hμ0 : μ 0 = (α : k) * (p : k)) (hμ1 : μ 1 = (α : k) * (q : k))
    (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix.vecMul μ (M.map Int.cast) = μ ↔ Matrix.vecMul ![p, q] M = ![p, q] := by
  have hα : (α : k) ≠ 0 := α.ne_zero
  rw [funext_iff, funext_iff]
  constructor
  · intro h j
    have hj := h j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hj ⊢
    fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero] at hj ⊢
      rw [hμ0, hμ1] at hj
      have hcast : ((p * M 0 0 + q * M 1 0 : ℤ) : k) = (p : k) := by
        apply mul_left_cancel₀ hα
        push_cast
        linear_combination hj
      exact Int.cast_injective hcast
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hj ⊢
      rw [hμ0, hμ1] at hj
      have hcast : ((p * M 0 1 + q * M 1 1 : ℤ) : k) = (q : k) := by
        apply mul_left_cancel₀ hα
        push_cast
        linear_combination hj
      exact Int.cast_injective hcast
  · intro h j
    have hj := h j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hj ⊢
    fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero] at hj ⊢
      rw [hμ0, hμ1]
      have hcast : ((p * M 0 0 + q * M 1 0 : ℤ) : k) = (p : k) := by exact_mod_cast hj
      push_cast at hcast
      linear_combination (α : k) * hcast
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hj ⊢
      rw [hμ0, hμ1]
      have hcast : ((p * M 0 1 + q * M 1 1 : ℤ) : k) = (q : k) := by exact_mod_cast hj
      push_cast at hcast
      linear_combination (α : k) * hcast

/-- When `Int.gcd p q = 1`, the kernel of `(h, k) ↦ p * h + q * k` on `ℤ²` is generated by
`(q, -p)`. -/
theorem int_linear_eq_zero_iff_exists_mul {p q : ℤ} (hgcd : Int.gcd p q = 1) (h k : ℤ) :
    p * h + q * k = 0 ↔ ∃ t : ℤ, h = q * t ∧ k = -p * t := by
  constructor
  · intro h0
    obtain ⟨x, y, hbez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    refine ⟨y * h - x * k, ?_, ?_⟩
    · linear_combination -h * hbez + x * h0
    · linear_combination -k * hbez + y * h0
  · rintro ⟨t, rfl, rfl⟩
    ring

/-- The two-parameter unimodular `2 × 2` integer matrix
`[[1 + q u, q v], [-p u, 1 - p v]]` associated with primitive weights `(p, q)` and parameters
`u, v : ℤ` satisfying `q * u - p * v ∈ {0, -2}`. -/
def dependentFinTwoMat (p q u v : ℤ) (h : q * u - p * v = 0 ∨ q * u - p * v = -2) :
    Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  laurentAutFinTwoMat (1 + q * u) (q * v) (-p * u) (1 - p * v) (by
    rcases h with h | h
    · left; linear_combination h
    · right; linear_combination h)

/-- Entrywise definitional formula for `dependentFinTwoMat`. -/
theorem dependentFinTwoMat_def (p q u v : ℤ)
    (h : q * u - p * v = 0 ∨ q * u - p * v = -2) (i j : Fin 2) :
    (dependentFinTwoMat p q u v h).val i j =
      if i = 0 then (if j = 0 then 1 + q * u else q * v)
      else (if j = 0 then -p * u else 1 - p * v) :=
  laurentAutFinTwoMat_def _ _ _ _ _ i j

@[simp, grind =]
theorem dependentFinTwoMat_apply_zero_zero (p q u v : ℤ)
    (h : q * u - p * v = 0 ∨ q * u - p * v = -2) :
    (dependentFinTwoMat p q u v h).val 0 0 = 1 + q * u :=
  laurentAutFinTwoMat_apply_zero_zero _ _ _ _ _

@[simp, grind =]
theorem dependentFinTwoMat_apply_zero_one (p q u v : ℤ)
    (h : q * u - p * v = 0 ∨ q * u - p * v = -2) :
    (dependentFinTwoMat p q u v h).val 0 1 = q * v :=
  laurentAutFinTwoMat_apply_zero_one _ _ _ _ _

@[simp, grind =]
theorem dependentFinTwoMat_apply_one_zero (p q u v : ℤ)
    (h : q * u - p * v = 0 ∨ q * u - p * v = -2) :
    (dependentFinTwoMat p q u v h).val 1 0 = -p * u :=
  laurentAutFinTwoMat_apply_one_zero _ _ _ _ _

@[simp, grind =]
theorem dependentFinTwoMat_apply_one_one (p q u v : ℤ)
    (h : q * u - p * v = 0 ∨ q * u - p * v = -2) :
    (dependentFinTwoMat p q u v h).val 1 1 = 1 - p * v :=
  laurentAutFinTwoMat_apply_one_one _ _ _ _ _

@[simp, grind =]
theorem dependentFinTwoMat_col_zero (p q u v : ℤ)
    (h : q * u - p * v = 0 ∨ q * u - p * v = -2) :
    (dependentFinTwoMat p q u v h).val.col 0 = ![1 + q * u, -p * u] :=
  laurentAutFinTwoMat_col_zero _ _ _ _ _

@[simp, grind =]
theorem dependentFinTwoMat_col_one (p q u v : ℤ)
    (h : q * u - p * v = 0 ∨ q * u - p * v = -2) :
    (dependentFinTwoMat p q u v h).val.col 1 = ![q * v, 1 - p * v] :=
  laurentAutFinTwoMat_col_one _ _ _ _ _

/-- Determinant formula `det (dependentFinTwoMat p q u v h) = 1 + q * u - p * v`. -/
theorem det_dependentFinTwoMat (p q u v : ℤ)
    (h : q * u - p * v = 0 ∨ q * u - p * v = -2) :
    (dependentFinTwoMat p q u v h).val.det = 1 + q * u - p * v := by
  rw [Matrix.det_fin_two]
  simp only [dependentFinTwoMat_apply_zero_zero, dependentFinTwoMat_apply_one_one,
    dependentFinTwoMat_apply_zero_one, dependentFinTwoMat_apply_one_zero]
  ring

/-- Every matrix `dependentFinTwoMat p q u v h` fixes the row vector `(p, q)` on the right. -/
theorem vecMul_dependentFinTwoMat (p q u v : ℤ)
    (h : q * u - p * v = 0 ∨ q * u - p * v = -2) :
    Matrix.vecMul ![p, q] (dependentFinTwoMat p q u v h).val = ![p, q] := by
  ext j
  fin_cases j <;>
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        dependentFinTwoMat_apply_zero_zero, dependentFinTwoMat_apply_zero_one,
        dependentFinTwoMat_apply_one_zero, dependentFinTwoMat_apply_one_one]
      ring

/-- For coprime integers `p, q`, a unimodular matrix `M ∈ GL (Fin 2) ℤ` satisfies
`(p, q) M = (p, q)` if and only if `M = dependentFinTwoMat p q u v h` for some `u, v ∈ ℤ` with
`q * u - p * v ∈ {0, -2}`. -/
theorem gl_finTwo_vecMul_int_eq_iff {p q : ℤ} (hgcd : Int.gcd p q = 1)
    (M : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    Matrix.vecMul ![p, q] M.val = ![p, q] ↔
      ∃ (u v : ℤ) (h : q * u - p * v = 0 ∨ q * u - p * v = -2),
        M = dependentFinTwoMat p q u v h := by
  constructor
  · intro hvec
    have hcol0 : p * (M.val 0 0 - 1) + q * M.val 1 0 = 0 := by
      have h0 := congrFun hvec 0
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
      linear_combination h0
    have hcol1 : p * M.val 0 1 + q * (M.val 1 1 - 1) = 0 := by
      have h1 := congrFun hvec 1
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      linear_combination h1
    obtain ⟨u, hu0, hu1⟩ := (int_linear_eq_zero_iff_exists_mul hgcd _ _).mp hcol0
    obtain ⟨v, hv0, hv1⟩ := (int_linear_eq_zero_iff_exists_mul hgcd _ _).mp hcol1
    have h00 : M.val 0 0 = 1 + q * u := by linear_combination hu0
    have h10 : M.val 1 0 = -p * u := hu1
    have h01 : M.val 0 1 = q * v := hv0
    have h11 : M.val 1 1 = 1 - p * v := by linear_combination hv1
    have hdet_pm : M.val.det = 1 ∨ M.val.det = -1 :=
      Int.isUnit_iff.mp (Matrix.GeneralLinearGroup.det M).isUnit
    have hdet_eq : M.val.det = 1 + q * u - p * v := by
      rw [Matrix.det_fin_two, h00, h01, h10, h11]
      ring
    have huv : q * u - p * v = 0 ∨ q * u - p * v = -2 := by
      rw [hdet_eq] at hdet_pm
      rcases hdet_pm with h | h
      · left; linear_combination h
      · right; linear_combination h
    refine ⟨u, v, huv, Matrix.GeneralLinearGroup.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · rintro ⟨u, v, h, rfl⟩
    exact vecMul_dependentFinTwoMat p q u v h

/-- Matrix characterization in the `ℚ`-linearly dependent case: when `μ = α (p, q)^T` with
`Int.gcd p q = 1`, `ρ` commutes with `D_μ` if and only if its exponent matrix has the form
`dependentFinTwoMat p q u v h`. -/
theorem prop_dependent_finTwo_matrix {k : Type*} [Field k] [CharZero k]
    {μ : Fin 2 → k} {α : kˣ} {p q : ℤ} (hgcd : Int.gcd p q = 1)
    (hμ0 : μ 0 = (α : k) * (p : k)) (hμ1 : μ 1 = (α : k) * (q : k))
    (ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      ∃ (u v : ℤ) (h : q * u - p * v = 0 ∨ q * u - p * v = -2),
        laurentAutMatrixHom k (Fin 2) ρ = dependentFinTwoMat p q u v h := by
  rw [mem_isotropySubgroup_finTwo_iff_vecMul, vecMul_scaled_int_eq_iff hμ0 hμ1,
    gl_finTwo_vecMul_int_eq_iff hgcd]

/-- Explicit automorphism classification in the `ℚ`-linearly dependent case: when `μ = α (p, q)^T`
with `α ∈ kˣ` and `Int.gcd p q = 1`, the automorphisms commuting with `D_μ` are precisely
`ρ(x_0) = s₁ x_0^{1 + q u} x_1^{-p u}`, `ρ(x_1) = s₂ x_0^{q v} x_1^{1 - p v}` with
`s₁, s₂ ∈ kˣ` and `q * u - p * v ∈ {0, -2}`. -/
theorem prop_dependent_finTwo {k : Type*} [Field k] [CharZero k]
    {μ : Fin 2 → k} {α : kˣ} {p q : ℤ} (hgcd : Int.gcd p q = 1)
    (hμ0 : μ 0 = (α : k) * (p : k)) (hμ1 : μ 1 = (α : k) * (q : k))
    (ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ)) :
    ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
      ∃ (s₁ s₂ : kˣ) (u v : ℤ),
        (q * u - p * v = 0 ∨ q * u - p * v = -2) ∧
          ρ (laurentX k 0) = (s₁ : k) • single ![1 + q * u, -p * u] 1 ∧
          ρ (laurentX k 1) = (s₂ : k) • single ![q * v, 1 - p * v] 1 := by
  rw [prop_dependent_finTwo_matrix hgcd hμ0 hμ1]
  constructor
  · rintro ⟨u, v, huv, hM⟩
    let scale := laurentAutScale k (Fin 2) ρ
    have hρ : ρ = laurentAut scale (dependentFinTwoMat p q u v huv) := by
      conv_lhs => rw [eq_laurentAut_scale_matrix k (Fin 2) ρ, hM]
    refine ⟨scale 0, scale 1, u, v, huv, ?_, ?_⟩
    · rw [hρ]; simp
    · rw [hρ]; simp
  · rintro ⟨s₁, s₂, u, v, huv, h0, h1⟩
    have hρ : ρ = laurentAut ![s₁, s₂] (dependentFinTwoMat p q u v huv) := by
      rw [laurentAut_eq_iff_on_laurentX]
      intro i; fin_cases i
      · simpa using h0
      · simpa using h1
    refine ⟨u, v, huv, ?_⟩
    rw [hρ, laurentAutMatrixHom_laurentAut]

/-- When `Int.gcd p q = 1`, the determinant-one condition `q * u - p * v = 0` holds if and only
if `(u, v) = (p * t, q * t)` for some integer `t`. -/
theorem det_one_param_iff {p q : ℤ} (hgcd : Int.gcd p q = 1) (u v : ℤ) :
    q * u - p * v = 0 ↔ ∃ t : ℤ, u = p * t ∧ v = q * t := by
  constructor
  · intro h0
    obtain ⟨x, y, hbez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    refine ⟨x * u + y * v, ?_, ?_⟩
    · linear_combination -u * hbez + y * h0
    · linear_combination -v * hbez - x * h0
  · rintro ⟨t, rfl, rfl⟩
    ring

/-- The one-parameter determinant-one unimodular matrix
`M_t = [[1 + p * q * t, q^2 * t], [-p^2 * t, 1 - p * q * t]]` associated with `(p, q)` and
`t : ℤ`. -/
def dependentDetOneFinTwoMat (p q t : ℤ) : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  laurentAutFinTwoMat (1 + p * q * t) (q ^ 2 * t) (-p ^ 2 * t) (1 - p * q * t) (Or.inl (by ring))

/-- Entrywise definitional formula for `dependentDetOneFinTwoMat`. -/
theorem dependentDetOneFinTwoMat_def (p q t : ℤ) (i j : Fin 2) :
    (dependentDetOneFinTwoMat p q t).val i j =
      if i = 0 then (if j = 0 then 1 + p * q * t else q ^ 2 * t)
      else (if j = 0 then -p ^ 2 * t else 1 - p * q * t) :=
  laurentAutFinTwoMat_def _ _ _ _ _ i j

/-- `dependentDetOneFinTwoMat p q t` is the specialization `u = p * t`, `v = q * t` of
`dependentFinTwoMat`. -/
theorem dependentDetOneFinTwoMat_eq_dependentFinTwoMat (p q t : ℤ) :
    dependentDetOneFinTwoMat p q t =
      dependentFinTwoMat p q (p * t) (q * t) (Or.inl (by ring)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    · simp only [dependentDetOneFinTwoMat_def, dependentFinTwoMat_def, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      ring

@[simp, grind =]
theorem dependentDetOneFinTwoMat_apply_zero_zero (p q t : ℤ) :
    (dependentDetOneFinTwoMat p q t).val 0 0 = 1 + p * q * t :=
  laurentAutFinTwoMat_apply_zero_zero _ _ _ _ _

@[simp, grind =]
theorem dependentDetOneFinTwoMat_apply_zero_one (p q t : ℤ) :
    (dependentDetOneFinTwoMat p q t).val 0 1 = q ^ 2 * t :=
  laurentAutFinTwoMat_apply_zero_one _ _ _ _ _

@[simp, grind =]
theorem dependentDetOneFinTwoMat_apply_one_zero (p q t : ℤ) :
    (dependentDetOneFinTwoMat p q t).val 1 0 = -p ^ 2 * t :=
  laurentAutFinTwoMat_apply_one_zero _ _ _ _ _

@[simp, grind =]
theorem dependentDetOneFinTwoMat_apply_one_one (p q t : ℤ) :
    (dependentDetOneFinTwoMat p q t).val 1 1 = 1 - p * q * t :=
  laurentAutFinTwoMat_apply_one_one _ _ _ _ _

@[simp, grind =]
theorem dependentDetOneFinTwoMat_col_zero (p q t : ℤ) :
    (dependentDetOneFinTwoMat p q t).val.col 0 = ![1 + p * q * t, -p ^ 2 * t] :=
  laurentAutFinTwoMat_col_zero _ _ _ _ _

@[simp, grind =]
theorem dependentDetOneFinTwoMat_col_one (p q t : ℤ) :
    (dependentDetOneFinTwoMat p q t).val.col 1 = ![q ^ 2 * t, 1 - p * q * t] :=
  laurentAutFinTwoMat_col_one _ _ _ _ _

/-- Every matrix `dependentDetOneFinTwoMat p q t` has determinant `1`. -/
theorem det_dependentDetOneFinTwoMat (p q t : ℤ) :
    (dependentDetOneFinTwoMat p q t).val.det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [dependentDetOneFinTwoMat_apply_zero_zero, dependentDetOneFinTwoMat_apply_one_one,
    dependentDetOneFinTwoMat_apply_zero_one, dependentDetOneFinTwoMat_apply_one_zero]
  ring

/-- Matrix characterization of the determinant-one commuting automorphisms in the `ℚ`-dependent
case: they are precisely those with exponent matrix `dependentDetOneFinTwoMat p q t` for some
`t : ℤ`. -/
theorem rem_det_one_finTwo_matrix {k : Type*} [Field k] [CharZero k]
    {μ : Fin 2 → k} {α : kˣ} {p q : ℤ} (hgcd : Int.gcd p q = 1)
    (hμ0 : μ 0 = (α : k) * (p : k)) (hμ1 : μ 1 = (α : k) * (q : k))
    (ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ)) :
    (ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ∧
        (laurentAutMatrixHom k (Fin 2) ρ).val.det = 1) ↔
      ∃ t : ℤ, laurentAutMatrixHom k (Fin 2) ρ = dependentDetOneFinTwoMat p q t := by
  rw [prop_dependent_finTwo_matrix hgcd hμ0 hμ1]
  constructor
  · rintro ⟨⟨u, v, huv, hM⟩, hdet⟩
    rw [hM, det_dependentFinTwoMat] at hdet
    have hqu : q * u - p * v = 0 := by linear_combination hdet
    obtain ⟨t, rfl, rfl⟩ := (det_one_param_iff hgcd u v).mp hqu
    refine ⟨t, ?_⟩
    rw [hM, dependentDetOneFinTwoMat_eq_dependentFinTwoMat]
  · rintro ⟨t, hM⟩
    refine ⟨⟨p * t, q * t, Or.inl (by ring), ?_⟩, ?_⟩
    · rw [hM, dependentDetOneFinTwoMat_eq_dependentFinTwoMat]
    · rw [hM, det_dependentDetOneFinTwoMat]

/-- Explicit characterization of the determinant-one commuting automorphisms in the `ℚ`-dependent
case: `ρ(x_0) = s₁ x_0^{1 + p q t} x_1^{-p^2 t}` and `ρ(x_1) = s₂ x_0^{q^2 t} x_1^{1 - p q t}`. -/
theorem rem_det_one_finTwo {k : Type*} [Field k] [CharZero k]
    {μ : Fin 2 → k} {α : kˣ} {p q : ℤ} (hgcd : Int.gcd p q = 1)
    (hμ0 : μ 0 = (α : k) * (p : k)) (hμ1 : μ 1 = (α : k) * (q : k))
    (ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ)) :
    (ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ∧
        (laurentAutMatrixHom k (Fin 2) ρ).val.det = 1) ↔
      ∃ (s₁ s₂ : kˣ) (t : ℤ),
        ρ (laurentX k 0) = (s₁ : k) • single ![1 + p * q * t, -p ^ 2 * t] 1 ∧
          ρ (laurentX k 1) = (s₂ : k) • single ![q ^ 2 * t, 1 - p * q * t] 1 := by
  rw [rem_det_one_finTwo_matrix hgcd hμ0 hμ1]
  constructor
  · rintro ⟨t, hM⟩
    let scale := laurentAutScale k (Fin 2) ρ
    have hρ : ρ = laurentAut scale (dependentDetOneFinTwoMat p q t) := by
      conv_lhs => rw [eq_laurentAut_scale_matrix k (Fin 2) ρ, hM]
    refine ⟨scale 0, scale 1, t, ?_, ?_⟩
    · rw [hρ]; simp
    · rw [hρ]; simp
  · rintro ⟨s₁, s₂, t, h0, h1⟩
    have hρ : ρ = laurentAut ![s₁, s₂] (dependentDetOneFinTwoMat p q t) := by
      rw [laurentAut_eq_iff_on_laurentX]
      intro i; fin_cases i
      · simpa using h0
      · simpa using h1
    exact ⟨t, by rw [hρ, laurentAutMatrixHom_laurentAut]⟩

end LinearDependentCase

/-! ### 2.3 Full classification theorem in dimension two -/

section Classification

variable {k : Type*} [Field k] [CharZero k]

/-- Classification of the isotropy group of any nonzero weighted Euler derivation `D_μ ≠ 0` on
`A_2 = AddMonoidAlgebra k (Fin 2 → ℤ)`: if `μ_0, μ_1` are `ℚ`-linearly independent then only
diagonal scalings commute with `D_μ`; otherwise `μ = α (p, q)^T` with `Int.gcd p q = 1` and the
commuting automorphisms are parametrized by `q * u - p * v ∈ {0, -2}`. -/
theorem thm_isotropy_LFD_finTwo_weight (μ : Fin 2 → k)
    (hD : laurentWeightedEulerDeriv k μ ≠ 0) :
    (LinearIndependent ℚ μ →
      ∀ ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ),
        ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
          ∃ s₁ s₂ : kˣ,
            ρ (laurentX k 0) = (s₁ : k) • laurentX k 0 ∧
              ρ (laurentX k 1) = (s₂ : k) • laurentX k 1) ∧
    (¬ LinearIndependent ℚ μ →
      ∃ (α : kˣ) (p q : ℤ),
        Int.gcd p q = 1 ∧ μ 0 = (α : k) * (p : k) ∧ μ 1 = (α : k) * (q : k) ∧
          ∀ ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ),
            ρ ∈ (laurentWeightedEulerDeriv k μ).autIsotropySubgroup ↔
              ∃ (s₁ s₂ : kˣ) (u v : ℤ),
                (q * u - p * v = 0 ∨ q * u - p * v = -2) ∧
                  ρ (laurentX k 0) = (s₁ : k) • single ![1 + q * u, -p * u] 1 ∧
                  ρ (laurentX k 1) = (s₂ : k) • single ![q * v, 1 - p * v] 1) := by
  refine ⟨fun hlin ρ ↦ prop_independent_finTwo hlin ρ, fun hdep ↦ ?_⟩
  have hμ : μ ≠ 0 := mt (laurentWeightedEulerDeriv_eq_zero_iff k).mpr hD
  obtain ⟨α, p, q, hgcd, hμ0, hμ1⟩ :=
    exists_coprime_int_weights_of_not_linearIndependent hμ hdep
  exact ⟨α, p, q, hgcd, hμ0, hμ1, fun ρ ↦ prop_dependent_finTwo hgcd hμ0 hμ1 ρ⟩

/-- Full classification of the isotropy group of any nonzero locally finite derivation `D` of
`A_2 = AddMonoidAlgebra k (Fin 2 → ℤ)` over a characteristic-zero field `k`. -/
theorem thm_isotropy_LFD_finTwo
    (D : Derivation k (AddMonoidAlgebra k (Fin 2 → ℤ)) (AddMonoidAlgebra k (Fin 2 → ℤ)))
    (hD_lf : D.IsLocallyFiniteDeriv) (hD_ne : D ≠ 0) :
    ∃ μ : Fin 2 → k,
      D = laurentWeightedEulerDeriv k μ ∧ μ ≠ 0 ∧
      ((LinearIndependent ℚ μ →
        ∀ ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ),
          ρ ∈ D.autIsotropySubgroup ↔
            ∃ s₁ s₂ : kˣ,
              ρ (laurentX k 0) = (s₁ : k) • laurentX k 0 ∧
                ρ (laurentX k 1) = (s₂ : k) • laurentX k 1) ∧
      (¬ LinearIndependent ℚ μ →
        ∃ (α : kˣ) (p q : ℤ),
          Int.gcd p q = 1 ∧ μ 0 = (α : k) * (p : k) ∧ μ 1 = (α : k) * (q : k) ∧
            ∀ ρ : AddMonoidAlgebra k (Fin 2 → ℤ) ≃ₐ[k] AddMonoidAlgebra k (Fin 2 → ℤ),
              ρ ∈ D.autIsotropySubgroup ↔
                ∃ (s₁ s₂ : kˣ) (u v : ℤ),
                  (q * u - p * v = 0 ∨ q * u - p * v = -2) ∧
                    ρ (laurentX k 0) = (s₁ : k) • single ![1 + q * u, -p * u] 1 ∧
                    ρ (laurentX k 1) = (s₂ : k) • single ![q * v, 1 - p * v] 1)) := by
  obtain ⟨μ, rfl⟩ := (thm_locallyFinite_laurentDeriv D).mp hD_lf
  have hμ : μ ≠ 0 := mt (laurentWeightedEulerDeriv_eq_zero_iff k).mpr hD_ne
  exact ⟨μ, rfl, hμ, thm_isotropy_LFD_finTwo_weight μ hD_ne⟩

end Classification

/-! ### 2.4 Concrete domain witnesses -/

section Witnesses

/-- Over `ℝ`, the weight vector `(1, √2)` is `ℚ`-linearly independent, so the isotropy group of
`D_{(1, √2)}` consists solely of diagonal scalings (including nontrivial diagonal scalings and
excluding the unimodular shear `[[1, 1], [0, 1]]`). -/
theorem witness_independent_one_sqrt_two_real :
    let μ : Fin 2 → ℝ := ![1, Real.sqrt 2]
    let shear := laurentAutFinTwoMat 1 1 0 1 (Or.inl rfl)
    LinearIndependent ℚ μ ∧
      (∀ ρ : AddMonoidAlgebra ℝ (Fin 2 → ℤ) ≃ₐ[ℝ] AddMonoidAlgebra ℝ (Fin 2 → ℤ),
        ρ ∈ (laurentWeightedEulerDeriv ℝ μ).autIsotropySubgroup ↔
          ∃ s₁ s₂ : ℝˣ,
            ρ (laurentX ℝ 0) = (s₁ : ℝ) • laurentX ℝ 0 ∧
              ρ (laurentX ℝ 1) = (s₂ : ℝ) • laurentX ℝ 1) ∧
      laurentAut (R := ℝ) ![Units.mk0 2 two_ne_zero, 1] 1 ∈
        (laurentWeightedEulerDeriv ℝ μ).autIsotropySubgroup ∧
      laurentAut (R := ℝ) 1 shear ∉ (laurentWeightedEulerDeriv ℝ μ).autIsotropySubgroup := by
  intro μ shear
  have hlin : LinearIndependent ℚ μ := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    rw [Fin.sum_univ_two] at hsum
    have hsum' : (g 0 : ℝ) + (g 1 : ℝ) * Real.sqrt 2 = 0 := by
      simpa [μ, Rat.smul_def] using hsum
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1r : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
      have hsqrt : Real.sqrt 2 = ((-g 0 / g 1 : ℚ) : ℝ) := by
        push_cast
        field_simp [h1r]
        linear_combination hsum'
      exact irrational_sqrt_two ⟨-g 0 / g 1, hsqrt.symm⟩
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum'
      exact Rat.cast_eq_zero.mp hsum'
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  refine ⟨hlin, fun ρ ↦ prop_independent_finTwo hlin ρ, ?_, ?_⟩
  · rw [prop_independent_finTwo_eq_laurentAut hlin]
    exact ⟨![Units.mk0 2 two_ne_zero, 1], rfl⟩
  · rw [prop_independent_finTwo_matrix hlin, laurentAutMatrixHom_laurentAut]
    intro h
    have h01 : shear.val 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
      rw [h]
      rfl
    simp [shear] at h01

/-- Over `ℚ`, the weight vector `(2, 3)` is `ℚ`-linearly dependent (`α = 1`, `p = 2`, `q = 3`),
and `D_{(2, 3)}` admits both a non-diagonal determinant-one commuting automorphism
(`t = 1`, matrix `[[7, 9], [-4, -5]]`) and a determinant-minus-one commuting automorphism
(`u = 0, v = 1`, matrix `[[1, 3], [0, -1]]`). -/
theorem witness_dependent_two_three_rat :
    let μ : Fin 2 → ℚ := ![2, 3]
    let M₁ := dependentDetOneFinTwoMat 2 3 1
    let M₂ := dependentFinTwoMat 2 3 0 1 (Or.inr rfl)
    let ρ₁ := laurentAut (R := ℚ) 1 M₁
    let ρ₂ := laurentAut (R := ℚ) 1 M₂
    ¬ LinearIndependent ℚ μ ∧
      ρ₁ ∈ (laurentWeightedEulerDeriv ℚ μ).autIsotropySubgroup ∧
      (laurentAutMatrixHom ℚ (Fin 2) ρ₁).val.det = 1 ∧
      ρ₁ (laurentX ℚ 0) = single ![7, -4] 1 ∧
      ρ₁ (laurentX ℚ 1) = single ![9, -5] 1 ∧
      ρ₂ ∈ (laurentWeightedEulerDeriv ℚ μ).autIsotropySubgroup ∧
      (laurentAutMatrixHom ℚ (Fin 2) ρ₂).val.det = -1 ∧
      ρ₂ (laurentX ℚ 0) = single ![1, 0] 1 ∧
      ρ₂ (laurentX ℚ 1) = single ![3, -1] 1 := by
  intro μ M₁ M₂ ρ₁ ρ₂
  have hgcd : Int.gcd 2 3 = 1 := rfl
  have hμ0 : μ 0 = ((1 : ℚˣ) : ℚ) * ((2 : ℤ) : ℚ) := by norm_num [μ]
  have hμ1 : μ 1 = ((1 : ℚˣ) : ℚ) * ((3 : ℤ) : ℚ) := by norm_num [μ]
  have hdep : ¬ LinearIndependent ℚ μ := by
    intro hlin
    have h0 := Fintype.linearIndependent_iff.mp hlin ![(3 : ℚ), -2]
    have hsum : ∑ i : Fin 2, (![(3 : ℚ), -2] i) • μ i = 0 := by
      rw [Fin.sum_univ_two]
      norm_num [μ]
    have h3 : (3 : ℚ) = 0 := h0 hsum 0
    norm_num at h3
  have hρ₁_mem : ρ₁ ∈ (laurentWeightedEulerDeriv ℚ μ).autIsotropySubgroup ∧
      (laurentAutMatrixHom ℚ (Fin 2) ρ₁).val.det = 1 :=
    (rem_det_one_finTwo_matrix hgcd hμ0 hμ1 ρ₁).mpr
      ⟨1, laurentAutMatrixHom_laurentAut ℚ (Fin 2) 1 M₁⟩
  have hρ₂_mem : ρ₂ ∈ (laurentWeightedEulerDeriv ℚ μ).autIsotropySubgroup :=
    (prop_dependent_finTwo_matrix hgcd hμ0 hμ1 ρ₂).mpr
      ⟨0, 1, Or.inr rfl, laurentAutMatrixHom_laurentAut ℚ (Fin 2) 1 M₂⟩
  refine ⟨hdep, hρ₁_mem.1, hρ₁_mem.2, ?_, ?_, hρ₂_mem, ?_, ?_, ?_⟩
  · simp [ρ₁, M₁]
  · simp [ρ₁, M₁]
  · rw [laurentAutMatrixHom_laurentAut, det_dependentFinTwoMat]
    norm_num
  · simp [ρ₂, M₂]
  · simp [ρ₂, M₂]

end Witnesses

end Papers.arxiv_2610_12777
end
