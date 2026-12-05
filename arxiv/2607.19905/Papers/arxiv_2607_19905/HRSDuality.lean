module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongchang Li, Zhihao Zhu, Weijun Fang, Jun
   Zhang, Sihuang Hu, "Duality and Reverse Self-Dual Constructions for Hyperderivative
   Reed-Solomon Codes", arXiv:2607.19905 (v1), https://arxiv.org/abs/2607.19905. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19905/README.md.
-/

public import PaperLib.InformationTheory.Coding.ArrayCode
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2607_19905.HRSCode
public import Papers.arxiv_2607_19905.Residues
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Euclidean Duals of Hyperderivative Reed–Solomon Codes

This module formalizes the Euclidean inner product and Euclidean dual `C^⊥` of linear matrix codes
in `Matrix (Fin s) (Fin r) F`, derives the explicit component-wise rational-Hasse-derivative
representation of the Euclidean dual of an HRS code (Theorem 8), proves its blockwise
upper-triangular decomposition into reverse-order hyperderivative evaluations (Remark 1) and
classical GRS duality at `s = 1` (Remark 2), formalizes the `𝔽_5` counterexample showing that the
Euclidean dual of an HRS code need not be an HRS code (Example 2), and proves the full-field
expansion and low-multiplicity row-reversed HRS dual formula (Corollary 9 and Example 3).

## Main declarations

* `Papers.arxiv_2607_19905.matrixInnerProduct`, `Papers.arxiv_2607_19905.matrixEuclideanDual`,
  `Papers.arxiv_2607_19905.finrank_add_finrank_matrixEuclideanDual`: Euclidean inner product and
  dual of `s × r` matrix codes, with exact dimension sum `dim C + dim C^⊥ = r * s`.
* `Papers.arxiv_2607_19905.nodalPowPoly`, `Papers.arxiv_2607_19905.nodalPowPuncturedPoly`,
  `Papers.arxiv_2607_19905.hrsDualEvalLinearMap`, `Papers.arxiv_2607_19905.hrsDualEvalCode`,
  `Papers.arxiv_2607_19905.matrixEuclideanDual_hrsCode`: explicit Euclidean dual formula
  `C^⊥ = { W(g) : g ∈ F[X]_{< r * s - k} }` (Theorem 8).
* `Papers.arxiv_2607_19905.reverseDerivVec`, `Papers.arxiv_2607_19905.dualBlockDiag`,
  `Papers.arxiv_2607_19905.dualBlockUpperTri`,
  `Papers.arxiv_2607_19905.hrsDualEvalLinearMap_eq_blockDiag_mulVec_upperTri`,
  `Papers.arxiv_2607_19905.isUnit_dualBlockUpperTri`: blockwise invertible upper-triangular
  decomposition of dual codewords (Remark 1) and `s = 1` GRS specialization (Remark 2).
* `Papers.arxiv_2607_19905.example2_not_hrsCode`: concrete `[6, 4]` HRS code over `𝔽_5` whose
  Euclidean dual is not equal to any `[6, 2]` HRS code over `𝔽_5` (Example 2).
* `Papers.arxiv_2607_19905.rowRev`, `Papers.arxiv_2607_19905.rowRevLinearEquiv`,
  `Papers.arxiv_2607_19905.matrixEuclideanDual_hrsCode_fullField`,
  `Papers.arxiv_2607_19905.matrixEuclideanDual_hrsCode_fullField_of_lt`,
  `Papers.arxiv_2607_19905.example3_fullFieldDual_zmod3`: row-reversal involution, full-field
  Euclidean dual formula, low-multiplicity (`s < q`) row-reversed HRS dual (Corollary 9), and the
  `𝔽_3` verification (Example 3).

## Source correspondence

* `Duality_of_HRS_Codes.tex` (`arXiv:2607.19905v1`):
  Section III, Theorem 8, Remark 1,
  Remark 2, Example 2, Corollary 9,
  and Example 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19905

open Polynomial
open scoped BigOperators Matrix PowerSeries

section MatrixEuclideanDual

variable {F : Type*} [Field F]

/-! ### Euclidean inner product and dual on `Matrix (Fin s) (Fin r) F` -/

/-- The Euclidean inner product `⟨A, B⟩ = ∑_{i, j} A_{i, j} B_{i, j}` on `s × r` matrices. -/
def matrixInnerProduct {s r : ℕ} (A B : Matrix (Fin s) (Fin r) F) : F :=
  ∑ i : Fin s, ∑ j : Fin r, A i j * B i j

/-- Defining sum formula for `matrixInnerProduct`. -/
theorem matrixInnerProduct_def {s r : ℕ} (A B : Matrix (Fin s) (Fin r) F) :
    matrixInnerProduct A B = ∑ i : Fin s, ∑ j : Fin r, A i j * B i j := (rfl)

/-- `matrixInnerProduct` agrees with `dotProduct` under `TauCeti.arrayFlattenLinearEquiv`. -/
theorem matrixInnerProduct_eq_dotProduct_flatten {s r : ℕ} (A B : Matrix (Fin s) (Fin r) F) :
    matrixInnerProduct A B =
      TauCeti.arrayFlattenLinearEquiv F (Fin s) (Fin r) A ⬝ᵥ
        TauCeti.arrayFlattenLinearEquiv F (Fin s) (Fin r) B := by
  rw [matrixInnerProduct_def, dotProduct, Fintype.sum_prod_type]
  rfl

/-- Symmetry of `matrixInnerProduct`. -/
theorem matrixInnerProduct_comm {s r : ℕ} (A B : Matrix (Fin s) (Fin r) F) :
    matrixInnerProduct A B = matrixInnerProduct B A := by
  simp only [matrixInnerProduct_def, mul_comm]

/-- Left additivity of `matrixInnerProduct`. -/
theorem matrixInnerProduct_add_left {s r : ℕ} (A₁ A₂ B : Matrix (Fin s) (Fin r) F) :
    matrixInnerProduct (A₁ + A₂) B = matrixInnerProduct A₁ B + matrixInnerProduct A₂ B := by
  simp only [matrixInnerProduct_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Left scalar linearity of `matrixInnerProduct`. -/
theorem matrixInnerProduct_smul_left {s r : ℕ} (c : F) (A B : Matrix (Fin s) (Fin r) F) :
    matrixInnerProduct (c • A) B = c * matrixInnerProduct A B := by
  simp only [matrixInnerProduct_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The Euclidean dual `C^⊥ = { B : ∀ A ∈ C, ⟨A, B⟩ = 0 }` of a linear matrix code `C`. -/
def matrixEuclideanDual {s r : ℕ} (C : Submodule F (Matrix (Fin s) (Fin r) F)) :
    Submodule F (Matrix (Fin s) (Fin r) F) where
  carrier := { B | ∀ A ∈ C, matrixInnerProduct A B = 0 }
  zero_mem' A _ := by simp [matrixInnerProduct_def]
  add_mem' {B₁ B₂} h₁ h₂ A hA := by
    rw [matrixInnerProduct_comm, matrixInnerProduct_add_left, matrixInnerProduct_comm B₁,
      matrixInnerProduct_comm B₂, h₁ A hA, h₂ A hA, add_zero]
  smul_mem' c {B} hB A hA := by
    rw [matrixInnerProduct_comm, matrixInnerProduct_smul_left, matrixInnerProduct_comm B,
      hB A hA, mul_zero]

/-- Membership characterization for `matrixEuclideanDual`. -/
@[simp, grind =]
theorem mem_matrixEuclideanDual {s r : ℕ} {C : Submodule F (Matrix (Fin s) (Fin r) F)}
    {B : Matrix (Fin s) (Fin r) F} :
    B ∈ matrixEuclideanDual C ↔ ∀ A ∈ C, matrixInnerProduct A B = 0 := Iff.rfl

/-- Bridge between `matrixEuclideanDual C` and `Submodule.euclideanDual` on flattened arrays. -/
theorem matrixEuclideanDual_eq_comap_euclideanDual {s r : ℕ}
    (C : Submodule F (Matrix (Fin s) (Fin r) F)) :
    matrixEuclideanDual C =
      (Submodule.euclideanDual
        (C.map (TauCeti.arrayFlattenLinearEquiv F (Fin s) (Fin r)).toLinearMap)).comap
          (TauCeti.arrayFlattenLinearEquiv F (Fin s) (Fin r)).toLinearMap := by
  let e : Matrix (Fin s) (Fin r) F ≃ₗ[F] (Fin s × Fin r → F) :=
    TauCeti.arrayFlattenLinearEquiv F (Fin s) (Fin r)
  change matrixEuclideanDual C = (Submodule.euclideanDual (C.map e.toLinearMap)).comap e.toLinearMap
  ext B
  rw [mem_matrixEuclideanDual, Submodule.mem_comap, LinearEquiv.coe_coe,
    Submodule.mem_euclideanDual]
  constructor
  · rintro h _ ⟨A, hA, rfl⟩
    exact (matrixInnerProduct_eq_dotProduct_flatten A B).symm.trans (h A hA)
  · intro h A hA
    rw [matrixInnerProduct_eq_dotProduct_flatten]
    exact h (e A) ⟨A, hA, rfl⟩

/-- Dimension formula `dim C + dim C^⊥ = r * s` for any linear matrix code `C`. -/
theorem finrank_add_finrank_matrixEuclideanDual {s r : ℕ}
    (C : Submodule F (Matrix (Fin s) (Fin r) F)) :
    Module.finrank F C + Module.finrank F (matrixEuclideanDual C) = r * s := by
  let e : Matrix (Fin s) (Fin r) F ≃ₗ[F] (Fin s × Fin r → F) :=
    TauCeti.arrayFlattenLinearEquiv F (Fin s) (Fin r)
  have h1 : Module.finrank F (C.map e.toLinearMap) = Module.finrank F C :=
    LinearEquiv.finrank_map_eq e C
  have hmap : (matrixEuclideanDual C).map e.toLinearMap =
      Submodule.euclideanDual (C.map e.toLinearMap) := by
    rw [matrixEuclideanDual_eq_comap_euclideanDual]
    exact Submodule.map_comap_eq_of_surjective e.surjective _
  have h2 : Module.finrank F (matrixEuclideanDual C) =
      Module.finrank F (Submodule.euclideanDual (C.map e.toLinearMap)) := by
    rw [← hmap, LinearEquiv.finrank_map_eq]
  rw [← h1, h2, Submodule.finrank_add_finrank_euclideanDual, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

end MatrixEuclideanDual

/-! ### Nodal polynomials `A(x)` and `A_j(x)` and Theorem 8 -/

section HRSDualityTheorem

variable {F : Type*} [Field F]

/-- The full nodal power polynomial `A(x) = ∏_{ℓ = 1}^r (x - α_ℓ)^s`. -/
noncomputable def nodalPowPoly {r : ℕ} (α : Fin r → F) (s : ℕ) : F[X] :=
  ∏ l : Fin r, (Polynomial.X - Polynomial.C (α l)) ^ s

/-- Defining equation for `nodalPowPoly`. -/
theorem nodalPowPoly_def {r : ℕ} (α : Fin r → F) (s : ℕ) :
    nodalPowPoly α s = ∏ l : Fin r, (Polynomial.X - Polynomial.C (α l)) ^ s := (rfl)

/-- The punctured nodal power polynomial `A_j(x) = ∏_{ℓ ≠ j} (x - α_ℓ)^s`. -/
noncomputable def nodalPowPuncturedPoly {r : ℕ} (α : Fin r → F) (s : ℕ) (j : Fin r) : F[X] :=
  ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α l)) ^ s

/-- Defining equation for `nodalPowPuncturedPoly`. -/
theorem nodalPowPuncturedPoly_def {r : ℕ} (α : Fin r → F) (s : ℕ) (j : Fin r) :
    nodalPowPuncturedPoly α s j =
      ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α l)) ^ s := (rfl)

/-- Factorization `A(x) = (x - α_j)^s * A_j(x)`. -/
theorem nodalPowPoly_eq_mul_punctured {r : ℕ} (α : Fin r → F) (s : ℕ) (j : Fin r) :
    nodalPowPoly α s = (Polynomial.X - Polynomial.C (α j)) ^ s * nodalPowPuncturedPoly α s j := by
  dsimp only [nodalPowPoly, nodalPowPuncturedPoly]
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm

/-- For pairwise distinct evaluation points `α`, `A_j(α_j) ≠ 0`. -/
theorem nodalPowPuncturedPoly_eval_ne_zero {r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (s : ℕ) (j : Fin r) :
    (nodalPowPuncturedPoly α s j).eval (α j) ≠ 0 := by
  dsimp only [nodalPowPuncturedPoly]
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
  have hne : l ≠ j := (Finset.mem_erase.mp hl).1
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact pow_ne_zero s (sub_ne_zero.mpr (hα.ne hne.symm))

/-- Degree of `nodalPowPoly α s` is `r * s`. -/
theorem natDegree_nodalPowPoly {r : ℕ} (α : Fin r → F) (s : ℕ) :
    (nodalPowPoly α s).natDegree = r * s := by
  dsimp only [nodalPowPoly]
  rw [Polynomial.natDegree_prod _ _ fun l _ ↦ pow_ne_zero s (Polynomial.X_sub_C_ne_zero (α l))]
  simp [Polynomial.natDegree_pow]

/-- Residue of `p / nodalPowPoly α s` at `α j` equals `∂^{(s - 1)} (p / A_j)(α_j)`. -/
theorem resAt_div_nodalPowPoly {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (hs : 1 ≤ s) (j : Fin r) (p : F[X]) :
    resAt (α j) (algebraMap F[X] (RatFunc F) p /
        algebraMap F[X] (RatFunc F) (nodalPowPoly α s)) =
      ratHasseDerivAt (s - 1) (α j) p (nodalPowPuncturedPoly α s j) := by
  rw [nodalPowPoly_eq_mul_punctured α s j, map_mul, map_pow, map_sub,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C, mul_comm]
  exact resAt_div_mul_X_sub_C_pow (α j) p (nodalPowPuncturedPoly α s j)
    (nodalPowPuncturedPoly_eval_ne_zero hα s j) hs

/-- The dual HRS evaluation map `W : F[X]_{< m} →ₗ[F] Matrix (Fin s) (Fin r) F` sending `g` to
`w_{i, j}(g) = v_{i, j}⁻¹ * ∂^{(s - 1 - i)} (g / A_j)(α_j)`. -/
noncomputable def hrsDualEvalLinearMap {s r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (m : ℕ) :
    Polynomial.degreeLT F m →ₗ[F] Matrix (Fin s) (Fin r) F where
  toFun g := Matrix.of fun i j ↦
    ((V i j)⁻¹ : F) * ratHasseDerivAt (s - 1 - i.1) (α j) g.1 (nodalPowPuncturedPoly α s j)
  map_add' g₁ g₂ := by
    ext i j
    simp [Matrix.of_apply, ratHasseDerivAt_add, mul_add]
  map_smul' c g := by
    ext i j
    simp only [Matrix.of_apply, Submodule.coe_smul_of_tower, Polynomial.smul_eq_C_mul,
      ratHasseDerivAt_smul, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Entry formula for `hrsDualEvalLinearMap`. -/
@[simp, grind =]
theorem hrsDualEvalLinearMap_apply {s r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (m : ℕ) (g : Polynomial.degreeLT F m)
    (i : Fin s) (j : Fin r) :
    hrsDualEvalLinearMap α V m g i j =
      ((V i j)⁻¹ : F) * ratHasseDerivAt (s - 1 - i.1) (α j) g.1 (nodalPowPuncturedPoly α s j) :=
  (rfl)

/-- The dual evaluation subspace `{ W(g) : g ∈ F[X]_{< m} } ≤ Matrix (Fin s) (Fin r) F`. -/
noncomputable def hrsDualEvalCode {s r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (m : ℕ) :
    Submodule F (Matrix (Fin s) (Fin r) F) :=
  LinearMap.range (hrsDualEvalLinearMap α V m)

/-- Injectivity of `hrsDualEvalLinearMap α V m` for `α` injective and `m ≤ r * s`. -/
theorem injective_hrsDualEvalLinearMap {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) {m : ℕ} (hm : m ≤ r * s) :
    Function.Injective (hrsDualEvalLinearMap α V m) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨g, hg⟩ h0
  ext1
  by_contra hg_ne
  have hrat_zero : ∀ (j : Fin r) (a : ℕ), a < s →
      ratHasseDerivAt a (α j) g (nodalPowPuncturedPoly α s j) = 0 := by
    intro j a ha
    let i : Fin s := ⟨s - 1 - a, by omega⟩
    have hi_eq : s - 1 - i.1 = a := by dsimp [i]; omega
    have hij : hrsDualEvalLinearMap α V m ⟨g, hg⟩ i j = 0 := congrFun (congrFun h0 i) j
    rw [hrsDualEvalLinearMap_apply, hi_eq] at hij
    exact (mul_eq_zero.mp hij).resolve_left (inv_ne_zero (V i j).ne_zero)
  have hdvd_each : ∀ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ s ∣ g := by
    intro j
    rw [dvd_X_sub_C_pow_iff_forall_hyperderiv_eval_eq_zero]
    simpa [hyperderiv_def] using
      forall_hasseDeriv_eval_eq_zero_of_forall_ratHasseDerivAt_eq_zero
        (α j) g (nodalPowPuncturedPoly α s j) (nodalPowPuncturedPoly_eval_ne_zero hα s j) s
        (hrat_zero j)
  have hcop : Set.Pairwise ((Finset.univ : Finset (Fin r)) : Set (Fin r)) fun j₁ j₂ ↦
      IsCoprime ((Polynomial.X - Polynomial.C (α j₁)) ^ s)
        ((Polynomial.X - Polynomial.C (α j₂)) ^ s) := by
    intro j₁ _ j₂ _ hne
    refine IsCoprime.pow ⟨Polynomial.C ((α j₂ - α j₁)⁻¹), -Polynomial.C ((α j₂ - α j₁)⁻¹), ?_⟩
    have hsub : (Polynomial.X - Polynomial.C (α j₁) : F[X]) -
        (Polynomial.X - Polynomial.C (α j₂)) = Polynomial.C (α j₂ - α j₁) := by
      rw [map_sub]; ring
    calc
      Polynomial.C ((α j₂ - α j₁)⁻¹) * (Polynomial.X - Polynomial.C (α j₁)) +
          -Polynomial.C ((α j₂ - α j₁)⁻¹) * (Polynomial.X - Polynomial.C (α j₂)) =
          Polynomial.C ((α j₂ - α j₁)⁻¹) *
            ((Polynomial.X - Polynomial.C (α j₁)) - (Polynomial.X - Polynomial.C (α j₂))) := by
          ring
      _ = 1 := by
          rw [hsub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (hα.ne hne.symm)), map_one]
  have hdvd_prod : nodalPowPoly α s ∣ g :=
    Finset.prod_dvd_of_coprime hcop fun j _ ↦ hdvd_each j
  have hdeg_le : (nodalPowPoly α s).natDegree ≤ g.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd_prod hg_ne
  have hdeg_lt : g.natDegree < m :=
    (Polynomial.natDegree_lt_iff_degree_lt hg_ne).mpr (Polynomial.mem_degreeLT.mp hg)
  rw [natDegree_nodalPowPoly] at hdeg_le
  omega

/-- Dimension of `hrsDualEvalCode α V m` is `m` when `α` is injective and `m ≤ r * s`. -/
@[simp]
theorem finrank_hrsDualEvalCode {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) {m : ℕ} (hm : m ≤ r * s) :
    Module.finrank F (hrsDualEvalCode α V m) = m := by
  let eqv : Polynomial.degreeLT F m ≃ₗ[F] hrsDualEvalCode α V m :=
    LinearEquiv.ofInjective (hrsDualEvalLinearMap α V m) (injective_hrsDualEvalLinearMap hα V hm)
  rw [← eqv.finrank_eq, (Polynomial.degreeLTEquiv F m).finrank_eq, Module.finrank_fin_fun]

/-- **Theorem 8 (Explicit Euclidean dual of an HRS code)**: for `α : Fin r → F` injective and
`k ≤ r * s`, the Euclidean dual of `HRS_k(A, V, s, r)` is
`{ W(g) : g ∈ F[X]_{< r * s - k} }` where
`w_{i, j}(g) = v_{i, j}⁻¹ ∂^{(s - 1 - i)}(g / A_j)(α_j)`. -/
theorem matrixEuclideanDual_hrsCode {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) {k : ℕ} (hk : k ≤ r * s) :
    matrixEuclideanDual (hrsCode α V k) = hrsDualEvalCode α V (r * s - k) := by
  by_cases hs0 : s = 0
  · subst hs0
    have hsub : Subsingleton (Matrix (Fin 0) (Fin r) F) := inferInstance
    exact Subsingleton.elim _ _
  have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
  have hle : hrsDualEvalCode α V (r * s - k) ≤ matrixEuclideanDual (hrsCode α V k) := by
    rintro _ ⟨g, rfl⟩
    rw [mem_matrixEuclideanDual, hrsCode_def]
    rintro _ ⟨f, rfl⟩
    rw [matrixInnerProduct_def, Finset.sum_comm]
    have hcol : ∀ j : Fin r,
        (∑ i : Fin s, hrsEvalLinearMap α V k f i j * hrsDualEvalLinearMap α V (r * s - k) g i j) =
          resAt (α j) (algebraMap F[X] (RatFunc F) (f.1 * g.1) /
            algebraMap F[X] (RatFunc F) (nodalPowPoly α s)) := by
      intro j
      have hsum_i :
          (∑ i : Fin s, hrsEvalLinearMap α V k f i j *
              hrsDualEvalLinearMap α V (r * s - k) g i j) =
            ∑ i : Fin s,
              ratHasseDerivAt i.1 (α j) f.1 1 *
                ratHasseDerivAt (s - 1 - i.1) (α j) g.1 (nodalPowPuncturedPoly α s j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrsEvalLinearMap_apply, hrsDualEvalLinearMap_apply, ratHasseDerivAt_one,
          ← hyperderiv_def]
        have hu_inv : (V i j : F) * ((V i j)⁻¹ : F) = 1 := mul_inv_cancel₀ (V i j).ne_zero
        calc
          ((V i j : F) * (hyperderiv i.1 f.1).eval (α j)) *
              (((V i j)⁻¹ : F) *
                ratHasseDerivAt (s - 1 - i.1) (α j) g.1 (nodalPowPuncturedPoly α s j)) =
              ((V i j : F) * ((V i j)⁻¹ : F)) *
                ((hyperderiv i.1 f.1).eval (α j) *
                  ratHasseDerivAt (s - 1 - i.1) (α j) g.1 (nodalPowPuncturedPoly α s j)) := by ring
          _ = (hyperderiv i.1 f.1).eval (α j) *
                ratHasseDerivAt (s - 1 - i.1) (α j) g.1 (nodalPowPuncturedPoly α s j) := by
              rw [hu_inv, one_mul]
      have hantidiag :
          (∑ i : Fin s,
              ratHasseDerivAt i.1 (α j) f.1 1 *
                ratHasseDerivAt (s - 1 - i.1) (α j) g.1 (nodalPowPuncturedPoly α s j)) =
            ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (s - 1),
              ratHasseDerivAt ij.1 (α j) f.1 1 *
                ratHasseDerivAt ij.2 (α j) g.1 (nodalPowPuncturedPoly α s j) := by
        refine Finset.sum_bij (fun (i : Fin s) _ ↦ (i.1, s - 1 - i.1)) ?_ ?_ ?_ ?_
        · intro i _; rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
        · intro i₁ _ i₂ _ h; ext; exact (Prod.mk.inj h).1
        · intro ij hij
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
          refine ⟨⟨ij.1, by omega⟩, Finset.mem_univ _, ?_⟩
          exact Prod.ext (by change ij.1 = ij.1; rfl) (by change s - 1 - ij.1 = ij.2; omega)
        · intro _ _; rfl
      have h1_ne : (1 : F[X]).eval (α j) ≠ 0 := by simp
      have hprod_rule := ratHasseDerivAt_mul (s - 1) (α j) f.1 g.1 1
        (nodalPowPuncturedPoly α s j) h1_ne (nodalPowPuncturedPoly_eval_ne_zero hα s j)
      rw [one_mul] at hprod_rule
      rw [hsum_i, hantidiag, ← hprod_rule,
        ← resAt_div_mul_X_sub_C_pow (α j) (f.1 * g.1) (nodalPowPuncturedPoly α s j)
          (nodalPowPuncturedPoly_eval_ne_zero hα s j) hs_pos]
      congr 2
      rw [nodalPowPoly_eq_mul_punctured α s j, map_mul, map_pow, map_sub,
        RatFunc.algebraMap_X, RatFunc.algebraMap_C, mul_comm]
    simp_rw [hcol]
    have hdeg_le : (f.1 * g.1).degree + 2 ≤
        (∏ l : Fin r, (Polynomial.X - Polynomial.C (α l)) ^ s).degree := by
      by_cases hfg : f.1 * g.1 = 0
      · simp [hfg]
      · have hf0 : f.1 ≠ 0 := left_ne_zero_of_mul hfg
        have hg0 : g.1 ≠ 0 := right_ne_zero_of_mul hfg
        have hdf : f.1.natDegree < k :=
          (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp f.2)
        have hdg : g.1.natDegree < r * s - k :=
          (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp g.2)
        have hB_monic : (nodalPowPoly α s).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun l _ ↦ (Polynomial.monic_X_sub_C (α l)).pow s
        change (f.1 * g.1).degree + 2 ≤ (nodalPowPoly α s).degree
        rw [Polynomial.degree_eq_natDegree hfg, Polynomial.degree_eq_natDegree hB_monic.ne_zero,
          Polynomial.natDegree_mul hf0 hg0, natDegree_nodalPowPoly]
        exact_mod_cast (by omega : f.1.natDegree + g.1.natDegree + 2 ≤ r * s)
    exact (residue_sum_eq_zero_of_deg_le hα (fun _ ↦ s) hdeg_le).2
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hdim := finrank_add_finrank_matrixEuclideanDual (hrsCode α V k)
  have h1 := finrank_hrsCode hα V hk
  have h2 := finrank_hrsDualEvalCode hα V (Nat.sub_le (r * s) k)
  omega

end HRSDualityTheorem

/-! ### Blockwise upper-triangular decomposition (Remark 1) and `s = 1` GRS specialization -/

section BlockUpperTriangular

variable {F : Type*} [Field F]

private lemma regularSeriesAt_coeff_zero (a : F) (p q : F[X]) (hq : q.eval a ≠ 0) :
    (regularSeriesAt a p q hq).coeff 0 = p.eval a * (q.eval a)⁻¹ := by
  have hq_ser_ne : ((taylorPowerSeriesAlgHom a q : PowerSeries F) : LaurentSeries F) ≠ 0 := by
    intro h0
    have h1 : taylorPowerSeriesAlgHom a q = 0 :=
      HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F) (by simpa using h0)
    have h2 := congrArg PowerSeries.constantCoeff h1
    rw [constantCoeff_taylorPowerSeriesAlgHom, map_zero] at h2
    exact hq h2
  have hq_laurent_ne : laurentAt a (algebraMap F[X] (RatFunc F) q) ≠ 0 := by
    rw [laurentAt_algebraMap]
    exact hq_ser_ne
  have hq_rat_ne : algebraMap F[X] (RatFunc F) q ≠ 0 := by
    intro h0
    apply hq_laurent_ne
    rw [h0, map_zero]
  have hmul : regularSeriesAt a p q hq * taylorPowerSeriesAlgHom a q =
      taylorPowerSeriesAlgHom a p := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)
    rw [PowerSeries.coe_mul, coe_regularSeriesAt, ← laurentAt_algebraMap, ← laurentAt_algebraMap,
      ← map_mul, div_mul_cancel₀ _ hq_rat_ne]
  have hc0 := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, constantCoeff_taylorPowerSeriesAlgHom, constantCoeff_taylorPowerSeriesAlgHom,
    ← PowerSeries.coeff_zero_eq_constantCoeff] at hc0
  rw [← hc0, mul_assoc, mul_inv_cancel₀ hq, mul_one]

private lemma regularSeriesAt_zero_num (a : F) (q : F[X]) (hq : q.eval a ≠ 0) :
    regularSeriesAt a 0 q hq = 0 := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)
  simp [coe_regularSeriesAt]

/-- Reverse-order Hasse derivative vector `d_j(g) = (∂^{(s - 1)} g(α_j), ..., ∂^{(0)} g(α_j))`. -/
noncomputable def reverseDerivVec {r : ℕ} (α : Fin r → F) (s : ℕ) (g : F[X]) (j : Fin r) :
    Fin s → F :=
  fun i ↦ (hyperderiv (s - 1 - i.1) g).eval (α j)

/-- Local diagonal scaling matrix `D_j = diag(v_{1, j}⁻¹, ..., v_{s, j}⁻¹)`. -/
def dualBlockDiag {s r : ℕ} (V : Matrix (Fin s) (Fin r) Fˣ) (j : Fin r) :
    Matrix (Fin s) (Fin s) F :=
  Matrix.diagonal fun i ↦ ((V i j)⁻¹ : F)

/-- Local upper-triangular Toeplitz matrix `U_j` with `(i₁, i₂)` entry
`γ_{i₂ - i₁, j} = ∂^{(i₂ - i₁)}(1 / A_j)(α_j)` for `i₁ ≤ i₂` and `0` otherwise. -/
noncomputable def dualBlockUpperTri {r : ℕ} (α : Fin r → F) (s : ℕ) (j : Fin r) :
    Matrix (Fin s) (Fin s) F :=
  Matrix.of fun i₁ i₂ ↦
    if i₁.1 ≤ i₂.1 then
      ratHasseDerivAt (i₂.1 - i₁.1) (α j) 1 (nodalPowPuncturedPoly α s j)
    else 0

/-- **Remark 1 (Blockwise upper-triangular representation)**: for every evaluation point `α_j`,
the `j`-th column `w_j(g)` of `W(g)` equals `D_j U_j d_j(g)`. -/
theorem hrsDualEvalLinearMap_eq_blockDiag_mulVec_upperTri {s r : ℕ} {α : Fin r → F}
    (hα : Function.Injective α) (V : Matrix (Fin s) (Fin r) Fˣ) (m : ℕ)
    (g : Polynomial.degreeLT F m) (i : Fin s) (j : Fin r) :
    hrsDualEvalLinearMap α V m g i j =
      (dualBlockDiag V j *ᵥ (dualBlockUpperTri α s j *ᵥ reverseDerivVec α s g.1 j)) i := by
  rw [hrsDualEvalLinearMap_apply, dualBlockDiag, Matrix.mulVec_diagonal]
  congr 1
  have h1_mul : (1 : F[X]) * g.1 = g.1 := one_mul g.1
  have hmul_1 : (nodalPowPuncturedPoly α s j) * (1 : F[X]) = nodalPowPuncturedPoly α s j :=
    mul_one _
  have h1_eval : (1 : F[X]).eval (α j) ≠ 0 := by simp
  have hprod := ratHasseDerivAt_mul (s - 1 - i.1) (α j) 1 g.1 (nodalPowPuncturedPoly α s j) 1
    (nodalPowPuncturedPoly_eval_ne_zero hα s j) h1_eval
  rw [h1_mul, hmul_1] at hprod
  rw [hprod, Matrix.mulVec, dotProduct]
  have hsplit :
      (∑ i₂ : Fin s, dualBlockUpperTri α s j i i₂ * reverseDerivVec α s g.1 j i₂) =
        ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin s ↦ i.1 ≤ i₂.1),
          ratHasseDerivAt (i₂.1 - i.1) (α j) 1 (nodalPowPuncturedPoly α s j) *
            (hyperderiv (s - 1 - i₂.1) g.1).eval (α j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    dsimp only [dualBlockUpperTri, Matrix.of_apply, reverseDerivVec]
    split_ifs with hle
    · rfl
    · simp
  rw [hsplit]
  refine (Finset.sum_bij
    (fun (i₂ : Fin s) (hi₂ : i₂ ∈ Finset.univ.filter (fun x : Fin s ↦ i.1 ≤ x.1)) ↦
      (i₂.1 - i.1, s - 1 - i₂.1)) ?_ ?_ ?_ ?_).symm
  · intro i₂ hi₂
    have hle : i.1 ≤ i₂.1 := (Finset.mem_filter.mp hi₂).2
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  · intro i₂ hi₂ i₂' hi₂' heq
    have hle : i.1 ≤ i₂.1 := (Finset.mem_filter.mp hi₂).2
    have hle' : i.1 ≤ i₂'.1 := (Finset.mem_filter.mp hi₂').2
    have h1 := (Prod.mk.inj heq).1
    ext; omega
  · intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hi : i.1 < s := i.2
    refine ⟨⟨i.1 + ij.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Prod.ext ?_ ?_⟩
    · change i.1 + ij.1 - i.1 = ij.1; omega
    · change s - 1 - (i.1 + ij.1) = ij.2; omega
  · intro i₂ _
    rw [ratHasseDerivAt_one, ← hyperderiv_def]

/-- **Remark 1 (Invertibility of local triangular blocks)**: `U_j` is upper triangular with
nonzero diagonal entries `A_j(α_j)⁻¹`, hence invertible (`IsUnit U_j`). -/
theorem isUnit_dualBlockUpperTri {r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (s : ℕ) (j : Fin r) :
    IsUnit (dualBlockUpperTri α s j) := by
  have htri : (dualBlockUpperTri α s j).BlockTriangular id := by
    intro i₁ i₂ hlt
    dsimp only [dualBlockUpperTri, Matrix.of_apply, id_eq]
    split_ifs with hle
    · exact absurd hle (not_le.mpr hlt)
    · rfl
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular htri, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  intro i _
  simp only [dualBlockUpperTri, Matrix.of_apply, le_refl, ↓reduceIte, Nat.sub_self,
    ratHasseDerivAt_of_eval_ne_zero 0 (α j) 1 _ (nodalPowPuncturedPoly_eval_ne_zero hα s j),
    regularSeriesAt_coeff_zero, Polynomial.eval_one, one_mul]
  exact inv_ne_zero (nodalPowPuncturedPoly_eval_ne_zero hα s j)

/-- **Remark 2 (`s = 1` GRS specialization)**: when `s = 1`, `w_{0, j}(g)` simplifies to
`v_{0, j}⁻¹ * g(α_j) / ∏_{ℓ ≠ j} (α_j - α_ℓ)`. -/
theorem hrsDualEvalLinearMap_one_apply {r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin 1) (Fin r) Fˣ) (m : ℕ) (g : Polynomial.degreeLT F m) (j : Fin r) :
    hrsDualEvalLinearMap α V m g 0 j =
      ((V 0 j)⁻¹ : F) * g.1.eval (α j) / ∏ l ∈ Finset.univ.erase j, (α j - α l) := by
  rw [hrsDualEvalLinearMap_apply, Fin.val_zero, Nat.sub_self,
    ratHasseDerivAt_of_eval_ne_zero 0 (α j) g.1 _ (nodalPowPuncturedPoly_eval_ne_zero hα 1 j),
    regularSeriesAt_coeff_zero, ← mul_assoc, div_eq_mul_inv]
  congr 2
  dsimp only [nodalPowPuncturedPoly]
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun l _ ↦ by simp

/-- The reverse-order HRS evaluation map `F[X]_{< m} →ₗ[F] Matrix (Fin s) (Fin r) F`
sending `g` to `(∂^{(s - 1 - i)} g(α_j))_{i, j}`. -/
noncomputable def reverseOrderHRSEvalLinearMap {s r : ℕ} (α : Fin r → F) (m : ℕ) :
    Polynomial.degreeLT F m →ₗ[F] Matrix (Fin s) (Fin r) F where
  toFun g := Matrix.of fun i j ↦ reverseDerivVec α s g.1 j i
  map_add' g₁ g₂ := by
    ext i j
    simp [reverseDerivVec, Polynomial.eval_add]
  map_smul' c g := by
    ext i j
    simp [reverseDerivVec, Polynomial.eval_smul]

/-- Entry formula for `reverseOrderHRSEvalLinearMap`. -/
@[simp, grind =]
theorem reverseOrderHRSEvalLinearMap_apply {s r : ℕ} (α : Fin r → F) (m : ℕ)
    (g : Polynomial.degreeLT F m) (i : Fin s) (j : Fin r) :
    reverseOrderHRSEvalLinearMap α m g i j = reverseDerivVec α s g.1 j i := (rfl)

/-- The reverse-order HRS evaluation code `{ (∂^{(s - 1 - i)} g(α_j)) : g ∈ F[X]_{< m} }`. -/
noncomputable def reverseOrderHRSCode {s r : ℕ} (α : Fin r → F) (m : ℕ) :
    Submodule F (Matrix (Fin s) (Fin r) F) :=
  LinearMap.range (reverseOrderHRSEvalLinearMap α m)

/-- **Remark 1 (Blockwise upper-triangular equivalence)**: `F`-linear automorphism of
`Matrix (Fin s) (Fin r) F` applying `D_j U_j` independently to each column `j`. -/
noncomputable def dualBlockLinearEquiv {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) :
    Matrix (Fin s) (Fin r) F ≃ₗ[F] Matrix (Fin s) (Fin r) F where
  toFun M := Matrix.of fun i j ↦
    (dualBlockDiag V j *ᵥ (dualBlockUpperTri α s j *ᵥ fun i' ↦ M i' j)) i
  invFun M := Matrix.of fun i j ↦
    ((isUnit_dualBlockUpperTri hα s j).unit⁻¹.val *ᵥ
      ((Matrix.diagonal fun i' ↦ (V i' j : F)) *ᵥ fun i' ↦ M i' j)) i
  left_inv M := by
    ext i j
    simp only [Matrix.of_apply]
    have h1 : (Matrix.diagonal fun i' ↦ (V i' j : F) * ((V i' j)⁻¹ : F)) = 1 := by
      ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have hU : (isUnit_dualBlockUpperTri hα s j).unit⁻¹.val * dualBlockUpperTri α s j = 1 := by
      simpa using (isUnit_dualBlockUpperTri hα s j).unit.inv_mul
    have hDv : (Matrix.diagonal fun i' ↦ (V i' j : F)) *ᵥ
        (dualBlockDiag V j *ᵥ (dualBlockUpperTri α s j *ᵥ fun i' ↦ M i' j)) =
        dualBlockUpperTri α s j *ᵥ fun i' ↦ M i' j := by
      rw [Matrix.mulVec_mulVec, dualBlockDiag, Matrix.diagonal_mul_diagonal, h1, Matrix.one_mulVec]
    rw [hDv, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  right_inv M := by
    ext i j
    simp only [Matrix.of_apply]
    have h1 : (Matrix.diagonal fun i' ↦ ((V i' j)⁻¹ : F) * (V i' j : F)) = 1 := by
      ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have hU : dualBlockUpperTri α s j * (isUnit_dualBlockUpperTri hα s j).unit⁻¹.val = 1 := by
      simpa using (isUnit_dualBlockUpperTri hα s j).unit.mul_inv
    have hUv : dualBlockUpperTri α s j *ᵥ ((isUnit_dualBlockUpperTri hα s j).unit⁻¹.val *ᵥ
        ((Matrix.diagonal fun i' ↦ (V i' j : F)) *ᵥ fun i' ↦ M i' j)) =
        (Matrix.diagonal fun i' ↦ (V i' j : F)) *ᵥ fun i' ↦ M i' j := by
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    rw [hUv, Matrix.mulVec_mulVec, dualBlockDiag, Matrix.diagonal_mul_diagonal, h1,
      Matrix.one_mulVec]
  map_add' M₁ M₂ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    change (dualBlockDiag V j *ᵥ (dualBlockUpperTri α s j *ᵥ
        ((fun i' ↦ M₁ i' j) + (fun i' ↦ M₂ i' j)))) i = _
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply]
  map_smul' c M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (dualBlockDiag V j *ᵥ (dualBlockUpperTri α s j *ᵥ (c • fun i' ↦ M i' j))) i = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Columnwise action of `dualBlockLinearEquiv`. -/
@[simp, grind =]
theorem dualBlockLinearEquiv_apply {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) (M : Matrix (Fin s) (Fin r) F) (i : Fin s) (j : Fin r) :
    dualBlockLinearEquiv hα V M i j =
      (dualBlockDiag V j *ᵥ (dualBlockUpperTri α s j *ᵥ fun i' ↦ M i' j)) i := (rfl)

/-- **Remark 1 (Global blockwise equivalence)**: for `α` injective and `k ≤ r * s`,
`C^⊥` is the image of the reverse-order HRS evaluation code under `dualBlockLinearEquiv`. -/
theorem matrixEuclideanDual_hrsCode_eq_map_reverseOrderHRSCode {s r : ℕ} {α : Fin r → F}
    (hα : Function.Injective α) (V : Matrix (Fin s) (Fin r) Fˣ) {k : ℕ} (hk : k ≤ r * s) :
    matrixEuclideanDual (hrsCode α V k) =
      (reverseOrderHRSCode α (r * s - k)).map (dualBlockLinearEquiv hα V).toLinearMap := by
  rw [matrixEuclideanDual_hrsCode hα V hk, hrsDualEvalCode, reverseOrderHRSCode]
  ext M
  simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨reverseOrderHRSEvalLinearMap α (r * s - k) g, ⟨g, rfl⟩, ?_⟩
    ext i j
    exact (hrsDualEvalLinearMap_eq_blockDiag_mulVec_upperTri hα V (r * s - k) g i j).symm
  · rintro ⟨N, ⟨g, rfl⟩, rfl⟩
    refine ⟨g, ?_⟩
    ext i j
    exact hrsDualEvalLinearMap_eq_blockDiag_mulVec_upperTri hα V (r * s - k) g i j

/-- **Remark 2 (`s = 1` dual GRS multipliers)**: for `s = 1` and injective `α`, the dual
multiplier at `(0, j)` is `v_{0, j}⁻¹ * (∏_{ℓ ≠ j} (α_j - α_ℓ))⁻¹`. -/
noncomputable def hrsDualMultiplierOne {r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin 1) (Fin r) Fˣ) : Matrix (Fin 1) (Fin r) Fˣ :=
  Matrix.of fun i j ↦
    (V i j)⁻¹ *
      (Units.mk0 (∏ l ∈ Finset.univ.erase j, (α j - α l))
        (Finset.prod_ne_zero_iff.mpr fun _ hl ↦
          sub_ne_zero.mpr (hα.ne (Finset.mem_erase.mp hl).1.symm)))⁻¹

@[simp]
theorem coe_hrsDualMultiplierOne {r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin 1) (Fin r) Fˣ) (i : Fin 1) (j : Fin r) :
    (hrsDualMultiplierOne hα V i j : F) =
      ((V i j)⁻¹ : F) * (∏ l ∈ Finset.univ.erase j, (α j - α l))⁻¹ := by
  simp [hrsDualMultiplierOne]

/-- **Remark 2 (`s = 1` GRS duality)**: when `s = 1`, `α` is injective, and `k ≤ r`, the
Euclidean dual of `HRS_k(A, V, 1, r)` is `HRS_{r - k}(A, hrsDualMultiplierOne hα V, 1, r)`. -/
theorem matrixEuclideanDual_hrsCode_one {r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin 1) (Fin r) Fˣ) {k : ℕ} (hk : k ≤ r) :
    matrixEuclideanDual (hrsCode α V k) = hrsCode α (hrsDualMultiplierOne hα V) (r - k) := by
  have hk1 : k ≤ r * 1 := by simpa using hk
  rw [matrixEuclideanDual_hrsCode hα V hk1, mul_one]
  ext M
  simp only [hrsDualEvalCode, LinearMap.mem_range, mem_hrsCode]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g.1, g.2, fun i j ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hrsDualEvalLinearMap_one_apply hα, div_eq_mul_inv, coe_hrsDualMultiplierOne,
      Fin.val_zero, hyperderiv_zero]
    ring
  · rintro ⟨g, hg, hM⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hrsDualEvalLinearMap_one_apply hα, div_eq_mul_inv, ← hM 0 j, Fin.val_zero,
      hyperderiv_zero, coe_hrsDualMultiplierOne]
    ring

end BlockUpperTriangular

/-! ### Example 2: Counterexample to HRS closure under Euclidean duality over `𝔽_5` -/

section Example2

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- All-one multiplier matrix `V ∈ (ZMod 5ˣ)^{2 × 3}` for Example 2. -/
def ex2V : Matrix (Fin 2) (Fin 3) (ZMod 5)ˣ := fun _ _ ↦ 1

/-- **Example 2**: Over `𝔽_5`, the `[6, 4]` HRS code `HRS_4({0, 1, 2}, 1, 2, 3)` has Euclidean dual
`C^⊥` that is **not** equal to `HRS_2(B, U, 2, 3)` for any pairwise distinct `B : Fin 3 → 𝔽_5`
and any nonzero multiplier matrix `U : Matrix (Fin 2) (Fin 3) (ZMod 5)ˣ`. -/
theorem example2_not_hrsCode :
    let α : Fin 3 → ZMod 5 := ![0, 1, 2]
    let C := hrsCode α ex2V 4
    ∀ (β : Fin 3 → ZMod 5) (U : Matrix (Fin 2) (Fin 3) (ZMod 5)ˣ),
      Function.Injective β → matrixEuclideanDual C ≠ hrsCode β U 2 := by
  intro α C β U hβ heq
  have hα : Function.Injective α := by decide
  have hconst_mem : (1 : (ZMod 5)[X]) ∈ Polynomial.degreeLT (ZMod 5) 2 := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_one]
    exact by decide
  have hM0_mem : hrsEvalLinearMap β U 2 ⟨1, hconst_mem⟩ ∈ hrsCode β U 2 := by
    rw [hrsCode_def]
    exact LinearMap.mem_range_self _ _
  rw [← heq, matrixEuclideanDual_hrsCode hα _ (by decide)] at hM0_mem
  obtain ⟨⟨g, hg⟩, hWg⟩ := hM0_mem
  have hg_lt2 : g.natDegree < 2 := by
    by_cases hg0 : g = 0
    · simp [hg0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg)
  let c₀ : ZMod 5 := g.coeff 0
  let c₁ : ZMod 5 := g.coeff 1
  have hg_eq : g = Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp [c₀]
    · simp [c₁]
    · have hgt : g.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hrow1 : ∀ j : Fin 3, hrsDualEvalLinearMap α ex2V 2 ⟨g, hg⟩ 1 j = 0 := by
    intro j
    have h0 := congrFun (congrFun hWg 1) j
    have hM0_row1 : hrsEvalLinearMap β U 2 ⟨1, hconst_mem⟩ 1 j = 0 := by
      rw [hrsEvalLinearMap_apply]
      simp
    rw [h0, hM0_row1]
  have hj0 := hrow1 0
  have hj1 := hrow1 1
  have hsub0 : 2 - 1 - (1 : Fin 2).1 = 0 := rfl
  rw [hrsDualEvalLinearMap_apply, hsub0, ratHasseDerivAt_of_eval_ne_zero 0 (α 0) g _
    (nodalPowPuncturedPoly_eval_ne_zero hα 2 0), regularSeriesAt_coeff_zero] at hj0
  rw [hrsDualEvalLinearMap_apply, hsub0, ratHasseDerivAt_of_eval_ne_zero 0 (α 1) g _
    (nodalPowPuncturedPoly_eval_ne_zero hα 2 1), regularSeriesAt_coeff_zero] at hj1
  have hg_at0 : g.eval (α 0) = 0 := by
    have h1 : ((ex2V 1 0)⁻¹ : ZMod 5) ≠ 0 := inv_ne_zero (ex2V 1 0).ne_zero
    have h2 : (((nodalPowPuncturedPoly α 2 0).eval (α 0))⁻¹ : ZMod 5) ≠ 0 :=
      inv_ne_zero (nodalPowPuncturedPoly_eval_ne_zero hα 2 0)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hj0).resolve_left h1)).resolve_right h2
  have hg_at1 : g.eval (α 1) = 0 := by
    have h1 : ((ex2V 1 1)⁻¹ : ZMod 5) ≠ 0 := inv_ne_zero (ex2V 1 1).ne_zero
    have h2 : (((nodalPowPuncturedPoly α 2 1).eval (α 1))⁻¹ : ZMod 5) ≠ 0 :=
      inv_ne_zero (nodalPowPuncturedPoly_eval_ne_zero hα 2 1)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hj1).resolve_left h1)).resolve_right h2
  rw [hg_eq] at hg_at0 hg_at1
  simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    mul_zero, add_zero, mul_one] at hg_at0 hg_at1
  have hc1_zero : c₁ = 0 := by
    rw [hg_at0, zero_add] at hg_at1
    exact hg_at1
  have hg_zero : g = 0 := by
    rw [hg_eq, hg_at0, hc1_zero]
    simp
  have hM0_row0 : hrsEvalLinearMap β U 2 ⟨1, hconst_mem⟩ 0 0 = (U 0 0 : ZMod 5) := by
    rw [hrsEvalLinearMap_apply]
    simp
  have hW_row0 : hrsDualEvalLinearMap α ex2V 2 ⟨g, hg⟩ 0 0 = 0 := by
    rw [hrsDualEvalLinearMap_apply]
    dsimp only
    rw [hg_zero,
      ratHasseDerivAt_of_eval_ne_zero (2 - 1 - (0 : Fin 2).1) (α 0) 0 _
        (nodalPowPuncturedPoly_eval_ne_zero hα 2 0),
      regularSeriesAt_zero_num, map_zero, mul_zero]
  have h00 := congrFun (congrFun hWg 0) 0
  rw [hW_row0, hM0_row0] at h00
  exact (U 0 0).ne_zero h00.symm

private lemma ratHasseDerivAt_zero_eq {F : Type*} [Field F] (a : F) (p q : F[X])
    (hq : q.eval a ≠ 0) :
    ratHasseDerivAt 0 a p q = p.eval a * (q.eval a)⁻¹ := by
  rw [ratHasseDerivAt_of_eval_ne_zero 0 a p q hq, regularSeriesAt_coeff_zero]

private lemma ratHasseDerivAt_one_eq {F : Type*} [Field F] (a : F) (p q : F[X])
    (hq : q.eval a ≠ 0) :
    ratHasseDerivAt 1 a p q =
      ((Polynomial.hasseDeriv 1 p).eval a -
        p.eval a * (q.eval a)⁻¹ * (Polynomial.hasseDeriv 1 q).eval a) * (q.eval a)⁻¹ := by
  have hq_ser_ne : ((taylorPowerSeriesAlgHom a q : PowerSeries F) : LaurentSeries F) ≠ 0 := by
    intro h0
    have h1 : taylorPowerSeriesAlgHom a q = 0 :=
      HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F) (by simpa using h0)
    have h2 := congrArg PowerSeries.constantCoeff h1
    rw [constantCoeff_taylorPowerSeriesAlgHom, map_zero] at h2
    exact hq h2
  have hq_rat_ne : algebraMap F[X] (RatFunc F) q ≠ 0 := by
    intro h0
    apply hq_ser_ne
    rw [← laurentAt_algebraMap, h0, map_zero]
  have hmul : regularSeriesAt a p q hq * taylorPowerSeriesAlgHom a q =
      taylorPowerSeriesAlgHom a p := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)
    rw [PowerSeries.coe_mul, coe_regularSeriesAt, ← laurentAt_algebraMap, ← laurentAt_algebraMap,
      ← map_mul, div_mul_cancel₀ _ hq_rat_ne]
  have hant1 : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have hc1 := congrArg (fun s : PowerSeries F ↦ s.coeff 1) hmul
  rw [PowerSeries.coeff_mul, hant1, Finset.sum_pair (by decide),
    taylorPowerSeriesAlgHom_coeff, taylorPowerSeriesAlgHom_coeff, taylorPowerSeriesAlgHom_coeff,
    Polynomial.hasseDeriv_zero, LinearMap.id_apply, regularSeriesAt_coeff_zero,
    ← ratHasseDerivAt_of_eval_ne_zero 1 a p q hq] at hc1
  have hlin : ratHasseDerivAt 1 a p q * q.eval a =
      (Polynomial.hasseDeriv 1 p).eval a -
        p.eval a * (q.eval a)⁻¹ * (Polynomial.hasseDeriv 1 q).eval a := by
    linear_combination hc1
  calc
    ratHasseDerivAt 1 a p q =
        (ratHasseDerivAt 1 a p q * q.eval a) * (q.eval a)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hq, mul_one]
    _ = ((Polynomial.hasseDeriv 1 p).eval a -
          p.eval a * (q.eval a)⁻¹ * (Polynomial.hasseDeriv 1 q).eval a) * (q.eval a)⁻¹ := by
      rw [hlin]

/-- Explicit dual basis matrices `W(1)` and `W(x)` for Example 2 over `𝔽_5`, together with
membership in `(HRS_4({0, 1, 2}, 1, 2, 3))^⊥`. -/
theorem example2_dual_generators :
    let α : Fin 3 → ZMod 5 := ![0, 1, 2]
    let g₁ : Polynomial.degreeLT (ZMod 5) 2 :=
      ⟨1, by rw [Polynomial.mem_degreeLT, Polynomial.degree_one]; decide⟩
    let g₂ : Polynomial.degreeLT (ZMod 5) 2 :=
      ⟨Polynomial.X, by rw [Polynomial.mem_degreeLT, Polynomial.degree_X]; decide⟩
    let W₁ : Matrix (Fin 2) (Fin 3) (ZMod 5) := Matrix.of ![![2, 0, 3], ![4, 1, 4]]
    let W₂ : Matrix (Fin 2) (Fin 3) (ZMod 5) := Matrix.of ![![4, 1, 0], ![0, 1, 3]]
    hrsDualEvalLinearMap α ex2V 2 g₁ = W₁ ∧
      hrsDualEvalLinearMap α ex2V 2 g₂ = W₂ ∧
      W₁ ∈ matrixEuclideanDual (hrsCode α ex2V 4) ∧
      W₂ ∈ matrixEuclideanDual (hrsCode α ex2V 4) := by
  intro α g₁ g₂ W₁ W₂
  have hα : Function.Injective α := by decide
  have hA0 : nodalPowPuncturedPoly α 2 0 =
      (Polynomial.X - Polynomial.C 1) ^ 2 * (Polynomial.X - Polynomial.C 2) ^ 2 := by
    have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    simp [nodalPowPuncturedPoly, α, herase]
  have hA1 : nodalPowPuncturedPoly α 2 1 =
      (Polynomial.X - Polynomial.C 0) ^ 2 * (Polynomial.X - Polynomial.C 2) ^ 2 := by
    have herase : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    simp [nodalPowPuncturedPoly, α, herase]
  have hA2 : nodalPowPuncturedPoly α 2 2 =
      (Polynomial.X - Polynomial.C 0) ^ 2 * (Polynomial.X - Polynomial.C 1) ^ 2 := by
    have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    simp [nodalPowPuncturedPoly, α, herase]
  have hinv4 : (4 : ZMod 5)⁻¹ = 4 := inv_eq_of_mul_eq_one_left (by decide)
  have hcol0 : ∀ j : Fin 3,
      ratHasseDerivAt 0 (α j) 1 (nodalPowPuncturedPoly α 2 j) = ![4, 1, 4] j := by
    intro j
    rw [ratHasseDerivAt_zero_eq _ _ _ (nodalPowPuncturedPoly_eval_ne_zero hα 2 j)]
    fin_cases j <;>
      simp only [hA0, hA1, hA2, α, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] <;>
      norm_num <;> simp only [hinv4]
  have hcol1 : ∀ j : Fin 3,
      ratHasseDerivAt 1 (α j) 1 (nodalPowPuncturedPoly α 2 j) = ![2, 0, 3] j := by
    intro j
    rw [ratHasseDerivAt_one_eq _ _ _ (nodalPowPuncturedPoly_eval_ne_zero hα 2 j)]
    fin_cases j <;>
      simp only [hA0, hA1, hA2, α, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Polynomial.hasseDeriv_one,
        Polynomial.derivative_one, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        Nat.cast_ofNat, Polynomial.eval_zero, Polynomial.eval_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] <;>
      norm_num <;> simp only [hinv4] <;> decide
  have hcol0X : ∀ j : Fin 3,
      ratHasseDerivAt 0 (α j) Polynomial.X (nodalPowPuncturedPoly α 2 j) = ![0, 1, 3] j := by
    intro j
    rw [ratHasseDerivAt_zero_eq _ _ _ (nodalPowPuncturedPoly_eval_ne_zero hα 2 j)]
    fin_cases j <;>
      simp only [hA0, hA1, hA2, α, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C] <;>
      norm_num; simp only [hinv4]; decide
  have hcol1X : ∀ j : Fin 3,
      ratHasseDerivAt 1 (α j) Polynomial.X (nodalPowPuncturedPoly α 2 j) = ![4, 1, 0] j := by
    intro j
    rw [ratHasseDerivAt_one_eq _ _ _ (nodalPowPuncturedPoly_eval_ne_zero hα 2 j)]
    fin_cases j <;>
      simp only [hA0, hA1, hA2, α, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Polynomial.hasseDeriv_one,
        Polynomial.derivative_X, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_C, Nat.cast_ofNat, Polynomial.eval_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] <;>
      norm_num <;> simp only [hinv4]; decide
  have hW1 : hrsDualEvalLinearMap α ex2V 2 g₁ = W₁ := by
    ext i j; fin_cases i <;> simp [hrsDualEvalLinearMap_apply, ex2V, g₁, W₁, hcol0, hcol1]
  have hW2 : hrsDualEvalLinearMap α ex2V 2 g₂ = W₂ := by
    ext i j; fin_cases i <;> simp [hrsDualEvalLinearMap_apply, ex2V, g₂, W₂, hcol0X, hcol1X]
  refine ⟨hW1, hW2, ?_, ?_⟩
  · rw [matrixEuclideanDual_hrsCode hα ex2V (by decide), hrsDualEvalCode]; exact ⟨g₁, hW1⟩
  · rw [matrixEuclideanDual_hrsCode hα ex2V (by decide), hrsDualEvalCode]; exact ⟨g₂, hW2⟩

/-- **Example 2 (Primal generators and explicit dual span)**: verifies the four primal
generator matrices `M(1), M(x), M(x^2), M(x^3)` and shows
`C^⊥ = span_{𝔽_5} {W(1), W(x)}`. -/
theorem example2_primal_and_dual_span :
    let α : Fin 3 → ZMod 5 := ![0, 1, 2]
    let f₀ : Polynomial.degreeLT (ZMod 5) 4 :=
      ⟨1, by rw [Polynomial.mem_degreeLT, Polynomial.degree_one]; decide⟩
    let f₁ : Polynomial.degreeLT (ZMod 5) 4 :=
      ⟨Polynomial.X, by rw [Polynomial.mem_degreeLT, Polynomial.degree_X]; decide⟩
    let f₂ : Polynomial.degreeLT (ZMod 5) 4 :=
      ⟨Polynomial.X ^ 2, by rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; decide⟩
    let f₃ : Polynomial.degreeLT (ZMod 5) 4 :=
      ⟨Polynomial.X ^ 3, by rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; decide⟩
    let M₀ : Matrix (Fin 2) (Fin 3) (ZMod 5) := Matrix.of ![![1, 1, 1], ![0, 0, 0]]
    let M₁ : Matrix (Fin 2) (Fin 3) (ZMod 5) := Matrix.of ![![0, 1, 2], ![1, 1, 1]]
    let M₂ : Matrix (Fin 2) (Fin 3) (ZMod 5) := Matrix.of ![![0, 1, 4], ![0, 2, 4]]
    let M₃ : Matrix (Fin 2) (Fin 3) (ZMod 5) := Matrix.of ![![0, 1, 3], ![0, 3, 2]]
    let W₁ : Matrix (Fin 2) (Fin 3) (ZMod 5) := Matrix.of ![![2, 0, 3], ![4, 1, 4]]
    let W₂ : Matrix (Fin 2) (Fin 3) (ZMod 5) := Matrix.of ![![4, 1, 0], ![0, 1, 3]]
    hrsEvalLinearMap α ex2V 4 f₀ = M₀ ∧
      hrsEvalLinearMap α ex2V 4 f₁ = M₁ ∧
      hrsEvalLinearMap α ex2V 4 f₂ = M₂ ∧
      hrsEvalLinearMap α ex2V 4 f₃ = M₃ ∧
      matrixEuclideanDual (hrsCode α ex2V 4) = Submodule.span (ZMod 5) {W₁, W₂} := by
  intro α f₀ f₁ f₂ f₃ M₀ M₁ M₂ M₃ W₁ W₂
  have hM0 : hrsEvalLinearMap α ex2V 4 f₀ = M₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hrsEvalLinearMap_apply, ex2V, α, f₀, M₀]
  have hM1 : hrsEvalLinearMap α ex2V 4 f₁ = M₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hrsEvalLinearMap_apply, ex2V, α, f₁, M₁]
  have hM2 : hrsEvalLinearMap α ex2V 4 f₂ = M₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> rw [hrsEvalLinearMap_apply] <;>
      dsimp [ex2V, α, f₂, M₂] <;>
      simp only [hyperderiv_zero, hyperderiv_one, Polynomial.derivative_X_pow, Nat.cast_ofNat,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        one_mul] <;> decide
  have hM3 : hrsEvalLinearMap α ex2V 4 f₃ = M₃ := by
    ext i j; fin_cases i <;> fin_cases j <;> rw [hrsEvalLinearMap_apply] <;>
      dsimp [ex2V, α, f₃, M₃] <;>
      simp only [hyperderiv_zero, hyperderiv_one, Polynomial.derivative_X_pow, Nat.cast_ofNat,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        one_mul] <;> decide
  obtain ⟨hW1, hW2, hW1_mem, hW2_mem⟩ := example2_dual_generators
  refine ⟨hM0, hM1, hM2, hM3, le_antisymm ?_ ?_⟩
  · have hα : Function.Injective α := by decide
    rw [matrixEuclideanDual_hrsCode hα ex2V (by decide), hrsDualEvalCode]
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    let g₁ : Polynomial.degreeLT (ZMod 5) 2 :=
      ⟨1, by rw [Polynomial.mem_degreeLT, Polynomial.degree_one]; decide⟩
    let g₂ : Polynomial.degreeLT (ZMod 5) 2 :=
      ⟨Polynomial.X, by rw [Polynomial.mem_degreeLT, Polynomial.degree_X]; decide⟩
    have hdeg_eq : (⟨g, hg⟩ : Polynomial.degreeLT (ZMod 5) 2) =
        g.coeff 0 • g₁ + g.coeff 1 • g₂ := by
      apply Subtype.ext; ext n; rcases n with _ | _ | n
      · simp [g₁, g₂]
      · simp [g₁, g₂, Polynomial.coeff_one]
      · have hg_lt2 : g.natDegree < 2 := by
          by_cases hg0 : g = 0
          · simp [hg0]
          · exact (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg)
        simp [g₁, g₂, Polynomial.coeff_one, Polynomial.coeff_X,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 2)]
    rw [hdeg_eq, map_add, map_smul, map_smul, hW1, hW2]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · exact Submodule.span_le.mpr
      (Set.insert_subset_iff.mpr ⟨hW1_mem, Set.singleton_subset_iff.mpr hW2_mem⟩)

end Example2

/-! ### Row-reversal operator and full-field Euclidean duality (Corollary 9 & Example 3) -/

section FullFieldDuality

variable {F : Type*} [Field F]

/-- The row-reversal operator `Rev : Matrix (Fin s) (Fin r) F → Matrix (Fin s) (Fin r) F`
sending `(a_{i, j})` to `(a_{s - 1 - i, j})`. -/
def rowRev {s r : ℕ} (A : Matrix (Fin s) (Fin r) F) : Matrix (Fin s) (Fin r) F :=
  Matrix.of fun i j ↦ A (Fin.rev i) j

omit [Field F] in
/-- Entry formula for `rowRev`. -/
@[simp, grind =]
theorem rowRev_apply {s r : ℕ} (A : Matrix (Fin s) (Fin r) F) (i : Fin s) (j : Fin r) :
    rowRev A i j = A (Fin.rev i) j := (rfl)

omit [Field F] in
/-- `rowRev` is an involution. -/
@[simp]
theorem rowRev_rowRev {s r : ℕ} (A : Matrix (Fin s) (Fin r) F) :
    rowRev (rowRev A) = A := by
  ext i j
  simp

/-- Bundled `F`-linear involution
`rowRevLinearEquiv : Matrix (Fin s) (Fin r) F ≃ₗ[F] Matrix (Fin s) (Fin r) F`. -/
def rowRevLinearEquiv (s r : ℕ) :
    Matrix (Fin s) (Fin r) F ≃ₗ[F] Matrix (Fin s) (Fin r) F where
  toFun := rowRev
  invFun := rowRev
  left_inv := rowRev_rowRev
  right_inv := rowRev_rowRev
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem rowRevLinearEquiv_apply {s r : ℕ} (A : Matrix (Fin s) (Fin r) F) :
    rowRevLinearEquiv s r A = rowRev A := (rfl)

@[simp]
theorem rowRevLinearEquiv_symm_apply {s r : ℕ} (A : Matrix (Fin s) (Fin r) F) :
    (rowRevLinearEquiv s r).symm A = rowRev A := (rfl)

/-- Row-reversed dual multiplier matrix `V^⊥` with entries
`v^⊥_{i, j} = (-1)^s / v_{s - 1 - i, j}`. -/
noncomputable def dualRevMultiplier {s r : ℕ} (V : Matrix (Fin s) (Fin r) Fˣ) :
    Matrix (Fin s) (Fin r) Fˣ :=
  Matrix.of fun i j ↦
    Units.mk0 ((-1 : F) ^ s) (pow_ne_zero s (neg_ne_zero.mpr one_ne_zero)) * (V (Fin.rev i) j)⁻¹

@[simp]
theorem coe_dualRevMultiplier {s r : ℕ} (V : Matrix (Fin s) (Fin r) Fˣ) (i : Fin s) (j : Fin r) :
    (dualRevMultiplier V i j : F) = (-1 : F) ^ s * ((V (Fin.rev i) j)⁻¹ : F) := by
  simp [dualRevMultiplier]

private lemma taylor_nodalPowPuncturedPoly_fullField [Fintype F] {q : ℕ}
    (hq : Fintype.card F = q) {α : Fin q → F} (hα : Function.Bijective α)
    (s : ℕ) (j : Fin q) :
    (nodalPowPuncturedPoly α s j).taylor (α j) =
      Polynomial.C ((-1 : F) ^ s) * (1 - Polynomial.X ^ (q - 1)) ^ s := by
  classical
  have hq_pos : 1 < q := hq ▸ Fintype.one_lt_card
  have hprod_units : (∏ c ∈ (Finset.univ : Finset F).erase 0, (Polynomial.X - Polynomial.C c)) =
      Polynomial.X ^ (q - 1) - 1 := by
    let P : F[X] := ∏ c ∈ (Finset.univ : Finset F).erase 0, (Polynomial.X - Polynomial.C c)
    let Q : F[X] := Polynomial.X ^ (q - 1) - 1
    have hP_monic : P.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C c
    have hQ_monic : Q.Monic := Polynomial.monic_X_pow_sub_C _ (by omega : q - 1 ≠ 0)
    have hP_deg : P.natDegree = q - 1 := by
      dsimp only [P]
      rw [Polynomial.natDegree_prod _ _ fun c _ ↦ Polynomial.X_sub_C_ne_zero c]
      simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), hq]
    have hQ_deg : Q.natDegree = q - 1 := by
      rw [show Q = Polynomial.X ^ (q - 1) - Polynomial.C 1 by simp [Q],
        Polynomial.natDegree_X_pow_sub_C]
    have hcop : Set.Pairwise (((Finset.univ : Finset F).erase 0 : Finset F) : Set F)
        fun c₁ c₂ ↦
          IsCoprime (Polynomial.X - Polynomial.C c₁) (Polynomial.X - Polynomial.C c₂) := by
      intro c₁ _ c₂ _ hne
      refine ⟨Polynomial.C ((c₂ - c₁)⁻¹), -Polynomial.C ((c₂ - c₁)⁻¹), ?_⟩
      have hsub : (Polynomial.X - Polynomial.C c₁ : F[X]) -
          (Polynomial.X - Polynomial.C c₂) = Polynomial.C (c₂ - c₁) := by
        rw [map_sub]; ring
      calc
        Polynomial.C ((c₂ - c₁)⁻¹) * (Polynomial.X - Polynomial.C c₁) +
            -Polynomial.C ((c₂ - c₁)⁻¹) * (Polynomial.X - Polynomial.C c₂) =
            Polynomial.C ((c₂ - c₁)⁻¹) *
              ((Polynomial.X - Polynomial.C c₁) - (Polynomial.X - Polynomial.C c₂)) := by ring
        _ = 1 := by
            rw [hsub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), map_one]
    have hP_dvd_Q : P ∣ Q := by
      refine Finset.prod_dvd_of_coprime hcop fun c hc ↦ ?_
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      dsimp only [Q]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      let u : Fˣ := Units.mk0 c hc0
      have hcard_u : Fintype.card Fˣ = q - 1 := by rw [Fintype.card_units, hq]
      have hu_pow : u ^ (q - 1) = 1 := hcard_u ▸ pow_card_eq_one
      have hc_pow : c ^ (q - 1) = 1 := congrArg Units.val hu_pow
      rw [hc_pow, sub_self]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_monic hQ_monic hP_dvd_Q
      (by omega)).symm
  have hshift_prod : (nodalPowPuncturedPoly α s j).taylor (α j) =
      (∏ c ∈ (Finset.univ : Finset F).erase 0, (Polynomial.X - Polynomial.C c)) ^ s := by
    dsimp only [nodalPowPuncturedPoly]
    rw [Polynomial.taylor_apply, Polynomial.prod_comp, ← Finset.prod_pow]
    refine Finset.prod_bij (fun (l : Fin q) _ ↦ α l - α j) ?_ ?_ ?_ ?_
    · intro l hl
      have hne : l ≠ j := (Finset.mem_erase.mp hl).1
      exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (hα.1.ne hne), Finset.mem_univ _⟩
    · intro l₁ _ l₂ _ heq
      exact hα.1 (sub_left_inj.mp heq)
    · intro c hc
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      obtain ⟨l, hl⟩ := hα.2 (c + α j)
      refine ⟨l, Finset.mem_erase.mpr ⟨fun hlj ↦ hc0 (by
        rw [hlj] at hl
        exact add_right_cancel (b := α j) (by simpa using hl.symm)), Finset.mem_univ _⟩, ?_⟩
      rw [hl, add_sub_cancel_right]
    · intro l _
      rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
      congr 1
      ring
  rw [hshift_prod, hprod_units]
  have hneg : (Polynomial.X ^ (q - 1) - 1 : F[X]) =
      Polynomial.C (-1) * (1 - Polynomial.X ^ (q - 1)) := by
    simp only [map_neg, map_one]; ring
  rw [hneg, mul_pow, ← map_pow]

private lemma one_sub_X_pow_mul_negBinomSeries (s : ℕ) (hs : 1 ≤ s) :
    (1 - PowerSeries.X : PowerSeries F) ^ s *
      (PowerSeries.mk fun τ : ℕ ↦ (Nat.choose (s + τ - 1) τ : F)) = 1 := by
  induction s, hs using Nat.le_induction with
  | base =>
    rw [pow_one]
    ext τ
    rcases τ with _ | τ
    · simp [PowerSeries.coeff_one]
    · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk,
        ← pow_one (PowerSeries.X : PowerSeries F), PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_mk, PowerSeries.coeff_one]
      simp
  | succ s hs ih =>
    have hstep :
        (1 - PowerSeries.X : PowerSeries F) *
          (PowerSeries.mk fun τ : ℕ ↦ (Nat.choose (s + 1 + τ - 1) τ : F)) =
        PowerSeries.mk fun τ : ℕ ↦ (Nat.choose (s + τ - 1) τ : F) := by
      ext τ
      rcases τ with _ | τ
      · simp
      · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk,
          ← pow_one (PowerSeries.X : PowerSeries F), PowerSeries.coeff_X_pow_mul',
          PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
        have hidx1 : s + 1 + (τ + 1) - 1 = (s + τ) + 1 := by omega
        have hidx2 : s + 1 + τ - 1 = s + τ := by omega
        have hidx3 : s + (τ + 1) - 1 = s + τ := by omega
        rw [hidx1, hidx2, hidx3, Nat.choose_succ_succ (s + τ) τ, Nat.cast_add, add_sub_cancel_left]
    rw [pow_succ, mul_assoc, hstep]
    exact ih

private lemma coeff_one_sub_X_pow_mul (d s a : ℕ) (hd : 0 < d) :
    ((1 - PowerSeries.X ^ d : PowerSeries F) ^ s).coeff a =
      if d ∣ a then ((1 - PowerSeries.X : PowerSeries F) ^ s).coeff (a / d) else 0 := by
  induction s generalizing a with
  | zero =>
    rw [pow_zero, pow_zero, PowerSeries.coeff_one, PowerSeries.coeff_one]
    by_cases hda : d ∣ a
    · obtain ⟨t, rfl⟩ := hda
      have hdiv : d * t / d = t := Nat.mul_div_cancel_left t hd
      simp only [dvd_mul_right, ↓reduceIte, hdiv]
      have hiff : d * t = 0 ↔ t = 0 :=
        ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (by omega), fun h ↦ by simp [h]⟩
      by_cases ht : t = 0
      · subst ht; simp
      · have hne : d * t ≠ 0 := mt hiff.mp ht
        simp [ht, hne]
    · have ha0 : a ≠ 0 := fun h ↦ hda ⟨0, by simp [h]⟩
      simp [hda, ha0]
  | succ s ih =>
    have hX1 : (1 - PowerSeries.X : PowerSeries F) = 1 - PowerSeries.X ^ 1 := by simp
    rw [pow_succ, mul_sub, mul_one, map_sub, mul_comm _ (PowerSeries.X ^ d),
      PowerSeries.coeff_X_pow_mul', pow_succ, hX1, mul_sub, mul_one, map_sub,
      mul_comm _ (PowerSeries.X ^ 1), PowerSeries.coeff_X_pow_mul']
    by_cases hda : d ∣ a
    · obtain ⟨t, rfl⟩ := hda
      have hdiv : d * t / d = t := Nat.mul_div_cancel_left t hd
      simp only [dvd_mul_right, ↓reduceIte, hdiv, ← hX1]
      rcases t with _ | t
      · split_ifs <;> simp_all
      · have hle1 : d ≤ d * (t + 1) := Nat.le_mul_of_pos_right d (by omega)
        have hsub1 : d * (t + 1) - d = d * t := by
          rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]
        have hdiv1 : d * t / d = t := Nat.mul_div_cancel_left t hd
        split_ifs
        · rw [hsub1, Nat.add_sub_cancel, ih (d * (t + 1)), ih (d * t)]
          simp [dvd_mul_right, hdiv, hdiv1]
        · omega
    · simp only [hda, ↓reduceIte]
      split_ifs with hle
      · have hndvd : ¬ d ∣ (a - d) := fun h ↦ hda (by
          obtain ⟨q₀, hq₀⟩ := h
          exact ⟨q₀ + 1, by rw [Nat.mul_add, mul_one]; omega⟩)
        rw [ih a, ih (a - d)]
        simp [hda, hndvd]
      · rw [ih a]
        simp [hda]

/-- **Corollary 9 (Full-field Euclidean dual formula)**: when `A` enumerates the entire finite
field `F` of cardinality `q`, every codeword `W(g)` of `(HRS_k(A, V, s, q))^⊥` has entries
`w_{i, j}(g) = ((-1)^s / v_{i, j}) * ∑_{τ ≤ (s - 1 - i) / (q - 1)} C(s + τ - 1, τ) *
∂^{(s - 1 - i - τ(q - 1))} g(α_j)`. -/
theorem hrsDualEvalLinearMap_fullField_apply [Fintype F] {q : ℕ}
    (hq : Fintype.card F = q) {α : Fin q → F} (hα : Function.Bijective α)
    {s : ℕ} (V : Matrix (Fin s) (Fin q) Fˣ)
    (m : ℕ) (g : Polynomial.degreeLT F m) (i : Fin s) (j : Fin q) :
    hrsDualEvalLinearMap α V m g i j =
      ((V i j)⁻¹ : F) * (-1 : F) ^ s *
        ∑ τ ∈ Finset.range ((s - 1 - i.1) / (q - 1) + 1),
          (Nat.choose (s + τ - 1) τ : F) *
            (hyperderiv (s - 1 - i.1 - τ * (q - 1)) g.1).eval (α j) := by
  have hs : 1 ≤ s := by have := i.isLt; omega
  have hq_pos : 1 < q := hq ▸ Fintype.one_lt_card
  have hq1_pos : 0 < q - 1 := by omega
  rw [hrsDualEvalLinearMap_apply, ratHasseDerivAt_of_eval_ne_zero _ (α j) g.1 _
    (nodalPowPuncturedPoly_eval_ne_zero hα.injective s j)]
  let serInv : PowerSeries F :=
    PowerSeries.mk fun n ↦
      if (q - 1) ∣ n then ((-1 : F) ^ s) * (Nat.choose (s + n / (q - 1) - 1) (n / (q - 1)) : F)
      else 0
  have hmul_one :
      taylorPowerSeriesAlgHom (α j) (nodalPowPuncturedPoly α s j) * serInv = 1 := by
    have htaylor : taylorPowerSeriesAlgHom (α j) (nodalPowPuncturedPoly α s j) =
        PowerSeries.C ((-1 : F) ^ s) * (1 - PowerSeries.X ^ (q - 1)) ^ s := by
      rw [taylorPowerSeriesAlgHom_def, taylor_nodalPowPuncturedPoly_fullField hq hα s j]
      simp
    rw [htaylor]
    have hbase := one_sub_X_pow_mul_negBinomSeries (F := F) s hs
    have hpow_coeff := coeff_one_sub_X_pow_mul (F := F) (q - 1) s (hd := hq1_pos)
    ext n
    rw [PowerSeries.coeff_one (R := F)]
    by_cases hdvd : (q - 1) ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hk_coeff :
          (PowerSeries.C ((-1 : F) ^ s) * (1 - PowerSeries.X ^ (q - 1)) ^ s * serInv).coeff
            ((q - 1) * k) =
          ((-1 : F) ^ s * (-1 : F) ^ s) *
            ((1 - PowerSeries.X : PowerSeries F) ^ s *
              (PowerSeries.mk fun τ : ℕ ↦ (Nat.choose (s + τ - 1) τ : F))).coeff k := by
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.sum_filter_of_ne (p := fun uv : ℕ × ℕ ↦ (q - 1) ∣ uv.1)
          fun uv _ hne ↦ by by_contra h0; simp [hpow_coeff uv.1, h0] at hne]
        symm
        refine Finset.sum_bij (M := F)
          (fun (ab : ℕ × ℕ) (_ : ab ∈ Finset.HasAntidiagonal.antidiagonal k) ↦
            (((q - 1) * ab.1, (q - 1) * ab.2) : ℕ × ℕ)) ?_ ?_ ?_ ?_
        · intro ab hab
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          exact ⟨by rw [← mul_add, hab], dvd_mul_right _ _⟩
        · intro ab₁ _ ab₂ _ h
          have h1 := Nat.eq_of_mul_eq_mul_left hq1_pos (Prod.mk.inj h).1
          have h2 := Nat.eq_of_mul_eq_mul_left hq1_pos (Prod.mk.inj h).2
          ext <;> assumption
        · intro uv huv
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at huv
          obtain ⟨a, ha⟩ := huv.2
          have hdv : (q - 1) ∣ uv.2 := ⟨k - a, by
            have hak : a ≤ k := Nat.le_of_mul_le_mul_left (by omega) hq1_pos
            have : (q - 1) * (k - a) = (q - 1) * k - (q - 1) * a := Nat.mul_sub _ _ _
            omega⟩
          obtain ⟨b, hb⟩ := hdv
          refine ⟨(a, b), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_⟩
          · exact Nat.eq_of_mul_eq_mul_left hq1_pos (by rw [mul_add, ← ha, ← hb, huv.1])
          · exact Prod.ext ha.symm hb.symm
        · intro ab _
          have hd1 : (q - 1) * ab.1 / (q - 1) = ab.1 := Nat.mul_div_cancel_left ab.1 hq1_pos
          have hd2 : (q - 1) * ab.2 / (q - 1) = ab.2 := Nat.mul_div_cancel_left ab.2 hq1_pos
          simp only [hpow_coeff, serInv, PowerSeries.coeff_mk, dvd_mul_right, ↓reduceIte, hd1, hd2]
          ring
      rw [hk_coeff, hbase, PowerSeries.coeff_one (R := F)]
      have hiff0 : (q - 1) * k = 0 ↔ k = 0 :=
        ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (by omega), fun h ↦ by simp [h]⟩
      by_cases hk0 : k = 0
      · subst hk0
        simp only [mul_zero, ↓reduceIte, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
          mul_one]
      · have hne0 : (q - 1) * k ≠ 0 := mt hiff0.mp hk0
        simp [hk0, hne0]
    · have hn0 : n ≠ 0 := fun h ↦ hdvd ⟨0, by simp [h]⟩
      split_ifs with hn0_if
      · exact absurd hn0_if hn0
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
      have hzero_sum :
          (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal n,
            ((1 - PowerSeries.X ^ (q - 1) : PowerSeries F) ^ s).coeff uv.1 *
              serInv.coeff uv.2) = 0 := by
        refine Finset.sum_eq_zero fun uv huv ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        by_cases hdu : (q - 1) ∣ uv.1
        · have hdv : ¬ (q - 1) ∣ uv.2 := fun hdv ↦ hdvd (huv ▸ dvd_add hdu hdv)
          simp [serInv, PowerSeries.coeff_mk, hdv]
        · simp [hpow_coeff uv.1, hdu]
      rw [hzero_sum, mul_zero]
  have hser_eq :
      regularSeriesAt (α j) g.1 (nodalPowPuncturedPoly α s j)
        (nodalPowPuncturedPoly_eval_ne_zero hα.injective s j) =
      taylorPowerSeriesAlgHom (α j) g.1 * serInv := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [PowerSeries.coe_mul, coe_regularSeriesAt, div_eq_mul_inv, map_mul, map_inv₀,
      laurentAt_algebraMap]
    congr 1
    refine inv_eq_of_mul_eq_one_right ?_
    rw [laurentAt_algebraMap, ← PowerSeries.coe_mul, hmul_one, PowerSeries.coe_one]
  rw [hser_eq, PowerSeries.coeff_mul]
  calc
    ((V i j)⁻¹ : F) *
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (s - 1 - i.1),
          (taylorPowerSeriesAlgHom (α j) g.1).coeff ab.1 * serInv.coeff ab.2 =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (s - 1 - i.1),
        ((V i j)⁻¹ : F) *
          ((taylorPowerSeriesAlgHom (α j) g.1).coeff ab.1 * serInv.coeff ab.2) :=
      Finset.mul_sum _ _ _
    _ = ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal (s - 1 - i.1)).filter
          (fun ab : ℕ × ℕ ↦ (q - 1) ∣ ab.2),
          ((V i j)⁻¹ : F) *
            ((taylorPowerSeriesAlgHom (α j) g.1).coeff ab.1 * serInv.coeff ab.2) := by
      rw [← Finset.sum_filter_of_ne (p := fun ab : ℕ × ℕ ↦ (q - 1) ∣ ab.2)
        fun ab _ hne ↦ by by_contra h0; simp [serInv, PowerSeries.coeff_mk, h0] at hne]
    _ = ∑ τ ∈ Finset.range ((s - 1 - i.1) / (q - 1) + 1),
          ((V i j)⁻¹ : F) * (-1 : F) ^ s *
            ((Nat.choose (s + τ - 1) τ : F) *
              (hyperderiv (s - 1 - i.1 - τ * (q - 1)) g.1).eval (α j)) := by
      refine (Finset.sum_bij (fun (τ : ℕ) (_ : τ ∈ Finset.range ((s - 1 - i.1) / (q - 1) + 1)) ↦
          (s - 1 - i.1 - τ * (q - 1), τ * (q - 1))) ?_ ?_ ?_ ?_).symm
      · intro τ hτ
        have hτ_le : τ ≤ (s - 1 - i.1) / (q - 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
        have hprod_le : τ * (q - 1) ≤ s - 1 - i.1 :=
          (Nat.mul_le_mul_right _ hτ_le).trans (Nat.div_mul_le_self _ _)
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, dvd_mul_left _ _⟩
      · intro τ₁ _ τ₂ _ h; exact Nat.eq_of_mul_eq_mul_right hq1_pos (Prod.mk.inj h).2
      · intro ab hab
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hab
        obtain ⟨τ, hτ⟩ := hab.2
        have hτ_le : τ ≤ (s - 1 - i.1) / (q - 1) :=
          (Nat.le_div_iff_mul_le hq1_pos).mpr (by rw [mul_comm, ← hτ]; omega)
        refine ⟨τ, Finset.mem_range.mpr (Nat.lt_succ_of_le hτ_le), Prod.ext ?_ ?_⟩
        · change s - 1 - i.1 - τ * (q - 1) = ab.1; rw [mul_comm (q - 1) τ] at hτ; omega
        · change τ * (q - 1) = ab.2; rw [mul_comm, hτ]
      · intro τ _
        simp only [serInv, PowerSeries.coeff_mk, dvd_mul_left, ↓reduceIte,
          Nat.mul_div_cancel τ hq1_pos, taylorPowerSeriesAlgHom_coeff, ← hyperderiv_def]
        ring
    _ = ((V i j)⁻¹ : F) * (-1 : F) ^ s *
          ∑ τ ∈ Finset.range ((s - 1 - i.1) / (q - 1) + 1),
            (Nat.choose (s + τ - 1) τ : F) *
              (hyperderiv (s - 1 - i.1 - τ * (q - 1)) g.1).eval (α j) :=
      (Finset.mul_sum _ _ _).symm

/-- **Corollary 9 (Full-field Euclidean dual, general `s`)**: when `A` enumerates the entire
finite field `F` of cardinality `q`, `C^⊥ = { W(g) : g ∈ F[X]_{< s * q - k} }` with the
explicit `τ`-sum formula for every entry `w_{i, j}(g)`. -/
theorem matrixEuclideanDual_hrsCode_fullField [Fintype F] {q : ℕ}
    (hq : Fintype.card F = q) {α : Fin q → F} (hα : Function.Bijective α)
    {s : ℕ} (V : Matrix (Fin s) (Fin q) Fˣ) {k : ℕ} (hk : k ≤ q * s) :
    matrixEuclideanDual (hrsCode α V k) = hrsDualEvalCode α V (s * q - k) ∧
      ∀ (g : Polynomial.degreeLT F (s * q - k)) (i : Fin s) (j : Fin q),
        hrsDualEvalLinearMap α V (s * q - k) g i j =
          ((V i j)⁻¹ : F) * (-1 : F) ^ s *
            ∑ τ ∈ Finset.range ((s - 1 - i.1) / (q - 1) + 1),
              (Nat.choose (s + τ - 1) τ : F) *
                (hyperderiv (s - 1 - i.1 - τ * (q - 1)) g.1).eval (α j) :=
  ⟨by rw [matrixEuclideanDual_hrsCode hα.injective V hk, Nat.mul_comm],
    fun g i j ↦ hrsDualEvalLinearMap_fullField_apply hq hα V (s * q - k) g i j⟩

/-- **Corollary 9 (Low-multiplicity full-field specialization, `s < q`)**: when `A` enumerates `F`
of cardinality `q` and `1 ≤ s < q`, only the `τ = 0` term survives in `hrsDualEvalLinearMap`:
`w_{i, j}(g) = ((-1)^s / v_{i, j}) * ∂^{(s - 1 - i)} g(α_j)`. -/
theorem hrsDualEvalLinearMap_fullField_of_lt_apply [Fintype F] {q : ℕ}
    (hq : Fintype.card F = q) {α : Fin q → F} (hα : Function.Bijective α)
    {s : ℕ} (hs1 : 1 ≤ s) (hsq : s < q) (V : Matrix (Fin s) (Fin q) Fˣ)
    (m : ℕ) (g : Polynomial.degreeLT F m) (i : Fin s) (j : Fin q) :
    hrsDualEvalLinearMap α V m g i j =
      ((V i j)⁻¹ : F) * (-1 : F) ^ s * (hyperderiv (s - 1 - i.1) g.1).eval (α j) := by
  rw [hrsDualEvalLinearMap_fullField_apply hq hα V m g i j]
  have hdiv0 : (s - 1 - i.1) / (q - 1) = 0 := Nat.div_eq_of_lt (by omega)
  simp [hdiv0]

/-- **Corollary 9 (`C^⊥ = Rev(HRS_{sq - k}(A, V^⊥, s, q))` for `s < q`)**: when `A` enumerates the
entire finite field `F` of cardinality `q` and `s < q`, the Euclidean dual of
`HRS_k(A, V, s, q)` is the row-reversal of `HRS_{sq - k}(A, V^⊥, s, q)`. -/
theorem matrixEuclideanDual_hrsCode_fullField_of_lt [Fintype F] {q : ℕ}
    (hq : Fintype.card F = q) {α : Fin q → F} (hα : Function.Bijective α)
    {s : ℕ} (hsq : s < q) (V : Matrix (Fin s) (Fin q) Fˣ)
    {k : ℕ} (hk : k ≤ q * s) :
    matrixEuclideanDual (hrsCode α V k) =
      (hrsCode α (dualRevMultiplier V) (s * q - k)).map (rowRevLinearEquiv s q).toLinearMap := by
  by_cases hs0 : s = 0
  · subst hs0
    have hsub : Subsingleton (Matrix (Fin 0) (Fin q) F) := inferInstance
    exact Subsingleton.elim _ _
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
  have hcomm : q * s - k = s * q - k := by rw [Nat.mul_comm]
  rw [matrixEuclideanDual_hrsCode hα.injective V hk, hcomm, hrsDualEvalCode,
    LinearMap.range_eq_map]
  ext M
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_hrsCode]
  constructor
  · rintro ⟨g, _, rfl⟩
    refine ⟨rowRev (hrsDualEvalLinearMap α V (s * q - k) g),
      ⟨g.1, g.2, fun i j ↦ ?_⟩, ?_⟩
    · have hrev_idx : s - 1 - (Fin.rev i).1 = i.1 := by rw [Fin.val_rev]; omega
      rw [rowRev_apply, hrsDualEvalLinearMap_fullField_of_lt_apply hq hα hs1 hsq,
        coe_dualRevMultiplier, hrev_idx]
      ring
    · rw [rowRevLinearEquiv_apply, rowRev_rowRev]
  · rintro ⟨N, ⟨g, hg, hN⟩, rfl⟩
    refine ⟨⟨g, hg⟩, trivial, ?_⟩
    ext i j
    rw [rowRevLinearEquiv_apply, rowRev_apply,
      hrsDualEvalLinearMap_fullField_of_lt_apply hq hα hs1 hsq,
      ← hN (Fin.rev i) j, coe_dualRevMultiplier, Fin.rev_rev, Fin.val_rev, ← Nat.sub_sub,
      Nat.sub_right_comm]
    ring

end FullFieldDuality

/-! ### Example 3 (`𝔽_3`, `s = 2`, `k = 3`, `r = 3`): full-field reverse-order duality -/

section Example3ZMod3

/-- The full-field enumeration `α = (0, 1, 2)` of `ZMod 3`. -/
def ex3Alpha : Fin 3 → ZMod 3
  | 0 => 0
  | 1 => 1
  | 2 => 2

/-- All-one multiplier matrix `V ∈ (ZMod 3ˣ)^{2 × 3}` for Example 3. -/
def ex3V : Matrix (Fin 2) (Fin 3) (ZMod 3)ˣ := fun _ _ ↦ 1

private lemma ex3Alpha_bijective : Function.Bijective ex3Alpha := by
  refine ⟨fun i j h ↦ ?_, fun y ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · fin_cases y <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

/-- **Example 3**: over `𝔽_3` with `s = 2`, `k = 3`, `r = 3`, `A = {0, 1, 2}`, and `V = 1`, the
Euclidean dual of `HRS_3(A, V, 2, 3)` equals `Rev(HRS_3(A, V, 2, 3))` (since `(-1)^2 = 1` in `𝔽_3`,
`V^⊥ = V`). -/
theorem example3_fullFieldDual_zmod3 :
    matrixEuclideanDual (hrsCode ex3Alpha ex3V 3) =
      (hrsCode ex3Alpha ex3V 3).map (rowRevLinearEquiv 2 3).toLinearMap := by
  have hdual :=
    matrixEuclideanDual_hrsCode_fullField_of_lt (F := ZMod 3) (q := 3) (ZMod.card 3)
      ex3Alpha_bijective (by decide : 2 < 3) ex3V (by decide : 3 ≤ 3 * 2)
  have hV : dualRevMultiplier ex3V = ex3V := by ext i j; simp [dualRevMultiplier, ex3V]
  rw [hV] at hdual
  simpa using hdual

end Example3ZMod3

end Papers.arxiv_2607_19905
