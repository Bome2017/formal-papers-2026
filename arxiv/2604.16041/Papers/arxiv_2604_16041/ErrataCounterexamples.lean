module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Alejandro Varela, "Best
   approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials",
   arXiv:2604.16041, https://arxiv.org/abs/2604.16041. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16041.Examples
public import Papers.arxiv_2604_16041.MinimalitySubdifferential

import Mathlib.Analysis.Convex.Between
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Errata Counterexamples on Genuine Carriers

Lean counterexamples verifying the statement discrepancies documented in
`README.md#formalization-notes` for `arXiv:2604.16041`
(*Best approximants relative to a $C^*$-subalgebra, joint numerical range and subdifferentials* by
Tamara Bottazzi and Alejandro Varela). All counterexamples are constructed on genuine
`NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)`, `IsOrthonormalHermitianBasis`, Hermitian matrices, and
subspaces satisfying every standing and local hypothesis of the corresponding source statement.

## Main declarations

- **Lemma 1(2) (`\label{lema properties of ms}`)**: `e1Subalgebra`, `e1Basis`,
  `erratum_lemma1_item2`.
- **Proposition 1(5)–(6) and Remark (`\label{prop 1}`)**: `scalarFin2Algebra`, `scalarFin2Basis`,
  `erratum_prop1_item5`, `erratum_prop1_item6`, `diagTwoZeroAlgebra`, `diagTwoZeroBasis`,
  `e4SubspaceS`, `erratum_prop1_remark_not_isExtreme`.
- **Proposition 3(1)–(3) (`\label{eq subdif norma -eig matrix}`)**:
  `erratum_prop3_item1_selfAdjoint`, `erratum_prop3_item1_affine`, `e6A₀`, `e6A₀_def`,
  `erratum_prop3_item2`, `e7A₀`, `e7A₀_def`, `erratum_prop3_item3`.
- **Theorem 4 (`\label{teo equiv subdif, momentos, etc para matrices}`)**:
  `erratum_thm4_nonunital`, `erratum_thm4_unital_convex_min`.
- **Section 4 Examples 1–3**: `erratum_ex1_density`, `erratum_ex1_orth`, `erratum_ex2_density`,
  `erratum_ex3_coord6_sign`, `erratum_ex3_coord6_eval`, `erratum_ex3_printed_matrix_eq`,
  `erratum_ex3_not_minimal`.

## Source correspondence

Corresponds to `JNR_general_10_unificado.tex`:
- Section 2: Lemma 1(2), Proposition 1(5)–(6), and the Remark following Proposition 1.
- Section 3: Proposition 3(1)–(3) and Theorem 4.
- Section 4: Examples 1, 2 (`\label{quantum ex}`), and 3.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2604_16041

section Helpers

private lemma inv_sqrt2_mul_inv_sqrt2_C :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt2_sq_R : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma norm_inv_sqrt2_C_sq : ‖((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

private lemma norm_eq_one_of_sq {E : Type*} [NormedAddCommGroup E] {v : E}
    (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 := by
  nlinarith [norm_nonneg v]

private lemma inv_sqrt2_ne_one : ((Real.sqrt 2)⁻¹ : ℝ) ≠ 1 := by
  intro h
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h
  rw [inv_sqrt2_sq_R] at hsq
  norm_num at hsq

private lemma re_dotProduct_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ι) :
    (⟪EuclideanSpace.single k (1 : ℂ),
      A.toEuclideanLin (EuclideanSpace.single k (1 : ℂ))⟫_ℂ).re = (A k k).re := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, toLpLin_apply, PiLp.toLp_apply,
    mulVec, dotProduct]
  simp

end Helpers

/-! ### 1. Lemma 1(2) Counterexample -/

section ErratumLemmaOne

/-- The non-unital subalgebra `ℂ · E₀₀` inside `Matrix (Fin 2) (Fin 2) ℂ`. -/
def e1Subalgebra : NonUnitalStarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {B | B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 1 1 = 0}
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2.1, hA.2.2,
      hB.1, hB.2.1, hB.2.2, mul_zero, zero_mul, add_zero, and_self]
  add_mem' {A B} hA hB := by simp [hA.1, hA.2.1, hA.2.2, hB.1, hB.2.1, hB.2.2]
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' c {A} hA := by simp [hA.1, hA.2.1, hA.2.2]
  star_mem' {A} hA := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hA.1, hA.2.1, hA.2.2]

/-- Definitional unfolding of `e1Subalgebra`. -/
theorem e1Subalgebra_def :
    (e1Subalgebra : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      {B | B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 1 1 = 0} := by rfl

@[simp, grind =]
theorem mem_e1Subalgebra_iff {B : Matrix (Fin 2) (Fin 2) ℂ} :
    B ∈ e1Subalgebra ↔ B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 1 1 = 0 := by rfl

/-- Single-element orthonormal Hermitian basis `![E₀₀]` of `e1Subalgebra`. -/
def e1Basis : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := ![Matrix.single 0 0 1]

/-- Definitional unfolding of `e1Basis`. -/
theorem e1Basis_def : e1Basis = ![Matrix.single 0 0 (1 : ℂ)] := by rfl

@[simp, grind =]
theorem e1Basis_apply (k : Fin 1) (i j : Fin 2) :
    e1Basis k i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  fin_cases k
  fin_cases i <;> fin_cases j <;> simp [e1Basis]

/-- `e1Basis` is an orthonormal Hermitian basis of `e1Subalgebra`. -/
theorem isOrthonormalHermitianBasis_e1Basis :
    IsOrthonormalHermitianBasis e1Subalgebra e1Basis := by
  rw [IsOrthonormalHermitianBasis_def]
  refine ⟨fun k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_, fun X hX ↦ ?_⟩
  · ext i j
    fin_cases k; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  · fin_cases j; fin_cases k
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [mem_e1Subalgebra_iff]
    refine ⟨by simp, by simp, by simp⟩
  · rw [mem_e1Subalgebra_iff] at hX
    have hXeq : X = X 0 0 • e1Basis 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hX.1, hX.2.1, hX.2.2]
    rw [hXeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- **E1 (Lemma 1(2))**: in `M₂(ℂ)` with `ℬ = ℂ · E₀₀` and `S = ⊤`, there exist `x ∈ S` and
`C ∈ ℬ` with `C x ≠ 0`, yet `0 ∈ m_S`. -/
theorem erratum_lemma1_item2 :
    IsOrthonormalHermitianBasis e1Subalgebra e1Basis ∧
      0 < Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) ∧
      (∃ x ∈ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
        ∃ C ∈ e1Subalgebra, C.toEuclideanLin x ≠ 0) ∧
      (0 : Fin 1 → ℝ) ∈ subspaceMoment (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) e1Basis := by
  refine ⟨isOrthonormalHermitianBasis_e1Basis, ?_, ?_, ?_⟩
  · simp
  · refine ⟨EuclideanSpace.single (0 : Fin 2) 1, Submodule.mem_top,
      e1Basis 0, isOrthonormalHermitianBasis_e1Basis.mem 0, fun h0 ↦ ?_⟩
    have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
    simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, e1Basis_apply,
      PiLp.ofLp_single, Pi.single_apply, PiLp.zero_apply] at hcoord
    norm_num at hcoord
  · rw [subspaceMoment_eq_image_subspaceDensityMatrices]
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
    refine ⟨rankOneDensity e₁, rankOneDensity_mem_subspaceDensityMatrices Submodule.mem_top
      (by simp [e₁]), ?_⟩
    ext k
    obtain rfl := Fin.eq_zero k
    rw [coordProjMap_apply, Pi.zero_apply, re_trace_rankOneDensity_mul, re_dotProduct_single]
    simp

end ErratumLemmaOne

/-! ### 2. Proposition 1(5), Proposition 1(6), and Remark Counterexamples -/

section ErratumPropOne

/-- The unital `C^*`-subalgebra `ℂ · I₂` inside `Matrix (Fin 2) (Fin 2) ℂ`. -/
def scalarFin2Algebra : NonUnitalStarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {B | B 0 0 = B 1 1 ∧ B 0 1 = 0 ∧ B 1 0 = 0}
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2.1, hA.2.2,
      hB.1, hB.2.1, hB.2.2, mul_zero, zero_mul, add_zero, zero_add, and_self]
  add_mem' {A B} hA hB := by simp [hA.1, hA.2.1, hA.2.2, hB.1, hB.2.1, hB.2.2]
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' c {A} hA := by simp [hA.1, hA.2.1, hA.2.2]
  star_mem' {A} hA := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hA.1, hA.2.1, hA.2.2]

/-- Definitional unfolding of `scalarFin2Algebra`. -/
theorem scalarFin2Algebra_def :
    (scalarFin2Algebra : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      {B | B 0 0 = B 1 1 ∧ B 0 1 = 0 ∧ B 1 0 = 0} := by rfl

@[simp, grind =]
theorem mem_scalarFin2Algebra_iff {B : Matrix (Fin 2) (Fin 2) ℂ} :
    B ∈ scalarFin2Algebra ↔ B 0 0 = B 1 1 ∧ B 0 1 = 0 ∧ B 1 0 = 0 := by rfl

/-- The identity matrix belongs to `scalarFin2Algebra`. -/
theorem one_mem_scalarFin2Algebra : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ scalarFin2Algebra := by
  rw [mem_scalarFin2Algebra_iff]
  simp

/-- Orthonormal Hermitian basis `![(√2)⁻¹ • I₂]` of `scalarFin2Algebra`. -/
def scalarFin2Basis : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)]

/-- Definitional unfolding of `scalarFin2Basis`. -/
theorem scalarFin2Basis_def :
    scalarFin2Basis = ![((Real.sqrt 2)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)] := by rfl

@[simp, grind =]
theorem scalarFin2Basis_apply (k : Fin 1) (i j : Fin 2) :
    scalarFin2Basis k i j = if i = j then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by
  fin_cases k
  fin_cases i <;> fin_cases j <;> simp [scalarFin2Basis]

/-- `scalarFin2Basis` is an orthonormal Hermitian basis of `scalarFin2Algebra`. -/
theorem isOrthonormalHermitianBasis_scalarFin2Basis :
    IsOrthonormalHermitianBasis scalarFin2Algebra scalarFin2Basis := by
  rw [IsOrthonormalHermitianBasis_def]
  refine ⟨fun k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_, fun X hX ↦ ?_⟩
  · ext i j
    fin_cases k; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  · fin_cases j; fin_cases k
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      scalarFin2Basis_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, mul_zero,
      add_zero, zero_add]
    rw [← two_mul, inv_sqrt2_mul_inv_sqrt2_C]
    norm_num
  · rw [mem_scalarFin2Algebra_iff]
    refine ⟨by simp, by simp, by simp⟩
  · rw [mem_scalarFin2Algebra_iff] at hX
    have hXeq : X = ((Real.sqrt 2 : ℂ) * X 0 0) • scalarFin2Basis 0 := by
      have hrt : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 :=
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))
      ext i j
      fin_cases i <;> fin_cases j
      · change X 0 0 = ((Real.sqrt 2 : ℂ) * X 0 0) * scalarFin2Basis 0 0 0
        rw [show scalarFin2Basis 0 0 0 = ((Real.sqrt 2)⁻¹ : ℂ) by simp,
          mul_comm (Real.sqrt 2 : ℂ) (X 0 0), mul_assoc, hrt, mul_one]
      · simp [hX.2.1]
      · simp [hX.2.2]
      · change X 1 1 = ((Real.sqrt 2 : ℂ) * X 0 0) * scalarFin2Basis 0 1 1
        rw [show scalarFin2Basis 0 1 1 = ((Real.sqrt 2)⁻¹ : ℂ) by simp, hX.1,
          mul_comm (Real.sqrt 2 : ℂ) (X 1 1), mul_assoc, hrt, mul_one]
    rw [hXeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- **E2 (Proposition 1(5))**: when `S = ⊤` and `1 ∈ ℬ`, `0 ∈ ⋃_{ε ∈ [0,1]} ε m_⊤`, whereas
`0 ∉ W(P_⊤ B_1 P_⊤, ...)`. -/
theorem erratum_prop1_item5 :
    IsOrthonormalHermitianBasis scalarFin2Algebra scalarFin2Basis ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ scalarFin2Algebra ∧
      0 < Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) ∧
      (0 : Fin 1 → ℝ) ∈ {w | ∃ ε ∈ Set.Icc (0 : ℝ) 1,
        ∃ m ∈ subspaceMoment (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) scalarFin2Basis,
          w = ε • m} ∧
      (0 : Fin 1 → ℝ) ∉ jointNumericalRangeDensity
        (fun k ↦ projMatrix (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) *
          scalarFin2Basis k *
          projMatrix (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) := by
  refine ⟨isOrthonormalHermitianBasis_scalarFin2Basis, one_mem_scalarFin2Algebra, ?_, ?_, ?_⟩
  · simp
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, coordProjMap scalarFin2Basis
      (rankOneDensity (EuclideanSpace.single (0 : Fin 2) 1)), ?_, by simp⟩
    rw [subspaceMoment_eq_image_subspaceDensityMatrices]
    exact ⟨_, rankOneDensity_mem_subspaceDensityMatrices Submodule.mem_top (by simp), rfl⟩
  · rw [mem_jointNumericalRangeDensity_iff]
    rintro ⟨ρ, hρ, hw⟩
    have h0 := hw 0
    rw [projMatrix_top, Matrix.one_mul, Matrix.mul_one, Pi.zero_apply] at h0
    have hB0 : scalarFin2Basis 0 = ((Real.sqrt 2)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp [scalarFin2Basis]
    rw [hB0, mul_smul_comm, Matrix.mul_one, trace_smul, (mem_densityMatrices_iff.mp hρ).2,
      smul_eq_mul, mul_one, ← Complex.ofReal_inv, Complex.ofReal_re] at h0
    have hrt : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    exact inv_ne_zero hrt h0

/-- **E3 (Proposition 1(6))**: even with `1 ∈ ℬ` and `0 < dim S` (`S ≠ ⊤`), `m_S` need not lie
in the hyperplane `{x | ∑ x_i = 1}`. -/
theorem erratum_prop1_item6 :
    let S := Submodule.span ℂ {EuclideanSpace.single (0 : Fin 2) (1 : ℂ)}
    IsOrthonormalHermitianBasis scalarFin2Algebra scalarFin2Basis ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ scalarFin2Algebra ∧
      0 < Module.finrank ℂ S ∧ S ≠ ⊤ ∧
      ![((Real.sqrt 2)⁻¹ : ℝ)] ∈ subspaceMoment S scalarFin2Basis ∧
      ![((Real.sqrt 2)⁻¹ : ℝ)] ∉
        jointNumericalRangeDensity (fun k ↦ projMatrix S * scalarFin2Basis k * projMatrix S) ∩
          {x : Fin 1 → ℝ | ∑ k, x k = 1} := by
  intro S
  have he₀ : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ S :=
    Submodule.subset_span (Set.mem_singleton _)
  have hSpos : 0 < Module.finrank ℂ S := by
    have : Nontrivial S := by
      rw [Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
      refine ⟨EuclideanSpace.single (0 : Fin 2) 1, he₀, fun h0 ↦ ?_⟩
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
      simp at h
    exact Module.finrank_pos
  have hSne : S ≠ ⊤ := by
    intro htop
    have he₁ : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ S := htop ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he₁
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) hc
    simp at h1
  have hmem : ![((Real.sqrt 2)⁻¹ : ℝ)] ∈ subspaceMoment S scalarFin2Basis := by
    rw [subspaceMoment_eq_image_subspaceDensityMatrices]
    refine ⟨rankOneDensity (EuclideanSpace.single (0 : Fin 2) 1),
      rankOneDensity_mem_subspaceDensityMatrices he₀ (by simp), ?_⟩
    ext k
    obtain rfl := Fin.eq_zero k
    rw [coordProjMap_apply, re_trace_rankOneDensity_mul, re_dotProduct_single]
    simp [← Complex.ofReal_inv]
  refine ⟨isOrthonormalHermitianBasis_scalarFin2Basis, one_mem_scalarFin2Algebra, hSpos, hSne,
    hmem, fun h ↦ ?_⟩
  have hsum : (∑ k : Fin 1, ![((Real.sqrt 2)⁻¹ : ℝ)] k) = 1 := h.2
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Matrix.cons_val_zero] at hsum
  exact inv_sqrt2_ne_one hsum

/-- The non-unital subalgebra `ℂ · diag(1, 1, 0)` inside `Matrix (Fin 3) (Fin 3) ℂ`. -/
def diagTwoZeroAlgebra : NonUnitalStarSubalgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {B | B 0 0 = B 1 1 ∧ ∀ i j : Fin 3, (i ≠ j ∨ i = 2) → B i j = 0}
  mul_mem' {A B} hA hB := by
    refine ⟨?_, fun i j hij ↦ ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_three]
      rw [hA.2 0 1 (Or.inl (by decide)), hA.2 0 2 (Or.inl (by decide)),
        hA.2 1 0 (Or.inl (by decide)), hA.2 1 2 (Or.inl (by decide)), hA.1, hB.1]
      simp
    · rcases hij with hij | rfl
      · fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · simp [Matrix.mul_apply, Fin.sum_univ_three, hA.2 0 1 (Or.inl (by decide)),
            hA.2 0 2 (Or.inl (by decide)), hB.2 0 1 (Or.inl (by decide))]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, hA.2 0 1 (Or.inl (by decide)),
            hA.2 0 2 (Or.inl (by decide)), hB.2 0 2 (Or.inl (by decide))]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, hA.2 1 0 (Or.inl (by decide)),
            hA.2 1 2 (Or.inl (by decide)), hB.2 1 0 (Or.inl (by decide))]
        · exact False.elim (hij rfl)
        · simp [Matrix.mul_apply, Fin.sum_univ_three, hA.2 1 0 (Or.inl (by decide)),
            hA.2 1 2 (Or.inl (by decide)), hB.2 1 2 (Or.inl (by decide))]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, hA.2 2 0 (Or.inr rfl),
            hA.2 2 1 (Or.inr rfl), hA.2 2 2 (Or.inr rfl)]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, hA.2 2 0 (Or.inr rfl),
            hA.2 2 1 (Or.inr rfl), hA.2 2 2 (Or.inr rfl)]
        · exact False.elim (hij rfl)
      · fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hA.2 2 0 (Or.inr rfl),
          hA.2 2 1 (Or.inr rfl), hA.2 2 2 (Or.inr rfl)]
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1],
    fun i j hij ↦ by simp [hA.2 i j hij, hB.2 i j hij]⟩
  zero_mem' := ⟨rfl, fun _ _ _ ↦ rfl⟩
  smul_mem' c {A} hA := ⟨by simp [hA.1], fun i j hij ↦ by simp [hA.2 i j hij]⟩
  star_mem' {A} hA := ⟨by simp [hA.1], fun i j hij ↦ by
    rcases hij with hij | rfl
    · simp [hA.2 j i (Or.inl hij.symm)]
    · by_cases hj : j = 2
      · subst hj; simp [hA.2 2 2 (Or.inr rfl)]
      · simp [hA.2 j 2 (Or.inl hj)]⟩

/-- Definitional unfolding of `diagTwoZeroAlgebra`. -/
theorem diagTwoZeroAlgebra_def :
    (diagTwoZeroAlgebra : Set (Matrix (Fin 3) (Fin 3) ℂ)) =
      {B | B 0 0 = B 1 1 ∧ ∀ i j : Fin 3, (i ≠ j ∨ i = 2) → B i j = 0} := by rfl

@[simp, grind =]
theorem mem_diagTwoZeroAlgebra_iff {B : Matrix (Fin 3) (Fin 3) ℂ} :
    B ∈ diagTwoZeroAlgebra ↔
      B 0 0 = B 1 1 ∧ ∀ i j : Fin 3, (i ≠ j ∨ i = 2) → B i j = 0 := by rfl

/-- Orthonormal Hermitian basis `![diag((√2)⁻¹, (√2)⁻¹, 0)]` of `diagTwoZeroAlgebra`. -/
def diagTwoZeroBasis : Fin 1 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![Matrix.diagonal ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ), 0]]

/-- Definitional unfolding of `diagTwoZeroBasis`. -/
theorem diagTwoZeroBasis_def :
    diagTwoZeroBasis =
      ![Matrix.diagonal ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ), 0]] := by rfl

@[simp, grind =]
theorem diagTwoZeroBasis_apply (k : Fin 1) (i j : Fin 3) :
    diagTwoZeroBasis k i j =
      if i = j ∧ i ≠ 2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by
  fin_cases k; fin_cases i <;> fin_cases j <;> simp [diagTwoZeroBasis]

/-- `diagTwoZeroBasis` is an orthonormal Hermitian basis of `diagTwoZeroAlgebra`. -/
theorem isOrthonormalHermitianBasis_diagTwoZeroBasis :
    IsOrthonormalHermitianBasis diagTwoZeroAlgebra diagTwoZeroBasis := by
  rw [IsOrthonormalHermitianBasis_def]
  refine ⟨fun k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_, fun X hX ↦ ?_⟩
  · ext i j
    fin_cases k; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  · fin_cases j; fin_cases k
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
      diagTwoZeroBasis_apply, ↓reduceIte, ne_eq, Fin.isValue, Fin.reduceEq, not_false_eq_true,
      and_self, zero_ne_one, and_true, one_ne_zero, mul_zero, add_zero, zero_add,
      not_true_eq_false]
    rw [← two_mul, inv_sqrt2_mul_inv_sqrt2_C]
    norm_num
  · rw [mem_diagTwoZeroAlgebra_iff]
    refine ⟨by simp, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rw [mem_diagTwoZeroAlgebra_iff] at hX
    have hXeq : X = ((Real.sqrt 2 : ℂ) * X 0 0) • diagTwoZeroBasis 0 := by
      have hrt : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 :=
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))
      have h00 : diagTwoZeroBasis 0 0 0 = ((Real.sqrt 2)⁻¹ : ℂ) := by simp
      have h11 : diagTwoZeroBasis 0 1 1 = ((Real.sqrt 2)⁻¹ : ℂ) := by simp
      ext i j
      fin_cases i <;> fin_cases j
      · change X 0 0 = ((Real.sqrt 2 : ℂ) * X 0 0) * diagTwoZeroBasis 0 0 0
        rw [h00, mul_comm (Real.sqrt 2 : ℂ) (X 0 0), mul_assoc, hrt, mul_one]
      · simp [hX.2 0 1 (Or.inl (by decide))]
      · simp [hX.2 0 2 (Or.inl (by decide))]
      · simp [hX.2 1 0 (Or.inl (by decide))]
      · change X 1 1 = ((Real.sqrt 2 : ℂ) * X 0 0) * diagTwoZeroBasis 0 1 1
        rw [h11, hX.1, mul_comm (Real.sqrt 2 : ℂ) (X 1 1), mul_assoc, hrt, mul_one]
      · simp [hX.2 1 2 (Or.inl (by decide))]
      · simp [hX.2 2 0 (Or.inr rfl)]
      · simp [hX.2 2 1 (Or.inr rfl)]
      · simp [hX.2 2 2 (Or.inr rfl)]
    rw [hXeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- Subspace `span {e₀, (e₁ + e₂)/√2}` of `ℂ³` used in the Remark counterexample. -/
def e4SubspaceS : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
  Submodule.span ℂ {EuclideanSpace.single (0 : Fin 3) 1,
    ((Real.sqrt 2)⁻¹ : ℂ) • WithLp.toLp 2 ![0, (1 : ℂ), 1]}

/-- Definitional unfolding of `e4SubspaceS`. -/
theorem e4SubspaceS_def :
    e4SubspaceS =
      Submodule.span ℂ {EuclideanSpace.single (0 : Fin 3) 1,
        ((Real.sqrt 2)⁻¹ : ℂ) • WithLp.toLp 2 ![0, (1 : ℂ), 1]} := by rfl

/-- **E4 (Remark after Proposition 1)**: without `1 ∈ ℬ`, even for `0 < dim S` and `S ≠ ⊤`,
`m_S` need not be an extreme subset (face) of `W(P_S B_1 P_S, ...)`. -/
theorem erratum_prop1_remark_not_isExtreme :
    IsOrthonormalHermitianBasis diagTwoZeroAlgebra diagTwoZeroBasis ∧
      0 < Module.finrank ℂ e4SubspaceS ∧ e4SubspaceS ≠ ⊤ ∧
      ¬ IsExtreme ℝ
        (jointNumericalRangeDensity
          (fun k ↦ projMatrix e4SubspaceS * diagTwoZeroBasis k * projMatrix e4SubspaceS))
        (subspaceMoment e4SubspaceS diagTwoZeroBasis) := by
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
  let u : EuclideanSpace ℂ (Fin 3) := ((Real.sqrt 2)⁻¹ : ℂ) • WithLp.toLp 2 ![0, (1 : ℂ), 1]
  let w : EuclideanSpace ℂ (Fin 3) := ((Real.sqrt 2)⁻¹ : ℂ) • WithLp.toLp 2 ![0, (1 : ℂ), -1]
  have hu1 : ‖u‖ = 1 := norm_eq_one_of_sq <| by
    dsimp only [u]
    rw [norm_smul, mul_pow, norm_inv_sqrt2_C_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have hw1 : ‖w‖ = 1 := norm_eq_one_of_sq <| by
    dsimp only [w]
    rw [norm_smul, mul_pow, norm_inv_sqrt2_C_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have he₀_mem : e₀ ∈ e4SubspaceS := by
    rw [e4SubspaceS_def]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hu_mem : u ∈ e4SubspaceS := by
    rw [e4SubspaceS_def]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hSpos : 0 < Module.finrank ℂ e4SubspaceS := by
    have : Nontrivial e4SubspaceS := by
      rw [Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
      refine ⟨e₀, he₀_mem, fun h0 ↦ ?_⟩
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v.ofLp 0) h0
      simp [e₀] at h
    exact Module.finrank_pos
  have hw_orth : w ∈ e4SubspaceSᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [e4SubspaceS_def, Submodule.mem_span_pair] at hv
    obtain ⟨c₀, c₁, rfl⟩ := hv
    have hw0 : ⟪e₀, w⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      simp [w]
    have hwu : ⟪u, w⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
      simp
    rw [inner_add_left, inner_smul_left, inner_smul_left, hw0, hwu, mul_zero, mul_zero, add_zero]
  have hSne : e4SubspaceS ≠ ⊤ := by
    intro htop
    have hw_mem : w ∈ e4SubspaceS := htop ▸ Submodule.mem_top
    have h0 : ⟪w, w⟫_ℂ = 0 := (Submodule.mem_orthogonal e4SubspaceS w).mp hw_orth w hw_mem
    have h1 := congrArg Complex.re h0
    rw [inner_self_eq_norm_sq_to_K, hw1] at h1
    simp at h1
  refine ⟨isOrthonormalHermitianBasis_diagTwoZeroBasis, hSpos, hSne, fun hext ↦ ?_⟩
  let x₀ : Fin 1 → ℝ := 0
  let x₁ : Fin 1 → ℝ := ![((Real.sqrt 2)⁻¹ : ℝ)]
  let p : Fin 1 → ℝ := ![((2 * Real.sqrt 2)⁻¹ : ℝ)]
  have hx₀W : x₀ ∈ jointNumericalRangeDensity
      (fun k ↦ projMatrix e4SubspaceS * diagTwoZeroBasis k * projMatrix e4SubspaceS) := by
    rw [mem_jointNumericalRangeDensity_iff]
    refine ⟨rankOneDensity w, rankOneDensity_mem_densityMatrices hw1, fun k ↦ ?_⟩
    obtain rfl := Fin.eq_zero k
    rw [re_trace_rankOneDensity_mul]
    have hPw : (projMatrix e4SubspaceS).toEuclideanLin w = 0 := by
      rw [toEuclideanLin_projMatrix]
      exact Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _) (by simpa using hw_orth)
    have hmul :
        (projMatrix e4SubspaceS * diagTwoZeroBasis 0 * projMatrix e4SubspaceS).toEuclideanLin
          w = 0 := by
      rw [Matrix.mul_assoc, ← coe_toEuclideanCLM_eq_toEuclideanLin, map_mul, map_mul]
      change (projMatrix e4SubspaceS).toEuclideanLin
        ((diagTwoZeroBasis 0).toEuclideanLin ((projMatrix e4SubspaceS).toEuclideanLin w)) = 0
      rw [hPw, map_zero, map_zero]
    rw [hmul, inner_zero_right, Complex.zero_re]
    rfl
  have hx₁W : x₁ ∈ jointNumericalRangeDensity
      (fun k ↦ projMatrix e4SubspaceS * diagTwoZeroBasis k * projMatrix e4SubspaceS) := by
    rw [mem_jointNumericalRangeDensity_iff]
    refine ⟨rankOneDensity e₀, rankOneDensity_mem_densityMatrices (by simp [e₀]), fun k ↦ ?_⟩
    obtain rfl := Fin.eq_zero k
    rw [re_trace_rankOneDensity_mul]
    have hPe₀ : (projMatrix e4SubspaceS).toEuclideanLin e₀ = e₀ := by
      rw [toEuclideanLin_projMatrix]
      exact e4SubspaceS.starProjection_eq_self_iff.mpr he₀_mem
    have hlin : (projMatrix e4SubspaceS * diagTwoZeroBasis 0 *
        projMatrix e4SubspaceS).toEuclideanLin e₀ =
        (projMatrix e4SubspaceS).toEuclideanLin ((diagTwoZeroBasis 0).toEuclideanLin e₀) := by
      rw [Matrix.mul_assoc, ← coe_toEuclideanCLM_eq_toEuclideanLin, map_mul, map_mul]
      change (projMatrix e4SubspaceS).toEuclideanLin
        ((diagTwoZeroBasis 0).toEuclideanLin ((projMatrix e4SubspaceS).toEuclideanLin e₀)) = _
      rw [hPe₀]
    have hsymm := (isSymmetric_toEuclideanLin_iff.mpr (projMatrix_isHermitian e4SubspaceS)) e₀
      ((diagTwoZeroBasis 0).toEuclideanLin e₀)
    rw [hlin, ← hsymm, hPe₀, re_dotProduct_single]
    simp [x₁, diagTwoZeroBasis_apply, ← Complex.ofReal_inv]
  have hval : (⟪u, (diagTwoZeroBasis 0).toEuclideanLin u⟫_ℂ).re = (2 * Real.sqrt 2)⁻¹ := by
    have hrt : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    simp only [u, PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three,
      PiLp.smul_apply, smul_eq_mul, diagTwoZeroBasis_apply, RCLike.inner_apply]
    norm_num [inv_sqrt2_mul_inv_sqrt2_C, Complex.inv_re]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  have hp_mem : p ∈ subspaceMoment e4SubspaceS diagTwoZeroBasis := by
    rw [subspaceMoment_eq_image_subspaceDensityMatrices]
    refine ⟨rankOneDensity u, rankOneDensity_mem_subspaceDensityMatrices hu_mem hu1, ?_⟩
    ext k
    obtain rfl := Fin.eq_zero k
    rw [coordProjMap_apply, re_trace_rankOneDensity_mul]
    simpa [p] using hval
  have hp_seg : p ∈ openSegment ℝ x₀ x₁ := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext k
    obtain rfl := Fin.eq_zero k
    simp only [x₀, x₁, p, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_zero, zero_add]
    ring
  have hx₀_mem : x₀ ∈ subspaceMoment e4SubspaceS diagTwoZeroBasis :=
    hext.left_mem_of_mem_openSegment hx₀W hx₁W hp_mem hp_seg
  have hsub : subspaceMoment e4SubspaceS diagTwoZeroBasis ⊆
      {y : Fin 1 → ℝ | (2 * Real.sqrt 2)⁻¹ ≤ y 0} := by
    rw [subspaceMoment_eq_convexHull_inner]
    refine convexHull_min ?_ fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_
    · rintro y ⟨v, hvS, hv1, hy⟩
      rw [e4SubspaceS_def, Submodule.mem_span_pair] at hvS
      obtain ⟨c₀, c₁, rfl⟩ := hvS
      have he₀1 : ‖e₀‖ = 1 := by simp [e₀]
      have he₀u : ⟪e₀, u⟫_ℂ = 0 := by
        rw [EuclideanSpace.inner_single_left, map_one, one_mul]
        simp [u]
      have hsq : ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 = 1 := by
        have h1 : ‖c₀ • e₀ + c₁ • u‖ ^ 2 = 1 := by rw [hv1, one_pow]
        have horth : ⟪c₀ • e₀, c₁ • u⟫_ℂ = 0 := by
          rw [inner_smul_left, inner_smul_right, he₀u, mul_zero, mul_zero]
        rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c₀ • e₀) (c₁ • u) horth,
          ← sq, ← sq, norm_smul, norm_smul, he₀1, hu1, mul_one, mul_one] at h1
        exact h1
      have hBe₀ : (diagTwoZeroBasis 0).toEuclideanLin e₀ = ((Real.sqrt 2)⁻¹ : ℂ) • e₀ := by
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i <;> simp [e₀, toLpLin_apply]
      have heBu : ⟪e₀, (diagTwoZeroBasis 0).toEuclideanLin u⟫_ℂ = 0 := by
        rw [EuclideanSpace.inner_single_left, map_one, one_mul, toLpLin_apply, PiLp.toLp_apply,
          mulVec, dotProduct, Fin.sum_univ_three]
        simp [u]
      have huBe : ⟪u, (diagTwoZeroBasis 0).toEuclideanLin e₀⟫_ℂ = 0 := by
        rw [hBe₀, inner_smul_right, inner_eq_zero_symm.mp he₀u, mul_zero]
      have heBe : (⟪e₀, (diagTwoZeroBasis 0).toEuclideanLin e₀⟫_ℂ).re = (Real.sqrt 2)⁻¹ := by
        rw [hBe₀, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀1]
        simp [← Complex.ofReal_inv]
      have hre : (⟪c₀ • e₀ + c₁ • u, (diagTwoZeroBasis 0).toEuclideanLin
          (c₀ • e₀ + c₁ • u)⟫_ℂ).re =
          (Real.sqrt 2)⁻¹ * (‖c₀‖ ^ 2 + (1 / 2 : ℝ) * ‖c₁‖ ^ 2) := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, heBu, huBe]
        have hcomb_c :
            c₀ * (starRingEnd ℂ c₀ * ⟪e₀, (diagTwoZeroBasis 0).toEuclideanLin e₀⟫_ℂ +
              starRingEnd ℂ c₁ * 0) +
            c₁ * (starRingEnd ℂ c₀ * 0 +
              starRingEnd ℂ c₁ * ⟪u, (diagTwoZeroBasis 0).toEuclideanLin u⟫_ℂ) =
            ((‖c₀‖ ^ 2 : ℝ) : ℂ) * ⟪e₀, (diagTwoZeroBasis 0).toEuclideanLin e₀⟫_ℂ +
            ((‖c₁‖ ^ 2 : ℝ) : ℂ) * ⟪u, (diagTwoZeroBasis 0).toEuclideanLin u⟫_ℂ := by
          simp only [Complex.ofReal_pow, ← Complex.conj_mul', mul_zero, add_zero, zero_add]
          ring
        rw [hcomb_c]
        simp only [Complex.add_re, Complex.re_ofReal_mul, heBe, hval]
        ring
      change (2 * Real.sqrt 2)⁻¹ ≤ y 0
      rw [hy 0, hre]
      have hrt_pos : 0 < Real.sqrt 2 := by positivity
      have hcomb : (1 / 2 : ℝ) ≤ ‖c₀‖ ^ 2 + (1 / 2 : ℝ) * ‖c₁‖ ^ 2 := by
        linarith [sq_nonneg ‖c₀‖]
      have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hrt_pos.le)
      linarith [show (Real.sqrt 2)⁻¹ * (1 / 2 : ℝ) = (2 * Real.sqrt 2)⁻¹ by ring]
    · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
      linarith [mul_le_mul_of_nonneg_left hy₁ ha, mul_le_mul_of_nonneg_left hy₂ hb,
        show (a + b) * (2 * Real.sqrt 2)⁻¹ = (2 * Real.sqrt 2)⁻¹ by rw [hab, one_mul]]
  have hx₀_ge := hsub hx₀_mem
  have hpos : (0 : ℝ) < (2 * Real.sqrt 2)⁻¹ := by positivity
  simp only [Set.mem_ofPred_eq, x₀, Pi.zero_apply] at hx₀_ge
  linarith

end ErratumPropOne

/-! ### 3. Proposition 3 Counterexamples -/

section ErratumPropThree

private lemma l2_opNorm_neg_single_zero :
    ‖(-Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))‖ = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := -Matrix.single 0 0 1
  have h1 : ‖A‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : ((Matrix.toEuclideanCLM (𝕜 := ℂ) A) v).ofLp 0 = -v.ofLp 0 := by
      simpa [A, Fin.sum_univ_two] using Matrix.toEuclideanCLM_apply_apply (𝕜 := ℂ) A v 0
    have h1' : ((Matrix.toEuclideanCLM (𝕜 := ℂ) A) v).ofLp 1 = 0 := by
      simpa [A, Fin.sum_univ_two] using Matrix.toEuclideanCLM_apply_apply (𝕜 := ℂ) A v 1
    change ‖((Matrix.toEuclideanCLM (𝕜 := ℂ) A) v).ofLp 0‖ ^ 2 +
        ‖((Matrix.toEuclideanCLM (𝕜 := ℂ) A) v).ofLp 1‖ ^ 2 ≤
      ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2
    rw [h0, h1', norm_neg, norm_zero]
    nlinarith [sq_nonneg ‖v.ofLp 1‖]
  have h2 : 1 ≤ ‖A‖ := by simpa [A] using Matrix.norm_apply_le_l2_opNorm A 0 0
  exact le_antisymm h1 h2

/-- **E5 (Proposition 3(1), self-adjoint space)**: for `A = -E₀₀`, the `+‖A‖`-eigenvector set
is empty, whereas `-E₀₀ ∈ ∂‖·‖(A)` is nonempty. -/
theorem erratum_prop3_item1_selfAdjoint :
    let A : Matrix (Fin 2) (Fin 2) ℂ := -Matrix.single 0 0 1
    ∃ hA : A.IsHermitian,
      (convexHull ℝ (rankOneDensity ''
        {u : EuclideanSpace ℂ (Fin 2) | A.toEuclideanLin u = (‖A‖ : ℂ) • u ∧ ‖u‖ = 1}) = ∅) ∧
      (A ∈ Subtype.val '' TauCeti.subdifferential (hermitianTracePairing (Fin 2))
        (fun Y ↦ (‖(Y : Matrix (Fin 2) (Fin 2) ℂ)‖ : EReal))
        ⟨A, isHermitian_iff_isSelfAdjoint.mpr hA⟩) := by
  intro A
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]
  have hAnorm : ‖A‖ = 1 := l2_opNorm_neg_single_zero
  refine ⟨hA, ?_, ?_⟩
  · have hemp : {u : EuclideanSpace ℂ (Fin 2) | A.toEuclideanLin u = (‖A‖ : ℂ) • u ∧ ‖u‖ = 1} =
        ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hu hu1
      have hu0 : u.ofLp 0 = 0 := by
        have h0' : -u.ofLp 0 = u.ofLp 0 := by
          simpa [A, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, hAnorm] using
            congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) hu
        have h2 : (2 : ℂ) * u.ofLp 0 = 0 := by linear_combination -h0'
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hu1' : u.ofLp 1 = 0 := by
        have h1' : (A.toEuclideanLin u).ofLp 1 = ((‖A‖ : ℂ) • u).ofLp 1 :=
          congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) hu
        rw [hAnorm, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul,
          toLpLin_apply, PiLp.toLp_apply, mulVec, dotProduct, Fin.sum_univ_two] at h1'
        have h10 : (-if (0 : Fin 2) = 1 ∧ (0 : Fin 2) = 0 then (1 : ℂ) else 0) * u.ofLp 0 +
            (-if (0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1 then (1 : ℂ) else 0) * u.ofLp 1 = 0 := by
          norm_num
        rw [show A 1 0 = -if (0 : Fin 2) = 1 ∧ (0 : Fin 2) = 0 then (1 : ℂ) else 0 by rfl,
          show A 1 1 = -if (0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1 then (1 : ℂ) else 0 by rfl,
          h10] at h1'
        exact h1'.symm
      have hnorm0 : ‖u‖ ^ 2 = 0 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hu0, hu1']
        simp
      rw [hu1, one_pow] at hnorm0
      exact one_ne_zero hnorm0
    rw [hemp, Set.image_empty, convexHull_empty]
  · rw [subdifferential_l2_opNorm_selfAdjoint_eq]
    dsimp only
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    have he₀_neg : e₀ ∈ normEigenspaceNeg A := by
      rw [mem_normEigenspaceNeg_iff, hAnorm]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [e₀, A, toLpLin_apply]
    have hA_eq : -rankOneDensity e₀ = A := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e₀, A, rankOneDensity_apply]
    exact subset_convexHull ℝ _ (Or.inr ⟨e₀, ⟨he₀_neg, by simp [e₀]⟩, hA_eq⟩)

/-- **E5 (Proposition 3(1), affine pencil)**: for `A₀ = -E₀₀`, `ℬ = ℂ · E₀₀`, `x = 0`,
`![-1] ∈ ∂‖A(·)‖(0)` while `{u | A(0) u = ‖A(0)‖ u ∧ ‖u‖ = 1} = ∅`. -/
theorem erratum_prop3_item1_affine :
    let A₀ : Matrix (Fin 2) (Fin 2) ℂ := -Matrix.single 0 0 1
    (![(-1 : ℝ)] ∈ TauCeti.subdifferential (realDotPairing 1)
        (fun y ↦ (‖affineMatrix A₀ e1Basis y‖ : EReal)) 0) ∧
      {u : EuclideanSpace ℂ (Fin 2) |
        (affineMatrix A₀ e1Basis 0).toEuclideanLin u =
          (‖affineMatrix A₀ e1Basis 0‖ : ℂ) • u ∧ ‖u‖ = 1} = ∅ := by
  intro A₀
  refine ⟨?_, ?_⟩
  · have hsub : (![(-1 : ℝ)] ∈ TauCeti.subdifferential (realDotPairing 1)
        (fun y ↦ (‖affineMatrix A₀ e1Basis y‖ : EReal)) 0) := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro y
      rw [affineMatrix_zero]
      have h0 : ‖A₀‖ = 1 := l2_opNorm_neg_single_zero
      have hpair : realDotPairing 1 (y - 0) ![(-1 : ℝ)] = -y 0 := by
        simp [realDotPairing_apply]
      have hentry_eq : (affineMatrix A₀ e1Basis y) 0 0 = ((-1 + y 0 : ℝ) : ℂ) := by
        rw [affineMatrix_def, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          e1Basis_apply]
        simp only [A₀, Matrix.neg_apply, Matrix.single_apply, and_self, ↓reduceIte, mul_one]
        push_cast
        ring
      have hentry : ‖(affineMatrix A₀ e1Basis y) 0 0‖ = |-1 + y 0| := by
        rw [hentry_eq, Complex.norm_real, Real.norm_eq_abs]
      have hle : |-1 + y 0| ≤ ‖affineMatrix A₀ e1Basis y‖ := by
        rw [← hentry]
        exact Matrix.norm_apply_le_l2_opNorm (affineMatrix A₀ e1Basis y) 0 0
      rw [h0, hpair]
      linarith [neg_le_abs (-1 + y 0)]
    exact hsub
  · rw [affineMatrix_zero]
    have hemp : convexHull ℝ (rankOneDensity '' {u : EuclideanSpace ℂ (Fin 2) |
        A₀.toEuclideanLin u = (‖A₀‖ : ℂ) • u ∧ ‖u‖ = 1}) = ∅ := erratum_prop3_item1_selfAdjoint.2.1
    by_contra hne
    obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hmem : rankOneDensity u ∈ convexHull ℝ (rankOneDensity ''
        {u : EuclideanSpace ℂ (Fin 2) | A₀.toEuclideanLin u = (‖A₀‖ : ℂ) • u ∧ ‖u‖ = 1}) :=
      subset_convexHull ℝ _ ⟨u, hu, rfl⟩
    rw [hemp] at hmem
    exact hmem

/-- Off-diagonal Pauli-$X$ matrix `!![0, 1; 1, 0]` used in E6 and E8. -/
def e6A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, (1 : ℂ)], ![1, 0]]

/-- Definitional unfolding of `e6A₀`. -/
theorem e6A₀_def : e6A₀ = Matrix.of ![![0, (1 : ℂ)], ![1, 0]] := by rfl

@[simp, grind =]
theorem e6A₀_apply (i j : Fin 2) :
    e6A₀ i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [e6A₀]

/-- `e6A₀` is Hermitian. -/
theorem e6A₀_isHermitian : e6A₀.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]

/-- `‖e6A₀‖ = 1`. -/
theorem e6A₀_l2_opNorm : ‖e6A₀‖ = 1 := by
  have hgram : e6A₀ᴴ * e6A₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hsq : ‖e6A₀‖ * ‖e6A₀‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hgram, norm_one]
  nlinarith [norm_nonneg e6A₀]

/-- **E6 (Proposition 3(2), `\label{subdiff min = momento}`)**: for `ℬ = diagSubalgebra (Fin 2)`,
`B = stdDiagBasisFin 2`, `A₀ = e6A₀`, and `x = 0`, `-m_{S_min}` is nonempty while the convex
subdifferential `∂(λ_min ∘ A)(0)` is empty. -/
theorem erratum_prop3_item2 :
    (-subspaceMoment (minEigenspace (affineMatrix e6A₀ (stdDiagBasisFin 2) 0))
        (stdDiagBasisFin 2)).Nonempty ∧
      TauCeti.subdifferential (realDotPairing 2)
        (fun y ↦ (minEigenvalue (affineMatrix e6A₀ (stdDiagBasisFin 2) y) : EReal)) 0 = ∅ := by
  constructor
  · obtain ⟨q, hqS, hq1⟩ := exists_unit_mem_minEigenspace
      (isHermitian_affineMatrix e6A₀_isHermitian
        (isOrthonormalHermitianBasis_stdDiagBasisFin 2).isHermitian 0)
    refine ⟨-coordProjMap (stdDiagBasisFin 2) (rankOneDensity q), ?_⟩
    rw [Set.mem_neg, subspaceMoment_eq_image_subspaceDensityMatrices]
    exact ⟨rankOneDensity q, rankOneDensity_mem_subspaceDensityMatrices hqS hq1, (neg_neg _).symm⟩
  · ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hw
    rw [TauCeti.mem_subdifferential_coe_iff] at hw
    have h0_ge : -1 ≤ minEigenvalue e6A₀ := by
      have hnorm := l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue e6A₀_isHermitian
      rw [e6A₀_l2_opNorm] at hnorm
      linarith [le_max_right (maxEigenvalue e6A₀) (-minEigenvalue e6A₀)]
    let yPos : Fin 2 → ℝ := ![3, -3]
    let yNeg : Fin 2 → ℝ := ![-3, 3]
    have h1 := hw yPos
    have h2 := hw yNeg
    rw [affineMatrix_zero] at h1 h2
    have hminPos : minEigenvalue (affineMatrix e6A₀ (stdDiagBasisFin 2) yPos) ≤ -3 := by
      have hre : (⟪EuclideanSpace.single (1 : Fin 2) 1,
          (affineMatrix e6A₀ (stdDiagBasisFin 2) yPos).toEuclideanLin
            (EuclideanSpace.single (1 : Fin 2) 1)⟫_ℂ).re = -3 := by
        rw [re_dotProduct_single, affineMatrix_def, Fin.sum_univ_two, Matrix.add_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
          stdDiagBasisFin_apply, stdDiagBasisFin_apply, e6A₀_apply]
        simp [yPos]
      exact hre ▸ minEigenvalue_le_of_norm_eq_one _ (by simp)
    have hminNeg : minEigenvalue (affineMatrix e6A₀ (stdDiagBasisFin 2) yNeg) ≤ -3 := by
      have hre : (⟪EuclideanSpace.single (0 : Fin 2) 1,
          (affineMatrix e6A₀ (stdDiagBasisFin 2) yNeg).toEuclideanLin
            (EuclideanSpace.single (0 : Fin 2) 1)⟫_ℂ).re = -3 := by
        rw [re_dotProduct_single, affineMatrix_def, Fin.sum_univ_two, Matrix.add_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
          stdDiagBasisFin_apply, stdDiagBasisFin_apply, e6A₀_apply]
        simp [yNeg]
      exact hre ▸ minEigenvalue_le_of_norm_eq_one _ (by simp)
    have hp1 : realDotPairing 2 (yPos - 0) w = 3 * w 0 - 3 * w 1 := by
      simp only [realDotPairing_apply, Fin.sum_univ_two, sub_zero, yPos, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    have hp2 : realDotPairing 2 (yNeg - 0) w = -3 * w 0 + 3 * w 1 := by
      simp only [realDotPairing_apply, Fin.sum_univ_two, sub_zero, yNeg, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    rw [hp1] at h1
    rw [hp2] at h2
    linarith

/-- Balanced diagonal matrix `diag(1, -1)` used in E7 and E8a. -/
def e7A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- Definitional unfolding of `e7A₀`. -/
theorem e7A₀_def : e7A₀ = Matrix.diagonal ![1, -1] := by rfl

@[simp, grind =]
theorem e7A₀_apply (i j : Fin 2) :
    e7A₀ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [e7A₀]

/-- `e7A₀` is Hermitian. -/
theorem e7A₀_isHermitian : e7A₀.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]

/-- `‖e7A₀‖ = 1`, `maxEigenvalue e7A₀ = 1`, and `minEigenvalue e7A₀ = -1`. -/
theorem e7A₀_spectral_summary :
    ‖e7A₀‖ = 1 ∧ maxEigenvalue e7A₀ = 1 ∧ minEigenvalue e7A₀ = -1 := by
  have hgram : e7A₀ᴴ * e7A₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hnorm : ‖e7A₀‖ = 1 := by
    have hsq : ‖e7A₀‖ * ‖e7A₀‖ = 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hgram, norm_one]
    nlinarith [norm_nonneg e7A₀]
  have hmax : maxEigenvalue e7A₀ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue e7A₀_isHermitian] at hnorm
      linarith [le_max_left (maxEigenvalue e7A₀) (-minEigenvalue e7A₀)]
    · have hre : (⟪EuclideanSpace.single (0 : Fin 2) 1,
          e7A₀.toEuclideanLin (EuclideanSpace.single (0 : Fin 2) 1)⟫_ℂ).re = 1 := by
        rw [re_dotProduct_single, e7A₀_apply]; simp
      exact hre ▸ le_maxEigenvalue_of_norm_eq_one e7A₀ (by simp)
  have hmin : minEigenvalue e7A₀ = -1 := by
    refine le_antisymm ?_ ?_
    · have hre : (⟪EuclideanSpace.single (1 : Fin 2) 1,
          e7A₀.toEuclideanLin (EuclideanSpace.single (1 : Fin 2) 1)⟫_ℂ).re = -1 := by
        rw [re_dotProduct_single, e7A₀_apply]; simp
      exact hre ▸ minEigenvalue_le_of_norm_eq_one e7A₀ (by simp)
    · rw [l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue e7A₀_isHermitian] at hnorm
      linarith [le_max_right (maxEigenvalue e7A₀) (-minEigenvalue e7A₀)]
  exact ⟨hnorm, hmax, hmin⟩

/-- **E7 (Proposition 3(3))**: with non-strict branch conditions, `‖A(0)‖ = maxEigenvalue (A 0)`
holds for `A₀ = diag(1, -1)`, yet `![1/2, -1/2] ∈ ∂‖A(·)‖(0) \ ∂(λ_max ∘ A)(0)`. -/
theorem erratum_prop3_item3 :
    ‖affineMatrix e7A₀ (stdDiagBasisFin 2) 0‖ =
        maxEigenvalue (affineMatrix e7A₀ (stdDiagBasisFin 2) 0) ∧
      ![(1 / 2 : ℝ), -(1 / 2 : ℝ)] ∈ TauCeti.subdifferential (realDotPairing 2)
        (fun y ↦ (‖affineMatrix e7A₀ (stdDiagBasisFin 2) y‖ : EReal)) 0 ∧
      ![(1 / 2 : ℝ), -(1 / 2 : ℝ)] ∉ TauCeti.subdifferential (realDotPairing 2)
        (fun y ↦ (maxEigenvalue (affineMatrix e7A₀ (stdDiagBasisFin 2) y) : EReal)) 0 := by
  obtain ⟨hnorm, hmax, hmin⟩ := e7A₀_spectral_summary
  have hB := (isOrthonormalHermitianBasis_stdDiagBasisFin 2).isHermitian
  refine ⟨by rw [affineMatrix_zero, hnorm, hmax], ?_, ?_⟩
  · rw [subdifferential_l2_opNorm_affineMatrix_of_max_eq_neg_min e7A₀_isHermitian hB
      (by rw [affineMatrix_zero, hmax, hmin, neg_neg])]
    have he₀ : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈
        maxEigenspace (affineMatrix e7A₀ (stdDiagBasisFin 2) 0) := by
      rw [mem_maxEigenspace_iff, affineMatrix_zero, hmax]
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [toLpLin_apply]
    have he₁ : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈
        minEigenspace (affineMatrix e7A₀ (stdDiagBasisFin 2) 0) := by
      rw [mem_minEigenspace_iff, affineMatrix_zero, hmin]
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [toLpLin_apply]
    have hm₀ : ![1, (0 : ℝ)] ∈
        subspaceMoment (maxEigenspace (affineMatrix e7A₀ (stdDiagBasisFin 2) 0))
          (stdDiagBasisFin 2) := by
      rw [subspaceMoment_eq_image_subspaceDensityMatrices]
      refine ⟨rankOneDensity (EuclideanSpace.single (0 : Fin 2) 1),
        rankOneDensity_mem_subspaceDensityMatrices he₀ (by simp), ?_⟩
      ext k
      rw [coordProjMap_apply, re_trace_rankOneDensity_mul, re_dotProduct_single]
      fin_cases k <;> simp
    have hm₁ : -![(0 : ℝ), 1] ∈
        -subspaceMoment (minEigenspace (affineMatrix e7A₀ (stdDiagBasisFin 2) 0))
          (stdDiagBasisFin 2) := by
      rw [Set.mem_neg, neg_neg, subspaceMoment_eq_image_subspaceDensityMatrices]
      refine ⟨rankOneDensity (EuclideanSpace.single (1 : Fin 2) 1),
        rankOneDensity_mem_subspaceDensityMatrices he₁ (by simp), ?_⟩
      ext k
      rw [coordProjMap_apply, re_trace_rankOneDensity_mul, re_dotProduct_single]
      fin_cases k <;> simp
    have hcomb : ![(1 / 2 : ℝ), -(1 / 2 : ℝ)] =
        (1 / 2 : ℝ) • ![1, (0 : ℝ)] + (1 / 2 : ℝ) • (-![(0 : ℝ), 1]) := by
      ext k; fin_cases k <;> simp
    rw [hcomb]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl hm₀))
      (subset_convexHull ℝ _ (Or.inr hm₁)) (by norm_num) (by norm_num) (by norm_num)
  · intro hsub
    rw [TauCeti.mem_subdifferential_coe_iff] at hsub
    let y : Fin 2 → ℝ := ![-1, 0]
    have h1 := hsub y
    rw [affineMatrix_zero, hmax] at h1
    have hAy_max : maxEigenvalue (affineMatrix e7A₀ (stdDiagBasisFin 2) y) ≤ 0 := by
      rw [maxEigenvalue_def]
      refine csSup_le ⟨_, ⟨⟨EuclideanSpace.single 0 1, by simp⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      have heq : affineMatrix e7A₀ (stdDiagBasisFin 2) y = Matrix.diagonal ![0, (-1 : ℂ)] := by
        ext i j
        rw [affineMatrix_def, Fin.sum_univ_two, Matrix.add_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
          stdDiagBasisFin_apply, stdDiagBasisFin_apply]
        fin_cases i <;> fin_cases j <;> simp [y]
      change (⟪v, (affineMatrix e7A₀ (stdDiagBasisFin 2) y).toEuclideanLin v⟫_ℂ).re ≤ 0
      rw [heq]
      have hterm : (⟪v, (Matrix.diagonal ![0, (-1 : ℂ)]).toEuclideanLin v⟫_ℂ).re =
          -‖v.ofLp 1‖ ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        have hc0 : ((Matrix.diagonal ![0, (-1 : ℂ)]).toEuclideanLin v).ofLp 0 = 0 := by
          simp [toLpLin_apply, mulVec, dotProduct]
        have hc1 : ((Matrix.diagonal ![0, (-1 : ℂ)]).toEuclideanLin v).ofLp 1 = -v.ofLp 1 := by
          simp [toLpLin_apply, mulVec, dotProduct]
        rw [hc0, hc1, inner_zero_right, zero_add, inner_neg_right, Complex.neg_re,
          inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [hterm]
      exact neg_nonpos.mpr (sq_nonneg _)
    have hp : realDotPairing 2 (y - 0) ![(1 / 2 : ℝ), -(1 / 2 : ℝ)] = -(1 / 2 : ℝ) := by
      simp [realDotPairing_apply, Fin.sum_univ_two, y]
    rw [hp] at h1
    linarith

end ErratumPropThree

/-! ### 4. Theorem 4 Counterexamples -/

section ErratumTheoremFour

/-- **E8a (Theorem 4 without `1 ∈ ℬ`)**: on `ℬ = ℂ · E₀₀`, `A₀ = diag(1, -1)` at `x = 0` is
balanced and `ℬ`-minimal (so `(1)` and `(5)` hold), while `(2)`, `(3)`, and `(4)` fail. -/
theorem erratum_thm4_nonunital :
    maxEigenvalue (affineMatrix e7A₀ e1Basis 0) =
        -minEigenvalue (affineMatrix e7A₀ e1Basis 0) ∧
      (0 : Fin 1 → ℝ) ∈ TauCeti.subdifferential (realDotPairing 1)
        (fun y ↦ (‖affineMatrix e7A₀ e1Basis y‖ : EReal)) 0 ∧
      IsMinimal e1Subalgebra (affineMatrix e7A₀ e1Basis 0) ∧
      (subspaceMoment (maxEigenspace (affineMatrix e7A₀ e1Basis 0)) e1Basis ∩
        subspaceMoment (minEigenspace (affineMatrix e7A₀ e1Basis 0)) e1Basis = ∅) ∧
      (jointNumericalRangeDensity (fun k ↦
          projMatrix (maxEigenspace (affineMatrix e7A₀ e1Basis 0)) * e1Basis k *
            projMatrix (maxEigenspace (affineMatrix e7A₀ e1Basis 0))) ∩
        jointNumericalRangeDensity (fun k ↦
          projMatrix (minEigenspace (affineMatrix e7A₀ e1Basis 0)) * e1Basis k *
            projMatrix (minEigenspace (affineMatrix e7A₀ e1Basis 0))) = {(0 : Fin 1 → ℝ)}) ∧
      ((0 : Fin 1 → ℝ) ∉ TauCeti.subdifferential (realDotPairing 1)
          (fun y ↦ (maxEigenvalue (affineMatrix e7A₀ e1Basis y) : EReal)) 0 +
        TauCeti.subdifferential (realDotPairing 1)
          (fun y ↦ ((-minEigenvalue (affineMatrix e7A₀ e1Basis y) : ℝ) : EReal)) 0) ∧
      ((0 : Fin 1 → ℝ) ∉ TauCeti.subdifferential (realDotPairing 1)
          (fun y ↦ (maxEigenvalue (affineMatrix e7A₀ e1Basis y) : EReal)) 0 +
        TauCeti.subdifferential (realDotPairing 1)
          (fun y ↦ (minEigenvalue (affineMatrix e7A₀ e1Basis y) : EReal)) 0) := by
  obtain ⟨hnorm, hmax, hmin⟩ := e7A₀_spectral_summary
  have hbal : maxEigenvalue (affineMatrix e7A₀ e1Basis 0) =
      -minEigenvalue (affineMatrix e7A₀ e1Basis 0) := by
    rw [affineMatrix_zero, hmax, hmin, neg_neg]
  have hminA : IsMinimal e1Subalgebra (affineMatrix e7A₀ e1Basis 0) := by
    rw [affineMatrix_zero, IsMinimal_def]
    intro C hC
    rw [mem_e1Subalgebra_iff] at hC
    calc ‖e7A₀‖ = 1 := hnorm
      _ = ‖(e7A₀ + C) 1 1‖ := by simp [hC.2.2]
      _ ≤ ‖e7A₀ + C‖ := Matrix.norm_apply_le_l2_opNorm (e7A₀ + C) 1 1
  have hsub0 : (0 : Fin 1 → ℝ) ∈ TauCeti.subdifferential (realDotPairing 1)
      (fun y ↦ (‖affineMatrix e7A₀ e1Basis y‖ : EReal)) 0 :=
    (zero_mem_subdifferential_l2_opNorm_affineMatrix_iff_isMinimal
      isOrthonormalHermitianBasis_e1Basis e7A₀_isHermitian 0).mpr hminA
  have hmom_max_sub :
      subspaceMoment (maxEigenspace (affineMatrix e7A₀ e1Basis 0)) e1Basis ⊆ {![(1 : ℝ)]} := by
    rw [affineMatrix_zero, subspaceMoment_eq_convexHull_inner]
    refine convexHull_min ?_ (convex_singleton _)
    rintro w ⟨v, hvS, hv1, hw⟩
    rw [mem_maxEigenspace_iff, hmax] at hvS
    have hv1' : v.ofLp 1 = 0 := by
      have h1' : -v.ofLp 1 = v.ofLp 1 := by
        simpa [toLpLin_apply, mulVec, dotProduct] using
          congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 1) hvS
      have h2 : (2 : ℂ) * v.ofLp 1 = 0 := by linear_combination -h1'
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hnsq : ‖v.ofLp 0‖ ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hv1, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv1', norm_zero] at h1
      simpa using h1
    have hlin0 : (e1Basis 0).toEuclideanLin v = v.ofLp 0 • EuclideanSpace.single (0 : Fin 2) 1 := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [toLpLin_apply, mulVec, dotProduct]
    ext k; obtain rfl := Fin.eq_zero k
    simp only [hw 0, hlin0, inner_smul_right, EuclideanSpace.inner_single_right,
      Matrix.cons_val_zero]
    rw [one_mul]
    have hre : (v.ofLp 0 * starRingEnd ℂ (v.ofLp 0)).re = ‖v.ofLp 0‖ ^ 2 := by
      rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact hre.trans hnsq
  have hmom_min_sub :
      subspaceMoment (minEigenspace (affineMatrix e7A₀ e1Basis 0)) e1Basis ⊆ {![(0 : ℝ)]} := by
    rw [affineMatrix_zero, subspaceMoment_eq_convexHull_inner]
    refine convexHull_min ?_ (convex_singleton _)
    rintro w ⟨v, hvS, _, hw⟩
    rw [mem_minEigenspace_iff, hmin] at hvS
    have hv0 : v.ofLp 0 = 0 := by
      have h0' : v.ofLp 0 = -v.ofLp 0 := by
        simpa [toLpLin_apply, mulVec, dotProduct] using
          congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) hvS
      have h2 : (2 : ℂ) * v.ofLp 0 = 0 := by linear_combination h0'
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hlin0 : (e1Basis 0).toEuclideanLin v = 0 := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [toLpLin_apply, mulVec, dotProduct, hv0]
    ext k; obtain rfl := Fin.eq_zero k
    rw [hw 0, hlin0, inner_zero_right, Complex.zero_re]
    rfl
  have hinter_emp : subspaceMoment (maxEigenspace (affineMatrix e7A₀ e1Basis 0)) e1Basis ∩
      subspaceMoment (minEigenspace (affineMatrix e7A₀ e1Basis 0)) e1Basis = ∅ := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have hm1 := hmom_max_sub h1
    have hm2 := hmom_min_sub h2
    rw [Set.mem_singleton_iff] at hm1 hm2
    have h0 := congrFun (hm1.symm.trans hm2) 0
    norm_num at h0
  have hPmin_eq : projMatrix (minEigenspace (affineMatrix e7A₀ e1Basis 0)) =
      Matrix.single (1 : Fin 2) 1 1 := by
    rw [affineMatrix_zero]
    apply toEuclideanLin.injective
    rw [toEuclideanLin_projMatrix]
    refine LinearMap.ext fun x ↦ ?_
    apply WithLp.ofLp_injective 2
    have hx_mem : WithLp.toLp 2 ![0, x.ofLp 1] ∈ minEigenspace e7A₀ := by
      rw [mem_minEigenspace_iff, hmin]
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [toLpLin_apply, mulVec, dotProduct]
    have hproj : (minEigenspace e7A₀).starProjection x = WithLp.toLp 2 ![0, x.ofLp 1] := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := x) hx_mem fun w hw ↦ ?_
      rw [mem_minEigenspace_iff, hmin] at hw
      have hw0 : w.ofLp 0 = 0 := by
        have h0' : w.ofLp 0 = -w.ofLp 0 := by
          simpa [toLpLin_apply, mulVec, dotProduct] using
            congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp 0) hw
        have h2 : (2 : ℂ) * w.ofLp 0 = 0 := by linear_combination h0'
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [PiLp.inner_apply, Fin.sum_univ_two, hw0]
      simp
    ext i
    simp only [ContinuousLinearMap.coe_coe, hproj]
    fin_cases i <;> simp [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hPmin_mul : projMatrix (minEigenspace (affineMatrix e7A₀ e1Basis 0)) * e1Basis 0 *
      projMatrix (minEigenspace (affineMatrix e7A₀ e1Basis 0)) = 0 := by
    rw [hPmin_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, e1Basis_apply]
  have hPmax_eq : projMatrix (maxEigenspace (affineMatrix e7A₀ e1Basis 0)) =
      Matrix.single (0 : Fin 2) 0 1 := by
    rw [affineMatrix_zero]
    apply toEuclideanLin.injective
    rw [toEuclideanLin_projMatrix]
    refine LinearMap.ext fun x ↦ ?_
    apply WithLp.ofLp_injective 2
    have hx_mem : WithLp.toLp 2 ![x.ofLp 0, 0] ∈ maxEigenspace e7A₀ := by
      rw [mem_maxEigenspace_iff, hmax]
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [toLpLin_apply, mulVec, dotProduct]
    have hproj : (maxEigenspace e7A₀).starProjection x = WithLp.toLp 2 ![x.ofLp 0, 0] := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := x) hx_mem fun w hw ↦ ?_
      rw [mem_maxEigenspace_iff, hmax] at hw
      have hw1 : w.ofLp 1 = 0 := by
        have h1' : -w.ofLp 1 = w.ofLp 1 := by
          simpa [toLpLin_apply, mulVec, dotProduct] using
            congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp 1) hw
        have h2 : (2 : ℂ) * w.ofLp 1 = 0 := by linear_combination -h1'
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [PiLp.inner_apply, Fin.sum_univ_two, hw1]
      simp
    ext i
    simp only [ContinuousLinearMap.coe_coe, hproj]
    fin_cases i <;> simp [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hjnr : jointNumericalRangeDensity (fun k ↦
        projMatrix (maxEigenspace (affineMatrix e7A₀ e1Basis 0)) * e1Basis k *
          projMatrix (maxEigenspace (affineMatrix e7A₀ e1Basis 0))) ∩
      jointNumericalRangeDensity (fun k ↦
        projMatrix (minEigenspace (affineMatrix e7A₀ e1Basis 0)) * e1Basis k *
          projMatrix (minEigenspace (affineMatrix e7A₀ e1Basis 0))) = {(0 : Fin 1 → ℝ)} := by
    ext w
    simp only [Set.mem_inter_iff, mem_jointNumericalRangeDensity_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨ρ, _, hρ⟩⟩
      ext k; obtain rfl := Fin.eq_zero k
      rw [← hρ 0, hPmin_mul, Matrix.mul_zero, trace_zero, Complex.zero_re, Pi.zero_apply]
    · rintro rfl
      refine ⟨⟨rankOneDensity (EuclideanSpace.single 1 1),
          rankOneDensity_mem_densityMatrices (by simp), fun k ↦ ?_⟩,
        ⟨rankOneDensity (EuclideanSpace.single 0 1),
          rankOneDensity_mem_densityMatrices (by simp), fun k ↦ ?_⟩⟩
      · obtain rfl := Fin.eq_zero k
        rw [hPmax_eq, re_trace_rankOneDensity_mul, re_dotProduct_single]
        simp [Matrix.mul_apply]
      · obtain rfl := Fin.eq_zero k
        rw [hPmin_mul, Matrix.mul_zero, trace_zero, Complex.zero_re, Pi.zero_apply]
  have hneg_min_not : (0 : Fin 1 → ℝ) ∉ TauCeti.subdifferential (realDotPairing 1)
        (fun y ↦ (maxEigenvalue (affineMatrix e7A₀ e1Basis y) : EReal)) 0 +
      TauCeti.subdifferential (realDotPairing 1)
        (fun y ↦ ((-minEigenvalue (affineMatrix e7A₀ e1Basis y) : ℝ) : EReal)) 0 := by
    rw [subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment e7A₀_isHermitian
        isOrthonormalHermitianBasis_e1Basis.isHermitian 0,
      subdifferential_neg_minEigenvalue_affineMatrix_eq_neg_subspaceMoment e7A₀_isHermitian
        isOrthonormalHermitianBasis_e1Basis.isHermitian 0,
      Set.mem_add]
    rintro ⟨a, ha, b, hb, hab⟩
    rw [Set.mem_neg] at hb
    have hmem : a ∈ subspaceMoment (maxEigenspace (affineMatrix e7A₀ e1Basis 0)) e1Basis ∩
        subspaceMoment (minEigenspace (affineMatrix e7A₀ e1Basis 0)) e1Basis :=
      ⟨ha, (eq_neg_of_add_eq_zero_left hab) ▸ hb⟩
    rw [hinter_emp] at hmem
    exact hmem
  have hconv_min_not : (0 : Fin 1 → ℝ) ∉ TauCeti.subdifferential (realDotPairing 1)
        (fun y ↦ (maxEigenvalue (affineMatrix e7A₀ e1Basis y) : EReal)) 0 +
      TauCeti.subdifferential (realDotPairing 1)
        (fun y ↦ (minEigenvalue (affineMatrix e7A₀ e1Basis y) : EReal)) 0 := by
    rw [Set.mem_add]
    rintro ⟨_, _, w, hw, _⟩
    rw [TauCeti.mem_subdifferential_coe_iff, affineMatrix_zero, hmin] at hw
    have hpos1 : minEigenvalue (affineMatrix e7A₀ e1Basis ![1]) ≤ -1 := by
      have hre : (⟪EuclideanSpace.single (1 : Fin 2) 1,
          (affineMatrix e7A₀ e1Basis ![1]).toEuclideanLin
            (EuclideanSpace.single (1 : Fin 2) 1)⟫_ℂ).re = -1 := by
        rw [re_dotProduct_single, affineMatrix_def, Fin.sum_univ_one, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, e1Basis_apply, e7A₀_apply]
        simp
      exact hre ▸ minEigenvalue_le_of_norm_eq_one _ (by simp)
    have hneg3 : minEigenvalue (affineMatrix e7A₀ e1Basis ![-3]) ≤ -2 := by
      have hre : (⟪EuclideanSpace.single (0 : Fin 2) 1,
          (affineMatrix e7A₀ e1Basis ![-3]).toEuclideanLin
            (EuclideanSpace.single (0 : Fin 2) 1)⟫_ℂ).re = -2 := by
        rw [re_dotProduct_single, affineMatrix_def, Fin.sum_univ_one, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, e1Basis_apply, e7A₀_apply]
        simp; norm_num
      exact hre ▸ minEigenvalue_le_of_norm_eq_one _ (by simp)
    have h1 := hw ![1]
    have h2 := hw ![-3]
    have hp1 : realDotPairing 1 (![1] - 0) w = w 0 := by simp [realDotPairing_apply]
    have hp2 : realDotPairing 1 (![-3] - 0) w = -3 * w 0 := by simp [realDotPairing_apply]
    rw [hp1] at h1
    rw [hp2] at h2
    linarith
  exact ⟨hbal, hsub0, hminA, hinter_emp, hjnr, hneg_min_not, hconv_min_not⟩

/-- **E8b (Theorem 4 item (2) with `1 ∈ ℬ`)**: on `ℬ = diagSubalgebra (Fin 2)` (`1 ∈ ℬ`) and
`A₀ = e6A₀` at `x = 0`, `A(0)` is balanced and `ℬ`-minimal (so `(1), (3), (4), (5)` hold), while
the convex sum `∂(λ_max ∘ A)(0) + ∂(λ_min ∘ A)(0)` does not contain `0` (being empty). -/
theorem erratum_thm4_unital_convex_min :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ diagSubalgebra (Fin 2) ∧
      maxEigenvalue (affineMatrix e6A₀ (stdDiagBasisFin 2) 0) =
        -minEigenvalue (affineMatrix e6A₀ (stdDiagBasisFin 2) 0) ∧
      IsMinimal (diagSubalgebra (Fin 2)) (affineMatrix e6A₀ (stdDiagBasisFin 2) 0) ∧
      (0 : Fin 2 → ℝ) ∉ TauCeti.subdifferential (realDotPairing 2)
          (fun y ↦ (maxEigenvalue (affineMatrix e6A₀ (stdDiagBasisFin 2) y) : EReal)) 0 +
        TauCeti.subdifferential (realDotPairing 2)
          (fun y ↦ (minEigenvalue (affineMatrix e6A₀ (stdDiagBasisFin 2) y) : EReal)) 0 := by
  have hbal : maxEigenvalue (affineMatrix e6A₀ (stdDiagBasisFin 2) 0) =
      -minEigenvalue (affineMatrix e6A₀ (stdDiagBasisFin 2) 0) := by
    rw [affineMatrix_zero]
    let vpos : EuclideanSpace ℂ (Fin 2) := ((Real.sqrt 2)⁻¹ : ℂ) • WithLp.toLp 2 ![1, (1 : ℂ)]
    let vneg : EuclideanSpace ℂ (Fin 2) := ((Real.sqrt 2)⁻¹ : ℂ) • WithLp.toLp 2 ![1, -(1 : ℂ)]
    have hvpos1 : ‖vpos‖ = 1 := norm_eq_one_of_sq <| by
      dsimp only [vpos]
      rw [norm_smul, mul_pow, norm_inv_sqrt2_C_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    have hvneg1 : ‖vneg‖ = 1 := norm_eq_one_of_sq <| by
      dsimp only [vneg]
      rw [norm_smul, mul_pow, norm_inv_sqrt2_C_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    have hnorm := l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue e6A₀_isHermitian
    rw [e6A₀_l2_opNorm] at hnorm
    have hmax_ge : 1 ≤ maxEigenvalue e6A₀ := by
      have hre : (⟪vpos, e6A₀.toEuclideanLin vpos⟫_ℂ).re = 1 := by
        simp only [vpos, PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
          PiLp.smul_apply, smul_eq_mul, e6A₀_apply, RCLike.inner_apply]
        norm_num [inv_sqrt2_mul_inv_sqrt2_C, Complex.inv_re]
      exact hre ▸ le_maxEigenvalue_of_norm_eq_one e6A₀ hvpos1
    have hmin_le : minEigenvalue e6A₀ ≤ -1 := by
      have hre : (⟪vneg, e6A₀.toEuclideanLin vneg⟫_ℂ).re = -1 := by
        simp only [vneg, PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
          PiLp.smul_apply, smul_eq_mul, e6A₀_apply, RCLike.inner_apply]
        norm_num [inv_sqrt2_mul_inv_sqrt2_C, Complex.inv_re]
      exact hre ▸ minEigenvalue_le_of_norm_eq_one e6A₀ hvneg1
    have hmax_le : maxEigenvalue e6A₀ ≤ 1 := hnorm ▸ le_max_left _ _
    have hneg_min_le : -minEigenvalue e6A₀ ≤ 1 := hnorm ▸ le_max_right _ _
    linarith
  have hminA : IsMinimal (diagSubalgebra (Fin 2)) (affineMatrix e6A₀ (stdDiagBasisFin 2) 0) := by
    rw [affineMatrix_zero, IsMinimal_def]
    intro C hC
    rw [mem_diagSubalgebra_iff] at hC
    calc ‖e6A₀‖ = 1 := e6A₀_l2_opNorm
      _ = ‖(e6A₀ + C) 0 1‖ := by simp [hC 0 1 (by decide)]
      _ ≤ ‖e6A₀ + C‖ := Matrix.norm_apply_le_l2_opNorm (e6A₀ + C) 0 1
  refine ⟨one_mem_diagSubalgebra (Fin 2), hbal, hminA, ?_⟩
  rw [erratum_prop3_item2.2, Set.add_empty]
  exact Set.notMem_empty 0

end ErratumTheoremFour

/-! ### 5. Section 4 Examples Counterexamples -/

section ErratumSectionFour

/-- **E9a (Example 1, line 918)**: `subspaceDensityMatrices ex1SubspaceS` strictly contains
coherent density matrices outside `{α • ex1P + (1 - α) • ex1Q | 0 ≤ α ≤ 1}`. -/
theorem erratum_ex1_density :
    let w : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![(1 / 2 : ℂ), 1 / 2, ((Real.sqrt 2)⁻¹ : ℂ)]
    rankOneDensity w ∈ subspaceDensityMatrices ex1SubspaceS ∧
      ∀ α : ℝ, rankOneDensity w ≠ (α : ℂ) • ex1P + ((1 - α : ℝ) : ℂ) • ex1Q := by
  intro w
  have hw_mem : w ∈ ex1SubspaceS := by
    rw [ex1SubspaceS_def, Submodule.mem_span_pair]
    refine ⟨((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ), ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [w, ex1VecS0_apply, ex1VecS1_apply, inv_sqrt2_mul_inv_sqrt2_C]
  have hw1 : ‖w‖ = 1 := norm_eq_one_of_sq <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : ‖w.ofLp 0‖ ^ 2 = 1 / 4 := by simp [w]; norm_num
    have h1 : ‖w.ofLp 1‖ ^ 2 = 1 / 4 := by simp [w]; norm_num
    have h2 : ‖w.ofLp 2‖ ^ 2 = 1 / 2 := norm_inv_sqrt2_C_sq
    linarith
  refine ⟨rankOneDensity_mem_subspaceDensityMatrices hw_mem hw1, fun α h ↦ ?_⟩
  have h02 := congrFun (congrFun h 0) 2
  simp only [w, rankOneDensity_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ex1P_apply, ex1Q_apply] at h02
  norm_num at h02

/-- **E9b (Example 1, line 947)**: `span {(1/√2, 1/√2, 0)}` lies inside `ex1SubspaceS` and is
not orthogonal to `ex1SubspaceS`. -/
theorem erratum_ex1_orth :
    Submodule.span ℂ {ex1VecS0} ≤ ex1SubspaceS ∧
      ¬ (ex1SubspaceS ⟂ Submodule.span ℂ {ex1VecS0}) := by
  have he0_mem : ex1VecS0 ∈ ex1SubspaceS := by
    rw [ex1SubspaceS_def]
    exact Submodule.subset_span (Set.mem_insert _ _)
  refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he0_mem), fun horth ↦ ?_⟩
  have h0 : ⟪ex1VecS0, ex1VecS0⟫_ℂ = 0 :=
    horth.inner_eq he0_mem (Submodule.subset_span (Set.mem_singleton _))
  have hre := congrArg Complex.re h0
  have hnorm1 : ‖ex1VecS0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [ex1VecS0_apply, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [inner_self_eq_norm_sq_to_K] at hre
  norm_cast at hre
  rw [hnorm1] at hre
  norm_num at hre

/-- **E9c (Example 2, line 1001)**: `subspaceDensityMatrices ex2SubspaceS` contains nondiagonal
coherent density matrices outside `{α E₀₀ + (1 - α) E₁₁ | 0 ≤ α ≤ 1}`. -/
theorem erratum_ex2_density :
    let u : EuclideanSpace ℂ (Fin 4) :=
      WithLp.toLp 2 ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ), 0, 0]
    rankOneDensity u ∈ subspaceDensityMatrices ex2SubspaceS ∧
      rankOneDensity u ∉ diagSubalgebra (Fin 4) ∧
      ∀ α : ℝ, rankOneDensity u ≠
        (α : ℂ) • rankOneDensity (EuclideanSpace.single (0 : Fin 4) 1) +
          ((1 - α : ℝ) : ℂ) • rankOneDensity (EuclideanSpace.single (1 : Fin 4) 1) := by
  intro u
  have hu_mem : u ∈ ex2SubspaceS := by
    rw [ex2SubspaceS_def, Submodule.mem_span_pair]
    refine ⟨((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ), ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [u]
  have hu1 : ‖u‖ = 1 := norm_eq_one_of_sq <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have h0 : ‖u.ofLp 0‖ ^ 2 = 1 / 2 := norm_inv_sqrt2_C_sq
    have h1 : ‖u.ofLp 1‖ ^ 2 = 1 / 2 := norm_inv_sqrt2_C_sq
    have h2 : ‖u.ofLp 2‖ ^ 2 = 0 := by simp [u]
    have h3 : ‖u.ofLp 3‖ ^ 2 = 0 := by simp [u]
    linarith
  refine ⟨rankOneDensity_mem_subspaceDensityMatrices hu_mem hu1, ?_, fun α h ↦ ?_⟩
  · rw [mem_diagSubalgebra_iff]
    intro hdiag
    have h01 := hdiag 0 1 (by decide)
    simp [u, rankOneDensity_apply, inv_sqrt2_mul_inv_sqrt2_C] at h01
  · have h01 := congrFun (congrFun h 0) 1
    simp [u, rankOneDensity_apply, inv_sqrt2_mul_inv_sqrt2_C] at h01

/-- **E10a (Example 3, line 1099)**: for `v = (0, 0, 1/√2, i/√2)`, the sixth coordinate of
`coordProjMap blockBasis (rankOneDensity v)` is `+(√2)⁻¹`, not `-(2/√2) Im(star(v₂) v₃)`. -/
theorem erratum_ex3_coord6_sign :
    let v : EuclideanSpace ℂ (Fin 4) :=
      WithLp.toLp 2 ![0, 0, ((Real.sqrt 2)⁻¹ : ℂ), Complex.I * ((Real.sqrt 2)⁻¹ : ℂ)]
    ‖v‖ = 1 ∧
      coordProjMap blockBasis (rankOneDensity v) 5 = (Real.sqrt 2)⁻¹ ∧
      coordProjMap blockBasis (rankOneDensity v) 5 ≠
        -(2 / Real.sqrt 2) * (star (v.ofLp 2) * v.ofLp 3).im := by
  intro v
  have hv1 : ‖v‖ = 1 := norm_eq_one_of_sq <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have h0 : ‖v.ofLp 0‖ ^ 2 = 0 := by simp [v]
    have h1 : ‖v.ofLp 1‖ ^ 2 = 0 := by simp [v]
    have h2 : ‖v.ofLp 2‖ ^ 2 = 1 / 2 := norm_inv_sqrt2_C_sq
    have h3 : ‖v.ofLp 3‖ ^ 2 = 1 / 2 := by
      change ‖Complex.I * ((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 2 = 1 / 2
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_inv_sqrt2_C_sq
    linarith
  have him : (star (v.ofLp 2) * v.ofLp 3).im = 1 / 2 := by
    have h2 : v.ofLp 2 = ((Real.sqrt 2)⁻¹ : ℂ) := rfl
    have h3 : v.ofLp 3 = Complex.I * ((Real.sqrt 2)⁻¹ : ℂ) := rfl
    rw [h2, h3, Complex.star_def, map_inv₀, Complex.conj_ofReal, mul_comm Complex.I _, ← mul_assoc,
      inv_sqrt2_mul_inv_sqrt2_C]
    norm_num
  have h5 : ∀ a b c d e f : ℝ, ![a, b, c, d, e, f] 5 = f := fun _ _ _ _ _ _ ↦ rfl
  have hc5 : coordProjMap blockBasis (rankOneDensity v) 5 = (Real.sqrt 2)⁻¹ := by
    rw [coordProjMap_blockBasis_rankOneDensity, h5, him]
    field_simp
  refine ⟨hv1, hc5, fun h ↦ ?_⟩
  rw [hc5, him] at h
  have hneg : -(2 / Real.sqrt 2) * (1 / 2 : ℝ) = -(Real.sqrt 2)⁻¹ := by
    field_simp
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  rw [hneg] at h
  linarith

/-- **E10b (Example 3, line 1101)**: at `ex3VecS = (1/2, 1/2, 1/2, 1/2)`, the sixth moment
coordinate equals `0`, not `-(1 / (2√2))`. -/
theorem erratum_ex3_coord6_eval :
    coordProjMap blockBasis (rankOneDensity ex3VecS) 5 = 0 ∧
      (0 : ℝ) ≠ -(1 / (2 * Real.sqrt 2)) := by
  refine ⟨?_, ?_⟩
  · rw [coordProjMap_blockBasis_rankOneDensity]
    simp [ex3VecS_apply]
  · have hpos : (0 : ℝ) < 1 / (2 * Real.sqrt 2) := by positivity
    linarith

/-- **E10c (Example 3, lines 1123–1128, matrix identification)**: the matrix printed with
positive off-diagonal `1/2` entries in Example 3 equals `lam • (ex3P - ex3Q) + mu • (ex3P + ex3Q)`
and differs from `ex3MinimalMatrix lam mu` whenever `mu ≠ 0`. -/
theorem erratum_ex3_printed_matrix_eq (lam mu : ℝ) :
    ((lam : ℂ) • (ex3P - ex3Q) + (mu : ℂ) • (ex3P + ex3Q)) =
      (lam : ℂ) • Matrix.of ![![0, 0, (1 / 2 : ℂ), 1 / 2], ![0, 0, 1 / 2, 1 / 2],
        ![1 / 2, 1 / 2, 0, 0], ![1 / 2, 1 / 2, 0, 0]] +
      (mu : ℂ) • Matrix.of ![![(1 / 2 : ℂ), 1 / 2, 0, 0], ![1 / 2, 1 / 2, 0, 0],
        ![0, 0, 1 / 2, 1 / 2], ![0, 0, 1 / 2, 1 / 2]] ∧
      (mu ≠ 0 →
        (lam : ℂ) • (ex3P - ex3Q) + (mu : ℂ) • (ex3P + ex3Q) ≠ ex3MinimalMatrix lam mu) := by
  refine ⟨?_, fun hmu h ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ex3P_apply,
      ex3Q_apply, ex3MinimalMatrix_apply] at h01
    norm_num at h01
    have hmu0 : (mu : ℂ) = 0 := by linear_combination h01
    exact hmu (Complex.ofReal_eq_zero.mp hmu0)

/-- **E10d (Example 3, lines 1123–1128, failure of `blockSubalgebra`-minimality)**: for all
`0 < mu < lam`, the printed matrix `(lam : ℂ) • (ex3P - ex3Q) + (mu : ℂ) • (ex3P + ex3Q)` is
not `blockSubalgebra`-minimal. -/
theorem erratum_ex3_not_minimal {lam mu : ℝ} (hmu : 0 < mu) (hml : mu < lam) :
    ¬ IsMinimal blockSubalgebra ((lam : ℂ) • (ex3P - ex3Q) + (mu : ℂ) • (ex3P + ex3Q)) := by
  intro hmin
  let M : Matrix (Fin 4) (Fin 4) ℂ := (lam : ℂ) • (ex3P - ex3Q) + (mu : ℂ) • (ex3P + ex3Q)
  let B : Matrix (Fin 4) (Fin 4) ℂ := -((mu : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
  have hB : B ∈ blockSubalgebra :=
    neg_mem (SMulMemClass.smul_mem _ one_mem_blockSubalgebra)
  have hle : ‖M‖ ≤ ‖M + B‖ := (IsMinimal_def _ _).mp hmin B hB
  have hS1 : ‖ex3VecS‖ = 1 := norm_eq_one_of_sq <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [ex3VecS_apply]; norm_num
  have hMS : M.toEuclideanLin ex3VecS = ((lam + mu : ℝ) : ℂ) • ex3VecS := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [M, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four, ex3VecS_apply] <;> ring
  have hM_ge : lam + mu ≤ ‖M‖ := by
    have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm ex3VecS
    have hlin : (Matrix.toEuclideanCLM (𝕜 := ℂ) M) ex3VecS = M.toEuclideanLin ex3VecS := rfl
    rw [Matrix.l2_opNorm_toEuclideanCLM, hlin, hMS, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), hS1, mul_one] at h
    simpa using h
  let E : Matrix (Fin 4) (Fin 4) ℂ := 1 - ex3P - ex3Q
  have hdiff : ((lam ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (M + B)ᴴ * (M + B) =
      ((lam ^ 2 - mu ^ 2 : ℝ) : ℂ) • (Eᴴ * E) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, B, E, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_four, map_inv₀,
        Complex.conj_ofNat] <;> ring
  have hMB_le : ‖M + B‖ ≤ lam := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _)), mul_pow]
    have hlin_norm : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (M + B)) v‖ ^ 2 =
        (⟪v, ((M + B)ᴴ * (M + B)).toEuclideanLin v⟫_ℂ).re := by
      have hc : (Matrix.toEuclideanCLM (𝕜 := ℂ) (M + B)) v = (M + B).toEuclideanLin v := rfl
      have hquad := congrArg Complex.re
        (Matrix.inner_toEuclideanLin_toEuclideanLin (M + B) (1 : Matrix (Fin 4) (Fin 4) ℂ) v)
      simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one] at hquad
      rw [hc, ← hquad, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hE_norm : (⟪v, (Eᴴ * E).toEuclideanLin v⟫_ℂ).re = ‖E.toEuclideanLin v‖ ^ 2 := by
      have hquad := congrArg Complex.re
        (Matrix.inner_toEuclideanLin_toEuclideanLin E (1 : Matrix (Fin 4) (Fin 4) ℂ) v)
      simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one] at hquad
      rw [← hquad, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h1_norm : (⟪v, (1 : Matrix (Fin 4) (Fin 4) ℂ).toEuclideanLin v⟫_ℂ).re = ‖v‖ ^ 2 := by
      rw [Matrix.toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hinner := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℂ ↦
      (⟪v, N.toEuclideanLin v⟫_ℂ).re) hdiff
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      inner_sub_right, inner_smul_right, Complex.sub_re, ← Complex.real_smul,
      Complex.smul_re, smul_eq_mul, h1_norm, hE_norm] at hinner
    have hnonneg : 0 ≤ (lam ^ 2 - mu ^ 2) * ‖E.toEuclideanLin v‖ ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    linarith
  linarith

end ErratumSectionFour

end Papers.arxiv_2604_16041

end
