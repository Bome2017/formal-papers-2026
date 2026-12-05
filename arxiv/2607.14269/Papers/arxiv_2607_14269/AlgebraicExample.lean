module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Graf, Ioannis G. Kevrekidis, Alex
   Townsend, "Blow-up Parameter Landscapes for Polynomial Dynamical Systems", arXiv:2607.14269
   (v1), https://arxiv.org/abs/2607.14269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14269.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Example `ex:alg`: Planar Quadratic System with `2`, `4`, and `6` Equilibria at Infinity

This module formalizes Example `ex:alg` (`BlowupLandscapesarxiv.tex:679-706`) from Supplementary
Material Section `sec:discbound` of Graf, Kevrekidis, and Townsend, *Blow-up Parameter
Landscapes for Polynomial Dynamical Systems* (`arXiv:2607.14269v1`), proving the exact
tangential field formula at infinity, the `2`/`4`/`6` equilibria classification across `1 + 4λ < 0`,
`1 + 4λ = 0`, and `1 + 4λ > 0`, and the exact algebraic discriminant locus `X_A = {-1/4}`.

## Main declarations

* `Papers.arxiv_2607_14269.exAlgField`: parameterized planar quadratic system
  `ẋ₁ = x₁²`, `ẋ₂ = λ x₁² - x₂²`.
* `Papers.arxiv_2607_14269.infTangentialField_exAlgField`,
  `Papers.arxiv_2607_14269.infTangentialField_exAlgField_on_circle`: exact tangential field on
  `S¹`.
* `Papers.arxiv_2607_14269.exAlgField_equilibria_lt`,
  `Papers.arxiv_2607_14269.exAlgField_equilibria_eq`,
  `Papers.arxiv_2607_14269.exAlgField_equilibria_gt` (plus exact `.ncard` counts `2`, `4`, `6`).
* `Papers.arxiv_2607_14269.det_fderiv_exAlgField_static`,
  `Papers.arxiv_2607_14269.radialEigenvalue_exAlgField_nz_eq`,
  `Papers.arxiv_2607_14269.det_fderiv_exAlgField_nz_eq`,
  `Papers.arxiv_2607_14269.algDiscriminant_exAlgField`: exact Jacobian determinants and proof
  that `X_A = {-1/4}`.

## Source correspondence

* `BlowupLandscapesarxiv.tex`: Supplementary Material Section `sec:discbound`, Example `ex:alg`
  (lines `679–706`).
-/

public section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2607_14269

/-! ### Private Helpers -/

section Helpers

private noncomputable def coordCLM {d : ℕ} (k : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private lemma coordCLM_apply {d : ℕ} (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordCLM k z = z k := rfl

private lemma coordCLM_single {d : ℕ} (k j : Fin d) :
    coordCLM k (EuclideanSpace.single j (1 : ℝ)) = if k = j then 1 else 0 := by
  simp [coordCLM_apply, PiLp.single_apply]

private lemma hasFDerivAt_coord {d : ℕ} (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) (coordCLM k) z :=
  (coordCLM k).hasFDerivAt

private lemma hasFDerivAt_toLp {d : ℕ} {φ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ' : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, HasFDerivAt (φ i) (φ' i) z) :
    HasFDerivAt (fun x ↦ WithLp.toLp 2 (fun i ↦ φ i x))
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi φ')) z := by
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp z
    (hasFDerivAt_pi.mpr hφ)

private lemma det_fderiv_eq_matrix_det {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    LinearMap.det (fderiv ℝ G z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (Matrix.of fun i j : Fin d ↦ (fderiv ℝ G z (EuclideanSpace.single j 1)) i).det := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hdet := LinearMap.det_toMatrix b.toBasis
    (fderiv ℝ G z : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  rw [← hdet]
  congr 1

private lemma norm_eq_one_fin2_iff (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ = 1 ↔ z 0 ^ 2 + z 1 ^ 2 = 1 := by
  constructor
  · intro hz
    have h := congr_arg (· ^ 2) hz
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h
    simpa [Fin.sum_univ_two] using h
  · intro hsq
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hsq]

private lemma toLp2_ne_of_zero {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂) :
    (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![a₂, b₂] := by
  intro heq
  exact h (by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)

private lemma toLp2_ne_of_one {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≠ b₂) :
    (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![a₂, b₂] := by
  intro heq
  exact h (by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq)

private lemma isHomogeneous_X_pow {d : ℕ} (i : Fin d) (k : ℕ) :
    (MvPolynomial.X i ^ k : MvPolynomial (Fin d) ℝ).IsHomogeneous k := by
  simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow k

private lemma isHomogeneous_C_mul_X_pow {d : ℕ} (c : ℝ) (i : Fin d) (k : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X i ^ k : MvPolynomial (Fin d) ℝ).IsHomogeneous k := by
  simpa using (MvPolynomial.isHomogeneous_C (Fin d) c).mul (isHomogeneous_X_pow i k)

end Helpers

/-! ### Example `ex:alg`: Planar Quadratic System (`2`, `4`, `6` Equilibria at Infinity) -/

section ExAlg

/-- Parameterized planar quadratic system `ẋ₁ = x₁²`, `ẋ₂ = λ x₁² - x₂²` (`ex:alg`). -/
noncomputable def exAlgField : ParamPolyField 2 1 :=
  ![MvPolynomial.X (Sum.inl 0) ^ 2,
    MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 0) ^ 2 -
      MvPolynomial.X (Sum.inl 1) ^ 2]

theorem exAlgField_def :
    exAlgField =
      ![MvPolynomial.X (Sum.inl 0) ^ 2,
        MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl 0) ^ 2 -
          MvPolynomial.X (Sum.inl 1) ^ 2] := (rfl)

private lemma specializeParam_exAlgField_zero (lam : ℝ) :
    specializeParam exAlgField ![lam] 0 = MvPolynomial.X 0 ^ 2 := by
  rw [specializeParam_apply, exAlgField_def]
  simp

private lemma specializeParam_exAlgField_one (lam : ℝ) :
    specializeParam exAlgField ![lam] 1 =
      MvPolynomial.C lam * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 := by
  rw [specializeParam_apply, exAlgField_def]
  simp [MvPolynomial.eval₂_sub]

/-- The state degree of `exAlgField` is `2` for every parameter `λ ∈ ℝ`. -/
theorem polyFieldDeg_exAlgField (lam : ℝ) :
    polyFieldDeg (specializeParam exAlgField ![lam]) = 2 := by
  have hd0 : (specializeParam exAlgField ![lam] 0).totalDegree = 2 := by
    rw [specializeParam_exAlgField_zero, MvPolynomial.totalDegree_X_pow]
  have hd1 : (specializeParam exAlgField ![lam] 1).totalDegree ≤ 2 := by
    rw [specializeParam_exAlgField_one, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add])
    · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X_pow]
  rw [polyFieldDeg_def]
  refine le_antisymm (Finset.sup_le fun i _ ↦ by fin_cases i <;> [exact hd0.le; exact hd1]) ?_
  calc
    2 = (specializeParam exAlgField ![lam] 0).totalDegree := hd0.symm
    _ ≤ Finset.univ.sup fun i ↦ (specializeParam exAlgField ![lam] i).totalDegree :=
        Finset.le_sup (f := fun i ↦ (specializeParam exAlgField ![lam] i).totalDegree)
          (Finset.mem_univ (0 : Fin 2))

/-- `exAlgField` is homogeneous of degree `2`, so `f₂ = f`. -/
theorem homogTerm_exAlgField (lam : ℝ) :
    homogTerm (specializeParam exAlgField ![lam]) 2 = specializeParam exAlgField ![lam] := by
  ext1 i
  rw [homogTerm_apply]
  fin_cases i <;> dsimp only
  · change (MvPolynomial.homogeneousComponent 2) (specializeParam exAlgField ![lam] (0 : Fin 2)) =
        specializeParam exAlgField ![lam] (0 : Fin 2)
    rw [specializeParam_exAlgField_zero]
    exact MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_X_pow 0 2)
  · change (MvPolynomial.homogeneousComponent 2) (specializeParam exAlgField ![lam] (1 : Fin 2)) =
        specializeParam exAlgField ![lam] (1 : Fin 2)
    rw [specializeParam_exAlgField_one]
    exact MvPolynomial.homogeneousComponent_eq_self
      ((isHomogeneous_C_mul_X_pow lam 0 2).sub (isHomogeneous_X_pow 1 2))

private lemma eval_homogTerm_exAlgField (lam : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    evalPolyField (homogTerm (specializeParam exAlgField ![lam]) 2) z =
      WithLp.toLp 2 ![z 0 ^ 2, lam * z 0 ^ 2 - z 1 ^ 2] := by
  rw [homogTerm_exAlgField]
  ext i
  fin_cases i
  · simp [evalPolyField_apply, specializeParam_exAlgField_zero]
  · simp [evalPolyField_apply, specializeParam_exAlgField_one]

/-- Exact component formula for `g̃(z)` on `exAlgField` (`BlowupLandscapesarxiv.tex:689-691`). -/
theorem infTangentialField_exAlgField (lam : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    infTangentialField (specializeParam exAlgField ![lam]) 2 z =
      WithLp.toLp 2
        ![z 0 ^ 2 - (z 0 ^ 3 + lam * z 0 ^ 2 * z 1 - z 1 ^ 3) * z 0,
          lam * z 0 ^ 2 - z 1 ^ 2 -
            (z 0 ^ 3 + lam * z 0 ^ 2 * z 1 - z 1 ^ 3) * z 1] := by
  rw [infTangentialField_apply, eval_homogTerm_exAlgField, ODE.sphereProject_apply]
  have hinner :
      ⟪z, WithLp.toLp 2 ![z 0 ^ 2, lam * z 0 ^ 2 - z 1 ^ 2]⟫ =
        z 0 ^ 3 + lam * z 0 ^ 2 * z 1 - z 1 ^ 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hinner]
  ext i
  fin_cases i <;> simp

/-- Factored tangential field at infinity on `‖z‖ = 1` (`BlowupLandscapesarxiv.tex:692-695`). -/
theorem infTangentialField_exAlgField_on_circle (lam : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ‖z‖ = 1) :
    infTangentialField (specializeParam exAlgField ![lam]) 2 z =
      WithLp.toLp 2
        ![z 0 * z 1 * (z 0 * z 1 - lam * z 0 ^ 2 + z 1 ^ 2),
          z 0 ^ 2 * (lam * z 0 ^ 2 - z 0 * z 1 - z 1 ^ 2)] := by
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := (norm_eq_one_fin2_iff z).mp hz
  rw [infTangentialField_exAlgField]
  ext i
  fin_cases i
  · exact show z 0 ^ 2 - (z 0 ^ 3 + lam * z 0 ^ 2 * z 1 - z 1 ^ 3) * z 0 =
        z 0 * z 1 * (z 0 * z 1 - lam * z 0 ^ 2 + z 1 ^ 2) by
      linear_combination -(z 0 ^ 2) * hsq
  · exact show lam * z 0 ^ 2 - z 1 ^ 2 - (z 0 ^ 3 + lam * z 0 ^ 2 * z 1 - z 1 ^ 3) * z 1 =
        z 0 ^ 2 * (lam * z 0 ^ 2 - z 0 * z 1 - z 1 ^ 2) by
      linear_combination -(lam * z 0 ^ 2 - z 1 ^ 2) * hsq

/-- The points `(0, ±1)` are equilibria at infinity of `exAlgField` for every `λ ∈ ℝ`. -/
theorem isEquilibriumAtInf_exAlgField_static (lam : ℝ) :
    IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 (WithLp.toLp 2 ![0, 1]) ∧
      IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 (WithLp.toLp 2 ![0, -1]) := by
  refine ⟨?_, ?_⟩
  · rw [isEquilibriumAtInf_iff, norm_eq_one_fin2_iff, infTangentialField_exAlgField]
    refine ⟨by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp
  · rw [isEquilibriumAtInf_iff, norm_eq_one_fin2_iff, infTangentialField_exAlgField]
    refine ⟨by norm_num, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp; norm_num

/-- For `z` on the unit circle with `z₀ ≠ 0`, `z` is an equilibrium at infinity of `exAlgField`
iff `λ z₀² - z₀ z₁ - z₁² = 0` (`BlowupLandscapesarxiv.tex:697-700`). -/
theorem isEquilibriumAtInf_exAlgField_nz_iff (lam : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ‖z‖ = 1) (hz0 : z 0 ≠ 0) :
    IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 z ↔
      lam * z 0 ^ 2 - z 0 * z 1 - z 1 ^ 2 = 0 := by
  rw [isEquilibriumAtInf_iff, infTangentialField_exAlgField_on_circle lam hz]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hz, ?_⟩⟩
  · have h1 : (WithLp.toLp 2 ![z 0 * z 1 * (z 0 * z 1 - lam * z 0 ^ 2 + z 1 ^ 2),
        z 0 ^ 2 * (lam * z 0 ^ 2 - z 0 * z 1 - z 1 ^ 2)] :
        EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
      rw [h.2]; rfl
    simp only [Matrix.cons_val_one] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hz0)
  · ext i
    fin_cases i
    · exact show z 0 * z 1 * (z 0 * z 1 - lam * z 0 ^ 2 + z 1 ^ 2) = 0 by
        linear_combination -z 0 * z 1 * h
    · exact show z 0 ^ 2 * (lam * z 0 ^ 2 - z 0 * z 1 - z 1 ^ 2) = 0 by
        linear_combination z 0 ^ 2 * h

private lemma exAlgField_quad_iff {lam z0 z1 : ℝ} (hz0 : z0 ≠ 0) :
    lam * z0 ^ 2 - z0 * z1 - z1 ^ 2 = 0 ↔ (2 * (z1 / z0) + 1) ^ 2 = 1 + 4 * lam := by
  have h1 : lam * z0 ^ 2 - z0 * z1 - z1 ^ 2 =
      -(z0 ^ 2 * ((z1 / z0) ^ 2 + (z1 / z0) - lam)) := by
    field_simp [hz0]
    ring
  have h2 : (2 * (z1 / z0) + 1) ^ 2 - (1 + 4 * lam) =
      4 * ((z1 / z0) ^ 2 + (z1 / z0) - lam) := by ring
  constructor
  · intro h
    rw [h1, neg_eq_zero, mul_eq_zero] at h
    have hq := h.resolve_left (pow_ne_zero 2 hz0)
    linarith
  · intro h
    have hq : (z1 / z0) ^ 2 + (z1 / z0) - lam = 0 := by linarith
    rw [h1, hq, mul_zero, neg_zero]

private lemma exAlgField_eq_static_of_z0_eq_zero {lam : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 z) (hz0 : z 0 = 0) :
    z = WithLp.toLp 2 ![0, 1] ∨ z = WithLp.toLp 2 ![0, -1] := by
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 :=
    (norm_eq_one_fin2_iff z).mp ((isEquilibriumAtInf_iff _ _ _).mp hz).1
  rw [hz0, zero_pow two_ne_zero, zero_add] at hsq
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · left; ext i; fin_cases i <;> simp [hz0, h1]
  · right; ext i; fin_cases i <;> simp [hz0, h1]

private lemma exAlgField_mem_of_root_aux {lam a b : ℝ} (hnorm : a ^ 2 + b ^ 2 = 1)
    (ha : a ≠ 0) (hq : lam * a ^ 2 - a * b - b ^ 2 = 0) :
    IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 (WithLp.toLp 2 ![a, b]) := by
  have hn : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [norm_eq_one_fin2_iff]
    simpa using hnorm
  rw [isEquilibriumAtInf_exAlgField_nz_iff lam hn (by simpa using ha)]
  simpa using hq

private lemma exAlgField_mem_of_root {lam u : ℝ} (hu : u ^ 2 + u - lam = 0) :
    IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2
        (WithLp.toLp 2 ![1 / √(1 + u ^ 2), u / √(1 + u ^ 2)]) ∧
      IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2
        (WithLp.toLp 2 ![-(1 / √(1 + u ^ 2)), -(u / √(1 + u ^ 2))]) := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
  have hne : √(1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨exAlgField_mem_of_root_aux ?_ (by positivity) ?_,
      exAlgField_mem_of_root_aux ?_ (neg_ne_zero.mpr (by positivity)) ?_⟩ <;>
  · field_simp [hne]
    nlinarith [hsq, hu]

/-- When `1 + 4 * λ < 0`, `exAlgField` has only the two equilibria `(0, ±1)` at infinity. -/
theorem exAlgField_equilibria_lt (lam : ℝ) (hlam : 1 + 4 * lam < 0) :
    {z | IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 z} =
      {WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz
    by_cases hz0 : z 0 = 0
    · simpa using exAlgField_eq_static_of_z0_eq_zero hz hz0
    · have hz' := (isEquilibriumAtInf_iff _ _ _).mp hz
      have hq := (isEquilibriumAtInf_exAlgField_nz_iff lam hz'.1 hz0).mp hz
      have hsq := (exAlgField_quad_iff hz0).mp hq
      nlinarith [sq_nonneg (2 * (z 1 / z 0) + 1)]
  · rintro (rfl | rfl)
    · exact (isEquilibriumAtInf_exAlgField_static lam).1
    · exact (isEquilibriumAtInf_exAlgField_static lam).2

/-- Distinctness and exact count (`2`) of equilibria at infinity when `1 + 4 * λ < 0`. -/
theorem exAlgField_equilibria_ncard_lt (lam : ℝ) (hlam : 1 + 4 * lam < 0) :
    ({z | IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 z}).ncard = 2 := by
  rw [exAlgField_equilibria_lt lam hlam, Set.ncard_pair (toLp2_ne_of_one (by norm_num))]

/-- When `1 + 4 * λ = 0` (`λ = -1/4`), `exAlgField` has exactly four equilibria at infinity:
`(0, ±1)` and `±(2/√5, -1/√5)` (`BlowupLandscapesarxiv.tex:703-706`). -/
theorem exAlgField_equilibria_eq (lam : ℝ) (hlam : 1 + 4 * lam = 0) :
    {z | IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 z} =
      {WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1],
        WithLp.toLp 2 ![2 / √5, -1 / √5], WithLp.toLp 2 ![-(2 / √5), 1 / √5]} := by
  have hlam' : lam = -1 / 4 := by linarith
  subst hlam'
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz
    by_cases hz0 : z 0 = 0
    · rcases exAlgField_eq_static_of_z0_eq_zero hz hz0 with rfl | rfl <;> simp
    · have hz' := (isEquilibriumAtInf_iff _ _ _).mp hz
      have hq := (isEquilibriumAtInf_exAlgField_nz_iff (-1 / 4) hz'.1 hz0).mp hz
      have hsq := (exAlgField_quad_iff hz0).mp hq
      have hratio : 2 * (z 1 / z 0) + 1 = 0 := by nlinarith
      have hz1 : z 1 = -(z 0 / 2) := by
        have : z 1 / z 0 = -1 / 2 := by linarith
        field_simp [hz0] at this ⊢
        linarith
      have hnorm : z 0 ^ 2 + z 1 ^ 2 = 1 := (norm_eq_one_fin2_iff z).mp hz'.1
      have hsq0 : z 0 ^ 2 = (2 / √5) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        nlinarith [hz1, hnorm]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq0 with h0 | h0
      · right; right; left
        ext i; fin_cases i
        · simp [h0]
        · simp [hz1, h0]; ring
      · right; right; right
        ext i; fin_cases i
        · simp [h0]
        · simp [hz1, h0]; ring
  · rintro (rfl | rfl | rfl | rfl)
    · exact (isEquilibriumAtInf_exAlgField_static (-1 / 4)).1
    · exact (isEquilibriumAtInf_exAlgField_static (-1 / 4)).2
    · have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hne5 : √5 ≠ 0 := by positivity
      have hn : ‖(WithLp.toLp 2 ![2 / √5, -1 / √5] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [norm_eq_one_fin2_iff]; simp; field_simp [hne5]; linarith [hsq5]
      rw [isEquilibriumAtInf_exAlgField_nz_iff _ hn (by simp)]
      simp; field_simp [hne5]; linarith [hsq5]
    · have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hne5 : √5 ≠ 0 := by positivity
      have hn : ‖(WithLp.toLp 2 ![-(2 / √5), 1 / √5] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [norm_eq_one_fin2_iff]; simp; field_simp [hne5]; linarith [hsq5]
      rw [isEquilibriumAtInf_exAlgField_nz_iff _ hn (by simp)]
      simp; field_simp [hne5]; linarith [hsq5]

/-- Distinctness and exact count (`4`) of equilibria at infinity when `1 + 4 * λ = 0`. -/
theorem exAlgField_equilibria_ncard_eq (lam : ℝ) (hlam : 1 + 4 * lam = 0) :
    ({z | IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 z}).ncard = 4 := by
  rw [exAlgField_equilibria_eq lam hlam]
  have hne5 : (2 / √5 : ℝ) ≠ 0 := by positivity
  have h1not : WithLp.toLp 2 ![0, (1 : ℝ)] ∉
      ({WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![2 / √5, -1 / √5],
        WithLp.toLp 2 ![-(2 / √5), 1 / √5]} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro (h | h | h)
    · exact toLp2_ne_of_one (by norm_num) h
    · exact toLp2_ne_of_zero hne5.symm h
    · exact toLp2_ne_of_zero (neg_ne_zero.mpr hne5).symm h
  have h2not : WithLp.toLp 2 ![0, (-1 : ℝ)] ∉
      ({WithLp.toLp 2 ![2 / √5, -1 / √5],
        WithLp.toLp 2 ![-(2 / √5), 1 / √5]} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro (h | h)
    · exact toLp2_ne_of_zero hne5.symm h
    · exact toLp2_ne_of_zero (neg_ne_zero.mpr hne5).symm h
  have h3not : WithLp.toLp 2 ![2 / √5, -1 / √5] ∉
      ({WithLp.toLp 2 ![-(2 / √5), 1 / √5]} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro h
    exact toLp2_ne_of_zero (by linarith [show (0 : ℝ) < 2 / √5 by positivity])
      (Set.mem_singleton_iff.mp h)
  rw [Set.ncard_insert_of_notMem h1not, Set.ncard_insert_of_notMem h2not,
    Set.ncard_insert_of_notMem h3not, Set.ncard_singleton]

/-- When `0 < 1 + 4 * λ`, `exAlgField` has six distinct equilibria at infinity: `(0, ±1)` and
`±(1/√(1 + u²), u/√(1 + u²))` for `u = (-1 ± √(1 + 4 λ)) / 2`. -/
theorem exAlgField_equilibria_gt (lam : ℝ) (hlam : 0 < 1 + 4 * lam) :
    let u₁ := (-1 + √(1 + 4 * lam)) / 2
    let u₂ := (-1 - √(1 + 4 * lam)) / 2
    {z | IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 z} =
      {WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1],
        WithLp.toLp 2 ![1 / √(1 + u₁ ^ 2), u₁ / √(1 + u₁ ^ 2)],
        WithLp.toLp 2 ![-(1 / √(1 + u₁ ^ 2)), -(u₁ / √(1 + u₁ ^ 2))],
        WithLp.toLp 2 ![1 / √(1 + u₂ ^ 2), u₂ / √(1 + u₂ ^ 2)],
        WithLp.toLp 2 ![-(1 / √(1 + u₂ ^ 2)), -(u₂ / √(1 + u₂ ^ 2))]} := by
  intro u₁ u₂
  have hs : √(1 + 4 * lam) ^ 2 = 1 + 4 * lam := Real.sq_sqrt hlam.le
  have hu₁ : u₁ ^ 2 + u₁ - lam = 0 := by
    dsimp [u₁]
    nlinarith [hs]
  have hu₂ : u₂ ^ 2 + u₂ - lam = 0 := by
    dsimp [u₂]
    nlinarith [hs]
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz
    by_cases hz0 : z 0 = 0
    · rcases exAlgField_eq_static_of_z0_eq_zero hz hz0 with rfl | rfl <;> simp
    · have hz' := (isEquilibriumAtInf_iff _ _ _).mp hz
      have hq := (isEquilibriumAtInf_exAlgField_nz_iff lam hz'.1 hz0).mp hz
      have hsq := (exAlgField_quad_iff hz0).mp hq
      rw [← hs] at hsq
      have hnorm : z 0 ^ 2 + z 1 ^ 2 = 1 := (norm_eq_one_fin2_iff z).mp hz'.1
      have hcases : z 1 / z 0 = u₁ ∨ z 1 / z 0 = u₂ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · left; dsimp [u₁]; linarith
        · right; dsimp [u₂]; linarith
      rcases hcases with hr | hr
      · have hz1 : z 1 = u₁ * z 0 := (div_eq_iff hz0).mp hr
        have hpos1 : 0 < 1 + u₁ ^ 2 := by positivity
        have hsq0 : z 0 ^ 2 = (1 / √(1 + u₁ ^ 2)) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt hpos1.le]
          have : z 0 ^ 2 * (1 + u₁ ^ 2) = 1 := by
            rw [hz1] at hnorm
            linear_combination hnorm
          field_simp [hpos1.ne']
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq0 with h0 | h0
        · right; right; left
          ext i; fin_cases i
          · simp [h0]
          · simp [hz1, h0]; ring
        · right; right; right; left
          ext i; fin_cases i
          · simp [h0]
          · simp [hz1, h0]; ring
      · have hz1 : z 1 = u₂ * z 0 := (div_eq_iff hz0).mp hr
        have hpos2 : 0 < 1 + u₂ ^ 2 := by positivity
        have hsq0 : z 0 ^ 2 = (1 / √(1 + u₂ ^ 2)) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt hpos2.le]
          have : z 0 ^ 2 * (1 + u₂ ^ 2) = 1 := by
            rw [hz1] at hnorm
            linear_combination hnorm
          field_simp [hpos2.ne']
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq0 with h0 | h0
        · right; right; right; right; left
          ext i; fin_cases i
          · simp [h0]
          · simp [hz1, h0]; ring
        · right; right; right; right; right
          ext i; fin_cases i
          · simp [h0]
          · simp [hz1, h0]; ring
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact (isEquilibriumAtInf_exAlgField_static lam).1
    · exact (isEquilibriumAtInf_exAlgField_static lam).2
    · exact (exAlgField_mem_of_root hu₁).1
    · exact (exAlgField_mem_of_root hu₁).2
    · exact (exAlgField_mem_of_root hu₂).1
    · exact (exAlgField_mem_of_root hu₂).2

/-- Distinctness and exact count (`6`) of equilibria at infinity when `0 < 1 + 4 * λ`. -/
theorem exAlgField_equilibria_ncard_gt (lam : ℝ) (hlam : 0 < 1 + 4 * lam) :
    ({z | IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 z}).ncard = 6 := by
  rw [exAlgField_equilibria_gt lam hlam]
  set u₁ := (-1 + √(1 + 4 * lam)) / 2
  set u₂ := (-1 - √(1 + 4 * lam)) / 2
  set s₁ := √(1 + u₁ ^ 2)
  set s₂ := √(1 + u₂ ^ 2)
  have hs : 0 < √(1 + 4 * lam) := Real.sqrt_pos.mpr hlam
  have hs₁ : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
  have hs₂ : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
  have hu_ne : u₁ ≠ u₂ := by
    dsimp [u₁, u₂]; linarith
  have hratio_ne : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
      WithLp.toLp 2 ![a, u₁ * a] ≠ WithLp.toLp 2 ![b, u₂ * b] := by
    intro a b _ hb h
    have h0 : a = b := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 : u₁ * a = u₂ * b := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [h0] at h1
    exact hu_ne (mul_right_cancel₀ hb h1)
  have h1p : (1 / s₁ : ℝ) > 0 := by positivity
  have h2p : (1 / s₂ : ℝ) > 0 := by positivity
  have hn1 : WithLp.toLp 2 ![0, (1 : ℝ)] ∉
      ({WithLp.toLp 2 ![0, -1],
        WithLp.toLp 2 ![1 / s₁, u₁ / s₁], WithLp.toLp 2 ![-(1 / s₁), -(u₁ / s₁)],
        WithLp.toLp 2 ![1 / s₂, u₂ / s₂], WithLp.toLp 2 ![-(1 / s₂), -(u₂ / s₂)]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro (h | h | h | h | h)
    · exact toLp2_ne_of_one (by norm_num) h
    · exact toLp2_ne_of_zero h1p.ne'.symm h
    · exact toLp2_ne_of_zero (neg_ne_zero.mpr h1p.ne').symm h
    · exact toLp2_ne_of_zero h2p.ne'.symm h
    · exact toLp2_ne_of_zero (neg_ne_zero.mpr h2p.ne').symm h
  have hn2 : WithLp.toLp 2 ![0, (-1 : ℝ)] ∉
      ({WithLp.toLp 2 ![1 / s₁, u₁ / s₁], WithLp.toLp 2 ![-(1 / s₁), -(u₁ / s₁)],
        WithLp.toLp 2 ![1 / s₂, u₂ / s₂], WithLp.toLp 2 ![-(1 / s₂), -(u₂ / s₂)]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro (h | h | h | h)
    · exact toLp2_ne_of_zero h1p.ne'.symm h
    · exact toLp2_ne_of_zero (neg_ne_zero.mpr h1p.ne').symm h
    · exact toLp2_ne_of_zero h2p.ne'.symm h
    · exact toLp2_ne_of_zero (neg_ne_zero.mpr h2p.ne').symm h
  have hn3 : WithLp.toLp 2 ![1 / s₁, u₁ / s₁] ∉
      ({WithLp.toLp 2 ![-(1 / s₁), -(u₁ / s₁)],
        WithLp.toLp 2 ![1 / s₂, u₂ / s₂], WithLp.toLp 2 ![-(1 / s₂), -(u₂ / s₂)]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro (h | h | h)
    · exact toLp2_ne_of_zero (by linarith) h
    · refine hratio_ne (1 / s₁) (1 / s₂) h1p.ne' h2p.ne' ?_
      convert h using 2 <;> ext i <;> fin_cases i <;> simp <;> ring
    · exact toLp2_ne_of_zero (by linarith) h
  have hn4 : WithLp.toLp 2 ![-(1 / s₁), -(u₁ / s₁)] ∉
      ({WithLp.toLp 2 ![1 / s₂, u₂ / s₂], WithLp.toLp 2 ![-(1 / s₂), -(u₂ / s₂)]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro (h | h)
    · exact toLp2_ne_of_zero (by linarith) h
    · refine hratio_ne (-(1 / s₁)) (-(1 / s₂)) (neg_ne_zero.mpr h1p.ne')
        (neg_ne_zero.mpr h2p.ne') ?_
      convert Set.mem_singleton_iff.mp h using 2 <;> ext i <;> fin_cases i <;> simp <;> ring
  have hn5 : WithLp.toLp 2 ![1 / s₂, u₂ / s₂] ∉
      ({WithLp.toLp 2 ![-(1 / s₂), -(u₂ / s₂)]} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro h
    exact toLp2_ne_of_zero (by linarith) (Set.mem_singleton_iff.mp h)
  rw [Set.ncard_insert_of_notMem hn1, Set.ncard_insert_of_notMem hn2,
    Set.ncard_insert_of_notMem hn3, Set.ncard_insert_of_notMem hn4,
    Set.ncard_insert_of_notMem hn5, Set.ncard_singleton]

private lemma hasFDerivAt_infTangentialField_exAlgField (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    let c0 := coordCLM (0 : Fin 2)
    let c1 := coordCLM (1 : Fin 2)
    let L0 := (2 * z 0 - 4 * z 0 ^ 3 - 3 * lam * z 0 ^ 2 * z 1 + z 1 ^ 3) • c0 +
      (-lam * z 0 ^ 3 + 3 * z 0 * z 1 ^ 2) • c1
    let L1 := (2 * lam * z 0 - 3 * z 0 ^ 2 * z 1 - 2 * lam * z 0 * z 1 ^ 2) • c0 +
      (-2 * z 1 - z 0 ^ 3 - 2 * lam * z 0 ^ 2 * z 1 + 4 * z 1 ^ 3) • c1
    HasFDerivAt (infTangentialField (specializeParam exAlgField ![lam]) 2)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![L0, L1])) z := by
  intro c0 c1 L0 L1
  have hfn : infTangentialField (specializeParam exAlgField ![lam]) 2 =
      fun x ↦ WithLp.toLp 2 ![
        x 0 ^ 2 - (x 0 ^ 3 + lam * x 0 ^ 2 * x 1 - x 1 ^ 3) * x 0,
        lam * x 0 ^ 2 - x 1 ^ 2 - (x 0 ^ 3 + lam * x 0 ^ 2 * x 1 - x 1 ^ 3) * x 1] := by
    ext x; rw [infTangentialField_exAlgField]
  rw [hfn]
  have hc0 := hasFDerivAt_coord (0 : Fin 2) z
  have hc1 := hasFDerivAt_coord (1 : Fin 2) z
  have hp := (((hc0.pow 3).add (((hc0.pow 2).const_mul lam).mul hc1)).sub (hc1.pow 3))
  have hd0 : HasFDerivAt
      (fun x ↦ x 0 ^ 2 - (x 0 ^ 3 + lam * x 0 ^ 2 * x 1 - x 1 ^ 3) * x 0) L0 z := by
    refine ((hc0.pow 2).sub (hp.mul hc0)).congr_fderiv ?_
    ext v
    simp [L0, c0, c1, coordCLM_apply]
    ring
  have hd1 : HasFDerivAt
      (fun x ↦ lam * x 0 ^ 2 - x 1 ^ 2 - (x 0 ^ 3 + lam * x 0 ^ 2 * x 1 - x 1 ^ 3) * x 1)
      L1 z := by
    refine ((((hc0.pow 2).const_mul lam).sub (hc1.pow 2)).sub (hp.mul hc1)).congr_fderiv ?_
    ext v
    simp [L1, c0, c1, coordCLM_apply]
    ring
  refine hasFDerivAt_toLp (φ' := ![L0, L1]) fun i ↦ ?_
  fin_cases i
  · simpa using hd0
  · simpa using hd1

private lemma det_fderiv_infTangentialField_exAlgField (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (fderiv ℝ (infTangentialField (specializeParam exAlgField ![lam]) 2) z :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (2 * z 0 - 4 * z 0 ^ 3 - 3 * lam * z 0 ^ 2 * z 1 + z 1 ^ 3) *
        (-2 * z 1 - z 0 ^ 3 - 2 * lam * z 0 ^ 2 * z 1 + 4 * z 1 ^ 3) -
      (-lam * z 0 ^ 3 + 3 * z 0 * z 1 ^ 2) *
        (2 * lam * z 0 - 3 * z 0 ^ 2 * z 1 - 2 * lam * z 0 * z 1 ^ 2) := by
  rw [det_fderiv_eq_matrix_det, Matrix.det_fin_two]
  have hf := (hasFDerivAt_infTangentialField_exAlgField lam z).fderiv
  rw [hf]
  simp [coordCLM_single]

/-- At both static equilibria `(0, ±1)`, the ambient Jacobian determinant of `exAlgField` is `2`
(nonzero for all `λ`). -/
theorem det_fderiv_exAlgField_static (lam : ℝ) :
    LinearMap.det (fderiv ℝ (infTangentialField (specializeParam exAlgField ![lam]) 2)
      (WithLp.toLp 2 ![0, 1]) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 2 ∧
    LinearMap.det (fderiv ℝ (infTangentialField (specializeParam exAlgField ![lam]) 2)
      (WithLp.toLp 2 ![0, -1]) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 2 := by
  constructor <;>
  · rw [det_fderiv_infTangentialField_exAlgField]
    simp; norm_num

/-- At any equilibrium at infinity of `exAlgField` with `z₀ ≠ 0`, `μ_⊥(z) = -z₀ ≠ 0`. -/
theorem radialEigenvalue_exAlgField_nz_eq (lam : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 z) (hz0 : z 0 ≠ 0) :
    radialEigenvalue (specializeParam exAlgField ![lam]) 2 z = -z 0 := by
  have hz' := (isEquilibriumAtInf_iff _ _ _).mp hz
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := (norm_eq_one_fin2_iff z).mp hz'.1
  have hq : lam * z 0 ^ 2 - z 0 * z 1 - z 1 ^ 2 = 0 :=
    (isEquilibriumAtInf_exAlgField_nz_iff lam hz'.1 hz0).mp hz
  rw [radialEigenvalue_apply, eval_homogTerm_exAlgField, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -(z 0 * hsq + z 1 * hq)

/-- At any equilibrium at infinity of `exAlgField` with `z₀ ≠ 0`,
`det(J_z g̃(z)) = 2 z₀ (z₀ + 2 z₁)`. -/
theorem det_fderiv_exAlgField_nz_eq (lam : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : IsEquilibriumAtInf (specializeParam exAlgField ![lam]) 2 z) (hz0 : z 0 ≠ 0) :
    LinearMap.det (fderiv ℝ (infTangentialField (specializeParam exAlgField ![lam]) 2) z :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      2 * z 0 * (z 0 + 2 * z 1) := by
  have hz' := (isEquilibriumAtInf_iff _ _ _).mp hz
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := (norm_eq_one_fin2_iff z).mp hz'.1
  have hq : lam * z 0 ^ 2 = z 0 * z 1 + z 1 ^ 2 := by
    linarith [(isEquilibriumAtInf_exAlgField_nz_iff lam hz'.1 hz0).mp hz]
  rw [det_fderiv_infTangentialField_exAlgField]
  have h2lam : 2 * lam * z 0 - 2 * lam * z 0 * z 1 ^ 2 = 2 * z 0 * (lam * z 0 ^ 2) := by
    linear_combination -2 * lam * z 0 * hsq
  calc
    (2 * z 0 - 4 * z 0 ^ 3 - 3 * lam * z 0 ^ 2 * z 1 + z 1 ^ 3) *
        (-2 * z 1 - z 0 ^ 3 - 2 * lam * z 0 ^ 2 * z 1 + 4 * z 1 ^ 3) -
      (-lam * z 0 ^ 3 + 3 * z 0 * z 1 ^ 2) *
        (2 * lam * z 0 - 3 * z 0 ^ 2 * z 1 - 2 * lam * z 0 * z 1 ^ 2)
      = (2 * z 0 - 4 * z 0 ^ 3 - 3 * (lam * z 0 ^ 2) * z 1 + z 1 ^ 3) *
          (-2 * z 1 - z 0 ^ 3 - 2 * (lam * z 0 ^ 2) * z 1 + 4 * z 1 ^ 3) -
        (-(lam * z 0 ^ 2) * z 0 + 3 * z 0 * z 1 ^ 2) *
          ((2 * lam * z 0 - 2 * lam * z 0 * z 1 ^ 2) - 3 * z 0 ^ 2 * z 1) := by ring
    _ = (2 * z 0 - 4 * z 0 ^ 3 - 3 * (z 0 * z 1 + z 1 ^ 2) * z 1 + z 1 ^ 3) *
          (-2 * z 1 - z 0 ^ 3 - 2 * (z 0 * z 1 + z 1 ^ 2) * z 1 + 4 * z 1 ^ 3) -
        (-(z 0 * z 1 + z 1 ^ 2) * z 0 + 3 * z 0 * z 1 ^ 2) *
          (2 * z 0 * (z 0 * z 1 + z 1 ^ 2) - 3 * z 0 ^ 2 * z 1) := by rw [h2lam, hq]
    _ = 2 * z 0 * (z 0 + 2 * z 1) +
          (z 0 ^ 2 + z 1 ^ 2 - 1) *
            (4 * z 0 ^ 4 + 6 * z 0 ^ 2 * z 1 ^ 2 + 2 * z 0 ^ 2 -
              2 * z 0 * z 1 ^ 3 + 8 * z 0 * z 1 - 4 * z 1 ^ 4) := by ring
    _ = 2 * z 0 * (z 0 + 2 * z 1) := by rw [hsq]; ring

/-- At the critical parameter `λ = -1/4` and equilibrium `(2/√5, -1/√5)`, the ambient Jacobian
determinant vanishes. -/
theorem det_fderiv_exAlgField_critical :
    LinearMap.det (fderiv ℝ (infTangentialField (specializeParam exAlgField ![(-1 / 4 : ℝ)]) 2)
      (WithLp.toLp 2 ![2 / √5, -1 / √5]) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 0 := by
  have heq : IsEquilibriumAtInf (specializeParam exAlgField ![(-1 / 4 : ℝ)]) 2
      (WithLp.toLp 2 ![2 / √5, -1 / √5]) := by
    change WithLp.toLp 2 ![2 / √5, -1 / √5] ∈
      {z | IsEquilibriumAtInf (specializeParam exAlgField ![(-1 / 4 : ℝ)]) 2 z}
    rw [exAlgField_equilibria_eq (-1 / 4) (by norm_num)]
    simp
  rw [det_fderiv_exAlgField_nz_eq (-1 / 4) heq (by simp)]
  simp
  ring

/-- The algebraic discriminant locus of `exAlgField` is `X_A = {-1/4}`
(`BlowupLandscapesarxiv.tex:705-706`). -/
theorem algDiscriminant_exAlgField :
    algDiscriminant exAlgField 2 = {lam | lam 0 = -1 / 4} := by
  ext lam
  rw [mem_algDiscriminant_iff, Set.mem_ofPred_eq]
  have hlam_eq : lam = ![lam 0] := by ext i; fin_cases i; rfl
  constructor
  · rintro ⟨z, hz, hdet⟩
    rw [hlam_eq] at hz hdet
    by_cases hz0 : z 0 = 0
    · rcases exAlgField_eq_static_of_z0_eq_zero hz hz0 with rfl | rfl
      · rw [(det_fderiv_exAlgField_static (lam 0)).1] at hdet; norm_num at hdet
      · rw [(det_fderiv_exAlgField_static (lam 0)).2] at hdet; norm_num at hdet
    · rw [det_fderiv_exAlgField_nz_eq (lam 0) hz hz0] at hdet
      have hz21 : z 0 + 2 * z 1 = 0 := by
        rcases mul_eq_zero.mp hdet with h | h
        · exfalso; exact hz0 (by linarith)
        · exact h
      have hz' := (isEquilibriumAtInf_iff _ _ _).mp hz
      have hq := (isEquilibriumAtInf_exAlgField_nz_iff (lam 0) hz'.1 hz0).mp hz
      have hratio : z 1 / z 0 = -1 / 2 := by
        field_simp [hz0]; linarith
      have hquad := (exAlgField_quad_iff hz0).mp hq
      rw [hratio] at hquad
      linarith
  · intro hlam0
    refine ⟨WithLp.toLp 2 ![2 / √5, -1 / √5], ?_, ?_⟩
    · change WithLp.toLp 2 ![2 / √5, -1 / √5] ∈
        {z | IsEquilibriumAtInf (specializeParam exAlgField lam) 2 z}
      rw [hlam_eq, hlam0, exAlgField_equilibria_eq (-1 / 4) (by norm_num)]
      simp
    · rw [hlam_eq, hlam0]
      exact det_fderiv_exAlgField_critical

end ExAlg

end Papers.arxiv_2607_14269
