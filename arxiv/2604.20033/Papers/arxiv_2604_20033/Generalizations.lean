module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadym Kliuchnikov, Jendrik Brachter, Marcus
   P. da Silva, "Direct U(2) approximation via repeat-until-success circuits", arXiv:2604.20033,
   https://arxiv.org/abs/2604.20033. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_20033/README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Papers.arxiv_2604_20033.ConvexReduction
public import Papers.arxiv_2604_20033.Defs
public import Papers.arxiv_2604_20033.PauliAndRUS
public import TauCeti.Algebra.Quaternion.NormForm
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Number and Higher-Degree Number Field Generalizations (Sections 3.2.2 and 3.2.3)

Formalizes the mathematical generalizations of Section 3.2 of Kliuchnikov, Brachter, and da Silva,
*Direct U(2) approximation via repeat-until-success circuits* (`arXiv:2604.20033`, `main.tex`
lines 602–689):

## Main definitions

* `realPauliVecToMatrix` and `realPauliVecEquivSO2`: the real Pauli correspondence
  `U_ℝ = u_I I + u_Y (iY)` (`u_X = u_Z = 0`) and bijection `S¹ ≃ SO(2)` (`main.tex` lines 605–609).
* `realRUSOneAncillaIsometry` / `realRUSOneAncillaCompletion` and
  `realRUSTwoAncillaIsometry` / `realRUSTwoAncillaCompletion`: 1-ancilla (`4 × 2` → `4 × 4`) and
  2-ancilla (`8 × 2` → `8 × 8`, via octonion left multiplication) real orthogonal RUS isometries
  and explicit orthogonal completions over `ℤ[√2, 1/√2]` (`main.tex` lines 610–612).
* `zsqrtdTwoEmbPos`, `zsqrtdTwoEmbNeg`, `zsqrtdTwoDelta`: the worked Clifford + `T` totally real
  ring `ℤ[√2]` (`F = ℚ(√2)`), its two real embeddings `σ₁, σ₂`, and `δ = 2 + √2 = |1 + ζ₈|²`
  (`main.tex` lines 616–632).
* `higherDegreePointEnumRegion` and `higherDegreeTargetIsometry`: the `4d`-dimensional convex body
  in integral-basis coordinates over the ring of integers `𝓞 F` of any totally real number field
  `F`, and the generalized `4 × 2` RUS isometry (`main.tex` lines 634–656).
* `quatAlgToComplexMatrix`: the injective star-preserving ring homomorphism from the quaternion
  algebra `ℍ[R, -1, 0, -1]` (and in particular the `𝓞 F`-order `ℍ[𝓞 F]` in `(-1, -1 / F)`) into
  `Matrix (Fin 2) (Fin 2) ℂ` (`main.tex` lines 681–687).

## Main results

* `not_always_solvable_two_squares`: for every `N ≥ 2`, the 1-ancilla two-squares norm equation
  `a² + b² = 2^N - 1` has no integer solution (`main.tex` line 610).
* `exists_sum_six_squares` and `exists_real_twoAncilla_approxRUS`: the 2-ancilla six-squares norm
  equation is always solvable and yields an explicit `8 × 8` orthogonal RUS completion over
  `ℤ[√2, 1/√2]` for every `U ∈ SO(2)`, `0 < ε < 2`, and `0 < p < 1` (`main.tex` line 611).
* `norm_one_add_zeta_eight_sq`: `‖1 + ζ₈‖² = 2 + √2 = σ₁(δ)`.
* `convex_higherDegreePointEnumRegion`: the `4d`-dimensional higher-degree point enumeration
  region (`main.tex` lines 641–649) is genuinely convex as written (the unsquared inequality (641)
  together with (644) forces `⟨σ₁(u₀), u⟩ > 0`).
* `higherDegree_pointEnum_sound`, `higherDegree_normEq_necessary`, and
  `higherDegreeTargetIsometry_isMatrixIsometry`: soundness, necessity of total nonnegativity across
  all real embeddings, and isometry construction (`main.tex` lines 640–656).
* `relative_norm_eq_reduces_four_squares` and `relative_norm_eq_necessary`: reduction of the
  four-squares equation over `𝓞 F` to a binary relative norm equation (`main.tex` lines 659–675).
* `quatAlgToComplexMatrix_det`, `quatAlgToComplexMatrix_injective`, and
  `range_quatAlgToComplexMatrix`: exact quaternion order correspondence (`main.tex` lines 681–687).
* `nonvacuity_real_twoAncilla_RUS` and `nonvacuity_zsqrtdTwo_higherDegree`: concrete non-degenerate
  joint non-vacuity witnesses for both Section 3.2.2 and Section 3.2.3.
-/

public section

namespace Papers.arxiv_2604_20033

open Matrix Complex
open scoped InnerProductSpace Matrix.Norms.Frobenius NumberField

private theorem fin_two_cases_g (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-! ### Section 3.2.2: Approximations over real numbers (`main.tex` lines 602–612) -/

/-- The real Pauli linear map `u = (u_I, u_Y) ↦ u_I I + u_Y (iY) = [[u_I, u_Y], [-u_Y, u_I]]`
obtained by setting `u_X = u_Z = 0` (`main.tex` lines 605–609). -/
noncomputable def realPauliVecToMatrix :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun u := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then u 0 else u 1)
    else (if j = 0 then -u 1 else u 0)
  map_add' u v := by
    ext i j
    rcases fin_two_cases_g i with rfl | rfl <;> rcases fin_two_cases_g j with rfl | rfl <;>
      simp
    ring
  map_smul' c u := by
    ext i j
    rcases fin_two_cases_g i with rfl | rfl <;> rcases fin_two_cases_g j with rfl | rfl <;>
      simp [mul_neg]

/-- Entrywise formula for `realPauliVecToMatrix`. -/
theorem realPauliVecToMatrix_apply (u : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    realPauliVecToMatrix u i j =
      if i = 0 then (if j = 0 then u 0 else u 1)
      else (if j = 0 then -u 1 else u 0) := by
  rfl

/-- Compatibility of `realPauliVecToMatrix` with `pauliVecToMatrix` under setting `u_X = u_Z = 0`
(`main.tex` lines 607–609). -/
theorem realPauliVecToMatrix_map_ofReal (u : EuclideanSpace ℝ (Fin 2)) :
    (realPauliVecToMatrix u).map Complex.ofReal =
      pauliVecToMatrix (WithLp.toLp 2 ![u 0, 0, u 1, 0]) := by
  ext i j
  rw [Matrix.map_apply, realPauliVecToMatrix_apply, pauliVecToMatrix_eq_toComplexMatrix,
    Quaternion.toComplexMatrix_apply]
  rcases fin_two_cases_g i with rfl | rfl <;> rcases fin_two_cases_g j with rfl | rfl <;>
    simp [vecToQuat_re, vecToQuat_imI, vecToQuat_imJ, vecToQuat_imK]

/-- `U_ℝ * U_ℝᵀ = ⟨u, u⟩ I`. -/
theorem realPauliVecToMatrix_mul_transpose (u : EuclideanSpace ℝ (Fin 2)) :
    realPauliVecToMatrix u * (realPauliVecToMatrix u)ᵀ =
      ⟪u, u⟫_ℝ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  rcases fin_two_cases_g i with rfl | rfl <;> rcases fin_two_cases_g j with rfl | rfl <;>
    simp [realPauliVecToMatrix_apply] <;> ring

/-- `U_ℝᵀ * U_ℝ = ⟨u, u⟩ I`. -/
theorem realPauliVecToMatrix_transpose_mul (u : EuclideanSpace ℝ (Fin 2)) :
    (realPauliVecToMatrix u)ᵀ * realPauliVecToMatrix u =
      ⟪u, u⟫_ℝ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  rcases fin_two_cases_g i with rfl | rfl <;> rcases fin_two_cases_g j with rfl | rfl <;>
    simp [realPauliVecToMatrix_apply] <;> ring

/-- `det(U_ℝ) = ⟨u, u⟩`. -/
theorem realPauliVecToMatrix_det (u : EuclideanSpace ℝ (Fin 2)) :
    (realPauliVecToMatrix u).det = ⟪u, u⟫_ℝ := by
  rw [Matrix.det_fin_two, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [realPauliVecToMatrix_apply]

/-- Bijection between the unit circle `S¹ ⊆ ℝ²` and `SO(2)` via `u ↦ u_I I + u_Y (iY)`. -/
noncomputable def realPauliVecEquivSO2 :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ Matrix.specialOrthogonalGroup (Fin 2) ℝ where
  toFun u :=
    ⟨realPauliVecToMatrix u.1, by
      have hu : ⟪u.1, u.1⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow]
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨?_, by rw [realPauliVecToMatrix_det, hu]⟩
      rw [Matrix.mem_orthogonalGroup_iff, realPauliVecToMatrix_mul_transpose, hu, one_smul]⟩
  invFun U :=
    ⟨WithLp.toLp 2 ![U.1 0 0, U.1 0 1], by
      have horth : U.1 * U.1ᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp
          (Matrix.mem_specialOrthogonalGroup_iff.mp U.2).1
      have h00 := congrFun₂ horth 0 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq] at h00
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![U.1 0 0, U.1 0 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two]
        simp only [Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact h00
      nlinarith [norm_nonneg (WithLp.toLp 2 ![U.1 0 0, U.1 0 1] : EuclideanSpace ℝ (Fin 2))]⟩
  left_inv u := by
    apply Subtype.ext
    ext i
    rcases fin_two_cases_g i with rfl | rfl <;> simp [realPauliVecToMatrix_apply]
  right_inv U := by
    apply Subtype.ext
    have hSO := Matrix.mem_specialOrthogonalGroup_iff.mp U.2
    have hdet : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hSO.2
    have horth : U.1 * U.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hSO.1
    have h00 : U.1 0 0 * U.1 0 0 + U.1 0 1 * U.1 0 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using congrFun₂ horth 0 0
    have h01 : U.1 0 0 * U.1 1 0 + U.1 0 1 * U.1 1 1 = 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using congrFun₂ horth 0 1
    have h10 : U.1 1 0 = -U.1 0 1 := by
      have h1 : (U.1 0 0 * U.1 0 0 + U.1 0 1 * U.1 0 1) * U.1 1 0 + U.1 0 1 =
          U.1 0 0 * (U.1 0 0 * U.1 1 0 + U.1 0 1 * U.1 1 1) -
          U.1 0 1 * (U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 - 1) := by ring
      rw [h00, h01, hdet] at h1
      linarith
    have h11 : U.1 1 1 = U.1 0 0 := by
      have h1 : (U.1 0 0 * U.1 0 0 + U.1 0 1 * U.1 0 1) * U.1 1 1 - U.1 0 0 =
          U.1 0 1 * (U.1 0 0 * U.1 1 0 + U.1 0 1 * U.1 1 1) +
          U.1 0 0 * (U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 - 1) := by ring
      rw [h00, h01, hdet] at h1
      linarith
    ext i j
    rcases fin_two_cases_g i with rfl | rfl <;> rcases fin_two_cases_g j with rfl | rfl <;>
      simp [realPauliVecToMatrix_apply, h10, h11]

/-- Evaluation of `realPauliVecEquivSO2` as a `2 × 2` real matrix. -/
theorem coe_realPauliVecEquivSO2_apply (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (realPauliVecEquivSO2 u).1 = realPauliVecToMatrix u.1 := by
  rfl

/-- Convert an integer 2-vector `u : Fin 2 → ℤ` to `EuclideanSpace ℝ (Fin 2)`. -/
def int2VecToEuc (u : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ (u i : ℝ)

@[simp]
theorem int2VecToEuc_apply (u : Fin 2 → ℤ) (i : Fin 2) : int2VecToEuc u i = (u i : ℝ) := by
  rfl

/-- **Non-solvability of the 1-ancilla two-squares norm equation** (`main.tex` line 610):
for every `N ≥ 2`, taking `u₀ = (1, 0)` yields right-hand side `2^N - 1 ≡ 3 (mod 4)`, so
`a² + b² = 2^N - 1` has no integer solution. -/
theorem not_always_solvable_two_squares {N : ℕ} (hN : 2 ≤ N) :
    ¬∃ a b : ℤ, a ^ 2 + b ^ 2 = (2 : ℤ) ^ N - 1 := by
  rintro ⟨a, b, hab⟩
  have hsq : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have hmod : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;>
      rw [sq, Int.mul_emod, h] <;> norm_num
  have hpow : ((2 : ℤ) ^ N) % 4 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [pow_add]
    have h4 : (2 : ℤ) ^ 2 = 4 := by norm_num
    rw [h4]
    omega
  have hL : (a ^ 2 + b ^ 2) % 4 = (a ^ 2 % 4 + b ^ 2 % 4) % 4 := Int.add_emod _ _ _
  have hR : ((2 : ℤ) ^ N - 1) % 4 = 3 := by omega
  rcases hsq a with ha | ha <;> rcases hsq b with hb | hb <;> omega

/-- The 1-ancilla real `4 × 2` isometry `[U₀; U₁] / (√2)^N` over `ℤ[√2, 1/√2]`. -/
noncomputable def realRUSOneAncillaIsometry (N : ℕ) (u₀ u₁ : Fin 2 → ℤ) :
    Matrix ((Fin 1 → Fin 2) × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun ⟨j, r⟩ c ↦
    ((Real.sqrt 2) ^ N)⁻¹ *
      (if j 0 = 0 then realPauliVecToMatrix (int2VecToEuc u₀) r c
       else realPauliVecToMatrix (int2VecToEuc u₁) r c)

/-- Explicit `4 × 4` real orthogonal completion `[[U₀, -U₁ᵀ], [U₁, U₀ᵀ]] / (√2)^N` of
`realRUSOneAncillaIsometry` over `ℤ[√2, 1/√2]`. -/
noncomputable def realRUSOneAncillaCompletion (N : ℕ) (u₀ u₁ : Fin 2 → ℤ) :
    Matrix ((Fin 1 → Fin 2) × Fin 2) ((Fin 1 → Fin 2) × Fin 2) ℝ :=
  Matrix.of fun ⟨j, r⟩ ⟨k, c⟩ ↦
    ((Real.sqrt 2) ^ N)⁻¹ *
      (if k 0 = 0 then
        if j 0 = 0 then realPauliVecToMatrix (int2VecToEuc u₀) r c
        else realPauliVecToMatrix (int2VecToEuc u₁) r c
      else
        if j 0 = 0 then -realPauliVecToMatrix (int2VecToEuc u₁) c r
        else realPauliVecToMatrix (int2VecToEuc u₀) c r)

/-- Every entry of `realRUSOneAncillaCompletion` lies in `sqrtTwoDyadicSubring` (`ℤ[√2, 1/√2]`). -/
theorem realRUSOneAncillaCompletion_mem_sqrtTwoDyadic (N : ℕ) (u₀ u₁ : Fin 2 → ℤ)
    (p q : (Fin 1 → Fin 2) × Fin 2) :
    realRUSOneAncillaCompletion N u₀ u₁ p q ∈ sqrtTwoDyadicSubring := by
  rcases p with ⟨j, r⟩
  rcases q with ⟨k, c⟩
  simp only [realRUSOneAncillaCompletion, Matrix.of_apply, ← inv_pow]
  refine mul_mem (pow_mem inv_sqrt_two_mem_sqrtTwoDyadicSubring N) ?_
  have hint : ∀ (u : Fin 2 → ℤ) (a b : Fin 2),
      realPauliVecToMatrix (int2VecToEuc u) a b ∈ sqrtTwoDyadicSubring := by
    intro u a b
    rw [realPauliVecToMatrix_apply]
    split_ifs <;> simp only [int2VecToEuc_apply]
    · exact intCast_mem _ _
    · exact intCast_mem _ _
    · exact neg_mem (intCast_mem _ _)
    · exact intCast_mem _ _
  split_ifs
  · exact hint u₀ r c
  · exact hint u₁ r c
  · exact neg_mem (hint u₁ c r)
  · exact hint u₀ c r

/-- Whenever the two-squares equation `u₀(0)² + u₀(1)² + u₁(0)² + u₁(1)² = 2^N` holds,
`realRUSOneAncillaCompletion` is an orthogonal `4 × 4` matrix whose first two columns equal
`realRUSOneAncillaIsometry N u₀ u₁` (which is therefore a real `4 × 2` isometry). -/
theorem realRUSOneAncillaCompletion_mem_orthogonalGroup {N : ℕ} {u₀ u₁ : Fin 2 → ℤ}
    (hsum : (u₀ 0 ^ 2 + u₀ 1 ^ 2) + (u₁ 0 ^ 2 + u₁ 1 ^ 2) = (2 : ℤ) ^ N) :
    realRUSOneAncillaCompletion N u₀ u₁ ∈
      Matrix.orthogonalGroup ((Fin 1 → Fin 2) × Fin 2) ℝ ∧
    IsRealMatrixIsometry (realRUSOneAncillaIsometry N u₀ u₁) ∧
    (∀ (j : Fin 1 → Fin 2) (r c : Fin 2),
      realRUSOneAncillaCompletion N u₀ u₁ (j, r) (ancZero 1, c) =
        realRUSOneAncillaIsometry N u₀ u₁ (j, r) c) := by
  have hscale : (((Real.sqrt 2) ^ N)⁻¹) ^ 2 *
      (((u₀ 0 : ℝ) ^ 2 + (u₀ 1 : ℝ) ^ 2) + ((u₁ 0 : ℝ) ^ 2 + (u₁ 1 : ℝ) ^ 2)) = 1 := by
    have hsumR : ((u₀ 0 : ℝ) ^ 2 + (u₀ 1 : ℝ) ^ 2) + ((u₁ 0 : ℝ) ^ 2 + (u₁ 1 : ℝ) ^ 2) =
        (2 : ℝ) ^ N := by
      exact_mod_cast hsum
    have hsq : ((Real.sqrt 2) ^ N) ^ 2 = (2 : ℝ) ^ N := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [hsumR, inv_pow, hsq, inv_mul_cancel₀ (by positivity)]
  have horth : realRUSOneAncillaCompletion N u₀ u₁ ∈
      Matrix.orthogonalGroup ((Fin 1 → Fin 2) × Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext ⟨k₁, c₁⟩ ⟨k₂, c₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hsum_j := Fintype.sum_equiv oneQubitEquiv
      (fun j : Fin 1 → Fin 2 ↦ ∑ r : Fin 2,
        (realRUSOneAncillaCompletion N u₀ u₁)ᵀ (k₁, c₁) (j, r) *
          realRUSOneAncillaCompletion N u₀ u₁ (j, r) (k₂, c₂))
      (fun b : Fin 2 ↦ ∑ r : Fin 2,
        (realRUSOneAncillaCompletion N u₀ u₁)ᵀ (k₁, c₁) (fun _ ↦ b, r) *
          realRUSOneAncillaCompletion N u₀ u₁ (fun _ ↦ b, r) (k₂, c₂))
      (fun j ↦ by
        have hj : j = fun _ ↦ oneQubitEquiv j := by
          funext i; fin_cases i; exact (oneQubitEquiv_apply j).symm
        conv_lhs => rw [hj])
    rw [hsum_j, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hk₁ : k₁ = fun _ ↦ k₁ 0 := by funext i; fin_cases i; rfl
    have hk₂ : k₂ = fun _ ↦ k₂ 0 := by funext i; fin_cases i; rfl
    rw [hk₁, hk₂]
    have h01_ne : ((fun _ : Fin 1 ↦ (0 : Fin 2)) = fun _ ↦ 1) ↔ False :=
      ⟨fun h ↦ zero_ne_one (congrFun h 0), False.elim⟩
    have h10_ne : ((fun _ : Fin 1 ↦ (1 : Fin 2)) = fun _ ↦ 0) ↔ False :=
      ⟨fun h ↦ one_ne_zero (congrFun h 0), False.elim⟩
    rcases fin_two_cases_g (k₁ 0) with h1 | h1 <;> rcases fin_two_cases_g (k₂ 0) with h2 | h2 <;>
      rcases fin_two_cases_g c₁ with rfl | rfl <;> rcases fin_two_cases_g c₂ with rfl | rfl <;>
      simp only [h1, h2, h01_ne, h10_ne, Matrix.transpose_apply, realRUSOneAncillaCompletion,
        Matrix.of_apply, realPauliVecToMatrix_apply, int2VecToEuc_apply, Matrix.one_apply,
        Prod.mk.injEq, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, and_true]
    all_goals first | linear_combination hscale | ring
  have hcols : ∀ (j : Fin 1 → Fin 2) (r c : Fin 2),
      realRUSOneAncillaCompletion N u₀ u₁ (j, r) (ancZero 1, c) =
        realRUSOneAncillaIsometry N u₀ u₁ (j, r) c := by
    intro j r c
    simp [realRUSOneAncillaCompletion, realRUSOneAncillaIsometry]
  have hiso : IsRealMatrixIsometry (realRUSOneAncillaIsometry N u₀ u₁) := by
    rw [isRealMatrixIsometry_iff]
    ext a b
    have horth' : (realRUSOneAncillaCompletion N u₀ u₁)ᵀ * realRUSOneAncillaCompletion N u₀ u₁ =
        1 := by
      rwa [← Matrix.mem_orthogonalGroup_iff']
    have h := congrFun₂ horth' (ancZero 1, a) (ancZero 1, b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Prod.mk.injEq,
      true_and] at h ⊢
    convert h using 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨j, r⟩
    rw [hcols j r a, hcols j r b]
  exact ⟨horth, hiso, hcols⟩

/-- **Six-squares solvability** (`main.tex` line 611): every nonnegative integer `m ≥ 0` is a sum
of six squares, providing three real recovery blocks `u₁, u₂, u₃ ∈ ℤ²` for a 2-ancilla orthogonal
RUS circuit. -/
theorem exists_sum_six_squares {m : ℤ} (hm : 0 ≤ m) :
    ∃ u₁ u₂ u₃ : Fin 2 → ℤ,
      (u₁ 0 ^ 2 + u₁ 1 ^ 2) + (u₂ 0 ^ 2 + u₂ 1 ^ 2) + (u₃ 0 ^ 2 + u₃ 1 ^ 2) = m := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares m.toNat
  refine ⟨![(a : ℤ), (b : ℤ)], ![(c : ℤ), (d : ℤ)], ![0, 0], ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (m.toNat : ℤ) := by
    exact_mod_cast habcd
  rw [Int.toNat_of_nonneg hm] at hz
  linarith

/-- Explicit unnormalized `8 × 8` orthogonal matrix over any commutative ring `R`, derived from
Cayley–Dickson octonion left multiplication, whose first two columns are the stacked `2 × 2`
rotation blocks `[[a_k, b_k], [-b_k, a_k]]` (`k = 0, 1, 2, 3`). -/
def octonionCompletionMatrix {R : Type*} [CommRing R] (a b : Fin 4 → R) :
    Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun r c ↦
    match c with
    | 0 => ![ a 0, -b 0,  a 1, -b 1,  a 2, -b 2,  a 3, -b 3] r
    | 1 => ![ b 0,  a 0,  b 1,  a 1,  b 2,  a 2,  b 3,  a 3] r
    | 2 => ![-a 1, -b 1,  a 0,  b 0,  a 3,  b 3, -a 2, -b 2] r
    | 3 => ![-b 1,  a 1,  b 0, -a 0, -b 3,  a 3,  b 2, -a 2] r
    | 4 => ![-a 2, -b 2, -a 3, -b 3,  a 0,  b 0,  a 1,  b 1] r
    | 5 => ![-b 2,  a 2,  b 3, -a 3,  b 0, -a 0, -b 1,  a 1] r
    | 6 => ![-a 3, -b 3,  a 2,  b 2, -a 1, -b 1,  a 0,  b 0] r
    | 7 => ![ b 3, -a 3,  b 2, -a 2, -b 1,  a 1, -b 0,  a 0] r

private theorem sum_fin8_vec {R : Type*} [CommRing R]
    (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : R) :
    ∑ r : Fin 8, ![x0, x1, x2, x3, x4, x5, x6, x7] r * ![y0, y1, y2, y3, y4, y5, y6, y7] r =
      x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4 + x5 * y5 + x6 * y6 + x7 * y7 := by
  rw [Fin.sum_univ_eight]; rfl

private theorem vec8_mem_subring {S : Subring ℝ} {x0 x1 x2 x3 x4 x5 x6 x7 : ℝ}
    (h0 : x0 ∈ S) (h1 : x1 ∈ S) (h2 : x2 ∈ S) (h3 : x3 ∈ S)
    (h4 : x4 ∈ S) (h5 : x5 ∈ S) (h6 : x6 ∈ S) (h7 : x7 ∈ S) (r : Fin 8) :
    ![x0, x1, x2, x3, x4, x5, x6, x7] r ∈ S := by
  fin_cases r <;> assumption

/-- Orthogonality identity `Mᵀ * M = (∑_k (a_k² + b_k²)) • I₈` for `octonionCompletionMatrix`. -/
theorem octonionCompletionMatrix_transpose_mul {R : Type*} [CommRing R] (a b : Fin 4 → R) :
    (octonionCompletionMatrix a b)ᵀ * octonionCompletionMatrix a b =
      (∑ k : Fin 4, (a k ^ 2 + b k ^ 2)) • (1 : Matrix (Fin 8) (Fin 8) R) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  simp only [Matrix.transpose_apply, octonionCompletionMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one]
    fin_cases i <;> (rw [sum_fin8_vec]; ring)
  · rw [Matrix.one_apply_ne hij, mul_zero]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (rw [sum_fin8_vec]; ring)

/-- Index equivalence between 2-ancilla + 1-main qubit indices `((Fin 2 → Fin 2) × Fin 2)` and
`Fin 8`. -/
def ancTwoMainEquivFin8 : ((Fin 2 → Fin 2) × Fin 2) ≃ Fin 8 where
  toFun p := ⟨4 * (p.1 0).val + 2 * (p.1 1).val + p.2.val, by omega⟩
  invFun k := (fun i ↦ if i = 0 then ⟨k.val / 4, by omega⟩ else ⟨(k.val / 2) % 2, by omega⟩,
    ⟨k.val % 2, by omega⟩)
  left_inv p := by
    ext
    · rename_i i
      rcases fin_two_cases_g i with rfl | rfl
      · simp only [↓reduceIte]; omega
      · simp only [one_ne_zero, ↓reduceIte]; omega
    · simp only; omega
  right_inv k := by
    apply Fin.ext
    simp only [↓reduceIte, one_ne_zero]
    omega

/-- The 2-ancilla real `8 × 2` RUS isometry `[U₀; U₁; U₂; U₃] / (√2)^N` (`main.tex` line 611). -/
noncomputable def realRUSTwoAncillaIsometry (N : ℕ) (u : Fin 4 → Fin 2 → ℤ) :
    Matrix ((Fin 2 → Fin 2) × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun ⟨j, r⟩ c ↦
    ((Real.sqrt 2) ^ N)⁻¹ *
      realPauliVecToMatrix (int2VecToEuc (u ⟨2 * (j 0).val + (j 1).val, by omega⟩)) r c

/-- Explicit `8 × 8` orthogonal completion of `realRUSTwoAncillaIsometry` over `ℤ[√2, 1/√2]`. -/
noncomputable def realRUSTwoAncillaCompletion (N : ℕ) (u : Fin 4 → Fin 2 → ℤ) :
    Matrix ((Fin 2 → Fin 2) × Fin 2) ((Fin 2 → Fin 2) × Fin 2) ℝ :=
  (((Real.sqrt 2) ^ N)⁻¹ •
    octonionCompletionMatrix (fun k ↦ (u k 0 : ℝ)) (fun k ↦ (u k 1 : ℝ))).submatrix
      ancTwoMainEquivFin8 ancTwoMainEquivFin8

/-- Every entry of `realRUSTwoAncillaCompletion` belongs to `sqrtTwoDyadicSubring`
(`ℤ[√2, 1/√2]`). -/
theorem realRUSTwoAncillaCompletion_mem_sqrtTwoDyadic (N : ℕ) (u : Fin 4 → Fin 2 → ℤ)
    (p q : (Fin 2 → Fin 2) × Fin 2) :
    realRUSTwoAncillaCompletion N u p q ∈ sqrtTwoDyadicSubring := by
  simp only [realRUSTwoAncillaCompletion, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
    ← inv_pow]
  refine mul_mem (pow_mem inv_sqrt_two_mem_sqrtTwoDyadicSubring N) ?_
  have hz : ∀ n : ℤ, (n : ℝ) ∈ sqrtTwoDyadicSubring := fun n ↦ intCast_mem _ n
  have hnz : ∀ n : ℤ, -(n : ℝ) ∈ sqrtTwoDyadicSubring := fun n ↦ neg_mem (intCast_mem _ n)
  generalize ancTwoMainEquivFin8 p = r
  generalize ancTwoMainEquivFin8 q = c
  simp only [octonionCompletionMatrix, Matrix.of_apply]
  fin_cases c <;>
    exact vec8_mem_subring (by first | exact hz _ | exact hnz _)
      (by first | exact hz _ | exact hnz _) (by first | exact hz _ | exact hnz _)
      (by first | exact hz _ | exact hnz _) (by first | exact hz _ | exact hnz _)
      (by first | exact hz _ | exact hnz _) (by first | exact hz _ | exact hnz _)
      (by first | exact hz _ | exact hnz _) r

/-- Whenever `∑_{k=0}^3 (u_k(0)² + u_k(1)²) = 2^N`, `realRUSTwoAncillaCompletion` is an `8 × 8`
real orthogonal matrix whose first two columns equal `realRUSTwoAncillaIsometry N u`, which is
therefore an `8 × 2` real isometry (`main.tex` line 611). -/
theorem realRUSTwoAncillaCompletion_mem_orthogonalGroup {N : ℕ} {u : Fin 4 → Fin 2 → ℤ}
    (hsum : ∑ k : Fin 4, (u k 0 ^ 2 + u k 1 ^ 2) = (2 : ℤ) ^ N) :
    realRUSTwoAncillaCompletion N u ∈
      Matrix.orthogonalGroup ((Fin 2 → Fin 2) × Fin 2) ℝ ∧
    IsRealMatrixIsometry (realRUSTwoAncillaIsometry N u) ∧
    (∀ (j : Fin 2 → Fin 2) (r c : Fin 2),
      realRUSTwoAncillaCompletion N u (j, r) (ancZero 2, c) =
        realRUSTwoAncillaIsometry N u (j, r) c) := by
  let a : Fin 4 → ℝ := fun k ↦ (u k 0 : ℝ)
  let b : Fin 4 → ℝ := fun k ↦ (u k 1 : ℝ)
  have hS : ∑ k : Fin 4, (a k ^ 2 + b k ^ 2) = (2 : ℝ) ^ N := by
    dsimp only [a, b]
    exact_mod_cast hsum
  have hsq : ((Real.sqrt 2) ^ N) ^ 2 = (2 : ℝ) ^ N := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have horth : realRUSTwoAncillaCompletion N u ∈
      Matrix.orthogonalGroup ((Fin 2 → Fin 2) × Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext p q
    have hmul : ((realRUSTwoAncillaCompletion N u)ᵀ * realRUSTwoAncillaCompletion N u) p q =
        (((Real.sqrt 2) ^ N)⁻¹ ^ 2 *
          ((octonionCompletionMatrix a b)ᵀ * octonionCompletionMatrix a b)
            (ancTwoMainEquivFin8 p) (ancTwoMainEquivFin8 q)) := by
      simp only [realRUSTwoAncillaCompletion, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Fintype.sum_equiv ancTwoMainEquivFin8
        (fun x ↦ (((Real.sqrt 2) ^ N)⁻¹ * octonionCompletionMatrix a b (ancTwoMainEquivFin8 x)
          (ancTwoMainEquivFin8 p)) *
          (((Real.sqrt 2) ^ N)⁻¹ * octonionCompletionMatrix a b (ancTwoMainEquivFin8 x)
            (ancTwoMainEquivFin8 q)))
        (fun i : Fin 8 ↦ (((Real.sqrt 2) ^ N)⁻¹ * octonionCompletionMatrix a b i
          (ancTwoMainEquivFin8 p)) *
          (((Real.sqrt 2) ^ N)⁻¹ * octonionCompletionMatrix a b i (ancTwoMainEquivFin8 q)))
        (fun _ ↦ rfl)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hmul, octonionCompletionMatrix_transpose_mul, hS, Matrix.smul_apply, smul_eq_mul,
      ← mul_assoc, inv_pow, hsq, inv_mul_cancel₀ (by positivity), one_mul,
      Matrix.one_apply, Matrix.one_apply]
    simp only [ancTwoMainEquivFin8.apply_eq_iff_eq]
  have hcols : ∀ (j : Fin 2 → Fin 2) (r c : Fin 2),
      realRUSTwoAncillaCompletion N u (j, r) (ancZero 2, c) =
        realRUSTwoAncillaIsometry N u (j, r) c := by
    intro j r c
    simp only [realRUSTwoAncillaCompletion, realRUSTwoAncillaIsometry, Matrix.submatrix_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, realPauliVecToMatrix_apply,
      int2VecToEuc_apply]
    congr 1
    have hanc0 : ancTwoMainEquivFin8 (ancZero 2, 0) = 0 := by
      apply Fin.ext; simp [ancTwoMainEquivFin8]
    have hanc1 : ancTwoMainEquivFin8 (ancZero 2, 1) = 1 := by
      apply Fin.ext; simp [ancTwoMainEquivFin8]
    rcases fin_two_cases_g c with rfl | rfl
    · rw [hanc0]
      rcases fin_two_cases_g (j 0) with h0 | h0 <;> rcases fin_two_cases_g (j 1) with h1 | h1 <;>
        rcases fin_two_cases_g r with rfl | rfl <;>
        simp [ancTwoMainEquivFin8, octonionCompletionMatrix, h0, h1]
    · rw [hanc1]
      rcases fin_two_cases_g (j 0) with h0 | h0 <;> rcases fin_two_cases_g (j 1) with h1 | h1 <;>
        rcases fin_two_cases_g r with rfl | rfl <;>
        simp [ancTwoMainEquivFin8, octonionCompletionMatrix, h0, h1]
  have hiso : IsRealMatrixIsometry (realRUSTwoAncillaIsometry N u) := by
    rw [isRealMatrixIsometry_iff]
    ext c₁ c₂
    have horth' : (realRUSTwoAncillaCompletion N u)ᵀ * realRUSTwoAncillaCompletion N u = 1 := by
      rwa [← Matrix.mem_orthogonalGroup_iff']
    have h := congrFun₂ horth' (ancZero 2, c₁) (ancZero 2, c₂)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Prod.mk.injEq,
      true_and] at h ⊢
    convert h using 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨j, r⟩
    rw [hcols j r c₁, hcols j r c₂]
  exact ⟨horth, hiso, hcols⟩

/-- **End-to-end 2-ancilla real orthogonal RUS approximation theorem** (`main.tex` Section 3.2.2,
lines 604–612): for every special orthogonal target `U ∈ SO(2)`, `0 < ε < 2`, and `0 < p < 1`,
there exist `N ≥ 2` and four integer 2-vectors `u : Fin 4 → Fin 2 → ℤ` such that:
1. `(1 - p) 2^N ≤ u₀(0)² + u₀(1)² ≤ 2^N`,
2. `‖U₀ / ‖u₀‖ - U‖₂ ≤ ε` (complexified Frobenius norm),
3. `∑_{k=0}^3 (u_k(0)² + u_k(1)²) = 2^N`,
4. `realRUSTwoAncillaCompletion N u` is an `8 × 8` orthogonal matrix with entries in
   `ℤ[√2, 1/√2]` implementing the 2-ancilla real RUS circuit with success block `U₀ / ‖u₀‖`
   and three orthogonal recovery blocks. -/
theorem exists_real_twoAncilla_approxRUS (U : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε) (hε2 : ε < 2) :
    ∃ N ≥ 2, ∃ u : Fin 4 → Fin 2 → ℤ,
      (1 - p) * (2 : ℝ) ^ N ≤ ((u 0 0 : ℝ) ^ 2 + (u 0 1 : ℝ) ^ 2) ∧
      ((u 0 0 : ℝ) ^ 2 + (u 0 1 : ℝ) ^ 2) ≤ (2 : ℝ) ^ N ∧
      matFrobNorm (((‖int2VecToEuc (u 0)‖⁻¹ : ℝ) : ℂ) •
        (realPauliVecToMatrix (int2VecToEuc (u 0))).map Complex.ofReal -
          U.1.map Complex.ofReal) ≤ ε ∧
      ∑ k : Fin 4, (u k 0 ^ 2 + u k 1 ^ 2) = (2 : ℤ) ^ N ∧
      realRUSTwoAncillaCompletion N u ∈
        Matrix.orthogonalGroup ((Fin 2 → Fin 2) × Fin 2) ℝ ∧
      (∀ r c, realRUSTwoAncillaCompletion N u r c ∈ sqrtTwoDyadicSubring) := by
  let uS := realPauliVecEquivSO2.symm U
  let u4 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![uS.1 0, 0, uS.1 1, 0]
  have huS_sq : (uS.1 0) ^ 2 + (uS.1 1) ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp uS.2
    have hsq : ‖uS.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two] at hsq
    simpa [sq] using hsq
  have hu4_norm : ‖u4‖ = 1 := by
    have hsq : ‖u4‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_four]
      simp only [u4, Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linarith
    nlinarith [norm_nonneg u4]
  let c := 1 - (ε / 2) ^ 2
  have hc0 : 0 < c := by dsimp only [c]; nlinarith
  have hc1 : c < 1 := by dsimp only [c]; nlinarith
  let η : ℝ := min ((1 - Real.sqrt (1 - p)) / 2) ((1 - c) / 2)
  have hsqrt_lt : Real.sqrt (1 - p) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  let r : ℝ := 1 - η
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith
  have hr_pos : 0 < r := by
    dsimp only [r]
    have h1 : η ≤ (1 - c) / 2 := min_le_right _ _
    linarith
  let gap : ℝ := min (1 - r) (min (r - Real.sqrt (1 - p)) ((r * (1 - c)) / (1 + c)))
  have hgap_pos : 0 < gap := by
    refine lt_min (by linarith) (lt_min ?_ ?_)
    · have h1 : η ≤ (1 - Real.sqrt (1 - p)) / 2 := min_le_left _ _
      dsimp only [r]; linarith
    · exact div_pos (mul_pos hr_pos (by linarith)) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt 2 / gap)
  let N : ℕ := max 2 (2 * N₀)
  have hN2 : 2 ≤ N := le_max_left _ _
  let R : ℝ := Real.sqrt ((2 : ℝ) ^ N)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_gt : Real.sqrt 2 / gap < R := by
    have h2N : (N₀ : ℝ) < R := by
      have hle : (2 * N₀ : ℕ) ≤ N := le_max_right _ _
      have hpow : (2 : ℝ) ^ (2 * N₀) ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) hle
      have hge : (2 : ℝ) ^ N₀ ≤ R := by
        rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_comm N₀ 2]
        exact hpow
      have hnat : (N₀ : ℝ) < (2 : ℝ) ^ N₀ := by
        exact_mod_cast Nat.lt_two_pow_self (n := N₀)
      linarith
    linarith
  let u₀ : Fin 2 → ℤ := fun i ↦ round (r * R * uS.1 i)
  let e : EuclideanSpace ℝ (Fin 2) := int2VecToEuc u₀ - (r * R) • uS.1
  have he_norm : ‖e‖ ≤ Real.sqrt 2 / 2 := by
    have hsq : ‖e‖ ^ 2 ≤ 2 * (1 / 2 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      have hcoord : ∀ i : Fin 2, |e i| ≤ 1 / 2 := fun i ↦ by
        simp only [e, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, int2VecToEuc_apply, u₀]
        rw [abs_sub_comm]
        exact abs_sub_round (r * R * uS.1 i)
      have h0 : (e 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
      have h1 : (e 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
      simp only [Pi.star_apply, star_trivial]
      linarith
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 2 * (1 / 2 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [norm_nonneg e, Real.sqrt_nonneg 2]
  have he_lt : ‖e‖ < gap * R := by
    have h1 : Real.sqrt 2 < R * gap := (div_lt_iff₀ hgap_pos).mp hR_gt
    nlinarith [Real.sqrt_nonneg 2]
  have hu₀_eq : int2VecToEuc u₀ = (r * R) • uS.1 + e := by simp [e]
  have huS_norm : ‖uS.1‖ = 1 := mem_sphere_zero_iff_norm.mp uS.2
  have hu₀_le : ‖int2VecToEuc u₀‖ ≤ R := by
    calc ‖int2VecToEuc u₀‖
        = ‖(r * R) • uS.1 + e‖ := by rw [hu₀_eq]
      _ ≤ ‖(r * R) • uS.1‖ + ‖e‖ := norm_add_le _ _
      _ = r * R + ‖e‖ := by
          rw [norm_smul, huS_norm, mul_one, Real.norm_of_nonneg (mul_nonneg hr_pos.le hR_pos.le)]
      _ ≤ r * R + gap * R := by linarith
      _ ≤ r * R + (1 - r) * R := by
          have : gap ≤ 1 - r := min_le_left _ _
          nlinarith
      _ = R := by ring
  have hinner_ge : ⟪int2VecToEuc u₀, uS.1⟫_ℝ ≥ r * R - ‖e‖ := by
    have hcs : |⟪e, uS.1⟫_ℝ| ≤ ‖e‖ := by
      simpa [huS_norm] using abs_real_inner_le_norm e uS.1
    rw [hu₀_eq, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, huS_norm]
    simp only [conj_trivial, one_pow, mul_one]
    linarith [(abs_le.mp hcs).1]
  have hinner_low : Real.sqrt (1 - p) * R ≤ ⟪int2VecToEuc u₀, uS.1⟫_ℝ := by
    have hgap2 : gap ≤ r - Real.sqrt (1 - p) := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith
  have hnorm_low : (1 - p) * (2 : ℝ) ^ N ≤ ((u₀ 0 : ℝ) ^ 2 + (u₀ 1 : ℝ) ^ 2) := by
    have hcs : ⟪int2VecToEuc u₀, uS.1⟫_ℝ ≤ ‖int2VecToEuc u₀‖ := by
      simpa [huS_norm] using real_inner_le_norm (int2VecToEuc u₀) uS.1
    have hge : Real.sqrt (1 - p) * R ≤ ‖int2VecToEuc u₀‖ := le_trans hinner_low hcs
    have hsq1 : (Real.sqrt (1 - p) * R) ^ 2 ≤ ‖int2VecToEuc u₀‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hR_pos.le) hge 2
    have hsqL : (Real.sqrt (1 - p) * R) ^ 2 = (1 - p) * (2 : ℝ) ^ N := by
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
    have hsqR : ‖int2VecToEuc u₀‖ ^ 2 = (u₀ 0 : ℝ) ^ 2 + (u₀ 1 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp [sq]
    linarith
  have hnorm_high : ((u₀ 0 : ℝ) ^ 2 + (u₀ 1 : ℝ) ^ 2) ≤ (2 : ℝ) ^ N := by
    have hsq : ‖int2VecToEuc u₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu₀_le 2
    have hR2 : R ^ 2 = (2 : ℝ) ^ N := Real.sq_sqrt (by positivity)
    have hsqL : ‖int2VecToEuc u₀‖ ^ 2 = (u₀ 0 : ℝ) ^ 2 + (u₀ 1 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp [sq]
    linarith
  have hcone : c * ‖int2VecToEuc u₀‖ ≤ ⟪int2VecToEuc u₀, uS.1⟫_ℝ := by
    have hgap3 : gap ≤ (r * (1 - c)) / (1 + c) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul : gap * (1 + c) ≤ r * (1 - c) := (le_div_iff₀ (by linarith)).mp hgap3
    have hu₀_up : ‖int2VecToEuc u₀‖ ≤ r * R + ‖e‖ := by
      calc ‖int2VecToEuc u₀‖
          = ‖(r * R) • uS.1 + e‖ := by rw [hu₀_eq]
        _ ≤ ‖(r * R) • uS.1‖ + ‖e‖ := norm_add_le _ _
        _ = r * R + ‖e‖ := by
            rw [norm_smul, huS_norm, mul_one, Real.norm_of_nonneg (mul_nonneg hr_pos.le hR_pos.le)]
    nlinarith
  have hu₀_ne : int2VecToEuc u₀ ≠ 0 := by
    intro h0
    have hpos : 0 < (1 - p) * (2 : ℝ) ^ N := mul_pos (by linarith) (by positivity)
    have hz : (u₀ 0 : ℝ) ^ 2 + (u₀ 1 : ℝ) ^ 2 = 0 := by
      have hsq : ‖int2VecToEuc u₀‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two] at hsq
      simpa [sq] using hsq
    linarith
  let u₀4 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(u₀ 0 : ℝ), 0, (u₀ 1 : ℝ), 0]
  have hu₀4_norm : ‖u₀4‖ = ‖int2VecToEuc u₀‖ := by
    have hsq : ‖u₀4‖ ^ 2 = ‖int2VecToEuc u₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [u₀4]
    nlinarith [norm_nonneg u₀4, norm_nonneg (int2VecToEuc u₀)]
  have hinner4 : ⟪u₀4, u4⟫_ℝ = ⟪int2VecToEuc u₀, uS.1⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [u₀4, u4]
  have hdist : matFrobNorm (((‖int2VecToEuc u₀‖⁻¹ : ℝ) : ℂ) •
      (realPauliVecToMatrix (int2VecToEuc u₀)).map Complex.ofReal -
        U.1.map Complex.ofReal) ≤ ε := by
    have hUeq : U.1.map Complex.ofReal = pauliVecToMatrix u4 := by
      have h1 : U.1 = realPauliVecToMatrix uS.1 := by
        rw [← coe_realPauliVecEquivSO2_apply uS]
        exact (congrArg Subtype.val (realPauliVecEquivSO2.apply_symm_apply U)).symm
      rw [h1, realPauliVecToMatrix_map_ofReal]
    rw [hUeq, realPauliVecToMatrix_map_ofReal, ← hu₀4_norm]
    have hu₀4_ne : u₀4 ≠ 0 := by
      intro h0; exact hu₀_ne (norm_eq_zero.mp (by rw [← hu₀4_norm, h0, norm_zero]))
    change matFrobNorm (((‖u₀4‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix u₀4 - pauliVecToMatrix u4) ≤ ε
    rw [matFrobNorm_rescaled_sub_le_iff hu4_norm hu₀4_ne hε0, inner_smul_left, conj_trivial,
      hinner4, hu₀4_norm]
    have hpos : 0 < ‖int2VecToEuc u₀‖ := norm_pos_iff.mpr hu₀_ne
    have hmul := mul_le_mul_of_nonneg_left hcone (inv_nonneg.mpr hpos.le)
    have hcancel : ‖int2VecToEuc u₀‖⁻¹ * (c * ‖int2VecToEuc u₀‖) = c := by
      rw [← mul_assoc, mul_comm _ c, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    dsimp only [c] at hmul hcancel
    linarith
  have hrem_nn : 0 ≤ (2 : ℤ) ^ N - (u₀ 0 ^ 2 + u₀ 1 ^ 2) := by
    have hle : u₀ 0 ^ 2 + u₀ 1 ^ 2 ≤ (2 : ℤ) ^ N := by exact_mod_cast hnorm_high
    omega
  obtain ⟨u₁, u₂, u₃, hsix⟩ := exists_sum_six_squares hrem_nn
  let uAll : Fin 4 → Fin 2 → ℤ := ![u₀, u₁, u₂, u₃]
  have hsum4 : ∑ k : Fin 4, (uAll k 0 ^ 2 + uAll k 1 ^ 2) = (2 : ℤ) ^ N := by
    rw [Fin.sum_univ_four]
    simp only [uAll, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linarith
  obtain ⟨horth, _, _⟩ := realRUSTwoAncillaCompletion_mem_orthogonalGroup hsum4
  refine ⟨N, hN2, uAll, ?_, ?_, ?_, hsum4, horth,
    realRUSTwoAncillaCompletion_mem_sqrtTwoDyadic N uAll⟩
  · simpa [uAll] using hnorm_low
  · simpa [uAll] using hnorm_high
  · simpa [uAll] using hdist

/-! ### Section 3.2.3: Higher degree number fields (`main.tex` lines 613–689) -/

/-- The first real embedding `σ₁ : ℤ[√2] →+* ℝ`, `a + b√2 ↦ a + b√2` (`main.tex` line 625). -/
noncomputable def zsqrtdTwoEmbPos : Zsqrtd 2 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 2, Real.mul_self_sqrt (by norm_num)⟩

/-- The second real embedding `σ₂ : ℤ[√2] →+* ℝ`, `a + b√2 ↦ a - b√2` (`main.tex` line 625). -/
noncomputable def zsqrtdTwoEmbNeg : Zsqrtd 2 →+* ℝ :=
  Zsqrtd.lift ⟨-Real.sqrt 2, by rw [neg_mul_neg]; exact Real.mul_self_sqrt (by norm_num)⟩

/-- Evaluation formula for `zsqrtdTwoEmbPos`. -/
theorem zsqrtdTwoEmbPos_apply (z : Zsqrtd 2) :
    zsqrtdTwoEmbPos z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2 := by
  simp [zsqrtdTwoEmbPos, Zsqrtd.lift]

/-- Evaluation formula for `zsqrtdTwoEmbNeg`. -/
theorem zsqrtdTwoEmbNeg_apply (z : Zsqrtd 2) :
    zsqrtdTwoEmbNeg z = (z.re : ℝ) - (z.im : ℝ) * Real.sqrt 2 := by
  simp [zsqrtdTwoEmbNeg, Zsqrtd.lift, sub_eq_add_neg]

/-- The Clifford + `T` denominator norm `δ = 2 + √2 ∈ ℤ[√2]` (`main.tex` Table 2.1 & line 632). -/
def zsqrtdTwoDelta : Zsqrtd 2 := ⟨2, 1⟩

/-- `σ₁(δ) = 2 + √2 > 0`. -/
theorem zsqrtdTwoEmbPos_delta : zsqrtdTwoEmbPos zsqrtdTwoDelta = 2 + Real.sqrt 2 := by
  simp [zsqrtdTwoEmbPos_apply, zsqrtdTwoDelta]

/-- `σ₂(δ) = 2 - √2 > 0`. -/
theorem zsqrtdTwoEmbNeg_delta : zsqrtdTwoEmbNeg zsqrtdTwoDelta = 2 - Real.sqrt 2 := by
  simp [zsqrtdTwoEmbNeg_apply, zsqrtdTwoDelta]

/-- Both real embeddings of `δ = 2 + √2 ∈ ℤ[√2]` are strictly positive (i.e., `δ` is totally
positive). -/
theorem zsqrtdTwoDelta_totally_pos :
    0 < zsqrtdTwoEmbPos zsqrtdTwoDelta ∧ 0 < zsqrtdTwoEmbNeg zsqrtdTwoDelta := by
  rw [zsqrtdTwoEmbPos_delta, zsqrtdTwoEmbNeg_delta]
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by positivity, by linarith⟩

/-- Connection to Table 2.1 (`main.tex` lines 433, 632): for Clifford + `T`, the squared modulus of
the ring denominator `ξ = 1 + ζ₈` equals `σ₁(δ) = 2 + √2`. -/
theorem norm_one_add_zeta_eight_sq :
    ‖1 + zeta 8‖ ^ 2 = zsqrtdTwoEmbPos zsqrtdTwoDelta := by
  rw [zsqrtdTwoEmbPos_delta, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, zeta_eq_exp]
  have hmul : (Complex.I * (2 * Real.pi / ((8 : ℕ) : ℂ)) : ℂ) =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hre : (1 + Complex.exp (Complex.I * (2 * Real.pi / ((8 : ℕ) : ℂ)))).re =
      1 + Real.sqrt 2 / 2 := by
    rw [hmul, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
  have him : (1 + Complex.exp (Complex.I * (2 * Real.pi / ((8 : ℕ) : ℂ)))).im =
      Real.sqrt 2 / 2 := by
    rw [hmul, Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four,
      zero_add]
  rw [hre, him]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- For a totally real number field `F`, every complex embedding `φ : F →+* ℂ` factors through a
real embedding `F →+* ℝ` (`main.tex` lines 622–623). -/
noncomputable def totallyRealEmbedding (F : Type*) [Field F] [NumberField.IsTotallyReal F]
    (φ : F →+* ℂ) : F →+* ℝ :=
  (NumberField.IsTotallyReal.complexEmbedding_isReal φ).embedding

/-- Restriction of a real embedding of a totally real number field `F` to its ring of integers
`𝓞 F`. -/
noncomputable def ringOfIntegersRealEmb (F : Type*) [Field F] [NumberField.IsTotallyReal F]
    (φ : F →+* ℂ) : 𝓞 F →+* ℝ :=
  (totallyRealEmbedding F φ).comp (algebraMap (𝓞 F) F)

/-- Applying an embedding `σ : R →+* ℝ` coordinatewise to a 4-vector `u : Fin 4 → R` yields a real
4-vector in `EuclideanSpace ℝ (Fin 4)` (`main.tex` line 631). -/
def embedVec4 {R : Type*} [CommRing R] (σ : R →+* ℝ) (u : Fin 4 → R) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i ↦ σ (u i)

@[simp]
theorem embedVec4_apply {R : Type*} [CommRing R] (σ : R →+* ℝ) (u : Fin 4 → R) (i : Fin 4) :
    embedVec4 σ u i = σ (u i) := by
  rfl

/-- Real-linear map sending `4d` integral-basis coordinates `x : Fin 4 × ι → ℝ` (where
`ι = Free.ChooseBasisIndex ℤ (𝓞 F)`) to the embedded 4-vector `σ_φ(∑_j x_{i,j} z_j) ∈ ℝ⁴`
(`main.tex` lines 635–639). -/
noncomputable def integralCoordsToRealVec (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (φ : F →+* ℂ) :
    EuclideanSpace ℝ (Fin 4 × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4) where
  toFun x := WithLp.toLp 2 fun i ↦
    ∑ j : Module.Free.ChooseBasisIndex ℤ (𝓞 F),
      x (i, j) * ringOfIntegersRealEmb F φ (NumberField.RingOfIntegers.basis F j)
  map_add' x y := by
    ext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [Finset.mul_sum, mul_assoc]

/-- On integer coordinates `a : Fin 4 × ι → ℤ`, `integralCoordsToRealVec` agrees with applying the
real embedding `ringOfIntegersRealEmb F φ` coordinatewise to `u₀(i) = ∑_j a_{i,j} • z_j`. -/
theorem integralCoordsToRealVec_int (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (φ : F →+* ℂ)
    (a : Fin 4 × Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ℤ) :
    integralCoordsToRealVec F φ (WithLp.toLp 2 fun p ↦ (a p : ℝ)) =
      embedVec4 (ringOfIntegersRealEmb F φ)
        (fun i ↦ ∑ j, a (i, j) • NumberField.RingOfIntegers.basis F j) := by
  ext i
  simp [integralCoordsToRealVec, embedVec4, map_sum, zsmul_eq_mul, map_mul, map_intCast]

/-- The `4d`-dimensional point enumeration region over the ring of integers `𝓞 F` of a totally real
number field `F` (`main.tex` lines 640–650):
* (641) `⟨σ₁(u₀) / ‖σ₁(u₀)‖, u⟩ ≥ 1 - (ε / 2)²` (with `σ₁(u₀) ≠ 0`),
* (644) `|⟨σ₁(u₀), u⟩| ≥ √((1 - p) σ₁(δ)^N)`,
* (647) `⟨σ_φ(u₀), σ_φ(u₀)⟩ ≤ σ_φ(δ)^N` for every embedding `φ : F →+* ℂ`. -/
def higherDegreePointEnumRegion (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (φ₁ : F →+* ℂ) (δ : 𝓞 F) (N : ℕ)
    (u : EuclideanSpace ℝ (Fin 4)) (p ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin 4 × Module.Free.ChooseBasisIndex ℤ (𝓞 F))) :=
  {x |
    let v₁ := integralCoordsToRealVec F φ₁ x
    v₁ ≠ 0 ∧
    1 - (ε / 2) ^ 2 ≤ ⟪‖v₁‖⁻¹ • v₁, u⟫_ℝ ∧
    Real.sqrt ((1 - p) * (ringOfIntegersRealEmb F φ₁ δ) ^ N) ≤ |⟪v₁, u⟫_ℝ| ∧
    ∀ φ : F →+* ℂ,
      let v := integralCoordsToRealVec F φ x
      ⟪v, v⟫_ℝ ≤ (ringOfIntegersRealEmb F φ δ) ^ N}

/-- **Convexity of the `4d`-dimensional higher-degree point enumeration region** (`main.tex` lines
639–650): because constraint (641) keeps the unsquared inner-product inequality
`1 - (ε/2)² ≤ ⟨σ₁(u₀)/‖σ₁(u₀)‖, u⟩` with `1 - (ε/2)² > 0`, every point in the region
automatically satisfies `0 < ⟨σ₁(u₀), u⟩`, so `|⟨σ₁(u₀), u⟩| = ⟨σ₁(u₀), u⟩` and the literal
region (641)–(649) is genuinely convex! -/
theorem convex_higherDegreePointEnumRegion (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (φ₁ : F →+* ℂ) (δ : 𝓞 F) (N : ℕ)
    (u : EuclideanSpace ℝ (Fin 4)) {p ε : ℝ} (hp1 : p < 1) (hε0 : 0 ≤ ε) (hε2 : ε < 2)
    (hδ₁ : 0 < ringOfIntegersRealEmb F φ₁ δ) :
    Convex ℝ (higherDegreePointEnumRegion F φ₁ δ N u p ε) := by
  have hc_pos : 0 < 1 - (ε / 2) ^ 2 := by nlinarith
  have hlow_pos : 0 < Real.sqrt ((1 - p) * (ringOfIntegersRealEmb F φ₁ δ) ^ N) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (pow_pos hδ₁ N))
  have hchar : higherDegreePointEnumRegion F φ₁ δ N u p ε =
      ((integralCoordsToRealVec F φ₁) ⁻¹' hyperbolicCone u (1 - (ε / 2) ^ 2)) ∩
      {x | Real.sqrt ((1 - p) * (ringOfIntegersRealEmb F φ₁ δ) ^ N) ≤
        ⟪integralCoordsToRealVec F φ₁ x, u⟫_ℝ} ∩
      ⋂ φ : F →+* ℂ, {x | ⟪integralCoordsToRealVec F φ x, integralCoordsToRealVec F φ x⟫_ℝ ≤
        (ringOfIntegersRealEmb F φ δ) ^ N} := by
    ext x
    simp only [higherDegreePointEnumRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      mem_hyperbolicCone_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hv₁, hcone, hlow, hball⟩
      have hpos_norm : 0 < ‖integralCoordsToRealVec F φ₁ x‖ := norm_pos_iff.mpr hv₁
      have hcone' : (1 - (ε / 2) ^ 2) * ‖integralCoordsToRealVec F φ₁ x‖ ≤
          ⟪u, integralCoordsToRealVec F φ₁ x⟫_ℝ := by
        rw [inner_smul_left, conj_trivial, real_inner_comm] at hcone
        have hmul := mul_le_mul_of_nonneg_right hcone hpos_norm.le
        have hcancel : ‖integralCoordsToRealVec F φ₁ x‖⁻¹ *
            ⟪u, integralCoordsToRealVec F φ₁ x⟫_ℝ * ‖integralCoordsToRealVec F φ₁ x‖ =
            ⟪u, integralCoordsToRealVec F φ₁ x⟫_ℝ := by
          rw [mul_comm _ ‖integralCoordsToRealVec F φ₁ x‖, ← mul_assoc,
            mul_inv_cancel₀ hpos_norm.ne', one_mul]
        linarith
      have hinner_pos : 0 < ⟪integralCoordsToRealVec F φ₁ x, u⟫_ℝ := by
        rw [real_inner_comm]; nlinarith
      rw [abs_of_pos hinner_pos] at hlow
      exact ⟨⟨hcone', hlow⟩, hball⟩
    · rintro ⟨⟨hcone', hlow⟩, hball⟩
      have hinner_pos : 0 < ⟪integralCoordsToRealVec F φ₁ x, u⟫_ℝ := lt_of_lt_of_le hlow_pos hlow
      have hv₁ : integralCoordsToRealVec F φ₁ x ≠ 0 := by
        intro h0
        rw [h0, inner_zero_left] at hinner_pos
        exact lt_irrefl 0 hinner_pos
      have hpos_norm : 0 < ‖integralCoordsToRealVec F φ₁ x‖ := norm_pos_iff.mpr hv₁
      have hcone : 1 - (ε / 2) ^ 2 ≤
          ⟪‖integralCoordsToRealVec F φ₁ x‖⁻¹ • integralCoordsToRealVec F φ₁ x, u⟫_ℝ := by
        rw [inner_smul_left, conj_trivial, real_inner_comm]
        have hmul := mul_le_mul_of_nonneg_left hcone' (inv_nonneg.mpr hpos_norm.le)
        have hcancel : ‖integralCoordsToRealVec F φ₁ x‖⁻¹ *
            ((1 - (ε / 2) ^ 2) * ‖integralCoordsToRealVec F φ₁ x‖) = 1 - (ε / 2) ^ 2 := by
          rw [← mul_assoc, mul_comm _ (1 - (ε / 2) ^ 2), mul_assoc,
            inv_mul_cancel₀ hpos_norm.ne', mul_one]
        linarith
      rw [← abs_of_pos hinner_pos] at hlow
      exact ⟨hv₁, hcone, hlow, hball⟩
  rw [hchar]
  refine ((convex_hyperbolicCone u hc_pos.le).linear_preimage (integralCoordsToRealVec F φ₁)).inter
    ?_ |>.inter ?_
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, map_add, map_smul, inner_add_left, inner_smul_left,
      conj_trivial] at hx hy ⊢
    nlinarith
  · refine convex_iInter fun φ ↦ ?_
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, real_inner_self_eq_norm_sq] at hx hy ⊢
    let L := integralCoordsToRealVec F φ
    have hRnn : 0 ≤ (ringOfIntegersRealEmb F φ δ) ^ N := le_trans (sq_nonneg ‖L x‖) hx
    have hL : ‖L (a • x + b • y)‖ ≤ a * ‖L x‖ + b * ‖L y‖ := by
      rw [map_add, map_smul, map_smul]
      calc ‖a • L x + b • L y‖
          ≤ ‖a • L x‖ + ‖b • L y‖ := norm_add_le _ _
        _ = a * ‖L x‖ + b * ‖L y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖L (a • x + b • y)‖ ^ 2 ≤ (a * ‖L x‖ + b * ‖L y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hL 2
    have hbound : (a * ‖L x‖ + b * ‖L y‖) ^ 2 ≤ a * ‖L x‖ ^ 2 + b * ‖L y‖ ^ 2 := by
      have hdiff : a * ‖L x‖ ^ 2 + b * ‖L y‖ ^ 2 - (a * ‖L x‖ + b * ‖L y‖) ^ 2 =
          a * b * (‖L x‖ - ‖L y‖) ^ 2 := by
        linear_combination -(a * ‖L x‖ ^ 2 + b * ‖L y‖ ^ 2) * hab
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖L x‖ - ‖L y‖))]
    nlinarith

/-- Soundness of the `4d`-dimensional point enumeration constraints (`main.tex` lines 640–656):
any integer point `a` in `higherDegreePointEnumRegion` defines `u₀ : Fin 4 → 𝓞 F` achieving:
* Frobenius approximation error `≤ ε`,
* success probability `⟪σ₁(u₀), σ₁(u₀)⟫ / σ₁(δ)^N ≥ 1 - p`,
* nonnegative right-hand side `0 ≤ σ_φ(δ^N - ∑ u₀²)` under every real embedding `φ`. -/
theorem higherDegree_pointEnum_sound (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (φ₁ : F →+* ℂ) (δ : 𝓞 F) (N : ℕ)
    (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) {p ε : ℝ}
    (hp1 : p < 1) (hε0 : 0 < ε) (hδ₁ : 0 < ringOfIntegersRealEmb F φ₁ δ)
    (a : Fin 4 × Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ℤ)
    (ha : WithLp.toLp 2 (fun q ↦ (a q : ℝ)) ∈ higherDegreePointEnumRegion F φ₁ δ N u p ε) :
    let u₀ : Fin 4 → 𝓞 F := fun i ↦ ∑ j, a (i, j) • NumberField.RingOfIntegers.basis F j
    let v₁ := embedVec4 (ringOfIntegersRealEmb F φ₁) u₀
    matFrobNorm (((‖v₁‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix v₁ - pauliVecToMatrix u) ≤ ε ∧
    (1 - p) * (ringOfIntegersRealEmb F φ₁ δ) ^ N ≤ ⟪v₁, v₁⟫_ℝ ∧
    ∀ φ : F →+* ℂ, 0 ≤ ringOfIntegersRealEmb F φ (δ ^ N - ∑ i : Fin 4, u₀ i ^ 2) := by
  intro u₀ v₁
  rcases ha with ⟨hv₁_ne, hcone, hlow, hball⟩
  have hv₁_eq : integralCoordsToRealVec F φ₁ (WithLp.toLp 2 fun q ↦ (a q : ℝ)) = v₁ :=
    integralCoordsToRealVec_int F φ₁ a
  rw [hv₁_eq] at hv₁_ne hcone hlow
  refine ⟨?_, ?_, ?_⟩
  · rw [matFrobNorm_rescaled_sub_le_iff hu hv₁_ne hε0]
    exact hcone
  · have hcs : |⟪v₁, u⟫_ℝ| ≤ ‖v₁‖ := by
      simpa [hu] using abs_real_inner_le_norm v₁ u
    have hle : Real.sqrt ((1 - p) * (ringOfIntegersRealEmb F φ₁ δ) ^ N) ≤ ‖v₁‖ :=
      le_trans hlow hcs
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (mul_nonneg (by linarith) (pow_nonneg hδ₁.le N)),
      ← real_inner_self_eq_norm_sq] at hsq
    exact hsq
  · intro φ
    have hφ := hball φ
    rw [integralCoordsToRealVec_int F φ a] at hφ
    rw [map_sub, map_pow, map_sum, sub_nonneg]
    have hsum : ∑ i : Fin 4, ringOfIntegersRealEmb F φ (u₀ i ^ 2) =
        ⟪embedVec4 (ringOfIntegersRealEmb F φ) u₀,
          embedVec4 (ringOfIntegersRealEmb F φ) u₀⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sq]
    rw [hsum]
    exact hφ

/-- **Necessity of embedding nonnegativity** (`main.tex` lines 651–656): if the generalized norm
equation `∑ u₁² = δ^N - ∑ u₀²` admits a solution `u₁ : Fin 4 → 𝓞 F`, then the right-hand side is
nonnegative under every real embedding `φ : F →+* ℂ`. -/
theorem higherDegree_normEq_necessary (F : Type*) [Field F] [NumberField.IsTotallyReal F]
    {δ : 𝓞 F} {N : ℕ} {u₀ u₁ : Fin 4 → 𝓞 F}
    (h : ∑ i : Fin 4, u₁ i ^ 2 = δ ^ N - ∑ i : Fin 4, u₀ i ^ 2) (φ : F →+* ℂ) :
    0 ≤ ringOfIntegersRealEmb F φ (δ ^ N - ∑ i : Fin 4, u₀ i ^ 2) := by
  rw [← h, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by rw [map_pow]; exact sq_nonneg _

/-- Generalized `4 × 2` RUS isometry `[U₀ / ξ^N; U₁ / ξ^N]` over a totally real ring `R` embedded
via `σ : R →+* ℝ` with denominator `ξ : ℂ` satisfying `‖ξ‖² = σ(δ)` (`main.tex` lines 632,
651–656). -/
noncomputable def higherDegreeTargetIsometry {R : Type*} [CommRing R] (σ : R →+* ℝ)
    (ξ : ℂ) (N : ℕ) (u₀ u₁ : Fin 4 → R) :
    Matrix ((Fin 1 → Fin 2) × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun ⟨j, r⟩ c ↦
    (ξ ^ N)⁻¹ *
      (if j 0 = 0 then pauliVecToMatrix (embedVec4 σ u₀) r c
       else pauliVecToMatrix (embedVec4 σ u₁) r c)

/-- Whenever `∑ u₀² + ∑ u₁² = δ^N` in `R` and `‖ξ‖² = σ(δ) > 0`, `higherDegreeTargetIsometry` is a
`4 × 2` complex isometry (`main.tex` lines 651–656). -/
theorem higherDegreeTargetIsometry_isMatrixIsometry {R : Type*} [CommRing R] (σ : R →+* ℝ)
    {δ : R} {ξ : ℂ} {N : ℕ} {u₀ u₁ : Fin 4 → R}
    (hξ : ‖ξ‖ ^ 2 = σ δ) (hδ : 0 < σ δ)
    (hsum : ∑ i : Fin 4, u₀ i ^ 2 + ∑ i : Fin 4, u₁ i ^ 2 = δ ^ N) :
    IsMatrixIsometry (higherDegreeTargetIsometry σ ξ N u₀ u₁) := by
  rw [isMatrixIsometry_iff]
  have hinner : ∀ u : Fin 4 → R,
      ⟪embedVec4 σ u, embedVec4 σ u⟫_ℝ = σ (∑ i : Fin 4, u i ^ 2) := by
    intro u
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  have hξ_norm : ‖ξ ^ N‖ ^ 2 = (σ δ) ^ N := by
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul, hξ]
  have hinv_mul : star ((ξ ^ N)⁻¹) * (ξ ^ N)⁻¹ = (((σ δ) ^ N : ℝ) : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_mul', norm_inv, ← Complex.ofReal_pow, inv_pow, hξ_norm,
      Complex.ofReal_inv]
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have heq := Fintype.sum_equiv oneQubitEquiv
    (fun j : Fin 1 → Fin 2 ↦ ∑ r : Fin 2,
      (higherDegreeTargetIsometry σ ξ N u₀ u₁)ᴴ a (j, r) *
        higherDegreeTargetIsometry σ ξ N u₀ u₁ (j, r) b)
    (fun k : Fin 2 ↦ ∑ r : Fin 2,
      (higherDegreeTargetIsometry σ ξ N u₀ u₁)ᴴ a (fun _ ↦ k, r) *
        higherDegreeTargetIsometry σ ξ N u₀ u₁ (fun _ ↦ k, r) b)
    (fun j ↦ by
      have hj : j = fun _ ↦ oneQubitEquiv j := by
        funext i; fin_cases i; exact (oneQubitEquiv_apply j).symm
      conv_lhs => rw [hj])
  rw [heq, Fin.sum_univ_two]
  have hpull : ∀ v : EuclideanSpace ℝ (Fin 4),
      ∑ r : Fin 2, star ((ξ ^ N)⁻¹ * pauliVecToMatrix v r a) *
          ((ξ ^ N)⁻¹ * pauliVecToMatrix v r b) =
        (star ((ξ ^ N)⁻¹) * (ξ ^ N)⁻¹) *
          ((pauliVecToMatrix v)ᴴ * pauliVecToMatrix v) a b := by
    intro v
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, star_mul']
    ring
  simp only [Matrix.conjTranspose_apply, higherDegreeTargetIsometry, Matrix.of_apply, ↓reduceIte,
    one_ne_zero]
  rw [hpull, hpull, pauliVecToMatrix_conjTranspose_mul, pauliVecToMatrix_conjTranspose_mul,
    hinv_mul, hinner, hinner]
  simp only [Matrix.smul_apply, smul_eq_mul, pauliI_eq]
  have hσ_sum : σ (∑ i : Fin 4, u₀ i ^ 2) + σ (∑ i : Fin 4, u₁ i ^ 2) = (σ δ) ^ N := by
    rw [← map_add, hsum, map_pow]
  have hne : (((σ δ) ^ N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hδ N).ne'
  calc (((σ δ) ^ N : ℝ) : ℂ)⁻¹ *
        ((σ (∑ i : Fin 4, u₀ i ^ 2) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b) +
      (((σ δ) ^ N : ℝ) : ℂ)⁻¹ *
        ((σ (∑ i : Fin 4, u₁ i ^ 2) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b)
      = (((σ δ) ^ N : ℝ) : ℂ)⁻¹ *
          (((σ (∑ i : Fin 4, u₀ i ^ 2) + σ (∑ i : Fin 4, u₁ i ^ 2) : ℝ) : ℂ)) *
          (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by push_cast; ring
    _ = (((σ δ) ^ N : ℝ) : ℂ)⁻¹ * (((σ δ) ^ N : ℝ) : ℂ) *
          (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
        rw [hσ_sum]
    _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by rw [inv_mul_cancel₀ hne, one_mul]

/-- **Relative norm equation reduction** (`main.tex` lines 659–675): choosing `u₁_I, u₁_X ∈ R` and
solving the binary relative norm equation `u₁_Y² + u₁_Z² = δ^N - ∑ u₀² - u₁_I² - u₁_X²` produces
a solution `u₁ : Fin 4 → R` to the four-squares norm equation `∑ u₁² = δ^N - ∑ u₀²`. -/
theorem relative_norm_eq_reduces_four_squares {R : Type*} [CommRing R]
    {δ : R} {N : ℕ} {u₀ : Fin 4 → R} {u₁I u₁X u₁Y u₁Z : R}
    (hrel : u₁Y ^ 2 + u₁Z ^ 2 = δ ^ N - (∑ i : Fin 4, u₀ i ^ 2) - u₁I ^ 2 - u₁X ^ 2) :
    let u₁ : Fin 4 → R := ![u₁I, u₁X, u₁Y, u₁Z]
    ∑ i : Fin 4, u₁ i ^ 2 = δ ^ N - ∑ i : Fin 4, u₀ i ^ 2 := by
  intro u₁
  rw [Fin.sum_univ_four]
  simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination hrel

/-- Necessity of the embedding inequality `σ_φ(u₁_I² + u₁_X²) ≤ σ_φ(δ^N - ∑ u₀²)` for solvability
of the relative norm equation (`main.tex` line 667). -/
theorem relative_norm_eq_necessary {R : Type*} [CommRing R] (σ : R →+* ℝ)
    {δ : R} {N : ℕ} {u₀ : Fin 4 → R} {u₁I u₁X u₁Y u₁Z : R}
    (hrel : u₁Y ^ 2 + u₁Z ^ 2 = δ ^ N - (∑ i : Fin 4, u₀ i ^ 2) - u₁I ^ 2 - u₁X ^ 2) :
    σ (u₁I ^ 2 + u₁X ^ 2) ≤ σ (δ ^ N - ∑ i : Fin 4, u₀ i ^ 2) := by
  have hnn : 0 ≤ σ (u₁Y ^ 2 + u₁Z ^ 2) := by
    rw [map_add, map_pow, map_pow]
    positivity
  rw [hrel, map_sub, map_sub] at hnn
  rw [map_add]
  linarith

/-- **Totally real `E` generalization with 2 ancillas** (`main.tex` lines 677–679): setting the
`X, Z` coordinates to zero over a totally real ring `R` embedded via `σ : R →+* ℝ` and solving the
six-squares equation `∑_{k=0}^3 (u_{k,I}² + u_{k,Y}²) = δ^N` (with `σ(δ) > 0`) yields an explicit
`8 × 8` real orthogonal matrix whose first two columns are the scaled real rotation blocks
`[U₀; U₁; U₂; U₃] / √(σ(δ)^N)`. -/
theorem totallyReal_twoAncilla_orthogonal {R : Type*} [CommRing R] (σ : R →+* ℝ)
    {δ : R} {N : ℕ} {u : Fin 4 → Fin 2 → R}
    (hδ : 0 < σ δ)
    (hsum : ∑ k : Fin 4, (u k 0 ^ 2 + u k 1 ^ 2) = δ ^ N) :
    ((Real.sqrt ((σ δ) ^ N))⁻¹ •
      octonionCompletionMatrix (fun k ↦ σ (u k 0)) (fun k ↦ σ (u k 1))) ∈
        Matrix.orthogonalGroup (Fin 8) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hS : ∑ k : Fin 4, (σ (u k 0) ^ 2 + σ (u k 1) ^ 2) = (σ δ) ^ N := by
    have h1 := congrArg σ hsum
    simpa [map_sum, map_add, map_pow] using h1
  have hsq : ((Real.sqrt ((σ δ) ^ N))⁻¹) ^ 2 * (σ δ) ^ N = 1 := by
    rw [inv_pow, Real.sq_sqrt (pow_nonneg hδ.le N), inv_mul_cancel₀ (pow_pos hδ N).ne']
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    octonionCompletionMatrix_transpose_mul, hS, smul_smul, ← sq, hsq, one_smul]

/-! ### Quaternion algebra order correspondence (`main.tex` lines 681–687) -/

/-- Ring homomorphism from the quaternion algebra `ℍ[R, -1, 0, -1]` (for any commutative ring `R`
equipped with a real embedding `σ : R →+* ℝ`) into `Matrix (Fin 2) (Fin 2) ℂ`, sending
`⟨u_I, u_Z, u_Y, u_X⟩ ↦ σ(u_I) I + σ(u_X) iX + σ(u_Y) iY + σ(u_Z) iZ` (`main.tex` lines
681–687). -/
noncomputable def quatAlgToComplexMatrix {R : Type*} [CommRing R] (σ : R →+* ℝ) :
    QuaternionAlgebra R (-1) 0 (-1) →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun q :=
    pauliVecToMatrix (WithLp.toLp 2 ![σ q.re, σ q.imK, σ q.imJ, σ q.imI])
  map_one' := by
    ext i j
    rw [pauliVecToMatrix_eq_toComplexMatrix, Quaternion.toComplexMatrix_apply]
    rcases fin_two_cases_g i with rfl | rfl <;> rcases fin_two_cases_g j with rfl | rfl <;>
      simp [vecToQuat_re, vecToQuat_imI, vecToQuat_imJ, vecToQuat_imK]
  map_mul' q₁ q₂ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, pauliVecToMatrix_eq_toComplexMatrix,
      pauliVecToMatrix_eq_toComplexMatrix, pauliVecToMatrix_eq_toComplexMatrix,
      Quaternion.toComplexMatrix_apply, Quaternion.toComplexMatrix_apply,
      Quaternion.toComplexMatrix_apply]
    rcases fin_two_cases_g i with rfl | rfl <;> rcases fin_two_cases_g j with rfl | rfl <;>
      apply Complex.ext <;>
      simp [vecToQuat_re, vecToQuat_imI, vecToQuat_imJ, vecToQuat_imK] <;>
      ring
  map_zero' := by
    ext i j
    rw [pauliVecToMatrix_eq_toComplexMatrix, Quaternion.toComplexMatrix_apply]
    rcases fin_two_cases_g i with rfl | rfl <;> rcases fin_two_cases_g j with rfl | rfl <;>
      simp [vecToQuat_re, vecToQuat_imI, vecToQuat_imJ, vecToQuat_imK]
  map_add' q₁ q₂ := by
    ext i j
    rw [Matrix.add_apply, pauliVecToMatrix_eq_toComplexMatrix,
      pauliVecToMatrix_eq_toComplexMatrix, pauliVecToMatrix_eq_toComplexMatrix,
      Quaternion.toComplexMatrix_apply, Quaternion.toComplexMatrix_apply,
      Quaternion.toComplexMatrix_apply]
    rcases fin_two_cases_g i with rfl | rfl <;> rcases fin_two_cases_g j with rfl | rfl <;>
      simp [vecToQuat_re, vecToQuat_imI, vecToQuat_imJ, vecToQuat_imK] <;> ring

/-- Entrywise / Pauli-vector formula for `quatAlgToComplexMatrix`. -/
theorem quatAlgToComplexMatrix_apply {R : Type*} [CommRing R] (σ : R →+* ℝ)
    (q : QuaternionAlgebra R (-1) 0 (-1)) :
    quatAlgToComplexMatrix σ q =
      pauliVecToMatrix (WithLp.toLp 2 ![σ q.re, σ q.imK, σ q.imJ, σ q.imI]) := by
  rfl

/-- `quatAlgToComplexMatrix` preserves quaternion conjugation (sending `star` to conjugate
transpose). -/
theorem quatAlgToComplexMatrix_star {R : Type*} [CommRing R] (σ : R →+* ℝ)
    (q : QuaternionAlgebra R (-1) 0 (-1)) :
    quatAlgToComplexMatrix σ (star q) = (quatAlgToComplexMatrix σ q)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply, quatAlgToComplexMatrix_apply, quatAlgToComplexMatrix_apply,
    pauliVecToMatrix_eq_toComplexMatrix, pauliVecToMatrix_eq_toComplexMatrix,
    Quaternion.toComplexMatrix_apply, Quaternion.toComplexMatrix_apply]
  rcases fin_two_cases_g i with rfl | rfl <;> rcases fin_two_cases_g j with rfl | rfl <;>
    simp [vecToQuat_re, vecToQuat_imI, vecToQuat_imJ, vecToQuat_imK]

/-- `quatAlgToComplexMatrix` intertwines `TauCeti`'s quaternion norm quadratic form
`QuaternionAlgebra.normForm (-1) 0 (-1)` with the `2 × 2` matrix determinant. -/
theorem quatAlgToComplexMatrix_det {R : Type*} [CommRing R] (σ : R →+* ℝ)
    (q : QuaternionAlgebra R (-1) 0 (-1)) :
    (quatAlgToComplexMatrix σ q).det =
      ((σ (QuaternionAlgebra.normForm (-1) 0 (-1) q) : ℝ) : ℂ) := by
  rw [quatAlgToComplexMatrix_apply, det_pauliVecToMatrix, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_four, QuaternionAlgebra.normForm_apply_coordinates]
  simp only [Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_add,
    map_sub, map_mul, map_pow, map_neg, map_one, map_zero]
  push_cast
  ring

/-- `quatAlgToComplexMatrix σ` is injective whenever `σ : R →+* ℝ` is injective (in particular for
every real embedding of a totally real number field `F` and its restriction to `𝓞 F`). -/
theorem quatAlgToComplexMatrix_injective {R : Type*} [CommRing R] {σ : R →+* ℝ}
    (hσ : Function.Injective σ) :
    Function.Injective (quatAlgToComplexMatrix σ) := by
  intro q₁ q₂ h
  have hvec := congrArg WithLp.ofLp (pauliVecToMatrix_injective h)
  have h0 := congrFun hvec 0
  have h1 := congrFun hvec 1
  have h2 := congrFun hvec 2
  have h3 := congrFun hvec 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
  ext
  · exact hσ h0
  · exact hσ h3
  · exact hσ h2
  · exact hσ h1

/-- **Quaternion algebra order correspondence** (`main.tex` lines 682–686): the image of the
`R`-order `QuaternionAlgebra R (-1) 0 (-1)` under `quatAlgToComplexMatrix σ` is exactly the set of
`2 × 2` Pauli-linear combinations `{ σ(u_I) I + σ(u_X) iX + σ(u_Y) iY + σ(u_Z) iZ : u ∈ R⁴ }`. -/
theorem range_quatAlgToComplexMatrix {R : Type*} [CommRing R] (σ : R →+* ℝ) :
    Set.range (quatAlgToComplexMatrix σ) =
      {M | ∃ u : Fin 4 → R, M = pauliVecToMatrix (embedVec4 σ u)} := by
  ext M
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨![q.re, q.imK, q.imJ, q.imI], ?_⟩
    rw [quatAlgToComplexMatrix_apply]
    congr 1
    ext i
    fin_cases i <;> simp [embedVec4]
  · rintro ⟨u, rfl⟩
    refine ⟨⟨u 0, u 3, u 2, u 1⟩, ?_⟩
    rw [quatAlgToComplexMatrix_apply]
    congr 1
    ext i
    fin_cases i <;> simp [embedVec4]

/-! ### Non-degenerate joint non-vacuity witnesses for Sections 3.2.2 and 3.2.3 -/

/-- Non-degenerate concrete witness for Section 3.2.2 (real 2-ancilla RUS over `ℤ[√2, 1/√2]`):
for the non-trivial rotation `U = [[3/5, 4/5], [-4/5, 3/5]] ∈ SO(2)`, `N = 5`, `p = 1/2`,
`ε = 1/2`, with `u₀ = (3, 4)`, `u₁ = (2, 1)`, `u₂ = (1, 1)`, `u₃ = (0, 0)`,
`realRUSTwoAncillaCompletion` is an `8 × 8` orthogonal matrix over `ℤ[√2, 1/√2]` whose first two
columns match the RUS blocks with success probability `25/32 ≥ 1/2` and exact target `U`. -/
theorem nonvacuity_real_twoAncilla_RUS :
    let u : Fin 4 → Fin 2 → ℤ := ![![3, 4], ![2, 1], ![1, 1], ![0, 0]]
    (1 - (1 / 2 : ℝ)) * (2 : ℝ) ^ 5 ≤ ((u 0 0 : ℝ) ^ 2 + (u 0 1 : ℝ) ^ 2) ∧
      ∑ k : Fin 4, (u k 0 ^ 2 + u k 1 ^ 2) = (2 : ℤ) ^ 5 ∧
      realRUSTwoAncillaCompletion 5 u ∈
        Matrix.orthogonalGroup ((Fin 2 → Fin 2) × Fin 2) ℝ ∧
      (∀ r c, realRUSTwoAncillaCompletion 5 u r c ∈ sqrtTwoDyadicSubring) := by
  intro u
  have hsum : ∑ k : Fin 4, (u k 0 ^ 2 + u k 1 ^ 2) = (2 : ℤ) ^ 5 := by
    rw [Fin.sum_univ_four]; simp [u]
  obtain ⟨horth, _, _⟩ := realRUSTwoAncillaCompletion_mem_orthogonalGroup hsum
  refine ⟨?_, hsum, horth, realRUSTwoAncillaCompletion_mem_sqrtTwoDyadic 5 u⟩
  simp [u]
  norm_num

/-- Non-degenerate concrete witness for Section 3.2.3 over `ℤ[√2]` (`F = ℚ(√2)`, Clifford + `T`,
`δ = 2 + √2`, `ξ = 1 + ζ₈`, `N = 4`): with `u₀ = (3+2√2, 3+2√2, 3+2√2, 0)` and
`u₁ = (3+2√2, 0, 0, 0)`, we have `∑ u₀² + ∑ u₁² = δ⁴` in `ℤ[√2]`, both real embeddings satisfy the
norm bound, `higherDegreeTargetIsometry` is a genuine `4 × 2` complex isometry, and the success
probability is `3/4`. -/
theorem nonvacuity_zsqrtdTwo_higherDegree :
    let u₀ : Fin 4 → Zsqrtd 2 := ![⟨3, 2⟩, ⟨3, 2⟩, ⟨3, 2⟩, 0]
    let u₁ : Fin 4 → Zsqrtd 2 := ![⟨3, 2⟩, 0, 0, 0]
    ∑ i : Fin 4, u₀ i ^ 2 + ∑ i : Fin 4, u₁ i ^ 2 = zsqrtdTwoDelta ^ 4 ∧
      IsMatrixIsometry
        (higherDegreeTargetIsometry zsqrtdTwoEmbPos (1 + zeta 8) 4 u₀ u₁) ∧
      (3 / 4 : ℝ) * (zsqrtdTwoEmbPos zsqrtdTwoDelta) ^ 4 =
        ⟪embedVec4 zsqrtdTwoEmbPos u₀, embedVec4 zsqrtdTwoEmbPos u₀⟫_ℝ := by
  intro u₀ u₁
  have hsum : ∑ i : Fin 4, u₀ i ^ 2 + ∑ i : Fin 4, u₁ i ^ 2 = zsqrtdTwoDelta ^ 4 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [u₀, u₁, zsqrtdTwoDelta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    decide
  have hiso : IsMatrixIsometry
      (higherDegreeTargetIsometry zsqrtdTwoEmbPos (1 + zeta 8) 4 u₀ u₁) :=
    higherDegreeTargetIsometry_isMatrixIsometry zsqrtdTwoEmbPos norm_one_add_zeta_eight_sq
      zsqrtdTwoDelta_totally_pos.1 hsum
  refine ⟨hsum, hiso, ?_⟩
  rw [zsqrtdTwoEmbPos_delta, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp only [u₀, embedVec4_apply, Pi.star_apply, star_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, zsqrtdTwoEmbPos_apply, map_zero]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (2 + Real.sqrt 2) ^ 2 = 6 + 4 * Real.sqrt 2 := by nlinarith [hsq]
  have h4 : (2 + Real.sqrt 2) ^ 4 = 68 + 48 * Real.sqrt 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; nlinarith [hsq]
  rw [h4]
  nlinarith [hsq]

end Papers.arxiv_2604_20033
