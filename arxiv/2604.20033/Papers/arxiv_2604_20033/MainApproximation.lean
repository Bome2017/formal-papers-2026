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
public import Papers.arxiv_2604_20033.ConvexReduction
public import Papers.arxiv_2604_20033.Defs
public import Papers.arxiv_2604_20033.ExactSynthesis
public import Papers.arxiv_2604_20033.PauliAndRUS
public import TauCeti.Algebra.Quaternion.NormForm
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Norm Equation and Main U(2) Approximation Theorem over Clifford + CS

Formalizes Section 3.1 (the 3-step approximation algorithm, Step 2 norm equation, Lipschitz
quaternion order correspondence, and end-to-end `(p, ε)`-approximation existence) of Kliuchnikov,
Brachter, and da Silva, *Direct U(2) approximation via repeat-until-success circuits*
(`arXiv:2604.20033`, `main.tex` lines 468–578).

## Main definitions

* `intVecToLipschitz`: embedding of `ℤ⁴` into the Lipschitz quaternion order `ℍ[ℤ]`.
* `rusTargetIsometry`: the `4 × 2` Gaussian-dyadic isometry `[U₀ / (1+i)^N; U₁ / (1+i)^N]`
  (`main.tex` lines 494–506).
* `witnessNonCliffordSU2`: concrete non-Clifford target unitary `(3/5) I + (4/5) iX ∈ SU(2)`.

## Main results

* `exists_norm_equation_solution`: Step 2 four-squares norm equation always admits an integer
  solution (`main.tex` lines 554–560), proved via `Nat.sum_four_squares`.
* `rusTargetIsometry_isMatrixIsometry` and `rusTargetIsometry_eq_rusBlockIsometry`: the stacked
  matrix `[U₀ / (1+i)^N; U₁ / (1+i)^N]` is a `4 × 2` isometry with entries in `ℤ[i, 1/(1+i)]`
  and success probability `⟨u₀, u₀⟩ / 2^N` (`main.tex` lines 509–512, 570–571).
* `algorithm_produces_approxRUSCircuit` and `exists_cliffordCS_approxRUSCircuit`: end-to-end
  correctness and existence of a `(p, ε)`-approximation repeat-until-success circuit over
  Clifford + `CS` for every `U ∈ SU(2)`, `0 < ε < 2`, and `0 < p < 1`.
* `nonvacuity_cliffordCS_approxRUSCircuit`: concrete non-Clifford joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2604_20033

open Matrix Complex
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### Section 3.1.2: Four-squares norm equation and Lipschitz quaternions -/

/-- Integer Euclidean norm squared equals the sum of squared coordinates. -/
theorem inner_intVecToEuc_self (u : Fin 4 → ℤ) :
    ⟪intVecToEuc u, intVecToEuc u⟫_ℝ = ((∑ i : Fin 4, u i ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Pi.star_apply, star_trivial, intVecToEuc_apply]
  push_cast
  ring

/-- Embed `u = (u_I, u_X, u_Y, u_Z) ∈ ℤ⁴` into the Lipschitz quaternion order `ℍ[ℤ]` inside
`(-1, -1 / ℚ)` (`main.tex` line 560). -/
def intVecToLipschitz (u : Fin 4 → ℤ) : Quaternion ℤ :=
  ⟨u 0, u 3, u 2, u 1⟩

/-- The reduced norm of `intVecToLipschitz u` equals `u_I² + u_X² + u_Y² + u_Z²`. -/
theorem normSq_intVecToLipschitz (u : Fin 4 → ℤ) :
    Quaternion.normSq (intVecToLipschitz u) = ∑ i : Fin 4, u i ^ 2 := by
  rw [intVecToLipschitz, Quaternion.normSq_def', Fin.sum_univ_four]
  ring

/-- Compatibility with `TauCeti`'s quaternion norm quadratic form `QuaternionAlgebra.normForm`. -/
theorem normForm_intVecToLipschitz (u : Fin 4 → ℤ) :
    QuaternionAlgebra.normForm (-1) 0 (-1) (intVecToLipschitz u) = ∑ i : Fin 4, u i ^ 2 := by
  rw [← Quaternion.normSq_eq_normForm, normSq_intVecToLipschitz]

/-- Step 2 (Norm equation, `main.tex` lines 554–560): whenever `⟨u₀, u₀⟩ ≤ 2^N`, there exists an
integer vector `u₁ ∈ ℤ⁴` solving `u_{1,I}² + u_{1,X}² + u_{1,Y}² + u_{1,Z}² = 2^N - ⟨u₀, u₀⟩`. -/
theorem exists_norm_equation_solution {N : ℕ} {u₀ : Fin 4 → ℤ}
    (h : ∑ i : Fin 4, u₀ i ^ 2 ≤ (2 : ℤ) ^ N) :
    ∃ u₁ : Fin 4 → ℤ, ∑ i : Fin 4, u₁ i ^ 2 = (2 : ℤ) ^ N - ∑ i : Fin 4, u₀ i ^ 2 := by
  have hnn : 0 ≤ (2 : ℤ) ^ N - ∑ i : Fin 4, u₀ i ^ 2 := sub_nonneg.mpr h
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares ((2 : ℤ) ^ N - ∑ i : Fin 4, u₀ i ^ 2).toNat
  refine ⟨![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)], ?_⟩
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have hz : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2) =
      (((2 : ℤ) ^ N - ∑ i : Fin 4, u₀ i ^ 2).toNat : ℤ) := by
    exact_mod_cast habcd
  rw [Int.toNat_of_nonneg hnn] at hz
  exact hz

/-- Real Euclidean form of `exists_norm_equation_solution`. -/
theorem exists_norm_equation_solution_euc {N : ℕ} {u₀ : Fin 4 → ℤ}
    (h : ⟪intVecToEuc u₀, intVecToEuc u₀⟫_ℝ ≤ (2 : ℝ) ^ N) :
    ∃ u₁ : Fin 4 → ℤ,
      ⟪intVecToEuc u₁, intVecToEuc u₁⟫_ℝ = (2 : ℝ) ^ N - ⟪intVecToEuc u₀, intVecToEuc u₀⟫_ℝ := by
  rw [inner_intVecToEuc_self] at h
  have hz : ∑ i : Fin 4, u₀ i ^ 2 ≤ (2 : ℤ) ^ N := by exact_mod_cast h
  obtain ⟨u₁, hu₁⟩ := exists_norm_equation_solution hz
  refine ⟨u₁, ?_⟩
  rw [inner_intVecToEuc_self, inner_intVecToEuc_self, hu₁]
  push_cast
  rfl

/-! ### The `4 × 2` Gaussian-dyadic RUS isometry `V_{N, u₀, u₁}` -/

/-- The `4 × 2` matrix `[U₀ / (1+i)^N ; U₁ / (1+i)^N]` forming the first two columns of
`W_{N, u₀, u₁}` (`main.tex` lines 494–506). -/
noncomputable def rusTargetIsometry (N : ℕ) (u₀ u₁ : Fin 4 → ℤ) :
    Matrix ((Fin 1 → Fin 2) × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun ⟨j, r⟩ c ↦
    ((1 + Complex.I) ^ N)⁻¹ *
      (if j 0 = 0 then pauliVecToMatrix (intVecToEuc u₀) r c
       else pauliVecToMatrix (intVecToEuc u₁) r c)

/-- Entrywise formula for `rusTargetIsometry`. -/
theorem rusTargetIsometry_apply (N : ℕ) (u₀ u₁ : Fin 4 → ℤ) (j : Fin 1 → Fin 2) (r c : Fin 2) :
    rusTargetIsometry N u₀ u₁ (j, r) c =
      ((1 + Complex.I) ^ N)⁻¹ *
        (if j 0 = 0 then pauliVecToMatrix (intVecToEuc u₀) r c
         else pauliVecToMatrix (intVecToEuc u₁) r c) := by
  rfl

/-- Every entry of `pauliVecToMatrix (intVecToEuc u)` belongs to `gaussianDyadicSubring`. -/
theorem pauliVecToMatrix_int_mem_gaussianDyadic (u : Fin 4 → ℤ) (r c : Fin 2) :
    pauliVecToMatrix (intVecToEuc u) r c ∈ gaussianDyadicSubring := by
  rw [pauliVecToMatrix_eq_toComplexMatrix, Quaternion.toComplexMatrix_apply]
  have hi := I_mem_gaussianDyadicSubring
  have hz : ∀ n : ℤ, (n : ℂ) ∈ gaussianDyadicSubring := fun n ↦ intCast_mem _ n
  fin_cases r <;> fin_cases c <;>
    simp only [vecToQuat_re, vecToQuat_imI, vecToQuat_imJ, vecToQuat_imK, intVecToEuc_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Complex.ofReal_intCast]
  · exact add_mem (hz _) (mul_mem (hz _) hi)
  · exact add_mem (hz _) (mul_mem (hz _) hi)
  · exact add_mem (neg_mem (hz _)) (mul_mem (hz _) hi)
  · exact sub_mem (hz _) (mul_mem (hz _) hi)

/-- Every entry of `rusTargetIsometry N u₀ u₁` belongs to `ℤ[i, 1/(1+i)]`
(`main.tex` lines 570–571). -/
theorem rusTargetIsometry_entries_mem_gaussianDyadic (N : ℕ) (u₀ u₁ : Fin 4 → ℤ)
    (p : (Fin 1 → Fin 2) × Fin 2) (c : Fin 2) :
    rusTargetIsometry N u₀ u₁ p c ∈ gaussianDyadicSubring := by
  rcases p with ⟨j, r⟩
  rw [rusTargetIsometry_apply, ← inv_pow]
  refine mul_mem (pow_mem inv_one_add_I_mem_gaussianDyadicSubring N) ?_
  split_ifs
  · exact pauliVecToMatrix_int_mem_gaussianDyadic u₀ r c
  · exact pauliVecToMatrix_int_mem_gaussianDyadic u₁ r c

/-- `rusTargetIsometry N u₀ u₁` equals a `rusBlockIsometry α R` with `R 0 = U₀ / ‖u₀‖`,
`|α 0|² = ⟨u₀, u₀⟩ / 2^N`, and `∑ j, |α j|² = 1` (`main.tex` lines 509–512). -/
theorem rusTargetIsometry_eq_rusBlockIsometry {N : ℕ} {u₀ u₁ : Fin 4 → ℤ}
    (hu₀ : intVecToEuc u₀ ≠ 0)
    (hsum : ∑ i : Fin 4, u₀ i ^ 2 + ∑ i : Fin 4, u₁ i ^ 2 = (2 : ℤ) ^ N) :
    ∃ (α : (Fin 1 → Fin 2) → ℂ) (R : (Fin 1 → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ),
      rusTargetIsometry N u₀ u₁ = rusBlockIsometry α R ∧
        (R (ancZero 1)).1 =
          ((‖intVecToEuc u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix (intVecToEuc u₀) ∧
        ‖α (ancZero 1)‖ ^ 2 = ⟪intVecToEuc u₀, intVecToEuc u₀⟫_ℝ / (2 : ℝ) ^ N ∧
        ∑ j : Fin 1 → Fin 2, ‖α j‖ ^ 2 = 1 := by
  classical
  let R₀ : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨((‖intVecToEuc u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix (intVecToEuc u₀),
      Matrix.specialUnitaryGroup_le_unitaryGroup
        (rescaled_pauliVecToMatrix_mem_specialUnitaryGroup hu₀)⟩
  let R₁ : Matrix.unitaryGroup (Fin 2) ℂ :=
    if h1 : intVecToEuc u₁ = 0 then 1
    else ⟨((‖intVecToEuc u₁‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix (intVecToEuc u₁),
      Matrix.specialUnitaryGroup_le_unitaryGroup
        (rescaled_pauliVecToMatrix_mem_specialUnitaryGroup h1)⟩
  let α : (Fin 1 → Fin 2) → ℂ := fun j ↦
    if j 0 = 0 then (‖intVecToEuc u₀‖ : ℂ) / (1 + Complex.I) ^ N
    else (‖intVecToEuc u₁‖ : ℂ) / (1 + Complex.I) ^ N
  let R : (Fin 1 → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ := fun j ↦
    if j 0 = 0 then R₀ else R₁
  have hnorm0 : ‖α (ancZero 1)‖ ^ 2 = ⟪intVecToEuc u₀, intVecToEuc u₀⟫_ℝ / (2 : ℝ) ^ N := by
    simp only [α, ancZero_apply, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_pow, norm_one_add_I_pow_sq, real_inner_self_eq_norm_sq]
  have hnorm1 : ‖α (fun _ ↦ 1)‖ ^ 2 = ⟪intVecToEuc u₁, intVecToEuc u₁⟫_ℝ / (2 : ℝ) ^ N := by
    simp only [α, one_ne_zero, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_pow, norm_one_add_I_pow_sq, real_inner_self_eq_norm_sq]
  have hsum_α : ∑ j : Fin 1 → Fin 2, ‖α j‖ ^ 2 = 1 := by
    have heq : ∑ j : Fin 1 → Fin 2, ‖α j‖ ^ 2 =
        ‖α (ancZero 1)‖ ^ 2 + ‖α (fun _ ↦ 1)‖ ^ 2 := by
      have hcard := Fintype.sum_equiv oneQubitEquiv (fun j ↦ ‖α j‖ ^ 2)
        (fun b ↦ ‖α (fun _ ↦ b)‖ ^ 2) (fun j ↦ by
          have hj : j = fun _ ↦ oneQubitEquiv j := by
            funext i; fin_cases i; exact (oneQubitEquiv_apply j).symm
          conv_lhs => rw [hj])
      have h0 : (fun _ : Fin 1 ↦ (0 : Fin 2)) = ancZero 1 := by funext i; simp
      rw [hcard, Fin.sum_univ_two, h0]
    rw [heq, hnorm0, hnorm1, ← add_div, inner_intVecToEuc_self, inner_intVecToEuc_self]
    have hsumR : ((∑ i : Fin 4, u₀ i ^ 2 : ℤ) : ℝ) + ((∑ i : Fin 4, u₁ i ^ 2 : ℤ) : ℝ) =
        (2 : ℝ) ^ N := by
      exact_mod_cast hsum
    rw [hsumR, div_self (by positivity)]
  refine ⟨α, R, ?_, ?_, hnorm0, hsum_α⟩
  · ext ⟨j, r⟩ c
    rw [rusTargetIsometry_apply, rusBlockIsometry_apply]
    by_cases hj : j 0 = 0
    · simp only [α, R, R₀, hj, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
      have hne : (‖intVecToEuc u₀‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hu₀
      have hcancel : (‖intVecToEuc u₀‖ : ℂ) * ((‖intVecToEuc u₀‖⁻¹ : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_inv]
        exact mul_inv_cancel₀ hne
      calc ((1 + Complex.I) ^ N)⁻¹ * pauliVecToMatrix (intVecToEuc u₀) r c
          = ((1 + Complex.I) ^ N)⁻¹ * (1 * pauliVecToMatrix (intVecToEuc u₀) r c) := by ring
        _ = ((1 + Complex.I) ^ N)⁻¹ *
              (((‖intVecToEuc u₀‖ : ℂ) * ((‖intVecToEuc u₀‖⁻¹ : ℝ) : ℂ)) *
                pauliVecToMatrix (intVecToEuc u₀) r c) := by rw [hcancel]
        _ = (‖intVecToEuc u₀‖ : ℂ) * ((1 + Complex.I) ^ N)⁻¹ *
              (((‖intVecToEuc u₀‖⁻¹ : ℝ) : ℂ) * pauliVecToMatrix (intVecToEuc u₀) r c) := by ring
    · simp only [α, R, R₁, hj, ↓reduceIte, div_eq_mul_inv]
      by_cases h1 : intVecToEuc u₁ = 0
      · simp [h1]
      · simp only [h1, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul]
        have hne : (‖intVecToEuc u₁‖ : ℂ) ≠ 0 := by
          exact_mod_cast norm_ne_zero_iff.mpr h1
        have hcancel : (‖intVecToEuc u₁‖ : ℂ) * ((‖intVecToEuc u₁‖⁻¹ : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_inv]
          exact mul_inv_cancel₀ hne
        calc ((1 + Complex.I) ^ N)⁻¹ * pauliVecToMatrix (intVecToEuc u₁) r c
            = ((1 + Complex.I) ^ N)⁻¹ * (1 * pauliVecToMatrix (intVecToEuc u₁) r c) := by ring
          _ = ((1 + Complex.I) ^ N)⁻¹ *
                (((‖intVecToEuc u₁‖ : ℂ) * ((‖intVecToEuc u₁‖⁻¹ : ℝ) : ℂ)) *
                  pauliVecToMatrix (intVecToEuc u₁) r c) := by rw [hcancel]
          _ = (‖intVecToEuc u₁‖ : ℂ) * ((1 + Complex.I) ^ N)⁻¹ *
                (((‖intVecToEuc u₁‖⁻¹ : ℝ) : ℂ) * pauliVecToMatrix (intVecToEuc u₁) r c) := by
              ring
  · simp [R, R₀]

/-- `rusTargetIsometry N u₀ u₁` is a `4 × 2` isometry whenever `⟨u₀, u₀⟩ + ⟨u₁, u₁⟩ = 2^N`
(`main.tex` lines 570–571). -/
theorem rusTargetIsometry_isMatrixIsometry {N : ℕ} {u₀ u₁ : Fin 4 → ℤ}
    (hsum : ∑ i : Fin 4, u₀ i ^ 2 + ∑ i : Fin 4, u₁ i ^ 2 = (2 : ℤ) ^ N) :
    IsMatrixIsometry (rusTargetIsometry N u₀ u₁) := by
  by_cases hu₀ : intVecToEuc u₀ = 0
  · rw [isMatrixIsometry_iff]
    have h0z : ∑ i : Fin 4, u₀ i ^ 2 = 0 := by
      have h := inner_intVecToEuc_self u₀
      rw [hu₀, inner_zero_left] at h
      exact_mod_cast h.symm
    have h1z : ∑ i : Fin 4, u₁ i ^ 2 = (2 : ℤ) ^ N := by omega
    have hmul1 := pauliVecToMatrix_conjTranspose_mul (intVecToEuc u₁)
    rw [inner_intVecToEuc_self, h1z] at hmul1
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have heq := Fintype.sum_equiv oneQubitEquiv
      (fun j : Fin 1 → Fin 2 ↦ ∑ r : Fin 2,
        (rusTargetIsometry N u₀ u₁)ᴴ a (j, r) * rusTargetIsometry N u₀ u₁ (j, r) b)
      (fun k : Fin 2 ↦ ∑ r : Fin 2,
        (rusTargetIsometry N u₀ u₁)ᴴ a (fun _ ↦ k, r) *
          rusTargetIsometry N u₀ u₁ (fun _ ↦ k, r) b)
      (fun j ↦ by
        have hj : j = fun _ ↦ oneQubitEquiv j := by
          funext i; fin_cases i; exact (oneQubitEquiv_apply j).symm
        conv_lhs => rw [hj])
    rw [heq, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, rusTargetIsometry_apply, hu₀, map_zero,
      Matrix.zero_apply, ↓reduceIte, mul_zero, star_zero, Finset.sum_const_zero, zero_add,
      one_ne_zero]
    have hpull : ∑ r : Fin 2,
        star (((1 + Complex.I) ^ N)⁻¹ * pauliVecToMatrix (intVecToEuc u₁) r a) *
          (((1 + Complex.I) ^ N)⁻¹ * pauliVecToMatrix (intVecToEuc u₁) r b) =
        (star (((1 + Complex.I) ^ N)⁻¹) * ((1 + Complex.I) ^ N)⁻¹) *
          ((pauliVecToMatrix (intVecToEuc u₁))ᴴ * pauliVecToMatrix (intVecToEuc u₁)) a b := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, star_mul']
      ring
    rw [hpull, hmul1]
    have hinv : star (((1 + Complex.I) ^ N)⁻¹) * ((1 + Complex.I) ^ N)⁻¹ =
        (((2 : ℝ) ^ N : ℝ) : ℂ)⁻¹ := by
      rw [Complex.star_def, Complex.conj_mul', norm_inv, ← Complex.ofReal_pow, inv_pow,
        norm_one_add_I_pow_sq, Complex.ofReal_inv]
    rw [hinv, Matrix.smul_apply, smul_eq_mul, pauliI_eq, ← mul_assoc]
    have h2 : (((2 : ℝ) ^ N : ℝ) : ℂ)⁻¹ * ((((2 : ℤ) ^ N : ℤ) : ℝ) : ℂ) = 1 := by
      have hcast : ((((2 : ℤ) ^ N : ℤ) : ℝ) : ℂ) = (((2 : ℝ) ^ N : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
      have hne : (((2 : ℝ) ^ N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 : ℝ) ^ N ≠ 0)
      exact inv_mul_cancel₀ hne
    rw [h2, one_mul]
  · obtain ⟨α, R, hV, _, _, hα⟩ := rusTargetIsometry_eq_rusBlockIsometry hu₀ hsum
    rw [hV, rusBlockIsometry_isMatrixIsometry_iff]
    exact hα

/-! ### Main Algorithm Correctness and End-to-End Existence Theorem (Section 3.1) -/

/-- **Correctness of the 3-step approximation algorithm** (`main.tex` Section 3.1, lines 484–512):
given any `u₀ ∈ ℤ⁴` solving Problem 3.1 and `u₁ ∈ ℤ⁴` solving the norm equation
`⟨u₁, u₁⟩ = 2^N - ⟨u₀, u₀⟩`, exact synthesis produces a 2-qubit unitary `W ∈ cliffordCSGroup`
whose first two columns equal `[U₀ / (1+i)^N; U₁ / (1+i)^N]` and which is a
`(p, ε)`-approximation repeat-until-success circuit for `U`. -/
theorem algorithm_produces_approxRUSCircuit
    {N : ℕ} {p ε : ℝ} {U : Matrix.specialUnitaryGroup (Fin 2) ℂ}
    {u₀ u₁ : Fin 4 → ℤ}
    (hp1 : p < 1)
    (hsol : IsPointEnumSolution N p U ε u₀)
    (hnorm : ∑ i : Fin 4, u₁ i ^ 2 = (2 : ℤ) ^ N - ∑ i : Fin 4, u₀ i ^ 2) :
    ∃ W : Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ,
      HasRUSFirstTwoColumns (reindexUnitary ancOneMainEquiv W).1
        (rusTargetIsometry N u₀ u₁) ∧
      IsApproxRUSCircuit U p ε W := by
  rcases (isPointEnumSolution_iff N p U ε u₀).mp hsol with ⟨hlow, _, hdist⟩
  have hsum : ∑ i : Fin 4, u₀ i ^ 2 + ∑ i : Fin 4, u₁ i ^ 2 = (2 : ℤ) ^ N := by omega
  have hu₀_ne : intVecToEuc u₀ ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hlow
    have hpos : 0 < (1 - p) * (2 : ℝ) ^ N := mul_pos (by linarith) (by positivity)
    linarith
  obtain ⟨W, hW_mem, hW_cols⟩ := exact_synthesis_isometry_cliffordCS
    (rusTargetIsometry N u₀ u₁) (rusTargetIsometry_isMatrixIsometry hsum)
    (rusTargetIsometry_entries_mem_gaussianDyadic N u₀ u₁)
  obtain ⟨α, R, hV_eq, hR₀, hα₀, hα_sum⟩ := rusTargetIsometry_eq_rusBlockIsometry hu₀_ne hsum
  refine ⟨W, hW_cols, ?_⟩
  rw [isApproxRUSCircuit_iff]
  refine ⟨hW_mem, α, R, ?_, ?_, ?_⟩
  · rw [isRUSUnitary_iff]
    exact ⟨hα_sum, hV_eq ▸ hW_cols⟩
  · rw [hα₀, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
    exact hlow
  · rw [hR₀]
    have hsymm : matFrobNorm (U.1 -
        (((‖intVecToEuc u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix (intVecToEuc u₀))) =
        matFrobNorm ((((‖intVecToEuc u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix (intVecToEuc u₀)) -
          U.1) := by
      rw [matFrobNorm_eq_frobenius_norm, matFrobNorm_eq_frobenius_norm, ← neg_sub, norm_neg]
    rw [hsymm]
    exact hdist

/-- **Main Theorem (Section 3.1, Direct `U(2)` Approximation via Clifford + `CS` RUS Circuits)**:
for every target special unitary `U ∈ SU(2)`, accuracy `0 < ε < 2`, and failure-probability bound
`0 < p < 1`, there exist `N ≥ 2`, integer 4-vectors `u₀, u₁ ∈ ℤ⁴` solving Problem 3.1 and the
four-squares norm equation, and a 2-qubit Clifford + `CS` unitary `W ∈ cliffordCSGroup` that
implements a `(p, ε)`-approximation repeat-until-success circuit for `U`. -/
theorem exists_cliffordCS_approxRUSCircuit (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε) (hε2 : ε < 2) :
    ∃ N ≥ 2, ∃ (u₀ u₁ : Fin 4 → ℤ) (W : Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ),
      IsPointEnumSolution N p U ε u₀ ∧
      ∑ i : Fin 4, u₁ i ^ 2 = (2 : ℤ) ^ N - ∑ i : Fin 4, u₀ i ^ 2 ∧
      IsApproxRUSCircuit U p ε W := by
  obtain ⟨N, hN, u₀, hsol⟩ := exists_pointEnumSolution U hε0 hε2 hp0 hp1
  have hle : ∑ i : Fin 4, u₀ i ^ 2 ≤ (2 : ℤ) ^ N := by
    have h := ((isPointEnumSolution_iff N p U ε u₀).mp hsol).2.1
    rw [inner_intVecToEuc_self] at h
    exact_mod_cast h
  obtain ⟨u₁, hu₁⟩ := exists_norm_equation_solution hle
  obtain ⟨W, _, hW⟩ := algorithm_produces_approxRUSCircuit hp1 hsol hu₁
  exact ⟨N, hN, u₀, u₁, W, hsol, hu₁, hW⟩

/-! ### Non-degenerate concrete joint non-vacuity witness -/

/-- Non-Clifford special unitary `U = (3/5) I + (4/5) iX ∈ SU(2)`. -/
noncomputable def witnessNonCliffordSU2 : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  pauliVecEquivSU2 ⟨WithLp.toLp 2 ![(3 / 5 : ℝ), 4 / 5, 0, 0], by
    have hsq : ‖(WithLp.toLp 2 ![(3 / 5 : ℝ), 4 / 5, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
        1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_four]
      simp only [Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(3 / 5 : ℝ), 4 / 5, 0, 0] :
      EuclideanSpace ℝ (Fin 4))]⟩

/-- Concrete non-degenerate joint non-vacuity witness for `algorithm_produces_approxRUSCircuit`
and `IsApproxRUSCircuit`: with the non-Clifford target `U = (3/5) I + (4/5) iX ∈ SU(2)`,
`N = 5`, `p = 1/2`, `ε = 1/2`, `u₀ = (3, 4, 0, 0)` (exact match `U₀ / ‖u₀‖ = U`, success
probability `25/32 ≥ 1/2`), and `u₁ = (2, 1, 1, 1)` (`4 + 1 + 1 + 1 = 7 = 32 - 25`), there
exists a genuine Clifford + `CS` `(1/2, 1/2)`-approximation RUS circuit `W`. -/
theorem nonvacuity_cliffordCS_approxRUSCircuit :
    let u₀ : Fin 4 → ℤ := ![3, 4, 0, 0]
    let u₁ : Fin 4 → ℤ := ![2, 1, 1, 1]
    IsPointEnumSolution 5 (1 / 2) witnessNonCliffordSU2 (1 / 2) u₀ ∧
      ∑ i : Fin 4, u₁ i ^ 2 = (2 : ℤ) ^ 5 - ∑ i : Fin 4, u₀ i ^ 2 ∧
      ∃ W : Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ,
        IsApproxRUSCircuit witnessNonCliffordSU2 (1 / 2) (1 / 2) W := by
  intro u₀ u₁
  have hsum0 : ∑ i : Fin 4, u₀ i ^ 2 = 25 := by
    rw [Fin.sum_univ_four]; simp [u₀]
  have hsum1 : ∑ i : Fin 4, u₁ i ^ 2 = (2 : ℤ) ^ 5 - ∑ i : Fin 4, u₀ i ^ 2 := by
    rw [hsum0, Fin.sum_univ_four]; simp [u₁]
  have hnorm0 : ‖intVecToEuc u₀‖ = 5 := by
    have hsq : ‖intVecToEuc u₀‖ ^ 2 = 25 := by
      rw [← real_inner_self_eq_norm_sq, inner_intVecToEuc_self, hsum0]; norm_num
    nlinarith [norm_nonneg (intVecToEuc u₀)]
  have hmatch : ((‖intVecToEuc u₀‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix (intVecToEuc u₀) =
      witnessNonCliffordSU2.1 := by
    rw [witnessNonCliffordSU2, coe_pauliVecEquivSU2_apply, hnorm0]
    have hvec : (5⁻¹ : ℝ) • intVecToEuc u₀ =
        WithLp.toLp 2 ![(3 / 5 : ℝ), 4 / 5, 0, 0] := by
      ext i
      fin_cases i <;> simp [u₀] <;> norm_num
    change ((5⁻¹ : ℝ) : ℂ) • pauliVecToMatrix (intVecToEuc u₀) =
      pauliVecToMatrix (WithLp.toLp 2 ![(3 / 5 : ℝ), 4 / 5, 0, 0])
    rw [← hvec, map_smul]
    ext i j
    simp [Complex.real_smul]
  have hsol : IsPointEnumSolution 5 (1 / 2) witnessNonCliffordSU2 (1 / 2) u₀ := by
    rw [isPointEnumSolution_iff, inner_intVecToEuc_self, hsum0, hmatch, sub_self,
      matFrobNorm_eq_frobenius_norm, norm_zero]
    norm_num
  obtain ⟨W, _, hW⟩ :=
    algorithm_produces_approxRUSCircuit (by norm_num : (1 / 2 : ℝ) < 1) hsol hsum1
  exact ⟨hsol, hsum1, W, hW⟩

end Papers.arxiv_2604_20033
