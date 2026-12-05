module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gholamreza Rahimlou, Vahid Sadri,
   "Generalized norm retrieval and generalized phase retrieval in Hilbert spaces",
   arXiv:2606.12593, https://arxiv.org/abs/2606.12593. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12593.EuclideanStability
import Mathlib.Analysis.Complex.Basic

/-!
# Worked Examples and Errata Counterexamples for g-Norm and g-Phase Retrieval

Formalizes Examples 2.1–2.4 of Rahimlou–Sadri (`arXiv:2606.12593`) on `EuclideanSpace ℝ (Fin 2)`
and `EuclideanSpace ℝ (Fin 3)`, together with explicit counterexamples on genuine Euclidean
carriers verifying each source erratum documented in `README.md#formalization-notes`.

## Main declarations

- `example1Family`, `example1_isGFrameWithBounds`, `example1_isGPhaseRetrieval`,
  `example1_isGNormRetrieval`: Example 2.1 (`ℝ² → ℂ` with 3 functionals; g-frame with bounds
  `1, 3`, g-phase retrieval, and g-norm retrieval).
- `example2Family`, `example2_isGFrameWithBounds`, `example2_isGNormRetrieval`,
  `example2_not_isGPhaseRetrieval`: Example 2.2 (`ℝ³ → ℝ³` with 4 operators; g-frame with
  bounds `1, 4`, g-norm retrieval, and fails g-phase retrieval at `(1, -1, -2)` and `(1, -1, 2)`).
- `example3Family`, `example3_isGFrameWithBounds`, `example3_not_isGPhaseRetrieval`,
  `example3_isGNormRetrieval`: Example 2.3 (`ℝ³ → ℝ³` with 2 operators; g-frame with bounds
  `1, 2`, fails g-phase retrieval, and performs g-norm retrieval since `Λ₁` is an isometry).
- `example4Family`, `example4_isTightGFrameWithBound`, `example4_isGNormRetrieval`,
  `example4_not_isGPhaseRetrieval`: Example 2.4 (`ℝ² → ℝ²` with 2 operators; `2`-tight
  g-frame and g-norm retrieval, fails g-phase retrieval).
- `counterexampleTh5Family`, `counterexample_th5_complex`: genuine `ℝ² → ℂ` counterexample
  to Theorem `\label{th5}` over `ℬ(ℝ², ℂ)`.
- `counterexampleTh6Family`, `counterexample_th6_complex`,
  `counterexample_stability_complex`: genuine `ℝ² → ℂ` counterexamples to Theorem `\label{th6}`
  `(3)` and Theorem 2.7 over `ℬ(ℝ², ℂ)`.
- `stdBasisFamily`, `counterexample_stability_real`: genuine `ℝ² → ℝ` counterexample showing
  that full g-norm retrieval stability fails under arbitrarily small perturbations on `ℝ²`.

## Source correspondence

From `g-retrieval-new.tex` (`arXiv:2606.12593`):

- Section 2, Example 2.1 (lines 124–140): `example1Family`, `example1_isGFrameWithBounds`,
  `example1_isGPhaseRetrieval`, `example1_isGNormRetrieval`.
- Section 2, Example 2.2 (lines 141–151): `example2Family`, `example2_isGFrameWithBounds`,
  `example2_isGNormRetrieval`, `example2_not_isGPhaseRetrieval`.
- Section 2, Example 2.3 (lines 152–159): `example3Family`, `example3_isGFrameWithBounds`,
  `example3_not_isGPhaseRetrieval`, `example3_isGNormRetrieval`.
- Section 2, Example 2.4 (lines 160–167): `example4Family`, `example4_isTightGFrameWithBound`,
  `example4_isGNormRetrieval`, `example4_not_isGPhaseRetrieval`.
- Section 2, Theorems `\label{th5}`, and 2.7 (lines 239–332):
  `counterexample_th5_complex`, `counterexample_th6_complex`,
  `counterexample_stability_complex`, and `counterexample_stability_real`.

## Formalization Notes

- Example 2.2 (lines 141–151) claims `{Λ₁, Λ₂, Λ₃, Λ₄}` performs g-phase retrieval;
  `example2_not_isGPhaseRetrieval` disproves this at `x = (1, -1, -2)` and `y = (1, -1, 2)`,
  while `example2_isGNormRetrieval` confirms g-norm retrieval.
- Example 2.3 (lines 152–159) claims `{Λ₁, Λ₂}` is neither g-norm retrieval nor g-phase
  retrieval; `example3_isGNormRetrieval` proves it is g-norm retrieval while
  `example3_not_isGPhaseRetrieval` confirms it is not g-phase retrieval.
- Theorems `\label{th5}`, and 2.7 (lines 239–332) fail over `ℬ(ℝ^n, ℂ)` (and
  Theorem 2.7 also fails over `ℬ(ℝ^n, ℝ)` for `n ≥ 2`), disproved in
  `counterexample_th5_complex`, `counterexample_th6_complex`,
  `counterexample_stability_complex`, and `counterexample_stability_real`.
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal Complex

namespace Papers.arxiv_2606_12593

section Helpers

private noncomputable def r2ToC (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ((a * x 0 + b * x 1 : ℝ) : ℂ)
      map_add' := fun x y ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply, Complex.ofReal_add]
        push_cast
        ring
      map_smul' := fun c x ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Complex.real_smul]
        push_cast
        ring }

private lemma r2ToC_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    r2ToC a b x = ((a * x 0 + b * x 1 : ℝ) : ℂ) := rfl

private noncomputable def r2ToCComplex (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ⟨a * x 0, b * x 1⟩
      map_add' := fun x y ↦ by
        apply Complex.ext <;> simp <;> ring
      map_smul' := fun c x ↦ by
        apply Complex.ext <;> simp <;> ring }

private lemma r2ToCComplex_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    r2ToCComplex a b x = ⟨a * x 0, b * x 1⟩ := rfl

private lemma norm_sq_r2ToCComplex (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖r2ToCComplex a b x‖ ^ 2 = (a * x 0) ^ 2 + (b * x 1) ^ 2 := by
  rw [r2ToCComplex_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
  ring

private lemma adjoint_r2ToCComplex (a b : ℝ) (z : ℂ) :
    (r2ToCComplex a b).adjoint z = !₂[a * z.re, b * z.im] := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left (A := r2ToCComplex a b), r2ToCComplex_apply,
    Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp
  ring

private noncomputable def r2ToR (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ a * x 0 + b * x 1
      map_add' := fun x y ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply]
        ring
      map_smul' := fun c x ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

private lemma r2ToR_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    r2ToR a b x = a * x 0 + b * x 1 := rfl

private noncomputable def r2ToR2 (f₀ f₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[f₀ x, f₁ x]
      map_add' := fun x y ↦ by
        ext j
        fin_cases j <;> simp
      map_smul' := fun c x ↦ by
        ext j
        fin_cases j <;> simp }

private lemma r2ToR2_apply_zero (f₀ f₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : r2ToR2 f₀ f₁ x 0 = f₀ x := rfl

private lemma r2ToR2_apply_one (f₀ f₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : r2ToR2 f₀ f₁ x 1 = f₁ x := rfl

private noncomputable def r3ToR (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ a * x 0 + b * x 1 + c * x 2
      map_add' := fun x y ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply]
        ring
      map_smul' := fun r x ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

private lemma r3ToR_apply (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    r3ToR a b c x = a * x 0 + b * x 1 + c * x 2 := rfl

private noncomputable def r3ToR3 (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[f₀ x, f₁ x, f₂ x]
      map_add' := fun x y ↦ by
        ext j
        fin_cases j <;> simp
      map_smul' := fun r x ↦ by
        ext j
        fin_cases j <;> simp }

private lemma r3ToR3_apply_zero (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : r3ToR3 f₀ f₁ f₂ x 0 = f₀ x := rfl

private lemma r3ToR3_apply_one (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : r3ToR3 f₀ f₁ f₂ x 1 = f₁ x := rfl

private lemma r3ToR3_apply_two (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : r3ToR3 f₀ f₁ f₂ x 2 = f₂ x := rfl

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma fin2_eq_pos_of_coords {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = (1 : ℝ) • y := by
  ext j
  fin_cases j <;> simp [h0, h1]

private lemma fin2_eq_neg_of_coords {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = -y 0) (h1 : x 1 = -y 1) :
    x = (-1 : ℝ) • y := by
  ext j
  fin_cases j <;> simp [h0, h1]

end Helpers

section Examples

/-- Three-functional family `Λ₁ x = x₁`, `Λ₂ x = x₂`, `Λ₃ x = x₁ + x₂` as `ℝ`-linear maps
`ℝ² → ℂ`. -/
noncomputable def example1Family : Fin 3 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ
  | 0 => r2ToC 1 0
  | 1 => r2ToC 0 1
  | 2 => r2ToC 1 1

/-- `example1Family` is a g-frame for `ℝ²` with bounds `1` and `3`. -/
theorem example1_isGFrameWithBounds : IsGFrameWithBounds example1Family 1 3 := by
  refine isGFrameWithBounds_iff.mpr ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  refine ⟨Summable.of_finite, ?_, ?_⟩
  · rw [tsum_fintype, Fin.sum_univ_three, norm_sq_fin2]
    simp only [example1Family, r2ToC_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0 + x 1)]
  · rw [tsum_fintype, Fin.sum_univ_three, norm_sq_fin2]
    simp only [example1Family, r2ToC_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0 - x 1)]

/-- `example1Family` performs g-phase retrieval (with scalar `c = ±1`). -/
theorem example1_isGPhaseRetrieval : IsGPhaseRetrieval example1Family := by
  rw [isGPhaseRetrieval_iff]
  intro x y hxy
  have h0 : |x 0| = |y 0| := by simpa [example1Family, r2ToC_apply] using hxy 0
  have h1 : |x 1| = |y 1| := by simpa [example1Family, r2ToC_apply] using hxy 1
  have h2 : |x 0 + x 1| = |y 0 + y 1| := by
    simpa [example1Family, r2ToC_apply, ← Complex.ofReal_add] using hxy 2
  have h0sq : x 0 ^ 2 = y 0 ^ 2 := (sq_eq_sq_iff_abs_eq_abs _ _).mpr h0
  have h1sq : x 1 ^ 2 = y 1 ^ 2 := (sq_eq_sq_iff_abs_eq_abs _ _).mpr h1
  have h2sq : (x 0 + x 1) ^ 2 = (y 0 + y 1) ^ 2 := (sq_eq_sq_iff_abs_eq_abs _ _).mpr h2
  have hprod : x 0 * x 1 = y 0 * y 1 := by linarith
  rcases abs_eq_abs.mp h0 with hx0 | hx0 <;> rcases abs_eq_abs.mp h1 with hx1 | hx1
  · exact ⟨1, norm_one, fin2_eq_pos_of_coords hx0 hx1⟩
  · have hmul0 : y 0 * y 1 = 0 := by rw [hx0, hx1] at hprod; linarith
    rcases mul_eq_zero.mp hmul0 with hy0 | hy1
    · exact ⟨-1, by norm_num, fin2_eq_neg_of_coords (by linarith) hx1⟩
    · exact ⟨1, norm_one, fin2_eq_pos_of_coords hx0 (by linarith)⟩
  · have hmul0 : y 0 * y 1 = 0 := by rw [hx0, hx1] at hprod; linarith
    rcases mul_eq_zero.mp hmul0 with hy0 | hy1
    · exact ⟨1, norm_one, fin2_eq_pos_of_coords (by linarith) hx1⟩
    · exact ⟨-1, by norm_num, fin2_eq_neg_of_coords hx0 (by linarith)⟩
  · exact ⟨-1, by norm_num, fin2_eq_neg_of_coords hx0 hx1⟩

/-- `example1Family` performs g-norm retrieval. -/
theorem example1_isGNormRetrieval : IsGNormRetrieval example1Family :=
  example1_isGPhaseRetrieval.isGNormRetrieval

/-- Four-operator family `Λ₁ x = (x₁, 0, 0)`, `Λ₂ x = (0, x₂, 0)`, `Λ₃ x = (0, 0, x₃)`,
`Λ₄ x = (0, 0, x₁ + x₂ + x₃)` on `ℝ³`. -/
noncomputable def example2Family : Fin 4 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)
  | 0 => r3ToR3 (r3ToR 1 0 0) (r3ToR 0 0 0) (r3ToR 0 0 0)
  | 1 => r3ToR3 (r3ToR 0 0 0) (r3ToR 0 1 0) (r3ToR 0 0 0)
  | 2 => r3ToR3 (r3ToR 0 0 0) (r3ToR 0 0 0) (r3ToR 0 0 1)
  | 3 => r3ToR3 (r3ToR 0 0 0) (r3ToR 0 0 0) (r3ToR 1 1 1)

/-- `example2Family` is a g-frame for `ℝ³` with bounds `1` and `4`. -/
theorem example2_isGFrameWithBounds : IsGFrameWithBounds example2Family 1 4 := by
  refine isGFrameWithBounds_iff.mpr ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  refine ⟨Summable.of_finite, ?_, ?_⟩
  · rw [tsum_fintype, Fin.sum_univ_four]
    simp only [example2Family, norm_sq_fin3, r3ToR3_apply_zero, r3ToR3_apply_one,
      r3ToR3_apply_two, r3ToR_apply]
    nlinarith [sq_nonneg (x 0 + x 1 + x 2)]
  · rw [tsum_fintype, Fin.sum_univ_four]
    simp only [example2Family, norm_sq_fin3, r3ToR3_apply_zero, r3ToR3_apply_one,
      r3ToR3_apply_two, r3ToR_apply]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]

/-- `example2Family` performs g-norm retrieval (`|xᵢ| = |yᵢ|` for `i = 1, 2, 3`). -/
theorem example2_isGNormRetrieval : IsGNormRetrieval example2Family := by
  rw [isGNormRetrieval_iff]
  intro x y hxy
  have h0sq : x 0 ^ 2 = y 0 ^ 2 := by
    have h0 := congr_arg (fun r : ℝ ↦ r ^ 2) (hxy 0)
    simp only [example2Family, norm_sq_fin3, r3ToR3_apply_zero, r3ToR3_apply_one,
      r3ToR3_apply_two, r3ToR_apply] at h0
    linarith
  have h1sq : x 1 ^ 2 = y 1 ^ 2 := by
    have h1 := congr_arg (fun r : ℝ ↦ r ^ 2) (hxy 1)
    simp only [example2Family, norm_sq_fin3, r3ToR3_apply_zero, r3ToR3_apply_one,
      r3ToR3_apply_two, r3ToR_apply] at h1
    linarith
  have h2sq : x 2 ^ 2 = y 2 ^ 2 := by
    have h2 := congr_arg (fun r : ℝ ↦ r ^ 2) (hxy 2)
    simp only [example2Family, norm_sq_fin3, r3ToR3_apply_zero, r3ToR3_apply_one,
      r3ToR3_apply_two, r3ToR_apply] at h2
    linarith
  have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_fin3 x, norm_sq_fin3 y]
    linarith
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- `example2Family` does not perform g-phase retrieval, as witnessed by `x = (1, -1, -2)` and
`y = (1, -1, 2)`. -/
theorem example2_not_isGPhaseRetrieval : ¬ IsGPhaseRetrieval example2Family := by
  rw [isGPhaseRetrieval_iff]
  push Not
  refine ⟨!₂[1, -1, -2], !₂[1, -1, 2], fun i ↦ ?_, fun c _ hceq ↦ ?_⟩
  · have hsq : ‖example2Family i !₂[1, -1, -2]‖ ^ 2 = ‖example2Family i !₂[1, -1, 2]‖ ^ 2 := by
      fin_cases i <;>
        simp [example2Family, norm_sq_fin3, r3ToR3_apply_zero, r3ToR3_apply_one,
          r3ToR3_apply_two, r3ToR_apply]
    nlinarith [norm_nonneg (example2Family i !₂[1, -1, -2]),
      norm_nonneg (example2Family i !₂[1, -1, 2])]
  · have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hceq
    have hc2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hceq
    simp at hc0 hc2
    linarith

/-- Two-operator family `Λ₁(x₁, x₂, x₃) = (x₃, x₁, x₂)` (cyclic shift `e₁ ↦ e₂ ↦ e₃ ↦ e₁`) and
`Λ₂(x₁, x₂, x₃) = (x₁, 0, x₂)` (`e₁ ↦ e₁, e₂ ↦ e₃, e₃ ↦ 0`) on `ℝ³`. -/
noncomputable def example3Family : Fin 2 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)
  | 0 => r3ToR3 (r3ToR 0 0 1) (r3ToR 1 0 0) (r3ToR 0 1 0)
  | 1 => r3ToR3 (r3ToR 1 0 0) (r3ToR 0 0 0) (r3ToR 0 1 0)

/-- `example3Family` is a g-frame for `ℝ³` with bounds `1` and `2`. -/
theorem example3_isGFrameWithBounds : IsGFrameWithBounds example3Family 1 2 := by
  refine isGFrameWithBounds_iff.mpr ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
  refine ⟨Summable.of_finite, ?_, ?_⟩
  · rw [tsum_fintype, Fin.sum_univ_two]
    simp only [example3Family, norm_sq_fin3, r3ToR3_apply_zero, r3ToR3_apply_one,
      r3ToR3_apply_two, r3ToR_apply]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · rw [tsum_fintype, Fin.sum_univ_two]
    simp only [example3Family, norm_sq_fin3, r3ToR3_apply_zero, r3ToR3_apply_one,
      r3ToR3_apply_two, r3ToR_apply]
    nlinarith [sq_nonneg (x 2)]

/-- `example3Family` does not perform g-phase retrieval (witnessed by `e₁, e₂`). -/
theorem example3_not_isGPhaseRetrieval : ¬ IsGPhaseRetrieval example3Family := by
  rw [isGPhaseRetrieval_iff]
  push Not
  refine ⟨!₂[1, 0, 0], !₂[0, 1, 0], fun i ↦ ?_, fun c _ hceq ↦ ?_⟩
  · have hsq : ‖example3Family i !₂[1, 0, 0]‖ ^ 2 = ‖example3Family i !₂[0, 1, 0]‖ ^ 2 := by
      fin_cases i <;>
        simp [example3Family, norm_sq_fin3, r3ToR3_apply_zero, r3ToR3_apply_one,
          r3ToR3_apply_two, r3ToR_apply]
    nlinarith [norm_nonneg (example3Family i !₂[1, 0, 0]),
      norm_nonneg (example3Family i !₂[0, 1, 0])]
  · have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hceq
    simp at hcoord

/-- `example3Family` performs g-norm retrieval because `Λ₁` is an isometry (`‖Λ₁ x‖ = ‖x‖`). -/
theorem example3_isGNormRetrieval : IsGNormRetrieval example3Family := by
  rw [isGNormRetrieval_iff]
  intro x y hxy
  have h0 : ‖example3Family 0 x‖ = ‖example3Family 0 y‖ := hxy 0
  have hnorm0 : ∀ z : EuclideanSpace ℝ (Fin 3), ‖example3Family 0 z‖ ^ 2 = ‖z‖ ^ 2 := by
    intro z
    simp only [example3Family, norm_sq_fin3, r3ToR3_apply_zero, r3ToR3_apply_one,
      r3ToR3_apply_two, r3ToR_apply]
    ring
  have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    calc ‖x‖ ^ 2 = ‖example3Family 0 x‖ ^ 2 := (hnorm0 x).symm
      _ = ‖example3Family 0 y‖ ^ 2 := by rw [h0]
      _ = ‖y‖ ^ 2 := hnorm0 y
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- Two-operator family `Λ₁(x₁, x₂) = (x₁, x₂)` and `Λ₂(x₁, x₂) = (x₂, -x₁)` on `ℝ²`. -/
noncomputable def example4Family : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)
  | 0 => r2ToR2 (r2ToR 1 0) (r2ToR 0 1)
  | 1 => r2ToR2 (r2ToR 0 1) (r2ToR (-1) 0)

/-- `example4Family` is a `2`-tight g-frame for `ℝ²`. -/
theorem example4_isTightGFrameWithBound : IsTightGFrameWithBound example4Family 2 := by
  refine isTightGFrameWithBound_iff.mpr
    (isGFrameWithBounds_iff.mpr ⟨by norm_num, le_rfl, fun x ↦ ?_⟩)
  refine ⟨Summable.of_finite, ?_, ?_⟩
  · rw [tsum_fintype, Fin.sum_univ_two]
    simp only [example4Family, norm_sq_fin2, r2ToR2_apply_zero, r2ToR2_apply_one, r2ToR_apply]
    linarith
  · rw [tsum_fintype, Fin.sum_univ_two]
    simp only [example4Family, norm_sq_fin2, r2ToR2_apply_zero, r2ToR2_apply_one, r2ToR_apply]
    linarith

/-- `example4Family` performs g-norm retrieval. -/
theorem example4_isGNormRetrieval : IsGNormRetrieval example4Family :=
  IsTightGFrameWithBound.isGNormRetrieval example4_isTightGFrameWithBound

/-- `example4Family` does not perform g-phase retrieval (witnessed by `e₁, e₂`). -/
theorem example4_not_isGPhaseRetrieval : ¬ IsGPhaseRetrieval example4Family := by
  rw [isGPhaseRetrieval_iff]
  push Not
  refine ⟨!₂[1, 0], !₂[0, 1], fun i ↦ ?_, fun c _ hceq ↦ ?_⟩
  · have hsq : ‖example4Family i !₂[1, 0]‖ ^ 2 = ‖example4Family i !₂[0, 1]‖ ^ 2 := by
      fin_cases i <;>
        simp [example4Family, norm_sq_fin2, r2ToR2_apply_zero, r2ToR2_apply_one, r2ToR_apply]
    nlinarith [norm_nonneg (example4Family i !₂[1, 0]),
      norm_nonneg (example4Family i !₂[0, 1])]
  · have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hceq
    simp at hcoord

end Examples

section ErrataCounterexamples

/-- Singleton complex-valued operator family `Λ₀(x₁, x₂) = x₁ + 2 i x₂ ∈ ℂ` on `ℝ²`. -/
noncomputable def counterexampleTh5Family : Unit → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  fun _ ↦ r2ToCComplex 1 2

/-- `counterexampleTh5Family` satisfies the surjective-adjoint and orthogonal-complement
separation hypotheses over `ℬ(ℝ², ℂ)`, yet fails g-norm retrieval (`‖Λ₀(2, 0)‖ = 2 = ‖Λ₀(0, 1)‖`,
while `‖(2, 0)‖ = 2 ≠ 1 = ‖(0, 1)‖`). -/
theorem counterexample_th5_complex :
    Function.Surjective (counterexampleTh5Family ()).adjoint ∧
      (∀ I₁ I₂ : Set Unit, I₁ ∪ I₂ = Set.univ →
        (Submodule.span ℝ (⋃ i ∈ I₁, Set.range (counterexampleTh5Family i).adjoint))ᗮ ⟂
          (Submodule.span ℝ (⋃ i ∈ I₂, Set.range (counterexampleTh5Family i).adjoint))ᗮ) ∧
      ¬ IsGNormRetrieval counterexampleTh5Family := by
  have hsurj : Function.Surjective (counterexampleTh5Family ()).adjoint := by
    intro w
    refine ⟨⟨w 0, w 1 / 2⟩, ?_⟩
    simp only [counterexampleTh5Family, adjoint_r2ToCComplex]
    ext j
    fin_cases j <;> simp
    ring
  refine ⟨hsurj, fun I₁ I₂ hcov ↦ ?_, ?_⟩
  · rw [Submodule.isOrtho_iff_inner_eq]
    intro x hx y hy
    have hunit : () ∈ I₁ ∪ I₂ := by rw [hcov]; exact Set.mem_univ ()
    rcases hunit with h1 | h2
    · have hx0 : counterexampleTh5Family () x = 0 :=
        (mem_orthogonal_span_iUnion_range_adjoint_iff counterexampleTh5Family I₁ x).mp hx () h1
      have hinj : Function.Injective (counterexampleTh5Family ()) :=
        injective_of_surjective_adjoint hsurj
      have hxzero : x = 0 := hinj (hx0.trans (map_zero _).symm)
      simp [hxzero]
    · have hy0 : counterexampleTh5Family () y = 0 :=
        (mem_orthogonal_span_iUnion_range_adjoint_iff counterexampleTh5Family I₂ y).mp hy () h2
      have hinj : Function.Injective (counterexampleTh5Family ()) :=
        injective_of_surjective_adjoint hsurj
      have hyzero : y = 0 := hinj (hy0.trans (map_zero _).symm)
      simp [hyzero]
  · rw [isGNormRetrieval_iff]
    push Not
    refine ⟨!₂[2, 0], !₂[0, 1], fun _ ↦ ?_, ?_⟩
    · have hsq : ‖counterexampleTh5Family () !₂[2, 0]‖ ^ 2 =
          ‖counterexampleTh5Family () !₂[0, 1]‖ ^ 2 := by
        simp only [counterexampleTh5Family, norm_sq_r2ToCComplex, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      nlinarith [norm_nonneg (counterexampleTh5Family () !₂[2, 0]),
        norm_nonneg (counterexampleTh5Family () !₂[0, 1])]
    · intro hnorm
      have hsq : ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
        rw [hnorm]
      simp only [norm_sq_fin2, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
      linarith

/-- Singleton complex-valued isometric operator family `Λ₀(x₁, x₂) = x₁ + i x₂ ∈ ℂ` on `ℝ²`. -/
noncomputable def counterexampleTh6Family : Unit → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  fun _ ↦ r2ToCComplex 1 1

/-- `counterexampleTh6Family` performs g-norm retrieval and has surjective adjoint, yet the
quadratic residual vanishes for `ε = 1 / 2` and `h = 1 ∈ ℂ \ {0}` at `x = (0, 1)` and
`y = (√3 / 2, 1 / 2)` where `‖x‖ ^ 2 * ‖y‖ ^ 2 = 1`. -/
theorem counterexample_th6_complex :
    IsGNormRetrieval counterexampleTh6Family ∧
      Function.Surjective (counterexampleTh6Family ()).adjoint ∧
      ∃ (ε : ℝ) (h : ℂ), ε ≠ 0 ∧ h ≠ 0 ∧
        ∀ C₀ > 0, ∃ x y : EuclideanSpace ℝ (Fin 2),
          |⟪x, y⟫_ℝ - ε * ‖x‖ * ‖y‖| ^ 2 +
            (1 / ‖h‖ ^ 4) *
              ∑ i : Unit, |⟪(counterexampleTh6Family i).adjoint h, x⟫_ℝ| ^ 2 *
                |⟪(counterexampleTh6Family i).adjoint h, y⟫_ℝ| ^ 2 <
            C₀ * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hret : IsGNormRetrieval counterexampleTh6Family := by
    rw [isGNormRetrieval_iff]
    intro x y hxy
    have h0 := congr_arg (fun r : ℝ ↦ r ^ 2) (hxy ())
    simp only [counterexampleTh6Family, norm_sq_r2ToCComplex, one_mul] at h0
    have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_fin2, norm_sq_fin2]
      exact h0
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hsurj : Function.Surjective (counterexampleTh6Family ()).adjoint := by
    intro w
    refine ⟨⟨w 0, w 1⟩, ?_⟩
    simp only [counterexampleTh6Family, adjoint_r2ToCComplex]
    ext j
    fin_cases j <;> simp
  refine ⟨hret, hsurj, 1 / 2, 1, by norm_num, one_ne_zero, fun C₀ hC₀ ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt 3 / 2, 1 / 2]
  have hnx : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      simp only [x, norm_sq_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    nlinarith [norm_nonneg x]
  have hny : ‖y‖ = 1 := by
    have hsq : ‖y‖ ^ 2 = 1 := by
      simp only [y, norm_sq_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [norm_nonneg y]
  have hinner : ⟪x, y⟫_ℝ = 1 / 2 := by
    simp only [x, y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    ring
  have hadj_x : ⟪(counterexampleTh6Family ()).adjoint 1, x⟫_ℝ = 0 := by
    simp only [counterexampleTh6Family, adjoint_r2ToCComplex, x, Complex.one_re, Complex.one_im,
      mul_one, mul_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    ring
  refine ⟨x, y, ?_⟩
  simp only [Fintype.univ_punit, Finset.sum_singleton, hadj_x, hinner, hnx, hny, abs_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero, add_zero,
    mul_one, sub_self, one_pow]
  linarith

/-- `counterexampleTh6Family` is g-norm retrievable, `1`-tight g-Bessel, finite-indexed, and has
surjective adjoint over `ℬ(ℝ², ℂ)`, yet for every `lam > 0`, `Θ₀(x₁, x₂) = (1 + lam / 2) x₁ + i x₂`
satisfies `‖Λ₀ - Θ₀‖ < lam` and fails g-norm retrieval. -/
theorem counterexample_stability_complex :
    IsGNormRetrieval counterexampleTh6Family ∧
      IsGBesselWithBound counterexampleTh6Family 1 ∧
      Function.Surjective (counterexampleTh6Family ()).adjoint ∧
      ∀ lam > 0, ∃ Θ : Unit → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ,
        ‖counterexampleTh6Family () - Θ ()‖ < lam ∧ ¬ IsGNormRetrieval Θ := by
  refine ⟨counterexample_th6_complex.1, ?_, counterexample_th6_complex.2.1, fun lam hlam ↦ ?_⟩
  · refine isGBesselWithBound_iff.mpr ⟨zero_le_one, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, Fintype.univ_punit, Finset.sum_singleton, norm_sq_fin2]
    simp only [counterexampleTh6Family, norm_sq_r2ToCComplex, one_mul]
    linarith
  · let Θ : Unit → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := fun _ ↦ r2ToCComplex (1 + lam / 2) 1
    refine ⟨Θ, ?_, ?_⟩
    · have hop : ‖counterexampleTh6Family () - Θ ()‖ ≤ lam / 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        have hdiff : (counterexampleTh6Family () - Θ ()) x = ⟨-(lam / 2) * x 0, 0⟩ := by
          simp only [sub_apply, counterexampleTh6Family, Θ, r2ToCComplex_apply]
          apply Complex.ext <;> simp
          ring
        have hsq : ‖(counterexampleTh6Family () - Θ ()) x‖ ^ 2 ≤ (lam / 2 * ‖x‖) ^ 2 := by
          rw [hdiff, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk, mul_pow, norm_sq_fin2 x]
          nlinarith [sq_nonneg (lam / 2), sq_nonneg (x 1)]
        nlinarith [norm_nonneg ((counterexampleTh6Family () - Θ ()) x),
          mul_nonneg (by positivity : (0 : ℝ) ≤ lam / 2) (norm_nonneg x)]
      linarith
    · rw [isGNormRetrieval_iff]
      push Not
      refine ⟨!₂[1, 0], !₂[0, 1 + lam / 2], fun _ ↦ ?_, ?_⟩
      · have hsq : ‖Θ () !₂[1, 0]‖ ^ 2 = ‖Θ () !₂[0, 1 + lam / 2]‖ ^ 2 := by
          simp only [Θ, norm_sq_r2ToCComplex, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        nlinarith [norm_nonneg (Θ () !₂[1, 0]), norm_nonneg (Θ () !₂[0, 1 + lam / 2])]
      · intro hnorm
        have hsq : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
            ‖(!₂[0, 1 + lam / 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
          rw [hnorm]
        simp only [norm_sq_fin2, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
        nlinarith

/-- Standard coordinate functionals `Λ₀(x₁, x₂) = x₁`, `Λ₁(x₁, x₂) = x₂` on `ℝ²`. -/
noncomputable def stdBasisFamily : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ
  | 0 => r2ToR 1 0
  | 1 => r2ToR 0 1

/-- Even over `ℬ(ℝ², ℝ)`, the Parseval g-frame `stdBasisFamily` performs g-norm retrieval, yet for
every `lam > 0`, perturbing `Λ₁` to `Θ₁(x₁, x₂) = (lam / 2) x₁ + x₂` yields `‖Λᵢ - Θᵢ‖ < lam`
while `Θ` fails g-norm retrieval at `x = (1, 0)` and `y = (1, -lam)`. -/
theorem counterexample_stability_real :
    IsParsevalGFrame stdBasisFamily ∧
      IsGNormRetrieval stdBasisFamily ∧
      ∀ lam > 0, ∃ Θ : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
        (∀ i : Fin 2, ‖stdBasisFamily i - Θ i‖ < lam) ∧ ¬ IsGNormRetrieval Θ := by
  have hpars : IsParsevalGFrame stdBasisFamily := by
    refine isParsevalGFrame_iff.mpr
      (isGFrameWithBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩)
    · rw [tsum_fintype, Fin.sum_univ_two, norm_sq_fin2]
      simp only [stdBasisFamily, r2ToR_apply, Real.norm_eq_abs, sq_abs]
      linarith
    · rw [tsum_fintype, Fin.sum_univ_two, norm_sq_fin2]
      simp only [stdBasisFamily, r2ToR_apply, Real.norm_eq_abs, sq_abs]
      linarith
  refine ⟨hpars, IsTightGFrameWithBound.isGNormRetrieval hpars.isTightGFrameWithBound,
    fun lam hlam ↦ ?_⟩
  let Θ : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ
    | 0 => r2ToR 1 0
    | 1 => r2ToR (lam / 2) 1
  refine ⟨Θ, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · have h0 : stdBasisFamily 0 - Θ 0 = 0 := by
        ext x
        simp [stdBasisFamily, Θ]
      simp [h0, hlam]
    · have hop : ‖stdBasisFamily 1 - Θ 1‖ ≤ lam / 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        have hdiff : (stdBasisFamily 1 - Θ 1) x = -(lam / 2) * x 0 := by
          simp only [sub_apply, stdBasisFamily, Θ, r2ToR_apply]
          ring
        have hsq : ‖(stdBasisFamily 1 - Θ 1) x‖ ^ 2 ≤ (lam / 2 * ‖x‖) ^ 2 := by
          rw [hdiff, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, norm_sq_fin2 x]
          nlinarith [sq_nonneg (lam / 2), sq_nonneg (x 1)]
        nlinarith [norm_nonneg ((stdBasisFamily 1 - Θ 1) x),
          mul_nonneg (by positivity : (0 : ℝ) ≤ lam / 2) (norm_nonneg x)]
      simpa using hop.trans_lt (half_lt_self hlam)
  · rw [isGNormRetrieval_iff]
    push Not
    refine ⟨!₂[1, 0], !₂[1, -lam], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simp [Θ, r2ToR_apply]
      · simp only [Θ, r2ToR_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs]
        have hneg : lam / 2 * 1 + 1 * -lam = -(lam / 2 * 1 + 1 * 0) := by ring
        rw [hneg, abs_neg]
    · intro hnorm
      have hsq : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          ‖(!₂[1, -lam] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
        rw [hnorm]
      simp only [norm_sq_fin2, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
      nlinarith

end ErrataCounterexamples

end Papers.arxiv_2606_12593
