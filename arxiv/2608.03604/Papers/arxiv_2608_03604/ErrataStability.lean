module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dooley, Camden Kilton, Brynley
   Needham, Graham Walther, Todd R. Young, "Population Structures with Positive Feedback and
   Asymmetric Division", arXiv:2608.03604 (v1), https://arxiv.org/abs/2608.03604v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03604.Mode12Stability
public import Papers.arxiv_2608_03604.Mode23Stability

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Formalization Notes: Stability Counterexamples and Non-Vacuity Witnesses

This module formalizes concrete counterexamples, universal refutations, and standing-hypothesis
non-vacuity witnesses for Theorem 3.4 and Theorem 4.4 of *Population Structures with Positive
Feedback and Asymmetric Division* (`arXiv:2608.03604v1`), proved under standard Lean axioms:

1. **Theorem 3.4 (Section 3.3)**:
   Under the paper's standing definition of positive feedback (`IsPositiveFeedback`, requiring only
   $\rho(0) = 0$ and monotone nondecreasing), the zero feedback $\rho \equiv 0$ satisfies
   `IsPositiveFeedback` with $\alpha_{1:2} = 1$, admits ODE-solving mode $1:2$ PCSs following
   $\mathbf{r_1 s_1 r_2 s_2 1}$ (`thm34_counterexample_zero_feedback`), yet fails both linear
   Jacobian asymptotic stability and nonlinear discrete asymptotic stability for every parameter set
   `P : RegionParams` (`thm34_unrepaired_nonlinear_refuted`, `thm34_unrepaired_refuted`). Adding
   $0 < \rho(1/3)$ repairs the claim, realized concretely at $\rho(x) = \frac{9}{5} x$
   (`thm34_repaired_nonvacuous`).
2. **Theorem 4.4 (Section 4.3)**:
   Similarly, $\rho \equiv 0$ satisfies `IsPositiveFeedback` with $\alpha_{2:3} = 1$, admits
   ODE-solving mode $2:3$ PCSs following $\mathbf{r_1 s_1 r_2 s_2 1}$
   (`thm44_counterexample_zero_feedback`), yet fails both linear Jacobian asymptotic stability and
   nonlinear discrete asymptotic stability for every `P : RegionParams`
   (`thm44_unrepaired_nonlinear_refuted`, `thm44_unrepaired_refuted`). Adding $0 < \rho(1/5)$
   repairs the claim, realized concretely at $\rho(x) = 3 x$ (`thm44_repaired_nonvacuous`).

## Source correspondence

- `Asymmetric_Positive_Feedback.tex`:
  - Section 2.1 positive feedback definition (line 547): `IsPositiveFeedback`.
  - Section 3.3, Theorem 3.4 (lines 1643–1645): `thm34_counterexample_zero_feedback`,
    `thm34_unrepaired_nonlinear_refuted`, `thm34_unrepaired_refuted`, `thm34_repaired_nonvacuous`.
  - Section 4.3, Theorem 4.4 (lines 1938–1940): `thm44_counterexample_zero_feedback`,
    `thm44_unrepaired_nonlinear_refuted`, `thm44_unrepaired_refuted`, `thm44_repaired_nonvacuous`.
-/

public section

namespace Papers.arxiv_2608_03604

open Polynomial
open scoped Polynomial Matrix

/-! ### Shared Helpers for Unit-Circle Eigenvalues and Local Identity Instability -/

private lemma exists_root_charpoly {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃ z : ℂ, aeval z A.charpoly = 0 := by
  let pℂ : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
  have hdeg : pℂ.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hne : pℂ.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root pℂ hne
  refine ⟨z, ?_⟩
  rwa [Polynomial.aeval_def, ← Polynomial.eval_map]

private lemma not_isDiscreteLocallyAsymptoticallyStable_of_eq_on_box {d : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {xstar : Fin d → ℝ}
    (hfix : ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin d → ℝ, (∀ k : Fin d, |x k - xstar k| < δ) → f x = x) :
    ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable f xstar := by
  intro hstab
  rcases hfix with ⟨δ, hδ_pos, hδ_fix⟩
  rcases (Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_dist.mp hstab).2 with
    ⟨r, hr_pos, hattr⟩
  let η : ℝ := min (r / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr_pos) (half_pos hδ_pos)
  have hη_lt_r : η < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hη_lt_δ : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  let i₀ : Fin d := ⟨0, hd⟩
  let x : Fin d → ℝ := Function.update xstar i₀ (xstar i₀ + η)
  have hx_coord : ∀ k : Fin d, |x k - xstar k| < min r δ := fun k ↦ by
    by_cases hk : k = i₀
    · subst hk
      simpa [x, abs_of_pos hη_pos] using lt_min hη_lt_r hη_lt_δ
    · simp only [x, Function.update_of_ne hk, sub_self, abs_zero]
      exact lt_min hr_pos hδ_pos
  have hx_dist : dist x xstar < r := by
    rw [dist_pi_lt_iff hr_pos]
    intro k
    simpa [Real.dist_eq] using (hx_coord k).trans_le (min_le_left _ _)
  have hx_fix : f x = x := hδ_fix x fun k ↦ (hx_coord k).trans_le (min_le_right _ _)
  have hiter : (fun n : ℕ ↦ dist (f^[n] x) xstar) = fun _ : ℕ ↦ dist x xstar := by
    funext n
    rw [Function.iterate_fixed hx_fix]
  have htend := hattr x hx_dist
  rw [hiter, tendsto_const_nhds_iff] at htend
  have heq : x = xstar := dist_eq_zero.mp htend
  have heval : x i₀ = xstar i₀ := congrFun heq i₀
  simp only [x, Function.update_self, add_eq_left] at heval
  exact hη_pos.ne' heval

/-! ### Mode 1:2 Zero-Feedback Instability Helpers -/

private lemma not_isJacobianAsymptoticallyStable_jacobian12Fixed_one :
    ¬ IsJacobianAsymptoticallyStable (jacobian12Fixed 1) := by
  intro hstab
  have hz : aeval (1 : ℂ) (jacobian12Fixed 1).charpoly = 0 := by
    rw [charpoly_jacobian12Fixed]
    simp
  have hlt := hstab 1 hz
  norm_num at hlt

private lemma not_isJacobianAsymptoticallyStable_jacobian12Switching_one :
    ¬ IsJacobianAsymptoticallyStable (jacobian12Switching 1) := by
  intro hstab
  obtain ⟨z, hz⟩ := exists_root_charpoly (by decide : 0 < 2) (jacobian12Switching 1)
  have hnorm : ‖z‖ = 1 := by
    simpa using norm_root_jacobian12Switching (α := 1) zero_lt_one hz
  have hlt := hstab z hz
  linarith

private lemma not_isJacobianAsymptoticallyStable_jacobian12Fixed_sq_one :
    ¬ IsJacobianAsymptoticallyStable ((jacobian12Fixed 1) ^ 2) := by
  intro hstab
  have hz : aeval (1 : ℂ) ((jacobian12Fixed 1) ^ 2).charpoly = 0 := by
    rw [charpoly_jacobian12Fixed_sq]
    simp
  have hlt := hstab 1 hz
  norm_num at hlt

private lemma not_isJacobianAsymptoticallyStable_jacobian12Switching_cube_one :
    ¬ IsJacobianAsymptoticallyStable ((jacobian12Switching 1) ^ 3) := by
  intro hstab
  have hz : aeval (1 : ℂ) ((jacobian12Switching 1) ^ 3).charpoly = 0 := by
    rw [charpoly_jacobian12Switching_cube]
    simp
  have hlt := hstab 1 hz
  norm_num at hlt

private lemma poincareMap12Fixed_eq_self_on_box (P : RegionParams)
    (hp : IsMode12EventOrderParams P 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 2 → ℝ,
      (∀ k : Fin 2, |x k - pairVec 0 (gFormula12 P 1) k| < δ) →
      poincareMap12Fixed P 1 (gFormula12 P 1) x = x := by
  refine ⟨pertRadius12 P 1, pertRadius12_pos P le_rfl hp, fun x hx ↦ ?_⟩
  have hx₀ : |x 0| < pertRadius12 P 1 := by simpa [pairVec_zero] using hx 0
  have hx₁ : |x 1 - gFormula12 P 1| < pertRadius12 P 1 := by simpa [pairVec_one] using hx 1
  have hmap := (partialReturnMap12Fixed_mapsTo_box P le_rfl hp hx₀ hx₁).2.2
  rw [hmap]
  norm_num

private lemma poincareMap12Switching_eq_self_on_box (P : RegionParams)
    (hp : IsMode12EventOrderParams P 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 2 → ℝ,
      (∀ k : Fin 2, |x k - pairVec 0 (gFormula12 P 1) k| < δ) →
      poincareMap12Switching P 1 (gFormula12 P 1) x = x := by
  refine ⟨pertRadius12 P 1 / 2, half_pos (pertRadius12_pos P le_rfl hp), fun x hx ↦ ?_⟩
  have hx₀ : |x 0| < pertRadius12 P 1 / 2 := by simpa [pairVec_zero] using hx 0
  have hx₁ : |x 1 - gFormula12 P 1| < pertRadius12 P 1 / 2 := by simpa [pairVec_one] using hx 1
  have hmap := (partialReturnMap12Switching_iter_in_box P le_rfl hp hx₀ hx₁).2.2.1
  rw [hmap]
  norm_num

/-! ### Mode 2:3 Zero-Feedback Instability Helpers -/

private lemma jacobian23Fixed_one_pow_six :
    (jacobian23Fixed 1) ^ 6 = 1 := by
  ext i j
  rw [show (6 : ℕ) = 2 + 2 + 2 by decide, pow_add, pow_add, pow_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [jacobian23Fixed_def]

private lemma jacobian23Switching_one_pow_five :
    (jacobian23Switching 1) ^ 5 = 1 := by
  ext i j
  rw [show (5 : ℕ) = 2 + 2 + 1 by decide, pow_add, pow_add, pow_two, pow_one]
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [jacobian23Switching_def]

private lemma not_isJacobianAsymptoticallyStable_jacobian23Fixed_one :
    ¬ IsJacobianAsymptoticallyStable (jacobian23Fixed 1) := by
  intro hstab
  have hz : aeval (1 : ℂ) (jacobian23Fixed 1).charpoly = 0 := by
    rw [charpoly_jacobian23Fixed_factor one_ne_zero]
    simp
  have hlt := hstab 1 hz
  norm_num at hlt

private lemma not_isJacobianAsymptoticallyStable_jacobian23Switching_one :
    ¬ IsJacobianAsymptoticallyStable (jacobian23Switching 1) := by
  intro hstab
  obtain ⟨z, hz⟩ := exists_root_charpoly (by decide : 0 < 4) (jacobian23Switching 1)
  have hz_poly : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    rw [charpoly_jacobian23Switching one_ne_zero] at hz
    simpa using hz
  have hz5 : z ^ 5 = 1 := by
    have hmul : (z - 1) * (z ^ 4 + z ^ 3 + z ^ 2 + z + 1) = 0 := by rw [hz_poly, mul_zero]
    linear_combination hmul
  have hnorm5 : ‖z‖ ^ 5 = 1 := by
    rw [← norm_pow, hz5, norm_one]
  have hnorm : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by norm_num)).mp hnorm5
  have hlt := hstab z hz
  linarith

private lemma not_isJacobianAsymptoticallyStable_jacobian23Fixed_pow_six_one :
    ¬ IsJacobianAsymptoticallyStable ((jacobian23Fixed 1) ^ 6) := by
  intro hstab
  have hz : aeval (1 : ℂ) (((jacobian23Fixed 1) ^ 6).charpoly) = 0 := by
    rw [jacobian23Fixed_one_pow_six, Matrix.charpoly_one]
    simp
  have hlt := hstab 1 hz
  norm_num at hlt

private lemma not_isJacobianAsymptoticallyStable_jacobian23Switching_pow_five_one :
    ¬ IsJacobianAsymptoticallyStable ((jacobian23Switching 1) ^ 5) := by
  intro hstab
  have hz : aeval (1 : ℂ) (((jacobian23Switching 1) ^ 5).charpoly) = 0 := by
    rw [jacobian23Switching_one_pow_five, Matrix.charpoly_one]
    simp
  have hlt := hstab 1 hz
  norm_num at hlt

private lemma jacobian23Fixed_one_mulVec (v : Fin 4 → ℝ) :
    jacobian23Fixed 1 *ᵥ v = ![v 2 - v 3, v 0 - v 3, v 1 - v 3, -v 3] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacobian23Fixed_def] <;> ring

private lemma jacobian23Switching_one_mulVec (v : Fin 4 → ℝ) :
    jacobian23Switching 1 *ᵥ v = ![v 3 - v 2, v 0 - v 2, v 1 - v 2, -v 2] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacobian23Switching_def] <;> ring

private lemma jacobian23Fixed_one_pow_bound (k : ℕ) (hk : k ≤ 5) {v : Fin 4 → ℝ} {δ : ℝ}
    (hv : ∀ m : Fin 4, |v m| < δ / 4) :
    ∀ m : Fin 4, |(((jacobian23Fixed 1) ^ k) *ᵥ v) m| < δ := by
  have hδ : 0 < δ := by
    have := abs_nonneg (v 0)
    linarith [hv 0]
  have h1 : jacobian23Fixed 1 *ᵥ v = ![v 2 - v 3, v 0 - v 3, v 1 - v 3, -v 3] :=
    jacobian23Fixed_one_mulVec v
  have h2 : (jacobian23Fixed 1) ^ 2 *ᵥ v = ![v 1, v 2, v 0, v 3] := by
    rw [pow_two, ← Matrix.mulVec_mulVec, h1, jacobian23Fixed_one_mulVec]
    ext i; fin_cases i <;> simp
  have h3 : (jacobian23Fixed 1) ^ 3 *ᵥ v = ![v 0 - v 3, v 1 - v 3, v 2 - v 3, -v 3] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, h2, jacobian23Fixed_one_mulVec]
    ext i; fin_cases i <;> simp
  have h4 : (jacobian23Fixed 1) ^ 4 *ᵥ v = ![v 2, v 0, v 1, v 3] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, h3, jacobian23Fixed_one_mulVec]
    ext i; fin_cases i <;> simp
  have h5 : (jacobian23Fixed 1) ^ 5 *ᵥ v = ![v 1 - v 3, v 2 - v 3, v 0 - v 3, -v 3] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, h4, jacobian23Fixed_one_mulVec]
    ext i; fin_cases i <;> simp
  interval_cases k
  · intro m; simpa using (hv m).trans (by linarith)
  · intro m; rw [pow_one, h1]; fin_cases m <;> dsimp
    · exact (abs_sub _ _).trans_lt (by linarith [hv 2, hv 3])
    · exact (abs_sub _ _).trans_lt (by linarith [hv 0, hv 3])
    · exact (abs_sub _ _).trans_lt (by linarith [hv 1, hv 3])
    · rw [abs_neg]; exact (hv 3).trans (by linarith)
  · intro m; rw [h2]; fin_cases m <;> simpa using (hv _).trans (by linarith)
  · intro m; rw [h3]; fin_cases m <;> dsimp
    · exact (abs_sub _ _).trans_lt (by linarith [hv 0, hv 3])
    · exact (abs_sub _ _).trans_lt (by linarith [hv 1, hv 3])
    · exact (abs_sub _ _).trans_lt (by linarith [hv 2, hv 3])
    · rw [abs_neg]; exact (hv 3).trans (by linarith)
  · intro m; rw [h4]; fin_cases m <;> simpa using (hv _).trans (by linarith)
  · intro m; rw [h5]; fin_cases m <;> dsimp
    · exact (abs_sub _ _).trans_lt (by linarith [hv 1, hv 3])
    · exact (abs_sub _ _).trans_lt (by linarith [hv 2, hv 3])
    · exact (abs_sub _ _).trans_lt (by linarith [hv 0, hv 3])
    · rw [abs_neg]; exact (hv 3).trans (by linarith)

private lemma jacobian23Switching_one_pow_bound (k : ℕ) (hk : k ≤ 4) {v : Fin 4 → ℝ} {δ : ℝ}
    (hv : ∀ m : Fin 4, |v m| < δ / 4) :
    ∀ m : Fin 4, |(((jacobian23Switching 1) ^ k) *ᵥ v) m| < δ := by
  have hδ : 0 < δ := by
    have := abs_nonneg (v 0)
    linarith [hv 0]
  have h1 : jacobian23Switching 1 *ᵥ v = ![v 3 - v 2, v 0 - v 2, v 1 - v 2, -v 2] :=
    jacobian23Switching_one_mulVec v
  have h2 : (jacobian23Switching 1) ^ 2 *ᵥ v = ![-v 1, v 3 - v 1, v 0 - v 1, v 2 - v 1] := by
    rw [pow_two, ← Matrix.mulVec_mulVec, h1, jacobian23Switching_one_mulVec]
    ext i; fin_cases i <;> simp; ring
  have h3 : (jacobian23Switching 1) ^ 3 *ᵥ v = ![v 2 - v 0, -v 0, v 3 - v 0, v 1 - v 0] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, h2, jacobian23Switching_one_mulVec]
    ext i; fin_cases i <;> simp; ring
  have h4 : (jacobian23Switching 1) ^ 4 *ᵥ v = ![v 1 - v 3, v 2 - v 3, -v 3, v 0 - v 3] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, h3, jacobian23Switching_one_mulVec]
    ext i; fin_cases i <;> simp; ring
  interval_cases k
  · intro m; simpa using (hv m).trans (by linarith)
  · intro m; rw [pow_one, h1]; fin_cases m <;> dsimp
    · exact (abs_sub _ _).trans_lt (by linarith [hv 3, hv 2])
    · exact (abs_sub _ _).trans_lt (by linarith [hv 0, hv 2])
    · exact (abs_sub _ _).trans_lt (by linarith [hv 1, hv 2])
    · rw [abs_neg]; exact (hv 2).trans (by linarith)
  · intro m; rw [h2]; fin_cases m <;> dsimp
    · rw [abs_neg]; exact (hv 1).trans (by linarith)
    · exact (abs_sub _ _).trans_lt (by linarith [hv 3, hv 1])
    · exact (abs_sub _ _).trans_lt (by linarith [hv 0, hv 1])
    · exact (abs_sub _ _).trans_lt (by linarith [hv 2, hv 1])
  · intro m; rw [h3]; fin_cases m <;> dsimp
    · exact (abs_sub _ _).trans_lt (by linarith [hv 2, hv 0])
    · rw [abs_neg]; exact (hv 0).trans (by linarith)
    · exact (abs_sub _ _).trans_lt (by linarith [hv 3, hv 0])
    · exact (abs_sub _ _).trans_lt (by linarith [hv 1, hv 0])
  · intro m; rw [h4]; fin_cases m <;> dsimp
    · exact (abs_sub _ _).trans_lt (by linarith [hv 1, hv 3])
    · exact (abs_sub _ _).trans_lt (by linarith [hv 2, hv 3])
    · rw [abs_neg]; exact (hv 3).trans (by linarith)
    · exact (abs_sub _ _).trans_lt (by linarith [hv 0, hv 3])

private lemma poincareMap23Fixed_eq_self_on_box (P : RegionParams)
    (hOrd : IsMode23OrderParams P 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ u : Fin 4 → ℝ,
      (∀ k : Fin 4, |u k - mode23FixedPoint P 1 k| < δ₀) →
      poincareMap23Fixed P 1 u = u := by
  obtain ⟨δ, hδ_pos, hball⟩ := exists_pos_ball_subset_isPerturbed23Domain hOrd
  have hfixStar : partialReturnMap23Fixed P 1 (mode23FixedPoint P 1) = mode23FixedPoint P 1 :=
    (mode23FixedPoint_is_fixed one_ne_zero (by norm_num) hOrd).1
  have haffStar : mode23FixedPoint P 1 =
      jacobian23Fixed 1 *ᵥ mode23FixedPoint P 1 + returnOffset23 P 1 :=
    hfixStar.symm.trans (partialReturnMap23Fixed_eq_affine one_ne_zero
      (mode23FixedPoint_mem_isPerturbed23Domain hOrd))
  refine ⟨δ / 4, by positivity, fun u hu ↦ ?_⟩
  set v : Fin 4 → ℝ := u - mode23FixedPoint P 1
  have hv : ∀ m : Fin 4, |v m| < δ / 4 := hu
  have hiter : ∀ k ≤ 6,
      (partialReturnMap23Fixed P 1)^[k] u =
        mode23FixedPoint P 1 + (jacobian23Fixed 1) ^ k *ᵥ v := by
    intro k hk
    induction k with
    | zero =>
      simp [v]
    | succ k ih =>
      have hk5 : k ≤ 5 := by omega
      have ihk := ih (by omega)
      have hdom : IsPerturbed23Domain P 1 ((partialReturnMap23Fixed P 1)^[k] u) := by
        apply hball
        intro m
        rw [ihk]
        simpa using jacobian23Fixed_one_pow_bound k hk5 hv m
      rw [Function.iterate_succ_apply', partialReturnMap23Fixed_eq_affine one_ne_zero hdom, ihk]
      calc jacobian23Fixed 1 *ᵥ (mode23FixedPoint P 1 + (jacobian23Fixed 1) ^ k *ᵥ v) +
            returnOffset23 P 1
          = (jacobian23Fixed 1 *ᵥ mode23FixedPoint P 1 + returnOffset23 P 1) +
              jacobian23Fixed 1 *ᵥ ((jacobian23Fixed 1) ^ k *ᵥ v) := by
            rw [Matrix.mulVec_add]; abel
        _ = mode23FixedPoint P 1 + ((jacobian23Fixed 1) ^ (k + 1)) *ᵥ v := by
            rw [← haffStar, pow_succ', Matrix.mulVec_mulVec]
  rw [poincareMap23Fixed_def, hiter 6 le_rfl, jacobian23Fixed_one_pow_six, Matrix.one_mulVec]
  simp [v]

private lemma poincareMap23Switching_eq_self_on_box (P : RegionParams)
    (hOrd : IsMode23OrderParams P 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ u : Fin 4 → ℝ,
      (∀ k : Fin 4, |u k - mode23FixedPoint P 1 k| < δ₀) →
      poincareMap23Switching P 1 u = u := by
  obtain ⟨δ, hδ_pos, hball⟩ := exists_pos_ball_subset_isPerturbed23Domain hOrd
  have hfixStar :
      partialReturnMap23Switching P 1 (mode23FixedPoint P 1) = mode23FixedPoint P 1 :=
    (mode23FixedPoint_is_fixed one_ne_zero (by norm_num) hOrd).2.1
  have haffStar : mode23FixedPoint P 1 =
      jacobian23Switching 1 *ᵥ mode23FixedPoint P 1 + returnOffset23 P 1 :=
    hfixStar.symm.trans (partialReturnMap23Switching_eq_affine one_ne_zero
      (mode23FixedPoint_mem_isPerturbed23Domain hOrd))
  refine ⟨δ / 4, by positivity, fun u hu ↦ ?_⟩
  set v : Fin 4 → ℝ := u - mode23FixedPoint P 1
  have hv : ∀ m : Fin 4, |v m| < δ / 4 := hu
  have hiter : ∀ k ≤ 5,
      (partialReturnMap23Switching P 1)^[k] u =
        mode23FixedPoint P 1 + (jacobian23Switching 1) ^ k *ᵥ v := by
    intro k hk
    induction k with
    | zero =>
      simp [v]
    | succ k ih =>
      have hk4 : k ≤ 4 := by omega
      have ihk := ih (by omega)
      have hdom : IsPerturbed23Domain P 1 ((partialReturnMap23Switching P 1)^[k] u) := by
        apply hball
        intro m
        rw [ihk]
        simpa using jacobian23Switching_one_pow_bound k hk4 hv m
      rw [Function.iterate_succ_apply', partialReturnMap23Switching_eq_affine one_ne_zero hdom,
        ihk]
      calc jacobian23Switching 1 *ᵥ (mode23FixedPoint P 1 + (jacobian23Switching 1) ^ k *ᵥ v) +
            returnOffset23 P 1
          = (jacobian23Switching 1 *ᵥ mode23FixedPoint P 1 + returnOffset23 P 1) +
              jacobian23Switching 1 *ᵥ ((jacobian23Switching 1) ^ k *ᵥ v) := by
            rw [Matrix.mulVec_add]; abel
        _ = mode23FixedPoint P 1 + ((jacobian23Switching 1) ^ (k + 1)) *ᵥ v := by
            rw [← haffStar, pow_succ', Matrix.mulVec_mulVec]
  rw [poincareMap23Switching_def, hiter 5 le_rfl, jacobian23Switching_one_pow_five,
    Matrix.one_mulVec]
  simp [v]

/-! ### Part 1: Counterexample, Refutation, and Non-Vacuity for Theorem 3.4 -/

/-- Counterexample to the un-repaired Theorem 3.4 (`Asymmetric_Positive_Feedback.tex:1643-1645`):
under the paper's standing `IsPositiveFeedback` definition, $\rho \equiv 0$ satisfies
`IsPositiveFeedback` with $\alpha_{1:2} = 1$, admits ODE-solving mode $1:2$ PCSs following
$\mathbf{r_1 s_1 r_2 s_2 1}$ (`witnessMode12Params`), yet fails linear and nonlinear asymptotic
stability for every `P : RegionParams`. -/
theorem thm34_counterexample_zero_feedback :
    let ρ : ℝ → ℝ := fun _ : ℝ ↦ 0
    IsPositiveFeedback ρ ∧ ¬ IsStrictPositiveFeedback ρ ∧ alpha12 ρ = 1 ∧
    (∃ P : RegionParams,
      IsMode12EventOrderParams P (alpha12 ρ) ∧
      IsModePCS P ρ 1 2 (gFormula12 P (alpha12 ρ))
        (pcsTraj12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ))) ∧
      FollowsEventOrder P (fun t ↦ (pcsCycle12 P (alpha12 ρ) (gFormula12 P (alpha12 ρ)) t).daughter)
        canonicalEventOrder
        [pcsTime₁ P (gFormula12 P (alpha12 ρ)), pcsTime₂ P,
          pcsTime₃ P (alpha12 ρ) (gFormula12 P (alpha12 ρ)), pcsTime₄ P,
          gFormula12 P (alpha12 ρ)]) ∧
    (∀ P : RegionParams,
      ¬ IsJacobianAsymptoticallyStable (jacobian12Fixed (alpha12 ρ)) ∧
      ¬ IsJacobianAsymptoticallyStable (jacobian12Switching (alpha12 ρ)) ∧
      ¬ IsJacobianAsymptoticallyStable ((jacobian12Fixed (alpha12 ρ)) ^ 2) ∧
      ¬ IsJacobianAsymptoticallyStable ((jacobian12Switching (alpha12 ρ)) ^ 3) ∧
      (IsMode12EventOrderParams P (alpha12 ρ) →
        let g := gFormula12 P (alpha12 ρ)
        g = 1 / 2 ∧
        ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (poincareMap12Fixed P (alpha12 ρ) g) (pairVec 0 g) ∧
        ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (poincareMap12Switching P (alpha12 ρ) g) (pairVec 0 g) ∧
        ¬ Dynamics.IsDiscreteAttractingPt
          (poincareMap12Fixed P (alpha12 ρ) g) (pairVec 0 g) ∧
        ¬ Dynamics.IsDiscreteAttractingPt
          (poincareMap12Switching P (alpha12 ρ) g) (pairVec 0 g))) := by
  intro ρ
  have hρ : IsPositiveFeedback ρ := isPositiveFeedback_zero
  have hnstrict : ¬ IsStrictPositiveFeedback ρ := fun hs ↦ by
    have hlt := hs.pos_of_pos zero_lt_one
    dsimp [ρ] at hlt
    linarith
  have hα : alpha12 ρ = 1 := by
    rw [alpha12_def]
    dsimp [ρ]
    norm_num
  refine ⟨hρ, hnstrict, hα, ?_, fun P ↦ ?_⟩
  · let P : RegionParams := witnessMode12Params hρ
    have hp : IsMode12EventOrderParams P (alpha12 ρ) :=
      isMode12EventOrderParams_witnessMode12Params hρ
    have hfe := pcsCycle12_followsEventOrder P (alpha12_pos hρ) hp
    dsimp only at hfe
    rw [pcsTimeStar_eq_gFormula12 P (alpha12_pos hρ).ne'
      (by linarith [one_le_alpha12 hρ])] at hfe
    exact ⟨P, hp, isModePCS_pcsTraj12 P hρ hp, hfe⟩
  · rw [hα]
    refine ⟨not_isJacobianAsymptoticallyStable_jacobian12Fixed_one,
      not_isJacobianAsymptoticallyStable_jacobian12Switching_one,
      not_isJacobianAsymptoticallyStable_jacobian12Fixed_sq_one,
      not_isJacobianAsymptoticallyStable_jacobian12Switching_cube_one,
      fun hp ↦ ?_⟩
    intro g
    refine ⟨gFormula12_one P, ?_, ?_, ?_, ?_⟩
    · exact not_isDiscreteLocallyAsymptoticallyStable_of_eq_on_box (by decide : 0 < 2)
        (poincareMap12Fixed_eq_self_on_box P hp)
    · exact not_isDiscreteLocallyAsymptoticallyStable_of_eq_on_box (by decide : 0 < 2)
        (poincareMap12Switching_eq_self_on_box P hp)
    · exact not_isDiscreteAttractingPt_of_not_isJacobianAsymptoticallyStable
        (hasFDerivAt_poincareMap12Fixed_toLin' P le_rfl hp)
        not_isJacobianAsymptoticallyStable_jacobian12Fixed_sq_one
    · exact not_isDiscreteAttractingPt_of_not_isJacobianAsymptoticallyStable
        (hasFDerivAt_poincareMap12Switching_toLin' P le_rfl hp)
        not_isJacobianAsymptoticallyStable_jacobian12Switching_cube_one

/-- Negation of even the nonlinear asymptotic stability claim in the un-repaired Theorem 3.4. -/
theorem thm34_unrepaired_nonlinear_refuted :
    ¬ (∀ ρ : ℝ → ℝ, IsPositiveFeedback ρ →
        ∃ P : RegionParams,
          IsMode12EventOrderParams P (alpha12 ρ) ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (poincareMap12Fixed P (alpha12 ρ) (gFormula12 P (alpha12 ρ)))
            (pairVec 0 (gFormula12 P (alpha12 ρ)))) := by
  intro hall
  rcases thm34_counterexample_zero_feedback with ⟨hρ, _, _, _, hforall⟩
  rcases hall (fun _ : ℝ ↦ 0) hρ with ⟨P, hp, hstab⟩
  exact (hforall P).2.2.2.2 hp |>.2.1 hstab

/-- Negation of the un-repaired universal statement of Theorem 3.4
(`Asymmetric_Positive_Feedback.tex:1643-1645`). -/
theorem thm34_unrepaired_refuted :
    ¬ (∀ ρ : ℝ → ℝ, IsPositiveFeedback ρ →
        ∃ P : RegionParams, ∃ g ∈ Set.Ico (0 : ℝ) 1,
          ∃ X : ℝ → ClusterState 1 2,
          IsModePCS P ρ 1 2 g X ∧ g = gFormula12 P (alpha12 ρ) ∧
          IsMode12EventOrderParams P (alpha12 ρ) ∧
          IsJacobianAsymptoticallyStable ((jacobian12Fixed (alpha12 ρ)) ^ 2) ∧
          IsJacobianAsymptoticallyStable ((jacobian12Switching (alpha12 ρ)) ^ 3) ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (poincareMap12Fixed P (alpha12 ρ) g) (pairVec 0 g) ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (poincareMap12Switching P (alpha12 ρ) g) (pairVec 0 g)) := by
  intro hall
  apply thm34_unrepaired_nonlinear_refuted
  intro ρ hρ
  rcases hall ρ hρ with ⟨P, g, _, _, _, hg, hp, _, _, hstab, _⟩
  exact ⟨P, hp, hg ▸ hstab⟩

/-- Standing-hypothesis non-vacuity witness for repaired Theorem 3.4
(`exists_asymptoticallyStable_mode12PCS`): linear feedback $\rho(x) = \frac{9}{5} x$ satisfies
`IsPositiveFeedback ρ` and $0 < \rho(1/3)$, realizing every conclusion of the repaired theorem. -/
theorem thm34_repaired_nonvacuous :
    let ρ : ℝ → ℝ := fun x ↦ (9 / 5 : ℝ) * x
    IsPositiveFeedback ρ ∧ 0 < ρ (1 / 3) ∧
    ∃ P : RegionParams, ∃ g ∈ Set.Ico (0 : ℝ) 1, ∃ X : ℝ → ClusterState 1 2,
      IsModePCS P ρ 1 2 g X ∧ g = gFormula12 P (alpha12 ρ) ∧
      IsMode12EventOrderParams P (alpha12 ρ) ∧
      FollowsEventOrder P (fun t ↦ (pcsCycle12 P (alpha12 ρ) g t).daughter) canonicalEventOrder
        [pcsTime₁ P g, pcsTime₂ P, pcsTime₃ P (alpha12 ρ) g, pcsTime₄ P, g] ∧
      IsClusterODESolutionOn P ρ (pcsCycle12 P (alpha12 ρ) g) 0 g ∧
      partialReturnMap12Fixed P (alpha12 ρ) g (pairVec 0 g) = pairVec 0 g ∧
      partialReturnMap12Switching P (alpha12 ρ) g (pairVec 0 g) = pairVec 0 g ∧
      poincareMap12Fixed P (alpha12 ρ) g (pairVec 0 g) = pairVec 0 g ∧
      poincareMap12Switching P (alpha12 ρ) g (pairVec 0 g) = pairVec 0 g ∧
      IsJacobianAsymptoticallyStable (jacobian12Fixed (alpha12 ρ)) ∧
      IsJacobianAsymptoticallyStable (jacobian12Switching (alpha12 ρ)) ∧
      IsJacobianAsymptoticallyStable ((jacobian12Fixed (alpha12 ρ)) ^ 2) ∧
      IsJacobianAsymptoticallyStable ((jacobian12Switching (alpha12 ρ)) ^ 3) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (poincareMap12Fixed P (alpha12 ρ) g) (pairVec 0 g) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (poincareMap12Switching P (alpha12 ρ) g) (pairVec 0 g) ∧
      Dynamics.IsDiscreteAttractingPt (poincareMap12Fixed P (alpha12 ρ) g) (pairVec 0 g) ∧
      Dynamics.IsDiscreteAttractingPt
        (poincareMap12Switching P (alpha12 ρ) g) (pairVec 0 g) := by
  intro ρ
  have hρ : IsPositiveFeedback ρ := isPositiveFeedback_const_mul (by norm_num)
  have hpos : 0 < ρ (1 / 3) := by dsimp [ρ]; norm_num
  exact ⟨hρ, hpos, exists_asymptoticallyStable_mode12PCS hρ hpos⟩

/-! ### Part 2: Counterexample, Refutation, and Non-Vacuity for Theorem 4.4 -/

/-- Counterexample to the un-repaired Theorem 4.4 (`Asymmetric_Positive_Feedback.tex:1938-1940`):
under `IsPositiveFeedback`, $\rho \equiv 0$ satisfies `IsPositiveFeedback` with $\alpha_{2:3} = 1$,
admits ODE-solving mode $2:3$ PCSs following $\mathbf{r_1 s_1 r_2 s_2 1}$
(`explicitMode23Params 1 le_rfl`), yet fails linear and nonlinear asymptotic stability for every
`P : RegionParams`. -/
theorem thm44_counterexample_zero_feedback :
    let ρ : ℝ → ℝ := fun _ : ℝ ↦ 0
    IsPositiveFeedback ρ ∧ ¬ IsStrictPositiveFeedback ρ ∧ alpha23 ρ = 1 ∧
    (∃ P : RegionParams,
      IsMode23OrderParams P (alpha23 ρ) ∧
      IsModePCS P ρ 2 3 (gFormula23 P (alpha23 ρ)) (pcsTraj23 P (alpha23 ρ)) ∧
      FollowsEventOrder P (fun t ↦ (pcsCycle23 P (alpha23 ρ) t).daughter) canonicalEventOrder
        [P.r₁ - gFormula23 P (alpha23 ρ), P.s₁,
          (P.r₂ - P.s₁ - gFormula23 P (alpha23 ρ)) / alpha23 ρ + P.s₁, P.s₂,
          gFormula23 P (alpha23 ρ)]) ∧
    (∀ P : RegionParams,
      ¬ IsJacobianAsymptoticallyStable (jacobian23Fixed (alpha23 ρ)) ∧
      ¬ IsJacobianAsymptoticallyStable (jacobian23Switching (alpha23 ρ)) ∧
      ¬ IsJacobianAsymptoticallyStable ((jacobian23Fixed (alpha23 ρ)) ^ 6) ∧
      ¬ IsJacobianAsymptoticallyStable ((jacobian23Switching (alpha23 ρ)) ^ 5) ∧
      (IsMode23OrderParams P (alpha23 ρ) →
        let g := gFormula23 P (alpha23 ρ)
        let w := wFormula23 P (alpha23 ρ)
        let uStar := mode23FixedPoint P (alpha23 ρ)
        g = 1 / 3 ∧ w = 2 / 3 ∧
        ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Fixed P (alpha23 ρ)) uStar ∧
        ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (poincareMap23Switching P (alpha23 ρ)) uStar ∧
        ¬ Dynamics.IsDiscreteAttractingPt (poincareMap23Fixed P (alpha23 ρ)) uStar ∧
        ¬ Dynamics.IsDiscreteAttractingPt (poincareMap23Switching P (alpha23 ρ)) uStar)) := by
  intro ρ
  have hρ : IsPositiveFeedback ρ := isPositiveFeedback_zero
  have hnstrict : ¬ IsStrictPositiveFeedback ρ := fun hs ↦ by
    have hlt := hs.pos_of_pos zero_lt_one
    dsimp [ρ] at hlt
    linarith
  have hα : alpha23 ρ = 1 := by
    rw [alpha23_def]
    dsimp [ρ]
    norm_num
  refine ⟨hρ, hnstrict, hα, ?_, fun P ↦ ?_⟩
  · let P : RegionParams := explicitMode23Params 1 le_rfl
    have hOrd : IsMode23OrderParams P (alpha23 ρ) := by
      rw [hα]
      exact explicitMode23Params_isMode23OrderParams 1 le_rfl
    obtain ⟨_, hPCS, _, hFE⟩ := mode23Trajectory_isModePCS hρ hOrd
    exact ⟨P, hOrd, hPCS, hFE⟩
  · rw [hα]
    refine ⟨not_isJacobianAsymptoticallyStable_jacobian23Fixed_one,
      not_isJacobianAsymptoticallyStable_jacobian23Switching_one,
      not_isJacobianAsymptoticallyStable_jacobian23Fixed_pow_six_one,
      not_isJacobianAsymptoticallyStable_jacobian23Switching_pow_five_one,
      fun hOrd ↦ ?_⟩
    intro g w uStar
    have hg : g = 1 / 3 := by
      dsimp [g]
      rw [gFormula23_def]
      norm_num
    have hw : w = 2 / 3 := by
      dsimp [w]
      rw [wFormula23_def]
      change 1 - g = 2 / 3
      rw [hg]
      norm_num
    refine ⟨hg, hw, ?_, ?_, ?_, ?_⟩
    · exact not_isDiscreteLocallyAsymptoticallyStable_of_eq_on_box (by decide : 0 < 4)
        (poincareMap23Fixed_eq_self_on_box P hOrd)
    · exact not_isDiscreteLocallyAsymptoticallyStable_of_eq_on_box (by decide : 0 < 4)
        (poincareMap23Switching_eq_self_on_box P hOrd)
    · exact not_isDiscreteAttractingPt_of_not_isJacobianAsymptoticallyStable
        (hasFDerivAt_poincareMap23Fixed one_ne_zero (by norm_num) hOrd)
        not_isJacobianAsymptoticallyStable_jacobian23Fixed_pow_six_one
    · exact not_isDiscreteAttractingPt_of_not_isJacobianAsymptoticallyStable
        (hasFDerivAt_poincareMap23Switching one_ne_zero (by norm_num) hOrd)
        not_isJacobianAsymptoticallyStable_jacobian23Switching_pow_five_one

/-- Negation of even the nonlinear asymptotic stability claim in the un-repaired Theorem 4.4. -/
theorem thm44_unrepaired_nonlinear_refuted :
    ¬ (∀ ρ : ℝ → ℝ, IsPositiveFeedback ρ →
        ∃ P : RegionParams,
          let α := alpha23 ρ
          let uStar := mode23FixedPoint P α
          IsMode23OrderParams P α ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Fixed P α) uStar ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Switching P α) uStar) := by
  intro hall
  rcases thm44_counterexample_zero_feedback with ⟨hρ, _, _, _, hforall⟩
  rcases hall (fun _ : ℝ ↦ 0) hρ with ⟨P, hOrd, hstab, _⟩
  exact (hforall P).2.2.2.2 hOrd |>.2.2.1 hstab

/-- Negation of the un-repaired universal statement of Theorem 4.4
(`Asymmetric_Positive_Feedback.tex:1938-1940`). -/
theorem thm44_unrepaired_refuted :
    ¬ (∀ ρ : ℝ → ℝ, IsPositiveFeedback ρ →
        ∃ (P : RegionParams) (g w : ℝ) (X : ℝ → ClusterState 2 3),
          let α := alpha23 ρ
          let uStar := mode23FixedPoint P α
          g ∈ Set.Ico (0 : ℝ) 1 ∧ w ∈ Set.Ico (0 : ℝ) 1 ∧
          IsModePCS P ρ 2 3 g X ∧ g = gFormula23 P α ∧ w = wFormula23 P α ∧
          IsMode23OrderParams P α ∧
          IsJacobianAsymptoticallyStable ((jacobian23Fixed α) ^ 6) ∧
          IsJacobianAsymptoticallyStable ((jacobian23Switching α) ^ 5) ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Fixed P α) uStar ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (poincareMap23Switching P α) uStar) := by
  intro hall
  apply thm44_unrepaired_nonlinear_refuted
  intro ρ hρ
  rcases hall ρ hρ with ⟨P, _, _, _, _, _, _, _, _, hOrd, _, _, hstabF, hstabS⟩
  exact ⟨P, hOrd, hstabF, hstabS⟩

/-- Standing-hypothesis non-vacuity witness for repaired Theorem 4.4
(`exists_asymptoticallyStable_mode23PCS`): linear feedback $\rho(x) = 3 x$ satisfies
`IsPositiveFeedback ρ` and $0 < \rho(1/5)$, realizing every conclusion of the repaired theorem. -/
theorem thm44_repaired_nonvacuous :
    let ρ : ℝ → ℝ := fun x ↦ 3 * x
    IsPositiveFeedback ρ ∧ 0 < ρ (1 / 5) ∧
    ∃ (P : RegionParams) (g w : ℝ) (Xtraj : ℝ → ClusterState 2 3),
      let α := alpha23 ρ
      let uStar := mode23FixedPoint P α
      g ∈ Set.Ico (0 : ℝ) 1 ∧ w ∈ Set.Ico (0 : ℝ) 1 ∧
      P.s₂ < g ∧ g < P.r₁ ∧ P.r₂ < w ∧ w = 1 - g ∧
      g = gFormula23 P α ∧ w = wFormula23 P α ∧
      IsMode23OrderParams P α ∧
      (Xtraj 0).mother 1 = w ∧
      IsModePCSCycle P ρ 2 3 g g Xtraj (pcsCycle23 P α) ∧
      IsModePCS P ρ 2 3 g Xtraj ∧
      IsClusterODESolutionOn P ρ (pcsCycle23 P α) 0 g ∧
      FollowsEventOrder P (fun t ↦ (pcsCycle23 P α t).daughter) canonicalEventOrder
        [P.r₁ - g, P.s₁, (P.r₂ - P.s₁ - g) / α + P.s₁, P.s₂, g] ∧
      partialReturnMap23Fixed P α uStar = uStar ∧
      partialReturnMap23Switching P α uStar = uStar ∧
      poincareMap23Fixed P α uStar = uStar ∧
      poincareMap23Switching P α uStar = uStar ∧
      LinearMap.toMatrix' ((fderiv ℝ (poincareMap23Fixed P α) uStar :
        (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
        (jacobian23Fixed α) ^ 6 ∧
      LinearMap.toMatrix' ((fderiv ℝ (poincareMap23Switching P α) uStar :
        (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
        (jacobian23Switching α) ^ 5 ∧
      IsJacobianAsymptoticallyStable (jacobian23Fixed α) ∧
      IsJacobianAsymptoticallyStable (jacobian23Switching α) ∧
      IsJacobianAsymptoticallyStable ((jacobian23Fixed α) ^ 6) ∧
      IsJacobianAsymptoticallyStable ((jacobian23Switching α) ^ 5) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Fixed P α) uStar ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (poincareMap23Switching P α) uStar ∧
      Dynamics.IsDiscreteAttractingPt (poincareMap23Fixed P α) uStar ∧
      Dynamics.IsDiscreteAttractingPt (poincareMap23Switching P α) uStar := by
  intro ρ
  have hρ : IsPositiveFeedback ρ := isPositiveFeedback_const_mul (by norm_num)
  have hpos : 0 < ρ (1 / 5) := by dsimp [ρ]; norm_num
  exact ⟨hρ, hpos, exists_asymptoticallyStable_mode23PCS hρ hpos⟩

end Papers.arxiv_2608_03604
