module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19126.RiemannianGradients

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Unitary Cayley Curves and First-Order Stationarity

Helper lemmas for Riemannian KKT necessity (`RiemannianKKTNecessity.lean`) from
`main.tex` (`arXiv:2601.19126v2`, Section 3.2,
`main.tex:378-434`):
- `exists_two_functional_multiplier`: two-functional Lagrange multiplier lemma on `Fin N`.
- `cayleyMat`, `cayleyMat_spec`, `exists_cayley_unitary_curve`: smooth Cayley curve
  `C(t) = (1 + t X)(1 - t X)⁻¹` on `U(N)`.
- `hasDerivAt_schmidtEnergyObj_UA_curve`, `hasDerivAt_schmidtEnergyObj_lambda`: directional
  derivatives of `schmidtEnergyObj`.
- `unitary_stationarity_of_local_max`: vanishing of the Riemannian unitary gradient at a local
  maximizer on `U(N)`.

See `BoundaryStationarity.lean` for the boundary stationarity conditions at `lam k = 0`.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Section 3.2 (`main.tex:378-434`) & Theorem 3: Cayley unitary
  curves and first-order stationarity.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2601_19126

lemma hasDerivAt_matrix_mul {N : ℕ}
    {A B : ℝ → Matrix (Fin N) (Fin N) ℂ} {A' B' : Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i j : Fin N, HasDerivAt (fun t ↦ A t i j) (A' i j) 0)
    (hB : ∀ i j : Fin N, HasDerivAt (fun t ↦ B t i j) (B' i j) 0)
    (i j : Fin N) :
    HasDerivAt (fun t ↦ (A t * B t) i j) ((A' * B 0 + A 0 * B') i j) 0 := by
  have hs := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ (hA i k).mul (hB k j)
  exact hs.congr_deriv (by simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib])

lemma trace_sqrtDiag_rotatedObs_mul {N : ℕ} (lam : Fin N → ℝ)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (sqrtDiag lam * A * sqrtDiag lam * B) =
      Matrix.trace ((sqrtDiag lam * B * sqrtDiag lam) * A) := by
  calc Matrix.trace (sqrtDiag lam * A * sqrtDiag lam * B)
      = Matrix.trace (sqrtDiag lam * (A * (sqrtDiag lam * B))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((A * (sqrtDiag lam * B)) * sqrtDiag lam) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (A * (sqrtDiag lam * B * sqrtDiag lam)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((sqrtDiag lam * B * sqrtDiag lam) * A) := Matrix.trace_mul_comm _ _

lemma schmidtEnergyObj_eq_sum_sqrt {N : ℕ}
    (KA KB UA UB : Matrix (Fin N) (Fin N) ℂ) (mu : Fin N → ℝ) :
    schmidtEnergyObj KA KB mu UA UB =
      ∑ i : Fin N, ∑ j : Fin N,
        Real.sqrt (mu i) * Real.sqrt (mu j) *
          (rotatedObs UA KA i j * rotatedObs UB KB j i).re := by
  simp only [schmidtEnergyObj_def, sqrtDiag_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (Real.sqrt (mu i) : ℂ) * rotatedObs UA KA i j * (Real.sqrt (mu j) : ℂ) *
      rotatedObs UB KB j i = ((Real.sqrt (mu i) * Real.sqrt (mu j) : ℝ) : ℂ) *
        (rotatedObs UA KA i j * rotatedObs UB KB j i) by push_cast; ring,
    Complex.re_ofReal_mul]

lemma diag_re_mul_sqrtDiag_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N → ℝ) (k : Fin N) :
    ((A * sqrtDiag lam * B) k k).re =
      ∑ j : Fin N, Real.sqrt (lam j) * (A k j * B j k).re := by
  simp only [sqrtDiag_def, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show A k j * (Real.sqrt (lam j) : ℂ) * B j k =
      ((Real.sqrt (lam j) : ℝ) : ℂ) * (A k j * B j k) by ring, Complex.re_ofReal_mul]

lemma cross_term_eq_sum_sqrt {N : ℕ}
    (KA KB UA UB : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℝ) (k : Fin N) :
    ((rotatedObs UA KA * sqrtDiag lam * rotatedObs UB KB +
      rotatedObs UB KB * sqrtDiag lam * rotatedObs UA KA) k k).re =
      ∑ j : Fin N, Real.sqrt (lam j) *
        ((rotatedObs UA KA k j * rotatedObs UB KB j k).re +
          (rotatedObs UA KA j k * rotatedObs UB KB k j).re) := by
  simp only [Matrix.add_apply, Complex.add_re, diag_re_mul_sqrtDiag_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (rotatedObs UB KB k j), mul_add]

lemma euclidGradLambda_eq_sum_sqrt {N : ℕ}
    (KA KB UA UB : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℝ) (i : Fin N) :
    euclidGradLambda KA KB lam UA UB i =
      (1 / (2 * Real.sqrt (lam i))) *
        ∑ j : Fin N, Real.sqrt (lam j) *
          ((rotatedObs UA KA i j * rotatedObs UB KB j i).re +
            (rotatedObs UA KA j i * rotatedObs UB KB i j).re) := by
  rw [euclidGradLambda_def, cross_term_eq_sum_sqrt]

/-- Two-functional Lagrange multiplier lemma on `Fin N`: if `g` vanishes on the common kernel
of `w ↦ ∑ j, w j` and `w ↦ ∑ j, a j * w j`, then `g` is a linear combination `nu + xi * a`. -/
lemma exists_two_functional_multiplier {N : ℕ} (g a : Fin N → ℝ)
    (hker : ∀ w : Fin N → ℝ, ∑ j : Fin N, w j = 0 → ∑ j : Fin N, a j * w j = 0 →
      ∑ j : Fin N, g j * w j = 0) :
    ∃ nu xi : ℝ, ∀ j : Fin N, g j = nu + xi * a j := by
  cases N with
  | zero => exact ⟨0, 0, fun j ↦ Fin.elim0 j⟩
  | succ M =>
    by_cases hconst : ∀ j : Fin (M + 1), a j = a 0
    · refine ⟨g 0, 0, fun j ↦ ?_⟩
      let w : Fin (M + 1) → ℝ := Pi.single j 1 - Pi.single 0 1
      have hw1 : ∑ k : Fin (M + 1), w k = 0 := by
        simp [w, Finset.sum_sub_distrib]
      have hwa : ∑ k : Fin (M + 1), a k * w k = 0 := by
        simp [w, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hconst j]
      have hwg : ∑ k : Fin (M + 1), g k * w k = 0 := hker w hw1 hwa
      simp only [w, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_eq_zero] at hwg
      linarith
    · have hex : ∃ j₀ : Fin (M + 1), a j₀ ≠ a 0 := by
        by_contra hno
        exact hconst fun j ↦ by
          by_contra hne
          exact hno ⟨j, hne⟩
      obtain ⟨j₀, hj₀⟩ := hex
      have hdiff0 : a j₀ - a 0 ≠ 0 := sub_ne_zero.mpr hj₀
      let xi : ℝ := (g j₀ - g 0) / (a j₀ - a 0)
      let nu : ℝ := g 0 - xi * a 0
      refine ⟨nu, xi, fun j ↦ ?_⟩
      let w : Fin (M + 1) → ℝ :=
        (a j₀ - a 0) • Pi.single j 1 - (a j - a 0) • Pi.single j₀ 1 +
          (a j - a j₀) • Pi.single 0 1
      have hw1 : ∑ k : Fin (M + 1), w k = 0 := by
        simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Pi.single_apply,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hwa : ∑ k : Fin (M + 1), a k * w k = 0 := by
        simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sub,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hwg := hker w hw1 hwa
      simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hwg
      dsimp only [nu, xi]
      field_simp [hdiff0]
      linarith

/-- Directional derivative of `U_A ↦ F(λ, U_A, U_B)` along a matrix curve `C(t)` with
`C(0) = 1` and `C'(0) = 2 X`. -/
lemma hasDerivAt_schmidtEnergyObj_UA_curve {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} (hKA : KA.IsHermitian) (hKB : KB.IsHermitian)
    (lam : Fin N → ℝ) (UA UB X : Matrix (Fin N) (Fin N) ℂ)
    {C : ℝ → Matrix (Fin N) (Fin N) ℂ} (hC0 : C 0 = 1)
    (hCd : ∀ i j : Fin N, HasDerivAt (fun t ↦ C t i j) ((2 : ℂ) * X i j) 0) :
    HasDerivAt
      (fun t : ℝ ↦ schmidtEnergyObj KA KB lam (UA * C t) UB)
      ((Matrix.trace ((UA * ((2 : ℂ) • X))ᴴ * euclidGradUA KA KB lam UA UB)).re) 0 := by
  let MB : Matrix (Fin N) (Fin N) ℂ := sqrtDiag lam * rotatedObs UB KB * sqrtDiag lam
  have hMB : MB.IsHermitian := sqrtDiag_rotatedObs_isHermitian lam hKB
  let R : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ C t - 1
  have hR0 : R 0 = 0 := by simp [R, hC0]
  have hRd : ∀ i j : Fin N, HasDerivAt (fun t ↦ R t i j) ((2 : ℂ) * X i j) 0 := fun i j ↦ by
    have h1 := (hCd i j).fun_sub (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin N) (Fin N) ℂ) i j))
    simpa only [R, Matrix.sub_apply, sub_zero] using h1
  have hURd : ∀ i j : Fin N,
      HasDerivAt (fun t ↦ (UA * R t) i j) ((UA * ((2 : ℂ) • X)) i j) 0 := by
    intro i j
    have hsum : HasDerivAt (fun t ↦ ∑ k : Fin N, UA i k * R t k j)
        (∑ k : Fin N, UA i k * ((2 : ℂ) * X k j)) 0 :=
      HasDerivAt.fun_sum fun k _ ↦ (hRd k j).const_mul (UA i k)
    simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using hsum
  have hURctd : ∀ i j : Fin N,
      HasDerivAt (fun t ↦ (UA * R t)ᴴ i j) ((UA * ((2 : ℂ) • X))ᴴ i j) 0 := by
    intro i j
    have hstar : HasDerivAt (fun t ↦ star ((UA * R t) j i))
        (star ((UA * ((2 : ℂ) • X)) j i)) 0 := (hURd j i).star
    simpa only [Matrix.conjTranspose_apply] using hstar
  have hquad_d : ∀ i j : Fin N,
      HasDerivAt (fun t ↦ (MB * (UA * R t * KA * (UA * R t)ᴴ)) i j) 0 0 := by
    intro i j
    have hmid : ∀ a b : Fin N,
        HasDerivAt (fun t ↦ ((UA * R t) * KA) a b)
          (((UA * ((2 : ℂ) • X)) * KA) a b) 0 := by
      intro a b
      have hmul : HasDerivAt
          (fun t ↦ ∑ k : Fin N, (UA * R t) a k * KA k b)
          (∑ k : Fin N, (UA * ((2 : ℂ) • X)) a k * KA k b) 0 :=
        HasDerivAt.fun_sum fun k _ ↦ (hURd a k).mul_const (KA k b)
      simpa only [Matrix.mul_apply] using hmul
    have hprod0 : ∀ a b : Fin N,
        HasDerivAt (fun t ↦ ((UA * R t * KA) * (UA * R t)ᴴ) a b) 0 0 := by
      intro a b
      have hsum : HasDerivAt
          (fun t ↦ ∑ k : Fin N, (UA * R t * KA) a k * (UA * R t)ᴴ k b)
          (∑ k : Fin N, (((UA * ((2 : ℂ) • X)) * KA) a k * (UA * R 0)ᴴ k b +
            (UA * R 0 * KA) a k * ((UA * ((2 : ℂ) • X))ᴴ k b))) 0 :=
        HasDerivAt.fun_sum fun k _ ↦ (hmid a k).mul (hURctd k b)
      have hz : (∑ k : Fin N, (((UA * ((2 : ℂ) • X)) * KA) a k * (UA * R 0)ᴴ k b +
          (UA * R 0 * KA) a k * ((UA * ((2 : ℂ) • X))ᴴ k b))) = 0 := by
        simp [hR0]
      rw [hz] at hsum
      simpa only [Matrix.mul_apply] using hsum
    have hfull : HasDerivAt
        (fun t ↦ ∑ k : Fin N, MB i k * ((UA * R t * KA) * (UA * R t)ᴴ) k j)
        (∑ k : Fin N, MB i k * 0) 0 :=
      HasDerivAt.fun_sum fun k _ ↦ (hprod0 k j).const_mul (MB i k)
    simp only [mul_zero, Finset.sum_const_zero] at hfull
    simpa only [Matrix.mul_apply] using hfull
  have hlin_d : HasDerivAt
      (fun t : ℝ ↦ (Matrix.trace (MB * (UA * R t * KA * UAᴴ) +
        MB * (UA * KA * (UA * R t)ᴴ))).re)
      ((Matrix.trace ((UA * ((2 : ℂ) • X))ᴴ * euclidGradUA KA KB lam UA UB)).re) 0 := by
    let H := UA * ((2 : ℂ) • X)
    have h1 : ∀ i j : Fin N,
        HasDerivAt (fun t ↦ (MB * (UA * R t * KA * UAᴴ)) i j)
          ((MB * (H * KA * UAᴴ)) i j) 0 := by
      intro i j
      have ha : ∀ a b : Fin N,
          HasDerivAt (fun t ↦ (UA * R t * KA) a b) ((H * KA) a b) 0 := by
        intro a b
        have hs : HasDerivAt (fun t ↦ ∑ k : Fin N, (UA * R t) a k * KA k b)
            (∑ k : Fin N, H a k * KA k b) 0 :=
          HasDerivAt.fun_sum fun k _ ↦ (hURd a k).mul_const (KA k b)
        simpa only [Matrix.mul_apply] using hs
      have hb : ∀ a b : Fin N,
          HasDerivAt (fun t ↦ (UA * R t * KA * UAᴴ) a b) ((H * KA * UAᴴ) a b) 0 := by
        intro a b
        have hs : HasDerivAt (fun t ↦ ∑ k : Fin N, (UA * R t * KA) a k * UAᴴ k b)
            (∑ k : Fin N, (H * KA) a k * UAᴴ k b) 0 :=
          HasDerivAt.fun_sum fun k _ ↦ (ha a k).mul_const (UAᴴ k b)
        simpa only [Matrix.mul_apply] using hs
      have hc : HasDerivAt (fun t ↦ ∑ k : Fin N, MB i k * (UA * R t * KA * UAᴴ) k j)
          (∑ k : Fin N, MB i k * (H * KA * UAᴴ) k j) 0 :=
        HasDerivAt.fun_sum fun k _ ↦ (hb k j).const_mul (MB i k)
      simpa only [Matrix.mul_apply] using hc
    have h2 : ∀ i j : Fin N,
        HasDerivAt (fun t ↦ (MB * (UA * KA * (UA * R t)ᴴ)) i j)
          ((MB * (UA * KA * Hᴴ)) i j) 0 := by
      intro i j
      have ha : ∀ a b : Fin N,
          HasDerivAt (fun t ↦ (UA * KA * (UA * R t)ᴴ) a b) ((UA * KA * Hᴴ) a b) 0 := by
        intro a b
        have hs : HasDerivAt (fun t ↦ ∑ k : Fin N, (UA * KA) a k * (UA * R t)ᴴ k b)
            (∑ k : Fin N, (UA * KA) a k * Hᴴ k b) 0 :=
          HasDerivAt.fun_sum fun k _ ↦ (hURctd k b).const_mul ((UA * KA) a k)
        simpa only [Matrix.mul_apply] using hs
      have hb : HasDerivAt (fun t ↦ ∑ k : Fin N, MB i k * (UA * KA * (UA * R t)ᴴ) k j)
          (∑ k : Fin N, MB i k * (UA * KA * Hᴴ) k j) 0 :=
        HasDerivAt.fun_sum fun k _ ↦ (ha k j).const_mul (MB i k)
      simpa only [Matrix.mul_apply] using hb
    have htr : HasDerivAt
        (fun t : ℝ ↦ ∑ i : Fin N,
          ((MB * (UA * R t * KA * UAᴴ)) i i + (MB * (UA * KA * (UA * R t)ᴴ)) i i))
        (∑ i : Fin N, ((MB * (H * KA * UAᴴ)) i i + (MB * (UA * KA * Hᴴ)) i i)) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ (h1 i i).add (h2 i i)
    have htr_re : HasDerivAt
        (fun t : ℝ ↦ (∑ i : Fin N,
          ((MB * (UA * R t * KA * UAᴴ)) i i + (MB * (UA * KA * (UA * R t)ᴴ)) i i)).re)
        (∑ i : Fin N, ((MB * (H * KA * UAᴴ)) i i + (MB * (UA * KA * Hᴴ)) i i)).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) htr
    have hconj_term :
        Matrix.trace (MB * (H * KA * UAᴴ)) = star (Matrix.trace (MB * (UA * KA * Hᴴ))) := by
      have hct : (MB * (UA * KA * Hᴴ))ᴴ = H * KA * UAᴴ * MB := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hMB.eq, hKA.eq, Matrix.mul_assoc]
      calc Matrix.trace (MB * (H * KA * UAᴴ))
          = Matrix.trace (H * KA * UAᴴ * MB) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((MB * (UA * KA * Hᴴ))ᴴ) := by rw [hct]
        _ = star (Matrix.trace (MB * (UA * KA * Hᴴ))) := Matrix.trace_conjTranspose _
    have hval :
        (∑ i : Fin N, ((MB * (H * KA * UAᴴ)) i i + (MB * (UA * KA * Hᴴ)) i i)).re =
          (Matrix.trace (Hᴴ * euclidGradUA KA KB lam UA UB)).re := by
      simp only [Finset.sum_add_distrib]
      change (Matrix.trace (MB * (H * KA * UAᴴ)) + Matrix.trace (MB * (UA * KA * Hᴴ))).re = _
      rw [hconj_term, Complex.add_re, Complex.star_def, Complex.conj_re]
      have hgrad_cyc :
          Matrix.trace (Hᴴ * euclidGradUA KA KB lam UA UB) =
            (2 : ℂ) * Matrix.trace (MB * (UA * KA * Hᴴ)) := by
        calc Matrix.trace (Hᴴ * euclidGradUA KA KB lam UA UB)
            = Matrix.trace ((2 : ℂ) • (Hᴴ * (MB * (UA * KA)))) := by
                simp only [euclidGradUA_def, MB, Matrix.mul_smul, Matrix.mul_assoc]
          _ = (2 : ℂ) * Matrix.trace (Hᴴ * (MB * (UA * KA))) := Matrix.trace_smul _ _
          _ = (2 : ℂ) * Matrix.trace (MB * (UA * KA) * Hᴴ) := by
                rw [Matrix.trace_mul_comm]
          _ = (2 : ℂ) * Matrix.trace (MB * (UA * KA * Hᴴ)) := by
                simp only [Matrix.mul_assoc]
      simp only [hgrad_cyc, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero]
      ring
    rw [← hval]
    simpa only [Matrix.trace, Matrix.diag, Matrix.add_apply] using htr_re
  have hquad_re : HasDerivAt
      (fun t : ℝ ↦ (Matrix.trace (MB * (UA * R t * KA * (UA * R t)ᴴ))).re) 0 0 := by
    have htr : HasDerivAt
        (fun t : ℝ ↦ ∑ i : Fin N, (MB * (UA * R t * KA * (UA * R t)ᴴ)) i i) 0 0 := by
      simpa using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hquad_d i i
    simpa only [Function.comp_def, Matrix.trace, Matrix.diag, Complex.reCLM_apply,
      Complex.zero_re] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) htr
  have hsum_all := (hasDerivAt_const (0 : ℝ) (schmidtEnergyObj KA KB lam UA UB)).fun_add
    (hlin_d.fun_add hquad_re)
  simp only [zero_add, add_zero] at hsum_all
  have heq_fn :
      (fun t : ℝ ↦ schmidtEnergyObj KA KB lam (UA * C t) UB) =
        fun t : ℝ ↦ schmidtEnergyObj KA KB lam UA UB +
          ((Matrix.trace (MB * (UA * R t * KA * UAᴴ) +
            MB * (UA * KA * (UA * R t)ᴴ))).re +
            (Matrix.trace (MB * (UA * R t * KA * (UA * R t)ᴴ))).re) := by
    ext t
    have hCt : UA * C t = UA + UA * R t := by
      simp only [R, Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
    have hexp :
        MB * rotatedObs (UA * C t) KA =
          MB * (UA * KA * UAᴴ) +
            (MB * (UA * R t * KA * UAᴴ) + MB * (UA * KA * (UA * R t)ᴴ)) +
            MB * (UA * R t * KA * (UA * R t)ᴴ) := by
      simp only [rotatedObs_def, hCt, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
      abel
    have hcyc : Matrix.trace (sqrtDiag lam * rotatedObs (UA * C t) KA *
          sqrtDiag lam * rotatedObs UB KB) = Matrix.trace (MB * rotatedObs (UA * C t) KA) :=
      trace_sqrtDiag_rotatedObs_mul lam (rotatedObs (UA * C t) KA) (rotatedObs UB KB)
    have hcyc0 : Matrix.trace (sqrtDiag lam * rotatedObs UA KA *
          sqrtDiag lam * rotatedObs UB KB) = Matrix.trace (MB * (UA * KA * UAᴴ)) :=
      trace_sqrtDiag_rotatedObs_mul lam (rotatedObs UA KA) (rotatedObs UB KB)
    rw [schmidtEnergyObj_def, schmidtEnergyObj_def, hcyc, hcyc0, hexp,
      Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, add_assoc]
  rw [heq_fn]
  simpa using hsum_all

private lemma differentiable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | @insert a s ha ih =>
    have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun t : ℝ ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | @insert a s ha ih =>
    have heq : (fun t : ℝ ↦ ∏ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (x : ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun t : ℝ ↦ ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Cayley transform `C(t) = (1 + t X)(1 - t X)⁻¹` on `U(N)` for skew-Hermitian `X`. -/
def cayleyMat {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (1 + (t : ℂ) • X) * (1 - (t : ℂ) • X)⁻¹

/-- Left-multiplication invariance of `cayleyMat X t` on matrices annihilating `X`. -/
lemma mul_cayleyMat_eq_of_mul_zero {N : ℕ} {M X : Matrix (Fin N) (Fin N) ℂ}
    (hMX : M * X = 0) {t : ℝ} (hdet : Matrix.det (1 - (t : ℂ) • X) ≠ 0) :
    M * cayleyMat X t = M := by
  have h1 : M * (1 - (t : ℂ) • X) = M := by
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hMX, smul_zero, sub_zero]
  have h2 : M * (1 + (t : ℂ) • X) = M := by
    simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hMX, smul_zero, add_zero]
  calc M * cayleyMat X t
      = (M * (1 + (t : ℂ) • X)) * (1 - (t : ℂ) • X)⁻¹ := by
          rw [cayleyMat, Matrix.mul_assoc]
    _ = (M * (1 - (t : ℂ) • X)) * (1 - (t : ℂ) • X)⁻¹ := by rw [h2, h1]
    _ = M := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.mul_one]

/-- Analytic and unitarity properties of the Cayley curve `cayleyMat X` near `t = 0`. -/
lemma cayleyMat_spec {N : ℕ}
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : Xᴴ = -X) :
    cayleyMat X 0 = 1 ∧
    ContinuousAt (cayleyMat X) 0 ∧
    (∀ᶠ t : ℝ in nhds (0 : ℝ), Matrix.det (1 - (t : ℂ) • X) ≠ 0) ∧
    (∀ᶠ t : ℝ in nhds (0 : ℝ), cayleyMat X t ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
    (∀ i j : Fin N, HasDerivAt (fun t ↦ cayleyMat X t i j) ((2 : ℂ) * X i j) 0) := by
  let A : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ 1 - (t : ℂ) • X
  let B : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ 1 + (t : ℂ) • X
  let C : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ B t * (A t)⁻¹
  have hA_entry_diff : ∀ i j : Fin N, Differentiable ℝ (fun t : ℝ ↦ A t i j) := fun i j ↦ by
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (differentiable_const _).sub (Complex.ofRealCLM.differentiable.mul_const _)
  have hB_entry_diff : ∀ i j : Fin N, Differentiable ℝ (fun t : ℝ ↦ B t i j) := fun i j ↦ by
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (differentiable_const _).add (Complex.ofRealCLM.differentiable.mul_const _)
  have hdet_diff : Differentiable ℝ (fun t : ℝ ↦ Matrix.det (A t)) := by
    have hdet_eq : (fun t : ℝ ↦ Matrix.det (A t)) =
        fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin N),
          Equiv.Perm.sign σ • ∏ i : Fin N, A t (σ i) i := by
      ext t; simp [Matrix.det_apply]
    rw [hdet_eq]
    refine differentiable_finset_sum Finset.univ _ fun σ _ ↦ ?_
    exact (differentiable_finset_prod Finset.univ _ fun i _ ↦ hA_entry_diff (σ i) i).const_smul _
  have hadj_diff : ∀ i j : Fin N, Differentiable ℝ (fun t : ℝ ↦ Matrix.adjugate (A t) i j) := by
    intro i j
    have hadj_eq : (fun t : ℝ ↦ Matrix.adjugate (A t) i j) =
        fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin N),
          Equiv.Perm.sign σ • ∏ k : Fin N, (A t).updateRow j (Pi.single i 1) (σ k) k := by
      ext t; simp [Matrix.adjugate_apply, Matrix.det_apply]
    rw [hadj_eq]
    refine differentiable_finset_sum Finset.univ _ fun σ _ ↦ ?_
    refine (differentiable_finset_prod Finset.univ _ fun k _ ↦ ?_).const_smul _
    by_cases hkj : σ k = j
    · simp [hkj, Matrix.updateRow_self]
    · simp [Matrix.updateRow_ne hkj, hA_entry_diff]
  have hdet0 : Matrix.det (A 0) ≠ 0 := by simp [A]
  have hdet_ev : ∀ᶠ t : ℝ in nhds (0 : ℝ), Matrix.det (A t) ≠ 0 :=
    hdet_diff.continuous.continuousAt.eventually_ne hdet0
  have hinv_diff0 : ∀ i j : Fin N, DifferentiableAt ℝ (fun t : ℝ ↦ (A t)⁻¹ i j) 0 := by
    intro i j
    have hinv_eq : (fun t : ℝ ↦ (A t)⁻¹ i j) =
        fun t : ℝ ↦ (Matrix.det (A t))⁻¹ * Matrix.adjugate (A t) i j := by
      ext t; simp [Matrix.inv_def]
    rw [hinv_eq]
    exact ((hdet_diff 0).inv hdet0).mul (hadj_diff i j 0)
  have hC_diff0 : ∀ i j : Fin N, DifferentiableAt ℝ (fun t : ℝ ↦ C t i j) 0 := by
    intro i j
    have hC_eq : (fun t : ℝ ↦ C t i j) = fun t : ℝ ↦ ∑ k : Fin N, B t i k * (A t)⁻¹ k j := by
      ext t; simp [C, Matrix.mul_apply]
    rw [hC_eq]
    exact differentiableAt_finset_sum Finset.univ _ 0 fun k _ ↦
      (hB_entry_diff i k 0).mul (hinv_diff0 k j)
  have hcomm_AB : ∀ t : ℝ, A t * B t = B t * A t := by
    intro t
    simp only [A, B, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub]
    abel
  refine ⟨by simp [cayleyMat],
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hC_diff0 i j).continuousAt,
    hdet_ev, ?_, ?_⟩
  · filter_upwards [hdet_ev] with t hdet
    have hu : IsUnit (A t) := (Matrix.isUnit_iff_isUnit_det (A t)).mpr (Ne.isUnit hdet)
    have hmul1 : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv (A t) (Ne.isUnit hdet)
    have hmul2 : (A t)⁻¹ * A t = 1 := Matrix.nonsing_inv_mul (A t) (Ne.isUnit hdet)
    have hcomm := hcomm_AB t
    have hAct : (A t)ᴴ = B t := by
      simp only [A, B, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX, smul_neg,
        sub_neg_eq_add]
    have hBct : (B t)ᴴ = A t := by
      simp only [A, B, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX, smul_neg,
        sub_eq_add_neg]
    have hu_B : IsUnit (Matrix.det (B t)) := by
      rw [← hAct]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hu.star
    have hinv_ct : ((A t)⁻¹)ᴴ = (B t)⁻¹ := by
      have h1 : (B t) * ((A t)⁻¹)ᴴ = 1 := by
        rw [← hAct, ← Matrix.conjTranspose_mul, hmul2, Matrix.conjTranspose_one]
      calc ((A t)⁻¹)ᴴ
          = ((B t)⁻¹ * B t) * ((A t)⁻¹)ᴴ := by
              rw [Matrix.nonsing_inv_mul (B t) hu_B, Matrix.one_mul]
        _ = (B t)⁻¹ * (B t * ((A t)⁻¹)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = (B t)⁻¹ := by rw [h1, Matrix.mul_one]
    have hBinv2 : B t * (B t)⁻¹ = 1 := Matrix.mul_nonsing_inv (B t) hu_B
    rw [Matrix.mem_unitaryGroup_iff]
    change C t * star (C t) = 1
    rw [Matrix.star_eq_conjTranspose]
    dsimp only [C]
    rw [Matrix.conjTranspose_mul, hBct, hinv_ct]
    calc B t * (A t)⁻¹ * ((B t)⁻¹ * A t)
        = B t * ((A t)⁻¹ * (B t)⁻¹) * A t := by simp only [Matrix.mul_assoc]
      _ = B t * ((B t * A t)⁻¹) * A t := by rw [Matrix.mul_inv_rev]
      _ = B t * ((A t * B t)⁻¹) * A t := by rw [hcomm]
      _ = B t * ((B t)⁻¹ * (A t)⁻¹) * A t := by rw [Matrix.mul_inv_rev]
      _ = (B t * (B t)⁻¹) * ((A t)⁻¹ * A t) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBinv2, hmul2, Matrix.mul_one]
  · intro i j
    set D : Matrix (Fin N) (Fin N) ℂ := fun a b ↦ deriv (fun t ↦ C t a b) 0
    have hCd_D : ∀ a b : Fin N, HasDerivAt (fun t ↦ C t a b) (D a b) 0 :=
      fun a b ↦ (hC_diff0 a b).hasDerivAt
    have hprod_ev : ∀ᶠ t in nhds (0 : ℝ), (A t * C t) i j = (B t) i j := by
      filter_upwards [hdet_ev] with t hdet
      have hmul1 : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv (A t) (Ne.isUnit hdet)
      have hcomm := hcomm_AB t
      have heq : A t * C t = B t := by
        calc A t * C t
            = (A t * B t) * (A t)⁻¹ := by simp only [C, Matrix.mul_assoc]
          _ = (B t * A t) * (A t)⁻¹ := by rw [hcomm]
          _ = B t * (A t * (A t)⁻¹) := by simp only [Matrix.mul_assoc]
          _ = B t := by rw [hmul1, Matrix.mul_one]
      exact congr_fun (congr_fun heq i) j
    have hAd : ∀ a b : Fin N, HasDerivAt (fun t ↦ A t a b) (-X a b) 0 := fun a b ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 : Matrix (Fin N) (Fin N) ℂ) a b - (t : ℂ) * X a b)
          (0 - (1 : ℂ) * X a b) 0 :=
        (hasDerivAt_const (0 : ℝ) _).sub (Complex.ofRealCLM.hasDerivAt.mul_const (X a b))
      simpa only [A, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, zero_sub, one_mul] using h1
    have hBd : ∀ a b : Fin N, HasDerivAt (fun t ↦ B t a b) (X a b) 0 := fun a b ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 : Matrix (Fin N) (Fin N) ℂ) a b + (t : ℂ) * X a b)
          (0 + (1 : ℂ) * X a b) 0 :=
        (hasDerivAt_const (0 : ℝ) _).add (Complex.ofRealCLM.hasDerivAt.mul_const (X a b))
      simpa only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_add, one_mul] using h1
    have hACd : HasDerivAt (fun t ↦ (A t * C t) i j) (-X i j + D i j) 0 := by
      have hsum : HasDerivAt (fun t ↦ ∑ k : Fin N, A t i k * C t k j)
          (∑ k : Fin N, (-X i k * C 0 k j + A 0 i k * D k j)) 0 :=
        HasDerivAt.fun_sum fun k _ ↦ (hAd i k).mul (hCd_D k j)
      have hC0' : C 0 = 1 := by simp [C, A, B]
      have hA0' : A 0 = 1 := by simp [A]
      simpa [Matrix.mul_apply, hC0', hA0', Matrix.one_apply, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.sum_ite_eq'] using hsum
    have hACd' : HasDerivAt (fun t ↦ (A t * C t) i j) (X i j) 0 :=
      (hBd i j).congr_of_eventuallyEq hprod_ev
    have heq_deriv := hACd.unique hACd'
    have hDij : D i j = (2 : ℂ) * X i j := by
      calc D i j = -X i j + D i j + X i j := by ring
        _ = X i j + X i j := by rw [heq_deriv]
        _ = (2 : ℂ) * X i j := by ring
    rw [← hDij]
    exact hCd_D i j

/-- Cayley transform curve `C(t) = (1 + t X)(1 - t X)⁻¹` for a skew-Hermitian matrix `X`:
stays in `Matrix.unitaryGroup (Fin N) ℂ` near `t = 0`, satisfies `C(0) = 1`, is continuous at `0`,
and has derivative `2 X` at `t = 0`. -/
lemma exists_cayley_unitary_curve {N : ℕ}
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : Xᴴ = -X) :
    ∃ C : ℝ → Matrix (Fin N) (Fin N) ℂ,
      C 0 = 1 ∧
      ContinuousAt C 0 ∧
      (∀ᶠ t in nhds (0 : ℝ), C t ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
      (∀ i j : Fin N, HasDerivAt (fun t ↦ C t i j) ((2 : ℂ) * X i j) 0) := by
  obtain ⟨h0, hc, _, hu, hd⟩ := cayleyMat_spec hX
  exact ⟨cayleyMat X, h0, hc, hu, hd⟩

/-- Directional derivative of `lam ↦ F(λ, U_A, U_B)` along `w : Fin N → ℝ` at an interior point
`0 < lam j`. -/
lemma hasDerivAt_schmidtEnergyObj_lambda {N : ℕ}
    (KA KB : Matrix (Fin N) (Fin N) ℂ) {lam : Fin N → ℝ} (hlam_pos : ∀ j : Fin N, 0 < lam j)
    (UA UB : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ schmidtEnergyObj KA KB (lam + t • w) UA UB)
      (∑ j : Fin N, euclidGradLambda KA KB lam UA UB j * w j) 0 := by
  let c : Fin N → Fin N → ℝ := fun i j ↦ (rotatedObs UA KA i j * rotatedObs UB KB j i).re
  have hsqrt_d : ∀ i : Fin N,
      HasDerivAt (fun t : ℝ ↦ Real.sqrt ((lam + t • w) i))
        (w i * (1 / (2 * Real.sqrt (lam i)))) 0 := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ ↦ lam i + t * w i) (w i) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (lam i)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (w i))
    have hcomp := hlin.sqrt (by simpa using (hlam_pos i).ne')
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, mul_zero, add_zero,
      div_eq_mul_inv, one_div, one_mul, mul_comm] using hcomp
  have hsum_d : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N,
        Real.sqrt ((lam + t • w) i) * Real.sqrt ((lam + t • w) j) * c i j)
      (∑ i : Fin N, ∑ j : Fin N,
        ((w i * (1 / (2 * Real.sqrt (lam i)))) * Real.sqrt (lam j) +
          Real.sqrt (lam i) * (w j * (1 / (2 * Real.sqrt (lam j))))) * c i j) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    have hprod := (hsqrt_d i).mul (hsqrt_d j)
    simpa only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] using
      hprod.mul_const (c i j)
  have hgrad_sum :
      (∑ i : Fin N, ∑ j : Fin N,
        ((w i * (1 / (2 * Real.sqrt (lam i)))) * Real.sqrt (lam j) +
          Real.sqrt (lam i) * (w j * (1 / (2 * Real.sqrt (lam j))))) * c i j) =
        ∑ j : Fin N, euclidGradLambda KA KB lam UA UB j * w j := by
    simp only [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin N, ∑ j : Fin N,
        (w i * (1 / (2 * Real.sqrt (lam i)))) * Real.sqrt (lam j) * c i j) =
        ∑ i : Fin N, (1 / (2 * Real.sqrt (lam i))) *
          ((rotatedObs UA KA * sqrtDiag lam * rotatedObs UB KB) i i).re * w i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [diag_re_mul_sqrtDiag_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; ring
    have h2 : (∑ i : Fin N, ∑ j : Fin N,
        Real.sqrt (lam i) * (w j * (1 / (2 * Real.sqrt (lam j)))) * c i j) =
        ∑ j : Fin N, (1 / (2 * Real.sqrt (lam j))) *
          ((rotatedObs UB KB * sqrtDiag lam * rotatedObs UA KA) j j).re * w j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrow : ((rotatedObs UB KB * sqrtDiag lam * rotatedObs UA KA) j j).re =
          ∑ i : Fin N, Real.sqrt (lam i) * c i j := by
        rw [diag_re_mul_sqrtDiag_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [c]; rw [mul_comm (rotatedObs UB KB j i)]
      rw [hrow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [euclidGradLambda_def, Matrix.add_apply, Complex.add_re]
    ring
  rw [← hgrad_sum]
  simpa only [schmidtEnergyObj_eq_sum_sqrt] using hsum_d

/-- First-order necessary condition at a local maximum of a differentiable function `ℝ → ℝ`. -/
lemma hasDerivAt_eq_zero_of_isLocalMax {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d 0) (hmax : ∀ᶠ t : ℝ in nhds 0, f t ≤ f 0) : d = 0 := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hle : d ≤ 0 := by
    have hioi : Filter.Tendsto (slope f 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds d) :=
      hslope.mono_left (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hx.out)
    refine le_of_tendsto hioi ?_
    filter_upwards [nhdsWithin_le_nhds hmax, self_mem_nhdsWithin] with t ht (ht0 : t ∈ Set.Ioi 0)
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) ht0.out.le
  have hge : 0 ≤ d := by
    have hiio : Filter.Tendsto (slope f 0) (nhdsWithin 0 (Set.Iio 0)) (nhds d) :=
      hslope.mono_left (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Iio (0 : ℝ)) ↦ ne_of_lt hx.out)
    refine ge_of_tendsto hiio ?_
    filter_upwards [nhdsWithin_le_nhds hmax, self_mem_nhdsWithin] with t ht (ht0 : t ∈ Set.Iio 0)
    rw [slope_def_field, sub_zero]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr ht) ht0.out.le
  exact le_antisymm hle hge

/-- Unitary stationarity at a local maximizer `UA` of `U ↦ F(λ, U, U_B)` on `U(N)`. -/
lemma unitary_stationarity_of_local_max {N : ℕ}
    {KA KB : Matrix (Fin N) (Fin N) ℂ} (hKA : KA.IsHermitian) (hKB : KB.IsHermitian)
    (lam : Fin N → ℝ) (UA UB : Matrix.unitaryGroup (Fin N) ℂ)
    (hmax_UA : ∀ᶠ U : Matrix.unitaryGroup (Fin N) ℂ in nhds UA,
      schmidtEnergyObj KA KB lam U.1 UB.1 ≤ schmidtEnergyObj KA KB lam UA.1 UB.1) :
    riemannianGradUnitary UA.1 (euclidGradUA KA KB lam UA.1 UB.1) = 0 := by
  classical
  set X := skewMatrix (UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB.1)
  have hX : Xᴴ = -X := by
    simp only [X, skewMatrix_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofNat,
      map_div₀, map_one, smul_sub, neg_sub]
  obtain ⟨C, hC0, hCcont, hCu, hCd⟩ := exists_cayley_unitary_curve hX
  let curve : ℝ → Matrix.unitaryGroup (Fin N) ℂ := fun t ↦
    if ht : C t ∈ Matrix.unitaryGroup (Fin N) ℂ then
      ⟨UA.1 * C t, mul_mem UA.2 ht⟩
    else UA
  have hcurve_tendsto : Filter.Tendsto curve (nhds 0) (nhds UA) := by
    refine tendsto_subtype_rng.mpr ?_
    have hcont_prod : Filter.Tendsto (fun t : ℝ ↦ UA.1 * C t) (nhds 0) (nhds UA.1) := by
      have h0 : UA.1 * C 0 = UA.1 := by simp [hC0]
      simpa only [h0] using (tendsto_const_nhds (x := UA.1)).mul hCcont.tendsto
    refine hcont_prod.congr' ?_
    filter_upwards [hCu] with t ht
    simp only [curve, ht, ↓reduceDIte]
  have hlocal_t : ∀ᶠ t : ℝ in nhds 0,
      schmidtEnergyObj KA KB lam (UA.1 * C t) UB.1 ≤
        schmidtEnergyObj KA KB lam (UA.1 * C 0) UB.1 := by
    filter_upwards [hcurve_tendsto.eventually hmax_UA, hCu] with t ht_max ht_u
    have h1 : (curve t).1 = UA.1 * C t := by
      simp only [curve, ht_u, ↓reduceDIte]
    simpa only [h1, hC0, Matrix.mul_one] using ht_max
  have hd := hasDerivAt_schmidtEnergyObj_UA_curve hKA hKB lam UA.1 UB.1 X hC0 hCd
  have hderiv0 : ((Matrix.trace ((UA.1 * ((2 : ℂ) • X))ᴴ *
      euclidGradUA KA KB lam UA.1 UB.1)).re) = 0 :=
    hasDerivAt_eq_zero_of_isLocalMax hd hlocal_t
  have htr_norm : (Matrix.trace (Xᴴ * X)).re = 0 := by
    have hG_eq : UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB.1 =
        X + ((1 / 2 : ℂ) • (UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB.1 +
          (UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB.1)ᴴ)) := by
      ext i j
      simp [X, skewMatrix_def]
      ring
    have horth : (Matrix.trace (Xᴴ * (UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB.1))).re = 0 := by
      have hm : (UA.1 * ((2 : ℂ) • X))ᴴ * euclidGradUA KA KB lam UA.1 UB.1 =
          (2 : ℂ) • (Xᴴ * (UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB.1)) := by
        simp only [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          Complex.star_def, Complex.conj_ofNat, Matrix.smul_mul, Matrix.mul_assoc]
      rw [hm, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero] at hderiv0
      linarith
    have hsym_orth :
        (Matrix.trace (Xᴴ * ((1 / 2 : ℂ) • (UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB.1 +
          (UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB.1)ᴴ)))).re = 0 := by
      set S := (1 / 2 : ℂ) • (UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB.1 +
        (UA.1ᴴ * euclidGradUA KA KB lam UA.1 UB.1)ᴴ)
      have hS : Sᴴ = S := by
        simp only [S, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofNat,
          map_div₀, map_one, add_comm]
      have hconj : Matrix.trace (Xᴴ * S) = -star (Matrix.trace (Xᴴ * S)) := by
        calc Matrix.trace (Xᴴ * S)
            = Matrix.trace (S * Xᴴ) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((X * Sᴴ)ᴴ) := by simp [Matrix.conjTranspose_mul]
          _ = star (Matrix.trace (X * Sᴴ)) := Matrix.trace_conjTranspose _
          _ = star (Matrix.trace ((-Xᴴ) * S)) := by
              have hX' : X = -Xᴴ := by rw [hX, neg_neg]
              rw [hS, ← hX']
          _ = -star (Matrix.trace (Xᴴ * S)) := by simp [Matrix.trace_neg]
      have hre_eq := congr_arg Complex.re hconj
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre_eq
      linarith
    rw [hG_eq, Matrix.mul_add, Matrix.trace_add, Complex.add_re] at horth
    linarith
  have hX0 : X = 0 := by
    ext i j
    have hsum : ∑ a : Fin N, ∑ b : Fin N, Complex.normSq (X a b) = 0 := by
      have htr_eq : (Matrix.trace (Xᴴ * X)).re =
          ∑ a : Fin N, ∑ b : Fin N, Complex.normSq (X b a) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [Finset.sum_comm] at htr_eq
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ Complex.normSq_nonneg _)).mp hsum i (Finset.mem_univ i)
    have h0' := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦
      Complex.normSq_nonneg _)).mp h0 j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp h0'
  rw [riemannianGradUnitary_def]
  change UA.1 * X = 0
  rw [hX0, Matrix.mul_zero]

end Papers.arxiv_2601_19126
