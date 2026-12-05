module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osvaldo Angtuncio Hernández, Oscar
   Peralta, "Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes
   with Rational Jumps", arXiv:2604.08889v1, https://arxiv.org/abs/2604.08889. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MatrixExponentialExt
public import Papers.arxiv_2604_08889.Defs

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# From Rational Laplace–Stieltjes Transforms to Matrix-Exponential Representations

This module formalizes Section 3 (`eq:companion_S`–`eq:psi_ME_final`) of Angtuncio Hernández and
Peralta, *Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes with
Rational Jumps* (arXiv:2604.08889v1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_08889.companionMatrix`, `companionClosing`, `companionPowerVec`:
  the companion matrix `S` (`eq:companion_S`), closing vector `s = e_p` (`eq:s_vector`), and
  monomial power vector `(1, θ, …, θ^{p-1})`.
* `Papers.arxiv_2604_08889.det_smul_one_sub_companionMatrix`, `charpoly_companionMatrix`,
  `adjugate_smul_one_sub_companionMatrix_mulVec_closing`, `matrixExpLST_companionMatrix`:
  characteristic polynomial by first-column expansion, adjugate last column, and exact equality
  `b ⬝ᵥ ((θ • 1 - S)⁻¹ *ᵥ s) = rationalLST a b θ` (`eq:companion_LST`).
* `Papers.arxiv_2604_08889.isMatrixExponentialRep_companionMatrix`,
  `measure_eq_matrixExpMeasure_companionMatrix`, `companion_density_eq_of_isRationalLST`:
  companion matrix-exponential representation and uniqueness of measure and continuous density
  (`eq:companion_density`).
* `Papers.arxiv_2604_08889.companionMatrixInv`, `standardizeMatrix`, `standardizedAlpha`,
  `standardizedMatrix`, `standardizedClosing`: explicit inverse `S⁻¹` (`eq:S_inverse`),
  similarity matrix `M` (`eq:M_matrix`), and standardized parameters `(α, T, t)` (`eq:phlike_rep`).
* `Papers.arxiv_2604_08889.matrixExpDensity_standardized_eq`,
  `matrixExpSurvival_standardized_eq`, `integral_Ioi_companion_density_eq_standardized_survival`,
  `isStandardizedMatrixExponentialRep_of_companion`, `standardizedRep_of_similarity`,
  `compoundPoissonPsi_eq_meLaplaceExponent_standardized`: density and survival invariance
  (`eqnDensityOfME`, `eqnSurvivalOfME`), general similarity standardization, and unkilled Laplace
  exponent identity (`eq:psi_ME_final`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Polynomial Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2604_08889

/-! ### 1. The Companion Representation (Section 3.1) -/

section CompanionRepresentation

/-- Companion matrix `S` (`eq:companion_S`) associated with denominator coefficients
`a : Fin p → ℝ` (`a 0 = a_1, …, a (p - 1) = a_p`): superdiagonal entries equal `1` and the last
row is `(-a_p, -a_{p-1}, …, -a_1)`. -/
def companionMatrix {p : ℕ} (a : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦
    if _ : i.val + 1 < p then
      if j.val = i.val + 1 then 1 else 0
    else
      -a ⟨p - 1 - j.val, by have := j.isLt; omega⟩

theorem companionMatrix_def {p : ℕ} (a : Fin p → ℝ) :
    companionMatrix a =
      fun i j ↦
        if _ : i.val + 1 < p then
          if j.val = i.val + 1 then 1 else 0
        else
          -a ⟨p - 1 - j.val, by have := j.isLt; omega⟩ := by rfl

/-- Entry formula for `companionMatrix a` on non-final rows (`i.val + 1 < p`). -/
@[simp]
theorem companionMatrix_apply_of_lt {p : ℕ} (a : Fin p → ℝ) {i : Fin p} (hi : i.val + 1 < p)
    (j : Fin p) :
    companionMatrix a i j = if j.val = i.val + 1 then 1 else 0 := by
  simp [companionMatrix_def, hi]

/-- Entry formula for `companionMatrix a` on the final row (`i.val + 1 = p`). -/
@[simp]
theorem companionMatrix_apply_last {p : ℕ} (a : Fin p → ℝ) {i : Fin p} (hi : i.val + 1 = p)
    (j : Fin p) :
    companionMatrix a i j = -a ⟨p - 1 - j.val, by have := j.isLt; omega⟩ := by
  have hnot : ¬ i.val + 1 < p := by omega
  simp [companionMatrix_def, hnot]

/-- Companion closing vector `s = (0, …, 0, 1)ᵀ` (`eq:s_vector`). -/
def companionClosing (p : ℕ) : Fin p → ℝ :=
  fun i ↦ if i.val + 1 = p then 1 else 0

theorem companionClosing_def (p : ℕ) :
    companionClosing p = fun i ↦ if i.val + 1 = p then 1 else 0 := by rfl

@[simp, grind =]
theorem companionClosing_apply (p : ℕ) (i : Fin p) :
    companionClosing p i = if i.val + 1 = p then 1 else 0 := by rfl

/-- On non-final coordinates (`i.val + 1 < p`), `companionClosing p i = 0`. -/
theorem companionClosing_of_lt {p : ℕ} {i : Fin p} (hi : i.val + 1 < p) :
    companionClosing p i = 0 := by
  have hne : i.val + 1 ≠ p := by omega
  simp [companionClosing_apply, hne]

/-- On the final coordinate (`0 < p`), `companionClosing p ⟨p - 1, _⟩ = 1`. -/
theorem companionClosing_last {p : ℕ} (hp : 0 < p) :
    companionClosing p ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ = 1 := by
  simp [companionClosing_apply]
  omega

/-- Monomial power vector `v(θ) = (1, θ, …, θ^{p-1})` on `Fin p`. -/
def companionPowerVec (p : ℕ) (θ : ℝ) : Fin p → ℝ :=
  fun j ↦ θ ^ (j : ℕ)

theorem companionPowerVec_def (p : ℕ) (θ : ℝ) :
    companionPowerVec p θ = fun j : Fin p ↦ θ ^ (j : ℕ) := by rfl

@[simp, grind =]
theorem companionPowerVec_apply (p : ℕ) (θ : ℝ) (j : Fin p) :
    companionPowerVec p θ j = θ ^ (j : ℕ) := by rfl

private lemma det_submatrix_last_succ_companion {n : ℕ} (a : Fin (n + 1) → ℝ) (θ : ℝ) :
    ((θ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - companionMatrix a).submatrix
      (Fin.last n).succAbove Fin.succ).det = (-1 : ℝ) ^ n := by
  let B : Matrix (Fin n) (Fin n) ℝ :=
    (θ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - companionMatrix a).submatrix
      (Fin.last n).succAbove Fin.succ
  have htri : Bᵀ.BlockTriangular id := by
    intro r c hcr
    change B c r = 0
    have hne : c.castSucc ≠ r.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      have : c.val < r.val := hcr
      omega
    have hne_rc : r.val ≠ c.val := by
      have : c.val < r.val := hcr
      omega
    simp [B, Matrix.submatrix_apply, Fin.succAbove_last, Matrix.one_apply_ne hne, hne_rc]
  have hdiag : ∀ r : Fin n, B r r = -1 := fun r ↦ by
    have hne : r.castSucc ≠ r.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    simp [B, Matrix.submatrix_apply, Fin.succAbove_last, Matrix.one_apply_ne hne]
  change B.det = (-1 : ℝ) ^ n
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

private lemma submatrix_succ_succ_companion {n : ℕ} (a : Fin (n + 1) → ℝ) (θ : ℝ) :
    (θ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - companionMatrix a).submatrix
        Fin.succ Fin.succ =
      θ • (1 : Matrix (Fin n) (Fin n) ℝ) - companionMatrix (fun k : Fin n ↦ a k.castSucc) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply]
  have hone : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i.succ j.succ =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Fin.succ_injective _ |>.ne hij)]
  rw [hone]
  congr 1
  by_cases hi : i.val + 1 < n
  · have hi' : i.succ.val + 1 < n + 1 := by simp [hi]
    rw [companionMatrix_apply_of_lt a hi', companionMatrix_apply_of_lt _ hi]
    simp only [Fin.val_succ, add_left_inj]
  · have hi_eq : i.val + 1 = n := by omega
    have hi'_eq : i.succ.val + 1 = n + 1 := by simp [hi_eq]
    rw [companionMatrix_apply_last a hi'_eq, companionMatrix_apply_last _ hi_eq]
    congr 2
    ext
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega

/-- Determinant identity `det(θ I - S) = θ^p + a_1 θ^{p-1} + ⋯ + a_p` (`paperScaleFunctionsME.tex`
L321–322), proved by induction on `p` via first-column Laplace expansion. -/
theorem det_smul_one_sub_companionMatrix :
    ∀ {p : ℕ} (a : Fin p → ℝ) (θ : ℝ),
      (θ • (1 : Matrix (Fin p) (Fin p) ℝ) - companionMatrix a).det =
        (rationalDenomPoly a).eval θ
  | 0, a, θ => by
      simp [eval_rationalDenomPoly]
  | 1, a, θ => by
      rw [Matrix.det_fin_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, companionMatrix_apply_last a (by rfl), eval_rationalDenomPoly]
      simp
  | n + 2, a, θ => by
      let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
        θ • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) - companionMatrix a
      let a' : Fin (n + 1) → ℝ := fun k ↦ a k.castSucc
      have hcol0 : A 0 0 = θ := by
        simp [A]
      have hcol_last : A (Fin.last (n + 1)) 0 = a (Fin.last (n + 1)) := by
        have hne : Fin.last (n + 1) ≠ (0 : Fin (n + 2)) := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        have hlast : (Fin.last (n + 1)).val + 1 = n + 2 := by simp
        simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero,
          zero_sub, companionMatrix_apply_last a hlast, neg_neg]
        congr 1
      have hcol_mid : ∀ i : Fin (n + 2), i ≠ 0 → i ≠ Fin.last (n + 1) → A i 0 = 0 := by
        intro i hi0 hilast
        have hilt : i.val + 1 < n + 2 := by
          have : i.val ≠ n + 1 := fun h ↦ hilast (Fin.ext h)
          omega
        simp [A, Matrix.one_apply_ne hi0, companionMatrix_apply_of_lt a hilt]
      have hexp : A.det =
          θ * (A.submatrix Fin.succ Fin.succ).det +
            (-1 : ℝ) ^ (n + 1) * a (Fin.last (n + 1)) *
              (A.submatrix (Fin.last (n + 1)).succAbove Fin.succ).det := by
        rw [Matrix.det_succ_column_zero A]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hcol0]
        congr 1
        rw [Fin.sum_univ_castSucc]
        have hmid_zero :
            ∑ i : Fin n,
                (-1 : ℝ) ^ (i.castSucc.succ : ℕ) * A i.castSucc.succ 0 *
                  (A.submatrix i.castSucc.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne0 : i.castSucc.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
          have hnelast : i.castSucc.succ ≠ Fin.last (n + 1) := by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
            omega
          rw [hcol_mid _ hne0 hnelast, mul_zero, zero_mul]
        rw [hmid_zero, zero_add]
        have hlast_eq : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
        rw [hlast_eq, hcol_last]
        simp
      have hsub1 : (A.submatrix Fin.succ Fin.succ).det = (rationalDenomPoly a').eval θ := by
        rw [submatrix_succ_succ_companion a θ]
        exact det_smul_one_sub_companionMatrix a' θ
      have hsub2 :
          (A.submatrix (Fin.last (n + 1)).succAbove Fin.succ).det = (-1 : ℝ) ^ (n + 1) :=
        det_submatrix_last_succ_companion a θ
      have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
        rw [← mul_pow]; norm_num
      change A.det = (rationalDenomPoly a).eval θ
      rw [hexp, hsub1, hsub2]
      calc θ * (rationalDenomPoly a').eval θ +
            (-1 : ℝ) ^ (n + 1) * a (Fin.last (n + 1)) * (-1 : ℝ) ^ (n + 1)
          = θ * (rationalDenomPoly a').eval θ + a (Fin.last (n + 1)) := by
              have hre : (-1 : ℝ) ^ (n + 1) * a (Fin.last (n + 1)) * (-1 : ℝ) ^ (n + 1) =
                  ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) * a (Fin.last (n + 1)) := by ring
              rw [hre, hsign, one_mul]
        _ = (rationalDenomPoly a).eval θ := by
              rw [eval_rationalDenomPoly, eval_rationalDenomPoly,
                Fin.sum_univ_castSucc (n := n + 1)]
              have hpow : θ * θ ^ (n + 1) = θ ^ (n + 2) := by ring
              have hlast_term :
                  a (Fin.last (n + 1)) * θ ^ (n + 2 - 1 - (Fin.last (n + 1) : ℕ)) =
                    a (Fin.last (n + 1)) := by
                simp
              rw [hlast_term, mul_add, hpow, Finset.mul_sum, add_assoc]
              congr 1
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hexp_eq : n + 2 - 1 - (j.castSucc : ℕ) = (n + 1 - 1 - (j : ℕ)) + 1 := by
                simp only [Fin.val_castSucc]; omega
              rw [hexp_eq, pow_succ']
              dsimp only [a']
              ring

/-- The characteristic polynomial of `companionMatrix a` equals `rationalDenomPoly a`. -/
theorem charpoly_companionMatrix {p : ℕ} (a : Fin p → ℝ) :
    (companionMatrix a).charpoly = rationalDenomPoly a := by
  refine Polynomial.funext fun (θ : ℝ) ↦ ?_
  have heval : (companionMatrix a).charpoly.eval θ =
      (θ • (1 : Matrix (Fin p) (Fin p) ℝ) - companionMatrix a).det := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [heval, det_smul_one_sub_companionMatrix]

/-- Companion linear system `(θ I - S) v(θ) = Q(θ) s`. -/
theorem smul_one_sub_companionMatrix_mulVec_powerVec {p : ℕ} (a : Fin p → ℝ) (θ : ℝ) :
    (θ • (1 : Matrix (Fin p) (Fin p) ℝ) - companionMatrix a) *ᵥ companionPowerVec p θ =
      (rationalDenomPoly a).eval θ • companionClosing p := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, companionPowerVec_apply, Matrix.mulVec,
    dotProduct]
  by_cases hi : i.val + 1 < p
  · rw [companionClosing_of_lt hi, mul_zero]
    have hsum :
        ∑ j : Fin p, companionMatrix a i j * θ ^ (j : ℕ) = θ ^ (i.val + 1) := by
      rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
      · simp [companionMatrix_apply_of_lt a hi]
      · intro j _ hj
        have hne : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h)
        simp [companionMatrix_apply_of_lt a hi, hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum, pow_succ', sub_self]
  · have hi_eq : i.val + 1 = p := by omega
    rw [companionClosing_apply]
    simp only [hi_eq, ite_true, mul_one, eval_rationalDenomPoly]
    have hsum :
        ∑ j : Fin p, companionMatrix a i j * θ ^ (j : ℕ) =
          -(∑ j : Fin p, a j * θ ^ (p - 1 - (j : ℕ))) := by
      simp_rw [companionMatrix_apply_last a hi_eq, neg_mul, Finset.sum_neg_distrib]
      congr 1
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (Equiv.sum_comp (Fin.revPerm (n := p))
          (fun j : Fin p ↦ a j * θ ^ (p - 1 - (j : ℕ))))
      have hrev : p - 1 - (Fin.rev j : ℕ) = (j : ℕ) := by
        simp only [Fin.val_rev]; omega
      simp only [Fin.revPerm_apply, hrev]
      congr 2
      ext
      simp only [Fin.val_rev]
      omega
    rw [hsum, sub_neg_eq_add]
    have hp_eq : (i : ℕ) + 1 = p := hi_eq
    rw [← pow_succ', hp_eq]

private lemma charmatrix_companionMatrix_mulVec_powerPoly {p : ℕ} (a : Fin p → ℝ) :
    ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin p) (Fin p) ℝ[X]) -
        (companionMatrix a).map Polynomial.C) *ᵥ
      (fun j : Fin p ↦ (Polynomial.X : ℝ[X]) ^ (j : ℕ)) =
      rationalDenomPoly a • (fun i : Fin p ↦ if i.val + 1 = p then (1 : ℝ[X]) else 0) := by
  funext i
  refine Polynomial.funext fun (θ : ℝ) ↦ ?_
  have h1 := congr_fun (smul_one_sub_companionMatrix_mulVec_powerVec a θ) i
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Pi.smul_apply, smul_eq_mul, companionPowerVec_apply, companionClosing_apply] at h1 ⊢
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_sub, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    Polynomial.eval_C]
  have h1_eval :
      ∀ j : Fin p,
        θ * ((1 : Matrix (Fin p) (Fin p) ℝ[X]) i j).eval θ =
          θ * (1 : Matrix (Fin p) (Fin p) ℝ) i j := fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  simp_rw [h1_eval]
  rw [h1]
  by_cases hi : i.val + 1 = p <;> simp [hi]

/-- Polynomial adjugate last-column identity: the last column of
`adjugate (X • 1 - (companionMatrix a).map C)` is `(1, X, …, X^{p-1})`. -/
theorem adjugate_charmatrix_companionMatrix_mulVec_closing {p : ℕ} (a : Fin p → ℝ) :
    Matrix.adjugate
        ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin p) (Fin p) ℝ[X]) -
          (companionMatrix a).map Polynomial.C) *ᵥ
      (fun i : Fin p ↦ if i.val + 1 = p then (1 : ℝ[X]) else 0) =
      fun j : Fin p ↦ (Polynomial.X : ℝ[X]) ^ (j : ℕ) := by
  let M : Matrix (Fin p) (Fin p) ℝ[X] :=
    (Polynomial.X : ℝ[X]) • (1 : Matrix (Fin p) (Fin p) ℝ[X]) -
      (companionMatrix a).map Polynomial.C
  let v : Fin p → ℝ[X] := fun j ↦ (Polynomial.X : ℝ[X]) ^ (j : ℕ)
  let s : Fin p → ℝ[X] := fun i ↦ if i.val + 1 = p then (1 : ℝ[X]) else 0
  have hdet : M.det = rationalDenomPoly a := by
    have hcm : M = (companionMatrix a).charmatrix := by
      ext i j; by_cases hij : i = j <;> simp [M, hij]
    rw [hcm, ← Matrix.charpoly, charpoly_companionMatrix]
  have hmul : rationalDenomPoly a • (M.adjugate *ᵥ s) = rationalDenomPoly a • v := by
    calc rationalDenomPoly a • (M.adjugate *ᵥ s)
        = M.adjugate *ᵥ (rationalDenomPoly a • s) := (Matrix.mulVec_smul _ _ _).symm
      _ = M.adjugate *ᵥ (M *ᵥ v) := by rw [← charmatrix_companionMatrix_mulVec_powerPoly a]
      _ = (M.adjugate * M) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = (M.det • (1 : Matrix (Fin p) (Fin p) ℝ[X])) *ᵥ v := by rw [Matrix.adjugate_mul]
      _ = rationalDenomPoly a • v := by rw [hdet, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext j
  have hj := congr_fun hmul j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  exact mul_left_cancel₀ (monic_rationalDenomPoly a).ne_zero hj

/-- Adjugate last-column identity for `θ • 1 - companionMatrix a` (`paperScaleFunctionsME.tex`
L342): `(θ • 1 - S).adjugate *ᵥ s = (1, θ, …, θ^{p-1})` for every `θ : ℝ`. -/
theorem adjugate_smul_one_sub_companionMatrix_mulVec_closing {p : ℕ} (a : Fin p → ℝ) (θ : ℝ) :
    (θ • (1 : Matrix (Fin p) (Fin p) ℝ) - companionMatrix a).adjugate *ᵥ companionClosing p =
      companionPowerVec p θ := by
  have hmap : (Polynomial.evalRingHom θ).mapMatrix
      ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin p) (Fin p) ℝ[X]) -
        (companionMatrix a).map Polynomial.C) =
      θ • (1 : Matrix (Fin p) (Fin p) ℝ) - companionMatrix a := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hadj : ∀ i j : Fin p,
      (Matrix.adjugate
        ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin p) (Fin p) ℝ[X]) -
          (companionMatrix a).map Polynomial.C) i j).eval θ =
        (θ • (1 : Matrix (Fin p) (Fin p) ℝ) - companionMatrix a).adjugate i j := fun i j ↦ by
    have hm := congr_fun (congr_fun
      ((Polynomial.evalRingHom θ).map_adjugate
        ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin p) (Fin p) ℝ[X]) -
          (companionMatrix a).map Polynomial.C)) i) j
    rwa [hmap] at hm
  ext i
  have hpoly := congr_arg (Polynomial.eval θ)
    (congr_fun (adjugate_charmatrix_companionMatrix_mulVec_closing a) i)
  simp only [Matrix.mulVec, dotProduct, companionPowerVec_apply, companionClosing_apply] at hpoly ⊢
  rw [← Polynomial.coe_evalRingHom, map_sum] at hpoly
  simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X] at hpoly
  rw [← hpoly]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hadj i j]
  by_cases hj : j.val + 1 = p <;> simp [hj]

/-- The Cramer–adjugate numerator polynomial of `(b, companionMatrix a, companionClosing p)` equals
`rationalNumerPoly b`. -/
theorem matrixExpLSTNumer_companionMatrix {p : ℕ} (a b : Fin p → ℝ) :
    matrixExpLSTNumer b (companionMatrix a) (companionClosing p) = rationalNumerPoly b := by
  rw [matrixExpLSTNumer_def, rationalNumerPoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := congr_fun (adjugate_charmatrix_companionMatrix_mulVec_closing a) i
  simp only [Matrix.mulVec, dotProduct] at hi
  rw [← hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.val + 1 = p <;> simp [companionClosing_apply, hj]

/-- Resolvent last-column formula: whenever `(rationalDenomPoly a).eval θ ≠ 0`,
`(θ • 1 - S)⁻¹ *ᵥ s = ((rationalDenomPoly a).eval θ)⁻¹ • v(θ)`. -/
theorem inv_smul_one_sub_companionMatrix_mulVec_closing {p : ℕ} (a : Fin p → ℝ) {θ : ℝ}
    (hQ : (rationalDenomPoly a).eval θ ≠ 0) :
    (θ • (1 : Matrix (Fin p) (Fin p) ℝ) - companionMatrix a)⁻¹ *ᵥ companionClosing p =
      ((rationalDenomPoly a).eval θ)⁻¹ • companionPowerVec p θ := by
  have hdet : (θ • (1 : Matrix (Fin p) (Fin p) ℝ) - companionMatrix a).det =
      (rationalDenomPoly a).eval θ := det_smul_one_sub_companionMatrix a θ
  have hunit : IsUnit (θ • (1 : Matrix (Fin p) (Fin p) ℝ) - companionMatrix a).det :=
    isUnit_iff_ne_zero.mpr (hdet ▸ hQ)
  rw [Matrix.inv_def, Ring.inverse_of_isUnit hunit, Units.val_inv_eq_inv_val,
    IsUnit.unit_spec, hdet, Matrix.smul_mulVec,
    adjugate_smul_one_sub_companionMatrix_mulVec_closing]

/-- Rational Laplace–Stieltjes transform identity (`eq:companion_LST`): whenever
`(rationalDenomPoly a).eval θ ≠ 0`, `matrixExpLST b S s θ = rationalLST a b θ`. -/
theorem matrixExpLST_companionMatrix {p : ℕ} (a b : Fin p → ℝ) {θ : ℝ}
    (hQ : (rationalDenomPoly a).eval θ ≠ 0) :
    matrixExpLST b (companionMatrix a) (companionClosing p) θ = rationalLST a b θ := by
  rw [matrixExpLST_apply, inv_smul_one_sub_companionMatrix_mulVec_closing a hQ,
    dotProduct_smul, smul_eq_mul, rationalLST_apply, eval_rationalNumerPoly, div_eq_inv_mul]
  congr 1

/-- Under `IsRationalLST p a b F`, `matrixExpLST b S s θ = rationalLST a b θ` for all `θ ≥ 0`. -/
theorem IsRationalLST.matrixExpLST_companionMatrix {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (hF : IsRationalLST p a b F) {θ : ℝ} (hθ : 0 ≤ θ) :
    matrixExpLST b (companionMatrix a) (companionClosing p) θ = rationalLST a b θ :=
  Papers.arxiv_2604_08889.matrixExpLST_companionMatrix a b (hF.eval_denom_ne_zero hθ)

/-- **Hurwitz stability of the companion matrix from `IsRationalLST`**: for any probability measure
`F` on `(0, ∞)` with coprime rational Laplace–Stieltjes transform `P(θ)/Q(θ)`, every complex root
of `Q = charpoly (companionMatrix a)` has strictly negative real part. -/
theorem IsRationalLST.isHurwitzStable_companionMatrix {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (hF : IsRationalLST p a b F) : (companionMatrix a).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, charpoly_companionMatrix]
  intro z₀ hz₀
  by_contra hle
  push Not at hle
  have hPF : IsProbabilityMeasure F := hF.isProbabilityMeasure
  let μ : Measure ℝ := F.restrict (Ioi (0 : ℝ))
  let L : ℂ → ℂ := fun z ↦ ∫ x : ℝ, Complex.exp (-z * (x : ℂ)) ∂μ
  let S : Set ℂ := {z : ℂ | 0 ≤ z.re}
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hnorm_le (z : ℂ) (hz : 0 ≤ z.re) {x : ℝ} (hx : 0 < x) :
      ‖Complex.exp (-z * (x : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre : (-z * (x : ℂ)).re = -(z.re * x) := by simp [Complex.mul_re]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hL_cont : ContinuousOn L S := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun z _ ↦ (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      (fun z hz ↦ ?_) (integrable_const 1) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hnorm_le z hz hx
    · exact ae_of_all _ fun x ↦
        (Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn
  have hL_diff : DifferentiableOn ℂ L U := by
    intro w hw
    have hr : 0 < w.re / 2 := half_pos hw
    let r : ℝ := w.re / 2
    let F' : ℂ → ℝ → ℂ := fun z x ↦ -(x : ℂ) * Complex.exp (-z * (x : ℂ))
    have hball : Metric.ball w r ∈ 𝓝 w := Metric.ball_mem_nhds w hr
    have hderiv : HasDerivAt L (∫ x : ℝ, F' w x ∂μ) w := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
        (F := fun z x ↦ Complex.exp (-z * (x : ℂ))) (F' := F') (bound := fun _ ↦ r⁻¹)
        hball ?_ ?_ ?_ ?_ (integrable_const r⁻¹) ?_).2
      · exact Filter.Eventually.of_forall fun z ↦
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      · refine Integrable.of_bound
          ((Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) 1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact hnorm_le w hw.le hx
      · exact ((Complex.continuous_ofReal.neg).mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
        have hx0 : 0 < x := hx
        have hre_gt : r < z.re := by
          have hdist : ‖z - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have habs := (Complex.abs_re_le_norm (z - w)).trans_lt hdist
          simp only [Complex.sub_re, abs_lt] at habs
          dsimp only [r] at habs ⊢
          linarith
        have hre_eq : (-z * (x : ℂ)).re = -(z.re * x) := by simp [Complex.mul_re]
        have hnormF' : ‖F' z x‖ = x * Real.exp (-(z.re * x)) := by
          simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0.le,
            Complex.norm_exp, hre_eq]
        rw [hnormF']
        have hmono : x * Real.exp (-(z.re * x)) ≤ x * Real.exp (-(r * x)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hx0.le
        refine hmono.trans ?_
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have hexp : r * x ≤ Real.exp (r * x) := by linarith [Real.add_one_le_exp (r * x)]
        calc x = r⁻¹ * (r * x) := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
          _ ≤ r⁻¹ * Real.exp (r * x) := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hr.le)
      · exact ae_of_all _ fun x z _ ↦ by
          have h1 : HasDerivAt (fun u : ℂ ↦ -u * (x : ℂ)) (-(x : ℂ)) z := by
            simpa using ((hasDerivAt_id z).neg.mul_const (x : ℂ))
          simpa [F', mul_comm] using h1.cexp
    exact hderiv.differentiableAt.differentiableWithinAt
  let g : ℂ → ℂ := fun z ↦
    L z * Polynomial.aeval z (rationalDenomPoly a) - Polynomial.aeval z (rationalNumerPoly b)
  have hQ_eq : (fun z : ℂ ↦ Polynomial.aeval z (rationalDenomPoly a)) =
      fun z ↦ ((rationalDenomPoly a).map (algebraMap ℝ ℂ)).eval z :=
    funext fun z ↦ by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hP_eq : (fun z : ℂ ↦ Polynomial.aeval z (rationalNumerPoly b)) =
      fun z ↦ ((rationalNumerPoly b).map (algebraMap ℝ ℂ)).eval z :=
    funext fun z ↦ by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
  have hg_diff : DifferentiableOn ℂ g U := by
    have hpoly : ∀ q : ℂ[X], Differentiable ℂ (fun z : ℂ ↦ q.eval z) := fun q ↦ by
      simp_rw [Polynomial.eval_eq_sum_range]
      exact Differentiable.fun_sum fun i _ ↦ (differentiable_const _).mul (differentiable_id.pow i)
    have hQ : Differentiable ℂ (fun z : ℂ ↦ Polynomial.aeval z (rationalDenomPoly a)) := by
      rw [hQ_eq]; exact hpoly _
    have hP : Differentiable ℂ (fun z : ℂ ↦ Polynomial.aeval z (rationalNumerPoly b)) := by
      rw [hP_eq]; exact hpoly _
    exact (hL_diff.mul hQ.differentiableOn).sub hP.differentiableOn
  have hg_anal : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have hg_real : ∀ θ : ℝ, 0 < θ → g (θ : ℂ) = 0 := fun θ hθ ↦ by
    have hμ_eq : μ = F := Measure.restrict_eq_self_of_ae_mem hF.ae_pos
    have hL_real : L (θ : ℂ) = ((∫ x : ℝ, Real.exp (-θ * x) ∂F : ℝ) : ℂ) := by
      simp only [L, hμ_eq]
      have hint : Integrable (fun x : ℝ ↦ Real.exp (-θ * x)) F :=
        Integrable.of_bound
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1
          (by filter_upwards [hF.ae_pos] with x hx
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_le_one_iff.mpr (by nlinarith))
      have harg : (fun x : ℝ ↦ Complex.exp (-(θ : ℂ) * (x : ℂ))) =
          fun x : ℝ ↦ Complex.ofRealCLM (Real.exp (-θ * x)) := by
        ext x; change Complex.exp (-(θ : ℂ) * (x : ℂ)) = ((Real.exp (-θ * x) : ℝ) : ℂ)
        push_cast; rfl
      rw [harg, Complex.ofRealCLM.integral_comp_comm hint]
      rfl
    have hQ_real : Polynomial.aeval (θ : ℂ) (rationalDenomPoly a) =
        (((rationalDenomPoly a).eval θ : ℝ) : ℂ) := by
      simpa [Polynomial.aeval_def] using
        (Polynomial.hom_eval₂ (rationalDenomPoly a) (RingHom.id ℝ) (algebraMap ℝ ℂ) θ).symm
    have hP_real : Polynomial.aeval (θ : ℂ) (rationalNumerPoly b) =
        (((rationalNumerPoly b).eval θ : ℝ) : ℂ) := by
      simpa [Polynomial.aeval_def] using
        (Polynomial.hom_eval₂ (rationalNumerPoly b) (RingHom.id ℝ) (algebraMap ℝ ℂ) θ).symm
    simp only [g, hL_real, hQ_real, hP_real, hF.integral_exp_neg_mul hθ.le, rationalLST_apply]
    norm_cast
    rw [div_mul_cancel₀ _ (hF.eval_denom_ne_zero hθ.le), sub_self]
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have h1_clos : (1 : ℂ) ∈ closure ({z : ℂ | g z = 0} \ {(1 : ℂ)}) := by
    let u : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hu_mem : ∀ n : ℕ, u n ∈ {z : ℂ | g z = 0} \ {(1 : ℂ)} := fun n ↦ by
      refine ⟨hg_real (1 + ((n : ℝ) + 1)⁻¹) (by positivity), ?_⟩
      intro heq
      have hre : (u n).re = (1 : ℂ).re := congr_arg Complex.re heq
      simp only [u, Complex.ofReal_re, Complex.one_re] at hre
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hu_lim : Tendsto u atTop (𝓝 (1 : ℂ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa using tendsto_const_nhds.add h0
      exact (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
    exact mem_closure_of_tendsto hu_lim (Filter.Eventually.of_forall hu_mem)
  have hg_zero_U : ∀ z ∈ U, g z = 0 :=
    hg_anal.eqOn_zero_of_preconnected_of_mem_closure hU_conn h1_mem h1_clos
  have hg_cont : ContinuousOn g S := by
    have hQ : Continuous (fun z : ℂ ↦ Polynomial.aeval z (rationalDenomPoly a)) := by
      rw [hQ_eq]; exact ((rationalDenomPoly a).map (algebraMap ℝ ℂ)).continuous
    have hP : Continuous (fun z : ℂ ↦ Polynomial.aeval z (rationalNumerPoly b)) := by
      rw [hP_eq]; exact ((rationalNumerPoly b).map (algebraMap ℝ ℂ)).continuous
    exact (hL_cont.mul hQ.continuousOn).sub hP.continuousOn
  have hg_z0 : g z₀ = 0 := by
    let v : ℕ → ℂ := fun n ↦ z₀ + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hv_U : ∀ n : ℕ, v n ∈ U := fun n ↦ by
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      change 0 < (v n).re
      simp only [v, Complex.add_re, Complex.ofReal_re]; linarith
    have hv_S : ∀ n : ℕ, v n ∈ S := fun n ↦ by
      have hlt : 0 < (v n).re := hv_U n
      exact hlt.le
    have hv_lim : Tendsto v atTop (𝓝[S] z₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall hv_S)
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h0
      simpa [v] using tendsto_const_nhds.add hc
    have hgv_lim : Tendsto (fun n ↦ g (v n)) atTop (𝓝 (g z₀)) :=
      (hg_cont z₀ hle).tendsto.comp hv_lim
    have hgv_zero : (fun n ↦ g (v n)) = fun _ ↦ (0 : ℂ) := funext fun n ↦ hg_zero_U (v n) (hv_U n)
    rw [hgv_zero] at hgv_lim
    exact tendsto_nhds_unique hgv_lim tendsto_const_nhds
  have hP0 : Polynomial.aeval z₀ (rationalNumerPoly b) = 0 := by
    simp only [g, hz₀, mul_zero, zero_sub, neg_eq_zero] at hg_z0
    exact hg_z0
  obtain ⟨u, v, huv⟩ := hF.isCoprime
  have h1 := congr_arg (Polynomial.aeval z₀) huv
  simp only [map_add, map_mul, map_one, hP0, hz₀, mul_zero, add_zero] at h1
  exact zero_ne_one h1

/-- **Nonnegativity of the companion density from `IsRationalLST`**: for any probability measure
`F` on `(0, ∞)` with coprime rational Laplace–Stieltjes transform `(a, b)`, the companion matrix
density `matrixExpDensity b (companionMatrix a) (companionClosing p)` is nonnegative on
`(0, ∞)`. -/
theorem IsRationalLST.matrixExpDensity_companionMatrix_nonneg {p : ℕ} {a b : Fin p → ℝ}
    {F : Measure ℝ} (hF : IsRationalLST p a b F) {x : ℝ} (hx : 0 < x) :
    0 ≤ matrixExpDensity b (companionMatrix a) (companionClosing p) x := by
  have hH : (companionMatrix a).IsHurwitzStable := hF.isHurwitzStable_companionMatrix
  have hPF : IsProbabilityMeasure F := hF.isProbabilityMeasure
  let S := companionMatrix a
  let s := companionClosing p
  let f : ℝ → ℝ := matrixExpDensity b S s
  let volPos : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let fPos : ℝ → ℝ := fun y ↦ max (f y) 0
  let fNeg : ℝ → ℝ := fun y ↦ max (-f y) 0
  have hf_meas : Measurable f := measurable_matrixExpDensity b S s
  have hfPos_meas : Measurable fPos := hf_meas.max measurable_const
  have hfNeg_meas : Measurable fNeg := hf_meas.neg.max measurable_const
  have hf_int : Integrable f volPos := by
    have h0 := integrableOn_exp_neg_mul_matrixExp_Ioi b hH s le_rfl
    refine h0.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    have hy0 : 0 < y := hy
    dsimp only [f, S, s]
    rw [matrixExpDensity_of_pos _ _ _ hy0]
    simp
  have hfPos_int : Integrable fPos volPos :=
    hf_int.norm.mono' hfPos_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hfNeg_int : Integrable fNeg volPos :=
    hf_int.norm.mono' hfNeg_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  let νPos : Measure ℝ := volPos.withDensity (fun y ↦ ENNReal.ofReal (fPos y))
  let νNeg : Measure ℝ := volPos.withDensity (fun y ↦ ENNReal.ofReal (fNeg y))
  have hfinPos : IsFiniteMeasure νPos := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfPos_int (ae_of_all _ fun y ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top
  have hfinNeg : IsFiniteMeasure νNeg := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfNeg_int (ae_of_all _ fun y ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top
  have haePos : ∀ᵐ y ∂νPos, 0 < y := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ 0 < y} = Iic 0 := by ext y; simp
    rw [hset, withDensity_apply _ measurableSet_Iic]
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) := Set.Iic_disjoint_Ioi le_rfl
    simp [volPos, Measure.restrict_restrict measurableSet_Iic, hdisj.inter_eq]
  have haeNeg : ∀ᵐ y ∂νNeg, 0 < y := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ 0 < y} = Iic 0 := by ext y; simp
    rw [hset, withDensity_apply _ measurableSet_Iic]
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) := Set.Iic_disjoint_Ioi le_rfl
    simp [volPos, Measure.restrict_restrict measurableSet_Iic, hdisj.inter_eq]
  let μ₁ : Measure ℝ≥0 := (F + νNeg).map Real.toNNReal
  let μ₂ : Measure ℝ≥0 := νPos.map Real.toNNReal
  have hfin1 : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top (F + νNeg) Set.univ
  have hfin2 : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top νPos Set.univ
  have hμ_eq : μ₁ = μ₂ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun θ hθ ↦ ?_
    have hcont : Continuous (fun y : ℝ≥0 ↦ Real.exp (-θ * (y : ℝ))) :=
      Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
    have hcontR : Continuous (fun y : ℝ ↦ Real.exp (-θ * y)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hbd (y : ℝ) (hy : 0 < y) : ‖Real.exp (-θ * y)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hintF : Integrable (fun y : ℝ ↦ Real.exp (-θ * y)) F :=
      Integrable.of_bound hcontR.aestronglyMeasurable 1 (by
        filter_upwards [hF.ae_pos] with y hy; exact hbd y hy)
    have hintNeg : Integrable (fun y : ℝ ↦ Real.exp (-θ * y)) νNeg :=
      Integrable.of_bound hcontR.aestronglyMeasurable 1 (by
        filter_upwards [haeNeg] with y hy; exact hbd y hy)
    have hintPosV : Integrable (fun y : ℝ ↦ fPos y * Real.exp (-θ * y)) volPos :=
      hfPos_int.mono' (hfPos_meas.mul hcontR.measurable).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
        exact mul_le_of_le_one_right (le_max_right _ _) (hbd y hy))
    have hintNegV : Integrable (fun y : ℝ ↦ fNeg y * Real.exp (-θ * y)) volPos :=
      hfNeg_int.mono' (hfNeg_meas.mul hcontR.measurable).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
        exact mul_le_of_le_one_right (le_max_right _ _) (hbd y hy))
    have hI1 : ∫ y : ℝ≥0, Real.exp (-θ * (y : ℝ)) ∂μ₁ =
        (∫ y : ℝ, Real.exp (-θ * y) ∂F) + ∫ y : ℝ, fNeg y * Real.exp (-θ * y) ∂volPos := by
      rw [integral_map measurable_real_toNNReal.aemeasurable hcont.aestronglyMeasurable]
      have hae1 : ∀ᵐ y ∂(F + νNeg), 0 < y := ae_add_measure_iff.mpr ⟨hF.ae_pos, haeNeg⟩
      have hcongr : ∫ y : ℝ, Real.exp (-θ * (Real.toNNReal y : ℝ)) ∂(F + νNeg) =
          ∫ y : ℝ, Real.exp (-θ * y) ∂(F + νNeg) := by
        refine integral_congr_ae ?_
        filter_upwards [hae1] with y hy; simp [Real.coe_toNNReal y hy.le]
      rw [hcongr, integral_add_measure hintF hintNeg,
        integral_withDensity_eq_integral_toReal_smul hfNeg_meas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have hnn : 0 ≤ fNeg y := le_max_right _ _
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]
    have hI2 : ∫ y : ℝ≥0, Real.exp (-θ * (y : ℝ)) ∂μ₂ =
        ∫ y : ℝ, fPos y * Real.exp (-θ * y) ∂volPos := by
      rw [integral_map measurable_real_toNNReal.aemeasurable hcont.aestronglyMeasurable]
      have hcongr : ∫ y : ℝ, Real.exp (-θ * (Real.toNNReal y : ℝ)) ∂νPos =
          ∫ y : ℝ, Real.exp (-θ * y) ∂νPos := by
        refine integral_congr_ae ?_
        filter_upwards [haePos] with y hy; simp [Real.coe_toNNReal y hy.le]
      rw [hcongr, integral_withDensity_eq_integral_toReal_smul hfPos_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have hnn : 0 ≤ fPos y := le_max_right _ _
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]
    have hdiff : (∫ y : ℝ, fPos y * Real.exp (-θ * y) ∂volPos) -
        ∫ y : ℝ, fNeg y * Real.exp (-θ * y) ∂volPos = ∫ y : ℝ, Real.exp (-θ * y) ∂F := by
      rw [← integral_sub hintPosV hintNegV]
      have hsub_eq : ∫ y : ℝ, (fPos y * Real.exp (-θ * y) - fNeg y * Real.exp (-θ * y)) ∂volPos =
          ∫ y in Ioi (0 : ℝ), Real.exp (-θ * y) * (b ⬝ᵥ (NormedSpace.exp (y • S) *ᵥ s)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        have hsplit : fPos y - fNeg y = f y := by
          dsimp only [fPos, fNeg]
          rcases le_total 0 (f y) with hle | hle
          · simp [max_eq_left hle, max_eq_right (neg_nonpos.mpr hle)]
          · simp [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
        calc fPos y * Real.exp (-θ * y) - fNeg y * Real.exp (-θ * y)
            = (fPos y - fNeg y) * Real.exp (-θ * y) := by ring
          _ = Real.exp (-θ * y) * f y := by rw [hsplit, mul_comm]
          _ = Real.exp (-θ * y) * (b ⬝ᵥ (NormedSpace.exp (y • S) *ᵥ s)) := by
                dsimp only [f]; rw [matrixExpDensity_of_pos _ _ _ hy]
      rw [hsub_eq, integral_Ioi_exp_neg_mul_matrixExp b hH s hθ,
        hF.matrixExpLST_companionMatrix hθ, hF.integral_exp_neg_mul hθ]
    rw [hI1, hI2]; linarith
  have hmeas_eq : F + νNeg = νPos := by
    have hae1 : ∀ᵐ y ∂(F + νNeg), 0 < y := ae_add_measure_iff.mpr ⟨hF.ae_pos, haeNeg⟩
    have h1 : μ₁.map NNReal.toReal = F + νNeg := by
      rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
      have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[F + νNeg] id := by
        filter_upwards [hae1] with y hy; exact Real.coe_toNNReal y hy.le
      rw [Measure.map_congr hae, Measure.map_id]
    have h2 : μ₂.map NNReal.toReal = νPos := by
      rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
      have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[νPos] id := by
        filter_upwards [haePos] with y hy; exact Real.coe_toNNReal y hy.le
      rw [Measure.map_congr hae, Measure.map_id]
    rw [← h1, hμ_eq, h2]
  by_contra hneg
  push Not at hneg
  let W : Set ℝ := Ioi (0 : ℝ) ∩ f ⁻¹' Iio (0 : ℝ)
  have hW_open : IsOpen W :=
    (continuousOn_matrixExpDensity_Ioi b S s).isOpen_inter_preimage isOpen_Ioi isOpen_Iio
  have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨x, hx, hneg⟩
  have hνPos_W : νPos W = 0 := by
    rw [withDensity_apply _ hW_open.measurableSet, lintegral_eq_zero_iff hfPos_meas.ennreal_ofReal]
    filter_upwards [ae_restrict_mem hW_open.measurableSet] with y hy
    have hfy : f y < 0 := hy.2
    simp [fPos, max_eq_right hfy.le]
  have hνNeg_W : νNeg W = 0 := by
    have hsum : (F + νNeg) W = 0 := hmeas_eq.symm ▸ hνPos_W
    rw [FunLike.coe_add, Pi.add_apply, add_eq_zero] at hsum
    exact hsum.2
  have hvol_W : volume W = 0 := by
    rw [withDensity_apply _ hW_open.measurableSet] at hνNeg_W
    have hsub : W ⊆ Ioi (0 : ℝ) := Set.inter_subset_left
    rw [Measure.restrict_restrict hW_open.measurableSet, Set.inter_eq_left.mpr hsub,
      lintegral_eq_zero_iff hfNeg_meas.ennreal_ofReal] at hνNeg_W
    have hfalse : ∀ᵐ y ∂(volume.restrict W), False := by
      filter_upwards [hνNeg_W, ae_restrict_mem hW_open.measurableSet] with y hy0 hyW
      have hfy : 0 < fNeg y := by
        have hlt : f y < 0 := hyW.2
        simp only [fNeg, lt_max_iff]; exact Or.inl (neg_pos.mpr hlt)
      exact (ENNReal.ofReal_pos.mpr hfy).ne' hy0
    have h0 : (volume.restrict W) Set.univ = 0 := by
      simpa [ae_iff] using hfalse
    simpa [Measure.restrict_apply_univ] using h0
  exact hW_pos.ne' hvol_W

/-- Companion matrix-exponential representation (`eq:companion_density`): every probability
distribution `F` on `(0, ∞)` with coprime rational LST `(a, b)` admits the valid
`IsMatrixExponentialRep` `(b, companionMatrix a, companionClosing p)`. -/
theorem isMatrixExponentialRep_companionMatrix {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (hF : IsRationalLST p a b F) :
    IsMatrixExponentialRep b (companionMatrix a) (companionClosing p) := by
  have hH := hF.isHurwitzStable_companionMatrix
  rw [isMatrixExponentialRep_iff]
  refine ⟨hH, fun x hx ↦ ?_, ?_⟩
  · simpa only [matrixExpDensity_of_pos _ _ _ hx] using
      hF.matrixExpDensity_companionMatrix_nonneg hx
  · have h0 := integral_Ioi_exp_neg_mul_matrixExp b hH (companionClosing p) le_rfl
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h0
    rw [h0, hF.matrixExpLST_companionMatrix le_rfl, hF.rationalLST_zero_eq_one]

/-- Exact distribution uniqueness (`paperScaleFunctionsME.tex` L339): every probability measure `F`
on `(0, ∞)` with coprime rational LST `(a, b)` equals
`matrixExpMeasure b (companionMatrix a) (companionClosing p)`. -/
theorem measure_eq_matrixExpMeasure_companionMatrix {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (hF : IsRationalLST p a b F) :
    F = matrixExpMeasure b (companionMatrix a) (companionClosing p) := by
  have hrep := isMatrixExponentialRep_companionMatrix hF
  have hPF : IsProbabilityMeasure F := hF.isProbabilityMeasure
  let G : Measure ℝ := matrixExpMeasure b (companionMatrix a) (companionClosing p)
  have hPG : IsProbabilityMeasure G := hrep.isProbabilityMeasure
  let F' : Measure ℝ≥0 := F.map Real.toNNReal
  let G' : Measure ℝ≥0 := G.map Real.toNNReal
  have hPF' : IsProbabilityMeasure F' :=
    ⟨by rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ]; simp⟩
  have hPG' : IsProbabilityMeasure G' :=
    ⟨by rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ]; simp⟩
  have hFG' : F' = G' := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun θ hθ ↦ ?_
    have hcont : Continuous (fun y : ℝ≥0 ↦ Real.exp (-θ * (y : ℝ))) :=
      Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
    have hF_int : ∫ y : ℝ≥0, Real.exp (-θ * (y : ℝ)) ∂F' = ∫ x : ℝ, Real.exp (-θ * x) ∂F := by
      rw [integral_map measurable_real_toNNReal.aemeasurable hcont.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hF.ae_pos] with x hx
      simp [Real.coe_toNNReal x hx.le]
    have hG_int : ∫ y : ℝ≥0, Real.exp (-θ * (y : ℝ)) ∂G' = ∫ x : ℝ, Real.exp (-θ * x) ∂G := by
      rw [integral_map measurable_real_toNNReal.aemeasurable hcont.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [ae_pos_matrixExpMeasure b (companionMatrix a) (companionClosing p)] with x hx
      simp [Real.coe_toNNReal x hx.le]
    rw [hF_int, hG_int, hF.integral_exp_neg_mul hθ, ← hF.matrixExpLST_companionMatrix hθ,
      ← hrep.integral_exp_neg_mul_matrixExpMeasure hθ]
  have hF_back : F'.map NNReal.toReal = F := by
    rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[F] id := by
      filter_upwards [hF.ae_pos] with x hx
      exact Real.coe_toNNReal x hx.le
    rw [Measure.map_congr hae, Measure.map_id]
  have hG_back : G'.map NNReal.toReal = G := by
    rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[G] id := by
      filter_upwards [ae_pos_matrixExpMeasure b (companionMatrix a) (companionClosing p)] with x hx
      exact Real.coe_toNNReal x hx.le
    rw [Measure.map_congr hae, Measure.map_id]
  rw [← hF_back, hFG', hG_back]

/-- Density uniqueness (`eq:companion_density`, L333–339): any continuous integrable density `f`
on `(0, ∞)` sharing the Laplace transform of `F` equals `matrixExpDensity b S s` everywhere on
`(0, ∞)`. -/
theorem companion_density_eq_of_isRationalLST {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (hF : IsRationalLST p a b F)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioi 0)) (hf_int : IntegrableOn f (Ioi 0))
    (hf_lap : ∀ θ ≥ (0 : ℝ),
      ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * f x = ∫ x, Real.exp (-θ * x) ∂F) :
    IsMatrixExponentialRep b (companionMatrix a) (companionClosing p) ∧
      ∀ x > (0 : ℝ), f x = matrixExpDensity b (companionMatrix a) (companionClosing p) x := by
  have hH := hF.isHurwitzStable_companionMatrix
  have hrep := isMatrixExponentialRep_companionMatrix hF
  refine ⟨hrep, fun x hx ↦ ?_⟩
  have hf_int0 : IntegrableOn (fun t ↦ Real.exp (-((0 : ℝ) * t)) * f t) (Ioi 0) := by
    simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul] using hf_int
  have hg_int0 :
      IntegrableOn
        (fun t ↦ Real.exp (-((0 : ℝ) * t)) *
          matrixExpDensity b (companionMatrix a) (companionClosing p) t)
        (Ioi 0) := by
    simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul] using hrep.integrableOn_density_Ioi
  have hlap_eq : ∀ s ≥ (0 : ℝ),
      ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * f t =
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-(s * t)) *
            matrixExpDensity b (companionMatrix a) (companionClosing p) t := fun s hs ↦ by
    have h1 :
        ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * f t =
          ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t := by
      congr 1; ext t; rw [neg_mul]
    have h2 :
        ∫ t in Ioi (0 : ℝ),
            Real.exp (-(s * t)) *
              matrixExpDensity b (companionMatrix a) (companionClosing p) t =
          ∫ t in Ioi (0 : ℝ),
            Real.exp (-s * t) *
              (b ⬝ᵥ (NormedSpace.exp (t • companionMatrix a) *ᵥ companionClosing p)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [neg_mul, matrixExpDensity_of_pos _ _ _ ht]
    rw [h1, h2, hf_lap s hs, hF.integral_exp_neg_mul hs, ← hF.matrixExpLST_companionMatrix hs,
      ← integral_Ioi_exp_neg_mul_matrixExp b hH (companionClosing p) hs]
  exact eq_of_laplace_eq_of_continuousOn hf_cont
    (continuousOn_matrixExpDensity_Ioi b (companionMatrix a) (companionClosing p))
    hf_int0 hg_int0 hlap_eq hx

end CompanionRepresentation

/-! ### 2. The Standardized ME Representation (Section 3.2) -/

section StandardizedRepresentation

/-- Explicit inverse `S⁻¹` (`eq:S_inverse`) of the companion matrix `companionMatrix a` when
`a_p ≠ 0`: row `0` is `(-a_{p-1}/a_p, …, -a_1/a_p, -1/a_p)` and rows `i > 0` shift right by one. -/
def companionMatrixInv {p : ℕ} (a : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦
    if i.val = 0 then
      if _ : j.val + 1 < p then
        -a ⟨p - 2 - j.val, by have := j.isLt; omega⟩ /
          a ⟨p - 1, by have := j.isLt; omega⟩
      else
        -1 / a ⟨p - 1, by have := j.isLt; omega⟩
    else if j.val + 1 = i.val then
      1
    else
      0

theorem companionMatrixInv_def {p : ℕ} (a : Fin p → ℝ) :
    companionMatrixInv a =
      fun i j ↦
        if i.val = 0 then
          if _ : j.val + 1 < p then
            -a ⟨p - 2 - j.val, by have := j.isLt; omega⟩ /
              a ⟨p - 1, by have := j.isLt; omega⟩
          else
            -1 / a ⟨p - 1, by have := j.isLt; omega⟩
        else if j.val + 1 = i.val then
          1
        else
          0 := by rfl

/-- Row-0 entry of `companionMatrixInv a` for `j.val + 1 < p`. -/
@[simp]
theorem companionMatrixInv_apply_zero_of_lt {p : ℕ} (a : Fin p → ℝ) {i j : Fin p}
    (hi : i.val = 0) (hj : j.val + 1 < p) :
    companionMatrixInv a i j =
      -a ⟨p - 2 - j.val, by have := j.isLt; omega⟩ /
        a ⟨p - 1, by have := j.isLt; omega⟩ := by
  simp [companionMatrixInv_def, hi, hj]

/-- Row-0 final-column entry of `companionMatrixInv a`. -/
@[simp]
theorem companionMatrixInv_apply_zero_last {p : ℕ} (a : Fin p → ℝ) {i j : Fin p}
    (hi : i.val = 0) (hj : j.val + 1 = p) :
    companionMatrixInv a i j = -1 / a ⟨p - 1, by have := j.isLt; omega⟩ := by
  have hnot : ¬ j.val + 1 < p := by omega
  simp [companionMatrixInv_def, hi, hnot]

/-- Subdiagonal entry formula for `companionMatrixInv a` on rows `i.val ≠ 0`. -/
@[simp]
theorem companionMatrixInv_apply_of_ne_zero {p : ℕ} (a : Fin p → ℝ) {i : Fin p}
    (hi : i.val ≠ 0) (j : Fin p) :
    companionMatrixInv a i j = if j.val + 1 = i.val then 1 else 0 := by
  simp [companionMatrixInv_def, hi]

/-- Right-inverse identity `S * S⁻¹ = 1` whenever `0 < p` and `a_p ≠ 0`. -/
theorem companionMatrix_mul_companionMatrixInv {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) :
    companionMatrix a * companionMatrixInv a = 1 := by
  ext i k
  rw [Matrix.mul_apply]
  by_cases hi : i.val + 1 < p
  · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
    · have hne0 : (⟨i.val + 1, hi⟩ : Fin p).val ≠ 0 := by simp
      simp only [companionMatrix_apply_of_lt a hi, ite_true, one_mul,
        companionMatrixInv_apply_of_ne_zero a hne0]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : k.val ≠ i.val := fun h ↦ hik (Fin.ext h.symm)
        simp [Matrix.one_apply_ne hik, hne]
    · intro j _ hj
      have hne : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h)
      simp [companionMatrix_apply_of_lt a hi, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hi_eq : i.val + 1 = p := by omega
    by_cases hk : k.val + 1 < p
    · have hik : i ≠ k := fun h ↦ by subst h; omega
      rw [Matrix.one_apply_ne hik]
      let j₀ : Fin p := ⟨0, hp⟩
      let j₁ : Fin p := ⟨k.val + 1, hk⟩
      have hj₀₁ : j₀ ≠ j₁ := fun h ↦ by
        have hv := congrArg Fin.val h
        simp [j₀, j₁] at hv
      have hsum_pair :
          ∑ j : Fin p, companionMatrix a i j * companionMatrixInv a j k =
            companionMatrix a i j₀ * companionMatrixInv a j₀ k +
              companionMatrix a i j₁ * companionMatrixInv a j₁ k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        congr 1
        rw [Finset.sum_eq_single j₁]
        · intro j hj_mem hj_ne
          have hj0 : j.val ≠ 0 := fun h ↦
            (Finset.mem_erase.mp hj_mem).1 (Fin.ext h)
          have hne_val : k.val + 1 ≠ j.val := fun h ↦ hj_ne (Fin.ext h.symm)
          simp [companionMatrixInv_apply_of_ne_zero a hj0, hne_val]
        · intro hnot
          exact absurd (Finset.mem_erase.mpr ⟨hj₀₁.symm, Finset.mem_univ j₁⟩) hnot
      rw [hsum_pair, companionMatrix_apply_last a hi_eq j₀,
        companionMatrixInv_apply_zero_of_lt a (by simp [j₀]) hk,
        companionMatrix_apply_last a hi_eq j₁,
        companionMatrixInv_apply_of_ne_zero a (by simp [j₁]) k]
      simp only [j₀, j₁, Nat.sub_zero, ite_true, mul_one]
      have hidx : (⟨p - 1 - (k.val + 1), by omega⟩ : Fin p) = ⟨p - 2 - k.val, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx]
      field_simp [hap]
      ring
    · have hk_eq : k.val + 1 = p := by omega
      have hik : i = k := Fin.ext (by omega)
      subst hik
      rw [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single ⟨0, hp⟩]
      · rw [companionMatrix_apply_last a hi_eq ⟨0, hp⟩,
          companionMatrixInv_apply_zero_last a rfl hi_eq]
        simp only [Nat.sub_zero]
        field_simp [hap]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        have hne_val : i.val + 1 ≠ j.val := by omega
        simp [companionMatrixInv_apply_of_ne_zero a hj0, hne_val]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem

/-- Left-inverse identity `S⁻¹ * S = 1` whenever `0 < p` and `a_p ≠ 0`. -/
theorem companionMatrixInv_mul_companionMatrix {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) :
    companionMatrixInv a * companionMatrix a = 1 :=
  mul_eq_one_comm.mp (companionMatrix_mul_companionMatrixInv hp hap)

/-- The companion matrix `companionMatrix a` is invertible whenever `0 < p` and `a_p ≠ 0`. -/
theorem isUnit_companionMatrix {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) :
    IsUnit (companionMatrix a) :=
  ⟨⟨companionMatrix a, companionMatrixInv a,
      companionMatrix_mul_companionMatrixInv hp hap,
      companionMatrixInv_mul_companionMatrix hp hap⟩, rfl⟩

/-- Explicit inverse formula `(companionMatrix a)⁻¹ = companionMatrixInv a` (`eq:S_inverse`). -/
theorem companionMatrix_inv_eq {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) :
    (companionMatrix a)⁻¹ = companionMatrixInv a :=
  Matrix.inv_eq_right_inv (companionMatrix_mul_companionMatrixInv hp hap)

/-- Action of `companionMatrixInv a` on `companionClosing p`:
`S⁻¹ s = (-1 / a_p, 0, …, 0)ᵀ` (`eq:S_inverse_s`). -/
theorem companionMatrixInv_mulVec_closing {p : ℕ} (hp : 0 < p) (a : Fin p → ℝ) :
    companionMatrixInv a *ᵥ companionClosing p =
      fun i ↦ if i.val = 0 then -(1 / a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩) else 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩]
  · rw [companionClosing_last hp, mul_one]
    have hlast : (⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ : Fin p).val + 1 = p :=
      Nat.sub_add_cancel hp
    by_cases hi : i.val = 0
    · simp only [hi, ite_true]
      rw [companionMatrixInv_apply_zero_last a hi hlast, neg_div]
    · have hne : (⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ : Fin p).val + 1 ≠ i.val := by
        dsimp; omega
      simp [hi, hne]
  · intro j _ hj
    have hjlt : j.val + 1 < p := by
      have : j.val ≠ p - 1 := fun h ↦ hj (Fin.ext h)
      omega
    rw [companionClosing_of_lt hjlt, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Action of `(companionMatrix a)⁻¹` on `companionClosing p` (`eq:S_inverse_s`). -/
theorem inv_companionMatrix_mulVec_closing {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) :
    (companionMatrix a)⁻¹ *ᵥ companionClosing p =
      fun i ↦ if i.val = 0 then -(1 / a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩) else 0 := by
  rw [companionMatrix_inv_eq hp hap, companionMatrixInv_mulVec_closing hp a]

/-- Standardization similarity matrix `M` (`eq:M_matrix`): entry `(0, 0)` is `1 / a_p`,
remaining diagonal entries are `1`, subdiagonal entries `(i, i - 1)` for `i > 0` are `-1`,
and all other entries vanish. -/
def standardizeMatrix {p : ℕ} (a : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦
    if i.val = 0 then
      if j.val = 0 then 1 / a ⟨p - 1, by have := i.isLt; omega⟩ else 0
    else if j = i then
      1
    else if j.val + 1 = i.val then
      -1
    else
      0

theorem standardizeMatrix_def {p : ℕ} (a : Fin p → ℝ) :
    standardizeMatrix a =
      fun i j ↦
        if i.val = 0 then
          if j.val = 0 then 1 / a ⟨p - 1, by have := i.isLt; omega⟩ else 0
        else if j = i then
          1
        else if j.val + 1 = i.val then
          -1
        else
          0 := by rfl

@[simp]
theorem standardizeMatrix_apply {p : ℕ} (a : Fin p → ℝ) (i j : Fin p) :
    standardizeMatrix a i j =
      if i.val = 0 then
        if j.val = 0 then 1 / a ⟨p - 1, by have := i.isLt; omega⟩ else 0
      else if j = i then
        1
      else if j.val + 1 = i.val then
        -1
      else
        0 := by rfl

/-- Determinant of the lower-triangular matrix `standardizeMatrix a`: `det M = 1 / a_p`. -/
theorem det_standardizeMatrix {p : ℕ} (hp : 0 < p) (a : Fin p → ℝ) :
    (standardizeMatrix a).det = 1 / a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ := by
  have htri : (standardizeMatrix a)ᵀ.BlockTriangular id := by
    intro r c hcr
    change standardizeMatrix a c r = 0
    have hlt : c.val < r.val := hcr
    rw [standardizeMatrix_apply]
    by_cases hc : c.val = 0
    · have hr0 : r.val ≠ 0 := by omega
      simp [hc, hr0]
    · have hne : r ≠ c := fun h ↦ by subst h; omega
      have hne1 : r.val + 1 ≠ c.val := by omega
      simp [hc, hne, hne1]
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
  rw [Finset.prod_eq_single ⟨0, hp⟩]
  · simp [standardizeMatrix_apply]
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [standardizeMatrix_apply, hi0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- `standardizeMatrix a` is invertible whenever `0 < p` and `a_p ≠ 0`. -/
theorem isUnit_standardizeMatrix {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) :
    IsUnit (standardizeMatrix a) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_standardizeMatrix hp a, isUnit_iff_ne_zero]
  exact div_ne_zero one_ne_zero hap

/-- Explicit action `M *ᵥ 1 = (1 / a_p, 0, …, 0)ᵀ`. -/
theorem standardizeMatrix_mulVec_one_explicit {p : ℕ} (hp : 0 < p) (a : Fin p → ℝ) :
    standardizeMatrix a *ᵥ (fun _ ↦ (1 : ℝ)) =
      fun i ↦ if i.val = 0 then 1 / a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ else 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one]
  by_cases hi : i.val = 0
  · simp only [hi, ite_true]
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · simp [standardizeMatrix_apply, hi]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [standardizeMatrix_apply, hi, hj0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [hi, ite_false]
    let jprev : Fin p := ⟨i.val - 1, by omega⟩
    have hne : jprev ≠ i := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [jprev] at hv
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [Finset.sum_eq_single jprev]
    · have hsucc : jprev.val + 1 = i.val := by dsimp [jprev]; omega
      simp [standardizeMatrix_apply, hi, hne, hsucc]
    · intro j hj_mem hj_ne
      have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
      have hnot : j.val + 1 ≠ i.val := fun h ↦
        hj_ne (Fin.ext (by dsimp [jprev]; omega))
      simp [standardizeMatrix_apply, hi, hji, hnot]
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ jprev⟩) hnot

/-- Key standardization identity `M *ᵥ 1 = -(S⁻¹ *ᵥ s)` (`paperScaleFunctionsME.tex` L388). -/
theorem standardizeMatrix_mulVec_one {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) :
    standardizeMatrix a *ᵥ (fun _ ↦ (1 : ℝ)) =
      -((companionMatrix a)⁻¹ *ᵥ companionClosing p) := by
  rw [standardizeMatrix_mulVec_one_explicit hp a, inv_companionMatrix_mulVec_closing hp hap]
  ext i
  by_cases hi : i.val = 0 <;> simp [hi]

/-- Standardized initial row vector `α := b ᵥ* M` (`eq:phlike_rep`). -/
def standardizedAlpha {p : ℕ} (a b : Fin p → ℝ) : Fin p → ℝ :=
  b ᵥ* standardizeMatrix a

theorem standardizedAlpha_def {p : ℕ} (a b : Fin p → ℝ) :
    standardizedAlpha a b = b ᵥ* standardizeMatrix a := by rfl

/-- Transpose form `standardizedAlpha a b = Mᵀ *ᵥ b`. -/
theorem standardizedAlpha_eq_transpose_mulVec {p : ℕ} (a b : Fin p → ℝ) :
    standardizedAlpha a b = (standardizeMatrix a)ᵀ *ᵥ b := by
  rw [standardizedAlpha_def, Matrix.mulVec_transpose]

/-- Standardized matrix `T := M⁻¹ * S * M` (`eq:phlike_rep`). -/
def standardizedMatrix {p : ℕ} (a : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (standardizeMatrix a)⁻¹ * companionMatrix a * standardizeMatrix a

theorem standardizedMatrix_def {p : ℕ} (a : Fin p → ℝ) :
    standardizedMatrix a = (standardizeMatrix a)⁻¹ * companionMatrix a * standardizeMatrix a := by
  rfl

/-- Standardized closing vector `t := M⁻¹ *ᵥ s` (`eq:phlike_rep`). -/
def standardizedClosing {p : ℕ} (a : Fin p → ℝ) : Fin p → ℝ :=
  (standardizeMatrix a)⁻¹ *ᵥ companionClosing p

theorem standardizedClosing_def {p : ℕ} (a : Fin p → ℝ) :
    standardizedClosing a = (standardizeMatrix a)⁻¹ *ᵥ companionClosing p := by rfl

/-- Exit-vector normalization `-T *ᵥ 1 = t` (`paperScaleFunctionsME.tex` L395). -/
theorem neg_standardizedMatrix_mulVec_one {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) :
    -standardizedMatrix a *ᵥ (fun _ ↦ (1 : ℝ)) = standardizedClosing a := by
  have hdetS : IsUnit (companionMatrix a).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_companionMatrix hp hap)
  rw [standardizedMatrix_def, standardizedClosing_def, Matrix.neg_mulVec, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, standardizeMatrix_mulVec_one hp hap,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetS, Matrix.one_mulVec,
    Matrix.mulVec_neg, neg_neg]

/-- Row-sum identity `α ⬝ᵥ 1 = b_1 / a_p` (`paperScaleFunctionsME.tex` L399). -/
theorem standardizedAlpha_dotProduct_one {p : ℕ} (hp : 0 < p) (a b : Fin p → ℝ) :
    standardizedAlpha a b ⬝ᵥ (fun _ ↦ (1 : ℝ)) =
      b ⟨0, hp⟩ / a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ := by
  rw [standardizedAlpha_def, ← Matrix.dotProduct_mulVec, standardizeMatrix_mulVec_one_explicit hp a]
  simp only [dotProduct]
  rw [Finset.sum_eq_single ⟨0, hp⟩]
  · simp [div_eq_mul_inv]
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Unit mass normalization `α ⬝ᵥ 1 = 1` when `b_1 = a_p` and `a_p ≠ 0`. -/
theorem standardizedAlpha_dotProduct_one_eq_one {p : ℕ} (hp : 0 < p) {a b : Fin p → ℝ}
    (hb : b ⟨0, hp⟩ = a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩)
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) :
    standardizedAlpha a b ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [standardizedAlpha_dotProduct_one hp a b, hb, div_self hap]

/-- Hurwitz stability is preserved by the standardization similarity `T = M⁻¹ S M`. -/
theorem isHurwitzStable_standardizedMatrix_iff {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) :
    (standardizedMatrix a).IsHurwitzStable ↔ (companionMatrix a).IsHurwitzStable :=
  Matrix.isHurwitzStable_conj_inv_iff (isUnit_standardizeMatrix hp hap)

/-- Density invariance (`eqnDensityOfME`): the standardized representation `(α, T, t)` has the
exact same density as `(b, S, s)`. -/
theorem matrixExpDensity_standardized_eq {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) (b : Fin p → ℝ) :
    matrixExpDensity (standardizedAlpha a b) (standardizedMatrix a) (standardizedClosing a) =
      matrixExpDensity b (companionMatrix a) (companionClosing p) := by
  rw [standardizedAlpha_eq_transpose_mulVec, standardizedMatrix_def, standardizedClosing_def]
  exact matrixExpDensity_conj_inv (isUnit_standardizeMatrix hp hap) b
    (companionMatrix a) (companionClosing p)

/-- Density invariance with canonical exit vector `-T *ᵥ 1` (`eqnDensityOfME`). -/
theorem matrixExpDensity_standardized_exit_eq {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) (b : Fin p → ℝ) :
    matrixExpDensity (standardizedAlpha a b) (standardizedMatrix a)
        (-standardizedMatrix a *ᵥ (fun _ ↦ (1 : ℝ))) =
      matrixExpDensity b (companionMatrix a) (companionClosing p) := by
  rw [neg_standardizedMatrix_mulVec_one hp hap, matrixExpDensity_standardized_eq hp hap b]

/-- Measure invariance under standardization. -/
theorem matrixExpMeasure_standardized_eq {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) (b : Fin p → ℝ) :
    matrixExpMeasure (standardizedAlpha a b) (standardizedMatrix a)
        (-standardizedMatrix a *ᵥ (fun _ ↦ (1 : ℝ))) =
      matrixExpMeasure b (companionMatrix a) (companionClosing p) := by
  rw [neg_standardizedMatrix_mulVec_one hp hap, standardizedAlpha_eq_transpose_mulVec,
    standardizedMatrix_def, standardizedClosing_def]
  exact matrixExpMeasure_conj_inv (isUnit_standardizeMatrix hp hap) b
    (companionMatrix a) (companionClosing p)

/-- Laplace–Stieltjes transform invariance under standardization. -/
theorem matrixExpLST_standardized_eq {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) (b : Fin p → ℝ) :
    matrixExpLST (standardizedAlpha a b) (standardizedMatrix a)
        (-standardizedMatrix a *ᵥ (fun _ ↦ (1 : ℝ))) =
      matrixExpLST b (companionMatrix a) (companionClosing p) := by
  rw [neg_standardizedMatrix_mulVec_one hp hap, standardizedAlpha_eq_transpose_mulVec,
    standardizedMatrix_def, standardizedClosing_def]
  exact matrixExpLST_conj_inv (isUnit_standardizeMatrix hp hap) b
    (companionMatrix a) (companionClosing p)

private lemma exp_smul_conj_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) (S : Matrix ι ι ℝ) (x : ℝ) :
    NormedSpace.exp (x • (M⁻¹ * S * M)) = M⁻¹ * NormedSpace.exp (x • S) * M := by
  let instNormedAlg : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  obtain ⟨u, rfl⟩ := hM
  have hsmul : x • ((u : Matrix ι ι ℝ)⁻¹ * S * (u : Matrix ι ι ℝ)) =
      (↑(u⁻¹) : Matrix ι ι ℝ) * (x • S) * (u : Matrix ι ι ℝ) := by
    rw [Matrix.coe_units_inv, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsmul, NormedSpace.exp_units_conj' u (x • S), Matrix.coe_units_inv]

/-- Survival function similarity identity (`eqnSurvivalOfME`): for any invertible `M` satisfying
`M *ᵥ 1 = -(S⁻¹ *ᵥ s)` and every `x ≥ 0`,
`matrixExpSurvival (b ᵥ* M) (M⁻¹ * S * M) x = b ⬝ᵥ (exp (x • S) *ᵥ (-(S⁻¹ *ᵥ s)))`. -/
theorem matrixExpSurvival_conj_inv_of_mulVec_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (S : Matrix ι ι ℝ) (s : ι → ℝ) {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (hone : M *ᵥ (fun _ ↦ (1 : ℝ)) = -(S⁻¹ *ᵥ s)) {x : ℝ} (hx : 0 ≤ x) :
    matrixExpSurvival (b ᵥ* M) (M⁻¹ * S * M) x =
      b ⬝ᵥ (NormedSpace.exp (x • S) *ᵥ (-(S⁻¹ *ᵥ s))) := by
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [matrixExpSurvival_of_nonneg _ _ hx, exp_smul_conj_inv hM S x, ← Matrix.dotProduct_mulVec]
  congr 1
  calc M *ᵥ ((M⁻¹ * NormedSpace.exp (x • S) * M) *ᵥ (fun _ ↦ (1 : ℝ)))
      = (M * (M⁻¹ * NormedSpace.exp (x • S))) *ᵥ (M *ᵥ (fun _ ↦ (1 : ℝ))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = NormedSpace.exp (x • S) *ᵥ (-(S⁻¹ *ᵥ s)) := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdetM, Matrix.one_mul, hone]

/-- Survival function identity for the explicit standardized representation (`eqnSurvivalOfME`). -/
theorem matrixExpSurvival_standardized_eq {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0) (b : Fin p → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    matrixExpSurvival (standardizedAlpha a b) (standardizedMatrix a) x =
      b ⬝ᵥ (NormedSpace.exp (x • companionMatrix a) *ᵥ
        (-((companionMatrix a)⁻¹ *ᵥ companionClosing p))) :=
  matrixExpSurvival_conj_inv_of_mulVec_one b (companionMatrix a) (companionClosing p)
    (isUnit_standardizeMatrix hp hap) (standardizeMatrix_mulVec_one hp hap) hx

/-- Tail-integral survival identity (`eqnSurvivalOfME`): for Hurwitz-stable `companionMatrix a`
and `x ≥ 0`, `∫ y in Ioi x, matrixExpDensity b S s y = matrixExpSurvival α T x`. -/
theorem integral_Ioi_companion_density_eq_standardized_survival {p : ℕ} (hp : 0 < p)
    {a : Fin p → ℝ} (hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0)
    (hH : (companionMatrix a).IsHurwitzStable) (b : Fin p → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in Ioi x, matrixExpDensity b (companionMatrix a) (companionClosing p) y =
      matrixExpSurvival (standardizedAlpha a b) (standardizedMatrix a) x := by
  rw [← matrixExpDensity_standardized_exit_eq hp hap b]
  exact integral_Ioi_matrixExpDensity_standardized
    ((isHurwitzStable_standardizedMatrix_iff hp hap).mpr hH) (standardizedAlpha a b) hx

/-- If `companionMatrix a` is Hurwitz stable (with `0 < p`), then `a_p ≠ 0`. -/
theorem last_coeff_ne_zero_of_isHurwitzStable {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hH : (companionMatrix a).IsHurwitzStable) :
    a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0 := by
  have h0 := hH.det_smul_one_sub_ne_zero le_rfl
  rwa [det_smul_one_sub_companionMatrix a 0, eval_rationalDenomPoly_zero hp a] at h0

/-- **Standardization of the companion ME representation** (`paperScaleFunctionsME.tex` L402):
any valid companion matrix-exponential representation `(b, S, s)` transforms via
`standardizeMatrix a` into a standardized matrix-exponential representation `(α, T)`. -/
theorem isStandardizedMatrixExponentialRep_of_companion {p : ℕ} (hp : 0 < p) {a b : Fin p → ℝ}
    (hrep : IsMatrixExponentialRep b (companionMatrix a) (companionClosing p)) :
    IsStandardizedMatrixExponentialRep (standardizedAlpha a b) (standardizedMatrix a) := by
  have hap : a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ ≠ 0 :=
    last_coeff_ne_zero_of_isHurwitzStable hp hrep.isHurwitzStable
  have hM : IsUnit (standardizeMatrix a) := isUnit_standardizeMatrix hp hap
  have hone : standardizeMatrix a *ᵥ (fun _ ↦ (1 : ℝ)) =
      -(companionMatrix a)⁻¹ *ᵥ companionClosing p := by
    rw [Matrix.neg_mulVec]
    exact standardizeMatrix_mulVec_one hp hap
  rw [standardizedAlpha_eq_transpose_mulVec, standardizedMatrix_def]
  exact (hrep.isStandardizedMatrixExponentialRep_conj_inv hM hone).2

/-- **General similarity standardization theorem** (`paperScaleFunctionsME.tex` L410–412):
for any invertible matrix `M` satisfying `M *ᵥ 1 = -(S⁻¹ *ᵥ s)`, the transformed parameters
`α = b ᵥ* M`, `T = M⁻¹ * S * M`, `t = M⁻¹ *ᵥ s` satisfy `-T *ᵥ 1 = t`, `α ⬝ᵥ 1 = 1`,
`IsStandardizedMatrixExponentialRep α T`, and preserve the density, measure, survival function,
and Laplace–Stieltjes transform. -/
theorem standardizedRep_of_similarity {p : ℕ} {a b : Fin p → ℝ}
    (hrep : IsMatrixExponentialRep b (companionMatrix a) (companionClosing p))
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : IsUnit M)
    (hone : M *ᵥ (fun _ ↦ (1 : ℝ)) = -((companionMatrix a)⁻¹ *ᵥ companionClosing p)) :
    -(M⁻¹ * companionMatrix a * M) *ᵥ (fun _ ↦ (1 : ℝ)) = M⁻¹ *ᵥ companionClosing p ∧
      (b ᵥ* M) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 ∧
      IsStandardizedMatrixExponentialRep (b ᵥ* M) (M⁻¹ * companionMatrix a * M) ∧
      matrixExpDensity (b ᵥ* M) (M⁻¹ * companionMatrix a * M)
          (-(M⁻¹ * companionMatrix a * M) *ᵥ (fun _ ↦ (1 : ℝ))) =
        matrixExpDensity b (companionMatrix a) (companionClosing p) ∧
      matrixExpMeasure (b ᵥ* M) (M⁻¹ * companionMatrix a * M)
          (-(M⁻¹ * companionMatrix a * M) *ᵥ (fun _ ↦ (1 : ℝ))) =
        matrixExpMeasure b (companionMatrix a) (companionClosing p) ∧
      matrixExpLST (b ᵥ* M) (M⁻¹ * companionMatrix a * M)
          (-(M⁻¹ * companionMatrix a * M) *ᵥ (fun _ ↦ (1 : ℝ))) =
        matrixExpLST b (companionMatrix a) (companionClosing p) ∧
      (∀ x ≥ (0 : ℝ),
        matrixExpSurvival (b ᵥ* M) (M⁻¹ * companionMatrix a * M) x =
          b ⬝ᵥ (NormedSpace.exp (x • companionMatrix a) *ᵥ
            (-((companionMatrix a)⁻¹ *ᵥ companionClosing p)))) ∧
      ∀ x ≥ (0 : ℝ),
        ∫ y in Ioi x, matrixExpDensity b (companionMatrix a) (companionClosing p) y =
          matrixExpSurvival (b ᵥ* M) (M⁻¹ * companionMatrix a * M) x := by
  have hone' : M *ᵥ (fun _ ↦ (1 : ℝ)) = -(companionMatrix a)⁻¹ *ᵥ companionClosing p := by
    rw [Matrix.neg_mulVec]; exact hone
  obtain ⟨hexit, hstd⟩ := hrep.isStandardizedMatrixExponentialRep_conj_inv hM hone'
  have htr : b ᵥ* M = Mᵀ *ᵥ b := (Matrix.mulVec_transpose M b).symm
  have hdens :
      matrixExpDensity (b ᵥ* M) (M⁻¹ * companionMatrix a * M)
          (-(M⁻¹ * companionMatrix a * M) *ᵥ (fun _ ↦ (1 : ℝ))) =
        matrixExpDensity b (companionMatrix a) (companionClosing p) := by
    rw [htr, ← hexit]
    exact matrixExpDensity_conj_inv hM b (companionMatrix a) (companionClosing p)
  have hmeas :
      matrixExpMeasure (b ᵥ* M) (M⁻¹ * companionMatrix a * M)
          (-(M⁻¹ * companionMatrix a * M) *ᵥ (fun _ ↦ (1 : ℝ))) =
        matrixExpMeasure b (companionMatrix a) (companionClosing p) := by
    rw [htr, ← hexit]
    exact matrixExpMeasure_conj_inv hM b (companionMatrix a) (companionClosing p)
  have hlst :
      matrixExpLST (b ᵥ* M) (M⁻¹ * companionMatrix a * M)
          (-(M⁻¹ * companionMatrix a * M) *ᵥ (fun _ ↦ (1 : ℝ))) =
        matrixExpLST b (companionMatrix a) (companionClosing p) := by
    rw [htr, ← hexit]
    exact matrixExpLST_conj_inv hM b (companionMatrix a) (companionClosing p)
  have hstd' : IsStandardizedMatrixExponentialRep (b ᵥ* M) (M⁻¹ * companionMatrix a * M) := by
    rwa [htr]
  obtain ⟨hH', hone_alpha, _⟩ := isStandardizedMatrixExponentialRep_iff.mp hstd'
  refine ⟨hexit.symm, hone_alpha, hstd', hdens, hmeas, hlst,
    fun x hx ↦ matrixExpSurvival_conj_inv_of_mulVec_one b (companionMatrix a)
      (companionClosing p) hM hone hx,
    fun x hx ↦ ?_⟩
  rw [← hdens]
  exact integral_Ioi_matrixExpDensity_standardized hH' (b ᵥ* M) hx

/-- **Section 3 main conclusion** (`paperScaleFunctionsME.tex` L414): every probability distribution
`F` on `(0, ∞)` with a coprime rational Laplace–Stieltjes transform `(a, b)` admits the explicit
standardized matrix-exponential representation `(standardizedAlpha a b, standardizedMatrix a)`. -/
theorem isStandardizedMatrixExponentialRep_of_isRationalLST {p : ℕ} {a b : Fin p → ℝ}
    {F : Measure ℝ} (hF : IsRationalLST p a b F) :
    IsStandardizedMatrixExponentialRep (standardizedAlpha a b) (standardizedMatrix a) ∧
      F = matrixExpMeasure (standardizedAlpha a b) (standardizedMatrix a)
            (-standardizedMatrix a *ᵥ (fun _ ↦ (1 : ℝ))) ∧
      ∀ θ ≥ (0 : ℝ),
        matrixExpLST (standardizedAlpha a b) (standardizedMatrix a)
          (-standardizedMatrix a *ᵥ (fun _ ↦ (1 : ℝ))) θ = rationalLST a b θ := by
  have hrep := isMatrixExponentialRep_companionMatrix hF
  have hap : a ⟨p - 1, Nat.sub_lt hF.pos zero_lt_one⟩ ≠ 0 :=
    hF.coeff_zero_eq_last_and_pos.2.2
  refine ⟨isStandardizedMatrixExponentialRep_of_companion hF.pos hrep, ?_, fun θ hθ ↦ ?_⟩
  · rw [matrixExpMeasure_standardized_eq hF.pos hap b]
    exact measure_eq_matrixExpMeasure_companionMatrix hF
  · rw [matrixExpLST_standardized_eq hF.pos hap b]
    exact hF.matrixExpLST_companionMatrix hθ

/-- Unkilled Laplace exponent with standardized matrix-exponential jumps (`eq:psi_ME_final`,
L418–421): under `IsRationalLST p a b F`, `compoundPoissonPsi d σ lam F θ` equals
`meLaplaceExponent d σ lam (standardizedAlpha a b) (standardizedMatrix a) (-T *ᵥ 1) θ` for
every `θ ≥ 0`. -/
theorem compoundPoissonPsi_eq_meLaplaceExponent_standardized {p : ℕ} {a b : Fin p → ℝ}
    {F : Measure ℝ} (hF : IsRationalLST p a b F) (d σ lam : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    compoundPoissonPsi d σ lam F θ =
      meLaplaceExponent d σ lam (standardizedAlpha a b) (standardizedMatrix a)
        (-standardizedMatrix a *ᵥ (fun _ ↦ (1 : ℝ))) θ := by
  have hap : a ⟨p - 1, Nat.sub_lt hF.pos zero_lt_one⟩ ≠ 0 :=
    hF.coeff_zero_eq_last_and_pos.2.2
  rw [hF.compoundPoissonPsi_eq d σ lam hθ, meLaplaceExponent_apply,
    matrixExpLST_standardized_eq hF.pos hap b, hF.matrixExpLST_companionMatrix hθ]

end StandardizedRepresentation

end Papers.arxiv_2604_08889
