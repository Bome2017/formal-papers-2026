module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2603_26932.PhiSpectrum

import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Walk-Matrix Spectral Characterization and Asymptotic Conjectures (`arXiv:2603.26932v1`)

This module formalizes the walk-matrix spectral characterization theorems, `{0, 1}` witnesses,
and asymptotic satisfaction-frequency conjectures from Section 1.1.1, Section 1.1.2 (line 175),
and Appendix B of Nikita Lvov and Alexander Van Werde, *On the satisfaction frequency of spectral
characterization conditions* (`arXiv:2603.26932v1`), under standard Lean axioms.

## Source correspondence

- Rational-orthogonal cospectrality (l. 175): `bivariateCharPoly_eq_iff_exists_rat_orthogonal`.
- Theorem 1.3 (`\label{thm: WalkSufficientConditionWithLoops}`):
  `isCharacterizedByPhiSpectrum_of_squarefree_det_walkMatrix`.
- `{0, 1}` witness & Erratum 1 (l. 80): `isCharacterizedByPhiSpectrum_counterexampleM₀`,
  `not_isCharacterizedByPhiSpectrumLiteral_counterexample`.
- Conjectures 1.4 & B.1 (`\label{conj: WalkMatrixSquareFree}`, `\label{conj: WithoutSymmetry}`):
  `WalkMatrixSquareFreeConjecture`, `WalkMatrixUnsymmetricConjecture`.
-/

public section

namespace Papers.arxiv_2603_26932

open scoped Matrix

/-! ## 1. Walk Moments and Rational-Orthogonal `Φ`-Cospectrality -/

private lemma dotProduct_mulVec_transpose {R : Type*} [CommSemiring R] {n : ℕ}
    (x y : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma matPolyEquiv_adjugate_charmatrix_coeff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    ((matPolyEquiv M.charmatrix.adjugate).coeff n = 0) ∧
      ∀ j : ℕ, (matPolyEquiv M.charmatrix.adjugate).coeff j =
        (matPolyEquiv M.charmatrix.adjugate).coeff (j + 1) * M +
          (M.charpoly.coeff (j + 1)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  let P : Polynomial (Matrix (Fin n) (Fin n) ℤ) := matPolyEquiv M.charmatrix.adjugate
  have hmul : P * (Polynomial.X - Polynomial.C M) =
      M.charpoly.map (algebraMap ℤ (Matrix (Fin n) (Fin n) ℤ)) := by
    have h := congr_arg matPolyEquiv (Matrix.adjugate_mul M.charmatrix)
    rw [map_mul, Matrix.matPolyEquiv_charmatrix, ← Matrix.charpoly] at h
    exact h.trans (by ext k i j; simp [Polynomial.coeff_map])
  have hdegP : P.coeff n = 0 := by
    by_cases hn0 : n = 0
    · subst hn0; exact Subsingleton.elim _ _
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      by_cases hP0 : P = 0
      · simp [hP0]
      · have hmon : (Polynomial.X - Polynomial.C M).Monic := Polynomial.monic_X_sub_C M
        have hlc : P.leadingCoeff * (Polynomial.X - Polynomial.C M).leadingCoeff ≠ 0 := by
          rw [hmon.leadingCoeff, mul_one]; exact Polynomial.leadingCoeff_ne_zero.mpr hP0
        have hnd : (P * (Polynomial.X - Polynomial.C M)).natDegree = P.natDegree + 1 := by
          rw [Polynomial.natDegree_mul' hlc, Polynomial.natDegree_X_sub_C]
        have hrhs_le : (M.charpoly.map (algebraMap ℤ (Matrix (Fin n) (Fin n) ℤ))).natDegree ≤ n :=
          Polynomial.natDegree_map_le.trans (by simp [M.charpoly_natDegree_eq_dim])
        rw [hmul] at hnd
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨hdegP, fun j ↦ ?_⟩
  have hc := congr_arg (fun q : Polynomial (Matrix (Fin n) (Fin n) ℤ) ↦ q.coeff (j + 1)) hmul
  simp only [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
    Polynomial.coeff_map, Algebra.algebraMap_eq_smul_one] at hc
  exact sub_eq_iff_eq_add'.mp hc

private lemma matPolyEquiv_adjugate_coeff_formula {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (r : ℕ) (hr : r < n) :
    (matPolyEquiv M.charmatrix.adjugate).coeff (n - 1 - r) =
      M ^ r + ∑ s ∈ Finset.range r, (M.charpoly.coeff (n - r + s)) • M ^ s := by
  obtain ⟨hc_top, hc_step⟩ := matPolyEquiv_adjugate_charmatrix_coeff M
  induction r with
  | zero =>
    have h0 := hc_step (n - 1 - 0)
    rw [show n - 1 - 0 + 1 = n by omega, hc_top, zero_mul, zero_add] at h0
    have hlead : M.charpoly.coeff n = 1 := by
      simpa [Polynomial.leadingCoeff, M.charpoly_natDegree_eq_dim] using
        M.charpoly_monic.leadingCoeff
    simp only [Nat.sub_zero] at h0 ⊢
    rw [h0, hlead, pow_zero, Finset.range_zero, Finset.sum_empty, add_zero, one_smul]
  | succ r ih =>
    have hstep := hc_step (n - 1 - (r + 1))
    rw [show n - 1 - (r + 1) + 1 = n - 1 - r by omega, ih (by omega),
      add_mul, Finset.sum_mul, ← pow_succ] at hstep
    rw [hstep, Finset.sum_range_succ', add_assoc]
    congr 1
    rw [show n - (r + 1) + 0 = n - 1 - r by omega, pow_zero]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show n - r + s = n - (r + 1) + (s + 1) by omega, smul_mul_assoc, pow_succ]

private lemma finset_sum_coeff {n : ℕ} (s : Finset (Fin n)) (g : Fin n → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha _ => simp [Finset.sum_insert ha]

private lemma adjugateQuadForm_coeff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ)
    (k : ℕ) :
    (adjugateQuadForm M ζ).coeff k =
      ζ ⬝ᵥ (((matPolyEquiv M.charmatrix.adjugate).coeff k) *ᵥ ζ) := by
  rw [adjugateQuadForm_def]
  let A : Fin n → Fin n → Polynomial ℤ := fun i j ↦ M.charmatrix.adjugate i j
  change (∑ i : Fin n, Polynomial.C (ζ i) * ∑ j : Fin n, A i j * Polynomial.C (ζ j)).coeff k =
    ∑ i : Fin n, ζ i * ∑ j : Fin n, (matPolyEquiv M.charmatrix.adjugate).coeff k i j * ζ j
  rw [finset_sum_coeff]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_C_mul, finset_sum_coeff]
  refine congr_arg (ζ i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  dsimp only [A]
  rw [mul_comm _ (Polynomial.C (ζ j)), Polynomial.coeff_C_mul, matPolyEquiv_coeff_apply, mul_comm]

private lemma pow_eq_sum_lt_of_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    M ^ n = -∑ s ∈ Finset.range n, (M.charpoly.coeff s) • M ^ s := by
  have hCH := Matrix.aeval_self_charpoly M
  have hlt : M.charpoly.natDegree < n + 1 := by
    rw [M.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact Nat.lt_succ_self n
  rw [Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range_succ] at hCH
  have hlead : M.charpoly.coeff n = 1 := by
    simpa [Polynomial.leadingCoeff, M.charpoly_natDegree_eq_dim] using M.charpoly_monic.leadingCoeff
  rwa [hlead, one_smul, add_eq_zero_iff_eq_neg'] at hCH

/-- Equality of bivariate characteristic polynomials implies equality of all walk moments
`ζᵀ M^k ζ = ηᵀ N^k η` (`k : ℕ`). -/
theorem walk_moment_eq_of_bivariateCharPoly_eq {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ}
    {ζ η : Fin n → ℤ} (h : bivariateCharPoly M ζ = bivariateCharPoly N η) (k : ℕ) :
    ζ ⬝ᵥ ((M ^ k) *ᵥ ζ) = η ⬝ᵥ ((N ^ k) *ᵥ η) := by
  have hcp := charpoly_eq_of_bivariateCharPoly_eq h
  have hadj := adjugateQuadForm_eq_of_bivariateCharPoly_eq h
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < n
    · have hc := congr_arg (fun p : Polynomial ℤ ↦ p.coeff (n - 1 - k)) hadj
      rw [adjugateQuadForm_coeff, adjugateQuadForm_coeff,
        matPolyEquiv_adjugate_coeff_formula M k hk,
        matPolyEquiv_adjugate_coeff_formula N k hk] at hc
      have hquad_sum (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
          x ⬝ᵥ ((A ^ k + ∑ s ∈ Finset.range k, (A.charpoly.coeff (n - k + s)) • A ^ s) *ᵥ x) =
            x ⬝ᵥ ((A ^ k) *ᵥ x) +
              ∑ s ∈ Finset.range k, A.charpoly.coeff (n - k + s) * (x ⬝ᵥ ((A ^ s) *ᵥ x)) := by
        simp only [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hquad_sum, hquad_sum, hcp] at hc
      have htail : ∑ s ∈ Finset.range k, N.charpoly.coeff (n - k + s) * (ζ ⬝ᵥ ((M ^ s) *ᵥ ζ)) =
          ∑ s ∈ Finset.range k, N.charpoly.coeff (n - k + s) * (η ⬝ᵥ ((N ^ s) *ᵥ η)) :=
        Finset.sum_congr rfl fun s hs ↦ by rw [ih s (Finset.mem_range.mp hs)]
      linarith
    · have hpow (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
          x ⬝ᵥ ((A ^ k) *ᵥ x) =
            -∑ s ∈ Finset.range n, A.charpoly.coeff s * (x ⬝ᵥ ((A ^ (s + (k - n))) *ᵥ x)) := by
        conv_lhs => rw [show k = n + (k - n) by omega, pow_add, pow_eq_sum_lt_of_charpoly A,
          neg_mul, Finset.sum_mul]
        simp only [Matrix.neg_mulVec, dotProduct_neg, Matrix.sum_mulVec, dotProduct_sum,
          smul_mul_assoc, ← pow_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hpow M ζ, hpow N η, hcp]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hslt : s < n := Finset.mem_range.mp hs
      rw [ih (s + (k - n)) (by omega)]

/-- For symmetric integer matrices `M` and `N`, equality of bivariate characteristic polynomials
implies equality of walk Gram matrices `(walkMatrix M ζ)ᵀ * walkMatrix M ζ`. -/
theorem transpose_walkMatrix_mul_self_eq {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ}
    {ζ η : Fin n → ℤ} (hM : M.IsSymm) (hN : N.IsSymm)
    (h : bivariateCharPoly M ζ = bivariateCharPoly N η) :
    (walkMatrix M ζ)ᵀ * walkMatrix M ζ = (walkMatrix N η)ᵀ * walkMatrix N η := by
  ext i j
  have hsym (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) (hAsym : A.IsSymm) :
      ((walkMatrix A x)ᵀ * walkMatrix A x) i j = x ⬝ᵥ ((A ^ ((i : ℕ) + (j : ℕ))) *ᵥ x) := by
    calc ((walkMatrix A x)ᵀ * walkMatrix A x) i j
        = ((A ^ (i : ℕ)) *ᵥ x) ⬝ᵥ ((A ^ (j : ℕ)) *ᵥ x) := by simp [Matrix.mul_apply, dotProduct]
      _ = x ⬝ᵥ ((A ^ (i : ℕ))ᵀ *ᵥ ((A ^ (j : ℕ)) *ᵥ x)) := dotProduct_mulVec_transpose _ _ _
      _ = x ⬝ᵥ ((A ^ ((i : ℕ) + (j : ℕ))) *ᵥ x) := by
            rw [Matrix.transpose_pow, hAsym.eq, Matrix.mulVec_mulVec, ← pow_add]
  rw [hsym M ζ hM, hsym N η hN]
  exact walk_moment_eq_of_bivariateCharPoly_eq h ((i : ℕ) + (j : ℕ))

private def companionMat {n : ℕ} (φ : Polynomial ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if (j : ℕ) + 1 < n then (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) else -φ.coeff (i : ℕ)

private lemma mul_walkMatrix_eq_walkMatrix_mul_companion {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) :
    M * walkMatrix M ζ = walkMatrix M ζ * companionMat M.charpoly := by
  ext r j
  have hlhs : (M * walkMatrix M ζ) r j = ((M ^ ((j : ℕ) + 1)) *ᵥ ζ) r := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hlhs, Matrix.mul_apply]
  by_cases hj : (j : ℕ) + 1 < n
  · let j' : Fin n := ⟨(j : ℕ) + 1, hj⟩
    rw [Finset.sum_eq_single j']
    · simp [companionMat, hj, j']
    · intro k _ hk
      simp [companionMat, hj, show (k : ℕ) ≠ (j : ℕ) + 1 from fun h ↦ hk (Fin.ext h)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [show (j : ℕ) + 1 = n by omega, pow_eq_sum_lt_of_charpoly M]
    simp only [companionMat, hj, ↓reduceIte, walkMatrix_apply, Matrix.of_apply, mul_neg,
      Finset.sum_neg_distrib, Matrix.neg_mulVec, Pi.neg_apply]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun s ↦ (M.charpoly.coeff s) • M ^ s) n]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]

/-- When `M` and `N` are symmetric `n × n` integer matrices and `walkMatrix M ζ` has nonzero
determinant, `(M, ζ)` and `(N, η)` have the same bivariate characteristic polynomial if and only
if there exists a rational orthogonal matrix `Q` (`Q * Qᵀ = 1`) conjugating `M` to `N` and mapping
`ζ` to `η`. -/
theorem bivariateCharPoly_eq_iff_exists_rat_orthogonal {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℤ} {ζ η : Fin n → ℤ}
    (hM : M.IsSymm) (hN : N.IsSymm) (hW : (walkMatrix M ζ).det ≠ 0) :
    bivariateCharPoly M ζ = bivariateCharPoly N η ↔
      ∃ Q : Matrix (Fin n) (Fin n) ℚ,
        Q * Qᵀ = 1 ∧
          N.map (Int.castRingHom ℚ) = Q * M.map (Int.castRingHom ℚ) * Qᵀ ∧
          (fun i ↦ (η i : ℚ)) = Q *ᵥ (fun i ↦ (ζ i : ℚ)) := by
  refine ⟨fun hPhi ↦ ?_, fun ⟨Q, hQQt, hN_conj, hη_eq⟩ ↦ ?_⟩
  · by_cases hn0 : n = 0
    · subst hn0; exact ⟨1, by simp, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hcp := charpoly_eq_of_bivariateCharPoly_eq hPhi
    have hgram := transpose_walkMatrix_mul_self_eq hM hN hPhi
    let ιℚ : ℤ →+* ℚ := Int.castRingHom ℚ
    let WMℚ : Matrix (Fin n) (Fin n) ℚ := (walkMatrix M ζ).map ιℚ
    let WNℚ : Matrix (Fin n) (Fin n) ℚ := (walkMatrix N η).map ιℚ
    have hWMℚ_unit : IsUnit WMℚ.det := by
      have hdet : WMℚ.det = ιℚ (walkMatrix M ζ).det := (RingHom.map_det ιℚ (walkMatrix M ζ)).symm
      rw [hdet]; exact IsUnit.mk0 _ (by simpa [ιℚ] using hW)
    have hWMt_unit : IsUnit WMℚᵀ.det := by rwa [Matrix.det_transpose]
    let Q : Matrix (Fin n) (Fin n) ℚ := WNℚ * WMℚ⁻¹
    have hQ_WM : Q * WMℚ = WNℚ := by
      simp [Q, Matrix.mul_assoc, Matrix.nonsing_inv_mul WMℚ hWMℚ_unit]
    have hgramℚ : WMℚᵀ * WMℚ = WNℚᵀ * WNℚ := by
      simpa [WMℚ, WNℚ, ← Matrix.transpose_map, ← Matrix.map_mul] using
        congr_arg (Matrix.map · ιℚ) hgram
    have hQtQ : Qᵀ * Q = 1 := by
      have hmid : WMℚᵀ * (Qᵀ * Q) * WMℚ = WMℚᵀ * WMℚ := by
        calc WMℚᵀ * (Qᵀ * Q) * WMℚ = (Q * WMℚ)ᵀ * (Q * WMℚ) := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = WMℚᵀ * WMℚ := by rw [hQ_WM, ← hgramℚ]
      calc Qᵀ * Q
          = (WMℚᵀ⁻¹ * WMℚᵀ) * (Qᵀ * Q) * (WMℚ * WMℚ⁻¹) := by
              rw [Matrix.nonsing_inv_mul WMℚᵀ hWMt_unit, Matrix.mul_nonsing_inv WMℚ hWMℚ_unit,
                Matrix.one_mul, Matrix.mul_one]
        _ = WMℚᵀ⁻¹ * (WMℚᵀ * (Qᵀ * Q) * WMℚ) * WMℚ⁻¹ := by simp [Matrix.mul_assoc]
        _ = (WMℚᵀ⁻¹ * WMℚᵀ) * (WMℚ * WMℚ⁻¹) := by rw [hmid]; simp [Matrix.mul_assoc]
        _ = 1 := by
              rw [Matrix.nonsing_inv_mul WMℚᵀ hWMt_unit, Matrix.mul_nonsing_inv WMℚ hWMℚ_unit,
                Matrix.mul_one]
    have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
    have hQM : Q * M.map ιℚ = N.map ιℚ * Q := by
      let Cℚ : Matrix (Fin n) (Fin n) ℚ := (companionMat M.charpoly).map ιℚ
      have hMC : M.map ιℚ * WMℚ = WMℚ * Cℚ := by
        simpa [WMℚ, Cℚ, Matrix.map_mul] using
          congr_arg (Matrix.map · ιℚ) (mul_walkMatrix_eq_walkMatrix_mul_companion M ζ)
      have hNC : N.map ιℚ * WNℚ = WNℚ * Cℚ := by
        have := mul_walkMatrix_eq_walkMatrix_mul_companion N η
        rw [← hcp] at this
        simpa [WNℚ, Cℚ, Matrix.map_mul] using congr_arg (Matrix.map · ιℚ) this
      have hmulW : (Q * M.map ιℚ) * WMℚ = (N.map ιℚ * Q) * WMℚ := by
        rw [Matrix.mul_assoc, hMC, ← Matrix.mul_assoc, hQ_WM, ← hNC, ← hQ_WM, ← Matrix.mul_assoc]
      calc Q * M.map ιℚ
          = ((Q * M.map ιℚ) * WMℚ) * WMℚ⁻¹ := by
              rw [Matrix.mul_assoc (Q * M.map ιℚ) WMℚ WMℚ⁻¹,
                Matrix.mul_nonsing_inv WMℚ hWMℚ_unit, Matrix.mul_one]
        _ = N.map ιℚ * Q := by
              rw [hmulW, Matrix.mul_assoc (N.map ιℚ * Q) WMℚ WMℚ⁻¹,
                Matrix.mul_nonsing_inv WMℚ hWMℚ_unit, Matrix.mul_one]
    have hN_conj : N.map ιℚ = Q * M.map ιℚ * Qᵀ := by
      rw [hQM, Matrix.mul_assoc, hQQt, Matrix.mul_one]
    have hQ_zeta : (fun i ↦ (η i : ℚ)) = Q *ᵥ (fun i ↦ (ζ i : ℚ)) := by
      let idx0 : Fin n := ⟨0, hn_pos⟩
      have hWM0 : WMℚ *ᵥ Pi.single idx0 1 = fun i ↦ (ζ i : ℚ) := by ext i; simp [WMℚ, ιℚ, idx0]
      have hWN0 : WNℚ *ᵥ Pi.single idx0 1 = fun i ↦ (η i : ℚ) := by ext i; simp [WNℚ, ιℚ, idx0]
      rw [← hWM0, Matrix.mulVec_mulVec, hQ_WM, hWN0]
    exact ⟨Q, hQQt, hN_conj, hQ_zeta⟩
  · let liftℚ : Polynomial (Polynomial ℤ) →+* Polynomial (Polynomial ℚ) :=
      Polynomial.mapRingHom (Polynomial.mapRingHom (Int.castRingHom ℚ))
    have hinj : Function.Injective (Polynomial.map (Polynomial.mapRingHom (Int.castRingHom ℚ))) :=
      Polynomial.map_injective _ (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
    apply hinj
    let ιℚ' : ℚ →+* Polynomial (Polynomial ℚ) :=
      (Polynomial.C : Polynomial ℚ →+* Polynomial (Polynomial ℚ)).comp Polynomial.C
    let tℚ : Polynomial (Polynomial ℚ) := Polynomial.C (Polynomial.X : Polynomial ℚ)
    have hlift_biv (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
        liftℚ (bivariateCharPoly A x) =
          ((Polynomial.X : Polynomial (Polynomial ℚ)) •
              (1 : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℚ))) -
            (A.map (Int.castRingHom ℚ)).map ιℚ' -
            tℚ • (Matrix.vecMulVec (fun i ↦ (x i : ℚ)) (fun i ↦ (x i : ℚ))).map ιℚ').det := by
      rw [bivariateCharPoly_def, RingHom.map_det liftℚ]; congr 1; ext i j : 2
      by_cases hij : i = j <;>
        simp [RingHom.mapMatrix_apply, Matrix.vecMulVec_apply, liftℚ, ιℚ', tℚ, hij]
    change liftℚ (bivariateCharPoly M ζ) = liftℚ (bivariateCharPoly N η)
    rw [hlift_biv M ζ, hlift_biv N η, hN_conj, hη_eq]
    let Q' : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℚ)) := Q.map ιℚ'
    have hQQ' : Q' * Q'ᵀ = 1 := by
      rw [← Matrix.transpose_map, ← Matrix.map_mul, hQQt]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    let ζℚ : Fin n → ℚ := fun i ↦ (ζ i : ℚ)
    have hvec : Matrix.vecMulVec (Q *ᵥ ζℚ) (Q *ᵥ ζℚ) = Q * Matrix.vecMulVec ζℚ ζℚ * Qᵀ := by
      ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    have hconj : (Polynomial.X : Polynomial (Polynomial ℚ)) •
          (1 : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℚ))) -
        (Q * M.map (Int.castRingHom ℚ) * Qᵀ).map ιℚ' -
        tℚ • (Matrix.vecMulVec (Q *ᵥ ζℚ) (Q *ᵥ ζℚ)).map ιℚ' =
          Q' * ((Polynomial.X : Polynomial (Polynomial ℚ)) •
              (1 : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℚ))) -
            (M.map (Int.castRingHom ℚ)).map ιℚ' -
            tℚ • (Matrix.vecMulVec ζℚ ζℚ).map ιℚ') * Q'ᵀ := by
      rw [hvec]; simp only [Matrix.map_mul, Matrix.transpose_map, Q']
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · congr 1; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ']
      · simp [Matrix.mul_assoc]
    change _ = ((Polynomial.X : Polynomial (Polynomial ℚ)) • 1 -
        (Q * M.map (Int.castRingHom ℚ) * Qᵀ).map ιℚ' -
        tℚ • (Matrix.vecMulVec (Q *ᵥ ζℚ) (Q *ᵥ ζℚ)).map ιℚ').det
    rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul Q' Q'ᵀ,
      hQQ', Matrix.det_one, one_mul]

/-! ## 2. Square-Free Walk Determinant Implies `Φ`-Characterization -/

private lemma walkMatrix_shift_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ)
    (a : ℤ) :
    (walkMatrix (M - a • 1) ζ).det = (walkMatrix M ζ).det ∧
      ∃ U : Matrix (Fin n) (Fin n) ℤ,
        U.det = 1 ∧ walkMatrix (M - a • 1) ζ = walkMatrix M ζ * U := by
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦
    if (i : ℕ) ≤ (j : ℕ) then ((j : ℕ).choose (i : ℕ) : ℤ) * (-a) ^ ((j : ℕ) - (i : ℕ)) else 0
  have hU_tri : U.IsUpperTriangular := fun i j hij ↦ by
    have hnot : ¬ ((i : ℕ) ≤ (j : ℕ)) := not_le.mpr (show (j : ℕ) < (i : ℕ) from hij)
    simp only [U, Matrix.of_apply, hnot, ↓reduceIte]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [U]
  have hnat (m : ℕ) : (m : Matrix (Fin n) (Fin n) ℤ) = (m : ℤ) • 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, ih, Nat.cast_succ, add_smul, one_smul]
  have hmul : walkMatrix (M - a • 1) ζ = walkMatrix M ζ * U := by
    ext r j
    have hcomm : Commute M ((-a) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
      rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_right (-a) M
    have hpow : (M - a • (1 : Matrix (Fin n) (Fin n) ℤ)) ^ (j : ℕ) =
        ∑ k ∈ Finset.range ((j : ℕ) + 1),
          (((j : ℕ).choose k : ℤ) * (-a) ^ ((j : ℕ) - k)) • M ^ k := by
      rw [sub_eq_add_neg, ← neg_smul, hcomm.add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_pow, one_pow, hnat, mul_smul_comm, Matrix.mul_one, mul_smul_comm, Matrix.mul_one,
        smul_smul]
    rw [walkMatrix_apply, hpow, Matrix.mul_apply]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    symm
    have hsplit : ∑ i : Fin n, walkMatrix M ζ r i * U i j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) ≤ (j : ℕ)),
          (((j : ℕ).choose (i : ℕ) : ℤ) * (-a) ^ ((j : ℕ) - (i : ℕ))) *
            ((M ^ (i : ℕ)) *ᵥ ζ) r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : (i : ℕ) ≤ (j : ℕ) <;>
        simp only [U, Matrix.of_apply, hij, ↓reduceIte, walkMatrix_apply, mul_zero, mul_comm]
    rw [hsplit]
    refine Finset.sum_bij (fun (i : Fin n) _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    have hkj : k ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ⟨⟨k, lt_of_le_of_lt hkj j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩
  refine ⟨by rw [hmul, Matrix.det_mul, hU_det, mul_one], U, hU_det, hmul⟩

private lemma finrank_range_walkMatrix_mod_ge {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (hdet_ne : W.det ≠ 0) {p : ℕ} [Fact p.Prime] (hp2 : ¬ ((p : ℤ) ^ 2 ∣ W.det)) :
    n - 1 ≤ Module.finrank (ZMod p)
      (LinearMap.range (Matrix.mulVecLin (W.map (Int.castRingHom (ZMod p))))) := by
  obtain ⟨Ls, Rs, d, _, _, hSNF⟩ := W.exists_smith_normal_form_of_det_ne_zero hdet_ne
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hp2_prod : ¬ ((p : ℤ) ^ 2 ∣ ∏ i : Fin n, d i) := fun hdiv ↦ hp2 <| by
    have hdet_eq : (Ls : Matrix (Fin n) (Fin n) ℤ).det * W.det *
        (Rs : Matrix (Fin n) (Fin n) ℤ).det = ∏ i : Fin n, d i := by
      simpa [Matrix.det_mul, Matrix.det_diagonal] using congr_arg Matrix.det hSNF
    have hL_u := (Matrix.isUnit_iff_isUnit_det _).mp Ls.isUnit
    have hR_u := (Matrix.isUnit_iff_isUnit_det _).mp Rs.isUnit
    rcases Int.isUnit_iff.mp hL_u with hL | hL <;> rcases Int.isUnit_iff.mp hR_u with hR | hR <;>
      · rw [hL, hR] at hdet_eq
        exact dvd_trans hdiv ⟨(Ls : Matrix (Fin n) (Fin n) ℤ).det *
          (Rs : Matrix (Fin n) (Fin n) ℤ).det, by rw [hL, hR]; linarith⟩
  let Z : Finset (Fin n) := Finset.univ.filter (fun i ↦ φ (d i) = 0)
  have hZ_card : Z.card ≤ 1 := by
    by_contra hgt
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (not_le.mp hgt)
    have hd₁ : (p : ℤ) ∣ d i₁ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Finset.mem_filter.mp hi₁).2
    have hd₂ : (p : ℤ) ∣ d i₂ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Finset.mem_filter.mp hi₂).2
    have hsub_dvd := Finset.prod_dvd_prod_of_subset ({i₁, i₂} : Finset (Fin n)) Finset.univ d
      (Finset.subset_univ _)
    rw [Finset.prod_pair hne] at hsub_dvd
    exact hp2_prod (sq (p : ℤ) ▸ dvd_trans (mul_dvd_mul hd₁ hd₂) hsub_dvd)
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ φ (d i) ≠ 0)
  have hS_card : n - 1 ≤ S.card := by
    have hpart : S.card + Z.card = n := by
      simpa [S, Z, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (fun i ↦ φ (d i) ≠ 0)
    omega
  let Lbar : Matrix (Fin n) (Fin n) (ZMod p) := (Ls : Matrix (Fin n) (Fin n) ℤ).map φ
  let Linv : Matrix (Fin n) (Fin n) (ZMod p) := ((Ls⁻¹ : _) : Matrix (Fin n) (Fin n) ℤ).map φ
  have hLinvL : Linv * Lbar = 1 := by simp [Linv, Lbar, ← Matrix.map_mul]
  have hSNF_mod : Lbar * W.map φ * (Rs : Matrix (Fin n) (Fin n) ℤ).map φ =
      Matrix.diagonal (φ ∘ d) := by
    simpa [Lbar, Matrix.map_mul, Matrix.diagonal_map (map_zero φ), Function.comp_def] using
      congr_arg (Matrix.map · φ) hSNF
  have hW_diag : W.map φ * (Rs : Matrix (Fin n) (Fin n) ℤ).map φ =
      Linv * Matrix.diagonal (φ ∘ d) := by
    rw [← Matrix.one_mul (W.map φ * _), ← hLinvL, Matrix.mul_assoc, ← Matrix.mul_assoc Lbar,
      hSNF_mod]
  let bvec : S → LinearMap.range (Matrix.mulVecLin (W.map φ)) := fun i ↦
    ⟨Linv *ᵥ Pi.single i.1 1, ⟨(Rs : Matrix (Fin n) (Fin n) ℤ).map φ *ᵥ Pi.single i.1 (φ (d i.1))⁻¹,
      by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hW_diag, ← Matrix.mulVec_mulVec]
        congr 1; ext k
        by_cases hki : k = i.1
        · subst hki
          have hdi : (d i.1 : ZMod p) ≠ 0 := (Finset.mem_filter.mp i.2).2
          simp [hdi]
        · simp [hki]⟩⟩
  have hb_li : LinearIndependent (ZMod p) bvec := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc' := congr_arg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, bvec, ZeroMemClass.coe_zero] at hc'
    have hLmul : Lbar *ᵥ (∑ i : S, c i • (Linv *ᵥ Pi.single i.1 (1 : ZMod p))) = 0 := by
      rw [hc', Matrix.mulVec_zero]
    have hLLinv : Lbar * Linv = 1 := mul_eq_one_comm.mp hLinvL
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hLLinv,
      Matrix.one_mulVec] at hLmul
    exact fun i ↦ by simpa [Pi.single_apply] using congr_fun hLmul i.1
  calc n - 1 ≤ S.card := hS_card
    _ = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Module.finrank (ZMod p) (LinearMap.range (Matrix.mulVecLin (W.map φ))) :=
        hb_li.fintype_card_le_finrank

private def dotProdForm {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K) : (Fin n → K) →ₗ[K] K where
  toFun x := v ⬝ᵥ x
  map_add' := dotProduct_add v
  map_smul' c x := by simp [dotProduct_smul]

private lemma finrank_ker_dotProdForm {K : Type*} [Field K] {n : ℕ} {v : Fin n → K}
    {j₀ : Fin n} (hv : v j₀ ≠ 0) :
    Module.finrank K (LinearMap.ker (dotProdForm v)) = n - 1 := by
  have hsurj : Function.Surjective (dotProdForm v) := fun c ↦
    ⟨Pi.single j₀ ((v j₀)⁻¹ * c), by simp [dotProdForm, hv]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotProdForm v)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at hrn
  omega

private lemma span_powers_stabilizes {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : V →ₗ[K] V) (x : V) (m : ℕ) :
    let Sm := fun k : ℕ ↦ Submodule.span K (Set.range fun i : Fin k ↦ (f ^ ((i : ℕ) + 1)) x)
    Module.finrank K (Sm (m + 1)) ≤ m → Sm m = Sm (m + 1) := by
  classical
  intro Sm hfin
  have hpow_succ (a : ℕ) : (f ^ (a + 1)) x = f ((f ^ a) x) := by rw [pow_succ']; rfl
  have hmono_step : Sm m ≤ Sm (m + 1) := Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩; exact ⟨⟨i, lt_trans i.2 (Nat.lt_succ_self m)⟩, rfl⟩)
  by_cases hlt : Module.finrank K (Sm m) < m
  · have hdep : ¬ LinearIndependent K (fun i : Fin m ↦ (f ^ ((i : ℕ) + 1)) x) := fun hli ↦ by
      have heq := finrank_span_eq_card hli
      simp only [Fintype.card_fin] at heq
      exact absurd heq (ne_of_lt hlt)
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨c, hc0, j₀, hj₀⟩
    let supp : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ c i ≠ 0)
    have hsupp : supp.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    let r := supp.max' hsupp
    have hr_mem : r ∈ supp := Finset.max'_mem supp hsupp
    have hcr : c r ≠ 0 := (Finset.mem_filter.mp hr_mem).2
    have hr_in : (f ^ ((r : ℕ) + 1)) x ∈ Sm (r : ℕ) := by
      let term : Fin m → V := fun i ↦ c i • (f ^ ((i : ℕ) + 1)) x
      have hsum_split : term r + ∑ i ∈ supp.erase r, term i = 0 := by
        rw [Finset.add_sum_erase supp term hr_mem, ← hc0]
        refine Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ ?_
        have hci : c i = 0 := by simpa [supp] using hi
        simp [term, hci]
      have hfr : (f ^ ((r : ℕ) + 1)) x =
          ∑ i ∈ supp.erase r, (-(c r)⁻¹ * c i) • (f ^ ((i : ℕ) + 1)) x := by
        have h2 := congr_arg ((c r)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsum_split)
        dsimp only [term] at h2
        rw [inv_smul_smul₀ hcr, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
        exact h2.trans (Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← neg_smul, neg_mul])
      rw [hfr]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
      have hi_le : i ≤ r := Finset.le_max' supp i (Finset.mem_of_mem_erase hi)
      have hi_ne : i ≠ r := (Finset.mem_erase.mp hi).1
      exact Submodule.subset_span ⟨⟨(i : ℕ), lt_of_le_of_ne hi_le (fun h ↦ hi_ne (Fin.ext h))⟩, rfl⟩
    have hinv (k : ℕ) : (f ^ (k + 1)) x ∈ Sm (r : ℕ) := by
      induction k with
      | zero =>
        by_cases hr0 : (r : ℕ) = 0
        · simpa [hr0] using hr_in
        · exact Submodule.subset_span ⟨⟨0, Nat.pos_of_ne_zero hr0⟩, rfl⟩
      | succ k ih =>
        by_cases hkr : k + 1 < (r : ℕ)
        · exact Submodule.subset_span ⟨⟨k + 1, hkr⟩, rfl⟩
        · by_cases hkeq : k + 1 = (r : ℕ)
          · rw [hkeq]; exact hr_in
          · rw [hpow_succ (k + 1)]
            refine Submodule.span_induction ?_ (by simp)
              (fun u w _ _ hu hw ↦ by rw [map_add]; exact add_mem hu hw)
              (fun a u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ hu) ih
            rintro _ ⟨j, rfl⟩
            rw [← hpow_succ ((j : ℕ) + 1)]
            by_cases hjr : (j : ℕ) + 1 < (r : ℕ)
            · exact Submodule.subset_span ⟨⟨(j : ℕ) + 1, hjr⟩, rfl⟩
            · rw [show (j : ℕ) + 1 = (r : ℕ) by omega]; exact hr_in
    have hle2 : Sm (m + 1) ≤ Sm (r : ℕ) :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hinv i)
    have hmono : Sm (r : ℕ) ≤ Sm m := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩; exact ⟨⟨i, lt_trans i.2 r.2⟩, rfl⟩)
    exact le_antisymm hmono_step (hle2.trans hmono)
  · have hge : m ≤ Module.finrank K (Sm m) := not_lt.mp hlt
    have hdim1 : Module.finrank K (Sm m) = m :=
      le_antisymm ((Submodule.finrank_mono hmono_step).trans hfin) hge
    have hdim2 : Module.finrank K (Sm (m + 1)) = m :=
      le_antisymm hfin (hge.trans (Submodule.finrank_mono hmono_step))
    exact Submodule.eq_of_le_of_finrank_eq hmono_step (hdim1.trans hdim2.symm)

private lemma exists_shifted_hyperplane_walk {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℤ} {ζ η : Fin n → ℤ}
    (hM : M.IsSymm) (hW : Squarefree (walkMatrix M ζ).det)
    {L : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hAAt : A * Aᵀ = ((L : ℤ) ^ 2) • 1) (hAM : A * M = N * A)
    (hAW : A * walkMatrix M ζ = (L : ℤ) • walkMatrix N η)
    {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hpL : p ∣ L)
    {i₀ j₀ : Fin n} (hij₀ : ¬ ((p : ℤ) ∣ A i₀ j₀)) :
    2 ≤ n ∧ ∃ a : ℤ,
      let B := M - a • 1
      let v : Fin n → ℤ := fun j ↦ A i₀ j
      let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
      (walkMatrix B ζ).det = (walkMatrix M ζ).det ∧
        B.IsSymm ∧
        (∀ i : Fin n, (p : ℤ) ∣ (B *ᵥ v) i) ∧
        ((p : ℤ) ^ 2 ∣ v ⬝ᵥ (B *ᵥ v)) ∧
        (φ ∘ v) ⬝ᵥ (φ ∘ v) = 0 ∧
        (∀ x : Fin n → ZMod p,
          x ∈ LinearMap.range (Matrix.mulVecLin ((walkMatrix B ζ).map φ)) ↔
            (φ ∘ v) ⬝ᵥ x = 0) := by
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hpL_int : (p : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr hpL
  have hφL : φ (L : ℤ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpL_int
  let v : Fin n → ℤ := fun j ↦ A i₀ j
  let vbar : Fin n → ZMod p := φ ∘ v
  have hvj₀ : vbar j₀ ≠ 0 := fun h0 ↦ hij₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have hvv_eq : v ⬝ᵥ v = (L : ℤ) ^ 2 := by
    simpa [v, Matrix.mul_apply, dotProduct] using congr_fun (congr_fun hAAt i₀) i₀
  have hp2_vv : (p : ℤ) ^ 2 ∣ v ⬝ᵥ v := hvv_eq ▸ pow_dvd_pow_of_dvd hpL_int 2
  have hn2 : 2 ≤ n := by
    by_cases hn0 : n = 0
    · exact Fin.elim0 (hn0 ▸ i₀)
    · by_cases hn1 : n = 1
      · subst hn1
        have hj0 : j₀ = 0 := Subsingleton.elim _ _; subst hj0
        have hv0 : v ⬝ᵥ v = v 0 ^ 2 := by simp [dotProduct, sq]
        rw [hv0] at hp2_vv
        have hdiv : (p : ℤ) ∣ v 0 := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
          (dvd_trans (dvd_pow_self (p : ℤ) (by norm_num)) hp2_vv)
        exact False.elim (hij₀ hdiv)
      · omega
  let Abar := A.map φ; let Mbar := M.map φ; let Nbar := N.map φ
  let Wbar := (walkMatrix M ζ).map φ
  have hAW_mod : Abar * Wbar = 0 := by
    rw [← Matrix.map_mul, hAW]; ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_mul, hφL, zero_mul,
      Matrix.zero_apply]
  have hAM_mod : Abar * Mbar = Nbar * Abar := by
    simpa [Abar, Mbar, Nbar, Matrix.map_mul] using congr_arg (Matrix.map · φ) hAM
  let K : Submodule (ZMod p) (Fin n → ZMod p) := LinearMap.ker (Matrix.mulVecLin Abar)
  have hW_le_K : LinearMap.range (Matrix.mulVecLin Wbar) ≤ K := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hAW_mod, Matrix.zero_mulVec]
  have hK_le_dotV : K ≤ LinearMap.ker (dotProdForm vbar) := fun x hx ↦ by
    simpa [dotProdForm, vbar, v, Abar, Matrix.mulVec, dotProduct] using congr_fun hx i₀
  have hfin_dotV := finrank_ker_dotProdForm hvj₀
  have hp2_not_W : ¬ ((p : ℤ) ^ 2 ∣ (walkMatrix M ζ).det) :=
    (int_squarefree_iff_forall_prime_not_sq_dvd _).mp hW p hp
  have hfin_W := finrank_range_walkMatrix_mod_ge hW.ne_zero hp2_not_W
  have hfin_K : Module.finrank (ZMod p) K = n - 1 :=
    le_antisymm (hfin_dotV ▸ Submodule.finrank_mono hK_le_dotV)
      (hfin_W.trans (Submodule.finrank_mono hW_le_K))
  have hW_eq_K : LinearMap.range (Matrix.mulVecLin Wbar) = K :=
    Submodule.eq_of_le_of_finrank_eq hW_le_K
      (le_antisymm (hfin_K ▸ Submodule.finrank_mono hW_le_K) (hfin_K ▸ hfin_W))
  have hK_eq_dotV : K = LinearMap.ker (dotProdForm vbar) :=
    Submodule.eq_of_le_of_finrank_eq hK_le_dotV (hfin_K.trans hfin_dotV.symm)
  have hmem_K (x : Fin n → ZMod p) : x ∈ K ↔ vbar ⬝ᵥ x = 0 := by rw [hK_eq_dotV]; rfl
  have hK_inv (x : Fin n → ZMod p) (hx : x ∈ K) : Mbar *ᵥ x ∈ K := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    rw [Matrix.mulVec_mulVec, hAM_mod, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have hMbar_sym : Mbarᵀ = Mbar := by rw [← Matrix.transpose_map, hM.eq]
  let abar : ZMod p := (Mbar *ᵥ vbar) j₀ * (vbar j₀)⁻¹
  have hMv_eq : Mbar *ᵥ vbar = abar • vbar := by
    have horth (x : Fin n → ZMod p) (hx : vbar ⬝ᵥ x = 0) :
        (Mbar *ᵥ vbar - abar • vbar) ⬝ᵥ x = 0 := by
      have hMx : vbar ⬝ᵥ (Mbar *ᵥ x) = 0 := (hmem_K _).mp (hK_inv x ((hmem_K x).mpr hx))
      rw [sub_dotProduct, smul_dotProduct, dotProduct_mulVec_transpose, hMbar_sym, hMx, hx,
        smul_zero, sub_zero]
    ext j; simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hjj₀ : j = j₀
    · subst hjj₀; simp [abar, mul_assoc, inv_mul_cancel₀ hvj₀]
    · let u := Mbar *ᵥ vbar - abar • vbar
      have huj₀ : u j₀ = 0 := by simp [u, abar, mul_assoc, inv_mul_cancel₀ hvj₀]
      let x : Fin n → ZMod p := Pi.single j (vbar j₀) - Pi.single j₀ (vbar j)
      have hux : u ⬝ᵥ x = 0 := horth x (by simp [x, dotProduct_sub, mul_comm])
      simp only [x, dotProduct_sub, dotProduct_single, huj₀, zero_mul, sub_zero] at hux
      exact sub_eq_zero.mp ((mul_eq_zero.mp hux).resolve_right hvj₀)
  let a : ℤ := abar.val
  have hφa : φ a = abar := by simp [φ, a]
  let B : Matrix (Fin n) (Fin n) ℤ := M - a • 1
  have hB_sym : B.IsSymm := by simp [Matrix.IsSymm, B, Matrix.transpose_sub, hM.eq]
  let Bbar : Matrix (Fin n) (Fin n) (ZMod p) := B.map φ
  have hBbar_eq : Bbar = Mbar - abar • 1 := by
    ext i j
    simp only [Bbar, B, Mbar, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, map_sub, map_mul, hφa]
    split_ifs <;> simp
  have hBv_mod : Bbar *ᵥ vbar = 0 := by
    rw [hBbar_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv_eq, sub_self]
  have hp_Bv (i : Fin n) : (p : ℤ) ∣ (B *ᵥ v) i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by simpa [Bbar, vbar, φ, Matrix.mulVec, dotProduct] using congr_fun hBv_mod i)
  have hp2_vBv : (p : ℤ) ^ 2 ∣ v ⬝ᵥ (B *ᵥ v) := by
    have hAB : A * B = (N - a • 1) * A := by
      dsimp only [B]
      rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hAM]
    have hABA : (A * B * Aᵀ) i₀ i₀ = (L : ℤ) ^ 2 * (N - a • 1) i₀ i₀ := by
      rw [hAB, Matrix.mul_assoc, hAAt, Matrix.mul_smul, Matrix.mul_one]; simp
    have hlhs : (A * B * Aᵀ) i₀ i₀ = v ⬝ᵥ (B *ᵥ v) := by
      simp only [v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hlhs, hABA]
    exact dvd_trans (pow_dvd_pow_of_dvd hpL_int 2) (dvd_mul_right ((L : ℤ) ^ 2) _)
  have hvbar_orth : vbar ⬝ᵥ vbar = 0 := by
    have hmod : φ (v ⬝ᵥ v) = vbar ⬝ᵥ vbar := by simp [vbar, φ, dotProduct]
    rw [← hmod]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (dvd_trans (dvd_pow_self (p : ℤ) (by norm_num)) hp2_vv)
  obtain ⟨hWB_det, U, hU_det, hWB_eq⟩ := walkMatrix_shift_det M ζ a
  have hWB_range : LinearMap.range (Matrix.mulVecLin ((walkMatrix B ζ).map φ)) = K := by
    have hUbar_unit : IsUnit (U.map φ).det := by
      have hd : (U.map φ).det = φ U.det := (RingHom.map_det φ U).symm
      rw [hd, hU_det, map_one]; exact isUnit_one
    have hWBbar : (walkMatrix B ζ).map φ = Wbar * U.map φ := by
      change (walkMatrix (M - a • 1) ζ).map φ = Wbar * U.map φ; rw [hWB_eq, Matrix.map_mul]
    rw [← hW_eq_K, hWBbar]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩; refine ⟨U.map φ *ᵥ x, ?_⟩
      simp [Matrix.mulVec_mulVec]
    · rintro _ ⟨x, rfl⟩; refine ⟨(U.map φ)⁻¹ *ᵥ x, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (U.map φ) hUbar_unit, Matrix.mul_one]
  refine ⟨hn2, a, hWB_det, hB_sym, hp_Bv, hp2_vBv, hvbar_orth, fun x ↦ ?_⟩
  rw [hWB_range, hmem_K]

private lemma exists_walk_comb_divisible {m : ℕ}
    {B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ} {ζ v : Fin (m + 2) → ℤ}
    (hB_sym : B.IsSymm)
    {p : ℕ} [Fact p.Prime] {j₀ : Fin (m + 2)}
    (hij₀ : ¬ ((p : ℤ) ∣ v j₀))
    (hp_Bv : ∀ i, (p : ℤ) ∣ (B *ᵥ v) i)
    (hp2_vBv : (p : ℤ) ^ 2 ∣ v ⬝ᵥ (B *ᵥ v))
    (hv_orth : (Int.castRingHom (ZMod p) ∘ v) ⬝ᵥ (Int.castRingHom (ZMod p) ∘ v) = 0)
    (hWB_mem : ∀ x : Fin (m + 2) → ZMod p,
      x ∈ LinearMap.range (Matrix.mulVecLin ((walkMatrix B ζ).map (Int.castRingHom (ZMod p)))) ↔
        (Int.castRingHom (ZMod p) ∘ v) ⬝ᵥ x = 0) :
    ∃ c : Fin m → ℤ,
      let w0 := (B ^ m) *ᵥ ζ + ∑ k : Fin m, c k • ((B ^ (k : ℕ)) *ᵥ ζ)
      (∀ i, (p : ℤ) ∣ (B *ᵥ w0) i) ∧ ((p : ℤ) ^ 2 ∣ v ⬝ᵥ (B *ᵥ w0)) := by
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let vbar : Fin (m + 2) → ZMod p := φ ∘ v
  let Bbar : Matrix (Fin (m + 2)) (Fin (m + 2)) (ZMod p) := B.map φ
  let WBbar := (walkMatrix B ζ).map φ
  let zetabar : Fin (m + 2) → ZMod p := φ ∘ ζ
  have hvj₀ : vbar j₀ ≠ 0 := fun h0 ↦ hij₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have hv_ne : vbar ≠ 0 := fun h0 ↦ hvj₀ (congr_fun h0 j₀)
  let K : Submodule (ZMod p) (Fin (m + 2) → ZMod p) := LinearMap.ker (dotProdForm vbar)
  have hWB_range : LinearMap.range (Matrix.mulVecLin WBbar) = K := by ext x; exact hWB_mem x
  have hfin_K : Module.finrank (ZMod p) K = m + 1 := finrank_ker_dotProdForm hvj₀
  have hBv_mod : Bbar *ᵥ vbar = 0 := by
    ext i
    have hi : φ ((B *ᵥ v) i) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hp_Bv i)
    simpa [Bbar, vbar, φ, Matrix.mulVec, dotProduct] using hi
  have hBbar_sym : Bbarᵀ = Bbar := by rw [← Matrix.transpose_map, hB_sym.eq]
  have hKB_inv (x : Fin (m + 2) → ZMod p) (_ : x ∈ K) : Bbar *ᵥ x ∈ K := by
    change vbar ⬝ᵥ (Bbar *ᵥ x) = 0
    rw [← hBbar_sym, ← dotProduct_mulVec_transpose, hBv_mod, zero_dotProduct]
  have hcol_WBbar (j : Fin (m + 2)) : WBbar *ᵥ Pi.single j 1 = (Bbar ^ (j : ℕ)) *ᵥ zetabar := by
    have hmap := walkMatrix_map φ B ζ; ext i
    simpa [WBbar, Bbar, zetabar] using congr_fun (congr_fun hmap i) j
  have hpow_in_K (k : ℕ) : (Bbar ^ k) *ᵥ zetabar ∈ K := by
    induction k with
    | zero =>
      have h0 : WBbar *ᵥ Pi.single 0 1 ∈ LinearMap.range (Matrix.mulVecLin WBbar) :=
        ⟨Pi.single 0 1, rfl⟩
      rw [hWB_range, hcol_WBbar] at h0; simpa using h0
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hKB_inv _ ih
  let T : K →ₗ[ZMod p] K :=
    { toFun := fun x ↦ ⟨Bbar *ᵥ x.1, hKB_inv x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add Bbar x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul Bbar c x.1) }
  let vk : K := ⟨vbar, hv_orth⟩
  have hvk_ne : vk ≠ 0 := fun h0 ↦ hv_ne (congr_arg Subtype.val h0)
  have hvk_span_le : (ZMod p ∙ vk) ≤ LinearMap.ker T :=
    (Submodule.span_singleton_le_iff_mem vk (LinearMap.ker T)).mpr (Subtype.ext hBv_mod)
  have hrng_le : Module.finrank (ZMod p) (LinearMap.range T) ≤ m := by
    have hker_ge : 1 ≤ Module.finrank (ZMod p) (LinearMap.ker T) := by
      simpa [finrank_span_singleton hvk_ne] using Submodule.finrank_mono hvk_span_le
    have hrn := LinearMap.finrank_range_add_finrank_ker T; rw [hfin_K] at hrn; omega
  let z0 : K := ⟨zetabar, by simpa using hpow_in_K 0⟩
  have hT_pow (k : ℕ) : ((T ^ k) z0).1 = (Bbar ^ k) *ᵥ zetabar := by
    induction k with
    | zero => simp [z0]
    | succ k ih =>
      have hstep : (T ^ (k + 1)) z0 = T ((T ^ k) z0) := by rw [pow_succ']; rfl
      rw [hstep]; change Bbar *ᵥ ((T ^ k) z0).1 = _; rw [ih, Matrix.mulVec_mulVec, ← pow_succ']
  let Sm := fun k : ℕ ↦
    Submodule.span (ZMod p) (Set.range fun i : Fin k ↦ (T ^ ((i : ℕ) + 1)) z0)
  have hSm_le_rng : Sm (m + 1) ≤ LinearMap.range T := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; refine ⟨(T ^ (i : ℕ)) z0, ?_⟩
    change T ((T ^ (i : ℕ)) z0) = (T ^ ((i : ℕ) + 1)) z0; rw [pow_succ']; rfl)
  have hSm_fin_le : Module.finrank (ZMod p) (Sm (m + 1)) ≤ m :=
    (Submodule.finrank_mono hSm_le_rng).trans hrng_le
  have htop_le : (⊤ : Submodule (ZMod p) K) ≤ (ZMod p ∙ z0) ⊔ Sm (m + 1) := by
    intro u _
    have huK : u.1 ∈ LinearMap.range (Matrix.mulVecLin WBbar) := by rw [hWB_range]; exact u.2
    rcases huK with ⟨d, hdu⟩
    have hexp : WBbar *ᵥ d = ∑ j : Fin (m + 2), d j • ((Bbar ^ (j : ℕ)) *ᵥ zetabar) := by
      have hd_eq : d = ∑ j : Fin (m + 2), d j • Pi.single j 1 := by ext i; simp [Pi.single_apply]
      conv_lhs => rw [hd_eq]
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_smul, hcol_WBbar]
    rw [Matrix.mulVecLin_apply] at hdu
    have hu_eq : u = ∑ j : Fin (m + 2), d j • (T ^ (j : ℕ)) z0 := by
      ext i; simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, hT_pow] using
        congr_fun (hdu.symm.trans hexp) i
    rw [hu_eq]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    by_cases hj0 : (j : ℕ) = 0
    · simpa [hj0] using Submodule.mem_sup_left (Submodule.mem_span_singleton_self z0)
    · rw [show (j : ℕ) = ((j : ℕ) - 1) + 1 by omega]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(j : ℕ) - 1, by omega⟩, rfl⟩)
  have hSm_fin_eq : Module.finrank (ZMod p) (Sm (m + 1)) = m := by
    have h1 : m + 1 ≤
        Module.finrank (ZMod p) ((ZMod p ∙ z0) ⊔ Sm (m + 1) : Submodule (ZMod p) K) := by
      have := Submodule.finrank_mono htop_le; rwa [finrank_top, hfin_K] at this
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (ZMod p ∙ z0) (Sm (m + 1))
    have h3 : Module.finrank (ZMod p) (ZMod p ∙ z0) ≤ 1 := by
      by_cases hz0 : z0 = 0
      · rw [hz0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton hz0]
    omega
  have hrng_eq : Module.finrank (ZMod p) (LinearMap.range T) = m := by
    have hge := Submodule.finrank_mono hSm_le_rng; omega
  have hker_dim1 : Module.finrank (ZMod p) (LinearMap.ker T) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T; rw [hfin_K, hrng_eq] at hrn; omega
  have hker_eq : LinearMap.ker T = (ZMod p ∙ vk) :=
    (Submodule.eq_of_le_of_finrank_eq hvk_span_le
      ((finrank_span_singleton hvk_ne).trans hker_dim1.symm)).symm
  have hstab : Sm m = Sm (m + 1) := span_powers_stabilizes T z0 m hSm_fin_le
  have hlast_in : -(T ^ (m + 1)) z0 ∈ Sm m := by
    rw [hstab]; exact neg_mem (Submodule.subset_span ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩)
  rw [Submodule.mem_span_range_iff_exists_fun] at hlast_in
  rcases hlast_in with ⟨cbar, hcbar⟩
  let c : Fin m → ℤ := fun k ↦ (cbar k).val
  have hφc (k : Fin m) : φ (c k) = cbar k := by simp [φ, c]
  let w0 : Fin (m + 2) → ℤ := (B ^ m) *ᵥ ζ + ∑ k : Fin m, c k • ((B ^ (k : ℕ)) *ᵥ ζ)
  let w0bar : Fin (m + 2) → ZMod p := φ ∘ w0
  have hw0bar_eq : w0bar =
      (Bbar ^ m) *ᵥ zetabar + ∑ k : Fin m, cbar k • ((Bbar ^ (k : ℕ)) *ᵥ zetabar) := by
    ext i
    have hpow_map (s : ℕ) : φ (((B ^ s) *ᵥ ζ) i) = ((Bbar ^ s) *ᵥ zetabar) i := by
      have hBs : Bbar ^ s = (B ^ s).map φ := (RingHom.map_pow φ.mapMatrix B s).symm
      rw [hBs]; simp [zetabar, Matrix.mulVec, dotProduct]
    simp only [w0bar, w0, Function.comp_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_add, map_sum, map_mul, hpow_map, hφc]
  have hw0K : w0bar ∈ K := by
    rw [hw0bar_eq]
    exact add_mem (hpow_in_K m)
      (Submodule.sum_mem K fun k _ ↦ K.smul_mem (cbar k) (hpow_in_K (k : ℕ)))
  have hBw0_mod : Bbar *ᵥ w0bar = 0 := by
    rw [hw0bar_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum]
    have hcbar_val := congr_arg Subtype.val hcbar
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, NegMemClass.coe_neg,
      hT_pow] at hcbar_val
    have hsum_eq : (∑ k : Fin m, Bbar *ᵥ (cbar k • ((Bbar ^ (k : ℕ)) *ᵥ zetabar))) =
        -((Bbar ^ (m + 1)) *ᵥ zetabar) := by
      rw [← hcbar_val]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ']
    rw [hsum_eq, add_neg_cancel]
  have hw0_ker : (⟨w0bar, hw0K⟩ : K) ∈ LinearMap.ker T := Subtype.ext hBw0_mod
  rw [hker_eq, Submodule.mem_span_singleton] at hw0_ker
  rcases hw0_ker with ⟨γbar, hγbar⟩
  let γ : ℤ := γbar.val
  have hw0_cong (i : Fin (m + 2)) : (p : ℤ) ∣ (w0 i - γ * v i) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hi := congr_fun (congr_arg Subtype.val hγbar) i
    simp only [vk, w0bar, vbar, Function.comp_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul] at hi
    change φ (w0 i - γ * v i) = 0
    rw [map_sub, map_mul, ← hi]; simp [φ, γ]
  choose y hy using hw0_cong
  have hw0_decomp : w0 = γ • v + (p : ℤ) • y := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hy i]
  refine ⟨c, fun i ↦ ?_, ?_⟩
  · change (p : ℤ) ∣ (B *ᵥ w0) i
    rw [hw0_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_right (hp_Bv i) γ) (dvd_mul_right (p : ℤ) _)
  · change (p : ℤ) ^ 2 ∣ v ⬝ᵥ (B *ᵥ w0)
    rw [hw0_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsym_y : v ⬝ᵥ (B *ᵥ y) = (B *ᵥ v) ⬝ᵥ y := by rw [dotProduct_mulVec_transpose, hB_sym.eq]
    rw [hsym_y]
    have hp_Bvy : (p : ℤ) ∣ (B *ᵥ v) ⬝ᵥ y :=
      Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (hp_Bv i) (y i)
    exact dvd_add (dvd_mul_of_dvd_right hp2_vBv γ)
      (pow_two (p : ℤ) ▸ mul_dvd_mul_left (p : ℤ) hp_Bvy)

private lemma no_prime_dvd_denom_of_squarefree_walkMatrix {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℤ} {ζ η : Fin n → ℤ}
    (hM : M.IsSymm) (hW : Squarefree (walkMatrix M ζ).det)
    {L : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hAAt : A * Aᵀ = ((L : ℤ) ^ 2) • 1) (hAM : A * M = N * A)
    (hAW : A * walkMatrix M ζ = (L : ℤ) • walkMatrix N η)
    {p : ℕ} (hp : p.Prime) (hpL : p ∣ L)
    (hA_not_dvd : ∃ i₀ j₀ : Fin n, ¬ ((p : ℤ) ∣ A i₀ j₀)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hA_not_dvd with ⟨i₀, j₀, hij₀⟩
  obtain ⟨hn2, a, hWB_det, hB_sym, hp_Bv, hp2_vBv, hv_orth, hWB_mem⟩ :=
    exists_shifted_hyperplane_walk hM hW hAAt hAM hAW hp hpL hij₀
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let B := M - a • 1
  let v : Fin (m + 2) → ℤ := fun j ↦ A i₀ j
  obtain ⟨c, hp_Bw0, hp2_vBw0⟩ :=
    exists_walk_comb_divisible hB_sym hij₀ hp_Bv hp2_vBv hv_orth hWB_mem
  let w0 : Fin (m + 2) → ℤ := (B ^ m) *ᵥ ζ + ∑ k : Fin m, c k • ((B ^ (k : ℕ)) *ᵥ ζ)
  let jLast : Fin (m + 2) := (Fin.last m).succ
  let colCoeff : Fin (m + 2) → ℤ := Fin.cases 0 (Fin.snoc c 1)
  let WB := walkMatrix B ζ
  let W' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
    WB.updateCol jLast (fun i ↦ ∑ j : Fin (m + 2), colCoeff j • WB i j)
  have hW'_det : W'.det = (walkMatrix M ζ).det := by
    have h1 := Matrix.det_updateCol_sum WB jLast colCoeff
    have hcj : colCoeff jLast = 1 := by simp only [colCoeff, jLast, Fin.cases_succ, Fin.snoc_last]
    rw [hcj, one_smul] at h1; exact h1.trans hWB_det
  have hW'_last (i : Fin (m + 2)) : W' i jLast = (B *ᵥ w0) i := by
    simp only [W', Matrix.updateCol_self, smul_eq_mul]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [colCoeff, Fin.cases_zero, zero_mul, zero_add, Fin.cases_succ, Fin.snoc_castSucc,
      Fin.snoc_last, one_mul, WB, walkMatrix_apply, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    simp only [w0, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum,
      Matrix.mulVec_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm]
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hp_vW' (j : Fin (m + 2)) : (p : ℤ) ∣ (∑ i : Fin (m + 2), v i * W' i j) := by
    by_cases hjl : j = jLast
    · subst hjl
      rw [show (∑ i, v i * W' i jLast) = v ⬝ᵥ (B *ᵥ w0) by simp [dotProduct, hW'_last]]
      exact dvd_trans (dvd_pow_self (p : ℤ) (by norm_num)) hp2_vBw0
    · rw [show (∑ i, v i * W' i j) = v ⬝ᵥ ((B ^ (j : ℕ)) *ᵥ ζ) by
        simp [W', Matrix.updateCol_ne hjl, WB, dotProduct]]
      have hmem : (φ ∘ v) ⬝ᵥ ((WB.map φ) *ᵥ Pi.single j 1) = 0 :=
        (hWB_mem _).mp ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply]⟩
      have hcast : φ (v ⬝ᵥ ((B ^ (j : ℕ)) *ᵥ ζ)) =
          (φ ∘ v) ⬝ᵥ ((WB.map φ) *ᵥ Pi.single j 1) := by simp [WB, dotProduct]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hcast.trans hmem)
  let W'' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := W'.updateRow j₀ (∑ i, v i • W' i)
  have hW''_det : W''.det = v j₀ * W'.det := by
    simpa [W'', smul_eq_mul] using Matrix.det_updateRow_sum W' j₀ v
  have hp2_W'' : (p : ℤ) ^ 2 ∣ W''.det := by
    rw [Matrix.det_apply]
    refine Finset.dvd_sum fun σ _ ↦ dvd_mul_of_dvd_right ?_ _
    let jRow : Fin (m + 2) := σ.symm j₀
    have hjRow_apply : σ jRow = j₀ := σ.apply_symm_apply j₀
    by_cases hrl : jRow = jLast
    · rw [hrl] at hjRow_apply
      have hfac : (p : ℤ) ^ 2 ∣ W'' (σ jLast) jLast := by
        have heq : W'' j₀ jLast = v ⬝ᵥ (B *ᵥ w0) := by
          simp [W'', Matrix.updateRow_self, dotProduct, hW'_last]
        rwa [hjRow_apply, heq]
      exact dvd_trans hfac (Finset.dvd_prod_of_mem _ (Finset.mem_univ jLast))
    · have hfac1 : (p : ℤ) ∣ W'' (σ jRow) jRow := by
        rw [hjRow_apply]; simpa [W''] using hp_vW' jRow
      have hne_j0 : σ jLast ≠ j₀ := fun h ↦ hrl (by dsimp [jRow]; rw [← h, σ.symm_apply_apply])
      have hfac2 : (p : ℤ) ∣ W'' (σ jLast) jLast := by
        simp only [W'', Matrix.updateRow_ne hne_j0, hW'_last]; exact hp_Bw0 (σ jLast)
      have hsub_dvd := Finset.prod_dvd_prod_of_subset ({jRow, jLast} : Finset (Fin (m + 2)))
        Finset.univ (fun j ↦ W'' (σ j) j) (Finset.subset_univ _)
      rw [Finset.prod_pair hrl] at hsub_dvd
      exact sq (p : ℤ) ▸ dvd_trans (mul_dvd_mul hfac1 hfac2) hsub_dvd
  rw [hW''_det, hW'_det] at hp2_W''
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp1_det : (p : ℤ) ∣ (walkMatrix M ζ).det :=
    (hp_int.dvd_or_dvd (dvd_trans (dvd_pow_self (p : ℤ) (by norm_num)) hp2_W'')).resolve_left hij₀
  rcases hp1_det with ⟨q, hq⟩
  rw [hq, sq, show v j₀ * ((p : ℤ) * q) = (p : ℤ) * (v j₀ * q) by ring,
    mul_dvd_mul_iff_left hp_int.ne_zero] at hp2_W''
  have hp_q : (p : ℤ) ∣ q := (hp_int.dvd_or_dvd hp2_W'').resolve_left hij₀
  exact (int_squarefree_iff_forall_prime_not_sq_dvd _).mp hW p hp
    (hq ▸ sq (p : ℤ) ▸ mul_dvd_mul_left (p : ℤ) hp_q)

/-- If `M` is a symmetric `n × n` integer matrix and `det (walkMatrix M ζ)` is square-free, then
`(M, ζ)` is characterized by its `Φ`-spectrum up to signed permutation. -/
theorem isCharacterizedByPhiSpectrum_of_squarefree_det_walkMatrix {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (ζ : Fin n → ℤ) (hM : M.IsSymm)
    (hW : Squarefree (walkMatrix M ζ).det) :
    IsCharacterizedByPhiSpectrum M ζ := by
  rw [isCharacterizedByPhiSpectrum_iff]
  intro N η hN hPhi
  obtain ⟨Q, hQQt, hN_conj, hQ_zeta⟩ :=
    (bivariateCharPoly_eq_iff_exists_rat_orthogonal hM hN hW.ne_zero).mp hPhi
  let ιℚ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQt
  have hQM : Q * M.map ιℚ = N.map ιℚ * Q := by
    change Q * M.map (Int.castRingHom ℚ) = N.map (Int.castRingHom ℚ) * Q
    rw [hN_conj, Matrix.mul_assoc, Matrix.mul_assoc Q, hQtQ, Matrix.mul_one]
  have hQ_pow (k : ℕ) : Q * (M.map ιℚ) ^ k = (N.map ιℚ) ^ k * Q := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mul_assoc, hQM, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← pow_succ']
  have hQ_WM : Q * (walkMatrix M ζ).map ιℚ = (walkMatrix N η).map ιℚ := by
    rw [walkMatrix_map, walkMatrix_map]; ext i j
    have hcol : (Q *ᵥ (((M.map ιℚ) ^ (j : ℕ)) *ᵥ (ιℚ ∘ ζ))) i =
        (((N.map ιℚ) ^ (j : ℕ)) *ᵥ (ιℚ ∘ η)) i := by
      have hz : (ιℚ ∘ η) = Q *ᵥ (ιℚ ∘ ζ) := hQ_zeta
      rw [hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ_pow (j : ℕ)]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol
  let L : ℕ := (Finset.univ : Finset (Fin n × Fin n)).lcm (fun ij ↦ (Q ij.1 ij.2).den)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun ij _ ↦ (Q ij.1 ij.2).den_nz)
  have hdvd_L (i j : Fin n) : (Q i j).den ∣ L := Finset.dvd_lcm (Finset.mem_univ (i, j))
  let A : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ ((L / (Q i j).den : ℕ) : ℤ) * (Q i j).num
  have hA_cast : A.map ιℚ = (L : ℚ) • Q := by
    ext i j
    simp only [A, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ιℚ,
      eq_intCast, Int.cast_mul, Int.cast_natCast]
    calc ((L / (Q i j).den : ℕ) : ℚ) * ((Q i j).num : ℚ)
        = ((L / (Q i j).den : ℕ) : ℚ) * ((Q i j).den : ℚ) * Q i j := by
            rw [mul_assoc, Rat.den_mul_eq_num]
      _ = (L : ℚ) * Q i j := by rw [← Nat.cast_mul, Nat.div_mul_cancel (hdvd_L i j)]
  have hMat_inj {X Y : Matrix (Fin n) (Fin n) ℤ} (hXY : X.map ιℚ = Y.map ιℚ) : X = Y := by
    ext i j; simpa [ιℚ] using congr_fun (congr_fun hXY i) j
  have hAAt : A * Aᵀ = ((L : ℤ) ^ 2) • 1 := hMat_inj (by
    rw [Matrix.map_mul, Matrix.transpose_map, hA_cast, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQQt]
    ext i j; simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul, ιℚ]
    split_ifs <;> simp [sq])
  have hAM : A * M = N * A := hMat_inj (by
    rw [Matrix.map_mul, Matrix.map_mul, hA_cast, Matrix.smul_mul, Matrix.mul_smul, hQM])
  have hAW : A * walkMatrix M ζ = (L : ℤ) • walkMatrix N η := hMat_inj (by
    rw [Matrix.map_mul, hA_cast, Matrix.smul_mul, hQ_WM]; ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, ιℚ, eq_intCast,
      Int.cast_natCast])
  have hL_eq_one : L = 1 := by
    by_contra hL1
    let p : ℕ := L.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpL : p ∣ L := Nat.minFac_dvd L
    have hA_not_dvd : ∃ i₀ j₀ : Fin n, ¬ ((p : ℤ) ∣ A i₀ j₀) := by
      by_contra hall; push Not at hall
      let L' : ℕ := L / p
      have hL'_mul : p * L' = L := Nat.mul_div_cancel' hpL
      have hL'_lt : L' < L := Nat.div_lt_self hL_pos hp.one_lt
      have hall_den : ∀ ij ∈ (Finset.univ : Finset (Fin n × Fin n)), (Q ij.1 ij.2).den ∣ L' := by
        rintro ⟨i, j⟩ _; rcases hall i j with ⟨b, hb⟩
        have hcast : (L : ℚ) * Q i j = (p : ℚ) * (b : ℚ) := by
          simpa [ιℚ, hb] using (congr_fun (congr_fun hA_cast i) j).symm
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hL'Q : (L' : ℚ) * Q i j = (b : ℚ) := mul_left_cancel₀ hp_ne (by
          calc (p : ℚ) * ((L' : ℚ) * Q i j) = ((p * L' : ℕ) : ℚ) * Q i j := by push_cast; ring
            _ = (p : ℚ) * (b : ℚ) := by rw [hL'_mul, hcast])
        have hnum_eq : (L' : ℤ) * (Q i j).num = b * ((Q i j).den : ℤ) := by
          have h1 := congr_arg (· * ((Q i j).den : ℚ)) hL'Q
          rw [mul_assoc, Rat.mul_den_eq_num] at h1; exact_mod_cast h1
        have hdvd_prod : (Q i j).den ∣ L' * (Q i j).num.natAbs := by
          have hnat := congr_arg Int.natAbs hnum_eq
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat; exact ⟨b.natAbs, by linarith⟩
        exact (Q i j).reduced.symm.dvd_of_dvd_mul_right hdvd_prod
      have hL'_pos : 0 < L' := Nat.div_pos (Nat.le_of_dvd hL_pos hpL) hp.pos
      exact not_le_of_gt hL'_lt (Nat.le_of_dvd hL'_pos (Finset.lcm_dvd hall_den))
    exact no_prime_dvd_denom_of_squarefree_walkMatrix hM hW hAAt hAM hAW hp hpL hA_not_dvd
  have hQ_eq_A : A.map ιℚ = Q := by simpa [hL_eq_one] using hA_cast
  have hAAt_one : A * Aᵀ = 1 := by simpa [hL_eq_one] using hAAt
  rw [areSignedPermIsomorphic_iff]
  refine ⟨A, (isSignedPermMatrix_iff_mul_transpose_self A).mpr hAAt_one, ?_, ?_⟩
  · calc N = N * (A * Aᵀ) := by rw [hAAt_one, Matrix.mul_one]
      _ = (N * A) * Aᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = A * M * Aᵀ := by rw [← hAM]
  · ext i; apply Int.cast_injective (α := ℚ)
    have hi := (congr_fun hQ_zeta i).symm; rw [← hQ_eq_A] at hi
    simpa [ιℚ, Matrix.mulVec, dotProduct] using hi

/-! ## 3. Intended-Domain `{0, 1}` Witness and Counterexample to the Literal Variant -/

/-- Explicit `3 × 3` symmetric `{0, 1}` adjacency matrix (with a loop at vertex `2`) witnessing
intended-domain non-vacuity and disproving the literal variant with `S *ᵥ ζ = ζ`. -/
def counterexampleM₀ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- Indicator vector `ζ₀ = (1, 0, 0)ᵀ ∈ {0, 1}^3`. -/
def counterexampleZeta₀ : Fin 3 → ℤ := ![1, 0, 0]

/-- Conjugate symmetric `{0, 1}` matrix `N₀` obtained from `counterexampleM₀` by swapping
vertices `0` and `2`. -/
def counterexampleN₀ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 1, 0], ![1, 0, 1], ![0, 1, 0]]

/-- Relabeled indicator vector `η₀ = (0, 0, 1)ᵀ ∈ {0, 1}^3`. -/
def counterexampleEta₀ : Fin 3 → ℤ := ![0, 0, 1]

lemma counterexampleM₀_isSymm : counterexampleM₀.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma counterexampleN₀_isSymm : counterexampleN₀.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma counterexampleM₀_entries_binary (i j : Fin 3) :
    counterexampleM₀ i j = 0 ∨ counterexampleM₀ i j = 1 := by fin_cases i <;> fin_cases j <;> decide

lemma counterexampleZeta₀_entries_binary (i : Fin 3) :
    counterexampleZeta₀ i = 0 ∨ counterexampleZeta₀ i = 1 := by fin_cases i <;> decide

lemma det_walkMatrix_counterexampleM₀ :
    (walkMatrix counterexampleM₀ counterexampleZeta₀).det = 1 := by
  have hW : walkMatrix counterexampleM₀ counterexampleZeta₀ =
      Matrix.of ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]] := by
    ext i j; rw [walkMatrix_apply, Matrix.of_apply]; fin_cases i <;> fin_cases j <;> decide
  rw [hW]; decide

lemma squarefree_det_walkMatrix_counterexampleM₀ :
    Squarefree (walkMatrix counterexampleM₀ counterexampleZeta₀).det := by
  rw [det_walkMatrix_counterexampleM₀]; exact squarefree_one

/-- The `{0, 1}` symmetric graph matrix `counterexampleM₀` and `{0, 1}` indicator vector
`counterexampleZeta₀` have square-free walk determinant `1` and are characterized by their
`Φ`-spectrum up to signed permutation. -/
theorem isCharacterizedByPhiSpectrum_counterexampleM₀ :
    IsCharacterizedByPhiSpectrum counterexampleM₀ counterexampleZeta₀ := by
  exact isCharacterizedByPhiSpectrum_of_squarefree_det_walkMatrix counterexampleM₀
    counterexampleZeta₀ counterexampleM₀_isSymm squarefree_det_walkMatrix_counterexampleM₀

lemma areSignedPermIsomorphic_counterexample :
    AreSignedPermIsomorphic counterexampleM₀ counterexampleZeta₀
      counterexampleN₀ counterexampleEta₀ := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  rw [areSignedPermIsomorphic_iff]
  refine ⟨σ.permMatrix ℤ, isSignedPermMatrix_iff.mpr ⟨σ, 1, isSignVector_one, by simp⟩, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i; fin_cases i <;> decide

lemma bivariateCharPoly_counterexample_eq :
    bivariateCharPoly counterexampleM₀ counterexampleZeta₀ =
      bivariateCharPoly counterexampleN₀ counterexampleEta₀ := by
  exact bivariateCharPoly_eq_of_areSignedPermIsomorphic areSignedPermIsomorphic_counterexample

lemma not_areSignedPermIsomorphicLiteral_counterexample :
    ¬ AreSignedPermIsomorphicLiteral counterexampleM₀ counterexampleZeta₀
      counterexampleN₀ counterexampleEta₀ := by
  rw [areSignedPermIsomorphicLiteral_iff]; rintro ⟨S, hS, hN, hfix⟩
  have hSt_fix : Sᵀ *ᵥ counterexampleZeta₀ = counterexampleZeta₀ := by
    calc Sᵀ *ᵥ counterexampleZeta₀ = Sᵀ *ᵥ (S *ᵥ counterexampleZeta₀) := by rw [hfix]
      _ = (Sᵀ * S) *ᵥ counterexampleZeta₀ := Matrix.mulVec_mulVec _ _ _
      _ = counterexampleZeta₀ := by rw [hS.transpose_mul_self, Matrix.one_mulVec]
  have hquad_N : counterexampleZeta₀ ⬝ᵥ (counterexampleN₀ *ᵥ counterexampleZeta₀) = 1 := by decide
  have hquad_M : counterexampleZeta₀ ⬝ᵥ (counterexampleM₀ *ᵥ counterexampleZeta₀) = 0 := by decide
  have hquad_eq : counterexampleZeta₀ ⬝ᵥ (counterexampleN₀ *ᵥ counterexampleZeta₀) =
      counterexampleZeta₀ ⬝ᵥ (counterexampleM₀ *ᵥ counterexampleZeta₀) := by
    rw [hN, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSt_fix,
      dotProduct_comm, dotProduct_mulVec_transpose, hSt_fix, dotProduct_comm]
  omega

/-- Although `counterexampleM₀` is symmetric and `det (walkMatrix counterexampleM₀
counterexampleZeta₀) = 1` is square-free, `(counterexampleM₀, counterexampleZeta₀)` does not
satisfy the literal condition `IsCharacterizedByPhiSpectrumLiteral` (`S *ᵥ ζ = ζ`). -/
theorem not_isCharacterizedByPhiSpectrumLiteral_counterexample :
    ¬ IsCharacterizedByPhiSpectrumLiteral counterexampleM₀ counterexampleZeta₀ := by
  rw [isCharacterizedByPhiSpectrumLiteral_iff]; intro hlit
  exact not_areSignedPermIsomorphicLiteral_counterexample
    (hlit counterexampleN₀ counterexampleEta₀
      counterexampleN₀_isSymm bivariateCharPoly_counterexample_eq)

/-! ## 4. Asymptotic Satisfaction-Frequency Conjectures -/

/-- The finite set `{0, 1}^n` of `{0, 1}`-valued integer vectors of length `n`. -/
def BinaryVector (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n ↦ ({0, 1} : Finset ℤ))

lemma binaryVector_def (n : ℕ) :
    BinaryVector n = Fintype.piFinset (fun _ : Fin n ↦ ({0, 1} : Finset ℤ)) := by rfl

@[simp] lemma mem_binaryVector_iff {n : ℕ} {ζ : Fin n → ℤ} :
    ζ ∈ BinaryVector n ↔ ∀ i : Fin n, ζ i = 0 ∨ ζ i = 1 := by simp [BinaryVector]

@[simp] lemma card_binaryVector (n : ℕ) : (BinaryVector n).card = 2 ^ n := by simp [BinaryVector]

/-- The finite set `{0, 1}^{n × n}` of `{0, 1}`-valued `n × n` integer matrices. -/
def BinaryMatrix (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
  (Fintype.piFinset (fun _ : Fin n ↦ BinaryVector n)).map Matrix.of.toEmbedding

lemma binaryMatrix_def (n : ℕ) :
    BinaryMatrix n =
      (Fintype.piFinset (fun _ : Fin n ↦ BinaryVector n)).map Matrix.of.toEmbedding := by rfl

@[simp] lemma mem_binaryMatrix_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    M ∈ BinaryMatrix n ↔ ∀ i j : Fin n, M i j = 0 ∨ M i j = 1 := by
  simp only [BinaryMatrix, Finset.mem_map, Fintype.mem_piFinset, mem_binaryVector_iff,
    Equiv.toEmbedding_apply]
  exact ⟨fun ⟨f, hf, hM⟩ i j ↦ hM ▸ hf i j, fun h ↦ ⟨fun i j ↦ M i j, h, rfl⟩⟩

@[simp] lemma card_binaryMatrix (n : ℕ) : (BinaryMatrix n).card = 2 ^ (n ^ 2) := by
  simp [BinaryMatrix, sq, ← pow_mul]

/-- The finite set of symmetric `{0, 1}`-valued `n × n` integer matrices. -/
def BinarySymMatrix (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
  (BinaryMatrix n).filter Matrix.IsSymm

lemma binarySymMatrix_def (n : ℕ) :
    BinarySymMatrix n = (BinaryMatrix n).filter Matrix.IsSymm := by rfl

@[simp] lemma mem_binarySymMatrix_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    M ∈ BinarySymMatrix n ↔ M.IsSymm ∧ ∀ i j : Fin n, M i j = 0 ∨ M i j = 1 := by
  rw [BinarySymMatrix, Finset.mem_filter, mem_binaryMatrix_iff, and_comm]

private lemma card_upperTriangularIdx (n : ℕ) :
    Fintype.card { ij : Fin n × Fin n // ij.1 ≤ ij.2 } = n * (n + 1) / 2 := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij ↦ ij.1 ≤ ij.2)
  let L : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij ↦ ij.2 ≤ ij.1)
  have hcard_sub : Fintype.card { ij : Fin n × Fin n // ij.1 ≤ ij.2 } = U.card :=
    Fintype.card_of_subtype U (fun _ ↦ by simp [U])
  have hunion : U ∪ L = Finset.univ := by ext ⟨i, j⟩; simp [U, L, le_total]
  have hinter : U ∩ L =
      (Finset.univ : Finset (Fin n)).map ⟨fun i ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨i, j⟩
    simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun ⟨hij, hji⟩ ↦ ⟨i, Prod.ext rfl (le_antisymm hij hji)⟩, ?_⟩
    rintro ⟨k, hk⟩; cases hk; exact ⟨le_rfl, le_rfl⟩
  have hUL : U.card = L.card := Finset.card_bij (fun ij _ ↦ ij.swap)
    (fun ⟨i, j⟩ h ↦ by simpa [U, L] using h)
    (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h ↦ by simpa [Prod.ext_iff, and_comm] using h)
    (fun ⟨i, j⟩ h ↦ ⟨(j, i), by simpa [U, L] using h, rfl⟩)
  have hsum := Finset.card_union_add_card_inter U L
  rw [hunion, hinter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Finset.card_map, Finset.card_univ, Fintype.card_fin, ← hUL] at hsum
  have hmul : n * (n + 1) = 2 * U.card := by
    calc n * (n + 1) = n * n + n := by ring
      _ = 2 * U.card := by omega
  rw [hcard_sub]; omega

/-- The number of symmetric `{0, 1}`-valued `n × n` integer matrices is `2 ^ (n * (n + 1) / 2)`. -/
@[simp] theorem card_binarySymMatrix (n : ℕ) :
    (BinarySymMatrix n).card = 2 ^ (n * (n + 1) / 2) := by
  let UpperIdx := { ij : Fin n × Fin n // ij.1 ≤ ij.2 }
  let P : Finset (UpperIdx → ℤ) := Fintype.piFinset (fun _ : UpperIdx ↦ ({0, 1} : Finset ℤ))
  have hbij : (BinarySymMatrix n).card = P.card := by
    refine Finset.card_bij (fun M _ ↦ fun ij : UpperIdx ↦ M ij.1.1 ij.1.2) ?_ ?_ ?_
    · intro M hM; rw [mem_binarySymMatrix_iff] at hM; simp [P, hM.2]
    · intro M₁ hM₁ M₂ hM₂ heq
      rw [mem_binarySymMatrix_iff] at hM₁ hM₂; ext i j
      by_cases hij : i ≤ j
      · exact congr_fun heq ⟨(i, j), hij⟩
      · have h1 : M₁ i j = M₁ j i := congr_fun (congr_fun hM₁.1.eq.symm i) j
        have h2 : M₂ i j = M₂ j i := congr_fun (congr_fun hM₂.1.eq.symm i) j
        rw [h1, h2]; exact congr_fun heq ⟨(j, i), le_of_not_ge hij⟩
    · intro f hf
      let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦
        if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩
      refine ⟨M, mem_binarySymMatrix_iff.mpr ⟨?_, fun i j ↦ ?_⟩, ?_⟩
      · ext i j; simp only [Matrix.transpose_apply, M, Matrix.of_apply]
        by_cases hij : j ≤ i <;> by_cases hji : i ≤ j
        · have heq := le_antisymm hji hij; subst heq; rfl
        · simp [hij, hji]
        · simp [hij, hji]
        · exact False.elim (hji (le_of_not_ge hij))
      · simp only [M, Matrix.of_apply]
        split_ifs with h <;> simpa [P] using Fintype.mem_piFinset.mp hf _
      · ext ⟨⟨i, j⟩, hij⟩; simp [M, hij]
  rw [hbij]; simp [P, UpperIdx, card_upperTriangularIdx]

/-- Uniform probability over independent `M ∈ BinarySymMatrix n` and `ζ ∈ BinaryVector n` that
`p ^ 2` does not divide `det (walkMatrix M ζ)`. -/
noncomputable def binarySymWalkNotSqDvdProb (n p : ℕ) : ℝ :=
  (((BinarySymMatrix n ×ˢ BinaryVector n).filter
    (fun Mζ ↦ ¬ ((p : ℤ) ^ 2 ∣ (walkMatrix Mζ.1 Mζ.2).det))).card : ℝ) /
      ((BinarySymMatrix n ×ˢ BinaryVector n).card : ℝ)

lemma binarySymWalkNotSqDvdProb_def (n p : ℕ) :
    binarySymWalkNotSqDvdProb n p =
      (((BinarySymMatrix n ×ˢ BinaryVector n).filter
        (fun Mζ ↦ ¬ ((p : ℤ) ^ 2 ∣ (walkMatrix Mζ.1 Mζ.2).det))).card : ℝ) /
          ((BinarySymMatrix n ×ˢ BinaryVector n).card : ℝ) := by rfl

/-- Uniform probability over independent `M ∈ BinarySymMatrix n` and `ζ ∈ BinaryVector n` that
`det (walkMatrix M ζ)` is square-free. -/
noncomputable def binarySymWalkSquarefreeProb (n : ℕ) : ℝ := by
  classical
  exact (((BinarySymMatrix n ×ˢ BinaryVector n).filter
    (fun Mζ ↦ Squarefree (walkMatrix Mζ.1 Mζ.2).det)).card : ℝ) /
      ((BinarySymMatrix n ×ˢ BinaryVector n).card : ℝ)

lemma binarySymWalkSquarefreeProb_def (n : ℕ)
    [DecidablePred fun Mζ : Matrix (Fin n) (Fin n) ℤ × (Fin n → ℤ) ↦
      Squarefree (walkMatrix Mζ.1 Mζ.2).det] :
    binarySymWalkSquarefreeProb n =
      (((BinarySymMatrix n ×ˢ BinaryVector n).filter
        (fun Mζ ↦ Squarefree (walkMatrix Mζ.1 Mζ.2).det)).card : ℝ) /
          ((BinarySymMatrix n ×ˢ BinaryVector n).card : ℝ) := by
  unfold binarySymWalkSquarefreeProb
  congr 3; ext Mζ; simp only [Finset.mem_filter]

/-- Uniform probability over independent `M ∈ BinaryMatrix n` (without symmetry constraint) and
`ζ ∈ BinaryVector n` that `p ^ 2` does not divide `det (walkMatrix M ζ)`. -/
noncomputable def binaryUnsymWalkNotSqDvdProb (n p : ℕ) : ℝ :=
  (((BinaryMatrix n ×ˢ BinaryVector n).filter
    (fun Mζ ↦ ¬ ((p : ℤ) ^ 2 ∣ (walkMatrix Mζ.1 Mζ.2).det))).card : ℝ) /
      ((BinaryMatrix n ×ˢ BinaryVector n).card : ℝ)

lemma binaryUnsymWalkNotSqDvdProb_def (n p : ℕ) :
    binaryUnsymWalkNotSqDvdProb n p =
      (((BinaryMatrix n ×ˢ BinaryVector n).filter
        (fun Mζ ↦ ¬ ((p : ℤ) ^ 2 ∣ (walkMatrix Mζ.1 Mζ.2).det))).card : ℝ) /
          ((BinaryMatrix n ×ˢ BinaryVector n).card : ℝ) := by rfl

/-- Local prime density factor `(1 - p⁻² - p⁻³ + p⁻⁴) ∏_{k ≥ 1} (1 - p⁻²ᵏ)` appearing in the
symmetric `{0, 1}` walk-matrix square-freeness conjecture. -/
noncomputable def walkSymPrimeFactor (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ) ^ 2 - 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4) *
    ∏' k : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (k + 1)))

lemma walkSymPrimeFactor_def (p : ℕ) :
    walkSymPrimeFactor p =
      (1 - 1 / (p : ℝ) ^ 2 - 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4) *
        ∏' k : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (k + 1))) := by rfl

/-- Local prime density factor `(1 + p⁻¹) ∏_{i ≥ 1} (1 - p⁻ⁱ)` appearing in the unsymmetric
`{0, 1}` walk-matrix conjecture. -/
noncomputable def walkUnsymPrimeFactor (p : ℕ) : ℝ :=
  (1 + 1 / (p : ℝ)) * ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (i + 1))

lemma walkUnsymPrimeFactor_def (p : ℕ) :
    walkUnsymPrimeFactor p =
      (1 + 1 / (p : ℝ)) * ∏' i : ℕ, (1 - 1 / (p : ℝ) ^ (i + 1)) := by rfl

/-- For every `p ≥ 2`, the inner infinite product `∏_{i ≥ 0} (1 - 1 / p^{i + 1})` in
`walkUnsymPrimeFactor p` is unconditionally `Multipliable`. -/
theorem multipliable_walkUnsymInnerProd {p : ℕ} (hp : 2 ≤ p) :
    Multipliable (fun i : ℕ ↦ 1 - 1 / (p : ℝ) ^ (i + 1)) := by
  apply multipliable_one_sub_of_summable
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hgeom : Summable (fun i : ℕ ↦ (1 / (p : ℝ)) * (1 / (p : ℝ)) ^ i) :=
    (summable_geometric_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr hp_gt)).mul_left _
  refine hgeom.congr fun i ↦ ?_
  rw [Real.norm_of_nonneg (by positivity), one_div_pow, pow_succ']; field_simp

/-- For every `p ≥ 2`, the inner infinite product `∏_{k ≥ 0} (1 - 1 / p^{2 (k + 1)})` in
`walkSymPrimeFactor p` is unconditionally `Multipliable`. -/
theorem multipliable_walkSymInnerProd {p : ℕ} (hp : 2 ≤ p) :
    Multipliable (fun k : ℕ ↦ 1 - 1 / (p : ℝ) ^ (2 * (k + 1))) := by
  apply multipliable_one_sub_of_summable
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hgeom : Summable (fun k : ℕ ↦ (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ) ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr (by nlinarith))).mul_left _
  refine hgeom.congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (by positivity), one_div_pow, mul_add, mul_one, pow_add, pow_mul]
  field_simp

private lemma prod_range_one_sub_bounds {a : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1) (N : ℕ) :
    (0 ≤ ∏ k ∈ Finset.range N, (1 - a k) ∧ ∏ k ∈ Finset.range N, (1 - a k) ≤ 1) ∧
      1 - ∏ k ∈ Finset.range N, (1 - a k) ≤ ∑ k ∈ Finset.range N, a k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases ih with ⟨⟨hP0, hP1⟩, hdiff⟩
    have haN0 := ha0 N; have haN1 := ha1 N
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

/-- Uniform bounds `1 / 4 ≤ walkSymPrimeFactor p ≤ 1` and `1 - walkSymPrimeFactor p ≤ 4 / p^2`
for every integer `p ≥ 2`. -/
theorem walkSymPrimeFactor_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 / 4 ≤ walkSymPrimeFactor p ∧ walkSymPrimeFactor p ≤ 1 ∧
      1 - walkSymPrimeFactor p ≤ 4 * (1 / (p : ℝ) ^ 2) := by
  have hq2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hq_sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  let A : ℝ := 1 - 1 / (p : ℝ) ^ 2 - 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4
  have hinv34 : 1 / (p : ℝ) ^ 4 ≤ 1 / (p : ℝ) ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp1 (by norm_num))
  have hinv23 : 1 / (p : ℝ) ^ 3 ≤ 1 / (p : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp1 (by norm_num))
  have hinv4_pos : 0 ≤ 1 / (p : ℝ) ^ 4 := by positivity
  have hA_le1 : A ≤ 1 := by dsimp [A]; linarith
  have h1A_le : 1 - A ≤ 2 * (1 / (p : ℝ) ^ 2) := by dsimp [A]; linarith
  have h2q2_half : 2 * (1 / (p : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [mul_one_div]; exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hA_ge : 1 / 2 ≤ A := by linarith
  let a : ℕ → ℝ := fun k ↦ 1 / (p : ℝ) ^ (2 * (k + 1))
  have ha0 (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have ha1 (k : ℕ) : a k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hp1) (by positivity)
  have hhalf (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
    have heq (m : ℕ) : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      induction m with
      | zero => norm_num
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    have hpos : 0 ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
    linarith [heq N]
  have hsum_le (N : ℕ) : ∑ k ∈ Finset.range N, a k ≤ 2 * (1 / (p : ℝ) ^ 2) := by
    have hterm : ∀ k ∈ Finset.range N, a k ≤ (1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := fun k _ ↦ by
      have hak : a k = (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ) ^ 2) ^ k := by
        dsimp [a]; rw [one_div_pow, mul_add, mul_one, pow_add, pow_mul]; field_simp
      rw [hak]
      have hr_half : 1 / (p : ℝ) ^ 2 ≤ (1 / 2 : ℝ) :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr_half k) (by positivity)
    calc ∑ k ∈ Finset.range N, a k
        ≤ ∑ k ∈ Finset.range N, (1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hterm
      _ = (1 / (p : ℝ) ^ 2) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (p : ℝ) ^ 2) * 2 := mul_le_mul_of_nonneg_left (hhalf N) (by positivity)
      _ = 2 * (1 / (p : ℝ) ^ 2) := by ring
  let B : ℝ := ∏' k : ℕ, (1 - a k)
  have hmult : Multipliable (fun k : ℕ ↦ 1 - a k) := multipliable_walkSymInnerProd hp
  have hB_le1 : B ≤ 1 :=
    hmult.tprod_le_of_prod_range_le fun N ↦ (prod_range_one_sub_bounds ha0 ha1 N).1.2
  have hB_ge_sub : 1 - 2 * (1 / (p : ℝ) ^ 2) ≤ B :=
    ge_of_tendsto' hmult.hasProd.tendsto_prod_nat fun N ↦ by
      linarith [(prod_range_one_sub_bounds ha0 ha1 N).2, hsum_le N]
  change 1 / 4 ≤ A * B ∧ A * B ≤ 1 ∧ 1 - A * B ≤ 4 * (1 / (p : ℝ) ^ 2)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma summable_norm_one_sub_walkSymPrimeFactor :
    Summable (fun p : Nat.Primes ↦ ‖1 - walkSymPrimeFactor p.1‖) := by
  have hsum_primes : Summable (fun p : Nat.Primes ↦ 4 * (1 / (p.1 : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.Primes.coe_nat_injective).mul_left 4
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hsum_primes
  obtain ⟨_, hle1, hdiff⟩ := walkSymPrimeFactor_bounds p.2.two_le
  rwa [Real.norm_of_nonneg (sub_nonneg.mpr hle1)]

/-- The Euler-like product `∏_{p prime} walkSymPrimeFactor p` over `Nat.Primes` is unconditionally
`Multipliable`. -/
theorem multipliable_walkSymPrimeFactor :
    Multipliable (fun p : Nat.Primes ↦ walkSymPrimeFactor p.1) := by
  simpa [sub_sub_cancel] using
    multipliable_one_sub_of_summable summable_norm_one_sub_walkSymPrimeFactor

/-- The infinite product `∏_{p prime} walkSymPrimeFactor p` is strictly nonzero. -/
theorem tprod_walkSymPrimeFactor_ne_zero :
    (∏' p : Nat.Primes, walkSymPrimeFactor p.1) ≠ 0 := by
  let f : Nat.Primes → ℝ := fun p ↦ -(1 - walkSymPrimeFactor p.1)
  have hf_sum : Summable (fun p : Nat.Primes ↦ ‖f p‖) :=
    summable_norm_one_sub_walkSymPrimeFactor.congr fun p ↦
      (norm_neg (1 - walkSymPrimeFactor p.1)).symm
  have hf_ne (p : Nat.Primes) : 1 + f p ≠ 0 := by
    obtain ⟨hge, _, _⟩ := walkSymPrimeFactor_bounds p.2.two_le
    change 1 + -(1 - walkSymPrimeFactor p.1) ≠ 0; linarith
  have h1f : (fun p : Nat.Primes ↦ 1 + f p) = fun p : Nat.Primes ↦ walkSymPrimeFactor p.1 := by
    ext p; change 1 + -(1 - walkSymPrimeFactor p.1) = _; ring
  simpa [h1f] using tprod_one_add_ne_zero_of_summable hf_ne hf_sum

/-- Asymptotic satisfaction-frequency conjecture for the square-freeness of the walk determinant of
uniformly random symmetric `{0, 1}` matrices and independent `{0, 1}` vectors: for every prime `p`,
`binarySymWalkNotSqDvdProb n p → walkSymPrimeFactor p` as `n → ∞`, and
`binarySymWalkSquarefreeProb n → ∏_{p prime} walkSymPrimeFactor p` as `n → ∞`. -/
def WalkMatrixSquareFreeConjecture : Prop :=
  (∀ p : ℕ, p.Prime →
    Filter.Tendsto (fun n ↦ binarySymWalkNotSqDvdProb n p)
      Filter.atTop (nhds (walkSymPrimeFactor p))) ∧
  Filter.Tendsto binarySymWalkSquarefreeProb
    Filter.atTop (nhds (∏' p : Nat.Primes, walkSymPrimeFactor p.1))

lemma walkMatrixSquareFreeConjecture_def :
    WalkMatrixSquareFreeConjecture ↔
      (∀ p : ℕ, p.Prime →
        Filter.Tendsto (fun n ↦ binarySymWalkNotSqDvdProb n p)
          Filter.atTop (nhds (walkSymPrimeFactor p))) ∧
      Filter.Tendsto binarySymWalkSquarefreeProb
        Filter.atTop (nhds (∏' p : Nat.Primes, walkSymPrimeFactor p.1)) := by rfl

@[simp] lemma walkMatrixSquareFreeConjecture_iff :
    WalkMatrixSquareFreeConjecture ↔
      (∀ p : ℕ, p.Prime →
        Filter.Tendsto (fun n ↦ binarySymWalkNotSqDvdProb n p)
          Filter.atTop (nhds (walkSymPrimeFactor p))) ∧
      Filter.Tendsto binarySymWalkSquarefreeProb
        Filter.atTop (nhds (∏' p : Nat.Primes, walkSymPrimeFactor p.1)) := by rfl

/-- Asymptotic satisfaction-frequency conjecture for the walk determinant of uniformly random
unsymmetric `{0, 1}` matrices and independent `{0, 1}` vectors: for every prime `p`,
`binaryUnsymWalkNotSqDvdProb n p → walkUnsymPrimeFactor p` as `n → ∞`. -/
def WalkMatrixUnsymmetricConjecture : Prop :=
  ∀ p : ℕ, p.Prime →
    Filter.Tendsto (fun n ↦ binaryUnsymWalkNotSqDvdProb n p)
      Filter.atTop (nhds (walkUnsymPrimeFactor p))

lemma walkMatrixUnsymmetricConjecture_def :
    WalkMatrixUnsymmetricConjecture ↔
      ∀ p : ℕ, p.Prime →
        Filter.Tendsto (fun n ↦ binaryUnsymWalkNotSqDvdProb n p)
          Filter.atTop (nhds (walkUnsymPrimeFactor p)) := by rfl

@[simp] lemma walkMatrixUnsymmetricConjecture_iff :
    WalkMatrixUnsymmetricConjecture ↔
      ∀ p : ℕ, p.Prime →
        Filter.Tendsto (fun n ↦ binaryUnsymWalkNotSqDvdProb n p)
          Filter.atTop (nhds (walkUnsymPrimeFactor p)) := by rfl

end Papers.arxiv_2603_26932
