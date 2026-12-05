module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahouton Norbert Hounkonnou, "Generalized
   Charlier Recurrence Coefficients: Hankel Formulas, Laguerre--Freud Dynamics, and Painlevé V
   Connections", arXiv:2609.35895 (v1), https://arxiv.org/abs/2609.35895. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_35895.WeightMoments

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Hankel Determinants and Recurrence Coefficient Formulas

Formalization of Section 3 (`\label{sec:hankel-coefficients}`) of Hounkonnou
(`arXiv:2609.35895v1`): the Hankel determinants `\Delta_n(\mu)`, positive definiteness of the
Hankel matrices `[M_{j+k}(\mu)]_{j,k=0}^{n-1}` for `\mu > 0`, Gram determinant factorization
`\Delta_n = \prod_{j=0}^{n-1} h_j`, the Hankel expressions for `\gamma_n` and `\beta_n` via the
bordered Hankel determinants `\Lambda_n(\mu)`, and the Remark showing that `\Lambda_n` differs
from the fully shifted Hankel determinant `\det[M_{j+k+1}]_{j,k=0}^{n-1}` already at `n = 2`.

## Main declarations

* `Papers.«arxiv-2609.35895».hankelMatrix`, `Papers.«arxiv-2609.35895».hankelDet`:
  the Hankel matrix `[M_{j+k}(\mu)]_{j,k=0}^{n-1}` and determinant `\Delta_n(\mu)`.
* `Papers.«arxiv-2609.35895».hankelMatrix_posDef`, `Papers.«arxiv-2609.35895».hankelDet_pos`:
  positive definiteness of the Hankel matrix and positivity `\Delta_n(\mu) > 0` for `\mu > 0`.
* `Papers.«arxiv-2609.35895».hankelDet_eq_prod_normSq`,
  `Papers.«arxiv-2609.35895».genCharlierNormSq_eq_hankelDet_div`,
  `Papers.«arxiv-2609.35895».gammaCoeff_eq_hankelDet`:
  Gram determinant identities and `\gamma_n = \Delta_{n+1}\Delta_{n-1} / \Delta_n^2`.
* `Papers.«arxiv-2609.35895».borderedHankelMatrix`,
  `Papers.«arxiv-2609.35895».borderedHankelDet`,
  `Papers.«arxiv-2609.35895».genCharlierPoly_subleadingCoeff_eq_neg_borderedHankel_div`,
  `Papers.«arxiv-2609.35895».betaCoeff_eq_borderedHankelDet`:
  bordered Hankel determinant `\Lambda_n(\mu)` and `\beta_n = \Lambda_{n+1}/\Delta_{n+1} -
  \Lambda_n/\Delta_n`.
* `Papers.«arxiv-2609.35895».shiftedHankelMatrix`,
  `Papers.«arxiv-2609.35895».shiftedHankelDet`,
  `Papers.«arxiv-2609.35895».borderedHankelDet_two_ne_shiftedHankelDet_two_at_one`,
  `Papers.«arxiv-2609.35895».shiftedHankelDet_ratio_ne_betaCoeff_at_one`:
  verification of the Remark at `n = 2`.

## Source correspondence

`Arxiv_Hounkonnou1_Sept_27_2026_submitted.tex`
(`arXiv:2609.35895v1`):
`\label{sec:hankel-coefficients}`, `\label{eq:hankel-moments}`,
`\label{eq:hankel-determinants}`, `\label{eq:hankel-positivity}`, `\label{eq:squared-norms}`,
`\label{eq:gram-determinant-identities}`, `\label{eq:gamma-hankel}`,
`\label{eq:bordered-hankel-determinant}`, `\label{eq:lambda-initial-values}`,
`\label{eq:beta-hankel}`, and the Remark (`\det[M_{j+k+1}]_{j,k=0}^{n-1}` at `n = 2`).
-/

public section

noncomputable section

open Finset Matrix Polynomial

namespace Papers.arxiv_2609_35895

/-! ### Private polynomial-vector inner product helpers -/

private noncomputable def polyOfVec {n : ℕ} (v : Fin n → ℝ) : ℝ[X] :=
  ∑ j : Fin n, C (v j) * X ^ j.1

private lemma coeff_polyOfVec {n : ℕ} (v : Fin n → ℝ) (k : Fin n) :
    (polyOfVec v).coeff k.1 = v k := by
  simp only [polyOfVec, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hval : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hval
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma coeff_polyOfVec_of_le {n : ℕ} (v : Fin n → ℝ) {m : ℕ} (hm : n ≤ m) :
    (polyOfVec v).coeff m = 0 := by
  simp only [polyOfVec, finsetSum_coeff, coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : j.1 ≠ m := Nat.ne_of_lt (lt_of_lt_of_le j.2 hm)
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne

private lemma genCharlierInner_sum_left {ι : Type*} (s : Finset ι) (μ : ℝ)
    (f : ι → ℝ[X]) (g : ℝ[X]) :
    genCharlierInner μ (∑ i ∈ s, f i) g = ∑ i ∈ s, genCharlierInner μ (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, genCharlierInner_add_left, ih, Finset.sum_insert ha]

private lemma genCharlierInner_sum_right {ι : Type*} (s : Finset ι) (μ : ℝ)
    (f : ℝ[X]) (g : ι → ℝ[X]) :
    genCharlierInner μ f (∑ i ∈ s, g i) = ∑ i ∈ s, genCharlierInner μ f (g i) := by
  rw [genCharlierInner_comm, genCharlierInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ genCharlierInner_comm μ (g i) f

private lemma genCharlierInner_smul_right (μ c : ℝ) (f g : ℝ[X]) :
    genCharlierInner μ f (C c * g) = c * genCharlierInner μ f g := by
  rw [genCharlierInner_comm, genCharlierInner_smul_left, genCharlierInner_comm]

private lemma genCharlierInner_add_right (μ : ℝ) (f g₁ g₂ : ℝ[X]) :
    genCharlierInner μ f (g₁ + g₂) = genCharlierInner μ f g₁ + genCharlierInner μ f g₂ := by
  rw [genCharlierInner_comm, genCharlierInner_add_left, genCharlierInner_comm μ g₁ f,
    genCharlierInner_comm μ g₂ f]

/-! ### Hankel matrices, determinants, and positive definiteness -/

/-- The `n × n` Hankel matrix `[M_{j+k}(\mu)]_{j,k=0}^{n-1}` associated with `\rho_\mu`. -/
def hankelMatrix (μ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ genCharlierMoment μ (j.1 + k.1)

theorem hankelMatrix_def (μ : ℝ) (n : ℕ) :
    hankelMatrix μ n = Matrix.of fun j k ↦ genCharlierMoment μ (j.1 + k.1) := by
  rfl

@[simp]
theorem hankelMatrix_apply (μ : ℝ) (n : ℕ) (j k : Fin n) :
    hankelMatrix μ n j k = genCharlierMoment μ (j.1 + k.1) := by
  rfl

/-- Symmetry of the Hankel matrix `H = H^\top`. -/
theorem hankelMatrix_isSymm (μ : ℝ) (n : ℕ) : (hankelMatrix μ n).IsSymm := by
  ext i j
  simp [add_comm]

/-- Hermiticity of the real symmetric Hankel matrix. -/
theorem hankelMatrix_isHermitian (μ : ℝ) (n : ℕ) : (hankelMatrix μ n).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact hankelMatrix_isSymm μ n

/-- The Hankel determinant `\Delta_n(\mu) = \det [M_{j+k}(\mu)]_{j,k=0}^{n-1}`
with `\Delta_0(\mu) = 1`. -/
def hankelDet (μ : ℝ) (n : ℕ) : ℝ :=
  (hankelMatrix μ n).det

theorem hankelDet_def (μ : ℝ) (n : ℕ) :
    hankelDet μ n = (hankelMatrix μ n).det := by
  rfl

@[simp]
theorem hankelDet_zero (μ : ℝ) : hankelDet μ 0 = 1 := by
  rw [hankelDet_def]
  exact Matrix.det_isEmpty

@[simp]
theorem hankelDet_one (μ : ℝ) : hankelDet μ 1 = genCharlierMoment μ 0 := by
  rw [hankelDet_def, Matrix.det_fin_one, hankelMatrix_apply]
  rfl

theorem hankelDet_two (μ : ℝ) :
    hankelDet μ 2 =
      genCharlierMoment μ 0 * genCharlierMoment μ 2 - (genCharlierMoment μ 1) ^ 2 := by
  rw [hankelDet_def, Matrix.det_fin_two]
  simp [sq]

private lemma genCharlierInner_polyOfVec (μ : ℝ) {n : ℕ} (u v : Fin n → ℝ) :
    genCharlierInner μ (polyOfVec u) (polyOfVec v) = u ⬝ᵥ (hankelMatrix μ n *ᵥ v) := by
  rw [polyOfVec, genCharlierInner_sum_left]
  have h1 : ∀ j : Fin n,
      genCharlierInner μ (C (u j) * X ^ j.1) (polyOfVec v) =
        u j * ∑ k : Fin n, hankelMatrix μ n j k * v k := by
    intro j
    rw [genCharlierInner_smul_left, polyOfVec, genCharlierInner_sum_right]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [genCharlierInner_smul_right, genCharlierInner_X_pow, hankelMatrix_apply, mul_comm]
  simp_rw [h1]
  rfl

/-- Positive definiteness of the Hankel matrix `[M_{j+k}(\mu)]_{j,k=0}^{n-1}` for `\mu > 0`. -/
theorem hankelMatrix_posDef {μ : ℝ} (hμ : 0 < μ) (n : ℕ) : (hankelMatrix μ n).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hankelMatrix_isHermitian μ n, ?_⟩
  intro v hv
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, v j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hf : polyOfVec v ≠ 0 := by
    intro h0
    have hc : (polyOfVec v).coeff j₀.1 = 0 := by simp [h0]
    rw [coeff_polyOfVec] at hc
    exact hj₀ hc
  have hpos := genCharlierInner_self_pos hμ hf
  rw [genCharlierInner_polyOfVec] at hpos
  simpa using hpos

/-- Positivity of the Hankel determinants `\Delta_n(\mu) > 0` for `\mu > 0` and all `n`. -/
theorem hankelDet_pos {μ : ℝ} (hμ : 0 < μ) (n : ℕ) : 0 < hankelDet μ n := by
  rw [hankelDet_def]
  exact (hankelMatrix_posDef hμ n).det_pos

/-! ### Gram determinant identities and subdiagonal recurrence coefficient -/

private lemma genCharlierPoly_eq_polyOfVec (μ : ℝ) {n : ℕ} (j : Fin n) :
    genCharlierPoly μ j.1 = polyOfVec (fun k : Fin n ↦ (genCharlierPoly μ j.1).coeff k.1) := by
  ext m
  rcases lt_or_ge m n with hm | hm
  · exact (coeff_polyOfVec (fun k : Fin n ↦ (genCharlierPoly μ j.1).coeff k.1) ⟨m, hm⟩).symm
  · have hdeg : (genCharlierPoly μ j.1).natDegree < m := by
      rw [genCharlierPoly_natDegree]
      exact lt_of_lt_of_le j.2 hm
    rw [coeff_eq_zero_of_natDegree_lt hdeg, coeff_polyOfVec_of_le _ hm]

/-- Gram determinant identity `\Delta_n = \prod_{j=0}^{n-1} h_j`. -/
theorem hankelDet_eq_prod_normSq {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    hankelDet μ n = ∏ j ∈ Finset.range n, genCharlierNormSq μ j := by
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (genCharlierPoly μ j.1).coeff i.1
  have hV_det : V.det = 1 :=
    Matrix.det_matrixOfPolynomials (fun j : Fin n ↦ genCharlierPoly μ j.1)
      (fun j ↦ genCharlierPoly_natDegree μ j.1) (fun j ↦ genCharlierPoly_monic μ j.1)
  have hmat : Vᵀ * hankelMatrix μ n * V =
      Matrix.diagonal (fun j : Fin n ↦ genCharlierNormSq μ j.1) := by
    ext j k
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hdot : (∑ a : Fin n, Vᵀ j a * (hankelMatrix μ n * V) a k) =
        (fun a : Fin n ↦ V a j) ⬝ᵥ (hankelMatrix μ n *ᵥ fun b : Fin n ↦ V b k) := by
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply]
    rw [hdot, ← genCharlierInner_polyOfVec]
    have hj : polyOfVec (fun a : Fin n ↦ V a j) = genCharlierPoly μ j.1 := by
      simpa [V] using (genCharlierPoly_eq_polyOfVec μ j).symm
    have hk : polyOfVec (fun b : Fin n ↦ V b k) = genCharlierPoly μ k.1 := by
      simpa [V] using (genCharlierPoly_eq_polyOfVec μ k).symm
    rw [hj, hk, genCharlierInner_genCharlierPoly hμ]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hval : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      simp [hjk, hval]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hV_det, one_mul, mul_one,
    Matrix.det_diagonal, Fin.prod_univ_eq_prod_range] at hdet
  rw [hankelDet_def, hdet]

/-- Squared norm ratio `h_n = \Delta_{n+1} / \Delta_n` for `n \ge 0`. -/
theorem genCharlierNormSq_eq_hankelDet_div {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    genCharlierNormSq μ n = hankelDet μ (n + 1) / hankelDet μ n := by
  rw [hankelDet_eq_prod_normSq hμ (n + 1), Finset.prod_range_succ,
    ← hankelDet_eq_prod_normSq hμ n]
  exact (mul_div_cancel_left₀ _ (hankelDet_pos hμ n).ne').symm

/-- Subdiagonal recurrence coefficient `\gamma_n = \Delta_{n+1}\Delta_{n-1} / \Delta_n^2`
for `n \ge 1`. -/
theorem gammaCoeff_eq_hankelDet {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    gammaCoeff μ n = hankelDet μ (n + 1) * hankelDet μ (n - 1) / (hankelDet μ n) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [gammaCoeff_succ, Nat.succ_sub_one, genCharlierNormSq_eq_hankelDet_div hμ (m + 1),
    genCharlierNormSq_eq_hankelDet_div hμ m]
  have h1 : hankelDet μ (m + 1) ≠ 0 := (hankelDet_pos hμ (m + 1)).ne'
  have h0 : hankelDet μ m ≠ 0 := (hankelDet_pos hμ m).ne'
  field_simp

/-! ### Bordered Hankel determinants and diagonal recurrence coefficient -/

/-- The `n × n` bordered Hankel matrix obtained by replacing the last column of the
`n × n` Hankel matrix with `(M_n, M_{n+1}, \dots, M_{2n-1})^\top` (for `n \ge 1`). -/
def borderedHankelMatrix (μ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    if k.1 + 1 = n then genCharlierMoment μ (j.1 + n) else genCharlierMoment μ (j.1 + k.1)

theorem borderedHankelMatrix_def (μ : ℝ) (n : ℕ) :
    borderedHankelMatrix μ n = Matrix.of fun j k ↦
      if k.1 + 1 = n then genCharlierMoment μ (j.1 + n) else genCharlierMoment μ (j.1 + k.1) := by
  rfl

@[simp]
theorem borderedHankelMatrix_apply (μ : ℝ) (n : ℕ) (j k : Fin n) :
    borderedHankelMatrix μ n j k =
      if k.1 + 1 = n then genCharlierMoment μ (j.1 + n) else genCharlierMoment μ (j.1 + k.1) := by
  rfl

/-- The bordered Hankel determinant `\Lambda_n(\mu)` with conventions `\Lambda_0 = 0` and
`\Lambda_1 = M_1`. -/
def borderedHankelDet (μ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (borderedHankelMatrix μ n).det

theorem borderedHankelDet_def (μ : ℝ) (n : ℕ) :
    borderedHankelDet μ n = if n = 0 then 0 else (borderedHankelMatrix μ n).det := by
  rfl

theorem borderedHankelDet_eq_det (μ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    borderedHankelDet μ n = (borderedHankelMatrix μ n).det := by
  rw [borderedHankelDet_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

@[simp]
theorem borderedHankelDet_zero (μ : ℝ) : borderedHankelDet μ 0 = 0 := by
  simp [borderedHankelDet_def]

@[simp]
theorem borderedHankelDet_one (μ : ℝ) : borderedHankelDet μ 1 = genCharlierMoment μ 1 := by
  rw [borderedHankelDet_eq_det μ one_ne_zero, Matrix.det_fin_one, borderedHankelMatrix_apply]
  simp

private lemma genCharlierPoly_eq_X_pow_add_polyOfVec (μ : ℝ) (n : ℕ) :
    genCharlierPoly μ n =
      X ^ n + polyOfVec (fun k : Fin n ↦ (genCharlierPoly μ n).coeff k.1) := by
  ext m
  rw [coeff_add, coeff_X_pow]
  rcases lt_trichotomy m n with hm | rfl | hm
  · have h0 : (if m = n then (1 : ℝ) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne
    rw [h0, zero_add, coeff_polyOfVec _ ⟨m, hm⟩]
  · have hc : (genCharlierPoly μ m).coeff m = 1 := by
      have hm_coeff := (genCharlierPoly_monic μ m).coeff_natDegree
      rwa [genCharlierPoly_natDegree] at hm_coeff
    have h1 : (if m = m then (1 : ℝ) else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hc, h1, coeff_polyOfVec_of_le _ le_rfl, add_zero]
  · have h0 : (if m = n then (1 : ℝ) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne'
    have hdeg : (genCharlierPoly μ n).natDegree < m := by
      rw [genCharlierPoly_natDegree]
      exact hm
    rw [coeff_eq_zero_of_natDegree_lt hdeg, h0, coeff_polyOfVec_of_le _ hm.le, zero_add]

/-- Subleading coefficient `(P_n).\mathrm{coeff}(n-1) = -\Lambda_n(\mu) / \Delta_n(\mu)`
for `n \ge 1`. -/
theorem genCharlierPoly_subleadingCoeff_eq_neg_borderedHankel_div {μ : ℝ} (hμ : 0 < μ)
    {n : ℕ} (hn : 1 ≤ n) :
    (genCharlierPoly μ n).coeff (n - 1) = -(borderedHankelDet μ n / hankelDet μ n) := by
  let v : Fin n → ℝ := fun k ↦ (genCharlierPoly μ n).coeff k.1
  have hP : genCharlierPoly μ n = X ^ n + polyOfVec v :=
    genCharlierPoly_eq_X_pow_add_polyOfVec μ n
  have horth : ∀ j : Fin n,
      genCharlierMoment μ (j.1 + n) = -∑ k : Fin n, hankelMatrix μ n j k * v k := by
    intro j
    have hj_deg : (X ^ j.1 : ℝ[X]) = 0 ∨ (X ^ j.1 : ℝ[X]).natDegree < n := by
      refine Or.inr ?_
      rw [natDegree_X_pow]
      exact j.2
    have hz := genCharlierInner_eq_zero_of_natDegree_lt hμ hj_deg
    rw [hP, genCharlierInner_add_right, genCharlierInner_X_pow] at hz
    have hsum : genCharlierInner μ (X ^ j.1) (polyOfVec v) =
        ∑ k : Fin n, hankelMatrix μ n j k * v k := by
      simp only [polyOfVec, genCharlierInner_sum_right, genCharlierInner_smul_right,
        genCharlierInner_X_pow, hankelMatrix_apply]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum] at hz
    linarith
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hlast : last.1 = n - 1 := rfl
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦
    if k = last then -v i else if i = k then 1 else 0
  have hE_tri : E.IsUpperTriangular := by
    intro i k hki
    have hk_ne : k ≠ last := by
      intro hkl
      subst hkl
      have : i.1 ≤ n - 1 := by omega
      exact absurd hki (not_lt_of_ge this)
    have hik : i ≠ k := hki.ne'
    simp [E, hk_ne, hik]
  have hE_det : E.det = -((genCharlierPoly μ n).coeff (n - 1)) := by
    rw [Matrix.det_of_isUpperTriangular hE_tri, Finset.prod_eq_single last]
    · simp [E, v, last]
    · intro i _ hi
      simp [E, hi]
    · intro hl
      exact absurd (Finset.mem_univ last) hl
  have hmul : hankelMatrix μ n * E = borderedHankelMatrix μ n := by
    ext j k
    rw [Matrix.mul_apply, borderedHankelMatrix_apply]
    by_cases hk : k = last
    · have hk1 : k.1 + 1 = n := by
        have : k.1 = n - 1 := congrArg Fin.val hk
        omega
      simp only [hk1, ↓reduceIte]
      rw [horth j, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [E, hk, mul_neg]
    · have hk1 : k.1 + 1 ≠ n := by
        intro h
        apply hk
        exact Fin.ext (by omega)
      simp only [hk1, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp [E, hk]
      · intro m _ hmk
        simp [E, hk, hmk]
      · intro hkn
        exact absurd (Finset.mem_univ k) hkn
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, ← hankelDet_def, ← borderedHankelDet_eq_det μ (by omega : n ≠ 0),
    hE_det] at hdet
  have hH_ne : hankelDet μ n ≠ 0 := (hankelDet_pos hμ n).ne'
  field_simp
  linarith

/-- Telescoping sum `\sum_{j=0}^{n-1} \beta_j = \Lambda_n(\mu) / \Delta_n(\mu)`. -/
theorem sum_betaCoeff_eq_borderedHankelDet_div {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    ∑ j ∈ Finset.range n, betaCoeff μ j = borderedHankelDet μ n / hankelDet μ n := by
  rw [sum_betaCoeff_eq_neg_coeff hμ n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne',
      genCharlierPoly_subleadingCoeff_eq_neg_borderedHankel_div hμ hn, neg_neg]

/-- Hankel determinant formula
`\beta_n = \Lambda_{n+1}/\Delta_{n+1} - \Lambda_n/\Delta_n` for `n \ge 0`. -/
theorem betaCoeff_eq_borderedHankelDet {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    betaCoeff μ n =
      borderedHankelDet μ (n + 1) / hankelDet μ (n + 1) -
        borderedHankelDet μ n / hankelDet μ n := by
  have hnext := genCharlierPoly_subleadingCoeff_eq_neg_borderedHankel_div hμ (Nat.succ_pos n)
  rw [Nat.succ_sub_one] at hnext
  rw [betaCoeff_eq_coeff_sub hμ n, hnext]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne',
      genCharlierPoly_subleadingCoeff_eq_neg_borderedHankel_div hμ hn]
    ring

/-- Initial formula `\beta_0 = \Lambda_1 / \Delta_1` (`= M_1 / M_0`). -/
theorem betaCoeff_zero_eq_borderedHankelDet {μ : ℝ} (hμ : 0 < μ) :
    betaCoeff μ 0 = borderedHankelDet μ 1 / hankelDet μ 1 := by
  rw [betaCoeff_eq_borderedHankelDet hμ 0, borderedHankelDet_zero, hankelDet_zero, zero_div,
    sub_zero]

/-! ### Remark: distinction from the fully shifted Hankel determinant -/

/-- The fully shifted `n × n` Hankel matrix `[M_{j+k+1}(\mu)]_{j,k=0}^{n-1}`. -/
def shiftedHankelMatrix (μ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ genCharlierMoment μ (j.1 + k.1 + 1)

theorem shiftedHankelMatrix_def (μ : ℝ) (n : ℕ) :
    shiftedHankelMatrix μ n = Matrix.of fun j k ↦ genCharlierMoment μ (j.1 + k.1 + 1) := by
  rfl

@[simp]
theorem shiftedHankelMatrix_apply (μ : ℝ) (n : ℕ) (j k : Fin n) :
    shiftedHankelMatrix μ n j k = genCharlierMoment μ (j.1 + k.1 + 1) := by
  rfl

/-- The fully shifted Hankel determinant `\det [M_{j+k+1}(\mu)]_{j,k=0}^{n-1}`. -/
def shiftedHankelDet (μ : ℝ) (n : ℕ) : ℝ :=
  (shiftedHankelMatrix μ n).det

theorem shiftedHankelDet_def (μ : ℝ) (n : ℕ) :
    shiftedHankelDet μ n = (shiftedHankelMatrix μ n).det := by
  rfl

@[simp]
theorem shiftedHankelDet_zero (μ : ℝ) : shiftedHankelDet μ 0 = 1 := by
  rw [shiftedHankelDet_def]
  exact Matrix.det_isEmpty

@[simp]
theorem shiftedHankelDet_one (μ : ℝ) : shiftedHankelDet μ 1 = genCharlierMoment μ 1 := by
  rw [shiftedHankelDet_def, Matrix.det_fin_one, shiftedHankelMatrix_apply]
  rfl

/-- Explicit formula `\Lambda_2(\mu) = \mu M_0(\mu)^2`. -/
theorem borderedHankelDet_two (μ : ℝ) :
    borderedHankelDet μ 2 = μ * (genCharlierMoment μ 0) ^ 2 := by
  rw [borderedHankelDet_eq_det μ (by norm_num), Matrix.det_fin_two]
  simp only [borderedHankelMatrix_apply, Fin.val_zero, Fin.val_one]
  norm_num
  have h2 := genCharlierMoment_add_two μ 0
  have h3 := genCharlierMoment_add_two μ 1
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    one_mul] at h2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h3
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul] at h3
  rw [h2, h3]
  ring

/-- Explicit formula for the `2 × 2` shifted Hankel determinant. -/
theorem shiftedHankelDet_two (μ : ℝ) :
    shiftedHankelDet μ 2 =
      μ * (genCharlierMoment μ 0 * genCharlierMoment μ 1 + (genCharlierMoment μ 1) ^ 2 -
        μ * (genCharlierMoment μ 0) ^ 2) := by
  rw [shiftedHankelDet_def, Matrix.det_fin_two]
  simp only [shiftedHankelMatrix_apply, Fin.val_zero, Fin.val_one]
  have h2 := genCharlierMoment_add_two μ 0
  have h3 := genCharlierMoment_add_two μ 1
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    one_mul] at h2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h3
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul] at h3
  rw [h2, h3]
  ring

/-- Difference `\Lambda_2(\mu) - \det[M_{j+k+1}(\mu)]_{j,k=0}^1`. -/
theorem borderedHankelDet_two_sub_shiftedHankelDet_two (μ : ℝ) :
    borderedHankelDet μ 2 - shiftedHankelDet μ 2 =
      μ * ((1 + μ) * (genCharlierMoment μ 0) ^ 2 -
        genCharlierMoment μ 0 * genCharlierMoment μ 1 - (genCharlierMoment μ 1) ^ 2) := by
  rw [borderedHankelDet_two, shiftedHankelDet_two]
  ring

/-- At `\mu = 1`, `M_1(1) < M_0(1)` and `\Lambda_2(1) > \det[M_{j+k+1}(1)]_{j,k=0}^1`. -/
theorem shiftedHankelDet_two_lt_borderedHankelDet_two_at_one :
    shiftedHankelDet 1 2 < borderedHankelDet 1 2 := by
  have hμ : (0 : ℝ) < 1 := one_pos
  have hM0_pos : 0 < genCharlierMoment 1 0 := genCharlierMoment_zero_pos hμ
  have hM1_pos : 0 < genCharlierMoment 1 1 := genCharlierMoment_pos hμ 1
  have hM2 : genCharlierMoment 1 2 = genCharlierMoment 1 0 := by
    have h := genCharlierMoment_add_two 1 0
    simpa using h
  have hgam : 0 < gammaCoeff 1 1 := gammaCoeff_pos hμ le_rfl
  rw [gammaCoeff_one_eq_moment hμ, hM2] at hgam
  have hnum_pos : 0 < (genCharlierMoment 1 0) ^ 2 - (genCharlierMoment 1 1) ^ 2 := by
    have hden_pos : 0 < (genCharlierMoment 1 0) ^ 2 := sq_pos_of_pos hM0_pos
    have hmul := mul_pos hgam hden_pos
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
    linarith
  have hM1_lt_M0 : genCharlierMoment 1 1 < genCharlierMoment 1 0 := by
    nlinarith
  have hdiff : 0 < borderedHankelDet 1 2 - shiftedHankelDet 1 2 := by
    rw [borderedHankelDet_two_sub_shiftedHankelDet_two]
    nlinarith
  linarith

/-- At `\mu = 1`, the bordered and fully shifted `2 × 2` Hankel determinants already differ. -/
theorem borderedHankelDet_two_ne_shiftedHankelDet_two_at_one :
    borderedHankelDet 1 2 ≠ shiftedHankelDet 1 2 :=
  shiftedHankelDet_two_lt_borderedHankelDet_two_at_one.ne'

/-- At `\mu = 1`, replacing `\Lambda_n` by the shifted determinant in the `\beta_n` formula
fails for `n = 1`. -/
theorem shiftedHankelDet_ratio_ne_betaCoeff_at_one :
    shiftedHankelDet 1 2 / hankelDet 1 2 - shiftedHankelDet 1 1 / hankelDet 1 1 ≠
      betaCoeff 1 1 := by
  rw [betaCoeff_eq_borderedHankelDet one_pos 1, shiftedHankelDet_one, borderedHankelDet_one]
  intro h
  have hdiff : (shiftedHankelDet 1 2 - borderedHankelDet 1 2) / hankelDet 1 2 = 0 := by
    linear_combination h
  have h2 : (hankelDet 1 2) ≠ 0 := (hankelDet_pos one_pos 2).ne'
  rw [div_eq_zero_iff] at hdiff
  rcases hdiff with hnum | hden
  · exact borderedHankelDet_two_ne_shiftedHankelDet_two_at_one (sub_eq_zero.mp hnum).symm
  · exact h2 hden

/-- Existence of a positive parameter `\mu > 0` where the `n = 2` bordered and shifted
determinants differ and the shifted ratio fails to equal `\beta_1(\mu)`. -/
theorem exists_borderedHankelDet_two_ne_shiftedHankelDet_two :
    ∃ μ : ℝ, 0 < μ ∧
      borderedHankelDet μ 2 ≠ shiftedHankelDet μ 2 ∧
      shiftedHankelDet μ 2 / hankelDet μ 2 - shiftedHankelDet μ 1 / hankelDet μ 1 ≠
        betaCoeff μ 1 :=
  ⟨1, one_pos, borderedHankelDet_two_ne_shiftedHankelDet_two_at_one,
    shiftedHankelDet_ratio_ne_betaCoeff_at_one⟩

end Papers.arxiv_2609_35895
