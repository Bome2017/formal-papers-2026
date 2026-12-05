module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Hong Duong,
   Christian Hilbe, "Adaptive dynamics of alternating Prisoner's Dilemma with memory N",
   arXiv:2601.18671v1, https://arxiv.org/abs/2601.18671. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18671.Setup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Symmetries of the Alternating Prisoner's Dilemma Setup and Adaptive Dynamics

Formalization of orthogonal setup symmetries, classification of admissible transition-matrix
symmetries, and time-reversal action-inversion symmetry of adaptive dynamics for the repeated
alternating Prisoner's Dilemma with finite memory `N` under standard Lean axioms, following
Sections 2.4–2.5 of Balabanova, Duong, and Hilbe (`arXiv:2601.18671v1`).

## Main declarations

* `Papers.arxiv_2601_18671.dotProduct_mulVec_of_orthogonal`, `vecMul_conj_of_orthogonal`,
  `stationaryDist_eq_of_orthogonal_conj`, `expectedPayoff_invariant_of_orthogonal`: Orthogonal
  invariance of inner products, left fixed vectors, stationary distributions, and expected payoffs.
* `Papers.arxiv_2601_18671.IsStationaryProbVec`, `IsAdmissibleOrthogonal`, `IsPermutationMatrix`,
  `isPermutationMatrix_of_isAdmissibleOrthogonal`: Admissible orthogonal transformations and
  reduction to permutation matrices for `0 < N`.
* `Papers.arxiv_2601_18671.flipHistory`, `symmetryPerm`, `symmetryMatrixJ`, `quarterBlockIndex`,
  `symmetryMatrixJ_succ`, `isAdmissibleOrthogonal_symmetryMatrixJ`, `isAdmissibleOrthogonal_iff`:
  Klein four-group matrices `J_N^1, J_N^2, J_N^3, J_N^4`, recursive Kronecker structure, and
  classification of all admissible orthogonal matrices for `0 < N`.
* `Papers.arxiv_2601_18671.reversalMatrix`, `strategyInversion`, `skewTranspose`,
  `neg_stagePayoffVector_add_const_eq_reversalMatrix_mulVec`, `transitionMatrix_strategyInversion`,
  `reversalMatrix_conj_eq_skewTranspose_transpose`, `adaptiveDynamicsField_strategyInversion`,
  `isAdaptiveTrajectoryOn_strategyInversion_neg`, `isAdaptiveTrajectory_strategyInversion_neg`:
  Equal-gains payoff reversal, transition-matrix symmetry triad, vector-field equivariance, and
  time-reversed trajectory symmetry (local and global).

## Source correspondence

* Section 2.4 (`main.tex`, lines 445–474, Eq. (2.11)): Lemma 2.8
  (`expectedPayoff_invariant_of_orthogonal`), Lemma 2.9
  (`isPermutationMatrix_of_isAdmissibleOrthogonal`).
* Section 2.4.1 (`main.tex`, lines 475–565, Eq. (2.12)): Lemma 2.10 (`symmetryMatrixJ_one_zero`..
  `symmetryMatrixJ_one_three`, `symmetryMatrixJ_one_one_conj_transitionMatrix_one`,
  `symmetryMatrixJ_one_two_conj_transitionMatrix_one`,
  `isAdmissibleOrthogonal_symmetryMatrixJ_one`), recursive construction (`symmetryMatrixJ_succ`),
  Theorem 2.11 (`isAdmissibleOrthogonal_iff`).
* Section 2.5 (`main.tex`, lines 566–634, Eqs. (2.13)–(2.15)): Lemma 2.12
  (`neg_stagePayoffVector_add_const_eq_reversalMatrix_mulVec`), Theorem 2.13
  (`isAdaptiveTrajectoryOn_strategyInversion_neg`, `isAdaptiveTrajectory_strategyInversion_neg`).

## Formalization Notes

* Section 2.4.1 (`main.tex`, lines 520, 522): in the proof display of `\mathbf{M}_1(\mathbf{p},
  \mathbf{q})`, rows 2 and 4 print `q_2` in place of `q_4` (and row 2 col 4 prints `1 - p_1` for
  `1 - p_2`), whereas lines 531–546 use `q_4` and `p_2`; line 538 prints `q_{CD}` for `q_{DC}`;
  line 540 prints `J_2^2` for `J_1^3`; line 554 prints `J^i_{N-1}` for `J^i_1`; line 559 `J^4_n`.
* Section 2.5 (`main.tex`, lines 576, 588, 594–630): `J_N^8` is written by carryover from
  simultaneous games for the reversal matrix `J_N^4` (line 570), and line 588 prints
  `1 - p_{CC\ldots C}(t)` in the last coordinate in place of `1 - p_{CC\ldots C}(-t)`.
-/

public section

namespace Papers.arxiv_2601_18671

open scoped Matrix

private lemma transpose_mul_eq_one {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O * Oᵀ = 1) : Oᵀ * O = 1 := by
  have hdet : IsUnit O.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have := congrArg Matrix.det hO; simp [Matrix.det_mul, h0] at this
  have hinv : Oᵀ = O⁻¹ := by
    calc Oᵀ = (O⁻¹ * O) * Oᵀ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = O⁻¹ := by rw [Matrix.mul_assoc, hO, Matrix.mul_one]
  rw [hinv, Matrix.nonsing_inv_mul _ hdet]

/-! ### Orthogonal transformations and payoff invariance -/

/-- Orthogonal transformations preserve standard Euclidean inner products. -/
theorem dotProduct_mulVec_of_orthogonal {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : O * Oᵀ = 1)
    (ν f : Fin n → ℝ) : dotProduct (O *ᵥ ν) (O *ᵥ f) = dotProduct ν f := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    transpose_mul_eq_one hO, Matrix.one_mulVec]
/-- Conjugating `M` by an orthogonal matrix `O` maps any left fixed vector `ν` to `O *ᵥ ν`. -/
theorem vecMul_conj_of_orthogonal {n : ℕ} {O M : Matrix (Fin n) (Fin n) ℝ} {ν : Fin n → ℝ}
    (hO : O * Oᵀ = 1) (hν : Matrix.vecMul ν M = ν) :
    Matrix.vecMul (O *ᵥ ν) (O * M * Oᵀ) = O *ᵥ ν := by
  have htr : (O * M * Oᵀ)ᵀ = O * Mᵀ * Oᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  calc Matrix.vecMul (O *ᵥ ν) (O * M * Oᵀ) = (O * Mᵀ * Oᵀ) *ᵥ (O *ᵥ ν) := by
        rw [← Matrix.mulVec_transpose, htr]
    _ = (O * Mᵀ * (Oᵀ * O)) *ᵥ ν := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = O *ᵥ (Mᵀ *ᵥ ν) := by rw [transpose_mul_eq_one hO, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    _ = O *ᵥ ν := by rw [Matrix.mulVec_transpose, hν]
/-- Orthogonal conjugation of `transitionMatrix` preserving total mass maps `stationaryDist N p q`
to `stationaryDist N p' q'`. -/
theorem stationaryDist_eq_of_orthogonal_conj {N : ℕ}
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ} {p q p' q' : Fin (2 ^ (2 * N)) → ℝ}
    (hO : O * Oᵀ = 1) (hdet : (payoffDetDen N p q).det ≠ 0)
    (hdet' : (payoffDetDen N p' q').det ≠ 0)
    (hM : O * transitionMatrix N p q * Oᵀ = transitionMatrix N p' q')
    (hsum : (∑ i, (O *ᵥ stationaryDist N p q) i) = 1) :
    O *ᵥ stationaryDist N p q = stationaryDist N p' q' :=
  (stationaryDist_unique hdet' _).mp
    ⟨hM ▸ vecMul_conj_of_orthogonal hO (stationaryDist_vecMul_transitionMatrix hdet), hsum⟩
/-- Expected stage payoff is invariant under simultaneous orthogonal transformation of transition
matrices, stationary distributions, and stage payoff vectors. -/
theorem expectedPayoff_invariant_of_orthogonal {N : ℕ}
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ} {p q p' q' : Fin (2 ^ (2 * N)) → ℝ}
    (hO : O * Oᵀ = 1) (hdet : (payoffDetDen N p q).det ≠ 0)
    (hdet' : (payoffDetDen N p' q').det ≠ 0)
    (hM : O * transitionMatrix N p q * Oᵀ = transitionMatrix N p' q')
    (hsum : (∑ i, (O *ᵥ stationaryDist N p q) i) = 1) (f : Fin (2 ^ (2 * N)) → ℝ) :
    expectedPayoff N p' q' (O *ᵥ f) = expectedPayoff N p q f := by
  rw [expectedPayoff_def, expectedPayoff_def,
    ← stationaryDist_eq_of_orthogonal_conj hO hdet hdet' hM hsum,
    dotProduct_mulVec_of_orthogonal hO]

/-! ### Admissible orthogonal matrices and reduction to permutation matrices -/

/-- Entrywise nonnegative normalized left fixed vector of `transitionMatrix N p q`. -/
def IsStationaryProbVec (N : ℕ) (p q ν : Fin (2 ^ (2 * N)) → ℝ) : Prop :=
  (∀ i, 0 ≤ ν i) ∧ (∑ i, ν i = 1) ∧ Matrix.vecMul ν (transitionMatrix N p q) = ν
/-- Definitional unfolding of `IsStationaryProbVec`. -/
theorem isStationaryProbVec_def (N : ℕ) (p q ν : Fin (2 ^ (2 * N)) → ℝ) :
    IsStationaryProbVec N p q ν =
      ((∀ i, 0 ≤ ν i) ∧ (∑ i, ν i = 1) ∧ Matrix.vecMul ν (transitionMatrix N p q) = ν) := by rfl
/-- Characterization of `IsStationaryProbVec` by nonnegativity, normalization, and stationarity. -/
@[simp, grind =] theorem isStationaryProbVec_iff (N : ℕ) (p q ν : Fin (2 ^ (2 * N)) → ℝ) :
    IsStationaryProbVec N p q ν ↔
      (∀ i, 0 ≤ ν i) ∧ (∑ i, ν i = 1) ∧ Matrix.vecMul ν (transitionMatrix N p q) = ν := by rfl
/-- For `0 < N` and strictly stochastic `p, q`, `stationaryDist N p q` is a stationary probability
vector. -/
theorem isStationaryProbVec_stationaryDist {N : ℕ} (hN : 0 < N) {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsStrictlyStochastic N p) (hq : IsStrictlyStochastic N q) :
    IsStationaryProbVec N p q (stationaryDist N p q) :=
  let hdet := payoffDetDen_det_ne_zero hN hp hq
  ⟨fun i ↦ le_of_lt (stationaryDist_pos hN hp hq i), stationaryDist_sum_eq_one hdet,
    stationaryDist_vecMul_transitionMatrix hdet⟩
/-- Admissible orthogonal matrix: `O * Oᵀ = 1` and for all valid `(p, q)` there exist valid
`(p', q')` with `O * transitionMatrix N p q * Oᵀ = transitionMatrix N p' q'` and `ν ↦ O *ᵥ ν`
preserving stationary probability vectors. -/
def IsAdmissibleOrthogonal (N : ℕ) (O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) : Prop :=
  O * Oᵀ = 1 ∧ ∀ p q, IsValidStrategy N p → IsValidStrategy N q →
    ∃ p' q', IsValidStrategy N p' ∧ IsValidStrategy N q' ∧
      O * transitionMatrix N p q * Oᵀ = transitionMatrix N p' q' ∧
      (∀ ν, IsStationaryProbVec N p q ν → IsStationaryProbVec N p' q' (O *ᵥ ν))
/-- Definitional unfolding of `IsAdmissibleOrthogonal`. -/
theorem isAdmissibleOrthogonal_def (N : ℕ)
    (O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) :
    IsAdmissibleOrthogonal N O = (O * Oᵀ = 1 ∧ ∀ p q, IsValidStrategy N p → IsValidStrategy N q →
      ∃ p' q', IsValidStrategy N p' ∧ IsValidStrategy N q' ∧
        O * transitionMatrix N p q * Oᵀ = transitionMatrix N p' q' ∧
        (∀ ν, IsStationaryProbVec N p q ν → IsStationaryProbVec N p' q' (O *ᵥ ν))) := by rfl
/-- Permutation matrix with `O i j = 1` if `j = σ i` and `0` otherwise (`(O *ᵥ v) i = v (σ i)`). -/
def IsPermutationMatrix {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), O = Matrix.of fun i j ↦ if j = σ i then 1 else 0
/-- Definitional unfolding of `IsPermutationMatrix`. -/
theorem isPermutationMatrix_def {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) :
    IsPermutationMatrix O =
      ∃ σ : Equiv.Perm (Fin n), O = Matrix.of fun i j ↦ if j = σ i then 1 else 0 := by rfl
/-- Equivalence characterization of `IsPermutationMatrix`. -/
@[simp, grind =] theorem isPermutationMatrix_iff {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) :
    IsPermutationMatrix O ↔
      ∃ σ : Equiv.Perm (Fin n), O = Matrix.of fun i j ↦ if j = σ i then 1 else 0 := by rfl

private def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = σ i then 1 else 0
@[simp] private lemma permMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMatrix σ i j = if j = σ i then 1 else 0 := rfl
@[simp] private lemma permMatrix_mulVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ)
    (i : Fin n) : (permMatrix σ *ᵥ v) i = v (σ i) := by
  simp only [Matrix.mulVec, dotProduct, permMatrix_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro j _ hj; simp [hj]
  · intro habs; exact absurd (Finset.mem_univ _) habs
private lemma permMatrix_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ)ᵀ = permMatrix σ.symm := by
  ext i j; simp only [Matrix.transpose_apply, permMatrix_apply]
  by_cases h : j = σ.symm i
  · subst h; simp
  · simp [h, show i ≠ σ j from fun heq ↦ h (by rw [heq, Equiv.symm_apply_apply])]
private lemma permMatrix_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMatrix σ * permMatrix τ = permMatrix (σ.trans τ) := by
  ext i j; simp only [Matrix.mul_apply, permMatrix_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [↓reduceIte, one_mul]; rfl
  · intro k _ hk; simp [hk]
  · intro habs; exact absurd (Finset.mem_univ _) habs
@[simp] private lemma permMatrix_refl {n : ℕ} : permMatrix (Equiv.refl (Fin n)) = 1 := by
  ext i j; simp [permMatrix_apply, Matrix.one_apply, eq_comm]
private lemma permMatrix_mul_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMatrix σ * (permMatrix σ)ᵀ = 1 := by
  rw [permMatrix_transpose, permMatrix_mul, Equiv.self_trans_symm, permMatrix_refl]
private lemma permMatrix_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (permMatrix σ * M * (permMatrix σ)ᵀ) i j = M (σ i) (σ j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp only [↓reduceIte, mul_one]; rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro k _ hk; simp [hk]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro k _ hk; simp [hk]
  · intro habs; exact absurd (Finset.mem_univ _) habs
private lemma list_prod_conj_of_orthogonal {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O * Oᵀ = 1) : ∀ (L : List (Matrix (Fin n) (Fin n) ℝ)),
      O * L.prod * Oᵀ = (L.map fun M ↦ O * M * Oᵀ).prod
  | [] => by simpa using hO
  | M :: Ms => by
    rw [List.map_cons, List.prod_cons, List.prod_cons, ← list_prod_conj_of_orthogonal hO Ms]
    calc O * (M * Ms.prod) * Oᵀ = O * M * (Oᵀ * O) * Ms.prod * Oᵀ := by
          rw [transpose_mul_eq_one hO, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = O * M * Oᵀ * (O * Ms.prod * Oᵀ) := by simp [Matrix.mul_assoc]
private lemma list_prod_nonneg {n : ℕ} : ∀ {L : List (Matrix (Fin n) (Fin n) ℝ)},
    (∀ M ∈ L, ∀ i j, 0 ≤ M i j) → ∀ i j, 0 ≤ L.prod i j
  | [], _, i, j => by by_cases h : i = j <;> simp [h]
  | M :: Ms, hL, i, j => by
    rw [List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hL M List.mem_cons_self i k)
      (list_prod_nonneg (fun A hA ↦ hL A (List.mem_cons_of_mem M hA)) k j)
private lemma isPermutationMatrix_of_orthogonal_nonneg {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O * Oᵀ = 1) (hnn : ∀ i j, 0 ≤ O i j) : IsPermutationMatrix O := by
  classical
  have hOT : Oᵀ * O = 1 := transpose_mul_eq_one hO
  have hrow_orth : ∀ {i₁ i₂ j : Fin n}, i₁ ≠ i₂ → O i₁ j * O i₂ j = 0 := fun {i₁ i₂ j} hne ↦ by
    have h0 : (∑ k, O i₁ k * O i₂ k) = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, hne] using congr_fun (congr_fun hO i₁) i₂
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hnn i₁ k) (hnn i₂ k)).mp h0 j
      (Finset.mem_univ j)
  have hcol_orth : ∀ {i j₁ j₂ : Fin n}, j₁ ≠ j₂ → O i j₁ * O i j₂ = 0 := fun {i j₁ j₂} hne ↦ by
    have h0 : (∑ k, O k j₁ * O k j₂) = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, hne] using congr_fun (congr_fun hOT j₁) j₂
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hnn k j₁) (hnn k j₂)).mp h0 i
      (Finset.mem_univ i)
  have hex : ∀ i : Fin n, ∃ j : Fin n, O i j ≠ 0 := fun i ↦ by
    by_contra! hall
    have h1 : (∑ k, O i k * O i k) = 1 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hO i) i
    simp [hall] at h1
  let f : Fin n → Fin n := fun i ↦ Classical.choose (hex i)
  have hf_ne : ∀ i, O i (f i) ≠ 0 := fun i ↦ Classical.choose_spec (hex i)
  have hf_zero : ∀ i j, j ≠ f i → O i j = 0 := fun i j hj ↦
    (mul_eq_zero.mp (hcol_orth hj)).resolve_right (hf_ne i)
  have hf_one : ∀ i, O i (f i) = 1 := fun i ↦ by
    have h1 : (∑ k, O i k * O i k) = 1 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hO i) i
    rw [Finset.sum_eq_single (f i) (fun k _ hk ↦ by rw [hf_zero i k hk, zero_mul])
      (fun habs ↦ absurd (Finset.mem_univ _) habs)] at h1
    nlinarith [hnn i (f i)]
  have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ by
    by_contra hne; have := hrow_orth (j := f i₁) hne
    rw [hf_one i₁, heq, hf_one i₂] at this; norm_num at this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ?_⟩
  ext i j; change O i j = if j = f i then 1 else 0; split_ifs with hj
  · subst hj; exact hf_one i
  · exact hf_zero i j hj
/-- Every admissible orthogonal matrix for `0 < N` fixes the all-ones vector (`O *ᵥ 1 = 1`). -/
theorem mulVec_one_of_isAdmissibleOrthogonal {N : ℕ} (hN : 0 < N)
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ}
    (hAdm : IsAdmissibleOrthogonal N O) : O *ᵥ 1 = 1 := by
  rcases hAdm with ⟨hO, hconj⟩; have hOT : Oᵀ * O = 1 := transpose_mul_eq_one hO
  let p₀ : Fin (2 ^ (2 * N)) → ℝ := fun _ ↦ 1 / 2
  have hp₀ : IsStrictlyStochastic N p₀ := (isStrictlyStochastic_iff N p₀).mpr fun _ ↦ by
    norm_num [p₀]
  obtain ⟨p₀', q₀', _, _, hM₀, hstat₀⟩ := hconj p₀ p₀ hp₀.isValidStrategy hp₀.isValidStrategy
  have hker : (transitionMatrix N p₀ p₀ - 1) *ᵥ (Oᵀ *ᵥ 1) = 0 := by
    have h1 : (O * transitionMatrix N p₀ p₀ * Oᵀ) *ᵥ 1 = 1 := by
      rw [hM₀, transitionMatrix_mulVec_one]
    have h2 := congrArg (Oᵀ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, show Oᵀ * (O * transitionMatrix N p₀ p₀ * Oᵀ) =
      (Oᵀ * O) * transitionMatrix N p₀ p₀ * Oᵀ by simp [Matrix.mul_assoc], hOT, Matrix.one_mul,
      ← Matrix.mulVec_mulVec] at h2
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, h2, sub_self]
  obtain ⟨c, hc⟩ := (ker_transitionMatrix_sub_one hN hp₀ hp₀ (Oᵀ *ᵥ 1)).mp hker
  let ν₀ := stationaryDist N p₀ p₀
  have hν₀ : IsStationaryProbVec N p₀ p₀ ν₀ := isStationaryProbVec_stationaryDist hN hp₀ hp₀
  have hc1 : c = 1 := by
    have hdot : dotProduct 1 (O *ᵥ ν₀) = 1 := by simpa [dotProduct] using (hstat₀ ν₀ hν₀).2.1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hc] at hdot
    have hmul : c * (∑ i, ν₀ i) = 1 := by
      simpa [dotProduct, Function.const_apply, Finset.mul_sum] using hdot
    rwa [hν₀.2.1, mul_one] at hmul
  have hOT1 : Oᵀ *ᵥ 1 = 1 := by ext i; simpa [hc1] using congr_fun hc i
  calc O *ᵥ 1 = O *ᵥ (Oᵀ *ᵥ 1) := by rw [hOT1]
    _ = 1 := by rw [Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
/-- Every admissible orthogonal matrix for the memory-`N` alternating game (`0 < N`) is a
permutation matrix. -/
theorem isPermutationMatrix_of_isAdmissibleOrthogonal {N : ℕ} (hN : 0 < N)
    {O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ}
    (hAdm : IsAdmissibleOrthogonal N O) : IsPermutationMatrix O := by
  have hO1 : O *ᵥ 1 = 1 := mulVec_one_of_isAdmissibleOrthogonal hN hAdm
  rcases hAdm with ⟨hO, hconj⟩; refine isPermutationMatrix_of_orthogonal_nonneg hO fun j s ↦ ?_
  obtain ⟨ps, qs, hps, hqs, hprod⟩ := exists_validStrategy_prod_eq_constCol hN s
  let L := List.ofFn fun k ↦ transitionMatrix N (ps k) (qs k)
  let Cs : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ :=
    Matrix.of fun _ col ↦ if col = s then 1 else 0
  have hLconj_nn : ∀ M ∈ L.map (fun A ↦ O * A * Oᵀ), ∀ r c, 0 ≤ M r c := by
    intro M hM r c; rcases List.mem_map.mp hM with ⟨A, hA, rfl⟩
    rcases List.mem_ofFn.mp hA with ⟨k, rfl⟩
    obtain ⟨p', q', hp', hq', hMk, _⟩ := hconj (ps k) (qs k) (hps k) (hqs k)
    rw [hMk]; exact transitionMatrix_nonneg hp' hq' r c
  have hnnCs : 0 ≤ (O * Cs * Oᵀ) 0 j := by
    rw [show O * Cs * Oᵀ = (L.map fun A ↦ O * A * Oᵀ).prod by
      rw [← list_prod_conj_of_orthogonal hO L, hprod]]
    exact list_prod_nonneg hLconj_nn 0 j
  have heval : (O * Cs * Oᵀ) 0 j = O j s := by
    simp only [Cs, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single s]
    · have hrow0 : (∑ x, O 0 x) = 1 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hO1 0
      simp [hrow0]
    · intro b _ hb; simp [hb]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  linarith

/-! ### Explicit `\mathbb{Z}_2 × \mathbb{Z}_2` symmetry matrices -/

/-- Coordinatewise action involution on `2N`-histories indexed by `m : Fin 4` (`0` id, `1` odd
indices, `2` even indices, `3` all indices). -/
def flipHistory (N : ℕ) (m : Fin 4) (h : Fin (2 * N) → Action) : Fin (2 * N) → Action :=
  fun k ↦ match m with
    | 0 => h k | 1 => if k.1 % 2 = 1 then (h k).swap else h k
    | 2 => if k.1 % 2 = 0 then (h k).swap else h k | 3 => (h k).swap
/-- Definitional unfolding of `flipHistory`. -/
theorem flipHistory_def (N : ℕ) (m : Fin 4) (h : Fin (2 * N) → Action) (k : Fin (2 * N)) :
    flipHistory N m h k = match m with
      | 0 => h k | 1 => if k.1 % 2 = 1 then (h k).swap else h k
      | 2 => if k.1 % 2 = 0 then (h k).swap else h k | 3 => (h k).swap := by rfl
/-- Each `flipHistory N m` is an involution on `2N`-histories. -/
@[simp] theorem flipHistory_flipHistory (N : ℕ) (m : Fin 4) (h : Fin (2 * N) → Action) :
    flipHistory N m (flipHistory N m h) = h := by
  funext k; fin_cases m
  · rfl
  · dsimp only [flipHistory]; split_ifs <;> simp
  · dsimp only [flipHistory]; split_ifs <;> simp
  · simp [flipHistory]
private def flipHistoryEquiv (N : ℕ) (m : Fin 4) : Equiv.Perm (Fin (2 * N) → Action) :=
  ⟨flipHistory N m, flipHistory N m, flipHistory_flipHistory N m, flipHistory_flipHistory N m⟩
/-- State-space permutation on `Fin (2 ^ (2 * N))` induced by `flipHistory N m`. -/
def symmetryPerm (N : ℕ) (m : Fin 4) : Equiv.Perm (Fin (2 ^ (2 * N))) :=
  (historyEquiv N).symm.trans ((flipHistoryEquiv N m).trans (historyEquiv N))
/-- Definitional characterization of `symmetryPerm`. -/
theorem symmetryPerm_apply (N : ℕ) (m : Fin 4) (i : Fin (2 ^ (2 * N))) :
    symmetryPerm N m i = historyEquiv N (flipHistory N m ((historyEquiv N).symm i)) := by rfl
/-- Applying `symmetryPerm N m` twice is the identity. -/
@[simp] theorem symmetryPerm_symmetryPerm (N : ℕ) (m : Fin 4) (i : Fin (2 ^ (2 * N))) :
    symmetryPerm N m (symmetryPerm N m i) = i := by
  rw [symmetryPerm_apply, symmetryPerm_apply, Equiv.symm_apply_apply, flipHistory_flipHistory,
    Equiv.apply_symm_apply]
/-- Each `symmetryPerm N m` is self-inverse. -/
@[simp] theorem symmetryPerm_symm (N : ℕ) (m : Fin 4) :
    (symmetryPerm N m).symm = symmetryPerm N m :=
  Equiv.ext fun i ↦ (symmetryPerm N m).symm_apply_eq.mpr (symmetryPerm_symmetryPerm N m i).symm
/-- For `m = 0`, `symmetryPerm N 0` is the identity permutation. -/
@[simp] theorem symmetryPerm_zero (N : ℕ) : symmetryPerm N 0 = Equiv.refl _ :=
  Equiv.ext fun i ↦ by
    rw [symmetryPerm_apply]
    have h : flipHistory N 0 ((historyEquiv N).symm i) = (historyEquiv N).symm i := rfl
    rw [h, Equiv.apply_symm_apply]; rfl
/-- For `m = 3`, `symmetryPerm N 3` reverses the state index (`i ↦ i.rev`). -/
@[simp] theorem symmetryPerm_three_apply (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    symmetryPerm N 3 i = i.rev := by
  change historyEquiv N (Action.swap ∘ (historyEquiv N).symm i) = i.rev
  rw [historyEquiv_swap_comp, Equiv.apply_symm_apply]
private lemma symmetryPerm_two_one_apply (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    symmetryPerm N 2 (symmetryPerm N 1 i) = symmetryPerm N 3 i := by
  rw [symmetryPerm_apply, symmetryPerm_apply, symmetryPerm_apply, Equiv.symm_apply_apply]
  congr 1; funext k; rcases Nat.mod_two_eq_zero_or_one k.1 with hk | hk <;> simp [flipHistory, hk]
private lemma symmetryPerm_one_two_apply (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    symmetryPerm N 1 (symmetryPerm N 2 i) = symmetryPerm N 3 i := by
  rw [symmetryPerm_apply, symmetryPerm_apply, symmetryPerm_apply, Equiv.symm_apply_apply]
  congr 1; funext k; rcases Nat.mod_two_eq_zero_or_one k.1 with hk | hk <;> simp [flipHistory, hk]
@[simp] private lemma ofBit_two_early : Action.ofBit 2 = .C := by
  simpa using Action.ofBit_two_mul_add 1 0
@[simp] private lemma ofBit_three_early : Action.ofBit 3 = .D := by
  simpa using Action.ofBit_two_mul_add 1 1
private def kleinMap : Fin 4 → Fin 4 → Fin 4
  | 0, x => x | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
private lemma symmetryPerm_one_eq_kleinMap (m i : Fin 4) :
    symmetryPerm 1 m i = kleinMap m i := by
  apply (historyEquiv 1).symm.injective; funext k
  rw [symmetryPerm_apply, Equiv.symm_apply_apply, flipHistory_def]
  simp_rw [historyEquiv_symm_apply]
  fin_cases m <;> fin_cases i <;> fin_cases k <;> simp [kleinMap]
/-- Permutation matrix `J_N^{m+1}` (`m : Fin 4`) realizing the `\mathbb{Z}_2 × \mathbb{Z}_2`
action-relabelling symmetries on `Fin (2 ^ (2 * N))`. -/
def symmetryMatrixJ (N : ℕ) (m : Fin 4) : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ :=
  Matrix.of fun i j ↦ if j = symmetryPerm N m i then 1 else 0
/-- Entry formula for `symmetryMatrixJ`. -/
@[simp, grind =] theorem symmetryMatrixJ_apply (N : ℕ) (m : Fin 4) (i j : Fin (2 ^ (2 * N))) :
    symmetryMatrixJ N m i j = if j = symmetryPerm N m i then 1 else 0 := by rfl
private lemma symmetryMatrixJ_eq_permMatrix (N : ℕ) (m : Fin 4) :
    symmetryMatrixJ N m = permMatrix (symmetryPerm N m) := rfl
/-- `symmetryMatrixJ N 0` is the identity matrix `J_N^1 = I`. -/
@[simp] theorem symmetryMatrixJ_zero (N : ℕ) : symmetryMatrixJ N 0 = 1 := by
  rw [symmetryMatrixJ_eq_permMatrix, symmetryPerm_zero, permMatrix_refl]
/-- Every `symmetryMatrixJ N m` is symmetric. -/
@[simp] theorem symmetryMatrixJ_transpose (N : ℕ) (m : Fin 4) :
    (symmetryMatrixJ N m)ᵀ = symmetryMatrixJ N m := by
  rw [symmetryMatrixJ_eq_permMatrix, permMatrix_transpose, symmetryPerm_symm]
/-- Every `symmetryMatrixJ N m` is involutive (`J_N^{m+1} * J_N^{m+1} = I`). -/
@[simp] theorem symmetryMatrixJ_mul_self (N : ℕ) (m : Fin 4) :
    symmetryMatrixJ N m * symmetryMatrixJ N m = 1 := by
  conv_lhs => rhs; rw [← symmetryMatrixJ_transpose]
  exact permMatrix_mul_transpose _
/-- Klein four-group product `J_N^2 * J_N^3 = J_N^4`. -/
theorem symmetryMatrixJ_one_mul_two (N : ℕ) :
    symmetryMatrixJ N 1 * symmetryMatrixJ N 2 = symmetryMatrixJ N 3 := by
  simp only [symmetryMatrixJ_eq_permMatrix, permMatrix_mul]
  exact congrArg permMatrix (Equiv.ext fun i ↦ symmetryPerm_two_one_apply N i)
/-- Klein four-group product `J_N^3 * J_N^2 = J_N^4`. -/
theorem symmetryMatrixJ_two_mul_one (N : ℕ) :
    symmetryMatrixJ N 2 * symmetryMatrixJ N 1 = symmetryMatrixJ N 3 := by
  simp only [symmetryMatrixJ_eq_permMatrix, permMatrix_mul]
  exact congrArg permMatrix (Equiv.ext fun i ↦ symmetryPerm_one_two_apply N i)
/-- Explicit `4 × 4` formula for `J_1^1` (`m = 0`). -/
theorem symmetryMatrixJ_one_zero :
    symmetryMatrixJ 1 0 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmetryMatrixJ_apply]
/-- Explicit `4 × 4` formula for `J_1^2` (`m = 1`). -/
theorem symmetryMatrixJ_one_one :
    symmetryMatrixJ 1 1 = !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
  ext i j; rw [symmetryMatrixJ_apply, symmetryPerm_one_eq_kleinMap]
  fin_cases i <;> fin_cases j <;> simp [kleinMap]
/-- Explicit `4 × 4` formula for `J_1^3` (`m = 2`). -/
theorem symmetryMatrixJ_one_two :
    symmetryMatrixJ 1 2 = !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  ext i j; rw [symmetryMatrixJ_apply, symmetryPerm_one_eq_kleinMap]
  fin_cases i <;> fin_cases j <;> simp [kleinMap]
/-- Explicit `4 × 4` formula for `J_1^4` (`m = 3`). -/
theorem symmetryMatrixJ_one_three :
    symmetryMatrixJ 1 3 = !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] := by
  ext i j; rw [symmetryMatrixJ_apply, symmetryPerm_one_eq_kleinMap]
  fin_cases i <;> fin_cases j <;> simp [kleinMap]

/-! #### Recursive four-block Kronecker structure of `symmetryMatrixJ` -/

private lemma pow_two_mul_succ_four (N : ℕ) : 2 ^ (2 * (N + 1)) = 4 * 2 ^ (2 * N) := by
  change 2 ^ (2 * N + 2) = 4 * 2 ^ (2 * N); rw [pow_add]; ring
private lemma quarterBlock_lt (N : ℕ) (u : Fin 4) (r : Fin (2 ^ (2 * N))) :
    u.1 * 2 ^ (2 * N) + r.1 < 2 ^ (2 * (N + 1)) := by
  rw [pow_two_mul_succ_four]
  have := Nat.mul_le_mul_right (2 ^ (2 * N)) (show u.1 ≤ 3 by omega); have := r.2; omega
/-- State index in block `u : Fin 4` (`CC, CD, DC, DD`) at sub-index `r : Fin (2 ^ (2 * N))`
of the four-block decomposition of `Fin (2 ^ (2 * (N + 1)))`. -/
def quarterBlockIndex (N : ℕ) (u : Fin 4) (r : Fin (2 ^ (2 * N))) : Fin (2 ^ (2 * (N + 1))) :=
  ⟨u.1 * 2 ^ (2 * N) + r.1, quarterBlock_lt N u r⟩
/-- Underlying natural-number value of `quarterBlockIndex`. -/
@[simp, grind =] theorem val_quarterBlockIndex (N : ℕ) (u : Fin 4) (r : Fin (2 ^ (2 * N))) :
    (quarterBlockIndex N u r).1 = u.1 * 2 ^ (2 * N) + r.1 := by rfl
private lemma quarterBlockIndex_eq_iff (N : ℕ) (u v : Fin 4) (r c : Fin (2 ^ (2 * N))) :
    quarterBlockIndex N u r = quarterBlockIndex N v c ↔ u = v ∧ r = c := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hr⟩ ↦ by rw [hu, hr]⟩
  have hv := congrArg Fin.val h; simp only [val_quarterBlockIndex] at hv
  have hQ : 0 < 2 ^ (2 * N) := by positivity
  have hu_eq : u.1 = v.1 := by
    have hd := congrArg (· / 2 ^ (2 * N)) hv
    rwa [add_comm (u.1 * _), Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt r.2, zero_add,
      add_comm (v.1 * _), Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt c.2, zero_add] at hd
  exact ⟨Fin.ext hu_eq, Fin.ext (by rw [hu_eq] at hv; omega)⟩
private lemma historyEquiv_symm_quarterBlockIndex (N : ℕ) (u : Fin 4) (r : Fin (2 ^ (2 * N)))
    (k : Fin (2 * (N + 1))) :
    (historyEquiv (N + 1)).symm (quarterBlockIndex N u r) k =
      if hk0 : k.1 = 0 then (historyEquiv 1).symm u 0
      else if hk1 : k.1 = 1 then (historyEquiv 1).symm u 1
      else (historyEquiv N).symm r ⟨k.1 - 2, by omega⟩ := by
  have hQ : 0 < 2 ^ (2 * N) := by positivity
  rw [historyEquiv_symm_apply, val_quarterBlockIndex]; split_ifs with hk0 hk1
  · rw [hk0, historyEquiv_symm_apply]
    simp only [Fin.val_zero, show 2 * (N + 1) - 1 - 0 = 2 * N + 1 by omega,
      show 2 * 1 - 1 - 0 = 1 by omega, pow_one]
    rw [pow_succ, ← Nat.div_div_eq_div_mul, add_comm, Nat.add_mul_div_right _ _ hQ,
      Nat.div_eq_of_lt r.2, zero_add]
  · rw [hk1, historyEquiv_symm_apply]
    simp only [Fin.val_one, show 2 * (N + 1) - 1 - 1 = 2 * N by omega,
      show 2 * 1 - 1 - 1 = 0 by omega, pow_zero, Nat.div_one]
    rw [add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt r.2, zero_add]
  · rw [historyEquiv_symm_apply]
    let k' : Fin (2 * N) := ⟨k.1 - 2, by omega⟩; let d := 2 * N - 1 - k'.1
    have hexp : 2 * (N + 1) - 1 - k.1 = d := by dsimp [d, k']; omega
    have hexp' : 2 * N - 1 - (⟨k.1 - 2, by omega⟩ : Fin (2 * N)).1 = d := rfl
    rw [hexp, hexp']
    have hsplit : 2 ^ (2 * N) = 2 * 2 ^ k'.1 * 2 ^ d := by
      calc 2 ^ (2 * N) = 2 ^ (1 + k'.1 + d) := congrArg (2 ^ ·) (by dsimp [d, k']; omega)
        _ = 2 * 2 ^ k'.1 * 2 ^ d := by rw [pow_add, pow_add, pow_one]
    have hval : u.1 * 2 ^ (2 * N) + r.1 = r.1 + (2 * (u.1 * 2 ^ k'.1)) * 2 ^ d := by
      let rv := r.1; change u.1 * 2 ^ (2 * N) + rv = rv + (2 * (u.1 * 2 ^ k'.1)) * 2 ^ d
      rw [hsplit]; ring
    rw [congrArg (fun n ↦ Action.ofBit (n / 2 ^ d)) hval,
      Nat.add_mul_div_right _ _ (by positivity), Action.ofBit_add_two_mul]
/-- Action of `symmetryPerm (N + 1) m` on the four-block decomposition `quarterBlockIndex N u r`. -/
@[simp] theorem symmetryPerm_quarterBlockIndex (N : ℕ) (m u : Fin 4) (r : Fin (2 ^ (2 * N))) :
    symmetryPerm (N + 1) m (quarterBlockIndex N u r) =
      quarterBlockIndex N (symmetryPerm 1 m u) (symmetryPerm N m r) := by
  apply (historyEquiv (N + 1)).symm.injective; funext k
  rw [symmetryPerm_apply, Equiv.symm_apply_apply, flipHistory_def]
  simp_rw [historyEquiv_symm_quarterBlockIndex]
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceDIte, Nat.zero_mod, symmetryPerm_apply, Equiv.symm_apply_apply]
    fin_cases m <;> simp [flipHistory]
  · by_cases hk1 : k.1 = 1
    · simp only [hk1, ↓reduceDIte, Nat.one_mod, symmetryPerm_apply, Equiv.symm_apply_apply]
      fin_cases m <;> simp [flipHistory]
    · simp only [hk0, hk1, ↓reduceDIte, symmetryPerm_apply, Equiv.symm_apply_apply]
      have hpar : k.1 % 2 = (k.1 - 2) % 2 := by omega
      fin_cases m <;> simp [flipHistory, hpar]
/-- Recursive Kronecker block construction of `symmetryMatrixJ (N + 1) m`. -/
theorem symmetryMatrixJ_succ (N : ℕ) (m u v : Fin 4) (r c : Fin (2 ^ (2 * N))) :
    symmetryMatrixJ (N + 1) m (quarterBlockIndex N u r) (quarterBlockIndex N v c) =
      if v = symmetryPerm 1 m u then symmetryMatrixJ N m r c else 0 := by
  simp only [symmetryMatrixJ_apply, symmetryPerm_quarterBlockIndex, quarterBlockIndex_eq_iff]
  by_cases hv : v = symmetryPerm 1 m u <;> simp [hv]

/-! #### Admissibility of `symmetryMatrixJ` and classification of admissible orthogonal matrices -/

private lemma Action.sum_swap {M : Type*} [AddCommMonoid M] (g : Action → M) :
    (∑ a : Action, g a.swap) = ∑ a : Action, g a := by
  rw [Action.sum_univ, Action.sum_univ, Action.swap_C, Action.swap_D, add_comm]
private lemma historyEquiv_symm_shiftAppendOne {N : ℕ} (hN : 0 < N) (r : Fin (2 ^ (2 * N)))
    (a_p : Action) (k : Fin (2 * N)) :
    (historyEquiv N).symm (shiftAppendOne N r a_p) k =
      if hk : k.1 + 1 < 2 * N then (historyEquiv N).symm r ⟨k.1 + 1, hk⟩ else a_p := by
  rw [historyEquiv_symm_apply, val_shiftAppendOne hN]; split_ifs with hk
  · rw [historyEquiv_symm_apply]; let d := 2 * N - 1 - (k.1 + 1)
    rw [show 2 * N - 1 - k.1 = d + 1 by dsimp [d]; omega, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [show (2 * (r.1 % 2 ^ (2 * N - 1)) + a_p.toBit) / 2 = r.1 % 2 ^ (2 * N - 1) by
      rw [show 2 * (r.1 % 2 ^ (2 * N - 1)) + a_p.toBit =
          a_p.toBit + (r.1 % 2 ^ (2 * N - 1)) * 2 by ring,
        Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt a_p.toBit_lt_two, zero_add]]
    have hpow : 2 ^ (2 * N - 1) = 2 * 2 ^ k.1 * 2 ^ d := by
      calc 2 ^ (2 * N - 1) = 2 ^ (1 + k.1 + d) := congrArg (2 ^ ·) (by dsimp [d]; omega)
        _ = 2 * 2 ^ k.1 * 2 ^ d := by rw [pow_add, pow_add, pow_one]
    have hr_split : r.1 = r.1 % 2 ^ (2 * N - 1) +
        (2 * (2 ^ k.1 * (r.1 / 2 ^ (2 * N - 1)))) * 2 ^ d := by
      calc r.1 = 2 ^ (2 * N - 1) * (r.1 / 2 ^ (2 * N - 1)) + r.1 % 2 ^ (2 * N - 1) :=
            (Nat.div_add_mod r.1 (2 ^ (2 * N - 1))).symm
        _ = _ := by rw [hpow]; ring
    conv_rhs => rw [show 2 * N - 1 - (k.1 + 1) = d from rfl, hr_split,
      Nat.add_mul_div_right _ _ (by positivity), Action.ofBit_add_two_mul]
  · rw [show 2 * N - 1 - k.1 = 0 by omega, pow_zero, Nat.div_one, Action.ofBit_two_mul_add,
      Action.ofBit_toBit]
private lemma historyEquiv_symm_shiftAppendTwo {N : ℕ} (hN : 0 < N) (r : Fin (2 ^ (2 * N)))
    (a_p a_q : Action) (k : Fin (2 * N)) :
    (historyEquiv N).symm (shiftAppendTwo N r a_p a_q) k =
      if hk2 : k.1 + 2 < 2 * N then (historyEquiv N).symm r ⟨k.1 + 2, hk2⟩
      else if k.1 + 1 < 2 * N then a_p else a_q := by
  rw [← shiftAppendOne_shiftAppendOne hN, historyEquiv_symm_shiftAppendOne hN]
  by_cases hk1 : k.1 + 1 < 2 * N
  · simp only [hk1, ↓reduceDIte, historyEquiv_symm_shiftAppendOne hN]
    by_cases hk2 : k.1 + 2 < 2 * N <;> simp [hk2]
  · simp [hk1, show ¬ (k.1 + 2 < 2 * N) by omega]
private lemma shiftAppendTwo_symmetryPerm_one {N : ℕ} (hN : 0 < N) (r : Fin (2 ^ (2 * N)))
    (a_p a_q : Action) : shiftAppendTwo N (symmetryPerm N 1 r) a_p a_q.swap =
      symmetryPerm N 1 (shiftAppendTwo N r a_p a_q) := by
  apply (historyEquiv N).symm.injective; funext k
  conv_rhs => rw [symmetryPerm_apply, Equiv.symm_apply_apply]
  rw [historyEquiv_symm_shiftAppendTwo hN, flipHistory_def, historyEquiv_symm_shiftAppendTwo hN]
  by_cases hk2 : k.1 + 2 < 2 * N
  · simp only [hk2, ↓reduceDIte, symmetryPerm_apply, Equiv.symm_apply_apply, flipHistory_def]
    by_cases hpar : k.1 % 2 = 1 <;> simp [hpar]
  · by_cases hk1 : k.1 + 1 < 2 * N
    · simp [hk2, hk1, show k.1 % 2 = 0 by omega]
    · simp [hk2, hk1, show k.1 % 2 = 1 by omega]
private lemma shiftAppendOne_symmetryPerm_one {N : ℕ} (hN : 0 < N) (r : Fin (2 ^ (2 * N)))
    (a_p : Action) :
    shiftAppendOne N (symmetryPerm N 1 r) a_p = symmetryPerm N 2 (shiftAppendOne N r a_p) := by
  apply (historyEquiv N).symm.injective; funext k
  conv_rhs => rw [symmetryPerm_apply, Equiv.symm_apply_apply]
  rw [historyEquiv_symm_shiftAppendOne hN, flipHistory_def, historyEquiv_symm_shiftAppendOne hN]
  by_cases hk1 : k.1 + 1 < 2 * N
  · simp only [hk1, ↓reduceDIte, symmetryPerm_apply, Equiv.symm_apply_apply, flipHistory_def]
    by_cases hpar : k.1 % 2 = 0
    · simp [hpar, show (k.1 + 1) % 2 = 1 by omega]
    · simp [hpar, show ¬ ((k.1 + 1) % 2 = 1) by omega]
  · simp [hk1, show ¬ (k.1 % 2 = 0) by omega]
private lemma shiftAppendTwo_symmetryPerm_two {N : ℕ} (hN : 0 < N) (r : Fin (2 ^ (2 * N)))
    (a_p a_q : Action) : shiftAppendTwo N (symmetryPerm N 2 r) a_p.swap a_q =
      symmetryPerm N 2 (shiftAppendTwo N r a_p a_q) := by
  apply (historyEquiv N).symm.injective; funext k
  conv_rhs => rw [symmetryPerm_apply, Equiv.symm_apply_apply]
  rw [historyEquiv_symm_shiftAppendTwo hN, flipHistory_def, historyEquiv_symm_shiftAppendTwo hN]
  by_cases hk2 : k.1 + 2 < 2 * N
  · simp only [hk2, ↓reduceDIte, symmetryPerm_apply, Equiv.symm_apply_apply, flipHistory_def]
    by_cases hpar : k.1 % 2 = 0 <;> simp [hpar]
  · by_cases hk1 : k.1 + 1 < 2 * N
    · simp [hk2, hk1, show k.1 % 2 = 0 by omega]
    · simp [hk2, hk1, show ¬ (k.1 % 2 = 0) by omega]
private lemma shiftAppendOne_symmetryPerm_two {N : ℕ} (hN : 0 < N) (r : Fin (2 ^ (2 * N)))
    (a_p : Action) :
    shiftAppendOne N (symmetryPerm N 2 r) a_p.swap = symmetryPerm N 1 (shiftAppendOne N r a_p) := by
  apply (historyEquiv N).symm.injective; funext k
  conv_rhs => rw [symmetryPerm_apply, Equiv.symm_apply_apply]
  rw [historyEquiv_symm_shiftAppendOne hN, flipHistory_def, historyEquiv_symm_shiftAppendOne hN]
  by_cases hk1 : k.1 + 1 < 2 * N
  · simp only [hk1, ↓reduceDIte, symmetryPerm_apply, Equiv.symm_apply_apply, flipHistory_def]
    by_cases hpar : k.1 % 2 = 1
    · simp [hpar, show (k.1 + 1) % 2 = 0 by omega]
    · simp [hpar, show ¬ ((k.1 + 1) % 2 = 0) by omega]
  · simp [hk1, show k.1 % 2 = 1 by omega]
/-- Conjugating `transitionMatrix N p q` by `J_N^2` (`m = 1`, `0 < N`) exchanges cooperation and
defection for the following player `q`. -/
theorem symmetryMatrixJ_one_conj_transitionMatrix {N : ℕ} (hN : 0 < N)
    (p q : Fin (2 ^ (2 * N)) → ℝ) :
    symmetryMatrixJ N 1 * transitionMatrix N p q * (symmetryMatrixJ N 1)ᵀ =
      transitionMatrix N (fun r ↦ p (symmetryPerm N 1 r))
        (fun s ↦ 1 - q (symmetryPerm N 2 s)) := by
  ext r c; rw [symmetryMatrixJ_eq_permMatrix, permMatrix_conj_apply, transitionMatrix_apply,
    transitionMatrix_apply]
  refine Finset.sum_congr rfl fun a_p _ ↦ ?_; rw [← Action.sum_swap]
  refine Finset.sum_congr rfl fun a_q _ ↦ ?_
  simp only [shiftAppendTwo_symmetryPerm_one hN, (symmetryPerm N 1).injective.eq_iff,
    shiftAppendOne_symmetryPerm_one hN, ← Action.probFactor_one_sub]
/-- Conjugating `transitionMatrix N p q` by `J_N^3` (`m = 2`, `0 < N`) exchanges cooperation and
defection for the leading player `p`. -/
theorem symmetryMatrixJ_two_conj_transitionMatrix {N : ℕ} (hN : 0 < N)
    (p q : Fin (2 ^ (2 * N)) → ℝ) :
    symmetryMatrixJ N 2 * transitionMatrix N p q * (symmetryMatrixJ N 2)ᵀ =
      transitionMatrix N (fun r ↦ 1 - p (symmetryPerm N 2 r))
        (fun s ↦ q (symmetryPerm N 1 s)) := by
  ext r c; rw [symmetryMatrixJ_eq_permMatrix, permMatrix_conj_apply, transitionMatrix_apply,
    transitionMatrix_apply, ← Action.sum_swap]
  refine Finset.sum_congr rfl fun a_p _ ↦ Finset.sum_congr rfl fun a_q _ ↦ ?_
  simp only [shiftAppendTwo_symmetryPerm_two hN, (symmetryPerm N 2).injective.eq_iff,
    shiftAppendOne_symmetryPerm_two hN, ← Action.probFactor_one_sub]
/-- Conjugating `transitionMatrix N p q` by `J_N^4` (`m = 3`, `0 < N`) exchanges cooperation and
defection for both players simultaneously. -/
theorem symmetryMatrixJ_three_conj_transitionMatrix {N : ℕ} (hN : 0 < N)
    (p q : Fin (2 ^ (2 * N)) → ℝ) :
    symmetryMatrixJ N 3 * transitionMatrix N p q * (symmetryMatrixJ N 3)ᵀ =
      transitionMatrix N (fun r ↦ 1 - p r.rev) (fun s ↦ 1 - q s.rev) := by
  calc symmetryMatrixJ N 3 * transitionMatrix N p q * (symmetryMatrixJ N 3)ᵀ
      = symmetryMatrixJ N 2 * (symmetryMatrixJ N 1 * transitionMatrix N p q *
          (symmetryMatrixJ N 1)ᵀ) * (symmetryMatrixJ N 2)ᵀ := by
        rw [← symmetryMatrixJ_two_mul_one N, Matrix.transpose_mul]; simp [Matrix.mul_assoc]
    _ = transitionMatrix N (fun r ↦ 1 - p (symmetryPerm N 1 (symmetryPerm N 2 r)))
          (fun s ↦ 1 - q (symmetryPerm N 2 (symmetryPerm N 1 s))) := by
        rw [symmetryMatrixJ_one_conj_transitionMatrix hN,
          symmetryMatrixJ_two_conj_transitionMatrix hN]
    _ = transitionMatrix N (fun r ↦ 1 - p r.rev) (fun s ↦ 1 - q s.rev) := by
        simp_rw [symmetryPerm_one_two_apply, symmetryPerm_two_one_apply, symmetryPerm_three_apply]
/-- Explicit memory-`1` conjugation formula for `J_1^2 * M_1(p, q) * J_1^2`. -/
theorem symmetryMatrixJ_one_one_conj_transitionMatrix_one (p q : Fin 4 → ℝ) :
    symmetryMatrixJ 1 1 * transitionMatrix 1 p q * symmetryMatrixJ 1 1 =
      !![p 1 * (1 - q 2), p 1 * q 2, (1 - p 1) * (1 - q 3), (1 - p 1) * q 3;
         p 0 * (1 - q 0), p 0 * q 0, (1 - p 0) * (1 - q 1), (1 - p 0) * q 1;
         p 3 * (1 - q 2), p 3 * q 2, (1 - p 3) * (1 - q 3), (1 - p 3) * q 3;
         p 2 * (1 - q 0), p 2 * q 0, (1 - p 2) * (1 - q 1), (1 - p 2) * q 1] := by
  conv_lhs => rhs; rw [← symmetryMatrixJ_transpose 1 1]
  rw [symmetryMatrixJ_one_conj_transitionMatrix Nat.one_pos, transitionMatrix_one]
  ext r c; simp_rw [symmetryPerm_one_eq_kleinMap]; fin_cases r <;> fin_cases c <;> simp [kleinMap]
/-- Explicit memory-`1` conjugation formula for `J_1^3 * M_1(p, q) * J_1^3`. -/
theorem symmetryMatrixJ_one_two_conj_transitionMatrix_one (p q : Fin 4 → ℝ) :
    symmetryMatrixJ 1 2 * transitionMatrix 1 p q * symmetryMatrixJ 1 2 =
      !![(1 - p 2) * q 1, (1 - p 2) * (1 - q 1), p 2 * q 0, p 2 * (1 - q 0);
         (1 - p 3) * q 3, (1 - p 3) * (1 - q 3), p 3 * q 2, p 3 * (1 - q 2);
         (1 - p 0) * q 1, (1 - p 0) * (1 - q 1), p 0 * q 0, p 0 * (1 - q 0);
         (1 - p 1) * q 3, (1 - p 1) * (1 - q 3), p 1 * q 2, p 1 * (1 - q 2)] := by
  conv_lhs => rhs; rw [← symmetryMatrixJ_transpose 1 2]
  rw [symmetryMatrixJ_two_conj_transitionMatrix Nat.one_pos, transitionMatrix_one]
  ext r c; simp_rw [symmetryPerm_one_eq_kleinMap]; fin_cases r <;> fin_cases c <;> simp [kleinMap]
private lemma isStationaryProbVec_permMatrix {N : ℕ} (σ : Equiv.Perm (Fin (2 ^ (2 * N))))
    {p q p' q' : Fin (2 ^ (2 * N)) → ℝ}
    (hM : permMatrix σ * transitionMatrix N p q * (permMatrix σ)ᵀ = transitionMatrix N p' q')
    {ν : Fin (2 ^ (2 * N)) → ℝ} (hν : IsStationaryProbVec N p q ν) :
    IsStationaryProbVec N p' q' (permMatrix σ *ᵥ ν) := by
  rcases hν with ⟨hnn, hsum, hvec⟩
  refine ⟨fun i ↦ by simpa using hnn (σ i), ?_, hM ▸ vecMul_conj_of_orthogonal
    (permMatrix_mul_transpose σ) hvec⟩
  simp only [permMatrix_mulVec]; rwa [Equiv.sum_comp σ]
private lemma isValidStrategy_comp {N : ℕ} {p : Fin (2 ^ (2 * N)) → ℝ} (hp : IsValidStrategy N p)
    (g : Fin (2 ^ (2 * N)) → Fin (2 ^ (2 * N))) : IsValidStrategy N (fun i ↦ p (g i)) :=
  (isValidStrategy_iff N _).mpr fun i ↦ (isValidStrategy_iff N p).mp hp (g i)
private lemma isValidStrategy_one_sub_comp {N : ℕ} {p : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsValidStrategy N p) (g : Fin (2 ^ (2 * N)) → Fin (2 ^ (2 * N))) :
    IsValidStrategy N (fun i ↦ 1 - p (g i)) :=
  (isValidStrategy_iff N _).mpr fun i ↦ by
    rcases (isValidStrategy_iff N p).mp hp (g i) with ⟨h0, h1⟩; constructor <;> linarith
/-- Every symmetry matrix `symmetryMatrixJ N m` (`m : Fin 4`) is admissible for `0 < N`. -/
theorem isAdmissibleOrthogonal_symmetryMatrixJ {N : ℕ} (hN : 0 < N) (m : Fin 4) :
    IsAdmissibleOrthogonal N (symmetryMatrixJ N m) := by
  refine ⟨by rw [symmetryMatrixJ_transpose, symmetryMatrixJ_mul_self], fun p q hp hq ↦ ?_⟩
  fin_cases m
  · exact ⟨p, q, hp, hq, by simp [symmetryMatrixJ_zero],
      fun ν hν ↦ by simpa [symmetryMatrixJ_zero] using hν⟩
  · exact ⟨_, _, isValidStrategy_comp hp _, isValidStrategy_one_sub_comp hq _,
      symmetryMatrixJ_one_conj_transitionMatrix hN p q, fun ν hν ↦ isStationaryProbVec_permMatrix
        (symmetryPerm N 1) (symmetryMatrixJ_one_conj_transitionMatrix hN p q) hν⟩
  · exact ⟨_, _, isValidStrategy_one_sub_comp hp _, isValidStrategy_comp hq _,
      symmetryMatrixJ_two_conj_transitionMatrix hN p q, fun ν hν ↦ isStationaryProbVec_permMatrix
        (symmetryPerm N 2) (symmetryMatrixJ_two_conj_transitionMatrix hN p q) hν⟩
  · exact ⟨_, _, isValidStrategy_one_sub_comp hp _, isValidStrategy_one_sub_comp hq _,
      symmetryMatrixJ_three_conj_transitionMatrix hN p q, fun ν hν ↦ isStationaryProbVec_permMatrix
        (symmetryPerm N 3) (symmetryMatrixJ_three_conj_transitionMatrix hN p q) hν⟩
/-- All four matrices `J_1^1, J_1^2, J_1^3, J_1^4` are admissible for memory `N = 1`. -/
theorem isAdmissibleOrthogonal_symmetryMatrixJ_one (m : Fin 4) :
    IsAdmissibleOrthogonal 1 (symmetryMatrixJ 1 m) :=
  isAdmissibleOrthogonal_symmetryMatrixJ Nat.one_pos m

/-! #### De Bruijn support-graph rigidity and proof of the classification theorem -/

private def digitsToHistory (N : ℕ) (d : Fin N → Fin 4) : Fin (2 * N) → Action :=
  fun m ↦ if m.1 % 2 = 0 then Action.ofBit ((d ⟨m.1 / 2, by omega⟩).1 / 2)
    else Action.ofBit (d ⟨m.1 / 2, by omega⟩).1
private def historyToDigits (N : ℕ) (h : Fin (2 * N) → Action) : Fin N → Fin 4 :=
  fun k ↦ ⟨2 * (h ⟨2 * k.1, by omega⟩).toBit + (h ⟨2 * k.1 + 1, by omega⟩).toBit, by
    have := (h ⟨2 * k.1, by omega⟩).toBit_lt_two
    have := (h ⟨2 * k.1 + 1, by omega⟩).toBit_lt_two; omega⟩
private lemma historyToDigits_digitsToHistory (N : ℕ) (d : Fin N → Fin 4) :
    historyToDigits N (digitsToHistory N d) = d := by
  funext k; ext; simp only [historyToDigits, digitsToHistory, show (2 * k.1) % 2 = 0 by omega,
    show ¬ ((2 * k.1 + 1) % 2 = 0) by omega, ↓reduceIte, show (2 * k.1) / 2 = k.1 by omega,
    show (2 * k.1 + 1) / 2 = k.1 by omega, Fin.eta, Action.toBit_ofBit]
  have := (d k).2; omega
private lemma digitsToHistory_historyToDigits (N : ℕ) (h : Fin (2 * N) → Action) :
    digitsToHistory N (historyToDigits N h) = h := by
  funext m; simp only [digitsToHistory, historyToDigits]; let k : Fin N := ⟨m.1 / 2, by omega⟩
  have hb0 := (h ⟨2 * k.1, by omega⟩).toBit_lt_two
  have hb1 := (h ⟨2 * k.1 + 1, by omega⟩).toBit_lt_two
  by_cases hm : m.1 % 2 = 0
  · simp only [hm, ↓reduceIte]
    rw [show (2 * (h ⟨2 * k.1, by omega⟩).toBit + (h ⟨2 * k.1 + 1, by omega⟩).toBit) / 2 =
        (h ⟨2 * k.1, by omega⟩).toBit by omega, Action.ofBit_toBit]; congr 1; ext; dsimp [k]; omega
  · simp only [hm, ↓reduceIte, Action.ofBit_two_mul_add, Action.ofBit_toBit]
    congr 1; ext; dsimp [k]; omega
private def roundTupleEquiv (N : ℕ) : (Fin N → Fin 4) ≃ Fin (2 ^ (2 * N)) :=
  (Equiv.mk (digitsToHistory N) (historyToDigits N)
    (historyToDigits_digitsToHistory N) (digitsToHistory_historyToDigits N)).trans (historyEquiv N)
@[simp] private lemma historyEquiv_symm_roundTupleEquiv (N : ℕ) (d : Fin N → Fin 4) :
    (historyEquiv N).symm (roundTupleEquiv N d) = digitsToHistory N d :=
  Equiv.symm_apply_apply (historyEquiv N) (digitsToHistory N d)
private def shiftRound (N : ℕ) (d : Fin N → Fin 4) (u : Fin 4) : Fin N → Fin 4 :=
  fun k ↦ if hk : k.1 + 1 < N then d ⟨k.1 + 1, hk⟩ else u
private lemma shiftAppendTwo_roundTupleEquiv {N : ℕ} (hN : 0 < N) (d : Fin N → Fin 4)
    (a_p a_q : Action) : shiftAppendTwo N (roundTupleEquiv N d) a_p a_q =
      roundTupleEquiv N (shiftRound N d ⟨2 * a_p.toBit + a_q.toBit, by
        have := a_p.toBit_lt_two; have := a_q.toBit_lt_two; omega⟩) := by
  apply (historyEquiv N).symm.injective; funext m; rw [historyEquiv_symm_shiftAppendTwo hN]
  simp only [historyEquiv_symm_roundTupleEquiv]
  have hb0 := a_p.toBit_lt_two; have hb1 := a_q.toBit_lt_two
  by_cases hk2 : m.1 + 2 < 2 * N
  · have hmdiv : m.1 / 2 + 1 < N := by omega
    simp only [hk2, ↓reduceDIte, digitsToHistory, shiftRound, hmdiv,
      show (m.1 + 2) % 2 = m.1 % 2 by omega]
    by_cases hpar : m.1 % 2 = 0 <;> simp [hpar, show (m.1 + 2) / 2 = m.1 / 2 + 1 by omega]
  · have hmdiv : ¬ (m.1 / 2 + 1 < N) := by omega
    by_cases hk1 : m.1 + 1 < 2 * N
    · simp only [hk2, hk1, ↓reduceDIte, ↓reduceIte, digitsToHistory, shiftRound, hmdiv,
        show m.1 % 2 = 0 by omega]
      rw [show (2 * a_p.toBit + a_q.toBit) / 2 = a_p.toBit by omega, Action.ofBit_toBit]
    · simp only [hk2, hk1, ↓reduceDIte, ↓reduceIte, digitsToHistory, shiftRound, hmdiv,
        show ¬ (m.1 % 2 = 0) by omega, Action.ofBit_two_mul_add, Action.ofBit_toBit]
private lemma symmetryPerm_roundTupleEquiv (N : ℕ) (m : Fin 4) (d : Fin N → Fin 4) :
    symmetryPerm N m (roundTupleEquiv N d) =
      roundTupleEquiv N (fun k ↦ symmetryPerm 1 m (d k)) := by
  apply (historyEquiv N).symm.injective; funext idx
  rw [symmetryPerm_apply, Equiv.symm_apply_apply, historyEquiv_symm_roundTupleEquiv,
    historyEquiv_symm_roundTupleEquiv, flipHistory_def, digitsToHistory, digitsToHistory]
  simp_rw [symmetryPerm_one_eq_kleinMap]
  by_cases hpar : idx.1 % 2 = 0
  · simp only [hpar, ↓reduceIte]; generalize d ⟨idx.1 / 2, _⟩ = u
    fin_cases m <;> fin_cases u <;> simp [kleinMap]
  · have hpar1 : idx.1 % 2 = 1 := by omega
    simp only [hpar1, ↓reduceIte, show ¬ (1 = 0) by decide]; generalize d ⟨idx.1 / 2, _⟩ = u
    fin_cases m <;> fin_cases u <;> simp [kleinMap]
private lemma shiftAppendTwo_pair_injective {N : ℕ} (hN : 0 < N) (r : Fin (2 ^ (2 * N))) :
    Function.Injective (fun p : Action × Action ↦ shiftAppendTwo N r p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; dsimp only at h; have hv := congrArg Fin.val h
  rw [val_shiftAppendTwo hN, val_shiftAppendTwo hN] at hv
  have := a₁.toBit_lt_two; have := b₁.toBit_lt_two; have := a₂.toBit_lt_two; have := b₂.toBit_lt_two
  exact Prod.ext (Action.toBit_injective (by omega : a₁.toBit = a₂.toBit))
    (Action.toBit_injective (by omega : b₁.toBit = b₂.toBit))
private lemma probFactor_half (a : Action) : Action.probFactor (1 / 2 : ℝ) a = 1 / 2 := by
  rcases a with _ | _ <;> simp; norm_num
@[simp] private lemma probFactor_inv_two (a : Action) : Action.probFactor (2⁻¹ : ℝ) a = 2⁻¹ := by
  rcases a with _ | _ <;> simp; norm_num
private lemma perm_preserves_shiftAppendTwo_support {N : ℕ} (hN : 0 < N)
    {σ : Equiv.Perm (Fin (2 ^ (2 * N)))} (hAdm : IsAdmissibleOrthogonal N (permMatrix σ))
    (r c : Fin (2 ^ (2 * N))) : (∃ a_p a_q, shiftAppendTwo N r a_p a_q = c) ↔
      (∃ a_p a_q, shiftAppendTwo N (σ r) a_p a_q = σ c) := by
  let p₀ : Fin (2 ^ (2 * N)) → ℝ := fun _ ↦ 1 / 2
  have hp₀ : IsValidStrategy N p₀ := (isValidStrategy_iff N p₀).mpr fun _ ↦ by norm_num [p₀]
  obtain ⟨p', q', _, _, hM, _⟩ := hAdm.2 p₀ p₀ hp₀ hp₀
  have hsupp : ∀ (p q : Fin (2 ^ (2 * N)) → ℝ) x y, transitionMatrix N p q x y ≠ 0 →
      ∃ a_p a_q, shiftAppendTwo N x a_p a_q = y := fun p q x y hnz ↦ by
    rw [transitionMatrix_apply] at hnz; by_contra! hall
    exact hnz (Finset.sum_eq_zero fun a_p _ ↦ Finset.sum_eq_zero fun a_q _ ↦ by
      simp [hall a_p a_q])
  have hp₀_nz : ∀ x a_p a_q, transitionMatrix N p₀ p₀ x (shiftAppendTwo N x a_p a_q) ≠ 0 :=
    fun x a_p a_q ↦ by
      rw [transitionMatrix_apply]
      have huniq : ∀ b_p b_q, shiftAppendTwo N x b_p b_q = shiftAppendTwo N x a_p a_q ↔
          b_p = a_p ∧ b_q = a_q := fun b_p b_q ↦
        ⟨fun h ↦ Prod.mk.inj (shiftAppendTwo_pair_injective hN x h),
         fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
      simp_rw [huniq, ite_and, p₀, probFactor_half]; simp
  let S : Fin (2 ^ (2 * N)) → Finset (Fin (2 ^ (2 * N))) :=
    fun x ↦ Finset.univ.image (fun p : Action × Action ↦ shiftAppendTwo N x p.1 p.2)
  have hcardS : ∀ x, (S x).card = 4 := fun x ↦ by
    rw [Finset.card_image_of_injective _ (shiftAppendTwo_pair_injective hN x), Finset.card_univ,
      Fintype.card_prod, Action.card]
  let T : Finset (Fin (2 ^ (2 * N))) := (S (σ r)).image σ.symm
  have hT_sub : T ⊆ S r := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨⟨a_p, a_q⟩, _, rfl⟩
    have hEq := congr_fun (congr_fun hM r) (σ.symm (shiftAppendTwo N (σ r) a_p a_q))
    rw [permMatrix_conj_apply, Equiv.apply_symm_apply] at hEq
    rcases hsupp p' q' r _ (hEq ▸ hp₀_nz (σ r) a_p a_q) with ⟨b_p, b_q, hb⟩
    exact Finset.mem_image.mpr ⟨(b_p, b_q), Finset.mem_univ _, hb⟩
  have hTS : T = S r := Finset.eq_of_subset_of_card_le hT_sub
    (by rw [Finset.card_image_of_injective _ σ.symm.injective, hcardS, hcardS])
  have hmemS : ∀ x y, y ∈ S x ↔ ∃ a_p a_q, shiftAppendTwo N x a_p a_q = y := fun x y ↦ by
    simp [S, Prod.exists]
  rw [← hmemS r c, ← hmemS (σ r) (σ c), ← hTS]
  refine ⟨fun hc ↦ ?_, fun hσc ↦ Finset.mem_image.mpr ⟨σ c, hσc, σ.symm_apply_apply c⟩⟩
  rcases Finset.mem_image.mp hc with ⟨z, hz, heq⟩; rwa [← σ.symm_apply_eq.mp heq]
private def iterShiftRound (N : ℕ) : ℕ → (Fin N → Fin 4) → (Fin N → Fin 4)
  | 0, d => d | t + 1, d => iterShiftRound N t (shiftRound N d 0)
private lemma iterShiftRound_apply {N : ℕ} : ∀ (t : ℕ) (d : Fin N → Fin 4) (idx : Fin N),
    iterShiftRound N t d idx = if h : idx.1 + t < N then d ⟨idx.1 + t, h⟩ else 0
  | 0, d, idx => by simp [iterShiftRound]
  | t + 1, d, idx => by
    rw [iterShiftRound, iterShiftRound_apply t (shiftRound N d 0) idx]
    by_cases h1 : idx.1 + t < N
    · simp only [h1, ↓reduceDIte, shiftRound]; by_cases h2 : idx.1 + t + 1 < N
      · simp only [h2, show idx.1 + (t + 1) < N by omega, ↓reduceDIte]; rfl
      · simp [h2, show ¬ (idx.1 + (t + 1) < N) by omega]
    · simp [h1, show ¬ (idx.1 + (t + 1) < N) by omega]
private lemma perm_roundwise_of_shiftRound {N : ℕ} (hN : 0 < N) (τ : Equiv.Perm (Fin N → Fin 4))
    (hedge : ∀ (d : Fin N → Fin 4) (u : Fin 4) (j : ℕ) (hj : j + 1 < N),
      τ (shiftRound N d u) ⟨j, by omega⟩ = τ d ⟨j + 1, hj⟩) :
    ∃ β : Equiv.Perm (Fin 4), ∀ (d : Fin N → Fin 4) (k : Fin N), τ d k = β (d k) := by
  let single0 : Fin 4 → Fin N → Fin 4 := fun a idx ↦ if idx.1 = 0 then a else 0
  let βfn : Fin 4 → Fin 4 := fun a ↦ τ (single0 a) ⟨0, hN⟩
  have hiter : ∀ (t : ℕ) (ht : t < N) (d : Fin N → Fin 4),
      τ d ⟨t, ht⟩ = τ (iterShiftRound N t d) ⟨0, hN⟩ := fun t ↦ by
    induction t with
    | zero => intro _ _; rfl
    | succ t ih => intro ht d; rw [← hedge d 0 t ht, ih (by omega) (shiftRound N d 0)]; rfl
  have hlast : ∀ d : Fin N → Fin 4, τ d ⟨N - 1, by omega⟩ = βfn (d ⟨N - 1, by omega⟩) := fun d ↦ by
    rw [hiter (N - 1) (by omega) d]
    have heq : iterShiftRound N (N - 1) d = single0 (d ⟨N - 1, by omega⟩) := by
      funext idx; rw [iterShiftRound_apply]; by_cases h0 : idx.1 = 0
      · simp only [single0, h0, zero_add, show N - 1 < N by omega, ↓reduceDIte, ↓reduceIte]
      · simp [single0, h0, show ¬ (idx.1 + (N - 1) < N) by omega]
    rw [heq]
  let shiftRight0 : (Fin N → Fin 4) → (Fin N → Fin 4) :=
    fun d idx ↦ if idx.1 = 0 then 0 else d ⟨idx.1 - 1, by omega⟩
  have hstep_right : ∀ (d : Fin N → Fin 4) (j : ℕ) (hj : j + 1 < N),
      τ d ⟨j, by omega⟩ = τ (shiftRight0 d) ⟨j + 1, hj⟩ := fun d j hj ↦ by
    have hlr : shiftRound N (shiftRight0 d) (d ⟨N - 1, by omega⟩) = d := by
      funext idx; simp only [shiftRound, shiftRight0]; by_cases hk : idx.1 + 1 < N
      · simp [hk]
      · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp; omega
    conv_lhs => rw [← hlr]
    exact hedge (shiftRight0 d) (d ⟨N - 1, by omega⟩) j hj
  have hall : ∀ (r : ℕ) (k : Fin N), N - 1 - k.1 = r → ∀ d, τ d k = βfn (d k) := fun r ↦ by
    induction r with
    | zero => intro k _ d; rw [show k = ⟨N - 1, by omega⟩ by ext; dsimp; omega]; exact hlast d
    | succ r ih =>
      intro k hk d; have hk1 : k.1 + 1 < N := by omega
      rw [show k = ⟨k.1, k.2⟩ from rfl, hstep_right d k.1 hk1,
        ih ⟨k.1 + 1, hk1⟩ (by dsimp; omega) (shiftRight0 d)]; simp [shiftRight0]
  have hcoord : ∀ (d : Fin N → Fin 4) (k : Fin N), τ d k = βfn (d k) :=
    fun d k ↦ hall (N - 1 - k.1) k rfl d
  have hsurj : Function.Surjective βfn := fun b ↦ by
    obtain ⟨d, hd⟩ := τ.surjective (fun _ ↦ b)
    exact ⟨d ⟨0, hN⟩, by rw [← hcoord d ⟨0, hN⟩, hd]⟩
  exact ⟨Equiv.ofBijective βfn (Finite.surjective_iff_bijective.mp hsurj), hcoord⟩
private lemma eq_kleinMap_of_div_mod (β : Equiv.Perm (Fin 4))
    (hd01 : (β 0).1 / 2 = (β 1).1 / 2) (hd23 : (β 2).1 / 2 = (β 3).1 / 2)
    (hm02 : (β 0).1 % 2 = (β 2).1 % 2) (hm13 : (β 1).1 % 2 = (β 3).1 % 2)
    (u : Fin 4) : β u = symmetryPerm 1 (β 0) u := by
  rw [symmetryPerm_one_eq_kleinMap]
  have hne01 : (β 0).1 ≠ (β 1).1 := fun h ↦ by have := β.injective (Fin.ext h); revert this; decide
  have hne02 : (β 0).1 ≠ (β 2).1 := fun h ↦ by have := β.injective (Fin.ext h); revert this; decide
  have hne23 : (β 2).1 ≠ (β 3).1 := fun h ↦ by have := β.injective (Fin.ext h); revert this; decide
  have h0lt := (β 0).2; have h1lt := (β 1).2; have h2lt := (β 2).2; have h3lt := (β 3).2
  generalize hm : β 0 = m; have hmv : (β 0).1 = m.1 := congrArg Fin.val hm
  fin_cases m <;> fin_cases u <;> ext <;> simp only [kleinMap] <;> dsimp at hmv ⊢ <;> omega
/-- Classification of admissible orthogonal matrices for the memory-`N` alternating Prisoner's
Dilemma (`0 < N`): `O` is admissible iff `O` is one of `J_N^1, J_N^2, J_N^3, J_N^4`. -/
theorem isAdmissibleOrthogonal_iff {N : ℕ} (hN : 0 < N)
    (O : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) :
    IsAdmissibleOrthogonal N O ↔ ∃ m : Fin 4, O = symmetryMatrixJ N m := by
  refine ⟨fun hAdm ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ isAdmissibleOrthogonal_symmetryMatrixJ hN m⟩
  obtain ⟨σ, hOσ⟩ := isPermutationMatrix_of_isAdmissibleOrthogonal hN hAdm
  have hOperm : O = permMatrix σ := hOσ; rw [hOperm] at hAdm
  let τ : Equiv.Perm (Fin N → Fin 4) := (roundTupleEquiv N).trans (σ.trans (roundTupleEquiv N).symm)
  have hedge : ∀ (d : Fin N → Fin 4) (u : Fin 4) (j : ℕ) (hj : j + 1 < N),
      τ (shiftRound N d u) ⟨j, by omega⟩ = τ d ⟨j + 1, hj⟩ := by
    intro d u j hj; let a_p := Action.ofBit (u.1 / 2); let a_q := Action.ofBit u.1
    have hu_eq : (⟨2 * a_p.toBit + a_q.toBit, by
        have := a_p.toBit_lt_two; have := a_q.toBit_lt_two; omega⟩ : Fin 4) = u := by
      ext; simp only [a_p, a_q, Action.toBit_ofBit]; have := u.2; omega
    obtain ⟨b_p, b_q, hb⟩ := (perm_preserves_shiftAppendTwo_support hN hAdm
      (roundTupleEquiv N d) (roundTupleEquiv N (shiftRound N d u))).mp
      ⟨a_p, a_q, by rw [shiftAppendTwo_roundTupleEquiv hN, hu_eq]⟩
    have hτd : σ (roundTupleEquiv N d) = roundTupleEquiv N (τ d) := by simp [τ]
    rw [hτd, shiftAppendTwo_roundTupleEquiv hN] at hb
    simpa [τ, shiftRound, hj] using
      congr_fun (congrArg (roundTupleEquiv N).symm hb.symm) ⟨j, by omega⟩
  obtain ⟨β, hβ⟩ := perm_roundwise_of_shiftRound hN τ hedge
  have hσ_round : ∀ d : Fin N → Fin 4,
      σ (roundTupleEquiv N d) = roundTupleEquiv N (fun k ↦ β (d k)) := fun d ↦
    (roundTupleEquiv N).symm.injective (by rw [Equiv.symm_apply_apply]; funext k; exact hβ d k)
  let rState : Fin 4 → Fin (2 ^ (2 * N)) :=
    fun u ↦ roundTupleEquiv N (fun k ↦ if k.1 = 0 then u else 0)
  let cState : Fin 4 → Fin (2 ^ (2 * N)) :=
    fun w ↦ roundTupleEquiv N (fun k ↦ if k.1 + 1 = N then w else 0)
  have hr_inj : Function.Injective rState := fun u₁ u₂ h ↦ by
    simpa using congr_fun ((roundTupleEquiv N).injective h) ⟨0, hN⟩
  have hshift_r : ∀ (u : Fin 4) (a_p a_q : Action), shiftAppendTwo N (rState u) a_p a_q =
      cState ⟨2 * a_p.toBit + a_q.toBit, by
        have := a_p.toBit_lt_two; have := a_q.toBit_lt_two; omega⟩ := fun u a_p a_q ↦ by
    rw [shiftAppendTwo_roundTupleEquiv hN]; congr 1; funext k; simp only [shiftRound]
    by_cases hk : k.1 + 1 < N
    · simp [hk, show ¬ (k.1 + 1 = N) by omega]
    · simp [show k.1 + 1 = N by omega]
  have hshift1_pair : ∀ (u₁ u₂ : Fin 4), u₁.1 % 2 = u₂.1 % 2 → ∀ a_p : Action,
      shiftAppendOne N (rState u₁) a_p = shiftAppendOne N (rState u₂) a_p := by
    intro u₁ u₂ hmod a_p; apply (historyEquiv N).symm.injective; funext idx
    rw [historyEquiv_symm_shiftAppendOne hN, historyEquiv_symm_shiftAppendOne hN]
    by_cases hidx : idx.1 + 1 < 2 * N
    · simp only [hidx, ↓reduceDIte, rState, historyEquiv_symm_roundTupleEquiv, digitsToHistory]
      by_cases h0 : (idx.1 + 1) / 2 = 0
      · simp only [show ¬ ((idx.1 + 1) % 2 = 0) by omega, h0, ↓reduceIte]
        exact Action.toBit_injective (by rw [Action.toBit_ofBit, Action.toBit_ofBit, hmod])
      · simp [h0]
    · simp [hidx]
  have hM'_cross : ∀ (p' q' : Fin (2 ^ (2 * N)) → ℝ) (u₁ u₂ : Fin 4), u₁.1 % 2 = u₂.1 % 2 →
      (transitionMatrix N p' q' (rState u₁) (cState 0) *
          transitionMatrix N p' q' (rState u₂) (cState 1) =
        transitionMatrix N p' q' (rState u₁) (cState 1) *
          transitionMatrix N p' q' (rState u₂) (cState 0)) ∧
      (transitionMatrix N p' q' (rState u₁) (cState 2) *
          transitionMatrix N p' q' (rState u₂) (cState 3) =
        transitionMatrix N p' q' (rState u₁) (cState 3) *
          transitionMatrix N p' q' (rState u₂) (cState 2)) := by
    intro p' q' u₁ u₂ hu
    have hc_inj : ∀ u a_p a_q (w : Fin 4),
        shiftAppendTwo N (rState u) a_p a_q = cState w ↔ 2 * a_p.toBit + a_q.toBit = w.1 := by
      intro u a_p a_q w; rw [hshift_r]
      refine ⟨fun h ↦ ?_, fun h ↦ by congr 1; exact Fin.ext h⟩
      simpa [show N - 1 + 1 = N by omega] using
        congrArg Fin.val (congr_fun ((roundTupleEquiv N).injective h) ⟨N - 1, by omega⟩)
    have hent : ∀ u, transitionMatrix N p' q' (rState u) (cState 0) =
          p' (rState u) * q' (shiftAppendOne N (rState u) .C) ∧
        transitionMatrix N p' q' (rState u) (cState 1) =
          p' (rState u) * (1 - q' (shiftAppendOne N (rState u) .C)) ∧
        transitionMatrix N p' q' (rState u) (cState 2) =
          (1 - p' (rState u)) * q' (shiftAppendOne N (rState u) .D) ∧
        transitionMatrix N p' q' (rState u) (cState 3) =
          (1 - p' (rState u)) * (1 - q' (shiftAppendOne N (rState u) .D)) := fun u ↦ by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · rw [transitionMatrix_apply, Action.sum_univ]; simp [Action.sum_univ, hc_inj]
    rcases hent u₁ with ⟨e10, e11, e12, e13⟩; rcases hent u₂ with ⟨e20, e21, e22, e23⟩
    exact ⟨by rw [e10, e21, e11, e20, hshift1_pair u₁ u₂ hu .C]; ring,
      by rw [e12, e23, e13, e22, hshift1_pair u₁ u₂ hu .D]; ring⟩
  have hM_σ_entry : ∀ (p q : Fin (2 ^ (2 * N)) → ℝ) (u w : Fin 4),
      transitionMatrix N p q (σ (rState u)) (σ (cState w)) =
        Action.probFactor (p (σ (rState u))) (Action.ofBit ((β w).1 / 2)) *
          Action.probFactor (q (shiftAppendOne N (σ (rState u)) (Action.ofBit ((β w).1 / 2))))
            (Action.ofBit (β w).1) := by
    intro p q u w
    have hiff : ∀ a_p a_q : Action, shiftAppendTwo N (σ (rState u)) a_p a_q = σ (cState w) ↔
        a_p = Action.ofBit ((β w).1 / 2) ∧ a_q = Action.ofBit (β w).1 := by
      intro a_p a_q; rw [hσ_round, hσ_round, shiftAppendTwo_roundTupleEquiv hN,
        (roundTupleEquiv N).injective.eq_iff]
      refine ⟨fun h ↦ ?_, ?_⟩
      · have hlast := congrArg Fin.val (congr_fun h ⟨N - 1, by omega⟩)
        have hNeq : N - 1 + 1 = N := by omega
        simp only [shiftRound, hNeq, lt_irrefl, ↓reduceDIte, ↓reduceIte] at hlast
        have := a_p.toBit_lt_two; have := a_q.toBit_lt_two; have := (β w).2
        exact ⟨Action.toBit_injective ((by omega : a_p.toBit = (β w).1 / 2 % 2).trans
            (Action.toBit_ofBit _).symm),
          Action.toBit_injective ((by omega : a_q.toBit = (β w).1 % 2).trans
            (Action.toBit_ofBit _).symm)⟩
      · rintro ⟨rfl, rfl⟩; funext k; by_cases hk : k.1 + 1 < N
        · have hkN : ¬ (k.1 + 1 = N) := by omega
          have hk0 : ¬ (k.1 + 1 = 0) := by omega
          simp only [shiftRound, hk, hkN, hk0, ↓reduceDIte, ↓reduceIte]
        · have hkN : k.1 + 1 = N := by omega
          simp only [shiftRound, hkN, lt_irrefl, ↓reduceDIte, ↓reduceIte]
          ext; simp only [Action.toBit_ofBit]; have := (β w).2; omega
    rw [transitionMatrix_apply]; simp_rw [hiff, ite_and]; simp
  have hdiv_pair : (β 0).1 / 2 = (β 1).1 / 2 ∧ (β 2).1 / 2 = (β 3).1 / 2 := by
    let p₁ : Fin (2 ^ (2 * N)) → ℝ := fun s ↦ if s = σ (rState 0) then 1 / 3 else 1 / 2
    let q₁ : Fin (2 ^ (2 * N)) → ℝ := fun _ ↦ 1 / 2
    have hp₁ : IsValidStrategy N p₁ := (isValidStrategy_iff N p₁).mpr fun s ↦ by
      dsimp [p₁]; split_ifs <;> norm_num
    have hq₁ : IsValidStrategy N q₁ := (isValidStrategy_iff N q₁).mpr fun _ ↦ by norm_num [q₁]
    obtain ⟨p₁', q₁', _, _, hM₁, _⟩ := hAdm.2 p₁ q₁ hp₁ hq₁
    have hent := fun r c ↦
      (congr_fun (congr_fun hM₁ r) c).symm.trans (permMatrix_conj_apply σ _ r c)
    rcases hM'_cross p₁' q₁' 0 2 rfl with ⟨hcross01, hcross23⟩
    have hne20 : σ (rState 2) ≠ σ (rState 0) := fun h ↦ by
      have := hr_inj (σ.injective h); revert this; decide
    have hr2_val : ∀ w : Fin 4, transitionMatrix N p₁' q₁' (rState 2) (cState w) = 1 / 4 :=
      fun w ↦ by rw [hent, hM_σ_entry]; simp [p₁, q₁, hne20]; norm_num
    have hr0_val : ∀ w : Fin 4, transitionMatrix N p₁' q₁' (rState 0) (cState w) =
        Action.probFactor (1 / 3 : ℝ) (Action.ofBit ((β w).1 / 2)) * (1 / 2) :=
      fun w ↦ by rw [hent, hM_σ_entry]; simp [p₁, q₁]
    rw [hr2_val 1, hr2_val 0, hr0_val 0, hr0_val 1] at hcross01
    rw [hr2_val 3, hr2_val 2, hr0_val 2, hr0_val 3] at hcross23
    have hbit_eq : ∀ a b : Action, Action.probFactor (1 / 3 : ℝ) a * (1 / 2) * (1 / 4) =
        Action.probFactor (1 / 3 : ℝ) b * (1 / 2) * (1 / 4) → a = b := by
      rintro (_ | _) (_ | _) h <;> simp at h <;> norm_num at h <;> rfl
    have h01 := congrArg Action.toBit (hbit_eq _ _ hcross01)
    have h23 := congrArg Action.toBit (hbit_eq _ _ hcross23)
    rw [Action.toBit_ofBit, Action.toBit_ofBit] at h01 h23
    have := (β 0).2; have := (β 1).2; have := (β 2).2; have := (β 3).2; exact ⟨by omega, by omega⟩
  have hmod_pair : (β 0).1 % 2 = (β 2).1 % 2 ∧ (β 1).1 % 2 = (β 3).1 % 2 := by
    let p₂ : Fin (2 ^ (2 * N)) → ℝ := fun _ ↦ 1 / 2
    let q₂ : Fin (2 ^ (2 * N)) → ℝ :=
      fun s ↦ if (historyEquiv N).symm s ⟨0, by omega⟩ = .C then 1 / 3 else 2 / 3
    have hp₂ : IsValidStrategy N p₂ := (isValidStrategy_iff N p₂).mpr fun _ ↦ by norm_num [p₂]
    have hq₂ : IsValidStrategy N q₂ := (isValidStrategy_iff N q₂).mpr fun s ↦ by
      dsimp [q₂]; split_ifs <;> norm_num
    obtain ⟨p₂', q₂', _, _, hM₂, _⟩ := hAdm.2 p₂ q₂ hp₂ hq₂
    have hent := fun r c ↦
      (congr_fun (congr_fun hM₂ r) c).symm.trans (permMatrix_conj_apply σ _ r c)
    have hq₂_eval : ∀ (u : Fin 4) (a_p : Action),
        q₂ (shiftAppendOne N (σ (rState u)) a_p) = if (β u).1 % 2 = 0 then 1 / 3 else 2 / 3 := by
      intro u a_p; dsimp only [q₂]; rw [historyEquiv_symm_shiftAppendOne hN]
      have hlt1 : (0 : ℕ) + 1 < 2 * N := by omega
      simp only [hlt1, ↓reduceDIte, rState, hσ_round, historyEquiv_symm_roundTupleEquiv,
        digitsToHistory, show ¬ ((0 + 1) % 2 = 0) by decide,
        show (0 + 1) / 2 = 0 by decide, ↓reduceIte]
      have hiffC : Action.ofBit (β u).1 = .C ↔ (β u).1 % 2 = 0 := by
        rw [← Action.toBit_injective.eq_iff, Action.toBit_ofBit, Action.toBit_C]
      simp [hiffC]
    have hent_val : ∀ u w : Fin 4, transitionMatrix N p₂' q₂' (rState u) (cState w) =
        (1 / 2) * Action.probFactor
          (if (β u).1 % 2 = 0 then (1 / 3 : ℝ) else 2 / 3) (Action.ofBit (β w).1) :=
      fun u w ↦ by rw [hent, hM_σ_entry, hq₂_eval]; simp [p₂]
    have hswap01 : Action.ofBit (β 1).1 = (Action.ofBit (β 0).1).swap := by
      apply Action.toBit_injective; rw [Action.toBit_ofBit, Action.toBit_swap, Action.toBit_ofBit]
      have hne01 : (β 0).1 ≠ (β 1).1 := fun h ↦ by
        have := β.injective (Fin.ext h); revert this; decide
      have := (β 0).2; have := (β 1).2; have := hdiv_pair.1; omega
    have hpair_mod : ∀ u₁ u₂ : Fin 4, u₁.1 % 2 = u₂.1 % 2 →
        (β u₁).1 % 2 = (β u₂).1 % 2 := fun u₁ u₂ hu ↦ by
      have hcross := (hM'_cross p₂' q₂' u₁ u₂ hu).1
      rw [hent_val u₁ 0, hent_val u₂ 1, hent_val u₁ 1, hent_val u₂ 0, hswap01] at hcross
      set x₁ : ℝ := if (β u₁).1 % 2 = 0 then 1 / 3 else 2 / 3
      set x₂ : ℝ := if (β u₂).1 % 2 = 0 then 1 / 3 else 2 / 3
      have hx_eq : x₁ = x₂ := by
        rcases hbit : Action.ofBit (β 0).1 with _ | _ <;> simp only [hbit, Action.swap_C,
          Action.swap_D, Action.probFactor_C, Action.probFactor_D] at hcross <;> linarith
      dsimp [x₁, x₂] at hx_eq
      rcases Nat.mod_two_eq_zero_or_one (β u₁).1 with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one (β u₂).1 with h2 | h2 <;> simp_all <;> norm_num at hx_eq
    exact ⟨hpair_mod 0 2 rfl, hpair_mod 1 3 rfl⟩
  refine ⟨β 0, ?_⟩; rw [hOperm, symmetryMatrixJ_eq_permMatrix]
  refine congrArg permMatrix (Equiv.ext fun x ↦ ?_)
  obtain ⟨d, rfl⟩ := (roundTupleEquiv N).surjective x; rw [hσ_round, symmetryPerm_roundTupleEquiv]
  exact congrArg (roundTupleEquiv N)
    (funext fun k ↦ eq_kleinMap_of_div_mod β hdiv_pair.1 hdiv_pair.2 hmod_pair.1 hmod_pair.2 (d k))

/-! ### Symmetries of the adaptive dynamics -/

/-- Order-reversing permutation matrix (`J_N^4`, also denoted `J_N^8` in Section 2.5 by carryover
from simultaneous games) with `1` on the anti-diagonal `j = i.rev` and `0` elsewhere. -/
def reversalMatrix (N : ℕ) : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ :=
  Matrix.of fun i j ↦ if j = i.rev then 1 else 0
/-- Entry formula for `reversalMatrix`. -/
@[simp, grind =] theorem reversalMatrix_apply (N : ℕ) (i j : Fin (2 ^ (2 * N))) :
    reversalMatrix N i j = if j = i.rev then 1 else 0 := by rfl
/-- `reversalMatrix N` coincides with `symmetryMatrixJ N 3` (`J_N^4`). -/
theorem reversalMatrix_eq_symmetryMatrixJ_three (N : ℕ) :
    reversalMatrix N = symmetryMatrixJ N 3 := by
  ext i j; simp [reversalMatrix_apply, symmetryMatrixJ_apply]
/-- `reversalMatrix N` is symmetric. -/
@[simp] theorem reversalMatrix_transpose (N : ℕ) : (reversalMatrix N)ᵀ = reversalMatrix N := by
  rw [reversalMatrix_eq_symmetryMatrixJ_three, symmetryMatrixJ_transpose]
/-- `reversalMatrix N` is involutive (`reversalMatrix N * reversalMatrix N = 1`). -/
@[simp] theorem reversalMatrix_mul_self (N : ℕ) : reversalMatrix N * reversalMatrix N = 1 := by
  rw [reversalMatrix_eq_symmetryMatrixJ_three, symmetryMatrixJ_mul_self]
/-- Multiplying a vector by `reversalMatrix N` reverses its coordinates (`i ↦ v i.rev`). -/
@[simp] theorem reversalMatrix_mulVec (N : ℕ) (v : Fin (2 ^ (2 * N)) → ℝ)
    (i : Fin (2 ^ (2 * N))) : (reversalMatrix N *ᵥ v) i = v i.rev := by
  rw [reversalMatrix_eq_symmetryMatrixJ_three, symmetryMatrixJ_eq_permMatrix, permMatrix_mulVec,
    symmetryPerm_three_apply]
private lemma stageFour_add_rev {R S T P : ℝ} (hEq : R + P = S + T) (u : Fin 4) :
    ![R, S, T, P] u + ![R, S, T, P] u.rev = R + P := by
  fin_cases u <;> simp [Fin.rev] <;> linarith
private lemma tildePayoffVector_add_rev {R S T P : ℝ} (hEq : R + P = S + T) :
    ∀ (N : ℕ) (i : Fin (2 ^ (2 * N))),
      tildePayoffVector R S T P N i + tildePayoffVector R S T P N i.rev = (N : ℝ) * (R + P)
  | 0, _ => by simp
  | M + 1, i => by
    let Q := 2 ^ (2 * M); have hQ : 0 < Q := by positivity
    have hpow : 2 ^ (2 * (M + 1)) = 4 * Q := pow_two_mul_succ_four M
    let b : Fin 4 := ⟨i.1 / Q, Nat.div_lt_of_lt_mul (by linarith [i.2, hpow])⟩
    let j : Fin Q := ⟨i.1 % Q, Nat.mod_lt _ hQ⟩
    have hi : i = quarterBlockIndex M b j := Fin.ext (Nat.div_add_mod' i.1 Q).symm
    have hirev : i.rev = quarterBlockIndex M b.rev j.rev := by
      ext; simp only [Fin.rev, val_quarterBlockIndex]
      let iv := i.1; have hiv : iv = b.1 * Q + j.1 := congrArg Fin.val hi
      change 2 ^ (2 * (M + 1)) - (iv + 1) = (4 - (b.1 + 1)) * Q + (Q - (j.1 + 1))
      rw [hpow, hiv]; have hb : b.1 + 1 ≤ 4 := b.2; have hj : j.1 + 1 ≤ Q := j.2
      zify [hb, hj, show b.1 * Q + j.1 + 1 ≤ 4 * Q by linarith [i.2, hpow, hiv]]; ring
    have hsucc : ∀ (u : Fin 4) (r : Fin Q),
        tildePayoffVector R S T P (M + 1) (quarterBlockIndex M u r) =
          tildePayoffVector R S T P M r + ![R, S, T, P] u :=
      fun u r ↦ tildePayoffVector_succ R S T P M u r
    rw [hirev, hi, hsucc, hsucc]
    have hih := tildePayoffVector_add_rev hEq M j; have hpair := stageFour_add_rev hEq b
    push_cast; linarith
/-- Under equal gains from switching (`R + P = S + T`) and `0 < N`, negating the stage payoff
vector `\mathbf{f}_N` and adding the constant `R + P` equals `reversalMatrix N *ᵥ \mathbf{f}_N`. -/
theorem neg_stagePayoffVector_add_const_eq_reversalMatrix_mulVec {R S T P : ℝ}
    (hEq : R + P = S + T) {N : ℕ} (hN : 0 < N) :
    -stagePayoffVector R S T P N + Function.const _ (R + P) =
      reversalMatrix N *ᵥ stagePayoffVector R S T P N := by
  funext i; simp only [Pi.add_apply, Pi.neg_apply, Function.const_apply, reversalMatrix_mulVec,
    stagePayoffVector_def]
  have hsum := tildePayoffVector_add_rev hEq N i
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  calc -((N : ℝ)⁻¹ * tildePayoffVector R S T P N i) + (R + P)
      = (N : ℝ)⁻¹ * ((N : ℝ) * (R + P) - tildePayoffVector R S T P N i) := by field_simp; ring
    _ = (N : ℝ)⁻¹ * tildePayoffVector R S T P N i.rev := by congr 1; linarith
/-- Specialization of stage payoff vector reversal to any alternating donation game `g`. -/
theorem DonationPayoffs.neg_stagePayoffVector_add_const_eq_reversalMatrix_mulVec
    (g : DonationPayoffs) {N : ℕ} (hN : 0 < N) :
    -stagePayoffVector g.reward g.sucker g.temptation g.punishment N +
        Function.const _ (g.reward + g.punishment) =
      reversalMatrix N *ᵥ stagePayoffVector g.reward g.sucker g.temptation g.punishment N :=
  Papers.arxiv_2601_18671.neg_stagePayoffVector_add_const_eq_reversalMatrix_mulVec
    g.reward_add_punishment_eq_sucker_add_temptation hN
/-- Strategy inversion `\varphi(\mathbf{p})_i = 1 - p_{i.rev}` exchanging `C` and `D`. -/
def strategyInversion (N : ℕ) (p : Fin (2 ^ (2 * N)) → ℝ) : Fin (2 ^ (2 * N)) → ℝ :=
  fun i ↦ 1 - p i.rev
/-- Definitional unfolding of `strategyInversion`. -/
theorem strategyInversion_def (N : ℕ) (p : Fin (2 ^ (2 * N)) → ℝ) :
    strategyInversion N p = fun i ↦ 1 - p i.rev := by rfl
/-- Coordinate formula for `strategyInversion`. -/
@[simp, grind =] theorem strategyInversion_apply (N : ℕ) (p : Fin (2 ^ (2 * N)) → ℝ)
    (i : Fin (2 ^ (2 * N))) : strategyInversion N p i = 1 - p i.rev := by rfl
/-- Strategy inversion is an involution (`\varphi(\varphi(\mathbf{p})) = \mathbf{p}`). -/
@[simp] theorem strategyInversion_strategyInversion (N : ℕ) (p : Fin (2 ^ (2 * N)) → ℝ) :
    strategyInversion N (strategyInversion N p) = p := by funext i; simp
/-- Matrix-vector representation `\varphi(\mathbf{p}) = \mathbf{1} - reversalMatrix N *ᵥ p`. -/
theorem strategyInversion_eq_const_sub_reversalMatrix_mulVec (N : ℕ)
    (p : Fin (2 ^ (2 * N)) → ℝ) :
    strategyInversion N p = Function.const _ 1 - reversalMatrix N *ᵥ p := by funext i; simp
/-- Strategy inversion preserves `IsValidStrategy`. -/
theorem IsValidStrategy.strategyInversion {N : ℕ} {p : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsValidStrategy N p) :
    IsValidStrategy N (Papers.arxiv_2601_18671.strategyInversion N p) :=
  isValidStrategy_one_sub_comp hp Fin.rev
/-- Strategy inversion preserves `IsStrictlyStochastic`. -/
theorem IsStrictlyStochastic.strategyInversion {N : ℕ} {p : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsStrictlyStochastic N p) :
    IsStrictlyStochastic N (Papers.arxiv_2601_18671.strategyInversion N p) :=
  (isStrictlyStochastic_iff N _).mpr fun i ↦ by
    rcases (isStrictlyStochastic_iff N p).mp hp i.rev with ⟨h0, h1⟩
    simp only [strategyInversion_apply]; constructor <;> linarith
/-- Skew-diagonal transpose `M^\tau` (`(M^\tau)_{i, j} = M_{j.rev, i.rev}`). -/
def skewTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ M j.rev i.rev
/-- Definitional unfolding of `skewTranspose`. -/
theorem skewTranspose_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    skewTranspose M = Matrix.of fun i j ↦ M j.rev i.rev := by rfl
/-- Entry formula for `skewTranspose`. -/
@[simp, grind =] theorem skewTranspose_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : skewTranspose M i j = M j.rev i.rev := by rfl
/-- Skew-transposition is involutive. -/
@[simp] theorem skewTranspose_skewTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    skewTranspose (skewTranspose M) = M := by ext i j; simp
/-- First equivalence in the transition-matrix symmetry triad (`0 < N`). -/
theorem transitionMatrix_strategyInversion {N : ℕ} (hN : 0 < N) (p q : Fin (2 ^ (2 * N)) → ℝ) :
    transitionMatrix N (strategyInversion N p) (strategyInversion N q) =
      reversalMatrix N * transitionMatrix N p q * reversalMatrix N := by
  rw [reversalMatrix_eq_symmetryMatrixJ_three]
  conv_rhs => rhs; rw [← symmetryMatrixJ_transpose N 3]
  exact (symmetryMatrixJ_three_conj_transitionMatrix hN p q).symm
/-- Second equivalence in the transition-matrix symmetry triad (`reversalMatrix` conjugation equals
skew-transpose of `Mᵀ`). -/
theorem reversalMatrix_conj_eq_skewTranspose_transpose (N : ℕ)
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) :
    reversalMatrix N * M * reversalMatrix N = skewTranspose Mᵀ := by
  rw [reversalMatrix_eq_symmetryMatrixJ_three]
  conv_lhs => rhs; rw [← symmetryMatrixJ_transpose N 3]
  ext i j; simp only [symmetryMatrixJ_eq_permMatrix, permMatrix_conj_apply,
    symmetryPerm_three_apply, skewTranspose_apply, Matrix.transpose_apply]
/-- Combined equivalence `M_N(\varphi(p), \varphi(q)) = (M_N(p, q)ᵀ)^\tau` (`0 < N`). -/
theorem transitionMatrix_strategyInversion_eq_skewTranspose_transpose {N : ℕ} (hN : 0 < N)
    (p q : Fin (2 ^ (2 * N)) → ℝ) :
    transitionMatrix N (strategyInversion N p) (strategyInversion N q) =
      skewTranspose (transitionMatrix N p q)ᵀ := by
  rw [transitionMatrix_strategyInversion hN, reversalMatrix_conj_eq_skewTranspose_transpose]
/-- Stationary distribution covariance under strategy inversion (`0 < N`). -/
theorem stationaryDist_strategyInversion {N : ℕ} (hN : 0 < N) {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsStrictlyStochastic N p) (hq : IsStrictlyStochastic N q) :
    stationaryDist N (strategyInversion N p) (strategyInversion N q) =
      reversalMatrix N *ᵥ stationaryDist N p q := by
  have hO : reversalMatrix N * (reversalMatrix N)ᵀ = 1 := by simp
  have hdet := payoffDetDen_det_ne_zero hN hp hq
  have hdet' := payoffDetDen_det_ne_zero hN hp.strategyInversion hq.strategyInversion
  have hM : reversalMatrix N * transitionMatrix N p q * (reversalMatrix N)ᵀ =
      transitionMatrix N (strategyInversion N p) (strategyInversion N q) := by
    rw [reversalMatrix_transpose, ← transitionMatrix_strategyInversion hN]
  have hsum : (∑ i, (reversalMatrix N *ᵥ stationaryDist N p q) i) = 1 := by
    simp only [reversalMatrix_mulVec]; change (∑ i, stationaryDist N p q (Fin.revPerm i)) = 1
    rw [Equiv.sum_comp Fin.revPerm]; exact stationaryDist_sum_eq_one hdet
  exact (stationaryDist_eq_of_orthogonal_conj hO hdet hdet' hM hsum).symm
/-- Expected payoff under strategy inversion (`R + P = S + T`, `0 < N`):
`A(\varphi(p), \varphi(q)) = (R + P) - A(p, q)`. -/
theorem expectedPayoff_strategyInversion {R S T P : ℝ} (hEq : R + P = S + T)
    {N : ℕ} (hN : 0 < N) {p q : Fin (2 ^ (2 * N)) → ℝ}
    (hp : IsStrictlyStochastic N p) (hq : IsStrictlyStochastic N q) :
    expectedPayoff N (strategyInversion N p) (strategyInversion N q)
        (stagePayoffVector R S T P N) =
      (R + P) - expectedPayoff N p q (stagePayoffVector R S T P N) := by
  let f := stagePayoffVector R S T P N; let ν := stationaryDist N p q
  have hsum : (∑ i, ν i) = 1 := stationaryDist_sum_eq_one (payoffDetDen_det_ne_zero hN hp hq)
  rw [expectedPayoff_def, stationaryDist_strategyInversion hN hp hq, expectedPayoff_def]
  change dotProduct (reversalMatrix N *ᵥ ν) f = (R + P) - dotProduct ν f
  have hdot : dotProduct (reversalMatrix N *ᵥ ν) f = dotProduct ν (reversalMatrix N *ᵥ f) := by
    rw [← reversalMatrix_transpose N, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      reversalMatrix_transpose]
  rw [hdot, ← neg_stagePayoffVector_add_const_eq_reversalMatrix_mulVec hEq hN]
  simp only [dotProduct, Pi.add_apply, Pi.neg_apply, Function.const_apply, mul_add, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum, one_mul]; ring
/-- Adaptive dynamics vector-field equivariance (`R + P = S + T`, `0 < N`, strictly stochastic `p`):
`F(\varphi(p)) = reversalMatrix N *ᵥ F(p)`. -/
theorem adaptiveDynamicsField_strategyInversion {R S T P : ℝ} (hEq : R + P = S + T)
    {N : ℕ} (hN : 0 < N) {p : Fin (2 ^ (2 * N)) → ℝ} (hp : IsStrictlyStochastic N p) :
    adaptiveDynamicsField N (stagePayoffVector R S T P N) (strategyInversion N p) =
      reversalMatrix N *ᵥ adaptiveDynamicsField N (stagePayoffVector R S T P N) p := by
  let f := stagePayoffVector R S T P N; let p' := strategyInversion N p
  funext i; rw [reversalMatrix_mulVec, adaptiveDynamicsField_def]
  have hupd : ∀ x : ℝ, Function.update p' i x =
      strategyInversion N (Function.update p i.rev (1 - x)) := fun x ↦ by
    funext k; by_cases hk : k = i
    · subst hk; simp [p']
    · simp [p', hk, show k.rev ≠ i.rev from fun h ↦ hk (Fin.rev_injective h)]
  have hp'_i : p' i ∈ Set.Ioo (0 : ℝ) 1 := (isStrictlyStochastic_iff N p').mp hp.strategyInversion i
  have hev : (fun x ↦ expectedPayoff N (Function.update p' i x) p' f) =ᶠ[nhds (p' i)]
      fun x ↦ (R + P) - expectedPayoff N (Function.update p i.rev (1 - x)) p f := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp'_i) fun x hx ↦ ?_
    dsimp only; rw [hupd x]
    refine expectedPayoff_strategyInversion hEq hN
      ((isStrictlyStochastic_iff N _).mpr fun k ↦ ?_) hp
    by_cases hk : k = i.rev
    · subst hk; rcases hx with ⟨hx0, hx1⟩; simp; constructor <;> linarith
    · simpa [hk] using (isStrictlyStochastic_iff N p).mp hp k
  have hg_deriv : HasDerivAt (fun y ↦ expectedPayoff N (Function.update p i.rev y) p f)
      (adaptiveDynamicsField N f p i.rev) (1 - p' i) := by
    rw [show 1 - p' i = p i.rev by simp [p']]
    exact hasDerivAt_expectedPayoff_update f i.rev (payoffDetDen_det_ne_zero hN hp hp)
  have hsub_deriv : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (p' i) := by
    have h := (hasDerivAt_const (p' i) (1 : ℝ)).sub (hasDerivAt_id (p' i)); rwa [zero_sub] at h
  have hcomp := hg_deriv.comp (p' i) hsub_deriv
  have hfull : HasDerivAt (fun x ↦ (R + P) - expectedPayoff N (Function.update p i.rev (1 - x)) p f)
      (adaptiveDynamicsField N f p i.rev) (p' i) := by
    have h := (hasDerivAt_const (p' i) (R + P)).sub hcomp
    rwa [show (0 : ℝ) - adaptiveDynamicsField N f p i.rev * (-1) =
      adaptiveDynamicsField N f p i.rev by ring] at h
  exact (hfull.congr_of_eventuallyEq hev).deriv
/-- Local time-reversal and strategy-inversion symmetry of adaptive dynamics trajectories (`0 < N`,
`R + P = S + T`, Theorem 2.13): if `\gamma(t)` is a strictly stochastic trajectory on an open time
domain `s ⊆ ℝ`, then `t ↦ \varphi(\gamma(-t))` is a strictly stochastic trajectory on `-s`. -/
theorem isAdaptiveTrajectoryOn_strategyInversion_neg {R S T P : ℝ} (hEq : R + P = S + T)
    {N : ℕ} (hN : 0 < N) {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → Fin (2 ^ (2 * N)) → ℝ}
    (hstoch : ∀ t ∈ s, IsStrictlyStochastic N (γ t))
    (htraj : IsAdaptiveTrajectoryOn N (stagePayoffVector R S T P N) s γ) :
    (∀ t ∈ Neg.neg ⁻¹' s, IsStrictlyStochastic N (strategyInversion N (γ (-t)))) ∧
      IsAdaptiveTrajectoryOn N (stagePayoffVector R S T P N) (Neg.neg ⁻¹' s)
        (fun t ↦ strategyInversion N (γ (-t))) := by
  let f := stagePayoffVector R S T P N
  have hs_neg : IsOpen (Neg.neg ⁻¹' s) := hs.preimage continuous_neg
  refine ⟨fun t ht ↦ (hstoch (-t) ht).strategyInversion, ?_⟩
  rw [IsOpen.isAdaptiveTrajectoryOn_iff hs_neg]
  intro t ht i
  have hbase : HasDerivAt (fun u ↦ γ u i.rev) (adaptiveDynamicsField N f (γ (-t)) i.rev) (-t) :=
    ((IsOpen.isAdaptiveTrajectoryOn_iff hs).mp htraj) (-t) ht i.rev
  have hneg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) t := by
    have h := ((hasDerivAt_const t (0 : ℝ)).sub (hasDerivAt_id t)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun τ : ℝ ↦ (zero_sub τ).symm))
    rwa [zero_sub] at h
  have hcomp := hbase.comp t hneg
  have h1sub : HasDerivAt (fun τ ↦ 1 - γ (-τ) i.rev)
      (adaptiveDynamicsField N f (γ (-t)) i.rev) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub hcomp
    rwa [show (0 : ℝ) - adaptiveDynamicsField N f (γ (-t)) i.rev * (-1) =
      adaptiveDynamicsField N f (γ (-t)) i.rev by ring] at h
  have hfield := congr_fun (adaptiveDynamicsField_strategyInversion hEq hN (hstoch (-t) ht)) i
  rw [reversalMatrix_mulVec] at hfield; rwa [← hfield] at h1sub
/-- Specialization of local trajectory time-reversal and strategy-inversion symmetry to any
alternating donation game `g : DonationPayoffs`. -/
theorem DonationPayoffs.isAdaptiveTrajectoryOn_strategyInversion_neg (g : DonationPayoffs)
    {N : ℕ} (hN : 0 < N) {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → Fin (2 ^ (2 * N)) → ℝ}
    (hstoch : ∀ t ∈ s, IsStrictlyStochastic N (γ t))
    (htraj : IsAdaptiveTrajectoryOn N
      (stagePayoffVector g.reward g.sucker g.temptation g.punishment N) s γ) :
    (∀ t ∈ Neg.neg ⁻¹' s, IsStrictlyStochastic N (strategyInversion N (γ (-t)))) ∧
      IsAdaptiveTrajectoryOn N
        (stagePayoffVector g.reward g.sucker g.temptation g.punishment N) (Neg.neg ⁻¹' s)
        (fun t ↦ strategyInversion N (γ (-t))) :=
  Papers.arxiv_2601_18671.isAdaptiveTrajectoryOn_strategyInversion_neg
    g.reward_add_punishment_eq_sucker_add_temptation hN hs hstoch htraj
/-- Global corollary of time-reversal and strategy-inversion symmetry (`s = Set.univ`). -/
theorem isAdaptiveTrajectory_strategyInversion_neg {R S T P : ℝ} (hEq : R + P = S + T)
    {N : ℕ} (hN : 0 < N) {γ : ℝ → Fin (2 ^ (2 * N)) → ℝ}
    (hstoch : ∀ t, IsStrictlyStochastic N (γ t))
    (htraj : IsAdaptiveTrajectory N (stagePayoffVector R S T P N) γ) :
    (∀ t, IsStrictlyStochastic N (strategyInversion N (γ (-t)))) ∧
      IsAdaptiveTrajectory N (stagePayoffVector R S T P N)
        (fun t ↦ strategyInversion N (γ (-t))) := by
  have h := isAdaptiveTrajectoryOn_strategyInversion_neg hEq hN isOpen_univ
    (fun t _ ↦ hstoch t) ((isAdaptiveTrajectoryOn_univ_iff _ _ _).mpr htraj)
  exact ⟨fun t ↦ h.1 t trivial, (isAdaptiveTrajectoryOn_univ_iff _ _ _).mp h.2⟩
/-- Global corollary for any alternating donation game `g : DonationPayoffs`. -/
theorem DonationPayoffs.isAdaptiveTrajectory_strategyInversion_neg (g : DonationPayoffs)
    {N : ℕ} (hN : 0 < N) {γ : ℝ → Fin (2 ^ (2 * N)) → ℝ}
    (hstoch : ∀ t, IsStrictlyStochastic N (γ t))
    (htraj : IsAdaptiveTrajectory N
      (stagePayoffVector g.reward g.sucker g.temptation g.punishment N) γ) :
    (∀ t, IsStrictlyStochastic N (strategyInversion N (γ (-t)))) ∧
      IsAdaptiveTrajectory N (stagePayoffVector g.reward g.sucker g.temptation g.punishment N)
        (fun t ↦ strategyInversion N (γ (-t))) :=
  Papers.arxiv_2601_18671.isAdaptiveTrajectory_strategyInversion_neg
    g.reward_add_punishment_eq_sucker_add_temptation hN hstoch htraj
/-- Counterexample showing that evaluating the last coordinate at `+t` instead of `-t` (as printed
at `main.tex:588` in Theorem 2.13) violates `IsAdaptiveTrajectoryOn` on any open neighborhood `s`
of `0` whenever the initial derivative `adaptiveDynamicsField N f (γ 0) 0` is nonzero. -/
theorem paperThm213_lastCoord_pos_time_not_trajectory {R S T P : ℝ} (hEq : R + P = S + T)
    {N : ℕ} (hN : 0 < N) {s : Set ℝ} (hs : IsOpen s) (h0 : (0 : ℝ) ∈ s)
    {γ : ℝ → Fin (2 ^ (2 * N)) → ℝ}
    (hstoch : ∀ t ∈ s, IsStrictlyStochastic N (γ t))
    (htraj : IsAdaptiveTrajectoryOn N (stagePayoffVector R S T P N) s γ)
    (hne : adaptiveDynamicsField N (stagePayoffVector R S T P N) (γ 0) 0 ≠ 0) :
    let last : Fin (2 ^ (2 * N)) := (0 : Fin (2 ^ (2 * N))).rev
    let γ_bad : ℝ → Fin (2 ^ (2 * N)) → ℝ :=
      fun t i ↦ if i = last then 1 - γ t 0 else strategyInversion N (γ (-t)) i
    ¬ IsAdaptiveTrajectoryOn N (stagePayoffVector R S T P N) s γ_bad := by
  intro last γ_bad hbad
  let f := stagePayoffVector R S T P N
  have h0_eq : γ_bad 0 = strategyInversion N (γ 0) := by
    funext i; dsimp [γ_bad, strategyInversion]
    by_cases hi : i = last
    · subst hi; simp [last]
    · simp [hi]
  have hd_bad : HasDerivAt (fun τ ↦ γ_bad τ last) (adaptiveDynamicsField N f (γ_bad 0) last) 0 :=
    ((IsOpen.isAdaptiveTrajectoryOn_iff hs).mp hbad) 0 h0 last
  have hd_fn : (fun τ ↦ γ_bad τ last) = fun τ ↦ 1 - γ τ 0 := by funext τ; simp [γ_bad]
  have hd_true : HasDerivAt (fun τ ↦ 1 - γ τ 0) (-adaptiveDynamicsField N f (γ 0) 0) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (((IsOpen.isAdaptiveTrajectoryOn_iff hs).mp htraj) 0 h0 0)
    rwa [zero_sub] at h
  have heq_val : adaptiveDynamicsField N f (γ_bad 0) last = -adaptiveDynamicsField N f (γ 0) 0 :=
    (hd_fn ▸ hd_bad).unique hd_true
  have hfield := congr_fun (adaptiveDynamicsField_strategyInversion hEq hN (hstoch 0 h0)) last
  rw [reversalMatrix_mulVec] at hfield
  have hrev_last : last.rev = 0 := Fin.rev_rev 0
  rw [hrev_last] at hfield
  rw [h0_eq, hfield] at heq_val
  exact hne (by linarith)

end Papers.arxiv_2601_18671
