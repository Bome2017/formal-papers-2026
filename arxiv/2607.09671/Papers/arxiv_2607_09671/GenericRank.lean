module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Horvat, Alen Orbanić, Iztok Kavkler,
   "Completing the rank identity for Hadamard powers of Euclidean distance matrices",
   arXiv:2607.09671v1, https://arxiv.org/abs/2607.09671v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2607_09671.RankIdentity

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Generic Rank Attainment, Minor Polynomials, and Planar Examples

Formalisation of the geometric genericity remark (`\label{rem:geometric}`) and explicit
two-dimensional sanity checks for Hadamard powers of Euclidean distance matrices:

* Inductive construction of points achieving a nonvanishing `R_d^n × R_d^n` minor of `\Phi_V`,
  extended to pairwise distinct full-rank configurations whenever `m ≥ R_d^n`.
* Coordinate polynomial minors `minorPoly` in `MvPolynomial (Σ _ : Fin m, Fin d) ℝ`, showing each
  maximal column-block minor is nonzero and vanishes on every rank-deficient configuration.
* Lebesgue and absolutely continuous product measure zero for the rank-deficient locus whenever
  `d > 0` and `m ≥ R_d^n`.
* Explicit planar witnesses (`d = 2`, `n = 1`, `m = 4`, `R_2^1 = 4`) demonstrating both full rank
  (`fullRankConfig`) and strict rank deficiency via an annihilating circle (`cocircularConfig`).

## Main declarations

* **Generic point selection and distinct full-rank configurations**:
  `Papers.«arxiv-2607.09671».exists_eval_matrix_det_ne_zero_of_linearIndependent`,
  `Papers.«arxiv-2607.09671».exists_eval_matrix_det_ne_zero_of_basis`,
  `Papers.«arxiv-2607.09671».exists_evalMatrix_submatrix_det_ne_zero`,
  `Papers.«arxiv-2607.09671».injective_of_evalMatrix_submatrix_det_ne_zero`,
  `Papers.«arxiv-2607.09671».ker_evalMatrix_eq_bot_of_det_submatrix_ne_zero`,
  `Papers.«arxiv-2607.09671».exists_distinct_rank_edmHadamardPow_eq`.
* **Polynomial minors**:
  `Papers.«arxiv-2607.09671».configCoords`, `Papers.«arxiv-2607.09671».minorPoly`,
  `Papers.«arxiv-2607.09671».eval_minorPoly`, `Papers.«arxiv-2607.09671».minorPoly_ne_zero`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_eq_of_det_submatrix_ne_zero`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_lt_imp_eval_minorPoly_eq_zero`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_lt_subset_iInter_zeroLocus`.
* **Generic measure-zero and almost-everywhere rank attainment**:
  `Papers.«arxiv-2607.09671».measurePreserving_configCoords`,
  `Papers.«arxiv-2607.09671».volume_rank_edmHadamardPow_lt`,
  `Papers.«arxiv-2607.09671».ae_volume_ker_evalMatrix_eq_bot`,
  `Papers.«arxiv-2607.09671».ae_volume_rank_edmHadamardPow_eq`,
  `Papers.«arxiv-2607.09671».measure_pi_rank_edmHadamardPow_lt`,
  `Papers.«arxiv-2607.09671».ae_measure_pi_rank_edmHadamardPow_eq`,
  `Papers.«arxiv-2607.09671».prob_rank_edmHadamardPow_lt`,
  `Papers.«arxiv-2607.09671».ae_prob_ker_evalMatrix_eq_bot`,
  `Papers.«arxiv-2607.09671».ae_prob_rank_edmHadamardPow_eq`.
* **Concrete planar configurations (`d = 2, n = 1, m = 4`)**:
  `Papers.«arxiv-2607.09671».planarPt`, `Papers.«arxiv-2607.09671».fullRankConfig`,
  `Papers.«arxiv-2607.09671».fullRankConfig_injective`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_fullRankConfig`,
  `Papers.«arxiv-2607.09671».cocircularConfig`,
  `Papers.«arxiv-2607.09671».cocircularConfig_injective`,
  `Papers.«arxiv-2607.09671».rank_edmHadamardPow_cocircularConfig_lt`.

## Source correspondence

* `paper.tex`:
  - Section 3.5 (`\label{rem:geometric}`):
    `Papers.«arxiv-2607.09671».exists_eval_matrix_det_ne_zero_of_linearIndependent`,
    `Papers.«arxiv-2607.09671».exists_eval_matrix_det_ne_zero_of_basis`,
    `Papers.«arxiv-2607.09671».exists_distinct_rank_edmHadamardPow_eq`,
    `Papers.«arxiv-2607.09671».minorPoly_ne_zero`,
    `Papers.«arxiv-2607.09671».rank_edmHadamardPow_lt_subset_iInter_zeroLocus`,
    `Papers.«arxiv-2607.09671».volume_rank_edmHadamardPow_lt`,
    `Papers.«arxiv-2607.09671».ae_volume_ker_evalMatrix_eq_bot`,
    `Papers.«arxiv-2607.09671».prob_rank_edmHadamardPow_lt`,
    `Papers.«arxiv-2607.09671».ae_prob_ker_evalMatrix_eq_bot`.
-/

public section

namespace Papers.arxiv_2607_09671

open MeasureTheory

open scoped Matrix

section GenericPointSelection

/-- For any finite linearly independent family `f : Fin k → MvPolynomial (Fin d) ℝ`, there exist
points `Y 0, ..., Y (k - 1) ∈ ℝ^d` whose evaluation matrix `[f j (Y i)]_{i, j}` has nonzero
determinant. -/
theorem exists_eval_matrix_det_ne_zero_of_linearIndependent {d k : ℕ}
    {f : Fin k → MvPolynomial (Fin d) ℝ} (hf : LinearIndependent ℝ f) :
    ∃ Y : Fin k → Fin d → ℝ,
      (Matrix.of fun i j ↦ MvPolynomial.eval (Y i) (f j)).det ≠ 0 := by
  induction k with
  | zero =>
    exact ⟨fun i ↦ Fin.elim0 i, by simp⟩
  | succ k ih =>
    have hf' : LinearIndependent ℝ (fun j : Fin k ↦ f j.succ) :=
      hf.comp Fin.succ (Fin.succ_injective k)
    obtain ⟨Y₀, hY₀⟩ := ih hf'
    let A₀ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ MvPolynomial.eval (Y₀ i) (f j.succ)
    have hA₀ : A₀.det ≠ 0 := hY₀
    let R₀ : Matrix (Fin k) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j ↦ MvPolynomial.eval (Y₀ i) (f j)
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin d) ℝ) :=
      Matrix.of fun i j ↦
        Fin.cases (f j) (fun i' ↦ MvPolynomial.C (MvPolynomial.eval (Y₀ i') (f j))) i
    let c : Fin (k + 1) → ℝ := fun j ↦
      (-1 : ℝ) ^ (j : ℕ) * (R₀.submatrix id j.succAbove).det
    have hB_det : B.det = ∑ j : Fin (k + 1), c j • f j := by
      rw [Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : (B.submatrix Fin.succ j.succAbove) =
          (MvPolynomial.C : ℝ →+* MvPolynomial (Fin d) ℝ).mapMatrix
            (R₀.submatrix id j.succAbove) := by
        ext i' j'
        simp [B, R₀]
      rw [hsub, ← RingHom.map_det MvPolynomial.C]
      simp only [B, Matrix.of_apply, Fin.cases_zero, MvPolynomial.smul_eq_C_mul, c]
      rw [map_mul, map_pow, map_neg, map_one]
      ring
    have hc0 : c 0 ≠ 0 := by
      have hsub0 : R₀.submatrix id (0 : Fin (k + 1)).succAbove = A₀ := by
        ext i' j'
        simp [R₀, A₀]
      dsimp only [c]
      rw [hsub0, Fin.val_zero, pow_zero, one_mul]
      exact hA₀
    have hB_ne : B.det ≠ 0 := by
      rw [hB_det]
      intro hzero
      exact hc0 ((Fintype.linearIndependent_iff.mp hf) c hzero 0)
    have hne_all : ¬∀ y : Fin d → ℝ, MvPolynomial.eval y B.det = 0 := by
      intro hall
      apply hB_ne
      exact MvPolynomial.funext fun y ↦ by rw [hall y, map_zero]
    push Not at hne_all
    obtain ⟨y, hy⟩ := hne_all
    let Y : Fin (k + 1) → Fin d → ℝ := Fin.cons y Y₀
    refine ⟨Y, ?_⟩
    have heval : (MvPolynomial.eval y : MvPolynomial (Fin d) ℝ →+* ℝ) B.det =
        (Matrix.of fun i j ↦ MvPolynomial.eval (Y i) (f j)).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp [B, Y]
    change (MvPolynomial.eval y : MvPolynomial (Fin d) ℝ →+* ℝ) B.det ≠ 0 at hy
    rwa [heval] at hy

/-- For any `Fin k`-indexed basis `b` of `spaceV d n`, there exist `k` points in `ℝ^d` whose
evaluation matrix has nonzero determinant (`\label{rem:geometric}`). -/
theorem exists_eval_matrix_det_ne_zero_of_basis {d n k : ℕ}
    (b : Module.Basis (Fin k) ℝ (spaceV d n)) :
    ∃ Y : Fin k → EuclideanSpace ℝ (Fin d),
      (Matrix.of fun i j ↦
        MvPolynomial.eval (WithLp.ofLp (Y i)) (b j : MvPolynomial (Fin d) ℝ)).det ≠ 0 := by
  have hlin : LinearIndependent ℝ (fun j : Fin k ↦ (b j : MvPolynomial (Fin d) ℝ)) :=
    b.linearIndependent.map' (spaceV d n).subtype (Submodule.ker_subtype _)
  obtain ⟨Y, hY⟩ := exists_eval_matrix_det_ne_zero_of_linearIndependent hlin
  refine ⟨fun i ↦ WithLp.toLp 2 (Y i), ?_⟩
  convert hY

/-- For `d > 0`, there exist `R_d^n` points in `ℝ^d` such that the ordered `R_d^n × R_d^n`
evaluation matrix of the three-block basis has nonzero determinant. -/
theorem exists_evalMatrix_submatrix_det_ne_zero (d n : ℕ) (hd : 0 < d) :
    ∃ Y : Fin (rankBound d n) → EuclideanSpace ℝ (Fin d),
      ((evalMatrix d n Y).submatrix id (basisOrderEquiv d n hd).symm).det ≠ 0 := by
  have hlin : LinearIndependent ℝ (fun j : Fin (rankBound d n) ↦
      basisFun d n ((basisOrderEquiv d n hd).symm j)) :=
    (linearIndependent_basisFun d n hd).comp (basisOrderEquiv d n hd).symm
      (basisOrderEquiv d n hd).symm.injective
  obtain ⟨Y, hY⟩ := exists_eval_matrix_det_ne_zero_of_linearIndependent hlin
  refine ⟨fun i ↦ WithLp.toLp 2 (Y i), ?_⟩
  convert hY using 2
  ext i j
  simp

/-- If a `k × R_d^n` row-submatrix of `\Phi_V` along `r : Fin k ↪ Fin m` is nonsingular (here
for `k = R_d^n`), the selected points `X ∘ r` are pairwise distinct. -/
theorem injective_of_evalMatrix_submatrix_det_ne_zero {m d n : ℕ} (hd : 0 < d)
    {X : Fin m → EuclideanSpace ℝ (Fin d)} (r : Fin (rankBound d n) ↪ Fin m)
    (hdet : ((evalMatrix d n X).submatrix r (basisOrderEquiv d n hd).symm).det ≠ 0) :
    Function.Injective (X ∘ r) := by
  intro i₁ i₂ hX
  by_contra hne
  apply hdet
  refine Matrix.det_zero_of_row_eq hne ?_
  ext j
  simp only [Matrix.submatrix_apply, evalMatrix_apply]
  exact congrArg (fun p ↦ MvPolynomial.eval (WithLp.ofLp p)
    (basisFun d n ((basisOrderEquiv d n hd).symm j))) hX

/-- If some `R_d^n × R_d^n` submatrix of `\Phi_V` has nonzero determinant, then
`ker(\Phi_V) = ⊥`. -/
theorem ker_evalMatrix_eq_bot_of_det_submatrix_ne_zero {m d n : ℕ} (hd : 0 < d)
    {X : Fin m → EuclideanSpace ℝ (Fin d)} (r : Fin (rankBound d n) ↪ Fin m)
    (hdet : ((evalMatrix d n X).submatrix r (basisOrderEquiv d n hd).symm).det ≠ 0) :
    LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) = ⊥ := by
  have hunit : IsUnit ((evalMatrix d n X).submatrix r (basisOrderEquiv d n hd).symm) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj_sub := Matrix.mulVec_injective_of_isUnit hunit
  rw [← mulVec_injective_evalMatrix_iff_ker_eq_bot]
  intro c₁ c₂ hmul
  have hmul' :
      ((evalMatrix d n X).submatrix r (basisOrderEquiv d n hd).symm) *ᵥ
          (c₁ ∘ (basisOrderEquiv d n hd).symm) =
        ((evalMatrix d n X).submatrix r (basisOrderEquiv d n hd).symm) *ᵥ
          (c₂ ∘ (basisOrderEquiv d n hd).symm) := by
    ext k
    have hk := congrFun hmul (r k)
    change (∑ j : Fin (rankBound d n),
        evalMatrix d n X (r k) ((basisOrderEquiv d n hd).symm j) *
          c₁ ((basisOrderEquiv d n hd).symm j)) =
      (∑ j : Fin (rankBound d n),
        evalMatrix d n X (r k) ((basisOrderEquiv d n hd).symm j) *
          c₂ ((basisOrderEquiv d n hd).symm j))
    rw [Fintype.sum_equiv (basisOrderEquiv d n hd).symm _
      (fun j ↦ evalMatrix d n X (r k) j * c₁ j) (fun _ ↦ rfl),
      Fintype.sum_equiv (basisOrderEquiv d n hd).symm _
      (fun j ↦ evalMatrix d n X (r k) j * c₂ j) (fun _ ↦ rfl)]
    simpa [Matrix.mulVec, dotProduct] using hk
  have hc := hinj_sub hmul'
  ext j
  have hj := congrFun hc (basisOrderEquiv d n hd j)
  simpa using hj

/-- Whenever `d > 0` and `R_d^n ≤ m`, there exists a configuration of `m` pairwise distinct points
in `ℝ^d` such that `ker(\Phi_V) = ⊥` and `\mathrm{rank}\, D^{(n)} = R_d^n`. -/
theorem exists_distinct_rank_edmHadamardPow_eq {m d n : ℕ} (hd : 0 < d) (hm : rankBound d n ≤ m) :
    ∃ X : Fin m → EuclideanSpace ℝ (Fin d),
      Function.Injective X ∧
      LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) = ⊥ ∧
      (edmHadamardPow X n).rank = rankBound d n := by
  obtain ⟨Y₀, hY₀⟩ := exists_evalMatrix_submatrix_det_ne_zero d n hd
  have hinjY₀ : Function.Injective Y₀ :=
    injective_of_evalMatrix_submatrix_det_ne_zero hd (Function.Embedding.refl _) hY₀
  let M₀ : ℝ := (∑ i : Fin (rankBound d n), ‖Y₀ i‖) + 1
  have hnorm_lt : ∀ i : Fin (rankBound d n), ‖Y₀ i‖ < M₀ := fun i ↦ by
    have hle : ‖Y₀ i‖ ≤ ∑ k : Fin (rankBound d n), ‖Y₀ k‖ :=
      Finset.single_le_sum (fun k _ ↦ norm_nonneg _) (Finset.mem_univ i)
    linarith
  let tailPt : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ WithLp.toLp 2 (Pi.single ⟨0, hd⟩ (M₀ + t))
  have hnorm_tail : ∀ t : ℕ, ‖tailPt t‖ = M₀ + t := by
    intro t
    have hsum : 0 ≤ ∑ i : Fin (rankBound d n), ‖Y₀ i‖ :=
      Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    have hnn : 0 ≤ M₀ + (t : ℝ) := by linarith
    rw [← sq_eq_sq₀ (norm_nonneg _) hnn, euclidean_norm_sq_eq]
    have hsingle : ∀ a : Fin d, (tailPt t a) ^ 2 =
        if a = ⟨0, hd⟩ then (M₀ + t) ^ 2 else 0 := by
      intro a
      by_cases ha : a = ⟨0, hd⟩
      · subst ha
        simp [tailPt]
      · simp [tailPt, ha]
    simp [hsingle]
  let X : Fin m → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ if h : i.1 < rankBound d n then Y₀ ⟨i.1, h⟩ else tailPt i.1
  have hinjX : Function.Injective X := by
    intro i j hij
    by_cases hi : i.1 < rankBound d n <;> by_cases hj : j.1 < rankBound d n
    · simp only [X, hi, hj, ↓reduceDIte] at hij
      have heq := hinjY₀ hij
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · exfalso
      simp only [X, hi, hj, ↓reduceDIte] at hij
      have h1 := congrArg norm hij
      rw [hnorm_tail] at h1
      have h2 := hnorm_lt ⟨i.1, hi⟩
      have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
      linarith
    · exfalso
      simp only [X, hi, hj, ↓reduceDIte] at hij
      have h1 := congrArg norm hij
      rw [hnorm_tail] at h1
      have h2 := hnorm_lt ⟨j.1, hj⟩
      have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
      linarith
    · simp only [X, hi, hj, ↓reduceDIte] at hij
      have h1 := congrArg norm hij
      rw [hnorm_tail, hnorm_tail] at h1
      have hij_nat : (i.1 : ℝ) = (j.1 : ℝ) := add_left_cancel h1
      exact Fin.ext (Nat.cast_injective hij_nat)
  let r₀ : Fin (rankBound d n) ↪ Fin m := Fin.castLEEmb hm
  have hsub : (evalMatrix d n X).submatrix r₀ (basisOrderEquiv d n hd).symm =
      (evalMatrix d n Y₀).submatrix id (basisOrderEquiv d n hd).symm := by
    ext i j
    simp [r₀, X, i.isLt]
  have hdet : ((evalMatrix d n X).submatrix r₀ (basisOrderEquiv d n hd).symm).det ≠ 0 := by
    rw [hsub]
    exact hY₀
  have hker := ker_evalMatrix_eq_bot_of_det_submatrix_ne_zero hd r₀ hdet
  exact ⟨X, hinjX, hker, rank_edmHadamardPow_eq_of_ker_eq_bot hd hker⟩

end GenericPointSelection

section PolynomialMinors

/-- Coordinate flattening `(Fin m → EuclideanSpace ℝ (Fin d)) → (Σ _ : Fin m, Fin d) → ℝ`. -/
def configCoords {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (Σ _ : Fin m, Fin d) → ℝ :=
  fun p ↦ X p.1 p.2

theorem configCoords_def {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    configCoords X = fun p ↦ X p.1 p.2 :=
  (rfl)

@[simp]
theorem configCoords_apply {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (p : Σ _ : Fin m, Fin d) :
    configCoords X p = X p.1 p.2 :=
  (rfl)

/-- Symbolic `R_d^n × R_d^n` minor of `\Phi_V` selected by row embedding
`r : Fin (rankBound d n) ↪ Fin m`, regarded as a multivariate polynomial in the flattened point
coordinates `(Σ _ : Fin m, Fin d)`. -/
noncomputable def minorPoly (d n m : ℕ) (hd : 0 < d) (r : Fin (rankBound d n) ↪ Fin m) :
    MvPolynomial (Σ _ : Fin m, Fin d) ℝ :=
  (Matrix.of fun k j : Fin (rankBound d n) ↦
    MvPolynomial.rename (fun a : Fin d ↦ (⟨r k, a⟩ : Σ _ : Fin m, Fin d))
      (basisFun d n ((basisOrderEquiv d n hd).symm j))).det

theorem minorPoly_def (d n m : ℕ) (hd : 0 < d) (r : Fin (rankBound d n) ↪ Fin m) :
    minorPoly d n m hd r =
      (Matrix.of fun k j : Fin (rankBound d n) ↦
        MvPolynomial.rename (fun a : Fin d ↦ (⟨r k, a⟩ : Σ _ : Fin m, Fin d))
          (basisFun d n ((basisOrderEquiv d n hd).symm j))).det :=
  (rfl)

/-- Evaluating `minorPoly d n m hd r` at `configCoords X` equals the determinant of the
corresponding `R_d^n × R_d^n` submatrix of `evalMatrix d n X`. -/
theorem eval_minorPoly {m d n : ℕ} (hd : 0 < d) (r : Fin (rankBound d n) ↪ Fin m)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval (configCoords X) (minorPoly d n m hd r) =
      ((evalMatrix d n X).submatrix r (basisOrderEquiv d n hd).symm).det := by
  change (MvPolynomial.eval (configCoords X) : MvPolynomial (Σ _ : Fin m, Fin d) ℝ →+* ℝ)
      (minorPoly d n m hd r) = _
  rw [minorPoly_def, RingHom.map_det]
  congr 1
  ext k j
  simp [RingHom.mapMatrix_apply, MvPolynomial.eval_rename, Function.comp_def]

/-- Every maximal column-block minor polynomial `minorPoly d n m hd r` is not identically zero. -/
theorem minorPoly_ne_zero {m d n : ℕ} (hd : 0 < d) (r : Fin (rankBound d n) ↪ Fin m) :
    minorPoly d n m hd r ≠ 0 := by
  classical
  obtain ⟨Y₀, hY₀⟩ := exists_evalMatrix_submatrix_det_ne_zero d n hd
  let X : Fin m → EuclideanSpace ℝ (Fin d) := Function.extend r Y₀ 0
  have hX : ∀ k : Fin (rankBound d n), X (r k) = Y₀ k := fun k ↦ r.injective.extend_apply Y₀ 0 k
  have hsub : (evalMatrix d n X).submatrix r (basisOrderEquiv d n hd).symm =
      (evalMatrix d n Y₀).submatrix id (basisOrderEquiv d n hd).symm := by
    ext k j
    simp [hX k]
  intro hzero
  have hev := congrArg (MvPolynomial.eval (configCoords X)) hzero
  rw [eval_minorPoly, hsub, map_zero] at hev
  exact hY₀ hev

/-- If some `R_d^n × R_d^n` submatrix of `\Phi_V` has nonzero determinant, then `ker(\Phi_V) = ⊥`
and `\mathrm{rank}\, D^{(n)} = R_d^n`. -/
theorem rank_edmHadamardPow_eq_of_det_submatrix_ne_zero {m d n : ℕ} (hd : 0 < d)
    {X : Fin m → EuclideanSpace ℝ (Fin d)} (r : Fin (rankBound d n) ↪ Fin m)
    (hdet : ((evalMatrix d n X).submatrix r (basisOrderEquiv d n hd).symm).det ≠ 0) :
    (edmHadamardPow X n).rank = rankBound d n :=
  rank_edmHadamardPow_eq_of_ker_eq_bot hd (ker_evalMatrix_eq_bot_of_det_submatrix_ne_zero hd r hdet)

/-- Every configuration with `\mathrm{rank}\, D^{(n)} < R_d^n` vanishes on every `minorPoly`. -/
theorem rank_edmHadamardPow_lt_imp_eval_minorPoly_eq_zero {m d n : ℕ} (hd : 0 < d)
    {X : Fin m → EuclideanSpace ℝ (Fin d)} (hlt : (edmHadamardPow X n).rank < rankBound d n)
    (r : Fin (rankBound d n) ↪ Fin m) :
    MvPolynomial.eval (configCoords X) (minorPoly d n m hd r) = 0 := by
  by_contra hne
  rw [eval_minorPoly] at hne
  exact hlt.ne (rank_edmHadamardPow_eq_of_det_submatrix_ne_zero hd r hne)

/-- Rank-deficient configurations lie in the common zero set of the minor polynomials
`minorPoly d n m hd r` (`\label{rem:geometric}`). -/
theorem rank_edmHadamardPow_lt_subset_iInter_zeroLocus (m d n : ℕ) (hd : 0 < d) :
    {X : Fin m → EuclideanSpace ℝ (Fin d) | (edmHadamardPow X n).rank < rankBound d n} ⊆
      ⋂ r : Fin (rankBound d n) ↪ Fin m,
        {X : Fin m → EuclideanSpace ℝ (Fin d) |
          MvPolynomial.eval (configCoords X) (minorPoly d n m hd r) = 0} := by
  intro X hlt
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact rank_edmHadamardPow_lt_imp_eval_minorPoly_eq_zero hd hlt

end PolynomialMinors

section GenericRankMeasure

/-- Coordinate flattening `configCoords` is measure-preserving from the product Lebesgue measure on
`Fin m → EuclideanSpace ℝ (Fin d)` to the product Lebesgue measure on
`(Σ _ : Fin m, Fin d) → ℝ`. -/
theorem measurePreserving_configCoords (m d : ℕ) :
    MeasurePreserving (configCoords (m := m) (d := d)) volume volume := by
  have h1 : MeasurePreserving
      (fun (X : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) ↦ WithLp.ofLp (X i))
      (volume : Measure (Fin m → EuclideanSpace ℝ (Fin d)))
      (volume : Measure (Fin m → Fin d → ℝ)) :=
    MeasureTheory.volume_preserving_pi fun _ ↦ PiLp.volume_preserving_ofLp (Fin d)
  have h2 : MeasurePreserving
      ((MeasurableEquiv.piCurry (fun _ : Fin m ↦ fun _ : Fin d ↦ ℝ)).symm)
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : (Σ _ : Fin m, Fin d) ↦ (volume : Measure ℝ)) :=
    (TauCeti.measurePreserving_piCurry
      (fun (_ : Fin m) (_ : Fin d) ↦ (volume : Measure ℝ))).symm
  exact h2.comp h1

/-- The zero locus of any nonzero coordinate polynomial `P` in `Fin m → EuclideanSpace ℝ (Fin d)`
has Lebesgue measure zero. -/
theorem volume_setOfPred_eval_configCoords_eq_zero {m d : ℕ}
    (P : MvPolynomial (Σ _ : Fin m, Fin d) ℝ) (hP : P ≠ 0) :
    volume {X : Fin m → EuclideanSpace ℝ (Fin d) |
      MvPolynomial.eval (configCoords X) P = 0} = 0 := by
  have hmp := measurePreserving_configCoords m d
  have hmeas : MeasurableSet {x : (Σ _ : Fin m, Fin d) → ℝ | MvPolynomial.eval x P = 0} :=
    MvPolynomial.measurableSet_setOfPred_eval_eq_zero P
  have hpre : configCoords ⁻¹' {x : (Σ _ : Fin m, Fin d) → ℝ | MvPolynomial.eval x P = 0} =
      {X : Fin m → EuclideanSpace ℝ (Fin d) | MvPolynomial.eval (configCoords X) P = 0} := rfl
  rw [← hpre, hmp.measure_preimage hmeas.nullMeasurableSet]
  exact MvPolynomial.volume_setOfPred_eval_eq_zero P hP

/-- For `d > 0` and `m ≥ R_d^n`, the set of rank-deficient configurations has Lebesgue measure zero
(`\label{rem:geometric}`). -/
theorem volume_rank_edmHadamardPow_lt {m d n : ℕ} (hd : 0 < d) (hm : rankBound d n ≤ m) :
    volume {X : Fin m → EuclideanSpace ℝ (Fin d) |
      (edmHadamardPow X n).rank < rankBound d n} = 0 := by
  let r₀ : Fin (rankBound d n) ↪ Fin m := Fin.castLEEmb hm
  refine measure_mono_null ?_
    (volume_setOfPred_eval_configCoords_eq_zero (minorPoly d n m hd r₀)
      (minorPoly_ne_zero hd r₀))
  intro X hlt
  exact rank_edmHadamardPow_lt_imp_eval_minorPoly_eq_zero hd hlt r₀

/-- For `d > 0` and `m ≥ R_d^n`, Lebesgue-almost every configuration `X` satisfies
`\mathrm{rank}\, D^{(n)} = R_d^n` (`\label{rem:geometric}`). -/
theorem ae_volume_rank_edmHadamardPow_eq {m d n : ℕ} (hd : 0 < d) (hm : rankBound d n ≤ m) :
    ∀ᵐ X : Fin m → EuclideanSpace ℝ (Fin d) ∂volume,
      (edmHadamardPow X n).rank = rankBound d n := by
  have hae : ∀ᵐ X : Fin m → EuclideanSpace ℝ (Fin d) ∂volume,
      ¬((edmHadamardPow X n).rank < rankBound d n) :=
    compl_mem_ae_iff.mpr (volume_rank_edmHadamardPow_lt hd hm)
  filter_upwards [hae] with X hnot
  exact le_antisymm (rank_edmHadamardPow_le d n hd X) (not_lt.mp hnot)

/-- For `d > 0` and `m ≥ R_d^n`, Lebesgue-almost every configuration `X` satisfies
`ker(\Phi_V) = ⊥` (`\label{rem:geometric}`). -/
theorem ae_volume_ker_evalMatrix_eq_bot {m d n : ℕ} (hd : 0 < d) (hm : rankBound d n ≤ m) :
    ∀ᵐ X : Fin m → EuclideanSpace ℝ (Fin d) ∂volume,
      LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) = ⊥ :=
  (ae_volume_rank_edmHadamardPow_eq hd hm).mono fun X hrank ↦
    (rank_edmHadamardPow_eq_iff hd X).mp hrank

/-- For `d > 0` and `m ≥ R_d^n`, rank-deficient configurations have measure zero under any product
of `σ`-finite measures absolutely continuous with respect to Lebesgue measure on `ℝ^d`
(`\label{rem:geometric}`). -/
theorem measure_pi_rank_edmHadamardPow_lt {m d n : ℕ} (hd : 0 < d) (hm : rankBound d n ≤ m)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, SigmaFinite (μ i)]
    (hμ : ∀ i, μ i ≪ volume) :
    Measure.pi μ {X : Fin m → EuclideanSpace ℝ (Fin d) |
      (edmHadamardPow X n).rank < rankBound d n} = 0 := by
  have hac : Measure.pi μ ≪ (volume : Measure (Fin m → EuclideanSpace ℝ (Fin d))) := by
    rw [MeasureTheory.volume_pi]
    exact Measure.AbsolutelyContinuous.pi hμ
  exact hac (volume_rank_edmHadamardPow_lt hd hm)

/-- Under any product of `σ`-finite absolutely continuous measures on `ℝ^d` with `m ≥ R_d^n`,
almost every configuration achieves `\mathrm{rank}\, D^{(n)} = R_d^n`. -/
theorem ae_measure_pi_rank_edmHadamardPow_eq {m d n : ℕ} (hd : 0 < d) (hm : rankBound d n ≤ m)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, SigmaFinite (μ i)]
    (hμ : ∀ i, μ i ≪ volume) :
    ∀ᵐ X : Fin m → EuclideanSpace ℝ (Fin d) ∂Measure.pi μ,
      (edmHadamardPow X n).rank = rankBound d n := by
  have hae : ∀ᵐ X : Fin m → EuclideanSpace ℝ (Fin d) ∂Measure.pi μ,
      ¬((edmHadamardPow X n).rank < rankBound d n) :=
    compl_mem_ae_iff.mpr (measure_pi_rank_edmHadamardPow_lt hd hm μ hμ)
  filter_upwards [hae] with X hnot
  exact le_antisymm (rank_edmHadamardPow_le d n hd X) (not_lt.mp hnot)

/-- For `d > 0` and `m ≥ R_d^n`, rank-deficient configurations have probability zero under any
product of absolutely continuous probability distributions on `ℝ^d` (`\label{rem:geometric}`). -/
theorem prob_rank_edmHadamardPow_lt {m d n : ℕ} (hd : 0 < d) (hm : rankBound d n ≤ m)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ volume) :
    Measure.pi μ {X : Fin m → EuclideanSpace ℝ (Fin d) |
      (edmHadamardPow X n).rank < rankBound d n} = 0 :=
  measure_pi_rank_edmHadamardPow_lt hd hm μ hμ

/-- Almost sure rank equality `\mathrm{rank}\, D^{(n)} = R_d^n` under any product of absolutely
continuous probability distributions on `ℝ^d` when `m ≥ R_d^n`. -/
theorem ae_prob_rank_edmHadamardPow_eq {m d n : ℕ} (hd : 0 < d) (hm : rankBound d n ≤ m)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ volume) :
    ∀ᵐ X : Fin m → EuclideanSpace ℝ (Fin d) ∂Measure.pi μ,
      (edmHadamardPow X n).rank = rankBound d n :=
  ae_measure_pi_rank_edmHadamardPow_eq hd hm μ hμ

/-- Almost surely `ker(\Phi_V) = ⊥` under any product of absolutely continuous probability
distributions on `ℝ^d` when `m ≥ R_d^n` (`\label{rem:geometric}`). -/
theorem ae_prob_ker_evalMatrix_eq_bot {m d n : ℕ} (hd : 0 < d) (hm : rankBound d n ≤ m)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ volume) :
    ∀ᵐ X : Fin m → EuclideanSpace ℝ (Fin d) ∂Measure.pi μ,
      LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) = ⊥ :=
  (ae_prob_rank_edmHadamardPow_eq hd hm μ hμ).mono fun X hrank ↦
    (rank_edmHadamardPow_eq_iff hd X).mp hrank

end GenericRankMeasure

section PlanarExamples

/-- Rank bound `R_2^1 = 4` in the plane for `n = 1`. -/
theorem rankBound_two_one : rankBound 2 1 = 4 := by
  rw [rankBound_def]
  norm_num

/-- Helper constructor for planar points in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem planarPt_zero (x y : ℝ) : planarPt x y 0 = x := by
  simp [planarPt]

@[simp]
theorem planarPt_one (x y : ℝ) : planarPt x y 1 = y := by
  simp [planarPt]

private lemma homogIdx_two_zero_eq (α : HomogIdx 2 0) : α.1 = 0 := by
  have hdeg := α.2
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by simpa using hj),
    Fin.sum_univ_two] at hdeg
  have h01 : α.1 0 = 0 ∧ α.1 1 = 0 := by omega
  ext i
  fin_cases i <;> simp [h01]

private lemma homogIdx_two_one_eq (α : HomogIdx 2 1) :
    α.1 = Finsupp.single 0 1 ∨ α.1 = Finsupp.single 1 1 := by
  have hdeg := α.2
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by simpa using hj),
    Fin.sum_univ_two] at hdeg
  have h01 : (α.1 0 = 1 ∧ α.1 1 = 0) ∨ (α.1 0 = 0 ∧ α.1 1 = 1) := by omega
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    ext i
    fin_cases i <;> simp [h0, h1]
  · right
    ext i
    fin_cases i <;> simp [h0, h1]

private noncomputable def twoOneHomog0 : HomogIdx 2 0 :=
  ⟨0, by simp⟩

private noncomputable def twoOneHomog10 : HomogIdx 2 1 :=
  ⟨Finsupp.single 0 1, by simp⟩

private noncomputable def twoOneHomog11 : HomogIdx 2 1 :=
  ⟨Finsupp.single 1 1, by simp⟩

private lemma basisIdx_two_one_cases (j : BasisIdx 2 1) :
    j = .blockA 0 twoOneHomog0 ∨ j = .blockB twoOneHomog10 ∨
      j = .blockB twoOneHomog11 ∨ j = .blockC 0 twoOneHomog0 := by
  cases j with
  | blockA k α =>
    fin_cases k
    left
    exact congrArg (BasisIdx.blockA 0) (Subtype.ext (homogIdx_two_zero_eq α))
  | blockB α =>
    rcases homogIdx_two_one_eq α with h | h
    · right; left
      exact congrArg BasisIdx.blockB (Subtype.ext h)
    · right; right; left
      exact congrArg BasisIdx.blockB (Subtype.ext h)
  | blockC k α =>
    fin_cases k
    right; right; right
    exact congrArg (BasisIdx.blockC 0) (Subtype.ext (homogIdx_two_zero_eq α))

/-- Explicit non-cocircular four-point configuration in `ℝ^2`:
`[(0, 0), (1, 0), (0, 1), (-1, 0)]`. -/
noncomputable def fullRankConfig : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![planarPt 0 0, planarPt 1 0, planarPt 0 1, planarPt (-1) 0]

/-- The four points of `fullRankConfig` are pairwise distinct. -/
theorem fullRankConfig_injective : Function.Injective fullRankConfig := by
  intro i j hij
  have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; norm_num [fullRankConfig] at h)

/-- No nonzero polynomial in `V` annihilates `fullRankConfig`, so `ker(\Phi_V) = ⊥`. -/
theorem ker_evalMatrix_fullRankConfig :
    LinearMap.ker (Matrix.mulVecLin (evalMatrix 2 1 fullRankConfig)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
  let j0 : BasisIdx 2 1 := .blockA 0 twoOneHomog0
  let j1 : BasisIdx 2 1 := .blockB twoOneHomog10
  let j2 : BasisIdx 2 1 := .blockB twoOneHomog11
  let j3 : BasisIdx 2 1 := .blockC 0 twoOneHomog0
  have h12 : j1 ≠ j2 := by
    intro heq
    have hfin := congrArg (fun x : BasisIdx 2 1 ↦ match x with
      | .blockB α => α.1 0
      | _ => 0) heq
    simp [j1, j2, twoOneHomog10, twoOneHomog11] at hfin
  have huniv : (Finset.univ : Finset (BasisIdx 2 1)) = {j0, j1, j2, j3} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact basisIdx_two_one_cases j
  have heval_sum : ∀ i : Fin 4,
      evalMatrix 2 1 fullRankConfig i j0 * c j0 +
      evalMatrix 2 1 fullRankConfig i j1 * c j1 +
      evalMatrix 2 1 fullRankConfig i j2 * c j2 +
      evalMatrix 2 1 fullRankConfig i j3 * c j3 = 0 := by
    intro i
    have hi := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, huniv, Pi.zero_apply] at hi
    rw [Finset.sum_insert (by simp [j0, j1, j2, j3]),
      Finset.sum_insert (by simp [j1, j3, h12]),
      Finset.sum_insert (by simp [j2, j3]),
      Finset.sum_singleton] at hi
    linarith [hi]
  have h0 := heval_sum 0
  have h1 := heval_sum 1
  have h2 := heval_sum 2
  have h3 := heval_sum 3
  have hb0 : ∀ i : Fin 4, evalMatrix 2 1 fullRankConfig i j0 = 1 := fun i ↦ by
    simp [j0, twoOneHomog0]
  have hb1 : ∀ i : Fin 4, evalMatrix 2 1 fullRankConfig i j1 = fullRankConfig i 0 := fun i ↦ by
    simp [j1, twoOneHomog10, Fin.prod_univ_two]
  have hb2 : ∀ i : Fin 4, evalMatrix 2 1 fullRankConfig i j2 = fullRankConfig i 1 := fun i ↦ by
    simp [j2, twoOneHomog11, Fin.prod_univ_two]
  have hb3 : ∀ i : Fin 4, evalMatrix 2 1 fullRankConfig i j3 =
      (fullRankConfig i 0) ^ 2 + (fullRankConfig i 1) ^ 2 := fun i ↦ by
    simp [j3, twoOneHomog0, euclidean_norm_sq_eq, Fin.sum_univ_two]
  simp only [hb0, hb1, hb2, hb3] at h0 h1 h2 h3
  simp [fullRankConfig] at h0 h1 h2 h3
  have hc0 : c j0 = 0 := by linarith
  have hc1 : c j1 = 0 := by linarith
  have hc2 : c j2 = 0 := by linarith
  have hc3 : c j3 = 0 := by linarith
  ext j
  rcases basisIdx_two_one_cases j with rfl | rfl | rfl | rfl
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

/-- The planar configuration `fullRankConfig` achieves the exact rank bound `R_2^1 = 4`. -/
theorem rank_edmHadamardPow_fullRankConfig :
    (edmHadamardPow fullRankConfig 1).rank = rankBound 2 1 :=
  rank_edmHadamardPow_eq_of_ker_eq_bot (by decide) ker_evalMatrix_fullRankConfig

/-- Explicit cocircular four-point configuration in `ℝ^2` (vertices of the unit square):
`[(0, 0), (1, 0), (0, 1), (1, 1)]`. -/
noncomputable def cocircularConfig : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![planarPt 0 0, planarPt 1 0, planarPt 0 1, planarPt 1 1]

/-- The four points of `cocircularConfig` are pairwise distinct. -/
theorem cocircularConfig_injective : Function.Injective cocircularConfig := by
  intro i j hij
  have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; norm_num [cocircularConfig] at h)

/-- Because the four vertices of `cocircularConfig` lie on the circle
`x_0^2 + x_1^2 - x_0 - x_1 = 0`, its EDM has strictly submaximal rank `< R_2^1 = 4`. -/
theorem rank_edmHadamardPow_cocircularConfig_lt :
    (edmHadamardPow cocircularConfig 1).rank < rankBound 2 1 := by
  rw [rank_edmHadamardPow_lt_iff_exists_pair_ext (by decide) (by decide)]
  refine ⟨-(MvPolynomial.X 0 + MvPolynomial.X 1), ?_, 1, ?_, Or.inr one_ne_zero, ?_⟩
  · refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_)
    · exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr (by simp)
    · exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr (by simp)
  · exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) (1 - 1) 1).mpr (by simp)
  · intro i
    have hq : kelvinPolyLift 2 1 (1 : MvPolynomial (Fin 2) ℝ) = normSqPoly 2 := by
      rw [kelvinPolyLift_apply, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_one]
      have hc0 : MvPolynomial.homogeneousComponent 0 (1 : MvPolynomial (Fin 2) ℝ) = 1 :=
        MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_one _ _))
      rw [hc0, mul_one]
    rw [map_add, hq, eval_normSqPoly_coe, euclidean_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [cocircularConfig, planarPt_zero, planarPt_one, map_neg, map_add]

end PlanarExamples

end Papers.arxiv_2607_09671
