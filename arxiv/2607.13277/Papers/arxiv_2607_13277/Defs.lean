module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Huang and Jose Israel Rodriguez, "Euclidean Distance Degrees in Macaulay2",
arXiv:2607.13277 (v1), https://arxiv.org/abs/2607.13277. Original paper copyright (c) 2026
William Huang and Jose Israel Rodriguez, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Conormal
public import PaperLib.AlgebraicGeometry.Singularity.JacobianRegularity
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.FittingIdeal.Matrix

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Euclidean Distance Objectives, Jacobian Singular Ideals, and Critical Ideals

This module defines the foundational polynomial and Euclidean distance objects from Huang and
Rodriguez (2026), Section 2 (`arXiv:2607.13277v1`):

- **Squared and weighted squared Euclidean distance**: `weightedSqEuclideanDist` alongside
  `AlgebraicGeometry.sqEuclideanDist`, with nonnegativity and strict positivity criteria over
  linearly ordered commutative rings.
- **Polynomial distance objectives and minors rank criteria**: `weightedSqDistPoly`,
  `unitSqDistPoly`, `mem_zeroLocus_minorsIdeal_range_iff_rank_lt`, `jacobiSingularIdeal`, and the
  prime-height Jacobian rank bounds `rank_jacobiMatrixAt_le_height` and
  `rank_jacobiMatrixAt_le_height_toNat`.
- **Augmented Jacobian and critical ideal**: `augmentedJacobian`, `weightedCriticalIdeal`, and
  `unitCriticalIdeal`.

## Main declarations

- `Papers.arxiv_2607_13277.weightedSqEuclideanDist`,
  `Papers.arxiv_2607_13277.weightedSqEuclideanDist_nonneg`,
  `Papers.arxiv_2607_13277.weightedSqEuclideanDist_eq_zero_iff`.
- `Papers.arxiv_2607_13277.weightedSqDistPoly`, `Papers.arxiv_2607_13277.unitSqDistPoly`,
  `Papers.arxiv_2607_13277.mem_zeroLocus_minorsIdeal_range_iff_rank_lt`,
  `Papers.arxiv_2607_13277.jacobiSingularIdeal`,
  `Papers.arxiv_2607_13277.rank_jacobiMatrixAt_le_height`,
  `Papers.arxiv_2607_13277.rank_jacobiMatrixAt_le_height_toNat`.
- `Papers.arxiv_2607_13277.augmentedJacobian`,
  `Papers.arxiv_2607_13277.weightedCriticalIdeal`,
  `Papers.arxiv_2607_13277.unitCriticalIdeal`.

## Source correspondence

Source: `main.tex` (`arXiv:2607.13277v1`).

- Section `\label{sec:background}`, Eqs. (1)–(2): `weightedSqEuclideanDist`,
  `weightedSqEuclideanDist_one`, `weightedSqEuclideanDist_nonneg`,
  `weightedSqEuclideanDist_eq_zero_iff`.
- Subsection `\label{subsec:symbolic}`, Eqs. (3)–(5) and `\label{eq:critideal}`:
  `weightedSqDistPoly`, `unitSqDistPoly`, `mem_zeroLocus_minorsIdeal_range_iff_rank_lt`,
  `jacobiSingularIdeal`, `rank_jacobiMatrixAt_le_height`, `augmentedJacobian`,
  `weightedCriticalIdeal`, `unitCriticalIdeal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13277

open AlgebraicGeometry MvPolynomial

/-! ### Part 1: Squared and weighted squared Euclidean distance -/

section WeightedSqEuclideanDist
variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The weighted squared Euclidean distance `∑ i, w i * (x i - u i) ^ 2` between `u` and `x`
with coordinate weights `w : ι → R`. -/
def weightedSqEuclideanDist (w u x : ι → R) : R := ∑ i : ι, w i * (x i - u i) ^ 2
/-- Definitional expansion of `weightedSqEuclideanDist`. -/
theorem weightedSqEuclideanDist_def (w u x : ι → R) :
    weightedSqEuclideanDist w u x = ∑ i : ι, w i * (x i - u i) ^ 2 := rfl
/-- Evaluation formula for `weightedSqEuclideanDist`. -/
@[simp, grind =]
theorem weightedSqEuclideanDist_apply (w u x : ι → R) :
    weightedSqEuclideanDist w u x = ∑ i : ι, w i * (x i - u i) ^ 2 := rfl
/-- With unit weights `1`, `weightedSqEuclideanDist 1 u x` reduces to
`AlgebraicGeometry.sqEuclideanDist u x`. -/
@[grind =]
theorem weightedSqEuclideanDist_one (u x : ι → R) :
    weightedSqEuclideanDist (1 : ι → R) u x = sqEuclideanDist u x := by
  rw [weightedSqEuclideanDist_def, sqEuclideanDist_def]; simp
/-- The weighted squared Euclidean distance from a point to itself is `0`. -/
@[grind =]
theorem weightedSqEuclideanDist_self (w u : ι → R) : weightedSqEuclideanDist w u u = 0 := by
  rw [weightedSqEuclideanDist_def]; simp

/-- Symmetry of `weightedSqEuclideanDist` in the two point arguments `u` and `x`. -/
theorem weightedSqEuclideanDist_comm (w u x : ι → R) :
    weightedSqEuclideanDist w u x = weightedSqEuclideanDist w x u := by
  simp only [weightedSqEuclideanDist_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic directional expansion of `weightedSqEuclideanDist w u (x + t • v)` along
`x + t • v`. -/
theorem weightedSqEuclideanDist_add_smul (w u x v : ι → R) (t : R) :
    weightedSqEuclideanDist w u (x + t • v) =
      weightedSqEuclideanDist w u x +
        2 * t * (∑ i : ι, w i * (x i - u i) * v i) + t ^ 2 * (∑ i : ι, w i * v i ^ 2) := by
  simp only [weightedSqEuclideanDist_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end WeightedSqEuclideanDist

section WeightedSqEuclideanDistOrder
variable {R ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι]

/-- Over a linearly ordered commutative ring, `weightedSqEuclideanDist w u x` is nonnegative
whenever all weights `w i` are nonnegative. -/
theorem weightedSqEuclideanDist_nonneg {w u x : ι → R} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ weightedSqEuclideanDist w u x := by
  rw [weightedSqEuclideanDist_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Over a linearly ordered commutative ring, if all weights `w i` are strictly positive, then
`weightedSqEuclideanDist w u x = 0` if and only if `x = u`. -/
theorem weightedSqEuclideanDist_eq_zero_iff {w u x : ι → R} (hw : ∀ i, 0 < w i) :
    weightedSqEuclideanDist w u x = 0 ↔ x = u := by
  constructor
  · intro h0
    rw [weightedSqEuclideanDist_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _))] at h0
    ext i
    have hi := mul_eq_zero.mp (h0 i (Finset.mem_univ i))
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hi.resolve_left (hw i).ne'))
  · rintro rfl; exact weightedSqEuclideanDist_self w x

end WeightedSqEuclideanDistOrder

/-! ### Part 2: Polynomial distance objectives, minors rank, singular ideal, and critical ideal -/

section DistancePolynomials
variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The weighted squared Euclidean distance polynomial `∑ i, C (w i) * (X i - C (u i)) ^ 2` in
`MvPolynomial ι R`. -/
noncomputable def weightedSqDistPoly (w u : ι → R) : MvPolynomial ι R :=
  ∑ i : ι, C (w i) * (X i - C (u i)) ^ 2
/-- Definitional expansion of `weightedSqDistPoly`. -/
theorem weightedSqDistPoly_def (w u : ι → R) :
    weightedSqDistPoly w u = ∑ i : ι, C (w i) * (X i - C (u i)) ^ 2 := rfl
/-- The unit-weight squared Euclidean distance polynomial `weightedSqDistPoly 1 u` in
`MvPolynomial ι R`. -/
noncomputable def unitSqDistPoly (u : ι → R) : MvPolynomial ι R := weightedSqDistPoly 1 u
/-- Definitional expansion of `unitSqDistPoly`. -/
theorem unitSqDistPoly_def (u : ι → R) : unitSqDistPoly u = weightedSqDistPoly 1 u := rfl
/-- Setting unit weights `1` in `weightedSqDistPoly` recovers `unitSqDistPoly`. -/
@[simp]
theorem weightedSqDistPoly_one (u : ι → R) :
    weightedSqDistPoly (1 : ι → R) u = unitSqDistPoly u := rfl
/-- Evaluating `weightedSqDistPoly w u` at `x` yields `weightedSqEuclideanDist w u x`. -/
@[simp, grind =]
theorem eval_weightedSqDistPoly (w u x : ι → R) :
    eval x (weightedSqDistPoly w u) = weightedSqEuclideanDist w u x := by
  simp [weightedSqDistPoly_def]
/-- Evaluating `unitSqDistPoly u` at `x` returns `AlgebraicGeometry.sqEuclideanDist u x`. -/
@[simp, grind =]
theorem eval_unitSqDistPoly (u x : ι → R) :
    eval x (unitSqDistPoly u) = sqEuclideanDist u x := by
  simp [unitSqDistPoly_def, weightedSqDistPoly_def]

/-- Partial derivative of `weightedSqDistPoly w u` with respect to `X i`. -/
@[simp, grind =]
theorem pderiv_weightedSqDistPoly (w u : ι → R) (i : ι) :
    pderiv i (weightedSqDistPoly w u) = 2 * C (w i) * (X i - C (u i)) := by
  classical
  rw [weightedSqDistPoly_def, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow, map_sub, pderiv_X_self,
      pderiv_C, sub_zero]
    simp only [Nat.cast_ofNat, mul_one]; ring
  · intro j _ hji
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow, map_sub, pderiv_X,
      Pi.single_eq_of_ne hji, pderiv_C, sub_zero, mul_zero, mul_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- Partial derivative of `unitSqDistPoly u` with respect to `X i`. -/
@[simp, grind =]
theorem pderiv_unitSqDistPoly (u : ι → R) (i : ι) :
    pderiv i (unitSqDistPoly u) = 2 * (X i - C (u i)) := by
  rw [unitSqDistPoly_def, pderiv_weightedSqDistPoly, Pi.one_apply, map_one, mul_one]

end DistancePolynomials

section MinorsRankCriterion

/-- Over a field `K`, a point `x : σ → K` lies in the zero locus of the `p × p` minors ideal of
`A : Matrix m σ (MvPolynomial σ K)` if and only if `(A.map (eval x)).rank < p`. -/
theorem mem_zeroLocus_minorsIdeal_range_iff_rank_lt {K m σ : Type*} [Field K] [Finite m]
    [Fintype σ] (A : Matrix m σ (MvPolynomial σ K)) (p : ℕ) (x : σ → K) :
    x ∈ zeroLocus K ((LinearMap.range A.mulVecLin).minorsIdeal p) ↔
      (A.map (eval x)).rank < p := by
  classical
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix, zeroLocus_span, Set.mem_ofPred_eq]
  have heval_det : ∀ (r : Fin p → m) (c : Fin p → σ),
      aeval x (A.submatrix r c).det = ((A.map (eval x)).submatrix r c).det := fun r c ↦ by
    rw [aeval_eq_eval, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map]
  constructor
  · intro h; by_contra hnot
    rw [not_lt, Matrix.le_rank_iff_exists_det_submatrix_ne_zero] at hnot
    obtain ⟨r, c, hdet⟩ := hnot
    exact hdet ((heval_det r c).symm ▸ h _ ⟨(r, c), rfl⟩)
  · rintro hlt _ ⟨⟨r, c⟩, rfl⟩
    rw [heval_det]
    by_cases hr : Function.Injective r
    · by_cases hc : Function.Injective c
      · by_contra hne
        exact hlt.not_ge
          (Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨⟨r, hr⟩, ⟨c, hc⟩, hne⟩)
      · rw [Function.Injective] at hc; push Not at hc
        obtain ⟨j₁, j₂, hj, hne⟩ := hc
        exact Matrix.det_zero_of_column_eq hne fun i ↦ by simp [hj]
    · rw [Function.Injective] at hr; push Not at hr
      obtain ⟨i₁, i₂, hi, hne⟩ := hr
      exact Matrix.det_zero_of_row_eq hne (funext fun j ↦ by simp [hi])

end MinorsRankCriterion

section JacobiSingularIdeal

/-- The Jacobian singular ideal `I_X + minors_c(J(f))` of a polynomial family
`f : ι → MvPolynomial σ R` at codimension `c`. -/
noncomputable def jacobiSingularIdeal {R σ ι : Type*} [CommRing R] [Fintype σ]
    (f : ι → MvPolynomial σ R) (c : ℕ) : Ideal (MvPolynomial σ R) :=
  Ideal.span (Set.range f) ⊔ (LinearMap.range (jacobianMatrix f).mulVecLin).minorsIdeal c
/-- Definitional expansion of `jacobiSingularIdeal`. -/
theorem jacobiSingularIdeal_def {R σ ι : Type*} [CommRing R] [Fintype σ]
    (f : ι → MvPolynomial σ R) (c : ℕ) :
    jacobiSingularIdeal f c =
      Ideal.span (Set.range f) ⊔ (LinearMap.range (jacobianMatrix f).mulVecLin).minorsIdeal c :=
  rfl
/-- The defining ideal `Ideal.span (Set.range f)` is contained in `jacobiSingularIdeal f c`. -/
theorem le_jacobiSingularIdeal {R σ ι : Type*} [CommRing R] [Fintype σ]
    (f : ι → MvPolynomial σ R) (c : ℕ) :
    Ideal.span (Set.range f) ≤ jacobiSingularIdeal f c := le_sup_left

/-- Explicit determinant-generator form of `jacobiSingularIdeal`. -/
theorem jacobiSingularIdeal_eq_sup_span_det_submatrix {R σ ι : Type*} [CommRing R] [Fintype σ]
    [Finite ι] (f : ι → MvPolynomial σ R) (c : ℕ) :
    jacobiSingularIdeal f c =
      Ideal.span (Set.range f) ⊔
        Ideal.span (Set.range fun rc : (Fin c → ι) × (Fin c → σ) ↦
          ((jacobianMatrix f).submatrix rc.1 rc.2).det) := by
  rw [jacobiSingularIdeal_def, Matrix.minorsIdeal_range_eq_span_det_submatrix]

/-- Over a field `K`, a point `x : σ → K` lies in the zero locus of `jacobiSingularIdeal f c` if
and only if `x ∈ zeroLocus K (Ideal.span (Set.range f))` and
`(TauCeti.jacobiMatrixAt f x).rank < c`. -/
theorem mem_zeroLocus_jacobiSingularIdeal_iff {K σ ι : Type*} [Field K] [Fintype σ] [Finite ι]
    (f : ι → MvPolynomial σ K) (c : ℕ) (x : σ → K) :
    x ∈ zeroLocus K (jacobiSingularIdeal f c) ↔
      x ∈ zeroLocus K (Ideal.span (Set.range f)) ∧ (TauCeti.jacobiMatrixAt f x).rank < c := by
  rw [jacobiSingularIdeal_def, zeroLocus_sup, Set.mem_inter_iff,
    mem_zeroLocus_minorsIdeal_range_iff_rank_lt, map_eval_jacobianMatrix]

/-- When `(TauCeti.jacobiMatrixAt f y).rank ≤ c` holds on `zeroLocus K (Ideal.span (Set.range f))`,
the nonsingular locus
`zeroLocus K (Ideal.span (Set.range f)) \ zeroLocus K (jacobiSingularIdeal f c)`
consists precisely of points where `(TauCeti.jacobiMatrixAt f x).rank = c`. -/
theorem mem_zeroLocus_sdiff_jacobiSingularIdeal_iff_of_rank_le {K σ ι : Type*} [Field K]
    [Fintype σ] [Finite ι] {f : ι → MvPolynomial σ K} {c : ℕ}
    (hrank : ∀ y ∈ zeroLocus K (Ideal.span (Set.range f)), (TauCeti.jacobiMatrixAt f y).rank ≤ c)
    {x : σ → K} :
    x ∈ zeroLocus K (Ideal.span (Set.range f)) \ zeroLocus K (jacobiSingularIdeal f c) ↔
      x ∈ zeroLocus K (Ideal.span (Set.range f)) ∧ (TauCeti.jacobiMatrixAt f x).rank = c := by
  rw [Set.mem_sdiff, mem_zeroLocus_jacobiSingularIdeal_iff]
  refine ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, le_antisymm (hrank x hx) (by_contra fun hlt ↦
    hnot ⟨hx, not_le.mp hlt⟩)⟩, fun ⟨hx, hrank_eq⟩ ↦ ⟨hx, fun ⟨_, hlt⟩ ↦ (hrank_eq ▸ hlt).false⟩⟩

/-- Prime-height specialization of Jacobian regularity: over a perfect field `K`, if
`Ideal.span (Set.range f)` is prime, then at every `x ∈ zeroLocus K (Ideal.span (Set.range f))`
the evaluated Jacobian rank `(TauCeti.jacobiMatrixAt f x).rank` is at most
`(Ideal.span (Set.range f)).height`. -/
theorem rank_jacobiMatrixAt_le_height {K σ ι : Type*} [Field K] [PerfectField K] [Fintype σ]
    [Finite ι] (f : ι → MvPolynomial σ K) [(Ideal.span (Set.range f)).IsPrime] {x : σ → K}
    (hx : x ∈ zeroLocus K (Ideal.span (Set.range f))) :
    ((TauCeti.jacobiMatrixAt f x).rank : ℕ∞) ≤ (Ideal.span (Set.range f)).height := by
  let J := Ideal.span (Set.range f)
  let p := pointVanishingIdeal x
  have hp_prime : p.IsPrime := (isMaximal_pointVanishingIdeal x).isPrime
  have hJp : J ≤ p := fun g hg ↦ by rw [mem_pointVanishingIdeal_iff, ← aeval_eq_eval]; exact hx g hg
  let φ : p.ResidueField →+* K := Ideal.ResidueField.lift p (eval x)
    (fun g hg ↦ by simpa [p] using hg) (fun g hg ↦ isUnit_iff_ne_zero.mpr (by simpa [p] using hg))
  have hmap : (jacobianMatrixOver p.ResidueField f).map φ = TauCeti.jacobiMatrixAt f x := by
    ext i j
    rw [Matrix.map_apply, jacobianMatrixOver_apply, TauCeti.jacobiMatrixAt_apply]
    exact Ideal.ResidueField.lift_algebraMap p _ _ _ _
  have hrank_eq : (TauCeti.jacobiMatrixAt f x).rank =
      (jacobianMatrixOver p.ResidueField f).rank := by rw [← hmap, Matrix.rank_map]
  have hbound := rank_jacobianMatrixOver_le_height p f hJp hJp rfl
  have hdisj : Disjoint (p.primeCompl : Set (MvPolynomial σ K)) (J : Set (MvPolynomial σ K)) :=
    Set.disjoint_left.mpr fun g hg_compl hg_J ↦ hg_compl (hJp hg_J)
  have hht_eq :
      (J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))).height = J.height :=
    IsLocalization.height_map_of_disjoint p.primeCompl J hdisj
  rwa [hrank_eq, ← hht_eq]

/-- Natural-number height specialization of `rank_jacobiMatrixAt_le_height`: over a perfect field
`K` on finitely many variables `σ`, if `Ideal.span (Set.range f)` is prime, then
`(TauCeti.jacobiMatrixAt f x).rank ≤ (Ideal.span (Set.range f)).height.toNat` for all
`x ∈ zeroLocus K (Ideal.span (Set.range f))`. -/
theorem rank_jacobiMatrixAt_le_height_toNat {K σ ι : Type*} [Field K] [PerfectField K] [Fintype σ]
    [Finite ι] (f : ι → MvPolynomial σ K) [(Ideal.span (Set.range f)).IsPrime] {x : σ → K}
    (hx : x ∈ zeroLocus K (Ideal.span (Set.range f))) :
    (TauCeti.jacobiMatrixAt f x).rank ≤ (Ideal.span (Set.range f)).height.toNat := by
  have hle := rank_jacobiMatrixAt_le_height f hx
  obtain ⟨c, hc⟩ :=
    ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := Ideal.span (Set.range f)))
  rw [← hc, ENat.toNat_natCast]
  rw [← hc] at hle
  exact Nat.cast_le.mp hle

end JacobiSingularIdeal

section AugmentedJacobianAndCriticalIdeal

/-- The `(k + 1) × n` augmented Jacobian matrix obtained by placing the weighted gradient row
`j ↦ C (w j) * (X j - C (u j))` above the Jacobian rows `i ↦ fun j ↦ pderiv j (f i)`. -/
noncomputable def augmentedJacobian {R : Type*} {k n : ℕ} [CommRing R]
    (f : Fin k → MvPolynomial (Fin n) R) (u w : Fin n → R) :
    Matrix (Fin (k + 1)) (Fin n) (MvPolynomial (Fin n) R) :=
  Matrix.of (Fin.cases (fun j ↦ C (w j) * (X j - C (u j))) (fun i j ↦ pderiv j (f i)))
/-- Definitional expansion of `augmentedJacobian`. -/
theorem augmentedJacobian_def {R : Type*} {k n : ℕ} [CommRing R]
    (f : Fin k → MvPolynomial (Fin n) R) (u w : Fin n → R) :
    augmentedJacobian f u w =
      Matrix.of (Fin.cases (fun j ↦ C (w j) * (X j - C (u j))) (fun i j ↦ pderiv j (f i))) := rfl
/-- Row `0` of `augmentedJacobian f u w` is `fun j ↦ C (w j) * (X j - C (u j))`. -/
@[simp, grind =]
theorem augmentedJacobian_zero {R : Type*} {k n : ℕ} [CommRing R]
    (f : Fin k → MvPolynomial (Fin n) R) (u w : Fin n → R) :
    augmentedJacobian f u w 0 = fun j ↦ C (w j) * (X j - C (u j)) := rfl
/-- Row `i.succ` of `augmentedJacobian f u w` is `fun j ↦ pderiv j (f i)`. -/
@[simp, grind =]
theorem augmentedJacobian_succ {R : Type*} {k n : ℕ} [CommRing R]
    (f : Fin k → MvPolynomial (Fin n) R) (u w : Fin n → R) (i : Fin k) :
    augmentedJacobian f u w i.succ = fun j ↦ pderiv j (f i) := rfl
/-- Evaluating row `0` of `augmentedJacobian f u w` at `x` yields `fun j ↦ w j * (x j - u j)`. -/
@[simp]
theorem map_eval_augmentedJacobian_zero {R : Type*} {k n : ℕ} [CommRing R]
    (f : Fin k → MvPolynomial (Fin n) R) (u w x : Fin n → R) :
    (augmentedJacobian f u w).map (eval x) 0 = fun j ↦ w j * (x j - u j) := by ext j; simp
/-- Evaluating row `i.succ` of `augmentedJacobian f u w` at `x` yields
`fun j ↦ eval x (pderiv j (f i))`. -/
@[simp]
theorem map_eval_augmentedJacobian_succ {R : Type*} {k n : ℕ} [CommRing R]
    (f : Fin k → MvPolynomial (Fin n) R) (u w x : Fin n → R) (i : Fin k) :
    (augmentedJacobian f u w).map (eval x) i.succ = fun j ↦ eval x (pderiv j (f i)) := rfl

/-- The weighted critical ideal obtained by saturating
`Ideal.span (Set.range f) ⊔ minors_{c + 1}(augmentedJacobian f u w)` by `jacobiSingularIdeal f c`.
-/
noncomputable def weightedCriticalIdeal {R : Type*} {k n : ℕ} [CommRing R]
    (f : Fin k → MvPolynomial (Fin n) R) (c : ℕ) (u w : Fin n → R) :
    Ideal (MvPolynomial (Fin n) R) :=
  (Ideal.span (Set.range f) ⊔
      (LinearMap.range (augmentedJacobian f u w).mulVecLin).minorsIdeal (c + 1)).idealSaturation
    (jacobiSingularIdeal f c)
/-- Definitional expansion of `weightedCriticalIdeal`. -/
theorem weightedCriticalIdeal_def {R : Type*} {k n : ℕ} [CommRing R]
    (f : Fin k → MvPolynomial (Fin n) R) (c : ℕ) (u w : Fin n → R) :
    weightedCriticalIdeal f c u w =
      (Ideal.span (Set.range f) ⊔
          (LinearMap.range (augmentedJacobian f u w).mulVecLin).minorsIdeal (c + 1)).idealSaturation
        (jacobiSingularIdeal f c) := rfl
/-- The unit-weight critical ideal `weightedCriticalIdeal f c u 1`. -/
noncomputable def unitCriticalIdeal {R : Type*} {k n : ℕ} [CommRing R]
    (f : Fin k → MvPolynomial (Fin n) R) (c : ℕ) (u : Fin n → R) :
    Ideal (MvPolynomial (Fin n) R) := weightedCriticalIdeal f c u 1
/-- Definitional expansion of `unitCriticalIdeal`. -/
theorem unitCriticalIdeal_def {R : Type*} {k n : ℕ} [CommRing R]
    (f : Fin k → MvPolynomial (Fin n) R) (c : ℕ) (u : Fin n → R) :
    unitCriticalIdeal f c u = weightedCriticalIdeal f c u 1 := rfl
/-- Setting unit weights `1` in `weightedCriticalIdeal` recovers `unitCriticalIdeal`. -/
@[simp]
theorem weightedCriticalIdeal_one {R : Type*} {k n : ℕ} [CommRing R]
    (f : Fin k → MvPolynomial (Fin n) R) (c : ℕ) (u : Fin n → R) :
    weightedCriticalIdeal f c u 1 = unitCriticalIdeal f c u := rfl

end AugmentedJacobianAndCriticalIdeal

end Papers.arxiv_2607_13277
