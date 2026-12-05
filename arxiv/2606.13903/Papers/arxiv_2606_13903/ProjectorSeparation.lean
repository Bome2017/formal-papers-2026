module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreyhaan Sarkar, "Degree-Four
   Vector-Coordinate SoS Cannot Detect the MUB Upper Bound", arXiv:2606.13903,
   https://arxiv.org/abs/2606.13903. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13903.VectorSystem
public import Papers.arxiv_2606_13903.PseudoExpectation
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Separation from Projector-Coordinate Degree Four

This module formalizes the centered rank-one Hermitian projector embedding into the real Hilbert
space of traceless Hermitian matrices and the degree-four Sum-of-Squares (SoS) refutation of the
centered projector-coordinate Gram system whenever `m > d + 1` (with `2 ≤ d`).

1. **Centered Hermitian projectors and traceless Hermitian space**: `centeredProjector`,
   `centeredProjectorHerm`, `hermTraceLM`, and `tracelessHermSubmodule`, with dimension
   `d ^ 2 - 1` (`finrank_tracelessHermSubmodule`), Hilbert–Schmidt Gram identity
   `inner_centeredProjectorHerm_of_isMUBSystem`, and orthonormal coordinate extraction
   `mubCenteredGramCoords`.
2. **Centered projector-coordinate Gram polynomial system**: `ProjIdx`, `projVar`,
   `centeredGramTarget`, `centeredGramPoly`, `centeredGramEqSet`, evaluation lemmas, and quadratic
   degree bound `totalDegree_centeredGramPoly_le`.
3. **Degree-four SoS refutation and MUB upper bound**: `projector_degree4_sos_refutation` and
   `le_add_one_of_not_hasDegreeFourEqRefutation`, together with the direct implication from a
   genuine MUB vector system to `m ≤ d + 1`.

## Main declarations

- `Papers.arxiv_2606_13903.centeredProjector`,
  `Papers.arxiv_2606_13903.centeredProjectorHerm`,
  `Papers.arxiv_2606_13903.hermTraceLM`,
  `Papers.arxiv_2606_13903.tracelessHermSubmodule`,
  `Papers.arxiv_2606_13903.finrank_tracelessHermSubmodule`.
- `Papers.arxiv_2606_13903.centeredGramTarget`,
  `Papers.arxiv_2606_13903.inner_centeredProjectorHerm_of_isMUBSystem`,
  `Papers.arxiv_2606_13903.mubCenteredGramCoords`.
- `Papers.arxiv_2606_13903.ProjIdx`, `Papers.arxiv_2606_13903.projVar`,
  `Papers.arxiv_2606_13903.centeredGramPoly`,
  `Papers.arxiv_2606_13903.centeredGramEqSet`,
  `Papers.arxiv_2606_13903.totalDegree_centeredGramPoly_le`.
- `Papers.arxiv_2606_13903.projector_degree4_sos_refutation`,
  `Papers.arxiv_2606_13903.le_add_one_of_not_hasDegreeFourEqRefutation`.

## Source correspondence

Formalizes Section 8 ("A separation from projector-coordinate degree four", lines 487–605) of
Shreyhaan Sarkar, "Degree-Four Vector-Coordinate SoS Cannot Detect the MUB Upper Bound"
(`arXiv:2606.13903`), including the centered Gram system `\eqref{eq:centered-projector-gram}` and
the degree-four SoS refutation proving `m ≤ d + 1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_13903

open scoped Matrix

/-! ### Centered Hermitian projectors and traceless Hermitian space -/

/-- Centered rank-one Hermitian matrix `Q(x) = P(x) - (1 / d) I`, where `P(x)` is the
rank-one Hermitian projector `TauCeti.rankOneHermitianProjector x`. -/
def centeredProjector (d : ℕ) (x : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  TauCeti.rankOneHermitianProjector x - (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- Definitional unfolding of `centeredProjector`. -/
theorem centeredProjector_def (d : ℕ) (x : Fin d → ℂ) :
    centeredProjector d x =
      TauCeti.rankOneHermitianProjector x - (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := rfl

/-- Entrywise evaluation of `centeredProjector`. -/
@[simp, grind =]
theorem centeredProjector_apply (d : ℕ) (x : Fin d → ℂ) (i j : Fin d) :
    centeredProjector d x i j =
      TauCeti.rankOneHermitianProjector x i j - if i = j then 1 / (d : ℂ) else 0 := by
  simp [centeredProjector, Matrix.one_apply]

/-- Every centered projector `centeredProjector d x` is Hermitian. -/
theorem isHermitian_centeredProjector (d : ℕ) (x : Fin d → ℂ) :
    (centeredProjector d x).IsHermitian := by
  have h1 : (TauCeti.rankOneHermitianProjector x).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (TauCeti.isSelfAdjoint_rankOneHermitianProjector x)
  have h2 : ((1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  exact h1.sub h2

/-- When `1 ≤ d` and `star x ⬝ᵥ x ≠ 0`, `centeredProjector d x` has trace zero. -/
theorem trace_centeredProjector {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℂ} (hx : star x ⬝ᵥ x ≠ 0) :
    (centeredProjector d x).trace = 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [centeredProjector_def, Matrix.trace_sub, TauCeti.trace_rankOneHermitianProjector hx,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, one_div_mul_cancel hd_ne,
    sub_self]

/-- Centered rank-one projector bundled as an element of the Hermitian Frobenius space
`Matrix.HermFrobenius (Fin d)`. -/
def centeredProjectorHerm (d : ℕ) (x : Fin d → ℂ) : Matrix.HermFrobenius (Fin d) :=
  Matrix.HermFrobenius.ofIsHermitian (centeredProjector d x) (isHermitian_centeredProjector d x)

/-- Underlying matrix of `centeredProjectorHerm d x`. -/
@[simp, grind =]
theorem toMatrix_centeredProjectorHerm (d : ℕ) (x : Fin d → ℂ) :
    (centeredProjectorHerm d x).toMatrix = centeredProjector d x := rfl

/-- The `ℝ`-linear real trace map `X ↦ Re(Tr(X))` on `Matrix.HermFrobenius (Fin d)`. -/
def hermTraceLM (d : ℕ) : Matrix.HermFrobenius (Fin d) →ₗ[ℝ] ℝ where
  toFun X := X.toMatrix.trace.re
  map_add' X Y := by simp [Matrix.trace_add]
  map_smul' r X := by simp [Matrix.trace_smul, Complex.real_smul]

/-- Evaluates `hermTraceLM d` on `X`. -/
@[simp, grind =]
theorem hermTraceLM_apply (d : ℕ) (X : Matrix.HermFrobenius (Fin d)) :
    hermTraceLM d X = X.toMatrix.trace.re := rfl

/-- The real Hilbert subspace `Herm₀(d)` of traceless complex Hermitian `d × d` matrices. -/
def tracelessHermSubmodule (d : ℕ) : Submodule ℝ (Matrix.HermFrobenius (Fin d)) :=
  LinearMap.ker (hermTraceLM d)

/-- Definitional unfolding of `tracelessHermSubmodule`. -/
theorem tracelessHermSubmodule_def (d : ℕ) :
    tracelessHermSubmodule d = LinearMap.ker (hermTraceLM d) := rfl

/-- Membership characterization for `tracelessHermSubmodule d`. -/
@[simp, grind =]
theorem mem_tracelessHermSubmodule_iff {d : ℕ} {X : Matrix.HermFrobenius (Fin d)} :
    X ∈ tracelessHermSubmodule d ↔ X.toMatrix.trace.re = 0 := Iff.rfl

/-- Every element of `tracelessHermSubmodule d` has zero complex trace (not merely zero real part).
-/
theorem trace_eq_zero_of_mem_tracelessHermSubmodule {d : ℕ} {X : Matrix.HermFrobenius (Fin d)}
    (hX : X ∈ tracelessHermSubmodule d) : X.toMatrix.trace = 0 := by
  have hstar : star X.toMatrix.trace = X.toMatrix.trace := by
    rw [← Matrix.trace_conjTranspose, X.conjTranspose_toMatrix]
  have him : X.toMatrix.trace.im = 0 :=
    (Complex.im_eq_zero_iff_isSelfAdjoint X.toMatrix.trace).mpr hstar
  exact Complex.ext (mem_tracelessHermSubmodule_iff.mp hX) him

/-- When `1 ≤ d` and `star x ⬝ᵥ x ≠ 0`, `centeredProjectorHerm d x` belongs to `Herm₀(d)`. -/
theorem centeredProjectorHerm_mem_tracelessHermSubmodule {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℂ}
    (hx : star x ⬝ᵥ x ≠ 0) :
    centeredProjectorHerm d x ∈ tracelessHermSubmodule d := by
  rw [mem_tracelessHermSubmodule_iff, toMatrix_centeredProjectorHerm,
    trace_centeredProjector hd hx, Complex.zero_re]

private def hermEquivSelfAdjoint (d : ℕ) :
    Matrix.HermFrobenius (Fin d) ≃ₗ[ℝ] selfAdjoint (Matrix (Fin d) (Fin d) ℂ) where
  toFun X := ⟨X.toMatrix, Matrix.isHermitian_iff_isSelfAdjoint.mp X.isHermitian_toMatrix⟩
  invFun A := Matrix.HermFrobenius.ofIsHermitian A.1 (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2)
  left_inv _ := by ext i j; rfl
  right_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
  map_add' _ _ := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
  map_smul' r X := Subtype.ext (by ext i j; simp)

private def selfAdjointEquivSkewAdjoint (d : ℕ) :
    selfAdjoint (Matrix (Fin d) (Fin d) ℂ) ≃ₗ[ℝ] skewAdjoint (Matrix (Fin d) (Fin d) ℂ) where
  toFun A :=
    ⟨Complex.I • (A : Matrix (Fin d) (Fin d) ℂ),
      IsSelfAdjoint.smul_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (by simp)) A.2⟩
  invFun B :=
    ⟨(-Complex.I) • (B : Matrix (Fin d) (Fin d) ℂ),
      isSelfAdjoint_smul_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (by simp)) B.2⟩
  left_inv A := Subtype.ext <| by
    ext i j
    change (-Complex.I) * (Complex.I * (A : Matrix (Fin d) (Fin d) ℂ) i j) = _
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  right_inv B := Subtype.ext <| by
    ext i j
    change Complex.I * ((-Complex.I) * (B : Matrix (Fin d) (Fin d) ℂ) i j) = _
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  map_add' _ _ := Subtype.ext <| by ext i j; simp [mul_add]
  map_smul' r A := Subtype.ext <| by
    ext i j
    simp [Complex.real_smul]
    ring

private theorem finrank_hermFrobenius (d : ℕ) :
    Module.finrank ℝ (Matrix.HermFrobenius (Fin d)) = d ^ 2 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let e1 := hermEquivSelfAdjoint d
  let e2 := selfAdjointEquivSkewAdjoint d
  let e := StarModule.decomposeProdAdjoint ℝ (Matrix (Fin d) (Fin d) ℂ)
  have _ : Module.Finite ℝ (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :=
    FiniteDimensional.of_injective e1.symm.toLinearMap e1.symm.injective
  have _ : Module.Finite ℝ (skewAdjoint (Matrix (Fin d) (Fin d) ℂ)) :=
    FiniteDimensional.of_injective (e1.trans e2).symm.toLinearMap (e1.trans e2).symm.injective
  have hC : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  have hmat : Module.finrank ℝ (Matrix (Fin d) (Fin d) ℂ) = 2 * d ^ 2 := by
    rw [Module.finrank_matrix ℝ ℂ (Fin d) (Fin d), Fintype.card_fin, hC]
    ring
  have hsplit : Module.finrank ℝ (Matrix (Fin d) (Fin d) ℂ) =
      2 * Module.finrank ℝ (Matrix.HermFrobenius (Fin d)) := by
    rw [e.finrank_eq, Module.finrank_prod, ← e1.finrank_eq, ← (e1.trans e2).finrank_eq, two_mul]
  omega

/-- The real Hilbert space `Herm₀(d)` of traceless Hermitian `d × d` matrices has real
dimension `d ^ 2 - 1` whenever `1 ≤ d`. -/
theorem finrank_tracelessHermSubmodule {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank ℝ (tracelessHermSubmodule d) = d ^ 2 - 1 := by
  have hsurj : Function.Surjective (hermTraceLM d) := by
    intro t
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let A : Matrix (Fin d) (Fin d) ℂ := ((t / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
    have hA : A.IsHermitian := by
      ext i j
      simp only [A, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    refine ⟨Matrix.HermFrobenius.ofIsHermitian A hA, ?_⟩
    simp only [hermTraceLM_apply, Matrix.HermFrobenius.toMatrix_ofIsHermitian, A, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    exact div_mul_cancel₀ t hd_ne
  have hrange : Module.finrank ℝ (LinearMap.range (hermTraceLM d)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hrn := (hermTraceLM d).finrank_range_add_finrank_ker
  rw [hrange, finrank_hermFrobenius d, ← tracelessHermSubmodule_def] at hrn
  omega

/-! ### Centered Gram target and MUB Hilbert–Schmidt inner products -/

/-- Target centered Gram entry `δ_{kℓ} (δ_{ij} - 1 / d)`. -/
def centeredGramTarget {m : ℕ} (d : ℕ) (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) : ℝ :=
  if k = ℓ then (if i = j then 1 else 0) - 1 / (d : ℝ) else 0

/-- Definitional unfolding of `centeredGramTarget`. -/
theorem centeredGramTarget_def {m : ℕ} (d : ℕ) (k : Fin m) (i : Fin d) (ℓ : Fin m)
    (j : Fin d) :
    centeredGramTarget d k i ℓ j =
      if k = ℓ then (if i = j then 1 else 0) - 1 / (d : ℝ) else 0 := rfl

/-- Hilbert–Schmidt inner product of centered rank-one projectors of arbitrary unit vectors
`x, y ∈ ℂ^d` equals `|⟨x, y⟩|² - 1 / d`. -/
theorem inner_centeredProjectorHerm_eq {d : ℕ} (hd : 1 ≤ d) {x y : Fin d → ℂ}
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    inner ℝ (centeredProjectorHerm d x) (centeredProjectorHerm d y) =
      Complex.normSq (star x ⬝ᵥ y) - 1 / (d : ℝ) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx_ne : star x ⬝ᵥ x ≠ 0 := hx ▸ one_ne_zero
  have hy_ne : star y ⬝ᵥ y ≠ 0 := hy ▸ one_ne_zero
  let Px := TauCeti.rankOneHermitianProjector x
  let Py := TauCeti.rankOneHermitianProjector y
  have hPx : Px = Matrix.vecMulVec x (star x) := by
    simp [Px, TauCeti.rankOneHermitianProjector_def, hx]
  have hPy : Py = Matrix.vecMulVec y (star y) := by
    simp [Py, TauCeti.rankOneHermitianProjector_def, hy]
  have hPxy : (Px * Py).trace = (Complex.normSq (star x ⬝ᵥ y) : ℂ) := by
    rw [hPx, hPy, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
      dotProduct_smul, smul_eq_mul]
    have hconj : x ⬝ᵥ star y = star (star x ⬝ᵥ y) := by
      simp [dotProduct, mul_comm]
    rw [hconj, Complex.star_def, Complex.mul_conj]
  have hprod : centeredProjector d x * centeredProjector d y =
      Px * Py - (1 / (d : ℂ)) • Px - (1 / (d : ℂ)) • Py +
        ((1 / (d : ℂ)) * (1 / (d : ℂ))) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    simp only [centeredProjector, Px, Py]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    abel
  have htr : (centeredProjector d x * centeredProjector d y).trace =
      (Complex.normSq (star x ⬝ᵥ y) : ℂ) - 1 / (d : ℂ) := by
    rw [hprod, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, hPxy,
      TauCeti.trace_rankOneHermitianProjector hx_ne,
      TauCeti.trace_rankOneHermitianProjector hy_ne, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, mul_one]
    field_simp
    ring
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_centeredProjectorHerm,
    toMatrix_centeredProjectorHerm, htr]
  simp [Complex.sub_re, Complex.ofReal_re]

/-- Hilbert–Schmidt Gram identity for centered projectors of a mutually unbiased basis system. -/
theorem inner_centeredProjectorHerm_of_isMUBSystem {m d : ℕ} (hd : 1 ≤ d)
    {v : Fin m → Fin d → Fin d → ℂ} (hv : IsMUBSystem v)
    (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    inner ℝ (centeredProjectorHerm d (v k i)) (centeredProjectorHerm d (v ℓ j)) =
      centeredGramTarget d k i ℓ j := by
  have hki : star (v k i) ⬝ᵥ v k i = 1 := by simpa using hv.1 k i i
  have hlj : star (v ℓ j) ⬝ᵥ v ℓ j = 1 := by simpa using hv.1 ℓ j j
  rw [inner_centeredProjectorHerm_eq hd hki hlj, centeredGramTarget_def]
  by_cases hkℓ : k = ℓ
  · subst hkℓ
    have hdot : star (v k i) ⬝ᵥ v k j = if i = j then 1 else 0 := hv.1 k i j
    rw [hdot]
    by_cases hij : i = j <;> simp [hij]
  · simp [hkℓ, hv.2 k ℓ hkℓ i j]

/-- Orthonormal basis of `tracelessHermSubmodule d` indexed by `Fin (d ^ 2 - 1)` for `1 ≤ d`. -/
@[no_expose] def tracelessHermOrthonormalBasis {d : ℕ} (hd : 1 ≤ d) :
    OrthonormalBasis (Fin (d ^ 2 - 1)) ℝ (tracelessHermSubmodule d) :=
  (stdOrthonormalBasis ℝ (tracelessHermSubmodule d)).reindex
    (finCongr (finrank_tracelessHermSubmodule hd))

/-- Orthonormal coordinate extraction for centered projectors of a vector family `v` in
`Herm₀(d) ≃ ℝ^(d^2 - 1)`. -/
@[no_expose] def mubCenteredGramCoords {m d : ℕ} (hd : 1 ≤ d)
    (v : Fin m → Fin d → Fin d → ℂ) :
    Fin m → Fin d → Fin (d ^ 2 - 1) → ℝ :=
  fun k i r ↦
    inner ℝ (centeredProjectorHerm d (v k i))
      ((tracelessHermOrthonormalBasis hd r : tracelessHermSubmodule d) :
        Matrix.HermFrobenius (Fin d))

/-- The extracted coordinates `mubCenteredGramCoords` satisfy the exact centered Gram
inner-product equations for any `IsMUBSystem v`. -/
theorem sum_mul_mubCenteredGramCoords {m d : ℕ} (hd : 1 ≤ d)
    {v : Fin m → Fin d → Fin d → ℂ} (hv : IsMUBSystem v)
    (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    (∑ r : Fin (d ^ 2 - 1),
      mubCenteredGramCoords hd v k i r * mubCenteredGramCoords hd v ℓ j r) =
      centeredGramTarget d k i ℓ j := by
  let b := tracelessHermOrthonormalBasis hd
  have hki : star (v k i) ⬝ᵥ v k i ≠ 0 := by
    have h1 : star (v k i) ⬝ᵥ v k i = 1 := by simpa using hv.1 k i i
    exact h1 ▸ one_ne_zero
  have hlj : star (v ℓ j) ⬝ᵥ v ℓ j ≠ 0 := by
    have h1 : star (v ℓ j) ⬝ᵥ v ℓ j = 1 := by simpa using hv.1 ℓ j j
    exact h1 ▸ one_ne_zero
  let x : tracelessHermSubmodule d :=
    ⟨centeredProjectorHerm d (v k i), centeredProjectorHerm_mem_tracelessHermSubmodule hd hki⟩
  let y : tracelessHermSubmodule d :=
    ⟨centeredProjectorHerm d (v ℓ j), centeredProjectorHerm_mem_tracelessHermSubmodule hd hlj⟩
  have hsum : (∑ r : Fin (d ^ 2 - 1),
      mubCenteredGramCoords hd v k i r * mubCenteredGramCoords hd v ℓ j r) =
      ∑ r : Fin (d ^ 2 - 1), inner ℝ x (b r) * inner ℝ (b r) y := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change inner ℝ (x : Matrix.HermFrobenius (Fin d)) (b r : Matrix.HermFrobenius (Fin d)) *
        inner ℝ (y : Matrix.HermFrobenius (Fin d)) (b r : Matrix.HermFrobenius (Fin d)) =
      inner ℝ x (b r) * inner ℝ (b r) y
    rw [real_inner_comm y (b r)]
    rfl
  rw [hsum, b.sum_inner_mul_inner x y]
  exact inner_centeredProjectorHerm_of_isMUBSystem hd hv k i ℓ j

/-! ### Centered projector-coordinate Gram polynomial system -/

/-- Variable index `(k, i, r)` for the `r`-th coordinate of `q_i^(k) ∈ ℝ^(d^2 - 1)`. -/
abbrev ProjIdx (m d : ℕ) : Type :=
  Fin m × Fin d × Fin (d ^ 2 - 1)

/-- Coordinate indeterminate `(q_i^(k))_r` in `MvPolynomial (ProjIdx m d) ℝ`. -/
def projVar {m d : ℕ} (k : Fin m) (i : Fin d) (r : Fin (d ^ 2 - 1)) :
    MvPolynomial (ProjIdx m d) ℝ :=
  MvPolynomial.X (k, i, r)

/-- Definitional unfolding of `projVar`. -/
theorem projVar_def {m d : ℕ} (k : Fin m) (i : Fin d) (r : Fin (d ^ 2 - 1)) :
    projVar k i r = (MvPolynomial.X (k, i, r) : MvPolynomial (ProjIdx m d) ℝ) := rfl

/-- Centered projector-coordinate Gram polynomial
`⟨q_i^(k), q_j^(ℓ)⟩ - centeredGramTarget d k i ℓ j`. -/
def centeredGramPoly {m : ℕ} (d : ℕ) (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    MvPolynomial (ProjIdx m d) ℝ :=
  (∑ r : Fin (d ^ 2 - 1), projVar k i r * projVar ℓ j r) -
    MvPolynomial.C (centeredGramTarget d k i ℓ j)

/-- Definitional unfolding of `centeredGramPoly`. -/
theorem centeredGramPoly_def {m : ℕ} (d : ℕ) (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    centeredGramPoly d k i ℓ j =
      (∑ r : Fin (d ^ 2 - 1), projVar k i r * projVar ℓ j r) -
        MvPolynomial.C (centeredGramTarget d k i ℓ j) := rfl

/-- Set of all quadratic centered projector-coordinate Gram constraint polynomials. -/
def centeredGramEqSet (m d : ℕ) : Set (MvPolynomial (ProjIdx m d) ℝ) :=
  {p | ∃ k i ℓ j, p = centeredGramPoly d k i ℓ j}

/-- Membership characterization for `centeredGramEqSet`. -/
@[simp, grind =]
theorem mem_centeredGramEqSet {m d : ℕ} {p : MvPolynomial (ProjIdx m d) ℝ} :
    p ∈ centeredGramEqSet m d ↔ ∃ k i ℓ j, p = centeredGramPoly d k i ℓ j :=
  Iff.rfl

/-- Coordinate assignment `ProjIdx m d → ℝ` induced by `q : Fin m → Fin d → Fin (d ^ 2 - 1) → ℝ`.
-/
def projCoords {m d : ℕ} (q : Fin m → Fin d → Fin (d ^ 2 - 1) → ℝ) : ProjIdx m d → ℝ :=
  fun idx ↦ q idx.1 idx.2.1 idx.2.2

/-- Definitional unfolding of `projCoords`. -/
theorem projCoords_def {m d : ℕ} (q : Fin m → Fin d → Fin (d ^ 2 - 1) → ℝ) :
    projCoords q = fun idx ↦ q idx.1 idx.2.1 idx.2.2 := rfl

/-- Entrywise evaluation of `projCoords`. -/
@[simp, grind =]
theorem projCoords_apply {m d : ℕ} (q : Fin m → Fin d → Fin (d ^ 2 - 1) → ℝ)
    (idx : ProjIdx m d) :
    projCoords q idx = q idx.1 idx.2.1 idx.2.2 := rfl

/-- Evaluating `projVar k i r` at `projCoords q` yields `q k i r`. -/
@[simp]
theorem eval_projVar {m d : ℕ} (q : Fin m → Fin d → Fin (d ^ 2 - 1) → ℝ)
    (k : Fin m) (i : Fin d) (r : Fin (d ^ 2 - 1)) :
    MvPolynomial.eval (projCoords q) (projVar k i r) = q k i r := by
  simp [projVar, projCoords]

/-- Evaluating `centeredGramPoly d k i ℓ j` at `projCoords q`. -/
@[simp]
theorem eval_centeredGramPoly {m d : ℕ} (q : Fin m → Fin d → Fin (d ^ 2 - 1) → ℝ)
    (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    MvPolynomial.eval (projCoords q) (centeredGramPoly d k i ℓ j) =
      (∑ r : Fin (d ^ 2 - 1), q k i r * q ℓ j r) - centeredGramTarget d k i ℓ j := by
  simp [centeredGramPoly]

/-- Every constraint in `centeredGramEqSet m d` vanishes at `mubCenteredGramCoords hd v`
whenever `IsMUBSystem v`. -/
theorem eval_centeredGramEqSet_mubCenteredGramCoords {m d : ℕ} (hd : 1 ≤ d)
    {v : Fin m → Fin d → Fin d → ℂ} (hv : IsMUBSystem v)
    {p : MvPolynomial (ProjIdx m d) ℝ} (hp : p ∈ centeredGramEqSet m d) :
    MvPolynomial.eval (projCoords (mubCenteredGramCoords hd v)) p = 0 := by
  rcases mem_centeredGramEqSet.mp hp with ⟨k, i, ℓ, j, rfl⟩
  rw [eval_centeredGramPoly, sum_mul_mubCenteredGramCoords hd hv k i ℓ j, sub_self]

/-- Existence of a real coordinate realization of `centeredGramEqSet m d` from any MUB vector
system `v`. -/
theorem exists_eval_centeredGramEqSet_eq_zero_of_isMUBSystem {m d : ℕ} (hd : 1 ≤ d)
    {v : Fin m → Fin d → Fin d → ℂ} (hv : IsMUBSystem v) :
    ∃ q : Fin m → Fin d → Fin (d ^ 2 - 1) → ℝ,
      (∀ k i ℓ j, (∑ r, q k i r * q ℓ j r) = centeredGramTarget d k i ℓ j) ∧
        ∀ p ∈ centeredGramEqSet m d, MvPolynomial.eval (projCoords q) p = 0 :=
  ⟨mubCenteredGramCoords hd v, sum_mul_mubCenteredGramCoords hd hv,
    fun _ hp ↦ eval_centeredGramEqSet_mubCenteredGramCoords hd hv hp⟩

private theorem totalDegree_projVar_le {m d : ℕ} (k : Fin m) (i : Fin d)
    (r : Fin (d ^ 2 - 1)) : (projVar k i r).totalDegree ≤ 1 := by
  simp [projVar]

/-- Every centered projector-coordinate Gram polynomial has total degree at most `2`. -/
theorem totalDegree_centeredGramPoly_le {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m)
    (j : Fin d) : (centeredGramPoly d k i ℓ j).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (add_le_add (totalDegree_projVar_le k i r) (totalDegree_projVar_le ℓ j r))

/-! ### Degree-four SoS refutation and MUB upper bound -/

private def projS {m d : ℕ} (r s : Fin (d ^ 2 - 1)) : MvPolynomial (ProjIdx m d) ℝ :=
  ∑ k : Fin m, ∑ i : Fin d, projVar k i r * projVar k i s

private theorem projS_comm {m d : ℕ} (r s : Fin (d ^ 2 - 1)) :
    projS (m := m) (d := d) r s = projS s r := by
  simp only [projS]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

private theorem totalDegree_projS_le {m d : ℕ} (r s : Fin (d ^ 2 - 1)) :
    (projS (m := m) (d := d) r s).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦ ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (add_le_add (totalDegree_projVar_le k i r) (totalDegree_projVar_le k i s))

private def projIp {m d : ℕ} (a b : Fin m × Fin d) : MvPolynomial (ProjIdx m d) ℝ :=
  ∑ r : Fin (d ^ 2 - 1), projVar a.1 a.2 r * projVar b.1 b.2 r

private theorem centeredGramPoly_eq_projIp {m d : ℕ} (a b : Fin m × Fin d) :
    centeredGramPoly d a.1 a.2 b.1 b.2 =
      projIp a b - MvPolynomial.C (centeredGramTarget d a.1 a.2 b.1 b.2) := rfl

private theorem totalDegree_projIp_le {m d : ℕ} (a b : Fin m × Fin d) :
    (projIp (m := m) (d := d) a b).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (add_le_add (totalDegree_projVar_le a.1 a.2 r) (totalDegree_projVar_le b.1 b.2 r))

private def projF (m d : ℕ) : MvPolynomial (ProjIdx m d) ℝ :=
  MvPolynomial.C ((d ^ 2 - 1 : ℕ) : ℝ) *
      (∑ r : Fin (d ^ 2 - 1), ∑ s : Fin (d ^ 2 - 1), projS (m := m) (d := d) r s ^ 2) -
    (∑ r : Fin (d ^ 2 - 1), projS (m := m) (d := d) r r) ^ 2

private theorem sum_symm_eq_diag_add_two_mul_lt {α R : Type*} [Fintype α] [LinearOrder α]
    [CommRing R] (g : α → α → R) (hg : ∀ r s, g r s = g s r) :
    (∑ r : α, ∑ s : α, g r s) =
      (∑ r : α, g r r) +
        2 * ∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.1 < p.2), g p.1 p.2 := by
  classical
  have hprod : (∑ r : α, ∑ s : α, g r s) = ∑ p : α × α, g p.1 p.2 :=
    (Fintype.sum_prod_type fun p : α × α ↦ g p.1 p.2).symm
  rw [hprod]
  have h1 : (∑ p : α × α, g p.1 p.2) =
      (∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.1 = p.2), g p.1 p.2) +
        ∑ p ∈ Finset.univ.filter (fun p : α × α ↦ ¬ (p.1 = p.2)), g p.1 p.2 :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : α × α ↦ p.1 = p.2)
      (fun p ↦ g p.1 p.2)).symm
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.1 = p.2), g p.1 p.2) =
      ∑ r : α, g r r := by
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p _
      exact Finset.mem_univ p.1
    · intro ⟨r₁, s₁⟩ hp₁ ⟨r₂, s₂⟩ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      change r₁ = r₂ at h
      exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
    · intro r _
      exact ⟨(r, r), by simp, rfl⟩
    · intro ⟨r, s⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]
  have hsplit :
      (∑ p ∈ Finset.univ.filter (fun p : α × α ↦ ¬ (p.1 = p.2)), g p.1 p.2) =
        (∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.1 < p.2), g p.1 p.2) +
          ∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.2 < p.1), g p.1 p.2 := by
    have hfilt : Finset.univ.filter (fun p : α × α ↦ ¬ (p.1 = p.2)) =
        (Finset.univ.filter (fun p : α × α ↦ p.1 < p.2)) ∪
          Finset.univ.filter (fun p : α × α ↦ p.2 < p.1) := by
      ext ⟨r, s⟩
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter (fun p : α × α ↦ p.1 < p.2))
        (Finset.univ.filter (fun p : α × α ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro ⟨r, s⟩ hlt hgt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlt hgt
      exact lt_asymm hlt hgt
    rw [hfilt, Finset.sum_union hdisj]
  have hswap : (∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.2 < p.1), g p.1 p.2) =
      ∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.1 < p.2), g p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨r, s⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro ⟨r₁, s₁⟩ _ ⟨r₂, s₂⟩ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ⟨r, s⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(s, r), by simp [hp], rfl⟩
    · intro ⟨r, s⟩ _
      exact hg r s
  rw [h1, hdiag, hsplit, hswap, two_mul]

private theorem projF_eq_sos (m d : ℕ) :
    projF m d =
      (∑ p ∈ Finset.univ.filter
          (fun p : Fin (d ^ 2 - 1) × Fin (d ^ 2 - 1) ↦ p.1 < p.2),
        (projS (m := m) (d := d) p.1 p.1 - projS (m := m) (d := d) p.2 p.2) ^ 2) +
        2 * MvPolynomial.C ((d ^ 2 - 1 : ℕ) : ℝ) *
          ∑ p ∈ Finset.univ.filter
              (fun p : Fin (d ^ 2 - 1) × Fin (d ^ 2 - 1) ↦ p.1 < p.2),
            projS (m := m) (d := d) p.1 p.2 ^ 2 := by
  let D : ℕ := d ^ 2 - 1
  let s_lt := Finset.univ.filter (fun p : Fin D × Fin D ↦ p.1 < p.2)
  have h1 : (∑ r : Fin D, ∑ s : Fin D, (projS (m := m) (d := d) r r - projS s s) ^ 2) =
      2 * ∑ p ∈ s_lt, (projS (m := m) (d := d) p.1 p.1 - projS p.2 p.2) ^ 2 := by
    have hs := sum_symm_eq_diag_add_two_mul_lt
      (fun r s : Fin D ↦ (projS (m := m) (d := d) r r - projS s s) ^ 2)
      fun r s ↦ by ring
    simpa [s_lt] using hs
  have h1_expand :
      (∑ r : Fin D, ∑ s : Fin D, (projS (m := m) (d := d) r r - projS s s) ^ 2) =
        2 * MvPolynomial.C (D : ℝ) * (∑ r : Fin D, projS (m := m) (d := d) r r ^ 2) -
          2 * (∑ r : Fin D, projS (m := m) (d := d) r r) ^ 2 := by
    have hexp : ∀ r s : Fin D,
        (projS (m := m) (d := d) r r - projS s s) ^ 2 =
          projS (m := m) (d := d) r r ^ 2 + projS s s ^ 2 -
            2 * (projS (m := m) (d := d) r r * projS s s) := fun r s ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have hC : (D : MvPolynomial (ProjIdx m d) ℝ) = MvPolynomial.C (D : ℝ) := by
      rw [← map_natCast MvPolynomial.C]
    rw [hC, ← pow_two]
    ring
  have h2 : (∑ r : Fin D, ∑ s : Fin D, projS (m := m) (d := d) r s ^ 2) =
      (∑ r : Fin D, projS (m := m) (d := d) r r ^ 2) +
        2 * ∑ p ∈ s_lt, projS (m := m) (d := d) p.1 p.2 ^ 2 := by
    refine sum_symm_eq_diag_add_two_mul_lt
      (fun r s : Fin D ↦ projS (m := m) (d := d) r s ^ 2) fun r s ↦ ?_
    rw [projS_comm]
  have htwo : (2 : MvPolynomial (ProjIdx m d) ℝ) * projF m d =
      (2 : MvPolynomial (ProjIdx m d) ℝ) *
        ((∑ p ∈ s_lt, (projS (m := m) (d := d) p.1 p.1 - projS p.2 p.2) ^ 2) +
          2 * MvPolynomial.C (D : ℝ) * ∑ p ∈ s_lt, projS (m := m) (d := d) p.1 p.2 ^ 2) := by
    calc
      2 * projF m d
        = 2 * MvPolynomial.C (D : ℝ) *
              (∑ r : Fin D, ∑ s : Fin D, projS (m := m) (d := d) r s ^ 2) -
            2 * (∑ r : Fin D, projS (m := m) (d := d) r r) ^ 2 := by
          simp only [projF, D]
          ring
      _ = (2 * MvPolynomial.C (D : ℝ) * (∑ r : Fin D, projS (m := m) (d := d) r r ^ 2) -
              2 * (∑ r : Fin D, projS (m := m) (d := d) r r) ^ 2) +
            2 * (2 * MvPolynomial.C (D : ℝ) *
              ∑ p ∈ s_lt, projS (m := m) (d := d) p.1 p.2 ^ 2) := by
          rw [h2]
          ring
      _ = 2 * ((∑ p ∈ s_lt, (projS (m := m) (d := d) p.1 p.1 - projS p.2 p.2) ^ 2) +
              2 * MvPolynomial.C (D : ℝ) * ∑ p ∈ s_lt, projS (m := m) (d := d) p.1 p.2 ^ 2) := by
          rw [← h1_expand, h1]
          ring
  have hmul := congrArg (MvPolynomial.C (1 / 2 : ℝ) * ·) htwo
  simpa [← mul_assoc, ← MvPolynomial.C_mul] using hmul

private theorem sum_diag_centeredGramTarget {m d : ℕ} (hd : 1 ≤ d) :
    (∑ a : Fin m × Fin d, centeredGramTarget d a.1 a.2 a.1 a.2) =
      (m : ℝ) * ((d : ℝ) - 1) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fintype.sum_prod_type]
  simp only [centeredGramTarget, ite_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem sum_sq_centeredGramTarget {m d : ℕ} (hd : 1 ≤ d) :
    (∑ a : Fin m × Fin d, ∑ b : Fin m × Fin d, centeredGramTarget d a.1 a.2 b.1 b.2 ^ 2) =
      (m : ℝ) * ((d : ℝ) - 1) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Fintype.sum_prod_type, centeredGramTarget]
  have hinner (k : Fin m) :
      (∑ i : Fin d, ∑ ℓ : Fin m, ∑ j : Fin d,
          (if k = ℓ then (if i = j then (1 : ℝ) else 0) - 1 / (d : ℝ) else 0) ^ 2) =
        (d : ℝ) - 1 := by
    have hsplit (i : Fin d) :
        (∑ ℓ : Fin m, ∑ j : Fin d,
            (if k = ℓ then (if i = j then (1 : ℝ) else 0) - 1 / (d : ℝ) else 0) ^ 2) =
          ∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) - 1 / (d : ℝ)) ^ 2 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro ℓ _ hℓk
        simp [hℓk.symm]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    have hrow (i : Fin d) :
        (∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) - 1 / (d : ℝ)) ^ 2) =
          1 - 1 / (d : ℝ) := by
      have hexp : ∀ j : Fin d,
          ((if i = j then (1 : ℝ) else 0) - 1 / (d : ℝ)) ^ 2 =
            (if i = j then (1 - 2 / (d : ℝ)) else 0) + (1 / (d : ℝ)) ^ 2 := fun j ↦ by
        split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    trans ∑ i : Fin d, (1 - 1 / (d : ℝ))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsplit i, hrow i]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  trans ∑ _k : Fin m, ((d : ℝ) - 1)
  · exact Finset.sum_congr rfl fun k _ ↦ hinner k
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private theorem trace_projS_eq {m d : ℕ} :
    (∑ r : Fin (d ^ 2 - 1), projS (m := m) (d := d) r r) =
      ∑ a : Fin m × Fin d, projIp a a := by
  simp only [projS, projIp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]

private theorem trace_projS_sq_eq {m d : ℕ} :
    (∑ r : Fin (d ^ 2 - 1), ∑ s : Fin (d ^ 2 - 1), projS (m := m) (d := d) r s ^ 2) =
      ∑ a : Fin m × Fin d, ∑ b : Fin m × Fin d, projIp a b ^ 2 := by
  let D : ℕ := d ^ 2 - 1
  have h1 (r s : Fin D) : projS (m := m) (d := d) r s ^ 2 =
      ∑ ab : (Fin m × Fin d) × (Fin m × Fin d),
        (projVar ab.1.1 ab.1.2 r * projVar ab.2.1 ab.2.2 r) *
          (projVar ab.1.1 ab.1.2 s * projVar ab.2.1 ab.2.2 s) := by
    have hS : projS (m := m) (d := d) r s =
        ∑ a : Fin m × Fin d, projVar a.1 a.2 r * projVar a.1 a.2 s := by
      simp [projS, Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type, hS, pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have h2 (a b : Fin m × Fin d) : projIp a b ^ 2 =
      ∑ rs : Fin D × Fin D,
        (projVar a.1 a.2 rs.1 * projVar b.1 b.2 rs.1) *
          (projVar a.1 a.2 rs.2 * projVar b.1 b.2 rs.2) := by
    rw [Fintype.sum_prod_type]
    simp only [projIp, pow_two, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [← Fintype.sum_prod_type (fun rs : Fin D × Fin D ↦ projS (m := m) (d := d) rs.1 rs.2 ^ 2)]
  simp_rw [h1]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [h2 a b]

private theorem projF_add_const_eq_linear_comb {m d : ℕ} (hd : 2 ≤ d) :
    let T₀ : ℝ := (m : ℝ) * ((d : ℝ) - 1)
    let D₀ : ℝ := ((d ^ 2 - 1 : ℕ) : ℝ)
    let c : ℝ := (m : ℝ) * ((d : ℝ) - 1) ^ 2 * ((m : ℝ) - (d : ℝ) - 1)
    projF m d + MvPolynomial.C c =
      (∑ p : (Fin m × Fin d) × (Fin m × Fin d),
        (MvPolynomial.C D₀ *
            (projIp p.1 p.2 + MvPolynomial.C (centeredGramTarget d p.1.1 p.1.2 p.2.1 p.2.2))) *
          centeredGramPoly d p.1.1 p.1.2 p.2.1 p.2.2) -
        ∑ a : Fin m × Fin d,
          ((∑ r : Fin (d ^ 2 - 1), projS (m := m) (d := d) r r) + MvPolynomial.C T₀) *
            centeredGramPoly d a.1 a.2 a.1 a.2 := by
  intro T₀ D₀ c
  have hd1 : 1 ≤ d := by omega
  have hD₀ : D₀ = (d : ℝ) ^ 2 - 1 := by
    have hsq : 1 ≤ d ^ 2 := by nlinarith
    simp [D₀, Nat.cast_sub hsq]
  have hc_eq : D₀ * T₀ - T₀ ^ 2 = -c := by
    rw [hD₀]
    simp only [T₀, c]
    ring
  have htr_id :
      ((∑ r : Fin (d ^ 2 - 1), projS (m := m) (d := d) r r) ^ 2 - MvPolynomial.C (T₀ ^ 2)) =
        ∑ a : Fin m × Fin d,
          ((∑ r : Fin (d ^ 2 - 1), projS (m := m) (d := d) r r) + MvPolynomial.C T₀) *
            centeredGramPoly d a.1 a.2 a.1 a.2 := by
    have hT₀ : (MvPolynomial.C T₀ : MvPolynomial (ProjIdx m d) ℝ) =
        ∑ a : Fin m × Fin d, MvPolynomial.C (centeredGramTarget d a.1 a.2 a.1 a.2) := by
      rw [← map_sum, sum_diag_centeredGramTarget hd1]
    have hdiff : (∑ r : Fin (d ^ 2 - 1), projS (m := m) (d := d) r r) - MvPolynomial.C T₀ =
        ∑ a : Fin m × Fin d, centeredGramPoly d a.1 a.2 a.1 a.2 := by
      rw [trace_projS_eq, hT₀, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [centeredGramPoly_eq_projIp]
    rw [← Finset.mul_sum, ← hdiff, MvPolynomial.C_pow]
    ring
  have htr2_id :
      MvPolynomial.C D₀ *
          ((∑ r : Fin (d ^ 2 - 1), ∑ s : Fin (d ^ 2 - 1), projS (m := m) (d := d) r s ^ 2) -
            MvPolynomial.C T₀) =
        ∑ p : (Fin m × Fin d) × (Fin m × Fin d),
          (MvPolynomial.C D₀ *
              (projIp p.1 p.2 + MvPolynomial.C (centeredGramTarget d p.1.1 p.1.2 p.2.1 p.2.2))) *
            centeredGramPoly d p.1.1 p.1.2 p.2.1 p.2.2 := by
    have hT₀_sq : (MvPolynomial.C T₀ : MvPolynomial (ProjIdx m d) ℝ) =
        ∑ p : (Fin m × Fin d) × (Fin m × Fin d),
          MvPolynomial.C (centeredGramTarget d p.1.1 p.1.2 p.2.1 p.2.2 ^ 2) := by
      rw [← map_sum, Fintype.sum_prod_type, sum_sq_centeredGramTarget (m := m) hd1]
    have hsq :
        (∑ r : Fin (d ^ 2 - 1), ∑ s : Fin (d ^ 2 - 1), projS (m := m) (d := d) r s ^ 2) -
            MvPolynomial.C T₀ =
          ∑ p : (Fin m × Fin d) × (Fin m × Fin d),
            (projIp p.1 p.2 + MvPolynomial.C (centeredGramTarget d p.1.1 p.1.2 p.2.1 p.2.2)) *
              centeredGramPoly d p.1.1 p.1.2 p.2.1 p.2.2 := by
      have hprod : (∑ a : Fin m × Fin d, ∑ b : Fin m × Fin d, projIp a b ^ 2) =
          ∑ p : (Fin m × Fin d) × (Fin m × Fin d), projIp p.1 p.2 ^ 2 :=
        (Fintype.sum_prod_type fun p : (Fin m × Fin d) × (Fin m × Fin d) ↦ projIp p.1 p.2 ^ 2).symm
      rw [trace_projS_sq_eq, hprod, hT₀_sq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [centeredGramPoly_eq_projIp, map_pow]
      ring
    rw [hsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [← htr2_id, ← htr_id]
  have hc_neg : (MvPolynomial.C c : MvPolynomial (ProjIdx m d) ℝ) =
      -(MvPolynomial.C D₀ * MvPolynomial.C T₀ - MvPolynomial.C (T₀ ^ 2)) := by
    rw [← MvPolynomial.C_mul, ← MvPolynomial.C_sub, hc_eq, map_neg, neg_neg]
  rw [projF, hc_neg]
  dsimp only [D₀]
  ring

/-- In the centered projector-coordinate Gram system, whenever `2 ≤ d` and `m > d + 1`, there
exists a degree-four Sum-of-Squares equality refutation. -/
theorem projector_degree4_sos_refutation {m d : ℕ} (hd : 2 ≤ d) (hm : d + 1 < m) :
    HasDegreeFourEqRefutation (centeredGramEqSet m d) := by
  let D : ℕ := d ^ 2 - 1
  let T₀ : ℝ := (m : ℝ) * ((d : ℝ) - 1)
  let D₀ : ℝ := (D : ℝ)
  let c : ℝ := (m : ℝ) * ((d : ℝ) - 1) ^ 2 * ((m : ℝ) - (d : ℝ) - 1)
  have hm_gt : (d : ℝ) + 1 < (m : ℝ) := by exact_mod_cast hm
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hmd_pos : (0 : ℝ) < (m : ℝ) - (d : ℝ) - 1 := by linarith
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hD₀_nonneg : 0 ≤ D₀ := Nat.cast_nonneg D
  let s_lt := Finset.univ.filter (fun p : Fin D × Fin D ↦ p.1 < p.2)
  let SqIdx := (Fin D × Fin D) ⊕ (Fin D × Fin D)
  let EqIdx := ((Fin m × Fin d) × (Fin m × Fin d)) ⊕ (Fin m × Fin d)
  let eSq := (Fintype.equivFin SqIdx).symm
  let eEq := (Fintype.equivFin EqIdx).symm
  let f₀ : SqIdx → MvPolynomial (ProjIdx m d) ℝ :=
    Sum.elim
      (fun p ↦ if p.1 < p.2 then
        MvPolynomial.C (Real.sqrt c)⁻¹ * (projS (m := m) (d := d) p.1 p.1 - projS p.2 p.2)
        else 0)
      (fun p ↦ if p.1 < p.2 then
        MvPolynomial.C (Real.sqrt (2 * D₀ / c)) * projS (m := m) (d := d) p.1 p.2
        else 0)
  let q₀ : EqIdx → MvPolynomial (ProjIdx m d) ℝ :=
    Sum.elim
      (fun p ↦ centeredGramPoly d p.1.1 p.1.2 p.2.1 p.2.2)
      (fun a ↦ centeredGramPoly d a.1 a.2 a.1 a.2)
  let h₀ : EqIdx → MvPolynomial (ProjIdx m d) ℝ :=
    Sum.elim
      (fun p ↦ -MvPolynomial.C c⁻¹ *
        (MvPolynomial.C D₀ *
          (projIp p.1 p.2 + MvPolynomial.C (centeredGramTarget d p.1.1 p.1.2 p.2.1 p.2.2))))
      (fun _ ↦ MvPolynomial.C c⁻¹ *
        ((∑ r : Fin D, projS (m := m) (d := d) r r) + MvPolynomial.C T₀))
  refine ⟨Fintype.card SqIdx, f₀ ∘ eSq, Fintype.card EqIdx, q₀ ∘ eEq, h₀ ∘ eEq, ?_, ?_, ?_, ?_⟩
  · intro r
    rcases he : eSq r with p | p
    · simp only [Function.comp_apply, he, f₀, Sum.elim_inl]
      split_ifs
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hsub : (projS (m := m) (d := d) p.1 p.1 - projS p.2 p.2).totalDegree ≤ 2 :=
          (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (totalDegree_projS_le p.1 p.1) (totalDegree_projS_le p.2 p.2))
        simpa [MvPolynomial.totalDegree_C] using hsub
      · simp
    · simp only [Function.comp_apply, he, f₀, Sum.elim_inr]
      split_ifs
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simpa [MvPolynomial.totalDegree_C] using totalDegree_projS_le (m := m) (d := d) p.1 p.2
      · simp
  · intro s
    rcases he : eEq s with p | a
    · simp only [Function.comp_apply, he, q₀, Sum.elim_inl]
      exact mem_centeredGramEqSet.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩
    · simp only [Function.comp_apply, he, q₀, Sum.elim_inr]
      exact mem_centeredGramEqSet.mpr ⟨a.1, a.2, a.1, a.2, rfl⟩
  · intro s
    have hh_deg : (h₀ (eEq s)).totalDegree ≤ 2 := by
      rcases eEq s with p | a
      · simp only [h₀, Sum.elim_inl]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (totalDegree_projIp_le p.1 p.2) (by simp))
      · simp only [h₀, Sum.elim_inr]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
        exact MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ totalDegree_projS_le r r
    have hq_deg : (q₀ (eEq s)).totalDegree ≤ 2 := by
      rcases eEq s with p | a
      · simp only [q₀, Sum.elim_inl]
        exact totalDegree_centeredGramPoly_le p.1.1 p.1.2 p.2.1 p.2.2
      · simp only [q₀, Sum.elim_inr]
        exact totalDegree_centeredGramPoly_le a.1 a.2 a.1 a.2
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hh_deg hq_deg)
  · have hf_sum : (∑ r : Fin (Fintype.card SqIdx), (f₀ (eSq r)) ^ 2) =
        MvPolynomial.C c⁻¹ * projF m d := by
      rw [Fintype.sum_equiv eSq _ (fun x ↦ f₀ x ^ 2) (fun _ ↦ rfl)]
      rw [Fintype.sum_sum_type]
      have hs1 : (∑ p : Fin D × Fin D, (f₀ (Sum.inl p)) ^ 2) =
          MvPolynomial.C c⁻¹ *
            ∑ p ∈ s_lt, (projS (m := m) (d := d) p.1 p.1 - projS p.2 p.2) ^ 2 := by
        have hterm (p : Fin D × Fin D) : (f₀ (Sum.inl p)) ^ 2 =
            if p.1 < p.2 then
              MvPolynomial.C c⁻¹ * (projS (m := m) (d := d) p.1 p.1 - projS p.2 p.2) ^ 2
            else 0 := by
          dsimp [f₀]
          split_ifs
          · rw [mul_pow, ← MvPolynomial.C_pow, inv_pow, Real.sq_sqrt hc_pos.le]
          · simp
        simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
        rfl
      have hs2 : (∑ p : Fin D × Fin D, (f₀ (Sum.inr p)) ^ 2) =
          MvPolynomial.C c⁻¹ * (2 * MvPolynomial.C D₀ *
            ∑ p ∈ s_lt, projS (m := m) (d := d) p.1 p.2 ^ 2) := by
        have hterm (p : Fin D × Fin D) : (f₀ (Sum.inr p)) ^ 2 =
            if p.1 < p.2 then
              MvPolynomial.C (2 * D₀ / c) * projS (m := m) (d := d) p.1 p.2 ^ 2
            else 0 := by
          dsimp [f₀]
          split_ifs
          · rw [mul_pow, ← MvPolynomial.C_pow, Real.sq_sqrt (by positivity)]
          · simp
        simp_rw [hterm, ← Finset.sum_filter]
        rw [← Finset.mul_sum]
        have hC : (MvPolynomial.C (2 * D₀ / c) : MvPolynomial (ProjIdx m d) ℝ) =
            MvPolynomial.C c⁻¹ * (2 * MvPolynomial.C D₀) := by
          have hr : (2 * D₀ / c : ℝ) = c⁻¹ * (2 * D₀) := by ring
          rw [hr, MvPolynomial.C_mul, MvPolynomial.C_mul, map_ofNat]
        rw [hC, mul_assoc]
      rw [hs1, hs2, ← mul_add, projF_eq_sos]
    have hq_sum : (∑ s : Fin (Fintype.card EqIdx), h₀ (eEq s) * q₀ (eEq s)) =
        -MvPolynomial.C c⁻¹ * (projF m d + MvPolynomial.C c) := by
      rw [Fintype.sum_equiv eEq _ (fun x ↦ h₀ x * q₀ x) (fun _ ↦ rfl)]
      rw [Fintype.sum_sum_type]
      let S₁ : MvPolynomial (ProjIdx m d) ℝ :=
        ∑ p : (Fin m × Fin d) × (Fin m × Fin d),
          (MvPolynomial.C D₀ *
            (projIp p.1 p.2 + MvPolynomial.C (centeredGramTarget d p.1.1 p.1.2 p.2.1 p.2.2))) *
            centeredGramPoly d p.1.1 p.1.2 p.2.1 p.2.2
      let S₂ : MvPolynomial (ProjIdx m d) ℝ :=
        ∑ a : Fin m × Fin d,
          ((∑ r : Fin D, projS (m := m) (d := d) r r) + MvPolynomial.C T₀) *
            centeredGramPoly d a.1 a.2 a.1 a.2
      have hcomb : projF m d + MvPolynomial.C c = S₁ - S₂ :=
        projF_add_const_eq_linear_comb (m := m) hd
      have hL1 : (∑ p : (Fin m × Fin d) × (Fin m × Fin d),
          h₀ (Sum.inl p) * q₀ (Sum.inl p)) = -MvPolynomial.C c⁻¹ * S₁ := by
        dsimp [S₁]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [h₀, q₀, mul_assoc]
      have hL2 : (∑ a : Fin m × Fin d, h₀ (Sum.inr a) * q₀ (Sum.inr a)) =
          MvPolynomial.C c⁻¹ * S₂ := by
        dsimp [S₂]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [h₀, q₀, mul_assoc]
      rw [hL1, hL2]
      calc
        -MvPolynomial.C c⁻¹ * S₁ + MvPolynomial.C c⁻¹ * S₂
          = -MvPolynomial.C c⁻¹ * (S₁ - S₂) := by ring
        _ = -MvPolynomial.C c⁻¹ * (projF m d + MvPolynomial.C c) := by rw [← hcomb]
    simp only [Function.comp_apply]
    rw [hf_sum, hq_sum]
    have hmul_c : MvPolynomial.C c⁻¹ * MvPolynomial.C c = (1 : MvPolynomial (ProjIdx m d) ℝ) := by
      rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hc_ne, MvPolynomial.C_1]
    calc
      (-1 : MvPolynomial (ProjIdx m d) ℝ) = -(MvPolynomial.C c⁻¹ * MvPolynomial.C c) := by
        rw [hmul_c]
      _ = MvPolynomial.C c⁻¹ * projF m d + -MvPolynomial.C c⁻¹ * (projF m d + MvPolynomial.C c) :=
        by ring

/-- If the centered projector-coordinate Gram system has no degree-four SoS equality refutation
(for `2 ≤ d`), then `m ≤ d + 1`. -/
theorem le_add_one_of_not_hasDegreeFourEqRefutation {m d : ℕ} (hd : 2 ≤ d)
    (hno : ¬ HasDegreeFourEqRefutation (centeredGramEqSet m d)) : m ≤ d + 1 := by
  by_contra! hm
  exact hno (projector_degree4_sos_refutation hd hm)

/-- Any system of `m` mutually unbiased bases in `ℂ^d` (with `2 ≤ d`) satisfies `m ≤ d + 1`,
obtained by evaluating the degree-four centered projector-coordinate SoS refutation on the
extracted coordinates `mubCenteredGramCoords`. -/
theorem card_le_add_one_of_isMUBSystem {m d : ℕ} (hd : 2 ≤ d)
    {v : Fin m → Fin d → Fin d → ℂ} (hv : IsMUBSystem v) : m ≤ d + 1 := by
  refine le_add_one_of_not_hasDegreeFourEqRefutation hd ?_
  rintro ⟨k, f, l, q, h, _, hq_mem, _, hid⟩
  let coords := projCoords (mubCenteredGramCoords (by omega : 1 ≤ d) v)
  have hev := congrArg (MvPolynomial.eval coords) hid
  simp only [map_neg, map_one, map_add, map_sum, map_pow, map_mul] at hev
  have hzero : (∑ s : Fin l,
      MvPolynomial.eval coords (h s) * MvPolynomial.eval coords (q s)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      rw [eval_centeredGramEqSet_mubCenteredGramCoords (by omega) hv (hq_mem s), mul_zero]
  have hnonneg : (0 : ℝ) ≤ ∑ r : Fin k, MvPolynomial.eval coords (f r) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  linarith

/-- Concrete dimension-two separation witness: four proposed bases in `ℂ²` admit a degree-four
centered projector-coordinate Gram SoS refutation. -/
theorem projector_degree4_sos_refutation_two_four :
    HasDegreeFourEqRefutation (centeredGramEqSet 4 2) :=
  projector_degree4_sos_refutation (by decide) (by decide)

/-- Concrete dimension-six refutation witness: eight proposed bases in `ℂ⁶` admit a degree-four
centered projector-coordinate Gram SoS refutation. -/
theorem projector_degree4_sos_refutation_six_eight :
    HasDegreeFourEqRefutation (centeredGramEqSet 8 6) :=
  projector_degree4_sos_refutation (by decide) (by decide)

end Papers.arxiv_2606_13903
