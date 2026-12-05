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

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Probability.ProductMeasure
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Topology
public import TauCeti.RingTheory.AdicCompletion.Noetherian

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Matrix Cokernels, Profinite Ring Completions, and `p`-adic Haar Laws

This module formalizes Section 2.1, Section 2.2, and the `R = ℤ` part of Section 2.2.1 of
Nikita Lvov and Alexander Van Werde, *On the satisfaction frequency of spectral characterization
conditions* (`arXiv:2603.26932v1`), under standard Lean axioms. (The `R = ℤ[X]` local piece rings
of Section 2.2.1 are formalized in `Papers/arxiv-2603.26932/LocalPieceRings.lean`.)

## Main declarations

* `matrixCoker`, `matrixPairCoker`, `matrixVecCoker`, `charLinearMatrix`, `matrixActionEquivCoker`:
  matrix cokernels over `R` and the `R[X]`-module isomorphism `(R^n, Q(X) • v = Q(M) v) ≃ₗ[R[X]]
  matrixCoker (M - X • 1)`.
* `FinIndexIdeal`, `ProfiniteRingCompletion`, `profiniteHaar`, `profiniteHaar_proj_preimage`,
  `eq_addHaarMeasure_top_of_isAddLeftInvariant`, `haar_preimage_of_surjective_open_ker`,
  `map_addHaar_eq_infinitePi`, `profiniteToAdicPiece`, `profiniteEquivPiAdic`,
  `continuous_profiniteEquivPiAdic`: profinite completion `\widehat{R}`, Haar measure, product Haar
  pushforwards, and Chinese remainder isomorphism into `𝔪`-adic completions.
* `PadicIntBorel`, `padicHaar`, `profiniteIntRingEquiv`, `profiniteIntBorelHomeomorph`,
  `map_profiniteHaar_int_eq_infinitePi`, `ZModBorel`, `zmodUnifHaar`, `padicDigitSeries`,
  `map_infinitePi_zmodUnifHaar_padicDigitSeries`: `\widehat{ℤ} ≃+* ∏_p ℤ_[p]`, product Haar law,
  and uniform i.i.d. `p`-adic digit series law.

## Source correspondence

* Section 2.1 (`sec: PrelimCokernel`, `eq: Def_Coker`): `matrixCoker`, `matrixPairCoker`,
  `matrixVecCoker`, `charLinearMatrix`, `matrixActionEquivCoker`, `matrixActionEquivCoker_ofVec`.
* Section 2.2 (`sec: ProfiniteCompletion`, `eq: Def_ProfiniteCompletion`, `eq: Def_HaarProperty`):
  `ProfiniteRingCompletion`, `profiniteHaar`, `profiniteHaar_proj_preimage`,
  `profiniteHaar_real_proj_preimage`.
* Section 2.2.1 (`sec: SpecialCaseProfiniteZ_Z[x]`, `eq: Def_Zp`, `eq: HaarProfiniteZ`):
  `profiniteIntRingEquiv`, `profiniteIntBorelHomeomorph`, `map_profiniteHaar_int_eq_infinitePi`,
  `padicDigitSeries`, `map_infinitePi_zmodUnifHaar_padicDigitSeries`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Matrix Polynomial MeasureTheory

universe u

/-! ### Section 2.1: Matrix cokernels and linearization isomorphism -/

/-- The cokernel `R^n ⧸ \mathrm{Im}(X)` of an `n × m` matrix `X` over a commutative ring `R`,
corresponding to `eq: Def_Coker` in `arXiv:2603.26932v1`. -/
abbrev matrixCoker {R : Type u} [CommRing R] {n m : ℕ} (X : Matrix (Fin n) (Fin m) R) : Type u :=
  (Fin n → R) ⧸ LinearMap.range (Matrix.mulVecLin X)

theorem matrixCoker_def {R : Type u} [CommRing R] {n m : ℕ} (X : Matrix (Fin n) (Fin m) R) :
    matrixCoker X = ((Fin n → R) ⧸ LinearMap.range (Matrix.mulVecLin X)) := rfl

/-- The canonical quotient map `R^n →ₗ[R] matrixCoker X`. -/
@[expose] def matrixCokerMk {R : Type u} [CommRing R] {n m : ℕ} (X : Matrix (Fin n) (Fin m) R) :
    (Fin n → R) →ₗ[R] matrixCoker X :=
  Submodule.mkQ (LinearMap.range (Matrix.mulVecLin X))

theorem matrixCokerMk_def {R : Type u} [CommRing R] {n m : ℕ} (X : Matrix (Fin n) (Fin m) R) :
    matrixCokerMk X = Submodule.mkQ (LinearMap.range (Matrix.mulVecLin X)) := rfl

/-- Surjectivity of the cokernel quotient projection `matrixCokerMk X`. -/
theorem matrixCokerMk_surjective {R : Type u} [CommRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) : Function.Surjective (matrixCokerMk X) :=
  Submodule.mkQ_surjective _

@[simp] theorem ker_matrixCokerMk {R : Type u} [CommRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) :
    LinearMap.ker (matrixCokerMk X) = LinearMap.range (Matrix.mulVecLin X) := Submodule.ker_mkQ _

@[simp] theorem matrixCokerMk_mulVec {R : Type u} [CommRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (v : Fin m → R) : matrixCokerMk X (X *ᵥ v) = 0 := by
  rw [← LinearMap.mem_ker, ker_matrixCokerMk]; exact ⟨v, rfl⟩

theorem matrixCokerMk_eq_zero_iff {R : Type u} [CommRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (w : Fin n → R) :
    matrixCokerMk X w = 0 ↔ ∃ v : Fin m → R, X *ᵥ v = w := by
  rw [← LinearMap.mem_ker, ker_matrixCokerMk, LinearMap.mem_range]; rfl

/-- Horizontal concatenation `[X | Z]` of an `n × m` matrix `X` and an `n × k` matrix `Z`. -/
@[expose] def concatCols {R : Type u} {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R) :
    Matrix (Fin n) (Fin (m + k)) R :=
  Matrix.of fun i j ↦ Sum.elim (X i) (Z i) (finSumFinEquiv.symm j)

theorem concatCols_def {R : Type u} {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R) :
    concatCols X Z = Matrix.of fun i j ↦ Sum.elim (X i) (Z i) (finSumFinEquiv.symm j) := rfl

@[simp] theorem concatCols_apply {R : Type u} {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R) (i : Fin n) (j : Fin (m + k)) :
    concatCols X Z i j = Sum.elim (X i) (Z i) (finSumFinEquiv.symm j) := rfl

theorem concatCols_apply_castAdd {R : Type u} {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R) (i : Fin n) (j : Fin m) :
    concatCols X Z i (Fin.castAdd k j) = X i j := by
  change Sum.elim (X i) (Z i) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = X i j; simp

theorem concatCols_apply_natAdd {R : Type u} {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R) (i : Fin n) (j : Fin k) :
    concatCols X Z i (Fin.natAdd m j) = Z i j := by
  change Sum.elim (X i) (Z i) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = Z i j; simp

@[simp] theorem mulVec_concatCols {R : Type u} [CommRing R] {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R) (u : Fin (m + k) → R) :
    concatCols X Z *ᵥ u =
      X *ᵥ (fun j ↦ u (Fin.castAdd k j)) + Z *ᵥ (fun j ↦ u (Fin.natAdd m j)) := by
  ext i; simp only [mulVec, dotProduct, concatCols_apply, Pi.add_apply]
  rw [← finSumFinEquiv.sum_comp]; simp [Fintype.sum_sum_type]

/-- Cokernel `\mathrm{coker}(X, Z)` of the horizontally concatenated matrix `[X | Z]`. -/
abbrev matrixPairCoker {R : Type u} [CommRing R] {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R) : Type u :=
  matrixCoker (concatCols X Z)

theorem matrixPairCoker_def {R : Type u} [CommRing R] {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R) :
    matrixPairCoker X Z = matrixCoker (concatCols X Z) := rfl

/-- Single-column `n × 1` matrix associated to a vector `z : Fin n → R`. -/
@[expose] def vecToCol {R : Type u} {n : ℕ} (z : Fin n → R) : Matrix (Fin n) (Fin 1) R :=
  Matrix.of fun i _ ↦ z i

theorem vecToCol_def {R : Type u} {n : ℕ} (z : Fin n → R) :
    vecToCol z = Matrix.of fun i _ ↦ z i := rfl

@[simp] theorem vecToCol_apply {R : Type u} {n : ℕ} (z : Fin n → R) (i : Fin n) (j : Fin 1) :
    vecToCol z i j = z i := rfl

@[simp] theorem mulVec_vecToCol {R : Type u} [CommRing R] {n : ℕ} (z : Fin n → R) (c : Fin 1 → R) :
    vecToCol z *ᵥ c = c 0 • z := by ext i; simp [mulVec, dotProduct, mul_comm]

/-- Cokernel `\mathrm{coker}(X, z)` of `X` augmented by a single column vector `z`. -/
abbrev matrixVecCoker {R : Type u} [CommRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (z : Fin n → R) : Type u :=
  matrixPairCoker X (vecToCol z)

theorem matrixVecCoker_def {R : Type u} [CommRing R] {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (z : Fin n → R) :
    matrixVecCoker X z = matrixPairCoker X (vecToCol z) := rfl

/-- Column-space decomposition `\mathrm{Im}[X | Z] = \mathrm{Im}(X) + \mathrm{Im}(Z)`. -/
theorem range_mulVecLin_concatCols {R : Type u} [CommRing R] {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) R) (Z : Matrix (Fin n) (Fin k) R) :
    LinearMap.range (Matrix.mulVecLin (concatCols X Z)) =
      LinearMap.range (Matrix.mulVecLin X) ⊔ LinearMap.range (Matrix.mulVecLin Z) := by
  ext w; rw [Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨X *ᵥ (fun j ↦ u (Fin.castAdd k j)), ⟨_, rfl⟩,
      Z *ᵥ (fun j ↦ u (Fin.natAdd m j)), ⟨_, rfl⟩, (mulVec_concatCols X Z u).symm⟩
  · rintro ⟨_, ⟨u₁, rfl⟩, _, ⟨u₂, rfl⟩, rfl⟩
    refine ⟨Sum.elim u₁ u₂ ∘ finSumFinEquiv.symm, ?_⟩
    change concatCols X Z *ᵥ (Sum.elim u₁ u₂ ∘ finSumFinEquiv.symm) = X *ᵥ u₁ + Z *ᵥ u₂
    rw [mulVec_concatCols]; congr 1
    · congr 1; ext j
      change Sum.elim u₁ u₂ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = u₁ j; simp
    · congr 1; ext j
      change Sum.elim u₁ u₂ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = u₂ j; simp

/-- The column space of `vecToCol z` is the `R`-span of `z`. -/
theorem range_mulVecLin_vecToCol {R : Type u} [CommRing R] {n : ℕ} (z : Fin n → R) :
    LinearMap.range (Matrix.mulVecLin (vecToCol z)) = Submodule.span R {z} := by
  ext w; rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, hc ▸ (mulVec_vecToCol z c).symm⟩,
    fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, ha ▸ mulVec_vecToCol z (fun _ ↦ a)⟩⟩

/-- The characteristic linear pencil `M - X • 1` in `Matrix (Fin n) (Fin n) R[X]`
from Section 2.1 of `arXiv:2603.26932v1`. -/
@[expose] noncomputable def charLinearMatrix {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R[X] :=
  M.map (Polynomial.C : R →+* R[X]) - (Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X])

theorem charLinearMatrix_def {R : Type u} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    charLinearMatrix M = M.map (Polynomial.C : R →+* R[X]) -
      (Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) := rfl

@[simp] theorem charLinearMatrix_apply {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    charLinearMatrix M i j =
      Polynomial.C (M i j) - if i = j then (Polynomial.X : R[X]) else 0 := by
  simp [charLinearMatrix, Matrix.one_apply]

@[simp] theorem charLinearMatrix_mulVec {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (w : Fin n → R[X]) :
    charLinearMatrix M *ᵥ w =
      M.map (Polynomial.C : R →+* R[X]) *ᵥ w - (Polynomial.X : R[X]) • w := by
  ext i; simp only [charLinearMatrix_def, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply]

/-- The `R[X]`-module structure on `R^n` induced by `Q(X) • v = Q(M) *ᵥ v`, realized via
`Module.AEval R (Fin n → R) (Matrix.mulVecLin M)`. -/
abbrev MatrixActionModule {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Type u :=
  Module.AEval R (Fin n → R) (Matrix.mulVecLin M)

/-- The canonical `R`-linear identification `(Fin n → R) ≃ₗ[R] MatrixActionModule M`. -/
@[expose] def MatrixActionModule.ofVec {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (Fin n → R) ≃ₗ[R] MatrixActionModule M :=
  Module.AEval.of R (Fin n → R) (Matrix.mulVecLin M)

/-- Action of the indeterminate `X` on `MatrixActionModule M` as left multiplication by `M`. -/
theorem MatrixActionModule.X_smul_ofVec {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    (Polynomial.X : R[X]) • MatrixActionModule.ofVec M v =
      MatrixActionModule.ofVec M (M *ᵥ v) :=
  Module.AEval.X_smul_of (Matrix.mulVecLin M) v

/-- Action of a polynomial `Q ∈ R[X]` on `MatrixActionModule M` via `Q(M) *ᵥ v`. -/
theorem MatrixActionModule.smul_ofVec {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (Q : R[X]) (v : Fin n → R) :
    Q • MatrixActionModule.ofVec M v =
      MatrixActionModule.ofVec M ((Polynomial.aeval M Q) *ᵥ v) := by
  rw [MatrixActionModule.ofVec, ← Module.AEval.of_aeval_smul]; congr 1
  have hAlg : Matrix.mulVecLin M = (Matrix.toLinAlgEquiv' (R := R) (n := Fin n)) M := rfl
  rw [hAlg, Polynomial.aeval_algHom_apply]; rfl

/-- Constant-polynomial coordinate embedding `R^n →ₗ[R] R[X]^n`, `v i ↦ C (v i)`. -/
@[expose] noncomputable def embedConstVec {R : Type u} [CommRing R] {n : ℕ} :
    (Fin n → R) →ₗ[R] (Fin n → R[X]) where
  toFun v i := Polynomial.C (v i)
  map_add' u v := by ext i; simp
  map_smul' r v := by ext i; simp [Algebra.smul_def]

@[simp] theorem embedConstVec_apply {R : Type u} [CommRing R] {n : ℕ} (v : Fin n → R) (i : Fin n) :
    embedConstVec v i = Polynomial.C (v i) := rfl

private noncomputable def evalPolyVecAt {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (Fin n → R[X]) →ₗ[R] (Fin n → R) where
  toFun w := ∑ j : Fin n, (Polynomial.aeval M (w j)) *ᵥ Pi.single j 1
  map_add' _ _ := by simp only [Pi.add_apply, map_add, add_mulVec, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, map_smul, smul_mulVec, RingHom.id_apply, Finset.smul_sum]

private theorem evalPolyVecAt_embedConstVec {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : evalPolyVecAt M (embedConstVec v) = v := by
  ext i
  simp only [evalPolyVecAt, LinearMap.coe_mk, AddHom.coe_mk, embedConstVec_apply, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_boole, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem evalPolyVecAt_charLinearMatrix_mulVec {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (w : Fin n → R[X]) :
    evalPolyVecAt M (charLinearMatrix M *ᵥ w) = 0 := by
  have hmap : evalPolyVecAt M (M.map (Polynomial.C : R →+* R[X]) *ᵥ w) =
      evalPolyVecAt M ((Polynomial.X : R[X]) • w) := by
    simp only [evalPolyVecAt, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, map_apply,
      Pi.smul_apply, smul_eq_mul, map_sum, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul, one_mul]
    calc
      ∑ j : Fin n, (∑ k : Fin n, M j k • aeval M (w k)) *ᵥ Pi.single j (1 : R)
        = ∑ j : Fin n, ∑ k : Fin n, M j k • (aeval M (w k) *ᵥ Pi.single j (1 : R)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ext i
            simp only [mulVec, dotProduct, Pi.single_apply, mul_boole, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = ∑ k : Fin n, ∑ j : Fin n, aeval M (w k) *ᵥ (M j k • Pi.single j (1 : R)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun j _ ↦ (mulVec_smul ..).symm
      _ = ∑ k : Fin n, aeval M (w k) *ᵥ (M *ᵥ Pi.single k (1 : R)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mulVec_sum]; congr 1; ext i; simp [mulVec, dotProduct, Pi.single_apply]
      _ = ∑ k : Fin n, (M * aeval M (w k)) *ᵥ Pi.single k (1 : R) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hcomm := ((Commute.all (w k) Polynomial.X).map (Polynomial.aeval M)).eq
            rw [aeval_X] at hcomm; rw [mulVec_mulVec, hcomm]
  rw [charLinearMatrix_mulVec, map_sub, hmap, sub_self]

private theorem charLinearMatrix_embedConstVec {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    embedConstVec (M *ᵥ v) - (Polynomial.X : R[X]) • embedConstVec v =
      charLinearMatrix M *ᵥ embedConstVec v := by
  rw [charLinearMatrix_mulVec]; congr 1; ext i; simp [embedConstVec, mulVec, dotProduct]

private noncomputable def constToCokerLinear {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (Fin n → R) →ₗ[R] matrixCoker (charLinearMatrix M) :=
  (matrixCokerMk (charLinearMatrix M)).restrictScalars R ∘ₗ embedConstVec

private theorem constToCokerLinear_mulVec {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    constToCokerLinear M (M *ᵥ v) = (Polynomial.X : R[X]) • constToCokerLinear M v := by
  rw [← sub_eq_zero]
  change matrixCokerMk (charLinearMatrix M)
    (embedConstVec (M *ᵥ v) - (Polynomial.X : R[X]) • embedConstVec v) = 0
  rw [charLinearMatrix_embedConstVec, matrixCokerMk_mulVec]

private theorem constToCokerLinear_bijective {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Function.Bijective (constToCokerLinear M) := by
  let g : matrixCoker (charLinearMatrix M) →ₗ[R] (Fin n → R) :=
    Submodule.liftQ ((LinearMap.range (Matrix.mulVecLin (charLinearMatrix M))).restrictScalars R)
      (evalPolyVecAt M) (by rintro _ ⟨w, rfl⟩; exact evalPolyVecAt_charLinearMatrix_mulVec M w)
  have hleft : Function.LeftInverse g (constToCokerLinear M) := evalPolyVecAt_embedConstVec M
  refine ⟨hleft.injective, fun y ↦ ?_⟩
  obtain ⟨w, rfl⟩ := matrixCokerMk_surjective (charLinearMatrix M) y
  let F : MatrixActionModule M →ₗ[R[X]] matrixCoker (charLinearMatrix M) :=
    LinearMap.ofAEval (Matrix.mulVecLin M) (constToCokerLinear M) (constToCokerLinear_mulVec M)
  refine ⟨(MatrixActionModule.ofVec M).symm
    (∑ i : Fin n, w i • MatrixActionModule.ofVec M (Pi.single i (1 : R))), ?_⟩
  have hF : ∀ x, constToCokerLinear M ((MatrixActionModule.ofVec M).symm x) = F x := fun _ ↦ rfl
  rw [hF, map_sum]
  have hw : w = ∑ i : Fin n, w i • embedConstVec (Pi.single i (1 : R)) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [F.map_smul, (matrixCokerMk (charLinearMatrix M)).map_smul]; rfl

/-- The `R[X]`-linear isomorphism `MatrixActionModule M ≃ₗ[R[X]] matrixCoker (M - X • 1)`
induced by the commutative diagram in Section 2.1 of `arXiv:2603.26932v1`. -/
noncomputable def matrixActionEquivCoker {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    MatrixActionModule M ≃ₗ[R[X]] matrixCoker (charLinearMatrix M) :=
  LinearEquiv.ofAEval (Matrix.mulVecLin M)
    (LinearEquiv.ofBijective (constToCokerLinear M) (constToCokerLinear_bijective M))
    (constToCokerLinear_mulVec M)

/-- Diagram commutativity from Section 2.1 of `arXiv:2603.26932v1`: `matrixActionEquivCoker M`
agrees with the constant embedding `embedConstVec` followed by `matrixCokerMk`. -/
@[simp] theorem matrixActionEquivCoker_ofVec {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    matrixActionEquivCoker M (MatrixActionModule.ofVec M v) =
      matrixCokerMk (charLinearMatrix M) (embedConstVec v) := by
  simp [matrixActionEquivCoker, constToCokerLinear, MatrixActionModule.ofVec, LinearEquiv.ofAEval,
    LinearMap.ofAEval]

/-! ### Section 2.2: Profinite ring completion and its Haar probability measure -/

/-- Ideals `I ◁ R` of finite index (`Finite (R ⧸ I)`), written `\mathcal{F}` in Section 2.2 of
`arXiv:2603.26932v1`. -/
abbrev FinIndexIdeal (R : Type u) [CommRing R] : Type u :=
  { I : Ideal R // Finite (R ⧸ I) }

/-- Discrete topological wrapper around the finite quotient ring `R ⧸ I.1` for `I : FinIndexIdeal R`
(avoiding orphan topological/measurable instances on `Ideal.Quotient`). -/
@[expose] def FinQuotient {R : Type u} [CommRing R] (I : FinIndexIdeal R) : Type u := R ⧸ I.1

namespace FinQuotient

instance instCommRing {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    CommRing (FinQuotient I) := inferInstanceAs (CommRing (R ⧸ I.1))
instance instAlgebra {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    Algebra R (FinQuotient I) := inferInstanceAs (Algebra R (R ⧸ I.1))
instance instFinite {R : Type u} [CommRing R] (I : FinIndexIdeal R) : Finite (FinQuotient I) := I.2
noncomputable instance instFintype {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    Fintype (FinQuotient I) := Fintype.ofFinite (FinQuotient I)
instance instTopologicalSpace {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    TopologicalSpace (FinQuotient I) := ⊥
instance instDiscreteTopology {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    DiscreteTopology (FinQuotient I) := ⟨rfl⟩
instance instIsTopologicalRing {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    IsTopologicalRing (FinQuotient I) := DiscreteTopology.topologicalRing
instance instMeasurableSpace {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    MeasurableSpace (FinQuotient I) := borel (FinQuotient I)
instance instBorelSpace {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    BorelSpace (FinQuotient I) := ⟨rfl⟩

/-- Canonical `R`-algebra identification `FinQuotient I ≃ₐ[R] R ⧸ I.1`. -/
@[expose] def equivQuotient {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    FinQuotient I ≃ₐ[R] R ⧸ I.1 := AlgEquiv.refl

end FinQuotient

/-- The quotient morphism `R ⧸ I →ₐ[R] R ⧸ J` for `I ≤ J` in `FinIndexIdeal R`. -/
@[expose] def finQuotFactor {R : Type u} [CommRing R] {I J : FinIndexIdeal R} (h : I.1 ≤ J.1) :
    FinQuotient I →ₐ[R] FinQuotient J := Ideal.Quotient.factorₐ R h

/-- The `R`-subalgebra of compatible families inside `∀ I : FinIndexIdeal R, FinQuotient I`. -/
@[expose] def profiniteSubalgebra (R : Type u) [CommRing R] :
    Subalgebra R (∀ I : FinIndexIdeal R, FinQuotient I) where
  carrier := { r | ∀ ⦃I J : FinIndexIdeal R⦄ (h : I.1 ≤ J.1), finQuotFactor h (r I) = r J }
  mul_mem' {a b} ha hb _ _ h := by simp [map_mul, ha h, hb h]
  one_mem' _ _ _ := map_one _
  add_mem' {a b} ha hb _ _ h := by simp [map_add, ha h, hb h]
  zero_mem' _ _ _ := map_zero _
  algebraMap_mem' x I J h := by
    change Ideal.Quotient.factor h (Ideal.Quotient.mk I.1 x) = Ideal.Quotient.mk J.1 x; rfl

/-- The profinite completion `\widehat{R}` of a commutative ring `R`, defined as the inverse limit
of all finite quotients `R ⧸ I` (`eq: Def_ProfiniteCompletion` in `arXiv:2603.26932v1`). -/
@[expose] def ProfiniteRingCompletion (R : Type u) [CommRing R] : Type u := profiniteSubalgebra R

namespace ProfiniteRingCompletion

instance instCommRing (R : Type u) [CommRing R] : CommRing (ProfiniteRingCompletion R) :=
  inferInstanceAs (CommRing (profiniteSubalgebra R))
instance instAlgebra (R : Type u) [CommRing R] : Algebra R (ProfiniteRingCompletion R) :=
  inferInstanceAs (Algebra R (profiniteSubalgebra R))
instance instTopologicalSpace (R : Type u) [CommRing R] :
    TopologicalSpace (ProfiniteRingCompletion R) :=
  inferInstanceAs (TopologicalSpace (profiniteSubalgebra R))
instance instT2Space (R : Type u) [CommRing R] : T2Space (ProfiniteRingCompletion R) :=
  inferInstanceAs (T2Space (profiniteSubalgebra R))
instance instIsTopologicalRing (R : Type u) [CommRing R] :
    IsTopologicalRing (ProfiniteRingCompletion R) :=
  Subring.instIsTopologicalRing (profiniteSubalgebra R).toSubring
instance instIsTopologicalAddGroup (R : Type u) [CommRing R] :
    IsTopologicalAddGroup (ProfiniteRingCompletion R) := IsTopologicalRing.isTopologicalAddGroup

/-- Closedness of the compatible-family subalgebra inside the product of finite quotients. -/
theorem isClosed_carrier (R : Type u) [CommRing R] :
    IsClosed (profiniteSubalgebra R : Set (∀ I : FinIndexIdeal R, FinQuotient I)) := by
  change IsClosed { r : ∀ I : FinIndexIdeal R, FinQuotient I |
    ∀ (I J : FinIndexIdeal R) (h : I.1 ≤ J.1), finQuotFactor h (r I) = r J }
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun I ↦ isClosed_iInter fun J ↦ isClosed_iInter fun h ↦ ?_
  exact isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply I)) (continuous_apply J)

instance instCompactSpace (R : Type u) [CommRing R] : CompactSpace (ProfiniteRingCompletion R) :=
  isCompact_iff_compactSpace.mp (isClosed_carrier R).isCompact
instance instMeasurableSpace (R : Type u) [CommRing R] :
    MeasurableSpace (ProfiniteRingCompletion R) := borel (ProfiniteRingCompletion R)
instance instBorelSpace (R : Type u) [CommRing R] : BorelSpace (ProfiniteRingCompletion R) := ⟨rfl⟩

end ProfiniteRingCompletion

/-- Continuous `R`-algebra projection `ProfiniteRingCompletion R →ₐ[R] FinQuotient I`. -/
@[expose] def profiniteProjFin {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    ProfiniteRingCompletion R →ₐ[R] FinQuotient I where
  toFun r := r.1 I
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

/-- Continuity of the coordinate projection `profiniteProjFin I` onto the discrete finite quotient
`FinQuotient I`. -/
theorem continuous_profiniteProjFin {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    Continuous (profiniteProjFin I) := (continuous_apply I).comp continuous_subtype_val

/-- Canonical `R`-algebra projection `ProfiniteRingCompletion R →ₐ[R] R ⧸ I.1`. -/
@[expose] def profiniteProj {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    ProfiniteRingCompletion R →ₐ[R] R ⧸ I.1 :=
  (FinQuotient.equivQuotient I).toAlgHom.comp (profiniteProjFin I)

@[ext] theorem ProfiniteRingCompletion.ext {R : Type u} [CommRing R]
    {x y : ProfiniteRingCompletion R}
    (h : ∀ I : FinIndexIdeal R, profiniteProj I x = profiniteProj I y) : x = y :=
  Subtype.ext (_root_.funext h)

@[simp] theorem profiniteProj_algebraMap {R : Type u} [CommRing R] (I : FinIndexIdeal R) (x : R) :
    profiniteProj I (algebraMap R (ProfiniteRingCompletion R) x) = Ideal.Quotient.mk I.1 x := rfl

/-- Compatibility of `profiniteProj` with quotient transition maps for `I ≤ J`. -/
theorem profiniteProj_compat {R : Type u} [CommRing R] {I J : FinIndexIdeal R}
    (h : I.1 ≤ J.1) (r : ProfiniteRingCompletion R) :
    Ideal.Quotient.factor h (profiniteProj I r) = profiniteProj J r := r.2 h

/-- Every finite quotient projection `profiniteProj I` is surjective (already on `R`). -/
theorem profiniteProj_surjective {R : Type u} [CommRing R] (I : FinIndexIdeal R) :
    Function.Surjective (profiniteProj I) := fun q ↦
  let ⟨x, hx⟩ := Ideal.Quotient.mk_surjective q; ⟨algebraMap R (ProfiniteRingCompletion R) x, hx⟩

/-- Every preimage of a set in `R ⧸ I.1` under `profiniteProj I` is open in
`ProfiniteRingCompletion R`. -/
theorem isOpen_profiniteProj_preimage {R : Type u} [CommRing R] (I : FinIndexIdeal R)
    (S : Set (R ⧸ I.1)) : IsOpen (profiniteProj I ⁻¹' S) :=
  (isOpen_discrete ((FinQuotient.equivQuotient I) ⁻¹' S)).preimage (continuous_profiniteProjFin I)

/-- General uniqueness of additive Haar probability measures on compact topological additive groups.
-/
theorem eq_addHaarMeasure_top_of_isAddLeftInvariant
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] :
    μ = Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G) := by
  let ν := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have hsmul : μ = Measure.addHaarScalarFactor μ ν • ν :=
    Measure.isAddInvariant_eq_smul_of_compactSpace μ ν
  have huniv : μ Set.univ = 1 := measure_univ
  have hνuniv : ν Set.univ = 1 := Measure.addHaarMeasure_self (K₀ := ⊤)
  rw [hsmul, smul_apply, hνuniv, ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_eq_one]
    at huniv
  rw [hsmul, huniv, one_smul]

/-- General uniform pushforward law for any surjective additive homomorphism `f : G →+ Q` onto a
finite group `Q` with open kernel on a topological additive group `G`. -/
theorem haar_preimage_of_surjective_open_ker
    {G Q : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup Q] [Finite Q]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (f : G →+ Q) (hf_surj : Function.Surjective f) (hker_open : IsOpen (f ⁻¹' {0})) (S : Set Q) :
    μ { g : G | f g ∈ S } = (Nat.card S : ENNReal) / (Nat.card Q : ENNReal) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcoset : ∀ q : Q, IsOpen (f ⁻¹' {q}) ∧ μ (f ⁻¹' {q}) = μ (f ⁻¹' {0}) := fun q ↦ by
    obtain ⟨g₀, rfl⟩ := hf_surj q
    have hpre : f ⁻¹' {f g₀} = (-g₀ + ·) ⁻¹' (f ⁻¹' {0}) := by
      ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, map_add, map_neg]
      exact ⟨fun h ↦ by simp [h], fun h ↦ (neg_add_eq_zero.mp h).symm⟩
    rw [hpre]; exact ⟨hker_open.preimage (continuous_const.add continuous_id),
      measure_preimage_add μ (-g₀) (f ⁻¹' {0})⟩
  have hmeas : ∀ q : Q, MeasurableSet (f ⁻¹' {q}) := fun q ↦ (hcoset q).1.measurableSet
  have hdisj : ∀ ⦃q₁ q₂ : Q⦄, q₁ ≠ q₂ → Disjoint (f ⁻¹' ({q₁} : Set Q)) (f ⁻¹' {q₂}) :=
    fun _ _ hne ↦ Disjoint.preimage f (Set.disjoint_singleton.mpr hne)
  have huniv_eq : (Set.univ : Set G) = ⋃ q ∈ (Finset.univ : Finset Q), f ⁻¹' {q} := by ext g; simp
  have hsum_univ : (1 : ENNReal) = (Nat.card Q : ENNReal) * μ (f ⁻¹' {0}) := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = ∑ q ∈ (Finset.univ : Finset Q), μ (f ⁻¹' {q}) := by
            rw [huniv_eq, measure_biUnion_finset (fun _ _ _ _ hne ↦ hdisj hne) fun q _ ↦ hmeas q]
      _ = ∑ _q ∈ (Finset.univ : Finset Q), μ (f ⁻¹' {0}) :=
            Finset.sum_congr rfl fun q _ ↦ (hcoset q).2
      _ = (Nat.card Q : ENNReal) * μ (f ⁻¹' {0}) := by simp [Nat.card_eq_fintype_card]
  let SF : Finset Q := S.toFinite.toFinset
  have hS_eq : { g : G | f g ∈ S } = ⋃ q ∈ SF, f ⁻¹' {q} := by ext g; simp [SF]
  have hcardS : (SF.card : ENNReal) = (Nat.card S : ENNReal) := by
    norm_cast; rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S S.toFinite]
  have hQ0 : (Nat.card Q : ENNReal) ≠ 0 := by simp [Nat.card_eq_fintype_card, Fintype.card_ne_zero]
  have hker_val : μ (f ⁻¹' {0}) = (1 : ENNReal) / (Nat.card Q : ENNReal) :=
    (ENNReal.eq_div_iff hQ0 (ENNReal.natCast_ne_top _)).mpr hsum_univ.symm
  calc μ { g : G | f g ∈ S } = ∑ q ∈ SF, μ (f ⁻¹' {q}) := by
        rw [hS_eq, measure_biUnion_finset (fun _ _ _ _ hne ↦ hdisj hne) fun q _ ↦ hmeas q]
    _ = ∑ _q ∈ SF, μ (f ⁻¹' {0}) := Finset.sum_congr rfl fun q _ ↦ (hcoset q).2
    _ = (SF.card : ENNReal) * ((1 : ENNReal) / (Nat.card Q : ENNReal)) := by simp [hker_val]
    _ = (Nat.card S : ENNReal) / (Nat.card Q : ENNReal) := by rw [hcardS, mul_one_div]

/-- The unique additive Haar probability measure on `ProfiniteRingCompletion R`. -/
@[expose] noncomputable def profiniteHaar (R : Type u) [CommRing R] :
    Measure (ProfiniteRingCompletion R) :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (ProfiniteRingCompletion R))

theorem profiniteHaar_def (R : Type u) [CommRing R] : profiniteHaar R =
    Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (ProfiniteRingCompletion R)) :=
  rfl

instance instIsAddHaarMeasureProfiniteHaar (R : Type u) [CommRing R] :
    (profiniteHaar R).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure ⊤
instance instIsAddLeftInvariantProfiniteHaar (R : Type u) [CommRing R] :
    (profiniteHaar R).IsAddLeftInvariant := inferInstance
instance instIsProbabilityMeasureProfiniteHaar (R : Type u) [CommRing R] :
    IsProbabilityMeasure (profiniteHaar R) := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩

/-- Uniqueness of the additive Haar probability measure on `ProfiniteRingCompletion R`. -/
theorem eq_profiniteHaar_of_isAddLeftInvariant {R : Type u} [CommRing R]
    (μ : Measure (ProfiniteRingCompletion R)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] :
    μ = profiniteHaar R := eq_addHaarMeasure_top_of_isAddLeftInvariant μ

/-- Uniform finite-quotient law (`eq: Def_HaarProperty` in `arXiv:2603.26932v1`): `profiniteHaar R`
pushes forward under `profiniteProj I` to the uniform distribution on `R ⧸ I.1`. -/
theorem profiniteHaar_proj_preimage {R : Type u} [CommRing R]
    (I : FinIndexIdeal R) (S : Set (R ⧸ I.1)) :
    profiniteHaar R { r : ProfiniteRingCompletion R | profiniteProj I r ∈ S } =
      (Nat.card S : ENNReal) / (Nat.card (R ⧸ I.1) : ENNReal) := by
  have : Finite (R ⧸ I.1) := I.2
  exact haar_preimage_of_surjective_open_ker (profiniteHaar R)
    (profiniteProj I).toAddMonoidHom (profiniteProj_surjective I)
    (isOpen_profiniteProj_preimage I {0}) S

/-- Real-valued probability version of `profiniteHaar_proj_preimage` (`eq: Def_HaarProperty`). -/
theorem profiniteHaar_real_proj_preimage {R : Type u} [CommRing R]
    (I : FinIndexIdeal R) (S : Set (R ⧸ I.1)) :
    (profiniteHaar R).real { r : ProfiniteRingCompletion R | profiniteProj I r ∈ S } =
      (Nat.card S : ℝ) / (Nat.card (R ⧸ I.1) : ℝ) := by
  rw [measureReal_def, profiniteHaar_proj_preimage, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- General product-Haar theorem: for a countable family of compact second-countable Hausdorff
topological additive groups, `Measure.infinitePi` of their Haar probability measures equals the
pushforward of the Haar probability measure under any continuous surjective additive homomorphism.
-/
theorem map_addHaar_eq_infinitePi
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalAddGroup (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, (μ i).IsAddLeftInvariant]
    (f : G →+ ∀ i, X i) (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)).map f =
      Measure.infinitePi μ := by
  let _ : IsProbabilityMeasure
      (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) :=
    ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  let _ : IsProbabilityMeasure
      (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (∀ i, X i))) :=
    ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  have hleft : (Measure.infinitePi μ).IsAddLeftInvariant := by
    rw [← forall_measure_preimage_add_iff]; intro g A hA
    have hmeas_add : Measurable (g + · : (∀ i, X i) → ∀ i, X i) :=
      (continuous_const.add continuous_id).measurable
    have heq : (Measure.infinitePi μ).map (g + ·) = Measure.infinitePi μ := by
      refine Measure.eq_infinitePi μ fun s t ht ↦ ?_
      rw [Measure.map_apply hmeas_add (.pi s.countable_toSet fun i _ ↦ ht i)]
      have hpre : (g + ·) ⁻¹' Set.pi s t = Set.pi s (fun i ↦ (g i + ·) ⁻¹' t i) := by
        ext x; simp [Set.mem_pi]
      rw [hpre, Measure.infinitePi_pi μ fun i _ ↦ (ht i).preimage (by fun_prop)]
      exact Finset.prod_congr rfl fun i _ ↦ measure_preimage_add (μ i) (g i) (t i)
    rw [← Measure.map_apply hmeas_add hA, heq]
  have hPiEq : Measure.infinitePi μ =
      Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (∀ i, X i)) :=
    eq_addHaarMeasure_top_of_isAddLeftInvariant (Measure.infinitePi μ)
  have hmp := f.measurePreserving
    (μ := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G))
    (ν := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (∀ i, X i)))
    hf_cont hf_surj (by rw [measure_univ, measure_univ])
  rw [hPiEq, hmp.map_eq]

/-! ### General Chinese remainder decomposition of `ProfiniteRingCompletion` into adic pieces -/

/-- Compatibility of `AdicCompletion.evalₐ` across exponents `m ≤ n`. -/
theorem factor_evalₐ_of_le {R : Type u} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨u, rfl⟩ := AdicCompletion.mk_surjective I R x
  simp only [AdicCompletion.evalₐ_mk]; exact AdicCompletion.Ideal.mk_eq_mk I hle u

/-- For a finitely generated ideal `I`, the kernel of the level-`n` quotient evaluation
`AdicCompletion.evalₐ I n` equals the `n`-th power of the extended ideal in `AdicCompletion I R`. -/
theorem ker_evalₐ_eq_map_pow {R : Type u} [CommRing R] (I : Ideal R) (hfg : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  ext x
  have heq : (I ^ n • ⊤ : Ideal R) = I ^ n := by simp
  have hker : AdicCompletion.evalₐ I n x = 0 ↔ AdicCompletion.eval I R n x = 0 := by
    change (Ideal.quotientEquivAlgOfEq R heq) (AdicCompletion.eval I R n x) = 0 ↔ _
    exact map_eq_zero_iff _ (Ideal.quotientEquivAlgOfEq R heq).injective
  change AdicCompletion.evalₐ I n x = 0 ↔ x ∈ (I.map (algebraMap R (AdicCompletion I R))) ^ n
  rw [hker, ← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval hfg,
    Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow]

private theorem profiniteProj_pow_compat {R : Type u} [CommRing R]
    (I : Ideal R) (hfin : ∀ n : ℕ, Finite (R ⧸ I ^ n)) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow I hle).comp (profiniteProj ⟨I ^ n, hfin n⟩).toRingHom =
      (profiniteProj ⟨I ^ m, hfin m⟩).toRingHom := by
  ext r
  exact profiniteProj_compat (I := ⟨I ^ n, hfin n⟩) (J := ⟨I ^ m, hfin m⟩)
    (Ideal.pow_le_pow_right hle) r

/-- Canonical `R`-algebra homomorphism from `ProfiniteRingCompletion R` to `AdicCompletion I R`
when every quotient `R ⧸ I ^ n` is finite. -/
noncomputable def profiniteToAdicPiece {R : Type u} [CommRing R]
    (I : Ideal R) (hfin : ∀ n : ℕ, Finite (R ⧸ I ^ n)) :
    ProfiniteRingCompletion R →ₐ[R] AdicCompletion I R :=
  { AdicCompletion.liftRingHom I (fun n ↦ (profiniteProj ⟨I ^ n, hfin n⟩).toRingHom)
      (profiniteProj_pow_compat I hfin) with
    commutes' := fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
      have h := AdicCompletion.evalₐ_liftRingHom I
        (fun m ↦ (profiniteProj ⟨I ^ m, hfin m⟩).toRingHom)
        (profiniteProj_pow_compat I hfin) n (algebraMap R (ProfiniteRingCompletion R) x)
      exact h.trans (AdicCompletion.evalₐ_of I n x).symm }

@[simp] theorem evalₐ_profiniteToAdicPiece {R : Type u} [CommRing R]
    (I : Ideal R) (hfin : ∀ n : ℕ, Finite (R ⧸ I ^ n)) (n : ℕ) (r : ProfiniteRingCompletion R) :
    AdicCompletion.evalₐ I n (profiniteToAdicPiece I hfin r) =
      profiniteProj ⟨I ^ n, hfin n⟩ r :=
  AdicCompletion.evalₐ_liftRingHom I (fun m ↦ (profiniteProj ⟨I ^ m, hfin m⟩).toRingHom)
    (profiniteProj_pow_compat I hfin) n r

/-- Continuity of `profiniteToAdicPiece I hfin` when `I` is finitely generated and
`AdicCompletion I R` carries the adic topology of the extended ideal. -/
theorem continuous_profiniteToAdicPiece {R : Type u} [CommRing R]
    (I : Ideal R) (hfin : ∀ n : ℕ, Finite (R ⧸ I ^ n)) (hfg : I.FG)
    [TopologicalSpace (AdicCompletion I R)]
    (hadic : IsAdic (I.map (algebraMap R (AdicCompletion I R)))) :
    Continuous (profiniteToAdicPiece I hfin) := by
  refine continuous_iff_continuousAt.mpr fun r ↦ ?_
  rw [ContinuousAt, (hadic.hasBasis_nhds (profiniteToAdicPiece I hfin r)).tendsto_right_iff]
  intro n _
  let In : FinIndexIdeal R := ⟨I ^ n, hfin n⟩
  refine Filter.eventually_of_mem
    ((isOpen_profiniteProj_preimage In {profiniteProj In r}).mem_nhds rfl) fun s hs ↦ ?_
  refine ⟨profiniteToAdicPiece I hfin (s - r), ?_, by dsimp only; rw [map_sub, add_sub_cancel]⟩
  rw [← ker_evalₐ_eq_map_pow I hfg n]
  change AdicCompletion.evalₐ I n (profiniteToAdicPiece I hfin (s - r)) = 0
  rw [evalₐ_profiniteToAdicPiece, map_sub, sub_eq_zero]; exact hs

private theorem nilradical_nilpotent_of_finite_commRing (A : Type*) [CommRing A] [Finite A] :
    ∃ k : ℕ, nilradical A ^ k = ⊥ := by
  have : IsArtinianRing A := isArtinian_of_finite
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  refine ⟨k, le_bot_iff.mp ((Ideal.pow_right_mono ?_ k).trans_eq hk)⟩
  intro x hx
  rw [IsArtinianRing.nilradical_eq_iInf, Ideal.mem_iInf] at hx
  rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]; exact fun J hJ ↦ hx ⟨J, hJ⟩

private noncomputable def artinianQuotEquivPi {R : Type u} [CommRing R] (I : FinIndexIdeal R)
    (k : ℕ) (hk : nilradical (R ⧸ I.1) ^ k = ⊥) :
    (R ⧸ I.1) ≃+* ∀ M : MaximalSpectrum (R ⧸ I.1), (R ⧸ I.1) ⧸ M.asIdeal ^ k :=
  have : Finite (R ⧸ I.1) := I.2
  have : IsArtinianRing (R ⧸ I.1) := isArtinian_of_finite
  (AlgEquiv.quotientBot (R ⧸ I.1) (R ⧸ I.1)).symm.toRingEquiv.trans
    ((Ideal.quotEquivOfEq hk.symm).trans
      (IsArtinianRing.quotNilradicalPowEquivPi (R ⧸ I.1) k).toRingEquiv)

private theorem artinianQuotEquivPi_apply {R : Type u} [CommRing R] (I : FinIndexIdeal R)
    (k : ℕ) (hk : nilradical (R ⧸ I.1) ^ k = ⊥) (a : R ⧸ I.1)
    (M : MaximalSpectrum (R ⧸ I.1)) :
    artinianQuotEquivPi I k hk a M = Ideal.Quotient.mk (M.asIdeal ^ k) a := rfl

private theorem exists_maxIdealIdx_of_quotient {R : Type u} [CommRing R] {ι : Type*}
    (𝔪 : ι → Ideal R) (hsurj : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M) → ∃ i : ι, 𝔪 i = M)
    (I : FinIndexIdeal R) (M : MaximalSpectrum (R ⧸ I.1)) :
    ∃ i : ι, 𝔪 i = M.asIdeal.comap (Ideal.Quotient.mk I.1) := by
  have : Finite (R ⧸ I.1) := I.2
  have hle : I.1 ≤ M.asIdeal.comap (Ideal.Quotient.mk I.1) := fun x hx ↦ by
    simp only [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx, Submodule.zero_mem]
  exact hsurj _ (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    (Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle))

private theorem map_maxIdealPow_le {R : Type u} [CommRing R] {I : Ideal R}
    {M : Ideal (R ⧸ I)} {𝔪₀ : Ideal R} (h : 𝔪₀ = M.comap (Ideal.Quotient.mk I)) (k : ℕ) :
    (𝔪₀ ^ k).map (Ideal.Quotient.mk I) ≤ M ^ k := by
  rw [Ideal.map_pow, h]
  exact Ideal.pow_right_mono
    (by rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]) k

private theorem profiniteToAdicPiece_pi_injective {R : Type u} [CommRing R] {ι : Type*}
    (𝔪 : ι → Ideal R) (hfin : ∀ (i : ι) (k : ℕ), Finite (R ⧸ (𝔪 i) ^ k))
    (hsurj : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M) → ∃ i : ι, 𝔪 i = M) :
    Function.Injective (AlgHom.pi fun i ↦ profiniteToAdicPiece (𝔪 i) (hfin i)) := by
  let Φ := AlgHom.pi fun i ↦ profiniteToAdicPiece (𝔪 i) (hfin i)
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro r hr; ext I; rw [map_zero]
  have : Finite (R ⧸ I.1) := I.2
  obtain ⟨k, hk⟩ := nilradical_nilpotent_of_finite_commRing (R ⧸ I.1)
  refine (artinianQuotEquivPi I k hk).injective (funext fun M ↦ ?_)
  rw [map_zero, Pi.zero_apply, artinianQuotEquivPi_apply]
  obtain ⟨i, hi⟩ := exists_maxIdealIdx_of_quotient 𝔪 hsurj I M
  let K : Ideal R := I.1 ⊔ (𝔪 i) ^ k
  let Kfin : FinIndexIdeal R :=
    ⟨K, Finite.of_surjective _ (Ideal.Quotient.factor_surjective le_sup_left)⟩
  let ρ : R ⧸ K →+* (R ⧸ I.1) ⧸ M.asIdeal ^ k :=
    Ideal.Quotient.lift K ((Ideal.Quotient.mk (M.asIdeal ^ k)).comp (Ideal.Quotient.mk I.1))
      fun x hx ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hx₁, zero_add]
        exact map_maxIdealPow_le hi k (Ideal.mem_map_of_mem _ hx₂)
  have hρ_mk : ∀ a : R ⧸ I.1,
      Ideal.Quotient.mk (M.asIdeal ^ k) a = ρ (Ideal.Quotient.factor le_sup_left a) := by
    intro a; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a; rfl
  rw [hρ_mk, profiniteProj_compat (I := I) (J := Kfin) le_sup_left r,
    ← profiniteProj_compat (I := ⟨(𝔪 i) ^ k, hfin i k⟩) (J := Kfin) le_sup_right r,
    ← evalₐ_profiniteToAdicPiece]
  have hr_i : Φ r i = 0 := congr_fun hr i
  change ρ (Ideal.Quotient.factor le_sup_right (AdicCompletion.evalₐ (𝔪 i) k (Φ r i))) = 0
  rw [hr_i, map_zero, map_zero, map_zero]

private theorem profiniteToAdicPiece_pi_surjective {R : Type u} [CommRing R] {ι : Type*}
    (𝔪 : ι → Ideal R) (hmax : ∀ i : ι, (𝔪 i).IsMaximal) (hinj : Function.Injective 𝔪)
    (hfin : ∀ (i : ι) (k : ℕ), Finite (R ⧸ (𝔪 i) ^ k))
    (hsurj : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M) → ∃ i : ι, 𝔪 i = M) :
    Function.Surjective (AlgHom.pi fun i ↦ profiniteToAdicPiece (𝔪 i) (hfin i)) := by
  let Φ := AlgHom.pi fun i ↦ profiniteToAdicPiece (𝔪 i) (hfin i)
  let idxOf (I : FinIndexIdeal R) (M : MaximalSpectrum (R ⧸ I.1)) : ι :=
    Classical.choose (exists_maxIdealIdx_of_quotient 𝔪 hsurj I M)
  have hidxOf (I : FinIndexIdeal R) (M : MaximalSpectrum (R ⧸ I.1)) :
      𝔪 (idxOf I M) = M.asIdeal.comap (Ideal.Quotient.mk I.1) :=
    Classical.choose_spec (exists_maxIdealIdx_of_quotient 𝔪 hsurj I M)
  let ψ (I : FinIndexIdeal R) (M : MaximalSpectrum (R ⧸ I.1)) (k : ℕ) :
      R ⧸ (𝔪 (idxOf I M)) ^ k →+* (R ⧸ I.1) ⧸ M.asIdeal ^ k :=
    Ideal.Quotient.lift ((𝔪 (idxOf I M)) ^ k)
      ((Ideal.Quotient.mk (M.asIdeal ^ k)).comp (Ideal.Quotient.mk I.1)) fun x hx ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact map_maxIdealPow_le (hidxOf I M) k (Ideal.mem_map_of_mem _ hx)
  intro y
  let kOf (I : FinIndexIdeal R) : ℕ :=
    have : Finite (R ⧸ I.1) := I.2
    Classical.choose (nilradical_nilpotent_of_finite_commRing (R ⧸ I.1))
  have hkOf (I : FinIndexIdeal R) : nilradical (R ⧸ I.1) ^ kOf I = ⊥ := by
    have : Finite (R ⧸ I.1) := I.2
    exact Classical.choose_spec (nilradical_nilpotent_of_finite_commRing (R ⧸ I.1))
  let buildAt (I : FinIndexIdeal R) (k : ℕ) (hk : nilradical (R ⧸ I.1) ^ k = ⊥) : R ⧸ I.1 :=
    (artinianQuotEquivPi I k hk).symm fun M ↦
      ψ I M k (AdicCompletion.evalₐ (𝔪 (idxOf I M)) k (y (idxOf I M)))
  have hbuild_apply (I : FinIndexIdeal R) (k : ℕ) (hk : nilradical (R ⧸ I.1) ^ k = ⊥)
      (M : MaximalSpectrum (R ⧸ I.1)) :
      Ideal.Quotient.mk (M.asIdeal ^ k) (buildAt I k hk) =
        ψ I M k (AdicCompletion.evalₐ (𝔪 (idxOf I M)) k (y (idxOf I M))) := by
    change artinianQuotEquivPi I k hk (buildAt I k hk) M = _; simp [buildAt]
  have hbuild_indep (I : FinIndexIdeal R) {k k' : ℕ} (hle : k ≤ k')
      (hk : nilradical (R ⧸ I.1) ^ k = ⊥) (hk' : nilradical (R ⧸ I.1) ^ k' = ⊥) :
      buildAt I k' hk' = buildAt I k hk := by
    refine (artinianQuotEquivPi I k hk).injective (funext fun M ↦ ?_)
    simp only [artinianQuotEquivPi_apply]
    have hfac : Ideal.Quotient.mk (M.asIdeal ^ k) (buildAt I k' hk') =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right hle)
          (Ideal.Quotient.mk (M.asIdeal ^ k') (buildAt I k' hk')) := rfl
    rw [hfac, hbuild_apply, hbuild_apply]
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalₐ (𝔪 (idxOf I M)) k' (y (idxOf I M)))
    rw [← factor_evalₐ_of_le (𝔪 (idxOf I M)) hle (y (idxOf I M)), ← hz]; rfl
  let rVal : ∀ I : FinIndexIdeal R, FinQuotient I := fun I ↦ buildAt I (kOf I) (hkOf I)
  have hr_compat : ∀ ⦃I J : FinIndexIdeal R⦄ (h : I.1 ≤ J.1),
      finQuotFactor h (rVal I) = rVal J := by
    intro I J h
    let k := max (kOf I) (kOf J)
    have hk_left : kOf I ≤ k := le_max_left _ _
    have hk_right : kOf J ≤ k := le_max_right _ _
    have hkI : nilradical (R ⧸ I.1) ^ k = ⊥ :=
      le_bot_iff.mp ((Ideal.pow_le_pow_right hk_left).trans (hkOf I).le)
    have hkJ : nilradical (R ⧸ J.1) ^ k = ⊥ :=
      le_bot_iff.mp ((Ideal.pow_le_pow_right hk_right).trans (hkOf J).le)
    change Ideal.Quotient.factor h (buildAt I (kOf I) (hkOf I)) = buildAt J (kOf J) (hkOf J)
    rw [← hbuild_indep I hk_left (hkOf I) hkI, ← hbuild_indep J hk_right (hkOf J) hkJ]
    refine (artinianQuotEquivPi J k hkJ).injective (funext fun MJ ↦ ?_)
    simp only [artinianQuotEquivPi_apply, hbuild_apply J k hkJ MJ]
    let fIJ : (R ⧸ I.1) →+* (R ⧸ J.1) := Ideal.Quotient.factor h
    have hfIJ_surj : Function.Surjective fIJ := Ideal.Quotient.factor_surjective h
    let MI : MaximalSpectrum (R ⧸ I.1) :=
      ⟨MJ.asIdeal.comap fIJ, Ideal.comap_isMaximal_of_surjective fIJ hfIJ_surj⟩
    have hidx_eq : idxOf I MI = idxOf J MJ := by
      apply hinj; rw [hidxOf I MI, hidxOf J MJ]; ext x; simp [MI, fIJ]
    let fPow : (R ⧸ I.1) ⧸ MI.asIdeal ^ k →+* (R ⧸ J.1) ⧸ MJ.asIdeal ^ k :=
      Ideal.Quotient.lift (MI.asIdeal ^ k) ((Ideal.Quotient.mk (MJ.asIdeal ^ k)).comp fIJ)
        fun a ha ↦ by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          have hmap : (MI.asIdeal ^ k).map fIJ ≤ MJ.asIdeal ^ k := by
            rw [Ideal.map_pow]
            exact Ideal.pow_right_mono (by rw [Ideal.map_comap_of_surjective fIJ hfIJ_surj]) k
          exact hmap (Ideal.mem_map_of_mem fIJ ha)
    have hfPow_mk : ∀ a : R ⧸ I.1,
        Ideal.Quotient.mk (MJ.asIdeal ^ k) (fIJ a) =
          fPow (Ideal.Quotient.mk (MI.asIdeal ^ k) a) := fun _ ↦ rfl
    rw [hfPow_mk, hbuild_apply I k hkI MI]
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalₐ (𝔪 (idxOf J MJ)) k (y (idxOf J MJ)))
    have hgen : ∀ j : ι, j = idxOf J MJ →
        AdicCompletion.evalₐ (𝔪 j) k (y j) = Ideal.Quotient.mk ((𝔪 j) ^ k) z := by
      rintro _ rfl; exact hz.symm
    rw [hgen (idxOf I MI) hidx_eq, ← hz]; rfl
  let r : ProfiniteRingCompletion R := ⟨rVal, hr_compat⟩
  refine ⟨r, funext fun i₀ ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_⟩
  rw [show Φ r i₀ = profiniteToAdicPiece (𝔪 i₀) (hfin i₀) r from rfl, evalₐ_profiniteToAdicPiece]
  let In : FinIndexIdeal R := ⟨(𝔪 i₀) ^ n, hfin i₀ n⟩
  let k := max (kOf In) n
  have hk_left : kOf In ≤ k := le_max_left _ _
  have hkIn : nilradical (R ⧸ In.1) ^ k = ⊥ :=
    le_bot_iff.mp ((Ideal.pow_le_pow_right hk_left).trans (hkOf In).le)
  change buildAt In (kOf In) (hkOf In) = AdicCompletion.evalₐ (𝔪 i₀) n (y i₀)
  rw [← hbuild_indep In hk_left (hkOf In) hkIn]
  refine (artinianQuotEquivPi In k hkIn).injective (funext fun M ↦ ?_)
  simp only [artinianQuotEquivPi_apply, hbuild_apply In k hkIn M]
  have hi_eq : idxOf In M = i₀ := by
    apply hinj
    have hle_pow : (𝔪 i₀) ^ n ≤ 𝔪 (idxOf In M) := by
      rw [hidxOf In M]; intro x (hx : x ∈ In.1)
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact M.asIdeal.zero_mem
    exact ((hmax i₀).eq_of_le (hmax (idxOf In M)).ne_top
      ((hmax (idxOf In M)).isPrime.le_of_pow_le hle_pow)).symm
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (𝔪 i₀) k (y i₀))
  have hy_n : AdicCompletion.evalₐ (𝔪 i₀) n (y i₀) = Ideal.Quotient.mk ((𝔪 i₀) ^ n) z := by
    rw [← factor_evalₐ_of_le (𝔪 i₀) (le_max_right (kOf In) n) (y i₀), ← hz]; rfl
  have hgen : ∀ j : ι, j = i₀ →
      AdicCompletion.evalₐ (𝔪 j) k (y j) = Ideal.Quotient.mk ((𝔪 j) ^ k) z := by
    rintro _ rfl; exact hz.symm
  rw [hy_n, hgen (idxOf In M) hi_eq]; rfl

/-- If `𝔪 : ι → Ideal R` bijects onto the maximal ideals of `R` with finite residue field and
every power `(𝔪 i) ^ k` has finite quotient, then `ProfiniteRingCompletion R` is canonically
isomorphic as an `R`-algebra to `∀ i : ι, AdicCompletion (𝔪 i) R`. -/
noncomputable def profiniteEquivPiAdic {R : Type u} [CommRing R] {ι : Type*}
    (𝔪 : ι → Ideal R) (hmax : ∀ i : ι, (𝔪 i).IsMaximal) (hinj : Function.Injective 𝔪)
    (hfin : ∀ (i : ι) (k : ℕ), Finite (R ⧸ (𝔪 i) ^ k))
    (hsurj : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M) → ∃ i : ι, 𝔪 i = M) :
    ProfiniteRingCompletion R ≃ₐ[R] ∀ i : ι, AdicCompletion (𝔪 i) R :=
  AlgEquiv.ofBijective (AlgHom.pi fun i ↦ profiniteToAdicPiece (𝔪 i) (hfin i))
    ⟨profiniteToAdicPiece_pi_injective 𝔪 hfin hsurj,
      profiniteToAdicPiece_pi_surjective 𝔪 hmax hinj hfin hsurj⟩

@[simp] theorem profiniteEquivPiAdic_apply {R : Type u} [CommRing R] {ι : Type*}
    (𝔪 : ι → Ideal R) (hmax : ∀ i : ι, (𝔪 i).IsMaximal) (hinj : Function.Injective 𝔪)
    (hfin : ∀ (i : ι) (k : ℕ), Finite (R ⧸ (𝔪 i) ^ k))
    (hsurj : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M) → ∃ i : ι, 𝔪 i = M)
    (r : ProfiniteRingCompletion R) (i : ι) :
    profiniteEquivPiAdic 𝔪 hmax hinj hfin hsurj r i = profiniteToAdicPiece (𝔪 i) (hfin i) r :=
  AlgHom.pi_apply (fun j ↦ profiniteToAdicPiece (𝔪 j) (hfin j)) r i

/-- Continuity of `profiniteEquivPiAdic` when every maximal ideal `𝔪 i` is finitely generated
and each factor `AdicCompletion (𝔪 i) R` carries the adic topology of the extended ideal. -/
theorem continuous_profiniteEquivPiAdic {R : Type u} [CommRing R] {ι : Type*}
    (𝔪 : ι → Ideal R) (hmax : ∀ i : ι, (𝔪 i).IsMaximal) (hinj : Function.Injective 𝔪)
    (hfin : ∀ (i : ι) (k : ℕ), Finite (R ⧸ (𝔪 i) ^ k))
    (hsurj : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M) → ∃ i : ι, 𝔪 i = M)
    (hfg : ∀ i : ι, (𝔪 i).FG) [∀ i, TopologicalSpace (AdicCompletion (𝔪 i) R)]
    (hadic : ∀ i : ι, IsAdic ((𝔪 i).map (algebraMap R (AdicCompletion (𝔪 i) R)))) :
    Continuous (profiniteEquivPiAdic 𝔪 hmax hinj hfin hsurj) :=
  continuous_pi fun i ↦ continuous_profiniteToAdicPiece (𝔪 i) (hfin i) (hfg i) (hadic i)

/-- Homeomorphism upgrade of `profiniteEquivPiAdic` when every `AdicCompletion (𝔪 i) R` carries
its Hausdorff adic topology. -/
noncomputable def profiniteHomeomorphPiAdic {R : Type u} [CommRing R] {ι : Type*}
    (𝔪 : ι → Ideal R) (hmax : ∀ i : ι, (𝔪 i).IsMaximal) (hinj : Function.Injective 𝔪)
    (hfin : ∀ (i : ι) (k : ℕ), Finite (R ⧸ (𝔪 i) ^ k))
    (hsurj : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M) → ∃ i : ι, 𝔪 i = M)
    (hfg : ∀ i : ι, (𝔪 i).FG) [∀ i, TopologicalSpace (AdicCompletion (𝔪 i) R)]
    [∀ i, T2Space (AdicCompletion (𝔪 i) R)]
    (hadic : ∀ i : ι, IsAdic ((𝔪 i).map (algebraMap R (AdicCompletion (𝔪 i) R)))) :
    ProfiniteRingCompletion R ≃ₜ ∀ i : ι, AdicCompletion (𝔪 i) R :=
  (continuous_profiniteEquivPiAdic 𝔪 hmax hinj hfin hsurj hfg hadic).homeoOfEquivCompactToT2
    (f := (profiniteEquivPiAdic 𝔪 hmax hinj hfin hsurj).toEquiv)

/-! ### Section 2.2.1 (Part 1): Special case `R = ℤ` and `p`-adic integers -/

/-- Scoped `Fact` instance making `p.1.Prime` available for `p : Nat.Primes` inside the paper
namespace without polluting the global instance table. -/
scoped instance instFactPrimeNatPrimes (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- Wrapper equipping `ℤ_[p]` with its Borel `MeasurableSpace` inside the paper namespace
(preserving zero orphan global instances on `PadicInt`). -/
@[expose] def PadicIntBorel (p : ℕ) [Fact p.Prime] : Type := ℤ_[p]

namespace PadicIntBorel

noncomputable instance instCommRing (p : ℕ) [Fact p.Prime] : CommRing (PadicIntBorel p) :=
  inferInstanceAs (CommRing ℤ_[p])
noncomputable instance instMetricSpace (p : ℕ) [Fact p.Prime] : MetricSpace (PadicIntBorel p) :=
  inferInstanceAs (MetricSpace ℤ_[p])
instance instCompactSpace (p : ℕ) [Fact p.Prime] : CompactSpace (PadicIntBorel p) :=
  inferInstanceAs (CompactSpace ℤ_[p])
instance instIsTopologicalRing (p : ℕ) [Fact p.Prime] : IsTopologicalRing (PadicIntBorel p) :=
  inferInstanceAs (IsTopologicalRing ℤ_[p])
instance instIsTopologicalAddGroup (p : ℕ) [Fact p.Prime] :
    IsTopologicalAddGroup (PadicIntBorel p) := IsTopologicalRing.isTopologicalAddGroup
noncomputable instance instSecondCountableTopology (p : ℕ) [Fact p.Prime] :
    SecondCountableTopology (PadicIntBorel p) :=
  UniformSpace.secondCountable_of_separable (PadicIntBorel p)
noncomputable instance instMeasurableSpace (p : ℕ) [Fact p.Prime] :
    MeasurableSpace (PadicIntBorel p) := borel (PadicIntBorel p)
instance instBorelSpace (p : ℕ) [Fact p.Prime] : BorelSpace (PadicIntBorel p) := ⟨rfl⟩

/-- Canonical ring isomorphism `PadicIntBorel p ≃+* ℤ_[p]`. -/
@[expose] noncomputable def equivPadicInt (p : ℕ) [Fact p.Prime] : PadicIntBorel p ≃+* ℤ_[p] :=
  RingEquiv.refl ℤ_[p]

/-- Canonical homeomorphism `PadicIntBorel p ≃ₜ ℤ_[p]`. -/
@[expose] noncomputable def homeomorphPadicInt (p : ℕ) [Fact p.Prime] : PadicIntBorel p ≃ₜ ℤ_[p] :=
  Homeomorph.refl ℤ_[p]

end PadicIntBorel

/-- The unique additive Haar probability measure on `ℤ_[p]` (`PadicIntBorel p`). -/
@[expose] noncomputable def padicHaar (p : ℕ) [Fact p.Prime] : Measure (PadicIntBorel p) :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (PadicIntBorel p))

theorem padicHaar_def (p : ℕ) [Fact p.Prime] :
    padicHaar p =
      Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (PadicIntBorel p)) := rfl

instance instIsAddHaarMeasurePadicHaar (p : ℕ) [Fact p.Prime] :
    (padicHaar p).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure ⊤
instance instIsAddLeftInvariantPadicHaar (p : ℕ) [Fact p.Prime] :
    (padicHaar p).IsAddLeftInvariant := inferInstance
instance instIsProbabilityMeasurePadicHaar (p : ℕ) [Fact p.Prime] :
    IsProbabilityMeasure (padicHaar p) := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩

private theorem dist_le_pow_of_toZModPow_eq {p n : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) :
    dist x y ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]; exact h

/-- Preimages under `PadicInt.toZModPow n` are open in `ℤ_[p]`. -/
theorem isOpen_toZModPow_preimage (p n : ℕ) [Fact p.Prime] (S : Set (ZMod (p ^ n))) :
    IsOpen ((PadicInt.toZModPow (p := p) n : ℤ_[p] → ZMod (p ^ n)) ⁻¹' S) := by
  rw [Metric.isOpen_iff]; intro x hx
  refine ⟨(p : ℝ) ^ (-(n : ℤ)), zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _,
    fun y hy ↦ ?_⟩
  have heq : PadicInt.toZModPow n y = PadicInt.toZModPow n x := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]; exact hy.le
  rw [Set.mem_preimage] at hx ⊢; rwa [heq]

/-- Uniform pushforward of `padicHaar p` onto `ZMod (p ^ n)` under `PadicInt.toZModPow n`. -/
theorem padicHaar_toZModPow_preimage (p n : ℕ) [Fact p.Prime] (S : Set (ZMod (p ^ n))) :
    padicHaar p { x : PadicIntBorel p | PadicInt.toZModPow n x ∈ S } =
      (Nat.card S : ENNReal) / (p ^ n : ENNReal) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  let φ : PadicIntBorel p →+ ZMod (p ^ n) :=
    ((PadicInt.toZModPow (p := p) n).comp (PadicIntBorel.equivPadicInt p).toRingHom).toAddMonoidHom
  have hsurj : Function.Surjective φ := fun a ↦ ⟨(a.val : PadicIntBorel p), by
    change PadicInt.toZModPow n (PadicIntBorel.equivPadicInt p (a.val : PadicIntBorel p)) = a
    rw [map_natCast, map_natCast, ZMod.natCast_zmod_val]⟩
  have hopen : IsOpen (φ ⁻¹' {0}) :=
    (isOpen_toZModPow_preimage p n {0}).preimage (PadicIntBorel.homeomorphPadicInt p).continuous
  have h := haar_preimage_of_surjective_open_ker (padicHaar p) φ hsurj hopen S
  rwa [Nat.card_zmod, Nat.cast_pow] at h

private theorem int_span_pow_eq (p n : ℕ) :
    (Ideal.span {(p : ℤ)} ^ n : Ideal ℤ) = Ideal.span {((p ^ n : ℕ) : ℤ)} := by
  rw [Ideal.span_singleton_pow, Nat.cast_pow]

/-- Finiteness of the quotient `ℤ ⧸ (pℤ)^k` for a prime `p`. -/
theorem finite_int_quot_pow (p : Nat.Primes) (k : ℕ) :
    Finite (ℤ ⧸ Ideal.span {(p.1 : ℤ)} ^ k) := by
  have : NeZero (p.1 ^ k) := ⟨pow_ne_zero k p.2.ne_zero⟩; rw [int_span_pow_eq]
  exact Finite.of_equiv (ZMod (p.1 ^ k)) (Int.quotientSpanNatEquivZMod (p.1 ^ k)).symm.toEquiv

private noncomputable def adicIntQuotEquiv (p n : ℕ) :
    (ℤ ⧸ Ideal.span {(p : ℤ)} ^ n) ≃+* ZMod (p ^ n) :=
  (Ideal.quotEquivOfEq (int_span_pow_eq p n)).trans (Int.quotientSpanNatEquivZMod (p ^ n))

private theorem adicIntLiftCompat (p : ℕ) (k1 k2 : ℕ) (hk : k1 ≤ k2) :
    (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k1))).comp
      ((adicIntQuotEquiv p k2).toRingHom.comp
        (AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) k2).toRingHom) =
      (adicIntQuotEquiv p k1).toRingHom.comp
        (AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) k1).toRingHom := by
  ext x
  change ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k1))
    (adicIntQuotEquiv p k2 (AdicCompletion.evalₐ _ k2 x)) =
    adicIntQuotEquiv p k1 (AdicCompletion.evalₐ _ k1 x)
  rw [← factor_evalₐ_of_le _ hk x]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {(p : ℤ)}) k2 x)
  rw [← hz, Ideal.Quotient.factor_mk]
  exact map_intCast (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k1))) z

private noncomputable def adicCompletionIntEquivPadicInt (p : ℕ) [Fact p.Prime] :
    AdicCompletion (Ideal.span {(p : ℤ)}) ℤ ≃+* ℤ_[p] :=
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let g : ∀ n : ℕ, ℤ_[p] →+* ℤ ⧸ I ^ n := fun n ↦
    (adicIntQuotEquiv p n).symm.toRingHom.comp (PadicInt.toZModPow n)
  have hg_compat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow I hle).comp (g n) = g m := by
    intro m n hle; ext x; apply (adicIntQuotEquiv p m).injective
    change adicIntQuotEquiv p m (Ideal.Quotient.factor (Ideal.pow_le_pow_right hle)
      ((adicIntQuotEquiv p n).symm (PadicInt.toZModPow n x))) =
      adicIntQuotEquiv p m ((adicIntQuotEquiv p m).symm (PadicInt.toZModPow m x))
    rw [RingEquiv.apply_symm_apply]
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (PadicInt.toZModPow n x)
    have hsymm : (adicIntQuotEquiv p n).symm (PadicInt.toZModPow n x) =
        Ideal.Quotient.mk (I ^ n) z :=
      (adicIntQuotEquiv p n).injective (by rw [RingEquiv.apply_symm_apply]; exact hz.symm)
    rw [hsymm, Ideal.Quotient.factor_mk]
    have hcast := PadicInt.cast_toZModPow m n hle x
    rwa [← hz, ZMod.cast_intCast (pow_dvd_pow p hle)] at hcast
  let fromPadic : ℤ_[p] →+* AdicCompletion I ℤ := AdicCompletion.liftRingHom I g hg_compat
  { PadicInt.lift (adicIntLiftCompat p) with
    invFun := fromPadic
    left_inv := fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
      have hspec := congr_fun (congr_arg DFunLike.coe
        (PadicInt.lift_spec (adicIntLiftCompat p) n)) x
      change AdicCompletion.evalₐ I n (fromPadic (PadicInt.lift (adicIntLiftCompat p) x)) = _
      rw [AdicCompletion.evalₐ_liftRingHom]
      change (adicIntQuotEquiv p n).symm
        (PadicInt.toZModPow n (PadicInt.lift (adicIntLiftCompat p) x)) = _
      change PadicInt.toZModPow n (PadicInt.lift (adicIntLiftCompat p) x) =
        adicIntQuotEquiv p n (AdicCompletion.evalₐ I n x) at hspec
      rw [hspec, RingEquiv.symm_apply_apply]
    right_inv := fun x ↦ PadicInt.ext_of_toZModPow.mp fun n ↦ by
      have hspec := congr_fun (congr_arg DFunLike.coe
        (PadicInt.lift_spec (adicIntLiftCompat p) n)) (fromPadic x)
      change PadicInt.toZModPow n (PadicInt.lift (adicIntLiftCompat p) (fromPadic x)) = _
      change PadicInt.toZModPow n (PadicInt.lift (adicIntLiftCompat p) (fromPadic x)) =
        adicIntQuotEquiv p n (AdicCompletion.evalₐ I n (fromPadic x)) at hspec
      rw [hspec, AdicCompletion.evalₐ_liftRingHom]
      exact RingEquiv.apply_symm_apply (adicIntQuotEquiv p n) (PadicInt.toZModPow n x) }

private theorem int_span_prime_isMaximal (p : Nat.Primes) :
    (Ideal.span {(p.1 : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible
    (Int.prime_iff_natAbs_prime.mpr (by simpa using p.2)).irreducible

private theorem int_span_prime_injective :
    Function.Injective (fun p : Nat.Primes ↦ Ideal.span {(p.1 : ℤ)}) := by
  intro p₁ p₂ (h : Ideal.span {(p₁.1 : ℤ)} = Ideal.span {(p₂.1 : ℤ)})
  have hmem₁ : (p₂.1 : ℤ) ∈ Ideal.span {(p₁.1 : ℤ)} := h ▸ Ideal.mem_span_singleton_self _
  have hmem₂ : (p₁.1 : ℤ) ∈ Ideal.span {(p₂.1 : ℤ)} := h.symm ▸ Ideal.mem_span_singleton_self _
  exact Subtype.ext (Nat.dvd_antisymm
    (Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp hmem₁))
    (Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp hmem₂)))

private theorem exists_prime_of_int_isMaximal (M : Ideal ℤ) (hM : M.IsMaximal)
    (_ : Finite (ℤ ⧸ M)) : ∃ p : Nat.Primes, Ideal.span {(p.1 : ℤ)} = M := by
  obtain ⟨a, rfl⟩ := Submodule.IsPrincipal.principal M
  have ha0 : a ≠ 0 := by
    rintro rfl
    have : Infinite (ℤ ⧸ Ideal.span {(0 : ℤ)}) :=
      Infinite.of_injective (fun n : ℤ ↦ Ideal.Quotient.mk _ n) fun x y hxy ↦
        sub_eq_zero.mp (zero_dvd_iff.mp (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hxy)))
    exact not_finite (ℤ ⧸ Ideal.span {(0 : ℤ)})
  have hp_int : Prime a := (Ideal.span_singleton_prime ha0).mp hM.isPrime
  refine ⟨⟨a.natAbs, Int.prime_iff_natAbs_prime.mp hp_int⟩, ?_⟩
  change Ideal.span {((a.natAbs : ℕ) : ℤ)} = Ideal.span {a}; exact Int.span_natAbs a

/-- Ring isomorphism `\widehat{ℤ} ≃+* ∏_{p\text{ prime}} ℤ_[p]` from Section 2.2.1 of
`arXiv:2603.26932v1`. -/
noncomputable def profiniteIntRingEquiv :
    ProfiniteRingCompletion ℤ ≃+* ∀ p : Nat.Primes, ℤ_[p.1] :=
  (profiniteEquivPiAdic (fun p : Nat.Primes ↦ Ideal.span {(p.1 : ℤ)})
    int_span_prime_isMaximal int_span_prime_injective finite_int_quot_pow
    exists_prime_of_int_isMaximal).toRingEquiv.trans
    (RingEquiv.piCongrRight fun p ↦ adicCompletionIntEquivPadicInt p.1)

@[simp] theorem toZModPow_profiniteIntRingEquiv (r : ProfiniteRingCompletion ℤ)
    (p : Nat.Primes) (n : ℕ) :
    PadicInt.toZModPow n (profiniteIntRingEquiv r p) =
      Int.quotientSpanNatEquivZMod (p.1 ^ n)
        (Ideal.quotEquivOfEq
          ((Ideal.span_singleton_pow (p.1 : ℤ) n).trans
            (congr_arg (fun z : ℤ ↦ Ideal.span {z}) (Nat.cast_pow p.1 n).symm))
          (profiniteProj ⟨Ideal.span {(p.1 : ℤ)} ^ n, finite_int_quot_pow p n⟩ r)) := by
  have hadic : ∀ x : AdicCompletion (Ideal.span {(p.1 : ℤ)}) ℤ,
      PadicInt.toZModPow n (adicCompletionIntEquivPadicInt p.1 x) =
        adicIntQuotEquiv p.1 n (AdicCompletion.evalₐ _ n x) := fun x ↦
    congr_fun (congr_arg DFunLike.coe (PadicInt.lift_spec (adicIntLiftCompat p.1) n)) x
  rw [profiniteIntRingEquiv, RingEquiv.trans_apply, RingEquiv.piCongrRight_apply, hadic]
  simp only [AlgEquiv.coe_toRingEquiv, profiniteEquivPiAdic_apply, evalₐ_profiniteToAdicPiece,
    adicIntQuotEquiv, RingEquiv.trans_apply]

/-- Continuity of the Chinese remainder isomorphism `\widehat{ℤ} ≃+* ∏_p ℤ_[p]`. -/
theorem continuous_profiniteIntRingEquiv : Continuous profiniteIntRingEquiv := by
  refine continuous_pi fun p ↦ continuous_iff_continuousAt.mpr fun r ↦ Metric.tendsto_nhds.mpr ?_
  intro ε hε; obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p.1 hε
  let In : FinIndexIdeal ℤ := ⟨Ideal.span {(p.1 : ℤ)} ^ n, finite_int_quot_pow p n⟩
  refine Filter.eventually_of_mem
    ((isOpen_profiniteProj_preimage In {profiniteProj In r}).mem_nhds rfl) fun s hs ↦ ?_
  have heq : PadicInt.toZModPow n (profiniteIntRingEquiv s p) =
      PadicInt.toZModPow n (profiniteIntRingEquiv r p) := by
    simp only [toZModPow_profiniteIntRingEquiv]; rw [Set.mem_preimage, Set.mem_singleton_iff] at hs
    rw [hs]
  exact (dist_le_pow_of_toZModPow_eq heq).trans_lt hn

/-- Ring isomorphism `\widehat{ℤ} ≃+* ∏_{p\text{ prime}} PadicIntBorel p.1`. -/
noncomputable def profiniteIntBorelRingEquiv :
    ProfiniteRingCompletion ℤ ≃+* ∀ p : Nat.Primes, PadicIntBorel p.1 :=
  profiniteIntRingEquiv.trans
    (RingEquiv.piCongrRight fun p ↦ (PadicIntBorel.equivPadicInt p.1).symm)

@[simp] theorem toZModPow_profiniteIntBorelRingEquiv (r : ProfiniteRingCompletion ℤ)
    (p : Nat.Primes) (n : ℕ) :
    PadicInt.toZModPow n (profiniteIntBorelRingEquiv r p) =
      Int.quotientSpanNatEquivZMod (p.1 ^ n)
        (Ideal.quotEquivOfEq
          ((Ideal.span_singleton_pow (p.1 : ℤ) n).trans
            (congr_arg (fun z : ℤ ↦ Ideal.span {z}) (Nat.cast_pow p.1 n).symm))
          (profiniteProj ⟨Ideal.span {(p.1 : ℤ)} ^ n, finite_int_quot_pow p n⟩ r)) :=
  toZModPow_profiniteIntRingEquiv r p n

/-- Continuity of `profiniteIntBorelRingEquiv`. -/
theorem continuous_profiniteIntBorelRingEquiv : Continuous profiniteIntBorelRingEquiv :=
  continuous_pi fun p ↦ (PadicIntBorel.homeomorphPadicInt p.1).symm.continuous.comp
    ((continuous_apply p).comp continuous_profiniteIntRingEquiv)

/-- Homeomorphism `\widehat{ℤ} ≃ₜ ∏_{p\text{ prime}} PadicIntBorel p.1` upgraded from
`profiniteIntBorelRingEquiv` via compactness of `\widehat{ℤ}`. -/
noncomputable def profiniteIntBorelHomeomorph :
    ProfiniteRingCompletion ℤ ≃ₜ ∀ p : Nat.Primes, PadicIntBorel p.1 :=
  continuous_profiniteIntBorelRingEquiv.homeoOfEquivCompactToT2
    (f := profiniteIntBorelRingEquiv.toEquiv)

@[simp] theorem coe_profiniteIntBorelHomeomorph :
    (profiniteIntBorelHomeomorph : ProfiniteRingCompletion ℤ → ∀ p : Nat.Primes, PadicIntBorel p.1)
      = profiniteIntBorelRingEquiv := by
  rw [← Homeomorph.coe_toEquiv, profiniteIntBorelHomeomorph]; rfl

/-- Product Haar decomposition of `\widehat{ℤ}` (`eq: HaarProfiniteZ` in `arXiv:2603.26932v1`):
under `profiniteIntBorelRingEquiv`, `profiniteHaar ℤ` pushes forward to the infinite product of the
`p`-adic Haar probability measures `padicHaar p`. -/
theorem map_profiniteHaar_int_eq_infinitePi :
    (profiniteHaar ℤ).map profiniteIntBorelRingEquiv =
      Measure.infinitePi (fun p : Nat.Primes ↦ padicHaar p.1) :=
  map_addHaar_eq_infinitePi (fun p : Nat.Primes ↦ padicHaar p.1)
    profiniteIntBorelRingEquiv.toAddMonoidHom continuous_profiniteIntBorelRingEquiv
    profiniteIntBorelRingEquiv.surjective

/-! #### `p`-adic digit expansion and uniform i.i.d. digit Haar law -/

/-- Discrete Borel wrapper around `ZMod n` (`{0, 1, \dots, n - 1}`), avoiding orphan global
topological or measurable instances on `ZMod`. -/
@[expose] def ZModBorel (n : ℕ) : Type := ZMod n

namespace ZModBorel

instance instCommRing (n : ℕ) : CommRing (ZModBorel n) := inferInstanceAs (CommRing (ZMod n))
instance instDecidableEq (n : ℕ) : DecidableEq (ZModBorel n) :=
  inferInstanceAs (DecidableEq (ZMod n))
instance instFintype (n : ℕ) [NeZero n] : Fintype (ZModBorel n) :=
  inferInstanceAs (Fintype (ZMod n))
instance instTopologicalSpace (n : ℕ) : TopologicalSpace (ZModBorel n) := ⊥
instance instDiscreteTopology (n : ℕ) : DiscreteTopology (ZModBorel n) := ⟨rfl⟩
instance instIsTopologicalRing (n : ℕ) : IsTopologicalRing (ZModBorel n) :=
  DiscreteTopology.topologicalRing
instance instIsTopologicalAddGroup (n : ℕ) : IsTopologicalAddGroup (ZModBorel n) :=
  IsTopologicalRing.isTopologicalAddGroup
instance instCompactSpace (n : ℕ) [NeZero n] : CompactSpace (ZModBorel n) := Finite.compactSpace
instance instMeasurableSpace (n : ℕ) : MeasurableSpace (ZModBorel n) := borel (ZModBorel n)
instance instBorelSpace (n : ℕ) : BorelSpace (ZModBorel n) := ⟨rfl⟩

/-- Canonical representative in `{0, 1, \dots, n - 1}` of `c : ZModBorel n` (for `n > 0`). -/
@[expose] def val {n : ℕ} (c : ZModBorel n) : ℕ := ZMod.val (c : ZMod n)

/-- Canonical ring isomorphism `ZModBorel n ≃+* ZMod n`. -/
@[expose] def equivZMod (n : ℕ) : ZModBorel n ≃+* ZMod n := RingEquiv.refl (ZMod n)

end ZModBorel

/-- Uniform (additive Haar) probability measure `\mathrm{Unif}\{0, 1, \dots, p - 1\}` on
`ZModBorel p`. -/
noncomputable def zmodUnifHaar (p : ℕ) [Fact p.Prime] : Measure (ZModBorel p) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (ZModBorel p))

instance instIsAddHaarMeasureZModUnifHaar (p : ℕ) [Fact p.Prime] :
    (zmodUnifHaar p).IsAddHaarMeasure :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; Measure.isAddHaarMeasure_addHaarMeasure ⊤
instance instIsAddLeftInvariantZModUnifHaar (p : ℕ) [Fact p.Prime] :
    (zmodUnifHaar p).IsAddLeftInvariant := inferInstance
instance instIsProbabilityMeasureZModUnifHaar (p : ℕ) [Fact p.Prime] :
    IsProbabilityMeasure (zmodUnifHaar p) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩

@[simp] theorem zmodUnifHaar_apply (p : ℕ) [Fact p.Prime] (S : Set (ZModBorel p)) :
    zmodUnifHaar p S = (Nat.card S : ENNReal) / (p : ENNReal) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h := haar_preimage_of_surjective_open_ker (zmodUnifHaar p)
    (AddMonoidHom.id (ZModBorel p)) Function.surjective_id (isOpen_discrete _) S
  have hcard : Nat.card (ZModBorel p) = p := Nat.card_zmod p; rwa [hcard] at h

theorem zmodUnifHaar_singleton (p : ℕ) [Fact p.Prime] (c : ZModBorel p) :
    zmodUnifHaar p {c} = 1 / (p : ENNReal) := by simp

/-- Summability in `ℤ_[p]` of the `p`-adic digit series `∑_{i=0}^∞ c_i p^i`. -/
theorem summable_padicDigitTerm (p : ℕ) [Fact p.Prime] (c : ℕ → ZModBorel p) :
    Summable (fun i : ℕ ↦ ((c i).val : ℤ_[p]) * (p : ℤ_[p]) ^ i) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hp1 : (p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hp0 hp1) fun i ↦ ?_
  calc ‖((c i).val : ℤ_[p]) * (p : ℤ_[p]) ^ i‖
      ≤ ‖((c i).val : ℤ_[p])‖ * ‖(p : ℤ_[p]) ^ i‖ := norm_mul_le _ _
    _ ≤ 1 * ((p : ℝ)⁻¹) ^ i := by gcongr; exacts [PadicInt.norm_le_one _, by simp [PadicInt.norm_p]]
    _ = ((p : ℝ)⁻¹) ^ i := one_mul _

private noncomputable def padicDigitSum (p : ℕ) [Fact p.Prime] (c : ℕ → ZModBorel p) : ℤ_[p] :=
  ∑' i : ℕ, ((c i).val : ℤ_[p]) * (p : ℤ_[p]) ^ i

private theorem toZModPow_padicDigitSum (p n : ℕ) [Fact p.Prime] (c : ℕ → ZModBorel p) :
    PadicInt.toZModPow n (padicDigitSum p c) =
      ∑ i ∈ Finset.range n, ((c i).val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ i := by
  have hsplit := (summable_padicDigitTerm p c).sum_add_tsum_nat_add n
  have htail : (∑' j : ℕ, ((c (j + n)).val : ℤ_[p]) * (p : ℤ_[p]) ^ (j + n)) =
      (∑' j : ℕ, ((c (j + n)).val : ℤ_[p]) * (p : ℤ_[p]) ^ j) * (p : ℤ_[p]) ^ n := by
    rw [← (summable_padicDigitTerm p (fun j ↦ c (j + n))).tsum_mul_right]
    exact tsum_congr fun j ↦ by rw [pow_add, mul_assoc]
  have hpn : PadicInt.toZModPow n ((p : ℤ_[p]) ^ n) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  rw [padicDigitSum, ← hsplit, htail, map_add, map_mul, hpn, mul_zero, add_zero, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private theorem exists_finDigits_eq_nat (p : ℕ) [Fact p.Prime] :
    ∀ (n m : ℕ), m < p ^ n →
      ∃ d : Fin n → ZModBorel p, (∑ i : Fin n, (d i).val * p ^ (i : ℕ)) = m
  | 0, m, hm => ⟨Fin.elim0, by simp [Nat.lt_one_iff.mp (by simpa using hm)]⟩
  | n + 1, m, hm => by
      obtain ⟨d₀, hd₀⟩ := exists_finDigits_eq_nat p n (m % p ^ n)
        (Nat.mod_lt m (pow_pos (Fact.out : p.Prime).pos n))
      have hq_lt : m / p ^ n < p := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hm)
      let q : ZModBorel p := ((m / p ^ n : ℕ) : ZMod p)
      have hq_val : q.val = m / p ^ n := ZMod.val_natCast_of_lt hq_lt
      refine ⟨Fin.snoc d₀ q, by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, hd₀, hq_val]
        rw [mul_comm (m / p ^ n) (p ^ n), Nat.mod_add_div]⟩

private noncomputable def finDigitsEquivZModPow (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZModBorel p) ≃ ZMod (p ^ n) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  let φ : (Fin n → ZModBorel p) → ZMod (p ^ n) :=
    fun d ↦ ∑ i : Fin n, ((d i).val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (i : ℕ)
  have hsurj : Function.Surjective φ := fun a ↦ by
    obtain ⟨d, hd⟩ := exists_finDigits_eq_nat p n a.val (ZMod.val_lt a)
    have hcast : ((∑ i : Fin n, (d i).val * p ^ (i : ℕ) : ℕ) : ZMod (p ^ n)) = φ d := by simp [φ]
    exact ⟨d, by rw [← hcast, hd, ZMod.natCast_zmod_val]⟩
  have hcard : Fintype.card (Fin n → ZModBorel p) = Fintype.card (ZMod (p ^ n)) := by
    simp only [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    change Nat.card (ZMod p) ^ n = p ^ n; rw [Nat.card_zmod]
  exact Equiv.ofBijective φ ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard⟩)

private theorem continuous_padicDigitSum (p : ℕ) [Fact p.Prime] :
    Continuous (padicDigitSum p) := by
  refine continuous_iff_continuousAt.mpr fun c ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  let U : Set (ℕ → ZModBorel p) := Set.pi (Finset.range n : Set ℕ) (fun i ↦ {c i})
  have hU_open : IsOpen U := isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
  refine Filter.eventually_of_mem (hU_open.mem_nhds (fun _ _ ↦ rfl)) fun c' hc' ↦ ?_
  have heq : PadicInt.toZModPow n (padicDigitSum p c') =
      PadicInt.toZModPow n (padicDigitSum p c) := by
    rw [toZModPow_padicDigitSum, toZModPow_padicDigitSum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [show c' i = c i from hc' i hi]
  exact (dist_le_pow_of_toZModPow_eq heq).trans_lt hn

private theorem bijective_padicDigitSum (p : ℕ) [Fact p.Prime] :
    Function.Bijective (padicDigitSum p) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun c₁ c₂ h ↦ funext fun k ↦ ?_, ?_⟩
  · have hmod := congr_arg (PadicInt.toZModPow (k + 1)) h
    rw [toZModPow_padicDigitSum, toZModPow_padicDigitSum,
      ← Fin.sum_univ_eq_sum_range _ (k + 1), ← Fin.sum_univ_eq_sum_range _ (k + 1)] at hmod
    exact congr_fun ((finDigitsEquivZModPow p (k + 1)).injective hmod) (Fin.last k)
  · have hclosed : IsClosed (Set.range (padicDigitSum p)) :=
      (isCompact_range (continuous_padicDigitSum p)).isClosed
    have hdense : DenseRange (padicDigitSum p) := fun x ↦ Metric.mem_closure_range_iff.mpr
      fun ε hε ↦ by
        obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
        let d := (finDigitsEquivZModPow p n).symm (PadicInt.toZModPow n x)
        let c : ℕ → ZModBorel p := fun i ↦ if h : i < n then d ⟨i, h⟩ else 0
        have heq : PadicInt.toZModPow n (padicDigitSum p c) = PadicInt.toZModPow n x := by
          rw [toZModPow_padicDigitSum, ← Fin.sum_univ_eq_sum_range _ n]
          have hcd : (∑ i : Fin n, ((c i).val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (i : ℕ)) =
              finDigitsEquivZModPow p n d :=
            Finset.sum_congr rfl fun i _ ↦ by simp [c, i.isLt]
          rw [hcd]; exact (finDigitsEquivZModPow p n).apply_symm_apply _
        exact ⟨c, (dist_le_pow_of_toZModPow_eq heq.symm).trans_lt hn⟩
    rw [← Set.range_eq_univ]; exact hclosed.closure_eq.symm.trans hdense.closure_eq

/-- Homeomorphism `(ℕ → ZModBorel p) ≃ₜ PadicIntBorel p` realizing the `p`-adic digit series
identification `c ↦ ∑'_{i=0}^∞ c_i p^i` (`eq: Def_Zp` in `arXiv:2603.26932v1`). -/
noncomputable def padicDigitSeries (p : ℕ) [Fact p.Prime] :
    (ℕ → ZModBorel p) ≃ₜ PadicIntBorel p :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ((PadicIntBorel.homeomorphPadicInt p).symm.continuous.comp
    (continuous_padicDigitSum p)).homeoOfEquivCompactToT2
    (f := (Equiv.ofBijective (padicDigitSum p) (bijective_padicDigitSum p)).trans
      (PadicIntBorel.homeomorphPadicInt p).symm.toEquiv)

/-- Series formula for `padicDigitSeries p`. -/
theorem padicDigitSeries_apply (p : ℕ) [Fact p.Prime] (c : ℕ → ZModBorel p) :
    PadicIntBorel.equivPadicInt p (padicDigitSeries p c) =
      ∑' i : ℕ, ((c i).val : ℤ_[p]) * (p : ℤ_[p]) ^ i := by
  have h : (padicDigitSeries p : (ℕ → ZModBorel p) → PadicIntBorel p) =
      (PadicIntBorel.homeomorphPadicInt p).symm ∘ padicDigitSum p := by
    rw [← Homeomorph.coe_toEquiv, padicDigitSeries]; rfl
  rw [congr_fun h c]; rfl

@[simp] theorem toZModPow_padicDigitSeries (p n : ℕ) [Fact p.Prime] (c : ℕ → ZModBorel p) :
    PadicInt.toZModPow n (padicDigitSeries p c) =
      ∑ i ∈ Finset.range n, ((c i).val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ i := by
  have h : (padicDigitSeries p c : ℤ_[p]) = padicDigitSum p c := padicDigitSeries_apply p c
  rw [h, toZModPow_padicDigitSum]

/-- Uniform i.i.d. digit Haar law from Section 2.2.1 of `arXiv:2603.26932v1`: sampling independent
uniform digits `C_i ∼ \mathrm{Unif}\{0, \dots, p - 1\}` and forming `∑_{i=0}^∞ C_i p^i` via
`padicDigitSeries p` yields the `p`-adic Haar probability measure `padicHaar p`. -/
theorem map_infinitePi_zmodUnifHaar_padicDigitSeries (p : ℕ) [Fact p.Prime] :
    (Measure.infinitePi (fun _ : ℕ ↦ zmodUnifHaar p)).map (padicDigitSeries p) =
      padicHaar p := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let μz := Measure.infinitePi (fun _ : ℕ ↦ zmodUnifHaar p)
  have hmeas_ser : Measurable (padicDigitSeries p) := (padicDigitSeries p).continuous.measurable
  let _ : IsProbabilityMeasure (μz.map (padicDigitSeries p)) :=
    ⟨by rw [Measure.map_apply hmeas_ser .univ, Set.preimage_univ, measure_univ]⟩
  let ballAt : (Σ n : ℕ, ZMod (p ^ n)) → Set (PadicIntBorel p) :=
    fun ⟨n, a⟩ ↦ { x : PadicIntBorel p | PadicInt.toZModPow n x = a }
  let C : Set (Set (PadicIntBorel p)) := insert ∅ (Set.range ballAt)
  have hpi : IsPiSystem C := by
    rintro s₁ (rfl | ⟨⟨n₁, a₁⟩, rfl⟩) s₂ (rfl | ⟨⟨n₂, a₂⟩, rfl⟩) hne <;> try simp at hne
    obtain ⟨x₀, hx₁, hx₂⟩ := hne
    rcases le_total n₁ n₂ with hle | hle
    · have hsub : ballAt ⟨n₂, a₂⟩ ⊆ ballAt ⟨n₁, a₁⟩ := fun x hx ↦ by
        change PadicInt.toZModPow n₁ x = a₁
        rw [← PadicInt.cast_toZModPow n₁ n₂ hle x, hx, ← hx₂,
          PadicInt.cast_toZModPow n₁ n₂ hle x₀, hx₁]
      rw [Set.inter_eq_self_of_subset_right hsub]; exact Or.inr ⟨⟨n₂, a₂⟩, rfl⟩
    · have hsub : ballAt ⟨n₁, a₁⟩ ⊆ ballAt ⟨n₂, a₂⟩ := fun x hx ↦ by
        change PadicInt.toZModPow n₂ x = a₂
        rw [← PadicInt.cast_toZModPow n₂ n₁ hle x, hx, ← hx₁,
          PadicInt.cast_toZModPow n₂ n₁ hle x₀, hx₂]
      rw [Set.inter_eq_self_of_subset_left hsub]; exact Or.inr ⟨⟨n₁, a₁⟩, rfl⟩
  have hopen_ball : ∀ idx : Σ n : ℕ, ZMod (p ^ n), IsOpen (ballAt idx) :=
    fun ⟨n, a⟩ ↦ isOpen_toZModPow_preimage p n {a}
  have hcount_sigma : Countable (Σ n : ℕ, ZMod (p ^ n)) := by
    have : ∀ n : ℕ, Countable (ZMod (p ^ n)) := fun n ↦ by
      let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩; infer_instance
    infer_instance
  have hcount_C : C.Countable := (Set.countable_range ballAt).insert ∅
  have hgen : (inferInstance : MeasurableSpace (PadicIntBorel p)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · change MeasurableSpace.generateFrom { U : Set (PadicIntBorel p) | IsOpen U } ≤ _
      refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
      have hU_eq : U = ⋃ B ∈ { B ∈ C | B ⊆ U }, B := by
        ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        refine ⟨fun hx ↦ ?_, fun ⟨B, ⟨_, hBU⟩, hxB⟩ ↦ hBU hxB⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
        obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
        refine ⟨ballAt ⟨n, PadicInt.toZModPow n x⟩,
          ⟨Or.inr ⟨⟨n, PadicInt.toZModPow n x⟩, rfl⟩, fun y hy ↦ hball ?_⟩, rfl⟩
        exact Metric.mem_ball.mpr ((dist_le_pow_of_toZModPow_eq hy).trans_lt hn)
      rw [hU_eq]; exact MeasurableSet.biUnion (hcount_C.mono fun _ hB ↦ hB.1)
        fun B hB ↦ MeasurableSpace.measurableSet_generateFrom hB.1
    · rintro B (rfl | ⟨idx, rfl⟩); exacts [MeasurableSet.empty, (hopen_ball idx).measurableSet]
  refine ext_of_generate_finite C hgen hpi (fun B hB ↦ ?_) (by simp)
  rcases hB with rfl | ⟨⟨n, a⟩, rfl⟩
  · simp
  · rw [Measure.map_apply hmeas_ser (hopen_ball ⟨n, a⟩).measurableSet]
    let d := (finDigitsEquivZModPow p n).symm a
    have hpre : (padicDigitSeries p) ⁻¹' ballAt ⟨n, a⟩ =
        Set.pi (Finset.range n : Set ℕ)
          (fun i ↦ if h : i < n then {d ⟨i, h⟩} else Set.univ) := by
      ext c
      simp only [Set.mem_preimage, ballAt, Set.mem_ofPred_eq, toZModPow_padicDigitSeries,
        ← Fin.sum_univ_eq_sum_range _ n, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      change finDigitsEquivZModPow p n (fun i : Fin n ↦ c i) = a ↔ _
      rw [← (finDigitsEquivZModPow p n).eq_symm_apply]
      exact ⟨fun hc i hi ↦ by
          simp only [hi, ↓reduceDIte, Set.mem_singleton_iff]; exact congr_fun hc ⟨i, hi⟩,
        fun hc ↦ funext fun ⟨i, hi⟩ ↦ by simpa [hi] using hc i hi⟩
    rw [hpre, Measure.infinitePi_pi _ fun i _ ↦ by
      by_cases hi : i < n <;> simp [hi, (isOpen_discrete _).measurableSet]]
    have hprod : (∏ i ∈ Finset.range n,
        zmodUnifHaar p (if h : i < n then {d ⟨i, h⟩} else Set.univ)) =
        (1 : ENNReal) / (p ^ n : ENNReal) := by
      calc (∏ i ∈ Finset.range n, zmodUnifHaar p (if h : i < n then {d ⟨i, h⟩} else Set.univ))
          = ∏ _i ∈ Finset.range n, ((1 : ENNReal) / (p : ENNReal)) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
        _ = ((1 : ENNReal) / (p : ENNReal)) ^ n := by simp
        _ = (1 : ENNReal) / (p ^ n : ENNReal) := by simp [one_div, ENNReal.inv_pow]
    have hhaar := padicHaar_toZModPow_preimage p n {a}
    simp only [Set.mem_singleton_iff, Nat.card_unique, Nat.cast_one] at hhaar
    exact hprod.trans hhaar.symm

end Papers.arxiv_2603_26932

end
