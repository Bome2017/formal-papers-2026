module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Étienne Burle, Aleksei Udovenko,
   "Cross-Paradigm Models of Restricted Syndrome Decoding with Application to CROSS",
   arXiv:2604.09292 (v1), https://arxiv.org/abs/2604.09292v1, DOI:
   https://doi.org/10.1007/978-3-032-22695-2_7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_09292/README.md.
-/

public import Papers.arxiv_2604_09292.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.RowOperations

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.InformationTheory.Coding.Systematic.RowReduction

/-!
# Section 2: Preliminary Reductions for Restricted Syndrome Decoding

Formalizes the linear code preliminaries and Section 2 reductions of `arXiv:2604.09292v1`:
- Linear code orthogonality (`G * Hᵀ = 0`) and invariance under `GL` left multiplication.
- `st:affine-change`: Affine shifting of restriction sets (`E' = aE + b`), solution bijection, and
  solver success-probability preservation.
- `st:mult-randomization`: Multiplicative randomization over primitive root subgroups
  `E = {ω^0, ..., ω^(z-1)}`, solution bijection, and uniform distribution invariance.
- `st:mult-truncation`: Multiplicative truncation to `E' = {ω^0, ..., ω^(z'-1)}` with success
  probability `(z' / z)^n` and backward solution recovery.
- `st:basic-attack`: Memoryless enumeration attack in systematic form `H = [I_m | H']` and
  reduction from arbitrary parity-check matrices with an invertible `m × m` column submatrix.

## Main declarations
- `generator_mul_parityCheck_transpose_eq_zero`, `isGeneratorMatrix_mul_gl_iff`,
  `isParityCheckMatrix_mul_gl_iff`, `resSDSolutions_mul_left_of_isUnit`
- `affineShiftH`, `affineShiftS`, `affineShiftE`, `affineShiftEquiv`, `affineShift_prob_preserve`
- `rootPowers`, `multRandH`, `multRandEquiv`, `map_uniformOfFinset_mul_eq`
- `multTrunc_measureReal_eq`, `multTrunc_prob_event_eq`, `multTrunc_recover`,
  `multTrunc_prob_recover`
- `systematicH`, `systematicResSDEquiv`, `enumCandidates`, `invertibleSubmatrixResSDEquiv`,
  `exists_isUnit_submatrix_of_linearIndependent_row`,
  `card_resSDSolutionFinset_le_of_linearIndependent_row`
-/

public section

namespace Papers.arxiv_2604_09292

open Matrix Finset TauCeti MeasureTheory ProbabilityTheory
open scoped ENNReal

section LinearCodeBasics

variable {F ι ρ σ : Type*} [Field F]

/-- A generator matrix `G` and a parity-check matrix `H` of the same linear code satisfy
`G * Hᵀ = 0`. -/
theorem generator_mul_parityCheck_transpose_eq_zero [Fintype ι] [Fintype ρ]
    {C : LinearCode F ι} {G : Matrix ρ ι F} {H : Matrix σ ι F}
    (hG : C.IsGeneratorMatrix G) (hH : C.IsParityCheckMatrix H) :
    G * Hᵀ = 0 := by
  have h := LinearCode.IsGeneratorMatrix.mul_transpose_eq_zero hG hH
  have ht := congrArg Matrix.transpose h
  simpa [Matrix.transpose_mul] using ht

/-- Left multiplication of a generator matrix by `GL` preserves its generated code and
`IsGeneratorMatrix` status. -/
theorem generatedBy_mul_gl_eq [Fintype ρ] [DecidableEq ρ]
    (U : Matrix.GeneralLinearGroup ρ F) (G : Matrix ρ ι F) :
    ((U : Matrix ρ ρ F) * G).generatedBy = G.generatedBy := by
  simpa using Matrix.generatedBy_mul_eq_of_isUnit (U : Matrix ρ ρ F) G U.isUnit

/-- Left multiplication by an element of `GL` preserves being a generator matrix. -/
theorem isGeneratorMatrix_mul_gl_iff [Fintype ρ] [DecidableEq ρ]
    (C : LinearCode F ι) (U : Matrix.GeneralLinearGroup ρ F) (G : Matrix ρ ι F) :
    C.IsGeneratorMatrix ((U : Matrix ρ ρ F) * G) ↔ C.IsGeneratorMatrix G := by
  rw [LinearCode.isGeneratorMatrix_def, LinearCode.isGeneratorMatrix_def,
    generatedBy_mul_gl_eq U G]

/-- Left multiplication of a parity-check matrix by `GL` preserves its checked code. -/
theorem checkedBy_mul_gl_eq [Fintype ι] [Fintype σ] [DecidableEq σ]
    (P : Matrix.GeneralLinearGroup σ F) (H : Matrix σ ι F) :
    ((P : Matrix σ σ F) * H).checkedBy = H.checkedBy := by
  simpa using Matrix.checkedBy_mul_of_isUnit P.isUnit H

/-- Left multiplication by an invertible matrix preserves being a parity-check matrix. -/
theorem isParityCheckMatrix_mul_iff [Fintype ι] [Fintype σ] [DecidableEq σ]
    (C : LinearCode F ι) {P : Matrix σ σ F} (hP : IsUnit P) (H : Matrix σ ι F) :
    C.IsParityCheckMatrix (P * H) ↔ C.IsParityCheckMatrix H := by
  rw [LinearCode.isParityCheckMatrix_def, LinearCode.isParityCheckMatrix_def,
    Matrix.checkedBy_mul_of_isUnit hP H]

/-- Left multiplication by an element of `GL` preserves being a parity-check matrix. -/
theorem isParityCheckMatrix_mul_gl_iff [Fintype ι] [Fintype σ] [DecidableEq σ]
    (C : LinearCode F ι) (P : Matrix.GeneralLinearGroup σ F) (H : Matrix σ ι F) :
    C.IsParityCheckMatrix ((P : Matrix σ σ F) * H) ↔ C.IsParityCheckMatrix H :=
  isParityCheckMatrix_mul_iff C P.isUnit H

/-- The systematic generator `[I | R]` admits `[-Rᵀ | I]` as a parity-check matrix. -/
theorem isParityCheckMatrix_fromCols_neg_transpose_one {τ : Type*} [Fintype ρ] [Fintype τ]
    [DecidableEq ρ] [DecidableEq τ] (R : Matrix ρ τ F) :
    (Matrix.fromCols (1 : Matrix ρ ρ F) R).generatedBy.IsParityCheckMatrix
      (Matrix.fromCols (-Rᵀ) (1 : Matrix τ τ F)) := by
  rw [LinearCode.isParityCheckMatrix_def,
    Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one]

/-- Invertible left multiplication of `(H, s)` preserves the `ResSD` solution set. -/
theorem resSDSolutions_mul_left_of_isUnit {m n : ℕ} {P : Matrix (Fin m) (Fin m) F}
    (hP : IsUnit P) (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (E : Set F) :
    resSDSolutions (P * H) (P *ᵥ s) E = resSDSolutions H s E := by
  ext e
  simp only [mem_resSDSolutions_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hP
    have hu := congrArg (fun v ↦ (↑u⁻¹ : Matrix (Fin m) (Fin m) F) *ᵥ v) h
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc] using hu
  · rw [← Matrix.mulVec_mulVec, h]

end LinearCodeBasics

section AffineShifting

variable {F : Type*} [Field F] {m n : ℕ}

/-- Affine-shifted parity-check matrix `H' = a⁻¹ • H`. -/
def affineShiftH (H : Matrix (Fin m) (Fin n) F) (a : F) : Matrix (Fin m) (Fin n) F :=
  a⁻¹ • H

/-- Definitional unfolding of `affineShiftH`. -/
theorem affineShiftH_def (H : Matrix (Fin m) (Fin n) F) (a : F) :
    affineShiftH H a = a⁻¹ • H := by rfl

/-- Coordinate entry of `affineShiftH`. -/
@[simp]
theorem affineShiftH_apply (H : Matrix (Fin m) (Fin n) F) (a : F) (i : Fin m) (j : Fin n) :
    affineShiftH H a i j = a⁻¹ * H i j := by rfl

/-- Affine-shifted syndrome `s' = s + (b * a⁻¹) • (H *ᵥ 1)`. -/
def affineShiftS (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (a b : F) : Fin m → F :=
  s + (b * a⁻¹) • (H *ᵥ fun _ : Fin n ↦ 1)

/-- Definitional unfolding of `affineShiftS`. -/
theorem affineShiftS_def (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (a b : F) :
    affineShiftS H s a b = s + (b * a⁻¹) • (H *ᵥ fun _ : Fin n ↦ 1) := by rfl

/-- Coordinate entry of `affineShiftS`. -/
@[simp]
theorem affineShiftS_apply (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (a b : F)
    (i : Fin m) :
    affineShiftS H s a b i = s i + (b * a⁻¹) * (H *ᵥ fun _ : Fin n ↦ 1) i := by rfl

/-- Affine-shifted finite restriction set `E' = {a * x + b | x ∈ E}`. -/
def affineShiftE [DecidableEq F] (E : Finset F) (a b : F) : Finset F :=
  E.image fun x ↦ a * x + b

/-- Definitional unfolding of `affineShiftE`. -/
theorem affineShiftE_def [DecidableEq F] (E : Finset F) (a b : F) :
    affineShiftE E a b = E.image fun x ↦ a * x + b := by rfl

/-- Membership characterization of `affineShiftE`. -/
@[simp]
theorem mem_affineShiftE_iff [DecidableEq F] {E : Finset F} {a b y : F} :
    y ∈ affineShiftE E a b ↔ ∃ x ∈ E, a * x + b = y := by
  simp [affineShiftE_def]

/-- Coercion of `affineShiftE` to a set is the image of `(E : Set F)` under `x ↦ a * x + b`. -/
theorem coe_affineShiftE [DecidableEq F] (E : Finset F) (a b : F) :
    (affineShiftE E a b : Set F) = (fun x ↦ a * x + b) '' (E : Set F) := by
  simp [affineShiftE_def]

/-- Affine shifting by `a ≠ 0` preserves the cardinality of `E`. -/
theorem card_affineShiftE [DecidableEq F] (E : Finset F) {a : F} (ha : a ≠ 0) (b : F) :
    (affineShiftE E a b).card = E.card := by
  rw [affineShiftE_def]
  exact Finset.card_image_of_injective E fun _ _ h ↦ mul_left_cancel₀ ha (add_right_cancel h)

/-- Matrix-vector action of `affineShiftH` on the shifted vector `i ↦ a * e i + b`. -/
theorem affineShiftH_mulVec (H : Matrix (Fin m) (Fin n) F) (e : Fin n → F)
    {a : F} (ha : a ≠ 0) (b : F) :
    affineShiftH H a *ᵥ (fun i ↦ a * e i + b) =
      H *ᵥ e + (b * a⁻¹) • (H *ᵥ fun _ : Fin n ↦ 1) := by
  have hvec : (fun i ↦ a * e i + b) = a • e + b • (fun _ : Fin n ↦ 1) := by
    ext i; simp [smul_eq_mul]
  rw [affineShiftH_def, Matrix.smul_mulVec, hvec, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul,
    mul_comm a⁻¹ b]

/-- Forward characterization of `ResSD` solutions under affine shifting (`st:affine-change`). -/
theorem mem_resSDSolutions_affineShift_iff {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F}
    {E : Set F} {a : F} (ha : a ≠ 0) (b : F) {e : Fin n → F} :
    (fun i ↦ a * e i + b) ∈
        resSDSolutions (affineShiftH H a) (affineShiftS H s a b) ((fun x ↦ a * x + b) '' E) ↔
      e ∈ resSDSolutions H s E := by
  simp only [mem_resSDSolutions_iff, Set.mem_image, affineShiftH_mulVec H e ha b,
    affineShiftS_def]
  constructor
  · rintro ⟨he, hmul⟩
    refine ⟨fun i ↦ ?_, add_right_cancel hmul⟩
    obtain ⟨x, hx, hxi⟩ := he i
    rwa [← mul_left_cancel₀ ha (add_right_cancel hxi)]
  · rintro ⟨he, hmul⟩
    exact ⟨fun i ↦ ⟨e i, he i, rfl⟩, by rw [hmul]⟩

/-- Backward characterization of `ResSD` solutions under affine shifting (`st:affine-change`). -/
theorem mem_resSDSolutions_affineShift_inv_iff {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F}
    {E : Set F} {a : F} (ha : a ≠ 0) (b : F) {e' : Fin n → F} :
    (fun i ↦ a⁻¹ * (e' i - b)) ∈ resSDSolutions H s E ↔
      e' ∈
        resSDSolutions (affineShiftH H a) (affineShiftS H s a b)
          ((fun x ↦ a * x + b) '' E) := by
  have heq : (fun i ↦ a * (a⁻¹ * (e' i - b)) + b) = e' := by
    ext i; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]
  have h := mem_resSDSolutions_affineShift_iff (H := H) (s := s) (E := E) ha b
    (e := fun i ↦ a⁻¹ * (e' i - b))
  rw [heq] at h
  exact h.symm

/-- Explicit bijection of `ResSD` solution sets under affine shifting (`st:affine-change`). -/
def affineShiftEquiv (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (E : Set F)
    {a : F} (ha : a ≠ 0) (b : F) :
    resSDSolutions H s E ≃
      resSDSolutions (affineShiftH H a) (affineShiftS H s a b) ((fun x ↦ a * x + b) '' E) where
  toFun e := ⟨fun i ↦ a * (e : Fin n → F) i + b,
    (mem_resSDSolutions_affineShift_iff ha b).mpr e.property⟩
  invFun e' := ⟨fun i ↦ a⁻¹ * ((e' : Fin n → F) i - b),
    (mem_resSDSolutions_affineShift_inv_iff ha b).mpr e'.property⟩
  left_inv e := by ext i; simp [← mul_assoc, inv_mul_cancel₀ ha]
  right_inv e' := by ext i; simp [← mul_assoc, mul_inv_cancel₀ ha]

/-- Coordinate evaluation of `affineShiftEquiv`. -/
@[simp]
theorem affineShiftEquiv_apply (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (E : Set F)
    {a : F} (ha : a ≠ 0) (b : F) (e : resSDSolutions H s E) (i : Fin n) :
    (affineShiftEquiv H s E ha b e : Fin n → F) i = a * (e : Fin n → F) i + b := by rfl

/-- Coordinate evaluation of `(affineShiftEquiv ...).symm`. -/
@[simp]
theorem affineShiftEquiv_symm_apply (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (E : Set F)
    {a : F} (ha : a ≠ 0) (b : F)
    (e' : resSDSolutions (affineShiftH H a) (affineShiftS H s a b) ((fun x ↦ a * x + b) '' E))
    (i : Fin n) :
    ((affineShiftEquiv H s E ha b).symm e' : Fin n → F) i =
      a⁻¹ * ((e' : Fin n → F) i - b) := by rfl

/-- Finite-restriction bijection of `ResSD` solution sets under `affineShiftE`. -/
def affineShiftFinsetEquiv [DecidableEq F] (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F)
    (E : Finset F) {a : F} (ha : a ≠ 0) (b : F) :
    resSDSolutions H s (E : Set F) ≃
      resSDSolutions (affineShiftH H a) (affineShiftS H s a b) (affineShiftE E a b : Set F) :=
  (affineShiftEquiv H s (E : Set F) ha b).trans
    (Equiv.subtypeEquivRight fun _ ↦ by simp only [mem_resSDSolutions_iff, coe_affineShiftE])

/-- Affine shifting preserves solver success probability (`st:affine-change`). -/
theorem affineShift_prob_preserve (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (E : Set F)
    {a : F} (ha : a ≠ 0) (b : F) (alg : PMF (Option (Fin n → F))) :
    solverSuccessProb (mapSolver alg fun e' i ↦ a⁻¹ * (e' i - b)) (resSDSolutions H s E) =
      solverSuccessProb alg
        (resSDSolutions (affineShiftH H a) (affineShiftS H s a b)
          ((fun x ↦ a * x + b) '' E)) :=
  solverSuccessProb_mapSolver_eq alg fun _ ↦ mem_resSDSolutions_affineShift_inv_iff ha b

/-- Finite-restriction solver success probability preservation under `affineShiftE`. -/
theorem affineShift_prob_preserve_finset [DecidableEq F] (H : Matrix (Fin m) (Fin n) F)
    (s : Fin m → F) (E : Finset F) {a : F} (ha : a ≠ 0) (b : F)
    (alg : PMF (Option (Fin n → F))) :
    solverSuccessProb (mapSolver alg fun e' i ↦ a⁻¹ * (e' i - b))
        (resSDSolutions H s (E : Set F)) =
      solverSuccessProb alg
        (resSDSolutions (affineShiftH H a) (affineShiftS H s a b)
          (affineShiftE E a b : Set F)) := by
  rw [coe_affineShiftE]
  exact affineShift_prob_preserve H s (E : Set F) ha b alg

end AffineShifting

section MultiplicativeRandomization

variable {F : Type*} [Field F] {m n z z' : ℕ}

/-- Finite power set `{ω^0, ..., ω^(z-1)}` generated by `ω`. -/
def rootPowers [DecidableEq F] (ω : F) (z : ℕ) : Finset F :=
  (Finset.range z).image (ω ^ ·)

/-- Definitional unfolding of `rootPowers`. -/
theorem rootPowers_def [DecidableEq F] (ω : F) (z : ℕ) :
    rootPowers ω z = (Finset.range z).image (ω ^ ·) := by rfl

/-- Membership characterization of `rootPowers`. -/
@[simp]
theorem mem_rootPowers_iff [DecidableEq F] {ω : F} {z : ℕ} {x : F} :
    x ∈ rootPowers ω z ↔ ∃ i < z, ω ^ i = x := by
  simp [rootPowers_def]

/-- Monotonicity of `rootPowers` in the exponent bound. -/
theorem rootPowers_subset_of_le [DecidableEq F] {ω : F} (hz : z' ≤ z) :
    rootPowers ω z' ⊆ rootPowers ω z := by
  simp only [rootPowers_def]
  exact Finset.image_subset_image (Finset.range_mono hz)

/-- Cardinality of any prefix `rootPowers ω z'` for `z' ≤ z` when `ω` is a primitive `z`-th root
of unity. -/
theorem card_rootPowers_of_le [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z)
    (hz : z' ≤ z) :
    (rootPowers ω z').card = z' := by
  rw [rootPowers_def, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  exact hω.pow_inj (lt_of_lt_of_le hi hz) (lt_of_lt_of_le hj hz) hij

/-- Cardinality of `rootPowers ω z` for a primitive `z`-th root of unity. -/
theorem card_rootPowers [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z) :
    (rootPowers ω z).card = z :=
  card_rootPowers_of_le hω le_rfl

/-- `1` belongs to `rootPowers ω z` whenever `0 < z`. -/
theorem one_mem_rootPowers [DecidableEq F] (ω : F) (hz : 0 < z) :
    (1 : F) ∈ rootPowers ω z :=
  mem_rootPowers_iff.mpr ⟨0, hz, pow_zero ω⟩

/-- Every element of `rootPowers ω z` is nonzero when `ω` is a primitive `z`-th root with
`0 < z`. -/
theorem ne_zero_of_mem_rootPowers [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z)
    (hz : 0 < z) {x : F} (hx : x ∈ rootPowers ω z) : x ≠ 0 := by
  obtain ⟨i, _, rfl⟩ := mem_rootPowers_iff.mp hx
  exact pow_ne_zero i (hω.ne_zero hz.ne')

/-- `rootPowers ω z` is closed under multiplication when `ω` is a primitive `z`-th root with
`0 < z`. -/
theorem mul_mem_rootPowers [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z) (hz : 0 < z)
    {x y : F} (hx : x ∈ rootPowers ω z) (hy : y ∈ rootPowers ω z) :
    x * y ∈ rootPowers ω z := by
  obtain ⟨i, _, rfl⟩ := mem_rootPowers_iff.mp hx
  obtain ⟨j, _, rfl⟩ := mem_rootPowers_iff.mp hy
  refine mem_rootPowers_iff.mpr ⟨(i + j) % z, Nat.mod_lt (i + j) hz, ?_⟩
  have hdiv : z * ((i + j) / z) + (i + j) % z = i + j := Nat.div_add_mod (i + j) z
  calc ω ^ ((i + j) % z)
      = 1 ^ ((i + j) / z) * ω ^ ((i + j) % z) := by simp
    _ = (ω ^ z) ^ ((i + j) / z) * ω ^ ((i + j) % z) := by rw [hω.pow_eq_one]
    _ = ω ^ (z * ((i + j) / z) + (i + j) % z) := by rw [← pow_mul, ← pow_add]
    _ = ω ^ (i + j) := by rw [hdiv]
    _ = ω ^ i * ω ^ j := pow_add ω i j

/-- `rootPowers ω z` is closed under multiplicative inversion when `ω` is a primitive `z`-th
root with `0 < z`. -/
theorem inv_mem_rootPowers [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z) (hz : 0 < z)
    {x : F} (hx : x ∈ rootPowers ω z) :
    x⁻¹ ∈ rootPowers ω z := by
  obtain ⟨i, hi, rfl⟩ := mem_rootPowers_iff.mp hx
  by_cases hi0 : i = 0
  · subst hi0; simpa using one_mem_rootPowers ω hz
  · refine mem_rootPowers_iff.mpr ⟨z - i, Nat.sub_lt hz (Nat.pos_of_ne_zero hi0), ?_⟩
    have hmul : ω ^ i * ω ^ (z - i) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hi.le, hω.pow_eq_one]
    exact (inv_eq_of_mul_eq_one_right hmul).symm

/-- Multiplicatively randomized parity-check matrix `H' = H * diagonal (fun i ↦ (c i)⁻¹)`. -/
def multRandH (H : Matrix (Fin m) (Fin n) F) (c : Fin n → F) : Matrix (Fin m) (Fin n) F :=
  H * Matrix.diagonal fun i ↦ (c i)⁻¹

/-- Definitional unfolding of `multRandH`. -/
theorem multRandH_def (H : Matrix (Fin m) (Fin n) F) (c : Fin n → F) :
    multRandH H c = H * Matrix.diagonal fun i ↦ (c i)⁻¹ := by rfl

/-- Entry evaluation of `multRandH`. -/
@[simp]
theorem multRandH_apply (H : Matrix (Fin m) (Fin n) F) (c : Fin n → F) (i : Fin m) (j : Fin n) :
    multRandH H c i j = H i j * (c j)⁻¹ := by
  simp [multRandH_def, Matrix.mul_diagonal]

/-- Applying `multRandH H c` to `e * c` cancels `c` when all entries of `c` are nonzero. -/
theorem multRandH_mulVec_mul (H : Matrix (Fin m) (Fin n) F) {c : Fin n → F}
    (hc : ∀ i, c i ≠ 0) (e : Fin n → F) :
    multRandH H c *ᵥ (fun i ↦ e i * c i) = H *ᵥ e := by
  rw [multRandH_def, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  rw [Matrix.mulVec_diagonal, mul_left_comm, inv_mul_cancel₀ (hc i), mul_one]

/-- Forward characterization of `ResSD` solutions under multiplicative randomization
(`st:mult-randomization`). -/
theorem mem_resSDSolutions_multRand_iff [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z)
    (hz : 0 < z) {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F} {c : Fin n → F}
    (hc : ∀ i, c i ∈ rootPowers ω z) {e : Fin n → F} :
    (fun i ↦ e i * c i) ∈ resSDSolutions (multRandH H c) s (rootPowers ω z : Set F) ↔
      e ∈ resSDSolutions H s (rootPowers ω z : Set F) := by
  have hc0 : ∀ i, c i ≠ 0 := fun i ↦ ne_zero_of_mem_rootPowers hω hz (hc i)
  simp only [mem_resSDSolutions_iff, SetLike.mem_coe, multRandH_mulVec_mul H hc0 e]
  refine and_congr_left fun _ ↦ ⟨fun he i ↦ ?_, fun he i ↦ mul_mem_rootPowers hω hz (he i) (hc i)⟩
  have hmul := mul_mem_rootPowers hω hz (he i) (inv_mem_rootPowers hω hz (hc i))
  simpa [mul_assoc, mul_inv_cancel₀ (hc0 i)] using hmul

/-- Backward characterization of `ResSD` solutions under multiplicative randomization
(`st:mult-randomization`). -/
theorem mem_resSDSolutions_multRand_inv_iff [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z)
    (hz : 0 < z) {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F} {c : Fin n → F}
    (hc : ∀ i, c i ∈ rootPowers ω z) {e' : Fin n → F} :
    (fun i ↦ e' i * (c i)⁻¹) ∈ resSDSolutions H s (rootPowers ω z : Set F) ↔
      e' ∈ resSDSolutions (multRandH H c) s (rootPowers ω z : Set F) := by
  have hc0 : ∀ i, c i ≠ 0 := fun i ↦ ne_zero_of_mem_rootPowers hω hz (hc i)
  have heq : (fun i ↦ (e' i * (c i)⁻¹) * c i) = e' := by
    ext i; rw [mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one]
  have h := mem_resSDSolutions_multRand_iff (H := H) (s := s) hω hz hc
    (e := fun i ↦ e' i * (c i)⁻¹)
  rw [heq] at h
  exact h.symm

/-- Explicit bijection between original and multiplicatively randomized `ResSD` solution sets
(`st:mult-randomization`). -/
def multRandEquiv [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z) (hz : 0 < z)
    (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) {c : Fin n → F}
    (hc : ∀ i, c i ∈ rootPowers ω z) :
    resSDSolutions H s (rootPowers ω z : Set F) ≃
      resSDSolutions (multRandH H c) s (rootPowers ω z : Set F) where
  toFun e := ⟨fun i ↦ (e : Fin n → F) i * c i,
    (mem_resSDSolutions_multRand_iff hω hz hc).mpr e.property⟩
  invFun e' := ⟨fun i ↦ (e' : Fin n → F) i * (c i)⁻¹,
    (mem_resSDSolutions_multRand_inv_iff hω hz hc).mpr e'.property⟩
  left_inv e := by
    ext i; simp [mul_assoc, mul_inv_cancel₀ (ne_zero_of_mem_rootPowers hω hz (hc i))]
  right_inv e' := by
    ext i; simp [mul_assoc, inv_mul_cancel₀ (ne_zero_of_mem_rootPowers hω hz (hc i))]

/-- Coordinate evaluation of `multRandEquiv`. -/
@[simp]
theorem multRandEquiv_apply [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z) (hz : 0 < z)
    (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) {c : Fin n → F}
    (hc : ∀ i, c i ∈ rootPowers ω z) (e : resSDSolutions H s (rootPowers ω z : Set F))
    (i : Fin n) :
    (multRandEquiv hω hz H s hc e : Fin n → F) i = (e : Fin n → F) i * c i := by rfl

/-- Coordinate evaluation of `(multRandEquiv ...).symm`. -/
@[simp]
theorem multRandEquiv_symm_apply [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z) (hz : 0 < z)
    (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) {c : Fin n → F}
    (hc : ∀ i, c i ∈ rootPowers ω z)
    (e' : resSDSolutions (multRandH H c) s (rootPowers ω z : Set F)) (i : Fin n) :
    ((multRandEquiv hω hz H s hc).symm e' : Fin n → F) i =
      (e' : Fin n → F) i * (c i)⁻¹ := by rfl

/-- Multiplicative randomization preserves solver success probability
(`st:mult-randomization`). -/
theorem multRand_prob_preserve [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z) (hz : 0 < z)
    (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) {c : Fin n → F}
    (hc : ∀ i, c i ∈ rootPowers ω z) (alg : PMF (Option (Fin n → F))) :
    solverSuccessProb (mapSolver alg fun e' i ↦ e' i * (c i)⁻¹)
        (resSDSolutions H s (rootPowers ω z : Set F)) =
      solverSuccessProb alg (resSDSolutions (multRandH H c) s (rootPowers ω z : Set F)) :=
  solverSuccessProb_mapSolver_eq alg fun _ ↦ mem_resSDSolutions_multRand_inv_iff hω hz hc

/-- Coordinatewise multiplication by a fixed `e ∈ E^n` is a bijection on `E^n`. -/
theorem bijOn_mul_piFinset_rootPowers [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z)
    (hz : 0 < z) {e : Fin n → F} (he : ∀ i, e i ∈ rootPowers ω z) :
    Set.BijOn (fun c i ↦ e i * c i)
      (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z : Set (Fin n → F))
      (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z : Set (Fin n → F)) := by
  refine ⟨fun c hc ↦ ?_, fun c₁ _ c₂ _ h ↦ ?_, fun c' hc' ↦ ?_⟩
  · simp only [Finset.mem_coe, Fintype.mem_piFinset] at hc ⊢
    exact fun i ↦ mul_mem_rootPowers hω hz (he i) (hc i)
  · ext i; exact mul_left_cancel₀ (ne_zero_of_mem_rootPowers hω hz (he i)) (congrFun h i)
  · simp only [Finset.mem_coe, Fintype.mem_piFinset] at hc'
    refine ⟨fun i ↦ (e i)⁻¹ * c' i, ?_, ?_⟩
    · simp only [Finset.mem_coe, Fintype.mem_piFinset]
      exact fun i ↦ mul_mem_rootPowers hω hz (inv_mem_rootPowers hω hz (he i)) (hc' i)
    · ext i
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ (ne_zero_of_mem_rootPowers hω hz (he i)), one_mul]

/-- If `c` is uniform on `E^n`, then the randomized image `i ↦ e i * c i` of any `ResSD` solution
`e` is again uniformly distributed on `E^n` (`st:mult-randomization`). -/
theorem map_uniformOfFinset_mul_eq [DecidableEq F] [MeasurableSpace F]
    [MeasurableSingletonClass F] {ω : F} (hω : IsPrimitiveRoot ω z) (hz : 0 < z)
    {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F} {e : Fin n → F}
    (he : e ∈ resSDSolutions H s (rootPowers ω z : Set F)) :
    (Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z)).map
        (fun c i ↦ e i * c i) =
      Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z) := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact (bijOn_mul_piFinset_rootPowers hω hz (mem_resSDSolutions_iff.mp he).1).map_uniformOn

end MultiplicativeRandomization

section MultiplicativeTruncation

variable {F : Type*} [Field F] {m n z z' : ℕ}

/-- Cardinality of `(E')^n` for `E' = rootPowers ω z'` with `z' ≤ z`. -/
theorem card_piFinset_rootPowers [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z)
    (hz : z' ≤ z) :
    (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z').card = z' ^ n := by
  rw [Fintype.card_piFinset_const, card_rootPowers_of_le hω hz]

/-- Under uniform sampling `c ∼ E^n`, the randomized vector `i ↦ e i * c i` falls in `(E')^n`
with `ENNReal` probability `(z'^n : ℝ≥0∞) / (z^n : ℝ≥0∞)` (`st:mult-truncation`). -/
theorem multTrunc_measure_eq [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {ω : F} (hω : IsPrimitiveRoot ω z) (hz' : 1 ≤ z') (hz : z' ≤ z)
    {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F} {e : Fin n → F}
    (he : e ∈ resSDSolutions H s (rootPowers ω z : Set F)) :
    ((Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z)).map
        (fun c i ↦ e i * c i))
        (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z' : Set (Fin n → F)) =
      ((z' ^ n : ℕ) : ℝ≥0∞) / ((z ^ n : ℕ) : ℝ≥0∞) := by
  classical
  have hz0 : 0 < z := lt_of_lt_of_le (Nat.succ_le_iff.mp hz') hz
  rw [map_uniformOfFinset_mul_eq hω hz0 he, Measure.uniformOfFinset_apply,
    card_piFinset_rootPowers hω le_rfl]
  have hsub :
      (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z') ⊆
        (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z) :=
    Fintype.piFinset_subset _ _ fun _ ↦ rootPowers_subset_of_le hz
  congr 1
  norm_cast
  rw [← card_piFinset_rootPowers hω hz]
  congr 1
  ext c
  simp only [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun hc ↦ ⟨hsub hc, hc⟩⟩

/-- Real probability `(z' / z) ^ n` that the mapped uniform sample lands in `(E')^n`
(`st:mult-truncation`). -/
theorem multTrunc_measureReal_eq [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {ω : F} (hω : IsPrimitiveRoot ω z) (hz' : 1 ≤ z') (hz : z' ≤ z)
    {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F} {e : Fin n → F}
    (he : e ∈ resSDSolutions H s (rootPowers ω z : Set F)) :
    ((Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z)).map
        (fun c i ↦ e i * c i)).real
        (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z' : Set (Fin n → F)) =
      ((z' : ℝ) / z) ^ n := by
  rw [measureReal_def, multTrunc_measure_eq hω hz' hz he, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_pow, div_pow]

/-- Real probability over `c ∼ E^n` that `∀ i, e i * c i ∈ E'` equals `(z' / z) ^ n`
(`st:mult-truncation`). -/
theorem multTrunc_prob_event_eq [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {ω : F} (hω : IsPrimitiveRoot ω z) (hz' : 1 ≤ z') (hz : z' ≤ z)
    {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F} {e : Fin n → F}
    (he : e ∈ resSDSolutions H s (rootPowers ω z : Set F)) :
    (Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z)).real
        {c : Fin n → F | ∀ i, e i * c i ∈ rootPowers ω z'} =
      ((z' : ℝ) / z) ^ n := by
  have hpre :
      {c : Fin n → F | ∀ i, e i * c i ∈ rootPowers ω z'} =
        (fun c i ↦ e i * c i) ⁻¹'
          (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z' : Set (Fin n → F)) := by
    ext c; simp
  have hae :
      AEMeasurable (fun c i ↦ e i * c i)
        (Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z)) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact Finset.aemeasurable_uniformOn_finset _ _
  have hmeas :
      MeasurableSet
        (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z' : Set (Fin n → F)) :=
    Finset.measurableSet _
  rw [← multTrunc_measureReal_eq hω hz' hz he, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hae hmeas, hpre]

/-- Recovering a solution in `E^n` for `H` from a truncated solution in `(E')^n` for
`multRandH H c` (`st:mult-truncation`). -/
theorem multTrunc_recover [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z) (hz' : 1 ≤ z')
    (hz : z' ≤ z) {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F} {c : Fin n → F}
    (hc : ∀ i, c i ∈ rootPowers ω z) {x' : Fin n → F}
    (hx' : x' ∈ resSDSolutions (multRandH H c) s (rootPowers ω z' : Set F)) :
    (fun i ↦ x' i * (c i)⁻¹) ∈ resSDSolutions H s (rootPowers ω z : Set F) := by
  have hz0 : 0 < z := lt_of_lt_of_le (Nat.succ_le_iff.mp hz') hz
  rw [mem_resSDSolutions_multRand_inv_iff hω hz0 hc]
  rw [mem_resSDSolutions_iff] at hx' ⊢
  exact ⟨fun i ↦ Finset.mem_coe.mpr (rootPowers_subset_of_le hz (hx'.1 i)), hx'.2⟩

/-- Truncated solver success probability lower-bounds the success probability of the mapped
solver on the original `ResSD` instance (`st:mult-truncation`). -/
theorem multTrunc_prob_recover [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω z) (hz' : 1 ≤ z')
    (hz : z' ≤ z) (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) {c : Fin n → F}
    (hc : ∀ i, c i ∈ rootPowers ω z) (alg : PMF (Option (Fin n → F))) :
    solverSuccessProb alg (resSDSolutions (multRandH H c) s (rootPowers ω z' : Set F)) ≤
      solverSuccessProb (mapSolver alg fun x' i ↦ x' i * (c i)⁻¹)
        (resSDSolutions H s (rootPowers ω z : Set F)) :=
  solverSuccessProb_le_mapSolver alg fun _ hx' ↦ multTrunc_recover hω hz' hz hc hx'

/-- With probability at least `(z' / z) ^ n` over uniform `c ∈ E^n`, the randomized `ResSD`
instance `(multRandH H c, s)` admits a solution in `(E')^n` (`st:mult-truncation`). -/
theorem multTrunc_nonempty_prob_ge [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {ω : F} (hω : IsPrimitiveRoot ω z) (hz' : 1 ≤ z') (hz : z' ≤ z)
    {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F} {e : Fin n → F}
    (he : e ∈ resSDSolutions H s (rootPowers ω z : Set F)) :
    ((z' : ℝ) / z) ^ n ≤
      (Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z)).real
        {c : Fin n → F |
          (resSDSolutions (multRandH H c) s (rootPowers ω z' : Set F)).Nonempty} := by
  have hz0 : 0 < z := lt_of_lt_of_le (Nat.succ_le_iff.mp hz') hz
  rw [← multTrunc_prob_event_eq hω hz' hz he]
  let S := Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z
  let μ := Measure.uniformOfFinset S
  have hsub : {c : Fin n → F | ∀ i, e i * c i ∈ rootPowers ω z'} ⊆
      {c : Fin n → F |
        (resSDSolutions (multRandH H c) s (rootPowers ω z' : Set F)).Nonempty} := by
    intro c hc
    by_cases hcS : c ∈ S
    · refine ⟨fun i ↦ e i * c i, ?_⟩
      have hc_mem : ∀ i, c i ∈ rootPowers ω z := by simpa [S, Fintype.mem_piFinset] using hcS
      have hc0 : ∀ i, c i ≠ 0 := fun i ↦ ne_zero_of_mem_rootPowers hω hz0 (hc_mem i)
      rw [mem_resSDSolutions_iff, multRandH_mulVec_mul H hc0 e]
      exact ⟨fun i ↦ hc i, (mem_resSDSolutions_iff.mp he).2⟩
    · exfalso
      apply hcS
      rw [Fintype.mem_piFinset]
      intro i
      have he0 : e i ≠ 0 :=
        ne_zero_of_mem_rootPowers hω hz0 ((mem_resSDSolutions_iff.mp he).1 i)
      have hmul := mul_mem_rootPowers hω hz0
        (inv_mem_rootPowers hω hz0 ((mem_resSDSolutions_iff.mp he).1 i))
        (rootPowers_subset_of_le hz (hc i))
      simpa [← mul_assoc, inv_mul_cancel₀ he0] using hmul
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono ?_ (MeasureTheory.measure_mono hsub)
  classical
  rw [Measure.uniformOfFinset_apply]
  refine ENNReal.div_ne_top (ENNReal.natCast_ne_top _) ?_
  rw [card_piFinset_rootPowers hω le_rfl]
  exact Nat.cast_ne_zero.mpr (pow_ne_zero n hz0.ne')

/-- Coordinatewise random-subset hit probability `1 - C(z-1, z') / C(z, z') = z' / z`
(`main.tex:358`). -/
theorem hypergeom_coord_trunc_prob {z z' : ℕ} (hz : 0 < z) (hzz' : z' ≤ z) :
    1 - (Nat.choose (z - 1) z' : ℝ) / Nat.choose z z' = (z' : ℝ) / z := by
  have hz_ne : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  have hch_ne : (Nat.choose z z' : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hzz').ne'
  have hid : z * Nat.choose (z - 1) z' + z' * Nat.choose z z' = z * Nat.choose z z' := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
    cases z' with
    | zero => simp
    | succ k =>
      have hpascal : Nat.choose (m + 1) (k + 1) = Nat.choose m k + Nat.choose m (k + 1) :=
        Nat.choose_succ_succ m k
      have hmul : (m + 1) * Nat.choose m k = Nat.choose (m + 1) (k + 1) * (k + 1) :=
        Nat.add_one_mul_choose_eq m k
      calc (m + 1) * Nat.choose m (k + 1) + (k + 1) * Nat.choose (m + 1) (k + 1)
          = (m + 1) * Nat.choose m (k + 1) + (m + 1) * Nat.choose m k := by
            rw [mul_comm (k + 1), ← hmul]
        _ = (m + 1) * (Nat.choose m k + Nat.choose m (k + 1)) := by ring
        _ = (m + 1) * Nat.choose (m + 1) (k + 1) := by rw [← hpascal]
  have hid_real : (z : ℝ) * (Nat.choose (z - 1) z' : ℝ) + (z' : ℝ) * (Nat.choose z z' : ℝ) =
      (z : ℝ) * (Nat.choose z z' : ℝ) := by
    exact_mod_cast hid
  field_simp [hz_ne, hch_ne]
  linarith

end MultiplicativeTruncation

section MemorylessEnumerationAttack

variable {F : Type*} [Field F] {m k n : ℕ}

/-- Parity-check matrix in systematic form `[I_m | H']` reindexed onto `Fin (m + k)`. -/
def systematicH (H' : Matrix (Fin m) (Fin k) F) : Matrix (Fin m) (Fin (m + k)) F :=
  (Matrix.fromCols (1 : Matrix (Fin m) (Fin m) F) H').submatrix id finSumFinEquiv.symm

/-- Definitional unfolding of `systematicH`. -/
theorem systematicH_def (H' : Matrix (Fin m) (Fin k) F) :
    systematicH H' =
      (Matrix.fromCols (1 : Matrix (Fin m) (Fin m) F) H').submatrix id finSumFinEquiv.symm := by
  rfl

/-- Reindexing `systematicH H'` along `finSumFinEquiv` recovers `fromCols 1 H'`. -/
@[simp]
theorem systematicH_submatrix_finSumFinEquiv (H' : Matrix (Fin m) (Fin k) F) :
    (systematicH H').submatrix id finSumFinEquiv =
      Matrix.fromCols (1 : Matrix (Fin m) (Fin m) F) H' := by
  rw [systematicH_def, Matrix.submatrix_submatrix, Function.id_comp]
  simp

/-- Characterization of `[I_m | H'] *ᵥ e = s` on `Fin m ⊕ Fin k`. -/
def fromColsOneSolutionsEquiv (H' : Matrix (Fin m) (Fin k) F) (s : Fin m → F) (E : Set F) :
    {e : Fin m ⊕ Fin k → F |
        (∀ i, e i ∈ E) ∧ Matrix.fromCols (1 : Matrix (Fin m) (Fin m) F) H' *ᵥ e = s} ≃
      {y : Fin k → F | (∀ j, y j ∈ E) ∧ (∀ i, (s - H' *ᵥ y) i ∈ E)} where
  toFun e := ⟨e.1 ∘ Sum.inr, by
    rcases e.2 with ⟨he, hmul⟩
    rw [Matrix.fromCols_mulVec, Matrix.one_mulVec] at hmul
    refine ⟨fun j ↦ he (Sum.inr j), fun i ↦ ?_⟩
    have hsub : s - H' *ᵥ (e.1 ∘ Sum.inr) = e.1 ∘ Sum.inl := by
      ext i
      have hi := congrFun hmul i
      simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply] at hi ⊢
      exact sub_eq_of_eq_add hi.symm
    rw [hsub]
    exact he (Sum.inl i)⟩
  invFun y := ⟨Sum.elim (s - H' *ᵥ y.1) y.1, by
    rcases y.2 with ⟨hy, hx⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · cases i with
      | inl i => exact hx i
      | inr j => exact hy j
    · rw [Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec, sub_add_cancel]⟩
  left_inv e := by
    apply Subtype.ext
    rcases e.2 with ⟨_, hmul⟩
    rw [Matrix.fromCols_mulVec, Matrix.one_mulVec] at hmul
    ext i
    cases i with
    | inl i =>
      have hsub := congrFun hmul i
      simp only [Pi.add_apply, Function.comp_apply] at hsub
      simp [← hsub]
    | inr j => rfl
  right_inv y := by apply Subtype.ext; ext j; rfl

section EnumCandidates

variable {F : Type*}

/-- Candidate space `E^k` for the memoryless enumeration attack (`st:basic-attack`). -/
def enumCandidates (E : Finset F) (k : ℕ) : Finset (Fin k → F) :=
  Fintype.piFinset fun _ : Fin k ↦ E

/-- Definitional unfolding of `enumCandidates`. -/
theorem enumCandidates_def (E : Finset F) (k : ℕ) :
    enumCandidates E k = Fintype.piFinset fun _ : Fin k ↦ E := by rfl

/-- Membership characterization of `enumCandidates`. -/
@[simp]
theorem mem_enumCandidates_iff {E : Finset F} {k : ℕ} {y : Fin k → F} :
    y ∈ enumCandidates E k ↔ ∀ j, y j ∈ E := by
  simp [enumCandidates_def, Fintype.mem_piFinset]

/-- The candidate space `E^k` has cardinality `E.card ^ k` (`st:basic-attack`). -/
theorem card_enumCandidates (E : Finset F) (k : ℕ) :
    (enumCandidates E k).card = E.card ^ k := by
  rw [enumCandidates_def, Fintype.card_piFinset_const]

end EnumCandidates

/-- Finite verification subset of `E^k` in the memoryless enumeration attack
(`st:basic-attack`). -/
noncomputable def enumVerifyFinset [DecidableEq F] (H' : Matrix (Fin m) (Fin k) F)
    (s : Fin m → F) (E : Finset F) : Finset (Fin k → F) :=
  (enumCandidates E k).filter fun y ↦ ∀ i : Fin m, (s - H' *ᵥ y) i ∈ E

/-- Definitional unfolding of `enumVerifyFinset`. -/
theorem enumVerifyFinset_def [DecidableEq F] (H' : Matrix (Fin m) (Fin k) F)
    (s : Fin m → F) (E : Finset F) :
    enumVerifyFinset H' s E =
      (enumCandidates E k).filter fun y ↦ ∀ i : Fin m, (s - H' *ᵥ y) i ∈ E := by rfl

/-- Membership characterization of `enumVerifyFinset`. -/
@[simp]
theorem mem_enumVerifyFinset_iff [DecidableEq F] {H' : Matrix (Fin m) (Fin k) F}
    {s : Fin m → F} {E : Finset F} {y : Fin k → F} :
    y ∈ enumVerifyFinset H' s E ↔ (∀ j, y j ∈ E) ∧ (∀ i, (s - H' *ᵥ y) i ∈ E) := by
  simp [enumVerifyFinset_def]

/-- Left multiplication by `Q = H_I⁻¹` puts `H` into systematic form `[I_m | H']` under a
column splitting `σ : Fin m ⊕ Fin k ≃ Fin n`. -/
theorem rowReduceSubmatrix_eq_fromCols (H : Matrix (Fin m) (Fin n) F)
    (σ : Fin m ⊕ Fin k ≃ Fin n) (hI : IsUnit (H.submatrix id (σ ∘ Sum.inl))) :
    ((H.submatrix id (σ ∘ Sum.inl))⁻¹ * H).submatrix id σ =
      Matrix.fromCols (1 : Matrix (Fin m) (Fin m) F)
        ((H.submatrix id (σ ∘ Sum.inl))⁻¹ * H.submatrix id (σ ∘ Sum.inr)) := by
  have hdet : IsUnit (H.submatrix id (σ ∘ Sum.inl)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hI
  ext i (j | j)
  · simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.fromCols_apply_inl]
    exact congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) i) j
  · simp [Matrix.submatrix_apply, Matrix.mul_apply]

private def resSDSolutions_submatrix_fromCols_equiv (H : Matrix (Fin m) (Fin n) F)
    (s : Fin m → F) (E : Set F) (σ : Fin m ⊕ Fin k ≃ Fin n) (H' : Matrix (Fin m) (Fin k) F)
    (hH : H.submatrix id σ = Matrix.fromCols (1 : Matrix (Fin m) (Fin m) F) H') :
    resSDSolutions H s E ≃
      {e : Fin m ⊕ Fin k → F |
        (∀ i, e i ∈ E) ∧ Matrix.fromCols (1 : Matrix (Fin m) (Fin m) F) H' *ᵥ e = s} where
  toFun e := ⟨(e : Fin n → F) ∘ σ, by
    have he := mem_resSDSolutions_iff.mp e.property
    refine ⟨fun i ↦ he.1 _, ?_⟩
    rw [← hH, Matrix.submatrix_mulVec_equiv]
    simp [Function.comp_assoc, he.2]⟩
  invFun e' := ⟨(e' : Fin m ⊕ Fin k → F) ∘ σ.symm, by
    rw [mem_resSDSolutions_iff]
    refine ⟨fun i ↦ e'.property.1 _, ?_⟩
    have hv : H.submatrix id σ *ᵥ (e' : Fin m ⊕ Fin k → F) = s := by
      rw [hH]
      exact e'.property.2
    rw [Matrix.submatrix_mulVec_equiv] at hv
    exact hv⟩
  left_inv e := by apply Subtype.ext; ext i; simp
  right_inv e' := by apply Subtype.ext; ext i; simp

/-- General `st:basic-attack` reduction: any parity-check matrix `H` with an invertible `m × m`
column submatrix reduces via `Q = H_I⁻¹` and `σ` to systematic enumeration over `Fin k → F`. -/
noncomputable def invertibleSubmatrixResSDEquiv (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F)
    (E : Set F) (σ : Fin m ⊕ Fin k ≃ Fin n) (hI : IsUnit (H.submatrix id (σ ∘ Sum.inl))) :
    resSDSolutions H s E ≃
      {y : Fin k → F |
        (∀ j, y j ∈ E) ∧
          (∀ i,
            ((H.submatrix id (σ ∘ Sum.inl))⁻¹ *ᵥ s -
              ((H.submatrix id (σ ∘ Sum.inl))⁻¹ * H.submatrix id (σ ∘ Sum.inr)) *ᵥ y) i ∈
              E)} :=
  let Q := (H.submatrix id (σ ∘ Sum.inl))⁻¹
  let H' := Q * H.submatrix id (σ ∘ Sum.inr)
  have hQ : IsUnit Q := isUnit_nonsing_inv_iff.mpr hI
  (Equiv.subtypeEquivRight fun _ ↦ by rw [resSDSolutions_mul_left_of_isUnit hQ]).trans
    ((resSDSolutions_submatrix_fromCols_equiv (Q * H) (Q *ᵥ s) E σ H'
      (rowReduceSubmatrix_eq_fromCols H σ hI)).trans
      (fromColsOneSolutionsEquiv H' (Q *ᵥ s) E))

/-- Coordinate evaluation of `invertibleSubmatrixResSDEquiv`. -/
@[simp]
theorem invertibleSubmatrixResSDEquiv_apply (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F)
    (E : Set F) (σ : Fin m ⊕ Fin k ≃ Fin n) (hI : IsUnit (H.submatrix id (σ ∘ Sum.inl)))
    (e : resSDSolutions H s E) (j : Fin k) :
    (invertibleSubmatrixResSDEquiv H s E σ hI e : Fin k → F) j =
      (e : Fin n → F) (σ (Sum.inr j)) := by rfl

/-- Coordinate evaluation of `(invertibleSubmatrixResSDEquiv ...).symm`. -/
@[simp]
theorem invertibleSubmatrixResSDEquiv_symm_apply (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F)
    (E : Set F) (σ : Fin m ⊕ Fin k ≃ Fin n) (hI : IsUnit (H.submatrix id (σ ∘ Sum.inl)))
    (y : {y : Fin k → F |
      (∀ j, y j ∈ E) ∧
        (∀ i,
          ((H.submatrix id (σ ∘ Sum.inl))⁻¹ *ᵥ s -
            ((H.submatrix id (σ ∘ Sum.inl))⁻¹ * H.submatrix id (σ ∘ Sum.inr)) *ᵥ y) i ∈ E)})
    (i : Fin n) :
    ((invertibleSubmatrixResSDEquiv H s E σ hI).symm y : Fin n → F) i =
      Sum.elim
        ((H.submatrix id (σ ∘ Sum.inl))⁻¹ *ᵥ s -
          ((H.submatrix id (σ ∘ Sum.inl))⁻¹ * H.submatrix id (σ ∘ Sum.inr)) *ᵥ
            (y : Fin k → F))
        (y : Fin k → F) (σ.symm i) := by rfl

/-- Explicit equivalence between `ResSD` solutions in systematic form and the enumeration
verification set over `Fin k → F` (`st:basic-attack`). -/
def systematicResSDEquiv (H' : Matrix (Fin m) (Fin k) F) (s : Fin m → F) (E : Set F) :
    resSDSolutions (systematicH H') s E ≃
      {y : Fin k → F | (∀ j, y j ∈ E) ∧ (∀ i, (s - H' *ᵥ y) i ∈ E)} :=
  (resSDSolutions_submatrix_fromCols_equiv (systematicH H') s E finSumFinEquiv H'
    (systematicH_submatrix_finSumFinEquiv H')).trans (fromColsOneSolutionsEquiv H' s E)

/-- Coordinate evaluation of `systematicResSDEquiv`. -/
@[simp]
theorem systematicResSDEquiv_apply (H' : Matrix (Fin m) (Fin k) F) (s : Fin m → F) (E : Set F)
    (e : resSDSolutions (systematicH H') s E) (j : Fin k) :
    (systematicResSDEquiv H' s E e : Fin k → F) j =
      (e : Fin (m + k) → F) (finSumFinEquiv (Sum.inr j)) := by rfl

/-- Coordinate evaluation of `(systematicResSDEquiv ...).symm`. -/
@[simp]
theorem systematicResSDEquiv_symm_apply (H' : Matrix (Fin m) (Fin k) F) (s : Fin m → F)
    (E : Set F) (y : {y : Fin k → F | (∀ j, y j ∈ E) ∧ (∀ i, (s - H' *ᵥ y) i ∈ E)})
    (i : Fin (m + k)) :
    ((systematicResSDEquiv H' s E).symm y : Fin (m + k) → F) i =
      Sum.elim (s - H' *ᵥ (y : Fin k → F)) (y : Fin k → F) (finSumFinEquiv.symm i) := by rfl

/-- Cardinality bound `≤ E.card ^ k` for any `H` admitting an invertible `m × m` column
submatrix (`st:basic-attack`). -/
theorem card_resSDSolutionFinset_le_of_isUnit_submatrix [DecidableEq F]
    (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (E : Finset F)
    (σ : Fin m ⊕ Fin k ≃ Fin n) (hI : IsUnit (H.submatrix id (σ ∘ Sum.inl))) :
    (resSDSolutionFinset H s E).card ≤ E.card ^ k := by
  let Q := (H.submatrix id (σ ∘ Sum.inl))⁻¹
  let H' := Q * H.submatrix id (σ ∘ Sum.inr)
  let eqv :=
    (Equiv.subtypeEquivRight fun _ ↦ mem_resSDSolutionFinset_iff).trans
      ((invertibleSubmatrixResSDEquiv H s (E : Set F) σ hI).trans
        (Equiv.subtypeEquivRight fun _ ↦ mem_enumVerifyFinset_iff.symm))
  rw [← Fintype.card_coe, Fintype.card_congr eqv, Fintype.card_coe, ← card_enumCandidates E k]
  exact Finset.card_filter_le _ _

/-- In systematic form, the number of `ResSD` solutions is at most `E.card ^ k`
(`st:basic-attack`). -/
theorem card_resSDSolutionFinset_systematicH_le [DecidableEq F]
    (H' : Matrix (Fin m) (Fin k) F) (s : Fin m → F) (E : Finset F) :
    (resSDSolutionFinset (systematicH H') s E).card ≤ E.card ^ k := by
  have hI : IsUnit ((systematicH H').submatrix id (finSumFinEquiv ∘ Sum.inl)) := by
    convert (isUnit_one : IsUnit (1 : Matrix (Fin m) (Fin m) F)) using 1
    ext i j
    simp [systematicH_def]
  exact card_resSDSolutionFinset_le_of_isUnit_submatrix (systematicH H') s E finSumFinEquiv hI

/-- Every full-row-rank matrix `H : Matrix (Fin m) (Fin n) F` satisfies `m ≤ n` and admits a
column splitting `σ : Fin m ⊕ Fin (n - m) ≃ Fin n` whose left `m × m` block is invertible. -/
theorem exists_isUnit_submatrix_of_linearIndependent_row (H : Matrix (Fin m) (Fin n) F)
    (hH : LinearIndependent F H.row) :
    m ≤ n ∧ ∃ σ : Fin m ⊕ Fin (n - m) ≃ Fin n, IsUnit (H.submatrix id (σ ∘ Sum.inl)) := by
  classical
  have hrank : m ≤ n := by
    have hle := H.rank_le_card_width
    rwa [hH.rank_matrix, Fintype.card_fin, Fintype.card_fin] at hle
  obtain ⟨I, _, hI⟩ := TauCeti.exists_isInformationSet H.generatedBy
  let Ifin : Finset (Fin n) := Finset.univ.filter (· ∈ I)
  have hIcoe : (Ifin : Set (Fin n)) = I := by ext x; simp [Ifin]
  have hcard : Ifin.card = m := by
    have hnc := hI.ncard_eq_finrank
    rw [Matrix.finrank_generatedBy, hH.rank_matrix, Fintype.card_fin] at hnc
    rwa [← hIcoe, Set.ncard_coe_finset] at hnc
  have hcompl : Ifinᶜ.card = n - m := by rw [Finset.card_compl, Fintype.card_fin, hcard]
  let e1 : Fin m ≃ ↥I :=
    (Ifin.orderIsoOfFin hcard).toEquiv.trans (Equiv.subtypeEquivRight fun x ↦ by simp [Ifin])
  let e2 : Fin (n - m) ≃ ↥(Iᶜ) :=
    (Ifinᶜ.orderIsoOfFin hcompl).toEquiv.trans (Equiv.subtypeEquivRight fun x ↦ by simp [Ifin])
  let σ : Fin m ⊕ Fin (n - m) ≃ Fin n := (e1.sumCongr e2).trans (Equiv.Set.sumCompl I)
  refine ⟨hrank, σ, ?_⟩
  have hunit := hI.isUnit_submatrix_rows (Matrix.isGeneratorMatrix_generatedBy H) e1.symm
  have hsub : H.submatrix e1.symm (Subtype.val : ↥I → Fin n) =
      (H.submatrix id (σ ∘ Sum.inl)).submatrix e1.symm e1.symm := by
    ext x y; simp [σ]
  rw [hsub, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self] at hunit
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hunit

/-- Memoryless enumeration bound for any full-row-rank parity-check matrix `H`
(`st:basic-attack`). -/
theorem card_resSDSolutionFinset_le_of_linearIndependent_row [DecidableEq F]
    (H : Matrix (Fin m) (Fin n) F) (hH : LinearIndependent F H.row)
    (s : Fin m → F) (E : Finset F) :
    (resSDSolutionFinset H s E).card ≤ E.card ^ (n - m) := by
  obtain ⟨_, σ, hI⟩ := exists_isUnit_submatrix_of_linearIndependent_row H hH
  exact card_resSDSolutionFinset_le_of_isUnit_submatrix H s E σ hI

/-- The enumeration verification set `enumVerifyFinset H' s E` is nonempty if and only if the
systematic `ResSD` instance `(systematicH H', s)` admits a solution in `E` (`st:basic-attack`). -/
theorem enumVerifyFinset_nonempty_iff [DecidableEq F] (H' : Matrix (Fin m) (Fin k) F)
    (s : Fin m → F) (E : Finset F) :
    (enumVerifyFinset H' s E).Nonempty ↔
      (resSDSolutions (systematicH H') s (E : Set F)).Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    have hy' := mem_enumVerifyFinset_iff.mp hy
    exact ⟨((systematicResSDEquiv H' s (E : Set F)).symm ⟨y, hy'⟩).1,
      ((systematicResSDEquiv H' s (E : Set F)).symm ⟨y, hy'⟩).2⟩
  · rintro ⟨e, he⟩
    let y := systematicResSDEquiv H' s (E : Set F) ⟨e, he⟩
    exact ⟨y.1, mem_enumVerifyFinset_iff.mpr y.2⟩

end MemorylessEnumerationAttack

end Papers.arxiv_2604_09292
