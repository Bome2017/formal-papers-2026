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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2604_09292.CodeLattice
public import Papers.arxiv_2604_09292.RegularModeling

/-!
# Reduction of Restricted and Regular Syndrome Decoding to CVP and Hybrid-BatchCVP

Formalizes Sections 4.1 and 4.2 (`sec:cvp`, `Reduction`, `sec:security-batchcvp`) of
`main.tex` (`arXiv:2604.09292v1`) under standard Lean axioms:

1. Flattened regular parity-check matrix `regularHFlat` and Construction-A Euclidean lattice
   `regularCVPLattice` in `ℝ^(n * z)` with full row rank, syndrome lift existence, and covolume
   `p ^ (n + m)` (`= p ^ (2 * n - k)` for `m = n - k`, `k ≤ n`).
2. Euclidean-to-Hamming (`cvpToRegMap_mem_regSDSolutions_of_norm_le`), Hamming-to-Euclidean
   (`hammToEucl`), and closest-distance / solution-set characterization
   (`cvpClosestDist_regularCVPLattice_eq_sqrt`, `cvpSolutions_regularCVPLattice_eq`) for all
   primes `p`.
3. Solution mapping analysis between `CVP` and `RegSD`: surjectivity for all primes `p`
   (`cvpToRegMap_surjOn_cvpSolutions`), exact equivalence `cvpRegEquiv` for all odd primes
   `p ≠ 2`, general `2^n`-fiber non-injectivity at `p = 2` (`cvpToRegMap_not_injOn_of_prime_two`,
   `signedRegularLift_injective`), and a concrete non-degenerate counterexample over `ZMod 2`
   (`erratum2_not_bijOn`).
4. Full `ResSD`-to-`CVP` reduction: bundled equivalence `cvpResSDEquiv` for `p ≠ 2`, and
   randomized `PMF` solver success-probability preservation (`cvpToRes_mapSolver_le_successProb`,
   `cvpToResSolver_successProb_eq`) for all primes `p` (including `p = 2`).
5. Hybrid-BatchCVP block-guessing reduction splitting `ResSD` into `z ^ g` target instances on a
   single shared `((n - g) * z)`-dimensional lattice `regularCVPLattice (batchRightH hg H) r`,
   together with the `batchGuessBlocks` threshold inequalities.

## Main declarations
- `regularHFlat`, `regularCVPLattice`, `regularCVPTarget`, `covolume_regularCVPLattice_sub`
- `latticeIntCoords`, `cvpToRegInt`, `cvpToRegMap`, `cvpToRegMap_mem_regSDSolutions_of_norm_le`,
  `hammToEucl`, `cvpClosestDist_regularCVPLattice_eq_sqrt`, `cvpSolutions_regularCVPLattice_eq`
- `cvpToRegMap_surjOn_cvpSolutions`, `cvpRegEquiv`, `cvpToRegMap_not_injOn_of_prime_two`,
  `signedRegularLift_injective`, `erratum2_not_bijOn`
- `cvpResSDEquiv`, `cvpToResStep`, `cvpToResSolver`, `cvpToResSolver_successProb_eq`
- `batchLeftH`, `batchRightH`, `batchGuessResSDEquiv`, `batchGuessRangeEquiv`,
  `batchCVP_solution_iff`, `batchGuessBlocks`, `batchGuessBlocks_threshold_chain`

## Source correspondence
- `main.tex:196`, `main.tex:715`: `regularHFlat`, `regularCVPLattice`, `regularCVPTarget`,
  `covolume_regularCVPLattice`, `covolume_regularCVPLattice_sub`.
- `lem:EuclToHamm` (`main.tex:719-725`): `isLightRegular_cvpToRegMap_of_norm_le`,
  `cvpToRegMap_mem_regSDSolutions_of_norm_le`.
- `lem:HammToEucl` (`main.tex:727-733`): `norm_liftZModReal_eq_sqrt_of_mem_regSDSolutions`,
  `sub_liftZModReal_mem_regularCVPLattice`, `hammToEucl`.
- `lem:closestNorm` (`main.tex:736-747`): `cvpClosestDist_regularCVPLattice_eq_sqrt`,
  `cvpSolutions_regularCVPLattice_eq`.
- `prop:solBij` (`main.tex:750-767`): `cvpToRegMap_surjOn_cvpSolutions` (all primes `p`),
  `cvpRegEquiv` (`p ≠ 2`), and `p = 2` counterexample (`cvpToRegMap_not_injOn_of_prime_two`,
  `erratum2_not_bijOn`).
- `st:ressd-to-cvp` (`main.tex:770-777`): `cvpResSDEquiv`, `cvpToRes_mapSolver_le_successProb`,
  `cvpToResSolver_successProb_eq`.
- `sec:security-batchcvp` (`main.tex:785-800`): `batchGuessResSDEquiv`, `batchCVP_solution_iff`,
  `batchGuessBlocks`, `rpow_batchGuessBlocks_reduced_le`, `rpow_le_pow_batchGuessBlocks`.

## Formalization Notes
Proposition `prop:solBij` (`main.tex:750-767`) uses a reversed triangle inequality in its
injectivity step (`main.tex:760-761`) and fails to be injective at `p = 2`, where `-1 = 1` in
`ZMod 2` gives `2 ^ n` distinct closest lattice vectors `y^* - ∑ ± e^*_i` mapping to each
regular solution `ẽ`. Injectivity and bijectivity hold for all odd primes `p ≠ 2`, while
surjectivity and filtered `PMF` solver success-probability preservation hold for all primes `p`.
-/

public section

namespace Papers.arxiv_2604_09292

open Matrix Finset TauCeti

section FlattenedRegularLattice

/-- Flattened `(n + m) × (n * z)` parity-check matrix obtained from `regularH H r` via
`finProdFinEquiv`. -/
def regularHFlat {p m n z : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod p)) (r : Fin z → ZMod p) :
    Matrix (Fin (n + m)) (Fin (n * z)) (ZMod p) :=
  (regularH H r).submatrix id finProdFinEquiv.symm

/-- Definitional unfolding of `regularHFlat`. -/
theorem regularHFlat_def {p m n z : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod p))
    (r : Fin z → ZMod p) :
    regularHFlat H r = (regularH H r).submatrix id finProdFinEquiv.symm := by rfl

/-- Entrywise evaluation of `regularHFlat`. -/
@[simp]
theorem regularHFlat_apply {p m n z : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod p))
    (r : Fin z → ZMod p) (row : Fin (n + m)) (col : Fin (n * z)) :
    regularHFlat H r row col = regularH H r row (finProdFinEquiv.symm col) := by rfl

/-- Matrix-vector product with `regularHFlat H r` via un-flattening along `finProdFinEquiv`. -/
theorem regularHFlat_mulVec {p m n z : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod p))
    (r : Fin z → ZMod p) (v : Fin (n * z) → ZMod p) :
    regularHFlat H r *ᵥ v = regularH H r *ᵥ (v ∘ finProdFinEquiv) := by
  rw [regularHFlat_def, Matrix.submatrix_mulVec_equiv]; rfl

/-- Membership in the code checked by `regularHFlat H r` expressed via `regularH H r`. -/
theorem mem_checkedBy_regularHFlat_iff {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {v : Fin (n * z) → ZMod p} :
    v ∈ (regularHFlat H r).checkedBy ↔ regularH H r *ᵥ (v ∘ finProdFinEquiv) = 0 := by
  rw [Matrix.mem_checkedBy_iff, regularHFlat_mulVec]

/-- The Construction-A Euclidean lattice `ℒ(C^⊥(H̃))` in `ℝ^(n * z)` associated to
`regularHFlat H r`. -/
def regularCVPLattice {p m n z : ℕ} [Fact p.Prime] (H : Matrix (Fin m) (Fin n) (ZMod p))
    (r : Fin z → ZMod p) : Submodule ℤ (EuclideanSpace ℝ (Fin (n * z))) :=
  codeLattice (regularHFlat H r).checkedBy

/-- Definitional unfolding of `regularCVPLattice`. -/
theorem regularCVPLattice_def {p m n z : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (r : Fin z → ZMod p) :
    regularCVPLattice H r = codeLattice (regularHFlat H r).checkedBy := by rfl

/-- `regularCVPLattice H r` carries the discrete subspace topology in `ℝ^(n * z)`. -/
instance instDiscreteTopologyRegularCVPLattice {p m n z : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (r : Fin z → ZMod p) :
    DiscreteTopology (regularCVPLattice H r) :=
  instDiscreteTopologyCodeLattice _

/-- `regularCVPLattice H r` is a full-rank `ℤ`-lattice in `ℝ^(n * z)`. -/
instance instIsZLatticeRegularCVPLattice {p m n z : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (r : Fin z → ZMod p) :
    IsZLattice ℝ (regularCVPLattice H r) :=
  instIsZLatticeCodeLattice _

/-- Membership characterization for `regularCVPLattice H r` in terms of integer coordinates. -/
theorem mem_regularCVPLattice_iff {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p}
    {u : EuclideanSpace ℝ (Fin (n * z))} :
    u ∈ regularCVPLattice H r ↔
      ∃ zVec : Fin (n * z) → ℤ,
        regularH H r *ᵥ (projZMod p zVec ∘ finProdFinEquiv) = 0 ∧
        u = WithLp.toLp 2 (fun idx ↦ (zVec idx : ℝ)) := by
  rw [regularCVPLattice_def, mem_codeLattice_iff]
  simp only [mem_checkedBy_regularHFlat_iff]

/-- Full row rank of `regularHFlat H r` when `H` has linearly independent rows and `2 ≤ z`. -/
theorem linearIndependent_row_regularHFlat {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} (hH : LinearIndependent (ZMod p) H.row)
    {r : Fin z ↪ ZMod p} (hz : 2 ≤ z) :
    LinearIndependent (ZMod p) (regularHFlat H r).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.mp (linearIndependent_row_regularH hH (r := r) hz) g ?_
  ext ij
  simpa [Matrix.row_apply] using congrFun hg (finProdFinEquiv ij)

/-- Under full row rank of `H` and `2 ≤ z`, every syndrome `s` admits a preimage `yTilde` under
`regularH H r`. -/
theorem exists_regularH_mulVec_eq_regularS {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} (hH : LinearIndependent (ZMod p) H.row)
    {r : Fin z ↪ ZMod p} (hz : 2 ≤ z) (s : Fin m → ZMod p) :
    ∃ yTilde : Fin n × Fin z → ZMod p, regularH H r *ᵥ yTilde = regularS s := by
  obtain ⟨v, hv⟩ :=
    exists_mulVec_eq_of_linearIndependent_row (linearIndependent_row_regularHFlat hH hz)
      (regularS s)
  exact ⟨v ∘ finProdFinEquiv, by rwa [← regularHFlat_mulVec]⟩

/-- The covolume of `regularCVPLattice H r` is `p ^ (n + m)` when `H` has full row rank and
`2 ≤ z`. -/
theorem covolume_regularCVPLattice {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} (hH : LinearIndependent (ZMod p) H.row)
    {r : Fin z ↪ ZMod p} (hz : 2 ≤ z) :
    ZLattice.covolume (regularCVPLattice H r) = (p : ℝ) ^ (n + m) := by
  rw [regularCVPLattice_def]
  exact covolume_codeLattice_checkedBy (linearIndependent_row_regularHFlat hH hz)

/-- For a full-row-rank `(n - k) × n` parity-check matrix `H` with `k ≤ n` and `2 ≤ z`, the
covolume of `regularCVPLattice H r` is `p ^ (2 * n - k)`. -/
theorem covolume_regularCVPLattice_sub {p k n z : ℕ} [Fact p.Prime] (hk : k ≤ n)
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod p)} (hH : LinearIndependent (ZMod p) H.row)
    {r : Fin z ↪ ZMod p} (hz : 2 ≤ z) :
    ZLattice.covolume (regularCVPLattice H r) = (p : ℝ) ^ (2 * n - k) := by
  rw [covolume_regularCVPLattice hH hz, show n + (n - k) = 2 * n - k by omega]

/-- Canonical Euclidean target vector `y^* = ℤ(ỹ) ∈ ℝ^(n * z)` lifted from `yTilde`. -/
def regularCVPTarget {p n z : ℕ} (yTilde : Fin n × Fin z → ZMod p) :
    EuclideanSpace ℝ (Fin (n * z)) :=
  liftZModReal (yTilde ∘ finProdFinEquiv.symm)

/-- Definitional unfolding of `regularCVPTarget`. -/
theorem regularCVPTarget_def {p n z : ℕ} (yTilde : Fin n × Fin z → ZMod p) :
    regularCVPTarget yTilde = liftZModReal (yTilde ∘ finProdFinEquiv.symm) := by rfl

/-- Coordinate evaluation of `regularCVPTarget` on `Fin (n * z)`. -/
@[simp]
theorem regularCVPTarget_apply {p n z : ℕ} (yTilde : Fin n × Fin z → ZMod p)
    (idx : Fin (n * z)) :
    regularCVPTarget yTilde idx = ((yTilde (finProdFinEquiv.symm idx)).val : ℝ) := by
  simp [regularCVPTarget_def]

/-- Coordinate evaluation of `regularCVPTarget` at `finProdFinEquiv ij`. -/
theorem regularCVPTarget_finProdFinEquiv {p n z : ℕ} (yTilde : Fin n × Fin z → ZMod p)
    (ij : Fin n × Fin z) :
    regularCVPTarget yTilde (finProdFinEquiv ij) = ((yTilde ij).val : ℝ) := by
  simp

end FlattenedRegularLattice

section EuclideanHammingLemmas

/-- Block-indexed integer coordinates `Fin n × Fin z → ℤ` of `uStar` via `Int.floor`. -/
noncomputable def latticeIntCoords {n z : ℕ}
    (uStar : EuclideanSpace ℝ (Fin (n * z))) : Fin n × Fin z → ℤ :=
  fun ij ↦ ⌊uStar (finProdFinEquiv ij)⌋

/-- Definitional unfolding of `latticeIntCoords`. -/
theorem latticeIntCoords_def {n z : ℕ} (uStar : EuclideanSpace ℝ (Fin (n * z))) :
    latticeIntCoords uStar = fun ij ↦ ⌊uStar (finProdFinEquiv ij)⌋ := by rfl

/-- Coordinate evaluation of `latticeIntCoords`. -/
@[simp]
theorem latticeIntCoords_apply {n z : ℕ} (uStar : EuclideanSpace ℝ (Fin (n * z)))
    (ij : Fin n × Fin z) :
    latticeIntCoords uStar ij = ⌊uStar (finProdFinEquiv ij)⌋ := by rfl

/-- `latticeIntCoords` recovers exact coordinates on integer-valued Euclidean vectors. -/
@[simp]
theorem latticeIntCoords_toLp_intCast {n z : ℕ} (zVec : Fin (n * z) → ℤ) :
    latticeIntCoords (WithLp.toLp 2 (fun idx ↦ (zVec idx : ℝ))) = zVec ∘ finProdFinEquiv := by
  ext ij; simp

/-- Every `uStar ∈ regularCVPLattice H r` has integer coordinates equal to
`latticeIntCoords uStar`. -/
theorem regularCVPLattice_apply_eq_latticeIntCoords {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p}
    {uStar : EuclideanSpace ℝ (Fin (n * z))} (hu : uStar ∈ regularCVPLattice H r)
    (ij : Fin n × Fin z) :
    uStar (finProdFinEquiv ij) = (latticeIntCoords uStar ij : ℝ) := by
  obtain ⟨zVec, _, rfl⟩ := mem_regularCVPLattice_iff.mp hu; simp

/-- For `uStar ∈ regularCVPLattice H r`, `projZMod p (latticeIntCoords uStar)` lies in the kernel
of `regularH H r`. -/
theorem regularH_mulVec_projZMod_latticeIntCoords {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p}
    {uStar : EuclideanSpace ℝ (Fin (n * z))} (hu : uStar ∈ regularCVPLattice H r) :
    regularH H r *ᵥ projZMod p (latticeIntCoords uStar) = 0 := by
  obtain ⟨zVec, hz0, rfl⟩ := mem_regularCVPLattice_iff.mp hu
  have hproj : projZMod p (zVec ∘ finProdFinEquiv) = projZMod p zVec ∘ finProdFinEquiv := by
    ext ij; simp [projZMod_apply]
  simpa [hproj] using hz0

/-- Integer-coordinate reduction map `uInt ↦ projZMod p (liftZMod yTilde - uInt)`. -/
def cvpToRegInt {p n z : ℕ} (yTilde : Fin n × Fin z → ZMod p)
    (uInt : Fin n × Fin z → ℤ) : Fin n × Fin z → ZMod p :=
  projZMod p (liftZMod yTilde - uInt)

/-- Definitional unfolding of `cvpToRegInt`. -/
theorem cvpToRegInt_def {p n z : ℕ} (yTilde : Fin n × Fin z → ZMod p)
    (uInt : Fin n × Fin z → ℤ) :
    cvpToRegInt yTilde uInt = projZMod p (liftZMod yTilde - uInt) := by rfl

/-- Coordinate evaluation of `cvpToRegInt`. -/
@[simp]
theorem cvpToRegInt_apply {p n z : ℕ} (yTilde : Fin n × Fin z → ZMod p)
    (uInt : Fin n × Fin z → ℤ) (ij : Fin n × Fin z) :
    cvpToRegInt yTilde uInt ij = (((yTilde ij).val : ℤ) - uInt ij : ZMod p) := by
  simp [cvpToRegInt_def]

/-- For `p ≠ 0`, `cvpToRegInt yTilde uInt = yTilde - projZMod p uInt`. -/
theorem cvpToRegInt_eq_sub {p n z : ℕ} [NeZero p] (yTilde : Fin n × Fin z → ZMod p)
    (uInt : Fin n × Fin z → ℤ) :
    cvpToRegInt yTilde uInt = yTilde - projZMod p uInt := by
  rw [cvpToRegInt_def, projZMod_sub, projZMod_liftZMod]

/-- Euclidean-lattice reduction map `ψ` sending `uStar` to `𝔽_p(y^* - u^*)`. -/
noncomputable def cvpToRegMap {p n z : ℕ} (yTilde : Fin n × Fin z → ZMod p)
    (uStar : EuclideanSpace ℝ (Fin (n * z))) : Fin n × Fin z → ZMod p :=
  cvpToRegInt yTilde (latticeIntCoords uStar)

/-- Definitional unfolding of `cvpToRegMap`. -/
theorem cvpToRegMap_def {p n z : ℕ} (yTilde : Fin n × Fin z → ZMod p)
    (uStar : EuclideanSpace ℝ (Fin (n * z))) :
    cvpToRegMap yTilde uStar = cvpToRegInt yTilde (latticeIntCoords uStar) := by rfl

/-- Coordinate evaluation of `cvpToRegMap`. -/
@[simp]
theorem cvpToRegMap_apply {p n z : ℕ} (yTilde : Fin n × Fin z → ZMod p)
    (uStar : EuclideanSpace ℝ (Fin (n * z))) (ij : Fin n × Fin z) :
    cvpToRegMap yTilde uStar ij =
      (((yTilde ij).val : ℤ) - ⌊uStar (finProdFinEquiv ij)⌋ : ZMod p) := by
  simp [cvpToRegMap_def]

/-- For `p ≠ 0`, `cvpToRegMap yTilde uStar` equals
`yTilde - projZMod p (latticeIntCoords uStar)`. -/
theorem cvpToRegMap_eq_sub_projZMod {p n z : ℕ} [NeZero p] (yTilde : Fin n × Fin z → ZMod p)
    (uStar : EuclideanSpace ℝ (Fin (n * z))) :
    cvpToRegMap yTilde uStar = yTilde - projZMod p (latticeIntCoords uStar) := by
  rw [cvpToRegMap_def, cvpToRegInt_eq_sub]

/-- For `uStar ∈ regularCVPLattice H r`, `cvpToRegMap yTilde uStar` preserves the syndrome of
`yTilde`. -/
theorem regularH_mulVec_cvpToRegMap {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    {uStar : EuclideanSpace ℝ (Fin (n * z))} (hu : uStar ∈ regularCVPLattice H r) :
    regularH H r *ᵥ cvpToRegMap yTilde uStar = regularS s := by
  rw [cvpToRegMap_eq_sub_projZMod, Matrix.mulVec_sub, hy,
    regularH_mulVec_projZMod_latticeIntCoords hu, sub_zero]

private lemma norm_sq_sub_eq_sum_int_sq {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p}
    (yTilde : Fin n × Fin z → ZMod p) {uStar : EuclideanSpace ℝ (Fin (n * z))}
    (hu : uStar ∈ regularCVPLattice H r) :
    ‖regularCVPTarget yTilde - uStar‖ ^ 2 =
      ∑ ij : Fin n × Fin z,
        (((liftZMod yTilde ij - latticeIntCoords uStar ij : ℤ) : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [PiLp.sub_apply, regularCVPTarget_finProdFinEquiv,
    regularCVPLattice_apply_eq_latticeIntCoords hu ij, Real.norm_eq_abs, sq_abs]
  push_cast
  simp [liftZMod_apply]

private lemma indicator_le_int_sq {p : ℕ} {d : ℤ} :
    (if (d : ZMod p) ≠ 0 then (1 : ℝ) else 0) ≤ (d : ℝ) ^ 2 := by
  split_ifs with hd
  · have hd0 : d ≠ 0 := fun h ↦ hd (by simp [h])
    have hcases : d ≤ -1 ∨ 1 ≤ d := by omega
    have hsq : (1 : ℤ) ≤ d ^ 2 := by rcases hcases with h | h <;> nlinarith
    exact_mod_cast hsq
  · exact sq_nonneg _

/-- For `uStar ∈ regularCVPLattice H r`, the Hamming weight of `cvpToRegMap yTilde uStar` is at
most `‖regularCVPTarget yTilde - uStar‖ ^ 2`. -/
theorem hammingNorm_cvpToRegMap_le_norm_sq {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p}
    (yTilde : Fin n × Fin z → ZMod p) {uStar : EuclideanSpace ℝ (Fin (n * z))}
    (hu : uStar ∈ regularCVPLattice H r) :
    (hammingNorm (cvpToRegMap yTilde uStar) : ℝ) ≤
      ‖regularCVPTarget yTilde - uStar‖ ^ 2 := by
  rw [norm_sq_sub_eq_sum_int_sq yTilde hu]
  have hham : (hammingNorm (cvpToRegMap yTilde uStar) : ℝ) =
      ∑ ij : Fin n × Fin z, if cvpToRegMap yTilde uStar ij ≠ 0 then (1 : ℝ) else 0 := by
    simp [hammingNorm, Finset.card_filter]
  rw [hham]
  refine Finset.sum_le_sum fun ij _ ↦ ?_
  have heq : cvpToRegMap yTilde uStar ij =
      ((liftZMod yTilde ij - latticeIntCoords uStar ij : ℤ) : ZMod p) := by
    simp [cvpToRegMap_apply, liftZMod_apply]
  rw [heq]
  exact indicator_le_int_sq

/-- Every `uStar ∈ regularCVPLattice H r` has Euclidean distance at least `√n` from
`regularCVPTarget yTilde` whenever `regularH H r *ᵥ yTilde = regularS s`. -/
theorem norm_sub_ge_sqrt_of_mem_regularCVPLattice {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    {uStar : EuclideanSpace ℝ (Fin (n * z))} (hu : uStar ∈ regularCVPLattice H r) :
    Real.sqrt n ≤ ‖regularCVPTarget yTilde - uStar‖ := by
  have hge_nat : n ≤ hammingNorm (cvpToRegMap yTilde uStar) :=
    hammingNorm_ge_of_blockSum_eq_one (regularH_mulVec_cvpToRegMap hy hu)
  have hge_real : (n : ℝ) ≤ ‖regularCVPTarget yTilde - uStar‖ ^ 2 :=
    le_trans (by exact_mod_cast hge_nat) (hammingNorm_cvpToRegMap_le_norm_sq yTilde hu)
  calc Real.sqrt n
      ≤ Real.sqrt (‖regularCVPTarget yTilde - uStar‖ ^ 2) := Real.sqrt_le_sqrt hge_real
    _ = ‖regularCVPTarget yTilde - uStar‖ := Real.sqrt_sq (norm_nonneg _)

/-- Any `uStar ∈ regularCVPLattice H r` within distance `√n` of `regularCVPTarget yTilde` maps
under `cvpToRegMap yTilde` to a light-regular vector. -/
theorem isLightRegular_cvpToRegMap_of_norm_le {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    {uStar : EuclideanSpace ℝ (Fin (n * z))} (hu : uStar ∈ regularCVPLattice H r)
    (hnorm : ‖regularCVPTarget yTilde - uStar‖ ≤ Real.sqrt n) :
    IsLightRegular (cvpToRegMap yTilde uStar) := by
  have hnn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hsq : ‖regularCVPTarget yTilde - uStar‖ ^ 2 ≤ (n : ℝ) := by
    calc ‖regularCVPTarget yTilde - uStar‖ ^ 2
        ≤ (Real.sqrt n) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (regularCVPTarget yTilde - uStar)]) hnorm
      _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hw_real : (hammingNorm (cvpToRegMap yTilde uStar) : ℝ) ≤ (n : ℝ) :=
    le_trans (hammingNorm_cvpToRegMap_le_norm_sq yTilde hu) hsq
  exact isLightRegular_of_regularH_of_hammingNorm_le (regularH_mulVec_cvpToRegMap hy hu)
    (Nat.cast_le.mp hw_real)

/-- Euclidean-to-Hamming reduction: any `uStar ∈ regularCVPLattice H r` within distance `√n` of
`regularCVPTarget yTilde` maps under `cvpToRegMap yTilde` into `regSDSolutions`. -/
theorem cvpToRegMap_mem_regSDSolutions_of_norm_le {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    {uStar : EuclideanSpace ℝ (Fin (n * z))} (hu : uStar ∈ regularCVPLattice H r)
    (hnorm : ‖regularCVPTarget yTilde - uStar‖ ≤ Real.sqrt n) :
    cvpToRegMap yTilde uStar ∈ regSDSolutions (regularH H r) (regularS s) :=
  mem_regSDSolutions_iff.mpr
    ⟨(isLightRegular_cvpToRegMap_of_norm_le hy hu hnorm).isRegular,
      regularH_mulVec_cvpToRegMap hy hu⟩

/-- The canonical Euclidean lift of any `eTilde ∈ regSDSolutions (regularH H r) (regularS s)` has
Euclidean norm `√n`. -/
theorem norm_liftZModReal_eq_sqrt_of_mem_regSDSolutions {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {eTilde : Fin n × Fin z → ZMod p}
    (he : eTilde ∈ regSDSolutions (regularH H r) (regularS s)) :
    ‖liftZModReal (eTilde ∘ finProdFinEquiv.symm)‖ = Real.sqrt n := by
  have hl : IsLightRegular eTilde := by
    have hmem := he; rw [regSDSolutions_regularH_eq_lightRegular] at hmem; exact hmem.1
  have h1lt : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rw [EuclideanSpace.norm_eq, ← finProdFinEquiv.sum_comp]
  have hsum : (∑ ij : Fin n × Fin z, ‖liftZModReal (eTilde ∘ finProdFinEquiv.symm)
      (finProdFinEquiv ij)‖ ^ 2) = (hammingNorm eTilde : ℝ) := by
    have hham : (hammingNorm eTilde : ℝ) =
        ∑ ij : Fin n × Fin z, if eTilde ij ≠ 0 then (1 : ℝ) else 0 := by
      simp [hammingNorm, Finset.card_filter]
    rw [hham]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    simp only [liftZModReal_apply, Function.comp_apply, Equiv.symm_apply_apply,
      Real.norm_eq_abs, sq_abs]
    rcases (isLightRegular_iff.mp hl).2 i j with h0 | h1
    · simp [h0]
    · simp [h1, ZMod.val_one]
  rw [hsum, hl.hammingNorm_eq]

/-- Subtracting the Euclidean lift of any `eTilde ∈ regSDSolutions (regularH H r) (regularS s)`
from `regularCVPTarget yTilde` yields an element of `regularCVPLattice H r`. -/
theorem sub_liftZModReal_mem_regularCVPLattice {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    {eTilde : Fin n × Fin z → ZMod p}
    (he : eTilde ∈ regSDSolutions (regularH H r) (regularS s)) :
    regularCVPTarget yTilde - liftZModReal (eTilde ∘ finProdFinEquiv.symm) ∈
      regularCVPLattice H r := by
  let zVec : Fin (n * z) → ℤ :=
    liftZMod (yTilde ∘ finProdFinEquiv.symm) - liftZMod (eTilde ∘ finProdFinEquiv.symm)
  rw [mem_regularCVPLattice_iff]
  refine ⟨zVec, ?_, ?_⟩
  · have hproj : projZMod p zVec ∘ finProdFinEquiv = yTilde - eTilde := by
      ext ij; simp [zVec, projZMod_sub, projZMod_liftZMod]
    rw [hproj, Matrix.mulVec_sub, hy, (mem_regSDSolutions_iff.mp he).2, sub_self]
  · ext idx; simp [zVec, regularCVPTarget_apply, liftZMod_apply]

/-- Hamming-to-Euclidean reduction: for `eTilde ∈ regSDSolutions (regularH H r) (regularS s)`,
its Euclidean lift `eStar` has norm `√n` and `regularCVPTarget yTilde - eStar` belongs to
`regularCVPLattice H r`. -/
theorem hammToEucl {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    {eTilde : Fin n × Fin z → ZMod p}
    (he : eTilde ∈ regSDSolutions (regularH H r) (regularS s)) :
    let eStar := liftZModReal (eTilde ∘ finProdFinEquiv.symm)
    ‖eStar‖ = Real.sqrt n ∧ regularCVPTarget yTilde - eStar ∈ regularCVPLattice H r :=
  ⟨norm_liftZModReal_eq_sqrt_of_mem_regSDSolutions he,
    sub_liftZModReal_mem_regularCVPLattice hy he⟩

/-- `cvpToRegMap yTilde` left-inverts `eTilde ↦ regularCVPTarget yTilde - liftZModReal (...)`. -/
@[simp]
theorem cvpToRegMap_sub_liftZModReal {p n z : ℕ} [NeZero p]
    (yTilde eTilde : Fin n × Fin z → ZMod p) :
    cvpToRegMap yTilde
      (regularCVPTarget yTilde - liftZModReal (eTilde ∘ finProdFinEquiv.symm)) = eTilde := by
  ext ij
  have hfl : ⌊((yTilde ij).val : ℝ) - ((eTilde ij).val : ℝ)⌋ =
      ((yTilde ij).val : ℤ) - ((eTilde ij).val : ℤ) := by
    rw [← Int.cast_natCast (yTilde ij).val, ← Int.cast_natCast (eTilde ij).val, ← Int.cast_sub,
      Int.floor_intCast]
  rw [cvpToRegMap_apply, PiLp.sub_apply, regularCVPTarget_finProdFinEquiv, liftZModReal_apply,
    Function.comp_apply, Equiv.symm_apply_apply, hfl]
  simp

/-- When `regSDSolutions (regularH H r) (regularS s)` is nonempty, the closest Euclidean distance
from `regularCVPTarget yTilde` to `regularCVPLattice H r` equals `√n` for all primes `p`. -/
theorem cvpClosestDist_regularCVPLattice_eq_sqrt {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (hne : (regSDSolutions (regularH H r) (regularS s)).Nonempty) :
    cvpClosestDist (regularCVPLattice H r) (regularCVPTarget yTilde) = Real.sqrt n := by
  obtain ⟨e₁, he₁⟩ := hne
  obtain ⟨hnorm₁, hu₁⟩ := hammToEucl hy he₁
  obtain ⟨u₂, hu₂⟩ := nonempty_cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde)
  obtain ⟨hu₂L, hdist⟩ := mem_cvpSolutions_iff_norm_eq_cvpClosestDist.mp hu₂
  apply le_antisymm
  · rw [← hdist]
    simpa [sub_sub_cancel, hnorm₁] using (mem_cvpSolutions_iff.mp hu₂).2 _ hu₁
  · rw [← hdist]
    exact norm_sub_ge_sqrt_of_mem_regularCVPLattice hy hu₂L

/-- When `regSDSolutions (regularH H r) (regularS s)` is nonempty, `cvpSolutions` consists of
all lattice points in `regularCVPLattice H r` at distance `√n` from `regularCVPTarget yTilde`. -/
theorem cvpSolutions_regularCVPLattice_eq {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (hne : (regSDSolutions (regularH H r) (regularS s)).Nonempty) :
    cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde) =
      {uStar ∈ regularCVPLattice H r |
        ‖regularCVPTarget yTilde - uStar‖ = Real.sqrt n} := by
  ext uStar
  rw [mem_cvpSolutions_iff_norm_eq_cvpClosestDist,
    cvpClosestDist_regularCVPLattice_eq_sqrt hy hne]
  rfl

/-- Subtracting the Euclidean lift of any `eTilde ∈ regSDSolutions` from `regularCVPTarget yTilde`
yields a closest lattice vector in `cvpSolutions`. -/
theorem sub_liftZModReal_mem_cvpSolutions {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    {eTilde : Fin n × Fin z → ZMod p}
    (he : eTilde ∈ regSDSolutions (regularH H r) (regularS s)) :
    regularCVPTarget yTilde - liftZModReal (eTilde ∘ finProdFinEquiv.symm) ∈
      cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde) := by
  rw [cvpSolutions_regularCVPLattice_eq hy ⟨eTilde, he⟩]
  exact ⟨sub_liftZModReal_mem_regularCVPLattice hy he,
    by simpa [sub_sub_cancel] using norm_liftZModReal_eq_sqrt_of_mem_regSDSolutions he⟩

end EuclideanHammingLemmas

section SolutionBijectionAndErratum2

/-- For all primes `p` and nonempty `regSDSolutions`, `cvpToRegMap yTilde` maps `cvpSolutions`
into `regSDSolutions`. -/
theorem cvpToRegMap_mapsTo_cvpSolutions {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (hne : (regSDSolutions (regularH H r) (regularS s)).Nonempty) :
    Set.MapsTo (cvpToRegMap yTilde)
      (cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde))
      (regSDSolutions (regularH H r) (regularS s)) := by
  intro uStar hu
  rw [cvpSolutions_regularCVPLattice_eq hy hne] at hu
  exact cvpToRegMap_mem_regSDSolutions_of_norm_le hy hu.1 hu.2.le

/-- For **all** primes `p` (including `p = 2`), when `regSDSolutions` is nonempty,
`cvpToRegMap yTilde` maps `cvpSolutions` **surjectively** onto `regSDSolutions`. -/
theorem cvpToRegMap_surjOn_cvpSolutions {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (_hne : (regSDSolutions (regularH H r) (regularS s)).Nonempty) :
    Set.SurjOn (cvpToRegMap yTilde)
      (cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde))
      (regSDSolutions (regularH H r) (regularS s)) :=
  fun eTilde he ↦ ⟨regularCVPTarget yTilde - liftZModReal (eTilde ∘ finProdFinEquiv.symm),
    sub_liftZModReal_mem_cvpSolutions hy he, cvpToRegMap_sub_liftZModReal yTilde eTilde⟩

/-- For any odd prime `p ≠ 2` and `uStar ∈ regularCVPLattice H r` within distance `√n` of
`regularCVPTarget yTilde`, `regularCVPTarget yTilde - uStar` equals
`liftZModReal (cvpToRegMap yTilde uStar ∘ finProdFinEquiv.symm)`. -/
theorem sub_eq_liftZModReal_cvpToRegMap_of_ne_two {p m n z : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    {uStar : EuclideanSpace ℝ (Fin (n * z))} (hu : uStar ∈ regularCVPLattice H r)
    (hnorm : ‖regularCVPTarget yTilde - uStar‖ ≤ Real.sqrt n) :
    regularCVPTarget yTilde - uStar =
      liftZModReal (cvpToRegMap yTilde uStar ∘ finProdFinEquiv.symm) := by
  have hl := isLightRegular_cvpToRegMap_of_norm_le hy hu hnorm
  have h1lt : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  let eT := cvpToRegMap yTilde uStar
  let d : Fin n × Fin z → ℤ := fun ij ↦ liftZMod yTilde ij - latticeIntCoords uStar ij
  have heT_d : ∀ ij : Fin n × Fin z, eT ij = (d ij : ZMod p) := fun ij ↦ by
    simp [eT, cvpToRegMap_apply, d, liftZMod_apply]
  let ind : Fin n × Fin z → ℝ := fun ij ↦ if eT ij ≠ 0 then (1 : ℝ) else 0
  have hle_term : ∀ ij : Fin n × Fin z, ind ij ≤ (d ij : ℝ) ^ 2 := fun ij ↦ by
    dsimp only [ind]; rw [heT_d ij]; exact indicator_le_int_sq
  have hsum_ind : ∑ ij : Fin n × Fin z, ind ij = (n : ℝ) := by
    have hham : (hammingNorm eT : ℝ) = ∑ ij, ind ij := by
      simp [hammingNorm, Finset.card_filter, ind]
    rw [← hham, hl.hammingNorm_eq]
  have hsum_sq : ∑ ij : Fin n × Fin z, (d ij : ℝ) ^ 2 ≤ (n : ℝ) := by
    rw [← norm_sq_sub_eq_sum_int_sq yTilde hu]
    have hnn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    calc ‖regularCVPTarget yTilde - uStar‖ ^ 2
        ≤ (Real.sqrt n) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (regularCVPTarget yTilde - uStar)]) hnorm
      _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsum_eq : ∑ ij : Fin n × Fin z, ind ij = ∑ ij : Fin n × Fin z, (d ij : ℝ) ^ 2 :=
    le_antisymm (Finset.sum_le_sum fun ij _ ↦ hle_term ij) (hsum_ind ▸ hsum_sq)
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun ij _ ↦ hle_term ij).mp hsum_eq
  have hd_val : ∀ i : Fin n, ∀ j : Fin z, d (i, j) = ((eT (i, j)).val : ℤ) := by
    intro i j
    have hij := hterm_eq (i, j) (mem_univ (i, j))
    rcases (isLightRegular_iff.mp hl).2 i j with h0 | h1
    · have he0 : eT (i, j) = 0 := h0
      have hind0 : ind (i, j) = 0 := by simp [ind, he0]
      have hsq0 : (d (i, j) : ℝ) ^ 2 = 0 := by linarith
      have hd0 : d (i, j) = 0 := by exact_mod_cast sq_eq_zero_iff.mp hsq0
      rw [hd0, he0, ZMod.val_zero]; rfl
    · have he1 : eT (i, j) = 1 := h1
      have hind1 : ind (i, j) = 1 := by simp [ind, he1, one_ne_zero]
      have hsq1 : d (i, j) ^ 2 = 1 := by exact_mod_cast (show (d (i, j) : ℝ) ^ 2 = 1 by linarith)
      rcases sq_eq_one_iff.mp hsq1 with hd1 | hdm1
      · rw [hd1, he1, ZMod.val_one]; rfl
      · exfalso
        have hmod : ((-1 : ℤ) : ZMod p) = 1 := by
          rw [← hdm1, ← heT_d (i, j), he1]
        have hneg1 : (-1 : ZMod p) = 1 := by simpa using hmod
        have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
          calc ((2 : ℕ) : ZMod p) = 1 + 1 := by norm_num
            _ = -1 + 1 := by rw [hneg1]
            _ = 0 := neg_add_cancel 1
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
        have hle2 : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
        have hge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        exact hp (by omega)
  ext idx
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [PiLp.sub_apply, regularCVPTarget_finProdFinEquiv,
    regularCVPLattice_apply_eq_latticeIntCoords hu (i, j), liftZModReal_apply,
    Function.comp_apply, Equiv.symm_apply_apply]
  have hd_cast : (((yTilde (i, j)).val : ℝ) - (latticeIntCoords uStar (i, j) : ℝ)) =
      (d (i, j) : ℝ) := by simp [d, liftZMod_apply]
  rw [hd_cast, hd_val i j]
  simp [eT]

/-- For any odd prime `p ≠ 2` and nonempty `regSDSolutions`, `cvpToRegMap yTilde` restricts to a
bijection between `cvpSolutions` and `regSDSolutions`. -/
theorem cvpToRegMap_bijOn_cvpSolutions {p m n z : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (hne : (regSDSolutions (regularH H r) (regularS s)).Nonempty) :
    Set.BijOn (cvpToRegMap yTilde)
      (cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde))
      (regSDSolutions (regularH H r) (regularS s)) := by
  refine ⟨cvpToRegMap_mapsTo_cvpSolutions hy hne, ?_, cvpToRegMap_surjOn_cvpSolutions hy hne⟩
  intro u₁ hu₁ u₂ hu₂ hψ
  rw [cvpSolutions_regularCVPLattice_eq hy hne] at hu₁ hu₂
  have h1 := sub_eq_liftZModReal_cvpToRegMap_of_ne_two hp hy hu₁.1 hu₁.2.le
  have h2 := sub_eq_liftZModReal_cvpToRegMap_of_ne_two hp hy hu₂.1 hu₂.2.le
  rw [hψ] at h1
  ext idx
  have h1i := congrArg (fun v ↦ v idx) h1
  have h2i := congrArg (fun v ↦ v idx) h2
  simp only [PiLp.sub_apply] at h1i h2i
  linarith

/-- Explicit equivalence between `cvpSolutions` and `regSDSolutions` for odd primes `p ≠ 2`. -/
noncomputable def cvpRegEquiv {p m n z : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (hne : (regSDSolutions (regularH H r) (regularS s)).Nonempty) :
    cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde) ≃
      regSDSolutions (regularH H r) (regularS s) where
  toFun uStar := ⟨cvpToRegMap yTilde uStar.1, cvpToRegMap_mapsTo_cvpSolutions hy hne uStar.2⟩
  invFun eTilde := ⟨regularCVPTarget yTilde - liftZModReal (eTilde.1 ∘ finProdFinEquiv.symm),
    sub_liftZModReal_mem_cvpSolutions hy eTilde.2⟩
  left_inv uStar := by
    apply Subtype.ext
    have hu : uStar.1 ∈ {v ∈ regularCVPLattice H r |
        ‖regularCVPTarget yTilde - v‖ = Real.sqrt n} := by
      rw [← cvpSolutions_regularCVPLattice_eq hy hne]; exact uStar.2
    have hsub := sub_eq_liftZModReal_cvpToRegMap_of_ne_two hp hy hu.1 hu.2.le
    change regularCVPTarget yTilde -
      liftZModReal (cvpToRegMap yTilde uStar.1 ∘ finProdFinEquiv.symm) = uStar.1
    rw [← hsub, sub_sub_cancel]
  right_inv eTilde := Subtype.ext (cvpToRegMap_sub_liftZModReal yTilde eTilde.1)

/-- Forward evaluation of `cvpRegEquiv`. -/
@[simp]
theorem cvpRegEquiv_apply {p m n z : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (hne : (regSDSolutions (regularH H r) (regularS s)).Nonempty)
    (uStar : cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde)) :
    (cvpRegEquiv hp hy hne uStar : Fin n × Fin z → ZMod p) = cvpToRegMap yTilde uStar.1 := by rfl

/-- Inverse evaluation of `cvpRegEquiv`. -/
@[simp]
theorem cvpRegEquiv_symm_apply {p m n z : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z → ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (hne : (regSDSolutions (regularH H r) (regularS s)).Nonempty)
    (eTilde : regSDSolutions (regularH H r) (regularS s)) :
    ((cvpRegEquiv hp hy hne).symm eTilde : EuclideanSpace ℝ (Fin (n * z))) =
      regularCVPTarget yTilde - liftZModReal (eTilde.1 ∘ finProdFinEquiv.symm) := by rfl

/-- Local primality witness for `2` over `ZMod 2`. -/
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Signed Euclidean lift of `eTilde : Fin n × Fin z → ZMod 2` choosing sign `+1` or `-1` on
each block according to `σ : Fin n → Bool`. -/
def signedRegularLift {n z : ℕ} (eTilde : Fin n × Fin z → ZMod 2) (σ : Fin n → Bool) :
    EuclideanSpace ℝ (Fin (n * z)) :=
  WithLp.toLp 2 fun idx ↦
    let ij := finProdFinEquiv.symm idx
    (if σ ij.1 then (1 : ℝ) else -1) * ((eTilde ij).val : ℝ)

/-- Definitional unfolding of `signedRegularLift`. -/
theorem signedRegularLift_def {n z : ℕ} (eTilde : Fin n × Fin z → ZMod 2) (σ : Fin n → Bool) :
    signedRegularLift eTilde σ =
      WithLp.toLp 2 fun idx ↦
        let ij := finProdFinEquiv.symm idx
        (if σ ij.1 then (1 : ℝ) else -1) * ((eTilde ij).val : ℝ) := by rfl

/-- At `p = 2`, every block-sign choice `σ : Fin n → Bool` produces a closest lattice vector in
`cvpSolutions` mapping under `cvpToRegMap yTilde` to `eTilde`. -/
theorem sub_signedRegularLift_mem_cvpSolutions_and_map_eq {m n z : ℕ}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {r : Fin z → ZMod 2} {s : Fin m → ZMod 2}
    {yTilde : Fin n × Fin z → ZMod 2} (hy : regularH H r *ᵥ yTilde = regularS s)
    {eTilde : Fin n × Fin z → ZMod 2}
    (he : eTilde ∈ regSDSolutions (regularH H r) (regularS s)) (σ : Fin n → Bool) :
    regularCVPTarget yTilde - signedRegularLift eTilde σ ∈
        cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde) ∧
      cvpToRegMap yTilde (regularCVPTarget yTilde - signedRegularLift eTilde σ) = eTilde := by
  let zSign : Fin (n * z) → ℤ := fun idx ↦
    let ij := finProdFinEquiv.symm idx
    (if σ ij.1 then (1 : ℤ) else -1) * ((eTilde ij).val : ℤ)
  have hcast : signedRegularLift eTilde σ = WithLp.toLp 2 (fun idx ↦ (zSign idx : ℝ)) := by
    ext idx
    simp only [signedRegularLift_def, PiLp.toLp_apply, zSign, Int.cast_mul, Int.cast_natCast]
    split_ifs <;> simp
  have hmod : projZMod 2 zSign = eTilde ∘ finProdFinEquiv.symm := by
    ext idx
    simp only [projZMod_apply, zSign, Function.comp_apply]
    split_ifs
    · simp
    · push_cast; simp [CharTwo.neg_eq]
  have hmemL : regularCVPTarget yTilde - signedRegularLift eTilde σ ∈ regularCVPLattice H r := by
    rw [mem_regularCVPLattice_iff]
    refine ⟨liftZMod (yTilde ∘ finProdFinEquiv.symm) - zSign, ?_, ?_⟩
    · have hp : projZMod 2 (liftZMod (yTilde ∘ finProdFinEquiv.symm) - zSign) ∘ finProdFinEquiv =
          yTilde - eTilde := by
        ext ij; simp [projZMod_sub, projZMod_liftZMod, hmod]
      rw [hp, Matrix.mulVec_sub, hy, (mem_regSDSolutions_iff.mp he).2, sub_self]
    · ext idx; rw [hcast]; simp [regularCVPTarget_apply, liftZMod_apply]
  have hnorm : ‖signedRegularLift eTilde σ‖ = Real.sqrt n := by
    rw [← norm_liftZModReal_eq_sqrt_of_mem_regSDSolutions he, EuclideanSpace.norm_eq,
      EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [signedRegularLift_def, PiLp.toLp_apply, liftZModReal_apply, Function.comp_apply,
      Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring
  refine ⟨?_, ?_⟩
  · rw [cvpSolutions_regularCVPLattice_eq hy ⟨eTilde, he⟩]
    exact ⟨hmemL, by simpa [sub_sub_cancel] using hnorm⟩
  · ext ij
    have hfl : ⌊((yTilde ij).val : ℝ) - (zSign (finProdFinEquiv ij) : ℝ)⌋ =
        ((yTilde ij).val : ℤ) - zSign (finProdFinEquiv ij) := by
      rw [← Int.cast_natCast (yTilde ij).val, ← Int.cast_sub, Int.floor_intCast]
    rw [cvpToRegMap_apply, hcast, PiLp.sub_apply, regularCVPTarget_finProdFinEquiv,
      PiLp.toLp_apply, hfl]
    have hz : (zSign (finProdFinEquiv ij) : ZMod 2) = eTilde ij := by
      simpa using congrFun hmod (finProdFinEquiv ij)
    simp [hz]

/-- The `2 ^ n` block-sign preimages `σ ↦ yStar - signedRegularLift eTilde σ` at `p = 2` are
pairwise distinct. -/
theorem signedRegularLift_injective {m n z : ℕ}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {r : Fin z → ZMod 2} {s : Fin m → ZMod 2}
    (yTilde : Fin n × Fin z → ZMod 2) {eTilde : Fin n × Fin z → ZMod 2}
    (he : eTilde ∈ regSDSolutions (regularH H r) (regularS s)) :
    Function.Injective fun σ : Fin n → Bool ↦
      regularCVPTarget yTilde - signedRegularLift eTilde σ := by
  have hl : IsLightRegular eTilde := by
    have hmem := he; rw [regSDSolutions_regularH_eq_lightRegular] at hmem; exact hmem.1
  intro σ₁ σ₂ hEq
  ext i
  obtain ⟨j₀, hj₀⟩ := isLightRegular_iff_exists_single.mp hl i
  have he1 : eTilde (i, j₀) = 1 := by simpa [blockVec_apply] using congrFun hj₀ j₀
  have hval := congrArg (fun v ↦ v (finProdFinEquiv (i, j₀))) hEq
  simp only [PiLp.sub_apply, signedRegularLift_def, Equiv.symm_apply_apply, he1,
    ZMod.val_one, Nat.cast_one, mul_one] at hval
  cases h1 : σ₁ i <;> cases h2 : σ₂ i <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hval ⊢
  · linarith
  · linarith

/-- General `p = 2` non-injectivity: for `1 ≤ n` and any `(H, s, r, yTilde)` with a regular
solution `eTilde`, `yStar - eStar` and `yStar + eStar` are distinct closest lattice vectors
mapping under `cvpToRegMap yTilde` to `eTilde`. -/
theorem cvpToRegMap_not_injOn_of_prime_two {m n z : ℕ} (hn : 1 ≤ n)
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {r : Fin z → ZMod 2} {s : Fin m → ZMod 2}
    {yTilde : Fin n × Fin z → ZMod 2} (hy : regularH H r *ᵥ yTilde = regularS s)
    {eTilde : Fin n × Fin z → ZMod 2}
    (he : eTilde ∈ regSDSolutions (regularH H r) (regularS s)) :
    let yStar := regularCVPTarget yTilde
    let eStar := liftZModReal (eTilde ∘ finProdFinEquiv.symm)
    (yStar - eStar ∈ cvpSolutions (regularCVPLattice H r) yStar ∧
      yStar + eStar ∈ cvpSolutions (regularCVPLattice H r) yStar ∧
      yStar - eStar ≠ yStar + eStar ∧
      cvpToRegMap yTilde (yStar - eStar) = eTilde ∧
      cvpToRegMap yTilde (yStar + eStar) = eTilde) ∧
    ¬ Set.InjOn (cvpToRegMap yTilde) (cvpSolutions (regularCVPLattice H r) yStar) := by
  let yStar := regularCVPTarget yTilde
  let eStar := liftZModReal (eTilde ∘ finProdFinEquiv.symm)
  have htrue : signedRegularLift eTilde (fun _ ↦ true) = eStar := by
    ext idx; simp [signedRegularLift_def, eStar]
  have hfalse : signedRegularLift eTilde (fun _ ↦ false) = -eStar := by
    ext idx; simp [signedRegularLift_def, eStar]
  have h1 := sub_signedRegularLift_mem_cvpSolutions_and_map_eq hy he (fun _ ↦ true)
  have h2 := sub_signedRegularLift_mem_cvpSolutions_and_map_eq hy he (fun _ ↦ false)
  rw [htrue] at h1
  rw [hfalse, sub_neg_eq_add] at h2
  have hne_sig : (fun _ : Fin n ↦ true) ≠ (fun _ : Fin n ↦ false) := fun h ↦ by
    simpa using congrFun h ⟨0, by omega⟩
  have hne_vec : yStar - eStar ≠ yStar + eStar := fun heq ↦ hne_sig <|
    signedRegularLift_injective yTilde he (by dsimp only; rwa [htrue, hfalse, sub_neg_eq_add])
  exact ⟨⟨h1.1, h2.1, hne_vec, h1.2, h2.2⟩,
    fun hinj ↦ hne_vec (hinj h1.1 h2.1 (h1.2.trans h2.2.symm))⟩

/-- Concrete full-row-rank parity-check matrix `H = [1, 1]` over `ZMod 2` (`n = 2, k = 1`). -/
def erratum2_H : Matrix (Fin (2 - 1)) (Fin 2) (ZMod 2) :=
  Matrix.of ![![1, 1]]

/-- Restriction embedding `r = ![0, 1] : Fin 2 ↪ ZMod 2` (`z = 2`). -/
def erratum2_r : Fin 2 ↪ ZMod 2 where
  toFun := ![0, 1]
  inj' i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide

/-- Concrete syndrome `s = ![1]` over `ZMod 2`. -/
def erratum2_s : Fin (2 - 1) → ZMod 2 := ![1]

/-- Concrete syndrome preimage `yTilde` for `(erratum2_H, erratum2_r, erratum2_s)`. -/
def erratum2_yTilde : Fin 2 × Fin 2 → ZMod 2 :=
  expandVec erratum2_r ![1, 0]

/-- `erratum2_H` has linearly independent rows over `ZMod 2` and all columns nonzero. -/
theorem erratum2_H_linearIndependent_and_col_ne_zero :
    LinearIndependent (ZMod 2) erratum2_H.row ∧ ∀ j : Fin 2, erratum2_H.col j ≠ 0 := by
  refine ⟨?_, fun j h ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i; fin_cases i; simpa [erratum2_H] using congrFun hg 0
  · fin_cases j <;> exact absurd (congrFun h 0) (by decide)

/-- `(erratum2_H, erratum2_s, erratum2_r)` has nonempty `ResSD` and `RegSD` solution sets, and
`erratum2_yTilde` satisfies the syndrome equation. -/
theorem erratum2_instance_valid :
    ![1, 0] ∈ resSDSolutions erratum2_H erratum2_s (Set.range erratum2_r) ∧
    erratum2_yTilde ∈ regSDSolutions (regularH erratum2_H erratum2_r) (regularS erratum2_s) ∧
    regularH erratum2_H erratum2_r *ᵥ erratum2_yTilde = regularS erratum2_s := by
  have hres : ![1, 0] ∈ resSDSolutions erratum2_H erratum2_s (Set.range erratum2_r) := by
    rw [mem_resSDSolutions_iff]
    refine ⟨fun i ↦ ?_, by ext row; fin_cases row; decide⟩
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hreg := expandVec_mem_regSDSolutions_iff.mpr hres
  exact ⟨hres, hreg, (mem_regSDSolutions_iff.mp hreg).2⟩

/-- Counterexample over `ZMod 2`: for `(erratum2_H, erratum2_s, erratum2_r)` and any `yTilde`
solving `regularH erratum2_H erratum2_r *ᵥ yTilde = regularS erratum2_s`, `cvpToRegMap yTilde` is
not a bijection from `cvpSolutions` to `regSDSolutions`. -/
theorem erratum2_not_bijOn (yTilde : Fin 2 × Fin 2 → ZMod 2)
    (hy : regularH erratum2_H erratum2_r *ᵥ yTilde = regularS erratum2_s) :
    ¬ Set.BijOn (cvpToRegMap yTilde)
      (cvpSolutions (regularCVPLattice erratum2_H erratum2_r) (regularCVPTarget yTilde))
      (regSDSolutions (regularH erratum2_H erratum2_r) (regularS erratum2_s)) :=
  fun hbij ↦
    (cvpToRegMap_not_injOn_of_prime_two (by omega) hy erratum2_instance_valid.2.1).2 hbij.2.1

end SolutionBijectionAndErratum2

section ResSDToCVPReduction

/-- Decoding any `x ∈ regSDSolutions (regularH H r) (regularS s)` via `decodeRegularVec r` yields
an element of `resSDSolutions H s (Set.range r)`. -/
theorem decodeRegularVec_mem_resSDSolutions_of_mem_regSDSolutions {F : Type*} [CommSemiring F]
    [Nontrivial F] [DecidableEq F] {m n z : ℕ} {H : Matrix (Fin m) (Fin n) F} {r : Fin z ↪ F}
    {s : Fin m → F} {x : Fin n × Fin z → F}
    (hx : x ∈ regSDSolutions (regularH H r) (regularS s)) :
    decodeRegularVec r x ∈ resSDSolutions H s (Set.range r) := by
  have hl : IsLightRegular x := by
    have hmem := hx; rw [regSDSolutions_regularH_eq_lightRegular] at hmem; exact hmem.1
  rw [mem_resSDSolutions_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := isLightRegular_iff_exists_single.mp hl i
    have hsingle : ∀ k : Fin z, x (i, k) = (Pi.single j₀ (1 : F) : Fin z → F) k := fun k ↦ by
      simpa [blockVec_apply] using congrFun hj₀ k
    refine ⟨j₀, ?_⟩
    rw [decodeRegularVec_apply, Finset.sum_eq_single j₀]
    · simp [hsingle j₀]
    · intro k _ hkj; simp [hsingle k, hkj]
    · intro hmem; exact False.elim (hmem (mem_univ j₀))
  · ext row
    have hrow := congrFun (mem_regSDSolutions_iff.mp hx).2 (finSumFinEquiv (Sum.inr row))
    have hexp : (expandMatrix H r *ᵥ x) row = s row := by
      simpa [regularH_mulVec, regularS_apply_inr] using hrow
    rw [← hexp, expandMatrix_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [decodeRegularVec_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `expandVec r` right-inverts `decodeRegularVec r` on `regSDSolutions`. -/
theorem expandVec_decodeRegularVec_of_mem_regSDSolutions {F : Type*} [CommSemiring F]
    [Nontrivial F] [DecidableEq F] {m n z : ℕ} {H : Matrix (Fin m) (Fin n) F} {r : Fin z ↪ F}
    {s : Fin m → F} {x : Fin n × Fin z → F}
    (hx : x ∈ regSDSolutions (regularH H r) (regularS s)) :
    expandVec r (decodeRegularVec r x) = x := by
  have hl : IsLightRegular x := by
    have hmem := hx; rw [regSDSolutions_regularH_eq_lightRegular] at hmem; exact hmem.1
  ext ⟨i, j⟩
  obtain ⟨j₀, hj₀⟩ := isLightRegular_iff_exists_single.mp hl i
  have hsingle : ∀ k : Fin z, x (i, k) = (Pi.single j₀ (1 : F) : Fin z → F) k := fun k ↦ by
    simpa [blockVec_apply] using congrFun hj₀ k
  have hdec : decodeRegularVec r x i = r j₀ := by
    rw [decodeRegularVec_apply, Finset.sum_eq_single j₀]
    · simp [hsingle j₀]
    · intro k _ hkj; simp [hsingle k, hkj]
    · intro hmem; exact False.elim (hmem (mem_univ j₀))
  rw [expandVec_apply, hdec]
  simp [r.injective.eq_iff, hsingle j, Pi.single_apply]

/-- Nonemptiness equivalence between `regSDSolutions` and `resSDSolutions`. -/
theorem nonempty_regSDSolutions_iff_nonempty_resSDSolutions {F : Type*} [CommSemiring F]
    [Nontrivial F] [DecidableEq F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F) (r : Fin z ↪ F)
    (s : Fin m → F) :
    (regSDSolutions (regularH H r) (regularS s)).Nonempty ↔
      (resSDSolutions H s (Set.range r)).Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦
      ⟨decodeRegularVec r x, decodeRegularVec_mem_resSDSolutions_of_mem_regSDSolutions hx⟩,
    fun ⟨e, he⟩ ↦ ⟨expandVec r e, expandVec_mem_regSDSolutions_iff.mpr he⟩⟩

/-- Explicit equivalence between `cvpSolutions` and `resSDSolutions H s (Set.range r)` for all
odd primes `p ≠ 2`. -/
noncomputable def cvpResSDEquiv {p m n z : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z ↪ ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (hne : (resSDSolutions H s (Set.range r)).Nonempty) :
    cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde) ≃
      resSDSolutions H s (Set.range r) where
  toFun uStar :=
    let hne_reg := (nonempty_regSDSolutions_iff_nonempty_resSDSolutions H r s).mpr hne
    ⟨decodeRegularVec r (cvpToRegMap yTilde uStar.1),
      decodeRegularVec_mem_resSDSolutions_of_mem_regSDSolutions
        (cvpToRegMap_mapsTo_cvpSolutions hy hne_reg uStar.2)⟩
  invFun e :=
    ⟨regularCVPTarget yTilde - liftZModReal (expandVec r e.1 ∘ finProdFinEquiv.symm),
      sub_liftZModReal_mem_cvpSolutions hy (expandVec_mem_regSDSolutions_iff.mpr e.2)⟩
  left_inv uStar := by
    have hne_reg := (nonempty_regSDSolutions_iff_nonempty_resSDSolutions H r s).mpr hne
    apply Subtype.ext
    have hreg := cvpToRegMap_mapsTo_cvpSolutions hy hne_reg uStar.2
    have hu : uStar.1 ∈ {v ∈ regularCVPLattice H r |
        ‖regularCVPTarget yTilde - v‖ = Real.sqrt n} := by
      rw [← cvpSolutions_regularCVPLattice_eq hy hne_reg]; exact uStar.2
    have hsub := sub_eq_liftZModReal_cvpToRegMap_of_ne_two hp hy hu.1 hu.2.le
    change regularCVPTarget yTilde -
      liftZModReal (expandVec r (decodeRegularVec r (cvpToRegMap yTilde uStar.1)) ∘
        finProdFinEquiv.symm) = uStar.1
    rw [expandVec_decodeRegularVec_of_mem_regSDSolutions hreg, ← hsub, sub_sub_cancel]
  right_inv e := by
    apply Subtype.ext
    change decodeRegularVec r (cvpToRegMap yTilde
      (regularCVPTarget yTilde - liftZModReal (expandVec r e.1 ∘ finProdFinEquiv.symm))) = e.1
    rw [cvpToRegMap_sub_liftZModReal,
      decodeRegularVec_expandVec r (mem_resSDSolutions_iff.mp e.2).1]

/-- Forward evaluation of `cvpResSDEquiv`. -/
@[simp]
theorem cvpResSDEquiv_apply {p m n z : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z ↪ ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (hne : (resSDSolutions H s (Set.range r)).Nonempty)
    (uStar : cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde)) :
    (cvpResSDEquiv hp hy hne uStar : Fin n → ZMod p) =
      decodeRegularVec r (cvpToRegMap yTilde uStar.1) := by rfl

/-- Inverse evaluation of `cvpResSDEquiv`. -/
@[simp]
theorem cvpResSDEquiv_symm_apply {p m n z : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z ↪ ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (hne : (resSDSolutions H s (Set.range r)).Nonempty)
    (e : resSDSolutions H s (Set.range r)) :
    ((cvpResSDEquiv hp hy hne).symm e : EuclideanSpace ℝ (Fin (n * z))) =
      regularCVPTarget yTilde - liftZModReal (expandVec r e.1 ∘ finProdFinEquiv.symm) := by rfl

/-- For **all** primes `p` (including `p = 2`), post-composing any randomized `CVP` solver `alg`
with `uStar ↦ decodeRegularVec r (cvpToRegMap yTilde uStar)` solves `ResSD` with probability at
least the `CVP` success probability whenever `resSDSolutions H s (Set.range r)` is nonempty. -/
theorem cvpToRes_mapSolver_le_successProb {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z ↪ ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (hne : (resSDSolutions H s (Set.range r)).Nonempty)
    (alg : PMF (Option (EuclideanSpace ℝ (Fin (n * z))))) :
    solverSuccessProb alg (cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde)) ≤
      solverSuccessProb (mapSolver alg fun uStar ↦ decodeRegularVec r (cvpToRegMap yTilde uStar))
        (resSDSolutions H s (Set.range r)) := by
  have hne_reg := (nonempty_regSDSolutions_iff_nonempty_resSDSolutions H r s).mpr hne
  exact solverSuccessProb_le_mapSolver alg fun uStar hu ↦
    decodeRegularVec_mem_resSDSolutions_of_mem_regSDSolutions
      (cvpToRegMap_mapsTo_cvpSolutions hy hne_reg hu)

/-- Single-sample `CVP`-to-`ResSD` post-processing map filtering `u` by membership in
`regularCVPLattice H r` and distance `√n` to `regularCVPTarget yTilde`. -/
noncomputable def cvpToResStep {p m n z : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (r : Fin z ↪ ZMod p)
    (yTilde : Fin n × Fin z → ZMod p)
    (u : EuclideanSpace ℝ (Fin (n * z))) : Option (Fin n → ZMod p) := by
  classical
  exact if u ∈ regularCVPLattice H r ∧ ‖regularCVPTarget yTilde - u‖ = Real.sqrt n then
    some (decodeRegularVec r (cvpToRegMap yTilde u))
  else
    none

/-- Characterization of `cvpToResStep H r yTilde u = some e`. -/
@[simp]
theorem cvpToResStep_eq_some_iff {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z ↪ ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} {u : EuclideanSpace ℝ (Fin (n * z))}
    {e : Fin n → ZMod p} :
    cvpToResStep H r yTilde u = some e ↔
      (u ∈ regularCVPLattice H r ∧ ‖regularCVPTarget yTilde - u‖ = Real.sqrt n) ∧
        decodeRegularVec r (cvpToRegMap yTilde u) = e := by
  classical
  dsimp [cvpToResStep]
  split_ifs with hcond
  · simp [hcond]
  · simp [hcond]

/-- Randomized `CVP`-to-`ResSD` solver wrapper applying `cvpToResStep H r yTilde` to candidate
outputs of `alg`. -/
noncomputable def cvpToResSolver {p m n z : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (r : Fin z ↪ ZMod p)
    (yTilde : Fin n × Fin z → ZMod p)
    (alg : PMF (Option (EuclideanSpace ℝ (Fin (n * z))))) :
    PMF (Option (Fin n → ZMod p)) :=
  alg.map fun ou ↦ ou.bind (cvpToResStep H r yTilde)

/-- Definitional unfolding of `cvpToResSolver`. -/
theorem cvpToResSolver_def {p m n z : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (r : Fin z ↪ ZMod p)
    (yTilde : Fin n × Fin z → ZMod p)
    (alg : PMF (Option (EuclideanSpace ℝ (Fin (n * z))))) :
    cvpToResSolver H r yTilde alg =
      alg.map fun ou ↦ ou.bind (cvpToResStep H r yTilde) := by rfl

/-- Exact `PMF` solver success-probability preservation from `CVP` to `ResSD` for **all** primes
`p` (including `p = 2`) whenever `resSDSolutions H s (Set.range r)` is nonempty. -/
theorem cvpToResSolver_successProb_eq {p m n z : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z ↪ ZMod p} {s : Fin m → ZMod p}
    {yTilde : Fin n × Fin z → ZMod p} (hy : regularH H r *ᵥ yTilde = regularS s)
    (hne : (resSDSolutions H s (Set.range r)).Nonempty)
    (alg : PMF (Option (EuclideanSpace ℝ (Fin (n * z))))) :
    solverSuccessProb (cvpToResSolver H r yTilde alg) (resSDSolutions H s (Set.range r)) =
      solverSuccessProb alg (cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde)) := by
  have hne_reg := (nonempty_regSDSolutions_iff_nonempty_resSDSolutions H r s).mpr hne
  simp only [solverSuccessProb_def, cvpToResSolver_def]
  let mα : MeasurableSpace (Option (Fin n → ZMod p)) := ⊤
  let mβ : MeasurableSpace (Option (EuclideanSpace ℝ (Fin (n * z)))) := ⊤
  let f : Option (EuclideanSpace ℝ (Fin (n * z))) → Option (Fin n → ZMod p) :=
    fun ou ↦ ou.bind (cvpToResStep H r yTilde)
  have hmeas : Measurable f := fun _ _ ↦ trivial
  have hset : MeasurableSet (some '' resSDSolutions H s (Set.range r)) := trivial
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure, ← PMF.toMeasure_apply_eq_toOuterMeasure,
    PMF.toMeasure_map_apply (p := alg) (hf := hmeas) (hs := hset)]
  have heq : f ⁻¹' (some '' resSDSolutions H s (Set.range r)) =
      some '' cvpSolutions (regularCVPLattice H r) (regularCVPTarget yTilde) := by
    ext ou
    cases ou with
    | none => simp [f]
    | some u =>
      simp only [Set.mem_preimage, Set.mem_image, Option.some.injEq, f, Option.bind_some,
        cvpSolutions_regularCVPLattice_eq hy hne_reg]
      constructor
      · rintro ⟨e, _, hfu⟩
        exact ⟨u, (cvpToResStep_eq_some_iff.mp hfu.symm).1, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨decodeRegularVec r (cvpToRegMap yTilde v), ?_,
          (cvpToResStep_eq_some_iff.mpr ⟨hv, rfl⟩).symm⟩
        exact decodeRegularVec_mem_resSDSolutions_of_mem_regSDSolutions
          (cvpToRegMap_mem_regSDSolutions_of_norm_le hy hv.1 hv.2.le)
  rw [heq]

end ResSDToCVPReduction

section HybridBatchCVPAttack

/-- Left `m × g` submatrix `H_left` of the first `g` columns of `H` (`g ≤ n`). -/
def batchLeftH {F : Type*} {m n g : ℕ} (hg : g ≤ n) (H : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin g) F :=
  H.submatrix id (Fin.castLE hg)

/-- Definitional unfolding of `batchLeftH`. -/
theorem batchLeftH_def {F : Type*} {m n g : ℕ} (hg : g ≤ n) (H : Matrix (Fin m) (Fin n) F) :
    batchLeftH hg H = H.submatrix id (Fin.castLE hg) := by rfl

/-- Entrywise evaluation of `batchLeftH`. -/
@[simp]
theorem batchLeftH_apply {F : Type*} {m n g : ℕ} (hg : g ≤ n) (H : Matrix (Fin m) (Fin n) F)
    (row : Fin m) (col : Fin g) :
    batchLeftH hg H row col = H row (Fin.castLE hg col) := by rfl

/-- Right `m × (n - g)` submatrix `H_right` of the remaining `n - g` columns of `H` (`g ≤ n`). -/
def batchRightH {F : Type*} {m n g : ℕ} (hg : g ≤ n) (H : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin (n - g)) F :=
  H.submatrix id (fun j ↦ ⟨g + j.1, by omega⟩)

/-- Definitional unfolding of `batchRightH`. -/
theorem batchRightH_def {F : Type*} {m n g : ℕ} (hg : g ≤ n) (H : Matrix (Fin m) (Fin n) F) :
    batchRightH hg H = H.submatrix id (fun j ↦ ⟨g + j.1, by omega⟩) := by rfl

/-- Entrywise evaluation of `batchRightH`. -/
@[simp]
theorem batchRightH_apply {F : Type*} {m n g : ℕ} (hg : g ≤ n) (H : Matrix (Fin m) (Fin n) F)
    (row : Fin m) (col : Fin (n - g)) :
    batchRightH hg H row col = H row ⟨g + col.1, by omega⟩ := by rfl

/-- Prefix of length `g` of `e : Fin n → F` (`g ≤ n`). -/
def batchPrefix {F : Type*} {n g : ℕ} (hg : g ≤ n) (e : Fin n → F) : Fin g → F :=
  fun i ↦ e (Fin.castLE hg i)

/-- Definitional unfolding of `batchPrefix`. -/
theorem batchPrefix_def {F : Type*} {n g : ℕ} (hg : g ≤ n) (e : Fin n → F) :
    batchPrefix hg e = fun i ↦ e (Fin.castLE hg i) := by rfl

/-- Coordinate evaluation of `batchPrefix`. -/
@[simp]
theorem batchPrefix_apply {F : Type*} {n g : ℕ} (hg : g ≤ n) (e : Fin n → F) (i : Fin g) :
    batchPrefix hg e i = e (Fin.castLE hg i) := by rfl

/-- Suffix of length `n - g` of `e : Fin n → F` (`g ≤ n`). -/
def batchSuffix {F : Type*} {n g : ℕ} (hg : g ≤ n) (e : Fin n → F) : Fin (n - g) → F :=
  fun j ↦ e ⟨g + j.1, by omega⟩

/-- Definitional unfolding of `batchSuffix`. -/
theorem batchSuffix_def {F : Type*} {n g : ℕ} (hg : g ≤ n) (e : Fin n → F) :
    batchSuffix hg e = fun j ↦ e ⟨g + j.1, by omega⟩ := by rfl

/-- Coordinate evaluation of `batchSuffix`. -/
@[simp]
theorem batchSuffix_apply {F : Type*} {n g : ℕ} (hg : g ≤ n) (e : Fin n → F) (j : Fin (n - g)) :
    batchSuffix hg e j = e ⟨g + j.1, by omega⟩ := by rfl

/-- Concatenation of `e₁ : Fin g → F` and `e₂ : Fin (n - g) → F` into `Fin n → F` (`g ≤ n`). -/
def batchConcat {F : Type*} {n g : ℕ} (hg : g ≤ n) (e₁ : Fin g → F) (e₂ : Fin (n - g) → F) :
    Fin n → F :=
  Sum.elim e₁ e₂ ∘ (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hg))).symm

/-- Definitional unfolding of `batchConcat`. -/
theorem batchConcat_def {F : Type*} {n g : ℕ} (hg : g ≤ n) (e₁ : Fin g → F)
    (e₂ : Fin (n - g) → F) :
    batchConcat hg e₁ e₂ =
      Sum.elim e₁ e₂ ∘ (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hg))).symm := by rfl

private lemma splitEquiv_inl {n g : ℕ} (hg : g ≤ n) (i : Fin g) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hg))) (Sum.inl i) = Fin.castLE hg i := by
  ext; simp

private lemma splitEquiv_inr {n g : ℕ} (hg : g ≤ n) (j : Fin (n - g)) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hg))) (Sum.inr j) =
      ⟨g + j.1, by omega⟩ := by
  ext; simp

/-- Prefix of `batchConcat hg e₁ e₂` equals `e₁`. -/
@[simp]
theorem batchPrefix_batchConcat {F : Type*} {n g : ℕ} (hg : g ≤ n) (e₁ : Fin g → F)
    (e₂ : Fin (n - g) → F) :
    batchPrefix hg (batchConcat hg e₁ e₂) = e₁ := by
  ext i
  rw [batchPrefix_apply, ← splitEquiv_inl hg i, batchConcat_def, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl]

/-- Suffix of `batchConcat hg e₁ e₂` equals `e₂`. -/
@[simp]
theorem batchSuffix_batchConcat {F : Type*} {n g : ℕ} (hg : g ≤ n) (e₁ : Fin g → F)
    (e₂ : Fin (n - g) → F) :
    batchSuffix hg (batchConcat hg e₁ e₂) = e₂ := by
  ext j
  rw [batchSuffix_apply, ← splitEquiv_inr hg j, batchConcat_def, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inr]

/-- Concatenating `batchPrefix` and `batchSuffix` recovers `e`. -/
@[simp]
theorem batchConcat_prefix_suffix {F : Type*} {n g : ℕ} (hg : g ≤ n) (e : Fin n → F) :
    batchConcat hg (batchPrefix hg e) (batchSuffix hg e) = e := by
  ext k
  obtain ⟨u, rfl⟩ := (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hg))).surjective k
  rcases u with i | j
  · rw [batchConcat_def, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      batchPrefix_apply, splitEquiv_inl hg]
  · rw [batchConcat_def, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
      batchSuffix_apply, splitEquiv_inr hg]

/-- Matrix-vector product decomposition `H *ᵥ e = H_left *ᵥ e₁ + H_right *ᵥ e₂` (`g ≤ n`). -/
theorem mulVec_eq_batchLeftH_add_batchRightH {F : Type*} [Semiring F] {m n g : ℕ} (hg : g ≤ n)
    (H : Matrix (Fin m) (Fin n) F) (e : Fin n → F) :
    H *ᵥ e = batchLeftH hg H *ᵥ batchPrefix hg e + batchRightH hg H *ᵥ batchSuffix hg e := by
  ext row
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [← (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hg))).sum_comp, Fintype.sum_sum_type]
  congr 1

/-- Block-guessing characterization of `resSDSolutions` (`g ≤ n`). -/
theorem mem_resSDSolutions_iff_batchPrefix_batchSuffix {F : Type*} [Ring F] {m n g : ℕ}
    (hg : g ≤ n) {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F} {E : Set F} {e : Fin n → F} :
    e ∈ resSDSolutions H s E ↔
      (∀ i, batchPrefix hg e i ∈ E) ∧
        batchSuffix hg e ∈
          resSDSolutions (batchRightH hg H) (s - batchLeftH hg H *ᵥ batchPrefix hg e) E := by
  simp only [mem_resSDSolutions_iff, mulVec_eq_batchLeftH_add_batchRightH hg H e]
  constructor
  · rintro ⟨he, hsum⟩
    exact ⟨fun i ↦ he _, ⟨fun j ↦ he _, eq_sub_of_add_eq' hsum⟩⟩
  · rintro ⟨he₁, he₂, hsub⟩
    refine ⟨fun k ↦ ?_, add_eq_of_eq_sub' hsub⟩
    obtain ⟨u, rfl⟩ := (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hg))).surjective k
    rcases u with i | j
    · rw [splitEquiv_inl hg]; exact he₁ i
    · rw [splitEquiv_inr hg]; exact he₂ j

/-- Membership of `batchConcat hg e₁ e₂` in `resSDSolutions H s E`. -/
theorem batchConcat_mem_resSDSolutions_iff {F : Type*} [Ring F] {m n g : ℕ} (hg : g ≤ n)
    {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F} {E : Set F}
    {e₁ : Fin g → F} {e₂ : Fin (n - g) → F} :
    batchConcat hg e₁ e₂ ∈ resSDSolutions H s E ↔
      (∀ i, e₁ i ∈ E) ∧
        e₂ ∈ resSDSolutions (batchRightH hg H) (s - batchLeftH hg H *ᵥ e₁) E := by
  rw [mem_resSDSolutions_iff_batchPrefix_batchSuffix hg, batchPrefix_batchConcat,
    batchSuffix_batchConcat]

private lemma sigma_subtype_ext {α β : Type*} {P : α → Set β}
    {x y : Σ a : α, P a} (h₁ : x.1 = y.1) (h₂ : (x.2 : β) = (y.2 : β)) : x = y := by
  rcases x with ⟨a₁, b₁, hb₁⟩
  rcases y with ⟨a₂, b₂, hb₂⟩
  dsimp only at h₁ h₂
  subst h₁; subst h₂; rfl

/-- Disjoint-union decomposition of `resSDSolutions H s E` over prefix guesses `e₁ ∈ E^g`. -/
def batchGuessResSDEquiv {F : Type*} [Ring F] {m n g : ℕ} (hg : g ≤ n)
    (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (E : Set F) :
    resSDSolutions H s E ≃
      Σ e₁ : {v : Fin g → F // ∀ i, v i ∈ E},
        resSDSolutions (batchRightH hg H) (s - batchLeftH hg H *ᵥ e₁.1) E where
  toFun e :=
    let h := (mem_resSDSolutions_iff_batchPrefix_batchSuffix hg).mp e.2
    ⟨⟨batchPrefix hg e.1, h.1⟩, ⟨batchSuffix hg e.1, h.2⟩⟩
  invFun p :=
    ⟨batchConcat hg p.1.1 p.2.1, (batchConcat_mem_resSDSolutions_iff hg).mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv e := Subtype.ext (batchConcat_prefix_suffix hg e.1)
  right_inv p :=
    sigma_subtype_ext (Subtype.ext (batchPrefix_batchConcat hg p.1.1 p.2.1))
      (batchSuffix_batchConcat hg p.1.1 p.2.1)

/-- Explicit decomposition of `resSDSolutions H s (Set.range r)` into `z ^ g` residual `ResSD`
instances indexed by `α : Fin g → Fin z`. -/
noncomputable def batchGuessRangeEquiv {F : Type*} [Ring F] {m n g z : ℕ} (hg : g ≤ n)
    (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (r : Fin z ↪ F) :
    resSDSolutions H s (Set.range r) ≃
      Σ α : Fin g → Fin z,
        resSDSolutions (batchRightH hg H) (s - batchLeftH hg H *ᵥ (r ∘ α)) (Set.range r) where
  toFun e :=
    let h := (mem_resSDSolutions_iff_batchPrefix_batchSuffix hg).mp e.2
    let α : Fin g → Fin z := fun i ↦ Classical.choose (h.1 i)
    have hα : r ∘ α = batchPrefix hg e.1 := funext fun i ↦ Classical.choose_spec (h.1 i)
    ⟨α, ⟨batchSuffix hg e.1, by simpa [hα] using h.2⟩⟩
  invFun p :=
    ⟨batchConcat hg (r ∘ p.1) p.2.1,
      (batchConcat_mem_resSDSolutions_iff hg).mpr ⟨fun i ↦ ⟨p.1 i, rfl⟩, p.2.2⟩⟩
  left_inv e := by
    apply Subtype.ext
    have h := (mem_resSDSolutions_iff_batchPrefix_batchSuffix hg).mp e.2
    have hα : (r ∘ fun i ↦ Classical.choose (h.1 i)) = batchPrefix hg e.1 :=
      funext fun i ↦ Classical.choose_spec (h.1 i)
    change batchConcat hg (r ∘ fun i ↦ Classical.choose (h.1 i)) (batchSuffix hg e.1) = e.1
    rw [hα, batchConcat_prefix_suffix]
  right_inv p := by
    refine sigma_subtype_ext (funext fun i ↦ ?_)
      (batchSuffix_batchConcat hg (r ∘ p.1) p.2.1)
    have hmem : batchConcat hg (r ∘ p.1) p.2.1 ∈ resSDSolutions H s (Set.range r) :=
      (batchConcat_mem_resSDSolutions_iff hg).mpr ⟨fun k ↦ ⟨p.1 k, rfl⟩, p.2.2⟩
    have h := (mem_resSDSolutions_iff_batchPrefix_batchSuffix hg).mp hmem
    have hspec : r (Classical.choose (h.1 i)) = r (p.1 i) :=
      (Classical.choose_spec (h.1 i)).trans
        (congrFun (batchPrefix_batchConcat hg (r ∘ p.1) p.2.1) i)
    exact r.injective hspec

/-- Existence of `z ^ g` syndrome preimages on the shared `((n - g) * z)`-dimensional lattice
`regularCVPLattice (batchRightH hg H) r` when `batchRightH hg H` has full row rank and `2 ≤ z`. -/
theorem exists_batchCVPTargets {p m n g z : ℕ} [Fact p.Prime] (hg : g ≤ n)
    {H : Matrix (Fin m) (Fin n) (ZMod p)}
    (hRight : LinearIndependent (ZMod p) (batchRightH hg H).row)
    {r : Fin z ↪ ZMod p} (hz : 2 ≤ z) (s : Fin m → ZMod p) :
    ∃ yTildeBatch : (Fin g → Fin z) → Fin (n - g) × Fin z → ZMod p,
      ∀ α : Fin g → Fin z,
        regularH (batchRightH hg H) r *ᵥ yTildeBatch α =
          regularS (s - batchLeftH hg H *ᵥ (r ∘ α)) := by
  have hex : ∀ α : Fin g → Fin z, ∃ y : Fin (n - g) × Fin z → ZMod p,
      regularH (batchRightH hg H) r *ᵥ y = regularS (s - batchLeftH hg H *ᵥ (r ∘ α)) :=
    fun _ ↦ exists_regularH_mulVec_eq_regularS hRight hz _
  choose yTildeBatch hy using hex
  exact ⟨yTildeBatch, hy⟩

/-- Hybrid-BatchCVP reduction on the single shared `((n - g) * z)`-dimensional lattice
`regularCVPLattice (batchRightH hg H) r`: `(H, s)` is solvable over `Set.range r` iff one of the
`z ^ g` targets `regularCVPTarget (yTildeBatch α)` has a closest vector at distance `√(n - g)`. -/
theorem batchCVP_solution_iff {p m n g z : ℕ} [Fact p.Prime] (hg : g ≤ n)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {r : Fin z ↪ ZMod p} {s : Fin m → ZMod p}
    {yTildeBatch : (Fin g → Fin z) → Fin (n - g) × Fin z → ZMod p}
    (hy : ∀ α : Fin g → Fin z,
      regularH (batchRightH hg H) r *ᵥ yTildeBatch α =
        regularS (s - batchLeftH hg H *ᵥ (r ∘ α))) :
    (∀ (α : Fin g → Fin z) {uStar : EuclideanSpace ℝ (Fin ((n - g) * z))},
      uStar ∈ regularCVPLattice (batchRightH hg H) r →
      ‖regularCVPTarget (yTildeBatch α) - uStar‖ ≤ Real.sqrt (n - g : ℕ) →
      batchConcat hg (r ∘ α) (decodeRegularVec r (cvpToRegMap (yTildeBatch α) uStar)) ∈
        resSDSolutions H s (Set.range r)) ∧
    ((resSDSolutions H s (Set.range r)).Nonempty ↔
      ∃ (α : Fin g → Fin z) (uStar : EuclideanSpace ℝ (Fin ((n - g) * z))),
        uStar ∈ cvpSolutions (regularCVPLattice (batchRightH hg H) r)
          (regularCVPTarget (yTildeBatch α)) ∧
        ‖regularCVPTarget (yTildeBatch α) - uStar‖ = Real.sqrt (n - g : ℕ)) := by
  have hrec : ∀ (α : Fin g → Fin z) {uStar : EuclideanSpace ℝ (Fin ((n - g) * z))},
      uStar ∈ regularCVPLattice (batchRightH hg H) r →
      ‖regularCVPTarget (yTildeBatch α) - uStar‖ ≤ Real.sqrt (n - g : ℕ) →
      batchConcat hg (r ∘ α) (decodeRegularVec r (cvpToRegMap (yTildeBatch α) uStar)) ∈
        resSDSolutions H s (Set.range r) := by
    intro α uStar hu hnorm
    rw [batchConcat_mem_resSDSolutions_iff hg]
    exact ⟨fun i ↦ ⟨α i, rfl⟩,
      decodeRegularVec_mem_resSDSolutions_of_mem_regSDSolutions
        (cvpToRegMap_mem_regSDSolutions_of_norm_le (hy α) hu hnorm)⟩
  refine ⟨hrec, ⟨?_, fun ⟨α, uStar, huCVP, hnorm⟩ ↦
    ⟨_, hrec α (mem_cvpSolutions_iff.mp huCVP).1 hnorm.le⟩⟩⟩
  rintro ⟨e, he⟩
  rw [mem_resSDSolutions_iff_batchPrefix_batchSuffix hg] at he
  choose α hα using he.1
  have hpre : batchPrefix hg e = r ∘ α := funext fun i ↦ (hα i).symm
  have hsuf : batchSuffix hg e ∈
      resSDSolutions (batchRightH hg H) (s - batchLeftH hg H *ᵥ (r ∘ α)) (Set.range r) := by
    simpa [hpre] using he.2
  have hreg := expandVec_mem_regSDSolutions_iff.mpr hsuf
  refine ⟨α, regularCVPTarget (yTildeBatch α) -
      liftZModReal (expandVec r (batchSuffix hg e) ∘ finProdFinEquiv.symm),
    sub_liftZModReal_mem_cvpSolutions (hy α) hreg, ?_⟩
  simpa [sub_sub_cancel] using norm_liftZModReal_eq_sqrt_of_mem_regSDSolutions hreg

/-- Number of guessed blocks `g = ⌈0.058 * z * n * log_z 2⌉` for the Hybrid-BatchCVP attack. -/
noncomputable def batchGuessBlocks (z n : ℕ) : ℕ :=
  ⌈(58 / 1000 : ℝ) * (z : ℝ) * (n : ℝ) * Real.logb z 2⌉₊

/-- Definitional unfolding of `batchGuessBlocks`. -/
theorem batchGuessBlocks_def (z n : ℕ) :
    batchGuessBlocks z n = ⌈(58 / 1000 : ℝ) * (z : ℝ) * (n : ℝ) * Real.logb z 2⌉₊ := by rfl

/-- Dimension-reduction monotonicity `2 ^ (0.058 * z * (n - g)) ≤ 2 ^ (0.058 * z * n)`. -/
theorem rpow_batchGuessBlocks_reduced_le (z n : ℕ) :
    (2 : ℝ) ^ ((58 / 1000 : ℝ) * (z : ℝ) * ((n : ℝ) - (batchGuessBlocks z n : ℝ))) ≤
      (2 : ℝ) ^ ((58 / 1000 : ℝ) * (z : ℝ) * (n : ℝ)) := by
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)

/-- For `2 ≤ z`, the batch size `M = z ^ (batchGuessBlocks z n)` satisfies
`2 ^ (0.058 * z * n) ≤ z ^ (batchGuessBlocks z n)`. -/
theorem rpow_le_pow_batchGuessBlocks {z : ℕ} (hz : 2 ≤ z) (n : ℕ) :
    (2 : ℝ) ^ ((58 / 1000 : ℝ) * (z : ℝ) * (n : ℝ)) ≤ (z : ℝ) ^ batchGuessBlocks z n := by
  have hz2 : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith
  have hz_gt1 : (1 : ℝ) < (z : ℝ) := by linarith
  have hceil : (58 / 1000 : ℝ) * (z : ℝ) * (n : ℝ) * Real.logb z 2 ≤
      (batchGuessBlocks z n : ℝ) := by rw [batchGuessBlocks_def]; exact Nat.le_ceil _
  calc (2 : ℝ) ^ ((58 / 1000 : ℝ) * (z : ℝ) * (n : ℝ))
      = ((z : ℝ) ^ Real.logb z 2) ^ ((58 / 1000 : ℝ) * (z : ℝ) * (n : ℝ)) := by
        rw [Real.rpow_logb hz_pos hz_gt1.ne' (by norm_num : (0 : ℝ) < 2)]
    _ = (z : ℝ) ^ ((58 / 1000 : ℝ) * (z : ℝ) * (n : ℝ) * Real.logb z 2) := by
        rw [← Real.rpow_mul hz_pos.le, mul_comm (Real.logb (z : ℝ) 2)]
    _ ≤ (z : ℝ) ^ (batchGuessBlocks z n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hz_gt1.le hceil
    _ = (z : ℝ) ^ batchGuessBlocks z n := Real.rpow_natCast (z : ℝ) _

/-- Combined Batch-CVP applicability threshold chain
`2 ^ (0.058 * z * (n - g)) ≤ 2 ^ (0.058 * z * n) ≤ z ^ g` for `2 ≤ z`. -/
theorem batchGuessBlocks_threshold_chain {z : ℕ} (hz : 2 ≤ z) (n : ℕ) :
    (2 : ℝ) ^ ((58 / 1000 : ℝ) * (z : ℝ) * ((n : ℝ) - (batchGuessBlocks z n : ℝ))) ≤
      (2 : ℝ) ^ ((58 / 1000 : ℝ) * (z : ℝ) * (n : ℝ)) ∧
    (2 : ℝ) ^ ((58 / 1000 : ℝ) * (z : ℝ) * (n : ℝ)) ≤ (z : ℝ) ^ batchGuessBlocks z n :=
  ⟨rpow_batchGuessBlocks_reduced_le z n, rpow_le_pow_batchGuessBlocks hz n⟩

/-- For `2 ≤ z ≤ 17` (in particular for all CROSS-R-SDP parameters `2 ≤ z' ≤ 7`), the guessed
block count `batchGuessBlocks z n` satisfies `batchGuessBlocks z n ≤ n`. -/
theorem batchGuessBlocks_le_of_le_seventeen {z : ℕ} (hz2 : 2 ≤ z) (hz17 : z ≤ 17) (n : ℕ) :
    batchGuessBlocks z n ≤ n := by
  rw [batchGuessBlocks_def]
  refine Nat.ceil_le.mpr ?_
  have hz_real : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
  have hz17_real : (z : ℝ) ≤ 17 := by exact_mod_cast hz17
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log 2 ≤ Real.log (z : ℝ) :=
    Real.log_le_log (by norm_num) hz_real
  have hlogb_le : Real.logb (z : ℝ) 2 ≤ 1 := by
    rw [Real.logb, div_le_one (lt_of_lt_of_le hlog2_pos hlog_le)]
    exact hlog_le
  have hlogb_nonneg : 0 ≤ Real.logb (z : ℝ) 2 :=
    Real.logb_nonneg (by linarith) (by norm_num)
  calc (58 / 1000 : ℝ) * (z : ℝ) * (n : ℝ) * Real.logb (z : ℝ) 2
      ≤ (58 / 1000 : ℝ) * 17 * (n : ℝ) * 1 := by
        gcongr
    _ ≤ (n : ℝ) := by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith

end HybridBatchCVPAttack

end Papers.arxiv_2604_09292
