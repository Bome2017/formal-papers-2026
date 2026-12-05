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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2604_09292.PrelimReductions

import Mathlib.Data.Fintype.Perm

/-!
# Regular Syndrome Decoding Modeling and Bi-Regular Permutations (Section 3.1–3.2.1)

Formalizes Sections 3.1 and 3.2.1 (`sec:regular`) of `main.tex`
(`arXiv:2604.09292v1`) under standard Lean axioms:

1. Block expansion `expandMatrix` (`M^E`, `not:expand`), `blockSumMatrix` (`U_n`), `regularH`
   (`H̃`), `regularS` (`s̃`), and indicator encoding `expandVec` (`ẽ`, `def:regular`).
2. Bijection `resRegEquiv` between `ResSD` and weight-`n` `RegSD` solutions (`lem:ResRegBij`),
   randomized solver success-probability preservation (`th:red1`), and Hamming-weight /
   Euclidean-norm minimality (`main.tex:532-534`).
3. Within-block linear dependency threshold `3 ≤ z'` (`main.tex:546-547`).
4. Bi-regular permutations (`def:biregular`), exact Schur-complement determinant formula for the
   leading `(2n - k) × (2n - k)` submatrix of `H̃ P`, systematic-form theorem when the leading
   `n - k` columns of `H` are invertible, full row rank of `regularH H r` whenever `H` has full
   row rank and `2 ≤ z`, and an explicit non-degenerate counterexample over `ZMod 7` with
   primitive-root subgroup `E = {1, 2, 4}` refuting the unguarded claim in `main.tex:558-560`.

## Main declarations
- `expandMatrix`, `blockSumMatrix`, `regularH`, `regularS`, `expandVec`, `decodeRegularVec`
- `isLightRegular_of_regularH_of_hammingNorm_le`, `resRegEquiv`, `regularToResSolver`,
  `resReg_liftSolver_successProb`
- `nonempty_block_linearDep_iff`, `BiregularPerm`, `regularHPermuted`, `regularHLeftSubmatrix`,
  `det_regularHLeftSubmatrix`, `systematicForm_of_isUnit_leftSubmatrix`,
  `linearIndependent_row_regularH`
- `erratum1_H`, `erratum1_r`, `erratum1_unique_solution`, `erratum1_counterexample`

## Source correspondence
- `not:expand` (`main.tex:477-481`), `def:regular` (`main.tex:497-505`),
  `lem:ResRegBij` (`main.tex:508-520`), `th:red1` (`main.tex:523-530`),
  `main.tex:532-534`, `main.tex:546-547`, `def:biregular` (`main.tex:551-555`),
  `main.tex:558-560`.

## Formalization Notes
Proposition (`main.tex:558-560`) omits the requirement that the first `n - k` columns of `H`
be linearly independent (since `def:biregular` fixes block order); proved iff characterization
in `isUnit_det_regularHLeftSubmatrix_iff` and counterexample in `erratum1_counterexample`.
-/

public section

namespace Papers.arxiv_2604_09292

open Matrix Finset TauCeti

section RegularExpansion

variable {F : Type*}

/-- Expanded parity-check matrix `M^E` with `z` scaled copies of each column of `M`
(`not:expand`). -/
def expandMatrix [Mul F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F) (r : Fin z → F) :
    Matrix (Fin m) (Fin n × Fin z) F :=
  Matrix.of fun row (i, j) ↦ r j * H row i

/-- Definitional unfolding of `expandMatrix`. -/
theorem expandMatrix_def [Mul F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F) (r : Fin z → F) :
    expandMatrix H r = Matrix.of fun row (i, j) ↦ r j * H row i := by rfl

/-- Entrywise evaluation of `expandMatrix`. -/
@[simp]
theorem expandMatrix_apply [Mul F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F) (r : Fin z → F)
    (row : Fin m) (i : Fin n) (j : Fin z) :
    expandMatrix H r row (i, j) = r j * H row i := by rfl

/-- Matrix-vector product with `expandMatrix H r`. -/
theorem expandMatrix_mulVec [CommSemiring F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F)
    (r : Fin z → F) (x : Fin n × Fin z → F) (row : Fin m) :
    (expandMatrix H r *ᵥ x) row = ∑ i : Fin n, H row i * ∑ j : Fin z, r j * x (i, j) := by
  simp only [Matrix.mulVec, dotProduct, expandMatrix_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Block-sum constraint matrix `U_n` with `n` rows summing each length-`z` block. -/
def blockSumMatrix (F : Type*) [Zero F] [One F] (n z : ℕ) :
    Matrix (Fin n) (Fin n × Fin z) F :=
  Matrix.of fun i (i', _) ↦ if i = i' then 1 else 0

/-- Definitional unfolding of `blockSumMatrix`. -/
theorem blockSumMatrix_def (F : Type*) [Zero F] [One F] (n z : ℕ) :
    blockSumMatrix F n z = Matrix.of fun i (i', _) ↦ if i = i' then 1 else 0 := by rfl

/-- Entrywise evaluation of `blockSumMatrix`. -/
@[simp]
theorem blockSumMatrix_apply (F : Type*) [Zero F] [One F] (n z : ℕ) (i i' : Fin n) (j : Fin z) :
    blockSumMatrix F n z i (i', j) = if i = i' then 1 else 0 := by rfl

/-- Multiplying `blockSumMatrix F n z` by `x` sums each block of `x`. -/
theorem blockSumMatrix_mulVec [Semiring F] {n z : ℕ} (x : Fin n × Fin z → F) (i : Fin n) :
    (blockSumMatrix F n z *ᵥ x) i = ∑ j : Fin z, x (i, j) := by
  simp only [Matrix.mulVec, dotProduct, blockSumMatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'; simp [hi'.symm]
  · intro hi; exact False.elim (hi (mem_univ i))

/-- Regularized parity-check matrix `H̃` stacking `blockSumMatrix` over `expandMatrix`
(`def:regular`). -/
def regularH [Semiring F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F) (r : Fin z → F) :
    Matrix (Fin (n + m)) (Fin n × Fin z) F :=
  (Matrix.fromRows (blockSumMatrix F n z) (expandMatrix H r)).reindex finSumFinEquiv
    (Equiv.refl _)

/-- Definitional unfolding of `regularH`. -/
theorem regularH_def [Semiring F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F) (r : Fin z → F) :
    regularH H r =
      (Matrix.fromRows (blockSumMatrix F n z) (expandMatrix H r)).reindex finSumFinEquiv
        (Equiv.refl _) := by rfl

/-- Top block evaluation of `regularH` at `Fin.castAdd m i`. -/
@[simp]
theorem regularH_apply_castAdd [Semiring F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F)
    (r : Fin z → F) (i : Fin n) (col : Fin n × Fin z) :
    regularH H r (Fin.castAdd m i) col = blockSumMatrix F n z i col := by
  change regularH H r (finSumFinEquiv (Sum.inl i)) col = _
  simp [regularH_def]

/-- Bottom block evaluation of `regularH` at `Fin.natAdd n row`. -/
@[simp]
theorem regularH_apply_natAdd [Semiring F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F)
    (r : Fin z → F) (row : Fin m) (col : Fin n × Fin z) :
    regularH H r (Fin.natAdd n row) col = expandMatrix H r row col := by
  change regularH H r (finSumFinEquiv (Sum.inr row)) col = _
  simp [regularH_def]

/-- Top block evaluation of `regularH` via `finSumFinEquiv`. -/
theorem regularH_apply_inl [Semiring F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F)
    (r : Fin z → F) (i : Fin n) (col : Fin n × Fin z) :
    regularH H r (finSumFinEquiv (Sum.inl i)) col = blockSumMatrix F n z i col := by
  simp

/-- Bottom block evaluation of `regularH` via `finSumFinEquiv`. -/
theorem regularH_apply_inr [Semiring F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F)
    (r : Fin z → F) (row : Fin m) (col : Fin n × Fin z) :
    regularH H r (finSumFinEquiv (Sum.inr row)) col = expandMatrix H r row col := by
  simp

/-- Matrix-vector product with `regularH H r`. -/
theorem regularH_mulVec [Semiring F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F) (r : Fin z → F)
    (x : Fin n × Fin z → F) :
    regularH H r *ᵥ x =
      Sum.elim (blockSumMatrix F n z *ᵥ x) (expandMatrix H r *ᵥ x) ∘ finSumFinEquiv.symm := by
  ext k
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
  rcases u with i | row <;> simp [Matrix.mulVec, dotProduct]

/-- Augmented syndrome `s̃ = (1, ..., 1 | s)` (`def:regular`). -/
def regularS [One F] {m n : ℕ} (s : Fin m → F) : Fin (n + m) → F :=
  Sum.elim (fun _ : Fin n ↦ (1 : F)) s ∘ finSumFinEquiv.symm

/-- Definitional unfolding of `regularS`. -/
theorem regularS_def [One F] {m n : ℕ} (s : Fin m → F) :
    regularS (n := n) s = Sum.elim (fun _ : Fin n ↦ (1 : F)) s ∘ finSumFinEquiv.symm := by rfl

/-- Top block evaluation of `regularS` at `Fin.castAdd m i`. -/
@[simp]
theorem regularS_apply_castAdd [One F] {m n : ℕ} (s : Fin m → F) (i : Fin n) :
    regularS (n := n) s (Fin.castAdd m i) = (1 : F) := by
  change regularS (n := n) s (finSumFinEquiv (Sum.inl i)) = _
  simp [regularS_def]

/-- Bottom block evaluation of `regularS` at `Fin.natAdd n row`. -/
@[simp]
theorem regularS_apply_natAdd [One F] {m n : ℕ} (s : Fin m → F) (row : Fin m) :
    regularS (n := n) s (Fin.natAdd n row) = s row := by
  change regularS (n := n) s (finSumFinEquiv (Sum.inr row)) = _
  simp [regularS_def]

/-- Top block evaluation of `regularS` via `finSumFinEquiv`. -/
theorem regularS_apply_inl [One F] {m n : ℕ} (s : Fin m → F) (i : Fin n) :
    regularS (n := n) s (finSumFinEquiv (Sum.inl i)) = (1 : F) := by simp

/-- Bottom block evaluation of `regularS` via `finSumFinEquiv`. -/
theorem regularS_apply_inr [One F] {m n : ℕ} (s : Fin m → F) (row : Fin m) :
    regularS (n := n) s (finSumFinEquiv (Sum.inr row)) = s row := by simp

/-- Indicator encoding `ẽ` of `e : Fin n → F` relative to `r : Fin z ↪ F` (`def:regular`). -/
def expandVec [Zero F] [One F] [DecidableEq F] {n z : ℕ} (r : Fin z ↪ F) (e : Fin n → F) :
    Fin n × Fin z → F :=
  fun (i, j) ↦ if r j = e i then 1 else 0

/-- Definitional unfolding of `expandVec`. -/
theorem expandVec_def [Zero F] [One F] [DecidableEq F] {n z : ℕ} (r : Fin z ↪ F)
    (e : Fin n → F) :
    expandVec r e = fun (i, j) ↦ if r j = e i then 1 else 0 := by rfl

/-- Coordinate evaluation of `expandVec`. -/
@[simp]
theorem expandVec_apply [Zero F] [One F] [DecidableEq F] {n z : ℕ} (r : Fin z ↪ F)
    (e : Fin n → F) (i : Fin n) (j : Fin z) :
    expandVec r e (i, j) = if r j = e i then 1 else 0 := by rfl

/-- Block slice of `expandVec r e`. -/
@[simp]
theorem expandVec_blockVec [Zero F] [One F] [DecidableEq F] {n z : ℕ} (r : Fin z ↪ F)
    (e : Fin n → F) (i : Fin n) :
    blockVec (expandVec r e) i = fun j ↦ if r j = e i then 1 else 0 := by
  ext j; simp [blockVec_apply, expandVec_apply]

/-- When `e i = r j₀`, the `i`-th block of `expandVec r e` is `Pi.single j₀ 1`. -/
theorem expandVec_blockVec_single [Zero F] [One F] [DecidableEq F] {n z : ℕ} (r : Fin z ↪ F)
    (e : Fin n → F) {i : Fin n} {j₀ : Fin z} (h : e i = r j₀) :
    blockVec (expandVec r e) i = Pi.single j₀ (1 : F) := by
  ext j; simp [Pi.single_apply, h, r.injective.eq_iff]

/-- Linear decoding map `x ↦ (i ↦ ∑ j, x (i, j) * r j)`. -/
def decodeRegularVec [Semiring F] {n z : ℕ} (r : Fin z → F) (x : Fin n × Fin z → F) :
    Fin n → F :=
  fun i ↦ ∑ j : Fin z, x (i, j) * r j

/-- Definitional unfolding of `decodeRegularVec`. -/
theorem decodeRegularVec_def [Semiring F] {n z : ℕ} (r : Fin z → F) (x : Fin n × Fin z → F) :
    decodeRegularVec r x = fun i ↦ ∑ j : Fin z, x (i, j) * r j := by rfl

/-- Coordinate evaluation of `decodeRegularVec`. -/
@[simp]
theorem decodeRegularVec_apply [Semiring F] {n z : ℕ} (r : Fin z → F) (x : Fin n × Fin z → F)
    (i : Fin n) :
    decodeRegularVec r x i = ∑ j : Fin z, x (i, j) * r j := by rfl

/-- `decodeRegularVec` left-inverts `expandVec` on vectors with entries in `Set.range r`. -/
theorem decodeRegularVec_expandVec [Semiring F] [DecidableEq F] {n z : ℕ} (r : Fin z ↪ F)
    {e : Fin n → F} (he : ∀ i, e i ∈ Set.range r) :
    decodeRegularVec r (expandVec r e) = e := by
  ext i
  obtain ⟨j₀, hj₀⟩ := he i
  simp [decodeRegularVec_apply, expandVec_apply, ← hj₀, r.injective.eq_iff]

end RegularExpansion

section ResRegReduction

variable {F : Type*}

private theorem blockHamming_ge_one_of_regularH [Semiring F] [Nontrivial F] [DecidableEq F]
    {m n z : ℕ} {H : Matrix (Fin m) (Fin n) F} {r : Fin z → F} {s : Fin m → F}
    {x : Fin n × Fin z → F} (hx : regularH H r *ᵥ x = regularS s) (i : Fin n) :
    1 ≤ hammingNorm (blockVec x i) := by
  have hi := congrFun hx (finSumFinEquiv (Sum.inl i))
  simp only [regularH_mulVec, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
    blockSumMatrix_mulVec, regularS_apply_inl] at hi
  by_contra hlt
  have h0 : ∀ j : Fin z, x (i, j) = 0 := by
    intro j; by_contra hne
    exact hlt (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
      ⟨mem_univ j, by simpa [blockVec_apply] using hne⟩⟩)
  exact zero_ne_one ((Finset.sum_eq_zero fun j _ ↦ h0 j) ▸ hi)

/-- Every solution `x` to `regularH H r *ᵥ x = regularS s` has Hamming weight at least `n`
(`main.tex:517, 532-534`). -/
theorem hammingNorm_ge_of_blockSum_eq_one [Semiring F] [Nontrivial F] [DecidableEq F]
    {m n z : ℕ} {H : Matrix (Fin m) (Fin n) F} {r : Fin z → F} {s : Fin m → F}
    {x : Fin n × Fin z → F} (hx : regularH H r *ᵥ x = regularS s) :
    n ≤ hammingNorm x := by
  rw [hammingNorm_prod_eq_sum]
  calc n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, hammingNorm (blockVec x i) :=
      Finset.sum_le_sum fun i _ ↦ blockHamming_ge_one_of_regularH hx i

/-- Any solution of `regularH H r *ᵥ x = regularS s` with Hamming weight `≤ n` is light-regular
(first part of `lem:ResRegBij`). -/
theorem isLightRegular_of_regularH_of_hammingNorm_le [Semiring F] [Nontrivial F] [DecidableEq F]
    {m n z : ℕ} {H : Matrix (Fin m) (Fin n) F} {r : Fin z → F} {s : Fin m → F}
    {x : Fin n × Fin z → F} (hx : regularH H r *ᵥ x = regularS s) (hw : hammingNorm x ≤ n) :
    IsLightRegular x := by
  have hge := blockHamming_ge_one_of_regularH hx
  have hsum_eq : ∑ _i : Fin n, 1 = ∑ i : Fin n, hammingNorm (blockVec x i) :=
    (le_antisymm (by simpa [hammingNorm_prod_eq_sum] using hw)
      (Finset.sum_le_sum fun i _ ↦ hge i)).symm
  have hreg : IsRegular x := by
    rw [isRegular_iff]
    exact fun i ↦ ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hge j)).mp hsum_eq i (mem_univ i)).symm
  rw [isLightRegular_iff]
  refine ⟨hreg, fun i j ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp ((isRegular_iff.mp hreg) i)
  by_cases hjj : j = j₀
  · right; subst hjj
    have hi := congrFun hx (finSumFinEquiv (Sum.inl i))
    simp only [regularH_mulVec, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      blockSumMatrix_mulVec, regularS_apply_inl] at hi
    have hsingle : ∑ k : Fin z, x (i, k) = x (i, j) := by
      refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ False.elim (h (mem_univ j)))
      by_contra hk0
      exact hkj (Finset.mem_singleton.mp (hj₀ ▸ Finset.mem_filter.mpr
        ⟨mem_univ k, by simpa [blockVec_apply] using hk0⟩))
    exact hsingle ▸ hi
  · left; by_contra hne
    exact hjj (Finset.mem_singleton.mp (hj₀ ▸ Finset.mem_filter.mpr
      ⟨mem_univ j, by simpa [blockVec_apply] using hne⟩))

/-- Any solution of `regularH H r *ᵥ x = regularS s` with Hamming weight `≤ n` has weight `n`. -/
theorem hammingNorm_eq_of_regularH_of_hammingNorm_le [Semiring F] [Nontrivial F] [DecidableEq F]
    {m n z : ℕ} {H : Matrix (Fin m) (Fin n) F} {r : Fin z → F} {s : Fin m → F}
    {x : Fin n × Fin z → F} (hx : regularH H r *ᵥ x = regularS s) (hw : hammingNorm x ≤ n) :
    hammingNorm x = n :=
  (isLightRegular_of_regularH_of_hammingNorm_le hx hw).hammingNorm_eq

/-- Solutions in `regSDSolutions (regularH H r) (regularS s)` coincide with light-regular
solutions, and also with minimum-Hamming-weight solutions (`main.tex:532-534`). -/
theorem regSDSolutions_regularH_eq_lightRegular [Semiring F] [Nontrivial F] [DecidableEq F]
    {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F) (r : Fin z → F) (s : Fin m → F) :
    regSDSolutions (regularH H r) (regularS s) =
      {x | IsLightRegular x ∧ regularH H r *ᵥ x = regularS s} := by
  ext x; rw [mem_regSDSolutions_iff]
  exact ⟨fun ⟨hr, hx⟩ ↦ ⟨isLightRegular_of_regularH_of_hammingNorm_le hx hr.hammingNorm_eq.le, hx⟩,
    fun ⟨hl, hx⟩ ↦ ⟨hl.isRegular, hx⟩⟩

private theorem expandMatrix_mulVec_decode [CommSemiring F] {m n z : ℕ}
    (H : Matrix (Fin m) (Fin n) F) (r : Fin z → F) (x : Fin n × Fin z → F) :
    expandMatrix H r *ᵥ x = H *ᵥ decodeRegularVec r x := by
  ext row; rw [expandMatrix_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [decodeRegularVec_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem blockSum_eq_one_of_light [Semiring F] [Nontrivial F] [DecidableEq F] {n z : ℕ}
    {x : Fin n × Fin z → F} (hx : IsLightRegular x) :
    blockSumMatrix F n z *ᵥ x = fun _ ↦ 1 := by
  ext i; rw [blockSumMatrix_mulVec]
  obtain ⟨j₀, hj₀⟩ := isLightRegular_iff_exists_single.mp hx i
  have hsingle : ∀ j : Fin z, x (i, j) = (Pi.single j₀ (1 : F) : Fin z → F) j := fun j ↦ by
    simpa only [blockVec_apply] using congrFun hj₀ j
  simp [hsingle]

private theorem decode_mem_res_iff_of_light [CommSemiring F] [Nontrivial F] [DecidableEq F]
    {m n z : ℕ} {H : Matrix (Fin m) (Fin n) F} {r : Fin z ↪ F} {s : Fin m → F}
    {x : Fin n × Fin z → F} (hx : IsLightRegular x) :
    decodeRegularVec r x ∈ resSDSolutions H s (Set.range r) ↔
      x ∈ regSDSolutions (regularH H r) (regularS s) := by
  rw [mem_resSDSolutions_iff, mem_regSDSolutions_iff]
  constructor
  · rintro ⟨_, hHe⟩
    refine ⟨hx.isRegular, ?_⟩
    rw [regularH_mulVec, regularS_def, blockSum_eq_one_of_light hx, expandMatrix_mulVec_decode, hHe]
  · rintro ⟨_, hHx⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨j₀, hj₀⟩ := isLightRegular_iff_exists_single.mp hx i
      have hsingle : ∀ j : Fin z, x (i, j) = (Pi.single j₀ (1 : F) : Fin z → F) j := fun j ↦ by
        simpa only [blockVec_apply] using congrFun hj₀ j
      refine ⟨j₀, ?_⟩
      rw [decodeRegularVec_apply, Finset.sum_eq_single j₀]
      · simp [hsingle j₀]
      · intro k _ hkj; simp [hsingle k, hkj]
      · intro hmem; exact False.elim (hmem (mem_univ j₀))
    · rw [← expandMatrix_mulVec_decode]
      ext row
      simpa [regularH_mulVec, regularS_apply_inr] using congrFun hHx (finSumFinEquiv (Sum.inr row))

/-- `expandVec r e` solves `(regularH H r, regularS s)` iff `e` solves `(H, s)` in
`Set.range r`. -/
theorem expandVec_mem_regSDSolutions_iff [CommSemiring F] [Nontrivial F] [DecidableEq F]
    {m n z : ℕ} {H : Matrix (Fin m) (Fin n) F} {r : Fin z ↪ F} {s : Fin m → F}
    {e : Fin n → F} :
    expandVec r e ∈ regSDSolutions (regularH H r) (regularS s) ↔
      e ∈ resSDSolutions H s (Set.range r) := by
  constructor
  · intro hx
    have hx' := mem_regSDSolutions_iff.mp hx
    have hl := isLightRegular_of_regularH_of_hammingNorm_le hx'.2 hx'.1.hammingNorm_eq.le
    have he : ∀ i : Fin n, e i ∈ Set.range r := fun i ↦ by
      have hcard : 0 < (Finset.univ.filter fun j : Fin z ↦ blockVec (expandVec r e) i j ≠ 0).card :=
        by
          have h1 : hammingNorm (blockVec (expandVec r e) i) = 1 := (isRegular_iff.mp hx'.1) i
          simpa [hammingNorm] using (show 0 < hammingNorm (blockVec (expandVec r e) i) by omega)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
      have hjne := (Finset.mem_filter.mp hj).2
      rw [blockVec_apply, expandVec_apply] at hjne
      by_cases hre : r j = e i
      · exact ⟨j, hre⟩
      · simp [hre] at hjne
    simpa [decodeRegularVec_expandVec r he] using (decode_mem_res_iff_of_light hl).mpr hx
  · intro he
    have he' := (mem_resSDSolutions_iff.mp he).1
    have hl : IsLightRegular (expandVec r e) := isLightRegular_iff_exists_single.mpr fun i ↦
      let ⟨j₀, hj₀⟩ := he' i
      ⟨j₀, expandVec_blockVec_single r e hj₀.symm⟩
    exact (decode_mem_res_iff_of_light hl).mp (by simpa [decodeRegularVec_expandVec r he'] using he)

/-- Explicit bijection (`lem:ResRegBij`, `main.tex:508-520`) between `ResSD` and `RegSD`
solutions of `(regularH H r, regularS s)`. -/
def resRegEquiv [CommSemiring F] [Nontrivial F] [DecidableEq F] {m n z : ℕ}
    (H : Matrix (Fin m) (Fin n) F) (r : Fin z ↪ F) (s : Fin m → F) :
    resSDSolutions H s (Set.range r) ≃ regSDSolutions (regularH H r) (regularS s) where
  toFun e := ⟨expandVec r e.1, expandVec_mem_regSDSolutions_iff.mpr e.2⟩
  invFun x := by
    have hx := mem_regSDSolutions_iff.mp x.2
    have hl := isLightRegular_of_regularH_of_hammingNorm_le hx.2 hx.1.hammingNorm_eq.le
    exact ⟨decodeRegularVec r x.1, (decode_mem_res_iff_of_light hl).mpr x.2⟩
  left_inv e := by
    ext i; exact congrFun (decodeRegularVec_expandVec r (mem_resSDSolutions_iff.mp e.2).1) i
  right_inv x := by
    ext ⟨i, j⟩
    have hx := mem_regSDSolutions_iff.mp x.2
    have hl := isLightRegular_of_regularH_of_hammingNorm_le hx.2 hx.1.hammingNorm_eq.le
    obtain ⟨j₀, hj₀⟩ := isLightRegular_iff_exists_single.mp hl i
    have hsingle : ∀ k : Fin z, x.1 (i, k) = (Pi.single j₀ (1 : F) : Fin z → F) k := fun k ↦ by
      simpa only [blockVec_apply] using congrFun hj₀ k
    have hdec : decodeRegularVec r x.1 i = r j₀ := by
      rw [decodeRegularVec_apply, Finset.sum_eq_single j₀]
      · simp [hsingle j₀]
      · intro k _ hkj; simp [hsingle k, hkj]
      · intro hmem; exact False.elim (hmem (mem_univ j₀))
    change expandVec r (decodeRegularVec r x.1) (i, j) = x.1 (i, j)
    simp only [expandVec_apply, hdec, r.injective.eq_iff, hsingle j, Pi.single_apply]

/-- Post-composition via `decodeRegularVec` preserves success probability (`th:red1`,
`main.tex:523-530`) for solvers returning light-regular candidates. -/
theorem resReg_mapSolver_successProb [CommSemiring F] [Nontrivial F] [DecidableEq F] {m n z : ℕ}
    (H : Matrix (Fin m) (Fin n) F) (r : Fin z ↪ F) (s : Fin m → F)
    (alg : PMF (Option (lightRegularSet F n z))) :
    solverSuccessProb (mapSolver alg fun x ↦ decodeRegularVec r x.1)
        (resSDSolutions H s (Set.range r)) =
      solverSuccessProb alg {x | x.1 ∈ regSDSolutions (regularH H r) (regularS s)} :=
  solverSuccessProb_mapSolver_eq alg fun x ↦
    decode_mem_res_iff_of_light (mem_lightRegularSet_iff.mp x.2)

/-- Decidability of `IsRegular`. -/
instance instDecidablePredIsRegular [Semiring F] [DecidableEq F] {t z : ℕ} :
    DecidablePred (IsRegular (F := F) (t := t) (z := z)) := fun x ↦
  decidable_of_iff _ (Iff.of_eq (isRegular_def x)).symm

/-- Decidability of `IsLightRegular`. -/
instance instDecidablePredIsLightRegular [Semiring F] [DecidableEq F] {t z : ℕ} :
    DecidablePred (IsLightRegular (F := F) (t := t) (z := z)) := fun x ↦
  decidable_of_iff _ (Iff.of_eq (isLightRegular_def x)).symm

/-- Converts any randomized `RegSD` solver over `Fin n × Fin z → F` into a `ResSD` solver. -/
noncomputable def regularToResSolver [CommSemiring F] [DecidableEq F] {n z : ℕ}
    (r : Fin z ↪ F) (alg : PMF (Option (Fin n × Fin z → F))) : PMF (Option (Fin n → F)) :=
  alg.map fun ox ↦
    ox.bind fun x ↦ if IsLightRegular x then some (decodeRegularVec r x) else none

/-- Definitional unfolding of `regularToResSolver`. -/
theorem regularToResSolver_def [CommSemiring F] [DecidableEq F] {n z : ℕ}
    (r : Fin z ↪ F) (alg : PMF (Option (Fin n × Fin z → F))) :
    regularToResSolver r alg =
      alg.map fun ox ↦
        ox.bind fun x ↦ if IsLightRegular x then some (decodeRegularVec r x) else none := by rfl

/-- Exact success-probability preservation (`th:red1`) for arbitrary `PMF` solvers. -/
theorem resReg_liftSolver_successProb [CommSemiring F] [Nontrivial F] [DecidableEq F]
    {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F) (r : Fin z ↪ F) (s : Fin m → F)
    (alg : PMF (Option (Fin n × Fin z → F))) :
    solverSuccessProb (regularToResSolver r alg) (resSDSolutions H s (Set.range r)) =
      solverSuccessProb alg (regSDSolutions (regularH H r) (regularS s)) := by
  classical
  simp only [solverSuccessProb_def, regularToResSolver_def]
  let mα : MeasurableSpace (Option (Fin n → F)) := ⊤
  let mβ : MeasurableSpace (Option (Fin n × Fin z → F)) := ⊤
  let f : Option (Fin n × Fin z → F) → Option (Fin n → F) := fun ox ↦
    ox.bind fun x ↦ if IsLightRegular x then some (decodeRegularVec r x) else none
  have hmeas : Measurable f := fun _ _ ↦ trivial
  have hset : MeasurableSet (some '' resSDSolutions H s (Set.range r)) := trivial
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure, ← PMF.toMeasure_apply_eq_toOuterMeasure,
    PMF.toMeasure_map_apply (p := alg) (hf := hmeas) (hs := hset)]
  have heq : f ⁻¹' (some '' resSDSolutions H s (Set.range r)) =
      some '' regSDSolutions (regularH H r) (regularS s) := by
    ext ox
    cases ox with
    | none => simp [f]
    | some x =>
      simp only [Set.mem_preimage, Set.mem_image, Option.some.injEq, f, Option.bind_some]
      constructor
      · rintro ⟨e, he, hfx⟩
        split_ifs at hfx with hl
        injection hfx with hfx'
        exact ⟨x, (decode_mem_res_iff_of_light hl).mp (hfx' ▸ he), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hy' := mem_regSDSolutions_iff.mp hy
        have hl := isLightRegular_of_regularH_of_hammingNorm_le hy'.2 hy'.1.hammingNorm_eq.le
        refine ⟨decodeRegularVec r y, (decode_mem_res_iff_of_light hl).mpr hy, ?_⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc hl)]
  rw [heq]

/-- Lower bound on `mapSolver` success probability for arbitrary `PMF` solvers (`th:red1`). -/
theorem resReg_mapSolver_le_successProb [CommSemiring F] [Nontrivial F] [DecidableEq F]
    {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F) (r : Fin z ↪ F) (s : Fin m → F)
    (alg : PMF (Option (Fin n × Fin z → F))) :
    solverSuccessProb alg (regSDSolutions (regularH H r) (regularS s)) ≤
      solverSuccessProb (mapSolver alg (decodeRegularVec r))
        (resSDSolutions H s (Set.range r)) := by
  refine solverSuccessProb_le_mapSolver alg fun x hx ↦ ?_
  have hx' := mem_regSDSolutions_iff.mp hx
  have hl := isLightRegular_of_regularH_of_hammingNorm_le hx'.2 hx'.1.hammingNorm_eq.le
  exact (decode_mem_res_iff_of_light hl).mpr hx

end ResRegReduction

section BlockLinearDependence

/-- Within a single block of `z'` distinct scalars `r : Fin z' ↪ F`, a nontrivial dependency
`∑ x_i = 0`, `∑ r_i x_i = 0` exists iff `3 ≤ z'` (`main.tex:546-547`). -/
theorem nonempty_block_linearDep_iff {F : Type*} [Field F] {z' : ℕ} (r : Fin z' ↪ F) :
    Nonempty {x : Fin z' → F // x ≠ 0 ∧ ∑ i, x i = 0 ∧ ∑ i, r i * x i = 0} ↔ 3 ≤ z' := by
  constructor
  · rintro ⟨x, hxne, hsum, hrsum⟩
    by_contra hlt
    have hcases : z' = 0 ∨ z' = 1 ∨ z' = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hxne (Subsingleton.elim x 0)
    · exact hxne (funext fun i ↦ by fin_cases i; simpa using hsum)
    · have h01 : x 0 + x 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
      have hr01 : r 0 * x 0 + r 1 * x 1 = 0 := by simpa [Fin.sum_univ_two] using hrsum
      have hx1 : x 1 = -x 0 := eq_neg_of_add_eq_zero_right h01
      rw [hx1] at hr01
      have hfac : (r 0 - r 1) * x 0 = 0 := by linear_combination hr01
      have hx0 : x 0 = 0 := (mul_eq_zero.mp hfac).resolve_left
        (sub_ne_zero.mpr (r.injective.ne (by decide)))
      exact hxne (funext fun i ↦ by fin_cases i <;> simp [hx1, hx0])
  · intro hz
    let i₀ : Fin z' := ⟨0, by omega⟩
    let i₁ : Fin z' := ⟨1, by omega⟩
    let i₂ : Fin z' := ⟨2, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
    have h02 : i₀ ≠ i₂ := by simp [Fin.ext_iff, i₀, i₂]
    have h12 : i₁ ≠ i₂ := by simp [Fin.ext_iff, i₁, i₂]
    let x : Fin z' → F := fun i ↦
      if i = i₀ then r i₁ - r i₂
      else if i = i₁ then r i₂ - r i₀
      else if i = i₂ then r i₀ - r i₁
      else 0
    refine ⟨⟨x, ?_, ?_, ?_⟩⟩
    · intro hx0
      have hv := congrFun hx0 i₀
      simp only [x, ↓reduceIte, Pi.zero_apply] at hv
      exact r.injective.ne h12 (sub_eq_zero.mp hv)
    · have hsub : ∀ i ∈ (Finset.univ : Finset (Fin z')),
          i ∉ ({i₀, i₁, i₂} : Finset (Fin z')) → x i = 0 := fun i _ hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [x, hi.1, hi.2.1, hi.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁, i₂}) hsub, Finset.sum_insert,
        Finset.sum_insert, Finset.sum_singleton]
      · simp [x, h01.symm, h02.symm, h12.symm]
      · simp [h12]
      · simp [h01, h02]
    · have hsub : ∀ i ∈ (Finset.univ : Finset (Fin z')),
          i ∉ ({i₀, i₁, i₂} : Finset (Fin z')) → r i * x i = 0 := fun i _ hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [x, hi.1, hi.2.1, hi.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁, i₂}) hsub, Finset.sum_insert,
        Finset.sum_insert, Finset.sum_singleton]
      · simp [x, h01.symm, h02.symm, h12.symm]; ring
      · simp [h12]
      · simp [h01, h02]

end BlockLinearDependence

section BiregularPermutations

variable {F : Type*}

/-- A bi-regular permutation (`def:biregular`, `main.tex:551-555`) selects within each length-`z`
block (`2 ≤ z`) a permutation reordering its coordinates into `(e'_i, e''_i, e'''_i)`. -/
@[ext]
structure BiregularPerm (n z : ℕ) where
  /-- Bi-regular permutations require block size at least `2`. -/
  hz : 2 ≤ z
  /-- Within-block coordinate permutation for each block `i : Fin n`. -/
  blockPerm : Fin n → Equiv.Perm (Fin z)

/-- Selected first column position `p₁ i : Fin z` for `e'_i` in block `i`. -/
def BiregularPerm.firstCol {n z : ℕ} (P : BiregularPerm n z) (i : Fin n) : Fin z :=
  P.blockPerm i ⟨0, by have := P.hz; omega⟩

/-- Selected second column position `p₂ i : Fin z` for `e''_i` in block `i`. -/
def BiregularPerm.secondCol {n z : ℕ} (P : BiregularPerm n z) (i : Fin n) : Fin z :=
  P.blockPerm i ⟨1, by have := P.hz; omega⟩

/-- Remaining tail column position `p₃ i t : Fin z` for `e'''_{i,t}` in block `i`. -/
def BiregularPerm.thirdCol {n z : ℕ} (P : BiregularPerm n z) (i : Fin n) (t : Fin (z - 2)) :
    Fin z :=
  P.blockPerm i ⟨t.1 + 2, by have := P.hz; omega⟩

theorem BiregularPerm.firstCol_def {n z : ℕ} (P : BiregularPerm n z) (i : Fin n) :
    P.firstCol i = P.blockPerm i ⟨0, by have := P.hz; omega⟩ := by rfl

theorem BiregularPerm.secondCol_def {n z : ℕ} (P : BiregularPerm n z) (i : Fin n) :
    P.secondCol i = P.blockPerm i ⟨1, by have := P.hz; omega⟩ := by rfl

theorem BiregularPerm.thirdCol_def {n z : ℕ} (P : BiregularPerm n z) (i : Fin n)
    (t : Fin (z - 2)) :
    P.thirdCol i t = P.blockPerm i ⟨t.1 + 2, by have := P.hz; omega⟩ := by rfl

/-- Column equivalence `(Fin n ⊕ Fin n) ⊕ (Fin n × Fin (z - 2)) ≃ Fin n × Fin z` induced by a
bi-regular permutation. -/
def BiregularPerm.toEquiv {n z : ℕ} (P : BiregularPerm n z) :
    (Fin n ⊕ Fin n) ⊕ (Fin n × Fin (z - 2)) ≃ Fin n × Fin z where
  toFun := fun
    | Sum.inl (Sum.inl i) => (i, P.firstCol i)
    | Sum.inl (Sum.inr i) => (i, P.secondCol i)
    | Sum.inr (i, t) => (i, P.thirdCol i t)
  invFun := fun (i, j) ↦
    let k := (P.blockPerm i).symm j
    if _ : k.1 = 0 then Sum.inl (Sum.inl i)
    else if _ : k.1 = 1 then Sum.inl (Sum.inr i)
    else Sum.inr (i, ⟨k.1 - 2, by have := P.hz; omega⟩)
  left_inv u := by
    have := P.hz
    rcases u with (i | i) | ⟨i, t⟩
    · simp [BiregularPerm.firstCol]
    · simp [BiregularPerm.secondCol]
    · simp only [BiregularPerm.thirdCol, Equiv.symm_apply_apply]
      have h0 : ¬(t.1 + 2 = 0) := by omega
      have h1 : ¬(t.1 + 2 = 1) := by omega
      split_ifs <;> simp_all
  right_inv := fun ⟨i, j⟩ ↦ by
    have := P.hz
    dsimp only
    split_ifs with hk0 hk1
    · have hk : (P.blockPerm i).symm j = ⟨0, by omega⟩ := Fin.ext hk0
      simp only [BiregularPerm.firstCol, ← hk, Equiv.apply_symm_apply]
    · have hk : (P.blockPerm i).symm j = ⟨1, by omega⟩ := Fin.ext hk1
      simp only [BiregularPerm.secondCol, ← hk, Equiv.apply_symm_apply]
    · have hk : (⟨((P.blockPerm i).symm j).1 - 2 + 2, by omega⟩ : Fin z) =
          (P.blockPerm i).symm j := Fin.ext (by dsimp; omega)
      simp only [BiregularPerm.thirdCol, hk, Equiv.apply_symm_apply]

@[simp]
theorem BiregularPerm.toEquiv_inl_inl {n z : ℕ} (P : BiregularPerm n z) (i : Fin n) :
    P.toEquiv (Sum.inl (Sum.inl i)) = (i, P.firstCol i) := by rfl

@[simp]
theorem BiregularPerm.toEquiv_inl_inr {n z : ℕ} (P : BiregularPerm n z) (i : Fin n) :
    P.toEquiv (Sum.inl (Sum.inr i)) = (i, P.secondCol i) := by rfl

@[simp]
theorem BiregularPerm.toEquiv_inr {n z : ℕ} (P : BiregularPerm n z) (i : Fin n)
    (t : Fin (z - 2)) :
    P.toEquiv (Sum.inr (i, t)) = (i, P.thirdCol i t) := by rfl

/-- Within each block, `firstCol i` and `secondCol i` are distinct. -/
theorem BiregularPerm.firstCol_ne_secondCol {n z : ℕ} (P : BiregularPerm n z) (i : Fin n) :
    P.firstCol i ≠ P.secondCol i :=
  (P.blockPerm i).injective.ne (by simp [Fin.ext_iff])

/-- Equivalence between `BiregularPerm n z` and `Fin n → Equiv.Perm (Fin z)` when `2 ≤ z`. -/
def BiregularPerm.equivBlockPerm {n z : ℕ} (hz : 2 ≤ z) :
    BiregularPerm n z ≃ (Fin n → Equiv.Perm (Fin z)) where
  toFun P := P.blockPerm
  invFun π := ⟨hz, π⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance on `BiregularPerm n z`. -/
noncomputable instance instFintypeBiregularPerm (n z : ℕ) : Fintype (BiregularPerm n z) :=
  if h : 2 ≤ z then
    Fintype.ofEquiv (Fin n → Equiv.Perm (Fin z)) (BiregularPerm.equivBlockPerm h).symm
  else
    @Fintype.ofIsEmpty (BiregularPerm n z) ⟨fun P ↦ h P.hz⟩

/-- Cardinality of `BiregularPerm n z` for `2 ≤ z`: `(z!)^n`. -/
theorem card_biregularPerm {n z : ℕ} (hz : 2 ≤ z) :
    Fintype.card (BiregularPerm n z) = (Nat.factorial z) ^ n := by
  rw [Fintype.card_congr (BiregularPerm.equivBlockPerm hz), Fintype.card_fun,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- Permuted matrix `H̃ P` with columns partitioned as `(e', e'', e''')`. -/
def regularHPermuted [Semiring F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F) (r : Fin z → F)
    (P : BiregularPerm n z) :
    Matrix (Fin (n + m)) ((Fin n ⊕ Fin n) ⊕ (Fin n × Fin (z - 2))) F :=
  (regularH H r).submatrix id P.toEquiv

/-- Definitional unfolding of `regularHPermuted`. -/
theorem regularHPermuted_def [Semiring F] {m n z : ℕ} (H : Matrix (Fin m) (Fin n) F)
    (r : Fin z → F) (P : BiregularPerm n z) :
    regularHPermuted H r P = (regularH H r).submatrix id P.toEquiv := by rfl

/-- Embedding of the first `2n - k` columns `(e'_1,...,e'_n, e''_1,...,e''_{n-k})`. -/
def leftColEmbed (n k z : ℕ) :
    Fin n ⊕ Fin (n - k) → (Fin n ⊕ Fin n) ⊕ (Fin n × Fin (z - 2)) :=
  Sum.elim (fun i ↦ Sum.inl (Sum.inl i))
    (fun j ↦ Sum.inl (Sum.inr (Fin.castLE (Nat.sub_le n k) j)))

/-- Definitional unfolding of `leftColEmbed`. -/
theorem leftColEmbed_def (n k z : ℕ) :
    leftColEmbed n k z =
      Sum.elim (fun i ↦ Sum.inl (Sum.inl i))
        (fun j ↦ Sum.inl (Sum.inr (Fin.castLE (Nat.sub_le n k) j))) := by rfl

/-- Left `(2n - k) × (2n - k)` square block `H̃₁` of `H̃ P`. -/
def regularHLeftSubmatrix [Semiring F] {n k z : ℕ} (H : Matrix (Fin (n - k)) (Fin n) F)
    (r : Fin z → F) (P : BiregularPerm n z) :
    Matrix (Fin n ⊕ Fin (n - k)) (Fin n ⊕ Fin (n - k)) F :=
  (regularHPermuted H r P).submatrix finSumFinEquiv (leftColEmbed n k z)

/-- Definitional unfolding of `regularHLeftSubmatrix`. -/
theorem regularHLeftSubmatrix_def [Semiring F] {n k z : ℕ}
    (H : Matrix (Fin (n - k)) (Fin n) F) (r : Fin z → F) (P : BiregularPerm n z) :
    regularHLeftSubmatrix H r P =
      (regularHPermuted H r P).submatrix finSumFinEquiv (leftColEmbed n k z) := by rfl

/-- Exact determinant formula for `regularHLeftSubmatrix` (`main.tex:558-560` repair). -/
theorem det_regularHLeftSubmatrix [CommRing F] {n k z : ℕ}
    (H : Matrix (Fin (n - k)) (Fin n) F) (r : Fin z → F) (P : BiregularPerm n z) :
    (regularHLeftSubmatrix H r P).det =
      (∏ j : Fin (n - k),
        (r (P.secondCol (Fin.castLE (Nat.sub_le n k) j)) -
          r (P.firstCol (Fin.castLE (Nat.sub_le n k) j)))) *
      (H.submatrix id (Fin.castLE (Nat.sub_le n k))).det := by
  let ι : Fin (n - k) → Fin n := Fin.castLE (Nat.sub_le n k)
  let B : Matrix (Fin n) (Fin (n - k)) F := Matrix.of fun i j ↦ if i = ι j then 1 else 0
  let C : Matrix (Fin (n - k)) (Fin n) F := Matrix.of fun row i' ↦ r (P.firstCol i') * H row i'
  let D : Matrix (Fin (n - k)) (Fin (n - k)) F :=
    Matrix.of fun row j ↦ r (P.secondCol (ι j)) * H row (ι j)
  have hblocks : regularHLeftSubmatrix H r P = Matrix.fromBlocks 1 B C D := by
    ext row col
    rcases row with i | row <;> rcases col with i' | j
    · simp [regularHLeftSubmatrix_def, regularHPermuted_def, leftColEmbed_def, Matrix.one_apply]
    · simp [regularHLeftSubmatrix_def, regularHPermuted_def, leftColEmbed_def, B, ι]
    · simp [regularHLeftSubmatrix_def, regularHPermuted_def, leftColEmbed_def, C]
    · simp [regularHLeftSubmatrix_def, regularHPermuted_def, leftColEmbed_def, D, ι]
  have hschur : D - C * B =
      H.submatrix id ι *
        Matrix.diagonal fun j : Fin (n - k) ↦ r (P.secondCol (ι j)) - r (P.firstCol (ι j)) := by
    ext row j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, D, C, B,
      Matrix.of_apply]
    have hsum : (∑ i' : Fin n, r (P.firstCol i') * H row i' * if i' = ι j then (1 : F) else 0) =
        r (P.firstCol (ι j)) * H row (ι j) := by
      rw [Finset.sum_eq_single (ι j)]
      · simp
      · intro i' _ hi'; simp [hi']
      · intro hmem; exact False.elim (hmem (mem_univ (ι j)))
    rw [hsum]; ring
  rw [hblocks, Matrix.det_fromBlocks_one₁₁, hschur, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

/-- Invertibility of `regularHLeftSubmatrix` reduces precisely to invertibility of the first
`n - k` columns of `H` when `r : Fin z ↪ F` has distinct elements. -/
theorem isUnit_det_regularHLeftSubmatrix_iff [Field F] {n k z : ℕ}
    (H : Matrix (Fin (n - k)) (Fin n) F) (r : Fin z ↪ F) (P : BiregularPerm n z) :
    IsUnit (regularHLeftSubmatrix H r P).det ↔
      IsUnit (H.submatrix id (Fin.castLE (Nat.sub_le n k))).det := by
  rw [det_regularHLeftSubmatrix]
  have hprod :
      (∏ j : Fin (n - k),
        (r (P.secondCol (Fin.castLE (Nat.sub_le n k) j)) -
          r (P.firstCol (Fin.castLE (Nat.sub_le n k) j)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      sub_ne_zero.mpr (r.injective.ne (P.firstCol_ne_secondCol _).symm)
  simp [isUnit_iff_ne_zero, hprod]

private theorem submatrix_mul_equiv {β γ : Type*} [Fintype β] [Semiring F]
    (Q : Matrix β β F) (M : Matrix β γ F) {σ₁ σ₂ : Type*} [Fintype σ₁]
    (e : σ₁ ≃ β) (c : σ₂ → γ) :
    (Q * M).submatrix e c = Q.submatrix e e * M.submatrix e c := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e fun k ↦ Q (e i) k * M k (c j)).symm

/-- Positive systematic-form theorem: when the first `n - k` columns of `H` are invertible,
left-multiplying `H̃ P` by the reindexed inverse `Q` puts its leading `2n - k` columns into
systematic form `1`. -/
theorem systematicForm_of_isUnit_leftSubmatrix [Field F] {n k z : ℕ}
    (H : Matrix (Fin (n - k)) (Fin n) F) (r : Fin z ↪ F) (P : BiregularPerm n z)
    (hH : IsUnit (H.submatrix id (Fin.castLE (Nat.sub_le n k))).det) :
    let Q := ((regularHLeftSubmatrix H r P)⁻¹).reindex finSumFinEquiv finSumFinEquiv
    IsUnit Q ∧
      (Q * regularHPermuted H r P).submatrix finSumFinEquiv (leftColEmbed n k z) = 1 := by
  have hdet := (isUnit_det_regularHLeftSubmatrix_iff H r P).mpr hH
  have hunit_base : IsUnit (regularHLeftSubmatrix H r P)⁻¹ :=
    isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
  have hunit_re : IsUnit (((regularHLeftSubmatrix H r P)⁻¹).reindex
      finSumFinEquiv finSumFinEquiv) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit_base
  refine ⟨hunit_re, ?_⟩
  rw [submatrix_mul_equiv]
  have hqsub : (((regularHLeftSubmatrix H r P)⁻¹).reindex
      finSumFinEquiv finSumFinEquiv).submatrix finSumFinEquiv finSumFinEquiv =
      (regularHLeftSubmatrix H r P)⁻¹ := by
    ext i j; simp
  rw [hqsub, ← regularHLeftSubmatrix_def, Matrix.nonsing_inv_mul _ hdet]

/-- Whenever `H : Matrix (Fin m) (Fin n) F` has linearly independent rows and `2 ≤ z`
(`r : Fin z ↪ F`), `regularH H r` has linearly independent rows (`dim C^⊥(H̃) = n + m`). -/
theorem linearIndependent_row_regularH [Field F] {m n z : ℕ}
    {H : Matrix (Fin m) (Fin n) F} (hH : LinearIndependent F H.row)
    {r : Fin z ↪ F} (hz : 2 ≤ z) :
    LinearIndependent F (regularH H r).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let j₀ : Fin z := ⟨0, by omega⟩
  let j₁ : Fin z := ⟨1, by omega⟩
  have hr_ne : r j₀ - r j₁ ≠ 0 :=
    sub_ne_zero.mpr (r.injective.ne (by simp [Fin.ext_iff, j₀, j₁]))
  have hcol : ∀ (i : Fin n) (j : Fin z),
      g (Fin.castAdd m i) + r j * (∑ row : Fin m, g (Fin.natAdd n row) * H row i) = 0 := by
    intro i j
    have hval := congrFun hg (i, j)
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
      Pi.zero_apply] at hval
    rw [← finSumFinEquiv.sum_comp] at hval
    simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      regularH_apply_castAdd, regularH_apply_natAdd, blockSumMatrix_apply, expandMatrix_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
    have hpull : ∑ x : Fin m, g (Fin.natAdd n x) * (r j * H x i) =
        r j * ∑ x : Fin m, g (Fin.natAdd n x) * H x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull] at hval
    exact hval
  have hg₂H : ∀ i : Fin n, ∑ row : Fin m, g (Fin.natAdd n row) * H row i = 0 := by
    intro i
    have h0 := hcol i j₀
    have h1 := hcol i j₁
    have hdiff : (r j₀ - r j₁) * (∑ row : Fin m, g (Fin.natAdd n row) * H row i) = 0 := by
      linear_combination h0 - h1
    exact (mul_eq_zero.mp hdiff).resolve_left hr_ne
  have hg₁ : ∀ i : Fin n, g (Fin.castAdd m i) = 0 := fun i ↦ by
    have h0 := hcol i j₀
    rw [hg₂H i, mul_zero, add_zero] at h0
    exact h0
  have hg₂ : ∀ row : Fin m, g (Fin.natAdd n row) = 0 := by
    refine Fintype.linearIndependent_iff.mp hH (fun row ↦ g (Fin.natAdd n row)) ?_
    ext i
    simpa [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul] using hg₂H i
  intro k
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
  rcases u with i | row
  · simpa using hg₁ i
  · simpa using hg₂ row

/-- Local primality witness for `7` used in the `ZMod 7` counterexample. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Explicit counterexample matrix `H` over `ZMod 7` (`n = 3, k = 1, m = 2`) with full row rank
and all columns nonzero whose first two columns are linearly dependent. -/
def erratum1_H : Matrix (Fin (3 - 1)) (Fin 3) (ZMod 7) :=
  Matrix.of ![![1, 1, 0], ![0, 0, 1]]

/-- Primitive `3`-rd root of unity subgroup elements `E = {1, 2, 4} ⊆ ZMod 7` (`z = 3`) for
Erratum #1. -/
def erratum1_r : Fin 3 ↪ ZMod 7 where
  toFun := ![1, 2, 4]
  inj' i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide

/-- `2 : ZMod 7` is a primitive `3`-rd root of unity, and `Set.range erratum1_r` equals
`(rootPowers (2 : ZMod 7) 3 : Set (ZMod 7))`. -/
theorem erratum1_isPrimitiveRoot_and_range :
    IsPrimitiveRoot (2 : ZMod 7) 3 ∧
      Set.range erratum1_r = (rootPowers (2 : ZMod 7) 3 : Set (ZMod 7)) := by
  refine ⟨?_, ?_⟩
  · refine (IsPrimitiveRoot.iff_def (2 : ZMod 7) 3).mpr ⟨by decide, fun l hl ↦ ?_⟩
    by_contra hndvd
    have hmod : (2 : ZMod 7) ^ (l % 3) = 1 := by
      have hdiv := Nat.div_add_mod l 3
      have h1 : (2 : ZMod 7) ^ l = ((2 : ZMod 7) ^ 3) ^ (l / 3) * (2 : ZMod 7) ^ (l % 3) := by
        rw [← pow_mul, ← pow_add, hdiv]
      rw [hl, show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow, one_mul] at h1
      exact h1.symm
    have hrem : l % 3 = 1 ∨ l % 3 = 2 := by
      have hlt : l % 3 < 3 := Nat.mod_lt l (by omega)
      have h0 : l % 3 ≠ 0 := fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
      omega
    rcases hrem with h | h <;> rw [h] at hmod <;> revert hmod <;> decide
  · ext x
    rw [Set.mem_range, Finset.mem_coe, mem_rootPowers_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact ⟨0, by omega, by decide⟩
      · exact ⟨1, by omega, by decide⟩
      · exact ⟨2, by omega, by decide⟩
    · rintro ⟨i, hi, rfl⟩
      have hic : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hic with rfl | rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩

/-- `erratum1_H` has full row rank (`LinearIndependent` rows over `ZMod 7`). -/
theorem erratum1_H_linearIndependent_row : LinearIndependent (ZMod 7) erratum1_H.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  · simpa [erratum1_H, Fin.sum_univ_two] using congrFun hg 0
  · simpa [erratum1_H, Fin.sum_univ_two] using congrFun hg 2

/-- Every column of `erratum1_H` is nonzero. -/
theorem erratum1_H_col_ne_zero : ∀ j : Fin 3, erratum1_H.col j ≠ 0 := fun j h ↦ by
  fin_cases j
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 1) (by decide)

/-- With syndrome `s = ![2, 1]`, the `ResSD` instance `(erratum1_H, ![2, 1])` over
`Set.range erratum1_r = {1, 2, 4}` admits the unique solution `![1, 1, 1]`. -/
theorem erratum1_unique_solution :
    resSDSolutions erratum1_H ![2, 1] (Set.range erratum1_r) = {![1, 1, 1]} := by
  ext e
  rw [mem_resSDSolutions_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨he, hmul⟩
    obtain ⟨j₀, hj₀⟩ := he 0
    obtain ⟨j₁, hj₁⟩ := he 1
    obtain ⟨j₂, hj₂⟩ := he 2
    have h0 := congrFun hmul 0
    have h1 := congrFun hmul 1
    simp only [erratum1_H, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← hj₀, ← hj₁, ← hj₂] at h0 h1
    fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j₂
    all_goals
      try (exfalso; revert h0 h1; decide)
    ext k
    fin_cases k
    · exact hj₀.symm
    · exact hj₁.symm
    · exact hj₂.symm
  · rintro rfl
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> exact ⟨0, by decide⟩
    · ext row; fin_cases row <;> decide

/-- Concrete bi-regular permutation for `n = 3, z = 3`. -/
def erratum1_P₀ : BiregularPerm 3 3 := ⟨by omega, fun _ ↦ Equiv.refl (Fin 3)⟩

/-- For EVERY bi-regular permutation `P : BiregularPerm 3 3`, the leading `5 × 5` block of
`regularHPermuted erratum1_H erratum1_r P` is singular (`det = 0`). -/
theorem erratum1_det_eq_zero (P : BiregularPerm 3 3) :
    (regularHLeftSubmatrix erratum1_H erratum1_r P).det = 0 := by
  rw [det_regularHLeftSubmatrix]
  have hsub : (erratum1_H.submatrix id (Fin.castLE (Nat.sub_le 3 1))).det = 0 := by
    rw [Matrix.det_fin_two]; decide
  rw [hsub, mul_zero]

/-- Disproof of the unguarded statement in `main.tex:558-560`: even when `p = 7` is an odd prime,
`E = {1, 2, 4}` is a primitive-root subgroup of size `3`, `H` has full row rank and all columns
nonzero, and `(H, s)` has a unique `ResSD` solution, no row matrix `Q` puts the leading
`(2n - k) × (2n - k)` block of `H̃ P` into systematic form `1`. -/
theorem erratum1_counterexample (P : BiregularPerm 3 3)
    (Q : Matrix (Fin (3 + 2)) (Fin (3 + 2)) (ZMod 7)) :
    (Q * regularHPermuted erratum1_H erratum1_r P).submatrix finSumFinEquiv (leftColEmbed 3 1 3) ≠
      1 := by
  intro hsys
  rw [submatrix_mul_equiv, ← regularHLeftSubmatrix_def] at hsys
  have hdet := congrArg Matrix.det hsys
  rw [Matrix.det_mul, erratum1_det_eq_zero P, mul_zero, Matrix.det_one] at hdet
  exact zero_ne_one hdet

end BiregularPermutations

end Papers.arxiv_2604_09292
