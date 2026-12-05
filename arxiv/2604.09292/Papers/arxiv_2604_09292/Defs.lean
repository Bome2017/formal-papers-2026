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

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Algebra.BigOperators.Fin

/-!
# Core Definitions for Cross-Paradigm Models of Restricted Syndrome Decoding

Core mathematical definitions and APIs for restricted syndrome decoding (`ResSD`), regular and
light-regular vectors (`RegSD`), Euclidean code lattices and lattice problems (`SVP`, `List-SVP`,
`CVP`, `List-CVP`), integer lifting/projection over `ZMod p`, and randomized solver success-rate
preservation.

## Main declarations
- `resSDSolutions`, `resSDSolutionFinset`, `regSDSolutions`, `IsRegular`, `IsLightRegular`,
  `lightRegularSet`
- `rowLattice`, `latticeVolume`, `svpSolutions`, `listSVPSolutions`, `cvpClosestDist`,
  `cvpSolutions`, `listCVPSolutions`
- `liftZMod`, `liftZModReal`, `projZMod`
- `solverSuccessProb`, `mapSolver`

## Source correspondence
Formalizes Section 2 (`sec:prelim`) and Section 4 (`main.tex:681`) definitions from
`main.tex` (`arXiv:2604.09292v1`).

## Formalization Notes
None in core definitions; Sections 3–4 errata are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_09292

open Matrix Finset TauCeti

section RestrictedSD

variable {F : Type*} [Semiring F] {m n : ℕ}

/-- The set of restricted syndrome decoding (`ResSD`) solutions for parity-check matrix `H`,
syndrome `s`, and coordinate restriction set `E`. -/
def resSDSolutions (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (E : Set F) :
    Set (Fin n → F) :=
  {e | (∀ i, e i ∈ E) ∧ H *ᵥ e = s}

/-- Definitional unfolding of `resSDSolutions`. -/
theorem resSDSolutions_def (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (E : Set F) :
    resSDSolutions H s E = {e | (∀ i, e i ∈ E) ∧ H *ᵥ e = s} := by rfl

/-- Membership characterization of `resSDSolutions`. -/
@[simp]
theorem mem_resSDSolutions_iff {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F} {E : Set F}
    {e : Fin n → F} :
    e ∈ resSDSolutions H s E ↔ (∀ i, e i ∈ E) ∧ H *ᵥ e = s := by rfl

/-- Zero-syndrome restricted decoding solutions coincide with restricted vectors in the code
checked by `H`. -/
theorem mem_resSDSolutions_zero_iff {K : Type*} [Field K] {H : Matrix (Fin m) (Fin n) K}
    {E : Set K} {e : Fin n → K} :
    e ∈ resSDSolutions H 0 E ↔ (∀ i, e i ∈ E) ∧ e ∈ H.checkedBy := by
  simp [TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp (Matrix.isParityCheckMatrix_checkedBy H)]

/-- Finite set of `ResSD` solutions over a finite restriction `E : Finset F`. -/
noncomputable def resSDSolutionFinset [DecidableEq F]
    (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (E : Finset F) : Finset (Fin n → F) :=
  (Fintype.piFinset fun _ : Fin n ↦ E).filter fun e ↦ H *ᵥ e = s

/-- Definitional unfolding of `resSDSolutionFinset`. -/
theorem resSDSolutionFinset_def [DecidableEq F]
    (H : Matrix (Fin m) (Fin n) F) (s : Fin m → F) (E : Finset F) :
    resSDSolutionFinset H s E =
      (Fintype.piFinset fun _ : Fin n ↦ E).filter fun e ↦ H *ᵥ e = s := by rfl

/-- Membership characterization of `resSDSolutionFinset`. -/
@[simp]
theorem mem_resSDSolutionFinset_iff [DecidableEq F]
    {H : Matrix (Fin m) (Fin n) F} {s : Fin m → F} {E : Finset F} {e : Fin n → F} :
    e ∈ resSDSolutionFinset H s E ↔ e ∈ resSDSolutions H s (E : Set F) := by
  simp [resSDSolutionFinset_def, resSDSolutions_def, Fintype.mem_piFinset]

end RestrictedSD

section RegularSD

/-- Extracts the `i`-th length-`z` block of a block-indexed vector `e : Fin t × Fin z → F`. -/
def blockVec {F : Type*} {t z : ℕ} (e : Fin t × Fin z → F) (i : Fin t) : Fin z → F :=
  fun j ↦ e (i, j)

/-- Definitional unfolding of `blockVec`. -/
theorem blockVec_def {F : Type*} {t z : ℕ} (e : Fin t × Fin z → F) (i : Fin t) :
    blockVec e i = fun j ↦ e (i, j) := by rfl

/-- Coordinate evaluation of `blockVec`. -/
@[simp]
theorem blockVec_apply {F : Type*} {t z : ℕ} (e : Fin t × Fin z → F) (i : Fin t) (j : Fin z) :
    blockVec e i j = e (i, j) := by rfl

variable {F : Type*} [Semiring F] [DecidableEq F] {m t z : ℕ}

/-- A block-indexed vector is regular when each of its `t` length-`z` blocks has Hamming
weight `1`. -/
def IsRegular (e : Fin t × Fin z → F) : Prop :=
  ∀ i : Fin t, hammingNorm (blockVec e i) = 1

/-- Definitional unfolding of `IsRegular`. -/
theorem isRegular_def (e : Fin t × Fin z → F) :
    IsRegular e = ∀ i : Fin t, hammingNorm (blockVec e i) = 1 := by rfl

/-- Characterization of `IsRegular`. -/
@[simp]
theorem isRegular_iff {e : Fin t × Fin z → F} :
    IsRegular e ↔ ∀ i : Fin t, hammingNorm (blockVec e i) = 1 := by rfl

/-- Total Hamming weight decomposes as the sum of block Hamming weights. -/
theorem hammingNorm_prod_eq_sum (e : Fin t × Fin z → F) :
    hammingNorm e = ∑ i : Fin t, hammingNorm (blockVec e i) := by
  simp only [hammingNorm, blockVec_def, Finset.card_filter]
  exact Fintype.sum_prod_type fun x : Fin t × Fin z ↦ if e x ≠ 0 then 1 else 0

/-- Every regular vector of `t` blocks has total Hamming weight `t`. -/
theorem IsRegular.hammingNorm_eq {e : Fin t × Fin z → F} (he : IsRegular e) :
    hammingNorm e = t := by
  rw [hammingNorm_prod_eq_sum]
  simp [isRegular_iff.mp he]

/-- The set of regular syndrome decoding (`RegSD`) solutions for `H` and `s`. -/
def regSDSolutions (H : Matrix (Fin m) (Fin t × Fin z) F) (s : Fin m → F) :
    Set (Fin t × Fin z → F) :=
  {e | IsRegular e ∧ H *ᵥ e = s}

/-- Definitional unfolding of `regSDSolutions`. -/
theorem regSDSolutions_def (H : Matrix (Fin m) (Fin t × Fin z) F) (s : Fin m → F) :
    regSDSolutions H s = {e | IsRegular e ∧ H *ᵥ e = s} := by rfl

/-- Membership characterization of `regSDSolutions`. -/
@[simp]
theorem mem_regSDSolutions_iff {H : Matrix (Fin m) (Fin t × Fin z) F} {s : Fin m → F}
    {e : Fin t × Fin z → F} :
    e ∈ regSDSolutions H s ↔ IsRegular e ∧ H *ᵥ e = s := by rfl

/-- A vector is light-regular if it is regular and all its nonzero entries equal `1`. -/
def IsLightRegular (e : Fin t × Fin z → F) : Prop :=
  IsRegular e ∧ ∀ i j, e (i, j) = 0 ∨ e (i, j) = 1

/-- Definitional unfolding of `IsLightRegular`. -/
theorem isLightRegular_def (e : Fin t × Fin z → F) :
    IsLightRegular e = (IsRegular e ∧ ∀ i j, e (i, j) = 0 ∨ e (i, j) = 1) := by rfl

/-- Characterization of `IsLightRegular`. -/
@[simp]
theorem isLightRegular_iff {e : Fin t × Fin z → F} :
    IsLightRegular e ↔ IsRegular e ∧ ∀ i j, e (i, j) = 0 ∨ e (i, j) = 1 := by rfl

/-- A light-regular vector is regular. -/
theorem IsLightRegular.isRegular {e : Fin t × Fin z → F} (he : IsLightRegular e) :
    IsRegular e := (isLightRegular_iff.mp he).1

/-- A light-regular vector has Hamming weight `t`. -/
theorem IsLightRegular.hammingNorm_eq {e : Fin t × Fin z → F} (he : IsLightRegular e) :
    hammingNorm e = t := he.isRegular.hammingNorm_eq

/-- A vector is light-regular if and only if each block is a single coordinate `1` (`Pi.single`). -/
theorem isLightRegular_iff_exists_single [Nontrivial F] {e : Fin t × Fin z → F} :
    IsLightRegular e ↔ ∀ i : Fin t, ∃ j : Fin z, blockVec e i = Pi.single j 1 := by
  rw [isLightRegular_iff, isRegular_iff]
  constructor
  · rintro ⟨hreg, h01⟩ i
    have hcard : (Finset.univ.filter fun j : Fin z ↦ e (i, j) ≠ 0).card = 1 := hreg i
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    refine ⟨j, funext fun k ↦ ?_⟩
    by_cases hkj : k = j
    · subst hkj
      have hmem : k ∈ Finset.univ.filter fun j' : Fin z ↦ e (i, j') ≠ 0 := by
        rw [hj]; exact Finset.mem_singleton_self k
      have hne : e (i, k) ≠ 0 := (Finset.mem_filter.mp hmem).2
      have h1 : e (i, k) = 1 := (h01 i k).resolve_left hne
      simp [h1]
    · have hnot : k ∉ Finset.univ.filter fun j' : Fin z ↦ e (i, j') ≠ 0 := by
        rw [hj, Finset.mem_singleton]; exact hkj
      have hzero : e (i, k) = 0 :=
        not_not.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨mem_univ k, h⟩)
      simp [hkj, hzero]
  · intro hex
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · obtain ⟨j, hj⟩ := hex i
      rw [hj, hammingNorm]
      have hfilt :
          (Finset.univ.filter fun k : Fin z ↦ (Pi.single j (1 : F) : Fin z → F) k ≠ 0) =
            {j} := by
        ext k
        simp [Pi.single_apply, eq_comm]
      rw [hfilt, Finset.card_singleton]
    · obtain ⟨j₀, hj₀⟩ := hex i
      have hval := congrFun hj₀ j
      rw [blockVec_apply, Pi.single_apply] at hval
      by_cases hjj : j = j₀
      · right; simpa [hjj] using hval
      · left; simpa [hjj] using hval

end RegularSD

section LightRegularSet

/-- The set `L_t^{zt}` of light-regular vectors of `t` blocks of length `z`. -/
def lightRegularSet (F : Type*) [Semiring F] [DecidableEq F] (t z : ℕ) :
    Set (Fin t × Fin z → F) :=
  {e | IsLightRegular e}

/-- Definitional unfolding of `lightRegularSet`. -/
theorem lightRegularSet_def (F : Type*) [Semiring F] [DecidableEq F] (t z : ℕ) :
    lightRegularSet F t z = {e | IsLightRegular e} := by rfl

/-- Membership characterization of `lightRegularSet`. -/
@[simp]
theorem mem_lightRegularSet_iff {F : Type*} [Semiring F] [DecidableEq F] {t z : ℕ}
    {e : Fin t × Fin z → F} :
    e ∈ lightRegularSet F t z ↔ IsLightRegular e := by rfl

end LightRegularSet

section LatticeProblems

/-- The lattice `ℒ(A) = { x A | x ∈ ℤ^k } ⊆ ℝ^n` generated by the rows of `A`. -/
def rowLattice {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range fun i : Fin k ↦ WithLp.toLp 2 (A.row i))

/-- Definitional unfolding of `rowLattice`. -/
theorem rowLattice_def {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    rowLattice A = Submodule.span ℤ (Set.range fun i : Fin k ↦ WithLp.toLp 2 (A.row i)) := by rfl

/-- Membership in `rowLattice A` as an integer linear combination of the rows of `A`. -/
theorem mem_rowLattice_iff {k n : ℕ} {A : Matrix (Fin k) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ rowLattice A ↔
      ∃ x : Fin k → ℤ, WithLp.toLp 2 (fun j ↦ ((fun i ↦ (x i : ℝ)) ᵥ* A) j) = v := by
  rw [rowLattice_def, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext j
    simp [Matrix.vecMul, dotProduct, zsmul_eq_mul]
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    ext j
    simp [Matrix.vecMul, dotProduct, zsmul_eq_mul]

/-- The volume `√|det (A * Aᵀ)|` of the lattice generated by the rows of `A`. -/
noncomputable def latticeVolume {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) : ℝ :=
  Real.sqrt |(A * Aᵀ).det|

/-- Definitional unfolding of `latticeVolume`. -/
theorem latticeVolume_def {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    latticeVolume A = Real.sqrt |(A * Aᵀ).det| := by rfl

/-- `latticeVolume` is always nonnegative. -/
theorem latticeVolume_nonneg {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    0 ≤ latticeVolume A :=
  Real.sqrt_nonneg _

/-- Shortest nonzero Euclidean norm `λ₁(L)` of a Euclidean lattice `L`. -/
noncomputable def shortestLatticeVectorNorm {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ L, u ≠ 0 ∧ r = ‖u‖}

/-- Definitional unfolding of `shortestLatticeVectorNorm`. -/
theorem shortestLatticeVectorNorm_def {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    shortestLatticeVectorNorm L = sInf {r : ℝ | ∃ u ∈ L, u ≠ 0 ∧ r = ‖u‖} := by rfl

/-- Shortest Vector Problem (`SVP`) solution set: nonzero lattice vectors achieving minimum norm. -/
noncomputable def svpSolutions {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {u ∈ L | u ≠ 0 ∧ ∀ v ∈ L, v ≠ 0 → ‖u‖ ≤ ‖v‖}

/-- Definitional unfolding of `svpSolutions`. -/
theorem svpSolutions_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    svpSolutions L = {u ∈ L | u ≠ 0 ∧ ∀ v ∈ L, v ≠ 0 → ‖u‖ ≤ ‖v‖} := by rfl

/-- Membership characterization of `svpSolutions`. -/
@[simp]
theorem mem_svpSolutions_iff {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ svpSolutions L ↔ u ∈ L ∧ u ≠ 0 ∧ ∀ v ∈ L, v ≠ 0 → ‖u‖ ≤ ‖v‖ := by rfl

/-- List Shortest Vector Problem (`List-SVP`) solution set `L ∩ B_{n,R}`. -/
noncomputable def listSVPSolutions {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (L : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R

/-- Definitional unfolding of `listSVPSolutions`. -/
theorem listSVPSolutions_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (R : ℝ) :
    listSVPSolutions L R = (L : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R := by rfl

/-- Membership characterization of `listSVPSolutions`. -/
@[simp]
theorem mem_listSVPSolutions_iff {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {R : ℝ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ listSVPSolutions L R ↔ u ∈ L ∧ ‖u‖ ≤ R := by
  simp [listSVPSolutions_def, Metric.mem_closedBall, dist_zero_right]

/-- Closest distance from target `y` to lattice `L`. -/
noncomputable def cvpClosestDist {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun u ↦ ‖y - u‖) '' (L : Set (EuclideanSpace ℝ (Fin n))))

/-- Definitional unfolding of `cvpClosestDist`. -/
theorem cvpClosestDist_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    cvpClosestDist L y =
      sInf ((fun u ↦ ‖y - u‖) '' (L : Set (EuclideanSpace ℝ (Fin n)))) := by rfl

/-- Closest Vector Problem (`CVP`) solution set: lattice vectors minimizing `‖y - u‖`. -/
noncomputable def cvpSolutions {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u ∈ L | ∀ v ∈ L, ‖y - u‖ ≤ ‖y - v‖}

/-- Definitional unfolding of `cvpSolutions`. -/
theorem cvpSolutions_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    cvpSolutions L y = {u ∈ L | ∀ v ∈ L, ‖y - u‖ ≤ ‖y - v‖} := by rfl

/-- Membership characterization of `cvpSolutions`. -/
@[simp]
theorem mem_cvpSolutions_iff {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {y u : EuclideanSpace ℝ (Fin n)} :
    u ∈ cvpSolutions L y ↔ u ∈ L ∧ ∀ v ∈ L, ‖y - u‖ ≤ ‖y - v‖ := by rfl

/-- Characterization of `cvpSolutions` via `cvpClosestDist`. -/
theorem mem_cvpSolutions_iff_norm_eq_cvpClosestDist {n : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {y u : EuclideanSpace ℝ (Fin n)} :
    u ∈ cvpSolutions L y ↔ u ∈ L ∧ ‖y - u‖ = cvpClosestDist L y := by
  have hbdd : BddBelow ((fun w ↦ ‖y - w‖) '' (L : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact norm_nonneg _
  rw [mem_cvpSolutions_iff, cvpClosestDist_def]
  constructor
  · rintro ⟨hu, hmin⟩
    refine ⟨hu, le_antisymm ?_ (csInf_le hbdd ⟨u, hu, rfl⟩)⟩
    apply le_csInf
    · exact ⟨‖y - u‖, u, hu, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact hmin v hv
  · rintro ⟨hu, heq⟩
    refine ⟨hu, fun v hv ↦ ?_⟩
    rw [heq]
    exact csInf_le hbdd ⟨v, hv, rfl⟩

/-- List Closest Vector Problem (`List-CVP`) solution set `L ∩ closedBall y R`. -/
noncomputable def listCVPSolutions {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (L : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall y R

/-- Definitional unfolding of `listCVPSolutions`. -/
theorem listCVPSolutions_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    listCVPSolutions L y R =
      (L : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall y R := by rfl

/-- Membership characterization of `listCVPSolutions`. -/
@[simp]
theorem mem_listCVPSolutions_iff {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} {R : ℝ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ listCVPSolutions L y R ↔ u ∈ L ∧ ‖y - u‖ ≤ R := by
  simp [listCVPSolutions_def, Metric.mem_closedBall, dist_eq_norm_sub']

end LatticeProblems

section ZModLifting

/-- Canonical integer lift `ℤ(x) ∈ {0, ..., p - 1}^n` of a vector over `ZMod p`. -/
def liftZMod {p : ℕ} {ι : Type*} (x : ι → ZMod p) : ι → ℤ :=
  fun i ↦ ((x i).val : ℤ)

/-- Definitional unfolding of `liftZMod`. -/
theorem liftZMod_def {p : ℕ} {ι : Type*} (x : ι → ZMod p) :
    liftZMod x = fun i ↦ ((x i).val : ℤ) := by rfl

/-- Coordinate evaluation of `liftZMod`. -/
@[simp]
theorem liftZMod_apply {p : ℕ} {ι : Type*} (x : ι → ZMod p) (i : ι) :
    liftZMod x i = ((x i).val : ℤ) := by rfl

/-- Canonical Euclidean embedding `ℝ^n` of the integer lift `ℤ(x)`. -/
def liftZModReal {p n : ℕ} (x : Fin n → ZMod p) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ ((x i).val : ℝ))

/-- Definitional unfolding of `liftZModReal`. -/
theorem liftZModReal_def {p n : ℕ} (x : Fin n → ZMod p) :
    liftZModReal x = WithLp.toLp 2 (fun i ↦ ((x i).val : ℝ)) := by rfl

/-- Coordinate evaluation of `liftZModReal`. -/
@[simp]
theorem liftZModReal_apply {p n : ℕ} (x : Fin n → ZMod p) (i : Fin n) :
    liftZModReal x i = ((x i).val : ℝ) := by rfl

/-- Modulo-`p` projection `𝔽_p(u)` of an integer vector `u : ι → ℤ`. -/
def projZMod (p : ℕ) {ι : Type*} (u : ι → ℤ) : ι → ZMod p :=
  fun i ↦ (u i : ZMod p)

/-- Definitional unfolding of `projZMod`. -/
theorem projZMod_def (p : ℕ) {ι : Type*} (u : ι → ℤ) :
    projZMod p u = fun i ↦ (u i : ZMod p) := by rfl

/-- Coordinate evaluation of `projZMod`. -/
@[simp]
theorem projZMod_apply (p : ℕ) {ι : Type*} (u : ι → ℤ) (i : ι) :
    projZMod p u i = (u i : ZMod p) := by rfl

/-- Integer lift followed by modulo-`p` projection is the identity for `p ≠ 0`. -/
@[simp]
theorem projZMod_liftZMod {p : ℕ} [NeZero p] {ι : Type*} (x : ι → ZMod p) :
    projZMod p (liftZMod x) = x := by
  ext i
  simp [projZMod_apply, liftZMod_apply]

/-- `projZMod p` is an additive homomorphism. -/
theorem projZMod_add (p : ℕ) {ι : Type*} (u v : ι → ℤ) :
    projZMod p (u + v) = projZMod p u + projZMod p v := by
  ext i; simp [projZMod_apply]

/-- `projZMod p` preserves subtraction. -/
theorem projZMod_sub (p : ℕ) {ι : Type*} (u v : ι → ℤ) :
    projZMod p (u - v) = projZMod p u - projZMod p v := by
  ext i; simp [projZMod_apply]

/-- `projZMod p` preserves negation. -/
theorem projZMod_neg (p : ℕ) {ι : Type*} (u : ι → ℤ) :
    projZMod p (-u) = -projZMod p u := by
  ext i; simp [projZMod_apply]

/-- `projZMod p` vanishes on multiples of `p`. -/
theorem projZMod_eq_iff_sub_mod {p : ℕ} {ι : Type*} {u v : ι → ℤ} :
    projZMod p u = projZMod p v ↔ ∀ i, ∃ k : ℤ, u i = v i + (p : ℤ) * k := by
  rw [funext_iff]
  simp only [projZMod_apply]
  constructor
  · intro h i
    have hsub : ((u i - v i : ℤ) : ZMod p) = 0 := by
      push_cast; exact sub_eq_zero.mpr (h i)
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u i - v i) p).mp hsub
    exact ⟨k, by linarith⟩
  · intro h i
    obtain ⟨k, hk⟩ := h i
    have hsub : ((u i - v i : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨k, by linarith⟩
    rw [Int.cast_sub, sub_eq_zero] at hsub
    exact hsub

end ZModLifting

section SolverReduction

/-- Probability mass that a randomized algorithm `alg : PMF (Option α)` outputs an element of
solution set `S`. -/
noncomputable def solverSuccessProb {α : Type*} (alg : PMF (Option α)) (S : Set α) : ℝ :=
  (alg.toOuterMeasure (some '' S)).toReal

/-- Definitional unfolding of `solverSuccessProb`. -/
theorem solverSuccessProb_def {α : Type*} (alg : PMF (Option α)) (S : Set α) :
    solverSuccessProb alg S = (alg.toOuterMeasure (some '' S)).toReal := by rfl

/-- Post-composing a randomized solver with a map `back : β → α`. -/
noncomputable def mapSolver {α β : Type*} (alg : PMF (Option β)) (back : β → α) :
    PMF (Option α) :=
  alg.map (Option.map back)

/-- Definitional unfolding of `mapSolver`. -/
theorem mapSolver_def {α β : Type*} (alg : PMF (Option β)) (back : β → α) :
    mapSolver alg back = alg.map (Option.map back) := by rfl

/-- If `back : β → α` maps `S₂` into `S₁`, then `mapSolver alg back` solves `S₁` with probability
at least the success probability of `alg` on `S₂`. -/
theorem solverSuccessProb_le_mapSolver {α β : Type*} (alg : PMF (Option β))
    {S₁ : Set α} {S₂ : Set β} {back : β → α} (hback : ∀ y ∈ S₂, back y ∈ S₁) :
    solverSuccessProb alg S₂ ≤ solverSuccessProb (mapSolver alg back) S₁ := by
  classical
  simp only [solverSuccessProb_def, mapSolver_def]
  let mα : MeasurableSpace (Option α) := ⊤
  let mβ : MeasurableSpace (Option β) := ⊤
  have hle : alg.toOuterMeasure (some '' S₂) ≤
      (alg.map (Option.map back)).toOuterMeasure (some '' S₁) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    have hpre : some '' S₂ ⊆ Option.map back ⁻¹' (some '' S₁) := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨back y, hback y hy, rfl⟩
    calc ∑' b : Option β, (some '' S₂).indicator alg b
        ≤ ∑' b : Option β, (Option.map back ⁻¹' (some '' S₁)).indicator alg b := by
          refine tsum_le_tsum fun b ↦ ?_
          by_cases hb : b ∈ some '' S₂
          · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (hpre hb)]
          · rw [Set.indicator_of_notMem hb]
            exact bot_le
      _ = ∑' a : Option α, (some '' S₁).indicator (alg.map (Option.map back)) a := by
          have h1 := PMF.toMeasure_apply_eq_tsum (p := alg)
            (s := Option.map back ⁻¹' (some '' S₁))
          have h2 := PMF.toMeasure_apply_eq_tsum (p := alg.map (Option.map back))
            (s := some '' S₁)
          have hmeas : Measurable (Option.map back) := fun _ _ ↦ trivial
          have hset : MeasurableSet (some '' S₁) := trivial
          rw [← h1, ← h2, PMF.toMeasure_map_apply (p := alg) (hf := hmeas) (hs := hset)]
  have hle1 : (alg.map (Option.map back)).toOuterMeasure (some '' S₁) ≤ 1 := by
    rw [PMF.toOuterMeasure_apply]
    calc ∑' a : Option α, (some '' S₁).indicator (alg.map (Option.map back)) a
        ≤ ∑' a : Option α, (alg.map (Option.map back)) a :=
          tsum_le_tsum fun a ↦ Set.indicator_le_self _ _ a
      _ = 1 := PMF.tsum_coe _
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hle1) hle

/-- If `back ⁻¹' S₁ = S₂`, then `mapSolver alg back` achieves the exact same success probability
on `S₁` as `alg` on `S₂`. -/
theorem solverSuccessProb_mapSolver_eq {α β : Type*} (alg : PMF (Option β))
    {S₁ : Set α} {S₂ : Set β} {back : β → α}
    (hiff : ∀ y : β, back y ∈ S₁ ↔ y ∈ S₂) :
    solverSuccessProb (mapSolver alg back) S₁ = solverSuccessProb alg S₂ := by
  classical
  simp only [solverSuccessProb_def, mapSolver_def]
  let mα : MeasurableSpace (Option α) := ⊤
  let mβ : MeasurableSpace (Option β) := ⊤
  have hmeas : Measurable (Option.map back) := fun _ _ ↦ trivial
  have hset : MeasurableSet (some '' S₁) := trivial
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure, ← PMF.toMeasure_apply_eq_toOuterMeasure,
    PMF.toMeasure_map_apply (p := alg) (hf := hmeas) (hs := hset)]
  have heq : Option.map back ⁻¹' (some '' S₁) = some '' S₂ := by
    ext x
    cases x with
    | none => simp
    | some y =>
      simp only [Set.mem_preimage, Option.map_some, Set.mem_image, Option.some.injEq,
        exists_eq_right, hiff y]
  rw [heq]

end SolverReduction

end Papers.arxiv_2604_09292
