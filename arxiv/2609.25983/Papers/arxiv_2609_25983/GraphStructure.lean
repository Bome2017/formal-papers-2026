module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. Encinas, K. Kranthi Priya, K. C.
   Sivakumar, "Graphs of Moore-Penrose inverse of matrices possessing the treeangle property",
   arXiv:2609.25983, https://arxiv.org/abs/2609.25983. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25983/README.md.
-/

public import Papers.arxiv_2609_25983.Section1

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 2 (Part 1): Schur Complement, Full-Rank Factorization, Theorem 2.1, and Remark 2.2

This module formalizes Section 2 Part 1 of A. M. Encinas, K. Kranthi Priya, and K. C. Sivakumar,
*Graphs of Moore-Penrose inverse of matrices possessing the treeangle property* (`arXiv:2609.25983`,
`Treeangle_property_paper_preprint.tex`, lines 285–452), proved
under standard Lean axioms.

## Source correspondence

* Lines 291–295 (Schur complement): `lastColVec`, `lastRowVec`, `schurComplementLast`,
  `det_eq_det_leading_mul_schur`.
* Lines 323–361 (Block decomposition via the treeangle property and singularity):
  `lastColVec_eq_leadingPrincipal_mulVec` (`\eqref{eqc}`),
  `lastRowVec_eq_vecMul_leadingPrincipal` (`\eqref{eqd}`),
  `diag_mul_last_eq_edge_prod` (`\eqref{schureq1}`).
* Lines 358–425 (Full-rank factorization and explicit Moore–Penrose formula):
  `diagD1Vec`, `diagD2Vec`, `coreScaledInv`, `exists_fullRank_factorization_treeangle`,
  `pinv_eq_treeangle_block` (`\eqref{Adagfor}`).
* Lines 304–448 (Main theorem): `pendantColNbrEdges` (`N'_r`), `pendantRowNbrEdges` (`N''_r`),
  `newEdgesH` (`H`), `sScalar` (`s_r`), `AdagG_part1`, `pinv_r_r_eq_sScalar`,
  `pinv_last_r_eq` (`\eqref{eqsi}`), `pinv_r_last_eq` (`\eqref{eqsi1}`),
  `AdagG_part2_ne_zero`, `AdagG_part2_eq_zero`, and `AdagG` (`\label{AdagG}`).
* Lines 450–452 (Remark 2.2): `principalSubmatrix_singular_of_ne`,
  `other_pendant_principalSubmatrix_singular`, `leadingPrincipal_submatrix_singular_of_isPendant`,
  and `supportGraph_pinv_conj_perm`.
-/

public section

open SimpleGraph Matrix

namespace Papers.arxiv_2609_25983

/-! ### 1. Schur Complement and Treeangle Block Structure -/

section SchurAndBlockStructure

/-- The first `n` entries of the last column of `A : Matrix (Fin (n + 1)) (Fin (n + 1)) R`. -/
def lastColVec {n : ℕ} {R : Type*} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Fin n → R :=
  fun i ↦ A i.castSucc (Fin.last n)

/-- Definitional expansion of `lastColVec`. -/
theorem lastColVec_def {n : ℕ} {R : Type*} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    lastColVec A = fun i ↦ A i.castSucc (Fin.last n) := by
  rfl

/-- Entrywise evaluation of `lastColVec`. -/
@[simp]
theorem lastColVec_apply {n : ℕ} {R : Type*}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin n) :
    lastColVec A i = A i.castSucc (Fin.last n) := by
  rfl

/-- The first `n` entries of the last row of `A : Matrix (Fin (n + 1)) (Fin (n + 1)) R`. -/
def lastRowVec {n : ℕ} {R : Type*} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Fin n → R :=
  fun j ↦ A (Fin.last n) j.castSucc

/-- Definitional expansion of `lastRowVec`. -/
theorem lastRowVec_def {n : ℕ} {R : Type*} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    lastRowVec A = fun j ↦ A (Fin.last n) j.castSucc := by
  rfl

/-- Entrywise evaluation of `lastRowVec`. -/
@[simp]
theorem lastRowVec_apply {n : ℕ} {R : Type*}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin n) :
    lastRowVec A j = A (Fin.last n) j.castSucc := by
  rfl

/-- The Schur complement `a_{(n+1)(n+1)} - dᵀ B⁻¹ c` of the leading `n × n` principal submatrix
`B = leadingPrincipal A` inside `A : Matrix (Fin (n + 1)) (Fin (n + 1)) R`. -/
noncomputable def schurComplementLast {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : R :=
  A (Fin.last n) (Fin.last n) - dotProduct (lastRowVec A) ((leadingPrincipal A)⁻¹ *ᵥ lastColVec A)

/-- Definitional expansion of `schurComplementLast`. -/
theorem schurComplementLast_def {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    schurComplementLast A =
      A (Fin.last n) (Fin.last n) -
        dotProduct (lastRowVec A) ((leadingPrincipal A)⁻¹ *ᵥ lastColVec A) := by
  rfl

/-- Schur determinant factorization: if `leadingPrincipal A` is a unit, then
`A.det = (leadingPrincipal A).det * schurComplementLast A`. -/
theorem det_eq_det_leading_mul_schur {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hUnit : IsUnit (leadingPrincipal A)) :
    A.det = (leadingPrincipal A).det * schurComplementLast A := by
  let B := leadingPrincipal A
  let C : Matrix (Fin n) (Fin 1) R := replicateCol (Fin 1) (lastColVec A)
  let Drow : Matrix (Fin 1) (Fin n) R := replicateRow (Fin 1) (lastRowVec A)
  let D : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ A (Fin.last n) (Fin.last n)
  have hcast : ∀ i : Fin n, Fin.castAdd 1 i = i.castSucc := fun _ ↦ rfl
  have hnat : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext (by simp)
  have hsub : A.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks B C Drow D := by
    ext (i | i) (j | j)
    · simp [B, leadingPrincipal_apply, finSumFinEquiv_apply_left, hcast]
    · fin_cases j
      simp [C, lastColVec_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        hcast, hnat]
    · fin_cases i
      simp [Drow, lastRowVec_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        hcast, hnat]
    · fin_cases i
      fin_cases j
      simp [D, finSumFinEquiv_apply_right, hnat]
  have hBdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hUnit
  have hmul : Drow * B⁻¹ * B = Drow := nonsing_inv_mul_cancel_right B Drow hBdet
  have hdet := det_fromBlocks_of_mul_eq_left C D hmul
  rw [← hsub, det_submatrix_equiv_self finSumFinEquiv A] at hdet
  rw [hdet]
  congr 1
  rw [Matrix.det_unique, show (default : Fin 1) = 0 from rfl, Matrix.sub_apply, Matrix.mul_assoc]
  have hprod : (Drow * (B⁻¹ * C)) 0 0 = dotProduct (lastRowVec A) (B⁻¹ *ᵥ lastColVec A) := by
    simp only [Matrix.mul_apply, Drow, replicateRow_apply, C, replicateCol_apply, dotProduct,
      mulVec]
  rw [hprod]
  simp [D, schurComplementLast_def, B]

private lemma uniquePath_penultimate_eq_of_isPendant_last {n : ℕ}
    {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree)
    (hpend : Γ.IsPendant (Fin.last n)) {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {i : Fin n} (_ : i ≠ r) :
    r.castSucc ∈ (hΓ.uniquePath i.castSucc (Fin.last n)).support := by
  let p := hΓ.uniquePath i.castSucc (Fin.last n)
  have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
  have hlen : 0 < p.length := by
    have hpos := hΓ.connected.pos_dist_of_ne hne
    rwa [← hΓ.uniquePath_length_eq_dist] at hpos
  have hnot : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr hlen
  have hadj : Γ.Adj p.penultimate (Fin.last n) := p.adj_penultimate hnot
  obtain ⟨u, _, huniq⟩ := hpend.existsUnique_adj
  have hpen_eq : p.penultimate = r.castSucc := by
    have hu1 := huniq p.penultimate hadj.symm
    have hu2 := huniq r.castSucc hr.symm
    exact hu1.trans hu2.symm
  rw [← hpen_eq]
  exact List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hnot)

/-- Equation `\eqref{eqc}`: when `Fin.last n` is pendant with unique neighbor `r.castSucc` in a
tree `Γ` on `Fin (n + 1)` (`2 ≤ n`), `A` satisfies `A.HasTreeangle Γ` with nonzero interior
diagonal entries, then `A r.castSucc r.castSucc ≠ 0` and
`lastColVec A = (A r.castSucc (Fin.last n) / A r.castSucc r.castSucc) •`
`(leadingPrincipal A *ᵥ Pi.single r 1)`. -/
theorem lastColVec_eq_leadingPrincipal_mulVec {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.HasTreeangle Γ)
    (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0) :
    A r.castSucc r.castSucc ≠ 0 ∧
      lastColVec A =
        (A r.castSucc (Fin.last n) / A r.castSucc r.castSucc) •
          (leadingPrincipal A *ᵥ Pi.single r 1) := by
  have hdeg : 1 < Γ.degree r.castSucc :=
    one_lt_degree_of_adj_isPendant_last hΓ hpend hn hr
  have hrr : A r.castSucc r.castSucc ≠ 0 := hInt r.castSucc hdeg
  refine ⟨hrr, funext fun i ↦ ?_⟩
  rw [lastColVec_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply,
    leadingPrincipal_apply]
  by_cases hir : i = r
  · subst hir
    field_simp [hrr]
  · have hr_mem := uniquePath_penultimate_eq_of_isPendant_last hΓ hpend hr hir
    have htri := ((hasTreeangle_iff_uniquePath hΓ).mp hA) i.castSucc (Fin.last n) r.castSucc hr_mem
    field_simp [hrr]
    linear_combination htri

/-- Equation `\eqref{eqd}`: under the hypotheses of `lastColVec_eq_leadingPrincipal_mulVec`,
`lastRowVec A = (A (Fin.last n) r.castSucc / A r.castSucc r.castSucc) •`
`(Pi.single r 1 ᵥ* leadingPrincipal A)`. -/
theorem lastRowVec_eq_vecMul_leadingPrincipal {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.HasTreeangle Γ)
    (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0) :
    lastRowVec A =
      (A (Fin.last n) r.castSucc / A r.castSucc r.castSucc) •
        (Pi.single r 1 ᵥ* leadingPrincipal A) := by
  have hAT : Aᵀ.HasTreeangle Γ := hasTreeangle_transpose_iff.mpr hA
  have hIntT : ∀ v : Fin (n + 1), 1 < Γ.degree v → Aᵀ v v ≠ 0 := fun v hv ↦ hInt v hv
  have hcol := (lastColVec_eq_leadingPrincipal_mulVec hΓ hn hpend hr hAT hIntT).2
  ext j
  have hj := congrFun hcol j
  simpa only [lastColVec_apply, lastRowVec_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one,
    single_one_vecMul, col_apply, row_apply, leadingPrincipal_apply, transpose_apply] using hj

/-- Equation `\eqref{schureq1}`: when additionally `A.det = 0` and `IsUnit (leadingPrincipal A)`,
`schurComplementLast A = 0` and
`A r.castSucc r.castSucc * A (Fin.last n) (Fin.last n) =`
`A r.castSucc (Fin.last n) * A (Fin.last n) r.castSucc`. -/
theorem diag_mul_last_eq_edge_prod {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A)) :
    schurComplementLast A = 0 ∧
      A r.castSucc r.castSucc * A (Fin.last n) (Fin.last n) =
        A r.castSucc (Fin.last n) * A (Fin.last n) r.castSucc := by
  have hdet := det_eq_det_leading_mul_schur A hUnit
  rw [hSing] at hdet
  have hBne : (leadingPrincipal A).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hUnit).ne_zero
  have hschur : schurComplementLast A = 0 := (mul_eq_zero.mp hdet.symm).resolve_left hBne
  refine ⟨hschur, ?_⟩
  obtain ⟨hrr, hcol⟩ := lastColVec_eq_leadingPrincipal_mulVec hΓ hn hpend hr hA hInt
  have hrow := lastRowVec_eq_vecMul_leadingPrincipal hΓ hn hpend hr hA hInt
  have hBdet : IsUnit (leadingPrincipal A).det := (isUnit_iff_isUnit_det _).mp hUnit
  have hinv_col : (leadingPrincipal A)⁻¹ *ᵥ lastColVec A =
      (A r.castSucc (Fin.last n) / A r.castSucc r.castSucc) • Pi.single r (1 : ℝ) := by
    rw [hcol, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hBdet, one_mulVec]
  have hdot : dotProduct (lastRowVec A) ((leadingPrincipal A)⁻¹ *ᵥ lastColVec A) =
      (A (Fin.last n) r.castSucc * A r.castSucc (Fin.last n)) / A r.castSucc r.castSucc := by
    rw [hrow, hinv_col, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_single, mul_one, single_one_vecMul, row_apply, leadingPrincipal_apply]
    field_simp [hrr]
  rw [schurComplementLast_def, hdot, sub_eq_zero] at hschur
  field_simp [hrr] at hschur
  rw [mul_comm (A r.castSucc r.castSucc), mul_comm (A r.castSucc (Fin.last n))]
  exact hschur

end SchurAndBlockStructure

/-! ### 2. Full-Rank Factorization and Explicit Moore–Penrose Formula -/

section FullRankAndAdagfor

/-- Diagonal entries of `D₁ = I + (a_{(n+1)r} / a_{rr})² e_r e_rᵀ`. -/
noncomputable def diagD1Vec {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    Fin n → ℝ :=
  fun j ↦ 1 + if j = r then (A (Fin.last n) r.castSucc / A r.castSucc r.castSucc) ^ 2 else 0

/-- Definitional expansion of `diagD1Vec`. -/
theorem diagD1Vec_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    diagD1Vec A r = fun j ↦
      1 + if j = r then (A (Fin.last n) r.castSucc / A r.castSucc r.castSucc) ^ 2 else 0 := by
  rfl

/-- Entrywise evaluation of `diagD1Vec`. -/
@[simp]
theorem diagD1Vec_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r j : Fin n) :
    diagD1Vec A r j =
      1 + if j = r then (A (Fin.last n) r.castSucc / A r.castSucc r.castSucc) ^ 2 else 0 := by
  rfl

/-- Every entry of `diagD1Vec` is at least `1`. -/
theorem one_le_diagD1Vec {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r j : Fin n) :
    1 ≤ diagD1Vec A r j := by
  rw [diagD1Vec_apply]
  split_ifs
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · simp

/-- Every entry of `diagD1Vec` is strictly positive. -/
theorem diagD1Vec_pos {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r j : Fin n) :
    0 < diagD1Vec A r j :=
  lt_of_lt_of_le zero_lt_one (one_le_diagD1Vec A r j)

/-- Every entry of `diagD1Vec` is nonzero. -/
theorem diagD1Vec_ne_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r j : Fin n) :
    diagD1Vec A r j ≠ 0 :=
  ne_of_gt (diagD1Vec_pos A r j)

/-- The diagonal matrix `diagonal (diagD1Vec A r)` is a unit. -/
theorem isUnit_diagonal_diagD1Vec {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    IsUnit (diagonal (diagD1Vec A r)) := by
  refine ⟨⟨diagonal (diagD1Vec A r), diagonal (fun j ↦ (diagD1Vec A r j)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j
    exact mul_inv_cancel₀ (diagD1Vec_ne_zero A r j)
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j
    exact inv_mul_cancel₀ (diagD1Vec_ne_zero A r j)

/-- Diagonal entries of `D₂ = I + (a_{r(n+1)} / a_{rr})² e_r e_rᵀ`. -/
noncomputable def diagD2Vec {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    Fin n → ℝ :=
  fun j ↦ 1 + if j = r then (A r.castSucc (Fin.last n) / A r.castSucc r.castSucc) ^ 2 else 0

/-- Definitional expansion of `diagD2Vec`. -/
theorem diagD2Vec_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    diagD2Vec A r = fun j ↦
      1 + if j = r then (A r.castSucc (Fin.last n) / A r.castSucc r.castSucc) ^ 2 else 0 := by
  rfl

/-- Entrywise evaluation of `diagD2Vec`. -/
@[simp]
theorem diagD2Vec_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r j : Fin n) :
    diagD2Vec A r j =
      1 + if j = r then (A r.castSucc (Fin.last n) / A r.castSucc r.castSucc) ^ 2 else 0 := by
  rfl

/-- Every entry of `diagD2Vec` is at least `1`. -/
theorem one_le_diagD2Vec {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r j : Fin n) :
    1 ≤ diagD2Vec A r j := by
  rw [diagD2Vec_apply]
  split_ifs
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · simp

/-- Every entry of `diagD2Vec` is strictly positive. -/
theorem diagD2Vec_pos {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r j : Fin n) :
    0 < diagD2Vec A r j :=
  lt_of_lt_of_le zero_lt_one (one_le_diagD2Vec A r j)

/-- Every entry of `diagD2Vec` is nonzero. -/
theorem diagD2Vec_ne_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r j : Fin n) :
    diagD2Vec A r j ≠ 0 :=
  ne_of_gt (diagD2Vec_pos A r j)

/-- The diagonal matrix `diagonal (diagD2Vec A r)` is a unit. -/
theorem isUnit_diagonal_diagD2Vec {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    IsUnit (diagonal (diagD2Vec A r)) := by
  refine ⟨⟨diagonal (diagD2Vec A r), diagonal (fun j ↦ (diagD2Vec A r j)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j
    exact mul_inv_cancel₀ (diagD2Vec_ne_zero A r j)
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j
    exact inv_mul_cancel₀ (diagD2Vec_ne_zero A r j)

/-- The leading `n × n` scaled inverse block `D₂⁻¹ B⁻¹ D₁⁻¹`. -/
noncomputable def coreScaledInv {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  (diagonal (diagD2Vec A r))⁻¹ * (leadingPrincipal A)⁻¹ * (diagonal (diagD1Vec A r))⁻¹

/-- Definitional expansion of `coreScaledInv`. -/
theorem coreScaledInv_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    coreScaledInv A r =
      (diagonal (diagD2Vec A r))⁻¹ * (leadingPrincipal A)⁻¹ * (diagonal (diagD1Vec A r))⁻¹ := by
  rfl

/-- Entrywise evaluation of `coreScaledInv`. -/
@[simp]
theorem coreScaledInv_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r i j : Fin n) :
    coreScaledInv A r i j =
      (diagD2Vec A r i)⁻¹ * (leadingPrincipal A)⁻¹ i j * (diagD1Vec A r j)⁻¹ := by
  have h1 : (diagonal (diagD1Vec A r))⁻¹ = diagonal (fun k ↦ (diagD1Vec A r k)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext k
    exact inv_mul_cancel₀ (diagD1Vec_ne_zero A r k)
  have h2 : (diagonal (diagD2Vec A r))⁻¹ = diagonal (fun k ↦ (diagD2Vec A r k)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext k
    exact inv_mul_cancel₀ (diagD2Vec_ne_zero A r k)
  rw [coreScaledInv_def, h2, h1, mul_diagonal, diagonal_mul]

private noncomputable def leftShearMat {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin n) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  fun i j ↦ Fin.lastCases (if j = r then A (Fin.last n) r.castSucc / A r.castSucc r.castSucc else 0)
    (fun i₀ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i₀ j) i

private noncomputable def rightFactorMat {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin n) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  fun i j ↦ Fin.lastCases (if i = r then A r.castSucc (Fin.last n) / A r.castSucc r.castSucc else 0)
    (fun j₀ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j₀) j

private lemma leftShearMat_mul_leadingPrincipal {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.HasTreeangle Γ)
    (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0) :
    leftShearMat A r * leadingPrincipal A = A.submatrix id Fin.castSucc := by
  have hrow := lastRowVec_eq_vecMul_leadingPrincipal hΓ hn hpend hr hA hInt
  ext i j
  cases i using Fin.lastCases with
  | last =>
    have hj := congrFun hrow j
    simp only [Matrix.mul_apply, leftShearMat, Fin.lastCases_last, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, submatrix_apply, id_eq]
    simpa only [lastRowVec_apply, Pi.smul_apply, smul_eq_mul, single_one_vecMul, row_apply,
      leadingPrincipal_apply] using hj.symm
  | cast i₀ =>
    simp [Matrix.mul_apply, leftShearMat, leadingPrincipal_apply, Matrix.one_apply]

private lemma leftShearMat_transpose_mul_self {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    (leftShearMat A r)ᵀ * leftShearMat A r = diagonal (diagD1Vec A r) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [transpose_apply, leftShearMat, Fin.lastCases_castSucc, Fin.lastCases_last,
    Matrix.one_apply, diagonal_apply]
  have hsum : (∑ x : Fin n, (if x = i then (1 : ℝ) else 0) * if x = j then 1 else 0) =
      if i = j then 1 else 0 := by
    simp [eq_comm]
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, diagD1Vec_apply]
    split_ifs <;> ring
  · simp only [hij, ↓reduceIte, zero_add]
    split_ifs with hir hjr <;> simp_all

private lemma rightFactorMat_mul_transpose_self {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    rightFactorMat A r * (rightFactorMat A r)ᵀ = diagonal (diagD2Vec A r) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [transpose_apply, rightFactorMat, Fin.lastCases_castSucc, Fin.lastCases_last,
    Matrix.one_apply, diagonal_apply]
  have hsum : (∑ x : Fin n, (if i = x then (1 : ℝ) else 0) * if j = x then 1 else 0) =
      if i = j then 1 else 0 := by
    simp
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, diagD2Vec_apply]
    split_ifs <;> ring
  · simp only [hij, ↓reduceIte, zero_add]
    split_ifs with hir hjr <;> simp_all

private lemma submatrix_castSucc_mul_rightFactorMat {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A)) :
    A.submatrix id Fin.castSucc * rightFactorMat A r = A := by
  obtain ⟨hrr, hcol⟩ := lastColVec_eq_leadingPrincipal_mulVec hΓ hn hpend hr hA hInt
  have hdiag := (diag_mul_last_eq_edge_prod hΓ hn hpend hr hSing hA hInt hUnit).2
  ext i j
  cases j using Fin.lastCases with
  | last =>
    simp only [Matrix.mul_apply, submatrix_apply, id_eq, rightFactorMat, Fin.lastCases_last,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    cases i using Fin.lastCases with
    | last =>
      field_simp [hrr]
      rw [mul_comm]
      exact hdiag.symm
    | cast i₀ =>
      have hi₀ := congrFun hcol i₀
      simpa only [lastColVec_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply,
        leadingPrincipal_apply, mul_comm] using hi₀.symm
  | cast j₀ =>
    simp [Matrix.mul_apply, rightFactorMat, Matrix.one_apply]

private lemma rank_submatrix_castSucc_eq {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hUnit : IsUnit (leadingPrincipal A)) :
    (A.submatrix id Fin.castSucc).rank = n := by
  refine le_antisymm ?_ ?_
  · simpa using (A.submatrix id Fin.castSucc).rank_le_card_width
  · have hinj : Function.Injective (A.submatrix id Fin.castSucc).mulVec := by
      intro u v huv
      have hB : (leadingPrincipal A) *ᵥ u = (leadingPrincipal A) *ᵥ v := by
        ext i
        have hi := congrFun huv i.castSucc
        simpa [mulVec, dotProduct, leadingPrincipal_apply] using hi
      exact ((Matrix.mulVec_injective_iff_isUnit (A := leadingPrincipal A)).mpr hUnit) hB
    have hcard := (Matrix.rank_eq_card_iff_mulVec_injective (A.submatrix id Fin.castSucc)).mpr hinj
    simpa using hcard.ge

private lemma rank_rightFactorMat_eq {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin n) :
    (rightFactorMat A r).rank = n := by
  refine le_antisymm ?_ ?_
  · simpa using (rightFactorMat A r).rank_le_card_height
  · have hinj : Function.Injective (rightFactorMat A r).vecMul := by
      intro u v huv
      ext j
      have hj := congrFun huv j.castSucc
      simpa [vecMul, dotProduct, rightFactorMat, Matrix.one_apply] using hj
    have hcard := (Matrix.rank_eq_card_iff_vecMul_injective (rightFactorMat A r)).mpr hinj
    simpa using hcard.ge

/-- Full-rank factorization `A = F * G` (`F.rank = n`, `G.rank = n`) of a singular `Γ`-treeangle
matrix `A` whose leading `n × n` principal submatrix `B = leadingPrincipal A` is invertible and
whose last vertex is pendant adjacent to `r.castSucc`. -/
theorem exists_fullRank_factorization_treeangle {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A)) :
    ∃ (F : Matrix (Fin (n + 1)) (Fin n) ℝ) (G : Matrix (Fin n) (Fin (n + 1)) ℝ),
      A = F * G ∧ F.rank = n ∧ G.rank = n ∧
        Fᵀ * F = (leadingPrincipal A)ᵀ * diagonal (diagD1Vec A r) * leadingPrincipal A ∧
        G * Gᵀ = diagonal (diagD2Vec A r) := by
  let F := A.submatrix id Fin.castSucc
  let G := rightFactorMat A r
  refine ⟨F, G, (submatrix_castSucc_mul_rightFactorMat hΓ hn hpend hr hSing hA hInt hUnit).symm,
    rank_submatrix_castSucc_eq A hUnit, rank_rightFactorMat_eq A r, ?_,
    rightFactorMat_mul_transpose_self A r⟩
  have hF : F = leftShearMat A r * leadingPrincipal A :=
    (leftShearMat_mul_leadingPrincipal hΓ hn hpend hr hA hInt).symm
  rw [hF, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (leftShearMat A r)ᵀ,
    leftShearMat_transpose_mul_self, Matrix.mul_assoc]

/-- Equation `\eqref{Adagfor}`: explicit block formula for all four regions of `A.pinv` in terms
of `coreScaledInv A r = D₂⁻¹ B⁻¹ D₁⁻¹`. -/
theorem pinv_eq_treeangle_block {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A)) :
    (∀ i j : Fin n, A.pinv i.castSucc j.castSucc = coreScaledInv A r i j) ∧
      (∀ i : Fin n, A.pinv i.castSucc (Fin.last n) =
        (A (Fin.last n) r.castSucc / A r.castSucc r.castSucc) * coreScaledInv A r i r) ∧
      (∀ j : Fin n, A.pinv (Fin.last n) j.castSucc =
        (A r.castSucc (Fin.last n) / A r.castSucc r.castSucc) * coreScaledInv A r r j) ∧
      A.pinv (Fin.last n) (Fin.last n) =
        (A (Fin.last n) r.castSucc * A r.castSucc (Fin.last n) /
          (A r.castSucc r.castSucc) ^ 2) * coreScaledInv A r r r := by
  let B := leadingPrincipal A
  let E₁ := leftShearMat A r
  let F := A.submatrix id Fin.castSucc
  let G := rightFactorMat A r
  have hFG : A = F * G :=
    (submatrix_castSucc_mul_rightFactorMat hΓ hn hpend hr hSing hA hInt hUnit).symm
  have hF : F.rank = Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using rank_submatrix_castSucc_eq A hUnit
  have hG : G.rank = Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using rank_rightFactorMat_eq A r
  have hpinv := pinv_eq_of_fullRank_mul hFG hF hG
  have hF_eq : F = E₁ * B := (leftShearMat_mul_leadingPrincipal hΓ hn hpend hr hA hInt).symm
  have hFtF : Fᵀ * F = Bᵀ * diagonal (diagD1Vec A r) * B := by
    rw [hF_eq, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E₁ᵀ,
      leftShearMat_transpose_mul_self, Matrix.mul_assoc]
  have hBdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hUnit
  have hBTdet : IsUnit Bᵀ.det := by simpa only [det_transpose] using hBdet
  have hD1det : IsUnit (diagonal (diagD1Vec A r)).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_diagonal_diagD1Vec A r)
  have hFtF_inv : (Fᵀ * F)⁻¹ = B⁻¹ * (diagonal (diagD1Vec A r))⁻¹ * (Bᵀ)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc (B⁻¹ * (diagonal (diagD1Vec A r))⁻¹ * (Bᵀ)⁻¹) * (Fᵀ * F)
        = B⁻¹ * (diagonal (diagD1Vec A r))⁻¹ * ((Bᵀ)⁻¹ * Bᵀ) *
            diagonal (diagD1Vec A r) * B := by
          rw [hFtF]; simp only [Matrix.mul_assoc]
      _ = B⁻¹ * ((diagonal (diagD1Vec A r))⁻¹ * diagonal (diagD1Vec A r)) * B := by
          rw [nonsing_inv_mul _ hBTdet, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = B⁻¹ * B := by rw [nonsing_inv_mul _ hD1det, Matrix.mul_one]
      _ = 1 := nonsing_inv_mul _ hBdet
  have hFtF_inv_Ft : (Fᵀ * F)⁻¹ * Fᵀ = B⁻¹ * (diagonal (diagD1Vec A r))⁻¹ * E₁ᵀ := by
    calc (Fᵀ * F)⁻¹ * Fᵀ
        = (B⁻¹ * (diagonal (diagD1Vec A r))⁻¹ * (Bᵀ)⁻¹) * (Bᵀ * E₁ᵀ) := by
          rw [hFtF_inv, hF_eq, transpose_mul]
      _ = B⁻¹ * (diagonal (diagD1Vec A r))⁻¹ * ((Bᵀ)⁻¹ * Bᵀ) * E₁ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (diagonal (diagD1Vec A r))⁻¹ * E₁ᵀ := by
          rw [nonsing_inv_mul _ hBTdet, Matrix.mul_one]
  have hGGt : G * Gᵀ = diagonal (diagD2Vec A r) := rightFactorMat_mul_transpose_self A r
  have hpinv_core : A.pinv = Gᵀ * coreScaledInv A r * E₁ᵀ := by
    rw [hpinv, hGGt]
    calc Gᵀ * (diagonal (diagD2Vec A r))⁻¹ * (Fᵀ * F)⁻¹ * Fᵀ
        = Gᵀ * (diagonal (diagD2Vec A r))⁻¹ * ((Fᵀ * F)⁻¹ * Fᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = Gᵀ * ((diagonal (diagD2Vec A r))⁻¹ * B⁻¹ * (diagonal (diagD1Vec A r))⁻¹) * E₁ᵀ := by
          rw [hFtF_inv_Ft]; simp only [Matrix.mul_assoc]
      _ = Gᵀ * coreScaledInv A r * E₁ᵀ := by
          rw [coreScaledInv_def]
  have hG_cast : ∀ (k i : Fin n), G k i.castSucc = if k = i then 1 else 0 := by
    intro k i; simp [G, rightFactorMat, Matrix.one_apply]
  have hG_last : ∀ (k : Fin n), G k (Fin.last n) =
      if k = r then A r.castSucc (Fin.last n) / A r.castSucc r.castSucc else 0 := by
    intro k; simp [G, rightFactorMat]
  have hE_cast : ∀ (j m : Fin n), E₁ j.castSucc m = if j = m then 1 else 0 := by
    intro j m; simp [E₁, leftShearMat, Matrix.one_apply]
  have hE_last : ∀ (m : Fin n), E₁ (Fin.last n) m =
      if m = r then A (Fin.last n) r.castSucc / A r.castSucc r.castSucc else 0 := by
    intro m; simp [E₁, leftShearMat]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [hpinv_core]
    simp only [Matrix.mul_apply, transpose_apply, hG_cast, hE_cast, ite_mul, zero_mul, one_mul,
      mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  · rw [hpinv_core]
    simp only [Matrix.mul_apply, transpose_apply, hG_cast, hE_last, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]
  · rw [hpinv_core]
    simp only [Matrix.mul_apply, transpose_apply, hG_last, hE_cast, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq]
  · rw [hpinv_core]
    simp only [Matrix.mul_apply, transpose_apply, hG_last, hE_last, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero]
    ring

end FullRankAndAdagfor

/-! ### 3. Graph of the Moore–Penrose Inverse (Theorem 2.1) -/

section Theorem21

/-- Edge set `N'_r = {{v_j, v_{n+1}} : v_j ∈ N(v_r) \ {v_{n+1}}, a_{jr} ≠ 0}`. -/
def pendantColNbrEdges {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) : Set (Sym2 (Fin (n + 1))) :=
  {e | ∃ j : Fin n, Γ.Adj r.castSucc j.castSucc ∧
    A j.castSucc r.castSucc ≠ 0 ∧ e = s(j.castSucc, Fin.last n)}

/-- Definitional expansion of `pendantColNbrEdges`. -/
theorem pendantColNbrEdges_def {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    pendantColNbrEdges Γ A r =
      {e | ∃ j : Fin n, Γ.Adj r.castSucc j.castSucc ∧
        A j.castSucc r.castSucc ≠ 0 ∧ e = s(j.castSucc, Fin.last n)} := by
  rfl

/-- Membership characterization for `pendantColNbrEdges`. -/
@[simp]
theorem mem_pendantColNbrEdges_iff {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) (e : Sym2 (Fin (n + 1))) :
    e ∈ pendantColNbrEdges Γ A r ↔
      ∃ j : Fin n, Γ.Adj r.castSucc j.castSucc ∧
        A j.castSucc r.castSucc ≠ 0 ∧ e = s(j.castSucc, Fin.last n) := by
  rfl

/-- Edge set `N''_r = {{v_j, v_{n+1}} : v_j ∈ N(v_r) \ {v_{n+1}}, a_{rj} ≠ 0}`. -/
def pendantRowNbrEdges {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) : Set (Sym2 (Fin (n + 1))) :=
  {e | ∃ j : Fin n, Γ.Adj r.castSucc j.castSucc ∧
    A r.castSucc j.castSucc ≠ 0 ∧ e = s(j.castSucc, Fin.last n)}

/-- Definitional expansion of `pendantRowNbrEdges`. -/
theorem pendantRowNbrEdges_def {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    pendantRowNbrEdges Γ A r =
      {e | ∃ j : Fin n, Γ.Adj r.castSucc j.castSucc ∧
        A r.castSucc j.castSucc ≠ 0 ∧ e = s(j.castSucc, Fin.last n)} := by
  rfl

/-- Membership characterization for `pendantRowNbrEdges`. -/
@[simp]
theorem mem_pendantRowNbrEdges_iff {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) (e : Sym2 (Fin (n + 1))) :
    e ∈ pendantRowNbrEdges Γ A r ↔
      ∃ j : Fin n, Γ.Adj r.castSucc j.castSucc ∧
        A r.castSucc j.castSucc ≠ 0 ∧ e = s(j.castSucc, Fin.last n) := by
  rfl

/-- The new edge set `H` added to `E(Γ)` around `v_{n+1}` in Theorem 2.1 (`\label{AdagG}`). -/
noncomputable def newEdgesH {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) : Set (Sym2 (Fin (n + 1))) :=
  let := Classical.propDecidable
  (if A (Fin.last n) r.castSucc ≠ 0 then pendantColNbrEdges Γ A r else ∅) ∪
    (if A r.castSucc (Fin.last n) ≠ 0 then pendantRowNbrEdges Γ A r else ∅)

/-- Definitional expansion of `newEdgesH`. -/
theorem newEdgesH_def {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    newEdgesH Γ A r =
      let := Classical.propDecidable
      (if A (Fin.last n) r.castSucc ≠ 0 then pendantColNbrEdges Γ A r else ∅) ∪
        (if A r.castSucc (Fin.last n) ≠ 0 then pendantRowNbrEdges Γ A r else ∅) := by
  rfl

/-- Membership characterization for `newEdgesH`. -/
theorem mem_newEdgesH_iff {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) (e : Sym2 (Fin (n + 1))) :
    e ∈ newEdgesH Γ A r ↔
      (A (Fin.last n) r.castSucc ≠ 0 ∧ e ∈ pendantColNbrEdges Γ A r) ∨
        (A r.castSucc (Fin.last n) ≠ 0 ∧ e ∈ pendantRowNbrEdges Γ A r) := by
  classical
  rw [newEdgesH_def]
  simp only [Set.mem_union]
  constructor
  · rintro (h | h) <;> split_ifs at h with ha
    · exact Or.inl ⟨ha, h⟩
    · simp at h
    · exact Or.inr ⟨ha, h⟩
    · simp at h
  · rintro (⟨ha, h⟩ | ⟨ha, h⟩)
    · left; simp [ha, h]
    · right; simp [ha, h]

/-- Case `(a)` of Theorem 2.1: if `a_{r(n+1)} ≠ 0` and `a_{(n+1)r} = 0`, then `H = N''_r`. -/
theorem newEdgesH_case_a {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n)
    (hr1 : A r.castSucc (Fin.last n) ≠ 0) (hr2 : A (Fin.last n) r.castSucc = 0) :
    newEdgesH Γ A r = pendantRowNbrEdges Γ A r := by
  rw [newEdgesH_def]
  simp [hr1, hr2]

/-- Case `(b)` of Theorem 2.1: if `a_{(n+1)r} ≠ 0` and `a_{r(n+1)} = 0`, then `H = N'_r`. -/
theorem newEdgesH_case_b {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n)
    (hr1 : A (Fin.last n) r.castSucc ≠ 0) (hr2 : A r.castSucc (Fin.last n) = 0) :
    newEdgesH Γ A r = pendantColNbrEdges Γ A r := by
  rw [newEdgesH_def]
  simp [hr1, hr2]

/-- Case `(c)` of Theorem 2.1: if both `a_{r(n+1)}` and `a_{(n+1)r}` are nonzero, then
`H = N'_r ∪ N''_r`. -/
theorem newEdgesH_case_c {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n)
    (hr1 : A r.castSucc (Fin.last n) ≠ 0) (hr2 : A (Fin.last n) r.castSucc ≠ 0) :
    newEdgesH Γ A r = pendantColNbrEdges Γ A r ∪ pendantRowNbrEdges Γ A r := by
  rw [newEdgesH_def]
  simp [hr1, hr2]

/-- The scalar `s_r = (1 / a_{rr}) (1 + ∑_{k ∈ N(v_r), k ≠ n+1} a_{rk} a_{kr} / d_{rk})`. -/
noncomputable def sScalar {n : ℕ} (Γ : SimpleGraph (Fin (n + 1))) [DecidableRel Γ.Adj]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) : ℝ :=
  (1 + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ Γ.Adj r.castSucc k.castSucc),
    A r.castSucc k.castSucc * A k.castSucc r.castSucc / pairMinor (leadingPrincipal A) r k) /
    A r.castSucc r.castSucc

/-- Definitional expansion of `sScalar`. -/
theorem sScalar_def {n : ℕ} (Γ : SimpleGraph (Fin (n + 1))) [DecidableRel Γ.Adj]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    sScalar Γ A r =
      (1 + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ Γ.Adj r.castSucc k.castSucc),
        A r.castSucc k.castSucc * A k.castSucc r.castSucc / pairMinor (leadingPrincipal A) r k) /
        A r.castSucc r.castSucc := by
  rfl

/-- Expressing `sScalar` as a sum over `(deleteLastGraph Γ).neighborFinset r`. -/
theorem sScalar_eq_neighborFinset {n : ℕ} (Γ : SimpleGraph (Fin (n + 1))) [DecidableRel Γ.Adj]
    [DecidableRel (deleteLastGraph Γ).Adj] (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    sScalar Γ A r =
      (1 + ∑ k ∈ (deleteLastGraph Γ).neighborFinset r,
        leadingPrincipal A r k * leadingPrincipal A k r / pairMinor (leadingPrincipal A) r k) /
        A r.castSucc r.castSucc := by
  rw [sScalar_def]
  congr 2
  have hfilt : Finset.univ.filter (fun k : Fin n ↦ Γ.Adj r.castSucc k.castSucc) =
      (deleteLastGraph Γ).neighborFinset r := by
    ext k
    simp [mem_neighborFinset, deleteLastGraph_adj]
  rw [hfilt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [leadingPrincipal_apply]

private lemma degree_deleteLastGraph_le {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    [DecidableRel Γ.Adj] [DecidableRel (deleteLastGraph Γ).Adj] (v : Fin n) :
    (deleteLastGraph Γ).degree v ≤ Γ.degree v.castSucc := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Fin.castSucc (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
  rw [Finset.mem_coe, mem_neighborFinset] at hk ⊢
  exact (deleteLastGraph_adj Γ v k).mp hk

private lemma interior_nonzero_deleteLastGraph {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    [DecidableRel Γ.Adj] [DecidableRel (deleteLastGraph Γ).Adj]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0) :
    ∀ v : Fin n, 1 < (deleteLastGraph Γ).degree v → leadingPrincipal A v v ≠ 0 := by
  intro v hv
  rw [leadingPrincipal_apply]
  exact hInt v.castSucc (lt_of_lt_of_le hv (degree_deleteLastGraph_le Γ v))

/-- Theorem 2.1, part `(1)`: every edge `{v_i, v_j}` of `Γ \ {v_{n+1}}` has nonzero `2 × 2`
principal minor `d_{ij} = pairMinor (leadingPrincipal A) i j ≠ 0`. -/
theorem AdagG_part1 {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.HasTreeangle Γ)
    (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A)) :
    ∀ i j : Fin n, (deleteLastGraph Γ).Adj i j → pairMinor (leadingPrincipal A) i j ≠ 0 := by
  classical
  have hTree' := isTree_deleteLastGraph_of_isPendant hΓ hpend
  have hA' := HasTreeangle.leadingPrincipal hA
  have hInt' := interior_nonzero_deleteLastGraph Γ hInt
  exact fun i j hij ↦ (klein_direct_weak_and_formula hTree' hA' hInt' hUnit).1 hij

private lemma one_le_degree_deleteLastGraph {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] [DecidableRel (deleteLastGraph Γ).Adj]
    (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n)) (r : Fin n) :
    1 ≤ (deleteLastGraph Γ).degree r := by
  have hTree' := isTree_deleteLastGraph_of_isPendant hΓ hpend
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp
      (by simpa only [Fintype.card_fin] using (by omega : 1 < n))
  obtain ⟨u, hu⟩ := exists_ne r
  obtain ⟨p⟩ := hTree'.connected r u
  cases p with
  | nil => exact (hu rfl).elim
  | @cons _ w _ hrw _ =>
    rw [← card_neighborFinset_eq_degree, Finset.one_le_card]
    exact ⟨w, (mem_neighborFinset _ r w).mpr hrw⟩

private lemma inv_leadingPrincipal_self_eq_sScalar {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.HasTreeangle Γ)
    (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A)) :
    (leadingPrincipal A)⁻¹ r r = sScalar Γ A r := by
  classical
  have hTree' := isTree_deleteLastGraph_of_isPendant hΓ hpend
  have hA' := HasTreeangle.leadingPrincipal hA
  have hInt' := interior_nonzero_deleteLastGraph Γ hInt
  have hklein := klein_direct_weak_and_formula hTree' hA' hInt' hUnit
  have hdeg1_le := one_le_degree_deleteLastGraph hΓ hn hpend r
  have hrr : A r.castSucc r.castSucc ≠ 0 :=
    hInt r.castSucc (one_lt_degree_of_adj_isPendant_last hΓ hpend hn hr)
  rw [sScalar_eq_neighborFinset]
  by_cases hdeg1 : (deleteLastGraph Γ).degree r = 1
  · have hcard1 : ((deleteLastGraph Γ).neighborFinset r).card = 1 := by
      rwa [card_neighborFinset_eq_degree]
    obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard1
    have hadj : (deleteLastGraph Γ).Adj r k₀ :=
      (mem_neighborFinset _ r k₀).mp (hk₀ ▸ Finset.mem_singleton_self k₀)
    have hmin : pairMinor (leadingPrincipal A) r k₀ ≠ 0 := hklein.1 hadj
    have hinv_r : (leadingPrincipal A)⁻¹ r r =
        leadingPrincipal A k₀ k₀ / pairMinor (leadingPrincipal A) r k₀ :=
      hklein.2.2.2.1 hdeg1 hadj
    rw [hinv_r, hk₀, Finset.sum_singleton]
    have hpm : pairMinor (leadingPrincipal A) r k₀ =
        A r.castSucc r.castSucc * leadingPrincipal A k₀ k₀ -
          leadingPrincipal A r k₀ * leadingPrincipal A k₀ r := by
      rw [pairMinor_apply, leadingPrincipal_apply A r r]
    rw [hpm] at hmin ⊢
    have hmin' : leadingPrincipal A k₀ k₀ * A r.castSucc r.castSucc -
        leadingPrincipal A r k₀ * leadingPrincipal A k₀ r ≠ 0 := by
      intro h0
      exact hmin (by linear_combination h0)
    field_simp [hrr, hmin']
    ring
  · have hdeg2 : 2 ≤ (deleteLastGraph Γ).degree r := by omega
    have hinv2 := hklein.2.2.2.2.1 hdeg2
    rwa [leadingPrincipal_apply] at hinv2

/-- Diagonal entry `(r, r)` of `A.pinv`: `A.pinv r.castSucc r.castSucc = s_r / (d_r q_r)`. -/
theorem pinv_r_r_eq_sScalar {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A)) :
    A.pinv r.castSucc r.castSucc = sScalar Γ A r / (diagD1Vec A r r * diagD2Vec A r r) := by
  have hblk := pinv_eq_treeangle_block hΓ hn hpend hr hSing hA hInt hUnit
  have hinv := inv_leadingPrincipal_self_eq_sScalar hΓ hn hpend hr hA hInt hUnit
  rw [hblk.1 r r, coreScaledInv_apply, hinv]
  ring

/-- Equation `\eqref{eqsi}` (corrected from the transposed proof indices in the source):
`A.pinv (Fin.last n) r.castSucc = (a_{r(n+1)} * s_r) / (a_{rr} * d_r * q_r)`. -/
theorem pinv_last_r_eq {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A)) :
    A.pinv (Fin.last n) r.castSucc =
      (A r.castSucc (Fin.last n) * sScalar Γ A r) /
        (A r.castSucc r.castSucc * diagD1Vec A r r * diagD2Vec A r r) := by
  have hblk := pinv_eq_treeangle_block hΓ hn hpend hr hSing hA hInt hUnit
  have hrr_pinv := pinv_r_r_eq_sScalar hΓ hn hpend hr hSing hA hInt hUnit
  rw [hblk.2.2.1 r, ← hblk.1 r r, hrr_pinv]
  ring

/-- Equation `\eqref{eqsi1}` (corrected from the transposed proof indices in the source):
`A.pinv r.castSucc (Fin.last n) = (a_{(n+1)r} * s_r) / (a_{rr} * d_r * q_r)`. -/
theorem pinv_r_last_eq {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A)) :
    A.pinv r.castSucc (Fin.last n) =
      (A (Fin.last n) r.castSucc * sScalar Γ A r) /
        (A r.castSucc r.castSucc * diagD1Vec A r r * diagD2Vec A r r) := by
  have hblk := pinv_eq_treeangle_block hΓ hn hpend hr hSing hA hInt hUnit
  have hrr_pinv := pinv_r_r_eq_sScalar hΓ hn hpend hr hSing hA hInt hUnit
  rw [hblk.2.1 r, ← hblk.1 r r, hrr_pinv]
  ring

private lemma not_mem_newEdgesH_of_castSucc {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r i j : Fin n) :
    s(i.castSucc, j.castSucc) ∉ newEdgesH Γ A r := by
  rw [mem_newEdgesH_iff]
  rintro (⟨_, hmem⟩ | ⟨_, hmem⟩)
  · simp only [mem_pendantColNbrEdges_iff] at hmem
    obtain ⟨k, _, _, heq⟩ := hmem
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.castSucc_ne_last j h2
    · exact Fin.castSucc_ne_last i h1
  · simp only [mem_pendantRowNbrEdges_iff] at hmem
    obtain ⟨k, _, _, heq⟩ := hmem
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.castSucc_ne_last j h2
    · exact Fin.castSucc_ne_last i h1

private lemma not_mem_newEdgesH_r_last {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    s(r.castSucc, Fin.last n) ∉ newEdgesH Γ A r := by
  rw [mem_newEdgesH_iff]
  rintro (⟨_, hmem⟩ | ⟨_, hmem⟩)
  · simp only [mem_pendantColNbrEdges_iff] at hmem
    obtain ⟨k, hadj, _, heq⟩ := hmem
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hadj.ne' (Fin.castSucc_injective n h1 ▸ rfl)
    · exact Fin.castSucc_ne_last r h1
  · simp only [mem_pendantRowNbrEdges_iff] at hmem
    obtain ⟨k, hadj, _, heq⟩ := hmem
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hadj.ne' (Fin.castSucc_injective n h1 ▸ rfl)
    · exact Fin.castSucc_ne_last r h1

private lemma not_mem_newEdgesH_last_last {n : ℕ} (Γ : SimpleGraph (Fin (n + 1)))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n) :
    s(Fin.last n, Fin.last n) ∉ newEdgesH Γ A r := by
  rw [mem_newEdgesH_iff]
  rintro (⟨_, hmem⟩ | ⟨_, hmem⟩)
  · simp only [mem_pendantColNbrEdges_iff] at hmem
    obtain ⟨k, _, _, heq⟩ := hmem
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Fin.castSucc_ne_last k h1.symm
    · exact Fin.castSucc_ne_last k h2.symm
  · simp only [mem_pendantRowNbrEdges_iff] at hmem
    obtain ⟨k, _, _, heq⟩ := hmem
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Fin.castSucc_ne_last k h1.symm
    · exact Fin.castSucc_ne_last k h2.symm

private lemma adj_castSucc_last_iff_eq {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hpend : Γ.IsPendant (Fin.last n)) {r : Fin n}
    (hr : Γ.Adj r.castSucc (Fin.last n)) (i : Fin n) :
    Γ.Adj i.castSucc (Fin.last n) ↔ i = r := by
  refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ hr⟩
  obtain ⟨u, _, huniq⟩ := hpend.existsUnique_adj
  have hiu := huniq i.castSucc hi.symm
  have hru := huniq r.castSucc hr.symm
  exact Fin.castSucc_injective n (hiu.trans hru.symm)

private lemma mem_supportGraph_pinv_castSucc_last_of_ne {n : ℕ}
    {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n)
    (hpend : Γ.IsPendant (Fin.last n)) {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A)) {i : Fin n} (hir : i ≠ r) :
    s(i.castSucc, Fin.last n) ∈ A.pinv.symmSupportGraph.edgeSet ↔
      s(i.castSucc, Fin.last n) ∈ newEdgesH Γ A r := by
  classical
  have hTree' := isTree_deleteLastGraph_of_isPendant hΓ hpend
  have hA' := HasTreeangle.leadingPrincipal hA
  have hInt' := interior_nonzero_deleteLastGraph Γ hInt
  have hklein := klein_direct_weak_and_formula hTree' hA' hInt' hUnit
  have hblk := pinv_eq_treeangle_block hΓ hn hpend hr hSing hA hInt hUnit
  have hrr : A r.castSucc r.castSucc ≠ 0 :=
    hInt r.castSucc (one_lt_degree_of_adj_isPendant_last hΓ hpend hn hr)
  rw [SimpleGraph.mem_edgeSet, supportGraph_adj_iff]
  have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
  have h1 : A.pinv i.castSucc (Fin.last n) =
      (A (Fin.last n) r.castSucc / A r.castSucc r.castSucc) *
        ((diagD2Vec A r i)⁻¹ * (leadingPrincipal A)⁻¹ i r * (diagD1Vec A r r)⁻¹) := by
    rw [hblk.2.1 i, coreScaledInv_apply]
  have h2 : A.pinv (Fin.last n) i.castSucc =
      (A r.castSucc (Fin.last n) / A r.castSucc r.castSucc) *
        ((diagD2Vec A r r)⁻¹ * (leadingPrincipal A)⁻¹ r i * (diagD1Vec A r i)⁻¹) := by
    rw [hblk.2.2.1 i, coreScaledInv_apply]
  have hRHS : s(i.castSucc, Fin.last n) ∈ newEdgesH Γ A r ↔
      (A (Fin.last n) r.castSucc ≠ 0 ∧ Γ.Adj r.castSucc i.castSucc ∧
          A i.castSucc r.castSucc ≠ 0) ∨
        (A r.castSucc (Fin.last n) ≠ 0 ∧ Γ.Adj r.castSucc i.castSucc ∧
          A r.castSucc i.castSucc ≠ 0) := by
    rw [mem_newEdgesH_iff, mem_pendantColNbrEdges_iff, mem_pendantRowNbrEdges_iff]
    constructor
    · rintro (⟨hcol, k, hadj, hk, heq⟩ | ⟨hrow, k, hadj, hk, heq⟩)
      · rcases Sym2.eq_iff.mp heq with ⟨hik, _⟩ | ⟨hik, _⟩
        · obtain rfl := Fin.castSucc_injective n hik
          exact Or.inl ⟨hcol, hadj, hk⟩
        · exact absurd hik (Fin.castSucc_ne_last i)
      · rcases Sym2.eq_iff.mp heq with ⟨hik, _⟩ | ⟨hik, _⟩
        · obtain rfl := Fin.castSucc_injective n hik
          exact Or.inr ⟨hrow, hadj, hk⟩
        · exact absurd hik (Fin.castSucc_ne_last i)
    · rintro (⟨hcol, hadj, hk⟩ | ⟨hrow, hadj, hk⟩)
      · exact Or.inl ⟨hcol, i, hadj, hk, rfl⟩
      · exact Or.inr ⟨hrow, i, hadj, hk, rfl⟩
  rw [hRHS]
  by_cases hadj : Γ.Adj r.castSucc i.castSucc
  · have hadj' : (deleteLastGraph Γ).Adj r i := (deleteLastGraph_adj Γ r i).mpr hadj
    have hmin1 : pairMinor (leadingPrincipal A) i r ≠ 0 := hklein.1 hadj'.symm
    have hmin2 : pairMinor (leadingPrincipal A) r i ≠ 0 := hklein.1 hadj'
    have hB1 : (leadingPrincipal A)⁻¹ i r =
        -A i.castSucc r.castSucc / pairMinor (leadingPrincipal A) i r := by
      simpa [leadingPrincipal_apply] using hklein.2.2.1 hadj'.symm
    have hB2 : (leadingPrincipal A)⁻¹ r i =
        -A r.castSucc i.castSucc / pairMinor (leadingPrincipal A) r i := by
      simpa [leadingPrincipal_apply] using hklein.2.2.1 hadj'
    have hnz1 : A.pinv i.castSucc (Fin.last n) ≠ 0 ↔
        A (Fin.last n) r.castSucc ≠ 0 ∧ A i.castSucc r.castSucc ≠ 0 := by
      rw [h1, hB1]
      simp only [mul_ne_zero_iff, div_ne_zero_iff, neg_ne_zero]
      have hd2 : (diagD2Vec A r i)⁻¹ ≠ 0 := inv_ne_zero (diagD2Vec_ne_zero A r i)
      have hd1 : (diagD1Vec A r r)⁻¹ ≠ 0 := inv_ne_zero (diagD1Vec_ne_zero A r r)
      exact ⟨fun h ↦ ⟨h.1.1, h.2.1.2.1⟩, fun h ↦ ⟨⟨h.1, hrr⟩, ⟨⟨hd2, h.2, hmin1⟩, hd1⟩⟩⟩
    have hnz2 : A.pinv (Fin.last n) i.castSucc ≠ 0 ↔
        A r.castSucc (Fin.last n) ≠ 0 ∧ A r.castSucc i.castSucc ≠ 0 := by
      rw [h2, hB2]
      simp only [mul_ne_zero_iff, div_ne_zero_iff, neg_ne_zero]
      have hd2 : (diagD2Vec A r r)⁻¹ ≠ 0 := inv_ne_zero (diagD2Vec_ne_zero A r r)
      have hd1 : (diagD1Vec A r i)⁻¹ ≠ 0 := inv_ne_zero (diagD1Vec_ne_zero A r i)
      exact ⟨fun h ↦ ⟨h.1.1, h.2.1.2.1⟩, fun h ↦ ⟨⟨h.1, hrr⟩, ⟨⟨hd2, h.2, hmin2⟩, hd1⟩⟩⟩
    rw [hnz1, hnz2]
    simp [hne, hadj]
  · have hnot1 : ¬ (deleteLastGraph Γ).Adj i r := fun h ↦
      hadj ((deleteLastGraph_adj Γ i r).mp h).symm
    have hnot2 : ¬ (deleteLastGraph Γ).Adj r i := fun h ↦
      hadj ((deleteLastGraph_adj Γ r i).mp h)
    have hB1 : (leadingPrincipal A)⁻¹ i r = 0 := hklein.2.2.2.2.2 hir hnot1
    have hB2 : (leadingPrincipal A)⁻¹ r i = 0 := hklein.2.2.2.2.2 hir.symm hnot2
    simp [hne, hadj, h1, h2, hB1, hB2]

private lemma mem_supportGraph_pinv_castSucc_iff {n : ℕ}
    {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n)
    (hpend : Γ.IsPendant (Fin.last n)) {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0) (i j : Fin n) :
    s(i.castSucc, j.castSucc) ∈ A.pinv.symmSupportGraph.edgeSet ↔
      Γ.Adj i.castSucc j.castSucc := by
  classical
  have hTree' := isTree_deleteLastGraph_of_isPendant hΓ hpend
  have hA' := HasTreeangle.leadingPrincipal hA
  have hInt' := interior_nonzero_deleteLastGraph Γ hInt
  have hEdge' : ∀ u v : Fin n, (deleteLastGraph Γ).Adj u v →
      leadingPrincipal A u v ≠ 0 ∨ leadingPrincipal A v u ≠ 0 := fun u v huv ↦ by
    simpa [leadingPrincipal_apply] using
      hEdge u.castSucc v.castSucc ((deleteLastGraph_adj Γ u v).mp huv)
  have hstrict : (leadingPrincipal A)⁻¹.IsTreediagonal (deleteLastGraph Γ) :=
    klein_direct_strict hTree' hA' hInt' hUnit hEdge'
  have hsupp : (leadingPrincipal A)⁻¹.symmSupportGraph = deleteLastGraph Γ :=
    isTreediagonal_iff_supportGraph_eq.mp hstrict
  have hblk := pinv_eq_treeangle_block hΓ hn hpend hr hSing hA hInt hUnit
  rw [SimpleGraph.mem_edgeSet, supportGraph_adj_iff]
  have hinj : (i.castSucc ≠ j.castSucc) ↔ (i ≠ j) := (Fin.castSucc_injective n).ne_iff
  have h1 : A.pinv i.castSucc j.castSucc ≠ 0 ↔ (leadingPrincipal A)⁻¹ i j ≠ 0 := by
    rw [hblk.1 i j, coreScaledInv_apply]
    simp only [ne_eq, mul_eq_zero, inv_eq_zero, diagD2Vec_ne_zero A r i, diagD1Vec_ne_zero A r j,
      false_or, or_false]
  have h2 : A.pinv j.castSucc i.castSucc ≠ 0 ↔ (leadingPrincipal A)⁻¹ j i ≠ 0 := by
    rw [hblk.1 j i, coreScaledInv_apply]
    simp only [ne_eq, mul_eq_zero, inv_eq_zero, diagD2Vec_ne_zero A r j, diagD1Vec_ne_zero A r i,
      false_or, or_false]
  rw [hinj, h1, h2, ← supportGraph_adj_iff (leadingPrincipal A)⁻¹ i j, hsupp,
    deleteLastGraph_adj]

private lemma mem_supportGraph_pinv_r_last_iff {n : ℕ}
    {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n)
    (hpend : Γ.IsPendant (Fin.last n)) {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0) :
    s(r.castSucc, Fin.last n) ∈ A.pinv.symmSupportGraph.edgeSet ↔ sScalar Γ A r ≠ 0 := by
  have hrr : A r.castSucc r.castSucc ≠ 0 :=
    hInt r.castSucc (one_lt_degree_of_adj_isPendant_last hΓ hpend hn hr)
  have hd1 := diagD1Vec_ne_zero A r r
  have hd2 := diagD2Vec_ne_zero A r r
  have hlast := pinv_last_r_eq hΓ hn hpend hr hSing hA hInt hUnit
  have hrlast := pinv_r_last_eq hΓ hn hpend hr hSing hA hInt hUnit
  have hne : r.castSucc ≠ Fin.last n := Fin.castSucc_ne_last r
  rw [SimpleGraph.mem_edgeSet, supportGraph_adj_iff, hrlast, hlast]
  have hrl : A r.castSucc (Fin.last n) ≠ 0 ∨ A (Fin.last n) r.castSucc ≠ 0 :=
    hEdge r.castSucc (Fin.last n) hr
  simp only [hne, ne_eq, div_eq_zero_iff, mul_eq_zero, hrr, hd1, hd2, or_self, or_false, not_or]
  rcases hrl with hrl1 | hrl2
  · simp [hrl1]
  · simp [hrl2]

/-- Theorem 2.1, part `(2)(i)`: when `s_r ≠ 0`,
`E(G(A.pinv)) = E(Γ) ∪ H`. -/
theorem AdagG_part2_ne_zero {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0)
    (hs : sScalar Γ A r ≠ 0) :
    A.pinv.symmSupportGraph.edgeSet = Γ.edgeSet ∪ newEdgesH Γ A r := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    cases u using Fin.lastCases with
    | last =>
      cases v using Fin.lastCases with
      | last =>
        simp [not_mem_newEdgesH_last_last]
      | cast j =>
        rw [Sym2.eq_swap]
        by_cases hjr : j = r
        · subst hjr
          rw [Set.mem_union, mem_supportGraph_pinv_r_last_iff hΓ hn hpend hr hSing hA hInt
            hUnit hEdge]
          simp [hs, SimpleGraph.mem_edgeSet, hr]
        · rw [Set.mem_union, mem_supportGraph_pinv_castSucc_last_of_ne hΓ hn hpend hr hSing hA
            hInt hUnit hjr, SimpleGraph.mem_edgeSet, adj_castSucc_last_iff_eq hpend hr j]
          simp [hjr]
    | cast i =>
      cases v using Fin.lastCases with
      | last =>
        by_cases hir : i = r
        · subst hir
          rw [Set.mem_union, mem_supportGraph_pinv_r_last_iff hΓ hn hpend hr hSing hA hInt
            hUnit hEdge]
          simp [hs, SimpleGraph.mem_edgeSet, hr]
        · rw [Set.mem_union, mem_supportGraph_pinv_castSucc_last_of_ne hΓ hn hpend hr hSing hA
            hInt hUnit hir, SimpleGraph.mem_edgeSet, adj_castSucc_last_iff_eq hpend hr i]
          simp [hir]
      | cast j =>
        rw [Set.mem_union, mem_supportGraph_pinv_castSucc_iff hΓ hn hpend hr hSing hA hInt
          hUnit hEdge i j, SimpleGraph.mem_edgeSet]
        simp [not_mem_newEdgesH_of_castSucc]

/-- Theorem 2.1, part `(2)(ii)`: when `s_r = 0`,
`E(G(A.pinv)) = (E(Γ) \ {{v_r, v_{n+1}}}) ∪ H`. -/
theorem AdagG_part2_eq_zero {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0)
    (hs : sScalar Γ A r = 0) :
    A.pinv.symmSupportGraph.edgeSet =
      (Γ.edgeSet \ {s(r.castSucc, Fin.last n)}) ∪ newEdgesH Γ A r := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    cases u using Fin.lastCases with
    | last =>
      cases v using Fin.lastCases with
      | last =>
        simp [not_mem_newEdgesH_last_last]
      | cast j =>
        rw [Sym2.eq_swap]
        by_cases hjr : j = r
        · subst hjr
          rw [Set.mem_union, mem_supportGraph_pinv_r_last_iff hΓ hn hpend hr hSing hA hInt
            hUnit hEdge]
          simp [hs, not_mem_newEdgesH_r_last]
        · rw [Set.mem_union, mem_supportGraph_pinv_castSucc_last_of_ne hΓ hn hpend hr hSing hA
            hInt hUnit hjr, Set.mem_sdiff, SimpleGraph.mem_edgeSet,
            adj_castSucc_last_iff_eq hpend hr j]
          simp [hjr]
    | cast i =>
      cases v using Fin.lastCases with
      | last =>
        by_cases hir : i = r
        · subst hir
          rw [Set.mem_union, mem_supportGraph_pinv_r_last_iff hΓ hn hpend hr hSing hA hInt
            hUnit hEdge]
          simp [hs, not_mem_newEdgesH_r_last]
        · rw [Set.mem_union, mem_supportGraph_pinv_castSucc_last_of_ne hΓ hn hpend hr hSing hA
            hInt hUnit hir, Set.mem_sdiff, SimpleGraph.mem_edgeSet,
            adj_castSucc_last_iff_eq hpend hr i]
          simp [hir]
      | cast j =>
        rw [Set.mem_union, mem_supportGraph_pinv_castSucc_iff hΓ hn hpend hr hSing hA hInt
          hUnit hEdge i j, Set.mem_sdiff, SimpleGraph.mem_edgeSet]
        have hne : s(i.castSucc, j.castSucc) ≠ s(r.castSucc, Fin.last n) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Fin.castSucc_ne_last j h2
          · exact Fin.castSucc_ne_last i h1
        simp [hne, not_mem_newEdgesH_of_castSucc]

/-- **Theorem 2.1 (`\label{AdagG}`)**: full description of `newEdgesH` (`(a)`, `(b)`, `(c)`),
nonvanishing of interior `2 × 2` minors (`(1)`), and exact edge set of `G(A.pinv)` (`(2)(i)–(ii)`).
-/
theorem AdagG {n : ℕ} (hn : 3 ≤ n) {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsTree) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    (hEdge : ∀ i j : Fin (n + 1), Γ.Adj i j → A i j ≠ 0 ∨ A j i ≠ 0) :
    (A r.castSucc (Fin.last n) ≠ 0 ∧ A (Fin.last n) r.castSucc = 0 →
        newEdgesH Γ A r = pendantRowNbrEdges Γ A r) ∧
      (A (Fin.last n) r.castSucc ≠ 0 ∧ A r.castSucc (Fin.last n) = 0 →
        newEdgesH Γ A r = pendantColNbrEdges Γ A r) ∧
      (A r.castSucc (Fin.last n) ≠ 0 ∧ A (Fin.last n) r.castSucc ≠ 0 →
        newEdgesH Γ A r = pendantColNbrEdges Γ A r ∪ pendantRowNbrEdges Γ A r) ∧
      (∀ i j : Fin n, (deleteLastGraph Γ).Adj i j → pairMinor (leadingPrincipal A) i j ≠ 0) ∧
      (sScalar Γ A r ≠ 0 → A.pinv.symmSupportGraph.edgeSet = Γ.edgeSet ∪ newEdgesH Γ A r) ∧
      (sScalar Γ A r = 0 →
        A.pinv.symmSupportGraph.edgeSet =
          (Γ.edgeSet \ {s(r.castSucc, Fin.last n)}) ∪ newEdgesH Γ A r) :=
  ⟨fun h ↦ newEdgesH_case_a Γ A r h.1 h.2,
    fun h ↦ newEdgesH_case_b Γ A r h.1 h.2,
    fun h ↦ newEdgesH_case_c Γ A r h.1 h.2,
    AdagG_part1 hΓ hpend hA hInt hUnit,
    fun hs ↦ AdagG_part2_ne_zero hΓ (by omega) hpend hr hSing hA hInt hUnit hEdge hs,
    fun hs ↦ AdagG_part2_eq_zero hΓ (by omega) hpend hr hSing hA hInt hUnit hEdge hs⟩

end Theorem21

/-! ### 4. Uniqueness of the Nonsingular Principal Submatrix and Permutation Invariance
(Remark 2.2) -/

section Remark22

/-- Remark 2.2 (first assertion): for any vertex `i ≠ r.castSucc, Fin.last n`, columns `r.castSucc`
and `Fin.last n` of `A` are linearly dependent, so the `n × n` principal submatrix `A[i]`
obtained by deleting row and column `i` is singular (`det = 0`). -/
theorem principalSubmatrix_singular_of_ne {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    {i : Fin (n + 1)} (hir : i ≠ r.castSucc) (hilast : i ≠ Fin.last n) :
    (A.submatrix i.succAbove i.succAbove).det = 0 := by
  obtain ⟨hrr, hcol⟩ := lastColVec_eq_leadingPrincipal_mulVec hΓ hn hpend hr hA hInt
  have hdiag := (diag_mul_last_eq_edge_prod hΓ hn hpend hr hSing hA hInt hUnit).2
  have hdep : ∀ x : Fin (n + 1),
      A r.castSucc r.castSucc * A x (Fin.last n) =
        A r.castSucc (Fin.last n) * A x r.castSucc := by
    intro x
    cases x using Fin.lastCases with
    | last => exact hdiag
    | cast x₀ =>
      have hx₀ := congrFun hcol x₀
      rw [lastColVec_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply,
        leadingPrincipal_apply] at hx₀
      rw [hx₀]
      field_simp [hrr]
  obtain ⟨jr, hjr⟩ := Fin.exists_succAbove_eq hir.symm
  obtain ⟨jlast, hjlast⟩ := Fin.exists_succAbove_eq hilast.symm
  have hjne : jr ≠ jlast := by
    intro h
    have heq : r.castSucc = Fin.last n := by rw [← hjr, ← hjlast, h]
    exact Fin.castSucc_ne_last r heq
  let v : Fin n → ℝ := fun k ↦
    if k = jr then A r.castSucc (Fin.last n)
    else if k = jlast then -A r.castSucc r.castSucc else 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hjl := congrFun hv0 jlast
    have hjl' : -A r.castSucc r.castSucc = 0 := by
      simpa only [v, hjne.symm, ↓reduceIte, Pi.zero_apply] using hjl
    exact hrr (neg_eq_zero.mp hjl')
  have hv_ker : (A.submatrix i.succAbove i.succAbove) *ᵥ v = 0 := by
    ext k
    simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply]
    have hsum : ∑ l : Fin n, A (i.succAbove k) (i.succAbove l) * v l =
        A (i.succAbove k) r.castSucc * A r.castSucc (Fin.last n) -
          A (i.succAbove k) (Fin.last n) * A r.castSucc r.castSucc := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jr)]
      rw [← Finset.add_sum_erase (Finset.univ.erase jr) _
        (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ jlast⟩)]
      have htail : ∑ l ∈ (Finset.univ.erase jr).erase jlast,
          A (i.succAbove k) (i.succAbove l) * v l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          rcases Finset.mem_erase.mp hl with ⟨hl2, hl1⟩
          have hl1' := (Finset.mem_erase.mp hl1).1
          simp [v, hl1', hl2]
      rw [htail, add_zero]
      simp [v, hjne.symm, hjr, hjlast, sub_eq_add_neg]
    rw [hsum]
    linear_combination -(hdep (i.succAbove k))
  by_contra hdet
  have hunit_sub : IsUnit (A.submatrix i.succAbove i.succAbove) :=
    (isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
  have hinj :=
    (Matrix.mulVec_injective_iff_isUnit (A := A.submatrix i.succAbove i.succAbove)).mpr hunit_sub
  exact hv_ne (hinj (by simpa only [mulVec_zero] using hv_ker))

/-- Remark 2.2 (other pendant vertices): any pendant vertex `p ≠ Fin.last n` of `Γ` satisfies
`p ≠ r.castSucc`, so its principal submatrix `A.submatrix p.succAbove p.succAbove` is singular. -/
theorem other_pendant_principalSubmatrix_singular {n : ℕ} {Γ : SimpleGraph (Fin (n + 1))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n) (hpend : Γ.IsPendant (Fin.last n))
    {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    {p : Fin (n + 1)} (hp : Γ.IsPendant p) (hplast : p ≠ Fin.last n) :
    (A.submatrix p.succAbove p.succAbove).det = 0 := by
  have hpr : p ≠ r.castSucc := by
    intro h
    subst h
    have hdeg1 : Γ.degree r.castSucc = 1 := isPendant_iff.mp hp
    have hdeg_lt : 1 < Γ.degree r.castSucc := one_lt_degree_of_adj_isPendant_last hΓ hpend hn hr
    omega
  exact principalSubmatrix_singular_of_ne hΓ hn hpend hr hSing hA hInt hUnit hpr hplast

/-- Remark 2.2 (permuted matrix `C = P A Pᵀ`): if a permutation `σ : Equiv.Perm (Fin (n + 1))`
moves `Fin.last n` to another pendant vertex `p ≠ Fin.last n`, then the leading `n × n` principal
submatrix of `A.submatrix σ σ` is singular. -/
theorem leadingPrincipal_submatrix_singular_of_isPendant {n : ℕ}
    {Γ : SimpleGraph (Fin (n + 1))} [DecidableRel Γ.Adj] (hΓ : Γ.IsTree) (hn : 2 ≤ n)
    (hpend : Γ.IsPendant (Fin.last n)) {r : Fin n} (hr : Γ.Adj r.castSucc (Fin.last n))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hSing : A.det = 0)
    (hA : A.HasTreeangle Γ) (hInt : ∀ v : Fin (n + 1), 1 < Γ.degree v → A v v ≠ 0)
    (hUnit : IsUnit (leadingPrincipal A))
    {p : Fin (n + 1)} (hp : Γ.IsPendant p) (hplast : p ≠ Fin.last n)
    (σ : Equiv.Perm (Fin (n + 1))) (hσ : σ (Fin.last n) = p) :
    (leadingPrincipal (A.submatrix σ σ)).det = 0 := by
  have hex : ∀ j : Fin n, ∃ k : Fin n, p.succAbove k = σ j.castSucc := fun j ↦
    Fin.exists_succAbove_eq (by rw [← hσ]; exact σ.injective.ne (Fin.castSucc_ne_last j))
  let f : Fin n → Fin n := fun j ↦ (hex j).choose
  have hf_eq : ∀ j : Fin n, p.succAbove (f j) = σ j.castSucc := fun j ↦ (hex j).choose_spec
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have h1 := congrArg p.succAbove h
    rw [hf_eq j₁, hf_eq j₂] at h1
    exact Fin.castSucc_injective n (σ.injective h1)
  let e : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hsub : leadingPrincipal (A.submatrix σ σ) =
      (A.submatrix p.succAbove p.succAbove).submatrix e e := by
    ext i j
    simp [leadingPrincipal_apply, e, hf_eq]
  rw [hsub, det_submatrix_equiv_self e]
  exact other_pendant_principalSubmatrix_singular hΓ hn hpend hr hSing hA hInt hUnit hp hplast

/-- Remark 2.2 (graph isomorphism under conjugation): for any permutation
`σ : Equiv.Perm (Fin (n + 1))`, the associated graph of `(A.submatrix σ σ).pinv` is isomorphic
to `A.pinv.symmSupportGraph`. -/
def supportGraph_pinv_conj_perm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (A.submatrix σ σ).pinv.symmSupportGraph ≃g A.pinv.symmSupportGraph where
  toEquiv := σ
  map_rel_iff' := by
    intro i j
    simp [pinv_submatrix_bijective]

/-- Definitional expansion of `supportGraph_pinv_conj_perm`. -/
theorem supportGraph_pinv_conj_perm_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (supportGraph_pinv_conj_perm A σ).toEquiv = σ := by
  rfl

/-- Evaluation of `supportGraph_pinv_conj_perm`. -/
@[simp]
theorem supportGraph_pinv_conj_perm_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    supportGraph_pinv_conj_perm A σ i = σ i := by
  rfl

/-- Inverse evaluation of `supportGraph_pinv_conj_perm`. -/
@[simp]
theorem supportGraph_pinv_conj_perm_symm_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    (supportGraph_pinv_conj_perm A σ).symm i = σ.symm i := by
  rfl

end Remark22

end Papers.arxiv_2609_25983
