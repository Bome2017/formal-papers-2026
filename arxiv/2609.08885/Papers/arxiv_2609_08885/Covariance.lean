module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "A $(\log n)^{1/4}$ Bound for
   the Komlós Problem", arXiv:2609.08885, https://arxiv.org/abs/2609.08885. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Optimization.Conic.SemidefiniteCone
import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Semidefinite Covariance Feasibility and the Symmetric Unit Direction Law

This module formalizes the semidefinite covariance feasibility theorems, finite centrally symmetric
direction laws, and buffered hypercube step geometry under standard Lean axioms for Ercan's
$(\log n)^{1/4}$ discrepancy bound for the Komlós problem (`arXiv:2609.08885`).

We prove the Bansal–Jiang affine spectral independence covariance theorem unconditionally via
Sion's noncompact–compact minimax theorem on Frobenius symmetric matrix spaces and Fejér
self-duality of the positive semidefinite cone, deduce its finite-row corollary for arbitrary
row counts by block row repetition, construct the spectral centrally symmetric unit direction law
on $2 \cdot \mathrm{rank}(U)$ atoms for any nonzero positive semidefinite matrix $U$, and establish
hypercube preservation and the exact Pythagorean squared-norm identity along orthogonal steps
supported on the buffered alive coordinate set.

## Main declarations

* `Papers.arxiv_2609_08885.diagMat`, `Papers.arxiv_2609_08885.le_smul_diagMat_iff`,
  `Papers.arxiv_2609_08885.conj_le_smul_diagMat_iff`,
  `Papers.arxiv_2609_08885.posSemidef_mulVec_eq_zero_iff`: diagonal projection $\mathrm{diag}(M)$
  and quadratic-form characterizations of coordinate and affine spectral independence.
* `Papers.arxiv_2609_08885.bansal_jiang_source`,
  `Papers.arxiv_2609_08885.exists_posSemidef_finite_row`: unconditional Bansal–Jiang covariance
  theorem ($r_s \ge 1$) and finite-row covariance feasibility theorem for arbitrary row counts.
* `Papers.arxiv_2609_08885.DirectionLaw`, `Papers.arxiv_2609_08885.IsSymmetricUnitLaw`,
  `Papers.arxiv_2609_08885.exists_directionLaw`,
  `Papers.arxiv_2609_08885.finTwoDirectionLaw_isSymmetricUnitLaw`: finite centrally symmetric
  unit direction laws realizing $Q = U / \mathrm{Tr}(U)$ on $2 \cdot \mathrm{rank}(U)$ unit atoms.
* `Papers.arxiv_2609_08885.aliveSet`, `Papers.arxiv_2609_08885.step_mem_cube_and_norm_sq`:
  buffered alive coordinate set $V = \{j : |x(j)| < 1 - \gamma\}$, cube preservation, permanent
  freezing outside $V$, and squared-norm increment $\lVert x + \gamma v \rVert_2^2 = \lVert x
  \rVert_2^2 + \gamma^2$.

## Source correspondence

Anchored to `sections/covariance.tex`:

* Spectral independence quadratic forms (`sections/covariance.tex:2-18`): `diagMat`,
  `le_smul_diagMat_iff`, `conj_le_smul_diagMat_iff`, `posSemidef_mulVec_eq_zero_iff`.
* `\label{thm:source}` (`sections/covariance.tex:20-37`): `bansal_jiang_source`.
* `\label{cor:finite-row}` (`sections/covariance.tex:43-58`): `exists_posSemidef_finite_row`.
* `\label{lem:direction-law}` (`sections/covariance.tex:91-109`): `DirectionLaw`,
  `IsSymmetricUnitLaw`, `exists_directionLaw`, `finTwoDirectionLaw_isSymmetricUnitLaw`.
* `\label{lem:clock}` (`sections/covariance.tex:116-131`): `aliveSet`, `step_mem_cube_and_norm_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2609_08885

/-! ### Diagonal matrix projection and Loewner quadratic-form characterizations -/

/-- The diagonal matrix $\mathrm{diag}(M)$ sharing the diagonal entries of $M \in \mathbb{R}^{J
\times J}$ and vanishing off the diagonal. -/
def diagMat {J : Type*} [DecidableEq J] (M : Matrix J J ℝ) : Matrix J J ℝ :=
  Matrix.diagonal M.diag

/-- Definitional formula for `diagMat` as `Matrix.diagonal M.diag`. -/
lemma diagMat_def {J : Type*} [DecidableEq J] (M : Matrix J J ℝ) :
    diagMat M = Matrix.diagonal M.diag := rfl

/-- Diagonal entry `(j, j)` of `diagMat M` equals `M j j`. -/
@[simp, grind =]
lemma diagMat_apply_self {J : Type*} [DecidableEq J] (M : Matrix J J ℝ) (j : J) :
    diagMat M j j = M j j := by simp [diagMat]

/-- Off-diagonal entry `(i, j)` (`i ≠ j`) of `diagMat M` vanishes. -/
@[simp, grind =]
lemma diagMat_apply_of_ne {J : Type*} [DecidableEq J] (M : Matrix J J ℝ) {i j : J} (hij : i ≠ j) :
    diagMat M i j = 0 := by simp [diagMat, hij]

/-- `diagMat M` equals its own transpose. -/
@[simp]
lemma diagMat_transpose {J : Type*} [DecidableEq J] (M : Matrix J J ℝ) :
    (diagMat M)ᵀ = diagMat M := by simp [diagMat]

/-- `diagMat M` is symmetric for every matrix `M`. -/
theorem isSymm_diagMat {J : Type*} [DecidableEq J] (M : Matrix J J ℝ) : (diagMat M).IsSymm :=
  diagMat_transpose M

/-- `diagMat M` is Hermitian over `ℝ` for every matrix `M`. -/
theorem isHermitian_diagMat {J : Type*} [DecidableEq J] (M : Matrix J J ℝ) :
    (diagMat M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_diagMat M)

/-- If `M` is positive semidefinite, then `diagMat M` is positive semidefinite. -/
theorem posSemidef_diagMat_of_posSemidef {J : Type*} [DecidableEq J] {M : Matrix J J ℝ}
    (hM : M.PosSemidef) : (diagMat M).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ hM.diag_nonneg

/-- Trace of `A * diagMat M` equals `∑ j, A j j * M j j`. -/
theorem trace_mul_diagMat {J : Type*} [Fintype J] [DecidableEq J] (A M : Matrix J J ℝ) :
    (A * diagMat M).trace = ∑ j : J, A j j * M j j := by simp [diagMat, Matrix.trace]

/-- Trace of `diagMat M * A` equals `∑ j, M j j * A j j`. -/
theorem trace_diagMat_mul {J : Type*} [Fintype J] [DecidableEq J] (M A : Matrix J J ℝ) :
    (diagMat M * A).trace = ∑ j : J, M j j * A j j := by simp [diagMat, Matrix.trace]

/-- Quadratic form of `diagMat M` on `z : J → ℝ` equals `∑ j, z j ^ 2 * M j j`. -/
theorem dotProduct_diagMat_mulVec {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℝ) (z : J → ℝ) :
    z ⬝ᵥ (diagMat M *ᵥ z) = ∑ j : J, z j ^ 2 * M j j := by
  simp only [diagMat, Matrix.mulVec_diagonal, dotProduct, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic-form characterization of coordinate spectral independence: for symmetric $Q$,
$Q \preceq \eta \mathrm{diag}(Q)$ iff $a^{\mathsf T} Q a \le \eta \sum_j a(j)^2 Q(j, j)$ for all
$a \in \mathbb{R}^J$. -/
theorem le_smul_diagMat_iff {J : Type*} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℝ} (hQ : Q.IsSymm) {η : ℝ} :
    Q ≤ η • diagMat Q ↔ ∀ a : J → ℝ, a ⬝ᵥ (Q *ᵥ a) ≤ η * ∑ j : J, a j ^ 2 * Q j j := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (η • diagMat Q - Q).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (((isSymm_diagMat Q).smul η).sub hQ)
  refine ⟨fun ⟨_, h⟩ a ↦ ?_, fun h ↦ ⟨hHerm, fun a ↦ ?_⟩⟩
  · simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_diagMat_mulVec, smul_eq_mul, sub_nonneg] using h a
  · simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_diagMat_mulVec, smul_eq_mul, sub_nonneg] using h a

/-- Quadratic-form characterization of affine spectral independence: for symmetric $Q$ and
$E \in \mathbb{R}^{R \times J}$, $E Q E^{\mathsf T} \preceq \alpha \mathrm{diag}(E Q E^{\mathsf T})$
iff $(E^{\mathsf T} z)^{\mathsf T} Q (E^{\mathsf T} z) \le \alpha \sum_a z_a^2 (E_a^{\mathsf T} Q
E_a)$ for all $z \in \mathbb{R}^R$. -/
theorem conj_le_smul_diagMat_iff {J R : Type*} [Fintype J] [Fintype R] [DecidableEq R]
    {Q : Matrix J J ℝ} (hQ : Q.IsSymm) (E : Matrix R J ℝ) {α : ℝ} :
    E * Q * Eᵀ ≤ α • diagMat (E * Q * Eᵀ) ↔
      ∀ z : R → ℝ,
        (Eᵀ *ᵥ z) ⬝ᵥ (Q *ᵥ (Eᵀ *ᵥ z)) ≤ α * ∑ a : R, z a ^ 2 * ((E a) ⬝ᵥ (Q *ᵥ E a)) := by
  have hSymm : (E * Q * Eᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hQ.eq, Matrix.mul_assoc]
  rw [le_smul_diagMat_iff hSymm]
  have hquad : ∀ z : R → ℝ, z ⬝ᵥ ((E * Q * Eᵀ) *ᵥ z) = (Eᵀ *ᵥ z) ⬝ᵥ (Q *ᵥ (Eᵀ *ᵥ z)) := fun z ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hdiag : ∀ a : R, (E * Q * Eᵀ) a a = (E a) ⬝ᵥ (Q *ᵥ E a) := fun a ↦ by
    calc (E * Q * Eᵀ) a a
      _ = ∑ j : J, ∑ k : J, E a k * (Q k j * E a j) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ k : J, E a k * ∑ j : J, Q k j * E a j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (E a) ⬝ᵥ (Q *ᵥ E a) := rfl
  refine forall_congr' fun z ↦ ?_
  rw [hquad z]; simp_rw [hdiag]

/-- For a positive semidefinite real matrix $U$, $w^{\mathsf T} U w = 0$ iff $U w = 0$. -/
theorem posSemidef_mulVec_eq_zero_iff {J : Type*} [Fintype J] {U : Matrix J J ℝ}
    (hU : U.PosSemidef) (w : J → ℝ) :
    w ⬝ᵥ (U *ᵥ w) = 0 ↔ U *ᵥ w = 0 := by
  simpa only [star_trivial] using hU.dotProduct_mulVec_zero_iff (x := w)

/-! ### Spectral eigenvalue-counting and Sion minimax proof of the covariance theorems -/

private def diagMatLin (I : Type*) [DecidableEq I] : Matrix I I ℝ →ₗ[ℝ] Matrix I I ℝ where
  toFun := diagMat
  map_add' A B := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' c A := by ext i j; by_cases h : i = j <;> simp [h]

private lemma trace_sub_smul_diagMat_vecMulVec {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} (X : Matrix I I ℝ) (β : ℝ) (v : Fin m → (I → ℝ)) :
    (X * ((∑ r : Fin m, Matrix.vecMulVec (v r) (v r)) -
      β • diagMat (∑ r : Fin m, Matrix.vecMulVec (v r) (v r)))).trace =
      ∑ r : Fin m, (v r) ⬝ᵥ ((X - β • diagMat X) *ᵥ (v r)) := by
  have htr : (X * ((∑ r : Fin m, Matrix.vecMulVec (v r) (v r)) -
      β • diagMat (∑ r : Fin m, Matrix.vecMulVec (v r) (v r)))).trace =
      ((X - β • diagMat X) * ∑ r : Fin m, Matrix.vecMulVec (v r) (v r)).trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      trace_mul_diagMat, trace_diagMat_mul]
  rw [htr, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma posSemidef_apply_eq_zero_of_diag_eq_zero {I : Type*} [Finite I]
    {A : Matrix I I ℝ} (hA : A.PosSemidef) {i : I} (hi : A i i = 0) (j : I) :
    A i j = 0 ∧ A j i = 0 := by
  classical
  have := Fintype.ofFinite I
  have hSymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hquad : Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single i (1 : ℝ)) = 0 := by
    rw [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply, hi]
  have hcol : A *ᵥ Pi.single i 1 = 0 := (posSemidef_mulVec_eq_zero_iff hA _).mp hquad
  have hji : A j i = 0 := by
    have hj := congrFun hcol j
    rwa [Matrix.mulVec_single_one, Matrix.col_apply] at hj
  have hij : A i j = A j i := (hSymm.apply i j).symm
  exact ⟨hij.trans hji, hji⟩

private lemma posSemidef_abs_apply_le_of_diag_le_one {I : Type*} [Finite I]
    {U : Matrix I I ℝ} (hU : U.PosSemidef) (hdiag : ∀ i : I, U i i ≤ 1) (i j : I) :
    |U i j| ≤ 1 := by
  classical
  have := Fintype.ofFinite I
  by_cases hij : i = j
  · subst hij; rw [abs_of_nonneg hU.diag_nonneg]; exact hdiag i
  · have hSymm : U.IsSymm := Matrix.isHermitian_iff_isSymm.mp hU.isHermitian
    have hji : U j i = U i j := hSymm.apply i j
    have hpos : 0 ≤ (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
        (U *ᵥ (Pi.single i (1 : ℝ) + Pi.single j 1)) := by
      simpa only [star_trivial] using hU.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
    have hneg : 0 ≤ (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
        (U *ᵥ (Pi.single i (1 : ℝ) - Pi.single j 1)) := by
      simpa only [star_trivial] using hU.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
    rw [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
      dotProduct_add, add_dotProduct, add_dotProduct, single_dotProduct,
      single_dotProduct, single_dotProduct, single_dotProduct] at hpos
    rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
      dotProduct_sub, sub_dotProduct, sub_dotProduct, single_dotProduct,
      single_dotProduct, single_dotProduct, single_dotProduct] at hneg
    simp only [one_mul, Matrix.col_apply, hji] at hpos hneg
    exact abs_le.mpr ⟨by linarith [hdiag i, hdiag j], by linarith [hdiag i, hdiag j]⟩

private lemma exists_submodule_finrank_le_and_sub_smul_diagMat_nonpos
    {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosSemidef) {β : ℝ} (hβ : 0 < β) :
    ∃ V : Submodule ℝ (I → ℝ),
      (Module.finrank ℝ V : ℝ) ≤ (Fintype.card I : ℝ) / β ∧
      ((1 ≤ Fintype.card I) → (Module.finrank ℝ V : ℝ) < (Fintype.card I : ℝ) / β) ∧
      ∀ z : I → ℝ, (∀ v ∈ V, v ⬝ᵥ z = 0) → z ⬝ᵥ ((A - β • diagMat A) *ᵥ z) ≤ 0 := by
  let d : I → ℝ := fun i ↦ if 0 < A i i then (√(A i i))⁻¹ else 0
  let t : I → ℝ := fun i ↦ √(A i i)
  let D : Matrix I I ℝ := Matrix.diagonal d
  let T : Matrix I I ℝ := Matrix.diagonal t
  let Atil : Matrix I I ℝ := D * A * D
  have hD_tr : Dᵀ = D := Matrix.diagonal_transpose d
  have hT_tr : Tᵀ = T := Matrix.diagonal_transpose t
  have hAtil_psd : Atil.PosSemidef := by
    simpa only [Atil, Matrix.conjTranspose_eq_transpose_of_trivial, hD_tr] using
      hA.conjTranspose_mul_mul_same D
  have hAtil : Atil.IsHermitian := hAtil_psd.isHermitian
  have hdt : ∀ i : I, 0 < A i i → t i * d i = 1 := fun i hi ↦ by
    simp [t, d, hi, mul_inv_cancel₀ (Real.sqrt_pos.mpr hi).ne']
  have hTAtilT : T * Atil * T = A := by
    ext i j
    have hentry : (T * Atil * T) i j = t i * (d i * A i j * d j) * t j := by
      simp only [Atil, T, D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hentry]
    rcases eq_or_lt_of_le (hA.diag_nonneg (i := i)) with hi0 | hipos
    · simp [(posSemidef_apply_eq_zero_of_diag_eq_zero hA hi0.symm j).1]
    · rcases eq_or_lt_of_le (hA.diag_nonneg (i := j)) with hj0 | hjpos
      · simp [(posSemidef_apply_eq_zero_of_diag_eq_zero hA hj0.symm i).2]
      · calc t i * (d i * A i j * d j) * t j
          _ = (t i * d i) * (t j * d j) * A i j := by ring
          _ = A i j := by rw [hdt i hipos, hdt j hjpos, one_mul, one_mul]
  have hTT : T * (1 : Matrix I I ℝ) * T = diagMat A := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [T, t, diagMat, Real.mul_self_sqrt hA.diag_nonneg]
    · simp [T, diagMat, hij]
  have hAtil_diag_le : ∀ i : I, Atil i i ≤ 1 := fun i ↦ by
    have hentry : Atil i i = d i * A i i * d i := by
      simp [Atil, D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hentry]
    by_cases hi : 0 < A i i
    · have hne : √(A i i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
      have hs : A i i = √(A i i) * √(A i i) := (Real.mul_self_sqrt hi.le).symm
      have h1 : d i * A i i * d i = 1 := by
        calc d i * A i i * d i
          _ = (√(A i i))⁻¹ * (√(A i i) * √(A i i)) * (√(A i i))⁻¹ := by
              rw [hs]; simp [d, hi]
          _ = ((√(A i i))⁻¹ * √(A i i)) * (√(A i i) * (√(A i i))⁻¹) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, mul_one]
      linarith
    · simp [d, hi]
  have hAtil_trace_le : Atil.trace ≤ (Fintype.card I : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ hAtil_diag_le i).trans_eq (by simp)
  let b := hAtil.eigenvectorBasis
  let ev := hAtil.eigenvalues
  have hev_nonneg : ∀ k : I, 0 ≤ ev k := fun k ↦ hAtil_psd.eigenvalues_nonneg k
  have hev_sum : ∑ k : I, ev k = Atil.trace := by simpa using hAtil.trace_eq_sum_eigenvalues.symm
  let P : Finset I := Finset.univ.filter (fun k ↦ β < ev k)
  let W_plus : Submodule ℝ (I → ℝ) := Submodule.span ℝ ((fun k ↦ (b k).ofLp) '' (P : Set I))
  let V_plus : Submodule ℝ (I → ℝ) := W_plus.map T.toLin'
  have hdim_V_nat : Module.finrank ℝ V_plus ≤ P.card := by
    refine (Submodule.finrank_map_le T.toLin' W_plus).trans ?_
    refine (finrank_span_le_card _).trans ?_
    have heq : (((fun k ↦ (b k).ofLp) '' (P : Set I)).toFinset) =
        P.image (fun k ↦ (b k).ofLp) := by ext v; simp
    rw [heq]; exact Finset.card_image_le
  have hsum_P_le : ∑ k ∈ P, ev k ≤ (Fintype.card I : ℝ) :=
    (Finset.sum_le_univ_sum_of_nonneg hev_nonneg).trans (hev_sum.trans_le hAtil_trace_le)
  have hP_card_le : (P.card : ℝ) ≤ (Fintype.card I : ℝ) / β := by
    rw [le_div_iff₀ hβ]
    calc (P.card : ℝ) * β = ∑ _ ∈ P, β := by simp
      _ ≤ ∑ k ∈ P, ev k := Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2.le
      _ ≤ (Fintype.card I : ℝ) := hsum_P_le
  have hdim_V_le : (Module.finrank ℝ V_plus : ℝ) ≤ (Fintype.card I : ℝ) / β :=
    (Nat.cast_le.mpr hdim_V_nat).trans hP_card_le
  have hdim_V_lt : (1 ≤ Fintype.card I) →
      (Module.finrank ℝ V_plus : ℝ) < (Fintype.card I : ℝ) / β := fun hI ↦ by
    refine (Nat.cast_le.mpr hdim_V_nat).trans_lt ((lt_div_iff₀ hβ).mpr ?_)
    rcases P.eq_empty_or_nonempty with hPe | hPne
    · simp [hPe, Nat.lt_of_lt_of_le Nat.zero_lt_one hI]
    · calc (P.card : ℝ) * β = ∑ _ ∈ P, β := by simp
        _ < ∑ k ∈ P, ev k :=
            Finset.sum_lt_sum_of_nonempty hPne fun k hk ↦ (Finset.mem_filter.mp hk).2
        _ ≤ (Fintype.card I : ℝ) := hsum_P_le
  refine ⟨V_plus, hdim_V_le, hdim_V_lt, fun z hz ↦ ?_⟩
  have hTz_vec : z ᵥ* T = T *ᵥ z := by
    calc z ᵥ* T = Tᵀ *ᵥ z := (Matrix.mulVec_transpose T z).symm
      _ = T *ᵥ z := by rw [hT_tr]
  have hquad_T : z ⬝ᵥ ((A - β • diagMat A) *ᵥ z) =
      (T *ᵥ z) ⬝ᵥ ((Atil - β • (1 : Matrix I I ℝ)) *ᵥ (T *ᵥ z)) := by
    have hmat : A - β • diagMat A = T * (Atil - β • (1 : Matrix I I ℝ)) * T := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hTAtilT, Matrix.mul_smul, Matrix.smul_mul, hTT]
    rw [hmat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hTz_vec]
  rw [hquad_T]
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 (T *ᵥ z)
  have hy_orth : ∀ k ∈ P, inner ℝ (b k) y = 0 := fun k hk ↦ by
    have hz0 : (T *ᵥ (b k).ofLp) ⬝ᵥ z = 0 :=
      hz _ ⟨(b k).ofLp, Submodule.subset_span ⟨k, hk, rfl⟩, Matrix.toLin'_apply T (b k).ofLp⟩
    have hsym : inner ℝ (b k) y = (T *ᵥ (b k).ofLp) ⬝ᵥ z := by
      have hip : inner ℝ (b k) y = (b k).ofLp ⬝ᵥ (T *ᵥ z) := by
        rw [PiLp.inner_apply, dotProduct]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hvec_bk : (b k).ofLp ᵥ* T = T *ᵥ (b k).ofLp := by
        calc (b k).ofLp ᵥ* T = Tᵀ *ᵥ (b k).ofLp := (Matrix.mulVec_transpose T _).symm
          _ = T *ᵥ (b k).ofLp := by rw [hT_tr]
      rw [hip, Matrix.dotProduct_mulVec, hvec_bk]
    exact hsym.trans hz0
  have hy_decomp : y = ∑ k : I, inner ℝ (b k) y • b k := (b.sum_repr' y).symm
  have hnorm_y : (T *ᵥ z) ⬝ᵥ (T *ᵥ z) = ∑ k : I, (inner ℝ (b k) y) ^ 2 := by
    have h1 : (T *ᵥ z) ⬝ᵥ (T *ᵥ z) = inner ℝ y y := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [h1]
    nth_rw 1 [hy_decomp]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, sq]
  have hAtil_y : (T *ᵥ z) ⬝ᵥ (Atil *ᵥ (T *ᵥ z)) = ∑ k : I, ev k * (inner ℝ (b k) y) ^ 2 := by
    have hvec_eq : T *ᵥ z = ∑ k : I, inner ℝ (b k) y • (b k).ofLp := by
      simpa only [y, WithLp.ofLp_toLp, WithLp.ofLp_sum, WithLp.ofLp_smul] using
        congrArg WithLp.ofLp hy_decomp
    have hmul : Atil *ᵥ (T *ᵥ z) = ∑ k : I, (ev k * inner ℝ (b k) y) • (b k).ofLp := by
      conv_lhs => rw [hvec_eq]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, hAtil.mulVec_eigenvectorBasis k, smul_smul, mul_comm]
    rw [hmul, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner_k : (T *ᵥ z) ⬝ᵥ (b k).ofLp = inner ℝ (b k) y := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [dotProduct_smul, smul_eq_mul, hinner_k]; ring
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hAtil_y, hnorm_y, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  by_cases hk : k ∈ P
  · simp [hy_orth k hk]
  · have hle : ev k ≤ β := not_lt.mp fun hlt ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
    nlinarith [sq_nonneg (inner ℝ (b k) y)]

private lemma finrank_iSup_le_sum {K E ι : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype ι] (V : ι → Submodule K E) :
    Module.finrank K ↥(⨆ i, V i) ≤ ∑ i : ι, Module.finrank K (V i) := by
  classical
  have hfin : ∀ s : Finset ι, Module.finrank K ↥(s.sup V) ≤ ∑ i ∈ s, Module.finrank K (V i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      have h := Submodule.finrank_sup_add_finrank_inf_eq (V a) (s.sup V)
      exact (by omega : Module.finrank K ↥(V a ⊔ s.sup V) ≤
        Module.finrank K (V a) + Module.finrank K ↥(s.sup V)).trans (Nat.add_le_add_left ih _)
  have heq : (⨆ i, V i) = Finset.univ.sup V := by simpa using (Finset.sup_univ_eq_iSup V).symm
  rw [heq]; exact hfin Finset.univ

private theorem exists_posSemidef_finite_row_core
    {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
    {R : S → Type*} [∀ s, Fintype (R s)] [∀ s, DecidableEq (R s)]
    (hJ : 1 ≤ Fintype.card J)
    (W : Submodule ℝ (J → ℝ)) {η₀ κ : ℝ} {α : S → ℝ}
    (E : ∀ s : S, Matrix (R s) J ℝ)
    (hη₀_pos : 0 < η₀) (hα_pos : ∀ s : S, 0 < α s)
    (hbudget : (Module.finrank ℝ W : ℝ) + η₀ * (Fintype.card J : ℝ) +
      κ * (Fintype.card J : ℝ) + ∑ s : S, (Fintype.card (R s) : ℝ) / α s ≤
      (Fintype.card J : ℝ)) :
    ∃ U : Matrix J J ℝ,
      U.PosSemidef ∧
      (∀ w ∈ W, U *ᵥ w = 0) ∧
      (∀ j : J, U j j ≤ 1) ∧
      κ * (Fintype.card J : ℝ) ≤ U.trace ∧
      U ≤ η₀⁻¹ • diagMat U ∧
      ∀ s : S, E s * U * (E s)ᵀ ≤ α s • diagMat (E s * U * (E s)ᵀ) := by
  let E_space := Matrix.SymmFrobenius J × (∀ s : S, Matrix.SymmFrobenius (R s))
  let F_space := Matrix.SymmFrobenius J
  let X_set : Set E_space :=
    {x | x.1 ∈ ProperCone.psdCone J ∧ ∀ s : S, x.2 s ∈ ProperCone.psdCone (R s)}
  let Y_set : Set F_space :=
    {U | U ∈ ProperCone.psdCone J ∧ (∀ w ∈ W, U.toMatrix *ᵥ w = 0) ∧
      (∀ j : J, U.toMatrix j j ≤ 1) ∧ κ * (Fintype.card J : ℝ) ≤ U.toMatrix.trace}
  let L : E_space → F_space → ℝ := fun x U ↦
    -(x.1.toMatrix * (U.toMatrix - η₀⁻¹ • diagMat U.toMatrix)).trace -
      ∑ s : S, ((x.2 s).toMatrix *
        (E s * U.toMatrix * (E s)ᵀ - α s • diagMat (E s * U.toMatrix * (E s)ᵀ))).trace
  have hX_conv : Convex ℝ X_set := fun x hx y hy a b ha hb hab ↦
    ⟨(ProperCone.psdCone J).convex hx.1 hy.1 ha hb hab,
      fun s ↦ (ProperCone.psdCone (R s)).convex (hx.2 s) (hy.2 s) ha hb hab⟩
  have hY_conv : Convex ℝ Y_set := by
    intro U₁ hU₁ U₂ hU₂ a b ha hb hab
    refine ⟨(ProperCone.psdCone J).convex hU₁.1 hU₂.1 ha hb hab, fun w hw ↦ ?_, fun j ↦ ?_, ?_⟩
    · simp [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, hU₁.2.1 w hw, hU₂.2.1 w hw]
    · simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc a * U₁.toMatrix j j + b * U₂.toMatrix j j
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hU₁.2.2.1 j) ha)
              (mul_le_mul_of_nonneg_left (hU₂.2.2.1 j) hb)
        _ = 1 := by linarith
    · simp only [map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      calc κ * (Fintype.card J : ℝ)
        _ = (a + b) * (κ * (Fintype.card J : ℝ)) := by rw [hab, one_mul]
        _ = a * (κ * (Fintype.card J : ℝ)) + b * (κ * (Fintype.card J : ℝ)) := add_mul _ _ _
        _ ≤ a * U₁.toMatrix.trace + b * U₂.toMatrix.trace :=
            add_le_add (mul_le_mul_of_nonneg_left hU₁.2.2.2 ha)
              (mul_le_mul_of_nonneg_left hU₂.2.2.2 hb)
  have hY_closed : IsClosed Y_set := by
    have hc2 : IsClosed {U : F_space | ∀ w ∈ W, U.toMatrix *ᵥ w = 0} := by
      have heq : {U : F_space | ∀ w ∈ W, U.toMatrix *ᵥ w = 0} =
          ⋂ w ∈ (W : Set (J → ℝ)), {U : F_space | U.toMatrix *ᵥ w = 0} := by ext U; simp
      rw [heq]
      refine isClosed_biInter fun w _ ↦ isClosed_eq (continuous_pi fun i ↦ ?_) continuous_const
      exact continuous_finsetSum _ fun j _ ↦
        (Matrix.SymmFrobenius.continuous_toMatrix_apply i j).mul continuous_const
    have hc3 : IsClosed {U : F_space | ∀ j : J, U.toMatrix j j ≤ 1} := by
      have heq : {U : F_space | ∀ j : J, U.toMatrix j j ≤ 1} =
          ⋂ j : J, {U : F_space | U.toMatrix j j ≤ 1} := by ext U; simp
      rw [heq]
      exact isClosed_iInter fun j ↦
        isClosed_le (Matrix.SymmFrobenius.continuous_toMatrix_apply j j) continuous_const
    have hc4 : IsClosed {U : F_space | κ * (Fintype.card J : ℝ) ≤ U.toMatrix.trace} :=
      isClosed_le continuous_const
        (continuous_finsetSum _ fun j _ ↦ Matrix.SymmFrobenius.continuous_toMatrix_apply j j)
    exact (ProperCone.psdCone J).isClosed.inter (hc2.inter (hc3.inter hc4))
  have hY_bdd : Bornology.IsBounded Y_set := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : F_space)]
    refine ⟨(Fintype.card J : ℝ), fun U hU ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖U‖ ^ 2 ≤ (Fintype.card J : ℝ) ^ 2 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
      calc ∑ i : J, ∑ j : J, U.toMatrix i j ^ 2
        _ ≤ ∑ _i : J, ∑ _j : J, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
                (posSemidef_abs_apply_le_of_diag_le_one hU.1 hU.2.2.1 i j) 2
        _ = (Fintype.card J : ℝ) ^ 2 := by simp [sq]
    nlinarith [norm_nonneg U, (Nat.cast_nonneg (Fintype.card J) : (0 : ℝ) ≤ Fintype.card J)]
  have hY_comp : IsCompact Y_set := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hY_closed, hY_bdd⟩
  have hL_x_lin : ∀ U : F_space, ∃ f : E_space →ₗ[ℝ] ℝ, ∀ x : E_space, L x U = f x := fun U ↦ by
    let M₀ : Matrix J J ℝ := U.toMatrix - η₀⁻¹ • diagMat U.toMatrix
    let Ms : ∀ s : S, Matrix (R s) (R s) ℝ := fun s ↦
      E s * U.toMatrix * (E s)ᵀ - α s • diagMat (E s * U.toMatrix * (E s)ᵀ)
    refine ⟨{
      toFun := fun x ↦ -(x.1.toMatrix * M₀).trace - ∑ s : S, ((x.2 s).toMatrix * Ms s).trace
      map_add' := fun x y ↦ by
        have h1 : (x + y).1.toMatrix = x.1.toMatrix + y.1.toMatrix := map_add _ x.1 y.1
        have h2 : ∀ s : S, ((x + y).2 s).toMatrix = (x.2 s).toMatrix + (y.2 s).toMatrix :=
          fun s ↦ map_add _ (x.2 s) (y.2 s)
        have hsum : ∑ s : S, (((x + y).2 s).toMatrix * Ms s).trace =
            (∑ s : S, ((x.2 s).toMatrix * Ms s).trace) +
              ∑ s : S, ((y.2 s).toMatrix * Ms s).trace := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ by
            rw [h2 s, Matrix.add_mul, Matrix.trace_add]
        rw [h1, Matrix.add_mul, Matrix.trace_add, hsum]; ring
      map_smul' := fun c x ↦ by
        have h1 : (c • x).1.toMatrix = c • x.1.toMatrix := map_smul _ c x.1
        have h2 : ∀ s : S, ((c • x).2 s).toMatrix = c • (x.2 s).toMatrix :=
          fun s ↦ map_smul _ c (x.2 s)
        have hsum : ∑ s : S, (((c • x).2 s).toMatrix * Ms s).trace =
            c * ∑ s : S, ((x.2 s).toMatrix * Ms s).trace := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by
            rw [h2 s, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [h1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hsum, RingHom.id_apply]; ring
    }, fun _ ↦ rfl⟩
  have hL_y_lin : ∀ x : E_space, ∃ g : F_space →ₗ[ℝ] ℝ, ∀ U : F_space, L x U = g U := fun x ↦ by
    refine ⟨{
      toFun := fun U ↦ L x U
      map_add' := fun U₁ U₂ ↦ by
        have hd0 : (U₁ + U₂).toMatrix - η₀⁻¹ • diagMat (U₁ + U₂).toMatrix =
            (U₁.toMatrix - η₀⁻¹ • diagMat U₁.toMatrix) +
              (U₂.toMatrix - η₀⁻¹ • diagMat U₂.toMatrix) := by
          have hd : diagMat (U₁.toMatrix + U₂.toMatrix) =
              diagMat U₁.toMatrix + diagMat U₂.toMatrix :=
            (diagMatLin J).map_add U₁.toMatrix U₂.toMatrix
          rw [map_add, hd, smul_add, add_sub_add_comm]
        have hsum : ∑ s : S, ((x.2 s).toMatrix *
            (E s * (U₁ + U₂).toMatrix * (E s)ᵀ -
              α s • diagMat (E s * (U₁ + U₂).toMatrix * (E s)ᵀ))).trace =
            (∑ s : S, ((x.2 s).toMatrix *
              (E s * U₁.toMatrix * (E s)ᵀ - α s • diagMat (E s * U₁.toMatrix * (E s)ᵀ))).trace) +
            ∑ s : S, ((x.2 s).toMatrix *
              (E s * U₂.toMatrix * (E s)ᵀ - α s • diagMat (E s * U₂.toMatrix * (E s)ᵀ))).trace := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hds : diagMat (E s * (U₁ + U₂).toMatrix * (E s)ᵀ) =
              diagMat (E s * U₁.toMatrix * (E s)ᵀ) + diagMat (E s * U₂.toMatrix * (E s)ᵀ) := by
            rw [map_add, Matrix.mul_add, Matrix.add_mul]
            exact (diagMatLin (R s)).map_add _ _
          rw [hds, map_add, Matrix.mul_add, Matrix.add_mul, smul_add, add_sub_add_comm,
            Matrix.mul_add, Matrix.trace_add]
        dsimp only [L]
        rw [hd0, Matrix.mul_add, Matrix.trace_add, hsum]; ring
      map_smul' := fun c U ↦ by
        have hd0 : (c • U).toMatrix - η₀⁻¹ • diagMat (c • U).toMatrix =
            c • (U.toMatrix - η₀⁻¹ • diagMat U.toMatrix) := by
          have hd : diagMat (c • U.toMatrix) = c • diagMat U.toMatrix :=
            (diagMatLin J).map_smul c U.toMatrix
          rw [map_smul, hd, smul_comm η₀⁻¹ c, ← smul_sub]
        have hsum : ∑ s : S, ((x.2 s).toMatrix *
            (E s * (c • U).toMatrix * (E s)ᵀ -
              α s • diagMat (E s * (c • U).toMatrix * (E s)ᵀ))).trace =
            c * ∑ s : S, ((x.2 s).toMatrix *
              (E s * U.toMatrix * (E s)ᵀ - α s • diagMat (E s * U.toMatrix * (E s)ᵀ))).trace := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hds : diagMat (E s * (c • U).toMatrix * (E s)ᵀ) =
              c • diagMat (E s * U.toMatrix * (E s)ᵀ) := by
            rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]
            exact (diagMatLin (R s)).map_smul c _
          rw [hds, map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_comm (α s) c, ← smul_sub,
            Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        dsimp only [L]
        rw [hd0, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hsum, RingHom.id_apply]; ring
    }, fun _ ↦ rfl⟩
  have hfeas : ∀ x ∈ X_set, ∃ U ∈ Y_set, 0 ≤ L x U := by
    intro x hx
    obtain ⟨V₀, _, hV₀_lt, hV₀_quad⟩ :=
      exists_submodule_finrank_le_and_sub_smul_diagMat_nonpos x.1.toMatrix hx.1
        (inv_pos.mpr hη₀_pos)
    have hV₀_strict : (Module.finrank ℝ V₀ : ℝ) < η₀ * (Fintype.card J : ℝ) := by
      have h := hV₀_lt hJ; rwa [div_inv_eq_mul, mul_comm] at h
    have hVs_ex : ∀ s : S, ∃ Vs : Submodule ℝ (R s → ℝ),
        (Module.finrank ℝ Vs : ℝ) ≤ (Fintype.card (R s) : ℝ) / α s ∧
        ∀ z : R s → ℝ, (∀ v ∈ Vs, v ⬝ᵥ z = 0) →
          z ⬝ᵥ (((x.2 s).toMatrix - α s • diagMat (x.2 s).toMatrix) *ᵥ z) ≤ 0 := fun s ↦ by
      obtain ⟨Vs, hVs_le, _, hVs_quad⟩ :=
        exists_submodule_finrank_le_and_sub_smul_diagMat_nonpos (x.2 s).toMatrix (hx.2 s) (hα_pos s)
      exact ⟨Vs, hVs_le, hVs_quad⟩
    choose Vs hVs_le hVs_quad using hVs_ex
    let eJ : (J → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ J := (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm
    let W_euc : Submodule ℝ (EuclideanSpace ℝ J) := W.map eJ.toLinearMap
    let V₀_euc : Submodule ℝ (EuclideanSpace ℝ J) := V₀.map eJ.toLinearMap
    let Vs_euc : S → Submodule ℝ (EuclideanSpace ℝ J) := fun s ↦
      ((Vs s).map (E s)ᵀ.toLin').map eJ.toLinearMap
    let V_bad : Submodule ℝ (EuclideanSpace ℝ J) := W_euc ⊔ V₀_euc ⊔ (⨆ s : S, Vs_euc s)
    have hdim_bad_nat : Module.finrank ℝ V_bad ≤
        Module.finrank ℝ W + Module.finrank ℝ V₀ + ∑ s : S, Module.finrank ℝ (Vs s) := by
      have hW_eq : Module.finrank ℝ W_euc = Module.finrank ℝ W := eJ.finrank_map_eq W
      have hV₀_eq : Module.finrank ℝ V₀_euc = Module.finrank ℝ V₀ := eJ.finrank_map_eq V₀
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W_euc ⊔ V₀_euc) (⨆ s : S, Vs_euc s)
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq W_euc V₀_euc
      have h3 : Module.finrank ℝ ↥(⨆ s : S, Vs_euc s) ≤ ∑ s : S, Module.finrank ℝ (Vs s) :=
        (finrank_iSup_le_sum Vs_euc).trans (Finset.sum_le_sum fun s _ ↦ by
          rw [eJ.finrank_map_eq]; exact Submodule.finrank_map_le (E s)ᵀ.toLin' (Vs s))
      change Module.finrank ℝ ↥((W_euc ⊔ V₀_euc) ⊔ (⨆ s : S, Vs_euc s)) ≤ _
      omega
    have hdim_bad_lt : (Module.finrank ℝ V_bad : ℝ) < (1 - κ) * (Fintype.card J : ℝ) := by
      have hsum_Vs : (∑ s : S, (Module.finrank ℝ (Vs s) : ℝ)) ≤
          ∑ s : S, (Fintype.card (R s) : ℝ) / α s := Finset.sum_le_sum fun s _ ↦ hVs_le s
      have hcast : (Module.finrank ℝ V_bad : ℝ) ≤ (Module.finrank ℝ W : ℝ) +
          (Module.finrank ℝ V₀ : ℝ) + ∑ s : S, (Module.finrank ℝ (Vs s) : ℝ) := by
        exact_mod_cast hdim_bad_nat
      linarith
    let K : Submodule ℝ (EuclideanSpace ℝ J) := V_badᗮ
    have hdim_K_add : Module.finrank ℝ V_bad + Module.finrank ℝ K = Fintype.card J := by
      simpa [finrank_euclideanSpace] using V_bad.finrank_add_finrank_orthogonal
    have hdim_K_ge : κ * (Fintype.card J : ℝ) ≤ (Module.finrank ℝ K : ℝ) := by
      have hadd_real : (Module.finrank ℝ V_bad : ℝ) + (Module.finrank ℝ K : ℝ) =
          (Fintype.card J : ℝ) := by exact_mod_cast hdim_K_add
      linarith
    let m := Module.finrank ℝ K
    let q : OrthonormalBasis (Fin m) ℝ K := stdOrthonormalBasis ℝ K
    let p : Fin m → EuclideanSpace ℝ J := fun r ↦ (q r : EuclideanSpace ℝ J)
    have hp_orthonormal : Orthonormal ℝ p := K.subtypeₗᵢ.orthonormal_comp_iff.mpr q.orthonormal
    let U_elem : F_space := ∑ r : Fin m, Matrix.SymmFrobenius.outerSelf (p r)
    have hU_mat : U_elem.toMatrix = ∑ r : Fin m, Matrix.vecMulVec (p r).ofLp (p r).ofLp := by
      simp [U_elem, map_sum, Matrix.SymmFrobenius.toMatrix_outerSelf]
    have hU_psd : U_elem ∈ ProperCone.psdCone J :=
      Submodule.sum_mem (ProperCone.psdCone J).toSubmodule fun r _ ↦
        ProperCone.outerSelf_mem_psdCone (p r)
    have hp_orth_bad : ∀ r : Fin m, ∀ u ∈ V_bad, inner ℝ u (p r) = 0 := fun r u hu ↦
      (Submodule.mem_orthogonal V_bad (p r)).mp (q r).2 u hu
    have hU_ker : ∀ w ∈ W, U_elem.toMatrix *ᵥ w = 0 := fun w hw ↦ by
      rw [hU_mat, Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hw_euc : eJ w ∈ W_euc := ⟨w, hw, rfl⟩
      have hw_bad : eJ w ∈ V_bad :=
        Submodule.mem_sup_left (Submodule.mem_sup_left hw_euc)
      have horth := hp_orth_bad r (eJ w) hw_bad
      have hdot : (p r).ofLp ⬝ᵥ w = 0 := by
        have h1 : inner ℝ (eJ w) (p r) = (p r).ofLp ⬝ᵥ w := by
          simp [eJ, PiLp.inner_apply, dotProduct]
        exact h1.symm.trans horth
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc,
        ← Finset.mul_sum, Pi.zero_apply]
      change (p r).ofLp i * ((p r).ofLp ⬝ᵥ w) = 0; rw [hdot, mul_zero]
    have hU_diag : ∀ j : J, U_elem.toMatrix j j ≤ 1 := fun j ↦ by
      let ej : EuclideanSpace ℝ J := EuclideanSpace.single j 1
      have hsum_bessel := hp_orthonormal.sum_inner_products_le (s := Finset.univ) (x := ej)
      have hej_norm : ‖ej‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [ej, PiLp.single_apply]
      calc U_elem.toMatrix j j
        _ = ∑ r : Fin m, ‖inner ℝ (p r) ej‖ ^ 2 := by
            simp only [hU_mat, Matrix.sum_apply, Matrix.vecMulVec_apply]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hip : inner ℝ (p r) ej = (p r).ofLp j := by
              simp [ej, PiLp.inner_apply, PiLp.single_apply]
            rw [hip, Real.norm_eq_abs, sq_abs, sq]
        _ ≤ ‖ej‖ ^ 2 := hsum_bessel
        _ = 1 := hej_norm
    have hU_trace : κ * (Fintype.card J : ℝ) ≤ U_elem.toMatrix.trace := by
      have htr_eq : U_elem.toMatrix.trace = (m : ℝ) := by
        rw [hU_mat, Matrix.trace_sum]
        have htr_one : ∀ r : Fin m, (Matrix.vecMulVec (p r).ofLp (p r).ofLp).trace = 1 := fun r ↦ by
          have hn1 : ‖p r‖ ^ 2 = 1 := by rw [hp_orthonormal.1 r, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at hn1
          simpa [Matrix.trace, Matrix.vecMulVec_apply, sq, Real.norm_eq_abs, sq_abs] using hn1
        simp [htr_one]
      rwa [htr_eq]
    refine ⟨U_elem, ⟨hU_psd, hU_ker, hU_diag, hU_trace⟩, ?_⟩
    have hterm0 :
        (x.1.toMatrix * (U_elem.toMatrix - η₀⁻¹ • diagMat U_elem.toMatrix)).trace ≤ 0 := by
      rw [hU_mat, trace_sub_smul_diagMat_vecMulVec]
      refine Finset.sum_nonpos fun r _ ↦ hV₀_quad (p r).ofLp fun v hv ↦ ?_
      have hv_euc : eJ v ∈ V₀_euc := ⟨v, hv, rfl⟩
      have hv_bad : eJ v ∈ V_bad :=
        Submodule.mem_sup_left (Submodule.mem_sup_right hv_euc)
      have horth := hp_orth_bad r (eJ v) hv_bad
      have h1 : inner ℝ (eJ v) (p r) = v ⬝ᵥ (p r).ofLp := by
        simp [eJ, PiLp.inner_apply, dotProduct, mul_comm]
      exact h1.symm.trans horth
    have hterms : ∀ s : S,
        ((x.2 s).toMatrix * (E s * U_elem.toMatrix * (E s)ᵀ -
          α s • diagMat (E s * U_elem.toMatrix * (E s)ᵀ))).trace ≤ 0 := fun s ↦ by
      have hWs_sum : E s * U_elem.toMatrix * (E s)ᵀ =
          ∑ r : Fin m, Matrix.vecMulVec (E s *ᵥ (p r).ofLp) (E s *ᵥ (p r).ofLp) := by
        simp only [hU_mat, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
      rw [hWs_sum, trace_sub_smul_diagMat_vecMulVec]
      refine Finset.sum_nonpos fun r _ ↦ hVs_quad s (E s *ᵥ (p r).ofLp) fun v hv ↦ ?_
      have hv_map : (E s)ᵀ *ᵥ v ∈ (Vs s).map (E s)ᵀ.toLin' :=
        ⟨v, hv, Matrix.toLin'_apply (E s)ᵀ v⟩
      have hv_euc : eJ ((E s)ᵀ *ᵥ v) ∈ Vs_euc s := ⟨(E s)ᵀ *ᵥ v, hv_map, rfl⟩
      have hv_bad : eJ ((E s)ᵀ *ᵥ v) ∈ V_bad :=
        Submodule.mem_sup_right (Submodule.mem_iSup_of_mem s hv_euc)
      have horth := hp_orth_bad r (eJ ((E s)ᵀ *ᵥ v)) hv_bad
      have h1 : inner ℝ (eJ ((E s)ᵀ *ᵥ v)) (p r) = v ⬝ᵥ (E s *ᵥ (p r).ofLp) := by
        have h2 : inner ℝ (eJ ((E s)ᵀ *ᵥ v)) (p r) = ((E s)ᵀ *ᵥ v) ⬝ᵥ (p r).ofLp := by
          simp [eJ, PiLp.inner_apply, dotProduct, mul_comm]
        rw [h2, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec]
      exact h1.symm.trans horth
    have hsum_nonpos := Finset.sum_nonpos fun s (_ : s ∈ Finset.univ) ↦ hterms s
    dsimp only [L]; linarith
  obtain ⟨U₀, hU₀_mem, _⟩ :=
    hfeas 0 ⟨(ProperCone.psdCone J).zero_mem, fun s ↦ (ProperCone.psdCone (R s)).zero_mem⟩
  have hcont_x : ∀ U ∈ Y_set, ContinuousOn (fun x ↦ L x U) X_set := fun U _ ↦ by
    obtain ⟨f, hf⟩ := hL_x_lin U
    simpa only [hf] using (LinearMap.continuous_of_finiteDimensional f).continuousOn
  have hconv_x : ∀ U ∈ Y_set, ConvexOn ℝ X_set (fun x ↦ L x U) := fun U _ ↦ by
    obtain ⟨f, hf⟩ := hL_x_lin U; simpa only [hf] using f.convexOn hX_conv
  have hcont_y : ∀ x ∈ X_set, ContinuousOn (fun U ↦ L x U) Y_set := fun x _ ↦ by
    obtain ⟨g, hg⟩ := hL_y_lin x
    simpa only [hg] using (LinearMap.continuous_of_finiteDimensional g).continuousOn
  have hconc_y : ∀ x ∈ X_set, ConcaveOn ℝ Y_set (fun U ↦ L x U) := fun x _ ↦ by
    obtain ⟨g, hg⟩ := hL_y_lin x; simpa only [hg] using g.concaveOn hY_conv
  obtain ⟨UStar, hUStar_mem, hUStar_all⟩ :=
    (Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
      (X := X_set) (Y := Y_set) (L := L) (c := 0)
      ⟨U₀, hU₀_mem⟩ hY_conv hY_comp hcont_x hconv_x hcont_y hconc_y).mp hfeas
  refine ⟨UStar.toMatrix, hUStar_mem.1, hUStar_mem.2.1, hUStar_mem.2.2.1, hUStar_mem.2.2.2,
    ?_, ?_⟩
  · rw [Matrix.le_iff]
    have hSymm0 : (η₀⁻¹ • diagMat UStar.toMatrix - UStar.toMatrix).IsSymm :=
      ((isSymm_diagMat UStar.toMatrix).smul η₀⁻¹).sub UStar.isSymm_toMatrix
    rw [hSymm0.posSemidef_iff_forall_trace_mul_nonneg]
    intro B hB
    let xB : E_space :=
      (Matrix.SymmFrobenius.ofIsSymm B (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian), 0)
    have hL0 := hUStar_all xB ⟨hB, fun s ↦ (ProperCone.psdCone (R s)).zero_mem⟩
    simp only [L, xB, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Pi.zero_apply, map_zero,
      Matrix.zero_mul, Matrix.trace_zero, Finset.sum_const_zero, sub_zero] at hL0
    have htr : ((η₀⁻¹ • diagMat UStar.toMatrix - UStar.toMatrix) * B).trace =
        -(B * (UStar.toMatrix - η₀⁻¹ • diagMat UStar.toMatrix)).trace := by
      rw [Matrix.trace_mul_comm, ← neg_sub UStar.toMatrix (η₀⁻¹ • diagMat UStar.toMatrix),
        Matrix.mul_neg, Matrix.trace_neg]
    linarith
  · intro s
    classical
    rw [Matrix.le_iff]
    have hSymm_conj : (E s * UStar.toMatrix * (E s)ᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        UStar.transpose_toMatrix, Matrix.mul_assoc]
    have hSymm_s : (α s • diagMat (E s * UStar.toMatrix * (E s)ᵀ) -
        E s * UStar.toMatrix * (E s)ᵀ).IsSymm := ((isSymm_diagMat _).smul (α s)).sub hSymm_conj
    rw [hSymm_s.posSemidef_iff_forall_trace_mul_nonneg]
    intro B hB
    let Bs : Matrix.SymmFrobenius (R s) :=
      Matrix.SymmFrobenius.ofIsSymm B (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian)
    let ys : ∀ t : S, Matrix.SymmFrobenius (R t) := fun t ↦ if hts : t = s then hts ▸ Bs else 0
    have hxB : ((0 : Matrix.SymmFrobenius J), ys) ∈ X_set := by
      refine ⟨(ProperCone.psdCone J).zero_mem, fun t ↦ ?_⟩
      by_cases hts : t = s
      · subst hts; simpa [ys, Bs] using hB
      · simp only [ys, hts, ↓reduceDIte]
        exact (ProperCone.psdCone (R t)).zero_mem
    have hL0 := hUStar_all (0, ys) hxB
    dsimp only [L] at hL0
    have hsum_eq :
        ∑ t : S, ((ys t).toMatrix *
          (E t * UStar.toMatrix * (E t)ᵀ - α t • diagMat (E t * UStar.toMatrix * (E t)ᵀ))).trace =
          (B * (E s * UStar.toMatrix * (E s)ᵀ -
            α s • diagMat (E s * UStar.toMatrix * (E s)ᵀ))).trace := by
      rw [Finset.sum_eq_single s]
      · simp [ys, Bs]
      · intro t _ hts; simp [ys, hts]
      · intro hs; exact False.elim (hs (Finset.mem_univ s))
    rw [map_zero, Matrix.zero_mul, Matrix.trace_zero, neg_zero, zero_sub, hsum_eq] at hL0
    have htr : ((α s • diagMat (E s * UStar.toMatrix * (E s)ᵀ) -
        E s * UStar.toMatrix * (E s)ᵀ) * B).trace =
        -(B * (E s * UStar.toMatrix * (E s)ᵀ -
          α s • diagMat (E s * UStar.toMatrix * (E s)ᵀ))).trace := by
      rw [Matrix.trace_mul_comm,
        ← neg_sub (E s * UStar.toMatrix * (E s)ᵀ) (α s • diagMat (E s * UStar.toMatrix * (E s)ᵀ)),
        Matrix.mul_neg, Matrix.trace_neg]
    linarith

/-- **Bansal–Jiang semidefinite covariance theorem**: let $h = |J| \ge 1$, let
$W \subseteq \mathbb{R}^J$ have dimension $d h$, and let each matrix $E_s$ have $r_s h$ rows with
$r_s \ge 1$ for finitely many indices $s \in S$. If $0 < \eta_0, \kappa, \eta_s < 1$ and
$d + \eta_0 + \kappa + \sum_s \eta_s \le 1$, then there exists a positive semidefinite matrix
$U \in \mathbb{R}^{J \times J}$ such that $w^{\mathsf T} U w = 0$ for all $w \in W$,
$U(j, j) \le 1$ for all $j \in J$, $\mathrm{Tr}(U) \ge \kappa h$,
$U \preceq \eta_0^{-1} \mathrm{diag}(U)$, and
$E_s U E_s^{\mathsf T} \preceq (r_s / \eta_s) \mathrm{diag}(E_s U E_s^{\mathsf T})$ for all
$s \in S$. -/
theorem bansal_jiang_source {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
    {R : S → Type*} [∀ s, Fintype (R s)] [∀ s, DecidableEq (R s)]
    (hJ : 1 ≤ Fintype.card J)
    (W : Submodule ℝ (J → ℝ)) {d : ℝ}
    (hW : (Module.finrank ℝ W : ℝ) = d * (Fintype.card J : ℝ))
    (E : ∀ s : S, Matrix (R s) J ℝ) {r : S → ℝ}
    (hr_card : ∀ s : S, (Fintype.card (R s) : ℝ) = r s * (Fintype.card J : ℝ))
    (hr_ge : ∀ s : S, 1 ≤ r s)
    {η₀ κ : ℝ} {η : S → ℝ}
    (hη₀_pos : 0 < η₀) (hη₀_lt : η₀ < 1)
    (hκ_pos : 0 < κ) (hκ_lt : κ < 1)
    (hη_pos : ∀ s : S, 0 < η s) (hη_lt : ∀ s : S, η s < 1)
    (hbudget : d + η₀ + κ + ∑ s : S, η s ≤ 1) :
    ∃ U : Matrix J J ℝ,
      U.PosSemidef ∧
      (∀ w ∈ W, w ⬝ᵥ (U *ᵥ w) = 0) ∧
      (∀ j : J, U j j ≤ 1) ∧
      κ * (Fintype.card J : ℝ) ≤ U.trace ∧
      U ≤ η₀⁻¹ • diagMat U ∧
      ∀ s : S, E s * U * (E s)ᵀ ≤ (r s / η s) • diagMat (E s * U * (E s)ᵀ) := by
  have hJ_pos : (0 : ℝ) < (Fintype.card J : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hJ)
  have hα_pos : ∀ s : S, 0 < r s / η s := fun s ↦ by
    have hrs : 0 < r s := lt_of_lt_of_le zero_lt_one (hr_ge s)
    have hη_one_pos : 0 < 1 - η s := sub_pos.mpr (hη_lt s)
    exact div_pos (by linarith) (hη_pos s)
  have hη₀_κ_pos : 0 < η₀ * (1 - η₀) + κ * (1 - κ) :=
    add_pos (mul_pos hη₀_pos (sub_pos.mpr hη₀_lt)) (mul_pos hκ_pos (sub_pos.mpr hκ_lt))
  have hsum_eq : ∑ s : S, (Fintype.card (R s) : ℝ) / (r s / η s) =
      (∑ s : S, η s) * (Fintype.card J : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hrs_ne : r s ≠ 0 := (lt_of_lt_of_le zero_lt_one (hr_ge s)).ne'
    have hηs_ne : η s ≠ 0 := (hη_pos s).ne'
    rw [hr_card s]; field_simp [hrs_ne, hηs_ne]
  have hcore_budget :
      (Module.finrank ℝ W : ℝ) + η₀ * (Fintype.card J : ℝ) +
        κ * (Fintype.card J : ℝ) + ∑ s : S, (Fintype.card (R s) : ℝ) / (r s / η s) ≤
        (Fintype.card J : ℝ) := by
    rw [hW, hsum_eq]
    have hmul := mul_le_mul_of_nonneg_right hbudget hJ_pos.le
    linarith [hη₀_κ_pos]
  obtain ⟨U, hU_psd, hU_ker, hU_diag, hU_tr, hU_coord, hU_aff⟩ :=
    exists_posSemidef_finite_row_core hJ W E hη₀_pos hα_pos hcore_budget
  exact ⟨U, hU_psd, fun w hw ↦ by rw [hU_ker w hw, dotProduct_zero],
    hU_diag, hU_tr, hU_coord, hU_aff⟩

/-- **Finite-row covariance theorem**: let $h = |J| \ge 1$ and let $W \subseteq \mathbb{R}^J$
satisfy $\dim W \le \Delta h$. For arbitrary finite matrices $E_s \in \mathbb{R}^{R_s \times J}$,
parameters $\eta > 1$, $\kappa > 0$, and $\alpha_s > 0$ satisfying
$\eta^{-1} + \kappa + \sum_s |R_s| / (\alpha_s h) < 1 - \Delta$, there exists a positive
semidefinite matrix $U \in \mathbb{R}^{J \times J}$ such that $U w = 0$ for all $w \in W$,
$U(j, j) \le 1$ for all $j \in J$, $\mathrm{Tr}(U) \ge \kappa h$, $U \preceq \eta \mathrm{diag}(U)$,
and $E_s U E_s^{\mathsf T} \preceq \alpha_s \mathrm{diag}(E_s U E_s^{\mathsf T})$ for all $s \in S$.
Derived from `bansal_jiang_source` by omitting empty blocks and repeating rows $t_s = \lceil h /
m_s \rceil$ times on nonempty blocks. -/
theorem exists_posSemidef_finite_row {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
    {R : S → Type*} [∀ s, Fintype (R s)] [∀ s, DecidableEq (R s)]
    (hJ : 1 ≤ Fintype.card J)
    (W : Submodule ℝ (J → ℝ)) {Δ : ℝ}
    (hW : (Module.finrank ℝ W : ℝ) ≤ Δ * (Fintype.card J : ℝ))
    (E : ∀ s : S, Matrix (R s) J ℝ)
    {η κ : ℝ} {α : S → ℝ}
    (hη : 1 < η) (hκ : 0 < κ) (hα : ∀ s : S, 0 < α s)
    (hbudget : η⁻¹ + κ +
      ∑ s : S, (Fintype.card (R s) : ℝ) / (α s * (Fintype.card J : ℝ)) < 1 - Δ) :
    ∃ U : Matrix J J ℝ,
      U.PosSemidef ∧
      (∀ w ∈ W, U *ᵥ w = 0) ∧
      (∀ j : J, U j j ≤ 1) ∧
      κ * (Fintype.card J : ℝ) ≤ U.trace ∧
      U ≤ η • diagMat U ∧
      ∀ s : S, E s * U * (E s)ᵀ ≤ α s • diagMat (E s * U * (E s)ᵀ) := by
  classical
  let h : ℝ := (Fintype.card J : ℝ)
  have hh_pos : 0 < h := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hJ)
  let S' := {s : S // 0 < Fintype.card (R s)}
  let ts : S' → ℕ := fun s ↦ Nat.ceil (h / (Fintype.card (R s.1) : ℝ))
  have hts_pos : ∀ s : S', 0 < ts s := fun s ↦
    Nat.ceil_pos.mpr (div_pos hh_pos (Nat.cast_pos.mpr s.2))
  let Rtilde : S' → Type _ := fun s ↦ Fin (ts s) × R s.1
  let Etilde : ∀ s : S', Matrix (Rtilde s) J ℝ := fun s p j ↦ E s.1 p.2 j
  let rs : S' → ℝ := fun s ↦ ((ts s : ℝ) * (Fintype.card (R s.1) : ℝ)) / h
  let ηs : S' → ℝ := fun s ↦ (Fintype.card (R s.1) : ℝ) / (α s.1 * h)
  let d : ℝ := (Module.finrank ℝ W : ℝ) / h
  have hd_eq : (Module.finrank ℝ W : ℝ) = d * h := (div_mul_cancel₀ _ hh_pos.ne').symm
  have hd_le : d ≤ Δ := (div_le_iff₀ hh_pos).mpr hW
  have hrcard : ∀ s : S', (Fintype.card (Rtilde s) : ℝ) = rs s * h := fun s ↦ by
    simp only [Rtilde, rs, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact (div_mul_cancel₀ _ hh_pos.ne').symm
  have hr_ge : ∀ s : S', 1 ≤ rs s := fun s ↦
    (one_le_div hh_pos).mpr ((div_le_iff₀ (Nat.cast_pos.mpr s.2)).mp (Nat.le_ceil _))
  have hη₀_pos : 0 < η⁻¹ := inv_pos.mpr (zero_lt_one.trans hη)
  have hη₀_lt : η⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη
  have hsum_S' : ∑ s : S', ηs s = ∑ s : S, (Fintype.card (R s) : ℝ) / (α s * h) := by
    let g : S → ℝ := fun s ↦ (Fintype.card (R s) : ℝ) / (α s * h)
    have hsub : ∑ s : S', ηs s =
        ∑ s ∈ Finset.univ.filter (fun s : S ↦ 0 < Fintype.card (R s)), g s := by
      refine (Finset.sum_subtype (Finset.univ.filter (fun s : S ↦ 0 < Fintype.card (R s)))
        (fun s ↦ by simp) g).symm
    rw [hsub]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
    have hc0 : Fintype.card (R s) = 0 :=
      Nat.eq_zero_of_not_pos fun hp ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hp⟩)
    simp [g, hc0]
  have hηs_pos : ∀ s : S', 0 < ηs s := fun s ↦
    div_pos (Nat.cast_pos.mpr s.2) (mul_pos (hα s.1) hh_pos)
  have hd_nonneg : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) hh_pos.le
  have hsum_nonneg : 0 ≤ ∑ s : S', ηs s := Finset.sum_nonneg fun s _ ↦ (hηs_pos s).le
  have hstrict_sum : d + η⁻¹ + κ + ∑ s : S', ηs s < 1 := by rw [hsum_S']; linarith
  have hκ_lt : κ < 1 := by linarith
  have hηs_lt : ∀ s : S', ηs s < 1 := fun s ↦ by
    have hle := Finset.single_le_sum (fun t _ ↦ (hηs_pos t).le) (Finset.mem_univ s)
    linarith
  obtain ⟨U, hU_psd, hU_ker_quad, hU_diag, hU_tr, hU_coord, hU_aff⟩ :=
    bansal_jiang_source hJ W hd_eq Etilde hrcard hr_ge hη₀_pos hη₀_lt hκ hκ_lt
      hηs_pos hηs_lt hstrict_sum.le
  have hU_symm : U.IsSymm := Matrix.isHermitian_iff_isSymm.mp hU_psd.isHermitian
  refine ⟨U, hU_psd, fun w hw ↦ (posSemidef_mulVec_eq_zero_iff hU_psd w).mp (hU_ker_quad w hw),
    hU_diag, hU_tr, by simpa only [inv_inv] using hU_coord, fun s ↦ ?_⟩
  by_cases hs_pos : 0 < Fintype.card (R s)
  · let s' : S' := ⟨s, hs_pos⟩
    have haff_s := hU_aff s'
    have hcoeff : rs s' / ηs s' = (ts s' : ℝ) * α s := by
      have hm_ne : (Fintype.card (R s) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs_pos).ne'
      dsimp only [rs, ηs, s']; field_simp [hm_ne, hh_pos.ne', (hα s).ne']
    rw [hcoeff, conj_le_smul_diagMat_iff hU_symm (Etilde s')] at haff_s
    rw [conj_le_smul_diagMat_iff hU_symm (E s)]
    intro z
    let ztilde : Rtilde s' → ℝ := fun p ↦ z p.2
    have htest := haff_s ztilde
    have hEt_z : (Etilde s')ᵀ *ᵥ ztilde = (ts s' : ℝ) • ((E s)ᵀ *ᵥ z) := by
      ext j
      change ∑ p : Fin (ts s') × R s, E s p.2 j * z p.2 =
        (ts s' : ℝ) * ∑ a : R s, E s a j * z a
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlhs : ((Etilde s')ᵀ *ᵥ ztilde) ⬝ᵥ (U *ᵥ ((Etilde s')ᵀ *ᵥ ztilde)) =
        (ts s' : ℝ) ^ 2 * (((E s)ᵀ *ᵥ z) ⬝ᵥ (U *ᵥ ((E s)ᵀ *ᵥ z))) := by
      rw [hEt_z, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hrhs : ((ts s' : ℝ) * α s) *
        ∑ p : Rtilde s', ztilde p ^ 2 * ((Etilde s' p) ⬝ᵥ (U *ᵥ Etilde s' p)) =
        (ts s' : ℝ) ^ 2 * (α s * ∑ a : R s, z a ^ 2 * ((E s a) ⬝ᵥ (U *ᵥ E s a))) := by
      have hsum_prod :
          ∑ p : Fin (ts s') × R s, z p.2 ^ 2 * ((E s p.2) ⬝ᵥ (U *ᵥ E s p.2)) =
            (ts s' : ℝ) * ∑ a : R s, z a ^ 2 * ((E s a) ⬝ᵥ (U *ᵥ E s a)) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change ((ts s' : ℝ) * α s) *
        ∑ p : Fin (ts s') × R s, z p.2 ^ 2 * ((E s p.2) ⬝ᵥ (U *ᵥ E s p.2)) = _
      rw [hsum_prod]; ring
    rw [hlhs, hrhs] at htest
    exact le_of_mul_le_mul_left htest (sq_pos_of_pos (Nat.cast_pos.mpr (hts_pos s')))
  · have hempty : IsEmpty (R s) := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hs_pos)
    rw [conj_le_smul_diagMat_iff hU_symm (E s)]
    intro z
    have hz0 : (E s)ᵀ *ᵥ z = 0 := by ext j; simp [Matrix.mulVec, dotProduct]
    simp [hz0]

/-! ### Finite centrally symmetric unit direction laws -/

/-- A finite discrete law on direction vectors $v \in \mathbb{R}^J$, represented by its finite
atom set `atoms` and probability weight function `prob`. -/
@[ext]
structure DirectionLaw (J : Type*) where
  /-- Finite support of candidate step directions in `J → ℝ`. -/
  atoms : Finset (J → ℝ)
  /-- Probability mass assigned to each direction vector. -/
  prob : (J → ℝ) → ℝ

/-- Finite expectation $\mathbb{E}_L[f(v)] = \sum_{v \in \mathrm{atoms}} p(v) f(v)$ under a
`DirectionLaw`. -/
def DirectionLaw.expect {J E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : DirectionLaw J) (f : (J → ℝ) → E) : E :=
  ∑ v ∈ L.atoms, L.prob v • f v

/-- Definitional formula for `DirectionLaw.expect`. -/
lemma DirectionLaw.expect_def {J E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : DirectionLaw J) (f : (J → ℝ) → E) :
    L.expect f = ∑ v ∈ L.atoms, L.prob v • f v := rfl

/-- Covariance matrix $\mathrm{Cov}(L) = \sum_{v \in \mathrm{atoms}} p(v) v v^{\mathsf T}$ of a
`DirectionLaw`. -/
def DirectionLaw.cov {J : Type*} (L : DirectionLaw J) : Matrix J J ℝ :=
  ∑ v ∈ L.atoms, L.prob v • Matrix.vecMulVec v v

/-- Definitional formula for `DirectionLaw.cov`. -/
lemma DirectionLaw.cov_def {J : Type*} (L : DirectionLaw J) :
    L.cov = ∑ v ∈ L.atoms, L.prob v • Matrix.vecMulVec v v := rfl

/-- Entry `(i, j)` of `L.cov` equals `L.expect (fun v ↦ v i * v j)`. -/
@[simp, grind =]
lemma DirectionLaw.cov_apply {J : Type*} (L : DirectionLaw J) (i j : J) :
    L.cov i j = L.expect (fun v ↦ v i * v j) := by
  simp [DirectionLaw.cov, DirectionLaw.expect, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Predicate asserting that `L : DirectionLaw J` is a finite centrally symmetric probability law
supported on positive-weight Euclidean unit vectors (`∑ j, v j ^ 2 = 1`, `‖v‖ ≤ 1`) with mean zero
and covariance matrix `Q`. -/
structure IsSymmetricUnitLaw {J : Type*} [Fintype J]
    (L : DirectionLaw J) (Q : Matrix J J ℝ) : Prop where
  /-- Every atom carries strictly positive probability. -/
  prob_pos : ∀ v ∈ L.atoms, 0 < L.prob v
  /-- Non-atoms carry zero probability weight. -/
  prob_eq_zero_of_notMem : ∀ v ∉ L.atoms, L.prob v = 0
  /-- Total probability mass over `L.atoms` equals `1`. -/
  sum_prob : ∑ v ∈ L.atoms, L.prob v = 1
  /-- Central symmetry of the support: `-v ∈ L.atoms ↔ v ∈ L.atoms`. -/
  neg_mem : ∀ v, -v ∈ L.atoms ↔ v ∈ L.atoms
  /-- Evenness of probability weights: `L.prob (-v) = L.prob v`. -/
  prob_neg : ∀ v, L.prob (-v) = L.prob v
  /-- Centeredness: `L.expect id = 0`. -/
  expect_id : L.expect id = 0
  /-- Covariance realization: `L.cov = Q`. -/
  cov_eq : L.cov = Q
  /-- Unit Euclidean norm squared on every atom: `∑ j, v j ^ 2 = 1`. -/
  sum_sq_eq_one : ∀ v ∈ L.atoms, ∑ j : J, v j ^ 2 = 1
  /-- Coordinatewise sup-norm bound `‖v‖ ≤ 1` on every atom. -/
  norm_le_one : ∀ v ∈ L.atoms, ‖v‖ ≤ 1

/-- Unfolding characterization of `IsSymmetricUnitLaw` as a conjunction of its nine defining
properties. -/
theorem isSymmetricUnitLaw_iff {J : Type*} [Fintype J]
    {L : DirectionLaw J} {Q : Matrix J J ℝ} :
    IsSymmetricUnitLaw L Q ↔
      (∀ v ∈ L.atoms, 0 < L.prob v) ∧
      (∀ v ∉ L.atoms, L.prob v = 0) ∧
      (∑ v ∈ L.atoms, L.prob v = 1) ∧
      (∀ v, -v ∈ L.atoms ↔ v ∈ L.atoms) ∧
      (∀ v, L.prob (-v) = L.prob v) ∧
      L.expect id = 0 ∧
      L.cov = Q ∧
      (∀ v ∈ L.atoms, ∑ j : J, v j ^ 2 = 1) ∧
      (∀ v ∈ L.atoms, ‖v‖ ≤ 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- Expectation of a constant vector under a probability `DirectionLaw` equals that constant. -/
theorem IsSymmetricUnitLaw.expect_const {J E : Type*} [Fintype J] [AddCommMonoid E] [Module ℝ E]
    {L : DirectionLaw J} {Q : Matrix J J ℝ} (hL : IsSymmetricUnitLaw L Q) (c : E) :
    L.expect (fun _ ↦ c) = c := by
  rw [DirectionLaw.expect_def, ← Finset.sum_smul, hL.sum_prob, one_smul]

/-- Linearity of `DirectionLaw.expect` under addition. -/
theorem DirectionLaw.expect_add {J E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : DirectionLaw J) (f g : (J → ℝ) → E) :
    L.expect (fun v ↦ f v + g v) = L.expect f + L.expect g := by
  simp only [DirectionLaw.expect_def, smul_add, Finset.sum_add_distrib]

/-- Linearity of `DirectionLaw.expect` under scalar multiplication. -/
theorem DirectionLaw.expect_smul {J E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : DirectionLaw J) (c : ℝ) (f : (J → ℝ) → E) :
    L.expect (fun v ↦ c • f v) = c • L.expect f := by
  rw [DirectionLaw.expect_def, DirectionLaw.expect_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Monotonicity of real-valued `DirectionLaw.expect` on `L.atoms`. -/
theorem IsSymmetricUnitLaw.expect_mono {J : Type*} [Fintype J]
    {L : DirectionLaw J} {Q : Matrix J J ℝ} (hL : IsSymmetricUnitLaw L Q)
    {f g : (J → ℝ) → ℝ} (hfg : ∀ v ∈ L.atoms, f v ≤ g v) :
    L.expect f ≤ L.expect g := by
  simp only [DirectionLaw.expect_def, smul_eq_mul]
  exact Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hfg v hv) (hL.prob_pos v hv).le

/-- Central symmetry invariance of `DirectionLaw.expect`:
`L.expect (fun v ↦ f (-v)) = L.expect f`. -/
theorem IsSymmetricUnitLaw.expect_neg_comp_eq {J E : Type*} [Fintype J]
    [AddCommMonoid E] [Module ℝ E]
    {L : DirectionLaw J} {Q : Matrix J J ℝ} (hL : IsSymmetricUnitLaw L Q) (f : (J → ℝ) → E) :
    L.expect (fun v ↦ f (-v)) = L.expect f := by
  simp only [DirectionLaw.expect_def]
  exact Finset.sum_bij (fun v _ ↦ -v) (fun v hv ↦ (hL.neg_mem v).mpr hv)
    (fun _ _ _ _ hneg ↦ neg_inj.mp hneg)
    (fun w hw ↦ ⟨-w, (hL.neg_mem w).mpr hw, neg_neg w⟩)
    (fun v _ ↦ by rw [hL.prob_neg])

/-- Probabilistic method for `IsSymmetricUnitLaw`: for any real-valued `f`, some atom `v ∈ L.atoms`
satisfies `f v ≤ L.expect f`. -/
theorem IsSymmetricUnitLaw.exists_mem_atoms_le_expect {J : Type*} [Fintype J]
    {L : DirectionLaw J} {Q : Matrix J J ℝ} (hL : IsSymmetricUnitLaw L Q) (f : (J → ℝ) → ℝ) :
    ∃ v ∈ L.atoms, f v ≤ L.expect f := by
  have hne : L.atoms.Nonempty := by
    by_contra hempty
    have hs := hL.sum_prob
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨v₀, hv₀, hmin⟩ := L.atoms.exists_min_image f hne
  exact ⟨v₀, hv₀, (hL.expect_const (f v₀)).symm.trans_le (hL.expect_mono hmin)⟩

/-- **Symmetric unit direction law**: let $U \in \mathbb{R}^{J \times J}$ be nonzero and positive
semidefinite, and put $Q = U / \mathrm{Tr}(U)$. Then $\mathrm{Tr}(U) > 0$ and there exists a finite
centrally symmetric direction law $L$ on $2 \cdot \mathrm{rank}(U)$ positive-weight unit atoms
satisfying `IsSymmetricUnitLaw L Q` such that every atom belongs to $\mathrm{range}(U)$ and is
orthogonal to every vector annihilated by $U$. -/
theorem exists_directionLaw {J : Type*} [Fintype J]
    (U : Matrix J J ℝ) (hU : U.PosSemidef) (hU_ne : U ≠ 0) :
    0 < U.trace ∧
      ∃ L : DirectionLaw J,
        IsSymmetricUnitLaw L ((U.trace)⁻¹ • U) ∧
        L.atoms.card = 2 * U.rank ∧
        (∀ v ∈ L.atoms, v ∈ LinearMap.range U.mulVecLin) ∧
        (∀ v ∈ L.atoms, ∀ w : J → ℝ, U *ᵥ w = 0 → v ⬝ᵥ w = 0) := by
  classical
  have hHerm : U.IsHermitian := hU.isHermitian
  let ev := hHerm.eigenvalues
  let b := hHerm.eigenvectorBasis
  have hev_nonneg : ∀ i : J, 0 ≤ ev i := fun i ↦ hU.eigenvalues_nonneg i
  have htr_sum : U.trace = ∑ i : J, ev i := by simpa [ev] using hHerm.trace_eq_sum_eigenvalues
  have hev_ne_zero : ∃ i : J, ev i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hU_ne (hHerm.eigenvalues_eq_zero_iff.mp (funext hall))
  have htr_pos : 0 < U.trace := by
    obtain ⟨i₀, hi₀⟩ := hev_ne_zero
    rw [htr_sum]
    exact Finset.sum_pos' (fun i _ ↦ hev_nonneg i)
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hev_nonneg i₀) (Ne.symm hi₀)⟩
  refine ⟨htr_pos, ?_⟩
  let P : Finset J := Finset.univ.filter (fun i ↦ 0 < ev i)
  have hP_card : P.card = U.rank := by
    rw [hHerm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have hset : P = Finset.univ.filter (fun i ↦ hHerm.eigenvalues i ≠ 0) := by
      ext i
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, ev]
      exact ⟨fun hp ↦ hp.ne', fun hne ↦ lt_of_le_of_ne (hev_nonneg i) (Ne.symm hne)⟩
    rw [hset]
  let posAtoms : Finset (J → ℝ) := P.image (fun i ↦ (b i).ofLp)
  let negAtoms : Finset (J → ℝ) := P.image (fun i ↦ -(b i).ofLp)
  have hb_inj : Function.Injective (fun i : J ↦ (b i).ofLp) := fun i₁ i₂ h ↦ by
    have heq : b i₁ = b i₂ := (WithLp.ofLp_injective 2) h
    by_contra hne
    have horth : inner ℝ (b i₁) (b i₂) = 0 := b.orthonormal.2 hne
    rw [heq, real_inner_self_eq_norm_sq, b.orthonormal.1 i₂] at horth; norm_num at horth
  have hneg_inj : Function.Injective (fun i : J ↦ -(b i).ofLp) := fun _ _ h ↦ hb_inj (neg_inj.mp h)
  have hdisj : Disjoint posAtoms negAtoms := by
    rw [Finset.disjoint_left]
    rintro v hv_pos hv_neg
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hv_pos
    obtain ⟨i₂, _, h2⟩ := Finset.mem_image.mp hv_neg
    have hneg_eq : b i₂ = -b i₁ :=
      (WithLp.ofLp_injective 2) (by simpa using neg_eq_iff_eq_neg.mp h2)
    have hinner : inner ℝ (b i₁) (b i₂) = -1 := by
      rw [hneg_eq, inner_neg_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i₁]; norm_num
    by_cases h12 : i₁ = i₂
    · subst h12; rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i₁] at hinner; norm_num at hinner
    · have horth : inner ℝ (b i₁) (b i₂) = 0 := b.orthonormal.2 h12
      linarith
  let allAtoms : Finset (J → ℝ) := posAtoms ∪ negAtoms
  have hall_card : allAtoms.card = 2 * U.rank := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective P hb_inj,
      Finset.card_image_of_injective P hneg_inj, hP_card, two_mul]
  let probFn : (J → ℝ) → ℝ := fun v ↦
    if hpos : ∃ i ∈ P, (b i).ofLp = v then ev (Classical.choose hpos) / (2 * U.trace)
    else if hneg : ∃ i ∈ P, -(b i).ofLp = v then ev (Classical.choose hneg) / (2 * U.trace)
    else 0
  have hprob_pos_atom : ∀ i ∈ P, probFn (b i).ofLp = ev i / (2 * U.trace) := fun i hi ↦ by
    have hex : ∃ k ∈ P, (b k).ofLp = (b i).ofLp := ⟨i, hi, rfl⟩
    dsimp only [probFn]
    rw [dite_eq_left hex, hb_inj (Classical.choose_spec hex).2]
  have hprob_neg_atom : ∀ i ∈ P, probFn (-(b i).ofLp) = ev i / (2 * U.trace) := fun i hi ↦ by
    have hnot_pos : ¬ ∃ k ∈ P, (b k).ofLp = -(b i).ofLp := fun ⟨k, hk, hkeq⟩ ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ hk)
        (hkeq ▸ Finset.mem_image_of_mem _ hi)
    have hex : ∃ k ∈ P, -(b k).ofLp = -(b i).ofLp := ⟨i, hi, rfl⟩
    dsimp only [probFn]
    rw [dite_eq_right hnot_pos, dite_eq_left hex, hneg_inj (Classical.choose_spec hex).2]
  let L : DirectionLaw J := ⟨allAtoms, probFn⟩
  have hneg_mem : ∀ v, -v ∈ L.atoms ↔ v ∈ L.atoms := by
    have haux : ∀ w ∈ L.atoms, -w ∈ L.atoms := fun w hw ↦ by
      rcases Finset.mem_union.mp hw with hw_pos | hw_neg
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw_pos
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw_neg
        simpa only [neg_neg] using Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    exact fun v ↦ ⟨fun h ↦ by simpa only [neg_neg] using haux (-v) h, haux v⟩
  have hprob_notMem : ∀ v ∉ L.atoms, L.prob v = 0 := fun v hv ↦ by
    have h1 : ¬ ∃ i ∈ P, (b i).ofLp = v := fun ⟨i, hi, he⟩ ↦
      hv (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
    have h2 : ¬ ∃ i ∈ P, -(b i).ofLp = v := fun ⟨i, hi, he⟩ ↦
      hv (he ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
    simp [L, probFn, h1, h2]
  have hprob_neg : ∀ v, L.prob (-v) = L.prob v := fun v ↦ by
    by_cases hv : v ∈ L.atoms
    · rcases Finset.mem_union.mp hv with hv_pos | hv_neg
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv_pos
        exact (hprob_neg_atom i hi).trans (hprob_pos_atom i hi).symm
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv_neg
        change probFn (- -(b i).ofLp) = probFn (-(b i).ofLp)
        rw [neg_neg, hprob_pos_atom i hi, hprob_neg_atom i hi]
    · rw [hprob_notMem (-v) (fun h ↦ hv ((hneg_mem v).mp h)), hprob_notMem v hv]
  have hprob_pos : ∀ v ∈ L.atoms, 0 < L.prob v := fun v hv ↦ by
    rcases Finset.mem_union.mp hv with hv_pos | hv_neg
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv_pos
      change 0 < probFn (b i).ofLp; rw [hprob_pos_atom i hi]
      exact div_pos (Finset.mem_filter.mp hi).2 (by linarith)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv_neg
      change 0 < probFn (-(b i).ofLp); rw [hprob_neg_atom i hi]
      exact div_pos (Finset.mem_filter.mp hi).2 (by linarith)
  have hsum_P_ev : ∑ i ∈ P, ev i = U.trace := by
    rw [htr_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    linarith [hev_nonneg i, not_lt.mp fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)]
  have hsum_prob : ∑ v ∈ L.atoms, L.prob v = 1 := by
    change ∑ v ∈ posAtoms ∪ negAtoms, probFn v = 1
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hb_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hneg_inj h),
      Finset.sum_congr rfl hprob_pos_atom, Finset.sum_congr rfl hprob_neg_atom,
      ← Finset.sum_div, hsum_P_ev]
    have htr_ne : U.trace ≠ 0 := htr_pos.ne'
    field_simp [htr_ne]; ring
  have hexpect_id : L.expect id = 0 := by
    change ∑ v ∈ posAtoms ∪ negAtoms, probFn v • v = 0
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hb_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hneg_inj h), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hprob_pos_atom i hi, hprob_neg_atom i hi, smul_neg, add_neg_cancel]
  have hU_spectral_sum : U = ∑ i ∈ P, ev i • Matrix.vecMulVec (b i).ofLp (b i).ofLp := by
    have hfull : U = ∑ i : J, ev i • Matrix.vecMulVec (b i).ofLp (b i).ofLp := by
      rw [Matrix.ext_iff_mulVec]; intro x
      let xLp : EuclideanSpace ℝ J := WithLp.toLp 2 x
      have hx_eq : x = ∑ i : J, inner ℝ (b i) xLp • (b i).ofLp := by
        simpa only [xLp, WithLp.ofLp_toLp, WithLp.ofLp_sum, WithLp.ofLp_smul] using
          congrArg WithLp.ofLp (b.sum_repr' xLp).symm
      have hlhs : U *ᵥ x = ∑ i : J, (ev i * inner ℝ (b i) xLp) • (b i).ofLp := by
        conv_lhs => rw [hx_eq]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec_smul, hHerm.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
      have hrhs : (∑ i : J, ev i • Matrix.vecMulVec (b i).ofLp (b i).ofLp) *ᵥ x =
          ∑ i : J, (ev i * inner ℝ (b i) xLp) • (b i).ofLp := by
        rw [Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.smul_mulVec]
        have hvmv : Matrix.vecMulVec (b i).ofLp (b i).ofLp *ᵥ x =
            inner ℝ (b i) xLp • (b i).ofLp := by
          ext j
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc,
            ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul, xLp, PiLp.inner_apply,
            RCLike.inner_apply, conj_trivial]
          rw [mul_comm]
          congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hvmv, smul_smul]
      exact hlhs.trans hrhs.symm
    rw [hfull]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    have heq0 : ev i = 0 := le_antisymm
      (not_lt.mp fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)) (hev_nonneg i)
    simp [heq0]
  have hcov_eq : L.cov = (U.trace)⁻¹ • U := by
    change ∑ v ∈ posAtoms ∪ negAtoms, probFn v • Matrix.vecMulVec v v = (U.trace)⁻¹ • U
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hb_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hneg_inj h), ← Finset.sum_add_distrib]
    have hneg_vmv : ∀ w : J → ℝ, Matrix.vecMulVec (-w) (-w) = Matrix.vecMulVec w w := fun w ↦ by
      ext j₁ j₂; simp [Matrix.vecMulVec_apply]
    have hsum_terms :
        ∑ i ∈ P, (probFn (b i).ofLp • Matrix.vecMulVec (b i).ofLp (b i).ofLp +
          probFn (-(b i).ofLp) • Matrix.vecMulVec (-(b i).ofLp) (-(b i).ofLp)) =
          (U.trace)⁻¹ • ∑ i ∈ P, ev i • Matrix.vecMulVec (b i).ofLp (b i).ofLp := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hprob_pos_atom i hi, hprob_neg_atom i hi, hneg_vmv, ← add_smul, smul_smul]
      congr 1; field_simp [htr_pos.ne']; ring
    rw [hsum_terms, ← hU_spectral_sum]
  have hunit : ∀ v ∈ L.atoms, ∑ j : J, v j ^ 2 = 1 := fun v hv ↦ by
    rcases Finset.mem_union.mp hv with hv_pos | hv_neg <;>
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ‹_›
    · have hn1 : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn1; simpa only [Real.norm_eq_abs, sq_abs] using hn1
    · have hn1 : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn1
      simpa only [Pi.neg_apply, neg_sq, Real.norm_eq_abs, sq_abs] using hn1
  have hnorm_inf : ∀ v ∈ L.atoms, ‖v‖ ≤ 1 := fun v hv ↦ by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
    have hsq_le : v j ^ 2 ≤ 1 := by
      rw [← hunit v hv]; exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ j)
    rw [Real.norm_eq_abs]; nlinarith [sq_abs (v j), abs_nonneg (v j)]
  have hrange : ∀ v ∈ L.atoms, v ∈ LinearMap.range U.mulVecLin := fun v hv ↦ by
    rcases Finset.mem_union.mp hv with hv_pos | hv_neg <;>
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ‹_›
    · refine ⟨(ev i)⁻¹ • (b i).ofLp, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hHerm.mulVec_eigenvectorBasis i,
        smul_smul, inv_mul_cancel₀ (Finset.mem_filter.mp hi).2.ne', one_smul]
    · refine ⟨-((ev i)⁻¹ • (b i).ofLp), ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, Matrix.mulVec_smul,
        hHerm.mulVec_eigenvectorBasis i, smul_smul, inv_mul_cancel₀ (Finset.mem_filter.mp hi).2.ne',
        one_smul]
  have horth_ker : ∀ v ∈ L.atoms, ∀ w : J → ℝ, U *ᵥ w = 0 → v ⬝ᵥ w = 0 := fun v hv w hw ↦ by
    obtain ⟨u, hu⟩ := hrange v hv
    rw [Matrix.mulVecLin_apply] at hu
    rw [← hu, ← Matrix.vecMul_transpose, (Matrix.isHermitian_iff_isSymm.mp hHerm).eq,
      ← Matrix.dotProduct_mulVec, hw, dotProduct_zero]
  exact ⟨L, ⟨hprob_pos, hprob_notMem, hsum_prob, hneg_mem, hprob_neg, hexpect_id, hcov_eq,
    hunit, hnorm_inf⟩, hall_card, hrange, horth_ker⟩

/-- Concrete 4-atom centrally symmetric unit direction law on `Fin 2` realizing `(1 / 2) • 1`
(derived from `exists_directionLaw` on `1 : Matrix (Fin 2) (Fin 2) ℝ`). -/
noncomputable def finTwoDirectionLaw : DirectionLaw (Fin 2) :=
  (exists_directionLaw (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.PosSemidef.one (by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00)).2.choose

/-- Concrete non-vacuity witness: `finTwoDirectionLaw` satisfies `IsSymmetricUnitLaw` with
covariance `(1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)` and has `4` distinct unit atoms. -/
theorem finTwoDirectionLaw_isSymmetricUnitLaw :
    IsSymmetricUnitLaw finTwoDirectionLaw ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      finTwoDirectionLaw.atoms.card = 4 := by
  have h1_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  have hspec := (exists_directionLaw (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Matrix.PosSemidef.one h1_ne).2.choose_spec
  have htr : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by simp [Matrix.trace]
  have hrk : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
    rw [Matrix.rank_one, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · simpa only [finTwoDirectionLaw, htr, one_div] using hspec.1
  · simpa only [finTwoDirectionLaw, hrk] using hspec.2.1

/-! ### Buffered alive coordinate set, cube preservation, and the squared-norm clock -/

/-- The buffered alive coordinate set $V = \{j \in J : |x(j)| < 1 - \gamma\}$ at mesh $\gamma$ and
point $x \in \mathbb{R}^J$. -/
noncomputable def aliveSet {J : Type*} [Fintype J] (γ : ℝ) (x : J → ℝ) : Finset J := by
  classical
  exact Finset.univ.filter (fun j ↦ |x j| < 1 - γ)

/-- Definitional formula for `aliveSet`. -/
lemma aliveSet_def {J : Type*} [Fintype J] (γ : ℝ) (x : J → ℝ) :
    let _ := Classical.decEq J
    aliveSet γ x = Finset.univ.filter (fun j ↦ |x j| < 1 - γ) := by
  classical
  ext j; simp [aliveSet]

/-- Coordinate `j` belongs to `aliveSet γ x` if and only if `|x j| < 1 - γ`. -/
@[simp, grind =]
lemma mem_aliveSet_iff {J : Type*} [Fintype J] {γ : ℝ} {x : J → ℝ} {j : J} :
    j ∈ aliveSet γ x ↔ |x j| < 1 - γ := by
  classical
  simp [aliveSet]

/-- **Cube preservation and the squared-norm identity**: let $0 < \gamma < 1$, $x \in [-1, 1]^J$,
and $V = \mathrm{aliveSet}(\gamma, x)$. If $v \in \mathbb{R}^J$ vanishes outside $V$, satisfies
$\sum_j v(j)^2 = 1$, and is orthogonal to $x$ ($x \cdot v = 0$), then $x^+ = x + \gamma v$ belongs
to $[-1, 1]^J$, agrees with $x$ outside $V$, satisfies
$\sum_j x^+(j)^2 = \sum_j x(j)^2 + \gamma^2$ (and
$\lVert x^+ \rVert_2^2 = \lVert x \rVert_2^2 + \gamma^2$), and has
$\mathrm{aliveSet}(\gamma, x^+) \subseteq V$. -/
theorem step_mem_cube_and_norm_sq {J : Type*} [Fintype J]
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    {x v : J → ℝ}
    (hx : x ∈ Set.Icc (-1) 1)
    (hsupp : ∀ j ∉ aliveSet γ x, v j = 0)
    (hnorm : ∑ j : J, v j ^ 2 = 1)
    (horth : x ⬝ᵥ v = 0) :
    let x' := x + γ • v
    x' ∈ Set.Icc (-1) 1 ∧
      (∀ j ∉ aliveSet γ x, x' j = x j) ∧
      ∑ j : J, x' j ^ 2 = ∑ j : J, x j ^ 2 + γ ^ 2 ∧
      ‖(WithLp.toLp 2 x' : EuclideanSpace ℝ J)‖ ^ 2 =
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ J)‖ ^ 2 + γ ^ 2 ∧
      aliveSet γ x' ⊆ aliveSet γ x := by
  intro x'
  have hagree : ∀ j ∉ aliveSet γ x, x' j = x j := fun j hj ↦ by simp [x', hsupp j hj]
  have hv_le_one : ∀ j : J, |v j| ≤ 1 := fun j ↦ by
    have hsq_le : v j ^ 2 ≤ 1 := by
      rw [← hnorm]; exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ j)
    nlinarith [sq_abs (v j), abs_nonneg (v j)]
  have habs_alive : ∀ j ∈ aliveSet γ x, |x' j| < 1 := fun j hj ↦ by
    have hxj : |x j| < 1 - γ := mem_aliveSet_iff.mp hj
    calc |x' j| = |x j + γ * v j| := rfl
      _ ≤ |x j| + |γ * v j| := abs_add_le _ _
      _ = |x j| + γ * |v j| := by rw [abs_mul, abs_of_pos hγ_pos]
      _ ≤ |x j| + γ * 1 := by gcongr; exact hv_le_one j
      _ < (1 - γ) + γ * 1 := by linarith [hγ_lt]
      _ = 1 := by ring
  have hcube : x' ∈ Set.Icc (-1) 1 := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hj : j ∈ aliveSet γ x
    · exact (abs_lt.mp (habs_alive j hj)).1.le
    · rw [hagree j hj]; exact hx.1 j
    · exact (abs_lt.mp (habs_alive j hj)).2.le
    · rw [hagree j hj]; exact hx.2 j
  have hsq_sum : ∑ j : J, x' j ^ 2 = ∑ j : J, x j ^ 2 + γ ^ 2 := by
    have hexpand : ∑ j : J, x' j ^ 2 =
        ∑ j : J, x j ^ 2 + 2 * γ * (x ⬝ᵥ v) + γ ^ 2 * ∑ j : J, v j ^ 2 := by
      simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
      calc ∑ j : J, (x j + γ * v j) ^ 2
        _ = ∑ j : J, (x j ^ 2 + 2 * γ * (x j * v j) + γ ^ 2 * v j ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ j : J, x j ^ 2 + ∑ j : J, 2 * γ * (x j * v j) + ∑ j : J, γ ^ 2 * v j ^ 2 := by
            simp only [Finset.sum_add_distrib, add_assoc]
        _ = ∑ j : J, x j ^ 2 + 2 * γ * ∑ j : J, x j * v j + γ ^ 2 * ∑ j : J, v j ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexpand, horth, hnorm]; ring
  have hnorm_lp :
      ‖(WithLp.toLp 2 x' : EuclideanSpace ℝ J)‖ ^ 2 =
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ J)‖ ^ 2 + γ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using hsq_sum
  have halive_sub : aliveSet γ x' ⊆ aliveSet γ x := fun j hj' ↦ by
    by_contra hj
    rw [mem_aliveSet_iff, hagree j hj] at hj'
    exact hj (mem_aliveSet_iff.mpr hj')
  exact ⟨hcube, hagree, hsq_sum, hnorm_lp, halive_sub⟩

end Papers.arxiv_2609_08885
