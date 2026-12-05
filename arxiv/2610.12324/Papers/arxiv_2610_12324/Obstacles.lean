module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Augusto Paredes Salazar, James
   Usevitch, Ankit Goel, "Convex Safety Filtering via Spectral Selection for Nonconvex Safe
   Sets", arXiv:2610.12324 (v1), https://arxiv.org/abs/2610.12324. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12324.Preliminaries

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Nonconvex Safe Sets Arising from Convex Obstacles

Formalizes Section III of Paredes Salazar, Usevitch, and Goel (`arXiv:2610.12324v1`), expressing
three classes of nonconvex safe sets in the disjunctive largest-eigenvalue superlevel form
`{x | 0 ≤ \lambda_p(H(x))}` (Eq. (11)) for a matrix concave mapping `H`:

1. **Complement of a polytope** (Section III.A): `polytopeObstacle`
   (`\overline{\mathcal{S}}_\mathrm{P}`), `polytopeBarrierMatrix` (Eq. (12)), matrix
   concavity (`isMatrixConcave_polytopeBarrierMatrix`), largest ascending eigenvalue formula
   `eigenvaluesInc_last_polytopeBarrierMatrix`
   (`\lambda_p(H_\mathrm{P}(x)) = \max_i (a_i^\top x - b_i)`), and finite halfspace union
   representation `polytopeSafeSet_eq_iUnion` (Eq. (13)).
2. **Complement of a spectrahedron** (Section III.B): `spectrahedronMatrix`,
   `spectrahedronObstacle` (`\overline{\mathcal{S}}_\mathrm{Sp}`), `spectrahedronBarrierMatrix`
   (Eq. (14)), matrix concavity (`isMatrixConcave_spectrahedronBarrierMatrix`),
   non-positive-definiteness equivalence (`not_posDef_spectrahedronMatrix_iff`), and unit-sphere
   halfspace union representation `spectrahedronSafeSet_eq_iUnion` (Eq. (15)).
3. **Union of convex sets** (Section III.C): concavity of the smallest ascending eigenvalue
   `x ↦ \lambda_1(H_i(x))` and equality of the Loewner superlevel set with its scalar superlevel
   set (`lambda_min_concave_and_safe_set`, Lemma 3.1), the diagonal barrier matrix
   `unionBarrierMatrix` (Eq. (16)), matrix concavity (`isMatrixConcave_unionBarrierMatrix`),
   largest ascending eigenvalue formula (`eigenvaluesInc_last_unionBarrierMatrix`), and safe-set
   union identity (`unionSafeSet_eq`).

## Main declarations

- `polytopeObstacle`, `polytopeBarrierMatrix`, `isMatrixConcave_polytopeBarrierMatrix`,
  `eigenvaluesInc_last_polytopeBarrierMatrix`, `polytopeSafeSet_eq_iUnion`,
  `compl_polytopeObstacle_subset`.
- `spectrahedronMatrix`, `spectrahedronObstacle`, `spectrahedronBarrierMatrix`,
  `isMatrixConcave_spectrahedronBarrierMatrix`, `not_posDef_spectrahedronMatrix_iff`,
  `spectrahedronSafeSet_eq_iUnion`, `compl_spectrahedronObstacle_subset`.
- `lambda_min_concave_and_safe_set`, `unionBarrierMatrix`, `isMatrixConcave_unionBarrierMatrix`,
  `eigenvaluesInc_last_unionBarrierMatrix`, `unionSafeSet_eq`.

## Source correspondence

- `main.tex`:
  - Section III, Eq. (11): module overview
  - Section III.A, Eqs. (12)–(13): `polytopeObstacle`, `polytopeBarrierMatrix`,
    `isMatrixConcave_polytopeBarrierMatrix`, `eigenvaluesInc_last_polytopeBarrierMatrix`,
    `polytopeSafeSet_eq_iUnion`
  - Section III.B, Eqs. (14)–(15): `spectrahedronMatrix`, `spectrahedronObstacle`,
    `spectrahedronBarrierMatrix`, `isMatrixConcave_spectrahedronBarrierMatrix`,
    `not_posDef_spectrahedronMatrix_iff`, `spectrahedronSafeSet_eq_iUnion`
  - Section III.C, Lemma 3.1, Eq. (16): `lambda_min_concave_and_safe_set`, `unionBarrierMatrix`,
    `isMatrixConcave_unionBarrierMatrix`, `eigenvaluesInc_last_unionBarrierMatrix`,
    `unionSafeSet_eq`
-/

@[expose] public section

namespace Papers.arxiv_2610_12324

open Matrix
open scoped MatrixOrder

/-! ### Internal Spectral and Diagonal Helpers -/

section Helpers

private lemma ne_zero_of_dotProduct_self_eq_one {p : Type*} [Fintype p] {v : p → ℝ}
    (hv : v ⬝ᵥ v = 1) : v ≠ 0 := by
  intro h0
  rw [h0, zero_dotProduct] at hv
  exact zero_ne_one hv

private lemma exists_unit_eigenvector_eigenvaluesInc {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} (hM : M.IsHermitian) (k : Fin (Fintype.card p)) :
    ∃ v : p → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ M *ᵥ v = hM.eigenvaluesInc k := by
  let e : Fin (Fintype.card p) ≃ p := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  let r : p := e k.rev
  have heig : hM.eigenvalues r = hM.eigenvaluesInc k := by
    rw [show r = e k.rev from rfl, hM.eigenvalues_apply_equivOfCardEq, ← hM.eigenvaluesInc_def]
  let u : EuclideanSpace ℝ p := hM.eigenvectorBasis r
  let v : p → ℝ := ⇑u
  have hu_norm : ‖u‖ = 1 := hM.eigenvectorBasis.orthonormal.1 r
  have hvv : v ⬝ᵥ v = 1 := by
    have hsq : ‖u‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [v, dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
    rw [← hsq, hu_norm, one_pow]
  have hMv : M *ᵥ v = (hM.eigenvalues r) • v := hM.mulVec_eigenvectorBasis r
  refine ⟨v, hvv, ?_⟩
  rw [hMv, dotProduct_smul, smul_eq_mul, hvv, mul_one, heig]

private lemma isMatrixConcave_diagonal {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq ι] {h : ι → E → ℝ} (hh : ∀ i, ConcaveOn ℝ Set.univ (h i)) :
    IsMatrixConcave (fun x ↦ Matrix.diagonal fun i ↦ h i x) := by
  refine ⟨fun x ↦ Matrix.isSymm_diagonal _, fun x y a b ha hb hab ↦ ?_⟩
  rw [Matrix.le_iff]
  have hdiag :
      Matrix.diagonal (fun i ↦ h i (a • x + b • y)) -
          (a • Matrix.diagonal (fun i ↦ h i x) + b • Matrix.diagonal (fun i ↦ h i y)) =
        Matrix.diagonal (fun i ↦ h i (a • x + b • y) - (a * h i x + b * h i y)) := by
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add, Matrix.diagonal_sub]
    rfl
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro i
  have hi := (hh i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hi
  linarith

private lemma eigenvaluesInc_last_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hn : 0 < Fintype.card ι) (hD : (Matrix.diagonal d).IsHermitian) :
    hD.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ =
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn)) d := by
  let hne : (Finset.univ : Finset ι).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn)
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hvv, hMv⟩ :=
      exists_unit_eigenvector_eigenvaluesInc hD ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩
    rw [← hMv]
    have hquad : v ⬝ᵥ Matrix.diagonal d *ᵥ v = ∑ i : ι, d i * (v i * v i) := by
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hquad]
    calc ∑ i : ι, d i * (v i * v i)
        ≤ ∑ i : ι, Finset.sup' Finset.univ hne d * (v i * v i) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' d (Finset.mem_univ i))
              (mul_self_nonneg (v i))
      _ = Finset.sup' Finset.univ hne d * (v ⬝ᵥ v) := by
          rw [← Finset.mul_sum]; rfl
      _ = Finset.sup' Finset.univ hne d := by rw [hvv, mul_one]
  · refine Finset.sup'_le hne d fun i _ ↦ ?_
    have : Nonempty ι := Fintype.card_pos_iff.mp hn
    let e : ι → ℝ := Pi.single i 1
    have he_dot : e ⬝ᵥ e = 1 := by simp [e]
    have he_ne : e ≠ 0 := ne_zero_of_dotProduct_self_eq_one he_dot
    have he_quad : e ⬝ᵥ Matrix.diagonal d *ᵥ e = d i := by simp [e]
    have hray : rayleighQuotient (Matrix.diagonal d) e = d i := by
      rw [rayleighQuotient_def, he_quad, he_dot, div_one]
    have hle := hD.rayleighQuotient_le_eigenvaluesInc_last he_ne
    rwa [hray] at hle

private lemma nonneg_sup'_univ_iff {ι : Type*} [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty) (d : ι → ℝ) :
    0 ≤ Finset.sup' Finset.univ hne d ↔ ∃ i : ι, 0 ≤ d i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi.trans (Finset.le_sup' d (Finset.mem_univ i))⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne d
  exact ⟨i, hi ▸ h⟩

private lemma posSemidef_iff_eigenvaluesInc_zero_nonneg {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} (hM : M.IsHermitian) (hn : 0 < Fintype.card p) :
    M.PosSemidef ↔ 0 ≤ hM.eigenvaluesInc ⟨0, hn⟩ := by
  refine ⟨fun hpos ↦ hpos.eigenvaluesInc_nonneg ⟨0, hn⟩, fun h0 ↦ ?_⟩
  rw [hM.posSemidef_iff_eigenvalues_nonneg]
  intro j
  let e : Fin (Fintype.card p) ≃ p := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  have hj : hM.eigenvalues j = hM.eigenvaluesInc (e.symm j).rev := by
    conv_lhs => rw [← e.apply_symm_apply j]
    rw [hM.eigenvalues_apply_equivOfCardEq, hM.eigenvaluesInc_rev_eq_eigenvalues₀]
  rw [hj]
  exact h0.trans (hM.eigenvaluesInc_mono (Nat.zero_le _))

end Helpers

/-! ### 1. Complement of a Polytope (Section III.A) -/

section Polytope

/-- Closed polyhedral obstacle `\overline{\mathcal{S}}_\mathrm{P} = {x | ∀ i, a_i^\top x ≤ b_i}`
(Section III.A). -/
def polytopeObstacle {n p : Type*} [Fintype n] (a : p → (n → ℝ)) (b : p → ℝ) :
    Set (n → ℝ) :=
  {x | ∀ i, a i ⬝ᵥ x ≤ b i}

/-- Definitional characterization of `polytopeObstacle`. -/
theorem polytopeObstacle_def {n p : Type*} [Fintype n] (a : p → (n → ℝ)) (b : p → ℝ) :
    polytopeObstacle a b = {x | ∀ i, a i ⬝ᵥ x ≤ b i} := rfl

@[simp, grind =]
theorem mem_polytopeObstacle_iff {n p : Type*} [Fintype n] {a : p → (n → ℝ)} {b : p → ℝ}
    {x : n → ℝ} :
    x ∈ polytopeObstacle a b ↔ ∀ i, a i ⬝ᵥ x ≤ b i := Iff.rfl

/-- Diagonal affine barrier matrix
`H_\mathrm{P}(x) = \mathrm{diag}(a_1^\top x - b_1, \dots, a_p^\top x - b_p)` for a polyhedral
obstacle (Eq. (12)). -/
def polytopeBarrierMatrix {n p : Type*} [Fintype n] [DecidableEq p]
    (a : p → (n → ℝ)) (b : p → ℝ) (x : n → ℝ) : Matrix p p ℝ :=
  Matrix.diagonal fun i ↦ a i ⬝ᵥ x - b i

/-- Definitional characterization of `polytopeBarrierMatrix`. -/
theorem polytopeBarrierMatrix_def {n p : Type*} [Fintype n] [DecidableEq p]
    (a : p → (n → ℝ)) (b : p → ℝ) (x : n → ℝ) :
    polytopeBarrierMatrix a b x = Matrix.diagonal fun i ↦ a i ⬝ᵥ x - b i := rfl

@[simp, grind =]
theorem polytopeBarrierMatrix_apply_same {n p : Type*} [Fintype n] [DecidableEq p]
    (a : p → (n → ℝ)) (b : p → ℝ) (x : n → ℝ) (i : p) :
    polytopeBarrierMatrix a b x i i = a i ⬝ᵥ x - b i :=
  Matrix.diagonal_apply_eq _ i

theorem polytopeBarrierMatrix_apply_of_ne {n p : Type*} [Fintype n] [DecidableEq p]
    (a : p → (n → ℝ)) (b : p → ℝ) (x : n → ℝ) {i j : p} (hij : i ≠ j) :
    polytopeBarrierMatrix a b x i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

/-- Quadratic form of `polytopeBarrierMatrix` at the standard basis vector `Pi.single i 1`. -/
theorem single_dotProduct_polytopeBarrierMatrix_mulVec {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (a : p → (n → ℝ)) (b : p → ℝ) (x : n → ℝ) (i : p) :
    Pi.single i (1 : ℝ) ⬝ᵥ polytopeBarrierMatrix a b x *ᵥ Pi.single i (1 : ℝ) =
      a i ⬝ᵥ x - b i := by
  simp [polytopeBarrierMatrix]

/-- **Matrix concavity of `polytopeBarrierMatrix`** (Section III.A, Eq. (12)):
since each diagonal entry `x ↦ a i ⬝ᵥ x - b i` is affine, `H_\mathrm{P}` is matrix concave. -/
theorem isMatrixConcave_polytopeBarrierMatrix {n p : Type*} [Fintype n] [DecidableEq p]
    (a : p → (n → ℝ)) (b : p → ℝ) :
    IsMatrixConcave (polytopeBarrierMatrix a b) := by
  refine isMatrixConcave_diagonal fun i ↦ ⟨convex_univ, fun x _ y _ α β _ _ hαβ ↦ ?_⟩
  have hdot : a i ⬝ᵥ (α • x + β • y) = α * (a i ⬝ᵥ x) + β * (a i ⬝ᵥ y) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hb : α * b i + β * b i = b i := by rw [← add_mul, hαβ, one_mul]
  simp only [smul_eq_mul, hdot]
  linarith

/-- **Largest ascending eigenvalue of `polytopeBarrierMatrix`** (Section III.A):
for `0 < Fintype.card p`, `\lambda_p(H_\mathrm{P}(x)) = \max_i (a_i^\top x - b_i)`. -/
theorem eigenvaluesInc_last_polytopeBarrierMatrix {n p : Type*}
    [Fintype n] [Fintype p] [DecidableEq p]
    (a : p → (n → ℝ)) (b : p → ℝ) (hn : 0 < Fintype.card p) (x : n → ℝ) :
    (isHermitian_iff_isSymm.mpr
        ((isMatrixConcave_polytopeBarrierMatrix a b).isSymm x)).eigenvaluesInc
        ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ =
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn))
        fun i ↦ a i ⬝ᵥ x - b i :=
  eigenvaluesInc_last_diagonal (fun i ↦ a i ⬝ᵥ x - b i) hn
    (isHermitian_iff_isSymm.mpr ((isMatrixConcave_polytopeBarrierMatrix a b).isSymm x))

/-- **Polytope safe set as a finite union of halfspaces** (Eq. (13)):
`{x | 0 ≤ \lambda_p(H_\mathrm{P}(x))} = \bigcup_i {x | b_i ≤ a_i^\top x}`. -/
theorem polytopeSafeSet_eq_iUnion {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (a : p → (n → ℝ)) (b : p → ℝ) (hn : 0 < Fintype.card p) :
    {x | 0 ≤ (isHermitian_iff_isSymm.mpr
        ((isMatrixConcave_polytopeBarrierMatrix a b).isSymm x)).eigenvaluesInc
        ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩} =
      ⋃ i : p, {x | b i ≤ a i ⬝ᵥ x} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion,
    eigenvaluesInc_last_polytopeBarrierMatrix a b hn x,
    nonneg_sup'_univ_iff (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn)),
    sub_nonneg]

/-- Every point outside `polytopeObstacle a b` lies in the closed halfspace union
`⋃ i : p, {x | b i ≤ a i ⬝ᵥ x}`. -/
theorem compl_polytopeObstacle_subset {n p : Type*} [Fintype n]
    (a : p → (n → ℝ)) (b : p → ℝ) :
    (polytopeObstacle a b)ᶜ ⊆ ⋃ i : p, {x | b i ≤ a i ⬝ᵥ x} := by
  intro x hx
  rw [Set.mem_compl_iff, mem_polytopeObstacle_iff, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  exact Set.mem_iUnion.mpr ⟨i, le_of_not_ge hi⟩

end Polytope

/-! ### 2. Complement of a Spectrahedron (Section III.B) -/

section Spectrahedron

/-- Pencil `A_0 + ∑_{i : n} x_i • A_i` defining a spectrahedron (Section III.B). -/
def spectrahedronMatrix {n p : Type*} [Fintype n]
    (A₀ : Matrix p p ℝ) (A : n → Matrix p p ℝ) (x : n → ℝ) : Matrix p p ℝ :=
  A₀ + ∑ i : n, x i • A i

/-- Definitional characterization of `spectrahedronMatrix`. -/
theorem spectrahedronMatrix_def {n p : Type*} [Fintype n]
    (A₀ : Matrix p p ℝ) (A : n → Matrix p p ℝ) (x : n → ℝ) :
    spectrahedronMatrix A₀ A x = A₀ + ∑ i : n, x i • A i := rfl

/-- Spectrahedral obstacle `\overline{\mathcal{S}}_\mathrm{Sp} = {x | 0 ≤ A_0 + ∑_i x_i • A_i}`
(Section III.B). -/
def spectrahedronObstacle {n p : Type*} [Fintype n]
    (A₀ : Matrix p p ℝ) (A : n → Matrix p p ℝ) : Set (n → ℝ) :=
  {x | 0 ≤ spectrahedronMatrix A₀ A x}

/-- Definitional characterization of `spectrahedronObstacle`. -/
theorem spectrahedronObstacle_def {n p : Type*} [Fintype n]
    (A₀ : Matrix p p ℝ) (A : n → Matrix p p ℝ) :
    spectrahedronObstacle A₀ A = {x | 0 ≤ spectrahedronMatrix A₀ A x} := rfl

@[simp, grind =]
theorem mem_spectrahedronObstacle_iff {n p : Type*} [Fintype n]
    {A₀ : Matrix p p ℝ} {A : n → Matrix p p ℝ} {x : n → ℝ} :
    x ∈ spectrahedronObstacle A₀ A ↔ 0 ≤ spectrahedronMatrix A₀ A x := Iff.rfl

/-- Negated affine matrix pencil `H_\mathrm{Sp}(x) = -(A_0 + ∑_i x_i • A_i)` (Eq. (14)). -/
def spectrahedronBarrierMatrix {n p : Type*} [Fintype n]
    (A₀ : Matrix p p ℝ) (A : n → Matrix p p ℝ) (x : n → ℝ) : Matrix p p ℝ :=
  -(spectrahedronMatrix A₀ A x)

/-- Definitional characterization of `spectrahedronBarrierMatrix`. -/
theorem spectrahedronBarrierMatrix_def {n p : Type*} [Fintype n]
    (A₀ : Matrix p p ℝ) (A : n → Matrix p p ℝ) (x : n → ℝ) :
    spectrahedronBarrierMatrix A₀ A x = -(spectrahedronMatrix A₀ A x) := rfl

/-- Affine combination identity for `spectrahedronBarrierMatrix`: when `α + β = 1`,
`H_\mathrm{Sp}(α • x + β • y) = α • H_\mathrm{Sp}(x) + β • H_\mathrm{Sp}(y)`. -/
theorem spectrahedronBarrierMatrix_affine_comb {n p : Type*} [Fintype n]
    (A₀ : Matrix p p ℝ) (A : n → Matrix p p ℝ) {x y : n → ℝ} {α β : ℝ} (hαβ : α + β = 1) :
    spectrahedronBarrierMatrix A₀ A (α • x + β • y) =
      α • spectrahedronBarrierMatrix A₀ A x + β • spectrahedronBarrierMatrix A₀ A y := by
  have hsum : ∑ i : n, (α * x i + β * y i) • A i =
      α • (∑ i : n, x i • A i) + β • (∑ i : n, y i • A i) := by
    simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  have hpen : spectrahedronMatrix A₀ A (α • x + β • y) =
      α • spectrahedronMatrix A₀ A x + β • spectrahedronMatrix A₀ A y := by
    calc spectrahedronMatrix A₀ A (α • x + β • y)
        = (α + β) • A₀ + ∑ i : n, (α * x i + β * y i) • A i := by
            rw [hαβ, one_smul]; rfl
      _ = α • spectrahedronMatrix A₀ A x + β • spectrahedronMatrix A₀ A y := by
            rw [add_smul, hsum, spectrahedronMatrix_def, spectrahedronMatrix_def, smul_add,
              smul_add]
            abel
  rw [spectrahedronBarrierMatrix_def, spectrahedronBarrierMatrix_def,
    spectrahedronBarrierMatrix_def, hpen, neg_add, smul_neg, smul_neg]

private lemma isSymm_spectrahedronMatrix {n p : Type*} [Fintype n]
    {A₀ : Matrix p p ℝ} {A : n → Matrix p p ℝ}
    (hA₀ : A₀.IsSymm) (hA : ∀ i, (A i).IsSymm) (x : n → ℝ) :
    (spectrahedronMatrix A₀ A x).IsSymm := by
  rw [← isHermitian_iff_isSymm]
  exact (isHermitian_iff_isSymm.mpr hA₀).add
    (isHermitian_sum Finset.univ (fun i ↦ x i • A i) fun i _ ↦
      (isHermitian_iff_isSymm.mpr (hA i)).smul_real (x i))

/-- **Matrix concavity of `spectrahedronBarrierMatrix`** (Section III.B, Eq. (14)): for symmetric
`A_0` and `A_i`, `H_\mathrm{Sp}` is affine and symmetric, hence matrix concave. -/
theorem isMatrixConcave_spectrahedronBarrierMatrix {n p : Type*} [Fintype n]
    {A₀ : Matrix p p ℝ} {A : n → Matrix p p ℝ}
    (hA₀ : A₀.IsSymm) (hA : ∀ i, (A i).IsSymm) :
    IsMatrixConcave (spectrahedronBarrierMatrix A₀ A) := by
  refine ⟨fun x ↦ (isSymm_spectrahedronMatrix hA₀ hA x).neg, fun x y α β _ _ hαβ ↦ ?_⟩
  rw [spectrahedronBarrierMatrix_affine_comb A₀ A hαβ]

/-- Characterization `H_\mathrm{Sp}(x) \not\prec 0` (`¬ (spectrahedronMatrix A₀ A x).PosDef`) via
nonnegativity of `\lambda_p(H_\mathrm{Sp}(x))` (Section III.B). -/
theorem not_posDef_spectrahedronMatrix_iff {n p : Type*}
    [Fintype n] [Fintype p] [DecidableEq p]
    {A₀ : Matrix p p ℝ} {A : n → Matrix p p ℝ}
    (hA₀ : A₀.IsSymm) (hA : ∀ i, (A i).IsSymm) (hn : 0 < Fintype.card p) (x : n → ℝ) :
    ¬ (spectrahedronMatrix A₀ A x).PosDef ↔
      0 ≤ (isHermitian_iff_isSymm.mpr
          ((isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA).isSymm x)).eigenvaluesInc
          ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  let hM : (spectrahedronMatrix A₀ A x).IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_spectrahedronMatrix hA₀ hA x)
  let hH : (spectrahedronBarrierMatrix A₀ A x).IsHermitian :=
    isHermitian_iff_isSymm.mpr ((isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA).isSymm x)
  have hneg : hH.eigenvaluesInc ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ =
      -hM.eigenvaluesInc ⟨0, hn⟩ := by
    rw [IsHermitian.eigenvaluesInc_congr (spectrahedronBarrierMatrix_def A₀ A x) hH hM.neg,
      hM.eigenvaluesInc_neg]
    have hrev : (⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩ :
        Fin (Fintype.card p)).rev = ⟨0, hn⟩ := Fin.ext (by simp; omega)
    rw [hrev]
  rw [hM.posDef_iff_eigenvalues_pos, hneg]
  let e : Fin (Fintype.card p) ≃ p := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  refine ⟨fun hnot ↦ ?_, fun hle hpos ↦ ?_⟩
  · push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    have heig : hM.eigenvalues j = hM.eigenvaluesInc (e.symm j).rev := by
      conv_lhs => rw [← e.apply_symm_apply j]
      rw [hM.eigenvalues_apply_equivOfCardEq, hM.eigenvaluesInc_rev_eq_eigenvalues₀]
    have hmono : hM.eigenvaluesInc ⟨0, hn⟩ ≤ hM.eigenvalues j := by
      rw [heig]
      exact hM.eigenvaluesInc_mono (Nat.zero_le _)
    linarith
  · have h0 : hM.eigenvalues (e ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩) =
        hM.eigenvaluesInc ⟨0, hn⟩ := by
      rw [hM.eigenvalues_apply_equivOfCardEq, ← hM.eigenvaluesInc_rev_eq_eigenvalues₀]
      congr 1
      exact Fin.ext (by simp; omega)
    have hp := hpos (e ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩)
    linarith

/-- **Spectrahedron safe set as a union of halfspaces over the unit sphere** (Eq. (15)):
`{x | 0 ≤ \lambda_p(H_\mathrm{Sp}(x))} = \bigcup_{v ⬝ᵥ v = 1} {x | 0 ≤ v^\top H_\mathrm{Sp}(x) v}`.
-/
theorem spectrahedronSafeSet_eq_iUnion {n p : Type*}
    [Fintype n] [Fintype p] [DecidableEq p]
    {A₀ : Matrix p p ℝ} {A : n → Matrix p p ℝ}
    (hA₀ : A₀.IsSymm) (hA : ∀ i, (A i).IsSymm) (hn : 0 < Fintype.card p) :
    {x | 0 ≤ (isHermitian_iff_isSymm.mpr
        ((isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA).isSymm x)).eigenvaluesInc
        ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩} =
      ⋃ v ∈ {v : p → ℝ | v ⬝ᵥ v = 1},
        {x | 0 ≤ v ⬝ᵥ spectrahedronBarrierMatrix A₀ A x *ᵥ v} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  let hHx : (spectrahedronBarrierMatrix A₀ A x).IsHermitian :=
    isHermitian_iff_isSymm.mpr ((isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA).isSymm x)
  refine ⟨fun hnonneg ↦ ?_, fun ⟨v, hv_unit, hv_quad⟩ ↦ ?_⟩
  · obtain ⟨v, hv_unit, hv_eq⟩ :=
      exists_unit_eigenvector_eigenvaluesInc hHx ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩
    exact ⟨v, hv_unit, hv_eq.symm ▸ hnonneg⟩
  · have : Nonempty p := Fintype.card_pos_iff.mp hn
    have hv_ne : v ≠ 0 := ne_zero_of_dotProduct_self_eq_one hv_unit
    have hray : rayleighQuotient (spectrahedronBarrierMatrix A₀ A x) v =
        v ⬝ᵥ spectrahedronBarrierMatrix A₀ A x *ᵥ v := by
      rw [rayleighQuotient_def, hv_unit, div_one]
    have hle := hHx.rayleighQuotient_le_eigenvaluesInc_last hv_ne
    rw [hray] at hle
    exact hv_quad.trans hle

/-- Every point outside `spectrahedronObstacle A₀ A` lies in the spectrahedron safe set. -/
theorem compl_spectrahedronObstacle_subset {n p : Type*}
    [Fintype n] [Fintype p] [DecidableEq p]
    {A₀ : Matrix p p ℝ} {A : n → Matrix p p ℝ}
    (hA₀ : A₀.IsSymm) (hA : ∀ i, (A i).IsSymm) (hn : 0 < Fintype.card p) :
    (spectrahedronObstacle A₀ A)ᶜ ⊆
      {x | 0 ≤ (isHermitian_iff_isSymm.mpr
          ((isMatrixConcave_spectrahedronBarrierMatrix hA₀ hA).isSymm x)).eigenvaluesInc
          ⟨Fintype.card p - 1, Nat.sub_lt hn zero_lt_one⟩} := by
  intro x hx
  rw [Set.mem_compl_iff, mem_spectrahedronObstacle_iff, Matrix.le_iff, sub_zero] at hx
  rw [Set.mem_ofPred_eq, ← not_posDef_spectrahedronMatrix_iff hA₀ hA hn x]
  exact fun hpd ↦ hx hpd.posSemidef

end Spectrahedron

/-! ### 3. Union of Convex Sets (Section III.C) -/

section UnionOfConvexSets

/-- **Concavity of the smallest eigenvalue and scalar safe-set reduction** (Lemma 3.1): for a
matrix concave mapping `H : E → Matrix p p ℝ` with `0 < Fintype.card p`, `x ↦ \lambda_1(H(x))` is
concave on `Set.univ` and `{x | 0 ≤ H x} = {x | 0 ≤ \lambda_1(H(x))}`. -/
theorem lambda_min_concave_and_safe_set {E p : Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype p] [DecidableEq p]
    {H : E → Matrix p p ℝ} (hn : 0 < Fintype.card p) (hH : IsMatrixConcave H) :
    ConcaveOn ℝ Set.univ
        (fun x ↦ (isHermitian_iff_isSymm.mpr (hH.isSymm x)).eigenvaluesInc ⟨0, hn⟩) ∧
      {x | 0 ≤ H x} =
        {x | 0 ≤ (isHermitian_iff_isSymm.mpr (hH.isSymm x)).eigenvaluesInc ⟨0, hn⟩} := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_⟩
  · have : Nonempty p := Fintype.card_pos_iff.mp hn
    let hHxy : (H (a • x + b • y)).IsHermitian :=
      isHermitian_iff_isSymm.mpr (hH.isSymm (a • x + b • y))
    let hHx : (H x).IsHermitian := isHermitian_iff_isSymm.mpr (hH.isSymm x)
    let hHy : (H y).IsHermitian := isHermitian_iff_isSymm.mpr (hH.isSymm y)
    obtain ⟨v, hv_unit, hv_eq⟩ := exists_unit_eigenvector_eigenvaluesInc hHxy ⟨0, hn⟩
    have hv_ne : v ≠ 0 := ne_zero_of_dotProduct_self_eq_one hv_unit
    have hquad_conc := ((isMatrixConcave_iff_forall_dotProduct_mulVec_concaveOn.mp hH).2 v).2
      (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hray_x : hHx.eigenvaluesInc ⟨0, hn⟩ ≤ v ⬝ᵥ H x *ᵥ v := by
      have h := hHx.eigenvaluesInc_zero_le_rayleighQuotient hv_ne
      rwa [rayleighQuotient_def, hv_unit, div_one] at h
    have hray_y : hHy.eigenvaluesInc ⟨0, hn⟩ ≤ v ⬝ᵥ H y *ᵥ v := by
      have h := hHy.eigenvaluesInc_zero_le_rayleighQuotient hv_ne
      rwa [rayleighQuotient_def, hv_unit, div_one] at h
    simp only [smul_eq_mul] at hquad_conc ⊢
    have ha_le : a * hHx.eigenvaluesInc ⟨0, hn⟩ ≤ a * (v ⬝ᵥ H x *ᵥ v) :=
      mul_le_mul_of_nonneg_left hray_x ha
    have hb_le : b * hHy.eigenvaluesInc ⟨0, hn⟩ ≤ b * (v ⬝ᵥ H y *ᵥ v) :=
      mul_le_mul_of_nonneg_left hray_y hb
    linarith [hv_eq]
  · ext x
    simp only [Set.mem_ofPred_eq, Matrix.le_iff, sub_zero]
    exact posSemidef_iff_eigenvaluesInc_zero_nonneg (isHermitian_iff_isSymm.mpr (hH.isSymm x)) hn

/-- Diagonal barrier matrix `H_\cup(x) = \mathrm{diag}(h_1(x), \dots, h_Q(x))` with
`h_i(x) = \lambda_1(H_i(x))` for a finite family of matrix concave mappings (Eq. (16)). -/
noncomputable def unionBarrierMatrix {E Q : Type*} {p : Q → Type*}
    [AddCommGroup E] [Module ℝ E] [DecidableEq Q]
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    {H : ∀ i : Q, E → Matrix (p i) (p i) ℝ}
    (hpi : ∀ i : Q, 0 < Fintype.card (p i))
    (hH : ∀ i : Q, IsMatrixConcave (H i)) (x : E) : Matrix Q Q ℝ :=
  Matrix.diagonal fun i : Q ↦
    (isHermitian_iff_isSymm.mpr ((hH i).isSymm x)).eigenvaluesInc ⟨0, hpi i⟩

/-- Definitional characterization of `unionBarrierMatrix`. -/
theorem unionBarrierMatrix_def {E Q : Type*} {p : Q → Type*}
    [AddCommGroup E] [Module ℝ E] [DecidableEq Q]
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    {H : ∀ i : Q, E → Matrix (p i) (p i) ℝ}
    (hpi : ∀ i : Q, 0 < Fintype.card (p i))
    (hH : ∀ i : Q, IsMatrixConcave (H i)) (x : E) :
    unionBarrierMatrix hpi hH x =
      Matrix.diagonal fun i : Q ↦
        (isHermitian_iff_isSymm.mpr ((hH i).isSymm x)).eigenvaluesInc ⟨0, hpi i⟩ := rfl

@[simp, grind =]
theorem unionBarrierMatrix_apply_same {E Q : Type*} {p : Q → Type*}
    [AddCommGroup E] [Module ℝ E] [DecidableEq Q]
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    {H : ∀ i : Q, E → Matrix (p i) (p i) ℝ}
    (hpi : ∀ i : Q, 0 < Fintype.card (p i))
    (hH : ∀ i : Q, IsMatrixConcave (H i)) (x : E) (i : Q) :
    unionBarrierMatrix hpi hH x i i =
      (isHermitian_iff_isSymm.mpr ((hH i).isSymm x)).eigenvaluesInc ⟨0, hpi i⟩ :=
  Matrix.diagonal_apply_eq _ i

theorem unionBarrierMatrix_apply_of_ne {E Q : Type*} {p : Q → Type*}
    [AddCommGroup E] [Module ℝ E] [DecidableEq Q]
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    {H : ∀ i : Q, E → Matrix (p i) (p i) ℝ}
    (hpi : ∀ i : Q, 0 < Fintype.card (p i))
    (hH : ∀ i : Q, IsMatrixConcave (H i)) (x : E) {i j : Q} (hij : i ≠ j) :
    unionBarrierMatrix hpi hH x i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

/-- Quadratic form of `unionBarrierMatrix` at the standard basis vector `Pi.single i 1`. -/
theorem single_dotProduct_unionBarrierMatrix_mulVec {E Q : Type*} {p : Q → Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype Q] [DecidableEq Q]
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    {H : ∀ i : Q, E → Matrix (p i) (p i) ℝ}
    (hpi : ∀ i : Q, 0 < Fintype.card (p i))
    (hH : ∀ i : Q, IsMatrixConcave (H i)) (x : E) (i : Q) :
    Pi.single i (1 : ℝ) ⬝ᵥ unionBarrierMatrix hpi hH x *ᵥ Pi.single i (1 : ℝ) =
      (isHermitian_iff_isSymm.mpr ((hH i).isSymm x)).eigenvaluesInc ⟨0, hpi i⟩ := by
  simp [unionBarrierMatrix]

/-- **Matrix concavity of `unionBarrierMatrix`** (Section III.C, Eq. (16)):
since each `h_i(x) = \lambda_1(H_i(x))` is concave, `H_\cup(x) = \mathrm{diag}(h_1(x), \dots)`
is matrix concave. -/
theorem isMatrixConcave_unionBarrierMatrix {E Q : Type*} {p : Q → Type*}
    [AddCommGroup E] [Module ℝ E] [DecidableEq Q]
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    {H : ∀ i : Q, E → Matrix (p i) (p i) ℝ}
    (hpi : ∀ i : Q, 0 < Fintype.card (p i))
    (hH : ∀ i : Q, IsMatrixConcave (H i)) :
    IsMatrixConcave (unionBarrierMatrix hpi hH) :=
  isMatrixConcave_diagonal fun i ↦ (lambda_min_concave_and_safe_set (hpi i) (hH i)).1

/-- **Largest ascending eigenvalue of `unionBarrierMatrix`** (Section III.C, Eq. (16)):
for `0 < Fintype.card Q`, `\lambda_Q(H_\cup(x)) = \max_i \lambda_1(H_i(x))`. -/
theorem eigenvaluesInc_last_unionBarrierMatrix {E Q : Type*} {p : Q → Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype Q] [DecidableEq Q]
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    {H : ∀ i : Q, E → Matrix (p i) (p i) ℝ}
    (hQ : 0 < Fintype.card Q) (hpi : ∀ i : Q, 0 < Fintype.card (p i))
    (hH : ∀ i : Q, IsMatrixConcave (H i)) (x : E) :
    (isHermitian_iff_isSymm.mpr
        ((isMatrixConcave_unionBarrierMatrix hpi hH).isSymm x)).eigenvaluesInc
        ⟨Fintype.card Q - 1, Nat.sub_lt hQ zero_lt_one⟩ =
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hQ))
        fun i : Q ↦ (isHermitian_iff_isSymm.mpr ((hH i).isSymm x)).eigenvaluesInc ⟨0, hpi i⟩ :=
  eigenvaluesInc_last_diagonal _ hQ
    (isHermitian_iff_isSymm.mpr ((isMatrixConcave_unionBarrierMatrix hpi hH).isSymm x))

/-- **Safe-set union identity for `unionBarrierMatrix`** (Section III.C, Eq. (16)):
`{x | 0 ≤ \lambda_Q(H_\cup(x))} = \bigcup_i {x | 0 ≤ H_i(x)}`. -/
theorem unionSafeSet_eq {E Q : Type*} {p : Q → Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype Q] [DecidableEq Q]
    [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    {H : ∀ i : Q, E → Matrix (p i) (p i) ℝ}
    (hQ : 0 < Fintype.card Q) (hpi : ∀ i : Q, 0 < Fintype.card (p i))
    (hH : ∀ i : Q, IsMatrixConcave (H i)) :
    {x | 0 ≤ (isHermitian_iff_isSymm.mpr
        ((isMatrixConcave_unionBarrierMatrix hpi hH).isSymm x)).eigenvaluesInc
        ⟨Fintype.card Q - 1, Nat.sub_lt hQ zero_lt_one⟩} =
      ⋃ i : Q, {x | 0 ≤ H i x} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion,
    eigenvaluesInc_last_unionBarrierMatrix hQ hpi hH x,
    nonneg_sup'_univ_iff (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hQ))]
  refine exists_congr fun i ↦ ?_
  have hset := (lambda_min_concave_and_safe_set (hpi i) (hH i)).2
  exact (Set.ext_iff.mp hset x).symm

end UnionOfConvexSets

end Papers.arxiv_2610_12324
