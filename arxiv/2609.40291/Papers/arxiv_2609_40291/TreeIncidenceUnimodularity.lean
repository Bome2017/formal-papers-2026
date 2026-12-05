module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.TreePacking
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2609_40291.KinematicsAndLowPoint

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Proper-Time Coordinate Transformations and WQFT Tree Incidence Unimodularity

This module formalizes the proper-time difference coordinate transformation, WQFT spanning-tree
incidence matrix unimodularity, the four-vertex star coordinate example, and the worldline
energy-conservation exponent identity from Footnote 8 and Section 5.0 of `arXiv:2609.40291v1`,
proved under standard Lean axioms:

- **Proper-time difference coordinate transformation**: `diffCoordMatrix n`, `diffCoordInvMatrix n`,
  `det_diffCoordMatrix`, and unit Jacobian `abs_det_diffCoord_perm_conj` under vertex permutations.
- **WQFT tree incidence unimodularity**: `treeLastVertex`, `treeCoordMatrix`, unit Jacobian
  `abs_det_treeCoordMatrix_mul_diffCoordInv_eq_one` proved via
  `Graph.Orientation.det_reducedIncidenceMatrix_eq_one_or_neg_one`, and the worked four-vertex star
  example (`fourStarIncidenceMatrix`, `fourStarCoordChange`).
- **Worldline energy conservation**: `wqft_energy_exponent_eq` matching the worldline edge-energy
  exponent `-2 m ∑_{i < j} (τ_i - τ_j) ω_{ij}` with the QFT Schwinger exponent `∑_i τ_i D_i`.

## Main declarations

- `Papers.«arxiv-2609.40291».diffCoordMatrix`, `Papers.«arxiv-2609.40291».diffCoordInvMatrix`,
  `Papers.«arxiv-2609.40291».diffCoordMatrix_mul_inv`,
  `Papers.«arxiv-2609.40291».diffCoordInvMatrix_mul`,
  `Papers.«arxiv-2609.40291».det_diffCoordMatrix`,
  `Papers.«arxiv-2609.40291».abs_det_diffCoord_perm_conj`.
- `Papers.«arxiv-2609.40291».treeLastVertex`, `Papers.«arxiv-2609.40291».treeCoordMatrix`,
  `Papers.«arxiv-2609.40291».treeCoordMatrix_mulVec_of_ne_last`,
  `Papers.«arxiv-2609.40291».abs_det_treeCoordMatrix_eq_one`,
  `Papers.«arxiv-2609.40291».abs_det_treeCoordMatrix_mul_diffCoordInv_eq_one`,
  `Papers.«arxiv-2609.40291».fourStarIncidenceMatrix`,
  `Papers.«arxiv-2609.40291».fourStarCoordChange`,
  `Papers.«arxiv-2609.40291».det_fourStarCoordChange_mul_diffCoordInv`,
  `Papers.«arxiv-2609.40291».wqft_energy_exponent_eq`.

## Source correspondence

- `arXiv:2609.40291v1`, Footnote `foot:Measures` and Section 5.0 (`WQFT integrand`,
  `eq:XWQFTExample`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open Matrix
open scoped BigOperators Graph

/-! ### Proper-time difference coordinate matrix and permutation unimodularity -/

/-- Consecutive proper-time difference matrix `M` on `n + 1` vertices: row `i` (`i < n`) sends
`τ` to `τ_i - τ_{i+1}`, and the last row `Fin.last n` sends `τ` to `τ_n`. -/
def diffCoordMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) - (if (i : ℕ) + 1 = (j : ℕ) then 1 else 0)

/-- Unfolding characterization of `diffCoordMatrix`. -/
lemma diffCoordMatrix_def (n : ℕ) :
    diffCoordMatrix n =
      Matrix.of fun (i j : Fin (n + 1)) ↦
        (if i = j then (1 : ℝ) else 0) - (if (i : ℕ) + 1 = (j : ℕ) then 1 else 0) := by
  rfl

/-- Entrywise evaluation of `diffCoordMatrix`. -/
@[simp]
lemma diffCoordMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    diffCoordMatrix n i j =
      (if i = j then 1 else 0) - (if (i : ℕ) + 1 = (j : ℕ) then 1 else 0) := by
  rfl

/-- Upper-triangular inverse matrix `M⁻¹` of `diffCoordMatrix n`, with entries `1` for `i ≤ j`
and `0` otherwise. -/
def diffCoordInvMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then 1 else 0

/-- Unfolding characterization of `diffCoordInvMatrix`. -/
lemma diffCoordInvMatrix_def (n : ℕ) :
    diffCoordInvMatrix n = Matrix.of fun (i j : Fin (n + 1)) ↦ if i ≤ j then (1 : ℝ) else 0 := by
  rfl

/-- Entrywise evaluation of `diffCoordInvMatrix`. -/
@[simp]
lemma diffCoordInvMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    diffCoordInvMatrix n i j = if i ≤ j then 1 else 0 := by
  rfl

/-- Right-inverse identity `M M⁻¹ = I` for the proper-time difference coordinate matrix. -/
@[simp]
theorem diffCoordMatrix_mul_inv (n : ℕ) :
    diffCoordMatrix n * diffCoordInvMatrix n = 1 := by
  ext i k
  have hi_lt := i.isLt
  have hk_lt := k.isLt
  simp only [Matrix.mul_apply, diffCoordMatrix_apply, diffCoordInvMatrix_apply, Matrix.one_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  have hsum :
      (∑ j : Fin (n + 1), if (i : ℕ) + 1 = (j : ℕ) then (if j ≤ k then (1 : ℝ) else 0) else 0) =
        if (i : ℕ) + 1 ≤ (k : ℕ) then 1 else 0 := by
    by_cases hi : (i : ℕ) < n
    · have hmem : (⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩ : Fin (n + 1)) ∈ Finset.univ :=
        Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩]
      · simp [Fin.le_iff_val_le_val]
      · intro j _ hj
        have hne : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h hmem).elim
    · have h1 : ¬ ((i : ℕ) + 1 ≤ (k : ℕ)) := by omega
      simp only [h1, ite_false]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj_lt := j.isLt
      have hne : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
      simp [hne]
  rw [hsum]
  simp only [Fin.le_iff_val_le_val, Fin.ext_iff]
  split_ifs <;> norm_num <;> omega

/-- Left-inverse identity `M⁻¹ M = I` for the proper-time difference coordinate matrix. -/
@[simp]
theorem diffCoordInvMatrix_mul (n : ℕ) :
    diffCoordInvMatrix n * diffCoordMatrix n = 1 := by
  ext i k
  have hi_lt := i.isLt
  have hk_lt := k.isLt
  simp only [Matrix.mul_apply, diffCoordInvMatrix_apply, diffCoordMatrix_apply, Matrix.one_apply,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hsum :
      (∑ j : Fin (n + 1), if (j : ℕ) + 1 = (k : ℕ) then (if i ≤ j then (1 : ℝ) else 0) else 0) =
        if (i : ℕ) + 1 ≤ (k : ℕ) then 1 else 0 := by
    by_cases hk : 0 < (k : ℕ)
    · have hklt : (k : ℕ) - 1 < n + 1 := by omega
      rw [Finset.sum_eq_single ⟨(k : ℕ) - 1, hklt⟩]
      · have heq : ((k : ℕ) - 1) + 1 = (k : ℕ) := by omega
        simp only [Fin.le_iff_val_le_val, heq, ite_true]
        split_ifs <;> norm_num <;> omega
      · intro j _ hj
        have hne : (j : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hj (Fin.ext (by simp; omega))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have h1 : ¬ ((i : ℕ) + 1 ≤ (k : ℕ)) := by omega
      simp only [h1, ite_false]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (j : ℕ) + 1 ≠ (k : ℕ) := by omega
      simp [hne]
  rw [hsum]
  simp only [Fin.le_iff_val_le_val, Fin.ext_iff]
  split_ifs <;> norm_num <;> omega

/-- Action of `diffCoordMatrix n` on a proper-time vector `τ : Fin (n + 1) → ℝ`: row `i` (`i < n`)
evaluates `τ_i - τ_{i+1}` and the final row `Fin.last n` evaluates `τ_n`. -/
theorem diffCoordMatrix_mulVec (n : ℕ) (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (diffCoordMatrix n *ᵥ τ) i =
      if hi : (i : ℕ) < n then τ i - τ ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩
      else τ (Fin.last n) := by
  simp only [mulVec, dotProduct, diffCoordMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  split_ifs with hi
  · congr 1
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi 1⟩]
    · simp
    · intro j _ hj
      have hne : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hi_lt := i.isLt
    have hilast : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    rw [hilast]
    have hzero : (∑ x : Fin (n + 1), if n + 1 = (x : ℕ) then τ x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx_lt := x.isLt
      have hne : n + 1 ≠ (x : ℕ) := by omega
      simp [hne]
    simp [Fin.val_last, hzero]

/-- The proper-time difference coordinate matrix `diffCoordMatrix n` has determinant `1`. -/
@[simp]
theorem det_diffCoordMatrix (n : ℕ) : (diffCoordMatrix n).det = 1 := by
  have htri : (diffCoordMatrix n).BlockTriangular id := by
    intro i j hij
    have hjlt : (j : ℕ) < (i : ℕ) := hij
    have h1 : i ≠ j := Fin.ne_of_gt hij
    have h2 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    simp [diffCoordMatrix_apply, h1, h2]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [diffCoordMatrix_apply]

/-- The inverse coordinate matrix `diffCoordInvMatrix n` has determinant `1`. -/
@[simp]
theorem det_diffCoordInvMatrix (n : ℕ) : (diffCoordInvMatrix n).det = 1 := by
  have htri : (diffCoordInvMatrix n).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    rw [diffCoordInvMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hij)]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [diffCoordInvMatrix_apply]

/-- Unimodularity of the proper-time difference measure under arbitrary vertex permutations:
`|det(M P_σ M⁻¹)| = 1`. -/
theorem abs_det_diffCoord_perm_conj (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    |(diffCoordMatrix n * σ.permMatrix ℝ * diffCoordInvMatrix n).det| = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, det_diffCoordMatrix, det_diffCoordInvMatrix, one_mul,
    mul_one, Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-! ### WQFT tree incidence matrix unimodularity, 4-star example, and energy conservation -/

/-- The final vertex `Fin.last n` viewed as a vertex of a spanning graph `T` on `Fin (n + 1)`
with `V(T) = Set.univ`. -/
def treeLastVertex {n : ℕ} {E : Type*} {T : Graph (Fin (n + 1)) E} (hV : V(T) = Set.univ) :
    V(T) :=
  ⟨Fin.last n, hV ▸ Set.mem_univ _⟩

/-- Unfolding characterization of `treeLastVertex`. -/
lemma treeLastVertex_def {n : ℕ} {E : Type*} {T : Graph (Fin (n + 1)) E} (hV : V(T) = Set.univ) :
    treeLastVertex hV = ⟨Fin.last n, hV ▸ Set.mem_univ _⟩ := by
  rfl

/-- Underlying vertex value of `treeLastVertex`. -/
@[simp]
lemma treeLastVertex_val {n : ℕ} {E : Type*} {T : Graph (Fin (n + 1)) E} (hV : V(T) = Set.univ) :
    (treeLastVertex hV).1 = Fin.last n := by
  rfl

/-- Extended `(n + 1) × (n + 1)` tree proper-time coordinate matrix associated with an oriented
graph `o : T.Orientation` on `V(T) = Set.univ` and an indexing `e` of `E(T)` by the `n` non-last
vertices: its first `n` rows are `(o.incidenceMatrix ℝ)ᵀ` and its final row selects `τ_n`. -/
noncomputable def treeCoordMatrix {n : ℕ} {E : Type*} {T : Graph (Fin (n + 1)) E}
    (o : T.Orientation) (hV : V(T) = Set.univ)
    (e : {v : V(T) // v ≠ treeLastVertex hV} ≃ E(T)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i = Fin.last n then
      if j = Fin.last n then 1 else 0
    else
      o.incidenceMatrix ℝ ⟨j, hV ▸ Set.mem_univ j⟩
        (e ⟨⟨i, hV ▸ Set.mem_univ i⟩,
          fun h ↦ hi ((congr_arg Subtype.val h).trans (treeLastVertex_val hV))⟩)

/-- Unfolding characterization of `treeCoordMatrix`. -/
lemma treeCoordMatrix_def {n : ℕ} {E : Type*} {T : Graph (Fin (n + 1)) E}
    (o : T.Orientation) (hV : V(T) = Set.univ)
    (e : {v : V(T) // v ≠ treeLastVertex hV} ≃ E(T)) :
    treeCoordMatrix o hV e =
      Matrix.of fun (i j : Fin (n + 1)) ↦
        if hi : i = Fin.last n then
          if j = Fin.last n then (1 : ℝ) else 0
        else
          o.incidenceMatrix ℝ ⟨j, hV ▸ Set.mem_univ j⟩
            (e ⟨⟨i, hV ▸ Set.mem_univ i⟩,
              fun h ↦ hi ((congr_arg Subtype.val h).trans (treeLastVertex_val hV))⟩) := by
  rfl

/-- Final row of `treeCoordMatrix` is the unit basis vector at `Fin.last n`. -/
@[simp]
lemma treeCoordMatrix_apply_last {n : ℕ} {E : Type*} {T : Graph (Fin (n + 1)) E}
    (o : T.Orientation) (hV : V(T) = Set.univ)
    (e : {v : V(T) // v ≠ treeLastVertex hV} ≃ E(T)) (j : Fin (n + 1)) :
    treeCoordMatrix o hV e (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
  simp [treeCoordMatrix_def]

/-- Non-final rows of `treeCoordMatrix` match the transpose of `o.incidenceMatrix ℝ`. -/
lemma treeCoordMatrix_apply_of_ne_last {n : ℕ} {E : Type*} {T : Graph (Fin (n + 1)) E}
    (o : T.Orientation) (hV : V(T) = Set.univ)
    (e : {v : V(T) // v ≠ treeLastVertex hV} ≃ E(T))
    {i : Fin (n + 1)} (hi : i ≠ Fin.last n) (j : Fin (n + 1)) :
    treeCoordMatrix o hV e i j =
      o.incidenceMatrix ℝ ⟨j, hV ▸ Set.mem_univ j⟩
        (e ⟨⟨i, hV ▸ Set.mem_univ i⟩,
          fun h ↦ hi ((congr_arg Subtype.val h).trans (treeLastVertex_val hV))⟩) := by
  simp [treeCoordMatrix_def, hi]

/-- On the final row `Fin.last n`, `treeCoordMatrix o hV e *ᵥ τ` evaluates `τ (Fin.last n)`. -/
@[simp]
theorem treeCoordMatrix_mulVec_last {n : ℕ} {E : Type*} {T : Graph (Fin (n + 1)) E}
    (o : T.Orientation) (hV : V(T) = Set.univ)
    (e : {v : V(T) // v ≠ treeLastVertex hV} ≃ E(T)) (τ : Fin (n + 1) → ℝ) :
    (treeCoordMatrix o hV e *ᵥ τ) (Fin.last n) = τ (Fin.last n) := by
  simp [mulVec, dotProduct]

/-- On each of the first `n` rows (`i ≠ Fin.last n`), `treeCoordMatrix o hV e *ᵥ τ` evaluates the
oriented edge proper-time difference `τ_{tail(e_i)} - τ_{head(e_i)}`. -/
theorem treeCoordMatrix_mulVec_of_ne_last {n : ℕ} {E : Type*} {T : Graph (Fin (n + 1)) E}
    (o : T.Orientation) (hV : V(T) = Set.univ)
    (e : {v : V(T) // v ≠ treeLastVertex hV} ≃ E(T)) (τ : Fin (n + 1) → ℝ)
    {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    (treeCoordMatrix o hV e *ᵥ τ) i =
      τ (o.tail (e ⟨⟨i, hV ▸ Set.mem_univ i⟩,
          fun h ↦ hi ((congr_arg Subtype.val h).trans (treeLastVertex_val hV))⟩)).1 -
        τ (o.head (e ⟨⟨i, hV ▸ Set.mem_univ i⟩,
          fun h ↦ hi ((congr_arg Subtype.val h).trans (treeLastVertex_val hV))⟩)).1 := by
  let _ : Fintype V(T) := Fintype.ofFinite V(T)
  set k : {v : V(T) // v ≠ treeLastVertex hV} :=
    ⟨⟨i, hV ▸ Set.mem_univ i⟩,
      fun h ↦ hi ((congr_arg Subtype.val h).trans (treeLastVertex_val hV))⟩
  let equivV : Fin (n + 1) ≃ V(T) :=
    { toFun := fun j ↦ ⟨j, hV ▸ Set.mem_univ j⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hsum :
      (treeCoordMatrix o hV e *ᵥ τ) i =
        ((fun v : V(T) ↦ τ v.1) ᵥ* o.incidenceMatrix ℝ) (e k) := by
    simp only [mulVec, vecMul, dotProduct, treeCoordMatrix_apply_of_ne_last o hV e hi]
    refine Equiv.sum_comp equivV
      (fun v : V(T) ↦ o.incidenceMatrix ℝ v (e k) * τ v.1) |>.trans ?_
    refine Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
  rw [hsum, o.vecMul_incidenceMatrix_apply]

/-- Transition identity relating tree proper-time coordinates to consecutive difference coordinates
via `treeCoordMatrix o hV e * diffCoordInvMatrix n`. -/
theorem treeCoordMatrix_mul_diffCoordInv_mulVec {n : ℕ} {E : Type*} {T : Graph (Fin (n + 1)) E}
    (o : T.Orientation) (hV : V(T) = Set.univ)
    (e : {v : V(T) // v ≠ treeLastVertex hV} ≃ E(T)) (τ : Fin (n + 1) → ℝ) :
    (treeCoordMatrix o hV e * diffCoordInvMatrix n) *ᵥ (diffCoordMatrix n *ᵥ τ) =
      treeCoordMatrix o hV e *ᵥ τ := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, diffCoordInvMatrix_mul, Matrix.mul_one]

private theorem det_eq_mul_det_submatrix_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u : ι) (hu : ∀ j, j ≠ u → M u j = 0) :
    M.det = M u u * (M.submatrix (Subtype.val : {x : ι // x ≠ u} → ι) Subtype.val).det := by
  let k : ℕ := Fintype.card {x : ι // x ≠ u}
  let ψ : Fin k ≃ {x : ι // x ≠ u} := (Fintype.equivFin {x : ι // x ≠ u}).symm
  let φ : Fin (k + 1) ≃ ι :=
    (finSuccEquiv' (0 : Fin (k + 1))).trans ((Equiv.optionCongr ψ).trans (Equiv.optionSubtypeNe u))
  have hφ0 : φ 0 = u := by simp [φ]
  have hφsucc : ∀ i : Fin k, φ i.succ = (ψ i).1 := fun i ↦ by
    dsimp [φ]
    rw [← Fin.succAbove_zero, finSuccEquiv'_succAbove]
    rfl
  rw [← Matrix.det_submatrix_equiv_self φ M, Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · have hsub : (M.submatrix φ φ).submatrix Fin.succ (0 : Fin (k + 1)).succAbove =
        (M.submatrix (Subtype.val : {x : ι // x ≠ u} → ι) Subtype.val).submatrix ψ ψ := by
      ext i j
      simp [hφsucc]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, hφ0, hsub,
      Matrix.det_submatrix_equiv_self ψ]
  · intro j _ hj
    have hne : φ j ≠ u := hφ0 ▸ φ.injective.ne hj
    simp [hφ0, hu (φ j) hne]
  · intro h; exact (h (Finset.mem_univ 0)).elim

/-- For any spanning tree `T : Graph (Fin (n + 1)) E` on `V(T) = Set.univ`, the extended tree
coordinate matrix `treeCoordMatrix o hV e` has determinant `1` or `-1`. -/
theorem det_treeCoordMatrix_eq_one_or_neg_one {n : ℕ} {E : Type*} {T : Graph (Fin (n + 1)) E}
    (hT : T.IsTree) (o : T.Orientation) (hV : V(T) = Set.univ)
    (e : {v : V(T) // v ≠ treeLastVertex hV} ≃ E(T)) :
    (treeCoordMatrix o hV e).det = 1 ∨ (treeCoordMatrix o hV e).det = -1 := by
  let _ : Fintype V(T) := Fintype.ofFinite V(T)
  have hexp := det_eq_mul_det_submatrix_ne (treeCoordMatrix o hV e) (Fin.last n) fun j hj ↦ by
    simp [hj]
  simp only [treeCoordMatrix_apply_last, ↓reduceIte, one_mul] at hexp
  let ψ : {v : V(T) // v ≠ treeLastVertex hV} ≃ {x : Fin (n + 1) // x ≠ Fin.last n} :=
    { toFun := fun v ↦ ⟨v.1.1, fun h ↦ v.2 (Subtype.ext (h.trans (treeLastVertex_val hV).symm))⟩
      invFun := fun x ↦
        ⟨⟨x.1, hV ▸ Set.mem_univ x.1⟩,
          fun h ↦ x.2 ((congr_arg Subtype.val h).trans (treeLastVertex_val hV))⟩
      left_inv := fun v ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun x ↦ Subtype.ext rfl }
  have hsub :
      ((treeCoordMatrix o hV e).submatrix
        (Subtype.val : {x : Fin (n + 1) // x ≠ Fin.last n} → Fin (n + 1)) Subtype.val).submatrix
        ψ ψ =
      ((o.reducedIncidenceMatrix (treeLastVertex hV) ℝ).submatrix id e)ᵀ := by
    ext v w
    have hv : v.1.1 ≠ Fin.last n :=
      fun h ↦ v.2 (Subtype.ext (h.trans (treeLastVertex_val hV).symm))
    simp [ψ, treeCoordMatrix_apply_of_ne_last o hV e hv]
  have hdet_eq :
      (treeCoordMatrix o hV e).det =
        ((o.reducedIncidenceMatrix (treeLastVertex hV) ℝ).submatrix id e).det := by
    rw [hexp, ← Matrix.det_submatrix_equiv_self ψ, hsub, Matrix.det_transpose]
  rw [hdet_eq]
  exact o.det_reducedIncidenceMatrix_eq_one_or_neg_one hT (treeLastVertex hV) e

/-- The extended tree coordinate matrix `treeCoordMatrix o hV e` of any spanning tree on
`Fin (n + 1)` has unit absolute determinant `|det| = 1`. -/
theorem abs_det_treeCoordMatrix_eq_one {n : ℕ} {E : Type*} {T : Graph (Fin (n + 1)) E}
    (hT : T.IsTree) (o : T.Orientation) (hV : V(T) = Set.univ)
    (e : {v : V(T) // v ≠ treeLastVertex hV} ≃ E(T)) :
    |(treeCoordMatrix o hV e).det| = 1 := by
  rcases det_treeCoordMatrix_eq_one_or_neg_one hT o hV e with h | h <;> simp [h]

/-- **WQFT Spanning-Tree Measure Unimodularity**: changing variables from consecutive proper-time
differences `Δτ` to the edge proper-time differences `Δτ_g` of any oriented spanning tree `T` has
unit Jacobian `|det(treeCoordMatrix * M⁻¹)| = 1`. -/
theorem abs_det_treeCoordMatrix_mul_diffCoordInv_eq_one {n : ℕ} {E : Type*}
    {T : Graph (Fin (n + 1)) E} (hT : T.IsTree) (o : T.Orientation)
    (hV : V(T) = Set.univ) (e : {v : V(T) // v ≠ treeLastVertex hV} ≃ E(T)) :
    |(treeCoordMatrix o hV e * diffCoordInvMatrix n).det| = 1 := by
  rw [Matrix.det_mul, det_diffCoordInvMatrix, mul_one]
  exact abs_det_treeCoordMatrix_eq_one hT o hV e

/-- Oriented `4 × 3` vertex–edge incidence matrix of the four-vertex outgoing star with edges
`0 → 1`, `0 → 2`, and `0 → 3`. -/
def fourStarIncidenceMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0

/-- Unfolding characterization of `fourStarIncidenceMatrix`. -/
lemma fourStarIncidenceMatrix_def :
    fourStarIncidenceMatrix =
      Matrix.of fun (i : Fin 4) (j : Fin 3) ↦
        if i = 0 then (1 : ℝ) else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0 := by
  rfl

/-- Entrywise evaluation of `fourStarIncidenceMatrix`. -/
@[simp]
lemma fourStarIncidenceMatrix_apply (i : Fin 4) (j : Fin 3) :
    fourStarIncidenceMatrix i j =
      if i = 0 then 1 else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0 := by
  rfl

/-- Extended `4 × 4` proper-time coordinate matrix of the four-vertex outgoing star, whose first
three rows are `fourStarIncidenceMatrixᵀ` and whose fourth row selects `τ_3`. -/
def fourStarCoordChange : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < 3 then fourStarIncidenceMatrix j ⟨(i : ℕ), hi⟩
    else if j = 3 then 1 else 0

/-- Unfolding characterization of `fourStarCoordChange`. -/
lemma fourStarCoordChange_def :
    fourStarCoordChange =
      Matrix.of fun (i j : Fin 4) ↦
        if hi : (i : ℕ) < 3 then fourStarIncidenceMatrix j ⟨(i : ℕ), hi⟩
        else if j = 3 then (1 : ℝ) else 0 := by
  rfl

/-- Entrywise evaluation of `fourStarCoordChange`. -/
@[simp]
lemma fourStarCoordChange_apply (i j : Fin 4) :
    fourStarCoordChange i j =
      if hi : (i : ℕ) < 3 then fourStarIncidenceMatrix j ⟨(i : ℕ), hi⟩
      else if j = 3 then 1 else 0 := by
  rfl

/-- Explicit action of `fourStarCoordChange * diffCoordInvMatrix 3` on consecutive proper-time
differences `(τ_0 - τ_1, τ_1 - τ_2, τ_2 - τ_3, τ_3)`, producing
`(τ_0 - τ_1, τ_0 - τ_2, τ_0 - τ_3, τ_3)`. -/
theorem fourStarCoordChange_mul_diffCoordInv_mulVec (τ : Fin 4 → ℝ) :
    (fourStarCoordChange * diffCoordInvMatrix 3) *ᵥ (diffCoordMatrix 3 *ᵥ τ) =
      ![τ 0 - τ 1, τ 0 - τ 2, τ 0 - τ 3, τ 3] := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, diffCoordInvMatrix_mul, Matrix.mul_one]
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Determinant of the four-star coordinate matrix `fourStarCoordChange` equals `1`. -/
@[simp]
theorem det_fourStarCoordChange : fourStarCoordChange.det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]

/-- Exact determinant `(fourStarCoordChange * diffCoordInvMatrix 3).det = 1` for the four-star
measure transformation. -/
theorem det_fourStarCoordChange_mul_diffCoordInv :
    (fourStarCoordChange * diffCoordInvMatrix 3).det = 1 := by
  rw [Matrix.det_mul, det_fourStarCoordChange, det_diffCoordInvMatrix, mul_one]

/-- **WQFT Energy-Conservation Exponent Identity** (upper-triangular pair form): for any
antisymmetric edge energy flow `ω : Fin n → Fin n → ℝ` satisfying vertex energy conservation
`∑ j, ω j i = q_i · v` with `K.pBar = K.m • v`, the worldline exponent
`-2 m ∑_{i < j} (τ_i - τ_j) ω_{ij}` equals the QFT Schwinger exponent `∑_i τ_i D_i`. -/
theorem wqft_energy_exponent_eq {n : ℕ} (K : HEFTKinematics n) (v : Fin 4 → ℝ)
    (hpBar : K.pBar = K.m • v) (ω : Fin n → Fin n → ℝ)
    (h_anti : ∀ i j, ω i j = -ω j i)
    (h_cons : ∀ i, ∑ j, ω j i = minkDot (K.q i) v) (τ : Fin n → ℝ) :
    -2 * K.m * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (τ i - τ j) * ω i j) =
      ∑ i : Fin n, τ i * K.kinInvD i := by
  have hdiag : ∀ i : Fin n, ω i i = 0 := fun i ↦ by linarith [h_anti i i]
  have hsymm : ∀ i j : Fin n, (τ j - τ i) * ω j i = (τ i - τ j) * ω i j := fun i j ↦ by
    rw [h_anti j i]; ring
  have hdouble :
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (τ i - τ j) * ω i j) =
        ∑ i : Fin n, ∑ j : Fin n, (τ i - τ j) * ω i j := by
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n, (τ i - τ j) * ω i j) =
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (τ i - τ j) * ω i j) +
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (¬ i < ·), (τ i - τ j) * ω i j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter_add_sum_filter_not]
    have hlower :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (¬ i < ·), (τ i - τ j) * ω i j) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), (τ i - τ j) * ω i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (¬ i < ·)) (fun j ↦ j < i)]
      have h1 : (Finset.univ.filter (¬ i < ·)).filter (fun j ↦ j < i) =
          Finset.univ.filter (fun j ↦ j < i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨not_lt.mpr h.le, h⟩⟩
      have h2 : ∑ j ∈ (Finset.univ.filter (¬ i < ·)).filter (fun j ↦ ¬ j < i),
          (τ i - τ j) * ω i j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        have hij : i = j := le_antisymm hj.2 hj.1
        simp [hij, hdiag]
      rw [h1, h2, add_zero]
    have hswap :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), (τ i - τ j) * ω i j) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (τ i - τ j) * ω i j := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm]
    linarith [hsplit, hlower, hswap]
  have hfull :
      (∑ i : Fin n, ∑ j : Fin n, (τ i - τ j) * ω i j) =
        -2 * ∑ i : Fin n, τ i * (∑ j : Fin n, ω j i) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, τ i * ω i j) =
        - ∑ i : Fin n, τ i * (∑ j : Fin n, ω j i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [h_anti i j]; ring
    have h2 : (∑ i : Fin n, ∑ j : Fin n, τ j * ω i j) =
        ∑ i : Fin n, τ i * (∑ j : Fin n, ω j i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    linarith [h1, h2]
  have hpair :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (τ i - τ j) * ω i j) =
        - ∑ i : Fin n, τ i * (∑ j : Fin n, ω j i) := by
    linarith [hdouble, hfull]
  rw [hpair]
  have hD : ∀ i : Fin n, K.kinInvD i = 2 * K.m * (∑ j : Fin n, ω j i) := fun i ↦ by
    rw [HEFTKinematics.kinInvD_def, hpBar, minkDot_smul_left, minkDot_symm v (K.q i), ← h_cons i]
    ring
  have hneg :
      -2 * K.m * (- ∑ i : Fin n, τ i * ∑ j : Fin n, ω j i) =
        2 * K.m * ∑ i : Fin n, τ i * ∑ j : Fin n, ω j i := by ring
  calc
    -2 * K.m * (- ∑ i : Fin n, τ i * ∑ j : Fin n, ω j i)
      = ∑ i : Fin n, τ i * (2 * K.m * ∑ j : Fin n, ω j i) := by
          rw [hneg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, τ i * K.kinInvD i := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hD i]


end Papers.arxiv_2609_40291
