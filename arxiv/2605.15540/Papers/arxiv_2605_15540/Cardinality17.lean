module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Xu, "Three Quantum Latin Squares of
   Order 6 with Cardinalities 13, 15, and 17", arXiv:2605.15540,
   https://arxiv.org/abs/2605.15540. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15540.Preliminaries

/-!
# Section 4: A QLS(6) of Cardinality 17

Formalization of Section 4 of Zhipeng Xu, "Three Quantum Latin Squares of Order 6 with
Cardinalities 13, 15, and 17" (`arXiv:2605.15540`), constructing an explicit order-6 quantum Latin
square `\Phi_{17}` of cardinality `17` from seven coordinate-plane Hadamard pairs and three
computational basis vectors.

## Main declarations

- `pVec17_01_eq_vec6`, `qVec17_01_eq_vec6`, `pVec17_03_eq_vec6`, `qVec17_03_eq_vec6`,
  `pVec17_04_eq_vec6`, `qVec17_04_eq_vec6`, `pVec17_12_eq_vec6`, `qVec17_12_eq_vec6`,
  `pVec17_15_eq_vec6`, `qVec17_15_eq_vec6`, `pVec17_23_eq_vec6`, `qVec17_23_eq_vec6`,
  `pVec17_24_eq_vec6`, `qVec17_24_eq_vec6`, `ket6_17_3_eq_vec6`, `ket6_17_4_eq_vec6`,
  `ket6_17_5_eq_vec6`: explicit six-coordinate representations of the 17 state vectors used in
  the construction.
- `phi17Array`, `phi17Array_def`: explicit `6 × 6` array `\Phi_{17}` in
  `EuclideanSpace ℂ (Fin 6)`.
- `phi17Grid`, `phi17Grid_def`, `phi17List`, `phi17List_def`, `phi17Array_eq_atomVec6`:
  coordinate-plane Hadamard atom grid and 17-element distinct-atom list representing `phi17Array`.
- `phi17Array_row_orthonormal`, `phi17Array_col_orthonormal`, `isQLS_phi17Array`: proof that every
  row and column of `phi17Array` is an orthonormal family and hence `IsQLS 6 phi17Array`.
- `phi17`, `phi17_def`, `phi17_apply`, `phi17_card`, `exists_qls6_card_17`: bundled `QLS 6`
  instance `\Phi_{17}`, exact cardinality `qlsCard phi17 = 17`, and existence of a `QLS 6` of
  cardinality `17`.

## Source correspondence

- `arXiv:2605.15540`, Section 4 (`A QLS(6) of cardinality 17`):
  - Coordinate representations of the 17 vectors (`p_{01}, q_{01}, ..., e_5`):
    `pVec17_01_eq_vec6`, ..., `ket6_17_5_eq_vec6`.
  - Array `\Phi_{17}`: `phi17Array`, `phi17Grid`, `phi17List`, `phi17Array_eq_atomVec6`.
  - Orthonormality of rows and columns and QLS verification: `phi17Array_row_orthonormal`,
    `phi17Array_col_orthonormal`, `isQLS_phi17Array`, `phi17`.
  - Cardinality calculation `\mathrm{card}(\Phi_{17}) = 17`: `phi17_card`,
    `exists_qls6_card_17`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_15540

private lemma forall_fin_six {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ k : Fin 6, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5
  | ⟨_ + 6, _⟩ => by omega

/-! ### Explicit coordinate forms of the 17 vectors -/

section CoordinateForms

/-- Coordinate representation of the `+` Hadamard vector on coordinates `(0, 1)`. -/
theorem pVec17_01_eq_vec6 :
    pVec 0 1 = vec6 (Real.sqrt 2 : ℂ)⁻¹ (Real.sqrt 2 : ℂ)⁻¹ 0 0 0 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `-` Hadamard vector on coordinates `(0, 1)`. -/
theorem qVec17_01_eq_vec6 :
    qVec 0 1 = vec6 (Real.sqrt 2 : ℂ)⁻¹ (-(Real.sqrt 2 : ℂ)⁻¹) 0 0 0 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `+` Hadamard vector on coordinates `(0, 3)`. -/
theorem pVec17_03_eq_vec6 :
    pVec 0 3 = vec6 (Real.sqrt 2 : ℂ)⁻¹ 0 0 (Real.sqrt 2 : ℂ)⁻¹ 0 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `-` Hadamard vector on coordinates `(0, 3)`. -/
theorem qVec17_03_eq_vec6 :
    qVec 0 3 = vec6 (Real.sqrt 2 : ℂ)⁻¹ 0 0 (-(Real.sqrt 2 : ℂ)⁻¹) 0 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `+` Hadamard vector on coordinates `(0, 4)`. -/
theorem pVec17_04_eq_vec6 :
    pVec 0 4 = vec6 (Real.sqrt 2 : ℂ)⁻¹ 0 0 0 (Real.sqrt 2 : ℂ)⁻¹ 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `-` Hadamard vector on coordinates `(0, 4)`. -/
theorem qVec17_04_eq_vec6 :
    qVec 0 4 = vec6 (Real.sqrt 2 : ℂ)⁻¹ 0 0 0 (-(Real.sqrt 2 : ℂ)⁻¹) 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `+` Hadamard vector on coordinates `(1, 2)`. -/
theorem pVec17_12_eq_vec6 :
    pVec 1 2 = vec6 0 (Real.sqrt 2 : ℂ)⁻¹ (Real.sqrt 2 : ℂ)⁻¹ 0 0 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `-` Hadamard vector on coordinates `(1, 2)`. -/
theorem qVec17_12_eq_vec6 :
    qVec 1 2 = vec6 0 (Real.sqrt 2 : ℂ)⁻¹ (-(Real.sqrt 2 : ℂ)⁻¹) 0 0 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `+` Hadamard vector on coordinates `(1, 5)`. -/
theorem pVec17_15_eq_vec6 :
    pVec 1 5 = vec6 0 (Real.sqrt 2 : ℂ)⁻¹ 0 0 0 (Real.sqrt 2 : ℂ)⁻¹ := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `-` Hadamard vector on coordinates `(1, 5)`. -/
theorem qVec17_15_eq_vec6 :
    qVec 1 5 = vec6 0 (Real.sqrt 2 : ℂ)⁻¹ 0 0 0 (-(Real.sqrt 2 : ℂ)⁻¹) := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `+` Hadamard vector on coordinates `(2, 3)`. -/
theorem pVec17_23_eq_vec6 :
    pVec 2 3 = vec6 0 0 (Real.sqrt 2 : ℂ)⁻¹ (Real.sqrt 2 : ℂ)⁻¹ 0 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `-` Hadamard vector on coordinates `(2, 3)`. -/
theorem qVec17_23_eq_vec6 :
    qVec 2 3 = vec6 0 0 (Real.sqrt 2 : ℂ)⁻¹ (-(Real.sqrt 2 : ℂ)⁻¹) 0 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `+` Hadamard vector on coordinates `(2, 4)`. -/
theorem pVec17_24_eq_vec6 :
    pVec 2 4 = vec6 0 0 (Real.sqrt 2 : ℂ)⁻¹ 0 (Real.sqrt 2 : ℂ)⁻¹ 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the `-` Hadamard vector on coordinates `(2, 4)`. -/
theorem qVec17_24_eq_vec6 :
    qVec 2 4 = vec6 0 0 (Real.sqrt 2 : ℂ)⁻¹ 0 (-(Real.sqrt 2 : ℂ)⁻¹) 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the computational basis vector `\ket{3}`. -/
theorem ket6_17_3_eq_vec6 :
    ket6 3 = vec6 0 0 0 1 0 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the computational basis vector `\ket{4}`. -/
theorem ket6_17_4_eq_vec6 :
    ket6 4 = vec6 0 0 0 0 1 0 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Coordinate representation of the computational basis vector `\ket{5}`. -/
theorem ket6_17_5_eq_vec6 :
    ket6 5 = vec6 0 0 0 0 0 1 := by
  ext k; revert k; refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

end CoordinateForms

/-! ### The 6 × 6 array and its coordinate-atom representation -/

section ArrayAndAtoms

/-- Explicit `6 × 6` array in `EuclideanSpace ℂ (Fin 6)` constructed from seven coordinate-plane
Hadamard pairs and three computational basis vectors. -/
noncomputable def phi17Array : Fin 6 → Fin 6 → EuclideanSpace ℂ (Fin 6) :=
  ![ ![pVec 0 4, pVec 1 2, qVec 1 2, ket6 3, qVec 0 4, ket6 5],
     ![pVec 2 3, ket6 5, ket6 4, pVec 0 1, qVec 2 3, qVec 0 1],
     ![pVec 1 5, pVec 0 3, qVec 0 3, pVec 2 4, qVec 1 5, qVec 2 4],
     ![qVec 0 4, qVec 1 2, pVec 1 2, ket6 5, pVec 0 4, ket6 3],
     ![qVec 2 3, ket6 4, ket6 5, qVec 0 1, pVec 2 3, pVec 0 1],
     ![qVec 1 5, qVec 0 3, pVec 0 3, qVec 2 4, pVec 1 5, pVec 2 4] ]

/-- Definitional unfolding of `phi17Array`. -/
lemma phi17Array_def :
    phi17Array =
      ![ ![pVec 0 4, pVec 1 2, qVec 1 2, ket6 3, qVec 0 4, ket6 5],
         ![pVec 2 3, ket6 5, ket6 4, pVec 0 1, qVec 2 3, qVec 0 1],
         ![pVec 1 5, pVec 0 3, qVec 0 3, pVec 2 4, qVec 1 5, qVec 2 4],
         ![qVec 0 4, qVec 1 2, pVec 1 2, ket6 5, pVec 0 4, ket6 3],
         ![qVec 2 3, ket6 4, ket6 5, qVec 0 1, pVec 2 3, pVec 0 1],
         ![qVec 1 5, qVec 0 3, pVec 0 3, qVec 2 4, pVec 1 5, pVec 2 4] ] :=
  rfl

/-- Matching `6 × 6` grid of coordinate-plane Hadamard and computational-basis atoms for
`phi17Array`. -/
def phi17Grid : Fin 6 → Fin 6 → CoordAtom6 :=
  let k (m : Fin 6) : CoordAtom6 := Sum.inl m
  let p (i j : Fin 6) : CoordAtom6 := Sum.inr ((i, j), true)
  let q (i j : Fin 6) : CoordAtom6 := Sum.inr ((i, j), false)
  ![ ![p 0 4, p 1 2, q 1 2, k 3, q 0 4, k 5],
     ![p 2 3, k 5, k 4, p 0 1, q 2 3, q 0 1],
     ![p 1 5, p 0 3, q 0 3, p 2 4, q 1 5, q 2 4],
     ![q 0 4, q 1 2, p 1 2, k 5, p 0 4, k 3],
     ![q 2 3, k 4, k 5, q 0 1, p 2 3, p 0 1],
     ![q 1 5, q 0 3, p 0 3, q 2 4, p 1 5, p 2 4] ]

/-- Definitional unfolding of `phi17Grid`. -/
lemma phi17Grid_def :
    phi17Grid =
      let k (m : Fin 6) : CoordAtom6 := Sum.inl m
      let p (i j : Fin 6) : CoordAtom6 := Sum.inr ((i, j), true)
      let q (i j : Fin 6) : CoordAtom6 := Sum.inr ((i, j), false)
      ![ ![p 0 4, p 1 2, q 1 2, k 3, q 0 4, k 5],
         ![p 2 3, k 5, k 4, p 0 1, q 2 3, q 0 1],
         ![p 1 5, p 0 3, q 0 3, p 2 4, q 1 5, q 2 4],
         ![q 0 4, q 1 2, p 1 2, k 5, p 0 4, k 3],
         ![q 2 3, k 4, k 5, q 0 1, p 2 3, p 0 1],
         ![q 1 5, q 0 3, p 0 3, q 2 4, p 1 5, p 2 4] ] :=
  rfl

/-- Ordered list of the 17 distinct coordinate-plane atoms appearing in `phi17Grid`. -/
def phi17List : Fin 17 → CoordAtom6 :=
  let k (m : Fin 6) : CoordAtom6 := Sum.inl m
  let p (i j : Fin 6) : CoordAtom6 := Sum.inr ((i, j), true)
  let q (i j : Fin 6) : CoordAtom6 := Sum.inr ((i, j), false)
  ![ p 0 1, q 0 1, p 0 3, q 0 3, p 0 4, q 0 4,
     p 1 2, q 1 2, p 1 5, q 1 5, p 2 3, q 2 3,
     p 2 4, q 2 4, k 3, k 4, k 5 ]

/-- Definitional unfolding of `phi17List`. -/
lemma phi17List_def :
    phi17List =
      let k (m : Fin 6) : CoordAtom6 := Sum.inl m
      let p (i j : Fin 6) : CoordAtom6 := Sum.inr ((i, j), true)
      let q (i j : Fin 6) : CoordAtom6 := Sum.inr ((i, j), false)
      ![ p 0 1, q 0 1, p 0 3, q 0 3, p 0 4, q 0 4,
         p 1 2, q 1 2, p 1 5, q 1 5, p 2 3, q 2 3,
         p 2 4, q 2 4, k 3, k 4, k 5 ] :=
  rfl

/-- Every entry `phi17Array i j` is the Euclidean vector `atomVec6 (phi17Grid i j)`. -/
theorem phi17Array_eq_atomVec6 : ∀ i j : Fin 6, phi17Array i j = atomVec6 (phi17Grid i j) := by
  refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [phi17Array, phi17Grid]

end ArrayAndAtoms

/-! ### Quantum Latin square verification and cardinality 17 -/

section Verification

private lemma phi17Grid_row_valid : ∀ i a : Fin 6, IsValidAtom6 (phi17Grid i a) := by
  decide

private lemma phi17Grid_row_compat :
    ∀ i a b : Fin 6, a ≠ b → AreCompatibleAtoms6 (phi17Grid i a) (phi17Grid i b) := by
  decide

private lemma phi17Grid_col_valid : ∀ j a : Fin 6, IsValidAtom6 (phi17Grid a j) := by
  decide

private lemma phi17Grid_col_compat :
    ∀ j a b : Fin 6, a ≠ b → AreCompatibleAtoms6 (phi17Grid a j) (phi17Grid b j) := by
  decide

/-- Every row of `phi17Array` is an orthonormal family in `EuclideanSpace ℂ (Fin 6)`. -/
theorem phi17Array_row_orthonormal (i : Fin 6) : Orthonormal ℂ (phi17Array i) := by
  have hrow : phi17Array i = fun j ↦ atomVec6 (phi17Grid i j) :=
    funext fun j ↦ phi17Array_eq_atomVec6 i j
  rw [hrow]
  exact orthonormal_atomVec6 (phi17Grid_row_valid i) (phi17Grid_row_compat i)

/-- Every column of `phi17Array` is an orthonormal family in `EuclideanSpace ℂ (Fin 6)`. -/
theorem phi17Array_col_orthonormal (j : Fin 6) : Orthonormal ℂ (fun i ↦ phi17Array i j) := by
  have hcol : (fun i ↦ phi17Array i j) = fun i ↦ atomVec6 (phi17Grid i j) :=
    funext fun i ↦ phi17Array_eq_atomVec6 i j
  rw [hcol]
  exact orthonormal_atomVec6 (phi17Grid_col_valid j) (phi17Grid_col_compat j)

/-- The `6 × 6` array `phi17Array` is a quantum Latin square of order `6`. -/
theorem isQLS_phi17Array : IsQLS 6 phi17Array :=
  isQLS_of_orthonormal phi17Array_row_orthonormal phi17Array_col_orthonormal

/-- Bundled order-6 quantum Latin square `\Phi_{17}` of cardinality `17`. -/
noncomputable def phi17 : QLS 6 :=
  QLS.ofOrthonormal phi17Array phi17Array_row_orthonormal phi17Array_col_orthonormal

/-- Definitional unfolding of `phi17`. -/
lemma phi17_def :
    phi17 = QLS.ofOrthonormal phi17Array phi17Array_row_orthonormal phi17Array_col_orthonormal :=
  rfl

/-- Evaluating `phi17` at `(i, j)` returns `phi17Array i j`. -/
@[simp, grind =]
lemma phi17_apply (i j : Fin 6) : phi17 i j = phi17Array i j :=
  QLS.ofOrthonormal_apply phi17Array phi17Array_row_orthonormal phi17Array_col_orthonormal i j

private lemma phi17List_valid : ∀ a : Fin 17, IsValidAtom6 (phi17List a) := by
  decide

private lemma phi17List_inj : Function.Injective phi17List := by
  decide

private lemma phi17Grid_cover : ∀ i j : Fin 6, ∃ a : Fin 17, phi17Grid i j = phi17List a := by
  decide

private lemma phi17Grid_mem : ∀ a : Fin 17, ∃ i j : Fin 6, phi17Grid i j = phi17List a := by
  decide

/-- The quantum Latin square `phi17` has cardinality `17`. -/
theorem phi17_card : qlsCard phi17 = 17 :=
  qlsCard_eq_of_atomCodes phi17 phi17Grid phi17List
    (fun i j ↦ by rw [phi17_apply, phi17Array_eq_atomVec6])
    phi17List_valid phi17List_inj phi17Grid_cover phi17Grid_mem

/-- There exists a quantum Latin square of order `6` with cardinality `17`. -/
theorem exists_qls6_card_17 : ∃ Φ : QLS 6, qlsCard Φ = 17 :=
  ⟨phi17, phi17_card⟩

end Verification

end Papers.arxiv_2605_15540
