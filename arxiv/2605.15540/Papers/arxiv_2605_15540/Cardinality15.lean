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
# Section 3: A QLS(6) of Cardinality 15

Explicit construction of a quantum Latin square `\Phi_{15}` of order `6` with cardinality `15`
from Section 3 of Zhipeng Xu, "Three Quantum Latin Squares of Order 6 with Cardinalities 13, 15,
and 17" (`arXiv:2605.15540`), built from five coordinate-plane Hadamard pairs
`(0, 1), (0, 4), (1, 2), (2, 3), (2, 4)` (`10` vectors) together with five computational basis
vectors `e_0, e_1, e_3, e_4, e_5`.

## Main declarations

- `pVec_01_eq_vec6`, `qVec_01_eq_vec6`, `pVec_04_eq_vec6`, `qVec_04_eq_vec6`,
  `pVec_12_eq_vec6`, `qVec_12_eq_vec6`, `pVec_23_eq_vec6`, `qVec_23_eq_vec6`,
  `pVec_24_eq_vec6`, `qVec_24_eq_vec6`, `ket6_0_eq_vec6`, `ket6_1_eq_vec6`,
  `ket6_3_eq_vec6`, `ket6_4_eq_vec6`, `ket6_5_eq_vec6`: explicit six-coordinate representations in
  `EuclideanSpace ℂ (Fin 6)` of the `15` vectors appearing in `\Phi_{15}`.
- `phi15Array`, `phi15Array_def`: the `6 × 6` array `\Phi_{15}` in `EuclideanSpace ℂ (Fin 6)`.
- `phi15Grid`, `phi15Grid_def`, `phi15List`, `phi15List_def`, `phi15Array_eq_atomVec6`:
  coordinate-atom coding of `phi15Array` and its `15`-element atom list.
- `isQLS_phi15Array`, `phi15`, `phi15_def`, `phi15_apply`, `phi15_card`, `exists_qls6_card_15`:
  proof that `phi15Array` is a `\mathrm{QLS}(6)`, the bundled `QLS 6` instance `phi15`, proof
  that `qlsCard phi15 = 15`, and existence of an order-`6` quantum Latin square of cardinality
  `15`.

## Source correspondence

- `arXiv:2605.15540`, Section 3 (`A QLS(6) of cardinality 15`):
  - Coordinate representations of the `15` vectors: `pVec_01_eq_vec6`, `qVec_01_eq_vec6`,
    `pVec_04_eq_vec6`, `qVec_04_eq_vec6`, `pVec_12_eq_vec6`, `qVec_12_eq_vec6`,
    `pVec_23_eq_vec6`, `qVec_23_eq_vec6`, `pVec_24_eq_vec6`, `qVec_24_eq_vec6`,
    `ket6_0_eq_vec6`, `ket6_1_eq_vec6`, `ket6_3_eq_vec6`, `ket6_4_eq_vec6`, `ket6_5_eq_vec6`.
  - Array `\Phi_{15}` and its `15` coordinate-plane/basis entries: `phi15Array`, `phi15Grid`,
    `phi15List`, `phi15Array_eq_atomVec6`.
  - Verification that `\Phi_{15}` is a `\mathrm{QLS}(6)` with `\mathrm{card}(\Phi_{15}) = 15`:
    `isQLS_phi15Array`, `phi15`, `phi15_card`, `exists_qls6_card_15`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_15540

/-! ### Explicit six-coordinate forms of the 15 vectors -/

section CoordinateForms

/-- Six-coordinate representation of `pVec 0 1` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem pVec_01_eq_vec6 :
    pVec 0 1 = vec6 ((Real.sqrt 2 : ℂ)⁻¹) ((Real.sqrt 2 : ℂ)⁻¹) 0 0 0 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `qVec 0 1` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem qVec_01_eq_vec6 :
    qVec 0 1 = vec6 ((Real.sqrt 2 : ℂ)⁻¹) (-(Real.sqrt 2 : ℂ)⁻¹) 0 0 0 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `pVec 0 4` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem pVec_04_eq_vec6 :
    pVec 0 4 = vec6 ((Real.sqrt 2 : ℂ)⁻¹) 0 0 0 ((Real.sqrt 2 : ℂ)⁻¹) 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `qVec 0 4` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem qVec_04_eq_vec6 :
    qVec 0 4 = vec6 ((Real.sqrt 2 : ℂ)⁻¹) 0 0 0 (-(Real.sqrt 2 : ℂ)⁻¹) 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `pVec 1 2` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem pVec_12_eq_vec6 :
    pVec 1 2 = vec6 0 ((Real.sqrt 2 : ℂ)⁻¹) ((Real.sqrt 2 : ℂ)⁻¹) 0 0 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `qVec 1 2` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem qVec_12_eq_vec6 :
    qVec 1 2 = vec6 0 ((Real.sqrt 2 : ℂ)⁻¹) (-(Real.sqrt 2 : ℂ)⁻¹) 0 0 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `pVec 2 3` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem pVec_23_eq_vec6 :
    pVec 2 3 = vec6 0 0 ((Real.sqrt 2 : ℂ)⁻¹) ((Real.sqrt 2 : ℂ)⁻¹) 0 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `qVec 2 3` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem qVec_23_eq_vec6 :
    qVec 2 3 = vec6 0 0 ((Real.sqrt 2 : ℂ)⁻¹) (-(Real.sqrt 2 : ℂ)⁻¹) 0 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `pVec 2 4` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem pVec_24_eq_vec6 :
    pVec 2 4 = vec6 0 0 ((Real.sqrt 2 : ℂ)⁻¹) 0 ((Real.sqrt 2 : ℂ)⁻¹) 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `qVec 2 4` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem qVec_24_eq_vec6 :
    qVec 2 4 = vec6 0 0 ((Real.sqrt 2 : ℂ)⁻¹) 0 (-(Real.sqrt 2 : ℂ)⁻¹) 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `ket6 0` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem ket6_0_eq_vec6 :
    ket6 0 = vec6 1 0 0 0 0 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `ket6 1` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem ket6_1_eq_vec6 :
    ket6 1 = vec6 0 1 0 0 0 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `ket6 3` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem ket6_3_eq_vec6 :
    ket6 3 = vec6 0 0 0 1 0 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `ket6 4` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem ket6_4_eq_vec6 :
    ket6 4 = vec6 0 0 0 0 1 0 := by
  ext k
  fin_cases k <;> simp

/-- Six-coordinate representation of `ket6 5` in `EuclideanSpace ℂ (Fin 6)`. -/
theorem ket6_5_eq_vec6 :
    ket6 5 = vec6 0 0 0 0 0 1 := by
  ext k
  fin_cases k <;> simp

end CoordinateForms

/-! ### The 6 × 6 array and its coordinate-atom coding -/

section ArrayAndAtoms

/-- The `6 × 6` array `\Phi_{15}` in `EuclideanSpace ℂ (Fin 6)` from Section 3. -/
noncomputable def phi15Array : Fin 6 → Fin 6 → EuclideanSpace ℂ (Fin 6) :=
  ![ ![pVec 0 4, pVec 1 2, qVec 1 2, ket6 3, qVec 0 4, ket6 5],
     ![pVec 2 3, ket6 5, ket6 4, pVec 0 1, qVec 2 3, qVec 0 1],
     ![ket6 1, ket6 0, ket6 3, pVec 2 4, ket6 5, qVec 2 4],
     ![qVec 0 4, qVec 1 2, pVec 1 2, ket6 5, pVec 0 4, ket6 3],
     ![qVec 2 3, ket6 4, ket6 5, qVec 0 1, pVec 2 3, pVec 0 1],
     ![ket6 5, ket6 3, ket6 0, qVec 2 4, ket6 1, pVec 2 4] ]

/-- Definitional unfolding of `phi15Array`. -/
lemma phi15Array_def :
    phi15Array =
      ![ ![pVec 0 4, pVec 1 2, qVec 1 2, ket6 3, qVec 0 4, ket6 5],
         ![pVec 2 3, ket6 5, ket6 4, pVec 0 1, qVec 2 3, qVec 0 1],
         ![ket6 1, ket6 0, ket6 3, pVec 2 4, ket6 5, qVec 2 4],
         ![qVec 0 4, qVec 1 2, pVec 1 2, ket6 5, pVec 0 4, ket6 3],
         ![qVec 2 3, ket6 4, ket6 5, qVec 0 1, pVec 2 3, pVec 0 1],
         ![ket6 5, ket6 3, ket6 0, qVec 2 4, ket6 1, pVec 2 4] ] :=
  rfl

/-- The `6 × 6` grid of coordinate-plane Hadamard and computational-basis atoms corresponding
to `phi15Array`. -/
def phi15Grid : Fin 6 → Fin 6 → CoordAtom6 :=
  ![ ![Sum.inr ((0, 4), true), Sum.inr ((1, 2), true), Sum.inr ((1, 2), false),
       Sum.inl 3, Sum.inr ((0, 4), false), Sum.inl 5],
     ![Sum.inr ((2, 3), true), Sum.inl 5, Sum.inl 4,
       Sum.inr ((0, 1), true), Sum.inr ((2, 3), false), Sum.inr ((0, 1), false)],
     ![Sum.inl 1, Sum.inl 0, Sum.inl 3,
       Sum.inr ((2, 4), true), Sum.inl 5, Sum.inr ((2, 4), false)],
     ![Sum.inr ((0, 4), false), Sum.inr ((1, 2), false), Sum.inr ((1, 2), true),
       Sum.inl 5, Sum.inr ((0, 4), true), Sum.inl 3],
     ![Sum.inr ((2, 3), false), Sum.inl 4, Sum.inl 5,
       Sum.inr ((0, 1), false), Sum.inr ((2, 3), true), Sum.inr ((0, 1), true)],
     ![Sum.inl 5, Sum.inl 3, Sum.inl 0,
       Sum.inr ((2, 4), false), Sum.inl 1, Sum.inr ((2, 4), true)] ]

/-- Definitional unfolding of `phi15Grid`. -/
lemma phi15Grid_def :
    phi15Grid =
      ![ ![Sum.inr ((0, 4), true), Sum.inr ((1, 2), true), Sum.inr ((1, 2), false),
           Sum.inl 3, Sum.inr ((0, 4), false), Sum.inl 5],
         ![Sum.inr ((2, 3), true), Sum.inl 5, Sum.inl 4,
           Sum.inr ((0, 1), true), Sum.inr ((2, 3), false), Sum.inr ((0, 1), false)],
         ![Sum.inl 1, Sum.inl 0, Sum.inl 3,
           Sum.inr ((2, 4), true), Sum.inl 5, Sum.inr ((2, 4), false)],
         ![Sum.inr ((0, 4), false), Sum.inr ((1, 2), false), Sum.inr ((1, 2), true),
           Sum.inl 5, Sum.inr ((0, 4), true), Sum.inl 3],
         ![Sum.inr ((2, 3), false), Sum.inl 4, Sum.inl 5,
           Sum.inr ((0, 1), false), Sum.inr ((2, 3), true), Sum.inr ((0, 1), true)],
         ![Sum.inl 5, Sum.inl 3, Sum.inl 0,
           Sum.inr ((2, 4), false), Sum.inl 1, Sum.inr ((2, 4), true)] ] :=
  rfl

/-- The `15`-element list of coordinate-plane Hadamard atoms and computational basis atoms
appearing in `phi15Grid`. -/
def phi15List : Fin 15 → CoordAtom6 :=
  ![ Sum.inr ((0, 1), true), Sum.inr ((0, 1), false),
     Sum.inr ((0, 4), true), Sum.inr ((0, 4), false),
     Sum.inr ((1, 2), true), Sum.inr ((1, 2), false),
     Sum.inr ((2, 3), true), Sum.inr ((2, 3), false),
     Sum.inr ((2, 4), true), Sum.inr ((2, 4), false),
     Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5 ]

/-- Definitional unfolding of `phi15List`. -/
lemma phi15List_def :
    phi15List =
      ![ Sum.inr ((0, 1), true), Sum.inr ((0, 1), false),
         Sum.inr ((0, 4), true), Sum.inr ((0, 4), false),
         Sum.inr ((1, 2), true), Sum.inr ((1, 2), false),
         Sum.inr ((2, 3), true), Sum.inr ((2, 3), false),
         Sum.inr ((2, 4), true), Sum.inr ((2, 4), false),
         Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5 ] :=
  rfl

/-- Every entry `phi15Array i j` equals `atomVec6 (phi15Grid i j)`. -/
theorem phi15Array_eq_atomVec6 :
    ∀ i j : Fin 6, phi15Array i j = atomVec6 (phi15Grid i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

end ArrayAndAtoms

/-! ### Quantum Latin square verification and cardinality 15 -/

section Verification

private lemma row_orthonormal_phi15Array (i : Fin 6) :
    Orthonormal ℂ (phi15Array i) := by
  have h : phi15Array i = fun j ↦ atomVec6 (phi15Grid i j) :=
    funext fun j ↦ phi15Array_eq_atomVec6 i j
  rw [h]
  refine orthonormal_atomVec6 ?_ ?_
  · exact fun j ↦ (by decide : ∀ r c : Fin 6, IsValidAtom6 (phi15Grid r c)) i j
  · exact fun a b hab ↦
      (by decide : ∀ r x y : Fin 6, x ≠ y → AreCompatibleAtoms6 (phi15Grid r x) (phi15Grid r y))
        i a b hab

private lemma col_orthonormal_phi15Array (j : Fin 6) :
    Orthonormal ℂ (fun i ↦ phi15Array i j) := by
  have h : (fun i ↦ phi15Array i j) = fun i ↦ atomVec6 (phi15Grid i j) :=
    funext fun i ↦ phi15Array_eq_atomVec6 i j
  rw [h]
  refine orthonormal_atomVec6 ?_ ?_
  · exact fun i ↦ (by decide : ∀ r c : Fin 6, IsValidAtom6 (phi15Grid r c)) i j
  · exact fun a b hab ↦
      (by decide : ∀ c x y : Fin 6, x ≠ y → AreCompatibleAtoms6 (phi15Grid x c) (phi15Grid y c))
        j a b hab

/-- The `6 × 6` array `phi15Array` is a quantum Latin square of order `6`. -/
theorem isQLS_phi15Array : IsQLS 6 phi15Array :=
  isQLS_of_orthonormal row_orthonormal_phi15Array col_orthonormal_phi15Array

/-- The bundled quantum Latin square `QLS 6` of cardinality `15` from Section 3. -/
noncomputable def phi15 : QLS 6 :=
  QLS.ofOrthonormal phi15Array
    (fun i ↦ ((isQLS_iff.mp isQLS_phi15Array).1 i).1)
    (fun j ↦ ((isQLS_iff.mp isQLS_phi15Array).2 j).1)

/-- Definitional unfolding of `phi15`. -/
lemma phi15_def :
    phi15 =
      QLS.ofOrthonormal phi15Array
        (fun i ↦ ((isQLS_iff.mp isQLS_phi15Array).1 i).1)
        (fun j ↦ ((isQLS_iff.mp isQLS_phi15Array).2 j).1) :=
  rfl

/-- Evaluating `phi15` at `(i, j)` returns `phi15Array i j`. -/
@[simp, grind =]
lemma phi15_apply (i j : Fin 6) :
    phi15 i j = phi15Array i j :=
  QLS.ofOrthonormal_apply phi15Array
    (fun i ↦ ((isQLS_iff.mp isQLS_phi15Array).1 i).1)
    (fun j ↦ ((isQLS_iff.mp isQLS_phi15Array).2 j).1) i j

/-- The quantum Latin square `phi15` has cardinality `15` up to global phase. -/
theorem phi15_card : qlsCard phi15 = 15 := by
  refine qlsCard_eq_of_atomCodes phi15 phi15Grid phi15List ?_ ?_ ?_ ?_ ?_
  · intro i j
    rw [phi15_apply, phi15Array_eq_atomVec6]
  · decide
  · decide
  · decide
  · decide

/-- There exists a quantum Latin square of order `6` with cardinality `15`. -/
theorem exists_qls6_card_15 : ∃ Φ : QLS 6, qlsCard Φ = 15 :=
  ⟨phi15, phi15_card⟩

end Verification

end Papers.arxiv_2605_15540
