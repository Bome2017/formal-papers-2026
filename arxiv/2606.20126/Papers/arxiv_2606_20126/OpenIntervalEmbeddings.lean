module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.MainTheorem

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Order Embeddings of Open Matrix Intervals and the Whole Space `S_n`

Formalization of Section 5, Item 1 (`orderembedreal.tex`, lines 1190–1227) of Peter Šemrl's
paper, proved under standard Lean axioms:

## Main declarations

* `openIntervalAffineOrderIso`, `openIntervalAffineHomeo`: `(-I, I) ≃o (A, B)` and
  `(-I, I) ≃ₜ (A, B)` for `A < B` via
  `X ↦ (1 / 2) • (B - A)^{1/2} X (B - A)^{1/2} + (1 / 2) • (A + B)`.
* `openUpperRayShiftOrderIso`, `openLowerRayShiftOrderIso`: `(A, ∞) ≃o (0, ∞)` and
  `(-∞, A) ≃o (-∞, 0)` via `X ↦ X - A`.
* `openUpperToLowerInvOrderIso`: `(0, ∞) ≃o (-∞, 0)` via `X ↦ -X⁻¹`.
* `openUnitBallToUpperRayOrderIso`, `openUnitBallToUpperRayOrderIso_eq_psiSymm`:
  `(-I, I) ≃o (0, ∞)` via `X ↦ (I - X)⁻¹ - (1 / 2) I = ψ_{-I}(X) + (1 / 2) I`.
* `openIntervalToUnitBallOrderIso`, `openUpperRayToUnitBallOrderIso`,
  `openLowerRayToUnitBallOrderIso`, `orderEmbedding_comp_orderIso_iff`: composite interval
  isomorphisms onto `(-I, I)` and transfer of order embeddings.
* `theorem_openefekt` (`\ref{openefekt}`): order embeddings `(-I, I) → S_n` (`n ≥ 2`) are
  `T (X A + I)⁻¹ X Tᵀ + B` with `T ∈ GL(n, ℝ)`, `A, B ∈ S_n`, `‖A‖ ≤ 1`.
* `theorem_vseskupaj_on_univ`, `theorem_vseskupaj` (`\ref{vseskupaj}`): order embeddings
  `S_n → S_n` (`n ≥ 2`) are `T X Tᵀ + B` with `T ∈ GL(n, ℝ)` and `B ∈ S_n`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 5):
* Item 1 (lines 1190–1196): open-interval order isomorphisms and transfer lemmas.
* Theorem `\ref{openefekt}` (lines 1198–1210): `theorem_openefekt`.
* Theorem `\ref{vseskupaj}` (lines 1212–1227): `theorem_vseskupaj_on_univ`, `theorem_vseskupaj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section OpenMatrixIntervalOrderIsos

private lemma symmConj_neg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (X : SymmetricMatrix n) :
    symmConj R (-X) = -symmConj R X := by
  simpa only [neg_one_smul] using symmConj_smul R (-1) X

private lemma inv_neg_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    (-M)⁻¹ = -M⁻¹ := by
  let _ : Invertible M := hM.invertible
  apply Matrix.inv_eq_right_inv
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_inv_of_invertible]

private lemma inv_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • 1 := by
  let _ : Invertible (c • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (Matrix.PosDef.one.smul hc).isUnit.invertible
  exact Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc.ne',
      one_smul])

private lemma isUnit_smul_matrix {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) : IsUnit (c • M) := by
  let _ : Invertible M := hM.invertible
  refine ⟨⟨c • M, c⁻¹ • M⁻¹, ?_, ?_⟩, rfl⟩ <;> simp [smul_smul, hc]

private lemma posDef_inv_le_inv_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : B⁻¹ ≤ A⁻¹ ↔ A ≤ B := by
  refine ⟨fun h ↦ ?_, fun h ↦ hA.inv_le_inv h⟩
  let _ : Invertible A := hA.isUnit.invertible
  let _ : Invertible B := hB.isUnit.invertible
  simpa only [Matrix.inv_inv_of_invertible] using hB.inv.inv_le_inv h

private lemma symm_smul_le_smul_iff {n : ℕ} {c : ℝ} (hc : 0 < c) {X Y : SymmetricMatrix n} :
    c • X ≤ c • Y ↔ X ≤ Y := by
  rw [symm_le_iff, symm_le_iff, coe_smul_symm, coe_smul_symm, ← smul_sub]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hc.le⟩
  simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using h.smul (inv_pos.mpr hc).le

private lemma strictlyLoewnerLT_sub_of_lt {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) : StrictlyLoewnerLT 0 (B - A) := by
  simpa [strictlyLoewnerLT_iff] using strictlyLoewnerLT_iff.mp hAB

private lemma half_symmConj_add_strictlyLoewnerLT_iff {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R) (C X Y : SymmetricMatrix n) :
    StrictlyLoewnerLT ((1 / 2 : ℝ) • symmConj R X + C) ((1 / 2 : ℝ) • symmConj R Y + C) ↔
      StrictlyLoewnerLT X Y := by
  have h1 : StrictlyLoewnerLT ((1 / 2 : ℝ) • symmConj R X + C)
      ((1 / 2 : ℝ) • symmConj R Y + C) ↔
      StrictlyLoewnerLT ((1 / 2 : ℝ) • symmConj R X) ((1 / 2 : ℝ) • symmConj R Y) := by
    simp only [strictlyLoewnerLT_iff, coe_add_symm, add_sub_add_right_eq_sub]
  have h2 : StrictlyLoewnerLT ((1 / 2 : ℝ) • symmConj R X) ((1 / 2 : ℝ) • symmConj R Y) ↔
      StrictlyLoewnerLT (symmConj R X) (symmConj R Y) :=
    ⟨fun h ↦ by simpa only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using
      h.smul_pos (by norm_num : (0 : ℝ) < 2), fun h ↦ h.smul_pos (by norm_num)⟩
  exact h1.trans (h2.trans (symmConj_strictlyLoewnerLT_iff_of_isUnit hR X Y))

private lemma openIntervalAffine_fwd_eq_endpoints {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) :
    let R := CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)
    ((1 / 2 : ℝ) • symmConj R (-1) + (1 / 2 : ℝ) • (A + B) = A) ∧
      ((1 / 2 : ℝ) • symmConj R 1 + (1 / 2 : ℝ) • (A + B) = B) := by
  have hR1 := symmConj_cfcSqrt_one (strictlyLoewnerLT_sub_of_lt hAB)
  refine ⟨?_, ?_⟩
  · rw [symmConj_neg, hR1]; apply ext_symm; ext i j; simp; ring
  · rw [hR1]; apply ext_symm; ext i j; simp; ring

private lemma openIntervalAffine_fwd_mem {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (X : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
    (1 / 2 : ℝ) • symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ)) X.1 + (1 / 2 : ℝ) • (A + B) ∈ OpenMatrixInterval A B := by
  have hR := isUnit_cfcSqrt_of_strictlyLoewnerLT (strictlyLoewnerLT_sub_of_lt hAB)
  obtain ⟨hlo, hhi⟩ := openIntervalAffine_fwd_eq_endpoints hAB
  exact ⟨by conv_lhs => rw [← hlo]
            exact (half_symmConj_add_strictlyLoewnerLT_iff hR ((1 / 2 : ℝ) • (A + B))
              (-1) X.1).mpr X.2.1,
         by conv_rhs => rw [← hhi]
            exact (half_symmConj_add_strictlyLoewnerLT_iff hR ((1 / 2 : ℝ) • (A + B))
              X.1 1).mpr X.2.2⟩

private lemma half_symmConj_fwd_inv_cancel {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R) (C Y : SymmetricMatrix n) :
    (1 / 2 : ℝ) • symmConj R ((2 : ℝ) • symmConj R⁻¹ (Y - C)) + C = Y := by
  rw [symmConj_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
    symmConj_self_inv hR, sub_add_cancel]

private lemma openIntervalAffine_inv_mem {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (Y : OpenMatrixInterval A B) :
    (2 : ℝ) • symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ))⁻¹ (Y.1 - (1 / 2 : ℝ) • (A + B)) ∈
      OpenMatrixInterval (-1 : SymmetricMatrix n) 1 := by
  let R := CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)
  have hR := isUnit_cfcSqrt_of_strictlyLoewnerLT (strictlyLoewnerLT_sub_of_lt hAB)
  let X : SymmetricMatrix n := (2 : ℝ) • symmConj R⁻¹ (Y.1 - (1 / 2 : ℝ) • (A + B))
  have hfwd : (1 / 2 : ℝ) • symmConj R X + (1 / 2 : ℝ) • (A + B) = Y.1 :=
    half_symmConj_fwd_inv_cancel hR ((1 / 2 : ℝ) • (A + B)) Y.1
  obtain ⟨hlo, hhi⟩ := openIntervalAffine_fwd_eq_endpoints hAB
  exact ⟨(half_symmConj_add_strictlyLoewnerLT_iff hR ((1 / 2 : ℝ) • (A + B)) (-1) X).mp
      (by rw [hlo, hfwd]; exact Y.2.1),
    (half_symmConj_add_strictlyLoewnerLT_iff hR ((1 / 2 : ℝ) • (A + B)) X 1).mp
      (by rw [hhi, hfwd]; exact Y.2.2)⟩

/-- For `A < B` in `S_n`, `X ↦ (1 / 2) • (B - A)^{1/2} X (B - A)^{1/2} + (1 / 2) • (A + B)` is
an order isomorphism from `(-I, I)` onto `(A, B)`. -/
noncomputable def openIntervalAffineOrderIso {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) :
    OpenMatrixInterval (-1 : SymmetricMatrix n) 1 ≃o OpenMatrixInterval A B where
  toFun X :=
    ⟨(1 / 2 : ℝ) • symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ)) X.1 + (1 / 2 : ℝ) • (A + B),
      openIntervalAffine_fwd_mem hAB X⟩
  invFun Y :=
    ⟨(2 : ℝ) • symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ))⁻¹ (Y.1 - (1 / 2 : ℝ) • (A + B)),
      openIntervalAffine_inv_mem hAB Y⟩
  left_inv X := by
    have hR := isUnit_cfcSqrt_of_strictlyLoewnerLT (strictlyLoewnerLT_sub_of_lt hAB)
    apply Subtype.ext
    change (2 : ℝ) • symmConj _ (((1 / 2 : ℝ) • symmConj _ X.1 + (1 / 2 : ℝ) • (A + B)) -
      (1 / 2 : ℝ) • (A + B)) = X.1
    rw [add_sub_cancel_right, symmConj_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_smul, symmConj_inv_self hR]
  right_inv Y := Subtype.ext (half_symmConj_fwd_inv_cancel
    (isUnit_cfcSqrt_of_strictlyLoewnerLT (strictlyLoewnerLT_sub_of_lt hAB)) _ Y.1)
  map_rel_iff' {X Y} := by
    have hR := isUnit_cfcSqrt_of_strictlyLoewnerLT (strictlyLoewnerLT_sub_of_lt hAB)
    let R := CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)
    change (1 / 2 : ℝ) • symmConj R X.1 + (1 / 2 : ℝ) • (A + B) ≤
      (1 / 2 : ℝ) • symmConj R Y.1 + (1 / 2 : ℝ) • (A + B) ↔ X.1 ≤ Y.1
    rw [add_le_add_iff_right, symm_smul_le_smul_iff (by norm_num),
      symmConj_le_iff_of_isUnit hR X.1 Y.1]

@[simp]
theorem openIntervalAffineOrderIso_apply {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (X : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
    ((openIntervalAffineOrderIso hAB X : OpenMatrixInterval A B) : SymmetricMatrix n) =
      (1 / 2 : ℝ) • symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ)) X.1 + (1 / 2 : ℝ) • (A + B) := by
  dsimp [openIntervalAffineOrderIso]

@[simp]
theorem openIntervalAffineOrderIso_symm_apply {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (Y : OpenMatrixInterval A B) :
    (((openIntervalAffineOrderIso hAB).symm Y : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
      SymmetricMatrix n) =
      (2 : ℝ) • symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ))⁻¹ (Y.1 - (1 / 2 : ℝ) • (A + B)) := by
  dsimp [openIntervalAffineOrderIso]

/-- For `A < B` in `S_n`, the affine congruence `X ↦ (1 / 2) • (B - A)^{1/2} X (B - A)^{1/2} +
(1 / 2) • (A + B)` is a homeomorphism from `(-I, I)` onto `(A, B)`. -/
noncomputable def openIntervalAffineHomeo {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) :
    OpenMatrixInterval (-1 : SymmetricMatrix n) 1 ≃ₜ OpenMatrixInterval A B where
  toEquiv := (openIntervalAffineOrderIso hAB).toEquiv
  continuous_toFun := by
    let R := CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const : Continuous fun _ : OpenMatrixInterval (-1 : SymmetricMatrix n) 1 ↦
      (1 / 2 : ℝ)).smul ((continuous_symmConj R).comp continuous_subtype_val)).add continuous_const
  continuous_invFun := by
    let R := CFC.sqrt ((B - A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const : Continuous fun _ : OpenMatrixInterval A B ↦ (2 : ℝ)).smul
      ((continuous_symmConj R⁻¹).comp (continuous_subtype_val.sub continuous_const)))

theorem openIntervalAffineHomeo_eq_orderIso {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (X : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
    openIntervalAffineHomeo hAB X = openIntervalAffineOrderIso hAB X := by
  dsimp [openIntervalAffineHomeo]; rfl

theorem openIntervalAffineHomeo_symm_eq_orderIso {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (Y : OpenMatrixInterval A B) :
    (openIntervalAffineHomeo hAB).symm Y = (openIntervalAffineOrderIso hAB).symm Y := by
  dsimp [openIntervalAffineHomeo]; rfl

@[simp]
theorem openIntervalAffineHomeo_apply {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (X : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
    ((openIntervalAffineHomeo hAB X : OpenMatrixInterval A B) : SymmetricMatrix n) =
      (1 / 2 : ℝ) • symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ)) X.1 + (1 / 2 : ℝ) • (A + B) := by
  rw [openIntervalAffineHomeo_eq_orderIso, openIntervalAffineOrderIso_apply]

@[simp]
theorem openIntervalAffineHomeo_symm_apply {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (Y : OpenMatrixInterval A B) :
    (((openIntervalAffineHomeo hAB).symm Y : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
      SymmetricMatrix n) =
      (2 : ℝ) • symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ))⁻¹ (Y.1 - (1 / 2 : ℝ) • (A + B)) := by
  rw [openIntervalAffineHomeo_symm_eq_orderIso, openIntervalAffineOrderIso_symm_apply]

/-- Translation `X ↦ X - A` is an order isomorphism from `(A, ∞)` onto `(0, ∞)`. -/
def openUpperRayShiftOrderIso {n : ℕ} (A : SymmetricMatrix n) :
    OpenUpperMatrixRay A ≃o OpenUpperMatrixRay (0 : SymmetricMatrix n) where
  toFun X := ⟨X.1 - A, by
    simpa [mem_openUpperMatrixRay_iff, strictlyLoewnerLT_iff] using
      strictlyLoewnerLT_iff.mp X.2⟩
  invFun Y := ⟨Y.1 + A, by
    simpa [mem_openUpperMatrixRay_iff, strictlyLoewnerLT_iff] using
      strictlyLoewnerLT_iff.mp Y.2⟩
  left_inv X := Subtype.ext (sub_add_cancel X.1 A)
  right_inv Y := Subtype.ext (add_sub_cancel_right Y.1 A)
  map_rel_iff' := sub_le_sub_iff_right A

@[simp]
theorem openUpperRayShiftOrderIso_apply {n : ℕ} (A : SymmetricMatrix n)
    (X : OpenUpperMatrixRay A) :
    ((openUpperRayShiftOrderIso A X : OpenUpperMatrixRay (0 : SymmetricMatrix n)) :
      SymmetricMatrix n) = X.1 - A := by dsimp [openUpperRayShiftOrderIso]

@[simp]
theorem openUpperRayShiftOrderIso_symm_apply {n : ℕ} (A : SymmetricMatrix n)
    (Y : OpenUpperMatrixRay (0 : SymmetricMatrix n)) :
    (((openUpperRayShiftOrderIso A).symm Y : OpenUpperMatrixRay A) :
      SymmetricMatrix n) = Y.1 + A := by dsimp [openUpperRayShiftOrderIso]

/-- Translation `X ↦ X - A` is an order isomorphism from `(-∞, A)` onto `(-∞, 0)`. -/
def openLowerRayShiftOrderIso {n : ℕ} (A : SymmetricMatrix n) :
    OpenLowerMatrixRay A ≃o OpenLowerMatrixRay (0 : SymmetricMatrix n) where
  toFun X := ⟨X.1 - A, by
    simpa [mem_openLowerMatrixRay_iff, strictlyLoewnerLT_iff, neg_sub] using
      strictlyLoewnerLT_iff.mp X.2⟩
  invFun Y := ⟨Y.1 + A, by
    have hY := strictlyLoewnerLT_iff.mp Y.2
    rw [mem_openLowerMatrixRay_iff, strictlyLoewnerLT_iff, coe_add_symm,
      show (A : Matrix (Fin n) (Fin n) ℝ) - (Y.1 + A) = -Y.1 by abel]
    simpa [coe_zero_symm] using hY⟩
  left_inv X := Subtype.ext (sub_add_cancel X.1 A)
  right_inv Y := Subtype.ext (add_sub_cancel_right Y.1 A)
  map_rel_iff' := sub_le_sub_iff_right A

@[simp]
theorem openLowerRayShiftOrderIso_apply {n : ℕ} (A : SymmetricMatrix n)
    (X : OpenLowerMatrixRay A) :
    ((openLowerRayShiftOrderIso A X : OpenLowerMatrixRay (0 : SymmetricMatrix n)) :
      SymmetricMatrix n) = X.1 - A := by dsimp [openLowerRayShiftOrderIso]

@[simp]
theorem openLowerRayShiftOrderIso_symm_apply {n : ℕ} (A : SymmetricMatrix n)
    (Y : OpenLowerMatrixRay (0 : SymmetricMatrix n)) :
    (((openLowerRayShiftOrderIso A).symm Y : OpenLowerMatrixRay A) :
      SymmetricMatrix n) = Y.1 + A := by dsimp [openLowerRayShiftOrderIso]

private lemma posDef_coe_of_mem_openUpperZero {n : ℕ}
    (X : OpenUpperMatrixRay (0 : SymmetricMatrix n)) :
    (X.1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  have h : StrictlyLoewnerLT 0 X.1 := X.2
  simpa only [strictlyLoewnerLT_iff, coe_zero_symm, sub_zero] using h

private lemma posDef_neg_coe_of_mem_openLowerZero {n : ℕ}
    (Y : OpenLowerMatrixRay (0 : SymmetricMatrix n)) :
    (-(Y.1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have h : StrictlyLoewnerLT Y.1 0 := Y.2
  simpa only [strictlyLoewnerLT_iff, coe_zero_symm, zero_sub] using h

private lemma isUnit_coe_of_mem_openLowerZero {n : ℕ}
    (Y : OpenLowerMatrixRay (0 : SymmetricMatrix n)) :
    IsUnit (Y.1 : Matrix (Fin n) (Fin n) ℝ) := by
  simpa only [neg_neg] using (posDef_neg_coe_of_mem_openLowerZero Y).isUnit.neg

/-- Negative inversion `X ↦ -X⁻¹` is an order isomorphism from `(0, ∞)` onto `(-∞, 0)`. -/
noncomputable def openUpperToLowerInvOrderIso (n : ℕ) :
    OpenUpperMatrixRay (0 : SymmetricMatrix n) ≃o OpenLowerMatrixRay (0 : SymmetricMatrix n) where
  toFun X :=
    ⟨symmOf (-(X.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹)
        (posDef_coe_of_mem_openUpperZero X).inv.isHermitian.neg,
      by rw [mem_openLowerMatrixRay_iff, strictlyLoewnerLT_iff, coe_zero_symm, coe_symmOf,
           zero_sub, neg_neg]
         exact (posDef_coe_of_mem_openUpperZero X).inv⟩
  invFun Y :=
    ⟨symmOf (-(Y.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹)
        (by rw [← inv_neg_of_isUnit (isUnit_coe_of_mem_openLowerZero Y)]
            exact (posDef_neg_coe_of_mem_openLowerZero Y).inv.isHermitian),
      by rw [mem_openUpperMatrixRay_iff, strictlyLoewnerLT_iff, coe_zero_symm, coe_symmOf,
           sub_zero, ← inv_neg_of_isUnit (isUnit_coe_of_mem_openLowerZero Y)]
         exact (posDef_neg_coe_of_mem_openLowerZero Y).inv⟩
  left_inv X := by
    apply Subtype.ext; apply ext_symm
    have hpd := posDef_coe_of_mem_openUpperZero X
    let _ : Invertible (X.1 : Matrix (Fin n) (Fin n) ℝ) := hpd.isUnit.invertible
    change -(-(X.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹)⁻¹ = X.1
    rw [inv_neg_of_isUnit hpd.inv.isUnit, neg_neg, Matrix.inv_inv_of_invertible]
  right_inv Y := by
    apply Subtype.ext; apply ext_symm
    have hY_unit := isUnit_coe_of_mem_openLowerZero Y
    have hYinv_unit : IsUnit (Y.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ := by
      have h1 : IsUnit (-(Y.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹) := by
        rw [← inv_neg_of_isUnit hY_unit]; exact (posDef_neg_coe_of_mem_openLowerZero Y).inv.isUnit
      simpa only [neg_neg] using h1.neg
    let _ : Invertible (Y.1 : Matrix (Fin n) (Fin n) ℝ) := hY_unit.invertible
    change -(-(Y.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹)⁻¹ = Y.1
    rw [inv_neg_of_isUnit hYinv_unit, neg_neg, Matrix.inv_inv_of_invertible]
  map_rel_iff' {X₁ X₂} := by
    change (symmOf (-(X₁.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹) _ : SymmetricMatrix n) ≤
        symmOf (-(X₂.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹) _ ↔ X₁.1 ≤ X₂.1
    rw [symm_le_iff, symm_le_iff, coe_symmOf, coe_symmOf,
      show -(X₂.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ - (-(X₁.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹) =
        (X₁.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ - (X₂.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ by abel,
      ← Matrix.le_iff, ← Matrix.le_iff]
    exact posDef_inv_le_inv_iff (posDef_coe_of_mem_openUpperZero X₁)
      (posDef_coe_of_mem_openUpperZero X₂)

@[simp]
theorem openUpperToLowerInvOrderIso_apply {n : ℕ}
    (X : OpenUpperMatrixRay (0 : SymmetricMatrix n)) :
    (((openUpperToLowerInvOrderIso n X : OpenLowerMatrixRay (0 : SymmetricMatrix n)) :
        SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      -(X.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ := by dsimp [openUpperToLowerInvOrderIso]

@[simp]
theorem openUpperToLowerInvOrderIso_symm_apply {n : ℕ}
    (Y : OpenLowerMatrixRay (0 : SymmetricMatrix n)) :
    ((((openUpperToLowerInvOrderIso n).symm Y : OpenUpperMatrixRay (0 : SymmetricMatrix n)) :
        SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      -(Y.1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ := by dsimp [openUpperToLowerInvOrderIso]

private lemma one_sub_posDef_of_mem_unitBall {n : ℕ}
    (X : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
    (1 - (X.1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  simpa [strictlyLoewnerLT_iff] using X.2.2

private lemma openUnitBall_fwd_posDef {n : ℕ}
    (X : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
    ((1 - (X.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (1 / 2 : ℝ) • 1).PosDef := by
  let M : Matrix (Fin n) (Fin n) ℝ := 1 - (X.1 : Matrix (Fin n) (Fin n) ℝ)
  have hM : M.PosDef := one_sub_posDef_of_mem_unitBall X
  have h2M : ((2 : ℝ) • 1 - M).PosDef := by
    have h : ((X.1 : Matrix (Fin n) (Fin n) ℝ) - (-1)).PosDef := by
      simpa [strictlyLoewnerLT_iff] using X.2.1
    simpa [M, show (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 - (X.1 : Matrix _ _ ℝ)) =
      (X.1 : Matrix (Fin n) (Fin n) ℝ) - (-1) by ext i j; simp; ring] using h
  have hpsd : (M⁻¹ - (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [← Matrix.le_iff, one_div, ← inv_smul_one (by norm_num : (0 : ℝ) < 2)]
    exact hM.inv_le_inv (Matrix.le_iff.mpr h2M.posSemidef)
  let _ : Invertible M := hM.isUnit.invertible
  have hfac : M⁻¹ - (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (1 / 2 : ℝ) • (M⁻¹ * ((2 : ℝ) • 1 - M)) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.inv_mul_of_invertible,
      smul_sub, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  exact hpsd.posDef_iff_isUnit.mpr
    (hfac ▸ isUnit_smul_matrix (by norm_num) (hM.inv.isUnit.mul h2M.isUnit))

private lemma openUnitBall_inv_mem {n : ℕ}
    (Y : OpenUpperMatrixRay (0 : SymmetricMatrix n)) :
    let N : Matrix (Fin n) (Fin n) ℝ := (Y.1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • 1
    let hN_herm : (1 - N⁻¹).IsHermitian :=
      Matrix.isHermitian_one.sub ((symm_isHermitian Y.1).add
        (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (1 / 2 : ℝ)))).inv
    symmOf (1 - N⁻¹) hN_herm ∈ OpenMatrixInterval (-1 : SymmetricMatrix n) 1 := by
  intro N hN_herm
  have hY := posDef_coe_of_mem_openUpperZero Y
  have h12 : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hN : N.PosDef := hY.add h12
  rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
  refine ⟨?_, by simpa [coe_symmOf, coe_one_symm] using hN.inv⟩
  rw [show ((symmOf (1 - N⁻¹) hN_herm : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
      ((-1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = (2 : ℝ) • 1 - N⁻¹ by
    simp only [coe_symmOf, coe_neg_symm, coe_one_symm]; ext i j; simp; ring]
  have hpsd : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - N⁻¹).PosSemidef := by
    rw [← Matrix.le_iff, show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num,
      ← inv_smul_one (by norm_num : (0 : ℝ) < 1 / 2)]
    exact h12.inv_le_inv (Matrix.le_iff.mpr
      (by simpa [N, add_sub_cancel_right] using hY.posSemidef))
  let _ : Invertible N := hN.isUnit.invertible
  have hfac : (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - N⁻¹ =
      (2 : ℝ) • ((Y.1 : Matrix (Fin n) (Fin n) ℝ) * N⁻¹) := by
    rw [show (Y.1 : Matrix (Fin n) (Fin n) ℝ) = N - (1 / 2 : ℝ) • 1 by simp [N], Matrix.sub_mul,
      Matrix.mul_inv_of_invertible, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  exact hpsd.posDef_iff_isUnit.mpr
    (hfac ▸ isUnit_smul_matrix (by norm_num) (hY.isUnit.mul hN.inv.isUnit))

/-- `X ↦ (I - X)⁻¹ - (1 / 2) • I` is an order isomorphism from `(-I, I)` onto `(0, ∞)`. -/
noncomputable def openUnitBallToUpperRayOrderIso (n : ℕ) :
    OpenMatrixInterval (-1 : SymmetricMatrix n) 1 ≃o
      OpenUpperMatrixRay (0 : SymmetricMatrix n) where
  toFun X :=
    ⟨symmOf ((1 - (X.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (1 / 2 : ℝ) • 1)
        (openUnitBall_fwd_posDef X).isHermitian,
      by simpa [mem_openUpperMatrixRay_iff, strictlyLoewnerLT_iff] using
        openUnitBall_fwd_posDef X⟩
  invFun Y :=
    ⟨symmOf (1 - ((Y.1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • 1)⁻¹)
        (Matrix.isHermitian_one.sub ((symm_isHermitian Y.1).add
          (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (1 / 2 : ℝ)))).inv),
      openUnitBall_inv_mem Y⟩
  left_inv X := by
    apply Subtype.ext; apply ext_symm
    let _ : Invertible (1 - (X.1 : Matrix (Fin n) (Fin n) ℝ)) :=
      (one_sub_posDef_of_mem_unitBall X).isUnit.invertible
    change 1 - ((1 - (X.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (1 / 2 : ℝ) • 1 +
      (1 / 2 : ℝ) • 1)⁻¹ = X.1
    rw [sub_add_cancel, Matrix.inv_inv_of_invertible, sub_sub_cancel]
  right_inv Y := by
    apply Subtype.ext; apply ext_symm
    have hN : ((Y.1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • 1).PosDef :=
      (posDef_coe_of_mem_openUpperZero Y).add (Matrix.PosDef.one.smul (by norm_num))
    let _ := hN.isUnit.invertible
    change (1 - (1 - ((Y.1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • 1)⁻¹))⁻¹ -
      (1 / 2 : ℝ) • 1 = Y.1
    rw [sub_sub_cancel, Matrix.inv_inv_of_invertible, add_sub_cancel_right]
  map_rel_iff' {X₁ X₂} := by
    change (symmOf ((1 - (X₁.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (1 / 2 : ℝ) • 1) _ :
        SymmetricMatrix n) ≤
      symmOf ((1 - (X₂.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (1 / 2 : ℝ) • 1) _ ↔ X₁.1 ≤ X₂.1
    rw [symm_le_iff, symm_le_iff, coe_symmOf, coe_symmOf,
      show ((1 - (X₂.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (1 / 2 : ℝ) • 1) -
        ((1 - (X₁.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (1 / 2 : ℝ) • 1) =
        (1 - (X₂.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ -
          (1 - (X₁.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ by abel,
      ← Matrix.le_iff, posDef_inv_le_inv_iff (one_sub_posDef_of_mem_unitBall X₂)
        (one_sub_posDef_of_mem_unitBall X₁), Matrix.le_iff]
    simp only [sub_sub_sub_cancel_left]

@[simp]
theorem openUnitBallToUpperRayOrderIso_apply {n : ℕ}
    (X : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
    (((openUnitBallToUpperRayOrderIso n X : OpenUpperMatrixRay (0 : SymmetricMatrix n)) :
        SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      (1 - (X.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (1 / 2 : ℝ) • 1 := by
  dsimp [openUnitBallToUpperRayOrderIso]

@[simp]
theorem openUnitBallToUpperRayOrderIso_symm_apply {n : ℕ}
    (Y : OpenUpperMatrixRay (0 : SymmetricMatrix n)) :
    ((((openUnitBallToUpperRayOrderIso n).symm Y :
        OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
        SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      1 - ((Y.1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • 1)⁻¹ := by
  dsimp [openUnitBallToUpperRayOrderIso]

/-- The Möbius domain `U_{-I}` coincides with the open lower matrix ray `(-∞, I)`. -/
theorem domainU_neg_one_eq_openLowerMatrixRay (n : ℕ) :
    domainU (-1 : SymmetricMatrix n) = OpenLowerMatrixRay (1 : SymmetricMatrix n) := by
  have h1 : domainU (1 : SymmetricMatrix n) = OpenUpperMatrixRay (-1 : SymmetricMatrix n) :=
    (domainU_one_eq_eigCountBelowNegOne_zero n).trans
      (eigCountBelowNegOne_zero_eq_openUpperMatrixRay n)
  let e : SymmetricMatrix n ≃ₜ SymmetricMatrix n := Homeomorph.neg (SymmetricMatrix n)
  have hW_neg : e '' domainW (1 : SymmetricMatrix n) = domainW (-1 : SymmetricMatrix n) := by
    ext X
    simp only [Set.mem_image, mem_domainW_iff, coe_one_symm, coe_neg_symm, e, Homeomorph.coe_neg]
    exact ⟨fun ⟨Y, hY, h⟩ ↦ h ▸ by simpa [mul_neg, neg_mul] using hY,
      fun hX ↦ ⟨-X, by simpa [mul_neg, neg_mul] using hX, neg_neg X⟩⟩
  have he0 : e 0 = 0 := neg_zero
  have hcomp_neg : domainU (-1 : SymmetricMatrix n) = e '' domainU (1 : SymmetricMatrix n) := by
    rw [domainU_def, domainU_def, ← hW_neg]
    conv_lhs => rw [← he0]
    exact (e.image_connectedComponentIn (zero_mem_domainW 1)).symm
  rw [hcomp_neg, h1]
  ext X
  simp only [Set.mem_image, mem_openUpperMatrixRay_iff, mem_openLowerMatrixRay_iff,
    strictlyLoewnerLT_iff, coe_neg_symm, coe_one_symm, sub_neg_eq_add, e, Homeomorph.coe_neg]
  exact ⟨fun ⟨Y, hY, h⟩ ↦ h ▸ by simpa [sub_eq_add_neg, add_comm] using hY,
    fun hX ↦ ⟨-X, by simpa [sub_eq_add_neg, add_comm] using hX, neg_neg X⟩⟩

/-- The open unit operator-norm ball `(-I, I)` is contained in `U_{-I}`. -/
theorem openMatrixInterval_neg_one_one_subset_domainU_neg_one {n : ℕ} :
    OpenMatrixInterval (-1 : SymmetricMatrix n) 1 ⊆ domainU (-1 : SymmetricMatrix n) := by
  rw [domainU_neg_one_eq_openLowerMatrixRay]
  exact fun _ hX ↦ hX.2

/-- On `(-I, I)`, the isomorphism `openUnitBallToUpperRayOrderIso` coincides with
`X ↦ ψ_{-I}(X) + (1 / 2) • I`. -/
theorem openUnitBallToUpperRayOrderIso_eq_psiSymm {n : ℕ}
    (X : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
    ((openUnitBallToUpperRayOrderIso n X : OpenUpperMatrixRay (0 : SymmetricMatrix n)) :
      SymmetricMatrix n) =
      psiSymm (-1 : SymmetricMatrix n)
          ⟨X.1, domainU_subset_domainW _
            (openMatrixInterval_neg_one_one_subset_domainU_neg_one X.2)⟩ +
        (1 / 2 : ℝ) • 1 := by
  apply ext_symm
  rw [openUnitBallToUpperRayOrderIso_apply, coe_add_symm, coe_psiSymm, psiMat_def,
    coe_smul_symm, coe_neg_symm, coe_one_symm]
  let _ : Invertible (1 - (X.1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (one_sub_posDef_of_mem_unitBall X).isUnit.invertible
  rw [show (X.1 : Matrix (Fin n) (Fin n) ℝ) * (-1) + 1 = 1 - X.1 by
    rw [Matrix.mul_neg, Matrix.mul_one, add_comm, sub_eq_add_neg]]
  calc (1 - (X.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (1 / 2 : ℝ) • 1
    _ = ((1 - (X.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - 1) + (1 / 2 : ℝ) • 1 := by
        ext i j; simp; ring
    _ = ((1 - (X.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
          (1 - (1 - (X.1 : Matrix (Fin n) (Fin n) ℝ)))) + (1 / 2 : ℝ) • 1 := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.inv_mul_of_invertible]
    _ = (1 - (X.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * (X.1 : Matrix (Fin n) (Fin n) ℝ) +
          (1 / 2 : ℝ) • 1 := by rw [sub_sub_cancel]

/-- For `A < B` in `S_n`, the inverse affine congruence yields an order isomorphism `(A, B) ≃o
(-I, I)`. -/
noncomputable def openIntervalToUnitBallOrderIso {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) :
    OpenMatrixInterval A B ≃o OpenMatrixInterval (-1 : SymmetricMatrix n) 1 :=
  (openIntervalAffineOrderIso hAB).symm

@[simp]
theorem openIntervalToUnitBallOrderIso_apply {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (Y : OpenMatrixInterval A B) :
    ((openIntervalToUnitBallOrderIso hAB Y : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
      SymmetricMatrix n) =
      (2 : ℝ) • symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ))⁻¹ (Y.1 - (1 / 2 : ℝ) • (A + B)) := by
  dsimp [openIntervalToUnitBallOrderIso, openIntervalAffineOrderIso]

@[simp]
theorem openIntervalToUnitBallOrderIso_symm_apply {n : ℕ} {A B : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (X : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
    (((openIntervalToUnitBallOrderIso hAB).symm X : OpenMatrixInterval A B) :
      SymmetricMatrix n) =
      (1 / 2 : ℝ) • symmConj (CFC.sqrt ((B - A : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ)) X.1 + (1 / 2 : ℝ) • (A + B) := by
  dsimp [openIntervalToUnitBallOrderIso, openIntervalAffineOrderIso]

/-- Explicit order isomorphism from `(A, ∞)` onto `(-I, I)`. -/
noncomputable def openUpperRayToUnitBallOrderIso {n : ℕ} (A : SymmetricMatrix n) :
    OpenUpperMatrixRay A ≃o OpenMatrixInterval (-1 : SymmetricMatrix n) 1 :=
  (openUpperRayShiftOrderIso A).trans (openUnitBallToUpperRayOrderIso n).symm

@[simp]
theorem openUpperRayToUnitBallOrderIso_apply {n : ℕ} (A : SymmetricMatrix n)
    (X : OpenUpperMatrixRay A) :
    (((openUpperRayToUnitBallOrderIso A X : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
        SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      1 - ((X.1 : Matrix (Fin n) (Fin n) ℝ) - A + (1 / 2 : ℝ) • 1)⁻¹ := by
  dsimp [openUpperRayToUnitBallOrderIso, openUpperRayShiftOrderIso,
    openUnitBallToUpperRayOrderIso]

@[simp]
theorem openUpperRayToUnitBallOrderIso_symm_apply {n : ℕ} (A : SymmetricMatrix n)
    (Y : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
    ((((openUpperRayToUnitBallOrderIso A).symm Y : OpenUpperMatrixRay A) :
        SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      (1 - (Y.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (1 / 2 : ℝ) • 1 + A := by
  dsimp [openUpperRayToUnitBallOrderIso, openUpperRayShiftOrderIso,
    openUnitBallToUpperRayOrderIso]

/-- Explicit order isomorphism from `(-∞, A)` onto `(-I, I)`. -/
noncomputable def openLowerRayToUnitBallOrderIso {n : ℕ} (A : SymmetricMatrix n) :
    OpenLowerMatrixRay A ≃o OpenMatrixInterval (-1 : SymmetricMatrix n) 1 :=
  ((openLowerRayShiftOrderIso A).trans (openUpperToLowerInvOrderIso n).symm).trans
    (openUnitBallToUpperRayOrderIso n).symm

@[simp]
theorem openLowerRayToUnitBallOrderIso_apply {n : ℕ} (A : SymmetricMatrix n)
    (X : OpenLowerMatrixRay A) :
    (((openLowerRayToUnitBallOrderIso A X : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
        SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      1 - (-((X.1 : Matrix (Fin n) (Fin n) ℝ) - A)⁻¹ + (1 / 2 : ℝ) • 1)⁻¹ := by
  dsimp only [openLowerRayToUnitBallOrderIso]
  rw [OrderIso.trans_apply, OrderIso.trans_apply, openUnitBallToUpperRayOrderIso_symm_apply,
    openUpperToLowerInvOrderIso_symm_apply, openLowerRayShiftOrderIso_apply, coe_sub_symm]

@[simp]
theorem openLowerRayToUnitBallOrderIso_symm_apply {n : ℕ} (A : SymmetricMatrix n)
    (Y : OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :
    ((((openLowerRayToUnitBallOrderIso A).symm Y : OpenLowerMatrixRay A) :
        SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      -((1 - (Y.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ - (1 / 2 : ℝ) • 1)⁻¹ + A := by
  dsimp only [openLowerRayToUnitBallOrderIso]
  rw [OrderIso.symm_trans_apply, OrderIso.symm_trans_apply, openLowerRayShiftOrderIso_symm_apply,
    coe_add_symm]
  simp only [OrderIso.symm_symm, openUpperToLowerInvOrderIso_apply,
    openUnitBallToUpperRayOrderIso_apply]

/-- Precomposition with an order isomorphism `e : M ≃o N` preserves the order-embedding
property. -/
theorem orderEmbedding_comp_orderIso_iff {n : ℕ} {M N : Set (SymmetricMatrix n)}
    (e : M ≃o N) (φ : N → SymmetricMatrix n) :
    IsOrderEmbeddingOn M (φ ∘ e) ↔ IsOrderEmbeddingOn N φ := by
  rw [isOrderEmbeddingOn_iff, isOrderEmbeddingOn_iff]
  refine ⟨fun h Y₁ Y₂ ↦ ?_, fun h X₁ X₂ ↦
    (e.map_rel_iff (a := X₁) (b := X₂)).symm.trans (h (e X₁) (e X₂))⟩
  simpa [Function.comp_apply] using h (e.symm Y₁) (e.symm Y₂)

/-- Every order embedding on `M` factors through an order isomorphism `e : M ≃o N` as
`φ = φ' ∘ e` for an order embedding `φ'` on `N`. -/
theorem orderEmbedding_iff_exists_comp_orderIso {n : ℕ} {M N : Set (SymmetricMatrix n)}
    (e : M ≃o N) (φ : M → SymmetricMatrix n) :
    IsOrderEmbeddingOn M φ ↔
      ∃ φ' : N → SymmetricMatrix n, IsOrderEmbeddingOn N φ' ∧ φ = φ' ∘ e := by
  refine ⟨fun h ↦ ⟨φ ∘ e.symm, (orderEmbedding_comp_orderIso_iff e (φ ∘ e.symm)).mp ?_,
      by ext X; simp⟩,
    fun ⟨φ', hφ', hcomp⟩ ↦ hcomp ▸ (orderEmbedding_comp_orderIso_iff e φ').mpr hφ'⟩
  have hid : (φ ∘ e.symm) ∘ e = φ := by ext X; simp
  rwa [hid]

end OpenMatrixIntervalOrderIsos

section OpenUnitBallAndWholeSpaceClassification

private lemma l2_opNorm_unitary_conj' {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    ‖(Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U D : Matrix (Fin n) (Fin n) ℝ)‖ =
      ‖D‖ := by
  have hleft : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      ‖(U : Matrix (Fin n) (Fin n) ℝ) * X‖ = ‖X‖ := fun X ↦ by
    have hsq : ‖(U : Matrix (Fin n) (Fin n) ℝ) * X‖ * ‖(U : Matrix (Fin n) (Fin n) ℝ) * X‖ =
        ‖X‖ * ‖X‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc (Xᴴ), ← Matrix.star_eq_conjTranspose (U : Matrix (Fin n) (Fin n) ℝ),
        Unitary.coe_star_mul_self, Matrix.mul_one, Matrix.l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg ((U : Matrix (Fin n) (Fin n) ℝ) * X), norm_nonneg X]
  have hright : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      ‖X * (star U : Matrix (Fin n) (Fin n) ℝ)‖ = ‖X‖ := fun X ↦ by
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul,
      ← Matrix.star_eq_conjTranspose, star_star, hleft, Matrix.l2_opNorm_conjTranspose]
  rw [Unitary.conjStarAlgAut_apply, hright, hleft]

private lemma l2_opNorm_hermitian_eq_pi_norm' {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : ‖M‖ = ‖hM.eigenvalues‖ := by
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal hM.eigenvalues := by ext i j; simp
  conv_lhs => rw [hM.spectral_theorem, l2_opNorm_unitary_conj', hdiag, Matrix.l2_opNorm_diagonal]

private lemma l2_opNorm_mulVec_toLp_le' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ w)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 w‖ := by
  rw [← Matrix.toEuclideanCLM_toLp (𝕜 := ℝ) M w, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) M]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 w)

private lemma isUnit_add_one_of_l2_opNorm_lt_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ‖M‖ < 1) : IsUnit (M + 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMv : M *ᵥ v = -v :=
    eq_neg_of_add_eq_zero_left (by simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hv_mul)
  have hnorm_v_pos : 0 < ‖WithLp.toLp 2 v‖ :=
    norm_pos_iff.mpr fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
  have hle : ‖WithLp.toLp 2 v‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ :=
    calc ‖WithLp.toLp 2 v‖
      _ = ‖-(WithLp.toLp 2 v)‖ := (norm_neg _).symm
      _ = ‖WithLp.toLp 2 (M *ᵥ v)‖ := by congr 1; ext i; exact (congr_fun hMv i).symm
      _ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := l2_opNorm_mulVec_toLp_le' M v
  linarith [show (1 : ℝ) ≤ ‖M‖ by nlinarith]

private lemma mem_openMatrixInterval_neg_one_one_iff_norm_lt_one {n : ℕ}
    {X : SymmetricMatrix n} :
    X ∈ OpenMatrixInterval (-1 : SymmetricMatrix n) 1 ↔
      ‖(X : Matrix (Fin n) (Fin n) ℝ)‖ < 1 := by
  simpa only [zero_sub, one_smul, zero_add, coe_zero_symm, sub_zero] using
    mem_openMatrixInterval_smul_one_iff (A := (0 : SymmetricMatrix n)) (C := X) (ε := 1) one_pos

private lemma zero_mem_openMatrixInterval_neg_one_one {n : ℕ} :
    (0 : SymmetricMatrix n) ∈ OpenMatrixInterval (-1 : SymmetricMatrix n) 1 := by
  rw [mem_openMatrixInterval_neg_one_one_iff_norm_lt_one, coe_zero_symm, norm_zero]
  exact one_pos

private lemma isMatrixDomain_of_star_zero {n : ℕ} {U : Set (SymmetricMatrix n)}
    (hopen : IsOpen U) (h0 : (0 : SymmetricMatrix n) ∈ U)
    (hstar : ∀ X ∈ U, ∀ t : unitInterval, (t : ℝ) • X ∈ U) : IsMatrixDomain U :=
  ⟨hopen, IsPathConnected.isConnected ⟨0, h0, fun {X} hX ↦
    ⟨⟨⟨fun t : unitInterval ↦ (t : ℝ) • X, continuous_subtype_val.smul continuous_const⟩,
      by simp, one_smul ℝ X⟩, fun t ↦ hstar X hX t⟩⟩⟩

private lemma isMatrixDomain_openMatrixInterval_neg_one_one {n : ℕ} :
    IsMatrixDomain (OpenMatrixInterval (-1 : SymmetricMatrix n) 1) :=
  isMatrixDomain_of_star_zero (isOpen_openMatrixInterval (-1) 1)
    zero_mem_openMatrixInterval_neg_one_one fun X hX t ↦ by
      rw [mem_openMatrixInterval_neg_one_one_iff_norm_lt_one, coe_smul_symm, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg t.2.1]
      have hX_lt := mem_openMatrixInterval_neg_one_one_iff_norm_lt_one.mp hX
      linarith [mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg (X : Matrix (Fin n) (Fin n) ℝ))]

private lemma isMatrixDomain_univ {n : ℕ} :
    IsMatrixDomain (Set.univ : Set (SymmetricMatrix n)) :=
  isMatrixDomain_of_star_zero isOpen_univ (Set.mem_univ 0) fun _ _ _ ↦ Set.mem_univ _

private lemma openMatrixInterval_neg_one_one_subset_domainU {n : ℕ} {A : SymmetricMatrix n}
    (hA : ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1) :
    OpenMatrixInterval (-1 : SymmetricMatrix n) 1 ⊆ domainU A := by
  intro X hX
  have hX_norm := mem_openMatrixInterval_neg_one_one_iff_norm_lt_one.mp hX
  let γ : unitInterval → SymmetricMatrix n := fun t ↦ (t : ℝ) • X
  have hγ_mem : γ '' Set.univ ⊆ domainW A := by
    rintro _ ⟨t, -, rfl⟩
    refine (mem_domainW_iff.mpr ∘ isUnit_add_one_of_l2_opNorm_lt_one) ?_
    calc ‖((γ t : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) * A‖
      _ ≤ ‖((γ t : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)‖ *
            ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ := Matrix.l2_opNorm_mul _ _
      _ = (t : ℝ) * ‖(X : Matrix (Fin n) (Fin n) ℝ)‖ * ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ := by
          rw [coe_smul_symm, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      _ ≤ (1 * ‖(X : Matrix (Fin n) (Fin n) ℝ)‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)) hA
            (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ < 1 := by linarith
  rw [domainU_def]
  exact ((isPreconnected_univ.image γ
    (continuous_subtype_val.smul continuous_const).continuousOn).subset_connectedComponentIn
    ⟨0, Set.mem_univ _, by simp [γ]⟩ hγ_mem) ⟨1, Set.mem_univ _, by simp [γ]⟩

private lemma exists_symm_not_mem_domainW_of_eigenvalue_ne_zero {n : ℕ}
    (A : SymmetricMatrix n) (i₀ : Fin n) (hi₀ : (symm_isHermitian A).eigenvalues i₀ ≠ 0) :
    ∃ X : SymmetricMatrix n,
      ‖(X : Matrix (Fin n) (Fin n) ℝ)‖ ≤ |(symm_isHermitian A).eigenvalues i₀|⁻¹ ∧
      X ∉ domainW A := by
  let hA := symm_isHermitian A
  let U : Matrix.unitaryGroup (Fin n) ℝ := hA.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
  let d : Fin n → ℝ := fun i ↦ if i = i₀ then -(hA.eigenvalues i₀)⁻¹ else 0
  let Xmat : Matrix (Fin n) (Fin n) ℝ := e (Matrix.diagonal d)
  have hX_herm : Xmat.IsHermitian := by
    dsimp only [Xmat, e]; rw [Unitary.conjStarAlgAut_apply]
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.isHermitian_mul_mul_conjTranspose (U : Matrix (Fin n) (Fin n) ℝ)
        (Matrix.isHermitian_diagonal d)
  refine ⟨symmOf Xmat hX_herm, ?_, ?_⟩
  · have hnorm : ‖Xmat‖ = ‖d‖ := by rw [l2_opNorm_unitary_conj', Matrix.l2_opNorm_diagonal]
    rw [coe_symmOf, hnorm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; dsimp only [d]; split_ifs <;> simp
  · rw [mem_domainW_iff, coe_symmOf, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have hdiag_ev : (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal hA.eigenvalues := by ext i j; simp
    have hspec : (A : Matrix (Fin n) (Fin n) ℝ) = e (Matrix.diagonal hA.eigenvalues) := by
      simpa [e, hdiag_ev] using hA.spectral_theorem
    have hprod : Xmat * (A : Matrix (Fin n) (Fin n) ℝ) + 1 =
        e (Matrix.diagonal (fun i : Fin n ↦ d i * hA.eigenvalues i + 1)) := by
      conv_lhs => lhs; rhs; rw [hspec]
      dsimp only [Xmat]
      rw [← map_mul e, ← map_one e, ← map_add e]
      congr 1; ext i j
      simp only [Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.one_apply]
      split_ifs <;> ring
    have hdiag_det :
        (Matrix.diagonal (fun i : Fin n ↦ d i * hA.eigenvalues i + 1)).det = 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [d, inv_mul_cancel₀ hi₀])
    rw [hprod, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, hdiag_det,
      mul_zero, zero_mul]

private lemma isOrderEmbeddingOn_sub_const {n : ℕ} {M : Set (SymmetricMatrix n)}
    {φ : M → SymmetricMatrix n} (hφ : IsOrderEmbeddingOn M φ) (B : SymmetricMatrix n) :
    IsOrderEmbeddingOn M (fun X ↦ φ X - B) := by
  rw [isOrderEmbeddingOn_iff] at hφ ⊢
  intro X Y; rw [sub_le_sub_iff_right]; exact hφ X Y

/-- **Theorem `openefekt`** (`\ref{openefekt}`): Let `n ≥ 2` and `φ : (-I, I) → S_n`. Then `φ` is
an order embedding if and only if there exist an invertible real `n × n` matrix `T` and
`A, B ∈ S_n` with `‖A‖ ≤ 1` such that `φ(X) = T (X A + I)⁻¹ X Tᵀ + B` for every `X ∈ (-I, I)`. -/
theorem theorem_openefekt {n : ℕ} (hn : 2 ≤ n)
    (φ : OpenMatrixInterval (-1 : SymmetricMatrix n) 1 → SymmetricMatrix n) :
    IsOrderEmbeddingOn (OpenMatrixInterval (-1 : SymmetricMatrix n) 1) φ ↔
      ∃ (T : Matrix (Fin n) (Fin n) ℝ) (A B : SymmetricMatrix n),
        IsUnit T ∧ ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 ∧
        ∀ X : OpenMatrixInterval (-1 : SymmetricMatrix n) 1,
          (φ X : Matrix (Fin n) (Fin n) ℝ) = mobiusMat T A X.1 + B := by
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · have h0 := zero_mem_openMatrixInterval_neg_one_one (n := n)
    let B : SymmetricMatrix n := φ ⟨0, h0⟩
    obtain ⟨A, T, hT, hsub, hmob⟩ := theorem_main hn isMatrixDomain_openMatrixInterval_neg_one_one
      h0 (isOrderEmbeddingOn_sub_const hφ B) (sub_self _)
    have hA_norm : ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [l2_opNorm_hermitian_eq_pi_norm' (symm_isHermitian A)] at hgt
      have hex : ∃ i₀ : Fin n, 1 < |(symm_isHermitian A).eigenvalues i₀| := by
        by_contra hall; push Not at hall
        have hle : ‖(symm_isHermitian A).eigenvalues‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
            simpa [Real.norm_eq_abs] using hall i
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      have hi₀_ne : (symm_isHermitian A).eigenvalues i₀ ≠ 0 := by
        intro h0'; rw [h0', abs_zero] at hi₀; linarith
      obtain ⟨X, hX_norm, hX_notW⟩ :=
        exists_symm_not_mem_domainW_of_eigenvalue_ne_zero A i₀ hi₀_ne
      exact hX_notW (domainU_subset_domainW A (hsub
        (mem_openMatrixInterval_neg_one_one_iff_norm_lt_one.mpr
          (hX_norm.trans_lt (inv_lt_one_of_one_lt₀ hi₀)))))
    refine ⟨T, A, B, hT, hA_norm, fun X ↦ ?_⟩
    have h1 := hmob X
    rw [coe_sub_symm] at h1
    simpa only [coe_add_symm] using eq_add_of_sub_eq h1
  · rintro ⟨T, A, B, hT, hA, hφ⟩
    have hsub := openMatrixInterval_neg_one_one_subset_domainU hA
    rw [isOrderEmbeddingOn_iff]; intro X Y
    have hφ_eq : ∀ Z : OpenMatrixInterval (-1 : SymmetricMatrix n) 1,
        φ Z = mobiusSymmDomainU T A ⟨Z.1, hsub Z.2⟩ + B := fun Z ↦
      ext_symm (by rw [coe_add_symm, coe_mobiusSymmDomainU]; exact hφ Z)
    change X.1 ≤ Y.1 ↔ φ X ≤ φ Y
    rw [hφ_eq X, hφ_eq Y, add_le_add_iff_right]
    exact isOrderEmbeddingOn_iff.mp (mobiusSymmDomainU_isOrderEmbedding hT A)
      ⟨X.1, hsub X.2⟩ ⟨Y.1, hsub Y.2⟩

/-- **Theorem `vseskupaj`** (`\ref{vseskupaj}`, `Set.univ` subtype version): Let `n ≥ 2` and
`φ : Set.univ → S_n`. Then `φ` is an order embedding if and only if there exist an invertible real
`n × n` matrix `T` and `B ∈ S_n` such that `φ(X) = T X Tᵀ + B` for every `X`. -/
theorem theorem_vseskupaj_on_univ {n : ℕ} (hn : 2 ≤ n)
    (φ : ↥(Set.univ : Set (SymmetricMatrix n)) → SymmetricMatrix n) :
    IsOrderEmbeddingOn (Set.univ : Set (SymmetricMatrix n)) φ ↔
      ∃ (T : Matrix (Fin n) (Fin n) ℝ) (B : SymmetricMatrix n),
        IsUnit T ∧ ∀ X : ↥(Set.univ : Set (SymmetricMatrix n)),
          (φ X : Matrix (Fin n) (Fin n) ℝ) = T * (X.1 : Matrix (Fin n) (Fin n) ℝ) * Tᵀ + B := by
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · let B : SymmetricMatrix n := φ ⟨0, Set.mem_univ _⟩
    obtain ⟨A, T, hT, hsub, hmob⟩ := theorem_main hn isMatrixDomain_univ (Set.mem_univ 0)
      (isOrderEmbeddingOn_sub_const hφ B) (sub_self _)
    have hA0 : A = 0 := by
      by_contra hAne
      have hAnorm : 0 < ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ :=
        norm_pos_iff.mpr fun h0 ↦ hAne (ext_symm (by simpa using h0))
      rw [l2_opNorm_hermitian_eq_pi_norm' (symm_isHermitian A)] at hAnorm
      have hex : ∃ i₀ : Fin n, (symm_isHermitian A).eigenvalues i₀ ≠ 0 := by
        by_contra hall; push Not at hall
        rw [show (symm_isHermitian A).eigenvalues = 0 from funext hall, norm_zero] at hAnorm
        exact lt_irrefl 0 hAnorm
      obtain ⟨i₀, hi₀⟩ := hex
      obtain ⟨X, -, hX_notW⟩ := exists_symm_not_mem_domainW_of_eigenvalue_ne_zero A i₀ hi₀
      exact hX_notW (domainU_subset_domainW A (hsub (Set.mem_univ X)))
    refine ⟨T, B, hT, fun X ↦ ?_⟩
    have h1 := hmob X
    rw [hA0, coe_sub_symm, mobiusMat_def, coe_zero_symm, Matrix.mul_zero, zero_add,
      inv_one, Matrix.mul_one] at h1
    simpa only [coe_add_symm] using eq_add_of_sub_eq h1
  · rintro ⟨T, B, hT, hφ⟩
    rw [isOrderEmbeddingOn_iff]; intro X Y
    have hφ_eq : ∀ Z : ↥(Set.univ : Set (SymmetricMatrix n)), φ Z = symmConj T Z.1 + B :=
      fun Z ↦ ext_symm (by rw [coe_add_symm, coe_symmConj]; exact hφ Z)
    change X.1 ≤ Y.1 ↔ φ X ≤ φ Y
    rw [hφ_eq X, hφ_eq Y, add_le_add_iff_right, symmConj_le_iff_of_isUnit hT]

/-- **Theorem `vseskupaj`** (`\ref{vseskupaj}`): Let `n ≥ 2` and `φ : S_n → S_n`. Then `φ` is an
order embedding if and only if there exist an invertible real `n × n` matrix `T` and `B ∈ S_n`
such that `φ(X) = T X Tᵀ + B` for every `X ∈ S_n`. -/
theorem theorem_vseskupaj {n : ℕ} (hn : 2 ≤ n) (φ : SymmetricMatrix n → SymmetricMatrix n) :
    (∀ X Y : SymmetricMatrix n, X ≤ Y ↔ φ X ≤ φ Y) ↔
      ∃ (T : Matrix (Fin n) (Fin n) ℝ) (B : SymmetricMatrix n),
        IsUnit T ∧ ∀ X : SymmetricMatrix n,
          (φ X : Matrix (Fin n) (Fin n) ℝ) = T * (X : Matrix (Fin n) (Fin n) ℝ) * Tᵀ + B := by
  rw [show (∀ X Y : SymmetricMatrix n, X ≤ Y ↔ φ X ≤ φ Y) ↔
        IsOrderEmbeddingOn (Set.univ : Set (SymmetricMatrix n)) (fun X ↦ φ X.1) from by
      rw [isOrderEmbeddingOn_iff]
      exact ⟨fun h X Y ↦ h X.1 Y.1, fun h X Y ↦ h ⟨X, Set.mem_univ X⟩ ⟨Y, Set.mem_univ Y⟩⟩,
    theorem_vseskupaj_on_univ hn]
  exact ⟨fun ⟨T, B, hT, h⟩ ↦ ⟨T, B, hT, fun X ↦ h ⟨X, Set.mem_univ X⟩⟩,
    fun ⟨T, B, hT, h⟩ ↦ ⟨T, B, hT, fun X ↦ h X.1⟩⟩

end OpenUnitBallAndWholeSpaceClassification

end Papers.arxiv_2606_20126
