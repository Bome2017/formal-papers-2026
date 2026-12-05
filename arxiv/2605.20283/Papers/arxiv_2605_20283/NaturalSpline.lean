module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Kounchev, H. Render, G. Simeonov, Ts.
   Tsachev, "Fast algorithms for interpolation with clamped $L$-splines of order four",
   arXiv:2605.20283, https://arxiv.org/abs/2605.20283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2605_20283.PanelGluing

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Natural $L_\xi^2$-Splines, Tridiagonal System $R\gamma = Q^T\mathbf{g}$, and Uniqueness

Formalization of Section 2 (fast interpolation for natural $L_\xi^2$-splines) of
Kounchev--Render--Simeonov--Tsachev (arXiv:2605.20283):

1. **Natural spline matrix `naturalR`**: symmetric, tridiagonal $m \times m$ matrix with positive
   diagonal and first off-diagonal entries, strict row diagonal dominance for $\xi > 0$ and
   strictly increasing knots (`naturalR_isStrictlyRowDiagDominant`), unit status, nonvanishing
   determinant, and bijectivity of `mulVec`.
2. **Data coupling matrix `naturalQ` and boundary extension `extendNaturalGamma`**: explicit
   formulas for the $(m + 2) \times m$ matrix $Q$, three-term evaluation of $Q^T \mathbf{y}$, and
   extension of the interior vector $\gamma \in \mathbb{R}^m$ by endpoint zeros.
3. **Slope continuity and the linear system `Q^T g = R gamma`**: equivalence between interior
   first-derivative matching of `panelSpline` pieces and `R *ᵥ γ = Qᵀ *ᵥ y`, together with
   `IsNaturalLSpline.naturalQ_transpose_mulVec_eq` and `exists_naturalQ_naturalR_mulVec_eq`.
4. **Construction, uniqueness, and concrete witness**: `naturalGamma`, `naturalSpline`,
   `isNaturalLSpline_naturalSpline`, `isInterpolatingLSpline_naturalSpline`,
   `existsUnique_naturalInterpolatingLSpline`, and `exists_naturalInterpolatingLSpline_witness`.

## Main declarations

* `naturalR`, `naturalR_isSymm`, `naturalR_isTridiagonal`, `naturalR_isStrictlyRowDiagDominant`,
  `isUnit_naturalR`, `det_naturalR_ne_zero`, `mulVec_naturalR_bijective`
* `naturalQ`, `naturalQ_transpose_mulVec_apply`, `extendNaturalGamma`
* `natural_interior_slope_match_iff`, `IsNaturalLSpline.naturalQ_transpose_mulVec_eq`,
  `exists_naturalQ_naturalR_mulVec_eq`
* `naturalGamma`, `naturalSpline`, `isNaturalLSpline_naturalSpline`,
  `isInterpolatingLSpline_naturalSpline`, `naturalSpline_apply_knot`,
  `existsUnique_naturalInterpolatingLSpline`, `exists_naturalInterpolatingLSpline_witness`

## Source correspondence

* `CLAMPLED__SPLINES__v_17__OK___ARXIV__CORRECT.tex`, Section 2
  (`Thm1`, `QTgRgamma`, `ThmQ`, `Qij`, Steps 1--2): natural $L_\xi^2$-spline system $Q^T\mathbf{g}
  = R\gamma$, explicit formulas for $R$ and $Q$, strict row diagonal dominance of $R$, and
  reconstruction/uniqueness of the interpolating natural $L_\xi^2$-spline.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2605_20283

/-! ### 1. Natural Spline Matrix $R$, Symmetry, Tridiagonality, and Diagonal Dominance -/

section NaturalMatrixR

/-- Symmetric tridiagonal `m × m` matrix `R` for natural `L_ξ²`-spline interpolation on knots
`t : Fin (m + 2) → ℝ`. -/
noncomputable def naturalR {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i j : Fin m) ↦
    if i = j then
      rhoFun xi (t i.succ.castSucc - t i.castSucc.castSucc) +
        rhoFun xi (t i.succ.succ - t i.succ.castSucc)
    else if (i : ℕ) + 1 = j then
      sigmaFun xi (t i.succ.succ - t i.succ.castSucc)
    else if (j : ℕ) + 1 = i then
      sigmaFun xi (t j.succ.succ - t j.succ.castSucc)
    else 0

/-- Definitional unfolding of `naturalR`. -/
theorem naturalR_def {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    naturalR xi t = Matrix.of fun (i j : Fin m) ↦
      if i = j then
        rhoFun xi (t i.succ.castSucc - t i.castSucc.castSucc) +
          rhoFun xi (t i.succ.succ - t i.succ.castSucc)
      else if (i : ℕ) + 1 = j then
        sigmaFun xi (t i.succ.succ - t i.succ.castSucc)
      else if (j : ℕ) + 1 = i then
        sigmaFun xi (t j.succ.succ - t j.succ.castSucc)
      else 0 := by rfl

/-- Entrywise evaluation of `naturalR`. -/
@[simp] theorem naturalR_apply {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (i j : Fin m) :
    naturalR xi t i j =
      if i = j then
        rhoFun xi (t i.succ.castSucc - t i.castSucc.castSucc) +
          rhoFun xi (t i.succ.succ - t i.succ.castSucc)
      else if (i : ℕ) + 1 = j then
        sigmaFun xi (t i.succ.succ - t i.succ.castSucc)
      else if (j : ℕ) + 1 = i then
        sigmaFun xi (t j.succ.succ - t j.succ.castSucc)
      else 0 := by rfl

/-- Symmetry of `naturalR`. -/
theorem naturalR_isSymm {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) : (naturalR xi t).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · by_cases hij1 : (i : ℕ) + 1 = j
    · have hji1 : (j : ℕ) + 1 ≠ i := by omega
      simp [hij, hij.symm, hij1, hji1]
    · by_cases hji1 : (j : ℕ) + 1 = i <;> simp [hij, hij.symm, hij1, hji1]

/-- Tridiagonality of `naturalR`. -/
theorem naturalR_isTridiagonal {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    (naturalR xi t).IsTridiagonal := by
  intro i j hij
  have hne : i ≠ j := fun h ↦ by subst h; omega
  have hij1 : (i : ℕ) + 1 ≠ j := by omega
  have hji1 : (j : ℕ) + 1 ≠ i := by omega
  simp [hne, hij1, hji1]

/-- Diagonal entry formula for `naturalR`. -/
theorem naturalR_diag {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (i : Fin m) :
    naturalR xi t i i =
      rhoFun xi (t i.succ.castSucc - t i.castSucc.castSucc) +
        rhoFun xi (t i.succ.succ - t i.succ.castSucc) := by simp

/-- Superdiagonal entry formula for `naturalR`. -/
theorem naturalR_superdiag {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) {i j : Fin m}
    (hij : (i : ℕ) + 1 = j) :
    naturalR xi t i j = sigmaFun xi (t i.succ.succ - t i.succ.castSucc) := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [hne, hij]

/-- Subdiagonal entry formula for `naturalR`. -/
theorem naturalR_subdiag {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) {i j : Fin m}
    (hji : (j : ℕ) + 1 = i) :
    naturalR xi t i j = sigmaFun xi (t i.succ.castSucc - t i.castSucc.castSucc) := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  have hij : (i : ℕ) + 1 ≠ j := by omega
  have hss : j.succ.succ = i.succ.castSucc := Fin.ext (by simp [hji])
  have hsc : j.succ.castSucc = i.castSucc.castSucc := Fin.ext (by simp [hji])
  simp [hne, hij, hji, hss, hsc]

/-- Positivity of every diagonal entry of `naturalR` when `0 < ξ` and `t` is strictly increasing. -/
theorem naturalR_diag_pos {m : ℕ} {xi : ℝ} (hxi : 0 < xi) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) (i : Fin m) : 0 < naturalR xi t i i := by
  rw [naturalR_diag]
  exact add_pos
    (rhoFun_pos hxi (sub_pos.mpr (ht (Fin.lt_def.mpr (by simp)))))
    (rhoFun_pos hxi (sub_pos.mpr (ht (Fin.lt_def.mpr (by simp)))))

/-- Positivity of every superdiagonal entry of `naturalR` when `0 < ξ` and `t` is strictly
increasing. -/
theorem naturalR_superdiag_pos {m : ℕ} {xi : ℝ} (hxi : 0 < xi) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) {i j : Fin m} (hij : (i : ℕ) + 1 = j) :
    0 < naturalR xi t i j := by
  rw [naturalR_superdiag xi t hij]
  exact sigmaFun_pos hxi (sub_pos.mpr (ht (Fin.lt_def.mpr (by simp))))

/-- Positivity of every subdiagonal entry of `naturalR` when `0 < ξ` and `t` is strictly
increasing. -/
theorem naturalR_subdiag_pos {m : ℕ} {xi : ℝ} (hxi : 0 < xi) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) {i j : Fin m} (hji : (j : ℕ) + 1 = i) :
    0 < naturalR xi t i j := by
  rw [naturalR_subdiag xi t hji]
  exact sigmaFun_pos hxi (sub_pos.mpr (ht (Fin.lt_def.mpr (by simp))))

private lemma sum_ite_le_of_unique {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (huniq : ∀ a b, p a → p b → a = b) {c : ℝ} (hc : 0 ≤ c) :
    (∑ x ∈ s, if p x then c else 0) ≤ c := by
  by_cases hex : ∃ a ∈ s, p a
  · obtain ⟨a, has, ha⟩ := hex
    rw [Finset.sum_eq_single a
      (fun b _ hba ↦ ite_eq_right_iff.mpr fun hb ↦ (hba (huniq b a hb ha)).elim)
      (fun hna ↦ (hna has).elim), ite_eq_left_iff.mpr fun h ↦ (h ha).elim]
  · push Not at hex
    rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ (hex b hb h).elim]
    exact hc

/-- Strict row diagonal dominance of `naturalR` when `0 < ξ` and `t` is strictly increasing. -/
theorem naturalR_isStrictlyRowDiagDominant {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) :
    (naturalR xi t).IsStrictlyRowDiagDominant := by
  intro i
  set hL : ℝ := t i.succ.castSucc - t i.castSucc.castSucc
  set hR : ℝ := t i.succ.succ - t i.succ.castSucc
  have hhL : 0 < hL := sub_pos.mpr (ht (Fin.lt_def.mpr (by simp)))
  have hhR : 0 < hR := sub_pos.mpr (ht (Fin.lt_def.mpr (by simp)))
  have hsigL_pos : 0 < sigmaFun xi hL := sigmaFun_pos hxi hhL
  have hsigR_pos : 0 < sigmaFun xi hR := sigmaFun_pos hxi hhR
  have hrhoL_pos : 0 < rhoFun xi hL := rhoFun_pos hxi hhL
  have hrhoR_pos : 0 < rhoFun xi hR := rhoFun_pos hxi hhR
  have hdiag_norm : ‖naturalR xi t i i‖ = rhoFun xi hL + rhoFun xi hR := by
    rw [naturalR_diag]
    exact Real.norm_of_nonneg (add_pos hrhoL_pos hrhoR_pos).le
  have hoff_term : ∀ j ∈ Finset.univ.erase i,
      ‖naturalR xi t i j‖ =
        (if (j : ℕ) + 1 = i then sigmaFun xi hL else 0) +
          (if (i : ℕ) + 1 = j then sigmaFun xi hR else 0) := by
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    by_cases hji : (j : ℕ) + 1 = i
    · have hij : (i : ℕ) + 1 ≠ j := by omega
      rw [naturalR_subdiag xi t hji, Real.norm_of_nonneg hsigL_pos.le]; simp [hji, hij]
    · by_cases hij : (i : ℕ) + 1 = j
      · rw [naturalR_superdiag xi t hij, Real.norm_of_nonneg hsigR_pos.le]; simp [hji, hij]
      · have hne' : i ≠ j := hne.symm
        have h0 : naturalR xi t i j = 0 := by
          rw [naturalR_apply]; split_ifs <;> first | rfl | contradiction
        rw [h0, norm_zero]; simp [hji, hij]
  have hsum_le : (naturalR xi t).offDiagRowSum i ≤ sigmaFun xi hL + sigmaFun xi hR := by
    rw [Matrix.offDiagRowSum_def, Finset.sum_congr rfl hoff_term, Finset.sum_add_distrib]
    exact add_le_add
      (sum_ite_le_of_unique _ _ (fun a b ha hb ↦ Fin.ext (by omega)) hsigL_pos.le)
      (sum_ite_le_of_unique _ _ (fun a b ha hb ↦ Fin.ext (by omega)) hsigR_pos.le)
  have hltL : sigmaFun xi hL < (1 / 2) * rhoFun xi hL := sigmaFun_lt_half_rhoFun hxi hhL
  have hltR : sigmaFun xi hR < (1 / 2) * rhoFun xi hR := sigmaFun_lt_half_rhoFun hxi hhR
  linarith [hdiag_norm]

/-- Invertibility (`IsUnit`) of `naturalR` for `0 < ξ` and strictly increasing `t`. -/
theorem isUnit_naturalR {m : ℕ} {xi : ℝ} (hxi : 0 < xi) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) : IsUnit (naturalR xi t) :=
  (naturalR_isStrictlyRowDiagDominant hxi ht).isUnit

/-- Nonvanishing determinant of `naturalR` for `0 < ξ` and strictly increasing `t`. -/
theorem det_naturalR_ne_zero {m : ℕ} {xi : ℝ} (hxi : 0 < xi) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) : (naturalR xi t).det ≠ 0 :=
  (naturalR_isStrictlyRowDiagDominant hxi ht).det_ne_zero

/-- Bijectivity of `(naturalR xi t).mulVec` for `0 < ξ` and strictly increasing `t`. -/
theorem mulVec_naturalR_bijective {m : ℕ} {xi : ℝ} (hxi : 0 < xi) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) : Function.Bijective (naturalR xi t).mulVec :=
  (naturalR_isStrictlyRowDiagDominant hxi ht).mulVec_bijective

end NaturalMatrixR

/-! ### 2. Data Matrix $Q$, Boundary Extension, and Slope Matching Equivalence -/

section NaturalMatrixQ

/-- Data coupling `(m + 2) × m` matrix `Q` for natural `L_ξ²`-spline interpolation on knots
`t : Fin (m + 2) → ℝ`. -/
noncomputable def naturalQ {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    Matrix (Fin (m + 2)) (Fin m) ℝ :=
  Matrix.of fun (i : Fin (m + 2)) (j : Fin m) ↦
    if i = j.castSucc.castSucc then
      xi / Real.sinh (xi * (t j.succ.castSucc - t j.castSucc.castSucc))
    else if i = j.succ.castSucc then
      -xi * (Real.cosh (xi * (t j.succ.succ - t j.succ.castSucc)) /
          Real.sinh (xi * (t j.succ.succ - t j.succ.castSucc)) +
        Real.cosh (xi * (t j.succ.castSucc - t j.castSucc.castSucc)) /
          Real.sinh (xi * (t j.succ.castSucc - t j.castSucc.castSucc)))
    else if i = j.succ.succ then
      xi / Real.sinh (xi * (t j.succ.succ - t j.succ.castSucc))
    else 0

/-- Definitional unfolding of `naturalQ`. -/
theorem naturalQ_def {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    naturalQ xi t = Matrix.of fun (i : Fin (m + 2)) (j : Fin m) ↦
      if i = j.castSucc.castSucc then
        xi / Real.sinh (xi * (t j.succ.castSucc - t j.castSucc.castSucc))
      else if i = j.succ.castSucc then
        -xi * (Real.cosh (xi * (t j.succ.succ - t j.succ.castSucc)) /
            Real.sinh (xi * (t j.succ.succ - t j.succ.castSucc)) +
          Real.cosh (xi * (t j.succ.castSucc - t j.castSucc.castSucc)) /
            Real.sinh (xi * (t j.succ.castSucc - t j.castSucc.castSucc)))
      else if i = j.succ.succ then
        xi / Real.sinh (xi * (t j.succ.succ - t j.succ.castSucc))
      else 0 := by rfl

/-- Sub-diagonal (upper neighbor) entry `Q (j, j)` of `naturalQ`. -/
theorem naturalQ_apply_sub {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (j : Fin m) :
    naturalQ xi t j.castSucc.castSucc j =
      xi / Real.sinh (xi * (t j.succ.castSucc - t j.castSucc.castSucc)) := by
  rw [naturalQ_def, Matrix.of_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- Diagonal (interior-knot) entry `Q (j + 1, j)` of `naturalQ`. -/
theorem naturalQ_apply_diag {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (j : Fin m) :
    naturalQ xi t j.succ.castSucc j =
      -xi * (Real.cosh (xi * (t j.succ.succ - t j.succ.castSucc)) /
          Real.sinh (xi * (t j.succ.succ - t j.succ.castSucc)) +
        Real.cosh (xi * (t j.succ.castSucc - t j.castSucc.castSucc)) /
          Real.sinh (xi * (t j.succ.castSucc - t j.castSucc.castSucc))) := by
  have hne : j.succ.castSucc ≠ j.castSucc.castSucc :=
    fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [naturalQ_def, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- Super-diagonal (lower neighbor) entry `Q (j + 2, j)` of `naturalQ`. -/
theorem naturalQ_apply_sup {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (j : Fin m) :
    naturalQ xi t j.succ.succ j =
      xi / Real.sinh (xi * (t j.succ.succ - t j.succ.castSucc)) := by
  have hne1 : j.succ.succ ≠ j.castSucc.castSucc :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hne2 : j.succ.succ ≠ j.succ.castSucc :=
    fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [naturalQ_def, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ (hne1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hne2 h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- Off-band vanishing of `naturalQ`. -/
theorem naturalQ_apply_eq_zero {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) {i : Fin (m + 2)}
    {j : Fin m} (h1 : i ≠ j.castSucc.castSucc) (h2 : i ≠ j.succ.castSucc)
    (h3 : i ≠ j.succ.succ) : naturalQ xi t i j = 0 := by
  rw [naturalQ_def, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, ite_eq_right_iff.mpr fun h ↦ (h3 h).elim]

/-- Explicit three-term expansion of `((naturalQ xi t)ᵀ *ᵥ y) j`. -/
theorem naturalQ_transpose_mulVec_apply {m : ℕ} (xi : ℝ) (t y : Fin (m + 2) → ℝ) (j : Fin m) :
    ((naturalQ xi t)ᵀ *ᵥ y) j =
      (xi / Real.sinh (xi * (t j.succ.castSucc - t j.castSucc.castSucc))) *
          y j.castSucc.castSucc -
        xi * (Real.cosh (xi * (t j.succ.succ - t j.succ.castSucc)) /
            Real.sinh (xi * (t j.succ.succ - t j.succ.castSucc)) +
          Real.cosh (xi * (t j.succ.castSucc - t j.castSucc.castSucc)) /
            Real.sinh (xi * (t j.succ.castSucc - t j.castSucc.castSucc))) *
          y j.succ.castSucc +
        (xi / Real.sinh (xi * (t j.succ.succ - t j.succ.castSucc))) * y j.succ.succ := by
  have hne12 : j.succ.castSucc ≠ j.castSucc.castSucc :=
    fun h ↦ by have := congrArg Fin.val h; simp at this
  have hne13 : j.succ.succ ≠ j.castSucc.castSucc :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hne23 : j.succ.succ ≠ j.succ.castSucc :=
    fun h ↦ by have := congrArg Fin.val h; simp at this
  have hsum : ((naturalQ xi t)ᵀ *ᵥ y) j =
      ∑ i : Fin (m + 2), naturalQ xi t i j * y i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j.castSucc.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12, Finset.mem_univ _⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne23,
      Finset.mem_erase.mpr ⟨hne13, Finset.mem_univ _⟩⟩)]
  have hzero : ∑ x ∈ (((Finset.univ : Finset (Fin (m + 2))).erase
      j.castSucc.castSucc).erase j.succ.castSucc).erase j.succ.succ,
      naturalQ xi t x j * y x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx3 := Finset.mem_erase.mp hx
    have hx2 := Finset.mem_erase.mp hx3.2
    have hx1 := Finset.mem_erase.mp hx2.2
    rw [naturalQ_apply_eq_zero xi t hx1.1 hx2.1 hx3.1, zero_mul]
  rw [hzero, add_zero, naturalQ_apply_sub, naturalQ_apply_diag, naturalQ_apply_sup]
  ring

/-- Extend an interior `L_ξ`-vector `gamma : Fin m → ℝ` to `Fin (m + 2) → ℝ` with zero endpoint
values `0` at `0` and `Fin.last (m + 1)`. -/
def extendNaturalGamma {m : ℕ} (gamma : Fin m → ℝ) (i : Fin (m + 2)) : ℝ :=
  if h0 : (i : ℕ) = 0 then 0
  else if hlast : (i : ℕ) = m + 1 then 0
  else gamma ⟨(i : ℕ) - 1, by omega⟩

/-- Definitional unfolding of `extendNaturalGamma`. -/
theorem extendNaturalGamma_def {m : ℕ} (gamma : Fin m → ℝ) :
    extendNaturalGamma gamma = fun i : Fin (m + 2) ↦
      if h0 : (i : ℕ) = 0 then 0
      else if hlast : (i : ℕ) = m + 1 then 0
      else gamma ⟨(i : ℕ) - 1, by omega⟩ := by rfl

/-- Left endpoint value of `extendNaturalGamma` is `0`. -/
@[simp] theorem extendNaturalGamma_zero {m : ℕ} (gamma : Fin m → ℝ) :
    extendNaturalGamma gamma 0 = 0 := by
  rw [extendNaturalGamma_def]; simp

/-- Right endpoint value of `extendNaturalGamma` is `0`. -/
@[simp] theorem extendNaturalGamma_last {m : ℕ} (gamma : Fin m → ℝ) :
    extendNaturalGamma gamma (Fin.last (m + 1)) = 0 := by
  rw [extendNaturalGamma_def]; simp

/-- Interior knot values of `extendNaturalGamma` recover `gamma`. -/
theorem extendNaturalGamma_interior {m : ℕ} (gamma : Fin m → ℝ) (r : Fin m) :
    extendNaturalGamma gamma r.succ.castSucc = gamma r := by
  have hne0 : (r.succ.castSucc : ℕ) ≠ 0 := by simp
  have hnelast : (r.succ.castSucc : ℕ) ≠ m + 1 := by simp; omega
  rw [extendNaturalGamma_def]; dsimp only
  split_ifs <;> first | contradiction | exact congrArg gamma (Fin.ext (by simp))

private lemma naturalR_mulVec_apply {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) (gamma : Fin m → ℝ)
    (r : Fin m) :
    (naturalR xi t *ᵥ gamma) r =
      sigmaFun xi (t r.succ.castSucc - t r.castSucc.castSucc) *
          extendNaturalGamma gamma r.castSucc.castSucc +
        (rhoFun xi (t r.succ.castSucc - t r.castSucc.castSucc) +
            rhoFun xi (t r.succ.succ - t r.succ.castSucc)) *
          extendNaturalGamma gamma r.succ.castSucc +
        sigmaFun xi (t r.succ.succ - t r.succ.castSucc) *
          extendNaturalGamma gamma r.succ.succ := by
  have hsum : (naturalR xi t *ᵥ gamma) r = ∑ k : Fin m, naturalR xi t r k * gamma k := by
    simp only [Matrix.mulVec, dotProduct]
  rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), naturalR_diag,
    ← extendNaturalGamma_interior gamma r]
  have hsplit : ∀ k ∈ Finset.univ.erase r,
      naturalR xi t r k * gamma k =
        (if (k : ℕ) + 1 = r then
          sigmaFun xi (t r.succ.castSucc - t r.castSucc.castSucc) * gamma k else 0) +
        (if (r : ℕ) + 1 = k then
          sigmaFun xi (t r.succ.succ - t r.succ.castSucc) * gamma k else 0) := by
    intro k hk
    have hne : k ≠ r := (Finset.mem_erase.mp hk).1
    by_cases hkr : (k : ℕ) + 1 = r
    · have hrk : (r : ℕ) + 1 ≠ k := by omega
      rw [naturalR_subdiag xi t hkr]; simp [hkr, hrk]
    · by_cases hrk : (r : ℕ) + 1 = k
      · rw [naturalR_superdiag xi t hrk]; simp [hkr, hrk]
      · have hne' : r ≠ k := hne.symm
        have h0 : naturalR xi t r k = 0 := by
          rw [naturalR_apply]; split_ifs <;> first | rfl | contradiction
        rw [h0, zero_mul]; simp [hkr, hrk]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hleft :
      (∑ k ∈ Finset.univ.erase r,
        if (k : ℕ) + 1 = r then
          sigmaFun xi (t r.succ.castSucc - t r.castSucc.castSucc) * gamma k else 0) =
        sigmaFun xi (t r.succ.castSucc - t r.castSucc.castSucc) *
          extendNaturalGamma gamma r.castSucc.castSucc := by
    by_cases hr0 : 0 < (r : ℕ)
    · let kL : Fin m := ⟨(r : ℕ) - 1, by omega⟩
      have hkL_mem : kL ∈ Finset.univ.erase r :=
        Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp [kL]; omega), Finset.mem_univ _⟩
      have hkL_eq : (kL : ℕ) + 1 = r := by simp [kL]; omega
      have hcast : r.castSucc.castSucc = kL.succ.castSucc := Fin.ext (by simp [kL]; omega)
      rw [Finset.sum_eq_single kL
        (fun b _ hb ↦ ite_eq_right_iff.mpr fun hb1 ↦ (hb (Fin.ext (by omega))).elim)
        (fun hna ↦ (hna hkL_mem).elim),
        ite_eq_left_iff.mpr fun h ↦ (h hkL_eq).elim, hcast, extendNaturalGamma_interior]
    · have hr0' : (r : ℕ) = 0 := by omega
      have h0 : r.castSucc.castSucc = 0 := Fin.ext (by simp [hr0'])
      rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega, h0,
        extendNaturalGamma_zero, mul_zero]
  have hright :
      (∑ k ∈ Finset.univ.erase r,
        if (r : ℕ) + 1 = k then
          sigmaFun xi (t r.succ.succ - t r.succ.castSucc) * gamma k else 0) =
        sigmaFun xi (t r.succ.succ - t r.succ.castSucc) *
          extendNaturalGamma gamma r.succ.succ := by
    by_cases hrM : (r : ℕ) + 1 < m
    · let kR : Fin m := ⟨(r : ℕ) + 1, hrM⟩
      have hkR_mem : kR ∈ Finset.univ.erase r :=
        Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp [kR]), Finset.mem_univ _⟩
      have hkR_eq : (r : ℕ) + 1 = kR := by simp [kR]
      have hcast : r.succ.succ = kR.succ.castSucc := Fin.ext (by simp [kR])
      rw [Finset.sum_eq_single kR
        (fun b _ hb ↦ ite_eq_right_iff.mpr fun hb1 ↦ (hb (Fin.ext (by omega))).elim)
        (fun hna ↦ (hna hkR_mem).elim),
        ite_eq_left_iff.mpr fun h ↦ (h hkR_eq).elim, hcast, extendNaturalGamma_interior]
    · have hrM' : (r : ℕ) + 1 = m := by omega
      have hlast : r.succ.succ = Fin.last (m + 1) := Fin.ext (by simp [hrM'])
      rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega, hlast,
        extendNaturalGamma_last, mul_zero]
  rw [hleft, hright]; ring

private lemma slope_match_ring (xi sL sR rL rR g0 g1 g2 y0 y1 y2 cL shL cR shR : ℝ) :
    (sL * g0 + rL * g1 - xi / shL * y0 + xi * cL / shL * y1) -
        (-rR * g1 - sR * g2 - xi * cR / shR * y1 + xi / shR * y2) =
      (sL * g0 + (rL + rR) * g1 + sR * g2) -
        (xi / shL * y0 - xi * (cR / shR + cL / shL) * y1 + xi / shR * y2) := by ring

/-- Equivalence between interior-knot first-derivative continuity of the glued `panelSpline`
pieces and the tridiagonal system `naturalR xi t *ᵥ gamma = (naturalQ xi t)ᵀ *ᵥ y`. -/
theorem natural_interior_slope_match_iff {m : ℕ} {xi : ℝ} (hxi : xi ≠ 0)
    (t y : Fin (m + 2) → ℝ) (gamma : Fin m → ℝ) :
    (∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ)
          (extendNaturalGamma gamma r.castSucc.castSucc)
          (extendNaturalGamma gamma r.castSucc.succ)
          (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
        deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ)
          (extendNaturalGamma gamma r.succ.castSucc)
          (extendNaturalGamma gamma r.succ.succ)
          (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc)) ↔
      naturalR xi t *ᵥ gamma = (naturalQ xi t)ᵀ *ᵥ y := by
  rw [funext_iff]
  refine forall_congr' fun r ↦ ?_
  have hr : r.succ.castSucc = r.castSucc.succ := (Fin.succ_castSucc r).symm
  rw [hr, deriv_panelSpline_right hxi, ← hr, deriv_panelSpline_left hxi,
    naturalR_mulVec_apply, naturalQ_transpose_mulVec_apply]
  have hid := slope_match_ring xi
    (sigmaFun xi (t r.succ.castSucc - t r.castSucc.castSucc))
    (sigmaFun xi (t r.succ.succ - t r.succ.castSucc))
    (rhoFun xi (t r.succ.castSucc - t r.castSucc.castSucc))
    (rhoFun xi (t r.succ.succ - t r.succ.castSucc))
    (extendNaturalGamma gamma r.castSucc.castSucc)
    (extendNaturalGamma gamma r.succ.castSucc) (extendNaturalGamma gamma r.succ.succ)
    (y r.castSucc.castSucc) (y r.succ.castSucc) (y r.succ.succ)
    (Real.cosh (xi * (t r.succ.castSucc - t r.castSucc.castSucc)))
    (Real.sinh (xi * (t r.succ.castSucc - t r.castSucc.castSucc)))
    (Real.cosh (xi * (t r.succ.succ - t r.succ.castSucc)))
    (Real.sinh (xi * (t r.succ.succ - t r.succ.castSucc)))
  exact ⟨fun heq ↦ sub_eq_zero.mp (hid ▸ sub_eq_zero.mpr heq),
    fun heq ↦ sub_eq_zero.mp (hid.symm ▸ sub_eq_zero.mpr heq)⟩

/-- Every natural `L_ξ²`-spline `g` (`0 < ξ`) satisfies `Q^T g_vec = R γ` with `g_vec i = g (t i)`
and `γ r = L_ξ g (t (r + 1))`. -/
theorem IsNaturalLSpline.naturalQ_transpose_mulVec_eq {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} {g : ℝ → ℝ} (hg : IsNaturalLSpline xi t g) :
    (naturalQ xi t)ᵀ *ᵥ (fun i ↦ g (t i)) =
      naturalR xi t *ᵥ (fun r ↦
        diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t r.succ.castSucc)) := by
  let gamma : Fin m → ℝ := fun r ↦
    diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t r.succ.castSucc)
  have hext : ∀ i : Fin (m + 2),
      diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t i) =
      extendNaturalGamma gamma i := by
    intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [extendNaturalGamma_zero]; exact hg.diffOpLWithin_zero
    · refine Fin.lastCases ?_ (fun r ↦ ?_) k
      · rw [Fin.succ_last, extendNaturalGamma_last]; exact hg.diffOpLWithin_last
      · rw [Fin.succ_castSucc, extendNaturalGamma_interior]
  have hmatch := hg.isLSpline.deriv_panel_match hxi
  have hmatch' : ∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ)
          (extendNaturalGamma gamma r.castSucc.castSucc)
          (extendNaturalGamma gamma r.castSucc.succ)
          (g (t r.castSucc.castSucc)) (g (t r.castSucc.succ))) (t r.succ.castSucc) =
        deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ)
          (extendNaturalGamma gamma r.succ.castSucc)
          (extendNaturalGamma gamma r.succ.succ)
          (g (t r.succ.castSucc)) (g (t r.succ.succ))) (t r.succ.castSucc) := fun r ↦ by
    simpa [hext] using hmatch r
  exact ((natural_interior_slope_match_iff hxi.ne' t (fun i ↦ g (t i)) gamma).mp hmatch').symm

/-- For `0 < ξ` and strictly increasing `t`, there exist matrices `Q` and symmetric tridiagonal
strictly row diagonally dominant `R` satisfying `Qᵀ *ᵥ y = R *ᵥ γ` for every natural `L_ξ²`-spline
`g` interpolating `y` at `t`. -/
theorem exists_naturalQ_naturalR_mulVec_eq {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) :
    ∃ (Q : Matrix (Fin (m + 2)) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ),
      R.IsSymm ∧ R.IsTridiagonal ∧ R.IsStrictlyRowDiagDominant ∧
        ∀ (y : Fin (m + 2) → ℝ) (g : ℝ → ℝ),
          IsNaturalLSpline xi t g → IsInterpolatingLSpline xi t y g →
          Qᵀ *ᵥ y = R *ᵥ (fun r ↦
            diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t r.succ.castSucc)) := by
  refine ⟨naturalQ xi t, naturalR xi t, naturalR_isSymm xi t, naturalR_isTridiagonal xi t,
    naturalR_isStrictlyRowDiagDominant hxi ht, fun y g hg_nat hg_int ↦ ?_⟩
  rw [← funext hg_int.apply_knot]
  exact hg_nat.naturalQ_transpose_mulVec_eq hxi

end NaturalMatrixQ

/-! ### 3. Construction, Uniqueness, and Concrete Witness for Natural Interpolation -/

section NaturalInterpolation

/-- Interior `L_ξ`-knot values `γ = R⁻¹ (Qᵀ z)` solving the natural spline linear system. -/
noncomputable def naturalGamma {m : ℕ} (xi : ℝ) (t z : Fin (m + 2) → ℝ) : Fin m → ℝ :=
  (naturalR xi t)⁻¹ *ᵥ ((naturalQ xi t)ᵀ *ᵥ z)

/-- Definitional unfolding of `naturalGamma`. -/
theorem naturalGamma_def {m : ℕ} (xi : ℝ) (t z : Fin (m + 2) → ℝ) :
    naturalGamma xi t z = (naturalR xi t)⁻¹ *ᵥ ((naturalQ xi t)ᵀ *ᵥ z) := by rfl

/-- `naturalGamma` solves `naturalR xi t *ᵥ γ = (naturalQ xi t)ᵀ *ᵥ z` for `0 < ξ` and strictly
increasing `t`. -/
theorem naturalR_mulVec_naturalGamma {m : ℕ} {xi : ℝ} (hxi : 0 < xi) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) (z : Fin (m + 2) → ℝ) :
    naturalR xi t *ᵥ naturalGamma xi t z = (naturalQ xi t)ᵀ *ᵥ z := by
  have hdet : IsUnit (naturalR xi t).det :=
    (naturalR xi t).isUnit_iff_isUnit_det.mp (isUnit_naturalR hxi ht)
  rw [naturalGamma_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Canonical natural `L_ξ²`-spline interpolating `z` at knots `t`. -/
noncomputable def naturalSpline {m : ℕ} (xi : ℝ) (t z : Fin (m + 2) → ℝ) (s : ℝ) : ℝ :=
  piecewisePanelSpline xi t z (extendNaturalGamma (naturalGamma xi t z)) s

/-- Definitional unfolding of `naturalSpline`. -/
theorem naturalSpline_def {m : ℕ} (xi : ℝ) (t z : Fin (m + 2) → ℝ) :
    naturalSpline xi t z =
      piecewisePanelSpline xi t z (extendNaturalGamma (naturalGamma xi t z)) := by rfl

private lemma naturalSpline_hmatch {m : ℕ} {xi : ℝ} (hxi : 0 < xi) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) (z : Fin (m + 2) → ℝ) :
    ∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ)
          (extendNaturalGamma (naturalGamma xi t z) r.castSucc.castSucc)
          (extendNaturalGamma (naturalGamma xi t z) r.castSucc.succ)
          (z r.castSucc.castSucc) (z r.castSucc.succ)) (t r.succ.castSucc) =
        deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ)
          (extendNaturalGamma (naturalGamma xi t z) r.succ.castSucc)
          (extendNaturalGamma (naturalGamma xi t z) r.succ.succ)
          (z r.succ.castSucc) (z r.succ.succ)) (t r.succ.castSucc) :=
  (natural_interior_slope_match_iff hxi.ne' t z (naturalGamma xi t z)).mpr
    (naturalR_mulVec_naturalGamma hxi ht z)

/-- `naturalSpline xi t z` is a natural `L_ξ²`-spline when `0 < ξ` and `t` is strictly
increasing. -/
theorem isNaturalLSpline_naturalSpline {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (z : Fin (m + 2) → ℝ) :
    IsNaturalLSpline xi t (naturalSpline xi t z) := by
  have hm := naturalSpline_hmatch hxi ht z
  refine isNaturalLSpline_iff.mpr ⟨isLSpline_piecewisePanelSpline hxi.ne' ht z _ hm, ?_, ?_⟩
  · rw [naturalSpline_def, diffOpLWithin_piecewisePanelSpline_knot hxi.ne' ht z _ hm 0,
      extendNaturalGamma_zero]
  · rw [naturalSpline_def,
      diffOpLWithin_piecewisePanelSpline_knot hxi.ne' ht z _ hm (Fin.last (m + 1)),
      extendNaturalGamma_last]

/-- Nodal evaluation `naturalSpline xi t z (t i) = z i` at every knot `t i`. -/
theorem naturalSpline_apply_knot {m : ℕ} {xi : ℝ} (hxi : 0 < xi) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) (z : Fin (m + 2) → ℝ) (i : Fin (m + 2)) :
    naturalSpline xi t z (t i) = z i :=
  piecewisePanelSpline_apply_knot hxi.ne' ht z _ i

/-- `naturalSpline xi t z` is an interpolating `L_ξ²`-spline for `z` at `t`. -/
theorem isInterpolatingLSpline_naturalSpline {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (z : Fin (m + 2) → ℝ) :
    IsInterpolatingLSpline xi t z (naturalSpline xi t z) :=
  isInterpolatingLSpline_iff.mpr
    ⟨(isNaturalLSpline_naturalSpline hxi ht z).isLSpline, naturalSpline_apply_knot hxi ht z⟩

/-- Existence and uniqueness of the natural interpolating `L_ξ²`-spline on
`[t 0, t (Fin.last (m + 1))]`, together with uniqueness of the interior `L_ξ`-knot vector `γ`. -/
theorem existsUnique_naturalInterpolatingLSpline {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (z : Fin (m + 2) → ℝ) :
    (∃ g : ℝ → ℝ, IsNaturalLSpline xi t g ∧ IsInterpolatingLSpline xi t z g ∧
      ∀ g' : ℝ → ℝ, IsNaturalLSpline xi t g' → IsInterpolatingLSpline xi t z g' →
        Set.EqOn g' g (Set.Icc (t 0) (t (Fin.last (m + 1)))) ∧
          (fun r : Fin m ↦
            diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g' (t r.succ.castSucc)) =
            naturalGamma xi t z) ∧
      (∃! gamma : Fin m → ℝ, naturalR xi t *ᵥ gamma = (naturalQ xi t)ᵀ *ᵥ z) := by
  have hbij := mulVec_naturalR_bijective hxi ht
  refine ⟨⟨naturalSpline xi t z, isNaturalLSpline_naturalSpline hxi ht z,
      isInterpolatingLSpline_naturalSpline hxi ht z, fun g' hg'_nat hg'_int ↦ ?_⟩,
    ⟨naturalGamma xi t z, naturalR_mulVec_naturalGamma hxi ht z, fun γ hγ ↦
      hbij.1 (hγ.trans (naturalR_mulVec_naturalGamma hxi ht z).symm)⟩⟩
  let γ' : Fin m → ℝ := fun r ↦
    diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g' (t r.succ.castSucc)
  have hsys : naturalR xi t *ᵥ γ' = (naturalQ xi t)ᵀ *ᵥ z := by
    have hnat := hg'_nat.naturalQ_transpose_mulVec_eq hxi
    rw [funext hg'_int.apply_knot] at hnat
    exact hnat.symm
  have hγ'_eq : γ' = naturalGamma xi t z :=
    hbij.1 (hsys.trans (naturalR_mulVec_naturalGamma hxi ht z).symm)
  have hext : (fun i : Fin (m + 2) ↦
      diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g' (t i)) =
      extendNaturalGamma (naturalGamma xi t z) := by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [extendNaturalGamma_zero]; exact hg'_nat.diffOpLWithin_zero
    · refine Fin.lastCases ?_ (fun r ↦ ?_) k
      · rw [Fin.succ_last, extendNaturalGamma_last]; exact hg'_nat.diffOpLWithin_last
      · rw [Fin.succ_castSucc, extendNaturalGamma_interior]
        exact congrFun hγ'_eq r
  have heqOn := hg'_nat.isLSpline.eqOn_piecewisePanelSpline hxi
  rw [funext hg'_int.apply_knot, hext] at heqOn
  exact ⟨heqOn, hγ'_eq⟩

/-- Concrete non-vacuity witness for natural `L_ξ²`-spline interpolation (`m = 1`, `ξ = 1`,
`t = ![0, 1, 2]`, `z = ![0, 1, 0]`). -/
theorem exists_naturalInterpolatingLSpline_witness :
    let t : Fin 3 → ℝ := ![0, 1, 2]
    let z : Fin 3 → ℝ := ![0, 1, 0]
    let g : ℝ → ℝ := naturalSpline (m := 1) 1 t z
    IsNaturalLSpline 1 t g ∧ IsInterpolatingLSpline 1 t z g ∧
      g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 0 ∧ naturalGamma (m := 1) 1 t z 0 ≠ 0 := by
  dsimp only
  let t : Fin 3 → ℝ := ![0, 1, 2]
  let z : Fin 3 → ℝ := ![0, 1, 0]
  have ht : StrictMono t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hxi : (0 : ℝ) < 1 := by norm_num
  have hnat := isNaturalLSpline_naturalSpline hxi ht z
  have hint := isInterpolatingLSpline_naturalSpline hxi ht z
  have hg0 : naturalSpline (m := 1) 1 t z 0 = 0 := by
    simpa [t, z] using naturalSpline_apply_knot hxi ht z 0
  have hg1 : naturalSpline (m := 1) 1 t z 1 = 1 := by
    simpa [t, z] using naturalSpline_apply_knot hxi ht z 1
  have hg2 : naturalSpline (m := 1) 1 t z 2 = 0 := by
    simpa [t, z] using naturalSpline_apply_knot hxi ht z 2
  have hγ_ne : naturalGamma (m := 1) 1 t z 0 ≠ 0 := by
    intro h0
    have hsys := congrFun (naturalR_mulVec_naturalGamma hxi ht z) 0
    have hL : (naturalR (m := 1) 1 t *ᵥ naturalGamma (m := 1) 1 t z) 0 = 0 := by
      simp [Matrix.mulVec, dotProduct, h0]
    rw [hL, naturalQ_transpose_mulVec_apply] at hsys
    have ht0 : t (0 : Fin 1).castSucc.castSucc = 0 := rfl
    have ht1 : t (0 : Fin 1).succ.castSucc = 1 := rfl
    have ht2 : t (0 : Fin 1).succ.succ = 2 := rfl
    have hz0 : z (0 : Fin 1).castSucc.castSucc = 0 := rfl
    have hz1 : z (0 : Fin 1).succ.castSucc = 1 := rfl
    have hz2 : z (0 : Fin 1).succ.succ = 0 := rfl
    rw [ht0, ht1, ht2, hz0, hz1, hz2] at hsys
    have hrhs :
        (1 / Real.sinh (1 * (1 - 0))) * 0 -
          1 * (Real.cosh (1 * (2 - 1)) / Real.sinh (1 * (2 - 1)) +
            Real.cosh (1 * (1 - 0)) / Real.sinh (1 * (1 - 0))) * 1 +
          (1 / Real.sinh (1 * (2 - 1))) * 0 =
        -(2 * (Real.cosh 1 / Real.sinh 1)) := by norm_num; ring
    rw [hrhs] at hsys
    have hpos : 0 < 2 * (Real.cosh 1 / Real.sinh 1) :=
      mul_pos two_pos (div_pos (Real.cosh_pos 1) (Real.sinh_pos_iff.mpr one_pos))
    linarith
  exact ⟨hnat, hint, hg0, hg1, hg2, hγ_ne⟩

end NaturalInterpolation

end Papers.arxiv_2605_20283
