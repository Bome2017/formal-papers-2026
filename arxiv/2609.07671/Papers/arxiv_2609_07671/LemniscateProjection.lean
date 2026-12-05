module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07671.LemniscateScalar
public import Papers.arxiv_2609_07671.LemniscateTC

import Mathlib.Tactic.Positivity
import Papers.arxiv_2609_07671.MMatrixFactor
import Papers.arxiv_2609_07671.MMatrixInverseBound
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Optimal Factors and Projection onto the Scalar Lemniscate Problem

Optimal triangular multiplier factors (`eq:lemni-C-star`, `eq:lemni-T-star`), backward-substitution
path coordinates, rational half-angle projection onto `lemniChainSet`, lower bound `lemniRate ≤ r`,
and tight equality characterization (`lem:lemni-TC-projection`, `eq:lemni-projection-bound`) for
Lemniscate acceleration (`arXiv:2609.07671`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_07671.lemniFactorCStar`,
  `Papers.arxiv_2609_07671.lemniFactorTStar`,
  `Papers.arxiv_2609_07671.lemniFactorCStar_isUnitLowerTriangular`,
  `Papers.arxiv_2609_07671.lemniFactorTStar_isUpperTriangular`,
  `Papers.arxiv_2609_07671.lemniFactorTStar_diag_pos`,
  `Papers.arxiv_2609_07671.isUnit_det_lemniFactorTStar`.
* `Papers.arxiv_2609_07671.lemniProjObj`, `Papers.arxiv_2609_07671.lemniProjB`,
  `Papers.arxiv_2609_07671.lemniProjX`, `Papers.arxiv_2609_07671.lemniProjY`,
  `Papers.arxiv_2609_07671.lemniProjR`, `Papers.arxiv_2609_07671.lemniProjRho`,
  `Papers.arxiv_2609_07671.lemniProj_chain_and_step`.
* `Papers.arxiv_2609_07671.lemni_tc_projection`,
  `Papers.arxiv_2609_07671.IsLemniTCFeasible.lemniRate_le`,
  `Papers.arxiv_2609_07671.lemni_tc_projection_eq`: Lemma 5.6 (`lem:lemni-TC-projection`,
  `eq:lemni-projection-bound`).

## Source correspondence

Formalizes Subsection 5.3 (optimal factors and projection lemma) from
`contents/lemniscate.tex` (`arXiv:2609.07671`):
* `\label{eq:lemni-C-star}`, `\label{eq:lemni-T-star}`: `lemniFactorCStar`, `lemniFactorTStar`,
  `isUnit_det_lemniFactorTStar`.
* `\label{lem:lemni-TC-projection}`, `\label{eq:lemni-projection-bound}`: `lemni_tc_projection`,
  `IsLemniTCFeasible.lemniRate_le`, `lemni_tc_projection_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Filter Matrix Set Topology

/-! ### Optimal factors and projection onto the Lemniscate problem -/

section Projection

/-- Optimal unit lower triangular multiplier factor `C_L^⋆` (`eq:lemni-C-star`) for Lemniscate
acceleration. -/
noncomputable def lemniFactorCStar (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if h : j < i then
      -(lemniPhi N ⟨j.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) i.2⟩ - lemniPhi N j) /
        lemniPhi N i
    else if i = j then 1 else 0

theorem lemniFactorCStar_def (N : ℕ) :
    lemniFactorCStar N = Matrix.of fun i j ↦
      if h : j < i then
        -(lemniPhi N ⟨j.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) i.2⟩ - lemniPhi N j) /
          lemniPhi N i
      else if i = j then 1 else 0 := by rfl

theorem lemniFactorCStar_apply_lt {N : ℕ} {i j : Fin (N + 1)} (hji : j < i) :
    lemniFactorCStar N i j =
      -(lemniPhi N ⟨j.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.2⟩ - lemniPhi N j) /
        lemniPhi N i := by
  simp [lemniFactorCStar, hji]

/-- Optimal upper bidiagonal multiplier factor `T_L^⋆` (`eq:lemni-T-star`) for Lemniscate
acceleration. -/
noncomputable def lemniFactorTStar (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      if h : i < Fin.last N then
        ((1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ)) *
          (lemniPhi N i / lemniPhi N ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp h)⟩)
      else lemniPhi N (Fin.last N)
    else if i.1 + 1 = j.1 then -(1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ)
    else 0

theorem lemniFactorTStar_def (N : ℕ) :
    lemniFactorTStar N = Matrix.of fun i j ↦
      if i = j then
        if h : i < Fin.last N then
          ((1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ)) *
            (lemniPhi N i / lemniPhi N ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp h)⟩)
        else lemniPhi N (Fin.last N)
      else if i.1 + 1 = j.1 then -(1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ)
      else 0 := by rfl

theorem lemniFactorTStar_diag_lt {N : ℕ} {i : Fin (N + 1)} (hi : i < Fin.last N) :
    lemniFactorTStar N i i =
      ((1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ)) *
        (lemniPhi N i / lemniPhi N ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩) := by
  simp [lemniFactorTStar, hi]

theorem lemniFactorTStar_diag_last (N : ℕ) :
    lemniFactorTStar N (Fin.last N) (Fin.last N) = lemniPhi N (Fin.last N) := by
  simp [lemniFactorTStar]

theorem lemniFactorTStar_superdiag {N : ℕ} {i : Fin (N + 1)} (hi : i < Fin.last N) :
    lemniFactorTStar N i ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩ =
      -(1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ) := by
  have hne : i ≠ ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩ := by simp [Fin.ext_iff]
  simp [lemniFactorTStar, hne]

theorem lemniFactorTStar_apply_ne {N : ℕ} {i j : Fin (N + 1)} (hij : i ≠ j)
    (h1 : i.1 + 1 ≠ j.1) : lemniFactorTStar N i j = 0 := by
  simp [lemniFactorTStar, hij, h1]

theorem lemniFactorTStar_apply_gt {N : ℕ} {i j : Fin (N + 1)} (hij : i < j) :
    lemniFactorTStar N i j =
      if i.1 + 1 = j.1 then -(1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ) else 0 := by
  simp [lemniFactorTStar, hij.ne]

/-- `lemniFactorCStar N` is unit lower triangular. -/
theorem lemniFactorCStar_isUnitLowerTriangular (N : ℕ) :
    (lemniFactorCStar N).IsUnitLowerTriangular :=
  ⟨fun i j hij ↦ by
    have hij' : i < j := hij
    simp [lemniFactorCStar, not_lt_of_gt hij', ne_of_lt hij'],
    fun i ↦ by simp [lemniFactorCStar]⟩

/-- `lemniFactorTStar N` is upper triangular. -/
theorem lemniFactorTStar_isUpperTriangular (N : ℕ) :
    (lemniFactorTStar N).IsUpperTriangular := fun i j hji ↦ by
  have hji' : j < i := hji
  simp [lemniFactorTStar, ne_of_gt hji', show i.1 + 1 ≠ j.1 by have := Fin.lt_def.mp hji'; omega]

/-- For `i < Fin.last N`, the successor parameter `lemniRho N i.succ` is strictly positive. -/
theorem lemniRho_succ_pos_of_lt_last {N : ℕ} {i : Fin (N + 1)} (h : i < Fin.last N) :
    0 < lemniRho N i.succ := by
  rw [← lemniRho_last N]
  exact lemniRho_strictAnti N (by rw [Fin.lt_def] at h ⊢; simp at h ⊢; omega)

/-- Every diagonal entry of `lemniFactorTStar N` is strictly positive. -/
theorem lemniFactorTStar_diag_pos (N : ℕ) (i : Fin (N + 1)) :
    0 < lemniFactorTStar N i i := by
  simp only [lemniFactorTStar, of_apply, ↓reduceIte]
  by_cases h : i < Fin.last N
  · simp only [h, ↓reduceDIte]
    have hρ0 := lemniRho_succ_pos_of_lt_last h
    have h1mr : 0 < 1 - lemniRho N i.succ ^ 2 := by nlinarith [lemniRho_succ_lt_one N i]
    exact mul_pos (div_pos h1mr (by positivity)) (div_pos (lemniPhi_pos N i) (lemniPhi_pos N _))
  · simp [h, lemniPhi_pos]

/-- The optimal upper triangular factor `lemniFactorTStar N` has unit determinant. -/
theorem isUnit_det_lemniFactorTStar (N : ℕ) : IsUnit (lemniFactorTStar N).det :=
  isUnit_det_of_isUpperTriangular_pos_diag (lemniFactorTStar_isUpperTriangular N)
    (lemniFactorTStar_diag_pos N)

private lemma sum_subtype_Ici {N : ℕ} (i : Fin (N + 1)) (f : Fin (N + 1) → ℝ) :
    (∑ m : {k : Fin (N + 1) // i ≤ k}, f m.1) = ∑ m ∈ Finset.Ici i, f m :=
  Finset.sum_bij (fun m _ ↦ m.1) (fun m _ ↦ Finset.mem_Ici.mpr m.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun m hm ↦ ⟨⟨m, Finset.mem_Ici.mp hm⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Telescoping sum identity for forward differences on `Finset.Iio i`. -/
theorem sum_Iio_diff {N : ℕ} (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (∑ k ∈ Finset.Iio i,
        if h : k < Fin.last N then f ⟨k.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp h)⟩ - f k
        else 0) = f i - f 0 := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    rw [show Finset.Iio (⟨0, hm⟩ : Fin (N + 1)) = ∅ by ext k; simp, Finset.sum_empty]
    change 0 = f 0 - f 0; ring
  | succ m ih =>
    have hm' : m < N + 1 := Nat.lt_of_succ_lt hm
    have hIio : Finset.Iio (⟨m + 1, hm⟩ : Fin (N + 1)) =
        insert ⟨m, hm'⟩ (Finset.Iio ⟨m, hm'⟩) := by
      ext k; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
    rw [hIio, Finset.sum_insert Finset.notMem_Iio_self, ih hm']
    have hlt : (⟨m, hm'⟩ : Fin (N + 1)) < Fin.last N := by rw [Fin.lt_def]; simp; omega
    simp only [hlt, ↓reduceDIte]; ring

/-- Rational half-angle parameterization of `(x, y)` with `x ≥ 0` and `x^2 + y^2 > 0`. -/
theorem halfAngle_coords {x y : ℝ} (hx : 0 ≤ x) (hxy : 0 < x ^ 2 + y ^ 2) :
    0 < Real.sqrt (x ^ 2 + y ^ 2) ∧ 0 < x + Real.sqrt (x ^ 2 + y ^ 2) ∧
      x = Real.sqrt (x ^ 2 + y ^ 2) * (1 - (y / (x + Real.sqrt (x ^ 2 + y ^ 2))) ^ 2) /
          (1 + (y / (x + Real.sqrt (x ^ 2 + y ^ 2))) ^ 2) ∧
      y = Real.sqrt (x ^ 2 + y ^ 2) * (2 * (y / (x + Real.sqrt (x ^ 2 + y ^ 2)))) /
          (1 + (y / (x + Real.sqrt (x ^ 2 + y ^ 2))) ^ 2) := by
  set R := Real.sqrt (x ^ 2 + y ^ 2)
  set ρ := y / (x + R)
  have hR : 0 < R := Real.sqrt_pos.mpr hxy
  have hR2 : R ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hxy.le
  have hxR : 0 < x + R := by linarith
  have h1p : 1 + ρ ^ 2 = 2 * R / (x + R) := by dsimp [ρ]; field_simp [hxR.ne']; nlinarith
  have h1m : 1 - ρ ^ 2 = 2 * x / (x + R) := by dsimp [ρ]; field_simp [hxR.ne']; nlinarith
  refine ⟨hR, hxR, ?_, ?_⟩
  · rw [h1p, h1m]; field_simp [hxR.ne', hR.ne']
  · rw [h1p]; dsimp [ρ]; field_simp [hxR.ne', hR.ne']

private lemma halfAngle_antitone {x₀ y₀ x₁ y₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x₁) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₀)
    (h₀ : 0 < x₀ ^ 2 + y₀ ^ 2) (h₁ : 0 < x₁ ^ 2 + y₁ ^ 2) :
    y₁ / (x₁ + Real.sqrt (x₁ ^ 2 + y₁ ^ 2)) ≤ y₀ / (x₀ + Real.sqrt (x₀ ^ 2 + y₀ ^ 2)) := by
  obtain ⟨hR₀, hxR₀, hx₀_eq, hy₀_eq⟩ := halfAngle_coords hx₀ h₀
  obtain ⟨hR₁, hxR₁, hx₁_eq, hy₁_eq⟩ := halfAngle_coords (hx₀.trans hx) h₁
  set R₀ := Real.sqrt (x₀ ^ 2 + y₀ ^ 2)
  set R₁ := Real.sqrt (x₁ ^ 2 + y₁ ^ 2)
  set ρ₀ := y₀ / (x₀ + R₀)
  set ρ₁ := y₁ / (x₁ + R₁)
  have hρ₀_nn : 0 ≤ ρ₀ := div_nonneg (hy₁.trans hy) hxR₀.le
  have hρ₁_nn : 0 ≤ ρ₁ := div_nonneg hy₁ hxR₁.le
  have hcross : 0 ≤ x₁ * y₀ - x₀ * y₁ := by
    nlinarith [mul_le_mul_of_nonneg_right hx hy₁, mul_le_mul_of_nonneg_left hy (hx₀.trans hx)]
  have hid : x₁ * y₀ - x₀ * y₁ =
      2 * R₀ * R₁ * (ρ₀ - ρ₁) * (1 + ρ₀ * ρ₁) / ((1 + ρ₀ ^ 2) * (1 + ρ₁ ^ 2)) := by
    rw [hx₀_eq, hy₀_eq, hx₁_eq, hy₁_eq]; field_simp; ring
  rw [hid, div_nonneg_iff] at hcross
  have hden_pos : 0 < (1 + ρ₀ ^ 2) * (1 + ρ₁ ^ 2) := by positivity
  rcases hcross with ⟨hnum, _⟩ | ⟨_, hden_np⟩
  · have hpos_fac : 0 < 2 * R₀ * R₁ * (1 + ρ₀ * ρ₁) := by positivity
    linarith [nonneg_of_mul_nonneg_right (by linarith :
      0 ≤ (2 * R₀ * R₁ * (1 + ρ₀ * ρ₁)) * (ρ₀ - ρ₁)) hpos_fac]
  · linarith

private lemma halfAngle_step_identity {x₀ y₀ x₁ y₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 < x₁) (hy₀ : 0 < y₀) (_hy₁ : 0 ≤ y₁) :
    ((x₁ - x₀) ^ 2 + (y₀ - y₁) ^ 2) / (2 * x₁ * y₀) =
      (Real.sqrt (x₀ ^ 2 + y₀ ^ 2) - Real.sqrt (x₁ ^ 2 + y₁ ^ 2)) ^ 2 / (2 * x₁ * y₀) +
        lemniPsi (y₀ / (x₀ + Real.sqrt (x₀ ^ 2 + y₀ ^ 2)))
          (y₁ / (x₁ + Real.sqrt (x₁ ^ 2 + y₁ ^ 2))) := by
  obtain ⟨hR₀, hxR₀, hx₀_eq, hy₀_eq⟩ := halfAngle_coords (x := x₀) (y := y₀) hx₀ (by positivity)
  obtain ⟨hR₁, _, hx₁_eq, hy₁_eq⟩ := halfAngle_coords (x := x₁) (y := y₁) hx₁.le (by positivity)
  set R₀ := Real.sqrt (x₀ ^ 2 + y₀ ^ 2)
  set R₁ := Real.sqrt (x₁ ^ 2 + y₁ ^ 2)
  set ρ₀ := y₀ / (x₀ + R₀)
  set ρ₁ := y₁ / (x₁ + R₁)
  have hρ₀_pos : 0 < ρ₀ := div_pos hy₀ hxR₀
  have h1mρ₁ : 0 < 1 - ρ₁ ^ 2 := by
    have h := hx₁; rw [hx₁_eq, div_pos_iff_of_pos_right (by positivity)] at h
    exact pos_of_mul_pos_right h hR₁.le
  rw [hx₀_eq, hy₀_eq, hx₁_eq, hy₁_eq, lemniPsi_def]
  field_simp [hR₀.ne', hR₁.ne', hρ₀_pos.ne', h1mρ₁.ne']; ring

/-- Maximum diagonal ratio `max_i ((Tᵀ 1)_i^2 + (C⁻¹)_{N, i}^2) / (2 T_{i, i})` in
`eq:lemni-projection-bound`. -/
noncomputable def lemniProjObj {N : ℕ}
    (T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦
    (((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 + (C⁻¹ (Fin.last N) i) ^ 2) / (2 * T i i)

theorem lemniProjObj_def {N : ℕ} (T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    lemniProjObj T C = Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦
      (((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 + (C⁻¹ (Fin.last N) i) ^ 2) / (2 * T i i) := by
  rfl

private lemma mulVec_transpose_inv_row_last {N : ℕ} {C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hC : C.IsUnitLowerTriangular) :
    Cᵀ.mulVec (fun i ↦ C⁻¹ (Fin.last N) i) = stdBasis (Fin.last N) := by
  ext i
  have hmul := congrFun (congrFun hC.inv_mul (Fin.last N)) i
  simp only [Matrix.mul_apply] at hmul
  rw [mulVec, dotProduct, show (∑ k, Cᵀ i k * C⁻¹ (Fin.last N) k) =
    ∑ k, C⁻¹ (Fin.last N) k * C k i from
      Finset.sum_congr rfl fun _ _ ↦ by simp [transpose_apply, mul_comm], hmul, stdBasis_apply]
  by_cases h : i = Fin.last N
  · subst h; simp
  · simp [h, one_apply_ne (Ne.symm h)]

private lemma exists_lemniProjB {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (hfeas : IsLemniTCFeasible W T C r) :
    ∃ b : Fin (N + 1) → ℝ, T.mulVec b = stdBasis (Fin.last N) ∧
      (∀ i, T i i = 0 → b i = 0) ∧ (∀ i, 0 ≤ b i) ∧
      ∀ b' : Fin (N + 1) → ℝ, T.mulVec b' = stdBasis (Fin.last N) →
        (∀ i, T i i = 0 → b' i = 0) → b' = b := by
  have hTC := hfeas.admissibleFactors
  have hdiag := (lemni_eliminate_W hTC hfeas.pos).mp ⟨W, hfeas⟩
  let q : Fin (N + 1) → ℝ := fun i ↦ C⁻¹ (Fin.last N) i
  have hCol0 : ∀ i, T i i = 0 → ∀ k, T k i = 0 := fun i hi ↦
    col_eq_zero_of_diag_eq_zero hTC.isUpperTriangular (fun a b hab ↦ hTC.strictUpper_nonpos hab)
      (hTC.colSum_T_nonneg i) hi
  have hq0 : ∀ i, T i i = 0 → q i = 0 := fun i hi ↦ by
    have h0 := hdiag i; rw [hi, mul_zero] at h0
    nlinarith [sq_nonneg ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i), sq_nonneg (q i)]
  have he_tr : stdBasis (Fin.last N) ∈ LinearMap.range (T * C)ᵀ.mulVecLin :=
    ⟨solveLowerTt T q, by
      rw [mulVecLin_apply, transpose_mul, ← mulVec_mulVec,
        mulVec_solveLowerTt hTC.isUpperTriangular hCol0 hq0,
        mulVec_transpose_inv_row_last hTC.isUnitLowerTriangular_C]⟩
  obtain ⟨w, hw⟩ : stdBasis (Fin.last N) ∈ LinearMap.range (T * C).mulVecLin := by
    rwa [range_mulVecLin_eq_range_transpose hTC.hasNonposOffDiag hTC.isRowColSumNonneg]
  rw [mulVecLin_apply, ← mulVec_mulVec] at hw
  exact exists_unique_mulVec_eq_of_mem_range hTC.isUpperTriangular hTC.diag_nonneg
    (fun a b hab ↦ hTC.strictUpper_nonpos hab) hCol0 ⟨C.mulVec w, hw⟩
    fun i ↦ by rw [stdBasis_apply]; split_ifs <;> norm_num

/-- Canonical backward-substitution vector `b ≥ 0` solving `T * b = e_N` with `b_i = 0` when
`T_{i, i} = 0`. -/
noncomputable def lemniProjB {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) : Fin (N + 1) → ℝ :=
  (exists_lemniProjB hfeas).choose

theorem lemniProjB_spec {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) :
    T.mulVec (lemniProjB hfeas) = stdBasis (Fin.last N) ∧
    (∀ i, T i i = 0 → lemniProjB hfeas i = 0) ∧ (∀ i, 0 ≤ lemniProjB hfeas i) :=
  let ⟨h1, h2, h3, _⟩ := (exists_lemniProjB hfeas).choose_spec; ⟨h1, h2, h3⟩

/-- Cumulative horizontal projection path coordinate `E_{k - 1}` for `k : Fin (N + 2)`. -/
noncomputable def lemniProjX {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) (k : Fin (N + 2)) : ℝ :=
  ∑ j : Fin (N + 1),
    if j.1 < k.1 then (Tᵀ.mulVec (onesVec (Fin (N + 1)))) j * lemniProjB hfeas j else 0

/-- Cumulative vertical projection path coordinate `D_k` for `k : Fin (N + 2)`. -/
noncomputable def lemniProjY {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) (k : Fin (N + 2)) : ℝ :=
  ∑ j : Fin (N + 1), if k.1 ≤ j.1 then lemniProjB hfeas j * C⁻¹ (Fin.last N) j else 0

/-- Euclidean radius `R_k = √(E_{k - 1}^2 + D_k^2)` of the projection path. -/
noncomputable def lemniProjR {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) (k : Fin (N + 2)) : ℝ :=
  Real.sqrt (lemniProjX hfeas k ^ 2 + lemniProjY hfeas k ^ 2)

theorem lemniProjR_def {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) (k : Fin (N + 2)) :
    lemniProjR hfeas k = Real.sqrt (lemniProjX hfeas k ^ 2 + lemniProjY hfeas k ^ 2) := by rfl

/-- Half-angle coordinate `ρ_k = D_k / (E_{k - 1} + R_k)` along the projection path. -/
noncomputable def lemniProjRho {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) (k : Fin (N + 2)) : ℝ :=
  lemniProjY hfeas k / (lemniProjX hfeas k + lemniProjR hfeas k)

theorem lemniProjRho_def {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) (k : Fin (N + 2)) :
    lemniProjRho hfeas k = lemniProjY hfeas k / (lemniProjX hfeas k + lemniProjR hfeas k) := by rfl

theorem lemniProjX_step {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) (i : Fin (N + 1)) :
    lemniProjX hfeas i.succ - lemniProjX hfeas i.castSucc =
      (Tᵀ.mulVec (onesVec (Fin (N + 1)))) i * lemniProjB hfeas i := by
  rw [lemniProjX, lemniProjX, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    by_cases hlt : j.1 < i.1
    · simp [Fin.val_succ, Fin.val_castSucc, hlt, show j.1 < i.1 + 1 by omega]
    · simp [Fin.val_succ, Fin.val_castSucc, hlt,
        show ¬ j.1 < i.1 + 1 by have := Fin.val_ne_of_ne hji; omega]
  · intro h; exact (h (Finset.mem_univ i)).elim

theorem lemniProjY_step {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) (i : Fin (N + 1)) :
    lemniProjY hfeas i.castSucc - lemniProjY hfeas i.succ =
      lemniProjB hfeas i * C⁻¹ (Fin.last N) i := by
  rw [lemniProjY, lemniProjY, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    by_cases hle : i.1 ≤ j.1
    · simp [Fin.val_succ, Fin.val_castSucc, hle,
        show i.1 + 1 ≤ j.1 by have := Fin.val_ne_of_ne hji; omega]
    · simp [Fin.val_succ, Fin.val_castSucc, hle, show ¬ i.1 + 1 ≤ j.1 by omega]
  · intro h; exact (h (Finset.mem_univ i)).elim

private lemma lemniProjY_castSucc_eq {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) (i : Fin (N + 1)) :
    lemniProjY hfeas i.castSucc = ∑ j ∈ Finset.Ici i, lemniProjB hfeas j * C⁻¹ (Fin.last N) j := by
  rw [lemniProjY, Finset.sum_ite, Finset.sum_const_zero, add_zero]; congr 1; ext j; simp

private lemma lemniProj_forward_cut {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) (i : Fin (N + 1)) :
    lemniProjX hfeas i.succ =
      T i i * lemniProjB hfeas i +
        ∑ k ∈ Finset.Iio i, ∑ j ∈ Finset.Ioi i, (-T k j) * lemniProjB hfeas j := by
  have hTu := hfeas.admissibleFactors.isUpperTriangular
  obtain ⟨hb_eq, _, _⟩ := lemniProjB_spec hfeas
  have hx_eq : lemniProjX hfeas i.succ =
      ∑ j ∈ Finset.Iic i, (Tᵀ.mulVec (onesVec (Fin (N + 1)))) j * lemniProjB hfeas j := by
    rw [lemniProjX, Finset.sum_ite, Finset.sum_const_zero, add_zero]; congr 1; ext j; simp
  have hp_Iic : ∀ j ∈ Finset.Iic i,
      (Tᵀ.mulVec (onesVec (Fin (N + 1)))) j = ∑ k ∈ Finset.Iic i, T k j := fun j hj ↦ by
    rw [transpose_mulVec_onesVec, ← Finset.sum_subset (Finset.subset_univ (Finset.Iic i))]
    exact fun k _ hki ↦
      hTu ((Finset.mem_Iic.mp hj).trans_lt (not_le.mp (mt Finset.mem_Iic.mpr hki)))
  have hswap : lemniProjX hfeas i.succ =
      ∑ k ∈ Finset.Iic i, ∑ j ∈ Finset.Iic i, T k j * lemniProjB hfeas j := by
    rw [hx_eq, show (∑ j ∈ Finset.Iic i,
        (Tᵀ.mulVec (onesVec (Fin (N + 1)))) j * lemniProjB hfeas j) =
      ∑ j ∈ Finset.Iic i, ∑ k ∈ Finset.Iic i, T k j * lemniProjB hfeas j from
        Finset.sum_congr rfl fun j hj ↦ by rw [hp_Iic j hj, Finset.sum_mul], Finset.sum_comm]
  have hIic : Finset.Iic i = insert i (Finset.Iio i) := by ext k; simp [le_iff_eq_or_lt]
  rw [hswap, hIic, Finset.sum_insert Finset.notMem_Iio_self,
    Finset.sum_insert Finset.notMem_Iio_self,
    show ∑ j ∈ Finset.Iio i, T i j * lemniProjB hfeas j = 0 from
      Finset.sum_eq_zero fun j hj ↦ by rw [hTu (Finset.mem_Iio.mp hj), zero_mul],
    add_zero, ← hIic]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_ne : k ≠ Fin.last N := ne_of_lt ((Finset.mem_Iio.mp hk).trans_le (Fin.le_last i))
  have hrow0 : ∑ j : Fin (N + 1), T k j * lemniProjB hfeas j = 0 := by
    simpa only [mulVec, dotProduct, stdBasis_apply_ne hk_ne] using congrFun hb_eq k
  have huniv : (Finset.univ : Finset (Fin (N + 1))) = Finset.Iic i ∪ Finset.Ioi i := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi,
      true_iff]; exact le_or_gt j i
  rw [huniv, Finset.sum_union (Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
    not_lt_of_ge (Finset.mem_Iic.mp hj1) (Finset.mem_Ioi.mp hj2))] at hrow0
  linarith [show ∑ j ∈ Finset.Ioi i, (-T k j) * lemniProjB hfeas j =
    -∑ j ∈ Finset.Ioi i, T k j * lemniProjB hfeas j by simp [neg_mul, Finset.sum_neg_distrib]]

theorem lemniProj_reverse_cut {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) (i : Fin (N + 1)) :
    lemniProjB hfeas i ≤ lemniProjY hfeas i.castSucc := by
  have hTC := hfeas.admissibleFactors
  have hTu := hTC.isUpperTriangular
  have hC := hTC.isUnitLowerTriangular_C
  obtain ⟨hb_eq, hb_zero, hb_nn⟩ := lemniProjB_spec hfeas
  have hy_eq := lemniProjY_castSucc_eq hfeas i
  by_cases hT0 : T i i = 0
  · rw [hb_zero i hT0, hy_eq]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb_nn j) (hTC.inv_C_nonneg _ _)
  · let κ := {k : Fin (N + 1) // i ≤ k}
    let sub : κ → Fin (N + 1) := Subtype.val
    let idx_i : κ := ⟨i, le_rfl⟩
    let idx_N : κ := ⟨Fin.last N, Fin.le_last i⟩
    let A := T * C
    have hCinv_low := hC.inv
    have hA_sub : A.submatrix sub sub = T.submatrix sub sub * C.submatrix sub sub := by
      ext a c; simp only [A, sub, submatrix_apply, Matrix.mul_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici i)), ← sum_subtype_Ici]
      exact fun m _ hm ↦ by
        rw [hTu ((not_le.mp (mt Finset.mem_Ici.mpr hm)).trans_le a.2), zero_mul]
    have hC_sub_mul_Cinv : ∀ w : Fin (N + 1) → ℝ,
        (C.submatrix sub sub).mulVec (fun k : κ ↦ ∑ j : κ, C⁻¹ k.1 j.1 * w j.1) =
          fun a : κ ↦ w a.1 := fun w ↦ by
      ext a; simp only [mulVec, dotProduct, sub, submatrix_apply]
      rw [show (∑ m : κ, C a.1 m.1 * ∑ j : κ, C⁻¹ m.1 j.1 * w j.1) =
        ∑ j : κ, (∑ m : κ, C a.1 m.1 * C⁻¹ m.1 j.1) * w j.1 from by
          simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
          exact Finset.sum_comm (s := (Finset.univ : Finset κ)) (t := (Finset.univ : Finset κ))
            (f := fun m j : κ ↦ C a.1 m.1 * C⁻¹ m.1 j.1 * w j.1)]
      have hinner : ∀ j : κ, ∑ m : κ, C a.1 m.1 * C⁻¹ m.1 j.1 = (1 : Matrix _ _ ℝ) a.1 j.1 :=
        fun j ↦ by
          rw [← hC.mul_inv, Matrix.mul_apply,
            show (∑ m : κ, C a.1 m.1 * C⁻¹ m.1 j.1) = ∑ m ∈ Finset.Ici i, C a.1 m * C⁻¹ m j.1 from
              sum_subtype_Ici i fun m ↦ C a.1 m * C⁻¹ m j.1]
          exact Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun m _ hm ↦ by
            rw [hCinv_low.apply_of_lt ((not_le.mp (mt Finset.mem_Ici.mpr hm)).trans_le j.2),
              mul_zero]
      simp_rw [hinner]; rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; rw [one_apply_ne (fun h ↦ hja (Subtype.ext h.symm)), zero_mul]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    let u : κ → ℝ := fun k ↦ ∑ j : κ, C⁻¹ k.1 j.1 * lemniProjB hfeas j.1
    let v : κ → ℝ := fun k ↦ ∑ j : κ, C⁻¹ k.1 j.1 * ((T i i)⁻¹ * stdBasis i j.1)
    have hu_eq : (A.submatrix sub sub).mulVec u = stdBasis idx_N := by
      rw [hA_sub, ← mulVec_mulVec, hC_sub_mul_Cinv]
      ext a; simp only [mulVec, dotProduct, sub, submatrix_apply]
      have hTsub : ∑ j : κ, T a.1 j.1 * lemniProjB hfeas j.1 =
          (T.mulVec (lemniProjB hfeas)) a.1 := by
        rw [mulVec, dotProduct,
          show (∑ j : κ, T a.1 j.1 * lemniProjB hfeas j.1) =
            ∑ j ∈ Finset.Ici i, T a.1 j * lemniProjB hfeas j from
            sum_subtype_Ici i fun j ↦ T a.1 j * lemniProjB hfeas j]
        exact Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj ↦ by
          rw [hTu ((not_le.mp (mt Finset.mem_Ici.mpr hj)).trans_le a.2), zero_mul]
      rw [hTsub, hb_eq, stdBasis_apply, stdBasis_apply]
      by_cases h : a = idx_N
      · subst h; simp [idx_N]
      · simp [h, show a.1 ≠ Fin.last N from fun hv ↦ h (Subtype.ext hv)]
    have hv_eq : (A.submatrix sub sub).mulVec v = stdBasis idx_i := by
      rw [hA_sub, ← mulVec_mulVec,
        hC_sub_mul_Cinv (fun j ↦ (T i i)⁻¹ * stdBasis i j)]
      ext a; simp only [mulVec, dotProduct, sub, submatrix_apply]
      rw [Finset.sum_eq_single idx_i]
      · simp only [idx_i, stdBasis_apply_same, mul_one]
        by_cases h : a = idx_i
        · subst h; simp [idx_i, mul_inv_cancel₀ hT0]
        · have ha_ne : a.1 ≠ i := fun hv ↦ h (Subtype.ext hv)
          rw [stdBasis_apply_ne h, hTu (lt_of_le_of_ne a.2 ha_ne.symm), zero_mul]
      · intro j _ hji; rw [stdBasis_apply_ne (fun hv ↦ hji (Subtype.ext hv)), mul_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ idx_i)).elim
    have hbound := (mulVec_submatrix_Ici_eq_single_bound hTC.hasNonposOffDiag
      hTC.isRowColSumNonneg i hu_eq hv_eq).2
    have hui : u idx_i = lemniProjB hfeas i := by
      dsimp [u, idx_i]; rw [Finset.sum_eq_single idx_i]
      · simp [idx_i, hCinv_low.apply_diag i]
      · intro j _ hji
        rw [hCinv_low.apply_of_lt (lt_of_le_of_ne j.2 fun hv ↦ hji (Subtype.ext hv.symm)),
          zero_mul]
      · intro h; exact (h (Finset.mem_univ idx_i)).elim
    have huN : u idx_N = lemniProjY hfeas i.castSucc := by
      rw [hy_eq]; dsimp [u, idx_N]
      rw [show (∑ j : κ, C⁻¹ (Fin.last N) j.1 * lemniProjB hfeas j.1) =
        ∑ j : κ, lemniProjB hfeas j.1 * C⁻¹ (Fin.last N) j.1 from
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
        sum_subtype_Ici i fun j ↦ lemniProjB hfeas j * C⁻¹ (Fin.last N) j]
    linarith [le_trans hbound (min_le_left _ _)]

theorem lemniProj_chain_and_step {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) :
    lemniProjObj T C ≤ Real.sqrt r ∧ 0 ≤ lemniProjObj T C ∧
    lemniProjR hfeas (Fin.last (N + 1)) = 1 ∧
    (∀ k, 0 ≤ lemniProjX hfeas k ∧ 0 ≤ lemniProjY hfeas k ∧
      0 < lemniProjX hfeas k ^ 2 + lemniProjY hfeas k ^ 2) ∧
    (∀ i, 0 < lemniProjY hfeas i.castSucc ∧
      T i i * lemniProjB hfeas i ≤ lemniProjX hfeas i.succ) ∧
    lemniProjRho hfeas ∈ lemniChainSet N ∧
    (∀ i : Fin (N + 1),
      lemniPsi (lemniProjRho hfeas i.castSucc) (lemniProjRho hfeas i.succ) ≤ lemniProjObj T C ∧
      (0 < lemniProjX hfeas i.succ →
        (lemniProjR hfeas i.castSucc - lemniProjR hfeas i.succ) ^ 2 /
            (2 * lemniProjX hfeas i.succ * lemniProjY hfeas i.castSucc) +
          lemniPsi (lemniProjRho hfeas i.castSucc) (lemniProjRho hfeas i.succ) ≤
        lemniProjObj T C * ((T i i * lemniProjB hfeas i) / lemniProjX hfeas i.succ) *
          (lemniProjB hfeas i / lemniProjY hfeas i.castSucc))) := by
  have hTC := hfeas.admissibleFactors
  have hr := hfeas.pos
  have hdiag := (lemni_eliminate_W hTC hr).mp ⟨W, hfeas⟩
  obtain ⟨hb_eq, _, hb_nn⟩ := lemniProjB_spec hfeas
  have hp_nn := hTC.colSum_T_nonneg
  have hq_nn : ∀ i, 0 ≤ C⁻¹ (Fin.last N) i := fun i ↦ hTC.inv_C_nonneg _ i
  have hm_le : lemniProjObj T C ≤ Real.sqrt r := by
    rw [lemniProjObj, Finset.sup'_le_iff]; intro i _
    by_cases hT0 : T i i = 0
    · simp [hT0, Real.sqrt_nonneg]
    · rw [div_le_iff₀ (mul_pos two_pos (lt_of_le_of_ne (hTC.diag_nonneg i) (Ne.symm hT0)))]
      linarith [hdiag i]
  have hm_nn : 0 ≤ lemniProjObj T C :=
    (div_nonneg (by positivity) (mul_nonneg zero_le_two (hTC.diag_nonneg 0))).trans
      (Finset.le_sup' (f := fun i : Fin (N + 1) ↦
        (((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 + (C⁻¹ (Fin.last N) i) ^ 2) / (2 * T i i))
        (Finset.mem_univ 0))
  have hpq_le_m : ∀ i : Fin (N + 1),
      ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 + (C⁻¹ (Fin.last N) i) ^ 2 ≤
        2 * T i i * lemniProjObj T C := fun i ↦ by
    by_cases hT0 : T i i = 0
    · have h0 := hdiag i; rw [hT0, mul_zero] at h0; simpa [hT0] using h0
    · have hpos : 0 < 2 * T i i :=
        mul_pos two_pos (lt_of_le_of_ne (hTC.diag_nonneg i) (Ne.symm hT0))
      have hsup := (div_le_iff₀ hpos).mp (Finset.le_sup' (f := fun j : Fin (N + 1) ↦
        (((Tᵀ.mulVec (onesVec (Fin (N + 1)))) j) ^ 2 + (C⁻¹ (Fin.last N) j) ^ 2) / (2 * T j j))
        (Finset.mem_univ i))
      change _ ≤ lemniProjObj T C * (2 * T i i) at hsup; linarith
  have hbN_pos : 0 < lemniProjB hfeas (Fin.last N) := by
    have hN := congrFun hb_eq (Fin.last N)
    rw [mulVec, dotProduct, stdBasis_apply_same, Finset.sum_eq_single (Fin.last N)] at hN
    · by_contra hle
      have h0 : lemniProjB hfeas (Fin.last N) = 0 := le_antisymm (le_of_not_gt hle) (hb_nn _)
      rw [h0, mul_zero] at hN; norm_num at hN
    · intro j _ hj
      have h0 : T (Fin.last N) j = 0 := hTC.isUpperTriangular (lt_of_le_of_ne (Fin.le_last j) hj)
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hX0 : lemniProjX hfeas 0 = 0 := by simp [lemniProjX]
  have hXlast : lemniProjX hfeas (Fin.last (N + 1)) = 1 := by
    simp only [lemniProjX, show ∀ j : Fin (N + 1), j.1 < (Fin.last (N + 1)).1 from fun j ↦ j.2,
      ↓reduceIte]
    calc
      (∑ j : Fin (N + 1), (Tᵀ.mulVec (onesVec (Fin (N + 1)))) j * lemniProjB hfeas j) =
          ∑ j : Fin (N + 1), ∑ i : Fin (N + 1), T i j * lemniProjB hfeas j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [transpose_mulVec_onesVec, Finset.sum_mul]
      _ = ∑ i : Fin (N + 1), (T.mulVec (lemniProjB hfeas)) i := Finset.sum_comm
      _ = 1 := by
        rw [hb_eq, Finset.sum_eq_single (Fin.last N)]
        · simp
        · intro i _ hi; exact stdBasis_apply_ne hi
        · intro h; exact (h (Finset.mem_univ _)).elim
  have hYlast : lemniProjY hfeas (Fin.last (N + 1)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by
      exfalso; simp only [Fin.val_last] at h; omega
  have hRlast : lemniProjR hfeas (Fin.last (N + 1)) = 1 := by
    rw [lemniProjR, hXlast, hYlast]; norm_num
  have hX_nn : ∀ k, 0 ≤ lemniProjX hfeas k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [mul_nonneg (hp_nn j) (hb_nn j), le_rfl]
  have hY_nn : ∀ k, 0 ≤ lemniProjY hfeas k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [mul_nonneg (hb_nn j) (hq_nn j), le_rfl]
  have hY_pos : ∀ i : Fin (N + 1), 0 < lemniProjY hfeas i.castSucc := fun i ↦ by
    rw [lemniProjY_castSucc_eq]
    have hqN : C⁻¹ (Fin.last N) (Fin.last N) = 1 :=
      hTC.isUnitLowerTriangular_C.inv.apply_diag (Fin.last N)
    exact lt_of_lt_of_le (by rw [hqN, mul_one]; exact hbN_pos)
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hb_nn j) (hq_nn j))
        (Finset.mem_Ici.mpr (Fin.le_last i)))
  have hsq_pos : ∀ k : Fin (N + 2), 0 < lemniProjX hfeas k ^ 2 + lemniProjY hfeas k ^ 2 :=
    fun k ↦ by
      by_cases hk : k = Fin.last (N + 1)
      · rw [hk, hXlast, hYlast]; norm_num
      · have hlt : k.1 < N + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2)
          fun hv ↦ hk (Fin.ext hv)
        rw [show k = (⟨k.1, hlt⟩ : Fin (N + 1)).castSucc by ext; rfl]
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hY_pos ⟨k.1, hlt⟩))
  have hfwd_le : ∀ i : Fin (N + 1), T i i * lemniProjB hfeas i ≤ lemniProjX hfeas i.succ :=
    fun i ↦ by
      rw [lemniProj_forward_cut hfeas i]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun j hj ↦
        mul_nonneg (neg_nonneg.mpr (hTC.strictUpper_nonpos ((Finset.mem_Iio.mp hk).trans
          (Finset.mem_Ioi.mp hj)))) (hb_nn j))
  have hrho_zero : ∀ {k : Fin (N + 2)}, lemniProjX hfeas k = 0 → 0 < lemniProjY hfeas k →
      lemniProjRho hfeas k = 1 := fun {k} hXk hYk ↦ by
    rw [lemniProjRho, lemniProjR, hXk, zero_pow two_ne_zero, zero_add, zero_add,
      Real.sqrt_sq hYk.le, div_self hYk.ne']
  have hchain : lemniProjRho hfeas ∈ lemniChainSet N := by
    rw [mem_lemniChainSet_iff]
    refine ⟨hrho_zero hX0 (hY_pos 0), by rw [lemniProjRho, hYlast, hXlast, hRlast]; norm_num,
      Fin.antitone_iff_succ_le.mpr fun i ↦ ?_⟩
    exact halfAngle_antitone (hX_nn _)
      (by linarith [lemniProjX_step hfeas i, mul_nonneg (hp_nn i) (hb_nn i)])
      (hY_nn _) (by linarith [lemniProjY_step hfeas i, mul_nonneg (hb_nn i) (hq_nn i)])
      (hsq_pos _) (hsq_pos _)
  refine ⟨hm_le, hm_nn, hRlast, fun k ↦ ⟨hX_nn k, hY_nn k, hsq_pos k⟩,
    fun i ↦ ⟨hY_pos i, hfwd_le i⟩, hchain, fun i ↦ ?_⟩
  have hstep_pos : 0 < lemniProjX hfeas i.succ →
      (lemniProjR hfeas i.castSucc - lemniProjR hfeas i.succ) ^ 2 /
          (2 * lemniProjX hfeas i.succ * lemniProjY hfeas i.castSucc) +
        lemniPsi (lemniProjRho hfeas i.castSucc) (lemniProjRho hfeas i.succ) ≤
      lemniProjObj T C * ((T i i * lemniProjB hfeas i) / lemniProjX hfeas i.succ) *
        (lemniProjB hfeas i / lemniProjY hfeas i.castSucc) := fun hXi ↦ by
    have hYi := hY_pos i
    have hid := halfAngle_step_identity (hX_nn i.castSucc) hXi hYi (hY_nn i.succ)
    simp only [lemniProjRho, lemniProjR]
    rw [← hid, lemniProjX_step hfeas i, lemniProjY_step hfeas i, div_le_iff₀ (by positivity)]
    set p_i := (Tᵀ.mulVec (onesVec (Fin (N + 1)))) i
    set q_i := C⁻¹ (Fin.last N) i
    set b_i := lemniProjB hfeas i
    set T_ii := T i i
    calc
      (p_i * b_i) ^ 2 + (b_i * q_i) ^ 2 = b_i ^ 2 * (p_i ^ 2 + q_i ^ 2) := by ring
      _ ≤ b_i ^ 2 * (2 * T_ii * lemniProjObj T C) :=
        mul_le_mul_of_nonneg_left (hpq_le_m i) (sq_nonneg _)
      _ = lemniProjObj T C * (T_ii * b_i / lemniProjX hfeas i.succ) *
            (b_i / lemniProjY hfeas i.castSucc) *
            (2 * lemniProjX hfeas i.succ * lemniProjY hfeas i.castSucc) := by
        field_simp [hXi.ne', hYi.ne']
  refine ⟨?_, hstep_pos⟩
  rcases eq_or_lt_of_le (hX_nn i.succ) with hXi0 | hXi_pos
  · have hXcs0 : lemniProjX hfeas i.castSucc = 0 :=
      le_antisymm (by linarith [lemniProjX_step hfeas i, mul_nonneg (hp_nn i) (hb_nn i)]) (hX_nn _)
    have hi_ne : i ≠ Fin.last N := fun h ↦ by
      subst h; linarith [show lemniProjX hfeas (Fin.last N).succ = 1 from hXlast]
    have hi_lt : i.1 + 1 < N + 1 := by
      have := Fin.lt_def.mp (lt_of_le_of_ne (Fin.le_last i) hi_ne); simp at this; omega
    have hsucc_eq : i.succ = (⟨i.1 + 1, hi_lt⟩ : Fin (N + 1)).castSucc := by ext; rfl
    rw [hrho_zero hXcs0 (hY_pos i), hrho_zero hXi0.symm (hsucc_eq ▸ hY_pos ⟨i.1 + 1, hi_lt⟩),
      lemniPsi_self]; exact hm_nn
  · have hYi := hY_pos i
    have hα_le : (T i i * lemniProjB hfeas i) / lemniProjX hfeas i.succ ≤ 1 :=
      (div_le_one hXi_pos).mpr (hfwd_le i)
    have hβ_le : lemniProjB hfeas i / lemniProjY hfeas i.castSucc ≤ 1 :=
      (div_le_one hYi).mpr (lemniProj_reverse_cut hfeas i)
    have hprod_le : lemniProjObj T C * ((T i i * lemniProjB hfeas i) / lemniProjX hfeas i.succ) *
        (lemniProjB hfeas i / lemniProjY hfeas i.castSucc) ≤ lemniProjObj T C := by
      calc
        _ ≤ lemniProjObj T C * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hα_le hm_nn) hβ_le
            (div_nonneg (hb_nn i) hYi.le) (by positivity)
        _ = lemniProjObj T C := by ring
    have hrad_nn : 0 ≤ (lemniProjR hfeas i.castSucc - lemniProjR hfeas i.succ) ^ 2 /
        (2 * lemniProjX hfeas i.succ * lemniProjY hfeas i.castSucc) := by positivity
    linarith [hstep_pos hXi_pos]

/-- Projection bound onto the Lemniscate problem: for any feasible tuple `(W, T, C, r)`, the
maximum diagonal ratio is at least `1 / lemniOmega N` (with `0 / 0 = 0` when `T i i = 0`). -/
theorem lemni_tc_projection {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (hfeas : IsLemniTCFeasible W T C r) :
    1 / lemniOmega N ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦
        (((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 + (C⁻¹ (Fin.last N) i) ^ 2) /
          (2 * T i i) := by
  obtain ⟨_, _, _, _, _, hchain, hstep⟩ := lemniProj_chain_and_step hfeas
  exact (inv_lemniOmega_le_lemniChainObj hchain).trans
    (lemniChainObj_le_iff.mpr fun i ↦ (hstep i).1)

/-- Every `TC`-feasible tuple `(W, T, C, r)` satisfies `lemniRate N ≤ r`. -/
theorem IsLemniTCFeasible.lemniRate_le {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {r : ℝ} (hfeas : IsLemniTCFeasible W T C r) : lemniRate N ≤ r := by
  have hsq := pow_le_pow_left₀ (one_div_pos.mpr (lemniOmega_pos N)).le
    ((lemni_tc_projection hfeas).trans (lemniProj_chain_and_step hfeas).1) 2
  rw [Real.sq_sqrt hfeas.pos.le, div_pow, one_pow] at hsq
  rwa [lemniRate_def]

/-- Equality case of Lemniscate projection: if `IsLemniTCFeasible W T C (lemniRate N)`, then
`T = lemniFactorTStar N`, `C = lemniFactorCStar N`, and every diagonal inequality holds with
equality. -/
theorem lemni_tc_projection_eq {N : ℕ} {W T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hfeas : IsLemniTCFeasible W T C (lemniRate N)) :
    T = lemniFactorTStar N ∧ C = lemniFactorCStar N ∧
    ∀ i : Fin (N + 1),
      ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 + (C⁻¹ (Fin.last N) i) ^ 2 =
        2 * Real.sqrt (lemniRate N) * T i i := by
  have hTC := hfeas.admissibleFactors
  obtain ⟨hb_eq, _, hb_nn⟩ := lemniProjB_spec hfeas
  obtain ⟨hm_le, _, hRlast, hXY, hYfwd, hchain, hstep⟩ := lemniProj_chain_and_step hfeas
  have hsqrt_rate : Real.sqrt (lemniRate N) = 1 / lemniOmega N := by
    rw [lemniRate_def, one_div, Real.sqrt_inv, Real.sqrt_sq (lemniOmega_pos N).le, one_div]
  have hm_pos : 0 < 1 / lemniOmega N := one_div_pos.mpr (lemniOmega_pos N)
  have hobj_le : lemniChainObj (lemniProjRho hfeas) ≤ lemniProjObj T C :=
    lemniChainObj_le_iff.mpr fun i ↦ (hstep i).1
  have hm_eq : lemniProjObj T C = 1 / lemniOmega N :=
    le_antisymm (hm_le.trans_eq hsqrt_rate)
      ((inv_lemniOmega_le_lemniChainObj hchain).trans hobj_le)
  have hρ_eq : lemniProjRho hfeas = lemniRho N :=
    (lemniChainObj_le_inv_lemniOmega_iff hchain).mp (hobj_le.trans_eq hm_eq)
  have hX_pos : ∀ i : Fin (N + 1), 0 < lemniProjX hfeas i.succ := fun i ↦ by
    obtain ⟨_, _, hx_eq, _⟩ := halfAngle_coords (hXY i.succ).1 (hXY i.succ).2.2
    have hR_pos : 0 < lemniProjR hfeas i.succ := Real.sqrt_pos.mpr (hXY i.succ).2.2
    have hρ_lt : lemniProjRho hfeas i.succ < 1 := hρ_eq ▸ lemniRho_succ_lt_one N i
    have hρ_nn : 0 ≤ lemniProjRho hfeas i.succ := (mem_Icc_of_mem_lemniChainSet hchain i.succ).1
    rw [hx_eq]; change 0 < lemniProjR hfeas i.succ * (1 - lemniProjRho hfeas i.succ ^ 2) / _
    exact div_pos (mul_pos hR_pos (by nlinarith)) (by positivity)
  have htight_step : ∀ i : Fin (N + 1),
      lemniProjR hfeas i.castSucc = lemniProjR hfeas i.succ ∧
      T i i * lemniProjB hfeas i = lemniProjX hfeas i.succ ∧
      lemniProjB hfeas i = lemniProjY hfeas i.castSucc := fun i ↦ by
    have hXi := hX_pos i
    have hYi := (hYfwd i).1
    have hineq := (hstep i).2 hXi
    rw [hρ_eq, lemniPsi_lemniRho, hm_eq] at hineq
    set α := (T i i * lemniProjB hfeas i) / lemniProjX hfeas i.succ
    set β := lemniProjB hfeas i / lemniProjY hfeas i.castSucc
    have hα_le : α ≤ 1 := (div_le_one hXi).mpr (hYfwd i).2
    have hβ_le : β ≤ 1 := (div_le_one hYi).mpr (lemniProj_reverse_cut hfeas i)
    have hα_nn : 0 ≤ α := div_nonneg (mul_nonneg (hTC.diag_nonneg i) (hb_nn i)) hXi.le
    have hβ_nn : 0 ≤ β := div_nonneg (hb_nn i) hYi.le
    have hrad_nn : 0 ≤ (lemniProjR hfeas i.castSucc - lemniProjR hfeas i.succ) ^ 2 /
        (2 * lemniProjX hfeas i.succ * lemniProjY hfeas i.castSucc) := by positivity
    have h1_le : 1 * (1 / lemniOmega N) ≤ (α * β) * (1 / lemniOmega N) := by linarith
    have hprod_ge : 1 ≤ α * β := le_of_mul_le_mul_right h1_le hm_pos
    have hα1 : α = 1 := by nlinarith
    have hβ1 : β = 1 := by nlinarith
    have hrad0 : (lemniProjR hfeas i.castSucc - lemniProjR hfeas i.succ) ^ 2 /
        (2 * lemniProjX hfeas i.succ * lemniProjY hfeas i.castSucc) = 0 := by
      rw [hα1, hβ1] at hineq; linarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hrad0).resolve_right
        (by positivity))),
      (div_eq_one_iff_eq hXi.ne').mp hα1, (div_eq_one_iff_eq hYi.ne').mp hβ1⟩
  have hR_one : ∀ k : Fin (N + 2), lemniProjR hfeas k = 1 := by
    suffices ∀ d : ℕ, (hd : d ≤ N + 1) → lemniProjR hfeas ⟨N + 1 - d, by omega⟩ = 1 from fun k ↦ by
      simpa [show (⟨N + 1 - (N + 1 - k.1), by omega⟩ : Fin (N + 2)) = k by ext; simp; omega] using
        this (N + 1 - k.1) (by omega)
    intro d hd; induction d with
    | zero =>
      rw [show (⟨N + 1 - 0, by omega⟩ : Fin (N + 2)) = Fin.last (N + 1) by ext; simp, hRlast]
    | succ d ih =>
      let idx : Fin (N + 1) := ⟨N - d, by omega⟩
      have hcs : idx.castSucc = ⟨N + 1 - (d + 1), by omega⟩ := by
        ext; simp only [Fin.val_castSucc, idx]; omega
      have hsu : idx.succ = ⟨N + 1 - d, by omega⟩ := by
        ext; simp only [Fin.val_succ, idx]; omega
      rw [← hcs, (htight_step idx).1, hsu, ih (Nat.le_of_succ_le hd)]
  have hX_val : ∀ k : Fin (N + 2),
      lemniProjX hfeas k = (1 - lemniRho N k ^ 2) / (1 + lemniRho N k ^ 2) := fun k ↦ by
    obtain ⟨_, _, hx_eq, _⟩ := halfAngle_coords (hXY k).1 (hXY k).2.2
    rw [hx_eq]; change lemniProjR hfeas k * (1 - lemniProjRho hfeas k ^ 2) /
      (1 + lemniProjRho hfeas k ^ 2) = _
    rw [hR_one k, hρ_eq, one_mul]
  have hY_val : ∀ k : Fin (N + 2),
      lemniProjY hfeas k = 2 * lemniRho N k / (1 + lemniRho N k ^ 2) := fun k ↦ by
    obtain ⟨_, _, _, hy_eq⟩ := halfAngle_coords (hXY k).1 (hXY k).2.2
    rw [hy_eq]; change lemniProjR hfeas k * (2 * lemniProjRho hfeas k) /
      (1 + lemniProjRho hfeas k ^ 2) = _
    rw [hR_one k, hρ_eq, one_mul]
  have hb_val : ∀ i : Fin (N + 1), lemniProjB hfeas i = 1 / lemniPhi N i := fun i ↦ by
    rw [(htight_step i).2.2, hY_val i.castSucc, lemniPhi_def, one_div_div]
  have hb_pos : ∀ i : Fin (N + 1), 0 < lemniProjB hfeas i := fun i ↦ by
    rw [hb_val i]; exact one_div_pos.mpr (lemniPhi_pos N i)
  have hdiag_tight : ∀ i : Fin (N + 1),
      ((Tᵀ.mulVec (onesVec (Fin (N + 1)))) i) ^ 2 + (C⁻¹ (Fin.last N) i) ^ 2 =
        2 * Real.sqrt (lemniRate N) * T i i := fun i ↦ by
    have hid := halfAngle_step_identity (hXY i.castSucc).1 (hX_pos i) (hYfwd i).1 (hXY i.succ).2.1
    change _ = (lemniProjR hfeas i.castSucc - lemniProjR hfeas i.succ) ^ 2 / _ +
      lemniPsi (lemniProjRho hfeas i.castSucc) (lemniProjRho hfeas i.succ) at hid
    rw [hR_one i.castSucc, hR_one i.succ, sub_self, zero_pow two_ne_zero, zero_div, zero_add,
      hρ_eq, lemniPsi_lemniRho, ← hsqrt_rate, lemniProjX_step hfeas i, lemniProjY_step hfeas i]
      at hid
    have hmul := (div_eq_iff (mul_pos (mul_pos two_pos (hX_pos i)) (hYfwd i).1).ne').mp hid
    rw [← (htight_step i).2.1, ← (htight_step i).2.2] at hmul
    set p_i := (Tᵀ.mulVec (onesVec (Fin (N + 1)))) i
    set q_i := C⁻¹ (Fin.last N) i
    set T_ii := T i i
    nlinarith [sq_pos_of_pos (hb_pos i)]
  have hT_above : ∀ k j : Fin (N + 1), k.1 + 1 < j.1 → T k j = 0 := fun k j hkj ↦ by
    let idx : Fin (N + 1) := ⟨k.1 + 1, lt_trans hkj j.2⟩
    have hcut := lemniProj_forward_cut hfeas idx
    rw [← (htight_step idx).2.1] at hcut
    have hsum0 : ∑ a ∈ Finset.Iio idx, ∑ c ∈ Finset.Ioi idx, (-T a c) * lemniProjB hfeas c = 0 :=
      by linarith
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦ Finset.sum_nonneg fun c hc ↦
      mul_nonneg (neg_nonneg.mpr (hTC.strictUpper_nonpos ((Finset.mem_Iio.mp ha).trans
        (Finset.mem_Ioi.mp hc)))) (hb_nn c)).mp hsum0 k
      (by rw [Finset.mem_Iio, Fin.lt_def]; simp [idx])
    have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun c hc ↦
      mul_nonneg (neg_nonneg.mpr (hTC.strictUpper_nonpos (by
        have := Finset.mem_Ioi.mp hc; rw [Fin.lt_def] at this ⊢; simp [idx] at this; omega)))
        (hb_nn c)).mp ha0 j (by rw [Finset.mem_Ioi, Fin.lt_def]; exact hkj)
    exact neg_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_right (hb_pos j).ne')
  have hT_row : ∀ {i : Fin (N + 1)} (hi : i < Fin.last N) (v : Fin (N + 1) → ℝ),
      (T.mulVec v) i = T i i * v i +
        T i ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩ *
          v ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩ := fun {i} hi v ↦ by
    let i1 : Fin (N + 1) := ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩
    have hii1 : i ≠ i1 := by simp [Fin.ext_iff, i1]
    rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hii1.symm, Finset.mem_univ i1⟩)]
    have h0 : ∑ k ∈ (Finset.univ.erase i).erase i1, T i k * v k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hki1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 with hlt | hgt
        · rw [hTC.isUpperTriangular hlt, zero_mul]
        · rw [hT_above i k (by
              have h1 := Fin.lt_def.mp hgt
              have h2 : k.1 ≠ i.1 + 1 := Fin.val_ne_of_ne hki1
              omega), zero_mul]
    rw [h0, add_zero]
  have hT_diag : ∀ i : Fin (N + 1), T i i = lemniFactorTStar N i i := fun i ↦ by
    have hTi := (htight_step i).2.1
    rw [hb_val i, hX_val i.succ] at hTi
    set T_ii := T i i
    have hφ_ne : lemniPhi N i ≠ 0 := (lemniPhi_pos N i).ne'
    simp only [lemniFactorTStar, of_apply, ↓reduceIte]
    by_cases hi : i < Fin.last N
    · simp only [hi, ↓reduceDIte]
      let i1 : Fin (N + 1) := ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩
      have hρ_ne : lemniRho N i.succ ≠ 0 := (lemniRho_succ_pos_of_lt_last hi).ne'
      rw [show lemniPhi N i1 = (1 + lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ) by
        rw [lemniPhi_def, show i1.castSucc = i.succ by ext; rfl]]
      field_simp at hTi ⊢; linarith
    · simp only [hi, ↓reduceDIte]
      have hi_eq : i = Fin.last N := le_antisymm (Fin.le_last i) (not_lt.mp hi)
      subst hi_eq
      change T_ii * (1 / lemniPhi N (Fin.last N)) =
        (1 - lemniRho N (Fin.last (N + 1)) ^ 2) / (1 + lemniRho N (Fin.last (N + 1)) ^ 2) at hTi
      rw [lemniRho_last] at hTi; field_simp at hTi; linarith
  have hT_eq : T = lemniFactorTStar N := by
    ext i j
    rcases lt_trichotomy j i with hji | rfl | hij
    · rw [hTC.isUpperTriangular hji, lemniFactorTStar_isUpperTriangular N hji]
    · exact hT_diag j
    · by_cases h1 : i.1 + 1 = j.1
      · have hi_lt : i < Fin.last N := by rw [Fin.lt_def]; simp; have := j.2; omega
        have hj_eq : (⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi_lt)⟩ : Fin (N + 1)) = j :=
          Fin.ext h1
        set t_ij := T i j
        have hbj : lemniProjB hfeas j =
            2 * lemniRho N i.succ / (1 + lemniRho N i.succ ^ 2) := by
          rw [hb_val j, lemniPhi_def, show j.castSucc = i.succ from Fin.ext h1.symm, one_div_div]
        have hrow : (1 - lemniRho N i.succ ^ 2) / (1 + lemniRho N i.succ ^ 2) +
            t_ij * (2 * lemniRho N i.succ / (1 + lemniRho N i.succ ^ 2)) = 0 := by
          have hr := congrFun hb_eq i
          rw [hT_row hi_lt, hj_eq, stdBasis_apply_ne (ne_of_lt hi_lt), (htight_step i).2.1,
            hX_val i.succ, hbj] at hr
          exact hr
        have hρ_pos := lemniRho_succ_pos_of_lt_last hi_lt
        simp only [lemniFactorTStar, of_apply, hij.ne, ↓reduceIte, h1]
        change t_ij = -(1 - lemniRho N i.succ ^ 2) / (2 * lemniRho N i.succ)
        field_simp [hρ_pos.ne'] at hrow ⊢; linarith
      · rw [hT_above i j (by have := Fin.lt_def.mp hij; omega)]
        simp [lemniFactorTStar, hij.ne, h1]
  have hC_eq : C = lemniFactorCStar N := by
    have hC := hTC.isUnitLowerTriangular_C
    set y := C.mulVec (onesVec (Fin (N + 1)))
    have hTy_nn : ∀ i, 0 ≤ (T.mulVec y) i := fun i ↦ by
      simpa only [y, mulVec_mulVec] using hTC.rowSum_nonneg i
    have hyb_anti : Antitone (fun i ↦ y i / lemniProjB hfeas i) := by
      refine Fin.antitone_iff_succ_le.mpr fun k ↦ ?_
      have hk_lt : k.castSucc < Fin.last N := by rw [Fin.lt_def]; simp
      have hk1_eq : (⟨k.castSucc.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hk_lt)⟩ : Fin (N + 1)) =
          k.succ := by ext; rfl
      set t_kk := T k.castSucc k.castSucc
      set t_k1 := T k.castSucc k.succ
      have hTk_pos : 0 < t_kk := by
        dsimp [t_kk]; rw [hT_eq]; exact lemniFactorTStar_diag_pos N k.castSucc
      have hrow_b : t_kk * lemniProjB hfeas k.castSucc + t_k1 * lemniProjB hfeas k.succ = 0 := by
        have hr := congrFun hb_eq k.castSucc
        rwa [hT_row hk_lt, hk1_eq, stdBasis_apply_ne (ne_of_lt hk_lt)] at hr
      have hrow_y : 0 ≤ t_kk * y k.castSucc + t_k1 * y k.succ := by
        have hr := hTy_nn k.castSucc; rwa [hT_row hk_lt, hk1_eq] at hr
      rw [div_le_div_iff₀ (hb_pos k.succ) (hb_pos k.castSucc)]
      have hid : lemniProjB hfeas k.succ * (t_kk * y k.castSucc + t_k1 * y k.succ) -
          y k.succ * (t_kk * lemniProjB hfeas k.castSucc + t_k1 * lemniProjB hfeas k.succ) =
          t_kk * (y k.castSucc * lemniProjB hfeas k.succ -
            y k.succ * lemniProjB hfeas k.castSucc) := by ring
      have hmul_nn : 0 ≤ t_kk * (y k.castSucc * lemniProjB hfeas k.succ -
          y k.succ * lemniProjB hfeas k.castSucc) := by
        rw [← hid, hrow_b, mul_zero, sub_zero]
        exact mul_nonneg (hb_pos k.succ).le hrow_y
      linarith [nonneg_of_mul_nonneg_right hmul_nn hTk_pos]
    have hy0 : y 0 = 1 := by
      dsimp [y]; rw [mulVec_onesVec, Finset.sum_eq_single 0]
      · exact hC.apply_diag 0
      · intro j _ hj0; exact hC.apply_of_lt (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0))
      · intro h; exact (h (Finset.mem_univ 0)).elim
    have hb0 : lemniProjB hfeas 0 = 1 := by rw [hb_val 0, lemniPhi_zero, div_one]
    have hy_le_b : ∀ i, y i ≤ lemniProjB hfeas i := fun i ↦ by
      have h : y i / lemniProjB hfeas i ≤ y 0 / lemniProjB hfeas 0 := hyb_anti (Fin.zero_le i)
      rw [hy0, hb0, div_one] at h; exact (div_le_one (hb_pos i)).mp h
    have hCt_q := mulVec_transpose_inv_row_last hC
    have hq_val : ∀ j : Fin (N + 1), C⁻¹ (Fin.last N) j = if h : j < Fin.last N then
        (lemniPhi N ⟨j.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp h)⟩ - lemniPhi N j) /
          lemniPhi N ⟨j.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp h)⟩ else 1 := fun j ↦ by
      by_cases hj : j < Fin.last N
      · simp only [hj, ↓reduceDIte]
        let j1 : Fin (N + 1) := ⟨j.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hj)⟩
        have hYdiff := lemniProjY_step hfeas j
        rw [← (htight_step j).2.2, ← (show j1.castSucc = j.succ by ext; rfl),
          ← (htight_step j1).2.2, hb_val j, hb_val j1] at hYdiff
        set q_j := C⁻¹ (Fin.last N) j
        have hφj := (lemniPhi_pos N j).ne'
        have hφj1 := (lemniPhi_pos N j1).ne'
        change q_j = (lemniPhi N j1 - lemniPhi N j) / lemniPhi N j1
        field_simp at hYdiff ⊢; linarith
      · simp only [hj, ↓reduceDIte]
        rw [le_antisymm (Fin.le_last j) (not_lt.mp hj)]; exact hC.inv.apply_diag (Fin.last N)
    have hq_pos : ∀ j : Fin (N + 1), 0 < C⁻¹ (Fin.last N) j := fun j ↦ by
      rw [hq_val j]
      by_cases hj : j < Fin.last N
      · simp only [hj, ↓reduceDIte]
        exact div_pos (sub_pos.mpr (lemniPhi_strictMono N (by rw [Fin.lt_def]; simp)))
          (lemniPhi_pos N _)
      · simp [hj]
    have hy_eq_b : y = lemniProjB hfeas := by
      have hqy : ∑ k : Fin (N + 1), C⁻¹ (Fin.last N) k * y k = 1 := by
        simp only [y, mulVec_onesVec, Finset.mul_sum]; rw [Finset.sum_comm]
        have h1 : ∀ j, ∑ k, C⁻¹ (Fin.last N) k * C k j = stdBasis (Fin.last N) j := fun j ↦ by
          simpa only [mulVec, dotProduct, transpose_apply, mul_comm] using congrFun hCt_q j
        simp_rw [h1]; rw [Finset.sum_eq_single (Fin.last N)]
        · simp
        · intro j _ hj; exact stdBasis_apply_ne hj
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hqb : ∑ k : Fin (N + 1), C⁻¹ (Fin.last N) k * lemniProjB hfeas k = 1 := by
        calc
          _ = lemniProjY hfeas (0 : Fin (N + 1)).castSucc := by
            rw [lemniProjY_castSucc_eq, show Finset.Ici (0 : Fin (N + 1)) = Finset.univ by
              ext k; simp]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = 1 := ((htight_step 0).2.2).symm.trans hb0
      have hdiff0 : ∑ j : Fin (N + 1), C⁻¹ (Fin.last N) j * (lemniProjB hfeas j - y j) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, hqb, hqy, sub_self]
      ext j
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hq_pos k).le (sub_nonneg.mpr (hy_le_b k))).mp hdiff0 j (Finset.mem_univ j)
      linarith [(mul_eq_zero.mp hj0).resolve_left (hq_pos j).ne']
    let γ : Fin (N + 1) → Fin (N + 1) → ℝ := fun i j ↦ -C i j * lemniPhi N i
    have hC_from_γ : ∀ i j, C i j = -γ i j * lemniProjB hfeas i := fun i j ↦ by
      dsimp [γ]; rw [hb_val i]; set c_ij := C i j; field_simp [(lemniPhi_pos N i).ne']
    have hγ_row : ∀ i : Fin (N + 1), ∑ k ∈ Finset.Iio i, γ i k = lemniPhi N i - 1 := fun i ↦ by
      have hrow := congrFun hy_eq_b i; dsimp [y] at hrow
      rw [mulVec_onesVec, ← Finset.sum_subset (Finset.subset_univ (Finset.Iic i))
        (fun k _ hki ↦ hC.apply_of_lt (not_le.mp (mt Finset.mem_Iic.mpr hki))),
        show Finset.Iic i = insert i (Finset.Iio i) by ext k; simp [le_iff_eq_or_lt],
        Finset.sum_insert Finset.notMem_Iio_self, hC.apply_diag i, hb_val i] at hrow
      rw [show ∑ k ∈ Finset.Iio i, γ i k = -(∑ k ∈ Finset.Iio i, C i k) * lemniPhi N i by
        simp [γ, Finset.sum_mul, Finset.sum_neg_distrib]]
      set s := ∑ k ∈ Finset.Iio i, C i k
      field_simp [(lemniPhi_pos N i).ne'] at hrow ⊢; linarith
    have hγ_step : ∀ {i j : Fin (N + 1)} (hji : j < i) (hi : i < Fin.last N),
        γ ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩ j ≤ γ i j := fun {i j} hji hi ↦ by
      let i1 : Fin (N + 1) := ⟨i.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hi)⟩
      have hTC_ij : (T * C) i j = T i i * C i j + T i i1 * C i1 j := by
        simpa only [Matrix.mul_apply, mulVec, dotProduct] using hT_row hi (fun k ↦ C k j)
      set t_ii := T i i
      set t_i1 := T i i1
      have hpos_t : 0 < t_ii := by dsimp [t_ii]; rw [hT_eq]; exact lemniFactorTStar_diag_pos N i
      have hrow_b : t_ii * lemniProjB hfeas i + t_i1 * lemniProjB hfeas i1 = 0 := by
        have h := congrFun hb_eq i; rwa [hT_row hi, stdBasis_apply_ne (ne_of_lt hi)] at h
      have hoff' : t_ii * (-γ i j * lemniProjB hfeas i) +
          t_i1 * (-γ i1 j * lemniProjB hfeas i1) ≤ 0 := by
        have h := hasNonposOffDiag_iff.mp hTC.hasNonposOffDiag i j hji.ne'
        rwa [hTC_ij, hC_from_γ i j, hC_from_γ i1 j] at h
      have hid : (t_ii * (-γ i j * lemniProjB hfeas i) +
            t_i1 * (-γ i1 j * lemniProjB hfeas i1)) +
          (t_ii * lemniProjB hfeas i + t_i1 * lemniProjB hfeas i1) * γ i1 j =
          (t_ii * lemniProjB hfeas i) * (γ i1 j - γ i j) := by ring
      have hmul_np : (t_ii * lemniProjB hfeas i) * (γ i1 j - γ i j) ≤ 0 := by
        rw [← hid, hrow_b, zero_mul, add_zero]; exact hoff'
      linarith [nonpos_of_mul_nonpos_right hmul_np (mul_pos hpos_t (hb_pos i))]
    have hγ_le_first : ∀ {j i : Fin (N + 1)} (hji : j < i),
        γ i j ≤ γ ⟨j.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.2⟩ j := fun {j i} hji ↦ by
      suffices ∀ d : ℕ, (hd : j.1 + 1 + d < N + 1) →
          γ ⟨j.1 + 1 + d, hd⟩ j ≤ γ ⟨j.1 + 1, by omega⟩ j by
        simpa [show j.1 + 1 + (i.1 - (j.1 + 1)) = i.1 by have := Fin.lt_def.mp hji; omega] using
          this (i.1 - (j.1 + 1)) (by have := Fin.lt_def.mp hji; have := i.2; omega)
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        let cur : Fin (N + 1) := ⟨j.1 + 1 + d, Nat.lt_of_succ_lt hd⟩
        have hjc : j < cur := by rw [Fin.lt_def]; simp only [cur]; omega
        have hcn : cur < Fin.last N := by
          rw [Fin.lt_def]; simp only [Fin.val_last, cur]; omega
        exact (hγ_step hjc hcn).trans (ih _)
    have hγ_val : ∀ (m : ℕ) (j : Fin (N + 1)), j.1 = m → ∀ i : Fin (N + 1), (hji : j < i) →
        γ i j = lemniPhi N ⟨j.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hji) i.2⟩ -
          lemniPhi N j := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro j hjm i hji
        have hj_lt : j < Fin.last N := lt_of_lt_of_le hji (Fin.le_last i)
        let j1 : Fin (N + 1) := ⟨j.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hj_lt)⟩
        have hrow_j1 := hγ_row j1
        rw [show Finset.Iio j1 = insert j (Finset.Iio j) by
          ext k; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, j1]; omega,
          Finset.sum_insert Finset.notMem_Iio_self] at hrow_j1
        have hprev_sum : ∑ k ∈ Finset.Iio j, γ j1 k = lemniPhi N j - 1 := by
          calc
            ∑ k ∈ Finset.Iio j, γ j1 k = ∑ k ∈ Finset.Iio j,
                if hk : k < Fin.last N then
                  lemniPhi N ⟨k.1 + 1, Nat.succ_lt_succ (Fin.lt_def.mp hk)⟩ - lemniPhi N k
                else 0 := Finset.sum_congr rfl fun k hk ↦ by
              have hkj : k < j := Finset.mem_Iio.mp hk
              have hkN : k < Fin.last N := hkj.trans hj_lt
              simp only [hkN, ↓reduceDIte]
              exact ih k.1 (hjm ▸ Fin.lt_def.mp hkj) k rfl j1
                (hkj.trans (by rw [Fin.lt_def]; simp [j1]))
            _ = lemniPhi N j - 1 := by rw [sum_Iio_diff (lemniPhi N) j, lemniPhi_zero]
        have hγ_j1 : γ j1 j = lemniPhi N j1 - lemniPhi N j := by linarith
        have hcol_j := congrFun hCt_q j
        rw [mulVec, dotProduct, stdBasis_apply_ne (ne_of_lt hj_lt),
          ← Finset.sum_subset (Finset.subset_univ (Finset.Ici j)) (fun k _ hkj ↦ by
            rw [transpose_apply, hC.apply_of_lt (not_le.mp (mt Finset.mem_Ici.mpr hkj)), zero_mul]),
          show Finset.Ici j = insert j (Finset.Ici j1) by
            ext k; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_iff_val_le_val,
              Fin.ext_iff, j1]; omega,
          Finset.sum_insert (by simp [Fin.le_iff_val_le_val, j1]),
          transpose_apply, hC.apply_diag j, one_mul] at hcol_j
        have htail : ∑ k ∈ Finset.Ici j1, Cᵀ j k * C⁻¹ (Fin.last N) k =
            -∑ k ∈ Finset.Ici j1, γ k j * (lemniProjB hfeas k * C⁻¹ (Fin.last N) k) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [transpose_apply, hC_from_γ k j]; ring
        have hsum_bq : ∑ k ∈ Finset.Ici j1, lemniProjB hfeas k * C⁻¹ (Fin.last N) k =
            lemniProjB hfeas j1 :=
          (lemniProjY_castSucc_eq hfeas j1).symm.trans ((htight_step j1).2.2).symm
        have hqj_eq : C⁻¹ (Fin.last N) j = (lemniPhi N j1 - lemniPhi N j) * lemniProjB hfeas j1 :=
          by rw [hq_val j, hb_val j1]; simp only [hj_lt, ↓reduceDIte]; dsimp only [j1]; ring
        have hdiff_sum : ∑ k ∈ Finset.Ici j1,
            (γ j1 j - γ k j) * (lemniProjB hfeas k * C⁻¹ (Fin.last N) k) = 0 := by
          simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_bq, hγ_j1]; linarith
        have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
          mul_nonneg (sub_nonneg.mpr (hγ_le_first (by
            have h1 := Fin.le_iff_val_le_val.mp (Finset.mem_Ici.mp hk)
            rw [Fin.lt_def]; dsimp [j1] at h1; omega)))
            (mul_nonneg (hb_pos k).le (hq_pos k).le)).mp hdiff_sum i
          (by rw [Finset.mem_Ici, Fin.le_iff_val_le_val]; exact Nat.succ_le_of_lt hji)
        linarith [(mul_eq_zero.mp hk0).resolve_right (mul_pos (hb_pos i) (hq_pos i)).ne']
    ext i j
    rcases lt_trichotomy j i with hji | rfl | hij
    · rw [hC_from_γ i j, hγ_val j.1 j rfl i hji, hb_val i, lemniFactorCStar_def]
      simp only [of_apply, hji, ↓reduceDIte]; ring
    · rw [hC.apply_diag j, (lemniFactorCStar_isUnitLowerTriangular N).apply_diag j]
    · rw [hC.apply_of_lt hij, (lemniFactorCStar_isUnitLowerTriangular N).apply_of_lt hij]
  exact ⟨hT_eq, hC_eq, hdiag_tight⟩

end Projection

end Papers.arxiv_2609_07671
