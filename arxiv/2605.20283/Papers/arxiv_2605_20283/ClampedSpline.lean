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

public import Papers.arxiv_2605_20283.ClampedSystem
public import Papers.arxiv_2605_20283.PanelGluing

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Clamped $L_\xi^2$-Spline Reconstruction, Uniqueness, Benchmarks, and Index Discrepancy

Linear-system equivalence, global spline reconstruction, uniqueness, exact kernel recovery,
benchmark instantiation, and off-diagonal index-discrepancy witness for clamped $L_\xi^2$-splines
from Sections 3--4 of Kounchev--Render--Simeonov--Tsachev (arXiv:2605.20283):

1. **Linear-system equivalence (`clamped_slope_match_iff`, `IsClampedLSpline.clampedR_mulVec_eq`)**:
   equivalence between `clampedR xi t *ᵥ γ̃ = clampedQ xi t *ᵥ y + clampedRHS d1 d2` and interior
   panel slope matching plus clamped boundary slopes `d1` and `d2`.
2. **Reconstruction and uniqueness (`clampedGamma`, `clampedSpline`,
   `existsUnique_clampedInterpolatingLSpline`)**: explicit solution
   $\widetilde{\gamma} = \widetilde{R}^{-1}(\widetilde{Q}\mathbf{g} + \mathbf{d})$, piecewise
   hyperbolic spline assembly, uniqueness of $\widetilde{\gamma}$, and uniqueness of the clamped
   interpolating $L_\xi^2$-spline on $[t_1, t_n]$.
3. **Exact kernel recovery, seven-knot benchmark, and off-diagonal index witness**: exact
   reproduction of $s \mapsto \cosh(\xi s) + s\sinh(\xi s)$, the $\xi = 5$ seven-knot $\sin(25 t)$
   interpolation problem from Section 4, and the three-knot witness `clampedQLiteral_counterexample`
   showing that the literal swapped off-diagonal subscripts $(j - 1, j)$ and $(j + 1, j)$ in
   Section 3 fail the clamped spline system.

## Main declarations

* `clamped_interior_slope_match_iff`, `clamped_slope_match_iff`,
  `IsClampedLSpline.clampedR_mulVec_eq`
* `clampedGamma`, `existsUnique_clampedGamma`, `clampedSpline`, `isClampedLSpline_clampedSpline`,
  `isInterpolatingLSpline_clampedSpline`, `IsClampedLSpline.eqOn_clampedSpline`,
  `existsUnique_clampedInterpolatingLSpline`
* `kernelExample`, `clampedSpline_eqOn_kernelExample`, `sevenKnotGrid`,
  `clampedR_sevenKnotGrid_isUnit`, `existsUnique_clampedSpline_sinBenchmark`,
  `clampedQLiteral`, `clampedQLiteral_counterexample`

## Source correspondence

* `CLAMPLED__SPLINES__v_17__OK___ARXIV__CORRECT.tex`, Section 3
  (`psi_j`, `psi_j_2`, `equ_for_gamma`, `equ_clamp_ini`, `equ_clamp_fin`, lines 259--395 and
  453--460) and Section 4 (lines 465--485).
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2605_20283

/-! ### 1. Clamped System Equivalence, Spline Reconstruction, and Uniqueness -/

section SystemAndReconstruction

private lemma mulVec_zero_row_pair {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (v : Fin (m + 2) → ℝ) (hzero : ∀ j : Fin (m + 2), j.val ≠ 0 → j.val ≠ 1 → A 0 j = 0) :
    (A *ᵥ v) 0 = A 0 0 * v 0 + A 0 (0 : Fin (m + 1)).succ * v (0 : Fin (m + 1)).succ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ {0, (0 : Fin (m + 1)).succ})]
  · exact Finset.sum_pair (Fin.succ_ne_zero 0).symm
  · intro j _ hj
    have hv0 : j.val ≠ 0 := fun hv ↦ hj (Finset.mem_insert.mpr (Or.inl (Fin.ext hv)))
    have hv1 : j.val ≠ 1 :=
      fun hv ↦ hj (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext hv)))
    rw [hzero j hv0 hv1, zero_mul]

private lemma mulVec_last_row_pair {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (v : Fin (m + 2) → ℝ)
    (hzero : ∀ j : Fin (m + 2), j.val ≠ m → j.val ≠ m + 1 → A (Fin.last (m + 1)) j = 0) :
    (A *ᵥ v) (Fin.last (m + 1)) =
      A (Fin.last (m + 1)) (Fin.last m).castSucc * v (Fin.last m).castSucc +
        A (Fin.last (m + 1)) (Fin.last (m + 1)) * v (Fin.last (m + 1)) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ {(Fin.last m).castSucc, Fin.last (m + 1)})]
  · exact Finset.sum_pair (by simp [Fin.ext_iff])
  · intro j _ hj
    have hvm : j.val ≠ m := fun hv ↦ hj (Finset.mem_insert.mpr (Or.inl (Fin.ext hv)))
    have hvm1 : j.val ≠ m + 1 := fun hv ↦ hj (Finset.mem_insert_of_mem
      (Finset.mem_singleton.mpr (Fin.ext (by simpa using hv))))
    rw [hzero j hvm hvm1, zero_mul]

private lemma mulVec_interior_row_triple {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (v : Fin (m + 2) → ℝ) (r : Fin m)
    (hzero : ∀ j : Fin (m + 2), j.val ≠ r.val → j.val ≠ r.val + 1 → j.val ≠ r.val + 2 →
      A r.castSucc.succ j = 0) :
    (A *ᵥ v) r.castSucc.succ =
      A r.castSucc.succ r.castSucc.castSucc * v r.castSucc.castSucc +
        A r.castSucc.succ r.castSucc.succ * v r.castSucc.succ +
        A r.castSucc.succ r.succ.succ * v r.succ.succ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset
    (Finset.subset_univ {r.castSucc.castSucc, r.castSucc.succ, r.succ.succ})]
  · rw [Finset.sum_insert (fun h ↦ by
        rcases Finset.mem_insert.mp h with h1 | h2
        · have := congrArg Fin.val h1; simp at this
        · have := congrArg Fin.val (Finset.mem_singleton.mp h2); simp at this; omega),
      Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; simp at this)]; ring
  · intro j _ hj
    have hv1 : j.val ≠ r.val :=
      fun hv ↦ hj (Finset.mem_insert.mpr (Or.inl (Fin.ext (by simpa using hv))))
    have hv2 : j.val ≠ r.val + 1 := fun hv ↦ hj (Finset.mem_insert_of_mem
      (Finset.mem_insert.mpr (Or.inl (Fin.ext (by simpa using hv)))))
    have hv3 : j.val ≠ r.val + 2 := fun hv ↦ hj (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by simpa using hv)))))
    rw [hzero j hv1 hv2 hv3, zero_mul]

private lemma clampedR_mulVec_zero {m : ℕ} (xi : ℝ) (t gamma : Fin (m + 2) → ℝ) :
    (clampedR xi t *ᵥ gamma) 0 =
      gamma 0 * deriv (basisA1 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0) +
        gamma (0 : Fin (m + 1)).succ *
          deriv (basisB1 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0) := by
  rw [mulVec_zero_row_pair _ _ fun j h0 h1 ↦ by
    rw [clampedR_row_zero]; split_ifs <;> simp only [Fin.ext_iff, Fin.val_zero, Fin.val_succ] at *
    all_goals omega]
  simp only [clampedR_row_zero, Fin.ext_iff, Fin.val_zero, Fin.val_succ]
  split_ifs <;> first | contradiction | omega | ring

private lemma clampedQ_mulVec_zero {m : ℕ} (xi : ℝ) (t y : Fin (m + 2) → ℝ) :
    (clampedQ xi t *ᵥ y) 0 =
      -y 0 * deriv (basisA2 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0) -
        y (0 : Fin (m + 1)).succ *
          deriv (basisB2 xi (t 0) (t (0 : Fin (m + 1)).succ)) (t 0) := by
  rw [mulVec_zero_row_pair _ _ fun j h0 h1 ↦ by
    rw [clampedQ_row_zero]; split_ifs <;> simp only [Fin.ext_iff, Fin.val_zero, Fin.val_succ] at *
    all_goals omega]
  simp only [clampedQ_row_zero, Fin.ext_iff, Fin.val_zero, Fin.val_succ]
  split_ifs <;> first | contradiction | omega | ring

private lemma clampedR_mulVec_last {m : ℕ} (xi : ℝ) (t gamma : Fin (m + 2) → ℝ) :
    (clampedR xi t *ᵥ gamma) (Fin.last (m + 1)) =
      gamma (Fin.last m).castSucc *
          deriv (basisA1 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1))))
            (t (Fin.last (m + 1))) +
        gamma (Fin.last (m + 1)) *
          deriv (basisB1 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1))))
            (t (Fin.last (m + 1))) := by
  rw [mulVec_last_row_pair _ _ fun j hm hm1 ↦ by
    rw [clampedR_row_last]
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc] at * <;> omega]
  simp only [clampedR_row_last, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
  split_ifs <;> first | contradiction | omega | ring

private lemma clampedQ_mulVec_last {m : ℕ} (xi : ℝ) (t y : Fin (m + 2) → ℝ) :
    (clampedQ xi t *ᵥ y) (Fin.last (m + 1)) =
      -y (Fin.last m).castSucc *
          deriv (basisA2 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1))))
            (t (Fin.last (m + 1))) -
        y (Fin.last (m + 1)) *
          deriv (basisB2 xi (t (Fin.last m).castSucc) (t (Fin.last (m + 1))))
            (t (Fin.last (m + 1))) := by
  rw [mulVec_last_row_pair _ _ fun j hm hm1 ↦ by
    rw [clampedQ_row_last]
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc] at * <;> omega]
  simp only [clampedQ_row_last, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
  split_ifs <;> first | contradiction | omega | ring

private lemma clampedR_mulVec_interior {m : ℕ} (xi : ℝ) (t gamma : Fin (m + 2) → ℝ) (r : Fin m) :
    (clampedR xi t *ᵥ gamma) r.castSucc.succ =
      gamma r.castSucc.castSucc *
          deriv (basisA1 xi (t r.castSucc.castSucc) (t r.castSucc.succ)) (t r.succ.castSucc) +
        gamma r.castSucc.succ *
          (deriv (basisB1 xi (t r.castSucc.castSucc) (t r.castSucc.succ)) (t r.succ.castSucc) -
            deriv (basisA1 xi (t r.succ.castSucc) (t r.succ.succ)) (t r.succ.castSucc)) -
        gamma r.succ.succ *
          deriv (basisB1 xi (t r.succ.castSucc) (t r.succ.succ)) (t r.succ.castSucc) := by
  rw [mulVec_interior_row_triple _ _ r fun j h1 h2 h3 ↦ by
    rw [clampedR_row_interior]; split_ifs <;>
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at * <;> omega]
  simp only [clampedR_row_interior, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | contradiction | omega | ring

private lemma clampedQ_mulVec_interior {m : ℕ} (xi : ℝ) (t y : Fin (m + 2) → ℝ) (r : Fin m) :
    (clampedQ xi t *ᵥ y) r.castSucc.succ =
      -y r.castSucc.castSucc *
          deriv (basisA2 xi (t r.castSucc.castSucc) (t r.castSucc.succ)) (t r.succ.castSucc) +
        y r.castSucc.succ *
          (deriv (basisA2 xi (t r.succ.castSucc) (t r.succ.succ)) (t r.succ.castSucc) -
             deriv (basisB2 xi (t r.castSucc.castSucc) (t r.castSucc.succ)) (t r.succ.castSucc)) +
        y r.succ.succ *
          deriv (basisB2 xi (t r.succ.castSucc) (t r.succ.succ)) (t r.succ.castSucc) := by
  rw [mulVec_interior_row_triple _ _ r fun j h1 h2 h3 ↦ by
    rw [clampedQ_row_interior]; split_ifs <;>
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at * <;> omega]
  simp only [clampedQ_row_interior, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | contradiction | omega | ring

/-- An interior row `r.castSucc.succ` of `clampedR xi t *ᵥ gamma = clampedQ xi t *ᵥ y +
clampedRHS d1 d2` holds if and only if the adjacent local panel splines have matching first
derivative at knot `t r.succ.castSucc`. -/
theorem clamped_interior_slope_match_iff {m : ℕ} (xi : ℝ) (t y gamma : Fin (m + 2) → ℝ)
    (d1 d2 : ℝ) (r : Fin m) :
    (clampedR xi t *ᵥ gamma) r.castSucc.succ =
        (clampedQ xi t *ᵥ y + clampedRHS (m := m) d1 d2) r.castSucc.succ ↔
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ)
          (gamma r.castSucc.castSucc) (gamma r.castSucc.succ)
          (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
        deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ)
          (gamma r.succ.castSucc) (gamma r.succ.succ)
          (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc) := by
  rw [Pi.add_apply, clampedRHS_interior, add_zero, clampedR_mulVec_interior,
    clampedQ_mulVec_interior, deriv_panelSpline_apply, deriv_panelSpline_apply, Fin.succ_castSucc]
  constructor <;> intro h <;> linarith

private lemma clamped_left_slope_iff {m : ℕ} (xi : ℝ) (t y gamma : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    (clampedR xi t *ᵥ gamma) 0 = (clampedQ xi t *ᵥ y + clampedRHS (m := m) d1 d2) 0 ↔
      deriv (panelSpline xi (t 0) (t (0 : Fin (m + 1)).succ)
        (gamma 0) (gamma (0 : Fin (m + 1)).succ) (y 0) (y (0 : Fin (m + 1)).succ)) (t 0) = d1 := by
  rw [Pi.add_apply, clampedRHS_zero, clampedR_mulVec_zero, clampedQ_mulVec_zero,
    deriv_panelSpline_apply]
  constructor <;> intro h <;> linarith

private lemma clamped_right_slope_iff {m : ℕ} (xi : ℝ) (t y gamma : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    (clampedR xi t *ᵥ gamma) (Fin.last (m + 1)) =
        (clampedQ xi t *ᵥ y + clampedRHS (m := m) d1 d2) (Fin.last (m + 1)) ↔
      deriv (panelSpline xi (t (Fin.last m).castSucc) (t (Fin.last m).succ)
        (gamma (Fin.last m).castSucc) (gamma (Fin.last m).succ)
        (y (Fin.last m).castSucc) (y (Fin.last m).succ)) (t (Fin.last (m + 1))) = d2 := by
  rw [Pi.add_apply, clampedRHS_last, clampedR_mulVec_last, clampedQ_mulVec_last,
    deriv_panelSpline_apply, Fin.succ_last]
  constructor <;> intro h <;> linarith

/-- The full linear system `clampedR xi t *ᵥ gamma = clampedQ xi t *ᵥ y + clampedRHS d1 d2` holds
if and only if `panelSpline` satisfies all `m` interior slope continuity conditions together with
the left and right clamped slope conditions. -/
theorem clamped_slope_match_iff {m : ℕ} (xi : ℝ) (t y gamma : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    clampedR xi t *ᵥ gamma = clampedQ xi t *ᵥ y + clampedRHS d1 d2 ↔
      (∀ r : Fin m,
        deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ)
          (gamma r.castSucc.castSucc) (gamma r.castSucc.succ)
          (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
        deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ)
          (gamma r.succ.castSucc) (gamma r.succ.succ)
          (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc)) ∧
      deriv (panelSpline xi (t 0) (t (0 : Fin (m + 1)).succ)
        (gamma 0) (gamma (0 : Fin (m + 1)).succ) (y 0) (y (0 : Fin (m + 1)).succ)) (t 0) = d1 ∧
      deriv (panelSpline xi (t (Fin.last m).castSucc) (t (Fin.last m).succ)
        (gamma (Fin.last m).castSucc) (gamma (Fin.last m).succ)
        (y (Fin.last m).castSucc) (y (Fin.last m).succ)) (t (Fin.last (m + 1))) = d2 := by
  constructor
  · intro h
    refine ⟨fun r ↦ (clamped_interior_slope_match_iff xi t y gamma d1 d2 r).mp
        (congr_fun h r.castSucc.succ),
      (clamped_left_slope_iff xi t y gamma d1 d2).mp (congr_fun h 0),
      (clamped_right_slope_iff xi t y gamma d1 d2).mp (congr_fun h (Fin.last (m + 1)))⟩
  · rintro ⟨hint, hleft, hright⟩
    ext i
    by_cases hi0 : i.val = 0
    · obtain rfl : i = 0 := Fin.ext hi0
      exact (clamped_left_slope_iff xi t y gamma d1 d2).mpr hleft
    · by_cases him : i.val = m + 1
      · obtain rfl : i = Fin.last (m + 1) := Fin.ext (by simpa using him)
        exact (clamped_right_slope_iff xi t y gamma d1 d2).mpr hright
      · obtain ⟨r, rfl⟩ : ∃ r : Fin m, i = r.castSucc.succ :=
          ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        exact (clamped_interior_slope_match_iff xi t y gamma d1 d2 r).mpr (hint r)

/-- Any clamped `L_ξ²`-spline (`0 < ξ`) yields nodal `L_ξ`-values solving
`clampedR xi t *ᵥ γ̃ = clampedQ xi t *ᵥ y + clampedRHS d1 d2`. -/
theorem IsClampedLSpline.clampedR_mulVec_eq {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} {d1 d2 : ℝ} {g : ℝ → ℝ} (hg : IsClampedLSpline xi t d1 d2 g) :
    clampedR xi t *ᵥ
        (fun i ↦ diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t i)) =
      clampedQ xi t *ᵥ (fun i ↦ g (t i)) + clampedRHS d1 d2 := by
  rw [clamped_slope_match_iff]
  refine ⟨fun r ↦ hg.isLSpline.deriv_panel_match hxi r, ?_, ?_⟩
  · have hL := (hg.isLSpline.derivWithin_left_eq_deriv_panelSpline hxi 0).symm
    simpa [Fin.castSucc_zero, hg.derivWithin_zero] using hL
  · have hR := (hg.isLSpline.derivWithin_right_eq_deriv_panelSpline hxi (Fin.last m)).symm
    simpa [Fin.succ_last, hg.derivWithin_last] using hR

/-- Unique solution vector `γ̃ = (R̃)⁻¹ (Q̃ y + d)` of nodal `L_ξ`-values for clamped spline
interpolation. -/
noncomputable def clampedGamma {m : ℕ} (xi : ℝ) (t y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    Fin (m + 2) → ℝ :=
  (clampedR xi t)⁻¹ *ᵥ (clampedQ xi t *ᵥ y + clampedRHS d1 d2)

/-- Definitional unfolding of `clampedGamma`. -/
theorem clampedGamma_def {m : ℕ} (xi : ℝ) (t y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    clampedGamma xi t y d1 d2 =
      (clampedR xi t)⁻¹ *ᵥ (clampedQ xi t *ᵥ y + clampedRHS d1 d2) := by rfl

/-- Solving equation `clampedR xi t *ᵥ clampedGamma xi t y d1 d2 = clampedQ xi t *ᵥ y +
clampedRHS d1 d2`. -/
theorem clampedR_mulVec_clampedGamma {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    clampedR xi t *ᵥ clampedGamma xi t y d1 d2 = clampedQ xi t *ᵥ y + clampedRHS d1 d2 := by
  rw [clampedGamma, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (det_clampedR_ne_zero hxi ht).isUnit, Matrix.one_mulVec]

/-- Unique solvability of the clamped `L_ξ²`-spline linear system
`clampedR xi t *ᵥ γ̃ = clampedQ xi t *ᵥ y + clampedRHS d1 d2` for `0 < ξ` and `StrictMono t`. -/
theorem existsUnique_clampedGamma {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    ∃! gamma : Fin (m + 2) → ℝ,
      clampedR xi t *ᵥ gamma = clampedQ xi t *ᵥ y + clampedRHS d1 d2 :=
  ⟨clampedGamma xi t y d1 d2, clampedR_mulVec_clampedGamma hxi ht y d1 d2, fun _ hγ ↦
    (mulVec_clampedR_bijective hxi ht).injective
      (hγ.trans (clampedR_mulVec_clampedGamma hxi ht y d1 d2).symm)⟩

/-- Reconstructed clamped interpolating `L_ξ²`-spline built from `piecewisePanelSpline` and
`clampedGamma`. -/
noncomputable def clampedSpline {m : ℕ} (xi : ℝ) (t y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    ℝ → ℝ :=
  piecewisePanelSpline xi t y (clampedGamma xi t y d1 d2)

/-- Definitional unfolding of `clampedSpline`. -/
theorem clampedSpline_def {m : ℕ} (xi : ℝ) (t y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    clampedSpline xi t y d1 d2 = piecewisePanelSpline xi t y (clampedGamma xi t y d1 d2) := by rfl

/-- Pointwise evaluation of `clampedSpline`. -/
theorem clampedSpline_apply {m : ℕ} (xi : ℝ) (t y : Fin (m + 2) → ℝ) (d1 d2 s : ℝ) :
    clampedSpline xi t y d1 d2 s =
      piecewisePanelSpline xi t y (clampedGamma xi t y d1 d2) s := by rfl

private lemma clampedGamma_slope_match {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    ∀ r : Fin m,
      deriv (panelSpline xi (t r.castSucc.castSucc) (t r.castSucc.succ)
        (clampedGamma xi t y d1 d2 r.castSucc.castSucc)
        (clampedGamma xi t y d1 d2 r.castSucc.succ)
        (y r.castSucc.castSucc) (y r.castSucc.succ)) (t r.succ.castSucc) =
      deriv (panelSpline xi (t r.succ.castSucc) (t r.succ.succ)
        (clampedGamma xi t y d1 d2 r.succ.castSucc) (clampedGamma xi t y d1 d2 r.succ.succ)
        (y r.succ.castSucc) (y r.succ.succ)) (t r.succ.castSucc) :=
  ((clamped_slope_match_iff xi t y (clampedGamma xi t y d1 d2) d1 d2).mp
    (clampedR_mulVec_clampedGamma hxi ht y d1 d2)).1

/-- `clampedSpline` satisfies `IsLSpline`. -/
theorem isLSpline_clampedSpline {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    IsLSpline xi t (clampedSpline xi t y d1 d2) :=
  isLSpline_piecewisePanelSpline hxi.ne' ht y (clampedGamma xi t y d1 d2)
    (clampedGamma_slope_match hxi ht y d1 d2)

/-- `clampedSpline` interpolates `y` at every knot `t i`. -/
@[simp] theorem clampedSpline_apply_knot {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y : Fin (m + 2) → ℝ) (d1 d2 : ℝ)
    (i : Fin (m + 2)) : clampedSpline xi t y d1 d2 (t i) = y i :=
  piecewisePanelSpline_apply_knot hxi.ne' ht y (clampedGamma xi t y d1 d2) i

/-- Left endpoint clamped slope `derivWithin (clampedSpline ...) I (t 0) = d1`. -/
@[simp] theorem derivWithin_clampedSpline_zero {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    derivWithin (clampedSpline xi t y d1 d2)
      (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t 0) = d1 := by
  rw [clampedSpline_def, derivWithin_piecewisePanelSpline_left hxi.ne' ht y _
    (clampedGamma_slope_match hxi ht y d1 d2)]
  exact ((clamped_slope_match_iff xi t y (clampedGamma xi t y d1 d2) d1 d2).mp
    (clampedR_mulVec_clampedGamma hxi ht y d1 d2)).2.1

/-- Right endpoint clamped slope `derivWithin (clampedSpline ...) I (t (Fin.last (m + 1))) = d2`.
-/
@[simp] theorem derivWithin_clampedSpline_last {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    derivWithin (clampedSpline xi t y d1 d2)
      (Set.Icc (t 0) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1))) = d2 := by
  rw [clampedSpline_def, derivWithin_piecewisePanelSpline_right hxi.ne' ht y _
    (clampedGamma_slope_match hxi ht y d1 d2)]
  exact ((clamped_slope_match_iff xi t y (clampedGamma xi t y d1 d2) d1 d2).mp
    (clampedR_mulVec_clampedGamma hxi ht y d1 d2)).2.2

/-- `clampedSpline` satisfies `IsClampedLSpline`. -/
theorem isClampedLSpline_clampedSpline {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    IsClampedLSpline xi t d1 d2 (clampedSpline xi t y d1 d2) :=
  isClampedLSpline_iff.mpr ⟨isLSpline_clampedSpline hxi ht y d1 d2,
    derivWithin_clampedSpline_zero hxi ht y d1 d2,
    derivWithin_clampedSpline_last hxi ht y d1 d2⟩

/-- `clampedSpline` satisfies `IsInterpolatingLSpline`. -/
theorem isInterpolatingLSpline_clampedSpline {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    IsInterpolatingLSpline xi t y (clampedSpline xi t y d1 d2) :=
  isInterpolatingLSpline_iff.mpr ⟨isLSpline_clampedSpline hxi ht y d1 d2,
    clampedSpline_apply_knot hxi ht y d1 d2⟩

/-- Nodal `L_ξ`-values of `clampedSpline` recover `clampedGamma`. -/
@[simp] theorem diffOpLWithin_clampedSpline_knot {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y : Fin (m + 2) → ℝ) (d1 d2 : ℝ)
    (i : Fin (m + 2)) :
    diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1))))
      (clampedSpline xi t y d1 d2) (t i) = clampedGamma xi t y d1 d2 i :=
  diffOpLWithin_piecewisePanelSpline_knot hxi.ne' ht y (clampedGamma xi t y d1 d2)
    (clampedGamma_slope_match hxi ht y d1 d2) i

/-- Every clamped interpolating `L_ξ²`-spline (`0 < ξ`) has nodal `L_ξ`-values equal to
`clampedGamma` and agrees identically with `clampedSpline` on `[t 0, t (Fin.last (m + 1))]`. -/
theorem IsClampedLSpline.eqOn_clampedSpline {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t y : Fin (m + 2) → ℝ} {d1 d2 : ℝ} {g : ℝ → ℝ}
    (hclamp : IsClampedLSpline xi t d1 d2 g) (hinterp : IsInterpolatingLSpline xi t y g) :
    Set.EqOn g (clampedSpline xi t y d1 d2) (Set.Icc (t 0) (t (Fin.last (m + 1)))) ∧
      (fun i ↦ diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t i)) =
        clampedGamma xi t y d1 d2 := by
  have hy : (fun i ↦ g (t i)) = y := funext fun i ↦ hinterp.apply_knot i
  have hsys := hclamp.clampedR_mulVec_eq hxi
  rw [hy, ← clampedR_mulVec_clampedGamma hxi hclamp.isLSpline.strictMono y d1 d2] at hsys
  have hgam : (fun i ↦ diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g (t i)) =
      clampedGamma xi t y d1 d2 :=
    (mulVec_clampedR_bijective hxi hclamp.isLSpline.strictMono).injective hsys
  refine ⟨?_, hgam⟩
  have heq := hclamp.isLSpline.eqOn_piecewisePanelSpline hxi
  rwa [hy, hgam] at heq

/-- Existence and uniqueness on `[t 0, t (Fin.last (m + 1))]` (and uniqueness of nodal
`L_ξ`-values) of the clamped interpolating `L_ξ²`-spline for `0 < ξ` and `StrictMono t`. -/
theorem existsUnique_clampedInterpolatingLSpline {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) (y : Fin (m + 2) → ℝ) (d1 d2 : ℝ) :
    (∃ g : ℝ → ℝ, IsClampedLSpline xi t d1 d2 g ∧ IsInterpolatingLSpline xi t y g) ∧
      (∀ g₁ g₂ : ℝ → ℝ, IsClampedLSpline xi t d1 d2 g₁ → IsInterpolatingLSpline xi t y g₁ →
        IsClampedLSpline xi t d1 d2 g₂ → IsInterpolatingLSpline xi t y g₂ →
        Set.EqOn g₁ g₂ (Set.Icc (t 0) (t (Fin.last (m + 1)))) ∧
          ∀ i : Fin (m + 2),
            diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g₁ (t i) =
              diffOpLWithin xi (Set.Icc (t 0) (t (Fin.last (m + 1)))) g₂ (t i)) := by
  refine ⟨⟨clampedSpline xi t y d1 d2, isClampedLSpline_clampedSpline hxi ht y d1 d2,
    isInterpolatingLSpline_clampedSpline hxi ht y d1 d2⟩, fun g₁ g₂ h1c h1i h2c h2i ↦ ?_⟩
  obtain ⟨heq1, hgam1⟩ := h1c.eqOn_clampedSpline hxi h1i
  obtain ⟨heq2, hgam2⟩ := h2c.eqOn_clampedSpline hxi h2i
  exact ⟨heq1.trans heq2.symm, fun i ↦ (congr_fun hgam1 i).trans (congr_fun hgam2 i).symm⟩

end SystemAndReconstruction

/-! ### 2. Exact Kernel Recovery, Seven-Knot Benchmark, and Off-Diagonal Index Witness -/

section Witnesses

/-- Smooth kernel-annihilated test function `s ↦ cosh(ξ s) + s sinh(ξ s)` in `ker L_ξ²`. -/
noncomputable def kernelExample (xi s : ℝ) : ℝ := Real.cosh (xi * s) + s * Real.sinh (xi * s)

private lemma hasDerivAt_kernelExample (xi s : ℝ) :
    HasDerivAt (kernelExample xi)
      ((xi + 1) * Real.sinh (xi * s) + xi * s * Real.cosh (xi * s)) s := by
  have hmul : HasDerivAt (fun u : ℝ ↦ xi * u) xi s := by
    simpa using (hasDerivAt_id' s).const_mul xi
  change HasDerivAt (fun u ↦ Real.cosh (xi * u) + u * Real.sinh (xi * u)) _ s
  convert hmul.cosh.fun_add ((hasDerivAt_id' s).fun_mul hmul.sinh) using 1; ring

private lemma iteratedDeriv_two_kernelExample (xi s : ℝ) :
    iteratedDeriv 2 (kernelExample xi) s =
      xi ^ 2 * kernelExample xi s + 2 * xi * Real.cosh (xi * s) := by
  have hmul : HasDerivAt (fun u : ℝ ↦ xi * u) xi s := by
    simpa using (hasDerivAt_id' s).const_mul xi
  have hd2 : HasDerivAt (fun u ↦ (xi + 1) * Real.sinh (xi * u) + xi * u * Real.cosh (xi * u))
      (xi ^ 2 * kernelExample xi s + 2 * xi * Real.cosh (xi * s)) s := by
    convert (hmul.sinh.const_mul (xi + 1)).fun_add (hmul.fun_mul hmul.cosh) using 1
    simp only [kernelExample]; ring
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one,
    show deriv (kernelExample xi) =
        fun u ↦ (xi + 1) * Real.sinh (xi * u) + xi * u * Real.cosh (xi * u) from
      funext (fun u ↦ (hasDerivAt_kernelExample xi u).deriv), hd2.deriv]

private lemma diffOpL2_kernelExample (xi s : ℝ) : diffOpL2 xi (kernelExample xi) s = 0 := by
  rw [diffOpL2_def, show diffOpL xi (kernelExample xi) = fun u ↦ 2 * xi * Real.cosh (xi * u) from
    funext fun u ↦ by rw [diffOpL_def, iteratedDeriv_two_kernelExample]; ring,
    diffOpL_const_mul, diffOpL_def]
  have hmul : HasDerivAt (fun u : ℝ ↦ xi * u) xi s := by
    simpa using (hasDerivAt_id' s).const_mul xi
  have hd2 : HasDerivAt (fun u ↦ Real.sinh (xi * u) * xi) (xi ^ 2 * Real.cosh (xi * s)) s := by
    convert hmul.sinh.mul_const xi using 1; ring
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one,
    show deriv (fun u ↦ Real.cosh (xi * u)) = fun u ↦ Real.sinh (xi * u) * xi from
      funext (fun u ↦ ((by simpa using (hasDerivAt_id' u).const_mul xi :
        HasDerivAt (fun v : ℝ ↦ xi * v) xi u).cosh).deriv), hd2.deriv]
  ring

/-- `kernelExample xi` is an `IsLSpline` and `IsClampedLSpline` on any strictly increasing knot
grid `t`. -/
theorem isClampedLSpline_kernelExample {m : ℕ} (xi : ℝ) {t : Fin (m + 2) → ℝ}
    (ht : StrictMono t) :
    IsClampedLSpline xi t
      ((xi + 1) * Real.sinh (xi * t 0) + xi * t 0 * Real.cosh (xi * t 0))
      ((xi + 1) * Real.sinh (xi * t (Fin.last (m + 1))) +
        xi * t (Fin.last (m + 1)) * Real.cosh (xi * t (Fin.last (m + 1))))
      (kernelExample xi) := by
  have hcd : ContDiff ℝ ∞ (kernelExample xi) := by
    change ContDiff ℝ ∞ fun s ↦ Real.cosh (xi * s) + s * Real.sinh (xi * s); fun_prop
  have hspl : IsLSpline xi t (kernelExample xi) :=
    isLSpline_iff.mpr ⟨ht, (hcd.of_le (by decide)).contDiffOn,
      fun _ ↦ (hcd.of_le (by decide)).contDiffOn, fun _ s _ ↦ diffOpL2_kernelExample xi s⟩
  have hU : UniqueDiffOn ℝ (Set.Icc (t 0) (t (Fin.last (m + 1)))) :=
    uniqueDiffOn_Icc (ht (Fin.lt_def.mpr (by simp)))
  refine isClampedLSpline_iff.mpr ⟨hspl, ?_, ?_⟩
  · rw [(hasDerivAt_kernelExample xi (t 0)).hasDerivWithinAt.derivWithin
      (hU.uniqueDiffWithinAt ⟨le_rfl, ht.monotone (Fin.zero_le _)⟩)]
  · rw [(hasDerivAt_kernelExample xi (t (Fin.last (m + 1)))).hasDerivWithinAt.derivWithin
      (hU.uniqueDiffWithinAt ⟨ht.monotone (Fin.zero_le _), le_rfl⟩)]

/-- Exact recovery: for `0 < ξ` and `StrictMono t`, `clampedSpline` reproduces
`s ↦ cosh(ξ s) + s sinh(ξ s)` identically on `[t 0, t (Fin.last (m + 1))]`. -/
theorem clampedSpline_eqOn_kernelExample {m : ℕ} {xi : ℝ} (hxi : 0 < xi)
    {t : Fin (m + 2) → ℝ} (ht : StrictMono t) :
    Set.EqOn
      (clampedSpline xi t (fun i ↦ kernelExample xi (t i))
        ((xi + 1) * Real.sinh (xi * t 0) + xi * t 0 * Real.cosh (xi * t 0))
        ((xi + 1) * Real.sinh (xi * t (Fin.last (m + 1))) +
          xi * t (Fin.last (m + 1)) * Real.cosh (xi * t (Fin.last (m + 1)))))
      (kernelExample xi) (Set.Icc (t 0) (t (Fin.last (m + 1)))) := by
  have hc := isClampedLSpline_kernelExample xi ht
  have hi : IsInterpolatingLSpline xi t (fun i ↦ kernelExample xi (t i)) (kernelExample xi) :=
    isInterpolatingLSpline_iff.mpr ⟨hc.isLSpline, fun _ ↦ rfl⟩
  exact (hc.eqOn_clampedSpline hxi hi).1.symm

/-- Concrete exact recovery witness on `t = ![0, 1/2, 1]` with `ξ = 1`. -/
theorem clampedSpline_eqOn_kernelExample_unit :
    Set.EqOn
      (clampedSpline 1 (![0, 1 / 2, 1] : Fin 3 → ℝ)
        (fun i ↦ kernelExample 1 ((![0, 1 / 2, 1] : Fin 3 → ℝ) i))
        0 (2 * Real.sinh 1 + Real.cosh 1))
      (kernelExample 1) (Set.Icc 0 1) := by
  have ht : StrictMono (![0, 1 / 2, 1] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  have h := clampedSpline_eqOn_kernelExample one_pos ht
  simpa [show (1 + 1 : ℝ) = 2 by norm_num] using h

/-- Seven-knot benchmark grid `![0, 0.1667, 0.3333, 0.5, 0.6667, 0.8333, 1]` on `[0, 1]`. -/
def sevenKnotGrid : Fin 7 → ℝ := ![0, 0.1667, 0.3333, 0.5, 0.6667, 0.8333, 1]

/-- Strict monotonicity of the seven-knot grid `sevenKnotGrid`. -/
theorem sevenKnotGrid_strictMono : StrictMono sevenKnotGrid := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [sevenKnotGrid]

/-- For `ξ = 5` on `sevenKnotGrid`, `clampedR 5 sevenKnotGrid` is strictly row diagonally dominant,
a unit, and has nonzero determinant. -/
theorem clampedR_sevenKnotGrid_isUnit :
    (clampedR 5 sevenKnotGrid).IsStrictlyRowDiagDominant ∧
      IsUnit (clampedR 5 sevenKnotGrid) ∧ (clampedR 5 sevenKnotGrid).det ≠ 0 :=
  ⟨clampedR_isStrictlyRowDiagDominant (by norm_num) sevenKnotGrid_strictMono,
    isUnit_clampedR (by norm_num) sevenKnotGrid_strictMono,
    det_clampedR_ne_zero (by norm_num) sevenKnotGrid_strictMono⟩

/-- Unique existence of the clamped `L_5²`-spline on `[0, 1]` with knots `sevenKnotGrid`, nodal
values `y i = sin(25 * sevenKnotGrid i)`, and endpoint derivatives `d1 = 25`, `d2 = 25`. -/
theorem existsUnique_clampedSpline_sinBenchmark :
    let y : Fin 7 → ℝ := fun i ↦ Real.sin (25 * sevenKnotGrid i)
    (∃ g : ℝ → ℝ, IsClampedLSpline 5 sevenKnotGrid 25 25 g ∧
        IsInterpolatingLSpline 5 sevenKnotGrid y g) ∧
      (∀ g₁ g₂ : ℝ → ℝ, IsClampedLSpline 5 sevenKnotGrid 25 25 g₁ →
        IsInterpolatingLSpline 5 sevenKnotGrid y g₁ → IsClampedLSpline 5 sevenKnotGrid 25 25 g₂ →
        IsInterpolatingLSpline 5 sevenKnotGrid y g₂ →
        Set.EqOn g₁ g₂ (Set.Icc 0 1) ∧
          ∀ i : Fin 7,
            diffOpLWithin 5 (Set.Icc 0 1) g₁ (sevenKnotGrid i) =
              diffOpLWithin 5 (Set.Icc 0 1) g₂ (sevenKnotGrid i)) := by
  simpa [sevenKnotGrid] using
    existsUnique_clampedInterpolatingLSpline (m := 5) (xi := 5) (by norm_num)
      sevenKnotGrid_strictMono (fun i ↦ Real.sin (25 * sevenKnotGrid i)) 25 25

/-- Matrix formed by placing the interior off-diagonal entries `-(A_{j-1}^{[2]})'(t_j)` and
`(B_j^{[2]})'(t_j)` at transposed indices `(j - 1, j)` and `(j + 1, j)` while keeping the
boundary rows `0` and `m + 1` unchanged. -/
noncomputable def clampedQLiteral {m : ℕ} (xi : ℝ) (t : Fin (m + 2) → ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦
    if _ : i.val = 0 then
      if j.val = 0 then -deriv (basisA2 xi (t 0) (t ⟨1, by omega⟩)) (t 0)
      else if j.val = 1 then -deriv (basisB2 xi (t 0) (t ⟨1, by omega⟩)) (t 0) else 0
    else if _ : i.val = m + 1 then
      if j.val = m then
        -deriv (basisA2 xi (t ⟨m, by omega⟩) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1)))
      else if j.val = m + 1 then
        -deriv (basisB2 xi (t ⟨m, by omega⟩) (t (Fin.last (m + 1)))) (t (Fin.last (m + 1)))
      else 0
    else if j.val = i.val then
      deriv (basisA2 xi (t i) (t ⟨i.val + 1, by omega⟩)) (t i) -
        deriv (basisB2 xi (t ⟨i.val - 1, by omega⟩) (t i)) (t i)
    else if i.val + 1 = j.val ∧ j.val < m + 1 then -deriv (basisA2 xi (t i) (t j)) (t j)
    else if _ : i.val = j.val + 1 ∧ 0 < j.val then
      deriv (basisB2 xi (t j) (t ⟨j.val + 1, by omega⟩)) (t j)
    else 0

/-- Three-knot witness (`m = 1`, `ξ = 1`, `t = ![0, 1, 2]`, `y = ![1, 0, 0]`, `d1 = d2 = 0`): the
genuine clamped interpolating `L_1²`-spline satisfies
`clampedR *ᵥ γ̃ = clampedQ *ᵥ y + clampedRHS 0 0`, whereas replacing `clampedQ` by `clampedQLiteral`
violates the equation. -/
theorem clampedQLiteral_counterexample :
    let t : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![1, 0, 0]
    let g := clampedSpline 1 t y 0 0
    let gamma : Fin 3 → ℝ := fun i ↦ diffOpLWithin 1 (Set.Icc (t 0) (t (Fin.last 2))) g (t i)
    IsClampedLSpline 1 t 0 0 g ∧ IsInterpolatingLSpline 1 t y g ∧
      clampedR 1 t *ᵥ gamma = clampedQ 1 t *ᵥ y + clampedRHS 0 0 ∧
      clampedR 1 t *ᵥ gamma ≠ clampedQLiteral 1 t *ᵥ y + clampedRHS 0 0 := by
  intro t y g gamma
  have ht : StrictMono t := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [t]
  have hc : IsClampedLSpline 1 t 0 0 g := isClampedLSpline_clampedSpline one_pos ht y 0 0
  have hi : IsInterpolatingLSpline 1 t y g := isInterpolatingLSpline_clampedSpline one_pos ht y 0 0
  have heq : clampedR 1 t *ᵥ gamma = clampedQ 1 t *ᵥ y + clampedRHS 0 0 := by
    simpa [gamma, funext fun i ↦ hi.apply_knot i] using hc.clampedR_mulVec_eq one_pos
  refine ⟨hc, hi, heq, fun hbad ↦ ?_⟩
  have h1 := congr_fun (heq.symm.trans hbad) 1
  have hQ1 : (clampedQ 1 t *ᵥ y + clampedRHS (m := 1) 0 0) 1 = 1 / Real.sinh 1 := by
    rw [Pi.add_apply, show (1 : Fin 3) = (0 : Fin 1).castSucc.succ from rfl,
      clampedRHS_interior (m := 1) 0 0 0, add_zero, clampedQ_mulVec_interior (m := 1) 1 t y 0,
      Fin.succ_castSucc, deriv_basisA2_right]
    simp [y, t]; ring
  have hLit1 : (clampedQLiteral 1 t *ᵥ y + clampedRHS (m := 1) 0 0) 1 = 0 := by
    rw [Pi.add_apply, show (1 : Fin 3) = (0 : Fin 1).castSucc.succ from rfl,
      clampedRHS_interior (m := 1) 0 0 0, add_zero]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, y, clampedQLiteral]
  rw [hQ1, hLit1] at h1
  exact div_ne_zero one_ne_zero (Real.sinh_pos_iff.mpr one_pos).ne' h1

end Witnesses

end Papers.arxiv_2605_20283
