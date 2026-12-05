module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "Ptolemaic negative type and
   the values q(6) and q(7)", arXiv:2608.20606, https://arxiv.org/abs/2608.20606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20606.GeodesicInsertion
public import PaperLib.Geometry.Metric.PtolemaicSpace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Point Transverse Schur-Complement Bound

This module formalizes Section 4's four-point Schur-complement bound (`prop:transverse`,
`\eqref{eq:transverse}`, `\eqref{eq:pair-lower}`, `\eqref{eq:upper-endpoint}`) and its sharpness
on the balanced crossing face and `Metric.CompleteSplit 2 3` from Eren Ercan, "Ptolemaic negative
type and the values q(6) and q(7)" (`arXiv:2608.20606`), under standard Lean axioms.

## Main declarations
- `schurEntry_swap_base`, `partialCorr_swap_base`: basepoint-conditioning swap symmetry
  `S^{A|B} = S^{B|A}`.
- `schurEntry_diag_nonneg`: nonnegativity `0 ≤ S_{UU}` of diagonal Schur entries for `0 < q ≤ 2`.
- `schurEntry_eq_zero_of_dist_left`, `schurEntry_eq_zero_of_dist_right`,
  `transverse_schur_diag_zero`: degenerate cases where a point coincides with `A` or `B`.
- `transverseUpperEndpoint`, `transverseUpperDist`, `transverseUpperMetricSpace`,
  `transverseUpperMetricSpace_isPtolemaic`, `transverse_upper_endpoint`: exact upper endpoint
  `e_+` (`\eqref{eq:upper-endpoint}`) preserving triangle and Ptolemy inequalities while
  decreasing `S_{UV}` and fixing `S_{UU}`, `S_{VV}`.
- `transverse_schur_bound_of_ne`, `transverse_schur_bound`,
  `transverse_schur_bound_of_dist_eq_zero`: sharp four-point bound
  `S_{UV} ≥ -κ_q √(S_{UU} S_{VV})` for `1 ≤ q ≤ log_2 3` (`prop:transverse`).
- `transverse_schur_sharp`, `transverse_schur_sharp_completeSplit`: sharpness on
  `crossingFaceMetricSpace (1 / 2) (1 / 2)` for all `1 ≤ q ≤ log_2 3` and on
  `Metric.CompleteSplit 2 3` at `q = q_*`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Basepoint swap symmetry, diagonal nonnegativity, and zero-diagonal handling -/

/-- The Schur complement is unchanged when the basepoint and conditioning point are exchanged:
`S^{A|B}_{UV} = S^{B|A}_{UV}` (`prop:transverse`). -/
theorem schurEntry_swap_base {X : Type*} [PseudoMetricSpace X] (q : ℝ) (A B U V : X) :
    schurEntry dist q A B U V = schurEntry dist q B A U V := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [schurEntry_def, schoenbergEntry_def, Real.rpow_zero]
  by_cases hAB : dist A B = 0
  · have hBA : dist B A = 0 := by rw [dist_comm, hAB]
    have hAU : dist A U = dist B U := le_antisymm
      (by linarith [dist_triangle A B U])
      (by linarith [dist_triangle B A U])
    have hAV : dist A V = dist B V := le_antisymm
      (by linarith [dist_triangle A B V])
      (by linarith [dist_triangle B A V])
    rw [schurEntry_def, schurEntry_def, schoenbergEntry_diag hq0, schoenbergEntry_diag hq0,
      hAB, hBA, Real.zero_rpow hq0, div_zero, div_zero, sub_zero, sub_zero,
      schoenbergEntry_def, schoenbergEntry_def, hAU, hAV]
  · have hdAB : 0 < dist A B := lt_of_le_of_ne dist_nonneg (Ne.symm hAB)
    have hDq : dist A B ^ q ≠ 0 := (Real.rpow_pos_of_pos hdAB q).ne'
    rw [schurEntry_def, schurEntry_def, schoenbergEntry_diag hq0, schoenbergEntry_diag hq0,
      schoenbergEntry_def, schoenbergEntry_def, schoenbergEntry_def, schoenbergEntry_def,
      schoenbergEntry_def, schoenbergEntry_def, dist_comm B A, dist_comm U A, dist_comm U B]
    field_simp [hDq]
    ring

/-- Partial correlation is symmetric under swapping the basepoint `A` and conditioning point
`B`. -/
theorem partialCorr_swap_base {X : Type*} [PseudoMetricSpace X] (q : ℝ) (U V A B : X) :
    partialCorr dist q U V A B = partialCorr dist q U V B A := by
  simp only [partialCorr_def, schurEntry_swap_base q A B]

private lemma dist_eq_of_dist_left_zero {X : Type*} [PseudoMetricSpace X] {A U V : X}
    (hAU : dist A U = 0) : dist U V = dist A V := by
  refine le_antisymm ?_ ?_
  · calc dist U V ≤ dist U A + dist A V := dist_triangle U A V
      _ = dist A V := by rw [dist_comm U A, hAU, zero_add]
  · calc dist A V ≤ dist A U + dist U V := dist_triangle A U V
      _ = dist U V := by rw [hAU, zero_add]

/-- If `dist A U = 0` or `dist B U = 0` (with `q ≠ 0`), then `S_{UU} = 0` and `S_{UV} = 0`. -/
theorem schurEntry_eq_zero_of_dist_left {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq0 : q ≠ 0) (A B U V : X) (hzero : dist A U = 0 ∨ dist B U = 0) :
    schurEntry dist q A B U U = 0 ∧ schurEntry dist q A B U V = 0 := by
  suffices h : ∀ A' B' : X, dist A' U = 0 →
      schurEntry dist q A' B' U U = 0 ∧ schurEntry dist q A' B' U V = 0 by
    rcases hzero with hAU | hBU
    · exact h A B hAU
    · rw [schurEntry_swap_base q A B U U, schurEntry_swap_base q A B U V]
      exact h B A hBU
  intro A' B' hA'U
  have hUB' : dist U B' = dist A' B' := dist_eq_of_dist_left_zero hA'U
  have hUV : dist U V = dist A' V := dist_eq_of_dist_left_zero hA'U
  have hG_UU : schoenbergEntry dist q A' U U = 0 := by
    rw [schoenbergEntry_diag hq0, hA'U, Real.zero_rpow hq0]
  have hG_UB' : schoenbergEntry dist q A' U B' = 0 := by
    rw [schoenbergEntry_def, hA'U, Real.zero_rpow hq0, hUB']; ring
  have hG_UV : schoenbergEntry dist q A' U V = 0 := by
    rw [schoenbergEntry_def, hA'U, Real.zero_rpow hq0, hUV]; ring
  rw [schurEntry_def, schurEntry_def, hG_UU, hG_UB', hG_UV]
  simp

/-- If `dist A V = 0` or `dist B V = 0` (with `q ≠ 0`), then `S_{VV} = 0` and `S_{UV} = 0`. -/
theorem schurEntry_eq_zero_of_dist_right {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq0 : q ≠ 0) (A B U V : X) (hzero : dist A V = 0 ∨ dist B V = 0) :
    schurEntry dist q A B V V = 0 ∧ schurEntry dist q A B U V = 0 := by
  have h := schurEntry_eq_zero_of_dist_left hq0 A B V U hzero
  rw [schurEntry_symm q A B V U] at h
  exact h

/-- When any of `U, V` is at distance `0` from `A` or `B`, the transverse Schur bound holds
trivially as `0 ≥ 0` (`prop:transverse`). -/
theorem transverse_schur_diag_zero {X : Type*} [PseudoMetricSpace X] {q : ℝ} (hq0 : q ≠ 0)
    {A B U V : X} (hzero : dist A U = 0 ∨ dist B U = 0 ∨ dist A V = 0 ∨ dist B V = 0) :
    -(kappaQ q) * Real.sqrt (schurEntry dist q A B U U * schurEntry dist q A B V V) ≤
      schurEntry dist q A B U V := by
  rcases hzero with hAU | hBU | hAV | hBV
  · obtain ⟨hUU, hUV⟩ := schurEntry_eq_zero_of_dist_left hq0 A B U V (Or.inl hAU)
    rw [hUU, hUV]; simp
  · obtain ⟨hUU, hUV⟩ := schurEntry_eq_zero_of_dist_left hq0 A B U V (Or.inr hBU)
    rw [hUU, hUV]; simp
  · obtain ⟨hVV, hUV⟩ := schurEntry_eq_zero_of_dist_right hq0 A B U V (Or.inl hAV)
    rw [hVV, hUV]; simp
  · obtain ⟨hVV, hUV⟩ := schurEntry_eq_zero_of_dist_right hq0 A B U V (Or.inr hBV)
    rw [hVV, hUV]; simp

/-- For `0 < q ≤ 2` in any pseudo-metric space, every diagonal Schur entry `S_{UU}` is
nonnegative. -/
theorem schurEntry_diag_nonneg {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (hq0 : 0 < q) (hq2 : q ≤ 2) (A B U : X) :
    0 ≤ schurEntry dist q A B U U := by
  by_cases hAB : dist A B = 0
  · rw [schurEntry_def, schoenbergEntry_diag hq0.ne', schoenbergEntry_diag hq0.ne',
      hAB, Real.zero_rpow hq0.ne', div_zero, sub_zero]
    exact Real.rpow_nonneg dist_nonneg q
  have hAB_pos : 0 < dist A B := lt_of_le_of_ne dist_nonneg (Ne.symm hAB)
  by_cases hAU : dist A U = 0
  · exact (schurEntry_eq_zero_of_dist_left hq0.ne' A B U U (Or.inl hAU)).1.ge
  by_cases hBU : dist B U = 0
  · exact (schurEntry_eq_zero_of_dist_left hq0.ne' A B U U (Or.inr hBU)).1.ge
  have hAU_pos : 0 < dist A U := lt_of_le_of_ne dist_nonneg (Ne.symm hAU)
  have hUB_pos : 0 < dist U B := lt_of_le_of_ne dist_nonneg fun h ↦ hBU (dist_comm U B ▸ h.symm)
  rcases eq_or_lt_of_le hq2 with rfl | hq2'
  · rw [schurEntry_diag_eq_heron (by norm_num) hAB_pos]
    simp only [Real.rpow_two, heronPoly_sq]
    have h1 : dist U B ≤ dist A U + dist A B := by
      simpa [dist_comm A U] using dist_triangle U A B
    have h2 : dist A B ≤ dist A U + dist U B := dist_triangle A U B
    have h3 : dist A U ≤ dist A B + dist U B := by
      simpa [dist_comm B U] using dist_triangle A B U
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (by linarith)) (by linarith)) (by positivity)
  · exact (schurEntry_pos_of_dist_pos hAU_pos hAB_pos hUB_pos hq0 hq2').le

/-! ### Exact upper endpoint `e_+` and four-point metric replacement -/

/-- Exact upper endpoint `e_+` of the simultaneous triangle and Ptolemy interval for `d(U, V)`
(`\eqref{eq:upper-endpoint}`). -/
noncomputable def transverseUpperEndpoint {X : Type*} [PseudoMetricSpace X] (A B U V : X) : ℝ :=
  min (min (dist A U + dist A V) (dist B U + dist B V))
    ((dist A U * dist B V + dist A V * dist B U) / dist A B)

/-- Definitional unfolding of `transverseUpperEndpoint`. -/
theorem transverseUpperEndpoint_def {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperEndpoint A B U V =
      min (min (dist A U + dist A V) (dist B U + dist B V))
        ((dist A U * dist B V + dist A V * dist B U) / dist A B) := by
  rfl

/-- Modified four-point distance kernel on `Fin 4` (`0=A, 1=B, 2=U, 3=V`) obtained by
replacing `d(U, V)` with `e_+`. -/
noncomputable def transverseUpperDist {X : Type*} [PseudoMetricSpace X] (A B U V : X)
    (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then dist A B
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then dist A U
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then dist A V
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then dist B U
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then dist B V
  else transverseUpperEndpoint A B U V

/-- Definitional unfolding of `transverseUpperDist`. -/
theorem transverseUpperDist_def {X : Type*} [PseudoMetricSpace X] (A B U V : X)
    (i j : Fin 4) :
    transverseUpperDist A B U V i j =
      if i = j then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then dist A B
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then dist A U
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then dist A V
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then dist B U
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then dist B V
      else transverseUpperEndpoint A B U V := by
  rfl

@[simp]
theorem transverseUpperDist_self {X : Type*} [PseudoMetricSpace X] (A B U V : X)
    (i : Fin 4) : transverseUpperDist A B U V i i = 0 := by
  simp only [transverseUpperDist_def, ↓reduceIte]

@[simp]
theorem transverseUpperDist_zero_one {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperDist A B U V 0 1 = dist A B := by
  simp [transverseUpperDist_def]

@[simp]
theorem transverseUpperDist_one_zero {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperDist A B U V 1 0 = dist A B := by
  simp [transverseUpperDist_def]

@[simp]
theorem transverseUpperDist_zero_two {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperDist A B U V 0 2 = dist A U := by
  simp [transverseUpperDist_def]

@[simp]
theorem transverseUpperDist_two_zero {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperDist A B U V 2 0 = dist A U := by
  simp [transverseUpperDist_def]

@[simp]
theorem transverseUpperDist_zero_three {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperDist A B U V 0 3 = dist A V := by
  simp [transverseUpperDist_def]

@[simp]
theorem transverseUpperDist_three_zero {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperDist A B U V 3 0 = dist A V := by
  simp [transverseUpperDist_def]

@[simp]
theorem transverseUpperDist_one_two {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperDist A B U V 1 2 = dist B U := by
  simp [transverseUpperDist_def]

@[simp]
theorem transverseUpperDist_two_one {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperDist A B U V 2 1 = dist B U := by
  simp [transverseUpperDist_def]

@[simp]
theorem transverseUpperDist_one_three {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperDist A B U V 1 3 = dist B V := by
  simp [transverseUpperDist_def]

@[simp]
theorem transverseUpperDist_three_one {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperDist A B U V 3 1 = dist B V := by
  simp [transverseUpperDist_def]

@[simp]
theorem transverseUpperDist_two_three {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperDist A B U V 2 3 = transverseUpperEndpoint A B U V := by
  simp [transverseUpperDist_def]

@[simp]
theorem transverseUpperDist_three_two {X : Type*} [PseudoMetricSpace X] (A B U V : X) :
    transverseUpperDist A B U V 3 2 = transverseUpperEndpoint A B U V := by
  simp [transverseUpperDist_def]

private lemma dist_le_transverseUpperEndpoint {X : Type*} [PseudoMetricSpace X]
    [Metric.IsPtolemaic X] {A B : X} (hAB : 0 < dist A B) (U V : X) :
    dist U V ≤ transverseUpperEndpoint A B U V := by
  rw [transverseUpperEndpoint_def]
  refine le_min (le_min ?_ ?_) ?_
  · simpa [dist_comm U A] using dist_triangle U A V
  · simpa [dist_comm U B] using dist_triangle U B V
  · refine (le_div_iff₀ hAB).mpr ?_
    simpa [dist_comm U A, dist_comm V B, dist_comm U B, dist_comm V A,
      mul_comm (dist B U) (dist A V)] using Metric.ptolemy_ineq U V A B

private lemma transverseUpperEndpoint_pos {X : Type*} [MetricSpace X] {A B U V : X}
    (hAB : A ≠ B) (hAU : A ≠ U) (hAV : A ≠ V) (hBU : B ≠ U) (hBV : B ≠ V) :
    0 < transverseUpperEndpoint A B U V := by
  rw [transverseUpperEndpoint_def]
  have hdAB : 0 < dist A B := dist_pos.mpr hAB
  have hdAU : 0 < dist A U := dist_pos.mpr hAU
  have hdAV : 0 < dist A V := dist_pos.mpr hAV
  have hdBU : 0 < dist B U := dist_pos.mpr hBU
  have hdBV : 0 < dist B V := dist_pos.mpr hBV
  exact lt_min (lt_min (add_pos hdAU hdAV) (add_pos hdBU hdBV))
    (div_pos (add_pos (mul_pos hdAU hdBV) (mul_pos hdAV hdBU)) hdAB)

private lemma transverseUpperDist_comm {X : Type*} [PseudoMetricSpace X] (A B U V : X)
    (i j : Fin 4) : transverseUpperDist A B U V i j = transverseUpperDist A B U V j i := by
  fin_cases i <;> fin_cases j <;> simp

private lemma transverseUpperDist_nonneg {X : Type*} [PseudoMetricSpace X]
    [Metric.IsPtolemaic X] {A B : X} (hAB : 0 < dist A B) (U V : X) (i j : Fin 4) :
    0 ≤ transverseUpperDist A B U V i j := by
  have he : 0 ≤ transverseUpperEndpoint A B U V :=
    le_trans dist_nonneg (dist_le_transverseUpperEndpoint hAB U V)
  fin_cases i <;> fin_cases j <;> simp [dist_nonneg, he]

private lemma transverseUpperDist_triangle {X : Type*} [PseudoMetricSpace X]
    [Metric.IsPtolemaic X] {A B : X} (hAB : 0 < dist A B) (U V : X) (i j k : Fin 4) :
    transverseUpperDist A B U V i k ≤
      transverseUpperDist A B U V i j + transverseUpperDist A B U V j k := by
  by_cases hij : i = j
  · subst hij; simp
  by_cases hjk : j = k
  · subst hjk; simp
  by_cases hik : i = k
  · subst hik; simp only [transverseUpperDist_self]
    exact add_nonneg (transverseUpperDist_nonneg hAB U V i j)
      (transverseUpperDist_nonneg hAB U V j i)
  have he_le : dist U V ≤ transverseUpperEndpoint A B U V :=
    dist_le_transverseUpperEndpoint hAB U V
  have he_A : transverseUpperEndpoint A B U V ≤ dist A U + dist A V :=
    (min_le_left _ _).trans (min_le_left _ _)
  have he_B : transverseUpperEndpoint A B U V ≤ dist B U + dist B V :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h1 : dist A B ≤ dist A U + dist B U := by
    simpa [dist_comm B U] using dist_triangle A U B
  have h2 : dist A B ≤ dist A V + dist B V := by
    simpa [dist_comm B V] using dist_triangle A V B
  have h3 : dist A U ≤ dist A B + dist B U := dist_triangle A B U
  have h4 : dist B U ≤ dist A B + dist A U := by
    simpa [dist_comm B A] using dist_triangle B A U
  have h5 : dist A V ≤ dist A B + dist B V := dist_triangle A B V
  have h6 : dist B V ≤ dist A B + dist A V := by
    simpa [dist_comm B A] using dist_triangle B A V
  have h7 : dist A U ≤ dist A V + dist U V := by
    simpa [dist_comm V U] using dist_triangle A V U
  have h8 : dist A V ≤ dist A U + dist U V := dist_triangle A U V
  have h9 : dist B U ≤ dist B V + dist U V := by
    simpa [dist_comm V U] using dist_triangle B V U
  have h10 : dist B V ≤ dist B U + dist U V := dist_triangle B U V
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik ⊢ <;> linarith

private lemma ptolemy_degenerate_fin4 (d : Fin 4 → Fin 4 → ℝ)
    (h0 : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x) (hnn : ∀ x y, 0 ≤ d x y)
    {x y z w : Fin 4} (hdeg : ¬ (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w)) :
    d x y * d z w ≤ d x z * d y w + d x w * d y z := by
  by_cases hxy : x = y
  · subst hxy; simp only [h0, zero_mul]
    exact add_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (mul_nonneg (hnn _ _) (hnn _ _))
  by_cases hxz : x = z
  · subst hxz; simp only [h0, zero_mul, zero_add, hsym y x, mul_comm (d x w), le_refl]
  by_cases hxw : x = w
  · subst hxw; simp only [h0, zero_mul, add_zero, hsym y x, mul_comm (d x z), hsym z x, le_refl]
  by_cases hyz : y = z
  · subst hyz; simp only [h0, mul_zero, add_zero, le_refl]
  by_cases hyw : y = w
  · subst hyw; simp only [h0, mul_zero, zero_add, hsym z y, le_refl]
  by_cases hzw : z = w
  · subst hzw; simp only [h0, mul_zero]
    exact add_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (mul_nonneg (hnn _ _) (hnn _ _))
  exact False.elim (hdeg ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩)

private lemma ptolemy_of_ordered_fin4 (d : Fin 4 → Fin 4 → ℝ)
    (h0 : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x) (hnn : ∀ x y, 0 ≤ d x y)
    (h1 : d 0 1 * d 2 3 ≤ d 0 2 * d 1 3 + d 0 3 * d 1 2)
    (h2 : d 0 2 * d 1 3 ≤ d 0 1 * d 2 3 + d 0 3 * d 2 1)
    (h3 : d 0 3 * d 1 2 ≤ d 0 1 * d 3 2 + d 0 2 * d 3 1)
    (a b c e : Fin 4) :
    d a b * d c e ≤ d a c * d b e + d a e * d b c := by
  let P (x y z w : Fin 4) : Prop := d x y * d z w ≤ d x z * d y w + d x w * d y z
  have hord : ∀ {x y z w : Fin 4},
      x < y → z < w → x < z → y ≠ z → y ≠ w → P x y z w := by
    intro x y z w hxy hzw hxz hyz hyw
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
      simp at hxy hzw hxz hyz hyw
    · exact h1
    · exact h2
    · exact h3
  have hswap1 : ∀ {x y z w : Fin 4}, P x y z w → P y x z w := by
    intro x y z w h; simp only [P] at h ⊢
    rw [hsym y x, mul_comm (d y z) (d x w), mul_comm (d y w) (d x z), add_comm]; exact h
  have hswap2 : ∀ {x y z w : Fin 4}, P x y z w → P x y w z := by
    intro x y z w h; simp only [P] at h ⊢; rw [hsym w z, add_comm]; exact h
  have hswap3 : ∀ {x y z w : Fin 4}, P x y z w → P z w x y := by
    intro x y z w h; simp only [P] at h ⊢
    rw [mul_comm (d z w), hsym z x, hsym w y, hsym z y, hsym w x, mul_comm (d y z)]; exact h
  by_cases hne : a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e
  · obtain ⟨hab, hac, hae, hbc, hbe, hce⟩ := hne
    change P a b c e
    rcases lt_or_gt_of_ne hab with hab' | hba'
    · rcases lt_or_gt_of_ne hce with hce' | hec'
      · rcases lt_or_gt_of_ne hac with hac' | hca'
        · exact hord hab' hce' hac' hbc hbe
        · exact hswap3 (hord hce' hab' hca' hae.symm hbe.symm)
      · rcases lt_or_gt_of_ne hae with hae' | hea'
        · exact hswap2 (hord hab' hec' hae' hbe hbc)
        · exact hswap2 (hswap3 (hord hec' hab' hea' hac.symm hbc.symm))
    · rcases lt_or_gt_of_ne hce with hce' | hec'
      · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
        · exact hswap1 (hord hba' hce' hbc' hac hae)
        · exact hswap1 (hswap3 (hord hce' hba' hcb' hbe.symm hae.symm))
      · rcases lt_or_gt_of_ne hbe with hbe' | heb'
        · exact hswap1 (hswap2 (hord hba' hec' hbe' hae hac))
        · exact hswap1 (hswap2 (hswap3 (hord hec' hba' heb' hbc.symm hac.symm)))
  · exact ptolemy_degenerate_fin4 d h0 hsym hnn hne

private lemma transverseUpperDist_ptolemy {X : Type*} [PseudoMetricSpace X]
    [Metric.IsPtolemaic X] {A B : X} (hAB : 0 < dist A B) (U_pt V_pt : X)
    (a b c e : Fin 4) :
    transverseUpperDist A B U_pt V_pt a b * transverseUpperDist A B U_pt V_pt c e ≤
      transverseUpperDist A B U_pt V_pt a c * transverseUpperDist A B U_pt V_pt b e +
        transverseUpperDist A B U_pt V_pt a e * transverseUpperDist A B U_pt V_pt b c := by
  refine ptolemy_of_ordered_fin4 (transverseUpperDist A B U_pt V_pt)
    (transverseUpperDist_self A B U_pt V_pt) (transverseUpperDist_comm A B U_pt V_pt)
    (transverseUpperDist_nonneg hAB U_pt V_pt) ?_ ?_ ?_ a b c e
  · simp only [transverseUpperDist_zero_one, transverseUpperDist_two_three,
      transverseUpperDist_zero_two, transverseUpperDist_one_three,
      transverseUpperDist_zero_three, transverseUpperDist_one_two]
    exact (le_div_iff₀' hAB).mp ((transverseUpperEndpoint_def A B U_pt V_pt) ▸ min_le_right _ _)
  · simp only [transverseUpperDist_zero_two, transverseUpperDist_one_three,
      transverseUpperDist_zero_one, transverseUpperDist_two_three,
      transverseUpperDist_zero_three, transverseUpperDist_two_one]
    have hp := Metric.ptolemy_ineq A U_pt B V_pt
    have he := dist_le_transverseUpperEndpoint hAB U_pt V_pt
    have hmul : dist A B * dist U_pt V_pt ≤ dist A B * transverseUpperEndpoint A B U_pt V_pt :=
      mul_le_mul_of_nonneg_left he hAB.le
    rw [dist_comm U_pt B] at hp
    linarith
  · simp only [transverseUpperDist_zero_three, transverseUpperDist_one_two,
      transverseUpperDist_zero_one, transverseUpperDist_three_two,
      transverseUpperDist_zero_two, transverseUpperDist_three_one]
    have hp := Metric.ptolemy_ineq A V_pt B U_pt
    have he := dist_le_transverseUpperEndpoint hAB U_pt V_pt
    have hmul : dist A B * dist U_pt V_pt ≤ dist A B * transverseUpperEndpoint A B U_pt V_pt :=
      mul_le_mul_of_nonneg_left he hAB.le
    rw [dist_comm V_pt U_pt, dist_comm V_pt B] at hp
    linarith

private lemma transverseUpperDist_pos {X : Type*} [MetricSpace X] {A B U V : X}
    (hAB : A ≠ B) (hAU : A ≠ U) (hAV : A ≠ V) (hBU : B ≠ U) (hBV : B ≠ V)
    {i j : Fin 4} (hij : i ≠ j) : 0 < transverseUpperDist A B U V i j := by
  have hdAB : 0 < dist A B := dist_pos.mpr hAB
  have hdAU : 0 < dist A U := dist_pos.mpr hAU
  have hdAV : 0 < dist A V := dist_pos.mpr hAV
  have hdBU : 0 < dist B U := dist_pos.mpr hBU
  have hdBV : 0 < dist B V := dist_pos.mpr hBV
  have he : 0 < transverseUpperEndpoint A B U V :=
    transverseUpperEndpoint_pos hAB hAU hAV hBU hBV
  rw [transverseUpperDist_def]
  split_ifs <;> first | exact False.elim (hij ‹_›) | assumption

/-- Replacing `d(U, V)` by `e_+` on four distinct points `{A, B, U, V}` of a Ptolemaic metric
space defines a `MetricSpace (Fin 4)` (`prop:transverse`). -/
@[instance_reducible]
noncomputable def transverseUpperMetricSpace {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {A B U V : X} (hAB : A ≠ B) (hAU : A ≠ U) (hAV : A ≠ V) (hBU : B ≠ U) (hBV : B ≠ V) :
    MetricSpace (Fin 4) where
  dist := transverseUpperDist A B U V
  dist_self := transverseUpperDist_self A B U V
  dist_comm := transverseUpperDist_comm A B U V
  dist_triangle := transverseUpperDist_triangle (dist_pos.mpr hAB) U V
  eq_of_dist_eq_zero {i j} h := by
    by_contra hij
    exact (transverseUpperDist_pos hAB hAU hAV hBU hBV hij).ne' h

/-- Distance evaluation for `transverseUpperMetricSpace`. -/
@[simp]
theorem transverseUpperMetricSpace_dist {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {A B U V : X} (hAB : A ≠ B) (hAU : A ≠ U) (hAV : A ≠ V) (hBU : B ≠ U) (hBV : B ≠ V)
    (i j : Fin 4) :
    @dist (Fin 4) (transverseUpperMetricSpace hAB hAU hAV hBU hBV).toDist i j =
      transverseUpperDist A B U V i j := by
  rfl

/-- `transverseUpperMetricSpace` is Ptolemaic (`prop:transverse`). -/
theorem transverseUpperMetricSpace_isPtolemaic {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {A B U V : X} (hAB : A ≠ B) (hAU : A ≠ U) (hAV : A ≠ V) (hBU : B ≠ U) (hBV : B ≠ V) :
    @Metric.IsPtolemaic (Fin 4)
      (transverseUpperMetricSpace hAB hAU hAV hBU hBV).toPseudoMetricSpace :=
  @Metric.IsPtolemaic.mk (Fin 4)
    (transverseUpperMetricSpace hAB hAU hAV hBU hBV).toPseudoMetricSpace
    fun a b c e ↦ transverseUpperDist_ptolemy (dist_pos.mpr hAB) U V a b c e

/-- Endpoint replacement theorem (`prop:transverse`, `\eqref{eq:upper-endpoint}`): for distinct
`A, B, U, V` in a Ptolemaic metric space, `d(U, V) ≤ e_+`, replacing `d(U, V)` by `e_+` gives a
Ptolemaic metric space on `Fin 4` fixing `S_{UU}` and `S_{VV}`, and `S'_{UV} ≤ S_{UV}`. -/
theorem transverse_upper_endpoint {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {A B U V : X} (hAB : A ≠ B) (hAU : A ≠ U) (hAV : A ≠ V)
    (hBU : B ≠ U) (hBV : B ≠ V) (hUV : U ≠ V) {q : ℝ} (hq0 : 0 ≤ q) :
    let ePlus := transverseUpperEndpoint A B U V
    let inst := transverseUpperMetricSpace hAB hAU hAV hBU hBV
    dist U V ≤ ePlus ∧
      0 < dist U V ∧
      @Metric.IsPtolemaic (Fin 4) inst.toPseudoMetricSpace ∧
      @dist (Fin 4) inst.toDist 2 3 = ePlus ∧
      @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 0 1 2 2 =
        schurEntry dist q A B U U ∧
      @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 0 1 3 3 =
        schurEntry dist q A B V V ∧
      @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 0 1 2 3 ≤
        schurEntry dist q A B U V := by
  intro ePlus inst
  have hle : dist U V ≤ ePlus := dist_le_transverseUpperEndpoint (dist_pos.mpr hAB) U V
  have hUV_pos : 0 < dist U V := dist_pos.mpr hUV
  have hpt : @Metric.IsPtolemaic (Fin 4) inst.toPseudoMetricSpace :=
    transverseUpperMetricSpace_isPtolemaic hAB hAU hAV hBU hBV
  have h23 : @dist (Fin 4) inst.toDist 2 3 = ePlus := by simp [inst, ePlus]
  have hUU : @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 0 1 2 2 =
      schurEntry dist q A B U U := by
    simp only [schurEntry_def, schoenbergEntry_def, inst, transverseUpperMetricSpace_dist,
      transverseUpperDist_zero_one, transverseUpperDist_zero_two, transverseUpperDist_one_two,
      transverseUpperDist_two_one, dist_self, dist_comm U B]
  have hVV : @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 0 1 3 3 =
      schurEntry dist q A B V V := by
    simp only [schurEntry_def, schoenbergEntry_def, inst, transverseUpperMetricSpace_dist,
      transverseUpperDist_zero_one, transverseUpperDist_zero_three, transverseUpperDist_one_three,
      transverseUpperDist_three_one, dist_self, dist_comm V B]
  have hUV_le : @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 0 1 2 3 ≤
      schurEntry dist q A B U V := by
    simp only [schurEntry_def, schoenbergEntry_def, inst, transverseUpperMetricSpace_dist,
      transverseUpperDist_zero_one, transverseUpperDist_zero_two, transverseUpperDist_zero_three,
      transverseUpperDist_one_three, transverseUpperDist_two_three, transverseUpperDist_two_one,
      dist_self, dist_comm U B]
    have hrpow : dist U V ^ q ≤ ePlus ^ q := Real.rpow_le_rpow dist_nonneg hle hq0
    linarith
  exact ⟨hle, hUV_pos, hpt, h23, hUU, hVV, hUV_le⟩

/-! ### Main four-point Schur-complement bound (`prop:transverse`) -/

/-- Four-point Schur-complement bound (`prop:transverse`, `\eqref{eq:pair-lower}`) in any
Ptolemaic metric space with distinct `A ≠ B` and `1 ≤ q ≤ log_2 3`:
`S_{UV} ≥ -κ_q √(S_{UU} S_{VV})`. -/
theorem transverse_schur_bound_of_ne {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    {A B : X} (hAB : A ≠ B) {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) (U V : X) :
    -(kappaQ q) * Real.sqrt (schurEntry dist q A B U U * schurEntry dist q A B V V) ≤
      schurEntry dist q A B U V := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  by_cases hdeg : U = A ∨ U = B ∨ V = A ∨ V = B
  · refine transverse_schur_diag_zero hq0.ne' ?_
    rcases hdeg with rfl | rfl | rfl | rfl
    · exact Or.inl (dist_self _)
    · exact Or.inr (Or.inl (dist_self _))
    · exact Or.inr (Or.inr (Or.inl (dist_self _)))
    · exact Or.inr (Or.inr (Or.inr (dist_self _)))
  push Not at hdeg
  obtain ⟨hUA, hUB, hVA, hVB⟩ := hdeg
  by_cases hUV : U = V
  · subst hUV
    have hnn : 0 ≤ schurEntry dist q A B U U :=
      schurEntry_diag_nonneg hq0 hq2.le A B U
    rw [Real.sqrt_mul_self hnn]
    have hk : 0 ≤ kappaQ q := kappaQ_nonneg hq1
    nlinarith
  let inst := transverseUpperMetricSpace hAB hUA.symm hVA.symm hUB.symm hVB.symm
  obtain ⟨_, _, hpt, h23, hUU, hVV, hUV_le⟩ :=
    transverse_upper_endpoint hAB hUA.symm hVA.symm hUB.symm hVB.symm hUV hq0.le
  have hpc : -kappaQ q ≤ @partialCorr (Fin 4) (@dist (Fin 4) inst.toDist) q 2 3 0 1 := by
    rcases min_choice (min (dist A U + dist A V) (dist B U + dist B V))
        ((dist A U * dist B V + dist A V * dist B U) / dist A B) with hmin1 | hmin2
    · rcases min_choice (dist A U + dist A V) (dist B U + dist B V) with h1 | h2
      · have hgeo : @dist (Fin 4) inst.toDist 2 3 =
            @dist (Fin 4) inst.toDist 2 0 + @dist (Fin 4) inst.toDist 0 3 := by
          have h23' : @dist (Fin 4) inst.toDist 2 3 = dist A U + dist A V := by
            rw [h23, transverseUpperEndpoint_def, hmin1, h1]
          simp [inst, h23']
        exact (@geodesicInsertion_partialCorr_bounds (Fin 4) inst hpt 2 3 0 1
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hgeo q hq1 hq3).1
      · have hgeo : @dist (Fin 4) inst.toDist 2 3 =
            @dist (Fin 4) inst.toDist 2 1 + @dist (Fin 4) inst.toDist 1 3 := by
          have h23' : @dist (Fin 4) inst.toDist 2 3 = dist B U + dist B V := by
            rw [h23, transverseUpperEndpoint_def, hmin1, h2]
          simp [inst, h23']
        have hbd := (@geodesicInsertion_partialCorr_bounds (Fin 4) inst hpt 2 3 1 0
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hgeo q hq1 hq3).1
        rwa [@partialCorr_swap_base (Fin 4) inst.toPseudoMetricSpace q 2 3 1 0] at hbd
    · let instInv := @Metric.instMetricSpacePtolemyInversion (Fin 4) inst hpt 0
      let hptInv := @Metric.instIsPtolemaicPtolemyInversion (Fin 4) inst hpt 0
      let A' : Metric.PtolemyInversion (Fin 4) 0 := Metric.PtolemyInversion.of 0
      let B' : Metric.PtolemyInversion (Fin 4) 0 := Metric.PtolemyInversion.of 1
      let U' : Metric.PtolemyInversion (Fin 4) 0 := Metric.PtolemyInversion.of 2
      let V' : Metric.PtolemyInversion (Fin 4) 0 := Metric.PtolemyInversion.of 3
      have hgeo_inv : @dist _ instInv.toDist U' V' =
          @dist _ instInv.toDist U' B' + @dist _ instInv.toDist B' V' := by
        change Metric.ptolemyInversionDist (@dist (Fin 4) inst.toDist) 0 2 3 =
          Metric.ptolemyInversionDist (@dist (Fin 4) inst.toDist) 0 2 1 +
            Metric.ptolemyInversionDist (@dist (Fin 4) inst.toDist) 0 1 3
        rw [Metric.ptolemyInversionDist_of_ne _ (by decide) (by decide) (by decide),
          Metric.ptolemyInversionDist_of_ne _ (by decide) (by decide) (by decide),
          Metric.ptolemyInversionDist_of_ne _ (by decide) (by decide) (by decide)]
        have hdAB : dist A B ≠ 0 := (dist_pos.mpr hAB).ne'
        have hdAU : dist A U ≠ 0 := (dist_pos.mpr hUA.symm).ne'
        have hdAV : dist A V ≠ 0 := (dist_pos.mpr hVA.symm).ne'
        have h23' : @dist (Fin 4) inst.toDist 2 3 =
            (dist A U * dist B V + dist A V * dist B U) / dist A B := by
          rw [h23, transverseUpperEndpoint_def, hmin2]
        rw [h23']
        simp only [inst, transverseUpperMetricSpace_dist, transverseUpperDist_two_zero,
          transverseUpperDist_three_zero, transverseUpperDist_two_one,
          transverseUpperDist_one_zero, transverseUpperDist_one_three]
        field_simp [hdAB, hdAU, hdAV]
        ring
      have hbd := (@geodesicInsertion_partialCorr_bounds (Metric.PtolemyInversion (Fin 4) 0)
        instInv hptInv U' V' B' A'
        (ne_of_apply_ne Metric.PtolemyInversion.val (by decide))
        (ne_of_apply_ne Metric.PtolemyInversion.val (by decide))
        (ne_of_apply_ne Metric.PtolemyInversion.val (by decide))
        (ne_of_apply_ne Metric.PtolemyInversion.val (by decide))
        (ne_of_apply_ne Metric.PtolemyInversion.val (by decide))
        (ne_of_apply_ne Metric.PtolemyInversion.val (by decide))
        hgeo_inv q hq1 hq3).1
      rw [@partialCorr_swap_base (Metric.PtolemyInversion (Fin 4) 0)
        instInv.toPseudoMetricSpace q U' V' B' A'] at hbd
      have hpc_inv : @partialCorr (Metric.PtolemyInversion (Fin 4) 0) (@dist _ instInv.toDist) q
          U' V' A' B' =
          @partialCorr (Fin 4) (Metric.ptolemyInversionDist (@dist (Fin 4) inst.toDist) 0) q
            2 3 0 1 := by
        simp only [partialCorr_def, schurEntry_def, schoenbergEntry_def,
          Metric.dist_ptolemyInversion]
        rfl
      have hinv := @inversion_partialCorr_eq (Fin 4) inst hpt 2 3 0 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q hq0 hq2
      rw [hpc_inv, hinv] at hbd
      exact hbd
  have hS22 : 0 < @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 0 1 2 2 :=
    @schurEntry_pos_of_lt_two (Fin 4) inst 0 2 1 (by decide) (by decide) (by decide) q hq0 hq2
  have hS33 : 0 < @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 0 1 3 3 :=
    @schurEntry_pos_of_lt_two (Fin 4) inst 0 3 1 (by decide) (by decide) (by decide) q hq0 hq2
  have hsqrt : 0 < Real.sqrt (@schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 0 1 2 2 *
      @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 0 1 3 3) :=
    Real.sqrt_pos.mpr (mul_pos hS22 hS33)
  rw [partialCorr_def] at hpc
  have hmul := (le_div_iff₀ hsqrt).mp hpc
  rw [hUU, hVV] at hmul
  linarith

private lemma isPtolemaic_separationQuotient {X : Type*} [PseudoMetricSpace X]
    [Metric.IsPtolemaic X] : Metric.IsPtolemaic (SeparationQuotient X) := by
  refine ⟨fun a b c d ↦ ?_⟩
  rcases SeparationQuotient.surjective_mk a with ⟨a, rfl⟩
  rcases SeparationQuotient.surjective_mk b with ⟨b, rfl⟩
  rcases SeparationQuotient.surjective_mk c with ⟨c, rfl⟩
  rcases SeparationQuotient.surjective_mk d with ⟨d, rfl⟩
  simpa only [SeparationQuotient.dist_mk] using Metric.ptolemy_ineq a b c d

/-- Pseudo-metric version of `prop:transverse` (`\eqref{eq:pair-lower}`) under `0 < dist A B`,
obtained via the metric separation quotient. -/
theorem transverse_schur_bound {X : Type*} [PseudoMetricSpace X] [Metric.IsPtolemaic X]
    {A B : X} (hAB : 0 < dist A B) {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (U V : X) :
    -(kappaQ q) * Real.sqrt (schurEntry dist q A B U U * schurEntry dist q A B V V) ≤
      schurEntry dist q A B U V := by
  have hptQ : Metric.IsPtolemaic (SeparationQuotient X) := isPtolemaic_separationQuotient
  have hABQ : SeparationQuotient.mk A ≠ SeparationQuotient.mk B := by
    intro h
    have hd : dist (SeparationQuotient.mk A) (SeparationQuotient.mk B) = 0 := by rw [h, dist_self]
    rw [SeparationQuotient.dist_mk] at hd
    linarith
  have hbd := @transverse_schur_bound_of_ne (SeparationQuotient X) _ hptQ _ _ hABQ q hq1 hq3
    (SeparationQuotient.mk U) (SeparationQuotient.mk V)
  have hschur (x y : X) :
      schurEntry dist q (SeparationQuotient.mk A) (SeparationQuotient.mk B)
        (SeparationQuotient.mk x) (SeparationQuotient.mk y) = schurEntry dist q A B x y := by
    simp only [schurEntry_def, schoenbergEntry_def, SeparationQuotient.dist_mk]
  simpa only [hschur] using hbd

/-- Degenerate zero-base-distance version of `prop:transverse` (`dist A B = 0`) for `1 ≤ q ≤
log_2 3`. -/
theorem transverse_schur_bound_of_dist_eq_zero {X : Type*} [PseudoMetricSpace X]
    {A B : X} (hAB : dist A B = 0) {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3)
    (U V : X) :
    -(kappaQ q) * Real.sqrt (schurEntry dist q A B U U * schurEntry dist q A B V V) ≤
      schurEntry dist q A B U V := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq2 : q ≤ 2 := (lt_of_le_of_lt hq3 log2_three_lt_two).le
  have hS_eq (x y : X) :
      schurEntry dist q A B x y = (dist A x ^ q + dist A y ^ q - dist x y ^ q) / 2 := by
    rw [schurEntry_def, schoenbergEntry_diag hq0.ne', hAB, Real.zero_rpow hq0.ne', div_zero,
      sub_zero, schoenbergEntry_def]
  rw [hS_eq U U, hS_eq V V, hS_eq U V]
  have hUU : (dist A U ^ q + dist A U ^ q - dist U U ^ q) / 2 = dist A U ^ q := by
    rw [dist_self, Real.zero_rpow hq0.ne']; ring
  have hVV : (dist A V ^ q + dist A V ^ q - dist V V ^ q) / 2 = dist A V ^ q := by
    rw [dist_self, Real.zero_rpow hq0.ne']; ring
  rw [hUU, hVV]
  have htri : dist U V ^ q ≤ (dist A U + dist A V) ^ q :=
    Real.rpow_le_rpow dist_nonneg (by simpa [dist_comm A U] using dist_triangle U A V) hq0.le
  have htwo := two_summand_ineq (dist_nonneg : 0 ≤ dist A U) (dist_nonneg : 0 ≤ dist A V) hq1 hq2
  have hrt : Real.sqrt (dist A U ^ q * dist A V ^ q) = (dist A U * dist A V) ^ (q / 2) := by
    rw [← Real.mul_rpow dist_nonneg dist_nonneg, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (mul_nonneg dist_nonneg dist_nonneg), mul_one_div]
  rw [hrt]
  have hcmp : hq q / 2 ≤ kappaQ q := by
    rw [kappaQ_eq_hq]
    linarith [hq_nonneg hq1]
  have hmul : hq q / 2 * (dist A U * dist A V) ^ (q / 2) ≤
      kappaQ q * (dist A U * dist A V) ^ (q / 2) :=
    mul_le_mul_of_nonneg_right hcmp (Real.rpow_nonneg (mul_nonneg dist_nonneg dist_nonneg) _)
  linarith

/-! ### Sharpness witnesses (`prop:transverse`, balanced `CS(2, 3)`) -/

/-- Sharpness of `prop:transverse` across the full range `1 ≤ q ≤ log_2 3`, witnessed by the
balanced crossing double-geodesic metric `crossingFaceMetricSpace (1 / 2) (1 / 2)` with
`A = 2, B = 3, U = 0, V = 1`. -/
theorem transverse_schur_sharp {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    let inst := crossingFaceMetricSpace (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    @Metric.IsPtolemaic (Fin 4) inst.toPseudoMetricSpace ∧
      0 < @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 2 3 0 0 ∧
      0 < @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 2 3 1 1 ∧
      @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 2 3 0 1 =
        -kappaQ q * Real.sqrt
          (@schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 2 3 0 0 *
            @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 2 3 1 1) := by
  intro inst
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq2 : q < 2 := lt_of_le_of_lt hq3 log2_three_lt_two
  have hpt : @Metric.IsPtolemaic (Fin 4) inst.toPseudoMetricSpace :=
    crossingFace_isPtolemaic (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hS00 : 0 < @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 2 3 0 0 :=
    @schurEntry_pos_of_lt_two (Fin 4) inst 2 0 3 (by decide) (by decide) (by decide) q hq0 hq2
  have hS11 : 0 < @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 2 3 1 1 :=
    @schurEntry_pos_of_lt_two (Fin 4) inst 2 1 3 (by decide) (by decide) (by decide) q hq0 hq2
  have hpc := (crossingFace_half_partialCorr_eq_neg_kappaQ hq1 hq3).2
  have hsqrt : Real.sqrt (@schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 2 3 0 0 *
      @schurEntry (Fin 4) (@dist (Fin 4) inst.toDist) q 2 3 1 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hS00 hS11)).ne'
  rw [partialCorr_def] at hpc
  exact ⟨hpt, hS00, hS11, (div_eq_iff hsqrt).mp hpc⟩

/-- Sharpness witness of `prop:transverse` on the complete split metric
`Metric.CompleteSplit 2 3` at `q = q_* = log_2(9 / 4)`, matching `D = 1`, `S_{UU} = S_{VV} = 3 / 4`,
and `S_{UV} = -3 / 8`. -/
theorem transverse_schur_sharp_completeSplit :
    let A : Metric.CompleteSplit 2 3 := ⟨Sum.inl 0⟩
    let B : Metric.CompleteSplit 2 3 := ⟨Sum.inl 1⟩
    let U : Metric.CompleteSplit 2 3 := ⟨Sum.inr 0⟩
    let V : Metric.CompleteSplit 2 3 := ⟨Sum.inr 1⟩
    schoenbergEntry dist qstar A B B = 1 ∧
      schurEntry dist qstar A B U U = 3 / 4 ∧
      schurEntry dist qstar A B V V = 3 / 4 ∧
      schurEntry dist qstar A B U V = -(3 / 8 : ℝ) ∧
      schurEntry dist qstar A B U V =
        -kappaQ qstar * Real.sqrt
          (schurEntry dist qstar A B U U * schurEntry dist qstar A B V V) := by
  intro A B U V
  have hq0 : qstar ≠ 0 := (lt_trans zero_lt_one one_lt_qstar).ne'
  have hdAB : dist A B = 1 := by simp [A, B]
  have hdAU : dist A U = 1 := by simp [A, U]
  have hdAV : dist A V = 1 := by simp [A, V]
  have hdBU : dist B U = 1 := by simp [B, U]
  have hdBV : dist B V = 1 := by simp [B, V]
  have hdUV : dist U V = 2 := by simp [U, V]
  have h2q : (2 : ℝ) ^ qstar = 9 / 4 := by
    rw [qstar_def, Real.rpow_logb zero_lt_two (by norm_num) (by norm_num)]
  have hD : schoenbergEntry dist qstar A B B = 1 := by
    rw [schoenbergEntry_diag hq0, hdAB, Real.one_rpow]
  have hSUU : schurEntry dist qstar A B U U = 3 / 4 := by
    rw [schurEntry_def, hD, schoenbergEntry_diag hq0, schoenbergEntry_def, schoenbergEntry_def,
      dist_comm U B, hdAU, hdAB, hdBU, Real.one_rpow]
    norm_num
  have hSVV : schurEntry dist qstar A B V V = 3 / 4 := by
    rw [schurEntry_def, hD, schoenbergEntry_diag hq0, schoenbergEntry_def, schoenbergEntry_def,
      dist_comm V B, hdAV, hdAB, hdBV, Real.one_rpow]
    norm_num
  have hSUV : schurEntry dist qstar A B U V = -(3 / 8 : ℝ) := by
    rw [schurEntry_def, hD, schoenbergEntry_def, schoenbergEntry_def, schoenbergEntry_def,
      hdAU, hdAV, hdUV, hdAB, dist_comm U B, hdBU, hdBV, Real.one_rpow, h2q]
    norm_num
  refine ⟨hD, hSUU, hSVV, hSUV, ?_⟩
  rw [hSUU, hSVV, hSUV, kappaQ_qstar, Real.sqrt_mul_self (by norm_num)]
  norm_num

end Papers.arxiv_2608_20606
