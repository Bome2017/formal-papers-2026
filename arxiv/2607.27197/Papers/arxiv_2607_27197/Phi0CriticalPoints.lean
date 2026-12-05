module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Gavin Ball, Matthew D.
   Kvalheim, "The Maxwell Conjecture is False", arXiv:2607.27197 (v1),
   https://arxiv.org/abs/2607.27197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27197.Phi0Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card
import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# Classification, Nondegeneracy, and Morse Indices of the Critical Points of `Φ₀`

This module classifies all 21 critical points of `phi0WithC5 c₅` for `c₅ ∈ (-45 / 256, 0)`,
proves their pairwise distinctness, nondegeneracy, and exact Morse indices (10 of index 1 and
11 of index 2), and specializes these results to `phi0` (`c₅ = -5 / 32`) with exact radical
coordinates and to `rescaledPhi0`.

## Main declarations

* `Papers.arxiv_2607_27197.phi0WithC5_cross_partial_identity`,
  `Papers.arxiv_2607_27197.phi0WithC5_crit_exists_rot_yZero`: `D₃ × ℤ₂` symmetry reduction
  of critical points to the plane `y = 0`.
* `Papers.arxiv_2607_27197.phi0WithC5CritPt`: explicit `Fin 21 → R3` enumeration of all 21
  critical points of `phi0WithC5 c₅`.
* `Papers.arxiv_2607_27197.phi0WithC5_criticalPoints_eq`,
  `Papers.arxiv_2607_27197.phi0WithC5_criticalPoints_ncard`,
  `Papers.arxiv_2607_27197.phi0WithC5_hasNondegenerateCriticalPoints`,
  `Papers.arxiv_2607_27197.phi0WithC5_morseIndex_one_ncard`,
  `Papers.arxiv_2607_27197.phi0WithC5_morseIndex_two_ncard`: full classification for all
  `c₅ ∈ (-45 / 256, 0)`.
* `Papers.arxiv_2607_27197.phi0CritPt`, `Papers.arxiv_2607_27197.phi0_criticalPoints_eq`,
  `Papers.arxiv_2607_27197.phi0_criticalPoints_ncard`,
  `Papers.arxiv_2607_27197.phi0_hasNondegenerateCriticalPoints`,
  `Papers.arxiv_2607_27197.phi0_morseIndex_one_ncard`,
  `Papers.arxiv_2607_27197.phi0_morseIndex_two_ncard`: specialization to `Φ₀` with exact
  radical coordinates.
* `Papers.arxiv_2607_27197.rescaledPhi0_criticalPoints_eq`,
  `Papers.arxiv_2607_27197.rescaledPhi0_hasNondegenerateCriticalPoints`,
  `Papers.arxiv_2607_27197.rescaledPhi0_morseIndex_one_ncard`,
  `Papers.arxiv_2607_27197.rescaledPhi0_morseIndex_two_ncard`: transfer to `rescaledPhi0`.

## Source correspondence

* `counterexample.tex` (Section 2, Remark 1 L269–271, Lemma 2
  `\label{lem:Phi0-critical-oints}` L273–293, Remark 2 L296–302, Remark 3 L327–341).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_27197

open TauCeti

/-! ### `D₃ × ℤ₂` Symmetry Reduction to `y = 0` -/

/-- Exact algebraic identity isolating the azimuthal derivative `∂_θ (phi0WithC5 c₅)` in
Cartesian coordinates. -/
theorem phi0WithC5_cross_partial_identity (c₅ : ℝ) (X : R3) :
    X 1 * phi0WithC5Dx c₅ X - X 0 * phi0WithC5Dy c₅ X =
      (45 / 8 : ℝ) * X 1 * (3 * X 0 ^ 2 - X 1 ^ 2) := by
  rw [phi0WithC5Dx_def, phi0WithC5Dy_def]; ring

/-- Every critical point of `phi0WithC5 c₅` lies on one of the three symmetry planes
`y = 0`, `y = √3 x`, or `y = -√3 x`. -/
theorem phi0WithC5_crit_on_three_lines {c₅ : ℝ} {X : R3}
    (hcrit : fderiv ℝ (phi0WithC5 c₅) X = 0) :
    X 1 = 0 ∨ X 1 = Real.sqrt 3 * X 0 ∨ X 1 = -(Real.sqrt 3 * X 0) := by
  rcases (fderiv_phi0WithC5_eq_zero_iff c₅ X).mp hcrit with ⟨hx, hy, _⟩
  have hid := phi0WithC5_cross_partial_identity c₅ X
  rw [hx, hy] at hid
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfac : X 1 * ((Real.sqrt 3 * X 0 - X 1) * (Real.sqrt 3 * X 0 + X 1)) = 0 := by
    linear_combination -(8 / 45 : ℝ) * hid + X 1 * X 0 ^ 2 * hsq
  rcases mul_eq_zero.mp hfac with h1 | h23
  · exact Or.inl h1
  · rcases mul_eq_zero.mp h23 with h2 | h3
    · exact Or.inr (Or.inl (by linarith only [h2]))
    · exact Or.inr (Or.inr (by linarith only [h3]))

private lemma phi0WithC5_differentiable (c₅ : ℝ) : Differentiable ℝ (phi0WithC5 c₅) :=
  fun X ↦ (hasFDerivAt_phi0WithC5 c₅ X).differentiableAt

/-- Every critical point of `phi0WithC5 c₅` is a `2π / 3`-rotation iterate of a critical point
in the symmetry plane `y = 0`. -/
theorem phi0WithC5_crit_exists_rot_yZero {c₅ : ℝ} {X : R3}
    (hcrit : fderiv ℝ (phi0WithC5 c₅) X = 0) :
    ∃ (k : Fin 3) (Y : R3), Y 1 = 0 ∧ fderiv ℝ (phi0WithC5 c₅) Y = 0 ∧
      X = rotTwoPiThird^[k.val] Y := by
  rcases phi0WithC5_crit_on_three_lines hcrit with h0 | h1 | h2
  · exact ⟨0, X, h0, hcrit, rfl⟩
  · refine ⟨2, rotTwoPiThird^[1] X, ?_, ?_, (rotTwoPiThird_iterate_three X).symm⟩
    · simp only [Function.iterate_one, rotTwoPiThird_apply, vec3_apply_one]; linarith only [h1]
    · exact (fderiv_rotTwoPiThird_iterate_eq_zero_iff (phi0WithC5_differentiable c₅)
        (phi0WithC5_comp_rotTwoPiThird c₅) 1 X).2 hcrit
  · refine ⟨1, rotTwoPiThird^[2] X, ?_, ?_, (rotTwoPiThird_iterate_three X).symm⟩
    · have h2eq : rotTwoPiThird^[2] X = rotTwoPiThird.symm X := by
        simpa [Function.iterate_succ_apply'] using (rotTwoPiThird_symm_eq_sq X).symm
      rw [h2eq, rotTwoPiThird_symm_apply, vec3_apply_one]; linarith only [h2]
    · exact (fderiv_rotTwoPiThird_iterate_eq_zero_iff (phi0WithC5_differentiable c₅)
        (phi0WithC5_comp_rotTwoPiThird c₅) 2 X).2 hcrit

/-- On the symmetry plane `y = 0`, the `y`-partial derivative of `phi0WithC5 c₅` vanishes. -/
@[simp] lemma phi0WithC5Dy_vec3_zero (c₅ x z : ℝ) : phi0WithC5Dy c₅ (vec3 x 0 z) = 0 := by
  simp [phi0WithC5Dy_def]

/-- Factored criterion for `∂_x (phi0WithC5 c₅) (x, 0, z) = 0`. -/
lemma phi0WithC5Dx_vec3_zero_iff (c₅ x z : ℝ) :
    phi0WithC5Dx c₅ (vec3 x 0 z) = 0 ↔
      x * (36 * x ^ 2 + 90 * x - 144 * z ^ 2 - 32 * c₅) = 0 := by
  rw [phi0WithC5Dx_def]; simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  constructor <;> intro h <;> linarith only [h]

/-- Factored criterion for `∂_z (phi0WithC5 c₅) (x, 0, z) = 0`. -/
lemma phi0WithC5Dz_vec3_zero_iff (c₅ x z : ℝ) :
    phi0WithC5Dz c₅ (vec3 x 0 z) = 0 ↔ z * (48 * z ^ 2 - 72 * x ^ 2 + 32 * c₅) = 0 := by
  rw [phi0WithC5Dz_def]; simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  constructor <;> intro h <;> linarith only [h]

/-! ### Explicit Critical Point Coordinates for `c₅ ∈ (-45 / 256, 0)` -/

/-- Height `z` of the axial critical points of `phi0WithC5 c₅`. -/
noncomputable def phi0WithC5AxialZ (c₅ : ℝ) : ℝ := Real.sqrt (-(2 / 3 : ℝ) * c₅)

lemma phi0WithC5AxialZ_def (c₅ : ℝ) :
    phi0WithC5AxialZ c₅ = Real.sqrt (-(2 / 3 : ℝ) * c₅) := by unfold phi0WithC5AxialZ; rfl

/-- Outer planar `x`-coordinate on `y = 0` for `phi0WithC5 c₅`. -/
noncomputable def phi0WithC5PlanarOuterX (c₅ : ℝ) : ℝ :=
  -(15 + Real.sqrt (225 + 128 * c₅)) / 12

lemma phi0WithC5PlanarOuterX_def (c₅ : ℝ) :
    phi0WithC5PlanarOuterX c₅ = -(15 + Real.sqrt (225 + 128 * c₅)) / 12 := by
  unfold phi0WithC5PlanarOuterX; rfl

/-- Inner planar `x`-coordinate on `y = 0` for `phi0WithC5 c₅`. -/
noncomputable def phi0WithC5PlanarInnerX (c₅ : ℝ) : ℝ :=
  -(15 - Real.sqrt (225 + 128 * c₅)) / 12

lemma phi0WithC5PlanarInnerX_def (c₅ : ℝ) :
    phi0WithC5PlanarInnerX c₅ = -(15 - Real.sqrt (225 + 128 * c₅)) / 12 := by
  unfold phi0WithC5PlanarInnerX; rfl

/-- Larger off-planar `x`-coordinate on `y = 0` for `phi0WithC5 c₅`. -/
noncomputable def phi0WithC5OffPlanarPlusX (c₅ : ℝ) : ℝ :=
  (15 + Real.sqrt (225 + 1280 * c₅)) / 60

lemma phi0WithC5OffPlanarPlusX_def (c₅ : ℝ) :
    phi0WithC5OffPlanarPlusX c₅ = (15 + Real.sqrt (225 + 1280 * c₅)) / 60 := by
  unfold phi0WithC5OffPlanarPlusX; rfl

/-- Smaller off-planar `x`-coordinate on `y = 0` for `phi0WithC5 c₅`. -/
noncomputable def phi0WithC5OffPlanarMinusX (c₅ : ℝ) : ℝ :=
  (15 - Real.sqrt (225 + 1280 * c₅)) / 60

lemma phi0WithC5OffPlanarMinusX_def (c₅ : ℝ) :
    phi0WithC5OffPlanarMinusX c₅ = (15 - Real.sqrt (225 + 1280 * c₅)) / 60 := by
  unfold phi0WithC5OffPlanarMinusX; rfl

/-- Vertical `z`-coordinate paired with `phi0WithC5OffPlanarPlusX c₅`. -/
noncomputable def phi0WithC5OffPlanarPlusZ (c₅ : ℝ) : ℝ :=
  Real.sqrt ((3 / 2 : ℝ) * phi0WithC5OffPlanarPlusX c₅ ^ 2 - (2 / 3 : ℝ) * c₅)

lemma phi0WithC5OffPlanarPlusZ_def (c₅ : ℝ) :
    phi0WithC5OffPlanarPlusZ c₅ =
      Real.sqrt ((3 / 2 : ℝ) * phi0WithC5OffPlanarPlusX c₅ ^ 2 - (2 / 3 : ℝ) * c₅) := by
  unfold phi0WithC5OffPlanarPlusZ; rfl

/-- Vertical `z`-coordinate paired with `phi0WithC5OffPlanarMinusX c₅`. -/
noncomputable def phi0WithC5OffPlanarMinusZ (c₅ : ℝ) : ℝ :=
  Real.sqrt ((3 / 2 : ℝ) * phi0WithC5OffPlanarMinusX c₅ ^ 2 - (2 / 3 : ℝ) * c₅)

lemma phi0WithC5OffPlanarMinusZ_def (c₅ : ℝ) :
    phi0WithC5OffPlanarMinusZ c₅ =
      Real.sqrt ((3 / 2 : ℝ) * phi0WithC5OffPlanarMinusX c₅ ^ 2 - (2 / 3 : ℝ) * c₅) := by
  unfold phi0WithC5OffPlanarMinusZ; rfl

private lemma axialZ_props {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) :
    0 < phi0WithC5AxialZ c₅ ∧ phi0WithC5AxialZ c₅ ^ 2 = -(2 / 3 : ℝ) * c₅ := by
  rw [phi0WithC5AxialZ_def]
  exact ⟨Real.sqrt_pos.2 (by linarith only [hc₅.2]), Real.sq_sqrt (by linarith only [hc₅.2])⟩

private lemma planar_props {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) :
    0 < 225 + 128 * c₅ ∧ phi0WithC5PlanarOuterX c₅ < -(5 / 4 : ℝ) ∧
      -(5 / 4 : ℝ) < phi0WithC5PlanarInnerX c₅ ∧ phi0WithC5PlanarInnerX c₅ < 0 ∧
      36 * phi0WithC5PlanarOuterX c₅ ^ 2 + 90 * phi0WithC5PlanarOuterX c₅ - 32 * c₅ = 0 ∧
      36 * phi0WithC5PlanarInnerX c₅ ^ 2 + 90 * phi0WithC5PlanarInnerX c₅ - 32 * c₅ = 0 := by
  have hd : 0 < 225 + 128 * c₅ := by linarith only [hc₅.1]
  have hp : 0 < Real.sqrt (225 + 128 * c₅) := Real.sqrt_pos.2 hd
  have hlt : Real.sqrt (225 + 128 * c₅) < 15 :=
    Real.sqrt_lt' (by norm_num) |>.2 (by linarith only [hc₅.2])
  have hsq : Real.sqrt (225 + 128 * c₅) ^ 2 = 225 + 128 * c₅ := Real.sq_sqrt hd.le
  rw [phi0WithC5PlanarOuterX_def, phi0WithC5PlanarInnerX_def]
  exact ⟨hd, by linarith only [hp], by linarith only [hp], by linarith only [hlt],
    by linear_combination (1 / 4 : ℝ) * hsq, by linear_combination (1 / 4 : ℝ) * hsq⟩

private lemma offPlanar_props {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) :
    0 < 225 + 1280 * c₅ ∧ (1 / 4 : ℝ) < phi0WithC5OffPlanarPlusX c₅ ∧
      phi0WithC5OffPlanarPlusX c₅ < (1 / 2 : ℝ) ∧ 0 < phi0WithC5OffPlanarMinusX c₅ ∧
      phi0WithC5OffPlanarMinusX c₅ < (1 / 4 : ℝ) ∧
      180 * phi0WithC5OffPlanarPlusX c₅ ^ 2 - 90 * phi0WithC5OffPlanarPlusX c₅ - 64 * c₅ = 0 ∧
      180 * phi0WithC5OffPlanarMinusX c₅ ^ 2 - 90 * phi0WithC5OffPlanarMinusX c₅ - 64 * c₅ = 0 ∧
      0 < phi0WithC5OffPlanarPlusZ c₅ ∧
      phi0WithC5OffPlanarPlusZ c₅ ^ 2 =
        (3 / 2 : ℝ) * phi0WithC5OffPlanarPlusX c₅ ^ 2 - (2 / 3 : ℝ) * c₅ ∧
      0 < phi0WithC5OffPlanarMinusZ c₅ ∧
      phi0WithC5OffPlanarMinusZ c₅ ^ 2 =
        (3 / 2 : ℝ) * phi0WithC5OffPlanarMinusX c₅ ^ 2 - (2 / 3 : ℝ) * c₅ := by
  have hd : 0 < 225 + 1280 * c₅ := by linarith only [hc₅.1]
  have hp : 0 < Real.sqrt (225 + 1280 * c₅) := Real.sqrt_pos.2 hd
  have hlt : Real.sqrt (225 + 1280 * c₅) < 15 :=
    Real.sqrt_lt' (by norm_num) |>.2 (by linarith only [hc₅.2])
  have hsq : Real.sqrt (225 + 1280 * c₅) ^ 2 = 225 + 1280 * c₅ := Real.sq_sqrt hd.le
  have hc_neg : c₅ < 0 := hc₅.2
  rw [phi0WithC5OffPlanarPlusZ_def, phi0WithC5OffPlanarMinusZ_def,
    phi0WithC5OffPlanarPlusX_def, phi0WithC5OffPlanarMinusX_def]
  exact ⟨hd, by linarith only [hp], by linarith only [hlt], by linarith only [hlt],
    by linarith only [hp], by linear_combination (1 / 20 : ℝ) * hsq,
    by linear_combination (1 / 20 : ℝ) * hsq, Real.sqrt_pos.2 (by nlinarith only [hc_neg]),
    Real.sq_sqrt (by nlinarith only [hc_neg]), Real.sqrt_pos.2 (by nlinarith only [hc_neg]),
    Real.sq_sqrt (by nlinarith only [hc_neg])⟩

/-- Explicit indexing of the 21 critical points of `phi0WithC5 c₅` for `c₅ ∈ (-45 / 256, 0)`:
origin (`0`), axial pair (`1, 2`), outer planar triple (`3..5`), inner planar triple (`6..8`),
outer off-planar sextuple (`9..14`), and inner off-planar sextuple (`15..20`). -/
noncomputable def phi0WithC5CritPt (c₅ : ℝ) (i : Fin 21) : R3 :=
  if i.val = 0 then 0 else if i.val = 1 then vec3 0 0 (phi0WithC5AxialZ c₅)
  else if i.val = 2 then vec3 0 0 (-(phi0WithC5AxialZ c₅))
  else if i.val < 6 then rotTwoPiThird^[i.val - 3] (vec3 (phi0WithC5PlanarOuterX c₅) 0 0)
  else if i.val < 9 then rotTwoPiThird^[i.val - 6] (vec3 (phi0WithC5PlanarInnerX c₅) 0 0)
  else if i.val < 12 then rotTwoPiThird^[i.val - 9]
    (vec3 (phi0WithC5OffPlanarPlusX c₅) 0 (phi0WithC5OffPlanarPlusZ c₅))
  else if i.val < 15 then rotTwoPiThird^[i.val - 12]
    (vec3 (phi0WithC5OffPlanarPlusX c₅) 0 (-(phi0WithC5OffPlanarPlusZ c₅)))
  else if i.val < 18 then rotTwoPiThird^[i.val - 15]
    (vec3 (phi0WithC5OffPlanarMinusX c₅) 0 (phi0WithC5OffPlanarMinusZ c₅))
  else rotTwoPiThird^[i.val - 18]
    (vec3 (phi0WithC5OffPlanarMinusX c₅) 0 (-(phi0WithC5OffPlanarMinusZ c₅)))

lemma phi0WithC5CritPt_def (c₅ : ℝ) (i : Fin 21) :
    phi0WithC5CritPt c₅ i =
      if i.val = 0 then 0 else if i.val = 1 then vec3 0 0 (phi0WithC5AxialZ c₅)
      else if i.val = 2 then vec3 0 0 (-(phi0WithC5AxialZ c₅))
      else if i.val < 6 then rotTwoPiThird^[i.val - 3] (vec3 (phi0WithC5PlanarOuterX c₅) 0 0)
      else if i.val < 9 then rotTwoPiThird^[i.val - 6] (vec3 (phi0WithC5PlanarInnerX c₅) 0 0)
      else if i.val < 12 then rotTwoPiThird^[i.val - 9]
        (vec3 (phi0WithC5OffPlanarPlusX c₅) 0 (phi0WithC5OffPlanarPlusZ c₅))
      else if i.val < 15 then rotTwoPiThird^[i.val - 12]
        (vec3 (phi0WithC5OffPlanarPlusX c₅) 0 (-(phi0WithC5OffPlanarPlusZ c₅)))
      else if i.val < 18 then rotTwoPiThird^[i.val - 15]
        (vec3 (phi0WithC5OffPlanarMinusX c₅) 0 (phi0WithC5OffPlanarMinusZ c₅))
      else rotTwoPiThird^[i.val - 18]
        (vec3 (phi0WithC5OffPlanarMinusX c₅) 0 (-(phi0WithC5OffPlanarMinusZ c₅))) := by
  unfold phi0WithC5CritPt; rfl

@[simp] lemma phi0WithC5CritPt_zero (c₅ : ℝ) : phi0WithC5CritPt c₅ 0 = 0 := by
  simp [phi0WithC5CritPt_def]

@[simp] lemma phi0WithC5CritPt_one (c₅ : ℝ) :
    phi0WithC5CritPt c₅ 1 = vec3 0 0 (phi0WithC5AxialZ c₅) := by
  simp [phi0WithC5CritPt_def]

@[simp] lemma phi0WithC5CritPt_two (c₅ : ℝ) :
    phi0WithC5CritPt c₅ 2 = vec3 0 0 (-(phi0WithC5AxialZ c₅)) := by
  simp [phi0WithC5CritPt_def]

lemma phi0WithC5CritPt_planarOuter (c₅ : ℝ) (k : Fin 3) :
    phi0WithC5CritPt c₅ ⟨3 + k.val, by omega⟩ =
      rotTwoPiThird^[k.val] (vec3 (phi0WithC5PlanarOuterX c₅) 0 0) := by
  fin_cases k <;> simp [phi0WithC5CritPt_def]

lemma phi0WithC5CritPt_planarInner (c₅ : ℝ) (k : Fin 3) :
    phi0WithC5CritPt c₅ ⟨6 + k.val, by omega⟩ =
      rotTwoPiThird^[k.val] (vec3 (phi0WithC5PlanarInnerX c₅) 0 0) := by
  fin_cases k <;> simp [phi0WithC5CritPt_def]

lemma phi0WithC5CritPt_offPlanarPlusPos (c₅ : ℝ) (k : Fin 3) :
    phi0WithC5CritPt c₅ ⟨9 + k.val, by omega⟩ = rotTwoPiThird^[k.val]
      (vec3 (phi0WithC5OffPlanarPlusX c₅) 0 (phi0WithC5OffPlanarPlusZ c₅)) := by
  fin_cases k <;> simp [phi0WithC5CritPt_def]

lemma phi0WithC5CritPt_offPlanarPlusNeg (c₅ : ℝ) (k : Fin 3) :
    phi0WithC5CritPt c₅ ⟨12 + k.val, by omega⟩ = rotTwoPiThird^[k.val]
      (vec3 (phi0WithC5OffPlanarPlusX c₅) 0 (-(phi0WithC5OffPlanarPlusZ c₅))) := by
  fin_cases k <;> simp [phi0WithC5CritPt_def]

lemma phi0WithC5CritPt_offPlanarMinusPos (c₅ : ℝ) (k : Fin 3) :
    phi0WithC5CritPt c₅ ⟨15 + k.val, by omega⟩ = rotTwoPiThird^[k.val]
      (vec3 (phi0WithC5OffPlanarMinusX c₅) 0 (phi0WithC5OffPlanarMinusZ c₅)) := by
  fin_cases k <;> simp [phi0WithC5CritPt_def]

lemma phi0WithC5CritPt_offPlanarMinusNeg (c₅ : ℝ) (k : Fin 3) :
    phi0WithC5CritPt c₅ ⟨18 + k.val, by omega⟩ = rotTwoPiThird^[k.val]
      (vec3 (phi0WithC5OffPlanarMinusX c₅) 0 (-(phi0WithC5OffPlanarMinusZ c₅))) := by
  fin_cases k <;> simp [phi0WithC5CritPt_def]

/-! ### Stratum Decomposition and Pairwise Distinctness -/

private def critStratum (i : Fin 21) : Fin 9 :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2
  else if i.val < 6 then 3 else if i.val < 9 then 4 else if i.val < 12 then 5
  else if i.val < 15 then 6 else if i.val < 18 then 7 else 8

private def critRot (i : Fin 21) : Fin 3 :=
  if h0 : i.val < 3 then 0 else if h1 : i.val < 6 then ⟨i.val - 3, by omega⟩
  else if h2 : i.val < 9 then ⟨i.val - 6, by omega⟩
  else if h3 : i.val < 12 then ⟨i.val - 9, by omega⟩
  else if h4 : i.val < 15 then ⟨i.val - 12, by omega⟩
  else if h5 : i.val < 18 then ⟨i.val - 15, by omega⟩ else ⟨i.val - 18, by omega⟩

private noncomputable def stratumBase (c₅ : ℝ) : Fin 9 → R3
  | 0 => 0
  | 1 => vec3 0 0 (phi0WithC5AxialZ c₅)
  | 2 => vec3 0 0 (-(phi0WithC5AxialZ c₅))
  | 3 => vec3 (phi0WithC5PlanarOuterX c₅) 0 0
  | 4 => vec3 (phi0WithC5PlanarInnerX c₅) 0 0
  | 5 => vec3 (phi0WithC5OffPlanarPlusX c₅) 0 (phi0WithC5OffPlanarPlusZ c₅)
  | 6 => vec3 (phi0WithC5OffPlanarPlusX c₅) 0 (-(phi0WithC5OffPlanarPlusZ c₅))
  | 7 => vec3 (phi0WithC5OffPlanarMinusX c₅) 0 (phi0WithC5OffPlanarMinusZ c₅)
  | 8 => vec3 (phi0WithC5OffPlanarMinusX c₅) 0 (-(phi0WithC5OffPlanarMinusZ c₅))

private lemma phi0WithC5CritPt_eq_stratum (c₅ : ℝ) (i : Fin 21) :
    phi0WithC5CritPt c₅ i = rotTwoPiThird^[(critRot i).val] (stratumBase c₅ (critStratum i)) := by
  fin_cases i <;> rfl

private lemma critStratum_rot_inj :
    ∀ i j : Fin 21, critStratum i = critStratum j → critRot i = critRot j → i = j := by decide

private lemma critRot_eq_zero_of_stratum_lt :
    ∀ i : Fin 21, (critStratum i).val < 3 → critRot i = 0 := by decide

private lemma stratumBase_y_zero (c₅ : ℝ) (s : Fin 9) : stratumBase c₅ s 1 = 0 := by
  fin_cases s <;> simp [stratumBase]

private lemma stratumBase_x_ne_zero {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0)
    {s : Fin 9} (hs : 3 ≤ s.val) : stratumBase c₅ s 0 ≠ 0 := by
  have ⟨_, hro, _, hri2, _, _⟩ := planar_props hc₅
  have ⟨_, hxp, _, hxm, _⟩ := offPlanar_props hc₅
  fin_cases s
  · exact absurd hs (by decide)
  · exact absurd hs (by decide)
  · exact absurd hs (by decide)
  · simp only [stratumBase, vec3_apply_zero]; exact fun h ↦ by linarith only [h, hro]
  · simp only [stratumBase, vec3_apply_zero]; exact fun h ↦ by linarith only [h, hri2]
  · simp only [stratumBase, vec3_apply_zero]; exact fun h ↦ by linarith only [h, hxp]
  · simp only [stratumBase, vec3_apply_zero]; exact fun h ↦ by linarith only [h, hxp]
  · simp only [stratumBase, vec3_apply_zero]; exact fun h ↦ by linarith only [h, hxm]
  · simp only [stratumBase, vec3_apply_zero]; exact fun h ↦ by linarith only [h, hxm]

private noncomputable def zSignTag (z : ℝ) : ℤ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

private noncomputable def rBandTag (z rSq : ℝ) : ℕ :=
  if rSq = 0 then 0 else if z = 0 then (if rSq < 25 / 16 then 1 else 2)
  else (if rSq < (16 : ℝ)⁻¹ then 1 else 2)

private def stratumTag : Fin 9 → ℤ × ℕ
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (-1, 0) | 3 => (0, 2) | 4 => (0, 1)
  | 5 => (1, 2) | 6 => (-1, 2) | 7 => (1, 1) | 8 => (-1, 1)

private lemma stratumTag_inj : Function.Injective stratumTag := by decide

private lemma stratumBase_tag {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) (s : Fin 9) :
    (zSignTag (stratumBase c₅ s 2),
      rBandTag (stratumBase c₅ s 2) (stratumBase c₅ s 0 ^ 2 + stratumBase c₅ s 1 ^ 2)) =
      stratumTag s := by
  have ⟨hza, _⟩ := axialZ_props hc₅
  have ⟨_, hro, hri1, hri2, _, _⟩ := planar_props hc₅
  have ⟨_, hxp, _, hxm1, hxm2, _, _, hzp, _, hzm, _⟩ := offPlanar_props hc₅
  fin_cases s
  · simp [stratumBase, zSignTag, rBandTag, stratumTag]
  · simp [stratumBase, zSignTag, rBandTag, stratumTag, hza]
  · simp [stratumBase, zSignTag, rBandTag, stratumTag, hza.not_gt, hza]
  · have h2 : ¬phi0WithC5PlanarOuterX c₅ ^ 2 < 25 / 16 := by nlinarith only [hro]
    have h1 : phi0WithC5PlanarOuterX c₅ ^ 2 ≠ 0 := by nlinarith only [hro]
    simp [stratumBase, zSignTag, rBandTag, stratumTag, h1, h2]
  · have h1 : phi0WithC5PlanarInnerX c₅ ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith only [hri2])
    have h2 : phi0WithC5PlanarInnerX c₅ ^ 2 < 25 / 16 := by nlinarith only [hri1, hri2]
    simp [stratumBase, zSignTag, rBandTag, stratumTag, h1, h2]
  · have h1 : phi0WithC5OffPlanarPlusX c₅ ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith only [hxp])
    have h2 : ¬phi0WithC5OffPlanarPlusX c₅ ^ 2 < (16 : ℝ)⁻¹ := by nlinarith only [hxp]
    simp [stratumBase, zSignTag, rBandTag, stratumTag, hzp, hzp.ne', h1, h2]
  · have h1 : phi0WithC5OffPlanarPlusX c₅ ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith only [hxp])
    have h2 : ¬phi0WithC5OffPlanarPlusX c₅ ^ 2 < (16 : ℝ)⁻¹ := by nlinarith only [hxp]
    have hzn : ¬0 < -phi0WithC5OffPlanarPlusZ c₅ := by linarith only [hzp]
    simp [stratumBase, zSignTag, rBandTag, stratumTag, hzn, hzp, hzp.ne', h1, h2]
  · have h1 : phi0WithC5OffPlanarMinusX c₅ ^ 2 ≠ 0 := pow_ne_zero 2 hxm1.ne'
    have h2 : phi0WithC5OffPlanarMinusX c₅ ^ 2 < (16 : ℝ)⁻¹ := by nlinarith only [hxm1, hxm2]
    simp [stratumBase, zSignTag, rBandTag, stratumTag, hzm, hzm.ne', h1, h2]
  · have h1 : phi0WithC5OffPlanarMinusX c₅ ^ 2 ≠ 0 := pow_ne_zero 2 hxm1.ne'
    have h2 : phi0WithC5OffPlanarMinusX c₅ ^ 2 < (16 : ℝ)⁻¹ := by nlinarith only [hxm1, hxm2]
    have hzn : ¬0 < -phi0WithC5OffPlanarMinusZ c₅ := by linarith only [hzm]
    simp [stratumBase, zSignTag, rBandTag, stratumTag, hzn, hzm, hzm.ne', h1, h2]

/-- The 21 critical points `phi0WithC5CritPt c₅` are pairwise distinct for every
`c₅ ∈ (-45 / 256, 0)`. -/
theorem phi0WithC5CritPt_injective {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) :
    Function.Injective (phi0WithC5CritPt c₅) := by
  intro i j hij
  rw [phi0WithC5CritPt_eq_stratum, phi0WithC5CritPt_eq_stratum] at hij
  have hr : stratumBase c₅ (critStratum i) 0 ^ 2 + stratumBase c₅ (critStratum i) 1 ^ 2 =
      stratumBase c₅ (critStratum j) 0 ^ 2 + stratumBase c₅ (critStratum j) 1 ^ 2 := by
    have h0 := congrArg (fun v : R3 ↦ v 0 ^ 2 + v 1 ^ 2) hij
    dsimp only at h0; rwa [rotTwoPiThird_iterate_rSq, rotTwoPiThird_iterate_rSq] at h0
  have hz : stratumBase c₅ (critStratum i) 2 = stratumBase c₅ (critStratum j) 2 := by
    have h2 := congrArg (fun v : R3 ↦ v 2) hij
    dsimp only at h2; rwa [rotTwoPiThird_iterate_z, rotTwoPiThird_iterate_z] at h2
  have hs : critStratum i = critStratum j := by
    apply stratumTag_inj; rw [← stratumBase_tag hc₅, ← stratumBase_tag hc₅, hr, hz]
  refine critStratum_rot_inj i j hs ?_
  by_cases hlt : (critStratum i).val < 3
  · rw [critRot_eq_zero_of_stratum_lt i hlt, critRot_eq_zero_of_stratum_lt j (hs ▸ hlt)]
  · have h3 : 3 ≤ (critStratum i).val := by omega
    have hxne := stratumBase_x_ne_zero hc₅ h3
    have heq : vec3 (stratumBase c₅ (critStratum i) 0) 0 (stratumBase c₅ (critStratum i) 2) =
        stratumBase c₅ (critStratum i) := by
      ext a; fin_cases a
      · exact vec3_apply_zero _ _ _
      · exact (vec3_apply_one _ _ _).trans (stratumBase_y_zero c₅ _).symm
      · exact vec3_apply_two _ _ _
    rw [← hs, ← heq] at hij
    exact rotTwoPiThird_orbit_injective hxne hij

/-! ### Verification of Critical Points, Exhaustiveness, Nondegeneracy, and Morse Indices -/

private lemma fderiv_phi0WithC5_reflectZ_iff (c₅ : ℝ) (X : R3) :
    fderiv ℝ (phi0WithC5 c₅) (reflectZ X) = 0 ↔ fderiv ℝ (phi0WithC5 c₅) X = 0 := by
  have hc : phi0WithC5 c₅ ∘ reflectZ.toContinuousLinearEquiv = phi0WithC5 c₅ :=
    funext (phi0WithC5_comp_reflectZ c₅)
  have hL : (fderiv ℝ (reflectZ.toContinuousLinearEquiv : R3 → R3) X).IsInvertible := by
    rw [reflectZ.toContinuousLinearEquiv.fderiv]; exact ⟨reflectZ.toContinuousLinearEquiv, rfl⟩
  have hcomp := TauCeti.fderiv_comp_eq_zero_iff_of_isInvertible
    ((phi0WithC5_differentiable c₅) _) hL
  have hfn : reflectZ X = reflectZ.toContinuousLinearEquiv X := rfl
  rw [hfn, ← hcomp, hc]

private lemma fderiv_vec3_yZero_iff {c₅ x z : ℝ} :
    fderiv ℝ (phi0WithC5 c₅) (vec3 x 0 z) = 0 ↔
      x * (36 * x ^ 2 + 90 * x - 144 * z ^ 2 - 32 * c₅) = 0 ∧
        z * (48 * z ^ 2 - 72 * x ^ 2 + 32 * c₅) = 0 := by
  rw [fderiv_phi0WithC5_eq_zero_iff, phi0WithC5Dx_vec3_zero_iff, phi0WithC5Dz_vec3_zero_iff]
  exact ⟨fun ⟨hx, _, hz⟩ ↦ ⟨hx, hz⟩, fun ⟨hx, hz⟩ ↦ ⟨hx, phi0WithC5Dy_vec3_zero _ _ _, hz⟩⟩

private lemma stratumBase_reflectZ_pairs (c₅ : ℝ) :
    stratumBase c₅ 2 = reflectZ (stratumBase c₅ 1) ∧
      stratumBase c₅ 6 = reflectZ (stratumBase c₅ 5) ∧
      stratumBase c₅ 8 = reflectZ (stratumBase c₅ 7) := by
  simp [stratumBase, reflectZ_apply]

private lemma stratumBase_fderiv_eq_zero {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0)
    (s : Fin 9) : fderiv ℝ (phi0WithC5 c₅) (stratumBase c₅ s) = 0 := by
  have hza := (axialZ_props hc₅).2
  have ⟨_, _, _, _, hro_eq, hri_eq⟩ := planar_props hc₅
  have ⟨_, _, _, _, _, hxp_eq, hxm_eq, _, hzp_sq, _, hzm_sq⟩ := offPlanar_props hc₅
  have ⟨hr2, hr6, hr8⟩ := stratumBase_reflectZ_pairs c₅
  have h1 : fderiv ℝ (phi0WithC5 c₅) (stratumBase c₅ 1) = 0 := by
    change fderiv ℝ (phi0WithC5 c₅) (vec3 0 0 (phi0WithC5AxialZ c₅)) = 0
    rw [fderiv_vec3_yZero_iff]
    exact ⟨by ring, by linear_combination 48 * phi0WithC5AxialZ c₅ * hza⟩
  have h5 : fderiv ℝ (phi0WithC5 c₅) (stratumBase c₅ 5) = 0 := by
    change fderiv ℝ (phi0WithC5 c₅)
      (vec3 (phi0WithC5OffPlanarPlusX c₅) 0 (phi0WithC5OffPlanarPlusZ c₅)) = 0
    rw [fderiv_vec3_yZero_iff]
    exact ⟨by linear_combination -(phi0WithC5OffPlanarPlusX c₅ * (hxp_eq + 144 * hzp_sq)),
      by linear_combination 48 * phi0WithC5OffPlanarPlusZ c₅ * hzp_sq⟩
  have h7 : fderiv ℝ (phi0WithC5 c₅) (stratumBase c₅ 7) = 0 := by
    change fderiv ℝ (phi0WithC5 c₅)
      (vec3 (phi0WithC5OffPlanarMinusX c₅) 0 (phi0WithC5OffPlanarMinusZ c₅)) = 0
    rw [fderiv_vec3_yZero_iff]
    exact ⟨by linear_combination -(phi0WithC5OffPlanarMinusX c₅ * (hxm_eq + 144 * hzm_sq)),
      by linear_combination 48 * phi0WithC5OffPlanarMinusZ c₅ * hzm_sq⟩
  fin_cases s
  · change fderiv ℝ (phi0WithC5 c₅) 0 = 0
    rw [fderiv_phi0WithC5_eq_zero_iff]; simp [phi0WithC5Dx_def, phi0WithC5Dy_def, phi0WithC5Dz_def]
  · exact h1
  · exact hr2 ▸ (fderiv_phi0WithC5_reflectZ_iff c₅ (stratumBase c₅ 1)).2 h1
  · change fderiv ℝ (phi0WithC5 c₅) (vec3 (phi0WithC5PlanarOuterX c₅) 0 0) = 0
    rw [fderiv_vec3_yZero_iff]
    exact ⟨by linear_combination phi0WithC5PlanarOuterX c₅ * hro_eq, by ring⟩
  · change fderiv ℝ (phi0WithC5 c₅) (vec3 (phi0WithC5PlanarInnerX c₅) 0 0) = 0
    rw [fderiv_vec3_yZero_iff]
    exact ⟨by linear_combination phi0WithC5PlanarInnerX c₅ * hri_eq, by ring⟩
  · exact h5
  · exact hr6 ▸ (fderiv_phi0WithC5_reflectZ_iff c₅ (stratumBase c₅ 5)).2 h5
  · exact h7
  · exact hr8 ▸ (fderiv_phi0WithC5_reflectZ_iff c₅ (stratumBase c₅ 7)).2 h7

/-- Every point `phi0WithC5CritPt c₅ i` is a critical point of `phi0WithC5 c₅` for
`c₅ ∈ (-45 / 256, 0)`. -/
theorem phi0WithC5CritPt_fderiv_eq_zero {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0)
    (i : Fin 21) : fderiv ℝ (phi0WithC5 c₅) (phi0WithC5CritPt c₅ i) = 0 := by
  rw [phi0WithC5CritPt_eq_stratum,
    fderiv_rotTwoPiThird_iterate_eq_zero_iff (phi0WithC5_differentiable c₅)
      (phi0WithC5_comp_rotTwoPiThird c₅)]
  exact stratumBase_fderiv_eq_zero hc₅ (critStratum i)

private lemma rotTwoPiThird_iterate_zero (k : ℕ) : rotTwoPiThird^[k] (0 : R3) = 0 := by
  induction k with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, rotTwoPiThird.map_zero]

private lemma rotTwoPiThird_iterate_axial (k : ℕ) (z : ℝ) :
    rotTwoPiThird^[k] (vec3 0 0 z) = vec3 0 0 z := by
  induction k with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, rotTwoPiThird_apply]; simp

/-- For `c₅ ∈ (-45 / 256, 0)`, the critical set of `phi0WithC5 c₅` equals `Set.range
(phi0WithC5CritPt c₅)`. -/
theorem phi0WithC5_criticalPoints_eq {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) :
    {X : R3 | fderiv ℝ (phi0WithC5 c₅) X = 0} = Set.range (phi0WithC5CritPt c₅) := by
  have hza_sq := (axialZ_props hc₅).2
  have hd_p := (planar_props hc₅).1
  have ⟨hd_op, _, _, _, _, _, _, _, hzp_sq, _, hzm_sq⟩ := offPlanar_props hc₅
  ext X
  constructor
  · intro hcrit
    rcases phi0WithC5_crit_exists_rot_yZero hcrit with ⟨k, Y, hY1, hYc, rfl⟩
    have hYvec : Y = vec3 (Y 0) 0 (Y 2) := by
      ext a; fin_cases a
      · exact (vec3_apply_zero _ _ _).symm
      · exact hY1.trans (vec3_apply_one _ _ _).symm
      · exact (vec3_apply_two _ _ _).symm
    rw [hYvec, fderiv_vec3_yZero_iff] at hYc
    rcases hYc with ⟨hx, hz⟩
    by_cases hx0 : Y 0 = 0
    · by_cases hz0 : Y 2 = 0
      · exact ⟨0, by rw [phi0WithC5CritPt_zero, hYvec, hx0, hz0, vec3_zero,
          rotTwoPiThird_iterate_zero]⟩
      · have hz2 : Y 2 ^ 2 = phi0WithC5AxialZ c₅ ^ 2 := by
          have hzfac := (mul_eq_zero.mp hz).resolve_left hz0
          rw [hx0] at hzfac; linarith only [hzfac, hza_sq]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with hzp | hzn
        · exact ⟨1, by rw [phi0WithC5CritPt_one, hYvec, hx0, hzp, rotTwoPiThird_iterate_axial]⟩
        · exact ⟨2, by rw [phi0WithC5CritPt_two, hYvec, hx0, hzn, rotTwoPiThird_iterate_axial]⟩
    · have hxfac := (mul_eq_zero.mp hx).resolve_left hx0
      by_cases hz0 : Y 2 = 0
      · rw [hz0] at hxfac
        have hsq : (12 * Y 0 + 15) ^ 2 = Real.sqrt (225 + 128 * c₅) ^ 2 := by
          have hrsq := Real.sq_sqrt hd_p.le; linear_combination 4 * hxfac - hrsq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hinner | houter
        · refine ⟨⟨6 + k.val, by omega⟩, ?_⟩
          rw [phi0WithC5CritPt_planarInner, hYvec, hz0]
          congr 2; rw [phi0WithC5PlanarInnerX_def]; linarith only [hinner]
        · refine ⟨⟨3 + k.val, by omega⟩, ?_⟩
          rw [phi0WithC5CritPt_planarOuter, hYvec, hz0]
          congr 2; rw [phi0WithC5PlanarOuterX_def]; linarith only [houter]
      · have hzfac := (mul_eq_zero.mp hz).resolve_left hz0
        have hquad : 180 * Y 0 ^ 2 - 90 * Y 0 - 64 * c₅ = 0 := by linarith only [hxfac, hzfac]
        have hsq : (60 * Y 0 - 15) ^ 2 = Real.sqrt (225 + 1280 * c₅) ^ 2 := by
          have hrsq := Real.sq_sqrt hd_op.le; linear_combination 20 * hquad - hrsq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hxp | hxm
        · have hxval : Y 0 = phi0WithC5OffPlanarPlusX c₅ := by
            rw [phi0WithC5OffPlanarPlusX_def]; linarith only [hxp]
          have hzsq : Y 2 ^ 2 = phi0WithC5OffPlanarPlusZ c₅ ^ 2 := by
            rw [hzp_sq, ← hxval]; linarith only [hzfac]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzsq with hzp | hzn
          · exact ⟨⟨9 + k.val, by omega⟩, by
              rw [phi0WithC5CritPt_offPlanarPlusPos, hYvec, hxval, hzp]⟩
          · exact ⟨⟨12 + k.val, by omega⟩, by
              rw [phi0WithC5CritPt_offPlanarPlusNeg, hYvec, hxval, hzn]⟩
        · have hxval : Y 0 = phi0WithC5OffPlanarMinusX c₅ := by
            rw [phi0WithC5OffPlanarMinusX_def]; linarith only [hxm]
          have hzsq : Y 2 ^ 2 = phi0WithC5OffPlanarMinusZ c₅ ^ 2 := by
            rw [hzm_sq, ← hxval]; linarith only [hzfac]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzsq with hzp | hzn
          · exact ⟨⟨15 + k.val, by omega⟩, by
              rw [phi0WithC5CritPt_offPlanarMinusPos, hYvec, hxval, hzp]⟩
          · exact ⟨⟨18 + k.val, by omega⟩, by
              rw [phi0WithC5CritPt_offPlanarMinusNeg, hYvec, hxval, hzn]⟩
  · rintro ⟨i, rfl⟩; exact phi0WithC5CritPt_fderiv_eq_zero hc₅ i

/-- For `c₅ ∈ (-45 / 256, 0)`, the critical set of `phi0WithC5 c₅` is finite. -/
theorem phi0WithC5_criticalPoints_finite {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) :
    {X : R3 | fderiv ℝ (phi0WithC5 c₅) X = 0}.Finite := by
  rw [phi0WithC5_criticalPoints_eq hc₅]; exact Set.finite_range _

/-- For `c₅ ∈ (-45 / 256, 0)`, `phi0WithC5 c₅` has exactly 21 critical points. -/
theorem phi0WithC5_criticalPoints_ncard {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) :
    {X : R3 | fderiv ℝ (phi0WithC5 c₅) X = 0}.ncard = 21 := by
  rw [phi0WithC5_criticalPoints_eq hc₅,
    Set.ncard_range_of_injective (phi0WithC5CritPt_injective hc₅)]
  simp

/-! ### Hessian Nondegeneracy and Morse Index Computations -/

private lemma planar_hessian_entries {c₅ x : ℝ} (heqn : 36 * x ^ 2 + 90 * x - 32 * c₅ = 0) :
    phi0WithC5Hxx c₅ (vec3 x 0 0) = (9 / 8 : ℝ) * x * (4 * x + 5) ∧
      phi0WithC5Hyy c₅ (vec3 x 0 0) = -(135 / 8 : ℝ) * x ∧
      phi0WithC5Hxz (vec3 x 0 0) = 0 ∧
      phi0WithC5Hzz c₅ (vec3 x 0 0) = (9 / 4 : ℝ) * x * (5 - 2 * x) := by
  rw [phi0WithC5Hxx_def, phi0WithC5Hyy_def, phi0WithC5Hxz_def, phi0WithC5Hzz_def]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  exact ⟨by linear_combination (1 / 16 : ℝ) * heqn,
    by linear_combination (1 / 16 : ℝ) * heqn, by ring,
    by linear_combination -(1 / 8 : ℝ) * heqn⟩

private lemma offPlanar_hessian_entries {c₅ x z : ℝ}
    (hx : 180 * x ^ 2 - 90 * x - 64 * c₅ = 0)
    (hz : z ^ 2 = (3 / 2 : ℝ) * x ^ 2 - (2 / 3 : ℝ) * c₅) :
    phi0WithC5Hxx c₅ (vec3 x 0 z) = (9 / 8 : ℝ) * x * (4 * x + 5) ∧
      phi0WithC5Hyy c₅ (vec3 x 0 z) = -(135 / 8 : ℝ) * x ∧
      phi0WithC5Hzz c₅ (vec3 x 0 z) = (9 / 4 : ℝ) * x * (5 - 2 * x) ∧
      phi0WithC5Hxx c₅ (vec3 x 0 z) * phi0WithC5Hzz c₅ (vec3 x 0 z) -
        phi0WithC5Hxz (vec3 x 0 z) ^ 2 =
        (405 / 32 : ℝ) * x ^ 2 * (5 - 2 * x) * (1 - 4 * x) := by
  rw [phi0WithC5Hxx_def, phi0WithC5Hyy_def, phi0WithC5Hxz_def, phi0WithC5Hzz_def]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  have hxx : (1 / 16 : ℝ) * (108 * x ^ 2 + 36 * 0 ^ 2 + 180 * x - 144 * z ^ 2 - 32 * c₅) =
      (9 / 8 : ℝ) * x * (4 * x + 5) := by
    linear_combination -(9 : ℝ) * hz - (1 / 16 : ℝ) * hx
  have hyy : (1 / 16 : ℝ) * (36 * x ^ 2 + 108 * 0 ^ 2 - 180 * x - 144 * z ^ 2 - 32 * c₅) =
      -(135 / 8 : ℝ) * x := by
    linear_combination -(9 : ℝ) * hz - (1 / 16 : ℝ) * hx
  have hzz : (1 / 16 : ℝ) * (288 * z ^ 2 - 144 * (x ^ 2 + 0 ^ 2) + 64 * c₅) =
      (9 / 4 : ℝ) * x * (5 - 2 * x) := by
    linear_combination 18 * hz + (1 / 8 : ℝ) * hx
  refine ⟨hxx, hyy, hzz, ?_⟩
  rw [hxx, hzz]
  have hzalt : z ^ 2 = (3 / 16 : ℝ) * x * (5 - 2 * x) := by
    linear_combination hz + (1 / 96 : ℝ) * hx
  have hxz2 : (-18 * x * z) ^ 2 = (243 / 4 : ℝ) * x ^ 3 * (5 - 2 * x) := by
    linear_combination 324 * x ^ 2 * hzalt
  rw [hxz2]; ring

private lemma nondeg_and_index_of_yZero {c₅ : ℝ} {X : R3} (hY : X 1 = 0)
    (hcrit : fderiv ℝ (phi0WithC5 c₅) X = 0)
    (hxx_ne : phi0WithC5Hxx c₅ X ≠ 0) (hyy_ne : phi0WithC5Hyy c₅ X ≠ 0)
    (hdet_ne : phi0WithC5Hxx c₅ X * phi0WithC5Hzz c₅ X - phi0WithC5Hxz X ^ 2 ≠ 0) (n : ℕ)
    (hn : (if phi0WithC5Hxx c₅ X < 0 then 1 else 0) + (if phi0WithC5Hyy c₅ X < 0 then 1 else 0) +
        (if (phi0WithC5Hxx c₅ X * phi0WithC5Hzz c₅ X - phi0WithC5Hxz X ^ 2) /
          phi0WithC5Hxx c₅ X < 0 then 1 else 0) = n) :
    TauCeti.IsNondegenerateCriticalPoint (phi0WithC5 c₅) X ∧
      TauCeti.morseIndex (phi0WithC5 c₅) X = n := by
  have hcont : ContDiff ℝ 2 (phi0WithC5 c₅) := (phi0WithC5_contDiff c₅).of_le (by simp)
  have hQ := hessianQuadraticForm_phi0WithC5_of_y_zero c₅ hY
  refine ⟨isNondegenerateCriticalPoint_of_hessian_yZero hcont.contDiffAt hcrit
    hxx_ne hyy_ne hdet_ne hQ, ?_⟩
  rw [morseIndex_of_hessian_yZero hxx_ne hQ]; exact hn

private lemma nondeg_and_index_diag_yZero {c₅ : ℝ} {X : R3} (hY : X 1 = 0)
    (hcrit : fderiv ℝ (phi0WithC5 c₅) X = 0) (hxz : phi0WithC5Hxz X = 0)
    (hxx_ne : phi0WithC5Hxx c₅ X ≠ 0) (hyy_ne : phi0WithC5Hyy c₅ X ≠ 0)
    (hzz_ne : phi0WithC5Hzz c₅ X ≠ 0) (n : ℕ)
    (hn : (if phi0WithC5Hxx c₅ X < 0 then 1 else 0) + (if phi0WithC5Hyy c₅ X < 0 then 1 else 0) +
        (if phi0WithC5Hzz c₅ X < 0 then 1 else 0) = n) :
    TauCeti.IsNondegenerateCriticalPoint (phi0WithC5 c₅) X ∧
      TauCeti.morseIndex (phi0WithC5 c₅) X = n := by
  have hdet_ne : phi0WithC5Hxx c₅ X * phi0WithC5Hzz c₅ X - phi0WithC5Hxz X ^ 2 ≠ 0 := by
    rw [hxz, sq, mul_zero, sub_zero]; exact mul_ne_zero hxx_ne hzz_ne
  have hschur : (phi0WithC5Hxx c₅ X * phi0WithC5Hzz c₅ X - phi0WithC5Hxz X ^ 2) /
      phi0WithC5Hxx c₅ X = phi0WithC5Hzz c₅ X := by rw [hxz]; field_simp [hxx_ne]; ring
  refine nondeg_and_index_of_yZero hY hcrit hxx_ne hyy_ne hdet_ne n ?_
  rwa [hschur]

private lemma stratumBase_nondeg_and_index {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0)
    (s : Fin 9) :
    TauCeti.IsNondegenerateCriticalPoint (phi0WithC5 c₅) (stratumBase c₅ s) ∧
      TauCeti.morseIndex (phi0WithC5 c₅) (stratumBase c₅ s) =
        if s.val = 0 ∨ s.val = 3 ∨ 7 ≤ s.val then 1 else 2 := by
  have hc_neg : c₅ < 0 := hc₅.2
  have hcont : ContDiff ℝ 2 (phi0WithC5 c₅) := (phi0WithC5_contDiff c₅).of_le (by simp)
  have h1 : TauCeti.IsNondegenerateCriticalPoint (phi0WithC5 c₅) (stratumBase c₅ 1) ∧
      TauCeti.morseIndex (phi0WithC5 c₅) (stratumBase c₅ 1) = 2 := by
    have hza := (axialZ_props hc₅).2
    have hb : stratumBase c₅ 1 = vec3 0 0 (phi0WithC5AxialZ c₅) := rfl
    have hxx : phi0WithC5Hxx c₅ (stratumBase c₅ 1) = 4 * c₅ := by
      rw [hb, phi0WithC5Hxx_def]; simp; linear_combination -9 * hza
    have hyy : phi0WithC5Hyy c₅ (stratumBase c₅ 1) = 4 * c₅ := by
      rw [hb, phi0WithC5Hyy_def]; simp; linear_combination -9 * hza
    have hzz : phi0WithC5Hzz c₅ (stratumBase c₅ 1) = -8 * c₅ := by
      rw [hb, phi0WithC5Hzz_def]; simp; linear_combination 18 * hza
    have hxz : phi0WithC5Hxz (stratumBase c₅ 1) = 0 := by rw [hb, phi0WithC5Hxz_def]; simp
    have hx : phi0WithC5Hxx c₅ (stratumBase c₅ 1) < 0 := by linarith only [hxx, hc_neg]
    have hy : phi0WithC5Hyy c₅ (stratumBase c₅ 1) < 0 := by linarith only [hyy, hc_neg]
    have hz : 0 < phi0WithC5Hzz c₅ (stratumBase c₅ 1) := by linarith only [hzz, hc_neg]
    exact nondeg_and_index_diag_yZero (stratumBase_y_zero c₅ 1)
      (stratumBase_fderiv_eq_zero hc₅ 1) hxz hx.ne hy.ne hz.ne' 2 (by simp [hx, hy, hz.not_gt])
  have h5 : TauCeti.IsNondegenerateCriticalPoint (phi0WithC5 c₅) (stratumBase c₅ 5) ∧
      TauCeti.morseIndex (phi0WithC5 c₅) (stratumBase c₅ 5) = 2 := by
    have ⟨_, hxp_gt, hxp_lt, _, _, hxp_eq, _, _, hzp_sq, _, _⟩ := offPlanar_props hc₅
    have hb : stratumBase c₅ 5 =
        vec3 (phi0WithC5OffPlanarPlusX c₅) 0 (phi0WithC5OffPlanarPlusZ c₅) := rfl
    rcases offPlanar_hessian_entries hxp_eq hzp_sq with ⟨hxx, hyy, _, hdet⟩
    have hx : 0 < phi0WithC5Hxx c₅ (stratumBase c₅ 5) := by rw [hb, hxx]; nlinarith only [hxp_gt]
    have hy : phi0WithC5Hyy c₅ (stratumBase c₅ 5) < 0 := by rw [hb, hyy]; linarith only [hxp_gt]
    have hdn : phi0WithC5Hxx c₅ (stratumBase c₅ 5) *
        phi0WithC5Hzz c₅ (stratumBase c₅ 5) - phi0WithC5Hxz (stratumBase c₅ 5) ^ 2 < 0 := by
      rw [hb, hdet]
      have h5m : 0 < 5 - 2 * phi0WithC5OffPlanarPlusX c₅ := by linarith only [hxp_lt]
      have hpos : 0 < (405 / 32 : ℝ) * phi0WithC5OffPlanarPlusX c₅ ^ 2 *
          (5 - 2 * phi0WithC5OffPlanarPlusX c₅) := by positivity
      exact mul_neg_of_pos_of_neg hpos (by linarith only [hxp_gt])
    have hs := div_neg_of_neg_of_pos hdn hx
    exact nondeg_and_index_of_yZero (stratumBase_y_zero c₅ 5) (stratumBase_fderiv_eq_zero hc₅ 5)
      hx.ne' hy.ne hdn.ne 2 (by simp [hx.not_gt, hy, hs])
  have h7 : TauCeti.IsNondegenerateCriticalPoint (phi0WithC5 c₅) (stratumBase c₅ 7) ∧
      TauCeti.morseIndex (phi0WithC5 c₅) (stratumBase c₅ 7) = 1 := by
    have ⟨_, _, _, hxm_pos, hxm_lt, _, hxm_eq, _, _, _, hzm_sq⟩ := offPlanar_props hc₅
    have hb : stratumBase c₅ 7 =
        vec3 (phi0WithC5OffPlanarMinusX c₅) 0 (phi0WithC5OffPlanarMinusZ c₅) := rfl
    rcases offPlanar_hessian_entries hxm_eq hzm_sq with ⟨hxx, hyy, _, hdet⟩
    have hx : 0 < phi0WithC5Hxx c₅ (stratumBase c₅ 7) := by rw [hb, hxx]; nlinarith only [hxm_pos]
    have hy : phi0WithC5Hyy c₅ (stratumBase c₅ 7) < 0 := by rw [hb, hyy]; linarith only [hxm_pos]
    have hdp : 0 < phi0WithC5Hxx c₅ (stratumBase c₅ 7) *
        phi0WithC5Hzz c₅ (stratumBase c₅ 7) - phi0WithC5Hxz (stratumBase c₅ 7) ^ 2 := by
      rw [hb, hdet]
      have : 0 < 5 - 2 * phi0WithC5OffPlanarMinusX c₅ := by linarith only [hxm_lt]
      have : 0 < 1 - 4 * phi0WithC5OffPlanarMinusX c₅ := by linarith only [hxm_lt]
      positivity
    have hs := div_pos hdp hx
    exact nondeg_and_index_of_yZero (stratumBase_y_zero c₅ 7) (stratumBase_fderiv_eq_zero hc₅ 7)
      hx.ne' hy.ne hdp.ne' 1 (by simp [hx.not_gt, hy, hs.not_gt])
  have ⟨hr2, hr6, hr8⟩ := stratumBase_reflectZ_pairs c₅
  fin_cases s
  · have hb : stratumBase c₅ 0 = 0 := rfl
    have hxx : phi0WithC5Hxx c₅ (stratumBase c₅ 0) = -2 * c₅ := by
      rw [hb, phi0WithC5Hxx_def]; simp; ring
    have hyy : phi0WithC5Hyy c₅ (stratumBase c₅ 0) = -2 * c₅ := by
      rw [hb, phi0WithC5Hyy_def]; simp; ring
    have hzz : phi0WithC5Hzz c₅ (stratumBase c₅ 0) = 4 * c₅ := by
      rw [hb, phi0WithC5Hzz_def]; simp; ring
    have hxz : phi0WithC5Hxz (stratumBase c₅ 0) = 0 := by rw [hb, phi0WithC5Hxz_def]; simp
    have hx : 0 < phi0WithC5Hxx c₅ (stratumBase c₅ 0) := by linarith only [hxx, hc_neg]
    have hy : 0 < phi0WithC5Hyy c₅ (stratumBase c₅ 0) := by linarith only [hyy, hc_neg]
    have hz : phi0WithC5Hzz c₅ (stratumBase c₅ 0) < 0 := by linarith only [hzz, hc_neg]
    exact nondeg_and_index_diag_yZero (stratumBase_y_zero c₅ 0)
      (stratumBase_fderiv_eq_zero hc₅ 0) hxz hx.ne' hy.ne' hz.ne 1
      (by simp [hx.not_gt, hy.not_gt, hz])
  · exact h1
  · simpa [hr2, isNondegenerateCriticalPoint_reflectZ_iff hcont (phi0WithC5_comp_reflectZ c₅),
      morseIndex_reflectZ (phi0WithC5_comp_reflectZ c₅)] using h1
  · have ⟨_, hro, _, _, hro_eq, _⟩ := planar_props hc₅
    have hb : stratumBase c₅ 3 = vec3 (phi0WithC5PlanarOuterX c₅) 0 0 := rfl
    rcases planar_hessian_entries hro_eq with ⟨hxx, hyy, hxz, hzz⟩
    have hx : 0 < phi0WithC5Hxx c₅ (stratumBase c₅ 3) := by rw [hb, hxx]; nlinarith only [hro]
    have hy : 0 < phi0WithC5Hyy c₅ (stratumBase c₅ 3) := by rw [hb, hyy]; linarith only [hro]
    have hz : phi0WithC5Hzz c₅ (stratumBase c₅ 3) < 0 := by rw [hb, hzz]; nlinarith only [hro]
    exact nondeg_and_index_diag_yZero (stratumBase_y_zero c₅ 3)
      (stratumBase_fderiv_eq_zero hc₅ 3) (by rw [hb, hxz]) hx.ne' hy.ne' hz.ne 1
      (by simp [hx.not_gt, hy.not_gt, hz])
  · have ⟨_, _, hri1, hri2, _, hri_eq⟩ := planar_props hc₅
    have hb : stratumBase c₅ 4 = vec3 (phi0WithC5PlanarInnerX c₅) 0 0 := rfl
    rcases planar_hessian_entries hri_eq with ⟨hxx, hyy, hxz, hzz⟩
    have hx : phi0WithC5Hxx c₅ (stratumBase c₅ 4) < 0 := by
      rw [hb, hxx]; nlinarith only [hri1, hri2]
    have hy : 0 < phi0WithC5Hyy c₅ (stratumBase c₅ 4) := by rw [hb, hyy]; linarith only [hri2]
    have hz : phi0WithC5Hzz c₅ (stratumBase c₅ 4) < 0 := by rw [hb, hzz]; nlinarith only [hri2]
    exact nondeg_and_index_diag_yZero (stratumBase_y_zero c₅ 4)
      (stratumBase_fderiv_eq_zero hc₅ 4) (by rw [hb, hxz]) hx.ne hy.ne' hz.ne 2
      (by simp [hx, hy.not_gt, hz])
  · exact h5
  · simpa [hr6, isNondegenerateCriticalPoint_reflectZ_iff hcont (phi0WithC5_comp_reflectZ c₅),
      morseIndex_reflectZ (phi0WithC5_comp_reflectZ c₅)] using h5
  · exact h7
  · simpa [hr8, isNondegenerateCriticalPoint_reflectZ_iff hcont (phi0WithC5_comp_reflectZ c₅),
      morseIndex_reflectZ (phi0WithC5_comp_reflectZ c₅)] using h7

/-- Every critical point `phi0WithC5CritPt c₅ i` is nondegenerate for `c₅ ∈ (-45 / 256, 0)`. -/
theorem phi0WithC5CritPt_isNondegenerate {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0)
    (i : Fin 21) :
    TauCeti.IsNondegenerateCriticalPoint (phi0WithC5 c₅) (phi0WithC5CritPt c₅ i) := by
  have hcont : ContDiff ℝ 2 (phi0WithC5 c₅) := (phi0WithC5_contDiff c₅).of_le (by simp)
  rw [phi0WithC5CritPt_eq_stratum,
    isNondegenerateCriticalPoint_rotTwoPiThird_iterate hcont (phi0WithC5_comp_rotTwoPiThird c₅)]
  exact (stratumBase_nondeg_and_index hc₅ (critStratum i)).1

/-- All critical points of `phi0WithC5 c₅` are nondegenerate for every `c₅ ∈ (-45 / 256, 0)`. -/
theorem phi0WithC5_hasNondegenerateCriticalPoints {c₅ : ℝ}
    (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) :
    TauCeti.HasNondegenerateCriticalPointsOn (phi0WithC5 c₅) Set.univ := by
  rw [hasNondegenerateCriticalPointsOn_iff]
  intro X _ hcrit
  rcases (phi0WithC5_criticalPoints_eq hc₅).subset hcrit with ⟨i, rfl⟩
  exact phi0WithC5CritPt_isNondegenerate hc₅ i

private lemma critStratum_index_iff :
    ∀ i : Fin 21,
      ((critStratum i).val = 0 ∨ (critStratum i).val = 3 ∨ 7 ≤ (critStratum i).val ↔
        i.val = 0 ∨ (3 ≤ i.val ∧ i.val < 6) ∨ 15 ≤ i.val) := by decide

/-- Exact Morse index of each critical point `phi0WithC5CritPt c₅ i` for
`c₅ ∈ (-45 / 256, 0)`: `1` for the origin, the 3 outer planar points, and the 6 inner
off-planar points; `2` for the 2 axial points, the 3 inner planar points, and the 6 outer
off-planar points. -/
theorem phi0WithC5CritPt_morseIndex {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0)
    (i : Fin 21) :
    TauCeti.morseIndex (phi0WithC5 c₅) (phi0WithC5CritPt c₅ i) =
      if i.val = 0 ∨ (3 ≤ i.val ∧ i.val < 6) ∨ 15 ≤ i.val then 1 else 2 := by
  rw [phi0WithC5CritPt_eq_stratum,
    morseIndex_rotTwoPiThird_iterate (phi0WithC5_comp_rotTwoPiThird c₅),
    (stratumBase_nondeg_and_index hc₅ (critStratum i)).2]
  simp only [critStratum_index_iff i]

private lemma phi0WithC5_morseIndex_ncard_eq {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0)
    (n : ℕ) :
    {X : R3 | fderiv ℝ (phi0WithC5 c₅) X = 0 ∧ TauCeti.morseIndex (phi0WithC5 c₅) X = n}.ncard =
      {i : Fin 21 |
        (if i.val = 0 ∨ (3 ≤ i.val ∧ i.val < 6) ∨ 15 ≤ i.val then 1 else 2) = n}.ncard := by
  have hset :
      {X : R3 | fderiv ℝ (phi0WithC5 c₅) X = 0 ∧ TauCeti.morseIndex (phi0WithC5 c₅) X = n} =
      (phi0WithC5CritPt c₅) '' {i : Fin 21 |
        (if i.val = 0 ∨ (3 ≤ i.val ∧ i.val < 6) ∨ 15 ≤ i.val then 1 else 2) = n} := by
    ext X
    constructor
    · rintro ⟨hcrit, hm⟩
      rcases (phi0WithC5_criticalPoints_eq hc₅).subset hcrit with ⟨i, rfl⟩
      refine ⟨i, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, ← phi0WithC5CritPt_morseIndex hc₅ i]
      exact hm
    · rintro ⟨i, hi, rfl⟩
      rw [Set.mem_ofPred_eq] at hi
      exact ⟨phi0WithC5CritPt_fderiv_eq_zero hc₅ i,
        (phi0WithC5CritPt_morseIndex hc₅ i).trans hi⟩
  rw [hset, Set.ncard_image_of_injective _ (phi0WithC5CritPt_injective hc₅)]

/-- Exactly 10 critical points of `phi0WithC5 c₅` have Morse index `1` for
`c₅ ∈ (-45 / 256, 0)`. -/
theorem phi0WithC5_morseIndex_one_ncard {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) :
    {X : R3 | fderiv ℝ (phi0WithC5 c₅) X = 0 ∧
      TauCeti.morseIndex (phi0WithC5 c₅) X = 1}.ncard = 10 := by
  classical
  rw [phi0WithC5_morseIndex_ncard_eq hc₅ 1, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  decide

/-- Exactly 11 critical points of `phi0WithC5 c₅` have Morse index `2` for
`c₅ ∈ (-45 / 256, 0)`. -/
theorem phi0WithC5_morseIndex_two_ncard {c₅ : ℝ} (hc₅ : c₅ ∈ Set.Ioo (-(45 / 256 : ℝ)) 0) :
    {X : R3 | fderiv ℝ (phi0WithC5 c₅) X = 0 ∧
      TauCeti.morseIndex (phi0WithC5 c₅) X = 2}.ncard = 11 := by
  classical
  rw [phi0WithC5_morseIndex_ncard_eq hc₅ 2, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  decide

/-! ### Exact Radical Specialization to `Φ₀` (`c₅ = -5 / 32`) -/

/-- Exact radical coordinates of the 21 critical points of `phi0`: origin (`0`), axial pair
`(0, 0, ±√15 / 12)`, outer planar triple `(r, 0, 0)` with `r = -(15 + √205) / 12`, inner
planar triple with `r = -(15 - √205) / 12`, outer off-planar sextuple `(1/3, 0, ±√39 / 12)`,
and inner off-planar sextuple `(1/6, 0, ±√21 / 12)`, rotated by `2π / 3`. -/
noncomputable def phi0CritPt (i : Fin 21) : R3 :=
  if i.val = 0 then 0 else if i.val = 1 then vec3 0 0 (Real.sqrt 15 / 12)
  else if i.val = 2 then vec3 0 0 (-(Real.sqrt 15 / 12))
  else if i.val < 6 then rotTwoPiThird^[i.val - 3] (vec3 (-(15 + Real.sqrt 205) / 12) 0 0)
  else if i.val < 9 then rotTwoPiThird^[i.val - 6] (vec3 (-(15 - Real.sqrt 205) / 12) 0 0)
  else if i.val < 12 then rotTwoPiThird^[i.val - 9] (vec3 (1 / 3 : ℝ) 0 (Real.sqrt 39 / 12))
  else if i.val < 15 then rotTwoPiThird^[i.val - 12] (vec3 (1 / 3 : ℝ) 0 (-(Real.sqrt 39 / 12)))
  else if i.val < 18 then rotTwoPiThird^[i.val - 15] (vec3 (1 / 6 : ℝ) 0 (Real.sqrt 21 / 12))
  else rotTwoPiThird^[i.val - 18] (vec3 (1 / 6 : ℝ) 0 (-(Real.sqrt 21 / 12)))

lemma phi0CritPt_def (i : Fin 21) :
    phi0CritPt i =
      if i.val = 0 then 0 else if i.val = 1 then vec3 0 0 (Real.sqrt 15 / 12)
      else if i.val = 2 then vec3 0 0 (-(Real.sqrt 15 / 12))
      else if i.val < 6 then rotTwoPiThird^[i.val - 3] (vec3 (-(15 + Real.sqrt 205) / 12) 0 0)
      else if i.val < 9 then rotTwoPiThird^[i.val - 6] (vec3 (-(15 - Real.sqrt 205) / 12) 0 0)
      else if i.val < 12 then rotTwoPiThird^[i.val - 9] (vec3 (1 / 3 : ℝ) 0 (Real.sqrt 39 / 12))
      else if i.val < 15 then
        rotTwoPiThird^[i.val - 12] (vec3 (1 / 3 : ℝ) 0 (-(Real.sqrt 39 / 12)))
      else if i.val < 18 then rotTwoPiThird^[i.val - 15] (vec3 (1 / 6 : ℝ) 0 (Real.sqrt 21 / 12))
      else rotTwoPiThird^[i.val - 18] (vec3 (1 / 6 : ℝ) 0 (-(Real.sqrt 21 / 12))) := by
  unfold phi0CritPt; rfl

@[simp] lemma phi0CritPt_zero : phi0CritPt 0 = 0 := by simp [phi0CritPt_def]
@[simp] lemma phi0CritPt_one : phi0CritPt 1 = vec3 0 0 (Real.sqrt 15 / 12) := by
  simp [phi0CritPt_def]
@[simp] lemma phi0CritPt_two : phi0CritPt 2 = vec3 0 0 (-(Real.sqrt 15 / 12)) := by
  simp [phi0CritPt_def]

lemma phi0CritPt_planarOuter (k : Fin 3) :
    phi0CritPt ⟨3 + k.val, by omega⟩ =
      rotTwoPiThird^[k.val] (vec3 (-(15 + Real.sqrt 205) / 12) 0 0) := by
  fin_cases k <;> simp [phi0CritPt_def]

lemma phi0CritPt_planarInner (k : Fin 3) :
    phi0CritPt ⟨6 + k.val, by omega⟩ =
      rotTwoPiThird^[k.val] (vec3 (-(15 - Real.sqrt 205) / 12) 0 0) := by
  fin_cases k <;> simp [phi0CritPt_def]

lemma phi0CritPt_offPlanarPlusPos (k : Fin 3) :
    phi0CritPt ⟨9 + k.val, by omega⟩ =
      rotTwoPiThird^[k.val] (vec3 (1 / 3 : ℝ) 0 (Real.sqrt 39 / 12)) := by
  fin_cases k <;> simp [phi0CritPt_def]

lemma phi0CritPt_offPlanarPlusNeg (k : Fin 3) :
    phi0CritPt ⟨12 + k.val, by omega⟩ =
      rotTwoPiThird^[k.val] (vec3 (1 / 3 : ℝ) 0 (-(Real.sqrt 39 / 12))) := by
  fin_cases k <;> simp [phi0CritPt_def]

lemma phi0CritPt_offPlanarMinusPos (k : Fin 3) :
    phi0CritPt ⟨15 + k.val, by omega⟩ =
      rotTwoPiThird^[k.val] (vec3 (1 / 6 : ℝ) 0 (Real.sqrt 21 / 12)) := by
  fin_cases k <;> simp [phi0CritPt_def]

lemma phi0CritPt_offPlanarMinusNeg (k : Fin 3) :
    phi0CritPt ⟨18 + k.val, by omega⟩ =
      rotTwoPiThird^[k.val] (vec3 (1 / 6 : ℝ) 0 (-(Real.sqrt 21 / 12))) := by
  fin_cases k <;> simp [phi0CritPt_def]

private lemma neg_five_thirtytwo_mem : (-(5 / 32 : ℝ)) ∈ Set.Ioo (-(45 / 256 : ℝ)) 0 := by
  constructor <;> norm_num

/-- `phi0CritPt` agrees with `phi0WithC5CritPt (-(5 / 32 : ℝ))`. -/
lemma phi0CritPt_eq_phi0WithC5CritPt : phi0CritPt = phi0WithC5CritPt (-(5 / 32 : ℝ)) := by
  have hz_ax : phi0WithC5AxialZ (-(5 / 32 : ℝ)) = Real.sqrt 15 / 12 := by
    rw [phi0WithC5AxialZ_def, show -(2 / 3 : ℝ) * (-(5 / 32 : ℝ)) = 15 / 12 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hro : phi0WithC5PlanarOuterX (-(5 / 32 : ℝ)) = -(15 + Real.sqrt 205) / 12 := by
    rw [phi0WithC5PlanarOuterX_def]; norm_num
  have hri : phi0WithC5PlanarInnerX (-(5 / 32 : ℝ)) = -(15 - Real.sqrt 205) / 12 := by
    rw [phi0WithC5PlanarInnerX_def]; norm_num
  have h25 : Real.sqrt (225 + 1280 * (-(5 / 32 : ℝ))) = 5 := by
    rw [show 225 + 1280 * (-(5 / 32 : ℝ)) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hxp : phi0WithC5OffPlanarPlusX (-(5 / 32 : ℝ)) = 1 / 3 := by
    rw [phi0WithC5OffPlanarPlusX_def, h25]; norm_num
  have hxm : phi0WithC5OffPlanarMinusX (-(5 / 32 : ℝ)) = 1 / 6 := by
    rw [phi0WithC5OffPlanarMinusX_def, h25]; norm_num
  have hzp : phi0WithC5OffPlanarPlusZ (-(5 / 32 : ℝ)) = Real.sqrt 39 / 12 := by
    rw [phi0WithC5OffPlanarPlusZ_def, hxp, show (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ 2 -
      (2 / 3 : ℝ) * (-(5 / 32 : ℝ)) = 39 / 12 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hzm : phi0WithC5OffPlanarMinusZ (-(5 / 32 : ℝ)) = Real.sqrt 21 / 12 := by
    rw [phi0WithC5OffPlanarMinusZ_def, hxm, show (3 / 2 : ℝ) * (1 / 6 : ℝ) ^ 2 -
      (2 / 3 : ℝ) * (-(5 / 32 : ℝ)) = 21 / 12 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  ext i a
  fin_cases i <;>
    simp only [phi0CritPt_def, phi0WithC5CritPt_def, hz_ax, hro, hri, hxp, hxm, hzp, hzm]

/-- The 21 critical points `phi0CritPt` of `phi0` are pairwise distinct. -/
theorem phi0CritPt_injective : Function.Injective phi0CritPt := by
  rw [phi0CritPt_eq_phi0WithC5CritPt]; exact phi0WithC5CritPt_injective neg_five_thirtytwo_mem

/-- Every `phi0CritPt i` is a critical point of `phi0`. -/
theorem phi0CritPt_fderiv_eq_zero (i : Fin 21) : fderiv ℝ phi0 (phi0CritPt i) = 0 := by
  rw [← phi0WithC5_neg_five_thirtytwo, phi0CritPt_eq_phi0WithC5CritPt]
  exact phi0WithC5CritPt_fderiv_eq_zero neg_five_thirtytwo_mem i

/-- The critical set of `phi0` equals `Set.range phi0CritPt`. -/
theorem phi0_criticalPoints_eq : {X : R3 | fderiv ℝ phi0 X = 0} = Set.range phi0CritPt := by
  rw [← phi0WithC5_neg_five_thirtytwo, phi0CritPt_eq_phi0WithC5CritPt]
  exact phi0WithC5_criticalPoints_eq neg_five_thirtytwo_mem

/-- The critical set of `phi0` is finite. -/
theorem phi0_criticalPoints_finite : {X : R3 | fderiv ℝ phi0 X = 0}.Finite := by
  rw [phi0_criticalPoints_eq]; exact Set.finite_range _

/-- `phi0` has exactly 21 critical points. -/
theorem phi0_criticalPoints_ncard : {X : R3 | fderiv ℝ phi0 X = 0}.ncard = 21 := by
  rw [← phi0WithC5_neg_five_thirtytwo]; exact phi0WithC5_criticalPoints_ncard neg_five_thirtytwo_mem

/-- Each `phi0CritPt i` is a nondegenerate critical point of `phi0`. -/
theorem phi0CritPt_isNondegenerate (i : Fin 21) :
    TauCeti.IsNondegenerateCriticalPoint phi0 (phi0CritPt i) := by
  rw [← phi0WithC5_neg_five_thirtytwo, phi0CritPt_eq_phi0WithC5CritPt]
  exact phi0WithC5CritPt_isNondegenerate neg_five_thirtytwo_mem i

/-- Every critical point of `phi0` is nondegenerate. -/
theorem phi0_hasNondegenerateCriticalPoints :
    TauCeti.HasNondegenerateCriticalPointsOn phi0 Set.univ := by
  rw [← phi0WithC5_neg_five_thirtytwo]
  exact phi0WithC5_hasNondegenerateCriticalPoints neg_five_thirtytwo_mem

/-- Exact Morse index of each critical point `phi0CritPt i` of `phi0`. -/
theorem phi0CritPt_morseIndex (i : Fin 21) :
    TauCeti.morseIndex phi0 (phi0CritPt i) =
      if i.val = 0 ∨ (3 ≤ i.val ∧ i.val < 6) ∨ 15 ≤ i.val then 1 else 2 := by
  rw [← phi0WithC5_neg_five_thirtytwo, phi0CritPt_eq_phi0WithC5CritPt]
  exact phi0WithC5CritPt_morseIndex neg_five_thirtytwo_mem i

/-- Exactly 10 critical points of `phi0` have Morse index `1`. -/
theorem phi0_morseIndex_one_ncard :
    {X : R3 | fderiv ℝ phi0 X = 0 ∧ TauCeti.morseIndex phi0 X = 1}.ncard = 10 := by
  rw [← phi0WithC5_neg_five_thirtytwo]; exact phi0WithC5_morseIndex_one_ncard neg_five_thirtytwo_mem

/-- Exactly 11 critical points of `phi0` have Morse index `2`. -/
theorem phi0_morseIndex_two_ncard :
    {X : R3 | fderiv ℝ phi0 X = 0 ∧ TauCeti.morseIndex phi0 X = 2}.ncard = 11 := by
  rw [← phi0WithC5_neg_five_thirtytwo]; exact phi0WithC5_morseIndex_two_ncard neg_five_thirtytwo_mem

/-! ### Rescaled Limit `rescaledPhi0` for Arbitrary `α > 0, β > 0` -/

private lemma rescaled_const_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < (64 / 1875 : ℝ) * β ^ 4 / α ^ 3 := by positivity

private lemma rescaledPhi0_fderiv_eq_zero_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (X : R3) :
    fderiv ℝ (rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α))) X = 0 ↔
      fderiv ℝ phi0 X = 0 := by
  have hc : (64 / 1875 : ℝ) * β ^ 4 / α ^ 3 ≠ 0 := (rescaled_const_pos hα hβ).ne'
  have hfun : (fun Y ↦ ((64 / 1875 : ℝ) * β ^ 4 / α ^ 3) * phi0 Y) =
      ((64 / 1875 : ℝ) * β ^ 4 / α ^ 3) • phi0 := rfl
  rw [rescaledPhi0_canonical hα.ne', hfun, fderiv_const_smul_field]; simp [hc]

/-- For `α > 0` and `β > 0`, the canonical rescaled limiting potential
`rescaledPhi0 α β (2β / (5α)) (β² / (30α))` has the exact same 21 critical points `phi0CritPt`. -/
theorem rescaledPhi0_criticalPoints_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    {X : R3 | fderiv ℝ (rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α))) X = 0} =
      Set.range phi0CritPt := by
  rw [← phi0_criticalPoints_eq]; ext X; exact rescaledPhi0_fderiv_eq_zero_iff hα hβ X

/-- For `α > 0` and `β > 0`, the canonical `rescaledPhi0` has finite critical set of cardinality
21. -/
theorem rescaledPhi0_criticalPoints_ncard {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    {X : R3 | fderiv ℝ (rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α))) X = 0}.ncard =
      21 := by
  rw [rescaledPhi0_criticalPoints_eq hα hβ, Set.ncard_range_of_injective phi0CritPt_injective]
  simp

/-- For `α > 0` and `β > 0`, every critical point of the canonical `rescaledPhi0` is
nondegenerate. -/
theorem rescaledPhi0_hasNondegenerateCriticalPoints {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    TauCeti.HasNondegenerateCriticalPointsOn
      (rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α))) Set.univ := by
  have hc : (64 / 1875 : ℝ) * β ^ 4 / α ^ 3 ≠ 0 := (rescaled_const_pos hα hβ).ne'
  rw [hasNondegenerateCriticalPointsOn_iff]
  intro X _ hcrit
  have hcrit0 := (rescaledPhi0_fderiv_eq_zero_iff hα hβ X).mp hcrit
  rw [rescaledPhi0_canonical hα.ne', isNondegenerateCriticalPoint_smul_iff hc]
  exact (hasNondegenerateCriticalPointsOn_iff.mp phi0_hasNondegenerateCriticalPoints)
    (Set.mem_univ X) hcrit0

/-- In particular, `0` is a nondegenerate critical point of the canonical `rescaledPhi0`. -/
theorem rescaledPhi0_isNondegenerateCriticalPoint_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    TauCeti.IsNondegenerateCriticalPoint
      (rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α))) 0 := by
  have hc : (64 / 1875 : ℝ) * β ^ 4 / α ^ 3 ≠ 0 := (rescaled_const_pos hα hβ).ne'
  rw [rescaledPhi0_canonical hα.ne', isNondegenerateCriticalPoint_smul_iff hc, ← phi0CritPt_zero]
  exact phi0CritPt_isNondegenerate 0

/-- Positive scaling preserves Morse indices for the canonical `rescaledPhi0`. -/
theorem rescaledPhi0_morseIndex_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (X : R3) :
    TauCeti.morseIndex (rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α))) X =
      TauCeti.morseIndex phi0 X := by
  rw [rescaledPhi0_canonical hα.ne']; exact morseIndex_smul_of_pos (rescaled_const_pos hα hβ) X

private lemma rescaledPhi0_morseIndex_set_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    {X : R3 | fderiv ℝ (rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α))) X = 0 ∧
      TauCeti.morseIndex (rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α))) X = n} =
      {X : R3 | fderiv ℝ phi0 X = 0 ∧ TauCeti.morseIndex phi0 X = n} := by
  ext X
  simp only [Set.mem_ofPred_eq, rescaledPhi0_fderiv_eq_zero_iff hα hβ X,
    rescaledPhi0_morseIndex_eq hα hβ X]

/-- Exactly 10 critical points of the canonical `rescaledPhi0` have Morse index `1`. -/
theorem rescaledPhi0_morseIndex_one_ncard {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    {X : R3 | fderiv ℝ (rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α))) X = 0 ∧
      TauCeti.morseIndex (rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α))) X = 1}.ncard =
      10 := by
  rw [rescaledPhi0_morseIndex_set_eq hα hβ 1]; exact phi0_morseIndex_one_ncard

/-- Exactly 11 critical points of the canonical `rescaledPhi0` have Morse index `2`. -/
theorem rescaledPhi0_morseIndex_two_ncard {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    {X : R3 | fderiv ℝ (rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α))) X = 0 ∧
      TauCeti.morseIndex (rescaledPhi0 α β (2 * β / (5 * α)) (β ^ 2 / (30 * α))) X = 2}.ncard =
      11 := by
  rw [rescaledPhi0_morseIndex_set_eq hα hβ 2]; exact phi0_morseIndex_two_ncard

end Papers.arxiv_2607_27197
