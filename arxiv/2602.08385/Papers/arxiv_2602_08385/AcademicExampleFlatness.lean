module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schrotshamer, Bernd Kolar, Markus
   Schöberl, "Testing Backward-Flatness of Nonlinear Discrete-Time Systems", arXiv:2602.08385,
   https://arxiv.org/abs/2602.08385. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08385.AssociatedSystems
public import Papers.arxiv_2602_08385.AcademicExample

/-!
# Academic Example: Triangular Normal Form, Forward-Flatness, and Backward-Flatness

Formalization of the triangular normal form, forward-flatness
of the associated system, and backward-flatness of the Example 1 plant from
Section 4 of Schrotshamer, Kolar, and Schöberl (`arXiv:2602.08385v1`). All normal-form,
flatness-representation, backward-shift, and joint Algorithm 2 witness results in this module are
proved strictly under standard Lean axioms.

## Main declarations

- **Triangular normal form and flat representations**: `academicTriangularCoords`,
  `academicTriangularCoordsInv`, `academicTriangularCoords_left_inv`,
  `academicTriangularCoords_right_inv`, `academicAssociated_triangular_form`,
  `academicAssociated_triangular_form_printed_sign_false`, `academicAssocOutput`,
  `academicAssocFx`, `academicAssocFu`, `academicAssocForwardRep`,
  `academicExtendedPlant_associated_isForwardFlatAt`, `academicOrigOutput`, `academicOrigFx`,
  `academicOrigFu`, `academicOrigBackwardRep`, `academicExtendedPlant_isBackwardFlatAt`,
  `academicOrigOutput_eq_assocOutput_comp_f`, `academicOrigBackwardRep_associated_φ`,
  `academicOrigBackwardRep_associated_Fx`, `academicOrigBackwardRep_associated_Fu`,
  `academicOrig_backward_shifts`, `academicExtendedPlant_algorithm2_joint_witness`.

## Source correspondence

- `main.tex` (`arXiv:2602.08385v1`, Section 4):
  - `\label{eq:sysEq_ex1_triangular}`, `\label{eq:ex1_y}`: `academicTriangularCoords`,
    `academicAssociated_triangular_form`, `academicAssocForwardRep`, `academicOrigBackwardRep`,
    `academicOrig_backward_shifts`.
  - Theorem 3 / Algorithm 2 Step 3 flat-output and parameterization bridges
    (`y(x, u) = \hat{y}(f(x, u))` and `(academicOrigBackwardRep hc).associated.{φ,Fx,Fu}`):
    `academicOrigOutput_eq_assocOutput_comp_f`, `academicOrigBackwardRep_associated_φ`,
    `academicOrigBackwardRep_associated_Fx`, `academicOrigBackwardRep_associated_Fu`,
    `academicExtendedPlant_algorithm2_joint_witness`.

## Formalization Notes

- In `\label{eq:sysEq_ex1_triangular}` (`main.tex` line 637), the second equation of the
  triangular normal form is printed as
  `\bar z_{2}^{1,+} = -\bar z^1_1(v^1 + \bar z^1_3) - \bar z^1_2`.
  Under `\bar z^1_3 = z^4`, `\bar z^1_2 = z^3 + z^2 z^4`, `\bar z^2_2 = z^1`, `\bar z^1_1 = z^2`
  and `\label{eq:sysEq_ex1_mirrored}`, direct substitution gives
  `z^{3,+} + z^{2,+} z^{4,+} = (z^3 - z^1 v^2 - z^2 v^1) + v^2 z^1 = z^3 - z^2 v^1`, which equals
  `-\bar z^1_1(v^1 + \bar z^1_3) + \bar z^1_2`, so the sign before `\bar z^1_2` is `+` rather
  than `-` (formalized in `academicAssociated_triangular_form`).
- The flat parameterizations `F_x, F_u` of Example 1 have denominators `y^1_{[-1]} + y^1_{[-3]}` and
  `y^1_{[0]} + y^1_{[-2]}` (equivalently `z^4 + v^1`), so they hold around any regular equilibrium
  `(x_0, u_0) = ((c, 0, d, c), (c, 0))` with `c ≠ 0`, rather than at the singular origin `(0, 0)`.
-/

public section
namespace Papers.arxiv_2602_08385
open Filter Function Matrix Set Topology
open scoped ContDiff

private noncomputable def projX (i : Fin 4) : ((Fin 4 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 2 → ℝ))

private noncomputable def projU (j : Fin 2) : ((Fin 4 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) j).comp
    (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 2 → ℝ))

/-! ### 3. Triangular Normal Form, Forward-Flatness, and Backward-Flatness -/

section FlatRepresentations

/-- Straightening state transformation
`(\bar z^1_3, \bar z^1_2, \bar z^2_2, \bar z^1_1) = (z^4, z^3 + z^2 z^4, z^1, z^2)`. -/
def academicTriangularCoords (z : Fin 4 → ℝ) : Fin 4 → ℝ := ![z 3, z 2 + z 1 * z 3, z 0, z 1]

/-- Definitional equality for `academicTriangularCoords`. -/
theorem academicTriangularCoords_def :
    academicTriangularCoords = fun z : Fin 4 → ℝ ↦ ![z 3, z 2 + z 1 * z 3, z 0, z 1] := by
  rfl

/-- Inverse of `academicTriangularCoords`. -/
def academicTriangularCoordsInv (w : Fin 4 → ℝ) : Fin 4 → ℝ := ![w 2, w 3, w 1 - w 3 * w 0, w 0]

/-- Definitional equality for `academicTriangularCoordsInv`. -/
theorem academicTriangularCoordsInv_def :
    academicTriangularCoordsInv =
      fun w : Fin 4 → ℝ ↦ ![w 2, w 3, w 1 - w 3 * w 0, w 0] := by
  rfl

/-- Left inverse identity for `academicTriangularCoords`. -/
theorem academicTriangularCoords_left_inv (z : Fin 4 → ℝ) :
    academicTriangularCoordsInv (academicTriangularCoords z) = z := by
  ext i; fin_cases i <;> simp [academicTriangularCoords, academicTriangularCoordsInv]

/-- Right inverse identity for `academicTriangularCoords`. -/
theorem academicTriangularCoords_right_inv (w : Fin 4 → ℝ) :
    academicTriangularCoords (academicTriangularCoordsInv w) = w := by
  ext i; fin_cases i <;> simp [academicTriangularCoords, academicTriangularCoordsInv]

/-- Triangular normal form of the associated system
`academicExtendedPlant.associated` in `academicTriangularCoords`. -/
theorem academicAssociated_triangular_form (z : Fin 4 → ℝ) (v : Fin 2 → ℝ) :
    let w := academicTriangularCoords z
    academicTriangularCoords (academicExtendedPlant.associated.f z v) =
      ![w 2, -w 3 * (v 0 + w 0) + w 1, v 0, v 1] := by
  ext i
  fin_cases i
  all_goals simp [academicTriangularCoords, academicExtendedPlant_associated_eq.1]
  ring

/-- Forward-flat output `\hat{y}(z) = (z^4, z^3 + z^2 z^4)` of the associated system. -/
def academicAssocOutput (z : Fin 4 → ℝ) : Fin 2 → ℝ := ![z 3, z 2 + z 1 * z 3]

/-- Definitional equality for `academicAssocOutput`. -/
theorem academicAssocOutput_def :
    academicAssocOutput = fun z : Fin 4 → ℝ ↦ ![z 3, z 2 + z 1 * z 3] := by
  rfl

/-- State parameterization `z = F_z(\hat{y}_{[0, R_1 - 1]})` of the associated system with
`R_1 = (3, 2)`. -/
noncomputable def academicAssocFx (w : ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1)) :
    Fin 4 → ℝ :=
  let y0_0 := w ⟨0, 0, by decide⟩
  let y1_0 := w ⟨0, 1, by decide⟩
  let y2_0 := w ⟨0, 2, by decide⟩
  let y0_1 := w ⟨1, 0, by decide⟩
  let y1_1 := w ⟨1, 1, by decide⟩
  let z2 := (y0_1 - y1_1) / (y0_0 + y2_0)
  ![y1_0, z2, y0_1 - z2 * y0_0, y0_0]

/-- Definitional equality for `academicAssocFx`. -/
theorem academicAssocFx_def :
    academicAssocFx =
      fun w : ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1) ↦
        ![w ⟨0, 1, by decide⟩,
          (w ⟨1, 0, by decide⟩ - w ⟨1, 1, by decide⟩) /
            (w ⟨0, 0, by decide⟩ + w ⟨0, 2, by decide⟩),
          w ⟨1, 0, by decide⟩ -
            ((w ⟨1, 0, by decide⟩ - w ⟨1, 1, by decide⟩) /
              (w ⟨0, 0, by decide⟩ + w ⟨0, 2, by decide⟩)) * w ⟨0, 0, by decide⟩,
          w ⟨0, 0, by decide⟩] := by
  rfl

/-- Input parameterization `v = F_v(\hat{y}_{[0, R_1]})` of the associated system with
`R_1 = (3, 2)`. -/
noncomputable def academicAssocFu (w : ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ))) :
    Fin 2 → ℝ :=
  let y1_0 := w ⟨0, 1, by decide⟩
  let y2_0 := w ⟨0, 2, by decide⟩
  let y3_0 := w ⟨0, 3, by decide⟩
  let y1_1 := w ⟨1, 1, by decide⟩
  let y2_1 := w ⟨1, 2, by decide⟩
  ![y2_0, (y1_1 - y2_1) / (y1_0 + y3_0)]

/-- Definitional equality for `academicAssocFu`. -/
theorem academicAssocFu_def :
    academicAssocFu =
      fun w : ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) ↦
        ![w ⟨0, 2, by decide⟩,
          (w ⟨1, 1, by decide⟩ - w ⟨1, 2, by decide⟩) /
            (w ⟨0, 1, by decide⟩ + w ⟨0, 3, by decide⟩)] := by
  rfl

/-- Backward-flat output `y = (u^1, x^3 + x^2 x^4 + u^2(x^1 + u^1))` of the
original system. -/
def academicOrigOutput (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 0, x 2 + x 1 * x 3 + u 1 * (x 0 + u 0)]

/-- Definitional equality for `academicOrigOutput`. -/
theorem academicOrigOutput_def :
    academicOrigOutput =
      fun (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) ↦ ![u 0, x 2 + x 1 * x 3 + u 1 * (x 0 + u 0)] := by
  rfl

/-- State parameterization `x = F_x(y_{[-R_1, -1]})` of the original system with `R_1 = (3, 2)`. -/
noncomputable def academicOrigFx
    (w : ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ -1)) : Fin 4 → ℝ :=
  let ym3_0 := w ⟨0, -3, by decide⟩
  let ym2_0 := w ⟨0, -2, by decide⟩
  let ym1_0 := w ⟨0, -1, by decide⟩
  let ym2_1 := w ⟨1, -2, by decide⟩
  let ym1_1 := w ⟨1, -1, by decide⟩
  let x2 := (ym1_1 - ym2_1) / (ym1_0 + ym3_0)
  ![ym2_0, x2, ym1_1 - x2 * ym1_0, ym1_0]

/-- Definitional equality for `academicOrigFx`. -/
theorem academicOrigFx_def :
    academicOrigFx =
      fun w : ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ -1) ↦
        ![w ⟨0, -2, by decide⟩,
          (w ⟨1, -1, by decide⟩ - w ⟨1, -2, by decide⟩) /
            (w ⟨0, -1, by decide⟩ + w ⟨0, -3, by decide⟩),
          w ⟨1, -1, by decide⟩ -
            ((w ⟨1, -1, by decide⟩ - w ⟨1, -2, by decide⟩) /
              (w ⟨0, -1, by decide⟩ + w ⟨0, -3, by decide⟩)) * w ⟨0, -1, by decide⟩,
          w ⟨0, -1, by decide⟩] := by
  rfl

/-- Input parameterization `u = F_u(y_{[-R_1, 0]})` of the original system with `R_1 = (3, 2)`. -/
noncomputable def academicOrigFu
    (w : ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0) : Fin 2 → ℝ :=
  let ym2_0 := w ⟨0, -2, by decide⟩
  let y0_0 := w ⟨0, 0, by decide⟩
  let ym1_1 := w ⟨1, -1, by decide⟩
  let y0_1 := w ⟨1, 0, by decide⟩
  ![y0_0, (y0_1 - ym1_1) / (y0_0 + ym2_0)]

/-- Definitional equality for `academicOrigFu`. -/
theorem academicOrigFu_def :
    academicOrigFu =
      fun w : ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 ↦
        ![w ⟨0, 0, by decide⟩,
          (w ⟨1, 0, by decide⟩ - w ⟨1, -1, by decide⟩) /
            (w ⟨0, 0, by decide⟩ + w ⟨0, -2, by decide⟩)] := by
  rfl

/-- Regular domain of `academicAssocFx` around equilibrium
`(academicEqState c d, academicEqInput c)`. -/
def academicAssocFxNbhd (c : ℝ) :
    Set (ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1)) :=
  { w | 0 < c * w ⟨0, 0, by decide⟩ ∧ 0 < c * w ⟨0, 1, by decide⟩ ∧
    0 < c * w ⟨0, 2, by decide⟩ }

/-- Definitional equality for `academicAssocFxNbhd`. -/
theorem academicAssocFxNbhd_def (c : ℝ) :
    academicAssocFxNbhd c =
      { w : ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1) |
        0 < c * w ⟨0, 0, by decide⟩ ∧ 0 < c * w ⟨0, 1, by decide⟩ ∧
        0 < c * w ⟨0, 2, by decide⟩ } := by
  rfl

/-- Regular domain of `academicAssocFu` around equilibrium
`(academicEqState c d, academicEqInput c)`. -/
def academicAssocFlatNbhd (c : ℝ) :
    Set (ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ))) :=
  { w | 0 < c * w ⟨0, 0, by decide⟩ ∧ 0 < c * w ⟨0, 1, by decide⟩ ∧
    0 < c * w ⟨0, 2, by decide⟩ ∧ 0 < c * w ⟨0, 3, by decide⟩ }

/-- Definitional equality for `academicAssocFlatNbhd`. -/
theorem academicAssocFlatNbhd_def (c : ℝ) :
    academicAssocFlatNbhd c =
      { w : ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) |
        0 < c * w ⟨0, 0, by decide⟩ ∧ 0 < c * w ⟨0, 1, by decide⟩ ∧
        0 < c * w ⟨0, 2, by decide⟩ ∧ 0 < c * w ⟨0, 3, by decide⟩ } := by
  rfl

/-- Membership characterization for `academicAssocFlatNbhd`. -/
@[simp] theorem mem_academicAssocFlatNbhd_iff (c : ℝ)
    (w : ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ))) :
    w ∈ academicAssocFlatNbhd c ↔
      0 < c * w ⟨0, 0, by decide⟩ ∧ 0 < c * w ⟨0, 1, by decide⟩ ∧
      0 < c * w ⟨0, 2, by decide⟩ ∧ 0 < c * w ⟨0, 3, by decide⟩ := by
  rfl

/-- Regular domain of `academicOrigFx` around equilibrium
`(academicEqState c d, academicEqInput c)`. -/
def academicOrigFxNbhd (c : ℝ) :
    Set (ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ -1)) :=
  { w | 0 < c * w ⟨0, -3, by decide⟩ ∧ 0 < c * w ⟨0, -2, by decide⟩ ∧
    0 < c * w ⟨0, -1, by decide⟩ }

/-- Definitional equality for `academicOrigFxNbhd`. -/
theorem academicOrigFxNbhd_def (c : ℝ) :
    academicOrigFxNbhd c =
      { w : ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ -1) |
        0 < c * w ⟨0, -3, by decide⟩ ∧ 0 < c * w ⟨0, -2, by decide⟩ ∧
        0 < c * w ⟨0, -1, by decide⟩ } := by
  rfl

/-- Regular domain of `academicOrigFu` around equilibrium
`(academicEqState c d, academicEqInput c)`. -/
def academicOrigFlatNbhd (c : ℝ) :
    Set (ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0) :=
  { w | 0 < c * w ⟨0, -3, by decide⟩ ∧ 0 < c * w ⟨0, -2, by decide⟩ ∧
    0 < c * w ⟨0, -1, by decide⟩ ∧ 0 < c * w ⟨0, 0, by decide⟩ }

/-- Definitional equality for `academicOrigFlatNbhd`. -/
theorem academicOrigFlatNbhd_def (c : ℝ) :
    academicOrigFlatNbhd c =
      { w : ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 |
        0 < c * w ⟨0, -3, by decide⟩ ∧ 0 < c * w ⟨0, -2, by decide⟩ ∧
        0 < c * w ⟨0, -1, by decide⟩ ∧ 0 < c * w ⟨0, 0, by decide⟩ } := by
  rfl

/-- Membership characterization for `academicOrigFlatNbhd`. -/
@[simp] theorem mem_academicOrigFlatNbhd_iff (c : ℝ)
    (w : ShiftJet 2 (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0) :
    w ∈ academicOrigFlatNbhd c ↔
      0 < c * w ⟨0, -3, by decide⟩ ∧ 0 < c * w ⟨0, -2, by decide⟩ ∧
      0 < c * w ⟨0, -1, by decide⟩ ∧ 0 < c * w ⟨0, 0, by decide⟩ := by
  rfl

private theorem contDiffOn_shiftCoord {m : ℕ} {A B : Fin m → ℤ}
    (idx : ShiftIndex m A B) (s : Set (ShiftJet m A B)) :
    ContDiffOn ℝ ∞ (fun w : ShiftJet m A B ↦ w idx) s :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := ShiftIndex m A B) (φ := fun _ ↦ ℝ)
    idx).contDiff.contDiffOn

private theorem isOpen_posMulShiftCoord {m : ℕ} {A B : Fin m → ℤ} (c : ℝ)
    (idx : ShiftIndex m A B) :
    IsOpen { w : ShiftJet m A B | 0 < c * w idx } :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_apply idx))

private theorem isOpen_posMulCoord {n : ℕ} (c : ℝ) (i : Fin n) :
    IsOpen { x : Fin n → ℝ | 0 < c * x i } :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_apply i))

/-- Nonzero sum criterion from same-sign scaled positivity `0 < c * a` and `0 < c * b`. -/
theorem add_ne_zero_of_pos_mul {c a b : ℝ} (ha : 0 < c * a) (hb : 0 < c * b) : a + b ≠ 0 := by
  intro h; have hmul : c * (a + b) = 0 := by rw [h, mul_zero]
  linarith

private theorem contDiffOn_shiftRatio {m : ℕ} {A B : Fin m → ℤ} {s : Set (ShiftJet m A B)}
    (n₁ n₂ d₁ d₂ : ShiftIndex m A B) (hden : ∀ w ∈ s, w d₁ + w d₂ ≠ 0) :
    ContDiffOn ℝ ∞ (fun w : ShiftJet m A B ↦ (w n₁ - w n₂) / (w d₁ + w d₂)) s :=
  ((contDiffOn_shiftCoord n₁ s).sub (contDiffOn_shiftCoord n₂ s)).div
    ((contDiffOn_shiftCoord d₁ s).add (contDiffOn_shiftCoord d₂ s)) hden

/-- Smoothness (`C^∞`) of the associated forward-flat output `academicAssocOutput`. -/
theorem contDiff_academicAssocOutput : ContDiff ℝ ∞ academicAssocOutput := by
  rw [contDiff_pi]; intro j
  let pz (i : Fin 4) := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) i
  fin_cases j
  · exact (pz 3).contDiff
  · exact (pz 2).contDiff.add ((pz 1).contDiff.mul (pz 3).contDiff)

/-- Smoothness (`C^∞`) of the original backward-flat output `academicOrigOutput`. -/
theorem contDiff_academicOrigOutput :
    ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦ academicOrigOutput p.1 p.2) := by
  rw [contDiff_pi]; intro j
  fin_cases j
  · exact (projU 0).contDiff
  · exact ((projX 2).contDiff.add ((projX 1).contDiff.mul (projX 3).contDiff)).add
      ((projU 1).contDiff.mul ((projX 0).contDiff.add (projU 0).contDiff))

private theorem isOpen_posMulShiftJet3 {m : ℕ} {A B : Fin m → ℤ} (c : ℝ)
    (i₁ i₂ i₃ : ShiftIndex m A B) :
    IsOpen { w : ShiftJet m A B | 0 < c * w i₁ ∧ 0 < c * w i₂ ∧ 0 < c * w i₃ } :=
  (isOpen_posMulShiftCoord c i₁).inter
    ((isOpen_posMulShiftCoord c i₂).inter (isOpen_posMulShiftCoord c i₃))

private theorem isOpen_posMulShiftJet4 {m : ℕ} {A B : Fin m → ℤ} (c : ℝ)
    (i₁ i₂ i₃ i₄ : ShiftIndex m A B) :
    IsOpen { w : ShiftJet m A B |
      0 < c * w i₁ ∧ 0 < c * w i₂ ∧ 0 < c * w i₃ ∧ 0 < c * w i₄ } :=
  (isOpen_posMulShiftCoord c i₁).inter (isOpen_posMulShiftJet3 c i₂ i₃ i₄)

private theorem sup_zero_fin2 : Finset.univ.sup (0 : Fin 2 → ℕ) = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)

private theorem three_le_sup_32 : 3 ≤ Finset.univ.sup (![3, 2] : Fin 2 → ℕ) :=
  Finset.le_sup (f := (![3, 2] : Fin 2 → ℕ)) (Finset.mem_univ 0)

private theorem academicAssoc_traj_fx_eq {c : ℝ} {z : ℤ → Fin 4 → ℝ} {v η : ℤ → Fin 2 → ℝ}
    {t₀ : ℤ}
    (htraj : IsExtendedTrajectoryOn academicExtendedPlant.associated t₀ (t₀ + 1) z v η)
    (hnbhd : ∀ t, t₀ ≤ t → t ≤ t₀ + 2 → 0 < c * z t 3 ∧ 0 < c * v t 0) :
    let y := fun t ↦ academicAssocOutput (z t)
    trajJet y (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
        (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1) t₀ ∈ academicAssocFxNbhd c ∧
      academicAssocFx
        (trajJet y (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1) t₀) = z t₀ := by
  have htraj' := (Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff
    academicExtendedPlant.associated t₀ (t₀ + 1) z v η).mp htraj
  have hstep0 : z (t₀ + 1) = academicExtendedPlant.associated.f (z t₀) (v t₀) :=
    (htraj' t₀ (le_refl _) (by omega)).2.1
  have hstep1 : z (t₀ + 2) = academicExtendedPlant.associated.f (z (t₀ + 1)) (v (t₀ + 1)) := by
    have h1 := (htraj' (t₀ + 1) (by omega) (le_refl _)).2.1
    have h2 : t₀ + 1 + 1 = t₀ + 2 := by ring
    rwa [h2] at h1
  have hy0 : ∀ s, academicAssocOutput (z s) 0 = z s 3 := fun _ ↦ rfl
  have hy1 : academicAssocOutput (z (t₀ + 1)) 0 = z t₀ 0 := by
    rw [hy0, hstep0, academicExtendedPlant_associated_eq.1]; rfl
  have hy2 : academicAssocOutput (z (t₀ + 2)) 0 = v t₀ 0 := by
    rw [hy0, hstep1]; simp [academicExtendedPlant_associated_eq.1, hstep0]
  have hy1_1 : academicAssocOutput (z (t₀ + 1)) 1 = z t₀ 2 - z t₀ 1 * v t₀ 0 := by
    simp [academicAssocOutput, academicExtendedPlant_associated_eq.1, hstep0]; ring
  have hden : z t₀ 3 + v t₀ 0 ≠ 0 :=
    add_ne_zero_of_pos_mul (hnbhd t₀ (le_refl _) (by omega)).1
      (hnbhd t₀ (le_refl _) (by omega)).2
  have hz1 : (academicAssocOutput (z t₀) 1 - academicAssocOutput (z (t₀ + 1)) 1) /
      (academicAssocOutput (z t₀) 0 + academicAssocOutput (z (t₀ + 2)) 0) = z t₀ 1 := by
    rw [hy0 t₀, hy2, hy1_1]; simp [academicAssocOutput]; field_simp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have hp := (hnbhd t₀ (le_refl _) (by omega)).1
    dsimp only [academicAssocFxNbhd, Set.mem_ofPred_eq]
    rw [trajJet_apply]
    simpa [hy0] using hp
  · have hp := (hnbhd (t₀ + 1) (by omega) (by omega)).1
    dsimp only [academicAssocFxNbhd, Set.mem_ofPred_eq]
    rw [trajJet_apply]
    simpa [hy0] using hp
  · have hp := (hnbhd (t₀ + 2) (by omega) (le_refl _)).1
    dsimp only [academicAssocFxNbhd, Set.mem_ofPred_eq]
    rw [trajJet_apply]
    simpa [hy0] using hp
  · ext i; fin_cases i
    · dsimp [academicAssocFx]
      rw [trajJet_apply]
      simpa using hy1
    · dsimp [academicAssocFx]
      rw [trajJet_apply, trajJet_apply, trajJet_apply, trajJet_apply]
      simpa using hz1
    · dsimp only [academicAssocFx]
      simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.reduceFinMk,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
      simp only [trajJet_apply, add_zero]
      rw [hz1]
      simp [academicAssocOutput]
    · dsimp [academicAssocFx]
      rw [trajJet_apply]
      simpa using hy0 t₀

/-- Explicit forward-flat representation of `academicExtendedPlant.associated` around every
regular equilibrium `(academicEqState c d, academicEqInput c)` with `c ≠ 0`. -/
noncomputable def academicAssocForwardRep {c d : ℝ} (hc : c ≠ 0) :
    FlatRepresentation academicExtendedPlant.associated
      (academicEqState c d) (academicEqInput c) 0 0 0 ![3, 2] where
  stateNbhd := { z : Fin 4 → ℝ | 0 < c * z 3 }; inputNbhd := { v : Fin 2 → ℝ | 0 < c * v 0 }
  extNbhd := Set.univ; fxNbhd := academicAssocFxNbhd c; flatNbhd := academicAssocFlatNbhd c
  isOpen_stateNbhd := isOpen_posMulCoord c 3; isOpen_inputNbhd := isOpen_posMulCoord c 0
  isOpen_extNbhd := isOpen_univ; isOpen_fxNbhd := isOpen_posMulShiftJet3 c _ _ _
  isOpen_flatNbhd := isOpen_posMulShiftJet4 c _ _ _ _
  x₀_mem_stateNbhd := by simpa [academicEqState_def] using mul_self_pos.mpr hc
  u₀_mem_inputNbhd := by simpa [academicEqInput_def] using mul_self_pos.mpr hc
  g_mem_extNbhd := trivial
  nbhd_subset_domain _ _ := by rw [associated_domain, academicExtendedPlant_codomain]; trivial
  φ _ z _ _ := academicAssocOutput z; Fx := academicAssocFx; Fu := academicAssocFu
  contDiffOn_φ := (ContDiff.comp contDiff_academicAssocOutput
    (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))).contDiffOn
  contDiffOn_Fx := by
    rw [contDiffOn_pi]; intro i
    have hz2 := contDiffOn_shiftRatio (s := academicAssocFxNbhd c)
      ⟨1, 0, by decide⟩ ⟨1, 1, by decide⟩ ⟨0, 0, by decide⟩ ⟨0, 2, by decide⟩
      fun _ hw ↦ add_ne_zero_of_pos_mul hw.1 hw.2.2
    fin_cases i <;> [exact contDiffOn_shiftCoord _ _; exact hz2;
      exact (contDiffOn_shiftCoord _ _).sub (hz2.mul (contDiffOn_shiftCoord _ _));
      exact contDiffOn_shiftCoord _ _]
  contDiffOn_Fu := by
    rw [contDiffOn_pi]; intro j
    fin_cases j <;> [exact contDiffOn_shiftCoord _ _;
      exact contDiffOn_shiftRatio (s := academicAssocFlatNbhd c)
        ⟨1, 1, by decide⟩ ⟨1, 2, by decide⟩ ⟨0, 1, by decide⟩ ⟨0, 3, by decide⟩
        fun _ hw ↦ add_ne_zero_of_pos_mul hw.2.1 hw.2.2.2]
  flatNbhd_compat _ hw := by
    refine ⟨⟨?_, ?_, ?_⟩, hw.2.2.1⟩
    · rw [shiftJetProj_apply]; exact hw.1
    · rw [shiftJetProj_apply]; exact hw.2.1
    · rw [shiftJetProj_apply]; exact hw.2.2.1
  Fx_mem_stateNbhd _ hw := hw.1
  eq_consistent := by
    have hcc : 0 < c * c := mul_self_pos.mpr hc
    dsimp only; rw [shiftJetProj_trajJet]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · change 0 < c * trajJet (fun _ ↦ academicAssocOutput (academicEqState c d))
          (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 ⟨0, 0, by decide⟩
      rw [trajJet_apply]; simpa [academicAssocOutput, academicEqState_def] using hcc
    · change 0 < c * trajJet (fun _ ↦ academicAssocOutput (academicEqState c d))
          (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 ⟨0, 1, by decide⟩
      rw [trajJet_apply]; simpa [academicAssocOutput, academicEqState_def] using hcc
    · change 0 < c * trajJet (fun _ ↦ academicAssocOutput (academicEqState c d))
          (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 ⟨0, 2, by decide⟩
      rw [trajJet_apply]; simpa [academicAssocOutput, academicEqState_def] using hcc
    · change 0 < c * trajJet (fun _ ↦ academicAssocOutput (academicEqState c d))
          (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 ⟨0, 3, by decide⟩
      rw [trajJet_apply]; simpa [academicAssocOutput, academicEqState_def] using hcc
    · ext i; fin_cases i <;> simp [academicAssocFx, academicAssocOutput, academicEqState_def]
    · ext j; fin_cases j <;>
        simp [academicAssocFu, academicAssocOutput, academicEqState_def, academicEqInput_def]
  traj_to_flat_Fx t₀ z v η htraj _ hnbhd := by
    have htraj' := (Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff
      academicExtendedPlant.associated _ _ z v η).mp htraj
    have h0 := sup_zero_fin2
    have h3 := three_le_sup_32
    exact academicAssoc_traj_fx_eq
      ((Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff
        academicExtendedPlant.associated t₀ (t₀ + 1) z v η).mpr
        fun s hs1 hs2 ↦ htraj' s (by omega) (by omega))
      (fun t ht1 ht2 ↦ ⟨(hnbhd t (by omega) (by omega)).1, (hnbhd t (by omega) (by omega)).2.1⟩)
  traj_to_flat t₀ z v η htraj hnbhd := by
    have htraj' := (Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff
      academicExtendedPlant.associated _ _ z v η).mp htraj
    have h0 := sup_zero_fin2
    have h3 := three_le_sup_32
    have hfx0 := academicAssoc_traj_fx_eq (t₀ := t₀)
      ((Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff
        academicExtendedPlant.associated t₀ (t₀ + 1) z v η).mpr
        fun s hs1 hs2 ↦ htraj' s (by omega) (by omega))
      (fun t ht1 ht2 ↦ ⟨(hnbhd t (by omega) (by omega)).1, (hnbhd t (by omega) (by omega)).2.1⟩)
    have hfx1 := academicAssoc_traj_fx_eq (t₀ := t₀ + 1)
      ((Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff
        academicExtendedPlant.associated (t₀ + 1) (t₀ + 1 + 1) z v η).mpr
        fun s hs1 hs2 ↦ htraj' s (by omega) (by omega))
      (fun t ht1 ht2 ↦ ⟨(hnbhd t (by omega) (by omega)).1, (hnbhd t (by omega) (by omega)).2.1⟩)
    have hstep0 : z (t₀ + 1) = academicExtendedPlant.associated.f (z t₀) (v t₀) :=
      (htraj' t₀ (by omega) (by omega)).2.1
    have hstep1 : z (t₀ + 2) = academicExtendedPlant.associated.f (z (t₀ + 1)) (v (t₀ + 1)) := by
      have h1 := (htraj' (t₀ + 1) (by omega) (by omega)).2.1
      have h2 : t₀ + 1 + 1 = t₀ + 2 := by ring
      rwa [h2] at h1
    have hy2 : academicAssocOutput (z (t₀ + 2)) 0 = v t₀ 0 := by
      change z (t₀ + 2) 3 = v t₀ 0
      rw [hstep1]; simp [academicExtendedPlant_associated_eq.1, hstep0]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hfx0.2, ?_⟩
    · have hp := hfx0.1.1
      dsimp only [academicAssocFxNbhd, Set.mem_ofPred_eq] at hp
      rw [trajJet_apply] at hp
      change 0 < c * trajJet (fun t ↦ academicAssocOutput (z t))
          (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) t₀ ⟨0, 0, by decide⟩
      rw [trajJet_apply]
      exact hp
    · have hp := hfx0.1.2.1
      dsimp only [academicAssocFxNbhd, Set.mem_ofPred_eq] at hp
      rw [trajJet_apply] at hp
      change 0 < c * trajJet (fun t ↦ academicAssocOutput (z t))
          (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) t₀ ⟨0, 1, by decide⟩
      rw [trajJet_apply]
      exact hp
    · have hp := hfx0.1.2.2
      dsimp only [academicAssocFxNbhd, Set.mem_ofPred_eq] at hp
      rw [trajJet_apply] at hp
      change 0 < c * trajJet (fun t ↦ academicAssocOutput (z t))
          (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) t₀ ⟨0, 2, by decide⟩
      rw [trajJet_apply]
      exact hp
    · change 0 < c * trajJet (fun t ↦ academicAssocOutput (z t))
          (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) t₀ ⟨0, 3, by decide⟩
      rw [trajJet_apply]
      simpa [academicAssocOutput] using (hnbhd (t₀ + 3) (by omega) (by omega)).1
    · ext j; fin_cases j
      · simp [academicAssocFu, hy2]
      · have h11 := congrFun hfx1.2 1
        simp only [academicAssocFx, trajJet_apply, Pi.zero_apply, Int.cast_ofNat_Int, Int.neg_zero,
          add_zero, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h11
        have h2 : t₀ + 1 + 1 = t₀ + 2 := by ring
        have h3' : t₀ + 1 + 2 = t₀ + 3 := by ring
        rw [h2, h3'] at h11
        simp only [academicAssocFu, trajJet_apply, Pi.zero_apply, Int.cast_ofNat_Int, Int.neg_zero,
          Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [h11, hstep0, academicExtendedPlant_associated_eq.1]; rfl
  flat_to_step t₀ y hy _ := by
    have hden1 : y t₀ 0 + y (t₀ + 2) 0 ≠ 0 := add_ne_zero_of_pos_mul
      (by simpa [trajJet_apply] using hy.1) (by simpa [trajJet_apply] using hy.2.2.1)
    have h2 : t₀ + 1 + 1 = t₀ + 2 := by ring
    have h3 : t₀ + 1 + 2 = t₀ + 3 := by ring
    refine ⟨by rw [associated_domain, academicExtendedPlant_codomain]; trivial, ?_, ?_, ?_, trivial⟩
    · ext i; fin_cases i
      · simp [academicAssocFx, academicAssocFu, academicExtendedPlant_associated_eq.1, h2]
      · simp [academicAssocFx, academicAssocFu, academicExtendedPlant_associated_eq.1, h2, h3]
      · rw [academicExtendedPlant_associated_eq.1]
        simp only [academicAssocFx, academicAssocFu, trajJet_apply, Matrix.cons_val_two,
          Matrix.cons_val_one, Matrix.cons_val_zero, Fin.reduceFinMk, add_zero, h2, h3]
        dsimp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
        have h1 : (y t₀ 0 + y (t₀ + 2) 0) * (y t₀ 0 + y (t₀ + 2) 0)⁻¹ = 1 :=
          mul_inv_cancel₀ hden1
        linear_combination (-y (t₀ + 1) 1 + y t₀ 1) * h1
      · simp [academicAssocFx, academicAssocFu, academicExtendedPlant_associated_eq.1]
    · simpa [academicAssocFx, trajJet_apply] using hy.1
    · simpa [academicAssocFu, trajJet_apply] using hy.2.2.1
  flat_to_output t₀ y _ := by
    ext j; fin_cases j <;> simp [academicAssocOutput, academicAssocFx]

/-- State parameterization `Fx` of `academicAssocForwardRep`. -/
@[simp]
theorem academicAssocForwardRep_Fx {c d : ℝ} (hc : c ≠ 0) :
    (academicAssocForwardRep (d := d) hc).Fx = academicAssocFx := by
  rfl

/-- Input parameterization `Fu` of `academicAssocForwardRep`. -/
@[simp]
theorem academicAssocForwardRep_Fu {c d : ℝ} (hc : c ≠ 0) :
    (academicAssocForwardRep (d := d) hc).Fu = academicAssocFu := by
  rfl

/-- Flat-jet neighborhood `flatNbhd` of `academicAssocForwardRep`. -/
@[simp]
theorem academicAssocForwardRep_flatNbhd {c d : ℝ} (hc : c ≠ 0) :
    (academicAssocForwardRep (d := d) hc).flatNbhd = academicAssocFlatNbhd c := by
  rfl

/-- Flat-output map `φ` of `academicAssocForwardRep`. -/
@[simp]
theorem academicAssocForwardRep_φ {c d : ℝ} (hc : c ≠ 0) :
    (academicAssocForwardRep (d := d) hc).φ = fun _ z _ _ ↦ academicAssocOutput z := by
  rfl

/-- The associated system `academicExtendedPlant.associated` is forward-flat around every
regular equilibrium `(academicEqState c d, academicEqInput c)` with `c ≠ 0`. -/
theorem academicExtendedPlant_associated_isForwardFlatAt {c d : ℝ} (hc : c ≠ 0) :
    IsForwardFlatAt academicExtendedPlant.associated (academicEqState c d) (academicEqInput c) := by
  rw [isForwardFlatAt_iff]
  exact ⟨0, ![3, 2], ⟨academicAssocForwardRep hc⟩⟩

private theorem academicOrig_traj_fx_eq {c : ℝ} {x : ℤ → Fin 4 → ℝ} {u ζ : ℤ → Fin 2 → ℝ}
    {t₀ : ℤ}
    (htraj : IsExtendedTrajectoryOn academicExtendedPlant (t₀ - 3) (t₀ - 1) x u ζ)
    (hx₀ : 0 < c * x t₀ 3)
    (hnbhd : ∀ t, t₀ - 3 ≤ t → t ≤ t₀ - 1 → (0 < c * x t 0 ∧ 0 < c * x t 3) ∧ 0 < c * u t 0) :
    let y := fun t ↦ academicOrigOutput (x t) (u t)
    trajJet y (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ -1) t₀ ∈
        academicOrigFxNbhd c ∧
      academicOrigFx
        (trajJet y (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ -1) t₀) = x t₀ := by
  have htraj' := (Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff
    academicExtendedPlant (t₀ - 3) (t₀ - 1) x u ζ).mp htraj
  have hx_eq : ∀ s, t₀ - 2 ≤ s → s ≤ t₀ →
      x s 0 = x (s - 1) 3 ∧ x s 1 = u (s - 1) 1 ∧
      x s 2 = x (s - 1) 2 + x (s - 1) 1 * x (s - 1) 3 + x (s - 1) 0 * u (s - 1) 1 ∧
      x s 3 = u (s - 1) 0 := fun s hs1 hs2 ↦ by
    have hs := (htraj' (s - 1) (by omega) (by omega)).2.1
    rw [sub_add_cancel, academicExtendedPlant_f, academicF_apply] at hs
    exact ⟨congrFun hs 0, congrFun hs 1, congrFun hs 2, congrFun hs 3⟩
  have hy_m1 : ∀ s, t₀ - 2 ≤ s → s ≤ t₀ →
      academicOrigOutput (x (s - 1)) (u (s - 1)) 0 = x s 3 := fun s hs1 hs2 ↦
    (hx_eq s hs1 hs2).2.2.2.symm
  have hy_m2 : ∀ s, t₀ - 1 ≤ s → s ≤ t₀ →
      academicOrigOutput (x (s - 2)) (u (s - 2)) 0 = x s 0 := fun s hs1 hs2 ↦ by
    have h2 : s - 2 = (s - 1) - 1 := by ring
    rw [h2, hy_m1 (s - 1) (by omega) (by omega), (hx_eq s (by omega) hs2).1]
  have hy1_m1 : ∀ s, t₀ - 1 ≤ s → s ≤ t₀ →
      academicOrigOutput (x (s - 1)) (u (s - 1)) 1 = x s 2 + x s 1 * x s 3 := fun s hs1 hs2 ↦ by
    obtain ⟨_, hs1', hs2', hs3'⟩ := hx_eq s (by omega) hs2
    simp [academicOrigOutput, hs1', hs2', hs3']; ring
  have hy1_m2 : academicOrigOutput (x (t₀ - 2)) (u (t₀ - 2)) 1 =
      x t₀ 2 - x t₀ 1 * x (t₀ - 1) 0 := by
    have h2 : t₀ - 2 = (t₀ - 1) - 1 := by ring
    rw [h2, hy1_m1 (t₀ - 1) (by omega) (by omega)]
    obtain ⟨_, hs1', hs2', _⟩ := hx_eq t₀ (by omega) (le_refl _)
    rw [hs1', hs2']; ring
  have hpos : ∀ s, t₀ - 3 ≤ s → s ≤ t₀ - 1 → 0 < c * academicOrigOutput (x s) (u s) 0 :=
    fun s hs1 hs2 ↦ (hnbhd s hs1 hs2).2
  have hm : ∀ s k : ℤ, s + -k = s - k := fun s k ↦ (sub_eq_add_neg s k).symm
  have h3 : t₀ - 3 = (t₀ - 1) - 2 := by ring
  have hden : x t₀ 3 + x (t₀ - 1) 0 ≠ 0 :=
    add_ne_zero_of_pos_mul hx₀ (hnbhd (t₀ - 1) (by omega) (by omega)).1.1
  have hx1_eq : (academicOrigOutput (x (t₀ - 1)) (u (t₀ - 1)) 1 -
      academicOrigOutput (x (t₀ - 2)) (u (t₀ - 2)) 1) /
      (academicOrigOutput (x (t₀ - 1)) (u (t₀ - 1)) 0 +
        academicOrigOutput (x (t₀ - 3)) (u (t₀ - 3)) 0) = x t₀ 1 := by
    rw [h3, hy1_m1 t₀ (by omega) (le_refl _), hy1_m2,
      hy_m1 t₀ (by omega) (le_refl _), hy_m2 (t₀ - 1) (by omega) (by omega)]
    field_simp; ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have hp := hpos (t₀ - 3) (by omega) (by omega)
    dsimp only [academicOrigFxNbhd, Set.mem_ofPred_eq]
    rw [trajJet_apply]
    simpa [hm] using hp
  · have hp := hpos (t₀ - 2) (by omega) (by omega)
    dsimp only [academicOrigFxNbhd, Set.mem_ofPred_eq]
    rw [trajJet_apply]
    simpa [hm] using hp
  · have hp := hpos (t₀ - 1) (by omega) (by omega)
    dsimp only [academicOrigFxNbhd, Set.mem_ofPred_eq]
    rw [trajJet_apply]
    simpa [hm] using hp
  · ext i; fin_cases i
    · dsimp [academicOrigFx]
      rw [trajJet_apply]
      simpa [hm] using hy_m2 t₀ (by omega) (le_refl _)
    · dsimp [academicOrigFx]
      rw [trajJet_apply, trajJet_apply, trajJet_apply, trajJet_apply]
      simpa [hm] using hx1_eq
    · dsimp only [academicOrigFx]
      simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.reduceFinMk,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
      simp only [trajJet_apply, hm]
      have hy1' := hy1_m1 t₀ (by omega) (le_refl _)
      have hy0' := hy_m1 t₀ (by omega) (le_refl _)
      rw [hx1_eq, hy1', hy0']
      ring
    · dsimp [academicOrigFx]
      rw [trajJet_apply]
      simpa [hm] using hy_m1 t₀ (by omega) (le_refl _)

/-- Explicit backward-flat representation of `academicExtendedPlant` around any regular
equilibrium `(academicEqState c d, academicEqInput c)` with `c ≠ 0`, using the backward-flat
output `y = (u^1, x^3 + x^2 x^4 + u^2(x^1 + u^1))`. -/
noncomputable def academicOrigBackwardRep {c d : ℝ} (hc : c ≠ 0) :
    FlatRepresentation academicExtendedPlant
      (academicEqState c d) (academicEqInput c) 0 0 ![3, 2] 0 where
  stateNbhd := { x : Fin 4 → ℝ | 0 < c * x 0 ∧ 0 < c * x 3 }
  inputNbhd := { u : Fin 2 → ℝ | 0 < c * u 0 }
  extNbhd := Set.univ; fxNbhd := academicOrigFxNbhd c; flatNbhd := academicOrigFlatNbhd c
  isOpen_stateNbhd := (isOpen_posMulCoord c 0).inter (isOpen_posMulCoord c 3)
  isOpen_inputNbhd := isOpen_posMulCoord c 0; isOpen_extNbhd := isOpen_univ
  isOpen_fxNbhd := isOpen_posMulShiftJet3 c _ _ _
  isOpen_flatNbhd := isOpen_posMulShiftJet4 c _ _ _ _
  x₀_mem_stateNbhd := ⟨by simpa [academicEqState_def] using mul_self_pos.mpr hc,
    by simpa [academicEqState_def] using mul_self_pos.mpr hc⟩
  u₀_mem_inputNbhd := by simpa [academicEqInput_def] using mul_self_pos.mpr hc
  g_mem_extNbhd := trivial
  nbhd_subset_domain _ _ := by rw [academicExtendedPlant_domain]; trivial
  φ _ x u _ := academicOrigOutput x u; Fx := academicOrigFx; Fu := academicOrigFu
  contDiffOn_φ := (contDiff_academicOrigOutput.comp (contDiff_fst.comp contDiff_snd)).contDiffOn
  contDiffOn_Fx := by
    rw [contDiffOn_pi]; intro i
    have hx2 := contDiffOn_shiftRatio (s := academicOrigFxNbhd c)
      ⟨1, -1, by decide⟩ ⟨1, -2, by decide⟩ ⟨0, -1, by decide⟩ ⟨0, -3, by decide⟩
      fun _ hw ↦ add_ne_zero_of_pos_mul hw.2.2 hw.1
    fin_cases i <;> [exact contDiffOn_shiftCoord _ _; exact hx2;
      exact (contDiffOn_shiftCoord _ _).sub (hx2.mul (contDiffOn_shiftCoord _ _));
      exact contDiffOn_shiftCoord _ _]
  contDiffOn_Fu := by
    rw [contDiffOn_pi]; intro j
    fin_cases j <;> [exact contDiffOn_shiftCoord _ _;
      exact contDiffOn_shiftRatio (s := academicOrigFlatNbhd c)
        ⟨1, 0, by decide⟩ ⟨1, -1, by decide⟩ ⟨0, 0, by decide⟩ ⟨0, -2, by decide⟩
        fun _ hw ↦ add_ne_zero_of_pos_mul hw.2.2.2 hw.2.1]
  flatNbhd_compat _ hw := by
    refine ⟨⟨?_, ?_, ?_⟩, hw.2.2.2⟩
    · rw [shiftJetProj_apply]; exact hw.1
    · rw [shiftJetProj_apply]; exact hw.2.1
    · rw [shiftJetProj_apply]; exact hw.2.2.1
  Fx_mem_stateNbhd _ hw := ⟨hw.2.1, hw.2.2⟩
  eq_consistent := by
    have hcc : 0 < c * c := mul_self_pos.mpr hc
    dsimp only; rw [shiftJetProj_trajJet]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · change 0 < c * trajJet (fun _ ↦ academicOrigOutput (academicEqState c d) (academicEqInput c))
          (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 0 ⟨0, -3, by decide⟩
      rw [trajJet_apply]; simpa [academicOrigOutput, academicEqInput_def] using hcc
    · change 0 < c * trajJet (fun _ ↦ academicOrigOutput (academicEqState c d) (academicEqInput c))
          (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 0 ⟨0, -2, by decide⟩
      rw [trajJet_apply]; simpa [academicOrigOutput, academicEqInput_def] using hcc
    · change 0 < c * trajJet (fun _ ↦ academicOrigOutput (academicEqState c d) (academicEqInput c))
          (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 0 ⟨0, -1, by decide⟩
      rw [trajJet_apply]; simpa [academicOrigOutput, academicEqInput_def] using hcc
    · change 0 < c * trajJet (fun _ ↦ academicOrigOutput (academicEqState c d) (academicEqInput c))
          (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 0 ⟨0, 0, by decide⟩
      rw [trajJet_apply]; simpa [academicOrigOutput, academicEqInput_def] using hcc
    · ext i; fin_cases i <;>
        simp [academicOrigFx, academicOrigOutput, academicEqState_def, academicEqInput_def]
    · ext j; fin_cases j <;>
        simp [academicOrigFu, academicOrigOutput, academicEqState_def, academicEqInput_def]
  traj_to_flat_Fx t₀ x u ζ htraj hx₀ hnbhd := by
    have htraj' := (Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff
      academicExtendedPlant _ _ x u ζ).mp htraj
    have h0 := sup_zero_fin2
    have h3 := three_le_sup_32
    have hres := academicOrig_traj_fx_eq
      ((Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff
        academicExtendedPlant (t₀ - 3) (t₀ - 1) x u ζ).mpr
        fun s hs1 hs2 ↦ htraj' s (by omega) (by omega))
      hx₀.2
      (fun t ht1 ht2 ↦ ⟨(hnbhd t (by omega) (by omega)).1, (hnbhd t (by omega) (by omega)).2.1⟩)
    have hsub : (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1) = (fun _ ↦ -1) := by
      ext j; simp
    simpa [hsub] using hres
  traj_to_flat t₀ x u ζ htraj hnbhd := by
    have htraj' := (Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff
      academicExtendedPlant _ _ x u ζ).mp htraj
    have h0 := sup_zero_fin2
    have h3 := three_le_sup_32
    have hx₀ := hnbhd t₀ (by omega) (by omega)
    have hfx := academicOrig_traj_fx_eq
      ((Dynamics.DiscreteTime.isExtendedTrajectoryOn_iff
        academicExtendedPlant (t₀ - 3) (t₀ - 1) x u ζ).mpr
        fun s hs1 hs2 ↦ htraj' s (by omega) (by omega))
      hx₀.1.2
      (fun t ht1 ht2 ↦ ⟨(hnbhd t (by omega) (by omega)).1, (hnbhd t (by omega) (by omega)).2.1⟩)
    have hs1 := (htraj' (t₀ - 1) (by omega) (by omega)).2.1
    rw [sub_add_cancel, academicExtendedPlant_f, academicF_apply] at hs1
    have hs2 := (htraj' (t₀ - 2) (by omega) (by omega)).2.1
    have h21 : t₀ - 2 + 1 = t₀ - 1 := by ring
    rw [h21, academicExtendedPlant_f, academicF_apply] at hs2
    have hm1 : x t₀ 3 = u (t₀ - 1) 0 := congrFun hs1 3
    have hm2 : x t₀ 0 = u (t₀ - 2) 0 := (congrFun hs1 0).trans (congrFun hs2 3)
    have hy1_m1 : academicOrigOutput (x (t₀ - 1)) (u (t₀ - 1)) 1 =
        x t₀ 2 + x t₀ 1 * x t₀ 3 := by
      have h1' := congrFun hs1 1
      have h2' := congrFun hs1 2; have h3' := congrFun hs1 3
      rw [h1', h2', h3']
      simp [academicOrigOutput]; ring
    have hden : u t₀ 0 + x t₀ 0 ≠ 0 := add_ne_zero_of_pos_mul hx₀.2.1 hx₀.1.1
    have hm : ∀ s k : ℤ, s + -k = s - k := fun s k ↦ (sub_eq_add_neg s k).symm
    have hsub : (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1) = (fun _ ↦ -1) := by
      ext j; simp
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · have hp := hfx.1.1
      dsimp only [academicOrigFxNbhd, Set.mem_ofPred_eq] at hp
      rw [trajJet_apply] at hp
      change 0 < c * trajJet (fun t ↦ academicOrigOutput (x t) (u t))
          (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ)) t₀ ⟨0, -3, by decide⟩
      rw [trajJet_apply]
      exact hp
    · have hp := hfx.1.2.1
      dsimp only [academicOrigFxNbhd, Set.mem_ofPred_eq] at hp
      rw [trajJet_apply] at hp
      change 0 < c * trajJet (fun t ↦ academicOrigOutput (x t) (u t))
          (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ)) t₀ ⟨0, -2, by decide⟩
      rw [trajJet_apply]
      exact hp
    · have hp := hfx.1.2.2
      dsimp only [academicOrigFxNbhd, Set.mem_ofPred_eq] at hp
      rw [trajJet_apply] at hp
      change 0 < c * trajJet (fun t ↦ academicOrigOutput (x t) (u t))
          (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
          (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ)) t₀ ⟨0, -1, by decide⟩
      rw [trajJet_apply]
      exact hp
    · change 0 < c * trajJet (fun t ↦ academicOrigOutput (x t) (u t))
          (fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ)) 0 t₀ ⟨0, 0, by decide⟩
      rw [trajJet_apply]
      simpa [academicOrigOutput] using hx₀.2.1
    · simpa [hsub] using hfx.2
    · ext j; fin_cases j
      · simp [academicOrigFu, academicOrigOutput]
      · simp only [academicOrigFu, trajJet_apply, hm, Pi.zero_apply, Int.cast_ofNat_Int,
          Fin.mk_one, Fin.isValue, add_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
        change (academicOrigOutput (x t₀) (u t₀) 1 -
            academicOrigOutput (x (t₀ - 1)) (u (t₀ - 1)) 1) /
          (academicOrigOutput (x t₀) (u t₀) 0 + academicOrigOutput (x (t₀ - 2)) (u (t₀ - 2)) 0) =
          u t₀ 1
        rw [hy1_m1]; simp [academicOrigOutput, ← hm2]; field_simp; ring
  flat_to_step t₀ y hy _ := by
    have hm : ∀ s k : ℤ, s + -k = s - k := fun s k ↦ (sub_eq_add_neg s k).symm
    have hden2 : y t₀ 0 + y (t₀ - 2) 0 ≠ 0 := add_ne_zero_of_pos_mul
      (by simpa [trajJet_apply] using hy.2.2.2) (by simpa [trajJet_apply, hm] using hy.2.1)
    have h1m1 : t₀ + 1 - 1 = t₀ := by ring
    have h1m2 : t₀ + 1 - 2 = t₀ - 1 := by ring
    have h1m3 : t₀ + 1 - 3 = t₀ - 2 := by ring
    refine ⟨by rw [academicExtendedPlant_domain]; trivial, ?_, ⟨?_, ?_⟩, ?_, trivial⟩
    · ext i; fin_cases i
      · simp [academicOrigFx, academicExtendedPlant_f, academicF_def, hm, h1m2]
      · simp [academicOrigFx, academicOrigFu, academicExtendedPlant_f,
          academicF_def, hm, h1m2, h1m3]
      · simp only [academicOrigFx, academicOrigFu, academicExtendedPlant_f, academicF_def,
          trajJet_apply, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one,
          Matrix.cons_val_zero, Fin.reduceFinMk, add_zero, hm, h1m1, h1m2, h1m3]
        dsimp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
        have h2 : (y t₀ 0 + y (t₀ - 2) 0) * (y t₀ 0 + y (t₀ - 2) 0)⁻¹ = 1 :=
          mul_inv_cancel₀ hden2
        linear_combination -(y t₀ 1 - y (t₀ - 1) 1) * h2
      · simp [academicOrigFx, academicOrigFu, academicExtendedPlant_f, academicF_def, hm, h1m1]
    · simpa [academicOrigFx, trajJet_apply] using hy.2.1
    · simpa [academicOrigFx, trajJet_apply] using hy.2.2.1
    · simpa [academicOrigFu, trajJet_apply] using hy.2.2.2
  flat_to_output t₀ y hy := by
    have hm : ∀ s k : ℤ, s + -k = s - k := fun s k ↦ (sub_eq_add_neg s k).symm
    have hyt₀ := hy t₀ (by omega) (by omega)
    have hden2' : y (t₀ - 2) 0 + y t₀ 0 ≠ 0 := add_ne_zero_of_pos_mul
      (by simpa [trajJet_apply, hm] using hyt₀.2.1) (by simpa [trajJet_apply] using hyt₀.2.2.2)
    ext j; fin_cases j
    · simp [academicOrigOutput, academicOrigFu]
    · simp only [academicOrigOutput, academicOrigFx, academicOrigFu, trajJet_apply,
        Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
        Fin.reduceFinMk, add_zero, hm]
      dsimp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
      have h2 : (y (t₀ - 2) 0 + y t₀ 0) * (y (t₀ - 2) 0 + y t₀ 0)⁻¹ = 1 := mul_inv_cancel₀ hden2'
      linear_combination (y t₀ 1 - y (t₀ - 1) 1) * h2

/-- State parameterization `Fx` of `academicOrigBackwardRep`. -/
@[simp]
theorem academicOrigBackwardRep_Fx {c d : ℝ} (hc : c ≠ 0) :
    (academicOrigBackwardRep (d := d) hc).Fx = academicOrigFx := by
  rfl

/-- Input parameterization `Fu` of `academicOrigBackwardRep`. -/
@[simp]
theorem academicOrigBackwardRep_Fu {c d : ℝ} (hc : c ≠ 0) :
    (academicOrigBackwardRep (d := d) hc).Fu = academicOrigFu := by
  rfl

/-- Flat-jet neighborhood `flatNbhd` of `academicOrigBackwardRep`. -/
@[simp]
theorem academicOrigBackwardRep_flatNbhd {c d : ℝ} (hc : c ≠ 0) :
    (academicOrigBackwardRep (d := d) hc).flatNbhd = academicOrigFlatNbhd c := by
  rfl

/-- Flat-output map `φ` of `academicOrigBackwardRep`. -/
@[simp]
theorem academicOrigBackwardRep_φ {c d : ℝ} (hc : c ≠ 0) :
    (academicOrigBackwardRep (d := d) hc).φ = fun _ x u _ ↦ academicOrigOutput x u := by
  rfl

/-- The original system `academicExtendedPlant` is backward-flat around every regular
equilibrium `(academicEqState c d, academicEqInput c)` with `c ≠ 0`. -/
theorem academicExtendedPlant_isBackwardFlatAt {c d : ℝ} (hc : c ≠ 0) :
    IsBackwardFlatAt academicExtendedPlant (academicEqState c d) (academicEqInput c) := by
  rw [isBackwardFlatAt_iff]
  exact ⟨0, ![3, 2], ⟨academicOrigBackwardRep hc⟩⟩

/-- Along the forward map `academicF`, the backward-flat output `academicOrigOutput` equals the
associated system's forward-flat output `academicAssocOutput` (Algorithm 2 Step 3). -/
theorem academicOrigOutput_eq_assocOutput_comp_f (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    academicOrigOutput x u = academicAssocOutput (academicF x u) := by
  rw [academicF_def]
  ext j; fin_cases j <;> simp [academicOrigOutput, academicAssocOutput]; ring

/-- Under the time-mirrored representation `(academicOrigBackwardRep hc).associated` (Theorem 3),
the induced flat output map `.φ` agrees identically with `academicAssocOutput`. -/
theorem academicOrigBackwardRep_associated_φ {c d : ℝ} (hc : c ≠ 0)
    (η_jet : ShiftJet 2 (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ)) (fun _ ↦ -1))
    (z : Fin 4 → ℝ) (v : Fin 2 → ℝ)
    (v_jet : ShiftJet 2 (fun _ ↦ 1) (fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ))) :
    (academicOrigBackwardRep (d := d) hc).associated.φ η_jet z v v_jet = academicAssocOutput z := by
  rw [FlatRepresentation.associated_φ_apply, academicOrigBackwardRep_φ, academicExtendedPlant_ψx,
    academicExtendedPlant_ψu, academicΨx_apply, academicΨu_apply]
  ext j
  fin_cases j
  · simp [academicOrigOutput, academicAssocOutput]
  · simp [academicOrigOutput, academicAssocOutput]
    ring

/-- Under the time-mirrored representation `(academicOrigBackwardRep hc).associated` (Theorem 3),
the induced state parameterization `.Fx` agrees identically with `academicAssocFx`. -/
theorem academicOrigBackwardRep_associated_Fx {c d : ℝ} (hc : c ≠ 0)
    (w : ShiftJet 2 (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
      (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1)) :
    (academicOrigBackwardRep (d := d) hc).associated.Fx w = academicAssocFx w := by
  rw [FlatRepresentation.associated_Fx_apply, academicOrigBackwardRep_Fx,
    academicOrigFx_def, academicAssocFx_def]
  let w' : ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ) - 1) := w
  have h01 : reflectRX ![3, 2] 0 w ⟨0, -1, by decide⟩ = w' ⟨0, 0, by decide⟩ := by
    erw [reflectRX_apply]
    exact congrArg w' (Sigma.ext rfl (heq_of_eq (Subtype.ext (by dsimp only; omega))))
  have h02 : reflectRX ![3, 2] 0 w ⟨0, -2, by decide⟩ = w' ⟨0, 1, by decide⟩ := by
    erw [reflectRX_apply]
    exact congrArg w' (Sigma.ext rfl (heq_of_eq (Subtype.ext (by dsimp only; omega))))
  have h03 : reflectRX ![3, 2] 0 w ⟨0, -3, by decide⟩ = w' ⟨0, 2, by decide⟩ := by
    erw [reflectRX_apply]
    exact congrArg w' (Sigma.ext rfl (heq_of_eq (Subtype.ext (by dsimp only; omega))))
  have h11 : reflectRX ![3, 2] 0 w ⟨1, -1, by decide⟩ = w' ⟨1, 0, by decide⟩ := by
    erw [reflectRX_apply]
    exact congrArg w' (Sigma.ext rfl (heq_of_eq (Subtype.ext (by dsimp only; omega))))
  have h12 : reflectRX ![3, 2] 0 w ⟨1, -2, by decide⟩ = w' ⟨1, 1, by decide⟩ := by
    erw [reflectRX_apply]
    exact congrArg w' (Sigma.ext rfl (heq_of_eq (Subtype.ext (by dsimp only; omega))))
  ext i
  fin_cases i
  · exact h02
  · dsimp; erw [h01, h03, h11, h12]; rfl
  · dsimp; erw [h01, h03, h11, h12]; rfl
  · exact h01

/-- Under the time-mirrored representation `(academicOrigBackwardRep hc).associated` (Theorem 3),
the induced input parameterization `.Fu` agrees identically with `academicAssocFu`. -/
theorem academicOrigBackwardRep_associated_Fu {c d : ℝ} (hc : c ≠ 0)
    (w : ShiftJet 2 (fun j ↦ -((0 : Fin 2 → ℕ) j : ℤ))
      (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ))) :
    (academicOrigBackwardRep (d := d) hc).associated.Fu w = academicAssocFu w := by
  rw [FlatRepresentation.associated_Fu_apply, academicOrigBackwardRep_Fx,
    academicOrigBackwardRep_Fu, academicExtendedPlant_g, academicG_def,
    academicOrigFx_def, academicAssocFu_def]
  let w' : ShiftJet 2 0 (fun j ↦ ((![3, 2] : Fin 2 → ℕ) j : ℤ)) := w
  have h01 : shiftJetProj (A := fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
      (B := fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ))
      (A' := fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
      (B' := fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1)
      (fun _ ↦ le_rfl) (fun j ↦ by omega) (reflectRU ![3, 2] 0 w) ⟨0, -1, by decide⟩ =
      w' ⟨0, 1, by decide⟩ := by
    erw [shiftJetProj_apply, reflectRU_apply]
    exact congrArg w' (Sigma.ext rfl (heq_of_eq (Subtype.ext (by dsimp only; omega))))
  have h02 : shiftJetProj (A := fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
      (B := fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ))
      (A' := fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
      (B' := fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1)
      (fun _ ↦ le_rfl) (fun j ↦ by omega) (reflectRU ![3, 2] 0 w) ⟨0, -2, by decide⟩ =
      w' ⟨0, 2, by decide⟩ := by
    erw [shiftJetProj_apply, reflectRU_apply]
    exact congrArg w' (Sigma.ext rfl (heq_of_eq (Subtype.ext (by dsimp only; omega))))
  have h03 : shiftJetProj (A := fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
      (B := fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ))
      (A' := fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
      (B' := fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1)
      (fun _ ↦ le_rfl) (fun j ↦ by omega) (reflectRU ![3, 2] 0 w) ⟨0, -3, by decide⟩ =
      w' ⟨0, 3, by decide⟩ := by
    erw [shiftJetProj_apply, reflectRU_apply]
    exact congrArg w' (Sigma.ext rfl (heq_of_eq (Subtype.ext (by dsimp only; omega))))
  have h11 : shiftJetProj (A := fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
      (B := fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ))
      (A' := fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
      (B' := fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1)
      (fun _ ↦ le_rfl) (fun j ↦ by omega) (reflectRU ![3, 2] 0 w) ⟨1, -1, by decide⟩ =
      w' ⟨1, 1, by decide⟩ := by
    erw [shiftJetProj_apply, reflectRU_apply]
    exact congrArg w' (Sigma.ext rfl (heq_of_eq (Subtype.ext (by dsimp only; omega))))
  have h12 : shiftJetProj (A := fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
      (B := fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ))
      (A' := fun j ↦ -((![3, 2] : Fin 2 → ℕ) j : ℤ))
      (B' := fun j ↦ ((0 : Fin 2 → ℕ) j : ℤ) - 1)
      (fun _ ↦ le_rfl) (fun j ↦ by omega) (reflectRU ![3, 2] 0 w) ⟨1, -2, by decide⟩ =
      w' ⟨1, 2, by decide⟩ := by
    erw [shiftJetProj_apply, reflectRU_apply]
    exact congrArg w' (Sigma.ext rfl (heq_of_eq (Subtype.ext (by dsimp only; omega))))
  ext j
  fin_cases j
  · exact h02
  · dsimp; erw [h01, h03, h11, h12]; rfl

/-- Concrete regular-locus equilibrium counterexample refuting the printed `-\bar z^1_2` sign in
`\label{eq:sysEq_ex1_triangular}` (`main.tex` line 637): at the regular equilibrium
`(z, v) = (academicEqState 1 1, academicEqInput 1) ∈ academicAssocRegSet`, the second
transformed coordinate of `academicExtendedPlant.associated.f z v` equals `+1`, whereas
`-\bar z^1_1 (v^1 + \bar z^1_3) - \bar z^1_2` evaluates to `-1`. -/
theorem academicAssociated_triangular_form_printed_sign_false :
    ¬ ∀ (z : Fin 4 → ℝ) (v : Fin 2 → ℝ),
      (z, v) ∈ academicAssocRegSet →
      let w := academicTriangularCoords z
      academicTriangularCoords (academicExtendedPlant.associated.f z v) =
        ![w 2, -w 3 * (v 0 + w 0) - w 1, v 0, v 1] := by
  intro h
  have hmem : (academicEqState 1 1, academicEqInput 1) ∈ academicAssocRegSet := by
    rw [mem_academicAssocRegSet_iff, academicEqState_apply, academicEqInput_apply]
    norm_num
  have h1 := congrFun (h (academicEqState 1 1) (academicEqInput 1) hmem) 1
  rw [academicEqState_apply, academicEqInput_apply, academicExtendedPlant_associated_eq.1] at h1
  simp [academicTriangularCoords_def] at h1
  norm_num at h1

/-- Explicit backward-shift verification identities (`main.tex` lines 653–656) for Example 1 along
any extended trajectory `(x, u, \zeta)` of `academicExtendedPlant` with
`y = academicOrigOutput x u`: `y^1_{[-3]} = \zeta^1_{[-1]}`,
`y^2_{[-2]} = x^3 - x^2 \zeta^1_{[-1]}`, `y^1_{[-2]} = x^1`, `y^2_{[-1]} = x^3 + x^2 x^4`,
`y^1_{[-1]} = x^4`, `y^2 = x^3 + x^2 x^4 + u^2(x^1 + u^1)`, and `y^1 = u^1`. -/
theorem academicOrig_backward_shifts {x : ℤ → Fin 4 → ℝ} {u ζ : ℤ → Fin 2 → ℝ}
    (htraj : IsExtendedTrajectory academicExtendedPlant x u ζ) (t : ℤ) :
    let y := fun s ↦ academicOrigOutput (x s) (u s)
    y (t - 3) 0 = ζ (t - 1) 0 ∧ y (t - 2) 1 = x t 2 - x t 1 * ζ (t - 1) 0 ∧
      y (t - 2) 0 = x t 0 ∧ y (t - 1) 1 = x t 2 + x t 1 * x t 3 ∧
      y (t - 1) 0 = x t 3 ∧ y t 1 = x t 2 + x t 1 * x t 3 + u t 1 * (x t 0 + u t 0) ∧
      y t 0 = u t 0 := by
  rw [isExtendedTrajectory_iff] at htraj
  have h1 := htraj (t - 1)
  have h2 := htraj (t - 2)
  have h3 := htraj (t - 3)
  have h1_idx : t - 1 + 1 = t := by omega
  have h2_idx : t - 2 + 1 = t - 1 := by omega
  have h3_idx : t - 3 + 1 = t - 2 := by omega
  rw [h1_idx] at h1
  rw [h2_idx] at h2
  rw [h3_idx] at h3
  have hx0 : x t 0 = x (t - 1) 3 := by simpa using congrFun h1.2.1 0
  have hx1 : x t 1 = u (t - 1) 1 := by simpa using congrFun h1.2.1 1
  have hx2 : x t 2 = x (t - 1) 2 + x (t - 1) 1 * x (t - 1) 3 + x (t - 1) 0 * u (t - 1) 1 := by
    simpa using congrFun h1.2.1 2
  have hx3 : x t 3 = u (t - 1) 0 := by simpa using congrFun h1.2.1 3
  have hxm1_0 : x (t - 1) 0 = x (t - 2) 3 := by simpa using congrFun h2.2.1 0
  have hxm1_1 : x (t - 1) 1 = u (t - 2) 1 := by simpa using congrFun h2.2.1 1
  have hxm1_2 : x (t - 1) 2 =
      x (t - 2) 2 + x (t - 2) 1 * x (t - 2) 3 + x (t - 2) 0 * u (t - 2) 1 := by
    simpa using congrFun h2.2.1 2
  have hxm1_3 : x (t - 1) 3 = u (t - 2) 0 := by simpa using congrFun h2.2.1 3
  have hxm2_3 : x (t - 2) 3 = u (t - 3) 0 := by simpa using congrFun h3.2.1 3
  have hζm1 : ζ (t - 1) 0 = x (t - 1) 0 := by simpa using congrFun h1.2.2 0
  dsimp only [academicOrigOutput]
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [← hxm2_3, ← hxm1_0, hζm1]
  · simp [hζm1, hx2, hx1, hxm1_2, hxm1_1, hxm1_3]
    ring
  · simp [hx0, hxm1_3]
  · simp [hx1, hx2, hx3]
    ring
  · simp [hx3]

/-- Joint Algorithm 2 and Example 1 witness at any regular equilibrium
`(academicEqState c d, academicEqInput c)` with `c ≠ 0`, simultaneously witnessing
non-forward-flatness of the original system, all joint standing and constant-rank regularity
hypotheses of Algorithm 2 on `academicAssocRegSet`, forward-flatness of the associated system,
backward-flatness of the original system, and the output lifting identity
`academicOrigOutput x u = academicAssocOutput (academicF x u)`. -/
theorem academicExtendedPlant_algorithm2_joint_witness {c d : ℝ} (hc : c ≠ 0) :
    IsEquilibrium academicExtendedPlant.toDiscretePlant (academicEqState c d) (academicEqInput c) ∧
      ¬ IsForwardFlatAt academicExtendedPlant (academicEqState c d) (academicEqInput c) ∧
      (academicExtendedPlant.f (academicEqState c d) (academicEqInput c),
        academicExtendedPlant.g (academicEqState c d) (academicEqInput c)) ∈
        academicAssocRegSet ∧
      (∀ z' : Fin 4 → ℝ,
        ∃ p ∈ academicAssocRegSet, academicExtendedPlant.associated.f p.1 p.2 = z') ∧
      AlgorithmSequenceOn academicAssocRegSet Set.univ
        academicExtendedPlant.associated.f academicAssocSeq ∧
      academicAssocSeq.dimE 4 = academicAssocSeq.dimE 3 ∧
      academicAssocSeq.dimE 3 = 4 + 2 ∧
      IsForwardFlatAt academicExtendedPlant.associated
        (academicExtendedPlant.f (academicEqState c d) (academicEqInput c))
        (academicExtendedPlant.g (academicEqState c d) (academicEqInput c)) ∧
      IsBackwardFlatAt academicExtendedPlant (academicEqState c d) (academicEqInput c) ∧
      (∀ x u, academicOrigOutput x u = academicAssocOutput (academicF x u)) := by
  have hw := academicExtendedPlant_assoc_algorithm_witness (d := d) hc
  have heq_f : academicExtendedPlant.f (academicEqState c d) (academicEqInput c) =
      academicEqState c d :=
    ((isEquilibrium_iff academicExtendedPlant.toDiscretePlant
      (academicEqState c d) (academicEqInput c)).mp hw.1).2
  have heq_g : academicExtendedPlant.g (academicEqState c d) (academicEqInput c) =
      academicEqInput c := by
    ext j
    fin_cases j <;> simp
  refine ⟨hw.1, academicExtendedPlant_not_isForwardFlatAt c d, hw.2.1, academicAssocSeq_surj_regSet,
    hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2, ?_, academicExtendedPlant_isBackwardFlatAt hc,
    academicOrigOutput_eq_assocOutput_comp_f⟩
  rw [heq_f, heq_g]
  exact academicExtendedPlant_associated_isForwardFlatAt hc

end FlatRepresentations

end Papers.arxiv_2602_08385
