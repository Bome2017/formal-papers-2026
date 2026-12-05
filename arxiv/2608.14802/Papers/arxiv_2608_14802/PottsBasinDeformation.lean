module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2608_14802.PottsFixedPoints
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Quotient Coordinates, Dominant Chambers, and Basin Deformation for Time-Evolved Potts

Quotient-coordinate conjugacy of the time-dependent homogeneous boundary-law recursion `g_t^{[k]}`,
strictly `p_i`-dominant chambers and their Euclidean Voronoi characterization, forward invariance
and monotone diagonal trapping on `(0, 1)^2`, uniqueness of the diagonal fixed point, and global
orbit convergence from both the `f`-saddle `l_-^{(1)}` and the free fixed point `l_free` for the
three-state ferromagnetic Potts model (`θ > 4`, `t > 0`) under standard Lean axioms
(`arXiv:2608.14802v1`).

Spin values `{1, 2, 3}` are indexed by `Fin 3` via `0 ↔ spin 1`, `1 ↔ spin 2`, and `2 ↔ spin 3`;
quotient coordinates `(v 0 / v 1, v 2 / v 1)` normalize by coordinate `1 : Fin 3` (`v_2`).

## Main declarations

- **Quotient coordinates and spin-flip ratio `m_t`**: `toQuotientCoords`, `fromQuotientCoords`,
  `quotientCoordsHomeomorph`, `pottsM`, `pottsM_mem_Ioo`, `tendsto_pottsM_atTop`, `pottsQuotG1`,
  `pottsQuotG2`.
- **Quotient recursion and conjugacy**: `pottsQuotRecursion`,
  `toQuotientCoords_timeDepHomRecursion`, `pottsQuotRecursionPrinted`,
  `toQuotientCoords_timeDepHomRecursion_ne_printed_zero`,
  `toQuotientCoords_timeDepHomRecursion_ne_printed_two`.
- **Dominant chambers and forward invariance**: `pottsDominantChamber`,
  `pottsDominantChamber_eq_voronoi_inter`, `pottsQuotChamber2`,
  `mem_pottsDominantChamber_one_iff`, `pottsFixedPlus_mem_pottsDominantChamber`,
  `pottsQuotRecursion_saddle_mem_chamber2`, `pottsQuotRecursion_free_mem_chamber2`,
  `mapsTo_pottsQuotRecursion_pottsQuotChamber2`.
- **Monotone diagonal squeeze and global convergence**: `pottsDiagMap`, `pottsDiagAux`,
  `pottsDiagQuad`, `existsUnique_pottsDiagMap_fixedPoint`, `pottsDiagFixedPoint`,
  `tendsto_iterate_pottsQuotRecursion_one`, `pottsTimeEvolvedLim`,
  `eq_pottsTimeEvolvedLim_of_mem_pottsDominantChamber`, `quotientSwap23`,
  `tendsto_iterate_pottsQuotRecursion_of_saddle_or_free`,
  `tendsto_iterate_timeDepHomRecursion_of_saddle_or_free`.

## Source correspondence

Corresponds to `arXiv:2608.14802v1`: `\label{prop: Total Badness q=3 Potts model}` (part a), and
`\label{eq: Diagonal map d_t}`.

## Formalization Notes

In `arXiv:2608.14802v1`, `\label{lem: Time evolved recursion maps quotient coordinates}` states
`\widetilde{g}_t^{[1]}(x, y) = (m_t g_1, g_2)` and `\widetilde{g}_t^{[3]}(x, y) = (g_1, m_t g_2)`.
Because quotient coordinates `(v_1 / v_2, v_3 / v_2)` divide by the second coordinate `v_2`, the
prefactor for `k = 1` (`0 : Fin 3`) is `P_t(1, 1) / P_t(2, 1) = m_t^{-1}` and for `k = 3`
(`2 : Fin 3`) is `P_t(3, 3) / P_t(2, 3) = m_t^{-1}`. Both the repaired quotient recursion
(`pottsQuotRecursion`, `toQuotientCoords_timeDepHomRecursion`) and compiling counterexamples to the
printed display (`pottsQuotRecursionPrinted`,
`toQuotientCoords_timeDepHomRecursion_ne_printed_zero`,
`toQuotientCoords_timeDepHomRecursion_ne_printed_two`) are proved below; under the repaired map,
`\label{prop: Orbit time evolved recursion of saddle point}` holds for both `k = 2` and `k = 3`.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

open Finset Filter Topology

/-! ### 1. Quotient Coordinates and Spin-Flip Ratio `m_t` -/

/-- Quotient coordinates `(x, y) = (v 0 / v 1, v 2 / v 1)` normalizing by spin `1 : Fin 3` (`v_2`).
-/
noncomputable def toQuotientCoords (v : Fin 3 → ℝ) : ℝ × ℝ := (v 0 / v 1, v 2 / v 1)

theorem toQuotientCoords_def (v : Fin 3 → ℝ) : toQuotientCoords v = (v 0 / v 1, v 2 / v 1) := rfl
@[simp] theorem toQuotientCoords_fst (v : Fin 3 → ℝ) : (toQuotientCoords v).1 = v 0 / v 1 := rfl
@[simp] theorem toQuotientCoords_snd (v : Fin 3 → ℝ) : (toQuotientCoords v).2 = v 2 / v 1 := rfl

/-- Inverse chart mapping `z = (x, y)` to `(x, 1, y) / (x + 1 + y)` on `simplex (Fin 3)`. -/
noncomputable def fromQuotientCoords (z : ℝ × ℝ) (i : Fin 3) : ℝ :=
  ![z.1, 1, z.2] i / (z.1 + 1 + z.2)

theorem fromQuotientCoords_def (z : ℝ × ℝ) (i : Fin 3) :
    fromQuotientCoords z i = ![z.1, 1, z.2] i / (z.1 + 1 + z.2) := rfl
@[simp] theorem fromQuotientCoords_zero (z : ℝ × ℝ) :
    fromQuotientCoords z 0 = z.1 / (z.1 + 1 + z.2) := rfl
@[simp] theorem fromQuotientCoords_one (z : ℝ × ℝ) :
    fromQuotientCoords z 1 = 1 / (z.1 + 1 + z.2) := rfl
@[simp] theorem fromQuotientCoords_two (z : ℝ × ℝ) :
    fromQuotientCoords z 2 = z.2 / (z.1 + 1 + z.2) := rfl

/-- For `v ∈ simplexRelInterior (Fin 3)`, both quotient coordinates are strictly positive. -/
theorem toQuotientCoords_pos {v : Fin 3 → ℝ} (hv : v ∈ simplexRelInterior (Fin 3)) :
    0 < (toQuotientCoords v).1 ∧ 0 < (toQuotientCoords v).2 :=
  ⟨div_pos (hv.2 0) (hv.2 1), div_pos (hv.2 2) (hv.2 1)⟩

/-- Left inverse `fromQuotientCoords (toQuotientCoords v) = v` on `simplexRelInterior (Fin 3)`. -/
@[simp] theorem fromQuotientCoords_toQuotientCoords {v : Fin 3 → ℝ}
    (hv : v ∈ simplexRelInterior (Fin 3)) : fromQuotientCoords (toQuotientCoords v) = v := by
  have hv1 : v 1 ≠ 0 := (hv.2 1).ne'
  have hsum : v 0 + v 1 + v 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_eq_one_of_mem_simplex hv.1
  have hden : v 0 / v 1 + 1 + v 2 / v 1 = 1 / v 1 := by
    field_simp [hv1]; linarith
  ext i
  fin_cases i <;> simp [fromQuotientCoords, toQuotientCoords, hden] <;> field_simp [hv1]

/-- For `0 < z.1` and `0 < z.2`, `fromQuotientCoords z ∈ simplexRelInterior (Fin 3)`. -/
theorem fromQuotientCoords_mem_simplexRelInterior {z : ℝ × ℝ} (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) :
    fromQuotientCoords z ∈ simplexRelInterior (Fin 3) := by
  have hden : 0 < z.1 + 1 + z.2 := by linarith
  refine mem_simplexRelInterior_iff_pos_and_sum.mpr ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact div_pos hz₁ hden
    · exact div_pos zero_lt_one hden
    · exact div_pos hz₂ hden
  · rw [Fin.sum_univ_three]
    simp only [fromQuotientCoords_zero, fromQuotientCoords_one, fromQuotientCoords_two]
    field_simp [hden.ne']

/-- Right inverse `toQuotientCoords (fromQuotientCoords z) = z` whenever `z.1 + 1 + z.2 ≠ 0`. -/
theorem toQuotientCoords_fromQuotientCoords {z : ℝ × ℝ} (hden : z.1 + 1 + z.2 ≠ 0) :
    toQuotientCoords (fromQuotientCoords z) = z := by
  ext <;> simp [toQuotientCoords, fromQuotientCoords] <;> field_simp [hden]

/-- Continuity of `toQuotientCoords` on `simplexRelInterior (Fin 3)`. -/
theorem continuousOn_toQuotientCoords :
    ContinuousOn toQuotientCoords (simplexRelInterior (Fin 3)) := fun v hv ↦ by
  have hc : ∀ i : Fin 3, ContinuousAt (fun w : Fin 3 → ℝ ↦ w i) v :=
    fun i ↦ (continuous_apply i).continuousAt
  exact ContinuousAt.continuousWithinAt <|
    ((hc 0).div (hc 1) (hv.2 1).ne').prodMk ((hc 2).div (hc 1) (hv.2 1).ne')

/-- Continuity of `fromQuotientCoords` on the positive quadrant `{z | 0 < z.1 ∧ 0 < z.2}`. -/
theorem continuousOn_fromQuotientCoords :
    ContinuousOn fromQuotientCoords {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := by
  intro z hz
  rw [Set.mem_ofPred_eq] at hz
  have hden : z.1 + 1 + z.2 ≠ 0 := by linarith [hz.1, hz.2]
  refine continuousWithinAt_pi.mpr fun i ↦ ContinuousAt.continuousWithinAt ?_
  have hd : ContinuousAt (fun w : ℝ × ℝ ↦ w.1 + 1 + w.2) z :=
    (continuous_fst.add continuous_const |>.add continuous_snd).continuousAt
  fin_cases i
  · exact (continuous_fst.continuousAt (x := z)).div hd hden
  · exact (continuous_const.continuousAt (x := z)).div hd hden
  · exact (continuous_snd.continuousAt (x := z)).div hd hden

/-- Homeomorphism between the positive quadrant `(0, ∞)^2` and `simplexRelInterior (Fin 3)` induced
by quotient coordinates. -/
noncomputable def quotientCoordsHomeomorph :
    {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} ≃ₜ simplexRelInterior (Fin 3) where
  toFun z := ⟨fromQuotientCoords z.1, fromQuotientCoords_mem_simplexRelInterior z.2.1 z.2.2⟩
  invFun v := ⟨toQuotientCoords v.1, toQuotientCoords_pos v.2⟩
  left_inv z := Subtype.ext <| toQuotientCoords_fromQuotientCoords (by linarith [z.2.1, z.2.2])
  right_inv v := Subtype.ext <| fromQuotientCoords_toQuotientCoords v.2
  continuous_toFun := Continuous.subtype_mk continuousOn_fromQuotientCoords.domRestrict _
  continuous_invFun := Continuous.subtype_mk continuousOn_toQuotientCoords.domRestrict _

@[simp] theorem quotientCoordsHomeomorph_apply (z : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2}) :
    (quotientCoordsHomeomorph z : Fin 3 → ℝ) = fromQuotientCoords z.1 := rfl
@[simp] theorem quotientCoordsHomeomorph_symm_apply (v : simplexRelInterior (Fin 3)) :
    (quotientCoordsHomeomorph.symm v : ℝ × ℝ) = toQuotientCoords v.1 := rfl

/-- Quotient coordinates of `pottsFreeFixed` equal `(1, 1)`. -/
@[simp] theorem toQuotientCoords_pottsFreeFixed : toQuotientCoords pottsFreeFixed = (1, 1) := by
  ext <;> simp [toQuotientCoords]

/-- Quotient coordinates of the `f`-saddle `pottsFixedMinus θ 0` (`l_-^{(1)}`) equal
`(pottsXMinus θ, 1)` for `θ > 1 + 2 √2`. -/
theorem toQuotientCoords_pottsFixedMinus_zero {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) :
    toQuotientCoords (pottsFixedMinus θ 0) = (pottsXMinus θ, 1) := by
  have hden : pottsXMinus θ + 2 ≠ 0 := by linarith [pottsXMinus_pos hθ]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  ext <;> simp [toQuotientCoords, pottsFixedMinus_of_ne θ h01, pottsFixedMinus_of_ne θ h02] <;>
    field_simp [hden]

/-- Off-diagonal-to-diagonal spin-flip probability ratio
`m_t = (1 - exp(-(3 / 2) t)) / (1 + 2 exp(-(3 / 2) t))` for `q = 3`. -/
noncomputable def pottsM (t : ℝ) : ℝ :=
  (1 - Real.exp (-(3 / 2 : ℝ) * t)) / (1 + 2 * Real.exp (-(3 / 2 : ℝ) * t))

theorem pottsM_def (t : ℝ) :
    pottsM t = (1 - Real.exp (-(3 / 2 : ℝ) * t)) / (1 + 2 * Real.exp (-(3 / 2 : ℝ) * t)) := rfl

@[simp] theorem pottsM_zero : pottsM 0 = 0 := by simp [pottsM]

/-- For `t > 0`, `pottsM t ∈ (0, 1)`. -/
theorem pottsM_mem_Ioo {t : ℝ} (ht : 0 < t) : pottsM t ∈ Set.Ioo 0 1 := by
  have hexp_pos : 0 < Real.exp (-(3 / 2 : ℝ) * t) := Real.exp_pos _
  have hexp_lt : Real.exp (-(3 / 2 : ℝ) * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [Set.mem_Ioo, pottsM]
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem pottsM_pos {t : ℝ} (ht : 0 < t) : 0 < pottsM t := (pottsM_mem_Ioo ht).1
theorem pottsM_lt_one {t : ℝ} (ht : 0 < t) : pottsM t < 1 := (pottsM_mem_Ioo ht).2

/-- Identification `pottsM t = P_t(i, j) / P_t(j, j)` for distinct spins `i ≠ j` in `Fin 3`. -/
theorem pottsM_eq_spinFlipProb_div (t : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    pottsM t = spinFlipProb (Fin 3) t i j / spinFlipProb (Fin 3) t j j := by
  have hrate : -((Fintype.card (Fin 3) : ℝ) / ((Fintype.card (Fin 3) : ℝ) - 1)) = -(3 / 2 : ℝ) := by
    norm_num
  have hden : 1 + 2 * Real.exp (-(3 / 2 : ℝ) * t) ≠ 0 := by positivity
  rw [spinFlipProb_of_ne t hij, spinFlipOffDiag_def, spinFlipProb_self, hrate, pottsM]
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  rw [hcard]; field_simp [hden]; ring

/-- Long-time limit `lim_{t → ∞} m_t = 1`. -/
theorem tendsto_pottsM_atTop : Tendsto pottsM atTop (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(3 / 2 : ℝ) * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (by norm_num : (-(3 / 2 : ℝ)) < 0) tendsto_id
  have hnum : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-(3 / 2 : ℝ) * t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  have hden : Tendsto (fun t : ℝ ↦ 1 + 2 * Real.exp (-(3 / 2 : ℝ) * t)) atTop (𝓝 (1 + 2 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  have h := hnum.div hden (by norm_num)
  have h1 : (1 - 0) / (1 + 2 * (0 : ℝ)) = 1 := by norm_num
  rw [h1] at h
  exact h

/-- First unperturbed rational component `g_1(x, y) = ((θ x + y + 1) / (x + y + θ))^2`. -/
noncomputable def pottsQuotG1 (θ : ℝ) (z : ℝ × ℝ) : ℝ :=
  ((θ * z.1 + z.2 + 1) / (z.1 + z.2 + θ)) ^ 2

theorem pottsQuotG1_def (θ : ℝ) (z : ℝ × ℝ) :
    pottsQuotG1 θ z = ((θ * z.1 + z.2 + 1) / (z.1 + z.2 + θ)) ^ 2 := rfl

/-- Second unperturbed rational component `g_2(x, y) = ((x + θ y + 1) / (x + y + θ))^2`. -/
noncomputable def pottsQuotG2 (θ : ℝ) (z : ℝ × ℝ) : ℝ :=
  ((z.1 + θ * z.2 + 1) / (z.1 + z.2 + θ)) ^ 2

theorem pottsQuotG2_def (θ : ℝ) (z : ℝ × ℝ) :
    pottsQuotG2 θ z = ((z.1 + θ * z.2 + 1) / (z.1 + z.2 + θ)) ^ 2 := rfl

/-! ### 2. Quotient Recursion Conjugacy and Source Discrepancy Counterexample -/

/-- Repaired quotient-coordinate representation `\widetilde{g}_t^{[k]}` of
`timeDepHomRecursion (pottsTransfer θ) 2 t k` normalizing by spin `1 : Fin 3` (`v_2`). -/
noncomputable def pottsQuotRecursion (θ t : ℝ) (k : Fin 3) (z : ℝ × ℝ) : ℝ × ℝ :=
  match k with
  | 0 => ((pottsM t)⁻¹ * pottsQuotG1 θ z, pottsQuotG2 θ z)
  | 1 => (pottsM t * pottsQuotG1 θ z, pottsM t * pottsQuotG2 θ z)
  | 2 => (pottsQuotG1 θ z, (pottsM t)⁻¹ * pottsQuotG2 θ z)

@[simp] theorem pottsQuotRecursion_zero (θ t : ℝ) (z : ℝ × ℝ) :
    pottsQuotRecursion θ t 0 z = ((pottsM t)⁻¹ * pottsQuotG1 θ z, pottsQuotG2 θ z) := rfl
@[simp] theorem pottsQuotRecursion_one (θ t : ℝ) (z : ℝ × ℝ) :
    pottsQuotRecursion θ t 1 z = (pottsM t * pottsQuotG1 θ z, pottsM t * pottsQuotG2 θ z) := rfl
@[simp] theorem pottsQuotRecursion_two (θ t : ℝ) (z : ℝ × ℝ) :
    pottsQuotRecursion θ t 2 z = (pottsQuotG1 θ z, (pottsM t)⁻¹ * pottsQuotG2 θ z) := rfl

/-- Exact quotient-coordinate conjugacy between `timeDepHomRecursion (pottsTransfer θ) 2 t k` on
`simplexRelInterior (Fin 3)` and `pottsQuotRecursion θ t k` for all `k : Fin 3`, `0 < θ`, and
`0 < t`. -/
theorem toQuotientCoords_timeDepHomRecursion {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) (k : Fin 3)
    {v : Fin 3 → ℝ} (hv : v ∈ simplexRelInterior (Fin 3)) :
    toQuotientCoords (timeDepHomRecursion (pottsTransfer θ) 2 t k v) =
      pottsQuotRecursion θ t k (toQuotientCoords v) := by
  have hQ := pottsTransfer_pos hθ
  have hZpos : 0 < ∑ j : Fin 3, spinFlipProb (Fin 3) t j k *
      (transferLinear (pottsTransfer θ) v j) ^ 2 :=
    sum_pos (fun j _ ↦ mul_pos (spinFlipProb_pos ht j k)
      (sq_pos_of_pos (transferLinear_pos hQ hv.1 j))) univ_nonempty
  have hv1 : v 1 ≠ 0 := (hv.2 1).ne'
  have htr0 : transferLinear (pottsTransfer θ) v 0 = v 1 * (θ * (v 0 / v 1) + (v 2 / v 1) + 1) := by
    rw [transferLinear_pottsTransfer, Fin.sum_univ_three]; field_simp [hv1]; ring
  have htr1 : transferLinear (pottsTransfer θ) v 1 = v 1 * ((v 0 / v 1) + (v 2 / v 1) + θ) := by
    rw [transferLinear_pottsTransfer, Fin.sum_univ_three]; field_simp [hv1]; ring
  have htr2 : transferLinear (pottsTransfer θ) v 2 = v 1 * ((v 0 / v 1) + θ * (v 2 / v 1) + 1) := by
    rw [transferLinear_pottsTransfer, Fin.sum_univ_three]; field_simp [hv1]; ring
  have hden_q : (v 0 / v 1) + (v 2 / v 1) + θ ≠ 0 := by
    have hpos := toQuotientCoords_pos hv
    simp only [toQuotientCoords_fst, toQuotientCoords_snd] at hpos
    linarith [hpos.1, hpos.2]
  have hP1 : spinFlipProb (Fin 3) t 1 k ≠ 0 := (spinFlipProb_pos ht 1 k).ne'
  have hg1 : (transferLinear (pottsTransfer θ) v 0) ^ 2 /
      (transferLinear (pottsTransfer θ) v 1) ^ 2 = pottsQuotG1 θ (toQuotientCoords v) := by
    rw [htr0, htr1, pottsQuotG1, toQuotientCoords_fst, toQuotientCoords_snd]
    field_simp [hv1, hden_q]
  have hg2 : (transferLinear (pottsTransfer θ) v 2) ^ 2 /
      (transferLinear (pottsTransfer θ) v 1) ^ 2 = pottsQuotG2 θ (toQuotientCoords v) := by
    rw [htr2, htr1, pottsQuotG2, toQuotientCoords_fst, toQuotientCoords_snd]
    field_simp [hv1, hden_q]
  have htr1_sq : (transferLinear (pottsTransfer θ) v 1) ^ 2 ≠ 0 :=
    (sq_pos_of_pos (transferLinear_pos hQ hv.1 1)).ne'
  have hratio : ∀ i : Fin 3,
      timeDepHomRecursion (pottsTransfer θ) 2 t k v i /
        timeDepHomRecursion (pottsTransfer θ) 2 t k v 1 =
      (spinFlipProb (Fin 3) t i k / spinFlipProb (Fin 3) t 1 k) *
        ((transferLinear (pottsTransfer θ) v i) ^ 2 /
          (transferLinear (pottsTransfer θ) v 1) ^ 2) := fun i ↦ by
    rw [timeDepHomRecursion_eq_pow_div hQ 2 t k hv.1 i,
      timeDepHomRecursion_eq_pow_div hQ 2 t k hv.1 1]
    field_simp [hZpos.ne', hP1, htr1_sq]
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) k
  have ho_ne : spinFlipOffDiag (Fin 3) t ≠ 0 := by
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have hp := spinFlipProb_pos (S := Fin 3) ht 1 2
    rw [spinFlipProb_of_ne t h12] at hp
    exact hp.ne'
  ext
  · rw [toQuotientCoords_fst, hratio 0, hg1]
    rcases hk3 with rfl | rfl | rfl
    · have h10 : (1 : Fin 3) ≠ 0 := by decide
      rw [pottsQuotRecursion_zero, pottsM_eq_spinFlipProb_div t h10, inv_div]
    · have h01 : (0 : Fin 3) ≠ 1 := by decide
      rw [pottsQuotRecursion_one, pottsM_eq_spinFlipProb_div t h01]
    · have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      rw [pottsQuotRecursion_two, spinFlipProb_of_ne t h02, spinFlipProb_of_ne t h12,
        div_self ho_ne, one_mul]
  · rw [toQuotientCoords_snd, hratio 2, hg2]
    rcases hk3 with rfl | rfl | rfl
    · have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      rw [pottsQuotRecursion_zero, spinFlipProb_of_ne t h20, spinFlipProb_of_ne t h10,
        div_self ho_ne, one_mul]
    · have h21 : (2 : Fin 3) ≠ 1 := by decide
      rw [pottsQuotRecursion_one, pottsM_eq_spinFlipProb_div t h21]
    · have h12 : (1 : Fin 3) ≠ 2 := by decide
      rw [pottsQuotRecursion_two, pottsM_eq_spinFlipProb_div t h12, inv_div]

/-- Iterated quotient-coordinate conjugacy for all `n : ℕ`. -/
theorem toQuotientCoords_iterate_timeDepHomRecursion {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t)
    (k : Fin 3) {v : Fin 3 → ℝ} (hv : v ∈ simplexRelInterior (Fin 3)) (n : ℕ) :
    toQuotientCoords ((timeDepHomRecursion (pottsTransfer θ) 2 t k)^[n] v) =
      (pottsQuotRecursion θ t k)^[n] (toQuotientCoords v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hmem : ∀ m : ℕ,
        (timeDepHomRecursion (pottsTransfer θ) 2 t k)^[m] v ∈ simplexRelInterior (Fin 3) := by
      intro m; induction m with
      | zero => exact hv
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact timeDepHomRecursion_mem_simplexRelInterior (pottsTransfer_pos hθ) 2 ht k ihm.1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      toQuotientCoords_timeDepHomRecursion hθ ht k (hmem n), ih]

/-- Uninverted quotient-coordinate candidate map multiplying by `pottsM t` instead of
`(pottsM t)⁻¹` in the `k = 0` and `k = 2` branches. -/
noncomputable def pottsQuotRecursionPrinted (θ t : ℝ) (k : Fin 3) (z : ℝ × ℝ) : ℝ × ℝ :=
  match k with
  | 0 => (pottsM t * pottsQuotG1 θ z, pottsQuotG2 θ z)
  | 1 => (pottsM t * pottsQuotG1 θ z, pottsM t * pottsQuotG2 θ z)
  | 2 => (pottsQuotG1 θ z, pottsM t * pottsQuotG2 θ z)

private theorem pottsM_two_thirds_log_two :
    0 < (2 / 3 : ℝ) * Real.log 2 ∧ pottsM ((2 / 3 : ℝ) * Real.log 2) = 1 / 4 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨by positivity, ?_⟩
  have harg : -(3 / 2 : ℝ) * ((2 / 3 : ℝ) * Real.log 2) = -Real.log 2 := by ring
  rw [pottsM, harg, Real.exp_neg, Real.exp_log zero_lt_two]
  norm_num

/-- Compiling counterexample at `k = 0` (`spin 1`), `v = pottsFreeFixed`, `θ = 5 > 4`, and
`t = (2 / 3) log 2 > 0`: the true quotient image is `(4, 1)`, whereas `pottsQuotRecursionPrinted`
evaluates to `(1 / 4, 1)`. -/
theorem toQuotientCoords_timeDepHomRecursion_ne_printed_zero :
    toQuotientCoords
        (timeDepHomRecursion (pottsTransfer 5) 2 ((2 / 3 : ℝ) * Real.log 2) 0 pottsFreeFixed) ≠
      pottsQuotRecursionPrinted 5 ((2 / 3 : ℝ) * Real.log 2) 0
        (toQuotientCoords pottsFreeFixed) := by
  obtain ⟨ht, hm⟩ := pottsM_two_thirds_log_two
  rw [toQuotientCoords_timeDepHomRecursion (by norm_num) ht 0
    pottsFreeFixed_mem_simplexRelInterior, toQuotientCoords_pottsFreeFixed]
  intro h
  have h1 := congr_arg Prod.fst h
  simp only [pottsQuotRecursion_zero, pottsQuotRecursionPrinted, pottsQuotG1, hm] at h1
  norm_num at h1

/-- Compiling counterexample at `k = 2` (`spin 3`), `v = pottsFreeFixed`, `θ = 5 > 4`, and
`t = (2 / 3) log 2 > 0`: the true quotient image is `(1, 4)`, whereas `pottsQuotRecursionPrinted`
evaluates to `(1, 1 / 4)`. -/
theorem toQuotientCoords_timeDepHomRecursion_ne_printed_two :
    toQuotientCoords
        (timeDepHomRecursion (pottsTransfer 5) 2 ((2 / 3 : ℝ) * Real.log 2) 2 pottsFreeFixed) ≠
      pottsQuotRecursionPrinted 5 ((2 / 3 : ℝ) * Real.log 2) 2
        (toQuotientCoords pottsFreeFixed) := by
  obtain ⟨ht, hm⟩ := pottsM_two_thirds_log_two
  rw [toQuotientCoords_timeDepHomRecursion (by norm_num) ht 2
    pottsFreeFixed_mem_simplexRelInterior, toQuotientCoords_pottsFreeFixed]
  intro h
  have h2 := congr_arg Prod.snd h
  simp only [pottsQuotRecursion_two, pottsQuotRecursionPrinted, pottsQuotG2, hm] at h2
  norm_num at h2

/-! ### 3. Dominant Chambers, Forward Invariance, and Monotone Diagonal Squeeze -/

/-- Strictly `p_i`-dominant chamber `C_i = {p ∈ simplex (Fin 3) | ∀ j ≠ i, 0 < p j ∧ p j < p i}`.
-/
def pottsDominantChamber (i : Fin 3) : Set (Fin 3 → ℝ) :=
  {p ∈ simplex (Fin 3) | ∀ j ≠ i, 0 < p j ∧ p j < p i}

theorem pottsDominantChamber_def (i : Fin 3) :
    pottsDominantChamber i = {p ∈ simplex (Fin 3) | ∀ j ≠ i, 0 < p j ∧ p j < p i} := rfl

@[simp] theorem mem_pottsDominantChamber_iff {i : Fin 3} {p : Fin 3 → ℝ} :
    p ∈ pottsDominantChamber i ↔ p ∈ simplex (Fin 3) ∧ ∀ j ≠ i, 0 < p j ∧ p j < p i := Iff.rfl

theorem pottsDominantChamber_subset_simplexRelInterior (i : Fin 3) :
    pottsDominantChamber i ⊆ simplexRelInterior (Fin 3) := by
  intro p ⟨hp, hdom⟩
  refine ⟨hp, fun j ↦ ?_⟩
  by_cases hij : j = i
  · subst hij
    have ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ j := by fin_cases j <;> decide
    exact (hdom k hk).1.trans (hdom k hk).2
  · exact (hdom j hij).1

/-- Openness in `Fin 3 → ℝ` of the strict dominance cone `{p | ∀ j ≠ i, 0 < p j ∧ p j < p i}`, so
`pottsDominantChamber i = simplex (Fin 3) ∩ {p | ∀ j ≠ i, 0 < p j ∧ p j < p i}` is relatively open
in `simplex (Fin 3)`. -/
theorem isOpen_pottsDominantCone (i : Fin 3) :
    IsOpen {p : Fin 3 → ℝ | ∀ j ≠ i, 0 < p j ∧ p j < p i} := by
  have heq : {p : Fin 3 → ℝ | ∀ j ≠ i, 0 < p j ∧ p j < p i} =
      ⋂ j : Fin 3, if j = i then Set.univ else
        {p : Fin 3 → ℝ | 0 < p j} ∩ {p : Fin 3 → ℝ | p j < p i} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h j ↦ by by_cases hj : j = i <;> simp [hj, h], fun h j hj ↦ ?_⟩
    simpa [hj] using h j
  rw [heq]
  refine isOpen_iInter_of_finite fun j ↦ ?_
  by_cases hj : j = i
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    exact (isOpen_lt continuous_const (continuous_apply j)).inter
      (isOpen_lt (continuous_apply j) (continuous_apply i))

/-- Every unperturbed symmetry-breaking stable fixed point `pottsFixedPlus θ i` lies in
`pottsDominantChamber i` for `θ > 1 + 2 √2`. -/
theorem pottsFixedPlus_mem_pottsDominantChamber {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ)
    (i : Fin 3) : pottsFixedPlus θ i ∈ pottsDominantChamber i := by
  have hx : 2 < pottsXPlus θ := two_lt_pottsXPlus hθ
  have hden : 0 < pottsXPlus θ + 2 := by linarith
  refine ⟨pottsFixedPlus_mem_simplex hθ i, fun j hj ↦ ?_⟩
  rw [pottsFixedPlus_of_ne θ (Ne.symm hj), pottsFixedPlus_self]
  exact ⟨div_pos zero_lt_one hden, (div_lt_div_iff_of_pos_right hden).mpr (by linarith)⟩

/-- Equivalence of `pottsDominantChamber i` with the intersection of `simplexRelInterior (Fin 3)`
and the open Euclidean Voronoi cell of the standard basis vertex `Pi.single i 1` in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem pottsDominantChamber_eq_voronoi_inter (i : Fin 3) :
    pottsDominantChamber i = simplexRelInterior (Fin 3) ∩
      {p : Fin 3 → ℝ | ∀ j ≠ i,
        dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 (Pi.single i 1)) <
          dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 (Pi.single j 1))} := by
  have hdist_iff : ∀ (p : Fin 3 → ℝ) (a b : Fin 3),
      dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 (Pi.single a 1)) <
        dist (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 (Pi.single b 1)) ↔
        p b < p a := by
    intro p a b
    set xa : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 p - WithLp.toLp 2 (Pi.single a 1)
    set xb : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 p - WithLp.toLp 2 (Pi.single b 1)
    rw [dist_eq_norm, dist_eq_norm]
    have hsq_iff : ‖xa‖ < ‖xb‖ ↔ ‖xa‖ ^ 2 < ‖xb‖ ^ 2 :=
      ⟨fun h ↦ by nlinarith [norm_nonneg xa], fun h ↦ by nlinarith [norm_nonneg xb]⟩
    rw [hsq_iff, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hdiff : (∑ m : Fin 3, ‖xa m‖ ^ 2) - (∑ m : Fin 3, ‖xb m‖ ^ 2) = 2 * (p b - p a) := by
      simp only [xa, xb, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp <;> ring
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  ext p
  simp only [Set.mem_inter_iff, mem_simplexRelInterior_iff, Set.mem_ofPred_eq,
    mem_pottsDominantChamber_iff, hdist_iff]
  refine ⟨fun h ↦ ⟨⟨h.1, (pottsDominantChamber_subset_simplexRelInterior i h).2⟩,
    fun j hj ↦ (h.2 j hj).2⟩, fun ⟨⟨hp, hpos⟩, hlt⟩ ↦ ⟨hp, fun j hj ↦ ⟨hpos j, hlt j hj⟩⟩⟩

/-- Quotient-coordinate representation `(0, 1)^2` of the strictly `p_2`-dominant chamber
(`pottsDominantChamber 1`). -/
def pottsQuotChamber2 : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

theorem pottsQuotChamber2_def : pottsQuotChamber2 = Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := rfl

@[simp] theorem mem_pottsQuotChamber2_iff {z : ℝ × ℝ} :
    z ∈ pottsQuotChamber2 ↔ (0 < z.1 ∧ z.1 < 1) ∧ (0 < z.2 ∧ z.2 < 1) := Iff.rfl

/-- `v ∈ pottsDominantChamber 1` iff `v ∈ simplexRelInterior (Fin 3)` and
`toQuotientCoords v ∈ pottsQuotChamber2`. -/
theorem mem_pottsDominantChamber_one_iff {v : Fin 3 → ℝ} :
    v ∈ pottsDominantChamber 1 ↔
      v ∈ simplexRelInterior (Fin 3) ∧ toQuotientCoords v ∈ pottsQuotChamber2 := by
  refine ⟨fun hv ↦ ?_, fun ⟨hv, hz⟩ ↦ ?_⟩
  · have hri := pottsDominantChamber_subset_simplexRelInterior 1 hv
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    exact ⟨hri, ⟨⟨div_pos (hri.2 0) (hri.2 1), (div_lt_one (hri.2 1)).mpr (hv.2 0 h01).2⟩,
      ⟨div_pos (hri.2 2) (hri.2 1), (div_lt_one (hri.2 1)).mpr (hv.2 2 h21).2⟩⟩⟩
  · refine ⟨hv.1, fun j hj ↦ ⟨hv.2 j, ?_⟩⟩
    fin_cases j
    · exact (div_lt_one (hv.2 1)).mp hz.1.2
    · exact (hj rfl).elim
    · exact (div_lt_one (hv.2 1)).mp hz.2.2

/-- One step of `pottsQuotRecursion θ t 1` maps `(pottsXMinus θ, 1)` into `pottsQuotChamber2` for
`t > 0` and `θ > 4`. -/
theorem pottsQuotRecursion_saddle_mem_chamber2 {θ t : ℝ} (ht : 0 < t) (hθ : 4 < θ) :
    pottsQuotRecursion θ t 1 (pottsXMinus θ, 1) ∈ pottsQuotChamber2 := by
  have hθ_pos : 0 < θ := by linarith
  have hθ0 : 1 + 2 * Real.sqrt 2 < θ := three_lt_one_add_two_mul_sqrt_two.2.trans hθ
  have hfp := homRecursion_pottsFixedMinus hθ0 0
  have hstep : timeDepHomRecursion (pottsTransfer θ) 2 t 1 (pottsFixedMinus θ 0) =
      spinFlipFieldMap (Fin 3) t 1 (pottsFixedMinus θ 0) := by
    rw [timeDepHomRecursion_eq_spinFlipFieldMap_homRecursion, hfp]
  have hconj := toQuotientCoords_timeDepHomRecursion hθ_pos ht 1
    (pottsFixedMinus_mem_simplexRelInterior hθ0 0)
  rw [toQuotientCoords_pottsFixedMinus_zero hθ0, hstep] at hconj
  rw [← hconj]
  have hden := sum_spinFlipProb_mul_pos 1
    (Or.inr ⟨ht.le, pottsFixedMinus_mem_simplexRelInterior hθ0 0⟩)
  have hP1 : spinFlipProb (Fin 3) t 1 1 ≠ 0 := (spinFlipProb_pos ht 1 1).ne'
  have hxm_pos : 0 < pottsXMinus θ := pottsXMinus_pos hθ0
  have hxm_lt : pottsXMinus θ < 1 := (pottsXMinus_mem_Ioo_of_four_lt hθ).2
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hc1 : (toQuotientCoords (spinFlipFieldMap (Fin 3) t 1 (pottsFixedMinus θ 0))).1 =
      pottsM t * pottsXMinus θ := by
    rw [toQuotientCoords_fst, spinFlipFieldMap_apply, spinFlipFieldMap_apply,
      div_div_div_cancel_right₀ hden.ne', pottsFixedMinus_self,
      pottsFixedMinus_of_ne θ h01, pottsM_eq_spinFlipProb_div t h01]
    have hd : pottsXMinus θ + 2 ≠ 0 := by linarith
    field_simp [hP1, hd]
  have hc2 : (toQuotientCoords (spinFlipFieldMap (Fin 3) t 1 (pottsFixedMinus θ 0))).2 =
      pottsM t := by
    rw [toQuotientCoords_snd, spinFlipFieldMap_apply, spinFlipFieldMap_apply,
      div_div_div_cancel_right₀ hden.ne', pottsFixedMinus_of_ne θ h01,
      pottsFixedMinus_of_ne θ (by decide : (0 : Fin 3) ≠ 2),
      pottsM_eq_spinFlipProb_div t h21]
    have hd : pottsXMinus θ + 2 ≠ 0 := by linarith
    field_simp [hP1, hd]
  obtain ⟨hm0, hm1⟩ := pottsM_mem_Ioo ht
  rw [mem_pottsQuotChamber2_iff, hc1, hc2]
  exact ⟨⟨mul_pos hm0 hxm_pos, by nlinarith⟩, ⟨hm0, hm1⟩⟩

/-- One step of `pottsQuotRecursion θ t 1` maps `(1, 1)` into `pottsQuotChamber2` for `t > 0` and
`θ > -2`. -/
theorem pottsQuotRecursion_free_mem_chamber2 {θ t : ℝ} (ht : 0 < t) (hθ : -2 < θ) :
    pottsQuotRecursion θ t 1 (1, 1) ∈ pottsQuotChamber2 := by
  obtain ⟨hm0, hm1⟩ := pottsM_mem_Ioo ht
  have hden : (1 : ℝ) + 1 + θ ≠ 0 := by linarith
  have hg1 : pottsQuotG1 θ (1, 1) = 1 := by rw [pottsQuotG1]; field_simp [hden]; ring
  have hg2 : pottsQuotG2 θ (1, 1) = 1 := by rw [pottsQuotG2]; field_simp [hden]; ring
  rw [pottsQuotRecursion_one, hg1, hg2, mul_one, mem_pottsQuotChamber2_iff]
  exact ⟨⟨hm0, hm1⟩, ⟨hm0, hm1⟩⟩

/-- Forward invariance `Set.MapsTo (pottsQuotRecursion θ t 1) pottsQuotChamber2 pottsQuotChamber2`
of the strictly `p_2`-dominant chamber for `t > 0` and `θ > 1`. -/
theorem mapsTo_pottsQuotRecursion_pottsQuotChamber2 {θ t : ℝ} (ht : 0 < t) (hθ : 1 < θ) :
    Set.MapsTo (pottsQuotRecursion θ t 1) pottsQuotChamber2 pottsQuotChamber2 := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  obtain ⟨hm0, hm1⟩ := pottsM_mem_Ioo ht
  have hden : 0 < x + y + θ := by linarith
  have hg1_pos : 0 < pottsQuotG1 θ (x, y) := by
    rw [pottsQuotG1]; exact sq_pos_of_pos (div_pos (by nlinarith) hden)
  have hg2_pos : 0 < pottsQuotG2 θ (x, y) := by
    rw [pottsQuotG2]; exact sq_pos_of_pos (div_pos (by nlinarith) hden)
  have hg1_lt : pottsQuotG1 θ (x, y) < 1 := by
    rw [pottsQuotG1]
    have hr0 : 0 < (θ * x + y + 1) / (x + y + θ) := div_pos (by nlinarith) hden
    have hr1 : (θ * x + y + 1) / (x + y + θ) < 1 := (div_lt_one hden).mpr (by nlinarith)
    nlinarith
  have hg2_lt : pottsQuotG2 θ (x, y) < 1 := by
    rw [pottsQuotG2]
    have hr0 : 0 < (x + θ * y + 1) / (x + y + θ) := div_pos (by nlinarith) hden
    have hr1 : (x + θ * y + 1) / (x + y + θ) < 1 := (div_lt_one hden).mpr (by nlinarith)
    nlinarith
  rw [pottsQuotRecursion_one, mem_pottsQuotChamber2_iff]
  exact ⟨⟨mul_pos hm0 hg1_pos, by nlinarith⟩, ⟨mul_pos hm0 hg2_pos, by nlinarith⟩⟩

/-- Induced one-dimensional diagonal recursion
`d_t(x) = m_t (((θ + 1) x + 1) / (2 x + θ))^2`. -/
noncomputable def pottsDiagMap (θ t x : ℝ) : ℝ :=
  pottsM t * (((θ + 1) * x + 1) / (2 * x + θ)) ^ 2

theorem pottsDiagMap_def (θ t x : ℝ) :
    pottsDiagMap θ t x = pottsM t * (((θ + 1) * x + 1) / (2 * x + θ)) ^ 2 := rfl

/-- Diagonal equivariance
`pottsQuotRecursion θ t 1 (x, x) = (pottsDiagMap θ t x, pottsDiagMap θ t x)`. -/
theorem pottsQuotRecursion_one_diag (θ t x : ℝ) :
    pottsQuotRecursion θ t 1 (x, x) = (pottsDiagMap θ t x, pottsDiagMap θ t x) := by
  ext <;> simp only [pottsQuotRecursion_one, pottsQuotG1, pottsQuotG2, pottsDiagMap] <;>
    congr 2 <;> ring

theorem iterate_pottsQuotRecursion_one_diag (θ t x : ℝ) (n : ℕ) :
    (pottsQuotRecursion θ t 1)^[n] (x, x) =
      ((pottsDiagMap θ t)^[n] x, (pottsDiagMap θ t)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pottsQuotRecursion_one_diag,
      Function.iterate_succ_apply']

private theorem hasDerivAt_of_eq {f : ℝ → ℝ} {d₁ d₂ x : ℝ} (h : HasDerivAt f d₁ x)
    (heq : d₁ = d₂) : HasDerivAt f d₂ x := heq ▸ h

/-- Explicit partial derivatives of `pottsQuotRecursion θ t 1` in both quotient coordinates. -/
theorem hasDerivAt_pottsQuotRecursion_one_partials {θ t x y : ℝ} (hden : x + y + θ ≠ 0) :
    HasDerivAt (fun u ↦ (pottsQuotRecursion θ t 1 (u, y)).1)
      (2 * (θ - 1) * pottsM t * (θ * x + 1 + y) * (θ + 1 + y) / (x + θ + y) ^ 3) x ∧
    HasDerivAt (fun v ↦ (pottsQuotRecursion θ t 1 (x, v)).1)
      (2 * (θ - 1) * pottsM t * (θ * x + 1 + y) * (1 - x) / (x + θ + y) ^ 3) y ∧
    HasDerivAt (fun u ↦ (pottsQuotRecursion θ t 1 (u, y)).2)
      (2 * (θ - 1) * pottsM t * (x + 1 + θ * y) * (1 - y) / (x + θ + y) ^ 3) x ∧
    HasDerivAt (fun v ↦ (pottsQuotRecursion θ t 1 (x, v)).2)
      (2 * (θ - 1) * pottsM t * (x + 1 + θ * y) * (θ + x + 1) / (x + θ + y) ^ 3) y := by
  have hden' : x + θ + y ≠ 0 := fun h ↦ hden (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hq := (((hasDerivAt_id' x).const_mul θ |>.add_const y |>.add_const 1).fun_div
      ((hasDerivAt_id' x).add_const y |>.add_const θ) hden)
    refine hasDerivAt_of_eq ((hq.fun_pow 2).const_mul (pottsM t)) ?_
    push_cast; field_simp [hden, hden']; ring
  · have hq := (((hasDerivAt_id' y).const_add (θ * x) |>.add_const 1).fun_div
      ((hasDerivAt_id' y).const_add x |>.add_const θ) hden)
    refine hasDerivAt_of_eq ((hq.fun_pow 2).const_mul (pottsM t)) ?_
    push_cast; field_simp [hden, hden']; ring
  · have hq := (((hasDerivAt_id' x).add_const (θ * y) |>.add_const 1).fun_div
      ((hasDerivAt_id' x).add_const y |>.add_const θ) hden)
    refine hasDerivAt_of_eq ((hq.fun_pow 2).const_mul (pottsM t)) ?_
    push_cast; field_simp [hden, hden']; ring
  · have hq := (((hasDerivAt_id' y).const_mul θ |>.const_add x |>.add_const 1).fun_div
      ((hasDerivAt_id' y).const_add x |>.add_const θ) hden)
    refine hasDerivAt_of_eq ((hq.fun_pow 2).const_mul (pottsM t)) ?_
    push_cast; field_simp [hden, hden']; ring

private theorem monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : MonotoneOn f (Set.Icc a b) := by
  intro x₁ hx₁ x₂ hx₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hsub : Set.Icc x₁ x₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc hx₁.1 hx₂.2
    have hcont : ContinuousOn f (Set.Icc x₁ x₂) := fun x hx ↦
      (hderiv x (hsub hx)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      fun x hx ↦ hderiv x (hsub (Set.Ioo_subset_Icc_self hx))
    have hfc : 0 ≤ f' c := hnonneg c ⟨hx₁.1.trans_lt hc.1, hc.2.trans_le hx₂.2⟩
    have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hslope
    linarith [mul_nonneg hfc hpos.le]

/-- Componentwise monotonicity of `pottsQuotRecursion θ t 1` on `[0, 1]^2` (and hence on
`pottsQuotChamber2 = (0, 1)^2`) for `t ≥ 0` and `θ > 1`. -/
theorem pottsQuotRecursion_one_mono_Icc {θ t : ℝ} (ht : 0 ≤ t) (hθ : 1 < θ) {z w : ℝ × ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (h1 : z.1 ≤ w.1) (h2 : z.2 ≤ w.2) :
    (pottsQuotRecursion θ t 1 z).1 ≤ (pottsQuotRecursion θ t 1 w).1 ∧
      (pottsQuotRecursion θ t 1 z).2 ≤ (pottsQuotRecursion θ t 1 w).2 := by
  have hm_nonneg : 0 ≤ pottsM t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · exact (pottsM_pos ht_pos).le
  have h1_x : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      MonotoneOn (fun u ↦ (pottsQuotRecursion θ t 1 (u, y)).1) (Set.Icc 0 1) := fun y hy ↦
    monotoneOn_of_hasDerivAt_nonneg
      (fun u hu ↦ (hasDerivAt_pottsQuotRecursion_one_partials (by linarith [hu.1, hy.1])).1)
      fun u hu ↦ div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hm_nonneg)
        (by nlinarith [hu.1, hy.1])) (by linarith [hy.1])) (pow_nonneg (by linarith [hu.1, hy.1]) 3)
  have h1_y : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      MonotoneOn (fun v ↦ (pottsQuotRecursion θ t 1 (x, v)).1) (Set.Icc 0 1) := fun x hx ↦
    monotoneOn_of_hasDerivAt_nonneg
      (fun v hv ↦ (hasDerivAt_pottsQuotRecursion_one_partials (by linarith [hx.1, hv.1])).2.1)
      fun v hv ↦ div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hm_nonneg)
        (by nlinarith [hx.1, hv.1])) (by linarith [hx.2])) (pow_nonneg (by linarith [hx.1, hv.1]) 3)
  have h2_x : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      MonotoneOn (fun u ↦ (pottsQuotRecursion θ t 1 (u, y)).2) (Set.Icc 0 1) := fun y hy ↦
    monotoneOn_of_hasDerivAt_nonneg
      (fun u hu ↦ (hasDerivAt_pottsQuotRecursion_one_partials (by linarith [hu.1, hy.1])).2.2.1)
      fun u hu ↦ div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hm_nonneg)
        (by nlinarith [hu.1, hy.1])) (by linarith [hy.2])) (pow_nonneg (by linarith [hu.1, hy.1]) 3)
  have h2_y : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      MonotoneOn (fun v ↦ (pottsQuotRecursion θ t 1 (x, v)).2) (Set.Icc 0 1) := fun x hx ↦
    monotoneOn_of_hasDerivAt_nonneg
      (fun v hv ↦ (hasDerivAt_pottsQuotRecursion_one_partials (by linarith [hx.1, hv.1])).2.2.2)
      fun v hv ↦ div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hm_nonneg)
        (by nlinarith [hx.1, hv.1])) (by linarith [hx.1])) (pow_nonneg (by linarith [hx.1, hv.1]) 3)
  exact ⟨(h1_x z.2 hz.2 hz.1 hw.1 h1).trans (h1_y w.1 hw.1 hz.2 hw.2 h2),
    (h2_x z.2 hz.2 hz.1 hw.1 h1).trans (h2_y w.1 hw.1 hz.2 hw.2 h2)⟩

/-- Componentwise monotonicity of `pottsQuotRecursion θ t 1` on `pottsQuotChamber2 = (0, 1)^2`. -/
theorem pottsQuotRecursion_one_mono {θ t : ℝ} (ht : 0 < t) (hθ : 1 < θ) {z w : ℝ × ℝ}
    (hz : z ∈ pottsQuotChamber2) (hw : w ∈ pottsQuotChamber2) (h1 : z.1 ≤ w.1) (h2 : z.2 ≤ w.2) :
    (pottsQuotRecursion θ t 1 z).1 ≤ (pottsQuotRecursion θ t 1 w).1 ∧
      (pottsQuotRecursion θ t 1 z).2 ≤ (pottsQuotRecursion θ t 1 w).2 :=
  pottsQuotRecursion_one_mono_Icc ht.le hθ
    ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩ h1 h2

/-- Conditional global basin convergence in `pottsQuotChamber2`: if `pottsDiagMap θ t` has a
unique fixed point `ρ ∈ (0, 1)`, then every trajectory `(pottsQuotRecursion θ t 1)^[n] z₀` starting
in `pottsQuotChamber2` converges to `(ρ, ρ)` as `n → ∞`. -/
theorem tendsto_iterate_pottsQuotRecursion_one_of_unique_diag {θ t ρ : ℝ} (ht : 0 < t)
    (hθ : 1 < θ) (hρ : ∀ x, x ∈ Set.Ioo 0 1 ∧ pottsDiagMap θ t x = x ↔ x = ρ) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ pottsQuotChamber2) :
    Tendsto (fun n ↦ (pottsQuotRecursion θ t 1)^[n] z₀) atTop (𝓝 (ρ, ρ)) := by
  obtain ⟨hm0, hm1⟩ := pottsM_mem_Ioo ht
  have hd_mono : MonotoneOn (pottsDiagMap θ t) (Set.Icc 0 1) := fun x hx y hy hxy ↦ by
    have h := pottsQuotRecursion_one_mono_Icc (z := (x, x)) (w := (y, y)) ht.le hθ ⟨hx, hx⟩ ⟨hy, hy⟩
      hxy hxy
    rw [pottsQuotRecursion_one_diag, pottsQuotRecursion_one_diag] at h
    exact h.1
  have hd0 : pottsDiagMap θ t 0 = pottsM t / θ ^ 2 := by
    rw [pottsDiagMap]; field_simp [(zero_lt_one.trans hθ).ne']; ring
  have hd1 : pottsDiagMap θ t 1 = pottsM t := by
    have hden : (2 : ℝ) * 1 + θ ≠ 0 := by linarith
    rw [pottsDiagMap]; field_simp [hden]; ring
  have hd0_pos : 0 < pottsM t / θ ^ 2 := div_pos hm0 (sq_pos_of_pos (zero_lt_one.trans hθ))
  have hd0_lt_1 : pottsM t / θ ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_pos (zero_lt_one.trans hθ))).mpr (by nlinarith)
  have hd_maps : Set.MapsTo (pottsDiagMap θ t) (Set.Icc 0 1) (Set.Icc 0 1) := fun x hx ↦
    ⟨(hd0_pos.le.trans_eq hd0.symm).trans (hd_mono ⟨le_rfl, zero_le_one⟩ hx hx.1),
      (hd_mono hx ⟨zero_le_one, le_rfl⟩ hx.2).trans (hd1.le.trans hm1.le)⟩
  let a : ℕ → ℝ := fun n ↦ (pottsDiagMap θ t)^[n] 0
  let b : ℕ → ℝ := fun n ↦ (pottsDiagMap θ t)^[n] 1
  have ha_mem : ∀ n, a n ∈ Set.Icc 0 1 := fun n ↦
    hd_maps.iterate n (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
  have hb_mem : ∀ n, b n ∈ Set.Icc 0 1 := fun n ↦
    hd_maps.iterate n (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun n ↦ by
    induction n with
    | zero => simp [a, hd0, hd0_pos.le]
    | succ n ih =>
      change (pottsDiagMap θ t)^[n + 1] 0 ≤ (pottsDiagMap θ t)^[n + 2] 0
      rw [Function.iterate_succ_apply' _ n, Function.iterate_succ_apply' _ (n + 1)]
      exact hd_mono (ha_mem n) (ha_mem (n + 1)) ih
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun n ↦ by
    induction n with
    | zero => simp [b, hd1, hm1.le]
    | succ n ih =>
      change (pottsDiagMap θ t)^[n + 2] 1 ≤ (pottsDiagMap θ t)^[n + 1] 1
      conv_lhs => rw [Function.iterate_succ_apply']
      conv_rhs => rw [Function.iterate_succ_apply']
      exact hd_mono (hb_mem (n + 1)) (hb_mem n) ih
  have ha_le_m : ∀ n, a n ≤ pottsM t := fun n ↦ by
    cases n with
    | zero => exact hm0.le
    | succ n =>
      simpa [a, Function.iterate_succ_apply', hd1] using
        hd_mono (ha_mem n) ⟨zero_le_one, le_rfl⟩ (ha_mem n).2
  have hb_ge_d0 : ∀ n, pottsM t / θ ^ 2 ≤ b n := fun n ↦ by
    cases n with
    | zero => exact hd0_lt_1.le
    | succ n =>
      simpa [b, Function.iterate_succ_apply', hd0] using
        hd_mono ⟨le_rfl, zero_le_one⟩ (hb_mem n) (hb_mem n).1
  have hbdd_a : BddAbove (Set.range a) := ⟨pottsM t, by rintro _ ⟨n, rfl⟩; exact ha_le_m n⟩
  have hbdd_b : BddBelow (Set.range b) := ⟨pottsM t / θ ^ 2, by rintro _ ⟨n, rfl⟩; exact hb_ge_d0 n⟩
  set α : ℝ := ⨆ n, a n
  set β : ℝ := ⨅ n, b n
  have hta : Tendsto a atTop (𝓝 α) := tendsto_atTop_ciSup ha_mono hbdd_a
  have htb : Tendsto b atTop (𝓝 β) := tendsto_atTop_ciInf hb_anti hbdd_b
  have hα_mem : α ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le (by simpa [a, hd0] using hd0_pos)
    (le_ciSup hbdd_a 1), (ciSup_le ha_le_m).trans_lt hm1⟩
  have hβ_mem : β ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le hd0_pos (le_ciInf hb_ge_d0),
    (ciInf_le hbdd_b 1).trans_lt (by simpa [b, hd1] using hm1)⟩
  have hcont_d : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt (pottsDiagMap θ t) x := fun x hx ↦ by
    have hden : 2 * x + θ ≠ 0 := by linarith [hx.1]
    exact continuous_const.continuousAt.mul
      ((((continuous_const.mul continuous_id).add continuous_const).continuousAt.div
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt hden).pow 2)
  have hα_eq : α = ρ := by
    refine (hρ α).mp ⟨hα_mem, ?_⟩
    have h1 := (hcont_d α hα_mem).tendsto.comp hta
    have h2 : Tendsto (pottsDiagMap θ t ∘ a) atTop (𝓝 α) :=
      ((tendsto_add_atTop_iff_nat 1).mpr hta).congr fun n ↦
        Function.iterate_succ_apply' (pottsDiagMap θ t) n 0
    exact tendsto_nhds_unique h1 h2
  have hβ_eq : β = ρ := by
    refine (hρ β).mp ⟨hβ_mem, ?_⟩
    have h1 := (hcont_d β hβ_mem).tendsto.comp htb
    have h2 : Tendsto (pottsDiagMap θ t ∘ b) atTop (𝓝 β) :=
      ((tendsto_add_atTop_iff_nat 1).mpr htb).congr fun n ↦
        Function.iterate_succ_apply' (pottsDiagMap θ t) n 1
    exact tendsto_nhds_unique h1 h2
  rw [hα_eq] at hta
  rw [hβ_eq] at htb
  have hsqueeze : ∀ n : ℕ,
      (pottsQuotRecursion θ t 1)^[n] z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      a n ≤ ((pottsQuotRecursion θ t 1)^[n] z₀).1 ∧
      ((pottsQuotRecursion θ t 1)^[n] z₀).1 ≤ b n ∧
      a n ≤ ((pottsQuotRecursion θ t 1)^[n] z₀).2 ∧
      ((pottsQuotRecursion θ t 1)^[n] z₀).2 ≤ b n := by
    intro n; induction n with
    | zero =>
      exact ⟨⟨⟨hz₀.1.1.le, hz₀.1.2.le⟩, ⟨hz₀.2.1.le, hz₀.2.2.le⟩⟩,
        hz₀.1.1.le, hz₀.1.2.le, hz₀.2.1.le, hz₀.2.2.le⟩
    | succ n ih =>
      obtain ⟨hzn, hal1, hlb1, hal2, hlb2⟩ := ih
      have hlo := pottsQuotRecursion_one_mono_Icc (z := (a n, a n)) ht.le hθ ⟨ha_mem n, ha_mem n⟩
        hzn hal1 hal2
      have hhi := pottsQuotRecursion_one_mono_Icc (w := (b n, b n)) ht.le hθ hzn
        ⟨hb_mem n, hb_mem n⟩ hlb1 hlb2
      rw [← iterate_pottsQuotRecursion_one_diag] at hlo hhi
      simp only [Function.iterate_succ_apply'] at hlo hhi ⊢
      have ha_next : ((pottsQuotRecursion θ t 1)^[n + 1] (0, 0)) = (a (n + 1), a (n + 1)) :=
        iterate_pottsQuotRecursion_one_diag θ t 0 (n + 1)
      have hb_next : ((pottsQuotRecursion θ t 1)^[n + 1] (1, 1)) = (b (n + 1), b (n + 1)) :=
        iterate_pottsQuotRecursion_one_diag θ t 1 (n + 1)
      simp only [Function.iterate_succ_apply'] at ha_next hb_next
      rw [ha_next] at hlo; rw [hb_next] at hhi
      exact ⟨⟨⟨(ha_mem (n + 1)).1.trans hlo.1, hhi.1.trans (hb_mem (n + 1)).2⟩,
        ⟨(ha_mem (n + 1)).1.trans hlo.2, hhi.2.trans (hb_mem (n + 1)).2⟩⟩,
        hlo.1, hhi.1, hlo.2, hhi.2⟩
  exact Tendsto.prodMk_nhds
    (tendsto_of_tendsto_of_tendsto_of_le_of_le hta htb (fun n ↦ (hsqueeze n).2.1)
      fun n ↦ (hsqueeze n).2.2.1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le hta htb (fun n ↦ (hsqueeze n).2.2.2.1)
      fun n ↦ (hsqueeze n).2.2.2.2)

/-! ### 4. Unique Diagonal Fixed Point and Global Basin Deformation (Proposition 3) -/

/-- Auxiliary ratio `h(x) = ((θ + 1) x + 1)^2 / (x (2 x + θ)^2)` rewriting `pottsDiagMap θ t x = x`
as `h(x) = m_t⁻¹`. -/
noncomputable def pottsDiagAux (θ x : ℝ) : ℝ :=
  ((θ + 1) * x + 1) ^ 2 / (x * (2 * x + θ) ^ 2)

theorem pottsDiagAux_def (θ x : ℝ) :
    pottsDiagAux θ x = ((θ + 1) * x + 1) ^ 2 / (x * (2 * x + θ) ^ 2) := rfl

/-- Auxiliary quadratic `p_θ(x) = 2 (θ + 1) x^2 - (θ^2 + θ - 6) x + θ` controlling the sign of
`deriv (pottsDiagAux θ)`. -/
def pottsDiagQuad (θ x : ℝ) : ℝ :=
  2 * (θ + 1) * x ^ 2 - (θ ^ 2 + θ - 6) * x + θ

theorem pottsDiagQuad_def (θ x : ℝ) :
    pottsDiagQuad θ x = 2 * (θ + 1) * x ^ 2 - (θ ^ 2 + θ - 6) * x + θ := rfl

private theorem pottsDiagMap_eq_self_iff {θ t x : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hx : 0 < x) :
    pottsDiagMap θ t x = x ↔ pottsDiagAux θ x = (pottsM t)⁻¹ := by
  have hm : pottsM t ≠ 0 := (pottsM_pos ht).ne'
  have hd : 2 * x + θ ≠ 0 := by linarith
  rw [pottsDiagMap, pottsDiagAux, div_pow]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · field_simp [hm, hx.ne', hd] at h ⊢; linarith
  · field_simp [hm, hx.ne', hd] at h ⊢; linarith

private theorem hasDerivAt_pottsDiagAux {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (pottsDiagAux θ)
      (-(((θ + 1) * x + 1) * pottsDiagQuad θ x) / (x ^ 2 * (2 * x + θ) ^ 3)) x := by
  have hd1 : 2 * x + θ ≠ 0 := by linarith
  have hd2 : x * (2 * x + θ) ^ 2 ≠ 0 := mul_ne_zero hx.ne' (pow_ne_zero 2 hd1)
  have hnum := (((hasDerivAt_id' x).const_mul (θ + 1) |>.add_const 1).fun_pow 2)
  have hden := (hasDerivAt_id' x).fun_mul
    (((hasDerivAt_id' x).const_mul 2 |>.add_const θ).fun_pow 2)
  refine hasDerivAt_of_eq (hnum.fun_div hden hd2) ?_
  rw [pottsDiagQuad]
  push_cast; field_simp [hx.ne', hd1]; ring

/-- For `t > 0` and `θ > 4`, `pottsDiagMap θ t` has a unique fixed point `ρ` in `(0, 1)`. -/
theorem existsUnique_pottsDiagMap_fixedPoint {θ t : ℝ} (ht : 0 < t) (hθ : 4 < θ) :
    ∃! ρ : ℝ, ρ ∈ Set.Ioo 0 1 ∧ pottsDiagMap θ t ρ = ρ := by
  have hθ0 : 0 < θ := by linarith
  obtain ⟨hm0, hm1⟩ := pottsM_mem_Ioo ht
  have hminv : 1 < (pottsM t)⁻¹ := one_lt_inv₀ hm0 |>.mpr hm1
  have hp0 : 0 < pottsDiagQuad θ 0 := by simpa [pottsDiagQuad] using hθ0
  have hp1 : pottsDiagQuad θ 1 < 0 := by
    have heq : pottsDiagQuad θ 1 = -(θ - 4) * (θ + 2) := by rw [pottsDiagQuad]; ring
    rw [heq]; nlinarith
  have hp_cont : Continuous (pottsDiagQuad θ) := by
    unfold pottsDiagQuad; fun_prop
  obtain ⟨α, hα_mem, hα_root⟩ : ∃ α ∈ Set.Ioo (0 : ℝ) 1, pottsDiagQuad θ α = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Ioo (pottsDiagQuad θ 1) (pottsDiagQuad θ 0) := ⟨hp1, hp0⟩
    obtain ⟨α, hα, hval⟩ := intermediate_value_Ioo' zero_le_one hp_cont.continuousOn hmem
    exact ⟨α, hα, hval⟩
  set β : ℝ := θ / (2 * (θ + 1) * α)
  have hα_pos : 0 < α := hα_mem.1
  have hα_lt1 : α < 1 := hα_mem.2
  have hp_fac : ∀ x : ℝ, pottsDiagQuad θ x = 2 * (θ + 1) * (x - α) * (x - β) := fun x ↦ by
    have h2θ : 2 * (θ + 1) ≠ 0 := by linarith
    rw [pottsDiagQuad] at hα_root ⊢
    simp only [β]
    field_simp [h2θ, hα_pos.ne']
    linear_combination x * hα_root
  have hβ_gt1 : 1 < β := by
    have hp1' := hp1
    rw [hp_fac 1] at hp1'
    have hpos_fac : 0 < 2 * (θ + 1) * (1 - α) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hh_anti : StrictAntiOn (pottsDiagAux θ) (Set.Ioc 0 α) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hcont : ContinuousOn (pottsDiagAux θ) (Set.Icc x₁ x₂) := fun x hx ↦
      (hasDerivAt_pottsDiagAux hθ0 (hx₁.1.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (pottsDiagAux θ) _ hlt hcont
      fun x hx ↦ hasDerivAt_pottsDiagAux hθ0 (hx₁.1.trans_le hx.1.le)
    have hc_pos : 0 < c := hx₁.1.trans hc.1
    have hc_lt_α : c < α := hc.2.trans_le hx₂.2
    have hpc_pos : 0 < pottsDiagQuad θ c := by
      rw [hp_fac c]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
    have hderiv_neg :
        -(((θ + 1) * c + 1) * pottsDiagQuad θ c) / (c ^ 2 * (2 * c + θ) ^ 3) < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by nlinarith) hpc_pos)) (by positivity)
    have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hslope
    nlinarith
  have hh_mono : StrictMonoOn (pottsDiagAux θ) (Set.Icc α 1) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hcont : ContinuousOn (pottsDiagAux θ) (Set.Icc x₁ x₂) := fun x hx ↦
      (hasDerivAt_pottsDiagAux hθ0
        (hα_pos.trans_le (hx₁.1.trans hx.1))).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (pottsDiagAux θ) _ hlt hcont
      fun x hx ↦ hasDerivAt_pottsDiagAux hθ0 (hα_pos.trans_le (hx₁.1.trans hx.1.le))
    have hc_gt_α : α < c := hx₁.1.trans_lt hc.1
    have hc_lt_1 : c < 1 := hc.2.trans_le hx₂.2
    have hpc_neg : pottsDiagQuad θ c < 0 := by
      rw [hp_fac c]
      exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
    have hderiv_pos :
        0 < -(((θ + 1) * c + 1) * pottsDiagQuad θ c) / (c ^ 2 * (2 * c + θ) ^ 3) :=
      div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (by nlinarith [hα_pos]) hpc_neg))
        (by have : 0 < c := hα_pos.trans hc_gt_α; positivity)
    have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hslope
    nlinarith
  have hh1 : pottsDiagAux θ 1 = 1 := by
    have hd : (2 : ℝ) * 1 + θ ≠ 0 := by linarith
    rw [pottsDiagAux]; field_simp [hd]; ring
  have hhα_lt : pottsDiagAux θ α < (pottsM t)⁻¹ := by
    have hle : pottsDiagAux θ α ≤ pottsDiagAux θ 1 :=
      hh_mono.monotoneOn ⟨le_rfl, hα_lt1.le⟩ ⟨hα_lt1.le, le_rfl⟩ hα_lt1.le
    linarith [hh1]
  set x₀ : ℝ := min (α / 2) (pottsM t / (2 * (θ + 2) ^ 2))
  have hx₀_pos : 0 < x₀ := lt_min (by linarith) (div_pos hm0 (by positivity))
  have hx₀_lt_α : x₀ < α := (min_le_left _ _).trans_lt (by linarith)
  have hx₀_lt_1 : x₀ < 1 := hx₀_lt_α.trans hα_lt1
  have hhx₀_gt : (pottsM t)⁻¹ < pottsDiagAux θ x₀ := by
    have hnum_gt : 1 < ((θ + 1) * x₀ + 1) ^ 2 := by
      have : 0 < (θ + 1) * x₀ := mul_pos (by linarith) hx₀_pos
      nlinarith
    have hden_le : x₀ * (2 * x₀ + θ) ^ 2 ≤ pottsM t / 2 := by
      have h1 : x₀ ≤ pottsM t / (2 * (θ + 2) ^ 2) := min_le_right _ _
      have h2 : (2 * x₀ + θ) ^ 2 ≤ (θ + 2) ^ 2 := by nlinarith
      calc x₀ * (2 * x₀ + θ) ^ 2 ≤ x₀ * (θ + 2) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 hx₀_pos.le
        _ ≤ (pottsM t / (2 * (θ + 2) ^ 2)) * (θ + 2) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = pottsM t / 2 := by field_simp [show θ + 2 ≠ 0 by linarith]
    have hden_pos : 0 < x₀ * (2 * x₀ + θ) ^ 2 := by positivity
    calc (pottsM t)⁻¹ < 2 * (pottsM t)⁻¹ := by linarith [inv_pos.mpr hm0]
      _ = 1 / (pottsM t / 2) := by field_simp [hm0.ne']
      _ ≤ 1 / (x₀ * (2 * x₀ + θ) ^ 2) := one_div_le_one_div_of_le hden_pos hden_le
      _ < pottsDiagAux θ x₀ := by
            rw [pottsDiagAux]; exact (div_lt_div_iff_of_pos_right hden_pos).mpr hnum_gt
  have hh_cont_x₀ : ContinuousOn (pottsDiagAux θ) (Set.Icc x₀ α) := fun x hx ↦
    (hasDerivAt_pottsDiagAux hθ0 (hx₀_pos.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨ρ, hρ_sub, hρ_val⟩ := intermediate_value_Ioo' hx₀_lt_α.le hh_cont_x₀ ⟨hhα_lt, hhx₀_gt⟩
  have hρ_mem : ρ ∈ Set.Ioo 0 1 := ⟨hx₀_pos.trans hρ_sub.1, hρ_sub.2.trans hα_lt1⟩
  refine ⟨ρ, ⟨hρ_mem, (pottsDiagMap_eq_self_iff ht hθ0 hρ_mem.1).mpr hρ_val⟩, ?_⟩
  rintro y ⟨hy_mem, hy_fp⟩
  have hy_aux : pottsDiagAux θ y = (pottsM t)⁻¹ :=
    (pottsDiagMap_eq_self_iff ht hθ0 hy_mem.1).mp hy_fp
  rcases lt_or_ge y α with hy_lt | hy_ge
  · exact hh_anti.injOn ⟨hy_mem.1, hy_lt.le⟩ ⟨hρ_mem.1, hρ_sub.2.le⟩ (hy_aux.trans hρ_val.symm)
  · exfalso
    have hle : pottsDiagAux θ y ≤ pottsDiagAux θ 1 :=
      hh_mono.monotoneOn ⟨hy_ge, hy_mem.2.le⟩ ⟨hα_lt1.le, le_rfl⟩ hy_mem.2.le
    linarith [hh1, hy_aux]

/-- Unique fixed point `ρ(θ, t) ∈ (0, 1)` of `pottsDiagMap θ t` for `t > 0` and `θ > 4`. -/
noncomputable def pottsDiagFixedPoint (θ t : ℝ) : ℝ :=
  if h : 0 < t ∧ 4 < θ then (existsUnique_pottsDiagMap_fixedPoint h.1 h.2).choose else 0

theorem pottsDiagFixedPoint_mem_Ioo {θ t : ℝ} (ht : 0 < t) (hθ : 4 < θ) :
    pottsDiagFixedPoint θ t ∈ Set.Ioo 0 1 := by
  have h : 0 < t ∧ 4 < θ := ⟨ht, hθ⟩
  simpa [pottsDiagFixedPoint, h] using (existsUnique_pottsDiagMap_fixedPoint ht hθ).choose_spec.1.1

theorem pottsDiagMap_pottsDiagFixedPoint {θ t : ℝ} (ht : 0 < t) (hθ : 4 < θ) :
    pottsDiagMap θ t (pottsDiagFixedPoint θ t) = pottsDiagFixedPoint θ t := by
  have h : 0 < t ∧ 4 < θ := ⟨ht, hθ⟩
  simpa [pottsDiagFixedPoint, h] using (existsUnique_pottsDiagMap_fixedPoint ht hθ).choose_spec.1.2

theorem eq_pottsDiagFixedPoint_of_fixedPoint {θ t x : ℝ} (ht : 0 < t) (hθ : 4 < θ)
    (hx : x ∈ Set.Ioo 0 1) (hfp : pottsDiagMap θ t x = x) : x = pottsDiagFixedPoint θ t := by
  have h : 0 < t ∧ 4 < θ := ⟨ht, hθ⟩
  simpa [pottsDiagFixedPoint, h] using
    (existsUnique_pottsDiagMap_fixedPoint ht hθ).choose_spec.2 x ⟨hx, hfp⟩

/-- Unconditional global orbit convergence in `pottsQuotChamber2 = (0, 1)^2` for `t > 0` and
`θ > 4`: every trajectory under `pottsQuotRecursion θ t 1` in `(0, 1)^2` converges to
`(pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t)`. -/
theorem tendsto_iterate_pottsQuotRecursion_one {θ t : ℝ} (ht : 0 < t) (hθ : 4 < θ)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ pottsQuotChamber2) :
    Tendsto (fun n ↦ (pottsQuotRecursion θ t 1)^[n] z₀) atTop
      (𝓝 (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t)) :=
  tendsto_iterate_pottsQuotRecursion_one_of_unique_diag ht (by linarith)
    (fun _ ↦ ⟨fun ⟨hx, hfp⟩ ↦ eq_pottsDiagFixedPoint_of_fixedPoint ht hθ hx hfp,
      fun h ↦ h ▸ ⟨pottsDiagFixedPoint_mem_Ioo ht hθ, pottsDiagMap_pottsDiagFixedPoint ht hθ⟩⟩)
    hz₀

/-- Uniqueness of the fixed point of `pottsQuotRecursion θ t 1` in `pottsQuotChamber2` for `t > 0`
and `θ > 4`. -/
theorem eq_diag_of_pottsQuotRecursion_one_fixedPoint {θ t : ℝ} (ht : 0 < t) (hθ : 4 < θ)
    {z : ℝ × ℝ} (hz : z ∈ pottsQuotChamber2) (hfp : pottsQuotRecursion θ t 1 z = z) :
    z = (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t) := by
  have hconst : ∀ n : ℕ, (pottsQuotRecursion θ t 1)^[n] z = z := fun n ↦
    Function.IsFixedPt.iterate hfp n
  have htend := tendsto_iterate_pottsQuotRecursion_one ht hθ hz
  simp_rw [hconst] at htend
  exact tendsto_nhds_unique tendsto_const_nhds htend

/-- Permutation equivariance of `timeDepHomRecursion (pottsTransfer θ) d t`. -/
theorem timeDepHomRecursion_pottsTransfer_comp_perm (θ : ℝ) (d : ℕ) (t : ℝ) (k : Fin 3)
    (v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    timeDepHomRecursion (pottsTransfer θ) d t k (v ∘ σ) =
      timeDepHomRecursion (pottsTransfer θ) d t (σ k) v ∘ σ := by
  have hprob : ∀ i j : Fin 3, spinFlipProb (Fin 3) t i j = spinFlipProb (Fin 3) t (σ i) (σ j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [spinFlipProb_self, spinFlipProb_self]
    · rw [spinFlipProb_of_ne t hij, spinFlipProb_of_ne t (σ.injective.ne hij)]
  ext i
  simp only [timeDepHomRecursion_eq_spinFlipFieldMap_homRecursion,
    homRecursion_pottsTransfer_comp_perm, spinFlipFieldMap_apply, Function.comp_apply]
  rw [hprob i k]
  congr 1
  simp_rw [hprob _ k]
  exact Equiv.sum_comp σ fun j ↦
    spinFlipProb (Fin 3) t j (σ k) * homRecursion (pottsTransfer θ) d v j

theorem iterate_timeDepHomRecursion_pottsTransfer_comp_perm (θ : ℝ) (d : ℕ) (t : ℝ) (k : Fin 3)
    (v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (n : ℕ) :
    (timeDepHomRecursion (pottsTransfer θ) d t k)^[n] (v ∘ σ) =
      (timeDepHomRecursion (pottsTransfer θ) d t (σ k))^[n] v ∘ σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, timeDepHomRecursion_pottsTransfer_comp_perm,
      Function.iterate_succ_apply']

/-- Unique fixed point `l^{(k)}(t)` of `timeDepHomRecursion (pottsTransfer θ) 2 t k` inside
`pottsDominantChamber k`, obtained from `(pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t)` by
transposing spin `1 : Fin 3` (`spin 2`) and spin `k`. -/
noncomputable def pottsTimeEvolvedLim (θ t : ℝ) (k : Fin 3) : Fin 3 → ℝ :=
  fromQuotientCoords (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t) ∘ Equiv.swap (1 : Fin 3) k

theorem pottsTimeEvolvedLim_def (θ t : ℝ) (k : Fin 3) :
    pottsTimeEvolvedLim θ t k =
      fromQuotientCoords (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t) ∘
        Equiv.swap (1 : Fin 3) k := rfl

@[simp] theorem pottsTimeEvolvedLim_one (θ t : ℝ) :
    pottsTimeEvolvedLim θ t 1 =
      fromQuotientCoords (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t) := by
  simp [pottsTimeEvolvedLim]

/-- Quotient involution `(x, y) ↦ (x / y, 1 / y)` induced by swapping coordinates `1` and `2`
(`spin 2` and `spin 3`). -/
noncomputable def quotientSwap23 (z : ℝ × ℝ) : ℝ × ℝ := (z.1 / z.2, 1 / z.2)

theorem quotientSwap23_def (z : ℝ × ℝ) : quotientSwap23 z = (z.1 / z.2, 1 / z.2) := rfl

/-- On `simplexRelInterior (Fin 3)`, swapping spins `1` and `2` acts on quotient coordinates via
`quotientSwap23`. -/
theorem toQuotientCoords_comp_swap_one_two {v : Fin 3 → ℝ} (hv : v ∈ simplexRelInterior (Fin 3)) :
    toQuotientCoords (v ∘ Equiv.swap (1 : Fin 3) 2) = quotientSwap23 (toQuotientCoords v) := by
  have hv1 : v 1 ≠ 0 := (hv.2 1).ne'
  have hv2 : v 2 ≠ 0 := (hv.2 2).ne'
  have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  ext <;> simp [toQuotientCoords, quotientSwap23, h0]
  field_simp [hv1, hv2]

/-- `pottsTimeEvolvedLim θ t k` lies in `pottsDominantChamber k` for all `t > 0`, `θ > 4`, and
`k : Fin 3`. -/
theorem pottsTimeEvolvedLim_mem_pottsDominantChamber {θ t : ℝ} (ht : 0 < t) (hθ : 4 < θ)
    (k : Fin 3) : pottsTimeEvolvedLim θ t k ∈ pottsDominantChamber k := by
  obtain ⟨hρ0, hρ1⟩ := pottsDiagFixedPoint_mem_Ioo ht hθ
  have h1 : pottsTimeEvolvedLim θ t 1 ∈ pottsDominantChamber 1 := by
    rw [pottsTimeEvolvedLim_one, mem_pottsDominantChamber_one_iff]
    refine ⟨fromQuotientCoords_mem_simplexRelInterior
      (z := (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t)) hρ0 hρ0, ?_⟩
    rw [toQuotientCoords_fromQuotientCoords (by linarith), mem_pottsQuotChamber2_iff]
    exact ⟨⟨hρ0, hρ1⟩, ⟨hρ0, hρ1⟩⟩
  refine ⟨mem_simplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩, fun j hj ↦ ?_⟩
  · simpa [pottsTimeEvolvedLim_def, pottsTimeEvolvedLim_one] using
      nonneg_of_mem_simplex h1.1 (Equiv.swap (1 : Fin 3) k i)
  · simpa [pottsTimeEvolvedLim] using
      (Equiv.sum_comp (Equiv.swap (1 : Fin 3) k) (pottsTimeEvolvedLim θ t 1)).trans
        (sum_eq_one_of_mem_simplex h1.1)
  · have hj' : Equiv.swap (1 : Fin 3) k j ≠ 1 := by
      intro heq; apply hj
      have := congr_arg (Equiv.swap (1 : Fin 3) k) heq
      simpa using this
    simpa [pottsTimeEvolvedLim] using h1.2 (Equiv.swap (1 : Fin 3) k j) hj'

/-- `pottsTimeEvolvedLim θ t k` is a fixed point of `timeDepHomRecursion (pottsTransfer θ) 2 t k`
for all `t > 0`, `θ > 4`, and `k : Fin 3`. -/
theorem timeDepHomRecursion_pottsTimeEvolvedLim {θ t : ℝ} (ht : 0 < t) (hθ : 4 < θ) (k : Fin 3) :
    timeDepHomRecursion (pottsTransfer θ) 2 t k (pottsTimeEvolvedLim θ t k) =
      pottsTimeEvolvedLim θ t k := by
  have hθ_pos : 0 < θ := by linarith
  obtain ⟨hρ0, _⟩ := pottsDiagFixedPoint_mem_Ioo ht hθ
  have hfp1 : timeDepHomRecursion (pottsTransfer θ) 2 t 1 (pottsTimeEvolvedLim θ t 1) =
      pottsTimeEvolvedLim θ t 1 := by
    have hri1 := fromQuotientCoords_mem_simplexRelInterior
      (z := (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t)) hρ0 hρ0
    have hri_img := timeDepHomRecursion_mem_simplexRelInterior (pottsTransfer_pos hθ_pos) 2
      ht 1 hri1.1
    rw [pottsTimeEvolvedLim_one]
    have hq := toQuotientCoords_timeDepHomRecursion hθ_pos ht 1 hri1
    rw [toQuotientCoords_fromQuotientCoords (by linarith), pottsQuotRecursion_one_diag,
      pottsDiagMap_pottsDiagFixedPoint ht hθ] at hq
    calc timeDepHomRecursion (pottsTransfer θ) 2 t 1
            (fromQuotientCoords (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t))
        = fromQuotientCoords (toQuotientCoords (timeDepHomRecursion (pottsTransfer θ) 2 t 1
            (fromQuotientCoords (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t)))) :=
          (fromQuotientCoords_toQuotientCoords hri_img).symm
      _ = fromQuotientCoords (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t) := by rw [hq]
  rw [pottsTimeEvolvedLim_def, ← pottsTimeEvolvedLim_one,
    timeDepHomRecursion_pottsTransfer_comp_perm, Equiv.swap_apply_right, hfp1]

/-- Uniqueness of the fixed point of `timeDepHomRecursion (pottsTransfer θ) 2 t k` inside
`pottsDominantChamber k` for `t > 0`, `θ > 4`, and all `k : Fin 3`. -/
theorem eq_pottsTimeEvolvedLim_of_mem_pottsDominantChamber {θ t : ℝ} (ht : 0 < t) (hθ : 4 < θ)
    {k : Fin 3} {p : Fin 3 → ℝ} (hp : p ∈ pottsDominantChamber k)
    (hfp : timeDepHomRecursion (pottsTransfer θ) 2 t k p = p) :
    p = pottsTimeEvolvedLim θ t k := by
  have hθ_pos : 0 < θ := by linarith
  let σ := Equiv.swap (1 : Fin 3) k
  set q : Fin 3 → ℝ := p ∘ σ
  have hq_dom : q ∈ pottsDominantChamber 1 := by
    refine ⟨mem_simplex_iff.mpr ⟨fun i ↦ nonneg_of_mem_simplex hp.1 (σ i), ?_⟩, fun j hj ↦ ?_⟩
    · exact (Equiv.sum_comp σ p).trans (sum_eq_one_of_mem_simplex hp.1)
    · have hj' : σ j ≠ k := fun heq ↦ hj (by simpa [σ] using congr_arg σ heq)
      simpa [q, σ] using hp.2 (σ j) hj'
  have hq_fp : timeDepHomRecursion (pottsTransfer θ) 2 t 1 q = q := by
    rw [show q = p ∘ σ from rfl, timeDepHomRecursion_pottsTransfer_comp_perm,
      Equiv.swap_apply_left, hfp]
  obtain ⟨hq_ri, hq_ch⟩ := mem_pottsDominantChamber_one_iff.mp hq_dom
  have hq_quot_fp : pottsQuotRecursion θ t 1 (toQuotientCoords q) = toQuotientCoords q := by
    rw [← toQuotientCoords_timeDepHomRecursion hθ_pos ht 1 hq_ri, hq_fp]
  have hq_eq : q = fromQuotientCoords (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t) := by
    rw [← fromQuotientCoords_toQuotientCoords hq_ri,
      eq_diag_of_pottsQuotRecursion_one_fixedPoint ht hθ hq_ch hq_quot_fp]
  ext i
  have hi := congr_fun hq_eq (σ i)
  simpa [q, σ, pottsTimeEvolvedLim_def] using hi

/-- Global convergence on `simplex (Fin 3)` from `pottsFixedMinus θ 0` (`l_-^{(1)}`) or
`pottsFreeFixed` (`l_free`) for `k ∈ {1, 2}` (`spin 2` or `spin 3`), `t > 0`, and `θ > 4`:
the discrete trajectory `(timeDepHomRecursion (pottsTransfer θ) 2 t k)^[n] l` converges to the
unique fixed point `pottsTimeEvolvedLim θ t k ∈ pottsDominantChamber k`. -/
theorem tendsto_iterate_timeDepHomRecursion_of_saddle_or_free {θ t : ℝ} (ht : 0 < t) (hθ : 4 < θ)
    {k : Fin 3} (hk : k = 1 ∨ k = 2) {l : Fin 3 → ℝ}
    (hl : l = pottsFixedMinus θ 0 ∨ l = pottsFreeFixed) :
    Tendsto (fun n ↦ (timeDepHomRecursion (pottsTransfer θ) 2 t k)^[n] l) atTop
      (𝓝 (pottsTimeEvolvedLim θ t k)) := by
  have hθ0 : 1 + 2 * Real.sqrt 2 < θ := three_lt_one_add_two_mul_sqrt_two.2.trans hθ
  have hl_ri : l ∈ simplexRelInterior (Fin 3) := by
    rcases hl with rfl | rfl
    · exact pottsFixedMinus_mem_simplexRelInterior hθ0 0
    · exact pottsFreeFixed_mem_simplexRelInterior
  have hl_swap : l ∘ Equiv.swap (1 : Fin 3) k = l := by
    rcases hk with rfl | rfl
    · ext i; simp
    · rcases hl with rfl | rfl
      · rw [pottsFixedMinus_comp_perm]
        have h0 : (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 := by decide
        rw [h0]
      · rfl
  have hstep1_q : pottsQuotRecursion θ t 1 (toQuotientCoords l) ∈ pottsQuotChamber2 := by
    rcases hl with rfl | rfl
    · rw [toQuotientCoords_pottsFixedMinus_zero hθ0]
      exact pottsQuotRecursion_saddle_mem_chamber2 ht hθ
    · rw [toQuotientCoords_pottsFreeFixed]
      exact pottsQuotRecursion_free_mem_chamber2 ht (by linarith)
  have htend_q1 : Tendsto (fun n ↦ (pottsQuotRecursion θ t 1)^[n + 1] (toQuotientCoords l)) atTop
      (𝓝 (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t)) := by
    simpa only [Function.iterate_succ_apply] using
      tendsto_iterate_pottsQuotRecursion_one ht hθ hstep1_q
  obtain ⟨hρ0, _⟩ := pottsDiagFixedPoint_mem_Ioo ht hθ
  have hcont_from : ContinuousAt fromQuotientCoords
      (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t) := by
    have hmem : (pottsDiagFixedPoint θ t, pottsDiagFixedPoint θ t) ∈
        {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := ⟨hρ0, hρ0⟩
    have hopen : IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    exact continuousOn_fromQuotientCoords.continuousAt (hopen.mem_nhds hmem)
  have htend_s1_shift : Tendsto
      (fun n ↦ (timeDepHomRecursion (pottsTransfer θ) 2 t 1)^[n + 1] l) atTop
      (𝓝 (pottsTimeEvolvedLim θ t 1)) := by
    have heq : (fun n ↦ (timeDepHomRecursion (pottsTransfer θ) 2 t 1)^[n + 1] l) =
        fun n ↦ fromQuotientCoords ((pottsQuotRecursion θ t 1)^[n + 1] (toQuotientCoords l)) := by
      ext n i
      have hθ_pos : 0 < θ := by linarith
      have hri_n : (timeDepHomRecursion (pottsTransfer θ) 2 t 1)^[n + 1] l ∈
          simplexRelInterior (Fin 3) := by
        rw [Function.iterate_succ_apply']
        have hmem_n : (timeDepHomRecursion (pottsTransfer θ) 2 t 1)^[n] l ∈ simplex (Fin 3) := by
          induction n with
          | zero => exact hl_ri.1
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            exact timeDepHomRecursion_mem_simplex (pottsTransfer_pos hθ_pos) 2 ht.le 1 ihm
        exact timeDepHomRecursion_mem_simplexRelInterior (pottsTransfer_pos hθ_pos) 2 ht 1
          hmem_n
      rw [← toQuotientCoords_iterate_timeDepHomRecursion hθ_pos ht 1 hl_ri (n + 1),
        fromQuotientCoords_toQuotientCoords hri_n]
    rw [heq, pottsTimeEvolvedLim_one]
    exact hcont_from.tendsto.comp htend_q1
  have htend_s1 : Tendsto (fun n ↦ (timeDepHomRecursion (pottsTransfer θ) 2 t 1)^[n] l) atTop
      (𝓝 (pottsTimeEvolvedLim θ t 1)) :=
    (tendsto_add_atTop_iff_nat 1).mp htend_s1_shift
  have horbit_eq : (fun n ↦ (timeDepHomRecursion (pottsTransfer θ) 2 t k)^[n] l) =
      fun n ↦ (timeDepHomRecursion (pottsTransfer θ) 2 t 1)^[n] l ∘ Equiv.swap (1 : Fin 3) k := by
    ext n i
    conv_lhs => rw [← hl_swap]
    rw [iterate_timeDepHomRecursion_pottsTransfer_comp_perm, Equiv.swap_apply_right]
  rw [horbit_eq, pottsTimeEvolvedLim_def, ← pottsTimeEvolvedLim_one]
  have hcont_perm : Continuous fun v : Fin 3 → ℝ ↦ v ∘ Equiv.swap (1 : Fin 3) k :=
    continuous_pi fun i ↦ continuous_apply (Equiv.swap (1 : Fin 3) k i)
  exact hcont_perm.continuousAt.tendsto.comp htend_s1

/-- Quotient-coordinate orbit convergence: for `t > 0`, `θ > 4`, `k ∈ {1, 2}` (`spin 2` or
`spin 3`), and initial point `z₀ = (pottsXMinus θ, 1)` (`l_-^{(1)}`) or `z₀ = (1, 1)` (`l_free`),
the sequence `(pottsQuotRecursion θ t k)^[n] z₀` converges as `n → ∞` to
`toQuotientCoords (pottsTimeEvolvedLim θ t k)`, which is a fixed point of
`pottsQuotRecursion θ t k`. -/
theorem tendsto_iterate_pottsQuotRecursion_of_saddle_or_free {θ t : ℝ} (ht : 0 < t) (hθ : 4 < θ)
    {k : Fin 3} (hk : k = 1 ∨ k = 2) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ = (pottsXMinus θ, 1) ∨ z₀ = (1, 1)) :
    Tendsto (fun n ↦ (pottsQuotRecursion θ t k)^[n] z₀) atTop
      (𝓝 (toQuotientCoords (pottsTimeEvolvedLim θ t k))) ∧
      pottsQuotRecursion θ t k (toQuotientCoords (pottsTimeEvolvedLim θ t k)) =
        toQuotientCoords (pottsTimeEvolvedLim θ t k) := by
  have hθ_pos : 0 < θ := by linarith
  have hθ0 : 1 + 2 * Real.sqrt 2 < θ := three_lt_one_add_two_mul_sqrt_two.2.trans hθ
  have ⟨l, hl_cases, hl_ri, hl_q⟩ : ∃ l : Fin 3 → ℝ,
      (l = pottsFixedMinus θ 0 ∨ l = pottsFreeFixed) ∧
      l ∈ simplexRelInterior (Fin 3) ∧ toQuotientCoords l = z₀ := by
    rcases hz₀ with rfl | rfl
    · exact ⟨pottsFixedMinus θ 0, Or.inl rfl, pottsFixedMinus_mem_simplexRelInterior hθ0 0,
        toQuotientCoords_pottsFixedMinus_zero hθ0⟩
    · exact ⟨pottsFreeFixed, Or.inr rfl, pottsFreeFixed_mem_simplexRelInterior,
        toQuotientCoords_pottsFreeFixed⟩
  have hlim_ri : pottsTimeEvolvedLim θ t k ∈ simplexRelInterior (Fin 3) :=
    pottsDominantChamber_subset_simplexRelInterior k
      (pottsTimeEvolvedLim_mem_pottsDominantChamber ht hθ k)
  refine ⟨?_, ?_⟩
  · have hc : ∀ i : Fin 3, ContinuousAt (fun w : Fin 3 → ℝ ↦ w i) (pottsTimeEvolvedLim θ t k) :=
      fun i ↦ (continuous_apply i).continuousAt
    have hcont_to : ContinuousAt toQuotientCoords (pottsTimeEvolvedLim θ t k) :=
      ((hc 0).div (hc 1) (hlim_ri.2 1).ne').prodMk ((hc 2).div (hc 1) (hlim_ri.2 1).ne')
    have htend := hcont_to.tendsto.comp
      (tendsto_iterate_timeDepHomRecursion_of_saddle_or_free ht hθ hk hl_cases)
    have heq : (fun n ↦ toQuotientCoords ((timeDepHomRecursion (pottsTransfer θ) 2 t k)^[n] l)) =
        fun n ↦ (pottsQuotRecursion θ t k)^[n] z₀ := by
      ext n <;> rw [toQuotientCoords_iterate_timeDepHomRecursion hθ_pos ht k hl_ri n, hl_q]
    simpa only [Function.comp_def, heq] using htend
  · rw [← toQuotientCoords_timeDepHomRecursion hθ_pos ht k hlim_ri,
      timeDepHomRecursion_pottsTimeEvolvedLim ht hθ k]

end Papers.arxiv_2608_14802
