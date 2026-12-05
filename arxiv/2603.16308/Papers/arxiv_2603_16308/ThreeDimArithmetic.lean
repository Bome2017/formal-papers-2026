module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, "Three-Dimensional Affine
   Spatial Logics", arXiv:2603.16308, https://arxiv.org/abs/2603.16308. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16308.PlanarRelations3D

import Mathlib.Data.Fin.VecNotation

/-!
# Three-Dimensional Planar Addition, Multiplication, and Rational Axis Fixing

Formalizes Section 4 ("Addition and multiplication" and Theorem `thm:8`, `main.tex:393-450`) of
Adam Trybus, *"Three-Dimensional Affine Spatial Logics"* (`arXiv:2603.16308`):

* `AddRel3D` / `MulRel3D` and `spatialDef_addRel3D` / `spatialDef_mulRel3D`: First-order
  definability of planar addition and multiplication in `M³`.
* `add_mul_definable_in_every_frame_plane`: Corollary (`main.tex:433-437`) showing addition and
  multiplication are definable in every bounding plane `∂(f k)` (`k : Fin 4`) of a 3D coordinate
  frame.
* `NatAxis3D` / `IntAxis3D` / `RatAxis3D` and `exists_rational_axis_formula_3D`: Theorem `thm:8`
  (`main.tex:443-449`) fixing rational axis points `OM = q · OI` (`q ∈ ℚ`) in `M³`.
-/

public section

namespace Papers.arxiv_2603_16308

open FirstOrder FirstOrder.Language Set Matrix

section ThreeDimPlanarArithmetic

private theorem isCorner3D_axisX_iff (a : Fin 3 → ℚ) (ha : a ≠ 0) (c : ℚ) :
    IsCorner3D (ROQ.rationalHalfSpace a ha c) (stdFrame3 1) (stdFrame3 2) ↔ a 0 ≠ 0 := by
  rw [isCorner3D_iff_isNCorner, stdFrame3_one, stdFrame3_two]
  let aV : Fin 3 → (Fin 3 → ℚ) := ![a, ![0, 1, 0], ![0, 0, 1] ]
  have haV : ∀ i : Fin 3, aV i ≠ 0 := fun i => by
    fin_cases i
    · exact ha
    · intro h; have := congrFun h 1; simp [aV] at this
    · intro h; have := congrFun h 2; simp [aV] at this
  have hfn : ![ROQ.rationalHalfSpace a ha c,
      ROQ.rationalHalfSpace ![0, 1, 0] (by intro h; have := congrFun h 1; simp at this) 0,
      ROQ.rationalHalfSpace ![0, 0, 1] (by intro h; have := congrFun h 2; simp at this) 0] =
      fun i : Fin 3 => ROQ.rationalHalfSpace (aV i) (haV i) (![c, 0, 0] i) := by
    funext i; fin_cases i <;> rfl
  rw [hfn, isNCorner_iff_det_ne_zero haV ![c, 0, 0], Matrix.det_fin_three]
  simp [aV]

theorem pointOnBoundary3_iff {a₁ a₂ a₃ b : Fin 3 → ℚ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb : b ≠ 0) (c₁ c₂ c₃ d : ℚ)
    (hcor : IsNCorner ![ROQ.rationalHalfSpace a₁ ha₁ c₁,
      ROQ.rationalHalfSpace a₂ ha₂ c₂, ROQ.rationalHalfSpace a₃ ha₃ c₃])
    (p : Fin 3 → ℚ)
    (hp1 : a₁ 0 * p 0 + a₁ 1 * p 1 + a₁ 2 * p 2 = c₁)
    (hp2 : a₂ 0 * p 0 + a₂ 1 * p 1 + a₂ 2 * p 2 = c₂)
    (hp3 : a₃ 0 * p 0 + a₃ 1 * p 1 + a₃ 2 * p 2 = c₃) :
    PointOnBoundary ![ROQ.rationalHalfSpace a₁ ha₁ c₁,
      ROQ.rationalHalfSpace a₂ ha₂ c₂, ROQ.rationalHalfSpace a₃ ha₃ c₃]
      (ROQ.rationalHalfSpace b hb d) ↔
      b 0 * p 0 + b 1 * p 1 + b 2 * p 2 = d := by
  let aV : Fin 3 → (Fin 3 → ℚ) := ![a₁, a₂, a₃]
  have haV : ∀ i : Fin 3, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
  let cV : Fin 3 → ℚ := ![c₁, c₂, c₃]
  have hfn : ![ROQ.rationalHalfSpace a₁ ha₁ c₁, ROQ.rationalHalfSpace a₂ ha₂ c₂,
      ROQ.rationalHalfSpace a₃ ha₃ c₃] =
      fun i : Fin 3 => ROQ.rationalHalfSpace (aV i) (haV i) (cV i) := by
    funext i; fin_cases i <;> rfl
  rw [hfn] at hcor ⊢
  have hdet : (Matrix.of aV).det ≠ 0 := (isNCorner_iff_det_ne_zero haV cV).mp hcor
  have hAp : (Matrix.of aV).mulVec p = cV := by
    funext i; fin_cases i <;>
      simp [aV, cV, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hp1, hp2, hp3]
  have hp_eq : (Matrix.of aV)⁻¹.mulVec cV = p := by
    rw [← hAp, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (Matrix.of aV) (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  rw [pointOnBoundary_iff_mem_frontier haV cV hcor hb d, hp_eq, ratDot_ratPoint, Fin.sum_univ_three]
  exact_mod_cast Iff.rfl

theorem pointInHalfSpace3_iff {a₁ a₂ a₃ b : Fin 3 → ℚ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb : b ≠ 0) (c₁ c₂ c₃ d : ℚ)
    (hcor : IsNCorner ![ROQ.rationalHalfSpace a₁ ha₁ c₁,
      ROQ.rationalHalfSpace a₂ ha₂ c₂, ROQ.rationalHalfSpace a₃ ha₃ c₃])
    (p : Fin 3 → ℚ)
    (hp1 : a₁ 0 * p 0 + a₁ 1 * p 1 + a₁ 2 * p 2 = c₁)
    (hp2 : a₂ 0 * p 0 + a₂ 1 * p 1 + a₂ 2 * p 2 = c₂)
    (hp3 : a₃ 0 * p 0 + a₃ 1 * p 1 + a₃ 2 * p 2 = c₃) :
    PointInHalfSpace ![ROQ.rationalHalfSpace a₁ ha₁ c₁,
      ROQ.rationalHalfSpace a₂ ha₂ c₂, ROQ.rationalHalfSpace a₃ ha₃ c₃]
      (ROQ.rationalHalfSpace b hb d) ↔
      d < b 0 * p 0 + b 1 * p 1 + b 2 * p 2 := by
  let aV : Fin 3 → (Fin 3 → ℚ) := ![a₁, a₂, a₃]
  have haV : ∀ i : Fin 3, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
  let cV : Fin 3 → ℚ := ![c₁, c₂, c₃]
  have hfn : ![ROQ.rationalHalfSpace a₁ ha₁ c₁, ROQ.rationalHalfSpace a₂ ha₂ c₂,
      ROQ.rationalHalfSpace a₃ ha₃ c₃] =
      fun i : Fin 3 => ROQ.rationalHalfSpace (aV i) (haV i) (cV i) := by
    funext i; fin_cases i <;> rfl
  rw [hfn] at hcor ⊢
  have hdet : (Matrix.of aV).det ≠ 0 := (isNCorner_iff_det_ne_zero haV cV).mp hcor
  have hAp : (Matrix.of aV).mulVec p = cV := by
    funext i; fin_cases i <;>
      simp [aV, cV, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hp1, hp2, hp3]
  have hp_eq : (Matrix.of aV)⁻¹.mulVec cV = p := by
    rw [← hAp, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (Matrix.of aV) (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  rw [pointInHalfSpace_iff_mem haV cV hcor hb d, hp_eq, ROQ.coe_rationalHalfSpace,
    mem_rationalHalfSpaceSet_iff, ratDot_ratPoint, Fin.sum_univ_three]
  exact_mod_cast Iff.rfl

/-- Helper: in the `z = 0` plane (`stdFrame3 2`), two planes intersecting `z = 0` in lines have
parallel or coincident lines iff their `(x, y)`-normal projections are proportional. -/
private theorem parallelOrCoinc2_z0_iff {a₁ a₂ : Fin 3 → ℚ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (c₁ c₂ : ℚ)
    (hl₁ : IsLine3D (ROQ.rationalHalfSpace a₁ ha₁ c₁) (stdFrame3 2))
    (hl₂ : IsLine3D (ROQ.rationalHalfSpace a₂ ha₂ c₂) (stdFrame3 2)) :
    (Parallel2In3D (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
        (stdFrame3 2) ∨
      Coincident2In3D (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
        (stdFrame3 2)) ↔
      a₁ 0 * a₂ 1 = a₁ 1 * a₂ 0 := by
  have hne2 : (![0, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 2; simp at this
  have hfr1 : frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) =
      rationalHyperplane a₁ c₁ := by
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha₁ c₁]
  have hfr2 : frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) =
      rationalHyperplane a₂ c₂ := by
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha₂ c₂]
  have hfrZ : frontier ((stdFrame3 2 : ROQ 3) : Set _) = rationalHyperplane ![0, 0, 1] 0 := by
    rw [stdFrame3_two, ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet hne2 0]
  have ha1_xy : a₁ 0 ≠ 0 ∨ a₁ 1 ≠ 0 := by
    by_contra h; push Not at h
    rcases h with ⟨h0, h1⟩
    rw [stdFrame3_two, isLine3D_iff ha₁ hne2 c₁ 0] at hl₁
    have ha12 : a₁ 2 ≠ 0 := fun h2 => ha₁ (funext fun i => by fin_cases i <;> assumption)
    exact hl₁ ⟨(a₁ 2)⁻¹, inv_ne_zero ha12, funext fun i => by
      fin_cases i <;> simp [h0, h1, inv_mul_cancel₀ ha12]⟩
  have ha2_xy : a₂ 0 ≠ 0 ∨ a₂ 1 ≠ 0 := by
    by_contra h; push Not at h
    rcases h with ⟨h0, h1⟩
    rw [stdFrame3_two, isLine3D_iff ha₂ hne2 c₂ 0] at hl₂
    have ha22 : a₂ 2 ≠ 0 := fun h2 => ha₂ (funext fun i => by fin_cases i <;> assumption)
    exact hl₂ ⟨(a₂ 2)⁻¹, inv_ne_zero ha22, funext fun i => by
      fin_cases i <;> simp [h0, h1, inv_mul_cancel₀ ha22]⟩
  rw [parallel2In3D_iff hl₁ hl₂, coincident2In3D_iff hl₁ hl₂, hfr1, hfr2, hfrZ]
  constructor
  · rintro (hdisj | heq)
    · by_contra hdet
      let D : ℚ := a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0
      have hD : D ≠ 0 := sub_ne_zero.mpr hdet
      let x0 : ℚ := (c₁ * a₂ 1 - c₂ * a₁ 1) / D
      let y0 : ℚ := (a₁ 0 * c₂ - a₂ 0 * c₁) / D
      let p : EuclideanSpace ℝ (Fin 3) := ratPoint ![x0, y0, 0]
      have hp1 : p ∈ rationalHyperplane a₁ c₁ := by
        rw [mem_rationalHyperplane_iff, ratDot_ratPoint, Fin.sum_univ_three]
        exact_mod_cast (show a₁ 0 * x0 + a₁ 1 * y0 + a₁ 2 * 0 = c₁ by
          dsimp only [x0, y0]; field_simp [hD]; dsimp only [D]; ring)
      have hp2 : p ∈ rationalHyperplane a₂ c₂ := by
        rw [mem_rationalHyperplane_iff, ratDot_ratPoint, Fin.sum_univ_three]
        exact_mod_cast (show a₂ 0 * x0 + a₂ 1 * y0 + a₂ 2 * 0 = c₂ by
          dsimp only [x0, y0]; field_simp [hD]; dsimp only [D]; ring)
      have hpZ : p ∈ rationalHyperplane ![0, 0, 1] 0 := by
        rw [mem_rationalHyperplane_iff, ratDot_ratPoint, Fin.sum_univ_three]; simp
      exact Set.disjoint_left.mp hdisj ⟨hp1, hpZ⟩ ⟨hp2, hpZ⟩
    · -- Coincident lines in `z = 0`: pick two points on `L₁` separated by `(-a₁ 1, a₁ 0, 0)`.
      have hex_pt : ∃ x0 y0 : ℚ, a₁ 0 * x0 + a₁ 1 * y0 = c₁ := by
        rcases ha1_xy with h0 | h1
        · exact ⟨c₁ / a₁ 0, 0, by rw [mul_div_cancel₀ _ h0, mul_zero, add_zero]⟩
        · exact ⟨0, c₁ / a₁ 1, by rw [mul_zero, zero_add, mul_div_cancel₀ _ h1]⟩
      obtain ⟨x0, y0, hxy⟩ := hex_pt
      have hmem : ∀ t : ℚ, ratPoint ![x0 - t * a₁ 1, y0 + t * a₁ 0, 0] ∈
          rationalHyperplane a₂ c₂ := by
        intro t
        have h1 : ratPoint ![x0 - t * a₁ 1, y0 + t * a₁ 0, 0] ∈
            rationalHyperplane a₁ c₁ ∩ rationalHyperplane ![0, 0, 1] 0 := by
          refine ⟨?_, ?_⟩
          · rw [mem_rationalHyperplane_iff, ratDot_ratPoint, Fin.sum_univ_three]
            exact_mod_cast (by linear_combination hxy :
              a₁ 0 * (x0 - t * a₁ 1) + a₁ 1 * (y0 + t * a₁ 0) + a₁ 2 * 0 = c₁)
          · rw [mem_rationalHyperplane_iff, ratDot_ratPoint, Fin.sum_univ_three]; simp
        rw [heq] at h1
        exact h1.1
      have h0 := hmem 0
      have h1 := hmem 1
      rw [mem_rationalHyperplane_iff, ratDot_ratPoint, Fin.sum_univ_three] at h0 h1
      have h0q : a₂ 0 * x0 + a₂ 1 * y0 = c₂ := by
        have : ((a₂ 0 * (x0 - 0 * a₁ 1) + a₂ 1 * (y0 + 0 * a₁ 0) + a₂ 2 * 0 : ℚ) : ℝ) =
            (c₂ : ℝ) := h0
        have hq : a₂ 0 * (x0 - 0 * a₁ 1) + a₂ 1 * (y0 + 0 * a₁ 0) + a₂ 2 * 0 = c₂ := by
          exact_mod_cast this
        linarith
      have h1q : a₂ 0 * (x0 - a₁ 1) + a₂ 1 * (y0 + a₁ 0) = c₂ := by
        have : ((a₂ 0 * (x0 - 1 * a₁ 1) + a₂ 1 * (y0 + 1 * a₁ 0) + a₂ 2 * 0 : ℚ) : ℝ) =
            (c₂ : ℝ) := h1
        have hq : a₂ 0 * (x0 - 1 * a₁ 1) + a₂ 1 * (y0 + 1 * a₁ 0) + a₂ 2 * 0 = c₂ := by
          exact_mod_cast this
        linarith
      linarith
  · intro hdet
    -- Since `(a₁ 0, a₁ 1)` and `(a₂ 0, a₂ 1)` are both nonzero and proportional, find `q ≠ 0`
    -- with `(a₂ 0, a₂ 1) = q • (a₁ 0, a₁ 1)`.
    have hex_q : ∃ q : ℚ, q ≠ 0 ∧ a₂ 0 = q * a₁ 0 ∧ a₂ 1 = q * a₁ 1 := by
      rcases ha1_xy with h0 | h1
      · refine ⟨a₂ 0 / a₁ 0, ?_, (div_mul_cancel₀ _ h0).symm, ?_⟩
        · intro hq0
          have ha20 : a₂ 0 = 0 := (div_eq_zero_iff.mp hq0).resolve_right h0
          rw [ha20, mul_zero] at hdet
          have ha21 : a₂ 1 = 0 := (mul_eq_zero.mp hdet).resolve_left h0
          exact ha2_xy.elim (fun h => h ha20) (fun h => h ha21)
        · field_simp [h0]; linarith
      · refine ⟨a₂ 1 / a₁ 1, ?_, ?_, (div_mul_cancel₀ _ h1).symm⟩
        · intro hq0
          have ha21 : a₂ 1 = 0 := (div_eq_zero_iff.mp hq0).resolve_right h1
          rw [ha21, mul_zero] at hdet
          have ha20 : a₂ 0 = 0 := (mul_eq_zero.mp hdet.symm).resolve_left h1
          exact ha2_xy.elim (fun h => h ha20) (fun h => h ha21)
        · field_simp [h1]; linarith
    obtain ⟨q, hq, hq0, hq1⟩ := hex_q
    by_cases hc : c₂ = q * c₁
    · right
      ext p
      simp only [mem_inter_iff, mem_rationalHyperplane_iff, ratDot3_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Rat.cast_zero, Rat.cast_one, zero_mul, one_mul, zero_add]
      constructor
      · rintro ⟨h1, hz⟩
        refine ⟨?_, hz⟩
        rw [hz, mul_zero, add_zero] at h1 ⊢
        rw [hq0, hq1, hc]
        push_cast; linear_combination (q : ℝ) * h1
      · rintro ⟨h2, hz⟩
        refine ⟨?_, hz⟩
        rw [hz, mul_zero, add_zero] at h2 ⊢
        rw [hq0, hq1, hc] at h2
        have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
        push_cast at h2
        have : (q : ℝ) * ((a₁ 0 : ℝ) * p 0 + (a₁ 1 : ℝ) * p 1 - (c₁ : ℝ)) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_left hqR]
    · left
      rw [Set.disjoint_iff_inter_eq_empty]
      ext p
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, mem_rationalHyperplane_iff,
        ratDot3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Rat.cast_zero, Rat.cast_one, zero_mul, one_mul,
        zero_add]
      rintro ⟨⟨h1, hz⟩, ⟨h2, _⟩⟩
      rw [hz, mul_zero, add_zero] at h1 h2
      rw [hq0, hq1] at h2
      have hcR : (c₂ : ℝ) ≠ (q : ℝ) * (c₁ : ℝ) := by exact_mod_cast hc
      push_cast at h2
      exact hcR (by linear_combination -h2 + (q : ℝ) * h1)

/-- First-order definable addition relation on the `x`-axis (`∂(f 1) ∩ ∂(f 2)`) in the plane
`∂(f 2)` of a 3D coordinate frame `f` (`add_2`, `main.tex:401`). -/
def AddRel3D (f : Fin 4 → ROQ 3) (hA hB hC : ROQ 3) : Prop :=
  IsFrame3D f ∧
  IsCorner3D hA (f 1) (f 2) ∧ IsCorner3D hB (f 1) (f 2) ∧ IsCorner3D hC (f 1) (f 2) ∧
  ∃ m lA lB lC : ROQ 3,
    Parallel2In3D m (f 1) (f 2) ∧
    (Parallel2In3D lA (f 0) (f 2) ∨ Coincident2In3D lA (f 0) (f 2)) ∧
    PointOnBoundary ![hA, f 1, f 2] lA ∧
    IsLine3D lB (f 2) ∧
    PointOnBoundary ![hB, f 1, f 2] lB ∧
    PointOnBoundary ![f 0, m, f 2] lB ∧
    (Parallel2In3D lC lB (f 2) ∨ Coincident2In3D lC lB (f 2)) ∧
    PointOnBoundary ![hC, f 1, f 2] lC ∧
    PointOnBoundary ![lA, m, f 2] lC

/-- First-order definable multiplication relation on the `x`-axis (`∂(f 1) ∩ ∂(f 2)`) in the plane
`∂(f 2)` of a 3D coordinate frame `f` (`multiply_2`, `main.tex:431`). -/
def MulRel3D (f : Fin 4 → ROQ 3) (hA hB hC : ROQ 3) : Prop :=
  IsFrame3D f ∧
  IsCorner3D hA (f 1) (f 2) ∧ IsCorner3D hB (f 1) (f 2) ∧ IsCorner3D hC (f 1) (f 2) ∧
  ∃ lA lB lC : ROQ 3,
    (Parallel2In3D lA (f 3) (f 2) ∨ Coincident2In3D lA (f 3) (f 2)) ∧
    PointOnBoundary ![hA, f 1, f 2] lA ∧
    IsLine3D lB (f 2) ∧
    PointOnBoundary ![hB, f 1, f 2] lB ∧
    PointOnBoundary ![f 0, f 3, f 2] lB ∧
    (Parallel2In3D lC lB (f 2) ∨ Coincident2In3D lC lB (f 2)) ∧
    PointOnBoundary ![hC, f 1, f 2] lC ∧
    PointOnBoundary ![lA, f 0, f 2] lC

theorem spatialDef_addRel3D {α : Type*} (fIdx : Fin 4 → α) (iA iB iC : α) :
    SpatialDef 3 (fun v : α → ROQ 3 =>
      AddRel3D (fun k => v (fIdx k)) (v iA) (v iB) (v iC)) := by
  let Pbody : ((α ⊕ Fin 4) → ROQ 3) → Prop := fun w =>
    Parallel2In3D (w (Sum.inr 0)) (w (Sum.inl (fIdx 1))) (w (Sum.inl (fIdx 2))) ∧
    (Parallel2In3D (w (Sum.inr 1)) (w (Sum.inl (fIdx 0))) (w (Sum.inl (fIdx 2))) ∨
      Coincident2In3D (w (Sum.inr 1)) (w (Sum.inl (fIdx 0))) (w (Sum.inl (fIdx 2)))) ∧
    PointOnBoundary ![w (Sum.inl iA), w (Sum.inl (fIdx 1)), w (Sum.inl (fIdx 2))]
      (w (Sum.inr 1)) ∧
    IsLine3D (w (Sum.inr 2)) (w (Sum.inl (fIdx 2))) ∧
    PointOnBoundary ![w (Sum.inl iB), w (Sum.inl (fIdx 1)), w (Sum.inl (fIdx 2))]
      (w (Sum.inr 2)) ∧
    PointOnBoundary ![w (Sum.inl (fIdx 0)), w (Sum.inr 0), w (Sum.inl (fIdx 2))]
      (w (Sum.inr 2)) ∧
    (Parallel2In3D (w (Sum.inr 3)) (w (Sum.inr 2)) (w (Sum.inl (fIdx 2))) ∨
      Coincident2In3D (w (Sum.inr 3)) (w (Sum.inr 2)) (w (Sum.inl (fIdx 2)))) ∧
    PointOnBoundary ![w (Sum.inl iC), w (Sum.inl (fIdx 1)), w (Sum.inl (fIdx 2))]
      (w (Sum.inr 3)) ∧
    PointOnBoundary ![w (Sum.inr 1), w (Sum.inr 0), w (Sum.inl (fIdx 2))] (w (Sum.inr 3))
  have hbody : SpatialDef 3 Pbody := by
    have h1 := spatialDef_parallel2In3D (Sum.inr (0 : Fin 4)) (Sum.inl (fIdx 1))
      (Sum.inl (fIdx 2))
    have h2 := (spatialDef_parallel2In3D (Sum.inr (1 : Fin 4)) (Sum.inl (fIdx 0))
        (Sum.inl (fIdx 2))).or
      (spatialDef_coincident2In3D (Sum.inr (1 : Fin 4)) (Sum.inl (fIdx 0)) (Sum.inl (fIdx 2)))
    have h3 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inl iA, Sum.inl (fIdx 1), Sum.inl (fIdx 2)] (Sum.inr (1 : Fin 4))
    have h4 := spatialDef_isLine3D (Sum.inr (2 : Fin 4)) (Sum.inl (fIdx 2))
    have h5 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inl iB, Sum.inl (fIdx 1), Sum.inl (fIdx 2)] (Sum.inr (2 : Fin 4))
    have h6 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inl (fIdx 0), Sum.inr (0 : Fin 4), Sum.inl (fIdx 2)] (Sum.inr (2 : Fin 4))
    have h7 := (spatialDef_parallel2In3D (Sum.inr (3 : Fin 4)) (Sum.inr (2 : Fin 4))
        (Sum.inl (fIdx 2))).or
      (spatialDef_coincident2In3D (Sum.inr (3 : Fin 4)) (Sum.inr (2 : Fin 4)) (Sum.inl (fIdx 2)))
    have h8 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inl iC, Sum.inl (fIdx 1), Sum.inl (fIdx 2)] (Sum.inr (3 : Fin 4))
    have h9 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inr (1 : Fin 4), Sum.inr (0 : Fin 4), Sum.inl (fIdx 2)] (Sum.inr (3 : Fin 4))
    refine spatialDef_congr
      (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and h9)))))))) (fun w => ?_)
    have hvec : ∀ (x y z : α ⊕ Fin 4), (fun k : Fin 3 => w (![x, y, z] k)) = ![w x, w y, w z] := by
      intro x y z; funext k; fin_cases k <;> rfl
    simp only [Pbody, hvec]
  have hex : SpatialDef 3 (fun v : α → ROQ 3 =>
      ∃ m lA lB lC : ROQ 3,
        Parallel2In3D m (v (fIdx 1)) (v (fIdx 2)) ∧
        (Parallel2In3D lA (v (fIdx 0)) (v (fIdx 2)) ∨
          Coincident2In3D lA (v (fIdx 0)) (v (fIdx 2))) ∧
        PointOnBoundary ![v iA, v (fIdx 1), v (fIdx 2)] lA ∧
        IsLine3D lB (v (fIdx 2)) ∧
        PointOnBoundary ![v iB, v (fIdx 1), v (fIdx 2)] lB ∧
        PointOnBoundary ![v (fIdx 0), m, v (fIdx 2)] lB ∧
        (Parallel2In3D lC lB (v (fIdx 2)) ∨ Coincident2In3D lC lB (v (fIdx 2))) ∧
        PointOnBoundary ![v iC, v (fIdx 1), v (fIdx 2)] lC ∧
        PointOnBoundary ![lA, m, v (fIdx 2)] lC) := by
    refine spatialDef_congr hbody.exists_tuple (fun v => ?_)
    constructor
    · rintro ⟨u, hu⟩; exact ⟨u 0, u 1, u 2, u 3, hu⟩
    · rintro ⟨m, lA, lB, lC, hm⟩; exact ⟨![m, lA, lB, lC], hm⟩
  exact (spatialDef_isFrame3D fIdx).and ((spatialDef_isCorner3D iA (fIdx 1) (fIdx 2)).and
    ((spatialDef_isCorner3D iB (fIdx 1) (fIdx 2)).and
      ((spatialDef_isCorner3D iC (fIdx 1) (fIdx 2)).and hex)))

theorem spatialDef_mulRel3D {α : Type*} (fIdx : Fin 4 → α) (iA iB iC : α) :
    SpatialDef 3 (fun v : α → ROQ 3 =>
      MulRel3D (fun k => v (fIdx k)) (v iA) (v iB) (v iC)) := by
  let Pbody : ((α ⊕ Fin 3) → ROQ 3) → Prop := fun w =>
    (Parallel2In3D (w (Sum.inr 0)) (w (Sum.inl (fIdx 3))) (w (Sum.inl (fIdx 2))) ∨
      Coincident2In3D (w (Sum.inr 0)) (w (Sum.inl (fIdx 3))) (w (Sum.inl (fIdx 2)))) ∧
    PointOnBoundary ![w (Sum.inl iA), w (Sum.inl (fIdx 1)), w (Sum.inl (fIdx 2))]
      (w (Sum.inr 0)) ∧
    IsLine3D (w (Sum.inr 1)) (w (Sum.inl (fIdx 2))) ∧
    PointOnBoundary ![w (Sum.inl iB), w (Sum.inl (fIdx 1)), w (Sum.inl (fIdx 2))]
      (w (Sum.inr 1)) ∧
    PointOnBoundary ![w (Sum.inl (fIdx 0)), w (Sum.inl (fIdx 3)), w (Sum.inl (fIdx 2))]
      (w (Sum.inr 1)) ∧
    (Parallel2In3D (w (Sum.inr 2)) (w (Sum.inr 1)) (w (Sum.inl (fIdx 2))) ∨
      Coincident2In3D (w (Sum.inr 2)) (w (Sum.inr 1)) (w (Sum.inl (fIdx 2)))) ∧
    PointOnBoundary ![w (Sum.inl iC), w (Sum.inl (fIdx 1)), w (Sum.inl (fIdx 2))]
      (w (Sum.inr 2)) ∧
    PointOnBoundary ![w (Sum.inr 0), w (Sum.inl (fIdx 0)), w (Sum.inl (fIdx 2))] (w (Sum.inr 2))
  have hbody : SpatialDef 3 Pbody := by
    have h1 := (spatialDef_parallel2In3D (Sum.inr (0 : Fin 3)) (Sum.inl (fIdx 3))
        (Sum.inl (fIdx 2))).or
      (spatialDef_coincident2In3D (Sum.inr (0 : Fin 3)) (Sum.inl (fIdx 3)) (Sum.inl (fIdx 2)))
    have h2 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inl iA, Sum.inl (fIdx 1), Sum.inl (fIdx 2)] (Sum.inr (0 : Fin 3))
    have h3 := spatialDef_isLine3D (Sum.inr (1 : Fin 3)) (Sum.inl (fIdx 2))
    have h4 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inl iB, Sum.inl (fIdx 1), Sum.inl (fIdx 2)] (Sum.inr (1 : Fin 3))
    have h5 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inl (fIdx 0), Sum.inl (fIdx 3), Sum.inl (fIdx 2)] (Sum.inr (1 : Fin 3))
    have h6 := (spatialDef_parallel2In3D (Sum.inr (2 : Fin 3)) (Sum.inr (1 : Fin 3))
        (Sum.inl (fIdx 2))).or
      (spatialDef_coincident2In3D (Sum.inr (2 : Fin 3)) (Sum.inr (1 : Fin 3)) (Sum.inl (fIdx 2)))
    have h7 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inl iC, Sum.inl (fIdx 1), Sum.inl (fIdx 2)] (Sum.inr (2 : Fin 3))
    have h8 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inr (0 : Fin 3), Sum.inl (fIdx 0), Sum.inl (fIdx 2)] (Sum.inr (2 : Fin 3))
    refine spatialDef_congr
      (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and h8))))))) (fun w => ?_)
    have hvec : ∀ (x y z : α ⊕ Fin 3), (fun k : Fin 3 => w (![x, y, z] k)) = ![w x, w y, w z] := by
      intro x y z; funext k; fin_cases k <;> rfl
    simp only [Pbody, hvec]
  have hex : SpatialDef 3 (fun v : α → ROQ 3 =>
      ∃ lA lB lC : ROQ 3,
        (Parallel2In3D lA (v (fIdx 3)) (v (fIdx 2)) ∨
          Coincident2In3D lA (v (fIdx 3)) (v (fIdx 2))) ∧
        PointOnBoundary ![v iA, v (fIdx 1), v (fIdx 2)] lA ∧
        IsLine3D lB (v (fIdx 2)) ∧
        PointOnBoundary ![v iB, v (fIdx 1), v (fIdx 2)] lB ∧
        PointOnBoundary ![v (fIdx 0), v (fIdx 3), v (fIdx 2)] lB ∧
        (Parallel2In3D lC lB (v (fIdx 2)) ∨ Coincident2In3D lC lB (v (fIdx 2))) ∧
        PointOnBoundary ![v iC, v (fIdx 1), v (fIdx 2)] lC ∧
        PointOnBoundary ![lA, v (fIdx 0), v (fIdx 2)] lC) := by
    refine spatialDef_congr hbody.exists_tuple (fun v => ?_)
    constructor
    · rintro ⟨u, hu⟩; exact ⟨u 0, u 1, u 2, hu⟩
    · rintro ⟨lA, lB, lC, hl⟩; exact ⟨![lA, lB, lC], hl⟩
  exact (spatialDef_isFrame3D fIdx).and ((spatialDef_isCorner3D iA (fIdx 1) (fIdx 2)).and
    ((spatialDef_isCorner3D iB (fIdx 1) (fIdx 2)).and
      ((spatialDef_isCorner3D iC (fIdx 1) (fIdx 2)).and hex)))

/-- Semantics of `AddRel3D` on `stdFrame3`: `xA + xB = xC`. -/
theorem addRel3D_stdFrame3_iff
    {aA aB aC : Fin 3 → ℚ} (haA : aA ≠ 0) (haB : aB ≠ 0) (haC : aC ≠ 0)
    (cA cB cC : ℚ) (hA0 : aA 0 ≠ 0) (hB0 : aB 0 ≠ 0) (hC0 : aC 0 ≠ 0) :
    AddRel3D stdFrame3
      (ROQ.rationalHalfSpace aA haA cA)
      (ROQ.rationalHalfSpace aB haB cB)
      (ROQ.rationalHalfSpace aC haC cC) ↔
      cA / aA 0 + cB / aB 0 = cC / aC 0 := by
  let xA : ℚ := cA / aA 0
  let xB : ℚ := cB / aB 0
  let xC : ℚ := cC / aC 0
  have hcorA : IsCorner3D (ROQ.rationalHalfSpace aA haA cA) (stdFrame3 1) (stdFrame3 2) :=
    (isCorner3D_axisX_iff aA haA cA).mpr hA0
  have hcorB : IsCorner3D (ROQ.rationalHalfSpace aB haB cB) (stdFrame3 1) (stdFrame3 2) :=
    (isCorner3D_axisX_iff aB haB cB).mpr hB0
  have hcorC : IsCorner3D (ROQ.rationalHalfSpace aC haC cC) (stdFrame3 1) (stdFrame3 2) :=
    (isCorner3D_axisX_iff aC haC cC).mpr hC0
  have hne0 : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hne1 : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 1; simp at this
  have hne2 : (![0, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 2; simp at this
  have hline02 : IsLine3D (stdFrame3 0) (stdFrame3 2) := by
    rw [stdFrame3_zero, stdFrame3_two, isLine3D_iff hne0 hne2 0 0]
    rintro ⟨q, _, hq⟩; have := congrFun hq 2; simp at this
  have hline12 : IsLine3D (stdFrame3 1) (stdFrame3 2) := by
    rw [stdFrame3_one, stdFrame3_two, isLine3D_iff hne1 hne2 0 0]
    rintro ⟨q, _, hq⟩; have := congrFun hq 2; simp at this
  constructor
  · rintro ⟨_, _, _, _, m, lA, lB, lC, hm_par, hlA_par, hlA_pt, hlB_line, hlB_ptB, hlB_ptJ,
      hlC_par, hlC_ptC, hlC_ptM⟩
    have hm_line : IsLine3D m (stdFrame3 2) := ((parallel2In3D_mem_iff _ _ _).mp hm_par).1
    obtain ⟨am, ham, cm, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_left_hs hm_line)
    have hlA_line : IsLine3D lA (stdFrame3 2) :=
      hlA_par.elim (fun h => ((parallel2In3D_mem_iff _ _ _).mp h).1)
        (fun h => ((coincident2In3D_mem_iff _ _ _).mp h).1)
    obtain ⟨aLA, haLA, cLA, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_left_hs hlA_line)
    obtain ⟨aLB, haLB, cLB, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_left_hs hlB_line)
    have hlC_line : IsLine3D lC (stdFrame3 2) :=
      hlC_par.elim (fun h => ((parallel2In3D_mem_iff _ _ _).mp h).1)
        (fun h => ((coincident2In3D_mem_iff _ _ _).mp h).1)
    obtain ⟨aLC, haLC, cLC, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_left_hs hlC_line)
    -- `m` is strictly parallel to `{y = 0}` in `{z = 0}`, so `am 0 = 0`, `am 1 ≠ 0`,
    -- and `k := cm / am 1 ≠ 0`.
    have hm_pc : am 0 = 0 := by
      have h := (parallelOrCoinc2_z0_iff ham hne1 cm 0 hm_line (by rwa [← stdFrame3_one])).mp
        (Or.inl (by rwa [← stdFrame3_one]))
      simpa using h
    have ham1 : am 1 ≠ 0 := by
      intro h1
      have hline := hm_line
      rw [stdFrame3_two, isLine3D_iff ham hne2 cm 0] at hline
      have ham2 : am 2 ≠ 0 := fun h2 => ham (funext fun i => by fin_cases i <;> assumption)
      exact hline ⟨(am 2)⁻¹, inv_ne_zero ham2, funext fun i => by
        fin_cases i <;> simp [hm_pc, h1, inv_mul_cancel₀ ham2]⟩
    let k : ℚ := cm / am 1
    have hk_ne : k ≠ 0 := by
      intro hk0
      have hcm0 : cm = 0 := (div_eq_zero_iff.mp hk0).resolve_right ham1
      have hdisj := (parallel2In3D_iff hm_line hline12).mp hm_par
      have h0m : (0 : EuclideanSpace ℝ (Fin 3)) ∈
          frontier ((ROQ.rationalHalfSpace am ham cm : ROQ 3) : Set _) ∩
            frontier ((stdFrame3 2 : ROQ 3) : Set _) := by
        rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ham cm, stdFrame3_two,
          ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet hne2 0]
        exact ⟨by simp [mem_rationalHyperplane_iff, hcm0], by simp [mem_rationalHyperplane_iff]⟩
      have h01 : (0 : EuclideanSpace ℝ (Fin 3)) ∈
          frontier ((stdFrame3 1 : ROQ 3) : Set _) ∩ frontier ((stdFrame3 2 : ROQ 3) : Set _) := by
        rw [stdFrame3_one, stdFrame3_two, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace,
          frontier_rationalHalfSpaceSet hne1 0, frontier_rationalHalfSpaceSet hne2 0]
        exact ⟨by simp [mem_rationalHyperplane_iff], by simp [mem_rationalHyperplane_iff]⟩
      exact Set.disjoint_left.mp hdisj h0m h01
    -- `lA` is parallel/coincident to `{x = 0}` in `{z = 0}`, so `aLA 1 = 0`, `aLA 0 ≠ 0`,
    -- and `aLA 0 * xA = cLA`.
    have haLA1 : aLA 1 = 0 := by
      have h := (parallelOrCoinc2_z0_iff haLA hne0 cLA 0 hlA_line (by rwa [← stdFrame3_zero])).mp
        (by rwa [← stdFrame3_zero])
      simpa using h.symm
    have haLA0 : aLA 0 ≠ 0 := by
      intro h0
      rw [stdFrame3_two, isLine3D_iff haLA hne2 cLA 0] at hlA_line
      have haLA2 : aLA 2 ≠ 0 := fun h2 => haLA (funext fun i => by fin_cases i <;> assumption)
      exact hlA_line ⟨(aLA 2)⁻¹, inv_ne_zero haLA2, funext fun i => by
        fin_cases i <;> simp [h0, haLA1, inv_mul_cancel₀ haLA2]⟩
    rw [stdFrame3_one, stdFrame3_two] at hlA_pt
    have hptA := (pointOnBoundary3_iff haA hne1 hne2 haLA cA 0 0 cLA
      (by rw [← stdFrame3_one, ← stdFrame3_two]; exact isCorner3D_iff_isNCorner.mp hcorA)
      ![xA, 0, 0] (by simp [xA, mul_div_cancel₀ _ hA0]) (by simp) (by simp)).mp hlA_pt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero] at hptA
    -- `lB` passes through `(xB, 0, 0)` and `(0, k, 0)`.
    rw [stdFrame3_one, stdFrame3_two] at hlB_ptB
    have hptB := (pointOnBoundary3_iff haB hne1 hne2 haLB cB 0 0 cLB
      (by rw [← stdFrame3_one, ← stdFrame3_two]; exact isCorner3D_iff_isNCorner.mp hcorB)
      ![xB, 0, 0] (by simp [xB, mul_div_cancel₀ _ hB0]) (by simp) (by simp)).mp hlB_ptB
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero] at hptB
    have hcorJ : IsNCorner ![ROQ.rationalHalfSpace ![1, 0, 0] hne0 0,
        ROQ.rationalHalfSpace am ham cm, ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] := by
      let aV : Fin 3 → (Fin 3 → ℚ) := ![![1, 0, 0], am, ![0, 0, 1] ]
      have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
      have hfn : ![ROQ.rationalHalfSpace ![1, 0, 0] hne0 0, ROQ.rationalHalfSpace am ham cm,
          ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] =
          fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![0, cm, 0] i) := by
        funext i; fin_cases i <;> rfl
      rw [hfn, isNCorner_iff_det_ne_zero haV ![0, cm, 0], Matrix.det_fin_three]
      simp [aV, ham1]
    rw [stdFrame3_zero, stdFrame3_two] at hlB_ptJ
    have hptJ := (pointOnBoundary3_iff hne0 ham hne2 haLB 0 cm 0 cLB hcorJ ![0, k, 0]
      (by simp) (by simp [hm_pc, k, mul_div_cancel₀ _ ham1]) (by simp)).mp hlB_ptJ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_add, add_zero] at hptJ
    -- `lC` is parallel/coincident to `lB` in `{z = 0}` and passes through `(xC,0,0)` & `(xA,k,0)`.
    have hdetBC : aLC 0 * aLB 1 = aLC 1 * aLB 0 :=
      (parallelOrCoinc2_z0_iff haLC haLB cLC cLB hlC_line hlB_line).mp hlC_par
    rw [stdFrame3_one, stdFrame3_two] at hlC_ptC
    have hptC := (pointOnBoundary3_iff haC hne1 hne2 haLC cC 0 0 cLC
      (by rw [← stdFrame3_one, ← stdFrame3_two]; exact isCorner3D_iff_isNCorner.mp hcorC)
      ![xC, 0, 0] (by simp [xC, mul_div_cancel₀ _ hC0]) (by simp) (by simp)).mp hlC_ptC
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero] at hptC
    have hcorM : IsNCorner ![ROQ.rationalHalfSpace aLA haLA cLA,
        ROQ.rationalHalfSpace am ham cm, ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] := by
      let aV : Fin 3 → (Fin 3 → ℚ) := ![aLA, am, ![0, 0, 1] ]
      have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
      have hfn : ![ROQ.rationalHalfSpace aLA haLA cLA, ROQ.rationalHalfSpace am ham cm,
          ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] =
          fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![cLA, cm, 0] i) := by
        funext i; fin_cases i <;> rfl
      rw [hfn, isNCorner_iff_det_ne_zero haV ![cLA, cm, 0], Matrix.det_fin_three]
      simp [aV, hm_pc, haLA0, ham1]
    rw [stdFrame3_two] at hlC_ptM
    have hptM := (pointOnBoundary3_iff haLA ham hne2 haLC cLA cm 0 cLC hcorM ![xA, k, 0]
      (by simp [haLA1, hptA]) (by simp [hm_pc, k, mul_div_cancel₀ _ ham1]) (by simp)).mp hlC_ptM
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero] at hptM
    have haLB0 : aLB 0 ≠ 0 := by
      intro h0
      have hc0 : cLB = 0 := by rw [h0, zero_mul] at hptB; exact hptB.symm
      have ha1 : aLB 1 = 0 := by rw [hc0] at hptJ; exact (mul_eq_zero.mp hptJ).resolve_right hk_ne
      rw [stdFrame3_two, isLine3D_iff haLB hne2 cLB 0] at hlB_line
      have ha2 : aLB 2 ≠ 0 := fun h2 => haLB (funext fun i => by fin_cases i <;> assumption)
      exact hlB_line ⟨(aLB 2)⁻¹, inv_ne_zero ha2, funext fun i => by
        fin_cases i <;> simp [h0, ha1, inv_mul_cancel₀ ha2]⟩
    have haLC0 : aLC 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdetBC
      have ha1 : aLC 1 = 0 := (mul_eq_zero.mp hdetBC.symm).resolve_right haLB0
      rw [stdFrame3_two, isLine3D_iff haLC hne2 cLC 0] at hlC_line
      have ha2 : aLC 2 ≠ 0 := fun h2 => haLC (funext fun i => by fin_cases i <;> assumption)
      exact hlC_line ⟨(aLC 2)⁻¹, inv_ne_zero ha2, funext fun i => by
        fin_cases i <;> simp [h0, ha1, inv_mul_cancel₀ ha2]⟩
    have hcalc : (aLB 0 * aLC 0) * (xA + xB) = (aLB 0 * aLC 0) * xC := by
      calc (aLB 0 * aLC 0) * (xA + xB)
          = aLB 0 * (aLC 0 * xA) + aLC 0 * (aLB 0 * xB) := by ring
        _ = aLB 0 * (cLC - aLC 1 * k) + aLC 0 * (aLB 1 * k) := by
          rw [hptB, ← hptJ]; linear_combination aLB 0 * hptM
        _ = aLB 0 * cLC + (aLC 0 * aLB 1 - aLB 0 * aLC 1) * k := by ring
        _ = aLB 0 * cLC := by
          rw [show aLC 0 * aLB 1 - aLB 0 * aLC 1 = 0 by linarith, zero_mul, add_zero]
        _ = (aLB 0 * aLC 0) * xC := by rw [← hptC]; ring
    exact mul_left_cancel₀ (mul_ne_zero haLB0 haLC0) hcalc
  · intro heq
    refine ⟨isFrame3D_stdFrame3, hcorA, hcorB, hcorC, ?_⟩
    have hlB_ne : (![1, xB, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
    let m : ROQ 3 := ROQ.rationalHalfSpace ![0, 1, 0] hne1 1
    let lA : ROQ 3 := ROQ.rationalHalfSpace ![1, 0, 0] hne0 xA
    let lB : ROQ 3 := ROQ.rationalHalfSpace ![1, xB, 0] hlB_ne xB
    let lC : ROQ 3 := ROQ.rationalHalfSpace ![1, xB, 0] hlB_ne xC
    have hlm : IsLine3D m (stdFrame3 2) := by
      rw [stdFrame3_two, isLine3D_iff hne1 hne2 1 0]
      rintro ⟨q, _, hq⟩; have := congrFun hq 2; simp at this
    have hlA_l : IsLine3D lA (stdFrame3 2) := by
      rw [stdFrame3_two, isLine3D_iff hne0 hne2 xA 0]
      rintro ⟨q, _, hq⟩; have := congrFun hq 2; simp at this
    have hlB_l : IsLine3D lB (stdFrame3 2) := by
      rw [stdFrame3_two, isLine3D_iff hlB_ne hne2 xB 0]
      rintro ⟨q, _, hq⟩; have := congrFun hq 2; simp at this
    have hlC_l : IsLine3D lC (stdFrame3 2) := by
      rw [stdFrame3_two, isLine3D_iff hlB_ne hne2 xC 0]
      rintro ⟨q, _, hq⟩; have := congrFun hq 2; simp at this
    refine ⟨m, lA, lB, lC, ?_, ?_, ?_, hlB_l, ?_, ?_, ?_, ?_, ?_⟩
    · refine (parallel2In3D_mem_iff _ _ _).mpr ⟨hlm, hline12, Or.inl ?_⟩
      rw [stdFrame3_one, isParallelHalfSpaces_iff hne1 hne1 1 0]
      exact ⟨1, one_ne_zero, by simp, by norm_num⟩
    · have h := (parallelOrCoinc2_z0_iff hne0 hne0 xA 0 hlA_l (by rwa [← stdFrame3_zero])).mpr
        (by simp)
      rwa [← stdFrame3_zero] at h
    · rw [stdFrame3_one, stdFrame3_two]
      exact (pointOnBoundary3_iff haA hne1 hne2 hne0 cA 0 0 xA
        (by rw [← stdFrame3_one, ← stdFrame3_two]; exact isCorner3D_iff_isNCorner.mp hcorA)
        ![xA, 0, 0] (by simp [xA, mul_div_cancel₀ _ hA0]) (by simp) (by simp)).mpr (by simp)
    · rw [stdFrame3_one, stdFrame3_two]
      exact (pointOnBoundary3_iff haB hne1 hne2 hlB_ne cB 0 0 xB
        (by rw [← stdFrame3_one, ← stdFrame3_two]; exact isCorner3D_iff_isNCorner.mp hcorB)
        ![xB, 0, 0] (by simp [xB, mul_div_cancel₀ _ hB0]) (by simp) (by simp)).mpr (by simp)
    · rw [stdFrame3_zero, stdFrame3_two]
      have hcorJ : IsNCorner ![ROQ.rationalHalfSpace ![1, 0, 0] hne0 0, m,
          ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] := by
        let aV : Fin 3 → (Fin 3 → ℚ) := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
        have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
        have hfn : ![ROQ.rationalHalfSpace ![1, 0, 0] hne0 0, m,
            ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] =
            fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![0, 1, 0] i) := by
          funext i; fin_cases i <;> rfl
        rw [hfn, isNCorner_iff_det_ne_zero haV ![0, 1, 0], Matrix.det_fin_three]; norm_num [aV]
      exact (pointOnBoundary3_iff hne0 hne1 hne2 hlB_ne 0 1 0 xB hcorJ ![0, 1, 0]
        (by simp) (by simp) (by simp)).mpr (by simp)
    · exact (parallelOrCoinc2_z0_iff hlB_ne hlB_ne xC xB hlC_l hlB_l).mpr (by simp)
    · rw [stdFrame3_one, stdFrame3_two]
      exact (pointOnBoundary3_iff haC hne1 hne2 hlB_ne cC 0 0 xC
        (by rw [← stdFrame3_one, ← stdFrame3_two]; exact isCorner3D_iff_isNCorner.mp hcorC)
        ![xC, 0, 0] (by simp [xC, mul_div_cancel₀ _ hC0]) (by simp) (by simp)).mpr (by simp)
    · rw [stdFrame3_two]
      have hcorM : IsNCorner ![lA, m, ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] := by
        let aV : Fin 3 → (Fin 3 → ℚ) := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
        have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
        have hfn : ![lA, m, ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] =
            fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![xA, 1, 0] i) := by
          funext i; fin_cases i <;> rfl
        rw [hfn, isNCorner_iff_det_ne_zero haV ![xA, 1, 0], Matrix.det_fin_three]; norm_num [aV]
      exact (pointOnBoundary3_iff hne0 hne1 hne2 hlB_ne xA 1 0 xC hcorM ![xA, 1, 0]
        (by simp) (by simp) (by simp)).mpr (by simpa [xA, xB, xC] using heq)

/-- Semantics of `MulRel3D` on `stdFrame3`: `xA * xB = xC`. -/
theorem mulRel3D_stdFrame3_iff
    {aA aB aC : Fin 3 → ℚ} (haA : aA ≠ 0) (haB : aB ≠ 0) (haC : aC ≠ 0)
    (cA cB cC : ℚ) (hA0 : aA 0 ≠ 0) (hB0 : aB 0 ≠ 0) (hC0 : aC 0 ≠ 0) :
    MulRel3D stdFrame3
      (ROQ.rationalHalfSpace aA haA cA)
      (ROQ.rationalHalfSpace aB haB cB)
      (ROQ.rationalHalfSpace aC haC cC) ↔
      (cA / aA 0) * (cB / aB 0) = cC / aC 0 := by
  let xA : ℚ := cA / aA 0
  let xB : ℚ := cB / aB 0
  let xC : ℚ := cC / aC 0
  have hcorA : IsCorner3D (ROQ.rationalHalfSpace aA haA cA) (stdFrame3 1) (stdFrame3 2) :=
    (isCorner3D_axisX_iff aA haA cA).mpr hA0
  have hcorB : IsCorner3D (ROQ.rationalHalfSpace aB haB cB) (stdFrame3 1) (stdFrame3 2) :=
    (isCorner3D_axisX_iff aB haB cB).mpr hB0
  have hcorC : IsCorner3D (ROQ.rationalHalfSpace aC haC cC) (stdFrame3 1) (stdFrame3 2) :=
    (isCorner3D_axisX_iff aC haC cC).mpr hC0
  have hne0 : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hne1 : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 1; simp at this
  have hne2 : (![0, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 2; simp at this
  have hne3 : (![-1, -1, -1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hline32 : IsLine3D (stdFrame3 3) (stdFrame3 2) := by
    rw [stdFrame3_three, stdFrame3_two, isLine3D_iff hne3 hne2 (-1) 0]
    rintro ⟨q, hq0, hq⟩
    have h0 : (0 : ℚ) = q * (-1) := congrFun hq 0
    exact hq0 (by linarith)
  have hcor032 : IsNCorner ![ROQ.rationalHalfSpace ![1, 0, 0] hne0 0,
      ROQ.rationalHalfSpace ![-1, -1, -1] hne3 (-1), ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] := by
    let aV : Fin 3 → (Fin 3 → ℚ) := ![![1, 0, 0], ![-1, -1, -1], ![0, 0, 1] ]
    have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
    have hfn : ![ROQ.rationalHalfSpace ![1, 0, 0] hne0 0,
        ROQ.rationalHalfSpace ![-1, -1, -1] hne3 (-1),
        ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] =
        fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![0, -1, 0] i) := by
      funext i; fin_cases i <;> rfl
    rw [hfn, isNCorner_iff_det_ne_zero haV ![0, -1, 0], Matrix.det_fin_three]; norm_num [aV]
  constructor
  · rintro ⟨_, _, _, _, lA, lB, lC, hlA_par, hlA_pt, hlB_line, hlB_ptB, hlB_ptJ,
      hlC_par, hlC_ptC, hlC_ptM⟩
    have hlA_line : IsLine3D lA (stdFrame3 2) :=
      hlA_par.elim (fun h => ((parallel2In3D_mem_iff _ _ _).mp h).1)
        (fun h => ((coincident2In3D_mem_iff _ _ _).mp h).1)
    obtain ⟨aLA, haLA, cLA, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_left_hs hlA_line)
    obtain ⟨aLB, haLB, cLB, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_left_hs hlB_line)
    have hlC_line : IsLine3D lC (stdFrame3 2) :=
      hlC_par.elim (fun h => ((parallel2In3D_mem_iff _ _ _).mp h).1)
        (fun h => ((coincident2In3D_mem_iff _ _ _).mp h).1)
    obtain ⟨aLC, haLC, cLC, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_left_hs hlC_line)
    -- `lA` is parallel/coincident to `{x + y = 1}` in `{z = 0}`, so `aLA 0 = aLA 1 ≠ 0`
    -- and `aLA 0 * xA = cLA`.
    have haLA_eq : aLA 0 = aLA 1 := by
      have h := (parallelOrCoinc2_z0_iff haLA hne3 cLA (-1) hlA_line
        (by rwa [← stdFrame3_three])).mp (by rwa [← stdFrame3_three])
      simp at h; linarith
    have haLA0 : aLA 0 ≠ 0 := by
      intro h0
      have h1 : aLA 1 = 0 := haLA_eq.symm.trans h0
      rw [stdFrame3_two, isLine3D_iff haLA hne2 cLA 0] at hlA_line
      have h2 : aLA 2 ≠ 0 := fun h2 => haLA (funext fun i => by fin_cases i <;> assumption)
      exact hlA_line ⟨(aLA 2)⁻¹, inv_ne_zero h2, funext fun i => by
        fin_cases i <;> simp [h0, h1, inv_mul_cancel₀ h2]⟩
    rw [stdFrame3_one, stdFrame3_two] at hlA_pt
    have hptA := (pointOnBoundary3_iff haA hne1 hne2 haLA cA 0 0 cLA
      (by rw [← stdFrame3_one, ← stdFrame3_two]; exact isCorner3D_iff_isNCorner.mp hcorA)
      ![xA, 0, 0] (by simp [xA, mul_div_cancel₀ _ hA0]) (by simp) (by simp)).mp hlA_pt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero] at hptA
    -- `lB` passes through `(xB, 0, 0)` and `(0, 1, 0)`.
    rw [stdFrame3_one, stdFrame3_two] at hlB_ptB
    have hptB := (pointOnBoundary3_iff haB hne1 hne2 haLB cB 0 0 cLB
      (by rw [← stdFrame3_one, ← stdFrame3_two]; exact isCorner3D_iff_isNCorner.mp hcorB)
      ![xB, 0, 0] (by simp [xB, mul_div_cancel₀ _ hB0]) (by simp) (by simp)).mp hlB_ptB
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero] at hptB
    rw [stdFrame3_zero, stdFrame3_three, stdFrame3_two] at hlB_ptJ
    have hptJ := (pointOnBoundary3_iff hne0 hne3 hne2 haLB 0 (-1) 0 cLB hcor032 ![0, 1, 0]
      (by simp) (by simp) (by simp)).mp hlB_ptJ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_add, mul_one, add_zero] at hptJ
    -- `lC` is parallel/coincident to `lB` in `{z = 0}` and passes through `(xC,0,0)` & `(0,xA,0)`.
    have hdetBC : aLC 0 * aLB 1 = aLC 1 * aLB 0 :=
      (parallelOrCoinc2_z0_iff haLC haLB cLC cLB hlC_line hlB_line).mp hlC_par
    rw [stdFrame3_one, stdFrame3_two] at hlC_ptC
    have hptC := (pointOnBoundary3_iff haC hne1 hne2 haLC cC 0 0 cLC
      (by rw [← stdFrame3_one, ← stdFrame3_two]; exact isCorner3D_iff_isNCorner.mp hcorC)
      ![xC, 0, 0] (by simp [xC, mul_div_cancel₀ _ hC0]) (by simp) (by simp)).mp hlC_ptC
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero] at hptC
    have hcorM : IsNCorner ![ROQ.rationalHalfSpace aLA haLA cLA,
        ROQ.rationalHalfSpace ![1, 0, 0] hne0 0, ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] := by
      let aV : Fin 3 → (Fin 3 → ℚ) := ![aLA, ![1, 0, 0], ![0, 0, 1] ]
      have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
      have hfn : ![ROQ.rationalHalfSpace aLA haLA cLA, ROQ.rationalHalfSpace ![1, 0, 0] hne0 0,
          ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] =
          fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![cLA, 0, 0] i) := by
        funext i; fin_cases i <;> rfl
      rw [hfn, isNCorner_iff_det_ne_zero haV ![cLA, 0, 0], Matrix.det_fin_three]
      simp [aV, ← haLA_eq, haLA0]
    rw [stdFrame3_zero, stdFrame3_two] at hlC_ptM
    have hptM := (pointOnBoundary3_iff haLA hne0 hne2 haLC cLA 0 0 cLC hcorM ![0, xA, 0]
      (by simp [← haLA_eq, hptA]) (by simp) (by simp)).mp hlC_ptM
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_add, add_zero] at hptM
    have haLB0 : aLB 0 ≠ 0 := by
      intro h0
      have hc0 : cLB = 0 := by rw [h0, zero_mul] at hptB; exact hptB.symm
      have ha1 : aLB 1 = 0 := by rw [hptJ, hc0]
      rw [stdFrame3_two, isLine3D_iff haLB hne2 cLB 0] at hlB_line
      have ha2 : aLB 2 ≠ 0 := fun h2 => haLB (funext fun i => by fin_cases i <;> assumption)
      exact hlB_line ⟨(aLB 2)⁻¹, inv_ne_zero ha2, funext fun i => by
        fin_cases i <;> simp [h0, ha1, inv_mul_cancel₀ ha2]⟩
    have haLC0 : aLC 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdetBC
      have ha1 : aLC 1 = 0 := (mul_eq_zero.mp hdetBC.symm).resolve_right haLB0
      rw [stdFrame3_two, isLine3D_iff haLC hne2 cLC 0] at hlC_line
      have ha2 : aLC 2 ≠ 0 := fun h2 => haLC (funext fun i => by fin_cases i <;> assumption)
      exact hlC_line ⟨(aLC 2)⁻¹, inv_ne_zero ha2, funext fun i => by
        fin_cases i <;> simp [h0, ha1, inv_mul_cancel₀ ha2]⟩
    have hcalc : (aLB 0 * aLC 0) * (xA * xB) = (aLB 0 * aLC 0) * xC := by
      calc (aLB 0 * aLC 0) * (xA * xB)
          = aLC 0 * (aLB 0 * xB) * xA := by ring
        _ = (aLC 0 * aLB 1) * xA := by rw [hptB, ← hptJ]
        _ = (aLC 1 * aLB 0) * xA := by rw [hdetBC]
        _ = aLB 0 * (aLC 1 * xA) := by ring
        _ = aLB 0 * cLC := by rw [hptM]
        _ = (aLB 0 * aLC 0) * xC := by rw [← hptC]; ring
    exact mul_left_cancel₀ (mul_ne_zero haLB0 haLC0) hcalc
  · intro heq
    refine ⟨isFrame3D_stdFrame3, hcorA, hcorB, hcorC, ?_⟩
    have hlA_ne : (![1, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
    have hlB_ne : (![1, xB, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
    let lA : ROQ 3 := ROQ.rationalHalfSpace ![1, 1, 0] hlA_ne xA
    let lB : ROQ 3 := ROQ.rationalHalfSpace ![1, xB, 0] hlB_ne xB
    let lC : ROQ 3 := ROQ.rationalHalfSpace ![1, xB, 0] hlB_ne xC
    have hlA_l : IsLine3D lA (stdFrame3 2) := by
      rw [stdFrame3_two, isLine3D_iff hlA_ne hne2 xA 0]
      rintro ⟨q, hq0, hq⟩
      have h0 : (0 : ℚ) = q * 1 := congrFun hq 0
      exact hq0 (by linarith)
    have hlB_l : IsLine3D lB (stdFrame3 2) := by
      rw [stdFrame3_two, isLine3D_iff hlB_ne hne2 xB 0]
      rintro ⟨q, hq0, hq⟩
      have h0 : (0 : ℚ) = q * 1 := congrFun hq 0
      exact hq0 (by linarith)
    have hlC_l : IsLine3D lC (stdFrame3 2) := by
      rw [stdFrame3_two, isLine3D_iff hlB_ne hne2 xC 0]
      rintro ⟨q, hq0, hq⟩
      have h0 : (0 : ℚ) = q * 1 := congrFun hq 0
      exact hq0 (by linarith)
    refine ⟨lA, lB, lC, ?_, ?_, hlB_l, ?_, ?_, ?_, ?_, ?_⟩
    · have h := (parallelOrCoinc2_z0_iff hlA_ne hne3 xA (-1) hlA_l
        (by rwa [← stdFrame3_three])).mpr (by simp)
      rwa [← stdFrame3_three] at h
    · rw [stdFrame3_one, stdFrame3_two]
      exact (pointOnBoundary3_iff haA hne1 hne2 hlA_ne cA 0 0 xA
        (by rw [← stdFrame3_one, ← stdFrame3_two]; exact isCorner3D_iff_isNCorner.mp hcorA)
        ![xA, 0, 0] (by simp [xA, mul_div_cancel₀ _ hA0]) (by simp) (by simp)).mpr (by simp)
    · rw [stdFrame3_one, stdFrame3_two]
      exact (pointOnBoundary3_iff haB hne1 hne2 hlB_ne cB 0 0 xB
        (by rw [← stdFrame3_one, ← stdFrame3_two]; exact isCorner3D_iff_isNCorner.mp hcorB)
        ![xB, 0, 0] (by simp [xB, mul_div_cancel₀ _ hB0]) (by simp) (by simp)).mpr (by simp)
    · rw [stdFrame3_zero, stdFrame3_three, stdFrame3_two]
      exact (pointOnBoundary3_iff hne0 hne3 hne2 hlB_ne 0 (-1) 0 xB hcor032 ![0, 1, 0]
        (by simp) (by simp) (by simp)).mpr (by simp)
    · exact (parallelOrCoinc2_z0_iff hlB_ne hlB_ne xC xB hlC_l hlB_l).mpr (by simp)
    · rw [stdFrame3_one, stdFrame3_two]
      exact (pointOnBoundary3_iff haC hne1 hne2 hlB_ne cC 0 0 xC
        (by rw [← stdFrame3_one, ← stdFrame3_two]; exact isCorner3D_iff_isNCorner.mp hcorC)
        ![xC, 0, 0] (by simp [xC, mul_div_cancel₀ _ hC0]) (by simp) (by simp)).mpr (by simp)
    · rw [stdFrame3_zero, stdFrame3_two]
      have hcorM : IsNCorner ![lA, ROQ.rationalHalfSpace ![1, 0, 0] hne0 0,
          ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] := by
        let aV : Fin 3 → (Fin 3 → ℚ) := ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1] ]
        have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
        have hfn : ![lA, ROQ.rationalHalfSpace ![1, 0, 0] hne0 0,
            ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] =
            fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![xA, 0, 0] i) := by
          funext i; fin_cases i <;> rfl
        rw [hfn, isNCorner_iff_det_ne_zero haV ![xA, 0, 0], Matrix.det_fin_three]; norm_num [aV]
      exact (pointOnBoundary3_iff hlA_ne hne0 hne2 hlB_ne xA 0 0 xC hcorM ![0, xA, 0]
        (by simp) (by simp) (by simp)).mpr (by simpa [xA, xB, xC, mul_comm] using heq)

/-- Permuting the four faces of an oriented 3D coordinate frame always yields an oriented 3D
coordinate frame. -/
theorem isFrame3D_comp_perm {f : Fin 4 → ROQ 3} (hf : IsFrame3D f) (π : Equiv.Perm (Fin 4)) :
    IsFrame3D (f ∘ π) := by
  have hf' := (isOrientedSimplex_iff f).mp ((isFrame3D_iff f).mp hf)
  rw [isFrame3D_iff, isOrientedSimplex_iff]
  refine ⟨fun i => hf'.1 (π i), ?_, ?_, ?_⟩
  · intro k
    have hcor := (isNCorner_iff _).mp (hf'.2.1 (π k))
    rw [isNCorner_iff]
    refine ⟨fun j => hf'.1 (π (k.succAbove j)), fun σ => ?_⟩
    -- Build the matching bijection between `{i | i ≠ k}` and `{i | i ≠ π k}` via `π`.
    have hex_equiv :
        ∃ e : Fin 3 ≃ Fin 3, ∀ j : Fin 3, (π k).succAbove (e j) = π (k.succAbove j) := by
      have hinj : ∀ j : Fin 3, π (k.succAbove j) ≠ π k := fun j h =>
        Fin.succAbove_ne k j (π.injective h)
      let g : Fin 3 → Fin 3 := fun j =>
        let y := π (k.succAbove j)
        if hlt : y.val < (π k).val then ⟨y.val, by omega⟩
        else ⟨y.val - 1, by
          have hne : y.val ≠ (π k).val := fun hv => hinj j (Fin.ext hv)
          omega⟩
      have hg_spec : ∀ j : Fin 3, (π k).succAbove (g j) = π (k.succAbove j) := by
        intro j
        have hne : (π (k.succAbove j)).val ≠ (π k).val := fun hv => hinj j (Fin.ext hv)
        by_cases hlt : (π (k.succAbove j)).val < (π k).val
        · have hgj : g j = ⟨(π (k.succAbove j)).val, by omega⟩ := by
            simp only [g, hlt, ↓reduceDIte]
          rw [hgj, Fin.succAbove_of_castSucc_lt]
          · exact Fin.ext rfl
          · exact hlt
        · have hgj : g j = ⟨(π (k.succAbove j)).val - 1, by omega⟩ := by
            simp only [g, hlt, ↓reduceDIte]
          rw [hgj, Fin.succAbove_of_le_castSucc]
          · exact Fin.ext (by dsimp; omega)
          · change (π k).val ≤ (π (k.succAbove j)).val - 1; omega
      have hg_inj : Function.Injective g := fun j₁ j₂ h => by
        have := congrArg (π k).succAbove h
        rw [hg_spec, hg_spec] at this
        exact Fin.succAbove_right_injective (π.injective this)
      exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), hg_spec⟩
    obtain ⟨e, he⟩ := hex_equiv
    have hne := hcor.2 (σ ∘ e.symm)
    intro h0; apply hne
    have hinf_eq : (Finset.univ.inf fun j : Fin 3 =>
        if (σ ∘ e.symm) j then f ((π k).succAbove j) else (f ((π k).succAbove j))ᶜ) =
        Finset.univ.inf (fun j : Fin 3 =>
          if σ j then f (π (k.succAbove j)) else (f (π (k.succAbove j)))ᶜ) := by
      apply le_antisymm
      · refine Finset.le_inf fun j _ => ?_
        have hle := Finset.inf_le (f := fun j : Fin 3 =>
          if (σ ∘ e.symm) j then f ((π k).succAbove j) else (f ((π k).succAbove j))ᶜ)
          (Finset.mem_univ (e j))
        simpa [he j] using hle
      · refine Finset.le_inf fun j _ => ?_
        have hle := Finset.inf_le (f := fun j : Fin 3 =>
          if σ j then f (π (k.succAbove j)) else (f (π (k.succAbove j)))ᶜ)
          (Finset.mem_univ (e.symm j))
        have he' := he (e.symm j)
        rw [e.apply_symm_apply] at he'
        simpa [he'] using hle
    rw [hinf_eq]; exact h0
  · have heq : Finset.univ.inf (f ∘ π) = Finset.univ.inf f := by
      apply le_antisymm
      · refine Finset.le_inf fun i _ => ?_
        simpa using Finset.inf_le (f := f ∘ π) (Finset.mem_univ (π.symm i))
      · refine Finset.le_inf fun i _ => Finset.inf_le (f := f) (Finset.mem_univ (π i))
    rw [heq]; exact hf'.2.2.1
  · have heq : Finset.univ.inf (fun i => ((f ∘ π) i)ᶜ) = Finset.univ.inf (fun i => (f i)ᶜ) := by
      apply le_antisymm
      · refine Finset.le_inf fun i _ => ?_
        simpa using Finset.inf_le (f := fun j => (f (π j))ᶜ) (Finset.mem_univ (π.symm i))
      · refine Finset.le_inf fun i _ =>
          Finset.inf_le (f := fun j => (f j)ᶜ) (Finset.mem_univ (π i))
    rw [heq]; exact hf'.2.2.2

/-- Componentwise identity between `stdFrame3` and `stdSimplexFrame 3`. -/
theorem stdFrame3_eq_stdSimplexFrame (i : Fin 4) :
    stdFrame3 i = stdSimplexFrame 3 (by decide) i := by
  fin_cases i
  · change stdFrame3 0 = stdSimplexFrame 3 (by decide) (0 : Fin 3).castSucc
    rw [stdFrame3_zero, stdSimplexFrame_castSucc]
    apply SetLike.coe_injective
    rw [ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
    ext x; simp [mem_rationalHalfSpaceSet_iff, ratDot3_apply]
  · change stdFrame3 1 = stdSimplexFrame 3 (by decide) (1 : Fin 3).castSucc
    rw [stdFrame3_one, stdSimplexFrame_castSucc]
    apply SetLike.coe_injective
    rw [ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
    ext x; simp [mem_rationalHalfSpaceSet_iff, ratDot3_apply]
  · change stdFrame3 2 = stdSimplexFrame 3 (by decide) (2 : Fin 3).castSucc
    rw [stdFrame3_two, stdSimplexFrame_castSucc]
    apply SetLike.coe_injective
    rw [ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
    ext x; simp [mem_rationalHalfSpaceSet_iff, ratDot3_apply]
  · change stdFrame3 3 = stdSimplexFrame 3 (by decide) (Fin.last 3)
    rw [stdFrame3_three, stdSimplexFrame_last]
    apply SetLike.coe_injective
    rw [ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
    ext x; simp [mem_rationalHalfSpaceSet_iff, ratDot3_apply]

/-- Corollary (`main.tex:433-437`): Addition and multiplication are first-order definable in every
plane `∂(f k)` (`k : Fin 4`) bounding the half-spaces of a coordinate frame `f` in `M³`.
Concretely, for any choice of reference plane `k : Fin 4`, permuting the frame via a permutation
`π` sending `2 ↦ k` yields `L_{conv, ≤}`-definable addition and multiplication relations on
`∂(f k)` matching field addition and multiplication in the induced affine coordinate system. -/
theorem add_mul_definable_in_every_frame_plane (k : Fin 4) :
    ∃ (π : Equiv.Perm (Fin 4)), π 2 = k ∧
      SpatialDef 3 (fun v : (Fin 4 ⊕ Fin 3) → ROQ 3 =>
        AddRel3D (fun i => v (Sum.inl (π i)))
          (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2))) ∧
      SpatialDef 3 (fun v : (Fin 4 ⊕ Fin 3) → ROQ 3 =>
        MulRel3D (fun i => v (Sum.inl (π i)))
          (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2))) ∧
      ∀ (f : Fin 4 → ROQ 3), IsFrame3D f →
        ∃! τ : RatAffineEquiv 3, ∀ i : Fin 4, τ.mapROQ (stdFrame3 i) = f (π i) := by
  refine ⟨Equiv.swap 2 k, Equiv.swap_apply_left 2 k,
    spatialDef_addRel3D (fun i => Sum.inl (Equiv.swap 2 k i))
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 2),
    spatialDef_mulRel3D (fun i => Sum.inl (Equiv.swap 2 k i))
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 2),
    fun f hf => ?_⟩
  obtain ⟨τ, hτ, huniq⟩ := existsUnique_ratAffine_of_isOrientedSimplex (by decide)
    ((isFrame3D_iff _).mp (isFrame3D_comp_perm hf (Equiv.swap 2 k)))
  refine ⟨τ, fun i => ?_, fun τ' hτ' => huniq τ' fun i => ?_⟩
  · rw [stdFrame3_eq_stdSimplexFrame]; exact hτ i
  · rw [← stdFrame3_eq_stdSimplexFrame]; exact hτ' i

/-- Natural-number axis predicate on a 3D frame `f`: `h` crosses the `x`-axis at `(k, 0, 0)`. -/
def NatAxis3D : ℕ → (Fin 4 → ROQ 3) → ROQ 3 → Prop
  | 0, f, h => IsFrame3D f ∧ IsCorner3D h (f 1) (f 2) ∧ PointOnBoundary ![f 0, f 1, f 2] h
  | 1, f, h => IsFrame3D f ∧ IsCorner3D h (f 1) (f 2) ∧ PointOnBoundary ![f 3, f 1, f 2] h
  | k + 2, f, h => ∃ hPrev : ROQ 3, NatAxis3D (k + 1) f hPrev ∧ AddRel3D f hPrev (f 3) h

/-- Integer axis point predicate on a 3D frame `f`: `h` crosses the `x`-axis at `(z, 0, 0)`. -/
def IntAxis3D (z : ℤ) (f : Fin 4 → ROQ 3) (h : ROQ 3) : Prop :=
  if 0 ≤ z then NatAxis3D z.toNat f h
  else ∃ hPos : ROQ 3, NatAxis3D (-z).toNat f hPos ∧ AddRel3D f h hPos (f 0)

/-- Rational axis point predicate on a 3D frame `f`: `h` crosses the `x`-axis at `(q, 0, 0)`. -/
def RatAxis3D (q : ℚ) (f : Fin 4 → ROQ 3) (h : ROQ 3) : Prop :=
  ∃ hNum hDen : ROQ 3,
    IntAxis3D q.num f hNum ∧ NatAxis3D q.den f hDen ∧ MulRel3D f hDen h hNum

theorem spatialDef_natAxis3D (k : ℕ) {α : Type*} (fIdx : Fin 4 → α) (iH : α) :
    SpatialDef 3 (fun v : α → ROQ 3 => NatAxis3D k (fun j => v (fIdx j)) (v iH)) := by
  induction k generalizing α with
  | zero =>
    have hpt : SpatialDef 3 (fun v : α → ROQ 3 =>
        PointOnBoundary ![v (fIdx 0), v (fIdx 1), v (fIdx 2)] (v iH)) :=
      spatialDef_congr (spatialDef_pointOnBoundary (n := 3) ![fIdx 0, fIdx 1, fIdx 2] iH)
        (fun v => by
          have : (fun j : Fin 3 => v (![fIdx 0, fIdx 1, fIdx 2] j)) =
              ![v (fIdx 0), v (fIdx 1), v (fIdx 2)] := by funext j; fin_cases j <;> rfl
          rw [this])
    exact (spatialDef_isFrame3D fIdx).and ((spatialDef_isCorner3D iH (fIdx 1) (fIdx 2)).and hpt)
  | succ k ih =>
    cases k with
    | zero =>
      have hpt : SpatialDef 3 (fun v : α → ROQ 3 =>
          PointOnBoundary ![v (fIdx 3), v (fIdx 1), v (fIdx 2)] (v iH)) :=
        spatialDef_congr (spatialDef_pointOnBoundary (n := 3) ![fIdx 3, fIdx 1, fIdx 2] iH)
          (fun v => by
            have : (fun j : Fin 3 => v (![fIdx 3, fIdx 1, fIdx 2] j)) =
                ![v (fIdx 3), v (fIdx 1), v (fIdx 2)] := by funext j; fin_cases j <;> rfl
            rw [this])
      exact (spatialDef_isFrame3D fIdx).and ((spatialDef_isCorner3D iH (fIdx 1) (fIdx 2)).and hpt)
    | succ k' =>
      have hprev := ih (fun j => some (fIdx j)) none
      have hadd := spatialDef_addRel3D (fun j => some (fIdx j)) none (some (fIdx 3)) (some iH)
      exact spatialDef_congr (hprev.and hadd).exists_var (fun v => by
        simp only [NatAxis3D, Option.elim'_some, Option.elim'_none])

theorem spatialDef_intAxis3D (z : ℤ) {α : Type*} (fIdx : Fin 4 → α) (iH : α) :
    SpatialDef 3 (fun v : α → ROQ 3 => IntAxis3D z (fun j => v (fIdx j)) (v iH)) := by
  unfold IntAxis3D
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte]
    exact spatialDef_natAxis3D z.toNat fIdx iH
  · simp only [hz, ↓reduceIte]
    have hpos := spatialDef_natAxis3D (-z).toNat (fun j => some (fIdx j)) none
    have hadd := spatialDef_addRel3D (fun j => some (fIdx j)) (some iH) none (some (fIdx 0))
    exact spatialDef_congr (hpos.and hadd).exists_var (fun v => by
      simp only [Option.elim'_some, Option.elim'_none])

theorem spatialDef_ratAxis3D (q : ℚ) {α : Type*} (fIdx : Fin 4 → α) (iH : α) :
    SpatialDef 3 (fun v : α → ROQ 3 => RatAxis3D q (fun j => v (fIdx j)) (v iH)) := by
  let Pbody : ((α ⊕ Fin 2) → ROQ 3) → Prop := fun w =>
    IntAxis3D q.num (fun j => w (Sum.inl (fIdx j))) (w (Sum.inr 0)) ∧
    NatAxis3D q.den (fun j => w (Sum.inl (fIdx j))) (w (Sum.inr 1)) ∧
    MulRel3D (fun j => w (Sum.inl (fIdx j))) (w (Sum.inr 1)) (w (Sum.inl iH)) (w (Sum.inr 0))
  have hbody : SpatialDef 3 Pbody :=
    (spatialDef_intAxis3D q.num (fun j => Sum.inl (fIdx j)) (Sum.inr (0 : Fin 2))).and
      ((spatialDef_natAxis3D q.den (fun j => Sum.inl (fIdx j)) (Sum.inr (1 : Fin 2))).and
        (spatialDef_mulRel3D (fun j => Sum.inl (fIdx j)) (Sum.inr (1 : Fin 2))
          (Sum.inl iH) (Sum.inr (0 : Fin 2))))
  refine spatialDef_congr hbody.exists_tuple (fun v => ?_)
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u 0, u 1, hu⟩
  · rintro ⟨hN, hD, h⟩; exact ⟨![hN, hD], h⟩

theorem natAxis3D_stdFrame3_iff (k : ℕ) (h : ROQ 3) :
    NatAxis3D k stdFrame3 h ↔
      ∃ (a : Fin 3 → ℚ) (ha : a ≠ 0) (c : ℚ),
        h = ROQ.rationalHalfSpace a ha c ∧ a 0 ≠ 0 ∧ c / a 0 = (k : ℚ) := by
  have hne0 : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hne1 : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 1; simp at this
  have hne2 : (![0, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 2; simp at this
  have hne3 : (![-1, -1, -1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hcor012 : IsNCorner ![ROQ.rationalHalfSpace ![1, 0, 0] hne0 0,
      ROQ.rationalHalfSpace ![0, 1, 0] hne1 0, ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] := by
    let aV : Fin 3 → (Fin 3 → ℚ) := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
    have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
    have hfn : ![ROQ.rationalHalfSpace ![1, 0, 0] hne0 0, ROQ.rationalHalfSpace ![0, 1, 0] hne1 0,
        ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] =
        fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![0, 0, 0] i) := by
      funext i; fin_cases i <;> rfl
    rw [hfn, isNCorner_iff_det_ne_zero haV ![0, 0, 0], Matrix.det_fin_three]; norm_num [aV]
  have hcor312 : IsNCorner ![ROQ.rationalHalfSpace ![-1, -1, -1] hne3 (-1),
      ROQ.rationalHalfSpace ![0, 1, 0] hne1 0, ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] := by
    let aV : Fin 3 → (Fin 3 → ℚ) := ![![-1, -1, -1], ![0, 1, 0], ![0, 0, 1] ]
    have haV : ∀ i, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
    have hfn : ![ROQ.rationalHalfSpace ![-1, -1, -1] hne3 (-1),
        ROQ.rationalHalfSpace ![0, 1, 0] hne1 0, ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] =
        fun i => ROQ.rationalHalfSpace (aV i) (haV i) (![-1, 0, 0] i) := by
      funext i; fin_cases i <;> rfl
    rw [hfn, isNCorner_iff_det_ne_zero haV ![-1, 0, 0], Matrix.det_fin_three]; norm_num [aV]
  induction k generalizing h with
  | zero =>
    constructor
    · rintro ⟨_, hcor, hpt⟩
      obtain ⟨a, ha, c, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isCorner3D_first_hs hcor)
      have ha0 : a 0 ≠ 0 := (isCorner3D_axisX_iff a ha c).mp hcor
      rw [stdFrame3_zero, stdFrame3_one, stdFrame3_two] at hpt
      have h0 := (pointOnBoundary3_iff hne0 hne1 hne2 ha 0 0 0 c hcor012 ![0, 0, 0]
        (by simp) (by simp) (by simp)).mp hpt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, add_zero] at h0
      exact ⟨a, ha, c, rfl, ha0, by simp [← h0]⟩
    · rintro ⟨a, ha, c, rfl, ha0, hdiv⟩
      have hc0 : c = 0 := by simpa using (div_eq_iff ha0).mp hdiv
      refine ⟨isFrame3D_stdFrame3, (isCorner3D_axisX_iff a ha c).mpr ha0, ?_⟩
      rw [stdFrame3_zero, stdFrame3_one, stdFrame3_two]
      exact (pointOnBoundary3_iff hne0 hne1 hne2 ha 0 0 0 c hcor012 ![0, 0, 0]
        (by simp) (by simp) (by simp)).mpr (by simp [hc0])
  | succ k ih =>
    cases k with
    | zero =>
      constructor
      · rintro ⟨_, hcor, hpt⟩
        obtain ⟨a, ha, c, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isCorner3D_first_hs hcor)
        have ha0 : a 0 ≠ 0 := (isCorner3D_axisX_iff a ha c).mp hcor
        rw [stdFrame3_three, stdFrame3_one, stdFrame3_two] at hpt
        have h1 := (pointOnBoundary3_iff hne3 hne1 hne2 ha (-1) 0 0 c hcor312 ![1, 0, 0]
          (by simp) (by simp) (by simp)).mp hpt
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, mul_one, mul_zero, add_zero] at h1
        exact ⟨a, ha, c, rfl, ha0, by rw [← h1, div_self ha0]; norm_num⟩
      · rintro ⟨a, ha, c, rfl, ha0, hdiv⟩
        have hc1 : c = a 0 := by simpa using (div_eq_iff ha0).mp hdiv
        refine ⟨isFrame3D_stdFrame3, (isCorner3D_axisX_iff a ha c).mpr ha0, ?_⟩
        rw [stdFrame3_three, stdFrame3_one, stdFrame3_two]
        exact (pointOnBoundary3_iff hne3 hne1 hne2 ha (-1) 0 0 c hcor312 ![1, 0, 0]
          (by simp) (by simp) (by simp)).mpr (by simp [hc1])
    | succ k' =>
      constructor
      · rintro ⟨hPrev, hprev_nat, hadd⟩
        obtain ⟨aP, haP, cP, rfl, haP0, hdivP⟩ := (ih hPrev).mp hprev_nat
        obtain ⟨a, ha, c, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isCorner3D_first_hs hadd.2.2.2.1)
        have ha0 : a 0 ≠ 0 := (isCorner3D_axisX_iff a ha c).mp hadd.2.2.2.1
        rw [stdFrame3_three] at hadd
        have hsum := (addRel3D_stdFrame3_iff haP hne3 ha cP (-1) c haP0 (by norm_num) ha0).mp hadd
        refine ⟨a, ha, c, rfl, ha0, ?_⟩
        push_cast at hdivP ⊢
        simp only [Matrix.cons_val_zero] at hsum
        have h1 : (-1 : ℚ) / (-1 : ℚ) = 1 := by norm_num
        linarith
      · rintro ⟨a, ha, c, rfl, ha0, hdiv⟩
        let hPrev : ROQ 3 := ROQ.rationalHalfSpace ![1, 0, 0] hne0 ((k' + 1 : ℕ) : ℚ)
        refine ⟨hPrev,
          (ih hPrev).mpr ⟨![1, 0, 0], hne0, ((k' + 1 : ℕ) : ℚ), rfl, by norm_num, by simp⟩, ?_⟩
        rw [stdFrame3_three]
        apply (addRel3D_stdFrame3_iff hne0 hne3 ha ((k' + 1 : ℕ) : ℚ) (-1) c
          (by norm_num) (by norm_num) ha0).mpr
        simp only [Matrix.cons_val_zero, div_one]
        push_cast at hdiv ⊢
        linarith

theorem intAxis3D_stdFrame3_iff (z : ℤ) (h : ROQ 3) :
    IntAxis3D z stdFrame3 h ↔
      ∃ (a : Fin 3 → ℚ) (ha : a ≠ 0) (c : ℚ),
        h = ROQ.rationalHalfSpace a ha c ∧ a 0 ≠ 0 ∧ c / a 0 = (z : ℚ) := by
  have hne0 : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  unfold IntAxis3D
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte, natAxis3D_stdFrame3_iff]
    have hcast : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by
      have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
      exact_mod_cast this
    simp only [hcast]
  · simp only [hz, ↓reduceIte]
    have hneg_nonneg : 0 ≤ -z := by omega
    have hcast : (((-z).toNat : ℕ) : ℚ) = -(z : ℚ) := by
      have : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg hneg_nonneg
      exact_mod_cast this
    constructor
    · rintro ⟨hPos, hpos_nat, hadd⟩
      obtain ⟨aP, haP, cP, rfl, haP0, hdivP⟩ := (natAxis3D_stdFrame3_iff _ _).mp hpos_nat
      obtain ⟨a, ha, c, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isCorner3D_first_hs hadd.2.1)
      have ha0 : a 0 ≠ 0 := (isCorner3D_axisX_iff a ha c).mp hadd.2.1
      rw [stdFrame3_zero] at hadd
      have hsum := (addRel3D_stdFrame3_iff ha haP hne0 c cP 0 ha0 haP0 (by norm_num)).mp hadd
      simp only [Matrix.cons_val_zero, zero_div] at hsum
      exact ⟨a, ha, c, rfl, ha0, by linarith⟩
    · rintro ⟨a, ha, c, rfl, ha0, hdiv⟩
      let hPos : ROQ 3 := ROQ.rationalHalfSpace ![1, 0, 0] hne0 (((-z).toNat : ℕ) : ℚ)
      refine ⟨hPos,
        (natAxis3D_stdFrame3_iff _ _).mpr ⟨![1, 0, 0], hne0, _, rfl, by norm_num, by simp⟩, ?_⟩
      rw [stdFrame3_zero]
      apply (addRel3D_stdFrame3_iff ha hne0 hne0 c (((-z).toNat : ℕ) : ℚ) 0
        ha0 (by norm_num) (by norm_num)).mpr
      simp only [Matrix.cons_val_zero, div_one]
      linarith

theorem ratAxis3D_stdFrame3_iff (q : ℚ) (h : ROQ 3) :
    RatAxis3D q stdFrame3 h ↔
      ∃ (a : Fin 3 → ℚ) (ha : a ≠ 0) (c : ℚ),
        h = ROQ.rationalHalfSpace a ha c ∧ a 0 ≠ 0 ∧ c / a 0 = q := by
  have hne0 : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  have hden_ne : (q.den : ℚ) ≠ 0 := hden_pos.ne'
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  constructor
  · rintro ⟨hNum, hDen, hN, hD, hmul⟩
    obtain ⟨aN, haN, cN, rfl, haN0, hdivN⟩ := (intAxis3D_stdFrame3_iff _ _).mp hN
    obtain ⟨aD, haD, cD, rfl, haD0, hdivD⟩ := (natAxis3D_stdFrame3_iff _ _).mp hD
    obtain ⟨a, ha, c, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isCorner3D_first_hs hmul.2.2.1)
    have ha0 : a 0 ≠ 0 := (isCorner3D_axisX_iff a ha c).mp hmul.2.2.1
    have hprod := (mulRel3D_stdFrame3_iff haD ha haN cD c cN haD0 ha0 haN0).mp hmul
    rw [hdivD, hdivN] at hprod
    refine ⟨a, ha, c, rfl, ha0, ?_⟩
    rw [← hq_eq, eq_div_iff hden_ne, mul_comm]
    exact hprod
  · rintro ⟨a, ha, c, rfl, ha0, hdiv⟩
    let hNum : ROQ 3 := ROQ.rationalHalfSpace ![1, 0, 0] hne0 (q.num : ℚ)
    let hDen : ROQ 3 := ROQ.rationalHalfSpace ![1, 0, 0] hne0 (q.den : ℚ)
    refine ⟨hNum, hDen,
      (intAxis3D_stdFrame3_iff _ _).mpr ⟨![1, 0, 0], hne0, _, rfl, by norm_num, by simp⟩,
      (natAxis3D_stdFrame3_iff _ _).mpr ⟨![1, 0, 0], hne0, _, rfl, by norm_num, by simp⟩, ?_⟩
    apply (mulRel3D_stdFrame3_iff hne0 ha hne0 (q.den : ℚ) c (q.num : ℚ)
      (by norm_num) ha0 (by norm_num)).mpr
    simp only [Matrix.cons_val_zero, div_one]
    rw [hdiv]
    have hmul_den := mul_div_cancel₀ (q.num : ℚ) hden_ne
    rwa [hq_eq] at hmul_den

/-- Theorem `thm:8` (`main.tex:443-449`): For every rational number `q : ℚ`, there is an
`L_{conv, ≤}`-formula `φ` (over a 3D coordinate frame `f` and a half-space `m`) such that for any
coordinate frame `f` (with unique rational affine map `τ` sending `stdFrame3` to `f`, origin
`O = τ(0,0,0)`, unit `I = τ(1,0,0)`) and any `m : ROQ 3`, `φ` holds iff `m` crosses the `x`-axis
at the unique point `M` satisfying `M -ᵥ O = (q : ℝ) • (I -ᵥ O)` (`OM = q · OI`). -/
theorem exists_rational_axis_formula_3D (q : ℚ) :
    ∃ φ : spatialLang.Formula (Fin 4 ⊕ Unit),
      ∀ (f : Fin 4 → ROQ 3), IsFrame3D f →
        ∃! τ : RatAffineEquiv 3,
          (∀ i : Fin 4, τ.mapROQ (stdFrame3 i) = f i) ∧
          ∀ m : ROQ 3,
            φ.Realize (Sum.elim f (fun _ => m)) ↔
              IsCorner3D m (f 1) (f 2) ∧
              ∃ M : EuclideanSpace ℝ (Fin 3),
                M ∈ frontier (m : Set _) ∩ frontier (f 1 : Set _) ∩ frontier (f 2 : Set _) ∧
                M -ᵥ τ.toAffineEquiv 0 =
                  (q : ℝ) • (τ.toAffineEquiv (ratPoint ![1, 0, 0]) -ᵥ τ.toAffineEquiv 0) := by
  have hdef := spatialDef_ratAxis3D q (fun i : Fin 4 => Sum.inl i) (Sum.inr ())
  obtain ⟨φ, hφ⟩ := spatialDef_iff.mp hdef
  refine ⟨φ, fun f hf => ?_⟩
  obtain ⟨τ, hτ0, hτ_uniq⟩ :=
    existsUnique_ratAffine_of_isOrientedSimplex (by decide) ((isFrame3D_iff f).mp hf)
  have hτ : ∀ i : Fin 4, τ.mapROQ (stdFrame3 i) = f i := fun i => by
    rw [stdFrame3_eq_stdSimplexFrame]; exact hτ0 i
  refine ⟨τ, ⟨hτ, fun m => ?_⟩, fun τ' hτ' => hτ_uniq τ' fun i => by
    rw [← stdFrame3_eq_stdSimplexFrame]; exact hτ'.1 i⟩
  have harg : (fun z : Fin 4 ⊕ Unit =>
      τ.symm.mapROQ (Sum.elim f (fun _ => m) z)) =
      Sum.elim stdFrame3 (fun _ => τ.symm.mapROQ m) := by
    funext z; cases z with
    | inl i =>
      simp only [Sum.elim_inl, ← hτ i, RatAffineEquiv.mapROQ_symm_apply]
    | inr _ => rfl
  have hreal : φ.Realize (Sum.elim f (fun _ => m)) ↔
      RatAxis3D q stdFrame3 (τ.symm.mapROQ m) := by
    rw [← τ.symm.realize_formula φ (Sum.elim f (fun _ => m)), harg, hφ]
    simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hreal, ratAxis3D_stdFrame3_iff]
  have hcor_iff : IsCorner3D m (f 1) (f 2) ↔
      IsCorner3D (τ.symm.mapROQ m) (stdFrame3 1) (stdFrame3 2) := by
    have hdefc := spatialDef_isCorner3D (0 : Fin 3) 1 2
    obtain ⟨ψ, hψ⟩ := spatialDef_iff.mp hdefc
    have h1 : ψ.Realize ![m, f 1, f 2] ↔ IsCorner3D m (f 1) (f 2) := by
      simpa using hψ ![m, f 1, f 2]
    have h2 : ψ.Realize ![τ.symm.mapROQ m, stdFrame3 1, stdFrame3 2] ↔
        IsCorner3D (τ.symm.mapROQ m) (stdFrame3 1) (stdFrame3 2) := by
      simpa using hψ ![τ.symm.mapROQ m, stdFrame3 1, stdFrame3 2]
    rw [← h1, ← h2]
    have harg' : (fun i : Fin 3 => τ.symm.mapROQ (![m, f 1, f 2] i)) =
        ![τ.symm.mapROQ m, stdFrame3 1, stdFrame3 2] := by
      funext i; fin_cases i
      · rfl
      · simp [← hτ 1, RatAffineEquiv.mapROQ_symm_apply]
      · simp [← hτ 2, RatAffineEquiv.mapROQ_symm_apply]
    rw [← harg', τ.symm.realize_formula]
  have hMq : τ.toAffineEquiv (ratPoint ![q, 0, 0]) -ᵥ τ.toAffineEquiv 0 =
      (q : ℝ) • (τ.toAffineEquiv (ratPoint ![1, 0, 0]) -ᵥ τ.toAffineEquiv 0) := by
    ext i
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      RatAffineEquiv.toAffineEquiv_apply, Fin.sum_univ_three, ratPoint_apply, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Rat.cast_zero, Rat.cast_one, mul_zero, mul_one, add_zero, zero_add]
    ring
  have hne1 : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 1; simp at this
  have hne2 : (![0, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 2; simp at this
  have hfr_map : ∀ (r : ROQ 3) (x : EuclideanSpace ℝ (Fin 3)),
      τ.toAffineEquiv x ∈ frontier ((τ.mapROQ r : ROQ 3) : Set _) ↔
        x ∈ frontier (r : Set _) := by
    intro r x
    have hfr := τ.toHomeomorph.image_frontier (r : Set (EuclideanSpace ℝ (Fin 3)))
    have himg : (τ.toAffineEquiv '' (r : Set (EuclideanSpace ℝ (Fin 3)))) =
        τ.toHomeomorph '' (r : Set (EuclideanSpace ℝ (Fin 3))) :=
      Set.image_congr fun y _ => (τ.toHomeomorph_apply y).symm
    rw [RatAffineEquiv.coe_mapROQ, himg, ← hfr, ← τ.toHomeomorph_apply x]
    exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← τ.toHomeomorph.injective hyx]; exact hy,
      fun hx => ⟨x, hx, rfl⟩⟩
  constructor
  · rintro ⟨a, ha, c, hmeq, ha0, hdiv⟩
    have hc_eq : c = a 0 * q := by
      have := (div_eq_iff ha0).mp hdiv; linarith
    have hcor' : IsCorner3D (τ.symm.mapROQ m) (stdFrame3 1) (stdFrame3 2) := by
      rw [hmeq]; exact (isCorner3D_axisX_iff a ha c).mpr ha0
    refine ⟨hcor_iff.mpr hcor', τ.toAffineEquiv (ratPoint ![q, 0, 0]), ?_, hMq⟩
    have hm_img : m = τ.mapROQ (τ.symm.mapROQ m) := (τ.mapROQ_apply_symm m).symm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hm_img, hfr_map, hmeq, ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha c,
        mem_rationalHyperplane_iff, ratDot_ratPoint, Fin.sum_univ_three]
      simp [hc_eq]
    · rw [← hτ 1, hfr_map, stdFrame3_one, ROQ.coe_rationalHalfSpace,
        frontier_rationalHalfSpaceSet hne1 0, mem_rationalHyperplane_iff, ratDot_ratPoint,
        Fin.sum_univ_three]
      simp
    · rw [← hτ 2, hfr_map, stdFrame3_two, ROQ.coe_rationalHalfSpace,
        frontier_rationalHalfSpaceSet hne2 0, mem_rationalHyperplane_iff, ratDot_ratPoint,
        Fin.sum_univ_three]
      simp
  · rintro ⟨hcor, M, ⟨⟨hMm, hMf1⟩, hMf2⟩, hMvec⟩
    have hcor' : IsCorner3D (τ.symm.mapROQ m) (stdFrame3 1) (stdFrame3 2) := hcor_iff.mp hcor
    obtain ⟨a, ha, c, hmeq⟩ := ROQ.isRationalHalfSpace_iff.mp (isCorner3D_first_hs hcor')
    have ha0 : a 0 ≠ 0 := (isCorner3D_axisX_iff a ha c).mp (hmeq ▸ hcor')
    have hMeq : M = τ.toAffineEquiv (ratPoint ![q, 0, 0]) := by
      rw [← hMq] at hMvec
      exact vsub_left_cancel hMvec
    have hm_img : m = τ.mapROQ (τ.symm.mapROQ m) := (τ.mapROQ_apply_symm m).symm
    rw [hMeq, hm_img, hfr_map, hmeq, ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha c,
      mem_rationalHyperplane_iff, ratDot_ratPoint, Fin.sum_univ_three] at hMm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero] at hMm
    have hc_eq : a 0 * q = c := by exact_mod_cast hMm
    refine ⟨a, ha, c, hmeq, ha0, ?_⟩
    rw [← hc_eq, mul_div_cancel_left₀ q ha0]

end ThreeDimPlanarArithmetic

end Papers.arxiv_2603_16308
