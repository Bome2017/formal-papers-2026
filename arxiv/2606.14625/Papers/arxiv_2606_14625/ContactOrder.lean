module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wacharin Wichiramala, Chatchawan Panraksa,
   "Wetzel's 30-60-90 Triangle Covers Unit Arcs", arXiv:2606.14625,
   https://arxiv.org/abs/2606.14625. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14625.CertData13
public import Papers.arxiv_2606_14625.SupportUnimodality
public import Papers.arxiv_2606_14625.WeakObstruction

import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Support-Reduced Obstructions, Contact Skeletons, and Branch Order Reductions

Formalization of the polygonal-to-weak support-reduced obstruction reduction
(`lem:reduced-obstruction`), reflection symmetry and `2`-scaled contact indexing, finite
support-contact input (`prop:support-input`), ordered middle support skeleton
(`lem:middle-skeleton`), special-contact order (`lem:order`), role alternatives
(`lem:contact-alternatives`), and parameter-order reductions for Subcase 1.1, Case 2, and Case 3
(`lem:subcase11-tail-reduction`, `lem:case2-order-reduction`, `lem:case3-order-reduction`) from
`arXiv:2606.14625` (Sections 2.3–2.5).
-/

public section

namespace Papers.arxiv_2606_14625

open Filter Metric Real Set Topology
open scoped NNReal ENNReal

private lemma plane_ext_iff (p q : Plane) : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

/-! ### 1. Positive and negative special support angles -/

/-- Positive special support-line directions `15°, 30°, 60°, 90°, 105°, 120°, 150°`. -/
inductive PosSpecialAngle where
  | deg15 | deg30 | deg60 | deg90 | deg105 | deg120 | deg150
  deriving DecidableEq, Repr

/-- Negative special support-line directions `-150°, -120°, -105°, -90°, -60°, -30°, -15°`. -/
inductive NegSpecialAngle where
  | degNeg150 | degNeg120 | degNeg105 | degNeg90 | degNeg60 | degNeg30 | degNeg15
  deriving DecidableEq, Repr

namespace PosSpecialAngle

/-- Integer degree value `15, 30, 60, 90, 105, 120, 150` of a `PosSpecialAngle`. -/
@[expose] def degVal : PosSpecialAngle → Int
  | .deg15 => 15 | .deg30 => 30 | .deg60 => 60 | .deg90 => 90
  | .deg105 => 105 | .deg120 => 120 | .deg150 => 150

/-- Radian measure `deg a.degVal` of a `PosSpecialAngle`. -/
@[expose] noncomputable def rad (a : PosSpecialAngle) : ℝ := deg a.degVal

/-- Reflected negative special angle `-a`. -/
@[expose] def toNeg : PosSpecialAngle → NegSpecialAngle
  | .deg15 => .degNeg15 | .deg30 => .degNeg30 | .deg60 => .degNeg60 | .deg90 => .degNeg90
  | .deg105 => .degNeg105 | .deg120 => .degNeg120 | .deg150 => .degNeg150

/-- Enumeration of all seven `PosSpecialAngle` values. -/
@[expose] def all : List PosSpecialAngle :=
  [.deg15, .deg30, .deg60, .deg90, .deg105, .deg120, .deg150]

theorem mem_all (a : PosSpecialAngle) : a ∈ all := by cases a <;> decide
theorem degVal_injective : Function.Injective degVal := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h
theorem rad_pos (a : PosSpecialAngle) : 0 < a.rad := by
  have hpi := Real.pi_pos; cases a <;> simp only [rad, degVal, deg_def] <;> norm_num <;> positivity
theorem rad_lt_pi (a : PosSpecialAngle) : a.rad < Real.pi := by
  have hpi := Real.pi_pos; cases a <;> simp only [rad, degVal, deg_def] <;> norm_num <;> linarith
theorem rad_lt_rad {a b : PosSpecialAngle} (h : a.degVal < b.degVal) : a.rad < b.rad :=
  mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) (div_pos Real.pi_pos (by norm_num))

@[simp] theorem rad_deg15 : deg15.rad = deg 15 := by norm_num [rad, degVal]
@[simp] theorem rad_deg30 : deg30.rad = deg 30 := by norm_num [rad, degVal]
@[simp] theorem rad_deg60 : deg60.rad = deg 60 := by norm_num [rad, degVal]
@[simp] theorem rad_deg90 : deg90.rad = deg 90 := by norm_num [rad, degVal]
@[simp] theorem rad_deg105 : deg105.rad = deg 105 := by norm_num [rad, degVal]
@[simp] theorem rad_deg120 : deg120.rad = deg 120 := by norm_num [rad, degVal]
@[simp] theorem rad_deg150 : deg150.rad = deg 150 := by norm_num [rad, degVal]

end PosSpecialAngle

namespace NegSpecialAngle

/-- Integer degree value `-150, -120, -105, -90, -60, -30, -15` of a `NegSpecialAngle`. -/
@[expose] def degVal : NegSpecialAngle → Int
  | .degNeg150 => -150 | .degNeg120 => -120 | .degNeg105 => -105 | .degNeg90 => -90
  | .degNeg60 => -60 | .degNeg30 => -30 | .degNeg15 => -15

/-- Radian measure `deg a.degVal` of a `NegSpecialAngle`. -/
@[expose] noncomputable def rad (a : NegSpecialAngle) : ℝ := deg a.degVal

/-- Reflected positive special angle `-a`. -/
@[expose] def toPos : NegSpecialAngle → PosSpecialAngle
  | .degNeg150 => .deg150 | .degNeg120 => .deg120 | .degNeg105 => .deg105 | .degNeg90 => .deg90
  | .degNeg60 => .deg60 | .degNeg30 => .deg30 | .degNeg15 => .deg15

/-- Enumeration of all seven `NegSpecialAngle` values. -/
@[expose] def all : List NegSpecialAngle :=
  [.degNeg150, .degNeg120, .degNeg105, .degNeg90, .degNeg60, .degNeg30, .degNeg15]

theorem mem_all (a : NegSpecialAngle) : a ∈ all := by cases a <;> decide
theorem degVal_injective : Function.Injective degVal := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h
theorem neg_pi_lt_rad (a : NegSpecialAngle) : -Real.pi < a.rad := by
  have hpi := Real.pi_pos; cases a <;> simp only [rad, degVal, deg_def] <;> norm_num <;> linarith
theorem rad_neg (a : NegSpecialAngle) : a.rad < 0 := by
  have hpi := Real.pi_pos; cases a <;> simp only [rad, degVal, deg_def] <;> norm_num <;> linarith
theorem rad_lt_rad {a b : NegSpecialAngle} (h : a.degVal < b.degVal) : a.rad < b.rad :=
  mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) (div_pos Real.pi_pos (by norm_num))

@[simp] theorem rad_degNeg150 : degNeg150.rad = deg (-150) := by norm_num [rad, degVal]
@[simp] theorem rad_degNeg120 : degNeg120.rad = deg (-120) := by norm_num [rad, degVal]
@[simp] theorem rad_degNeg105 : degNeg105.rad = deg (-105) := by norm_num [rad, degVal]
@[simp] theorem rad_degNeg90 : degNeg90.rad = deg (-90) := by norm_num [rad, degVal]
@[simp] theorem rad_degNeg60 : degNeg60.rad = deg (-60) := by norm_num [rad, degVal]
@[simp] theorem rad_degNeg30 : degNeg30.rad = deg (-30) := by norm_num [rad, degVal]
@[simp] theorem rad_degNeg15 : degNeg15.rad = deg (-15) := by norm_num [rad, degVal]

end NegSpecialAngle

@[simp] theorem PosSpecialAngle.toPos_toNeg (a : PosSpecialAngle) : a.toNeg.toPos = a := by
  cases a <;> rfl
@[simp] theorem NegSpecialAngle.toNeg_toPos (b : NegSpecialAngle) : b.toPos.toNeg = b := by
  cases b <;> rfl
@[simp] theorem PosSpecialAngle.degVal_toNeg (a : PosSpecialAngle) :
    a.toNeg.degVal = -a.degVal := by cases a <;> rfl
@[simp] theorem NegSpecialAngle.degVal_toPos (b : NegSpecialAngle) :
    b.toPos.degVal = -b.degVal := by cases b <;> rfl
@[simp] theorem PosSpecialAngle.rad_toNeg (a : PosSpecialAngle) : a.toNeg.rad = -a.rad := by
  simp only [NegSpecialAngle.rad, PosSpecialAngle.rad, degVal_toNeg, Int.cast_neg, deg_def]; ring
@[simp] theorem NegSpecialAngle.rad_toPos (b : NegSpecialAngle) : b.toPos.rad = -b.rad := by
  simp only [PosSpecialAngle.rad, NegSpecialAngle.rad, degVal_toPos, Int.cast_neg, deg_def]; ring

/-! ### 2. Normalized witness-role data, canonical contact map, and reflection -/

/-- Stabilized normalized witness-role data on `[0, L]`: a continuous curve `curve` on `[0, L]`
with compact convex hull `hull`, normalized horizontal contacts `0 ≤ t_neg3 ≤ t_0 ≤ t_3 ≤ L`
(`curve t_neg3 = (0, 0)`, `(curve t_3)₁ = 0`, `0 ≤ (curve t_3)₀`), and selected positive/negative
special-angle contacts classified into inner (`false`) and outer-tail (`true`) roles. -/
structure NormalizedRoleData (L : ℝ) where
  L_pos : 0 < L
  /-- Parameterized planar curve on `[0, L]`. -/
  curve : ℝ → Plane
  continuousOn_curve : ContinuousOn curve (Set.Icc 0 L)
  /-- Compact convex hull `convexHull ℝ (curve '' Set.Icc 0 L)`. -/
  hull : Set Plane
  hull_eq : hull = convexHull ℝ (curve '' Set.Icc 0 L)
  isCompact_hull : IsCompact hull
  /-- Parameter of normalized left `0°`-support point `P_{-3} = (0, 0)`. -/
  t_neg3 : ℝ
  /-- Parameter of `180°`-support point `P_0`. -/
  t_0 : ℝ
  /-- Parameter of right `0°`-support point `P_3` on `y = 0, x ≥ 0`. -/
  t_3 : ℝ
  t_bounds : 0 ≤ t_neg3 ∧ t_neg3 ≤ t_0 ∧ t_0 ≤ t_3 ∧ t_3 ≤ L
  eval_t_neg3 : curve t_neg3 = !₂[0, 0]
  eval_t3_y : (curve t_3) 1 = 0
  eval_t3_x_nonneg : 0 ≤ (curve t_3) 0
  touches_zero_neg3 : TouchesSupport hull 0 (curve t_neg3)
  touches_zero_3 : TouchesSupport hull 0 (curve t_3)
  touches_pi_0 : TouchesSupport hull Real.pi (curve t_0)
  /-- Selected parameter on `[0, L]` realizing each positive special support direction. -/
  posParam : PosSpecialAngle → ℝ
  /-- Outer-tail indicator (`true` iff in `[t_3, L]`, `false` iff in `[t_0, t_3]`). -/
  posOuter : PosSpecialAngle → Bool
  /-- Selected parameter on `[0, L]` realizing each negative special support direction. -/
  negParam : NegSpecialAngle → ℝ
  /-- Outer-tail indicator (`true` iff in `[0, t_neg3]`, `false` iff in `[t_neg3, t_0]`). -/
  negOuter : NegSpecialAngle → Bool
  posParam_mem : ∀ a, posParam a ∈ Set.Icc 0 L
  pos_touches : ∀ a, TouchesSupport hull a.rad (curve (posParam a))
  negParam_mem : ∀ a, negParam a ∈ Set.Icc 0 L
  neg_touches : ∀ a, TouchesSupport hull a.rad (curve (negParam a))
  posOuter_false_bounds : ∀ a, posOuter a = false → t_0 ≤ posParam a ∧ posParam a ≤ t_3
  posOuter_true_bounds : ∀ a, posOuter a = true → t_3 ≤ posParam a ∧ posParam a ≤ L
  posOuter_antitone : ∀ {a b : PosSpecialAngle},
    a.degVal ≤ b.degVal → posOuter b = true → posOuter a = true
  posInner_antitone : ∀ {a b : PosSpecialAngle},
    a.degVal < b.degVal → posOuter a = false → posOuter b = false → posParam b ≤ posParam a
  negOuter_false_bounds : ∀ a, negOuter a = false → t_neg3 ≤ negParam a ∧ negParam a ≤ t_0
  negOuter_true_bounds : ∀ a, negOuter a = true → 0 ≤ negParam a ∧ negParam a ≤ t_neg3
  negOuter_monotone : ∀ {a b : NegSpecialAngle},
    a.degVal ≤ b.degVal → negOuter a = true → negOuter b = true
  negInner_antitone : ∀ {a b : NegSpecialAngle},
    a.degVal < b.degVal → negOuter a = false → negOuter b = false → negParam b ≤ negParam a

namespace NormalizedRoleData

/-- Internal witness-slot index (`Fin 17`) for `2`-scaled contact label `k2`. -/
@[expose] def paramSlot : Int → Fin 17
  | -16 => ⟨10, by omega⟩ | -14 => ⟨11, by omega⟩ | -13 => ⟨12, by omega⟩
  | -12 => ⟨13, by omega⟩ | -10 => ⟨14, by omega⟩ | -8 => ⟨15, by omega⟩
  | -7 => ⟨16, by omega⟩ | -6 => ⟨0, by omega⟩ | -5 => ⟨12, by omega⟩
  | -4 => ⟨11, by omega⟩ | -2 => ⟨10, by omega⟩ | 0 => ⟨1, by omega⟩
  | 2 => ⟨9, by omega⟩ | 4 => ⟨8, by omega⟩ | 5 => ⟨7, by omega⟩
  | 6 => ⟨2, by omega⟩ | 7 => ⟨3, by omega⟩ | 8 => ⟨4, by omega⟩
  | 10 => ⟨5, by omega⟩ | 12 => ⟨6, by omega⟩ | 13 => ⟨7, by omega⟩
  | 14 => ⟨8, by omega⟩ | 16 => ⟨9, by omega⟩ | _ => ⟨0, by omega⟩

/-- Witness parameter lookup on `NormalizedRoleData L` by `Fin 17` slot. -/
@[expose] def getParamSlot {L : ℝ} (D : NormalizedRoleData L) (j : Fin 17) : ℝ :=
  match j.1 with
  | 0 => D.t_neg3 | 1 => D.t_0 | 2 => D.t_3
  | 3 => D.posParam .deg15 | 4 => D.posParam .deg30 | 5 => D.posParam .deg60
  | 6 => D.posParam .deg90 | 7 => D.posParam .deg105 | 8 => D.posParam .deg120
  | 9 => D.posParam .deg150 | 10 => D.negParam .degNeg150 | 11 => D.negParam .degNeg120
  | 12 => D.negParam .degNeg105 | 13 => D.negParam .degNeg90 | 14 => D.negParam .degNeg60
  | 15 => D.negParam .degNeg30 | _ => D.negParam .degNeg15

/-- Canonical `2`-scaled contact parameter lookup `k2 ↦ t(P_{k2/2})` matching `CertTypes.VarTag`. -/
@[expose] def paramAt {L : ℝ} (D : NormalizedRoleData L) (k2 : Int) : ℝ :=
  getParamSlot D (paramSlot k2)

section
variable {L : ℝ} (D : NormalizedRoleData L)
@[simp] theorem paramAt_neg16 : D.paramAt (-16) = D.negParam .degNeg150 := rfl
@[simp] theorem paramAt_neg14 : D.paramAt (-14) = D.negParam .degNeg120 := rfl
@[simp] theorem paramAt_neg13 : D.paramAt (-13) = D.negParam .degNeg105 := rfl
@[simp] theorem paramAt_neg12 : D.paramAt (-12) = D.negParam .degNeg90 := rfl
@[simp] theorem paramAt_neg10 : D.paramAt (-10) = D.negParam .degNeg60 := rfl
@[simp] theorem paramAt_neg8 : D.paramAt (-8) = D.negParam .degNeg30 := rfl
@[simp] theorem paramAt_neg7 : D.paramAt (-7) = D.negParam .degNeg15 := rfl
@[simp] theorem paramAt_neg6 : D.paramAt (-6) = D.t_neg3 := rfl
@[simp] theorem paramAt_neg5 : D.paramAt (-5) = D.negParam .degNeg105 := rfl
@[simp] theorem paramAt_neg4 : D.paramAt (-4) = D.negParam .degNeg120 := rfl
@[simp] theorem paramAt_neg2 : D.paramAt (-2) = D.negParam .degNeg150 := rfl
@[simp] theorem paramAt_zero : D.paramAt 0 = D.t_0 := rfl
@[simp] theorem paramAt_two : D.paramAt 2 = D.posParam .deg150 := rfl
@[simp] theorem paramAt_four : D.paramAt 4 = D.posParam .deg120 := rfl
@[simp] theorem paramAt_five : D.paramAt 5 = D.posParam .deg105 := rfl
@[simp] theorem paramAt_six : D.paramAt 6 = D.t_3 := rfl
@[simp] theorem paramAt_seven : D.paramAt 7 = D.posParam .deg15 := rfl
@[simp] theorem paramAt_eight : D.paramAt 8 = D.posParam .deg30 := rfl
@[simp] theorem paramAt_ten : D.paramAt 10 = D.posParam .deg60 := rfl
@[simp] theorem paramAt_twelve : D.paramAt 12 = D.posParam .deg90 := rfl
@[simp] theorem paramAt_thirteen : D.paramAt 13 = D.posParam .deg105 := rfl
@[simp] theorem paramAt_fourteen : D.paramAt 14 = D.posParam .deg120 := rfl
@[simp] theorem paramAt_sixteen : D.paramAt 16 = D.posParam .deg150 := rfl
end

/-- Canonical `2`-scaled planar contact point `P_{k2/2} = D.curve (D.paramAt k2)`. -/
@[expose] def pointAt {L : ℝ} (D : NormalizedRoleData L) (k2 : Int) : Plane :=
  D.curve (D.paramAt k2)

theorem paramAt_mem_Icc {L : ℝ} (D : NormalizedRoleData L) (k2 : Int) :
    D.paramAt k2 ∈ Set.Icc 0 L := by
  have ht_neg3 : D.t_neg3 ∈ Set.Icc 0 L :=
    ⟨D.t_bounds.1, D.t_bounds.2.1.trans (D.t_bounds.2.2.1.trans D.t_bounds.2.2.2)⟩
  have ht_0 : D.t_0 ∈ Set.Icc 0 L :=
    ⟨D.t_bounds.1.trans D.t_bounds.2.1, D.t_bounds.2.2.1.trans D.t_bounds.2.2.2⟩
  have ht_3 : D.t_3 ∈ Set.Icc 0 L :=
    ⟨D.t_bounds.1.trans (D.t_bounds.2.1.trans D.t_bounds.2.2.1), D.t_bounds.2.2.2⟩
  have hslot : ∀ j : Fin 17, D.getParamSlot j ∈ Set.Icc 0 L := fun j => by
    fin_cases j <;> first | exact ht_neg3 | exact ht_0 | exact ht_3 |
      exact D.posParam_mem _ | exact D.negParam_mem _
  exact hslot (paramSlot k2)

theorem curve_mem_hull {L : ℝ} (D : NormalizedRoleData L) {t : ℝ} (ht : t ∈ Set.Icc 0 L) :
    D.curve t ∈ D.hull := D.hull_eq ▸ subset_convexHull ℝ _ ⟨t, ht, rfl⟩

theorem pointAt_mem_hull {L : ℝ} (D : NormalizedRoleData L) (k2 : Int) :
    D.pointAt k2 ∈ D.hull := D.curve_mem_hull (D.paramAt_mem_Icc k2)

@[simp] theorem map_pointAt_eq {L : ℝ} (D : NormalizedRoleData L) (ks : List Int) :
    ks.map D.pointAt = (ks.map D.paramAt).map D.curve := by rw [List.map_map]; rfl

theorem ofReal_polyChainLength_pointAt_le {L : ℝ} (D : NormalizedRoleData L) {ks : List Int}
    (hord : ks.Pairwise (fun i j => D.paramAt i ≤ D.paramAt j)) :
    ENNReal.ofReal (polyChainLength (ks.map D.pointAt)) ≤ eVariationOn D.curve (Set.Icc 0 L) := by
  rw [D.map_pointAt_eq]
  exact ofReal_polyChainLength_le_eVariationOn
    (fun t ht => by rcases List.mem_map.mp ht with ⟨k, _, rfl⟩; exact D.paramAt_mem_Icc k)
    (List.Pairwise.map D.paramAt (fun _ _ h => h) hord)

/-- Euclidean reflection `(x, y) ↦ ((D.curve D.t_3)₀ - x, y)` across `x = x(P_3) / 2`. -/
@[expose] noncomputable def reflectIso {L : ℝ} (D : NormalizedRoleData L) : Plane ≃ᵢ Plane :=
  rigidMotion !₂[(D.curve D.t_3) 0, 0] (-1) 0 (-1) (by norm_num) (by norm_num)

@[simp] theorem reflectIso_apply {L : ℝ} (D : NormalizedRoleData L) (p : Plane) :
    D.reflectIso p = !₂[(D.curve D.t_3) 0 - p 0, p 1] := by
  rw [reflectIso, rigidMotion_apply, plane_ext_iff]
  change ((D.curve D.t_3) 0 + -1 * p 0 - -1 * 0 * p 1 = (D.curve D.t_3) 0 - p 0) ∧
    (0 + 0 * p 0 + -1 * -1 * p 1 = p 1)
  exact ⟨by ring, by ring⟩

theorem reflectIso_involutive {L : ℝ} (D : NormalizedRoleData L) (p : Plane) :
    D.reflectIso (D.reflectIso p) = p := by
  rw [reflectIso_apply, reflectIso_apply, plane_ext_iff]; exact ⟨by simp, rfl⟩

private lemma supportProj_reflectIso {L : ℝ} (D : NormalizedRoleData L) (X : Plane) (θ : ℝ) :
    supportProj (D.reflectIso X) (-θ) = -(D.curve D.t_3) 0 * Real.sin θ + supportProj X θ := by
  rw [reflectIso_apply, supportProj_def, supportProj_def, Real.sin_neg, Real.cos_neg]
  change ((D.curve D.t_3) 0 - X 0) * -Real.sin θ - X 1 * Real.cos θ = _; ring

private lemma touchesSupport_reflectIso {L : ℝ} (D : NormalizedRoleData L) {θ : ℝ} {X : Plane}
    (hX : TouchesSupport D.hull θ X) :
    TouchesSupport (D.reflectIso '' D.hull) (-θ) (D.reflectIso X) := by
  rw [touchesSupport_iff_forall_le D.isCompact_hull] at hX
  rw [touchesSupport_iff_forall_le (D.isCompact_hull.image D.reflectIso.continuous)]
  refine ⟨⟨X, hX.1, rfl⟩, fun _ ⟨Y, hY, hYeq⟩ => ?_⟩
  rw [← hYeq, supportProj_reflectIso, supportProj_reflectIso]; linarith [hX.2 Y hY]

/-- Horizontal reflection `(x, y) ↦ (x(P_3) - x, y)` combined with parameter reversal `t ↦ L - t`
on `NormalizedRoleData L`. -/
@[expose] noncomputable def reflect {L : ℝ} (D : NormalizedRoleData L) : NormalizedRoleData L where
  L_pos := D.L_pos
  curve := fun t => D.reflectIso (D.curve (L - t))
  continuousOn_curve := D.reflectIso.continuous.comp_continuousOn <|
    D.continuousOn_curve.comp (continuous_const.sub continuous_id).continuousOn
      fun _ ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  hull := D.reflectIso '' D.hull
  hull_eq := by
    have himg : (fun t => D.reflectIso (D.curve (L - t))) '' Set.Icc 0 L =
        D.reflectIso '' (D.curve '' Set.Icc 0 L) := by
      ext p; constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨D.curve (L - t), ⟨L - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨L - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp only [sub_sub_cancel]⟩
    rw [himg, D.hull_eq]
    simpa [IsometryEquiv.coeFn_toRealAffineIsometryEquiv] using
      D.reflectIso.toRealAffineIsometryEquiv.toAffineMap.image_convexHull (D.curve '' Set.Icc 0 L)
  isCompact_hull := D.isCompact_hull.image D.reflectIso.continuous
  t_neg3 := L - D.t_3
  t_0 := L - D.t_0
  t_3 := L - D.t_neg3
  t_bounds := ⟨by linarith [D.t_bounds.2.2.2], by linarith [D.t_bounds.2.2.1],
    by linarith [D.t_bounds.2.1], by linarith [D.t_bounds.1]⟩
  eval_t_neg3 := by
    rw [sub_sub_cancel, reflectIso_apply, plane_ext_iff]; exact ⟨sub_self _, D.eval_t3_y⟩
  eval_t3_y := by rw [sub_sub_cancel, reflectIso_apply, D.eval_t_neg3]; rfl
  eval_t3_x_nonneg := by
    have hx0 : (D.curve D.t_neg3) 0 = 0 := congrArg (· 0) D.eval_t_neg3
    rw [sub_sub_cancel, reflectIso_apply]
    simpa [hx0] using D.eval_t3_x_nonneg
  touches_zero_neg3 := by
    simpa only [sub_sub_cancel, neg_zero] using D.touchesSupport_reflectIso D.touches_zero_3
  touches_zero_3 := by
    simpa only [sub_sub_cancel, neg_zero] using D.touchesSupport_reflectIso D.touches_zero_neg3
  touches_pi_0 := by
    have h1 := D.touchesSupport_reflectIso D.touches_pi_0
    rw [touchesSupport_iff_forall_le (D.isCompact_hull.image D.reflectIso.continuous)] at h1 ⊢
    simpa only [sub_sub_cancel, supportProj_def, Real.sin_neg, Real.cos_neg, Real.sin_pi,
      Real.cos_pi, neg_zero] using h1
  posParam := fun a => L - D.negParam a.toNeg
  posOuter := fun a => D.negOuter a.toNeg
  negParam := fun b => L - D.posParam b.toPos
  negOuter := fun b => D.posOuter b.toPos
  posParam_mem := fun a =>
    ⟨by linarith [(D.negParam_mem a.toNeg).2], by linarith [(D.negParam_mem a.toNeg).1]⟩
  pos_touches := fun a => by
    simpa only [PosSpecialAngle.rad_toNeg, neg_neg, sub_sub_cancel] using
      D.touchesSupport_reflectIso (D.neg_touches a.toNeg)
  negParam_mem := fun b =>
    ⟨by linarith [(D.posParam_mem b.toPos).2], by linarith [(D.posParam_mem b.toPos).1]⟩
  neg_touches := fun b => by
    simpa only [NegSpecialAngle.rad_toPos, neg_neg, sub_sub_cancel] using
      D.touchesSupport_reflectIso (D.pos_touches b.toPos)
  posOuter_false_bounds := fun a h =>
    let ⟨h1, h2⟩ := D.negOuter_false_bounds a.toNeg h; ⟨by linarith, by linarith⟩
  posOuter_true_bounds := fun a h =>
    let ⟨h1, h2⟩ := D.negOuter_true_bounds a.toNeg h; ⟨by linarith, by linarith⟩
  posOuter_antitone := fun hab hb =>
    D.negOuter_monotone (by simp only [PosSpecialAngle.degVal_toNeg]; omega) hb
  posInner_antitone := fun {a b} hab ha hb => by
    linarith [D.negInner_antitone (a := b.toNeg) (b := a.toNeg)
      (by simp only [PosSpecialAngle.degVal_toNeg]; omega) hb ha]
  negOuter_false_bounds := fun b h =>
    let ⟨h1, h2⟩ := D.posOuter_false_bounds b.toPos h; ⟨by linarith, by linarith⟩
  negOuter_true_bounds := fun b h =>
    let ⟨h1, h2⟩ := D.posOuter_true_bounds b.toPos h; ⟨by linarith, by linarith⟩
  negOuter_monotone := fun hab ha =>
    D.posOuter_antitone (by simp only [NegSpecialAngle.degVal_toPos]; omega) ha
  negInner_antitone := fun {a b} hab ha hb => by
    linarith [D.posInner_antitone (a := b.toPos) (b := a.toPos)
      (by simp only [NegSpecialAngle.degVal_toPos]; omega) hb ha]

section
variable {L : ℝ} (D : NormalizedRoleData L)
@[simp] theorem reflect_curve (t : ℝ) : D.reflect.curve t = D.reflectIso (D.curve (L - t)) := rfl
@[simp] theorem reflect_hull : D.reflect.hull = D.reflectIso '' D.hull := rfl
@[simp] theorem reflect_posOuter (a : PosSpecialAngle) :
    D.reflect.posOuter a = D.negOuter a.toNeg := rfl
@[simp] theorem reflect_negOuter (b : NegSpecialAngle) :
    D.reflect.negOuter b = D.posOuter b.toPos := rfl
@[simp] theorem reflect_posParam (a : PosSpecialAngle) :
    D.reflect.posParam a = L - D.negParam a.toNeg := rfl
@[simp] theorem reflect_negParam (b : NegSpecialAngle) :
    D.reflect.negParam b = L - D.posParam b.toPos := rfl
end

/-- Euclidean covering of `D.reflect.hull` by any set `C` is equivalent to covering `D.hull`. -/
theorem isCoveredBy_reflect_hull_iff {L : ℝ} (D : NormalizedRoleData L) (C : Set Plane) :
    IsCoveredBy C D.reflect.hull ↔ IsCoveredBy C D.hull := by
  constructor <;> rintro ⟨g, hg⟩ <;> refine ⟨g.trans D.reflectIso, ?_⟩
  · intro x hx; obtain ⟨c, hc, hgc⟩ := hg ⟨x, hx, rfl⟩
    exact ⟨c, hc, by rw [IsometryEquiv.trans_apply, hgc, D.reflectIso_involutive]⟩
  · rintro _ ⟨x, hx, rfl⟩; obtain ⟨c, hc, hgc⟩ := hg hx
    exact ⟨c, hc, by rw [IsometryEquiv.trans_apply, hgc]⟩

private lemma polyChainLength_map_isometry (φ : Plane ≃ᵢ Plane) :
    ∀ pts : List Plane, polyChainLength (pts.map φ) = polyChainLength pts
  | [] => rfl | [_] => rfl
  | P :: Q :: rest => by
      rw [List.map_cons, List.map_cons, polyChainLength_cons_cons, polyChainLength_cons_cons,
        φ.dist_eq, ← List.map_cons, polyChainLength_map_isometry φ (Q :: rest)]

private lemma polyChainLength_reverse :
    ∀ pts : List Plane, polyChainLength pts.reverse = polyChainLength pts
  | [] => rfl | [_] => rfl
  | P :: Q :: rest => by
      have ih := polyChainLength_reverse (Q :: rest)
      have hrev : (P :: Q :: rest).reverse = rest.reverse ++ Q :: [P] := by
        simp [List.reverse_cons, List.append_assoc]
      have hsub : (Q :: rest).reverse = rest.reverse ++ [Q] := List.reverse_cons
      rw [hrev, polyChainLength_append_cons, ← hsub, ih]
      simp only [polyChainLength_cons_cons, polyChainLength_singleton, dist_comm Q P]; ring

/-- Reversing and reflecting `ts ⊆ [0, L]` preserves `[0, L]` membership, weak monotonicity, and
`polyChainLength`, bounding `polyChainLength (ts.map D.reflect.curve)` by `eVariationOn D.curve`. -/
theorem reflect_chain_properties {L : ℝ} (D : NormalizedRoleData L) {ts : List ℝ}
    (hts_mem : ∀ t ∈ ts, t ∈ Set.Icc 0 L) (hts_ord : ts.Pairwise (· ≤ ·)) :
    (∀ s ∈ ts.reverse.map (L - ·), s ∈ Set.Icc 0 L) ∧
      (ts.reverse.map (L - ·)).Pairwise (· ≤ ·) ∧
      polyChainLength (ts.map D.reflect.curve) =
        polyChainLength ((ts.reverse.map (L - ·)).map D.curve) ∧
      ENNReal.ofReal (polyChainLength (ts.map D.reflect.curve)) ≤
        eVariationOn D.curve (Set.Icc 0 L) := by
  have hmem' : ∀ s ∈ ts.reverse.map (L - ·), s ∈ Set.Icc 0 L := fun s hs => by
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    have ht' := hts_mem t (List.mem_reverse.mp ht); exact ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
  have hord' : (ts.reverse.map (L - ·)).Pairwise (· ≤ ·) :=
    (List.pairwise_reverse.mpr hts_ord).map (L - ·) fun _ _ hab => by linarith
  have hlen : polyChainLength (ts.map D.reflect.curve) =
      polyChainLength ((ts.reverse.map (L - ·)).map D.curve) := by
    have hmap1 : ts.map D.reflect.curve = (ts.map fun t => D.curve (L - t)).map D.reflectIso := by
      simp [List.map_map]
    have hmap2 : (ts.reverse.map (L - ·)).map D.curve = (ts.map fun t => D.curve (L - t)).reverse :=
      by rw [List.map_map, List.map_reverse]; rfl
    rw [hmap1, polyChainLength_map_isometry, hmap2, polyChainLength_reverse]
  exact ⟨hmem', hord', hlen, hlen ▸ ofReal_polyChainLength_le_eVariationOn hmem' hord'⟩

theorem ofReal_polyChainLength_reflect_pointAt_le {L : ℝ} (D : NormalizedRoleData L)
    {ks : List Int} (hord : ks.Pairwise (fun i j => D.reflect.paramAt i ≤ D.reflect.paramAt j)) :
    ENNReal.ofReal (polyChainLength (ks.map D.reflect.pointAt)) ≤
      eVariationOn D.curve (Set.Icc 0 L) := by
  rw [D.reflect.map_pointAt_eq]
  exact (D.reflect_chain_properties
    (fun t ht => by rcases List.mem_map.mp ht with ⟨k, _, rfl⟩; exact D.reflect.paramAt_mem_Icc k)
    (List.Pairwise.map D.reflect.paramAt (fun _ _ h => h) hord)).2.2.2

end NormalizedRoleData

/-! ### 3. Support-reduced normalized obstructions (`lem:reduced-obstruction`) -/

/-- A normalized support-reduced weak obstruction on `[0, L]` (`lem:closed-order-selection`,
`lem:reduced-obstruction`): stabilized `NormalizedRoleData L` equipped with an arclength-minimizing
witness certificate in `RoleObstructionClass L hull roleSpec`. -/
structure NormalizedSupportObstruction (L : ℝ) extends NormalizedRoleData L where
  /-- Stabilized `SupportRoleAssignment` witnessing order & support touches. -/
  roleSpec : SupportRoleAssignment L
  /-- Realizing witness parameter vector of length `roleSpec.numWitnesses`. -/
  witnessVec : Fin roleSpec.numWitnesses → ℝ
  mem_roleClass : (curve, witnessVec) ∈ RoleObstructionClass L hull roleSpec
  is_length_minimizer : ∀ p ∈ RoleObstructionClass L hull roleSpec,
    eVariationOn curve (Set.Icc 0 L) ≤ eVariationOn p.1 (Set.Icc 0 L)

/-- A normalized support-reduced weak obstruction of unit length `L = 1`. -/
abbrev NormalizedUnitObstruction : Type := NormalizedSupportObstruction 1

namespace NormalizedSupportObstruction

theorem eVariationOn_le {L : ℝ} (N : NormalizedSupportObstruction L) :
    eVariationOn N.curve (Set.Icc 0 L) ≤ ENNReal.ofReal L :=
  RoleObstructionClass.eVariationOn_le (p := (N.curve, N.witnessVec)) N.mem_roleClass

theorem polyChainLength_pointAt_le {L : ℝ} (N : NormalizedSupportObstruction L) {ks : List Int}
    (hord : ks.Pairwise (fun i j => N.paramAt i ≤ N.paramAt j)) :
    polyChainLength (ks.map N.pointAt) ≤ L :=
  (ENNReal.ofReal_le_ofReal_iff N.L_pos.le).mp
    ((N.ofReal_polyChainLength_pointAt_le hord).trans N.eVariationOn_le)

theorem polyChainLength_reflect_pointAt_le {L : ℝ} (N : NormalizedSupportObstruction L)
    {ks : List Int} (hord : ks.Pairwise (fun i j => N.reflect.paramAt i ≤ N.reflect.paramAt j)) :
    polyChainLength (ks.map N.reflect.pointAt) ≤ L :=
  (ENNReal.ofReal_le_ofReal_iff N.L_pos.le).mp
    ((N.ofReal_polyChainLength_reflect_pointAt_le hord).trans N.eVariationOn_le)

private def slotNeg3 : Fin 17 := ⟨0, by omega⟩
private def slot0 : Fin 17 := ⟨1, by omega⟩
private def slot3 : Fin 17 := ⟨2, by omega⟩
private def slotPos : PosSpecialAngle → Fin 17
  | .deg15 => ⟨3, by omega⟩ | .deg30 => ⟨4, by omega⟩ | .deg60 => ⟨5, by omega⟩
  | .deg90 => ⟨6, by omega⟩ | .deg105 => ⟨7, by omega⟩ | .deg120 => ⟨8, by omega⟩
  | .deg150 => ⟨9, by omega⟩
private def slotNeg : NegSpecialAngle → Fin 17
  | .degNeg150 => ⟨10, by omega⟩ | .degNeg120 => ⟨11, by omega⟩ | .degNeg105 => ⟨12, by omega⟩
  | .degNeg90 => ⟨13, by omega⟩ | .degNeg60 => ⟨14, by omega⟩ | .degNeg30 => ⟨15, by omega⟩
  | .degNeg15 => ⟨16, by omega⟩

private def packWitness17 (t_neg3 t_0 t_3 : ℝ) (w_pos : PosSpecialAngle → ℝ)
    (w_neg : NegSpecialAngle → ℝ) (j : Fin 17) : ℝ :=
  match j.1 with
  | 0 => t_neg3 | 1 => t_0 | 2 => t_3
  | 3 => w_pos .deg15 | 4 => w_pos .deg30 | 5 => w_pos .deg60 | 6 => w_pos .deg90
  | 7 => w_pos .deg105 | 8 => w_pos .deg120 | 9 => w_pos .deg150
  | 10 => w_neg .degNeg150 | 11 => w_neg .degNeg120 | 12 => w_neg .degNeg105
  | 13 => w_neg .degNeg90 | 14 => w_neg .degNeg60 | 15 => w_neg .degNeg30
  | _ => w_neg .degNeg15

private lemma packWitness17_mem_Icc {L t_neg3 t_0 t_3 : ℝ}
    (ht_neg3 : t_neg3 ∈ Set.Icc 0 L) (ht_0 : t_0 ∈ Set.Icc 0 L) (ht_3 : t_3 ∈ Set.Icc 0 L)
    {w_pos : PosSpecialAngle → ℝ} (hpos : ∀ a, w_pos a ∈ Set.Icc 0 L)
    {w_neg : NegSpecialAngle → ℝ} (hneg : ∀ b, w_neg b ∈ Set.Icc 0 L) (j : Fin 17) :
    packWitness17 t_neg3 t_0 t_3 w_pos w_neg j ∈ Set.Icc 0 L := by
  fin_cases j <;> first | exact ht_neg3 | exact ht_0 | exact ht_3 | exact hpos _ | exact hneg _

private lemma image_Icc_eq_of_len_le {L : ℝ} (α : SimplePolygonalArc) (hlen : α.len ≤ L)
    (f : Plane ≃ᵢ Plane) :
    (fun s => f (α.toFun s)) '' Set.Icc 0 L = (fun s => f (α.toFun s)) '' Set.Icc 0 α.len := by
  apply Subset.antisymm
  · rintro _ ⟨t, _, rfl⟩; obtain ⟨s, hs, hs_eq⟩ := α.arcImage_def ▸ α.toFun_mem_arcImage t
    exact ⟨s, hs, congrArg f hs_eq⟩
  · exact image_mono (Icc_subset_Icc_right hlen)

private noncomputable def ofLambdaPolygonalArcAux {L : ℝ} (hL : 0 < L)
    (α : SimplePolygonalArc) (hlen : α.len ≤ L) (f : Plane ≃ᵢ Plane) {t_neg3 t_0 t_3 : ℝ}
    (hΛ : InNormalizedLambdaPosition (f ∘ α.toFun) α.len t_neg3 t_0 t_3) :
    NormalizedSupportObstruction L := by
  classical
  let γ : ℝ → Plane := fun s => f (α.toFun s)
  have himg_eq : γ '' Set.Icc 0 L = γ '' Set.Icc 0 α.len := image_Icc_eq_of_len_le α hlen f
  let S := γ '' Set.Icc 0 α.len
  have hS_comp : IsCompact S := isCompact_Icc.image (f.continuous.comp α.continuous_toFun)
  have hS_ne : S.Nonempty := ⟨γ 0, 0, ⟨le_rfl, α.len_pos.le⟩, rfl⟩
  let K : Set Plane := convexHull ℝ (γ '' Set.Icc 0 L)
  have hK_eq_S : K = convexHull ℝ S := congrArg (convexHull ℝ) himg_eq
  have hK_comp : IsCompact K := hK_eq_S ▸ hS_comp.convexHull
  have hex_pos : ∀ a : PosSpecialAngle, ∃ w ∈ Set.Icc 0 α.len, TouchesSupport S a.rad (γ w) :=
    fun a => let ⟨_, ⟨w, hw, rfl⟩, hX⟩ := exists_touchesSupport_of_isCompact hS_comp hS_ne a.rad
      ⟨w, hw, ⟨w, hw, rfl⟩, hX⟩
  choose w_pos hw_pos_len hc_pos using hex_pos
  have hex_neg : ∀ b : NegSpecialAngle, ∃ w ∈ Set.Icc 0 α.len, TouchesSupport S b.rad (γ w) :=
    fun b => let ⟨_, ⟨w, hw, rfl⟩, hX⟩ := exists_touchesSupport_of_isCompact hS_comp hS_ne b.rad
      ⟨w, hw, ⟨w, hw, rfl⟩, hX⟩
  choose w_neg hw_neg_len hc_neg using hex_neg
  let posOuter (a : PosSpecialAngle) : Bool :=
    PosSpecialAngle.all.any fun b => decide (a.degVal ≤ b.degVal ∧ t_3 < w_pos b)
  let negOuter (a : NegSpecialAngle) : Bool :=
    NegSpecialAngle.all.any fun b => decide (b.degVal ≤ a.degVal ∧ w_neg b < t_neg3)
  have hw_pos_ge_t0 : ∀ a, t_0 ≤ w_pos a := fun a =>
    pos_angle_param_ge_t0 hΛ a.rad_pos a.rad_lt_pi (hw_pos_len a) (hc_pos a)
  have hw_neg_le_t0 : ∀ b, w_neg b ≤ t_0 := fun b =>
    neg_angle_param_le_t0 hΛ b.neg_pi_lt_rad b.rad_neg (hw_neg_len b) (hc_neg b)
  have hpos_false : ∀ a, posOuter a = false → w_pos a ≤ t_3 := fun a hf => by
    by_contra! hgt; exact Bool.false_ne_true (hf.symm.trans
      (List.any_eq_true.mpr ⟨a, PosSpecialAngle.mem_all a, decide_eq_true ⟨le_rfl, hgt⟩⟩))
  have hpos_true : ∀ a, posOuter a = true → t_3 ≤ w_pos a := fun a ht => by
    obtain ⟨b, _, hb⟩ := List.any_eq_true.mp ht; obtain ⟨hab, hgt⟩ := of_decide_eq_true hb
    rcases eq_or_lt_of_le hab with heq | hlt
    · rw [PosSpecialAngle.degVal_injective heq]; exact hgt.le
    · exact pos_angles_outer_propagation hΛ a.rad_pos (PosSpecialAngle.rad_lt_rad hlt)
        b.rad_lt_pi (hw_pos_len a) (hw_pos_len b) (hc_pos a) (hc_pos b) hgt
  have hpos_anti : ∀ {a b : PosSpecialAngle},
      a.degVal ≤ b.degVal → posOuter b = true → posOuter a = true := fun hab hb => by
    obtain ⟨c, hm, hc⟩ := List.any_eq_true.mp hb; obtain ⟨hbc, hgt⟩ := of_decide_eq_true hc
    exact List.any_eq_true.mpr ⟨c, hm, decide_eq_true ⟨hab.trans hbc, hgt⟩⟩
  have hpos_inner : ∀ {a b : PosSpecialAngle},
      a.degVal < b.degVal → posOuter a = false → posOuter b = false → w_pos b ≤ w_pos a :=
    fun {a b} hab ha hb => pos_angles_inner_order hΛ a.rad_pos (PosSpecialAngle.rad_lt_rad hab)
      b.rad_lt_pi (hw_pos_len a) (hw_pos_len b) (hc_pos a) (hc_pos b)
      (hpos_false a ha) (hpos_false b hb)
  have hneg_false : ∀ a, negOuter a = false → t_neg3 ≤ w_neg a := fun a hf => by
    by_contra! hlt; exact Bool.false_ne_true (hf.symm.trans
      (List.any_eq_true.mpr ⟨a, NegSpecialAngle.mem_all a, decide_eq_true ⟨le_rfl, hlt⟩⟩))
  have hneg_true : ∀ a, negOuter a = true → w_neg a ≤ t_neg3 := fun a ht => by
    obtain ⟨b, _, hb⟩ := List.any_eq_true.mp ht; obtain ⟨hba, hlt⟩ := of_decide_eq_true hb
    rcases eq_or_lt_of_le hba with heq | hlt_deg
    · rw [← NegSpecialAngle.degVal_injective heq]; exact hlt.le
    · exact neg_angles_outer_propagation hΛ b.neg_pi_lt_rad (NegSpecialAngle.rad_lt_rad hlt_deg)
        a.rad_neg (hw_neg_len a) (hw_neg_len b) (hc_neg a) (hc_neg b) hlt
  have hneg_mono : ∀ {a b : NegSpecialAngle},
      a.degVal ≤ b.degVal → negOuter a = true → negOuter b = true := fun hab ha => by
    obtain ⟨c, hm, hc⟩ := List.any_eq_true.mp ha; obtain ⟨hca, hlt⟩ := of_decide_eq_true hc
    exact List.any_eq_true.mpr ⟨c, hm, decide_eq_true ⟨hca.trans hab, hlt⟩⟩
  have hneg_inner : ∀ {a b : NegSpecialAngle},
      a.degVal < b.degVal → negOuter a = false → negOuter b = false → w_neg b ≤ w_neg a :=
    fun {a b} hab ha hb => neg_angles_inner_order hΛ a.neg_pi_lt_rad
      (NegSpecialAngle.rad_lt_rad hab) b.rad_neg (hw_neg_len b) (hw_neg_len a) (hc_neg b)
      (hc_neg a) (hneg_false b hb) (hneg_false a ha)
  let t_init : Fin 17 → ℝ := packWitness17 t_neg3 t_0 t_3 w_pos w_neg
  have hsn3 : t_init slotNeg3 = t_neg3 := rfl
  have hs0 : t_init slot0 = t_0 := rfl; have hs3 : t_init slot3 = t_3 := rfl
  have hslot_pos : ∀ a, t_init (slotPos a) = w_pos a := fun a => by cases a <;> rfl
  have hslot_neg : ∀ b, t_init (slotNeg b) = w_neg b := fun b => by cases b <;> rfl
  have ht_init_mem : ∀ j, t_init j ∈ Set.Icc 0 L := packWitness17_mem_Icc
    ⟨hΛ.t_neg3_nonneg, ((hΛ.t_neg3_lt_t0.trans hΛ.t0_lt_t3).le.trans hΛ.t3_le_ell).trans hlen⟩
    ⟨hΛ.t_neg3_nonneg.trans hΛ.t_neg3_lt_t0.le, (hΛ.t0_lt_t3.le.trans hΛ.t3_le_ell).trans hlen⟩
    ⟨hΛ.t_neg3_nonneg.trans (hΛ.t_neg3_lt_t0.trans hΛ.t0_lt_t3).le, hΛ.t3_le_ell.trans hlen⟩
    (fun a => ⟨(hw_pos_len a).1, (hw_pos_len a).2.trans hlen⟩)
    (fun b => ⟨(hw_neg_len b).1, (hw_neg_len b).2.trans hlen⟩)
  let R : SupportRoleAssignment L :=
    { numWitnesses := 17, intervals := fun _ => Set.Icc 0 L
      intervals_subset := fun _ => Subset.rfl, intervals_isClosed := fun _ => isClosed_Icc
      supportRoles := [(slotNeg3, 0), (slot3, 0), (slot0, Real.pi)] ++
        PosSpecialAngle.all.map (fun a => (slotPos a, a.rad)) ++
        NegSpecialAngle.all.map (fun b => (slotNeg b, b.rad))
      affineBounds := [(slotNeg3, !₂[1, 0], 0), (slotNeg3, !₂[-1, 0], 0), (slotNeg3, !₂[0, 1], 0),
        (slotNeg3, !₂[0, -1], 0), (slot3, !₂[0, 1], 0), (slot3, !₂[0, -1], 0), (slot3, !₂[1, 0], 0)]
      orderPairs := (List.finRange 17).flatMap fun i =>
        ((List.finRange 17).filter fun j => decide (t_init i ≤ t_init j)).map fun j => (i, j) }
  have htouch_K : ∀ {w θ : ℝ}, w ∈ Set.Icc 0 α.len →
      TouchesSupport S θ (γ w) → TouchesSupport K θ (γ w) := fun hw hc =>
    hK_eq_S ▸ (touchesSupport_convexHull hS_comp hS_ne ⟨_, hw, rfl⟩).mpr hc
  have hreal_init : RealizesRoleAssignment L R γ t_init := by
    rw [realizesRoleAssignment_iff]
    refine ⟨ht_init_mem, fun r hr => ?_, fun b hb => ?_, fun p hp => ?_⟩
    · simp only [R, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
      rcases hr with ((rfl | rfl | rfl) | ⟨a, _, rfl⟩) | ⟨b, _, rfl⟩
      · exact htouch_K ⟨hΛ.t_neg3_nonneg,
          (hΛ.t_neg3_lt_t0.trans hΛ.t0_lt_t3).le.trans hΛ.t3_le_ell⟩ hΛ.touchesSupport_zero_t_neg3
      · exact htouch_K ⟨hΛ.t_neg3_nonneg.trans (hΛ.t_neg3_lt_t0.trans hΛ.t0_lt_t3).le,
          hΛ.t3_le_ell⟩ hΛ.touchesSupport_zero_t3
      · exact htouch_K ⟨hΛ.t_neg3_nonneg.trans hΛ.t_neg3_lt_t0.le,
          hΛ.t0_lt_t3.le.trans hΛ.t3_le_ell⟩ hΛ.touchesSupport_pi_t0
      · simpa [hslot_pos] using htouch_K (hw_pos_len a) (hc_pos a)
      · simpa [hslot_neg] using htouch_K (hw_neg_len b) (hc_neg b)
    · have hx0 : (γ t_neg3) 0 = 0 := congrArg (· 0) hΛ.eval_t_neg3
      have hy0 : (γ t_neg3) 1 = 0 := congrArg (· 1) hΛ.eval_t_neg3
      have ht3_y : (γ t_3) 1 = 0 := hΛ.eval_t3_y; have ht3_x : 0 ≤ (γ t_3) 0 := hΛ.eval_t3_x_pos.le
      rcases by simpa [R] using hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hsn3, hs3, PiLp.inner_apply, Fin.sum_univ_two, hx0, hy0, ht3_y, ht3_x]
    · simp only [R, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
      rcases hp with ⟨_, _, _, ⟨_, hij⟩, rfl⟩; exact hij
  have hmem_init : (γ, t_init) ∈ RoleObstructionClass L K R :=
    (mem_roleObstructionClass_iff L K R (γ, t_init)).mpr
      ⟨⟨fun _ => α, fun _ => f, fun _ => t_init, fun _ => hlen, fun _ => hreal_init,
        Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
          Eventually.of_forall fun _ s _ => by dsimp only [γ]; rw [dist_self]; exact hε,
        fun _ => tendsto_const_nhds⟩, rfl, hreal_init⟩
  let hsel := (closed_weak_order_selection_of_length hL hK_comp R ⟨(γ, t_init), hmem_init⟩).2
  let p_min := Classical.choose hsel
  rcases Classical.choose_spec hsel with ⟨hp_mem, hp_min, _, hp_hull, hp_real⟩
  let η := p_min.1; let t_s := p_min.2
  obtain ⟨hp_int, hp_sup, hp_aff, hp_ord⟩ := (realizesRoleAssignment_iff L R η t_s).mp hp_real
  have hmono : ∀ i j : Fin 17, t_init i ≤ t_init j → t_s i ≤ t_s j := fun i j hij =>
    hp_ord (i, j) (by simp only [R, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq]; exact ⟨i, List.mem_finRange i, j, ⟨List.mem_finRange j, hij⟩, rfl⟩)
  have hrole_K : ∀ r ∈ R.supportRoles, TouchesSupport K r.2 (η (t_s r.1)) := fun r hr =>
    hp_hull ▸ hp_sup r hr
  have haff_eval : ∀ (j : Fin 17) (ux uy : ℝ), (j, !₂[ux, uy], 0) ∈ R.affineBounds →
      0 ≤ ux * (η (t_s j)) 0 + uy * (η (t_s j)) 1 := fun j ux uy hm => by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using hp_aff (j, !₂[ux, uy], 0) hm
  have hneg3_x0 : (η (t_s slotNeg3)) 0 = 0 := by
    linarith [haff_eval slotNeg3 1 0 (by simp [R]), haff_eval slotNeg3 (-1) 0 (by simp [R])]
  have hneg3_y0 : (η (t_s slotNeg3)) 1 = 0 := by
    linarith [haff_eval slotNeg3 0 1 (by simp [R]), haff_eval slotNeg3 0 (-1) (by simp [R])]
  exact
    { L_pos := hL, curve := η, continuousOn_curve := RoleObstructionClass.continuousOn hp_mem
      hull := K, hull_eq := hp_hull.symm, isCompact_hull := hK_comp
      t_neg3 := t_s slotNeg3, t_0 := t_s slot0, t_3 := t_s slot3
      t_bounds := ⟨(hp_int slotNeg3).1, hmono slotNeg3 slot0 hΛ.t_neg3_lt_t0.le,
        hmono slot0 slot3 hΛ.t0_lt_t3.le, (hp_int slot3).2⟩
      eval_t_neg3 := (plane_ext_iff _ _).mpr ⟨hneg3_x0, hneg3_y0⟩
      eval_t3_y := by
        linarith [haff_eval slot3 0 1 (by simp [R]), haff_eval slot3 0 (-1) (by simp [R])]
      eval_t3_x_nonneg := by linarith [haff_eval slot3 1 0 (by simp [R])]
      touches_zero_neg3 := hrole_K (slotNeg3, 0) (by simp [R])
      touches_zero_3 := hrole_K (slot3, 0) (by simp [R])
      touches_pi_0 := hrole_K (slot0, Real.pi) (by simp [R])
      posParam := fun a => t_s (slotPos a), posOuter := posOuter
      negParam := fun b => t_s (slotNeg b), negOuter := negOuter
      posParam_mem := fun a => hp_int (slotPos a)
      pos_touches := fun a => hrole_K (slotPos a, a.rad) (by
        simp only [R, List.mem_append]; left; right
        exact List.mem_map.mpr ⟨a, PosSpecialAngle.mem_all a, rfl⟩)
      negParam_mem := fun b => hp_int (slotNeg b)
      neg_touches := fun b => hrole_K (slotNeg b, b.rad) (by
        simp only [R, List.mem_append]; right
        exact List.mem_map.mpr ⟨b, NegSpecialAngle.mem_all b, rfl⟩)
      posOuter_false_bounds := fun a ha =>
        ⟨hmono slot0 (slotPos a) (by simpa [hs0, hslot_pos] using hw_pos_ge_t0 a),
         hmono (slotPos a) slot3 (by simpa [hs3, hslot_pos] using hpos_false a ha)⟩
      posOuter_true_bounds := fun a ha =>
        ⟨hmono slot3 (slotPos a) (by simpa [hs3, hslot_pos] using hpos_true a ha),
         (hp_int (slotPos a)).2⟩
      posOuter_antitone := hpos_anti
      posInner_antitone := fun hab ha hb =>
        hmono (slotPos _) (slotPos _) (by simpa [hslot_pos] using hpos_inner hab ha hb)
      negOuter_false_bounds := fun a ha =>
        ⟨hmono slotNeg3 (slotNeg a) (by simpa [hsn3, hslot_neg] using hneg_false a ha),
         hmono (slotNeg a) slot0 (by simpa [hs0, hslot_neg] using hw_neg_le_t0 a)⟩
      negOuter_true_bounds := fun a ha =>
        ⟨(hp_int (slotNeg a)).1,
         hmono (slotNeg a) slotNeg3 (by simpa [hsn3, hslot_neg] using hneg_true a ha)⟩
      negOuter_monotone := hneg_mono
      negInner_antitone := fun hab ha hb =>
        hmono (slotNeg _) (slotNeg _) (by simpa [hslot_neg] using hneg_inner hab ha hb)
      roleSpec := R, witnessVec := t_s, mem_roleClass := hp_mem, is_length_minimizer := hp_min }

/-- Extracts an arclength-minimizing `NormalizedSupportObstruction L` sharing the exact convex hull
`convexHull ℝ ((f ∘ α.toFun) '' Set.Icc 0 α.len)` of a `SimplePolygonalArc` (`α.len ≤ L`) in
`InNormalizedLambdaPosition`. -/
noncomputable def ofLambdaPolygonalArc {L : ℝ} (hL : 0 < L) (α : SimplePolygonalArc)
    (hlen : α.len ≤ L) (f : Plane ≃ᵢ Plane) {t_neg3 t_0 t_3 : ℝ}
    (hΛ : InNormalizedLambdaPosition (f ∘ α.toFun) α.len t_neg3 t_0 t_3) :
    NormalizedSupportObstruction L :=
  ofLambdaPolygonalArcAux hL α hlen f hΛ

theorem ofLambdaPolygonalArc_hull {L : ℝ} (hL : 0 < L) (α : SimplePolygonalArc)
    (hlen : α.len ≤ L) (f : Plane ≃ᵢ Plane) {t_neg3 t_0 t_3 : ℝ}
    (hΛ : InNormalizedLambdaPosition (f ∘ α.toFun) α.len t_neg3 t_0 t_3) :
    (ofLambdaPolygonalArc hL α hlen f hΛ).hull = convexHull ℝ (f '' α.arcImage) := by
  have heq : (ofLambdaPolygonalArc hL α hlen f hΛ).hull =
      convexHull ℝ ((fun s => f (α.toFun s)) '' Set.Icc 0 L) := rfl
  rw [heq, image_Icc_eq_of_len_le α hlen f, α.arcImage_def, ← image_comp]; rfl

end NormalizedSupportObstruction

/-- **Reduction to Weak Support-Reduced Obstructions (`lem:reduced-obstruction`, general length)**:
For `0 < L ≤ sideC`, if `wetzelTriangle` fails to cover some simple rectifiable arc of length at
most `L`, then `wetzelTriangle` fails to cover the hull of a normalized support-reduced weak
obstruction `N : NormalizedSupportObstruction L` of total variation at most `L`. -/
theorem reduction_to_support_reduced_of_length {L : ℝ} (hL : 0 < L) (hLc : L ≤ sideC)
    (hfail : ∃ Γ : Set Plane, IsSimpleArcOfLengthAtMost L Γ ∧ ¬ IsCoveredBy wetzelTriangle Γ) :
    ∃ N : NormalizedSupportObstruction L,
      eVariationOn N.curve (Set.Icc 0 L) ≤ ENNReal.ofReal L ∧
        ¬ IsCoveredBy wetzelTriangle N.hull := by
  have hnot_poly : ¬ ∀ α : SimplePolygonalArc, α.len ≤ L → IsCoveredBy wetzelTriangle α.arcImage :=
    fun hall => let ⟨Γ, hΓ, huncov⟩ := hfail
      huncov (wetzel_wichiramala_polygonal_reduction isCompact_wetzelTriangle hL hall Γ hΓ)
  push Not at hnot_poly; rcases hnot_poly with ⟨α, hlen, huncov⟩
  obtain ⟨f, t_neg3, t_0, t_3, hΛ⟩ :=
    exists_parallel_lambda_contacts_of_not_coveredBy α (hlen.trans hLc) huncov
  let N := NormalizedSupportObstruction.ofLambdaPolygonalArc hL α hlen f hΛ
  refine ⟨N, N.eVariationOn_le, ?_⟩
  rw [NormalizedSupportObstruction.ofLambdaPolygonalArc_hull,
    isCoveredBy_convexHull_iff convex_wetzelTriangle]
  rintro ⟨g, hg⟩; refine huncov ⟨g.trans f.symm, fun x hx => ?_⟩
  obtain ⟨c, hc, hgc⟩ := hg ⟨x, hx, rfl⟩; exact ⟨c, hc, by simpa using congrArg f.symm hgc⟩

/-- **Reduction to Weak Support-Reduced Obstructions (`lem:reduced-obstruction`, unit length)**:
If `wetzelTriangle` fails to cover some planar unit arc, then `wetzelTriangle` fails to cover the
hull of a normalized support-reduced weak obstruction `N : NormalizedUnitObstruction` with
`eVariationOn N.curve (Set.Icc 0 1) ≤ 1`. -/
theorem reduction_to_support_reduced
    (hfail : ∃ Γ : Set Plane, IsUnitArc Γ ∧ ¬ IsCoveredBy wetzelTriangle Γ) :
    ∃ N : NormalizedUnitObstruction,
      eVariationOn N.curve (Set.Icc 0 1) ≤ 1 ∧ ¬ IsCoveredBy wetzelTriangle N.hull := by
  rcases hfail with ⟨Γ, hΓ, huncov⟩
  obtain ⟨N, hvar, hN⟩ := reduction_to_support_reduced_of_length one_pos sideC_gt_one.le
    ⟨Γ, (isUnitArc_iff Γ).mp hΓ, huncov⟩
  exact ⟨N, by simpa only [ENNReal.ofReal_one] using hvar, hN⟩

/-! ### 4. Support-contact skeleton, special-contact order, and branch order reductions -/

private lemma chain2_pw {α : Type*} (f : α → ℝ) {a b : α} (h1 : f a ≤ f b) :
    [a, b].Pairwise (fun i j => f i ≤ f j) :=
  List.pairwise_cons.mpr ⟨by simp [h1], List.pairwise_singleton _ b⟩

private lemma chain3_pw {α : Type*} (f : α → ℝ) {a b c : α} (h1 : f a ≤ f b) (h2 : f b ≤ f c) :
    [a, b, c].Pairwise (fun i j => f i ≤ f j) :=
  List.pairwise_cons.mpr ⟨by simp [h1, h1.trans h2], chain2_pw f h2⟩

private lemma chain4_pw {α : Type*} (f : α → ℝ) {a b c d : α}
    (h1 : f a ≤ f b) (h2 : f b ≤ f c) (h3 : f c ≤ f d) :
    [a, b, c, d].Pairwise (fun i j => f i ≤ f j) :=
  List.pairwise_cons.mpr ⟨by simp [h1, h1.trans h2, (h1.trans h2).trans h3], chain3_pw f h2 h3⟩

private lemma chain_glue {α : Type*} (f : α → ℝ) {l₁ l₂ : List α} {m : α}
    (h1 : (l₁ ++ [m]).Pairwise (fun i j => f i ≤ f j))
    (h2 : (m :: l₂).Pairwise (fun i j => f i ≤ f j)) :
    (l₁ ++ m :: l₂).Pairwise (fun i j => f i ≤ f j) := by
  obtain ⟨hp1, _, ham⟩ := List.pairwise_append.mp h1; obtain ⟨hmb, _⟩ := List.pairwise_cons.mp h2
  refine List.pairwise_append.mpr ⟨hp1, h2, fun a ha b hb => ?_⟩
  have hram : f a ≤ f m := ham a ha m (by simp)
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact hram
  · exact hram.trans (hmb b hb')

private lemma mem_of_getListAt? {α : Type*} {xs : List α} {k : Nat} {b : α}
    (h : getListAt? xs k = some b) : b ∈ xs := by
  induction xs generalizing k with
  | nil => cases h
  | cons _ _ ih =>
      cases k with | zero => cases h; exact .head _ | succ j => exact .tail _ (ih h)

private noncomputable def sortBy {α : Type*} (f : α → ℝ) (xs : List α) : List α := by
  classical exact xs.insertionSort (fun a b => f a ≤ f b)
private lemma sortBy_perm {α : Type*} (f : α → ℝ) (xs : List α) : (sortBy f xs).Perm xs := by
  classical exact List.perm_insertionSort _ xs
private lemma sortBy_pw {α : Type*} (f : α → ℝ) (xs : List α) :
    (sortBy f xs).Pairwise (fun a b => f a ≤ f b) := by
  classical exact List.pairwise_insertionSort _ xs

/-- **Finite Support-Contact Order Input (`prop:support-input`)**:
1. On both the positive side (`150°, 120°`) and negative side (`-150°, -120°`), the role pair
   `(outer_150, outer_120)` is `(false, false)`, `(false, true)`, or `(true, true)`; the mixed pair
   `(true, false)` cannot occur.
2. When a side's roles are inner (`false`), its witnesses occur in weak parameter order; when all
   four `±150°, ±120°` roles are inner, `[-6, -4, -2, 0, 2, 4, 6]` is parameter-ordered. -/
theorem finite_support_contact_input {L : ℝ} (D : NormalizedRoleData L) :
    (((D.posOuter .deg150 = false ∧ D.posOuter .deg120 = false) ∨
        (D.posOuter .deg150 = false ∧ D.posOuter .deg120 = true) ∨
        (D.posOuter .deg150 = true ∧ D.posOuter .deg120 = true)) ∧
      ¬ (D.posOuter .deg150 = true ∧ D.posOuter .deg120 = false)) ∧
    (((D.negOuter .degNeg150 = false ∧ D.negOuter .degNeg120 = false) ∨
        (D.negOuter .degNeg150 = false ∧ D.negOuter .degNeg120 = true) ∨
        (D.negOuter .degNeg150 = true ∧ D.negOuter .degNeg120 = true)) ∧
      ¬ (D.negOuter .degNeg150 = true ∧ D.negOuter .degNeg120 = false)) ∧
    (D.posOuter .deg150 = false → D.posOuter .deg120 = false →
      D.t_0 ≤ D.posParam .deg150 ∧ D.posParam .deg150 ≤ D.posParam .deg120 ∧
        D.posParam .deg120 ≤ D.t_3) ∧
    (D.negOuter .degNeg150 = false → D.negOuter .degNeg120 = false →
      D.t_neg3 ≤ D.negParam .degNeg120 ∧ D.negParam .degNeg120 ≤ D.negParam .degNeg150 ∧
        D.negParam .degNeg150 ≤ D.t_0) ∧
    (D.negOuter .degNeg150 = false → D.negOuter .degNeg120 = false →
      D.posOuter .deg150 = false → D.posOuter .deg120 = false →
      D.t_neg3 ≤ D.negParam .degNeg120 ∧ D.negParam .degNeg120 ≤ D.negParam .degNeg150 ∧
        D.negParam .degNeg150 ≤ D.t_0 ∧ D.t_0 ≤ D.posParam .deg150 ∧
        D.posParam .deg150 ≤ D.posParam .deg120 ∧ D.posParam .deg120 ≤ D.t_3 ∧
        ([-6, -4, -2, 0, 2, 4, 6] : List Int).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j)) := by
  have hpos_no : ¬ (D.posOuter .deg150 = true ∧ D.posOuter .deg120 = false) := fun ⟨h1, h2⟩ =>
    Bool.false_ne_true (h2.symm.trans (D.posOuter_antitone (by decide) h1))
  have hneg_no : ¬ (D.negOuter .degNeg150 = true ∧ D.negOuter .degNeg120 = false) := fun ⟨h1, h2⟩ =>
    Bool.false_ne_true (h2.symm.trans (D.negOuter_monotone (by decide) h1))
  have hpos_in : D.posOuter .deg150 = false → D.posOuter .deg120 = false →
      D.t_0 ≤ D.posParam .deg150 ∧ D.posParam .deg150 ≤ D.posParam .deg120 ∧
        D.posParam .deg120 ≤ D.t_3 := fun h1 h2 =>
    ⟨(D.posOuter_false_bounds .deg150 h1).1, D.posInner_antitone (by decide) h2 h1,
     (D.posOuter_false_bounds .deg120 h2).2⟩
  have hneg_in : D.negOuter .degNeg150 = false → D.negOuter .degNeg120 = false →
      D.t_neg3 ≤ D.negParam .degNeg120 ∧ D.negParam .degNeg120 ≤ D.negParam .degNeg150 ∧
        D.negParam .degNeg150 ≤ D.t_0 := fun h1 h2 =>
    ⟨(D.negOuter_false_bounds .degNeg120 h2).1, D.negInner_antitone (by decide) h1 h2,
     (D.negOuter_false_bounds .degNeg150 h1).2⟩
  refine ⟨⟨?_, hpos_no⟩, ⟨?_, hneg_no⟩, hpos_in, hneg_in, fun hn150 hn120 hp150 hp120 => ?_⟩
  · cases h1 : D.posOuter .deg150 <;> cases h2 : D.posOuter .deg120 <;> first
      | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩) | exact False.elim (hpos_no ⟨h1, h2⟩)
  · cases h1 : D.negOuter .degNeg150 <;> cases h2 : D.negOuter .degNeg120 <;> first
      | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩) | exact False.elim (hneg_no ⟨h1, h2⟩)
  · obtain ⟨h1, h2, h3⟩ := hneg_in hn150 hn120; obtain ⟨h4, h5, h6⟩ := hpos_in hp150 hp120
    exact ⟨h1, h2, h3, h4, h5, h6, chain_glue D.paramAt (l₁ := [-6, -4, -2]) (m := 0)
      (l₂ := [2, 4, 6]) (chain4_pw D.paramAt h1 h2 h3) (chain4_pw D.paramAt h4 h5 h6)⟩

/-- Active `2`-scaled middle support-skeleton indices among `[-6, -4, -2, 0, 2, 4, 6]`
(`P_{-3}, P_{-2}, P_{-1}, P_0, P_1, P_2, P_3`) present as inner contacts on `D`. -/
@[expose] def NormalizedRoleData.middleSkeletonIndices {L : ℝ} (D : NormalizedRoleData L) :
    List Int :=
  ([-6] : List Int) ++ (if D.negOuter .degNeg120 then [] else [-4]) ++
    (if D.negOuter .degNeg150 then [] else [-2]) ++ ([0] : List Int) ++
    (if D.posOuter .deg150 then [] else [2]) ++ (if D.posOuter .deg120 then [] else [4]) ++ [6]

/-- Counterclockwise lifted normal-fan angle in `[0, 2π)` for the upper-boundary sweep indices
`[6, 4, 2, 0, -2, -4]`. -/
@[expose] noncomputable def ccwSweepAngle : Int → ℝ
  | 4 => deg 120 | 2 => deg 150 | 0 => Real.pi
  | -2 => deg (-150) + 2 * Real.pi | -4 => deg (-120) + 2 * Real.pi | _ => 0

/-- **Ordered Middle Support Skeleton (`lem:middle-skeleton`)**:
1. The active inner middle witnesses `D.middleSkeletonIndices` satisfy weak parameter order
   `P_{-3} ≼ P_{-2} ≼ P_{-1} ≼ P_0 ≼ P_1 ≼ P_2 ≼ P_3` and all lie in `[t_neg3, t_3]`.
2. Along the counterclockwise normal-fan sweep `[6, 4, 2, 0, -2, -4]`, each `D.pointAt k` touches
   `L_{ccwSweepAngle k}(D.hull)` and every ordered triple has nonnegative signed area
   `0 ≤ cross2 (D.pointAt k₂ - D.pointAt k₁) (D.pointAt k₃ - D.pointAt k₁)`. -/
theorem ordered_middle_support_skeleton {L : ℝ} (D : NormalizedRoleData L) :
    D.middleSkeletonIndices.Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) ∧
      (∀ i ∈ D.middleSkeletonIndices, D.t_neg3 ≤ D.paramAt i ∧ D.paramAt i ≤ D.t_3) ∧
      (∀ k ∈ ([6, 4, 2, 0, -2, -4] : List Int),
        TouchesSupport D.hull (ccwSweepAngle k) (D.pointAt k)) ∧
      ∀ k₁ ∈ ([6, 4, 2, 0, -2, -4] : List Int),
        ∀ k₂ ∈ ([6, 4, 2, 0, -2, -4] : List Int),
          ∀ k₃ ∈ ([6, 4, 2, 0, -2, -4] : List Int),
            ccwSweepAngle k₁ < ccwSweepAngle k₂ →
              ccwSweepAngle k₂ < ccwSweepAngle k₃ →
                0 ≤ cross2 (D.pointAt k₂ - D.pointAt k₁) (D.pointAt k₃ - D.pointAt k₁) := by
  have hfin := finite_support_contact_input D
  have hleft : ((([-6] : List Int) ++ (if D.negOuter .degNeg120 then [] else [-4]) ++
      (if D.negOuter .degNeg150 then [] else [-2])) ++ [0]).Pairwise
        (fun i j => D.paramAt i ≤ D.paramAt j) := by
    rcases hfin.2.1.1 with ⟨hn150, hn120⟩ | ⟨hn150, hn120⟩ | ⟨hn150, hn120⟩
    · obtain ⟨h1, h2, h3⟩ := hfin.2.2.2.1 hn150 hn120
      simpa [hn150, hn120] using chain4_pw D.paramAt (a := -6) (b := -4) (c := -2) (d := 0)
        (by simpa using h1) (by simpa using h2) (by simpa using h3)
    · obtain ⟨h1, h2⟩ := D.negOuter_false_bounds .degNeg150 hn150
      simpa [hn150, hn120] using chain3_pw D.paramAt (a := -6) (b := -2) (c := 0)
        (by simpa using h1) (by simpa using h2)
    · simpa [hn150, hn120] using
        chain2_pw D.paramAt (a := -6) (b := 0) (by simpa using D.t_bounds.2.1)
  have hright : ((0 : Int) :: ((if D.posOuter .deg150 then [] else [2]) ++
      (if D.posOuter .deg120 then [] else [4]) ++ ([6] : List Int))).Pairwise
        (fun i j => D.paramAt i ≤ D.paramAt j) := by
    rcases hfin.1.1 with ⟨hp150, hp120⟩ | ⟨hp150, hp120⟩ | ⟨hp150, hp120⟩
    · obtain ⟨h1, h2, h3⟩ := hfin.2.2.1 hp150 hp120
      simpa [hp150, hp120] using chain4_pw D.paramAt (a := 0) (b := 2) (c := 4) (d := 6)
        (by simpa using h1) (by simpa using h2) (by simpa using h3)
    · obtain ⟨h1, h2⟩ := D.posOuter_false_bounds .deg150 hp150
      simpa [hp150, hp120] using chain3_pw D.paramAt (a := 0) (b := 2) (c := 6)
        (by simpa using h1) (by simpa using h2)
    · simpa [hp150, hp120] using chain2_pw D.paramAt (a := 0) (b := 6) D.t_bounds.2.2.1
  have hmid_pw : D.middleSkeletonIndices.Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) := by
    simpa [NormalizedRoleData.middleSkeletonIndices, List.append_assoc] using
      chain_glue D.paramAt hleft hright
  have hmid_bds : ∀ i ∈ D.middleSkeletonIndices, D.t_neg3 ≤ D.paramAt i ∧ D.paramAt i ≤ D.t_3 := by
    intro i hi
    simp only [NormalizedRoleData.middleSkeletonIndices, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hi
    have hif {p : Bool} {a : Int} (h : i ∈ if p then ([] : List Int) else [a])
        (hb : p = false → D.t_neg3 ≤ D.paramAt a ∧ D.paramAt a ≤ D.t_3) :
        D.t_neg3 ≤ D.paramAt i ∧ D.paramAt i ≤ D.t_3 := by
      split_ifs at h with hp; · cases h
      rcases List.mem_singleton.mp h with rfl; exact hb (by simpa using hp)
    rcases hi with (((((rfl | h) | h) | rfl) | h) | h) | rfl
    · exact ⟨le_rfl, D.t_bounds.2.1.trans D.t_bounds.2.2.1⟩
    · exact hif h fun hn => let hb := D.negOuter_false_bounds .degNeg120 hn
        ⟨hb.1, hb.2.trans D.t_bounds.2.2.1⟩
    · exact hif h fun hn => let hb := D.negOuter_false_bounds .degNeg150 hn
        ⟨hb.1, hb.2.trans D.t_bounds.2.2.1⟩
    · exact ⟨D.t_bounds.2.1, D.t_bounds.2.2.1⟩
    · exact hif h fun hp => let hb := D.posOuter_false_bounds .deg150 hp
        ⟨D.t_bounds.2.1.trans hb.1, hb.2⟩
    · exact hif h fun hp => let hb := D.posOuter_false_bounds .deg120 hp
        ⟨D.t_bounds.2.1.trans hb.1, hb.2⟩
    · exact ⟨D.t_bounds.2.1.trans D.t_bounds.2.2.1, le_rfl⟩
  have htouch_ccw : ∀ k ∈ ([6, 4, 2, 0, -2, -4] : List Int),
      TouchesSupport D.hull (ccwSweepAngle k) (D.pointAt k) := by
    intro k hk; rcases by simpa using hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact D.touches_zero_3
    · simpa [ccwSweepAngle, NormalizedRoleData.pointAt] using D.pos_touches .deg120
    · simpa [ccwSweepAngle, NormalizedRoleData.pointAt] using D.pos_touches .deg150
    · exact D.touches_pi_0
    · have h := (touchesSupport_iff_forall_le D.isCompact_hull).mp (D.neg_touches .degNeg150)
      rw [NegSpecialAngle.rad_degNeg150] at h
      exact (touchesSupport_iff_forall_le D.isCompact_hull).mpr (by simpa [ccwSweepAngle,
        NormalizedRoleData.pointAt, supportProj_def, Real.sin_add_two_pi, Real.cos_add_two_pi]
        using h)
    · have h := (touchesSupport_iff_forall_le D.isCompact_hull).mp (D.neg_touches .degNeg120)
      rw [NegSpecialAngle.rad_degNeg120] at h
      exact (touchesSupport_iff_forall_le D.isCompact_hull).mpr (by simpa [ccwSweepAngle,
        NormalizedRoleData.pointAt, supportProj_def, Real.sin_add_two_pi, Real.cos_add_two_pi]
        using h)
  refine ⟨hmid_pw, hmid_bds, htouch_ccw, fun k₁ hk₁ k₂ hk₂ k₃ hk₃ h12 h23 => ?_⟩
  have hpi := Real.pi_pos
  have h0_le : 0 ≤ ccwSweepAngle k₁ := by
    rcases by simpa using hk₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ccwSweepAngle, deg_def] <;> linarith
  have hlt_2pi : ccwSweepAngle k₃ < 2 * Real.pi := by
    rcases by simpa using hk₃ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ccwSweepAngle, deg_def] <;> linarith
  exact exposed_triple_det_nonneg D.isCompact_hull h12 h23 (by linarith)
    (htouch_ccw k₁ hk₁) (htouch_ccw k₂ hk₂) (htouch_ccw k₃ hk₃)

/-- **Order of Special Contacts (`lem:order`)**:
The present middle witnesses `D.middleSkeletonIndices` occur in weak parameter order inside
`[t_neg3, t_3]`, and no outer tail witness interleaves with them (`negOuter a = true` lies in
`[0, t_neg3]`; `posOuter a = true` lies in `[t_3, L]`). -/
theorem order_of_special_contacts {L : ℝ} (D : NormalizedRoleData L) :
    D.middleSkeletonIndices.Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) ∧
      (∀ i ∈ D.middleSkeletonIndices, D.t_neg3 ≤ D.paramAt i ∧ D.paramAt i ≤ D.t_3) ∧
      (∀ a : NegSpecialAngle, D.negOuter a = true →
        D.negParam a ≤ D.t_neg3 ∧ ∀ i ∈ D.middleSkeletonIndices, D.negParam a ≤ D.paramAt i) ∧
      (∀ a : PosSpecialAngle, D.posOuter a = true →
        D.t_3 ≤ D.posParam a ∧ ∀ i ∈ D.middleSkeletonIndices, D.paramAt i ≤ D.posParam a) := by
  obtain ⟨hpw, hbds, _, _⟩ := ordered_middle_support_skeleton D
  exact ⟨hpw, hbds,
    fun a ha => ⟨(D.negOuter_true_bounds a ha).2,
      fun i hi => (D.negOuter_true_bounds a ha).2.trans (hbds i hi).1⟩,
    fun a ha => ⟨(D.posOuter_true_bounds a ha).1,
      fun i hi => (hbds i hi).2.trans (D.posOuter_true_bounds a ha).1⟩⟩

/-- **Support-Contact Alternatives (`lem:contact-alternatives`)**:
Positive and negative `(P_1 ∨ P_8)` and `(P_2 ∨ P_7)` role alternatives together with exclusion of
the mixed pairs `(P_8, P_2)` and `(P_{-8}, P_{-2})`. -/
theorem support_contact_alternatives {L : ℝ} (D : NormalizedRoleData L) :
    ((D.posOuter .deg150 = false ∧ D.t_0 ≤ D.paramAt 2 ∧ D.paramAt 2 ≤ D.t_3) ∨
      (D.posOuter .deg150 = true ∧ D.t_3 ≤ D.paramAt 16 ∧ D.paramAt 16 ≤ L)) ∧
    ((D.posOuter .deg120 = false ∧ D.t_0 ≤ D.paramAt 4 ∧ D.paramAt 4 ≤ D.t_3) ∨
      (D.posOuter .deg120 = true ∧ D.t_3 ≤ D.paramAt 14 ∧ D.paramAt 14 ≤ L)) ∧
    (D.posOuter .deg120 = false → D.posOuter .deg150 = false) ∧
    ((D.negOuter .degNeg150 = false ∧ D.t_neg3 ≤ D.paramAt (-2) ∧ D.paramAt (-2) ≤ D.t_0) ∨
      (D.negOuter .degNeg150 = true ∧ 0 ≤ D.paramAt (-16) ∧ D.paramAt (-16) ≤ D.t_neg3)) ∧
    ((D.negOuter .degNeg120 = false ∧ D.t_neg3 ≤ D.paramAt (-4) ∧ D.paramAt (-4) ≤ D.t_0) ∨
      (D.negOuter .degNeg120 = true ∧ 0 ≤ D.paramAt (-14) ∧ D.paramAt (-14) ≤ D.t_neg3)) ∧
    (D.negOuter .degNeg120 = false → D.negOuter .degNeg150 = false) :=
  ⟨by cases h : D.posOuter .deg150 <;> first
      | exact Or.inl ⟨rfl, D.posOuter_false_bounds .deg150 h⟩
      | exact Or.inr ⟨rfl, D.posOuter_true_bounds .deg150 h⟩,
   by cases h : D.posOuter .deg120 <;> first
      | exact Or.inl ⟨rfl, D.posOuter_false_bounds .deg120 h⟩
      | exact Or.inr ⟨rfl, D.posOuter_true_bounds .deg120 h⟩,
   fun h120 => by by_contra h150; exact Bool.false_ne_true (h120.symm.trans
     (D.posOuter_antitone (by decide) (Bool.eq_true_of_not_eq_false h150))),
   by cases h : D.negOuter .degNeg150 <;> first
      | exact Or.inl ⟨rfl, D.negOuter_false_bounds .degNeg150 h⟩
      | exact Or.inr ⟨rfl, D.negOuter_true_bounds .degNeg150 h⟩,
   by cases h : D.negOuter .degNeg120 <;> first
      | exact Or.inl ⟨rfl, D.negOuter_false_bounds .degNeg120 h⟩
      | exact Or.inr ⟨rfl, D.negOuter_true_bounds .degNeg120 h⟩,
   fun h120 => by by_contra h150; exact Bool.false_ne_true (h120.symm.trans
     (D.negOuter_monotone (by decide) (Bool.eq_true_of_not_eq_false h150)))⟩

/-- Exact directional escape distance along the right `T_W` boundary ray `W + s • e_{-75°}`. -/
theorem dirDist_ray_shortNormal_T_W (W : Plane) (s : ℝ) :
    dirDist ((W + s • unitDir (deg (-75))) - W) (shortNormalAngle .T_W) = s := by
  rw [add_sub_cancel_left]; change inner ℝ (s • unitDir (deg (-75))) (unitDir (deg (-75))) = s
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitDir, one_pow, mul_one]

/-- Exact directional escape distance along the left `T_W'` boundary ray `W + s • e_{-105°}`. -/
theorem dirDist_ray_shortNormal_T_W' (W : Plane) (s : ℝ) :
    dirDist ((W + s • unitDir (deg (-105))) - W) (shortNormalAngle .T_W') = s := by
  rw [add_sub_cancel_left]; change inner ℝ (s • unitDir (deg (-105))) (unitDir (deg (-105))) = s
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitDir, one_pow, mul_one]

private lemma subcase11_left_prefix {L : ℝ} (D : NormalizedRoleData L)
    (hn105 : D.negOuter .degNeg105 = false) :
    ∃ pref ∈ ([[-12, -7, -6], [-7, -12, -6], [-6, -7, -12], [-7, -6, -12]] : List (List Int)),
      (pref ++ [-5]).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) := by
  have hm6_m5 : D.paramAt (-6) ≤ D.paramAt (-5) := (D.negOuter_false_bounds .degNeg105 hn105).1
  cases hn90 : D.negOuter .degNeg90
  · have hm12_m5 : D.paramAt (-12) ≤ D.paramAt (-5) := D.negInner_antitone (by decide) hn105 hn90
    cases hn15 : D.negOuter .degNeg15
    · exact ⟨[-6, -7, -12], by decide, chain4_pw D.paramAt (a := -6) (b := -7) (c := -12) (d := -5)
        (D.negOuter_false_bounds .degNeg15 hn15).1 (D.negInner_antitone (by decide) hn90 hn15)
        hm12_m5⟩
    · exact ⟨[-7, -6, -12], by decide, chain4_pw D.paramAt (a := -7) (b := -6) (c := -12) (d := -5)
        (D.negOuter_true_bounds .degNeg15 hn15).2 (D.negOuter_false_bounds .degNeg90 hn90).1
        hm12_m5⟩
  · have hm7_m6 : D.paramAt (-7) ≤ D.paramAt (-6) :=
      (D.negOuter_true_bounds .degNeg15 (D.negOuter_monotone (by decide) hn90)).2
    rcases le_total (D.paramAt (-12)) (D.paramAt (-7)) with hle | hge
    · exact ⟨[-12, -7, -6], by decide,
        chain4_pw D.paramAt (a := -12) (b := -7) (c := -6) (d := -5) hle hm7_m6 hm6_m5⟩
    · exact ⟨[-7, -12, -6], by decide, chain4_pw D.paramAt (a := -7) (b := -12) (c := -6)
        (d := -5) hge (D.negOuter_true_bounds .degNeg90 hn90).2 hm6_m5⟩

private lemma subcase11_right_suffix {L : ℝ} (D : NormalizedRoleData L)
    (hp105 : D.posOuter .deg105 = false) :
    ∃ suff ∈ ([[6, 7, 12], [6, 12, 7], [12, 7, 6], [12, 6, 7]] : List (List Int)),
      (5 :: suff).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) := by
  have h5_6 : D.paramAt 5 ≤ D.paramAt 6 := (D.posOuter_false_bounds .deg105 hp105).2
  cases hp90 : D.posOuter .deg90
  · have h5_12 : D.paramAt 5 ≤ D.paramAt 12 := D.posInner_antitone (by decide) hp90 hp105
    cases hp15 : D.posOuter .deg15
    · exact ⟨[12, 7, 6], by decide, chain4_pw D.paramAt (a := 5) (b := 12) (c := 7) (d := 6) h5_12
        (D.posInner_antitone (by decide) hp15 hp90) (D.posOuter_false_bounds .deg15 hp15).2⟩
    · exact ⟨[12, 6, 7], by decide, chain4_pw D.paramAt (a := 5) (b := 12) (c := 6) (d := 7) h5_12
        (D.posOuter_false_bounds .deg90 hp90).2 (D.posOuter_true_bounds .deg15 hp15).1⟩
  · have h6_7 : D.paramAt 6 ≤ D.paramAt 7 :=
      (D.posOuter_true_bounds .deg15 (D.posOuter_antitone (by decide) hp90)).1
    rcases le_total (D.paramAt 7) (D.paramAt 12) with hle | hge
    · exact ⟨[6, 7, 12], by decide,
        chain4_pw D.paramAt (a := 5) (b := 6) (c := 7) (d := 12) h5_6 h6_7 hle⟩
    · exact ⟨[6, 12, 7], by decide, chain4_pw D.paramAt (a := 5) (b := 6) (c := 12) (d := 7) h5_6
        (D.posOuter_true_bounds .deg90 hp90).1 hge⟩

private lemma subcase11_glue_in_batch13 {f : Int → ℝ} {pref suff : List Int}
    (hpref : pref ∈
      ([[-12, -7, -6], [-7, -12, -6], [-6, -7, -12], [-7, -6, -12]] : List (List Int)))
    (hsuff : suff ∈ ([[6, 7, 12], [6, 12, 7], [12, 7, 6], [12, 6, 7]] : List (List Int)))
    (hpw : ((pref ++ [-5, -4, -2, 2, 4]) ++ 5 :: suff).Pairwise (fun i j => f i ≤ f j)) :
    ([-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12] : List Int).Pairwise (fun i j => f i ≤ f j) ∨
      ∃ chainPts2 : List Int,
        AuxBranchKind.case11Sub chainPts2 ∈ certBatch13Kinds ∧
          chainPts2.Pairwise (fun i j => f i ≤ f j) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpref hsuff
  rcases hpref with rfl | rfl | rfl | rfl <;> rcases hsuff with rfl | rfl | rfl | rfl
  · exact Or.inl hpw
  all_goals exact Or.inr ⟨_, by first
    | exact mem_of_getListAt? (k := 0) rfl  | exact mem_of_getListAt? (k := 1) rfl
    | exact mem_of_getListAt? (k := 2) rfl  | exact mem_of_getListAt? (k := 3) rfl
    | exact mem_of_getListAt? (k := 4) rfl  | exact mem_of_getListAt? (k := 5) rfl
    | exact mem_of_getListAt? (k := 6) rfl  | exact mem_of_getListAt? (k := 7) rfl
    | exact mem_of_getListAt? (k := 8) rfl  | exact mem_of_getListAt? (k := 9) rfl
    | exact mem_of_getListAt? (k := 10) rfl | exact mem_of_getListAt? (k := 11) rfl
    | exact mem_of_getListAt? (k := 12) rfl | exact mem_of_getListAt? (k := 13) rfl
    | exact mem_of_getListAt? (k := 14) rfl, hpw⟩

private lemma chain6_pw {α : Type*} (f : α → ℝ) {a b c d e g : α}
    (h1 : f a ≤ f b) (h2 : f b ≤ f c) (h3 : f c ≤ f d) (h4 : f d ≤ f e) (h5 : f e ≤ f g) :
    [a, b, c, d, e, g].Pairwise (fun i j => f i ≤ f j) :=
  chain_glue f (l₁ := [a, b]) (m := c) (l₂ := [d, e, g]) (chain3_pw f h1 h2) (chain4_pw f h3 h4 h5)

private lemma chain8_pw {α : Type*} (f : α → ℝ) {a b c d e g x y : α}
    (h1 : f a ≤ f b) (h2 : f b ≤ f c) (h3 : f c ≤ f d) (h4 : f d ≤ f e) (h5 : f e ≤ f g)
    (h6 : f g ≤ f x) (h7 : f x ≤ f y) :
    [a, b, c, d, e, g, x, y].Pairwise (fun i j => f i ≤ f j) :=
  chain_glue f (l₁ := [a, b, c]) (m := d) (l₂ := [e, g, x, y])
    (chain4_pw f h1 h2 h3) (chain_glue f (l₁ := [d]) (m := e) (l₂ := [g, x, y])
      (chain2_pw f h4) (chain4_pw f h5 h6 h7))

/-- **Subcase 1.1 Tail Reduction (`lem:subcase11-tail-reduction`)**:
(a) Along the `T_W` and `T_W'` boundary rays `Z_+(s) = W + s • e_{-75°}` and
    `Z_-(s) = W + s • e_{-105°}`, the directional escape distances equal `s`; deleting a boundary
    kink `X`--`Y`--`Z` via `wedge_shortening` (`polyChainLength_kink_erase`) does not increase
    polygonal chain length and preserves the closed escape row whenever `sideB ≤ s_Z`.
(b) For any `D : NormalizedRoleData L` in Subcase 1.1 (all four `±150°, ±120°` roles inner),
    either `[-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12]` is parameter-ordered or there exists
    `chainPts2` with `AuxBranchKind.case11Sub chainPts2 ∈ certBatch13Kinds` that is
    parameter-ordered. -/
theorem subcase11_tail_reduction {L : ℝ} (D : NormalizedRoleData L)
    (hn150 : D.negOuter .degNeg150 = false) (hn120 : D.negOuter .degNeg120 = false)
    (hp150 : D.posOuter .deg150 = false) (hp120 : D.posOuter .deg120 = false) :
    ((∀ (W : Plane) (s : ℝ),
        dirDist ((W + s • unitDir (deg (-75))) - W) (shortNormalAngle .T_W) = s ∧
          dirDist ((W + s • unitDir (deg (-105))) - W) (shortNormalAngle .T_W') = s) ∧
      ∀ (W X Y : Plane) (s_Z : ℝ) (pre post : List Plane),
        sideB ≤ s_Z →
          (sideB ≤ dirDist ((W + s_Z • unitDir (deg (-75))) - W) (shortNormalAngle .T_W) ∧
            polyChainLength (pre ++ [X, W + s_Z • unitDir (deg (-75))] ++ post) ≤
              polyChainLength (pre ++ [X, Y, W + s_Z • unitDir (deg (-75))] ++ post)) ∧
          (sideB ≤ dirDist ((W + s_Z • unitDir (deg (-105))) - W) (shortNormalAngle .T_W') ∧
            polyChainLength (pre ++ [X, W + s_Z • unitDir (deg (-105))] ++ post) ≤
              polyChainLength (pre ++ [X, Y, W + s_Z • unitDir (deg (-105))] ++ post))) ∧
    (([-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12] : List Int).Pairwise
        (fun i j => D.paramAt i ≤ D.paramAt j) ∨
      ∃ chainPts2 : List Int,
        AuxBranchKind.case11Sub chainPts2 ∈ certBatch13Kinds ∧
          chainPts2.Pairwise (fun i j => D.paramAt i ≤ D.paramAt j)) := by
  refine ⟨⟨fun W s => ⟨dirDist_ray_shortNormal_T_W W s, dirDist_ray_shortNormal_T_W' W s⟩,
    fun W X Y s_Z pre post hsZ =>
      ⟨⟨by rwa [dirDist_ray_shortNormal_T_W], polyChainLength_kink_erase pre post X Y _⟩,
       ⟨by rwa [dirDist_ray_shortNormal_T_W'], polyChainLength_kink_erase pre post X Y _⟩⟩⟩, ?_⟩
  obtain ⟨hm6_m4, hm4_m2, hm2_0, h0_2, h2_4, h4_6, _⟩ :=
    (finite_support_contact_input D).2.2.2.2 hn150 hn120 hp150 hp120
  cases hn105 : D.negOuter .degNeg105 <;> cases hp105 : D.posOuter .deg105
  · obtain ⟨pref, hpref_mem, hpref_pw⟩ := subcase11_left_prefix D hn105
    obtain ⟨suff, hsuff_mem, hsuff_pw⟩ := subcase11_right_suffix D hp105
    have hmid6 : ([-5, -4, -2, 2, 4, 5] : List Int).Pairwise
        (fun i j => D.paramAt i ≤ D.paramAt j) :=
      chain6_pw D.paramAt (a := -5) (b := -4) (c := -2) (d := 2) (e := 4) (g := 5)
        (D.negInner_antitone (by decide) hn120 hn105) hm4_m2 (hm2_0.trans h0_2) h2_4
        (D.posInner_antitone (by decide) hp105 hp120)
    have hglue1 : ((pref ++ [-5, -4, -2, 2, 4]) ++ [5]).Pairwise
        (fun i j => D.paramAt i ≤ D.paramAt j) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        chain_glue D.paramAt hpref_pw hmid6
    exact subcase11_glue_in_batch13 hpref_mem hsuff_mem (chain_glue D.paramAt hglue1 hsuff_pw)
  · exact Or.inr ⟨[-6, -5, -4, -2, 2, 4, 6, 5], mem_of_getListAt? (k := 16) rfl,
      chain8_pw D.paramAt (a := -6) (b := -5) (c := -4) (d := -2) (e := 2) (g := 4) (x := 6)
        (y := 5) (D.negOuter_false_bounds .degNeg105 hn105).1
        (D.negInner_antitone (by decide) hn120 hn105) hm4_m2 (hm2_0.trans h0_2) h2_4 h4_6
        (D.posOuter_true_bounds .deg105 hp105).1⟩
  · exact Or.inr ⟨[-5, -6, -4, -2, 2, 4, 5, 6], mem_of_getListAt? (k := 15) rfl,
      chain8_pw D.paramAt (a := -5) (b := -6) (c := -4) (d := -2) (e := 2) (g := 4) (x := 5)
        (y := 6) (D.negOuter_true_bounds .degNeg105 hn105).2 hm6_m4 hm4_m2 (hm2_0.trans h0_2) h2_4
        (D.posInner_antitone (by decide) hp105 hp120) (D.posOuter_false_bounds .deg105 hp105).2⟩
  · exact Or.inr ⟨[-5, -6, -4, -2, 2, 4, 6, 5], mem_of_getListAt? (k := 17) rfl,
      chain8_pw D.paramAt (a := -5) (b := -6) (c := -4) (d := -2) (e := 2) (g := 4) (x := 6)
        (y := 5) (D.negOuter_true_bounds .degNeg105 hn105).2 hm6_m4 hm4_m2 (hm2_0.trans h0_2) h2_4
        h4_6 (D.posOuter_true_bounds .deg105 hp105).1⟩

/-- Parameter-order lemma for Subcase 1.2 (`[-6, -4, -2, 2, 6, 14]`). -/
theorem case12_order_reduction {L : ℝ} (D : NormalizedRoleData L)
    (hn150 : D.negOuter .degNeg150 = false) (hn120 : D.negOuter .degNeg120 = false)
    (hp150 : D.posOuter .deg150 = false) (hp120 : D.posOuter .deg120 = true) :
    ([-6, -4, -2, 2, 6, 14] : List Int).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) := by
  obtain ⟨hm6_m4, hm4_m2, hm2_0⟩ := (finite_support_contact_input D).2.2.2.1 hn150 hn120
  obtain ⟨h0_2, h2_6⟩ := D.posOuter_false_bounds .deg150 hp150
  exact chain6_pw D.paramAt (a := -6) (b := -4) (c := -2) (d := 2) (e := 6) (g := 14)
    hm6_m4 hm4_m2 (hm2_0.trans h0_2) h2_6 (D.posOuter_true_bounds .deg120 hp120).1

/-- Parameter-order lemma for Subcase 1.3 (`[-14, -6, -2, 2, 6, 14]`). -/
theorem case13_order_reduction {L : ℝ} (D : NormalizedRoleData L)
    (hn150 : D.negOuter .degNeg150 = false) (hn120 : D.negOuter .degNeg120 = true)
    (hp150 : D.posOuter .deg150 = false) (hp120 : D.posOuter .deg120 = true) :
    ([-14, -6, -2, 2, 6, 14] : List Int).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) := by
  obtain ⟨hm6_m2, hm2_0⟩ := D.negOuter_false_bounds .degNeg150 hn150
  obtain ⟨h0_2, h2_6⟩ := D.posOuter_false_bounds .deg150 hp150
  exact chain6_pw D.paramAt (a := -14) (b := -6) (c := -2) (d := 2) (e := 6) (g := 14)
    (D.negOuter_true_bounds .degNeg120 hn120).2 hm6_m2 (hm2_0.trans h0_2) h2_6
    (D.posOuter_true_bounds .deg120 hp120).1

/-- **Case 2 Raw-Order Enumeration (`lem:case2-order-reduction`)**:
For any `D : NormalizedRoleData L` with `D.negOuter .degNeg150 = false` and
`D.posOuter .deg150 = true`, there exists a permutation `rp` of `[8, 14, 16]` with `(6 :: rp)`
parameter-ordered, yielding the two Subcase 2.1 chains when `D.negOuter .degNeg120 = false` and
the `leftAlt : Bool` Subcase 2.2 chains when `D.negOuter .degNeg120 = true`. -/
theorem case2_order_reduction {L : ℝ} (D : NormalizedRoleData L)
    (hn150 : D.negOuter .degNeg150 = false) (hp150 : D.posOuter .deg150 = true) :
    ∃ rp : List Int,
      rp.Perm [8, 14, 16] ∧
        (6 :: rp).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) ∧
        (D.negOuter .degNeg120 = false →
          (([-10, -6, -4, -2, 0, 6] : List Int) ++ rp).Pairwise
            (fun i j => D.paramAt i ≤ D.paramAt j) ∨
          (([-6, -10, -4, -2, 0, 6] : List Int) ++ rp).Pairwise
            (fun i j => D.paramAt i ≤ D.paramAt j)) ∧
        (D.negOuter .degNeg120 = true →
          ∃ leftAlt : Bool,
            (((if leftAlt then [-12, -14, -6] else [-14, -12, -6]) : List Int) ++
              [-2, 0, 6] ++ rp).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j)) := by
  let rp := sortBy D.paramAt [8, 14, 16]
  have hrp_perm : rp.Perm [8, 14, 16] := sortBy_perm D.paramAt _
  have h6_rp : (6 :: rp).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) := by
    refine List.pairwise_cons.mpr ⟨fun k hk => ?_, sortBy_pw D.paramAt _⟩
    rcases by simpa [hrp_perm.mem_iff] using hk with rfl | rfl | rfl
    · exact (D.posOuter_true_bounds .deg30 (D.posOuter_antitone (by decide) hp150)).1
    · exact (D.posOuter_true_bounds .deg120 (D.posOuter_antitone (by decide) hp150)).1
    · exact (D.posOuter_true_bounds .deg150 hp150).1
  refine ⟨rp, hrp_perm, h6_rp, fun hn120 => ?_, fun hn120 => ?_⟩
  · obtain ⟨hm6_m4, hm4_m2, hm2_0⟩ := (finite_support_contact_input D).2.2.2.1 hn150 hn120
    cases hn60 : D.negOuter .degNeg60
    · exact Or.inr <| chain_glue D.paramAt (l₁ := [-6, -10, -4, -2, 0]) (m := 6) (l₂ := rp)
        (chain6_pw D.paramAt (a := -6) (b := -10) (c := -4) (d := -2) (e := 0) (g := 6)
          (D.negOuter_false_bounds .degNeg60 hn60).1 (D.negInner_antitone (by decide) hn120 hn60)
          hm4_m2 hm2_0 D.t_bounds.2.2.1) h6_rp
    · exact Or.inl <| chain_glue D.paramAt (l₁ := [-10, -6, -4, -2, 0]) (m := 6) (l₂ := rp)
        (chain6_pw D.paramAt (a := -10) (b := -6) (c := -4) (d := -2) (e := 0) (g := 6)
          (D.negOuter_true_bounds .degNeg60 hn60).2 hm6_m4 hm4_m2 hm2_0 D.t_bounds.2.2.1) h6_rp
  · have hn90 : D.negOuter .degNeg90 = true := D.negOuter_monotone (by decide) hn120
    obtain ⟨hm6_m2, hm2_0⟩ := D.negOuter_false_bounds .degNeg150 hn150
    have hmid_rp : (-6 :: ([-2, 0, 6] ++ rp)).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) := by
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using
        chain_glue D.paramAt (l₁ := [-6, -2, 0]) (m := 6) (l₂ := rp)
          (chain4_pw D.paramAt (a := -6) (b := -2) (c := 0) (d := 6)
            hm6_m2 hm2_0 D.t_bounds.2.2.1) h6_rp
    rcases le_total (D.paramAt (-12)) (D.paramAt (-14)) with hle | hge
    · refine ⟨true, ?_⟩
      simpa only [ite_true, List.cons_append, List.nil_append, List.append_assoc] using
        chain_glue D.paramAt (l₁ := [-12, -14]) (m := -6) (l₂ := [-2, 0, 6] ++ rp)
          (chain3_pw D.paramAt hle (show D.paramAt (-14) ≤ D.paramAt (-6) from
            (D.negOuter_true_bounds .degNeg120 hn120).2)) hmid_rp
    · refine ⟨false, ?_⟩
      simpa only [Bool.false_eq_true, ite_false, List.cons_append, List.nil_append,
        List.append_assoc] using
        chain_glue D.paramAt (l₁ := [-14, -12]) (m := -6) (l₂ := [-2, 0, 6] ++ rp)
          (chain3_pw D.paramAt hge (show D.paramAt (-12) ≤ D.paramAt (-6) from
            (D.negOuter_true_bounds .degNeg90 hn90).2)) hmid_rp

/-- **Case 3 Exhaustive Raw-Order Enclosure (`lem:case3-order-reduction`)**:
For any `D : NormalizedRoleData L` with `D.negOuter .degNeg150 = true` and
`D.posOuter .deg150 = true`, there exist permutations `lp` of `[-16, -14, -10, -8]` and `rp` of
`[8, 10, 14, 16]` such that `(lp ++ [-6, 0, 6] ++ rp)` is parameter-ordered. -/
theorem case3_order_reduction {L : ℝ} (D : NormalizedRoleData L)
    (hn150 : D.negOuter .degNeg150 = true) (hp150 : D.posOuter .deg150 = true) :
    ∃ (lp rp : List Int),
      lp.Perm [-16, -14, -10, -8] ∧
        rp.Perm [8, 10, 14, 16] ∧
        (lp ++ [-6, 0, 6] ++ rp).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) := by
  let lp := sortBy D.paramAt [-16, -14, -10, -8]
  let rp := sortBy D.paramAt [8, 10, 14, 16]
  have hlp_perm : lp.Perm [-16, -14, -10, -8] := sortBy_perm D.paramAt _
  have hrp_perm : rp.Perm [8, 10, 14, 16] := sortBy_perm D.paramAt _
  have hlp_m6 : (lp ++ [-6]).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) := by
    refine List.pairwise_append.mpr ⟨sortBy_pw D.paramAt _, List.pairwise_singleton _ (-6),
      fun k hk m hm => ?_⟩
    rw [List.mem_singleton] at hm; subst hm
    rcases by simpa [hlp_perm.mem_iff] using hk with rfl | rfl | rfl | rfl
    · exact (D.negOuter_true_bounds .degNeg150 hn150).2
    · exact (D.negOuter_true_bounds .degNeg120 (D.negOuter_monotone (by decide) hn150)).2
    · exact (D.negOuter_true_bounds .degNeg60 (D.negOuter_monotone (by decide) hn150)).2
    · exact (D.negOuter_true_bounds .degNeg30 (D.negOuter_monotone (by decide) hn150)).2
  have h6_rp : (6 :: rp).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) := by
    refine List.pairwise_cons.mpr ⟨fun k hk => ?_, sortBy_pw D.paramAt _⟩
    rcases by simpa [hrp_perm.mem_iff] using hk with rfl | rfl | rfl | rfl
    · exact (D.posOuter_true_bounds .deg30 (D.posOuter_antitone (by decide) hp150)).1
    · exact (D.posOuter_true_bounds .deg60 (D.posOuter_antitone (by decide) hp150)).1
    · exact (D.posOuter_true_bounds .deg120 (D.posOuter_antitone (by decide) hp150)).1
    · exact (D.posOuter_true_bounds .deg150 hp150).1
  have h1 : ((lp ++ [-6, 0]) ++ [6]).Pairwise (fun i j => D.paramAt i ≤ D.paramAt j) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using chain_glue D.paramAt
      hlp_m6 (chain3_pw D.paramAt (a := -6) (b := 0) (c := 6) D.t_bounds.2.1 D.t_bounds.2.2.1)
  refine ⟨lp, rp, hlp_perm, hrp_perm, ?_⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    chain_glue D.paramAt h1 h6_rp

end Papers.arxiv_2606_14625
