module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, "Polyhedral norms and smooth
   Hahn-Banach extension", arXiv:2606.03701, https://arxiv.org/abs/2606.03701, DOI:
   https://doi.org/10.1090/proc/17812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.SmoothPoint
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Non-Polyhedral Counterexample to Smooth Hahn--Banach Extensions

This module constructs the three-dimensional non-polyhedral Day--James cylinder Banach space
`DayJamesCyl` (`ℝ ⊕_∞ ℓ_{2,∞}`), establishes its non-polyhedrality by exhibiting an uncountable
unit-sphere circular arc inside `ext(B_X)`, and proves that the two-dimensional polyhedral
subspace `dayJamesSubspaceYZero = {(x, 0, z)}` admits a smooth unit functional
`dayJamesSmoothFun` attaining its absolute norm uniquely at `(1, 0, 1) ∈ ext(B_Y) ∩ ext(B_X)`
whose unique Hahn--Banach extension `dayJamesUniqueExt` fails to be smooth.

## Main declarations

- `Papers.arxiv_2606_03701.dayJamesTwoNorm`, `dayJamesTwoNorm_def`,
  `dayJamesTwoNorm_of_nonneg`, `dayJamesTwoNorm_of_nonpos`: the two-dimensional Day--James
  `ℓ_{2,∞}` norm on `ℝ²`.
- `Papers.arxiv_2606_03701.DayJamesCyl`: the three-dimensional real Banach space
  `ℝ ⊕_∞ ℓ_{2,∞}` with `AddCommGroup`, `Module ℝ`, `NormedAddCommGroup`, `NormedSpace ℝ`,
  `FiniteDimensional ℝ`, and `Nontrivial` instances, plus `dayJamesCyl_norm_eq`.
- `Papers.arxiv_2606_03701.erratum_dayJames_sigma_formula_at_zero_zero_one`: formalizes the
  coordinate-axis evaluation discrepancy of the closed-form sign formula in Example 4.4 at
  `(0, 0, 1)`.
- `Papers.arxiv_2606_03701.arc_subset_extremePoints_dayJamesCyl`,
  `Papers.arxiv_2606_03701.not_isPolyhedral_dayJamesCyl`: the circular arc of extreme points
  and non-polyhedrality of `DayJamesCyl`.
- `Papers.arxiv_2606_03701.dayJamesSubspaceYZero`,
  `Papers.arxiv_2606_03701.extremePoints_closedBall_dayJamesSubspaceYZero`,
  `Papers.arxiv_2606_03701.isPolyhedral_dayJamesSubspaceYZero`: the two-dimensional polyhedral
  subspace `Y = {(x, 0, z)}` and its four extreme points `{±(1, 0, 1), ±(1, 0, -1)}`.
- `Papers.arxiv_2606_03701.dayJamesTestVec`,
  `dayJamesTestVec_mem_extremePoints_subspace`,
  `dayJamesTestVec_coe_mem_extremePoints_ambient`: the shared extreme point `(1, 0, 1)`.
- `Papers.arxiv_2606_03701.dayJamesSmoothFun`, `norm_dayJamesSmoothFun`,
  `absNormAttainmentSet_dayJamesSmoothFun`, `dayJamesSmoothFun_mem_smoothPoints`: the smooth unit
  functional `f(x, 0, z) = (x + z) / 2` on `Y`.
- `Papers.arxiv_2606_03701.dayJamesUniqueExt`, `dayJamesUniqueExt_comp_subtypeL`,
  `norm_dayJamesUniqueExt`, `eq_dayJamesUniqueExt_of_hahnBanach`,
  `segment_subset_absNormAttainmentSet_dayJamesUniqueExt`,
  `dayJamesUniqueExt_notMem_smoothPoints`: the unique Hahn--Banach extension `f̃(x, y, z) =
  (x + z) / 2` and failure of smoothness.
- `Papers.arxiv_2606_03701.example_nonexample_nonpolyhedral`: bundled statement of the
  non-polyhedral counterexample and accompanying remark.

## Source correspondence

- Specification file: `Manuscript.tex`
  (`arXiv:2606.03701`, lines 593–674).
- `\label{nonexample: nonpolyhedral}`: `DayJamesCyl`, `dayJamesTwoNorm`,
  `arc_subset_extremePoints_dayJamesCyl`, `not_isPolyhedral_dayJamesCyl`, `dayJamesSubspaceYZero`,
  `dayJamesTestVec`, `dayJamesSmoothFun`, `dayJamesSmoothFun_mem_smoothPoints`,
  `dayJamesUniqueExt`, `eq_dayJamesUniqueExt_of_hahnBanach`,
  `segment_subset_absNormAttainmentSet_dayJamesUniqueExt`,
  `dayJamesUniqueExt_notMem_smoothPoints`, `example_nonexample_nonpolyhedral`.
- Final remark (lines 671–673): `extremePoints_closedBall_dayJamesSubspaceYZero`,
  `isPolyhedral_dayJamesSubspaceYZero`, `dayJamesTestVec_mem_extremePoints_subspace`,
  `dayJamesTestVec_coe_mem_extremePoints_ambient`, `example_nonexample_nonpolyhedral`.
-/

public section

open Metric Set

namespace Papers.arxiv_2606_03701

/-! ### The two-dimensional Day--James norm `ℓ_{2,∞}` -/

/-- The two-dimensional Day--James type norm `‖(y, z)‖_{2,∞}`: Euclidean in the closed first and
third quadrants (`0 ≤ y * z`) and supremum norm in the closed second and fourth quadrants
(`y * z ≤ 0`). -/
@[expose] noncomputable def dayJamesTwoNorm (y z : ℝ) : ℝ :=
  if 0 ≤ y * z then Real.sqrt (y ^ 2 + z ^ 2) else max |y| |z|

/-- Definitional equality for `dayJamesTwoNorm`. -/
theorem dayJamesTwoNorm_def (y z : ℝ) :
    dayJamesTwoNorm y z = if 0 ≤ y * z then Real.sqrt (y ^ 2 + z ^ 2) else max |y| |z| := by
  rfl

/-- Evaluation of `dayJamesTwoNorm` when `0 ≤ y * z`. -/
theorem dayJamesTwoNorm_of_nonneg {y z : ℝ} (h : 0 ≤ y * z) :
    dayJamesTwoNorm y z = Real.sqrt (y ^ 2 + z ^ 2) := by
  simp [dayJamesTwoNorm, h]

/-- Evaluation of `dayJamesTwoNorm` when `y * z ≤ 0`. -/
theorem dayJamesTwoNorm_of_nonpos {y z : ℝ} (h : y * z ≤ 0) :
    dayJamesTwoNorm y z = max |y| |z| := by
  by_cases h0 : 0 ≤ y * z
  · have hmul : y * z = 0 := le_antisymm h h0
    rw [dayJamesTwoNorm_of_nonneg h0]
    rcases mul_eq_zero.mp hmul with rfl | rfl <;> simp [Real.sqrt_sq_eq_abs]
  · simp [dayJamesTwoNorm, h0]

private lemma dayJamesTwoNorm_nonneg (y z : ℝ) : 0 ≤ dayJamesTwoNorm y z := by
  unfold dayJamesTwoNorm
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_max_of_le_left (abs_nonneg y)

private lemma dayJamesTwoNorm_le_iff {y z r : ℝ} :
    dayJamesTwoNorm y z ≤ r ↔
      0 ≤ r ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 = 1 → |a * y + b * z| ≤ r := by
  constructor
  · intro hr
    refine ⟨(dayJamesTwoNorm_nonneg y z).trans hr, fun a b ha hb hab ↦ ?_⟩
    by_cases hyz : 0 ≤ y * z
    · rw [dayJamesTwoNorm_of_nonneg hyz] at hr
      have hsq : (a * y + b * z) ^ 2 ≤ y ^ 2 + z ^ 2 := by
        nlinarith [sq_nonneg (a * z - b * y)]
      have habs : |a * y + b * z| ≤ Real.sqrt (y ^ 2 + z ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      exact habs.trans hr
    · push Not at hyz
      rw [dayJamesTwoNorm_of_nonpos hyz.le] at hr
      have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
      have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a]
      have h1 : |a * y + b * z| ≤ max (a * |y|) (b * |z|) := by
        rw [abs_le]
        have hsign : (0 ≤ y ∧ z ≤ 0) ∨ (y ≤ 0 ∧ 0 ≤ z) := by
          rcases le_or_gt 0 y with hy | hy
          · left; exact ⟨hy, by nlinarith⟩
          · right; exact ⟨hy.le, by nlinarith⟩
        rcases hsign with ⟨hy, hz⟩ | ⟨hy, hz⟩
        · rw [abs_of_nonneg hy, abs_of_nonpos hz]
          constructor
          · have : -(b * -z) ≤ a * y + b * z := by nlinarith
            linarith [le_max_right (a * y) (b * -z)]
          · have : a * y + b * z ≤ a * y := by nlinarith
            linarith [le_max_left (a * y) (b * -z)]
        · rw [abs_of_nonpos hy, abs_of_nonneg hz]
          constructor
          · have : -(a * -y) ≤ a * y + b * z := by nlinarith
            linarith [le_max_left (a * -y) (b * z)]
          · have : a * y + b * z ≤ b * z := by nlinarith
            linarith [le_max_right (a * -y) (b * z)]
      have h2 : max (a * |y|) (b * |z|) ≤ max |y| |z| :=
        max_le_max (by nlinarith [abs_nonneg y]) (by nlinarith [abs_nonneg z])
      exact h1.trans (h2.trans hr)
  · rintro ⟨hr0, hall⟩
    by_cases hyz : 0 ≤ y * z
    · rw [dayJamesTwoNorm_of_nonneg hyz]
      by_cases h0 : y = 0 ∧ z = 0
      · simp [h0.1, h0.2, hr0]
      · have hpos : 0 < y ^ 2 + z ^ 2 := by
          rcases not_and_or.mp h0 with hy | hz <;> positivity
        set d : ℝ := Real.sqrt (y ^ 2 + z ^ 2)
        have hd_pos : 0 < d := Real.sqrt_pos.mpr hpos
        have hd_sq : d ^ 2 = y ^ 2 + z ^ 2 := Real.sq_sqrt hpos.le
        have hab : (|y| / d) ^ 2 + (|z| / d) ^ 2 = 1 := by
          field_simp [hd_pos.ne']
          rw [sq_abs, sq_abs, hd_sq]
        have hle := hall (|y| / d) (|z| / d) (div_nonneg (abs_nonneg y) hd_pos.le)
          (div_nonneg (abs_nonneg z) hd_pos.le) hab
        have heq : |(|y| / d) * y + (|z| / d) * z| = d := by
          have hsame : (0 ≤ y ∧ 0 ≤ z) ∨ (y ≤ 0 ∧ z ≤ 0) := by
            rcases le_or_gt 0 y with hy | hy
            · by_cases hy0 : y = 0
              · rcases le_or_gt 0 z with hz | hz
                · left; exact ⟨hy, hz⟩
                · right; exact ⟨hy0.le, hz.le⟩
              · left; exact ⟨hy, by nlinarith [lt_of_le_of_ne hy (Ne.symm hy0)]⟩
            · right; exact ⟨hy.le, by nlinarith⟩
          rcases hsame with ⟨hy, hz⟩ | ⟨hy, hz⟩
          · rw [abs_of_nonneg hy, abs_of_nonneg hz]
            have hnum : y / d * y + z / d * z = d := by
              field_simp [hd_pos.ne']
              linarith [hd_sq]
            rw [hnum, abs_of_pos hd_pos]
          · rw [abs_of_nonpos hy, abs_of_nonpos hz]
            have hnum : -y / d * y + -z / d * z = -d := by
              field_simp [hd_pos.ne']
              linarith [hd_sq]
            rw [hnum, abs_neg, abs_of_pos hd_pos]
        rwa [heq] at hle
    · push Not at hyz
      rw [dayJamesTwoNorm_of_nonpos hyz.le]
      have hy_le : |y| ≤ r := by
        simpa using hall 1 0 zero_le_one le_rfl (by norm_num)
      have hz_le : |z| ≤ r := by
        simpa using hall 0 1 le_rfl zero_le_one (by norm_num)
      exact max_le hy_le hz_le

private lemma dayJamesTwoNorm_smul (c y z : ℝ) :
    dayJamesTwoNorm (c * y) (c * z) = |c| * dayJamesTwoNorm y z := by
  have hmul : (c * y) * (c * z) = c ^ 2 * (y * z) := by ring
  by_cases hc : c = 0
  · simp [hc, dayJamesTwoNorm]
  · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hiff : 0 ≤ (c * y) * (c * z) ↔ 0 ≤ y * z := by
      rw [hmul, mul_nonneg_iff_of_pos_left hc2]
    unfold dayJamesTwoNorm
    simp only [hiff]
    split_ifs
    · have hsq : (c * y) ^ 2 + (c * z) ^ 2 = c ^ 2 * (y ^ 2 + z ^ 2) := by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    · rw [abs_mul, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]

private lemma dayJamesTwoNorm_add_le (y₁ z₁ y₂ z₂ : ℝ) :
    dayJamesTwoNorm (y₁ + y₂) (z₁ + z₂) ≤ dayJamesTwoNorm y₁ z₁ + dayJamesTwoNorm y₂ z₂ := by
  rw [dayJamesTwoNorm_le_iff]
  refine ⟨add_nonneg (dayJamesTwoNorm_nonneg y₁ z₁) (dayJamesTwoNorm_nonneg y₂ z₂),
    fun a b ha hb hab ↦ ?_⟩
  have h1 : |a * y₁ + b * z₁| ≤ dayJamesTwoNorm y₁ z₁ :=
    (dayJamesTwoNorm_le_iff.mp (le_rfl : dayJamesTwoNorm y₁ z₁ ≤ _)).2 a b ha hb hab
  have h2 : |a * y₂ + b * z₂| ≤ dayJamesTwoNorm y₂ z₂ :=
    (dayJamesTwoNorm_le_iff.mp (le_rfl : dayJamesTwoNorm y₂ z₂ ≤ _)).2 a b ha hb hab
  calc |a * (y₁ + y₂) + b * (z₁ + z₂)|
      = |(a * y₁ + b * z₁) + (a * y₂ + b * z₂)| := by ring_nf
    _ ≤ |a * y₁ + b * z₁| + |a * y₂ + b * z₂| := abs_add_le _ _
    _ ≤ dayJamesTwoNorm y₁ z₁ + dayJamesTwoNorm y₂ z₂ := add_le_add h1 h2

private lemma dayJamesTwoNorm_eq_zero_iff {y z : ℝ} :
    dayJamesTwoNorm y z = 0 ↔ y = 0 ∧ z = 0 := by
  constructor
  · intro h
    have hle := dayJamesTwoNorm_le_iff.mp h.le
    have hy0 : |y| ≤ 0 := by simpa using hle.2 1 0 zero_le_one le_rfl (by norm_num)
    have hz0 : |z| ≤ 0 := by simpa using hle.2 0 1 le_rfl zero_le_one (by norm_num)
    exact ⟨abs_nonpos_iff.mp hy0, abs_nonpos_iff.mp hz0⟩
  · rintro ⟨rfl, rfl⟩
    simp [dayJamesTwoNorm]

private lemma abs_left_le_dayJamesTwoNorm (y z : ℝ) : |y| ≤ dayJamesTwoNorm y z := by
  simpa using (dayJamesTwoNorm_le_iff.mp (le_rfl : dayJamesTwoNorm y z ≤ _)).2 1 0
    zero_le_one le_rfl (by norm_num)

private lemma abs_right_le_dayJamesTwoNorm (y z : ℝ) : |z| ≤ dayJamesTwoNorm y z := by
  simpa using (dayJamesTwoNorm_le_iff.mp (le_rfl : dayJamesTwoNorm y z ≤ _)).2 0 1
    le_rfl zero_le_one (by norm_num)

/-! ### The three-dimensional Day--James cylinder space `ℝ ⊕_∞ ℓ_{2,∞}` -/

/-- The three-dimensional real Banach space `X = ℝ ⊕_∞ ℓ_{2,∞}` equipped with the Day--James
cylinder norm `‖(x, y, z)‖ = max |x| (dayJamesTwoNorm y z)`. -/
@[ext]
structure DayJamesCyl where
  /-- The first coordinate, contributing `|x|` via the `ℓ_∞` direct sum. -/
  x : ℝ
  /-- The second coordinate, paired with `z` in `ℓ_{2,∞}`. -/
  y : ℝ
  /-- The third coordinate, paired with `y` in `ℓ_{2,∞}`. -/
  z : ℝ

namespace DayJamesCyl

/-- Zero vector in `DayJamesCyl`. -/
instance instZero : Zero DayJamesCyl where
  zero := ⟨0, 0, 0⟩

/-- Coordinatewise addition in `DayJamesCyl`. -/
instance instAdd : Add DayJamesCyl where
  add u v := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

/-- Coordinatewise negation in `DayJamesCyl`. -/
instance instNeg : Neg DayJamesCyl where
  neg u := ⟨-u.x, -u.y, -u.z⟩

/-- Coordinatewise subtraction in `DayJamesCyl`. -/
instance instSub : Sub DayJamesCyl where
  sub u v := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

/-- Coordinatewise real scalar multiplication in `DayJamesCyl`. -/
instance instSMulReal : SMul ℝ DayJamesCyl where
  smul c u := ⟨c * u.x, c * u.y, c * u.z⟩

/-- Additive commutative group structure on `DayJamesCyl`, defined coordinatewise. -/
instance instAddCommGroup : AddCommGroup DayJamesCyl where
  add := (· + ·)
  zero := 0
  neg := (-·)
  sub := (· - ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc u v w := by ext <;> exact add_assoc _ _ _
  zero_add u := by ext <;> exact zero_add _
  add_zero u := by ext <;> exact add_zero _
  add_comm u v := by ext <;> exact add_comm _ _
  neg_add_cancel u := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg u v := by ext <;> exact sub_eq_add_neg _ _

/-- Real vector space structure on `DayJamesCyl`, defined coordinatewise. -/
instance instModuleReal : Module ℝ DayJamesCyl where
  smul := (· • ·)
  one_smul u := by ext <;> exact one_mul _
  mul_smul a b u := by ext <;> exact mul_assoc _ _ _
  smul_zero c := by ext <;> exact mul_zero _
  smul_add c u v := by ext <;> exact mul_add _ _ _
  add_smul a b u := by ext <;> exact add_mul _ _ _
  zero_smul u := by ext <;> exact zero_mul _

@[simp] theorem zero_x : (0 : DayJamesCyl).x = 0 := rfl
@[simp] theorem zero_y : (0 : DayJamesCyl).y = 0 := rfl
@[simp] theorem zero_z : (0 : DayJamesCyl).z = 0 := rfl
@[simp] theorem add_x (u v : DayJamesCyl) : (u + v).x = u.x + v.x := rfl
@[simp] theorem add_y (u v : DayJamesCyl) : (u + v).y = u.y + v.y := rfl
@[simp] theorem add_z (u v : DayJamesCyl) : (u + v).z = u.z + v.z := rfl
@[simp] theorem neg_x (u : DayJamesCyl) : (-u).x = -u.x := rfl
@[simp] theorem neg_y (u : DayJamesCyl) : (-u).y = -u.y := rfl
@[simp] theorem neg_z (u : DayJamesCyl) : (-u).z = -u.z := rfl
@[simp] theorem sub_x (u v : DayJamesCyl) : (u - v).x = u.x - v.x := rfl
@[simp] theorem sub_y (u v : DayJamesCyl) : (u - v).y = u.y - v.y := rfl
@[simp] theorem sub_z (u v : DayJamesCyl) : (u - v).z = u.z - v.z := rfl
@[simp] theorem smul_x (c : ℝ) (u : DayJamesCyl) : (c • u).x = c * u.x := rfl
@[simp] theorem smul_y (c : ℝ) (u : DayJamesCyl) : (c • u).y = c * u.y := rfl
@[simp] theorem smul_z (c : ℝ) (u : DayJamesCyl) : (c • u).z = c * u.z := rfl

/-- The Day--James cylinder norm `‖v‖ = max |v.x| (dayJamesTwoNorm v.y v.z)`. -/
noncomputable instance instNorm : Norm DayJamesCyl where
  norm v := max |v.x| (dayJamesTwoNorm v.y v.z)

/-- Normed space core axioms for `DayJamesCyl`. -/
theorem normCore : NormedSpace.Core ℝ DayJamesCyl where
  norm_nonneg v := le_max_of_le_left (abs_nonneg v.x)
  norm_smul c v := by
    change max |c * v.x| (dayJamesTwoNorm (c * v.y) (c * v.z)) =
      |c| * max |v.x| (dayJamesTwoNorm v.y v.z)
    rw [abs_mul, dayJamesTwoNorm_smul, mul_max_of_nonneg _ _ (abs_nonneg c)]
  norm_triangle u v := by
    change max |u.x + v.x| (dayJamesTwoNorm (u.y + v.y) (u.z + v.z)) ≤
      max |u.x| (dayJamesTwoNorm u.y u.z) + max |v.x| (dayJamesTwoNorm v.y v.z)
    refine max_le ?_ ?_
    · exact (abs_add_le u.x v.x).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (dayJamesTwoNorm_add_le u.y u.z v.y v.z).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _))
  norm_eq_zero_iff v := by
    change max |v.x| (dayJamesTwoNorm v.y v.z) = 0 ↔ v = 0
    constructor
    · intro h
      have hx0 : |v.x| = 0 := le_antisymm ((le_max_left _ _).trans h.le) (abs_nonneg v.x)
      have hyz0 : dayJamesTwoNorm v.y v.z = 0 :=
        le_antisymm ((le_max_right _ _).trans h.le) (dayJamesTwoNorm_nonneg v.y v.z)
      obtain ⟨hy, hz⟩ := dayJamesTwoNorm_eq_zero_iff.mp hyz0
      ext
      · exact abs_eq_zero.mp hx0
      · exact hy
      · exact hz
    · rintro rfl
      simp [dayJamesTwoNorm]

/-- Normed additive commutative group instance on `DayJamesCyl`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup DayJamesCyl :=
  NormedAddCommGroup.ofCore normCore

/-- Real normed space instance on `DayJamesCyl`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ DayJamesCyl :=
  NormedSpace.ofCore normCore

/-- Coordinate linear equivalence `DayJamesCyl ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
@[expose] def toFinThreeLinearEquiv : DayJamesCyl ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v.x, v.y, v.z]
  invFun f := ⟨f 0, f 1, f 2⟩
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' c u := by ext i; fin_cases i <;> rfl
  left_inv u := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl

/-- `DayJamesCyl` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalReal : FiniteDimensional ℝ DayJamesCyl :=
  toFinThreeLinearEquiv.symm.finiteDimensional

/-- `DayJamesCyl` is nontrivial. -/
instance instNontrivial : Nontrivial DayJamesCyl :=
  ⟨⟨⟨1, 0, 0⟩, 0, fun h ↦ by simpa using congrArg DayJamesCyl.x h⟩⟩

end DayJamesCyl

/-- Explicit norm formula for `DayJamesCyl`. -/
theorem dayJamesCyl_norm_eq (v : DayJamesCyl) :
    ‖v‖ = max |v.x| (dayJamesTwoNorm v.y v.z) :=
  rfl

/-- Evaluation witness for the closed-form sign formula in `Manuscript.tex` lines 599–600: with
`σ = sgn(y * z)`, at `(0, 0, 1)` we have `σ = 0` and the expression evaluates to `2` rather than
the intended Day--James norm value `1`. -/
theorem erratum_dayJames_sigma_formula_at_zero_zero_one :
    let x : ℝ := 0
    let y : ℝ := 0
    let z : ℝ := 1
    let σ : ℝ := Real.sign (y * z)
    max |x| ((1 / 2 : ℝ) * Real.sqrt (y ^ 2 + z ^ 2) * (2 - σ) * (1 + σ) +
      (1 / 2 : ℝ) * max |y| |z| * (2 + σ) * (1 - σ)) = 2 := by
  dsimp only
  norm_num [Real.sign_zero]

/-! ### Extreme points and non-polyhedrality of `DayJamesCyl` -/

private lemma norm_dayJamesCyl_le_one_iff {v : DayJamesCyl} :
    ‖v‖ ≤ 1 ↔ |v.x| ≤ 1 ∧ dayJamesTwoNorm v.y v.z ≤ 1 := by
  rw [dayJamesCyl_norm_eq, max_le_iff]

/-- Every point `(1, a, b)` on the first- and third-quadrant unit circular arc (`a ^ 2 + b ^ 2 = 1`
and `0 ≤ a * b`) is an extreme point of the closed unit ball of `DayJamesCyl`. -/
theorem arc_subset_extremePoints_dayJamesCyl :
    {v : DayJamesCyl | v.x = 1 ∧ v.y ^ 2 + v.z ^ 2 = 1 ∧ 0 ≤ v.y * v.z} ⊆
      (Metric.closedBall (0 : DayJamesCyl) 1).extremePoints ℝ := by
  rintro ⟨vx, vy, vz⟩ ⟨rfl, hsq, hmul⟩
  have hnorm : ‖(⟨1, vy, vz⟩ : DayJamesCyl)‖ = 1 := by
    rw [dayJamesCyl_norm_eq, dayJamesTwoNorm_of_nonneg hmul, hsq]
    norm_num
  refine mem_extremePoints_iff_left.mpr ⟨mem_closedBall_zero_iff.mpr hnorm.le,
    fun u hu w hw ⟨s, t, hs, ht, hst, hcomb⟩ ↦ ?_⟩
  obtain ⟨hux, huyz⟩ := norm_dayJamesCyl_le_one_iff.mp (mem_closedBall_zero_iff.mp hu)
  obtain ⟨hwx, hwyz⟩ := norm_dayJamesCyl_le_one_iff.mp (mem_closedBall_zero_iff.mp hw)
  have hcx : s * u.x + t * w.x = 1 := by
    simpa using congrArg DayJamesCyl.x hcomb
  have hcy : s * u.y + t * w.y = vy := by
    simpa using congrArg DayJamesCyl.y hcomb
  have hcz : s * u.z + t * w.z = vz := by
    simpa using congrArg DayJamesCyl.z hcomb
  have hux1 : u.x = 1 := by
    have hu1 : u.x ≤ 1 := (abs_le.mp hux).2
    have hw1 : w.x ≤ 1 := (abs_le.mp hwx).2
    have h1 : 0 ≤ s * (1 - u.x) := mul_nonneg hs.le (sub_nonneg.mpr hu1)
    have h2 : 0 ≤ t * (1 - w.x) := mul_nonneg ht.le (sub_nonneg.mpr hw1)
    have h0 : s * (1 - u.x) + t * (1 - w.x) = 0 := by linear_combination -hcx + hst
    have hsu : 1 - u.x = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hs.ne'
    linarith
  have hsign : (0 ≤ vy ∧ 0 ≤ vz) ∨ (vy ≤ 0 ∧ vz ≤ 0) := by
    rcases le_or_gt 0 vy with hvy | hvy
    · by_cases hvy0 : vy = 0
      · rcases le_or_gt 0 vz with hvz | hvz
        · left; exact ⟨hvy, hvz⟩
        · right; exact ⟨hvy0.le, hvz.le⟩
      · left; exact ⟨hvy, by nlinarith only [hmul, lt_of_le_of_ne hvy (Ne.symm hvy0)]⟩
    · right; exact ⟨hvy.le, by nlinarith only [hmul, hvy]⟩
  have hpair : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 = 1 →
      ∀ {p q : ℝ × ℝ}, dayJamesTwoNorm p.1 p.2 ≤ 1 → dayJamesTwoNorm q.1 q.2 ≤ 1 →
        s * p.1 + t * q.1 = a → s * p.2 + t * q.2 = b → p.1 = a ∧ p.2 = b := by
    intro a b ha hb hab p q hp hq hpq1 hpq2
    have hpa_le : a * p.1 + b * p.2 ≤ 1 :=
      (le_abs_self _).trans ((dayJamesTwoNorm_le_iff.mp hp).2 a b ha hb hab)
    have hqa_le : a * q.1 + b * q.2 ≤ 1 :=
      (le_abs_self _).trans ((dayJamesTwoNorm_le_iff.mp hq).2 a b ha hb hab)
    have hlin : s * (a * p.1 + b * p.2) + t * (a * q.1 + b * q.2) = 1 := by
      calc s * (a * p.1 + b * p.2) + t * (a * q.1 + b * q.2)
          = a * (s * p.1 + t * q.1) + b * (s * p.2 + t * q.2) := by ring
        _ = a * a + b * b := by rw [hpq1, hpq2]
        _ = 1 := by linarith only [hab]
    have hpa : a * p.1 + b * p.2 = 1 := by
      have h1 : 0 ≤ s * (1 - (a * p.1 + b * p.2)) := mul_nonneg hs.le (sub_nonneg.mpr hpa_le)
      have h2 : 0 ≤ t * (1 - (a * q.1 + b * q.2)) := mul_nonneg ht.le (sub_nonneg.mpr hqa_le)
      have h0 : s * (1 - (a * p.1 + b * p.2)) + t * (1 - (a * q.1 + b * q.2)) = 0 := by
        linear_combination -hlin + hst
      have hsub0 : 1 - (a * p.1 + b * p.2) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hs.ne'
      linarith
    have hqa : a * q.1 + b * q.2 = 1 := by
      have h1 : 0 ≤ s * (1 - (a * p.1 + b * p.2)) := mul_nonneg hs.le (sub_nonneg.mpr hpa_le)
      have h2 : 0 ≤ t * (1 - (a * q.1 + b * q.2)) := mul_nonneg ht.le (sub_nonneg.mpr hqa_le)
      have h0 : s * (1 - (a * p.1 + b * p.2)) + t * (1 - (a * q.1 + b * q.2)) = 0 := by
        linear_combination -hlin + hst
      have hsub0 : 1 - (a * q.1 + b * q.2) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ht.ne'
      linarith
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by nlinarith only [hab, ha0, hb]
      subst ha0; subst hb1
      have hp2 : p.2 = 1 := by linarith only [hpa]
      have hq2 : q.2 = 1 := by linarith only [hqa]
      have hp1_nonpos : p.1 ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have hmul_p : 0 ≤ p.1 * p.2 := by rw [hp2, mul_one]; exact hgt.le
        rw [dayJamesTwoNorm_of_nonneg hmul_p] at hp
        have hsq_p : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by
          have hrt := Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)
          nlinarith only [hp, hrt, Real.sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2)]
        have hp1_sq : p.1 ^ 2 ≤ 0 := by
          have : p.2 ^ 2 = 1 := by rw [hp2]; norm_num
          linarith only [hsq_p, this]
        nlinarith only [hp1_sq, hgt]
      have hq1_nonpos : q.1 ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have hmul_q : 0 ≤ q.1 * q.2 := by rw [hq2, mul_one]; exact hgt.le
        rw [dayJamesTwoNorm_of_nonneg hmul_q] at hq
        have hsq_q : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := by
          have hrt := Real.sq_sqrt (by positivity : 0 ≤ q.1 ^ 2 + q.2 ^ 2)
          nlinarith only [hq, hrt, Real.sqrt_nonneg (q.1 ^ 2 + q.2 ^ 2)]
        have hq1_sq : q.1 ^ 2 ≤ 0 := by
          have : q.2 ^ 2 = 1 := by rw [hq2]; norm_num
          linarith only [hsq_q, this]
        nlinarith only [hq1_sq, hgt]
      have h1 : 0 ≤ s * (-p.1) := mul_nonneg hs.le (neg_nonneg.mpr hp1_nonpos)
      have h2 : 0 ≤ t * (-q.1) := mul_nonneg ht.le (neg_nonneg.mpr hq1_nonpos)
      have h0 : s * (-p.1) + t * (-q.1) = 0 := by linear_combination -hpq1
      have hp1_neg0 : -p.1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hs.ne'
      exact ⟨by linarith, hp2⟩
    · by_cases hb0 : b = 0
      · have ha1 : a = 1 := by nlinarith only [hab, hb0, ha]
        subst hb0; subst ha1
        have hp1 : p.1 = 1 := by linarith only [hpa]
        have hq1 : q.1 = 1 := by linarith only [hqa]
        have hp2_nonpos : p.2 ≤ 0 := by
          by_contra hgt
          push Not at hgt
          have hmul_p : 0 ≤ p.1 * p.2 := by rw [hp1, one_mul]; exact hgt.le
          rw [dayJamesTwoNorm_of_nonneg hmul_p] at hp
          have hsq_p : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by
            have hrt := Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)
            nlinarith only [hp, hrt, Real.sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2)]
          have hp2_sq : p.2 ^ 2 ≤ 0 := by
            have : p.1 ^ 2 = 1 := by rw [hp1]; norm_num
            linarith only [hsq_p, this]
          nlinarith only [hp2_sq, hgt]
        have hq2_nonpos : q.2 ≤ 0 := by
          by_contra hgt
          push Not at hgt
          have hmul_q : 0 ≤ q.1 * q.2 := by rw [hq1, one_mul]; exact hgt.le
          rw [dayJamesTwoNorm_of_nonneg hmul_q] at hq
          have hsq_q : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := by
            have hrt := Real.sq_sqrt (by positivity : 0 ≤ q.1 ^ 2 + q.2 ^ 2)
            nlinarith only [hq, hrt, Real.sqrt_nonneg (q.1 ^ 2 + q.2 ^ 2)]
          have hq2_sq : q.2 ^ 2 ≤ 0 := by
            have : q.1 ^ 2 = 1 := by rw [hq1]; norm_num
            linarith only [hsq_q, this]
          nlinarith only [hq2_sq, hgt]
        have h1 : 0 ≤ s * (-p.2) := mul_nonneg hs.le (neg_nonneg.mpr hp2_nonpos)
        have h2 : 0 ≤ t * (-q.2) := mul_nonneg ht.le (neg_nonneg.mpr hq2_nonpos)
        have h0 : s * (-p.2) + t * (-q.2) = 0 := by linear_combination -hpq2
        have hp2_neg0 : -p.2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hs.ne'
        exact ⟨hp1, by linarith⟩
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have ha_lt : a < 1 := by nlinarith only [hb_pos, ha, hab]
        have hb_lt : b < 1 := by nlinarith only [ha_pos, hb, hab]
        have hp1_le : p.1 ≤ 1 := (abs_le.mp ((abs_left_le_dayJamesTwoNorm p.1 p.2).trans hp)).2
        have hp2_le : p.2 ≤ 1 := (abs_le.mp ((abs_right_le_dayJamesTwoNorm p.1 p.2).trans hp)).2
        have hp1_pos : 0 < p.1 := by
          by_contra hle; push Not at hle
          have hbp : b * p.2 ≤ b := by nlinarith only [hb_pos, hp2_le]
          have hap : a * p.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha_pos.le hle
          linarith only [hpa, hbp, hap, hb_lt]
        have hp2_pos : 0 < p.2 := by
          by_contra hle; push Not at hle
          have hap : a * p.1 ≤ a := by nlinarith only [ha_pos, hp1_le]
          have hbp : b * p.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb_pos.le hle
          linarith only [hpa, hap, hbp, ha_lt]
        rw [dayJamesTwoNorm_of_nonneg (mul_nonneg hp1_pos.le hp2_pos.le)] at hp
        have hsq_p : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by
          have hrt := Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)
          nlinarith only [hp, hrt, Real.sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2)]
        have hdiff : (p.1 - a) ^ 2 + (p.2 - b) ^ 2 ≤ 0 := by
          calc (p.1 - a) ^ 2 + (p.2 - b) ^ 2
              = (p.1 ^ 2 + p.2 ^ 2) - 2 * (a * p.1 + b * p.2) + (a ^ 2 + b ^ 2) := by ring
            _ ≤ 1 - 2 * 1 + 1 := by linarith only [hsq_p, hpa, hab]
            _ = 0 := by norm_num
        have h1 : (p.1 - a) ^ 2 = 0 := by
          linarith only [hdiff, sq_nonneg (p.1 - a), sq_nonneg (p.2 - b)]
        have h2 : (p.2 - b) ^ 2 = 0 := by
          linarith only [hdiff, sq_nonneg (p.1 - a), sq_nonneg (p.2 - b)]
        exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  rcases hsign with ⟨hvy, hvz⟩ | ⟨hvy, hvz⟩
  · obtain ⟨huy, huz⟩ := hpair hvy hvz hsq (p := (u.y, u.z)) (q := (w.y, w.z)) huyz hwyz hcy hcz
    ext
    · exact hux1
    · exact huy
    · exact huz
  · have huyz' : dayJamesTwoNorm (-u.y) (-u.z) ≤ 1 := by
      have hsm := dayJamesTwoNorm_smul (-1) u.y u.z
      simp only [abs_neg, abs_one, one_mul, neg_one_mul] at hsm
      rw [hsm]; exact huyz
    have hwyz' : dayJamesTwoNorm (-w.y) (-w.z) ≤ 1 := by
      have hsm := dayJamesTwoNorm_smul (-1) w.y w.z
      simp only [abs_neg, abs_one, one_mul, neg_one_mul] at hsm
      rw [hsm]; exact hwyz
    obtain ⟨huy, huz⟩ := hpair (neg_nonneg.mpr hvy) (neg_nonneg.mpr hvz) (by nlinarith)
      (p := (-u.y, -u.z)) (q := (-w.y, -w.z)) huyz' hwyz' (by linarith) (by linarith)
    ext
    · exact hux1
    · linarith
    · linarith

/-- The Day--James cylinder space `DayJamesCyl` is not polyhedral. -/
theorem not_isPolyhedral_dayJamesCyl : ¬ NormedSpace.IsPolyhedral DayJamesCyl := by
  rw [NormedSpace.isPolyhedral_iff]
  let γ : Set.Icc (0 : ℝ) 1 → DayJamesCyl :=
    fun t ↦ ⟨1, t.1, Real.sqrt (1 - t.1 ^ 2)⟩
  have hmem : ∀ t : Set.Icc (0 : ℝ) 1,
      γ t ∈ (Metric.closedBall (0 : DayJamesCyl) 1).extremePoints ℝ := fun t ↦ by
    apply arc_subset_extremePoints_dayJamesCyl
    have h1 : 0 ≤ 1 - t.1 ^ 2 := by nlinarith [t.2.1, t.2.2]
    refine ⟨rfl, ?_, mul_nonneg t.2.1 (Real.sqrt_nonneg _)⟩
    dsimp [γ]
    rw [Real.sq_sqrt h1]
    ring
  have hinj : Function.Injective γ := fun t₁ t₂ h ↦ Subtype.ext (congrArg DayJamesCyl.y h)
  have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
  have : Infinite (Set.Icc (0 : ℝ) 1) := Set.infinite_coe_iff.mpr hinf
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-! ### The two-dimensional polyhedral subspace `Y = {(x, 0, z)}` -/

/-- The two-dimensional subspace `Y = {(x, 0, z) : x, z ∈ ℝ}` of `DayJamesCyl`. -/
@[expose] def dayJamesSubspaceYZero : Submodule ℝ DayJamesCyl where
  carrier := {v : DayJamesCyl | v.y = 0}
  add_mem' := fun {u v} hu hv ↦ by change u.y + v.y = 0; rw [hu, hv, add_zero]
  zero_mem' := rfl
  smul_mem' := fun c {u} hu ↦ by change c * u.y = 0; rw [hu, mul_zero]

@[simp]
theorem mem_dayJamesSubspaceYZero_iff {v : DayJamesCyl} :
    v ∈ dayJamesSubspaceYZero ↔ v.y = 0 :=
  Iff.rfl

/-- Linear isometric equivalence between `dayJamesSubspaceYZero` and `(ℝ × ℝ, ‖·‖_∞)`. -/
@[expose] noncomputable def dayJamesSubspaceYZeroEquiv : dayJamesSubspaceYZero ≃ₗᵢ[ℝ] (ℝ × ℝ) where
  toFun v := (v.1.x, v.1.z)
  invFun p := ⟨⟨p.1, 0, p.2⟩, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    apply Subtype.ext
    ext
    · rfl
    · exact v.2.symm
    · rfl
  right_inv _ := rfl
  norm_map' v := by
    change max |v.1.x| |v.1.z| = max |v.1.x| (dayJamesTwoNorm v.1.y v.1.z)
    have hy : v.1.y = 0 := v.2
    rw [hy, dayJamesTwoNorm_of_nonpos (by simp)]
    simp

/-- The closed unit ball of `dayJamesSubspaceYZero` has exactly the four extreme points
`{±(1, 0, 1), ±(1, 0, -1)}`. -/
theorem extremePoints_closedBall_dayJamesSubspaceYZero :
    (Metric.closedBall (0 : dayJamesSubspaceYZero) 1).extremePoints ℝ =
      {⟨⟨1, 0, 1⟩, rfl⟩, ⟨⟨1, 0, -1⟩, rfl⟩, ⟨⟨-1, 0, 1⟩, rfl⟩, ⟨⟨-1, 0, -1⟩, rfl⟩} := by
  let e := dayJamesSubspaceYZeroEquiv
  have hball : e '' Metric.closedBall (0 : dayJamesSubspaceYZero) 1 =
      Metric.closedBall (0 : ℝ × ℝ) 1 := by
    ext p
    exact ⟨by rintro ⟨v, hv, rfl⟩; simpa [e.norm_map] using hv,
      fun hp ↦ ⟨e.symm p, by simpa [e.symm.norm_map] using hp, e.apply_symm_apply p⟩⟩
  have himg : e '' (Metric.closedBall (0 : dayJamesSubspaceYZero) 1).extremePoints ℝ =
      (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ := by
    simpa [hball] using image_extremePoints e.toLinearEquiv
      (Metric.closedBall (0 : dayJamesSubspaceYZero) 1)
  ext v
  have hmem : v ∈ (Metric.closedBall (0 : dayJamesSubspaceYZero) 1).extremePoints ℝ ↔
      e v ∈ (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ := by
    rw [← himg]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, by rintro ⟨w, hw, hwe⟩; rwa [← e.injective hwe]⟩
  rw [hmem, NormedSpace.extremePoints_closedBall_prod_real]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e, dayJamesSubspaceYZeroEquiv,
    LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk.injEq, Subtype.ext_iff, DayJamesCyl.ext_iff]
  have hv : v.1.y = 0 := v.2
  simp [hv]

/-- The subspace `Y = {(x, 0, z)}` is polyhedral. -/
theorem isPolyhedral_dayJamesSubspaceYZero : NormedSpace.IsPolyhedral dayJamesSubspaceYZero :=
  dayJamesSubspaceYZeroEquiv.isPolyhedral_iff.mpr NormedSpace.isPolyhedral_prod_real

/-- The test unit vector `(1, 0, 1) ∈ Y`. -/
@[expose] def dayJamesTestVec : dayJamesSubspaceYZero :=
  ⟨⟨1, 0, 1⟩, rfl⟩

/-- `(1, 0, 1)` is an extreme point of the closed unit ball of `Y`. -/
theorem dayJamesTestVec_mem_extremePoints_subspace :
    dayJamesTestVec ∈ (Metric.closedBall (0 : dayJamesSubspaceYZero) 1).extremePoints ℝ := by
  rw [extremePoints_closedBall_dayJamesSubspaceYZero]
  simp [dayJamesTestVec]

/-- `(1, 0, 1)` is also an extreme point of the closed unit ball of the ambient space
`DayJamesCyl`. -/
theorem dayJamesTestVec_coe_mem_extremePoints_ambient :
    (dayJamesTestVec : DayJamesCyl) ∈ (Metric.closedBall (0 : DayJamesCyl) 1).extremePoints ℝ := by
  apply arc_subset_extremePoints_dayJamesCyl
  simp [dayJamesTestVec]

/-! ### Smooth functional on `Y` and its unique, non-smooth Hahn--Banach extension -/

private lemma norm_dayJamesSubspaceYZero (v : dayJamesSubspaceYZero) :
    ‖v‖ = max |v.1.x| |v.1.z| := by
  simpa [dayJamesSubspaceYZeroEquiv] using (dayJamesSubspaceYZeroEquiv.norm_map v).symm

/-- The smooth unit functional `f(x, 0, z) = (x + z) / 2` on `Y = {(x, 0, z)}`. -/
@[expose] noncomputable def dayJamesSmoothFun : StrongDual ℝ dayJamesSubspaceYZero :=
  LinearMap.mkContinuous
    ({ toFun := fun v : dayJamesSubspaceYZero ↦ (v.1.x + v.1.z) / 2
       map_add' := fun u v ↦ by change ((u.1.x + v.1.x) + (u.1.z + v.1.z)) / 2 = _; ring
       map_smul' := fun c u ↦ by change (c * u.1.x + c * u.1.z) / 2 = _; simp; ring } :
      dayJamesSubspaceYZero →ₗ[ℝ] ℝ)
    1
    (fun v ↦ by
      rw [one_mul, norm_dayJamesSubspaceYZero, Real.norm_eq_abs]
      change |(v.1.x + v.1.z) / 2| ≤ max |v.1.x| |v.1.z|
      rw [abs_div, abs_two]
      have h1 : |v.1.x + v.1.z| ≤ |v.1.x| + |v.1.z| := abs_add_le _ _
      linarith [le_max_left |v.1.x| |v.1.z|, le_max_right |v.1.x| |v.1.z|])

@[simp]
theorem dayJamesSmoothFun_apply (v : dayJamesSubspaceYZero) :
    dayJamesSmoothFun v = (v.1.x + v.1.z) / 2 :=
  rfl

/-- The functional `dayJamesSmoothFun` has operator norm `1`. -/
theorem norm_dayJamesSmoothFun : ‖dayJamesSmoothFun‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, dayJamesSmoothFun_apply, norm_dayJamesSubspaceYZero, Real.norm_eq_abs, abs_div,
      abs_two]
    have h1 : |v.1.x + v.1.z| ≤ |v.1.x| + |v.1.z| := abs_add_le _ _
    linarith [le_max_left |v.1.x| |v.1.z|, le_max_right |v.1.x| |v.1.z|]
  · have hop := dayJamesSmoothFun.le_opNorm dayJamesTestVec
    have htv : ‖dayJamesTestVec‖ = 1 := by
      rw [norm_dayJamesSubspaceYZero]; norm_num [dayJamesTestVec]
    have hval : dayJamesSmoothFun dayJamesTestVec = 1 := by
      simp [dayJamesTestVec]
    rw [htv, mul_one, hval, Real.norm_eq_abs, abs_one] at hop
    exact hop

/-- `dayJamesSmoothFun` attains its absolute norm uniquely at `(1, 0, 1)`. -/
theorem absNormAttainmentSet_dayJamesSmoothFun :
    dayJamesSmoothFun.absNormAttainmentSet = {dayJamesTestVec} := by
  ext v
  simp only [StrongDual.mem_absNormAttainmentSet_iff, norm_dayJamesSmoothFun,
    dayJamesSmoothFun_apply, norm_dayJamesSubspaceYZero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hmax, hsum⟩
    have hx : |v.1.x| ≤ 1 := (le_max_left _ _).trans hmax.le
    have hz : |v.1.z| ≤ 1 := (le_max_right _ _).trans hmax.le
    have hx1 : v.1.x = 1 := by linarith [(abs_le.mp hx).2, (abs_le.mp hz).2]
    have hz1 : v.1.z = 1 := by linarith [(abs_le.mp hx).2, (abs_le.mp hz).2]
    apply Subtype.ext
    ext
    · exact hx1
    · exact v.2
    · exact hz1
  · rintro rfl
    norm_num [dayJamesTestVec]

/-- `dayJamesSmoothFun` is a smooth point of the dual unit sphere of `Y`. -/
theorem dayJamesSmoothFun_mem_smoothPoints :
    dayJamesSmoothFun ∈ NormedSpace.smoothPoints (StrongDual ℝ dayJamesSubspaceYZero) := by
  rw [NormedSpace.mem_smoothPoints_strongDual_iff]
  refine ⟨norm_dayJamesSmoothFun, dayJamesTestVec, ?_, absNormAttainmentSet_dayJamesSmoothFun⟩
  rw [mem_sphere_zero_iff_norm, norm_dayJamesSubspaceYZero]
  norm_num [dayJamesTestVec]

/-- The linear functional `f̃(x, y, z) = (x + z) / 2` on `DayJamesCyl`. -/
@[expose] noncomputable def dayJamesUniqueExt : StrongDual ℝ DayJamesCyl :=
  LinearMap.mkContinuous
    ({ toFun := fun v : DayJamesCyl ↦ (v.x + v.z) / 2
       map_add' := fun u v ↦ by change ((u.x + v.x) + (u.z + v.z)) / 2 = _; ring
       map_smul' := fun c u ↦ by change (c * u.x + c * u.z) / 2 = _; simp; ring } :
      DayJamesCyl →ₗ[ℝ] ℝ)
    1
    (fun v ↦ by
      rw [one_mul, dayJamesCyl_norm_eq, Real.norm_eq_abs]
      change |(v.x + v.z) / 2| ≤ max |v.x| (dayJamesTwoNorm v.y v.z)
      rw [abs_div, abs_two]
      have h1 : |v.x + v.z| ≤ |v.x| + |v.z| := abs_add_le _ _
      have hz : |v.z| ≤ dayJamesTwoNorm v.y v.z := abs_right_le_dayJamesTwoNorm v.y v.z
      linarith [le_max_left |v.x| (dayJamesTwoNorm v.y v.z),
        le_max_right |v.x| (dayJamesTwoNorm v.y v.z)])

@[simp]
theorem dayJamesUniqueExt_apply (v : DayJamesCyl) :
    dayJamesUniqueExt v = (v.x + v.z) / 2 :=
  rfl

/-- `dayJamesUniqueExt` restricts to `dayJamesSmoothFun` on `Y`. -/
theorem dayJamesUniqueExt_comp_subtypeL :
    dayJamesUniqueExt.comp dayJamesSubspaceYZero.subtypeL = dayJamesSmoothFun := by
  ext v
  rfl

/-- `dayJamesUniqueExt` has operator norm `1`. -/
theorem norm_dayJamesUniqueExt : ‖dayJamesUniqueExt‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, dayJamesUniqueExt_apply, dayJamesCyl_norm_eq, Real.norm_eq_abs, abs_div,
      abs_two]
    have h1 : |v.x + v.z| ≤ |v.x| + |v.z| := abs_add_le _ _
    have hz : |v.z| ≤ dayJamesTwoNorm v.y v.z := abs_right_le_dayJamesTwoNorm v.y v.z
    linarith [le_max_left |v.x| (dayJamesTwoNorm v.y v.z),
      le_max_right |v.x| (dayJamesTwoNorm v.y v.z)]
  · have hop := dayJamesUniqueExt.le_opNorm (dayJamesTestVec : DayJamesCyl)
    have htv : ‖(dayJamesTestVec : DayJamesCyl)‖ = 1 := by
      rw [dayJamesCyl_norm_eq, dayJamesTwoNorm_of_nonpos (by simp [dayJamesTestVec])]
      norm_num [dayJamesTestVec]
    have hval : dayJamesUniqueExt (dayJamesTestVec : DayJamesCyl) = 1 := by
      simp [dayJamesTestVec]
    rw [htv, mul_one, hval, Real.norm_eq_abs, abs_one] at hop
    exact hop

/-- `dayJamesUniqueExt` is the unique Hahn--Banach extension of `dayJamesSmoothFun` to
`DayJamesCyl`. -/
theorem eq_dayJamesUniqueExt_of_hahnBanach {g : StrongDual ℝ DayJamesCyl}
    (hcomp : g.comp dayJamesSubspaceYZero.subtypeL = dayJamesSmoothFun)
    (hnorm : ‖g‖ = 1) : g = dayJamesUniqueExt := by
  have hg_sub : ∀ v : dayJamesSubspaceYZero, g v = (v.1.x + v.1.z) / 2 := fun v ↦ by
    have h := congrArg (fun l : StrongDual ℝ dayJamesSubspaceYZero ↦ l v) hcomp
    simpa [ContinuousLinearMap.comp_apply] using h
  set c : ℝ := g ⟨0, 1, 0⟩
  have hg_eval : ∀ v : DayJamesCyl, g v = (v.x + v.z) / 2 + c * v.y := fun v ↦ by
    have hv_decomp : v = (⟨⟨v.x, 0, v.z⟩, rfl⟩ : dayJamesSubspaceYZero).1 +
        v.y • (⟨0, 1, 0⟩ : DayJamesCyl) := by
      ext <;> simp
    conv_lhs => rw [hv_decomp]
    rw [map_add, map_smul, smul_eq_mul, hg_sub ⟨⟨v.x, 0, v.z⟩, rfl⟩]
    dsimp [c]
    ring
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
    · exfalso
      let w : DayJamesCyl := ⟨1, -1, 1⟩
      have hw_norm : ‖w‖ = 1 := by
        rw [dayJamesCyl_norm_eq, dayJamesTwoNorm_of_nonpos (by norm_num [w])]
        norm_num [w]
      have hle : g w ≤ 1 := (Real.le_norm_self _).trans <| by
        simpa [hnorm, hw_norm] using g.le_opNorm w
      have hval : g w = 1 - c := by rw [hg_eval]; norm_num [w]; ring
      linarith
    · exact hc_zero
    · exfalso
      set y₀ : ℝ := 2 * c / (1 + 4 * c ^ 2)
      have hden_pos : 0 < 1 + 4 * c ^ 2 := by positivity
      have hy₀_pos : 0 < y₀ := div_pos (by positivity) hden_pos
      have hy₀_lt_one : y₀ < 1 := by
        rw [div_lt_one hden_pos]
        nlinarith [sq_nonneg (2 * c - 1)]
      have hsub_pos : 0 < 1 - y₀ ^ 2 := by nlinarith
      set z₀ : ℝ := Real.sqrt (1 - y₀ ^ 2)
      have hz₀_pos : 0 < z₀ := Real.sqrt_pos.mpr hsub_pos
      have hyz_sq : y₀ ^ 2 + z₀ ^ 2 = 1 := by
        dsimp [z₀]; rw [Real.sq_sqrt hsub_pos.le]; ring
      let w : DayJamesCyl := ⟨1, y₀, z₀⟩
      have hw_norm : ‖w‖ = 1 := by
        rw [dayJamesCyl_norm_eq, dayJamesTwoNorm_of_nonneg (mul_nonneg hy₀_pos.le hz₀_pos.le),
          hyz_sq]
        norm_num
      have hle : g w ≤ 1 := (Real.le_norm_self _).trans <| by
        simpa [hnorm, hw_norm] using g.le_opNorm w
      have hgt : 1 < g w := by
        rw [hg_eval]
        dsimp [w]
        have hhalf : (1 : ℝ) / 2 < z₀ / 2 + c * y₀ := by
          by_contra hnot
          push Not at hnot
          have h1 : z₀ ≤ 1 - 2 * c * y₀ := by linarith
          have h2 : z₀ ^ 2 ≤ (1 - 2 * c * y₀) ^ 2 := by nlinarith
          have h3 : (1 + 4 * c ^ 2) * y₀ ^ 2 - 4 * c * y₀ ≥ 0 := by nlinarith [hyz_sq]
          have h4 : (1 + 4 * c ^ 2) * y₀ = 2 * c := by
            dsimp [y₀]
            field_simp [hden_pos.ne']
          have h5 : (1 + 4 * c ^ 2) * y₀ ^ 2 - 4 * c * y₀ = -2 * c * y₀ := by
            nlinarith [h4]
          nlinarith
        linarith
      linarith
  ext v
  rw [hg_eval, hc0, zero_mul, add_zero, dayJamesUniqueExt_apply]

/-- The entire segment `{(1, α, 1) : α ∈ [-1, 0]}` lies inside the absolute norm-attainment set of
`dayJamesUniqueExt`. -/
theorem segment_subset_absNormAttainmentSet_dayJamesUniqueExt :
    {v : DayJamesCyl | ∃ α ∈ Set.Icc (-1 : ℝ) 0, v = ⟨1, α, 1⟩} ⊆
      dayJamesUniqueExt.absNormAttainmentSet := by
  rintro _ ⟨α, hα, rfl⟩
  rw [StrongDual.mem_absNormAttainmentSet_iff, norm_dayJamesUniqueExt, dayJamesCyl_norm_eq,
    dayJamesTwoNorm_of_nonpos (by linarith [hα.2]), dayJamesUniqueExt_apply]
  refine ⟨?_, by norm_num⟩
  have habs : |α| ≤ 1 := abs_le.mpr ⟨hα.1, by linarith [hα.2]⟩
  simp [max_eq_right habs]

/-- `dayJamesUniqueExt` is not a smooth point of the dual unit sphere of `DayJamesCyl`. -/
theorem dayJamesUniqueExt_notMem_smoothPoints :
    dayJamesUniqueExt ∉ NormedSpace.smoothPoints (StrongDual ℝ DayJamesCyl) := by
  intro hsm
  obtain ⟨-, v₀, -, huniq⟩ := NormedSpace.mem_smoothPoints_strongDual_iff.mp hsm
  have h0 : (⟨1, 0, 1⟩ : DayJamesCyl) ∈ dayJamesUniqueExt.absNormAttainmentSet :=
    segment_subset_absNormAttainmentSet_dayJamesUniqueExt
      ⟨0, ⟨by norm_num, le_rfl⟩, rfl⟩
  have h1 : (⟨1, -1, 1⟩ : DayJamesCyl) ∈ dayJamesUniqueExt.absNormAttainmentSet :=
    segment_subset_absNormAttainmentSet_dayJamesUniqueExt
      ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩
  rw [huniq, Set.mem_singleton_iff] at h0 h1
  have heq : (⟨1, 0, 1⟩ : DayJamesCyl) = ⟨1, -1, 1⟩ := h0.trans h1.symm
  have hy := congrArg DayJamesCyl.y heq
  norm_num at hy

/-- Counterexample in a non-polyhedral space (`Manuscript.tex` `\label{nonexample: nonpolyhedral}`
and final remark): `DayJamesCyl` is non-polyhedral, its two-dimensional subspace
`dayJamesSubspaceYZero` is polyhedral, `dayJamesSmoothFun` is a smooth unit functional on
`dayJamesSubspaceYZero` attaining its absolute norm at
`dayJamesTestVec ∈ ext(B_Y) ∩ ext(B_X)`, yet `dayJamesSmoothFun` admits no smooth
Hahn--Banach extension to `DayJamesCyl`. -/
theorem example_nonexample_nonpolyhedral :
    ¬ NormedSpace.IsPolyhedral DayJamesCyl ∧
      NormedSpace.IsPolyhedral dayJamesSubspaceYZero ∧
      dayJamesSmoothFun ∈ NormedSpace.smoothPoints (StrongDual ℝ dayJamesSubspaceYZero) ∧
      dayJamesTestVec ∈ dayJamesSmoothFun.absNormAttainmentSet ∧
      dayJamesTestVec ∈ (Metric.closedBall (0 : dayJamesSubspaceYZero) 1).extremePoints ℝ ∧
      (dayJamesTestVec : DayJamesCyl) ∈
        (Metric.closedBall (0 : DayJamesCyl) 1).extremePoints ℝ ∧
      ¬ ∃ g ∈ NormedSpace.smoothPoints (StrongDual ℝ DayJamesCyl),
          g.comp dayJamesSubspaceYZero.subtypeL = dayJamesSmoothFun ∧
            ‖g‖ = ‖dayJamesSmoothFun‖ := by
  refine ⟨not_isPolyhedral_dayJamesCyl, isPolyhedral_dayJamesSubspaceYZero,
    dayJamesSmoothFun_mem_smoothPoints, ?_, dayJamesTestVec_mem_extremePoints_subspace,
    dayJamesTestVec_coe_mem_extremePoints_ambient, ?_⟩
  · rw [absNormAttainmentSet_dayJamesSmoothFun]
    exact Set.mem_singleton _
  · rintro ⟨g, hg_sm, hg_comp, hg_norm⟩
    rw [norm_dayJamesSmoothFun] at hg_norm
    have hge : g = dayJamesUniqueExt := eq_dayJamesUniqueExt_of_hahnBanach hg_comp hg_norm
    exact dayJamesUniqueExt_notMem_smoothPoints (hge ▸ hg_sm)

end Papers.arxiv_2606_03701
