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

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Hexagonal Cylinder Counterexamples for Smooth Extensions and Extreme Restrictions

This module formalizes the three-dimensional polyhedral hexagonal cylinder space
`HexagonalCyl = (ℝ³, ‖·‖_k)` together with two geometric counterexamples:
1. A two-dimensional coordinate subspace `hexagonalSubspaceXZero` carrying a smooth unit functional
   `hexagonalSmoothFun` whose unique Hahn--Banach extension `hexagonalUniqueExt` to `HexagonalCyl`
   fails to be smooth.
2. An extreme unit functional `hexagonalExtremeFun` on `HexagonalCyl` whose norm-preserving
   restriction to the diagonal plane `hexagonalSubspaceDiag` fails to be extreme in the dual closed
   unit ball of the subspace.

## Main declarations

- `Papers.arxiv_2606_03701.HexagonalCyl`: three-dimensional real Banach space with the regular
  hexagonal cylinder norm (`HexagonalCyl.norm_eq_paper_formula`, `HexagonalCyl.finrank_eq_three`,
  `HexagonalCyl.extremePoints_closedBall`, `HexagonalCyl.isPolyhedral`).
- `Papers.arxiv_2606_03701.hexagonalSubspaceXZero`, `hexagonalTestVec`, `hexagonalSmoothFun`,
  `norm_hexagonalSmoothFun`, `absNormAttainmentSet_hexagonalSmoothFun`,
  `hexagonalSmoothFun_mem_smoothPoints`, `hexagonalUniqueExt`,
  `hexagonalUniqueExt_comp_subtypeL`, `norm_hexagonalUniqueExt`,
  `eq_hexagonalUniqueExt_of_hahnBanach`, `segment_subset_absNormAttainmentSet_hexagonalUniqueExt`,
  `hexagonalUniqueExt_notMem_smoothPoints`, `example_nonexample_smooth`: smooth subspace functional
  without a smooth Hahn--Banach extension.
- `Papers.arxiv_2606_03701.hexagonalExtremeFun`, `norm_hexagonalExtremeFun`,
  `absNormAttainmentSet_hexagonalExtremeFun`, `hexagonalExtremeFun_mem_extremePoints`,
  `hexagonalSubspaceDiag`, `extremePoints_closedBall_hexagonalSubspaceDiag`,
  `norm_hexagonalExtremeFun_restrict`, `hexagonalExtremeFun_restrict_notMem_extremePoints`,
  `example_norm_preserving_restriction_not_extreme`: extreme functional with a non-extreme
  norm-preserving restriction.

## Source correspondence

- Specification file: `Manuscript.tex` (`arXiv:2606.03701`).
- `\label{nonexample: smooth}`: `HexagonalCyl`, `HexagonalCyl.norm_eq_paper_formula`,
  `HexagonalCyl.finrank_eq_three`, `HexagonalCyl.isPolyhedral`, `hexagonalSubspaceXZero`,
  `hexagonalTestVec`, `hexagonalSmoothFun`, `norm_hexagonalSmoothFun`,
  `absNormAttainmentSet_hexagonalSmoothFun`, `hexagonalSmoothFun_mem_smoothPoints`,
  `hexagonalUniqueExt`, `hexagonalUniqueExt_comp_subtypeL`, `norm_hexagonalUniqueExt`,
  `eq_hexagonalUniqueExt_of_hahnBanach`, `segment_subset_absNormAttainmentSet_hexagonalUniqueExt`,
  `hexagonalUniqueExt_notMem_smoothPoints`, `example_nonexample_smooth`.
- `\label{norm pres. restr.}`: `HexagonalCyl.extremePoints_closedBall`, `hexagonalExtremeFun`,
  `norm_hexagonalExtremeFun`, `absNormAttainmentSet_hexagonalExtremeFun`,
  `hexagonalExtremeFun_mem_extremePoints`, `hexagonalSubspaceDiag`,
  `extremePoints_closedBall_hexagonalSubspaceDiag`, `norm_hexagonalExtremeFun_restrict`,
  `hexagonalExtremeFun_restrict_notMem_extremePoints`,
  `example_norm_preserving_restriction_not_extreme`.
-/

public section

open Metric Set

namespace Papers.arxiv_2606_03701

/-! ### Helper arithmetic and convexity lemmas -/

private lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
private lemma sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
private lemma abs_sqrt3_half : |Real.sqrt 3 / 2| = Real.sqrt 3 / 2 := abs_of_nonneg (by positivity)
private lemma abs_neg_sqrt3_half : |-Real.sqrt 3 / 2| = Real.sqrt 3 / 2 := by
  rw [neg_div, abs_neg, abs_sqrt3_half]

private lemma eq_of_combo_eq_of_le {a b x y c : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : x ≤ c) (hy : y ≤ c) (hcomb : a * x + b * y = c) : x = c := by
  have h1 : 0 ≤ a * (c - x) := mul_nonneg ha.le (sub_nonneg.mpr hx)
  have h2 : 0 ≤ b * (c - y) := mul_nonneg hb.le (sub_nonneg.mpr hy)
  have h0 : a * (c - x) + b * (c - y) = 0 := by
    calc a * (c - x) + b * (c - y) = (a + b) * c - (a * x + b * y) := by ring
      _ = 0 := by rw [hab, one_mul, hcomb, sub_self]
  have hcx : c - x = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha.ne'
  linarith

private lemma eq_zero_of_add_sub_mem_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {v w : E} (hv : v ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ)
    (hp : v + w ∈ Metric.closedBall (0 : E) 1) (hm : v - w ∈ Metric.closedBall (0 : E) 1) :
    w = 0 := by
  have hopen : v ∈ openSegment ℝ (v + w) (v - w) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_add, smul_sub]; module⟩
  simpa using congrArg (· - v) ((mem_extremePoints_iff_left.mp hv).2 (v + w) hp (v - w) hm hopen)

private lemma mul_le_abs_of_abs_eq_one {s t : ℝ} (hs : |s| = 1) : s * t ≤ |t| :=
  (le_abs_self _).trans <| by rw [abs_mul, hs, one_mul]

private lemma eq_of_sign_mul_eq {s u v : ℝ} (hs : |s| = 1) (h : s * u = s * v) : u = v := by
  have hsq : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  linear_combination (u - v) * hsq.symm + s * h

private lemma mem_extremePoints_of_three_lin {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E} (hv : ‖v‖ ≤ 1) (f₁ f₂ f₃ : E →ₗ[ℝ] ℝ)
    (hf₁ : ∀ u, ‖u‖ ≤ 1 → f₁ u ≤ 1) (hf₂ : ∀ u, ‖u‖ ≤ 1 → f₂ u ≤ 1)
    (hf₃ : ∀ u, ‖u‖ ≤ 1 → f₃ u ≤ 1)
    (h1 : f₁ v = 1) (h2 : f₂ v = 1) (h3 : f₃ v = 1)
    (huniq : ∀ u, f₁ u = 1 → f₂ u = 1 → f₃ u = 1 → u = v) :
    v ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr
    ⟨mem_closedBall_zero_iff.mpr hv, fun u hu w hw ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hstep : ∀ f : E →ₗ[ℝ] ℝ, (∀ p, ‖p‖ ≤ 1 → f p ≤ 1) → f v = 1 → f u = 1 := fun f hf hfv ↦
    eq_of_combo_eq_of_le ha hb hab (hf u (mem_closedBall_zero_iff.mp hu))
      (hf w (mem_closedBall_zero_iff.mp hw))
      (by simpa [map_add, map_smul, smul_eq_mul, hfv] using congrArg f hcomb)
  exact huniq u (hstep f₁ hf₁ h1) (hstep f₂ hf₂ h2) (hstep f₃ hf₃ h3)

/-! ### The hexagonal cylinder Banach space `HexagonalCyl` -/

/-- Three-dimensional real vector space equipped with the regular hexagonal cylinder norm. -/
@[ext]
structure HexagonalCyl where
  /-- First horizontal coordinate. -/
  x : ℝ
  /-- Second horizontal coordinate. -/
  y : ℝ
  /-- Vertical coordinate. -/
  z : ℝ

namespace HexagonalCyl

/-- Zero vector in `HexagonalCyl`. -/
instance instZero : Zero HexagonalCyl where
  zero := ⟨0, 0, 0⟩

/-- Coordinatewise addition in `HexagonalCyl`. -/
instance instAdd : Add HexagonalCyl where
  add u v := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

/-- Coordinatewise negation in `HexagonalCyl`. -/
instance instNeg : Neg HexagonalCyl where
  neg u := ⟨-u.x, -u.y, -u.z⟩

/-- Coordinatewise subtraction in `HexagonalCyl`. -/
instance instSub : Sub HexagonalCyl where
  sub u v := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

/-- Coordinatewise real scalar multiplication in `HexagonalCyl`. -/
instance instSMulReal : SMul ℝ HexagonalCyl where
  smul c u := ⟨c * u.x, c * u.y, c * u.z⟩

/-- Coordinatewise additive commutative group structure on `HexagonalCyl`. -/
instance instAddCommGroup : AddCommGroup HexagonalCyl where
  add := (· + ·)
  zero := 0
  neg := (-·)
  sub := (· - ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := HexagonalCyl.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := HexagonalCyl.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := HexagonalCyl.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := HexagonalCyl.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := HexagonalCyl.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := HexagonalCyl.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _)

/-- Coordinatewise real scalar multiplication on `HexagonalCyl`. -/
instance instModule : Module ℝ HexagonalCyl where
  smul := (· • ·)
  one_smul _ := HexagonalCyl.ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := HexagonalCyl.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := HexagonalCyl.ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := HexagonalCyl.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := HexagonalCyl.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := HexagonalCyl.ext (zero_mul _) (zero_mul _) (zero_mul _)

@[simp] theorem zero_x : (0 : HexagonalCyl).x = 0 := rfl
@[simp] theorem zero_y : (0 : HexagonalCyl).y = 0 := rfl
@[simp] theorem zero_z : (0 : HexagonalCyl).z = 0 := rfl
@[simp] theorem add_x (u v : HexagonalCyl) : (u + v).x = u.x + v.x := rfl
@[simp] theorem add_y (u v : HexagonalCyl) : (u + v).y = u.y + v.y := rfl
@[simp] theorem add_z (u v : HexagonalCyl) : (u + v).z = u.z + v.z := rfl
@[simp] theorem neg_x (u : HexagonalCyl) : (-u).x = -u.x := rfl
@[simp] theorem neg_y (u : HexagonalCyl) : (-u).y = -u.y := rfl
@[simp] theorem neg_z (u : HexagonalCyl) : (-u).z = -u.z := rfl
@[simp] theorem sub_x (u v : HexagonalCyl) : (u - v).x = u.x - v.x := rfl
@[simp] theorem sub_y (u v : HexagonalCyl) : (u - v).y = u.y - v.y := rfl
@[simp] theorem sub_z (u v : HexagonalCyl) : (u - v).z = u.z - v.z := rfl
@[simp] theorem smul_x (c : ℝ) (u : HexagonalCyl) : (c • u).x = c * u.x := rfl
@[simp] theorem smul_y (c : ℝ) (u : HexagonalCyl) : (c • u).y = c * u.y := rfl
@[simp] theorem smul_z (c : ℝ) (u : HexagonalCyl) : (c • u).z = c * u.z := rfl

/-- Regular hexagonal cylinder norm on `HexagonalCyl`. -/
noncomputable instance instNorm : Norm HexagonalCyl where
  norm v := max (max (2 / Real.sqrt 3 * |v.y|) (|v.x| + |v.y| / Real.sqrt 3)) |v.z|

/-- Explicit formula for the norm on `HexagonalCyl`. -/
theorem norm_def (v : HexagonalCyl) :
    ‖v‖ = max (max (2 / Real.sqrt 3 * |v.y|) (|v.x| + |v.y| / Real.sqrt 3)) |v.z| := rfl

/-- `NormedSpace.Core` witness for the hexagonal cylinder norm on `HexagonalCyl`. -/
lemma normedSpaceCore : NormedSpace.Core ℝ HexagonalCyl where
  norm_nonneg v := le_trans (abs_nonneg v.z) (le_max_right _ _)
  norm_eq_zero_iff v := by
    rw [norm_def]; refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
    have hz : |v.z| ≤ 0 := (le_max_right _ _).trans_eq h
    have hxy : |v.x| + |v.y| / Real.sqrt 3 ≤ 0 :=
      (le_max_right _ _).trans ((le_max_left _ _).trans_eq h)
    have hy_nn : 0 ≤ |v.y| / Real.sqrt 3 := by positivity
    have hx0 : |v.x| = 0 := by linarith [abs_nonneg v.x]
    have hy0 : |v.y| / Real.sqrt 3 = 0 := by linarith [abs_nonneg v.x]
    exact HexagonalCyl.ext (abs_eq_zero.mp hx0)
      (abs_eq_zero.mp ((div_eq_zero_iff.mp hy0).resolve_right sqrt3_ne_zero))
      (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))
  norm_smul c v := by
    rw [norm_def, norm_def, smul_x, smul_y, smul_z, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      mul_max_of_nonneg _ _ (abs_nonneg c), mul_max_of_nonneg _ _ (abs_nonneg c)]
    congr 1; congr 1 <;> ring
  norm_triangle u v := by
    rw [norm_def, add_x, add_y, add_z]
    refine max_le (max_le ?_ ?_)
      ((abs_add_le u.z v.z).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    · have hu : 2 / Real.sqrt 3 * |u.y| ≤ ‖u‖ := le_trans (le_max_left _ _) (le_max_left _ _)
      have hv : 2 / Real.sqrt 3 * |v.y| ≤ ‖v‖ := le_trans (le_max_left _ _) (le_max_left _ _)
      have hadd := mul_le_mul_of_nonneg_left (abs_add_le u.y v.y)
        (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3)
      linarith
    · have hu : |u.x| + |u.y| / Real.sqrt 3 ≤ ‖u‖ := le_trans (le_max_right _ _) (le_max_left _ _)
      have hv : |v.x| + |v.y| / Real.sqrt 3 ≤ ‖v‖ := le_trans (le_max_right _ _) (le_max_left _ _)
      have hy : |u.y + v.y| / Real.sqrt 3 ≤ |u.y| / Real.sqrt 3 + |v.y| / Real.sqrt 3 := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (abs_add_le _ _) sqrt3_pos.le
      linarith [abs_add_le u.x v.x]

/-- Normed additive commutative group structure on `HexagonalCyl`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup HexagonalCyl :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed space structure on `HexagonalCyl`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ HexagonalCyl :=
  NormedSpace.ofCore normedSpaceCore

/-- Coordinate linear isomorphism `HexagonalCyl ≃ₗ[ℝ] ℝ × ℝ × ℝ`. -/
@[expose] def toProdLinear : HexagonalCyl ≃ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun v := (v.x, v.y, v.z)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `HexagonalCyl` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ HexagonalCyl :=
  toProdLinear.symm.finiteDimensional

/-- `HexagonalCyl` is nontrivial. -/
instance instNontrivial : Nontrivial HexagonalCyl :=
  ⟨⟨⟨1, 0, 0⟩, 0, by simp [HexagonalCyl.ext_iff]⟩⟩

/-- The real dimension of `HexagonalCyl` is `3`. -/
theorem finrank_eq_three : Module.finrank ℝ HexagonalCyl = 3 := by
  rw [toProdLinear.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]

/-- The norm on `HexagonalCyl` coincides with the closed-form formula using absolute differences. -/
theorem norm_eq_paper_formula (v : HexagonalCyl) :
    ‖v‖ = max ((Real.sqrt 3 * |v.y| + |v.x| + |(|v.y| / Real.sqrt 3 - |v.x|)|) / 2) |v.z| := by
  rw [norm_def]; congr 1
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := sqrt3_ne_zero
  have h2 : 2 / Real.sqrt 3 * |v.y| = 2 * (|v.y| / Real.sqrt 3) := by ring
  rcases le_total (|v.y| / Real.sqrt 3) |v.x| with hle | hle
  · rw [max_eq_right (by linarith), abs_of_nonpos (sub_nonpos.mpr hle)]
    field_simp; ring_nf; rw [hsq]; ring
  · rw [max_eq_left (by linarith), abs_of_nonneg (sub_nonneg.mpr hle)]
    field_simp; ring_nf; rw [hsq]; ring

private lemma norm_le_one_iff {v : HexagonalCyl} :
    ‖v‖ ≤ 1 ↔ |v.y| ≤ Real.sqrt 3 / 2 ∧ |v.x| + |v.y| / Real.sqrt 3 ≤ 1 ∧ |v.z| ≤ 1 := by
  rw [norm_def, max_le_iff, max_le_iff]
  have hs := sqrt3_pos
  have h1 : 2 / Real.sqrt 3 * |v.y| ≤ 1 ↔ |v.y| ≤ Real.sqrt 3 / 2 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [div_mul_eq_mul_div, div_le_one hs]; linarith⟩
    have := mul_le_mul_of_nonneg_right h hs.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hs.ne', one_mul] at this; linarith
  tauto

private lemma norm_eq_one_of_abs_half {v : HexagonalCyl} (hx : |v.x| = 1 / 2)
    (hy : |v.y| = Real.sqrt 3 / 2) (hz : |v.z| = 1) : ‖v‖ = 1 := by
  rw [norm_def, hx, hy, hz, show 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 by field_simp,
    show 1 / 2 + Real.sqrt 3 / 2 / Real.sqrt 3 = 1 by field_simp; ring]; norm_num

private lemma norm_eq_one_of_abs_one_zero {v : HexagonalCyl} (hx : |v.x| = 1) (hy : v.y = 0)
    (hz : |v.z| = 1) : ‖v‖ = 1 := by rw [norm_def, hx, hy, hz]; simp

private def linFun (a b c : ℝ) : HexagonalCyl →ₗ[ℝ] ℝ where
  toFun v := a * v.x + b * v.y + c * v.z
  map_add' _ _ := by simp only [add_x, add_y, add_z]; ring
  map_smul' _ _ := by simp only [smul_x, smul_y, smul_z, RingHom.id_apply, smul_eq_mul]; ring

private lemma mem_extremePoints_of_abs_half {v : HexagonalCyl} (hx : |v.x| = 1 / 2)
    (hy : |v.y| = Real.sqrt 3 / 2) (hz : |v.z| = 1) :
    v ∈ (Metric.closedBall (0 : HexagonalCyl) 1).extremePoints ℝ := by
  set sx : ℝ := 2 * v.x; set sy : ℝ := 2 / Real.sqrt 3 * v.y
  have hsx : |sx| = 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hx]; norm_num
  have hsy : |sy| = 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.sqrt 3), hy]; field_simp
  have hsx_mul : sx * v.x = 1 / 2 := by
    rw [show sx * v.x = 2 * |v.x| ^ 2 by dsimp only [sx]; rw [sq_abs]; ring, hx]; norm_num
  have hsy_mul : sy * v.y = Real.sqrt 3 / 2 := by
    rw [show sy * v.y = 2 / Real.sqrt 3 * |v.y| ^ 2 by dsimp only [sy]; rw [sq_abs]; ring, hy]
    field_simp
  have hz_mul : v.z * v.z = 1 := by rw [← sq, ← sq_abs, hz, one_pow]
  refine mem_extremePoints_of_three_lin (norm_eq_one_of_abs_half hx hy hz).le
    (linFun 0 (2 / Real.sqrt 3 * sy) 0) (linFun sx (sy / Real.sqrt 3) 0) (linFun 0 0 v.z)
    (fun u hu ↦ by
      have huy := (norm_le_one_iff.mp hu).1
      have h1 : sy * u.y ≤ Real.sqrt 3 / 2 := (mul_le_abs_of_abs_eq_one hsy).trans huy
      change 0 * u.x + 2 / Real.sqrt 3 * sy * u.y + 0 * u.z ≤ 1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3)
      have h3 : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by field_simp
      linarith)
    (fun u hu ↦ by
      have huxy := (norm_le_one_iff.mp hu).2.1
      change sx * u.x + sy / Real.sqrt 3 * u.y + 0 * u.z ≤ 1
      have h1 : sx * u.x ≤ |u.x| := mul_le_abs_of_abs_eq_one hsx
      have h2 : sy * u.y / Real.sqrt 3 ≤ |u.y| / Real.sqrt 3 :=
        div_le_div_of_nonneg_right (mul_le_abs_of_abs_eq_one hsy) sqrt3_pos.le
      linarith [show sy / Real.sqrt 3 * u.y = sy * u.y / Real.sqrt 3 by ring])
    (fun u hu ↦ by
      change 0 * u.x + 0 * u.y + v.z * u.z ≤ 1
      linarith [(mul_le_abs_of_abs_eq_one hz).trans (norm_le_one_iff.mp hu).2.2])
    (by change 0 * v.x + 2 / Real.sqrt 3 * sy * v.y + 0 * v.z = 1
        rw [zero_mul, zero_add, zero_mul, add_zero, mul_assoc, hsy_mul]; field_simp)
    (by change sx * v.x + sy / Real.sqrt 3 * v.y + 0 * v.z = 1
        rw [zero_mul, add_zero, show sy / Real.sqrt 3 * v.y = (sy * v.y) / Real.sqrt 3 by ring,
          hsx_mul, hsy_mul]; field_simp; ring)
    (by change 0 * v.x + 0 * v.y + v.z * v.z = 1; linarith)
    (fun u h1 h2 h3 ↦ by
      change 0 * u.x + 2 / Real.sqrt 3 * sy * u.y + 0 * u.z = 1 at h1
      change sx * u.x + sy / Real.sqrt 3 * u.y + 0 * u.z = 1 at h2
      change 0 * u.x + 0 * u.y + v.z * u.z = 1 at h3
      have huy : sy * u.y = sy * v.y := by
        rw [hsy_mul]
        have hs := sqrt3_ne_zero; field_simp at h1 ⊢; linarith
      have hux : sx * u.x = sx * v.x := by
        rw [hsx_mul]
        have hsyu : sy / Real.sqrt 3 * u.y = 1 / 2 := by
          rw [show sy / Real.sqrt 3 * u.y = (sy * u.y) / Real.sqrt 3 by ring, huy, hsy_mul]
          field_simp
        linarith
      exact HexagonalCyl.ext (eq_of_sign_mul_eq hsx hux) (eq_of_sign_mul_eq hsy huy)
        (eq_of_sign_mul_eq hz (by linarith)))

private lemma mem_extremePoints_of_abs_one_zero {v : HexagonalCyl} (hx : |v.x| = 1) (hy : v.y = 0)
    (hz : |v.z| = 1) : v ∈ (Metric.closedBall (0 : HexagonalCyl) 1).extremePoints ℝ := by
  have hx2 : v.x * v.x = 1 := by rw [← sq, ← sq_abs, hx, one_pow]
  have hz2 : v.z * v.z = 1 := by rw [← sq, ← sq_abs, hz, one_pow]
  refine mem_extremePoints_of_three_lin (norm_eq_one_of_abs_one_zero hx hy hz).le
    (linFun v.x (1 / Real.sqrt 3) 0) (linFun v.x (-(1 / Real.sqrt 3)) 0) (linFun 0 0 v.z)
    (fun u hu ↦ by
      change v.x * u.x + 1 / Real.sqrt 3 * u.y + 0 * u.z ≤ 1
      have h1 : v.x * u.x ≤ |u.x| := mul_le_abs_of_abs_eq_one hx
      have h2 : u.y / Real.sqrt 3 ≤ |u.y| / Real.sqrt 3 :=
        div_le_div_of_nonneg_right (le_abs_self u.y) sqrt3_pos.le
      linarith [(norm_le_one_iff.mp hu).2.1,
        show 1 / Real.sqrt 3 * u.y = u.y / Real.sqrt 3 by ring])
    (fun u hu ↦ by
      change v.x * u.x + -(1 / Real.sqrt 3) * u.y + 0 * u.z ≤ 1
      have h1 : v.x * u.x ≤ |u.x| := mul_le_abs_of_abs_eq_one hx
      have h2 : -u.y / Real.sqrt 3 ≤ |u.y| / Real.sqrt 3 :=
        div_le_div_of_nonneg_right (neg_le_abs u.y) sqrt3_pos.le
      linarith [(norm_le_one_iff.mp hu).2.1,
        show -(1 / Real.sqrt 3) * u.y = -u.y / Real.sqrt 3 by ring])
    (fun u hu ↦ by
      change 0 * u.x + 0 * u.y + v.z * u.z ≤ 1
      linarith [(mul_le_abs_of_abs_eq_one hz).trans (norm_le_one_iff.mp hu).2.2])
    (by change v.x * v.x + 1 / Real.sqrt 3 * v.y + 0 * v.z = 1; rw [hy]; linarith)
    (by change v.x * v.x + -(1 / Real.sqrt 3) * v.y + 0 * v.z = 1; rw [hy]; linarith)
    (by change 0 * v.x + 0 * v.y + v.z * v.z = 1; linarith)
    (fun u h1 h2 h3 ↦ by
      change v.x * u.x + 1 / Real.sqrt 3 * u.y + 0 * u.z = 1 at h1
      change v.x * u.x + -(1 / Real.sqrt 3) * u.y + 0 * u.z = 1 at h2
      change 0 * u.x + 0 * u.y + v.z * u.z = 1 at h3
      have huy : u.y = v.y := by
        rw [hy]
        exact (mul_eq_zero.mp (by linarith : 1 / Real.sqrt 3 * u.y = 0)).resolve_left
          (one_div_ne_zero sqrt3_ne_zero)
      exact HexagonalCyl.ext (eq_of_sign_mul_eq hx (by linarith)) huy
        (eq_of_sign_mul_eq hz (by linarith)))

/-- The closed unit ball of `HexagonalCyl` has exactly twelve extreme points: the six vertices of
the regular hexagon in the horizontal plane paired with `z = ±1`. -/
theorem extremePoints_closedBall :
    (Metric.closedBall (0 : HexagonalCyl) 1).extremePoints ℝ =
      {⟨1 / 2, Real.sqrt 3 / 2, 1⟩, -⟨1 / 2, Real.sqrt 3 / 2, 1⟩,
       ⟨1 / 2, -Real.sqrt 3 / 2, 1⟩, -⟨1 / 2, -Real.sqrt 3 / 2, 1⟩,
       ⟨1, 0, 1⟩, -⟨1, 0, 1⟩,
       ⟨1 / 2, Real.sqrt 3 / 2, -1⟩, -⟨1 / 2, Real.sqrt 3 / 2, -1⟩,
       ⟨1 / 2, -Real.sqrt 3 / 2, -1⟩, -⟨1 / 2, -Real.sqrt 3 / 2, -1⟩,
       ⟨1, 0, -1⟩, -⟨1, 0, -1⟩} := by
  have hs := sqrt3_pos
  ext v; simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hv
    obtain ⟨hy_le, hxy_le, hz_le⟩ := norm_le_one_iff.mp (mem_closedBall_zero_iff.mp hv.1)
    have hz_eq : |v.z| = 1 := by
      by_contra hne
      set ε : ℝ := 1 - |v.z|; have hε : 0 < ε := sub_pos.mpr (lt_of_le_of_ne hz_le hne)
      have hw : (⟨0, 0, ε⟩ : HexagonalCyl) = 0 := eq_zero_of_add_sub_mem_closedBall hv
        (mem_closedBall_zero_iff.mpr <| norm_le_one_iff.mpr ⟨by simpa using hy_le,
          by simpa using hxy_le, by
            change |v.z + ε| ≤ 1; linarith [abs_add_le v.z ε, abs_of_pos hε]⟩)
        (mem_closedBall_zero_iff.mpr <| norm_le_one_iff.mpr ⟨by simpa using hy_le,
          by simpa using hxy_le, by
            change |v.z - ε| ≤ 1; linarith [abs_sub v.z ε, abs_of_pos hε]⟩)
      exact hε.ne' (congrArg HexagonalCyl.z hw)
    have hxy_eq : |v.x| + |v.y| / Real.sqrt 3 = 1 := by
      by_contra hne
      set ε : ℝ := 1 - (|v.x| + |v.y| / Real.sqrt 3)
      have hε : 0 < ε := sub_pos.mpr (lt_of_le_of_ne hxy_le hne)
      have hw : (⟨ε, 0, 0⟩ : HexagonalCyl) = 0 := eq_zero_of_add_sub_mem_closedBall hv
        (mem_closedBall_zero_iff.mpr <| norm_le_one_iff.mpr ⟨by simpa using hy_le, by
          change |v.x + ε| + |v.y + 0| / Real.sqrt 3 ≤ 1
          rw [add_zero]; linarith [abs_add_le v.x ε, abs_of_pos hε], by simpa using hz_le⟩)
        (mem_closedBall_zero_iff.mpr <| norm_le_one_iff.mpr ⟨by simpa using hy_le, by
          change |v.x - ε| + |v.y - 0| / Real.sqrt 3 ≤ 1
          rw [sub_zero]; linarith [abs_sub v.x ε, abs_of_pos hε], by simpa using hz_le⟩)
      exact hε.ne' (congrArg HexagonalCyl.x hw)
    have hy_dich : v.y = 0 ∨ |v.y| = Real.sqrt 3 / 2 := by
      by_contra hne; push Not at hne
      have hy_pos : 0 < |v.y| := abs_pos.mpr hne.1
      have hy_lt : |v.y| < Real.sqrt 3 / 2 := lt_of_le_of_ne hy_le hne.2
      have hx_pos : 0 < |v.x| := by
        have : |v.y| / Real.sqrt 3 < 1 / 2 := by
          rw [div_lt_div_iff₀ hs (by norm_num : (0 : ℝ) < 2)]; linarith
        linarith
      set sx : ℝ := if 0 ≤ v.x then 1 else -1; set sy : ℝ := if 0 ≤ v.y then 1 else -1
      have hsign : ∀ t : ℝ, let s : ℝ := if 0 ≤ t then 1 else -1;
          |s| = 1 ∧ s * s = 1 ∧ s * t = |t| := fun t ↦ by
        dsimp only; split_ifs with h
        · exact ⟨by norm_num, by norm_num, by rw [one_mul, abs_of_nonneg h]⟩
        · exact ⟨by norm_num, by norm_num, by rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]⟩
      obtain ⟨hsx_abs, hsx_sq, hsx_mul⟩ := hsign v.x
      obtain ⟨hsy_abs, hsy_sq, hsy_mul⟩ := hsign v.y
      set δ : ℝ := min |v.x| (min (|v.y| / Real.sqrt 3) ((Real.sqrt 3 / 2 - |v.y|) / Real.sqrt 3))
      have hδ_pos : 0 < δ := lt_min hx_pos (lt_min (div_pos hy_pos hs) (div_pos (by linarith) hs))
      have habs_shift : ∀ s t r : ℝ, |s| = 1 → s * s = 1 → s * t = |t| → |r| ≤ |t| →
          |t + s * r| = |t| + r := fun s t r hsa hss hst hrt ↦ by
        have hmul : s * (t + s * r) = |t| + r := by linear_combination hst + r * hss
        calc |t + s * r| = |s| * |t + s * r| := by rw [hsa, one_mul]
          _ = |s * (t + s * r)| := (abs_mul s _).symm
          _ = |t| + r := by rw [hmul, abs_of_nonneg (by linarith [neg_abs_le r])]
      set w : HexagonalCyl := ⟨-(sx * δ), sy * (δ * Real.sqrt 3), 0⟩
      have hmem_pm : ∀ ε : ℝ, |ε| = 1 → v + ε • w ∈ Metric.closedBall (0 : HexagonalCyl) 1 :=
        fun ε hε ↦ by
          have hy' : |(v + ε • w).y| = |v.y| + ε * (δ * Real.sqrt 3) := by
            change |v.y + ε * (sy * (δ * Real.sqrt 3))| = _
            rw [show ε * (sy * (δ * Real.sqrt 3)) = sy * (ε * (δ * Real.sqrt 3)) by ring]
            refine habs_shift sy v.y _ hsy_abs hsy_sq hsy_mul ?_
            rw [abs_mul, hε, one_mul, abs_of_pos (mul_pos hδ_pos hs)]
            exact (le_div_iff₀ hs).mp ((min_le_right _ _).trans (min_le_left _ _))
          have hx' : |(v + ε • w).x| = |v.x| + -(ε * δ) := by
            change |v.x + ε * -(sx * δ)| = _
            rw [show ε * -(sx * δ) = sx * -(ε * δ) by ring]
            refine habs_shift sx v.x _ hsx_abs hsx_sq hsx_mul ?_
            rw [abs_neg, abs_mul, hε, one_mul, abs_of_pos hδ_pos]; exact min_le_left _ _
          refine mem_closedBall_zero_iff.mpr
            (norm_le_one_iff.mpr ⟨?_, ?_, by simpa [w] using hz_le⟩)
          · have hδy2 : δ * Real.sqrt 3 ≤ Real.sqrt 3 / 2 - |v.y| :=
              (le_div_iff₀ hs).mp ((min_le_right _ _).trans (min_le_right _ _))
            rw [hy']; linarith [le_abs_self (ε * (δ * Real.sqrt 3)),
              show |ε * (δ * Real.sqrt 3)| = δ * Real.sqrt 3 by
                rw [abs_mul, hε, one_mul, abs_of_pos (mul_pos hδ_pos hs)]]
          · rw [hx', hy', add_div, show ε * (δ * Real.sqrt 3) / Real.sqrt 3 = ε * δ by field_simp]
            linarith
      have hw0 : w = 0 := eq_zero_of_add_sub_mem_closedBall hv
        (by simpa using hmem_pm 1 (by norm_num))
        (by simpa [sub_eq_add_neg, neg_smul] using hmem_pm (-1) (by norm_num))
      have h0 : |sx| * |δ| = 0 := by
        rw [← abs_mul, show sx * δ = 0 by simpa [w] using congrArg HexagonalCyl.x hw0, abs_zero]
      rw [hsx_abs, one_mul, abs_of_pos hδ_pos] at h0; exact hδ_pos.ne' h0
    simp only [HexagonalCyl.ext_iff, neg_x, neg_y, neg_z, neg_zero, neg_neg, neg_div]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hz_eq with hz1 | hz1 <;>
    · rcases hy_dich with hy0 | hy_eq
      · have hx_eq : |v.x| = 1 := by simpa [hy0] using hxy_eq
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx_eq with hx1 | hx1 <;>
          simp [hx1, hy0, hz1]
      · have hx_eq : |v.x| = 1 / 2 := by
          rw [hy_eq, show Real.sqrt 3 / 2 / Real.sqrt 3 = 1 / 2 by field_simp] at hxy_eq; linarith
        rcases (abs_eq (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)).mp hy_eq with hy1 | hy1 <;>
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hx_eq with hx1 | hx1 <;>
          simp [hx1, hy1, hz1]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact mem_extremePoints_of_abs_half (by norm_num) abs_sqrt3_half (by norm_num)
    · exact mem_extremePoints_of_abs_half (by norm_num)
        (by simp [abs_sqrt3_half]) (by norm_num)
    · exact mem_extremePoints_of_abs_half (by norm_num) abs_neg_sqrt3_half (by norm_num)
    · exact mem_extremePoints_of_abs_half (by norm_num)
        (by simp [abs_neg_sqrt3_half]) (by norm_num)
    · exact mem_extremePoints_of_abs_one_zero (by norm_num) rfl (by norm_num)
    · exact mem_extremePoints_of_abs_one_zero (by norm_num) (by simp) (by norm_num)
    · exact mem_extremePoints_of_abs_half (by norm_num) abs_sqrt3_half (by norm_num)
    · exact mem_extremePoints_of_abs_half (by norm_num)
        (by simp [abs_sqrt3_half]) (by norm_num)
    · exact mem_extremePoints_of_abs_half (by norm_num) abs_neg_sqrt3_half (by norm_num)
    · exact mem_extremePoints_of_abs_half (by norm_num)
        (by simp [abs_neg_sqrt3_half]) (by norm_num)
    · exact mem_extremePoints_of_abs_one_zero (by norm_num) rfl (by norm_num)
    · exact mem_extremePoints_of_abs_one_zero (by norm_num) (by simp) (by norm_num)

/-- The hexagonal cylinder space `HexagonalCyl` is polyhedral. -/
theorem isPolyhedral : NormedSpace.IsPolyhedral HexagonalCyl := by
  rw [NormedSpace.isPolyhedral_iff, extremePoints_closedBall]; exact Set.toFinite _

end HexagonalCyl

/-! ### Smooth subspace functional without a smooth Hahn--Banach extension -/

/-- The coordinate plane `{(x, y, z) ∈ HexagonalCyl | x = 0}`. -/
@[expose] def hexagonalSubspaceXZero : Submodule ℝ HexagonalCyl where
  carrier := {v | v.x = 0}
  zero_mem' := rfl
  add_mem' hu hv := by change _ + _ = 0; rw [hu, hv, add_zero]
  smul_mem' c _ hv := by change c * _ = 0; rw [hv, mul_zero]

/-- The distinguished unit vector `(0, √3 / 2, 1)` in `hexagonalSubspaceXZero`. -/
@[expose] noncomputable def hexagonalTestVec : hexagonalSubspaceXZero :=
  ⟨⟨0, Real.sqrt 3 / 2, 1⟩, rfl⟩

/-- `hexagonalTestVec` has unit norm in `hexagonalSubspaceXZero`. -/
theorem norm_hexagonalTestVec : ‖hexagonalTestVec‖ = 1 := by
  change ‖(⟨0, Real.sqrt 3 / 2, 1⟩ : HexagonalCyl)‖ = 1
  rw [HexagonalCyl.norm_def, abs_zero, zero_add, abs_sqrt3_half, abs_one,
    show 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 by field_simp,
    show Real.sqrt 3 / 2 / Real.sqrt 3 = 1 / 2 by field_simp]; norm_num

private lemma abs_uniqueExt_le_norm (v : HexagonalCyl) :
    |v.y / Real.sqrt 3 + v.z / 2| ≤ ‖v‖ := by
  have hy : |v.y / Real.sqrt 3| ≤ ‖v‖ / 2 := by
    have h1 : 2 / Real.sqrt 3 * |v.y| ≤ ‖v‖ := le_trans (le_max_left _ _) (le_max_left _ _)
    rw [abs_div, abs_of_pos sqrt3_pos]
    linarith [show 2 / Real.sqrt 3 * |v.y| = 2 * (|v.y| / Real.sqrt 3) by ring]
  have hz : |v.z / 2| ≤ ‖v‖ / 2 := by
    have h2 : |v.z| ≤ ‖v‖ := le_max_right _ _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  linarith [abs_add_le (v.y / Real.sqrt 3) (v.z / 2)]

/-- The continuous linear functional `v ↦ v.1.y / √3 + v.1.z / 2` on `hexagonalSubspaceXZero`. -/
@[expose] noncomputable def hexagonalSmoothFun : StrongDual ℝ hexagonalSubspaceXZero :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ v.1.y / Real.sqrt 3 + v.1.z / 2
       map_add' := fun u v ↦ by
         change (u.1.y + v.1.y) / Real.sqrt 3 + (u.1.z + v.1.z) / 2 = _; ring
       map_smul' := fun c v ↦ by
         change (c * v.1.y) / Real.sqrt 3 + (c * v.1.z) / 2 = c * _; ring } :
      hexagonalSubspaceXZero →ₗ[ℝ] ℝ)
    1 fun v ↦ by simpa [Real.norm_eq_abs, one_mul] using abs_uniqueExt_le_norm v.1

/-- The continuous linear functional `v ↦ v.y / √3 + v.z / 2` on `HexagonalCyl`. -/
@[expose] noncomputable def hexagonalUniqueExt : StrongDual ℝ HexagonalCyl :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ v.y / Real.sqrt 3 + v.z / 2
       map_add' := fun u v ↦ by change (u.y + v.y) / Real.sqrt 3 + (u.z + v.z) / 2 = _; ring
       map_smul' := fun c v ↦ by change (c * v.y) / Real.sqrt 3 + (c * v.z) / 2 = c * _; ring } :
      HexagonalCyl →ₗ[ℝ] ℝ)
    1 fun v ↦ by simpa [Real.norm_eq_abs, one_mul] using abs_uniqueExt_le_norm v

private lemma hexagonalSmoothFun_testVec : hexagonalSmoothFun hexagonalTestVec = 1 := by
  change (Real.sqrt 3 / 2) / Real.sqrt 3 + 1 / 2 = 1; field_simp; ring

/-- `hexagonalSmoothFun` has operator norm `1`. -/
theorem norm_hexagonalSmoothFun : ‖hexagonalSmoothFun‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have h := hexagonalSmoothFun.le_opNorm hexagonalTestVec
  rw [hexagonalSmoothFun_testVec, norm_hexagonalTestVec, mul_one, Real.norm_eq_abs, abs_one] at h
  exact h

/-- `hexagonalSmoothFun` attains its norm uniquely at `hexagonalTestVec`. -/
theorem absNormAttainmentSet_hexagonalSmoothFun :
    hexagonalSmoothFun.absNormAttainmentSet = {hexagonalTestVec} := by
  ext v; rw [StrongDual.mem_absNormAttainmentSet_iff, norm_hexagonalSmoothFun, mem_singleton_iff]
  refine ⟨fun ⟨hvn, hfv⟩ ↦ ?_, fun h ↦ h ▸ ⟨norm_hexagonalTestVec, hexagonalSmoothFun_testVec⟩⟩
  obtain ⟨hy_le, -, hz_le⟩ := HexagonalCyl.norm_le_one_iff.mp (by simpa using hvn.le)
  have hy_div : v.1.y / Real.sqrt 3 ≤ 1 / 2 := by
    have : v.1.y ≤ Real.sqrt 3 / 2 := (le_abs_self _).trans hy_le
    rw [div_le_div_iff₀ sqrt3_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hz_div : v.1.z / 2 ≤ 1 / 2 := by linarith [(le_abs_self v.1.z).trans hz_le]
  have hval : v.1.y / Real.sqrt 3 + v.1.z / 2 = 1 := hfv
  have hy_eq : v.1.y / Real.sqrt 3 = 1 / 2 := by linarith
  have hz_eq : v.1.z / 2 = 1 / 2 := by linarith
  apply Subtype.ext; apply HexagonalCyl.ext
  · exact v.2
  · change v.1.y = Real.sqrt 3 / 2
    exact ((div_eq_iff sqrt3_ne_zero).mp hy_eq).trans (by ring)
  · change v.1.z = 1; linarith

/-- `hexagonalSmoothFun` is a smooth point of the dual unit sphere of `hexagonalSubspaceXZero`. -/
theorem hexagonalSmoothFun_mem_smoothPoints :
    hexagonalSmoothFun ∈ NormedSpace.smoothPoints (StrongDual ℝ hexagonalSubspaceXZero) :=
  NormedSpace.mem_smoothPoints_strongDual_iff.mpr
    ⟨norm_hexagonalSmoothFun, hexagonalTestVec,
      mem_sphere_zero_iff_norm.mpr norm_hexagonalTestVec, absNormAttainmentSet_hexagonalSmoothFun⟩

/-- Restricting `hexagonalUniqueExt` to `hexagonalSubspaceXZero` recovers `hexagonalSmoothFun`. -/
theorem hexagonalUniqueExt_comp_subtypeL :
    hexagonalUniqueExt.comp hexagonalSubspaceXZero.subtypeL = hexagonalSmoothFun :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- `hexagonalUniqueExt` has operator norm `1`. -/
theorem norm_hexagonalUniqueExt : ‖hexagonalUniqueExt‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have h := hexagonalUniqueExt.le_opNorm hexagonalTestVec.1
  have hval : hexagonalUniqueExt hexagonalTestVec.1 = 1 := hexagonalSmoothFun_testVec
  have hnorm : ‖hexagonalTestVec.1‖ = 1 := norm_hexagonalTestVec
  rw [hval, hnorm, mul_one, Real.norm_eq_abs, abs_one] at h; exact h

/-- `hexagonalUniqueExt` is the unique norm-one Hahn--Banach extension of `hexagonalSmoothFun` to
`HexagonalCyl`. -/
theorem eq_hexagonalUniqueExt_of_hahnBanach {g : StrongDual ℝ HexagonalCyl}
    (hcomp : g.comp hexagonalSubspaceXZero.subtypeL = hexagonalSmoothFun) (hnorm : ‖g‖ = 1) :
    g = hexagonalUniqueExt := by
  set a : ℝ := g ⟨1, 0, 0⟩
  have hsub : ∀ v : HexagonalCyl, g ⟨0, v.y, v.z⟩ = v.y / Real.sqrt 3 + v.z / 2 := fun v ↦
    congrArg (fun l : StrongDual ℝ hexagonalSubspaceXZero ↦ l ⟨⟨0, v.y, v.z⟩, rfl⟩) hcomp
  have hform : ∀ v : HexagonalCyl, g v = a * v.x + v.y / Real.sqrt 3 + v.z / 2 := fun v ↦ by
    have hdecomp : v = v.x • (⟨1, 0, 0⟩ : HexagonalCyl) + ⟨0, v.y, v.z⟩ := by ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, smul_eq_mul, hsub v]; ring
  have hpos_v : ‖(⟨1 / 2, Real.sqrt 3 / 2, 1⟩ : HexagonalCyl)‖ = 1 :=
    HexagonalCyl.norm_eq_one_of_abs_half (by norm_num) abs_sqrt3_half (by norm_num)
  have hneg_v : ‖(⟨-(1 / 2), Real.sqrt 3 / 2, 1⟩ : HexagonalCyl)‖ = 1 :=
    HexagonalCyl.norm_eq_one_of_abs_half (by norm_num) abs_sqrt3_half (by norm_num)
  have h1 : g ⟨1 / 2, Real.sqrt 3 / 2, 1⟩ ≤ 1 :=
    (Real.le_norm_self _).trans <| (g.le_opNorm _).trans_eq (by rw [hnorm, hpos_v, mul_one])
  have h2 : g ⟨-(1 / 2), Real.sqrt 3 / 2, 1⟩ ≤ 1 :=
    (Real.le_norm_self _).trans <| (g.le_opNorm _).trans_eq (by rw [hnorm, hneg_v, mul_one])
  rw [hform, show Real.sqrt 3 / 2 / Real.sqrt 3 = 1 / 2 by field_simp] at h1 h2
  have ha : a = 0 := by linarith
  exact ContinuousLinearMap.ext fun v ↦ by rw [hform v, ha, zero_mul, zero_add]; rfl

/-- The unit-sphere segment `{ (α, √3 / 2, 1) ∈ S_X | α ∈ [-1, 1] }` is contained in the absolute
norm-attainment set of `hexagonalUniqueExt`. -/
theorem segment_subset_absNormAttainmentSet_hexagonalUniqueExt :
    {v ∈ Metric.sphere (0 : HexagonalCyl) 1 |
      ∃ α ∈ Set.Icc (-1 : ℝ) 1, v = ⟨α, Real.sqrt 3 / 2, 1⟩} ⊆
      hexagonalUniqueExt.absNormAttainmentSet := by
  rintro v ⟨hv_sph, α, -, rfl⟩
  rw [StrongDual.mem_absNormAttainmentSet_iff, norm_hexagonalUniqueExt]
  exact ⟨mem_sphere_zero_iff_norm.mp hv_sph,
    by change (Real.sqrt 3 / 2) / Real.sqrt 3 + 1 / 2 = 1; field_simp; ring⟩

/-- The unique Hahn--Banach extension `hexagonalUniqueExt` is not a smooth point of the dual unit
sphere of `HexagonalCyl`. -/
theorem hexagonalUniqueExt_notMem_smoothPoints :
    hexagonalUniqueExt ∉ NormedSpace.smoothPoints (StrongDual ℝ HexagonalCyl) := by
  rw [NormedSpace.mem_smoothPoints_strongDual_iff]
  rintro ⟨-, z₀, -, huniq⟩
  have hv₁ : (⟨1 / 2, Real.sqrt 3 / 2, 1⟩ : HexagonalCyl) ∈
      hexagonalUniqueExt.absNormAttainmentSet :=
    segment_subset_absNormAttainmentSet_hexagonalUniqueExt
      ⟨mem_sphere_zero_iff_norm.mpr (HexagonalCyl.norm_eq_one_of_abs_half
        (by norm_num) abs_sqrt3_half (by norm_num)), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hv₂ : (⟨-(1 / 2), Real.sqrt 3 / 2, 1⟩ : HexagonalCyl) ∈
      hexagonalUniqueExt.absNormAttainmentSet :=
    segment_subset_absNormAttainmentSet_hexagonalUniqueExt
      ⟨mem_sphere_zero_iff_norm.mpr (HexagonalCyl.norm_eq_one_of_abs_half
        (by norm_num) abs_sqrt3_half (by norm_num)), -(1 / 2), ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [huniq, mem_singleton_iff] at hv₁ hv₂
  have hne : (1 / 2 : ℝ) = -(1 / 2) := congrArg HexagonalCyl.x (hv₁.trans hv₂.symm)
  norm_num at hne

/-- The polyhedral space `HexagonalCyl` has a subspace `hexagonalSubspaceXZero` carrying a smooth
unit functional `hexagonalSmoothFun` that admits no norm-preserving smooth Hahn--Banach extension
to `HexagonalCyl`. -/
theorem example_nonexample_smooth :
    NormedSpace.IsPolyhedral HexagonalCyl ∧
    hexagonalSmoothFun ∈ NormedSpace.smoothPoints (StrongDual ℝ hexagonalSubspaceXZero) ∧
    ¬ ∃ g ∈ NormedSpace.smoothPoints (StrongDual ℝ HexagonalCyl),
      g.comp hexagonalSubspaceXZero.subtypeL = hexagonalSmoothFun ∧
      ‖g‖ = ‖hexagonalSmoothFun‖ := by
  refine ⟨HexagonalCyl.isPolyhedral, hexagonalSmoothFun_mem_smoothPoints, ?_⟩
  rintro ⟨g, hg_sm, hg_comp, hg_norm⟩
  rw [norm_hexagonalSmoothFun] at hg_norm
  exact hexagonalUniqueExt_notMem_smoothPoints
    (eq_hexagonalUniqueExt_of_hahnBanach hg_comp hg_norm ▸ hg_sm)

/-! ### Extreme functional with a non-extreme norm-preserving restriction -/

private lemma abs_extremeFun_le_norm (v : HexagonalCyl) : |v.x - v.y / Real.sqrt 3| ≤ ‖v‖ := by
  have hxy : |v.x| + |v.y| / Real.sqrt 3 ≤ ‖v‖ := le_trans (le_max_right _ _) (le_max_left _ _)
  calc |v.x - v.y / Real.sqrt 3| ≤ |v.x| + |v.y / Real.sqrt 3| := abs_sub _ _
    _ = |v.x| + |v.y| / Real.sqrt 3 := by rw [abs_div, abs_of_pos sqrt3_pos]
    _ ≤ ‖v‖ := hxy

/-- The extreme unit functional `v ↦ v.x - v.y / √3` on `HexagonalCyl`. -/
@[expose] noncomputable def hexagonalExtremeFun : StrongDual ℝ HexagonalCyl :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ v.x - v.y / Real.sqrt 3
       map_add' := fun u v ↦ by change (u.x + v.x) - (u.y + v.y) / Real.sqrt 3 = _; ring
       map_smul' := fun c v ↦ by change c * v.x - (c * v.y) / Real.sqrt 3 = c * _; ring } :
      HexagonalCyl →ₗ[ℝ] ℝ)
    1 fun v ↦ by simpa [Real.norm_eq_abs, one_mul] using abs_extremeFun_le_norm v

/-- `hexagonalExtremeFun` has operator norm `1`. -/
theorem norm_hexagonalExtremeFun : ‖hexagonalExtremeFun‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have h := hexagonalExtremeFun.le_opNorm ⟨1, 0, 1⟩
  have hval : hexagonalExtremeFun ⟨1, 0, 1⟩ = 1 := by
    change (1 : ℝ) - 0 / Real.sqrt 3 = 1; norm_num
  have hnorm : ‖(⟨1, 0, 1⟩ : HexagonalCyl)‖ = 1 :=
    HexagonalCyl.norm_eq_one_of_abs_one_zero (by norm_num) rfl (by norm_num)
  rw [hval, hnorm, mul_one, Real.norm_eq_abs, abs_one] at h; exact h

/-- The absolute norm-attainment set of `hexagonalExtremeFun` is the convex hull of the four facet
vertices `(1/2, -√3/2, ±1)` and `(1, 0, ±1)`. -/
theorem absNormAttainmentSet_hexagonalExtremeFun :
    hexagonalExtremeFun.absNormAttainmentSet =
      convexHull ℝ ({⟨1 / 2, -Real.sqrt 3 / 2, 1⟩, ⟨1 / 2, -Real.sqrt 3 / 2, -1⟩,
        ⟨1, 0, 1⟩, ⟨1, 0, -1⟩} : Set HexagonalCyl) := by
  set F₀ : Set HexagonalCyl :=
    {⟨1 / 2, -Real.sqrt 3 / 2, 1⟩, ⟨1 / 2, -Real.sqrt 3 / 2, -1⟩, ⟨1, 0, 1⟩, ⟨1, 0, -1⟩}
  have hconv : Convex ℝ hexagonalExtremeFun.absNormAttainmentSet := by
    rw [StrongDual.absNormAttainmentSet_eq_normExposedFace_of_norm_eq_one norm_hexagonalExtremeFun]
    intro u hu v hv a b ha hb hab
    rw [StrongDual.mem_normExposedFace_iff] at hu hv ⊢
    exact ⟨mem_closedBall_zero_iff.mp ((convex_closedBall (0 : HexagonalCyl) 1)
      (mem_closedBall_zero_iff.mpr hu.1) (mem_closedBall_zero_iff.mpr hv.1) ha hb hab),
      by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu.2, hv.2]; linarith⟩
  refine Subset.antisymm ?_ (convexHull_min ?_ hconv)
  · intro v hv
    rw [StrongDual.mem_absNormAttainmentSet_iff, norm_hexagonalExtremeFun] at hv
    obtain ⟨hvn, hfv⟩ := hv
    obtain ⟨hy_le, hxy_le, hz_le⟩ := HexagonalCyl.norm_le_one_iff.mp hvn.le
    have hval : v.x - v.y / Real.sqrt 3 = 1 := hfv
    have hy_nonpos : v.y ≤ 0 := by
      have hy_neg_le : -v.y / Real.sqrt 3 ≤ |v.y| / Real.sqrt 3 :=
        div_le_div_of_nonneg_right (neg_le_abs v.y) sqrt3_pos.le
      have hneg_div : -v.y / Real.sqrt 3 = -(v.y / Real.sqrt 3) := neg_div (Real.sqrt 3) v.y
      have habs_y : -v.y / Real.sqrt 3 = |v.y| / Real.sqrt 3 := by linarith [le_abs_self v.x]
      have : -v.y = |v.y| := by
        have := congrArg (· * Real.sqrt 3) habs_y
        rwa [div_mul_cancel₀ _ sqrt3_ne_zero, div_mul_cancel₀ _ sqrt3_ne_zero] at this
      linarith [abs_nonneg v.y]
    set s : ℝ := -2 * v.y / Real.sqrt 3; set t : ℝ := (1 + v.z) / 2
    have hs0 : 0 ≤ s := div_nonneg (by linarith) sqrt3_pos.le
    have hs1 : s ≤ 1 := by rw [div_le_one sqrt3_pos]; linarith [neg_abs_le v.y]
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith [neg_abs_le v.z]
    have ht1 : t ≤ 1 := by dsimp only [t]; linarith [le_abs_self v.z]
    have hp1 : t • (⟨1 / 2, -Real.sqrt 3 / 2, 1⟩ : HexagonalCyl) +
        (1 - t) • (⟨1 / 2, -Real.sqrt 3 / 2, -1⟩ : HexagonalCyl) ∈ convexHull ℝ F₀ :=
      convex_convexHull ℝ F₀ (subset_convexHull ℝ F₀ (by simp [F₀]))
        (subset_convexHull ℝ F₀ (by simp [F₀])) ht0 (sub_nonneg.mpr ht1) (by ring)
    have hp2 : t • (⟨1, 0, 1⟩ : HexagonalCyl) +
        (1 - t) • (⟨1, 0, -1⟩ : HexagonalCyl) ∈ convexHull ℝ F₀ :=
      convex_convexHull ℝ F₀ (subset_convexHull ℝ F₀ (by simp [F₀]))
        (subset_convexHull ℝ F₀ (by simp [F₀])) ht0 (sub_nonneg.mpr ht1) (by ring)
    convert convex_convexHull ℝ F₀ hp1 hp2 hs0 (sub_nonneg.mpr hs1) (by ring) using 1
    ext
    · change v.x = s * (t * (1 / 2) + (1 - t) * (1 / 2)) + (1 - s) * (t * 1 + (1 - t) * 1)
      rw [show v.x = 1 + v.y / Real.sqrt 3 by linarith]; dsimp only [s]; field_simp; ring
    · change v.y = s * (t * (-Real.sqrt 3 / 2) + (1 - t) * (-Real.sqrt 3 / 2)) +
        (1 - s) * (t * 0 + (1 - t) * 0)
      dsimp only [s]; field_simp; ring
    · change v.z = s * (t * 1 + (1 - t) * (-1)) + (1 - s) * (t * 1 + (1 - t) * (-1))
      dsimp only [t]; ring
  · rintro v (rfl | rfl | rfl | rfl) <;>
      rw [StrongDual.mem_absNormAttainmentSet_iff, norm_hexagonalExtremeFun] <;>
      first
      | exact ⟨HexagonalCyl.norm_eq_one_of_abs_half (by norm_num) abs_neg_sqrt3_half (by norm_num),
          by change 1 / 2 - -Real.sqrt 3 / 2 / Real.sqrt 3 = 1; field_simp; ring⟩
      | exact ⟨HexagonalCyl.norm_eq_one_of_abs_one_zero (by norm_num) rfl (by norm_num),
          by change (1 : ℝ) - 0 / Real.sqrt 3 = 1; norm_num⟩

/-- `hexagonalExtremeFun` is an extreme point of the dual closed unit ball of `HexagonalCyl`. -/
theorem hexagonalExtremeFun_mem_extremePoints :
    hexagonalExtremeFun ∈
      (Metric.closedBall (0 : StrongDual ℝ HexagonalCyl) 1).extremePoints ℝ := by
  let ev : HexagonalCyl → (StrongDual ℝ HexagonalCyl →ₗ[ℝ] ℝ) := fun v ↦
    { toFun := fun g ↦ g v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev_le : ∀ v : HexagonalCyl, ‖v‖ = 1 → ∀ g : StrongDual ℝ HexagonalCyl, ‖g‖ ≤ 1 →
      ev v g ≤ 1 := fun v hv g hg ↦
    (Real.le_norm_self _).trans <| (g.le_opNorm v).trans <| by simpa [hv] using hg
  refine mem_extremePoints_of_three_lin norm_hexagonalExtremeFun.le
    (ev ⟨1, 0, 1⟩) (ev ⟨1, 0, -1⟩) (ev ⟨1 / 2, -Real.sqrt 3 / 2, 1⟩)
    (hev_le _ (HexagonalCyl.norm_eq_one_of_abs_one_zero (by norm_num) rfl (by norm_num)))
    (hev_le _ (HexagonalCyl.norm_eq_one_of_abs_one_zero (by norm_num) rfl (by norm_num)))
    (hev_le _ (HexagonalCyl.norm_eq_one_of_abs_half (by norm_num) abs_neg_sqrt3_half (by norm_num)))
    (by change (1 : ℝ) - 0 / Real.sqrt 3 = 1; norm_num)
    (by change (1 : ℝ) - 0 / Real.sqrt 3 = 1; norm_num)
    (by change 1 / 2 - -Real.sqrt 3 / 2 / Real.sqrt 3 = 1; field_simp; ring)
    (fun g h1 h2 h3 ↦ by
      change g ⟨1, 0, 1⟩ = 1 at h1; change g ⟨1, 0, -1⟩ = 1 at h2
      change g ⟨1 / 2, -Real.sqrt 3 / 2, 1⟩ = 1 at h3
      have he1 : g ⟨1, 0, 0⟩ = 1 := by
        have : (⟨1, 0, 0⟩ : HexagonalCyl) = (1 / 2 : ℝ) • ⟨1, 0, 1⟩ + (1 / 2 : ℝ) • ⟨1, 0, -1⟩ := by
          ext <;> simp; norm_num
        rw [this, map_add, map_smul, map_smul, h1, h2]; norm_num
      have he3 : g ⟨0, 0, 1⟩ = 0 := by
        have : (⟨0, 0, 1⟩ : HexagonalCyl) = (1 / 2 : ℝ) • ⟨1, 0, 1⟩ - (1 / 2 : ℝ) • ⟨1, 0, -1⟩ := by
          ext <;> simp; norm_num
        rw [this, map_sub, map_smul, map_smul, h1, h2]; norm_num
      have he2 : g ⟨0, 1, 0⟩ = -(1 / Real.sqrt 3) := by
        have hdec : (⟨1 / 2, -Real.sqrt 3 / 2, 1⟩ : HexagonalCyl) =
            (1 / 2 : ℝ) • ⟨1, 0, 0⟩ + (-Real.sqrt 3 / 2 : ℝ) • ⟨0, 1, 0⟩ + ⟨0, 0, 1⟩ := by
          ext <;> simp
        rw [hdec, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he1, he3] at h3
        have : -(Real.sqrt 3 / 2) * g ⟨0, 1, 0⟩ = 1 / 2 := by linarith
        have hs := sqrt3_ne_zero; field_simp at this ⊢; linarith
      exact ContinuousLinearMap.ext fun v ↦ by
        have hdec : v = v.x • (⟨1, 0, 0⟩ : HexagonalCyl) + v.y • ⟨0, 1, 0⟩ + v.z • ⟨0, 0, 1⟩ := by
          ext <;> simp
        conv_lhs => rw [hdec]
        rw [map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          he1, he2, he3]
        change v.x * 1 + v.y * -(1 / Real.sqrt 3) + v.z * 0 = v.x - v.y / Real.sqrt 3; ring)

/-- The diagonal plane `{(x, y, z) ∈ HexagonalCyl | z = 2 * x}`. -/
@[expose] def hexagonalSubspaceDiag : Submodule ℝ HexagonalCyl where
  carrier := {v | v.z = 2 * v.x}
  zero_mem' := by change (0 : ℝ) = 2 * 0; norm_num
  add_mem' {u v} hu hv := by
    change u.z = 2 * u.x at hu; change v.z = 2 * v.x at hv
    change u.z + v.z = 2 * (u.x + v.x); linarith
  smul_mem' c {v} hv := by
    change v.z = 2 * v.x at hv; change c * v.z = 2 * (c * v.x); rw [hv]; ring

private lemma diag_norm_le_one_iff (v : hexagonalSubspaceDiag) :
    ‖v‖ ≤ 1 ↔ |v.1.x| ≤ 1 / 2 ∧ |v.1.y| ≤ Real.sqrt 3 / 2 := by
  change ‖v.1‖ ≤ 1 ↔ _
  rw [HexagonalCyl.norm_le_one_iff]
  have hz : |v.1.z| = 2 * |v.1.x| := by rw [v.2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨fun ⟨hy, _, hz1⟩ ↦ ⟨by linarith, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hy, ?_, by linarith⟩⟩
  have : |v.1.y| / Real.sqrt 3 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ sqrt3_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  linarith

private lemma diag_mem_extremePoints_of_abs {v : hexagonalSubspaceDiag}
    (hx : |v.1.x| = 1 / 2) (hy : |v.1.y| = Real.sqrt 3 / 2) :
    v ∈ (Metric.closedBall (0 : hexagonalSubspaceDiag) 1).extremePoints ℝ := by
  set sx : ℝ := 2 * v.1.x; set sy : ℝ := 2 / Real.sqrt 3 * v.1.y
  have hsx : |sx| = 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hx]; norm_num
  have hsy : |sy| = 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.sqrt 3), hy]; field_simp
  have hsx_mul : sx * v.1.x = 1 / 2 := by
    rw [show sx * v.1.x = 2 * |v.1.x| ^ 2 by dsimp only [sx]; rw [sq_abs]; ring, hx]; norm_num
  have hsy_mul : sy * v.1.y = Real.sqrt 3 / 2 := by
    rw [show sy * v.1.y = 2 / Real.sqrt 3 * |v.1.y| ^ 2 by dsimp only [sy]; rw [sq_abs]; ring, hy]
    field_simp
  let fx : hexagonalSubspaceDiag →ₗ[ℝ] ℝ := (HexagonalCyl.linFun (2 * sx) 0 0).comp
    hexagonalSubspaceDiag.subtype
  let fy : hexagonalSubspaceDiag →ₗ[ℝ] ℝ := (HexagonalCyl.linFun 0 (2 / Real.sqrt 3 * sy) 0).comp
    hexagonalSubspaceDiag.subtype
  have hfx : ∀ u : hexagonalSubspaceDiag, ‖u‖ ≤ 1 → fx u ≤ 1 := fun u hu ↦ by
    change 2 * sx * u.1.x + 0 * u.1.y + 0 * u.1.z ≤ 1
    linarith [(mul_le_abs_of_abs_eq_one hsx).trans ((diag_norm_le_one_iff u).mp hu).1]
  have hfy : ∀ u : hexagonalSubspaceDiag, ‖u‖ ≤ 1 → fy u ≤ 1 := fun u hu ↦ by
    change 0 * u.1.x + 2 / Real.sqrt 3 * sy * u.1.y + 0 * u.1.z ≤ 1
    have h1 := mul_le_mul_of_nonneg_left
      ((mul_le_abs_of_abs_eq_one hsy).trans ((diag_norm_le_one_iff u).mp hu).2)
      (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3)
    have h2 : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by field_simp
    linarith
  have hfxv : fx v = 1 := by
    change 2 * sx * v.1.x + 0 * v.1.y + 0 * v.1.z = 1; linarith [hsx_mul]
  have hfyv : fy v = 1 := by
    change 0 * v.1.x + 2 / Real.sqrt 3 * sy * v.1.y + 0 * v.1.z = 1
    rw [zero_mul, zero_add, zero_mul, add_zero, mul_assoc, hsy_mul]; field_simp
  refine mem_extremePoints_of_three_lin ((diag_norm_le_one_iff v).mpr ⟨hx.le, hy.le⟩)
    fx fy fx hfx hfy hfx hfxv hfyv hfxv fun u h1 h2 _ ↦ ?_
  change 2 * sx * u.1.x + 0 * u.1.y + 0 * u.1.z = 1 at h1
  change 0 * u.1.x + 2 / Real.sqrt 3 * sy * u.1.y + 0 * u.1.z = 1 at h2
  have hux : u.1.x = v.1.x := eq_of_sign_mul_eq hsx (by linarith)
  have huy : u.1.y = v.1.y := eq_of_sign_mul_eq hsy (by
    rw [hsy_mul]; have hs := sqrt3_ne_zero; field_simp at h2 ⊢; linarith)
  exact Subtype.ext (HexagonalCyl.ext hux huy (by rw [u.2, v.2, hux]))

/-- The closed unit ball of `hexagonalSubspaceDiag` has exactly four extreme points:
`±(1/2, √3/2, 1)` and `±(1/2, -√3/2, 1)`. -/
theorem extremePoints_closedBall_hexagonalSubspaceDiag :
    (Metric.closedBall (0 : hexagonalSubspaceDiag) 1).extremePoints ℝ =
      {⟨⟨1 / 2, Real.sqrt 3 / 2, 1⟩, by change (1 : ℝ) = 2 * (1 / 2); norm_num⟩,
       -⟨⟨1 / 2, Real.sqrt 3 / 2, 1⟩, by change (1 : ℝ) = 2 * (1 / 2); norm_num⟩,
       ⟨⟨1 / 2, -Real.sqrt 3 / 2, 1⟩, by change (1 : ℝ) = 2 * (1 / 2); norm_num⟩,
       -⟨⟨1 / 2, -Real.sqrt 3 / 2, 1⟩, by change (1 : ℝ) = 2 * (1 / 2); norm_num⟩} := by
  ext v; simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hv
    obtain ⟨hx_le, hy_le⟩ := (diag_norm_le_one_iff v).mp (mem_closedBall_zero_iff.mp hv.1)
    have hx_eq : |v.1.x| = 1 / 2 := by
      by_contra hne
      set ε : ℝ := 1 / 2 - |v.1.x|; have hε : 0 < ε := sub_pos.mpr (lt_of_le_of_ne hx_le hne)
      have hε_eq : |v.1.x| + ε = 1 / 2 := by dsimp [ε]; ring
      set w : hexagonalSubspaceDiag := ⟨⟨ε, 0, 2 * ε⟩, rfl⟩
      have hw0 : w = 0 := eq_zero_of_add_sub_mem_closedBall hv
        (mem_closedBall_zero_iff.mpr <| (diag_norm_le_one_iff _).mpr ⟨by
          change |v.1.x + ε| ≤ 1 / 2; linarith [abs_add_le v.1.x ε, abs_of_pos hε, hε_eq],
          by simpa [w] using hy_le⟩)
        (mem_closedBall_zero_iff.mpr <| (diag_norm_le_one_iff _).mpr ⟨by
          change |v.1.x - ε| ≤ 1 / 2; linarith [abs_sub v.1.x ε, abs_of_pos hε, hε_eq],
          by simpa [w] using hy_le⟩)
      exact hε.ne' (congrArg (fun p : hexagonalSubspaceDiag ↦ p.1.x) hw0)
    have hy_eq : |v.1.y| = Real.sqrt 3 / 2 := by
      by_contra hne
      set ε : ℝ := Real.sqrt 3 / 2 - |v.1.y|
      have hε : 0 < ε := sub_pos.mpr (lt_of_le_of_ne hy_le hne)
      have hε_eq : |v.1.y| + ε = Real.sqrt 3 / 2 := by dsimp [ε]; ring
      set w : hexagonalSubspaceDiag := ⟨⟨0, ε, 0⟩, by change (0 : ℝ) = 2 * 0; norm_num⟩
      have hw0 : w = 0 := eq_zero_of_add_sub_mem_closedBall hv
        (mem_closedBall_zero_iff.mpr <| (diag_norm_le_one_iff _).mpr ⟨by simpa [w] using hx_le, by
          change |v.1.y + ε| ≤ Real.sqrt 3 / 2
          linarith [abs_add_le v.1.y ε, abs_of_pos hε, hε_eq]⟩)
        (mem_closedBall_zero_iff.mpr <| (diag_norm_le_one_iff _).mpr ⟨by simpa [w] using hx_le, by
          change |v.1.y - ε| ≤ Real.sqrt 3 / 2
          linarith [abs_sub v.1.y ε, abs_of_pos hε, hε_eq]⟩)
      exact hε.ne' (congrArg (fun p : hexagonalSubspaceDiag ↦ p.1.y) hw0)
    simp only [Subtype.ext_iff, HexagonalCyl.ext_iff, Submodule.coe_neg,
      HexagonalCyl.neg_x, HexagonalCyl.neg_y, HexagonalCyl.neg_z, neg_neg, neg_div]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hx_eq with hx1 | hx1 <;>
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)).mp hy_eq with hy1 | hy1 <;>
    · have hz1 : v.1.z = 2 * v.1.x := v.2
      rw [hx1] at hz1; norm_num at hz1; simp [hx1, hy1, hz1]
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact diag_mem_extremePoints_of_abs (by norm_num)
        (by simp [abs_sqrt3_half, abs_neg_sqrt3_half])

/-- The restriction of `hexagonalExtremeFun` to `hexagonalSubspaceDiag` preserves norm `1`. -/
theorem norm_hexagonalExtremeFun_restrict :
    ‖hexagonalExtremeFun.comp hexagonalSubspaceDiag.subtypeL‖ = 1 := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [Real.norm_eq_abs, one_mul]
      change |v.1.x - v.1.y / Real.sqrt 3| ≤ ‖v.1‖
      exact abs_extremeFun_le_norm v.1) ?_
  let v₀ : hexagonalSubspaceDiag :=
    ⟨⟨1 / 2, -Real.sqrt 3 / 2, 1⟩, by change (1 : ℝ) = 2 * (1 / 2); norm_num⟩
  have hv₀_norm : ‖v₀‖ = 1 :=
    HexagonalCyl.norm_eq_one_of_abs_half (by norm_num) abs_neg_sqrt3_half (by norm_num)
  have hval : (hexagonalExtremeFun.comp hexagonalSubspaceDiag.subtypeL) v₀ = 1 := by
    change 1 / 2 - -Real.sqrt 3 / 2 / Real.sqrt 3 = 1; field_simp; ring
  have h := (hexagonalExtremeFun.comp hexagonalSubspaceDiag.subtypeL).le_opNorm v₀
  rw [hval, hv₀_norm, mul_one, Real.norm_eq_abs, abs_one] at h; exact h

/-- The norm-preserving restriction of `hexagonalExtremeFun` to `hexagonalSubspaceDiag` is not an
extreme point of the dual closed unit ball of `hexagonalSubspaceDiag`. -/
theorem hexagonalExtremeFun_restrict_notMem_extremePoints :
    hexagonalExtremeFun.comp hexagonalSubspaceDiag.subtypeL ∉
      (Metric.closedBall (0 : StrongDual ℝ hexagonalSubspaceDiag) 1).extremePoints ℝ := by
  let g : StrongDual ℝ hexagonalSubspaceDiag :=
    LinearMap.mkContinuous
      ({ toFun := fun v ↦ 2 * v.1.x
         map_add' := fun u v ↦ by change 2 * (u.1.x + v.1.x) = _; ring
         map_smul' := fun c v ↦ by change 2 * (c * v.1.x) = c * _; ring } :
        hexagonalSubspaceDiag →ₗ[ℝ] ℝ)
      1 fun v ↦ by
        rw [Real.norm_eq_abs, one_mul]
        change |2 * v.1.x| ≤ ‖v.1‖; rw [← v.2]; exact le_max_right _ _
  let h : StrongDual ℝ hexagonalSubspaceDiag :=
    LinearMap.mkContinuous
      ({ toFun := fun v ↦ -(2 / Real.sqrt 3) * v.1.y
         map_add' := fun u v ↦ by change -(2 / Real.sqrt 3) * (u.1.y + v.1.y) = _; ring
         map_smul' := fun c v ↦ by change -(2 / Real.sqrt 3) * (c * v.1.y) = c * _; ring } :
        hexagonalSubspaceDiag →ₗ[ℝ] ℝ)
      1 fun v ↦ by
        rw [Real.norm_eq_abs, one_mul]
        change |-(2 / Real.sqrt 3) * v.1.y| ≤ ‖v.1‖
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.sqrt 3)]
        exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hg_mem : g ∈ Metric.closedBall (0 : StrongDual ℝ hexagonalSubspaceDiag) 1 :=
    mem_closedBall_zero_iff.mpr (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  have hh_mem : h ∈ Metric.closedBall (0 : StrongDual ℝ hexagonalSubspaceDiag) 1 :=
    mem_closedBall_zero_iff.mpr (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  have hmid : (1 / 2 : ℝ) • g + (1 / 2 : ℝ) • h =
      hexagonalExtremeFun.comp hexagonalSubspaceDiag.subtypeL := by
    ext v
    change (1 / 2 : ℝ) * (2 * v.1.x) + (1 / 2 : ℝ) * (-(2 / Real.sqrt 3) * v.1.y) =
      v.1.x - v.1.y / Real.sqrt 3
    ring
  intro hext
  have hgeq : g = hexagonalExtremeFun.comp hexagonalSubspaceDiag.subtypeL :=
    (mem_extremePoints_iff_left.mp hext).2 g hg_mem h hh_mem
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
  let v₁ : hexagonalSubspaceDiag :=
    ⟨⟨1 / 2, Real.sqrt 3 / 2, 1⟩, by change (1 : ℝ) = 2 * (1 / 2); norm_num⟩
  have hval := congrArg (fun l : StrongDual ℝ hexagonalSubspaceDiag ↦ l v₁) hgeq
  change 2 * (1 / 2 : ℝ) = 1 / 2 - (Real.sqrt 3 / 2) / Real.sqrt 3 at hval
  rw [show Real.sqrt 3 / 2 / Real.sqrt 3 = 1 / 2 by field_simp] at hval; norm_num at hval

/-- `hexagonalExtremeFun` is an extreme unit functional on `HexagonalCyl` whose restriction to
`hexagonalSubspaceDiag` preserves the norm yet fails to be extreme in the dual closed unit ball
of the subspace. -/
theorem example_norm_preserving_restriction_not_extreme :
    hexagonalExtremeFun ∈ (Metric.closedBall (0 : StrongDual ℝ HexagonalCyl) 1).extremePoints ℝ ∧
    ‖hexagonalExtremeFun.comp hexagonalSubspaceDiag.subtypeL‖ = ‖hexagonalExtremeFun‖ ∧
    hexagonalExtremeFun.comp hexagonalSubspaceDiag.subtypeL ∉
      (Metric.closedBall (0 : StrongDual ℝ hexagonalSubspaceDiag) 1).extremePoints ℝ :=
  ⟨hexagonalExtremeFun_mem_extremePoints,
   norm_hexagonalExtremeFun_restrict.trans norm_hexagonalExtremeFun.symm,
   hexagonalExtremeFun_restrict_notMem_extremePoints⟩

end Papers.arxiv_2606_03701
