module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Didin, Vsevolod Voronov, "The
   chromatic number of Euclidean space with dense color classes", arXiv:2607.19946,
   https://arxiv.org/abs/2607.19946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19946.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.ENat

import Papers.arxiv_2607_19946.MainTheorem
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.Basic

/-!
# Open Questions: Pair-of-Balls Limit, Circle Unions, and Normed Bounds

This module formalizes Section 5 (`main.tex:513-568`) of Didin and Voronov (2026), *"The chromatic
number of Euclidean space with dense color classes"* (`arXiv:2607.19946`):

1. **Pair-of-balls neighborhoods `P_ε`**: defines `pairOrigin = (0, 0)`, `pairUnit = (1, 0)`,
   and `pairBallSet ε = Metric.ball pairOrigin ε ∪ Metric.ball pairUnit ε`. Proves monotonicity
   in `ε`, the unconditional lower bound `3 ≤ denseUnitChromaticNumber ↥(pairBallSet ε)` for
   `0 < ε`, and the unconditional upper bound `denseUnitChromaticNumber ↥(pairBallSet ε) ≤ 4`
   for `ε < 1/2`. Formalizes `Question1` and `Question1ThreeColorable`, proves that
   `lim_{ε → 0+} χ_ed(P_ε)` exists unconditionally in `{3, 4}` (`pairBallSet_limit_exists`), and
   characterizes when the limit equals `3` (`question1_three_iff`).
2. **Algebraically independent circle unions `W(X)`**: defines
   `circleUnion X = ⋃ x ∈ X, unitSphereAt x` and the open questions `Question2`,
   `Question2Countable`, and `Question2Coord` asking whether
   `denseUnitChromaticNumber ↥(circleUnion X) ≤ 3` when `X ⊂ ℝ²` has algebraically independent
   coordinates over `ℚ`. Constructs an explicit proper brick `7`-coloring `brickSevenColoring`
   of `ℝ²` and proves the conditional reduction `Question2Countable → χ_ed(ℝ²) ≤ 10` (and hence
   `Question2 → χ_ed(ℝ²) ≤ 10`).
3. **Upper bounds via dense color classes**: formalizes `Question3Euclidean`, `Question3Normed`,
   and `Question3Subset` for improving upper bounds on `χ` via `χ_ed`, proves their strict
   upper-bound consequences for `unitDistGraph` alongside the unconditional obstruction
   `¬ (χ_ed(E) < χ(E))`, and verifies the exact `n = 1` benchmark
   `denseUnitChromaticNumber (EuclideanSpace ℝ (Fin 1)) = 2`.

## Main declarations

- `Papers.arxiv_2607_19946.pairOrigin`, `Papers.arxiv_2607_19946.pairUnit`,
  `Papers.arxiv_2607_19946.pairBallSet`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_pairBallSet_mono`,
  `Papers.arxiv_2607_19946.three_le_denseUnitChromaticNumber_pairBallSet`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_pairBallSet_le_four`,
  `Papers.arxiv_2607_19946.Question1`, `Papers.arxiv_2607_19946.Question1ThreeColorable`,
  `Papers.arxiv_2607_19946.pairBallSet_limit_exists`,
  `Papers.arxiv_2607_19946.question1_three_iff`
- `Papers.arxiv_2607_19946.circleUnion`, `Papers.arxiv_2607_19946.dense_circleUnion`,
  `Papers.arxiv_2607_19946.isOpen_infinite_circleUnion`,
  `Papers.arxiv_2607_19946.Question2`, `Papers.arxiv_2607_19946.Question2Countable`,
  `Papers.arxiv_2607_19946.Question2Coord`, `Papers.arxiv_2607_19946.brickSevenColoring`,
  `Papers.arxiv_2607_19946.isProperUnitColoring_brickSevenColoring`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_real_two_le_ten_of_question2Countable`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_real_two_le_ten_of_question2`
- `Papers.arxiv_2607_19946.Question3Euclidean`, `Papers.arxiv_2607_19946.Question3Normed`,
  `Papers.arxiv_2607_19946.Question3Subset`,
  `Papers.arxiv_2607_19946.not_denseUnitChromaticNumber_lt_chromaticNumber`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_euclidean_one`

## Source correspondence

- `main.tex:520-535` (pair-of-balls question and bounds): `pairOrigin`, `pairUnit`,
  `pairBallSet`, `three_le_denseUnitChromaticNumber_pairBallSet`,
  `denseUnitChromaticNumber_pairBallSet_le_four`, `Question1`, `Question1ThreeColorable`,
  `pairBallSet_limit_exists`, `question1_three_iff`.
- `main.tex:543-557` (circle-union question and planar `10`-coloring corollary): `circleUnion`,
  `Question2`, `Question2Countable`, `Question2Coord`, `brickSevenColoring`,
  `isProperUnitColoring_brickSevenColoring`,
  `denseUnitChromaticNumber_real_two_le_ten_of_question2Countable`,
  `denseUnitChromaticNumber_real_two_le_ten_of_question2`.
- `main.tex:563-568` (upper bounds via dense color classes): `Question3Euclidean`,
  `Question3Normed`, `Question3Subset`, `not_denseUnitChromaticNumber_lt_chromaticNumber`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19946

open SimpleGraph
open scoped ENNReal Cardinal InnerProductSpace Topology

/-! ### Planar Coordinate Helpers -/

section PlanarHelpers

private lemma euclidean2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euclidean2_inner (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma euclidean2_norm_le_abs_add_abs (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ≤ |v 0| + |v 1| := by
  have heq : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  calc ‖v‖ = ‖v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ)‖ :=
        congrArg norm heq
    _ ≤ ‖v 0 • EuclideanSpace.single 0 (1 : ℝ)‖ + ‖v 1 • EuclideanSpace.single 1 (1 : ℝ)‖ :=
        norm_add_le _ _
    _ = |v 0| + |v 1| := by simp [norm_smul, Real.norm_eq_abs]

private lemma finite_quad_roots {A B C : ℝ} (hA : A ≠ 0) :
    {t : ℝ | A * t ^ 2 + B * t + C = 0}.Finite := by
  classical
  let P : Polynomial ℝ :=
    Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C
  have hP : P ≠ 0 := fun h0 ↦ by
    have hc : P.coeff 2 = 0 := by rw [h0]; simp
    simp [P, hA] at hc
  refine (Finset.finite_toSet P.roots.toFinset).subset fun t ht ↦ ?_
  have hroot : P.IsRoot t := by
    simp only [Polynomial.IsRoot.def, P, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact ht
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hroot)

private lemma finite_line_inter_unitSphereAt (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    {t : ℝ | z₀ + t • EuclideanSpace.single 0 (1 : ℝ) ∈ unitSphereAt x}.Finite := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let u : EuclideanSpace ℝ (Fin 2) := z₀ - x
  refine (finite_quad_roots (one_ne_zero : (1 : ℝ) ≠ 0)
    (B := 2 * u 0) (C := (u 0) ^ 2 + (u 1) ^ 2 - 1)).subset fun t ht ↦ ?_
  rw [Set.mem_ofPred_eq, mem_unitSphereAt_iff, _root_.dist_comm, dist_eq_norm] at ht
  have hsq : ‖z₀ + t • e₀ - x‖ ^ 2 = 1 := by rw [ht, one_pow]
  have heq : z₀ + t • e₀ - x = u + t • e₀ := by simp only [u]; abel
  rw [heq, euclidean2_norm_sq] at hsq
  have h0 : (u + t • e₀) 0 = u 0 + t := by simp [e₀]
  have h1 : (u + t • e₀) 1 = u 1 := by simp [e₀]
  change ((u + t • e₀) 0) ^ 2 + ((u + t • e₀) 1) ^ 2 = 1 at hsq
  rw [h0, h1] at hsq
  change 1 * t ^ 2 + 2 * u 0 * t + (u 0 ^ 2 + u 1 ^ 2 - 1) = 0
  linarith

private lemma unitSphereAt_inter_finite {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    (unitSphereAt a ∩ unitSphereAt b).Finite := by
  let d : EuclideanSpace ℝ (Fin 2) := b - a
  have hd_sq_pos : 0 < (d 0) ^ 2 + (d 1) ^ 2 := by
    rw [← euclidean2_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
  let c : ℝ := ((d 0) ^ 2 + (d 1) ^ 2) / 2
  have hrel : ∀ y ∈ unitSphereAt a ∩ unitSphereAt b,
      (y 0 - a 0) ^ 2 + (y 1 - a 1) ^ 2 = 1 ∧ (y 0 - a 0) * d 0 + (y 1 - a 1) * d 1 = c := by
    rintro y ⟨ha, hb⟩
    rw [mem_unitSphereAt_iff, _root_.dist_comm, dist_eq_norm] at ha hb
    have ha2 : ‖y - a‖ ^ 2 = 1 := by rw [ha, one_pow]
    have hb2 : ‖y - b‖ ^ 2 = 1 := by rw [hb, one_pow]
    have hyb : y - b = (y - a) - d := by simp only [d]; abel
    rw [hyb, norm_sub_sq_real, euclidean2_inner] at hb2
    simp only [euclidean2_norm_sq, PiLp.sub_apply] at ha2 hb2
    exact ⟨ha2, by dsimp only [c]; linarith⟩
  by_cases hd1 : d 1 ≠ 0
  · refine ((finite_quad_roots hd_sq_pos.ne' (B := -(2 * c * d 0)) (C := c ^ 2 - (d 1) ^ 2)).image
      (fun t ↦ a + WithLp.toLp 2 ![t, (c - t * d 0) / d 1])).subset fun y hy ↦ ?_
    obtain ⟨h1, h2⟩ := hrel y hy
    refine ⟨y 0 - a 0, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq]
      have hy1 : y 1 - a 1 = (c - (y 0 - a 0) * d 0) / d 1 := by rw [eq_div_iff hd1]; linarith
      rw [hy1, div_pow] at h1
      have hmul := congrArg (· * (d 1) ^ 2) h1
      field_simp [pow_ne_zero 2 hd1] at hmul; linarith
    · ext i; fin_cases i
      · simp
      · simp only [Fin.mk_one, PiLp.add_apply]
        change a 1 + (c - (y 0 - a 0) * d 0) / d 1 = y 1
        field_simp [hd1]; linarith
  · push Not at hd1
    have hd0 : d 0 ≠ 0 := fun h0 ↦ by rw [h0, hd1] at hd_sq_pos; linarith
    refine ((finite_quad_roots hd_sq_pos.ne' (B := -(2 * c * d 1)) (C := c ^ 2 - (d 0) ^ 2)).image
      (fun t ↦ a + WithLp.toLp 2 ![(c - t * d 1) / d 0, t])).subset fun y hy ↦ ?_
    obtain ⟨h1, h2⟩ := hrel y hy
    refine ⟨y 1 - a 1, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq]
      have hy0 : y 0 - a 0 = (c - (y 1 - a 1) * d 1) / d 0 := by rw [eq_div_iff hd0]; linarith
      rw [hy0, div_pow] at h1
      have hmul := congrArg (· * (d 0) ^ 2) h1
      field_simp [pow_ne_zero 2 hd0] at hmul; linarith
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply]
        change a 0 + (c - (y 1 - a 1) * d 1) / d 0 = y 0
        field_simp [hd0]; linarith
      · simp

private lemma exists_coloring_of_denseUnitChromaticNumber_le {E : Type*} [MetricSpace E] {m : ℕ}
    (hle : denseUnitChromaticNumber E ≤ m) :
    ∃ (k : ℕ) (_ : k ≤ m) (c : E → Fin k),
      IsProperUnitColoring c ∧ IsEverywhereDenseColoring c := by
  by_contra h
  push Not at h
  have hge : ((m + 1 : ℕ) : ℕ∞) ≤ denseUnitChromaticNumber E :=
    le_denseUnitChromaticNumber_iff.mpr fun k c hp hd ↦ by
      have hlt : m < k := by by_contra hle'; exact h k (not_lt.mp hle') c hp hd
      exact_mod_cast Nat.succ_le_of_lt hlt
  exact not_le_of_gt (by exact_mod_cast Nat.lt_succ_self m : (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞))
    (hge.trans hle)

end PlanarHelpers

/-! ### 1. Pair-of-Balls Neighborhoods -/

section Question1

/-- The origin `v₀ = (0, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pairOrigin : EuclideanSpace ℝ (Fin 2) := 0

/-- Definitional expansion of `pairOrigin`. -/
theorem pairOrigin_def : pairOrigin = (0 : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Coordinate evaluation of `pairOrigin`. -/
@[simp, grind =]
theorem pairOrigin_apply (i : Fin 2) : pairOrigin i = 0 := rfl

/-- The first standard basis point `v₁ = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pairUnit : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional expansion of `pairUnit`. -/
theorem pairUnit_def : pairUnit = EuclideanSpace.single 0 (1 : ℝ) := rfl

/-- First coordinate of `pairUnit`. -/
@[simp, grind =]
theorem pairUnit_apply_zero : pairUnit 0 = 1 := by simp [pairUnit_def]

/-- Second coordinate of `pairUnit`. -/
@[simp, grind =]
theorem pairUnit_apply_one : pairUnit 1 = 0 := by simp [pairUnit_def]

/-- The centers `pairOrigin` and `pairUnit` lie at Euclidean distance `1`. -/
theorem dist_pairOrigin_pairUnit : Dist.dist pairOrigin pairUnit = 1 := by
  rw [pairOrigin_def, pairUnit_def, dist_zero_left]; simp

/-- The union `P_ε = U_ε(v₀) ∪ U_ε(v₁)` of open balls of radius `ε` around `(0, 0)` and `(1, 0)`
in the Euclidean plane. -/
noncomputable def pairBallSet (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball pairOrigin ε ∪ Metric.ball pairUnit ε

/-- Definitional expansion of `pairBallSet`. -/
theorem pairBallSet_def (ε : ℝ) :
    pairBallSet ε = Metric.ball pairOrigin ε ∪ Metric.ball pairUnit ε := rfl

/-- Membership characterization for `pairBallSet`. -/
@[simp, grind =]
theorem mem_pairBallSet_iff {ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ pairBallSet ε ↔ Dist.dist x pairOrigin < ε ∨ Dist.dist x pairUnit < ε := Iff.rfl

/-- `pairBallSet ε` is open in `EuclideanSpace ℝ (Fin 2)` for every `ε : ℝ`. -/
theorem isOpen_pairBallSet (ε : ℝ) : IsOpen (pairBallSet ε) :=
  Metric.isOpen_ball.union Metric.isOpen_ball

/-- Every nonempty open subset of `↥(pairBallSet ε)` is infinite. -/
theorem isOpen_infinite_pairBallSet (ε : ℝ) {U : Set ↥(pairBallSet ε)}
    (hUo : IsOpen U) (hUne : U.Nonempty) : U.Infinite :=
  (isOpen_infinite_euclidean (by decide : 0 < 2)
    ((isOpen_pairBallSet ε).isOpenMap_subtype_val U hUo) (hUne.image _)).of_image Subtype.val

/-- Monotonicity of `denseUnitChromaticNumber ↥(pairBallSet ε)` with respect to `ε`. -/
theorem denseUnitChromaticNumber_pairBallSet_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    denseUnitChromaticNumber ↥(pairBallSet ε₁) ≤ denseUnitChromaticNumber ↥(pairBallSet ε₂) := by
  refine le_denseUnitChromaticNumber_iff.mpr fun k c hp hd ↦ ?_
  have hsub : pairBallSet ε₁ ⊆ pairBallSet ε₂ :=
    Set.union_subset_union (Metric.ball_subset_ball hε) (Metric.ball_subset_ball hε)
  refine denseUnitChromaticNumber_le_of_coloring
    (c := fun x : ↥(pairBallSet ε₁) ↦ c ⟨x.1, hsub x.2⟩)
    (fun x y hxy ↦ hp (x := ⟨x.1, hsub x.2⟩) (y := ⟨y.1, hsub y.2⟩) hxy) fun i ↦ ?_
  refine dense_iff_inter_open.mpr fun U hUo ⟨x₀, hx₀⟩ ↦ ?_
  obtain ⟨y, ⟨x, hxU, hxy⟩, hyc⟩ := (hd i).inter_open_nonempty
    (Subtype.val ⁻¹' (Subtype.val '' U))
    (((isOpen_pairBallSet ε₁).isOpenMap_subtype_val U hUo).preimage continuous_subtype_val)
    ⟨⟨x₀.1, hsub x₀.2⟩, ⟨x₀, hx₀, rfl⟩⟩
  have hy_eq : (⟨x.1, hsub x.2⟩ : ↥(pairBallSet ε₂)) = y := Subtype.ext hxy
  exact ⟨x, hxU, by change c ⟨x.1, hsub x.2⟩ = i; rwa [hy_eq]⟩

private lemma exists_common_unit_neighbor_in_pairUnit_ball {ε h : ℝ}
    (hh_pos : 0 < h) (hh_eps : h ≤ ε / 8) (hh_one : h ≤ 1 / 8)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ < h)
    (hq : ‖q - (p + h • EuclideanSpace.single 1 (1 : ℝ))‖ < h * h) :
    ∃ y ∈ Metric.ball pairUnit ε, Dist.dist y p = 1 ∧ Dist.dist y q = 1 := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hhe₁ : ‖h • e₁‖ = h := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos, show ‖e₁‖ = 1 by simp [e₁], mul_one]
  have hh_sq_le : h * h ≤ h / 8 := by nlinarith only [hh_pos, hh_one]
  have hq_norm : ‖q‖ < 3 * h := by
    have htri : ‖q‖ ≤ ‖q - (p + h • e₁)‖ + (‖p‖ + ‖h • e₁‖) := by
      calc ‖q‖ = dist q 0 := (dist_zero_right q).symm
        _ ≤ dist q (p + h • e₁) + dist (p + h • e₁) 0 := dist_triangle q _ 0
        _ = ‖q - (p + h • e₁)‖ + ‖p + h • e₁‖ := by rw [dist_eq_norm, dist_zero_right]
        _ ≤ ‖q - (p + h • e₁)‖ + (‖p‖ + ‖h • e₁‖) := add_le_add le_rfl (norm_add_le _ _)
    linarith [hq, hp, hhe₁, hh_sq_le, hh_pos]
  let d : EuclideanSpace ℝ (Fin 2) := q - p
  have hd_approx : ‖d - h • e₁‖ < h * h := by
    have heq : d - h • e₁ = q - (p + h • e₁) := by simp only [d]; abel
    rwa [heq]
  have hd0_abs : |d 0| < h * h := by
    have hle : |(d - h • e₁) 0| ≤ ‖d - h • e₁‖ := PiLp.norm_apply_le (d - h • e₁) (0 : Fin 2)
    have hc : (d - h • e₁) 0 = d 0 := by simp [e₁]
    exact hc ▸ hle.trans_lt hd_approx
  have hd1_abs : |d 1 - h| < h * h := by
    have hle : |(d - h • e₁) 1| ≤ ‖d - h • e₁‖ := PiLp.norm_apply_le (d - h • e₁) (1 : Fin 2)
    have hc : (d - h • e₁) 1 = d 1 - h := by simp [e₁]
    exact hc ▸ hle.trans_lt hd_approx
  let r : ℝ := ‖d‖
  let d0 : ℝ := d 0
  let d1 : ℝ := d 1
  have hr_sq : r ^ 2 = d0 ^ 2 + d1 ^ 2 := euclidean2_norm_sq d
  have hd1_bounds : 7 * h / 8 < d1 ∧ d1 < 9 * h / 8 := by
    rw [abs_lt] at hd1_abs; constructor <;> linarith
  have hd1_le : |d1| ≤ r := PiLp.norm_apply_le d (1 : Fin 2)
  have hd1_pos : 0 < d1 := by linarith [hd1_bounds.1, hh_pos]
  have hr_gt : 7 * h / 8 < r := by linarith [abs_of_pos hd1_pos]
  have hr_pos : 0 < r := by linarith [hr_gt, hh_pos]
  have hr_lt : r < 9 * h / 8 := by
    have htri : r ≤ ‖d - h • e₁‖ + ‖h • e₁‖ := by
      calc ‖d‖ = ‖(d - h • e₁) + h • e₁‖ := by simp
        _ ≤ ‖d - h • e₁‖ + ‖h • e₁‖ := norm_add_le _ _
    linarith [hd_approx, hhe₁, hh_sq_le]
  let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d1 / r, -d0 / r]
  have hn_norm : ‖n‖ = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 := by
      rw [euclidean2_norm_sq]
      change (d1 / r) ^ 2 + (-d0 / r) ^ 2 = 1
      field_simp [hr_pos.ne']; linarith [hr_sq]
    nlinarith only [hsq, norm_nonneg n]
  have hdn_inner : ⟪d, n⟫_ℝ = 0 := by
    rw [euclidean2_inner]
    change d0 * (d1 / r) + d1 * (-d0 / r) = 0
    field_simp [hr_pos.ne']; ring
  have hr_diff_nn : 0 ≤ r - d1 := by linarith [abs_of_pos hd1_pos]
  have hr_diff_bound : r - d1 < 8 * h ^ 3 / 7 := by
    have hsq : (r - d1) * (r + d1) = d0 ^ 2 := by linarith [hr_sq]
    have hd0_lt : d0 ^ 2 < h ^ 4 := by
      obtain ⟨h0_lo, h0_hi⟩ := abs_lt.mp hd0_abs; nlinarith only [h0_lo, h0_hi]
    have hsum_gt : 7 * h / 4 < r + d1 := by linarith [hr_gt, hd1_bounds.1]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 7)]
    nlinarith only [hsq, hd0_lt, hsum_gt, hr_diff_nn, hh_pos]
  have hn0_diff : |n 0 - 1| < h / 4 := by
    have heq : n 0 - 1 = -((r - d1) / r) := by
      change d1 / r - 1 = _; field_simp [hr_pos.ne']; ring
    have hh3 : h ^ 3 ≤ h ^ 2 / 8 := by nlinarith only [hh_pos, hh_one]
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hr_diff_nn hr_pos.le),
      div_lt_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith only [hr_diff_bound, hr_gt, hh_pos, hh3]
  have hn1_diff : |n 1| < 2 * h := by
    change |-d0 / r| < 2 * h
    rw [abs_div, abs_neg, abs_of_pos hr_pos, div_lt_iff₀ hr_pos]
    nlinarith only [hd0_abs, hr_gt, hh_pos, hh_one]
  let s : ℝ := Real.sqrt (1 - r ^ 2 / 4)
  have hs_arg_pos : 0 < 1 - r ^ 2 / 4 := by nlinarith only [hr_pos, hr_lt, hh_pos, hh_one]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_arg_pos
  have hs_sq : s ^ 2 = 1 - r ^ 2 / 4 := Real.sq_sqrt hs_arg_pos.le
  have hs_lt_one : s < 1 := by nlinarith only [hs_sq, hs_pos, hr_pos]
  have hs_diff : 1 - s < h / 8 := by
    have hprod : (1 - s) * (1 + s) = r ^ 2 / 4 := by linarith [hs_sq]
    have h1s : 1 < 1 + s := by linarith [hs_pos]
    have hr_sq_lt : r ^ 2 / 4 < h / 8 := by nlinarith only [hr_pos, hr_lt, hh_pos, hh_one]
    nlinarith only [hprod, h1s, hr_sq_lt]
  let y : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (p + q) + s • n
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdecomp : y - pairUnit = (1 / 2 : ℝ) • (p + q) + (s - 1) • n + (n - pairUnit) := by
      dsimp only [y]; rw [sub_smul, one_smul]; abel
    have h1 : ‖(1 / 2 : ℝ) • (p + q)‖ < 2 * h := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_add_le p q, hp, hq_norm]
    have h2 : ‖(s - 1) • n‖ < h / 8 := by
      rw [norm_smul, Real.norm_eq_abs, hn_norm, mul_one, abs_sub_comm,
        abs_of_pos (sub_pos.mpr hs_lt_one)]
      exact hs_diff
    have h3 : ‖n - pairUnit‖ < h / 4 + 2 * h := by
      have hle := euclidean2_norm_le_abs_add_abs (n - pairUnit)
      have hc0 : (n - pairUnit) 0 = n 0 - 1 := by simp [pairUnit_apply_zero]
      have hc1 : (n - pairUnit) 1 = n 1 := by simp [pairUnit_apply_one]
      rw [hc0, hc1] at hle; linarith [hn0_diff, hn1_diff]
    have htri : ‖y - pairUnit‖ ≤
        ‖(1 / 2 : ℝ) • (p + q)‖ + ‖(s - 1) • n‖ + ‖n - pairUnit‖ := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [h1, h2, h3, htri, hh_eps, hh_pos]
  · rw [dist_eq_norm]
    have hdiff : y - p = (1 / 2 : ℝ) • d + s • n := by dsimp only [y, d]; module
    have hsq : ‖y - p‖ ^ 2 = 1 := by
      rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hs_pos, hn_norm, mul_one,
        inner_smul_left, inner_smul_right, hdn_inner]
      change (1 / 2 * r) ^ 2 + 2 * (1 / 2 * (s * 0)) + s ^ 2 = 1
      linarith [hs_sq]
    nlinarith only [hsq, norm_nonneg (y - p)]
  · rw [dist_eq_norm]
    have hdiff : y - q = -(1 / 2 : ℝ) • d + s • n := by dsimp only [y, d]; module
    have hsq : ‖y - q‖ ^ 2 = 1 := by
      rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, norm_neg, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hs_pos,
        hn_norm, mul_one, inner_smul_left, inner_smul_right, hdn_inner]
      change (1 / 2 * r) ^ 2 + 2 * (-(1 / 2) * (s * 0)) + s ^ 2 = 1
      linarith [hs_sq]
    nlinarith only [hsq, norm_nonneg (y - q)]

private lemma pairBallSet_two_colors {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    {c : ↥(pairBallSet ε) → Fin k} (hp : IsProperUnitColoring c) (hlt : ¬ (3 ≤ (k : ℕ∞))) :
    ∃ i₀ i₁ : Fin k, ∀ z : ↥(pairBallSet ε), c z = i₀ ∨ c z = i₁ := by
  have hk_lt : k < 3 := by exact_mod_cast not_le.mp hlt
  have h0_mem : pairOrigin ∈ pairBallSet ε := Or.inl (Metric.mem_ball_self hε)
  have h1_mem : pairUnit ∈ pairBallSet ε := Or.inr (Metric.mem_ball_self hε)
  have hk_pos : 0 < k := (c ⟨pairOrigin, h0_mem⟩).pos
  have hk2 : k = 2 := by
    by_cases hk1 : k = 1
    · subst hk1
      exact absurd (Subsingleton.elim (α := Fin 1) _ _)
        (hp (x := ⟨pairOrigin, h0_mem⟩) (y := ⟨pairUnit, h1_mem⟩) dist_pairOrigin_pairUnit)
    · omega
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun z ↦ ?_⟩
  rcases (by omega : (c z).val = 0 ∨ (c z).val = 1) with h0 | h1
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext h1)

private lemma ball_center_subset_pairBallSet {ε h : ℝ}
    (hh_pos : 0 < h) (hh_eps : h ≤ ε / 8) (hh_one : h ≤ 1 / 8)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ < h) :
    Metric.ball (p + h • EuclideanSpace.single 1 (1 : ℝ)) (h * h) ⊆ pairBallSet ε := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [mem_pairBallSet_iff]
  left
  rw [pairOrigin_def, dist_zero_right]
  have he₁ : ‖(h • EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = h := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos, PiLp.norm_single,
      Real.norm_eq_abs, abs_one, mul_one]
  have hh_sq_lt : h * h < h := by nlinarith only [hh_pos, hh_one]
  have htri : ‖z‖ ≤ ‖z - (p + h • EuclideanSpace.single 1 (1 : ℝ))‖ +
      (‖p‖ + ‖(h • EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖) := by
    calc ‖z‖ = Dist.dist z 0 := (dist_zero_right z).symm
      _ ≤ Dist.dist z (p + h • EuclideanSpace.single 1 (1 : ℝ)) +
          Dist.dist (p + h • EuclideanSpace.single 1 (1 : ℝ)) 0 := dist_triangle z _ 0
      _ = ‖z - (p + h • EuclideanSpace.single 1 (1 : ℝ))‖ +
          ‖p + h • EuclideanSpace.single 1 (1 : ℝ)‖ := by rw [dist_eq_norm, dist_zero_right]
      _ ≤ ‖z - (p + h • EuclideanSpace.single 1 (1 : ℝ))‖ +
          (‖p‖ + ‖(h • EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖) :=
        add_le_add le_rfl (norm_add_le _ _)
  calc ‖z‖ ≤ ‖z - (p + h • EuclideanSpace.single 1 (1 : ℝ))‖ +
        (‖p‖ + ‖(h • EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖) := htri
    _ < h * h + (h + h) :=
      add_lt_add hz (add_lt_add_of_lt_of_le hp (le_of_eq he₁))
    _ < h + (h + h) := by linarith [hh_sq_lt]
    _ ≤ 3 * (ε / 8) := by linarith [hh_eps]
    _ < ε := by linarith [hh_pos, hh_eps]

private lemma pairBallSet_two_color_contradiction {ε h : ℝ} (hε : 0 < ε)
    (hh_pos : 0 < h) (hh_eps : h ≤ ε / 8) (hh_one : h ≤ 1 / 8)
    {k : ℕ} {c : ↥(pairBallSet ε) → Fin k} (hp : IsProperUnitColoring c)
    (hd : IsEverywhereDenseColoring c) (i₀ i₁ : Fin k)
    (hcol_cases : ∀ z : ↥(pairBallSet ε), c z = i₀ ∨ c z = i₁) : False := by
  have h0_mem : pairOrigin ∈ pairBallSet ε :=
    mem_pairBallSet_iff.mpr (Or.inl (Metric.mem_ball_self hε))
  let U₀ : Set ↥(pairBallSet ε) := Subtype.val ⁻¹' Metric.ball pairOrigin h
  have hU₀_open : IsOpen U₀ := Metric.isOpen_ball.preimage continuous_subtype_val
  have hU₀_ne : U₀.Nonempty :=
    ⟨⟨pairOrigin, h0_mem⟩, (Metric.mem_ball_self hh_pos : pairOrigin ∈ Metric.ball pairOrigin h)⟩
  obtain ⟨p, hpU₀, hcp⟩ := (hd i₀).inter_open_nonempty U₀ hU₀_open hU₀_ne
  have hcp_eq : c p = i₀ := hcp
  have hp_norm : ‖p.1‖ < h := by
    have hpB : p.1 ∈ Metric.ball pairOrigin h := hpU₀
    rwa [Metric.mem_ball, pairOrigin_def, dist_zero_right] at hpB
  have hball1_sub := ball_center_subset_pairBallSet hh_pos hh_eps hh_one hp_norm
  let center₁ : EuclideanSpace ℝ (Fin 2) := p.1 + h • EuclideanSpace.single 1 (1 : ℝ)
  have hc1_mem : center₁ ∈ pairBallSet ε :=
    hball1_sub (Metric.mem_ball_self (mul_pos hh_pos hh_pos))
  let U₁ : Set ↥(pairBallSet ε) := Subtype.val ⁻¹' Metric.ball center₁ (h * h)
  have hU₁_open : IsOpen U₁ := Metric.isOpen_ball.preimage continuous_subtype_val
  have hU₁_ne : U₁.Nonempty :=
    ⟨⟨center₁, hc1_mem⟩, (Metric.mem_ball_self (mul_pos hh_pos hh_pos) :
      center₁ ∈ Metric.ball center₁ (h * h))⟩
  obtain ⟨q, hqU₁, hcq⟩ := (hd i₁).inter_open_nonempty U₁ hU₁_open hU₁_ne
  have hcq_eq : c q = i₁ := hcq
  have hq_dist : ‖q.1 - (p.1 + h • EuclideanSpace.single 1 (1 : ℝ))‖ < h * h := by
    have hqB : q.1 ∈ Metric.ball center₁ (h * h) := hqU₁
    rwa [Metric.mem_ball, dist_eq_norm] at hqB
  have hy_ex := @exists_common_unit_neighbor_in_pairUnit_ball ε h
    hh_pos hh_eps hh_one p.1 q.1 hp_norm hq_dist
  rcases hy_ex with ⟨y, hy_ball, hyp, hyq⟩
  have hy_mem : y ∈ pairBallSet ε := mem_pairBallSet_iff.mpr (Or.inr hy_ball)
  have hyp' : Dist.dist (⟨y, hy_mem⟩ : ↥(pairBallSet ε)) p = 1 :=
    (Subtype.dist_eq (⟨y, hy_mem⟩ : ↥(pairBallSet ε)) p).trans hyp
  have hyq' : Dist.dist (⟨y, hy_mem⟩ : ↥(pairBallSet ε)) q = 1 :=
    (Subtype.dist_eq (⟨y, hy_mem⟩ : ↥(pairBallSet ε)) q).trans hyq
  rcases hcol_cases ⟨y, hy_mem⟩ with hy0 | hy1
  · exact hp hyp' (hy0.trans hcp_eq.symm)
  · exact hp hyq' (hy1.trans hcq_eq.symm)

/-- Unconditional lower bound: for every `ε > 0`, at least three dense colors are needed to
properly color `pairBallSet ε`. -/
theorem three_le_denseUnitChromaticNumber_pairBallSet {ε : ℝ} (hε : 0 < ε) :
    3 ≤ denseUnitChromaticNumber ↥(pairBallSet ε) := by
  refine le_denseUnitChromaticNumber_iff.mpr fun k c hp hd ↦ ?_
  by_contra hlt
  obtain ⟨i₀, i₁, hcol_cases⟩ := pairBallSet_two_colors hε hp hlt
  exact pairBallSet_two_color_contradiction hε (lt_min (by positivity) (by norm_num))
    (min_le_left _ _) (min_le_right _ _) hp hd i₀ i₁ hcol_cases

private lemma exists_dense_disjoint_pair_in_ball (u : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    ∃ D₁ D₂ : Set (EuclideanSpace ℝ (Fin 2)),
      D₁ ⊆ Metric.ball u ε ∧ D₂ ⊆ Metric.ball u ε ∧
      D₁.Countable ∧ D₂.Countable ∧ Disjoint D₁ D₂ ∧
      (∀ W : Set (EuclideanSpace ℝ (Fin 2)),
        IsOpen W → (W ∩ Metric.ball u ε).Nonempty → (W ∩ D₁).Nonempty) ∧
      (∀ W : Set (EuclideanSpace ℝ (Fin 2)),
        IsOpen W → (W ∩ Metric.ball u ε).Nonempty → (W ∩ D₂).Nonempty) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball u ε
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ↥U
  have hinf : ∀ V : Set ↥U, IsOpen V → V.Nonempty → V.Infinite := fun V hVo hVne ↦
    (isOpen_infinite_euclidean (by decide : 0 < 2)
      (Metric.isOpen_ball.isOpenMap_subtype_val V hVo) (hVne.image _)).of_image Subtype.val
  obtain ⟨E, hE_sub, hE_dense, hE_disj⟩ :=
    exists_partition_dense_subsets hinf hSd (by decide : 0 < 2)
  refine ⟨Subtype.val '' E 0, Subtype.val '' E 1,
    Subtype.coe_image_subset U _, Subtype.coe_image_subset U _,
    (hSc.mono (hE_sub 0)).image _, (hSc.mono (hE_sub 1)).image _,
    Set.disjoint_image_of_injective Subtype.val_injective (hE_disj (by decide)), ?_, ?_⟩
  · intro W hWo ⟨z, hzW, hzU⟩
    obtain ⟨y, hyV, hyE⟩ := (hE_dense 0).inter_open_nonempty (Subtype.val ⁻¹' W)
      (hWo.preimage continuous_subtype_val) ⟨⟨z, hzU⟩, hzW⟩
    exact ⟨y.1, hyV, ⟨y, hyE, rfl⟩⟩
  · intro W hWo ⟨z, hzW, hzU⟩
    obtain ⟨y, hyV, hyE⟩ := (hE_dense 1).inter_open_nonempty (Subtype.val ⁻¹' W)
      (hWo.preimage continuous_subtype_val) ⟨⟨z, hzU⟩, hzW⟩
    exact ⟨y.1, hyV, ⟨y, hyE, rfl⟩⟩

private noncomputable def circleInterSet (A B : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ a ∈ A, ⋃ b ∈ B, (unitSphereAt a ∩ unitSphereAt b)

private lemma countable_circleInterSet {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hAc : A.Countable) (hBc : B.Countable) (hdisj : Disjoint A B) :
    (circleInterSet A B).Countable :=
  Set.Countable.biUnion hAc fun a ha ↦ Set.Countable.biUnion hBc fun b hb ↦
    (unitSphereAt_inter_finite (hdisj.ne_of_mem (a := a) (b := b) ha hb)).countable

private noncomputable def pairSeq (U₀ U₁ D₀ D₁ D₂ D₃ : Set (EuclideanSpace ℝ (Fin 2))) :
    ℕ → Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))
  | 0 => (D₀, D₂)
  | k + 1 =>
      let prev := pairSeq U₀ U₁ D₀ D₁ D₂ D₃ k
      (prev.1 ∪ (circleInterSet prev.2 D₃ ∩ (U₁ \ D₁)),
       prev.2 ∪ (circleInterSet prev.1 D₁ ∩ (U₀ \ D₃)))

private lemma mem_shiftedLayer_or_circleInter
    {U A D : Set (EuclideanSpace ℝ (Fin 2))} {z : EuclideanSpace ℝ (Fin 2)}
    (hzU : z ∈ U) (hz0 : z ∉ shiftedLayer U A) (hz1 : z ∉ shiftedLayer U D) :
    ∃ a ∈ A, ∃ b ∈ D, z ∈ unitSphereAt a ∩ unitSphereAt b := by
  have hA : ∃ a ∈ A, Dist.dist z a = 1 := by
    by_contra hno; push Not at hno; exact hz0 (mem_shiftedLayer_iff.mpr (Or.inr ⟨hzU, hno⟩))
  have hD : ∃ b ∈ D, Dist.dist z b = 1 := by
    by_contra hno; push Not at hno; exact hz1 (mem_shiftedLayer_iff.mpr (Or.inr ⟨hzU, hno⟩))
  obtain ⟨a, ha, had⟩ := hA
  obtain ⟨b, hb, hbd⟩ := hD
  exact ⟨a, ha, b, hb, mem_unitSphereAt_iff.mpr (by rwa [_root_.dist_comm]),
    mem_unitSphereAt_iff.mpr (by rwa [_root_.dist_comm])⟩

private lemma dense_subtype_shiftedLayer {P U V Y : Set (EuclideanSpace ℝ (Fin 2))}
    (hPo : IsOpen P) (hUo : IsOpen U) (hPUV : P ⊆ U ∪ V) (hY_count : Y.Countable)
    (hY_dense_V : ∀ W : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen W → (W ∩ V).Nonempty → (W ∩ Y).Nonempty) :
    Dense (Subtype.val ⁻¹' shiftedLayer U Y : Set ↥P) := by
  refine dense_iff_inter_open.mpr fun W hWo hWne ↦ ?_
  have hval_open : IsOpen (Subtype.val '' W) := hPo.isOpenMap_subtype_val W hWo
  obtain ⟨w₀, hw₀W⟩ := hWne
  have hw₀_mem : w₀.1 ∈ Subtype.val '' W := ⟨w₀, hw₀W, rfl⟩
  rcases hPUV w₀.2 with hw₀U | hw₀V
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hval_open.inter hUo) w₀.1 ⟨hw₀_mem, hw₀U⟩
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ w₀.1 + t • pairUnit
    let bad : Set ℝ := ⋃ x ∈ Y, {t : ℝ | φ t ∈ unitSphereAt x}
    have hbad_count : bad.Countable :=
      Set.Countable.biUnion hY_count fun x _ ↦ (finite_line_inter_unitSphereAt w₀.1 x).countable
    have hIoo_uncount : ¬ (Set.Ioo 0 r).Countable := fun hc ↦ by
      have hle : #(Set.Ioo 0 r) ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hc
      rw [Cardinal.mk_Ioo_real hr] at hle
      exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
    have hex : ∃ t ∈ Set.Ioo 0 r, t ∉ bad := by
      by_contra hsub; push Not at hsub; exact hIoo_uncount (hbad_count.mono hsub)
    obtain ⟨t, htIoo, ht_not_bad⟩ := hex
    have hφ_ball : φ t ∈ Metric.ball w₀.1 r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : φ t - w₀.1 = t • pairUnit := by simp only [φ]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos htIoo.1,
        show ‖pairUnit‖ = 1 by simp [pairUnit_def], mul_one]
      exact htIoo.2
    obtain ⟨⟨w, hwW, hφ_eq⟩, hφU⟩ := hball hφ_ball
    refine ⟨w, hwW, ?_⟩
    change w.1 ∈ shiftedLayer U Y
    rw [hφ_eq, mem_shiftedLayer_iff]
    refine Or.inr ⟨hφU, fun x hx hd ↦ ht_not_bad (Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩)⟩
    rw [Set.mem_ofPred_eq, mem_unitSphereAt_iff, _root_.dist_comm]
    exact hd
  · obtain ⟨y, ⟨w, hwW, hy_eq⟩, hyY⟩ :=
      hY_dense_V (Subtype.val '' W) hval_open ⟨w₀.1, hw₀_mem, hw₀V⟩
    refine ⟨w, hwW, ?_⟩
    change w.1 ∈ shiftedLayer U Y
    rw [hy_eq, mem_shiftedLayer_iff]
    exact Or.inl hyY

/-- Unconditional upper bound: for every `ε < 1 / 2` (in particular, `0 < ε < 1 / 2`), four
dense colors suffice to properly color `pairBallSet ε`. -/
theorem denseUnitChromaticNumber_pairBallSet_le_four {ε : ℝ} (hε1 : ε < 1 / 2) :
    denseUnitChromaticNumber ↥(pairBallSet ε) ≤ 4 := by
  let U₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball pairOrigin ε
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball pairUnit ε
  have hU₀_free : ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, x ∈ U₀ → y ∈ U₀ → Dist.dist x y ≠ 1 := by
    intro x y hx hy hd
    rw [Metric.mem_ball] at hx hy
    have htri := dist_triangle x pairOrigin y
    rw [_root_.dist_comm pairOrigin y] at htri; linarith
  have hU₁_free : ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, x ∈ U₁ → y ∈ U₁ → Dist.dist x y ≠ 1 := by
    intro x y hx hy hd
    rw [Metric.mem_ball] at hx hy
    have htri := dist_triangle x pairUnit y
    rw [_root_.dist_comm pairUnit y] at htri; linarith
  obtain ⟨D₀, D₁, hD₀_sub, hD₁_sub, hD₀_c, hD₁_c, hD₀₁_disj, hD₀_dense, hD₁_dense⟩ :=
    exists_dense_disjoint_pair_in_ball pairUnit ε
  obtain ⟨D₂, D₃, hD₂_sub, hD₃_sub, hD₂_c, hD₃_c, hD₂₃_disj, hD₂_dense, hD₃_dense⟩ :=
    exists_dense_disjoint_pair_in_ball pairOrigin ε
  let seq := pairSeq U₀ U₁ D₀ D₁ D₂ D₃
  have hseq_props : ∀ k : ℕ,
      (seq k).1 ⊆ U₁ \ D₁ ∧ (seq k).2 ⊆ U₀ \ D₃ ∧
      (seq k).1.Countable ∧ (seq k).2.Countable := by
    intro k
    induction k with
    | zero =>
        exact ⟨fun x hx ↦ ⟨hD₀_sub hx, hD₀₁_disj.notMem_of_mem_left hx⟩,
          fun x hx ↦ ⟨hD₂_sub hx, hD₂₃_disj.notMem_of_mem_left hx⟩, hD₀_c, hD₂_c⟩
    | succ k ih =>
        obtain ⟨h1_sub, h2_sub, h1_c, h2_c⟩ := ih
        have h1_disj : Disjoint (seq k).1 D₁ := Set.disjoint_left.mpr fun _ hx ↦ (h1_sub hx).2
        have h2_disj : Disjoint (seq k).2 D₃ := Set.disjoint_left.mpr fun _ hx ↦ (h2_sub hx).2
        exact ⟨Set.union_subset h1_sub Set.inter_subset_right,
          Set.union_subset h2_sub Set.inter_subset_right,
          h1_c.union ((countable_circleInterSet h2_c hD₃_c h2_disj).mono Set.inter_subset_left),
          h2_c.union ((countable_circleInterSet h1_c hD₁_c h1_disj).mono Set.inter_subset_left)⟩
  let Y₀ : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ k : ℕ, (seq k).1
  let Y₂ : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ k : ℕ, (seq k).2
  have hY₀_sub : Y₀ ⊆ U₁ := Set.iUnion_subset fun k ↦ (hseq_props k).1.trans Set.sdiff_subset
  have hY₂_sub : Y₂ ⊆ U₀ := Set.iUnion_subset fun k ↦ (hseq_props k).2.1.trans Set.sdiff_subset
  have hY₀_c : Y₀.Countable := Set.countable_iUnion fun k ↦ (hseq_props k).2.2.1
  have hY₂_c : Y₂.Countable := Set.countable_iUnion fun k ↦ (hseq_props k).2.2.2
  let B : Fin 4 → Set ↥(pairBallSet ε) := fun i ↦
    Subtype.val ⁻¹' (match i with
      | 0 => shiftedLayer U₀ Y₀
      | 1 => shiftedLayer U₀ D₁
      | 2 => shiftedLayer U₁ Y₂
      | 3 => shiftedLayer U₁ D₃)
  refine denseUnitChromaticNumber_le_of_dense_cover
    (fun _ hUo hUne ↦ isOpen_infinite_pairBallSet ε hUo hUne) B ?_ ?_ ?_
  · ext z
    refine ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ ?_⟩
    rcases z.2 with hzU₀ | hzU₁
    · by_cases h0 : z.1 ∈ shiftedLayer U₀ Y₀; · exact Set.mem_iUnion.mpr ⟨0, h0⟩
      by_cases h1 : z.1 ∈ shiftedLayer U₀ D₁; · exact Set.mem_iUnion.mpr ⟨1, h1⟩
      by_cases h3 : z.1 ∈ D₃; · exact Set.mem_iUnion.mpr ⟨3, Set.mem_union_left _ h3⟩
      obtain ⟨a, haY₀, b, hbD₁, hab⟩ := mem_shiftedLayer_or_circleInter hzU₀ h0 h1
      obtain ⟨k, hak⟩ := Set.mem_iUnion.mp haY₀
      exact Set.mem_iUnion.mpr ⟨2, Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨k + 1, Or.inr
        ⟨Set.mem_iUnion₂.mpr ⟨a, hak, Set.mem_iUnion₂.mpr ⟨b, hbD₁, hab⟩⟩, hzU₀, h3⟩⟩)⟩
    · by_cases h2 : z.1 ∈ shiftedLayer U₁ Y₂; · exact Set.mem_iUnion.mpr ⟨2, h2⟩
      by_cases h3 : z.1 ∈ shiftedLayer U₁ D₃; · exact Set.mem_iUnion.mpr ⟨3, h3⟩
      by_cases h1 : z.1 ∈ D₁; · exact Set.mem_iUnion.mpr ⟨1, Set.mem_union_left _ h1⟩
      obtain ⟨c, hcY₂, d, hdD₃, hcd⟩ := mem_shiftedLayer_or_circleInter hzU₁ h2 h3
      obtain ⟨k, hck⟩ := Set.mem_iUnion.mp hcY₂
      exact Set.mem_iUnion.mpr ⟨0, Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨k + 1, Or.inr
        ⟨Set.mem_iUnion₂.mpr ⟨c, hck, Set.mem_iUnion₂.mpr ⟨d, hdD₃, hcd⟩⟩, hzU₁, h1⟩⟩)⟩
  · intro i
    have hD₀_Y₀ : D₀ ⊆ Y₀ := Set.subset_iUnion (fun k ↦ (seq k).1) 0
    have hD₂_Y₂ : D₂ ⊆ Y₂ := Set.subset_iUnion (fun k ↦ (seq k).2) 0
    have hP01 : pairBallSet ε ⊆ U₀ ∪ U₁ := Set.Subset.rfl
    have hP10 : pairBallSet ε ⊆ U₁ ∪ U₀ := (Set.union_comm U₀ U₁).subset
    fin_cases i
    · exact dense_subtype_shiftedLayer (isOpen_pairBallSet ε) Metric.isOpen_ball hP01 hY₀_c
        fun W hWo hWne ↦ let ⟨y, hyW, hyD₀⟩ := hD₀_dense W hWo hWne; ⟨y, hyW, hD₀_Y₀ hyD₀⟩
    · exact dense_subtype_shiftedLayer (isOpen_pairBallSet ε) Metric.isOpen_ball hP01 hD₁_c
        hD₁_dense
    · exact dense_subtype_shiftedLayer (isOpen_pairBallSet ε) Metric.isOpen_ball hP10 hY₂_c
        fun W hWo hWne ↦ let ⟨y, hyW, hyD₂⟩ := hD₂_dense W hWo hWne; ⟨y, hyW, hD₂_Y₂ hyD₂⟩
    · exact dense_subtype_shiftedLayer (isOpen_pairBallSet ε) Metric.isOpen_ball hP10 hD₃_c
        hD₃_dense
  · intro i u v hu hv
    fin_cases i
    · exact unitDistFree_shiftedLayer hU₀_free
        (fun _ _ hx hy ↦ hU₁_free (hY₀_sub hx) (hY₀_sub hy)) hu hv
    · exact unitDistFree_shiftedLayer hU₀_free
        (fun _ _ hx hy ↦ hU₁_free (hD₁_sub hx) (hD₁_sub hy)) hu hv
    · exact unitDistFree_shiftedLayer hU₁_free
        (fun _ _ hx hy ↦ hU₀_free (hY₂_sub hx) (hY₂_sub hy)) hu hv
    · exact unitDistFree_shiftedLayer hU₁_free
        (fun _ _ hx hy ↦ hU₀_free (hD₃_sub hx) (hD₃_sub hy)) hu hv

/-- Pair-of-balls limit question: `Question1 L` asserts that `lim_{ε → 0+} χ_ed(P_ε) = L` in
`ℕ∞`. -/
def Question1 (L : ℕ∞) : Prop :=
  Filter.Tendsto (fun ε ↦ denseUnitChromaticNumber ↥(pairBallSet ε)) (𝓝[>] 0) (nhds L)

/-- Definitional expansion of `Question1`. -/
theorem question1_def (L : ℕ∞) :
    Question1 L =
      Filter.Tendsto (fun ε ↦ denseUnitChromaticNumber ↥(pairBallSet ε)) (𝓝[>] 0) (nhds L) := rfl

/-- Unfolding equivalence for `Question1`. -/
@[simp, grind =]
theorem question1_iff {L : ℕ∞} :
    Question1 L ↔
      Filter.Tendsto (fun ε ↦ denseUnitChromaticNumber ↥(pairBallSet ε)) (𝓝[>] 0) (nhds L) :=
  Iff.rfl

/-- Uniform three-colorability variant of the pair-of-balls question: `χ_ed(P_ε) = 3` for all
`0 < ε < 1/2`. -/
def Question1ThreeColorable : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → denseUnitChromaticNumber ↥(pairBallSet ε) = 3

/-- Definitional expansion of `Question1ThreeColorable`. -/
theorem question1ThreeColorable_def :
    Question1ThreeColorable =
      (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → denseUnitChromaticNumber ↥(pairBallSet ε) = 3) := rfl

/-- Unfolding equivalence for `Question1ThreeColorable`. -/
@[simp, grind =]
theorem question1ThreeColorable_iff :
    Question1ThreeColorable ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → denseUnitChromaticNumber ↥(pairBallSet ε) = 3 := Iff.rfl

private lemma pairBallSet_value_three_or_four {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    denseUnitChromaticNumber ↥(pairBallSet ε) = 3 ∨
      denseUnitChromaticNumber ↥(pairBallSet ε) = 4 := by
  have hge := three_le_denseUnitChromaticNumber_pairBallSet hε0
  have hle := denseUnitChromaticNumber_pairBallSet_le_four hε1
  have hne_top : denseUnitChromaticNumber ↥(pairBallSet ε) ≠ ⊤ :=
    (hle.trans_lt (by decide : (4 : ℕ∞) < ⊤)).ne
  have hcoe := ENat.natCast_toNat hne_top
  have hn_ge : 3 ≤ (denseUnitChromaticNumber ↥(pairBallSet ε)).toNat := by
    exact_mod_cast hcoe.symm ▸ hge
  have hn_le : (denseUnitChromaticNumber ↥(pairBallSet ε)).toNat ≤ 4 := by
    exact_mod_cast hcoe.symm ▸ hle
  rcases (by omega : (denseUnitChromaticNumber ↥(pairBallSet ε)).toNat = 3 ∨
      (denseUnitChromaticNumber ↥(pairBallSet ε)).toNat = 4) with h3 | h4
  · left; rw [← hcoe, h3]; rfl
  · right; rw [← hcoe, h4]; rfl

private lemma pairBallSet_tendsto_three_of_witness {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (heq : denseUnitChromaticNumber ↥(pairBallSet ε₀) = 3) : Question1 3 := by
  rw [question1_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  exact (le_antisymm ((denseUnitChromaticNumber_pairBallSet_mono hε.2.le).trans heq.le)
    (three_le_denseUnitChromaticNumber_pairBallSet hε.1)).symm

private lemma pairBallSet_tendsto_four_of_forall
    (hall : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → denseUnitChromaticNumber ↥(pairBallSet ε) = 4) :
    Question1 4 := by
  rw [question1_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  exact (hall ε hε.1 hε.2).symm

/-- Unconditional existence of the right-hand limit `lim_{ε → 0+} χ_ed(P_ε)` in `{3, 4}`, deduced
from monotonicity and the bounds `3 ≤ χ_ed(P_ε) ≤ 4` for `0 < ε < 1/2`. -/
theorem pairBallSet_limit_exists :
    ∃ L : ℕ∞, (L = 3 ∨ L = 4) ∧ Question1 L := by
  by_cases h3 : ∃ ε₀ : ℝ, 0 < ε₀ ∧ denseUnitChromaticNumber ↥(pairBallSet ε₀) = 3
  · obtain ⟨ε₀, hε₀_pos, hε₀_eq⟩ := h3
    exact ⟨3, Or.inl rfl, pairBallSet_tendsto_three_of_witness hε₀_pos hε₀_eq⟩
  · push Not at h3
    refine ⟨4, Or.inr rfl, pairBallSet_tendsto_four_of_forall fun ε hε0 hε1 ↦ ?_⟩
    rcases pairBallSet_value_three_or_four hε0 hε1 with h_eq3 | h_eq4
    · exact absurd h_eq3 (h3 ε hε0)
    · exact h_eq4

/-- `lim_{ε → 0+} χ_ed(P_ε) = 3` holds iff `χ_ed(P_ε) = 3` for some `0 < ε < 1/2`. -/
theorem question1_three_iff :
    Question1 3 ↔
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ denseUnitChromaticNumber ↥(pairBallSet ε) = 3 := by
  constructor
  · intro hq3
    by_contra hno
    push Not at hno
    have hq4 : Question1 4 := pairBallSet_tendsto_four_of_forall fun ε hε0 hε1 ↦
      (pairBallSet_value_three_or_four hε0 hε1).resolve_left (hno ε hε0 hε1)
    exact absurd (tendsto_nhds_unique (question1_iff.mp hq3) (question1_iff.mp hq4)) (by decide)
  · rintro ⟨ε₀, hε₀_pos, _, hε₀_eq⟩
    exact pairBallSet_tendsto_three_of_witness hε₀_pos hε₀_eq

/-- `lim_{ε → 0+} χ_ed(P_ε) = 4` holds iff `χ_ed(P_ε) = 4` for all `0 < ε < 1/2`. -/
theorem question1_four_iff :
    Question1 4 ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → denseUnitChromaticNumber ↥(pairBallSet ε) = 4 := by
  constructor
  · intro hq4 ε hε0 hε1
    rcases pairBallSet_value_three_or_four hε0 hε1 with h3 | h4
    · have hq3 : Question1 3 := question1_three_iff.mpr ⟨ε, hε0, hε1, h3⟩
      exact absurd (tendsto_nhds_unique (question1_iff.mp hq3) (question1_iff.mp hq4)) (by decide)
    · exact h4
  · exact pairBallSet_tendsto_four_of_forall

/-- Uniform three-colorability on `(0, 1/2)` implies `Question1 3`. -/
theorem Question1ThreeColorable.question1_three (h : Question1ThreeColorable) : Question1 3 :=
  question1_three_iff.mpr ⟨1 / 4, by norm_num, by norm_num, h (1 / 4) (by norm_num) (by norm_num)⟩

end Question1

/-! ### 2. Algebraically Independent Circle Unions and Planar 10-Coloring -/

section Question2

/-- The union `W(X) = ⋃_{x ∈ X} ω(x)` of unit circles centered at points of `X ⊆ ℝ²`. -/
noncomputable def circleUnion (X : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ x ∈ X, unitSphereAt x

/-- Definitional expansion of `circleUnion`. -/
theorem circleUnion_def (X : Set (EuclideanSpace ℝ (Fin 2))) :
    circleUnion X = ⋃ x ∈ X, unitSphereAt x := rfl

/-- Membership characterization for `circleUnion`. -/
@[simp, grind =]
theorem mem_circleUnion_iff {X : Set (EuclideanSpace ℝ (Fin 2))}
    {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ circleUnion X ↔ ∃ x ∈ X, Dist.dist x y = 1 := by
  simp only [circleUnion_def, Set.mem_iUnion, mem_unitSphereAt_iff]
  exact ⟨fun ⟨x, hx, hd⟩ ↦ ⟨x, hx, hd⟩, fun ⟨x, hx, hd⟩ ↦ ⟨x, hx, hd⟩⟩

/-- If `X` is dense in `EuclideanSpace ℝ (Fin 2)`, then `circleUnion X` is also dense in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem dense_circleUnion {X : Set (EuclideanSpace ℝ (Fin 2))} (hXd : Dense X) :
    Dense (circleUnion X) := by
  refine Metric.dense_iff.mpr fun z δ hδ ↦ ?_
  obtain ⟨x, hx_ball, hxX⟩ := Metric.dense_iff.mp hXd (z + pairUnit) δ hδ
  refine ⟨x - pairUnit, ?_, mem_circleUnion_iff.mpr ⟨x, hxX, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hx_ball ⊢
    have heq : x - pairUnit - z = x - (z + pairUnit) := by abel
    rwa [heq]
  · rw [dist_eq_norm, sub_sub_cancel]; simp [pairUnit_def]

/-- Every nonempty open subset of `↥(circleUnion X)` is infinite, witnessed by a rational
stereographic parameterization along an arc of one of the constituent unit circles. -/
theorem isOpen_infinite_circleUnion (X : Set (EuclideanSpace ℝ (Fin 2)))
    {U : Set ↥(circleUnion X)} (hUo : IsOpen U) (hUne : U.Nonempty) : U.Infinite := by
  obtain ⟨y₀, hy₀U⟩ := hUne
  obtain ⟨x, hxX, hx_dist⟩ := mem_circleUnion_iff.mp y₀.2
  rw [isOpen_induced_iff] at hUo
  obtain ⟨V, hVo, rfl⟩ := hUo
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo y₀.1 hy₀U
  let u₀ : EuclideanSpace ℝ (Fin 2) := y₀.1 - x
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [u₀, dist_eq_norm, norm_sub_rev] using hx_dist
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u₀ 1, u₀ 0]
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [euclidean2_norm_sq]
      have hu_sq : (u₀ 0) ^ 2 + (u₀ 1) ^ 2 = 1 := by
        rw [← euclidean2_norm_sq, hu₀_norm, one_pow]
      change (-u₀ 1) ^ 2 + (u₀ 0) ^ 2 = 1; linarith
    nlinarith only [hsq, norm_nonneg v₀]
  have huv_inner : ⟪u₀, v₀⟫_ℝ = 0 := by
    rw [euclidean2_inner]; change u₀ 0 * (-u₀ 1) + u₀ 1 * u₀ 0 = 0; ring
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    x + ((1 - t ^ 2) / (1 + t ^ 2)) • u₀ + ((2 * t) / (1 + t ^ 2)) • v₀
  have hγ_mem : ∀ t : ℝ, γ t ∈ circleUnion X := fun t ↦ by
    refine mem_circleUnion_iff.mpr ⟨x, hxX, ?_⟩
    rw [_root_.dist_comm, dist_eq_norm]
    have hdiff : γ t - x =
        ((1 - t ^ 2) / (1 + t ^ 2)) • u₀ + ((2 * t) / (1 + t ^ 2)) • v₀ := by
      simp only [γ]; abel
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hsq : ‖γ t - x‖ ^ 2 = 1 := by
      rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, hu₀_norm, hv₀_norm, mul_one, mul_one,
        inner_smul_left, inner_smul_right, huv_inner, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      field_simp [hden]; ring
    nlinarith only [hsq, norm_nonneg (γ t - x)]
  let δ : ℝ := min (1 / 2) (r / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hγ_ball : ∀ t ∈ Set.Ioo 0 δ, γ t ∈ V := fun t ht ↦ by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have ht0 : 0 < t := ht.1
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hcoef : (1 - t ^ 2) / (1 + t ^ 2) - 1 = -(2 * t ^ 2) / (1 + t ^ 2) := by
      field_simp [hden]; ring
    have hdiff : γ t - y₀.1 =
        (-(2 * t ^ 2) / (1 + t ^ 2)) • u₀ + ((2 * t) / (1 + t ^ 2)) • v₀ := by
      have hy₀_eq : y₀.1 = x + u₀ := by simp only [u₀]; abel
      calc γ t - y₀.1
          = (x + ((1 - t ^ 2) / (1 + t ^ 2)) • u₀ + ((2 * t) / (1 + t ^ 2)) • v₀) - (x + u₀) := by
            rw [hy₀_eq]
        _ = ((1 - t ^ 2) / (1 + t ^ 2) - 1) • u₀ + ((2 * t) / (1 + t ^ 2)) • v₀ := by
            rw [sub_smul, one_smul]; abel
        _ = (-(2 * t ^ 2) / (1 + t ^ 2)) • u₀ + ((2 * t) / (1 + t ^ 2)) • v₀ := by rw [hcoef]
    have hden_ge : 1 ≤ 1 + t ^ 2 := by nlinarith only [ht0]
    have h1 : ‖(-(2 * t ^ 2) / (1 + t ^ 2)) • u₀‖ ≤ 2 * t ^ 2 := by
      rw [norm_smul, hu₀_norm, mul_one, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
      exact div_le_self (by positivity) hden_ge
    have h2 : ‖((2 * t) / (1 + t ^ 2)) • v₀‖ ≤ 2 * t := by
      rw [norm_smul, hv₀_norm, mul_one, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact div_le_self (by positivity) hden_ge
    have ht_half : t < 1 / 2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht_r4 : t < r / 4 := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have ht_sq : t ^ 2 < t := by nlinarith only [ht0, ht_half]
    have htri : ‖γ t - y₀.1‖ ≤ 2 * t ^ 2 + 2 * t :=
      hdiff ▸ (norm_add_le _ _).trans (add_le_add h1 h2)
    linarith [htri, ht_sq, ht_r4]
  let γ' : ℝ → ↥(circleUnion X) := fun t ↦ ⟨γ t, hγ_mem t⟩
  have hγ'_inj : Set.InjOn γ' (Set.Ioo 0 δ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hval : γ t₁ - x = γ t₂ - x := congrArg (fun z : ↥(circleUnion X) ↦ z.1 - x) heq
    have hinner := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪w, v₀⟫_ℝ) hval
    have hproj : ∀ t : ℝ, ⟪γ t - x, v₀⟫_ℝ = (2 * t) / (1 + t ^ 2) := fun t ↦ by
      have hdiff : γ t - x =
          ((1 - t ^ 2) / (1 + t ^ 2)) • u₀ + ((2 * t) / (1 + t ^ 2)) • v₀ := by
        simp only [γ]; abel
      rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, huv_inner, real_inner_self_eq_norm_sq,
        hv₀_norm]
      ring
    rw [hproj t₁, hproj t₂, div_eq_div_iff (by positivity) (by positivity)] at hinner
    have hfac : 2 * (t₁ - t₂) * (1 - t₁ * t₂) = 0 := by linarith
    have ht₁_half : t₁ < 1 / 2 := lt_of_lt_of_le ht₁.2 (min_le_left _ _)
    have ht₂_half : t₂ < 1 / 2 := lt_of_lt_of_le ht₂.2 (min_le_left _ _)
    have hpos : 0 < 1 - t₁ * t₂ := by nlinarith only [ht₁.1, ht₂.1, ht₁_half, ht₂_half]
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  exact ((Set.Ioo_infinite hδ_pos).image hγ'_inj).mono
    (by rintro _ ⟨t, ht, rfl⟩; exact hγ_ball t ht)

/-- Circle-union coloring question: for every subset `X ⊆ ℝ²` whose indexed coordinates are
algebraically independent over `ℚ`, does `W(X) = ⋃_{x ∈ X} ω(x)` satisfy `χ_ed(W(X)) ≤ 3`? -/
def Question2 : Prop :=
  ∀ X : Set (EuclideanSpace ℝ (Fin 2)),
    IndexedCoordsAlgIndep (WithLp.ofLp '' X) →
      denseUnitChromaticNumber ↥(circleUnion X) ≤ 3

/-- Definitional expansion of `Question2`. -/
theorem question2_def :
    Question2 =
      (∀ X : Set (EuclideanSpace ℝ (Fin 2)),
        IndexedCoordsAlgIndep (WithLp.ofLp '' X) →
          denseUnitChromaticNumber ↥(circleUnion X) ≤ 3) := rfl

/-- Unfolding equivalence for `Question2`. -/
@[simp, grind =]
theorem question2_iff :
    Question2 ↔
      ∀ X : Set (EuclideanSpace ℝ (Fin 2)),
        IndexedCoordsAlgIndep (WithLp.ofLp '' X) →
          denseUnitChromaticNumber ↥(circleUnion X) ≤ 3 := Iff.rfl

/-- Countable circle-union coloring question: for every countable subset `X ⊆ ℝ²` whose indexed
coordinates are algebraically independent over `ℚ`, does `W(X)` satisfy `χ_ed(W(X)) ≤ 3`? -/
def Question2Countable : Prop :=
  ∀ X : Set (EuclideanSpace ℝ (Fin 2)),
    X.Countable → IndexedCoordsAlgIndep (WithLp.ofLp '' X) →
      denseUnitChromaticNumber ↥(circleUnion X) ≤ 3

/-- Definitional expansion of `Question2Countable`. -/
theorem question2Countable_def :
    Question2Countable =
      (∀ X : Set (EuclideanSpace ℝ (Fin 2)),
        X.Countable → IndexedCoordsAlgIndep (WithLp.ofLp '' X) →
          denseUnitChromaticNumber ↥(circleUnion X) ≤ 3) := rfl

/-- Unfolding equivalence for `Question2Countable`. -/
@[simp, grind =]
theorem question2Countable_iff :
    Question2Countable ↔
      ∀ X : Set (EuclideanSpace ℝ (Fin 2)),
        X.Countable → IndexedCoordsAlgIndep (WithLp.ofLp '' X) →
          denseUnitChromaticNumber ↥(circleUnion X) ≤ 3 := Iff.rfl

/-- `Question2` implies its restriction `Question2Countable` to countable center sets. -/
theorem Question2.countable (h : Question2) : Question2Countable :=
  fun X _ hX ↦ h X hX

/-- Coordinate-union variant of `Question2` stated directly with `CoordAlgIndep`. -/
def Question2Coord : Prop :=
  ∀ X : Set (EuclideanSpace ℝ (Fin 2)),
    CoordAlgIndep (WithLp.ofLp '' X) →
      denseUnitChromaticNumber ↥(circleUnion X) ≤ 3

/-- Definitional expansion of `Question2Coord`. -/
theorem question2Coord_def :
    Question2Coord =
      (∀ X : Set (EuclideanSpace ℝ (Fin 2)),
        CoordAlgIndep (WithLp.ofLp '' X) →
          denseUnitChromaticNumber ↥(circleUnion X) ≤ 3) := rfl

/-- Unfolding equivalence for `Question2Coord`. -/
@[simp, grind =]
theorem question2Coord_iff :
    Question2Coord ↔
      ∀ X : Set (EuclideanSpace ℝ (Fin 2)),
        CoordAlgIndep (WithLp.ofLp '' X) →
          denseUnitChromaticNumber ↥(circleUnion X) ≤ 3 := Iff.rfl

/-- `Question2Coord` implies `Question2` because indexed coordinate algebraic independence implies
coordinate-union algebraic independence. -/
theorem Question2Coord.question2 (h : Question2Coord) : Question2 :=
  fun X hX ↦ h X hX.coordAlgIndep

/-- Row index `j = ⌊p₁ / (33 / 50)⌋` of a point `p ∈ ℝ²` in the shifted brick tiling. -/
noncomputable def brickRow (p : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  ⌊p 1 / (33 / 50 : ℝ)⌋

/-- Column index `i = ⌊(p₀ - j · (63 / 200)) / (7 / 10)⌋` of a point `p ∈ ℝ²` in the shifted brick
tiling. -/
noncomputable def brickCol (p : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  ⌊(p 0 - (brickRow p : ℝ) * (63 / 200 : ℝ)) / (7 / 10 : ℝ)⌋

/-- Classical `7`-coloring of the Euclidean plane via shifted rectangular bricks of width
`7 / 10`, height `33 / 50`, row shift `63 / 200`, and color rule `(i + 5 j) mod 7`. -/
noncomputable def brickSevenColoring (p : EuclideanSpace ℝ (Fin 2)) : Fin 7 :=
  ⟨((brickCol p + 5 * brickRow p) % 7).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (by decide : (7 : ℤ) ≠ 0))).mpr
      (Int.emod_lt_of_pos _ (by decide : (0 : ℤ) < 7))⟩

/-- Definitional expansion of `brickSevenColoring`. -/
theorem brickSevenColoring_def (p : EuclideanSpace ℝ (Fin 2)) :
    brickSevenColoring p =
      ⟨((brickCol p + 5 * brickRow p) % 7).toNat,
        (Int.toNat_lt (Int.emod_nonneg _ (by decide : (7 : ℤ) ≠ 0))).mpr
          (Int.emod_lt_of_pos _ (by decide : (0 : ℤ) < 7))⟩ := rfl

private lemma brick_gap_sq_ne_one_nonneg {dx dy : ℝ} {di dj : ℤ} (hdj0 : 0 ≤ dj)
    (hdiv7 : (di + 5 * dj) % 7 = 0)
    (hy_lo : ((dj : ℝ) - 1) * (33 / 50) < dy) (hy_hi : dy < ((dj : ℝ) + 1) * (33 / 50))
    (hx_lo : ((di : ℝ) - 1) * (7 / 10) + (dj : ℝ) * (63 / 200) < dx)
    (hx_hi : dx < ((di : ℝ) + 1) * (7 / 10) + (dj : ℝ) * (63 / 200)) :
    dx ^ 2 + dy ^ 2 ≠ 1 := by
  intro hsq
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv7
  by_cases hdj3 : 3 ≤ dj
  · have h' : ((3 : ℤ) : ℝ) ≤ (dj : ℝ) := Int.cast_le.mpr hdj3; norm_num at h'
    nlinarith only [hsq, hy_lo, h']
  · have hdj_cases : dj = 0 ∨ dj = 1 ∨ dj = 2 := by omega
    rcases hdj_cases with rfl | rfl | rfl
    · have hdi_cases : di = 0 ∨ 7 ≤ di ∨ di ≤ -7 := by omega
      rcases hdi_cases with rfl | h | h
      · norm_num at hy_lo hy_hi hx_lo hx_hi; nlinarith only [hsq, hy_lo, hy_hi, hx_lo, hx_hi]
      · have h' : ((7 : ℤ) : ℝ) ≤ (di : ℝ) := Int.cast_le.mpr h; norm_num at h' hx_lo
        nlinarith only [hsq, hx_lo, h']
      · have h' : (di : ℝ) ≤ (-7 : ℤ) := Int.cast_le.mpr h; norm_num at h' hx_hi
        nlinarith only [hsq, hx_hi, h']
    · have hdi_cases : 2 ≤ di ∨ di ≤ -5 := by omega
      rcases hdi_cases with h | h
      · have h' : ((2 : ℤ) : ℝ) ≤ (di : ℝ) := Int.cast_le.mpr h; norm_num at h' hx_lo
        nlinarith only [hsq, hx_lo, h']
      · have h' : (di : ℝ) ≤ (-5 : ℤ) := Int.cast_le.mpr h; norm_num at h' hx_hi
        nlinarith only [hsq, hx_hi, h']
    · have hdi_cases : 4 ≤ di ∨ di ≤ -3 := by omega
      rcases hdi_cases with h | h
      · have h' : ((4 : ℤ) : ℝ) ≤ (di : ℝ) := Int.cast_le.mpr h; norm_num at h' hx_lo
        nlinarith only [hsq, hx_lo, h']
      · have h' : (di : ℝ) ≤ (-3 : ℤ) := Int.cast_le.mpr h; norm_num at h' hy_lo hx_hi
        nlinarith only [hsq, hy_lo, hx_hi, h']

private lemma brick_gap_sq_ne_one {dx dy : ℝ} {di dj : ℤ} (hdiv7 : (di + 5 * dj) % 7 = 0)
    (hy_lo : ((dj : ℝ) - 1) * (33 / 50) < dy) (hy_hi : dy < ((dj : ℝ) + 1) * (33 / 50))
    (hx_lo : ((di : ℝ) - 1) * (7 / 10) + (dj : ℝ) * (63 / 200) < dx)
    (hx_hi : dx < ((di : ℝ) + 1) * (7 / 10) + (dj : ℝ) * (63 / 200)) :
    dx ^ 2 + dy ^ 2 ≠ 1 := by
  by_cases hdj0 : 0 ≤ dj
  · exact brick_gap_sq_ne_one_nonneg hdj0 hdiv7 hy_lo hy_hi hx_lo hx_hi
  · intro hsq
    refine brick_gap_sq_ne_one_nonneg (dx := -dx) (dy := -dy) (di := -di) (dj := -dj)
      (by omega) (by omega) ?_ ?_ ?_ ?_ (by linarith [hsq])
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith

/-- `brickSevenColoring` is a proper unit-distance coloring of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isProperUnitColoring_brickSevenColoring :
    IsProperUnitColoring brickSevenColoring := by
  intro x y hd hcol
  have hsq : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by
    have hnsq : ‖x - y‖ ^ 2 = 1 := by rw [← dist_eq_norm, hd, one_pow]
    rwa [euclidean2_norm_sq] at hnsq
  have hmod_eq : (brickCol x + 5 * brickRow x) % 7 = (brickCol y + 5 * brickRow y) % 7 := by
    have hnat : ((brickCol x + 5 * brickRow x) % 7).toNat =
        ((brickCol y + 5 * brickRow y) % 7).toNat := congrArg Fin.val hcol
    have h0x : 0 ≤ (brickCol x + 5 * brickRow x) % 7 :=
      Int.emod_nonneg _ (by decide : (7 : ℤ) ≠ 0)
    have h0y : 0 ≤ (brickCol y + 5 * brickRow y) % 7 :=
      Int.emod_nonneg _ (by decide : (7 : ℤ) ≠ 0)
    omega
  have hdiv7 : ((brickCol x - brickCol y) + 5 * (brickRow x - brickRow y)) % 7 = 0 := by omega
  have hrow : ∀ p : EuclideanSpace ℝ (Fin 2),
      (brickRow p : ℝ) * (33 / 50) ≤ p 1 ∧ p 1 < ((brickRow p : ℝ) + 1) * (33 / 50) := fun p ↦
    ⟨(le_div_iff₀ (by norm_num)).mp (Int.floor_le _),
      (div_lt_iff₀ (by norm_num)).mp (Int.lt_floor_add_one _)⟩
  have hcol_b : ∀ p : EuclideanSpace ℝ (Fin 2),
      (brickCol p : ℝ) * (7 / 10) + (brickRow p : ℝ) * (63 / 200) ≤ p 0 ∧
        p 0 < ((brickCol p : ℝ) + 1) * (7 / 10) + (brickRow p : ℝ) * (63 / 200) := by
    intro p
    have h1 : (brickCol p : ℝ) * (7 / 10) ≤ p 0 - (brickRow p : ℝ) * (63 / 200) :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 7 / 10)).mp
        (Int.floor_le ((p 0 - (brickRow p : ℝ) * (63 / 200)) / (7 / 10)))
    have h2 : p 0 - (brickRow p : ℝ) * (63 / 200) < ((brickCol p : ℝ) + 1) * (7 / 10) :=
      (div_lt_iff₀ (by norm_num : (0 : ℝ) < 7 / 10)).mp
        (Int.lt_floor_add_one ((p 0 - (brickRow p : ℝ) * (63 / 200)) / (7 / 10)))
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hx1_lo, hx1_hi⟩ := hrow x
  obtain ⟨hy1_lo, hy1_hi⟩ := hrow y
  obtain ⟨hx0_lo, hx0_hi⟩ := hcol_b x
  obtain ⟨hy0_lo, hy0_hi⟩ := hcol_b y
  refine brick_gap_sq_ne_one hdiv7 ?_ ?_ ?_ ?_ hsq
  · rw [Int.cast_sub]; linarith
  · rw [Int.cast_sub]; linarith
  · rw [Int.cast_sub, Int.cast_sub]; linarith
  · rw [Int.cast_sub, Int.cast_sub]; linarith

/-- Conditional planar bound: an affirmative answer to `Question2Countable` implies
`denseUnitChromaticNumber (EuclideanSpace ℝ (Fin 2)) ≤ 10`. -/
theorem denseUnitChromaticNumber_real_two_le_ten_of_question2Countable
    (hq : Question2Countable) :
    denseUnitChromaticNumber (EuclideanSpace ℝ (Fin 2)) ≤ 10 := by
  obtain ⟨X, hXc, hXd, hXi⟩ := exists_countable_dense_piLp_algIndep 2 2
  have hX_free : ∀ ⦃x₁ x₂ : EuclideanSpace ℝ (Fin 2)⦄, x₁ ∈ X → x₂ ∈ X → Dist.dist x₁ x₂ ≠ 1 :=
    unitDistFree_of_indexedCoordsAlgIndep hXi
  have hX_disj_W : Disjoint X (circleUnion X) := by
    rw [Set.disjoint_left]
    intro x hxX hxW
    obtain ⟨x', hx'X, hd⟩ := mem_circleUnion_iff.mp hxW
    exact hX_free hx'X hxX hd
  have hW_dense : Dense (circleUnion X) := dense_circleUnion hXd
  obtain ⟨k, hk_le, cW, hcW_prop, hcW_dense⟩ :=
    exists_coloring_of_denseUnitChromaticNumber_le (hq X hXc hXi)
  let B₇ : Fin 7 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
    (colorClass brickSevenColoring i ∪ X) \ circleUnion X
  let Y : Fin k → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦
    Subtype.val '' colorClass cW j
  let B : Fin (7 + k) → Set (EuclideanSpace ℝ (Fin 2)) := Fin.addCases B₇ Y
  have hB_le : denseUnitChromaticNumber (EuclideanSpace ℝ (Fin 2)) ≤ ((7 + k : ℕ) : ℕ∞) := by
    refine denseUnitChromaticNumber_euclidean_le_of_dense_cover (by decide : 0 < 2) B ?_ ?_ ?_
    · ext z
      refine ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ ?_⟩
      by_cases hzW : z ∈ circleUnion X
      · refine Set.mem_iUnion.mpr ⟨Fin.natAdd 7 (cW ⟨z, hzW⟩), ?_⟩
        simp only [B, Fin.addCases_right]
        exact ⟨⟨z, hzW⟩, rfl, rfl⟩
      · refine Set.mem_iUnion.mpr ⟨Fin.castAdd k (brickSevenColoring z), ?_⟩
        simp only [B, Fin.addCases_left]
        exact ⟨Or.inl rfl, hzW⟩
    · intro idx
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simp only [B, Fin.addCases_left]
        exact hXd.mono fun x hxX ↦ ⟨Or.inr hxX, hX_disj_W.notMem_of_mem_left hxX⟩
      · simp only [B, Fin.addCases_right]
        refine Metric.dense_iff.mpr fun z δ hδ ↦ ?_
        obtain ⟨w, hw_ball, hwW⟩ := Metric.dense_iff.mp hW_dense z δ hδ
        obtain ⟨y, hyV, hyc⟩ := (hcW_dense j).inter_open_nonempty
          (Subtype.val ⁻¹' Metric.ball z δ) (Metric.isOpen_ball.preimage continuous_subtype_val)
          ⟨⟨w, hwW⟩, hw_ball⟩
        exact ⟨y.1, hyV, ⟨y, hyc, rfl⟩⟩
    · intro idx
      refine Fin.addCases (fun i u v hu hv ↦ ?_) (fun j u v hu hv ↦ ?_) idx
      · simp only [B, Fin.addCases_left, B₇, Set.mem_sdiff, Set.mem_union,
          mem_colorClass_iff] at hu hv
        rcases hu.1 with huC | huX <;> rcases hv.1 with hvC | hvX
        · exact fun hd ↦ isProperUnitColoring_brickSevenColoring hd (huC.trans hvC.symm)
        · exact fun hd ↦ hu.2 (mem_circleUnion_iff.mpr ⟨v, hvX, by rwa [_root_.dist_comm]⟩)
        · exact fun hd ↦ hv.2 (mem_circleUnion_iff.mpr ⟨u, huX, hd⟩)
        · exact hX_free huX hvX
      · simp only [B, Fin.addCases_right, Y, Set.mem_image, mem_colorClass_iff] at hu hv
        obtain ⟨yu, hyu, rfl⟩ := hu
        obtain ⟨yv, hyv, rfl⟩ := hv
        exact fun hd ↦ hcW_prop hd (hyu.trans hyv.symm)
  exact hB_le.trans (by exact_mod_cast Nat.add_le_add_left hk_le 7)

/-- Conditional planar bound: an affirmative answer to `Question2` implies
`denseUnitChromaticNumber (EuclideanSpace ℝ (Fin 2)) ≤ 10`. -/
theorem denseUnitChromaticNumber_real_two_le_ten_of_question2 (hq : Question2) :
    denseUnitChromaticNumber (EuclideanSpace ℝ (Fin 2)) ≤ 10 :=
  denseUnitChromaticNumber_real_two_le_ten_of_question2Countable hq.countable

/-- Coordinate-union variant of the conditional planar `10`-coloring bound. -/
theorem denseUnitChromaticNumber_real_two_le_ten_of_question2Coord (hq : Question2Coord) :
    denseUnitChromaticNumber (EuclideanSpace ℝ (Fin 2)) ≤ 10 :=
  denseUnitChromaticNumber_real_two_le_ten_of_question2 hq.question2

end Question2

/-! ### 3. Upper Bounds via Dense Color Classes -/

section Question3

/-- Euclidean upper-bound improvement question: in dimension `n`, can an upper bound `B` on
`χ(ℝ^n)` be strictly improved via dense color classes (`χ_ed(ℝ^n) ≤ k < B`)? -/
def Question3Euclidean (n B : ℕ) : Prop :=
  ∃ k : ℕ, k < B ∧ denseUnitChromaticNumber (EuclideanSpace ℝ (Fin n)) ≤ k

/-- Definitional expansion of `Question3Euclidean`. -/
theorem question3Euclidean_def (n B : ℕ) :
    Question3Euclidean n B =
      (∃ k : ℕ, k < B ∧ denseUnitChromaticNumber (EuclideanSpace ℝ (Fin n)) ≤ k) := rfl

/-- Unfolding equivalence for `Question3Euclidean`. -/
@[simp, grind =]
theorem question3Euclidean_iff {n B : ℕ} :
    Question3Euclidean n B ↔
      ∃ k : ℕ, k < B ∧ denseUnitChromaticNumber (EuclideanSpace ℝ (Fin n)) ≤ k := Iff.rfl

/-- Fixed-norm upper-bound improvement question: for a Minkowski norm `N` on `ℝ^n`, can an upper
bound `B` on `χ(ℝ^n; N)` be strictly improved via dense color classes? -/
def Question3Normed {n : ℕ} (N : MinkowskiNorm n) (B : ℕ) : Prop :=
  ∃ k : ℕ, k < B ∧ denseUnitChromaticNumber (MinkowskiSpace N) ≤ k

/-- Definitional expansion of `Question3Normed`. -/
theorem question3Normed_def {n : ℕ} (N : MinkowskiNorm n) (B : ℕ) :
    Question3Normed N B =
      (∃ k : ℕ, k < B ∧ denseUnitChromaticNumber (MinkowskiSpace N) ≤ k) := rfl

/-- Unfolding equivalence for `Question3Normed`. -/
@[simp, grind =]
theorem question3Normed_iff {n : ℕ} {N : MinkowskiNorm n} {B : ℕ} :
    Question3Normed N B ↔
      ∃ k : ℕ, k < B ∧ denseUnitChromaticNumber (MinkowskiSpace N) ≤ k := Iff.rfl

/-- Subset upper-bound improvement question: for a subset `M ⊆ ℝ^n`, can an upper bound `B` on
`χ(M)` be strictly improved via dense color classes (`χ_ed(M) ≤ k < B`)? -/
def Question3Subset {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n))) (B : ℕ) : Prop :=
  ∃ k : ℕ, k < B ∧ denseUnitChromaticNumber M ≤ k

/-- Definitional expansion of `Question3Subset`. -/
theorem question3Subset_def {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n))) (B : ℕ) :
    Question3Subset M B = (∃ k : ℕ, k < B ∧ denseUnitChromaticNumber M ≤ k) := rfl

/-- Unfolding equivalence for `Question3Subset`. -/
@[simp, grind =]
theorem question3Subset_iff {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))} {B : ℕ} :
    Question3Subset M B ↔ ∃ k : ℕ, k < B ∧ denseUnitChromaticNumber M ≤ k := Iff.rfl

/-- `Question3Euclidean n B` implies
`(unitDistGraph (EuclideanSpace ℝ (Fin n))).chromaticNumber < B`. -/
theorem Question3Euclidean.chromaticNumber_lt {n B : ℕ} (h : Question3Euclidean n B) :
    (unitDistGraph (EuclideanSpace ℝ (Fin n))).chromaticNumber < B := by
  obtain ⟨k, hkB, hk_le⟩ := h
  exact (chromaticNumber_unitDistGraph_le_denseUnitChromaticNumber _).trans_lt
    (hk_le.trans_lt (Nat.cast_lt.mpr hkB))

/-- `Question3Normed N B` implies `(unitDistGraph (MinkowskiSpace N)).chromaticNumber < B`. -/
theorem Question3Normed.chromaticNumber_lt {n : ℕ} {N : MinkowskiNorm n} {B : ℕ}
    (h : Question3Normed N B) :
    (unitDistGraph (MinkowskiSpace N)).chromaticNumber < B := by
  obtain ⟨k, hkB, hk_le⟩ := h
  exact (chromaticNumber_unitDistGraph_le_denseUnitChromaticNumber _).trans_lt
    (hk_le.trans_lt (Nat.cast_lt.mpr hkB))

/-- `Question3Subset M B` implies `(unitDistGraph M).chromaticNumber < B`. -/
theorem Question3Subset.chromaticNumber_lt {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin n))} {B : ℕ}
    (h : Question3Subset M B) :
    (unitDistGraph M).chromaticNumber < B := by
  obtain ⟨k, hkB, hk_le⟩ := h
  exact (chromaticNumber_subset_le_denseUnitChromaticNumber M).trans_lt
    (hk_le.trans_lt (Nat.cast_lt.mpr hkB))

/-- Dense color classes can never strictly undercut the true chromatic number `χ(E)` of any metric
space `E`, since `χ(E) ≤ χ_ed(E)` unconditionally. -/
theorem not_denseUnitChromaticNumber_lt_chromaticNumber (E : Type*) [MetricSpace E] :
    ¬ denseUnitChromaticNumber E < (unitDistGraph E).chromaticNumber :=
  not_lt_of_ge (chromaticNumber_unitDistGraph_le_denseUnitChromaticNumber E)

/-- Exact one-dimensional Euclidean value
`denseUnitChromaticNumber (EuclideanSpace ℝ (Fin 1)) = 2`. -/
theorem denseUnitChromaticNumber_euclidean_one :
    denseUnitChromaticNumber (EuclideanSpace ℝ (Fin 1)) = 2 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ :=
    { toFun := fun x ↦ x 0
      invFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := fun x y ↦ by
        simp only [edist_dist, dist_eq_norm]
        congr 1
        rw [Real.norm_eq_abs]
        have hsq : ‖x - y‖ ^ 2 = |x 0 - y 0| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          simp [Real.norm_eq_abs]
        nlinarith [norm_nonneg (x - y), abs_nonneg (x 0 - y 0)] }
  exact e.denseUnitChromaticNumber_eq.trans denseUnitChromaticNumber_real

/-- In dimension `1`, dense color classes strictly improve any upper bound `B ≥ 3`
(`Question3Euclidean 1 3`). -/
theorem question3Euclidean_one_three : Question3Euclidean 1 3 :=
  ⟨2, by decide, denseUnitChromaticNumber_euclidean_one.le⟩

end Question3

end Papers.arxiv_2607_19946
