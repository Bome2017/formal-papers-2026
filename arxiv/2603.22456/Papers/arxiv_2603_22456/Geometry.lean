module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Battini, Marko Milenković, "ETH
   Flippers Approach to Parallel Reconfiguration of Triangulations: SAT formulation and
   Heuristics", arXiv:2603.22456, https://arxiv.org/abs/2603.22456. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2603_22456.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Empty Quadrilaterals, Convex-Position Bounds, and Spatial Hashing

Formalizes the geometric preprocessing results of `arXiv:2603.22456`:
* Upper bound `|Q| ≤ C(n, 4)` and tight convex-position equality `|Q| = C(n, 4)` realized by
  regular `n`-gons (Section 3.2, `main.tex:179`).
* Empty quadrilateral decomposition into two open triangles and the open interior diagonal, plus
  convexity characterization and non-convex empty quadrilaterals (Section 4.1, `main.tex:358-375`).
* Axis-aligned bounding boxes (AABB), spatial hashing cell side length Equation (1), area balance,
  and range-query soundness (Section 3.2, `main.tex:188-215`).

## Main definitions

* `Papers.arxiv_2603_22456.regularNGon`: vertices of a regular `n`-gon on the unit circle.
* `Papers.arxiv_2603_22456.openTriangle`, `Papers.arxiv_2603_22456.IsEmptyTriangle`:
  open triangles and empty triangles in `P`.
* `Papers.arxiv_2603_22456.NonConvexEmptyQuad`: empty non-convex quadrilaterals in `P` with
  their unique internal diagonal.
* `Papers.arxiv_2603_22456.AABB`, `Papers.arxiv_2603_22456.aabbOfFinset`,
  `Papers.arxiv_2603_22456.spatialHashCellSize`, `Papers.arxiv_2603_22456.gridCell`.

## Main results

* `Papers.arxiv_2603_22456.card_convexEmptyQuad_le_choose_four`.
* `Papers.arxiv_2603_22456.card_convexEmptyQuad_eq_choose_four_of_convexPosition`.
* `Papers.arxiv_2603_22456.regularNGon_card_convexEmptyQuad_eq_choose_four`.
* `Papers.arxiv_2603_22456.quadInterior_eq_union_openTriangles_diag`.
* `Papers.arxiv_2603_22456.spatialHash_area_balance`,
  `Papers.arxiv_2603_22456.gridCell_mem_range_of_mem_convexHull`.
-/

public section

namespace Papers.arxiv_2603_22456

open Finset Set Real

/-! ### Counting convex empty quadrilaterals and regular polygons (`main.tex:179`) -/

/-- The number of convex empty quadrilaterals on an `n`-point set is at most `n.choose 4`
(`main.tex:179`). -/
theorem card_convexEmptyQuad_le_choose_four (P : Finset Point2D) :
    Fintype.card (ConvexEmptyQuad P) ≤ P.card.choose 4 := by
  classical
  let f : ConvexEmptyQuad P → (Finset.univ : Finset P).powersetCard 4 :=
    fun q ↦ ⟨q.verts, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, q.card_verts⟩⟩
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    exact ConvexEmptyQuad.ext (congrArg Subtype.val h)
  calc Fintype.card (ConvexEmptyQuad P)
      ≤ Fintype.card ((Finset.univ : Finset P).powersetCard 4) := Fintype.card_le_of_injective f hf
    _ = ((Finset.univ : Finset P).powersetCard 4).card := Fintype.card_coe _
    _ = (Finset.univ : Finset P).card.choose 4 := Finset.card_powersetCard 4 _
    _ = P.card.choose 4 := by simp

/-- If `P` is in convex position, every 4-element subset of `P` forms a convex empty quadrilateral,
so the count is **exactly** `P.card.choose 4` (`main.tex:179`). -/
theorem card_convexEmptyQuad_eq_choose_four_of_convexPosition {P : Finset Point2D}
    (hconv : EuclideanGeometry.IsInConvexPosition P) :
    Fintype.card (ConvexEmptyQuad P) = P.card.choose 4 := by
  classical
  let f : ConvexEmptyQuad P → (Finset.univ : Finset P).powersetCard 4 :=
    fun q ↦ ⟨q.verts, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, q.card_verts⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun q₁ q₂ h ↦ ConvexEmptyQuad.ext (congrArg Subtype.val h), ?_⟩
    rintro ⟨s, hs⟩
    rw [Finset.mem_powersetCard] at hs
    let pts : Finset Point2D := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hpts_sub : pts ⊆ P := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨x, -, rfl⟩
      exact x.2
    have hpts_card : pts.card = 4 := by simp [pts, hs.2]
    have hpts_conv : EuclideanGeometry.IsInConvexPosition pts := hconv.subset hpts_sub
    have hpts_isl : EuclideanGeometry.IsIslandIn P pts := by
      rw [EuclideanGeometry.isIslandIn_iff]
      refine ⟨hpts_sub, Set.Subset.antisymm ?_
        (Set.subset_inter (subset_convexHull ℝ _) (Finset.coe_subset.mpr hpts_sub))⟩
      rintro p ⟨hpmem, hpP⟩
      rw [Finset.mem_coe] at hpP ⊢
      by_contra hpnot
      have hsub : (pts : Set Point2D) ⊆ (P : Set Point2D) \ {p} := by
        intro x hx
        exact ⟨hpts_sub (Finset.mem_coe.mp hx),
          fun hxp ↦ hpnot (hxp ▸ Finset.mem_coe.mp hx)⟩
      exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv p hpP)
        (convexHull_mono hsub hpmem)
    have hhole : EuclideanGeometry.IsKHoleIn 4 P pts :=
      EuclideanGeometry.isKHoleIn_iff.mpr ⟨hpts_sub, hpts_card, hpts_conv, hpts_isl⟩
    exact ⟨⟨s, hhole⟩, rfl⟩
  calc Fintype.card (ConvexEmptyQuad P)
      = Fintype.card ((Finset.univ : Finset P).powersetCard 4) := Fintype.card_of_bijective hf
    _ = ((Finset.univ : Finset P).powersetCard 4).card := Fintype.card_coe _
    _ = (Finset.univ : Finset P).card.choose 4 := Finset.card_powersetCard 4 _
    _ = P.card.choose 4 := by simp

/-- Any finite set of points on the unit circle `x^2 + y^2 = 1` is in convex position. -/
theorem isInConvexPosition_of_on_unitCircle {P : Finset Point2D}
    (hcirc : ∀ p ∈ P, (p 0) ^ 2 + (p 1) ^ 2 = 1) :
    EuclideanGeometry.IsInConvexPosition P := by
  rw [EuclideanGeometry.isInConvexPosition_iff]
  intro x hx hmem
  rw [_root_.convexHull_eq] at hmem
  rcases hmem with ⟨ι, t, w, z, hw0, hw1, hz, hcm⟩
  have hcm' := t.centerMass_eq_of_sum_1 z hw1
  rw [hcm'] at hcm
  have hlt : ∀ i ∈ t, x 0 * (z i 0) + x 1 * (z i 1) < 1 := by
    intro i hi
    have hzi := hz i hi
    simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hzi
    have hzx : z i ≠ x := hzi.2
    have hc1 := hcirc x hx
    have hc2 := hcirc (z i) hzi.1
    have hdiff : 0 < (x 0 - z i 0) ^ 2 + (x 1 - z i 1) ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : x 0 - z i 0 = 0 := by nlinarith [sq_nonneg (x 0 - z i 0), sq_nonneg (x 1 - z i 1)]
      have h1 : x 1 - z i 1 = 0 := by nlinarith [sq_nonneg (x 0 - z i 0), sq_nonneg (x 1 - z i 1)]
      exact hzx (point2D_ext (by linarith) (by linarith))
    nlinarith
  have hsum_lt : ∑ i ∈ t, w i * (x 0 * z i 0 + x 1 * z i 1) < ∑ i ∈ t, w i * 1 := by
    obtain ⟨i₀, hi₀, hwpos⟩ : ∃ i ∈ t, 0 < w i := by
      by_contra h
      push Not at h
      have hzero : ∑ i ∈ t, w i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ le_antisymm (h i hi) (hw0 i hi)
      linarith
    exact Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hlt i hi).le (hw0 i hi))
      ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hlt i₀ hi₀) hwpos⟩
  have hdot : ∑ i ∈ t, w i * (x 0 * z i 0 + x 1 * z i 1) = (x 0) ^ 2 + (x 1) ^ 2 := by
    have hx0 : ∑ i ∈ t, w i * z i 0 = x 0 := by
      have := congrArg (fun p : Point2D ↦ p 0) hcm
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hx1 : ∑ i ∈ t, w i * z i 1 = x 1 := by
      have := congrArg (fun p : Point2D ↦ p 1) hcm
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    calc ∑ i ∈ t, w i * (x 0 * z i 0 + x 1 * z i 1)
        = x 0 * (∑ i ∈ t, w i * z i 0) + x 1 * (∑ i ∈ t, w i * z i 1) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = x 0 * x 0 + x 1 * x 1 := by rw [hx0, hx1]
      _ = (x 0) ^ 2 + (x 1) ^ 2 := by ring
  rw [hdot, hcirc x hx] at hsum_lt
  simp only [mul_one] at hsum_lt
  linarith

/-- Any finite set of points on the unit circle is in general position (no 3 collinear). -/
theorem inGeneralPosition_of_on_unitCircle {P : Finset Point2D}
    (hcirc : ∀ p ∈ P, (p 0) ^ 2 + (p 1) ^ 2 = 1) :
    InGeneralPosition P := by
  rw [inGeneralPosition_iff_orient2d]
  intro a ha b hb c hc hab hac hbc hor
  have hca := hcirc a ha
  have hcb := hcirc b hb
  have hcc := hcirc c hc
  -- Collinearity on a circle forces `c` to lie on the line through `a, b`, so `c = a` or `c = b`.
  have hcol := (orient2d_eq_zero_iff_collinear a b c).mp hor
  rw [collinear_iff_of_mem (Set.mem_insert a _)] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨r₁, hr₁⟩ := hv b (by simp)
  obtain ⟨r₂, hr₂⟩ := hv c (by simp)
  have hb0 : b 0 = r₁ * v 0 + a 0 := by
    have := congrArg (fun p : Point2D ↦ p 0) hr₁; simpa using this
  have hb1 : b 1 = r₁ * v 1 + a 1 := by
    have := congrArg (fun p : Point2D ↦ p 1) hr₁; simpa using this
  have hc0 : c 0 = r₂ * v 0 + a 0 := by
    have := congrArg (fun p : Point2D ↦ p 0) hr₂; simpa using this
  have hc1 : c 1 = r₂ * v 1 + a 1 := by
    have := congrArg (fun p : Point2D ↦ p 1) hr₂; simpa using this
  have hr1_ne : r₁ ≠ 0 := by
    intro h; rw [h] at hb0 hb1
    exact hab (point2D_ext (by linarith) (by linarith)).symm
  have hr2_ne : r₂ ≠ 0 := by
    intro h; rw [h] at hc0 hc1
    exact hac (point2D_ext (by linarith) (by linarith)).symm
  have hr12_ne : r₁ ≠ r₂ := by
    intro h; rw [h] at hb0 hb1
    exact hbc (point2D_ext (by linarith) (by linarith))
  have hv_ne : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    rw [hv0] at hb0; rw [hv1] at hb1
    exact hab (point2D_ext (by linarith) (by linarith)).symm
  have eq1 : r₁ * (r₁ * (v 0 ^ 2 + v 1 ^ 2) + 2 * (a 0 * v 0 + a 1 * v 1)) = 0 := by
    rw [hb0, hb1] at hcb; nlinarith
  have eq2 : r₂ * (r₂ * (v 0 ^ 2 + v 1 ^ 2) + 2 * (a 0 * v 0 + a 1 * v 1)) = 0 := by
    rw [hc0, hc1] at hcc; nlinarith
  have lin1 : r₁ * (v 0 ^ 2 + v 1 ^ 2) + 2 * (a 0 * v 0 + a 1 * v 1) = 0 :=
    (mul_eq_zero.mp eq1).resolve_left hr1_ne
  have lin2 : r₂ * (v 0 ^ 2 + v 1 ^ 2) + 2 * (a 0 * v 0 + a 1 * v 1) = 0 :=
    (mul_eq_zero.mp eq2).resolve_left hr2_ne
  have hmul : (r₁ - r₂) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).elim (fun h ↦ hr12_ne (sub_eq_zero.mp h)) hv_ne

/-- The `k`-th vertex of the regular `n`-gon on the unit circle. -/
noncomputable def regularNGonVertex (n : ℕ) (k : Fin n) : Point2D :=
  mkPoint (Real.cos (2 * Real.pi * (k : ℝ) / n)) (Real.sin (2 * Real.pi * (k : ℝ) / n))

/-- The vertices of the regular `n`-gon on the unit circle (`main.tex:179`). -/
noncomputable def regularNGon (n : ℕ) : Finset Point2D :=
  Finset.univ.image (regularNGonVertex n)

theorem regularNGonVertex_on_unitCircle (n : ℕ) (k : Fin n) :
    (regularNGonVertex n k 0) ^ 2 + (regularNGonVertex n k 1) ^ 2 = 1 := by
  simp only [regularNGonVertex, mkPoint_zero, mkPoint_one]
  exact Real.cos_sq_add_sin_sq _

theorem regularNGonVertex_injective (n : ℕ) : Function.Injective (regularNGonVertex n) := by
  intro i j hij
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hcos : Real.cos (2 * Real.pi * (i : ℝ) / n) = Real.cos (2 * Real.pi * (j : ℝ) / n) := by
    have := congrArg (fun p : Point2D ↦ p 0) hij; simpa [regularNGonVertex] using this
  have hsin : Real.sin (2 * Real.pi * (i : ℝ) / n) = Real.sin (2 * Real.pi * (j : ℝ) / n) := by
    have := congrArg (fun p : Point2D ↦ p 1) hij; simpa [regularNGonVertex] using this
  have hi0 : 0 ≤ 2 * Real.pi * (i : ℝ) / n := by positivity
  have hj0 : 0 ≤ 2 * Real.pi * (j : ℝ) / n := by positivity
  have hi_lt : 2 * Real.pi * (i : ℝ) / n < 2 * Real.pi := by
    rw [div_lt_iff₀ hn]
    have : (i : ℝ) < n := Nat.cast_lt.mpr i.2
    nlinarith [Real.pi_pos]
  have hj_lt : 2 * Real.pi * (j : ℝ) / n < 2 * Real.pi := by
    rw [div_lt_iff₀ hn]
    have : (j : ℝ) < n := Nat.cast_lt.mpr j.2
    nlinarith [Real.pi_pos]
  set θ₁ := 2 * Real.pi * (i : ℝ) / n
  set θ₂ := 2 * Real.pi * (j : ℝ) / n
  have hθ_eq : θ₁ = θ₂ := by
    rcases le_or_gt θ₁ Real.pi with h1 | h1 <;> rcases le_or_gt θ₂ Real.pi with h2 | h2
    · exact Real.injOn_cos ⟨hi0, h1⟩ ⟨hj0, h2⟩ hcos
    · have hsin2 : Real.sin θ₂ < 0 := by
        have hpos := Real.sin_pos_of_pos_of_lt_pi (show 0 < θ₂ - Real.pi by linarith)
          (show θ₂ - Real.pi < Real.pi by linarith)
        rw [Real.sin_sub_pi] at hpos; linarith
      have hsin1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi hi0 h1
      linarith
    · have hsin1 : Real.sin θ₁ < 0 := by
        have hpos := Real.sin_pos_of_pos_of_lt_pi (show 0 < θ₁ - Real.pi by linarith)
          (show θ₁ - Real.pi < Real.pi by linarith)
        rw [Real.sin_sub_pi] at hpos; linarith
      have hsin2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi hj0 h2
      linarith
    · have hcos' : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
      have heq := Real.injOn_cos
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos'
      linarith
  have hij_real : (i : ℝ) = (j : ℝ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := hn.ne'
    have h1 : 2 * Real.pi * (i : ℝ) = 2 * Real.pi * (j : ℝ) := by
      have := congrArg (· * (n : ℝ)) hθ_eq
      simpa [θ₁, θ₂, div_mul_cancel₀ _ hn_ne] using this
    exact mul_left_cancel₀ h2pi h1
  exact Fin.ext (Nat.cast_injective hij_real)

theorem card_regularNGon (n : ℕ) : (regularNGon n).card = n := by
  rw [regularNGon, Finset.card_image_of_injective _ (regularNGonVertex_injective n),
    Finset.card_fin]

theorem regularNGon_isInConvexPosition (n : ℕ) :
    EuclideanGeometry.IsInConvexPosition (regularNGon n) := by
  apply isInConvexPosition_of_on_unitCircle
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩
  exact regularNGonVertex_on_unitCircle n k

theorem regularNGon_inGeneralPosition (n : ℕ) : InGeneralPosition (regularNGon n) := by
  apply inGeneralPosition_of_on_unitCircle
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨k, -, rfl⟩
  exact regularNGonVertex_on_unitCircle n k

/-- The regular `n`-gon achieves the exact worst-case bound `n.choose 4` of convex empty
quadrilaterals (`main.tex:179`: "can reach `Θ(n^4)`, e.g., vertices of a regular polygon"). -/
theorem regularNGon_card_convexEmptyQuad_eq_choose_four (n : ℕ) :
    Fintype.card (ConvexEmptyQuad (regularNGon n)) = n.choose 4 := by
  rw [card_convexEmptyQuad_eq_choose_four_of_convexPosition (regularNGon_isInConvexPosition n),
    card_regularNGon]

/-! ### Empty triangles and empty quadrilateral decomposition (`main.tex:358-375`) -/

/-- The open interior of triangle `△abc` (the set of strict convex combinations of `a, b, c`). -/
def openTriangle (a b c : Point2D) : Set Point2D :=
  {p : Point2D | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
    α • a + β • b + γ • c = p}

theorem mem_openTriangle_iff {a b c p : Point2D} :
    p ∈ openTriangle a b c ↔
      ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ α • a + β • b + γ • c = p :=
  Iff.rfl

/-- Characterization of `openTriangle a b c` via strict orientation inequalities when `△abc` is
oriented CCW (`0 < orient2d a b c`). -/
theorem mem_openTriangle_iff_orient2d {a b c p : Point2D} (hpos : 0 < orient2d a b c) :
    p ∈ openTriangle a b c ↔
      0 < orient2d a b p ∧ 0 < orient2d b c p ∧ 0 < orient2d c a p := by
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    have h1 : orient2d a b (α • a + β • b + γ • c) = γ * orient2d a b c := by
      have : α = 1 - β - γ := by linarith
      rw [this, orient2d_eq_det, orient2d_eq_det]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h2 : orient2d b c (α • a + β • b + γ • c) = α * orient2d a b c := by
      have : β = 1 - α - γ := by linarith
      rw [this, orient2d_eq_det, orient2d_eq_det]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h3 : orient2d c a (α • a + β • b + γ • c) = β * orient2d a b c := by
      have : γ = 1 - α - β := by linarith
      rw [this, orient2d_eq_det, orient2d_eq_det]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact ⟨by rw [h1]; positivity, by rw [h2]; positivity, by rw [h3]; positivity⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hsum, hcomb⟩ := barycentric_coords (x := p) hpos.ne'
    have hα : 0 < orient2d p b c / orient2d a b c := by
      have : orient2d p b c = orient2d b c p := by rw [orient2d_cyclic]
      rw [this]; exact div_pos h2 hpos
    have hβ : 0 < orient2d a p c / orient2d a b c := by
      have : orient2d a p c = orient2d c a p := by rw [← orient2d_cyclic]
      rw [this]; exact div_pos h3 hpos
    have hγ : 0 < orient2d a b p / orient2d a b c := div_pos h1 hpos
    exact ⟨_, _, _, hα, hβ, hγ, hsum, hcomb⟩

/-- In general position, three distinct vertices `a, b, c : P` form an empty triangle
(`IsEmptyTriangle P {a, b, c}`) iff no point of `P` lies in `openTriangle a.1 b.1 c.1`
(`main.tex:360`). -/
theorem isEmptyTriangle_triple_iff {P : Finset Point2D} (hP : InGeneralPosition P)
    {a b c : P} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsEmptyTriangle P {a, b, c} ↔ ∀ p ∈ P, p ∉ openTriangle a.1 b.1 c.1 := by
  have hor := inGeneralPosition_iff_orient2d.mp hP
  have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
  have hac' : a.1 ≠ c.1 := fun h ↦ hac (Subtype.ext h)
  have hbc' : b.1 ≠ c.1 := fun h ↦ hbc (Subtype.ext h)
  have hne0 : orient2d a.1 b.1 c.1 ≠ 0 := hor a.1 a.2 b.1 b.2 c.1 c.2 hab' hac' hbc'
  have hmap : ({a, b, c} : Finset P).map ⟨Subtype.val, Subtype.val_injective⟩ =
      {a.1, b.1, c.1} := by simp
  have hsub : ({a.1, b.1, c.1} : Finset Point2D) ⊆ P := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact a.2
    · exact b.2
    · exact c.2
  have hcard : ({a.1, b.1, c.1} : Finset Point2D).card = 3 := by
    simp [Finset.card_insert_of_notMem, hab', hac', hbc']
  rw [isEmptyTriangle_iff, hmap, EuclideanGeometry.isKHoleIn_iff]
  constructor
  · rintro ⟨-, -, -, hisl⟩ p hp hopen
    rcases hopen with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    have hmem : α • a.1 + β • b.1 + γ • c.1 ∈ convexHull ℝ ({a.1, b.1, c.1} : Set Point2D) := by
      rw [mem_convexHull_triple_iff hne0]
      have h1 : orient2d (α • a.1 + β • b.1 + γ • c.1) b.1 c.1 = α * orient2d a.1 b.1 c.1 := by
        have : β = 1 - α - γ := by linarith
        rw [this, orient2d_eq_det, orient2d_eq_det]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have h2 : orient2d a.1 (α • a.1 + β • b.1 + γ • c.1) c.1 = β * orient2d a.1 b.1 c.1 := by
        have : γ = 1 - α - β := by linarith
        rw [this, orient2d_eq_det, orient2d_eq_det]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have h3 : orient2d a.1 b.1 (α • a.1 + β • b.1 + γ • c.1) = γ * orient2d a.1 b.1 c.1 := by
        have : α = 1 - β - γ := by linarith
        rw [this, orient2d_eq_det, orient2d_eq_det]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1, h2, h3, mul_div_cancel_right₀ _ hne0, mul_div_cancel_right₀ _ hne0,
        mul_div_cancel_right₀ _ hne0]
      exact ⟨hα.le, hβ.le, hγ.le⟩
    have hpm : α • a.1 + β • b.1 + γ • c.1 ∈ ({a.1, b.1, c.1} : Finset Point2D) :=
      hisl.mem_of_mem_convexHull hp (by simpa using hmem)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
    rcases hpm with heq | heq | heq
    · have : orient2d a.1 b.1 (α • a.1 + β • b.1 + γ • c.1) = γ * orient2d a.1 b.1 c.1 := by
        have : α = 1 - β - γ := by linarith
        rw [this, orient2d_eq_det, orient2d_eq_det]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq, orient2d_self_outer] at this
      exact (mul_eq_zero.mp this.symm).elim hγ.ne' hne0
    · have : orient2d a.1 b.1 (α • a.1 + β • b.1 + γ • c.1) = γ * orient2d a.1 b.1 c.1 := by
        have : α = 1 - β - γ := by linarith
        rw [this, orient2d_eq_det, orient2d_eq_det]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq, orient2d_self_right] at this
      exact (mul_eq_zero.mp this.symm).elim hγ.ne' hne0
    · have : orient2d (α • a.1 + β • b.1 + γ • c.1) b.1 c.1 = α * orient2d a.1 b.1 c.1 := by
        have : β = 1 - α - γ := by linarith
        rw [this, orient2d_eq_det, orient2d_eq_det]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq, orient2d_self_outer] at this
      exact (mul_eq_zero.mp this.symm).elim hα.ne' hne0
  · intro hno
    have hconv : EuclideanGeometry.IsInConvexPosition ({a.1, b.1, c.1} : Finset Point2D) := by
      rw [EuclideanGeometry.isInConvexPosition_iff]
      intro x hx hmem
      have hseg_or : ∀ u v w : Point2D, orient2d u v w ≠ 0 →
          u ∉ convexHull ℝ ({v, w} : Set Point2D) := by
        intro u v w hne hm
        rw [convexHull_pair] at hm
        rw [segment_eq_image] at hm
        rcases hm with ⟨t, -, rfl⟩
        have hz : orient2d v w ((1 - t) • v + t • w) = 0 := by
          rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
          simp
        rw [orient2d_cyclic] at hne
        exact hne hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · refine hseg_or a.1 b.1 c.1 hne0 (convexHull_mono ?_ hmem)
        intro y hy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy ⊢
        rcases hy with ⟨rfl | rfl | rfl, hne⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr rfl
      · refine hseg_or b.1 c.1 a.1 (by rwa [← orient2d_cyclic]) (convexHull_mono ?_ hmem)
        intro y hy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy ⊢
        rcases hy with ⟨rfl | rfl | rfl, hne⟩
        · exact Or.inr rfl
        · exact absurd rfl hne
        · exact Or.inl rfl
      · refine hseg_or c.1 a.1 b.1 (by rw [orient2d_cyclic]; exact hne0) (convexHull_mono ?_ hmem)
        intro y hy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy ⊢
        rcases hy with ⟨rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
    refine ⟨hsub, hcard, hconv, EuclideanGeometry.isIslandIn_iff.mpr ⟨hsub,
      Set.Subset.antisymm ?_
        (Set.subset_inter (subset_convexHull ℝ _) (Finset.coe_subset.mpr hsub))⟩⟩
    rintro p ⟨hmem, hp⟩
    rw [Finset.mem_coe] at hp ⊢
    by_contra hpnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
    rcases hpnot with ⟨hpa, hpb, hpc⟩
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
      mem_convexHull_triple_iff hne0] at hmem
    obtain ⟨hα0, hβ0, hγ0⟩ := hmem
    obtain ⟨hsum, hcomb⟩ := barycentric_coords (x := p) hne0
    have hα_ne : orient2d p b.1 c.1 / orient2d a.1 b.1 c.1 ≠ 0 :=
      div_ne_zero (hor p hp b.1 b.2 c.1 c.2 hpb hpc hbc') hne0
    have hβ_ne : orient2d a.1 p c.1 / orient2d a.1 b.1 c.1 ≠ 0 :=
      div_ne_zero (hor a.1 a.2 p hp c.1 c.2 (Ne.symm hpa) hac' hpc) hne0
    have hγ_ne : orient2d a.1 b.1 p / orient2d a.1 b.1 c.1 ≠ 0 :=
      div_ne_zero (hor a.1 a.2 b.1 b.2 p hp hab' (Ne.symm hpa) (Ne.symm hpb)) hne0
    exact hno p hp ⟨_, _, _, lt_of_le_of_ne hα0 hα_ne.symm, lt_of_le_of_ne hβ0 hβ_ne.symm,
      lt_of_le_of_ne hγ0 hγ_ne.symm, hsum, hcomb⟩

/-- **Empty quadrilateral decomposition (`main.tex:370–372`)**: for any simple quadrilateral
`(a, b, c, d)` with internal diagonal `ac` (`0 < orient2d a b c` and `0 < orient2d c d a`,
covering both convex and non-convex simple quadrilaterals), the interior
`(conv{a,b,c} ∪ conv{c,d,a}) \ (ab ∪ bc ∪ cd ∪ da)` equals the union of the two open triangles
`openTriangle a b c`, `openTriangle c d a`, and the open diagonal `openSegment ℝ a c`. -/
theorem quadInterior_eq_union_openTriangles_diag {a b c d : Point2D}
    (habc : 0 < orient2d a b c) (hcda : 0 < orient2d c d a) :
    (convexHull ℝ ({a, b, c} : Set Point2D) ∪ convexHull ℝ ({c, d, a} : Set Point2D)) \
      (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c d ∪ segment ℝ d a) =
    openTriangle a b c ∪ openTriangle c d a ∪ openSegment ℝ a c := by
  ext p
  simp only [Set.mem_sdiff, Set.mem_union]
  have hseg_orient : ∀ u v x : Point2D, x ∈ segment ℝ u v → orient2d u v x = 0 := by
    intro u v x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, -, rfl⟩
    dsimp only
    rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
    simp
  have hseg_side : ∀ u v w x : Point2D, 0 < orient2d u v w → x ∈ segment ℝ v w →
      0 ≤ orient2d u v x := by
    intro u v w x hpos hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ⟨ht0, _⟩, rfl⟩
    dsimp only
    rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
    simp only [orient2d_self_right, mul_zero, zero_add]
    exact mul_nonneg ht0 hpos.le
  have hseg_side2 : ∀ u v w x : Point2D, 0 < orient2d u v w → x ∈ segment ℝ w u →
      0 ≤ orient2d u v x := by
    intro u v w x hpos hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ⟨_, ht1⟩, rfl⟩
    dsimp only
    rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
    simp only [orient2d_self_outer, mul_zero, add_zero]
    exact mul_nonneg (by linarith) hpos.le
  constructor
  · rintro ⟨h1 | h2, hnotb⟩
    · rw [mem_convexHull_triple_iff habc.ne'] at h1
      obtain ⟨hsum, hcomb⟩ := barycentric_coords (x := p) habc.ne'
      set α := orient2d p b c / orient2d a b c
      set β := orient2d a p c / orient2d a b c
      set γ := orient2d a b p / orient2d a b c
      have hγ_pos : 0 < γ := by
        refine lt_of_le_of_ne h1.2.2 fun hz ↦ hnotb ?_
        left; left; left
        rw [segment_eq_image]
        refine ⟨β, ⟨h1.2.1, by linarith⟩, ?_⟩
        dsimp only
        have hα_eq : α = 1 - β := by linarith
        rw [← hcomb, ← hz, hα_eq]; apply point2D_ext <;> simp
      have hα_pos : 0 < α := by
        refine lt_of_le_of_ne h1.1 fun hz ↦ hnotb ?_
        left; left; right
        rw [segment_eq_image]
        refine ⟨γ, ⟨h1.2.2, by linarith⟩, ?_⟩
        dsimp only
        have hβ_eq : β = 1 - γ := by linarith
        rw [← hcomb, ← hz, hβ_eq]; apply point2D_ext <;> simp
      rcases eq_or_lt_of_le h1.2.1 with hβ0 | hβ_pos
      · right
        rw [openSegment_eq_image]
        refine ⟨γ, ⟨hγ_pos, by linarith⟩, ?_⟩
        dsimp only
        have hα_eq : α = 1 - γ := by linarith
        rw [← hcomb, ← hβ0, hα_eq]; apply point2D_ext <;> simp
      · exact Or.inl (Or.inl ⟨α, β, γ, hα_pos, hβ_pos, hγ_pos, hsum, hcomb⟩)
    · rw [mem_convexHull_triple_iff hcda.ne'] at h2
      obtain ⟨hsum, hcomb⟩ := barycentric_coords (x := p) hcda.ne'
      set α := orient2d p d a / orient2d c d a
      set β := orient2d c p a / orient2d c d a
      set γ := orient2d c d p / orient2d c d a
      have hγ_pos : 0 < γ := by
        refine lt_of_le_of_ne h2.2.2 fun hz ↦ hnotb ?_
        left; right
        rw [segment_eq_image]
        refine ⟨β, ⟨h2.2.1, by linarith⟩, ?_⟩
        dsimp only
        have hα_eq : α = 1 - β := by linarith
        rw [← hcomb, ← hz, hα_eq]; apply point2D_ext <;> simp
      have hα_pos : 0 < α := by
        refine lt_of_le_of_ne h2.1 fun hz ↦ hnotb ?_
        right
        rw [segment_eq_image]
        refine ⟨γ, ⟨h2.2.2, by linarith⟩, ?_⟩
        dsimp only
        have hβ_eq : β = 1 - γ := by linarith
        rw [← hcomb, ← hz, hβ_eq]; apply point2D_ext <;> simp
      rcases eq_or_lt_of_le h2.2.1 with hβ0 | hβ_pos
      · right
        rw [openSegment_eq_image]
        refine ⟨α, ⟨hα_pos, by linarith⟩, ?_⟩
        dsimp only
        have hγ_eq : γ = 1 - α := by linarith
        rw [← hcomb, ← hβ0, hγ_eq]; apply point2D_ext <;> simp [add_comm]
      · exact Or.inl (Or.inr ⟨α, β, γ, hα_pos, hβ_pos, hγ_pos, hsum, hcomb⟩)
  · rintro ((h1 | h2) | h3)
    · have ho := (mem_openTriangle_iff_orient2d habc).mp h1
      refine ⟨Or.inl ?_, ?_⟩
      · rw [mem_convexHull_triple_iff habc.ne']
        exact ⟨by rw [orient2d_cyclic]; exact div_nonneg ho.2.1.le habc.le,
          by rw [← orient2d_cyclic]; exact div_nonneg ho.2.2.le habc.le,
          div_nonneg ho.1.le habc.le⟩
      · rintro (((hs | hs) | hs) | hs)
        · linarith [hseg_orient a b p hs]
        · linarith [hseg_orient b c p hs]
        · have hacd : 0 < orient2d a c d := by rw [orient2d_cyclic]; exact hcda
          have hge := hseg_side a c d p hacd hs
          have hneg : orient2d a c p < 0 := by rw [orient2d_swap_left]; linarith [ho.2.2]
          linarith
        · have hacd : 0 < orient2d a c d := by rw [orient2d_cyclic]; exact hcda
          have hge := hseg_side2 a c d p hacd hs
          have hneg : orient2d a c p < 0 := by rw [orient2d_swap_left]; linarith [ho.2.2]
          linarith
    · have ho := (mem_openTriangle_iff_orient2d hcda).mp h2
      refine ⟨Or.inr ?_, ?_⟩
      · rw [mem_convexHull_triple_iff hcda.ne']
        exact ⟨by rw [orient2d_cyclic]; exact div_nonneg ho.2.1.le hcda.le,
          by rw [← orient2d_cyclic]; exact div_nonneg ho.2.2.le hcda.le,
          div_nonneg ho.1.le hcda.le⟩
      · rintro (((hs | hs) | hs) | hs)
        · have hcab : 0 < orient2d c a b := by rw [orient2d_cyclic]; exact habc
          have hge := hseg_side c a b p hcab hs
          have hneg : orient2d c a p < 0 := by rw [orient2d_swap_left]; linarith [ho.2.2]
          linarith
        · have hcab : 0 < orient2d c a b := by rw [orient2d_cyclic]; exact habc
          have hge := hseg_side2 c a b p hcab hs
          have hneg : orient2d c a p < 0 := by rw [orient2d_swap_left]; linarith [ho.2.2]
          linarith
        · linarith [hseg_orient c d p hs]
        · linarith [hseg_orient d a p hs]
    · rw [openSegment_eq_image] at h3
      rcases h3 with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      dsimp only
      refine ⟨Or.inl ?_, ?_⟩
      · rw [mem_convexHull_triple_iff habc.ne']
        have h1 : orient2d ((1 - t) • a + t • c) b c = (1 - t) * orient2d a b c := by
          rw [orient2d_cyclic, orient2d_affine_right _ _ _ _ _ _ (by ring)]
          simp only [orient2d_self_right, mul_zero, add_zero, ← orient2d_cyclic]
        have h2 : orient2d a ((1 - t) • a + t • c) c = 0 := by
          rw [← orient2d_cyclic, orient2d_affine_right _ _ _ _ _ _ (by ring)]
          simp
        have h3 : orient2d a b ((1 - t) • a + t • c) = t * orient2d a b c := by
          rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
          simp
        rw [h1, h2, h3, mul_div_cancel_right₀ _ habc.ne', zero_div,
          mul_div_cancel_right₀ _ habc.ne']
        exact ⟨by linarith, le_rfl, ht0.le⟩
      · rintro (((hs | hs) | hs) | hs)
        · have h0 := hseg_orient a b _ hs
          rw [orient2d_affine_right _ _ _ _ _ _ (by ring)] at h0
          simp only [orient2d_self_outer, mul_zero, zero_add] at h0
          nlinarith
        · have h0 := hseg_orient b c _ hs
          rw [orient2d_affine_right _ _ _ _ _ _ (by ring)] at h0
          simp only [orient2d_self_right, mul_zero, add_zero, ← orient2d_cyclic] at h0
          nlinarith
        · have h0 := hseg_orient c d _ hs
          rw [orient2d_affine_right _ _ _ _ _ _ (by ring)] at h0
          simp only [orient2d_self_outer, mul_zero, add_zero] at h0
          nlinarith
        · have h0 := hseg_orient d a _ hs
          rw [orient2d_affine_right _ _ _ _ _ _ (by ring)] at h0
          simp only [orient2d_self_right, mul_zero, zero_add] at h0
          rw [← orient2d_cyclic] at h0
          nlinarith

/-- A simple quadrilateral `(a, b, c, d)` with internal diagonal `ac` is **convex** iff the other
diagonal `bd` is also strictly inside (`0 < orient2d b c d ∧ 0 < orient2d d a b`), iff the two
diagonals properly cross (`main.tex:372`). -/
theorem quad_convex_iff_segCross {a b c d : Point2D}
    (habc : 0 < orient2d a b c) (hcda : 0 < orient2d c d a) :
    (0 < orient2d b c d ∧ 0 < orient2d d a b) ↔ SegCross a c b d := by
  constructor
  · rintro ⟨h2, h4⟩
    exact segCross_of_ccw habc h2 hcda h4
  · intro hcr
    rcases segCross_cyclic_orient hcr with ⟨_, h2, _, h4⟩ | ⟨h1, _, _, _⟩
    · exact ⟨h2, h4⟩
    · linarith

/-- An **empty non-convex quadrilateral** (`main.tex:326, 367–372`) in `P`, represented by a CCW
ordering `(a, b, c, d)` with unique internal diagonal `s(a, c)` (so `0 < orient2d a b c`,
`0 < orient2d c d a`, `¬ SegCross a c b d`, and both triangles `△abc` and `△cda` are empty). -/
@[ext]
structure NonConvexEmptyQuad (P : Finset Point2D) where
  /-- First endpoint of the unique internal diagonal `s(a, c)`. -/
  a : P
  /-- Vertex on the left (`orient2d a b c > 0`) side of the internal diagonal. -/
  b : P
  /-- Second endpoint of the unique internal diagonal `s(a, c)`. -/
  c : P
  /-- Vertex on the right (`orient2d c d a > 0`) side of the internal diagonal. -/
  d : P
  orient_abc : 0 < orient2d a.1 b.1 c.1
  orient_cda : 0 < orient2d c.1 d.1 a.1
  nonConvex : ¬ SegCross a.1 c.1 b.1 d.1
  empty_abc : IsEmptyTriangle P {a, b, c}
  empty_cda : IsEmptyTriangle P {c, d, a}

/-- The unique internal diagonal of an empty non-convex quadrilateral. -/
@[expose]
def NonConvexEmptyQuad.internalDiag {P : Finset Point2D} (q : NonConvexEmptyQuad P) : Sym2 P :=
  s(q.a, q.c)

theorem NonConvexEmptyQuad.internalDiag_eq {P : Finset Point2D} (q : NonConvexEmptyQuad P) :
    q.internalDiag = s(q.a, q.c) := rfl

/-- The four boundary edges of an empty non-convex quadrilateral. -/
noncomputable def NonConvexEmptyQuad.boundaryEdges {P : Finset Point2D}
    (q : NonConvexEmptyQuad P) : Finset (Sym2 P) :=
  let _ := Classical.decEq (Sym2 P)
  {s(q.a, q.b), s(q.b, q.c), s(q.c, q.d), s(q.d, q.a)}

theorem NonConvexEmptyQuad.mem_boundaryEdges {P : Finset Point2D} (q : NonConvexEmptyQuad P)
    {e : Sym2 P} :
    e ∈ q.boundaryEdges ↔
      e = s(q.a, q.b) ∨ e = s(q.b, q.c) ∨ e = s(q.c, q.d) ∨ e = s(q.d, q.a) := by
  classical
  simp [NonConvexEmptyQuad.boundaryEdges]

/-! ### Axis-Aligned Bounding Box (AABB) and Spatial Hashing (`main.tex:188-215`) -/

/-- An axis-aligned bounding box `[xMin, xMax] × [yMin, yMax]` in `ℝ²`. -/
@[ext]
structure AABB where
  /-- Minimum x-coordinate of the bounding box. -/
  xMin : ℝ
  /-- Maximum x-coordinate of the bounding box. -/
  xMax : ℝ
  /-- Minimum y-coordinate of the bounding box. -/
  yMin : ℝ
  /-- Maximum y-coordinate of the bounding box. -/
  yMax : ℝ
  hx : xMin ≤ xMax
  hy : yMin ≤ yMax

/-- Point membership in an axis-aligned bounding box. -/
def AABB.mem (B : AABB) (p : Point2D) : Prop :=
  B.xMin ≤ p 0 ∧ p 0 ≤ B.xMax ∧ B.yMin ≤ p 1 ∧ p 1 ≤ B.yMax

/-- Area `(xMax - xMin) * (yMax - yMin)` of an axis-aligned bounding box. -/
def AABB.area (B : AABB) : ℝ :=
  (B.xMax - B.xMin) * (B.yMax - B.yMin)

theorem AABB.area_nonneg (B : AABB) : 0 ≤ B.area :=
  mul_nonneg (sub_nonneg.mpr B.hx) (sub_nonneg.mpr B.hy)

/-- The tight axis-aligned bounding box of a nonempty finite point set `Q ⊆ ℝ²`. -/
noncomputable def aabbOfFinset (Q : Finset Point2D) (hQ : Q.Nonempty) : AABB :=
  let _ := Classical.decEq ℝ
  { xMin := (Q.image fun p ↦ p 0).min' (hQ.image _)
    xMax := (Q.image fun p ↦ p 0).max' (hQ.image _)
    yMin := (Q.image fun p ↦ p 1).min' (hQ.image _)
    yMax := (Q.image fun p ↦ p 1).max' (hQ.image _)
    hx := Finset.min'_le _ _ (Finset.max'_mem _ _)
    hy := Finset.min'_le _ _ (Finset.max'_mem _ _) }

theorem mem_aabbOfFinset_of_mem {Q : Finset Point2D} (hQ : Q.Nonempty) {p : Point2D}
    (hp : p ∈ Q) : (aabbOfFinset Q hQ).mem p := by
  classical
  unfold aabbOfFinset AABB.mem
  dsimp only
  refine ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem (fun q : Point2D ↦ q 0) hp),
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun q : Point2D ↦ q 0) hp),
    Finset.min'_le _ _ (Finset.mem_image_of_mem (fun q : Point2D ↦ q 1) hp),
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun q : Point2D ↦ q 1) hp)⟩

/-- Every point in `convexHull ℝ Q` lies in `aabbOfFinset Q hQ` (soundness of AABB pruning for
k-d trees and spatial hashing, `main.tex:188-203`). -/
theorem mem_aabbOfFinset_of_mem_convexHull {Q : Finset Point2D} (hQ : Q.Nonempty) {p : Point2D}
    (hp : p ∈ convexHull ℝ (Q : Set Point2D)) : (aabbOfFinset Q hQ).mem p := by
  rw [_root_.convexHull_eq] at hp
  rcases hp with ⟨ι, t, w, z, hw0, hw1, hz, hcm⟩
  rw [t.centerMass_eq_of_sum_1 z hw1] at hcm
  have hx0 : ∑ i ∈ t, w i * z i 0 = p 0 := by
    have := congrArg (fun q : Point2D ↦ q 0) hcm
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hx1 : ∑ i ∈ t, w i * z i 1 = p 1 := by
    have := congrArg (fun q : Point2D ↦ q 1) hcm
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  set B := aabbOfFinset Q hQ
  have hmem : ∀ i ∈ t, B.mem (z i) := fun i hi ↦ mem_aabbOfFinset_of_mem hQ (hz i hi)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc B.xMin = ∑ i ∈ t, w i * B.xMin := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i ∈ t, w i * z i 0 :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hmem i hi).1 (hw0 i hi)
      _ = p 0 := hx0
  · calc p 0 = ∑ i ∈ t, w i * z i 0 := hx0.symm
      _ ≤ ∑ i ∈ t, w i * B.xMax :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hmem i hi).2.1 (hw0 i hi)
      _ = B.xMax := by rw [← Finset.sum_mul, hw1, one_mul]
  · calc B.yMin = ∑ i ∈ t, w i * B.yMin := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i ∈ t, w i * z i 1 :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hmem i hi).2.2.1 (hw0 i hi)
      _ = p 1 := hx1
  · calc p 1 = ∑ i ∈ t, w i * z i 1 := hx1.symm
      _ ≤ ∑ i ∈ t, w i * B.yMax :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hmem i hi).2.2.2 (hw0 i hi)
      _ = B.yMax := by rw [← Finset.sum_mul, hw1, one_mul]

/-- The uniform-grid cell side length `s = √((xMax - xMin) * (yMax - yMin) / N)` of Equation (1)
(`main.tex:210-212`). -/
noncomputable def spatialHashCellSize (P : Finset Point2D) (hP : P.Nonempty) : ℝ :=
  Real.sqrt ((aabbOfFinset P hP).area / (P.card : ℝ))

theorem spatialHashCellSize_nonneg (P : Finset Point2D) (hP : P.Nonempty) :
    0 ≤ spatialHashCellSize P hP :=
  Real.sqrt_nonneg _

/-- **Spatial hashing area balance (`main.tex:215`)**: `N` square cells of side length `s` cover
the exact area of the global bounding box (`N * s^2 = area(aabb(P))`). -/
theorem spatialHash_area_balance (P : Finset Point2D) (hP : P.Nonempty) :
    (P.card : ℝ) * (spatialHashCellSize P hP) ^ 2 = (aabbOfFinset P hP).area := by
  have hcard_pos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  have hdiv : 0 ≤ (aabbOfFinset P hP).area / (P.card : ℝ) :=
    div_nonneg (aabbOfFinset P hP).area_nonneg hcard_pos.le
  rw [spatialHashCellSize, Real.sq_sqrt hdiv, mul_div_cancel₀ _ hcard_pos.ne']

/-- The uniform-grid cell index `(⌊(x - x0) / s⌋, ⌊(y - y0) / s⌋)` assigned to a point `p`
(`main.tex:203`). -/
noncomputable def gridCell (s x0 y0 : ℝ) (p : Point2D) : ℤ × ℤ :=
  (⌊(p 0 - x0) / s⌋, ⌊(p 1 - y0) / s⌋)

/-- **Spatial hashing range-query soundness (`main.tex:203`)**: for any positive cell side length
`s > 0`, any point `p ∈ convexHull ℝ Q` is bucketed into a grid cell whose integer coordinates lie
within the grid range spanned by `aabbOfFinset Q hQ`. -/
theorem gridCell_mem_range_of_mem_convexHull {s x0 y0 : ℝ} (hs : 0 < s)
    {Q : Finset Point2D} (hQ : Q.Nonempty) {p : Point2D}
    (hp : p ∈ convexHull ℝ (Q : Set Point2D)) :
    ⌊((aabbOfFinset Q hQ).xMin - x0) / s⌋ ≤ (gridCell s x0 y0 p).1 ∧
    (gridCell s x0 y0 p).1 ≤ ⌊((aabbOfFinset Q hQ).xMax - x0) / s⌋ ∧
    ⌊((aabbOfFinset Q hQ).yMin - y0) / s⌋ ≤ (gridCell s x0 y0 p).2 ∧
    (gridCell s x0 y0 p).2 ≤ ⌊((aabbOfFinset Q hQ).yMax - y0) / s⌋ := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := mem_aabbOfFinset_of_mem_convexHull hQ hp
  refine ⟨Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hx1 x0) hs.le),
    Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hx2 x0) hs.le),
    Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hy1 y0) hs.le),
    Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hy2 y0) hs.le)⟩

end Papers.arxiv_2603_22456
