module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmaya Karmarkar, Yves Lucet,
   "Computing the convex envelope of bivariate piecewise linear-quadratic functions in linear
   time", arXiv:2609.19343 (v1), https://arxiv.org/abs/2609.19343. Original paper copyright
   (c) 2026 Tanmaya Karmarkar, Yves Lucet, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Convex.ConvexEnvelope

import Mathlib.Analysis.Convex.Join

/-!
# Convex Envelopes of the Bilinear Form on Triangles with Zero or One Convex Edge

Closed-form formulas and convex-analytic verifications for the convex envelope of the planar
bilinear form $(x, y) \mapsto x y$ over triangles in $\mathbb{R}^2$ with zero or one strictly
convex edge, together with the horizontal chord reduction for three-convex-edge triangles:

- **Bilinear form and edge convexity classification**: `bilinearProd` on
  `EuclideanSpace ℝ (Fin 2)` together with exact characterizations of strict convexity
  (`strictConvexOn_segment_bilinearProd_iff`) and concavity (`concaveOn_segment_bilinearProd_iff`)
  along any line segment via the slope sign $(v_0 - u_0)(v_1 - u_1)$, and the affine-combination
  identity `bilinearProd_combo`.
- **Horizontal splitting of three-convex-edge triangles**: `horizSplitPoint` splits any triangle
  with $v_{1,0} < v_{2,0} < v_{3,0}$ and $v_{1,1} < v_{2,1} < v_{3,1}$ along the horizontal chord
  through $v_2$ into two sub-triangles (`convexHull_eq_union_horizSplitPoint`), each having two
  strictly convex edges and one horizontal concave (affine) edge
  (`strictConvexOn_subedges_horizSplitPoint`).
- **Triangles with zero convex edges**: `triangleDet`, `triangleAffineA`, `triangleAffineB`,
  `triangleAffineC`, and the affine interpolant `triangleNoConvexEnv`, proved to be the convex
  envelope of `bilinearProd` whenever all three edges have nonpositive coordinate-difference
  product (`isConvexEnvelopeOn_triangleNoConvexEnv`), together with the explicit instance on
  $\mathrm{conv}\{(1,-1), (-1,-1), (-1,1)\}$ (`isConvexEnvelopeOn_exampleNoConvex`).
- **Triangles with one convex edge**: `bilinearRationalRaw`, `triangleOneConvexEnv`, radial
  interpolation (`triangleOneConvexEnv_ray_interp`), the quadratic-over-linear decomposition
  `bilinearXi0`, `bilinearXi1`, `bilinearXi2` (`bilinearXi_sq_div_add_eq_bilinearRationalRaw`),
  continuous vertex limit (`tendsto_triangleOneConvexEnv_vertex`), convex-envelope exactness
  (`isConvexEnvelopeOn_triangleOneConvexEnv`), and the explicit instance on
  $\mathrm{conv}\{(2,0), (0,0), (1,1)\}$ (`isConvexEnvelopeOn_exampleOneConvex`).

## Main declarations

- `Papers.arxiv_2609_19343.bilinearProd`, `Papers.arxiv_2609_19343.bilinearProd_combo`,
  `Papers.arxiv_2609_19343.strictConvexOn_segment_bilinearProd_iff`,
  `Papers.arxiv_2609_19343.concaveOn_segment_bilinearProd_iff`.
- `Papers.arxiv_2609_19343.horizSplitPoint`,
  `Papers.arxiv_2609_19343.convexHull_eq_union_horizSplitPoint`,
  `Papers.arxiv_2609_19343.strictConvexOn_subedges_horizSplitPoint`.
- `Papers.arxiv_2609_19343.triangleDet`, `Papers.arxiv_2609_19343.triangleAffineA`,
  `Papers.arxiv_2609_19343.triangleAffineB`, `Papers.arxiv_2609_19343.triangleAffineC`,
  `Papers.arxiv_2609_19343.triangleNoConvexEnv`,
  `Papers.arxiv_2609_19343.isConvexEnvelopeOn_triangleNoConvexEnv`,
  `Papers.arxiv_2609_19343.isConvexEnvelopeOn_exampleNoConvex`.
- `Papers.arxiv_2609_19343.bilinearRationalRaw`, `Papers.arxiv_2609_19343.triangleOneConvexEnv`,
  `Papers.arxiv_2609_19343.triangleOneConvexEnv_ray_interp`,
  `Papers.arxiv_2609_19343.bilinearXi0`, `Papers.arxiv_2609_19343.bilinearXi1`,
  `Papers.arxiv_2609_19343.bilinearXi2`,
  `Papers.arxiv_2609_19343.bilinearXi_sq_div_add_eq_bilinearRationalRaw`,
  `Papers.arxiv_2609_19343.tendsto_triangleOneConvexEnv_vertex`,
  `Papers.arxiv_2609_19343.isConvexEnvelopeOn_triangleOneConvexEnv`,
  `Papers.arxiv_2609_19343.isConvexEnvelopeOn_exampleOneConvex`.

## Source correspondence

Corresponds to `biconjugate.tex` (`arXiv:2609.19343v1`):
- `\label{s:convexenvelope_formulae}` (Section 2 & Appendix A, lines 214–217, 822–832):
  `bilinearProd`, `strictConvexOn_segment_bilinearProd_iff`, `concaveOn_segment_bilinearProd_iff`,
  `horizSplitPoint`, `convexHull_eq_union_horizSplitPoint`,
  `strictConvexOn_subedges_horizSplitPoint`.
- `\label{noconvexEdge}` & `\label{Example1}` (Appendix A.1, lines 833–877):
  `triangleDet`, `triangleAffineA`, `triangleAffineB`, `triangleAffineC`, `triangleNoConvexEnv`,
  `isConvexEnvelopeOn_triangleNoConvexEnv`, `isConvexEnvelopeOn_exampleNoConvex`.
- `\label{optvE}`, & `\label{Example2}`
  (Section 5 & Appendix A.2, lines 551–566, 880–960): `bilinearRationalRaw`,
  `triangleOneConvexEnv`, `triangleOneConvexEnv_ray_interp`, `bilinearXi0`, `bilinearXi1`,
  `bilinearXi2`, `bilinearXi_sq_div_add_eq_bilinearRationalRaw`,
  `tendsto_triangleOneConvexEnv_vertex`, `isConvexEnvelopeOn_triangleOneConvexEnv`,
  `isConvexEnvelopeOn_exampleOneConvex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19343

/-! ### Private Convex Hull Helpers -/

private lemma mem_convexHull_triple_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v₁ v₂ v₃ x : E} :
    x ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) ↔
      ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
        w₁ • v₁ + w₂ • v₂ + w₃ • v₃ = x := by
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin]
  constructor
  · rintro ⟨_, rfl, z, ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩, a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
    refine ⟨a₁, b₁ * a₂, b₁ * b₂, ha₁, mul_nonneg hb₁ ha₂, mul_nonneg hb₁ hb₂, ?_, ?_⟩
    · linear_combination b₁ * hab₂ + hab₁
    · simp only [smul_add, mul_smul, add_assoc]
  · rintro ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    rcases eq_or_lt_of_le (add_nonneg hw₂ hw₃) with h0 | hpos
    · have hw₂0 : w₂ = 0 := le_antisymm (by linarith) hw₂
      have hw₃0 : w₃ = 0 := le_antisymm (by linarith) hw₃
      have hw₁1 : w₁ = 1 := by linarith
      refine ⟨v₁, rfl, v₂, left_mem_segment ℝ v₂ v₃, 1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
      simp [hw₁1, hw₂0, hw₃0]
    · refine ⟨v₁, rfl, (w₂ / (w₂ + w₃)) • v₂ + (w₃ / (w₂ + w₃)) • v₃,
        ⟨w₂ / (w₂ + w₃), w₃ / (w₂ + w₃), div_nonneg hw₂ hpos.le, div_nonneg hw₃ hpos.le,
          by rw [← add_div, div_self hpos.ne'], rfl⟩,
        w₁, w₂ + w₃, hw₁, hpos.le, by linarith, ?_⟩
      have hne : w₂ + w₃ ≠ 0 := hpos.ne'
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hne, add_assoc]

private lemma mem_convexHull_triple_ray {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v₁ v₂ v₃ x : E} (hx : x ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E)) :
    x = v₁ ∨ ∃ s a b : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      x = (1 - s) • v₁ + s • (a • v₂ + b • v₃) := by
  rcases mem_convexHull_triple_iff.mp hx with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
  set s := w₂ + w₃
  by_cases hs0 : s = 0
  · left
    have hw₂0 : w₂ = 0 := le_antisymm (by linarith) hw₂
    have hw₃0 : w₃ = 0 := le_antisymm (by linarith) hw₃
    have hw₁1 : w₁ = 1 := by linarith
    simp [hw₁1, hw₂0, hw₃0]
  · right
    have hs_pos : 0 < s := lt_of_le_of_ne (add_nonneg hw₂ hw₃) (Ne.symm hs0)
    refine ⟨s, w₂ / s, w₃ / s, hs_pos, by linarith, div_nonneg hw₂ hs_pos.le,
      div_nonneg hw₃ hs_pos.le, by rw [← add_div, div_self hs_pos.ne'], ?_⟩
    have hw₁_eq : w₁ = 1 - s := by linarith
    simp only [hw₁_eq, smul_add, smul_smul, mul_div_cancel₀ _ hs_pos.ne', add_assoc]

/-! ### 1. Bilinear Form and Convex-Edge Classification -/

/-- The canonical planar bilinear form $(x_0, x_1) \mapsto x_0 x_1$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def bilinearProd (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * x 1

/-- Definitional expansion of `Papers.arxiv_2609_19343.bilinearProd`. -/
theorem bilinearProd_def :
    bilinearProd = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1 := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.bilinearProd` on `x` as `x 0 * x 1`. -/
@[simp, grind =]
theorem bilinearProd_apply (x : EuclideanSpace ℝ (Fin 2)) :
    bilinearProd x = x 0 * x 1 := (rfl)

/-- Exact identity for `bilinearProd` along an affine combination $a u + b v$ with $a + b = 1$:
$(a u + b v)_0 (a u + b v)_1 = a u_0 u_1 + b v_0 v_1 - a b (v_0 - u_0)(v_1 - u_1)$. -/
theorem bilinearProd_combo (u v : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (hab : a + b = 1) :
    bilinearProd (a • u + b • v) =
      a * bilinearProd u + b * bilinearProd v -
        a * b * ((v 0 - u 0) * (v 1 - u 1)) := by
  have hb : b = 1 - a := by linarith
  simp only [bilinearProd_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hb]
  ring

/-- For distinct endpoints $u \ne v$ in $\mathbb{R}^2$, the bilinear form `bilinearProd` is
strictly convex on `segment ℝ u v` if and only if $(v_0 - u_0)(v_1 - u_1) > 0$ (the segment has
strictly positive finite slope). -/
theorem strictConvexOn_segment_bilinearProd_iff {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) :
    StrictConvexOn ℝ (segment ℝ u v) bilinearProd ↔
      0 < (v 0 - u 0) * (v 1 - u 1) := by
  constructor
  · intro hsc
    have hmid := @hsc.2 u (left_mem_segment ℝ u v) v (right_mem_segment ℝ u v) huv
      (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    have hident := bilinearProd_combo u v (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
    dsimp only [smul_eq_mul] at hmid
    linarith
  · intro hpos
    refine ⟨convex_segment u v, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    rw [segment_eq_image ℝ u v] at hx hy
    rcases hx with ⟨sx, -, rfl⟩
    rcases hy with ⟨sy, -, rfl⟩
    have hs_ne : sy ≠ sx := fun heq ↦ hxy (by rw [heq])
    have hsq : 0 < (sy - sx) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs_ne)
    have hprod_pos : 0 < a * b * ((sy - sx) ^ 2 * ((v 0 - u 0) * (v 1 - u 1))) :=
      mul_pos (mul_pos ha hb) (mul_pos hsq hpos)
    have hdiff : (((1 - sy) • u + sy • v) 0 - ((1 - sx) • u + sx • v) 0) *
        (((1 - sy) • u + sy • v) 1 - ((1 - sx) • u + sx • v) 1) =
        (sy - sx) ^ 2 * ((v 0 - u 0) * (v 1 - u 1)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hident := bilinearProd_combo ((1 - sx) • u + sx • v) ((1 - sy) • u + sy • v) hab
    rw [hdiff] at hident
    dsimp only [smul_eq_mul]
    linarith

/-- Along any segment `segment ℝ u v` in $\mathbb{R}^2$, the bilinear form `bilinearProd` is
concave if and only if $(v_0 - u_0)(v_1 - u_1) \le 0$ (the segment is horizontal, vertical,
degenerate, or has negative slope). -/
theorem concaveOn_segment_bilinearProd_iff (u v : EuclideanSpace ℝ (Fin 2)) :
    ConcaveOn ℝ (segment ℝ u v) bilinearProd ↔
      (v 0 - u 0) * (v 1 - u 1) ≤ 0 := by
  constructor
  · intro hconc
    have hmid := @hconc.2 u (left_mem_segment ℝ u v) v (right_mem_segment ℝ u v)
      (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    have hident := bilinearProd_combo u v (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
    dsimp only [smul_eq_mul] at hmid
    linarith
  · intro hle
    refine ⟨convex_segment u v, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [segment_eq_image ℝ u v] at hx hy
    rcases hx with ⟨sx, -, rfl⟩
    rcases hy with ⟨sy, -, rfl⟩
    have hsq : 0 ≤ (sy - sx) ^ 2 := sq_nonneg _
    have hprod_nonpos : a * b * ((sy - sx) ^ 2 * ((v 0 - u 0) * (v 1 - u 1))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb)
        (mul_nonpos_of_nonneg_of_nonpos hsq hle)
    have hdiff : (((1 - sy) • u + sy • v) 0 - ((1 - sx) • u + sx • v) 0) *
        (((1 - sy) • u + sy • v) 1 - ((1 - sx) • u + sx • v) 1) =
        (sy - sx) ^ 2 * ((v 0 - u 0) * (v 1 - u 1)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hident := bilinearProd_combo ((1 - sx) • u + sx • v) ((1 - sy) • u + sy • v) hab
    rw [hdiff] at hident
    dsimp only [smul_eq_mul]
    linarith

/-! ### 2. Horizontal Split of Three-Convex-Edge Triangles -/

/-- Horizontal splitting point on the edge $v_1 v_3$ at height $y = v_{2,1}$, defined by affine
interpolation with parameter $t = (v_{2,1} - v_{1,1}) / (v_{3,1} - v_{1,1})$. -/
noncomputable def horizSplitPoint (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ((v₃ 1 - v₂ 1) / (v₃ 1 - v₁ 1)) • v₁ + ((v₂ 1 - v₁ 1) / (v₃ 1 - v₁ 1)) • v₃

/-- Definitional expansion of `Papers.arxiv_2609_19343.horizSplitPoint`. -/
theorem horizSplitPoint_def (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    horizSplitPoint v₁ v₂ v₃ =
      ((v₃ 1 - v₂ 1) / (v₃ 1 - v₁ 1)) • v₁ + ((v₂ 1 - v₁ 1) / (v₃ 1 - v₁ 1)) • v₃ := (rfl)

/-- Coordinate evaluation of `Papers.arxiv_2609_19343.horizSplitPoint`. -/
@[simp, grind =]
theorem horizSplitPoint_apply (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    horizSplitPoint v₁ v₂ v₃ i =
      ((v₃ 1 - v₂ 1) / (v₃ 1 - v₁ 1)) * v₁ i + ((v₂ 1 - v₁ 1) / (v₃ 1 - v₁ 1)) * v₃ i := (rfl)

/-- When $v_{1,1} \le v_{2,1} \le v_{3,1}$ and $v_{1,1} < v_{3,1}$, `horizSplitPoint v₁ v₂ v₃` lies
on `segment ℝ v₁ v₃`. -/
theorem horizSplitPoint_mem_segment {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hy₁₂ : v₁ 1 ≤ v₂ 1) (hy₂₃ : v₂ 1 ≤ v₃ 1) (hy₁₃ : v₁ 1 < v₃ 1) :
    horizSplitPoint v₁ v₂ v₃ ∈ segment ℝ v₁ v₃ := by
  have hden : 0 < v₃ 1 - v₁ 1 := sub_pos.mpr hy₁₃
  refine ⟨(v₃ 1 - v₂ 1) / (v₃ 1 - v₁ 1), (v₂ 1 - v₁ 1) / (v₃ 1 - v₁ 1),
    div_nonneg (sub_nonneg.mpr hy₂₃) hden.le, div_nonneg (sub_nonneg.mpr hy₁₂) hden.le, ?_, rfl⟩
  rw [← add_div, div_eq_one_iff_eq hden.ne']
  ring

/-- When $v_{1,1} \ne v_{3,1}$, the second coordinate of `horizSplitPoint v₁ v₂ v₃` equals
$v_{2,1}$. -/
theorem horizSplitPoint_snd {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)} (hne : v₁ 1 ≠ v₃ 1) :
    horizSplitPoint v₁ v₂ v₃ 1 = v₂ 1 := by
  have hden : v₃ 1 - v₁ 1 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [horizSplitPoint_apply]
  field_simp [hden]
  ring

private lemma segment_eq_union_of_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y z : E} (hy : y ∈ segment ℝ x z) :
    segment ℝ x z = segment ℝ x y ∪ segment ℝ y z := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset ((convex_segment x z).segment_subset (left_mem_segment ℝ x z) hy)
      ((convex_segment x z).segment_subset hy (right_mem_segment ℝ x z)))
  rw [segment_eq_image ℝ x z] at hy ⊢
  rcases hy with ⟨θ₀, ⟨hθ₀_0, hθ₀_1⟩, rfl⟩
  rintro _ ⟨θ, ⟨hθ_0, hθ_1⟩, rfl⟩
  rcases le_or_gt θ θ₀ with hle | hgt
  · left
    rw [segment_eq_image ℝ]
    rcases eq_or_lt_of_le hθ₀_0 with rfl | hpos
    · have h0 : θ = 0 := le_antisymm hle hθ_0
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by subst h0; simp⟩
    · refine ⟨θ / θ₀, ⟨div_nonneg hθ_0 hpos.le, (div_le_one hpos).mpr hle⟩, ?_⟩
      have hne : θ₀ ≠ 0 := hpos.ne'
      simp only [smul_add, smul_smul]
      have hc1 : 1 - θ / θ₀ + θ / θ₀ * (1 - θ₀) = 1 - θ := by field_simp [hne]; ring
      have hc2 : θ / θ₀ * θ₀ = θ := div_mul_cancel₀ θ hne
      rw [← add_assoc, ← add_smul, hc1, hc2]
  · right
    rw [segment_eq_image ℝ]
    have h1_pos : 0 < 1 - θ₀ := by linarith
    refine ⟨(θ - θ₀) / (1 - θ₀),
      ⟨div_nonneg (by linarith) h1_pos.le, (div_le_one h1_pos).mpr (by linarith)⟩, ?_⟩
    have hne : 1 - θ₀ ≠ 0 := h1_pos.ne'
    simp only [smul_add, smul_smul]
    have hc1 : (1 - (θ - θ₀) / (1 - θ₀)) * (1 - θ₀) = 1 - θ := by field_simp [hne]; ring
    have hc2 : (1 - (θ - θ₀) / (1 - θ₀)) * θ₀ + (θ - θ₀) / (1 - θ₀) = θ := by
      field_simp [hne]; ring
    rw [add_assoc, ← add_smul, hc1, hc2]

/-- Splitting `convexHull ℝ {v₁, v₂, v₃}` along the horizontal chord through `v₂` decomposes the
triangle into two sub-triangles sharing the horizontal edge
`segment ℝ v₂ (horizSplitPoint v₁ v₂ v₃)`. -/
theorem convexHull_eq_union_horizSplitPoint {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hy₁₂ : v₁ 1 ≤ v₂ 1) (hy₂₃ : v₂ 1 ≤ v₃ 1) (hy₁₃ : v₁ 1 < v₃ 1) :
    convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ {v₁, v₂, horizSplitPoint v₁ v₂ v₃} ∪
        convexHull ℝ {v₂, horizSplitPoint v₁ v₂ v₃, v₃} := by
  set w := horizSplitPoint v₁ v₂ v₃
  have hw : w ∈ segment ℝ v₁ v₃ := horizSplitPoint_mem_segment hy₁₂ hy₂₃ hy₁₃
  calc
    convexHull ℝ {v₁, v₂, v₃}
        = convexHull ℝ {v₂, v₁, v₃} := by congr 1; ext x; simp [or_left_comm]
    _ = convexJoin ℝ {v₂} (segment ℝ v₁ v₃) := (convexJoin_singleton_segment v₂ v₁ v₃).symm
    _ = convexJoin ℝ {v₂} (segment ℝ v₁ w ∪ segment ℝ w v₃) := by
          rw [segment_eq_union_of_mem hw]
    _ = convexJoin ℝ {v₂} (segment ℝ v₁ w) ∪ convexJoin ℝ {v₂} (segment ℝ w v₃) :=
          convexJoin_union_right _ _ _
    _ = convexHull ℝ {v₂, v₁, w} ∪ convexHull ℝ {v₂, w, v₃} := by
          rw [convexJoin_singleton_segment, convexJoin_singleton_segment]
    _ = convexHull ℝ {v₁, v₂, w} ∪ convexHull ℝ {v₂, w, v₃} := by
          congr 2; ext x; simp [or_left_comm]

/-- On the horizontal chord `segment ℝ v₂ (horizSplitPoint v₁ v₂ v₃)`, the bilinear form
`bilinearProd` is concave (in fact affine, since the second coordinate is constant). -/
theorem concaveOn_segment_horizSplitPoint {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hne : v₁ 1 ≠ v₃ 1) :
    ConcaveOn ℝ (segment ℝ v₂ (horizSplitPoint v₁ v₂ v₃)) bilinearProd := by
  rw [concaveOn_segment_bilinearProd_iff, horizSplitPoint_snd hne, sub_self, mul_zero]

/-- For a three-convex-edge triangle with $v_{1,0} < v_{2,0} < v_{3,0}$ and
$v_{1,1} < v_{2,1} < v_{3,1}$, both sub-edges `segment ℝ v₁ (horizSplitPoint v₁ v₂ v₃)` and
`segment ℝ (horizSplitPoint v₁ v₂ v₃) v₃` are strictly convex for `bilinearProd`, so each
sub-triangle `{v₁, v₂, horizSplitPoint v₁ v₂ v₃}` and `{v₂, horizSplitPoint v₁ v₂ v₃, v₃}` has two
strictly convex edges and one horizontal concave edge. -/
theorem strictConvexOn_subedges_horizSplitPoint {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hx₁₂ : v₁ 0 < v₂ 0) (hx₂₃ : v₂ 0 < v₃ 0)
    (hy₁₂ : v₁ 1 < v₂ 1) (hy₂₃ : v₂ 1 < v₃ 1) :
    StrictConvexOn ℝ (segment ℝ v₁ v₂) bilinearProd ∧
      StrictConvexOn ℝ (segment ℝ v₁ (horizSplitPoint v₁ v₂ v₃)) bilinearProd ∧
      StrictConvexOn ℝ (segment ℝ v₂ v₃) bilinearProd ∧
      StrictConvexOn ℝ (segment ℝ (horizSplitPoint v₁ v₂ v₃) v₃) bilinearProd ∧
      ConcaveOn ℝ (segment ℝ v₂ (horizSplitPoint v₁ v₂ v₃)) bilinearProd := by
  have hx₁₃ : v₁ 0 < v₃ 0 := hx₁₂.trans hx₂₃
  have hy₁₃ : v₁ 1 < v₃ 1 := hy₁₂.trans hy₂₃
  have hden : 0 < v₃ 1 - v₁ 1 := sub_pos.mpr hy₁₃
  have hw1 : horizSplitPoint v₁ v₂ v₃ 1 = v₂ 1 := horizSplitPoint_snd hy₁₃.ne
  have hw0_gt : v₁ 0 < horizSplitPoint v₁ v₂ v₃ 0 := by
    rw [horizSplitPoint_apply]
    have hsub : ((v₃ 1 - v₂ 1) / (v₃ 1 - v₁ 1)) * v₁ 0 +
        ((v₂ 1 - v₁ 1) / (v₃ 1 - v₁ 1)) * v₃ 0 - v₁ 0 =
        ((v₂ 1 - v₁ 1) / (v₃ 1 - v₁ 1)) * (v₃ 0 - v₁ 0) := by
      field_simp [hden.ne']; ring
    have hpos : 0 < ((v₂ 1 - v₁ 1) / (v₃ 1 - v₁ 1)) * (v₃ 0 - v₁ 0) :=
      mul_pos (div_pos (sub_pos.mpr hy₁₂) hden) (sub_pos.mpr hx₁₃)
    linarith
  have hw0_lt : horizSplitPoint v₁ v₂ v₃ 0 < v₃ 0 := by
    rw [horizSplitPoint_apply]
    have hsub : v₃ 0 - (((v₃ 1 - v₂ 1) / (v₃ 1 - v₁ 1)) * v₁ 0 +
        ((v₂ 1 - v₁ 1) / (v₃ 1 - v₁ 1)) * v₃ 0) =
        ((v₃ 1 - v₂ 1) / (v₃ 1 - v₁ 1)) * (v₃ 0 - v₁ 0) := by
      field_simp [hden.ne']; ring
    have hpos : 0 < ((v₃ 1 - v₂ 1) / (v₃ 1 - v₁ 1)) * (v₃ 0 - v₁ 0) :=
      mul_pos (div_pos (sub_pos.mpr hy₂₃) hden) (sub_pos.mpr hx₁₃)
    linarith
  refine ⟨?_, ?_, ?_, ?_, concaveOn_segment_horizSplitPoint hy₁₃.ne⟩
  · rw [strictConvexOn_segment_bilinearProd_iff (fun h ↦ hx₁₂.ne (congrArg (fun p ↦ p 0) h))]
    exact mul_pos (sub_pos.mpr hx₁₂) (sub_pos.mpr hy₁₂)
  · rw [strictConvexOn_segment_bilinearProd_iff (fun h ↦ hw0_gt.ne (congrArg (fun p ↦ p 0) h))]
    rw [hw1]
    exact mul_pos (sub_pos.mpr hw0_gt) (sub_pos.mpr hy₁₂)
  · rw [strictConvexOn_segment_bilinearProd_iff (fun h ↦ hx₂₃.ne (congrArg (fun p ↦ p 0) h))]
    exact mul_pos (sub_pos.mpr hx₂₃) (sub_pos.mpr hy₂₃)
  · rw [strictConvexOn_segment_bilinearProd_iff (fun h ↦ hw0_lt.ne (congrArg (fun p ↦ p 0) h))]
    rw [hw1]
    exact mul_pos (sub_pos.mpr hw0_lt) (sub_pos.mpr hy₂₃)

/-- Signed twice-area determinant
$x_1 y_2 - x_2 y_1 - x_1 y_3 + x_3 y_1 + x_2 y_3 - x_3 y_2$ of a planar triangle with vertices
$v_1, v_2, v_3$. -/
def triangleDet (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 - v₁ 0 * v₃ 1 + v₃ 0 * v₁ 1 + v₂ 0 * v₃ 1 - v₃ 0 * v₂ 1

/-- Definitional expansion of `Papers.arxiv_2609_19343.triangleDet`. -/
theorem triangleDet_def (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleDet v₁ v₂ v₃ =
      v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 - v₁ 0 * v₃ 1 + v₃ 0 * v₁ 1 + v₂ 0 * v₃ 1 - v₃ 0 * v₂ 1 := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.triangleDet` on `v₁`, `v₂`, `v₃`. -/
@[simp, grind =]
theorem triangleDet_apply (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleDet v₁ v₂ v₃ =
      v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 - v₁ 0 * v₃ 1 + v₃ 0 * v₁ 1 + v₂ 0 * v₃ 1 - v₃ 0 * v₂ 1 := (rfl)

/-- When $v_1, v_2, v_3$ are non-collinear (`triangleDet v₁ v₂ v₃ ≠ 0`) and $v_{1,1} \ne v_{3,1}$,
the horizontal splitting point `horizSplitPoint v₁ v₂ v₃` is distinct from $v_2$. -/
theorem horizSplitPoint_ne_of_triangleDet_ne_zero {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hne : v₁ 1 ≠ v₃ 1) (hdet : triangleDet v₁ v₂ v₃ ≠ 0) :
    horizSplitPoint v₁ v₂ v₃ ≠ v₂ := by
  intro heq
  have h0 := congrArg (fun p ↦ p 0) heq
  rw [horizSplitPoint_apply] at h0
  have hden : v₃ 1 - v₁ 1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hlin : (horizSplitPoint v₁ v₂ v₃ 0 - v₂ 0) * (v₃ 1 - v₁ 1) = -triangleDet v₁ v₂ v₃ := by
    rw [horizSplitPoint_apply, triangleDet_apply]
    field_simp [hden]
    ring
  rw [congrArg (fun p ↦ p 0) heq, sub_self, zero_mul] at hlin
  exact hdet (neg_eq_zero.mp hlin.symm)

/-! ### 3. Triangles with Zero Convex Edges -/

/-- First-coordinate coefficient $a$ of the affine interpolant of `bilinearProd` over the triangle
with vertices $v_1, v_2, v_3$. -/
noncomputable def triangleAffineA (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v₁ 0 * v₁ 1 * v₂ 1 - v₁ 0 * v₁ 1 * v₃ 1 - v₂ 0 * v₁ 1 * v₂ 1 + v₂ 0 * v₂ 1 * v₃ 1 +
    v₃ 0 * v₁ 1 * v₃ 1 - v₃ 0 * v₂ 1 * v₃ 1) / triangleDet v₁ v₂ v₃

/-- Definitional expansion of `Papers.arxiv_2609_19343.triangleAffineA`. -/
theorem triangleAffineA_def (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleAffineA v₁ v₂ v₃ =
      (v₁ 0 * v₁ 1 * v₂ 1 - v₁ 0 * v₁ 1 * v₃ 1 - v₂ 0 * v₁ 1 * v₂ 1 + v₂ 0 * v₂ 1 * v₃ 1 +
        v₃ 0 * v₁ 1 * v₃ 1 - v₃ 0 * v₂ 1 * v₃ 1) / triangleDet v₁ v₂ v₃ := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.triangleAffineA` on `v₁`, `v₂`, `v₃`. -/
@[simp, grind =]
theorem triangleAffineA_apply (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleAffineA v₁ v₂ v₃ =
      (v₁ 0 * v₁ 1 * v₂ 1 - v₁ 0 * v₁ 1 * v₃ 1 - v₂ 0 * v₁ 1 * v₂ 1 + v₂ 0 * v₂ 1 * v₃ 1 +
        v₃ 0 * v₁ 1 * v₃ 1 - v₃ 0 * v₂ 1 * v₃ 1) / triangleDet v₁ v₂ v₃ := (rfl)

/-- Second-coordinate coefficient $b$ of the affine interpolant of `bilinearProd` over the triangle
with vertices $v_1, v_2, v_3$. -/
noncomputable def triangleAffineB (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v₁ 0 * v₂ 0 * v₂ 1 - v₁ 0 * v₂ 0 * v₁ 1 + v₁ 0 * v₃ 0 * v₁ 1 - v₁ 0 * v₃ 0 * v₃ 1 -
    v₂ 0 * v₃ 0 * v₂ 1 + v₂ 0 * v₃ 0 * v₃ 1) / triangleDet v₁ v₂ v₃

/-- Definitional expansion of `Papers.arxiv_2609_19343.triangleAffineB`. -/
theorem triangleAffineB_def (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleAffineB v₁ v₂ v₃ =
      (v₁ 0 * v₂ 0 * v₂ 1 - v₁ 0 * v₂ 0 * v₁ 1 + v₁ 0 * v₃ 0 * v₁ 1 - v₁ 0 * v₃ 0 * v₃ 1 -
        v₂ 0 * v₃ 0 * v₂ 1 + v₂ 0 * v₃ 0 * v₃ 1) / triangleDet v₁ v₂ v₃ := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.triangleAffineB` on `v₁`, `v₂`, `v₃`. -/
@[simp, grind =]
theorem triangleAffineB_apply (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleAffineB v₁ v₂ v₃ =
      (v₁ 0 * v₂ 0 * v₂ 1 - v₁ 0 * v₂ 0 * v₁ 1 + v₁ 0 * v₃ 0 * v₁ 1 - v₁ 0 * v₃ 0 * v₃ 1 -
        v₂ 0 * v₃ 0 * v₂ 1 + v₂ 0 * v₃ 0 * v₃ 1) / triangleDet v₁ v₂ v₃ := (rfl)

/-- Constant term $c$ of the affine interpolant of `bilinearProd` over the triangle with vertices
$v_1, v_2, v_3$. -/
noncomputable def triangleAffineC (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v₁ 0 * v₂ 0 * v₁ 1 * v₃ 1 - v₁ 0 * v₃ 0 * v₁ 1 * v₂ 1 - v₁ 0 * v₂ 0 * v₂ 1 * v₃ 1 +
    v₂ 0 * v₃ 0 * v₁ 1 * v₂ 1 + v₁ 0 * v₃ 0 * v₂ 1 * v₃ 1 - v₂ 0 * v₃ 0 * v₁ 1 * v₃ 1) /
    triangleDet v₁ v₂ v₃

/-- Definitional expansion of `Papers.arxiv_2609_19343.triangleAffineC`. -/
theorem triangleAffineC_def (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleAffineC v₁ v₂ v₃ =
      (v₁ 0 * v₂ 0 * v₁ 1 * v₃ 1 - v₁ 0 * v₃ 0 * v₁ 1 * v₂ 1 - v₁ 0 * v₂ 0 * v₂ 1 * v₃ 1 +
        v₂ 0 * v₃ 0 * v₁ 1 * v₂ 1 + v₁ 0 * v₃ 0 * v₂ 1 * v₃ 1 - v₂ 0 * v₃ 0 * v₁ 1 * v₃ 1) /
        triangleDet v₁ v₂ v₃ := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.triangleAffineC` on `v₁`, `v₂`, `v₃`. -/
@[simp, grind =]
theorem triangleAffineC_apply (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleAffineC v₁ v₂ v₃ =
      (v₁ 0 * v₂ 0 * v₁ 1 * v₃ 1 - v₁ 0 * v₃ 0 * v₁ 1 * v₂ 1 - v₁ 0 * v₂ 0 * v₂ 1 * v₃ 1 +
        v₂ 0 * v₃ 0 * v₁ 1 * v₂ 1 + v₁ 0 * v₃ 0 * v₂ 1 * v₃ 1 - v₂ 0 * v₃ 0 * v₁ 1 * v₃ 1) /
        triangleDet v₁ v₂ v₃ := (rfl)

/-- Affine convex-envelope formula $a x_0 + b x_1 + c$ for `bilinearProd` on a triangle with
zero convex edges. -/
noncomputable def triangleNoConvexEnv (v₁ v₂ v₃ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  triangleAffineA v₁ v₂ v₃ * x 0 + triangleAffineB v₁ v₂ v₃ * x 1 + triangleAffineC v₁ v₂ v₃

/-- Definitional expansion of `Papers.arxiv_2609_19343.triangleNoConvexEnv`. -/
theorem triangleNoConvexEnv_def (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) :
    triangleNoConvexEnv v₁ v₂ v₃ =
      fun x ↦ triangleAffineA v₁ v₂ v₃ * x 0 + triangleAffineB v₁ v₂ v₃ * x 1 +
        triangleAffineC v₁ v₂ v₃ := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.triangleNoConvexEnv` at `x`. -/
@[simp, grind =]
theorem triangleNoConvexEnv_apply (v₁ v₂ v₃ x : EuclideanSpace ℝ (Fin 2)) :
    triangleNoConvexEnv v₁ v₂ v₃ x =
      triangleAffineA v₁ v₂ v₃ * x 0 + triangleAffineB v₁ v₂ v₃ * x 1 +
        triangleAffineC v₁ v₂ v₃ := (rfl)

/-- Vertex interpolation at $v_1$ when `triangleDet v₁ v₂ v₃ ≠ 0`. -/
theorem triangleNoConvexEnv_vertex_one {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hdet : triangleDet v₁ v₂ v₃ ≠ 0) :
    triangleNoConvexEnv v₁ v₂ v₃ v₁ = bilinearProd v₁ := by
  rw [triangleNoConvexEnv_apply, triangleAffineA_apply, triangleAffineB_apply,
    triangleAffineC_apply, bilinearProd_apply]
  field_simp [hdet]
  rw [triangleDet_apply]
  ring

/-- Vertex interpolation at $v_2$ when `triangleDet v₁ v₂ v₃ ≠ 0`. -/
theorem triangleNoConvexEnv_vertex_two {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hdet : triangleDet v₁ v₂ v₃ ≠ 0) :
    triangleNoConvexEnv v₁ v₂ v₃ v₂ = bilinearProd v₂ := by
  rw [triangleNoConvexEnv_apply, triangleAffineA_apply, triangleAffineB_apply,
    triangleAffineC_apply, bilinearProd_apply]
  field_simp [hdet]
  rw [triangleDet_apply]
  ring

/-- Vertex interpolation at $v_3$ when `triangleDet v₁ v₂ v₃ ≠ 0`. -/
theorem triangleNoConvexEnv_vertex_three {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hdet : triangleDet v₁ v₂ v₃ ≠ 0) :
    triangleNoConvexEnv v₁ v₂ v₃ v₃ = bilinearProd v₃ := by
  rw [triangleNoConvexEnv_apply, triangleAffineA_apply, triangleAffineB_apply,
    triangleAffineC_apply, bilinearProd_apply]
  field_simp [hdet]
  rw [triangleDet_apply]
  ring

private lemma convexOn_affine_fin2 (a b c : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun x ↦ a * x 0 + b * x 1 + c) := by
  refine ⟨hS, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlin : a * (p * x 0 + q * y 0) + b * (p * x 1 + q * y 1) + c =
      p * (a * x 0 + b * x 1 + c) + q * (a * y 0 + b * y 1 + c) := by
    linear_combination -c * hpq
  exact hlin.le

private lemma triangleNoConvexEnv_barycentric (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2))
    {w₁ w₂ w₃ : ℝ} (hsum : w₁ + w₂ + w₃ = 1) :
    triangleNoConvexEnv v₁ v₂ v₃ (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) =
      w₁ * triangleNoConvexEnv v₁ v₂ v₃ v₁ + w₂ * triangleNoConvexEnv v₁ v₂ v₃ v₂ +
        w₃ * triangleNoConvexEnv v₁ v₂ v₃ v₃ := by
  simp only [triangleNoConvexEnv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination -triangleAffineC v₁ v₂ v₃ * hsum

/-- **Convex envelope of `bilinearProd` on a triangle with zero convex edges**: when $v_1, v_2, v_3$
are non-collinear and all three edges have nonpositive coordinate-difference products
$(v_{i,0} - v_{j,0})(v_{i,1} - v_{j,1}) \le 0$, the affine interpolant `triangleNoConvexEnv` is the
convex envelope of `bilinearProd` on `convexHull ℝ {v₁, v₂, v₃}`. -/
theorem isConvexEnvelopeOn_triangleNoConvexEnv {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hdet : triangleDet v₁ v₂ v₃ ≠ 0)
    (he₁₂ : (v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1) ≤ 0)
    (he₂₃ : (v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1) ≤ 0)
    (he₁₃ : (v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1) ≤ 0) :
    Convex.IsConvexEnvelopeOn (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))))
      bilinearProd (triangleNoConvexEnv v₁ v₂ v₃) := by
  set T := convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))
  have hv₁_mem : v₁ ∈ T := subset_convexHull ℝ _ (by simp)
  have hv₂_mem : v₂ ∈ T := subset_convexHull ℝ _ (by simp)
  have hv₃_mem : v₃ ∈ T := subset_convexHull ℝ _ (by simp)
  refine ⟨⟨convexOn_affine_fin2 _ _ _ T (convex_convexHull ℝ _), fun x hx ↦ ?_⟩,
    fun h hh x hx ↦ ?_⟩
  · rcases mem_convexHull_triple_iff.mp hx with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    rw [triangleNoConvexEnv_barycentric v₁ v₂ v₃ hsum,
      triangleNoConvexEnv_vertex_one hdet,
      triangleNoConvexEnv_vertex_two hdet,
      triangleNoConvexEnv_vertex_three hdet]
    have hw₃_eq : w₃ = 1 - w₁ - w₂ := by linarith
    have hident : bilinearProd (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) -
        (w₁ * bilinearProd v₁ + w₂ * bilinearProd v₂ + w₃ * bilinearProd v₃) =
        -(w₁ * w₂ * ((v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1)) +
          w₂ * w₃ * ((v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1)) +
          w₁ * w₃ * ((v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1))) := by
      simp only [bilinearProd_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hw₃_eq]
      ring
    have ht₁₂ : w₁ * w₂ * ((v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw₁ hw₂) he₁₂
    have ht₂₃ : w₂ * w₃ * ((v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw₂ hw₃) he₂₃
    have ht₁₃ : w₁ * w₃ * ((v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw₁ hw₃) he₁₃
    linarith
  · rcases mem_convexHull_triple_iff.mp hx with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v₁, v₂, v₃]
    let w : Fin 3 → ℝ := ![w₁, w₂, w₃]
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _; fin_cases i <;> assumption
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      rw [Fin.sum_univ_three]; exact hsum
    have hp_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), p i ∈ T := by
      intro i _; fin_cases i <;> assumption
    have hcomb : ∑ i : Fin 3, w i • p i = w₁ • v₁ + w₂ • v₂ + w₃ • v₃ := by
      rw [Fin.sum_univ_three]; rfl
    have hjensen := hh.le_sum_of_convexComb hw_nonneg hw_sum hp_mem
    rw [hcomb, Fin.sum_univ_three] at hjensen
    dsimp only [w, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons] at hjensen
    rw [triangleNoConvexEnv_barycentric v₁ v₂ v₃ hsum,
      triangleNoConvexEnv_vertex_one hdet,
      triangleNoConvexEnv_vertex_two hdet,
      triangleNoConvexEnv_vertex_three hdet]
    exact hjensen

/-- Explicit evaluation of `triangleNoConvexEnv` on the zero-convex-edge example with vertices
$v_1 = (1, -1)$, $v_2 = (-1, -1)$, $v_3 = (-1, 1)$, yielding $-x_0 - x_1 - 1$. -/
theorem triangleNoConvexEnv_exampleNoConvex (x : EuclideanSpace ℝ (Fin 2)) :
    triangleNoConvexEnv (WithLp.toLp 2 ![1, -1]) (WithLp.toLp 2 ![-1, -1])
      (WithLp.toLp 2 ![-1, 1]) x = -x 0 - x 1 - 1 := by
  rw [triangleNoConvexEnv_apply, triangleAffineA_apply, triangleAffineB_apply,
    triangleAffineC_apply, triangleDet_apply]
  change ((1 * (-1) * (-1) - 1 * (-1) * 1 - (-1) * (-1) * (-1) + (-1) * (-1) * 1 +
      (-1) * (-1) * 1 - (-1) * (-1) * 1) /
      (1 * (-1) - (-1) * (-1) - 1 * 1 + (-1) * (-1) + (-1) * 1 - (-1) * (-1))) * x 0 +
    ((1 * (-1) * (-1) - 1 * (-1) * (-1) + 1 * (-1) * (-1) - 1 * (-1) * 1 -
      (-1) * (-1) * (-1) + (-1) * (-1) * 1) /
      (1 * (-1) - (-1) * (-1) - 1 * 1 + (-1) * (-1) + (-1) * 1 - (-1) * (-1))) * x 1 +
    ((1 * (-1) * (-1) * 1 - 1 * (-1) * (-1) * (-1) - 1 * (-1) * (-1) * 1 +
      (-1) * (-1) * (-1) * (-1) + 1 * (-1) * (-1) * 1 - (-1) * (-1) * (-1) * 1) /
      (1 * (-1) - (-1) * (-1) - 1 * 1 + (-1) * (-1) + (-1) * 1 - (-1) * (-1))) =
    -x 0 - x 1 - 1
  ring

/-- On $\mathrm{conv}\{(1, -1), (-1, -1), (-1, 1)\}$, the convex envelope of `bilinearProd` is the
affine function $x \mapsto -x_0 - x_1 - 1$. -/
theorem isConvexEnvelopeOn_exampleNoConvex :
    Convex.IsConvexEnvelopeOn
      (convexHull ℝ ({WithLp.toLp 2 ![1, -1], WithLp.toLp 2 ![-1, -1],
        WithLp.toLp 2 ![-1, 1]} : Set (EuclideanSpace ℝ (Fin 2))))
      bilinearProd (fun x ↦ -x 0 - x 1 - 1) := by
  have hdet : triangleDet (WithLp.toLp 2 ![1, -1]) (WithLp.toLp 2 ![-1, -1])
      (WithLp.toLp 2 ![-1, 1]) ≠ 0 := by
    rw [triangleDet_apply]
    change (1 : ℝ) * (-1) - (-1) * (-1) - 1 * 1 + (-1) * (-1) + (-1) * 1 - (-1) * (-1) ≠ 0
    norm_num
  have h1 := isConvexEnvelopeOn_triangleNoConvexEnv hdet
    (by change ((-1 : ℝ) - 1) * (-1 - (-1)) ≤ 0; norm_num)
    (by change ((-1 : ℝ) - (-1)) * (1 - (-1)) ≤ 0; norm_num)
    (by change ((-1 : ℝ) - 1) * (1 - (-1)) ≤ 0; norm_num)
  exact h1.congr (Set.eqOn_refl _ _) (fun x _ ↦ triangleNoConvexEnv_exampleNoConvex x)

/-! ### 4. Triangles with One Convex Edge -/

/-- Un-regularized rational expression
$(-m y_1 x_0^2 + q x_0 x_1 + x_1 x_1^2 + (-q y_1 + m x_1 y_1) x_0 +
  (-q x_1 - x_1 y_1) x_1 + q x_1 y_1) / (-m x_0 + x_1 - y_1 + m x_1)$
for the convex envelope of `bilinearProd` on a triangle with one convex edge $y = m x + q$ opposite
vertex $(x_1, y_1)$. -/
noncomputable def bilinearRationalRaw (m q x₁ y₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (-m * y₁ * x 0 ^ 2 + q * x 0 * x 1 + x₁ * x 1 ^ 2 + (-q * y₁ + m * x₁ * y₁) * x 0 +
    (-q * x₁ - x₁ * y₁) * x 1 + q * x₁ * y₁) / (-m * x 0 + x 1 - y₁ + m * x₁)

/-- Definitional expansion of `Papers.arxiv_2609_19343.bilinearRationalRaw`. -/
theorem bilinearRationalRaw_def (m q x₁ y₁ : ℝ) :
    bilinearRationalRaw m q x₁ y₁ =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (-m * y₁ * x 0 ^ 2 + q * x 0 * x 1 + x₁ * x 1 ^ 2 + (-q * y₁ + m * x₁ * y₁) * x 0 +
          (-q * x₁ - x₁ * y₁) * x 1 + q * x₁ * y₁) / (-m * x 0 + x 1 - y₁ + m * x₁) := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.bilinearRationalRaw` at `x`. -/
@[simp, grind =]
theorem bilinearRationalRaw_apply (m q x₁ y₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bilinearRationalRaw m q x₁ y₁ x =
      (-m * y₁ * x 0 ^ 2 + q * x 0 * x 1 + x₁ * x 1 ^ 2 + (-q * y₁ + m * x₁ * y₁) * x 0 +
        (-q * x₁ - x₁ * y₁) * x 1 + q * x₁ * y₁) / (-m * x 0 + x 1 - y₁ + m * x₁) := (rfl)

/-- Convex-envelope candidate on a triangle with one convex edge $y = m x + q$ opposite vertex
$v_1$, continuously extended to $v_{1,0} v_{1,1}$ along the singular line
$-m x_0 + x_1 - v_{1,1} + m v_{1,0} = 0$. -/
noncomputable def triangleOneConvexEnv (m q : ℝ) (v₁ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if -m * x 0 + x 1 - v₁ 1 + m * v₁ 0 = 0 then v₁ 0 * v₁ 1
  else bilinearRationalRaw m q (v₁ 0) (v₁ 1) x

/-- Definitional expansion of `Papers.arxiv_2609_19343.triangleOneConvexEnv`. -/
theorem triangleOneConvexEnv_def (m q : ℝ) (v₁ : EuclideanSpace ℝ (Fin 2)) :
    triangleOneConvexEnv m q v₁ =
      fun x ↦ if -m * x 0 + x 1 - v₁ 1 + m * v₁ 0 = 0 then v₁ 0 * v₁ 1
        else bilinearRationalRaw m q (v₁ 0) (v₁ 1) x := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.triangleOneConvexEnv` at `x`. -/
@[simp, grind =]
theorem triangleOneConvexEnv_apply (m q : ℝ) (v₁ x : EuclideanSpace ℝ (Fin 2)) :
    triangleOneConvexEnv m q v₁ x =
      if -m * x 0 + x 1 - v₁ 1 + m * v₁ 0 = 0 then v₁ 0 * v₁ 1
      else bilinearRationalRaw m q (v₁ 0) (v₁ 1) x := (rfl)

/-- Affine term $\xi_0(x)$ in the quadratic-over-linear decomposition
$r(x) = \xi_1(x)^2 / \xi_2(x) + \xi_0(x)$ of `bilinearRationalRaw`. -/
noncomputable def bilinearXi0 (m q x₁ y₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((q ^ 2 + 4 * m * x₁ * y₁) / (4 * (q - y₁ + m * x₁))) * x 0 +
    ((-q ^ 2 - 4 * m * x₁ * y₁) / (4 * m * (q - y₁ + m * x₁))) * x 1 +
    (q ^ 2 * y₁ - m * q ^ 2 * x₁ + 4 * m * q * x₁ * y₁) / (4 * m * (q - y₁ + m * x₁))

/-- Definitional expansion of `Papers.arxiv_2609_19343.bilinearXi0`. -/
theorem bilinearXi0_def (m q x₁ y₁ : ℝ) :
    bilinearXi0 m q x₁ y₁ =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((q ^ 2 + 4 * m * x₁ * y₁) / (4 * (q - y₁ + m * x₁))) * x 0 +
          ((-q ^ 2 - 4 * m * x₁ * y₁) / (4 * m * (q - y₁ + m * x₁))) * x 1 +
          (q ^ 2 * y₁ - m * q ^ 2 * x₁ + 4 * m * q * x₁ * y₁) /
            (4 * m * (q - y₁ + m * x₁)) := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.bilinearXi0` at `x`. -/
@[simp, grind =]
theorem bilinearXi0_apply (m q x₁ y₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bilinearXi0 m q x₁ y₁ x =
      ((q ^ 2 + 4 * m * x₁ * y₁) / (4 * (q - y₁ + m * x₁))) * x 0 +
         ((-q ^ 2 - 4 * m * x₁ * y₁) / (4 * m * (q - y₁ + m * x₁))) * x 1 +
        (q ^ 2 * y₁ - m * q ^ 2 * x₁ + 4 * m * q * x₁ * y₁) /
          (4 * m * (q - y₁ + m * x₁)) := (rfl)

/-- Numerator affine form $\xi_1(x)$ in the quadratic-over-linear decomposition
$r(x) = \xi_1(x)^2 / \xi_2(x) + \xi_0(x)$ of `bilinearRationalRaw`. -/
noncomputable def bilinearXi1 (m q x₁ y₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((q - 2 * y₁) / (4 * (q - y₁ + m * x₁))) * x 0 +
    ((q + 2 * m * x₁) / (4 * m * (q - y₁ + m * x₁))) * x 1 +
    (q * (-y₁ - m * x₁)) / (4 * m * (q - y₁ + m * x₁))

/-- Definitional expansion of `Papers.arxiv_2609_19343.bilinearXi1`. -/
theorem bilinearXi1_def (m q x₁ y₁ : ℝ) :
    bilinearXi1 m q x₁ y₁ =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((q - 2 * y₁) / (4 * (q - y₁ + m * x₁))) * x 0 +
          ((q + 2 * m * x₁) / (4 * m * (q - y₁ + m * x₁))) * x 1 +
          (q * (-y₁ - m * x₁)) / (4 * m * (q - y₁ + m * x₁)) := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.bilinearXi1` at `x`. -/
@[simp, grind =]
theorem bilinearXi1_apply (m q x₁ y₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bilinearXi1 m q x₁ y₁ x =
      ((q - 2 * y₁) / (4 * (q - y₁ + m * x₁))) * x 0 +
        ((q + 2 * m * x₁) / (4 * m * (q - y₁ + m * x₁))) * x 1 +
        (q * (-y₁ - m * x₁)) / (4 * m * (q - y₁ + m * x₁)) := (rfl)

/-- Denominator affine form $\xi_2(x)$ in the quadratic-over-linear decomposition
$r(x) = \xi_1(x)^2 / \xi_2(x) + \xi_0(x)$ of `bilinearRationalRaw`. -/
noncomputable def bilinearXi2 (m q x₁ y₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (-1 / (4 * (q - y₁ + m * x₁))) * x 0 +
    (1 / (4 * m * (q - y₁ + m * x₁))) * x 1 +
    (-y₁ + m * x₁) / (4 * m * (q - y₁ + m * x₁))

/-- Definitional expansion of `Papers.arxiv_2609_19343.bilinearXi2`. -/
theorem bilinearXi2_def (m q x₁ y₁ : ℝ) :
    bilinearXi2 m q x₁ y₁ =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (-1 / (4 * (q - y₁ + m * x₁))) * x 0 +
          (1 / (4 * m * (q - y₁ + m * x₁))) * x 1 +
          (-y₁ + m * x₁) / (4 * m * (q - y₁ + m * x₁)) := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.bilinearXi2` at `x`. -/
@[simp, grind =]
theorem bilinearXi2_apply (m q x₁ y₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bilinearXi2 m q x₁ y₁ x =
      (-1 / (4 * (q - y₁ + m * x₁))) * x 0 +
        (1 / (4 * m * (q - y₁ + m * x₁))) * x 1 +
        (-y₁ + m * x₁) / (4 * m * (q - y₁ + m * x₁)) := (rfl)

/-- Algebraic identity $\xi_1(x)^2 / \xi_2(x) + \xi_0(x) = r(x)$ off the singular locus. -/
theorem bilinearXi_sq_div_add_eq_bilinearRationalRaw {m q x₁ y₁ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hm : m ≠ 0) (hd : q - y₁ + m * x₁ ≠ 0)
    (hden : -m * x 0 + x 1 - y₁ + m * x₁ ≠ 0) :
    bilinearXi1 m q x₁ y₁ x ^ 2 / bilinearXi2 m q x₁ y₁ x + bilinearXi0 m q x₁ y₁ x =
      bilinearRationalRaw m q x₁ y₁ x := by
  have hxi1 : bilinearXi1 m q x₁ y₁ x =
      (m * (q - 2 * y₁) * x 0 + (q + 2 * m * x₁) * x 1 + q * (-y₁ - m * x₁)) /
        (4 * m * (q - y₁ + m * x₁)) := by
    rw [bilinearXi1_apply]; field_simp [hm, hd]
  have hxi0 : bilinearXi0 m q x₁ y₁ x =
      (m * (q ^ 2 + 4 * m * x₁ * y₁) * x 0 + (-q ^ 2 - 4 * m * x₁ * y₁) * x 1 +
        (q ^ 2 * y₁ - m * q ^ 2 * x₁ + 4 * m * q * x₁ * y₁)) /
        (4 * m * (q - y₁ + m * x₁)) := by
    rw [bilinearXi0_apply]; field_simp [hm, hd]
  have hxi2 : bilinearXi2 m q x₁ y₁ x =
      (-m * x 0 + x 1 - y₁ + m * x₁) / (4 * m * (q - y₁ + m * x₁)) := by
    rw [bilinearXi2_apply]; field_simp [hm, hd]; ring
  have h4 : 4 * m * (q - y₁ + m * x₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hm) hd
  set A := 4 * m * (q - y₁ + m * x₁)
  set B := -m * x 0 + x 1 - y₁ + m * x₁
  set N₁ := m * (q - 2 * y₁) * x 0 + (q + 2 * m * x₁) * x 1 + q * (-y₁ - m * x₁)
  set N₀ := m * (q ^ 2 + 4 * m * x₁ * y₁) * x 0 + (-q ^ 2 - 4 * m * x₁ * y₁) * x 1 +
    (q ^ 2 * y₁ - m * q ^ 2 * x₁ + 4 * m * q * x₁ * y₁)
  set NR := -m * y₁ * x 0 ^ 2 + q * x 0 * x 1 + x₁ * x 1 ^ 2 + (-q * y₁ + m * x₁ * y₁) * x 0 +
    (-q * x₁ - x₁ * y₁) * x 1 + q * x₁ * y₁
  have hpoly : N₁ ^ 2 + N₀ * B = NR * A := by
    dsimp only [N₁, N₀, B, NR, A]; ring
  calc
    bilinearXi1 m q x₁ y₁ x ^ 2 / bilinearXi2 m q x₁ y₁ x + bilinearXi0 m q x₁ y₁ x
        = (N₁ / A) ^ 2 / (B / A) + N₀ / A := by rw [hxi1, hxi2, hxi0]
    _ = (N₁ ^ 2 + N₀ * B) / (A * B) := by field_simp [h4, hden]
    _ = (NR * A) / (A * B) := by rw [hpoly]
    _ = NR / B := by field_simp [h4, hden]
    _ = bilinearRationalRaw m q x₁ y₁ x := by rw [bilinearRationalRaw_apply]

private lemma quad_over_pos_convex_combo {u₁ u₂ t₁ t₂ a b : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * u₁ + b * u₂) ^ 2 / (a * t₁ + b * t₂) ≤
      a * (u₁ ^ 2 / t₁) + b * (u₂ ^ 2 / t₂) := by
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha ht₁.le) (mul_nonneg hb ht₂.le)) with h0 | hpos
  · have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    simp [ha0, hb0]
  · rw [div_le_iff₀ hpos]
    have hdiff : (a * (u₁ ^ 2 / t₁) + b * (u₂ ^ 2 / t₂)) * (a * t₁ + b * t₂) -
        (a * u₁ + b * u₂) ^ 2 =
        a * b * (u₁ * t₂ - u₂ * t₁) ^ 2 / (t₁ * t₂) := by
      field_simp [ht₁.ne', ht₂.ne']
      ring
    have hnonneg : 0 ≤ a * b * (u₁ * t₂ - u₂ * t₁) ^ 2 / (t₁ * t₂) :=
      div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (mul_pos ht₁ ht₂).le
    linarith

/-- Radial linearity of `triangleOneConvexEnv` along rays from the opposite vertex $v_1$ to any
point $z$ on the line $z_1 = m z_0 + q$ when $q - v_{1,1} + m v_{1,0} \ne 0$. -/
theorem triangleOneConvexEnv_ray_interp {m q : ℝ} {v₁ z : EuclideanSpace ℝ (Fin 2)}
    (hd : q - v₁ 1 + m * v₁ 0 ≠ 0) (hz : z 1 = m * z 0 + q) {s : ℝ} :
    triangleOneConvexEnv m q v₁ ((1 - s) • v₁ + s • z) =
      (1 - s) * bilinearProd v₁ + s * bilinearProd z := by
  have hden_eq : -m * (((1 - s) • v₁ + s • z) 0) + (((1 - s) • v₁ + s • z) 1) -
      v₁ 1 + m * v₁ 0 = s * (q - v₁ 1 + m * v₁ 0) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hz]
    ring
  rw [triangleOneConvexEnv_apply, hden_eq]
  split_ifs with h0
  · rcases mul_eq_zero.mp h0 with hs | hd0
    · simp [hs, bilinearProd_apply]
    · exact absurd hd0 hd
  · have hs : s ≠ 0 := fun hs0 ↦ h0 (by simp [hs0])
    rw [bilinearRationalRaw_apply, hden_eq, bilinearProd_apply, bilinearProd_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hz]
    field_simp [hs, hd]
    ring

/-- Vertex agreement of `triangleOneConvexEnv` at $v_1$, $v_2$, and $v_3$ when $v_2, v_3$ lie on
$y = m x + q$ and $q - v_{1,1} + m v_{1,0} \ne 0$. -/
theorem triangleOneConvexEnv_vertices {m q : ℝ} {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hd : q - v₁ 1 + m * v₁ 0 ≠ 0) (hv₂ : v₂ 1 = m * v₂ 0 + q) (hv₃ : v₃ 1 = m * v₃ 0 + q) :
    triangleOneConvexEnv m q v₁ v₁ = bilinearProd v₁ ∧
      triangleOneConvexEnv m q v₁ v₂ = bilinearProd v₂ ∧
      triangleOneConvexEnv m q v₁ v₃ = bilinearProd v₃ := by
  refine ⟨?_, ?_, ?_⟩
  · have h := triangleOneConvexEnv_ray_interp (z := v₂) hd hv₂ (s := 0)
    simpa only [sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul] using h
  · have h := triangleOneConvexEnv_ray_interp (z := v₂) hd hv₂ (s := 1)
    simpa only [sub_self, zero_smul, one_smul, zero_add, zero_mul, one_mul] using h
  · have h := triangleOneConvexEnv_ray_interp (z := v₃) hd hv₃ (s := 1)
    simpa only [sub_self, zero_smul, one_smul, zero_add, zero_mul, one_mul] using h

/-- Continuity of `triangleOneConvexEnv` at the singular vertex $v_1$ along the triangle
`convexHull ℝ {v₁, v₂, v₃}`: $\lim_{x \to v_1, x \in T} r(x) = v_{1,0} v_{1,1}$. -/
theorem tendsto_triangleOneConvexEnv_vertex {m q : ℝ} {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hd : q - v₁ 1 + m * v₁ 0 ≠ 0) (hv₂ : v₂ 1 = m * v₂ 0 + q) (hv₃ : v₃ 1 = m * v₃ 0 + q) :
    Filter.Tendsto (triangleOneConvexEnv m q v₁)
      (nhdsWithin v₁ (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))))
      (nhds (v₁ 0 * v₁ 1)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let M : ℝ := |bilinearProd v₂| + |bilinearProd v₃| +
    |(v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1)| + |bilinearProd v₁| + 1
  have hM_pos : 0 < M := by positivity
  let c : ℝ := |q - v₁ 1 + m * v₁ 0| / (|m| + 1)
  have hc_pos : 0 < c := div_pos (abs_pos.mpr hd) (by positivity)
  refine ⟨ε * c / M, div_pos (mul_pos hε hc_pos) hM_pos, fun x hx hdist ↦ ?_⟩
  rcases mem_convexHull_triple_ray hx with rfl | ⟨s, a, b, hs_pos, -, ha, hb, hab, rfl⟩
  · rw [(triangleOneConvexEnv_vertices hd hv₂ hv₃).1, bilinearProd_apply, dist_self]
    exact hε
  · let z : EuclideanSpace ℝ (Fin 2) := a • v₂ + b • v₃
    have hz_line : z 1 = m * z 0 + q := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hv₂, hv₃]
      linear_combination q * hab
    change dist (triangleOneConvexEnv m q v₁ ((1 - s) • v₁ + s • z)) (v₁ 0 * v₁ 1) < ε
    rw [triangleOneConvexEnv_ray_interp hd hz_line, Real.dist_eq]
    have hdiff_val : |(1 - s) * bilinearProd v₁ + s * bilinearProd z - v₁ 0 * v₁ 1| =
        s * |bilinearProd z - bilinearProd v₁| := by
      rw [← bilinearProd_apply,
        show (1 - s) * bilinearProd v₁ + s * bilinearProd z - bilinearProd v₁ =
          s * (bilinearProd z - bilinearProd v₁) by ring,
        abs_mul, abs_of_pos hs_pos]
    rw [hdiff_val]
    have ha_le1 : a ≤ 1 := by linarith
    have hb_le1 : b ≤ 1 := by linarith
    have hab_le1 : a * b ≤ 1 := by nlinarith
    have hfz_bound : |bilinearProd z - bilinearProd v₁| < M := by
      have hcomb := bilinearProd_combo v₂ v₃ hab
      have h1 : |bilinearProd z - bilinearProd v₁| ≤
          |bilinearProd z| + |bilinearProd v₁| := abs_sub _ _
      have h2 : |bilinearProd z| ≤
          |a * bilinearProd v₂ + b * bilinearProd v₃| +
            |a * b * ((v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1))| := by
        dsimp only [z]; rw [hcomb]; exact abs_sub _ _
      have h3 : |a * bilinearProd v₂ + b * bilinearProd v₃| ≤
          |bilinearProd v₂| + |bilinearProd v₃| := by
        calc
          |a * bilinearProd v₂ + b * bilinearProd v₃|
              ≤ |a * bilinearProd v₂| + |b * bilinearProd v₃| := abs_add_le _ _
          _ = a * |bilinearProd v₂| + b * |bilinearProd v₃| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ 1 * |bilinearProd v₂| + 1 * |bilinearProd v₃| :=
              add_le_add (mul_le_mul_of_nonneg_right ha_le1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hb_le1 (abs_nonneg _))
          _ = |bilinearProd v₂| + |bilinearProd v₃| := by ring
      have h4 : |a * b * ((v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1))| ≤
          |(v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1)| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg ha hb)]
        calc
          a * b * |(v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1)|
              ≤ 1 * |(v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1)| :=
                mul_le_mul_of_nonneg_right hab_le1 (abs_nonneg _)
          _ = |(v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1)| := one_mul _
      dsimp only [M]; linarith
    have hcoord0 : |((1 - s) • v₁ + s • z) 0 - v₁ 0| ≤ dist ((1 - s) • v₁ + s • z) v₁ := by
      have hsq : |((1 - s) • v₁ + s • z) 0 - v₁ 0| ^ 2 ≤
          dist ((1 - s) • v₁ + s • z) v₁ ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
        have h0_sq : 0 ≤ |((1 - s) • v₁ + s • z) 1 - v₁ 1| ^ 2 := sq_nonneg _
        linarith
      exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp hsq
    have hcoord1 : |((1 - s) • v₁ + s • z) 1 - v₁ 1| ≤ dist ((1 - s) • v₁ + s • z) v₁ := by
      have hsq : |((1 - s) • v₁ + s • z) 1 - v₁ 1| ^ 2 ≤
          dist ((1 - s) • v₁ + s • z) v₁ ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
        have h0_sq : 0 ≤ |((1 - s) • v₁ + s • z) 0 - v₁ 0| ^ 2 := sq_nonneg _
        linarith
      exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp hsq
    change dist ((1 - s) • v₁ + s • z) v₁ < ε * c / M at hdist
    have hs_bound : s * c ≤ dist ((1 - s) • v₁ + s • z) v₁ := by
      have hlin : -m * (((1 - s) • v₁ + s • z) 0 - v₁ 0) +
          (((1 - s) • v₁ + s • z) 1 - v₁ 1) = s * (q - v₁ 1 + m * v₁ 0) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hz_line]; ring
      have habs : s * |q - v₁ 1 + m * v₁ 0| ≤
          (|m| + 1) * dist ((1 - s) • v₁ + s • z) v₁ := by
        calc
          s * |q - v₁ 1 + m * v₁ 0|
              = |s * (q - v₁ 1 + m * v₁ 0)| := by rw [abs_mul, abs_of_pos hs_pos]
          _ = |-m * (((1 - s) • v₁ + s • z) 0 - v₁ 0) +
                (((1 - s) • v₁ + s • z) 1 - v₁ 1)| := by rw [hlin]
          _ ≤ |-m * (((1 - s) • v₁ + s • z) 0 - v₁ 0)| +
                |((1 - s) • v₁ + s • z) 1 - v₁ 1| := abs_add_le _ _
          _ = |m| * |((1 - s) • v₁ + s • z) 0 - v₁ 0| +
                |((1 - s) • v₁ + s • z) 1 - v₁ 1| := by rw [abs_mul, abs_neg]
          _ ≤ |m| * dist ((1 - s) • v₁ + s • z) v₁ +
                1 * dist ((1 - s) • v₁ + s • z) v₁ :=
              add_le_add (mul_le_mul_of_nonneg_left hcoord0 (abs_nonneg m)) (by linarith)
          _ = (|m| + 1) * dist ((1 - s) • v₁ + s • z) v₁ := by ring
      dsimp only [c]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    have hs_lt : s < ε / M := by
      have h1 : s * c < ε * c / M := hs_bound.trans_lt hdist
      have h2 : s * c < (ε / M) * c := by ring_nf at h1 ⊢; exact h1
      exact lt_of_mul_lt_mul_right h2 hc_pos.le
    calc
      s * |bilinearProd z - bilinearProd v₁|
          ≤ s * M := mul_le_mul_of_nonneg_left hfz_bound.le hs_pos.le
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hs_lt hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'

private lemma triangleOneConvexEnv_combo_pos {m q : ℝ} {v₁ px py : EuclideanSpace ℝ (Fin 2)}
    {sx sy a b : ℝ} (hm : 0 < m) (hd : q - v₁ 1 + m * v₁ 0 ≠ 0)
    (hsx_pos : 0 < sx) (hsy_pos : 0 < sy)
    (hden_x : -m * px 0 + px 1 - v₁ 1 + m * v₁ 0 = sx * (q - v₁ 1 + m * v₁ 0))
    (hden_y : -m * py 0 + py 1 - v₁ 1 + m * v₁ 0 = sy * (q - v₁ 1 + m * v₁ 0))
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hab : a + b = 1) :
    triangleOneConvexEnv m q v₁ (a • px + b • py) ≤
      a * triangleOneConvexEnv m q v₁ px + b * triangleOneConvexEnv m q v₁ py := by
  have hden_xy : -m * (a • px + b • py) 0 + (a • px + b • py) 1 - v₁ 1 + m * v₁ 0 =
      (a * sx + b * sy) * (q - v₁ 1 + m * v₁ 0) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination a * hden_x + b * hden_y + (-v₁ 1 + m * v₁ 0) * (-hab)
  have hsxy_pos : 0 < a * sx + b * sy :=
    add_pos (mul_pos ha_pos hsx_pos) (mul_pos hb_pos hsy_pos)
  have hnx : -m * px 0 + px 1 - v₁ 1 + m * v₁ 0 ≠ 0 := by
    rw [hden_x]; exact mul_ne_zero hsx_pos.ne' hd
  have hny : -m * py 0 + py 1 - v₁ 1 + m * v₁ 0 ≠ 0 := by
    rw [hden_y]; exact mul_ne_zero hsy_pos.ne' hd
  have hnxy : -m * (a • px + b • py) 0 + (a • px + b • py) 1 - v₁ 1 + m * v₁ 0 ≠ 0 := by
    rw [hden_xy]; exact mul_ne_zero hsxy_pos.ne' hd
  have heq_xy : triangleOneConvexEnv m q v₁ (a • px + b • py) =
      bilinearRationalRaw m q (v₁ 0) (v₁ 1) (a • px + b • py) := by
    rw [triangleOneConvexEnv_apply]; split_ifs with h0
    · exact absurd h0 hnxy
    · rfl
  have heq_x : triangleOneConvexEnv m q v₁ px =
      bilinearRationalRaw m q (v₁ 0) (v₁ 1) px := by
    rw [triangleOneConvexEnv_apply]; split_ifs with h0
    · exact absurd h0 hnx
    · rfl
  have heq_y : triangleOneConvexEnv m q v₁ py =
      bilinearRationalRaw m q (v₁ 0) (v₁ 1) py := by
    rw [triangleOneConvexEnv_apply]; split_ifs with h0
    · exact absurd h0 hny
    · rfl
  rw [heq_xy, heq_x, heq_y,
    ← bilinearXi_sq_div_add_eq_bilinearRationalRaw hm.ne' hd hnxy,
    ← bilinearXi_sq_div_add_eq_bilinearRationalRaw hm.ne' hd hnx,
    ← bilinearXi_sq_div_add_eq_bilinearRationalRaw hm.ne' hd hny]
  have hxi2_x : 0 < bilinearXi2 m q (v₁ 0) (v₁ 1) px := by
    have hq : bilinearXi2 m q (v₁ 0) (v₁ 1) px = sx / (4 * m) := by
      have h1 : bilinearXi2 m q (v₁ 0) (v₁ 1) px =
          (-m * px 0 + px 1 - v₁ 1 + m * v₁ 0) / (4 * m * (q - v₁ 1 + m * v₁ 0)) := by
        rw [bilinearXi2_apply]; field_simp [hm.ne', hd]; ring
      rw [h1, hden_x]; field_simp [hm.ne', hd]
    rw [hq]; positivity
  have hxi2_y : 0 < bilinearXi2 m q (v₁ 0) (v₁ 1) py := by
    have hq : bilinearXi2 m q (v₁ 0) (v₁ 1) py = sy / (4 * m) := by
      have h1 : bilinearXi2 m q (v₁ 0) (v₁ 1) py =
          (-m * py 0 + py 1 - v₁ 1 + m * v₁ 0) / (4 * m * (q - v₁ 1 + m * v₁ 0)) := by
        rw [bilinearXi2_apply]; field_simp [hm.ne', hd]; ring
      rw [h1, hden_y]; field_simp [hm.ne', hd]
    rw [hq]; positivity
  have hxi0_aff : bilinearXi0 m q (v₁ 0) (v₁ 1) (a • px + b • py) =
      a * bilinearXi0 m q (v₁ 0) (v₁ 1) px + b * bilinearXi0 m q (v₁ 0) (v₁ 1) py := by
    simp only [bilinearXi0_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -((q ^ 2 * v₁ 1 - m * q ^ 2 * v₁ 0 + 4 * m * q * v₁ 0 * v₁ 1) /
      (4 * m * (q - v₁ 1 + m * v₁ 0))) * hab
  have hxi1_aff : bilinearXi1 m q (v₁ 0) (v₁ 1) (a • px + b • py) =
      a * bilinearXi1 m q (v₁ 0) (v₁ 1) px + b * bilinearXi1 m q (v₁ 0) (v₁ 1) py := by
    simp only [bilinearXi1_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -((q * (-v₁ 1 - m * v₁ 0)) /
      (4 * m * (q - v₁ 1 + m * v₁ 0))) * hab
  have hxi2_aff : bilinearXi2 m q (v₁ 0) (v₁ 1) (a • px + b • py) =
      a * bilinearXi2 m q (v₁ 0) (v₁ 1) px + b * bilinearXi2 m q (v₁ 0) (v₁ 1) py := by
    simp only [bilinearXi2_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -((-v₁ 1 + m * v₁ 0) /
      (4 * m * (q - v₁ 1 + m * v₁ 0))) * hab
  rw [hxi0_aff, hxi1_aff, hxi2_aff]
  have hquad := quad_over_pos_convex_combo
    (u₁ := bilinearXi1 m q (v₁ 0) (v₁ 1) px)
    (u₂ := bilinearXi1 m q (v₁ 0) (v₁ 1) py)
    hxi2_x hxi2_y ha_pos.le hb_pos.le
  linarith

private lemma convexOn_triangleOneConvexEnv {m q : ℝ} {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m) (hd : q - v₁ 1 + m * v₁ 0 ≠ 0)
    (hv₂ : v₂ 1 = m * v₂ 0 + q) (hv₃ : v₃ 1 = m * v₃ 0 + q) :
    ConvexOn ℝ (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))))
      (triangleOneConvexEnv m q v₁) := by
  refine ⟨convex_convexHull ℝ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  rcases mem_convexHull_triple_ray hx with heq_x | ⟨sx, ax, bx, hsx_pos, -, -, -, habx, heq_x⟩
  · rw [heq_x]
    rcases mem_convexHull_triple_ray hy with heq_y | ⟨sy, ay, by_, hsy_pos, -, -, -, haby, heq_y⟩
    · rw [heq_y, ← add_smul, hab, one_smul]
      have hlin : a * triangleOneConvexEnv m q v₁ v₁ + b * triangleOneConvexEnv m q v₁ v₁ =
          triangleOneConvexEnv m q v₁ v₁ := by
        linear_combination triangleOneConvexEnv m q v₁ v₁ * hab
      exact hlin.ge
    · let zy : EuclideanSpace ℝ (Fin 2) := ay • v₂ + by_ • v₃
      have hzy_line : zy 1 = m * zy 0 + q := by
        simp only [zy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hv₂, hv₃]; linear_combination q * haby
      have hcomb_eq : a • v₁ + b • ((1 - sy) • v₁ + sy • zy) =
          (1 - b * sy) • v₁ + (b * sy) • zy := by
        simp only [smul_add, smul_smul]; rw [← add_assoc, ← add_smul]
        have hc : a + b * (1 - sy) = 1 - b * sy := by linear_combination hab
        rw [hc]
      rw [heq_y, hcomb_eq, (triangleOneConvexEnv_vertices hd hv₂ hv₃).1,
        triangleOneConvexEnv_ray_interp hd hzy_line,
        triangleOneConvexEnv_ray_interp hd hzy_line]
      have hlin : (1 - b * sy) * bilinearProd v₁ + b * sy * bilinearProd zy =
          a * bilinearProd v₁ + b * ((1 - sy) * bilinearProd v₁ + sy * bilinearProd zy) := by
        linear_combination bilinearProd v₁ * (-hab)
      exact hlin.le
  · rw [heq_x]
    let zx : EuclideanSpace ℝ (Fin 2) := ax • v₂ + bx • v₃
    have hzx_line : zx 1 = m * zx 0 + q := by
      simp only [zx, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hv₂, hv₃]; linear_combination q * habx
    rcases mem_convexHull_triple_ray hy with heq_y | ⟨sy, ay, by_, hsy_pos, -, -, -, haby, heq_y⟩
    · have hcomb_eq : a • ((1 - sx) • v₁ + sx • zx) + b • v₁ =
          (1 - a * sx) • v₁ + (a * sx) • zx := by
        simp only [smul_add, smul_smul]
        have hc : a * (1 - sx) + b = 1 - a * sx := by linear_combination hab
        rw [add_right_comm, ← add_smul, hc]
      rw [heq_y, hcomb_eq, (triangleOneConvexEnv_vertices hd hv₂ hv₃).1,
        triangleOneConvexEnv_ray_interp hd hzx_line,
        triangleOneConvexEnv_ray_interp hd hzx_line]
      have hlin : (1 - a * sx) * bilinearProd v₁ + a * sx * bilinearProd zx =
          a * ((1 - sx) * bilinearProd v₁ + sx * bilinearProd zx) + b * bilinearProd v₁ := by
        linear_combination bilinearProd v₁ * (-hab)
      exact hlin.le
    · rw [heq_y]
      let zy : EuclideanSpace ℝ (Fin 2) := ay • v₂ + by_ • v₃
      have hzy_line : zy 1 = m * zy 0 + q := by
        simp only [zy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hv₂, hv₃]; linear_combination q * haby
      have hden_x : -m * ((1 - sx) • v₁ + sx • zx) 0 + ((1 - sx) • v₁ + sx • zx) 1 -
          v₁ 1 + m * v₁ 0 = sx * (q - v₁ 1 + m * v₁ 0) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hzx_line]; ring
      have hden_y : -m * ((1 - sy) • v₁ + sy • zy) 0 + ((1 - sy) • v₁ + sy • zy) 1 -
          v₁ 1 + m * v₁ 0 = sy * (q - v₁ 1 + m * v₁ 0) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hzy_line]; ring
      exact triangleOneConvexEnv_combo_pos hm hd hsx_pos hsy_pos hden_x hden_y ha_pos hb_pos hab

/-- **Convex envelope of `bilinearProd` on a triangle with one convex edge**: when $m > 0$,
$v_2$ and $v_3$ lie on the line $y = m x + q$, $v_1$ does not lie on $y = m x + q$
($q - v_{1,1} + m v_{1,0} \ne 0$), and the two edges incident to $v_1$ have nonpositive
coordinate-difference products, `triangleOneConvexEnv m q v₁` is the convex envelope of
`bilinearProd` on `convexHull ℝ {v₁, v₂, v₃}`. -/
theorem isConvexEnvelopeOn_triangleOneConvexEnv {m q : ℝ} {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m)
    (hv₂ : v₂ 1 = m * v₂ 0 + q) (hv₃ : v₃ 1 = m * v₃ 0 + q)
    (hd : q - v₁ 1 + m * v₁ 0 ≠ 0)
    (he₁₂ : (v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1) ≤ 0)
    (he₁₃ : (v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1) ≤ 0) :
    Convex.IsConvexEnvelopeOn (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))))
      bilinearProd (triangleOneConvexEnv m q v₁) := by
  set T := convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))
  have hv₁_mem : v₁ ∈ T := subset_convexHull ℝ _ (by simp)
  have hv₂_mem : v₂ ∈ T := subset_convexHull ℝ _ (by simp)
  have hv₃_mem : v₃ ∈ T := subset_convexHull ℝ _ (by simp)
  refine ⟨⟨convexOn_triangleOneConvexEnv hm hd hv₂ hv₃, fun x hx ↦ ?_⟩,
    fun h hh x hx ↦ ?_⟩
  · rcases mem_convexHull_triple_ray hx with heq_x | ⟨s, a, b, hs_pos, hs_le1, ha, hb, hab, heq_x⟩
    · rw [heq_x, (triangleOneConvexEnv_vertices hd hv₂ hv₃).1]
    · rw [heq_x]
      let z : EuclideanSpace ℝ (Fin 2) := a • v₂ + b • v₃
      have hz_line : z 1 = m * z 0 + q := by
        simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hv₂, hv₃]; linear_combination q * hab
      change triangleOneConvexEnv m q v₁ ((1 - s) • v₁ + s • z) ≤
        bilinearProd ((1 - s) • v₁ + s • z)
      rw [triangleOneConvexEnv_ray_interp hd hz_line]
      have hz_edge_nonpos : (z 0 - v₁ 0) * (z 1 - v₁ 1) ≤ 0 := by
        have hident : (z 0 - v₁ 0) * (z 1 - v₁ 1) =
            a * ((v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1)) +
              b * ((v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1)) -
              a * b * m * (v₃ 0 - v₂ 0) ^ 2 := by
          have hb_eq : b = 1 - a := by linarith
          simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hv₂, hv₃, hb_eq]; ring
        have ht1 : a * ((v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ha he₁₂
        have ht2 : b * ((v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hb he₁₃
        have ht3 : 0 ≤ a * b * m * (v₃ 0 - v₂ 0) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg ha hb) hm.le) (sq_nonneg _)
        linarith
      have hcomb := bilinearProd_combo v₁ z (a := 1 - s) (b := s) (by ring)
      have hprod_nonpos : (1 - s) * s * ((z 0 - v₁ 0) * (z 1 - v₁ 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hs_pos.le) hz_edge_nonpos
      linarith
  · rcases mem_convexHull_triple_ray hx with heq_x | ⟨s, a, b, hs_pos, hs_le1, ha, hb, hab, heq_x⟩
    · rw [heq_x, (triangleOneConvexEnv_vertices hd hv₂ hv₃).1]
      exact hh.2 v₁ hv₁_mem
    · rw [heq_x]
      let z : EuclideanSpace ℝ (Fin 2) := a • v₂ + b • v₃
      have hz_mem : z ∈ T := convex_convexHull ℝ _ hv₂_mem hv₃_mem ha hb hab
      have hz_line : z 1 = m * z 0 + q := by
        simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hv₂, hv₃]; linear_combination q * hab
      change h ((1 - s) • v₁ + s • z) ≤ triangleOneConvexEnv m q v₁ ((1 - s) • v₁ + s • z)
      rw [triangleOneConvexEnv_ray_interp hd hz_line]
      have hjensen := hh.1.2 hv₁_mem hz_mem (sub_nonneg.mpr hs_le1) hs_pos.le (by ring)
      dsimp only [smul_eq_mul] at hjensen
      calc
        h ((1 - s) • v₁ + s • z)
            ≤ (1 - s) * h v₁ + s * h z := hjensen
        _ ≤ (1 - s) * bilinearProd v₁ + s * bilinearProd z :=
            add_le_add (mul_le_mul_of_nonneg_left (hh.2 v₁ hv₁_mem) (sub_nonneg.mpr hs_le1))
              (mul_le_mul_of_nonneg_left (hh.2 z hz_mem) hs_pos.le)

/-- Explicit evaluation of `triangleOneConvexEnv` on the one-convex-edge example with vertices
$v_1 = (2, 0)$, $v_2 = (0, 0)$, $v_3 = (1, 1)$ and positive-slope edge $y = x$ ($m = 1, q = 0$). -/
theorem triangleOneConvexEnv_exampleOneConvex (x : EuclideanSpace ℝ (Fin 2)) :
    triangleOneConvexEnv 1 0 (WithLp.toLp 2 ![2, 0]) x =
      if x 1 - x 0 + 2 = 0 then 0 else 2 * x 1 ^ 2 / (x 1 - x 0 + 2) := by
  rw [triangleOneConvexEnv_apply, bilinearRationalRaw_apply]
  change (if -1 * x 0 + x 1 - 0 + 1 * 2 = 0 then (2 : ℝ) * 0
    else (-1 * 0 * x 0 ^ 2 + 0 * x 0 * x 1 + 2 * x 1 ^ 2 + (-0 * 0 + 1 * 2 * 0) * x 0 +
      (-0 * 2 - 2 * 0) * x 1 + 0 * 2 * 0) / (-1 * x 0 + x 1 - 0 + 1 * 2)) =
    if x 1 - x 0 + 2 = 0 then 0 else 2 * x 1 ^ 2 / (x 1 - x 0 + 2)
  have hden : -1 * x 0 + x 1 - 0 + 1 * 2 = x 1 - x 0 + 2 := by ring
  rw [hden]
  split_ifs with h0
  · ring
  · field_simp [h0]; ring

/-- On $\mathrm{conv}\{(2, 0), (0, 0), (1, 1)\}$, the convex envelope of `bilinearProd` is
$x \mapsto 2 x_1^2 / (x_1 - x_0 + 2)$ (extended by $0$ at $(2, 0)$). -/
theorem isConvexEnvelopeOn_exampleOneConvex :
    Convex.IsConvexEnvelopeOn
      (convexHull ℝ ({WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 0],
        WithLp.toLp 2 ![1, 1]} : Set (EuclideanSpace ℝ (Fin 2))))
      bilinearProd
      (fun x ↦ if x 1 - x 0 + 2 = 0 then 0 else 2 * x 1 ^ 2 / (x 1 - x 0 + 2)) := by
  have h1 := isConvexEnvelopeOn_triangleOneConvexEnv
    (m := 1) (q := 0)
    (v₁ := WithLp.toLp 2 ![2, 0]) (v₂ := WithLp.toLp 2 ![0, 0]) (v₃ := WithLp.toLp 2 ![1, 1])
    zero_lt_one
    (by change (0 : ℝ) = 1 * 0 + 0; ring)
    (by change (1 : ℝ) = 1 * 1 + 0; ring)
    (by change (0 : ℝ) - 0 + 1 * 2 ≠ 0; norm_num)
    (by change ((0 : ℝ) - 2) * (0 - 0) ≤ 0; norm_num)
    (by change ((1 : ℝ) - 2) * (1 - 0) ≤ 0; norm_num)
  exact h1.congr (Set.eqOn_refl _ _) (fun x _ ↦ triangleOneConvexEnv_exampleOneConvex x)

end Papers.arxiv_2609_19343

end
