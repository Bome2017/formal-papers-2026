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

public import Papers.arxiv_2609_19343.TriangleEnvelopes
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Convex.Join

/-!
# Convex Envelopes on Two-Convex-Edge Triangles and Legendre–Fenchel Conjugate Formulas

Closed-form formulas and convex-analytic verifications for the convex envelope of `bilinearProd`
on triangles with two strictly convex edges, together with Legendre–Fenchel conjugate formulas for
singleton vertices, positive-slope lines and segments, and the parabolic dominance polynomial:

- **Triangles with two convex edges**: the single-piece parabolic minorant candidate
  `triangleTwoConvexParabolic`, its factored representation
  (`triangleTwoConvexParabolic_eq_add_prod`) and global convexity
  (`convexOn_univ_triangleTwoConvexParabolic`), exactness when the opposite edge has slope
  $-\sqrt{m_h m_w}$ (`isConvexEnvelopeOn_triangleTwoConvexParabolic`), a concrete counterexample on
  $\mathrm{conv}\{(2,1), (0,0), (1,0)\}$ showing that the single parabolic piece is not a minorant
  there (`not_isConvexEnvelopeOn_exampleTwoConvexParabolic`), and the repaired two-piece envelope
  `exampleTwoConvexRepairedEnv` (`isConvexEnvelopeOn_exampleTwoConvexRepairedEnv`).
- **Legendre–Fenchel conjugate formulas**: singleton vertex conjugates
  (`fenchelConjugate_bilinearProd_singleton`), positive-slope line and segment conjugates via
  `bilinearEdgeConjParabolic` (`fenchelConjugate_bilinearProd_line`,
  `fenchelConjugate_bilinearProd_segment`), and the parabolic inequality characterizing dominance
  between vertex and edge conjugates (`oneConvexParabolaPoly`,
  `nonneg_oneConvexParabolaPoly_iff_forall_le`).

## Main declarations

- `Papers.arxiv_2609_19343.triangleTwoConvexParabolic`,
  `Papers.arxiv_2609_19343.triangleTwoConvexParabolic_eq_add_prod`,
  `Papers.arxiv_2609_19343.convexOn_univ_triangleTwoConvexParabolic`,
  `Papers.arxiv_2609_19343.isConvexEnvelopeOn_triangleTwoConvexParabolic`,
  `Papers.arxiv_2609_19343.triangleTwoConvexParabolic_exampleTwoConvex`,
  `Papers.arxiv_2609_19343.not_isConvexEnvelopeOn_exampleTwoConvexParabolic`,
  `Papers.arxiv_2609_19343.exampleTwoConvexRepairedEnv`,
  `Papers.arxiv_2609_19343.isConvexEnvelopeOn_exampleTwoConvexRepairedEnv`.
- `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_singleton`,
  `Papers.arxiv_2609_19343.bilinearEdgeConjParabolic`,
  `Papers.arxiv_2609_19343.bilinearEdgeConjParabolic_eq_expanded`,
  `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_line`,
  `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_segment`,
  `Papers.arxiv_2609_19343.oneConvexParabolaPoly`,
  `Papers.arxiv_2609_19343.oneConvexParabolaPoly_eq_four_mul_sub`,
  `Papers.arxiv_2609_19343.nonneg_oneConvexParabolaPoly_iff_le_vertex_conj`,
  `Papers.arxiv_2609_19343.nonneg_oneConvexParabolaPoly_iff_forall_le`.

## Source correspondence

Corresponds to `biconjugate.tex` (`arXiv:2609.19343v1`):
- `\label{eq_alpha}` (Appendix A.3 & A.4, lines 963–1047): `triangleTwoConvexParabolic`,
  `triangleTwoConvexParabolic_eq_add_prod`, `convexOn_univ_triangleTwoConvexParabolic`,
  `isConvexEnvelopeOn_triangleTwoConvexParabolic`,
  `triangleTwoConvexParabolic_exampleTwoConvex`,
  `not_isConvexEnvelopeOn_exampleTwoConvexParabolic`, `exampleTwoConvexRepairedEnv`,
  `isConvexEnvelopeOn_exampleTwoConvexRepairedEnv`.
- `\label{s:conjugate_formulae}`, & `\label{conjExpr}`
  (Appendix B, lines 1049–1087): `fenchelConjugate_bilinearProd_singleton`,
  `bilinearEdgeConjParabolic`, `bilinearEdgeConjParabolic_eq_expanded`,
  `fenchelConjugate_bilinearProd_line`, `fenchelConjugate_bilinearProd_segment`,
  `oneConvexParabolaPoly`, `oneConvexParabolaPoly_eq_four_mul_sub`,
  `nonneg_oneConvexParabolaPoly_iff_le_vertex_conj`,
  `nonneg_oneConvexParabolaPoly_iff_forall_le`.

## Formalization Notes

- In Appendix A.3 (`\label{eq_alpha}`, lines 1019–1044 of `arXiv:2609.19343v1`), the single
  parabolic expression arises from unconstrained $E_1\text{--}E_2$ conjugation and coincides with
  the convex envelope on the entire triangle when the third edge $v_2 v_3$ has slope
  $-\sqrt{m_h m_w}$ (`isConvexEnvelopeOn_triangleTwoConvexParabolic`). On the concrete triangle
  $\mathrm{conv}\{(2,1), (0,0), (1,0)\}$ of Appendix A.3.3 (lines 1039–1044), the edge between
  $(0,0)$ and $(1,0)$ is horizontal (slope $0 \ne -1/\sqrt{2}$), so the displayed single quadratic
  $(x^2 + 2\sqrt{2} x y + 2 y^2 - x + 2 y)/(3 + 2\sqrt{2})$ evaluates to
  $-1/(4(3 + 2\sqrt{2})) < 0$ at $(1/2, 0)$ whereas $x y \ge 0$ on the triangle
  (`not_isConvexEnvelopeOn_exampleTwoConvexParabolic`). On that triangle, the convex envelope is
  given by the two-piece function `exampleTwoConvexRepairedEnv` combining the rational
  one-convex-edge piece for $x + \sqrt{2} y \le 1$ with the parabolic piece for
  $x + \sqrt{2} y > 1$ (`isConvexEnvelopeOn_exampleTwoConvexRepairedEnv`).
-/

public section

namespace Papers.arxiv_2609_19343

open VariationalAnalysis

/-! ### Private 2D Euclidean Point and Convex Hull Helpers -/

private noncomputable def pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma pt2_zero (a b : ℝ) : pt2 a b 0 = a := rfl

private lemma pt2_one (a b : ℝ) : pt2 a b 1 = b := rfl

private lemma ext_fin2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma convexOn_affine_fin2 (a b c : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun x ↦ a * x 0 + b * x 1 + c) := by
  refine ⟨hS, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlin : a * (p * x 0 + q * y 0) + b * (p * x 1 + q * y 1) + c =
      p * (a * x 0 + b * x 1 + c) + q * (a * y 0 + b * y 1 + c) := by
    linear_combination -c * hpq
  exact hlin.le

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

/-! ### 1. Triangles with Two Convex Edges -/

/-- Parabolic convex-envelope piece obtained from unconstrained $E_1\text{--}E_2$ conjugation of
two positive-slope edges $y = m_h x + q_h$ and $y = m_w x + q_w$:
$(m_h m_w x_0^2 + 2\sqrt{m_h m_w} x_0 x_1 + x_1^2 + (m_h q_w + m_w q_h) x_0 -
  (q_h + q_w) x_1 + q_h q_w) / (m_h + m_w + 2\sqrt{m_h m_w})$. -/
noncomputable def triangleTwoConvexParabolic (m_h q_h m_w q_w : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (m_h * m_w * x 0 ^ 2 + 2 * Real.sqrt (m_h * m_w) * x 0 * x 1 + x 1 ^ 2 +
    (m_h * q_w + m_w * q_h) * x 0 - (q_h + q_w) * x 1 + q_h * q_w) /
    (m_h + m_w + 2 * Real.sqrt (m_h * m_w))

/-- Definitional expansion of `Papers.arxiv_2609_19343.triangleTwoConvexParabolic`. -/
theorem triangleTwoConvexParabolic_def (m_h q_h m_w q_w : ℝ) :
    triangleTwoConvexParabolic m_h q_h m_w q_w =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (m_h * m_w * x 0 ^ 2 + 2 * Real.sqrt (m_h * m_w) * x 0 * x 1 + x 1 ^ 2 +
          (m_h * q_w + m_w * q_h) * x 0 - (q_h + q_w) * x 1 + q_h * q_w) /
          (m_h + m_w + 2 * Real.sqrt (m_h * m_w)) := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.triangleTwoConvexParabolic` at `x`. -/
@[simp, grind =]
theorem triangleTwoConvexParabolic_apply (m_h q_h m_w q_w : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    triangleTwoConvexParabolic m_h q_h m_w q_w x =
      (m_h * m_w * x 0 ^ 2 + 2 * Real.sqrt (m_h * m_w) * x 0 * x 1 + x 1 ^ 2 +
        (m_h * q_w + m_w * q_h) * x 0 - (q_h + q_w) * x 1 + q_h * q_w) /
        (m_h + m_w + 2 * Real.sqrt (m_h * m_w)) := (rfl)

/-- For $m_h > 0$ and $m_w > 0$, `triangleTwoConvexParabolic` factors as
$x_0 x_1 + (x_1 - m_h x_0 - q_h)(x_1 - m_w x_0 - q_w) / (\sqrt{m_h} + \sqrt{m_w})^2$. -/
theorem triangleTwoConvexParabolic_eq_add_prod {m_h q_h m_w q_w : ℝ}
    (hm_h : 0 < m_h) (hm_w : 0 < m_w) (x : EuclideanSpace ℝ (Fin 2)) :
    triangleTwoConvexParabolic m_h q_h m_w q_w x =
      x 0 * x 1 + (x 1 - m_h * x 0 - q_h) * (x 1 - m_w * x 0 - q_w) /
        (Real.sqrt m_h + Real.sqrt m_w) ^ 2 := by
  set sh := Real.sqrt m_h
  set sw := Real.sqrt m_w
  have hsh : m_h = sh ^ 2 := (Real.sq_sqrt hm_h.le).symm
  have hsw : m_w = sw ^ 2 := (Real.sq_sqrt hm_w.le).symm
  have hsmul : Real.sqrt (m_h * m_w) = sh * sw := Real.sqrt_mul hm_h.le m_w
  have hden_pos : 0 < (sh + sw) ^ 2 := by
    have hs : 0 < sh + sw := add_pos (Real.sqrt_pos.mpr hm_h) (Real.sqrt_pos.mpr hm_w)
    positivity
  rw [triangleTwoConvexParabolic_apply, hsmul, hsh, hsw]
  have hden_eq : sh ^ 2 + sw ^ 2 + 2 * (sh * sw) = (sh + sw) ^ 2 := by ring
  rw [hden_eq]
  change _ / (sh + sw) ^ 2 =
    x 0 * x 1 + (x 1 - sh ^ 2 * x 0 - q_h) * (x 1 - sw ^ 2 * x 0 - q_w) / (sh + sw) ^ 2
  apply mul_right_cancel₀ hden_pos.ne'
  rw [div_mul_cancel₀ _ hden_pos.ne', add_mul (x 0 * x 1), div_mul_cancel₀ _ hden_pos.ne']
  ring

/-- For $m_h \ge 0$ and $m_w \ge 0$, `triangleTwoConvexParabolic` is convex on all of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_univ_triangleTwoConvexParabolic {m_h m_w : ℝ} (q_h q_w : ℝ)
    (hm_h : 0 ≤ m_h) (hm_w : 0 ≤ m_w) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (triangleTwoConvexParabolic m_h q_h m_w q_w) := by
  set D := m_h + m_w + 2 * Real.sqrt (m_h * m_w)
  by_cases hD0 : D = 0
  · have hzero : triangleTwoConvexParabolic m_h q_h m_w q_w = fun _ ↦ 0 := by
      ext x
      rw [triangleTwoConvexParabolic_apply]
      change _ / D = 0
      rw [hD0, div_zero]
    rw [hzero]
    exact convexOn_const 0 convex_univ
  · have hD_pos : 0 < D := by
      have hnn : 0 ≤ D := add_nonneg (add_nonneg hm_h hm_w)
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      exact lt_of_le_of_ne hnn (Ne.symm hD0)
    have hsq_prod : Real.sqrt (m_h * m_w) ^ 2 = m_h * m_w :=
      Real.sq_sqrt (mul_nonneg hm_h hm_w)
    have hform : ∀ x : EuclideanSpace ℝ (Fin 2),
        triangleTwoConvexParabolic m_h q_h m_w q_w x =
          ((Real.sqrt (m_h * m_w) * x 0 + x 1) ^ 2 +
            (m_h * q_w + m_w * q_h) * x 0 - (q_h + q_w) * x 1 + q_h * q_w) / D := fun x ↦ by
      rw [triangleTwoConvexParabolic_apply]
      congr 1
      linear_combination -(x 0 ^ 2) * hsq_prod
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [smul_eq_mul]
    rw [hform (a • x + b • y), hform x, hform y]
    have hdiff : a * (((Real.sqrt (m_h * m_w) * x 0 + x 1) ^ 2 +
          (m_h * q_w + m_w * q_h) * x 0 - (q_h + q_w) * x 1 + q_h * q_w) / D) +
        b * (((Real.sqrt (m_h * m_w) * y 0 + y 1) ^ 2 +
          (m_h * q_w + m_w * q_h) * y 0 - (q_h + q_w) * y 1 + q_h * q_w) / D) -
        (((Real.sqrt (m_h * m_w) * (a • x + b • y) 0 + (a • x + b • y) 1) ^ 2 +
          (m_h * q_w + m_w * q_h) * (a • x + b • y) 0 -
          (q_h + q_w) * (a • x + b • y) 1 + q_h * q_w) / D) =
        a * b * ((Real.sqrt (m_h * m_w) * x 0 + x 1) -
          (Real.sqrt (m_h * m_w) * y 0 + y 1)) ^ 2 / D := by
      have hb_eq : b = 1 - a := by linarith
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hD_pos.ne']
      rw [hb_eq]
      ring
    have hnn : 0 ≤ a * b * ((Real.sqrt (m_h * m_w) * x 0 + x 1) -
        (Real.sqrt (m_h * m_w) * y 0 + y 1)) ^ 2 / D :=
      div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) hD_pos.le
    linarith

private lemma triangleTwoConvexParabolic_chord_interp {m_h q_h m_w q_w : ℝ}
    (hm_h : 0 < m_h) (hm_w : 0 < m_w)
    {z₂ z₃ : EuclideanSpace ℝ (Fin 2)}
    (hz₂ : z₂ 1 = m_w * z₂ 0 + q_w) (hz₃ : z₃ 1 = m_h * z₃ 0 + q_h)
    (hslope : Real.sqrt (m_h * m_w) * (z₃ 0 - z₂ 0) + (z₃ 1 - z₂ 1) = 0)
    {a b : ℝ} (hab : a + b = 1) :
    triangleTwoConvexParabolic m_h q_h m_w q_w (a • z₂ + b • z₃) =
      a * bilinearProd z₂ + b * bilinearProd z₃ := by
  have hsh : Real.sqrt m_h ^ 2 = m_h := Real.sq_sqrt hm_h.le
  have hsw : Real.sqrt m_w ^ 2 = m_w := Real.sq_sqrt hm_w.le
  have hsmul : Real.sqrt (m_h * m_w) = Real.sqrt m_h * Real.sqrt m_w :=
    Real.sqrt_mul hm_h.le m_w
  have hden_pos : 0 < (Real.sqrt m_h + Real.sqrt m_w) ^ 2 := by
    have hs : 0 < Real.sqrt m_h + Real.sqrt m_w :=
      add_pos (Real.sqrt_pos.mpr hm_h) (Real.sqrt_pos.mpr hm_w)
    positivity
  rw [triangleTwoConvexParabolic_eq_add_prod hm_h hm_w]
  have hb_eq : b = 1 - a := by linarith
  have h1 : (a • z₂ + b • z₃) 1 - m_h * (a • z₂ + b • z₃) 0 - q_h =
      a * (z₂ 1 - m_h * z₂ 0 - q_h) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hz₃, hb_eq]
    ring
  have h2 : (a • z₂ + b • z₃) 1 - m_w * (a • z₂ + b • z₃) 0 - q_w =
      b * (z₃ 1 - m_w * z₃ 0 - q_w) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hz₂, hb_eq]
    ring
  rw [h1, h2]
  have hcombo := bilinearProd_combo z₂ z₃ hab
  rw [bilinearProd_apply] at hcombo
  set sh := Real.sqrt m_h
  set sw := Real.sqrt m_w
  have hsh' : m_h = sh ^ 2 := hsh.symm
  have hsw' : m_w = sw ^ 2 := hsw.symm
  have hprod_id : (z₂ 1 - m_h * z₂ 0 - q_h) * (z₃ 1 - m_w * z₃ 0 - q_w) =
      (sh + sw) ^ 2 * ((z₃ 0 - z₂ 0) * (z₃ 1 - z₂ 1)) := by
    have hz₂_sub : q_w = z₂ 1 - m_w * z₂ 0 := by linarith
    have hz₃_sub : q_h = z₃ 1 - m_h * z₃ 0 := by linarith
    rw [hz₂_sub, hz₃_sub]
    have hsl : z₃ 1 - z₂ 1 = -(sh * sw) * (z₃ 0 - z₂ 0) := by
      rw [hsmul] at hslope; linarith
    have hz₃1_eq : z₃ 1 = z₂ 1 - sh * sw * (z₃ 0 - z₂ 0) := by linarith
    rw [hz₃1_eq, hsh', hsw']
    ring
  have hstep : (a * (z₂ 1 - m_h * z₂ 0 - q_h)) * (b * (z₃ 1 - m_w * z₃ 0 - q_w)) /
      (Real.sqrt m_h + Real.sqrt m_w) ^ 2 =
      a * b * ((z₃ 0 - z₂ 0) * (z₃ 1 - z₂ 1)) := by
    have hmul : (a * (z₂ 1 - m_h * z₂ 0 - q_h)) * (b * (z₃ 1 - m_w * z₃ 0 - q_w)) =
        a * b * ((z₂ 1 - m_h * z₂ 0 - q_h) * (z₃ 1 - m_w * z₃ 0 - q_w)) := by ring
    rw [hmul, hprod_id]
    change a * b * ((sh + sw) ^ 2 * ((z₃ 0 - z₂ 0) * (z₃ 1 - z₂ 1))) / (sh + sw) ^ 2 =
      a * b * ((z₃ 0 - z₂ 0) * (z₃ 1 - z₂ 1))
    rw [← mul_assoc, mul_right_comm (a * b) ((sh + sw) ^ 2), mul_div_cancel_right₀ _ hden_pos.ne']
  rw [hstep]
  linarith

/-- **Single-piece exactness for two-convex-edge triangles when $v_2 v_3$ has slope
$-\sqrt{m_h m_w}$**: if $v_1$ is the intersection of the positive-slope lines
$y = m_h x + q_h$ (containing $v_3$) and $y = m_w x + q_w$ (containing $v_2$) and
$\sqrt{m_h m_w}(v_{3,0} - v_{2,0}) + (v_{3,1} - v_{2,1}) = 0$, then
`triangleTwoConvexParabolic m_h q_h m_w q_w` is the convex envelope of `bilinearProd` on
`convexHull ℝ {v₁, v₂, v₃}`. -/
theorem isConvexEnvelopeOn_triangleTwoConvexParabolic {m_h q_h m_w q_w : ℝ}
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hm_h : 0 < m_h) (hm_w : 0 < m_w)
    (hv₁_h : v₁ 1 = m_h * v₁ 0 + q_h) (hv₁_w : v₁ 1 = m_w * v₁ 0 + q_w)
    (hv₂_w : v₂ 1 = m_w * v₂ 0 + q_w) (hv₃_h : v₃ 1 = m_h * v₃ 0 + q_h)
    (hslope : Real.sqrt (m_h * m_w) * (v₃ 0 - v₂ 0) + (v₃ 1 - v₂ 1) = 0) :
    Convex.IsConvexEnvelopeOn (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))))
      bilinearProd (triangleTwoConvexParabolic m_h q_h m_w q_w) := by
  set T := convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))
  have hv₁_mem : v₁ ∈ T := subset_convexHull ℝ _ (by simp)
  have hv₂_mem : v₂ ∈ T := subset_convexHull ℝ _ (by simp)
  have hv₃_mem : v₃ ∈ T := subset_convexHull ℝ _ (by simp)
  have hconv : ConvexOn ℝ T (triangleTwoConvexParabolic m_h q_h m_w q_w) :=
    (convexOn_univ_triangleTwoConvexParabolic q_h q_w hm_h.le hm_w.le).subset
      (Set.subset_univ _) (convex_convexHull ℝ _)
  refine ⟨⟨hconv, fun x hx ↦ ?_⟩, fun h hh x hx ↦ ?_⟩
  · rcases mem_convexHull_triple_iff.mp hx with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    rw [triangleTwoConvexParabolic_eq_add_prod hm_h hm_w, bilinearProd_apply]
    have hden_pos : 0 < (Real.sqrt m_h + Real.sqrt m_w) ^ 2 := by
      have hs : 0 < Real.sqrt m_h + Real.sqrt m_w :=
        add_pos (Real.sqrt_pos.mpr hm_h) (Real.sqrt_pos.mpr hm_w)
      positivity
    have hl_h : (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) 1 - m_h * (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) 0 - q_h =
        w₂ * (m_w - m_h) * (v₂ 0 - v₁ 0) := by
      have hw₁_eq : w₁ = 1 - w₂ - w₃ := by linarith
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hv₂_w, hv₃_h, show q_w = v₁ 1 - m_w * v₁ 0 by linarith,
        show q_h = v₁ 1 - m_h * v₁ 0 by linarith, hw₁_eq]
      ring
    have hl_w' : (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) 1 - m_w * (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) 0 - q_w =
        w₃ * (m_h - m_w) * (v₃ 0 - v₁ 0) := by
      have hw₁_eq : w₁ = 1 - w₂ - w₃ := by linarith
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hv₂_w, hv₃_h, show q_w = v₁ 1 - m_w * v₁ 0 by linarith,
        show q_h = v₁ 1 - m_h * v₁ 0 by linarith, hw₁_eq]
      ring
    have hdx_rel : Real.sqrt m_h * (v₃ 0 - v₁ 0) = Real.sqrt m_w * (v₂ 0 - v₁ 0) := by
      have hsh : Real.sqrt m_h ^ 2 = m_h := Real.sq_sqrt hm_h.le
      have hsw : Real.sqrt m_w ^ 2 = m_w := Real.sq_sqrt hm_w.le
      have hsmul : Real.sqrt (m_h * m_w) = Real.sqrt m_h * Real.sqrt m_w :=
        Real.sqrt_mul hm_h.le m_w
      have hy_diff : v₃ 1 - v₂ 1 = m_h * (v₃ 0 - v₁ 0) - m_w * (v₂ 0 - v₁ 0) := by linarith
      have hx_diff : v₃ 0 - v₂ 0 = (v₃ 0 - v₁ 0) - (v₂ 0 - v₁ 0) := by ring
      have hprod0 : (Real.sqrt m_h + Real.sqrt m_w) *
          (Real.sqrt m_h * (v₃ 0 - v₁ 0) - Real.sqrt m_w * (v₂ 0 - v₁ 0)) = 0 := by
        calc
          (Real.sqrt m_h + Real.sqrt m_w) *
              (Real.sqrt m_h * (v₃ 0 - v₁ 0) - Real.sqrt m_w * (v₂ 0 - v₁ 0))
              = Real.sqrt m_h * Real.sqrt m_w * ((v₃ 0 - v₁ 0) - (v₂ 0 - v₁ 0)) +
                  (Real.sqrt m_h ^ 2 * (v₃ 0 - v₁ 0) -
                    Real.sqrt m_w ^ 2 * (v₂ 0 - v₁ 0)) := by ring
          _ = Real.sqrt (m_h * m_w) * (v₃ 0 - v₂ 0) + (v₃ 1 - v₂ 1) := by
                rw [hsmul, hx_diff, hsh, hsw, hy_diff]
          _ = 0 := hslope
      have hs_pos : 0 < Real.sqrt m_h + Real.sqrt m_w :=
        add_pos (Real.sqrt_pos.mpr hm_h) (Real.sqrt_pos.mpr hm_w)
      rcases mul_eq_zero.mp hprod0 with hs0 | h0
      · linarith
      · linarith
    have hsame_sign : 0 ≤ (v₂ 0 - v₁ 0) * (v₃ 0 - v₁ 0) := by
      have h1 : Real.sqrt m_h * ((v₂ 0 - v₁ 0) * (v₃ 0 - v₁ 0)) =
          Real.sqrt m_w * (v₂ 0 - v₁ 0) ^ 2 := by
        calc
          Real.sqrt m_h * ((v₂ 0 - v₁ 0) * (v₃ 0 - v₁ 0))
              = (v₂ 0 - v₁ 0) * (Real.sqrt m_h * (v₃ 0 - v₁ 0)) := by ring
          _ = (v₂ 0 - v₁ 0) * (Real.sqrt m_w * (v₂ 0 - v₁ 0)) := by rw [hdx_rel]
          _ = Real.sqrt m_w * (v₂ 0 - v₁ 0) ^ 2 := by ring
      have hnn : 0 ≤ Real.sqrt m_h * ((v₂ 0 - v₁ 0) * (v₃ 0 - v₁ 0)) := by
        rw [h1]; exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
      exact nonneg_of_mul_nonneg_right hnn (Real.sqrt_pos.mpr hm_h)
    rw [hl_h, hl_w']
    have hnum_nonpos : (w₂ * (m_w - m_h) * (v₂ 0 - v₁ 0)) *
        (w₃ * (m_h - m_w) * (v₃ 0 - v₁ 0)) ≤ 0 := by
      have heq : (w₂ * (m_w - m_h) * (v₂ 0 - v₁ 0)) * (w₃ * (m_h - m_w) * (v₃ 0 - v₁ 0)) =
          -(w₂ * w₃ * (m_h - m_w) ^ 2 * ((v₂ 0 - v₁ 0) * (v₃ 0 - v₁ 0))) := by ring
      rw [heq]
      have hnn : 0 ≤ w₂ * w₃ * (m_h - m_w) ^ 2 * ((v₂ 0 - v₁ 0) * (v₃ 0 - v₁ 0)) :=
        mul_nonneg (mul_nonneg (mul_nonneg hw₂ hw₃) (sq_nonneg _)) hsame_sign
      linarith
    have hdiv_nonpos : (w₂ * (m_w - m_h) * (v₂ 0 - v₁ 0)) *
        (w₃ * (m_h - m_w) * (v₃ 0 - v₁ 0)) / (Real.sqrt m_h + Real.sqrt m_w) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum_nonpos hden_pos.le
    linarith
  · rcases mem_convexHull_triple_ray hx with heq_x | ⟨s, a, b, hs_pos, hs_le1, ha, hb, hab, heq_x⟩
    · rw [heq_x]
      have hv₁_eq : triangleTwoConvexParabolic m_h q_h m_w q_w v₁ = bilinearProd v₁ := by
        rw [triangleTwoConvexParabolic_eq_add_prod hm_h hm_w, bilinearProd_apply]
        have h0 : v₁ 1 - m_h * v₁ 0 - q_h = 0 := by linarith
        rw [h0, zero_mul, zero_div, add_zero]
      rw [hv₁_eq]
      exact hh.2 v₁ hv₁_mem
    · rw [heq_x]
      let z₂ : EuclideanSpace ℝ (Fin 2) := (1 - s) • v₁ + s • v₂
      let z₃ : EuclideanSpace ℝ (Fin 2) := (1 - s) • v₁ + s • v₃
      have hz₂_mem : z₂ ∈ T :=
        convex_convexHull ℝ _ hv₁_mem hv₂_mem (by linarith) hs_pos.le (by ring)
      have hz₃_mem : z₃ ∈ T :=
        convex_convexHull ℝ _ hv₁_mem hv₃_mem (by linarith) hs_pos.le (by ring)
      have hz₂_w : z₂ 1 = m_w * z₂ 0 + q_w := by
        simp only [z₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hv₁_w, hv₂_w]; ring
      have hz₃_h : z₃ 1 = m_h * z₃ 0 + q_h := by
        simp only [z₃, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hv₁_h, hv₃_h]; ring
      have hz_slope : Real.sqrt (m_h * m_w) * (z₃ 0 - z₂ 0) + (z₃ 1 - z₂ 1) = 0 := by
        have hlin : Real.sqrt (m_h * m_w) * (z₃ 0 - z₂ 0) + (z₃ 1 - z₂ 1) =
            s * (Real.sqrt (m_h * m_w) * (v₃ 0 - v₂ 0) + (v₃ 1 - v₂ 1)) := by
          simp only [z₂, z₃, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hlin, hslope, mul_zero]
      have hx_eq : (1 - s) • v₁ + s • (a • v₂ + b • v₃) = a • z₂ + b • z₃ := by
        ext i
        simp only [z₂, z₃, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination -(v₁ i * (1 - s)) * hab
      rw [hx_eq, triangleTwoConvexParabolic_chord_interp hm_h hm_w hz₂_w hz₃_h hz_slope hab]
      have hjensen := hh.1.2 hz₂_mem hz₃_mem ha hb hab
      dsimp only [smul_eq_mul] at hjensen
      calc
        h (a • z₂ + b • z₃)
            ≤ a * h z₂ + b * h z₃ := hjensen
        _ ≤ a * bilinearProd z₂ + b * bilinearProd z₃ :=
            add_le_add (mul_le_mul_of_nonneg_left (hh.2 z₂ hz₂_mem) ha)
              (mul_le_mul_of_nonneg_left (hh.2 z₃ hz₃_mem) hb)

/-- Explicit evaluation of `triangleTwoConvexParabolic 1 (-1) (1 / 2) 0` as
$(x_0^2 + 2\sqrt{2} x_0 x_1 + 2 x_1^2 - x_0 + 2 x_1) / (3 + 2\sqrt{2})$. -/
theorem triangleTwoConvexParabolic_exampleTwoConvex (x : EuclideanSpace ℝ (Fin 2)) :
    triangleTwoConvexParabolic 1 (-1) (1 / 2) 0 x =
      (x 0 ^ 2 + 2 * Real.sqrt 2 * x 0 * x 1 + 2 * x 1 ^ 2 - x 0 + 2 * x 1) /
        (3 + 2 * Real.sqrt 2) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hshalf : Real.sqrt (1 * (1 / 2)) = Real.sqrt 2 / 2 := by
    rw [one_mul, Real.sqrt_div zero_le_one, Real.sqrt_one]
    apply mul_right_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have h1 : 1 / Real.sqrt 2 * Real.sqrt 2 = 1 :=
      div_mul_cancel₀ 1 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [h1]
    linear_combination -(1 / 2) * hs2
  have hden_ne : (1 : ℝ) + 1 / 2 + 2 * (Real.sqrt 2 / 2) ≠ 0 := by positivity
  have hden2_ne : (3 : ℝ) + 2 * Real.sqrt 2 ≠ 0 := by positivity
  rw [triangleTwoConvexParabolic_apply, hshalf]
  field_simp [hden_ne, hden2_ne]
  ring

/-- Counterexample on $\mathrm{conv}\{(2, 1), (0, 0), (1, 0)\}$: because the edge between
$(0, 0)$ and $(1, 0)$ is horizontal rather than of slope $-1/\sqrt{2}$, the single parabolic
minorant `triangleTwoConvexParabolic 1 (-1) (1 / 2) 0` is strictly smaller than the convex
minorant $0$ at $(1 / 2, 0)$, so it is **not** the convex envelope of `bilinearProd` on that
triangle. -/
theorem not_isConvexEnvelopeOn_exampleTwoConvexParabolic :
    ¬ Convex.IsConvexEnvelopeOn
      (convexHull ℝ ({WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![0, 0],
        WithLp.toLp 2 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2))))
      bilinearProd (triangleTwoConvexParabolic 1 (-1) (1 / 2) 0) := by
  intro henv
  set T := convexHull ℝ ({WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2)))
  have hzero_min : Convex.IsConvexMinorantOn T bilinearProd (fun _ ↦ 0) := by
    refine Convex.IsConvexMinorantOn.const (convex_convexHull ℝ _) fun x hx ↦ ?_
    rcases mem_convexHull_triple_iff.mp hx with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, -, rfl⟩
    rw [bilinearProd_apply]
    change 0 ≤ (w₁ * 2 + w₂ * 0 + w₃ * 1) * (w₁ * 1 + w₂ * 0 + w₃ * 0)
    have hx0 : 0 ≤ w₁ * 2 + w₂ * 0 + w₃ * 1 := by linarith
    have hx1 : 0 ≤ w₁ * 1 + w₂ * 0 + w₃ * 0 := by linarith
    exact mul_nonneg hx0 hx1
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hp_mem : p ∈ T := by
    rw [mem_convexHull_triple_iff]
    refine ⟨0, 1 / 2, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i
    · change (0 : ℝ) * 2 + 1 / 2 * 0 + 1 / 2 * 1 = 1 / 2; norm_num
    · change (0 : ℝ) * 1 + 1 / 2 * 0 + 1 / 2 * 0 = 0; norm_num
  have hge0 : 0 ≤ triangleTwoConvexParabolic 1 (-1) (1 / 2) 0 p :=
    henv.le_of_isConvexMinorantOn hzero_min hp_mem
  rw [triangleTwoConvexParabolic_exampleTwoConvex] at hge0
  have hp0 : p 0 = 1 / 2 := rfl
  have hp1 : p 1 = 0 := rfl
  rw [hp0, hp1] at hge0
  have hden_pos : (0 : ℝ) < 3 + 2 * Real.sqrt 2 := by positivity
  have hlt0 : ((1 / 2 : ℝ) ^ 2 + 2 * Real.sqrt 2 * (1 / 2) * 0 + 2 * 0 ^ 2 - 1 / 2 + 2 * 0) /
      (3 + 2 * Real.sqrt 2) < 0 := by
    rw [div_lt_iff₀ hden_pos]
    norm_num
  linarith

/-- Two-piece convex envelope of `bilinearProd` on $\mathrm{conv}\{(2, 1), (0, 0), (1, 0)\}$,
gluing the rational one-convex-edge piece opposite $v_3 = (1, 0)$ on $x_0 + \sqrt{2} x_1 \le 1$
with `triangleTwoConvexParabolic 1 (-1) (1 / 2) 0` on $x_0 + \sqrt{2} x_1 > 1$. -/
noncomputable def exampleTwoConvexRepairedEnv (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 + Real.sqrt 2 * x 1 ≤ 1 then
    triangleOneConvexEnv (1 / 2) 0 (WithLp.toLp 2 ![1, 0]) x
  else
    triangleTwoConvexParabolic 1 (-1) (1 / 2) 0 x

/-- Definitional expansion of `Papers.arxiv_2609_19343.exampleTwoConvexRepairedEnv`. -/
theorem exampleTwoConvexRepairedEnv_def :
    exampleTwoConvexRepairedEnv =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        if x 0 + Real.sqrt 2 * x 1 ≤ 1 then
          triangleOneConvexEnv (1 / 2) 0 (WithLp.toLp 2 ![1, 0]) x
        else
          triangleTwoConvexParabolic 1 (-1) (1 / 2) 0 x := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.exampleTwoConvexRepairedEnv` at `x`. -/
@[simp, grind =]
theorem exampleTwoConvexRepairedEnv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exampleTwoConvexRepairedEnv x =
      if x 0 + Real.sqrt 2 * x 1 ≤ 1 then
        triangleOneConvexEnv (1 / 2) 0 (WithLp.toLp 2 ![1, 0]) x
      else
        triangleTwoConvexParabolic 1 (-1) (1 / 2) 0 x := (rfl)

private lemma exampleTwoConvexRepairedEnv_support {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ ({WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![0, 0],
      WithLp.toLp 2 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ a b c : ℝ,
      a * x 0 + b * x 1 + c = exampleTwoConvexRepairedEnv x ∧
      ∀ u ∈ convexHull ℝ ({WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![0, 0],
        WithLp.toLp 2 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2))),
        a * u 0 + b * u 1 + c ≤ bilinearProd u := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rcases mem_convexHull_triple_iff.mp hx with ⟨wx₁, wx₂, wx₃, hwx₁, hwx₂, hwx₃, hwx_sum, rfl⟩
  set px : EuclideanSpace ℝ (Fin 2) :=
    wx₁ • WithLp.toLp 2 ![2, 1] + wx₂ • WithLp.toLp 2 ![0, 0] + wx₃ • WithLp.toLp 2 ![1, 0]
  have hpx0 : px 0 = 2 * wx₁ + wx₃ := by
    change wx₁ * 2 + wx₂ * 0 + wx₃ * 1 = 2 * wx₁ + wx₃; ring
  have hpx1 : px 1 = wx₁ := by
    change wx₁ * 1 + wx₂ * 0 + wx₃ * 0 = wx₁; ring
  rw [exampleTwoConvexRepairedEnv_apply]
  split_ifs with hcond
  · set d := -(1 / 2 : ℝ) * px 0 + px 1 - 0 + (1 / 2 : ℝ) * 1
    have hd_eq : d = (wx₁ + wx₂) / 2 := by
      dsimp only [d]; rw [hpx0, hpx1]; linarith
    by_cases hd0 : d = 0
    · refine ⟨0, 0, 0, ?_, fun u hu ↦ ?_⟩
      · rw [triangleOneConvexEnv_apply]
        change 0 * px 0 + 0 * px 1 + 0 =
          if d = 0 then (1 : ℝ) * 0 else bilinearRationalRaw (1 / 2) 0 1 0 px
        simp [hd0]
      · rcases mem_convexHull_triple_iff.mp hu with ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, -, rfl⟩
        rw [bilinearProd_apply]
        change 0 * (u₁ * 2 + u₂ * 0 + u₃ * 1) + 0 * (u₁ * 1 + u₂ * 0 + u₃ * 0) + 0 ≤
          (u₁ * 2 + u₂ * 0 + u₃ * 1) * (u₁ * 1 + u₂ * 0 + u₃ * 0)
        nlinarith
    · have hd_pos : 0 < d := by
        have hnn : 0 ≤ d := by rw [hd_eq]; linarith
        exact lt_of_le_of_ne hnn (Ne.symm hd0)
      set t := px 1 / d
      have ht_nonneg : 0 ≤ t := div_nonneg (by rw [hpx1]; exact hwx₁) hd_pos.le
      have ht_bound : (2 + Real.sqrt 2) * t ≤ 2 := by
        have hpx0_d : px 0 = 2 * px 1 + 1 - 2 * d := by dsimp only [d]; ring
        have h1 : (2 + Real.sqrt 2) * px 1 ≤ 2 * d := by linarith
        dsimp only [t]
        rw [← mul_div_assoc, div_le_iff₀ hd_pos]
        linarith
      have hquad_t : 0 ≤ 1 - 2 * t + (1 / 2 : ℝ) * t ^ 2 := by
        have ht_le : t ≤ 2 - Real.sqrt 2 := by
          have h2s : (2 + Real.sqrt 2) * (2 - Real.sqrt 2) = 2 := by
            linear_combination -hs2
          have hpos : 0 < 2 + Real.sqrt 2 := by positivity
          nlinarith
        have hfac : 1 - 2 * t + (1 / 2 : ℝ) * t ^ 2 =
            (1 / 2 : ℝ) * ((2 - Real.sqrt 2 - t) * (2 + Real.sqrt 2 - t)) +
              (1 / 2 : ℝ) * (Real.sqrt 2 ^ 2 - 2) := by ring
        rw [hfac, hs2]
        have hpos2 : 0 ≤ 2 + Real.sqrt 2 - t := by linarith
        have hpos1 : 0 ≤ 2 - Real.sqrt 2 - t := by linarith
        nlinarith
      refine ⟨(1 / 2 : ℝ) * t ^ 2, 2 * t - t ^ 2, -(1 / 2 : ℝ) * t ^ 2, ?_, fun u hu ↦ ?_⟩
      · rw [triangleOneConvexEnv_apply]
        change (1 / 2 : ℝ) * t ^ 2 * px 0 + (2 * t - t ^ 2) * px 1 + -(1 / 2 : ℝ) * t ^ 2 =
          if d = 0 then (1 : ℝ) * 0 else bilinearRationalRaw (1 / 2) 0 1 0 px
        have hval : (if d = 0 then (1 : ℝ) * 0 else bilinearRationalRaw (1 / 2) 0 1 0 px) =
            px 1 ^ 2 / d := by
          simp only [hd0, ↓reduceIte, bilinearRationalRaw_apply]
          change (-(1 / 2 : ℝ) * 0 * px 0 ^ 2 + 0 * px 0 * px 1 + 1 * px 1 ^ 2 +
            (-0 * 0 + 1 / 2 * 1 * 0) * px 0 + (-0 * 1 - 1 * 0) * px 1 + 0 * 1 * 0) / d =
            px 1 ^ 2 / d
          ring
        rw [hval]
        have hpx0_d : px 0 = 2 * px 1 + 1 - 2 * d := by dsimp only [d]; ring
        dsimp only [t]
        rw [hpx0_d]
        field_simp [hd0]
        ring
      · rcases mem_convexHull_triple_iff.mp hu with ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hu_sum, rfl⟩
        rw [bilinearProd_apply]
        set pu : EuclideanSpace ℝ (Fin 2) :=
          u₁ • WithLp.toLp 2 ![2, 1] + u₂ • WithLp.toLp 2 ![0, 0] + u₃ • WithLp.toLp 2 ![1, 0]
        have hpu0 : pu 0 = 2 * u₁ + u₃ := by
          change u₁ * 2 + u₂ * 0 + u₃ * 1 = 2 * u₁ + u₃; ring
        have hpu1 : pu 1 = u₁ := by
          change u₁ * 1 + u₂ * 0 + u₃ * 0 = u₁; ring
        rw [hpu0, hpu1]
        have hident : (2 * u₁ + u₃) * u₁ -
            ((1 / 2 : ℝ) * t ^ 2 * (2 * u₁ + u₃) + (2 * t - t ^ 2) * u₁ +
              -(1 / 2 : ℝ) * t ^ 2) =
            2 * (u₁ - (1 / 2 : ℝ) * t * (u₁ + u₂)) ^ 2 +
              u₃ * ((1 - 2 * t + (1 / 2 : ℝ) * t ^ 2) * u₁ + (1 / 2 : ℝ) * t ^ 2 * u₂) := by
          have hu3_eq : u₃ = 1 - u₁ - u₂ := by linarith
          rw [hu3_eq]
          ring
        have hnn1 : 0 ≤ 2 * (u₁ - (1 / 2 : ℝ) * t * (u₁ + u₂)) ^ 2 := by positivity
        have hnn2 : 0 ≤ u₃ * ((1 - 2 * t + (1 / 2 : ℝ) * t ^ 2) * u₁ +
            (1 / 2 : ℝ) * t ^ 2 * u₂) :=
          mul_nonneg hu₃ (add_nonneg (mul_nonneg hquad_t hu₁) (by positivity))
        linarith
  · set c_den : ℝ := 3 + 2 * Real.sqrt 2
    have hc_pos : 0 < c_den := by positivity
    set s := px 0 + Real.sqrt 2 * px 1
    refine ⟨(2 * s - 1) / c_den, (2 * Real.sqrt 2 * s + 2) / c_den, -(s ^ 2) / c_den, ?_,
      fun u hu ↦ ?_⟩
    · rw [triangleTwoConvexParabolic_exampleTwoConvex]
      dsimp only [s, c_den]
      field_simp [hc_pos.ne']
      linear_combination (px 1 ^ 2) * hs2
    · rcases mem_convexHull_triple_iff.mp hu with ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hu_sum, rfl⟩
      rw [bilinearProd_apply]
      set pu : EuclideanSpace ℝ (Fin 2) :=
        u₁ • WithLp.toLp 2 ![2, 1] + u₂ • WithLp.toLp 2 ![0, 0] + u₃ • WithLp.toLp 2 ![1, 0]
      have hpu0 : pu 0 = 2 * u₁ + u₃ := by
        change u₁ * 2 + u₂ * 0 + u₃ * 1 = 2 * u₁ + u₃; ring
      have hpu1 : pu 1 = u₁ := by
        change u₁ * 1 + u₂ * 0 + u₃ * 0 = u₁; ring
      have hdiff : (pu 0 * pu 1 -
          ((2 * s - 1) / c_den * pu 0 + (2 * Real.sqrt 2 * s + 2) / c_den * pu 1 +
            -(s ^ 2) / c_den)) * c_den =
          (pu 0 + Real.sqrt 2 * pu 1 - s) ^ 2 + u₂ * u₃ := by
        have hu1_eq : u₁ = 1 - u₂ - u₃ := by linarith
        dsimp only [c_den]
        field_simp [hc_pos.ne']
        rw [hpu0, hpu1, hu1_eq]
        linear_combination -((1 - u₂ - u₃) ^ 2) * hs2
      have hnn : 0 ≤ (pu 0 + Real.sqrt 2 * pu 1 - s) ^ 2 + u₂ * u₃ :=
        add_nonneg (sq_nonneg _) (mul_nonneg hu₂ hu₃)
      have hprod_nn : 0 ≤ (pu 0 * pu 1 -
          ((2 * s - 1) / c_den * pu 0 + (2 * Real.sqrt 2 * s + 2) / c_den * pu 1 +
            -(s ^ 2) / c_den)) * c_den := by linarith
      have hsub_nn := nonneg_of_mul_nonneg_left hprod_nn hc_pos
      linarith

private lemma le_exampleTwoConvexParabolic_of_gt_one
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : Convex.IsConvexMinorantOn
      (convexHull ℝ ({WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![0, 0],
        WithLp.toLp 2 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2))))
      bilinearProd h)
    {w₁ w₂ w₃ : ℝ} (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    {px : EuclideanSpace ℝ (Fin 2)}
    (hpx : px = w₁ • (WithLp.toLp 2 ![2, 1] : EuclideanSpace ℝ (Fin 2)) +
      w₂ • (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) +
      w₃ • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)))
    (hs_gt1 : 1 < px 0 + Real.sqrt 2 * px 1) :
    h px ≤ triangleTwoConvexParabolic 1 (-1) (1 / 2) 0 px := by
  set v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  set v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  set v₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set T := convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))
  have hv₁_mem : v₁ ∈ T := subset_convexHull ℝ _ (by simp)
  have hv₂_mem : v₂ ∈ T := subset_convexHull ℝ _ (by simp)
  have hv₃_mem : v₃ ∈ T := subset_convexHull ℝ _ (by simp)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  subst hpx
  have hpx0 : (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) 0 = 2 * w₁ + w₃ := by
    change w₁ * 2 + w₂ * 0 + w₃ * 1 = 2 * w₁ + w₃; ring
  have hpx1 : (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) 1 = w₁ := by
    change w₁ * 1 + w₂ * 0 + w₃ * 0 = w₁; ring
  set px : EuclideanSpace ℝ (Fin 2) := w₁ • v₁ + w₂ • v₂ + w₃ • v₃
  set s := px 0 + Real.sqrt 2 * px 1
  have hs_le : s ≤ 2 + Real.sqrt 2 := by
    dsimp only [s]; rw [hpx0, hpx1]
    have hw₁_le1 : w₁ ≤ 1 := by linarith
    have h2w₁_w₃ : 2 * w₁ + w₃ ≤ 2 := by linarith
    nlinarith
  rcases eq_or_lt_of_le hs_le with hs_top | hs_lt
  · have hw₂0 : w₂ = 0 := by
      dsimp only [s] at hs_top; rw [hpx0, hpx1] at hs_top
      have hw₃_eq : w₃ = 1 - w₁ - w₂ := by linarith
      rw [hw₃_eq] at hs_top
      have h1 : (1 + Real.sqrt 2) * (1 - w₁) + w₂ = 0 := by linarith
      have h1_nn : 0 ≤ (1 + Real.sqrt 2) * (1 - w₁) := mul_nonneg (by positivity) (by linarith)
      linarith
    have hw₃0 : w₃ = 0 := by
      dsimp only [s] at hs_top; rw [hpx0, hpx1] at hs_top
      have hw₃_eq : w₃ = 1 - w₁ := by linarith
      rw [hw₃_eq] at hs_top
      have h1 : (1 + Real.sqrt 2) * (1 - w₁) = 0 := by linarith
      have hpos : 0 < 1 + Real.sqrt 2 := by positivity
      rcases mul_eq_zero.mp h1 with hc0 | hw10 <;> linarith
    have hw₁1 : w₁ = 1 := by linarith
    have heq : px = v₁ := by simp [px, hw₁1, hw₂0, hw₃0]
    rw [heq, triangleTwoConvexParabolic_eq_add_prod zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)]
    have hv1_0 : v₁ 0 = 2 := rfl
    have hv1_1 : v₁ 1 = 1 := rfl
    rw [hv1_0, hv1_1]
    have hzero : (1 : ℝ) - 1 * 2 - (-1) = 0 := by norm_num
    rw [hzero, zero_mul, zero_div, add_zero]
    have hle := hh.2 v₁ hv₁_mem
    rw [bilinearProd_apply, hv1_0, hv1_1] at hle
    exact hle
  · set α₂ : ℝ := s / (2 + Real.sqrt 2)
    set α₃ : ℝ := (s - 1) / (1 + Real.sqrt 2)
    have hα₂_0 : 0 ≤ α₂ := div_nonneg (by linarith) (by positivity)
    have hα₂_1 : α₂ ≤ 1 := (div_le_one (by positivity)).mpr hs_lt.le
    have hα₃_0 : 0 ≤ α₃ := div_nonneg (by linarith) (by positivity)
    have hα₃_1 : α₃ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    let z₂ : EuclideanSpace ℝ (Fin 2) := α₂ • v₁ + (1 - α₂) • v₂
    let z₃ : EuclideanSpace ℝ (Fin 2) := α₃ • v₁ + (1 - α₃) • v₃
    have hz₂_mem : z₂ ∈ T := convex_convexHull ℝ _ hv₁_mem hv₂_mem hα₂_0
      (sub_nonneg.mpr hα₂_1) (by ring)
    have hz₃_mem : z₃ ∈ T := convex_convexHull ℝ _ hv₁_mem hv₃_mem hα₃_0
      (sub_nonneg.mpr hα₃_1) (by ring)
    have hz₂0 : z₂ 0 = 2 * α₂ := by change α₂ * 2 + (1 - α₂) * 0 = 2 * α₂; ring
    have hz₂1 : z₂ 1 = α₂ := by change α₂ * 1 + (1 - α₂) * 0 = α₂; ring
    have hz₃0 : z₃ 0 = α₃ + 1 := by change α₃ * 2 + (1 - α₃) * 1 = α₃ + 1; ring
    have hz₃1 : z₃ 1 = α₃ := by change α₃ * 1 + (1 - α₃) * 0 = α₃; ring
    have hz₂_s : z₂ 0 + Real.sqrt 2 * z₂ 1 = s := by
      rw [hz₂0, hz₂1]; dsimp only [α₂]
      have hpos : (2 : ℝ) + Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hpos]
    have hz₃_s : z₃ 0 + Real.sqrt 2 * z₃ 1 = s := by
      rw [hz₃0, hz₃1]; dsimp only [α₃]
      have hpos : (1 : ℝ) + Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hpos]; ring
    have hz_diff1 : α₂ - α₃ =
        (2 + Real.sqrt 2 - s) / ((2 + Real.sqrt 2) * (1 + Real.sqrt 2)) := by
      have h1 : (2 : ℝ) + Real.sqrt 2 ≠ 0 := by positivity
      have h2 : (1 : ℝ) + Real.sqrt 2 ≠ 0 := by positivity
      have hs_def : α₂ = s / (2 + Real.sqrt 2) := rfl
      have hs3_def : α₃ = (s - 1) / (1 + Real.sqrt 2) := rfl
      rw [hs_def, hs3_def]; field_simp [h1, h2]; ring
    have hα_pos : 0 < α₂ - α₃ := by rw [hz_diff1]; exact div_pos (by linarith) (by positivity)
    have hw₁_le_α₂ : w₁ ≤ α₂ := by
      dsimp only [α₂]; rw [le_div_iff₀ (by positivity)]; dsimp only [s]; rw [hpx0, hpx1]; linarith
    have hα₃_le_w₁ : α₃ ≤ w₁ := by
      dsimp only [α₃]; rw [div_le_iff₀ (by positivity)]; dsimp only [s]; rw [hpx0, hpx1]; linarith
    let a := (w₁ - α₃) / (α₂ - α₃)
    let b := (α₂ - w₁) / (α₂ - α₃)
    have ha : 0 ≤ a := div_nonneg (by linarith) hα_pos.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hα_pos.le
    have hab : a + b = 1 := by
      dsimp only [a, b]; rw [← add_div, div_eq_one_iff_eq hα_pos.ne']; ring
    have hpx_eq : px = a • z₂ + b • z₃ := by
      have hc1 : (a • z₂ + b • z₃) 1 = px 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hz₂1, hz₃1, hpx1]; dsimp only [a, b]; field_simp [hα_pos.ne']; ring
      have hc_s : (a • z₂ + b • z₃) 0 + Real.sqrt 2 * (a • z₂ + b • z₃) 1 = s := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination a * hz₂_s + b * hz₃_s + s * hab
      have hc0 : (a • z₂ + b • z₃) 0 = px 0 := by
        rw [hc1] at hc_s; dsimp only [s] at hc_s; linarith
      exact ext_fin2 hc0.symm hc1.symm
    have hz₂_w : z₂ 1 = (1 / 2 : ℝ) * z₂ 0 + 0 := by rw [hz₂0, hz₂1]; ring
    have hz₃_h : z₃ 1 = 1 * z₃ 0 + (-1) := by rw [hz₃0, hz₃1]; ring
    have hshalf : Real.sqrt (1 * (1 / 2)) = 1 / Real.sqrt 2 := by
      rw [one_mul, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hz_slope : Real.sqrt (1 * (1 / 2)) * (z₃ 0 - z₂ 0) + (z₃ 1 - z₂ 1) = 0 := by
      rw [hshalf]; apply mul_right_cancel₀ hs2_pos.ne'
      rw [zero_mul, add_mul, mul_right_comm, div_mul_cancel₀ 1 hs2_pos.ne']
      linear_combination hz₃_s - hz₂_s
    rw [hpx_eq, triangleTwoConvexParabolic_chord_interp zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) hz₂_w hz₃_h hz_slope hab]
    have hjensen := hh.1.2 hz₂_mem hz₃_mem ha hb hab
    dsimp only [smul_eq_mul] at hjensen
    calc
      h (a • z₂ + b • z₃)
          ≤ a * h z₂ + b * h z₃ := hjensen
      _ ≤ a * bilinearProd z₂ + b * bilinearProd z₃ :=
          add_le_add (mul_le_mul_of_nonneg_left (hh.2 z₂ hz₂_mem) ha)
            (mul_le_mul_of_nonneg_left (hh.2 z₃ hz₃_mem) hb)

private lemma le_exampleTwoConvexRepairedEnv_of_isConvexMinorantOn
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : Convex.IsConvexMinorantOn
      (convexHull ℝ ({WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![0, 0],
        WithLp.toLp 2 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2))))
      bilinearProd h)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ ({WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![0, 0],
      WithLp.toLp 2 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2)))) :
    h x ≤ exampleTwoConvexRepairedEnv x := by
  set v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  set v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  set v₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set T := convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))
  have hv₁_mem : v₁ ∈ T := subset_convexHull ℝ _ (by simp)
  have hv₂_mem : v₂ ∈ T := subset_convexHull ℝ _ (by simp)
  have hv₃_mem : v₃ ∈ T := subset_convexHull ℝ _ (by simp)
  rcases mem_convexHull_triple_iff.mp hx with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
  set px : EuclideanSpace ℝ (Fin 2) := w₁ • v₁ + w₂ • v₂ + w₃ • v₃
  rw [exampleTwoConvexRepairedEnv_apply]
  split_ifs with hcond
  · set t := w₁ + w₂
    by_cases ht0 : t = 0
    · have hw₁0 : w₁ = 0 := le_antisymm (by linarith) hw₁
      have hw₂0 : w₂ = 0 := le_antisymm (by linarith) hw₂
      have hw₃1 : w₃ = 1 := by linarith
      have heq : px = v₃ := by simp [px, hw₁0, hw₂0, hw₃1]
      rw [heq]
      have hv3_eq : triangleOneConvexEnv (1 / 2) 0 v₃ v₃ = bilinearProd v₃ := by
        rw [triangleOneConvexEnv_apply, bilinearProd_apply]
        change (if -(1 / 2 : ℝ) * 1 + 0 - 0 + (1 / 2 : ℝ) * 1 = 0 then (1 : ℝ) * 0
          else bilinearRationalRaw (1 / 2) 0 1 0 v₃) = (1 : ℝ) * 0
        simp
      rw [hv3_eq]
      exact hh.2 v₃ hv₃_mem
    · have ht_pos : 0 < t := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm ht0)
      have ht_le1 : t ≤ 1 := by linarith
      let a := w₁ / t
      let b := w₂ / t
      have ha : 0 ≤ a := div_nonneg hw₁ ht_pos.le
      have hb : 0 ≤ b := div_nonneg hw₂ ht_pos.le
      have hab : a + b = 1 := by dsimp only [a, b]; rw [← add_div, div_self ht_pos.ne']
      let z : EuclideanSpace ℝ (Fin 2) := a • v₁ + b • v₂
      have hz_mem : z ∈ T := convex_convexHull ℝ _ hv₁_mem hv₂_mem ha hb hab
      have hz_line : z 1 = (1 / 2 : ℝ) * z 0 + 0 := by
        change a * 1 + b * 0 = (1 / 2 : ℝ) * (a * 2 + b * 0) + 0; ring
      have hd_ne : (0 : ℝ) - v₃ 1 + (1 / 2 : ℝ) * v₃ 0 ≠ 0 := by
        change (0 : ℝ) - 0 + (1 / 2 : ℝ) * 1 ≠ 0; norm_num
      have hpx_eq : px = (1 - t) • v₃ + t • z := by
        have hw₃_eq : w₃ = 1 - t := by linarith
        ext i
        simp only [px, z, a, b, hw₃_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : t * (w₁ / t) = w₁ := mul_div_cancel₀ w₁ ht_pos.ne'
        have h2 : t * (w₂ / t) = w₂ := mul_div_cancel₀ w₂ ht_pos.ne'
        linear_combination -(v₁ i) * h1 - (v₂ i) * h2
      rw [hpx_eq, triangleOneConvexEnv_ray_interp hd_ne hz_line]
      have hjensen := hh.1.2 hv₃_mem hz_mem (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
      dsimp only [smul_eq_mul] at hjensen
      calc
        h ((1 - t) • v₃ + t • z)
            ≤ (1 - t) * h v₃ + t * h z := hjensen
        _ ≤ (1 - t) * bilinearProd v₃ + t * bilinearProd z :=
            add_le_add (mul_le_mul_of_nonneg_left (hh.2 v₃ hv₃_mem) (sub_nonneg.mpr ht_le1))
              (mul_le_mul_of_nonneg_left (hh.2 z hz_mem) ht_pos.le)
  · exact le_exampleTwoConvexParabolic_of_gt_one hh hw₂ hw₃ hsum rfl (not_le.mp hcond)

/-- **Repaired two-piece convex envelope on $\mathrm{conv}\{(2, 1), (0, 0), (1, 0)\}$**:
`exampleTwoConvexRepairedEnv` is the exact convex envelope of `bilinearProd` on the two-convex-edge
triangle of Appendix A.3.3. -/
theorem isConvexEnvelopeOn_exampleTwoConvexRepairedEnv :
    Convex.IsConvexEnvelopeOn
      (convexHull ℝ ({WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![0, 0],
        WithLp.toLp 2 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2))))
      bilinearProd exampleTwoConvexRepairedEnv := by
  set T := convexHull ℝ ({WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![1, 0]} : Set (EuclideanSpace ℝ (Fin 2)))
  refine ⟨⟨⟨convex_convexHull ℝ _, fun x hx y hy p q hp hq hpq ↦ ?_⟩, fun x hx ↦ ?_⟩,
    fun h hh x hx ↦ le_exampleTwoConvexRepairedEnv_of_isConvexMinorantOn hh hx⟩
  · have hz_mem : p • x + q • y ∈ T := convex_convexHull ℝ _ hx hy hp hq hpq
    obtain ⟨a, b, c, heq_z, hle_z⟩ := exampleTwoConvexRepairedEnv_support hz_mem
    have haff_min : Convex.IsConvexMinorantOn T bilinearProd (fun u ↦ a * u 0 + b * u 1 + c) :=
      ⟨convexOn_affine_fin2 a b c T (convex_convexHull ℝ _), hle_z⟩
    have hle_x := le_exampleTwoConvexRepairedEnv_of_isConvexMinorantOn haff_min hx
    have hle_y := le_exampleTwoConvexRepairedEnv_of_isConvexMinorantOn haff_min hy
    dsimp only at hle_x hle_y
    dsimp only [smul_eq_mul]
    rw [← heq_z]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlin : a * (p * x 0 + q * y 0) + b * (p * x 1 + q * y 1) + c =
        p * (a * x 0 + b * x 1 + c) + q * (a * y 0 + b * y 1 + c) := by
      linear_combination -c * hpq
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hle_x hp) (mul_le_mul_of_nonneg_left hle_y hq)
  · obtain ⟨a, b, c, heq_x, hle_x⟩ := exampleTwoConvexRepairedEnv_support hx
    rw [← heq_x]
    exact hle_x x hx

/-! ### 2. Legendre–Fenchel Conjugate Formulas -/

/-- **Singleton vertex conjugate of `bilinearProd`**: for any vertex $v \in \mathbb{R}^2$ and dual
slope $s \in \mathbb{R}^2$, the conjugate $(f + \delta_{\{v\}})^\star(s)$ equals
$s_0 v_0 + s_1 v_1 - v_0 v_1$. -/
theorem fenchelConjugate_bilinearProd_singleton (v s : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator ({v} : Set (EuclideanSpace ℝ (Fin 2))) x)
      s = ((s 0 * v 0 + s 1 * v 1 - v 0 * v 1 : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · by_cases hx : x = v
    · subst hx
      rw [Set.mem_singleton_iff.mpr rfl |> charIndicator_of_mem, add_zero,
        innerₗ_apply_apply, inner_fin2, bilinearProd_apply, ← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    · rw [charIndicator_of_notMem (by simpa using hx),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · refine le_trans ?_ (le_iSup (fun x ↦
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) x s : ℝ) : EReal) -
        ((bilinearProd x : EReal) + charIndicator ({v} : Set (EuclideanSpace ℝ (Fin 2))) x)) v)
    rw [charIndicator_of_mem (Set.mem_singleton v), add_zero,
      innerₗ_apply_apply, inner_fin2, bilinearProd_apply, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Parabolic conjugate expression
$(1 / (4 m)) s_0^2 + (1 / 2) s_0 s_1 + (m / 4) s_1^2 - (q / (2 m)) s_0 +
  (q / 2) s_1 + q^2 / (4 m)$
associated with `bilinearProd` restricted to a positive-slope line $y = m x + q$. -/
noncomputable def bilinearEdgeConjParabolic (m q : ℝ) (s : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (4 * m)) * s 0 ^ 2 + (1 / 2) * s 0 * s 1 + (m / 4) * s 1 ^ 2 -
    (q / (2 * m)) * s 0 + (q / 2) * s 1 + q ^ 2 / (4 * m)

/-- Definitional expansion of `Papers.arxiv_2609_19343.bilinearEdgeConjParabolic`. -/
theorem bilinearEdgeConjParabolic_def (m q : ℝ) :
    bilinearEdgeConjParabolic m q =
      fun s : EuclideanSpace ℝ (Fin 2) ↦
        (1 / (4 * m)) * s 0 ^ 2 + (1 / 2) * s 0 * s 1 + (m / 4) * s 1 ^ 2 -
          (q / (2 * m)) * s 0 + (q / 2) * s 1 + q ^ 2 / (4 * m) := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.bilinearEdgeConjParabolic` at `s`. -/
@[simp, grind =]
theorem bilinearEdgeConjParabolic_apply (m q : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    bilinearEdgeConjParabolic m q s =
      (1 / (4 * m)) * s 0 ^ 2 + (1 / 2) * s 0 * s 1 + (m / 4) * s 1 ^ 2 -
        (q / (2 * m)) * s 0 + (q / 2) * s 1 + q ^ 2 / (4 * m) := (rfl)

/-- Equivalence of `bilinearEdgeConjParabolic` with the single-fraction numerator expression
$\frac{m^2 s_1^2 + 2 m q s_1 + 2 m s_0 s_1 + q^2 - 2 q s_0 + s_0^2}{4 m}$ for $m \ne 0$. -/
theorem bilinearEdgeConjParabolic_eq_expanded {m : ℝ} (q : ℝ) (hm : m ≠ 0)
    (s : EuclideanSpace ℝ (Fin 2)) :
    bilinearEdgeConjParabolic m q s =
      (m ^ 2 * s 1 ^ 2 + 2 * m * q * s 1 + 2 * m * s 0 * s 1 + q ^ 2 - 2 * q * s 0 +
        s 0 ^ 2) / (4 * m) := by
  rw [bilinearEdgeConjParabolic_apply]
  field_simp [hm]
  ring

private lemma bilinearEdgeConjParabolic_eq_sq_add {m : ℝ} (q : ℝ) (hm : m ≠ 0)
    (s : EuclideanSpace ℝ (Fin 2)) :
    bilinearEdgeConjParabolic m q s =
      (s 0 + m * s 1 - q) ^ 2 / (4 * m) + q * s 1 := by
  rw [bilinearEdgeConjParabolic_apply]
  field_simp [hm]
  ring

/-- **Legendre–Fenchel conjugate of `bilinearProd` along a positive-slope line $y = m x + q$**:
for $m > 0$, $(f + \delta_{\{x \mid x_1 = m x_0 + q\}})^\star(s) =
\mathrm{bilinearEdgeConjParabolic}(m, q, s)$. -/
theorem fenchelConjugate_bilinearProd_line {m : ℝ} (q : ℝ) (hm : 0 < m)
    (s : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) +
        charIndicator {x : EuclideanSpace ℝ (Fin 2) | x 1 = m * x 0 + q} x) s =
      (bilinearEdgeConjParabolic m q s : EReal) := by
  set L : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = m * x 0 + q}
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · by_cases hx : x ∈ L
    · have hx_eq : x 1 = m * x 0 + q := hx
      rw [charIndicator_of_mem hx, add_zero, innerₗ_apply_apply, inner_fin2,
        bilinearProd_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        bilinearEdgeConjParabolic_eq_sq_add q hm.ne']
      rw [hx_eq]
      have hdiff : (s 0 + m * s 1 - q) ^ 2 / (4 * m) + q * s 1 -
          ((x 0 * s 0 + (m * x 0 + q) * s 1) - x 0 * (m * x 0 + q)) =
          m * (x 0 - (s 0 + m * s 1 - q) / (2 * m)) ^ 2 := by
        field_simp [hm.ne']
        ring
      have hnn : 0 ≤ m * (x 0 - (s 0 + m * s 1 - q) / (2 * m)) ^ 2 :=
        mul_nonneg hm.le (sq_nonneg _)
      linarith
    · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · let t₀ : ℝ := (s 0 + m * s 1 - q) / (2 * m)
    let x₀ : EuclideanSpace ℝ (Fin 2) := pt2 t₀ (m * t₀ + q)
    have hx₀ : x₀ ∈ L := rfl
    refine le_trans ?_ (le_iSup (fun x ↦
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) x s : ℝ) : EReal) -
        ((bilinearProd x : EReal) + charIndicator L x)) x₀)
    rw [charIndicator_of_mem hx₀, add_zero, innerₗ_apply_apply, inner_fin2,
      bilinearProd_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      bilinearEdgeConjParabolic_eq_sq_add q hm.ne', pt2_zero, pt2_one]
    dsimp only [t₀]
    have hident : (s 0 + m * s 1 - q) / (2 * m) * s 0 +
        (m * ((s 0 + m * s 1 - q) / (2 * m)) + q) * s 1 -
        (s 0 + m * s 1 - q) / (2 * m) * (m * ((s 0 + m * s 1 - q) / (2 * m)) + q) =
        (s 0 + m * s 1 - q) ^ 2 / (4 * m) + q * s 1 := by
      field_simp [hm.ne']
      ring
    exact hident.ge

/-- **Legendre–Fenchel conjugate of `bilinearProd` along a positive-slope segment**: for $m > 0$ and
$a \le b$, the conjugate over $S = \{x \mid a \le x_0 \le b \land x_1 = m x_0 + q\}$ splits into
three pieces depending on whether the unconstrained maximizer $(s_0 + m s_1 - q) / (2 m)$ lies to
the left of $a$, to the right of $b$, or inside $[a, b]$. -/
theorem fenchelConjugate_bilinearProd_segment {m a b : ℝ} (q : ℝ) (hm : 0 < m) (hab : a ≤ b)
    (s : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) +
        charIndicator
          {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b ∧ x 1 = m * x 0 + q} x) s =
      ((if (s 0 + m * s 1 - q) / (2 * m) < a then
          s 0 * a + s 1 * (m * a + q) - a * (m * a + q)
        else if b < (s 0 + m * s 1 - q) / (2 * m) then
          s 0 * b + s 1 * (m * b + q) - b * (m * b + q)
        else
          bilinearEdgeConjParabolic m q s : ℝ) : EReal) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {x | a ≤ x 0 ∧ x 0 ≤ b ∧ x 1 = m * x 0 + q}
  set t_star : ℝ := (s 0 + m * s 1 - q) / (2 * m)
  let φ : ℝ → ℝ := fun t ↦ s 0 * t + s 1 * (m * t + q) - t * (m * t + q)
  have hφ_id : ∀ t : ℝ, φ t = bilinearEdgeConjParabolic m q s - m * (t - t_star) ^ 2 := fun t ↦ by
    dsimp only [φ, t_star]
    rw [bilinearEdgeConjParabolic_eq_sq_add q hm.ne']
    field_simp [hm.ne']
    ring
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · by_cases hx : x ∈ S
    · rcases hx with ⟨hxa, hxb, hx_line⟩
      have hx_mem : x ∈ S := ⟨hxa, hxb, hx_line⟩
      rw [charIndicator_of_mem hx_mem, add_zero, innerₗ_apply_apply, inner_fin2,
        bilinearProd_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hval : x 0 * s 0 + x 1 * s 1 - x 0 * x 1 = φ (x 0) := by
        dsimp only [φ]; rw [hx_line]; ring
      rw [hval]
      split_ifs with hlt hgt
      · change φ (x 0) ≤ φ a
        rw [hφ_id (x 0), hφ_id a]
        have hsq : (a - t_star) ^ 2 ≤ (x 0 - t_star) ^ 2 := by nlinarith
        nlinarith
      · change φ (x 0) ≤ φ b
        rw [hφ_id (x 0), hφ_id b]
        have hsq : (b - t_star) ^ 2 ≤ (x 0 - t_star) ^ 2 := by nlinarith
        nlinarith
      · rw [hφ_id (x 0)]
        have hnn : 0 ≤ m * (x 0 - t_star) ^ 2 := mul_nonneg hm.le (sq_nonneg _)
        linarith
    · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · have hat : ∀ t : ℝ, a ≤ t → t ≤ b →
        (φ t : EReal) ≤ ⨆ x, (((innerₗ (EuclideanSpace ℝ (Fin 2)) x s : ℝ) : EReal) -
          ((bilinearProd x : EReal) + charIndicator S x)) := fun t hta htb ↦ by
      let x₀ : EuclideanSpace ℝ (Fin 2) := pt2 t (m * t + q)
      have hx₀ : x₀ ∈ S := ⟨hta, htb, rfl⟩
      refine le_trans ?_ (le_iSup (fun x ↦
        ((innerₗ (EuclideanSpace ℝ (Fin 2)) x s : ℝ) : EReal) -
          ((bilinearProd x : EReal) + charIndicator S x)) x₀)
      rw [charIndicator_of_mem hx₀, add_zero, innerₗ_apply_apply, inner_fin2,
        bilinearProd_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, pt2_zero, pt2_one]
      dsimp only [φ]
      linarith
    split_ifs with hlt hgt
    · exact hat a le_rfl hab
    · exact hat b hab le_rfl
    · have hta : a ≤ t_star := not_lt.mp hlt
      have htb : t_star ≤ b := not_lt.mp hgt
      have hpeak : φ t_star = bilinearEdgeConjParabolic m q s := by
        rw [hφ_id t_star]; simp
      rw [← hpeak]
      exact hat t_star hta htb

/-- Parabolic polynomial
$-s_0^2 - 2 m s_0 s_1 - m^2 s_1^2 + (2 q + 4 m x_1) s_0 -
  (2 m q - 4 m y_1) s_1 - (q^2 + 4 m x_1 y_1)$
whose zero locus separates the subdifferential region of vertex $(x_1, y_1)$ from that of the
opposite positive-slope edge $y = m x + q$. -/
def oneConvexParabolaPoly (m q x₁ y₁ : ℝ) (s : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -s 0 ^ 2 - 2 * m * s 0 * s 1 - m ^ 2 * s 1 ^ 2 + (2 * q + 4 * m * x₁) * s 0 -
    (2 * m * q - 4 * m * y₁) * s 1 - (q ^ 2 + 4 * m * x₁ * y₁)

/-- Definitional expansion of `Papers.arxiv_2609_19343.oneConvexParabolaPoly`. -/
theorem oneConvexParabolaPoly_def (m q x₁ y₁ : ℝ) :
    oneConvexParabolaPoly m q x₁ y₁ =
      fun s : EuclideanSpace ℝ (Fin 2) ↦
        -s 0 ^ 2 - 2 * m * s 0 * s 1 - m ^ 2 * s 1 ^ 2 + (2 * q + 4 * m * x₁) * s 0 -
          (2 * m * q - 4 * m * y₁) * s 1 - (q ^ 2 + 4 * m * x₁ * y₁) := (rfl)

/-- Evaluates `Papers.arxiv_2609_19343.oneConvexParabolaPoly` at `s`. -/
@[simp, grind =]
theorem oneConvexParabolaPoly_apply (m q x₁ y₁ : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    oneConvexParabolaPoly m q x₁ y₁ s =
      -s 0 ^ 2 - 2 * m * s 0 * s 1 - m ^ 2 * s 1 ^ 2 + (2 * q + 4 * m * x₁) * s 0 -
        (2 * m * q - 4 * m * y₁) * s 1 - (q ^ 2 + 4 * m * x₁ * y₁) := (rfl)

/-- Exact identity relating `oneConvexParabolaPoly` to $4 m$ times the difference between the
vertex conjugate at $(x_1, y_1)$ and the edge conjugate `bilinearEdgeConjParabolic m q`. -/
theorem oneConvexParabolaPoly_eq_four_mul_sub {m : ℝ} (q x₁ y₁ : ℝ) (hm : m ≠ 0)
    (s : EuclideanSpace ℝ (Fin 2)) :
    oneConvexParabolaPoly m q x₁ y₁ s =
      4 * m * ((s 0 * x₁ + s 1 * y₁ - x₁ * y₁) - bilinearEdgeConjParabolic m q s) := by
  rw [oneConvexParabolaPoly_apply, bilinearEdgeConjParabolic_apply]
  field_simp [hm]
  ring

/-- For $m > 0$, `oneConvexParabolaPoly m q (v₁ 0) (v₁ 1) s` is nonnegative if and only if the
edge conjugate `bilinearEdgeConjParabolic m q s` is at most the vertex conjugate
$s_0 v_{1,0} + s_1 v_{1,1} - v_{1,0} v_{1,1}$. -/
theorem nonneg_oneConvexParabolaPoly_iff_le_vertex_conj {m q : ℝ}
    (v₁ s : EuclideanSpace ℝ (Fin 2)) (hm : 0 < m) :
    0 ≤ oneConvexParabolaPoly m q (v₁ 0) (v₁ 1) s ↔
      bilinearEdgeConjParabolic m q s ≤ s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1 := by
  have h4m : 0 < 4 * m := by positivity
  rw [oneConvexParabolaPoly_eq_four_mul_sub q (v₁ 0) (v₁ 1) hm.ne' s]
  constructor
  · intro hnn
    have hsub := nonneg_of_mul_nonneg_right hnn h4m
    linarith
  · intro hle
    exact mul_nonneg h4m.le (sub_nonneg.mpr hle)

/-- **Parabolic subdifferential dominance characterization**: for $m > 0$, the parabolic polynomial
`oneConvexParabolaPoly m q (v₁ 0) (v₁ 1) s` is nonnegative if and only if for every point $x$ on
the line $x_1 = m x_0 + q$, the affine minorant anchored at $v_1$ with slope $s$ satisfies
$\langle s, x - v_1 \rangle + v_{1,0} v_{1,1} \le x_0 x_1$. -/
theorem nonneg_oneConvexParabolaPoly_iff_forall_le {m q : ℝ}
    (v₁ s : EuclideanSpace ℝ (Fin 2)) (hm : 0 < m) :
    0 ≤ oneConvexParabolaPoly m q (v₁ 0) (v₁ 1) s ↔
      (∀ x : EuclideanSpace ℝ (Fin 2), x 1 = m * x 0 + q →
        inner ℝ s (x - v₁) + bilinearProd v₁ ≤ bilinearProd x) := by
  rw [nonneg_oneConvexParabolaPoly_iff_le_vertex_conj v₁ s hm]
  constructor
  · intro hconj_le x hx
    rw [inner_fin2, PiLp.sub_apply, PiLp.sub_apply, bilinearProd_apply, bilinearProd_apply]
    have hx_le : x 0 * s 0 + x 1 * s 1 - x 0 * x 1 ≤ bilinearEdgeConjParabolic m q s := by
      rw [bilinearEdgeConjParabolic_eq_sq_add q hm.ne', hx]
      have hdiff : (s 0 + m * s 1 - q) ^ 2 / (4 * m) + q * s 1 -
          (x 0 * s 0 + (m * x 0 + q) * s 1 - x 0 * (m * x 0 + q)) =
          m * (x 0 - (s 0 + m * s 1 - q) / (2 * m)) ^ 2 := by
        field_simp [hm.ne']; ring
      have hsq : 0 ≤ m * (x 0 - (s 0 + m * s 1 - q) / (2 * m)) ^ 2 :=
        mul_nonneg hm.le (sq_nonneg _)
      linarith
    linarith
  · intro hforall
    let t₀ : ℝ := (s 0 + m * s 1 - q) / (2 * m)
    let x₀ : EuclideanSpace ℝ (Fin 2) := pt2 t₀ (m * t₀ + q)
    have hx₀_le := hforall x₀ rfl
    rw [inner_fin2, PiLp.sub_apply, PiLp.sub_apply, bilinearProd_apply, bilinearProd_apply,
      pt2_zero, pt2_one] at hx₀_le
    have hpeak : s 0 * t₀ + s 1 * (m * t₀ + q) - t₀ * (m * t₀ + q) =
        bilinearEdgeConjParabolic m q s := by
      dsimp only [t₀]
      rw [bilinearEdgeConjParabolic_eq_sq_add q hm.ne']
      field_simp [hm.ne']; ring
    linarith

end Papers.arxiv_2609_19343

end
