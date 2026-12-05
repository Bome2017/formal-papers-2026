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

public import Papers.arxiv_2609_19343.BiconjugateExpressions
public import Papers.arxiv_2609_19343.ExamplesAndCounterexamples
public import Papers.arxiv_2609_19343.TriangleConjugates

import Mathlib.Analysis.Convex.Join
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Section 6 Example 2: Hexagonal Domain, Four-Piece Biconjugate, and Seven-Piece Conjugate

Formalizes Example 2 (`\label{ex2}`, Figure `\label{fig:exp2}`, Table 6 `\label{table:fig4}`,
lines 743–787) of Tanmaya Karmarkar and Yves Lucet, *"Computing the convex envelope of bivariate
piecewise linear-quadratic functions in linear time"*, `arXiv:2609.19343v1`
(`biconjugate.tex`):

- **Hexagonal domain and 4-triangle subdivision (`ex2Hexagon`, `ex2Tri1`..`ex2Tri4`)**:
  the hexagon $\mathrm{conv}\{(-5, 5), (-5, 4), (0, -4), (2, 0), (2, 1), (1, 3)\}$ with exact
  polyhedral H-representation (`isConvexPolyhedron_ex2Hexagon`, `ex2Hexagon_eq_convexHull`) and
  four-triangle subdivision (`ex2Hexagon_eq_union`).
- **Four-piece Table 6 biconjugate (`ex2R11`..`ex2R14`, `ex2BiconjugateFun`)**:
  exact equality of `ex2BiconjugateFun` with `ex2R11` on `ex2Tri1`, `ex2R12` on `ex2Tri2`,
  `ex2R13` on `ex2Tri3`, and `ex2R14` on `ex2Tri4` (`ex2BiconjugateFun_eq_pieces`), proving
  `Convex.IsConvexEnvelopeOn ex2Hexagon bilinearProd ex2BiconjugateFun` and the Fenchel biconjugate
  identity `biconjugate_ex2Hexagon_eq`.
- **Seven-piece conjugate (`ex2ConjPiece1`..`ex2ConjPiece7`) and Table 6 errata**:
  full $\mathbb{R}^2$ covering (`ex2ConjPieces_union`), exact closed-form conjugate
  `fenchelConjugate_bilinearProd_ex2Hexagon_on_pieces`, and formal refutation of the sign typo in
  `s₁` (`-20` vs `+20`, line 775) and the coefficient typo in `s₆` (`s₁^2/8` vs `s₁^2/2`, line 780)
  of Table 6.

## Main declarations

- `Papers.arxiv_2609_19343.ex2Hexagon`, `Papers.arxiv_2609_19343.ex2Tri1` ..
  `Papers.arxiv_2609_19343.ex2Tri4`, `Papers.arxiv_2609_19343.ex2Hexagon_eq_convexHull`,
  `Papers.arxiv_2609_19343.ex2Hexagon_eq_union`.
- `Papers.arxiv_2609_19343.ex2R11` .. `Papers.arxiv_2609_19343.ex2R14`,
  `Papers.arxiv_2609_19343.ex2BiconjugateFun`,
  `Papers.arxiv_2609_19343.ex2BiconjugateFun_eq_pieces`,
  `Papers.arxiv_2609_19343.isConvexEnvelopeOn_ex2BiconjugateFun`,
  `Papers.arxiv_2609_19343.biconjugate_ex2Hexagon_eq`.
- `Papers.arxiv_2609_19343.ex2ConjPiece1` .. `Papers.arxiv_2609_19343.ex2ConjPiece7`,
  `Papers.arxiv_2609_19343.ex2Table6S1True`, `Papers.arxiv_2609_19343.ex2Table6S1Printed`,
  `Papers.arxiv_2609_19343.ex2Table6S6True`, `Papers.arxiv_2609_19343.ex2Table6S6Printed`,
  `Papers.arxiv_2609_19343.ex2ConjPieces_union`,
  `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_ex2Hexagon_on_pieces`,
  `Papers.arxiv_2609_19343.ex2Table6_s1_sign_erratum`,
  `Papers.arxiv_2609_19343.ex2Table6_s6_coeff_erratum`.

## Source correspondence

Anchored to Section 6 Example 2 (`\label{ex2}`,
lines 743–787) of `biconjugate.tex` (`arXiv:2609.19343v1`).

## Formalization Notes

- In Table 6 (`\label{table:fig4}`, line 775 of `arXiv:2609.19343v1`), `s₁` is printed as
  $-5 s_1 + 4 s_2 - 20$ instead of $-5 s_1 + 4 s_2 + 20$ (`ex2Table6_s1_sign_erratum`).
- In Table 6 (`\label{table:fig4}`, line 780 of `arXiv:2609.19343v1`), `s₆` is printed with
  $s_2^2 / 8$ instead of $s_2^2 / 2$ (`ex2Table6_s6_coeff_erratum`).
-/

public section

namespace Papers.arxiv_2609_19343

open Set Filter Topology VariationalAnalysis

private noncomputable def affineEx2 (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  a • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).toContinuousAffineMap +
    b • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c

private lemma affineEx2_apply (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    affineEx2 a b c x = a * x 0 + b * x 1 + c := rfl

private lemma convexOn_affineEx2 (a b c : ℝ) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : Convex ℝ S) : ConvexOn ℝ S (fun x ↦ a * x 0 + b * x 1 + c) := by
  refine ⟨hS, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact (show a * (p * x 0 + q * y 0) + b * (p * x 1 + q * y 1) + c =
    p * (a * x 0 + b * x 1 + c) + q * (a * y 0 + b * y 1 + c) by linear_combination -c * hpq).le

private lemma mem_convexHull_triple_ex2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v₁ v₂ v₃ x : E} :
    x ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) ↔
      ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
        w₁ • v₁ + w₂ • v₂ + w₃ • v₃ = x := by
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin]
  constructor
  · rintro ⟨_, rfl, z, ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩, a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
    exact ⟨a₁, b₁ * a₂, b₁ * b₂, ha₁, mul_nonneg hb₁ ha₂, mul_nonneg hb₁ hb₂,
      by linear_combination b₁ * hab₂ + hab₁, by simp only [smul_add, mul_smul, add_assoc]⟩
  · rintro ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    rcases eq_or_lt_of_le (add_nonneg hw₂ hw₃) with h0 | hpos
    · have hw₂0 : w₂ = 0 := le_antisymm (by linarith) hw₂
      have hw₃0 : w₃ = 0 := le_antisymm (by linarith) hw₃
      refine ⟨v₁, rfl, v₂, left_mem_segment ℝ v₂ v₃, 1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
      simp [show w₁ = 1 by linarith, hw₂0, hw₃0]
    · refine ⟨v₁, rfl, (w₂ / (w₂ + w₃)) • v₂ + (w₃ / (w₂ + w₃)) • v₃,
        ⟨w₂ / (w₂ + w₃), w₃ / (w₂ + w₃), div_nonneg hw₂ hpos.le, div_nonneg hw₃ hpos.le,
          by rw [← add_div, div_self hpos.ne'], rfl⟩,
        w₁, w₂ + w₃, hw₁, hpos.le, by linarith, ?_⟩
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne', add_assoc]

private lemma mem_convexHull_triple_ray_ex2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v₁ v₂ v₃ x : E} (hx : x ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E)) :
    x = v₁ ∨ ∃ s a b : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      x = (1 - s) • v₁ + s • (a • v₂ + b • v₃) := by
  rcases mem_convexHull_triple_ex2.mp hx with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
  set s := w₂ + w₃
  by_cases hs0 : s = 0
  · left
    have hw₂0 : w₂ = 0 := le_antisymm (by linarith) hw₂
    have hw₃0 : w₃ = 0 := le_antisymm (by linarith) hw₃
    simp [show w₁ = 1 by linarith, hw₂0, hw₃0]
  · right
    have hs_pos : 0 < s := lt_of_le_of_ne (add_nonneg hw₂ hw₃) (Ne.symm hs0)
    refine ⟨s, w₂ / s, w₃ / s, hs_pos, by linarith, div_nonneg hw₂ hs_pos.le,
      div_nonneg hw₃ hs_pos.le, by rw [← add_div, div_self hs_pos.ne'], ?_⟩
    have hw₁_eq : w₁ = 1 - s := by linarith
    simp only [hw₁_eq, smul_add, smul_smul, mul_div_cancel₀ _ hs_pos.ne', add_assoc]

/-! ### 1. Hexagonal Domain and Triangulation -/

/-- Hexagonal domain $\mathrm{conv}\{(-5, 5), (-5, 4), (0, -4), (2, 0), (2, 1), (1, 3)\}$ of
Example 2 (`\label{ex2}`, lines 743–787). -/
def ex2Hexagon : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -5 ≤ x 0 ∧ -20 ≤ 8 * x 0 + 5 * x 1 ∧ 2 * x 0 - 4 ≤ x 1 ∧
    x 0 ≤ 2 ∧ 2 * x 0 + x 1 ≤ 5 ∧ x 0 + 3 * x 1 ≤ 10}

theorem ex2Hexagon_def : ex2Hexagon = {x : EuclideanSpace ℝ (Fin 2) |
    -5 ≤ x 0 ∧ -20 ≤ 8 * x 0 + 5 * x 1 ∧ 2 * x 0 - 4 ≤ x 1 ∧
    x 0 ≤ 2 ∧ 2 * x 0 + x 1 ≤ 5 ∧ x 0 + 3 * x 1 ≤ 10} := (rfl)

@[simp, grind =] theorem mem_ex2Hexagon_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex2Hexagon ↔ -5 ≤ x 0 ∧ -20 ≤ 8 * x 0 + 5 * x 1 ∧ 2 * x 0 - 4 ≤ x 1 ∧
      x 0 ≤ 2 ∧ 2 * x 0 + x 1 ≤ 5 ∧ x 0 + 3 * x 1 ≤ 10 := Iff.rfl

/-- First triangle $\mathrm{conv}\{(-5, 5), (-5, 4), (0, -4)\}$ of `ex2Hexagon`. -/
def ex2Tri1 : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ ex2Hexagon | 9 * x 0 + 5 * x 1 ≤ -20}

theorem ex2Tri1_def : ex2Tri1 = {x ∈ ex2Hexagon | 9 * x 0 + 5 * x 1 ≤ -20} := (rfl)

@[simp, grind =] theorem mem_ex2Tri1_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex2Tri1 ↔ x ∈ ex2Hexagon ∧ 9 * x 0 + 5 * x 1 ≤ -20 := Iff.rfl

/-- Second triangle $\mathrm{conv}\{(-5, 5), (0, -4), (2, 0)\}$ of `ex2Hexagon`. -/
def ex2Tri2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ ex2Hexagon | -20 ≤ 9 * x 0 + 5 * x 1 ∧ 5 * x 0 + 7 * x 1 ≤ 10}

theorem ex2Tri2_def :
    ex2Tri2 = {x ∈ ex2Hexagon | -20 ≤ 9 * x 0 + 5 * x 1 ∧ 5 * x 0 + 7 * x 1 ≤ 10} := (rfl)

@[simp, grind =] theorem mem_ex2Tri2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex2Tri2 ↔ x ∈ ex2Hexagon ∧ -20 ≤ 9 * x 0 + 5 * x 1 ∧ 5 * x 0 + 7 * x 1 ≤ 10 := Iff.rfl

/-- Third triangle $\mathrm{conv}\{(-5, 5), (2, 0), (2, 1)\}$ of `ex2Hexagon`. -/
def ex2Tri3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ ex2Hexagon | 10 ≤ 5 * x 0 + 7 * x 1 ∧ 4 * x 0 + 7 * x 1 ≤ 15}

theorem ex2Tri3_def :
    ex2Tri3 = {x ∈ ex2Hexagon | 10 ≤ 5 * x 0 + 7 * x 1 ∧ 4 * x 0 + 7 * x 1 ≤ 15} := (rfl)

@[simp, grind =] theorem mem_ex2Tri3_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex2Tri3 ↔ x ∈ ex2Hexagon ∧ 10 ≤ 5 * x 0 + 7 * x 1 ∧ 4 * x 0 + 7 * x 1 ≤ 15 := Iff.rfl

/-- Fourth triangle $\mathrm{conv}\{(-5, 5), (2, 1), (1, 3)\}$ of `ex2Hexagon`. -/
def ex2Tri4 : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ ex2Hexagon | 15 ≤ 4 * x 0 + 7 * x 1}

theorem ex2Tri4_def : ex2Tri4 = {x ∈ ex2Hexagon | 15 ≤ 4 * x 0 + 7 * x 1} := (rfl)

@[simp, grind =] theorem mem_ex2Tri4_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex2Tri4 ↔ x ∈ ex2Hexagon ∧ 15 ≤ 4 * x 0 + 7 * x 1 := Iff.rfl

/-- `ex2Hexagon` is a convex polyhedron in $\mathbb{R}^2$. -/
theorem isConvexPolyhedron_ex2Hexagon : TauCeti.IsConvexPolyhedron ex2Hexagon := by
  let g : Fin 6 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![affineEx2 (-1) 0 (-5), affineEx2 (-8) (-5) (-20), affineEx2 2 (-1) (-4),
      affineEx2 1 0 (-2), affineEx2 2 1 (-5), affineEx2 1 3 (-10)]
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp only [mem_ex2Hexagon_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero,
    and_true, g, Matrix.cons_val_zero, Matrix.cons_val_succ, affineEx2_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩

/-- `ex2Hexagon` is the union of the four triangles `ex2Tri1`, `ex2Tri2`, `ex2Tri3`, `ex2Tri4`. -/
theorem ex2Hexagon_eq_union : ex2Hexagon = ex2Tri1 ∪ ex2Tri2 ∪ ex2Tri3 ∪ ex2Tri4 := by
  ext x; simp only [Set.mem_union, mem_ex2Tri1_iff, mem_ex2Tri2_iff, mem_ex2Tri3_iff,
    mem_ex2Tri4_iff]
  constructor
  · intro hx
    rcases le_total (9 * x 0 + 5 * x 1) (-20) with h1 | h1
    · left; left; left; exact ⟨hx, h1⟩
    · rcases le_total (5 * x 0 + 7 * x 1) 10 with h2 | h2
      · left; left; right; exact ⟨hx, h1, h2⟩
      · rcases le_total (4 * x 0 + 7 * x 1) 15 with h3 | h3
        · left; right; exact ⟨hx, h2, h3⟩
        · right; exact ⟨hx, h3⟩
  · rintro (((h | h) | h) | h) <;> exact h.1

/-- Vertex hull of `ex2Tri1`: $\mathrm{conv}\{(-5, 5), (-5, 4), (0, -4)\}$. -/
theorem ex2Tri1_eq_convexHull : ex2Tri1 =
    convexHull ℝ ({vec2 (-5) 5, vec2 (-5) 4, vec2 0 (-4)} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hpoly : Convex ℝ ex2Tri1 := by
    have h : Convex ℝ (ex2Hexagon ∩ {x | affineEx2 9 5 20 x ≤ 0}) :=
      (isConvexPolyhedron_ex2Hexagon.inter
        (TauCeti.isConvexPolyhedron_setOf_le (affineEx2 9 5 20))).convex
    convert h using 1
    ext x; simp only [Set.mem_inter_iff, mem_ex2Tri1_iff, Set.mem_ofPred_eq, affineEx2_apply]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ hpoly)
  · rcases mem_ex2Tri1_iff.mp hx with ⟨⟨hx0, h1, _, _, _, _⟩, h2⟩
    exact mem_convexHull_triple_ex2.mpr ⟨(8 * x 0 + 5 * x 1 + 20) / 5,
      (-9 * x 0 - 5 * x 1 - 20) / 5, (x 0 + 5) / 5,
      by linarith, by linarith, by linarith, by ring,
      ext_vec2 (by simp only [vec2_smul, vec2_add, vec2_zero]; ring)
        (by simp only [vec2_smul, vec2_add, vec2_one]; ring)⟩
  · rintro x (rfl | rfl | rfl) <;>
      simp only [mem_ex2Tri1_iff, mem_ex2Hexagon_iff, vec2_zero, vec2_one] <;> norm_num

/-- Vertex hull of `ex2Tri2`: $\mathrm{conv}\{(-5, 5), (0, -4), (2, 0)\}$. -/
theorem ex2Tri2_eq_convexHull : ex2Tri2 =
    convexHull ℝ ({vec2 (-5) 5, vec2 0 (-4), vec2 2 0} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hpoly : Convex ℝ ex2Tri2 := by
    have h : Convex ℝ (ex2Hexagon ∩
        ({x | affineEx2 (-9) (-5) (-20) x ≤ 0} ∩ {x | affineEx2 5 7 (-10) x ≤ 0})) :=
      (isConvexPolyhedron_ex2Hexagon.inter
        ((TauCeti.isConvexPolyhedron_setOf_le (affineEx2 (-9) (-5) (-20))).inter
          (TauCeti.isConvexPolyhedron_setOf_le (affineEx2 5 7 (-10))))).convex
    convert h using 1
    ext x; simp only [Set.mem_inter_iff, mem_ex2Tri2_iff, Set.mem_ofPred_eq, affineEx2_apply]
    exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ hpoly)
  · rcases mem_ex2Tri2_iff.mp hx with ⟨⟨_, _, h3, _, _, _⟩, h1, h2⟩
    exact mem_convexHull_triple_ex2.mpr ⟨(-2 * x 0 + x 1 + 4) / 19,
      (-5 * x 0 - 7 * x 1 + 10) / 38, (9 * x 0 + 5 * x 1 + 20) / 38,
      by linarith, by linarith, by linarith, by ring,
      ext_vec2 (by simp only [vec2_smul, vec2_add, vec2_zero]; ring)
        (by simp only [vec2_smul, vec2_add, vec2_one]; ring)⟩
  · rintro x (rfl | rfl | rfl) <;>
      simp only [mem_ex2Tri2_iff, mem_ex2Hexagon_iff, vec2_zero, vec2_one] <;> norm_num

/-- Vertex hull of `ex2Tri3`: $\mathrm{conv}\{(-5, 5), (2, 0), (2, 1)\}$. -/
theorem ex2Tri3_eq_convexHull : ex2Tri3 =
    convexHull ℝ ({vec2 (-5) 5, vec2 2 0, vec2 2 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hpoly : Convex ℝ ex2Tri3 := by
    have h : Convex ℝ (ex2Hexagon ∩
        ({x | affineEx2 (-5) (-7) 10 x ≤ 0} ∩ {x | affineEx2 4 7 (-15) x ≤ 0})) :=
      (isConvexPolyhedron_ex2Hexagon.inter
        ((TauCeti.isConvexPolyhedron_setOf_le (affineEx2 (-5) (-7) 10)).inter
          (TauCeti.isConvexPolyhedron_setOf_le (affineEx2 4 7 (-15))))).convex
    convert h using 1
    ext x; simp only [Set.mem_inter_iff, mem_ex2Tri3_iff, Set.mem_ofPred_eq, affineEx2_apply]
    exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ hpoly)
  · rcases mem_ex2Tri3_iff.mp hx with ⟨⟨_, _, _, h4, _, _⟩, h1, h2⟩
    exact mem_convexHull_triple_ex2.mpr ⟨(2 - x 0) / 7,
      (-4 * x 0 - 7 * x 1 + 15) / 7, (5 * x 0 + 7 * x 1 - 10) / 7,
      by linarith, by linarith, by linarith, by ring,
      ext_vec2 (by simp only [vec2_smul, vec2_add, vec2_zero]; ring)
        (by simp only [vec2_smul, vec2_add, vec2_one]; ring)⟩
  · rintro x (rfl | rfl | rfl) <;>
      simp only [mem_ex2Tri3_iff, mem_ex2Hexagon_iff, vec2_zero, vec2_one] <;> norm_num

/-- Vertex hull of `ex2Tri4`: $\mathrm{conv}\{(-5, 5), (2, 1), (1, 3)\}$. -/
theorem ex2Tri4_eq_convexHull : ex2Tri4 =
    convexHull ℝ ({vec2 (-5) 5, vec2 2 1, vec2 1 3} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hpoly : Convex ℝ ex2Tri4 := by
    have h : Convex ℝ (ex2Hexagon ∩ {x | affineEx2 (-4) (-7) 15 x ≤ 0}) :=
      (isConvexPolyhedron_ex2Hexagon.inter
        (TauCeti.isConvexPolyhedron_setOf_le (affineEx2 (-4) (-7) 15))).convex
    convert h using 1
    ext x; simp only [Set.mem_inter_iff, mem_ex2Tri4_iff, Set.mem_ofPred_eq, affineEx2_apply]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ hpoly)
  · rcases mem_ex2Tri4_iff.mp hx with ⟨⟨_, _, _, _, h5, h6⟩, h1⟩
    exact mem_convexHull_triple_ex2.mpr ⟨(-2 * x 0 - x 1 + 5) / 10,
      (-x 0 - 3 * x 1 + 10) / 5, (4 * x 0 + 7 * x 1 - 15) / 10,
      by linarith, by linarith, by linarith, by ring,
      ext_vec2 (by simp only [vec2_smul, vec2_add, vec2_zero]; ring)
        (by simp only [vec2_smul, vec2_add, vec2_one]; ring)⟩
  · rintro x (rfl | rfl | rfl) <;>
      simp only [mem_ex2Tri4_iff, mem_ex2Hexagon_iff, vec2_zero, vec2_one] <;> norm_num

/-- Vertex hull of `ex2Hexagon` as
$\mathrm{conv}\{(-5, 5), (-5, 4), (0, -4), (2, 0), (2, 1), (1, 3)\}$. -/
theorem ex2Hexagon_eq_convexHull : ex2Hexagon = convexHull ℝ
    ({vec2 (-5) 5, vec2 (-5) 4, vec2 0 (-4), vec2 2 0, vec2 2 1, vec2 1 3} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ isConvexPolyhedron_ex2Hexagon.convex)
  · rw [ex2Hexagon_eq_union, ex2Tri1_eq_convexHull, ex2Tri2_eq_convexHull, ex2Tri3_eq_convexHull,
      ex2Tri4_eq_convexHull]
    refine Set.union_subset (Set.union_subset (Set.union_subset (convexHull_mono ?_)
      (convexHull_mono ?_)) (convexHull_mono ?_)) (convexHull_mono ?_) <;>
      · intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
  · rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [mem_ex2Hexagon_iff, vec2_zero, vec2_one] <;> norm_num

/-! ### 2. Table 6 Biconjugate Pieces (`r₁₁`..`r₁₄`), Envelope, and Biconjugate -/

/-- Table 6 piece $r_{11}(x) = -4 x_0 - 5 x_1 - 20$ (line 771). -/
def ex2R11 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -4 * x 0 - 5 * x 1 - 20

theorem ex2R11_def : ex2R11 = fun x : EuclideanSpace ℝ (Fin 2) ↦ -4 * x 0 - 5 * x 1 - 20 := (rfl)

@[simp, grind =] theorem ex2R11_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex2R11 x = -4 * x 0 - 5 * x 1 - 20 := (rfl)

/-- Table 6 piece $r_{12}(x)$ (line 772): `triangleOneConvexEnv 2 (-4) (vec2 (-5) 5)`. -/
noncomputable def ex2R12 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  triangleOneConvexEnv 2 (-4) (vec2 (-5) 5) x

theorem ex2R12_def :
    ex2R12 = fun x : EuclideanSpace ℝ (Fin 2) ↦ triangleOneConvexEnv 2 (-4) (vec2 (-5) 5) x := (rfl)

@[simp, grind =] theorem ex2R12_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex2R12 x = triangleOneConvexEnv 2 (-4) (vec2 (-5) 5) x := (rfl)

/-- Explicit rational formula for `ex2R12` matching Table 6 line 772 off the singular line
$2 x_0 - x_1 + 15 = 0$. -/
theorem ex2R12_eq_table6 {x : EuclideanSpace ℝ (Fin 2)} (hden : 2 * x 0 - x 1 + 15 ≠ 0) :
    ex2R12 x = (30 * x 0 - 5 * x 1 + 4 * x 0 * x 1 + 10 * x 0 ^ 2 + 5 * x 1 ^ 2 - 100) /
      (2 * x 0 - x 1 + 15) := by
  rw [ex2R12_apply, triangleOneConvexEnv_apply]
  have hd : -2 * x 0 + x 1 - (vec2 (-5) 5) 1 + 2 * (vec2 (-5) 5) 0 = -(2 * x 0 - x 1 + 15) := by
    simp; ring
  rw [hd, ite_eq_right (neg_ne_zero.mpr hden), bilinearRationalRaw_apply]
  simp only [vec2_zero, vec2_one]
  rw [div_eq_div_iff (fun h ↦ hden (by linarith)) hden]
  ring

/-- Table 6 piece $r_{13}(x) = 5 x_0 + 2 x_1 - 10$ (line 773). -/
def ex2R13 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 5 * x 0 + 2 * x 1 - 10

theorem ex2R13_def : ex2R13 = fun x : EuclideanSpace ℝ (Fin 2) ↦ 5 * x 0 + 2 * x 1 - 10 := (rfl)

@[simp, grind =] theorem ex2R13_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex2R13 x = 5 * x 0 + 2 * x 1 - 10 := (rfl)

/-- Table 6 piece $r_{14}(x) = 29 x_0 / 5 + 17 x_1 / 5 - 13$ (line 774). -/
noncomputable def ex2R14 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 29 * x 0 / 5 + 17 * x 1 / 5 - 13

theorem ex2R14_def :
    ex2R14 = fun x : EuclideanSpace ℝ (Fin 2) ↦ 29 * x 0 / 5 + 17 * x 1 / 5 - 13 := (rfl)

@[simp, grind =] theorem ex2R14_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex2R14 x = 29 * x 0 / 5 + 17 * x 1 / 5 - 13 := (rfl)

/-- Four-piece biconjugate function on `ex2Hexagon` (`\label{fig:exp2}[b]`, Table 6). -/
noncomputable def ex2BiconjugateFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (ex2R11 x) (max (ex2R12 x) (max (ex2R13 x) (ex2R14 x)))

theorem ex2BiconjugateFun_def : ex2BiconjugateFun = fun x : EuclideanSpace ℝ (Fin 2) ↦
    max (ex2R11 x) (max (ex2R12 x) (max (ex2R13 x) (ex2R14 x))) := (rfl)

@[simp, grind =] theorem ex2BiconjugateFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex2BiconjugateFun x = max (ex2R11 x) (max (ex2R12 x) (max (ex2R13 x) (ex2R14 x))) := (rfl)

private lemma ex2Hexagon_x1_bounds {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex2Hexagon) :
    -4 ≤ x 1 ∧ x 1 ≤ 5 := by
  rcases mem_ex2Hexagon_iff.mp hx with ⟨hx0_lo, h1, h2, _, _, h6⟩
  refine ⟨?_, by linarith⟩
  rcases le_total (x 0) 0 with hx0 | hx0 <;> linarith

private lemma ex2Hexagon_subset_bigTri : ex2Hexagon ⊆
    convexHull ℝ ({vec2 (-5) 5, vec2 (-5) (-14), vec2 (9 / 2) 5} :
      Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
  have hx1_hi := (ex2Hexagon_x1_bounds hx).2
  rcases mem_ex2Hexagon_iff.mp hx with ⟨hx0_lo, _, h2, _, _, _⟩
  exact mem_convexHull_triple_ex2.mpr ⟨(x 1 - 2 * x 0 + 4) / 19,
    (5 - x 1) / 19, (2 * x 0 + 10) / 19, by linarith, by linarith, by linarith, by ring,
    ext_vec2 (by simp only [vec2_smul, vec2_add, vec2_zero]; ring)
      (by simp only [vec2_smul, vec2_add, vec2_one]; ring)⟩

private lemma ex2_r12_den_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex2Hexagon)
    (hne : x ≠ vec2 (-5) 5) : 0 < 2 * x 0 - x 1 + 15 := by
  rcases mem_ex2Hexagon_iff.mp hx with ⟨hx0_lo, _, _, _, _, h6⟩
  have hx1_hi := (ex2Hexagon_x1_bounds hx).2
  have hnn : 0 ≤ 2 * x 0 - x 1 + 15 := by linarith
  refine lt_of_le_of_ne hnn fun h0 ↦ hne (ext_vec2 (by simp; linarith) (by simp; linarith))

private lemma ex2_r14_le_r12_on_tri2 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex2Tri2) :
    ex2R14 x ≤ ex2R12 x := by
  rw [ex2Tri2_eq_convexHull] at hx
  rcases mem_convexHull_triple_ray_ex2 hx with rfl | ⟨s, a, b, hs_pos, _, ha, hb, hab, rfl⟩
  · simp [ex2R14_apply, ex2R12_apply, triangleOneConvexEnv_apply]; norm_num
  · let z : EuclideanSpace ℝ (Fin 2) := a • vec2 0 (-4) + b • vec2 2 0
    have hz_line : z 1 = 2 * z 0 + (-4) := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
      linear_combination (-4 : ℝ) * hab
    have hz0_nn : 0 ≤ z 0 := by simp [z]; linarith
    have hz0_le2 : z 0 ≤ 2 := by simp [z]; linarith
    have hpoly : ex2R14 z ≤ bilinearProd z := by
      rw [ex2R14_apply, bilinearProd_apply, hz_line]
      have hsq : 0 ≤ 10 * (2 - z 0) ^ 2 + 43 * (2 - z 0) + 7 := by positivity
      linarith
    have h14_aff : ex2R14 ((1 - s) • vec2 (-5) 5 + s • z) =
        (1 - s) * (-25) + s * ex2R14 z := by
      simp only [ex2R14_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
      ring
    have h12_ray : ex2R12 ((1 - s) • vec2 (-5) 5 + s • z) =
        (1 - s) * (-25) + s * bilinearProd z := by
      rw [ex2R12_apply, triangleOneConvexEnv_ray_interp (by simp; norm_num) hz_line,
        bilinearProd_apply, vec2_zero, vec2_one]
      ring
    rw [h14_aff, h12_ray]
    nlinarith

/-- Piecewise evaluation of `ex2BiconjugateFun` on the four triangles `ex2Tri1`..`ex2Tri4`
(Figure `\label{fig:exp2}[b]`, Table 6). -/
theorem ex2BiconjugateFun_eq_pieces (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ ex2Tri1 → ex2BiconjugateFun x = ex2R11 x) ∧
    (x ∈ ex2Tri2 → ex2BiconjugateFun x = ex2R12 x) ∧
    (x ∈ ex2Tri3 → ex2BiconjugateFun x = ex2R13 x) ∧
    (x ∈ ex2Tri4 → ex2BiconjugateFun x = ex2R14 x) := by
  have hr12_r11 : ∀ y ∈ ex2Hexagon,
      (y ∈ ex2Tri1 → ex2R12 y ≤ ex2R11 y) ∧
      (y ∈ ex2Tri2 → ex2R11 y ≤ ex2R12 y) := fun y hy ↦ by
    by_cases hy0 : y = vec2 (-5) 5
    · subst hy0; simp [ex2R11_apply, ex2R12_apply, triangleOneConvexEnv_apply]; norm_num
    · have hdp := ex2_r12_den_pos hy hy0
      rw [ex2R12_eq_table6 hdp.ne', ex2R11_apply]
      have hid : (30 * y 0 - 5 * y 1 + 4 * y 0 * y 1 + 10 * y 0 ^ 2 + 5 * y 1 ^ 2 - 100) -
          (2 * y 0 - y 1 + 15) * (-4 * y 0 - 5 * y 1 - 20) =
          2 * (y 0 + 5) * (9 * y 0 + 5 * y 1 + 20) := by ring
      rcases mem_ex2Hexagon_iff.mp hy with ⟨hy0_lo, _, _, _, _, _⟩
      constructor
      · intro hy1
        have hle := (mem_ex2Tri1_iff.mp hy1).2
        have hnp : 2 * (y 0 + 5) * (9 * y 0 + 5 * y 1 + 20) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        rw [div_le_iff₀ hdp]; linarith
      · intro hy2
        have hge := (mem_ex2Tri2_iff.mp hy2).2.1
        have hnn : 0 ≤ 2 * (y 0 + 5) * (9 * y 0 + 5 * y 1 + 20) :=
          mul_nonneg (by linarith) (by linarith)
        rw [le_div_iff₀ hdp]; linarith
  have hr12_r13 : ∀ y ∈ ex2Hexagon,
      (5 * y 0 + 7 * y 1 ≤ 10 → ex2R13 y ≤ ex2R12 y) ∧
      (10 ≤ 5 * y 0 + 7 * y 1 → ex2R12 y ≤ ex2R13 y) := fun y hy ↦ by
    by_cases hy0 : y = vec2 (-5) 5
    · subst hy0; simp [ex2R13_apply, ex2R12_apply, triangleOneConvexEnv_apply]; norm_num
    · have hdp := ex2_r12_den_pos hy hy0
      rw [ex2R12_eq_table6 hdp.ne', ex2R13_apply]
      have hid : (30 * y 0 - 5 * y 1 + 4 * y 0 * y 1 + 10 * y 0 ^ 2 + 5 * y 1 ^ 2 - 100) -
          (2 * y 0 - y 1 + 15) * (5 * y 0 + 2 * y 1 - 10) =
          (y 1 - 5) * (5 * y 0 + 7 * y 1 - 10) := by ring
      have hy1_hi := (ex2Hexagon_x1_bounds hy).2
      constructor
      · intro hle
        have hnn : 0 ≤ (y 1 - 5) * (5 * y 0 + 7 * y 1 - 10) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        rw [le_div_iff₀ hdp]; linarith
      · intro hge
        have hnp : (y 1 - 5) * (5 * y 0 + 7 * y 1 - 10) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        rw [div_le_iff₀ hdp]; linarith
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h12 := (hr12_r11 x hx.1).1 hx
    have hx' := hx; rw [ex2Tri1_eq_convexHull, mem_convexHull_triple_ex2] at hx'
    rcases hx' with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    rw [ex2BiconjugateFun_apply]; apply max_eq_left
    refine max_le h12 (max_le ?_ ?_)
    · simp only [ex2R13_apply, ex2R11_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vec2_zero, vec2_one]
      linarith
    · simp only [ex2R14_apply, ex2R11_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vec2_zero, vec2_one]
      linarith
  · have h11 := (hr12_r11 x hx.1).2 hx
    have h13 := (hr12_r13 x hx.1).1 hx.2.2
    have h14 := ex2_r14_le_r12_on_tri2 hx
    rw [ex2BiconjugateFun_apply]
    exact le_antisymm (max_le h11 (max_le le_rfl (max_le h13 h14)))
      ((le_max_left _ _).trans (le_max_right _ _))
  · have h12 := (hr12_r13 x hx.1).2 hx.2.1
    have hx' := hx; rw [ex2Tri3_eq_convexHull, mem_convexHull_triple_ex2] at hx'
    rcases hx' with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    have h11 : ex2R11 (w₁ • vec2 (-5) 5 + w₂ • vec2 2 0 + w₃ • vec2 2 1) ≤
        ex2R13 (w₁ • vec2 (-5) 5 + w₂ • vec2 2 0 + w₃ • vec2 2 1) := by
      simp only [ex2R11_apply, ex2R13_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vec2_zero, vec2_one]
      linarith
    have h14 : ex2R14 (w₁ • vec2 (-5) 5 + w₂ • vec2 2 0 + w₃ • vec2 2 1) ≤
        ex2R13 (w₁ • vec2 (-5) 5 + w₂ • vec2 2 0 + w₃ • vec2 2 1) := by
      simp only [ex2R14_apply, ex2R13_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vec2_zero, vec2_one]
      linarith
    rw [ex2BiconjugateFun_apply]
    exact le_antisymm (max_le h11 (max_le h12 (max_le le_rfl h14)))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have h57 : 10 ≤ 5 * x 0 + 7 * x 1 := by
      rcases mem_ex2Hexagon_iff.mp hx.1 with ⟨hx0_lo, _, _, hx0_hi, _, _⟩
      linarith [hx.2]
    have h12_13 := (hr12_r13 x hx.1).2 h57
    have hx' := hx; rw [ex2Tri4_eq_convexHull, mem_convexHull_triple_ex2] at hx'
    rcases hx' with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    have h11 : ex2R11 (w₁ • vec2 (-5) 5 + w₂ • vec2 2 1 + w₃ • vec2 1 3) ≤
        ex2R14 (w₁ • vec2 (-5) 5 + w₂ • vec2 2 1 + w₃ • vec2 1 3) := by
      simp only [ex2R11_apply, ex2R14_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vec2_zero, vec2_one]
      linarith
    have h13 : ex2R13 (w₁ • vec2 (-5) 5 + w₂ • vec2 2 1 + w₃ • vec2 1 3) ≤
        ex2R14 (w₁ • vec2 (-5) 5 + w₂ • vec2 2 1 + w₃ • vec2 1 3) := by
      simp only [ex2R13_apply, ex2R14_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vec2_zero, vec2_one]
      linarith
    rw [ex2BiconjugateFun_apply]
    exact le_antisymm (max_le h11 (max_le (h12_13.trans h13) (max_le h13 le_rfl)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- **Convex envelope of `bilinearProd` on `ex2Hexagon`**:
`ex2BiconjugateFun` is the exact convex envelope of `bilinearProd` on `ex2Hexagon`. -/
theorem isConvexEnvelopeOn_ex2BiconjugateFun :
    Convex.IsConvexEnvelopeOn ex2Hexagon bilinearProd ex2BiconjugateFun := by
  have henv_big := isConvexEnvelopeOn_triangleOneConvexEnv (m := 2) (q := -4)
    (v₁ := vec2 (-5) 5) (v₂ := vec2 (-5) (-14)) (v₃ := vec2 (9 / 2) 5) (by norm_num)
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)
  have hconv_hex : Convex ℝ ex2Hexagon := isConvexPolyhedron_ex2Hexagon.convex
  have h12_conv : ConvexOn ℝ ex2Hexagon ex2R12 :=
    (henv_big.convexOn.subset ex2Hexagon_subset_bigTri hconv_hex).congr fun _ _ ↦ rfl
  have hconv : ConvexOn ℝ ex2Hexagon ex2BiconjugateFun :=
    ((convexOn_affineEx2 (-4) (-5) (-20) hconv_hex |>.congr fun x _ ↦ by
        rw [ex2R11_apply]; ring).sup
      (h12_conv.sup ((convexOn_affineEx2 5 2 (-10) hconv_hex |>.congr fun x _ ↦ by
        rw [ex2R13_apply]; ring).sup (convexOn_affineEx2 (29 / 5) (17 / 5) (-13) hconv_hex |>.congr
        fun x _ ↦ by rw [ex2R14_apply]; ring)))).congr fun x _ ↦ rfl
  refine ⟨⟨hconv, fun x hx ↦ ?_⟩, fun h hh x hx ↦ ?_⟩
  · have h11 : ex2R11 x ≤ bilinearProd x := by
      have hx1_lo := (ex2Hexagon_x1_bounds hx).1
      have hx0_lo := (mem_ex2Hexagon_iff.mp hx).1
      rw [ex2R11_apply, bilinearProd_apply]
      nlinarith [mul_nonneg (by linarith : 0 ≤ x 0 + 5) (by linarith : 0 ≤ x 1 + 4)]
    have h12 : ex2R12 x ≤ bilinearProd x := henv_big.le_of_mem (ex2Hexagon_subset_bigTri hx)
    have h13 : ex2R13 x ≤ bilinearProd x := by
      have hx1_hi := (ex2Hexagon_x1_bounds hx).2
      have hx0_hi := (mem_ex2Hexagon_iff.mp hx).2.2.2.1
      rw [ex2R13_apply, bilinearProd_apply]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - x 0) (by linarith : 0 ≤ 5 - x 1)]
    have h14 : ex2R14 x ≤ bilinearProd x := by
      rw [ex2Hexagon_eq_union] at hx
      rcases hx with ((h1 | h2) | h3) | h4
      · have heq := (ex2BiconjugateFun_eq_pieces x).1 h1
        rw [ex2BiconjugateFun_apply] at heq
        calc ex2R14 x ≤ max (ex2R11 x) (max (ex2R12 x) (max (ex2R13 x) (ex2R14 x))) :=
              (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          _ = ex2R11 x := heq
          _ ≤ bilinearProd x := h11
      · exact (ex2_r14_le_r12_on_tri2 h2).trans h12
      · have heq := (ex2BiconjugateFun_eq_pieces x).2.2.1 h3
        rw [ex2BiconjugateFun_apply] at heq
        calc ex2R14 x ≤ max (ex2R11 x) (max (ex2R12 x) (max (ex2R13 x) (ex2R14 x))) :=
              (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          _ = ex2R13 x := heq
          _ ≤ bilinearProd x := h13
      · rw [ex2Tri4_eq_convexHull, mem_convexHull_triple_ex2] at h4
        rcases h4 with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
        have h14_val : ex2R14 (w₁ • vec2 (-5) 5 + w₂ • vec2 2 1 + w₃ • vec2 1 3) =
            w₁ * (-25) + w₂ * 2 + w₃ * 3 := by
          simp only [ex2R14_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero,
            vec2_one]
          linarith
        rw [h14_val, bilinearProd_apply]
        have hw3' : w₃ = 1 - w₁ - w₂ := by linarith
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
        rw [hw3']
        nlinarith [mul_nonneg hw₁ hw₂, mul_nonneg hw₂ hw₃, mul_nonneg hw₁ hw₃,
          show (w₁ * -5 + w₂ * 2 + (1 - w₁ - w₂) * 1) * (w₁ * 5 + w₂ * 1 + (1 - w₁ - w₂) * 3) -
            (w₁ * -25 + w₂ * 2 + (1 - w₁ - w₂) * 3) =
            28 * w₁ * w₂ + 12 * w₁ * (1 - w₁ - w₂) + 2 * w₂ * (1 - w₁ - w₂) by ring]
    exact max_le h11 (max_le h12 (max_le h13 h14))
  · rw [ex2Hexagon_eq_union] at hx
    rcases hx with ((h1 | h2) | h3) | h4
    · rw [(ex2BiconjugateFun_eq_pieces x).1 h1]
      have hsub1 : ex2Tri1 ⊆ ex2Hexagon := fun _ hz ↦ hz.1
      have haff1 : ex2R11 = triangleNoConvexEnv (vec2 (-5) 5) (vec2 (-5) 4) (vec2 0 (-4)) := by
        ext y; rw [ex2R11_apply, triangleNoConvexEnv_apply, triangleAffineA_apply,
          triangleAffineB_apply, triangleAffineC_apply, triangleDet_apply]
        simp only [vec2_zero, vec2_one]; ring
      rw [haff1]
      have henv1 := isConvexEnvelopeOn_triangleNoConvexEnv
        (v₁ := vec2 (-5) 5) (v₂ := vec2 (-5) 4) (v₃ := vec2 0 (-4))
        (by rw [triangleDet_apply]; norm_num) (by simp) (by simp; norm_num) (by simp; norm_num)
      exact henv1.le_of_isConvexMinorantOn (ex2Tri1_eq_convexHull ▸
        hh.mono_set hsub1 (ex2Tri1_eq_convexHull ▸ convex_convexHull ℝ _))
        (ex2Tri1_eq_convexHull ▸ h1)
    · rw [(ex2BiconjugateFun_eq_pieces x).2.1 h2]
      have hsub2 : ex2Tri2 ⊆ ex2Hexagon := fun _ hz ↦ hz.1
      have henv2 := isConvexEnvelopeOn_triangleOneConvexEnv (m := 2) (q := -4)
        (v₁ := vec2 (-5) 5) (v₂ := vec2 0 (-4)) (v₃ := vec2 2 0) (by norm_num)
        (by simp) (by simp; norm_num) (by simp; norm_num)
        (by simp; norm_num) (by simp; norm_num)
      exact henv2.le_of_isConvexMinorantOn (ex2Tri2_eq_convexHull ▸
        hh.mono_set hsub2 (ex2Tri2_eq_convexHull ▸ convex_convexHull ℝ _))
        (ex2Tri2_eq_convexHull ▸ h2)
    · rw [(ex2BiconjugateFun_eq_pieces x).2.2.1 h3]
      have hsub3 : ex2Tri3 ⊆ ex2Hexagon := fun _ hz ↦ hz.1
      have haff3 : ex2R13 = triangleNoConvexEnv (vec2 (-5) 5) (vec2 2 0) (vec2 2 1) := by
        ext y; rw [ex2R13_apply, triangleNoConvexEnv_apply, triangleAffineA_apply,
          triangleAffineB_apply, triangleAffineC_apply, triangleDet_apply]
        simp only [vec2_zero, vec2_one]; ring
      rw [haff3]
      have henv3 := isConvexEnvelopeOn_triangleNoConvexEnv
        (v₁ := vec2 (-5) 5) (v₂ := vec2 2 0) (v₃ := vec2 2 1)
        (by rw [triangleDet_apply]; norm_num) (by simp; norm_num) (by simp) (by simp; norm_num)
      exact henv3.le_of_isConvexMinorantOn (ex2Tri3_eq_convexHull ▸
        hh.mono_set hsub3 (ex2Tri3_eq_convexHull ▸ convex_convexHull ℝ _))
        (ex2Tri3_eq_convexHull ▸ h3)
    · rw [(ex2BiconjugateFun_eq_pieces x).2.2.2 h4]
      have hsub4 : ex2Tri4 ⊆ ex2Hexagon := fun _ hz ↦ hz.1
      have haff4 : ex2R14 = triangleNoConvexEnv (vec2 (-5) 5) (vec2 2 1) (vec2 1 3) := by
        ext y; rw [ex2R14_apply, triangleNoConvexEnv_apply, triangleAffineA_apply,
          triangleAffineB_apply, triangleAffineC_apply, triangleDet_apply]
        simp only [vec2_zero, vec2_one]; ring
      rw [haff4]
      have henv4 := isConvexEnvelopeOn_triangleNoConvexEnv
        (v₁ := vec2 (-5) 5) (v₂ := vec2 2 1) (v₃ := vec2 1 3)
        (by rw [triangleDet_apply]; norm_num) (by simp; norm_num) (by simp; norm_num)
        (by simp; norm_num)
      exact henv4.le_of_isConvexMinorantOn (ex2Tri4_eq_convexHull ▸
        hh.mono_set hsub4 (ex2Tri4_eq_convexHull ▸ convex_convexHull ℝ _))
        (ex2Tri4_eq_convexHull ▸ h4)

private lemma continuousOn_ex2Hexagon_ex2BiconjugateFun :
    ContinuousOn ex2BiconjugateFun ex2Hexagon := by
  have hc1 : ContinuousOn ex2R11 ex2Hexagon :=
    ((continuous_const.mul continuous_eval_zero).sub
      (continuous_const.mul continuous_eval_one) |>.sub continuous_const).continuousOn
  have hc3 : ContinuousOn ex2R13 ex2Hexagon :=
    ((continuous_const.mul continuous_eval_zero).add
      (continuous_const.mul continuous_eval_one) |>.sub continuous_const).continuousOn
  have hc4 : ContinuousOn ex2R14 ex2Hexagon :=
    (((continuous_const.mul continuous_eval_zero).div_const _).add
      ((continuous_const.mul continuous_eval_one).div_const _) |>.sub continuous_const).continuousOn
  have hc2 : ContinuousOn ex2R12 ex2Hexagon := fun x hx ↦ by
    by_cases hx0 : x = vec2 (-5) 5
    · rw [hx0, ContinuousWithinAt]
      have htend := tendsto_triangleOneConvexEnv_vertex
        (m := 2) (q := -4) (v₁ := vec2 (-5) 5) (v₂ := vec2 (-5) (-14)) (v₃ := vec2 (9 / 2) 5)
        (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
      have hval : ex2R12 (vec2 (-5) 5) = (vec2 (-5) 5) 0 * (vec2 (-5) 5) 1 := by
        simp [ex2R12_apply, triangleOneConvexEnv_apply]
      rw [hval]
      exact htend.mono_left (nhdsWithin_mono _ ex2Hexagon_subset_bigTri)
    · have hden_x := (ex2_r12_den_pos hx hx0).ne'
      have hden_c : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0 - y 1 + 15) :=
        ((continuous_const.mul continuous_eval_zero).sub continuous_eval_one).add continuous_const
      have hrat_c : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (30 * y 0 - 5 * y 1 + 4 * y 0 * y 1 + 10 * y 0 ^ 2 + 5 * y 1 ^ 2 - 100) /
              (2 * y 0 - y 1 + 15)) x := by
        refine ContinuousAt.div ?_ hden_c.continuousAt hden_x
        fun_prop
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (30 * y 0 - 5 * y 1 + 4 * y 0 * y 1 + 10 * y 0 ^ 2 + 5 * y 1 ^ 2 - 100) /
            (2 * y 0 - y 1 + 15)) =ᶠ[𝓝 x] ex2R12 :=
        (hden_c.continuousAt.eventually_ne hden_x).mono fun y hy ↦ by
          rw [ex2R12_apply, triangleOneConvexEnv_apply]
          have hd : -2 * y 0 + y 1 - (vec2 (-5) 5) 1 + 2 * (vec2 (-5) 5) 0 =
              -(2 * y 0 - y 1 + 15) := by simp; ring
          rw [hd, ite_eq_right (neg_ne_zero.mpr hy), bilinearRationalRaw_apply]
          simp only [vec2_zero, vec2_one]
          rw [div_eq_div_iff hy (fun h ↦ hy (by linarith))]
          ring
      exact (hrat_c.congr_of_eventuallyEq heq.symm).continuousWithinAt
  exact hc1.sup (hc2.sup (hc3.sup hc4))

/-- **Extended-real Fenchel biconjugate identity on `ex2Hexagon`** (`\label{ex2}`,
Figure `\label{fig:exp2}[b]`, lines 745–787):
`((bilinearProd + charIndicator ex2Hexagon)**) x =
(ex2BiconjugateFun x : EReal) + charIndicator ex2Hexagon x`. -/
theorem biconjugate_ex2Hexagon_eq (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (bilinearProd z : EReal) + charIndicator ex2Hexagon z)) x =
      (ex2BiconjugateFun x : EReal) + charIndicator ex2Hexagon x := by
  let B := innerₗ (EuclideanSpace ℝ (Fin 2))
  let F : EuclideanSpace ℝ (Fin 2) → EReal :=
    fun z ↦ (bilinearProd z : EReal) + charIndicator ex2Hexagon z
  let G : EuclideanSpace ℝ (Fin 2) → EReal :=
    fun z ↦ (ex2BiconjugateFun z : EReal) + charIndicator ex2Hexagon z
  have henv := isConvexEnvelopeOn_ex2BiconjugateFun
  have hGF : G ≤ F := fun z ↦ by
    by_cases hz : z ∈ ex2Hexagon
    · simp only [G, F, charIndicator_of_mem hz, add_zero, EReal.coe_le_coe_iff]
      exact henv.le_of_mem hz
    · simp only [G, F, charIndicator_of_notMem hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        le_refl]
  have hG_bot : ∀ z, G z ≠ ⊥ := fun z ↦ by
    by_cases hz : z ∈ ex2Hexagon <;> simp [G, hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  have hG_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | G p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    have hpS : p.1 ∈ ex2Hexagon := by
      by_contra hnot
      simp only [G, charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        top_le_iff] at hp
      exact EReal.coe_ne_top p.2 hp
    have hqS : q.1 ∈ ex2Hexagon := by
      by_contra hnot
      simp only [G, charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        top_le_iff] at hq
      exact EReal.coe_ne_top q.2 hq
    have hp_le : ex2BiconjugateFun p.1 ≤ p.2 := by
      simpa only [G, charIndicator_of_mem hpS, add_zero, EReal.coe_le_coe_iff] using hp
    have hq_le : ex2BiconjugateFun q.1 ≤ q.2 := by
      simpa only [G, charIndicator_of_mem hqS, add_zero, EReal.coe_le_coe_iff] using hq
    have habS : a • p.1 + b • q.1 ∈ ex2Hexagon := henv.convexOn.1 hpS hqS ha hb hab
    have hjensen := henv.convexOn.2 hpS hqS ha hb hab
    dsimp only [smul_eq_mul] at hjensen; dsimp only [G]
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, charIndicator_of_mem habS, add_zero,
      Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul, EReal.coe_le_coe_iff]
    exact hjensen.trans (add_le_add (mul_le_mul_of_nonneg_left hp_le ha)
      (mul_le_mul_of_nonneg_left hq_le hb))
  have hG_lsc : LowerSemicontinuous G := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro t
    induction t with
    | bot => convert isClosed_empty using 1; ext z; simp [hG_bot z]
    | top => convert isClosed_univ using 1; ext z; simp
    | coe r =>
      have hset : G ⁻¹' Set.Iic (r : EReal) = {z ∈ ex2Hexagon | ex2BiconjugateFun z ≤ r} := by
        ext z
        by_cases hz : z ∈ ex2Hexagon
        · simp only [G, Set.mem_preimage, Set.mem_Iic, Set.mem_sep_iff, charIndicator_of_mem hz,
            add_zero, EReal.coe_le_coe_iff, hz, true_and]
        · simp only [G, Set.mem_preimage, Set.mem_Iic, Set.mem_sep_iff,
            charIndicator_of_notMem hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff,
            EReal.coe_ne_top, hz, false_and]
      rw [hset]
      refine isClosed_of_closure_subset fun z hz ↦ ?_
      have hzS : z ∈ ex2Hexagon :=
        closure_minimal (Set.sep_subset _ _) isConvexPolyhedron_ex2Hexagon.isClosed hz
      have hne : (𝓝[{w ∈ ex2Hexagon | ex2BiconjugateFun w ≤ r}] z).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hz
      exact ⟨hzS, le_of_tendsto ((continuousOn_ex2Hexagon_ex2BiconjugateFun z hzS).mono_left
        (nhdsWithin_mono z (Set.sep_subset _ _)))
        (eventually_nhdsWithin_of_forall fun _ hw ↦ hw.2)⟩
  have hG_biconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hG_epi hG_lsc hG_bot
  refine le_antisymm ?_ ((congrFun hG_biconj x).symm.trans_le
    (TauCeti.fenchelConjugate_antitone B (TauCeti.fenchelConjugate_antitone B hGF) x))
  by_cases hxS : x ∈ ex2Hexagon
  · rw [charIndicator_of_mem hxS, add_zero, TauCeti.fenchelConjugate_apply]
    refine iSup_le fun y ↦ ?_
    have hFx_ne_top : F x ≠ ⊤ := by
      simp only [F, charIndicator_of_mem hxS, add_zero, ne_eq, EReal.coe_ne_top,
        not_false_eq_true]
    have hFy_ne_bot := TauCeti.fenchelConjugate_ne_bot B hFx_ne_top y
    rcases eq_or_ne (TauCeti.fenchelConjugate B F y) ⊤ with htop | hntop
    · rw [htop, EReal.sub_top]; exact bot_le
    · set r : ℝ := (TauCeti.fenchelConjugate B F y).toReal
      have hr : TauCeti.fenchelConjugate B F y = (r : EReal) :=
        (EReal.coe_toReal hntop hFy_ne_bot).symm
      rw [hr, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hminor : Convex.IsConvexMinorantOn ex2Hexagon bilinearProd (fun z ↦ B z y - r) := by
        rw [Convex.isConvexMinorantOn_def]
        refine ⟨(convexOn_affineEx2 (y 0) (y 1) (-r) henv.convexOn.1).congr fun z _ ↦ ?_,
          fun z hz ↦ ?_⟩
        · dsimp only [B]; rw [innerₗ_apply_apply, inner_vec2]; ring
        · have hsub := TauCeti.sub_le_fenchelConjugate B F z y
          simp only [F, charIndicator_of_mem hz, add_zero, hr, ← EReal.coe_sub,
            EReal.coe_le_coe_iff] at hsub
          linarith
      have hxy : B y x = B x y := by
        dsimp only [B]; rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_comm]
      rw [hxy]; exact henv.le_of_isConvexMinorantOn hminor hxS
  · rw [charIndicator_of_notMem hxS, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-! ### 3. Seven-Piece Dual Conjugate and Table 6 Errata (`\label{fig:exp2}[a]`, lines 775–781) -/

/-- Corrected Table 6 expression `s₁`: $-5 s_0 + 4 s_1 + 20$ (vs. $-20$ printed in line 775). -/
def ex2Table6S1True (s : EuclideanSpace ℝ (Fin 2)) : ℝ := -5 * s 0 + 4 * s 1 + 20

theorem ex2Table6S1True_def :
    ex2Table6S1True = fun s : EuclideanSpace ℝ (Fin 2) ↦ -5 * s 0 + 4 * s 1 + 20 := (rfl)

@[simp, grind =] theorem ex2Table6S1True_apply (s : EuclideanSpace ℝ (Fin 2)) :
    ex2Table6S1True s = -5 * s 0 + 4 * s 1 + 20 := (rfl)

/-- Printed Table 6 expression `s₁` (line 775): $-5 s_0 + 4 s_1 - 20$. -/
def ex2Table6S1Printed (s : EuclideanSpace ℝ (Fin 2)) : ℝ := -5 * s 0 + 4 * s 1 - 20

theorem ex2Table6S1Printed_def :
    ex2Table6S1Printed = fun s : EuclideanSpace ℝ (Fin 2) ↦ -5 * s 0 + 4 * s 1 - 20 := (rfl)

@[simp, grind =] theorem ex2Table6S1Printed_apply (s : EuclideanSpace ℝ (Fin 2)) :
    ex2Table6S1Printed s = -5 * s 0 + 4 * s 1 - 20 := (rfl)

/-- Table 6 expression `s₂` (line 776): $-5 s_0 + 5 s_1 + 25$. -/
def ex2Table6S2 (s : EuclideanSpace ℝ (Fin 2)) : ℝ := -5 * s 0 + 5 * s 1 + 25

theorem ex2Table6S2_def :
    ex2Table6S2 = fun s : EuclideanSpace ℝ (Fin 2) ↦ -5 * s 0 + 5 * s 1 + 25 := (rfl)

@[simp, grind =] theorem ex2Table6S2_apply (s : EuclideanSpace ℝ (Fin 2)) :
    ex2Table6S2 s = -5 * s 0 + 5 * s 1 + 25 := (rfl)

/-- Table 6 expression `s₃` (line 777): $s_0 + 3 s_1 - 3$. -/
def ex2Table6S3 (s : EuclideanSpace ℝ (Fin 2)) : ℝ := s 0 + 3 * s 1 - 3

theorem ex2Table6S3_def :
    ex2Table6S3 = fun s : EuclideanSpace ℝ (Fin 2) ↦ s 0 + 3 * s 1 - 3 := (rfl)

@[simp, grind =] theorem ex2Table6S3_apply (s : EuclideanSpace ℝ (Fin 2)) :
    ex2Table6S3 s = s 0 + 3 * s 1 - 3 := (rfl)

/-- Table 6 expression `s₄` (line 778): $2 s_0 + s_1 - 2$. -/
def ex2Table6S4 (s : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * s 0 + s 1 - 2

theorem ex2Table6S4_def :
    ex2Table6S4 = fun s : EuclideanSpace ℝ (Fin 2) ↦ 2 * s 0 + s 1 - 2 := (rfl)

@[simp, grind =] theorem ex2Table6S4_apply (s : EuclideanSpace ℝ (Fin 2)) :
    ex2Table6S4 s = 2 * s 0 + s 1 - 2 := (rfl)

/-- Table 6 expression `s₅` (line 779): $2 s_0$. -/
def ex2Table6S5 (s : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * s 0

theorem ex2Table6S5_def : ex2Table6S5 = fun s : EuclideanSpace ℝ (Fin 2) ↦ 2 * s 0 := (rfl)

@[simp, grind =] theorem ex2Table6S5_apply (s : EuclideanSpace ℝ (Fin 2)) :
    ex2Table6S5 s = 2 * s 0 := (rfl)

/-- Corrected Table 6 expression `s₆` (vs. $s_1^2/8$ printed in line 780):
`bilinearEdgeConjParabolic 2 (-4) s = s₀²/8 + s₀ s₁/2 + s₁²/2 + s₀ - 2 s₁ + 2`. -/
noncomputable def ex2Table6S6True (s : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bilinearEdgeConjParabolic 2 (-4) s

theorem ex2Table6S6True_def :
    ex2Table6S6True = fun s : EuclideanSpace ℝ (Fin 2) ↦ bilinearEdgeConjParabolic 2 (-4) s := (rfl)

@[simp, grind =] theorem ex2Table6S6True_apply (s : EuclideanSpace ℝ (Fin 2)) :
    ex2Table6S6True s = bilinearEdgeConjParabolic 2 (-4) s := (rfl)

/-- Coordinate expansion of `ex2Table6S6True` showing the $s_1^2 / 2$ term. -/
theorem ex2Table6S6True_eq (s : EuclideanSpace ℝ (Fin 2)) :
    ex2Table6S6True s = s 0 ^ 2 / 8 + s 0 * s 1 / 2 + s 1 ^ 2 / 2 + s 0 - 2 * s 1 + 2 := by
  rw [ex2Table6S6True_apply, bilinearEdgeConjParabolic_apply]; ring

/-- Printed Table 6 expression `s₆` (line 780):
$s_0^2/8 + s_0 s_1/2 + s_0 + s_1^2/8 - 2 s_1 + 2$. -/
noncomputable def ex2Table6S6Printed (s : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  s 0 ^ 2 / 8 + s 0 * s 1 / 2 + s 0 + s 1 ^ 2 / 8 - 2 * s 1 + 2

theorem ex2Table6S6Printed_def : ex2Table6S6Printed = fun s : EuclideanSpace ℝ (Fin 2) ↦
    s 0 ^ 2 / 8 + s 0 * s 1 / 2 + s 0 + s 1 ^ 2 / 8 - 2 * s 1 + 2 := (rfl)

@[simp, grind =] theorem ex2Table6S6Printed_apply (s : EuclideanSpace ℝ (Fin 2)) :
    ex2Table6S6Printed s = s 0 ^ 2 / 8 + s 0 * s 1 / 2 + s 0 + s 1 ^ 2 / 8 - 2 * s 1 + 2 := (rfl)

/-- Table 6 expression `s₇` (line 781): $-4 s_1$. -/
def ex2Table6S7 (s : EuclideanSpace ℝ (Fin 2)) : ℝ := -4 * s 1

theorem ex2Table6S7_def : ex2Table6S7 = fun s : EuclideanSpace ℝ (Fin 2) ↦ -4 * s 1 := (rfl)

@[simp, grind =] theorem ex2Table6S7_apply (s : EuclideanSpace ℝ (Fin 2)) :
    ex2Table6S7 s = -4 * s 1 := (rfl)

/-- Dual Piece 1 of Example 2 (`ex2Table6S1True`):
$\{s \mid s_1 \le -5 \land 5 s_0 - 8 s_1 \le 20\}$. -/
def ex2ConjPiece1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | s 1 ≤ -5 ∧ 5 * s 0 - 8 * s 1 ≤ 20}

theorem ex2ConjPiece1_def :
    ex2ConjPiece1 = {s : EuclideanSpace ℝ (Fin 2) | s 1 ≤ -5 ∧ 5 * s 0 - 8 * s 1 ≤ 20} := (rfl)

@[simp, grind =] theorem mem_ex2ConjPiece1_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex2ConjPiece1 ↔ s 1 ≤ -5 ∧ 5 * s 0 - 8 * s 1 ≤ 20 := Iff.rfl

/-- Dual Piece 2 of Example 2 (`ex2Table6S2`). -/
def ex2ConjPiece2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | -5 ≤ s 1 ∧ 3 * s 0 - s 1 ≤ 14 ∧ 7 * s 0 - 4 * s 1 ≤ 27 ∧
    7 * s 0 - 5 * s 1 ≤ 25 ∧ 5 * s 0 - 9 * s 1 ≤ 25 ∧
    (-4 ≤ s 0 + 2 * s 1 → s 0 + 2 * s 1 ≤ 4 → 0 ≤ oneConvexParabolaPoly 2 (-4) (-5) 5 s)}

theorem ex2ConjPiece2_def : ex2ConjPiece2 = {s : EuclideanSpace ℝ (Fin 2) |
    -5 ≤ s 1 ∧ 3 * s 0 - s 1 ≤ 14 ∧ 7 * s 0 - 4 * s 1 ≤ 27 ∧
    7 * s 0 - 5 * s 1 ≤ 25 ∧ 5 * s 0 - 9 * s 1 ≤ 25 ∧
    (-4 ≤ s 0 + 2 * s 1 → s 0 + 2 * s 1 ≤ 4 → 0 ≤ oneConvexParabolaPoly 2 (-4) (-5) 5 s)} :=
  (rfl)

@[simp, grind =] theorem mem_ex2ConjPiece2_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex2ConjPiece2 ↔ -5 ≤ s 1 ∧ 3 * s 0 - s 1 ≤ 14 ∧ 7 * s 0 - 4 * s 1 ≤ 27 ∧
      7 * s 0 - 5 * s 1 ≤ 25 ∧ 5 * s 0 - 9 * s 1 ≤ 25 ∧
      (-4 ≤ s 0 + 2 * s 1 → s 0 + 2 * s 1 ≤ 4 → 0 ≤ oneConvexParabolaPoly 2 (-4) (-5) 5 s) :=
  Iff.rfl

/-- Dual Piece 3 of Example 2 (`ex2Table6S3`): $\{s \mid 14 \le 3 s_0 - s_1 \land
s_0 - 2 s_1 + 1 \le 0\}$. -/
def ex2ConjPiece3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | 14 ≤ 3 * s 0 - s 1 ∧ s 0 - 2 * s 1 + 1 ≤ 0}

theorem ex2ConjPiece3_def : ex2ConjPiece3 =
    {s : EuclideanSpace ℝ (Fin 2) | 14 ≤ 3 * s 0 - s 1 ∧ s 0 - 2 * s 1 + 1 ≤ 0} := (rfl)

@[simp, grind =] theorem mem_ex2ConjPiece3_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex2ConjPiece3 ↔ 14 ≤ 3 * s 0 - s 1 ∧ s 0 - 2 * s 1 + 1 ≤ 0 := Iff.rfl

/-- Dual Piece 4 of Example 2 (`ex2Table6S4`): $\{s \mid -1 \le s_0 - 2 s_1 \land 2 \le s_1 \land
27 \le 7 s_0 - 4 s_1\}$. -/
def ex2ConjPiece4 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | -1 ≤ s 0 - 2 * s 1 ∧ 2 ≤ s 1 ∧ 27 ≤ 7 * s 0 - 4 * s 1}

theorem ex2ConjPiece4_def : ex2ConjPiece4 = {s : EuclideanSpace ℝ (Fin 2) |
    -1 ≤ s 0 - 2 * s 1 ∧ 2 ≤ s 1 ∧ 27 ≤ 7 * s 0 - 4 * s 1} := (rfl)

@[simp, grind =] theorem mem_ex2ConjPiece4_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex2ConjPiece4 ↔ -1 ≤ s 0 - 2 * s 1 ∧ 2 ≤ s 1 ∧ 27 ≤ 7 * s 0 - 4 * s 1 := Iff.rfl

/-- Dual Piece 5 of Example 2 (`ex2Table6S5`): $\{s \mid s_1 \le 2 \land 25 \le 7 s_0 - 5 s_1 \land
4 \le s_0 + 2 s_1\}$. -/
def ex2ConjPiece5 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | s 1 ≤ 2 ∧ 25 ≤ 7 * s 0 - 5 * s 1 ∧ 4 ≤ s 0 + 2 * s 1}

theorem ex2ConjPiece5_def : ex2ConjPiece5 =
    {s : EuclideanSpace ℝ (Fin 2) | s 1 ≤ 2 ∧ 25 ≤ 7 * s 0 - 5 * s 1 ∧ 4 ≤ s 0 + 2 * s 1} := (rfl)

@[simp, grind =] theorem mem_ex2ConjPiece5_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex2ConjPiece5 ↔ s 1 ≤ 2 ∧ 25 ≤ 7 * s 0 - 5 * s 1 ∧ 4 ≤ s 0 + 2 * s 1 := Iff.rfl

/-- Dual Piece 6 of Example 2 (`ex2Table6S6True`): parabolic strip
$\{s \mid -4 \le s_0 + 2 s_1 \le 4 \land
\mathrm{oneConvexParabolaPoly}\, 2\, (-4)\, (-5)\, 5\, s \le 0\}$. -/
def ex2ConjPiece6 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | -4 ≤ s 0 + 2 * s 1 ∧ s 0 + 2 * s 1 ≤ 4 ∧ oneConvexParabolaPoly 2 (-4) (-5) 5 s ≤ 0}

theorem ex2ConjPiece6_def : ex2ConjPiece6 = {s : EuclideanSpace ℝ (Fin 2) |
    -4 ≤ s 0 + 2 * s 1 ∧ s 0 + 2 * s 1 ≤ 4 ∧ oneConvexParabolaPoly 2 (-4) (-5) 5 s ≤ 0} := (rfl)

@[simp, grind =] theorem mem_ex2ConjPiece6_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex2ConjPiece6 ↔ -4 ≤ s 0 + 2 * s 1 ∧ s 0 + 2 * s 1 ≤ 4 ∧
      oneConvexParabolaPoly 2 (-4) (-5) 5 s ≤ 0 := Iff.rfl

/-- Dual Piece 7 of Example 2 (`ex2Table6S7`): $\{s \mid 20 \le 5 s_0 - 8 s_1 \land
25 \le 5 s_0 - 9 s_1 \land s_0 + 2 s_1 \le -4\}$. -/
def ex2ConjPiece7 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | 20 ≤ 5 * s 0 - 8 * s 1 ∧ 25 ≤ 5 * s 0 - 9 * s 1 ∧ s 0 + 2 * s 1 ≤ -4}

theorem ex2ConjPiece7_def : ex2ConjPiece7 = {s : EuclideanSpace ℝ (Fin 2) |
    20 ≤ 5 * s 0 - 8 * s 1 ∧ 25 ≤ 5 * s 0 - 9 * s 1 ∧ s 0 + 2 * s 1 ≤ -4} := (rfl)

@[simp, grind =] theorem mem_ex2ConjPiece7_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex2ConjPiece7 ↔
      20 ≤ 5 * s 0 - 8 * s 1 ∧ 25 ≤ 5 * s 0 - 9 * s 1 ∧ s 0 + 2 * s 1 ≤ -4 := Iff.rfl

private lemma bilinearEdgeConjParabolic_2_neg4_eq_lo {s : EuclideanSpace ℝ (Fin 2)}
    (h : s 0 + 2 * s 1 = -4) : bilinearEdgeConjParabolic 2 (-4) s = -4 * s 1 := by
  have hid : bilinearEdgeConjParabolic 2 (-4) s = (s 0 + 2 * s 1 + 4) ^ 2 / 8 - 4 * s 1 := by
    rw [bilinearEdgeConjParabolic_apply]; ring
  have hzero : s 0 + 2 * s 1 + 4 = 0 := by linarith
  rw [hid, hzero]; norm_num

private lemma bilinearEdgeConjParabolic_2_neg4_eq_hi {s : EuclideanSpace ℝ (Fin 2)}
    (h : s 0 + 2 * s 1 = 4) : bilinearEdgeConjParabolic 2 (-4) s = 2 * s 0 := by
  have hid : bilinearEdgeConjParabolic 2 (-4) s = (s 0 + 2 * s 1 - 4) ^ 2 / 8 + 2 * s 0 := by
    rw [bilinearEdgeConjParabolic_apply]; ring
  have hzero : s 0 + 2 * s 1 - 4 = 0 := by linarith
  rw [hid, hzero]; norm_num

/-- The seven dual pieces of Example 2 cover all of $\mathbb{R}^2$. -/
theorem ex2ConjPieces_union :
    ex2ConjPiece1 ∪ ex2ConjPiece2 ∪ ex2ConjPiece3 ∪ ex2ConjPiece4 ∪
      ex2ConjPiece5 ∪ ex2ConjPiece6 ∪ ex2ConjPiece7 = Set.univ := by
  ext s
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_ex2ConjPiece1_iff, mem_ex2ConjPiece2_iff,
    mem_ex2ConjPiece3_iff, mem_ex2ConjPiece4_iff, mem_ex2ConjPiece5_iff, mem_ex2ConjPiece6_iff,
    mem_ex2ConjPiece7_iff]
  rcases le_total (s 0 + 2 * s 1) (-4) with hlo | hge_lo
  · rcases le_total (s 1) (-5) with hs1 | hs1
    · rcases le_total (5 * s 0 - 8 * s 1) 20 with h1 | h1
      · left; left; left; left; left; left; exact ⟨hs1, h1⟩
      · right; exact ⟨h1, by linarith, hlo⟩
    · rcases le_total (5 * s 0 - 9 * s 1) 25 with h7 | h7
      · left; left; left; left; left; right
        refine ⟨hs1, by linarith, by linarith, by linarith, h7, fun hge _ ↦ ?_⟩
        refine (nonneg_oneConvexParabolaPoly_iff_le_vertex_conj (m := 2) (q := -4) (vec2 (-5) 5) s
          (by norm_num)).mpr ?_
        rw [bilinearEdgeConjParabolic_2_neg4_eq_lo (le_antisymm hlo hge), vec2_zero, vec2_one]
        linarith
      · rcases le_total (5 * s 0 - 8 * s 1) 20 with h1 | h1
        · left; left; left; left; left; left; exact ⟨by linarith, h1⟩
        · right; exact ⟨h1, h7, hlo⟩
  · rcases le_total (s 0 + 2 * s 1) 4 with hhi | hgt_hi
    · rcases le_total (oneConvexParabolaPoly 2 (-4) (-5) 5 s) 0 with hpar | hpar
      · left; right; exact ⟨hge_lo, hhi, hpar⟩
      · have hs6_le : bilinearEdgeConjParabolic 2 (-4) s ≤ -5 * s 0 + 5 * s 1 + 25 := by
          have h := (nonneg_oneConvexParabolaPoly_iff_le_vertex_conj (m := 2) (q := -4)
            (vec2 (-5) 5) s (by norm_num)).mp hpar
          rw [vec2_zero, vec2_one] at h; linarith
        have hs6_eq : bilinearEdgeConjParabolic 2 (-4) s =
            (s 0 + 2 * s 1 + 4) ^ 2 / 8 - 4 * s 1 := by
          rw [bilinearEdgeConjParabolic_apply]; ring
        have hs5_le_s6 : 2 * s 0 ≤ bilinearEdgeConjParabolic 2 (-4) s := by
          rw [bilinearEdgeConjParabolic_apply]; nlinarith [sq_nonneg (s 0 + 2 * s 1 - 4)]
        have hs7_le_s6 : -4 * s 1 ≤ bilinearEdgeConjParabolic 2 (-4) s := by
          rw [hs6_eq]; nlinarith [sq_nonneg (s 0 + 2 * s 1 + 4)]
        have h75 : 7 * s 0 - 5 * s 1 ≤ 25 := by linarith
        have h59 : 5 * s 0 - 9 * s 1 ≤ 25 := by linarith
        rcases le_total (s 1) (-5) with hs1 | hs1
        · rcases le_total (5 * s 0 - 8 * s 1) 20 with h1 | h1
          · left; left; left; left; left; left; exact ⟨hs1, h1⟩
          · exfalso; linarith
        · left; left; left; left; left; right
          exact ⟨hs1, by linarith, by linarith, h75, h59, fun _ _ ↦ hpar⟩
    · rcases le_total (s 1) 2 with hs1 | hs1
      · rcases le_total 25 (7 * s 0 - 5 * s 1) with h5 | h5
        · left; left; right; exact ⟨hs1, h5, hgt_hi⟩
        · have hs1_ge : -5 ≤ s 1 := by linarith
          left; left; left; left; left; right
          refine ⟨hs1_ge, by linarith, by linarith, h5, by linarith, fun _ hle4 ↦ ?_⟩
          refine (nonneg_oneConvexParabolaPoly_iff_le_vertex_conj (m := 2) (q := -4)
            (vec2 (-5) 5) s (by norm_num)).mpr ?_
          rw [bilinearEdgeConjParabolic_2_neg4_eq_hi (le_antisymm hle4 hgt_hi), vec2_zero, vec2_one]
          linarith
      · rcases le_total 27 (7 * s 0 - 4 * s 1) with h4 | h4
        · rcases le_total 0 (s 0 - 2 * s 1 + 1) with h34 | h34
          · left; left; left; right; exact ⟨by linarith, hs1, h4⟩
          · left; left; left; left; right; exact ⟨by linarith, h34⟩
        · rcases le_total 14 (3 * s 0 - s 1) with h3 | h3
          · left; left; left; left; right; exact ⟨h3, by linarith⟩
          · have hs1_ge : -5 ≤ s 1 := by linarith
            left; left; left; left; left; right
            refine ⟨hs1_ge, h3, h4, by linarith, by linarith, fun _ hle4 ↦ ?_⟩
            refine (nonneg_oneConvexParabolaPoly_iff_le_vertex_conj (m := 2) (q := -4)
              (vec2 (-5) 5) s (by norm_num)).mpr ?_
            rw [bilinearEdgeConjParabolic_2_neg4_eq_hi (le_antisymm hle4 hgt_hi),
              vec2_zero, vec2_one]
            linarith

/-- Closed-form global conjugate `(bilinearProd + charIndicator ex2Hexagon)^*(s)` over all six
vertices and the convex edge `[(0, -4), (2, 0)]` of `ex2Hexagon`. -/
theorem fenchelConjugate_bilinearProd_ex2Hexagon_eq_max (s : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator ex2Hexagon x) s =
      ((let seg2 :=
          if (s 0 + 2 * s 1 + 4) / 4 < 0 then ex2Table6S7 s
          else if 2 < (s 0 + 2 * s 1 + 4) / 4 then ex2Table6S5 s
          else ex2Table6S6True s
        max (ex2Table6S1True s) (max (ex2Table6S2 s) (max (ex2Table6S3 s)
          (max (ex2Table6S4 s) (max (ex2Table6S5 s)
            (max (ex2Table6S7 s) seg2))))) : ℝ) : EReal) := by
  let F := fun x ↦ (bilinearProd x : EReal) + charIndicator ex2Hexagon x
  let G : Fin 4 → EuclideanSpace ℝ (Fin 2) → EReal := ![
    fun x ↦ (bilinearProd x : EReal) + charIndicator ex2Tri1 x,
    fun x ↦ (bilinearProd x : EReal) + charIndicator ex2Tri2 x,
    fun x ↦ (bilinearProd x : EReal) + charIndicator ex2Tri3 x,
    fun x ↦ (bilinearProd x : EReal) + charIndicator ex2Tri4 x]
  have hsub : ∀ i : Fin 4, TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (G i) s ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) F s := fun i ↦
    TauCeti.fenchelConjugate_antitone _ (fun x ↦ by
      have himem : ∀ (S : Set (EuclideanSpace ℝ (Fin 2))), S ⊆ ex2Hexagon →
          (bilinearProd x : EReal) + charIndicator ex2Hexagon x ≤
            (bilinearProd x : EReal) + charIndicator S x := fun S hS ↦ by
        by_cases hx : x ∈ S
        · rw [charIndicator_of_mem (hS hx), charIndicator_of_mem hx]
        · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
          exact le_top
      fin_cases i
      · exact himem ex2Tri1 fun _ hz ↦ hz.1
      · exact himem ex2Tri2 fun _ hz ↦ hz.1
      · exact himem ex2Tri3 fun _ hz ↦ hz.1
      · exact himem ex2Tri4 fun _ hz ↦ hz.1) s
  have hmax : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) F s =
      max (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (G 0) s)
        (max (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (G 1) s)
          (max (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (G 2) s)
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (G 3) s))) := by
    refine le_antisymm ?_ (max_le (hsub 0) (max_le (hsub 1) (max_le (hsub 2) (hsub 3))))
    rw [TauCeti.fenchelConjugate_apply]
    refine iSup_le fun x ↦ ?_
    by_cases hx : x ∈ ex2Hexagon
    · rw [ex2Hexagon_eq_union] at hx
      rcases hx with ((h1 | h2) | h3) | h4
      · refine le_trans ?_ (le_max_left _ _)
        rw [TauCeti.fenchelConjugate_apply]
        refine le_trans ?_ (le_iSup (fun y ↦
          ((innerₗ (EuclideanSpace ℝ (Fin 2)) y s : ℝ) : EReal) - G 0 y) x)
        refine le_of_eq (congrArg _ ?_)
        change (bilinearProd x : EReal) + charIndicator ex2Hexagon x =
          (bilinearProd x : EReal) + charIndicator ex2Tri1 x
        rw [charIndicator_of_mem h1.1, charIndicator_of_mem h1]
      · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
        rw [TauCeti.fenchelConjugate_apply]
        refine le_trans ?_ (le_iSup (fun y ↦
          ((innerₗ (EuclideanSpace ℝ (Fin 2)) y s : ℝ) : EReal) - G 1 y) x)
        refine le_of_eq (congrArg _ ?_)
        change (bilinearProd x : EReal) + charIndicator ex2Hexagon x =
          (bilinearProd x : EReal) + charIndicator ex2Tri2 x
        rw [charIndicator_of_mem h2.1, charIndicator_of_mem h2]
      · refine le_trans ?_ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        rw [TauCeti.fenchelConjugate_apply]
        refine le_trans ?_ (le_iSup (fun y ↦
          ((innerₗ (EuclideanSpace ℝ (Fin 2)) y s : ℝ) : EReal) - G 2 y) x)
        refine le_of_eq (congrArg _ ?_)
        change (bilinearProd x : EReal) + charIndicator ex2Hexagon x =
          (bilinearProd x : EReal) + charIndicator ex2Tri3 x
        rw [charIndicator_of_mem h3.1, charIndicator_of_mem h3]
      · refine le_trans ?_ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        rw [TauCeti.fenchelConjugate_apply]
        refine le_trans ?_ (le_iSup (fun y ↦
          ((innerₗ (EuclideanSpace ℝ (Fin 2)) y s : ℝ) : EReal) - G 3 y) x)
        refine le_of_eq (congrArg _ ?_)
        change (bilinearProd x : EReal) + charIndicator ex2Hexagon x =
          (bilinearProd x : EReal) + charIndicator ex2Tri4 x
        rw [charIndicator_of_mem h4.1, charIndicator_of_mem h4]
    · simp only [F, charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.sub_top, bot_le]
  have hc1 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (G 0) s =
      ((max (ex2Table6S2 s) (max (ex2Table6S1True s) (ex2Table6S7 s)) : ℝ) : EReal) := by
    have heq := fenchelConjugate_bilinearProd_triangleNoConvex
      (v₁ := vec2 (-5) 5) (v₂ := vec2 (-5) 4) (v₃ := vec2 0 (-4))
      (by rw [triangleDet_apply]; norm_num) (by simp) (by simp; norm_num) (by simp; norm_num) s
    change TauCeti.fenchelConjugate _ (fun x ↦ _ + charIndicator ex2Tri1 x) s = _
    rw [ex2Tri1_eq_convexHull, heq]
    simp only [ex2Table6S2_apply, ex2Table6S1True_apply, ex2Table6S7_apply, vec2_zero, vec2_one]
    congr 1; ring_nf
  have hc2 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (G 1) s =
      ((max (ex2Table6S2 s) (if (s 0 + 2 * s 1 + 4) / 4 < 0 then ex2Table6S7 s
        else if 2 < (s 0 + 2 * s 1 + 4) / 4 then ex2Table6S5 s else ex2Table6S6True s) : ℝ) :
        EReal) := by
    have heq := fenchelConjugate_bilinearProd_triangleOneConvex
      (m := 2) (q := -4) (v₁ := vec2 (-5) 5) (v₂ := vec2 0 (-4)) (v₃ := vec2 2 0)
      (by norm_num) (by simp) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) s
    change TauCeti.fenchelConjugate _ (fun x ↦ _ + charIndicator ex2Tri2 x) s = _
    rw [ex2Tri2_eq_convexHull, heq]
    have hcond1 : ((s 0 + 2 * s 1 - -4) / (2 * 2) < 0) ↔ ((s 0 + 2 * s 1 + 4) / 4 < 0) :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hcond2 : (2 < (s 0 + 2 * s 1 - -4) / (2 * 2)) ↔ (2 < (s 0 + 2 * s 1 + 4) / 4) :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    simp only [vec2_zero, vec2_one, min_eq_left (by norm_num : (0 : ℝ) ≤ 2),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 2), hcond1, hcond2]
    congr 1; refine congrArg₂ max (by rw [ex2Table6S2_apply]; ring) ?_
    split_ifs
    · rw [ex2Table6S7_apply]; ring
    · rw [ex2Table6S5_apply]; ring
    · rw [ex2Table6S6True_apply]
  have hc3 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (G 2) s =
      ((max (ex2Table6S2 s) (max (ex2Table6S5 s) (ex2Table6S4 s)) : ℝ) : EReal) := by
    have heq := fenchelConjugate_bilinearProd_triangleNoConvex
      (v₁ := vec2 (-5) 5) (v₂ := vec2 2 0) (v₃ := vec2 2 1)
      (by rw [triangleDet_apply]; norm_num) (by simp; norm_num) (by simp) (by simp; norm_num) s
    change TauCeti.fenchelConjugate _ (fun x ↦ _ + charIndicator ex2Tri3 x) s = _
    rw [ex2Tri3_eq_convexHull, heq]
    simp only [ex2Table6S2_apply, ex2Table6S5_apply, ex2Table6S4_apply, vec2_zero, vec2_one]
    congr 1; ring_nf
  have hc4 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (G 3) s =
      ((max (ex2Table6S2 s) (max (ex2Table6S4 s) (ex2Table6S3 s)) : ℝ) : EReal) := by
    have heq := fenchelConjugate_bilinearProd_triangleNoConvex
      (v₁ := vec2 (-5) 5) (v₂ := vec2 2 1) (v₃ := vec2 1 3)
      (by rw [triangleDet_apply]; norm_num) (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) s
    change TauCeti.fenchelConjugate _ (fun x ↦ _ + charIndicator ex2Tri4 x) s = _
    rw [ex2Tri4_eq_convexHull, heq]
    simp only [ex2Table6S2_apply, ex2Table6S4_apply, ex2Table6S3_apply, vec2_zero, vec2_one]
    congr 1; ring_nf
  have hcoe_max : ∀ u v : ℝ, ((max u v : ℝ) : EReal) = max (u : EReal) (v : EReal) :=
    fun u v ↦ Monotone.map_max EReal.coe_strictMono.monotone
  rw [hmax, hc1, hc2, hc3, hc4, ← hcoe_max, ← hcoe_max, ← hcoe_max, EReal.coe_eq_coe_iff]
  dsimp only
  refine le_antisymm ?_ ?_
  · refine max_le
      (max_le ((le_max_left _ _).trans (le_max_right _ _))
        (max_le (le_max_left _ _) ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _))))))))
      (max_le
        (max_le ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))
        (max_le
          (max_le ((le_max_left _ _).trans (le_max_right _ _))
            (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))))
              ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
                (le_max_right _ _))))))
          (max_le ((le_max_left _ _).trans (le_max_right _ _))
            (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
              (le_max_right _ _))))
              ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))
  · refine max_le ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      (max_le ((le_max_left _ _).trans (le_max_left _ _))
        (max_le ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
          (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
            (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans
              ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
              (max_le ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
                ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))))))

/-- **Exact seven-piece conjugate formula of Example 2 (`\label{ex2}`, `\label{fig:exp2}[a]`)**:
`(bilinearProd + charIndicator ex2Hexagon)^*(s)` equals `ex2Table6S1True` on `ex2ConjPiece1`,
`ex2Table6S2` on `ex2ConjPiece2`, `ex2Table6S3` on `ex2ConjPiece3`, `ex2Table6S4` on
`ex2ConjPiece4`, `ex2Table6S5` on `ex2ConjPiece5`, `ex2Table6S6True` on `ex2ConjPiece6`, and
`ex2Table6S7` on `ex2ConjPiece7`. -/
theorem fenchelConjugate_bilinearProd_ex2Hexagon_on_pieces (s : EuclideanSpace ℝ (Fin 2)) :
    let F_conj := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator ex2Hexagon x) s
    (s ∈ ex2ConjPiece1 → F_conj = (ex2Table6S1True s : EReal)) ∧
    (s ∈ ex2ConjPiece2 → F_conj = (ex2Table6S2 s : EReal)) ∧
    (s ∈ ex2ConjPiece3 → F_conj = (ex2Table6S3 s : EReal)) ∧
    (s ∈ ex2ConjPiece4 → F_conj = (ex2Table6S4 s : EReal)) ∧
    (s ∈ ex2ConjPiece5 → F_conj = (ex2Table6S5 s : EReal)) ∧
    (s ∈ ex2ConjPiece6 → F_conj = (ex2Table6S6True s : EReal)) ∧
    (s ∈ ex2ConjPiece7 → F_conj = (ex2Table6S7 s : EReal)) := by
  intro F_conj
  have hmax := fenchelConjugate_bilinearProd_ex2Hexagon_eq_max s
  dsimp only [F_conj]
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_,
      fun hs ↦ ?_⟩
  · rw [mem_ex2ConjPiece1_iff] at hs
    have hlt : (s 0 + 2 * s 1 + 4) / 4 < 0 := by linarith [hs.1, hs.2]
    rw [hmax]; dsimp only; rw [ite_eq_left hlt]
    simp only [ex2Table6S1True_apply, ex2Table6S2_apply, ex2Table6S3_apply, ex2Table6S4_apply,
      ex2Table6S5_apply, ex2Table6S7_apply]
    exact congrArg Real.toEReal (max_eq_left (max_le (by linarith [hs.1]) (max_le
      (by linarith [hs.1, hs.2]) (max_le (by linarith [hs.1, hs.2]) (max_le
        (by linarith [hs.1, hs.2]) (max_le (by linarith [hs.2]) (by linarith [hs.2])))))))
  · rw [mem_ex2ConjPiece2_iff] at hs
    rcases hs with ⟨hs1, h3, h4, h5, h7, hpar⟩
    have hseg_le : (if (s 0 + 2 * s 1 + 4) / 4 < 0 then ex2Table6S7 s
        else if 2 < (s 0 + 2 * s 1 + 4) / 4 then ex2Table6S5 s else ex2Table6S6True s) ≤
        ex2Table6S2 s := by
      split_ifs with hlt hgt
      · simp only [ex2Table6S7_apply, ex2Table6S2_apply]; linarith
      · simp only [ex2Table6S5_apply, ex2Table6S2_apply]; linarith
      · have hle := (nonneg_oneConvexParabolaPoly_iff_le_vertex_conj (m := 2) (q := -4)
          (vec2 (-5) 5) s (by norm_num)).mp (hpar (by linarith) (by linarith))
        rw [vec2_zero, vec2_one] at hle
        rw [ex2Table6S6True_apply, ex2Table6S2_apply]; linarith
    rw [hmax]; dsimp only
    simp only [ex2Table6S1True_apply, ex2Table6S2_apply, ex2Table6S3_apply, ex2Table6S4_apply,
      ex2Table6S5_apply, ex2Table6S7_apply] at hseg_le ⊢
    exact congrArg Real.toEReal (le_antisymm (max_le (by linarith) (max_le le_rfl (max_le
      (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le (by linarith)
        hseg_le)))))) ((le_max_left _ _).trans (le_max_right _ _)))
  · rw [mem_ex2ConjPiece3_iff] at hs
    have hnot_lt : ¬ (s 0 + 2 * s 1 + 4) / 4 < 0 := by linarith [hs.1, hs.2]
    have hgt : 2 < (s 0 + 2 * s 1 + 4) / 4 := by linarith [hs.1, hs.2]
    rw [hmax]; dsimp only; rw [ite_eq_right hnot_lt, ite_eq_left hgt]
    simp only [ex2Table6S1True_apply, ex2Table6S2_apply, ex2Table6S3_apply, ex2Table6S4_apply,
      ex2Table6S5_apply, ex2Table6S7_apply]
    exact congrArg Real.toEReal (le_antisymm (max_le (by linarith [hs.1, hs.2]) (max_le
      (by linarith [hs.1]) (max_le le_rfl (max_le (by linarith [hs.2]) (max_le
        (by linarith [hs.1, hs.2]) (max_le (by linarith [hs.1, hs.2])
          (by linarith [hs.1, hs.2]))))))) ((le_max_left _ _).trans ((le_max_right _ _).trans
            (le_max_right _ _))))
  · rw [mem_ex2ConjPiece4_iff] at hs
    have hnot_lt : ¬ (s 0 + 2 * s 1 + 4) / 4 < 0 := by linarith [hs.1, hs.2.1, hs.2.2]
    have hgt : 2 < (s 0 + 2 * s 1 + 4) / 4 := by linarith [hs.1, hs.2.1, hs.2.2]
    rw [hmax]; dsimp only; rw [ite_eq_right hnot_lt, ite_eq_left hgt]
    simp only [ex2Table6S1True_apply, ex2Table6S2_apply, ex2Table6S3_apply, ex2Table6S4_apply,
      ex2Table6S5_apply, ex2Table6S7_apply]
    exact congrArg Real.toEReal (le_antisymm (max_le (by linarith [hs.2.1, hs.2.2]) (max_le
      (by linarith [hs.2.2]) (max_le (by linarith [hs.1]) (max_le le_rfl (max_le
        (by linarith [hs.2.1]) (max_le (by linarith [hs.2.1, hs.2.2])
          (by linarith [hs.2.1]))))))) ((le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _)))))
  · rw [mem_ex2ConjPiece5_iff] at hs
    have hnot_lt : ¬ (s 0 + 2 * s 1 + 4) / 4 < 0 := by linarith [hs.2.2]
    rw [hmax]; dsimp only; rw [ite_eq_right hnot_lt]
    have hs1_le : ex2Table6S1True s ≤ ex2Table6S5 s := by
      simp only [ex2Table6S1True_apply, ex2Table6S5_apply]
      rcases le_total (s 1) (-5) with hle5 | hge5 <;> linarith [hs.2.1, hs.2.2]
    have hs5_ge : ex2Table6S2 s ≤ ex2Table6S5 s ∧ ex2Table6S3 s ≤ ex2Table6S5 s ∧
        ex2Table6S4 s ≤ ex2Table6S5 s ∧ ex2Table6S7 s ≤ ex2Table6S5 s := by
      simp only [ex2Table6S2_apply, ex2Table6S3_apply, ex2Table6S4_apply, ex2Table6S5_apply,
        ex2Table6S7_apply]
      exact ⟨by linarith [hs.2.1], by linarith [hs.1, hs.2.1, hs.2.2], by linarith [hs.1],
        by linarith [hs.2.2]⟩
    by_cases hgt : 2 < (s 0 + 2 * s 1 + 4) / 4
    · rw [ite_eq_left hgt]
      exact congrArg Real.toEReal (le_antisymm (max_le hs1_le (max_le hs5_ge.1 (max_le hs5_ge.2.1
        (max_le hs5_ge.2.2.1 (max_le le_rfl (max_le hs5_ge.2.2.2 le_rfl))))))
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))))
    · rw [ite_eq_right hgt]
      have heq : s 0 + 2 * s 1 = 4 := by linarith [hs.2.2]
      have hs6_eq : ex2Table6S6True s = ex2Table6S5 s := by
        rw [ex2Table6S6True_apply, bilinearEdgeConjParabolic_2_neg4_eq_hi heq, ex2Table6S5_apply]
      rw [hs6_eq]
      exact congrArg Real.toEReal (le_antisymm (max_le hs1_le (max_le hs5_ge.1 (max_le hs5_ge.2.1
        (max_le hs5_ge.2.2.1 (max_le le_rfl (max_le hs5_ge.2.2.2 le_rfl))))))
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))))
  · rw [mem_ex2ConjPiece6_iff] at hs
    have hnot_lt : ¬ (s 0 + 2 * s 1 + 4) / 4 < 0 := by linarith [hs.1]
    have hnot_gt : ¬ 2 < (s 0 + 2 * s 1 + 4) / 4 := by linarith [hs.2.1]
    rw [hmax]; dsimp only; rw [ite_eq_right hnot_lt, ite_eq_right hnot_gt]
    have h2 : ex2Table6S2 s ≤ ex2Table6S6True s := by
      have hpar := hs.2.2
      rw [oneConvexParabolaPoly_eq_four_mul_sub (-4) (-5) 5 (by norm_num)] at hpar
      have hsub := nonpos_of_mul_nonpos_right hpar (by norm_num : (0 : ℝ) < 4 * 2)
      rw [ex2Table6S2_apply, ex2Table6S6True_apply]; linarith
    have hs1_bd : s 1 ≤ 3 / 19 := by
      rw [ex2Table6S6True_eq, ex2Table6S2_apply] at h2
      nlinarith [sq_nonneg (s 0 + 2 * s 1 - 4),
        show 8 * ((s 0 ^ 2 / 8 + s 0 * s 1 / 2 + s 1 ^ 2 / 2 + s 0 - 2 * s 1 + 2) -
          (-5 * s 0 + 5 * s 1 + 25)) =
          (s 0 + 2 * s 1 + 4) ^ 2 + 40 * (s 0 + 2 * s 1 + 4) - 152 * s 1 - 360 by ring,
        show (s 0 + 2 * s 1 + 4) ≤ 8 by linarith [hs.2.1],
        show 0 ≤ s 0 + 2 * s 1 + 4 by linarith [hs.1]]
    have h1 : ex2Table6S1True s ≤ ex2Table6S6True s := by
      rw [ex2Table6S6True_eq, ex2Table6S1True_apply]
      rw [ex2Table6S6True_eq, ex2Table6S2_apply] at h2
      have hu : 0 ≤ s 0 + 2 * s 1 + 4 := by linarith [hs.1]
      nlinarith [sq_nonneg (s 0 + 2 * s 1 + 4),
        show 152 * ((s 0 ^ 2 / 8 + s 0 * s 1 / 2 + s 1 ^ 2 / 2 + s 0 - 2 * s 1 + 2) -
          (-5 * s 0 + 4 * s 1 + 20)) =
          144 * ((s 0 ^ 2 / 8 + s 0 * s 1 / 2 + s 1 ^ 2 / 2 + s 0 - 2 * s 1 + 2) -
            (-5 * s 0 + 5 * s 1 + 25)) +
          (s 0 + 2 * s 1 + 4) ^ 2 + 40 * (s 0 + 2 * s 1 + 4) + 400 by ring]
    have h3 : ex2Table6S3 s ≤ ex2Table6S6True s := by
      rw [ex2Table6S6True_eq, ex2Table6S3_apply]
      nlinarith [sq_nonneg (s 0 + 2 * s 1),
        show (s 0 ^ 2 / 8 + s 0 * s 1 / 2 + s 1 ^ 2 / 2 + s 0 - 2 * s 1 + 2) -
          (s 0 + 3 * s 1 - 3) = (s 0 + 2 * s 1) ^ 2 / 8 + 5 * (1 - s 1) by ring]
    have h4 : ex2Table6S4 s ≤ ex2Table6S6True s := by
      rw [ex2Table6S6True_eq, ex2Table6S4_apply]
      nlinarith [sq_nonneg (s 0 + 2 * s 1 - 4),
        show (s 0 ^ 2 / 8 + s 0 * s 1 / 2 + s 1 ^ 2 / 2 + s 0 - 2 * s 1 + 2) -
          (2 * s 0 + s 1 - 2) = (s 0 + 2 * s 1 - 4) ^ 2 / 8 + (2 - s 1) by ring]
    have h5 : ex2Table6S5 s ≤ ex2Table6S6True s := by
      rw [ex2Table6S6True_eq, ex2Table6S5_apply]
      nlinarith [sq_nonneg (s 0 + 2 * s 1 - 4),
        show (s 0 ^ 2 / 8 + s 0 * s 1 / 2 + s 1 ^ 2 / 2 + s 0 - 2 * s 1 + 2) - 2 * s 0 =
          (s 0 + 2 * s 1 - 4) ^ 2 / 8 by ring]
    have h7 : ex2Table6S7 s ≤ ex2Table6S6True s := by
      rw [ex2Table6S6True_eq, ex2Table6S7_apply]
      nlinarith [sq_nonneg (s 0 + 2 * s 1 + 4),
        show (s 0 ^ 2 / 8 + s 0 * s 1 / 2 + s 1 ^ 2 / 2 + s 0 - 2 * s 1 + 2) - (-4 * s 1) =
          (s 0 + 2 * s 1 + 4) ^ 2 / 8 by ring]
    exact congrArg Real.toEReal (le_antisymm (max_le h1 (max_le h2 (max_le h3 (max_le h4
      (max_le h5 (max_le h7 le_rfl)))))) ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _)))))))
  · rw [mem_ex2ConjPiece7_iff] at hs
    have hlt : (s 0 + 2 * s 1 + 4) / 4 ≤ 0 := by linarith [hs.2.2]
    have hs_seg : (if (s 0 + 2 * s 1 + 4) / 4 < 0 then ex2Table6S7 s
        else if 2 < (s 0 + 2 * s 1 + 4) / 4 then ex2Table6S5 s else ex2Table6S6True s) =
        ex2Table6S7 s := by
      split_ifs with hlt' hgt'
      · rfl
      · exfalso; linarith
      · rw [ex2Table6S6True_apply, bilinearEdgeConjParabolic_2_neg4_eq_lo (by linarith),
          ex2Table6S7_apply]
    rw [hmax]; dsimp only; rw [hs_seg]
    simp only [ex2Table6S1True_apply, ex2Table6S2_apply, ex2Table6S3_apply, ex2Table6S4_apply,
      ex2Table6S5_apply, ex2Table6S7_apply]
    have hs1_bd : s 1 ≤ -20 / 9 := by linarith [hs.1, hs.2.2]
    exact congrArg Real.toEReal (le_antisymm (max_le (by linarith [hs.1]) (max_le
      (by linarith [hs.2.1]) (max_le (by linarith [hs.2.2]) (max_le (by linarith [hs.2.2])
        (max_le (by linarith [hs.2.2]) (max_le le_rfl le_rfl))))))
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))

/-- **Erratum check (Table 6 `\label{table:fig4}`, line 775)**: at `vec2 (-6) (-5) ∈ ex2ConjPiece1`,
the true conjugate value is `30` (`ex2Table6S1True`), whereas the printed Table 6 formula `-5 s₀ +
4 s₁ - 20` evaluates to `-10`. -/
theorem ex2Table6_s1_sign_erratum :
    vec2 (-6) (-5) ∈ ex2ConjPiece1 ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (bilinearProd x : EReal) + charIndicator ex2Hexagon x) (vec2 (-6) (-5)) =
        (ex2Table6S1True (vec2 (-6) (-5)) : EReal) ∧
      ex2Table6S1Printed (vec2 (-6) (-5)) ≠ ex2Table6S1True (vec2 (-6) (-5)) := by
  have hmem : vec2 (-6) (-5) ∈ ex2ConjPiece1 := by simp [mem_ex2ConjPiece1_iff]; norm_num
  refine ⟨hmem, (fenchelConjugate_bilinearProd_ex2Hexagon_on_pieces (vec2 (-6) (-5))).1 hmem, ?_⟩
  simp [ex2Table6S1Printed_apply, ex2Table6S1True_apply]; norm_num

/-- **Erratum check (Table 6 `\label{table:fig4}`, line 780)**: at `vec2 6 (-3) ∈ ex2ConjPiece6`,
the true conjugate value is `14` (`ex2Table6S6True`, with `s₁^2 / 2`), whereas the printed Table 6
formula with `s₁^2 / 8` evaluates to `85 / 8 ≠ 14`. -/
theorem ex2Table6_s6_coeff_erratum :
    vec2 6 (-3) ∈ ex2ConjPiece6 ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (bilinearProd x : EReal) + charIndicator ex2Hexagon x) (vec2 6 (-3)) =
        (ex2Table6S6True (vec2 6 (-3)) : EReal) ∧
      ex2Table6S6Printed (vec2 6 (-3)) ≠ ex2Table6S6True (vec2 6 (-3)) := by
  have hmem : vec2 6 (-3) ∈ ex2ConjPiece6 := by
    simp [mem_ex2ConjPiece6_iff, oneConvexParabolaPoly_apply]; norm_num
  refine ⟨hmem, (fenchelConjugate_bilinearProd_ex2Hexagon_on_pieces (vec2 6 (-3))).2.2.2.2.2.1
    hmem, ?_⟩
  rw [ex2Table6S6True_eq, ex2Table6S6Printed_apply]
  simp only [vec2_zero, vec2_one]; norm_num

end Papers.arxiv_2609_19343

end
