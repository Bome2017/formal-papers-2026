module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kushaeva, S. Nasyrov, "Comparison of
   hyperbolic metric and triangular ratio metric in a square", arXiv:2602.04733,
   https://arxiv.org/abs/2602.04733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2602_04733.SquareGeometry

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Triangle `AOD`, Characteristic Points `p, q`, Separating Segments, and Regions `G₁..G₄`

This module formalizes the geometric subdivision of the open square `openSquare = (-1, 1)^2`
associated with a base point `x` in the lower quadrant triangle `triangleAOD`:

1. **Vertices, `triangleAOD`, and rotational symmetry**: definitions of `vertexA`, `vertexB`,
   `vertexC`, `vertexD`, `triangleAOD`, and `symm_orbit_triangleAOD` reducing any pair
   `(x, y) ∈ openSquare × ℂ` to `x ∈ triangleAOD` while preserving both
   `Metric.triangularRatioDist openSquare` and `Complex.domainHyperbolicDist openSquare`.
2. **Geometric characterization of `p` and `q`**: the geometric reflection condition `IsPQ`, the
   explicit formulas `pPoint` and `qPoint`, existence and uniqueness `existsUnique_isPQ`,
   `lemma_pq`, and `corollary_cr1`.
3. **Separating segments and regions**: the five segments `segSigma1`..`segSigma5`, the four
   closed-in-square regions `regionG1`..`regionG4`, their open interiors `openG1`..`openG4`,
   interior characterization `interior_regionG1`..`interior_regionG4`, and exact frontier
   containment `frontier_openG1_subset`..`frontier_openG4_subset`.

## Main declarations

* `vertexA`, `vertexB`, `vertexC`, `vertexD`, `triangleAOD`, `symm_orbit_triangleAOD`.
* `det2`, `IsPQ`, `pPoint`, `qPoint`, `isPQ_pPoint_qPoint`, `existsUnique_isPQ`, `lemma_pq`,
  `corollary_cr1`, `corollary_cr1_of_isPQ`.
* `segSigma1`, `segSigma2`, `segSigma3`, `segSigma4`, `segSigma5`, `sigmaUnion`,
  `regionG1`, `regionG2`, `regionG3`, `regionG4`, `openG1`, `openG2`, `openG3`, `openG4`,
  `interior_regionG1`..`interior_regionG4`, `frontier_openG1_subset`..`frontier_openG4_subset`.

## Source correspondence

Formalizes Section 1 geometric setup, Lemma 2, Corollary 1, and the region/frontier
decomposition (eq. (4) and Figure 1) of `arXiv:2602.04733v2`
(`Kushaeva_Nasyrov_25_05_2026arx.tex`). See `README.md` (`## Formalization Notes`) for how
`frontier_openG1_subset`..`frontier_openG4_subset` avoid the boundary-segment index slip in the
proof of Lemma 3.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2602_04733

/-! ### 1. Square Vertices, Triangle `AOD`, and Rotational Symmetry -/

/-- Bottom-left vertex `A = -1 - i` of the square `openSquare`. -/
def vertexA : ℂ := -1 - I

/-- Top-left vertex `B = -1 + i` of the square `openSquare`. -/
def vertexB : ℂ := -1 + I

/-- Top-right vertex `C = 1 + i` of the square `openSquare`. -/
def vertexC : ℂ := 1 + I

/-- Bottom-right vertex `D = 1 - i` of the square `openSquare`. -/
def vertexD : ℂ := 1 - I

/-- Definitional formula for `vertexA`. -/
theorem vertexA_def : vertexA = -1 - I := rfl

/-- Definitional formula for `vertexB`. -/
theorem vertexB_def : vertexB = -1 + I := rfl

/-- Definitional formula for `vertexC`. -/
theorem vertexC_def : vertexC = 1 + I := rfl

/-- Definitional formula for `vertexD`. -/
theorem vertexD_def : vertexD = 1 - I := rfl

/-- Real part of `vertexA`. -/
@[simp] theorem vertexA_re : vertexA.re = -1 := by simp [vertexA]

/-- Imaginary part of `vertexA`. -/
@[simp] theorem vertexA_im : vertexA.im = -1 := by simp [vertexA]

/-- Real part of `vertexB`. -/
@[simp] theorem vertexB_re : vertexB.re = -1 := by simp [vertexB]

/-- Imaginary part of `vertexB`. -/
@[simp] theorem vertexB_im : vertexB.im = 1 := by simp [vertexB]

/-- Real part of `vertexC`. -/
@[simp] theorem vertexC_re : vertexC.re = 1 := by simp [vertexC]

/-- Imaginary part of `vertexC`. -/
@[simp] theorem vertexC_im : vertexC.im = 1 := by simp [vertexC]

/-- Real part of `vertexD`. -/
@[simp] theorem vertexD_re : vertexD.re = 1 := by simp [vertexD]

/-- Imaginary part of `vertexD`. -/
@[simp] theorem vertexD_im : vertexD.im = -1 := by simp [vertexD]

/-- The lower quadrant triangle `AOD` inside `openSquare`: `{x ∈ openSquare | |x.re| ≤ -x.im}`. -/
def triangleAOD : Set ℂ := {x ∈ openSquare | |x.re| ≤ -x.im}

/-- Definitional characterization of `triangleAOD`. -/
theorem triangleAOD_def : triangleAOD = {x ∈ openSquare | |x.re| ≤ -x.im} := rfl

/-- Membership characterization for `triangleAOD`. -/
@[simp, grind =]
theorem mem_triangleAOD {x : ℂ} : x ∈ triangleAOD ↔ x ∈ openSquare ∧ |x.re| ≤ -x.im := Iff.rfl

/-- `triangleAOD` is contained in `openSquare`. -/
theorem triangleAOD_subset_openSquare : triangleAOD ⊆ openSquare := fun _ hx ↦ hx.1

/-- For `x ∈ triangleAOD`, `-x.im` lies in `[0, 1)`. -/
theorem neg_im_mem_Ico_of_mem_triangleAOD {x : ℂ} (hx : x ∈ triangleAOD) :
    -x.im ∈ Set.Ico (0 : ℝ) 1 := by
  have hx0 : 0 ≤ -x.im := (abs_nonneg x.re).trans hx.2
  have hx1 : -x.im < 1 := by linarith [(mem_openSquare.mp hx.1).2.1]
  exact ⟨hx0, hx1⟩

/-- For `x ∈ triangleAOD`, `0 < 1 + x.re`. -/
theorem one_add_re_pos_of_mem_triangleAOD {x : ℂ} (hx : x ∈ triangleAOD) : 0 < 1 + x.re := by
  linarith [(mem_openSquare.mp hx.1).1.1]

/-- For `x ∈ triangleAOD`, `0 < 1 - x.re`. -/
theorem one_sub_re_pos_of_mem_triangleAOD {x : ℂ} (hx : x ∈ triangleAOD) : 0 < 1 - x.re := by
  linarith [(mem_openSquare.mp hx.1).1.2]

/-- For `x ∈ triangleAOD`, `0 < 1 + x.im`. -/
theorem one_add_im_pos_of_mem_triangleAOD {x : ℂ} (hx : x ∈ triangleAOD) : 0 < 1 + x.im := by
  linarith [(mem_openSquare.mp hx.1).2.1]

/-- For `x ∈ triangleAOD`, `0 < 1 - x.im`. -/
theorem one_sub_im_pos_of_mem_triangleAOD {x : ℂ} (hx : x ∈ triangleAOD) : 0 < 1 - x.im := by
  linarith [(mem_openSquare.mp hx.1).2.2]

/-- Multiplication by `-I` maps `openSquare` onto itself. -/
theorem openSquare_neg_I_mul : (-I * ·) '' openSquare = openSquare := by
  have h1 : ((-I * ·) : ℂ → ℂ) = (-·) ∘ (I * ·) := by ext z; simp [neg_mul]
  rw [h1, Set.image_comp, openSquare_I_mul, openSquare_neg]

private lemma neg_I_mul_mem_openSquare {z : ℂ} (hz : z ∈ openSquare) : -I * z ∈ openSquare := by
  rw [← openSquare_neg_I_mul]; exact mem_image_of_mem _ hz

private lemma triangularRatioDist_openSquare_unit_mul {a : ℂ} (ha : a ≠ 0)
    (him : (a * ·) '' openSquare = openSquare) (x y : ℂ) :
    Metric.triangularRatioDist openSquare (a * x) (a * y) =
      Metric.triangularRatioDist openSquare x y := by
  have h := Complex.triangularRatioDist_affine openSquare ha 0 x y
  simpa [him] using h

/-- Negation preserves `Metric.triangularRatioDist openSquare`. -/
theorem triangularRatioDist_openSquare_neg (x y : ℂ) :
    Metric.triangularRatioDist openSquare (-x) (-y) =
      Metric.triangularRatioDist openSquare x y := by
  simpa using triangularRatioDist_openSquare_unit_mul (a := -1) (by norm_num)
    (by simpa using openSquare_neg) x y

/-- Quarter-turn `I * ·` preserves `Metric.triangularRatioDist openSquare`. -/
theorem triangularRatioDist_openSquare_I_mul (x y : ℂ) :
    Metric.triangularRatioDist openSquare (I * x) (I * y) =
      Metric.triangularRatioDist openSquare x y :=
  triangularRatioDist_openSquare_unit_mul I_ne_zero openSquare_I_mul x y

/-- Quarter-turn `-I * ·` preserves `Metric.triangularRatioDist openSquare`. -/
theorem triangularRatioDist_openSquare_neg_I_mul (x y : ℂ) :
    Metric.triangularRatioDist openSquare (-I * x) (-I * y) =
      Metric.triangularRatioDist openSquare x y :=
  triangularRatioDist_openSquare_unit_mul (neg_ne_zero.mpr I_ne_zero) openSquare_neg_I_mul x y

private lemma domainHyperbolicDist_openSquare_involution {a b : ℂ} (hab : a * b = 1)
    (ha_maps : MapsTo (a * ·) openSquare openSquare)
    (hb_maps : MapsTo (b * ·) openSquare openSquare) (x y : ℂ) :
    Complex.domainHyperbolicDist openSquare (a * x) (a * y) =
      Complex.domainHyperbolicDist openSquare x y := by
  by_cases hx : x ∈ openSquare
  · have hdiff_a : DifferentiableOn ℂ (a * ·) openSquare :=
      DifferentiableOn.const_mul differentiableOn_id a
    have hdiff_b : DifferentiableOn ℂ (b * ·) openSquare :=
      DifferentiableOn.const_mul differentiableOn_id b
    have h1 := Complex.domainHyperbolicDist_map_le isHyperbolicOpen_openSquare
      isHyperbolicOpen_openSquare hdiff_a ha_maps hx y
    have h2 := Complex.domainHyperbolicDist_map_le isHyperbolicOpen_openSquare
      isHyperbolicOpen_openSquare hdiff_b hb_maps (ha_maps hx) (a * y)
    have hbx : b * (a * x) = x := by rw [← mul_assoc, mul_comm b a, hab, one_mul]
    have hby : b * (a * y) = y := by rw [← mul_assoc, mul_comm b a, hab, one_mul]
    rw [hbx, hby] at h2
    exact le_antisymm h1 h2
  · have hax : a * x ∉ openSquare := fun h ↦ by
      have := hb_maps h
      dsimp only at this
      rw [← mul_assoc, mul_comm b a, hab, one_mul] at this
      exact hx this
    rw [Complex.domainHyperbolicDist_eq_top_of_notMem_left hax,
      Complex.domainHyperbolicDist_eq_top_of_notMem_left hx]

/-- Negation preserves `Complex.domainHyperbolicDist openSquare`. -/
theorem domainHyperbolicDist_openSquare_neg (x y : ℂ) :
    Complex.domainHyperbolicDist openSquare (-x) (-y) =
      Complex.domainHyperbolicDist openSquare x y := by
  simpa using domainHyperbolicDist_openSquare_involution (a := -1) (b := -1) (by ring)
    (fun z hz ↦ by simpa using neg_mem_openSquare hz)
    (fun z hz ↦ by simpa using neg_mem_openSquare hz) x y

/-- Quarter-turn `I * ·` preserves `Complex.domainHyperbolicDist openSquare`. -/
theorem domainHyperbolicDist_openSquare_I_mul (x y : ℂ) :
    Complex.domainHyperbolicDist openSquare (I * x) (I * y) =
      Complex.domainHyperbolicDist openSquare x y :=
  domainHyperbolicDist_openSquare_involution (a := I) (b := -I) (by simp)
    (fun _ hz ↦ I_mul_mem_openSquare hz) (fun _ hz ↦ neg_I_mul_mem_openSquare hz) x y

/-- Quarter-turn `-I * ·` preserves `Complex.domainHyperbolicDist openSquare`. -/
theorem domainHyperbolicDist_openSquare_neg_I_mul (x y : ℂ) :
    Complex.domainHyperbolicDist openSquare (-I * x) (-I * y) =
      Complex.domainHyperbolicDist openSquare x y :=
  domainHyperbolicDist_openSquare_involution (a := -I) (b := I) (by simp)
    (fun _ hz ↦ neg_I_mul_mem_openSquare hz) (fun _ hz ↦ I_mul_mem_openSquare hz) x y

/-- Any `x ∈ openSquare` is carried into `triangleAOD` by one of the four rotations
`id`, `(-·)`, `(I * ·)`, `(-I * ·)`, preserving `openSquare`, `Metric.triangularRatioDist`,
and `Complex.domainHyperbolicDist`. -/
theorem symm_orbit_triangleAOD {x : ℂ} (hx : x ∈ openSquare) (y : ℂ) :
    ∃ f : ℂ → ℂ, (f = id ∨ f = (-·) ∨ f = (I * ·) ∨ f = (-I * ·)) ∧
      f x ∈ triangleAOD ∧ (y ∈ openSquare → f y ∈ openSquare) ∧
      Metric.triangularRatioDist openSquare (f x) (f y) =
        Metric.triangularRatioDist openSquare x y ∧
      Complex.domainHyperbolicDist openSquare (f x) (f y) =
        Complex.domainHyperbolicDist openSquare x y := by
  have hcases : |x.re| ≤ -x.im ∨ |x.re| ≤ x.im ∨ |x.im| ≤ -x.re ∨ |x.im| ≤ x.re := by
    rcases le_total |x.re| |x.im| with h | h
    · rcases le_total 0 x.im with hi | hi
      · exact Or.inr (Or.inl (h.trans_eq (abs_of_nonneg hi)))
      · exact Or.inl (h.trans_eq (abs_of_nonpos hi))
    · rcases le_total 0 x.re with hr | hr
      · exact Or.inr (Or.inr (Or.inr (h.trans_eq (abs_of_nonneg hr))))
      · exact Or.inr (Or.inr (Or.inl (h.trans_eq (abs_of_nonpos hr))))
  rcases hcases with h1 | h2 | h3 | h4
  · exact ⟨id, Or.inl rfl, ⟨hx, h1⟩, id, rfl, rfl⟩
  · exact ⟨(-·), Or.inr (Or.inl rfl), ⟨neg_mem_openSquare hx, by simpa using h2⟩,
      neg_mem_openSquare, triangularRatioDist_openSquare_neg x y,
      domainHyperbolicDist_openSquare_neg x y⟩
  · exact ⟨(I * ·), Or.inr (Or.inr (Or.inl rfl)),
      ⟨I_mul_mem_openSquare hx, by simpa using h3⟩, I_mul_mem_openSquare,
      triangularRatioDist_openSquare_I_mul x y, domainHyperbolicDist_openSquare_I_mul x y⟩
  · exact ⟨(-I * ·), Or.inr (Or.inr (Or.inr rfl)),
      ⟨neg_I_mul_mem_openSquare hx, by simpa using h4⟩, neg_I_mul_mem_openSquare,
      triangularRatioDist_openSquare_neg_I_mul x y, domainHyperbolicDist_openSquare_neg_I_mul x y⟩

/-! ### 2. Geometric Characterization `IsPQ`, Points `p, q`, Lemma `pq`, and Corollary `cr1` -/

/-- Twice the signed area (2D cross product) `(b - a) × (c - a)` in `ℂ`. -/
def det2 (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

/-- Definitional formula for `det2`. -/
theorem det2_def (a b c : ℂ) :
    det2 a b c = (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) := rfl

/-- Geometric characterization of the characteristic points `(p, q)` associated with `x`:
1. `p, q ∈ openSquare`;
2. `Ap` lies on the ray from `A` symmetric to `Ax` across the diagonal `AC`;
3. `Dq` lies on the ray from `D` symmetric to `Dx` across the diagonal `BD`;
4. `p.im = -x.im` and `q.im = -x.im`. -/
def IsPQ (x p q : ℂ) : Prop :=
  p ∈ openSquare ∧ q ∈ openSquare ∧
    (∃ kp : ℝ, 0 < kp ∧ p - vertexA = (kp : ℂ) * (I * conj (x - vertexA))) ∧
    (∃ kq : ℝ, 0 < kq ∧ q - vertexD = (kq : ℂ) * (-I * conj (x - vertexD))) ∧
    p.im = -x.im ∧ q.im = -x.im

/-- Definitional characterization of `IsPQ`. -/
theorem isPQ_def (x p q : ℂ) :
    IsPQ x p q ↔
      p ∈ openSquare ∧ q ∈ openSquare ∧
        (∃ kp : ℝ, 0 < kp ∧ p - vertexA = (kp : ℂ) * (I * conj (x - vertexA))) ∧
        (∃ kq : ℝ, 0 < kq ∧ q - vertexD = (kq : ℂ) * (-I * conj (x - vertexD))) ∧
        p.im = -x.im ∧ q.im = -x.im := Iff.rfl

/-- Explicit characteristic point `p(x)` for `x ∈ triangleAOD`. -/
noncomputable def pPoint (x : ℂ) : ℂ :=
  ⟨-((-x.im) ^ 2 + x.re) / (1 + x.re), -x.im⟩

/-- Explicit characteristic point `q(x)` for `x ∈ triangleAOD`. -/
noncomputable def qPoint (x : ℂ) : ℂ :=
  ⟨((-x.im) ^ 2 - x.re) / (1 - x.re), -x.im⟩

/-- Definitional formula for `pPoint`. -/
theorem pPoint_def (x : ℂ) : pPoint x = ⟨-((-x.im) ^ 2 + x.re) / (1 + x.re), -x.im⟩ := rfl

/-- Definitional formula for `qPoint`. -/
theorem qPoint_def (x : ℂ) : qPoint x = ⟨((-x.im) ^ 2 - x.re) / (1 - x.re), -x.im⟩ := rfl

/-- Real part of `pPoint x`. -/
@[simp] theorem pPoint_re (x : ℂ) : (pPoint x).re = -((-x.im) ^ 2 + x.re) / (1 + x.re) := rfl

/-- Imaginary part of `pPoint x`. -/
@[simp] theorem pPoint_im (x : ℂ) : (pPoint x).im = -x.im := rfl

/-- Real part of `qPoint x`. -/
@[simp] theorem qPoint_re (x : ℂ) : (qPoint x).re = ((-x.im) ^ 2 - x.re) / (1 - x.re) := rfl

/-- Imaginary part of `qPoint x`. -/
@[simp] theorem qPoint_im (x : ℂ) : (qPoint x).im = -x.im := rfl

/-- For `x ∈ triangleAOD`, `pPoint x` lies in `openSquare`. -/
theorem pPoint_mem_openSquare {x : ℂ} (hx : x ∈ triangleAOD) : pPoint x ∈ openSquare := by
  have ht1 : 0 < 1 + x.re := one_add_re_pos_of_mem_triangleAOD hx
  obtain ⟨ha0, ha1⟩ := neg_im_mem_Ico_of_mem_triangleAOD hx
  have ha_sq : (-x.im) ^ 2 < 1 := by nlinarith
  have hle : -(-x.im) ≤ x.re := (abs_le.mp hx.2).1
  have hsq_pos : 0 < (1 - (-x.im)) ^ 2 := sq_pos_of_pos (sub_pos.mpr ha1)
  rw [mem_openSquare]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [pPoint_re, lt_div_iff₀ ht1]; linarith
  · rw [pPoint_re, div_lt_iff₀ ht1]; nlinarith
  · rw [pPoint_im]; linarith
  · rw [pPoint_im]; exact ha1

/-- For `x ∈ triangleAOD`, `qPoint x` lies in `openSquare`. -/
theorem qPoint_mem_openSquare {x : ℂ} (hx : x ∈ triangleAOD) : qPoint x ∈ openSquare := by
  have ht1 : 0 < 1 - x.re := one_sub_re_pos_of_mem_triangleAOD hx
  obtain ⟨ha0, ha1⟩ := neg_im_mem_Ico_of_mem_triangleAOD hx
  have ha_sq : (-x.im) ^ 2 < 1 := by nlinarith
  have hle : x.re ≤ -x.im := (abs_le.mp hx.2).2
  have hsq_pos : 0 < (1 - (-x.im)) ^ 2 := sq_pos_of_pos (sub_pos.mpr ha1)
  rw [mem_openSquare]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [qPoint_re, lt_div_iff₀ ht1]; nlinarith
  · rw [qPoint_re, div_lt_iff₀ ht1]; linarith
  · rw [qPoint_im]; linarith
  · rw [qPoint_im]; exact ha1

/-- For `x ∈ triangleAOD`, `(pPoint x, qPoint x)` satisfies `IsPQ`. -/
theorem isPQ_pPoint_qPoint {x : ℂ} (hx : x ∈ triangleAOD) :
    IsPQ x (pPoint x) (qPoint x) := by
  have ht1 : 0 < 1 + x.re := one_add_re_pos_of_mem_triangleAOD hx
  have ht2 : 0 < 1 - x.re := one_sub_re_pos_of_mem_triangleAOD hx
  have ha0 : 0 ≤ -x.im := (neg_im_mem_Ico_of_mem_triangleAOD hx).1
  refine ⟨pPoint_mem_openSquare hx, qPoint_mem_openSquare hx, ?_, ?_, rfl, rfl⟩
  · refine ⟨(1 - x.im) / (1 + x.re), div_pos (by linarith) ht1, Complex.ext ?_ ?_⟩
    · simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        conj_re, conj_im, pPoint_re, vertexA_re, vertexA_im]
      field_simp [ht1.ne']; ring
    · simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        conj_re, conj_im, pPoint_im, vertexA_re, vertexA_im]
      field_simp [ht1.ne']; ring
  · refine ⟨(1 - x.im) / (1 - x.re), div_pos (by linarith) ht2, Complex.ext ?_ ?_⟩
    · simp only [sub_re, sub_im, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im,
        I_re, I_im, conj_re, conj_im, qPoint_re, vertexD_re, vertexD_im]
      field_simp [ht2.ne']; ring
    · simp only [sub_re, sub_im, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im,
        I_re, I_im, conj_re, conj_im, qPoint_im, vertexD_re, vertexD_im]
      field_simp [ht2.ne']; ring

/-- **Lemma `pq` (coordinate formulas from geometric characterization)**:
for any `x ∈ triangleAOD` and `(p, q)` satisfying `IsPQ x p q`, `p` and `q` have the explicit
coordinates `pPoint x` and `qPoint x`, with `-x.im ∈ [0, 1)`. -/
theorem lemma_pq {x p q : ℂ} (hx : x ∈ triangleAOD) (hpq : IsPQ x p q) :
    p.re = -((-x.im) ^ 2 + x.re) / (1 + x.re) ∧
      q.re = ((-x.im) ^ 2 - x.re) / (1 - x.re) ∧
      p.im = -x.im ∧ q.im = -x.im ∧ -x.im ∈ Set.Ico (0 : ℝ) 1 := by
  rcases hpq with ⟨_, _, ⟨kp, _, hkp⟩, ⟨kq, _, hkq⟩, hpim, hqim⟩
  have ht1 : 0 < 1 + x.re := one_add_re_pos_of_mem_triangleAOD hx
  have ht2 : 0 < 1 - x.re := one_sub_re_pos_of_mem_triangleAOD hx
  have hkp_re := congrArg Complex.re hkp
  have hkp_im := congrArg Complex.im hkp
  have hkq_re := congrArg Complex.re hkq
  have hkq_im := congrArg Complex.im hkq
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    conj_re, conj_im, vertexA_re, vertexA_im, vertexD_re, vertexD_im,
    neg_re, neg_im] at hkp_re hkp_im hkq_re hkq_im
  have hkp_val : kp = (1 - x.im) / (1 + x.re) := by
    rw [eq_div_iff ht1.ne']; linarith [hpim, hkp_im]
  have hkq_val : kq = (1 - x.im) / (1 - x.re) := by
    rw [eq_div_iff ht2.ne']; linarith [hqim, hkq_im]
  refine ⟨?_, ?_, hpim, hqim, neg_im_mem_Ico_of_mem_triangleAOD hx⟩
  · rw [hkp_val] at hkp_re
    have : p.re = (1 - x.im) * (1 + x.im) / (1 + x.re) - 1 := by
      calc p.re = p.re - (-1) - 1 := by ring
        _ = (1 - x.im) / (1 + x.re) * (0 - (-1) * (x.im - -1)) - 1 := by rw [hkp_re]; ring
        _ = (1 - x.im) * (1 + x.im) / (1 + x.re) - 1 := by ring
    rw [this]; field_simp [ht1.ne']; ring
  · rw [hkq_val] at hkq_re
    have : q.re = -(1 - x.im) * (1 + x.im) / (1 - x.re) + 1 := by
      calc q.re = q.re - 1 + 1 := by ring
        _ = (1 - x.im) / (1 - x.re) * (0 - 1 * (x.im - -1)) + 1 := by rw [hkq_re]; ring
        _ = -(1 - x.im) * (1 + x.im) / (1 - x.re) + 1 := by ring
    rw [this]; field_simp [ht2.ne']; ring

/-- For `x ∈ triangleAOD`, there is a unique pair `(p, q)` satisfying `IsPQ x p q`, namely
`(pPoint x, qPoint x)`. -/
theorem existsUnique_isPQ {x : ℂ} (hx : x ∈ triangleAOD) :
    ∃! pq : ℂ × ℂ, IsPQ x pq.1 pq.2 := by
  refine ⟨(pPoint x, qPoint x), isPQ_pPoint_qPoint hx, ?_⟩
  rintro ⟨p, q⟩ hpq
  obtain ⟨hpre, hqre, hpim, hqim, -⟩ := lemma_pq hx hpq
  exact Prod.ext (Complex.ext hpre hpim) (Complex.ext hqre hqim)

/-- **Corollary `cr1`** for `pPoint` and `qPoint`:
`(1 + t)(1 + b) = 1 - a^2` and `(1 - t)(1 - c) = 1 - a^2`, where `t = x.re`, `a = -x.im`,
`b = (pPoint x).re`, and `c = (qPoint x).re`. -/
theorem corollary_cr1 {x : ℂ} (hx : x ∈ triangleAOD) :
    (1 + x.re) * (1 + (pPoint x).re) = 1 - (-x.im) ^ 2 ∧
      (1 - x.re) * (1 - (qPoint x).re) = 1 - (-x.im) ^ 2 := by
  have ht1 := (one_add_re_pos_of_mem_triangleAOD hx).ne'
  have ht2 := (one_sub_re_pos_of_mem_triangleAOD hx).ne'
  constructor
  · rw [pPoint_re]; field_simp [ht1]; ring
  · rw [qPoint_re]; field_simp [ht2]; ring

/-- **Corollary `cr1`** for any `(p, q)` satisfying `IsPQ x p q`. -/
theorem corollary_cr1_of_isPQ {x p q : ℂ} (hx : x ∈ triangleAOD) (hpq : IsPQ x p q) :
    (1 + x.re) * (1 + p.re) = 1 - (-x.im) ^ 2 ∧
      (1 - x.re) * (1 - q.re) = 1 - (-x.im) ^ 2 := by
  obtain ⟨hpre, hqre, -⟩ := lemma_pq hx hpq
  simpa [hpre, hqre] using corollary_cr1 hx

/-- Difference `(qPoint x).re - (pPoint x).re = 2 * ((-x.im)^2 - x.re^2) / (1 - x.re^2)`. -/
theorem qPoint_re_sub_pPoint_re {x : ℂ} (hx : x ∈ triangleAOD) :
    (qPoint x).re - (pPoint x).re = 2 * ((-x.im) ^ 2 - x.re ^ 2) / (1 - x.re ^ 2) := by
  have ht1 := (one_add_re_pos_of_mem_triangleAOD hx).ne'
  have ht2 := (one_sub_re_pos_of_mem_triangleAOD hx).ne'
  rw [qPoint_re, pPoint_re, div_sub_div _ _ ht2 ht1]
  congr 1 <;> ring

/-- For `x ∈ triangleAOD`, `(pPoint x).re ≤ (qPoint x).re`. -/
theorem pPoint_re_le_qPoint_re {x : ℂ} (hx : x ∈ triangleAOD) :
    (pPoint x).re ≤ (qPoint x).re := by
  rw [← sub_nonneg, qPoint_re_sub_pPoint_re hx]
  have h1 : 0 < 1 - x.re ^ 2 := by
    have := one_add_re_pos_of_mem_triangleAOD hx
    have := one_sub_re_pos_of_mem_triangleAOD hx
    nlinarith
  have h2 : x.re ^ 2 ≤ (-x.im) ^ 2 := by
    rw [← sq_abs x.re]
    exact sq_le_sq' (by linarith [abs_nonneg x.re, hx.2]) hx.2
  exact div_nonneg (by linarith) h1.le

/-- For `x ∈ triangleAOD`, `pPoint x = qPoint x ↔ |x.re| = -x.im` (coinciding on the center
`x = 0` and on the two lower diagonals `|x.re| = -x.im`). -/
theorem pPoint_eq_qPoint_iff {x : ℂ} (hx : x ∈ triangleAOD) :
    pPoint x = qPoint x ↔ |x.re| = -x.im := by
  have h1 : 0 < 1 - x.re ^ 2 := by
    have := one_add_re_pos_of_mem_triangleAOD hx
    have := one_sub_re_pos_of_mem_triangleAOD hx
    nlinarith
  have ha0 : 0 ≤ -x.im := (neg_im_mem_Ico_of_mem_triangleAOD hx).1
  have him : (pPoint x).im = (qPoint x).im := rfl
  rw [Complex.ext_iff, him, eq_self_iff_true, and_true, ← sub_eq_zero,
    show (pPoint x).re - (qPoint x).re = -((qPoint x).re - (pPoint x).re) by ring,
    neg_eq_zero, qPoint_re_sub_pPoint_re hx, div_eq_zero_iff]
  constructor
  · rintro (hnum | hden)
    · have hsq : |x.re| ^ 2 = (-x.im) ^ 2 := by rw [sq_abs]; linarith
      exact (sq_eq_sq₀ (abs_nonneg x.re) ha0).mp hsq
    · linarith
  · intro heq
    left
    have hsq : (-x.im) ^ 2 = x.re ^ 2 := by rw [← heq, sq_abs]
    linarith

/-! ### 3. Separating Segments `Σ₁..Σ₅`, Regions `G₁..G₄`, and Open Interiors -/

/-- Separating segment `Σ₁ = [A, p(x)]` inside the square. -/
noncomputable def segSigma1 (x : ℂ) : Set ℂ := segment ℝ vertexA (pPoint x)

/-- Separating segment `Σ₂ = [B, p(x)]` inside the square. -/
noncomputable def segSigma2 (x : ℂ) : Set ℂ := segment ℝ vertexB (pPoint x)

/-- Separating segment `Σ₃ = [C, q(x)]` inside the square. -/
noncomputable def segSigma3 (x : ℂ) : Set ℂ := segment ℝ vertexC (qPoint x)

/-- Separating segment `Σ₄ = [D, q(x)]` inside the square. -/
noncomputable def segSigma4 (x : ℂ) : Set ℂ := segment ℝ vertexD (qPoint x)

/-- Separating horizontal segment `Σ₅ = [p(x), q(x)]` inside the square. -/
noncomputable def segSigma5 (x : ℂ) : Set ℂ := segment ℝ (pPoint x) (qPoint x)

/-- Union `⋃ k, Σ_k^x` of the five separating segments associated with `x`. -/
noncomputable def sigmaUnion (x : ℂ) : Set ℂ :=
  segSigma1 x ∪ segSigma2 x ∪ segSigma3 x ∪ segSigma4 x ∪ segSigma5 x

/-- Definitional formula for `segSigma1`. -/
theorem segSigma1_def (x : ℂ) : segSigma1 x = segment ℝ vertexA (pPoint x) := rfl

/-- Definitional formula for `segSigma2`. -/
theorem segSigma2_def (x : ℂ) : segSigma2 x = segment ℝ vertexB (pPoint x) := rfl

/-- Definitional formula for `segSigma3`. -/
theorem segSigma3_def (x : ℂ) : segSigma3 x = segment ℝ vertexC (qPoint x) := rfl

/-- Definitional formula for `segSigma4`. -/
theorem segSigma4_def (x : ℂ) : segSigma4 x = segment ℝ vertexD (qPoint x) := rfl

/-- Definitional formula for `segSigma5`. -/
theorem segSigma5_def (x : ℂ) : segSigma5 x = segment ℝ (pPoint x) (qPoint x) := rfl

/-- Definitional formula for `sigmaUnion`. -/
theorem sigmaUnion_def (x : ℂ) :
    sigmaUnion x = segSigma1 x ∪ segSigma2 x ∪ segSigma3 x ∪ segSigma4 x ∪ segSigma5 x := rfl

private lemma vertexA_mem_closure : vertexA ∈ closure openSquare :=
  mem_closure_openSquare_iff_abs.mpr ⟨by simp, by simp⟩

private lemma vertexB_mem_closure : vertexB ∈ closure openSquare :=
  mem_closure_openSquare_iff_abs.mpr ⟨by simp, by simp⟩

private lemma vertexC_mem_closure : vertexC ∈ closure openSquare :=
  mem_closure_openSquare_iff_abs.mpr ⟨by simp, by simp⟩

private lemma vertexD_mem_closure : vertexD ∈ closure openSquare :=
  mem_closure_openSquare_iff_abs.mpr ⟨by simp, by simp⟩

/-- `segSigma1 x` lies in `closure openSquare` for `x ∈ triangleAOD`. -/
theorem segSigma1_subset_closure_openSquare {x : ℂ} (hx : x ∈ triangleAOD) :
    segSigma1 x ⊆ closure openSquare :=
  convex_openSquare.closure.segment_subset vertexA_mem_closure
    (subset_closure (pPoint_mem_openSquare hx))

/-- `segSigma2 x` lies in `closure openSquare` for `x ∈ triangleAOD`. -/
theorem segSigma2_subset_closure_openSquare {x : ℂ} (hx : x ∈ triangleAOD) :
    segSigma2 x ⊆ closure openSquare :=
  convex_openSquare.closure.segment_subset vertexB_mem_closure
    (subset_closure (pPoint_mem_openSquare hx))

/-- `segSigma3 x` lies in `closure openSquare` for `x ∈ triangleAOD`. -/
theorem segSigma3_subset_closure_openSquare {x : ℂ} (hx : x ∈ triangleAOD) :
    segSigma3 x ⊆ closure openSquare :=
  convex_openSquare.closure.segment_subset vertexC_mem_closure
    (subset_closure (qPoint_mem_openSquare hx))

/-- `segSigma4 x` lies in `closure openSquare` for `x ∈ triangleAOD`. -/
theorem segSigma4_subset_closure_openSquare {x : ℂ} (hx : x ∈ triangleAOD) :
    segSigma4 x ⊆ closure openSquare :=
  convex_openSquare.closure.segment_subset vertexD_mem_closure
    (subset_closure (qPoint_mem_openSquare hx))

/-- `segSigma5 x` lies in `openSquare` for `x ∈ triangleAOD`. -/
theorem segSigma5_subset_openSquare {x : ℂ} (hx : x ∈ triangleAOD) :
    segSigma5 x ⊆ openSquare :=
  convex_openSquare.segment_subset (pPoint_mem_openSquare hx) (qPoint_mem_openSquare hx)

private lemma mem_segment_iff_det2_of_im_lt {a b y : ℂ} (hab : a.im < b.im) :
    y ∈ segment ℝ a b ↔ det2 a b y = 0 ∧ a.im ≤ y.im ∧ y.im ≤ b.im := by
  rw [segment_eq_image]
  have hpos : 0 < b.im - a.im := sub_pos.mpr hab
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hre : ((1 - t) • a + t • b).re = (1 - t) * a.re + t * b.re := by simp [real_smul]
    have him : ((1 - t) • a + t • b).im = (1 - t) * a.im + t * b.im := by simp [real_smul]
    exact ⟨by rw [det2_def, hre, him]; ring, by rw [him]; nlinarith, by rw [him]; nlinarith⟩
  · rintro ⟨hdet, h1, h2⟩
    let t : ℝ := (y.im - a.im) / (b.im - a.im)
    refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr h1) hpos.le, (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
    refine Complex.ext ?_ ?_
    · have hre : ((1 - t) • a + t • b).re = (1 - t) * a.re + t * b.re := by simp [real_smul]
      rw [hre]; apply mul_right_cancel₀ hpos.ne'; dsimp only [t]
      rw [det2_def] at hdet; field_simp [hpos.ne']; linarith
    · have him : ((1 - t) • a + t • b).im = (1 - t) * a.im + t * b.im := by simp [real_smul]
      rw [him]; dsimp only [t]; field_simp [hpos.ne']; ring

private lemma det2_swap (a b y : ℂ) : det2 b a y = -det2 a b y := by
  simp only [det2_def]; ring

/-- Characterization of `y ∈ segSigma1 x` for `y ∈ closure openSquare`. -/
theorem mem_segSigma1_iff_of_mem_closure {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy : y ∈ closure openSquare) :
    y ∈ segSigma1 x ↔ det2 vertexA (pPoint x) y = 0 ∧ y.im ≤ -x.im := by
  have him : vertexA.im < (pPoint x).im := by
    simp; linarith [(neg_im_mem_Ico_of_mem_triangleAOD hx).1]
  have hy_lo : vertexA.im ≤ y.im := by
    simp [(abs_le.mp (mem_closure_openSquare_iff_abs.mp hy).2).1]
  rw [segSigma1_def, mem_segment_iff_det2_of_im_lt him, pPoint_im]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hy_lo, h.2⟩⟩

/-- Characterization of `y ∈ segSigma2 x` for `y ∈ closure openSquare`. -/
theorem mem_segSigma2_iff_of_mem_closure {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy : y ∈ closure openSquare) :
    y ∈ segSigma2 x ↔ det2 vertexB (pPoint x) y = 0 ∧ -x.im ≤ y.im := by
  have him : (pPoint x).im < vertexB.im := by
    simp only [pPoint_im, vertexB_im]; exact (neg_im_mem_Ico_of_mem_triangleAOD hx).2
  have hy_hi : y.im ≤ vertexB.im := by
    simp [(abs_le.mp (mem_closure_openSquare_iff_abs.mp hy).2).2]
  rw [segSigma2_def, segment_symm, mem_segment_iff_det2_of_im_lt him, det2_swap, neg_eq_zero,
    pPoint_im]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hy_hi⟩⟩

/-- Characterization of `y ∈ segSigma3 x` for `y ∈ closure openSquare`. -/
theorem mem_segSigma3_iff_of_mem_closure {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy : y ∈ closure openSquare) :
    y ∈ segSigma3 x ↔ det2 vertexC (qPoint x) y = 0 ∧ -x.im ≤ y.im := by
  have him : (qPoint x).im < vertexC.im := by
    simp only [qPoint_im, vertexC_im]; exact (neg_im_mem_Ico_of_mem_triangleAOD hx).2
  have hy_hi : y.im ≤ vertexC.im := by
    simp [(abs_le.mp (mem_closure_openSquare_iff_abs.mp hy).2).2]
  rw [segSigma3_def, segment_symm, mem_segment_iff_det2_of_im_lt him, det2_swap, neg_eq_zero,
    qPoint_im]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hy_hi⟩⟩

/-- Characterization of `y ∈ segSigma4 x` for `y ∈ closure openSquare`. -/
theorem mem_segSigma4_iff_of_mem_closure {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy : y ∈ closure openSquare) :
    y ∈ segSigma4 x ↔ det2 vertexD (qPoint x) y = 0 ∧ y.im ≤ -x.im := by
  have him : vertexD.im < (qPoint x).im := by
    simp; linarith [(neg_im_mem_Ico_of_mem_triangleAOD hx).1]
  have hy_lo : vertexD.im ≤ y.im := by
    simp [(abs_le.mp (mem_closure_openSquare_iff_abs.mp hy).2).1]
  rw [segSigma4_def, mem_segment_iff_det2_of_im_lt him, qPoint_im]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hy_lo, h.2⟩⟩

/-- Characterization of `y ∈ segSigma5 x` for `x ∈ triangleAOD`. -/
theorem mem_segSigma5_iff {x y : ℂ} (hx : x ∈ triangleAOD) :
    y ∈ segSigma5 x ↔ (pPoint x).re ≤ y.re ∧ y.re ≤ (qPoint x).re ∧ y.im = -x.im := by
  rw [segSigma5_def, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hpq := pPoint_re_le_qPoint_re hx
    have hre : ((1 - t) • pPoint x + t • qPoint x).re =
        (1 - t) * (pPoint x).re + t * (qPoint x).re := by simp [real_smul]
    have him : ((1 - t) • pPoint x + t • qPoint x).im = (1 - t) * (-x.im) + t * (-x.im) := by
      simp [real_smul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]; nlinarith
    · rw [hre]; nlinarith
    · rw [him]; ring
  · rintro ⟨h1, h2, him⟩
    rcases eq_or_lt_of_le (pPoint_re_le_qPoint_re hx) with heq | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ext ?_ ?_⟩
      · simp only [sub_zero, one_smul, zero_smul, add_zero]; linarith
      · simp only [sub_zero, one_smul, zero_smul, add_zero, pPoint_im, him]
    · have hpos : 0 < (qPoint x).re - (pPoint x).re := sub_pos.mpr hlt
      let t : ℝ := (y.re - (pPoint x).re) / ((qPoint x).re - (pPoint x).re)
      refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr h1) hpos.le, (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      refine Complex.ext ?_ ?_
      · have hre : ((1 - t) • pPoint x + t • qPoint x).re =
            (1 - t) * (pPoint x).re + t * (qPoint x).re := by simp [real_smul]
        rw [hre]; dsimp only [t]; field_simp [hpos.ne']; ring
      · have him' : ((1 - t) • pPoint x + t • qPoint x).im =
            (1 - t) * (-x.im) + t * (-x.im) := by simp [real_smul]
        rw [him', him]; ring

/-- Closed-in-square region `G₁(x)` adjacent to side `AD`. -/
def regionG1 (x : ℂ) : Set ℂ :=
  {y ∈ openSquare | det2 vertexA (pPoint x) y ≤ 0 ∧ 0 ≤ det2 vertexD (qPoint x) y ∧ y.im ≤ -x.im}

/-- Closed-in-square region `G₂(x)` adjacent to side `AB`. -/
def regionG2 (x : ℂ) : Set ℂ :=
  {y ∈ openSquare | 0 ≤ det2 vertexA (pPoint x) y ∧ det2 vertexB (pPoint x) y ≤ 0}

/-- Closed-in-square region `G₃(x)` adjacent to side `BC`. -/
def regionG3 (x : ℂ) : Set ℂ :=
  {y ∈ openSquare | 0 ≤ det2 vertexB (pPoint x) y ∧ det2 vertexC (qPoint x) y ≤ 0 ∧ -x.im ≤ y.im}

/-- Closed-in-square region `G₄(x)` adjacent to side `CD`. -/
def regionG4 (x : ℂ) : Set ℂ :=
  {y ∈ openSquare | 0 ≤ det2 vertexC (qPoint x) y ∧ det2 vertexD (qPoint x) y ≤ 0}

/-- Open interior `openG1 x` of region `G₁(x)`. -/
def openG1 (x : ℂ) : Set ℂ :=
  {y ∈ openSquare | det2 vertexA (pPoint x) y < 0 ∧ 0 < det2 vertexD (qPoint x) y ∧ y.im < -x.im}

/-- Open interior `openG2 x` of region `G₂(x)`. -/
def openG2 (x : ℂ) : Set ℂ :=
  {y ∈ openSquare | 0 < det2 vertexA (pPoint x) y ∧ det2 vertexB (pPoint x) y < 0}

/-- Open interior `openG3 x` of region `G₃(x)`. -/
def openG3 (x : ℂ) : Set ℂ :=
  {y ∈ openSquare | 0 < det2 vertexB (pPoint x) y ∧ det2 vertexC (qPoint x) y < 0 ∧ -x.im < y.im}

/-- Open interior `openG4 x` of region `G₄(x)`. -/
def openG4 (x : ℂ) : Set ℂ :=
  {y ∈ openSquare | 0 < det2 vertexC (qPoint x) y ∧ det2 vertexD (qPoint x) y < 0}

/-- Definitional characterization of `regionG1`. -/
theorem regionG1_def (x : ℂ) : regionG1 x =
    {y ∈ openSquare |
      det2 vertexA (pPoint x) y ≤ 0 ∧ 0 ≤ det2 vertexD (qPoint x) y ∧ y.im ≤ -x.im} := rfl

/-- Definitional characterization of `regionG2`. -/
theorem regionG2_def (x : ℂ) : regionG2 x =
    {y ∈ openSquare | 0 ≤ det2 vertexA (pPoint x) y ∧ det2 vertexB (pPoint x) y ≤ 0} := rfl

/-- Definitional characterization of `regionG3`. -/
theorem regionG3_def (x : ℂ) : regionG3 x =
    {y ∈ openSquare |
      0 ≤ det2 vertexB (pPoint x) y ∧ det2 vertexC (qPoint x) y ≤ 0 ∧ -x.im ≤ y.im} := rfl

/-- Definitional characterization of `regionG4`. -/
theorem regionG4_def (x : ℂ) : regionG4 x =
    {y ∈ openSquare | 0 ≤ det2 vertexC (qPoint x) y ∧ det2 vertexD (qPoint x) y ≤ 0} := rfl

/-- Definitional characterization of `openG1`. -/
theorem openG1_def (x : ℂ) : openG1 x =
    {y ∈ openSquare |
      det2 vertexA (pPoint x) y < 0 ∧ 0 < det2 vertexD (qPoint x) y ∧ y.im < -x.im} := rfl

/-- Definitional characterization of `openG2`. -/
theorem openG2_def (x : ℂ) : openG2 x =
    {y ∈ openSquare | 0 < det2 vertexA (pPoint x) y ∧ det2 vertexB (pPoint x) y < 0} := rfl

/-- Definitional characterization of `openG3`. -/
theorem openG3_def (x : ℂ) : openG3 x =
    {y ∈ openSquare |
      0 < det2 vertexB (pPoint x) y ∧ det2 vertexC (qPoint x) y < 0 ∧ -x.im < y.im} := rfl

/-- Definitional characterization of `openG4`. -/
theorem openG4_def (x : ℂ) : openG4 x =
    {y ∈ openSquare | 0 < det2 vertexC (qPoint x) y ∧ det2 vertexD (qPoint x) y < 0} := rfl

/-- Membership characterization for `regionG1`. -/
@[simp, grind =] theorem mem_regionG1 {x y : ℂ} : y ∈ regionG1 x ↔
    y ∈ openSquare ∧ det2 vertexA (pPoint x) y ≤ 0 ∧
      0 ≤ det2 vertexD (qPoint x) y ∧ y.im ≤ -x.im := Iff.rfl

/-- Membership characterization for `regionG2`. -/
@[simp, grind =] theorem mem_regionG2 {x y : ℂ} : y ∈ regionG2 x ↔
    y ∈ openSquare ∧ 0 ≤ det2 vertexA (pPoint x) y ∧ det2 vertexB (pPoint x) y ≤ 0 := Iff.rfl

/-- Membership characterization for `regionG3`. -/
@[simp, grind =] theorem mem_regionG3 {x y : ℂ} : y ∈ regionG3 x ↔
    y ∈ openSquare ∧ 0 ≤ det2 vertexB (pPoint x) y ∧
      det2 vertexC (qPoint x) y ≤ 0 ∧ -x.im ≤ y.im := Iff.rfl

/-- Membership characterization for `regionG4`. -/
@[simp, grind =] theorem mem_regionG4 {x y : ℂ} : y ∈ regionG4 x ↔
    y ∈ openSquare ∧ 0 ≤ det2 vertexC (qPoint x) y ∧ det2 vertexD (qPoint x) y ≤ 0 := Iff.rfl

/-- Membership characterization for `openG1`. -/
@[simp, grind =] theorem mem_openG1 {x y : ℂ} : y ∈ openG1 x ↔
    y ∈ openSquare ∧ det2 vertexA (pPoint x) y < 0 ∧
      0 < det2 vertexD (qPoint x) y ∧ y.im < -x.im := Iff.rfl

/-- Membership characterization for `openG2`. -/
@[simp, grind =] theorem mem_openG2 {x y : ℂ} : y ∈ openG2 x ↔
    y ∈ openSquare ∧ 0 < det2 vertexA (pPoint x) y ∧ det2 vertexB (pPoint x) y < 0 := Iff.rfl

/-- Membership characterization for `openG3`. -/
@[simp, grind =] theorem mem_openG3 {x y : ℂ} : y ∈ openG3 x ↔
    y ∈ openSquare ∧ 0 < det2 vertexB (pPoint x) y ∧
      det2 vertexC (qPoint x) y < 0 ∧ -x.im < y.im := Iff.rfl

/-- Membership characterization for `openG4`. -/
@[simp, grind =] theorem mem_openG4 {x y : ℂ} : y ∈ openG4 x ↔
    y ∈ openSquare ∧ 0 < det2 vertexC (qPoint x) y ∧ det2 vertexD (qPoint x) y < 0 := Iff.rfl

/-- Inclusion `openG1 x ⊆ regionG1 x`. -/
theorem openG1_subset_regionG1 (x : ℂ) : openG1 x ⊆ regionG1 x :=
  fun _ ⟨hy, h1, h2, h3⟩ ↦ ⟨hy, h1.le, h2.le, h3.le⟩

/-- Inclusion `openG2 x ⊆ regionG2 x`. -/
theorem openG2_subset_regionG2 (x : ℂ) : openG2 x ⊆ regionG2 x :=
  fun _ ⟨hy, h1, h2⟩ ↦ ⟨hy, h1.le, h2.le⟩

/-- Inclusion `openG3 x ⊆ regionG3 x`. -/
theorem openG3_subset_regionG3 (x : ℂ) : openG3 x ⊆ regionG3 x :=
  fun _ ⟨hy, h1, h2, h3⟩ ↦ ⟨hy, h1.le, h2.le, h3.le⟩

/-- Inclusion `openG4 x ⊆ regionG4 x`. -/
theorem openG4_subset_regionG4 (x : ℂ) : openG4 x ⊆ regionG4 x :=
  fun _ ⟨hy, h1, h2⟩ ↦ ⟨hy, h1.le, h2.le⟩

/-- Inclusion `regionG1 x ⊆ openSquare`. -/
theorem regionG1_subset_openSquare (x : ℂ) : regionG1 x ⊆ openSquare := fun _ h ↦ h.1

/-- Inclusion `regionG2 x ⊆ openSquare`. -/
theorem regionG2_subset_openSquare (x : ℂ) : regionG2 x ⊆ openSquare := fun _ h ↦ h.1

/-- Inclusion `regionG3 x ⊆ openSquare`. -/
theorem regionG3_subset_openSquare (x : ℂ) : regionG3 x ⊆ openSquare := fun _ h ↦ h.1

/-- Inclusion `regionG4 x ⊆ openSquare`. -/
theorem regionG4_subset_openSquare (x : ℂ) : regionG4 x ⊆ openSquare := fun _ h ↦ h.1

private lemma continuous_det2_right (a b : ℂ) : Continuous (det2 a b) := by
  have h : det2 a b = fun c ↦
      (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) := rfl
  rw [h]; fun_prop

/-- `openG1 x` is open in `ℂ`. -/
theorem isOpen_openG1 (x : ℂ) : IsOpen (openG1 x) := by
  have h : openG1 x = openSquare ∩ {y | det2 vertexA (pPoint x) y < 0} ∩
      {y | 0 < det2 vertexD (qPoint x) y} ∩ {y | y.im < -x.im} := by
    ext y; simp [mem_openG1, and_assoc]
  rw [h]
  exact ((isOpen_openSquare.inter (isOpen_lt (continuous_det2_right _ _) continuous_const)).inter
    (isOpen_lt continuous_const (continuous_det2_right _ _))).inter
    (isOpen_lt Complex.continuous_im continuous_const)

/-- `openG2 x` is open in `ℂ`. -/
theorem isOpen_openG2 (x : ℂ) : IsOpen (openG2 x) := by
  have h : openG2 x = openSquare ∩ {y | 0 < det2 vertexA (pPoint x) y} ∩
      {y | det2 vertexB (pPoint x) y < 0} := by
    ext y; simp [mem_openG2, and_assoc]
  rw [h]
  exact (isOpen_openSquare.inter (isOpen_lt continuous_const (continuous_det2_right _ _))).inter
    (isOpen_lt (continuous_det2_right _ _) continuous_const)

/-- `openG3 x` is open in `ℂ`. -/
theorem isOpen_openG3 (x : ℂ) : IsOpen (openG3 x) := by
  have h : openG3 x = openSquare ∩ {y | 0 < det2 vertexB (pPoint x) y} ∩
      {y | det2 vertexC (qPoint x) y < 0} ∩ {y | -x.im < y.im} := by
    ext y; simp [mem_openG3, and_assoc]
  rw [h]
  exact ((isOpen_openSquare.inter (isOpen_lt continuous_const (continuous_det2_right _ _))).inter
    (isOpen_lt (continuous_det2_right _ _) continuous_const)).inter
    (isOpen_lt continuous_const Complex.continuous_im)

/-- `openG4 x` is open in `ℂ`. -/
theorem isOpen_openG4 (x : ℂ) : IsOpen (openG4 x) := by
  have h : openG4 x = openSquare ∩ {y | 0 < det2 vertexC (qPoint x) y} ∩
      {y | det2 vertexD (qPoint x) y < 0} := by
    ext y; simp [mem_openG4, and_assoc]
  rw [h]
  exact (isOpen_openSquare.inter (isOpen_lt continuous_const (continuous_det2_right _ _))).inter
    (isOpen_lt (continuous_det2_right _ _) continuous_const)

/-- Exact bilinear formula for `det2 vertexA (pPoint x) y`. -/
theorem det2_vertexA_pPoint_eq {x : ℂ} (hx : 1 + x.re ≠ 0) (y : ℂ) :
    det2 vertexA (pPoint x) y =
      (1 - x.im) / (1 + x.re) * ((1 + x.im) * (1 + y.im) - (1 + x.re) * (1 + y.re)) := by
  rw [det2_def, vertexA_re, vertexA_im, pPoint_re, pPoint_im]
  field_simp [hx]; ring

/-- Exact bilinear formula for `det2 vertexB (pPoint x) y`. -/
theorem det2_vertexB_pPoint_eq {x : ℂ} (hx : 1 + x.re ≠ 0) (y : ℂ) :
    det2 vertexB (pPoint x) y =
      (1 + x.im) / (1 + x.re) * ((1 + x.re) * (1 + y.re) - (1 - x.im) * (1 - y.im)) := by
  rw [det2_def, vertexB_re, vertexB_im, pPoint_re, pPoint_im]
  field_simp [hx]; ring

/-- Exact bilinear formula for `det2 vertexC (qPoint x) y`. -/
theorem det2_vertexC_qPoint_eq {x : ℂ} (hx : 1 - x.re ≠ 0) (y : ℂ) :
    det2 vertexC (qPoint x) y =
      (1 + x.im) / (1 - x.re) * ((1 - x.im) * (1 - y.im) - (1 - x.re) * (1 - y.re)) := by
  rw [det2_def, vertexC_re, vertexC_im, qPoint_re, qPoint_im]
  field_simp [hx]; ring

/-- Exact bilinear formula for `det2 vertexD (qPoint x) y`. -/
theorem det2_vertexD_qPoint_eq {x : ℂ} (hx : 1 - x.re ≠ 0) (y : ℂ) :
    det2 vertexD (qPoint x) y =
      (1 - x.im) / (1 - x.re) * ((1 - x.re) * (1 - y.re) - (1 + x.im) * (1 + y.im)) := by
  rw [det2_def, vertexD_re, vertexD_im, qPoint_re, qPoint_im]
  field_simp [hx]; ring

private lemma det2_shift_real (a b y : ℂ) (δ : ℝ) :
    det2 a b (y + (δ : ℂ)) = det2 a b y - δ * (b.im - a.im) := by
  simp [det2_def]; ring

private lemma det2_lt_zero_of_ball {S : Set ℂ} {a b y : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball y ε ⊆ S) (hs : ∀ z ∈ S, det2 a b z ≤ 0) (hc : b.im - a.im ≠ 0) :
    det2 a b y < 0 := by
  refine lt_of_le_of_ne (hs y (hball (Metric.mem_ball_self hε))) fun heq ↦ ?_
  let δ : ℝ := if 0 < b.im - a.im then -(ε / 2) else ε / 2
  have hmem : y + (δ : ℂ) ∈ Metric.ball y ε := by
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, δ]
    split_ifs <;> simp [abs_of_pos (half_pos hε), half_lt_self hε]
  have hle := hs _ (hball hmem)
  rw [det2_shift_real, heq] at hle
  dsimp only [δ] at hle
  split_ifs at hle with hpos
  · nlinarith
  · have hneg : b.im - a.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc
    nlinarith

private lemma zero_lt_det2_of_ball {S : Set ℂ} {a b y : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball y ε ⊆ S) (hs : ∀ z ∈ S, 0 ≤ det2 a b z) (hc : b.im - a.im ≠ 0) :
    0 < det2 a b y := by
  refine lt_of_le_of_ne (hs y (hball (Metric.mem_ball_self hε))) fun heq ↦ ?_
  let δ : ℝ := if 0 < b.im - a.im then ε / 2 else -(ε / 2)
  have hmem : y + (δ : ℂ) ∈ Metric.ball y ε := by
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, δ]
    split_ifs <;> simp [abs_of_pos (half_pos hε), half_lt_self hε]
  have hle := hs _ (hball hmem)
  rw [det2_shift_real, ← heq] at hle
  dsimp only [δ] at hle
  split_ifs at hle with hpos
  · nlinarith
  · have hneg : b.im - a.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc
    nlinarith

/-- For `x ∈ triangleAOD`, `interior (regionG1 x) = openG1 x`. -/
theorem interior_regionG1 {x : ℂ} (hx : x ∈ triangleAOD) :
    interior (regionG1 x) = openG1 x := by
  refine le_antisymm ?_ (interior_maximal (openG1_subset_regionG1 x) (isOpen_openG1 x))
  intro y hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hsub : Metric.ball y ε ⊆ regionG1 x := hball.trans interior_subset
  have h1 := one_sub_im_pos_of_mem_triangleAOD hx
  refine ⟨(interior_subset hy).1,
    det2_lt_zero_of_ball hε hsub (fun _ h ↦ h.2.1) (by simp; linarith),
    zero_lt_det2_of_ball hε hsub (fun _ h ↦ h.2.2.1) (by simp; linarith),
    lt_of_le_of_ne (interior_subset hy).2.2.2 fun heq ↦ ?_⟩
  have hmem : y + ((ε / 2 : ℝ) : ℂ) * I ∈ Metric.ball y ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hε
  have hzm := (hsub hmem).2.2.2
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero, mul_one,
    add_zero] at hzm
  linarith

/-- For `x ∈ triangleAOD`, `interior (regionG2 x) = openG2 x`. -/
theorem interior_regionG2 {x : ℂ} (hx : x ∈ triangleAOD) :
    interior (regionG2 x) = openG2 x := by
  refine le_antisymm ?_ (interior_maximal (openG2_subset_regionG2 x) (isOpen_openG2 x))
  intro y hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hsub : Metric.ball y ε ⊆ regionG2 x := hball.trans interior_subset
  have h1 := one_sub_im_pos_of_mem_triangleAOD hx
  have h2 := one_add_im_pos_of_mem_triangleAOD hx
  exact ⟨(interior_subset hy).1,
    zero_lt_det2_of_ball hε hsub (fun _ h ↦ h.2.1) (by simp; linarith),
    det2_lt_zero_of_ball hε hsub (fun _ h ↦ h.2.2) (by simp; linarith)⟩

/-- For `x ∈ triangleAOD`, `interior (regionG3 x) = openG3 x`. -/
theorem interior_regionG3 {x : ℂ} (hx : x ∈ triangleAOD) :
    interior (regionG3 x) = openG3 x := by
  refine le_antisymm ?_ (interior_maximal (openG3_subset_regionG3 x) (isOpen_openG3 x))
  intro y hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hsub : Metric.ball y ε ⊆ regionG3 x := hball.trans interior_subset
  have h2 := one_add_im_pos_of_mem_triangleAOD hx
  refine ⟨(interior_subset hy).1,
    zero_lt_det2_of_ball hε hsub (fun _ h ↦ h.2.1) (by simp; linarith),
    det2_lt_zero_of_ball hε hsub (fun _ h ↦ h.2.2.1) (by simp; linarith),
    lt_of_le_of_ne (interior_subset hy).2.2.2 fun heq ↦ ?_⟩
  have hmem : y + ((-(ε / 2) : ℝ) : ℂ) * I ∈ Metric.ball y ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hzm := (hsub hmem).2.2.2
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero, mul_one,
    add_zero] at hzm
  linarith

/-- For `x ∈ triangleAOD`, `interior (regionG4 x) = openG4 x`. -/
theorem interior_regionG4 {x : ℂ} (hx : x ∈ triangleAOD) :
    interior (regionG4 x) = openG4 x := by
  refine le_antisymm ?_ (interior_maximal (openG4_subset_regionG4 x) (isOpen_openG4 x))
  intro y hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hsub : Metric.ball y ε ⊆ regionG4 x := hball.trans interior_subset
  have h1 := one_sub_im_pos_of_mem_triangleAOD hx
  have h2 := one_add_im_pos_of_mem_triangleAOD hx
  exact ⟨(interior_subset hy).1,
    zero_lt_det2_of_ball hε hsub (fun _ h ↦ h.2.1) (by simp; linarith),
    det2_lt_zero_of_ball hε hsub (fun _ h ↦ h.2.2) (by simp; linarith)⟩

private lemma closure_openG1_subset {x : ℂ} :
    closure (openG1 x) ⊆
      {y ∈ closure openSquare |
        det2 vertexA (pPoint x) y ≤ 0 ∧ 0 ≤ det2 vertexD (qPoint x) y ∧ y.im ≤ -x.im} := by
  have heq : {y ∈ closure openSquare |
      det2 vertexA (pPoint x) y ≤ 0 ∧ 0 ≤ det2 vertexD (qPoint x) y ∧ y.im ≤ -x.im} =
      closure openSquare ∩ {y | det2 vertexA (pPoint x) y ≤ 0} ∩
        {y | 0 ≤ det2 vertexD (qPoint x) y} ∩ {y | y.im ≤ -x.im} := by
    ext y
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  refine closure_minimal (fun _ hy ↦ ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩)
    (heq ▸ (((isClosed_closure.inter
        (isClosed_le (continuous_det2_right _ _) continuous_const)).inter
      (isClosed_le continuous_const (continuous_det2_right _ _))).inter
      (isClosed_le Complex.continuous_im continuous_const)))

private lemma closure_openG2_subset {x : ℂ} :
    closure (openG2 x) ⊆
      {y ∈ closure openSquare | 0 ≤ det2 vertexA (pPoint x) y ∧ det2 vertexB (pPoint x) y ≤ 0} := by
  have heq : {y ∈ closure openSquare |
      0 ≤ det2 vertexA (pPoint x) y ∧ det2 vertexB (pPoint x) y ≤ 0} =
      closure openSquare ∩ {y | 0 ≤ det2 vertexA (pPoint x) y} ∩
        {y | det2 vertexB (pPoint x) y ≤ 0} := by
    ext y
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  refine closure_minimal (fun _ hy ↦ ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩)
    (heq ▸ (isClosed_closure.inter (isClosed_le continuous_const (continuous_det2_right _ _))).inter
      (isClosed_le (continuous_det2_right _ _) continuous_const))

private lemma closure_openG3_subset {x : ℂ} :
    closure (openG3 x) ⊆
      {y ∈ closure openSquare |
        0 ≤ det2 vertexB (pPoint x) y ∧ det2 vertexC (qPoint x) y ≤ 0 ∧ -x.im ≤ y.im} := by
  have heq : {y ∈ closure openSquare |
      0 ≤ det2 vertexB (pPoint x) y ∧ det2 vertexC (qPoint x) y ≤ 0 ∧ -x.im ≤ y.im} =
      closure openSquare ∩ {y | 0 ≤ det2 vertexB (pPoint x) y} ∩
        {y | det2 vertexC (qPoint x) y ≤ 0} ∩ {y | -x.im ≤ y.im} := by
    ext y
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  refine closure_minimal (fun _ hy ↦ ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩)
    (heq ▸ (((isClosed_closure.inter
        (isClosed_le continuous_const (continuous_det2_right _ _))).inter
      (isClosed_le (continuous_det2_right _ _) continuous_const)).inter
      (isClosed_le continuous_const Complex.continuous_im)))

private lemma closure_openG4_subset {x : ℂ} :
    closure (openG4 x) ⊆
      {y ∈ closure openSquare | 0 ≤ det2 vertexC (qPoint x) y ∧ det2 vertexD (qPoint x) y ≤ 0} := by
  have heq : {y ∈ closure openSquare |
      0 ≤ det2 vertexC (qPoint x) y ∧ det2 vertexD (qPoint x) y ≤ 0} =
      closure openSquare ∩ {y | 0 ≤ det2 vertexC (qPoint x) y} ∩
        {y | det2 vertexD (qPoint x) y ≤ 0} := by
    ext y
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  refine closure_minimal (fun _ hy ↦ ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩)
    (heq ▸ (isClosed_closure.inter (isClosed_le continuous_const (continuous_det2_right _ _))).inter
      (isClosed_le (continuous_det2_right _ _) continuous_const))

private lemma mul_nonpos_iff_left_pos {c u : ℝ} (hc : 0 < c) : c * u ≤ 0 ↔ u ≤ 0 := by
  simpa only [mul_zero] using mul_le_mul_iff_of_pos_left hc (b := u) (c := 0)

private lemma mul_nonneg_iff_left_pos {c u : ℝ} (hc : 0 < c) : 0 ≤ c * u ↔ 0 ≤ u := by
  simpa only [mul_zero] using mul_le_mul_iff_of_pos_left hc (b := 0) (c := u)

private lemma det2_A_le_zero_iff {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    det2 vertexA (pPoint x) y ≤ 0 ↔ (1 + x.im) * (1 + y.im) ≤ (1 + x.re) * (1 + y.re) := by
  have h1 := one_add_re_pos_of_mem_triangleAOD hx
  have h2 := one_sub_im_pos_of_mem_triangleAOD hx
  rw [det2_vertexA_pPoint_eq h1.ne', mul_nonpos_iff_left_pos (div_pos h2 h1), sub_nonpos]

private lemma zero_le_det2_A_iff {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    0 ≤ det2 vertexA (pPoint x) y ↔ (1 + x.re) * (1 + y.re) ≤ (1 + x.im) * (1 + y.im) := by
  have h1 := one_add_re_pos_of_mem_triangleAOD hx
  have h2 := one_sub_im_pos_of_mem_triangleAOD hx
  rw [det2_vertexA_pPoint_eq h1.ne', mul_nonneg_iff_left_pos (div_pos h2 h1), sub_nonneg]

private lemma det2_B_le_zero_iff {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    det2 vertexB (pPoint x) y ≤ 0 ↔ (1 + x.re) * (1 + y.re) ≤ (1 - x.im) * (1 - y.im) := by
  have h1 := one_add_re_pos_of_mem_triangleAOD hx
  have h2 := one_add_im_pos_of_mem_triangleAOD hx
  rw [det2_vertexB_pPoint_eq h1.ne', mul_nonpos_iff_left_pos (div_pos h2 h1), sub_nonpos]

private lemma zero_le_det2_B_iff {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    0 ≤ det2 vertexB (pPoint x) y ↔ (1 - x.im) * (1 - y.im) ≤ (1 + x.re) * (1 + y.re) := by
  have h1 := one_add_re_pos_of_mem_triangleAOD hx
  have h2 := one_add_im_pos_of_mem_triangleAOD hx
  rw [det2_vertexB_pPoint_eq h1.ne', mul_nonneg_iff_left_pos (div_pos h2 h1), sub_nonneg]

private lemma det2_C_le_zero_iff {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    det2 vertexC (qPoint x) y ≤ 0 ↔ (1 - x.im) * (1 - y.im) ≤ (1 - x.re) * (1 - y.re) := by
  have h1 := one_sub_re_pos_of_mem_triangleAOD hx
  have h2 := one_add_im_pos_of_mem_triangleAOD hx
  rw [det2_vertexC_qPoint_eq h1.ne', mul_nonpos_iff_left_pos (div_pos h2 h1), sub_nonpos]

private lemma zero_le_det2_C_iff {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    0 ≤ det2 vertexC (qPoint x) y ↔ (1 - x.re) * (1 - y.re) ≤ (1 - x.im) * (1 - y.im) := by
  have h1 := one_sub_re_pos_of_mem_triangleAOD hx
  have h2 := one_add_im_pos_of_mem_triangleAOD hx
  rw [det2_vertexC_qPoint_eq h1.ne', mul_nonneg_iff_left_pos (div_pos h2 h1), sub_nonneg]

private lemma zero_le_det2_D_iff {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    0 ≤ det2 vertexD (qPoint x) y ↔ (1 + x.im) * (1 + y.im) ≤ (1 - x.re) * (1 - y.re) := by
  have h1 := one_sub_re_pos_of_mem_triangleAOD hx
  have h2 := one_sub_im_pos_of_mem_triangleAOD hx
  rw [det2_vertexD_qPoint_eq h1.ne', mul_nonneg_iff_left_pos (div_pos h2 h1), sub_nonneg]

private lemma det2_D_le_zero_iff {x : ℂ} (hx : x ∈ triangleAOD) (y : ℂ) :
    det2 vertexD (qPoint x) y ≤ 0 ↔ (1 - x.re) * (1 - y.re) ≤ (1 + x.im) * (1 + y.im) := by
  have h1 := one_sub_re_pos_of_mem_triangleAOD hx
  have h2 := one_sub_im_pos_of_mem_triangleAOD hx
  rw [det2_vertexD_qPoint_eq h1.ne', mul_nonpos_iff_left_pos (div_pos h2 h1), sub_nonpos]

private lemma min_bilinear_le_one_sub_im_sq (a v : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    min ((1 - a) * (1 + v)) ((1 + a) * (1 - v)) ≤ 1 - a ^ 2 := by
  rcases le_total v a with h | h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

private lemma x_re_add_y_re_nonpos_of_G2_ineqs {x y : ℂ} (hx : x ∈ triangleAOD)
    (h1 : (1 + x.re) * (1 + y.re) ≤ (1 + x.im) * (1 + y.im))
    (h2 : (1 + x.re) * (1 + y.re) ≤ (1 - x.im) * (1 - y.im)) :
    x.re + y.re ≤ 0 := by
  obtain ⟨ha0, ha1⟩ := neg_im_mem_Ico_of_mem_triangleAOD hx
  have hmin := min_bilinear_le_one_sub_im_sq (-x.im) y.im ha0 ha1
  have hle : (1 + x.re) * (1 + y.re) ≤ 1 - (-x.im) ^ 2 :=
    (le_min (by linarith) (by linarith)).trans hmin
  have hsq : x.re ^ 2 ≤ (-x.im) ^ 2 := by
    rw [← sq_abs x.re]; exact sq_le_sq' (by linarith [abs_nonneg x.re, hx.2]) hx.2
  have hmul : (1 + x.re) * (1 + y.re) ≤ (1 + x.re) * (1 - x.re) := by linarith
  have hres := (mul_le_mul_iff_of_pos_left (one_add_re_pos_of_mem_triangleAOD hx)).mp hmul
  linarith

private lemma x_re_add_y_re_nonneg_of_G4_ineqs {x y : ℂ} (hx : x ∈ triangleAOD)
    (h1 : (1 - x.re) * (1 - y.re) ≤ (1 + x.im) * (1 + y.im))
    (h2 : (1 - x.re) * (1 - y.re) ≤ (1 - x.im) * (1 - y.im)) :
    0 ≤ x.re + y.re := by
  obtain ⟨ha0, ha1⟩ := neg_im_mem_Ico_of_mem_triangleAOD hx
  have hmin := min_bilinear_le_one_sub_im_sq (-x.im) y.im ha0 ha1
  have hle : (1 - x.re) * (1 - y.re) ≤ 1 - (-x.im) ^ 2 :=
    (le_min (by linarith) (by linarith)).trans hmin
  have hsq : x.re ^ 2 ≤ (-x.im) ^ 2 := by
    rw [← sq_abs x.re]; exact sq_le_sq' (by linarith [abs_nonneg x.re, hx.2]) hx.2
  have hmul : (1 - x.re) * (1 - y.re) ≤ (1 - x.re) * (1 + x.re) := by linarith
  have hres := (mul_le_mul_iff_of_pos_left (one_sub_re_pos_of_mem_triangleAOD hx)).mp hmul
  linarith

/-- Exact frontier containment for `openG1 x`:
`frontier (openG1 x) ⊆ sideAD ∪ segSigma1 x ∪ segSigma4 x ∪ segSigma5 x`. -/
theorem frontier_openG1_subset {x : ℂ} (hx : x ∈ triangleAOD) :
    frontier (openG1 x) ⊆ sideAD ∪ segSigma1 x ∪ segSigma4 x ∪ segSigma5 x := by
  intro z hz
  rw [frontier, (isOpen_openG1 x).interior_eq] at hz
  rcases closure_openG1_subset hz.1 with ⟨hz_cl, h1, h2, h3⟩
  have h1' := (det2_A_le_zero_iff hx z).mp h1
  have h2' := (zero_le_det2_D_iff hx z).mp h2
  by_cases hz_sq : z ∈ openSquare
  · have hnot : ¬ (det2 vertexA (pPoint x) z < 0 ∧
        0 < det2 vertexD (qPoint x) z ∧ z.im < -x.im) := fun h ↦ hz.2 ⟨hz_sq, h⟩
    rcases eq_or_lt_of_le h1 with h1e | h1l
    · exact Or.inl (Or.inl (Or.inr ((mem_segSigma1_iff_of_mem_closure hx hz_cl).mpr ⟨h1e, h3⟩)))
    · rcases eq_or_lt_of_le h2 with h2e | h2l
      · exact Or.inl (Or.inr ((mem_segSigma4_iff_of_mem_closure hx hz_cl).mpr ⟨h2e.symm, h3⟩))
      · have h3e : z.im = -x.im := le_antisymm h3 (not_lt.mp fun hlt ↦ hnot ⟨h1l, h2l, hlt⟩)
        have h1x : (1 + x.im) * (1 + z.im) = 1 - (-x.im) ^ 2 := by rw [h3e]; ring
        refine Or.inr ((mem_segSigma5_iff hx).mpr ⟨?_, ?_, h3e⟩)
        · have ht1 := one_add_re_pos_of_mem_triangleAOD hx
          have hmul : (1 + x.re) * (1 + (pPoint x).re) ≤ (1 + x.re) * (1 + z.re) := by
            rw [(corollary_cr1 hx).1, ← h1x]; exact h1'
          linarith [(mul_le_mul_iff_of_pos_left ht1).mp hmul]
        · have ht2 := one_sub_re_pos_of_mem_triangleAOD hx
          have hmul : (1 - x.re) * (1 - (qPoint x).re) ≤ (1 - x.re) * (1 - z.re) := by
            rw [(corollary_cr1 hx).2, ← h1x]; exact h2'
          linarith [(mul_le_mul_iff_of_pos_left ht2).mp hmul]
  · have hz_fr : z ∈ frontier openSquare := ⟨hz_cl, by rwa [isOpen_openSquare.interior_eq]⟩
    rw [frontier_openSquare] at hz_fr
    rcases hz_fr with ((hzAD | hzAB) | hzBC) | hzCD
    · exact Or.inl (Or.inl (Or.inl hzAD))
    · rw [mem_sideAB] at hzAB
      have hp := one_add_im_pos_of_mem_triangleAOD hx
      have him : z.im = -1 := by nlinarith [hzAB.1, hzAB.2.1]
      exact Or.inl (Or.inl (Or.inl (mem_sideAD.mpr ⟨⟨by linarith [hzAB.1], by linarith [hzAB.1]⟩,
        him⟩)))
    · rw [mem_sideBC] at hzBC; have := (neg_im_mem_Ico_of_mem_triangleAOD hx).2; linarith [hzBC.2]
    · rw [mem_sideCD] at hzCD
      have hp := one_add_im_pos_of_mem_triangleAOD hx
      have him : z.im = -1 := by nlinarith [hzCD.1, hzCD.2.1]
      exact Or.inl (Or.inl (Or.inl (mem_sideAD.mpr ⟨⟨by linarith [hzCD.1], by linarith [hzCD.1]⟩,
        him⟩)))

/-- Exact frontier containment for `openG2 x`:
`frontier (openG2 x) ⊆ sideAB ∪ segSigma1 x ∪ segSigma2 x`. -/
theorem frontier_openG2_subset {x : ℂ} (hx : x ∈ triangleAOD) :
    frontier (openG2 x) ⊆ sideAB ∪ segSigma1 x ∪ segSigma2 x := by
  intro z hz
  rw [frontier, (isOpen_openG2 x).interior_eq] at hz
  rcases closure_openG2_subset hz.1 with ⟨hz_cl, h1, h2⟩
  have h1' := (zero_le_det2_A_iff hx z).mp h1
  have h2' := (det2_B_le_zero_iff hx z).mp h2
  by_cases hz_sq : z ∈ openSquare
  · have hnot : ¬ (0 < det2 vertexA (pPoint x) z ∧ det2 vertexB (pPoint x) z < 0) :=
      fun h ↦ hz.2 ⟨hz_sq, h⟩
    rcases eq_or_lt_of_le h1 with h1e | h1l
    · have h1'' := (det2_A_le_zero_iff hx z).mp h1e.ge
      have hprod : (1 + x.im) * (1 + z.im) ≤ (1 - x.im) * (1 - z.im) := h1''.trans h2'
      exact Or.inl (Or.inr ((mem_segSigma1_iff_of_mem_closure hx hz_cl).mpr
        ⟨h1e.symm, by linarith⟩))
    · have h2e : det2 vertexB (pPoint x) z = 0 :=
        le_antisymm h2 (not_lt.mp fun hlt ↦ hnot ⟨h1l, hlt⟩)
      have h2'' := (zero_le_det2_B_iff hx z).mp h2e.ge
      have hprod : (1 - x.im) * (1 - z.im) ≤ (1 + x.im) * (1 + z.im) := h2''.trans h1'
      exact Or.inr ((mem_segSigma2_iff_of_mem_closure hx hz_cl).mpr ⟨h2e, by linarith⟩)
  · have hz_fr : z ∈ frontier openSquare := ⟨hz_cl, by rwa [isOpen_openSquare.interior_eq]⟩
    rw [frontier_openSquare] at hz_fr
    rcases hz_fr with ((hzAD | hzAB) | hzBC) | hzCD
    · rw [mem_sideAD] at hzAD
      have hp := one_add_re_pos_of_mem_triangleAOD hx
      have hre : z.re = -1 := by nlinarith [hzAD.1.1, hzAD.2]
      exact Or.inl (Or.inl (mem_sideAB.mpr ⟨hre, ⟨by linarith [hzAD.2], by linarith [hzAD.2]⟩⟩))
    · exact Or.inl (Or.inl hzAB)
    · rw [mem_sideBC] at hzBC
      have hp := one_add_re_pos_of_mem_triangleAOD hx
      have hre : z.re = -1 := by nlinarith [hzBC.1.1, hzBC.2]
      exact Or.inl (Or.inl (mem_sideAB.mpr ⟨hre, ⟨by linarith [hzBC.2], by linarith [hzBC.2]⟩⟩))
    · rw [mem_sideCD] at hzCD
      have hsum := x_re_add_y_re_nonpos_of_G2_ineqs hx h1' h2'
      have := (mem_openSquare.mp hx.1).1.1
      linarith [hzCD.1]

/-- Exact frontier containment for `openG3 x`:
`frontier (openG3 x) ⊆ sideBC ∪ segSigma2 x ∪ segSigma3 x ∪ segSigma5 x`. -/
theorem frontier_openG3_subset {x : ℂ} (hx : x ∈ triangleAOD) :
    frontier (openG3 x) ⊆ sideBC ∪ segSigma2 x ∪ segSigma3 x ∪ segSigma5 x := by
  intro z hz
  rw [frontier, (isOpen_openG3 x).interior_eq] at hz
  rcases closure_openG3_subset hz.1 with ⟨hz_cl, h1, h2, h3⟩
  have h1' := (zero_le_det2_B_iff hx z).mp h1
  have h2' := (det2_C_le_zero_iff hx z).mp h2
  by_cases hz_sq : z ∈ openSquare
  · have hnot : ¬ (0 < det2 vertexB (pPoint x) z ∧
        det2 vertexC (qPoint x) z < 0 ∧ -x.im < z.im) := fun h ↦ hz.2 ⟨hz_sq, h⟩
    rcases eq_or_lt_of_le h1 with h1e | h1l
    · exact Or.inl (Or.inl (Or.inr
        ((mem_segSigma2_iff_of_mem_closure hx hz_cl).mpr ⟨h1e.symm, h3⟩)))
    · rcases eq_or_lt_of_le h2 with h2e | h2l
      · exact Or.inl (Or.inr ((mem_segSigma3_iff_of_mem_closure hx hz_cl).mpr ⟨h2e, h3⟩))
      · have h3e : z.im = -x.im :=
          le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨h1l, h2l, hlt⟩) h3
        have h1x : (1 - x.im) * (1 - z.im) = 1 - (-x.im) ^ 2 := by rw [h3e]; ring
        refine Or.inr ((mem_segSigma5_iff hx).mpr ⟨?_, ?_, h3e⟩)
        · have ht1 := one_add_re_pos_of_mem_triangleAOD hx
          have hmul : (1 + x.re) * (1 + (pPoint x).re) ≤ (1 + x.re) * (1 + z.re) := by
            rw [(corollary_cr1 hx).1, ← h1x]; exact h1'
          linarith [(mul_le_mul_iff_of_pos_left ht1).mp hmul]
        · have ht2 := one_sub_re_pos_of_mem_triangleAOD hx
          have hmul : (1 - x.re) * (1 - (qPoint x).re) ≤ (1 - x.re) * (1 - z.re) := by
            rw [(corollary_cr1 hx).2, ← h1x]; exact h2'
          linarith [(mul_le_mul_iff_of_pos_left ht2).mp hmul]
  · have hz_fr : z ∈ frontier openSquare := ⟨hz_cl, by rwa [isOpen_openSquare.interior_eq]⟩
    rw [frontier_openSquare] at hz_fr
    rcases hz_fr with ((hzAD | hzAB) | hzBC) | hzCD
    · rw [mem_sideAD] at hzAD; have := (neg_im_mem_Ico_of_mem_triangleAOD hx).1; linarith [hzAD.2]
    · rw [mem_sideAB] at hzAB
      have hp := one_sub_im_pos_of_mem_triangleAOD hx
      have him : z.im = 1 := by nlinarith [hzAB.1, hzAB.2.2]
      exact Or.inl (Or.inl (Or.inl (mem_sideBC.mpr ⟨⟨by linarith [hzAB.1], by linarith [hzAB.1]⟩,
        him⟩)))
    · exact Or.inl (Or.inl (Or.inl hzBC))
    · rw [mem_sideCD] at hzCD
      have hp := one_sub_im_pos_of_mem_triangleAOD hx
      have him : z.im = 1 := by nlinarith [hzCD.1, hzCD.2.2]
      exact Or.inl (Or.inl (Or.inl (mem_sideBC.mpr ⟨⟨by linarith [hzCD.1], by linarith [hzCD.1]⟩,
        him⟩)))

/-- Exact frontier containment for `openG4 x`:
`frontier (openG4 x) ⊆ sideCD ∪ segSigma3 x ∪ segSigma4 x`. -/
theorem frontier_openG4_subset {x : ℂ} (hx : x ∈ triangleAOD) :
    frontier (openG4 x) ⊆ sideCD ∪ segSigma3 x ∪ segSigma4 x := by
  intro z hz
  rw [frontier, (isOpen_openG4 x).interior_eq] at hz
  rcases closure_openG4_subset hz.1 with ⟨hz_cl, h1, h2⟩
  have h1' := (zero_le_det2_C_iff hx z).mp h1
  have h2' := (det2_D_le_zero_iff hx z).mp h2
  by_cases hz_sq : z ∈ openSquare
  · have hnot : ¬ (0 < det2 vertexC (qPoint x) z ∧ det2 vertexD (qPoint x) z < 0) :=
      fun h ↦ hz.2 ⟨hz_sq, h⟩
    rcases eq_or_lt_of_le h1 with h1e | h1l
    · have h1'' := (det2_C_le_zero_iff hx z).mp h1e.ge
      have hprod : (1 - x.im) * (1 - z.im) ≤ (1 + x.im) * (1 + z.im) := h1''.trans h2'
      exact Or.inl (Or.inr ((mem_segSigma3_iff_of_mem_closure hx hz_cl).mpr
        ⟨h1e.symm, by linarith⟩))
    · have h2e : det2 vertexD (qPoint x) z = 0 :=
        le_antisymm h2 (not_lt.mp fun hlt ↦ hnot ⟨h1l, hlt⟩)
      have h2'' := (zero_le_det2_D_iff hx z).mp h2e.ge
      have hprod : (1 + x.im) * (1 + z.im) ≤ (1 - x.im) * (1 - z.im) := h2''.trans h1'
      exact Or.inr ((mem_segSigma4_iff_of_mem_closure hx hz_cl).mpr ⟨h2e, by linarith⟩)
  · have hz_fr : z ∈ frontier openSquare := ⟨hz_cl, by rwa [isOpen_openSquare.interior_eq]⟩
    rw [frontier_openSquare] at hz_fr
    rcases hz_fr with ((hzAD | hzAB) | hzBC) | hzCD
    · rw [mem_sideAD] at hzAD
      have hp := one_sub_re_pos_of_mem_triangleAOD hx
      have hre : z.re = 1 := by nlinarith [hzAD.1.2, hzAD.2]
      exact Or.inl (Or.inl (mem_sideCD.mpr ⟨hre, ⟨by linarith [hzAD.2], by linarith [hzAD.2]⟩⟩))
    · rw [mem_sideAB] at hzAB
      have hsum := x_re_add_y_re_nonneg_of_G4_ineqs hx h2' h1'
      have := (mem_openSquare.mp hx.1).1.2
      linarith [hzAB.1]
    · rw [mem_sideBC] at hzBC
      have hp := one_sub_re_pos_of_mem_triangleAOD hx
      have hre : z.re = 1 := by nlinarith [hzBC.1.2, hzBC.2]
      exact Or.inl (Or.inl (mem_sideCD.mpr ⟨hre, ⟨by linarith [hzBC.2], by linarith [hzBC.2]⟩⟩))
    · exact Or.inl (Or.inl hzCD)

end Papers.arxiv_2602_04733
