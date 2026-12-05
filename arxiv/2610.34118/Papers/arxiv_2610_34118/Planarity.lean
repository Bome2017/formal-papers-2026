module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lujia Wang, Huan Zhou, "A planar signed
   graph with circular chromatic number five", arXiv:2610.34118,
   https://arxiv.org/abs/2610.34118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2610_34118.Graphs

import PaperLib.Topology.Path.Arc

/-!
# Straight-Line Planarity and Maximal Planarity of $T^-$, $T^+$, $\widehat{H}$, and $G_{85}$

This module proves that the underlying simple graphs of $T^-$, $T^+$, $\widehat{H}$, and the
$85$-vertex graph $(G, \sigma)$ (`G85`) from Section 2 of Wang and Zhou are straight-line planar
in `ℂ`, and consequently that `G85.ground` is topologically planar and a maximal planar graph
(planar triangulation), using only standard Lean axioms.

The proof uses a hierarchical barycentric straight-line drawing construction:
1. Any straight-line planar drawing normalized to the standard right triangle `(0, 1, Complex.I)`
   maps injectively via an affine map into any non-degenerate triangle `(A, B, C)` in `ℂ`, sending
   interior vertices and non-boundary open edges into the open triangle `openTri A B C`.
2. A simultaneous triangle-filling gluing theorem inserts barycentric drawings into pairwise
   disjoint non-degenerate triangular faces of a base barycentric drawing.
3. Exact integer barycentric coordinates and cross-product separation certificates (checked by
   `decide`) establish barycentric drawings for $T^-$ (`D = 3`), $T^+$ (`D = 5`), and
   $H_{\mathrm{base}}$ (`D = 27`, together with its 9 disjoint faces).
4. Gluing 7 copies of $T^-$ and 2 copies of $T^+$ into $H_{\mathrm{base}}$ yields a barycentric
   drawing of $\widehat{H}$, and gluing 3 copies of $\widehat{H}$ into the frame $K_4$ yields a
   straight-line planar drawing of `G85.ground`. Combining topological planarity with
   `ncard_edgeSet_G85` (`249 + 6 = 3 * 85`) proves `G85.ground.IsMaximalPlanarGraph`.

## Main declarations

* `Papers.arxiv_2610_34118.isStraightLinePlanar_TMinus`
* `Papers.arxiv_2610_34118.isStraightLinePlanar_TPlus`
* `Papers.arxiv_2610_34118.isStraightLinePlanar_HHat`
* `Papers.arxiv_2610_34118.isStraightLinePlanar_G85`
* `Papers.arxiv_2610_34118.isTopologicallyPlanar_G85`
* `Papers.arxiv_2610_34118.isMaximalPlanarGraph_G85`
-/

public section

namespace Papers.arxiv_2610_34118

/-! ### 1. Planar Affine Geometry, Open Segments, and Open Triangles -/

private def cross3 (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

private lemma cross3_lineMap (p q u v : ℂ) (t : ℝ) :
    cross3 p q ((1 - t) • u + t • v) = (1 - t) * cross3 p q u + t * cross3 p q v := by
  simp only [cross3, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma cross3_self_lineMap (a b : ℂ) (t : ℝ) :
    cross3 a b ((1 - t) • a + t • b) = 0 := by
  simp only [cross3, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma cross3_bary (p q a b c : ℂ) {x y z : ℝ} (hsum : x + y + z = 1) :
    cross3 p q (x • a + y • b + z • c) =
      x * cross3 p q a + y * cross3 p q b + z * cross3 p q c := by
  have hz : z = 1 - x - y := by linarith
  subst hz
  simp only [cross3, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma cross3_bary_ab (a b c : ℂ) {x y z : ℝ} (hsum : x + y + z = 1) :
    cross3 a b (x • a + y • b + z • c) = z * cross3 a b c := by
  have hz : z = 1 - x - y := by linarith
  subst hz
  simp only [cross3, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma cross3_bary_bc (a b c : ℂ) {x y z : ℝ} (hsum : x + y + z = 1) :
    cross3 b c (x • a + y • b + z • c) = x * cross3 a b c := by
  have hz : z = 1 - x - y := by linarith
  subst hz
  simp only [cross3, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma cross3_bary_ca (a b c : ℂ) {x y z : ℝ} (hsum : x + y + z = 1) :
    cross3 c a (x • a + y • b + z • c) = y * cross3 a b c := by
  have hz : z = 1 - x - y := by linarith
  subst hz
  simp only [cross3, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private noncomputable def openSeg (u v : ℂ) : Set ℂ :=
  _root_.Path.segment u v '' Set.Ioo (0 : unitInterval) 1

private lemma mem_openSeg_iff {u v z : ℂ} :
    z ∈ openSeg u v ↔ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • u + t • v = z := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t.1, ht0, ht1, by rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]⟩
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨⟨t, le_of_lt ht0, le_of_lt ht1⟩, ⟨ht0, ht1⟩,
      by rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]⟩

private lemma openSeg_symm (u v : ℂ) : openSeg v u = openSeg u v := by
  ext z
  simp only [mem_openSeg_iff]
  constructor <;> rintro ⟨t, ht0, ht1, rfl⟩
  · exact ⟨1 - t, by linarith, by linarith, by rw [sub_sub_cancel, add_comm]⟩
  · exact ⟨1 - t, by linarith, by linarith, by rw [sub_sub_cancel, add_comm]⟩

private def openTri (A B C : ℂ) : Set ℂ :=
  {z | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ a • A + b • B + c • C = z}

private lemma openTri_swap (A B C : ℂ) : openTri A C B = openTri A B C := by
  ext z
  constructor <;> rintro ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
  · exact ⟨a, c, b, ha, hc, hb, by linarith, by abel⟩
  · exact ⟨a, c, b, ha, hc, hb, by linarith, by abel⟩

private lemma openTri0_iff (z : ℂ) :
    z ∈ openTri 0 1 Complex.I ↔ 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1 := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
    simp only [smul_zero, zero_add, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, sub_zero, add_zero]
    exact ⟨hb, hc, by linarith⟩
  · rintro ⟨hre, him, hlt⟩
    refine ⟨1 - z.re - z.im, z.re, z.im, by linarith, hre, him, by ring, ?_⟩
    apply Complex.ext <;> simp

private def closedTri0 : Set ℂ :=
  {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

private lemma mem_openTri0_of_closed_of_open {u v : ℂ} (hu : u ∈ closedTri0) (hv : v ∈ closedTri0)
    (hopen : u ∈ openTri 0 1 Complex.I ∨ v ∈ openTri 0 1 Complex.I) {z : ℂ}
    (hz : z ∈ openSeg u v) : z ∈ openTri 0 1 Complex.I := by
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_openSeg_iff.mp hz
  simp only [openTri0_iff] at hopen ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
  rcases hopen with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2.1, hv.2.1],
      by nlinarith [hu.2.2, hv.2.2]⟩
  · exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2.1, hv.2.1],
      by nlinarith [hu.2.2, hv.2.2]⟩

private lemma openTri_subset_openTri0 {A B C : ℂ} (hA : A ∈ closedTri0) (hB : B ∈ closedTri0)
    (hC : C ∈ closedTri0) (hnd : cross3 A B C ≠ 0) : openTri A B C ⊆ openTri 0 1 Complex.I := by
  rintro z ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
  rw [openTri0_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle; push Not at hle
    have hA0 : A.re = 0 := by nlinarith [hA.1, hB.1, hC.1]
    have hB0 : B.re = 0 := by nlinarith [hA.1, hB.1, hC.1]
    have hC0 : C.re = 0 := by nlinarith [hA.1, hB.1, hC.1]
    exact hnd (by simp [cross3, hA0, hB0, hC0])
  · by_contra hle; push Not at hle
    have hA0 : A.im = 0 := by nlinarith [hA.2.1, hB.2.1, hC.2.1]
    have hB0 : B.im = 0 := by nlinarith [hA.2.1, hB.2.1, hC.2.1]
    have hC0 : C.im = 0 := by nlinarith [hA.2.1, hB.2.1, hC.2.1]
    exact hnd (by simp [cross3, hA0, hB0, hC0])
  · by_contra hle; push Not at hle
    have hA1 : A.re + A.im = 1 := by nlinarith [hA.2.2, hB.2.2, hC.2.2]
    have hB1 : B.re + B.im = 1 := by nlinarith [hA.2.2, hB.2.2, hC.2.2]
    have hC1 : C.re + C.im = 1 := by nlinarith [hA.2.2, hB.2.2, hC.2.2]
    exact hnd (by
      simp only [cross3]
      have hB' : B.im = 1 - B.re := by linarith
      have hA' : A.im = 1 - A.re := by linarith
      have hC' : C.im = 1 - C.re := by linarith
      rw [hA', hB', hC']; ring)

private noncomputable def triAff (A B C z : ℂ) : ℂ :=
  A + z.re • (B - A) + z.im • (C - A)

private lemma triAff_zero (A B C : ℂ) : triAff A B C 0 = A := by simp [triAff]
private lemma triAff_one (A B C : ℂ) : triAff A B C 1 = B := by simp [triAff]
private lemma triAff_I (A B C : ℂ) : triAff A B C Complex.I = C := by simp [triAff]

private lemma triAff_lineMap (A B C u v : ℂ) (t : ℝ) :
    triAff A B C ((1 - t) • u + t • v) = (1 - t) • triAff A B C u + t • triAff A B C v := by
  apply Complex.ext <;> simp [triAff] <;> ring

private lemma triAff_injective {A B C : ℂ} (hnd : cross3 A B C ≠ 0) :
    Function.Injective (triAff A B C) := by
  intro z₁ z₂ h
  have hre : (z₁.re - z₂.re) * (B.re - A.re) + (z₁.im - z₂.im) * (C.re - A.re) = 0 := by
    have := congrArg Complex.re h
    simp only [triAff, Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
    linarith
  have him : (z₁.re - z₂.re) * (B.im - A.im) + (z₁.im - z₂.im) * (C.im - A.im) = 0 := by
    have := congrArg Complex.im h
    simp only [triAff, Complex.add_im, Complex.sub_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
    linarith
  have hx : (z₁.re - z₂.re) * cross3 A B C = 0 := by
    unfold cross3
    linear_combination (C.im - A.im) * hre - (C.re - A.re) * him
  have hy : (z₁.im - z₂.im) * cross3 A B C = 0 := by
    unfold cross3
    linear_combination -(B.im - A.im) * hre + (B.re - A.re) * him
  have hx0 : z₁.re = z₂.re := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hnd)
  have hy0 : z₁.im = z₂.im := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hnd)
  exact Complex.ext hx0 hy0

private lemma triAff_image_openSeg (A B C u v : ℂ) :
    triAff A B C '' openSeg u v = openSeg (triAff A B C u) (triAff A B C v) := by
  ext z
  simp only [Set.mem_image, mem_openSeg_iff]
  constructor
  · rintro ⟨w, ⟨t, ht0, ht1, rfl⟩, rfl⟩
    exact ⟨t, ht0, ht1, (triAff_lineMap A B C u v t).symm⟩
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨(1 - t) • u + t • v, ⟨t, ht0, ht1, rfl⟩, triAff_lineMap A B C u v t⟩

private lemma triAff_mem_openTri {A B C z : ℂ} (hz : z ∈ openTri 0 1 Complex.I) :
    triAff A B C z ∈ openTri A B C := by
  obtain ⟨hre, him, hlt⟩ := (openTri0_iff z).mp hz
  refine ⟨1 - z.re - z.im, z.re, z.im, by linarith, hre, him, by ring, ?_⟩
  apply Complex.ext <;> simp [triAff] <;> ring

/-! ### 2. Barycentric Straight-Line Drawings and Simultaneous Triangle-Filling Gluing -/

private def IsBaryDrawing {V : Type*} (G : SimpleGraph V) (a b c : V) (ν : V → ℂ) : Prop :=
  G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) ∧
  ν a = 0 ∧ ν b = 1 ∧ ν c = Complex.I ∧
  ∀ v, v ≠ a → v ≠ b → v ≠ c → ν v ∈ openTri 0 1 Complex.I

private lemma IsBaryDrawing.isStraightLinePlanar {V : Type*} {G : SimpleGraph V} {a b c : V}
    {ν : V → ℂ} (h : IsBaryDrawing G a b c ν) : G.IsStraightLinePlanar :=
  SimpleGraph.isStraightLinePlanar_iff.mpr ⟨ν, h.1⟩

private lemma IsBaryDrawing.mem_closedTri0 {V : Type*} {G : SimpleGraph V} {a b c : V}
    {ν : V → ℂ} (h : IsBaryDrawing G a b c ν) (v : V) : ν v ∈ closedTri0 := by
  by_cases ha : v = a
  · subst ha; rw [h.2.1]; simp [closedTri0]
  · by_cases hb : v = b
    · subst hb; rw [h.2.2.1]; simp [closedTri0]
    · by_cases hc : v = c
      · subst hc; rw [h.2.2.2.1]; simp [closedTri0]
      · have hi := (openTri0_iff (ν v)).mp (h.2.2.2.2 v ha hb hc)
        exact ⟨le_of_lt hi.1, le_of_lt hi.2.1, le_of_lt hi.2.2⟩

private lemma IsBaryDrawing.triAff_openSeg_subset_openTri {V : Type*} {G : SimpleGraph V}
    {a b c : V} {ν : V → ℂ} (h : IsBaryDrawing G a b c ν) (A B C : ℂ) {u v : V}
    (hint : (u ≠ a ∧ u ≠ b ∧ u ≠ c) ∨ (v ≠ a ∧ v ≠ b ∧ v ≠ c)) :
    openSeg (triAff A B C (ν u)) (triAff A B C (ν v)) ⊆ openTri A B C := by
  intro z hz
  rw [← triAff_image_openSeg] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hopen : ν u ∈ openTri 0 1 Complex.I ∨ ν v ∈ openTri 0 1 Complex.I :=
    hint.imp (fun hu ↦ h.2.2.2.2 u hu.1 hu.2.1 hu.2.2)
      (fun hv ↦ h.2.2.2.2 v hv.1 hv.2.1 hv.2.2)
  exact triAff_mem_openTri (mem_openTri0_of_closed_of_open (h.mem_closedTri0 u)
    (h.mem_closedTri0 v) hopen hw)

private theorem isBaryDrawing_glue
    {V V₀ ι : Type*} {W : ι → Type*}
    {G : SimpleGraph V} {G₀ : SimpleGraph V₀}
    {a₀ b₀ c₀ : V₀} {ν₀ : V₀ → ℂ} (hB₀ : IsBaryDrawing G₀ a₀ b₀ c₀ ν₀)
    (face : ι → V₀ × V₀ × V₀)
    (H : ∀ i, SimpleGraph (W i))
    (p q r : ∀ i, W i)
    (μ : ∀ i, W i → ℂ)
    (hB : ∀ i, IsBaryDrawing (H i) (p i) (q i) (r i) (μ i))
    (e₀ : V₀ → V) (e : ∀ i, W i → V) (ν : V → ℂ)
    (hν₀ : ∀ v, ν (e₀ v) = ν₀ v)
    (hνi : ∀ i w,
      ν (e i w) = triAff (ν₀ (face i).1) (ν₀ (face i).2.1) (ν₀ (face i).2.2) (μ i w))
    (hV : ∀ v : V, (∃ v₀, v = e₀ v₀) ∨ ∃ i w, w ≠ p i ∧ w ≠ q i ∧ w ≠ r i ∧ v = e i w)
    (hE : ∀ ⦃u v : V⦄, G.Adj u v →
      (∃ u₀ v₀, G₀.Adj u₀ v₀ ∧ u = e₀ u₀ ∧ v = e₀ v₀) ∨
      ∃ i w₁ w₂, (H i).Adj w₁ w₂ ∧
        ((w₁ ≠ p i ∧ w₁ ≠ q i ∧ w₁ ≠ r i) ∨ (w₂ ≠ p i ∧ w₂ ≠ q i ∧ w₂ ≠ r i)) ∧
        u = e i w₁ ∧ v = e i w₂)
    (hnd : ∀ i, cross3 (ν₀ (face i).1) (ν₀ (face i).2.1) (ν₀ (face i).2.2) ≠ 0)
    (hpt : ∀ i v₀, ν₀ v₀ ∉ openTri (ν₀ (face i).1) (ν₀ (face i).2.1) (ν₀ (face i).2.2))
    (hseg : ∀ i ⦃u₀ v₀⦄, G₀.Adj u₀ v₀ →
      Disjoint (openTri (ν₀ (face i).1) (ν₀ (face i).2.1) (ν₀ (face i).2.2))
        (openSeg (ν₀ u₀) (ν₀ v₀)))
    (htri : ∀ i j, i ≠ j →
      Disjoint (openTri (ν₀ (face i).1) (ν₀ (face i).2.1) (ν₀ (face i).2.2))
        (openTri (ν₀ (face j).1) (ν₀ (face j).2.1) (ν₀ (face j).2.2))) :
    IsBaryDrawing G (e₀ a₀) (e₀ b₀) (e₀ c₀) ν := by
  let T : ι → Set ℂ := fun i ↦ openTri (ν₀ (face i).1) (ν₀ (face i).2.1) (ν₀ (face i).2.2)
  have hmemT : ∀ i w, w ≠ p i → w ≠ q i → w ≠ r i → ν (e i w) ∈ T i := fun i w hp hq hr ↦ by
    rw [hνi]; exact triAff_mem_openTri ((hB i).2.2.2.2 w hp hq hr)
  have hsegT : ∀ i w₁ w₂,
      ((w₁ ≠ p i ∧ w₁ ≠ q i ∧ w₁ ≠ r i) ∨ (w₂ ≠ p i ∧ w₂ ≠ q i ∧ w₂ ≠ r i)) →
      openSeg (ν (e i w₁)) (ν (e i w₂)) ⊆ T i := fun i w₁ w₂ hint ↦ by
    rw [hνi, hνi]
    exact (hB i).triAff_openSeg_subset_openTri _ _ _ hint
  have hinj : Function.Injective ν := by
    intro u v huv
    rcases hV u with ⟨u₀, rfl⟩ | ⟨i, w₁, hp1, hq1, hr1, rfl⟩ <;>
      rcases hV v with ⟨v₀, rfl⟩ | ⟨j, w₂, hp2, hq2, hr2, rfl⟩
    · rw [hν₀, hν₀] at huv; exact congrArg e₀ (hB₀.1.injective_vertex huv)
    · have hm := hmemT j w₂ hp2 hq2 hr2; rw [← huv, hν₀] at hm; exact absurd hm (hpt j u₀)
    · have hm := hmemT i w₁ hp1 hq1 hr1; rw [huv, hν₀] at hm; exact absurd hm (hpt i v₀)
    · by_cases hij : i = j
      · subst hij
        rw [hνi, hνi] at huv
        have hμ := triAff_injective (hnd i) huv
        exact congrArg (e i) ((hB i).1.injective_vertex hμ)
      · exact absurd (huv ▸ hmemT i w₁ hp1 hq1 hr1)
          (Set.disjoint_left.mp (htri j i (Ne.symm hij)) (hmemT j w₂ hp2 hq2 hr2))
  refine ⟨SimpleGraph.isPlanarDrawing_iff.mpr ⟨hinj,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (hinj.ne h.ne),
    fun u v _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩,
    by rw [hν₀, hB₀.2.1], by rw [hν₀, hB₀.2.2.1], by rw [hν₀, hB₀.2.2.2.1], ?_⟩
  · intro u v hadj w hw
    change ν w ∈ openSeg (ν u) (ν v) at hw
    rcases hE hadj with ⟨u₀, v₀, h0, rfl, rfl⟩ | ⟨i, w₁, w₂, hi, hint, rfl, rfl⟩
    · rw [hν₀, hν₀] at hw
      rcases hV w with ⟨w₀, rfl⟩ | ⟨j, wj, hp, hq, hr, rfl⟩
      · rw [hν₀] at hw; exact hB₀.1.vertex_notMem_image_Ioo h0 w₀ hw
      · exact Set.disjoint_left.mp (hseg j h0) (hmemT j wj hp hq hr) hw
    · have hwT : ν w ∈ T i := hsegT i w₁ w₂ hint hw
      rcases hV w with ⟨w₀, rfl⟩ | ⟨j, wj, hp, hq, hr, rfl⟩
      · rw [hν₀] at hwT; exact hpt i w₀ hwT
      · by_cases hij : i = j
        · subst hij
          rw [hνi, hνi, hνi, ← triAff_image_openSeg] at hw
          obtain ⟨z, hz, hzeq⟩ := hw
          have hzw := triAff_injective (hnd i) hzeq
          rw [hzw] at hz
          exact (hB i).1.vertex_notMem_image_Ioo hi wj hz
        · exact Set.disjoint_left.mp (htri i j hij) hwT (hmemT j wj hp hq hr)
  · intro u v u' v' h h' hne
    change Disjoint (openSeg (ν u) (ν v)) (openSeg (ν u') (ν v'))
    rcases hE h with ⟨u₀, v₀, h0, rfl, rfl⟩ | ⟨i, w₁, w₂, hi, hint, rfl, rfl⟩ <;>
      rcases hE h' with ⟨u₀', v₀', h0', rfl, rfl⟩ | ⟨j, w₁', w₂', hj, hint', rfl, rfl⟩
    · rw [hν₀, hν₀, hν₀, hν₀]
      have hne0 : s(u₀, v₀) ≠ s(u₀', v₀') :=
        fun heq ↦ hne (by simpa using congrArg (Sym2.map e₀) heq)
      exact hB₀.1.disjoint_image_Ioo h0 h0' hne0
    · rw [hν₀, hν₀]
      exact (hseg j h0).symm.mono_right (hsegT j w₁' w₂' hint')
    · rw [hν₀, hν₀]
      exact (hseg i h0').mono_left (hsegT i w₁ w₂ hint)
    · by_cases hij : i = j
      · subst hij
        have hne' : s(w₁, w₂) ≠ s(w₁', w₂') :=
          fun heq ↦ hne (by simpa using congrArg (Sym2.map (e i)) heq)
        rw [hνi, hνi, hνi, hνi, ← triAff_image_openSeg, ← triAff_image_openSeg]
        exact Set.disjoint_image_of_injective (triAff_injective (hnd i))
          ((hB i).1.disjoint_image_Ioo hi hj hne')
      · exact (htri i j hij).mono (hsegT i w₁ w₂ hint) (hsegT j w₁' w₂' hint')
  · intro v ha hb hc
    rcases hV v with ⟨v₀, rfl⟩ | ⟨i, w, hp, hq, hr, rfl⟩
    · rw [hν₀]
      exact hB₀.2.2.2.2 v₀ (fun h ↦ ha (congrArg e₀ h)) (fun h ↦ hb (congrArg e₀ h))
        (fun h ↦ hc (congrArg e₀ h))
    · exact openTri_subset_openTri0 (hB₀.mem_closedTri0 _) (hB₀.mem_closedTri0 _)
        (hB₀.mem_closedTri0 _) (hnd i) (hmemT i w hp hq hr)

/-! ### 3. Integer Barycentric Coordinate Certificates -/

private noncomputable def toComplex (D : ℤ) (p : ℤ × ℤ × ℤ) : ℂ :=
  ⟨(p.2.1 : ℝ) / (D : ℝ), (p.2.2 : ℝ) / (D : ℝ)⟩

private def intCross3 (a b c : ℤ × ℤ × ℤ) : ℤ :=
  (b.2.1 - a.2.1) * (c.2.2 - a.2.2) - (b.2.2 - a.2.2) * (c.2.1 - a.2.1)

private lemma cross3_toComplex {D : ℤ} (hD : 0 < D) (a b c : ℤ × ℤ × ℤ) :
    cross3 (toComplex D a) (toComplex D b) (toComplex D c) =
      (intCross3 a b c : ℝ) / ((D : ℝ) ^ 2) := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  simp only [cross3, toComplex, intCross3]
  push_cast
  field_simp

private lemma cross3_pos_of_int {D : ℤ} (hD : 0 < D) {a b c : ℤ × ℤ × ℤ}
    (h : 0 < intCross3 a b c) : 0 < cross3 (toComplex D a) (toComplex D b) (toComplex D c) := by
  rw [cross3_toComplex hD]
  exact div_pos (by exact_mod_cast h) (sq_pos_of_pos (by exact_mod_cast hD))

private lemma cross3_nonneg_of_int {D : ℤ} (hD : 0 < D) {a b c : ℤ × ℤ × ℤ}
    (h : 0 ≤ intCross3 a b c) : 0 ≤ cross3 (toComplex D a) (toComplex D b) (toComplex D c) := by
  rw [cross3_toComplex hD]
  exact div_nonneg (by exact_mod_cast h) (sq_nonneg _)

private lemma cross3_nonpos_of_int {D : ℤ} (hD : 0 < D) {a b c : ℤ × ℤ × ℤ}
    (h : intCross3 a b c ≤ 0) : cross3 (toComplex D a) (toComplex D b) (toComplex D c) ≤ 0 := by
  rw [cross3_toComplex hD]
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (sq_nonneg _)

private lemma cross3_neg_of_int {D : ℤ} (hD : 0 < D) {a b c : ℤ × ℤ × ℤ}
    (h : intCross3 a b c < 0) : cross3 (toComplex D a) (toComplex D b) (toComplex D c) < 0 := by
  rw [cross3_toComplex hD]
  exact div_neg_of_neg_of_pos (by exact_mod_cast h) (sq_pos_of_pos (by exact_mod_cast hD))

private lemma pt_not_open_interval {a b p t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (heq : p = (1 - t) * a + t * b) (hne : a ≠ b) (hout : p ≤ min a b ∨ max a b ≤ p) : False := by
  rcases lt_or_gt_of_ne hne with h | h <;> rcases hout with hle | hge
  · rw [min_eq_left (le_of_lt h)] at hle; nlinarith
  · rw [max_eq_right (le_of_lt h)] at hge; nlinarith
  · rw [min_eq_right (le_of_lt h)] at hle; nlinarith
  · rw [max_eq_left (le_of_lt h)] at hge; nlinarith

private def ptNotOnOpenSegCert (a b p : ℤ × ℤ × ℤ) : Bool :=
  decide (intCross3 a b p ≠ 0) ||
  (decide (a.2.1 ≠ b.2.1) && (decide (p.2.1 ≤ min a.2.1 b.2.1) ||
    decide (max a.2.1 b.2.1 ≤ p.2.1))) ||
  (decide (a.2.2 ≠ b.2.2) && (decide (p.2.2 ≤ min a.2.2 b.2.2) ||
    decide (max a.2.2 b.2.2 ≤ p.2.2)))

private lemma ptNotOnOpenSegCert_sound {D : ℤ} (hD : 0 < D) {a b p : ℤ × ℤ × ℤ}
    (hcert : ptNotOnOpenSegCert a b p = true) :
    toComplex D p ∉ openSeg (toComplex D a) (toComplex D b) := by
  intro hm
  obtain ⟨t, ht0, ht1, hteq⟩ := mem_openSeg_iff.mp hm
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hre : (p.2.1 : ℝ) = (1 - t) * (a.2.1 : ℝ) + t * (b.2.1 : ℝ) := by
    have := congrArg Complex.re hteq
    simp only [toComplex, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at this
    field_simp [ne_of_gt hDr] at this; linarith
  have him : (p.2.2 : ℝ) = (1 - t) * (a.2.2 : ℝ) + t * (b.2.2 : ℝ) := by
    have := congrArg Complex.im hteq
    simp only [toComplex, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at this
    field_simp [ne_of_gt hDr] at this; linarith
  simp only [ptNotOnOpenSegCert, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with (hcr | ⟨hne, hout⟩) | ⟨hne, hout⟩
  · have hc0 : cross3 (toComplex D a) (toComplex D b) (toComplex D p) = 0 := by
      rw [← hteq]; exact cross3_self_lineMap _ _ t
    rw [cross3_toComplex hD, div_eq_zero_iff] at hc0
    exact hc0.elim (fun h0 ↦ hcr (by exact_mod_cast h0)) (pow_ne_zero 2 (ne_of_gt hDr))
  · exact pt_not_open_interval ht0 ht1 hre (by exact_mod_cast hne)
      (hout.imp (by exact_mod_cast id) (by exact_mod_cast id))
  · exact pt_not_open_interval ht0 ht1 him (by exact_mod_cast hne)
      (hout.imp (by exact_mod_cast id) (by exact_mod_cast id))

private def sepLineCert (u v x y : ℤ × ℤ × ℤ) : Bool :=
  let c1 := intCross3 u v x
  let c2 := intCross3 u v y
  (decide (0 ≤ c1) && decide (0 ≤ c2) && (decide (0 < c1) || decide (0 < c2))) ||
  (decide (c1 ≤ 0) && decide (c2 ≤ 0) && (decide (c1 < 0) || decide (c2 < 0)))

private lemma sepLineCert_sound {D : ℤ} (hD : 0 < D) {u v x y : ℤ × ℤ × ℤ}
    (hcert : sepLineCert u v x y = true) :
    Disjoint (openSeg (toComplex D u) (toComplex D v))
      (openSeg (toComplex D x) (toComplex D y)) := by
  refine Set.disjoint_left.mpr fun z h1 h2 ↦ ?_
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_openSeg_iff.mp h1
  obtain ⟨t, ht0, ht1, hteq⟩ := mem_openSeg_iff.mp h2
  have hc0 : (1 - t) * cross3 (toComplex D u) (toComplex D v) (toComplex D x) +
      t * cross3 (toComplex D u) (toComplex D v) (toComplex D y) = 0 := by
    rw [← cross3_lineMap, hteq]; exact cross3_self_lineMap _ _ s
  simp only [sepLineCert, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨h1, h2⟩, hp | hp⟩ | ⟨⟨h1, h2⟩, hn | hn⟩
  · have := cross3_nonneg_of_int hD h2; have := cross3_pos_of_int hD hp; nlinarith
  · have := cross3_nonneg_of_int hD h1; have := cross3_pos_of_int hD hp; nlinarith
  · have := cross3_nonpos_of_int hD h2; have := cross3_neg_of_int hD hn; nlinarith
  · have := cross3_nonpos_of_int hD h1; have := cross3_neg_of_int hD hn; nlinarith

private lemma interval_open_disjoint {a b c d s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (heq : (1 - s) * a + s * b = (1 - t) * c + t * d)
    (hne : a ≠ b ∨ c ≠ d) (hle : max a b ≤ min c d) : False := by
  have h1 : (1 - s) * a + s * b ≤ max a b := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; nlinarith
    · rw [max_eq_left hba]; nlinarith
  have h2 : min c d ≤ (1 - t) * c + t * d := by
    rcases le_total c d with hcd | hdc
    · rw [min_eq_left hcd]; nlinarith
    · rw [min_eq_right hdc]; nlinarith
  rcases hne with hab | hcd
  · have hlt : (1 - s) * a + s * b < max a b := by
      rcases lt_or_gt_of_ne hab with h | h
      · rw [max_eq_right (le_of_lt h)]; nlinarith
      · rw [max_eq_left (le_of_lt h)]; nlinarith
    linarith
  · have hlt : min c d < (1 - t) * c + t * d := by
      rcases lt_or_gt_of_ne hcd with h | h
      · rw [min_eq_left (le_of_lt h)]; nlinarith
      · rw [min_eq_right (le_of_lt h)]; nlinarith
    linarith

private def openSegsDisjointCert (a b c d : ℤ × ℤ × ℤ) : Bool :=
  sepLineCert a b c d || sepLineCert c d a b ||
  ((decide (a.2.1 ≠ b.2.1) || decide (c.2.1 ≠ d.2.1)) &&
    (decide (max a.2.1 b.2.1 ≤ min c.2.1 d.2.1) ||
      decide (max c.2.1 d.2.1 ≤ min a.2.1 b.2.1))) ||
  ((decide (a.2.2 ≠ b.2.2) || decide (c.2.2 ≠ d.2.2)) &&
    (decide (max a.2.2 b.2.2 ≤ min c.2.2 d.2.2) ||
      decide (max c.2.2 d.2.2 ≤ min a.2.2 b.2.2)))

private lemma openSegsDisjointCert_sound {D : ℤ} (hD : 0 < D) {a b c d : ℤ × ℤ × ℤ}
    (hcert : openSegsDisjointCert a b c d = true) :
    Disjoint (openSeg (toComplex D a) (toComplex D b))
      (openSeg (toComplex D c) (toComplex D d)) := by
  simp only [openSegsDisjointCert, Bool.or_eq_true, Bool.and_eq_true] at hcert
  rcases hcert with ((hs1 | hs2) | ⟨hne, hle⟩) | ⟨hne, hle⟩
  · exact sepLineCert_sound hD hs1
  · exact (sepLineCert_sound hD hs2).symm
  · refine Set.disjoint_left.mpr fun z h1 h2 ↦ ?_
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_openSeg_iff.mp h1
    obtain ⟨t, ht0, ht1, hteq⟩ := mem_openSeg_iff.mp h2
    have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hre : (1 - s) * (a.2.1 : ℝ) + s * (b.2.1 : ℝ) =
        (1 - t) * (c.2.1 : ℝ) + t * (d.2.1 : ℝ) := by
      have := congrArg Complex.re hteq
      simp only [toComplex, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at this
      field_simp [ne_of_gt hDr] at this; linarith
    simp only [decide_eq_true_eq] at hne hle
    have hner : (a.2.1 : ℝ) ≠ (b.2.1 : ℝ) ∨ (c.2.1 : ℝ) ≠ (d.2.1 : ℝ) :=
      hne.imp (by exact_mod_cast id) (by exact_mod_cast id)
    rcases hle with h | h
    · exact interval_open_disjoint hs0 hs1 ht0 ht1 hre hner (by exact_mod_cast h)
    · exact interval_open_disjoint ht0 ht1 hs0 hs1 hre.symm hner.symm (by exact_mod_cast h)
  · refine Set.disjoint_left.mpr fun z h1 h2 ↦ ?_
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_openSeg_iff.mp h1
    obtain ⟨t, ht0, ht1, hteq⟩ := mem_openSeg_iff.mp h2
    have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have him : (1 - s) * (a.2.2 : ℝ) + s * (b.2.2 : ℝ) =
        (1 - t) * (c.2.2 : ℝ) + t * (d.2.2 : ℝ) := by
      have := congrArg Complex.im hteq
      simp only [toComplex, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] at this
      field_simp [ne_of_gt hDr] at this; linarith
    simp only [decide_eq_true_eq] at hne hle
    have hner : (a.2.2 : ℝ) ≠ (b.2.2 : ℝ) ∨ (c.2.2 : ℝ) ≠ (d.2.2 : ℝ) :=
      hne.imp (by exact_mod_cast id) (by exact_mod_cast id)
    rcases hle with h | h
    · exact interval_open_disjoint hs0 hs1 ht0 ht1 him hner (by exact_mod_cast h)
    · exact interval_open_disjoint ht0 ht1 hs0 hs1 him.symm hner.symm (by exact_mod_cast h)

private def orientTri (a b c : ℤ × ℤ × ℤ) : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  if intCross3 a b c < 0 then (a, c, b) else (a, b, c)

private lemma openTri_orientTri (D : ℤ) (a b c : ℤ × ℤ × ℤ) :
    let t := orientTri a b c
    openTri (toComplex D t.1) (toComplex D t.2.1) (toComplex D t.2.2) =
      openTri (toComplex D a) (toComplex D b) (toComplex D c) := by
  dsimp only [orientTri]
  split_ifs
  · exact openTri_swap _ _ _
  · rfl

private lemma mem_openTri_cross_pos {A B C z : ℂ} (hpos : 0 < cross3 A B C)
    (hz : z ∈ openTri A B C) :
    0 < cross3 A B z ∧ 0 < cross3 B C z ∧ 0 < cross3 C A z := by
  obtain ⟨x, y, w, hx, hy, hw, hsum, rfl⟩ := hz
  rw [cross3_bary_ab A B C hsum, cross3_bary_bc A B C hsum, cross3_bary_ca A B C hsum]
  exact ⟨mul_pos hw hpos, mul_pos hx hpos, mul_pos hy hpos⟩

private def triDisjointPtCert (a b c p : ℤ × ℤ × ℤ) : Bool :=
  let t := orientTri a b c
  decide (0 < intCross3 t.1 t.2.1 t.2.2) &&
  (decide (intCross3 t.1 t.2.1 p ≤ 0) ||
    decide (intCross3 t.2.1 t.2.2 p ≤ 0) ||
    decide (intCross3 t.2.2 t.1 p ≤ 0))

private lemma triDisjointPtCert_sound {D : ℤ} (hD : 0 < D) {a b c p : ℤ × ℤ × ℤ}
    (hcert : triDisjointPtCert a b c p = true) :
    toComplex D p ∉ openTri (toComplex D a) (toComplex D b) (toComplex D c) := by
  rw [← openTri_orientTri D a b c]
  dsimp only [triDisjointPtCert] at hcert
  set t := orientTri a b c
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcert
  intro hm
  have ⟨hc1, hc2, hc3⟩ := mem_openTri_cross_pos (cross3_pos_of_int hD hcert.1) hm
  rcases hcert.2 with (h | h) | h
  · linarith [cross3_nonpos_of_int hD h]
  · linarith [cross3_nonpos_of_int hD h]
  · linarith [cross3_nonpos_of_int hD h]

private def triDisjointSegCert (a b c u v : ℤ × ℤ × ℤ) : Bool :=
  let t := orientTri a b c
  let c1 := intCross3 u v t.1
  let c2 := intCross3 u v t.2.1
  let c3 := intCross3 u v t.2.2
  decide (0 < intCross3 t.1 t.2.1 t.2.2) &&
  ((decide (intCross3 t.1 t.2.1 u ≤ 0) && decide (intCross3 t.1 t.2.1 v ≤ 0)) ||
   (decide (intCross3 t.2.1 t.2.2 u ≤ 0) && decide (intCross3 t.2.1 t.2.2 v ≤ 0)) ||
   (decide (intCross3 t.2.2 t.1 u ≤ 0) && decide (intCross3 t.2.2 t.1 v ≤ 0)) ||
   (decide (0 ≤ c1) && decide (0 ≤ c2) && decide (0 ≤ c3) &&
     (decide (0 < c1) || decide (0 < c2) || decide (0 < c3))) ||
   (decide (c1 ≤ 0) && decide (c2 ≤ 0) && decide (c3 ≤ 0) &&
     (decide (c1 < 0) || decide (c2 < 0) || decide (c3 < 0))))

private lemma triDisjointSegCert_sound {D : ℤ} (hD : 0 < D) {a b c u v : ℤ × ℤ × ℤ}
    (hcert : triDisjointSegCert a b c u v = true) :
    Disjoint (openTri (toComplex D a) (toComplex D b) (toComplex D c))
      (openSeg (toComplex D u) (toComplex D v)) := by
  rw [← openTri_orientTri D a b c]
  dsimp only [triDisjointSegCert] at hcert
  set t := orientTri a b c
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcert
  refine Set.disjoint_left.mpr fun z hzt hzs ↦ ?_
  have ⟨hc1, hc2, hc3⟩ := mem_openTri_cross_pos (cross3_pos_of_int hD hcert.1) hzt
  obtain ⟨s, hs0, hs1, hseq⟩ := mem_openSeg_iff.mp hzs
  rcases hcert.2 with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, hp⟩) |
      ⟨⟨⟨h1, h2⟩, h3⟩, hn⟩
  · rw [← hseq, cross3_lineMap] at hc1
    nlinarith [cross3_nonpos_of_int hD h1, cross3_nonpos_of_int hD h2]
  · rw [← hseq, cross3_lineMap] at hc2
    nlinarith [cross3_nonpos_of_int hD h1, cross3_nonpos_of_int hD h2]
  · rw [← hseq, cross3_lineMap] at hc3
    nlinarith [cross3_nonpos_of_int hD h1, cross3_nonpos_of_int hD h2]
  · obtain ⟨x, y, w, hx, hy, hw, hsum, hzeq⟩ := hzt
    have h0 : cross3 (toComplex D u) (toComplex D v) z = 0 := by
      rw [← hseq]; exact cross3_self_lineMap _ _ s
    rw [← hzeq, cross3_bary _ _ _ _ _ hsum] at h0
    have := cross3_nonneg_of_int hD h1; have := cross3_nonneg_of_int hD h2
    have := cross3_nonneg_of_int hD h3
    rcases hp with (hp | hp) | hp
    · nlinarith [cross3_pos_of_int hD hp]
    · nlinarith [cross3_pos_of_int hD hp]
    · nlinarith [cross3_pos_of_int hD hp]
  · obtain ⟨x, y, w, hx, hy, hw, hsum, hzeq⟩ := hzt
    have h0 : cross3 (toComplex D u) (toComplex D v) z = 0 := by
      rw [← hseq]; exact cross3_self_lineMap _ _ s
    rw [← hzeq, cross3_bary _ _ _ _ _ hsum] at h0
    have := cross3_nonpos_of_int hD h1; have := cross3_nonpos_of_int hD h2
    have := cross3_nonpos_of_int hD h3
    rcases hn with (hn | hn) | hn
    · nlinarith [cross3_neg_of_int hD hn]
    · nlinarith [cross3_neg_of_int hD hn]
    · nlinarith [cross3_neg_of_int hD hn]

private def triSideSepCert (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ × ℤ × ℤ) : Bool :=
  decide (0 < intCross3 a₁ b₁ c₁) &&
  ((decide (intCross3 a₁ b₁ a₂ ≤ 0) && decide (intCross3 a₁ b₁ b₂ ≤ 0) &&
    decide (intCross3 a₁ b₁ c₂ ≤ 0)) ||
   (decide (intCross3 b₁ c₁ a₂ ≤ 0) && decide (intCross3 b₁ c₁ b₂ ≤ 0) &&
    decide (intCross3 b₁ c₁ c₂ ≤ 0)) ||
   (decide (intCross3 c₁ a₁ a₂ ≤ 0) && decide (intCross3 c₁ a₁ b₂ ≤ 0) &&
    decide (intCross3 c₁ a₁ c₂ ≤ 0)))

private lemma triSideSepCert_sound {D : ℤ} (hD : 0 < D) {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ × ℤ × ℤ}
    (hcert : triSideSepCert a₁ b₁ c₁ a₂ b₂ c₂ = true) :
    Disjoint (openTri (toComplex D a₁) (toComplex D b₁) (toComplex D c₁))
      (openTri (toComplex D a₂) (toComplex D b₂) (toComplex D c₂)) := by
  simp only [triSideSepCert, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcert
  refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  have ⟨hc1, hc2, hc3⟩ := mem_openTri_cross_pos (cross3_pos_of_int hD hcert.1) hz1
  obtain ⟨x, y, w, hx, hy, hw, hsum, rfl⟩ := hz2
  rcases hcert.2 with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
  · rw [cross3_bary _ _ _ _ _ hsum] at hc1
    nlinarith [cross3_nonpos_of_int hD h1, cross3_nonpos_of_int hD h2, cross3_nonpos_of_int hD h3]
  · rw [cross3_bary _ _ _ _ _ hsum] at hc2
    nlinarith [cross3_nonpos_of_int hD h1, cross3_nonpos_of_int hD h2, cross3_nonpos_of_int hD h3]
  · rw [cross3_bary _ _ _ _ _ hsum] at hc3
    nlinarith [cross3_nonpos_of_int hD h1, cross3_nonpos_of_int hD h2, cross3_nonpos_of_int hD h3]

private def triDisjointTriCert (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ × ℤ × ℤ) : Bool :=
  let t₁ := orientTri a₁ b₁ c₁
  let t₂ := orientTri a₂ b₂ c₂
  triSideSepCert t₁.1 t₁.2.1 t₁.2.2 t₂.1 t₂.2.1 t₂.2.2 ||
  triSideSepCert t₂.1 t₂.2.1 t₂.2.2 t₁.1 t₁.2.1 t₁.2.2

private lemma triDisjointTriCert_sound {D : ℤ} (hD : 0 < D) {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ × ℤ × ℤ}
    (hcert : triDisjointTriCert a₁ b₁ c₁ a₂ b₂ c₂ = true) :
    Disjoint (openTri (toComplex D a₁) (toComplex D b₁) (toComplex D c₁))
      (openTri (toComplex D a₂) (toComplex D b₂) (toComplex D c₂)) := by
  rw [← openTri_orientTri D a₁ b₁ c₁, ← openTri_orientTri D a₂ b₂ c₂]
  simp only [triDisjointTriCert, Bool.or_eq_true] at hcert
  exact hcert.elim (triSideSepCert_sound hD) fun h ↦ (triSideSepCert_sound hD h).symm

private def checkAllPtSeg {n : ℕ} (coords : Fin n → ℤ × ℤ × ℤ)
    (edges : List (Fin n × Fin n)) : Bool :=
  edges.all fun e ↦ (List.finRange n).all fun w ↦
    ptNotOnOpenSegCert (coords e.1) (coords e.2) (coords w)

private def checkAllSegSeg {n : ℕ} (coords : Fin n → ℤ × ℤ × ℤ)
    (edges : List (Fin n × Fin n)) : Bool :=
  edges.all fun e₁ ↦ edges.all fun e₂ ↦
    (e₁.1 == e₂.1 && e₁.2 == e₂.2) || (e₁.1 == e₂.2 && e₁.2 == e₂.1) ||
    openSegsDisjointCert (coords e₁.1) (coords e₁.2) (coords e₂.1) (coords e₂.2)

private lemma isBaryDrawing_of_intCert {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b c : Fin n} (D : ℤ) (hD : 0 < D) (coords : Fin n → ℤ × ℤ × ℤ)
    (edges : List (Fin n × Fin n))
    (hsum : ∀ v, (coords v).1 + (coords v).2.1 + (coords v).2.2 = D)
    (ha : coords a = (D, 0, 0)) (hb : coords b = (0, D, 0)) (hc : coords c = (0, 0, D))
    (hpos : ∀ v, v ≠ a → v ≠ b → v ≠ c →
      0 < (coords v).1 ∧ 0 < (coords v).2.1 ∧ 0 < (coords v).2.2)
    (hinj : ∀ u v, (coords u).2.1 = (coords v).2.1 → (coords u).2.2 = (coords v).2.2 → u = v)
    (hcov : ∀ u v, G.Adj u v → ∃ e ∈ edges, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))
    (hpt : checkAllPtSeg coords edges = true)
    (hseg : checkAllSegSeg coords edges = true) :
    IsBaryDrawing G a b c (fun v ↦ toComplex D (coords v)) := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDr
  have hpt' : ∀ e ∈ edges, ∀ w,
      ptNotOnOpenSegCert (coords e.1) (coords e.2) (coords w) = true := fun e he w ↦
    List.all_eq_true.mp (List.all_eq_true.mp hpt e he) w (List.mem_finRange w)
  have hseg' : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, s(e₁.1, e₁.2) ≠ s(e₂.1, e₂.2) →
      openSegsDisjointCert (coords e₁.1) (coords e₁.2) (coords e₂.1) (coords e₂.2) = true := by
    intro e₁ he₁ e₂ he₂ hne
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hseg e₁ he₁) e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | hok
    · exact absurd (by rw [h1, h2]) hne
    · exact absurd (by rw [h1, h2]; exact Sym2.eq_swap) hne
    · exact hok
  have hinjν : Function.Injective (fun v ↦ toComplex D (coords v)) := by
    intro u v huv
    have hre : ((coords u).2.1 : ℝ) / (D : ℝ) = ((coords v).2.1 : ℝ) / (D : ℝ) :=
      congrArg Complex.re huv
    have him : ((coords u).2.2 : ℝ) / (D : ℝ) = ((coords v).2.2 : ℝ) / (D : ℝ) :=
      congrArg Complex.im huv
    exact hinj u v (by exact_mod_cast (div_left_inj₀ hDne).mp hre)
      (by exact_mod_cast (div_left_inj₀ hDne).mp him)
  refine ⟨SimpleGraph.isPlanarDrawing_iff.mpr ⟨hinjν,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (hinjν.ne h.ne),
    fun u v _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro u v hadj w
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hcov u v hadj
    · exact ptNotOnOpenSegCert_sound hD (hpt' e he w)
    · change toComplex D (coords w) ∉ openSeg (toComplex D (coords e.2)) (toComplex D (coords e.1))
      rw [openSeg_symm]
      exact ptNotOnOpenSegCert_sound hD (hpt' e he w)
  · intro u v u' v' h h' hne
    obtain ⟨e₁, he₁, heq₁⟩ := hcov u v h
    obtain ⟨e₂, he₂, heq₂⟩ := hcov u' v' h'
    have hs₁ : s(e₁.1, e₁.2) = s(u, v) := by
      rcases heq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    have hs₂ : s(e₂.1, e₂.2) = s(u', v') := by
      rcases heq₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    have hd := openSegsDisjointCert_sound hD (hseg' e₁ he₁ e₂ he₂ (by rw [hs₁, hs₂]; exact hne))
    change Disjoint (openSeg _ _) (openSeg _ _)
    dsimp only
    rcases heq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases heq₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd
    · rw [openSeg_symm (toComplex D (coords e₂.1))]; exact hd
    · rw [openSeg_symm (toComplex D (coords e₁.1))]; exact hd
    · rw [openSeg_symm (toComplex D (coords e₁.1)), openSeg_symm (toComplex D (coords e₂.1))]
      exact hd
  · apply Complex.ext <;> simp [toComplex, ha]
  · apply Complex.ext <;> simp [toComplex, hb, hDne]
  · apply Complex.ext <;> simp [toComplex, hc, hDne]
  · intro v hva hvb hvc
    rw [openTri0_iff]
    obtain ⟨h1, h2, h3⟩ := hpos v hva hvb hvc
    have hs : ((coords v).1 : ℝ) + ((coords v).2.1 : ℝ) + ((coords v).2.2 : ℝ) = (D : ℝ) := by
      exact_mod_cast hsum v
    have h1r : (0 : ℝ) < ((coords v).1 : ℝ) := by exact_mod_cast h1
    simp only [toComplex]
    refine ⟨div_pos (by exact_mod_cast h2) hDr, div_pos (by exact_mod_cast h3) hDr, ?_⟩
    rw [← add_div, div_lt_one hDr]; linarith

/-! ### 4. Concrete Barycentric Drawings of $T^-$, $T^+$, and $H_{\mathrm{base}}$ -/

private def tmCoords : Fin 4 → ℤ × ℤ × ℤ
  | 0 => (3, 0, 0)
  | 1 => (0, 3, 0)
  | 2 => (0, 0, 3)
  | 3 => (1, 1, 1)

private def tmEdgeList : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private lemma isBaryDrawing_TMinus :
    IsBaryDrawing TMinus.ground tmU tmV tmW (fun v ↦ toComplex 3 (tmCoords v)) :=
  isBaryDrawing_of_intCert 3 (by decide) tmCoords tmEdgeList
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun u v h ↦ by
      have hne : u ≠ v := TMinus_adj.mp h
      revert u v hne; decide)
    (by decide) (by decide)

/-- The underlying simple graph of $T^- = (K_4, -)$ is straight-line planar. -/
theorem isStraightLinePlanar_TMinus : TMinus.ground.IsStraightLinePlanar :=
  isBaryDrawing_TMinus.isStraightLinePlanar

private def tpCoords : Fin 9 → ℤ × ℤ × ℤ
  | 0 => (5, 0, 0)
  | 1 => (0, 5, 0)
  | 2 => (0, 0, 5)
  | 3 => (1, 2, 2)
  | 4 => (2, 2, 1)
  | 5 => (2, 1, 2)
  | 6 => (3, 1, 1)
  | 7 => (1, 3, 1)
  | 8 => (1, 1, 3)

private def tpEdgeList : List (Fin 9 × Fin 9) :=
  tpEdges.map fun e ↦ (e.1, e.2.1)

private lemma isBaryDrawing_TPlus :
    IsBaryDrawing TPlus.ground tpU tpV tpW (fun v ↦ toComplex 5 (tpCoords v)) :=
  isBaryDrawing_of_intCert 5 (by decide) tpCoords tpEdgeList
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun u v h ↦ by
      have hne : tpSignFn u v ≠ 0 := TPlus_adj.mp h
      revert u v hne; decide)
    (by decide) (by decide)

/-- The underlying simple graph of the positive filling $T^+$ (Figure 1(b)) is straight-line
planar. -/
theorem isStraightLinePlanar_TPlus : TPlus.ground.IsStraightLinePlanar :=
  isBaryDrawing_TPlus.isStraightLinePlanar

private def hbCoords : Fin 11 → ℤ × ℤ × ℤ
  | 0 => (27, 0, 0)
  | 1 => (0, 27, 0)
  | 2 => (0, 0, 27)
  | 3 => (9, 3, 15)
  | 4 => (3, 9, 15)
  | 5 => (15, 3, 9)
  | 6 => (9, 15, 3)
  | 7 => (3, 15, 9)
  | 8 => (15, 9, 3)
  | 9 => (9, 7, 11)
  | 10 => (9, 11, 7)

private def hbEdgeList : List (Fin 11 × Fin 11) :=
  hbEdges.map fun e ↦ (e.1, e.2.1)

private lemma hbEdgeList_cov (u v : Fin 11) (h : HBase.ground.Adj u v) :
    ∃ e ∈ hbEdgeList, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
  have hne : hbSignFn u v ≠ 0 := HBase_adj.mp h
  revert u v hne; decide

private lemma isBaryDrawing_HBase :
    IsBaryDrawing HBase.ground hbW1 hbW2 hbW3 (fun v ↦ toComplex 27 (hbCoords v)) :=
  isBaryDrawing_of_intCert 27 (by decide) hbCoords hbEdgeList
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hbEdgeList_cov (by decide) (by decide)

/-! ### 5. Gluing $\widehat{H}$ from $H_{\mathrm{base}}$, $T^-$, and $T^+$ -/

private def hhFace : Fin 7 ⊕ Fin 2 → Fin 11 × Fin 11 × Fin 11
  | Sum.inl k => redFaces k
  | Sum.inr 0 => (hbT, hbS1, hbS)
  | Sum.inr 1 => (hbT2, hbS2, hbS)

private abbrev hhFillerV : Fin 7 ⊕ Fin 2 → Type
  | Sum.inl _ => Fin 4
  | Sum.inr _ => Fin 9

private def hhFillerG : ∀ i : Fin 7 ⊕ Fin 2, SimpleGraph (hhFillerV i)
  | Sum.inl _ => TMinus.ground
  | Sum.inr _ => TPlus.ground

private def hhFillerP : ∀ i : Fin 7 ⊕ Fin 2, hhFillerV i
  | Sum.inl _ => tmU
  | Sum.inr _ => tpU

private def hhFillerQ : ∀ i : Fin 7 ⊕ Fin 2, hhFillerV i
  | Sum.inl _ => tmV
  | Sum.inr _ => tpV

private def hhFillerR : ∀ i : Fin 7 ⊕ Fin 2, hhFillerV i
  | Sum.inl _ => tmW
  | Sum.inr _ => tpW

private noncomputable def hhFillerMu : ∀ i : Fin 7 ⊕ Fin 2, hhFillerV i → ℂ
  | Sum.inl _ => fun w ↦ toComplex 3 (tmCoords w)
  | Sum.inr _ => fun w ↦ toComplex 5 (tpCoords w)

private def hhFillerEmbed : ∀ i : Fin 7 ⊕ Fin 2, hhFillerV i → Fin 30
  | Sum.inl k => embedRed k
  | Sum.inr 0 => embedP
  | Sum.inr 1 => embedQ

private noncomputable def hhPos (v : Fin 30) : ℂ :=
  if h1 : v.val < 11 then
    toComplex 27 (hbCoords ⟨v.val, h1⟩)
  else if h2 : v.val < 18 then
    let f := redFaces ⟨v.val - 11, by omega⟩
    triAff (toComplex 27 (hbCoords f.1)) (toComplex 27 (hbCoords f.2.1))
      (toComplex 27 (hbCoords f.2.2)) (toComplex 3 (tmCoords tmT))
  else if h3 : v.val < 24 then
    triAff (toComplex 27 (hbCoords hbT)) (toComplex 27 (hbCoords hbS1))
      (toComplex 27 (hbCoords hbS)) (toComplex 5 (tpCoords ⟨v.val - 15, by omega⟩))
  else
    triAff (toComplex 27 (hbCoords hbT2)) (toComplex 27 (hbCoords hbS2))
      (toComplex 27 (hbCoords hbS)) (toComplex 5 (tpCoords ⟨v.val - 21, by omega⟩))

private lemma hhPos_embedHBase (v : Fin 11) :
    hhPos (embedHBase v) = toComplex 27 (hbCoords v) := by
  have hv : (embedHBase v).val = v.val := by revert v; decide
  unfold hhPos
  split_ifs <;> try omega
  congr 2

private lemma tmPt_0 : toComplex 3 (tmCoords 0) = 0 := isBaryDrawing_TMinus.2.1
private lemma tmPt_1 : toComplex 3 (tmCoords 1) = 1 := isBaryDrawing_TMinus.2.2.1
private lemma tmPt_2 : toComplex 3 (tmCoords 2) = Complex.I := isBaryDrawing_TMinus.2.2.2.1
private lemma tpPt_0 : toComplex 5 (tpCoords 0) = 0 := isBaryDrawing_TPlus.2.1
private lemma tpPt_1 : toComplex 5 (tpCoords 1) = 1 := isBaryDrawing_TPlus.2.2.1
private lemma tpPt_2 : toComplex 5 (tpCoords 2) = Complex.I := isBaryDrawing_TPlus.2.2.2.1

private lemma hhPos_filler (i : Fin 7 ⊕ Fin 2) (w : hhFillerV i) :
    hhPos (hhFillerEmbed i w) =
      triAff (toComplex 27 (hbCoords (hhFace i).1))
        (toComplex 27 (hbCoords (hhFace i).2.1))
        (toComplex 27 (hbCoords (hhFace i).2.2)) (hhFillerMu i w) := by
  rcases i with k | j
  · match w with
    | 0 =>
      dsimp only [hhFace, hhFillerMu]
      change hhPos (embedHBase (redFaces k).1) = _
      rw [hhPos_embedHBase, tmPt_0, triAff_zero]
    | 1 =>
      dsimp only [hhFace, hhFillerMu]
      change hhPos (embedHBase (redFaces k).2.1) = _
      rw [hhPos_embedHBase, tmPt_1, triAff_one]
    | 2 =>
      dsimp only [hhFace, hhFillerMu]
      change hhPos (embedHBase (redFaces k).2.2) = _
      rw [hhPos_embedHBase, tmPt_2, triAff_I]
    | 3 =>
      have hval : (embedRed k tmT).val = 11 + k.val := by revert k; decide
      change hhPos (embedRed k tmT) = _
      unfold hhPos
      split_ifs with ha hb hc
      · omega
      · have hk : (⟨(embedRed k tmT).val - 11, by omega⟩ : Fin 7) = k := by
          ext; dsimp; omega
        rw [hk]; rfl
      · omega
      · omega
  · match j with
    | 0 =>
      match w with
      | 0 =>
        dsimp only [hhFace, hhFillerMu]
        change hhPos (embedHBase hbT) = _
        rw [hhPos_embedHBase, tpPt_0, triAff_zero]
      | 1 =>
        dsimp only [hhFace, hhFillerMu]
        change hhPos (embedHBase hbS1) = _
        rw [hhPos_embedHBase, tpPt_1, triAff_one]
      | 2 =>
        dsimp only [hhFace, hhFillerMu]
        change hhPos (embedHBase hbS) = _
        rw [hhPos_embedHBase, tpPt_2, triAff_I]
      | 3 | 4 | 5 | 6 | 7 | 8 =>
        change hhPos (embedP _) = _
        simp only [hhPos, hhFace, hhFillerMu]; rfl
    | 1 =>
      match w with
      | 0 =>
        dsimp only [hhFace, hhFillerMu]
        change hhPos (embedHBase hbT2) = _
        rw [hhPos_embedHBase, tpPt_0, triAff_zero]
      | 1 =>
        dsimp only [hhFace, hhFillerMu]
        change hhPos (embedHBase hbS2) = _
        rw [hhPos_embedHBase, tpPt_1, triAff_one]
      | 2 =>
        dsimp only [hhFace, hhFillerMu]
        change hhPos (embedHBase hbS) = _
        rw [hhPos_embedHBase, tpPt_2, triAff_I]
      | 3 | 4 | 5 | 6 | 7 | 8 =>
        change hhPos (embedQ _) = _
        simp only [hhPos, hhFace, hhFillerMu]; rfl

private lemma hh_eq_embedP : ∀ (x : Fin 30) (h1 : 18 ≤ x.val) (h2 : x.val < 24),
    x = embedP ⟨x.val - 15, by omega⟩ := by decide

private lemma hh_eq_embedQ : ∀ (x : Fin 30) (h1 : 24 ≤ x.val),
    x = embedQ ⟨x.val - 21, by omega⟩ := by decide

private lemma tp_ne_outer_of_ge3 :
    ∀ x : Fin 9, 3 ≤ x.val → x ≠ tpU ∧ x ≠ tpV ∧ x ≠ tpW := by decide

private lemma hh_vertex_cases (v : Fin 30) :
    (∃ v₀ : Fin 11, v = embedHBase v₀) ∨
    ∃ (i : Fin 7 ⊕ Fin 2) (w : hhFillerV i),
      w ≠ hhFillerP i ∧ w ≠ hhFillerQ i ∧ w ≠ hhFillerR i ∧ v = hhFillerEmbed i w := by
  by_cases h1 : v.val < 11
  · left; exact ⟨⟨v.val, h1⟩, by ext; rfl⟩
  · right
    by_cases h2 : v.val < 18
    · refine ⟨Sum.inl ⟨v.val - 11, by omega⟩, tmT, by change tmT ≠ tmU; decide,
        by change tmT ≠ tmV; decide, by change tmT ≠ tmW; decide, ?_⟩
      ext; change v.val = 11 + (v.val - 11); omega
    · by_cases h3 : v.val < 24
      · let w : Fin 9 := ⟨v.val - 15, by omega⟩
        obtain ⟨hp, hq, hr⟩ := tp_ne_outer_of_ge3 w (by dsimp [w]; omega)
        exact ⟨Sum.inr 0, w, hp, hq, hr, hh_eq_embedP v (by omega) h3⟩
      · let w : Fin 9 := ⟨v.val - 21, by omega⟩
        obtain ⟨hp, hq, hr⟩ := tp_ne_outer_of_ge3 w (by dsimp [w]; omega)
        exact ⟨Sum.inr 1, w, hp, hq, hr, hh_eq_embedQ v (by omega)⟩

private lemma hh_edge_from_red (k : Fin 7) (v : Fin 30)
    (h : hhSignFn (embedRed k tmT) v ≠ 0) :
    ∃ w : Fin 4, w ≠ tmT ∧ v = embedRed k w := by
  revert k v h; decide

private lemma hh_edge_from_P (a : Fin 9) (ha : 3 ≤ a.val) (v : Fin 30)
    (h : hhSignFn (embedP a) v ≠ 0) :
    ∃ b : Fin 9, tpSignFn a b ≠ 0 ∧ v = embedP b := by
  revert a ha v h; decide

private lemma hh_edge_from_Q (a : Fin 9) (ha : 3 ≤ a.val) (v : Fin 30)
    (h : hhSignFn (embedQ a) v ≠ 0) :
    ∃ b : Fin 9, tpSignFn a b ≠ 0 ∧ v = embedQ b := by
  revert a ha v h; decide

private lemma hh_edge_cases_aux (u v : Fin 30) (h : HHat.ground.Adj u v) (hu : 11 ≤ u.val) :
    ∃ (i : Fin 7 ⊕ Fin 2) (w₁ w₂ : hhFillerV i),
      (hhFillerG i).Adj w₁ w₂ ∧
      (w₁ ≠ hhFillerP i ∧ w₁ ≠ hhFillerQ i ∧ w₁ ≠ hhFillerR i) ∧
      u = hhFillerEmbed i w₁ ∧ v = hhFillerEmbed i w₂ := by
  have hne : hhSignFn u v ≠ 0 := HHat_adj.mp h
  by_cases h2 : u.val < 18
  · let k : Fin 7 := ⟨u.val - 11, by omega⟩
    have huk : u = embedRed k tmT := by ext; change u.val = 11 + (u.val - 11); omega
    rw [huk] at hne
    obtain ⟨w, hwt, rfl⟩ := hh_edge_from_red k v hne
    exact ⟨Sum.inl k, tmT, w, TMinus_adj.mpr hwt.symm,
      ⟨by change tmT ≠ tmU; decide, by change tmT ≠ tmV; decide,
        by change tmT ≠ tmW; decide⟩, huk, rfl⟩
  · by_cases h3 : u.val < 24
    · let a : Fin 9 := ⟨u.val - 15, by omega⟩
      have hua : u = embedP a := hh_eq_embedP u (by omega) h3
      rw [hua] at hne
      obtain ⟨b, hab, rfl⟩ := hh_edge_from_P a (by dsimp [a]; omega) v hne
      exact ⟨Sum.inr 0, a, b, TPlus_adj.mpr hab,
        tp_ne_outer_of_ge3 a (by dsimp [a]; omega), hua, rfl⟩
    · let a : Fin 9 := ⟨u.val - 21, by omega⟩
      have hua : u = embedQ a := hh_eq_embedQ u (by omega)
      rw [hua] at hne
      obtain ⟨b, hab, rfl⟩ := hh_edge_from_Q a (by dsimp [a]; omega) v hne
      exact ⟨Sum.inr 1, a, b, TPlus_adj.mpr hab,
        tp_ne_outer_of_ge3 a (by dsimp [a]; omega), hua, rfl⟩

private lemma hh_edge_cases ⦃u v : Fin 30⦄ (h : HHat.ground.Adj u v) :
    (∃ u₀ v₀ : Fin 11, HBase.ground.Adj u₀ v₀ ∧ u = embedHBase u₀ ∧ v = embedHBase v₀) ∨
    ∃ (i : Fin 7 ⊕ Fin 2) (w₁ w₂ : hhFillerV i),
      (hhFillerG i).Adj w₁ w₂ ∧
      ((w₁ ≠ hhFillerP i ∧ w₁ ≠ hhFillerQ i ∧ w₁ ≠ hhFillerR i) ∨
       (w₂ ≠ hhFillerP i ∧ w₂ ≠ hhFillerQ i ∧ w₂ ≠ hhFillerR i)) ∧
      u = hhFillerEmbed i w₁ ∧ v = hhFillerEmbed i w₂ := by
  by_cases hu : 11 ≤ u.val
  · right
    obtain ⟨i, w₁, w₂, hadj, hint, rfl, rfl⟩ := hh_edge_cases_aux u v h hu
    exact ⟨i, w₁, w₂, hadj, Or.inl hint, rfl, rfl⟩
  · by_cases hv : 11 ≤ v.val
    · right
      obtain ⟨i, w₂, w₁, hadj, hint, rfl, rfl⟩ := hh_edge_cases_aux v u h.symm hv
      exact ⟨i, w₁, w₂, hadj.symm, Or.inr hint, rfl, rfl⟩
    · left
      let u₀ : Fin 11 := ⟨u.val, by omega⟩
      let v₀ : Fin 11 := ⟨v.val, by omega⟩
      have hu0 : u = embedHBase u₀ := by ext; rfl
      have hv0 : v = embedHBase v₀ := by ext; rfl
      have hne : hbSignFn u₀ v₀ ≠ 0 := by
        rw [← hhSignFn_embedHBase, ← hu0, ← hv0]
        exact HHat_adj.mp h
      exact ⟨u₀, v₀, HBase_adj.mpr hne, hu0, hv0⟩

private def hhFaceList : List (Fin 7 ⊕ Fin 2) :=
  (List.finRange 7).map Sum.inl ++ (List.finRange 2).map Sum.inr

private lemma mem_hhFaceList (i : Fin 7 ⊕ Fin 2) : i ∈ hhFaceList := by
  rcases i with k | j
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

private def checkHHFaceSeg : Bool :=
  hhFaceList.all fun i ↦ hbEdgeList.all fun e ↦
    triDisjointSegCert (hbCoords (hhFace i).1) (hbCoords (hhFace i).2.1)
      (hbCoords (hhFace i).2.2) (hbCoords e.1) (hbCoords e.2)

private lemma isBaryDrawing_HHat :
    IsBaryDrawing HHat.ground hhW1 hhW2 hhW3 hhPos := by
  have hface_nd : ∀ i : Fin 7 ⊕ Fin 2,
      intCross3 (hbCoords (hhFace i).1) (hbCoords (hhFace i).2.1)
        (hbCoords (hhFace i).2.2) ≠ 0 := by decide
  have hface_pt : ∀ (i : Fin 7 ⊕ Fin 2) (v₀ : Fin 11),
      triDisjointPtCert (hbCoords (hhFace i).1) (hbCoords (hhFace i).2.1)
        (hbCoords (hhFace i).2.2) (hbCoords v₀) = true := by decide
  have hface_seg_all : checkHHFaceSeg = true := by decide
  have hface_seg : ∀ (i : Fin 7 ⊕ Fin 2), ∀ e ∈ hbEdgeList,
      triDisjointSegCert (hbCoords (hhFace i).1) (hbCoords (hhFace i).2.1)
        (hbCoords (hhFace i).2.2) (hbCoords e.1) (hbCoords e.2) = true := fun i e he ↦
    List.all_eq_true.mp (List.all_eq_true.mp hface_seg_all i (mem_hhFaceList i)) e he
  have hface_tri : ∀ (i j : Fin 7 ⊕ Fin 2), i ≠ j →
      triDisjointTriCert (hbCoords (hhFace i).1) (hbCoords (hhFace i).2.1)
        (hbCoords (hhFace i).2.2) (hbCoords (hhFace j).1) (hbCoords (hhFace j).2.1)
        (hbCoords (hhFace j).2.2) = true := by decide
  have hB : ∀ i : Fin 7 ⊕ Fin 2,
      IsBaryDrawing (hhFillerG i) (hhFillerP i) (hhFillerQ i) (hhFillerR i) (hhFillerMu i) := by
    rintro (k | j)
    · exact isBaryDrawing_TMinus
    · exact isBaryDrawing_TPlus
  have hD : (0 : ℤ) < 27 := by decide
  have hD2 : ((27 : ℤ) : ℝ) ^ 2 ≠ 0 := by norm_num
  exact isBaryDrawing_glue isBaryDrawing_HBase hhFace hhFillerG hhFillerP hhFillerQ hhFillerR
    hhFillerMu hB embedHBase hhFillerEmbed hhPos hhPos_embedHBase hhPos_filler
    hh_vertex_cases hh_edge_cases
    (fun i ↦ by
      rw [cross3_toComplex hD]
      exact div_ne_zero (by exact_mod_cast hface_nd i) hD2)
    (fun i v₀ ↦ triDisjointPtCert_sound hD (hface_pt i v₀))
    (fun i u₀ v₀ hadj ↦ by
      obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hbEdgeList_cov u₀ v₀ hadj
      · exact triDisjointSegCert_sound hD (hface_seg i e he)
      · rw [openSeg_symm]
        exact triDisjointSegCert_sound hD (hface_seg i e he))
    (fun i j hij ↦ triDisjointTriCert_sound hD (hface_tri i j hij))

/-- The underlying simple graph of the 30-vertex gadget $\widehat{H}$ (Figure 2) is straight-line
planar. -/
theorem isStraightLinePlanar_HHat : HHat.ground.IsStraightLinePlanar :=
  isBaryDrawing_HHat.isStraightLinePlanar

/-! ### 6. Gluing $G_{85}$ from the Frame $K_4$ and 3 Copies of $\widehat{H}$ -/

private def k4Face : Fin 3 → Fin 4 × Fin 4 × Fin 4
  | 0 => (0, 1, 3)
  | 1 => (1, 2, 3)
  | 2 => (2, 0, 3)

private noncomputable def g85Pos (v : Fin 85) : ℂ :=
  if h0 : v.val < 4 then
    toComplex 3 (tmCoords ⟨v.val, h0⟩)
  else if h1 : v.val < 31 then
    triAff (toComplex 3 (tmCoords 0)) (toComplex 3 (tmCoords 1)) (toComplex 3 (tmCoords 3))
      (hhPos ⟨v.val - 1, by omega⟩)
  else if h2 : v.val < 58 then
    triAff (toComplex 3 (tmCoords 1)) (toComplex 3 (tmCoords 2)) (toComplex 3 (tmCoords 3))
      (hhPos ⟨v.val - 28, by omega⟩)
  else
    triAff (toComplex 3 (tmCoords 2)) (toComplex 3 (tmCoords 0)) (toComplex 3 (tmCoords 3))
      (hhPos ⟨v.val - 55, by omega⟩)

private lemma g85Pos_embedK4 (v : Fin 4) :
    g85Pos (embedK4 v) = toComplex 3 (tmCoords v) := by
  have hv : (embedK4 v).val = v.val := by revert v; decide
  unfold g85Pos
  split_ifs <;> try omega
  congr 2

private lemma embedHHat_int_val : ∀ (k : Fin 3) (x : Fin 30), 3 ≤ x.val →
    (embedHHat k x).val = 4 + 27 * k.val + (x.val - 3) := by decide

private lemma g85Pos_embedHHat (c : Fin 3) (w : Fin 30) :
    g85Pos (embedHHat c w) =
      triAff (toComplex 3 (tmCoords (k4Face c).1))
        (toComplex 3 (tmCoords (k4Face c).2.1))
        (toComplex 3 (tmCoords (k4Face c).2.2)) (hhPos w) := by
  by_cases hw0 : w = hhW1
  · subst hw0
    rw [isBaryDrawing_HHat.2.1, triAff_zero]
    match c with
    | 0 => exact g85Pos_embedK4 0
    | 1 => exact g85Pos_embedK4 1
    | 2 => exact g85Pos_embedK4 2
  · by_cases hw1 : w = hhW2
    · subst hw1
      rw [isBaryDrawing_HHat.2.2.1, triAff_one]
      match c with
      | 0 => exact g85Pos_embedK4 1
      | 1 => exact g85Pos_embedK4 2
      | 2 => exact g85Pos_embedK4 0
    · by_cases hw2 : w = hhW3
      · subst hw2
        rw [isBaryDrawing_HHat.2.2.2.1, triAff_I]
        match c with
        | 0 => exact g85Pos_embedK4 3
        | 1 => exact g85Pos_embedK4 3
        | 2 => exact g85Pos_embedK4 3
      · have hw3 : 3 ≤ w.val := by
          have h0 : w.val ≠ 0 := fun h ↦ hw0 (Fin.ext h)
          have h1 : w.val ≠ 1 := fun h ↦ hw1 (Fin.ext h)
          have h2 : w.val ≠ 2 := fun h ↦ hw2 (Fin.ext h)
          omega
        match c with
        | 0 =>
          have hval := embedHHat_int_val 0 w hw3
          unfold g85Pos k4Face
          split_ifs with h0 h1 h2
          · omega
          · congr 2; exact Fin.ext (by dsimp; omega)
          · omega
          · omega
        | 1 =>
          have hval := embedHHat_int_val 1 w hw3
          unfold g85Pos k4Face
          split_ifs with h0 h1 h2
          · omega
          · omega
          · congr 2; exact Fin.ext (by dsimp; omega)
          · omega
        | 2 =>
          have hval := embedHHat_int_val 2 w hw3
          unfold g85Pos k4Face
          split_ifs with h0 h1 h2
          · omega
          · omega
          · omega
          · congr 2; exact Fin.ext (by dsimp; omega)

private lemma hh_ne_outer_of_ge3 :
    ∀ x : Fin 30, 3 ≤ x.val → x ≠ hhW1 ∧ x ≠ hhW2 ∧ x ≠ hhW3 := by decide

private lemma g85_vertex_cases (v : Fin 85) :
    (∃ v₀ : Fin 4, v = embedK4 v₀) ∨
    ∃ (c : Fin 3) (w : Fin 30),
      w ≠ hhW1 ∧ w ≠ hhW2 ∧ w ≠ hhW3 ∧ v = embedHHat c w := by
  by_cases h0 : v.val < 4
  · left; exact ⟨⟨v.val, h0⟩, by ext; rfl⟩
  · right
    by_cases h1 : v.val < 31
    · let w : Fin 30 := ⟨v.val - 1, by omega⟩
      obtain ⟨hw1, hw2, hw3⟩ := hh_ne_outer_of_ge3 w (by dsimp [w]; omega)
      refine ⟨0, w, hw1, hw2, hw3, ?_⟩
      ext; rw [embedHHat_int_val 0 w (by dsimp [w]; omega)]; dsimp [w]; omega
    · by_cases h2 : v.val < 58
      · let w : Fin 30 := ⟨v.val - 28, by omega⟩
        obtain ⟨hw1, hw2, hw3⟩ := hh_ne_outer_of_ge3 w (by dsimp [w]; omega)
        refine ⟨1, w, hw1, hw2, hw3, ?_⟩
        ext; rw [embedHHat_int_val 1 w (by dsimp [w]; omega)]; dsimp [w]; omega
      · let w : Fin 30 := ⟨v.val - 55, by omega⟩
        obtain ⟨hw1, hw2, hw3⟩ := hh_ne_outer_of_ge3 w (by dsimp [w]; omega)
        refine ⟨2, w, hw1, hw2, hw3, ?_⟩
        ext; rw [embedHHat_int_val 2 w (by dsimp [w]; omega)]; dsimp [w]; omega

private lemma isBaryDrawing_G85 :
    IsBaryDrawing G85.ground (embedK4 tmU) (embedK4 tmV) (embedK4 tmW) g85Pos := by
  have hface_nd : ∀ c : Fin 3,
      intCross3 (tmCoords (k4Face c).1) (tmCoords (k4Face c).2.1)
        (tmCoords (k4Face c).2.2) ≠ 0 := by decide
  have hface_pt : ∀ (c : Fin 3) (v₀ : Fin 4),
      triDisjointPtCert (tmCoords (k4Face c).1) (tmCoords (k4Face c).2.1)
        (tmCoords (k4Face c).2.2) (tmCoords v₀) = true := by decide
  have hface_seg : ∀ (c : Fin 3), ∀ e ∈ tmEdgeList,
      triDisjointSegCert (tmCoords (k4Face c).1) (tmCoords (k4Face c).2.1)
        (tmCoords (k4Face c).2.2) (tmCoords e.1) (tmCoords e.2) = true := by decide
  have hface_tri : ∀ (c₁ c₂ : Fin 3), c₁ ≠ c₂ →
      triDisjointTriCert (tmCoords (k4Face c₁).1) (tmCoords (k4Face c₁).2.1)
        (tmCoords (k4Face c₁).2.2) (tmCoords (k4Face c₂).1) (tmCoords (k4Face c₂).2.1)
        (tmCoords (k4Face c₂).2.2) = true := by decide
  have hD : (0 : ℤ) < 3 := by decide
  have hD2 : ((3 : ℤ) : ℝ) ^ 2 ≠ 0 := by norm_num
  have hcov : ∀ u v : Fin 4, TMinus.ground.Adj u v →
      ∃ e ∈ tmEdgeList, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := fun u v h ↦ by
    have hne : u ≠ v := TMinus_adj.mp h
    revert u v hne; decide
  refine isBaryDrawing_glue isBaryDrawing_TMinus k4Face (fun _ ↦ HHat.ground)
    (fun _ ↦ hhW1) (fun _ ↦ hhW2) (fun _ ↦ hhW3) (fun _ ↦ hhPos)
    (fun _ ↦ isBaryDrawing_HHat) embedK4 embedHHat g85Pos g85Pos_embedK4 g85Pos_embedHHat
    g85_vertex_cases ?_
    (fun c ↦ by
      rw [cross3_toComplex hD]
      exact div_ne_zero (by exact_mod_cast hface_nd c) hD2)
    (fun c v₀ ↦ triDisjointPtCert_sound hD (hface_pt c v₀))
    (fun c u₀ v₀ hadj ↦ by
      obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hcov u₀ v₀ hadj
      · exact triDisjointSegCert_sound hD (hface_seg c e he)
      · rw [openSeg_symm]
        exact triDisjointSegCert_sound hD (hface_seg c e he))
    (fun c₁ c₂ hne ↦ triDisjointTriCert_sound hD (hface_tri c₁ c₂ hne))
  intro u v hadj
  rcases G85_adj_iff_cases.mp hadj with ⟨hne, hu, hv⟩ | ⟨c, a, b, hint, hhh, rfl, rfl⟩
  · left
    refine ⟨⟨u.val, hu⟩, ⟨v.val, hv⟩, TMinus_adj.mpr ?_, by ext; rfl, by ext; rfl⟩
    intro h; exact hne (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
  · right
    exact ⟨c, a, b, hhh,
      hint.imp (hh_ne_outer_of_ge3 a) (hh_ne_outer_of_ge3 b), rfl, rfl⟩

/-- The underlying simple graph of the 85-vertex graph $(G, \sigma)$ (`G85`) is straight-line
planar. -/
theorem isStraightLinePlanar_G85 : G85.ground.IsStraightLinePlanar :=
  isBaryDrawing_G85.isStraightLinePlanar

/-- The underlying simple graph of `G85` is topologically planar. -/
theorem isTopologicallyPlanar_G85 : G85.ground.IsTopologicallyPlanar :=
  isStraightLinePlanar_G85.isTopologicallyPlanar

/-- The underlying simple graph of `G85` is a maximal planar graph (planar triangulation) on 85
vertices with $249 = 3 \cdot 85 - 6$ edges. -/
theorem isMaximalPlanarGraph_G85 : G85.ground.IsMaximalPlanarGraph :=
  SimpleGraph.IsMaximalPlanarGraph.of_isTopologicallyPlanar
    (by simp) isTopologicallyPlanar_G85
    (by rw [ncard_edgeSet_G85]; simp)

end Papers.arxiv_2610_34118
