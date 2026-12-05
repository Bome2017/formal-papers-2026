module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Fabien Feschet,
   Yan Gerard, "Shadoks Approach to Parallel Reconfiguration of Triangulations",
   arXiv:2603.21293, https://arxiv.org/abs/2603.21293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Sym.Sym2
public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import PaperLib.Geometry.Euclidean.CrescentConfiguration

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Card
import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions for Parallel Reconfiguration of Planar Triangulations

This module formalizes the foundational geometric and combinatorial definitions from Section 1
(`main.tex:116-127`), Section 2.1 (`main.tex:164,187`), and Section 3.1 (`main.tex:250-252`,
Conjecture `\label{c:happy}`) of Guilherme D. da Fonseca, Fabien Feschet, and Yan Gerard,
*Shadoks Approach to Parallel Reconfiguration of Triangulations* (`arXiv:2603.21293`).

## Main definitions

* `Papers.arxiv_2603_21293.orient`: signed double area of a planar triple in
  `EuclideanSpace ℝ (Fin 2)` via `EuclideanGeometry.planarCross`.
* `Papers.arxiv_2603_21293.SegmentsCross`, `Papers.arxiv_2603_21293.EdgeCrosses`:
  strict crossing of distinct planar segments (`openSegment` intersection).
* `Papers.arxiv_2603_21293.PlanarTriangulation`: genuine geometric simplicial triangulation
  of a finite planar point set `S : Finset (EuclideanSpace ℝ (Fin 2))` into empty
  non-degenerate triangles tiling `convexHull ℝ (S : Set _)`.

## Main results

* `Papers.arxiv_2603_21293.segmentsCross_iff_orient`: under general position, distinct edges
  cross iff their endpoints strictly separate across both supporting lines.
* `Papers.arxiv_2603_21293.PlanarTriangulation.exists_tri_eventually_on_ray`: ray-entry
  lemma into triangles of a geometric triangulation.
-/

public section

namespace Papers.arxiv_2603_21293

open EuclideanGeometry Set

/-! ### Planar Orientation and Segment Crossing -/

/-- Twice the signed area of the planar triangle `(a, b, c)`, computed via
`EuclideanGeometry.planarCross`. -/
noncomputable def orient (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planarCross (b - a) (c - a)

/-- Explicit coordinate determinant formula for `orient`. -/
theorem orient_eq (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
  simp only [orient, planarCross_def, PiLp.sub_apply]

/-- Cyclic invariance of `orient`: `orient a b c = orient b c a`. -/
theorem orient_cyclic (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient a b c = orient b c a := by
  simp only [orient_eq]; ring

/-- Swapping the last two arguments negates `orient`. -/
theorem orient_swap_23 (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient a c b = -orient a b c := by
  simp only [orient_eq]; ring

/-- Swapping the first two arguments negates `orient`. -/
theorem orient_swap_12 (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient b a c = -orient a b c := by
  simp only [orient_eq]; ring

@[simp]
theorem orient_self_12 (a c : EuclideanSpace ℝ (Fin 2)) : orient a a c = 0 := by
  simp only [orient_eq]; ring

@[simp]
theorem orient_self_13 (a b : EuclideanSpace ℝ (Fin 2)) : orient a b a = 0 := by
  simp only [orient_eq]; ring

@[simp]
theorem orient_self_23 (a b : EuclideanSpace ℝ (Fin 2)) : orient a b b = 0 := by
  simp only [orient_eq]; ring

/-- Affine linearity of `orient` in the third argument on a convex combination. -/
theorem orient_affine_comb (a b p q : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) (hst : s + t = 1) :
    orient a b (s • p + t • q) = s * orient a b p + t * orient a b q := by
  have hs : s = 1 - t := by linarith
  subst hs
  simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Affine linearity of `orient` in the third argument on a triple barycentric combination. -/
theorem orient_bary3 (a b p q r : EuclideanSpace ℝ (Fin 2)) {w₀ w₁ w₂ : ℝ}
    (hsum : w₀ + w₁ + w₂ = 1) :
    orient a b (w₀ • p + w₁ • q + w₂ • r) =
      w₀ * orient a b p + w₁ * orient a b q + w₂ * orient a b r := by
  have hw0 : w₀ = 1 - w₁ - w₂ := by linarith
  subst hw0
  simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Barycentric sum identity for `orient`: the three sub-triangle orientations sum to
`orient a b c`. -/
theorem orient_bary_sum (a b c x : EuclideanSpace ℝ (Fin 2)) :
    orient b c x + orient c a x + orient a b x = orient a b c := by
  simp only [orient_eq]; ring

/-- Barycentric vector reconstruction identity for `orient`. -/
theorem orient_bary_smul (a b c x : EuclideanSpace ℝ (Fin 2)) :
    orient b c x • a + orient c a x • b + orient a b x • c = orient a b c • x := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, orient_eq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] <;> ring

private lemma exists_smul_sub_of_orient_zero {a b p : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (h0 : orient a b p = 0) : ∃ r : ℝ, p = r • (b - a) +ᵥ a := by
  rw [orient_eq] at h0
  have hba : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    ext i
    fin_cases i
    · simp only [Fin.zero_eta]; linarith
    · simp only [Fin.mk_one]; linarith
  rcases hba with h0' | h1'
  · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      field_simp [h0']; ring
    · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      field_simp [h0']; linarith
  · refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      field_simp [h1']; linarith
    · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      field_simp [h1']; ring

/-- Nonvanishing of `orient` characterizes non-collinearity of a planar triple. -/
theorem orient_ne_zero_iff_not_collinear (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient a b c ≠ 0 ↔ ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set _))]
  constructor
  · rintro hne ⟨v, hv⟩
    obtain ⟨tb, htb⟩ := hv b (by simp)
    obtain ⟨tc, htc⟩ := hv c (by simp)
    apply hne
    rw [orient_eq, htb, htc]
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hnc h0
    apply hnc
    by_cases hab : a = b
    · refine ⟨c - a, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp
      · exact ⟨0, by rw [hp]; simp⟩
      · exact ⟨0, by rw [hp, hab]; simp⟩
      · exact ⟨1, by rw [hp]; simp⟩
    · refine ⟨b - a, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp
      · exact ⟨0, by rw [hp]; simp⟩
      · exact ⟨1, by rw [hp]; simp⟩
      · rw [hp]; exact exists_smul_sub_of_orient_zero hab h0

/-- Nonvanishing of `orient` characterizes affine independence of a planar triple. -/
theorem orient_ne_zero_iff_affineIndependent (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient a b c ≠ 0 ↔ AffineIndependent ℝ ![a, b, c] := by
  rw [orient_ne_zero_iff_not_collinear, ← affineIndependent_iff_not_collinear_set]

/-- Affine general position in `ℝ²` is equivalent to `orient p q r ≠ 0` on pairwise distinct
triples. -/
theorem inAffineGeneralPosition_iff_orient_ne_zero (S : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.InAffineGeneralPosition S ↔
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0 := by
  rw [EuclideanSpace.inAffineGeneralPosition_iff_affineIndependent]
  constructor
  · intro h p hp q hq r hr hpq hpr hqr
    classical
    let T : Finset (EuclideanSpace ℝ (Fin 2)) := {p, q, r}
    have hTS : (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, T] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : T.card = 3 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
    have hind := h T hTS hcard
    rw [orient_ne_zero_iff_affineIndependent]
    let e : Fin 3 ↪ T :=
      ⟨![⟨p, by simp [T]⟩, ⟨q, by simp [T]⟩, ⟨r, by simp [T]⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all⟩
    have hcomp : (((↑) : T → EuclideanSpace ℝ (Fin 2)) ∘ e) = ![p, q, r] := by
      funext i; fin_cases i <;> rfl
    rw [← hcomp]
    exact hind.comp_embedding e
  · intro h T hTS hcard
    classical
    rcases Finset.card_eq_three.mp hcard with ⟨p, q, r, hpq, hpr, hqr, rfl⟩
    have hp : p ∈ S := hTS (by simp)
    have hq : q ∈ S := hTS (by simp)
    have hr : r ∈ S := hTS (by simp)
    have hind : AffineIndependent ℝ ![p, q, r] :=
      (orient_ne_zero_iff_affineIndependent p q r).mp (h p hp q hq r hr hpq hpr hqr)
    let f : ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))) → Fin 3 :=
      fun x ↦ if x.1 = p then 0 else if x.1 = q then 1 else 2
    have hf : Function.Injective f := by
      have hqp := hpq.symm; have hrp := hpr.symm; have hrq := hqr.symm
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      apply Subtype.ext
      dsimp only
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> simp_all [f]
    let e : ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))) ↪ Fin 3 := ⟨f, hf⟩
    have hcomp : ((↑) : ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))) →
        EuclideanSpace ℝ (Fin 2)) = (![p, q, r] ∘ e) := by
      funext ⟨x, hx⟩
      simp only [Function.comp_apply, Function.Embedding.coeFn_mk, e, f]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx <;>
        simp [hx, hpq.symm, hpr.symm, hqr.symm]
    rw [hcomp]
    exact hind.comp_embedding e

/-- Membership in the closed triangle `convexHull ℝ {a, b, c}` via barycentric combinations. -/
theorem mem_convexHull_triple_iff_bary {a b c x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        x = w₀ • a + w₁ • b + w₂ • c := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    { y | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      y = w₀ • a + w₁ • b + w₂ • c }
  constructor
  · intro hx
    have hsub : ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ B := by
      rintro y (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hconv : Convex ℝ B := by
      rintro y₁ ⟨u₀, u₁, u₂, hu0, hu1, hu2, husum, rfl⟩
        y₂ ⟨v₀, v₁, v₂, hv0, hv1, hv2, hvsum, rfl⟩ s t hs ht hst
      refine ⟨s * u₀ + t * v₀, s * u₁ + t * v₁, s * u₂ + t * v₂,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    exact convexHull_min hsub hconv hx
  · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    have hconv : Convex ℝ (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :=
      convex_convexHull ℝ _
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (by simp)
    by_cases h12 : w₁ + w₂ = 0
    · have hw1 : w₁ = 0 := by linarith
      have hw2 : w₂ = 0 := by linarith
      have hw0' : w₀ = 1 := by linarith
      simpa [hw1, hw2, hw0'] using ha
    · have hpos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have hy : (w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c ∈
          convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
        hconv hb hc (div_nonneg hw₁ hpos.le) (div_nonneg hw₂ hpos.le)
          (by field_simp [hpos.ne'])
      have hcomb := hconv ha hy hw₀ hpos.le (by linarith)
      convert hcomb using 1
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hpos.ne']
      ring

/-- Orientation-sign characterization of membership in a non-degenerate closed triangle. -/
theorem mem_convexHull_triple_iff_orient {a b c x : EuclideanSpace ℝ (Fin 2)}
    (hne : orient a b c ≠ 0) :
    x ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (0 < orient a b c ∧ 0 ≤ orient b c x ∧ 0 ≤ orient c a x ∧ 0 ≤ orient a b x) ∨
      (orient a b c < 0 ∧ orient b c x ≤ 0 ∧ orient c a x ≤ 0 ∧ orient a b x ≤ 0) := by
  rw [mem_convexHull_triple_iff_bary]
  constructor
  · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    have hbc : orient b c (w₀ • a + w₁ • b + w₂ • c) = w₀ * orient a b c := by
      rw [orient_bary3 b c a b c hsum, orient_self_13, orient_self_23, mul_zero, mul_zero,
        add_zero, add_zero, orient_cyclic, orient_cyclic]
    have hca : orient c a (w₀ • a + w₁ • b + w₂ • c) = w₁ * orient a b c := by
      rw [orient_bary3 c a a b c hsum, orient_self_23, orient_self_13, mul_zero, mul_zero,
        zero_add, add_zero, orient_cyclic, orient_cyclic]
    have hab : orient a b (w₀ • a + w₁ • b + w₂ • c) = w₂ * orient a b c := by
      rw [orient_bary3 a b a b c hsum, orient_self_13, orient_self_23, mul_zero, mul_zero,
        zero_add, zero_add]
    rw [hbc, hca, hab]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · right
      exact ⟨hneg, mul_nonpos_of_nonneg_of_nonpos hw₀ hneg.le,
        mul_nonpos_of_nonneg_of_nonpos hw₁ hneg.le, mul_nonpos_of_nonneg_of_nonpos hw₂ hneg.le⟩
    · left
      exact ⟨hpos, mul_nonneg hw₀ hpos.le, mul_nonneg hw₁ hpos.le, mul_nonneg hw₂ hpos.le⟩
  · intro h
    let Δ := orient a b c
    let w₀ := orient b c x / Δ
    let w₁ := orient c a x / Δ
    let w₂ := orient a b x / Δ
    have hsum : w₀ + w₁ + w₂ = 1 := by
      dsimp only [w₀, w₁, w₂, Δ]
      rw [← add_div, ← add_div, orient_bary_sum, div_self hne]
    have hx : x = w₀ • a + w₁ • b + w₂ • c := by
      have hsmul : Δ • x = Δ • (w₀ • a + w₁ • b + w₂ • c) := by
        dsimp only [w₀, w₁, w₂, Δ]
        rw [← orient_bary_smul a b c x]
        simp only [smul_add, smul_smul, mul_div_cancel₀ _ hne]
      exact (smul_right_injective (EuclideanSpace ℝ (Fin 2)) hne hsmul)
    rcases h with ⟨hΔ, h0, h1, h2⟩ | ⟨hΔ, h0, h1, h2⟩
    · exact ⟨w₀, w₁, w₂, div_nonneg h0 hΔ.le, div_nonneg h1 hΔ.le, div_nonneg h2 hΔ.le, hsum, hx⟩
    · exact ⟨w₀, w₁, w₂, div_nonneg_of_nonpos h0 hΔ.le, div_nonneg_of_nonpos h1 hΔ.le,
        div_nonneg_of_nonpos h2 hΔ.le, hsum, hx⟩

/-- Two distinct planar segments `(a, b)` and `(c, d)` **cross** if their open segments intersect
(matching `main.tex:187`: intersecting at a point that is not an endpoint of either segment, with
identical segments excluded). -/
def SegmentsCross (a b c d : EuclideanSpace ℝ (Fin 2)) : Prop :=
  s(a, b) ≠ s(c, d) ∧ (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty

/-- Crossing segments are distinct unordered pairs. -/
theorem SegmentsCross.ne_pair {a b c d : EuclideanSpace ℝ (Fin 2)} (h : SegmentsCross a b c d) :
    s(a, b) ≠ s(c, d) :=
  h.1

/-- Crossing segments have a common interior intersection point. -/
theorem SegmentsCross.exists_inter {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsCross a b c d) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty :=
  h.2

/-- Constructor for `SegmentsCross`. -/
theorem segmentsCross_intro {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hne : s(a, b) ≠ s(c, d)) (hint : (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty) :
    SegmentsCross a b c d :=
  ⟨hne, hint⟩

/-- Symmetry of `SegmentsCross` in the two segments. -/
theorem SegmentsCross.symm {a b c d : EuclideanSpace ℝ (Fin 2)} (h : SegmentsCross a b c d) :
    SegmentsCross c d a b :=
  ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩

/-- Swapping endpoints of the first segment preserves `SegmentsCross`. -/
theorem SegmentsCross.swap_left {a b c d : EuclideanSpace ℝ (Fin 2)} (h : SegmentsCross a b c d) :
    SegmentsCross b a c d :=
  ⟨by rw [Sym2.eq_swap]; exact h.1, by rw [openSegment_symm]; exact h.2⟩

/-- Swapping endpoints of the second segment preserves `SegmentsCross`. -/
theorem SegmentsCross.swap_right {a b c d : EuclideanSpace ℝ (Fin 2)} (h : SegmentsCross a b c d) :
    SegmentsCross a b d c :=
  h.symm.swap_left.symm

/-- No segment crosses itself. -/
@[simp]
theorem not_segmentsCross_self (a b : EuclideanSpace ℝ (Fin 2)) : ¬ SegmentsCross a b a b :=
  fun h ↦ h.1 rfl

private lemma collinear_quad_of_orient_zero {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hc : orient a b c = 0) (hd : orient a b d = 0) :
    Collinear ℝ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c, d} : Set _))]
  refine ⟨b - a, fun p hp ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp | hp
  · exact ⟨0, by rw [hp]; simp⟩
  · exact ⟨1, by rw [hp]; simp⟩
  · rw [hp]; exact exists_smul_sub_of_orient_zero hab hc
  · rw [hp]; exact exists_smul_sub_of_orient_zero hab hd

private lemma collinear_quad_of_eq_and_comb {a c d : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ha : a = (1 - t) • c + t • d) :
    Collinear ℝ ({a, a, c, d} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_of_mem (by simp : c ∈ ({a, a, c, d} : Set _))]
  refine ⟨d - c, fun p hp ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have hat : a = t • (d - c) +ᵥ c := by
    rw [ha]; ext i
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rcases hp with hp | hp | hp | hp
  · exact ⟨t, by rw [hp]; exact hat⟩
  · exact ⟨t, by rw [hp]; exact hat⟩
  · exact ⟨0, by rw [hp]; simp⟩
  · exact ⟨1, by rw [hp]; simp⟩

/-- Orientation-determinant characterization of `SegmentsCross` for non-collinear four-point
configurations. -/
theorem segmentsCross_iff_orient_of_not_collinear {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2)))) :
    SegmentsCross a b c d ↔
      orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0 := by
  constructor
  · rintro ⟨_, ⟨z, hz₁, hz₂⟩⟩
    rw [openSegment_eq_image] at hz₁ hz₂
    rcases hz₁ with ⟨s, ⟨hs0, hs1⟩, hsz⟩
    rcases hz₂ with ⟨t, ⟨ht0, ht1⟩, htz⟩
    have hst : (1 - s) • a + s • b = (1 - t) • c + t • d := hsz.trans htz.symm
    have ht_eq : (1 - t) * orient a b c + t * orient a b d = 0 := by
      have h0 := congrArg (orient a b) hst
      rw [orient_affine_comb a b a b (1 - s) s (by ring), orient_self_13, orient_self_23,
        mul_zero, mul_zero, add_zero, orient_affine_comb a b c d (1 - t) t (by ring)] at h0
      exact h0.symm
    have hs_eq : (1 - s) * orient c d a + s * orient c d b = 0 := by
      have h0 := congrArg (orient c d) hst.symm
      rw [orient_affine_comb c d c d (1 - t) t (by ring), orient_self_13, orient_self_23,
        mul_zero, mul_zero, add_zero, orient_affine_comb c d a b (1 - s) s (by ring)] at h0
      exact h0.symm
    have hab_ne : orient a b c ≠ 0 ∨ orient a b d ≠ 0 := by
      by_contra h
      push Not at h
      by_cases hab : a = b
      · subst hab
        have ha : a = (1 - t) • c + t • d := by
          have : (1 - s) • a + s • a = a := by rw [← add_smul, sub_add_cancel, one_smul]
          exact this.symm.trans hst
        exact hnc (collinear_quad_of_eq_and_comb ha)
      · exact hnc (collinear_quad_of_orient_zero hab h.1 h.2)
    have hcd_ne : orient c d a ≠ 0 ∨ orient c d b ≠ 0 := by
      by_contra h
      push Not at h
      have hperm : ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) = {c, d, a, b} := by
        ext p; simp [or_comm, or_left_comm]
      rw [hperm] at hnc
      by_cases hcd : c = d
      · subst hcd
        have hc : c = (1 - s) • a + s • b := by
          have : (1 - t) • c + t • c = c := by rw [← add_smul, sub_add_cancel, one_smul]
          exact this.symm.trans hst.symm
        exact hnc (collinear_quad_of_eq_and_comb hc)
      · exact hnc (collinear_quad_of_orient_zero hcd h.1 h.2)
    constructor
    · rcases hab_ne with hc0 | hd0
      · have hd_eq : orient a b d = -((1 - t) / t) * orient a b c := by
          field_simp [ht0.ne']; linarith
        rw [hd_eq]
        have hpos : 0 < (1 - t) / t := div_pos (by linarith) ht0
        nlinarith [sq_pos_of_ne_zero hc0]
      · have hc_eq : orient a b c = -(t / (1 - t)) * orient a b d := by
          field_simp [show 1 - t ≠ 0 by linarith]; linarith
        rw [hc_eq]
        have hpos : 0 < t / (1 - t) := div_pos ht0 (by linarith)
        nlinarith [sq_pos_of_ne_zero hd0]
    · rcases hcd_ne with ha0 | hb0
      · have hb_eq : orient c d b = -((1 - s) / s) * orient c d a := by
          field_simp [hs0.ne']; linarith
        rw [hb_eq]
        have hpos : 0 < (1 - s) / s := div_pos (by linarith) hs0
        nlinarith [sq_pos_of_ne_zero ha0]
      · have ha_eq : orient c d a = -(s / (1 - s)) * orient c d b := by
          field_simp [show 1 - s ≠ 0 by linarith]; linarith
        rw [ha_eq]
        have hpos : 0 < s / (1 - s) := div_pos hs0 (by linarith)
        nlinarith [sq_pos_of_ne_zero hb0]
  · rintro ⟨h1, h2⟩
    have hne_pair : s(a, b) ≠ s(c, d) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h1
    refine ⟨hne_pair, ?_⟩
    have hdenom_cd : orient c d a - orient c d b ≠ 0 := by
      intro h0
      have heq : orient c d a = orient c d b := sub_eq_zero.mp h0
      rw [heq] at h2
      nlinarith [sq_nonneg (orient c d b)]
    let s := orient c d a / (orient c d a - orient c d b)
    let t := orient a b c / (orient a b c - orient a b d)
    have hs0 : 0 < s := by
      dsimp only [s]
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul h2.ne) with ha | ha
      · have hb : 0 < orient c d b := by nlinarith
        exact div_pos_of_neg_of_neg ha (by linarith)
      · have hb : orient c d b < 0 := by nlinarith
        exact div_pos ha (by linarith)
    have hs1 : s < 1 := by
      dsimp only [s]
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul h2.ne) with ha | ha
      · have hb : 0 < orient c d b := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
      · have hb : orient c d b < 0 := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
    have ht0 : 0 < t := by
      dsimp only [t]
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul h1.ne) with hc | hc
      · have hd : 0 < orient a b d := by nlinarith
        exact div_pos_of_neg_of_neg hc (by linarith)
      · have hd : orient a b d < 0 := by nlinarith
        exact div_pos hc (by linarith)
    have ht1 : t < 1 := by
      dsimp only [t]
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul h1.ne) with hc | hc
      · have hd : 0 < orient a b d := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
      · have hd : orient a b d < 0 := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
    have hdet_eq : orient a b c - orient a b d = -(orient c d a - orient c d b) := by
      simp only [orient_eq]; ring
    have heq_pt : (1 - s) • a + s • b = (1 - t) • c + t • d := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s, t]
      rw [hdet_eq]
      field_simp [hdenom_cd]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, orient_eq] <;> ring
    refine ⟨(1 - s) • a + s • b, ?_, ?_⟩
    · rw [openSegment_eq_image]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
    · rw [openSegment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, heq_pt.symm⟩

/-- Under affine general position of `S`, two non-degenerate edges with endpoints in `S` cross
iff their endpoints strictly separate across both supporting lines. -/
theorem segmentsCross_iff_orient {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b c d : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hcd : c ≠ d) :
    SegmentsCross a b c d ↔
      orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0 := by
  by_cases heq : s(a, b) = s(c, d)
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [SegmentsCross]
  · have hnc : ¬ Collinear ℝ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro hcol
      have h3 : ∃ x y z : EuclideanSpace ℝ (Fin 2),
          x ∈ ({a, b, c, d} : Set _) ∧ y ∈ ({a, b, c, d} : Set _) ∧ z ∈ ({a, b, c, d} : Set _) ∧
          x ≠ y ∧ x ≠ z ∧ y ≠ z := by
        by_cases hca : c = a
        · have hdb : d ≠ b := fun h ↦ heq (by rw [hca, h])
          exact ⟨a, b, d, by simp, by simp, by simp, hab, hca ▸ hcd, hdb.symm⟩
        · by_cases hcb : c = b
          · have hda : d ≠ a := fun h ↦ heq (by rw [hcb, h, Sym2.eq_swap])
            exact ⟨a, b, d, by simp, by simp, by simp, hab, hda.symm, hcb ▸ hcd⟩
          · exact ⟨a, b, c, by simp, by simp, by simp, hab, Ne.symm hca, Ne.symm hcb⟩
      rcases h3 with ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩
      have hmem : ∀ p ∈ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2))), p ∈ (S : Set _) := by
        rintro p (rfl | rfl | rfl | rfl) <;> assumption
      have hsub : ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {a, b, c, d} := by
        rintro p (rfl | rfl | rfl) <;> assumption
      have hor := (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp x (hmem x hx) y
        (hmem y hy) z (hmem z hz) hxy hxz hyz
      exact (orient_ne_zero_iff_not_collinear x y z).mp hor (hcol.subset hsub)
    exact segmentsCross_iff_orient_of_not_collinear hnc

/-- Orientation-sign characterization directly implies `SegmentsCross` without a general-position
hypothesis. -/
theorem segmentsCross_of_orient {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h1 : orient a b c * orient a b d < 0) (h2 : orient c d a * orient c d b < 0) :
    SegmentsCross a b c d := by
  have hnc : ¬ Collinear ℝ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol
    have hsub : ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {a, b, c, d} := by
      rintro x (rfl | rfl | rfl) <;> simp
    have h0 : orient a b c = 0 := by
      by_contra hne
      exact (orient_ne_zero_iff_not_collinear a b c).mp hne (hcol.subset hsub)
    simp [h0] at h1
  exact (segmentsCross_iff_orient_of_not_collinear hnc).mpr ⟨h1, h2⟩

/-- Crossing predicate lifted to undirected edges `Sym2 (EuclideanSpace ℝ (Fin 2))`. -/
def EdgeCrosses (e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Sym2.lift ⟨fun a b ↦
    Sym2.lift ⟨fun c d ↦ SegmentsCross a b c d,
      fun c d ↦ propext ⟨SegmentsCross.swap_right, SegmentsCross.swap_right⟩⟩ e₂,
    fun a b ↦ by
      rcases e₂ with ⟨c, d⟩
      exact propext ⟨SegmentsCross.swap_left, SegmentsCross.swap_left⟩⟩ e₁

@[simp]
theorem edgeCrosses_mk (a b c d : EuclideanSpace ℝ (Fin 2)) :
    EdgeCrosses s(a, b) s(c, d) ↔ SegmentsCross a b c d := Iff.rfl

/-- Symmetry of `EdgeCrosses`. -/
theorem EdgeCrosses.symm {e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))} (h : EdgeCrosses e₁ e₂) :
    EdgeCrosses e₂ e₁ := by
  rcases e₁ with ⟨a, b⟩
  rcases e₂ with ⟨c, d⟩
  exact SegmentsCross.symm h

/-- No edge crosses itself. -/
@[simp]
theorem not_edgeCrosses_self (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : ¬ EdgeCrosses e e := by
  rcases e with ⟨a, b⟩
  exact not_segmentsCross_self a b

/-- Crossing edges under general position share no endpoints. -/
theorem disjoint_endpoints_of_segmentsCross {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b c d : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hcd : c ≠ d) (hcross : SegmentsCross a b c d) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  obtain ⟨h1, _⟩ := (segmentsCross_iff_orient hgp ha hb hc hd hab hcd).mp hcross
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h1

/-! ### Planar Triangulations -/

/-- The `3`-element set of undirected edges of a triangle finset `t`. -/
noncomputable def triEdges (t : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  Metric.unorderedPairs t

/-- Membership characterization for `triEdges`. -/
theorem mk_mem_triEdges_iff {t : Finset (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} :
    s(u, v) ∈ triEdges t ↔ u ∈ t ∧ v ∈ t ∧ u ≠ v :=
  Metric.mk_mem_unorderedPairs_iff

/-- A **planar triangulation** of a finite point set `S : Finset (EuclideanSpace ℝ (Fin 2))`:
a finite collection `tris` of empty non-degenerate triangles with vertices in `S` whose convex
hulls intersect along common faces and cover `convexHull ℝ (S : Set _)`. -/
@[ext]
structure PlanarTriangulation (S : Finset (EuclideanSpace ℝ (Fin 2))) where
  /-- The finite set of triangles (each represented as a `3`-element subset of `S`). -/
  tris : Finset (Finset (EuclideanSpace ℝ (Fin 2)))
  /-- Every triangle has all its vertices in `S`. -/
  subset_pts : ∀ t ∈ tris, t ⊆ S
  /-- Every triangle has exactly `3` vertices. -/
  card_eq_three : ∀ t ∈ tris, t.card = 3
  /-- Every triangle is non-degenerate (its vertices are not collinear). -/
  not_collinear : ∀ t ∈ tris, ¬ Collinear ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))
  /-- Every triangle is empty: no other point of `S` lies in its convex hull. -/
  empty_tri : ∀ t ∈ tris, ∀ p ∈ S,
    p ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) → p ∈ t
  /-- Simplicial intersection: any two triangles meet along the convex hull of their shared
  vertices. -/
  inter_eq : ∀ t₁ ∈ tris, ∀ t₂ ∈ tris,
    convexHull ℝ (t₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
      convexHull ℝ (t₂ : Set (EuclideanSpace ℝ (Fin 2))) =
    convexHull ℝ ((t₁ ∩ t₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))
  /-- The triangles tile `convexHull ℝ (S : Set _)`. -/
  union_eq : (⋃ t ∈ tris, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))) =
    convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))

namespace PlanarTriangulation

/-- The finite set of undirected edges of a planar triangulation `T`. -/
noncomputable def edges {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  by classical exact T.tris.biUnion triEdges

/-- Membership of `s(u, v)` in `T.edges`. -/
theorem mk_mem_edges_iff {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {u v : EuclideanSpace ℝ (Fin 2)} :
    s(u, v) ∈ T.edges ↔ u ≠ v ∧ ∃ t ∈ T.tris, u ∈ t ∧ v ∈ t := by
  classical
  simp only [edges, Finset.mem_biUnion, mk_mem_triEdges_iff]
  tauto

/-- Every edge of `T` has distinct endpoints belonging to `S`. -/
theorem endpoints_of_mem_edges {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {u v : EuclideanSpace ℝ (Fin 2)} (he : s(u, v) ∈ T.edges) :
    u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  obtain ⟨hne, t, ht, hu, hv⟩ := (T.mk_mem_edges_iff).mp he
  exact ⟨T.subset_pts t ht hu, T.subset_pts t ht hv, hne⟩

/-- Every edge of `T` is non-diagonal. -/
theorem not_isDiag_of_mem_edges {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ T.edges) : ¬ e.IsDiag := by
  rcases e with ⟨u, v⟩
  exact Sym2.mk_isDiag_iff.not.mpr (T.endpoints_of_mem_edges he).2.2

/-- Every triangle `t ∈ T.tris` can be unpacked into three pairwise distinct points `a, b, c`. -/
theorem exists_triple_of_mem_tris {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) {t : Finset (EuclideanSpace ℝ (Fin 2))} (ht : t ∈ T.tris) :
    ∃ a b c : EuclideanSpace ℝ (Fin 2), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t = {a, b, c} := by
  rcases Finset.card_eq_three.mp (T.card_eq_three t ht) with ⟨a, b, c, hab, hac, hbc, rfl⟩
  exact ⟨a, b, c, hab, hac, hbc, rfl⟩

/-- Given two distinct vertices `u, v ∈ t` of a triangle `t ∈ T.tris`, there is a unique third
vertex `w` with `t = {u, v, w}`. -/
theorem exists_third_vertex {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {t : Finset (EuclideanSpace ℝ (Fin 2))} (ht : t ∈ T.tris)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) :
    ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ u ∧ w ≠ v ∧ t = {u, v, w} := by
  classical
  have hsub : ({u, v} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ t := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : (t \ {u, v}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, T.card_eq_three t ht, Finset.card_pair huv]
  rcases Finset.card_eq_one.mp hcard with ⟨w, hw⟩
  have hwm : w ∈ t \ {u, v} := hw ▸ Finset.mem_singleton_self w
  rcases Finset.mem_sdiff.mp hwm with ⟨hwt, hwuv⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwuv
  refine ⟨w, hwuv.1, hwuv.2, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · have hxs : x ∈ t \ {u, v} := Finset.mem_sdiff.mpr ⟨hx, by simp [hxu, hxv]⟩
        rw [hw, Finset.mem_singleton] at hxs
        exact Or.inr (Or.inr hxs)
  · rintro (rfl | rfl | rfl) <;> assumption

/-- Every triangle of `T` has nonvanishing orientation on its three vertices. -/
theorem orient_ne_zero_of_mem_tris {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) {a b c : EuclideanSpace ℝ (Fin 2)}
    (ht : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris) :
    orient a b c ≠ 0 := by
  have hnc := T.not_collinear _ ht
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at hnc
  exact (orient_ne_zero_iff_not_collinear a b c).mpr hnc

/-- The number of edges of `T` crossed by a segment `e` (`χ(e, T)` in `main.tex:190,420`). -/
noncomputable def crossingCount {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  by classical exact (T.edges.filter (fun f ↦ EdgeCrosses e f)).card

/-- The set of edges of `T` crossed by `e`. -/
noncomputable def crossingEdges {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  by classical exact T.edges.filter (fun f ↦ EdgeCrosses e f)

theorem crossingCount_eq_card_crossingEdges {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    T.crossingCount e = (T.crossingEdges e).card := by
  classical
  simp [crossingCount, crossingEdges]

theorem mem_crossingEdges_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) {e f : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    f ∈ T.crossingEdges e ↔ f ∈ T.edges ∧ EdgeCrosses e f := by
  classical
  simp [crossingEdges]

/-- **Ray-entry lemma**: for any `x, y ∈ convexHull ℝ (S : Set _)`, there exists a triangle
`t ∈ T.tris` and `δ ∈ (0, 1]` such that `(1 - ε) • x + ε • y ∈ convexHull ℝ (t : Set _)` for all
`ε ∈ [0, δ]`. -/
theorem exists_tri_eventually_on_ray {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hy : y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ t ∈ T.tris, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
        (1 - ε) • x + ε • y ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (1 - r n) • x + r n • y
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by positivity
  have hr_le : ∀ n : ℕ, r n ≤ 1 := fun n ↦ by
    dsimp only [r]; rw [div_le_one (by positivity)]; linarith
  have hp_mem : ∀ n : ℕ, p n ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := fun n ↦
    convex_convexHull ℝ _ hx hy (by linarith [hr_le n]) (hr_pos n).le (by ring)
  have hex : ∀ n : ℕ, ∃ t : T.tris, p n ∈ convexHull ℝ (t.1 : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro n
    have hm := hp_mem n
    rw [← T.union_eq, Set.mem_iUnion₂] at hm
    rcases hm with ⟨t, ht, hpt⟩
    exact ⟨⟨t, ht⟩, hpt⟩
  choose f hf using hex
  obtain ⟨⟨t, ht⟩, hinf_coe⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {⟨t, ht⟩}).Infinite := Set.infinite_coe_iff.mp hinf_coe
  have hdist_p : ∀ n : ℕ, dist (p n) x = r n * dist y x := by
    intro n
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : p n - x = r n • (y - x) := by
      ext i
      simp only [p, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (hr_pos n).le]
  have hx_t : x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hcl : IsClosed (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    rw [← hcl.closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (dist y x / η)
    have hne : ((f ⁻¹' {⟨t, ht⟩}) \ Set.Iio N).Nonempty :=
      (hinf.sdiff (Set.finite_lt_nat N)).nonempty
    rcases hne with ⟨n, hn1, hn2⟩
    have hfn : f n = ⟨t, ht⟩ := by simpa using hn1
    have hpn : p n ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
      have := hf n; rwa [hfn] at this
    refine ⟨p n, hpn, ?_⟩
    rw [dist_comm, hdist_p n]
    have hn_ge : (N : ℝ) ≤ n := Nat.cast_le.mpr (not_lt.mp hn2)
    have hdenom : 0 < (n : ℝ) + 2 := by positivity
    dsimp only [r]
    rw [one_div_mul_eq_div, div_lt_iff₀ hdenom]
    have hlt : dist y x < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN_gt
    nlinarith
  obtain ⟨N, hN⟩ := hinf.nonempty
  have hfN : f N = ⟨t, ht⟩ := by simpa using hN
  have hpN : p N ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
    have := hf N; rwa [hfN] at this
  refine ⟨t, ht, r N, hr_pos N, hr_le N, fun ε hε0 hεle ↦ ?_⟩
  have hratio0 : 0 ≤ ε / r N := div_nonneg hε0 (hr_pos N).le
  have hratio1 : ε / r N ≤ 1 := (div_le_one (hr_pos N)).mpr hεle
  have hcomb : (1 - ε / r N) • x + (ε / r N) • p N ∈
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) :=
    convex_convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) hx_t hpN
      (by linarith) hratio0 (by ring)
  convert hcomb using 1
  ext i
  simp only [p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [(hr_pos N).ne']
  ring

end PlanarTriangulation

end Papers.arxiv_2603_21293
