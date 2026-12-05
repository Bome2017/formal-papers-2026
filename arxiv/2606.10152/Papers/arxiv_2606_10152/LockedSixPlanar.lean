module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emre, Daniel C. Jerison, Ellen
   Veomett, "Connectivity of Districting Metagraphs", arXiv:2606.10152,
   https://arxiv.org/abs/2606.10152, DOI: https://doi.org/10.1007/s44007-026-00252-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.PathConnected

import PaperLib.Topology.Path.Arc
import TauCeti.Topology.ConnectedComponents

/-!
# Euclidean Triangle Cell Decompositions and Planar Triangulation Certificates in `ℂ`

This module develops the Euclidean straight-line cell-decomposition infrastructure in `ℂ` used to
certify the `12 * k ^ 2`-vertex planar inner-triangulation family `(G_k)_{k ≥ 6}` in Section 3 of
`arXiv:2606.10152`:

* `triOrient`, `openSegSet`, `closedSegSet`, `openTriSet`, `closedTriSet` and their barycentric,
  openness, connectedness, boundedness, closure, and frontier characterizations.
* `ValidCellDecomp`: an inductive straight-line cell complex on a simple graph `G` certifying
  `SimpleGraph.IsPlanarDrawing`, characterizing every bounded face of `planarDrawingSet` as an open
  Euclidean triangle bounded by a `3`-clique of `G`, and exhibiting the unbounded outer face, closed
  under `1 → 3` barycentric vertex insertion (`insertPt`, `insertBary`), `2 → 2` convex quad
  diagonal flips (`flipQuad`), affine shrink-prism insertions (`doPrism`), and triangle-interior
  sub-complex splicing (`spliceSub`).
-/

public section

namespace Papers.arxiv_2606_10152

open Complex Function Set SimpleGraph Topology

/-! ### 1. Euclidean Triangles and Segments in `ℂ` -/

/-- Twice the signed area (`2 × 2` orientation determinant) of `(a, b, c)` in `ℂ`. -/
def triOrient (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

lemma triOrient_apply (a b c : ℂ) :
    triOrient a b c = (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) := by rfl

lemma triOrient_perm (a b c : ℂ) :
    triOrient b c a = triOrient a b c ∧ triOrient c a b = triOrient a b c ∧
      triOrient b a c = -triOrient a b c := by
  refine ⟨?_, ?_, ?_⟩ <;> { simp only [triOrient]; ring }

private lemma triOrient_grassmann (a b c d : ℂ) :
    triOrient b c d • a + triOrient a b d • c =
      triOrient a c d • b + triOrient a b c • d := by
  apply Complex.ext <;> simp [triOrient] <;> ring

private lemma triOrient_bary_sum (a b c z : ℂ) :
    triOrient z b c + triOrient a z c + triOrient a b z = triOrient a b c := by
  simp [triOrient]; ring

private lemma triOrient_bary_comb (a b c z : ℂ) :
    triOrient z b c • a + triOrient a z c • b + triOrient a b z • c =
      triOrient a b c • z := by
  apply Complex.ext <;> simp [triOrient] <;> ring

/-- Open straight-line segment interior `_root_.Path.segment a b '' Ioo 0 1` in `ℂ`. -/
noncomputable def openSegSet (a b : ℂ) : Set ℂ :=
  _root_.Path.segment a b '' Ioo (0 : unitInterval) 1

lemma openSegSet_eq (a b : ℂ) :
    openSegSet a b = _root_.Path.segment a b '' Ioo (0 : unitInterval) 1 := by rfl

/-- Closed straight-line segment `Set.range (_root_.Path.segment a b)` in `ℂ`. -/
noncomputable def closedSegSet (a b : ℂ) : Set ℂ :=
  range (_root_.Path.segment a b)

lemma closedSegSet_eq (a b : ℂ) :
    closedSegSet a b = range (_root_.Path.segment a b) := by rfl

/-- Open Euclidean triangle with vertices `(a, b, c)` in `ℂ`. -/
def openTriSet (a b c : ℂ) : Set ℂ :=
  {z : ℂ | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
    z = α • a + β • b + γ • c}

/-- Closed Euclidean triangle with vertices `(a, b, c)` in `ℂ`. -/
def closedTriSet (a b c : ℂ) : Set ℂ :=
  {z : ℂ | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
    z = α • a + β • b + γ • c}

private lemma mem_openSegSet_iff (a b z : ℂ) :
    z ∈ openSegSet a b ↔ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = (1 - t) • a + t • b := by
  simp only [openSegSet, mem_image, mem_Ioo]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(t : ℝ), ht0, ht1, ?_⟩
    simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨⟨t, ht0.le, ht1.le⟩, ⟨Subtype.mk_lt_mk.mpr ht0, Subtype.mk_lt_mk.mpr ht1⟩, ?_⟩
    simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]

private lemma mem_closedSegSet_iff (a b z : ℂ) :
    z ∈ closedSegSet a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1 - t) • a + t • b := by
  simp only [closedSegSet, mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t : ℝ), t.2.1, t.2.2, ?_⟩
    simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨⟨t, ht0, ht1⟩, ?_⟩
    simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]

lemma openSegSet_comm (a b : ℂ) : openSegSet a b = openSegSet b a := by
  ext z; simp only [mem_openSegSet_iff]
  constructor <;> rintro ⟨t, ht0, ht1, rfl⟩ <;>
    exact ⟨1 - t, by linarith, by linarith, by apply Complex.ext <;> simp <;> ring⟩

lemma closedSegSet_comm (a b : ℂ) : closedSegSet a b = closedSegSet b a := by
  ext z; simp only [mem_closedSegSet_iff]
  constructor <;> rintro ⟨t, ht0, ht1, rfl⟩ <;>
    exact ⟨1 - t, by linarith, by linarith, by apply Complex.ext <;> simp <;> ring⟩

lemma closedSegSet_eq_openSegSet_union (a b : ℂ) :
    closedSegSet a b = {a, b} ∪ openSegSet a b := by
  ext z; simp only [mem_closedSegSet_iff, mem_union, mem_insert_iff, mem_singleton_iff,
    mem_openSegSet_iff]
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · left; left; simp
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · left; right; simp
      · exact Or.inr ⟨t, ht0', ht1', rfl⟩
  · rintro ((rfl | rfl) | ⟨t, ht0, ht1, rfl⟩)
    · exact ⟨0, le_rfl, zero_le_one, by simp⟩
    · exact ⟨1, zero_le_one, le_rfl, by simp⟩
    · exact ⟨t, ht0.le, ht1.le, rfl⟩

lemma openTriSet_perm_left (a b c : ℂ) : openTriSet b c a = openTriSet a b c := by
  ext z; constructor <;> rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
  · exact ⟨γ, α, β, hγ, hα, hβ, by linarith, by apply Complex.ext <;> simp <;> ring⟩
  · exact ⟨β, γ, α, hβ, hγ, hα, by linarith, by apply Complex.ext <;> simp <;> ring⟩

lemma triOrient_bary_eval {a b c : ℂ} {α β γ : ℝ} (hs : α + β + γ = 1) :
    let z := α • a + β • b + γ • c
    triOrient z b c = α * triOrient a b c ∧
      triOrient a z c = β * triOrient a b c ∧
      triOrient a b z = γ * triOrient a b c := by
  have hα : α = 1 - β - γ := by linarith
  subst hα; dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    { simp only [triOrient, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring }

private lemma bary_unique {a b c : ℂ} (hori : triOrient a b c ≠ 0)
    {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ} (hs₁ : α₁ + β₁ + γ₁ = 1) (hs₂ : α₂ + β₂ + γ₂ = 1)
    (heq : α₁ • a + β₁ • b + γ₁ • c = α₂ • a + β₂ • b + γ₂ • c) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
  obtain ⟨h1a, h1b, h1c⟩ := triOrient_bary_eval (a := a) (b := b) (c := c) hs₁
  obtain ⟨h2a, h2b, h2c⟩ := triOrient_bary_eval (a := a) (b := b) (c := c) hs₂
  rw [heq] at h1a h1b h1c
  exact ⟨mul_right_cancel₀ hori (h1a.symm.trans h2a),
    mul_right_cancel₀ hori (h1b.symm.trans h2b),
    mul_right_cancel₀ hori (h1c.symm.trans h2c)⟩

lemma mem_openTriSet_iff_orient {a b c z : ℂ} (h : 0 < triOrient a b c) :
    z ∈ openTriSet a b c ↔
      0 < triOrient z b c ∧ 0 < triOrient a z c ∧ 0 < triOrient a b z := by
  let D := triOrient a b c
  have hd : D ≠ 0 := h.ne'
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    obtain ⟨h1, h2, h3⟩ := triOrient_bary_eval (a := a) (b := b) (c := c) hsum
    exact ⟨h1 ▸ mul_pos hα h, h2 ▸ mul_pos hβ h, h3 ▸ mul_pos hγ h⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨triOrient z b c / D, triOrient a z c / D, triOrient a b z / D,
      div_pos h1 h, div_pos h2 h, div_pos h3 h,
      by rw [← add_div, ← add_div, triOrient_bary_sum, div_self hd], ?_⟩
    rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul,
      ← smul_add, ← smul_add, triOrient_bary_comb, inv_smul_smul₀ hd]

private lemma mem_closedTriSet_iff_orient {a b c z : ℂ} (h : 0 < triOrient a b c) :
    z ∈ closedTriSet a b c ↔
      0 ≤ triOrient z b c ∧ 0 ≤ triOrient a z c ∧ 0 ≤ triOrient a b z := by
  let D := triOrient a b c
  have hd : D ≠ 0 := h.ne'
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    obtain ⟨h1, h2, h3⟩ := triOrient_bary_eval (a := a) (b := b) (c := c) hsum
    exact ⟨h1 ▸ mul_nonneg hα h.le, h2 ▸ mul_nonneg hβ h.le, h3 ▸ mul_nonneg hγ h.le⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨triOrient z b c / D, triOrient a z c / D, triOrient a b z / D,
      div_nonneg h1 h.le, div_nonneg h2 h.le, div_nonneg h3 h.le,
      by rw [← add_div, ← add_div, triOrient_bary_sum, div_self hd], ?_⟩
    rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul,
      ← smul_add, ← smul_add, triOrient_bary_comb, inv_smul_smul₀ hd]

lemma isOpen_openTriSet {a b c : ℂ} (h : 0 < triOrient a b c) :
    IsOpen (openTriSet a b c) := by
  have heq : openTriSet a b c =
      {z | 0 < triOrient z b c} ∩ ({z | 0 < triOrient a z c} ∩ {z | 0 < triOrient a b z}) := by
    ext z; exact mem_openTriSet_iff_orient h
  rw [heq]
  refine (isOpen_lt continuous_const (by unfold triOrient; fun_prop)).inter
    ((isOpen_lt continuous_const (by unfold triOrient; fun_prop)).inter
      (isOpen_lt continuous_const (by unfold triOrient; fun_prop)))

lemma isClosed_closedTriSet {a b c : ℂ} (h : 0 < triOrient a b c) :
    IsClosed (closedTriSet a b c) := by
  have heq : closedTriSet a b c =
      {z | 0 ≤ triOrient z b c} ∩ ({z | 0 ≤ triOrient a z c} ∩ {z | 0 ≤ triOrient a b z}) := by
    ext z; exact mem_closedTriSet_iff_orient h
  rw [heq]
  refine (isClosed_le continuous_const (by unfold triOrient; fun_prop)).inter
    ((isClosed_le continuous_const (by unfold triOrient; fun_prop)).inter
      (isClosed_le continuous_const (by unfold triOrient; fun_prop)))

lemma isConnected_openTriSet {a b c : ℂ} :
    IsConnected (openTriSet a b c) := by
  refine ⟨⟨(1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c,
    1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩, ?_⟩
  refine Convex.isPreconnected ?_
  rintro z₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩ z₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩
    u v hu hv huv
  refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂, ?_, ?_, ?_, by nlinarith,
    by apply Complex.ext <;> simp <;> ring⟩
  · rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      subst hv1; linarith
    · positivity
  · rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      subst hv1; linarith
    · positivity
  · rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      subst hv1; linarith
    · positivity

private lemma closedTriSet_subset_closedBall (a b c : ℂ) :
    closedTriSet a b c ⊆ Metric.closedBall (0 : ℂ) (‖a‖ + ‖b‖ + ‖c‖) := by
  rintro _ ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : α ≤ 1 := by linarith
  have h2 : β ≤ 1 := by linarith
  have h3 : γ ≤ 1 := by linarith
  calc ‖α • a + β • b + γ • c‖
      ≤ ‖α • a + β • b‖ + ‖γ • c‖ := norm_add_le _ _
    _ ≤ ‖α • a‖ + ‖β • b‖ + ‖γ • c‖ := by linarith [norm_add_le (α • a) (β • b)]
    _ = α * ‖a‖ + β * ‖b‖ + γ * ‖c‖ := by
        simp [abs_of_nonneg hα, abs_of_nonneg hβ, abs_of_nonneg hγ]
    _ ≤ 1 * ‖a‖ + 1 * ‖b‖ + 1 * ‖c‖ := by gcongr
    _ = ‖a‖ + ‖b‖ + ‖c‖ := by ring

lemma isBounded_closedTriSet (a b c : ℂ) : Bornology.IsBounded (closedTriSet a b c) :=
  Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mpr
    ⟨‖a‖ + ‖b‖ + ‖c‖, closedTriSet_subset_closedBall a b c⟩

lemma isBounded_openTriSet (a b c : ℂ) : Bornology.IsBounded (openTriSet a b c) :=
  (isBounded_closedTriSet a b c).subset fun _ ⟨α, β, γ, hα, hβ, hγ, hs, hz⟩ ↦
    ⟨α, β, γ, hα.le, hβ.le, hγ.le, hs, hz⟩

private lemma closedTriSet_sdiff_openTriSet {a b c : ℂ} (h : 0 < triOrient a b c) :
    closedTriSet a b c \ openTriSet a b c =
      closedSegSet a b ∪ closedSegSet b c ∪ closedSegSet c a := by
  ext z
  constructor
  · rintro ⟨⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩, hnot⟩
    by_cases hγ0 : γ = 0
    · subst hγ0; left; left; rw [mem_closedSegSet_iff]
      refine ⟨β, hβ, by linarith, ?_⟩; rw [show 1 - β = α by linarith]; simp
    · by_cases hα0 : α = 0
      · subst hα0; left; right; rw [mem_closedSegSet_iff]
        refine ⟨γ, hγ, by linarith, ?_⟩; rw [show 1 - γ = β by linarith]; simp
      · by_cases hβ0 : β = 0
        · subst hβ0; right; rw [mem_closedSegSet_iff]
          refine ⟨α, hα, by linarith, ?_⟩
          rw [show 1 - α = γ by linarith]; simp [add_comm]
        · exact (hnot ⟨α, β, γ, lt_of_le_of_ne hα (Ne.symm hα0),
            lt_of_le_of_ne hβ (Ne.symm hβ0), lt_of_le_of_ne hγ (Ne.symm hγ0), hsum, rfl⟩).elim
  · rintro ((hz | hz) | hz) <;> rw [mem_closedSegSet_iff] at hz <;>
      obtain ⟨t, ht0, ht1, rfl⟩ := hz
    · refine ⟨⟨1 - t, t, 0, by linarith, ht0, le_rfl, by ring, by simp⟩, ?_⟩
      rintro ⟨α, β, γ, _, _, hγ, hs, heq⟩
      have ⟨_, _, e3⟩ := bary_unique h.ne' (by ring : (1 - t) + t + 0 = 1) hs (by simpa using heq)
      linarith
    · refine ⟨⟨0, 1 - t, t, le_rfl, by linarith, ht0, by ring, by simp⟩, ?_⟩
      rintro ⟨α, β, γ, hα, _, _, hs, heq⟩
      have ⟨e1, _, _⟩ := bary_unique h.ne' (by ring : 0 + (1 - t) + t = 1) hs (by simpa using heq)
      linarith
    · refine ⟨⟨t, 0, 1 - t, ht0, le_rfl, by linarith, by ring, by simp [add_comm]⟩, ?_⟩
      rintro ⟨α, β, γ, _, hβ, _, hs, heq⟩
      have ⟨_, e2, _⟩ := bary_unique h.ne' (by ring : t + 0 + (1 - t) = 1) hs
        (by simpa [add_comm] using heq)
      linarith

private lemma closure_openTriSet {a b c : ℂ} (h : 0 < triOrient a b c) :
    closure (openTriSet a b c) = closedTriSet a b c := by
  refine Subset.antisymm ((isClosed_closedTriSet h).closure_subset_iff.mpr ?_) ?_
  · rintro _ ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    exact ⟨α, β, γ, hα.le, hβ.le, hγ.le, hs, rfl⟩
  rintro _ ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let third : ℝ := 1 / 3
  have hthird : 0 < third := by dsimp [third]; norm_num
  have hthird3 : 3 * third = 1 := by dsimp [third]; norm_num
  let z₀ := third • a + third • b + third • c
  let z := α • a + β • b + γ • c
  let δ := min (1 / 2 : ℝ) (ε / (2 * (‖z₀ - z‖ + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨(1 - δ) • z + δ • z₀, ⟨(1 - δ) * α + δ * third, (1 - δ) * β + δ * third,
    (1 - δ) * γ + δ * third, by positivity, by positivity, by positivity, by nlinarith,
    by apply Complex.ext <;> simp [z, z₀] <;> ring⟩, ?_⟩
  change dist z ((1 - δ) • z + δ • z₀) < ε
  rw [dist_eq_norm, show z - ((1 - δ) • z + δ • z₀) = -(δ • (z₀ - z)) by
    apply Complex.ext <;> simp <;> ring,
    norm_neg, norm_smul, Real.norm_of_nonneg hδ0.le]
  have hle : δ ≤ ε / (2 * (‖z₀ - z‖ + 1)) := min_le_right _ _
  have hmul : δ * ‖z₀ - z‖ ≤ (ε / (2 * (‖z₀ - z‖ + 1))) * (‖z₀ - z‖ + 1) :=
    mul_le_mul hle (by linarith) (norm_nonneg _) (by positivity)
  have hpos : (‖z₀ - z‖ + 1) ≠ 0 := by positivity
  have hsimp : (ε / (2 * (‖z₀ - z‖ + 1))) * (‖z₀ - z‖ + 1) = ε / 2 := by field_simp
  linarith

lemma frontier_openTriSet {a b c : ℂ} (h : 0 < triOrient a b c) :
    frontier (openTriSet a b c) =
      closedSegSet a b ∪ closedSegSet b c ∪ closedSegSet c a := by
  rw [frontier, closure_openTriSet h, (isOpen_openTriSet h).interior_eq,
    closedTriSet_sdiff_openTriSet h]

lemma isConnected_compl_closedTriSet {a b c : ℂ} (h : 0 < triOrient a b c) :
    IsConnected (closedTriSet a b c)ᶜ ∧ ¬ Bornology.IsBounded (closedTriSet a b c)ᶜ := by
  let R := ‖a‖ + ‖b‖ + ‖c‖ + 1
  have hR_pos : 0 < R := by positivity
  have hex_compl : ∀ M : ℝ, R ≤ M → (M : ℂ) ∈ (closedTriSet a b c)ᶜ := fun M hM hmem ↦ by
    have hb := closedTriSet_subset_closedBall a b c hmem
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (le_trans hR_pos.le hM)] at hb
    dsimp [R] at hM; linarith
  refine ⟨⟨⟨(R : ℂ), hex_compl R le_rfl⟩, ?_⟩, ?_⟩
  · let U₁ : Set ℂ := {z | R ≤ z.re}
    let U₂ : Set ℂ := {z | R ≤ z.im}
    let U₃ : Set ℂ := {z | z.re ≤ -R}
    let U₄ : Set ℂ := {z | z.im ≤ -R}
    have hsubU : ∀ z, z ∈ U₁ ∪ U₂ ∪ U₃ ∪ U₄ → R ≤ ‖z‖ := by
      rintro z (((hz | hz) | hz) | hz)
      · exact le_trans hz (le_trans (le_abs_self _) (Complex.abs_re_le_norm z))
      · exact le_trans hz (le_trans (le_abs_self _) (Complex.abs_im_le_norm z))
      · have h1 : R ≤ |z.re| := le_trans (by change R ≤ -z.re; dsimp [U₃] at hz; linarith)
          (neg_le_abs z.re)
        exact le_trans h1 (Complex.abs_re_le_norm z)
      · have h1 : R ≤ |z.im| := le_trans (by change R ≤ -z.im; dsimp [U₄] at hz; linarith)
          (neg_le_abs z.im)
        exact le_trans h1 (Complex.abs_im_le_norm z)
    have hconv : ∀ (f : ℂ →ₗ[ℝ] ℝ) (k : ℝ), IsPreconnected {z : ℂ | k ≤ f z} := fun f k ↦
      Convex.isPreconnected fun x hx y hy u v hu hv huv ↦ by
        change k ≤ f (u • x + v • y)
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        change k ≤ f x at hx; change k ≤ f y at hy
        have h1 : u * k ≤ u * f x := mul_le_mul_of_nonneg_left hx hu
        have h2 : v * k ≤ v * f y := mul_le_mul_of_nonneg_left hy hv
        calc k = (u + v) * k := by rw [huv, one_mul]
          _ = u * k + v * k := add_mul u v k
          _ ≤ u * f x + v * f y := add_le_add h1 h2
    have hc1 : IsPreconnected U₁ := hconv Complex.reLm R
    have hc2 : IsPreconnected U₂ := hconv Complex.imLm R
    have hc3 : IsPreconnected U₃ := by
      have hc := hconv (-Complex.reLm) R
      convert hc using 1; ext z
      simp only [U₃, LinearMap.neg_apply, reLm_coe, mem_ofPred_eq]
      constructor <;> intro hz <;> linarith
    have hc4 : IsPreconnected U₄ := by
      have hc := hconv (-Complex.imLm) R
      convert hc using 1; ext z
      simp only [U₄, LinearMap.neg_apply, imLm_coe, mem_ofPred_eq]
      constructor <;> intro hz <;> linarith
    have hc12 : IsPreconnected (U₁ ∪ U₂) :=
      hc1.union' ⟨⟨R, R⟩, show R ≤ R from le_rfl, show R ≤ R from le_rfl⟩ hc2
    have hc123 : IsPreconnected (U₁ ∪ U₂ ∪ U₃) :=
      hc12.union' ⟨⟨-R, R⟩, Or.inr (show R ≤ R from le_rfl), show -R ≤ -R from le_rfl⟩ hc3
    have hc_box : IsPreconnected (U₁ ∪ U₂ ∪ U₃ ∪ U₄) :=
      hc123.union' ⟨⟨-R, -R⟩, Or.inr (show -R ≤ -R from le_rfl), show -R ≤ -R from le_rfl⟩ hc4
    have hex_norm : ∀ z : ℂ, R ≤ ‖z‖ → z ∈ (closedTriSet a b c)ᶜ := fun z hz hmem ↦ by
      have hb := closedTriSet_subset_closedBall a b c hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hb; dsimp [R] at hz; linarith
    have hconn_ext : IsPreconnected {z : ℂ | R ≤ ‖z‖} := by
      intro G₁ G₂ hG₁ hG₂ hcov ⟨z₁, hz₁, hz₁G₁⟩ ⟨z₂, hz₂, hz₂G₂⟩
      have hray : ∀ z : ℂ, R ≤ ‖z‖ →
          ∃ w ∈ U₁ ∪ U₂ ∪ U₃ ∪ U₄, IsPreconnected ((fun t : ℝ ↦ t • z) '' Ici (1 : ℝ)) ∧
            z ∈ (fun t : ℝ ↦ t • z) '' Ici (1 : ℝ) ∧ w ∈ (fun t : ℝ ↦ t • z) '' Ici (1 : ℝ) ∧
            (fun t : ℝ ↦ t • z) '' Ici (1 : ℝ) ⊆ {u : ℂ | R ≤ ‖u‖} := by
        intro z hz
        have hz0 : z ≠ 0 := fun e ↦ by subst e; simp at hz; linarith
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        let t₀ : ℝ := 2 * R / ‖z‖ + 1
        have ht₀ : 1 ≤ t₀ := by
          have hd : 0 ≤ 2 * R / ‖z‖ := div_nonneg (by positivity) hnz.le
          dsimp [t₀]; linarith
        have hw_norm : 2 * R ≤ ‖t₀ • z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]
          dsimp [t₀]; rw [add_mul, div_mul_cancel₀ _ hnz.ne']; linarith
        have hw_box : t₀ • z ∈ U₁ ∪ U₂ ∪ U₃ ∪ U₄ := by
          have hsum := Complex.norm_le_abs_re_add_abs_im (t₀ • z)
          have hmax : R ≤ |(t₀ • z).re| ∨ R ≤ |(t₀ • z).im| := by
            by_contra hno; push Not at hno; linarith
          rcases hmax with hre | him
          · rcases le_abs.mp hre with h1 | h1
            · exact .inl (.inl (.inl h1))
            · exact .inl (.inr (show (t₀ • z).re ≤ -R by linarith))
          · rcases le_abs.mp him with h1 | h1
            · exact .inl (.inl (.inr h1))
            · exact .inr (show (t₀ • z).im ≤ -R by linarith)
        refine ⟨t₀ • z, hw_box, (convex_Ici 1).isPreconnected.image _
          ((continuous_id.smul continuous_const).continuousOn),
          ⟨1, le_rfl, one_smul ℝ z⟩, ⟨t₀, ht₀, rfl⟩, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        have ht1 : 1 ≤ t := ht
        change R ≤ ‖t • z‖
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith
      obtain ⟨w₁, hw₁B, hrc₁, hz₁R, hw₁R, hsub₁⟩ := hray z₁ hz₁
      obtain ⟨w₂, hw₂B, hrc₂, hz₂R, hw₂R, hsub₂⟩ := hray z₂ hz₂
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hsplit : ∀ {S : Set ℂ}, IsPreconnected S → S ⊆ {z | R ≤ ‖z‖} →
          ∀ {x y : ℂ}, x ∈ S → y ∈ S → x ∈ G₁ → y ∈ G₂ → False :=
        fun {S} hS hSS {x y} hx hy hx1 hy2 ↦ by
          obtain ⟨u, huS, hu1, hu2⟩ := hS G₁ G₂ hG₁ hG₂ (hSS.trans hcov) ⟨x, hx, hx1⟩ ⟨y, hy, hy2⟩
          exact Set.eq_empty_iff_forall_notMem.mp hdisj u ⟨hSS huS, hu1, hu2⟩
      have hw₁G₁ : w₁ ∈ G₁ := (hcov (hsubU w₁ hw₁B)).resolve_right fun hw₁G₂ ↦
        hsplit hrc₁ hsub₁ hz₁R hw₁R hz₁G₁ hw₁G₂
      have hw₂G₂ : w₂ ∈ G₂ := (hcov (hsubU w₂ hw₂B)).resolve_left fun hw₂G₁ ↦
        hsplit hrc₂ hsub₂ hw₂R hz₂R hw₂G₁ hz₂G₂
      exact hsplit hc_box hsubU hw₁B hw₂B hw₁G₁ hw₂G₂
    intro G₁ G₂ hG₁ hG₂ hcov ⟨z₁, hz₁, hz₁G₁⟩ ⟨z₂, hz₂, hz₂G₂⟩
    have hescape : ∀ z ∈ (closedTriSet a b c)ᶜ,
        ∃ (v : ℂ), v ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → z + t • v ∈ (closedTriSet a b c)ᶜ := by
      intro z hz
      rw [mem_compl_iff, mem_closedTriSet_iff_orient h, not_and_or, not_and_or] at hz
      push Not at hz
      have hedge : ∀ p q : ℂ, p ≠ q → triOrient p q z < 0 →
          ∃ v : ℂ, v ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → triOrient p q (z + t • v) < 0 := by
        intro p q hpq hneg
        let v : ℂ := ⟨q.im - p.im, -(q.re - p.re)⟩
        have hv0 : v ≠ 0 := fun hv ↦ hpq (Complex.ext
          (by have := congrArg Complex.im hv; simp [v] at this; linarith)
          (by have := congrArg Complex.re hv; simp [v] at this; linarith))
        refine ⟨v, hv0, fun t ht ↦ ?_⟩
        have hid : triOrient p q (z + t • v) =
            triOrient p q z - t * ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) := by
          simp only [triOrient, v, Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        have hsq : 0 ≤ t * ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) := by positivity
        linarith
      have hab : a ≠ b := fun e ↦ by subst e; simp [triOrient] at h
      have hbc : b ≠ c := fun e ↦ by subst e; simp [triOrient] at h; linarith
      have hca : c ≠ a := fun e ↦ by subst e; simp [triOrient] at h
      rcases hz with h1 | h2 | h3
      · obtain ⟨v, hv0, hv⟩ := hedge b c hbc ((triOrient_perm z b c).1 ▸ h1)
        exact ⟨v, hv0, fun t ht hm ↦ not_le_of_gt
          ((triOrient_perm (z + t • v) b c).1.symm ▸ hv t ht)
          (((mem_closedTriSet_iff_orient h).mp hm).1)⟩
      · obtain ⟨v, hv0, hv⟩ := hedge c a hca ((triOrient_perm a z c).2.1 ▸ h2)
        exact ⟨v, hv0, fun t ht hm ↦ not_le_of_gt
          ((triOrient_perm a (z + t • v) c).2.1.symm ▸ hv t ht)
          (((mem_closedTriSet_iff_orient h).mp hm).2.1)⟩
      · obtain ⟨v, hv0, hv⟩ := hedge a b hab h3
        exact ⟨v, hv0, fun t ht hm ↦ not_le_of_gt (hv t ht)
          (((mem_closedTriSet_iff_orient h).mp hm).2.2)⟩
    have hjoin_ext : ∀ z ∈ (closedTriSet a b c)ᶜ,
        ∃ w : ℂ, R ≤ ‖w‖ ∧ ∃ S : Set ℂ, IsPreconnected S ∧
          z ∈ S ∧ w ∈ S ∧ S ⊆ (closedTriSet a b c)ᶜ := by
      intro z hz
      obtain ⟨v, hv0, hv⟩ := hescape z hz
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let t₁ : ℝ := (R + ‖z‖) / ‖v‖
      have ht₁ : 0 ≤ t₁ := by positivity
      have hw : R ≤ ‖z + t₁ • v‖ := by
        have htri := norm_sub_norm_le (t₁ • v) (-z)
        rw [sub_neg_eq_add, add_comm _ z, norm_neg, norm_smul,
          Real.norm_of_nonneg ht₁, div_mul_cancel₀ _ hnv.ne'] at htri
        linarith
      refine ⟨z + t₁ • v, hw, (fun t : ℝ ↦ z + t • v) '' Ici 0,
        (convex_Ici 0).isPreconnected.image _
          ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn),
        ⟨0, le_rfl, by simp⟩, ⟨t₁, ht₁, rfl⟩, ?_⟩
      rintro _ ⟨t, ht, rfl⟩; exact hv t ht
    obtain ⟨w₁, hw₁R, S₁, hS₁, hz₁S, hw₁S, hS₁sub⟩ := hjoin_ext z₁ hz₁
    obtain ⟨w₂, hw₂R, S₂, hS₂, hz₂S, hw₂S, hS₂sub⟩ := hjoin_ext z₂ hz₂
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsplit : ∀ {S : Set ℂ}, IsPreconnected S → S ⊆ (closedTriSet a b c)ᶜ →
        ∀ {x y : ℂ}, x ∈ S → y ∈ S → x ∈ G₁ → y ∈ G₂ → False :=
      fun {S} hS hSS {x y} hx hy hx1 hy2 ↦ by
        obtain ⟨u, huS, hu1, hu2⟩ := hS G₁ G₂ hG₁ hG₂ (hSS.trans hcov) ⟨x, hx, hx1⟩ ⟨y, hy, hy2⟩
        exact Set.eq_empty_iff_forall_notMem.mp hdisj u ⟨hSS huS, hu1, hu2⟩
    have hw₁G₁ : w₁ ∈ G₁ := (hcov (hex_norm w₁ hw₁R)).resolve_right fun hw₁G₂ ↦
      hsplit hS₁ hS₁sub hz₁S hw₁S hz₁G₁ hw₁G₂
    have hw₂G₂ : w₂ ∈ G₂ := (hcov (hex_norm w₂ hw₂R)).resolve_left fun hw₂G₁ ↦
      hsplit hS₂ hS₂sub hw₂S hz₂S hw₂G₁ hz₂G₂
    exact hsplit hconn_ext hex_norm hw₁R hw₂R hw₁G₁ hw₂G₂
  · intro hbdd
    obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hbdd
    let M' := max R (max M 0 + 1)
    have hM'R : R ≤ M' := le_max_left _ _
    have hM'pos : 0 < M' := lt_of_lt_of_le hR_pos hM'R
    have hmem : (M' : ℂ) ∈ Metric.closedBall (0 : ℂ) M := hM (hex_compl M' hM'R)
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hM'pos.le] at hmem
    have hgt : M < M' := lt_of_lt_of_le (by linarith [le_max_left M 0]) (le_max_right _ _)
    linarith

/-! ### 2. `1 → 3` Barycentric Subdivision and `2 → 2` Convex Quad Flip -/

/-- An elementary open Euclidean cell (`0`-, `1`-, or `2`-simplex interior) in `ℂ`. -/
inductive CellPiece : Type
  | pt (p : ℂ)
  | seg (a b : ℂ)
  | tri (a b c : ℂ)

/-- Underlying subset of `ℂ` of a `CellPiece`. -/
noncomputable def CellPiece.toSet : CellPiece → Set ℂ
  | .pt p => {p}
  | .seg a b => openSegSet a b
  | .tri a b c => openTriSet a b c

@[simp] lemma CellPiece.toSet_pt (p : ℂ) : (CellPiece.pt p).toSet = {p} := by rfl
@[simp] lemma CellPiece.toSet_seg (a b : ℂ) : (CellPiece.seg a b).toSet = openSegSet a b := by rfl
@[simp] lemma CellPiece.toSet_tri (a b c : ℂ) :
    (CellPiece.tri a b c).toSet = openTriSet a b c := by rfl

/-- Assertion that `S ⊆ ℂ` is the pairwise disjoint union of the cells in `L`. -/
def IsDisjointUnion (S : Set ℂ) (L : List CellPiece) : Prop :=
  (⋃ x ∈ L, x.toSet) = S ∧ L.Pairwise (fun x y ↦ Disjoint x.toSet y.toSet)

@[simp]
lemma isDisjointUnion_iff {S : Set ℂ} {L : List CellPiece} :
    IsDisjointUnion S L ↔
      (⋃ x ∈ L, x.toSet) = S ∧ L.Pairwise (fun x y ↦ Disjoint x.toSet y.toSet) := by rfl

lemma isDisjointUnion_perm {S : Set ℂ} {L₁ L₂ : List CellPiece} (hp : L₁.Perm L₂) :
    IsDisjointUnion S L₁ ↔ IsDisjointUnion S L₂ := by
  refine ⟨fun ⟨hu, hd⟩ ↦ ⟨?_, hd.perm hp (@fun _ _ h ↦ Disjoint.symm h)⟩,
    fun ⟨hu, hd⟩ ↦ ⟨?_, hd.perm hp.symm (@fun _ _ h ↦ Disjoint.symm h)⟩⟩
  · rw [← hu]; ext z; simp [hp.mem_iff]
  · rw [← hu]; ext z; simp [hp.mem_iff]

lemma isDisjointUnion_replace {S : Set ℂ} {A B L : List CellPiece}
    (hAB : IsDisjointUnion (⋃ x ∈ A, x.toSet) B)
    (hAL : IsDisjointUnion S (A ++ L)) :
    IsDisjointUnion S (B ++ L) := by
  rcases hAB with ⟨huB, hdB⟩
  rcases hAL with ⟨huAL, hdAL⟩
  rw [List.pairwise_append] at hdAL
  rcases hdAL with ⟨_, hdL, hcross⟩
  refine ⟨?_, List.pairwise_append.mpr ⟨hdB, hdL, fun b hb l hl ↦ ?_⟩⟩
  · rw [← huAL]; ext z; simp only [List.mem_append, iUnion_or, iUnion_union_distrib]
    change z ∈ (⋃ x ∈ B, x.toSet) ∪ (⋃ x ∈ L, x.toSet) ↔
      z ∈ (⋃ x ∈ A, x.toSet) ∪ (⋃ x ∈ L, x.toSet)
    rw [huB]
  · refine Set.disjoint_left.mpr fun z hzb hzl ↦ ?_
    have hzB : z ∈ ⋃ x ∈ B, x.toSet := mem_iUnion₂.mpr ⟨b, hb, hzb⟩
    rw [huB] at hzB
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hzB
    exact Set.disjoint_left.mp (hcross a ha l hl) hza hzl

lemma closedTriSet_init_decomp {a b c : ℂ} (h : 0 < triOrient a b c) :
    IsDisjointUnion (closedTriSet a b c)
      [.pt a, .pt b, .pt c, .seg a b, .seg b c, .seg c a, .tri a b c] := by
  have hsdiff := closedTriSet_sdiff_openTriSet h
  have hsub : openTriSet a b c ⊆ closedTriSet a b c :=
    fun _ ⟨α, β, γ, hα, hβ, hγ, hs, hz⟩ ↦ ⟨α, β, γ, hα.le, hβ.le, hγ.le, hs, hz⟩
  refine ⟨?_, ?_⟩
  · rw [← sdiff_union_of_subset hsub, hsdiff, closedSegSet_eq_openSegSet_union,
      closedSegSet_eq_openSegSet_union, closedSegSet_eq_openSegSet_union]
    ext z
    simp only [mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false,
      mem_union, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl | rfl | rfl | rfl | rfl | rfl, hzx⟩ <;>
        simp only [CellPiece.toSet, mem_singleton_iff] at hzx <;> tauto
    · rintro (((((hz | hz) | hz) | ((hz | hz) | hz)) | ((hz | hz) | hz)) | hz)
      · exact ⟨.pt a, by simp, hz⟩
      · exact ⟨.pt b, by simp, hz⟩
      · exact ⟨.seg a b, by simp, hz⟩
      · exact ⟨.pt b, by simp, hz⟩
      · exact ⟨.pt c, by simp, hz⟩
      · exact ⟨.seg b c, by simp, hz⟩
      · exact ⟨.pt c, by simp, hz⟩
      · exact ⟨.pt a, by simp, hz⟩
      · exact ⟨.seg c a, by simp, hz⟩
      · exact ⟨.tri a b c, by simp, hz⟩
  · let f : Fin 7 → CellPiece
      | 0 => .pt a | 1 => .pt b | 2 => .pt c
      | 3 => .seg a b | 4 => .seg b c | 5 => .seg c a | 6 => .tri a b c
    let P : Fin 7 → ℝ × ℝ × ℝ → Prop
      | 0, x => x = (1, 0, 0) | 1, x => x = (0, 1, 0) | 2, x => x = (0, 0, 1)
      | 3, x => 0 < x.1 ∧ 0 < x.2.1 ∧ x.2.2 = 0
      | 4, x => x.1 = 0 ∧ 0 < x.2.1 ∧ 0 < x.2.2
      | 5, x => 0 < x.1 ∧ x.2.1 = 0 ∧ 0 < x.2.2
      | 6, x => 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2
    have hmem : ∀ (i : Fin 7) (z : ℂ), z ∈ (f i).toSet →
        ∃ α β γ : ℝ, α + β + γ = 1 ∧ z = α • a + β • b + γ • c ∧ P i (α, β, γ) := by
      intro i z hz
      fin_cases i
      · simp only [f, CellPiece.toSet, mem_singleton_iff] at hz; subst hz
        exact ⟨1, 0, 0, by ring, by simp, rfl⟩
      · simp only [f, CellPiece.toSet, mem_singleton_iff] at hz; subst hz
        exact ⟨0, 1, 0, by ring, by simp, rfl⟩
      · simp only [f, CellPiece.toSet, mem_singleton_iff] at hz; subst hz
        exact ⟨0, 0, 1, by ring, by simp, rfl⟩
      · obtain ⟨t, ht0, ht1, rfl⟩ := (mem_openSegSet_iff a b z).mp hz
        exact ⟨1 - t, t, 0, by ring, by simp, sub_pos.mpr ht1, ht0, rfl⟩
      · obtain ⟨t, ht0, ht1, rfl⟩ := (mem_openSegSet_iff b c z).mp hz
        exact ⟨0, 1 - t, t, by ring, by simp, rfl, sub_pos.mpr ht1, ht0⟩
      · obtain ⟨t, ht0, ht1, rfl⟩ := (mem_openSegSet_iff c a z).mp hz
        exact ⟨t, 0, 1 - t, by ring, by simp [add_comm], ht0, rfl, sub_pos.mpr ht1⟩
      · obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := hz
        exact ⟨α, β, γ, hs, rfl, hα, hβ, hγ⟩
    change (List.map f [0, 1, 2, 3, 4, 5, 6]).Pairwise (fun x y ↦ Disjoint x.toSet y.toSet)
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_
      (by decide : ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).Pairwise (· ≠ ·))
    intro i j _ _ hij
    refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
    obtain ⟨α₁, β₁, γ₁, hs₁, he₁, hp₁⟩ := hmem i z hzi
    obtain ⟨α₂, β₂, γ₂, hs₂, he₂, hp₂⟩ := hmem j z hzj
    obtain ⟨rfl, rfl, rfl⟩ := bary_unique h.ne' hs₁ hs₂ (he₁.symm.trans he₂)
    fin_cases i <;> fin_cases j <;> try { exact hij rfl } <;>
      simp only [P, Prod.mk.injEq] at hp₁ hp₂ <;> linarith

lemma openTriSet_bary_decomp {a b c v : ℂ} (h : 0 < triOrient a b c)
    (hv : v ∈ openTriSet a b c) :
    IsDisjointUnion (openTriSet a b c)
      [.pt v, .seg a v, .seg b v, .seg c v, .tri a b v, .tri b c v, .tri c a v] := by
  obtain ⟨α₀, β₀, γ₀, hα₀, hβ₀, hγ₀, hs₀, hv_eq⟩ := hv
  let tag (α β γ : ℝ) : Fin 7 :=
    if α / α₀ < β / β₀ then
      if α / α₀ < γ / γ₀ then 5 else if α / α₀ = γ / γ₀ then 2 else 4
    else if α / α₀ = β / β₀ then
      if α / α₀ < γ / γ₀ then 3 else if α / α₀ = γ / γ₀ then 0 else 4
    else
      if β / β₀ < γ / γ₀ then 6 else if β / β₀ = γ / γ₀ then 1 else 4
  let f : Fin 7 → CellPiece
    | 0 => .pt v | 1 => .seg a v | 2 => .seg b v | 3 => .seg c v
    | 4 => .tri a b v | 5 => .tri b c v | 6 => .tri c a v
  have hexpand : ∀ x y z t : ℝ,
      x • a + y • b + z • c + t • v =
        (x + t * α₀) • a + (y + t * β₀) • b + (z + t * γ₀) • c := fun x y z t ↦ by
    rw [hv_eq]; apply Complex.ext <;> simp <;> ring
  have hmem : ∀ (i : Fin 7) {z : ℂ}, z ∈ (f i).toSet →
      ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
        z = α • a + β • b + γ • c ∧ tag α β γ = i := by
    intro i z hz
    fin_cases i
    · simp only [f, CellPiece.toSet, mem_singleton_iff] at hz; subst hz
      refine ⟨α₀, β₀, γ₀, hα₀, hβ₀, hγ₀, hs₀, hv_eq, ?_⟩
      simp [tag, div_self hα₀.ne', div_self hβ₀.ne', div_self hγ₀.ne']
    · obtain ⟨t, ht0, ht1, rfl⟩ := (mem_openSegSet_iff a v z).mp hz
      refine ⟨(1 - t) + t * α₀, t * β₀, t * γ₀, by positivity, by positivity, by positivity,
        by nlinarith, by simpa using hexpand (1 - t) 0 0 t, ?_⟩
      have h1 : t * β₀ / β₀ = t := mul_div_cancel_right₀ t hβ₀.ne'
      have h2 : t * γ₀ / γ₀ = t := mul_div_cancel_right₀ t hγ₀.ne'
      have h3 : t < ((1 - t) + t * α₀) / α₀ := (lt_div_iff₀ hα₀).mpr (by linarith)
      simp [tag, h1, h2, not_lt_of_gt h3, h3.ne']
    · obtain ⟨t, ht0, ht1, rfl⟩ := (mem_openSegSet_iff b v z).mp hz
      refine ⟨t * α₀, (1 - t) + t * β₀, t * γ₀, by positivity, by positivity, by positivity,
        by nlinarith, by simpa using hexpand 0 (1 - t) 0 t, ?_⟩
      have h1 : t * α₀ / α₀ = t := mul_div_cancel_right₀ t hα₀.ne'
      have h2 : t * γ₀ / γ₀ = t := mul_div_cancel_right₀ t hγ₀.ne'
      have h3 : t < ((1 - t) + t * β₀) / β₀ := (lt_div_iff₀ hβ₀).mpr (by linarith)
      simp [tag, h1, h2, h3]
    · obtain ⟨t, ht0, ht1, rfl⟩ := (mem_openSegSet_iff c v z).mp hz
      refine ⟨t * α₀, t * β₀, (1 - t) + t * γ₀, by positivity, by positivity, by positivity,
        by nlinarith, by simpa using hexpand 0 0 (1 - t) t, ?_⟩
      have h1 : t * α₀ / α₀ = t := mul_div_cancel_right₀ t hα₀.ne'
      have h2 : t * β₀ / β₀ = t := mul_div_cancel_right₀ t hβ₀.ne'
      have h3 : t < ((1 - t) + t * γ₀) / γ₀ := (lt_div_iff₀ hγ₀).mpr (by linarith)
      simp [tag, h1, h2, h3]
    · obtain ⟨u, w, t, hu, hw, ht, hsum, rfl⟩ := hz
      refine ⟨u + t * α₀, w + t * β₀, t * γ₀, by positivity, by positivity, by positivity,
        by nlinarith, by simpa [add_assoc] using hexpand u w 0 t, ?_⟩
      have h1 : t * γ₀ / γ₀ = t := mul_div_cancel_right₀ t hγ₀.ne'
      have h2 : t < (u + t * α₀) / α₀ := (lt_div_iff₀ hα₀).mpr (by linarith)
      have h3 : t < (w + t * β₀) / β₀ := (lt_div_iff₀ hβ₀).mpr (by linarith)
      dsimp only [tag]; split_ifs <;> first | rfl | linarith
    · obtain ⟨u, w, t, hu, hw, ht, hsum, rfl⟩ := hz
      refine ⟨t * α₀, u + t * β₀, w + t * γ₀, by positivity, by positivity, by positivity,
        by nlinarith, ?_, ?_⟩
      · rw [show u • b + w • c + t • v = (0 : ℝ) • a + u • b + w • c + t • v by simp,
          hexpand 0 u w t]; simp
      · have h1 : t * α₀ / α₀ = t := mul_div_cancel_right₀ t hα₀.ne'
        have h2 : t < (u + t * β₀) / β₀ := (lt_div_iff₀ hβ₀).mpr (by linarith)
        have h3 : t < (w + t * γ₀) / γ₀ := (lt_div_iff₀ hγ₀).mpr (by linarith)
        simp [tag, h1, h2, h3]
    · obtain ⟨u, w, t, hu, hw, ht, hsum, rfl⟩ := hz
      refine ⟨w + t * α₀, t * β₀, u + t * γ₀, by positivity, by positivity, by positivity,
        by nlinarith, ?_, ?_⟩
      · rw [show u • c + w • a + t • v = w • a + (0 : ℝ) • b + u • c + t • v by
          apply Complex.ext <;> simp <;> ring, hexpand w 0 u t]; simp
      · have h1 : t * β₀ / β₀ = t := mul_div_cancel_right₀ t hβ₀.ne'
        have h2 : t < (w + t * α₀) / α₀ := (lt_div_iff₀ hα₀).mpr (by linarith)
        have h3 : t < (u + t * γ₀) / γ₀ := (lt_div_iff₀ hγ₀).mpr (by linarith)
        simp [tag, h1, not_lt_of_gt h2, h2.ne', h3]
  change IsDisjointUnion (openTriSet a b c) (List.map f [0, 1, 2, 3, 4, 5, 6])
  refine ⟨Subset.antisymm ?_ ?_, ?_⟩
  · intro z hz
    simp only [List.mem_map, mem_iUnion, exists_prop] at hz
    obtain ⟨_, ⟨i, _, rfl⟩, hzi⟩ := hz
    obtain ⟨α, β, γ, hα, hβ, hγ, hs, he, _⟩ := hmem i hzi
    exact ⟨α, β, γ, hα, hβ, hγ, hs, he⟩
  · rintro _ ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    let qα := α / α₀; let qβ := β / β₀; let qγ := γ / γ₀
    have hqα : qα * α₀ = α := div_mul_cancel₀ α hα₀.ne'
    have hqβ : qβ * β₀ = β := div_mul_cancel₀ β hβ₀.ne'
    have hqγ : qγ * γ₀ = γ := div_mul_cancel₀ γ hγ₀.ne'
    have hqα_pos : 0 < qα := div_pos hα hα₀
    have hqβ_pos : 0 < qβ := div_pos hβ hβ₀
    have hqγ_pos : 0 < qγ := div_pos hγ hγ₀
    have htri4 : qγ < qα → qγ < qβ →
        α • a + β • b + γ • c ∈ (f 4).toSet := fun h1 h2 ↦ by
      refine ⟨α - qγ * α₀, β - qγ * β₀, qγ, by nlinarith, by nlinarith, hqγ_pos, by nlinarith, ?_⟩
      simpa [add_assoc, hqγ] using (hexpand (α - qγ * α₀) (β - qγ * β₀) 0 qγ).symm
    simp only [List.mem_map, mem_iUnion, exists_prop]
    rcases lt_trichotomy qα qβ with hαβ | hαβ | hαβ
    · rcases lt_trichotomy qα qγ with hαγ | hαγ | hαγ
      · refine ⟨f 5, ⟨5, by decide, rfl⟩, β - qα * β₀, γ - qα * γ₀, qα, by nlinarith,
          by nlinarith, hqα_pos, by nlinarith, ?_⟩
        simpa [hqα, add_assoc] using (hexpand 0 (β - qα * β₀) (γ - qα * γ₀) qα).symm
      · refine ⟨f 2, ⟨2, by decide, rfl⟩, (mem_openSegSet_iff b v _).mpr
          ⟨qα, hqα_pos, by nlinarith, ?_⟩⟩
        have hβ_eq : β = (1 - qα) + qα * β₀ := by nlinarith
        have hγ_eq : γ = qα * γ₀ := by nlinarith
        simpa [← hqα, ← hβ_eq, ← hγ_eq] using (hexpand 0 (1 - qα) 0 qα).symm
      · exact ⟨f 4, ⟨4, by decide, rfl⟩, htri4 hαγ (hαγ.trans hαβ)⟩
    · rcases lt_trichotomy qα qγ with hαγ | hαγ | hαγ
      · refine ⟨f 3, ⟨3, by decide, rfl⟩, (mem_openSegSet_iff c v _).mpr
          ⟨qα, hqα_pos, by nlinarith, ?_⟩⟩
        have hβ_eq : β = qα * β₀ := by nlinarith
        have hγ_eq : γ = (1 - qα) + qα * γ₀ := by nlinarith
        simpa [← hqα, ← hβ_eq, ← hγ_eq] using (hexpand 0 0 (1 - qα) qα).symm
      · refine ⟨f 0, ⟨0, by decide, rfl⟩, ?_⟩
        simp only [f, CellPiece.toSet, mem_singleton_iff]
        have hq1 : qα = 1 := by nlinarith
        rw [show α = α₀ by nlinarith, show β = β₀ by nlinarith, show γ = γ₀ by nlinarith, hv_eq]
      · exact ⟨f 4, ⟨4, by decide, rfl⟩, htri4 hαγ (hαβ ▸ hαγ)⟩
    · rcases lt_trichotomy qβ qγ with hβγ | hβγ | hβγ
      · refine ⟨f 6, ⟨6, by decide, rfl⟩, γ - qβ * γ₀, α - qβ * α₀, qβ, by nlinarith,
          by nlinarith, hqβ_pos, by nlinarith, ?_⟩
        have h0 := (hexpand (α - qβ * α₀) 0 (γ - qβ * γ₀) qβ).symm
        rw [show (α - qβ * α₀) • a + (0 : ℝ) • b + (γ - qβ * γ₀) • c + qβ • v =
            (γ - qβ * γ₀) • c + (α - qβ * α₀) • a + qβ • v by
          apply Complex.ext <;> simp <;> ring] at h0
        simpa [hqβ] using h0
      · refine ⟨f 1, ⟨1, by decide, rfl⟩, (mem_openSegSet_iff a v _).mpr
          ⟨qβ, hqβ_pos, by nlinarith, ?_⟩⟩
        have hα_eq : α = (1 - qβ) + qβ * α₀ := by nlinarith
        have hγ_eq : γ = qβ * γ₀ := by nlinarith
        simpa [← hα_eq, ← hqβ, ← hγ_eq] using (hexpand (1 - qβ) 0 0 qβ).symm
      · exact ⟨f 4, ⟨4, by decide, rfl⟩, htri4 (hβγ.trans hαβ) hβγ⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_
      (by decide : ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).Pairwise (· ≠ ·))
    intro i j _ _ hij
    refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
    obtain ⟨α₁, β₁, γ₁, _, _, _, hs₁, he₁, ht₁⟩ := hmem i hzi
    obtain ⟨α₂, β₂, γ₂, _, _, _, hs₂, he₂, ht₂⟩ := hmem j hzj
    obtain ⟨rfl, rfl, rfl⟩ := bary_unique h.ne' hs₁ hs₂ (he₁.symm.trans he₂)
    exact hij (ht₁.symm.trans ht₂)

private lemma quad_seg_subset {a b g d : ℂ}
    (habg : 0 < triOrient a b g) (hagd : 0 < triOrient a g d)
    (habd : 0 < triOrient a b d) (hbgd : 0 < triOrient b g d) :
    openSegSet b d ⊆ openSegSet a g ∪ openTriSet a b g ∪ openTriSet a g d := by
  intro z hz
  obtain ⟨t, ht0, ht1, rfl⟩ := (mem_openSegSet_iff b d z).mp hz
  have hsumD : triOrient b g d + triOrient a b d = triOrient a g d + triOrient a b g := by
    simp [triOrient]; ring
  have hgrass := triOrient_grassmann a b g d
  let S := triOrient a g d + triOrient a b g
  have hS : 0 < S := by positivity
  let t₀ := triOrient a b g / S
  have ht₀_b : (1 - t₀) • b + t₀ • d =
      (triOrient b g d / S) • a + (triOrient a b d / S) • g := by
    have h1 : 1 - t₀ = triOrient a g d / S := by
      dsimp [t₀]; rw [sub_div' hS.ne']; congr 1; ring
    rw [h1]; dsimp only [t₀]
    rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul,
      mul_smul, mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, hgrass]
  have hsum1 : triOrient b g d / S + triOrient a b d / S = 1 := by
    rw [← add_div, hsumD, div_self hS.ne']
  rcases lt_trichotomy t t₀ with htt | rfl | htt
  · left; right
    have ht₀_pos : 0 < t₀ := div_pos habg hS
    let r := t / t₀
    have hr0 : 0 < r := div_pos ht0 ht₀_pos
    have hr1 : r < 1 := (div_lt_one ht₀_pos).mpr htt
    refine ⟨r * (triOrient b g d / S), 1 - r, r * (triOrient a b d / S),
      by positivity, by linarith, by positivity, by nlinarith, ?_⟩
    have hrt : r * t₀ = t := div_mul_cancel₀ t ht₀_pos.ne'
    have hid : (1 - t) • b + t • d = (1 - r) • b + r • ((1 - t₀) • b + t₀ • d) := by
      rw [← hrt]; apply Complex.ext <;> simp <;> ring
    rw [hid, ht₀_b]; apply Complex.ext <;> simp <;> ring
  · left; left
    rw [ht₀_b, mem_openSegSet_iff]
    refine ⟨triOrient a b d / S, div_pos habd hS, (div_lt_one hS).mpr (by linarith), ?_⟩
    congr 2; rw [sub_div' hS.ne']; congr 1; linarith
  · right
    have h1t₀ : 0 < 1 - t₀ := by dsimp [t₀]; rw [sub_pos, div_lt_one hS]; linarith
    let r := (1 - t) / (1 - t₀)
    have hr0 : 0 < r := div_pos (by linarith) h1t₀
    have hr1 : r < 1 := (div_lt_one h1t₀).mpr (by linarith)
    refine ⟨r * (triOrient b g d / S), r * (triOrient a b d / S), 1 - r,
      by positivity, by positivity, by linarith, by nlinarith, ?_⟩
    have hrt : r * (1 - t₀) = 1 - t := div_mul_cancel₀ (1 - t) h1t₀.ne'
    have hid : (1 - t) • b + t • d = r • ((1 - t₀) • b + t₀ • d) + (1 - r) • d := by
      have ht_eq : t = r * t₀ + (1 - r) := by linarith
      rw [← hrt, ht_eq]; apply Complex.ext <;> simp <;> ring
    rw [hid, ht₀_b]; apply Complex.ext <;> simp <;> ring

private lemma quad_tri_subset {p q r s : ℂ}
    (hpqr : 0 < triOrient p q r) (hprs : 0 < triOrient p r s)
    (hpqs : 0 < triOrient p q s) (hqrs : 0 < triOrient q r s) :
    openTriSet p q r ⊆ openSegSet q s ∪ openTriSet p q s ∪ openTriSet q r s := by
  intro z hz
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := hz
  have hg := triOrient_grassmann p q r s
  let D := triOrient p q s; let E := triOrient q r s
  let A := triOrient p r s; let B := triOrient p q r
  have hD : 0 < D := hpqs; have hE : 0 < E := hqrs
  have hA : 0 < A := hprs; have hB : 0 < B := hpqr
  have hsumDE : E + D = A + B := by simp [E, D, A, B, triOrient]; ring
  have hr_eq : r = (A / D) • q + (B / D) • s - (E / D) • p := by
    have h1 : D • r = A • q + B • s - E • p := by
      apply Complex.ext <;>
        { have hre := congrArg Complex.re hg; have him := congrArg Complex.im hg
          simp [D, E, A, B] at hre him ⊢; linarith }
    rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul,
      ← smul_add, ← smul_sub, ← h1, inv_smul_smul₀ hD.ne']
  let c_p := α - γ * (E / D)
  have hz_eq : α • p + β • q + γ • r =
      c_p • p + (β + γ * (A / D)) • q + (γ * (B / D)) • s := by
    rw [hr_eq]; apply Complex.ext <;> simp [c_p] <;> ring
  have hc_sum : c_p + (β + γ * (A / D)) + γ * (B / D) = 1 := by
    have hdiv : (A + B - E) / D = 1 := by
      rw [show A + B - E = D by linarith, div_self hD.ne']
    have hlin : c_p + (β + γ * (A / D)) + γ * (B / D) = α + β + γ * ((A + B - E) / D) := by
      dsimp [c_p]; ring
    rw [hlin, hdiv]; linarith
  rcases lt_trichotomy c_p 0 with hcp | hcp | hcp
  · right
    have hp_eq : p = (A / E) • q + (B / E) • s - (D / E) • r := by
      have h1 : E • p = A • q + B • s - D • r := by
        apply Complex.ext <;>
          { have hre := congrArg Complex.re hg; have him := congrArg Complex.im hg
            simp [D, E, A, B] at hre him ⊢; linarith }
      rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul,
        ← smul_add, ← smul_sub, ← h1, inv_smul_smul₀ hE.ne']
    have hγ' : 0 < γ - α * (D / E) := by
      have hlt : α < γ * (E / D) := by linarith
      have hmul := mul_lt_mul_of_pos_right hlt (div_pos hD hE)
      rw [mul_assoc, div_mul_div_cancel₀ hD.ne', div_self hE.ne', mul_one] at hmul
      linarith
    refine ⟨β + α * (A / E), γ - α * (D / E), α * (B / E),
      by positivity, hγ', by positivity, ?_, ?_⟩
    · have hdiv : (A - D + B) / E = 1 := by
        rw [show A - D + B = E by linarith, div_self hE.ne']
      calc (β + α * (A / E)) + (γ - α * (D / E)) + α * (B / E)
          = α * ((A - D + B) / E) + β + γ := by ring
        _ = 1 := by rw [hdiv]; linarith
    · nth_rw 1 [hp_eq]; apply Complex.ext <;> simp <;> ring
  · left; left; rw [hz_eq, hcp, zero_smul, zero_add, mem_openSegSet_iff]
    refine ⟨γ * (B / D), by positivity, ?_, ?_⟩
    · have hpos : 0 < β + γ * (A / D) := by positivity
      linarith
    · congr 2; linarith
  · left; right
    exact ⟨c_p, β + γ * (A / D), γ * (B / D), hcp, by positivity, by positivity, hc_sum, hz_eq⟩

lemma quad_flip_decomp {a b g d : ℂ}
    (habg : 0 < triOrient a b g) (hagd : 0 < triOrient a g d)
    (habd : 0 < triOrient a b d) (hbgd : 0 < triOrient b g d) :
    IsDisjointUnion
      (⋃ x ∈ ([.seg a g, .tri a b g, .tri a g d] : List CellPiece), x.toSet)
      [.seg b d, .tri a b d, .tri b g d] := by
  have hunion3 : ∀ x y z : CellPiece,
      (⋃ p ∈ ([x, y, z] : List CellPiece), p.toSet) = x.toSet ∪ y.toSet ∪ z.toSet := by
    intro x y z; ext w; simp [or_assoc]
  rw [hunion3]
  refine ⟨?_, ?_⟩
  · rw [hunion3]
    simp only [CellPiece.toSet]
    refine Subset.antisymm ?_ ?_
    · intro z hz
      rcases hz with (hz | hz) | hz
      · exact quad_seg_subset habg hagd habd hbgd hz
      · have hz' : z ∈ openTriSet d a b := by
          rw [← openTriSet_perm_left, ← openTriSet_perm_left] at hz; exact hz
        rcases quad_tri_subset ((triOrient_perm a b d).2.1 ▸ habd)
          ((triOrient_perm b g d).2.1 ▸ hbgd) ((triOrient_perm a g d).2.1 ▸ hagd) habg hz' with
          (h1 | h2) | h3
        · exact .inl (.inl h1)
        · exact .inr (by rwa [openTriSet_perm_left d a g])
        · exact .inl (.inr h3)
      · rcases quad_tri_subset hbgd ((triOrient_perm a b d).1 ▸ habd)
          ((triOrient_perm a b g).1 ▸ habg) ((triOrient_perm a g d).1 ▸ hagd) hz with
          (h1 | h2) | h3
        · exact .inl (.inl (by rwa [openSegSet_comm]))
        · exact .inl (.inr (by rwa [openTriSet_perm_left a b g] at h2))
        · exact .inr (by rwa [openTriSet_perm_left a g d] at h3)
    · intro z hz
      rcases hz with (hz | hz) | hz
      · rw [openSegSet_comm] at hz
        rcases quad_seg_subset hbgd ((triOrient_perm a b d).1 ▸ habd)
          ((triOrient_perm a b g).1 ▸ habg) ((triOrient_perm a g d).1 ▸ hagd) hz with
          (h1 | h2) | h3
        · exact .inl (.inl h1)
        · exact .inr h2
        · exact .inl (.inr (by rwa [← openTriSet_perm_left]))
      · exact quad_tri_subset habg hagd habd hbgd hz
      · have hz' : z ∈ openTriSet g d a := by rwa [openTriSet_perm_left]
        rcases quad_tri_subset ((triOrient_perm a g d).1 ▸ hagd)
          ((triOrient_perm a b g).2.1 ▸ habg) ((triOrient_perm b g d).1 ▸ hbgd)
          ((triOrient_perm a b d).2.1 ▸ habd) hz' with (h1 | h2) | h3
        · exact .inl (.inl (by rwa [openSegSet_comm]))
        · exact .inr (by rwa [openTriSet_perm_left b g d] at h2)
        · exact .inl (.inr (by rwa [← openTriSet_perm_left, ← openTriSet_perm_left]))
  · have hsign1 : ∀ z ∈ openSegSet b d, triOrient b d z = 0 := by
      intro z hz; obtain ⟨t, _, _, rfl⟩ := (mem_openSegSet_iff b d z).mp hz
      simp only [triOrient, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hsign2 : ∀ z ∈ openTriSet a b d, 0 < triOrient b d z := fun z hz ↦ by
      have h1 := ((mem_openTriSet_iff_orient habd).mp hz).1
      have hid : triOrient b d z = triOrient z b d := by simp [triOrient]; ring
      linarith
    have hsign3 : ∀ z ∈ openTriSet b g d, triOrient b d z < 0 := fun z hz ↦ by
      have h2 := ((mem_openTriSet_iff_orient hbgd).mp hz).2.1
      have hid : triOrient b d z = -triOrient b z d := by simp [triOrient]; ring
      linarith
    have hd12 : Disjoint (openSegSet b d) (openTriSet a b d) :=
      Set.disjoint_left.mpr fun z h1 h2 ↦ by linarith [hsign1 z h1, hsign2 z h2]
    have hd13 : Disjoint (openSegSet b d) (openTriSet b g d) :=
      Set.disjoint_left.mpr fun z h1 h3 ↦ by linarith [hsign1 z h1, hsign3 z h3]
    have hd23 : Disjoint (openTriSet a b d) (openTriSet b g d) :=
      Set.disjoint_left.mpr fun z h2 h3 ↦ by linarith [hsign2 z h2, hsign3 z h3]
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl; exacts [hd12, hd13]
    · intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hd23

/-! ### 3. Inductive Straight-Line Triangulation Cell Complexes -/

private lemma list_perm_3_interleave {α : Type*} (X1 X2 X3 Y1 Y2 Y3 : List α) :
    ((X1 ++ X2 ++ X3) ++ (Y1 ++ Y2 ++ Y3)).Perm ((X1 ++ Y1) ++ (X2 ++ Y2) ++ (X3 ++ Y3)) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left X1 ?_
  have h1 : (X2 ++ (X3 ++ (Y1 ++ (Y2 ++ Y3)))).Perm (Y1 ++ (X2 ++ (X3 ++ (Y2 ++ Y3)))) := by
    have ha : (X2 ++ X3 ++ Y1).Perm (Y1 ++ (X2 ++ X3)) := List.perm_append_comm
    simpa only [List.append_assoc] using ha.append_right (Y2 ++ Y3)
  refine h1.trans (List.Perm.append_left Y1 (List.Perm.append_left X2 ?_))
  have ha : (X3 ++ Y2).Perm (Y2 ++ X3) := List.perm_append_comm
  simpa only [List.append_assoc] using ha.append_right Y3

lemma ne_of_triOrient_pos {V : Type*} {ν : V → ℂ} {a b c : V}
    (h : 0 < triOrient (ν a) (ν b) (ν c)) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩ <;>
    { have h0 : triOrient (ν a) (ν b) (ν c) = 0 := by rw [e, triOrient_apply]; ring
      linarith }

lemma not_disjoint_openTriSet_same_side {p q r s : ℂ}
    (h1 : 0 < triOrient p q r) (h2 : 0 < triOrient p q s) :
    ¬ Disjoint (openTriSet p q r) (openTriSet p q s) := by
  have hpq : p ≠ q := fun e ↦ by subst e; rw [triOrient_apply] at h1; linarith
  let L : ℝ := (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2
  have hL : 0 < L := by
    by_contra hno
    exact hpq (Complex.ext (by nlinarith [sq_nonneg (q.re - p.re), sq_nonneg (q.im - p.im)])
      (by nlinarith [sq_nonneg (q.re - p.re), sq_nonneg (q.im - p.im)]))
  let m : ℂ := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  let n : ℂ := ⟨-(q.im - p.im), q.re - p.re⟩
  let k1r := triOrient (m + n) q r - (1 / 2 : ℝ) * triOrient p q r
  let k2r := triOrient p (m + n) r - (1 / 2 : ℝ) * triOrient p q r
  let k1s := triOrient (m + n) q s - (1 / 2 : ℝ) * triOrient p q s
  let k2s := triOrient p (m + n) s - (1 / 2 : ℝ) * triOrient p q s
  let B : ℝ := |k1r| + |k2r| + |k1s| + |k2s| + 1
  have hB : 0 < B := by positivity
  let mn := min (triOrient p q r) (triOrient p q s)
  have hmn : 0 < mn := lt_min h1 h2
  let ε : ℝ := mn / (4 * B)
  have hε : 0 < ε := div_pos hmn (by positivity)
  let z : ℂ := m + ε • n
  have hz3 : 0 < triOrient p q z := by
    have hid : triOrient p q z = ε * L := by
      simp only [triOrient_apply, z, m, n, L, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hid]; exact mul_pos hε hL
  have hlin : ∀ u : ℂ,
      triOrient z q u = (1 / 2 : ℝ) * triOrient p q u +
        ε * (triOrient (m + n) q u - (1 / 2 : ℝ) * triOrient p q u) ∧
      triOrient p z u = (1 / 2 : ℝ) * triOrient p q u +
        ε * (triOrient p (m + n) u - (1 / 2 : ℝ) * triOrient p q u) := fun u ↦ by
    refine ⟨?_, ?_⟩ <;>
      { simp only [triOrient_apply, z, m, n, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring }
  have hbound : ∀ (k d : ℝ), |k| ≤ B → mn ≤ d → 0 < (1 / 2 : ℝ) * d + ε * k := fun k d hkB hd ↦ by
    have h1' : ε * |k| ≤ mn / 4 := by
      have hdiv : ε * |k| ≤ ε * B := mul_le_mul_of_nonneg_left hkB hε.le
      have hmul : ε * B = mn / 4 := by dsimp [ε]; field_simp
      linarith
    have h2' : -(ε * |k|) ≤ ε * k := by
      have := neg_abs_le (ε * k)
      rwa [abs_mul, abs_of_pos hε] at this
    linarith
  have hzr : z ∈ openTriSet p q r := (mem_openTriSet_iff_orient h1).mpr ⟨
    (hlin r).1 ▸ hbound k1r _ (by
      dsimp [B]; linarith [abs_nonneg k2r, abs_nonneg k1s, abs_nonneg k2s]) (min_le_left _ _),
    (hlin r).2 ▸ hbound k2r _ (by
      dsimp [B]; linarith [abs_nonneg k1r, abs_nonneg k1s, abs_nonneg k2s]) (min_le_left _ _),
    hz3⟩
  have hzs : z ∈ openTriSet p q s := (mem_openTriSet_iff_orient h2).mpr ⟨
    (hlin s).1 ▸ hbound k1s _ (by
      dsimp [B]; linarith [abs_nonneg k1r, abs_nonneg k2r, abs_nonneg k2s]) (min_le_right _ _),
    (hlin s).2 ▸ hbound k2s _ (by
      dsimp [B]; linarith [abs_nonneg k1r, abs_nonneg k2r, abs_nonneg k1s]) (min_le_right _ _),
    hz3⟩
  intro hdisj; exact Set.disjoint_left.mp hdisj hzr hzs

/-- A certified straight-line Euclidean cell decomposition of `S ⊆ ℂ` on vertices `VL : List V`,
oriented edges `EL : List (V × V)`, and positively-oriented triangles `TL : List (V × V × V)`. -/
structure ValidCellDecomp {V : Type*} (ν : V → ℂ) (S : Set ℂ)
    (VL : List V) (EL : List (V × V)) (TL : List (V × V × V)) : Prop where
  nodup_V : VL.Nodup
  edges_valid : ∀ p ∈ EL, p.1 ∈ VL ∧ p.2 ∈ VL ∧ p.1 ≠ p.2
  edges_nodup : (EL.map fun p ↦ s(p.1, p.2)).Nodup
  tris_valid : ∀ t ∈ TL, 0 < triOrient (ν t.1) (ν t.2.1) (ν t.2.2) ∧
    ((t.1, t.2.1) ∈ EL ∨ (t.2.1, t.1) ∈ EL) ∧
    ((t.2.1, t.2.2) ∈ EL ∨ (t.2.2, t.2.1) ∈ EL) ∧
    ((t.2.2, t.1) ∈ EL ∨ (t.1, t.2.2) ∈ EL)
  decomp : IsDisjointUnion S
    (VL.map (fun v ↦ CellPiece.pt (ν v)) ++
      EL.map (fun p ↦ CellPiece.seg (ν p.1) (ν p.2)) ++
      TL.map (fun t ↦ CellPiece.tri (ν t.1) (ν t.2.1) (ν t.2.2)))

lemma ValidCellDecomp.initTri {V : Type*} {ν : V → ℂ} {a b d : V}
    (hab : a ≠ b) (hbd : b ≠ d) (hda : d ≠ a)
    (hori : 0 < triOrient (ν a) (ν b) (ν d)) :
    ValidCellDecomp ν (closedTriSet (ν a) (ν b) (ν d))
      [a, b, d] [(a, b), (b, d), (d, a)] [(a, b, d)] where
  nodup_V := by simp [hab, hbd, hda.symm]
  edges_valid := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [hab, hbd, hda]
  edges_nodup := by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨?_, ?_⟩
    · rintro (heq | heq)
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hbd h2
        · exact hda h1.symm
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hda h1.symm
        · exact hbd h2
    · intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hda h2
      · exact hab h1.symm
  tris_valid := by
    intro t ht; simp only [List.mem_singleton] at ht; subst ht
    exact ⟨hori, by simp, by simp, by simp⟩
  decomp := closedTriSet_init_decomp hori

lemma ValidCellDecomp.permV {V : Type*} {ν : V → ℂ} {S : Set ℂ}
    {VL VL' : List V} {EL : List (V × V)} {TL : List (V × V × V)}
    (h : ValidCellDecomp ν S VL EL TL) (hp : VL.Perm VL') :
    ValidCellDecomp ν S VL' EL TL where
  nodup_V := h.nodup_V.perm hp
  edges_valid := fun p hp' ↦
    let ⟨h1, h2, hne⟩ := h.edges_valid p hp'
    ⟨hp.subset h1, hp.subset h2, hne⟩
  edges_nodup := h.edges_nodup
  tris_valid := h.tris_valid
  decomp := (isDisjointUnion_perm
    (((hp.map _).append (List.Perm.refl _)).append (List.Perm.refl _))).mp h.decomp

lemma ValidCellDecomp.permE {V : Type*} {ν : V → ℂ} {S : Set ℂ}
    {VL : List V} {EL EL' : List (V × V)} {TL : List (V × V × V)}
    (h : ValidCellDecomp ν S VL EL TL) (hp : EL.Perm EL') :
    ValidCellDecomp ν S VL EL' TL where
  nodup_V := h.nodup_V
  edges_valid := fun p hp' ↦ h.edges_valid p (hp.symm.subset hp')
  edges_nodup := h.edges_nodup.perm (hp.map _)
  tris_valid := fun t ht ↦ by
    obtain ⟨ho, e1, e2, e3⟩ := h.tris_valid t ht
    exact ⟨ho, e1.imp (fun h ↦ hp.subset h) (fun h ↦ hp.subset h),
      e2.imp (fun h ↦ hp.subset h) (fun h ↦ hp.subset h),
      e3.imp (fun h ↦ hp.subset h) (fun h ↦ hp.subset h)⟩
  decomp := (isDisjointUnion_perm
    (((List.Perm.refl _).append (hp.map _)).append (List.Perm.refl _))).mp h.decomp

lemma ValidCellDecomp.permT {V : Type*} {ν : V → ℂ} {S : Set ℂ}
    {VL : List V} {EL : List (V × V)} {TL TL' : List (V × V × V)}
    (h : ValidCellDecomp ν S VL EL TL) (hp : TL.Perm TL') :
    ValidCellDecomp ν S VL EL TL' where
  nodup_V := h.nodup_V
  edges_valid := h.edges_valid
  edges_nodup := h.edges_nodup
  tris_valid := fun t ht ↦ h.tris_valid t (hp.symm.subset ht)
  decomp := (isDisjointUnion_perm ((List.Perm.refl _).append (hp.map _))).mp h.decomp

lemma ValidCellDecomp.rotTri {V : Type*} {ν : V → ℂ} {S : Set ℂ}
    {VL : List V} {EL : List (V × V)} {a b d : V} {TL : List (V × V × V)}
    (h : ValidCellDecomp ν S VL EL ((a, b, d) :: TL)) :
    ValidCellDecomp ν S VL EL ((b, d, a) :: TL) where
  nodup_V := h.nodup_V
  edges_valid := h.edges_valid
  edges_nodup := h.edges_nodup
  tris_valid := fun t ht ↦ by
    rcases List.mem_cons.mp ht with rfl | ht'
    · obtain ⟨ho, he1, he2, he3⟩ := h.tris_valid (a, b, d) List.mem_cons_self
      exact ⟨(triOrient_perm (ν a) (ν b) (ν d)).1 ▸ ho, he2, he3, he1⟩
    · exact h.tris_valid t (List.mem_cons_of_mem _ ht')
  decomp := by
    obtain ⟨hu, hd⟩ := isDisjointUnion_iff.mp h.decomp
    have heq_set : (CellPiece.tri (ν b) (ν d) (ν a)).toSet =
        (CellPiece.tri (ν a) (ν b) (ν d)).toSet := by
      simp only [CellPiece.toSet_tri]; exact openTriSet_perm_left (ν a) (ν b) (ν d)
    let P := VL.map (fun v ↦ CellPiece.pt (ν v)) ++ EL.map (fun p ↦ CellPiece.seg (ν p.1) (ν p.2))
    let LT := TL.map (fun t ↦ CellPiece.tri (ν t.1) (ν t.2.1) (ν t.2.2))
    change (⋃ x ∈ P ++ (CellPiece.tri (ν a) (ν b) (ν d) :: LT), x.toSet) = S at hu
    change (P ++ (CellPiece.tri (ν a) (ν b) (ν d) :: LT)).Pairwise
      (fun x y ↦ Disjoint x.toSet y.toSet) at hd
    rw [List.pairwise_append] at hd
    rcases hd with ⟨hdP, hdT, hcross⟩
    rw [List.pairwise_cons] at hdT
    refine isDisjointUnion_iff.mpr ⟨?_, List.pairwise_append.mpr
      ⟨hdP, List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hdT.2⟩, fun x hx y hy ↦ ?_⟩⟩
    · rw [← hu]; ext z
      simp only [P, List.map_cons, List.mem_append, List.mem_cons, mem_iUnion, exists_prop]
      constructor <;> rintro ⟨x, hx | (rfl | hx), hzx⟩
      · exact ⟨x, .inl hx, hzx⟩
      · exact ⟨.tri (ν a) (ν b) (ν d), .inr (.inl rfl), heq_set ▸ hzx⟩
      · exact ⟨x, .inr (.inr hx), hzx⟩
      · exact ⟨x, .inl hx, hzx⟩
      · exact ⟨.tri (ν b) (ν d) (ν a), .inr (.inl rfl), heq_set.symm ▸ hzx⟩
      · exact ⟨x, .inr (.inr hx), hzx⟩
    · rw [heq_set]; exact hdT.1 y hy
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rw [heq_set]; exact hcross x hx _ List.mem_cons_self
      · exact hcross x hx y (List.mem_cons_of_mem _ hy')

lemma ValidCellDecomp.insertPt {V : Type*} {ν : V → ℂ} {S : Set ℂ}
    {VL : List V} {EL : List (V × V)} {a b d v : V} {TL : List (V × V × V)}
    (h : ValidCellDecomp ν S VL EL ((a, b, d) :: TL))
    (hv_not : v ∉ VL)
    (h1 : 0 < triOrient (ν v) (ν b) (ν d))
    (h2 : 0 < triOrient (ν a) (ν v) (ν d))
    (h3 : 0 < triOrient (ν a) (ν b) (ν v)) :
    ValidCellDecomp ν S (v :: VL) ((a, v) :: (b, v) :: (d, v) :: EL)
      ((a, b, v) :: (b, d, v) :: (d, a, v) :: TL) := by
  obtain ⟨hori, he_ab, he_bd, he_da⟩ := h.tris_valid (a, b, d) List.mem_cons_self
  have haV : a ∈ VL := he_ab.elim (fun hm ↦ (h.edges_valid _ hm).1)
    fun hm ↦ (h.edges_valid _ hm).2.1
  have hbV : b ∈ VL := he_bd.elim (fun hm ↦ (h.edges_valid _ hm).1)
    fun hm ↦ (h.edges_valid _ hm).2.1
  have hdV : d ∈ VL := he_da.elim (fun hm ↦ (h.edges_valid _ hm).1)
    fun hm ↦ (h.edges_valid _ hm).2.1
  have hav : a ≠ v := fun e ↦ hv_not (e ▸ haV)
  have hbv : b ≠ v := fun e ↦ hv_not (e ▸ hbV)
  have hdv : d ≠ v := fun e ↦ hv_not (e ▸ hdV)
  have hab : a ≠ b := he_ab.elim (fun hm ↦ (h.edges_valid _ hm).2.2)
    fun hm ↦ (h.edges_valid _ hm).2.2.symm
  have hbd : b ≠ d := he_bd.elim (fun hm ↦ (h.edges_valid _ hm).2.2)
    fun hm ↦ (h.edges_valid _ hm).2.2.symm
  have hda : d ≠ a := he_da.elim (fun hm ↦ (h.edges_valid _ hm).2.2)
    fun hm ↦ (h.edges_valid _ hm).2.2.symm
  have hnot_sym : ∀ u : V, s(u, v) ∉ EL.map (fun p ↦ s(p.1, p.2)) := by
    rintro u hm
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
    obtain ⟨hp1, hp2, _⟩ := h.edges_valid p hp
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hv_not hp2
    · exact hv_not hp1
  refine ⟨List.nodup_cons.mpr ⟨hv_not, h.nodup_V⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨List.mem_cons_of_mem _ haV, List.mem_cons_self, hav⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨List.mem_cons_of_mem _ hbV, List.mem_cons_self, hbv⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨List.mem_cons_of_mem _ hdV, List.mem_cons_self, hdv⟩
    obtain ⟨h1', h2', hne⟩ := h.edges_valid p hp
    exact ⟨List.mem_cons_of_mem _ h1', List.mem_cons_of_mem _ h2', hne⟩
  · simp only [List.map_cons, List.nodup_cons, List.mem_cons]
    refine ⟨?_, ?_, ?_, h.edges_nodup⟩
    · rintro (heq | heq | hm)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact hab rfl
        · exact hav rfl
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact hda.symm rfl
        · exact hav rfl
      · exact hnot_sym a hm
    · rintro (heq | hm)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact hbd rfl
        · exact hbv rfl
      · exact hnot_sym b hm
    · exact hnot_sym d
  · intro t ht
    have liftE : ∀ {x y : V}, (x, y) ∈ EL ∨ (y, x) ∈ EL →
        (x, y) ∈ (a, v) :: (b, v) :: (d, v) :: EL ∨
          (y, x) ∈ (a, v) :: (b, v) :: (d, v) :: EL :=
      fun hE ↦ hE.imp (by simp +contextual) (by simp +contextual)
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨h3, liftE he_ab, by simp, by simp⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨(triOrient_perm (ν v) (ν b) (ν d)).1 ▸ h1, liftE he_bd, by simp, by simp⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨(triOrient_perm (ν a) (ν v) (ν d)).2.1 ▸ h2, liftE he_da, by simp, by simp⟩
    obtain ⟨ho, e1, e2, e3⟩ := h.tris_valid t (List.mem_cons_of_mem _ ht)
    exact ⟨ho, liftE e1, liftE e2, liftE e3⟩
  · have hv_in : ν v ∈ openTriSet (ν a) (ν b) (ν d) :=
      (mem_openTriSet_iff_orient hori).mpr ⟨h1, h2, h3⟩
    have hbary := openTriSet_bary_decomp hori hv_in
    let LV := VL.map (fun w ↦ CellPiece.pt (ν w))
    let LE := EL.map (fun p ↦ CellPiece.seg (ν p.1) (ν p.2))
    let LT := TL.map (fun t ↦ CellPiece.tri (ν t.1) (ν t.2.1) (ν t.2.2))
    have hperm_old : (LV ++ LE ++ (CellPiece.tri (ν a) (ν b) (ν d) :: LT)).Perm
        ([CellPiece.tri (ν a) (ν b) (ν d)] ++ (LV ++ LE ++ LT)) := by
      simpa only [List.singleton_append, List.append_assoc] using
        (List.perm_middle (a := CellPiece.tri (ν a) (ν b) (ν d)) (l₁ := LV ++ LE) (l₂ := LT))
    have hAL := (isDisjointUnion_perm hperm_old).mp h.decomp
    have hBL := isDisjointUnion_replace
      (by simpa only [List.mem_singleton, iUnion_iUnion_eq_left,
        CellPiece.toSet_tri] using hbary) hAL
    have hperm_new := list_perm_3_interleave [CellPiece.pt (ν v)]
      [CellPiece.seg (ν a) (ν v), CellPiece.seg (ν b) (ν v), CellPiece.seg (ν d) (ν v)]
      [CellPiece.tri (ν a) (ν b) (ν v), CellPiece.tri (ν b) (ν d) (ν v),
        CellPiece.tri (ν d) (ν a) (ν v)] LV LE LT
    exact (isDisjointUnion_perm hperm_new).mp hBL

lemma ValidCellDecomp.insertBary {V : Type*} {ν : V → ℂ} {S : Set ℂ}
    {VL : List V} {EL : List (V × V)} {a b d v : V} {TL : List (V × V × V)}
    (h : ValidCellDecomp ν S VL EL ((a, b, d) :: TL))
    (hv_not : v ∉ VL) (hp : ν v = (1 / 3 : ℝ) • (ν a + ν b + ν d)) :
    ValidCellDecomp ν S (v :: VL) ((a, v) :: (b, v) :: (d, v) :: EL)
      ((a, b, v) :: (b, d, v) :: (d, a, v) :: TL) := by
  obtain ⟨hori, _⟩ := h.tris_valid (a, b, d) List.mem_cons_self
  have ho : ∀ {x y z : ℂ}, triOrient x y z = (1 / 3 : ℝ) * triOrient (ν a) (ν b) (ν d) →
      0 < triOrient x y z := fun hx ↦ by rw [hx]; positivity
  refine h.insertPt hv_not (ho ?_) (ho ?_) (ho ?_) <;>
    { rw [hp]; simp only [triOrient_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring }

lemma ValidCellDecomp.flipQuad {V : Type*} {ν : V → ℂ} {S : Set ℂ}
    {VL : List V} {EL : List (V × V)} {a b g d : V} {TL : List (V × V × V)}
    (h : ValidCellDecomp ν S VL ((a, g) :: EL) ((a, b, g) :: (a, g, d) :: TL))
    (hbd_ne : b ≠ d)
    (hbd_not : s(b, d) ∉ EL.map (fun p ↦ s(p.1, p.2)))
    (habd : 0 < triOrient (ν a) (ν b) (ν d))
    (hbgd : 0 < triOrient (ν b) (ν g) (ν d)) :
    ValidCellDecomp ν S VL ((b, d) :: EL) ((a, b, d) :: (b, g, d) :: TL) := by
  obtain ⟨habg, he_ab, he_bg, _⟩ := h.tris_valid (a, b, g) List.mem_cons_self
  obtain ⟨hagd, _, he_gd, he_da⟩ :=
    h.tris_valid (a, g, d) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hab_ne, hbg_ne, hga_ne⟩ := ne_of_triOrient_pos habg
  obtain ⟨hag_ne, hgd_ne, hda_ne⟩ := ne_of_triOrient_pos hagd
  have resolve_ag : ∀ {x y : V}, (x, y) ∈ (a, g) :: EL ∨ (y, x) ∈ (a, g) :: EL →
      s(x, y) ≠ s(a, g) → (x, y) ∈ EL ∨ (y, x) ∈ EL := fun {x y} hxy hne ↦ by
    rcases hxy with hm | hm
    · exact .inl ((List.mem_cons.mp hm).resolve_left fun e ↦
        hne (by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp e; rfl))
    · exact .inr ((List.mem_cons.mp hm).resolve_left fun e ↦
        hne (by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp e; exact Sym2.eq_swap))
  have hab_EL : (a, b) ∈ EL ∨ (b, a) ∈ EL :=
    resolve_ag he_ab fun e ↦ by
      rcases Sym2.eq_iff.mp e with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hbg_ne h2
      · exact hab_ne h2.symm
  have hbg_EL : (b, g) ∈ EL ∨ (g, b) ∈ EL :=
    resolve_ag he_bg fun e ↦ by
      rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab_ne h1.symm
      · exact hbg_ne h1
  have hgd_EL : (g, d) ∈ EL ∨ (d, g) ∈ EL :=
    resolve_ag he_gd fun e ↦ by
      rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hga_ne h1
      · exact hda_ne h2
  have hda_EL : (d, a) ∈ EL ∨ (a, d) ∈ EL :=
    resolve_ag he_da fun e ↦ by
      rcases Sym2.eq_iff.mp e with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hda_ne h1
      · exact hgd_ne h1.symm
  have hbV : b ∈ VL := hab_EL.elim (fun hm ↦ (h.edges_valid _ (List.mem_cons_of_mem _ hm)).2.1)
    fun hm ↦ (h.edges_valid _ (List.mem_cons_of_mem _ hm)).1
  have hdV : d ∈ VL := hgd_EL.elim (fun hm ↦ (h.edges_valid _ (List.mem_cons_of_mem _ hm)).2.1)
    fun hm ↦ (h.edges_valid _ (List.mem_cons_of_mem _ hm)).1
  have hag_unused : ∀ t ∈ TL,
      s(t.1, t.2.1) ≠ s(a, g) ∧ s(t.2.1, t.2.2) ≠ s(a, g) ∧ s(t.2.2, t.1) ≠ s(a, g) := by
    obtain ⟨_, hd⟩ := isDisjointUnion_iff.mp h.decomp
    rw [List.pairwise_append] at hd
    have hdT := hd.2.1
    simp only [List.map_cons, List.pairwise_cons] at hdT
    have hnot_side : ∀ {x y z : V}, 0 < triOrient (ν x) (ν y) (ν z) →
        Disjoint (openTriSet (ν a) (ν b) (ν g)) (openTriSet (ν x) (ν y) (ν z)) →
        Disjoint (openTriSet (ν a) (ν g) (ν d)) (openTriSet (ν x) (ν y) (ν z)) →
        s(x, y) ≠ s(a, g) := by
      intro x y z hxyz hd1 hd2 heq
      rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy] at hxyz hd2
        exact not_disjoint_openTriSet_same_side hagd hxyz hd2
      · rw [hx, hy] at hxyz hd1
        have hgab : 0 < triOrient (ν g) (ν a) (ν b) := (triOrient_perm (ν a) (ν b) (ν g)).2.1 ▸ habg
        have hd1' : Disjoint (openTriSet (ν g) (ν a) (ν b)) (openTriSet (ν g) (ν a) (ν z)) :=
          hd1.mono_left (by rw [openTriSet_perm_left, openTriSet_perm_left])
        exact not_disjoint_openTriSet_same_side hgab hxyz hd1'
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    have hdisj1 : Disjoint (openTriSet (ν a) (ν b) (ν g))
        (openTriSet (ν TL[i].1) (ν TL[i].2.1) (ν TL[i].2.2)) := by
      simpa only [CellPiece.toSet_tri] using
        hdT.1 _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem hi)))
    have hdisj2 : Disjoint (openTriSet (ν a) (ν g) (ν d))
        (openTriSet (ν TL[i].1) (ν TL[i].2.1) (ν TL[i].2.2)) := by
      simpa only [CellPiece.toSet_tri] using
        hdT.2.1 _ (List.mem_map_of_mem (List.getElem_mem hi))
    have htri := (h.tris_valid TL[i] (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.getElem_mem hi)))).1
    have hc1 : 0 < triOrient (ν TL[i].2.1) (ν TL[i].2.2) (ν TL[i].1) :=
      (triOrient_perm (ν TL[i].1) (ν TL[i].2.1) (ν TL[i].2.2)).1 ▸ htri
    have hc2 : 0 < triOrient (ν TL[i].2.2) (ν TL[i].1) (ν TL[i].2.1) :=
      (triOrient_perm (ν TL[i].1) (ν TL[i].2.1) (ν TL[i].2.2)).2.1 ▸ htri
    have hdisj1a := hdisj1.mono_right (by rw [openTriSet_perm_left])
    have hdisj2a := hdisj2.mono_right (by rw [openTriSet_perm_left])
    have hdisj1b := hdisj1a.mono_right (by rw [openTriSet_perm_left])
    have hdisj2b := hdisj2a.mono_right (by rw [openTriSet_perm_left])
    exact ⟨hnot_side htri hdisj1 hdisj2, hnot_side hc1 hdisj1b hdisj2b,
      hnot_side hc2 hdisj1a hdisj2a⟩
  have hag_nodup := List.nodup_cons.mp h.edges_nodup
  refine ⟨h.nodup_V, ?_, List.nodup_cons.mpr ⟨hbd_not, hag_nodup.2⟩, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hbV, hdV, hbd_ne⟩
    · exact h.edges_valid p (List.mem_cons_of_mem _ hp')
  · intro t ht
    have swapE : ∀ {x y : V}, ((x, y) ∈ (a, g) :: EL ∨ (y, x) ∈ (a, g) :: EL) →
        s(x, y) ≠ s(a, g) → ((x, y) ∈ (b, d) :: EL ∨ (y, x) ∈ (b, d) :: EL) := fun hE hne ↦
      (resolve_ag hE hne).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨habd, hab_EL.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _),
        .inl List.mem_cons_self, hda_EL.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hbgd, hbg_EL.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _),
        hgd_EL.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _), .inr List.mem_cons_self⟩
    obtain ⟨ho, e1, e2, e3⟩ :=
      h.tris_valid t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    obtain ⟨u1, u2, u3⟩ := hag_unused t ht
    exact ⟨ho, swapE e1 u1, swapE e2 u2, swapE e3 u3⟩
  · have hq := quad_flip_decomp habg hagd habd hbgd
    let LV : List CellPiece := VL.map (fun w ↦ .pt (ν w))
    let LE : List CellPiece := EL.map (fun p ↦ .seg (ν p.1) (ν p.2))
    let LT : List CellPiece := TL.map (fun t ↦ .tri (ν t.1) (ν t.2.1) (ν t.2.2))
    have hp2 : ∀ (s0 t1 t2 : CellPiece),
        (LV ++ (s0 :: LE) ++ (t1 :: t2 :: LT)).Perm ([s0, t1, t2] ++ (LV ++ LE ++ LT)) := by
      intro s0 t1 t2
      have h1 : (LV ++ (s0 :: LE)).Perm (s0 :: (LV ++ LE)) := List.perm_middle
      refine ((h1.append_right (t1 :: t2 :: LT)).trans ?_)
      change (s0 :: ((LV ++ LE) ++ (t1 :: t2 :: LT))).Perm (s0 :: t1 :: t2 :: (LV ++ LE ++ LT))
      refine List.Perm.cons s0 ?_
      have h2 : ((LV ++ LE) ++ (t1 :: t2 :: LT)).Perm (t1 :: ((LV ++ LE) ++ (t2 :: LT))) :=
        List.perm_middle
      exact h2.trans (List.Perm.cons t1 List.perm_middle)
    have hAL := (isDisjointUnion_perm
      (hp2 (.seg (ν a) (ν g)) (.tri (ν a) (ν b) (ν g)) (.tri (ν a) (ν g) (ν d)))).mp h.decomp
    have hBL := isDisjointUnion_replace hq hAL
    exact (isDisjointUnion_perm
      (hp2 (.seg (ν b) (ν d)) (.tri (ν a) (ν b) (ν d)) (.tri (ν b) (ν g) (ν d))).symm).mp hBL

end Papers.arxiv_2606_10152
