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

public import Papers.arxiv_2603_22456.Flips
public import Papers.arxiv_2603_22456.Geometry
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Facial Triangles of Planar Triangulations and Interior Edge Dichotomy

Establishes the fundamental structural properties of facial triangles in planar straight-line
triangulations in general position, supporting both the Non-XOR SAT formulation (Section 4,
`main.tex:316-332`) and the dual conflict graph of the parallel-flip heuristic (Section 6,
`main.tex:399`):
* Every edge `s(a, c) ∈ T` with at least one point of `P` on the negative side of `a → c` is
  incident to a unique empty facial triangle `△abc` of `T` on that side
  (`exists_facialTriangle_on_side`).
* Every interior (non-convex-hull) edge `s(a, c) ∈ T` is either the present diagonal of a
  flippable `ConvexEmptyQuad P` in `T`, or the unique internal diagonal of an empty
  `NonConvexEmptyQuad P` whose boundary edges lie in `T` (`interior_edge_flippable_or_nonConvex`).
* Conversely, if a `NonConvexEmptyQuad P` has all boundary edges and internal diagonal in `T`,
  then its internal diagonal is **not** flippable in `T` (`nonConvexEmptyQuad_not_flippable`).

## Main results

* `Papers.arxiv_2603_22456.exists_facialTriangle_on_side`.
* `Papers.arxiv_2603_22456.nonConvexEmptyQuad_not_flippable`.
* `Papers.arxiv_2603_22456.interior_edge_flippable_or_nonConvex`.
-/

public section

namespace Papers.arxiv_2603_22456

open Finset Set

/-! ### Geometric helper lemmas for wedge search -/

/-- The parameter `t ∈ (0, 1)` where a crossing edge `s(r, s)` intersects `openSegment ℝ a u`. -/
private noncomputable def crossParam (a u r s : Point2D) : ℝ :=
  orient2d r s a / (orient2d r s a - orient2d r s u)

private theorem crossParam_symm (a u r s : Point2D) :
    crossParam a u s r = crossParam a u r s := by
  unfold crossParam
  rw [orient2d_swap_left r s a, orient2d_swap_left r s u]
  have hden : -orient2d r s a - -orient2d r s u = -(orient2d r s a - orient2d r s u) := by ring
  rw [hden, neg_div_neg_eq]

private theorem crossParam_spec {a u r s : Point2D} (hcr : SegCross a u r s) :
    0 < crossParam a u r s ∧ crossParam a u r s < 1 ∧
      (1 - crossParam a u r s) • a + crossParam a u r s • u ∈ openSegment ℝ r s := by
  have hmul := (segCross_iff.mp hcr).2
  have hmul1 := (segCross_iff.mp hcr).1
  have hden : orient2d r s a - orient2d r s u ≠ 0 := by
    intro h
    have heq : orient2d r s a = orient2d r s u := sub_eq_zero.mp h
    rw [heq] at hmul
    nlinarith [sq_nonneg (orient2d r s u)]
  have ht0 : 0 < crossParam a u r s := by
    unfold crossParam
    rcases lt_or_gt_of_ne (show orient2d r s a ≠ 0 by intro h; simp [h] at hmul) with ha | ha
    · have hu : 0 < orient2d r s u := by nlinarith
      exact div_pos_of_neg_of_neg ha (by linarith)
    · have hu : orient2d r s u < 0 := by nlinarith
      exact div_pos ha (by linarith)
  have ht1 : crossParam a u r s < 1 := by
    unfold crossParam
    rcases lt_or_gt_of_ne (show orient2d r s a ≠ 0 by intro h; simp [h] at hmul) with ha | ha
    · have hu : 0 < orient2d r s u := by nlinarith
      rw [div_lt_one_of_neg (by linarith)]; linarith
    · have hu : orient2d r s u < 0 := by nlinarith
      rw [div_lt_one (by linarith)]; linarith
  refine ⟨ht0, ht1, ?_⟩
  obtain ⟨q, hq1, hq2⟩ := hcr.openSegment_inter_nonempty
  rw [openSegment_eq_image] at hq1
  obtain ⟨t', ⟨ht'0, ht'1⟩, rfl⟩ := hq1
  dsimp only at hq2
  have hlin : (1 - t') * orient2d r s a + t' * orient2d r s u = 0 := by
    have h0 := orient2d_affine_right r s a u (1 - t') t' (by ring)
    rw [openSegment_eq_image] at hq2
    obtain ⟨w, -, hw⟩ := hq2
    dsimp only at hw
    rw [← hw, orient2d_affine_right r s r s (1 - w) w (by ring)] at h0
    simp only [orient2d_self_outer, orient2d_self_right, mul_zero, add_zero] at h0
    exact h0.symm
  have ht_eq : t' = crossParam a u r s := by
    unfold crossParam
    rw [eq_div_iff hden]
    linarith
  simpa [ht_eq] using hq2

/-- Existence of a crossing edge of `T` minimizing `crossParam` along `s(a, u)`. -/
private theorem exists_closest_crossing_edge {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) {a u : P} (hau : a ≠ u) (hnot : s(a, u) ∉ T.edgeFinset) :
    ∃ (r s : P), s(r, s) ∈ T.edgeFinset ∧ SegCross a.1 u.1 r.1 s.1 ∧
      ∀ e ∈ T.edgeFinset,
        Disjoint (edgeOpenSegment (liftEdge e))
          (openSegment ℝ a.1 ((1 - crossParam a.1 u.1 r.1 s.1) • a.1 +
            crossParam a.1 u.1 r.1 s.1 • u.1)) := by
  classical
  let f : Sym2 P → ℝ := Sym2.lift ⟨fun r s ↦ crossParam a.1 u.1 r.1 s.1,
    fun r s ↦ (crossParam_symm a.1 u.1 r.1 s.1).symm⟩
  let S : Finset (Sym2 P) := T.edgeFinset.filter fun e ↦ PEdgeCross s(a, u) e
  have hSne : S.Nonempty := by
    obtain ⟨e, heT, hcr⟩ := T.exists_crossing_of_notMem hP (by simpa using hau) hnot
    exact ⟨e, Finset.mem_filter.mpr ⟨heT, hcr⟩⟩
  obtain ⟨e₀, he₀S, hmin⟩ := S.exists_min_image f hSne
  rcases Finset.mem_filter.mp he₀S with ⟨he₀T, hcr₀⟩
  induction e₀ using Sym2.ind with | _ r s =>
  have hcr_seg : SegCross a.1 u.1 r.1 s.1 := pEdgeCross_mk_iff.mp hcr₀
  obtain ⟨ht0, ht1, _⟩ := crossParam_spec hcr_seg
  refine ⟨r, s, he₀T, hcr_seg, fun e heT ↦ ?_⟩
  rw [Set.disjoint_left]
  intro x hxe hxaq
  rw [openSegment_eq_image] at hxaq
  obtain ⟨α, ⟨hα0, hα1⟩, hx_eq⟩ := hxaq
  dsimp only at hx_eq
  have hx_au : x ∈ openSegment ℝ a.1 u.1 := by
    rw [openSegment_eq_image]
    refine ⟨α * crossParam a.1 u.1 r.1 s.1, ⟨mul_pos hα0 ht0, by nlinarith⟩, ?_⟩
    dsimp only; rw [← hx_eq]
    apply point2D_ext <;>
      (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
        ring)
  induction e using Sym2.ind with | _ r' s' =>
  have hx_rs' : x ∈ openSegment ℝ r'.1 s'.1 := by
    simpa [liftEdge_mk, edgeOpenSegment_mk] using hxe
  have hr's' : r'.1 ≠ s'.1 := fun h ↦
    T.not_isDiag_of_mem heT (by simpa using Subtype.ext h)
  have hne_edge : s(a.1, u.1) ≠ s(r'.1, s'.1) := fun h ↦ by
    have : s(a, u) = s(r', s') := liftEdge_injective (by simpa [liftEdge_mk] using h)
    exact hnot (this ▸ heT)
  have hcr' : SegCross a.1 u.1 r'.1 s'.1 :=
    (segCross_iff_openSegment_inter hP a.2 u.2 r'.2 s'.2 (fun h ↦ hau (Subtype.ext h))
      hr's' hne_edge).mpr ⟨x, hx_au, hx_rs'⟩
  have heS : s(r', s') ∈ S := Finset.mem_filter.mpr ⟨heT, pEdgeCross_mk_iff.mpr hcr'⟩
  have hle : f s(r, s) ≤ f s(r', s') := hmin s(r', s') heS
  have hf_eq : f s(r, s) = crossParam a.1 u.1 r.1 s.1 := rfl
  have hf'_eq : f s(r', s') = crossParam a.1 u.1 r'.1 s'.1 := rfl
  rw [hf_eq, hf'_eq] at hle
  -- Compute `crossParam a u r' s'` from `x = (1 - α * t) • a + (α * t) • u ∈ openSegment r' s'`.
  have hlin' : (1 - α * crossParam a.1 u.1 r.1 s.1) * orient2d r'.1 s'.1 a.1 +
      (α * crossParam a.1 u.1 r.1 s.1) * orient2d r'.1 s'.1 u.1 = 0 := by
    have h0 := orient2d_affine_right r'.1 s'.1 a.1 u.1
      (1 - α * crossParam a.1 u.1 r.1 s.1) (α * crossParam a.1 u.1 r.1 s.1) (by ring)
    have hx_comb : (1 - α * crossParam a.1 u.1 r.1 s.1) • a.1 +
        (α * crossParam a.1 u.1 r.1 s.1) • u.1 = x := by
      rw [← hx_eq]
      apply point2D_ext <;>
        (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
          ring)
    rw [hx_comb] at h0
    rw [openSegment_eq_image] at hx_rs'
    obtain ⟨w, -, rfl⟩ := hx_rs'
    dsimp only at h0
    rw [orient2d_affine_right r'.1 s'.1 r'.1 s'.1 (1 - w) w (by ring)] at h0
    simp only [orient2d_self_outer, orient2d_self_right, mul_zero, add_zero] at h0
    exact h0.symm
  have hmul' := (segCross_iff.mp hcr').2
  have hden' : orient2d r'.1 s'.1 a.1 - orient2d r'.1 s'.1 u.1 ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    rw [heq] at hmul'
    nlinarith [sq_nonneg (orient2d r'.1 s'.1 u.1)]
  have ht'_eq : crossParam a.1 u.1 r'.1 s'.1 = α * crossParam a.1 u.1 r.1 s.1 := by
    change orient2d r'.1 s'.1 a.1 / (orient2d r'.1 s'.1 a.1 - orient2d r'.1 s'.1 u.1) = _
    rw [div_eq_iff hden']
    linear_combination hlin'
  rw [ht'_eq] at hle
  nlinarith [mul_lt_mul_of_pos_right hα1 ht0]

/-- Any two distinct edges of a triangulation `T` have disjoint open segments. -/
private theorem triangulation_disjoint_openSegment {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) {e₁ e₂ : Sym2 P} (h1 : e₁ ∈ T.edgeFinset) (h2 : e₂ ∈ T.edgeFinset)
    (hne : e₁ ≠ e₂) :
    Disjoint (edgeOpenSegment (liftEdge e₁)) (edgeOpenSegment (liftEdge e₂)) := by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  rw [liftEdge_mk, liftEdge_mk, edgeOpenSegment_mk, edgeOpenSegment_mk, Set.disjoint_left]
  intro x hx1 hx2
  have hab : a.1 ≠ b.1 := fun h ↦ T.not_isDiag_of_mem h1 (by simpa using Subtype.ext h)
  have hcd : c.1 ≠ d.1 := fun h ↦ T.not_isDiag_of_mem h2 (by simpa using Subtype.ext h)
  have hne' : s(a.1, b.1) ≠ s(c.1, d.1) := fun h ↦
    hne (liftEdge_injective (by simpa [liftEdge_mk] using h))
  have hcr := (segCross_iff_openSegment_inter hP a.2 b.2 c.2 d.2 hab hcd hne').mpr ⟨x, hx1, hx2⟩
  exact (isCrossingFree_iff_not_edgeCross hP).mp T.crossingFree s(a, b) (T.mem_edgeFinset.mp h1)
    s(c, d) (T.mem_edgeFinset.mp h2) (pEdgeCross_mk_iff.mpr hcr)

/-- Any point of `P` on `segment ℝ a ((1 - t) • a + t • u)` for `t ∈ (0, 1)` must equal `a`. -/
private theorem seg_pts_of_param {P : Finset Point2D} (hP : InGeneralPosition P)
    {a u : P} (hau : a ≠ u) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {x : P} (hx : x.1 ∈ segment ℝ a.1 ((1 - t) • a.1 + t • u.1)) : x = a := by
  by_contra hxa
  rw [segment_eq_image] at hx
  obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := hx; dsimp only at hl
  have hx_col : orient2d a.1 u.1 x.1 = 0 := by
    rw [← hl]
    have : (1 - l) • a.1 + l • ((1 - t) • a.1 + t • u.1) =
        (1 - l * t) • a.1 + (l * t) • u.1 := by
      apply point2D_ext <;>
        (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
          ring)
    rw [this, orient2d_affine_right _ _ _ _ _ _ (by ring)]; simp
  have hxu : x ≠ u := by
    intro hxu; subst x
    have h0 := congrArg (fun z : Point2D ↦ z 0) hl
    have h1 := congrArg (fun z : Point2D ↦ z 1) hl
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    have hlt : 1 - l * t ≠ 0 := by nlinarith
    have hx0 : a.1 0 = u.1 0 := by
      have : (1 - l * t) * (u.1 0 - a.1 0) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp this).resolve_left hlt]
    have hx1 : a.1 1 = u.1 1 := by
      have : (1 - l * t) * (u.1 1 - a.1 1) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp this).resolve_left hlt]
    exact hau (Subtype.ext (point2D_ext hx0 hx1))
  exact inGeneralPosition_iff_orient2d.mp hP a.1 a.2 u.1 u.2 x.1 x.2
    (fun h ↦ hau (Subtype.ext h)) (fun h ↦ hxa (Subtype.ext h.symm))
    (fun h ↦ hxu (Subtype.ext h.symm)) hx_col

/-- Any point of `P` on `segment ℝ q u` where `q ∈ openSegment ℝ u v` must equal `u`. -/
private theorem seg_pts_of_openSegment {P : Finset Point2D} (hP : InGeneralPosition P)
    {u v : P} (huv : u ≠ v) {q : Point2D} (hq : q ∈ openSegment ℝ u.1 v.1)
    {x : P} (hx : x.1 ∈ segment ℝ q u.1) : x = u := by
  by_contra hxu
  rw [openSegment_eq_image] at hq
  obtain ⟨w, ⟨hw0, hw1⟩, hw⟩ := hq; dsimp only at hw
  rw [segment_eq_image] at hx
  obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := hx; dsimp only at hl
  have hx_col : orient2d u.1 v.1 x.1 = 0 := by
    rw [← hl, ← hw]
    have : (1 - l) • ((1 - w) • u.1 + w • v.1) + l • u.1 =
        (1 - (1 - l) * w) • u.1 + ((1 - l) * w) • v.1 := by
      apply point2D_ext <;>
        (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
          ring)
    rw [this, orient2d_affine_right _ _ _ _ _ _ (by ring)]; simp
  have hxv : x ≠ v := by
    intro hxv; subst x
    have h0 := congrArg (fun z : Point2D ↦ z 0) hl
    have h1 := congrArg (fun z : Point2D ↦ z 1) hl
    have hw0' := congrArg (fun z : Point2D ↦ z 0) hw
    have hw1' := congrArg (fun z : Point2D ↦ z 1) hw
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h0 h1 hw0' hw1'
    have hpos : 0 < 1 - (1 - l) * w := by nlinarith
    have hx0 : u.1 0 = v.1 0 := by
      have : (1 - (1 - l) * w) * (u.1 0 - v.1 0) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp this).resolve_left hpos.ne']
    have hx1 : u.1 1 = v.1 1 := by
      have : (1 - (1 - l) * w) * (u.1 1 - v.1 1) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp this).resolve_left hpos.ne']
    exact huv (Subtype.ext (point2D_ext hx0 hx1))
  exact inGeneralPosition_iff_orient2d.mp hP u.1 u.2 v.1 v.2 x.1 x.2
    (fun h ↦ huv (Subtype.ext h)) (fun h ↦ hxu (Subtype.ext h.symm))
    (fun h ↦ hxv (Subtype.ext h.symm)) hx_col

/-- If `q ∈ openSegment ℝ u v`, then `openSegment ℝ q u ⊆ edgeOpenSegment (liftEdge s(u, v))`. -/
private theorem openSegment_sub_edge_of_mem {P : Finset Point2D} {u v : P} {q : Point2D}
    (hq : q ∈ openSegment ℝ u.1 v.1) :
    openSegment ℝ q u.1 ⊆ edgeOpenSegment (liftEdge s(u, v)) := by
  rw [liftEdge_mk, edgeOpenSegment_mk]
  rw [openSegment_eq_image] at hq
  obtain ⟨w, ⟨hw0, hw1⟩, hw⟩ := hq; dsimp only at hw
  intro x hx; rw [openSegment_eq_image] at hx ⊢
  obtain ⟨l, ⟨hl0, hl1⟩, rfl⟩ := hx; dsimp only
  refine ⟨(1 - l) * w, ⟨mul_pos (by linarith) hw0, by nlinarith⟩, ?_⟩
  dsimp only; rw [← hw]
  apply point2D_ext <;>
    (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- If a segment `r s` crosses side `a u` of a non-degenerate triangle `△a p u` at `q`, with `r`
on the `p`-side of line `a u`, `r ∉ openTriangle a p u`, `r ∉ segment a p ∪ segment p u`, and
`p ∉ openSegment r s`, then `openSegment r s` must intersect either `openSegment a p` or
`openSegment p u`. -/
private theorem segCross_triangle_exit_any {a p u r s : Point2D}
    (hne : orient2d a p u ≠ 0)
    (hcr : SegCross r s a u)
    (hr_side : orient2d a u r * orient2d a u p > 0)
    (hr_out : r ∉ openTriangle a p u)
    (hr_not_ap : r ∉ segment ℝ a p)
    (hr_not_pu : r ∉ segment ℝ p u)
    (hp_not_rs : p ∉ openSegment ℝ r s) :
    (openSegment ℝ r s ∩ openSegment ℝ a p).Nonempty ∨
      (openSegment ℝ r s ∩ openSegment ℝ p u).Nonempty := by
  have hr_not_hull : r ∉ convexHull ℝ ({a, p, u} : Set Point2D) := by
    intro hmem
    rw [mem_convexHull_triple_iff hne] at hmem
    obtain ⟨hsum, hcomb⟩ := barycentric_coords (x := r) hne
    set α := orient2d r p u / orient2d a p u
    set β := orient2d a r u / orient2d a p u
    set γ := orient2d a p r / orient2d a p u
    have hβ_ne : β ≠ 0 := by
      have : orient2d a r u ≠ 0 := by
        rw [orient2d_swap_right]
        intro hz
        have : orient2d a u r = 0 := by linarith
        simp [this] at hr_side
      exact div_ne_zero this hne
    have hβ_pos : 0 < β := lt_of_le_of_ne hmem.2.1 hβ_ne.symm
    rcases eq_or_lt_of_le hmem.1 with hα0 | hα_pos
    · apply hr_not_pu
      rw [segment_eq_image]
      refine ⟨γ, ⟨hmem.2.2, by linarith⟩, ?_⟩
      dsimp only
      have hβ_eq : β = 1 - γ := by linarith
      rw [← hcomb, ← hα0, hβ_eq]; apply point2D_ext <;>
        (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
          ring)
    · rcases eq_or_lt_of_le hmem.2.2 with hγ0 | hγ_pos
      · apply hr_not_ap
        rw [segment_eq_image]
        refine ⟨β, ⟨hmem.2.1, by linarith⟩, ?_⟩
        dsimp only
        have hα_eq : α = 1 - β := by linarith
        rw [← hcomb, ← hγ0, hα_eq]; apply point2D_ext <;>
          (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
            ring)
      · exact hr_out (mem_openTriangle_iff.mpr ⟨α, β, γ, hα_pos, hβ_pos, hγ_pos, hsum, hcomb⟩)
  by_cases hrsp : orient2d r s p = 0
  · -- `p` lies on line `r s`; since `q ∈ openSegment r s ∩ openSegment a u` and `r, p` are on the
    -- same side of `a u` with `r ∉ conv{a, p, u}`, `p` lies in `openSegment r s`, contradiction!
    exfalso
    apply hp_not_rs
    obtain ⟨q, hq1, hq2⟩ := hcr.openSegment_inter_nonempty
    rw [openSegment_eq_image] at hq1 hq2
    obtain ⟨w, ⟨hw0, hw1⟩, rfl⟩ := hq1
    obtain ⟨t, ⟨ht0, ht1⟩, hqt⟩ := hq2
    dsimp only at hqt
    have hq_au : orient2d a u ((1 - w) • r + w • s) = 0 := by
      rw [← hqt, orient2d_affine_right _ _ _ _ _ _ (by ring)]; simp
    have hlin : (1 - w) * orient2d a u r + w * orient2d a u s = 0 := by
      rw [orient2d_affine_right _ _ _ _ _ _ (by ring)] at hq_au; exact hq_au
    have hcol := (orient2d_eq_zero_iff_collinear r s p).mp hrsp
    have hrs : r ≠ s := hcr.ne_ab
    have hex_lam : ∃ lam : ℝ, p = (1 - lam) • r + lam • s := by
      rw [collinear_iff_of_mem (Set.mem_insert r _)] at hcol
      rcases hcol with ⟨v, hv⟩
      obtain ⟨c1, hc1⟩ := hv s (by simp)
      obtain ⟨c2, hc2⟩ := hv p (by simp)
      have hc1_ne : c1 ≠ 0 := by
        intro h; rw [h] at hc1; simp at hc1; exact hrs hc1.symm
      refine ⟨c2 / c1, ?_⟩
      apply point2D_ext
      · have hs0 := congrArg (fun z : Point2D ↦ z 0) hc1
        have hp0 := congrArg (fun z : Point2D ↦ z 0) hc2
        simp only [vadd_eq_add, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hs0 hp0 ⊢
        rw [hp0, hs0]; field_simp [hc1_ne]; ring
      · have hs1 := congrArg (fun z : Point2D ↦ z 1) hc1
        have hp1 := congrArg (fun z : Point2D ↦ z 1) hc2
        simp only [vadd_eq_add, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hs1 hp1 ⊢
        rw [hp1, hs1]; field_simp [hc1_ne]; ring
    obtain ⟨lam, hlam⟩ := hex_lam
    have hp_au : orient2d a u p = (1 - lam) * orient2d a u r + lam * orient2d a u s := by
      rw [hlam, orient2d_affine_right _ _ _ _ _ _ (by ring)]
    have hlam_lt_w : lam < w := by
      have hsub : orient2d a u p = (w - lam) / w * orient2d a u r := by
        rw [hp_au]; field_simp [hw0.ne']; linear_combination lam * hlin
      rw [hsub] at hr_side
      have hsq : 0 < orient2d a u r ^ 2 := sq_pos_of_ne_zero fun h ↦ by simp [h] at hr_side
      have hdiv : 0 < (w - lam) / w := by nlinarith
      rw [div_pos_iff_of_pos_right hw0] at hdiv
      linarith
    have hlam_pos : 0 < lam := by
      by_contra hle; push Not at hle
      apply hr_not_hull
      -- `r` is a convex combination of `p` and `q = (1 - t) a + t u`!
      let θ := -lam / (w - lam)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hr_comb : r = (1 - θ) • p + θ • ((1 - t) • a + t • u) := by
        rw [hqt, hlam]
        apply point2D_ext
        · simp only [θ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          field_simp [show w - lam ≠ 0 by linarith]; ring
        · simp only [θ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          field_simp [show w - lam ≠ 0 by linarith]; ring
      rw [_root_.convexHull_eq]
      refine ⟨Fin 3, Finset.univ, ![θ * (1 - t), 1 - θ, θ * t], ![a, p, u], ?_, ?_, ?_, ?_⟩
      · intro i _; fin_cases i
        · exact mul_nonneg hθ0 (by linarith)
        · dsimp; linarith
        · exact mul_nonneg hθ0 ht0.le
      · simp [Fin.sum_univ_three]; ring
      · intro i _; fin_cases i <;> simp
      · rw [Finset.univ.centerMass_eq_of_sum_1 ![a, p, u] (by simp [Fin.sum_univ_three]; ring)]
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [hr_comb]
        apply point2D_ext <;>
          (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
            ring)
    rw [openSegment_eq_image]
    exact ⟨lam, ⟨hlam_pos, by linarith⟩, hlam.symm⟩
  · rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hpos' : 0 < orient2d u p a := by rw [orient2d_swap_right, orient2d_cyclic]; linarith
      have hr_side' : orient2d u a r < 0 := by
        have hp_neg : orient2d a u p > 0 := by rw [orient2d_swap_right]; linarith
        have hr_pos : orient2d a u r > 0 := by nlinarith
        rw [orient2d_swap_left]; linarith
      have hcr' : SegCross r s u a := segCross_swap_right.mpr hcr
      have hnot' : r ∉ convexHull ℝ ({u, p, a} : Set Point2D) := by
        intro h; apply hr_not_hull; convert h using 2; ext x; simp; tauto
      rcases segCross_triangle_exit hpos' hr_side' hcr' hnot' hrsp with h1 | h2
      · right; simpa [openSegment_symm] using h1.openSegment_inter_nonempty
      · left; simpa [openSegment_symm] using h2.openSegment_inter_nonempty
    · have hr_side' : orient2d a u r < 0 := by
        have hp_neg : orient2d a u p < 0 := by rw [orient2d_swap_right]; linarith
        nlinarith
      rcases segCross_triangle_exit hpos hr_side' hcr hr_not_hull hrsp with h1 | h2
      · left; exact h1.openSegment_inter_nonempty
      · right; exact h2.openSegment_inter_nonempty

/-- Core strong-induction lemma: inside a wedge `△a p u` whose two sides `a p` and `p u` are not
crossed by any edge of `T` (with `p` and `openSegment p u` lying on a single edge `e_pu ∈ T`
incident to `u` or avoiding all `T`-edges), there exists a vertex `w` in `openTriangle a p u ∪ {u}`
adjacent to `a` in `T`. -/
private theorem exists_adj_in_wedge {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) (a : P) :
    ∀ (k : ℕ) (u : P) (p : Point2D),
      (@Finset.filter P (fun x : P ↦ x.1 ∈ openTriangle a.1 p u.1)
        (Classical.decPred _) Finset.univ).card ≤ k →
      orient2d a.1 p u.1 ≠ 0 →
      (∀ x : P, x.1 ∈ segment ℝ a.1 p → x = a) →
      (∀ x : P, x.1 ∈ segment ℝ p u.1 → x = u) →
      (∀ e ∈ T.edgeFinset, Disjoint (edgeOpenSegment (liftEdge e)) (openSegment ℝ a.1 p)) →
      (∀ e ∈ T.edgeFinset, PEdgeCross s(a, u) e →
        Disjoint (edgeOpenSegment (liftEdge e)) (openSegment ℝ p u.1) ∧
          p ∉ edgeOpenSegment (liftEdge e)) →
      ∃ w : P, (w = u ∨ w.1 ∈ openTriangle a.1 p u.1) ∧ s(a, w) ∈ T.edgeFinset := by
  classical
  intro k
  induction k with
  | zero =>
    intro u p hcard hne hap_pts hpu_pts hap_disj hpu_disj
    by_cases hauT : s(a, u) ∈ T.edgeFinset
    · exact ⟨u, Or.inl rfl, hauT⟩
    · exfalso
      have hau : a ≠ u := fun h ↦ by subst h; simp at hne
      obtain ⟨r, s, hrsT, hcr, _⟩ := exists_closest_crossing_edge hP T hau hauT
      have hcr_pe : PEdgeCross s(a, u) s(r, s) := pEdgeCross_mk_iff.mpr hcr
      obtain ⟨hdisj_pu, hp_not_rs⟩ := hpu_disj s(r, s) hrsT hcr_pe
      have hdisj_ap := hap_disj s(r, s) hrsT
      have hprod := (segCross_iff.mp hcr).1
      have hchoose : ∃ r' s' : P, s(r', s') = s(r, s) ∧
          orient2d a.1 u.1 r'.1 * orient2d a.1 u.1 p > 0 := by
        have hp0 : orient2d a.1 u.1 p ≠ 0 := by rw [orient2d_swap_right]; exact neg_ne_zero.mpr hne
        rcases lt_or_gt_of_ne (show orient2d a.1 u.1 r.1 ≠ 0 by intro h; simp [h] at hprod) with
            hr | hr
        · rcases lt_or_gt_of_ne hp0 with hp | hp
          · exact ⟨r, s, rfl, by nlinarith⟩
          · exact ⟨s, r, Sym2.eq_swap, by nlinarith⟩
        · rcases lt_or_gt_of_ne hp0 with hp | hp
          · exact ⟨s, r, Sym2.eq_swap, by nlinarith⟩
          · exact ⟨r, s, rfl, by nlinarith⟩
      obtain ⟨r', s', heq_rs, hr'_side⟩ := hchoose
      have hrs'T : s(r', s') ∈ T.edgeFinset := heq_rs ▸ hrsT
      have hcr' : SegCross r'.1 s'.1 a.1 u.1 :=
        segCross_symm (pEdgeCross_mk_iff.mp (heq_rs ▸ hcr_pe))
      have hr'_out : r'.1 ∉ openTriangle a.1 p u.1 := by
        intro hmem
        have hpos : 0 < (Finset.univ.filter fun x : P ↦ x.1 ∈ openTriangle a.1 p u.1).card :=
          Finset.card_pos.mpr ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
        omega
      have hr'_not_ap : r'.1 ∉ segment ℝ a.1 p := fun h ↦
        hcr'.ne_ac (congrArg Subtype.val (hap_pts r' h))
      have hr'_not_pu : r'.1 ∉ segment ℝ p u.1 := fun h ↦
        hcr'.ne_ad (congrArg Subtype.val (hpu_pts r' h))
      have hp_not_rs' : p ∉ openSegment ℝ r'.1 s'.1 := by
        have : edgeOpenSegment (liftEdge s(r', s')) = openSegment ℝ r'.1 s'.1 := by
          simp [liftEdge_mk, edgeOpenSegment_mk]
        rw [← this, heq_rs]; exact hp_not_rs
      rcases segCross_triangle_exit_any hne hcr' hr'_side hr'_out hr'_not_ap hr'_not_pu
          hp_not_rs' with ⟨x, hx1, hx2⟩ | ⟨x, hx1, hx2⟩
      · have hxe : x ∈ edgeOpenSegment (liftEdge s(r, s)) := by
          rw [← heq_rs, liftEdge_mk, edgeOpenSegment_mk]; exact hx1
        exact Set.disjoint_left.mp hdisj_ap hxe hx2
      · have hxe : x ∈ edgeOpenSegment (liftEdge s(r, s)) := by
          rw [← heq_rs, liftEdge_mk, edgeOpenSegment_mk]; exact hx1
        exact Set.disjoint_left.mp hdisj_pu hxe hx2
  | succ k ih =>
    intro u p hcard hne hap_pts hpu_pts hap_disj hpu_disj
    by_cases hauT : s(a, u) ∈ T.edgeFinset
    · exact ⟨u, Or.inl rfl, hauT⟩
    · have hau : a ≠ u := fun h ↦ by subst h; simp at hne
      obtain ⟨r, s, hrsT, hcr, hclosest⟩ := exists_closest_crossing_edge hP T hau hauT
      have hcr_pe : PEdgeCross s(a, u) s(r, s) := pEdgeCross_mk_iff.mpr hcr
      obtain ⟨hdisj_pu, hp_not_rs⟩ := hpu_disj s(r, s) hrsT hcr_pe
      have hdisj_ap := hap_disj s(r, s) hrsT
      have hprod := (segCross_iff.mp hcr).1
      have hchoose : ∃ r' s' : P, s(r', s') = s(r, s) ∧
          orient2d a.1 u.1 r'.1 * orient2d a.1 u.1 p > 0 := by
        have hp0 : orient2d a.1 u.1 p ≠ 0 := by rw [orient2d_swap_right]; exact neg_ne_zero.mpr hne
        rcases lt_or_gt_of_ne (show orient2d a.1 u.1 r.1 ≠ 0 by intro h; simp [h] at hprod) with
            hr | hr
        · rcases lt_or_gt_of_ne hp0 with hp | hp
          · exact ⟨r, s, rfl, by nlinarith⟩
          · exact ⟨s, r, Sym2.eq_swap, by nlinarith⟩
        · rcases lt_or_gt_of_ne hp0 with hp | hp
          · exact ⟨s, r, Sym2.eq_swap, by nlinarith⟩
          · exact ⟨r, s, rfl, by nlinarith⟩
      obtain ⟨r', s', heq_rs, hr'_side⟩ := hchoose
      have hrs'T : s(r', s') ∈ T.edgeFinset := heq_rs ▸ hrsT
      have hcr' : SegCross a.1 u.1 r'.1 s'.1 := pEdgeCross_mk_iff.mp (heq_rs ▸ hcr_pe)
      -- Show `r'.1 ∈ openTriangle a.1 p u.1`!
      have hr'_in : r'.1 ∈ openTriangle a.1 p u.1 := by
        by_contra hr'_out
        have hr'_not_ap : r'.1 ∉ segment ℝ a.1 p := fun h ↦
          hcr'.ne_ac (congrArg Subtype.val (hap_pts r' h)).symm
        have hr'_not_pu : r'.1 ∉ segment ℝ p u.1 := fun h ↦
          hcr'.ne_bc (congrArg Subtype.val (hpu_pts r' h)).symm
        have hp_not_rs' : p ∉ openSegment ℝ r'.1 s'.1 := by
          have : edgeOpenSegment (liftEdge s(r', s')) = openSegment ℝ r'.1 s'.1 := by
            simp [liftEdge_mk, edgeOpenSegment_mk]
          rw [← this, heq_rs]; exact hp_not_rs
        rcases segCross_triangle_exit_any hne (segCross_symm hcr') hr'_side hr'_out hr'_not_ap
            hr'_not_pu hp_not_rs' with ⟨x, hx1, hx2⟩ | ⟨x, hx1, hx2⟩
        · have hxe : x ∈ edgeOpenSegment (liftEdge s(r, s)) := by
            rw [← heq_rs, liftEdge_mk, edgeOpenSegment_mk]; exact hx1
          exact Set.disjoint_left.mp hdisj_ap hxe hx2
        · have hxe : x ∈ edgeOpenSegment (liftEdge s(r, s)) := by
            rw [← heq_rs, liftEdge_mk, edgeOpenSegment_mk]; exact hx1
          exact Set.disjoint_left.mp hdisj_pu hxe hx2
      -- Apply the induction hypothesis to `(a, q, r')` where `q` is the intersection on `a u`!
      set t := crossParam a.1 u.1 r'.1 s'.1
      have ht_eq : t = crossParam a.1 u.1 r.1 s.1 := by
        rcases Sym2.eq_iff.mp heq_rs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact crossParam_symm _ _ _ _
      set q := (1 - t) • a.1 + t • u.1
      obtain ⟨ht0, ht1, hq_rs'⟩ := crossParam_spec hcr'
      have hsub_tri : openTriangle a.1 q r'.1 ⊆ openTriangle a.1 p u.1 := by
        intro x hx
        rcases mem_openTriangle_iff.mp hx with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        rcases mem_openTriangle_iff.mp hr'_in with ⟨α₀, β₀, γ₀, hα₀, hβ₀, hγ₀, hsum₀, hr'_eq⟩
        refine mem_openTriangle_iff.mpr ⟨α + β * (1 - t) + γ * α₀, γ * β₀, β * t + γ * γ₀,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        rw [← hr'_eq]
        apply point2D_ext <;>
          (simp only [q, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]; ring)
      have hne_aqr : orient2d a.1 q r'.1 ≠ 0 := by
        have : orient2d a.1 q r'.1 = t * orient2d a.1 u.1 r'.1 := by
          rw [orient2d_swap_right]
          dsimp only [q]
          rw [orient2d_affine_right _ _ _ _ _ _ (by ring), orient2d_self_outer, mul_zero, zero_add,
            orient2d_swap_right]; ring
        rw [this]
        have hr0 : orient2d a.1 u.1 r'.1 ≠ 0 := fun h ↦ by simp [h] at hr'_side
        exact mul_ne_zero ht0.ne' hr0
      have hr'_not_in_sub : r'.1 ∉ openTriangle a.1 q r'.1 := by
        intro hmem
        rcases mem_openTriangle_iff.mp hmem with ⟨α, β, γ, hα, hβ, hγ, hsum, heq⟩
        have hval : orient2d a.1 q (α • a.1 + β • q + γ • r'.1) = γ * orient2d a.1 q r'.1 := by
          have : α = 1 - β - γ := by linarith
          rw [this, orient2d_eq_det, orient2d_eq_det]
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [heq] at hval
        have : (1 - γ) * orient2d a.1 q r'.1 = 0 := by rw [sub_mul, one_mul]; linarith
        exact (mul_eq_zero.mp this).elim (fun h ↦ by linarith) hne_aqr
      have hcard_lt : (Finset.univ.filter fun x : P ↦ x.1 ∈ openTriangle a.1 q r'.1).card <
          (Finset.univ.filter fun x : P ↦ x.1 ∈ openTriangle a.1 p u.1).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (fun x hx ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_tri (Finset.mem_filter.mp hx).2⟩)]
        exact ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'_in⟩,
          fun h ↦ hr'_not_in_sub (Finset.mem_filter.mp h).2⟩
      have haq_pts : ∀ x : P, x.1 ∈ segment ℝ a.1 q → x = a := fun _ hx ↦
        seg_pts_of_param hP hau ht0 ht1 hx
      have hqr'_pts : ∀ x : P, x.1 ∈ segment ℝ q r'.1 → x = r' := fun _ hx ↦
        seg_pts_of_openSegment hP (fun h ↦ hcr'.ne_cd (congrArg Subtype.val h)) hq_rs' hx
      have hqr'_sub : openSegment ℝ q r'.1 ⊆ edgeOpenSegment (liftEdge s(r', s')) :=
        openSegment_sub_edge_of_mem hq_rs'
      have haq_disj : ∀ e ∈ T.edgeFinset,
          Disjoint (edgeOpenSegment (liftEdge e)) (openSegment ℝ a.1 q) := by
        intro e he
        simpa [q, ht_eq] using hclosest e he
      have hqr'_disj : ∀ e ∈ T.edgeFinset, PEdgeCross s(a, r') e →
          Disjoint (edgeOpenSegment (liftEdge e)) (openSegment ℝ q r'.1) ∧
            q ∉ edgeOpenSegment (liftEdge e) := by
        intro e he hcre
        have hne_e : e ≠ s(r', s') := by
          intro h; rw [h] at hcre
          exact (pEdgeCross_mk_iff.mp hcre).ne_bc rfl
        have hdisj_e := triangulation_disjoint_openSegment hP T he hrs'T hne_e
        refine ⟨hdisj_e.mono_right hqr'_sub, ?_⟩
        have hq_mem : q ∈ edgeOpenSegment (liftEdge s(r', s')) := by
          rw [liftEdge_mk, edgeOpenSegment_mk]; exact hq_rs'
        exact fun hq_e ↦ Set.disjoint_left.mp hdisj_e hq_e hq_mem
      obtain ⟨w, hw_loc, hwT⟩ :=
        ih r' q (by omega) hne_aqr haq_pts hqr'_pts haq_disj hqr'_disj
      refine ⟨w, Or.inr ?_, hwT⟩
      rcases hw_loc with rfl | hw_in
      · exact hr'_in
      · exact hsub_tri hw_in

/-- If `s(a, c) ∈ T` and there is at least one point of `P` on the `0 < orient2d a _ c` side,
then `a` has at least one neighbor `w` in `T` on that side. -/
private theorem exists_adj_on_side {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) {a c : P} (hside : ∃ b₀ : P, 0 < orient2d a.1 b₀.1 c.1) :
    ∃ w : P, 0 < orient2d a.1 w.1 c.1 ∧ s(a, w) ∈ T.edgeFinset := by
  classical
  obtain ⟨b₀, hb₀⟩ := hside
  by_cases hab₀ : s(a, b₀) ∈ T.edgeFinset
  · exact ⟨b₀, hb₀, hab₀⟩
  · have hab_ne : a ≠ b₀ := fun h ↦ by subst h; simp at hb₀
    obtain ⟨r, s, hrsT, hcr, hclosest⟩ := exists_closest_crossing_edge hP T hab_ne hab₀
    set t := crossParam a.1 b₀.1 r.1 s.1
    set p := (1 - t) • a.1 + t • b₀.1
    obtain ⟨ht0, ht1, hp_rs⟩ := crossParam_spec hcr
    have hp_side : 0 < orient2d a.1 p c.1 := by
      have : orient2d a.1 p c.1 = t * orient2d a.1 b₀.1 c.1 := by
        rw [orient2d_swap_right]
        dsimp only [p]
        rw [orient2d_affine_right _ _ _ _ _ _ (by ring), orient2d_self_outer, mul_zero, zero_add,
          orient2d_swap_right]; ring
      rw [this]; exact mul_pos ht0 hb₀
    have hchoose : ∃ u v : P, s(u, v) = s(r, s) ∧ 0 < orient2d a.1 u.1 c.1 := by
      rw [openSegment_eq_image] at hp_rs
      obtain ⟨w, ⟨hw0, hw1⟩, hw⟩ := hp_rs
      dsimp only at hw
      have hlin : (1 - w) * orient2d a.1 r.1 c.1 + w * orient2d a.1 s.1 c.1 =
          orient2d a.1 p c.1 := by
        symm; dsimp only [p]
        rw [← hw, orient2d_swap_right, orient2d_affine_right _ _ _ _ _ _ (by ring),
          orient2d_swap_right a.1 r.1 c.1, orient2d_swap_right a.1 s.1 c.1]; ring
      by_cases hrp : 0 < orient2d a.1 r.1 c.1
      · exact ⟨r, s, rfl, hrp⟩
      · exact ⟨s, r, Sym2.eq_swap, by nlinarith⟩
    obtain ⟨u, v, huv_eq, hu_side⟩ := hchoose
    have huvT : s(u, v) ∈ T.edgeFinset := huv_eq ▸ hrsT
    have hcr' : SegCross a.1 b₀.1 u.1 v.1 :=
      pEdgeCross_mk_iff.mp (huv_eq ▸ pEdgeCross_mk_iff.mpr hcr)
    have hp_uv : p ∈ openSegment ℝ u.1 v.1 := by
      rcases Sym2.eq_iff.mp huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp_rs
      · simpa [openSegment_symm] using hp_rs
    have hne_apu : orient2d a.1 p u.1 ≠ 0 := by
      have h1 : orient2d a.1 p u.1 = t * orient2d a.1 b₀.1 u.1 := by
        rw [orient2d_swap_right]
        dsimp only [p]
        rw [orient2d_affine_right _ _ _ _ _ _ (by ring), orient2d_self_outer, mul_zero, zero_add,
          orient2d_swap_right]; ring
      rw [h1]
      have hmul := (segCross_iff.mp hcr').1
      exact mul_ne_zero ht0.ne' (fun h ↦ by simp [h] at hmul)
    have hap_pts : ∀ x : P, x.1 ∈ segment ℝ a.1 p → x = a := fun _ hx ↦
      seg_pts_of_param hP hab_ne ht0 ht1 hx
    have hpu_pts : ∀ x : P, x.1 ∈ segment ℝ p u.1 → x = u := fun _ hx ↦
      seg_pts_of_openSegment hP (fun h ↦ hcr'.ne_cd (congrArg Subtype.val h)) hp_uv hx
    have hpu_sub : openSegment ℝ p u.1 ⊆ edgeOpenSegment (liftEdge s(u, v)) :=
      openSegment_sub_edge_of_mem hp_uv
    have hpu_disj : ∀ e ∈ T.edgeFinset, PEdgeCross s(a, u) e →
        Disjoint (edgeOpenSegment (liftEdge e)) (openSegment ℝ p u.1) ∧
          p ∉ edgeOpenSegment (liftEdge e) := by
      intro e he hcre
      have hne_e : e ≠ s(u, v) := by
        intro h; rw [h] at hcre; exact (pEdgeCross_mk_iff.mp hcre).ne_bc rfl
      have hdisj_e := triangulation_disjoint_openSegment hP T he huvT hne_e
      refine ⟨hdisj_e.mono_right hpu_sub, ?_⟩
      have hp_mem : p ∈ edgeOpenSegment (liftEdge s(u, v)) := by
        rw [liftEdge_mk, edgeOpenSegment_mk]; exact hp_uv
      exact fun hp_e ↦ Set.disjoint_left.mp hdisj_e hp_e hp_mem
    obtain ⟨w, hw_loc, hwT⟩ := exists_adj_in_wedge hP T a _ u p le_rfl hne_apu hap_pts hpu_pts
      hclosest hpu_disj
    refine ⟨w, ?_, hwT⟩
    rcases hw_loc with rfl | hw_open
    · exact hu_side
    · rcases mem_openTriangle_iff.mp hw_open with ⟨α, β, γ, hα, hβ, hγ, hsum, hw_eq⟩
      rw [← hw_eq]
      have hval : orient2d a.1 (α • a.1 + β • p + γ • u.1) c.1 =
          β * orient2d a.1 p c.1 + γ * orient2d a.1 u.1 c.1 := by
        have : α = 1 - β - γ := by linarith
        rw [this, orient2d_eq_det, orient2d_eq_det, orient2d_eq_det]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hval]
      exact add_pos (mul_pos hβ hp_side) (mul_pos hγ hu_side)

/-- **Existence of an empty facial triangle on each nonempty side of an edge of `T`**:
if `s(a, c) ∈ T.edgeFinset` and there is at least one point of `P` with `0 < orient2d a b₀ c`,
then there exists `b : P` such that `0 < orient2d a b c`, `s(a, b) ∈ T.edgeFinset`,
`s(b, c) ∈ T.edgeFinset`, and `IsEmptyTriangle P {a, b, c}`. -/
theorem exists_facialTriangle_on_side {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) {a c : P} (hacT : s(a, c) ∈ T.edgeFinset)
    (hside : ∃ b₀ : P, 0 < orient2d a.1 b₀.1 c.1) :
    ∃ b : P, 0 < orient2d a.1 b.1 c.1 ∧
      s(a, b) ∈ T.edgeFinset ∧ s(b, c) ∈ T.edgeFinset ∧
      IsEmptyTriangle P {a, b, c} := by
  classical
  let Na : Finset P := Finset.univ.filter fun x : P ↦
    0 < orient2d a.1 x.1 c.1 ∧ s(a, x) ∈ T.edgeFinset
  have hNa : Na.Nonempty := by
    obtain ⟨w, hw1, hw2⟩ := exists_adj_on_side hP T hside
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, hw2⟩⟩
  let cotScore : P → ℝ := fun x ↦
    ((x.1 0 - a.1 0) * (c.1 0 - a.1 0) + (x.1 1 - a.1 1) * (c.1 1 - a.1 1)) /
      orient2d a.1 x.1 c.1
  obtain ⟨b, hbNa, hmax⟩ := Na.exists_max_image cotScore hNa
  rcases (Finset.mem_filter.mp hbNa).2 with ⟨hpos_b, habT⟩
  have hcot_lt : ∀ x : P, 0 < orient2d a.1 x.1 c.1 → 0 < orient2d a.1 b.1 x.1 →
      cotScore b < cotScore x := by
    intro x hxpos habx
    have hac_ne : a.1 ≠ c.1 := fun h ↦ by
      have : a = c := Subtype.ext h; subst this; simp at hpos_b
    have hnorm : 0 < (c.1 0 - a.1 0) ^ 2 + (c.1 1 - a.1 1) ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : c.1 0 - a.1 0 = 0 := by
        nlinarith [sq_nonneg (c.1 0 - a.1 0), sq_nonneg (c.1 1 - a.1 1)]
      have h1 : c.1 1 - a.1 1 = 0 := by
        nlinarith [sq_nonneg (c.1 0 - a.1 0), sq_nonneg (c.1 1 - a.1 1)]
      exact hac_ne (point2D_ext (by linarith) (by linarith))
    have hnum : ((x.1 0 - a.1 0) * (c.1 0 - a.1 0) + (x.1 1 - a.1 1) * (c.1 1 - a.1 1)) *
        orient2d a.1 b.1 c.1 -
        ((b.1 0 - a.1 0) * (c.1 0 - a.1 0) + (b.1 1 - a.1 1) * (c.1 1 - a.1 1)) *
        orient2d a.1 x.1 c.1 =
        ((c.1 0 - a.1 0) ^ 2 + (c.1 1 - a.1 1) ^ 2) * orient2d a.1 b.1 x.1 := by
      rw [orient2d_eq_det, orient2d_eq_det, orient2d_eq_det]; ring
    simp only [cotScore]
    rw [div_lt_div_iff₀ hpos_b hxpos]
    nlinarith
  have hno_Na_in : ∀ x ∈ Na, x.1 ∉ openTriangle a.1 b.1 c.1 := by
    intro x hxNa hx_in
    have hx_o := (mem_openTriangle_iff_orient2d hpos_b).mp hx_in
    have hx_pos := (Finset.mem_filter.mp hxNa).2.1
    exact not_lt_of_ge (hmax x hxNa) (hcot_lt x hx_pos hx_o.1)
  -- Prove `openTriangle a.1 b.1 c.1` contains no point of `P`.
  have hempty_open : ∀ p ∈ P, p ∉ openTriangle a.1 b.1 c.1 := by
    intro p hp hp_in
    let x : P := ⟨p, hp⟩
    have hx_o := (mem_openTriangle_iff_orient2d hpos_b).mp hp_in
    have hx_side : 0 < orient2d a.1 x.1 c.1 := by
      rw [orient2d_swap_right]; have := orient2d_swap_left c.1 a.1 x.1; linarith [hx_o.2.2]
    by_cases haxT : s(a, x) ∈ T.edgeFinset
    · exact hno_Na_in x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_side, haxT⟩) hp_in
    · have hax_ne : a ≠ x := fun h ↦ by subst h; simp at hx_side
      obtain ⟨r, s, hrsT, hcr, hclosest⟩ := exists_closest_crossing_edge hP T hax_ne haxT
      set t := crossParam a.1 x.1 r.1 s.1
      set q := (1 - t) • a.1 + t • x.1
      obtain ⟨ht0, ht1, hq_rs⟩ := crossParam_spec hcr
      have hq_in : q ∈ openTriangle a.1 b.1 c.1 := by
        rcases mem_openTriangle_iff.mp hp_in with ⟨α, β, γ, hα, hβ, hγ, hsum, hx_eq⟩
        refine mem_openTriangle_iff.mpr ⟨1 - t + t * α, t * β, t * γ, by nlinarith,
          by positivity, by positivity, by nlinarith, ?_⟩
        dsimp only [q, x]; rw [← hx_eq]
        apply point2D_ext <;>
          (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]; ring)
      -- At least one endpoint of `s(r, s)` lies inside `openTriangle a.1 b.1 c.1`!
      have hex_in : ∃ u v : P, s(u, v) = s(r, s) ∧ u.1 ∈ openTriangle a.1 b.1 c.1 := by
        by_contra hnone; push Not at hnone
        have hr_out : r.1 ∉ openTriangle a.1 b.1 c.1 := hnone r s rfl
        have hs_out : s.1 ∉ openTriangle a.1 b.1 c.1 := hnone s r Sym2.eq_swap
        have hq_o := (mem_openTriangle_iff_orient2d hpos_b).mp hq_in
        -- Any ray from `q ∈ openTriangle a b c` to a point `z ∈ P \ openTriangle a b c` along
        -- an edge `s(r, s) ∈ T` must cross `b c` (it cannot cross `a b ∈ T` or `a c ∈ T`),
        -- so `orient2d b c z ≤ 0`!
        have hbc_le : ∀ z w : P, s(z, w) = s(r, s) → orient2d b.1 c.1 z.1 ≤ 0 := by
          intro z w hzw
          by_contra hz_pos; push Not at hz_pos
          have hz_out : z.1 ∉ openTriangle a.1 b.1 c.1 := hnone z w hzw
          -- If `orient2d b c z > 0`, then since `z ∉ openTriangle a b c`, either
          -- `orient2d a b z ≤ 0` or `orient2d c a z ≤ 0`.
          have hab_or_ca : orient2d a.1 b.1 z.1 ≤ 0 ∨ orient2d c.1 a.1 z.1 ≤ 0 := by
            by_contra hc; push Not at hc
            exact hz_out ((mem_openTriangle_iff_orient2d hpos_b).mpr ⟨hc.1, hz_pos, hc.2⟩)
          have hzwT : s(z, w) ∈ T.edgeFinset := hzw ▸ hrsT
          have hq_zw : q ∈ openSegment ℝ z.1 w.1 := by
            rcases Sym2.eq_iff.mp hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hq_rs
            · simpa [openSegment_symm] using hq_rs
          have hne_ab : s(z, w) ≠ s(a, b) := fun h ↦ by
            have hmem : q ∈ edgeOpenSegment (liftEdge s(a, b)) := by
              rw [← h, liftEdge_mk, edgeOpenSegment_mk]; exact hq_zw
            rw [liftEdge_mk, edgeOpenSegment_mk, openSegment_eq_image] at hmem
            obtain ⟨l, -, hl⟩ := hmem; dsimp only at hl
            have : orient2d a.1 b.1 q = 0 := by
              rw [← hl, orient2d_affine_right _ _ _ _ _ _ (by ring)]; simp
            linarith [hq_o.1]
          have hne_ca : s(z, w) ≠ s(a, c) := fun h ↦ by
            have hmem : q ∈ edgeOpenSegment (liftEdge s(a, c)) := by
              rw [← h, liftEdge_mk, edgeOpenSegment_mk]; exact hq_zw
            rw [liftEdge_mk, edgeOpenSegment_mk, openSegment_eq_image] at hmem
            obtain ⟨l, -, hl⟩ := hmem; dsimp only at hl
            have : orient2d c.1 a.1 q = 0 := by
              rw [← hl, orient2d_swap_left, orient2d_affine_right _ _ _ _ _ _ (by ring)]; simp
            linarith [hq_o.2.2]
          rcases hab_or_ca with hz_ab | hz_ca
          · -- `orient2d a b q > 0` and `orient2d a b z ≤ 0`, so `q → z` meets line `a b`!
            have hcr_zw : SegCross a.1 x.1 z.1 w.1 :=
              pEdgeCross_mk_iff.mp (hzw.symm ▸ pEdgeCross_mk_iff.mpr hcr)
            have hqz : z ≠ a ∧ z ≠ b := by
              constructor
              · intro h; exact hcr_zw.ne_ac (congrArg Subtype.val h).symm
              · intro h; rw [h] at hz_pos; simp at hz_pos
            have hz_ab_lt : orient2d a.1 b.1 z.1 < 0 := lt_of_le_of_ne hz_ab
              (inGeneralPosition_iff_orient2d.mp hP a.1 a.2 b.1 b.2 z.1 z.2
                (fun h ↦ by have := Subtype.ext h; subst this; simp at hpos_b)
                (fun h ↦ hqz.1 (Subtype.ext h.symm)) (fun h ↦ hqz.2 (Subtype.ext h.symm)))
            let μ := orient2d a.1 b.1 q / (orient2d a.1 b.1 q - orient2d a.1 b.1 z.1)
            have hμ0 : 0 < μ := div_pos hq_o.1 (by linarith)
            have hμ1 : μ < 1 := by rw [div_lt_one (by linarith)]; linarith
            let m := (1 - μ) • q + μ • z.1
            have hm_zw : m ∈ openSegment ℝ z.1 w.1 := by
              rw [openSegment_eq_image] at hq_zw ⊢
              obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := hq_zw; dsimp only at hl
              refine ⟨(1 - μ) * l, ⟨mul_pos (by linarith) hl0, by nlinarith⟩, ?_⟩
              dsimp only; dsimp only [m]; rw [← hl]
              apply point2D_ext <;>
                (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul]; ring)
            have hm_ab : orient2d a.1 b.1 m = 0 := by
              rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
              simp only [μ]; field_simp [show orient2d a.1 b.1 q - orient2d a.1 b.1 z.1 ≠ 0 by
                linarith]; ring
            have hm_bc : 0 < orient2d b.1 c.1 m := by
              rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
              exact add_pos (mul_pos (by linarith) hq_o.2.1) (mul_pos hμ0 hz_pos)
            by_cases hm_ca : 0 < orient2d c.1 a.1 m
            · -- `m ∈ openSegment a b`!
              obtain ⟨hsum_m, hcomb_m⟩ := barycentric_coords (x := m) hpos_b.ne'
              have hm_open_ab : m ∈ openSegment ℝ a.1 b.1 := by
                rw [openSegment_eq_image]
                refine ⟨orient2d a.1 m c.1 / orient2d a.1 b.1 c.1, ⟨?_, ?_⟩, ?_⟩
                · rw [← orient2d_cyclic]; exact div_pos hm_ca hpos_b
                · have h1 : orient2d m b.1 c.1 / orient2d a.1 b.1 c.1 > 0 := by
                    rw [orient2d_cyclic]; exact div_pos hm_bc hpos_b
                  have h3 : orient2d a.1 b.1 m / orient2d a.1 b.1 c.1 = 0 := by rw [hm_ab, zero_div]
                  linarith
                · dsimp only
                  have h3 : orient2d a.1 b.1 m / orient2d a.1 b.1 c.1 = 0 := by rw [hm_ab, zero_div]
                  have h1_eq : orient2d m b.1 c.1 / orient2d a.1 b.1 c.1 =
                      1 - orient2d a.1 m c.1 / orient2d a.1 b.1 c.1 := by linarith
                  conv_rhs => rw [← hcomb_m, h3, h1_eq]
                  apply point2D_ext <;>
                    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
                      smul_eq_mul, zero_mul, add_zero]
              exact Set.disjoint_left.mp (triangulation_disjoint_openSegment hP T hzwT habT hne_ab)
                (by simpa [liftEdge_mk, edgeOpenSegment_mk] using hm_zw)
                (by simpa [liftEdge_mk, edgeOpenSegment_mk] using hm_open_ab)
            · push Not at hm_ca
              -- `q → m` crosses `openSegment c a` at `m'`!
              let ν := orient2d c.1 a.1 q / (orient2d c.1 a.1 q - orient2d c.1 a.1 m)
              have hν0 : 0 < ν := div_pos hq_o.2.2 (by linarith)
              have hν1 : ν ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              let m' := (1 - ν) • q + ν • m
              have hm'_zw : m' ∈ openSegment ℝ z.1 w.1 := by
                rw [openSegment_eq_image] at hq_zw ⊢
                obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := hq_zw; dsimp only at hl
                have hνμ : ν * μ < 1 := by nlinarith [mul_lt_mul_of_pos_left hμ1 hν0]
                refine ⟨(1 - ν * μ) * l, ⟨mul_pos (by linarith) hl0, by nlinarith⟩, ?_⟩
                dsimp only; dsimp only [m', m]; rw [← hl]
                apply point2D_ext <;>
                  (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
                    smul_eq_mul]; ring)
              have hm'_ca : orient2d c.1 a.1 m' = 0 := by
                rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
                simp only [ν]; field_simp [show orient2d c.1 a.1 q - orient2d c.1 a.1 m ≠ 0 by
                  linarith]; ring
              have hm'_bc : 0 < orient2d b.1 c.1 m' := by
                rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
                exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hq_o.2.1.le)
                  (mul_pos hν0 hm_bc)
              have hm'_ab : 0 < orient2d a.1 b.1 m' := by
                rw [orient2d_affine_right _ _ _ _ _ _ (by ring), hm_ab, mul_zero, add_zero]
                have hν_lt : ν < 1 := by
                  by_contra hge; push Not at hge
                  have hν1' : ν = 1 := le_antisymm hν1 hge
                  have hm_ca0 : orient2d c.1 a.1 m = 0 := by
                    simp only [ν] at hν1'
                    rw [div_eq_one_iff_eq (by linarith)] at hν1'
                    linarith
                  -- `m` has `orient2d a b m = 0` and `orient2d c a m = 0`, so `m = a`,
                  -- putting `a ∈ openSegment z w`, impossible by general position.
                  obtain ⟨hsum_m, hcomb_m⟩ := barycentric_coords (x := m) hpos_b.ne'
                  have hβ0 : orient2d a.1 m c.1 / orient2d a.1 b.1 c.1 = 0 := by
                    rw [← orient2d_cyclic, hm_ca0, zero_div]
                  have hγ0 : orient2d a.1 b.1 m / orient2d a.1 b.1 c.1 = 0 := by
                    rw [hm_ab, zero_div]
                  have hα1 : orient2d m b.1 c.1 / orient2d a.1 b.1 c.1 = 1 := by linarith
                  have hma : m = a.1 := by
                    rw [← hcomb_m, hα1, hβ0, hγ0]; simp
                  rw [hma] at hm_zw
                  exact (inGeneralPosition_iff_orient2d.mp hP z.1 z.2 w.1 w.2 a.1 a.2
                    (fun h ↦ T.not_isDiag_of_mem hzwT (by simpa using Subtype.ext h))
                    (fun h ↦ hqz.1 (Subtype.ext h))
                    (fun h ↦ hcr_zw.ne_ad h.symm))
                    (by
                      rw [openSegment_eq_image] at hm_zw
                      obtain ⟨k, -, hk⟩ := hm_zw; dsimp only at hk
                      rw [← hk, orient2d_affine_right _ _ _ _ _ _ (by ring)]; simp)
                exact mul_pos (by linarith) hq_o.1
              obtain ⟨hsum', hcomb'⟩ := barycentric_coords (x := m') hpos_b.ne'
              have hm'_open_ac : m' ∈ openSegment ℝ a.1 c.1 := by
                rw [openSegment_eq_image]
                refine ⟨orient2d a.1 b.1 m' / orient2d a.1 b.1 c.1, ⟨div_pos hm'_ab hpos_b, ?_⟩, ?_⟩
                · have h1 : orient2d m' b.1 c.1 / orient2d a.1 b.1 c.1 > 0 := by
                    rw [orient2d_cyclic]; exact div_pos hm'_bc hpos_b
                  have h2 : orient2d a.1 m' c.1 / orient2d a.1 b.1 c.1 = 0 := by
                    rw [← orient2d_cyclic, hm'_ca, zero_div]
                  linarith
                · dsimp only
                  have h2 : orient2d a.1 m' c.1 / orient2d a.1 b.1 c.1 = 0 := by
                    rw [← orient2d_cyclic, hm'_ca, zero_div]
                  have h1_eq : orient2d m' b.1 c.1 / orient2d a.1 b.1 c.1 =
                      1 - orient2d a.1 b.1 m' / orient2d a.1 b.1 c.1 := by linarith
                  conv_rhs => rw [← hcomb', h2, h1_eq]
                  apply point2D_ext <;>
                    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
                      smul_eq_mul, zero_mul, add_zero]
              exact Set.disjoint_left.mp (triangulation_disjoint_openSegment hP T hzwT hacT hne_ca)
                (by simpa [liftEdge_mk, edgeOpenSegment_mk] using hm'_zw)
                (by simpa [liftEdge_mk, edgeOpenSegment_mk] using hm'_open_ac)
          · -- Symmetrically: `orient2d c a z ≤ 0`, so `q → z` meets `c a` (or `a b` before it)!
            have hcr_zw : SegCross a.1 x.1 z.1 w.1 :=
              pEdgeCross_mk_iff.mp (hzw.symm ▸ pEdgeCross_mk_iff.mpr hcr)
            have hqz : z ≠ a ∧ z ≠ c := by
              constructor
              · intro h; exact hcr_zw.ne_ac (congrArg Subtype.val h).symm
              · intro h; rw [h] at hz_pos; simp at hz_pos
            have hz_ca_lt : orient2d c.1 a.1 z.1 < 0 := lt_of_le_of_ne hz_ca
              (inGeneralPosition_iff_orient2d.mp hP c.1 c.2 a.1 a.2 z.1 z.2
                (fun h ↦ by have := Subtype.ext h; subst this; simp at hpos_b)
                (fun h ↦ hqz.2 (Subtype.ext h.symm)) (fun h ↦ hqz.1 (Subtype.ext h.symm)))
            let μ := orient2d c.1 a.1 q / (orient2d c.1 a.1 q - orient2d c.1 a.1 z.1)
            have hμ0 : 0 < μ := div_pos hq_o.2.2 (by linarith)
            have hμ1 : μ < 1 := by rw [div_lt_one (by linarith)]; linarith
            let m := (1 - μ) • q + μ • z.1
            have hm_zw : m ∈ openSegment ℝ z.1 w.1 := by
              rw [openSegment_eq_image] at hq_zw ⊢
              obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := hq_zw; dsimp only at hl
              refine ⟨(1 - μ) * l, ⟨mul_pos (by linarith) hl0, by nlinarith⟩, ?_⟩
              dsimp only; dsimp only [m]; rw [← hl]
              apply point2D_ext <;>
                (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul]; ring)
            have hm_ca : orient2d c.1 a.1 m = 0 := by
              rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
              simp only [μ]; field_simp [show orient2d c.1 a.1 q - orient2d c.1 a.1 z.1 ≠ 0 by
                linarith]; ring
            have hm_bc : 0 < orient2d b.1 c.1 m := by
              rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
              exact add_pos (mul_pos (by linarith) hq_o.2.1) (mul_pos hμ0 hz_pos)
            by_cases hm_ab : 0 < orient2d a.1 b.1 m
            · obtain ⟨hsum_m, hcomb_m⟩ := barycentric_coords (x := m) hpos_b.ne'
              have hm_open_ac : m ∈ openSegment ℝ a.1 c.1 := by
                rw [openSegment_eq_image]
                refine ⟨orient2d a.1 b.1 m / orient2d a.1 b.1 c.1, ⟨div_pos hm_ab hpos_b, ?_⟩, ?_⟩
                · have h1 : orient2d m b.1 c.1 / orient2d a.1 b.1 c.1 > 0 := by
                    rw [orient2d_cyclic]; exact div_pos hm_bc hpos_b
                  have h2 : orient2d a.1 m c.1 / orient2d a.1 b.1 c.1 = 0 := by
                    rw [← orient2d_cyclic, hm_ca, zero_div]
                  linarith
                · dsimp only
                  have h2 : orient2d a.1 m c.1 / orient2d a.1 b.1 c.1 = 0 := by
                    rw [← orient2d_cyclic, hm_ca, zero_div]
                  have h1_eq : orient2d m b.1 c.1 / orient2d a.1 b.1 c.1 =
                      1 - orient2d a.1 b.1 m / orient2d a.1 b.1 c.1 := by linarith
                  conv_rhs => rw [← hcomb_m, h2, h1_eq]
                  apply point2D_ext <;>
                    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
                      smul_eq_mul, zero_mul, add_zero]
              exact Set.disjoint_left.mp (triangulation_disjoint_openSegment hP T hzwT hacT hne_ca)
                (by simpa [liftEdge_mk, edgeOpenSegment_mk] using hm_zw)
                (by simpa [liftEdge_mk, edgeOpenSegment_mk] using hm_open_ac)
            · push Not at hm_ab
              let ν := orient2d a.1 b.1 q / (orient2d a.1 b.1 q - orient2d a.1 b.1 m)
              have hν0 : 0 < ν := div_pos hq_o.1 (by linarith)
              have hν1 : ν ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              let m' := (1 - ν) • q + ν • m
              have hm'_zw : m' ∈ openSegment ℝ z.1 w.1 := by
                rw [openSegment_eq_image] at hq_zw ⊢
                obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := hq_zw; dsimp only at hl
                have hνμ : ν * μ < 1 := by nlinarith [mul_lt_mul_of_pos_left hμ1 hν0]
                refine ⟨(1 - ν * μ) * l, ⟨mul_pos (by linarith) hl0, by nlinarith⟩, ?_⟩
                dsimp only; dsimp only [m', m]; rw [← hl]
                apply point2D_ext <;>
                  (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
                    smul_eq_mul]; ring)
              have hm'_ab : orient2d a.1 b.1 m' = 0 := by
                rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
                simp only [ν]; field_simp [show orient2d a.1 b.1 q - orient2d a.1 b.1 m ≠ 0 by
                  linarith]; ring
              have hm'_bc : 0 < orient2d b.1 c.1 m' := by
                rw [orient2d_affine_right _ _ _ _ _ _ (by ring)]
                exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hq_o.2.1.le)
                  (mul_pos hν0 hm_bc)
              have hm'_ca : 0 < orient2d c.1 a.1 m' := by
                rw [orient2d_affine_right _ _ _ _ _ _ (by ring), hm_ca, mul_zero, add_zero]
                have hν_lt : ν < 1 := by
                  by_contra hge; push Not at hge
                  have hν1' : ν = 1 := le_antisymm hν1 hge
                  have hm_ab0 : orient2d a.1 b.1 m = 0 := by
                    simp only [ν] at hν1'
                    rw [div_eq_one_iff_eq (by linarith)] at hν1'
                    linarith
                  obtain ⟨hsum_m, hcomb_m⟩ := barycentric_coords (x := m) hpos_b.ne'
                  have hβ0 : orient2d a.1 m c.1 / orient2d a.1 b.1 c.1 = 0 := by
                    rw [← orient2d_cyclic, hm_ca, zero_div]
                  have hγ0 : orient2d a.1 b.1 m / orient2d a.1 b.1 c.1 = 0 := by
                    rw [hm_ab0, zero_div]
                  have hα1 : orient2d m b.1 c.1 / orient2d a.1 b.1 c.1 = 1 := by linarith
                  have hma : m = a.1 := by
                    rw [← hcomb_m, hα1, hβ0, hγ0]; simp
                  rw [hma] at hm_zw
                  exact (inGeneralPosition_iff_orient2d.mp hP z.1 z.2 w.1 w.2 a.1 a.2
                    (fun h ↦ T.not_isDiag_of_mem hzwT (by simpa using Subtype.ext h))
                    (fun h ↦ hqz.1 (Subtype.ext h))
                    (fun h ↦ hcr_zw.ne_ad h.symm))
                    (by
                      rw [openSegment_eq_image] at hm_zw
                      obtain ⟨k, -, hk⟩ := hm_zw; dsimp only at hk
                      rw [← hk, orient2d_affine_right _ _ _ _ _ _ (by ring)]; simp)
                exact mul_pos (by linarith) hq_o.2.2
              obtain ⟨hsum', hcomb'⟩ := barycentric_coords (x := m') hpos_b.ne'
              have hm'_open_ab : m' ∈ openSegment ℝ a.1 b.1 := by
                rw [openSegment_eq_image]
                refine ⟨orient2d a.1 m' c.1 / orient2d a.1 b.1 c.1, ⟨?_, ?_⟩, ?_⟩
                · rw [← orient2d_cyclic]; exact div_pos hm'_ca hpos_b
                · have h1 : orient2d m' b.1 c.1 / orient2d a.1 b.1 c.1 > 0 := by
                    rw [orient2d_cyclic]; exact div_pos hm'_bc hpos_b
                  have h3 : orient2d a.1 b.1 m' / orient2d a.1 b.1 c.1 = 0 := by
                    rw [hm'_ab, zero_div]
                  linarith
                · dsimp only
                  have h3 : orient2d a.1 b.1 m' / orient2d a.1 b.1 c.1 = 0 := by
                    rw [hm'_ab, zero_div]
                  have h1_eq : orient2d m' b.1 c.1 / orient2d a.1 b.1 c.1 =
                      1 - orient2d a.1 m' c.1 / orient2d a.1 b.1 c.1 := by linarith
                  conv_rhs => rw [← hcomb', h3, h1_eq]
                  apply point2D_ext <;>
                    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
                      smul_eq_mul, zero_mul, add_zero]
              exact Set.disjoint_left.mp (triangulation_disjoint_openSegment hP T hzwT habT hne_ab)
                (by simpa [liftEdge_mk, edgeOpenSegment_mk] using hm'_zw)
                (by simpa [liftEdge_mk, edgeOpenSegment_mk] using hm'_open_ab)
        -- Both `r` and `s` have `orient2d b c ≤ 0`, contradicting `orient2d b c q > 0`!
        have hr_le := hbc_le r s rfl
        have hs_le := hbc_le s r Sym2.eq_swap
        rw [openSegment_eq_image] at hq_rs
        obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := hq_rs; dsimp only at hl
        have hq_le : orient2d b.1 c.1 q ≤ 0 := by
          dsimp only [q]
          rw [← hl, orient2d_affine_right _ _ _ _ _ _ (by ring)]
          nlinarith
        linarith [hq_o.2.1]
      obtain ⟨u, v, huv_eq, hu_in⟩ := hex_in
      have huvT : s(u, v) ∈ T.edgeFinset := huv_eq ▸ hrsT
      have hcr' : SegCross a.1 x.1 u.1 v.1 :=
        pEdgeCross_mk_iff.mp (huv_eq ▸ pEdgeCross_mk_iff.mpr hcr)
      have hq_uv : q ∈ openSegment ℝ u.1 v.1 := by
        rcases Sym2.eq_iff.mp huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq_rs
        · simpa [openSegment_symm] using hq_rs
      have hne_aqu : orient2d a.1 q u.1 ≠ 0 := by
        have h1 : orient2d a.1 q u.1 = t * orient2d a.1 x.1 u.1 := by
          rw [orient2d_swap_right]
          dsimp only [q]
          rw [orient2d_affine_right _ _ _ _ _ _ (by ring), orient2d_self_outer, mul_zero, zero_add,
            orient2d_swap_right]; ring
        rw [h1]
        have hmul := (segCross_iff.mp hcr').1
        exact mul_ne_zero ht0.ne' (fun h ↦ by simp [h] at hmul)
      have haq_pts : ∀ z : P, z.1 ∈ segment ℝ a.1 q → z = a := fun _ hz ↦
        seg_pts_of_param hP hax_ne ht0 ht1 hz
      have hqu_pts : ∀ z : P, z.1 ∈ segment ℝ q u.1 → z = u := fun _ hz ↦
        seg_pts_of_openSegment hP (fun h ↦ hcr'.ne_cd (congrArg Subtype.val h)) hq_uv hz
      have hqu_sub : openSegment ℝ q u.1 ⊆ edgeOpenSegment (liftEdge s(u, v)) :=
        openSegment_sub_edge_of_mem hq_uv
      have hqu_disj : ∀ e ∈ T.edgeFinset, PEdgeCross s(a, u) e →
          Disjoint (edgeOpenSegment (liftEdge e)) (openSegment ℝ q u.1) ∧
            q ∉ edgeOpenSegment (liftEdge e) := by
        intro e he hcre
        have hne_e : e ≠ s(u, v) := fun h ↦ (pEdgeCross_mk_iff.mp (h ▸ hcre)).ne_bc rfl
        have hdisj_e := triangulation_disjoint_openSegment hP T he huvT hne_e
        exact ⟨hdisj_e.mono_right hqu_sub,
          fun hq_e ↦ Set.disjoint_left.mp hdisj_e hq_e
            (by simpa [liftEdge_mk, edgeOpenSegment_mk] using hq_uv)⟩
      obtain ⟨w, hw_loc, hwT⟩ := exists_adj_in_wedge hP T a _ u q le_rfl hne_aqu haq_pts hqu_pts
        hclosest hqu_disj
      have hw_in_abc : w.1 ∈ openTriangle a.1 b.1 c.1 := by
        rcases hw_loc with rfl | hw_open
        · exact hu_in
        · rcases mem_openTriangle_iff.mp hw_open with ⟨α, β, γ, hα, hβ, hγ, hsum, hw_eq⟩
          rcases mem_openTriangle_iff.mp hq_in with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hq_eq⟩
          rcases mem_openTriangle_iff.mp hu_in with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hu_eq⟩
          refine mem_openTriangle_iff.mpr ⟨α + β * α₁ + γ * α₂, β * β₁ + γ * β₂, β * γ₁ + γ * γ₂,
            by positivity, by positivity, by positivity, by nlinarith, ?_⟩
          rw [← hw_eq, ← hq_eq, ← hu_eq]
          apply point2D_ext <;>
            (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]; ring)
      have hw_o := (mem_openTriangle_iff_orient2d hpos_b).mp hw_in_abc
      have hw_side : 0 < orient2d a.1 w.1 c.1 := by
        rw [orient2d_swap_right]; have := orient2d_swap_left c.1 a.1 w.1; linarith [hw_o.2.2]
      exact hno_Na_in w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_side, hwT⟩) hw_in_abc
  have hab_ne : a ≠ b := fun h ↦ by subst h; simp at hpos_b
  have hac_ne : a ≠ c := fun h ↦ by subst h; simp at hpos_b
  have hbc_ne : b ≠ c := fun h ↦ by subst h; simp at hpos_b
  have hempty : IsEmptyTriangle P {a, b, c} :=
    (isEmptyTriangle_triple_iff hP hab_ne hac_ne hbc_ne).mpr hempty_open
  -- Now prove `s(b, c) ∈ T.edgeFinset`: any edge crossing `b c` would enter `openTriangle a b c`
  -- without crossing `a b` or `a c`, forcing a vertex inside `openTriangle a b c`!
  have hbcT : s(b, c) ∈ T.edgeFinset := by
    by_contra hnot_bc
    obtain ⟨e, heT, hcre⟩ := T.exists_crossing_of_notMem hP (by simpa using hbc_ne) hnot_bc
    induction e using Sym2.ind with | _ r s =>
    have hcr : SegCross r.1 s.1 b.1 c.1 := segCross_symm (pEdgeCross_mk_iff.mp hcre)
    have hmul := (segCross_iff.mp hcr).2
    have hchoose : ∃ r' s' : P, s(r', s') = s(r, s) ∧ orient2d b.1 c.1 r'.1 > 0 := by
      rcases lt_or_gt_of_ne (show orient2d b.1 c.1 r.1 ≠ 0 by intro h; simp [h] at hmul) with
          hr | hr
      · exact ⟨s, r, Sym2.eq_swap, by nlinarith⟩
      · exact ⟨r, s, rfl, hr⟩
    obtain ⟨r', s', heq_rs, hr'_pos⟩ := hchoose
    have hrs'T : s(r', s') ∈ T.edgeFinset := heq_rs ▸ heT
    have hcr' : SegCross r'.1 s'.1 b.1 c.1 :=
      segCross_symm (pEdgeCross_mk_iff.mp (heq_rs ▸ hcre))
    have hpos_bca : 0 < orient2d b.1 c.1 a.1 := by rw [← orient2d_cyclic]; exact hpos_b
    have hr'_side : orient2d b.1 c.1 r'.1 * orient2d b.1 c.1 a.1 > 0 := mul_pos hr'_pos hpos_bca
    have hr'_out : r'.1 ∉ openTriangle b.1 a.1 c.1 := by
      intro hmem
      rcases mem_openTriangle_iff.mp hmem with ⟨α, β, γ, hα, hβ, hγ, hsum, hcomb⟩
      exact hempty_open r'.1 r'.2 (mem_openTriangle_iff.mpr ⟨β, α, γ, hβ, hα, hγ, by linarith, by
        rw [← hcomb]; apply point2D_ext <;>
          (simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
            ring)⟩)
    by_cases hr'a : r' = a
    · subst r'
      have hcyc := segCross_cyclic_orient hcr'
      rcases hcyc with ⟨hab_s, -, hs_ca, -⟩ | ⟨-, -, -, hcab⟩
      · have has'_side : 0 < orient2d a.1 s'.1 c.1 := by
          rw [orient2d_cyclic]; exact hs_ca
        exact not_lt_of_ge
          (hmax s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, has'_side, hrs'T⟩))
          (hcot_lt s' has'_side hab_s)
      · rw [orient2d_cyclic] at hcab; linarith
    · have hs'a : s' ≠ a := by
        intro hs'a; subst hs'a
        have hmul' := (segCross_iff.mp hcr').2
        nlinarith [mul_pos hr'_pos hpos_bca]
      have hr'_not_ba : r'.1 ∉ segment ℝ b.1 a.1 := by
        intro h
        rw [segment_eq_image] at h
        obtain ⟨l, -, hl⟩ := h; dsimp only at hl
        have hcol : orient2d b.1 a.1 r'.1 = 0 := by
          rw [← hl, orient2d_affine_right _ _ _ _ _ _ (by ring)]; simp
        exact inGeneralPosition_iff_orient2d.mp hP b.1 b.2 a.1 a.2 r'.1 r'.2
          (fun h' ↦ hab_ne.symm (Subtype.ext h'))
          (fun h' ↦ hcr'.ne_ac h'.symm)
          (fun h' ↦ hr'a (Subtype.ext h'.symm)) hcol
      have hr'_not_ac : r'.1 ∉ segment ℝ a.1 c.1 := by
        intro h
        rw [segment_eq_image] at h
        obtain ⟨l, -, hl⟩ := h; dsimp only at hl
        have hcol : orient2d a.1 c.1 r'.1 = 0 := by
          rw [← hl, orient2d_affine_right _ _ _ _ _ _ (by ring)]; simp
        exact inGeneralPosition_iff_orient2d.mp hP a.1 a.2 c.1 c.2 r'.1 r'.2
          (fun h' ↦ hac_ne (Subtype.ext h'))
          (fun h' ↦ hr'a (Subtype.ext h'.symm))
          (fun h' ↦ hcr'.ne_ad h'.symm) hcol
      have ha_not_rs' : a.1 ∉ openSegment ℝ r'.1 s'.1 := by
        intro h
        rw [openSegment_eq_image] at h
        obtain ⟨l, -, hl⟩ := h; dsimp only at hl
        have hcol : orient2d r'.1 s'.1 a.1 = 0 := by
          rw [← hl, orient2d_affine_right _ _ _ _ _ _ (by ring)]; simp
        exact inGeneralPosition_iff_orient2d.mp hP r'.1 r'.2 s'.1 s'.2 a.1 a.2
          hcr'.ne_ab (fun h' ↦ hr'a (Subtype.ext h')) (fun h' ↦ hs'a (Subtype.ext h')) hcol
      have hne_bac : orient2d b.1 a.1 c.1 ≠ 0 := by
        rw [orient2d_swap_left]; linarith
      have hexit := segCross_triangle_exit_any hne_bac hcr' hr'_side hr'_out
        hr'_not_ba hr'_not_ac ha_not_rs'
      have hne_ab : s(r', s') ≠ s(a, b) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hr'a rfl
        · exact hs'a rfl
      have hne_ac : s(r', s') ≠ s(a, c) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hr'a rfl
        · exact hs'a rfl
      rcases hexit with ⟨p, hp1, hp2⟩ | ⟨p, hp1, hp2⟩
      · exact Set.disjoint_left.mp (triangulation_disjoint_openSegment hP T hrs'T habT hne_ab)
          (by simpa [liftEdge_mk, edgeOpenSegment_mk] using hp1)
          (by simpa [liftEdge_mk, edgeOpenSegment_mk, openSegment_symm] using hp2)
      · exact Set.disjoint_left.mp (triangulation_disjoint_openSegment hP T hrs'T hacT hne_ac)
          (by simpa [liftEdge_mk, edgeOpenSegment_mk] using hp1)
          (by simpa [liftEdge_mk, edgeOpenSegment_mk] using hp2)
  exact ⟨b, hpos_b, habT, hbcT, hempty⟩

/-! ### Non-convex quadrilateral unflipability and interior-edge dichotomy -/

/-- If a `NonConvexEmptyQuad P` has all four boundary edges and its internal diagonal in `T`, then
its internal diagonal is **not** the present diagonal of any flippable `ConvexEmptyQuad P` in `T`
(`main.tex:326-329`, soundness of Clause (4)). -/
theorem nonConvexEmptyQuad_not_flippable {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : Triangulation P} (q : NonConvexEmptyQuad P)
    (hb : q.boundaryEdges ⊆ T.edgeFinset) (_hd : q.internalDiag ∈ T.edgeFinset)
    (c : ConvexEmptyQuad P) (hc : IsFlippableIn T c) :
    c.presentDiag T ≠ q.internalDiag := by
  intro heq
  obtain ⟨a', b', c', d', hv', o1, o2, o3, o4⟩ := c.exists_ccw_cycle hP
  obtain ⟨hdf', hbe'⟩ := c.diagFinset_and_boundaryEdges_of_ccw hv' o1 o2 o3 o4
  have hp_diag : c.IsDiag (c.presentDiag T) := (hc.presentDiag_spec hP).1
  have hm : c.presentDiag T = s(a', c') ∨ c.presentDiag T = s(b', d') := by
    have := c.mem_diagFinset.mpr hp_diag; rw [hdf'] at this; simpa using this
  -- Extract a CCW ordering `(u₁, u₂, u₃, u₄)` of `c` with `s(u₁, u₃) = s(q.a, q.c)` and `u₁ = q.a`,
  -- `u₃ = q.c`.
  have hex_align : ∃ b₂ d₂ : P, c.verts = {q.a, b₂, q.c, d₂} ∧
      0 < orient2d q.a.1 b₂.1 q.c.1 ∧ 0 < orient2d b₂.1 q.c.1 d₂.1 ∧
      0 < orient2d q.c.1 d₂.1 q.a.1 ∧ 0 < orient2d d₂.1 q.a.1 b₂.1 := by
    have hrot : ∃ u₁ u₂ u₃ u₄ : P, c.verts = {u₁, u₂, u₃, u₄} ∧
        s(u₁, u₃) = s(q.a, q.c) ∧
        0 < orient2d u₁.1 u₂.1 u₃.1 ∧ 0 < orient2d u₂.1 u₃.1 u₄.1 ∧
        0 < orient2d u₃.1 u₄.1 u₁.1 ∧ 0 < orient2d u₄.1 u₁.1 u₂.1 := by
      rcases hm with h | h
      · exact ⟨a', b', c', d', hv', h.symm.trans heq, o1, o2, o3, o4⟩
      · refine ⟨b', c', d', a', ?_, h.symm.trans heq, o2, o3, o4, o1⟩
        rw [hv']; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    obtain ⟨u₁, u₂, u₃, u₄, hv, hs, p1, p2, p3, p4⟩ := hrot
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u₂, u₄, hv, p1, p2, p3, p4⟩
    · refine ⟨u₄, u₂, ?_, p3, p4, p1, p2⟩
      rw [hv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  obtain ⟨b₂, d₂, hv, p1, p2, p3, p4⟩ := hex_align
  obtain ⟨-, hbe⟩ := c.diagFinset_and_boundaryEdges_of_ccw hv p1 p2 p3 p4
  have hab : s(q.a, q.b) ∈ T.edgeFinset := hb (q.mem_boundaryEdges.mpr (by simp))
  have hbc : s(q.b, q.c) ∈ T.edgeFinset := hb (q.mem_boundaryEdges.mpr (by simp))
  have hcd : s(q.c, q.d) ∈ T.edgeFinset := hb (q.mem_boundaryEdges.mpr (by simp))
  have hda : s(q.d, q.a) ∈ T.edgeFinset := hb (q.mem_boundaryEdges.mpr (by simp))
  have hc' := isFlippableIn_iff.mp hc
  have hab2 : s(q.a, b₂) ∈ T.edgeFinset := hc' (by simp [hbe])
  have hbc2 : s(b₂, q.c) ∈ T.edgeFinset := hc' (by simp [hbe])
  have hcd2 : s(q.c, d₂) ∈ T.edgeFinset := hc' (by simp [hbe])
  have hda2 : s(d₂, q.a) ∈ T.edgeFinset := hc' (by simp [hbe])
  have hisl_c : EuclideanGeometry.IsIslandIn P c.points :=
    c.points_eq.symm ▸ c.isFourHole.isIslandIn
  have hpts_c : c.points = {q.a.1, b₂.1, q.c.1, d₂.1} := by simp [ConvexEmptyQuad.points_eq, hv]
  have hisl_abc := (isEmptyTriangle_iff.mp q.empty_abc).isIslandIn
  have hisl_cda := (isEmptyTriangle_iff.mp q.empty_cda).isIslandIn
  have hb_eq : q.b = b₂ := by
    by_cases h1 : b₂.1 ∈ convexHull ℝ ({q.a.1, q.b.1, q.c.1} : Set Point2D)
    · have hm1 := hisl_abc.mem_of_mem_convexHull b₂.2 (by simpa using h1)
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
        Function.Embedding.coeFn_mk] at hm1
      rcases hm1 with ⟨x, rfl | rfl | rfl, hxeq⟩
      · rw [← hxeq] at p1; simp at p1
      · exact Subtype.ext hxeq
      · rw [← hxeq] at p1; simp at p1
    · by_cases h2 : q.b.1 ∈ convexHull ℝ ({q.a.1, b₂.1, q.c.1} : Set Point2D)
      · have hsub : ({q.a.1, b₂.1, q.c.1} : Set Point2D) ⊆ (c.points : Set Point2D) := by
          intro x hx; simp only [hpts_c, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with rfl | rfl | rfl <;> simp
        have hm2 := hisl_c.mem_of_mem_convexHull q.b.2 (convexHull_mono hsub h2)
        simp only [hpts_c, Finset.mem_insert, Finset.mem_singleton] at hm2
        rcases hm2 with h | h | h | h
        · have := q.orient_abc; rw [h] at this; simp at this
        · exact Subtype.ext h
        · have := q.orient_abc; rw [h] at this; simp at this
        · have : orient2d q.a.1 d₂.1 q.c.1 < 0 := by
            rw [orient2d_swap_right, orient2d_cyclic]; linarith
          have := q.orient_abc; rw [h] at this; linarith
      · exact unique_emptyTriangle_on_side hP
          (by rw [orient2d_swap_right]; linarith [q.orient_abc])
          (by rw [orient2d_swap_right]; linarith)
          hab hbc hab2 hbc2 h1 h2
  have hd_eq : q.d = d₂ := by
    by_cases h1 : d₂.1 ∈ convexHull ℝ ({q.c.1, q.d.1, q.a.1} : Set Point2D)
    · have hm1 := hisl_cda.mem_of_mem_convexHull d₂.2 (by simpa using h1)
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
        Function.Embedding.coeFn_mk] at hm1
      rcases hm1 with ⟨x, rfl | rfl | rfl, hxeq⟩
      · rw [← hxeq] at p3; simp at p3
      · exact Subtype.ext hxeq
      · rw [← hxeq] at p3; simp at p3
    · by_cases h2 : q.d.1 ∈ convexHull ℝ ({q.c.1, d₂.1, q.a.1} : Set Point2D)
      · have hsub : ({q.c.1, d₂.1, q.a.1} : Set Point2D) ⊆ (c.points : Set Point2D) := by
          intro x hx; simp only [hpts_c, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with rfl | rfl | rfl <;> simp
        have hm2 := hisl_c.mem_of_mem_convexHull q.d.2 (convexHull_mono hsub h2)
        simp only [hpts_c, Finset.mem_insert, Finset.mem_singleton] at hm2
        rcases hm2 with h | h | h | h
        · have := q.orient_cda; rw [h] at this; simp at this
        · have : orient2d q.c.1 b₂.1 q.a.1 < 0 := by
            rw [orient2d_swap_right, orient2d_cyclic]; linarith
          have := q.orient_cda; rw [h] at this; linarith
        · have := q.orient_cda; rw [h] at this; simp at this
        · exact Subtype.ext h
      · exact unique_emptyTriangle_on_side hP
          (by rw [orient2d_swap_right]; linarith [q.orient_cda])
          (by rw [orient2d_swap_right]; linarith)
          hcd hda hcd2 hda2 h1 h2
  rw [← hb_eq, ← hd_eq] at p2 p4
  exact q.nonConvex (segCross_of_ccw q.orient_abc p2 q.orient_cda p4)

/-- **Interior-edge dichotomy (`main.tex:316-331`)**: every non-convex-hull edge `e ∈ T.edgeFinset`
is either the present diagonal of a flippable `ConvexEmptyQuad P` in `T`, or the unique internal
diagonal of an empty `NonConvexEmptyQuad P` whose four boundary edges belong to `T`. -/
theorem interior_edge_flippable_or_nonConvex {P : Finset Point2D} (hP : InGeneralPosition P)
    (T : Triangulation P) {e : Sym2 P} (heT : e ∈ T.edgeFinset) (hnot : ¬ IsConvexHullEdge P e) :
    (∃ q : ConvexEmptyQuad P, IsFlippableIn T q ∧ q.presentDiag T = e) ∨
      (∃ q : NonConvexEmptyQuad P, q.boundaryEdges ⊆ T.edgeFinset ∧ q.internalDiag = e) := by
  induction e using Sym2.ind with | _ a c =>
  have hac : a ≠ c := fun h ↦ T.not_isDiag_of_mem heT (by simpa using h)
  have hboth : (∃ b₀ : P, 0 < orient2d a.1 b₀.1 c.1) ∧ (∃ d₀ : P, 0 < orient2d c.1 d₀.1 a.1) := by
    rw [isConvexHullEdge_mk_iff] at hnot
    push Not at hnot
    obtain ⟨⟨r₁, h1a, h1c, h1le⟩, ⟨r₂, h2a, h2c, h2ge⟩⟩ := hnot hac
    have h1lt : orient2d a.1 c.1 r₁.1 < 0 := lt_of_le_of_ne h1le
      (inGeneralPosition_iff_orient2d.mp hP a.1 a.2 c.1 c.2 r₁.1 r₁.2
        (fun h ↦ hac (Subtype.ext h)) (fun h ↦ h1a (Subtype.ext h.symm))
        (fun h ↦ h1c (Subtype.ext h.symm)))
    have h2gt : 0 < orient2d a.1 c.1 r₂.1 := lt_of_le_of_ne h2ge
      (inGeneralPosition_iff_orient2d.mp hP a.1 a.2 c.1 c.2 r₂.1 r₂.2
        (fun h ↦ hac (Subtype.ext h)) (fun h ↦ h2a (Subtype.ext h.symm))
        (fun h ↦ h2c (Subtype.ext h.symm))).symm
    exact ⟨⟨r₁, by rw [orient2d_swap_right]; linarith⟩,
      ⟨r₂, by rw [← orient2d_cyclic]; exact h2gt⟩⟩
  obtain ⟨b, hb_o, habT, hbcT, habc_emp⟩ := exists_facialTriangle_on_side hP T heT hboth.1
  obtain ⟨d, hd_o, hcdT, hdaT, hcda_emp⟩ :=
    exists_facialTriangle_on_side hP T (by rwa [Sym2.eq_swap]) hboth.2
  by_cases hcr : SegCross a.1 c.1 b.1 d.1
  · left
    -- `{a, b, c, d}` is a `ConvexEmptyQuad P` flippable in `T` with `presentDiag T = s(a, c)`!
    obtain ⟨o1, o2, o3, o4⟩ : 0 < orient2d a.1 b.1 c.1 ∧ 0 < orient2d b.1 c.1 d.1 ∧
        0 < orient2d c.1 d.1 a.1 ∧ 0 < orient2d d.1 a.1 b.1 := by
      rcases segCross_cyclic_orient hcr with h | h
      · exact h
      · linarith [h.1]
    have hbd_ne : b ≠ d := fun h ↦ by subst h; simp at o2
    have hab_ne : a ≠ b := fun h ↦ by subst h; simp at o1
    have hbc_ne : b ≠ c := fun h ↦ by subst h; simp at o1
    have hcd_ne : c ≠ d := fun h ↦ by subst h; simp at o2
    have hda_ne : d ≠ a := fun h ↦ by subst h; simp at o3
    let s : Finset P := {a, b, c, d}
    let pts : Finset Point2D := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hpts_eq : pts = {a.1, b.1, c.1, d.1} := by simp [pts, s]
    have hpts_sub : pts ⊆ P := fun p hp ↦ by
      rcases Finset.mem_map.mp hp with ⟨x, -, rfl⟩; exact x.2
    have hpts_card : pts.card = 4 := by
      rw [hpts_eq]
      simp only [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
        Finset.mem_singleton, Subtype.coe_inj, hab_ne, hac, hda_ne.symm, hbc_ne, hbd_ne, hcd_ne,
        or_self, not_false_eq_true]
    have hpts_conv : EuclideanGeometry.IsInConvexPosition pts := by
      rw [EuclideanGeometry.isInConvexPosition_iff]
      intro x hx hmem
      rw [hpts_eq] at hx hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      -- For each vertex of a CCW convex quad, the other 3 vertices lie strictly on one side
      -- of the diagonal/edge, so it cannot lie in their convex hull!
      have hnot_ch : ∀ p₁ p₂ p₃ p₄ : Point2D,
          0 < orient2d p₁ p₂ p₃ → 0 < orient2d p₂ p₃ p₄ → 0 < orient2d p₃ p₄ p₁ →
          0 < orient2d p₄ p₁ p₂ → p₁ ∉ convexHull ℝ ({p₂, p₃, p₄} : Set Point2D) := by
        intro p₁ p₂ p₃ p₄ _ q2 _ q4 hm
        rw [mem_convexHull_triple_iff q2.ne'] at hm
        have hneg : orient2d p₂ p₁ p₄ < 0 := by
          rw [orient2d_swap_left, ← orient2d_cyclic]; linarith
        have hdiv : orient2d p₂ p₁ p₄ / orient2d p₂ p₃ p₄ < 0 := div_neg_of_neg_of_pos hneg q2
        linarith [hm.2.1]
      rcases hx with rfl | rfl | rfl | rfl
      · refine hnot_ch a.1 b.1 c.1 d.1 o1 o2 o3 o4 (convexHull_mono ?_ hmem)
        intro y hy
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy ⊢
        rcases hy with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> simp_all
      · refine hnot_ch b.1 c.1 d.1 a.1 o2 o3 o4 o1 (convexHull_mono ?_ hmem)
        intro y hy
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy ⊢
        rcases hy with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> simp_all
      · refine hnot_ch c.1 d.1 a.1 b.1 o3 o4 o1 o2 (convexHull_mono ?_ hmem)
        intro y hy
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy ⊢
        rcases hy with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> simp_all
      · refine hnot_ch d.1 a.1 b.1 c.1 o4 o1 o2 o3 (convexHull_mono ?_ hmem)
        intro y hy
        simp only [Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy ⊢
        rcases hy with ⟨rfl | rfl | rfl | rfl, hne⟩ <;> simp_all
    have hpts_isl : EuclideanGeometry.IsIslandIn P pts := by
      rw [EuclideanGeometry.isIslandIn_iff]
      refine ⟨hpts_sub, Set.Subset.antisymm ?_
        (Set.subset_inter (subset_convexHull ℝ _) (Finset.coe_subset.mpr hpts_sub))⟩
      rintro p ⟨hpmem, hpP⟩
      rw [Finset.mem_coe] at hpP ⊢
      have hhalf : ∀ u v : Point2D, (∀ q ∈ pts, 0 ≤ orient2d u v q) → 0 ≤ orient2d u v p := by
        intro u v hall
        have hconv : Convex ℝ {x : Point2D | 0 ≤ orient2d u v x} := by
          intro x hx y hy α β hα hβ hab
          change 0 ≤ orient2d u v (α • x + β • y)
          rw [orient2d_affine_right u v x y α β hab]
          exact add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
        exact convexHull_min (fun q hq ↦ hall q (Finset.mem_coe.mp hq)) hconv hpmem
      have hab_p : 0 ≤ orient2d a.1 b.1 p := hhalf a.1 b.1 fun q hq ↦ by
        rw [hpts_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact o1.le
        · rw [← orient2d_cyclic]; exact o4.le
      have hbc_p : 0 ≤ orient2d b.1 c.1 p := hhalf b.1 c.1 fun q hq ↦ by
        rw [hpts_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [← orient2d_cyclic]; exact o1.le
        · simp
        · simp
        · exact o2.le
      have hcd_p : 0 ≤ orient2d c.1 d.1 p := hhalf c.1 d.1 fun q hq ↦ by
        rw [hpts_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact o3.le
        · rw [← orient2d_cyclic]; exact o2.le
        · simp
        · simp
      have hda_p : 0 ≤ orient2d d.1 a.1 p := hhalf d.1 a.1 fun q hq ↦ by
        rw [hpts_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · simp
        · exact o4.le
        · rw [← orient2d_cyclic]; exact o3.le
        · simp
      rcases le_total 0 (orient2d c.1 a.1 p) with hca | hca
      · have hp_abc : p ∈ convexHull ℝ ({a.1, b.1, c.1} : Set Point2D) := by
          rw [mem_convexHull_triple_iff o1.ne']
          refine ⟨?_, ?_, div_nonneg hab_p o1.le⟩
          · rw [orient2d_cyclic]; exact div_nonneg hbc_p o1.le
          · rw [← orient2d_cyclic]; exact div_nonneg hca o1.le
        have hm := (isEmptyTriangle_iff.mp habc_emp).isIslandIn.mem_of_mem_convexHull hpP
          (by simpa using hp_abc)
        simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
          Function.Embedding.coeFn_mk] at hm
        rw [hpts_eq]
        rcases hm with ⟨x, rfl | rfl | rfl, rfl⟩ <;> simp
      · have hac_p : 0 ≤ orient2d a.1 c.1 p := by rw [orient2d_swap_left]; linarith
        have hp_cda : p ∈ convexHull ℝ ({c.1, d.1, a.1} : Set Point2D) := by
          rw [mem_convexHull_triple_iff o3.ne']
          refine ⟨?_, ?_, div_nonneg hcd_p o3.le⟩
          · rw [orient2d_cyclic]; exact div_nonneg hda_p o3.le
          · rw [← orient2d_cyclic]; exact div_nonneg hac_p o3.le
        have hm := (isEmptyTriangle_iff.mp hcda_emp).isIslandIn.mem_of_mem_convexHull hpP
          (by simpa using hp_cda)
        simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
          Function.Embedding.coeFn_mk] at hm
        rw [hpts_eq]
        rcases hm with ⟨x, rfl | rfl | rfl, rfl⟩ <;> simp
    let q : ConvexEmptyQuad P :=
      ⟨s, EuclideanGeometry.isKHoleIn_iff.mpr ⟨hpts_sub, hpts_card, hpts_conv, hpts_isl⟩⟩
    obtain ⟨hdf, hbe⟩ := q.diagFinset_and_boundaryEdges_of_ccw rfl o1 o2 o3 o4
    have hfl : IsFlippableIn T q := isFlippableIn_iff.mpr fun eb heb ↦ by
      rw [hbe] at heb
      simp only [Finset.mem_insert, Finset.mem_singleton] at heb
      rcases heb with rfl | rfl | rfl | rfl <;> assumption
    exact ⟨q, hfl, hfl.presentDiag_eq hP (by rw [← q.mem_diagFinset, hdf]; simp) heT⟩
  · right
    let q : NonConvexEmptyQuad P := ⟨a, b, c, d, hb_o, hd_o, hcr, habc_emp, hcda_emp⟩
    refine ⟨q, ?_, rfl⟩
    intro eb heb
    rcases q.mem_boundaryEdges.mp heb with rfl | rfl | rfl | rfl <;> assumption

end Papers.arxiv_2603_22456
