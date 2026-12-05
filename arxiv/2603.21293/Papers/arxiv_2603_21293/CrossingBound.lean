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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2603_21293.Flips

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Crossing-Number Lower Bound for Parallel Flips (Theorem 1)

This module formalizes the ordered sequence of edges crossed by a segment, the consecutive-triangle
sharing lemma, Theorem 1 (`\label{t:cross}`, `main.tex:189-196`), the iterated path pruning bounds
(`main.tex:198`), and the logarithmic edge-insertion lower bound (`main.tex:269`).

## Main definitions

* `Papers.arxiv_2603_21293.crossParam`, `Papers.arxiv_2603_21293.edgeCrossParam`: exact
  intersection parameter along segment `a b` where a crossing edge meets `openSegment ℝ a b`.
* `Papers.arxiv_2603_21293.PlanarTriangulation.crossingSeq`: the list of edges of `T` crossed by
  segment `a b`, sorted in strictly increasing order of `edgeCrossParam a b`.

## Main results

* `Papers.arxiv_2603_21293.PlanarTriangulation.consecutive_crossing_share_tri`: consecutive edges
  along `a b` share a triangle of `T`.
* `Papers.arxiv_2603_21293.parallelFlip_crossingCount_ge_half` (Theorem 1):
  under a parallel flip `T → T'`, `T.crossingCount s(a, b) / 2 ≤ T'.crossingCount s(a, b)`.
* `Papers.arxiv_2603_21293.flipPath_crossingCount_lt_two_pow_left` and
  `Papers.arxiv_2603_21293.flipPath_crossingCount_lt_two_pow_right` (`main.tex:198`):
  any edge present at step `i` of a length-`ℓ` path crosses `< 2 ^ i` edges of `T₀` and
  `< 2 ^ (ℓ - i)` edges of `Tℓ`.
* `Papers.arxiv_2603_21293.edgeInsertionDist_ge_clog_two` (`main.tex:269`):
  `Nat.clog 2 (T₀.crossingCount s(a, b) + 1) ≤ edgeInsertionDist T₀ s(a, b)`.
-/

public section

namespace Papers.arxiv_2603_21293

open EuclideanGeometry Set

/-! ### Crossing Parameter Along a Segment -/

/-- The parameter `t ∈ ℝ` where line `c d` intersects line `a b` (`(1 - t) • a + t • b`). -/
noncomputable def crossParam (a b c d : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  orient c d a / (orient c d a - orient c d b)

/-- Swapping `c` and `d` leaves `crossParam a b c d` invariant. -/
theorem crossParam_swap_right (a b c d : EuclideanSpace ℝ (Fin 2)) :
    crossParam a b d c = crossParam a b c d := by
  simp only [crossParam, orient_swap_12 c d a, orient_swap_12 c d b]
  have h1 : -orient c d a - -orient c d b = -(orient c d a - orient c d b) := by ring
  rw [h1, neg_div_neg_eq]

/-- Swapping `a` and `b` maps `crossParam a b c d` to `1 - crossParam a b c d`. -/
theorem crossParam_swap_left {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : orient c d a - orient c d b ≠ 0) :
    crossParam b a c d = 1 - crossParam a b c d := by
  simp only [crossParam]
  have h' : orient c d b - orient c d a ≠ 0 := by intro h0; apply h; linarith
  field_simp [h, h']; ring

/-- Expresses the intersection point along `a b` at `crossParam a b u v` as a convex combination
of `u` and `v`. -/
theorem pt_crossParam_eq_uv {a b u v : EuclideanSpace ℝ (Fin 2)}
    (h2 : orient u v a * orient u v b < 0) :
    let t := orient a b u / (orient a b u - orient a b v)
    (1 - crossParam a b u v) • a + crossParam a b u v • b = (1 - t) • u + t • v := by
  intro t
  have hdenom : orient u v a - orient u v b ≠ 0 := by
    intro h0; have heq : orient u v a = orient u v b := sub_eq_zero.mp h0
    rw [heq] at h2; nlinarith [sq_nonneg (orient u v b)]
  have hdet : orient a b u - orient a b v = -(orient u v a - orient u v b) := by
    simp only [orient_eq]; ring
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossParam, t]
  rw [hdet]; field_simp [hdenom]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, orient_eq] <;> ring

/-- Crossing parameter lifted to undirected edges `Sym2 (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def edgeCrossParam (a b : EuclideanSpace ℝ (Fin 2))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Sym2.lift ⟨fun c d ↦ crossParam a b c d, fun c d ↦ (crossParam_swap_right a b c d).symm⟩ e

@[simp]
theorem edgeCrossParam_mk (a b c d : EuclideanSpace ℝ (Fin 2)) :
    edgeCrossParam a b s(c, d) = crossParam a b c d := by rfl

/-- When `orient a b c * orient a b d < 0` and `orient c d a * orient c d b < 0`,
`t = crossParam a b c d` lies in `(0, 1)` and `(1 - t) • a + t • b ∈ openSegment ℝ c d`. -/
theorem crossParam_mem_openSegment {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h1 : orient a b c * orient a b d < 0) (h2 : orient c d a * orient c d b < 0) :
    0 < crossParam a b c d ∧ crossParam a b c d < 1 ∧
      (1 - crossParam a b c d) • a + crossParam a b c d • b ∈ openSegment ℝ c d := by
  have hdenom : orient c d a - orient c d b ≠ 0 := by
    intro h0
    have heq : orient c d a = orient c d b := sub_eq_zero.mp h0
    rw [heq] at h2
    nlinarith [sq_nonneg (orient c d b)]
  have hs0 : 0 < crossParam a b c d := by
    dsimp only [crossParam]
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul h2.ne) with ha | ha
    · have hb : 0 < orient c d b := pos_of_mul_neg_right h2 ha.le
      exact div_pos_of_neg_of_neg ha (by linarith)
    · have hb : orient c d b < 0 := neg_of_mul_neg_right h2 ha.le
      exact div_pos ha (by linarith)
  have hs1 : crossParam a b c d < 1 := by
    dsimp only [crossParam]
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul h2.ne) with ha | ha
    · have hb : 0 < orient c d b := pos_of_mul_neg_right h2 ha.le
      rw [div_lt_one_of_neg (by linarith)]; linarith
    · have hb : orient c d b < 0 := neg_of_mul_neg_right h2 ha.le
      rw [div_lt_one (by linarith)]; linarith
  let t := orient a b c / (orient a b c - orient a b d)
  have ht0 : 0 < t := by
    dsimp only [t]
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul h1.ne) with hc | hc
    · have hd : 0 < orient a b d := pos_of_mul_neg_right h1 hc.le
      exact div_pos_of_neg_of_neg hc (by linarith)
    · have hd : orient a b d < 0 := neg_of_mul_neg_right h1 hc.le
      exact div_pos hc (by linarith)
  have ht1 : t < 1 := by
    dsimp only [t]
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul h1.ne) with hc | hc
    · have hd : 0 < orient a b d := pos_of_mul_neg_right h1 hc.le
      rw [div_lt_one_of_neg (by linarith)]; linarith
    · have hd : orient a b d < 0 := neg_of_mul_neg_right h1 hc.le
      rw [div_lt_one (by linarith)]; linarith
  have hdet : orient a b c - orient a b d = -(orient c d a - orient c d b) := by
    simp only [orient_eq]; ring
  have heq_pt : (1 - crossParam a b c d) • a + crossParam a b c d • b = (1 - t) • c + t • d := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossParam, t]
    rw [hdet]
    field_simp [hdenom]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, orient_eq] <;> ring
  refine ⟨hs0, hs1, ?_⟩
  rw [heq_pt, openSegment_eq_image]
  exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

/-- Uniqueness of `crossParam`: if `orient c d ((1 - θ) • a + θ • b) = 0` and
`orient c d a * orient c d b < 0`, then `θ = crossParam a b c d`. -/
theorem eq_crossParam_of_orient_zero {a b c d : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (h2 : orient c d a * orient c d b < 0)
    (h0 : orient c d ((1 - θ) • a + θ • b) = 0) :
    θ = crossParam a b c d := by
  have hdenom : orient c d a - orient c d b ≠ 0 := by
    intro hd
    have heq : orient c d a = orient c d b := sub_eq_zero.mp hd
    rw [heq] at h2
    nlinarith [sq_nonneg (orient c d b)]
  rw [orient_affine_comb c d a b (1 - θ) θ (by ring)] at h0
  dsimp only [crossParam]
  rw [eq_div_iff hdenom]
  linarith

/-- On `T.crossingEdges s(a, b)`, `edgeCrossParam a b` is injective. -/
theorem PlanarTriangulation.edgeCrossParam_injOn_crossingEdges
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    Set.InjOn (edgeCrossParam a b) (T.crossingEdges s(a, b) : Set _) := by
  intro e₁ he₁ e₂ he₂ heq
  rcases e₁ with ⟨c₁, d₁⟩
  rcases e₂ with ⟨c₂, d₂⟩
  obtain ⟨h1_in, h1_cr⟩ := (T.mem_crossingEdges_iff).mp (Finset.mem_coe.mp he₁)
  obtain ⟨h2_in, h2_cr⟩ := (T.mem_crossingEdges_iff).mp (Finset.mem_coe.mp he₂)
  obtain ⟨hc₁, hd₁, hcd₁⟩ := T.endpoints_of_mem_edges h1_in
  obtain ⟨hc₂, hd₂, hcd₂⟩ := T.endpoints_of_mem_edges h2_in
  obtain ⟨h1a, h1b⟩ :=
    (segmentsCross_iff_orient hgp ha hb hc₁ hd₁ hab hcd₁).mp ((edgeCrosses_mk ..).mp h1_cr)
  obtain ⟨h2a, h2b⟩ :=
    (segmentsCross_iff_orient hgp ha hb hc₂ hd₂ hab hcd₂).mp ((edgeCrosses_mk ..).mp h2_cr)
  obtain ⟨_, _, hmem1⟩ := crossParam_mem_openSegment h1a h1b
  obtain ⟨_, _, hmem2⟩ := crossParam_mem_openSegment h2a h2b
  simp only [edgeCrossParam_mk] at heq
  rw [← heq] at hmem2
  by_contra hne
  exact T.edges_noncrossing h1_in h2_in
    ((edgeCrosses_mk ..).mpr (segmentsCross_intro hne ⟨_, hmem1, hmem2⟩))

/-! ### Consecutive Crossed Edges Share a Triangle -/

/-- **Triangle exit lemma along a segment**: if `e₁ = s(c₁, d₁) ∈ T.crossingEdges s(a, b)` has
parameter `t₁`, and `t₁ < t_next ≤ 1`, then the triangle `t = {c₁, d₁, w} ∈ T.tris` entered from
`pt(t₁)` moving toward `b` either has `w = b` (when no crossed edge has parameter `> t₁`) or
exits through a second edge `e_exit ∈ triEdges t ∩ T.crossingEdges s(a, b)` with
`t₁ < edgeCrossParam a b e_exit` and `pt(θ) ∈ convexHull ℝ t` for all `θ ∈ [t₁, θ_exit]`. -/
theorem PlanarTriangulation.tri_exit_along_segment {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b c₁ d₁ : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (h1_mem : s(c₁, d₁) ∈ T.crossingEdges s(a, b)) :
    ∃ w : EuclideanSpace ℝ (Fin 2),
      ({c₁, d₁, w} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      (w = b ∨
        ∃ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2)),
          e₂ ∈ triEdges {c₁, d₁, w} ∧ e₂ ∈ T.crossingEdges s(a, b) ∧
          edgeCrossParam a b s(c₁, d₁) < edgeCrossParam a b e₂ ∧
          ∀ θ : ℝ, edgeCrossParam a b s(c₁, d₁) < θ → θ < edgeCrossParam a b e₂ →
            ∀ e ∈ T.crossingEdges s(a, b), edgeCrossParam a b e ≠ θ) := by
  obtain ⟨h1_in, h1_cr⟩ := (T.mem_crossingEdges_iff).mp h1_mem
  obtain ⟨hc₁, hd₁, hcd₁⟩ := T.endpoints_of_mem_edges h1_in
  obtain ⟨h1a, h1b⟩ :=
    (segmentsCross_iff_orient hgp ha hb hc₁ hd₁ hab hcd₁).mp ((edgeCrosses_mk ..).mp h1_cr)
  obtain ⟨ht₁_pos, ht₁_lt, hp₁_open⟩ := crossParam_mem_openSegment h1a h1b
  let t₁ := crossParam a b c₁ d₁
  let pt : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ (1 - θ) • a + θ • b
  have hp₁_hull : pt t₁ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
      (by linarith) ht₁_pos.le (by ring)
  obtain ⟨t, ht, δ, hδ0, hδ1, hray⟩ :=
    T.exists_tri_eventually_on_ray hp₁_hull (subset_convexHull ℝ _ hb)
  obtain ⟨_, t₀, ht₀, hc₁0, hd₁0⟩ := T.mk_mem_edges_iff.mp h1_in
  have hp₁_t : pt t₁ ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa using hray 0 le_rfl hδ0.le
  obtain ⟨hc₁_t, hd₁_t⟩ :=
    T.endpoints_mem_of_openSegment_mem_convexHull ht₀ ht hc₁0 hd₁0 hcd₁ hp₁_open hp₁_t
  obtain ⟨w, hwc, hwd, ht_eq⟩ := T.exists_third_vertex ht hc₁_t hd₁_t hcd₁
  have ht' : ({c₁, d₁, w} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris := ht_eq ▸ ht
  have hwS : w ∈ S := T.subset_pts _ ht' (by simp)
  have hΔ : orient c₁ d₁ w ≠ 0 := T.orient_ne_zero_of_mem_tris ht'
  refine ⟨w, ht', ?_⟩
  by_cases hwb : w = b
  · exact Or.inl hwb
  · right
    -- Define the 3 affine barycentric coordinate functions along `pt(θ)`.
    let f₁ : ℝ → ℝ := fun θ ↦ orient c₁ d₁ (pt θ) / orient c₁ d₁ w
    let f₂ : ℝ → ℝ := fun θ ↦ orient d₁ w (pt θ) / orient c₁ d₁ w
    let f₃ : ℝ → ℝ := fun θ ↦ orient w c₁ (pt θ) / orient c₁ d₁ w
    have hsum : ∀ θ : ℝ, f₁ θ + f₂ θ + f₃ θ = 1 := fun θ ↦ by
      dsimp only [f₁, f₂, f₃]
      rw [← add_div, ← add_div]
      have hbary := orient_bary_sum c₁ d₁ w (pt θ)
      rw [show orient c₁ d₁ (pt θ) + orient d₁ w (pt θ) + orient w c₁ (pt θ) = orient c₁ d₁ w by
        linarith, div_self hΔ]
    have hmem_iff : ∀ θ : ℝ,
        pt θ ∈ convexHull ℝ ({c₁, d₁, w} : Set (EuclideanSpace ℝ (Fin 2))) ↔
          0 ≤ f₁ θ ∧ 0 ≤ f₂ θ ∧ 0 ≤ f₃ θ := fun θ ↦ by
      rw [mem_convexHull_triple_iff_orient hΔ]
      dsimp only [f₁, f₂, f₃]
      rcases lt_or_gt_of_ne hΔ with hneg | hpos
      · constructor
        · rintro (⟨hp, _⟩ | ⟨_, h2, h3, h1⟩)
          · linarith
          · exact ⟨div_nonneg_of_nonpos h1 hneg.le, div_nonneg_of_nonpos h2 hneg.le,
              div_nonneg_of_nonpos h3 hneg.le⟩
        · rintro ⟨h1, h2, h3⟩
          right
          have hdiv : ∀ x : ℝ, 0 ≤ x / orient c₁ d₁ w → x ≤ 0 := fun x hx ↦ by
            have := mul_nonpos_of_nonneg_of_nonpos hx hneg.le
            rwa [div_mul_cancel₀ _ hneg.ne] at this
          exact ⟨hneg, hdiv _ h2, hdiv _ h3, hdiv _ h1⟩
      · constructor
        · rintro (⟨_, h2, h3, h1⟩ | ⟨hn, _⟩)
          · exact ⟨div_nonneg h1 hpos.le, div_nonneg h2 hpos.le, div_nonneg h3 hpos.le⟩
          · linarith
        · rintro ⟨h1, h2, h3⟩
          left
          have hdiv : ∀ x : ℝ, 0 ≤ x / orient c₁ d₁ w → 0 ≤ x := fun x hx ↦ by
            have := mul_nonneg hx hpos.le
            rwa [div_mul_cancel₀ _ hpos.ne'] at this
          exact ⟨hpos, hdiv _ h2, hdiv _ h3, hdiv _ h1⟩
    have hlin : ∀ (p q : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
        orient p q (pt θ) = (1 - θ) * orient p q a + θ * orient p q b := fun p q θ ↦
      orient_affine_comb p q a b (1 - θ) θ (by ring)
    have hf₁_t₁ : f₁ t₁ = 0 := by
      dsimp only [f₁, t₁, pt]
      have h0 : orient c₁ d₁ ((1 - crossParam a b c₁ d₁) • a + crossParam a b c₁ d₁ • b) = 0 :=
        orient_eq_zero_of_mem_convexHull_pair
          (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ c₁ d₁ hp₁_open)
      rw [h0, zero_div]
    have hf₂_t₁ : 0 < f₂ t₁ := by
      rw [openSegment_eq_image] at hp₁_open
      rcases hp₁_open with ⟨s, ⟨hs0, hs1⟩, hsp⟩
      dsimp only [f₂, t₁, pt]
      rw [← hsp, orient_affine_comb d₁ w c₁ d₁ (1 - s) s (by ring), orient_self_13, mul_zero,
        add_zero, orient_cyclic, orient_cyclic, mul_div_cancel_right₀ _ hΔ]
      linarith
    have hf₃_t₁ : 0 < f₃ t₁ := by
      rw [openSegment_eq_image] at hp₁_open
      rcases hp₁_open with ⟨s, ⟨hs0, hs1⟩, hsp⟩
      dsimp only [f₃, t₁, pt]
      rw [← hsp, orient_affine_comb w c₁ c₁ d₁ (1 - s) s (by ring), orient_self_23, mul_zero,
        zero_add, orient_cyclic, mul_div_cancel_right₀ _ hΔ]
      exact hs0
    -- Compute `pt(t_q)` at `ε = δ`: `(1 - δ) • pt t₁ + δ • b = pt (t₁ + δ * (1 - t₁))`.
    let t_q : ℝ := t₁ + δ * (1 - t₁)
    have htq_gt : t₁ < t_q := by dsimp only [t_q]; nlinarith
    have hpt_q : (1 - δ) • pt t₁ + δ • b = pt t_q := by
      ext i; simp only [pt, t_q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hq_mem : pt t_q ∈ convexHull ℝ ({c₁, d₁, w} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← hpt_q]; simpa [ht_eq] using hray δ hδ0.le le_rfl
    have hf₁_lin : ∀ θ : ℝ, f₁ θ = (θ - t₁) * (orient c₁ d₁ b - orient c₁ d₁ a) / orient c₁ d₁ w :=
      fun θ ↦ by
        have hdiff : f₁ θ - f₁ t₁ =
            (θ - t₁) * (orient c₁ d₁ b - orient c₁ d₁ a) / orient c₁ d₁ w := by
          dsimp only [f₁]
          rw [hlin c₁ d₁ θ, hlin c₁ d₁ t₁, ← sub_div]
          congr 1; ring
        linarith [hf₁_t₁]
    have hslope_pos : 0 < (orient c₁ d₁ b - orient c₁ d₁ a) / orient c₁ d₁ w := by
      have hne_slope : (orient c₁ d₁ b - orient c₁ d₁ a) / orient c₁ d₁ w ≠ 0 := by
        apply div_ne_zero _ hΔ
        intro h0
        have heq : orient c₁ d₁ b = orient c₁ d₁ a := sub_eq_zero.mp h0
        rw [heq] at h1b; nlinarith [sq_nonneg (orient c₁ d₁ a)]
      have hnn := ((hmem_iff t_q).mp hq_mem).1
      rw [hf₁_lin t_q, mul_div_assoc] at hnn
      have hnn' : 0 ≤ (orient c₁ d₁ b - orient c₁ d₁ a) / orient c₁ d₁ w :=
        nonneg_of_mul_nonneg_right hnn (by linarith)
      exact lt_of_le_of_ne hnn' hne_slope.symm
    have hf₁_pos : ∀ θ : ℝ, t₁ < θ → 0 < f₁ θ := fun θ hθ ↦ by
      rw [hf₁_lin θ, mul_div_assoc]
      exact mul_pos (by linarith) hslope_pos
    -- Since `b ∉ {c₁, d₁, w}`, `b ∉ convexHull {c₁, d₁, w}`, so `f₂ 1 < 0 ∨ f₃ 1 < 0`.
    have hb_not : pt 1 ∉ convexHull ℝ ({c₁, d₁, w} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hpt1 : pt 1 = b := by simp [pt]
      rw [hpt1]
      intro hm
      have := T.empty_tri _ ht' b hb (by simpa using hm)
      obtain ⟨_, _, hbc₁, hbd₁⟩ :=
        disjoint_endpoints_of_segmentsCross hgp ha hb hc₁ hd₁ hab hcd₁
          ((edgeCrosses_mk ..).mp h1_cr)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact hbc₁ rfl
      · exact hbd₁ rfl
      · exact hwb rfl
    have hf_neg : f₂ 1 < 0 ∨ f₃ 1 < 0 := by
      by_contra h; push Not at h
      exact hb_not ((hmem_iff 1).mpr ⟨(hf₁_pos 1 ht₁_lt).le, h.1, h.2⟩)
    -- Specialize cleanly to the two exit edges `d₁ w` (`f₂ = 0`) and `w c₁` (`f₃ = 0`)!
    have hf₂_lin : ∀ θ, f₂ θ = (1 - θ) * f₂ 0 + θ * f₂ 1 := fun θ ↦ by
      dsimp only [f₂]; rw [hlin d₁ w θ, hlin d₁ w 0, hlin d₁ w 1]; ring
    have hf₃_lin : ∀ θ, f₃ θ = (1 - θ) * f₃ 0 + θ * f₃ 1 := fun θ ↦ by
      dsimp only [f₃]; rw [hlin w c₁ θ, hlin w c₁ 0, hlin w c₁ 1]; ring
    have hroot : ∀ {φ : ℝ → ℝ}, (∀ θ, φ θ = (1 - θ) * φ 0 + θ * φ 1) →
        0 < φ t₁ → φ 1 < 0 →
        ∃ θ₀ : ℝ, t₁ < θ₀ ∧ θ₀ < 1 ∧ φ θ₀ = 0 ∧
          (∀ θ, t₁ ≤ θ → θ ≤ θ₀ → 0 ≤ φ θ) ∧ (∀ θ, t₁ ≤ θ → θ < θ₀ → 0 < φ θ) := by
      intro φ hφ hpos hneg
      have hdiff : φ t₁ - φ 1 > 0 := by linarith
      let θ₀ := t₁ + (1 - t₁) * (φ t₁ / (φ t₁ - φ 1))
      have hrat0 : 0 < φ t₁ / (φ t₁ - φ 1) := div_pos hpos hdiff
      have hrat1 : φ t₁ / (φ t₁ - φ 1) < 1 := (div_lt_one hdiff).mpr (by linarith)
      have hθ_gt : t₁ < θ₀ := by dsimp only [θ₀]; nlinarith
      have hθ_lt : θ₀ < 1 := by dsimp only [θ₀]; nlinarith
      have hval : ∀ θ, φ θ = ((1 - θ) * φ t₁ + (θ - t₁) * φ 1) / (1 - t₁) := fun θ ↦ by
        rw [hφ θ, hφ t₁]
        field_simp [(show 1 - t₁ ≠ 0 by linarith)]; ring
      have hφ0 : φ θ₀ = 0 := by
        rw [hval θ₀]; dsimp only [θ₀]
        field_simp [(show 1 - t₁ ≠ 0 by linarith), hdiff.ne']; ring
      refine ⟨θ₀, hθ_gt, hθ_lt, hφ0, ?_, ?_⟩
      · intro θ h1' h2'
        rw [hval θ]
        have hnum : 0 ≤ (1 - θ) * φ t₁ + (θ - t₁) * φ 1 := by
          have : (1 - θ) * φ t₁ + (θ - t₁) * φ 1 = (θ₀ - θ) * (φ t₁ - φ 1) := by
            dsimp only [θ₀]; field_simp [hdiff.ne']; ring
          rw [this]; nlinarith
        exact div_nonneg hnum (by linarith)
      · intro θ h1' h2'
        rw [hval θ]
        have hnum : 0 < (1 - θ) * φ t₁ + (θ - t₁) * φ 1 := by
          have : (1 - θ) * φ t₁ + (θ - t₁) * φ 1 = (θ₀ - θ) * (φ t₁ - φ 1) := by
            dsimp only [θ₀]; field_simp [hdiff.ne']; ring
          rw [this]; nlinarith
        exact div_pos hnum (by linarith)
    -- Now pick the smaller exit root between `f₂` and `f₃` (note they cannot be equal since
    -- `f₂ θ = f₃ θ = 0 → f₁ θ = 1 → pt θ = w`, contradicting general position!).
    have hnot_both_zero : ∀ θ : ℝ, t₁ < θ → θ < 1 → ¬ (f₂ θ = 0 ∧ f₃ θ = 0) := by
      rintro θ hθ1 hθ2 ⟨h20, h30⟩
      have h11 : f₁ θ = 1 := by linarith [hsum θ]
      have hpt_w : pt θ = w := by
        have hm := (hmem_iff θ).mpr ⟨by linarith, h20.ge, h30.ge⟩
        rcases mem_convexHull_triple_iff_bary.mp hm with ⟨u₀, u₁, u₂, _, _, _, husum, hpeq⟩
        have hor2 : orient d₁ w (pt θ) = 0 := (div_eq_zero_iff.mp h20).resolve_right hΔ
        have hor3 : orient w c₁ (pt θ) = 0 := (div_eq_zero_iff.mp h30).resolve_right hΔ
        have hu0 : u₀ = 0 := by
          rw [hpeq, orient_bary3 d₁ w c₁ d₁ w husum, orient_self_13, orient_self_23, mul_zero,
            mul_zero, add_zero, add_zero, orient_cyclic, orient_cyclic] at hor2
          exact (mul_eq_zero.mp hor2).resolve_right hΔ
        have hu1 : u₁ = 0 := by
          rw [hpeq, orient_bary3 w c₁ c₁ d₁ w husum, orient_self_23, orient_self_13, mul_zero,
            mul_zero, zero_add, add_zero, orient_cyclic] at hor3
          exact (mul_eq_zero.mp hor3).resolve_right hΔ
        have hu2 : u₂ = 1 := by linarith
        rw [hpeq, hu0, hu1, hu2]; simp
      have hwa : w ≠ a := by
        intro hwa_eq
        have hpt_a : a = (1 - θ) • a + θ • b := hwa_eq.symm.trans hpt_w.symm
        apply hab; ext i
        have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) hpt_a
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; nlinarith
      have h0 : orient a b w = 0 := by
        rw [← hpt_w, hlin a b θ, orient_self_13, orient_self_23]; ring
      exact (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp a ha b hb w hwS
        hab hwa.symm (Ne.symm hwb) h0
    -- Helper using `f₂, f₃` directly (no placeholder!).
    have hfinish : ∀ {p q : EuclideanSpace ℝ (Fin 2)},
        ((p = d₁ ∧ q = w) ∨ (p = w ∧ q = c₁)) →
        ∀ {θ_e : ℝ}, t₁ < θ_e → θ_e < 1 →
        orient p q (pt θ_e) = 0 →
        (∀ θ, t₁ < θ → θ < θ_e → 0 < f₂ θ ∧ 0 < f₃ θ) →
        0 ≤ f₂ θ_e → 0 ≤ f₃ θ_e →
        ∃ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2)),
          e₂ ∈ triEdges {c₁, d₁, w} ∧ e₂ ∈ T.crossingEdges s(a, b) ∧
          edgeCrossParam a b s(c₁, d₁) < edgeCrossParam a b e₂ ∧
          ∀ θ : ℝ, edgeCrossParam a b s(c₁, d₁) < θ → θ < edgeCrossParam a b e₂ →
            ∀ e ∈ T.crossingEdges s(a, b), edgeCrossParam a b e ≠ θ := by
      intro p q hpq_cases θ_e hθ_gt hθ_lt hor0 hstrict hf2e hf3e
      have hp_t : p ∈ ({c₁, d₁, w} : Finset _) := by
        rcases hpq_cases with ⟨hp, _⟩ | ⟨hp, _⟩ <;> rw [hp] <;> simp
      have hq_t : q ∈ ({c₁, d₁, w} : Finset _) := by
        rcases hpq_cases with ⟨_, hq⟩ | ⟨_, hq⟩ <;> rw [hq] <;> simp
      have hpq : p ≠ q := by
        rcases hpq_cases with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rw [hp, hq]
        · exact hwd.symm
        · exact hwc
      have hpS : p ∈ S := T.subset_pts _ ht' hp_t
      have hqS : q ∈ S := T.subset_pts _ ht' hq_t
      have he₂_tri : s(p, q) ∈ triEdges {c₁, d₁, w} := mk_mem_triEdges_iff.mpr ⟨hp_t, hq_t, hpq⟩
      have he₂_in : s(p, q) ∈ T.edges := T.mk_mem_edges_iff.mpr ⟨hpq, _, ht', hp_t, hq_t⟩
      have hpt_e_mem : pt θ_e ∈ convexHull ℝ ({c₁, d₁, w} : Set _) :=
        (hmem_iff θ_e).mpr ⟨(hf₁_pos θ_e hθ_gt).le, hf2e, hf3e⟩
      have hpt_e_open : pt θ_e ∈ openSegment ℝ p q := by
        rcases mem_convexHull_triple_iff_bary.mp hpt_e_mem with
          ⟨u₀, u₁, u₂, hu0, hu1, hu2, husum, hpeq⟩
        have hne_pt_vert : ∀ v ∈ ({c₁, d₁, w} : Finset _), pt θ_e ≠ v := by
          intro v hv heqv
          have hvS : v ∈ S := T.subset_pts _ ht' hv
          have hva : v ≠ a := by
            intro hva_eq
            have hpt_a : a = (1 - θ_e) • a + θ_e • b := hva_eq.symm.trans heqv.symm
            apply hab; ext i
            have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) hpt_a
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; nlinarith
          have hvb : v ≠ b := by
            intro hvb_eq
            have hpt_b : b = (1 - θ_e) • a + θ_e • b := hvb_eq.symm.trans heqv.symm
            apply hab; ext i
            have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) hpt_b
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; nlinarith
          have h0 : orient a b v = 0 := by
            rw [← heqv, hlin a b θ_e, orient_self_13, orient_self_23]; ring
          exact (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp a ha b hb v hvS
            hab hva.symm hvb.symm h0
        rcases hpq_cases with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [hp, hq] at hor0 ⊢
          have hu0_0 : u₀ = 0 := by
            rw [hpeq, orient_bary3 d₁ w c₁ d₁ w husum, orient_self_13, orient_self_23, mul_zero,
              mul_zero, add_zero, add_zero, orient_cyclic, orient_cyclic] at hor0
            exact (mul_eq_zero.mp hor0).resolve_right hΔ
          have hu1_pos : 0 < u₁ := by
            by_contra hle; have hu1_0 : u₁ = 0 := le_antisymm (not_lt.mp hle) hu1
            have hu2_1 : u₂ = 1 := by linarith
            exact hne_pt_vert w (by simp) (by rw [hpeq, hu0_0, hu1_0, hu2_1]; simp)
          have hu2_pos : 0 < u₂ := by
            by_contra hle; have hu2_0 : u₂ = 0 := le_antisymm (not_lt.mp hle) hu2
            have hu1_1 : u₁ = 1 := by linarith
            exact hne_pt_vert d₁ (by simp) (by rw [hpeq, hu0_0, hu2_0, hu1_1]; simp)
          rw [openSegment_eq_image]
          refine ⟨u₂, ⟨hu2_pos, by linarith⟩, ?_⟩
          rw [hpeq, hu0_0, zero_smul, zero_add]
          have : u₁ = 1 - u₂ := by linarith
          rw [this]
        · rw [hp, hq] at hor0 ⊢
          have hu1_0 : u₁ = 0 := by
            rw [hpeq, orient_bary3 w c₁ c₁ d₁ w husum, orient_self_23, orient_self_13, mul_zero,
              mul_zero, zero_add, add_zero, orient_cyclic] at hor0
            exact (mul_eq_zero.mp hor0).resolve_right hΔ
          have hu0_pos : 0 < u₀ := by
            by_contra hle; have hu0_0 : u₀ = 0 := le_antisymm (not_lt.mp hle) hu0
            have hu2_1 : u₂ = 1 := by linarith
            exact hne_pt_vert w (by simp) (by rw [hpeq, hu1_0, hu0_0, hu2_1]; simp)
          have hu2_pos : 0 < u₂ := by
            by_contra hle; have hu2_0 : u₂ = 0 := le_antisymm (not_lt.mp hle) hu2
            have hu0_1 : u₀ = 1 := by linarith
            exact hne_pt_vert c₁ (by simp) (by rw [hpeq, hu1_0, hu2_0, hu0_1]; simp)
          rw [openSegment_eq_image]
          refine ⟨u₀, ⟨hu0_pos, by linarith⟩, ?_⟩
          rw [hpeq, hu1_0, zero_smul, add_zero, add_comm]
          have : u₂ = 1 - u₀ := by linarith
          rw [this]
      have hne_pair : s(a, b) ≠ s(p, q) := by
        intro heq
        have hb_in : b ∈ ({c₁, d₁, w} : Finset _) := by
          rcases Sym2.eq_iff.mp heq with ⟨_, hbq⟩ | ⟨_, hbp⟩
          · exact hbq ▸ hq_t
          · exact hbp ▸ hp_t
        exact hb_not (by
          have hpt1 : pt 1 = b := by simp [pt]
          rw [hpt1]; exact subset_convexHull ℝ _ (by simpa using hb_in))
      have hsc_e₂ : SegmentsCross a b p q :=
        segmentsCross_intro hne_pair
          ⟨pt θ_e, by rw [openSegment_eq_image]; exact ⟨θ_e, ⟨by linarith, hθ_lt⟩, rfl⟩, hpt_e_open⟩
      have he₂_cr : s(p, q) ∈ T.crossingEdges s(a, b) :=
        T.mem_crossingEdges_iff.mpr ⟨he₂_in, (edgeCrosses_mk ..).mpr hsc_e₂⟩
      obtain ⟨_, h2b⟩ := (segmentsCross_iff_orient hgp ha hb hpS hqS hab hpq).mp hsc_e₂
      have hθ_eq : θ_e = edgeCrossParam a b s(p, q) := by
        rw [edgeCrossParam_mk]
        exact eq_crossParam_of_orient_zero h2b hor0
      refine ⟨s(p, q), he₂_tri, he₂_cr, by rw [← hθ_eq]; exact hθ_gt, ?_⟩
      intro θ hθ1 hθ2 e he_cr hparam
      rw [← hθ_eq] at hθ2
      rcases e with ⟨x, y⟩
      obtain ⟨he_in, hcr_xy⟩ := (T.mem_crossingEdges_iff).mp he_cr
      obtain ⟨hxS, hyS, hxy⟩ := T.endpoints_of_mem_edges he_in
      obtain ⟨hxa, hxb⟩ :=
        (segmentsCross_iff_orient hgp ha hb hxS hyS hab hxy).mp ((edgeCrosses_mk ..).mp hcr_xy)
      obtain ⟨_, _, hmem_xy⟩ := crossParam_mem_openSegment hxa hxb
      simp only [edgeCrossParam_mk] at hparam
      rw [hparam] at hmem_xy
      obtain ⟨hf2_gt, hf3_gt⟩ := hstrict θ hθ1 hθ2
      have hf1_gt : 0 < f₁ θ := hf₁_pos θ hθ1
      have hpt_θ_in : pt θ ∈ convexHull ℝ ({c₁, d₁, w} : Set _) :=
        (hmem_iff θ).mpr ⟨hf1_gt.le, hf2_gt.le, hf3_gt.le⟩
      obtain ⟨_, t_e, ht_e, hxe, hye⟩ := T.mk_mem_edges_iff.mp he_in
      obtain ⟨hx_t, hy_t⟩ :=
        T.endpoints_mem_of_openSegment_mem_convexHull ht_e ht' hxe hye hxy hmem_xy
          (by simpa using hpt_θ_in)
      have hxy_zero : orient x y (pt θ) = 0 :=
        orient_eq_zero_of_mem_convexHull_pair
          (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ x y hmem_xy)
      have h1nz : orient c₁ d₁ (pt θ) ≠ 0 := fun h0 ↦ by
        have : f₁ θ = 0 := by dsimp only [f₁]; rw [h0, zero_div]
        linarith
      have h2nz : orient d₁ w (pt θ) ≠ 0 := fun h0 ↦ by
        have : f₂ θ = 0 := by dsimp only [f₂]; rw [h0, zero_div]
        linarith
      have h3nz : orient w c₁ (pt θ) ≠ 0 := fun h0 ↦ by
        have : f₃ θ = 0 := by dsimp only [f₃]; rw [h0, zero_div]
        linarith
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_t hy_t
      rcases hx_t with hx | hx | hx <;> rcases hy_t with hy | hy | hy <;>
        rw [hx, hy] at hxy hxy_zero
      · exact hxy rfl
      · exact h1nz hxy_zero
      · exact h3nz (by rw [orient_swap_12 c₁ w (pt θ)]; linarith)
      · exact h1nz (by rw [orient_swap_12 d₁ c₁ (pt θ)]; linarith)
      · exact hxy rfl
      · exact h2nz hxy_zero
      · exact h3nz hxy_zero
      · exact h2nz (by rw [orient_swap_12 w d₁ (pt θ)]; linarith)
      · exact hxy rfl
    -- Case split on whether `f₂ 1 < 0` and/or `f₃ 1 < 0`.
    by_cases h2neg : f₂ 1 < 0
    · obtain ⟨θ₂, hθ₂_gt, hθ₂_lt, h2_0, h2_nn, h2_pos⟩ := hroot hf₂_lin hf₂_t₁ h2neg
      by_cases h3neg : f₃ 1 < 0
      · obtain ⟨θ₃, hθ₃_gt, hθ₃_lt, h3_0, h3_nn, h3_pos⟩ := hroot hf₃_lin hf₃_t₁ h3neg
        by_cases hcmp : θ₂ ≤ θ₃
        · have hne23 : θ₂ ≠ θ₃ := fun h ↦ hnot_both_zero θ₂ hθ₂_gt hθ₂_lt ⟨h2_0, h ▸ h3_0⟩
          have hlt23 : θ₂ < θ₃ := lt_of_le_of_ne hcmp hne23
          exact hfinish (Or.inl ⟨rfl, rfl⟩) hθ₂_gt hθ₂_lt
            ((div_eq_zero_iff.mp h2_0).resolve_right hΔ)
            (fun θ h1' h2' ↦ ⟨h2_pos θ h1'.le h2', h3_pos θ h1'.le (h2'.trans hlt23)⟩)
            h2_0.ge (h3_nn θ₂ hθ₂_gt.le hcmp)
        · have hlt32 : θ₃ < θ₂ := not_le.mp hcmp
          exact hfinish (Or.inr ⟨rfl, rfl⟩) hθ₃_gt hθ₃_lt
            ((div_eq_zero_iff.mp h3_0).resolve_right hΔ)
            (fun θ h1' h2' ↦ ⟨h2_pos θ h1'.le (h2'.trans hlt32), h3_pos θ h1'.le h2'⟩)
            (h2_nn θ₃ hθ₃_gt.le hlt32.le) h3_0.ge
      · have h3_pos_lt1 : ∀ θ, t₁ ≤ θ → θ < 1 → 0 < f₃ θ := fun θ h1' h2' ↦ by
          have h3ge : 0 ≤ f₃ 1 := not_lt.mp h3neg
          have hval : f₃ θ = ((1 - θ) * f₃ t₁ + (θ - t₁) * f₃ 1) / (1 - t₁) := by
            rw [hf₃_lin θ, hf₃_lin t₁]; field_simp [(show 1 - t₁ ≠ 0 by linarith)]; ring
          rw [hval]; exact div_pos (by nlinarith) (by linarith)
        exact hfinish (Or.inl ⟨rfl, rfl⟩) hθ₂_gt hθ₂_lt
          ((div_eq_zero_iff.mp h2_0).resolve_right hΔ)
          (fun θ h1' h2' ↦ ⟨h2_pos θ h1'.le h2', h3_pos_lt1 θ h1'.le (h2'.trans hθ₂_lt)⟩)
          h2_0.ge (h3_pos_lt1 θ₂ hθ₂_gt.le hθ₂_lt).le
    · have h3neg : f₃ 1 < 0 := hf_neg.resolve_left h2neg
      obtain ⟨θ₃, hθ₃_gt, hθ₃_lt, h3_0, h3_nn, h3_pos⟩ := hroot hf₃_lin hf₃_t₁ h3neg
      have h2_pos_lt1 : ∀ θ, t₁ ≤ θ → θ < 1 → 0 < f₂ θ := fun θ h1' h2' ↦ by
        have h2ge : 0 ≤ f₂ 1 := not_lt.mp h2neg
        have hval : f₂ θ = ((1 - θ) * f₂ t₁ + (θ - t₁) * f₂ 1) / (1 - t₁) := by
          rw [hf₂_lin θ, hf₂_lin t₁]; field_simp [(show 1 - t₁ ≠ 0 by linarith)]; ring
        rw [hval]; exact div_pos (by nlinarith) (by linarith)
      exact hfinish (Or.inr ⟨rfl, rfl⟩) hθ₃_gt hθ₃_lt
        ((div_eq_zero_iff.mp h3_0).resolve_right hΔ)
        (fun θ h1' h2' ↦ ⟨h2_pos_lt1 θ h1'.le (h2'.trans hθ₃_lt), h3_pos θ h1'.le h2'⟩)
        (h2_pos_lt1 θ₃ hθ₃_gt.le hθ₃_lt).le h3_0.ge

/-- **Consecutive crossed edges share a triangle**: if `e₁, e₂ ∈ T.crossingEdges s(a, b)` satisfy
`edgeCrossParam a b e₁ < edgeCrossParam a b e₂` with no crossed edge strictly between them, then
there is a triangle `t ∈ T.tris` containing both `e₁` and `e₂`. -/
theorem PlanarTriangulation.consecutive_crossing_share_tri
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h1 : e₁ ∈ T.crossingEdges s(a, b)) (h2 : e₂ ∈ T.crossingEdges s(a, b))
    (hlt : edgeCrossParam a b e₁ < edgeCrossParam a b e₂)
    (hgap : ∀ e ∈ T.crossingEdges s(a, b),
      ¬ (edgeCrossParam a b e₁ < edgeCrossParam a b e ∧
        edgeCrossParam a b e < edgeCrossParam a b e₂)) :
    ∃ t ∈ T.tris, e₁ ∈ triEdges t ∧ e₂ ∈ triEdges t := by
  rcases e₁ with ⟨c₁, d₁⟩
  obtain ⟨w, hw_tri, hw_cases⟩ := T.tri_exit_along_segment hgp ha hb hab h1
  obtain ⟨h1_in, h1_cr⟩ := (T.mem_crossingEdges_iff).mp h1
  obtain ⟨hc₁, hd₁, hcd₁⟩ := T.endpoints_of_mem_edges h1_in
  have he1_tri : s(c₁, d₁) ∈ triEdges {c₁, d₁, w} :=
    mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hcd₁⟩
  rcases hw_cases with hwb | ⟨e_ex, hex_tri, hex_cr, hex_gt, hex_gap⟩
  · -- Impossible: if `w = b`, `e₂`'s crossing point lies in `openSegment (pt t₁) b ⊆ {c₁, d₁, b}`,
    -- contradicting that `e₂` is a crossing edge (its endpoints are disjoint from `{a, b}`)!
    rw [hwb] at hw_tri he1_tri
    exfalso
    rcases e₂ with ⟨c₂, d₂⟩
    obtain ⟨h2_in, h2_cr⟩ := (T.mem_crossingEdges_iff).mp h2
    obtain ⟨hc₂, hd₂, hcd₂⟩ := T.endpoints_of_mem_edges h2_in
    obtain ⟨h1a, h1b⟩ :=
      (segmentsCross_iff_orient hgp ha hb hc₁ hd₁ hab hcd₁).mp ((edgeCrosses_mk ..).mp h1_cr)
    obtain ⟨h2a, h2b⟩ :=
      (segmentsCross_iff_orient hgp ha hb hc₂ hd₂ hab hcd₂).mp ((edgeCrosses_mk ..).mp h2_cr)
    obtain ⟨ht1_0, ht1_1, hp1_open⟩ := crossParam_mem_openSegment h1a h1b
    obtain ⟨ht2_0, ht2_1, hp2_open⟩ := crossParam_mem_openSegment h2a h2b
    let t₁ := crossParam a b c₁ d₁
    let t₂ := crossParam a b c₂ d₂
    simp only [edgeCrossParam_mk] at hlt
    have hp1_tri : (1 - t₁) • a + t₁ • b ∈ convexHull ℝ ({c₁, d₁, b} : Set _) :=
      convexHull_mono (s := ({c₁, d₁} : Set _)) (by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
          tauto)
        (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ c₁ d₁ hp1_open)
    have hb_tri : b ∈ convexHull ℝ ({c₁, d₁, b} : Set _) := subset_convexHull ℝ _ (by simp)
    have hp2_tri : (1 - t₂) • a + t₂ • b ∈ convexHull ℝ ({c₁, d₁, b} : Set _) := by
      let α := (t₂ - t₁) / (1 - t₁)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
      have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hcomb := convex_convexHull ℝ ({c₁, d₁, b} : Set _) hp1_tri hb_tri
        (show 0 ≤ 1 - α by linarith) hα0 (by ring)
      convert hcomb using 1
      ext i; simp only [α, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [(show 1 - t₁ ≠ 0 by linarith)]; ring
    obtain ⟨_, t_e, ht_e, hc2e, hd2e⟩ := T.mk_mem_edges_iff.mp h2_in
    obtain ⟨hc2_in, hd2_in⟩ :=
      T.endpoints_mem_of_openSegment_mem_convexHull ht_e hw_tri hc2e hd2e hcd₂ hp2_open
        (by simpa using hp2_tri)
    obtain ⟨_, _, hbc₂, hbd₂⟩ :=
      disjoint_endpoints_of_segmentsCross hgp ha hb hc₂ hd₂ hab hcd₂ ((edgeCrosses_mk ..).mp h2_cr)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc2_in hd2_in
    have hne12 : s(c₂, d₂) ≠ s(c₁, d₁) := by
      intro h
      have heq := congrArg (edgeCrossParam a b) h
      simp only [edgeCrossParam_mk] at heq
      linarith
    rcases hc2_in with rfl | rfl | rfl <;> rcases hd2_in with rfl | rfl | rfl
    · exact hcd₂ rfl
    · exact hne12 rfl
    · exact hbd₂ rfl
    · exact hne12 Sym2.eq_swap
    · exact hcd₂ rfl
    · exact hbd₂ rfl
    · exact hbc₂ rfl
    · exact hbc₂ rfl
    · exact hcd₂ rfl
  · -- Compare `edgeCrossParam a b e_ex` and `edgeCrossParam a b e₂`.
    have heq_param : edgeCrossParam a b e_ex = edgeCrossParam a b e₂ := by
      rcases lt_trichotomy (edgeCrossParam a b e_ex) (edgeCrossParam a b e₂) with h | h | h
      · exact False.elim (hgap e_ex hex_cr ⟨hex_gt, h⟩)
      · exact h
      · exact False.elim (hex_gap (edgeCrossParam a b e₂) hlt h e₂ h2 rfl)
    have heq : e_ex = e₂ :=
      T.edgeCrossParam_injOn_crossingEdges hgp ha hb hab hex_cr h2 heq_param
    exact ⟨{c₁, d₁, w}, hw_tri, he1_tri, heq ▸ hex_tri⟩

/-! ### Sorted Crossing Sequence and Theorem 1 -/

/-- The list of edges of `T` crossed by `s(a, b)`, sorted in non-decreasing order of
`edgeCrossParam a b`. -/
noncomputable def PlanarTriangulation.crossingSeq {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) (a b : EuclideanSpace ℝ (Fin 2)) :
    List (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (T.crossingEdges s(a, b)).toList.mergeSort (fun e₁ e₂ ↦
    decide (edgeCrossParam a b e₁ ≤ edgeCrossParam a b e₂))

theorem PlanarTriangulation.crossingSeq_length {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) (a b : EuclideanSpace ℝ (Fin 2)) :
    (T.crossingSeq a b).length = T.crossingCount s(a, b) := by
  classical
  simp [PlanarTriangulation.crossingSeq, PlanarTriangulation.crossingCount_eq_card_crossingEdges]

theorem PlanarTriangulation.mem_crossingSeq_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) {a b : EuclideanSpace ℝ (Fin 2)}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ T.crossingSeq a b ↔ e ∈ T.crossingEdges s(a, b) := by
  classical
  simp [PlanarTriangulation.crossingSeq, List.mem_mergeSort]

theorem PlanarTriangulation.crossingSeq_nodup {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) (a b : EuclideanSpace ℝ (Fin 2)) :
    (T.crossingSeq a b).Nodup := by
  classical
  exact (List.Perm.nodup_iff (List.mergeSort_perm _ _)).mpr (Finset.nodup_toList _)

theorem PlanarTriangulation.crossingSeq_pairwise_lt {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (T.crossingSeq a b).Pairwise (fun e₁ e₂ ↦ edgeCrossParam a b e₁ < edgeCrossParam a b e₂) := by
  classical
  have hle : (T.crossingSeq a b).Pairwise
      (fun e₁ e₂ ↦ edgeCrossParam a b e₁ ≤ edgeCrossParam a b e₂) := by
    have hp := List.pairwise_mergeSort
      (le := fun e₁ e₂ ↦ decide (edgeCrossParam a b e₁ ≤ edgeCrossParam a b e₂))
      (fun x y z hxy hyz ↦ by
        simp only [decide_eq_true_eq] at hxy hyz ⊢; exact le_trans hxy hyz)
      (fun x y ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      (T.crossingEdges s(a, b)).toList
    exact hp.imp (fun {x y} h ↦ of_decide_eq_true h)
  have hnd := T.crossingSeq_nodup a b
  have hmem : ∀ e ∈ T.crossingSeq a b, e ∈ T.crossingEdges s(a, b) :=
    fun e he ↦ (T.mem_crossingSeq_iff).mp he
  have hcomb : (T.crossingSeq a b).Pairwise
      (fun e₁ e₂ ↦ edgeCrossParam a b e₁ ≤ edgeCrossParam a b e₂ ∧ e₁ ≠ e₂ ∧
        e₁ ∈ T.crossingEdges s(a, b) ∧ e₂ ∈ T.crossingEdges s(a, b)) := by
    have h1 := List.Pairwise.and hle hnd
    have h2 : (T.crossingSeq a b).Pairwise
        (fun e₁ e₂ ↦ e₁ ∈ T.crossingEdges s(a, b) ∧ e₂ ∈ T.crossingEdges s(a, b)) :=
      List.pairwise_iff_forall_sublist.mpr fun {x y} hsub ↦
        ⟨hmem x (hsub.subset (by simp)), hmem y (hsub.subset (by simp))⟩
    exact (List.Pairwise.and h1 h2).imp (fun ⟨⟨h1', h2'⟩, h3', h4'⟩ ↦ ⟨h1', h2', h3', h4'⟩)
  exact hcomb.imp fun {x y} ⟨hxy, hne, hx, hy⟩ ↦
    lt_of_le_of_ne hxy
      (fun heq ↦ hne (T.edgeCrossParam_injOn_crossingEdges hgp ha hb hab hx hy heq))

/-- **Theorem 1 (`\label{t:cross}`, `main.tex:189-196`)**: if a parallel flip takes `T` to `T'`
and `s = s(a, b)` has endpoints in `S`, then `⌊χ(s, T) / 2⌋ ≤ χ(s, T')`. -/
theorem parallelFlip_crossingCount_ge_half {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) :
    T.crossingCount s(a, b) / 2 ≤ T'.crossingCount s(a, b) := by
  classical
  by_cases hab : a = b
  · subst hab
    have h0 : T.crossingCount s(a, a) = 0 := by
      rw [PlanarTriangulation.crossingCount_eq_card_crossingEdges, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases e with ⟨c, d⟩
      obtain ⟨he_in, he_cr⟩ := T.mem_crossingEdges_iff.mp he
      obtain ⟨hcS, hdS, hcd⟩ := T.endpoints_of_mem_edges he_in
      rcases ((edgeCrosses_mk ..).mp he_cr).exists_inter with ⟨z, hz, hcd_z⟩
      rw [openSegment_same, Set.mem_singleton_iff] at hz
      rw [hz] at hcd_z
      have hac : a ≠ c := by
        intro hac_eq; rw [hac_eq, openSegment_eq_image] at hcd_z
        rcases hcd_z with ⟨t, ⟨ht0, _⟩, ht_eq⟩
        apply hcd; ext i
        have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) ht_eq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; nlinarith
      have had : a ≠ d := by
        intro had_eq; rw [had_eq, openSegment_eq_image] at hcd_z
        rcases hcd_z with ⟨t, ⟨_, ht1⟩, ht_eq⟩
        apply hcd; ext i
        have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) ht_eq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; nlinarith
      have hor0 : orient c d a = 0 :=
        orient_eq_zero_of_mem_convexHull_pair
          (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ c d hcd_z)
      exact (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp c hcS d hdS a ha
        hcd hac.symm had.symm hor0
    omega
  · let L := T.crossingSeq a b
    have hlen : L.length = T.crossingCount s(a, b) := T.crossingSeq_length a b
    have hpw := T.crossingSeq_pairwise_lt hgp ha hb hab
    have hnd := T.crossingSeq_nodup a b
    have hlt_idx : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i < j →
        edgeCrossParam a b L[i] < edgeCrossParam a b L[j] := fun {i j} hi hj hij ↦
      List.pairwise_iff_getElem.mp hpw i j hi hj hij
    -- Each adjacent pair `(L[2k], L[2k+1])` shares a triangle of `T`, so at least one stays.
    have hex_keep : ∀ k : Fin (L.length / 2),
        ∃ e : Sym2 (EuclideanSpace ℝ (Fin 2)),
          (e = L[2 * k.val]'(by omega) ∨ e = L[2 * k.val + 1]'(by omega)) ∧
          e ∈ T'.crossingEdges s(a, b) := by
      intro k
      have hk0 : 2 * k.val < L.length := by omega
      have hk1 : 2 * k.val + 1 < L.length := by omega
      let e₀ := L[2 * k.val]'hk0
      let e₁ := L[2 * k.val + 1]'hk1
      have he₀_cr : e₀ ∈ T.crossingEdges s(a, b) :=
        (T.mem_crossingSeq_iff).mp (List.getElem_mem hk0)
      have he₁_cr : e₁ ∈ T.crossingEdges s(a, b) :=
        (T.mem_crossingSeq_iff).mp (List.getElem_mem hk1)
      have hlt01 : edgeCrossParam a b e₀ < edgeCrossParam a b e₁ := hlt_idx hk0 hk1 (by omega)
      have hgap : ∀ e ∈ T.crossingEdges s(a, b),
          ¬ (edgeCrossParam a b e₀ < edgeCrossParam a b e ∧
            edgeCrossParam a b e < edgeCrossParam a b e₁) := by
        intro e he ⟨hgt, hlt⟩
        have he_L : e ∈ L := (T.mem_crossingSeq_iff).mpr he
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he_L
        by_cases hle : idx ≤ 2 * k.val
        · rcases eq_or_lt_of_le hle with rfl | hlt'
          · exact lt_irrefl _ hgt
          · exact lt_asymm hgt (hlt_idx hidx hk0 hlt')
        · have hge : 2 * k.val + 1 ≤ idx := by omega
          rcases eq_or_lt_of_le hge with rfl | hlt'
          · exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hlt_idx hk1 hidx hlt')
      obtain ⟨t, ht, h0t, h1t⟩ :=
        T.consecutive_crossing_share_tri hgp ha hb hab he₀_cr he₁_cr hlt01 hgap
      have hne01 : e₀ ≠ e₁ := fun h ↦ lt_irrefl _ (h ▸ hlt01)
      by_cases h0_in : e₀ ∈ T'.edges
      · exact ⟨e₀, Or.inl rfl,
          T'.mem_crossingEdges_iff.mpr ⟨h0_in, (T.mem_crossingEdges_iff.mp he₀_cr).2⟩⟩
      · have h1_in : e₁ ∈ T'.edges := by
          by_contra h1_not
          exact hne01 (hpf.eq_of_not_mem_edges ht h0t h1t h0_in h1_not)
        exact ⟨e₁, Or.inr rfl,
          T'.mem_crossingEdges_iff.mpr ⟨h1_in, (T.mem_crossingEdges_iff.mp he₁_cr).2⟩⟩
    choose f hf_eq hf_mem using hex_keep
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      have hidx_eq : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
          L[i] = L[j] → i = j := fun hi hj h ↦ (List.Nodup.getElem_inj_iff hnd).mp h
      rcases hf_eq k₁ with h1 | h1 <;> rcases hf_eq k₂ with h2 | h2
      · have := hidx_eq (by omega) (by omega) (h1.symm.trans (heq.trans h2)); ext; omega
      · have := hidx_eq (by omega) (by omega) (h1.symm.trans (heq.trans h2)); ext; omega
      · have := hidx_eq (by omega) (by omega) (h1.symm.trans (heq.trans h2)); ext; omega
      · have := hidx_eq (by omega) (by omega) (h1.symm.trans (heq.trans h2)); ext; omega
    have hcard : Fintype.card (Fin (L.length / 2)) ≤ (T'.crossingEdges s(a, b)).card := by
      have hsub : Finset.univ.image f ⊆ T'.crossingEdges s(a, b) := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
        exact hf_mem k
      calc Fintype.card (Fin (L.length / 2))
          = (Finset.univ : Finset (Fin (L.length / 2))).card := rfl
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (T'.crossingEdges s(a, b)).card := Finset.card_le_card hsub
    simpa [hlen, PlanarTriangulation.crossingCount_eq_card_crossingEdges] using hcard

/-! ### Iterated Path Bounds (`main.tex:198`) and Logarithmic Lower Bound (`main.tex:269`) -/

/-- Iterated crossing-number bound along any parallel flip path of length `ℓ`:
`χ(s(a, b), T₀) + 1 ≤ 2 ^ ℓ * (χ(s(a, b), Tℓ) + 1)`. -/
theorem flipPath_crossingCount_bound {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) :
    T₀.crossingCount s(a, b) + 1 ≤ 2 ^ ℓ * (Tℓ.crossingCount s(a, b) + 1) := by
  induction ℓ generalizing Tℓ with
  | zero =>
    have heq : T₀ = Tℓ := P.start_eq.symm.trans P.end_eq
    subst heq; simp
  | succ ℓ ih =>
    let T_prev := P.tri ⟨ℓ, by omega⟩
    have hpref := ih (P.take ℓ (Nat.le_succ ℓ))
    have hstep : IsParallelFlip T_prev Tℓ := by
      have h := P.step (Fin.last ℓ)
      have h1 : (Fin.last ℓ : Fin (ℓ + 1)).castSucc = ⟨ℓ, by omega⟩ := rfl
      have h2 : (Fin.last ℓ : Fin (ℓ + 1)).succ = Fin.last (ℓ + 1) := by ext; simp
      rwa [h1, h2, P.end_eq] at h
    have hhalf := parallelFlip_crossingCount_ge_half hgp hstep ha hb
    have h1 : T_prev.crossingCount s(a, b) + 1 ≤ 2 * (Tℓ.crossingCount s(a, b) + 1) := by omega
    calc T₀.crossingCount s(a, b) + 1
        ≤ 2 ^ ℓ * (T_prev.crossingCount s(a, b) + 1) := hpref
      _ ≤ 2 ^ ℓ * (2 * (Tℓ.crossingCount s(a, b) + 1)) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (ℓ + 1) * (Tℓ.crossingCount s(a, b) + 1) := by ring

/-- An edge in `T.edges` has crossing count `0` with `T`. -/
theorem PlanarTriangulation.crossingCount_eq_zero_of_mem_edges
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (T : PlanarTriangulation S)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ T.edges) :
    T.crossingCount e = 0 := by
  rw [PlanarTriangulation.crossingCount_eq_card_crossingEdges, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨hf_in, hcr⟩ := T.mem_crossingEdges_iff.mp hf
  exact T.edges_noncrossing he hf_in hcr

/-- **SAT variable pruning bound from start (`main.tex:198`)**: if `s(a, b)` appears at step `i`
of a parallel flip path `P : FlipPath T₀ Tℓ ℓ`, then `χ(s(a, b), T₀) < 2 ^ i`. -/
theorem flipPath_crossingCount_lt_two_pow_left {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ)
    (i : Fin (ℓ + 1)) {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S)
    (he : s(a, b) ∈ (P.tri i).edges) :
    T₀.crossingCount s(a, b) < 2 ^ (i : ℕ) := by
  have h := flipPath_crossingCount_bound hgp (P.take i.val (Nat.lt_succ_iff.mp i.isLt)) ha hb
  have h0 : (P.tri i).crossingCount s(a, b) = 0 :=
    (P.tri i).crossingCount_eq_zero_of_mem_edges he
  rw [h0] at h
  omega

/-- **SAT variable pruning bound from target (`main.tex:198`)**: if `s(a, b)` appears at step `i`
of a parallel flip path `P : FlipPath T₀ Tℓ ℓ`, then `χ(s(a, b), Tℓ) < 2 ^ (ℓ - i)`. -/
theorem flipPath_crossingCount_lt_two_pow_right {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ)
    (i : Fin (ℓ + 1)) {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S)
    (he : s(a, b) ∈ (P.tri i).edges) :
    Tℓ.crossingCount s(a, b) < 2 ^ (ℓ - (i : ℕ)) := by
  have h := flipPath_crossingCount_bound hgp
    ((P.drop i.val (Nat.lt_succ_iff.mp i.isLt)).symm hgp) ha hb
  have h0 : (P.tri i).crossingCount s(a, b) = 0 :=
    (P.tri i).crossingCount_eq_zero_of_mem_edges he
  rw [h0] at h
  omega

/-- **Logarithmic edge-insertion lower bound (`main.tex:269`)**: whenever `s(a, b)` is reachable
from `T₀`, `⌈log₂(χ(s(a, b), T₀) + 1)⌉ ≤ b(s(a, b), T₀)`. -/
theorem edgeInsertionDist_ge_clog_two {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T₀ : PlanarTriangulation S} {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S)
    (hreach : ∃ ℓ, ∃ T' : PlanarTriangulation S, s(a, b) ∈ T'.edges ∧ Nonempty (FlipPath T₀ T' ℓ)) :
    Nat.clog 2 (T₀.crossingCount s(a, b) + 1) ≤ edgeInsertionDist T₀ s(a, b) := by
  obtain ⟨T', he', ⟨P⟩⟩ := exists_shortest_edgeInsertion hreach
  have h := flipPath_crossingCount_bound hgp P ha hb
  rw [T'.crossingCount_eq_zero_of_mem_edges he', zero_add, mul_one] at h
  exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr h

end Papers.arxiv_2603_21293
