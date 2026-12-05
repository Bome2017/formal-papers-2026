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

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Dedup
public import Papers.arxiv_2603_21293.CrossingBound

/-!
# SAT Formulations for Parallel Flip Paths and Reconfiguration Solutions

This module formalizes the propositional CNF SAT encodings of Sections 2.1 and 2.2 of `main.tex`
(`main.tex:151-208`) over `CslibFrontier.Logics.Propositional.CNF` (`Cslib.Logic.PL.CNF`):

1. **Path SAT formulation** (`\ref{s:satDistance}`, `main.tex:151-180`): edge variables `e`,
   empty-convex-quadrilateral flip variables `f(u, v, u₂, v₂, i)`, and all five clause families
   (Start and target, Flips need edges, Flips keep edges, Flips flip edges, Edge changes require
   flips), with soundness and completeness (`pathSAT_satisfiable_iff`).
2. **Variable elimination and Theorem 1 pruning** (`main.tex:183-199`): generic false-fixing
   variable elimination (`eliminateVars`) and crossing-number pruning
   (`prunedPathSAT_satisfiable_iff`).
3. **Solution SAT formulation** (`\ref{s:satSolution}`, `main.tex:203-208`): shared center-edge
   variables via `Cslib.Logic.PL.CNF.relabel` (`solutionSAT_satisfiable_iff`).

## Main definitions

* `Papers.arxiv_2603_21293.PathSATVar`, `Papers.arxiv_2603_21293.pathSAT`: Path SAT encoding.
* `Papers.arxiv_2603_21293.eliminateVars`, `Papers.arxiv_2603_21293.prunedPathSAT`: variable
  elimination and Theorem 1 crossing-number pruning.
* `Papers.arxiv_2603_21293.SolutionSATVar`, `Papers.arxiv_2603_21293.solutionSAT`: Solution SAT
  encoding with shared center edge variables.

## Main results

* `Papers.arxiv_2603_21293.pathSAT_satisfiable_iff`: soundness and completeness of Path SAT.
* `Papers.arxiv_2603_21293.prunedPathSAT_satisfiable_iff`: Theorem 1 pruning preserves
  satisfiability.
* `Papers.arxiv_2603_21293.solutionSAT_satisfiable_iff`: soundness and completeness of Solution
  SAT (`0 < I.numInputs`).
-/

public section

namespace Papers.arxiv_2603_21293

open Cslib.Logic.PL EuclideanGeometry Set

/-! ### Candidate Edges and Empty Convex Quadrilateral Flip Pairs -/

/-- All unordered pairs of distinct points in `S` (the domain of SAT edge variables). -/
noncomputable def allEdges (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact ((S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ s(p.1, p.2))

/-- Membership characterization for `allEdges`. -/
theorem mem_allEdges_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} :
    e ∈ allEdges S ↔ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ e = s(u, v) := by
  classical
  unfold allEdges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, hne⟩, rfl⟩; exact ⟨u, hu, v, hv, hne, rfl⟩
  · rintro ⟨u, hu, v, hv, hne, rfl⟩; exact ⟨u, v, ⟨⟨hu, hv⟩, hne⟩, rfl⟩

/-- Explicit pair membership characterization for `allEdges`. -/
theorem mk_mem_allEdges_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} :
    s(u, v) ∈ allEdges S ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  rw [mem_allEdges_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hab, h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩; exact ⟨u, hu, v, hv, huv, rfl⟩

/-- Every edge of a triangulation of `S` belongs to `allEdges S`. -/
theorem PlanarTriangulation.edges_subset_allEdges {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) : T.edges ⊆ allEdges S := by
  intro e he
  rcases e with ⟨u, v⟩
  exact mk_mem_allEdges_iff.mpr (T.endpoints_of_mem_edges he)

/-- Predicate stating that `(d₁, d₂)` are the diagonals of an empty convex quadrilateral in `S`,
ordered from old diagonal `d₁ = s(u, v)` to new diagonal `d₂ = s(u₂, v₂)` (`main.tex:164`). -/
@[expose] def IsFlipQuad (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (d₁ d₂ : Sym2 (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ u v u₂ v₂ : EuclideanSpace ℝ (Fin 2),
    d₁ = s(u, v) ∧ d₂ = s(u₂, v₂) ∧ IsEmptyConvexQuad S u u₂ v v₂

/-- The four boundary edges `{s(u, u₂), s(u, v₂), s(v, u₂), s(v, v₂)}` of the quadrilateral with
diagonals `d₁ = s(u, v)` and `d₂ = s(u₂, v₂)`. -/
noncomputable def quadBoundary (d₁ d₂ : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact Sym2.lift
    ⟨fun u v ↦ Sym2.lift
      ⟨fun u₂ v₂ ↦ {s(u, u₂), s(u, v₂), s(v, u₂), s(v, v₂)},
        fun u₂ v₂ ↦ by ext x; simp [or_comm, or_left_comm]⟩ d₂,
      fun u v ↦ by
        rcases d₂ with ⟨u₂, v₂⟩
        ext x; simp [or_comm, or_left_comm, or_assoc]⟩ d₁

/-- Unfolding `quadBoundary` on explicit diagonals. -/
theorem quadBoundary_mk (u v u₂ v₂ : EuclideanSpace ℝ (Fin 2)) :
    quadBoundary s(u, v) s(u₂, v₂) = {s(u, u₂), s(u, v₂), s(v, u₂), s(v, v₂)} := by
  classical
  rfl

/-- All ordered diagonal pairs `(d₁, d₂)` of empty convex quadrilaterals in `S`. -/
noncomputable def flipQuads (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2)) × Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (allEdges S ×ˢ allEdges S).filter (fun q ↦ IsFlipQuad S q.1 q.2)

private lemma endpoints_ne_of_segmentsCross {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {u v u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ S) (hv : v ∈ S) (hu₂ : u₂ ∈ S) (hv₂ : v₂ ∈ S)
    (hcr : SegmentsCross u v u₂ v₂) : u ≠ v ∧ u₂ ≠ v₂ := by
  have h1 : ∀ {a b c d : EuclideanSpace ℝ (Fin 2)},
      a ∈ S → b ∈ S → c ∈ S → d ∈ S → SegmentsCross a b c d → a ≠ b := by
    rintro a b c d ha _ hc hd hsc rfl
    obtain ⟨z, hz1, hz2⟩ := hsc.exists_inter
    rw [openSegment_same] at hz1
    have haz : z = a := hz1
    subst z
    by_cases hcd : c = d
    · subst d
      rw [openSegment_same] at hz2
      have hac : a = c := hz2
      subst c
      exact hsc.ne_pair rfl
    · have hnot_end : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ≠ y → x ∉ openSegment ℝ x y := by
        intro x y hxy hmem
        rw [openSegment_eq_image] at hmem
        rcases hmem with ⟨t, ⟨ht0, _⟩, ht_eq⟩
        dsimp only at ht_eq
        have hzero : t • (y - x) = 0 := by
          ext i
          have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) ht_eq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
            smul_eq_mul] at hi ⊢
          linarith
        exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left ht0.ne')).symm
      have ha_c : a ≠ c := fun h ↦ by subst h; exact hnot_end hcd hz2
      have ha_d : a ≠ d := fun h ↦ by
        subst h; exact hnot_end (Ne.symm hcd) (openSegment_symm ℝ c a ▸ hz2)
      have h0 : orient c d a = 0 := orient_eq_zero_of_mem_convexHull_pair
        (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ c d hz2)
      exact (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp c hc d hd a ha hcd ha_c.symm
        ha_d.symm h0
  exact ⟨h1 hu hv hu₂ hv₂ hcr, h1 hu₂ hv₂ hu hv hcr.symm⟩

/-- Under affine general position, `(d₁, d₂) ∈ flipQuads S ↔ IsFlipQuad S d₁ d₂`. -/
theorem mem_flipQuads_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {q : Sym2 (EuclideanSpace ℝ (Fin 2)) × Sym2 (EuclideanSpace ℝ (Fin 2))} :
    q ∈ flipQuads S ↔ IsFlipQuad S q.1 q.2 := by
  classical
  unfold flipQuads
  rw [Finset.mem_filter, Finset.mem_product]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨u, v, u₂, v₂, h1, h2, hu, hu₂, hv, hv₂, hcr, _⟩
    obtain ⟨huv, hu₂v₂⟩ := endpoints_ne_of_segmentsCross hgp hu hv hu₂ hv₂ hcr
    exact ⟨h1 ▸ mk_mem_allEdges_iff.mpr ⟨hu, hv, huv⟩,
      h2 ▸ mk_mem_allEdges_iff.mpr ⟨hu₂, hv₂, hu₂v₂⟩⟩

/-- Any convex quadrilateral with crossing diagonals `u v` and `x y` is covered by the two
triangles `{u, v, x}` and `{u, v, y}`. -/
theorem convexHull_quad_subset_union {u v x y : EuclideanSpace ℝ (Fin 2)}
    (hcr : SegmentsCross u v x y) :
    convexHull ℝ ({u, x, v, y} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ ({u, v, x} : Set (EuclideanSpace ℝ (Fin 2))) ∪
        convexHull ℝ ({u, v, y} : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨z, hz1, hz2⟩ := hcr.exists_inter
  rw [openSegment_eq_image] at hz1 hz2
  rcases hz1 with ⟨r, ⟨hr0, hr1⟩, hrz⟩
  rcases hz2 with ⟨s, ⟨hs0, hs1⟩, hsz⟩
  dsimp only at hrz hsz
  have hxy_uv : (1 - s) • x + s • y = (1 - r) • u + r • v := hsz.trans hrz.symm
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    { p | ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1 ∧
      p = a • u + b • v + c • x + d • y }
  have hC_conv : Convex ℝ C := by
    rintro p ⟨a₁, b₁, c₁, d₁, ha1, hb1, hc1, hd1, hs1', rfl⟩
      q ⟨a₂, b₂, c₂, d₂, ha2, hb2, hc2, hd2, hs2', rfl⟩ α β hα hβ hαβ
    refine ⟨α * a₁ + β * a₂, α * b₁ + β * b₂, α * c₁ + β * c₂, α * d₁ + β * d₂,
      by positivity, by positivity, by positivity, by positivity,
      by linear_combination α * hs1' + β * hs2' + hαβ, ?_⟩
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsubC : convexHull ℝ ({u, x, v, y} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C :=
    convexHull_min (by
      rintro p (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, 0, by norm_num, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, 0, le_rfl, le_rfl, by norm_num, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, 0, le_rfl, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 0, 1, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩) hC_conv
  intro p hp
  rcases hsubC hp with ⟨a, b, c, d, ha, hb, hc, hd, hsum, rfl⟩
  by_cases hcmp : c * s ≤ d * (1 - s)
  · right
    set t := c / (1 - s)
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have ht0 : 0 ≤ t := div_nonneg hc h1s.le
    have hts : t * s ≤ d := by
      dsimp only [t]; rw [div_mul_eq_mul_div, div_le_iff₀ h1s]; exact hcmp
    have ht1s : t * (1 - s) = c := div_mul_cancel₀ c h1s.ne'
    refine mem_convexHull_triple_iff_bary.mpr
      ⟨a + t * (1 - r), b + t * r, d - t * s, by nlinarith, by nlinarith, by linarith,
        by linarith [ht1s], ?_⟩
    have hcomb : c • x + d • y = (t * (1 - r)) • u + (t * r) • v + (d - t * s) • y := by
      have h1 : c • x + d • y = t • ((1 - s) • x + s • y) + (d - t * s) • y := by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have := congrArg (· * x i) ht1s; linarith
      rw [h1, hxy_uv]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [add_assoc, hcomb]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · left
    push Not at hcmp
    set t := d / s
    have ht0 : 0 ≤ t := div_nonneg hd hs0.le
    have ht1s : t * (1 - s) ≤ c := by
      dsimp only [t]; rw [div_mul_eq_mul_div, div_le_iff₀ hs0]; linarith
    have hts : t * s = d := div_mul_cancel₀ d hs0.ne'
    refine mem_convexHull_triple_iff_bary.mpr
      ⟨a + t * (1 - r), b + t * r, c - t * (1 - s), by nlinarith, by nlinarith, by linarith,
        by linarith [hts], ?_⟩
    have hcomb : c • x + d • y = (t * (1 - r)) • u + (t * r) • v + (c - t * (1 - s)) • x := by
      have h1 : c • x + d • y = t • ((1 - s) • x + s • y) + (c - t * (1 - s)) • x := by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have := congrArg (· * y i) hts; linarith
      rw [h1, hxy_uv]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [add_assoc, hcomb]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma isEmptyConvexQuad_of_tris {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T : PlanarTriangulation S} {u v x y : EuclideanSpace ℝ (Fin 2)}
    (h1 : ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (h2 : ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (hcr : SegmentsCross u v x y) : IsEmptyConvexQuad S u x v y := by
  have huS : u ∈ S := T.subset_pts _ h1 (by simp)
  have hvS : v ∈ S := T.subset_pts _ h1 (by simp)
  have hxS : x ∈ S := T.subset_pts _ h1 (by simp)
  have hyS : y ∈ S := T.subset_pts _ h2 (by simp)
  refine ⟨huS, hxS, hvS, hyS, hcr, fun p hpS hphull ↦ ?_⟩
  rcases convexHull_quad_subset_union hcr hphull with hp1 | hp2
  · have := T.empty_tri _ h1 p hpS (by simpa using hp1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl <;> simp
  · have := T.empty_tri _ h2 p hpS (by simpa using hp2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl <;> simp

private lemma tris_of_isEmptyConvexQuad_and_edges {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T : PlanarTriangulation S} {u v u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hq : IsEmptyConvexQuad S u u₂ v v₂)
    (huv : s(u, v) ∈ T.edges) (huu₂ : s(u, u₂) ∈ T.edges) (huv₂ : s(u, v₂) ∈ T.edges)
    (hvu₂ : s(v, u₂) ∈ T.edges) (hvv₂ : s(v, v₂) ∈ T.edges) :
    ({u, v, u₂} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      ({u, v, v₂} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris := by
  rcases hq with ⟨huS, hu₂S, hvS, hv₂S, hcr, hempty⟩
  obtain ⟨huv_ne, hu₂v₂_ne⟩ := endpoints_ne_of_segmentsCross hgp huS hvS hu₂S hv₂S hcr
  obtain ⟨h1_or, _⟩ := (segmentsCross_iff_orient hgp huS hvS hu₂S hv₂S huv_ne hu₂v₂_ne).mp hcr
  have hside : ∀ {z o : EuclideanSpace ℝ (Fin 2)},
      (z = u₂ ∧ o = v₂ ∨ z = v₂ ∧ o = u₂) →
      s(u, z) ∈ T.edges → s(v, z) ∈ T.edges →
      ({u, v, z} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris := by
    intro z o hzo huz hvz
    have hzS : z ∈ S := by rcases hzo with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hne_z : orient u v z ≠ 0 := by
      rcases hzo with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact left_ne_zero_of_mul h1_or.ne
      · exact right_ne_zero_of_mul h1_or.ne
    have hzu : z ≠ u := by rintro rfl; simp at hne_z
    have hzv : z ≠ v := by rintro rfl; simp at hne_z
    obtain ⟨w, hw_tri, hw_side⟩ := T.exists_tri_on_side huv (subset_convexHull ℝ _ hzS) hne_z
    by_cases hwz : w = z
    · rwa [hwz] at hw_tri
    · exfalso
      have hwS : w ∈ S := T.subset_pts _ hw_tri (by simp)
      have hwu : w ≠ u := by rintro rfl; simp at hw_side
      have hwv : w ≠ v := by rintro rfl; simp at hw_side
      have huw : s(u, w) ∈ T.edges :=
        T.mk_mem_edges_iff.mpr ⟨hwu.symm, _, hw_tri, by simp, by simp⟩
      have hvw : s(v, w) ∈ T.edges :=
        T.mk_mem_edges_iff.mpr ⟨hwv.symm, _, hw_tri, by simp, by simp⟩
      have hz_not : z ∉ convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) := fun hm ↦ by
        have := T.empty_tri _ hw_tri z hzS (by simpa using hm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact hzu rfl
        · exact hzv rfl
        · exact hwz rfl
      have hw_not : w ∉ convexHull ℝ ({u, v, z} : Set (EuclideanSpace ℝ (Fin 2))) := fun hm ↦ by
        have hsub : convexHull ℝ ({u, v, z} : Set _) ⊆ convexHull ℝ ({u, u₂, v, v₂} : Set _) :=
          convexHull_mono (by
            rcases hzo with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rintro p (rfl | rfl | rfl) <;> simp)
        have hmem := hempty w hwS (hsub hm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hwu rfl
        · rcases hzo with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
          · exact hwz rfl
          · nlinarith
        · exact hwv rfl
        · rcases hzo with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
          · nlinarith
          · exact hwz rfl
      exact hwz (T.eq_of_same_side_empty_noncrossing hgp huS hzS hwS
        huz hvz huw hvw hw_side hz_not hw_not)
  exact ⟨hside (Or.inl ⟨rfl, rfl⟩) huu₂ hvu₂, hside (Or.inr ⟨rfl, rfl⟩) huv₂ hvv₂⟩

/-! ### Section 2.1: Path SAT Formulation (`main.tex:151-180`) -/

/-- Propositional variables for the Path SAT formulation of length `ℓ` (`main.tex:155, 164`). -/
inductive PathSATVar (ℓ : ℕ) where
  /-- Edge variable `e(u, v, i)`: edge `e` belongs to triangulation `T_i`. -/
  | edge (e : Sym2 (EuclideanSpace ℝ (Fin 2))) (i : Fin (ℓ + 1))
  /-- Flip variable `f(u, v, u₂, v₂, i)`: empty convex quad flipping diagonal `d₁ = s(u, v)` in
  `T_i` to diagonal `d₂ = s(u₂, v₂)` in `T_{i+1}`. -/
  | flip (d₁ d₂ : Sym2 (EuclideanSpace ℝ (Fin 2))) (i : Fin ℓ)

/-- **Start clauses (`main.tex:168`)**: unit clauses fixing edge variables at step `0` to `T₀`. -/
noncomputable def startClauses (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (T₀ : PlanarTriangulation S) (ℓ : ℕ) : CNF (PathSATVar ℓ) := by
  classical
  exact (allEdges S).toList.map fun e ↦ [(PathSATVar.edge e 0, decide (e ∈ T₀.edges))]

/-- **Target clauses (`main.tex:169`)**: unit clauses fixing edge variables at step `ℓ` to `Tℓ`. -/
noncomputable def targetClauses (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (Tℓ : PlanarTriangulation S) (ℓ : ℕ) : CNF (PathSATVar ℓ) := by
  classical
  exact (allEdges S).toList.map fun e ↦ [(PathSATVar.edge e (Fin.last ℓ), decide (e ∈ Tℓ.edges))]

/-- **Flips need edges (`main.tex:171`)**: `f(d₁, d₂, i) → e(e, i)` for `d₁` and all 4 boundary
edges of the quad `(d₁, d₂)`. -/
noncomputable def needClauses (S : Finset (EuclideanSpace ℝ (Fin 2))) (ℓ : ℕ) :
    CNF (PathSATVar ℓ) := by
  classical
  exact (List.finRange ℓ).flatMap fun i ↦
    (flipQuads S).toList.flatMap fun q ↦
      (insert q.1 (quadBoundary q.1 q.2)).toList.map fun e ↦
        Clause.imp [PathSATVar.flip q.1 q.2 i] (PathSATVar.edge e i.castSucc)

/-- **Flips keep edges (`main.tex:173`)**: `f(d₁, d₂, i) → e(e, i + 1)` for `d₂` and all 4 boundary
edges of the quad `(d₁, d₂)`. -/
noncomputable def keepClauses (S : Finset (EuclideanSpace ℝ (Fin 2))) (ℓ : ℕ) :
    CNF (PathSATVar ℓ) := by
  classical
  exact (List.finRange ℓ).flatMap fun i ↦
    (flipQuads S).toList.flatMap fun q ↦
      (insert q.2 (quadBoundary q.1 q.2)).toList.map fun e ↦
        Clause.imp [PathSATVar.flip q.1 q.2 i] (PathSATVar.edge e i.succ)

/-- **Flips flip edges (`main.tex:175`)**: `f(d₁, d₂, i) → ¬e(d₁, i + 1)`. -/
noncomputable def flipClauses (S : Finset (EuclideanSpace ℝ (Fin 2))) (ℓ : ℕ) :
    CNF (PathSATVar ℓ) := by
  classical
  exact (List.finRange ℓ).flatMap fun i ↦
    (flipQuads S).toList.map fun q ↦
      [(PathSATVar.flip q.1 q.2 i, false), (PathSATVar.edge q.1 i.succ, false)]

/-- **Edge changes require flips (`main.tex:178-180`)**: removal and insertion clauses for every
edge variable at every step `i`. -/
noncomputable def changeClauses (S : Finset (EuclideanSpace ℝ (Fin 2))) (ℓ : ℕ) :
    CNF (PathSATVar ℓ) := by
  classical
  exact (List.finRange ℓ).flatMap fun i ↦
    (allEdges S).toList.flatMap fun e ↦
      [ (PathSATVar.edge e i.castSucc, false) :: (PathSATVar.edge e i.succ, true) ::
          ((flipQuads S).filter (fun q ↦ q.1 = e)).toList.map
            (fun q ↦ (PathSATVar.flip q.1 q.2 i, true)),
        (PathSATVar.edge e i.castSucc, true) :: (PathSATVar.edge e i.succ, false) ::
          ((flipQuads S).filter (fun q ↦ q.2 = e)).toList.map
            (fun q ↦ (PathSATVar.flip q.1 q.2 i, true)) ]

/-- Combined step-transition CNF (`needClauses ++ keepClauses ++ flipClauses ++ changeClauses`). -/
@[expose] noncomputable def transitionClauses (S : Finset (EuclideanSpace ℝ (Fin 2))) (ℓ : ℕ) :
    CNF (PathSATVar ℓ) :=
  needClauses S ℓ ++ keepClauses S ℓ ++ flipClauses S ℓ ++ changeClauses S ℓ

/-- Complete **Path SAT formulation (`\ref{s:satDistance}`, `main.tex:151-180`)** testing whether
there exists a parallel flip path of length `ℓ` from `T₀` to `Tℓ`. -/
@[expose] noncomputable def pathSAT {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) : CNF (PathSATVar ℓ) :=
  startClauses S T₀ ℓ ++ targetClauses S Tℓ ℓ ++ transitionClauses S ℓ

/-! ### Semantic Evaluation of Path SAT Clauses -/

/-- Semantics of `startClauses`. -/
theorem eval_startClauses_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ : PlanarTriangulation S) (ℓ : ℕ) (σ : PathSATVar ℓ → Bool) :
    (startClauses S T₀ ℓ).eval σ = true ↔
      ∀ e ∈ allEdges S, σ (.edge e 0) = true ↔ e ∈ T₀.edges := by
  classical
  unfold startClauses
  rw [CNF.eval_map_eq_true_iff]
  constructor
  · intro h e he
    have hc := h e (Finset.mem_toList.mpr he)
    simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left] at hc
    rw [hc]; simp
  · intro h e he
    simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left]
    have hiff := h e (Finset.mem_toList.mp he)
    by_cases hm : e ∈ T₀.edges
    · simp [hm, hiff.mpr hm]
    · simp only [hm, decide_false]
      cases hval : σ (.edge e 0) with
      | false => rfl
      | true => exact absurd (hiff.mp hval) hm

/-- Semantics of `targetClauses`. -/
theorem eval_targetClauses_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (Tℓ : PlanarTriangulation S) (ℓ : ℕ) (σ : PathSATVar ℓ → Bool) :
    (targetClauses S Tℓ ℓ).eval σ = true ↔
      ∀ e ∈ allEdges S, σ (.edge e (Fin.last ℓ)) = true ↔ e ∈ Tℓ.edges := by
  classical
  unfold targetClauses
  rw [CNF.eval_map_eq_true_iff]
  constructor
  · intro h e he
    have hc := h e (Finset.mem_toList.mpr he)
    simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left] at hc
    rw [hc]; simp
  · intro h e he
    simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left]
    have hiff := h e (Finset.mem_toList.mp he)
    by_cases hm : e ∈ Tℓ.edges
    · simp [hm, hiff.mpr hm]
    · simp only [hm, decide_false]
      cases hval : σ (.edge e (Fin.last ℓ)) with
      | false => rfl
      | true => exact absurd (hiff.mp hval) hm

private lemma eval_needClauses_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (ℓ : ℕ) (σ : PathSATVar ℓ → Bool) :
    (needClauses S ℓ).eval σ = true ↔
      ∀ (i : Fin ℓ), ∀ q ∈ flipQuads S, σ (.flip q.1 q.2 i) = true →
        ∀ e ∈ insert q.1 (quadBoundary q.1 q.2), σ (.edge e i.castSucc) = true := by
  classical
  unfold needClauses
  simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
    Finset.mem_toList, Clause.eval_imp, List.mem_singleton, forall_eq, forall_true_left]
  exact ⟨fun h i q hq hf e he ↦ h i q hq e he hf, fun h i q hq e he hf ↦ h i q hq hf e he⟩

private lemma eval_keepClauses_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (ℓ : ℕ) (σ : PathSATVar ℓ → Bool) :
    (keepClauses S ℓ).eval σ = true ↔
      ∀ (i : Fin ℓ), ∀ q ∈ flipQuads S, σ (.flip q.1 q.2 i) = true →
        ∀ e ∈ insert q.2 (quadBoundary q.1 q.2), σ (.edge e i.succ) = true := by
  classical
  unfold keepClauses
  simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
    Finset.mem_toList, Clause.eval_imp, List.mem_singleton, forall_eq, forall_true_left]
  exact ⟨fun h i q hq hf e he ↦ h i q hq e he hf, fun h i q hq e he hf ↦ h i q hq hf e he⟩

private lemma eval_flipClauses_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (ℓ : ℕ) (σ : PathSATVar ℓ → Bool) :
    (flipClauses S ℓ).eval σ = true ↔
      ∀ (i : Fin ℓ), ∀ q ∈ flipQuads S, σ (.flip q.1 q.2 i) = true →
        σ (.edge q.1 i.succ) = false := by
  classical
  unfold flipClauses
  simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
    Finset.mem_toList, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, forall_true_left]
  constructor
  · intro h i q hq hf
    rcases h i q hq with h1 | h2
    · rw [hf] at h1; cases h1
    · exact h2
  · intro h i q hq
    cases hf : σ (.flip q.1 q.2 i) with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h i q hq hf)

/-- Semantics of `changeClauses`. -/
theorem eval_changeClauses_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (ℓ : ℕ) (σ : PathSATVar ℓ → Bool) :
    (changeClauses S ℓ).eval σ = true ↔
      (∀ (i : Fin ℓ), ∀ e ∈ allEdges S,
        σ (.edge e i.castSucc) = true → σ (.edge e i.succ) = false →
        ∃ q ∈ flipQuads S, q.1 = e ∧ σ (.flip q.1 q.2 i) = true) ∧
      (∀ (i : Fin ℓ), ∀ e ∈ allEdges S,
        σ (.edge e i.castSucc) = false → σ (.edge e i.succ) = true →
        ∃ q ∈ flipQuads S, q.2 = e ∧ σ (.flip q.1 q.2 i) = true) := by
  classical
  unfold changeClauses
  simp only [CNF.eval_flatMap_eq_true_iff, List.mem_finRange, Finset.mem_toList,
    CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_eq_true_iff,
    List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_filter, forall_true_left]
  constructor
  · intro h
    refine ⟨fun i e he h1 h2 ↦ ?_, fun i e he h1 h2 ↦ ?_⟩
    · rcases (h i e he).1 with ⟨l, rfl | rfl | ⟨q, ⟨hq, hq1⟩, rfl⟩, hl⟩
      · rw [h1] at hl; cases hl
      · rw [h2] at hl; cases hl
      · exact ⟨q, hq, hq1, hl⟩
    · rcases (h i e he).2 with ⟨l, rfl | rfl | ⟨q, ⟨hq, hq2⟩, rfl⟩, hl⟩
      · rw [h1] at hl; cases hl
      · rw [h2] at hl; cases hl
      · exact ⟨q, hq, hq2, hl⟩
  · rintro ⟨hrem, hins⟩ i e he
    constructor
    · cases h1 : σ (.edge e i.castSucc) with
      | false => exact ⟨(_, false), Or.inl rfl, h1⟩
      | true =>
        cases h2 : σ (.edge e i.succ) with
        | true => exact ⟨(_, true), Or.inr (Or.inl rfl), h2⟩
        | false =>
          obtain ⟨q, hq, hq1, hfq⟩ := hrem i e he h1 h2
          exact ⟨(_, true), Or.inr (Or.inr ⟨q, ⟨hq, hq1⟩, rfl⟩), hfq⟩
    · cases h1 : σ (.edge e i.castSucc) with
      | true => exact ⟨(_, true), Or.inl rfl, h1⟩
      | false =>
        cases h2 : σ (.edge e i.succ) with
        | false => exact ⟨(_, false), Or.inr (Or.inl rfl), h2⟩
        | true =>
          obtain ⟨q, hq, hq2, hfq⟩ := hins i e he h1 h2
          exact ⟨(_, true), Or.inr (Or.inr ⟨q, ⟨hq, hq2⟩, rfl⟩), hfq⟩

/-! ### Core Soundness and Completeness of Path Transitions -/

private lemma eq_second_diag_of_same_diag {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T : PlanarTriangulation S}
    {u1 v1 x1 y1 u2 v2 x2 y2 : EuclideanSpace ℝ (Fin 2)}
    (ht1a : ({u1, v1, x1} : Finset _) ∈ T.tris) (ht1b : ({u1, v1, y1} : Finset _) ∈ T.tris)
    (hcr1 : SegmentsCross u1 v1 x1 y1)
    (ht2a : ({u2, v2, x2} : Finset _) ∈ T.tris) (ht2b : ({u2, v2, y2} : Finset _) ∈ T.tris)
    (hcr2 : SegmentsCross u2 v2 x2 y2)
    (hd : s(u1, v1) = s(u2, v2)) : s(x1, y1) = s(x2, y2) := by
  have huv1 : u1 ≠ v1 := by
    rintro rfl; have := T.orient_ne_zero_of_mem_tris ht1a; simp at this
  have hxy1 : x1 ≠ y1 := (endpoints_ne_of_segmentsCross hgp
    (T.subset_pts _ ht1a (by simp)) (T.subset_pts _ ht1a (by simp))
    (T.subset_pts _ ht1a (by simp)) (T.subset_pts _ ht1b (by simp)) hcr1).2
  have hxy2 : x2 ≠ y2 := (endpoints_ne_of_segmentsCross hgp
    (T.subset_pts _ ht2a (by simp)) (T.subset_pts _ ht2a (by simp))
    (T.subset_pts _ ht2a (by simp)) (T.subset_pts _ ht2b (by simp)) hcr2).2
  obtain ⟨h1_or, _⟩ := (segmentsCross_iff_orient hgp (T.subset_pts _ ht1a (by simp))
    (T.subset_pts _ ht1a (by simp)) (T.subset_pts _ ht1a (by simp))
    (T.subset_pts _ ht1b (by simp)) huv1 hxy1).mp hcr1
  have hvert : ∀ {z : EuclideanSpace ℝ (Fin 2)},
      ({u2, v2, z} : Finset _) ∈ T.tris → z = x1 ∨ z = y1 := by
    intro z hz
    have hzu2 : z ≠ u2 := by rintro rfl; have := T.orient_ne_zero_of_mem_tris hz; simp at this
    have hzv2 : z ≠ v2 := by rintro rfl; have := T.orient_ne_zero_of_mem_tris hz; simp at this
    have hu1_in : u1 ∈ ({u2, v2, z} : Finset _) := by
      rcases Sym2.eq_iff.mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hv1_in : v1 ∈ ({u2, v2, z} : Finset _) := by
      rcases Sym2.eq_iff.mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have htri := T.eq_of_mem_tris_containing_edge ht1a ht1b h1_or hz hu1_in hv1_in
    have hpick : ∀ {w : EuclideanSpace ℝ (Fin 2)}, ({u2, v2, z} : Finset _) = {u1, v1, w} →
        z = w := by
      intro w heq
      have hz_in : z ∈ ({u1, v1, w} : Finset _) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases Sym2.eq_iff.mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hz_in with rfl | rfl | rfl
        · exact absurd h1 hzu2
        · exact absurd h2 hzv2
        · rfl
      · rcases hz_in with rfl | rfl | rfl
        · exact absurd h1 hzv2
        · exact absurd h2 hzu2
        · rfl
    exact htri.imp hpick hpick
  rcases hvert ht2a with rfl | rfl <;> rcases hvert ht2b with rfl | rfl
  · exact absurd rfl hxy2
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy2

private lemma triEdge_mem_quadBoundary {u v x y : EuclideanSpace ℝ (Fin 2)}
    {t : Finset (EuclideanSpace ℝ (Fin 2))} (ht : t = {u, v, x} ∨ t = {u, v, y})
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ triEdges t) (hne : e ≠ s(u, v)) :
    e ∈ quadBoundary s(u, v) s(x, y) := by
  rw [quadBoundary_mk]
  rcases e with ⟨a, b⟩
  obtain ⟨ha, hb, hab⟩ := mk_mem_triEdges_iff.mp he
  have hmem4 : ∀ p : Sym2 (EuclideanSpace ℝ (Fin 2)),
      p = s(u, x) ∨ p = s(u, y) ∨ p = s(v, x) ∨ p = s(v, y) →
      p ∈ ({s(u, x), s(u, y), s(v, x), s(v, y)} : Finset _) := by
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp
  apply hmem4
  rcases ht with rfl | rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact absurd Sym2.eq_swap hne
    · exact absurd rfl hab
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl Sym2.eq_swap
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact absurd rfl hab
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact absurd rfl hne
    · exact Or.inr (Or.inl rfl)
    · exact absurd Sym2.eq_swap hne
    · exact absurd rfl hab
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
    · exact absurd rfl hab

private lemma exists_step_of_transition {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {ℓ : ℕ} {σ : PathSATVar ℓ → Bool} (htrans : (transitionClauses S ℓ).eval σ = true)
    (i : Fin ℓ) (T : PlanarTriangulation S)
    (hmatch : ∀ e ∈ allEdges S, σ (.edge e i.castSucc) = true ↔ e ∈ T.edges) :
    ∃ T' : PlanarTriangulation S,
      IsParallelFlip T T' ∧
      ∀ e ∈ allEdges S, σ (.edge e i.succ) = true ↔ e ∈ T'.edges := by
  classical
  simp only [transitionClauses, CNF.eval_append, Bool.and_eq_true] at htrans
  rcases htrans with ⟨⟨⟨hneed, hkeep⟩, hflip⟩, hchg⟩
  rw [eval_needClauses_iff] at hneed
  rw [eval_keepClauses_iff] at hkeep
  rw [eval_flipClauses_iff] at hflip
  obtain ⟨hrem, hins⟩ := (eval_changeClauses_iff ℓ σ).mp hchg
  let A := (flipQuads S).filter (fun q ↦ σ (.flip q.1 q.2 i) = true)
  have hA_spec : ∀ q ∈ A, ∃ u v u₂ v₂ : EuclideanSpace ℝ (Fin 2),
      q.1 = s(u, v) ∧ q.2 = s(u₂, v₂) ∧
      ({u, v, u₂} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      ({u, v, v₂} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      SegmentsCross u v u₂ v₂ := by
    intro q hq
    obtain ⟨hq_fq, hq_act⟩ := Finset.mem_filter.mp hq
    obtain ⟨u, v, u₂, v₂, h1, h2, hquad⟩ := (mem_flipQuads_iff hgp).mp hq_fq
    rcases hquad with ⟨huS, hu₂S, hvS, hv₂S, hcr, hempty⟩
    obtain ⟨huv, hu₂v₂⟩ := endpoints_ne_of_segmentsCross hgp huS hvS hu₂S hv₂S hcr
    obtain ⟨huu₂, huv₂, hvu₂, hvv₂⟩ :=
      disjoint_endpoints_of_segmentsCross hgp huS hvS hu₂S hv₂S huv hu₂v₂ hcr
    have hneed' : ∀ e ∈ insert q.1 (quadBoundary q.1 q.2), σ (.edge e i.castSucc) = true :=
      hneed i q hq_fq hq_act
    have hmem : ∀ a b, a ∈ S → b ∈ S → a ≠ b → s(a, b) ∈ insert q.1 (quadBoundary q.1 q.2) →
        s(a, b) ∈ T.edges := fun a b ha hb hab hmem_b ↦
      (hmatch s(a, b) (mk_mem_allEdges_iff.mpr ⟨ha, hb, hab⟩)).mp (hneed' _ hmem_b)
    have hbdry : quadBoundary q.1 q.2 = {s(u, u₂), s(u, v₂), s(v, u₂), s(v, v₂)} := by
      rw [h1, h2, quadBoundary_mk]
    have e_uv : s(u, v) ∈ T.edges := hmem u v huS hvS huv (h1 ▸ Finset.mem_insert_self ..)
    have e_uu2 : s(u, u₂) ∈ T.edges := hmem u u₂ huS hu₂S huu₂
      (Finset.mem_insert_of_mem (hbdry ▸ by simp))
    have e_uv2 : s(u, v₂) ∈ T.edges := hmem u v₂ huS hv₂S huv₂
      (Finset.mem_insert_of_mem (hbdry ▸ by simp))
    have e_vu2 : s(v, u₂) ∈ T.edges := hmem v u₂ hvS hu₂S hvu₂
      (Finset.mem_insert_of_mem (hbdry ▸ by simp))
    have e_vv2 : s(v, v₂) ∈ T.edges := hmem v v₂ hvS hv₂S hvv₂
      (Finset.mem_insert_of_mem (hbdry ▸ by simp))
    obtain ⟨ht1, ht2⟩ := tris_of_isEmptyConvexQuad_and_edges hgp
      ⟨huS, hu₂S, hvS, hv₂S, hcr, hempty⟩ e_uv e_uu2 e_uv2 e_vu2 e_vv2
    exact ⟨u, v, u₂, v₂, h1, h2, ht1, ht2, hcr⟩
  let decode : (Sym2 (EuclideanSpace ℝ (Fin 2)) × Sym2 (EuclideanSpace ℝ (Fin 2))) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun q ↦
    if h : q ∈ A then
      let u := Classical.choose (hA_spec q h)
      let h1 := Classical.choose_spec (hA_spec q h)
      let v := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let u₂ := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let v₂ := Classical.choose h3
      (u, v, u₂, v₂)
    else (0, 0, 0, 0)
  have hdecode : ∀ q (hq : q ∈ A),
      q.1 = s((decode q).1, (decode q).2.1) ∧
      q.2 = s((decode q).2.2.1, (decode q).2.2.2) ∧
      ({(decode q).1, (decode q).2.1, (decode q).2.2.1} : Finset _) ∈ T.tris ∧
      ({(decode q).1, (decode q).2.1, (decode q).2.2.2} : Finset _) ∈ T.tris ∧
      SegmentsCross (decode q).1 (decode q).2.1 (decode q).2.2.1 (decode q).2.2.2 := by
    intro q hq
    simp only [decode, hq, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hA_spec q hq))))
  have hdisj_A : ∀ q₁ ∈ A, ∀ q₂ ∈ A, q₁ ≠ q₂ →
      let d₁ := decode q₁; let d₂ := decode q₂
      ({d₁.1, d₁.2.1, d₁.2.2.1} : Finset _) ≠ {d₂.1, d₂.2.1, d₂.2.2.1} ∧
      ({d₁.1, d₁.2.1, d₁.2.2.1} : Finset _) ≠ {d₂.1, d₂.2.1, d₂.2.2.2} ∧
      ({d₁.1, d₁.2.1, d₁.2.2.2} : Finset _) ≠ {d₂.1, d₂.2.1, d₂.2.2.1} ∧
      ({d₁.1, d₁.2.1, d₁.2.2.2} : Finset _) ≠ {d₂.1, d₂.2.1, d₂.2.2.2} := by
    intro q₁ hq₁ q₂ hq₂ hne
    obtain ⟨h11, h12, ht1a, ht1b, hcr1⟩ := hdecode q₁ hq₁
    obtain ⟨h21, h22, ht2a, ht2b, hcr2⟩ := hdecode q₂ hq₂
    have hnot_share : ∀ {t : Finset (EuclideanSpace ℝ (Fin 2))},
        (t = {(decode q₁).1, (decode q₁).2.1, (decode q₁).2.2.1} ∨
          t = {(decode q₁).1, (decode q₁).2.1, (decode q₁).2.2.2}) →
        (t = {(decode q₂).1, (decode q₂).2.1, (decode q₂).2.2.1} ∨
          t = {(decode q₂).1, (decode q₂).2.1, (decode q₂).2.2.2}) → False := by
      intro t ht1 ht2
      by_cases hd1 : q₁.1 = q₂.1
      · have hd2 : q₁.2 = q₂.2 := by
          rw [h12, h22]
          exact eq_second_diag_of_same_diag hgp ht1a ht1b hcr1 ht2a ht2b hcr2
            (h11.symm.trans (hd1.trans h21))
        exact hne (Prod.ext hd1 hd2)
      · have hq2_in_t : q₂.1 ∈ triEdges t := by
          have huv2 : (decode q₂).1 ≠ (decode q₂).2.1 := by
            rintro h0; have := T.orient_ne_zero_of_mem_tris ht2a; simp [h0] at this
          rcases ht2 with rfl | rfl <;> exact h21 ▸ mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv2⟩
        have hq2_bdry : q₂.1 ∈ quadBoundary q₁.1 q₁.2 := by
          rw [h11, h12]
          exact triEdge_mem_quadBoundary ht1 hq2_in_t (fun h ↦ hd1 (h11.trans h.symm))
        have hkeep_t : σ (.edge q₂.1 i.succ) = true :=
          hkeep i q₁ (Finset.mem_filter.mp hq₁).1 (Finset.mem_filter.mp hq₁).2 q₂.1
            (Finset.mem_insert_of_mem hq2_bdry)
        have hflip_f : σ (.edge q₂.1 i.succ) = false :=
          hflip i q₂ (Finset.mem_filter.mp hq₂).1 (Finset.mem_filter.mp hq₂).2
        rw [hkeep_t] at hflip_f; cases hflip_f
    refine ⟨fun h ↦ hnot_share (Or.inl rfl) (Or.inl h),
      fun h ↦ hnot_share (Or.inl rfl) (Or.inr h),
      fun h ↦ hnot_share (Or.inr rfl) (Or.inl h),
      fun h ↦ hnot_share (Or.inr rfl) (Or.inr h)⟩
  let F := A.toList.map decode
  have hF_valid : ∀ q ∈ F,
      ({q.1, q.2.1, q.2.2.1} : Finset _) ∈ T.tris ∧
      ({q.1, q.2.1, q.2.2.2} : Finset _) ∈ T.tris ∧
      SegmentsCross q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
    obtain ⟨_, _, h1, h2, hcr⟩ := hdecode q₀ (Finset.mem_toList.mp hq₀)
    exact ⟨h1, h2, hcr⟩
  have hF_disj : F.Pairwise fun q₁ q₂ ↦
      ({q₁.1, q₁.2.1, q₁.2.2.1} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.1} ∧
      ({q₁.1, q₁.2.1, q₁.2.2.1} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.2} ∧
      ({q₁.1, q₁.2.1, q₁.2.2.2} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.1} ∧
      ({q₁.1, q₁.2.1, q₁.2.2.2} : Finset _) ≠ {q₂.1, q₂.2.1, q₂.2.2.2} := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ A.nodup_toList
    intro q₁ q₂ hq₁ hq₂ hne
    exact hdisj_A q₁ (Finset.mem_toList.mp hq₁) q₂ (Finset.mem_toList.mp hq₂) hne
  obtain ⟨T', hpf, hT'_edges⟩ := exists_parallelFlip_of_disjoint_quads hgp T F hF_valid hF_disj
  refine ⟨T', hpf, fun e he ↦ ?_⟩
  rw [hT'_edges e]
  constructor
  · intro hsucc
    cases hprev : σ (.edge e i.castSucc) with
    | true =>
      left
      refine ⟨(hmatch e he).mp hprev, ?_⟩
      intro d hd heq
      rcases List.mem_map.mp hd with ⟨q₀, hq₀, rfl⟩
      have hq₀A : q₀ ∈ A := Finset.mem_toList.mp hq₀
      have hq1_eq : q₀.1 = e := (hdecode q₀ hq₀A).1.trans heq.symm
      have hf := hflip i q₀ (Finset.mem_filter.mp hq₀A).1 (Finset.mem_filter.mp hq₀A).2
      rw [hq1_eq, hsucc] at hf; cases hf
    | false =>
      right
      obtain ⟨q₀, hq₀_fq, hq₀_2, hq₀_act⟩ := hins i e he hprev hsucc
      have hq₀A : q₀ ∈ A := Finset.mem_filter.mpr ⟨hq₀_fq, hq₀_act⟩
      exact ⟨decode q₀, List.mem_map.mpr ⟨q₀, Finset.mem_toList.mpr hq₀A, rfl⟩,
        hq₀_2.symm.trans (hdecode q₀ hq₀A).2.1⟩
  · rintro (⟨heT, hnot_rem⟩ | ⟨d, hd, rfl⟩)
    · have hprev : σ (.edge e i.castSucc) = true := (hmatch e he).mpr heT
      cases hsucc : σ (.edge e i.succ) with
      | true => rfl
      | false =>
        obtain ⟨q₀, hq₀_fq, hq₀_1, hq₀_act⟩ := hrem i e he hprev hsucc
        have hq₀A : q₀ ∈ A := Finset.mem_filter.mpr ⟨hq₀_fq, hq₀_act⟩
        exact absurd (hq₀_1.symm.trans (hdecode q₀ hq₀A).1)
          (hnot_rem (decode q₀) (List.mem_map.mpr ⟨q₀, Finset.mem_toList.mpr hq₀A, rfl⟩))
    · rcases List.mem_map.mp hd with ⟨q₀, hq₀, rfl⟩
      have hq₀A : q₀ ∈ A := Finset.mem_toList.mp hq₀
      have hq2_eq : q₀.2 = s((decode q₀).2.2.1, (decode q₀).2.2.2) := (hdecode q₀ hq₀A).2.1
      rw [← hq2_eq]
      exact hkeep i q₀ (Finset.mem_filter.mp hq₀A).1 (Finset.mem_filter.mp hq₀A).2 q₀.2
        (Finset.mem_insert_self ..)

/-- Any assignment satisfying `startClauses` and `transitionClauses` reconstructs a genuine
parallel flip path `P : FlipPath T₀ T_end ℓ` whose edge sets match `σ` at every step. -/
theorem exists_path_of_start_transition {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T₀ : PlanarTriangulation S) (ℓ : ℕ) (σ : PathSATVar ℓ → Bool)
    (hstart : (startClauses S T₀ ℓ).eval σ = true)
    (htrans : (transitionClauses S ℓ).eval σ = true) :
    ∃ (T_end : PlanarTriangulation S) (P : FlipPath T₀ T_end ℓ),
      ∀ (i : Fin (ℓ + 1)), ∀ e ∈ allEdges S, σ (.edge e i) = true ↔ e ∈ (P.tri i).edges := by
  have hstart' := (eval_startClauses_iff T₀ ℓ σ).mp hstart
  have hstep_ind : ∀ k : ℕ, (hk : k ≤ ℓ) →
      ∃ (Tk : PlanarTriangulation S) (Pk : FlipPath T₀ Tk k),
        ∀ (j : Fin (k + 1)), ∀ e ∈ allEdges S,
          σ (.edge e ⟨j.val, by omega⟩) = true ↔ e ∈ (Pk.tri j).edges := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨T₀, FlipPath.refl T₀, fun j e he ↦ ?_⟩
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      exact hstart' e he
    | succ k ih =>
      intro hk
      obtain ⟨Tk, Pk, hPk⟩ := ih (Nat.le_of_succ_le hk)
      have hmatch_k : ∀ e ∈ allEdges S,
          σ (.edge e (⟨k, hk⟩ : Fin ℓ).castSucc) = true ↔ e ∈ Tk.edges := by
        intro e he
        have h := hPk (Fin.last k) e he
        rwa [Pk.end_eq] at h
      obtain ⟨Tk1, hpf, hmatch_k1⟩ := exists_step_of_transition hgp htrans ⟨k, hk⟩ Tk hmatch_k
      refine ⟨Tk1, Pk.trans (FlipPath.single hpf), fun j e he ↦ ?_⟩
      by_cases hjk : j.val ≤ k
      · have htri : (Pk.trans (FlipPath.single hpf)).tri j = Pk.tri ⟨j.val, by omega⟩ :=
          FlipPath.trans_tri_of_le Pk (FlipPath.single hpf) hjk
        rw [htri]
        exact hPk ⟨j.val, by omega⟩ e he
      · have hjeq : j.val = k + 1 := by omega
        have htri : (Pk.trans (FlipPath.single hpf)).tri j = Tk1 := by
          have hjlast : j = Fin.last (k + 1) := by ext; exact hjeq
          rw [hjlast, (Pk.trans (FlipPath.single hpf)).end_eq]
        rw [htri]
        have hidx : (⟨j.val, by omega⟩ : Fin (ℓ + 1)) = (⟨k, hk⟩ : Fin ℓ).succ := by
          ext; exact hjeq
        rw [hidx]
        exact hmatch_k1 e he
  obtain ⟨Tend, P, hP⟩ := hstep_ind ℓ le_rfl
  exact ⟨Tend, P, fun i e he ↦ hP i e he⟩

/-- Canonical satisfying assignment of `pathSAT` induced by a parallel flip path `P`. -/
noncomputable def pathAssignment {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ) : PathSATVar ℓ → Bool := by
  classical
  exact fun
    | .edge e i => decide (e ∈ (P.tri i).edges)
    | .flip d₁ d₂ i =>
        decide ((d₁, d₂) ∈ flipQuads S ∧ d₁ ∈ (P.tri i.castSucc).edges ∧
          d₁ ∉ (P.tri i.succ).edges ∧ d₂ ∈ (P.tri i.succ).edges)

/-- Semantic evaluation of `pathAssignment` on edge variables. -/
theorem pathAssignment_edge_eq_true {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) (i : Fin (ℓ + 1)) :
    pathAssignment P (.edge e i) = true ↔ e ∈ (P.tri i).edges := by
  classical
  simp [pathAssignment]

/-- Semantic evaluation of `pathAssignment` on flip variables. -/
theorem pathAssignment_flip_eq_true {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ)
    (d₁ d₂ : Sym2 (EuclideanSpace ℝ (Fin 2))) (i : Fin ℓ) :
    pathAssignment P (.flip d₁ d₂ i) = true ↔
      (d₁, d₂) ∈ flipQuads S ∧ d₁ ∈ (P.tri i.castSucc).edges ∧
        d₁ ∉ (P.tri i.succ).edges ∧ d₂ ∈ (P.tri i.succ).edges := by
  classical
  simp [pathAssignment]

/-- `pathAssignment P` satisfies `startClauses`. -/
theorem pathAssignment_eval_start {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ) :
    (startClauses S T₀ ℓ).eval (pathAssignment P) = true := by
  rw [eval_startClauses_iff]
  intro e _
  rw [pathAssignment_edge_eq_true, P.start_eq]

/-- `pathAssignment P` satisfies `targetClauses`. -/
theorem pathAssignment_eval_target {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ) :
    (targetClauses S Tℓ ℓ).eval (pathAssignment P) = true := by
  rw [eval_targetClauses_iff]
  intro e _
  rw [pathAssignment_edge_eq_true, P.end_eq]

/-- `pathAssignment P` satisfies `transitionClauses` under affine general position. -/
theorem pathAssignment_eval_transition {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ) :
    (transitionClauses S ℓ).eval (pathAssignment P) = true := by
  classical
  simp only [transitionClauses, CNF.eval_append, Bool.and_eq_true]
  have hquad_match : ∀ (i : Fin ℓ) (q : Sym2 _ × Sym2 _),
      q ∈ flipQuads S → pathAssignment P (.flip q.1 q.2 i) = true →
      q.1 ∈ (P.tri i.castSucc).edges ∧ q.1 ∉ (P.tri i.succ).edges ∧
      q.2 ∈ (P.tri i.succ).edges ∧
      (∀ e ∈ quadBoundary q.1 q.2,
        e ∈ (P.tri i.castSucc).edges ∧ e ∈ (P.tri i.succ).edges) := by
    intro i q hq hact
    obtain ⟨_, h1_in, h1_not, h2_in⟩ := (pathAssignment_flip_eq_true P q.1 q.2 i).mp hact
    rcases q with ⟨d₁, d₂⟩
    obtain ⟨u, v, u₂, v₂, rfl, rfl, _, _, _, _, hcr, _⟩ := (mem_flipQuads_iff hgp).mp hq
    obtain ⟨x, y, hx_tri, hy_tri, hxp, hyn, _, hxy_in, _, hux', hvx', huy', hvy'⟩ :=
      (P.step i).quad_of_removed hgp h1_in h1_not
    have heq : s(u₂, v₂) = s(x, y) :=
      eq_other_diag_of_cross_and_boundary_in_edges hgp hx_tri hy_tri
        (mul_neg_of_pos_of_neg hxp hyn) hux' hvx' huy' hvy' h2_in hcr
    have hux : s(u, x) ∈ (P.tri i.castSucc).edges := by
      have hne : u ≠ x := by rintro rfl; simp at hxp
      exact (P.tri i.castSucc).mk_mem_edges_iff.mpr ⟨hne, _, hx_tri, by simp, by simp⟩
    have hvx : s(v, x) ∈ (P.tri i.castSucc).edges := by
      have hne : v ≠ x := by rintro rfl; simp at hxp
      exact (P.tri i.castSucc).mk_mem_edges_iff.mpr ⟨hne, _, hx_tri, by simp, by simp⟩
    have huy : s(u, y) ∈ (P.tri i.castSucc).edges := by
      have hne : u ≠ y := by rintro rfl; simp at hyn
      exact (P.tri i.castSucc).mk_mem_edges_iff.mpr ⟨hne, _, hy_tri, by simp, by simp⟩
    have hvy : s(v, y) ∈ (P.tri i.castSucc).edges := by
      have hne : v ≠ y := by rintro rfl; simp at hyn
      exact (P.tri i.castSucc).mk_mem_edges_iff.mpr ⟨hne, _, hy_tri, by simp, by simp⟩
    refine ⟨h1_in, h1_not, h2_in, fun e he ↦ ?_⟩
    rw [heq, quadBoundary_mk] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨hux, hux'⟩
    · exact ⟨huy, huy'⟩
    · exact ⟨hvx, hvx'⟩
    · exact ⟨hvy, hvy'⟩
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [eval_needClauses_iff]
    intro i q hq hact e he
    obtain ⟨h1_in, _, _, hbdry⟩ := hquad_match i q hq hact
    rw [pathAssignment_edge_eq_true]
    rcases Finset.mem_insert.mp he with rfl | hmem
    · exact h1_in
    · exact (hbdry e hmem).1
  · rw [eval_keepClauses_iff]
    intro i q hq hact e he
    obtain ⟨_, _, h2_in, hbdry⟩ := hquad_match i q hq hact
    rw [pathAssignment_edge_eq_true]
    rcases Finset.mem_insert.mp he with rfl | hmem
    · exact h2_in
    · exact (hbdry e hmem).2
  · rw [eval_flipClauses_iff]
    intro i q hq hact
    obtain ⟨_, h1_not, _, _⟩ := hquad_match i q hq hact
    cases hv : pathAssignment P (.edge q.1 i.succ) with
    | false => rfl
    | true => exact absurd ((pathAssignment_edge_eq_true P q.1 i.succ).mp hv) h1_not
  · rw [eval_changeClauses_iff]
    refine ⟨fun i e _ h1 h2 ↦ ?_, fun i e _ h1 h2 ↦ ?_⟩
    · have h1' : e ∈ (P.tri i.castSucc).edges := (pathAssignment_edge_eq_true P e i.castSucc).mp h1
      have h2' : e ∉ (P.tri i.succ).edges := fun hm ↦ by
        rw [(pathAssignment_edge_eq_true P e i.succ).mpr hm] at h2; cases h2
      rcases e with ⟨u, v⟩
      obtain ⟨x, y, hx_tri, hy_tri, _, _, hcr, hxy_in, _, _, _, _, _⟩ :=
        (P.step i).quad_of_removed hgp h1' h2'
      have hfq : (s(u, v), s(x, y)) ∈ flipQuads S :=
        (mem_flipQuads_iff hgp).mpr
          ⟨u, v, x, y, rfl, rfl, isEmptyConvexQuad_of_tris hx_tri hy_tri hcr⟩
      exact ⟨(s(u, v), s(x, y)), hfq, rfl,
        (pathAssignment_flip_eq_true P _ _ i).mpr ⟨hfq, h1', h2', hxy_in⟩⟩
    · have h1' : e ∉ (P.tri i.castSucc).edges := fun hm ↦ by
        rw [(pathAssignment_edge_eq_true P e i.castSucc).mpr hm] at h1; cases h1
      have h2' : e ∈ (P.tri i.succ).edges := (pathAssignment_edge_eq_true P e i.succ).mp h2
      rcases e with ⟨x, y⟩
      obtain ⟨u, v, ht1, ht2, huv_in, huv_not, hcr, _, _⟩ :=
        (P.step i).exists_removed_of_added hgp h2' h1'
      have hfq : (s(u, v), s(x, y)) ∈ flipQuads S :=
        (mem_flipQuads_iff hgp).mpr
          ⟨u, v, x, y, rfl, rfl, isEmptyConvexQuad_of_tris ht1 ht2 hcr⟩
      exact ⟨(s(u, v), s(x, y)), hfq, rfl,
        (pathAssignment_flip_eq_true P _ _ i).mpr ⟨hfq, huv_in, huv_not, h2'⟩⟩

/-- Extracting `changeClauses` satisfaction from `transitionClauses` satisfaction. -/
theorem eval_changeClauses_of_transition {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ : ℕ} {σ : PathSATVar ℓ → Bool}
    (h : (transitionClauses S ℓ).eval σ = true) :
    (changeClauses S ℓ).eval σ = true := by
  simp only [transitionClauses, CNF.eval_append, Bool.and_eq_true] at h
  exact h.2

/-- Decomposing `pathSAT` satisfaction into start, target, and transition clause components. -/
theorem eval_pathSAT_parts {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} {σ : PathSATVar ℓ → Bool}
    (h : (pathSAT T₀ Tℓ ℓ).eval σ = true) :
    (startClauses S T₀ ℓ).eval σ = true ∧
    (targetClauses S Tℓ ℓ).eval σ = true ∧
    (transitionClauses S ℓ).eval σ = true := by
  simp only [pathSAT, CNF.eval_append, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The canonical assignment `pathAssignment P` satisfies `pathSAT T₀ Tℓ ℓ`. -/
theorem pathAssignment_eval_pathSAT {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ) :
    (pathSAT T₀ Tℓ ℓ).eval (pathAssignment P) = true := by
  simp only [pathSAT, CNF.eval_append, Bool.and_eq_true]
  exact ⟨⟨pathAssignment_eval_start P, pathAssignment_eval_target P⟩,
    pathAssignment_eval_transition hgp P⟩

/-- **Soundness and completeness of the Path SAT formulation (`\ref{s:satDistance}`,
`main.tex:151-180`)**: under affine general position, `pathSAT T₀ Tℓ ℓ` is satisfiable if and only
if there exists a parallel flip path of length `ℓ` from `T₀` to `Tℓ`. -/
theorem pathSAT_satisfiable_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) :
    (pathSAT T₀ Tℓ ℓ).Satisfiable ↔ Nonempty (FlipPath T₀ Tℓ ℓ) := by
  constructor
  · rintro ⟨σ, hsat⟩
    obtain ⟨hstart, htarget, htrans⟩ := eval_pathSAT_parts hsat
    obtain ⟨Tend, P, hP⟩ := exists_path_of_start_transition hgp T₀ ℓ σ hstart htrans
    have htarg' := (eval_targetClauses_iff Tℓ ℓ σ).mp htarget
    have hedges : Tend.edges = Tℓ.edges := by
      ext e
      by_cases he : e ∈ allEdges S
      · have h1 := hP (Fin.last ℓ) e he
        rw [P.end_eq] at h1
        exact h1.symm.trans (htarg' e he)
      · exact ⟨fun h ↦ absurd (Tend.edges_subset_allEdges h) he,
          fun h ↦ absurd (Tℓ.edges_subset_allEdges h) he⟩
    have hTeq : Tend = Tℓ := PlanarTriangulation.ext_edges hgp hedges
    subst hTeq
    exact ⟨P⟩
  · rintro ⟨P⟩
    exact ⟨pathAssignment P, pathAssignment_eval_pathSAT hgp P⟩

/-! ### Variable Elimination (`main.tex:183-184`) and Theorem 1 Pruning (`main.tex:198-199`) -/

/-- Variable elimination (`main.tex:184`): sets every variable `v` with `keep v = false` to `false`,
dropping tautological clauses (those containing a negative literal `(v, false)` on an eliminated
variable) and deleting falsified positive literals `(v, true)` from remaining clauses. -/
def eliminateVars {V : Type*} (keep : V → Bool) (φ : CNF V) : CNF V :=
  φ.filterMap fun c ↦
    if c.any (fun l ↦ !keep l.1 && !l.2) then none
    else some (c.filter (fun l ↦ keep l.1))

/-- Exact evaluation semantics of `eliminateVars`: evaluating `eliminateVars keep φ` at `σ` equals
evaluating `φ` at the assignment that forces every eliminated variable to `false`. -/
theorem eval_eliminateVars {V : Type*} (keep : V → Bool) (φ : CNF V) (σ : V → Bool) :
    (eliminateVars keep φ).eval σ = φ.eval (fun v ↦ if keep v then σ v else false) := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [eliminateVars, List.mem_filterMap]
  constructor
  · intro h c hc
    by_cases htaut : c.any (fun l ↦ !keep l.1 && !l.2) = true
    · rw [List.any_eq_true] at htaut
      rcases htaut with ⟨l, hl, hcond⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rw [Clause.eval_eq_true_iff]
      exact ⟨l, hl, by simp [hcond.1, hcond.2]⟩
    · have hsat := h (c.filter (fun l ↦ keep l.1)) ⟨c, hc, by simp [htaut]⟩
      rw [Clause.eval_eq_true_iff] at hsat ⊢
      rcases hsat with ⟨l, hl, hval⟩
      obtain ⟨hlc, hkl⟩ := List.mem_filter.mp hl
      exact ⟨l, hlc, by simp [hkl, hval]⟩
  · rintro h c' ⟨c, hc, hopt⟩
    by_cases htaut : c.any (fun l ↦ !keep l.1 && !l.2) = true
    · simp [htaut] at hopt
    · simp only [htaut, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hopt
      subst hopt
      have hsat := h c hc
      rw [Clause.eval_eq_true_iff] at hsat ⊢
      rcases hsat with ⟨l, hlc, hval⟩
      cases hkl : keep l.1 with
      | true =>
        simp only [hkl, ↓reduceIte] at hval
        exact ⟨l, List.mem_filter.mpr ⟨hlc, hkl⟩, hval⟩
      | false =>
        simp only [hkl, Bool.false_eq_true, ↓reduceIte] at hval
        exfalso
        apply htaut
        rw [List.any_eq_true]
        exact ⟨l, hlc, by simp [hkl, ← hval]⟩

/-- Satisfiability characterization for `eliminateVars`: `eliminateVars keep φ` is satisfiable if
and only if `φ` has a satisfying assignment that sets every eliminated variable to `false`. -/
theorem satisfiable_eliminateVars_iff {V : Type*} (keep : V → Bool) (φ : CNF V) :
    (eliminateVars keep φ).Satisfiable ↔
      ∃ σ : V → Bool, φ.eval σ = true ∧ ∀ v, keep v = false → σ v = false := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [eval_eliminateVars] at hσ
    exact ⟨fun v ↦ if keep v then σ v else false, hσ, fun v hv ↦ by simp [hv]⟩
  · rintro ⟨σ, hσ, hfalse⟩
    refine ⟨σ, ?_⟩
    rw [eval_eliminateVars]
    have hfun : (fun v ↦ if keep v then σ v else false) = σ := by
      funext v
      cases hv : keep v with
      | true => simp
      | false => simp [hfalse v hv]
    rwa [hfun]

/-- Empty-clause unsatisfiability (`main.tex:184`): if the empty clause `[]` belongs to `φ`, then
`φ` is unsatisfiable. -/
theorem not_satisfiable_of_nil_mem {V : Type*} {φ : CNF V} (h : [] ∈ φ) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have h0 := (CNF.eval_eq_true_iff σ φ).mp hσ [] h
  simp [Clause.eval_nil] at h0

/-- Edge-variable retention predicate from Theorem 1 (`main.tex:198`): keep `e(u, v, i)` iff
`χ(uv, T₀) < 2 ^ i` and `χ(uv, Tℓ) < 2 ^ (ℓ - i)`. -/
noncomputable def crossKeepEdge {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) (i : Fin (ℓ + 1)) : Bool :=
  decide (T₀.crossingCount e < 2 ^ i.val ∧ Tℓ.crossingCount e < 2 ^ (ℓ - i.val))

/-- Combined edge/flip retention predicate (`main.tex:198-199`): a flip variable `f(d₁, d₂, i)` is
kept iff all 5 needed edges at step `i` and all 5 kept edges at step `i + 1` are kept. -/
noncomputable def crossKeep {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) : PathSATVar ℓ → Bool
  | .edge e i => crossKeepEdge T₀ Tℓ ℓ e i
  | .flip d₁ d₂ i =>
      (insert d₁ (quadBoundary d₁ d₂)).toList.all (fun e ↦ crossKeepEdge T₀ Tℓ ℓ e i.castSucc) &&
      (insert d₂ (quadBoundary d₁ d₂)).toList.all (fun e ↦ crossKeepEdge T₀ Tℓ ℓ e i.succ)

/-- **Pruned Path SAT formulation (`main.tex:198-199`)**: `pathSAT T₀ Tℓ ℓ` after applying Theorem 1
crossing-count variable elimination (`crossKeep`). -/
noncomputable def prunedPathSAT {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) : CNF (PathSATVar ℓ) :=
  eliminateVars (crossKeep T₀ Tℓ ℓ) (pathSAT T₀ Tℓ ℓ)

/-- **Equisatisfiability of Theorem 1 variable pruning (`main.tex:198-199`)**: under affine general
position, `prunedPathSAT T₀ Tℓ ℓ` is satisfiable if and only if there exists a parallel flip path
of length `ℓ` from `T₀` to `Tℓ`. -/
theorem prunedPathSAT_satisfiable_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T₀ Tℓ : PlanarTriangulation S) (ℓ : ℕ) :
    (prunedPathSAT T₀ Tℓ ℓ).Satisfiable ↔ Nonempty (FlipPath T₀ Tℓ ℓ) := by
  classical
  rw [prunedPathSAT, satisfiable_eliminateVars_iff]
  constructor
  · rintro ⟨σ, hσ, _⟩
    exact (pathSAT_satisfiable_iff hgp T₀ Tℓ ℓ).mp ⟨σ, hσ⟩
  · rintro ⟨P⟩
    have hsat : (pathSAT T₀ Tℓ ℓ).eval (pathAssignment P) = true := by
      simp only [pathSAT, CNF.eval_append, Bool.and_eq_true]
      exact ⟨⟨pathAssignment_eval_start P, pathAssignment_eval_target P⟩,
        pathAssignment_eval_transition hgp P⟩
    have hedge_keep : ∀ (i : Fin (ℓ + 1)) (e : Sym2 (EuclideanSpace ℝ (Fin 2))),
        e ∈ (P.tri i).edges → crossKeepEdge T₀ Tℓ ℓ e i = true := by
      intro i e he
      rcases e with ⟨a, b⟩
      obtain ⟨ha, hb, _⟩ := (P.tri i).endpoints_of_mem_edges he
      simp only [crossKeepEdge, decide_eq_true_eq]
      exact ⟨flipPath_crossingCount_lt_two_pow_left hgp P i ha hb he,
        flipPath_crossingCount_lt_two_pow_right hgp P i ha hb he⟩
    refine ⟨pathAssignment P, hsat, fun v hv ↦ ?_⟩
    cases hval : pathAssignment P v with
    | false => rfl
    | true =>
      exfalso
      cases v with
      | edge e i =>
        have htr := hedge_keep i e ((pathAssignment_edge_eq_true P e i).mp hval)
        simp only [crossKeep] at hv
        rw [htr] at hv; cases hv
      | flip d₁ d₂ i =>
        have htrans := pathAssignment_eval_transition hgp P
        simp only [transitionClauses, CNF.eval_append, Bool.and_eq_true] at htrans
        have hneed := (eval_needClauses_iff ℓ (pathAssignment P)).mp htrans.1.1.1
        have hkeep := (eval_keepClauses_iff ℓ (pathAssignment P)).mp htrans.1.1.2
        have hq : (d₁, d₂) ∈ flipQuads S := ((pathAssignment_flip_eq_true P d₁ d₂ i).mp hval).1
        have h1 : (insert d₁ (quadBoundary d₁ d₂)).toList.all
            (fun e ↦ crossKeepEdge T₀ Tℓ ℓ e i.castSucc) = true := by
          rw [List.all_eq_true]
          intro e he
          have he_in := hneed i (d₁, d₂) hq hval e (Finset.mem_toList.mp he)
          exact hedge_keep i.castSucc e ((pathAssignment_edge_eq_true P e i.castSucc).mp he_in)
        have h2 : (insert d₂ (quadBoundary d₁ d₂)).toList.all
            (fun e ↦ crossKeepEdge T₀ Tℓ ℓ e i.succ) = true := by
          rw [List.all_eq_true]
          intro e he
          have he_in := hkeep i (d₁, d₂) hq hval e (Finset.mem_toList.mp he)
          exact hedge_keep i.succ e ((pathAssignment_edge_eq_true P e i.succ).mp he_in)
        simp only [crossKeep, h1, h2, Bool.and_self] at hv
        cases hv

/-! ### Section 2.2: Solution SAT Formulation (`main.tex:203-208`) -/

/-- Propositional variables for the **Solution SAT formulation (`\ref{s:satSolution}`,
`main.tex:203-208`)**: all `I.numInputs` paths share the exact same `centerEdge` variables for
their final triangulation. -/
inductive SolutionSATVar (I : ReconfigInstance) (lengths : Fin I.numInputs → ℕ) where
  /-- Shared center-triangulation edge variable `e_center(u, v)`. -/
  | centerEdge (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
  /-- Non-terminal edge variable `e_p(u, v, i)` on path `p`. -/
  | pathEdge (p : Fin I.numInputs) (e : Sym2 (EuclideanSpace ℝ (Fin 2)))
      (i : Fin (lengths p + 1))
  /-- Flip variable `f_p(d₁, d₂, i)` on path `p`. -/
  | pathFlip (p : Fin I.numInputs) (d₁ d₂ : Sym2 (EuclideanSpace ℝ (Fin 2)))
      (i : Fin (lengths p))

/-- Variable-relabeling map embedding path `p`'s variables into `SolutionSATVar`, identifying
step `Fin.last (lengths p)` edge variables with the shared `centerEdge` variables. -/
def solutionVarMap (I : ReconfigInstance) (lengths : Fin I.numInputs → ℕ)
    (p : Fin I.numInputs) : PathSATVar (lengths p) → SolutionSATVar I lengths
  | .edge e i =>
      if i = Fin.last (lengths p) then .centerEdge e else .pathEdge p e i
  | .flip d₁ d₂ i => .pathFlip p d₁ d₂ i

/-- Complete **Solution SAT formulation (`\ref{s:satSolution}`, `main.tex:203-208`)**: models all
`I.numInputs` paths starting at `I.inputs p` with length `lengths p` and sharing the terminal
center edge variables via `CNF.relabel`. -/
noncomputable def solutionSAT (I : ReconfigInstance) (lengths : Fin I.numInputs → ℕ) :
    CNF (SolutionSATVar I lengths) :=
  (List.finRange I.numInputs).flatMap fun p ↦
    (startClauses I.pts (I.inputs p) (lengths p) ++
      transitionClauses I.pts (lengths p)).relabel (solutionVarMap I lengths p)

/-- **Soundness and completeness of the Solution SAT formulation (`\ref{s:satSolution}`,
`main.tex:207`)**: for any nonempty reconfiguration instance (`0 < I.numInputs`), `solutionSAT I
lengths` is satisfiable if and only if there exists a solution `sol : ReconfigSolution I` with path
lengths `lengths`. -/
theorem solutionSAT_satisfiable_iff (I : ReconfigInstance) (lengths : Fin I.numInputs → ℕ)
    (hne : 0 < I.numInputs) :
    (solutionSAT I lengths).Satisfiable ↔
      ∃ sol : ReconfigSolution I, sol.lengths = lengths := by
  classical
  constructor
  · rintro ⟨σ, hsat⟩
    simp only [solutionSAT, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, CNF.eval_relabel,
      CNF.eval_append, Bool.and_eq_true, forall_true_left] at hsat
    have hpaths : ∀ p : Fin I.numInputs,
        ∃ (Tend : PlanarTriangulation I.pts) (P : FlipPath (I.inputs p) Tend (lengths p)),
          ∀ e ∈ allEdges I.pts, σ (.centerEdge e) = true ↔ e ∈ Tend.edges := by
      intro p
      obtain ⟨hstart, htrans⟩ := hsat p
      obtain ⟨Tend, P, hP⟩ :=
        exists_path_of_start_transition I.generalPosition (I.inputs p) (lengths p)
          (σ ∘ solutionVarMap I lengths p) hstart htrans
      refine ⟨Tend, P, fun e he ↦ ?_⟩
      have h := hP (Fin.last (lengths p)) e he
      rw [P.end_eq] at h
      simpa [Function.comp, solutionVarMap] using h
    choose ends paths hend_match using hpaths
    let p0 : Fin I.numInputs := ⟨0, hne⟩
    let C : PlanarTriangulation I.pts := ends p0
    have hcenter_eq : ∀ p : Fin I.numInputs, ends p = C := by
      intro p
      apply PlanarTriangulation.ext_edges I.generalPosition
      ext e
      by_cases he : e ∈ allEdges I.pts
      · exact (hend_match p e he).symm.trans (hend_match p0 e he)
      · exact ⟨fun h ↦ absurd ((ends p).edges_subset_allEdges h) he,
          fun h ↦ absurd (C.edges_subset_allEdges h) he⟩
    refine ⟨⟨C, lengths, fun p ↦ (hcenter_eq p) ▸ paths p⟩, rfl⟩
  · rintro ⟨sol, rfl⟩
    let σ : SolutionSATVar I sol.lengths → Bool := fun
      | .centerEdge e => decide (e ∈ sol.center.edges)
      | .pathEdge p e i => pathAssignment (sol.paths p) (.edge e i)
      | .pathFlip p d₁ d₂ i => pathAssignment (sol.paths p) (.flip d₁ d₂ i)
    refine ⟨σ, ?_⟩
    simp only [solutionSAT, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, CNF.eval_relabel,
      CNF.eval_append, Bool.and_eq_true, forall_true_left]
    intro p
    have hcomp : σ ∘ solutionVarMap I sol.lengths p = pathAssignment (sol.paths p) := by
      funext v
      cases v with
      | edge e i =>
        simp only [Function.comp, solutionVarMap]
        split_ifs with hi
        · subst hi
          apply Bool.eq_iff_iff.mpr
          rw [pathAssignment_edge_eq_true, (sol.paths p).end_eq]
          simp [σ]
        · rfl
      | flip d₁ d₂ i => rfl
    rw [hcomp]
    exact ⟨pathAssignment_eval_start (sol.paths p),
      pathAssignment_eval_transition I.generalPosition (sol.paths p)⟩

end Papers.arxiv_2603_21293
