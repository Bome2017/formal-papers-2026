module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23330.BowtieSlabs
public import Papers.arxiv_2604_23330.AlgoGeneralRegion

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameterized Intersection Helpers: General Zone Bound and Slab Bounding Box

This module builds the geometric foundations for Section 4.3 (`AlgoParameterized.lean`,
Theorem 4.3):

1. **General `Line2D` Zone Bound** (`zone_facet_sum_le_line`, `sum_zone_deg_le_line`): extends
   the 2D Zone Theorem from non-vertical lines to arbitrary (including vertical) `Line2D`s.
2. **Open Slab Geometry & Enlarged Bounding Box** (`BowtieSlab.toOpenSet`,
   `validBowtieSlabs_open_disjoint`, `slabHPsM`, `SlabBBoxValid`, `enlargeBBoxForSlabsM`,
   `bbox_slab_openCell_witness`, `bbox_slab_edgeCell_witness`): enlarges the hourglass DCEL
   bounding box in `O(k² + n k)` so every slab boundary and slab-hourglass crossing lies inside
   `(-xm, xm) × (-ym, ym)`.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: General `Line2D` 2D Zone Bound on `ValidDCEL` -/

/-- **General 2D Zone Theorem for arbitrary (vertical or non-vertical) `Line2D`s**:
for any finite set `L` of pairwise distinct lines in `ℝ²` and any `ℓ₀ : Line2D` distinct (as a
point set) from every line in `L`, the sum of facet counts across all cells in the zone of `ℓ₀`
is at most `10 * L.card + 2`. -/
theorem zone_facet_sum_le_line (L : Finset Line2D) (ℓ₀ : Line2D)
    (hdist : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂)
    (hne : ∀ ℓ ∈ L, ℓ.toSet ≠ ℓ₀.toSet)
    [DecidablePred fun p : (L → Bool) × L ↦ ArrInZone L ℓ₀ p.1 ∧ ArrIsFacet L p.1 p.2]
    [Fintype ((L → Bool) × L)] :
    (Finset.univ.filter fun p : (L → Bool) × L ↦
      ArrInZone L ℓ₀ p.1 ∧ ArrIsFacet L p.1 p.2).card ≤ 10 * L.card + 2 := by
  classical
  suffices hmain : ∀ (M : Finset Line2D),
      (∀ ℓ₁ ∈ M, ∀ ℓ₂ ∈ M, ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂) →
      (∀ ℓ ∈ M, ℓ.toSet ≠ ℓ₀.toSet) →
      (Finset.univ.filter fun p : (M → Bool) × M ↦
        ArrInZone M ℓ₀ p.1 ∧ ArrIsFacet M p.1 p.2).card ≤ 10 * M.card + 2 by
    convert hmain L hdist hne using 2; ext x; simp
  intro L hdist hne
  by_cases hb : ℓ₀.b ≠ 0
  · let nv : NonVerticalLine := ⟨-ℓ₀.a / ℓ₀.b, ℓ₀.c / ℓ₀.b⟩
    have hzero : ∀ p : Pt, nv.toLine2D.eval p = 0 ↔ ℓ₀.eval p = 0 := by
      intro p
      simp only [nv, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords]
      constructor <;> intro h
      · have hmul : (-ℓ₀.a / ℓ₀.b * p 0 + -1 * p 1 - -(ℓ₀.c / ℓ₀.b)) * ℓ₀.b = 0 := by
          rw [h, zero_mul]
        field_simp [hb] at hmul; linarith
      · field_simp [hb]; linarith
    have hset : nv.toLine2D.toSet = ℓ₀.toSet := by
      ext p; rw [Line2D.mem_toSet_iff_eval, Line2D.mem_toSet_iff_eval, hzero]
    have hzone_eq : ∀ σ : L → Bool, ArrInZone L ℓ₀ σ ↔ ArrInZone L nv.toLine2D σ := by
      intro σ; simp only [arrInZone_iff, hzero]
    have hne' : ∀ ℓ ∈ L, ℓ.toSet ≠ nv.toLine2D.toSet := fun ℓ hℓ ↦ hset ▸ hne ℓ hℓ
    simpa only [hzone_eq] using zone_facet_sum_le L nv hdist hne'
  · push Not at hb
    have ha : ℓ₀.a ≠ 0 := ℓ₀.nondegenerate.resolve_right (not_not.2 hb)
    let swapLine : Line2D → Line2D := fun ℓ ↦ ⟨ℓ.b, ℓ.a, ℓ.c, ℓ.nondegenerate.symm⟩
    have hinv : ∀ ℓ, swapLine (swapLine ℓ) = ℓ := fun ℓ ↦ by ext <;> rfl
    have hsw_inj : Function.Injective swapLine := fun a b h ↦ by
      have := congrArg swapLine h; rwa [hinv, hinv] at this
    let swapPt : Pt → Pt := fun p ↦ mkPt (p 1) (p 0)
    have hsw_eval : ∀ (ℓ : Line2D) (p : Pt), (swapLine ℓ).eval (swapPt p) = ℓ.eval p := by
      intro ℓ p; simp only [Line2D.eval_coords, swapLine, swapPt, mkPt_zero, mkPt_one]; ring
    let nv : NonVerticalLine := ⟨0, ℓ₀.c / ℓ₀.a⟩
    have hnv_zero : ∀ p : Pt, nv.toLine2D.eval (swapPt p) = 0 ↔ ℓ₀.eval p = 0 := by
      intro p
      simp only [nv, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords, swapPt, mkPt_zero, mkPt_one, hb, zero_mul,
          zero_add, add_zero]
      constructor <;> intro h
      · have hmul : (-1 * p 0 - -(ℓ₀.c / ℓ₀.a)) * ℓ₀.a = 0 := by rw [h, zero_mul]
        field_simp [ha] at hmul; linarith
      · field_simp [ha]; linarith
    set L' : Finset Line2D := L.image swapLine
    have hL'_card : L'.card = L.card := Finset.card_image_of_injective _ hsw_inj
    have hL'_dist : ∀ ℓ₁ ∈ L', ∀ ℓ₂ ∈ L', ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂ := by
      intro a ha' b hb' heq
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 ha'
      obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hb'
      have hset : a₀.toSet = b₀.toSet := by
        ext p
        have hp : swapPt p ∈ (swapLine a₀).toSet ↔ swapPt p ∈ (swapLine b₀).toSet := by rw [heq]
        rwa [Line2D.mem_toSet_iff_eval, Line2D.mem_toSet_iff_eval, hsw_eval, hsw_eval,
          ← Line2D.mem_toSet_iff_eval, ← Line2D.mem_toSet_iff_eval] at hp
      rw [hdist a₀ ha₀ b₀ hb₀ hset]
    have hL'_ne : ∀ ℓ ∈ L', ℓ.toSet ≠ nv.toLine2D.toSet := by
      intro a ha' heq
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 ha'
      apply hne a₀ ha₀
      ext p
      have hp : swapPt p ∈ (swapLine a₀).toSet ↔ swapPt p ∈ nv.toLine2D.toSet := by rw [heq]
      rwa [Line2D.mem_toSet_iff_eval, Line2D.mem_toSet_iff_eval, hsw_eval, hnv_zero,
        ← Line2D.mem_toSet_iff_eval, ← Line2D.mem_toSet_iff_eval] at hp
    have hbound := zone_facet_sum_le L' nv hL'_dist hL'_ne
    rw [hL'_card] at hbound
    have hmem_L : ∀ x : L', swapLine x.1 ∈ L := fun x ↦ by
      obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.1 x.2
      rw [← hmeq, hinv]; exact hm
    let mapSw : (L → Bool) × L → (L' → Bool) × L' := fun ⟨σ, ℓ⟩ ↦
      (fun x ↦ σ ⟨swapLine x.1, hmem_L x⟩, ⟨swapLine ℓ.1, Finset.mem_image.2 ⟨ℓ.1, ℓ.2, rfl⟩⟩)
    have hinj : Function.Injective mapSw := by
      intro a b heq
      have h2 : a.2 = b.2 := Subtype.ext (hsw_inj (congrArg (fun x ↦ x.2.1) heq))
      have h1 : a.1 = b.1 := by
        funext ℓ
        have hval := congrFun (congrArg Prod.fst heq)
          ⟨swapLine ℓ.1, Finset.mem_image.2 ⟨ℓ.1, ℓ.2, rfl⟩⟩
        dsimp only [mapSw] at hval
        have hsub : (⟨swapLine (swapLine ℓ.1),
            hmem_L ⟨swapLine ℓ.1, Finset.mem_image.2 ⟨ℓ.1, ℓ.2, rfl⟩⟩⟩ : L) = ℓ :=
          Subtype.ext (hinv ℓ.1)
        simpa only [hsub] using hval
      exact Prod.ext h1 h2
    set S := Finset.univ.filter fun p : (L → Bool) × L ↦ ArrInZone L ℓ₀ p.1 ∧ ArrIsFacet L p.1 p.2
    set S' := Finset.univ.filter fun p : (L' → Bool) × L' ↦
      ArrInZone L' nv.toLine2D p.1 ∧ ArrIsFacet L' p.1 p.2
    have hsub : S.image mapSw ⊆ S' := by
      intro y hy
      obtain ⟨⟨σ, ℓ⟩, hp, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨⟨⟨q0, hq0⟩, ⟨p0, hp0_0, hp0⟩⟩, ⟨qf, hqf0, hqf⟩⟩ := (Finset.mem_filter.1 hp).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hev_x : ∀ (x : L') (p : Pt), x.1.eval (swapPt p) = (swapLine x.1).eval p := by
        intro x p
        obtain ⟨m, _, hm⟩ := Finset.mem_image.1 x.2
        rw [← hm, hinv, hsw_eval]
      refine ⟨⟨⟨swapPt q0, fun x ↦ by
            simpa only [lineSat_iff_eval, hev_x] using hq0 ⟨swapLine x.1, hmem_L x⟩⟩,
        ⟨swapPt p0, (hnv_zero p0).2 hp0_0, fun x ↦ by
            simpa only [lineSatClosed_iff_eval, hev_x] using hp0 ⟨swapLine x.1, hmem_L x⟩⟩⟩,
        ⟨swapPt qf, by rw [hsw_eval]; exact hqf0, fun x hx ↦ ?_⟩⟩
      have hne_l : (⟨swapLine x.1, hmem_L x⟩ : L) ≠ ℓ := by
        intro h; apply hx; apply Subtype.ext
        have h1 : swapLine x.1 = ℓ.1 := congrArg Subtype.val h
        have h2 := congrArg swapLine h1; rw [hinv] at h2; exact h2
      simpa only [lineSat_iff_eval, hev_x] using hqf ⟨swapLine x.1, hmem_L x⟩ hne_l
    calc S.card = (S.image mapSw).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S'.card := Finset.card_le_card hsub
      _ ≤ 10 * L.card + 2 := hbound

/-- **General Zone Degree Bound on `ValidDCEL`**: for any `ℓ₀ : Line2D` distinct (as a point set)
from every active arrangement line and bounding-box wall of `D`, and any duplicate-free list `fs`
of face IDs whose closed cells meet `ℓ₀`, the sum of their degrees is at most
`10 * Ls.length + 42`. -/
theorem sum_zone_deg_le_line {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign) (ℓ₀ : Line2D)
    (hne : ∀ s : EdgeSupport, ValidSupport Ls.length s → (s.toLine Ls D.xm D.ym).toSet ≠ ℓ₀.toSet)
    (fs : List ℕ) (hnd : fs.Nodup)
    (hzone : ∀ f ∈ fs, f < D.faces.size ∧
      ∃ p : Pt, ℓ₀.eval p = 0 ∧ cellClosed Ls Ls.length D.xm D.ym (faceSign f) p) :
    (fs.map fun f ↦ (D.faces[f]!).length).sum ≤ 10 * Ls.length + 42 := by
  classical
  set k := Ls.length
  let actLines : List Line2D :=
    [Line2D.vertical (-D.xm), Line2D.vertical D.xm,
      Line2D.horizontal (-D.ym), Line2D.horizontal D.ym] ++ Ls.map NonVerticalLine.toLine2D
  set L : Finset Line2D := actLines.toFinset
  have hL_card : L.card ≤ k + 4 := by
    calc L.card ≤ actLines.length := List.toFinset_card_le _
      _ = k + 4 := by
        simp only [actLines, k, List.length_append, List.length_cons, List.length_nil,
          List.length_map]
        omega
  have hmem_L : ∀ s : EdgeSupport, ValidSupport k s → s.toLine Ls D.xm D.ym ∈ L := by
    intro s hs
    refine List.mem_toFinset.2 ?_
    cases s with
    | boxLeft => simp [actLines]
    | boxRight => simp [actLines]
    | boxBottom => simp [actLines]
    | boxTop => simp [actLines]
    | arrLine i =>
      simp only [actLines, EdgeSupport.toLine_arrLine,
          List.mem_append, List.mem_map]
      right
      exact ⟨Ls[i], List.getElem_mem hs, by rw [getLine_eq_getElem hs]⟩
  have hfrom_L : ∀ ℓ ∈ L, ∃ s : EdgeSupport, ValidSupport k s ∧ s.toLine Ls D.xm D.ym = ℓ := by
    intro ℓ hℓ
    have hmem := List.mem_toFinset.1 hℓ
    simp only [actLines, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hmem
    rcases hmem with (rfl | rfl | rfl | rfl) | ⟨a, ha, rfl⟩
    · exact ⟨.boxLeft, trivial, rfl⟩
    · exact ⟨.boxRight, trivial, rfl⟩
    · exact ⟨.boxBottom, trivial, rfl⟩
    · exact ⟨.boxTop, trivial, rfl⟩
    · rw [List.mem_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      exact ⟨.arrLine i, hi, by simp [getLine_eq_getElem hi]⟩
  have hdist : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁.toSet = ℓ₂.toSet → ℓ₁ = ℓ₂ := by
    intro ℓ₁ h1 ℓ₂ h2 hset
    obtain ⟨s₁, hs₁, rfl⟩ := hfrom_L ℓ₁ h1
    obtain ⟨s₂, hs₂, rfl⟩ := hfrom_L ℓ₂ h2
    rw [suppLine_inj le_rfl hV.hnodup hV.hbbox hs₁ hs₂ hset]
  have hne_L : ∀ ℓ ∈ L, ℓ.toSet ≠ ℓ₀.toSet := by
    intro ℓ hℓ
    obtain ⟨s, hs, rfl⟩ := hfrom_L ℓ hℓ
    exact hne s hs
  have hzone_bound := zone_facet_sum_le_line L ℓ₀ hdist hne_L
  set pairs : List (ℕ × ℕ) := fs.flatMap fun f ↦ (D.faces[f]!).map fun h ↦ (f, h)
  have hpairs_len : pairs.length = (fs.map fun f ↦ (D.faces[f]!).length).sum := by
    have haux : ∀ Lf : List ℕ,
        (Lf.flatMap fun f ↦ (D.faces[f]!).map fun h ↦ (f, h)).length =
        (Lf.map fun f ↦ (D.faces[f]!).length).sum := by
      intro Lf
      induction Lf with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, List.length_append, List.length_map, ih]
    exact haux fs
  let toSign : ℕ → (L → Bool) := fun f ℓ ↦
    suppSign (faceSign f) (Classical.choose (hfrom_L ℓ.1 ℓ.2))
  have htoSign_eq : ∀ (f : ℕ) (s : EdgeSupport) (hs : ValidSupport k s),
      toSign f ⟨s.toLine Ls D.xm D.ym, hmem_L s hs⟩ = suppSign (faceSign f) s := by
    intro f s hs
    dsimp only [toSign]
    set ℓ : L := ⟨s.toLine Ls D.xm D.ym, hmem_L s hs⟩
    have hch_v := (Classical.choose_spec (hfrom_L ℓ.1 ℓ.2)).1
    have hch_e := (Classical.choose_spec (hfrom_L ℓ.1 ℓ.2)).2
    have heq : Classical.choose (hfrom_L ℓ.1 ℓ.2) = s :=
      suppLine_inj le_rfl hV.hnodup hV.hbbox hch_v hs (congrArg Line2D.toSet hch_e)
    rw [heq]
  set S_zone := Finset.univ.filter fun p : (L → Bool) × L ↦
    ArrInZone L ℓ₀ p.1 ∧ ArrIsFacet L p.1 p.2
  have hpairs_nodup : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun f hf ↦ ?_, ?_⟩
    · exact (List.Nodup.of_map _ (hV.face_valid f (hzone f hf).1).supp_nodup).map
        (fun _ _ h ↦ congrArg Prod.snd h)
    · exact hnd.imp fun hne' x hx1 hx2 ↦ by
        simp only [List.mem_map] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
        exact hne' (congrArg Prod.fst h2).symm
  let emb : {p // p ∈ pairs.toFinset} → (L → Bool) × L := fun ⟨⟨f, h⟩, hp⟩ ↦
    let hf_lt : f < D.faces.size := by
      obtain ⟨f', hf', hmap⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
      obtain ⟨_, _, heq⟩ := List.mem_map.1 hmap
      cases heq; exact (hzone f hf').1
    let hh : h ∈ D.faces[f]! := by
      obtain ⟨f', _, hmap⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
      obtain ⟨h', hh', heq⟩ := List.mem_map.1 hmap
      cases heq; exact hh'
    let s := (D.hedges[h]!).supp
    (toSign f, ⟨s.toLine Ls D.xm D.ym, hmem_L s ((hV.face_valid f hf_lt).supp_valid h hh).1⟩)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨f₁, h₁⟩, hp₁⟩ ⟨⟨f₂, h₂⟩, hp₂⟩ heq
    apply Subtype.ext
    have get_f : ∀ f h, (f, h) ∈ pairs.toFinset → f ∈ fs ∧ h ∈ D.faces[f]! := by
      intro f h hp
      obtain ⟨f', hf', hmap⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
      obtain ⟨h', hh', heq'⟩ := List.mem_map.1 hmap
      cases heq'; exact ⟨hf', hh'⟩
    obtain ⟨hf₁_fs, hh₁⟩ := get_f f₁ h₁ hp₁
    obtain ⟨hf₂_fs, hh₂⟩ := get_f f₂ h₂ hp₂
    have hf₁_lt := (hzone f₁ hf₁_fs).1
    have hf₂_lt := (hzone f₂ hf₂_fs).1
    have hf_eq : f₁ = f₂ := by
      by_contra hne_f
      obtain ⟨i, hi, hdiff⟩ := hV.faces_disjoint f₁ f₂ hf₁_lt hf₂_lt hne_f
      have hsig := congrFun (congrArg Prod.fst heq)
        ⟨(EdgeSupport.arrLine i).toLine Ls D.xm D.ym, hmem_L (.arrLine i) hi⟩
      dsimp only [emb] at hsig
      rw [htoSign_eq f₁ (.arrLine i) hi, htoSign_eq f₂ (.arrLine i) hi] at hsig
      exact hdiff hsig
    subst hf_eq
    have hfv := hV.face_valid f₁ hf₁_lt
    have hsupp_eq : (D.hedges[h₁]!).supp = (D.hedges[h₂]!).supp :=
      suppLine_inj le_rfl hV.hnodup hV.hbbox (hfv.supp_valid h₁ hh₁).1
        (hfv.supp_valid h₂ hh₂).1 (congrArg Line2D.toSet (congrArg (fun z ↦ z.2.1) heq))
    have hh_eq : h₁ = h₂ := by
      rw [List.mem_iff_getElem] at hh₁ hh₂
      obtain ⟨i₁, hi₁, rfl⟩ := hh₁; obtain ⟨i₂, hi₂, rfl⟩ := hh₂
      have h1 : ((D.faces[f₁]!).map fun h ↦ (D.hedges[h]!).supp)[i₁]'(by simpa using hi₁) =
          ((D.faces[f₁]!).map fun h ↦ (D.hedges[h]!).supp)[i₂]'(by simpa using hi₂) := by
        simpa using hsupp_eq
      have hi_eq := (List.Nodup.getElem_inj_iff hfv.supp_nodup).1 h1
      subst hi_eq; rfl
    exact Prod.ext rfl hh_eq
  have hemb_sub : pairs.toFinset.attach.image emb ⊆ S_zone := by
    intro y hy
    obtain ⟨⟨⟨f, h⟩, hp⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨f', hf', hmap⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 hp)
    obtain ⟨h', hh', heq'⟩ := List.mem_map.1 hmap
    cases heq'
    obtain ⟨hf_lt, pz, hpz0, hpz_cl⟩ := hzone f hf'
    have hfv := hV.face_valid f hf_lt
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · obtain ⟨q, hq⟩ := hfv.open_nonempty
      refine ⟨q, fun ℓ ↦ ?_⟩
      obtain ⟨s', hs', hseq⟩ := hfrom_L ℓ.1 ℓ.2
      have hℓ_eq : ℓ = ⟨s'.toLine Ls D.xm D.ym, hmem_L s' hs'⟩ := Subtype.ext hseq.symm
      rw [hℓ_eq]; dsimp only [emb]; rw [htoSign_eq f s' hs']; exact hq s' hs'
    · refine ⟨pz, hpz0, fun ℓ ↦ ?_⟩
      obtain ⟨s', hs', hseq⟩ := hfrom_L ℓ.1 ℓ.2
      have hℓ_eq : ℓ = ⟨s'.toLine Ls D.xm D.ym, hmem_L s' hs'⟩ := Subtype.ext hseq.symm
      rw [hℓ_eq]; dsimp only [emb]; rw [htoSign_eq f s' hs']; exact hpz_cl s' hs'
    · refine ⟨(D.hedges[h]!).midPt, ?_, fun ℓ' hℓ' ↦ ?_⟩
      · have hg := hfv.edge_geom h hh'
        dsimp only [emb]
        have hmid : (D.hedges[h]!).midPt =
            (1 - (1 / 2 : ℝ)) • (D.hedges[h]!).origPt + (1 / 2 : ℝ) • (D.hedges[h]!).dstPt := by
          apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
        rw [hmid, Line2D.eval_affine_comb, hg.2.1, hg.2.2.1]; ring
      · obtain ⟨s', hs', hseq⟩ := hfrom_L ℓ'.1 ℓ'.2
        have hℓ'_eq : ℓ' = ⟨s'.toLine Ls D.xm D.ym, hmem_L s' hs'⟩ := Subtype.ext hseq.symm
        rw [hℓ'_eq]; dsimp only [emb]; rw [htoSign_eq f s' hs']
        have hs'_ne : s' ≠ (D.hedges[h]!).supp := by
          intro heq_s; apply hℓ'; rw [hℓ'_eq]; exact Subtype.ext (by dsimp [emb]; rw [heq_s])
        exact hfv.edge_facet h hh' s' hs' hs'_ne
  calc (fs.map fun f ↦ (D.faces[f]!).length).sum
      = pairs.length := hpairs_len.symm
    _ = pairs.toFinset.card := (List.toFinset_card_of_nodup hpairs_nodup).symm
    _ = pairs.toFinset.attach.card := Finset.card_attach.symm
    _ = (pairs.toFinset.attach.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
    _ ≤ S_zone.card := Finset.card_le_card hemb_sub
    _ ≤ 10 * L.card + 2 := hzone_bound
    _ ≤ 10 * k + 42 := by omega

/-! ### Part 2: Open Slab Geometry, Half-Plane Conversion, and Enlarged Bounding Box -/

/-- Open interior of a `BowtieSlab ℝ`:
`{(x, y) | x ∈ (xLo, xHi), lower(x) < y < upper(x)}`. -/
@[expose] def BowtieSlab.toOpenSet (T : BowtieSlab ℝ) : Set Pt :=
  {p : Pt | InOpenSlab T.xLo T.xHi (p 0) ∧
    T.lower.eval (p 0) < p 1 ∧ p 1 < T.upper.eval (p 0)}

theorem BowtieSlab.mem_toOpenSet_iff {T : BowtieSlab ℝ} {p : Pt} :
    p ∈ T.toOpenSet ↔
      InOpenSlab T.xLo T.xHi (p 0) ∧
      T.lower.eval (p 0) < p 1 ∧ p 1 < T.upper.eval (p 0) := Iff.rfl

theorem BowtieSlab.toOpenSet_subset_toSet (T : BowtieSlab ℝ) : T.toOpenSet ⊆ T.toSet := by
  intro p ⟨⟨h1, h2⟩, hL, hU⟩
  exact ⟨⟨fun a ha ↦ (h1 a ha).le, fun b hb ↦ (h2 b hb).le⟩, hL.le, hU.le⟩

/-- Distinct slabs in a `ValidBowtieSlabs` decomposition have pairwise disjoint open interiors
(because their open `x`-intervals are strictly ordered left-to-right). -/
theorem validBowtieSlabs_open_disjoint {L U : ℝ → ℝ} {xLo : Option ℝ}
    {slabs : List (BowtieSlab ℝ)} (hV : ValidBowtieSlabs L U xLo slabs) :
    slabs.Pairwise (fun T₁ T₂ ↦ Disjoint T₁.toOpenSet T₂.toOpenSet) := by
  have hxLo_ge : ∀ {xLo' : Option ℝ} {ss : List (BowtieSlab ℝ)},
      ValidBowtieSlabs L U xLo' ss → ∀ T ∈ ss, ∀ b : ℝ, xLo' = some b →
        ∀ p ∈ T.toOpenSet, b < p 0 := by
    intro xLo' ss hVs
    induction ss generalizing xLo' with
    | nil => exact False.elim hVs
    | cons s rest ih =>
      cases rest with
      | nil =>
        obtain ⟨hx1, -, -⟩ := hVs
        intro T hT b hb p hp
        simp only [List.mem_singleton] at hT; subst hT
        exact hp.1.1 b (hx1.trans hb)
      | cons t ts =>
        obtain ⟨c, hx1, -, hlt, -, hVt⟩ := hVs
        intro T hT b hb p hp
        rcases List.mem_cons.1 hT with rfl | hmem
        · exact hp.1.1 b (hx1.trans hb)
        · have hcp : c < p 0 := ih hVt T hmem c rfl p hp
          rw [hb, optLt_some_some] at hlt; linarith
  induction slabs generalizing xLo with
  | nil => exact False.elim hV
  | cons s rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons t ts =>
      obtain ⟨b, -, hxHi, -, -, hVt⟩ := hV
      refine List.pairwise_cons.2 ⟨fun T hT ↦ ?_, ih hVt⟩
      rw [Set.disjoint_left]
      intro p hp1 hp2
      have hlt1 : p 0 < b := hp1.1.2 b hxHi
      have hgt2 : b < p 0 := hxLo_ge hVt T hT b rfl p hp2
      linarith

/-- Convert a `BowtieSlab R` into `≤ 4` closed half-planes whose intersection equals `T.toSet`. -/
def slabHPsM {R : Type} (T : BowtieSlab R) : GeomM R (ConvexRegionData R) := do
  let z ← gConst 0
  let o ← gConst 1
  let no ← gNeg o
  let nlb ← gNeg T.lower.b
  let nua ← gNeg T.upper.a
  let hpLo : HalfPlaneData R := ⟨T.lower.a, no, nlb⟩
  let hpHi : HalfPlaneData R := ⟨nua, o, T.upper.b⟩
  let base : ConvexRegionData R := [hpLo, hpHi]
  let withHi : ConvexRegionData R := match T.xHi with
    | none => base
    | some b => ⟨o, z, b⟩ :: base
  match T.xLo with
  | none => pure withHi
  | some a => do
    let na ← gNeg a
    pure (⟨no, z, na⟩ :: withHi)

theorem eval_slabHPsM (T : BowtieSlab ℝ) :
    ((slabHPsM T).eval realGeomOracle).toSet = T.toSet ∧
    (slabHPsM T).countQueries realGeomOracle ≤ 6 := by
  have hmem : ((slabHPsM T).eval realGeomOracle).toSet = T.toSet := by
    ext p
    simp only [slabHPsM, eval_bind, eval_gConst, eval_gNeg, Rat.cast_zero, Rat.cast_one,
      BowtieSlab.mem_toSet_iff, inClosedSlab_iff, AffineData.eval_coords]
    cases hxLo : T.xLo with
    | none =>
      cases hxHi : T.xHi with
      | none =>
        simp only [eval_pure, mem_convexRegionData_toSet, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩, by linarith, by linarith⟩
        · rintro ⟨-, h1, h2⟩; exact ⟨by linarith, by linarith⟩
      | some b =>
        simp only [eval_pure, mem_convexRegionData_toSet, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        constructor
        · rintro ⟨hb, h1, h2⟩
          exact ⟨⟨(fun _ h ↦ by cases h), (fun b' hb' ↦ by cases hb'; linarith)⟩,
            by linarith, by linarith⟩
        · rintro ⟨⟨-, hb⟩, h1, h2⟩
          have := hb b rfl; exact ⟨by linarith, by linarith, by linarith⟩
    | some a =>
      cases hxHi : T.xHi with
      | none =>
        simp only [eval_bind, eval_gNeg, eval_pure, mem_convexRegionData_toSet, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        constructor
        · rintro ⟨ha, h1, h2⟩
          exact ⟨⟨(fun a' ha' ↦ by cases ha'; linarith), (fun _ h ↦ by cases h)⟩,
            by linarith, by linarith⟩
        · rintro ⟨⟨ha, -⟩, h1, h2⟩
          have := ha a rfl; exact ⟨by linarith, by linarith, by linarith⟩
      | some b =>
        simp only [eval_bind, eval_gNeg, eval_pure, mem_convexRegionData_toSet, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        constructor
        · rintro ⟨ha, hb, h1, h2⟩
          exact ⟨⟨(fun a' ha' ↦ by cases ha'; linarith), (fun b' hb' ↦ by cases hb'; linarith)⟩,
            by linarith, by linarith⟩
        · rintro ⟨⟨ha, hb⟩, h1, h2⟩
          have := ha a rfl; have := hb b rfl
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨hmem, ?_⟩
  simp only [slabHPsM, countQueries_bind, countQueries_gConst, countQueries_gNeg]
  cases T.xLo <;> simp

/-- Enlarged bounding box validity for a list of non-vertical lines `Ls` and a list of bowtie
slabs `slabs`: contains all pairwise crossings of `Ls`, all finite `xLo`/`xHi` of `slabs`, all
crossings of `T.lower`/`T.upper` with each other and with `Ls` (with a margin of `1`), and bounds
all values of `Ls`, `T.lower`, `T.upper` on `[-XM, XM]` strictly inside `(-YM, YM)`. -/
structure SlabBBoxValid (Ls : List NonVerticalLine) (slabs : List (BowtieSlab ℝ))
    (XM YM : ℝ) : Prop where
  bbox : BBoxValid Ls XM YM
  xm_gt_one : 1 < XM
  lines_cross : ∀ ℓ₁ ∈ Ls, ∀ ℓ₂ ∈ Ls, ℓ₁.slope ≠ ℓ₂.slope →
    |(ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope)| + 1 ≤ XM
  slab_x : ∀ T ∈ slabs,
    (∀ a, T.xLo = some a → |a| + 1 ≤ XM) ∧ (∀ b, T.xHi = some b → |b| + 1 ≤ XM)
  slab_lu : ∀ T ∈ slabs, T.lower.a ≠ T.upper.a →
    |(T.upper.b - T.lower.b) / (T.lower.a - T.upper.a)| + 1 ≤ XM
  slab_line : ∀ T ∈ slabs, ∀ ℓ ∈ Ls,
    (T.lower.a ≠ ℓ.slope → |(ℓ.intercept - T.lower.b) / (T.lower.a - ℓ.slope)| + 1 ≤ XM) ∧
    (T.upper.a ≠ ℓ.slope → |(ℓ.intercept - T.upper.b) / (T.upper.a - ℓ.slope)| + 1 ≤ XM)
  slab_y : ∀ T ∈ slabs, |T.lower.a| * XM + |T.lower.b| < YM ∧ |T.upper.a| * XM + |T.upper.b| < YM

private def updateCrossXM {R : Type} (a₁ b₁ a₂ b₂ acc : R) : GeomM R R := do
  let da ← gSub a₁ a₂
  let z ← gConst 0
  let eqA ← gEq da z
  if eqA then pure acc
  else
    let db ← gSub b₂ b₁
    let x ← gDiv db da
    let ax ← gAbs x
    gMax acc ax

private theorem eval_updateCrossXM (a₁ b₁ a₂ b₂ acc : ℝ) :
    let res := (updateCrossXM a₁ b₁ a₂ b₂ acc).eval realGeomOracle
    acc ≤ res ∧
    (a₁ ≠ a₂ → |(b₂ - b₁) / (a₁ - a₂)| ≤ res) ∧
    (updateCrossXM a₁ b₁ a₂ b₂ acc).countQueries realGeomOracle ≤ 9 := by
  simp only [updateCrossXM, eval_bind, countQueries_bind, eval_gSub, eval_gConst, Rat.cast_zero,
    countQueries_gSub, countQueries_gConst, countQueries_gEq]
  by_cases hda : a₁ - a₂ = 0
  · have heq : (gEq (a₁ - a₂) (0 : ℝ)).eval realGeomOracle = true :=
      (eval_gEq_eq_true _ _).2 hda
    simp only [heq, ↓reduceIte, eval_pure, countQueries_pure]
    exact ⟨le_rfl, fun hne ↦ absurd (sub_eq_zero.1 hda) hne, by omega⟩
  · have hne : (gEq (a₁ - a₂) (0 : ℝ)).eval realGeomOracle = false :=
      (eval_gEq_eq_false _ _).2 hda
    simp only [hne, Bool.false_eq_true, ↓reduceIte, eval_bind, countQueries_bind, eval_gSub,
      eval_gDiv, eval_gAbs, eval_gMax, countQueries_gSub, countQueries_gDiv, countQueries_gMax]
    have hqA := countQueries_gAbs_le ((b₂ - b₁) / (a₁ - a₂))
    exact ⟨le_max_left _ _, fun _ ↦ le_max_right _ _, by omega⟩

private def scanCrossLineM {R : Type} (a b : R) : List (LineData R) → R → GeomM R R
  | [], acc => pure acc
  | ℓ :: rest, acc => do
    gTick
    let acc' ← updateCrossXM a b ℓ.slope ℓ.intercept acc
    scanCrossLineM a b rest acc'

private theorem eval_scanCrossLineM (a b : ℝ) :
    ∀ (Ls : List NonVerticalLine) (acc : ℝ),
      let res := (scanCrossLineM a b (Ls.map NonVerticalLine.toData) acc).eval realGeomOracle
      acc ≤ res ∧
      (∀ ℓ ∈ Ls, a ≠ ℓ.slope → |(ℓ.intercept - b) / (a - ℓ.slope)| ≤ res) ∧
      (scanCrossLineM a b (Ls.map NonVerticalLine.toData) acc).countQueries realGeomOracle ≤
        10 * Ls.length := by
  intro Ls
  induction Ls with
  | nil =>
    intro acc
    simp only [List.map_nil, scanCrossLineM, eval_pure, countQueries_pure, List.length_nil]
    exact ⟨le_rfl, (fun _ h _ ↦ by cases h), le_rfl⟩
  | cons ℓ rest ih =>
    intro acc
    simp only [List.map_cons, scanCrossLineM, eval_bind, countQueries_bind, countQueries_gTick,
      List.length_cons, NonVerticalLine.toData_slope, NonVerticalLine.toData_intercept]
    obtain ⟨h1, h2, hq1⟩ := eval_updateCrossXM a b ℓ.slope ℓ.intercept acc
    set acc' := (updateCrossXM a b ℓ.slope ℓ.intercept acc).eval realGeomOracle
    obtain ⟨h3, h4, hq2⟩ := ih acc'
    refine ⟨h1.trans h3, fun x hx hne ↦ ?_, by omega⟩
    rcases List.mem_cons.1 hx with rfl | hm
    · exact (h2 hne).trans h3
    · exact h4 x hm hne

private def optAbsMaxM {R : Type} (o : Option R) (acc : R) : GeomM R R :=
  match o with
  | none => pure acc
  | some a => do let aa ← gAbs a; gMax acc aa

private theorem eval_optAbsMaxM (o : Option ℝ) (x : ℝ) :
    x ≤ (optAbsMaxM o x).eval realGeomOracle ∧
    (∀ v, o = some v → |v| ≤ (optAbsMaxM o x).eval realGeomOracle) ∧
    (optAbsMaxM o x).countQueries realGeomOracle ≤ 4 := by
  cases o with
  | none => exact ⟨le_rfl, (fun _ h ↦ by cases h), by simp [optAbsMaxM]⟩
  | some v =>
    simp only [optAbsMaxM, eval_bind, eval_gAbs, eval_gMax, countQueries_bind, countQueries_gMax]
    have hqA := countQueries_gAbs_le v
    exact ⟨le_max_left _ _, (fun v' hv' ↦ by cases hv'; exact le_max_right _ _), by omega⟩

private def scanSlabsXM {R : Type} (Ls : List (LineData R)) :
    List (BowtieSlab R) → R → GeomM R R
  | [], acc => pure acc
  | T :: rest, acc => do
    gTick
    let acc1 ← optAbsMaxM T.xLo acc
    let acc2 ← optAbsMaxM T.xHi acc1
    let acc3 ← updateCrossXM T.lower.a T.lower.b T.upper.a T.upper.b acc2
    let acc4 ← scanCrossLineM T.lower.a T.lower.b Ls acc3
    let acc5 ← scanCrossLineM T.upper.a T.upper.b Ls acc4
    scanSlabsXM Ls rest acc5

private theorem eval_scanSlabsXM (Ls : List NonVerticalLine) :
    ∀ (slabs : List (BowtieSlab ℝ)) (acc : ℝ),
      let res := (scanSlabsXM (Ls.map NonVerticalLine.toData) slabs acc).eval realGeomOracle
      acc ≤ res ∧
      (∀ T ∈ slabs, (∀ a, T.xLo = some a → |a| ≤ res) ∧ (∀ b, T.xHi = some b → |b| ≤ res)) ∧
      (∀ T ∈ slabs, T.lower.a ≠ T.upper.a →
        |(T.upper.b - T.lower.b) / (T.lower.a - T.upper.a)| ≤ res) ∧
      (∀ T ∈ slabs, ∀ ℓ ∈ Ls,
        (T.lower.a ≠ ℓ.slope → |(ℓ.intercept - T.lower.b) / (T.lower.a - ℓ.slope)| ≤ res) ∧
        (T.upper.a ≠ ℓ.slope → |(ℓ.intercept - T.upper.b) / (T.upper.a - ℓ.slope)| ≤ res)) ∧
      (scanSlabsXM (Ls.map NonVerticalLine.toData) slabs acc).countQueries realGeomOracle ≤
        (20 * Ls.length + 18) * slabs.length := by
  intro slabs
  induction slabs with
  | nil =>
    intro acc
    simp only [scanSlabsXM, eval_pure, countQueries_pure, List.length_nil, mul_zero]
    exact ⟨le_rfl, (fun _ h ↦ by cases h), (fun _ h _ ↦ by cases h),
      (fun _ h _ _ ↦ by cases h), le_rfl⟩
  | cons T rest ih =>
    intro acc
    obtain ⟨h1, hlo1, hq1⟩ := eval_optAbsMaxM T.xLo acc
    set acc1 := (optAbsMaxM T.xLo acc).eval realGeomOracle
    obtain ⟨h2, hhi2, hq2⟩ := eval_optAbsMaxM T.xHi acc1
    set acc2 := (optAbsMaxM T.xHi acc1).eval realGeomOracle
    obtain ⟨h3, hlu3, hq3⟩ := eval_updateCrossXM T.lower.a T.lower.b T.upper.a T.upper.b acc2
    set acc3 := (updateCrossXM T.lower.a T.lower.b T.upper.a T.upper.b acc2).eval realGeomOracle
    obtain ⟨h4, hl4, hq4⟩ := eval_scanCrossLineM T.lower.a T.lower.b Ls acc3
    set acc4 := (scanCrossLineM T.lower.a T.lower.b
      (Ls.map NonVerticalLine.toData) acc3).eval realGeomOracle
    obtain ⟨h5, hu5, hq5⟩ := eval_scanCrossLineM T.upper.a T.upper.b Ls acc4
    set acc5 := (scanCrossLineM T.upper.a T.upper.b
      (Ls.map NonVerticalLine.toData) acc4).eval realGeomOracle
    obtain ⟨h6, hR1, hR2, hR3, hqR⟩ := ih acc5
    have hstep_ev : (scanSlabsXM (Ls.map NonVerticalLine.toData) (T :: rest) acc).eval
        realGeomOracle =
        (scanSlabsXM (Ls.map NonVerticalLine.toData) rest acc5).eval realGeomOracle := by
      simp only [scanSlabsXM, eval_bind, acc1, acc2, acc3, acc4, acc5]
    have hstep_q : (scanSlabsXM (Ls.map NonVerticalLine.toData) (T :: rest) acc).countQueries
        realGeomOracle ≤ 1 + 4 + 4 + 9 + 10 * Ls.length + 10 * Ls.length +
        (scanSlabsXM (Ls.map NonVerticalLine.toData) rest acc5).countQueries realGeomOracle := by
      simp only [scanSlabsXM, countQueries_bind, countQueries_gTick]
      dsimp only [acc1, acc2, acc3, acc4, acc5] at hq1 hq2 hq3 hq4 hq5 ⊢
      omega
    rw [hstep_ev]
    refine ⟨((((h1.trans h2).trans h3).trans h4).trans h5).trans h6, ?_, ?_, ?_, ?_⟩
    · intro S hS
      rcases List.mem_cons.1 hS with rfl | hm
      · exact ⟨fun a ha ↦ ((((hlo1 a ha).trans h2).trans h3).trans h4).trans (h5.trans h6),
          fun b hb ↦ (((hhi2 b hb).trans h3).trans h4).trans (h5.trans h6)⟩
      · exact hR1 S hm
    · intro S hS hne
      rcases List.mem_cons.1 hS with rfl | hm
      · exact ((hlu3 hne).trans h4).trans (h5.trans h6)
      · exact hR2 S hm hne
    · intro S hS ℓ hℓ
      rcases List.mem_cons.1 hS with rfl | hm
      · exact ⟨fun hne ↦ (hl4 ℓ hℓ hne).trans (h5.trans h6), fun hne ↦ (hu5 ℓ hℓ hne).trans h6⟩
      · exact hR3 S hm ℓ hℓ
    · simp only [List.length_cons]
      have : (20 * Ls.length + 18) * (rest.length + 1) =
          (20 * Ls.length + 18) * rest.length + (20 * Ls.length + 18) := by ring
      omega

private def scanLinesYM {R : Type} (xm : R) : List (LineData R) → R → GeomM R R
  | [], acc => pure acc
  | ℓ :: rest, acc => do
    gTick
    let aa ← gAbs ℓ.slope
    let ab ← gAbs ℓ.intercept
    let p ← gMul aa xm
    let s ← gAdd p ab
    let acc' ← gMax acc s
    scanLinesYM xm rest acc'

private theorem eval_scanLinesYM (xm : ℝ) :
    ∀ (Ls : List NonVerticalLine) (acc : ℝ),
      let res := (scanLinesYM xm (Ls.map NonVerticalLine.toData) acc).eval realGeomOracle
      acc ≤ res ∧
      (∀ ℓ ∈ Ls, |ℓ.slope| * xm + |ℓ.intercept| ≤ res) ∧
      (scanLinesYM xm (Ls.map NonVerticalLine.toData) acc).countQueries realGeomOracle ≤
        10 * Ls.length := by
  intro Ls
  induction Ls with
  | nil =>
    intro acc
    simp only [List.map_nil, scanLinesYM, eval_pure, countQueries_pure, List.length_nil]
    exact ⟨le_rfl, (fun _ h ↦ by cases h), le_rfl⟩
  | cons ℓ rest ih =>
    intro acc
    simp only [List.map_cons, scanLinesYM, eval_bind, countQueries_bind, countQueries_gTick,
      eval_gAbs, eval_gMul, eval_gAdd, eval_gMax, countQueries_gMul, countQueries_gAdd,
        countQueries_gMax, NonVerticalLine.toData_slope, NonVerticalLine.toData_intercept,
          List.length_cons]
    have hq1 := countQueries_gAbs_le ℓ.slope
    have hq2 := countQueries_gAbs_le ℓ.intercept
    obtain ⟨h1, h2, hqR⟩ := ih (max acc (|ℓ.slope| * xm + |ℓ.intercept|))
    refine ⟨(le_max_left _ _).trans h1, fun x hx ↦ ?_, by omega⟩
    rcases List.mem_cons.1 hx with rfl | hm
    · exact (le_max_right _ _).trans h1
    · exact h2 x hm

private def scanSlabsYM {R : Type} (xm : R) : List (BowtieSlab R) → R → GeomM R R
  | [], acc => pure acc
  | T :: rest, acc => do
    gTick
    let al ← gAbs T.lower.a
    let bl ← gAbs T.lower.b
    let pl ← gMul al xm
    let sl ← gAdd pl bl
    let acc1 ← gMax acc sl
    let au ← gAbs T.upper.a
    let bu ← gAbs T.upper.b
    let pu ← gMul au xm
    let su ← gAdd pu bu
    let acc2 ← gMax acc1 su
    scanSlabsYM xm rest acc2

private theorem eval_scanSlabsYM (xm : ℝ) :
    ∀ (slabs : List (BowtieSlab ℝ)) (acc : ℝ),
      let res := (scanSlabsYM xm slabs acc).eval realGeomOracle
      acc ≤ res ∧
      (∀ T ∈ slabs, |T.lower.a| * xm + |T.lower.b| ≤ res ∧ |T.upper.a| * xm + |T.upper.b| ≤ res) ∧
      (scanSlabsYM xm slabs acc).countQueries realGeomOracle ≤ 19 * slabs.length := by
  intro slabs
  induction slabs with
  | nil =>
    intro acc
    simp only [scanSlabsYM, eval_pure, countQueries_pure, List.length_nil, mul_zero]
    exact ⟨le_rfl, (fun _ h ↦ by cases h), le_rfl⟩
  | cons T rest ih =>
    intro acc
    simp only [scanSlabsYM, eval_bind, countQueries_bind, countQueries_gTick, eval_gAbs,
      eval_gMul, eval_gAdd, eval_gMax, countQueries_gMul, countQueries_gAdd, countQueries_gMax,
      List.length_cons]
    have hq1 := countQueries_gAbs_le T.lower.a
    have hq2 := countQueries_gAbs_le T.lower.b
    have hq3 := countQueries_gAbs_le T.upper.a
    have hq4 := countQueries_gAbs_le T.upper.b
    set acc1 := max acc (|T.lower.a| * xm + |T.lower.b|)
    set acc2 := max acc1 (|T.upper.a| * xm + |T.upper.b|)
    obtain ⟨h1, h2, hqR⟩ := ih acc2
    refine ⟨((le_max_left _ _).trans (le_max_left _ _)).trans h1, fun S hS ↦ ?_, by omega⟩
    rcases List.mem_cons.1 hS with rfl | hm
    · exact ⟨((le_max_right _ _).trans (le_max_left _ _)).trans h1, (le_max_right _ _).trans h1⟩
    · exact h2 S hm

/-- Compute an enlarged bounding box `(xm, ym)` satisfying `SlabBBoxValid Ls slabs xm ym` in
`O(m² + |slabs| * m)` operations. -/
def enlargeBBoxForSlabsM {R : Type} (Ls : List (LineData R)) (slabs : List (BowtieSlab R)) :
    GeomM R (R × R) := do
  let (xm0, _) ← computeBBoxM Ls
  let xm1 ← scanSlabsXM Ls slabs xm0
  let one ← gConst 1
  let xm ← gAdd xm1 one
  let ym1 ← scanLinesYM xm Ls one
  let ym2 ← scanSlabsYM xm slabs ym1
  let ym ← gAdd ym2 one
  pure (xm, ym)

theorem eval_enlargeBBoxForSlabsM (Ls : List NonVerticalLine) (slabs : List (BowtieSlab ℝ)) :
    let res := (enlargeBBoxForSlabsM (Ls.map NonVerticalLine.toData) slabs).eval realGeomOracle
    SlabBBoxValid Ls slabs res.1 res.2 ∧
    (enlargeBBoxForSlabsM (Ls.map NonVerticalLine.toData) slabs).countQueries realGeomOracle ≤
      9 * Ls.length ^ 2 + 20 * Ls.length * slabs.length +
        21 * Ls.length + 37 * slabs.length + 7 := by
  have hB0 := eval_computeBBoxM Ls
  have hq0 := countQueries_computeBBoxM_le (Ls.map NonVerticalLine.toData)
  rw [List.length_map] at hq0
  set p0 := (computeBBoxM (Ls.map NonVerticalLine.toData)).eval realGeomOracle
  obtain ⟨hxm1_ge, hS_x, hS_lu, hS_l, hq1⟩ := eval_scanSlabsXM Ls slabs p0.1
  set xm1 := (scanSlabsXM (Ls.map NonVerticalLine.toData) slabs p0.1).eval realGeomOracle
  set xm : ℝ := xm1 + 1
  obtain ⟨hym1_ge, hL_y, hq2⟩ := eval_scanLinesYM xm Ls 1
  set ym1 := (scanLinesYM xm (Ls.map NonVerticalLine.toData) 1).eval realGeomOracle
  obtain ⟨hym2_ge, hS_y, hq3⟩ := eval_scanSlabsYM xm slabs ym1
  set ym2 := (scanSlabsYM xm slabs ym1).eval realGeomOracle
  have hp0_eq : (computeBBoxM (Ls.map NonVerticalLine.toData)).eval realGeomOracle = (p0.1, p0.2) :=
    rfl
  have hev : (enlargeBBoxForSlabsM (Ls.map NonVerticalLine.toData) slabs).eval realGeomOracle =
      (xm, ym2 + 1) := by
    simp only [enlargeBBoxForSlabsM, eval_bind, hp0_eq, eval_gConst, eval_gAdd, Rat.cast_one,
      eval_pure]
    rfl
  have hq : (enlargeBBoxForSlabsM (Ls.map NonVerticalLine.toData) slabs).countQueries
      realGeomOracle ≤ 9 * Ls.length ^ 2 + 20 * Ls.length * slabs.length + 21 * Ls.length +
      37 * slabs.length + 7 := by
    simp only [enlargeBBoxForSlabsM, countQueries_bind, hp0_eq, countQueries_gConst,
      countQueries_gAdd, countQueries_pure, eval_gConst, eval_gAdd, Rat.cast_one]
    dsimp only [p0, xm1, xm, ym1, ym2] at hq0 hq1 hq2 hq3 ⊢
    have hmul : (20 * Ls.length + 18) * slabs.length =
        20 * Ls.length * slabs.length + 18 * slabs.length := by ring
    omega
  rw [hev]
  refine ⟨⟨⟨by linarith [hB0.1], by linarith, fun ℓ₁ h1 ℓ₂ h2 hne ↦ by
        linarith [hB0.2.2.1 ℓ₁ h1 ℓ₂ h2 hne], fun ℓ hℓ ↦ by linarith [hL_y ℓ hℓ]⟩,
      by linarith [hB0.1],
      fun ℓ₁ h1 ℓ₂ h2 hne ↦ by linarith [hB0.2.2.1 ℓ₁ h1 ℓ₂ h2 hne],
      fun T hT ↦ ⟨fun a ha ↦ by linarith [(hS_x T hT).1 a ha],
        fun b hb ↦ by linarith [(hS_x T hT).2 b hb]⟩,
      fun T hT hne ↦ by linarith [hS_lu T hT hne],
      fun T hT ℓ hℓ ↦ ⟨fun hne ↦ by linarith [(hS_l T hT ℓ hℓ).1 hne],
        fun hne ↦ by linarith [(hS_l T hT ℓ hℓ).2 hne]⟩,
      fun T hT ↦ ⟨by linarith [(hS_y T hT).1], by linarith [(hS_y T hT).2]⟩⟩, hq⟩

private theorem list_exists_between {lo hi : List ℝ} (hlo : lo ≠ []) (hhi : hi ≠ [])
    (hlt : ∀ u ∈ lo, ∀ v ∈ hi, u < v) :
    ∃ y : ℝ, (∀ u ∈ lo, u < y) ∧ (∀ v ∈ hi, y < v) := by
  have hexMax : ∀ L : List ℝ, L ≠ [] → ∃ m ∈ L, ∀ u ∈ L, u ≤ m := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons a rest ih =>
      intro _
      cases rest with
      | nil =>
        exact ⟨a, List.mem_cons_self, fun u hu ↦ by
          simp only [List.mem_singleton] at hu; subst hu; exact le_rfl⟩
      | cons b bs =>
        obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil _ _)
        by_cases ham : a ≤ m
        · refine ⟨m, List.mem_cons_of_mem a hm, fun u hu ↦ ?_⟩
          rcases List.mem_cons.1 hu with rfl | hu'
          · exact ham
          · exact hle u hu'
        · refine ⟨a, List.mem_cons_self, fun u hu ↦ ?_⟩
          rcases List.mem_cons.1 hu with rfl | hu'
          · exact le_rfl
          · exact (hle u hu').trans (le_of_not_ge ham)
  have hexMin : ∀ L : List ℝ, L ≠ [] → ∃ m ∈ L, ∀ v ∈ L, m ≤ v := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons a rest ih =>
      intro _
      cases rest with
      | nil =>
        exact ⟨a, List.mem_cons_self, fun v hv ↦ by
          simp only [List.mem_singleton] at hv; subst hv; exact le_rfl⟩
      | cons b bs =>
        obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil _ _)
        by_cases ham : a ≤ m
        · refine ⟨a, List.mem_cons_self, fun v hv ↦ ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv'
          · exact le_rfl
          · exact ham.trans (hle v hv')
        · refine ⟨m, List.mem_cons_of_mem a hm, fun v hv ↦ ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv'
          · exact le_of_not_ge ham
          · exact hle v hv'
  obtain ⟨mLo, hmLo, hleLo⟩ := hexMax lo hlo
  obtain ⟨mHi, hmHi, hleHi⟩ := hexMin hi hhi
  have hm : mLo < mHi := hlt mLo hmLo mHi hmHi
  exact ⟨(mLo + mHi) / 2, fun u hu ↦ by linarith [hleLo u hu], fun v hv ↦ by linarith [hleHi v hv]⟩

private theorem slab_slide_x_props {Ls : List NonVerticalLine} {slabs : List (BowtieSlab ℝ)}
    {xm ym : ℝ} (hSB : SlabBBoxValid Ls slabs xm ym) {T : BowtieSlab ℝ} (hT : T ∈ slabs)
    {px : ℝ} (hpx_slab : InOpenSlab T.xLo T.xHi px) (hout : ¬(|px| < xm)) :
    let x1 : ℝ := if px ≤ -xm then -(xm - 1 / 2) else xm - 1 / 2
    |x1| < xm ∧ InOpenSlab T.xLo T.xHi x1 ∧
    (∀ a₁ b₁ a₂ b₂ : ℝ,
      (a₁ ≠ a₂ → |(b₂ - b₁) / (a₁ - a₂)| + 1 ≤ xm) →
      a₁ * px + b₁ < a₂ * px + b₂ → a₁ * x1 + b₁ < a₂ * x1 + b₂) := by
  intro x1
  have hxm_gt : 1 < xm := hSB.xm_gt_one
  have hx1_abs : |x1| < xm := by
    dsimp only [x1]; split_ifs <;> rw [abs_lt] <;> constructor <;> linarith
  have hx1_slab : InOpenSlab T.xLo T.xHi x1 := by
    constructor
    · intro a ha
      have ha_bd := (hSB.slab_x T hT).1 a ha
      have ha_lo : -xm + 1 ≤ a := by linarith [(abs_le.1 (show |a| ≤ xm - 1 by linarith)).1]
      have ha_hi : a ≤ xm - 1 := (abs_le.1 (show |a| ≤ xm - 1 by linarith)).2
      have hpa : a < px := hpx_slab.1 a ha
      dsimp only [x1]; split_ifs with hle
      · linarith
      · linarith
    · intro b hb
      have hb_bd := (hSB.slab_x T hT).2 b hb
      have hb_lo : -xm + 1 ≤ b := by linarith [(abs_le.1 (show |b| ≤ xm - 1 by linarith)).1]
      have hb_hi : b ≤ xm - 1 := (abs_le.1 (show |b| ≤ xm - 1 by linarith)).2
      have hpb : px < b := hpx_slab.2 b hb
      dsimp only [x1]; split_ifs with hle
      · linarith
      · rw [abs_lt] at hout; push Not at hout
        have hge : xm ≤ px := hout (by linarith)
        linarith
  refine ⟨hx1_abs, hx1_slab, fun a₁ b₁ a₂ b₂ hcr hlt ↦ ?_⟩
  by_cases ha : a₁ = a₂
  · rw [ha] at hlt ⊢; linarith
  · have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.2 ha
    set xc := (b₂ - b₁) / (a₁ - a₂)
    have hxc : |xc| + 1 ≤ xm := hcr ha
    have hfac : ∀ x : ℝ, (a₂ * x + b₂) - (a₁ * x + b₁) = -(a₁ - a₂) * (x - xc) := by
      intro x; dsimp only [xc]; field_simp [hsub]; ring
    have h1 : 0 < -(a₁ - a₂) * (px - xc) := by linarith [hfac px]
    have hlo : -xm + 1 ≤ xc := by linarith [(abs_le.1 (show |xc| ≤ xm - 1 by linarith)).1]
    have hhi : xc ≤ xm - 1 := (abs_le.1 (show |xc| ≤ xm - 1 by linarith)).2
    have h2 : 0 < (px - xc) * (x1 - xc) := by
      dsimp only [x1]; split_ifs with hle
      · nlinarith
      · rw [abs_lt] at hout; push Not at hout
        have hge : xm ≤ px := hout (by linarith)
        nlinarith
    have hsq : 0 < (px - xc) ^ 2 :=
      sq_pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at h1; linarith)
    have h3 : 0 < -(a₁ - a₂) * (x1 - xc) := by nlinarith
    linarith [hfac x1]

private theorem slab_eval_abs_lt {Ls : List NonVerticalLine} {slabs : List (BowtieSlab ℝ)}
    {xm ym : ℝ} (hSB : SlabBBoxValid Ls slabs xm ym) {T : BowtieSlab ℝ} (hT : T ∈ slabs)
    {x : ℝ} (hx : |x| ≤ xm) : |T.lower.eval x| < ym ∧ |T.upper.eval x| < ym := by
  obtain ⟨hL, hU⟩ := hSB.slab_y T hT
  constructor
  · calc |T.lower.a * x + T.lower.b| ≤ |T.lower.a * x| + |T.lower.b| := abs_add_le _ _
      _ = |T.lower.a| * |x| + |T.lower.b| := by rw [abs_mul]
      _ ≤ |T.lower.a| * xm + |T.lower.b| := by gcongr
      _ < ym := hL
  · calc |T.upper.a * x + T.upper.b| ≤ |T.upper.a * x| + |T.upper.b| := abs_add_le _ _
      _ = |T.upper.a| * |x| + |T.upper.b| := by rw [abs_mul]
      _ ≤ |T.upper.a| * xm + |T.upper.b| := by gcongr
      _ < ym := hU

private theorem div_swap_eq (a₁ b₁ a₂ b₂ : ℝ) (hne : a₁ ≠ a₂) :
    (b₂ - b₁) / (a₁ - a₂) = (b₁ - b₂) / (a₂ - a₁) := by
  have h1 : a₁ - a₂ ≠ 0 := sub_ne_zero.2 hne
  have h2 : a₂ - a₁ ≠ 0 := sub_ne_zero.2 hne.symm
  field_simp [h1, h2]; ring

/-- **Slab-Open-Cell Bounding-Box Witness**: under `SlabBBoxValid`, if a slab interior
`T.toOpenSet` intersects an unbounded open cell of `Ls`, then it intersects that open cell
strictly inside the bounding box `(-xm, xm) × (-ym, ym)`. -/
theorem bbox_slab_openCell_witness {Ls : List NonVerticalLine} {slabs : List (BowtieSlab ℝ)}
    {xm ym : ℝ} (hSB : SlabBBoxValid Ls slabs xm ym) {T : BowtieSlab ℝ} (hT : T ∈ slabs)
    {σ : ℕ → Bool} {p : Pt} (hpT : p ∈ T.toOpenSet)
    (hpL : ∀ i, i < Ls.length → lineSat (σ i) (getLine Ls i).toLine2D p) :
    ∃ q : Pt, q ∈ T.toOpenSet ∧ cellOpen Ls Ls.length xm ym σ q := by
  have hmk : ∀ q : Pt, |q 0| < xm → |q 1| < ym →
      (∀ i, i < Ls.length → lineSat (σ i) (getLine Ls i).toLine2D q) →
      cellOpen Ls Ls.length xm ym σ q := by
    intro q hqx hqy hqL s hs
    cases s with
    | boxLeft =>
      simp only [lineSat_iff_eval, suppSign_boxLeft, EdgeSupport.toLine_boxLeft, Line2D.eval_coords,
        Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c, ↓reduceIte,
              zero_mul, add_zero]; linarith [(abs_lt.1 hqx).1]
    | boxRight =>
      simp only [lineSat_iff_eval, suppSign_boxRight, EdgeSupport.toLine_boxRight,
          Line2D.eval_coords, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
              Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]; linarith [(abs_lt.1 hqx).2]
    | boxBottom =>
      simp only [lineSat_iff_eval, suppSign_boxBottom,
        EdgeSupport.toLine_boxBottom, Line2D.eval_coords, Line2D.horizontal_a, Line2D.horizontal_b,
          Line2D.horizontal_c,
              ↓reduceIte, zero_mul, zero_add]; linarith [(abs_lt.1 hqy).1]
    | boxTop =>
      simp only [lineSat_iff_eval, suppSign_boxTop, EdgeSupport.toLine_boxTop, Line2D.eval_coords,
        Line2D.horizontal_a, Line2D.horizontal_b, Line2D.horizontal_c,
              Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]; linarith [(abs_lt.1 hqy).2]
    | arrLine i => exact hqL i hs
  by_cases hin : |p 0| < xm
  · obtain ⟨hLy, hUy⟩ := slab_eval_abs_lt hSB hT hin.le
    have hpy : |p 1| < ym := abs_lt.2 ⟨by linarith [(abs_lt.1 hLy).1, hpT.2.1],
      by linarith [(abs_lt.1 hUy).2, hpT.2.2]⟩
    exact ⟨p, hpT, hmk p hin hpy hpL⟩
  · obtain ⟨hx1_abs, hx1_slab, hno_cross⟩ := slab_slide_x_props hSB hT hpT.1 hin
    set x1 : ℝ := if p 0 ≤ -xm then -(xm - 1 / 2) else xm - 1 / 2
    have hL_eval : ∀ i (hi : i < Ls.length),
        (σ i = true → p 1 < (getLine Ls i).eval (p 0)) ∧
        (σ i = false → (getLine Ls i).eval (p 0) < p 1) := by
      intro i hi
      have hs := hpL i hi
      simp only [lineSat_iff_eval, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords, NonVerticalLine.eval_coords] at hs ⊢
      constructor <;> intro h <;> rw [h] at hs <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs <;> linarith
    let loVals : List ℝ := T.lower.eval x1 ::
      ((List.range Ls.length).filter (fun i ↦ σ i == false)).map fun i ↦ (getLine Ls i).eval x1
    let hiVals : List ℝ := T.upper.eval x1 ::
      ((List.range Ls.length).filter (fun i ↦ σ i == true)).map fun i ↦ (getLine Ls i).eval x1
    have hlo_lt_hi : ∀ u ∈ loVals, ∀ v ∈ hiVals, u < v := by
      intro u hu v hv
      simp only [loVals, hiVals, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range,
        beq_iff_eq] at hu hv
      rcases hu with rfl | ⟨i, ⟨hi, hsi⟩, rfl⟩
      · rcases hv with rfl | ⟨j, ⟨hj, hsj⟩, rfl⟩
        · exact hno_cross T.lower.a T.lower.b T.upper.a T.upper.b (hSB.slab_lu T hT)
            (lt_trans hpT.2.1 hpT.2.2)
        · have hj_mem : getLine Ls j ∈ Ls := by
            rw [getLine_eq_getElem hj]; exact List.getElem_mem hj
          exact hno_cross T.lower.a T.lower.b (getLine Ls j).slope (getLine Ls j).intercept
            (hSB.slab_line T hT _ hj_mem).1 (lt_trans hpT.2.1 ((hL_eval j hj).1 hsj))
      · have hi_mem : getLine Ls i ∈ Ls := by
          rw [getLine_eq_getElem hi]; exact List.getElem_mem hi
        rcases hv with rfl | ⟨j, ⟨hj, hsj⟩, rfl⟩
        · exact hno_cross (getLine Ls i).slope (getLine Ls i).intercept T.upper.a T.upper.b
            (fun hne ↦ by
              rw [div_swap_eq _ _ _ _ hne]
              exact (hSB.slab_line T hT _ hi_mem).2 hne.symm)
            (lt_trans ((hL_eval i hi).2 hsi) hpT.2.2)
        · have hj_mem : getLine Ls j ∈ Ls := by
            rw [getLine_eq_getElem hj]; exact List.getElem_mem hj
          exact hno_cross (getLine Ls i).slope (getLine Ls i).intercept
            (getLine Ls j).slope (getLine Ls j).intercept
            (hSB.lines_cross _ hi_mem _ hj_mem)
            (lt_trans ((hL_eval i hi).2 hsi) ((hL_eval j hj).1 hsj))
    obtain ⟨y1, hyLo, hyHi⟩ := list_exists_between (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      hlo_lt_hi
    have hLy1 : T.lower.eval x1 < y1 := hyLo _ List.mem_cons_self
    have hUy1 : y1 < T.upper.eval x1 := hyHi _ List.mem_cons_self
    obtain ⟨hLyB, hUyB⟩ := slab_eval_abs_lt hSB hT hx1_abs.le
    have hy1_abs : |y1| < ym := abs_lt.2 ⟨by linarith [(abs_lt.1 hLyB).1],
      by linarith [(abs_lt.1 hUyB).2]⟩
    refine ⟨mkPt x1 y1, ⟨by simpa using hx1_slab, by simpa using hLy1, by simpa using hUy1⟩,
      hmk (mkPt x1 y1) (by simpa using hx1_abs) (by simpa using hy1_abs) fun i hi ↦ ?_⟩
    simp only [lineSat_iff_eval, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
      NonVerticalLine.toLine2D_c, Line2D.eval_coords, mkPt_zero, mkPt_one]
    cases hsi : σ i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmem : (getLine Ls i).eval x1 ∈ loVals := List.mem_cons_of_mem _
        (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hi, by simp [hsi]⟩, rfl⟩)
      have hlt := hyLo _ hmem
      simp only [NonVerticalLine.eval_coords] at hlt; linarith
    | true =>
      simp only [↓reduceIte]
      have hmem : (getLine Ls i).eval x1 ∈ hiVals := List.mem_cons_of_mem _
        (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hi, by simp [hsi]⟩, rfl⟩)
      have hlt := hyHi _ hmem
      simp only [NonVerticalLine.eval_coords] at hlt; linarith

/-- **Slab-Edge-Cell Bounding-Box Witness**: under `SlabBBoxValid`, if `T.toOpenSet` hits an
unbounded 1D open edge cell on `Ls[i]`, it hits that same open edge cell strictly inside
`(-xm, xm) × (-ym, ym)`. -/
theorem bbox_slab_edgeCell_witness {Ls : List NonVerticalLine} {slabs : List (BowtieSlab ℝ)}
    {xm ym : ℝ} (hSB : SlabBBoxValid Ls slabs xm ym) {T : BowtieSlab ℝ} (hT : T ∈ slabs)
    {i : ℕ} (hi : i < Ls.length) {σ : ℕ → Bool} {p : Pt} (hpT : p ∈ T.toOpenSet)
    (hp_on : (getLine Ls i).toLine2D.eval p = 0)
    (hp_sat : ∀ j, j < Ls.length → j ≠ i → lineSat (σ j) (getLine Ls j).toLine2D p) :
    ∃ q : Pt, q ∈ T.toOpenSet ∧ |q 0| < xm ∧ |q 1| < ym ∧
      (getLine Ls i).toLine2D.eval q = 0 ∧
      ∀ j, j < Ls.length → j ≠ i → lineSat (σ j) (getLine Ls j).toLine2D q := by
  have hi_mem : getLine Ls i ∈ Ls := by rw [getLine_eq_getElem hi]; exact List.getElem_mem hi
  have hp_y : p 1 = (getLine Ls i).eval (p 0) := by
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords] at hp_on
    simp only [NonVerticalLine.eval_coords]; linarith
  by_cases hin : |p 0| < xm
  · exact ⟨p, hpT, hin, hp_y ▸ bbox_abs_eval_lt hSB.bbox hi_mem hin.le, hp_on, hp_sat⟩
  · obtain ⟨hx1_abs, hx1_slab, hno_cross⟩ := slab_slide_x_props hSB hT hpT.1 hin
    set x1 : ℝ := if p 0 ≤ -xm then -(xm - 1 / 2) else xm - 1 / 2
    set y1 : ℝ := (getLine Ls i).eval x1
    have hy1_abs : |y1| < ym := bbox_abs_eval_lt hSB.bbox hi_mem hx1_abs.le
    have hLy : T.lower.eval x1 < y1 :=
      hno_cross T.lower.a T.lower.b (getLine Ls i).slope (getLine Ls i).intercept
        (hSB.slab_line T hT _ hi_mem).1
        (by
          have h1 := hpT.2.1; rw [hp_y] at h1
          simpa only [AffineData.eval_coords, NonVerticalLine.eval_coords] using h1)
    have hUy : y1 < T.upper.eval x1 :=
      hno_cross (getLine Ls i).slope (getLine Ls i).intercept T.upper.a T.upper.b
        (fun hne ↦ by rw [div_swap_eq _ _ _ _ hne]; exact (hSB.slab_line T hT _ hi_mem).2 hne.symm)
        (by
          have h1 := hpT.2.2; rw [hp_y] at h1
          simpa only [AffineData.eval_coords, NonVerticalLine.eval_coords] using h1)
    refine ⟨mkPt x1 y1, ⟨by simpa using hx1_slab, by simpa using hLy, by simpa using hUy⟩,
      by simpa using hx1_abs, by simpa using hy1_abs, ?_, fun j hj hjne ↦ ?_⟩
    · simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, mkPt_zero, mkPt_one, y1, NonVerticalLine.eval_coords]; ring
    · have hj_mem : getLine Ls j ∈ Ls := by rw [getLine_eq_getElem hj]; exact List.getElem_mem hj
      have hs := hp_sat j hj hjne
      simp only [lineSat_iff_eval, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords, mkPt_zero, mkPt_one] at hs ⊢
      cases hbj : σ j with
      | true =>
        simp only [hbj, ↓reduceIte] at hs ⊢
        have hlt : (getLine Ls i).slope * p 0 + (getLine Ls i).intercept <
            (getLine Ls j).slope * p 0 + (getLine Ls j).intercept := by
          simp only [NonVerticalLine.eval_coords] at hp_y; linarith
        have h1 := hno_cross _ _ _ _ (hSB.lines_cross _ hi_mem _ hj_mem) hlt
        simp only [y1, NonVerticalLine.eval_coords]; linarith
      | false =>
        simp only [hbj, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        have hlt : (getLine Ls j).slope * p 0 + (getLine Ls j).intercept <
            (getLine Ls i).slope * p 0 + (getLine Ls i).intercept := by
          simp only [NonVerticalLine.eval_coords] at hp_y; linarith
        have h1 := hno_cross _ _ _ _ (hSB.lines_cross _ hj_mem _ hi_mem) hlt
        simp only [y1, NonVerticalLine.eval_coords]; linarith


end Papers.arxiv_2604_23330

end
