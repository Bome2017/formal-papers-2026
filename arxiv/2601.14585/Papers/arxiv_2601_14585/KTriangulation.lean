module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakamigawa, "Star Decompositions of
   a Cyclic Polygon", arXiv:2601.14585, https://arxiv.org/abs/2601.14585. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14585.UniformPolygonExistence

/-!
# `k`-Triangulations and Maximal Star Decompositions of `P_n^k`

Formalization of Proposition `prop_k_triangulation` from Tomoki Nakamigawa, *Star Decompositions of
a Cyclic Polygon* (`arXiv:2601.14585`, Section 3): every maximal star decomposition of a uniform
edge-length cyclic polygon `P_n^k` is a `k`-star decomposition (and contains no `(k + 1)`-crossing).

## Main declarations

- `CyclicPolygon.IsKStar.exists_crossing_excluding_edge`:
  every `m`-star contains an `m`-crossing among its edges avoiding any given edge.
- `CyclicPolygon.IsUniformLength.star_edges_in_diags_of_gt`:
  every edge of a star of rotation number `m > k` in a star decomposition of `P_n^k` is a diagonal.
- `CyclicPolygon.IsUniformLength.isKStarDecomp_of_noCrossing`:
  every `(k + 1)`-crossing-free maximal star decomposition of `P_n^k` is a `k`-star decomposition.
- `CyclicPolygon.IsUniformLength.noCrossing_of_isMaximalDiagFlip`:
  maximal diagonal flips on `P_n^k` preserve the absence of `(k + 1)`-crossings.
- `CyclicPolygon.IsUniformLength.not_hasKCrossing_of_isMaximalStarDecomp`:
  no maximal star decomposition of `P_n^k` contains a `(k + 1)`-crossing.
- `CyclicPolygon.prop_k_triangulation`:
  every maximal star decomposition of `P_n^k` is a `k`-star decomposition.
- `CyclicPolygon.exists_kStarDecomp_regUniformPoly`,
  `CyclicPolygon.exists_twoStarDecomp_regOctagon`:
  non-vacuity witnesses for `prop_k_triangulation` on `regUniformPoly n k` and on the regular
  octagon (`n = 8, k = 2`).

## Proof status

All theorems in this file are completely proved using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_14585

namespace CyclicPolygon

section NoLargeStar

private lemma IsKStar.isUniformLength {S : CyclicPolygon} {m : ℕ} (hS : S.IsKStar m) :
    S.IsUniformLength m :=
  isUniformLength_iff.mpr ⟨(isKStar_iff.mp hS).1, (isKStar_iff.mp hS).2.2⟩

private lemma vertices_subset_of_mem_starDecompStars {P : CyclicPolygon}
    {D : Finset (Sym2 Circle)} (hD : P.IsStarDecomp D) {S : CyclicPolygon}
    (hS : S ∈ P.starDecompStars D) : S.vertices ⊆ P.vertices := by
  intro v hv
  have he : (v, S.next v) ∈ P.allEdges D := by
    rw [← hD.biUnion_edges, mem_familyEdges_iff]
    exact ⟨S, hS, S.next_edge_mem hv⟩
  exact (mem_vertices_of_mem_allEdges hD.1 he).1

private lemma edgeLength_le_of_subset {V₁ V₂ : Finset Circle} (hsub : V₁ ⊆ V₂) (a b : Circle) :
    edgeLength V₁ a b ≤ edgeLength V₂ a b := by
  rw [edgeLength_eq_openArc_add_one, edgeLength_eq_openArc_add_one]
  refine Nat.add_le_add_right (Finset.card_le_card fun x hx ↦ ?_) 1
  rw [mem_openArc_iff] at hx ⊢
  exact ⟨hsub hx.1, hx.2⟩

/-- Every `m`-star contains an `m`-crossing composed of `m` edges avoiding any given edge `e₀`. -/
theorem IsKStar.exists_crossing_excluding_edge {S : CyclicPolygon} {m : ℕ} (hS : S.IsKStar m)
    (e₀ : Circle × Circle) (he₀ : e₀ ∈ S.edges) :
    ∃ C : Finset (Sym2 Circle), IsKCrossing m C ∧
      ∀ d ∈ C, ∃ a b : Circle, d = s(a, b) ∧ (a, b) ∈ S.edges ∧ (a, b) ≠ e₀ := by
  classical
  have hm : 1 ≤ m := (isKStar_iff.mp hS).1
  have hcard : S.vertices.card = 2 * m + 1 := (isKStar_iff.mp hS).2.1
  have hU : S.IsUniformLength m := hS.isUniformLength
  have he₀1 : e₀.1 ∈ S.vertices := (S.edges_subset _ he₀).1
  set c := cyclicEnum S.vertices e₀.1
  have hc0 : c ⟨0, by omega⟩ = e₀.1 := cyclicEnum_zero he₀1 (hpos := by omega)
  let idx₁ : Fin m → Fin S.vertices.card := fun j ↦ ⟨j.val + 1, by omega⟩
  let idx₂ : Fin m → Fin S.vertices.card := fun j ↦ ⟨j.val + 1 + m, by omega⟩
  let g : Fin m → Sym2 Circle := fun j ↦ s(c (idx₁ j), c (idx₂ j))
  have hcross : ∀ {i j : Fin m}, i < j → ChordsCross (g i) (g j) := by
    intro i j hij
    have hsm := cyclicEnum_strictMono_angleDiff S.vertices e₀.1
    have h1 : Circle.angleDiff e₀.1 (c (idx₁ i)) < Circle.angleDiff e₀.1 (c (idx₁ j)) :=
      hsm (Fin.mk_lt_mk.mpr (by omega))
    have h2 : Circle.angleDiff e₀.1 (c (idx₁ j)) < Circle.angleDiff e₀.1 (c (idx₂ i)) :=
      hsm (Fin.mk_lt_mk.mpr (by omega))
    have h3 : Circle.angleDiff e₀.1 (c (idx₂ i)) < Circle.angleDiff e₀.1 (c (idx₂ j)) :=
      hsm (Fin.mk_lt_mk.mpr (by omega))
    exact chordsCross_mk_iff.mpr (Circle.separates_of_angleDiff_lt h1 h2 h3)
  have hpair_cross : ∀ {i j : Fin m}, i ≠ j → ChordsCross (g i) (g j) := fun hij ↦ by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hcross h
    · exact (hcross h).symm
  have hinj : Function.Injective g := fun i j heq ↦ by
    by_contra hne; exact (hpair_cross hne).ne heq
  refine ⟨Finset.univ.image g, isKCrossing_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · intro d₁ hd₁ d₂ hd₂ hne
    rcases Finset.mem_image.mp hd₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hd₂ with ⟨j, _, rfl⟩
    exact hpair_cross fun hij ↦ hne (congrArg g hij)
  · intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩
    refine ⟨c (idx₁ j), c (idx₂ j), rfl, ?_, ?_⟩
    · have hnext : S.next (c (idx₁ j)) = c (idx₂ j) := by
        rw [hU.next_cyclicEnum e₀.1 (idx₁ j)]
        congr 1; apply Fin.ext
        change (j.val + 1 + m) % S.vertices.card = j.val + 1 + m
        exact Nat.mod_eq_of_lt (by omega)
      exact hnext ▸ S.next_edge_mem (cyclicEnum_mem S.vertices e₀.1 (idx₁ j))
    · intro heq
      have h1 : c (idx₁ j) = c ⟨0, by omega⟩ := (congrArg Prod.fst heq).trans hc0.symm
      have h2 := congrArg Fin.val (cyclicEnum_injective S.vertices e₀.1 h1)
      dsimp [idx₁] at h2; omega

/-- If a star `S` in a star decomposition `D` of `P_n^k` is an `m`-star with `m > k`, then every
edge of `S` is a diagonal in `D`. -/
lemma IsUniformLength.star_edges_in_diags_of_gt {P : CyclicPolygon} {k : ℕ}
    (hP : P.IsUniformLength k) {D : Finset (Sym2 Circle)} (hD : P.IsStarDecomp D)
    {S : CyclicPolygon} (hS : S ∈ P.starDecompStars D) {m : ℕ} (hSm : S.IsKStar m)
    (hm : k < m) {a b : Circle} (hab : (a, b) ∈ S.edges) : s(a, b) ∈ D := by
  have hall : (a, b) ∈ P.allEdges D := by
    rw [← hD.biUnion_edges, mem_familyEdges_iff]; exact ⟨S, hS, hab⟩
  rcases mem_allEdges_iff.mp hall with hPe | hDd
  · exfalso
    have h1 : edgeLength S.vertices a b = m := (isKStar_iff.mp hSm).2.2 (a, b) hab
    have h2 : edgeLength P.vertices a b = k := (isUniformLength_iff.mp hP).2 (a, b) hPe
    have hle := edgeLength_le_of_subset (vertices_subset_of_mem_starDecompStars hD hS) a b
    omega
  · exact (mem_directedDiags_of_subset hD.1).mp hDd

/-- Every `(k + 1)`-crossing-free maximal star decomposition of `P_n^k` is a `k`-star
decomposition. -/
theorem IsUniformLength.isKStarDecomp_of_noCrossing {P : CyclicPolygon} {k : ℕ}
    (hP : P.IsUniformLength k) {D : Finset (Sym2 Circle)} (hD : P.IsMaximalStarDecomp D)
    (hnc : ¬ HasKCrossing D (k + 1)) : P.IsKStarDecomp k D := by
  refine isKStarDecomp_iff.mpr ⟨hD.1, ?_⟩
  have hle : ∀ S ∈ P.starDecompStars D, S.rotationNumber ≤ k := by
    intro S hS
    by_contra hgt; push Not at hgt
    obtain ⟨m, hSm⟩ := hD.1.star_of_mem hS
    have hm_gt : k < m := hSm.rotationNumber_eq ▸ hgt
    obtain ⟨v, hv⟩ := S.nonempty
    obtain ⟨C, hCm, hCsub⟩ := hSm.exists_crossing_excluding_edge (v, S.next v) (S.next_edge_mem hv)
    have hCD : C ⊆ D := fun d hd ↦ by
      obtain ⟨a, b, rfl, hab, _⟩ := hCsub d hd
      exact hP.star_edges_in_diags_of_gt hD.1 hS hSm hm_gt hab
    exact hnc ((hasKCrossing_iff.mpr ⟨C, hCD, hCm⟩).of_le hm_gt)
  have hsum : ∑ S ∈ P.starDecompStars D, S.rotationNumber =
      ∑ _S ∈ P.starDecompStars D, k := by
    rw [hP.sum_rotationNumber_maximal hD, Finset.sum_const, smul_eq_mul, mul_comm]
  have heq_all := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  intro S hS
  obtain ⟨m, hSm⟩ := hD.1.star_of_mem hS
  have hm_eq : m = k := hSm.rotationNumber_eq.symm.trans (heq_all S hS)
  exact hm_eq ▸ hSm

end NoLargeStar

section DiagonalFlipNoCrossing

private lemma angleDiff_inj (v₀ : Circle) : Function.Injective (Circle.angleDiff v₀) :=
  fun _ _ h ↦ by by_contra hne; exact Circle.angleDiff_ne_of_ne hne h

private lemma chordsCross_of_angleDiff_lt {v₁ v₂ x₁ x₂ y₁ y₂ : Circle}
    (hy12 : Circle.angleDiff v₁ y₁ < Circle.angleDiff v₁ y₂)
    (hy2 : Circle.angleDiff v₁ y₂ ≤ Circle.angleDiff v₁ v₂)
    (hx1 : Circle.angleDiff v₁ v₂ < Circle.angleDiff v₁ x₁)
    (hx12 : Circle.angleDiff v₁ x₁ < Circle.angleDiff v₁ x₂) :
    ChordsCross s(x₁, y₁) s(x₂, y₂) := by
  have hsep : Circle.Separates y₁ x₁ y₂ x₂ :=
    Circle.separates_of_angleDiff_lt hy12 (hy2.trans_lt hx1) hx12
  exact chordsCross_mk_iff.mpr
    ((Circle.separates_swap_left y₁ x₁ x₂ y₂).mpr
      ((Circle.separates_swap_right y₁ x₁ y₂ x₂).mpr hsep))

private lemma hasKCrossing_of_strictMono {k : ℕ} {D : Finset (Sym2 Circle)} {v₁ v₂ : Circle}
    (X Y : Fin (k + 1) → Circle)
    (hX : StrictMono (fun r ↦ Circle.angleDiff v₁ (X r)))
    (hY : StrictMono (fun r ↦ Circle.angleDiff v₁ (Y r)))
    (hY_le : ∀ r, Circle.angleDiff v₁ (Y r) ≤ Circle.angleDiff v₁ v₂)
    (hX_gt : ∀ r, Circle.angleDiff v₁ v₂ < Circle.angleDiff v₁ (X r))
    (hmem : ∀ r, s(X r, Y r) ∈ D) :
    HasKCrossing D (k + 1) := by
  classical
  let g : Fin (k + 1) → Sym2 Circle := fun r ↦ s(X r, Y r)
  have hpair : ∀ {r₁ r₂ : Fin (k + 1)}, r₁ ≠ r₂ → ChordsCross (g r₁) (g r₂) := by
    intro r₁ r₂ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact chordsCross_of_angleDiff_lt (hY h) (hY_le r₂) (hX_gt r₁) (hX h)
    · exact (chordsCross_of_angleDiff_lt (hY h) (hY_le r₁) (hX_gt r₂) (hX h)).symm
  have hinj : Function.Injective g := fun r₁ r₂ heq ↦ by
    by_contra hne; exact (hpair hne).ne heq
  refine hasKCrossing_iff.mpr ⟨Finset.univ.image g, ?_, isKCrossing_iff.mpr ⟨?_, ?_⟩⟩
  · intro d hd; rcases Finset.mem_image.mp hd with ⟨r, _, rfl⟩; exact hmem r
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · intro d₁ hd₁ d₂ hd₂ hne
    rcases Finset.mem_image.mp hd₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hd₂ with ⟨r₂, _, rfl⟩
    exact hpair fun heq ↦ hne (congrArg g heq)

private lemma angleDiff_mem_openArc_rev_iff_gt {v₁ v₂ x : Circle} (hne : v₁ ≠ v₂) :
    Circle.IsStrictCyclicTriple v₂ x v₁ ↔ Circle.angleDiff v₁ v₂ < Circle.angleDiff v₁ x := by
  constructor
  · intro h
    exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp h.rotate.rotate).2
  · intro h
    have hv_pos : 0 < Circle.angleDiff v₁ v₂ :=
      lt_of_le_of_ne (Circle.angleDiff_nonneg v₁ v₂)
        (by rw [← Circle.angleDiff_self' v₁]; exact Circle.angleDiff_ne_of_ne hne)
    exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hv_pos, h⟩).rotate

private lemma crossing_endpoints_of_separates {P : CyclicPolygon} {v₁ v₂ : Circle}
    {d : Sym2 Circle} (hdP : ∀ x ∈ d, x ∈ P.vertices) (hcross : ChordsCross d s(v₁, v₂)) :
    ∃ a b : Circle, d = s(a, b) ∧ a ∈ openArc P.vertices v₂ v₁ ∧ b ∈ openArc P.vertices v₁ v₂ := by
  rw [chordsCross_def] at hcross
  rcases hcross with ⟨x, y, c₁, c₂, rfl, h2, hsep⟩
  have hsep' : Circle.Separates x y v₁ v₂ := by
    rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsep
    · exact (Circle.separates_swap_right x y v₁ v₂).mp hsep
  have hxP : x ∈ P.vertices := hdP x (Sym2.mem_mk_left _ _)
  have hyP : y ∈ P.vertices := hdP y (Sym2.mem_mk_right _ _)
  rcases Circle.separates_iff.mp ((Circle.separates_comm x y v₁ v₂).mp hsep') with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨y, x, Sym2.eq_swap, mem_openArc_iff.mpr ⟨hyP, h2⟩, mem_openArc_iff.mpr ⟨hxP, h1⟩⟩
  · exact ⟨x, y, rfl, mem_openArc_iff.mpr ⟨hxP, h2⟩, mem_openArc_iff.mpr ⟨hyP, h1⟩⟩

private lemma crossing_sequences {P : CyclicPolygon} {k : ℕ} {v₁ v₂ : Circle} (hv_ne : v₁ ≠ v₂)
    {C : Finset (Sym2 Circle)} (hCk : IsKCrossing k C)
    (hCP : ∀ d ∈ C, ∀ x ∈ d, x ∈ P.vertices)
    (hCf : ∀ d ∈ C, ChordsCross d s(v₁, v₂)) :
    ∃ a b : Fin k → Circle,
      (∀ i, a i ∈ openArc P.vertices v₂ v₁) ∧
      (∀ i, b i ∈ openArc P.vertices v₁ v₂) ∧
      (∀ i, s(a i, b i) ∈ C) ∧
      StrictMono (fun i ↦ Circle.angleDiff v₁ (a i)) ∧
      StrictMono (fun i ↦ Circle.angleDiff v₁ (b i)) := by
  classical
  have hpick : ∀ d ∈ C, ∃ p : Circle × Circle,
      d = s(p.1, p.2) ∧ p.1 ∈ openArc P.vertices v₂ v₁ ∧ p.2 ∈ openArc P.vertices v₁ v₂ := by
    intro d hd
    obtain ⟨a, b, rfl, ha, hb⟩ := crossing_endpoints_of_separates (hCP d hd) (hCf d hd)
    exact ⟨(a, b), rfl, ha, hb⟩
  choose f hf using hpick
  let Aset : Finset Circle := C.attach.image fun d ↦ (f d.1 d.2).1
  have hfinj : ∀ d₁ d₂ : {d // d ∈ C}, (f d₁.1 d₁.2).1 = (f d₂.1 d₂.2).1 → d₁ = d₂ := by
    intro d₁ d₂ heq
    by_contra hne
    have hcr : ChordsCross d₁.1 d₂.1 :=
      (isKCrossing_iff.mp hCk).2 d₁.2 d₂.2 (fun h ↦ hne (Subtype.ext h))
    set x := (f d₁.1 d₁.2).1; set y := (f d₂.1 d₂.2).1
    have h1 : x ∈ d₁.1 := by rw [(hf d₁.1 d₁.2).1]; exact Sym2.mem_mk_left _ _
    have h2 : y ∈ d₂.1 := by rw [(hf d₂.1 d₂.2).1]; exact Sym2.mem_mk_left _ _
    exact hcr.disjoint_endpoints h1 (heq.symm ▸ h2)
  have hAcard : Aset.card = k := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach, (isKCrossing_iff.mp hCk).1]
  let a : Fin k → Circle := fun i ↦ cyclicEnum Aset v₁ ⟨i.val, hAcard ▸ i.isLt⟩
  have ha_mem_A : ∀ i : Fin k, a i ∈ Aset := fun i ↦ cyclicEnum_mem Aset v₁ _
  have ha_ex : ∀ i : Fin k, ∃ d : {d // d ∈ C}, (f d.1 d.2).1 = a i := fun i ↦ by
    rcases Finset.mem_image.mp (ha_mem_A i) with ⟨d, _, hd⟩; exact ⟨d, hd⟩
  choose ch hch using ha_ex
  let b : Fin k → Circle := fun i ↦ (f (ch i).1 (ch i).2).2
  have ha_arc : ∀ i, a i ∈ openArc P.vertices v₂ v₁ := fun i ↦ by
    rw [← hch i]; exact (hf (ch i).1 (ch i).2).2.1
  have hb_arc : ∀ i, b i ∈ openArc P.vertices v₁ v₂ := fun i ↦ (hf (ch i).1 (ch i).2).2.2
  have hab_C : ∀ i, s(a i, b i) ∈ C := fun i ↦ by
    have h := (hf (ch i).1 (ch i).2).1
    rw [hch i] at h; rw [← h]; exact (ch i).2
  have ha_mono : StrictMono (fun i ↦ Circle.angleDiff v₁ (a i)) := fun i j hij ↦
    cyclicEnum_strictMono_angleDiff Aset v₁ (Fin.mk_lt_mk.mpr hij)
  have hb_mono : StrictMono (fun i ↦ Circle.angleDiff v₁ (b i)) := by
    intro i j hij
    have hne : s(a i, b i) ≠ s(a j, b j) := by
      intro heq
      have h1 : a i = a j ∨ a i = b j := by
        rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      rcases h1 with h | h
      · exact (ha_mono hij).ne (congrArg (Circle.angleDiff v₁) h)
      · exact Finset.disjoint_left.mp (openArc_disjoint_openArc P.vertices v₂ v₁)
          (ha_arc i) (h ▸ hb_arc j)
    have hcr : ChordsCross s(a i, b i) s(a j, b j) :=
      (isKCrossing_iff.mp hCk).2 (hab_C i) (hab_C j) hne
    have hsep : Circle.Separates (b i) (a i) (b j) (a j) :=
      (Circle.separates_swap_left (b i) (a i) (b j) (a j)).mp
        ((Circle.separates_swap_right (a i) (b i) (b j) (a j)).mp (chordsCross_mk_iff.mp hcr))
    have hbi_lt : Circle.angleDiff v₁ (b i) < Circle.angleDiff v₁ v₂ :=
      (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp (mem_openArc_iff.mp (hb_arc i)).2).2
    have hai_gt : Circle.angleDiff v₁ v₂ < Circle.angleDiff v₁ (a i) :=
      (angleDiff_mem_openArc_rev_iff_gt hv_ne).mp (mem_openArc_iff.mp (ha_arc i)).2
    have hbia : Circle.angleDiff v₁ (b i) < Circle.angleDiff v₁ (a i) := hbi_lt.trans hai_gt
    by_contra hle; push Not at hle
    have hlt : Circle.angleDiff v₁ (b j) < Circle.angleDiff v₁ (b i) := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hbij : b j = b i := angleDiff_inj v₁ heq
      exact hcr.disjoint_endpoints (Sym2.mem_mk_right _ _) (hbij ▸ Sym2.mem_mk_right _ _)
    have h1 : ¬ Circle.IsStrictCyclicTriple (b i) (b j) (a i) := by
      rw [Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hbia]
      rintro ⟨h1, _⟩; linarith
    have h2 : ¬ Circle.IsStrictCyclicTriple (b i) (a j) (a i) := by
      rw [Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hbia]
      rintro ⟨_, h2⟩; linarith [ha_mono hij]
    rcases Circle.separates_iff.mp hsep with ⟨h, _⟩ | ⟨h, _⟩
    · exact h1 h
    · exact h2 h
  exact ⟨a, b, ha_arc, hb_arc, hab_C, ha_mono, hb_mono⟩

private lemma openArc_card_ge_of_union3 {V : Finset Circle} {x y : Circle}
    (s₁ s₂ s₃ : Finset Circle)
    (h1 : s₁ ⊆ openArc V x y) (h2 : s₂ ⊆ openArc V x y) (h3 : s₃ ⊆ openArc V x y)
    (hd12 : Disjoint s₁ s₂) (hd13 : Disjoint s₁ s₃) (hd23 : Disjoint s₂ s₃) :
    s₁.card + s₂.card + s₃.card ≤ (openArc V x y).card := by
  classical
  have hsub : s₁ ∪ s₂ ∪ s₃ ⊆ openArc V x y :=
    Finset.union_subset (Finset.union_subset h1 h2) h3
  have hd : Disjoint (s₁ ∪ s₂) s₃ := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hd12] at hc

private lemma flip_doubleStar_structure {P : CyclicPolygon} {D D' : Finset (Sym2 Circle)}
    (hflip : P.IsMaximalDiagFlip D D') :
    ∃ u₁ u₂ v₁ v₂ : Circle, ∃ S₁ S₂ S₁' S₂' : CyclicPolygon,
      s(u₁, u₂) ∈ D ∧ s(v₁, v₂) ∉ D ∧ D' = flipDiags D s(u₁, u₂) s(v₁, v₂) ∧
      S₁ ∈ P.starDecompStars D ∧ S₂ ∈ P.starDecompStars D ∧ S₁ ≠ S₂ ∧
      S₁' ∈ P.starDecompStars D' ∧ S₂' ∈ P.starDecompStars D' ∧ S₁' ≠ S₂' ∧
      (v₁, v₂) ∈ S₁'.edges ∧ (v₂, v₁) ∈ S₂'.edges ∧
      S₁'.rotationNumber + S₂'.rotationNumber = S₁.rotationNumber + S₂.rotationNumber ∧
      (∀ e ∈ S₁'.edges, e ≠ (v₁, v₂) → e ∈ P.edges ∨ s(e.1, e.2) ∈ D) ∧
      (∀ e ∈ S₂'.edges, e ≠ (v₂, v₁) → e ∈ P.edges ∨ s(e.1, e.2) ∈ D) := by
  classical
  obtain ⟨hD, hD', e, heD, f, hfD, hD'_eq⟩ := hflip
  set u₁ := e.out.1; set u₂ := e.out.2
  have he_eq : s(u₁, u₂) = e := Quot.out_eq e
  rw [← he_eq] at heD hD'_eq
  obtain ⟨⟨S₁, S₂⟩, ⟨hS₁, hS₂, hSne, hDS⟩, _⟩ := hD.1.exists_unique_doubleStar_of_mem heD
  obtain ⟨_, _, _, h12, h21⟩ := isDoubleStar_iff.mp hDS
  obtain ⟨v₁, v₂, rfl, hv⟩ :=
    hD.eq_of_isStarDecomp_flipDiags heD hS₁ hS₂ h12 h21 hfD (hD'_eq ▸ hD'.1)
  obtain ⟨_, hv_link, hv_notD, _, S₁', S₂', hE₁', hE₂', hstars'⟩ :=
    hD.1.diagonalFlip hS₁ hS₂ h12 h21 heD hv
  obtain ⟨T₁', T₂', _, hTE₁', hTE₂', _, hTunion⟩ := la_diagonal_flip_explicit hDS hv
  have hunion : S₁'.edges ∪ S₂'.edges =
      ((S₁.edges ∪ S₂.edges) \ {(u₁, u₂), (u₂, u₁)}) ∪ {(v₁, v₂), (v₂, v₁)} := by
    rw [hE₁', hE₂', ← hTE₁', ← hTE₂']; exact hTunion
  have hv12 : (v₁, v₂) ∈ S₁'.edges := by
    rw [hE₁']; exact (mem_flipEdges_iff (u₁ := u₁)).mpr (Or.inl rfl)
  have hv21 : (v₂, v₁) ∈ S₂'.edges := by
    rw [hE₂']; exact (mem_flipEdges_iff (u₁ := u₂)).mpr (Or.inl rfl)
  have hS'ne : S₁' ≠ S₂' := fun h ↦ S₁'.rev_not_edge_mem hv12 (h ▸ hv21)
  have hS₁'_mem : S₁' ∈ P.starDecompStars D' := by
    rw [hD'_eq, hstars']; exact Finset.mem_insert_self _ _
  have hS₂'_mem : S₂' ∈ P.starDecompStars D' := by
    rw [hD'_eq, hstars']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hv_link' : P.IsLinkable v₁ v₂ := by
    rcases mem_linkablePairs_iff.mp hv_link with ⟨a, b, hab, hlink⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hlink
    · exact hlink.symm
  have hnot_R : ∀ T, (v₁, v₂) ∈ T.edges ∨ (v₂, v₁) ∈ T.edges →
      T ∉ ((P.starDecompStars D).erase S₁).erase S₂ := by
    intro T hTe hTR
    have hTD : T ∈ P.starDecompStars D :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hTR).2).2
    rcases hTe with h | h
    · have hall : (v₁, v₂) ∈ P.allEdges D := by
        rw [← hD.1.biUnion_edges, mem_familyEdges_iff]; exact ⟨T, hTD, h⟩
      rcases mem_allEdges_iff.mp hall with hPe | hDd
      · exact hv_link'.not_edge_mem hPe
      · exact hv_notD ((mem_directedDiags_of_subset hD.1.1).mp hDd)
    · have hall : (v₂, v₁) ∈ P.allEdges D := by
        rw [← hD.1.biUnion_edges, mem_familyEdges_iff]; exact ⟨T, hTD, h⟩
      rcases mem_allEdges_iff.mp hall with hPe | hDd
      · exact hv_link'.not_rev_edge_mem hPe
      · exact hv_notD (by rw [Sym2.eq_swap]; exact (mem_directedDiags_of_subset hD.1.1).mp hDd)
  have hS₁'_notR := hnot_R S₁' (Or.inl hv12)
  have hS₂'_notR := hnot_R S₂' (Or.inr hv21)
  have hsum_rot : S₁'.rotationNumber + S₂'.rotationNumber =
      S₁.rotationNumber + S₂.rotationNumber := by
    set R := ((P.starDecompStars D).erase S₁).erase S₂
    have hsumD : ∑ T ∈ P.starDecompStars D, T.rotationNumber =
        S₁.rotationNumber + S₂.rotationNumber + ∑ T ∈ R, T.rotationNumber := by
      have hS₂_er : S₂ ∈ (P.starDecompStars D).erase S₁ := Finset.mem_erase.mpr ⟨hSne.symm, hS₂⟩
      rw [← Finset.add_sum_erase _ _ hS₁, ← Finset.add_sum_erase _ _ hS₂_er]; ring
    have hsumD' : ∑ T ∈ P.starDecompStars D', T.rotationNumber =
        S₁'.rotationNumber + S₂'.rotationNumber + ∑ T ∈ R, T.rotationNumber := by
      rw [hD'_eq, hstars', Finset.sum_insert (by simp [hS'ne, hS₁'_notR]),
        Finset.sum_insert hS₂'_notR]; ring
    have htot : ∑ T ∈ P.starDecompStars D', T.rotationNumber =
        ∑ T ∈ P.starDecompStars D, T.rotationNumber := by
      rw [sum_rotationNumber_starDecompStars hD'.1, sum_rotationNumber_starDecompStars hD.1,
        hD'_eq, card_flipDiags heD hfD]
    omega
  have hedges_aux : ∀ e ∈ S₁'.edges ∪ S₂'.edges, e ≠ (v₁, v₂) → e ≠ (v₂, v₁) →
      e ∈ P.edges ∨ s(e.1, e.2) ∈ D := by
    intro e he hne1 hne2
    rw [hunion, Finset.mem_union, Finset.mem_sdiff] at he
    have he12 : e ∈ S₁.edges ∪ S₂.edges := by
      rcases he with ⟨h, _⟩ | h
      · exact h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> [exact (hne1 rfl).elim; exact (hne2 rfl).elim]
    have hall : e ∈ P.allEdges D := by
      rw [← hD.1.biUnion_edges, mem_familyEdges_iff]
      rcases Finset.mem_union.mp he12 with h | h
      · exact ⟨S₁, hS₁, h⟩
      · exact ⟨S₂, hS₂, h⟩
    rcases mem_allEdges_iff.mp hall with hPe | hDd
    · exact Or.inl hPe
    · exact Or.inr ((mem_directedDiags_of_subset hD.1.1).mp hDd)
  refine ⟨u₁, u₂, v₁, v₂, S₁, S₂, S₁', S₂', heD, hfD, hD'_eq, hS₁, hS₂, hSne,
    hS₁'_mem, hS₂'_mem, hS'ne, hv12, hv21, hsum_rot, ?_, ?_⟩
  · intro e he hne
    exact hedges_aux e (Finset.mem_union_left _ he) hne
      (fun h ↦ S₁'.rev_not_edge_mem hv12 (h ▸ he))
  · intro e he hne
    exact hedges_aux e (Finset.mem_union_right _ he)
      (fun h ↦ S₂'.rev_not_edge_mem hv21 (h ▸ he)) hne

private lemma flip_stars_isKStar {P : CyclicPolygon} {k : ℕ} (hP : P.IsUniformLength k)
    {D D' : Finset (Sym2 Circle)} (hD' : P.IsStarDecomp D') (hnc : ¬ HasKCrossing D (k + 1))
    {v₁ v₂ : Circle} {S₁' S₂' : CyclicPolygon}
    (hS₁' : S₁' ∈ P.starDecompStars D') (hS₂' : S₂' ∈ P.starDecompStars D')
    (hv12 : (v₁, v₂) ∈ S₁'.edges) (hv21 : (v₂, v₁) ∈ S₂'.edges)
    (hsum : S₁'.rotationNumber + S₂'.rotationNumber = k + k)
    (hedges₁ : ∀ e ∈ S₁'.edges, e ≠ (v₁, v₂) → e ∈ P.edges ∨ s(e.1, e.2) ∈ D)
    (hedges₂ : ∀ e ∈ S₂'.edges, e ≠ (v₂, v₁) → e ∈ P.edges ∨ s(e.1, e.2) ∈ D) :
    S₁'.IsKStar k ∧ S₂'.IsKStar k := by
  have hbound : ∀ (T : CyclicPolygon) (e₀ : Circle × Circle),
      T ∈ P.starDecompStars D' → e₀ ∈ T.edges →
      (∀ e ∈ T.edges, e ≠ e₀ → e ∈ P.edges ∨ s(e.1, e.2) ∈ D) →
      T.rotationNumber ≤ k := by
    intro T e₀ hT he₀ hed
    by_contra hgt; push Not at hgt
    obtain ⟨m, hTm⟩ := hD'.star_of_mem hT
    have hm_gt : k < m := hTm.rotationNumber_eq ▸ hgt
    obtain ⟨C, hCm, hCsub⟩ := hTm.exists_crossing_excluding_edge e₀ he₀
    have hCD : C ⊆ D := fun d hd ↦ by
      obtain ⟨a, b, rfl, hab, hne⟩ := hCsub d hd
      rcases hed (a, b) hab hne with hPe | hDe
      · exfalso
        have h1 : edgeLength T.vertices a b = m := (isKStar_iff.mp hTm).2.2 (a, b) hab
        have h2 : edgeLength P.vertices a b = k := (isUniformLength_iff.mp hP).2 (a, b) hPe
        have hle := edgeLength_le_of_subset (vertices_subset_of_mem_starDecompStars hD' hT) a b
        omega
      · exact hDe
    exact hnc ((hasKCrossing_iff.mpr ⟨C, hCD, hCm⟩).of_le hm_gt)
  have h1 := hbound S₁' (v₁, v₂) hS₁' hv12 hedges₁
  have h2 := hbound S₂' (v₂, v₁) hS₂' hv21 hedges₂
  obtain ⟨m₁, hSm₁⟩ := hD'.star_of_mem hS₁'
  obtain ⟨m₂, hSm₂⟩ := hD'.star_of_mem hS₂'
  have hr1 := hSm₁.rotationNumber_eq; have hr2 := hSm₂.rotationNumber_eq
  have hm1 : m₁ = k := by omega
  have hm2 : m₂ = k := by omega
  exact ⟨hm1 ▸ hSm₁, hm2 ▸ hSm₂⟩

private lemma staircase_contradiction {P : CyclicPolygon} {k : ℕ} (hP : P.IsUniformLength k)
    {D D' : Finset (Sym2 Circle)} (hD' : P.IsStarDecomp D') (hnc : ¬ HasKCrossing D (k + 1))
    {v₁ v₂ : Circle} {S' : CyclicPolygon} (hS'_mem : S' ∈ P.starDecompStars D')
    (hS'k : S'.IsKStar k) (hv12 : (v₁, v₂) ∈ S'.edges)
    (hedges : ∀ e ∈ S'.edges, e ≠ (v₁, v₂) → e ∈ P.edges ∨ s(e.1, e.2) ∈ D)
    {C : Finset (Sym2 Circle)} (hCD : C ⊆ D) (hCD' : C ⊆ D') (hCk : IsKCrossing k C)
    (hCf : ∀ d ∈ C, ChordsCross d s(v₁, v₂)) : False := by
  classical
  have hk : 1 ≤ k := (isUniformLength_iff.mp hP).1
  have hS'card : S'.vertices.card = 2 * k + 1 := (isKStar_iff.mp hS'k).2.1
  have hS'U : S'.IsUniformLength k := hS'k.isUniformLength
  have hS'sub : S'.vertices ⊆ P.vertices := vertices_subset_of_mem_starDecompStars hD' hS'_mem
  have hv₁_S' : v₁ ∈ S'.vertices := (S'.edges_subset _ hv12).1
  have hv_ne : v₁ ≠ v₂ := S'.ne_of_edge_mem hv12
  have hCP : ∀ d ∈ C, ∀ x ∈ d, x ∈ P.vertices := fun d hd x hx ↦ by
    rcases mem_linkablePairs_iff.mp (hD'.1 (hCD' hd)) with ⟨x₁, x₂, rfl, hlink⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [exact hlink.1; exact hlink.2.1]
  obtain ⟨a, b, ha_arc, hb_arc, hab_C, ha_mono, hb_mono⟩ :=
    crossing_sequences hv_ne hCk hCP hCf
  set c := cyclicEnum S'.vertices v₁
  have hc0 : c ⟨0, by omega⟩ = v₁ := cyclicEnum_zero hv₁_S' (hpos := by omega)
  have hck : c ⟨k, by omega⟩ = v₂ := by
    have hnext : S'.next (c ⟨0, by omega⟩) =
        c ⟨(0 + k) % S'.vertices.card, Nat.mod_lt _ (by omega)⟩ :=
      hS'U.next_cyclicEnum v₁ ⟨0, by omega⟩
    rw [hc0, ← eq_next_of_edge_mem hv12] at hnext
    rw [hnext]; congr 1; apply Fin.ext
    change k = (0 + k) % S'.vertices.card; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  let p : Fin (k + 1) → Circle := fun j ↦ c ⟨j.val, by omega⟩
  let q : Fin k → Circle := fun m ↦ c ⟨k + 1 + m.val, by omega⟩
  have hp0 : p ⟨0, by omega⟩ = v₁ := hc0
  have hpk : p ⟨k, by omega⟩ = v₂ := hck
  have hp_mono : StrictMono (fun j ↦ Circle.angleDiff v₁ (p j)) := fun i j hij ↦
    cyclicEnum_strictMono_angleDiff S'.vertices v₁ (Fin.mk_lt_mk.mpr hij)
  have hq_mono : StrictMono (fun m ↦ Circle.angleDiff v₁ (q m)) := fun i j hij ↦
    cyclicEnum_strictMono_angleDiff S'.vertices v₁ (Fin.mk_lt_mk.mpr (by omega))
  have hp_le : ∀ j : Fin (k + 1), Circle.angleDiff v₁ (p j) ≤ Circle.angleDiff v₁ v₂ := fun j ↦ by
    rw [← hpk]; exact hp_mono.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ j.isLt))
  have hq_gt : ∀ m : Fin k, Circle.angleDiff v₁ v₂ < Circle.angleDiff v₁ (q m) := fun m ↦ by
    rw [← hck]; exact cyclicEnum_strictMono_angleDiff S'.vertices v₁ (Fin.mk_lt_mk.mpr (by omega))
  have ha_gt : ∀ i : Fin k, Circle.angleDiff v₁ v₂ < Circle.angleDiff v₁ (a i) := fun i ↦
    (angleDiff_mem_openArc_rev_iff_gt hv_ne).mp (mem_openArc_iff.mp (ha_arc i)).2
  have hb_pos : ∀ i : Fin k, 0 < Circle.angleDiff v₁ (b i) := fun i ↦
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp (mem_openArc_iff.mp (hb_arc i)).2).1
  have hb_lt : ∀ i : Fin k, Circle.angleDiff v₁ (b i) < Circle.angleDiff v₁ v₂ := fun i ↦
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp (mem_openArc_iff.mp (hb_arc i)).2).2
  have hq_next : ∀ m : Fin k, S'.next (q m) = p m.castSucc := fun m ↦ by
    dsimp [q, p]; rw [hS'U.next_cyclicEnum v₁]; congr 1; apply Fin.ext
    change (k + 1 + m.val + k) % S'.vertices.card = m.val
    rw [show k + 1 + m.val + k = S'.vertices.card + m.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have hq_prev : ∀ m : Fin k, S'.prev (q m) = p m.succ := fun m ↦ by
    dsimp [q, p]; rw [hS'U.prev_cyclicEnum v₁]; congr 1; apply Fin.ext
    change (k + 1 + m.val + S'.vertices.card - k) % S'.vertices.card = m.val + 1
    rw [show k + 1 + m.val + S'.vertices.card - k = S'.vertices.card + (m.val + 1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hq_ne_v1 : ∀ m : Fin k, q m ≠ v₁ := fun m heq ↦ by
    have h := hq_gt m; rw [heq, Circle.angleDiff_self'] at h
    linarith [Circle.angleDiff_nonneg v₁ v₂]
  have hq_ne_v2 : ∀ m : Fin k, q m ≠ v₂ := fun m heq ↦ (hq_gt m).ne' (congrArg _ heq)
  have hS'_edge_in_D : ∀ a₁ a₂ : Circle, (a₁, a₂) ∈ S'.edges → (a₁, a₂) ≠ (v₁, v₂) →
      k ≤ (openArc P.vertices a₁ a₂).card → s(a₁, a₂) ∈ D := fun a₁ a₂ he hne hcard ↦ by
    rcases hedges (a₁, a₂) he hne with hPe | hDe
    · exfalso
      have hlen := (isUniformLength_iff.mp hP).2 (a₁, a₂) hPe
      rw [edgeLength_eq_openArc_add_one] at hlen; dsimp only at hlen; omega
    · exact hDe
  have hind : ∀ i : ℕ, (hi : i < k) →
      Circle.angleDiff v₁ (p ⟨i + 1, by omega⟩) ≤ Circle.angleDiff v₁ (b ⟨i, hi⟩) := by
    intro i; induction i using Nat.strong_induction_on with | ind i ih =>
    intro hi
    have hpi_lt : Circle.angleDiff v₁ (p ⟨i, by omega⟩) < Circle.angleDiff v₁ (b ⟨i, hi⟩) := by
      rcases i with _ | j
      · rw [hp0, Circle.angleDiff_self']; exact hb_pos ⟨0, hi⟩
      · exact (ih j (Nat.lt_succ_self j) (by omega)).trans_lt
          (hb_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)))
    rcases lt_trichotomy (Circle.angleDiff v₁ (q ⟨i, hi⟩))
        (Circle.angleDiff v₁ (a ⟨i, hi⟩)) with hqa | hqa | haq
    · exfalso
      have hAm_D : ∀ m : Fin k, m.val ≤ i → s(q m, p m.castSucc) ∈ D := fun m hm ↦ by
        have he : (q m, p m.castSucc) ∈ S'.edges :=
          hq_next m ▸ S'.next_edge_mem (cyclicEnum_mem S'.vertices v₁ _)
        refine hS'_edge_in_D _ _ he (fun h ↦ hq_ne_v1 m (congrArg Prod.fst h)) ?_
        set s₁ : Finset Circle := (Finset.Ioc m ⟨i, hi⟩).image q
        set s₂ : Finset Circle := (Finset.Ici (⟨i, hi⟩ : Fin k)).image a
        set s₃ : Finset Circle := (Finset.Iio m.castSucc).image p
        have hmem_arc : ∀ x ∈ P.vertices,
            Circle.angleDiff v₁ (q m) < Circle.angleDiff v₁ x ∨
              Circle.angleDiff v₁ x < Circle.angleDiff v₁ (p m.castSucc) →
            x ∈ openArc P.vertices (q m) (p m.castSucc) := fun x hx hor ↦ by
          refine mem_openArc_iff.mpr ⟨hx, ?_⟩
          have hpm_lt_qm : Circle.angleDiff v₁ (p m.castSucc) < Circle.angleDiff v₁ (q m) :=
            (hp_le m.castSucc).trans_lt (hq_gt m)
          rcases hor with hgt | hlt
          · exact ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
              (hpm_lt_qm.trans hgt)).mpr ⟨hpm_lt_qm, hgt⟩).rotate
          · exact ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
              (hlt.trans hpm_lt_qm)).mpr ⟨hlt, hpm_lt_qm⟩).rotate.rotate
        have hs1 : s₁ ⊆ openArc P.vertices (q m) (p m.castSucc) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          exact hmem_arc _ (hS'sub (cyclicEnum_mem S'.vertices v₁ _))
            (Or.inl (hq_mono (Finset.mem_Ioc.mp hr).1))
        have hs2 : s₂ ⊆ openArc P.vertices (q m) (p m.castSucc) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          refine hmem_arc _ (mem_openArc_iff.mp (ha_arc j)).1 (Or.inl ?_)
          exact (hq_mono.monotone (Fin.le_def.mpr hm)).trans_lt
            (hqa.trans_le (ha_mono.monotone (Finset.mem_Ici.mp hj)))
        have hs3 : s₃ ⊆ openArc P.vertices (q m) (p m.castSucc) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          exact hmem_arc _ (hS'sub (cyclicEnum_mem S'.vertices v₁ _))
            (Or.inr (hp_mono (Finset.mem_Iio.mp ht)))
        have hd12 : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          rcases Finset.mem_image.mp h1 with ⟨r, hr, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j, hj, hrj⟩
          have h1' := hq_mono.monotone (Finset.mem_Ioc.mp hr).2
          have h2' := ha_mono.monotone (Finset.mem_Ici.mp hj)
          linarith [hqa, congrArg (Circle.angleDiff v₁) hrj]
        have hd13 : Disjoint s₁ s₃ := Finset.disjoint_left.mpr fun x h1 h3 ↦ by
          rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
          rcases Finset.mem_image.mp h3 with ⟨t, _, hrt⟩
          linarith [hq_gt r, hp_le t, congrArg (Circle.angleDiff v₁) hrt]
        have hd23 : Disjoint s₂ s₃ := Finset.disjoint_left.mpr fun x h2 h3 ↦ by
          rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp h3 with ⟨t, _, hjt⟩
          linarith [ha_gt j, hp_le t, congrArg (Circle.angleDiff v₁) hjt]
        have hge := openArc_card_ge_of_union3 s₁ s₂ s₃ hs1 hs2 hs3 hd12 hd13 hd23
        have hc1 : s₁.card = i - m.val := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hq_mono.injective (congrArg _ h)),
            Fin.card_Ioc]
        have hc2 : s₂.card = k - i := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ ha_mono.injective (congrArg _ h)),
            Fin.card_Ici]
        have hc3 : s₃.card = m.val := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hp_mono.injective (congrArg _ h)),
            Fin.card_Iio]; rfl
        omega
      let X : Fin (k + 1) → Circle := fun r ↦
        if hr : r.val ≤ i then q ⟨r.val, by omega⟩ else a ⟨r.val - 1, by omega⟩
      let Y : Fin (k + 1) → Circle := fun r ↦
        if hr : r.val ≤ i then p ⟨r.val, by omega⟩ else b ⟨r.val - 1, by omega⟩
      refine hnc (hasKCrossing_of_strictMono (v₁ := v₁) (v₂ := v₂) X Y ?_ ?_ ?_ ?_ ?_)
      · intro r₁ r₂ hr; dsimp [X]; split_ifs with h1 h2
        · exact hq_mono (Fin.mk_lt_mk.mpr hr)
        · exact (hq_mono.monotone (Fin.le_def.mpr h1)).trans_lt
            (hqa.trans_le (ha_mono.monotone (Fin.le_def.mpr (by dsimp only; omega))))
        · omega
        · exact ha_mono (Fin.mk_lt_mk.mpr (by omega))
      · intro r₁ r₂ hr; dsimp [Y]; split_ifs with h1 h2
        · exact hp_mono (Fin.mk_lt_mk.mpr hr)
        · exact (hp_mono.monotone (Fin.le_def.mpr h1)).trans_lt
            (hpi_lt.trans_le (hb_mono.monotone (Fin.le_def.mpr (by dsimp only; omega))))
        · omega
        · exact hb_mono (Fin.mk_lt_mk.mpr (by omega))
      · intro r; dsimp [Y]; split_ifs
        · exact hp_le _
        · exact (hb_lt _).le
      · intro r; dsimp [X]; split_ifs
        · exact hq_gt _
        · exact ha_gt _
      · intro r; dsimp [X, Y]; split_ifs with hr
        · exact hAm_D ⟨r.val, by omega⟩ hr
        · exact hCD (hab_C _)
    · have hqeq : q ⟨i, hi⟩ = a ⟨i, hi⟩ := angleDiff_inj v₁ hqa
      have hnot := hD'.not_isStrictCyclicTriple_of_mem hS'_mem
        (cyclicEnum_mem S'.vertices v₁ _) (hqeq ▸ hCD' (hab_C ⟨i, hi⟩))
      rw [hq_next ⟨i, hi⟩, hq_prev ⟨i, hi⟩] at hnot
      by_contra hlt; push Not at hlt
      exact hnot ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
        (hp_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))).mpr ⟨hpi_lt, hlt⟩)
    · by_contra hlt; push Not at hlt
      have hBm_D : ∀ m : Fin k, i ≤ m.val → s(q m, p m.succ) ∈ D := fun m hm ↦ by
        rw [Sym2.eq_swap]
        have he : (p m.succ, q m) ∈ S'.edges :=
          hq_prev m ▸ S'.prev_edge_mem (cyclicEnum_mem S'.vertices v₁ _)
        refine hS'_edge_in_D _ _ he (fun h ↦ hq_ne_v2 m (congrArg Prod.snd h)) ?_
        set s₁ : Finset Circle := (Finset.Ioi m.succ).image p
        set s₂ : Finset Circle := (Finset.Iic (⟨i, hi⟩ : Fin k)).image a
        set s₃ : Finset Circle := (Finset.Ico (⟨i, hi⟩ : Fin k) m).image q
        have hs1 : s₁ ⊆ openArc P.vertices (p m.succ) (q m) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          refine mem_openArc_iff.mpr ⟨hS'sub (cyclicEnum_mem S'.vertices v₁ _), ?_⟩
          exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
            ((hp_le m.succ).trans_lt (hq_gt m))).mpr
            ⟨hp_mono (Finset.mem_Ioi.mp ht), (hp_le t).trans_lt (hq_gt m)⟩
        have hs2 : s₂ ⊆ openArc P.vertices (p m.succ) (q m) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          refine mem_openArc_iff.mpr ⟨(mem_openArc_iff.mp (ha_arc j)).1, ?_⟩
          exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
            ((hp_le m.succ).trans_lt (hq_gt m))).mpr
            ⟨(hp_le m.succ).trans_lt (ha_gt j),
              (ha_mono.monotone (Finset.mem_Iic.mp hj)).trans_lt
                (haq.trans_le (hq_mono.monotone (Fin.le_def.mpr hm)))⟩
        have hs3 : s₃ ⊆ openArc P.vertices (p m.succ) (q m) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          refine mem_openArc_iff.mpr ⟨hS'sub (cyclicEnum_mem S'.vertices v₁ _), ?_⟩
          exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
            ((hp_le m.succ).trans_lt (hq_gt m))).mpr
            ⟨(hp_le m.succ).trans_lt (hq_gt r), hq_mono (Finset.mem_Ico.mp hr).2⟩
        have hd12 : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j, _, htj⟩
          linarith [hp_le t, ha_gt j, congrArg (Circle.angleDiff v₁) htj]
        have hd13 : Disjoint s₁ s₃ := Finset.disjoint_left.mpr fun x h1 h3 ↦ by
          rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
          rcases Finset.mem_image.mp h3 with ⟨r, _, htr⟩
          linarith [hp_le t, hq_gt r, congrArg (Circle.angleDiff v₁) htr]
        have hd23 : Disjoint s₂ s₃ := Finset.disjoint_left.mpr fun x h2 h3 ↦ by
          rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
          rcases Finset.mem_image.mp h3 with ⟨r, hr, hjr⟩
          have h1' := ha_mono.monotone (Finset.mem_Iic.mp hj)
          have h2' := hq_mono.monotone (Finset.mem_Ico.mp hr).1
          linarith [haq, congrArg (Circle.angleDiff v₁) hjr]
        have hge := openArc_card_ge_of_union3 s₁ s₂ s₃ hs1 hs2 hs3 hd12 hd13 hd23
        have hc1 : s₁.card = k - m.val - 1 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hp_mono.injective (congrArg _ h)),
            Fin.card_Ioi]; dsimp [Fin.succ]; omega
        have hc2 : s₂.card = i + 1 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ ha_mono.injective (congrArg _ h)),
            Fin.card_Iic]
        have hc3 : s₃.card = m.val - i := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hq_mono.injective (congrArg _ h)),
            Fin.card_Ico]
        omega
      let X : Fin (k + 1) → Circle := fun r ↦
        if hr : r.val ≤ i then a ⟨r.val, by omega⟩ else q ⟨r.val - 1, by omega⟩
      let Y : Fin (k + 1) → Circle := fun r ↦
        if hr : r.val ≤ i then b ⟨r.val, by omega⟩ else p ⟨r.val, by omega⟩
      refine hnc (hasKCrossing_of_strictMono (v₁ := v₁) (v₂ := v₂) X Y ?_ ?_ ?_ ?_ ?_)
      · intro r₁ r₂ hr; dsimp [X]; split_ifs with h1 h2
        · exact ha_mono (Fin.mk_lt_mk.mpr hr)
        · exact (ha_mono.monotone (Fin.le_def.mpr h1)).trans_lt
            (haq.trans_le (hq_mono.monotone (Fin.le_def.mpr (by dsimp only; omega))))
        · omega
        · exact hq_mono (Fin.mk_lt_mk.mpr (by omega))
      · intro r₁ r₂ hr; dsimp [Y]; split_ifs with h1 h2
        · exact hb_mono (Fin.mk_lt_mk.mpr hr)
        · exact (hb_mono.monotone (Fin.le_def.mpr h1)).trans_lt
            (hlt.trans_le (hp_mono.monotone (Fin.le_def.mpr (by dsimp only; omega))))
        · omega
        · exact hp_mono (Fin.mk_lt_mk.mpr (by omega))
      · intro r; dsimp [Y]; split_ifs
        · exact (hb_lt _).le
        · exact hp_le _
      · intro r; dsimp [X]; split_ifs
        · exact ha_gt _
        · exact hq_gt _
      · intro r; dsimp [X, Y]; split_ifs with hr
        · exact hCD (hab_C ⟨r.val, by omega⟩)
        · have hpr : (⟨r.val - 1, by omega⟩ : Fin k).succ = r :=
            Fin.ext (by dsimp [Fin.succ]; omega)
          have h := hBm_D ⟨r.val - 1, by omega⟩ (by dsimp only; omega)
          rwa [hpr] at h
  have hfinal := hind (k - 1) (by omega)
  have hpk_eq : p ⟨k - 1 + 1, by omega⟩ = v₂ := by
    have : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [this, hpk]
  rw [hpk_eq] at hfinal
  exact absurd hfinal (not_le_of_gt (hb_lt ⟨k - 1, by omega⟩))

/-- A maximal diagonal flip on `P_n^k` preserves the absence of `(k + 1)`-crossings. -/
theorem IsUniformLength.noCrossing_of_isMaximalDiagFlip {P : CyclicPolygon} {k : ℕ}
    (hP : P.IsUniformLength k) {D D' : Finset (Sym2 Circle)}
    (hflip : P.IsMaximalDiagFlip D D') (hnc : ¬ HasKCrossing D (k + 1)) :
    ¬ HasKCrossing D' (k + 1) := by
  classical
  have hD := hflip.1; have hD' := hflip.2.1
  have hDk : P.IsKStarDecomp k D := hP.isKStarDecomp_of_noCrossing hD hnc
  obtain ⟨u₁, u₂, v₁, v₂, S₁, S₂, S₁', S₂', _, _, hD'_eq, hS₁, hS₂, _,
    hS₁', hS₂', _, hv12, hv21, hsum_rot, hedges₁, hedges₂⟩ := flip_doubleStar_structure hflip
  have hrot1 : S₁.rotationNumber = k := ((isKStarDecomp_iff.mp hDk).2 S₁ hS₁).rotationNumber_eq
  have hrot2 : S₂.rotationNumber = k := ((isKStarDecomp_iff.mp hDk).2 S₂ hS₂).rotationNumber_eq
  rw [hrot1, hrot2] at hsum_rot
  obtain ⟨hS₁'k, _⟩ :=
    flip_stars_isKStar hP hD'.1 hnc hS₁' hS₂' hv12 hv21 hsum_rot hedges₁ hedges₂
  intro hC'
  rcases hasKCrossing_iff.mp hC' with ⟨C', hC'D', hC'k⟩
  have hf_in : s(v₁, v₂) ∈ C' := by
    by_contra hf_not
    have hC'D : C' ⊆ D := fun d hd ↦ by
      have hmem := hD'_eq ▸ hC'D' hd
      rcases mem_flipDiags_iff.mp hmem with rfl | ⟨hdD, _⟩
      · exact (hf_not hd).elim
      · exact hdD
    exact hnc (hasKCrossing_iff.mpr ⟨C', hC'D, hC'k⟩)
  set C := C'.erase s(v₁, v₂)
  have hCD : C ⊆ D := fun d hd ↦ by
    have hmem := hD'_eq ▸ hC'D' (Finset.mem_of_mem_erase hd)
    rcases mem_flipDiags_iff.mp hmem with rfl | ⟨hdD, _⟩
    · exact ((Finset.ne_of_mem_erase hd) rfl).elim
    · exact hdD
  have hCD' : C ⊆ D' := (Finset.erase_subset _ _).trans hC'D'
  have hCk : IsKCrossing k C := isKCrossing_iff.mpr
    ⟨by rw [Finset.card_erase_of_mem hf_in, (isKCrossing_iff.mp hC'k).1]; omega,
      (isKCrossing_iff.mp hC'k).2.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))⟩
  have hCf : ∀ d ∈ C, ChordsCross d s(v₁, v₂) := fun d hd ↦
    (isKCrossing_iff.mp hC'k).2 (Finset.mem_of_mem_erase hd) hf_in (Finset.ne_of_mem_erase hd)
  exact staircase_contradiction hP hD'.1 hnc hS₁' hS₁'k hv12 hedges₁ hCD hCD' hCk hCf

end DiagonalFlipNoCrossing

section MainProposition

/-- Every maximal star decomposition of a uniform edge-length cyclic polygon `P_n^k` contains no
`(k + 1)`-crossing. -/
theorem IsUniformLength.not_hasKCrossing_of_isMaximalStarDecomp {P : CyclicPolygon} {k : ℕ}
    (hP : P.IsUniformLength k) {D : Finset (Sym2 Circle)} (hD : P.IsMaximalStarDecomp D) :
    ¬ HasKCrossing D (k + 1) := by
  obtain ⟨D₀, hD₀, hnc₀⟩ := hP.exists_maximalStarDecomp_noCrossing
  have hreach : P.DiagFlipReachable D₀ D := thm_star_decomposition hD₀ hD
  clear hD
  induction hreach with
  | refl => exact hnc₀
  | tail _ hstep ih => exact hP.noCrossing_of_isMaximalDiagFlip hstep ih

/-- **Proposition (`prop_k_triangulation`)**: Every maximal star decomposition of a uniform
edge-length cyclic polygon `P_n^k` is a `k`-star decomposition (a `k`-triangulation). -/
theorem prop_k_triangulation {P : CyclicPolygon} {k : ℕ} (hP : P.IsUniformLength k)
    {D : Finset (Sym2 Circle)} (hD : P.IsMaximalStarDecomp D) : P.IsKStarDecomp k D :=
  hP.isKStarDecomp_of_noCrossing hD (hP.not_hasKCrossing_of_isMaximalStarDecomp hD)

/-- Non-vacuity witness for `prop_k_triangulation`: for every `1 ≤ k` and `2 * k + 1 ≤ n`, the
regular realization `regUniformPoly n k hk hn` admits a maximal star decomposition, and it is a
`k`-star decomposition. -/
theorem exists_kStarDecomp_regUniformPoly (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    ∃ D : Finset (Sym2 Circle),
      (regUniformPoly n k hk hn).IsMaximalStarDecomp D ∧
        (regUniformPoly n k hk hn).IsKStarDecomp k D := by
  have hP := regUniformPoly_isUniformLength n k hk hn
  obtain ⟨D, hD, _⟩ := hP.exists_maximalStarDecomp_noCrossing
  exact ⟨D, hD, prop_k_triangulation hP hD⟩

/-- Concrete non-vacuity instance (`n = 8, k = 2`, matching `fig_k_triangulation`): the regular
`P_8^2` admits a maximal `2`-star decomposition with `6` diagonals and `4` `2`-stars. -/
theorem exists_twoStarDecomp_regOctagon :
    ∃ D : Finset (Sym2 Circle),
      (regUniformPoly 8 2 (by decide) (by decide)).IsMaximalStarDecomp D ∧
        (regUniformPoly 8 2 (by decide) (by decide)).IsKStarDecomp 2 D ∧
        D.card = 6 ∧
        ((regUniformPoly 8 2 (by decide) (by decide)).starDecompStars D).card = 4 := by
  set P := regUniformPoly 8 2 (by decide) (by decide)
  have hP := regUniformPoly_isUniformLength 8 2 (by decide) (by decide)
  have hcard : P.vertices.card = 8 := regUniformPoly_card_vertices 8 2 (by decide) (by decide)
  obtain ⟨D, hD, hDk⟩ := exists_kStarDecomp_regUniformPoly 8 2 (by decide) (by decide)
  have hDc : D.card = 6 := by
    have := hP.card_maximalStarDecomp hD; rw [hcard] at this; exact this
  have hSc : (P.starDecompStars D).card = 4 := by
    rw [la_num_stars hD.1, hcard, hP.rotationNumber_eq]
  exact ⟨D, hD, hDk, hDc, hSc⟩

end MainProposition

end CyclicPolygon

end Papers.arxiv_2601_14585
