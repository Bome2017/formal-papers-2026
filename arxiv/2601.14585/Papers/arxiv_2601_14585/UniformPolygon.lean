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

public import Papers.arxiv_2601_14585.StarDecompConnectivity

import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Uniform Edge-Length Cyclic Polygons and Crossings

Formalization of uniform edge-length cyclic polygons `P_n^k`, chord crossings, `k`-star
decompositions, and existence of `(k + 1)`-crossing-free maximal star decompositions from Tomoki
Nakamigawa, *Star Decompositions of a Cyclic Polygon* (`arXiv:2601.14585`, Section 1 and Section 3).

## Main declarations

- `CyclicPolygon.IsUniformLength`, `CyclicPolygon.IsUniformLength.two_mul_add_one_le_card`,
  `CyclicPolygon.IsUniformLength.isKStar_of_card_eq`:
  definition of uniform edge-length cyclic polygons `P_n^k` and basic vertex-count bounds.
- `CyclicPolygon.IsKStarDecomp`, `CyclicPolygon.ChordsCross`, `CyclicPolygon.IsKCrossing`,
  `CyclicPolygon.HasKCrossing`, `CyclicPolygon.IsKSaturated`:
  `k`-star decompositions, chord crossings, `k`-crossings, and `k`-saturated diagonal sets.
- `CyclicPolygon.cyclicEnum`:
  strictly counterclockwise enumeration of any finite subset of `Circle` from a basepoint.
- `CyclicPolygon.IsUniformLength.rotationNumber_eq`,
  `CyclicPolygon.IsUniformLength.isLinkable_iff`,
  `CyclicPolygon.IsUniformLength.two_mul_card_linkablePairs`,
  `CyclicPolygon.IsUniformLength.card_maximalStarDecomp`,
  `CyclicPolygon.IsUniformLength.sum_rotationNumber_maximal`:
  combinatorial invariants of `P_n^k`.


## Proof status

All theorems in this file are completely proved using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_14585

namespace CyclicPolygon

section UniformLengthAndCrossings

/-- A cyclic polygon `P` has *uniform edge length `k`* (denoted `P_n^k` in Section 1) if `1 ≤ k`
and every edge of `P` has length `k` in `P.vertices`. -/
def IsUniformLength (P : CyclicPolygon) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ e ∈ P.edges, edgeLength P.vertices e.1 e.2 = k

/-- Definitional equation for `CyclicPolygon.IsUniformLength`. -/
lemma isUniformLength_def (P : CyclicPolygon) (k : ℕ) :
    P.IsUniformLength k = (1 ≤ k ∧ ∀ e ∈ P.edges, edgeLength P.vertices e.1 e.2 = k) := by
  rw [IsUniformLength]

/-- Characterization of `CyclicPolygon.IsUniformLength`. -/
@[simp]
lemma isUniformLength_iff {P : CyclicPolygon} {k : ℕ} :
    P.IsUniformLength k ↔ 1 ≤ k ∧ ∀ e ∈ P.edges, edgeLength P.vertices e.1 e.2 = k := by
  rw [IsUniformLength]

private lemma edgeLength_self_eq_one (V : Finset Circle) (u : Circle) :
    edgeLength V u u = 1 := by
  classical
  rw [edgeLength_eq_openArc_add_one]
  have he : openArc V u u = ∅ := by
    ext x; simp only [mem_openArc_iff, Finset.notMem_empty, iff_false, not_and]
    exact fun _ h ↦ h.ne_three_one rfl
  rw [he, Finset.card_empty]

/-- Every uniform edge-length polygon `P_n^k` has at least `2 * k + 1` vertices. -/
theorem IsUniformLength.two_mul_add_one_le_card {P : CyclicPolygon} {k : ℕ}
    (hP : P.IsUniformLength k) : 2 * k + 1 ≤ P.vertices.card := by
  classical
  obtain ⟨v, hv⟩ := P.nonempty
  set u := P.prev v; set w := P.next v
  have htri := P.prev_vertex_next_isStrictCyclicTriple hv
  have huv_lt := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htri
  set R₁ := rightArc P.vertices u v; set R₂ := rightArc P.vertices v w
  have hu1 : u ∉ R₁ := by
    rw [mem_rightArc_iff]; rintro (h | ⟨_, h⟩)
    · exact P.prev_ne hv h
    · exact h.ne_one_two rfl
  have hu2 : u ∉ R₂ := by
    rw [mem_rightArc_iff]; rintro (h | ⟨_, h⟩)
    · exact P.prev_ne_next hv h
    · exact htri.asymm h.rotate.rotate
  have hdisj : Disjoint R₁ R₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have hle : Circle.angleDiff u x ≤ Circle.angleDiff u v := by
      rcases mem_rightArc_iff.mp hx₁ with rfl | ⟨_, h⟩
      · exact le_rfl
      · exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp h).2.le
    have hgt : Circle.angleDiff u v < Circle.angleDiff u x := by
      rcases mem_rightArc_iff.mp hx₂ with rfl | ⟨_, h⟩
      · exact huv_lt.2
      · exact ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo huv_lt.2).mp h).1
    linarith
  have hsub : insert u (R₁ ∪ R₂) ⊆ P.vertices := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact P.prev_mem hv
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact rightArc_subset hv hx
      · exact rightArc_subset (P.next_mem hv) hx
  have hcard : ∀ a b, (a, b) ∈ P.edges → (rightArc P.vertices a b).card = k := fun a b hab ↦ by
    have h := (isUniformLength_iff.mp hP).2 (a, b) hab
    rw [edgeLength_eq_openArc_add_one] at h
    have hnot : b ∉ openArc P.vertices a b := by
      simp only [mem_openArc_iff, not_and]; exact fun _ h' ↦ h'.ne_two_three rfl
    change (insert b (openArc P.vertices a b)).card = k
    rwa [Finset.card_insert_of_notMem hnot]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hu1, hu2]), Finset.card_union_of_disjoint hdisj,
    hcard u v (P.prev_edge_mem hv), hcard v w (P.next_edge_mem hv)] at hle
  omega

/-- A uniform edge-length polygon `P_n^k` with `n = 2 * k + 1` vertices is a `k`-star. -/
theorem IsUniformLength.isKStar_of_card_eq {P : CyclicPolygon} {k : ℕ}
    (hP : P.IsUniformLength k) (hcard : P.vertices.card = 2 * k + 1) : P.IsKStar k :=
  isKStar_iff.mpr ⟨(isUniformLength_iff.mp hP).1, hcard, (isUniformLength_iff.mp hP).2⟩

/-- A star decomposition `D` of `P` is a *`k`-star decomposition* (or *`k`-triangulation*) if
every star in `P.starDecompStars D` is a `k`-star. -/
def IsKStarDecomp (P : CyclicPolygon) (k : ℕ) (D : Finset (Sym2 Circle)) : Prop :=
  P.IsStarDecomp D ∧ ∀ S ∈ P.starDecompStars D, S.IsKStar k

/-- Definitional equation for `CyclicPolygon.IsKStarDecomp`. -/
lemma isKStarDecomp_def (P : CyclicPolygon) (k : ℕ) (D : Finset (Sym2 Circle)) :
    P.IsKStarDecomp k D = (P.IsStarDecomp D ∧ ∀ S ∈ P.starDecompStars D, S.IsKStar k) := by
  rw [IsKStarDecomp]

/-- Characterization of `CyclicPolygon.IsKStarDecomp`. -/
@[simp]
lemma isKStarDecomp_iff {P : CyclicPolygon} {k : ℕ} {D : Finset (Sym2 Circle)} :
    P.IsKStarDecomp k D ↔ P.IsStarDecomp D ∧ ∀ S ∈ P.starDecompStars D, S.IsKStar k := by
  rw [IsKStarDecomp]

/-- Two chords `d₁, d₂ : Sym2 Circle` *cross* if their endpoints cyclically separate each other
on `Circle` (equivalently, they share no endpoint and their open segments intersect). -/
def ChordsCross (d₁ d₂ : Sym2 Circle) : Prop :=
  ∃ a b c d : Circle, d₁ = s(a, b) ∧ d₂ = s(c, d) ∧ Circle.Separates a b c d

/-- Definitional equation for `CyclicPolygon.ChordsCross`. -/
lemma chordsCross_def (d₁ d₂ : Sym2 Circle) :
    ChordsCross d₁ d₂ =
      (∃ a b c d : Circle, d₁ = s(a, b) ∧ d₂ = s(c, d) ∧ Circle.Separates a b c d) := by
  rw [ChordsCross]

/-- Characterization of `ChordsCross` on explicit pairs `s(a, b)` and `s(c, d)`. -/
@[simp]
lemma chordsCross_mk_iff {a b c d : Circle} :
    ChordsCross s(a, b) s(c, d) ↔ Circle.Separates a b c d := by
  refine ⟨?_, fun h ↦ ⟨a, b, c, d, rfl, rfl, h⟩⟩
  rintro ⟨a', b', c', d', h1, h2, hsep⟩
  rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hsep
  · exact (Circle.separates_swap_right a b c d).mp hsep
  · exact (Circle.separates_swap_left a b c d).mp hsep
  · exact (Circle.separates_swap_right a b c d).mp
      ((Circle.separates_swap_left a b d c).mp hsep)

/-- `ChordsCross` is symmetric. -/
lemma ChordsCross.symm {d₁ d₂ : Sym2 Circle} (h : ChordsCross d₁ d₂) : ChordsCross d₂ d₁ := by
  rcases h with ⟨a, b, c, d, rfl, rfl, hsep⟩
  exact chordsCross_mk_iff.mpr ((Circle.separates_comm a b c d).mp hsep)

/-- Crossing chords have no endpoint in common. -/
lemma ChordsCross.disjoint_endpoints {d₁ d₂ : Sym2 Circle} (h : ChordsCross d₁ d₂)
    {x : Circle} (hx : x ∈ d₁) : x ∉ d₂ := by
  rcases h with ⟨a, b, c, d, rfl, rfl, hsep⟩
  simp only [Sym2.mem_iff] at hx ⊢
  rcases Circle.separates_iff.mp hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases hx with rfl | rfl <;> rintro (h | h)
  · exact h1.ne_one_two h
  · exact h2.ne_two_three h.symm
  · exact h1.ne_two_three h.symm
  · exact h2.ne_one_two h
  · exact h2.ne_two_three h.symm
  · exact h1.ne_one_two h
  · exact h2.ne_one_two h
  · exact h1.ne_two_three h.symm

/-- Crossing chords are distinct. -/
lemma ChordsCross.ne {d₁ d₂ : Sym2 Circle} (h : ChordsCross d₁ d₂) : d₁ ≠ d₂ := by
  intro heq
  obtain ⟨a, b, c, d, h1, h2, hsep⟩ := h
  exact ChordsCross.disjoint_endpoints ⟨a, b, c, d, h1, h2, hsep⟩ (h1 ▸ Sym2.mem_mk_left _ _)
    (heq ▸ h1 ▸ Sym2.mem_mk_left _ _)

/-- Geometric equivalence: disjoint-endpoint chords cross if and only if their open segments
intersect inside `ℂ`. -/
theorem chordsCross_mk_iff_openSegment_inter_nonempty {a b c d : Circle}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ChordsCross s(a, b) s(c, d) ↔
      (openSegment ℝ (a : ℂ) (b : ℂ) ∩ openSegment ℝ (c : ℂ) (d : ℂ)).Nonempty := by
  rw [chordsCross_mk_iff]
  exact Circle.separates_iff_openSegment_inter_nonempty hab hcd hac had hbc hbd

/-- A finite set `C` of chords is a *`k`-crossing* if `C.card = k` and any two distinct chords
in `C` cross. -/
def IsKCrossing (k : ℕ) (C : Finset (Sym2 Circle)) : Prop :=
  C.card = k ∧ Set.Pairwise (C : Set (Sym2 Circle)) ChordsCross

/-- Definitional equation for `CyclicPolygon.IsKCrossing`. -/
lemma isKCrossing_def (k : ℕ) (C : Finset (Sym2 Circle)) :
    IsKCrossing k C = (C.card = k ∧ Set.Pairwise (C : Set (Sym2 Circle)) ChordsCross) := by
  rw [IsKCrossing]

/-- Characterization of `CyclicPolygon.IsKCrossing`. -/
@[simp]
lemma isKCrossing_iff {k : ℕ} {C : Finset (Sym2 Circle)} :
    IsKCrossing k C ↔ C.card = k ∧ Set.Pairwise (C : Set (Sym2 Circle)) ChordsCross := by
  rw [IsKCrossing]

/-- A set of chords `D` *has a `k`-crossing* if it contains a `k`-crossing subset. -/
def HasKCrossing (D : Finset (Sym2 Circle)) (k : ℕ) : Prop :=
  ∃ C ⊆ D, IsKCrossing k C

/-- Definitional equation for `CyclicPolygon.HasKCrossing`. -/
lemma hasKCrossing_def (D : Finset (Sym2 Circle)) (k : ℕ) :
    HasKCrossing D k = ∃ C ⊆ D, IsKCrossing k C := by rw [HasKCrossing]

/-- Characterization of `CyclicPolygon.HasKCrossing`. -/
@[simp]
lemma hasKCrossing_iff {D : Finset (Sym2 Circle)} {k : ℕ} :
    HasKCrossing D k ↔ ∃ C ⊆ D, IsKCrossing k C := by rw [HasKCrossing]

/-- `HasKCrossing` is monotone in the diagonal set. -/
lemma HasKCrossing.mono {D₁ D₂ : Finset (Sym2 Circle)} {k : ℕ}
    (hsub : D₁ ⊆ D₂) (h : HasKCrossing D₁ k) : HasKCrossing D₂ k := by
  rcases hasKCrossing_iff.mp h with ⟨C, hCD, hC⟩; exact ⟨C, hCD.trans hsub, hC⟩

/-- If `D` has a `k₂`-crossing and `k₁ ≤ k₂`, then `D` has a `k₁`-crossing. -/
lemma HasKCrossing.of_le {D : Finset (Sym2 Circle)} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : HasKCrossing D k₂) : HasKCrossing D k₁ := by
  rcases hasKCrossing_iff.mp h with ⟨C, hCD, hcard, hp⟩
  obtain ⟨C', hC'sub, hC'card⟩ := Finset.exists_subset_card_eq (hcard ▸ hle)
  exact ⟨C', hC'sub.trans hCD, hC'card, hp.mono (Finset.coe_subset.mpr hC'sub)⟩

/-- A diagonal set `D` of `P` is *`k`-saturated* if `D ⊆ P.linkablePairs`, `D` has no
`(k + 1)`-crossing, and adding any additional diagonal `e ∈ P.linkablePairs \ D` creates a
`(k + 1)`-crossing. -/
def IsKSaturated (P : CyclicPolygon) (k : ℕ) (D : Finset (Sym2 Circle)) : Prop :=
  D ⊆ P.linkablePairs ∧ ¬ HasKCrossing D (k + 1) ∧
    ∀ e ∈ P.linkablePairs, e ∉ D → HasKCrossing (by classical exact insert e D) (k + 1)

/-- Definitional equation for `CyclicPolygon.IsKSaturated`. -/
lemma isKSaturated_def (P : CyclicPolygon) (k : ℕ) (D : Finset (Sym2 Circle)) :
    P.IsKSaturated k D = (D ⊆ P.linkablePairs ∧ ¬ HasKCrossing D (k + 1) ∧
      ∀ e ∈ P.linkablePairs, e ∉ D → HasKCrossing (by classical exact insert e D) (k + 1)) := by
  rw [IsKSaturated]

/-- Characterization of `CyclicPolygon.IsKSaturated`. -/
@[simp]
lemma isKSaturated_iff {P : CyclicPolygon} {k : ℕ} {D : Finset (Sym2 Circle)} :
    P.IsKSaturated k D ↔ D ⊆ P.linkablePairs ∧ ¬ HasKCrossing D (k + 1) ∧
      ∀ e ∈ P.linkablePairs, e ∉ D → HasKCrossing (by classical exact insert e D) (k + 1) := by
  rw [IsKSaturated]

/-- In any star decomposition `D` of `P`, no diagonal `s(w, x) ∈ D` can split the interior angle
of a star `S ∈ P.starDecompStars D` at `w`. -/
lemma IsStarDecomp.not_isStrictCyclicTriple_of_mem {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S : CyclicPolygon} (hS : S ∈ P.starDecompStars D)
    {w x : Circle} (hw : w ∈ S.vertices) (hx : s(w, x) ∈ D) :
    ¬ Circle.IsStrictCyclicTriple (S.next w) x (S.prev w) := by
  obtain ⟨e₀, _, hC, rfl⟩ := mem_starDecompStars_iff.mp hS
  set Tc := cycleOfEdges (P.orbit D e₀) hC
  have hin : (Tc.prev w, w) ∈ P.allEdges D := (mem_orbit_iff.mp (Tc.prev_edge_mem hw)).1
  have hfn := fNext_mem_orbit hD.1 (Tc.prev_edge_mem hw)
  have hfn_all := fNext_spec hD.1 hin
  have hpair : P.fNext D (Tc.prev w, w) = (w, (P.fNext D (Tc.prev w, w)).2) :=
    Prod.ext hfn_all.1 rfl
  have hnext : (P.fNext D (Tc.prev w, w)).2 = Tc.next w :=
    (Tc.outdeg_eq_one w hw).unique (hpair ▸ hfn) (Tc.next_edge_mem hw)
  exact hnext ▸ hfn_all.2.2.2 x hx

end UniformLengthAndCrossings

section CyclicEnumeration

/-- Modular addition helper `(a + d) % n` for `a, d < n`. -/
lemma add_mod_lt_eq {n a d : ℕ} (ha : a < n) (hd : d < n) :
    (a + d) % n = if a + d < n then a + d else a + d - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hm := Nat.add_mod_left n (a + d - n)
    rw [show n + (a + d - n) = a + d by omega] at hm
    rw [hm, Nat.mod_eq_of_lt (by omega)]

/-- Modular subtraction-addition roundtrip `((a + n - d) % n + d) % n = a`. -/
lemma sub_mod_add_mod_eq {n a d : ℕ} (ha : a < n) (hd : d ≤ n) :
    ((a + n - d) % n + d) % n = a := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show a + n - d + d = n + a by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ha]

private lemma add_mod_add_eq {n a b c : ℕ} : ((a + b) % n + c) % n = (a + b + c) % n := by
  rw [Nat.add_mod ((a + b) % n), Nat.mod_mod, ← Nat.add_mod]

private lemma angleDiff_injective (v₀ : Circle) : Function.Injective (Circle.angleDiff v₀) :=
  fun _ _ h ↦ by by_contra hne; exact Circle.angleDiff_ne_of_ne hne h

/-- Strict cyclic triple criterion for a sequence strictly monotone in `Circle.angleDiff`. -/
lemma isStrictCyclicTriple_of_strictMono {m : ℕ} {u₀ : Circle} {f : Fin m → Circle}
    (hf : StrictMono (fun i ↦ Circle.angleDiff u₀ (f i))) (i j l : Fin m) :
    Circle.IsStrictCyclicTriple (f i) (f j) (f l) ↔
      (i < j ∧ j < l) ∨ (j < l ∧ l < i) ∨ (l < i ∧ i < j) := by
  have hfw : ∀ a b d : Fin m, a < b → b < d →
      Circle.IsStrictCyclicTriple (f a) (f b) (f d) := fun a b d hab hbd ↦
    (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hf (hab.trans hbd))).mpr ⟨hf hab, hf hbd⟩
  constructor
  · intro h
    rcases lt_or_gt_of_ne (fun heq ↦ h.ne_one_two (congrArg f heq)) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (fun heq ↦ h.ne_two_three (congrArg f heq)) with h2 | h2 <;>
    rcases lt_or_gt_of_ne (fun heq ↦ h.ne_three_one (congrArg f heq)) with h3 | h3
    · exact (lt_asymm (h1.trans h2) h3).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h3, h1⟩)
    · exact ((hfw i l j h3 h2).asymm h.rotate).elim
    · exact Or.inr (Or.inl ⟨h2, h3⟩)
    · exact ((hfw j i l h1 h3).asymm h.rotate.rotate).elim
    · exact ((hfw l j i h2 h1).asymm h).elim
    · exact (lt_asymm (h3.trans h2) h1).elim
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hfw i j l h1 h2
    · exact (hfw j l i h1 h2).rotate.rotate
    · exact (hfw l i j h1 h2).rotate

private lemma card_openArc_of_strictMono {m : ℕ} {u₀ : Circle} {f : Fin m → Circle}
    (hf : StrictMono (fun i ↦ Circle.angleDiff u₀ (f i))) {i j : Fin m} (hij : i ≠ j) :
    (by classical exact (openArc (Finset.univ.image f) (f i) (f j)).card) =
      (j.val + m - i.val) % m - 1 := by
  classical
  have hinj : Function.Injective f := fun _ _ h ↦ hf.injective (congrArg _ h)
  let S : Finset (Fin m) :=
    Finset.univ.filter fun l ↦ Circle.IsStrictCyclicTriple (f i) (f l) (f j)
  have himg : openArc (Finset.univ.image f) (f i) (f j) = S.image f := by
    ext x; simp only [mem_openArc_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, S]
    exact ⟨by rintro ⟨⟨l, rfl⟩, ht⟩; exact ⟨l, ht, rfl⟩,
      by rintro ⟨l, ht, rfl⟩; exact ⟨⟨l, rfl⟩, ht⟩⟩
  rw [himg, Finset.card_image_of_injective _ hinj]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hS : S = Finset.Ioo i j := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo, S,
        isStrictCyclicTriple_of_strictMono hf]
      refine ⟨fun h ↦ ?_, Or.inl⟩
      rcases h with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ⟨h1, h2⟩
      · exact (lt_asymm hlt h2).elim
      · exact (lt_asymm hlt h1).elim
    rw [hS, Fin.card_Ioo, show j.val + m - i.val = m + (j.val - i.val) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have hS : S = Finset.Ioi i ∪ Finset.Iio j := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_Ioi, Finset.mem_Iio, S, isStrictCyclicTriple_of_strictMono hf]
      refine ⟨fun h ↦ ?_, ?_⟩
      · rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (lt_asymm hgt (h1.trans h2)).elim
        · exact Or.inr h1
        · exact Or.inl h2
      · rintro (h | h)
        · exact Or.inr (Or.inr ⟨hgt, h⟩)
        · exact Or.inr (Or.inl ⟨h, hgt⟩)
    have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio j) := Finset.disjoint_left.mpr fun l h1 h2 ↦ by
      simp only [Finset.mem_Ioi, Finset.mem_Iio] at h1 h2; exact lt_asymm hgt (h1.trans h2)
    rw [hS, Finset.card_union_of_disjoint hdisj, Fin.card_Ioi, Fin.card_Iio,
      Nat.mod_eq_of_lt (by omega)]; omega

/-- Edge length formula along a sequence strictly monotone in `Circle.angleDiff`. -/
lemma edgeLength_of_strictMono {m : ℕ} {u₀ : Circle} {f : Fin m → Circle}
    (hf : StrictMono (fun i ↦ Circle.angleDiff u₀ (f i))) {i j : Fin m} (hij : i ≠ j) :
    (by classical exact edgeLength (Finset.univ.image f) (f i) (f j)) =
      (j.val + m - i.val) % m := by
  classical
  rw [edgeLength_eq_openArc_add_one, card_openArc_of_strictMono hf hij]
  have hpos : 0 < (j.val + m - i.val) % m := by
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
    · rw [show j.val + m - i.val = m + (j.val - i.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  omega

/-- Strictly counterclockwise enumeration of a finite set `V : Finset Circle` ordered by
`Circle.angleDiff v₀ ·`. When `v₀ ∈ V`, index `0` maps to `v₀`. -/
noncomputable def cyclicEnum (V : Finset Circle) (v₀ : Circle) : Fin V.card → Circle := by
  classical
  let e := (V.image (Circle.angleDiff v₀)).orderIsoOfFin
    (Finset.card_image_of_injective V (angleDiff_injective v₀))
  exact fun i ↦ Circle.exp (e i : ℝ) * v₀

/-- Every value of `cyclicEnum V v₀` belongs to `V`. -/
lemma cyclicEnum_mem (V : Finset Circle) (v₀ : Circle) (i : Fin V.card) :
    cyclicEnum V v₀ i ∈ V := by
  classical
  let e := (V.image (Circle.angleDiff v₀)).orderIsoOfFin
    (Finset.card_image_of_injective V (angleDiff_injective v₀))
  rcases Finset.mem_image.mp (e i).2 with ⟨x, hxV, hxang⟩
  have hval : cyclicEnum V v₀ i = x := by
    change Circle.exp (e i : ℝ) * v₀ = x; rw [← hxang, Circle.exp_angleDiff_mul]
  exact hval ▸ hxV

private lemma angleDiff_cyclicEnum_eq_orderIso (V : Finset Circle) (v₀ : Circle) (i : Fin V.card) :
    Circle.angleDiff v₀ (cyclicEnum V v₀ i) =
      (((V.image (Circle.angleDiff v₀)).orderIsoOfFin
        (Finset.card_image_of_injective V (angleDiff_injective v₀))) i : ℝ) := by
  classical
  set e := (V.image (Circle.angleDiff v₀)).orderIsoOfFin
    (Finset.card_image_of_injective V (angleDiff_injective v₀))
  rcases Finset.mem_image.mp (e i).2 with ⟨x, _, hxang⟩
  have hval : cyclicEnum V v₀ i = x := by
    change Circle.exp (e i : ℝ) * v₀ = x; rw [← hxang, Circle.exp_angleDiff_mul]
  rw [hval, hxang]

/-- `Circle.angleDiff v₀ ∘ cyclicEnum V v₀` is strictly increasing. -/
lemma cyclicEnum_strictMono_angleDiff (V : Finset Circle) (v₀ : Circle) :
    StrictMono (fun i ↦ Circle.angleDiff v₀ (cyclicEnum V v₀ i)) := by
  classical
  intro i j hij; dsimp only
  rw [angleDiff_cyclicEnum_eq_orderIso, angleDiff_cyclicEnum_eq_orderIso]
  exact ((V.image (Circle.angleDiff v₀)).orderIsoOfFin
    (Finset.card_image_of_injective V (angleDiff_injective v₀))).strictMono hij

/-- `cyclicEnum V v₀` is injective. -/
lemma cyclicEnum_injective (V : Finset Circle) (v₀ : Circle) :
    Function.Injective (cyclicEnum V v₀) :=
  fun _ _ h ↦ (cyclicEnum_strictMono_angleDiff V v₀).injective (congrArg (Circle.angleDiff v₀) h)

/-- The image of `cyclicEnum V v₀` is `V`. -/
lemma image_cyclicEnum_univ (V : Finset Circle) (v₀ : Circle) :
    by classical exact Finset.univ.image (cyclicEnum V v₀) = V := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact cyclicEnum_mem V v₀ i) ?_
  rw [Finset.card_image_of_injective _ (cyclicEnum_injective V v₀), Finset.card_fin]

/-- Every element of `V` is in the range of `cyclicEnum V v₀`. -/
lemma exists_cyclicEnum_eq {V : Finset Circle} (v₀ : Circle) {x : Circle} (hx : x ∈ V) :
    ∃ i : Fin V.card, cyclicEnum V v₀ i = x := by
  classical
  rcases Finset.mem_image.mp ((image_cyclicEnum_univ V v₀).symm ▸ hx) with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- When `v₀ ∈ V`, index `0` of `cyclicEnum V v₀` is `v₀`. -/
lemma cyclicEnum_zero {V : Finset Circle} {v₀ : Circle} (hv₀ : v₀ ∈ V) {hpos : 0 < V.card} :
    cyclicEnum V v₀ ⟨0, hpos⟩ = v₀ := by
  obtain ⟨i, hi⟩ := exists_cyclicEnum_eq v₀ hv₀
  have hi0 : i = ⟨0, hpos⟩ := by
    by_contra hne
    have hlt : (⟨0, hpos⟩ : Fin V.card) < i :=
      Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))
    have hang : Circle.angleDiff v₀ (cyclicEnum V v₀ ⟨0, hpos⟩) <
        Circle.angleDiff v₀ (cyclicEnum V v₀ i) := cyclicEnum_strictMono_angleDiff V v₀ hlt
    rw [hi, Circle.angleDiff_self'] at hang
    linarith [Circle.angleDiff_nonneg v₀ (cyclicEnum V v₀ ⟨0, hpos⟩)]
  rw [← hi0, hi]

/-- Cyclic-triple characterization for `cyclicEnum V v₀`. -/
theorem isStrictCyclicTriple_cyclicEnum_iff {V : Finset Circle} {v₀ : Circle}
    (i j l : Fin V.card) :
    Circle.IsStrictCyclicTriple (cyclicEnum V v₀ i) (cyclicEnum V v₀ j) (cyclicEnum V v₀ l) ↔
      (i < j ∧ j < l) ∨ (j < l ∧ l < i) ∨ (l < i ∧ i < j) :=
  isStrictCyclicTriple_of_strictMono (cyclicEnum_strictMono_angleDiff V v₀) i j l

/-- Open arc cardinality between distinct vertices `cyclicEnum V v₀ i` and `cyclicEnum V v₀ j`. -/
lemma card_openArc_cyclicEnum {V : Finset Circle} {v₀ : Circle} {i j : Fin V.card} (hij : i ≠ j) :
    (openArc V (cyclicEnum V v₀ i) (cyclicEnum V v₀ j)).card =
      (j.val + V.card - i.val) % V.card - 1 := by
  classical
  have h := card_openArc_of_strictMono (cyclicEnum_strictMono_angleDiff V v₀) hij
  rwa [image_cyclicEnum_univ V v₀] at h

/-- Edge length formula for distinct vertices in `cyclicEnum V v₀`. -/
lemma edgeLength_cyclicEnum {V : Finset Circle} {v₀ : Circle} {i j : Fin V.card} (hij : i ≠ j) :
    edgeLength V (cyclicEnum V v₀ i) (cyclicEnum V v₀ j) =
      (j.val + V.card - i.val) % V.card := by
  classical
  have h := edgeLength_of_strictMono (cyclicEnum_strictMono_angleDiff V v₀) hij
  rwa [image_cyclicEnum_univ V v₀] at h

/-- Stepping forward by `d` (`0 < d < V.card`) along `cyclicEnum V v₀` gives edge length `d`. -/
lemma edgeLength_cyclicEnum_add {V : Finset Circle} {v₀ : Circle} (i : Fin V.card)
    {d : ℕ} (hd0 : 0 < d) (hdn : d < V.card) :
    edgeLength V (cyclicEnum V v₀ i)
      (cyclicEnum V v₀ ⟨(i.val + d) % V.card, Nat.mod_lt _ (by omega)⟩) = d := by
  let j : Fin V.card := ⟨(i.val + d) % V.card, Nat.mod_lt _ (by omega)⟩
  have hjv : j.val = if i.val + d < V.card then i.val + d else i.val + d - V.card :=
    add_mod_lt_eq i.isLt hdn
  have hij : i ≠ j := fun h ↦ by
    have := congrArg Fin.val h; rw [hjv] at this; split_ifs at this <;> omega
  change edgeLength V (cyclicEnum V v₀ i) (cyclicEnum V v₀ j) = d
  rw [edgeLength_cyclicEnum hij, hjv]
  split_ifs
  · rw [show i.val + d + V.card - i.val = V.card + d by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hdn]
  · rw [show i.val + d - V.card + V.card - i.val = d by omega, Nat.mod_eq_of_lt hdn]

/-- If `edgeLength V (cyclicEnum V v₀ i) (cyclicEnum V v₀ j) = d` with `0 < d < V.card` and
`i ≠ j`, then `j.val = (i.val + d) % V.card`. -/
lemma eq_add_mod_of_edgeLength_cyclicEnum {V : Finset Circle} {v₀ : Circle}
    {i j : Fin V.card} {d : ℕ} (hij : i ≠ j) (hdn : d < V.card)
    (hlen : edgeLength V (cyclicEnum V v₀ i) (cyclicEnum V v₀ j) = d) :
    j.val = (i.val + d) % V.card := by
  rw [edgeLength_cyclicEnum hij] at hlen
  rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
  · rw [show j.val + V.card - i.val = V.card + (j.val - i.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at hlen
    rw [show i.val + d = j.val by omega, Nat.mod_eq_of_lt j.isLt]
  · rw [Nat.mod_eq_of_lt (by omega)] at hlen
    rw [show i.val + d = V.card + j.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

end CyclicEnumeration

section UniformPolygonInvariants

/-- In a uniform edge-length polygon `P_n^k`, `P.next` advances the cyclic index by `k` mod `n`. -/
theorem IsUniformLength.next_cyclicEnum {P : CyclicPolygon} {k : ℕ} (hP : P.IsUniformLength k)
    (v₀ : Circle) (i : Fin P.vertices.card) :
    P.next (cyclicEnum P.vertices v₀ i) =
      cyclicEnum P.vertices v₀
        ⟨(i.val + k) % P.vertices.card, Nat.mod_lt _ P.nonempty.card_pos⟩ := by
  have hn := hP.two_mul_add_one_le_card; have hi := cyclicEnum_mem P.vertices v₀ i
  obtain ⟨j, hj⟩ := exists_cyclicEnum_eq v₀ (P.next_mem hi)
  have hne : i ≠ j := fun h ↦ P.next_ne hi (by rw [← hj, ← h])
  have hlen := hj ▸ (isUniformLength_iff.mp hP).2 _ (P.next_edge_mem hi)
  rw [← hj]; exact congrArg (cyclicEnum P.vertices v₀)
    (Fin.ext (eq_add_mod_of_edgeLength_cyclicEnum hne (by omega) hlen))

/-- In a uniform edge-length polygon `P_n^k`, `P.prev` steps back the cyclic index by `k` mod
`n`. -/
theorem IsUniformLength.prev_cyclicEnum {P : CyclicPolygon} {k : ℕ} (hP : P.IsUniformLength k)
    (v₀ : Circle) (i : Fin P.vertices.card) :
    P.prev (cyclicEnum P.vertices v₀ i) =
      cyclicEnum P.vertices v₀
        ⟨(i.val + P.vertices.card - k) % P.vertices.card, Nat.mod_lt _ P.nonempty.card_pos⟩ := by
  have hn := hP.two_mul_add_one_le_card
  let j : Fin P.vertices.card :=
    ⟨(i.val + P.vertices.card - k) % P.vertices.card, Nat.mod_lt _ P.nonempty.card_pos⟩
  have hmod : (j.val + k) % P.vertices.card = i.val :=
    sub_mod_add_mod_eq i.isLt (by omega)
  have heq : P.next (cyclicEnum P.vertices v₀ j) = cyclicEnum P.vertices v₀ i := by
    rw [hP.next_cyclicEnum v₀ j]; exact congrArg (cyclicEnum P.vertices v₀) (Fin.ext hmod)
  rw [← heq, P.prev_next (cyclicEnum_mem P.vertices v₀ j)]

private lemma sum_range_pred_add (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range n, f m = (∑ m ∈ Finset.range (n - 1), f m) + f (n - 1) := by
  rcases n with _ | n; · omega
  simp [Finset.sum_range_succ]

private lemma angleDiff_cyclicEnum_step_sum {V : Finset Circle} {v₀ : Circle} (hv₀ : v₀ ∈ V)
    (hn : 3 ≤ V.card) :
    ∑ i : Fin V.card,
      Circle.angleDiff (cyclicEnum V v₀ i)
        (cyclicEnum V v₀ ⟨(i.val + 1) % V.card, Nat.mod_lt _ (by omega)⟩) = 2 * Real.pi := by
  set c := cyclicEnum V v₀
  let f : ℕ → ℝ := fun m ↦ Circle.angleDiff (c ⟨m % V.card, Nat.mod_lt _ (by omega)⟩)
    (c ⟨(m + 1) % V.card, Nat.mod_lt _ (by omega)⟩)
  have h1 : ∑ i : Fin V.card,
      Circle.angleDiff (c i) (c ⟨(i.val + 1) % V.card, Nat.mod_lt _ (by omega)⟩) =
      ∑ m ∈ Finset.range V.card, f m := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt := Finset.mem_range.mp hm
    simp only [hm_lt, ↓reduceDIte]
    dsimp [f]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt hm_lt).symm
  rw [h1, sum_range_pred_add V.card (by omega) f, add_comm]
  have hstep : ∀ m ∈ Finset.range (V.card - 1), f m =
      Circle.angleDiff v₀ (c ⟨(m + 1) % V.card, Nat.mod_lt _ (by omega)⟩) -
        Circle.angleDiff v₀ (c ⟨m % V.card, Nat.mod_lt _ (by omega)⟩) := fun m hm ↦ by
    have hm_lt := Finset.mem_range.mp hm
    exact Circle.angleDiff_eq_sub_of_le (cyclicEnum_strictMono_angleDiff V v₀
      (Fin.mk_lt_mk.mpr (by rw [Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega))).le
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub
    (fun m ↦ Circle.angleDiff v₀ (c ⟨m % V.card, Nat.mod_lt _ (by omega)⟩))]
  have hc0 : c ⟨0, by omega⟩ = v₀ := cyclicEnum_zero hv₀
  have hlast : (⟨(V.card - 1) % V.card, Nat.mod_lt _ (by omega)⟩ : Fin V.card) =
      ⟨V.card - 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hzero : (⟨(V.card - 1 + 1) % V.card, Nat.mod_lt _ (by omega)⟩ : Fin V.card) =
      ⟨0, by omega⟩ := Fin.ext (by
    change (V.card - 1 + 1) % V.card = 0; rw [show V.card - 1 + 1 = V.card by omega, Nat.mod_self])
  have hfirst_ang : Circle.angleDiff v₀ (c ⟨0, by omega⟩) = 0 := by
    rw [hc0, Circle.angleDiff_self']
  dsimp [f]
  rw [hfirst_ang, sub_zero, hlast, hzero, hc0]
  refine Circle.angleDiff_add_angleDiff fun h ↦ ?_
  rw [← hc0] at h
  have := congrArg Fin.val (cyclicEnum_injective V v₀ h); simp at this; omega

private lemma angleDiff_cyclicEnum_add_eq_sum {V : Finset Circle} {v₀ : Circle}
    (i : Fin V.card) {t : ℕ} (ht : t < V.card) :
    Circle.angleDiff (cyclicEnum V v₀ i)
      (cyclicEnum V v₀ ⟨(i.val + t) % V.card, Nat.mod_lt _ (by omega)⟩) =
      ∑ s ∈ Finset.range t,
        Circle.angleDiff (cyclicEnum V v₀ ⟨(i.val + s) % V.card, Nat.mod_lt _ (by omega)⟩)
          (cyclicEnum V v₀ ⟨(i.val + s + 1) % V.card, Nat.mod_lt _ (by omega)⟩) := by
  induction t with
  | zero =>
    have h0 : (⟨(i.val + 0) % V.card, Nat.mod_lt _ (by omega)⟩ : Fin V.card) = i :=
      Fin.ext (by change (i.val + 0) % V.card = i.val; rw [add_zero, Nat.mod_eq_of_lt i.isLt])
    rw [h0, Circle.angleDiff_self', Finset.sum_range_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    by_cases hm : m = 0
    · subst hm
      have h0 : (⟨(i.val + 0) % V.card, Nat.mod_lt _ (by omega)⟩ : Fin V.card) = i :=
        Fin.ext (by change (i.val + 0) % V.card = i.val; rw [add_zero, Nat.mod_eq_of_lt i.isLt])
      have h1 : (⟨(i.val + (0 + 1)) % V.card, Nat.mod_lt _ (by omega)⟩ : Fin V.card) =
          ⟨(i.val + 0 + 1) % V.card, Nat.mod_lt _ (by omega)⟩ := rfl
      rw [h0, h1, Circle.angleDiff_self', zero_add]
    · let b : Fin V.card := ⟨(i.val + m) % V.card, Nat.mod_lt _ (by omega)⟩
      let d : Fin V.card := ⟨(i.val + m + 1) % V.card, Nat.mod_lt _ (by omega)⟩
      have hd' : (⟨(i.val + (m + 1)) % V.card, Nat.mod_lt _ (by omega)⟩ : Fin V.card) = d :=
        Fin.ext (by change (i.val + (m + 1)) % V.card = (i.val + m + 1) % V.card; ring_nf)
      have hb : b.val = if i.val + m < V.card then i.val + m else i.val + m - V.card :=
        add_mod_lt_eq i.isLt (by omega)
      have hd : d.val =
          if i.val + m + 1 < V.card then i.val + m + 1 else i.val + m + 1 - V.card := by
        change (i.val + m + 1) % V.card = _
        have heq : i.val + m + 1 = i.val + (m + 1) := by ring
        rw [heq]; exact add_mod_lt_eq i.isLt (by omega)
      have htri : Circle.IsStrictCyclicTriple (cyclicEnum V v₀ i)
          (cyclicEnum V v₀ b) (cyclicEnum V v₀ d) := by
        rw [isStrictCyclicTriple_cyclicEnum_iff]
        by_cases h1 : i.val + m + 1 < V.card
        · have hb1 : b.val = i.val + m := by rw [hb, ite_eq_left_iff.mpr (by omega)]
          have hd1 : d.val = i.val + m + 1 := by rw [hd, ite_eq_left_iff.mpr (by omega)]
          exact Or.inl ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
        · by_cases h2 : i.val + m < V.card
          · have hb1 : b.val = i.val + m := by rw [hb, ite_eq_left_iff.mpr (by omega)]
            have hd1 : d.val = 0 := by rw [hd, ite_eq_right_iff.mpr (by omega)]; omega
            exact Or.inr (Or.inr ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩)
          · have hb1 : b.val = i.val + m - V.card := by
              rw [hb, ite_eq_right_iff.mpr (by omega)]
            have hd1 : d.val = i.val + m + 1 - V.card := by
              rw [hd, ite_eq_right_iff.mpr (by omega)]
            exact Or.inr (Or.inl ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩)
      have hle := (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htri).2.le
      rw [hd', Circle.angleDiff_eq_sub_of_le hle]
      ring

/-- Every uniform edge-length polygon `P_n^k` has rotation number `k`. -/
theorem IsUniformLength.rotationNumber_eq {P : CyclicPolygon} {k : ℕ}
    (hP : P.IsUniformLength k) : P.rotationNumber = k := by
  classical
  have hk := (isUniformLength_iff.mp hP).1; have hn := hP.two_mul_add_one_le_card
  obtain ⟨v₀, hv₀⟩ := P.nonempty; set n := P.vertices.card; set c := cyclicEnum P.vertices v₀
  refine rotationNumber_eq_of_sum_exteriorAngle hk ?_
  rw [P.sum_exteriorAngle_eq_sum_angleDiff_next,
    show ∑ v ∈ P.vertices, Circle.angleDiff v (P.next v) =
      ∑ i : Fin n, Circle.angleDiff (c i) (P.next (c i)) by
    rw [← image_cyclicEnum_univ P.vertices v₀,
      Finset.sum_image (fun a _ b _ h ↦ cyclicEnum_injective P.vertices v₀ h)]]
  have hterm : ∀ i : Fin n, Circle.angleDiff (c i) (P.next (c i)) =
      ∑ s ∈ Finset.range k,
        Circle.angleDiff (c ⟨(i.val + s) % n, Nat.mod_lt _ (by omega)⟩)
          (c ⟨(i.val + s + 1) % n, Nat.mod_lt _ (by omega)⟩) := fun i ↦ by
    rw [hP.next_cyclicEnum v₀ i]; exact angleDiff_cyclicEnum_add_eq_sum i (by omega)
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_comm]
  have hinner : ∀ s ∈ Finset.range k, ∑ i : Fin n,
      Circle.angleDiff (c ⟨(i.val + s) % n, Nat.mod_lt _ (by omega)⟩)
        (c ⟨(i.val + s + 1) % n, Nat.mod_lt _ (by omega)⟩) = 2 * Real.pi := fun s _ ↦ by
    let σ : Fin n ≃ Fin n :=
      { toFun := fun i ↦ ⟨(i.val + s) % n, Nat.mod_lt _ (by omega)⟩
        invFun := fun j ↦ ⟨(j.val + n - s % n) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i ↦ Fin.ext (by
          change ((i.val + s) % n + n - s % n) % n = i.val
          have hm := Nat.mod_lt s (by omega : 0 < n)
          rw [Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
          have ha := add_mod_lt_eq i.isLt hm
          split_ifs at ha with hlt
          · rw [ha, show i.val + s % n + n - s % n = n + i.val by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
          · rw [ha, show i.val + s % n - n + n - s % n = i.val by omega, Nat.mod_eq_of_lt i.isLt])
        right_inv := fun j ↦ Fin.ext (by
          change ((j.val + n - s % n) % n + s) % n = j.val
          have hm := Nat.mod_lt s (by omega : 0 < n)
          rw [Nat.add_mod ((j.val + n - s % n) % n) s, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)),
            ← Nat.mod_eq_of_lt (Nat.mod_lt (j.val + n - s % n) (by omega))]
          rw [show (((j.val + n - s % n) % n) % n + s % n) % n =
              ((j.val + n - s % n) % n + s % n) % n from by
            rw [Nat.mod_mod]]
          exact sub_mod_add_mod_eq j.isLt hm.le) }
    have hstep : ∀ i : Fin n,
        Circle.angleDiff (c ⟨(i.val + s) % n, Nat.mod_lt _ (by omega)⟩)
          (c ⟨(i.val + s + 1) % n, Nat.mod_lt _ (by omega)⟩) =
        Circle.angleDiff (c (σ i)) (c ⟨((σ i).val + 1) % n, Nat.mod_lt _ (by omega)⟩) :=
      fun i ↦ by congr 2; exact Fin.ext add_mod_add_eq.symm
    rw [Finset.sum_congr rfl (fun i _ ↦ hstep i), Equiv.sum_comp σ
      (fun j ↦ Circle.angleDiff (c j) (c ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩))]
    exact angleDiff_cyclicEnum_step_sum hv₀ (by omega)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma edgeLength_from_zero {V : Finset Circle} {u : Circle} (hu : u ∈ V)
    {j : Fin V.card} (hj0 : j.val ≠ 0) :
    edgeLength V u (cyclicEnum V u j) = j.val ∧
      edgeLength V (cyclicEnum V u j) u = V.card - j.val := by
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨u, hu⟩
  have h0 : cyclicEnum V u ⟨0, hpos⟩ = u := cyclicEnum_zero hu
  have hne : (⟨0, hpos⟩ : Fin V.card) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
  refine ⟨?_, ?_⟩
  · have h1 := edgeLength_cyclicEnum (V := V) (v₀ := u) hne
    rw [h0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] at h1; exact h1
  · have h2 := edgeLength_cyclicEnum (V := V) (v₀ := u) hne.symm
    rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h2; exact h2

/-- Linkable-pair characterization in `P_n^k`: `u, v ∈ P.vertices` are linkable if and only if
both directed edge lengths `edgeLength P.vertices u v` and `edgeLength P.vertices v u` exceed
`k`. -/
theorem IsUniformLength.isLinkable_iff {P : CyclicPolygon} {k : ℕ} (hP : P.IsUniformLength k)
    {u v : Circle} (hu : u ∈ P.vertices) (hv : v ∈ P.vertices) :
    P.IsLinkable u v ↔ k < edgeLength P.vertices u v ∧ k < edgeLength P.vertices v u := by
  have hn := hP.two_mul_add_one_le_card; have hk := (isUniformLength_iff.mp hP).1
  set n := P.vertices.card
  have hhalf : ∀ x ∈ P.vertices, ∀ y ∈ P.vertices,
      (Circle.IsStrictCyclicTriple (P.next x) y (P.prev x) ↔
        k < edgeLength P.vertices x y ∧ k < edgeLength P.vertices y x) := fun x hx y hy ↦ by
    set cx := cyclicEnum P.vertices x; have h0 := cyclicEnum_zero hx (hpos := P.nonempty.card_pos)
    have hnext : P.next x = cx ⟨k, by omega⟩ := by
      rw [← h0, hP.next_cyclicEnum x]; congr 1; apply Fin.ext
      change (0 + k) % P.vertices.card = k; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : k < n)]
    have hprev : P.prev x = cx ⟨n - k, by omega⟩ := by
      rw [← h0, hP.prev_cyclicEnum x]; congr 1; apply Fin.ext
      change (0 + P.vertices.card - k) % P.vertices.card = n - k
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - k < n)]
    obtain ⟨j, rfl⟩ := exists_cyclicEnum_eq x hy
    have hsplit : Circle.IsStrictCyclicTriple (P.next x) (cx j) (P.prev x) ↔
        k < j.val ∧ j.val < n - k := by
      rw [hnext, hprev, isStrictCyclicTriple_cyclicEnum_iff]
      refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ Or.inl ⟨Fin.lt_def.mpr h1, Fin.lt_def.mpr h2⟩⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Fin.lt_def.mp h1, Fin.lt_def.mp h2⟩
      · have h2' : n - k < k := Fin.lt_def.mp h2; omega
      · have h1' : n - k < k := Fin.lt_def.mp h1; omega
    rw [hsplit]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, P.nonempty.card_pos⟩ := Fin.ext hj0
      rw [hj_eq, h0, edgeLength_self_eq_one]; omega
    · have hl := edgeLength_from_zero hx hj0
      change _ ↔ k < edgeLength P.vertices x (cx j) ∧ k < edgeLength P.vertices (cx j) x
      rw [hl.1, hl.2]; change _ ↔ k < j.val ∧ k < n - j.val; omega
  rw [CyclicPolygon.isLinkable_iff]
  exact ⟨fun ⟨_, _, h1, _⟩ ↦ (hhalf u hu v hv).mp h1,
    fun h ↦ ⟨hu, hv, (hhalf u hu v hv).mpr h, (hhalf v hv u hu).mpr ⟨h.2, h.1⟩⟩⟩

/-- The number of linkable pairs of `P_n^k` satisfies `2 * p = n * (n - 2 * k - 1)`. -/
theorem IsUniformLength.two_mul_card_linkablePairs {P : CyclicPolygon} {k : ℕ}
    (hP : P.IsUniformLength k) :
    2 * P.linkablePairs.card = P.vertices.card * (P.vertices.card - 2 * k - 1) := by
  classical
  have hk := (isUniformLength_iff.mp hP).1; have hn := hP.two_mul_add_one_le_card
  set n := P.vertices.card
  rw [← card_directedDiags_of_subset (Finset.Subset.refl P.linkablePairs)]
  have hdd : directedDiags P.linkablePairs = P.vertices.biUnion (fun u ↦
      (P.vertices.filter (fun v ↦ P.IsLinkable u v)).image (fun v ↦ (u, v))) := by
    ext ⟨u, v⟩
    simp only [mem_directedDiags_of_subset (Finset.Subset.refl P.linkablePairs),
      mem_linkablePairs_iff, isDiag_mk_iff, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨u, h.1, v, ⟨h.2.1, h⟩, rfl, rfl⟩,
      by rintro ⟨u', _, v', ⟨_, h⟩, rfl, rfl⟩; exact h⟩
  have hdeg : ∀ u ∈ P.vertices,
      ((P.vertices.filter (fun v ↦ P.IsLinkable u v)).image (fun v ↦ (u, v))).card =
        n - 2 * k - 1 := fun u hu ↦ by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    set c := cyclicEnum P.vertices u; have h0 := cyclicEnum_zero hu (hpos := P.nonempty.card_pos)
    set I : Finset (Fin n) := Finset.Ioo ⟨k, by omega⟩ ⟨n - k, by omega⟩
    have hfilt : P.vertices.filter (fun v ↦ P.IsLinkable u v) = I.image c := by
      ext v; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ioo, I]
      constructor
      · rintro ⟨hv, hlink⟩; obtain ⟨j, rfl⟩ := exists_cyclicEnum_eq u hv
        have hkj := (hP.isLinkable_iff hu hv).mp hlink
        have hj0 : j.val ≠ 0 := fun hj0 ↦ by
          have h1 : k < edgeLength P.vertices u u := by
            rw [show j = ⟨0, P.nonempty.card_pos⟩ from Fin.ext hj0, h0] at hkj; exact hkj.1
          rw [edgeLength_self_eq_one] at h1; omega
        have hl := edgeLength_from_zero hu hj0
        have hlen1 : edgeLength P.vertices u (c j) = j.val := hl.1
        have hlen2 : edgeLength P.vertices (c j) u = n - j.val := hl.2
        have hj1 : k < j.val := hlen1 ▸ hkj.1
        have hj2 : j.val < n - k := by
          have h3 : k < n - j.val := hlen2 ▸ hkj.2
          omega
        exact ⟨j, ⟨Fin.lt_def.mpr hj1, Fin.lt_def.mpr hj2⟩, rfl⟩
      · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; have hjV := cyclicEnum_mem P.vertices u j
        have h1' : k < j.val := by exact Fin.lt_def.mp h1
        have h2' : j.val < n - k := by exact Fin.lt_def.mp h2
        have h2'' : j.val < P.vertices.card - k := h2'
        have hl := edgeLength_from_zero hu (by
          have hk0 : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) h1'
          exact hk0.ne')
        have hl1 : k < edgeLength P.vertices u (c j) := by rw [hl.1]; exact h1'
        have hl2 : k < edgeLength P.vertices (c j) u := by rw [hl.2]; omega
        exact ⟨hjV, (hP.isLinkable_iff hu hjV).mpr ⟨hl1, hl2⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ (cyclicEnum_injective P.vertices u), Fin.card_Ioo]
    change n - k - k - 1 = n - 2 * k - 1; omega
  have hdisj : (P.vertices : Set Circle).PairwiseDisjoint (fun u ↦
      (P.vertices.filter (fun v ↦ P.IsLinkable u v)).image (fun v ↦ (u, v))) := by
    intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm
  rw [hdd, Finset.card_biUnion hdisj, Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]

private lemma two_mul_choose_two (s : ℕ) : 2 * (s * (s - 1) / 2) = s * (s - 1) := by
  rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm, show (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  · rw [hm, show 2 * m + 1 - 1 = 2 * m by omega,
      show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
      Nat.mul_div_cancel_left _ (by omega)]

/-- Every maximal star decomposition `D` of `P_n^k` contains exactly `k * (n - 2 * k - 1)`
diagonals. -/
theorem IsUniformLength.card_maximalStarDecomp {P : CyclicPolygon} {k : ℕ}
    (hP : P.IsUniformLength k) {D : Finset (Sym2 Circle)} (hD : P.IsMaximalStarDecomp D) :
    D.card = k * (P.vertices.card - 2 * k - 1) := by
  have hn := hP.two_mul_add_one_le_card
  have hadd := thm_num_diagonals_add hD; rw [hP.rotationNumber_eq] at hadd
  set s := P.vertices.card - 2 * k
  have h2 : 2 * D.card + s * (s - 1) = P.vertices.card * (s - 1) := by
    have : 2 * D.card + 2 * (s * (s - 1) / 2) = 2 * P.linkablePairs.card := by omega
    rwa [two_mul_choose_two s, hP.two_mul_card_linkablePairs] at this
  rw [show P.vertices.card * (s - 1) = (s + 2 * k) * (s - 1) by congr 1; omega,
    show (s + 2 * k) * (s - 1) = s * (s - 1) + 2 * (k * (s - 1)) by ring] at h2
  omega

/-- The sum of the rotation numbers of the stars in any maximal star decomposition of `P_n^k`
equals `k` times the number of stars. -/
theorem IsUniformLength.sum_rotationNumber_maximal {P : CyclicPolygon} {k : ℕ}
    (hP : P.IsUniformLength k) {D : Finset (Sym2 Circle)} (hD : P.IsMaximalStarDecomp D) :
    ∑ S ∈ P.starDecompStars D, S.rotationNumber = k * (P.starDecompStars D).card := by
  have hn := hP.two_mul_add_one_le_card
  rw [sum_rotationNumber_starDecompStars hD.1, hP.card_maximalStarDecomp hD,
    la_num_stars hD.1, hP.rotationNumber_eq,
    show k * (P.vertices.card - 2 * k - 1) + k = k * ((P.vertices.card - 2 * k - 1) + 1) by ring,
    show P.vertices.card - 2 * k - 1 + 1 = P.vertices.card - 2 * k by omega]

end UniformPolygonInvariants

end CyclicPolygon

end Papers.arxiv_2601_14585
