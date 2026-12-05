module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna B. Romanowska, Jonathan D. H. Smith,
   Anna Zamojska-Dzienio, "On the intrinsic geometry of polyhedra: Convex polygon coordinates",
   arXiv:2603.08757, https://arxiv.org/abs/2603.08757v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Prod

/-!
# Polygon Skeleton Chords, Non-Crossing Chordal Decompositions, and Base-Apex Splits

Combinatorial foundations of non-crossing chordal decompositions of convex `n`-gons from Sections
4.1.2 and 4.2.2 of Romanowska, Smith, and Zamojska-Dzienio (`arXiv:2603.08757v1`):

* **Skeleton graph and chords**: chords of `SimpleGraph.cycleGraph n` (`IsPolygonChord`), cyclic
  endpoint interleaving (`ChordsCross`), and the sharp upper bound `card_noncrossing_chords_le`
  showing any pairwise non-crossing chord set has cardinality at most `n - 3`.
* **Chordal decompositions and CDS**: `ChordalDecomposition n`, the chord subgraph `chordGraph`,
  the subdivided graph `fullGraph`, the chordal degree sequence `chordalDegreeSeq` (CDS), and its
  handshaking sum `2 * (n - 3)`.
* **Oriented regions and base-apex selection**: counterclockwise vertex triples `OrientedRegion n`,
  the region finset `ChordalDecomposition.regions`, subpolygon vertex embeddings `leftSubVert` and
  `rightSubVert`, unique base-edge apex selection `existsUnique_base_apex` / `baseApex`, and the
  four-way recursive split classification `baseApex_cases` (`m = 0`, `(a)`, `(b^L)`, `(b^R)`).

## Main declarations

* `Papers.arxiv_2603_08757.IsPolygonChord`, `Papers.arxiv_2603_08757.ChordsCross`,
  `Papers.arxiv_2603_08757.card_noncrossing_chords_le`,
  `Papers.arxiv_2603_08757.ChordalDecomposition`.
* `Papers.arxiv_2603_08757.ChordalDecomposition.chordGraph`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.fullGraph`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.chordalDegreeSeq`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.sum_chordalDegreeSeq`.
* `Papers.arxiv_2603_08757.OrientedRegion`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.regions`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.existsUnique_base_apex`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.baseApex`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.baseApex_cases`.

## Source correspondence

* `arXiv:2603.08757v1` (`BACPCem_4.tex`, Sections 4.1.2 & 4.2.2):
  - `\label{SSS:SkGrChrd}`, `\label{D:SkGrChrd}`: `IsPolygonChord`, `ChordsCross`,
    `card_noncrossing_chords_le`, `ChordalDecomposition`, `ChordalDecomposition.chordGraph`,
    `ChordalDecomposition.fullGraph`, `ChordalDecomposition.chordalDegreeSeq`,
    `ChordalDecomposition.sum_chordalDegreeSeq`.
  - `\label{SSRegnIdOr}`, `\label{E:ltrtpoly}`: `OrientedRegion`,
    `ChordalDecomposition.regions`, `ChordalDecomposition.leftSubVert`,
    `ChordalDecomposition.rightSubVert`, `ChordalDecomposition.existsUnique_base_apex`,
    `ChordalDecomposition.baseApex`, `ChordalDecomposition.baseApex_cases`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_08757

open Finset SimpleGraph

/-! ### Skeleton Graph, Polygon Chords, and Crossing -/

/-- A pair `e : Sym2 (Fin n)` is a chord of `SimpleGraph.cycleGraph n` when it connects two
distinct vertices that are not adjacent along the boundary cycle. -/
def IsPolygonChord {n : ℕ} (e : Sym2 (Fin n)) : Prop :=
  ¬ e.IsDiag ∧ e ∉ (cycleGraph n).edgeSet

/-- Characterization of `IsPolygonChord` as non-diagonal non-membership in
`(cycleGraph n).edgeSet`. -/
theorem isPolygonChord_iff {n : ℕ} {e : Sym2 (Fin n)} :
    IsPolygonChord e ↔ ¬ e.IsDiag ∧ e ∉ (cycleGraph n).edgeSet := by rfl

/-- Decidability of `IsPolygonChord`. -/
instance instDecidablePredIsPolygonChord {n : ℕ} : DecidablePred (IsPolygonChord (n := n)) :=
  fun e ↦ decidable_of_iff (¬ e.IsDiag ∧ e ∉ (cycleGraph n).edgeFinset) (by simp [IsPolygonChord])

/-- Explicit adjacency criterion in `SimpleGraph.cycleGraph n` (`3 ≤ n`) on ordered vertices
`a < b`. -/
theorem cycleGraph_adj_iff_val {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : a < b) :
    (cycleGraph n).Adj a b ↔ b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = n - 1) := by
  have ha := a.isLt; have hb := b.isLt; have hlt : a.val < b.val := hab
  rw [cycleGraph_adj', Fin.coe_sub_iff_lt.mpr hab, Fin.coe_sub_iff_le.mpr (le_of_lt hab)]; omega

/-- Explicit index characterization of polygon chords on ordered pairs `a < b` for `3 ≤ n`. -/
theorem isPolygonChord_mk_iff_of_lt {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : a < b) :
    IsPolygonChord s(a, b) ↔ a.val + 1 < b.val ∧ ¬ (a.val = 0 ∧ b.val = n - 1) := by
  rw [IsPolygonChord, Sym2.mk_isDiag_iff, mem_edgeSet, cycleGraph_adj_iff_val hn hab]
  have : a.val < b.val := hab
  exact ⟨fun ⟨_, h⟩ ↦ ⟨by omega, fun hw ↦ h (Or.inr hw)⟩, fun ⟨_, _⟩ ↦ ⟨ne_of_lt hab, by omega⟩⟩

/-- Symmetric characterization of `IsPolygonChord s(a, b)` for `3 ≤ n`. -/
theorem isPolygonChord_mk_iff {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    IsPolygonChord s(a, b) ↔
      (a.val + 1 < b.val ∧ ¬ (a.val = 0 ∧ b.val = n - 1)) ∨
        (b.val + 1 < a.val ∧ ¬ (b.val = 0 ∧ a.val = n - 1)) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [isPolygonChord_mk_iff_of_lt hn hab]; have : a.val < b.val := hab
    exact ⟨Or.inl, fun h ↦ h.elim id (by omega)⟩
  · simp [IsPolygonChord]
  · rw [Sym2.eq_swap, isPolygonChord_mk_iff_of_lt hn hba]; have : b.val < a.val := hba
    exact ⟨Or.inr, fun h ↦ h.elim (by omega) id⟩

/-- Polygons with at most `3` vertices have no chords. -/
theorem not_isPolygonChord_of_le_three {n : ℕ} (hn : n ≤ 3) (e : Sym2 (Fin n)) :
    ¬ IsPolygonChord e := by
  induction e using Sym2.ind with
  | _ a b => rw [IsPolygonChord, cycleGraph_eq_top_iff.mpr hn]; simp [Sym2.mk_isDiag_iff]

/-- Any polygon admitting a chord has at least `4` vertices. -/
theorem four_le_of_isPolygonChord {n : ℕ} {e : Sym2 (Fin n)} (he : IsPolygonChord e) : 4 ≤ n := by
  by_contra h; exact not_isPolygonChord_of_le_three (by omega) e he

/-- Two undirected pairs `e₁, e₂ : Sym2 (Fin n)` cross when their endpoints strictly interleave
around the cyclic order on `Fin n`. -/
def ChordsCross {n : ℕ} (e₁ e₂ : Sym2 (Fin n)) : Prop :=
  ∃ a b c d : Fin n, e₁ = s(a, c) ∧ e₂ = s(b, d) ∧
    ((a < b ∧ b < c ∧ c < d) ∨ (b < a ∧ a < d ∧ d < c))

/-- Explicit crossing criterion on ordered endpoint pairs `a < c` and `b < d`. -/
theorem chordsCross_mk_iff_of_lt {n : ℕ} {a c b d : Fin n} (hac : a < c) (hbd : b < d) :
    ChordsCross s(a, c) s(b, d) ↔
      (a < b ∧ b < c ∧ c < d) ∨ (b < a ∧ a < d ∧ d < c) := by
  refine ⟨fun ⟨a', b', c', d', h1, h2, hord⟩ ↦ ?_, fun h ↦ ⟨a, b, c, d, rfl, rfl, h⟩⟩
  rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hord with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Symmetry of `ChordsCross`. -/
theorem chordsCross_comm {n : ℕ} {e₁ e₂ : Sym2 (Fin n)} : ChordsCross e₁ e₂ ↔ ChordsCross e₂ e₁ :=
  ⟨fun ⟨a, b, c, d, h1, h2, ho⟩ ↦ ⟨b, a, d, c, h2, h1, ho.symm⟩,
   fun ⟨a, b, c, d, h1, h2, ho⟩ ↦ ⟨b, a, d, c, h2, h1, ho.symm⟩⟩

/-- Symmetric implication for `ChordsCross`. -/
theorem ChordsCross.symm {n : ℕ} {e₁ e₂ : Sym2 (Fin n)} (h : ChordsCross e₁ e₂) :
    ChordsCross e₂ e₁ := chordsCross_comm.mp h

/-- Irreflexivity of `ChordsCross`: no pair crosses itself. -/
@[simp] theorem not_chordsCross_self {n : ℕ} (e : Sym2 (Fin n)) : ¬ ChordsCross e e := by
  rintro ⟨a, b, c, d, h1, h2, hord⟩
  rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hord with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Explicit crossing criterion on arbitrary endpoint pairs `a, c` and `b, d`. -/
theorem chordsCross_mk_iff {n : ℕ} (a c b d : Fin n) :
    ChordsCross s(a, c) s(b, d) ↔
      let u₁ := min a c; let v₁ := max a c; let u₂ := min b d; let v₂ := max b d
      (u₁ < u₂ ∧ u₂ < v₁ ∧ v₁ < v₂) ∨ (u₂ < u₁ ∧ u₁ < v₂ ∧ v₂ < v₁) := by
  have h1 (x y : Fin n) : s(min x y, max x y) = s(x, y) := by
    rcases le_total x y with h | h <;> simp [h, Sym2.eq_swap]
  rw [← h1 a c, ← h1 b d]; dsimp only
  have hdiag (x : Fin n) (e : Sym2 (Fin n)) : ¬ ChordsCross s(x, x) e := by
    rintro ⟨_, _, _, _, h, _, ho⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ho with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  rcases lt_or_eq_of_le (min_le_max (a := a) (b := c)) with hac | heq1
  · rcases lt_or_eq_of_le (min_le_max (a := b) (b := d)) with hbd | heq2
    · exact chordsCross_mk_iff_of_lt hac hbd
    · rw [← heq2]; exact ⟨fun h ↦ (hdiag _ _ h.symm).elim, by omega⟩
  · rw [← heq1]; exact ⟨fun h ↦ (hdiag _ _ h).elim, by omega⟩

/-- Decidability of `ChordsCross`. -/
instance instDecidableRelChordsCross {n : ℕ} : DecidableRel (ChordsCross (n := n)) :=
  fun e₁ e₂ ↦ Sym2.recOnSubsingleton e₁ fun a c ↦ Sym2.recOnSubsingleton e₂ fun b d ↦
    decidable_of_iff _ (chordsCross_mk_iff a c b d).symm

/-- Strict monotone vertex maps preserve and reflect `ChordsCross`. -/
theorem chordsCross_map_strictMono {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    {e₁ e₂ : Sym2 (Fin m)} : ChordsCross (e₁.map f) (e₂.map f) ↔ ChordsCross e₁ e₂ := by
  induction e₁ using Sym2.ind with | _ a c => induction e₂ using Sym2.ind with | _ b d =>
    rw [Sym2.map_mk, Sym2.map_mk, chordsCross_mk_iff, chordsCross_mk_iff]; dsimp only
    rw [← hf.monotone.map_min, ← hf.monotone.map_min, ← hf.monotone.map_max, ← hf.monotone.map_max]
    simp only [hf.lt_iff_lt]

/-- Every non-diagonal `e : Sym2 (Fin n)` admits a canonical ordered representation `u < v`. -/
theorem exists_lt_mk_of_not_isDiag {n : ℕ} {e : Sym2 (Fin n)} (h : ¬ e.IsDiag) :
    ∃ u v : Fin n, u < v ∧ e = s(u, v) := by
  induction e using Sym2.ind with | _ x y =>
    rcases lt_trichotomy x y with hlt | rfl | hlt
    · exact ⟨x, y, hlt, rfl⟩
    · exact (h (Sym2.mk_isDiag_iff.mpr rfl)).elim
    · exact ⟨y, x, hlt, Sym2.eq_swap⟩

private lemma val_one_fin_add_three {m : ℕ} : (1 : Fin (m + 3)).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

/-- Every set of pairwise non-crossing chords of `SimpleGraph.cycleGraph n` has cardinality at most
`n - 3`. -/
theorem card_noncrossing_chords_le {n : ℕ} (S : Finset (Sym2 (Fin n)))
    (hch : ∀ e ∈ S, IsPolygonChord e)
    (hnc : ∀ e₁ ∈ S, ∀ e₂ ∈ S, ¬ ChordsCross e₁ e₂) : S.card ≤ n - 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨e₀, he₀S⟩ := hne; have he₀ := hch e₀ he₀S
      have hn4 := four_le_of_isPolygonChord he₀
      obtain ⟨u, v, huv_lt, rfl⟩ := exists_lt_mk_of_not_isDiag he₀.1
      obtain ⟨huv_sep, _⟩ := (isPolygonChord_mk_iff_of_lt (by omega) huv_lt).mp he₀
      have hvlt := v.isLt; have hult := u.isLt; have huvv : u.val < v.val := huv_lt
      let f₁ (k : Fin (v.val - u.val + 1)) : Fin n := ⟨u.val + k.val, by have := k.isLt; omega⟩
      let f₂ (k : Fin (n - (v.val - u.val) + 1)) : Fin n :=
        ⟨if k.val ≤ u.val then k.val else k.val + (v.val - u.val - 1),
          by have := k.isLt; split_ifs <;> omega⟩
      have hf₁ : StrictMono f₁ := fun _ _ h ↦ Fin.lt_def.mpr (Nat.add_lt_add_left h u.val)
      have hf₂ : StrictMono f₂ := fun i j h ↦ by
        have : i.val < j.val := h; simp only [f₂, Fin.lt_def]; split_ifs <;> omega
      let S₁ : Finset (Sym2 (Fin (v.val - u.val + 1))) :=
        univ.filter fun e ↦ e.map f₁ ∈ S.erase s(u, v)
      let S₂ : Finset (Sym2 (Fin (n - (v.val - u.val) + 1))) :=
        univ.filter fun e ↦ e.map f₂ ∈ S.erase s(u, v)
      have hsub : S.erase s(u, v) ⊆ S₁.image (Sym2.map f₁) ∪ S₂.image (Sym2.map f₂) := by
        intro e he; obtain ⟨_, heS⟩ := mem_erase.mp he
        obtain ⟨x, y, hxy, rfl⟩ := exists_lt_mk_of_not_isDiag (hch _ heS).1
        have hnc₀ := (chordsCross_mk_iff_of_lt huv_lt hxy).not.mp (hnc _ he₀S _ heS)
        have : x.val < y.val := hxy; have := y.isLt
        by_cases hin : u.val ≤ x.val ∧ y.val ≤ v.val
        · let p : Sym2 (Fin (v.val - u.val + 1)) :=
            s(⟨x.val - u.val, by omega⟩, ⟨y.val - u.val, by omega⟩)
          have hp : p.map f₁ = s(x, y) := by
            rw [Sym2.map_mk]; apply congrArg₂ Sym2.mk <;> (ext; simp only [f₁]; omega)
          exact mem_union_left _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp.symm ▸ he⟩, hp⟩)
        · let a₂ : Fin (n - (v.val - u.val) + 1) :=
            ⟨if x.val ≤ u.val then x.val else x.val - (v.val - u.val - 1), by split_ifs <;> omega⟩
          let b₂ : Fin (n - (v.val - u.val) + 1) :=
            ⟨if y.val ≤ u.val then y.val else y.val - (v.val - u.val - 1), by split_ifs <;> omega⟩
          let p : Sym2 (Fin (n - (v.val - u.val) + 1)) := s(a₂, b₂)
          have hp : p.map f₂ = s(x, y) := by
            rw [Sym2.map_mk]; apply congrArg₂ Sym2.mk <;>
              (ext; simp only [f₂, a₂, b₂]; split_ifs <;> omega)
          exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp.symm ▸ he⟩, hp⟩)
      have hnc_pull : ∀ {k : ℕ} (f : Fin k → Fin n) (_ : StrictMono f)
          (T : Finset (Sym2 (Fin k))), (∀ e ∈ T, e.map f ∈ S) →
          ∀ e₁ ∈ T, ∀ e₂ ∈ T, ¬ ChordsCross e₁ e₂ :=
        fun _ hf _ hT _ h₁ _ h₂ hc ↦
          hnc _ (hT _ h₁) _ (hT _ h₂) ((chordsCross_map_strictMono hf).mpr hc)
      have hc1 := ih (v.val - u.val + 1) (by omega) S₁ (fun x hx ↦ by
        obtain ⟨hne_e, heS⟩ := mem_erase.mp (mem_filter.mp hx).2
        have hnd : ¬ x.IsDiag := fun hd ↦ (hch _ heS).1 (Sym2.IsDiag.map hd)
        obtain ⟨a, b, hab, rfl⟩ := exists_lt_mk_of_not_isDiag hnd
        have h1 := (isPolygonChord_mk_iff_of_lt (by omega) (hf₁ hab)).mp (hch _ heS)
        rw [isPolygonChord_mk_iff_of_lt (by omega) hab]
        have : ¬ (a.val = 0 ∧ b.val = v.val - u.val) := fun ⟨_, _⟩ ↦ hne_e (by
          rw [Sym2.map_mk]; apply congrArg₂ Sym2.mk <;> (ext; simp only [f₁]; omega))
        simp only [f₁] at h1; omega)
        (hnc_pull f₁ hf₁ S₁ fun _ hx ↦ (mem_erase.mp (mem_filter.mp hx).2).2)
      have hc2 := ih (n - (v.val - u.val) + 1) (by omega) S₂ (fun x hx ↦ by
        obtain ⟨hne_e, heS⟩ := mem_erase.mp (mem_filter.mp hx).2
        have hnd : ¬ x.IsDiag := fun hd ↦ (hch _ heS).1 (Sym2.IsDiag.map hd)
        obtain ⟨a, b, hab, rfl⟩ := exists_lt_mk_of_not_isDiag hnd
        have h1 := (isPolygonChord_mk_iff_of_lt (by omega) (hf₂ hab)).mp (hch _ heS)
        rw [isPolygonChord_mk_iff_of_lt (by omega) hab]
        have : ¬ (a.val = u.val ∧ b.val = u.val + 1) := fun ⟨_, _⟩ ↦ hne_e (by
          rw [Sym2.map_mk]; apply congrArg₂ Sym2.mk <;> (ext; simp only [f₂]; split_ifs <;> omega))
        have := b.isLt; have : a.val < b.val := hab
        simp only [f₂] at h1; split_ifs at h1 <;> omega)
        (hnc_pull f₂ hf₂ S₂ fun _ hx ↦ (mem_erase.mp (mem_filter.mp hx).2).2)
      have her := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le))
      have := (card_erase_add_one he₀S).symm; omega
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega

/-! ### Chordal Decompositions, Chord Graph, and Chordal Degree Sequence -/

/-- A chordal decomposition of an `n`-gon is a collection of `n - 3` pairwise non-crossing chords
of `SimpleGraph.cycleGraph n`. -/
@[ext]
structure ChordalDecomposition (n : ℕ) where
  /-- The finite set of internal chords decomposing the polygon. -/
  chords : Finset (Sym2 (Fin n))
  /-- Every element of `chords` is a genuine chord of `cycleGraph n`. -/
  isChord : ∀ e ∈ chords, IsPolygonChord e
  /-- No two chords in the decomposition cross in the interior. -/
  pairwise_noncrossing : ∀ e₁ ∈ chords, ∀ e₂ ∈ chords, ¬ ChordsCross e₁ e₂
  /-- The decomposition contains `n - 3` chords. -/
  card_chords : chords.card = n - 3
  deriving DecidableEq

namespace ChordalDecomposition

/-- Equivalence between `ChordalDecomposition n` and the subtype of valid chord finsets. -/
def toSubtypeEquiv (n : ℕ) :
    ChordalDecomposition n ≃
      { C : Finset (Sym2 (Fin n)) //
        (∀ e ∈ C, IsPolygonChord e) ∧ (∀ e₁ ∈ C, ∀ e₂ ∈ C, ¬ ChordsCross e₁ e₂) ∧
          C.card = n - 3 } :=
  ⟨fun δ ↦ ⟨δ.chords, δ.isChord, δ.pairwise_noncrossing, δ.card_chords⟩,
   fun C ↦ ⟨C.1, C.2.1, C.2.2.1, C.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite enumeration instance for `ChordalDecomposition n`. -/
instance instFintype (n : ℕ) : Fintype (ChordalDecomposition n) :=
  Fintype.ofEquiv _ (toSubtypeEquiv n).symm

/-- Maximality: any polygon chord not crossing any chord of `δ` already belongs to `δ.chords`. -/
theorem mem_chords_of_noncrossing {n : ℕ} (δ : ChordalDecomposition n)
    {e : Sym2 (Fin n)} (he : IsPolygonChord e) (hnc : ∀ c ∈ δ.chords, ¬ ChordsCross e c) :
    e ∈ δ.chords := by
  by_contra hnot
  have hle := card_noncrossing_chords_le (insert e δ.chords)
    (fun x hx ↦ (mem_insert.mp hx).elim (· ▸ he) (δ.isChord x))
    (fun x hx y hy ↦ by
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact not_chordsCross_self _
      · exact hnc _ hy'
      · exact fun hc ↦ hnc _ hx' hc.symm
      · exact δ.pairwise_noncrossing _ hx' _ hy')
  have := four_le_of_isPolygonChord he
  rw [card_insert_of_notMem hnot, δ.card_chords] at hle; omega

/-- The simple graph on `Fin n` formed by the internal chords of `δ` alone. -/
def chordGraph {n : ℕ} (δ : ChordalDecomposition n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (δ.chords : Set (Sym2 (Fin n)))

/-- Adjacency in `δ.chordGraph` holds iff the undirected pair belongs to `δ.chords`. -/
@[simp] theorem chordGraph_adj {n : ℕ} (δ : ChordalDecomposition n) (u v : Fin n) :
    δ.chordGraph.Adj u v ↔ s(u, v) ∈ δ.chords := by
  rw [chordGraph, fromEdgeSet_adj, mem_coe]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Sym2.mk_isDiag_iff.not.mp (δ.isChord _ h).1⟩⟩

/-- Decidability of adjacency in `δ.chordGraph`. -/
instance instDecidableRelChordGraph {n : ℕ} (δ : ChordalDecomposition n) :
    DecidableRel δ.chordGraph.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ δ.chords) (δ.chordGraph_adj u v).symm

/-- Edge finset of `δ.chordGraph`. -/
@[simp] theorem edgeFinset_chordGraph {n : ℕ} (δ : ChordalDecomposition n) :
    δ.chordGraph.edgeFinset = δ.chords := by
  ext e; induction e using Sym2.ind with | _ u v => simp [mem_edgeFinset]

/-- The full subdivided graph on `Fin n` consisting of `cycleGraph n` and `δ.chordGraph`. -/
def fullGraph {n : ℕ} (δ : ChordalDecomposition n) : SimpleGraph (Fin n) :=
  cycleGraph n ⊔ δ.chordGraph

/-- Adjacency in `δ.fullGraph` holds iff the pair is a boundary edge or an internal chord. -/
@[simp] theorem fullGraph_adj {n : ℕ} (δ : ChordalDecomposition n) (u v : Fin n) :
    δ.fullGraph.Adj u v ↔ (cycleGraph n).Adj u v ∨ s(u, v) ∈ δ.chords := by
  rw [fullGraph, sup_adj, chordGraph_adj]

/-- Decidability of adjacency in `δ.fullGraph`. -/
instance instDecidableRelFullGraph {n : ℕ} (δ : ChordalDecomposition n) :
    DecidableRel δ.fullGraph.Adj :=
  fun u v ↦
    decidable_of_iff ((cycleGraph n).Adj u v ∨ s(u, v) ∈ δ.chords) (δ.fullGraph_adj u v).symm

/-- Edge-set membership in `δ.fullGraph`. -/
@[simp] theorem mem_edgeSet_fullGraph {n : ℕ} (δ : ChordalDecomposition n) (e : Sym2 (Fin n)) :
    e ∈ δ.fullGraph.edgeSet ↔ e ∈ (cycleGraph n).edgeSet ∨ e ∈ δ.chords := by
  induction e using Sym2.ind with | _ u v => simp [mem_edgeSet]

/-- The chordal degree sequence (CDS) of `δ`, as the multiset of vertex degrees in
`δ.chordGraph`. -/
def chordalDegreeSeq {n : ℕ} (δ : ChordalDecomposition n) : Multiset ℕ :=
  Finset.univ.val.map fun v : Fin n ↦ δ.chordGraph.degree v

/-- Definitional unfolding of `chordalDegreeSeq`. -/
theorem chordalDegreeSeq_def {n : ℕ} (δ : ChordalDecomposition n) :
    δ.chordalDegreeSeq = Finset.univ.val.map fun v : Fin n ↦ δ.chordGraph.degree v := by rfl

/-- Handshaking identity for the chordal degree sequence: its sum equals `2 * (n - 3)`. -/
theorem sum_chordalDegreeSeq {n : ℕ} (δ : ChordalDecomposition n) :
    δ.chordalDegreeSeq.sum = 2 * (n - 3) := by
  change ∑ v : Fin n, δ.chordGraph.degree v = 2 * (n - 3)
  rw [sum_degrees_eq_twice_card_edges, edgeFinset_chordGraph, δ.card_chords]

end ChordalDecomposition

/-! ### Oriented Regions -/

/-- An oriented triangular region of an `n`-gon, represented by a strictly increasing vertex triple
`i₁ < i₂ < i₃` in counterclockwise order on `Fin n`. -/
abbrev OrientedRegion (n : ℕ) : Type :=
  { t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

namespace OrientedRegion

/-- Construct an `OrientedRegion n` from three vertices `a < b < c`. -/
def mk' {n : ℕ} (a b c : Fin n) (hab : a < b) (hbc : b < c) : OrientedRegion n :=
  ⟨(a, b, c), hab, hbc⟩

/-- Underlying vertex triple of `OrientedRegion.mk'`. -/
@[simp] theorem val_mk' {n : ℕ} (a b c : Fin n) (hab : a < b) (hbc : b < c) :
    (mk' a b c hab hbc).1 = (a, b, c) := by rfl

/-- The finite set of the three bounding undirected edges of an oriented region. -/
def sides {n : ℕ} (τ : OrientedRegion n) : Finset (Sym2 (Fin n)) :=
  {s(τ.1.1, τ.1.2.1), s(τ.1.2.1, τ.1.2.2), s(τ.1.1, τ.1.2.2)}

/-- Membership in `OrientedRegion.sides`. -/
@[simp] theorem mem_sides_iff {n : ℕ} (τ : OrientedRegion n) (e : Sym2 (Fin n)) :
    e ∈ τ.sides ↔ e = s(τ.1.1, τ.1.2.1) ∨ e = s(τ.1.2.1, τ.1.2.2) ∨ e = s(τ.1.1, τ.1.2.2) := by
  simp [sides]

/-- The finite set of the three vertices of an oriented region. -/
def vertFinset {n : ℕ} (τ : OrientedRegion n) : Finset (Fin n) :=
  {τ.1.1, τ.1.2.1, τ.1.2.2}

/-- Membership in `OrientedRegion.vertFinset`. -/
@[simp] theorem mem_vertFinset_iff {n : ℕ} (τ : OrientedRegion n) (v : Fin n) :
    v ∈ τ.vertFinset ↔ v = τ.1.1 ∨ v = τ.1.2.1 ∨ v = τ.1.2.2 := by
  simp [vertFinset]

end OrientedRegion

namespace ChordalDecomposition

/-- The finset of oriented triangular regions of `δ`, consisting of all strictly increasing triples
whose three bounding sides are edges of `δ.fullGraph`. -/
def regions {n : ℕ} (δ : ChordalDecomposition n) : Finset (OrientedRegion n) :=
  Finset.univ.filter fun τ : OrientedRegion n ↦
    δ.fullGraph.Adj τ.1.1 τ.1.2.1 ∧ δ.fullGraph.Adj τ.1.2.1 τ.1.2.2 ∧
      δ.fullGraph.Adj τ.1.1 τ.1.2.2

/-- Membership in `δ.regions` in terms of `δ.fullGraph` adjacency. -/
@[simp] theorem mem_regions_iff {n : ℕ} (δ : ChordalDecomposition n) (τ : OrientedRegion n) :
    τ ∈ δ.regions ↔
      δ.fullGraph.Adj τ.1.1 τ.1.2.1 ∧ δ.fullGraph.Adj τ.1.2.1 τ.1.2.2 ∧
        δ.fullGraph.Adj τ.1.1 τ.1.2.2 := by simp [regions]

/-- Characterization of `τ ∈ δ.regions` in terms of `τ.sides` belonging to `δ.fullGraph.edgeSet`. -/
theorem mem_regions_iff_sides_subset {n : ℕ} (δ : ChordalDecomposition n) (τ : OrientedRegion n) :
    τ ∈ δ.regions ↔ ∀ e ∈ τ.sides, e ∈ δ.fullGraph.edgeSet := by
  rw [mem_regions_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ e he ↦ ?_, fun h ↦
    ⟨(mem_edgeSet (G := δ.fullGraph)).mp (h _ (by simp)),
     (mem_edgeSet (G := δ.fullGraph)).mp (h _ (by simp)),
     (mem_edgeSet (G := δ.fullGraph)).mp (h _ (by simp))⟩⟩
  rcases (τ.mem_sides_iff e).mp he with rfl | rfl | rfl <;> rwa [mem_edgeSet]

/-! ### Subpolygon Vertex Embeddings and Base-Edge Apex Selection -/

/-- Embedding of the left subpolygon `[0, d, d+1, ..., m+2]` into `Fin (m + 3)`, mapping base
`(0, 1)` to `(0, d)`. -/
def leftSubVert {m : ℕ} (d : Fin (m + 3)) (k : Fin (m + 4 - d.val)) : Fin (m + 3) :=
  ⟨if k.val = 0 then 0 else d.val + k.val - 1,
    by have := d.isLt; have := k.isLt; split_ifs <;> omega⟩

/-- Explicit value of `leftSubVert d k` in `ℕ`. -/
@[simp] theorem val_leftSubVert {m : ℕ} (d : Fin (m + 3)) (k : Fin (m + 4 - d.val)) :
    (leftSubVert d k).val = if k.val = 0 then 0 else d.val + k.val - 1 := by rfl

/-- Strict monotonicity of `leftSubVert` when `1 ≤ d.val`. -/
theorem leftSubVert_strictMono {m : ℕ} {d : Fin (m + 3)} (hd : 1 ≤ d.val) :
    StrictMono (leftSubVert d) := fun i j hij ↦ by
  have : i.val < j.val := hij; simp only [leftSubVert, Fin.lt_def]; split_ifs <;> omega

/-- Embedding of the right subpolygon `[d, 1, 2, ..., d-1]` into `Fin (m + 3)`, mapping base
`(0, 1)` to `(d, 1)`. -/
def rightSubVert {m : ℕ} (d : Fin (m + 3)) (k : Fin d.val) : Fin (m + 3) :=
  ⟨if k.val = 0 then d.val else k.val, by have := d.isLt; have := k.isLt; split_ifs <;> omega⟩

/-- Explicit value of `rightSubVert d k` in `ℕ`. -/
@[simp] theorem val_rightSubVert {m : ℕ} (d : Fin (m + 3)) (k : Fin d.val) :
    (rightSubVert d k).val = if k.val = 0 then d.val else k.val := by rfl

/-- Injectivity of `rightSubVert`. -/
theorem rightSubVert_injective {m : ℕ} (d : Fin (m + 3)) :
    Function.Injective (rightSubVert d) := fun i j hij ↦ by
  have h := congrArg Fin.val hij; have := i.isLt; have := j.isLt
  simp only [rightSubVert] at h; ext; split_ifs at h <;> omega

/-- `leftSubVert d` never hits vertex `1` when `1 < d.val`. -/
theorem leftSubVert_ne_one {m : ℕ} {d : Fin (m + 3)} (hd : 1 < d.val)
    (k : Fin (m + 4 - d.val)) : leftSubVert d k ≠ 1 := fun h ↦ by
  have hk := k.isLt; have h' := congrArg Fin.val h
  rw [val_one_fin_add_three] at h'; simp only [leftSubVert] at h'; split_ifs at h'; omega

/-- `rightSubVert d` never hits vertex `0` when `1 < d.val`. -/
theorem rightSubVert_ne_zero {m : ℕ} {d : Fin (m + 3)} (hd : 1 < d.val)
    (k : Fin d.val) : rightSubVert d k ≠ 0 := fun h ↦ by
  have h' := congrArg Fin.val h; rw [Fin.val_zero] at h'; simp only [rightSubVert] at h'
  split_ifs at h' <;> omega

/-- Pairs mapped from the left subpolygon never contain vertex `1`. -/
theorem map_leftSubVert_ne_one_mk {m : ℕ} {d : Fin (m + 3)} (hd : 1 < d.val)
    (a : Fin (m + 3)) (e : Sym2 (Fin (m + 4 - d.val))) : e.map (leftSubVert d) ≠ s(1, a) := by
  induction e using Sym2.ind with | _ u v =>
    intro h; rcases Sym2.eq_iff.mp h with ⟨hu, _⟩ | ⟨_, hv⟩
    · exact leftSubVert_ne_one hd u hu
    · exact leftSubVert_ne_one hd v hv

/-- Pairs mapped from the right subpolygon never contain vertex `0`. -/
theorem map_rightSubVert_ne_zero_mk {m : ℕ} {d : Fin (m + 3)} (hd : 1 < d.val)
    (a : Fin (m + 3)) (e : Sym2 (Fin d.val)) : e.map (rightSubVert d) ≠ s(0, a) := by
  induction e using Sym2.ind with | _ u v =>
    intro h; rcases Sym2.eq_iff.mp h with ⟨hu, _⟩ | ⟨_, hv⟩
    · exact rightSubVert_ne_zero hd u hu
    · exact rightSubVert_ne_zero hd v hv

/-- Non-diagonal pairs from the left and right subpolygons map to distinct pairs in
`Fin (m + 3)`. -/
theorem left_right_map_ne {m : ℕ} {d : Fin (m + 3)}
    {pL : Sym2 (Fin (m + 4 - d.val))} {pR : Sym2 (Fin d.val)}
    (hL : ¬ pL.IsDiag) (hR : ¬ pR.IsDiag) :
    pL.map (leftSubVert d) ≠ pR.map (rightSubVert d) := by
  obtain ⟨aL, bL, h1, rfl⟩ := exists_lt_mk_of_not_isDiag hL
  obtain ⟨aR, bR, h2, rfl⟩ := exists_lt_mk_of_not_isDiag hR
  intro h; rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff,
    Fin.ext_iff, Fin.ext_iff] at h
  have := aL.isLt; have := bL.isLt; have := aR.isLt; have := bR.isLt
  have : aL.val < bL.val := h1; have : aR.val < bR.val := h2
  simp only [leftSubVert, rightSubVert] at h; split_ifs at h <;> omega

/-- Pairs mapped from the left and right subpolygons never cross. -/
theorem left_right_not_cross {m : ℕ} {d : Fin (m + 3)}
    (pL : Sym2 (Fin (m + 4 - d.val))) (pR : Sym2 (Fin d.val)) :
    ¬ ChordsCross (pL.map (leftSubVert d)) (pR.map (rightSubVert d)) := by
  induction pL using Sym2.ind with | _ aL bL => induction pR using Sym2.ind with | _ aR bR =>
    rw [Sym2.map_mk, Sym2.map_mk, chordsCross_mk_iff]; dsimp only
    have := aL.isLt; have := bL.isLt; have := aR.isLt; have := bR.isLt
    simp only [Fin.lt_def, Fin.val_min, Fin.val_max, leftSubVert, rightSubVert]; split_ifs <;> omega

/-- `rightSubVert d` preserves and reflects `ChordsCross`. -/
theorem chordsCross_rightSubVert {m : ℕ} {d : Fin (m + 3)} {e₁ e₂ : Sym2 (Fin d.val)} :
    ChordsCross (e₁.map (rightSubVert d)) (e₂.map (rightSubVert d)) ↔ ChordsCross e₁ e₂ := by
  induction e₁ using Sym2.ind with | _ a c => induction e₂ using Sym2.ind with | _ b f =>
    rw [Sym2.map_mk, Sym2.map_mk, chordsCross_mk_iff, chordsCross_mk_iff]; dsimp only
    have := a.isLt; have := c.isLt; have := b.isLt; have := f.isLt
    simp only [Fin.lt_def, Fin.val_min, Fin.val_max, rightSubVert]; split_ifs <;> omega

/-- Adjacency of `0` and `d` (`1 < d.val`) in `δ.fullGraph`. -/
theorem fullGraph_adj_zero_iff {m : ℕ} (δ : ChordalDecomposition (m + 3))
    {d : Fin (m + 3)} (hd : 1 < d.val) :
    δ.fullGraph.Adj 0 d ↔ d.val = m + 2 ∨ s(0, d) ∈ δ.chords := by
  rw [fullGraph_adj, cycleGraph_adj_iff_val (by omega)
    (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)), Fin.val_zero]
  have := d.isLt
  exact ⟨fun h ↦ h.elim (fun _ ↦ Or.inl (by omega)) Or.inr,
    fun h ↦ h.elim (fun _ ↦ Or.inl (Or.inr ⟨rfl, by omega⟩)) Or.inr⟩

/-- Adjacency of `1` and `d` (`1 < d.val`) in `δ.fullGraph`. -/
theorem fullGraph_adj_one_iff {m : ℕ} (δ : ChordalDecomposition (m + 3))
    {d : Fin (m + 3)} (hd : 1 < d.val) :
    δ.fullGraph.Adj 1 d ↔ d.val = 2 ∨ s(1, d) ∈ δ.chords := by
  rw [fullGraph_adj, cycleGraph_adj_iff_val (by omega)
    (Fin.lt_def.mpr (by rw [val_one_fin_add_three]; omega)), val_one_fin_add_three]
  exact ⟨fun h ↦ h.elim (fun _ ↦ Or.inl (by omega)) Or.inr,
    fun h ↦ h.elim (fun _ ↦ Or.inl (Or.inl (by omega))) Or.inr⟩

/-- Every chord of `δ` distinct from `s(0, d)` lies either in the left subpolygon or in the right
subpolygon determined by an apex `d`. -/
theorem chords_partition_of_apex {m : ℕ} (δ : ChordalDecomposition (m + 3))
    {d : Fin (m + 3)} (hd : 1 < d.val) (h0 : δ.fullGraph.Adj 0 d) (h1 : δ.fullGraph.Adj 1 d)
    {x y : Fin (m + 3)} (hxy : x < y) (he : s(x, y) ∈ δ.chords) (hne0 : s(x, y) ≠ s(0, d)) :
    (x.val = 0 ∧ d.val ≤ y.val) ∨ d.val ≤ x.val ∨ (1 ≤ x.val ∧ y.val ≤ d.val) := by
  have hnc0 : ¬ (0 < x.val ∧ x.val < d.val ∧ d.val < y.val) := fun hc ↦ by
    rcases (fullGraph_adj_zero_iff δ hd).mp h0 with _ | h0ch
    · have := y.isLt; omega
    · exact δ.pairwise_noncrossing _ h0ch _ he ((chordsCross_mk_iff_of_lt
        (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)) hxy).mpr (Or.inl
          ⟨Fin.lt_def.mpr (by rw [Fin.val_zero]; exact hc.1),
            Fin.lt_def.mpr hc.2.1, Fin.lt_def.mpr hc.2.2⟩))
  have hnc1 : ¬ (x.val = 0 ∧ 1 < y.val ∧ y.val < d.val) := fun ⟨_, hy1, hyd⟩ ↦ by
    rcases (fullGraph_adj_one_iff δ hd).mp h1 with _ | h1ch
    · omega
    · exact δ.pairwise_noncrossing _ h1ch _ he ((chordsCross_mk_iff_of_lt
        (Fin.lt_def.mpr (by rw [val_one_fin_add_three]; omega)) hxy).mpr (Or.inr
          ⟨Fin.lt_def.mpr (by rw [val_one_fin_add_three]; omega),
            Fin.lt_def.mpr (by rw [val_one_fin_add_three]; exact hy1), Fin.lt_def.mpr hyd⟩))
  have : ¬ (x.val = 0 ∧ y.val = d.val) := fun ⟨hx, hy⟩ ↦ hne0 (by
    apply congrArg₂ Sym2.mk <;> (ext; simp [hx, hy]))
  have := (isPolygonChord_mk_iff_of_lt (by omega) hxy).mp (δ.isChord _ he)
  have : x.val < y.val := hxy; omega

/-- Every chordal decomposition on `m + 3` vertices admits a unique apex `d` (`1 < d.val`) forming
an oriented base region `(0, 1, d)` with base edge `0 → 1`. -/
theorem existsUnique_base_apex {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    ∃! d : Fin (m + 3), 1 < d.val ∧ δ.fullGraph.Adj 0 d ∧ δ.fullGraph.Adj 1 d := by
  have huniq : ∀ d₁ d₂ : Fin (m + 3), d₁ < d₂ →
      (1 < d₁.val ∧ δ.fullGraph.Adj 0 d₁ ∧ δ.fullGraph.Adj 1 d₁) →
      (1 < d₂.val ∧ δ.fullGraph.Adj 0 d₂ ∧ δ.fullGraph.Adj 1 d₂) → False := by
    intro d₁ d₂ hlt ⟨hd₁, h0₁, _⟩ ⟨hd₂, _, h1₂⟩
    have : d₁.val < d₂.val := hlt; have := d₂.isLt
    exact δ.pairwise_noncrossing _ (((fullGraph_adj_zero_iff δ hd₁).mp h0₁).resolve_left (by omega))
      _ (((fullGraph_adj_one_iff δ hd₂).mp h1₂).resolve_left (by omega))
      ((chordsCross_mk_iff_of_lt (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega))
        (Fin.lt_def.mpr (by rw [val_one_fin_add_three]; omega))).mpr
        (Or.inl ⟨Fin.lt_def.mpr (by rw [Fin.val_zero, val_one_fin_add_three]; omega),
          Fin.lt_def.mpr (by rw [val_one_fin_add_three]; exact hd₁), hlt⟩))
  suffices hex : ∃ d : Fin (m + 3), 1 < d.val ∧ δ.fullGraph.Adj 0 d ∧ δ.fullGraph.Adj 1 d by
    obtain ⟨d, hd⟩ := hex; refine ⟨d, hd, fun y hy ↦ ?_⟩
    rcases lt_trichotomy y d with h | rfl | h
    · exact (huniq y d h hy hd).elim
    · rfl
    · exact (huniq d y h hd hy).elim
  rcases m with _ | m'
  · exact ⟨⟨2, by omega⟩, by decide,
      (fullGraph_adj_zero_iff δ (by decide)).mpr (Or.inl rfl),
      (fullGraph_adj_one_iff δ (by decide)).mpr (Or.inl rfl)⟩
  · let C₀ := univ.filter fun v : Fin (m' + 4) ↦ s(0, v) ∈ δ.chords
    by_cases hC₀ : C₀.Nonempty
    · let d := C₀.min' hC₀
      have hd_mem : s(0, d) ∈ δ.chords := (mem_filter.mp (min'_mem C₀ hC₀)).2
      have hd_gt0 : (0 : Fin (m' + 4)) < d :=
        Fin.pos_iff_ne_zero.mpr fun h0 ↦ (δ.isChord _ hd_mem).1 (by rw [h0]; simp)
      have hd_ch := (isPolygonChord_mk_iff_of_lt (by omega) hd_gt0).mp (δ.isChord _ hd_mem)
      have hd_gt1 : 1 < d.val := by rw [Fin.val_zero] at hd_ch; omega
      refine ⟨d, hd_gt1, (fullGraph_adj_zero_iff δ hd_gt1).mpr (Or.inr hd_mem), ?_⟩
      rw [fullGraph_adj_one_iff δ hd_gt1]
      by_cases hd2 : d.val = 2
      · exact Or.inl hd2
      · refine Or.inr (δ.mem_chords_of_noncrossing ?_ fun c hc hcr ↦ ?_)
        · rw [isPolygonChord_mk_iff_of_lt (by omega)
            (Fin.lt_def.mpr (by rw [val_one_fin_add_three]; omega)), val_one_fin_add_three]
          have := d.isLt; omega
        · obtain ⟨x, y, hxy, rfl⟩ := exists_lt_mk_of_not_isDiag (δ.isChord _ hc).1
          have h1d_lt : (1 : Fin (m' + 4)) < d :=
            Fin.lt_def.mpr (by rw [val_one_fin_add_three]; omega)
          rcases (chordsCross_mk_iff_of_lt h1d_lt hxy).mp hcr with ⟨h1x, hxd, hdy⟩ | ⟨hx1, _, hyd⟩
          · exact δ.pairwise_noncrossing _ hd_mem _ hc ((chordsCross_mk_iff_of_lt hd_gt0 hxy).mpr
              (Or.inl ⟨lt_trans (Fin.lt_def.mpr
                (by rw [Fin.val_zero, val_one_fin_add_three]; omega)) h1x, hxd, hdy⟩))
          · have hx0 : x = 0 := by
              ext; have : x.val < (1 : Fin (m' + 4)).val := hx1
              rw [val_one_fin_add_three, Fin.val_zero] at *; omega
            subst hx0; exact not_lt_of_ge (min'_le C₀ y (mem_filter.mpr ⟨mem_univ _, hc⟩)) hyd
    · let d : Fin (m' + 4) := ⟨m' + 3, by omega⟩
      have hd_gt1 : 1 < d.val := by change 1 < m' + 3; omega
      refine ⟨d, hd_gt1, (fullGraph_adj_zero_iff δ hd_gt1).mpr (Or.inl rfl), ?_⟩
      rw [fullGraph_adj_one_iff δ hd_gt1]
      refine Or.inr (δ.mem_chords_of_noncrossing ?_ fun c hc hcr ↦ ?_)
      · rw [isPolygonChord_mk_iff_of_lt (by omega)
          (Fin.lt_def.mpr (by rw [val_one_fin_add_three]; omega)), val_one_fin_add_three]
        change 1 + 1 < m' + 3 ∧ _; omega
      · obtain ⟨x, y, hxy, rfl⟩ := exists_lt_mk_of_not_isDiag (δ.isChord _ hc).1
        have h1d_lt : (1 : Fin (m' + 4)) < d :=
          Fin.lt_def.mpr (by rw [val_one_fin_add_three]; omega)
        rcases (chordsCross_mk_iff_of_lt h1d_lt hxy).mp hcr with ⟨_, _, hdy⟩ | ⟨hx1, _, _⟩
        · have := y.isLt; have : m' + 3 < y.val := hdy; omega
        · have hx0 : x = 0 := by
            ext; have : x.val < (1 : Fin (m' + 4)).val := hx1
            rw [val_one_fin_add_three, Fin.val_zero] at *; omega
          subst hx0; exact hC₀ ⟨y, mem_filter.mpr ⟨mem_univ _, hc⟩⟩

/-- Computable selection of the unique apex `d` (`1 < d.val`) forming the base region
`(0, 1, d)`. -/
def baseApex {m : ℕ} (δ : ChordalDecomposition (m + 3)) : Fin (m + 3) :=
  (univ.filter fun d : Fin (m + 3) ↦ 1 < d.val ∧ δ.fullGraph.Adj 0 d ∧ δ.fullGraph.Adj 1 d).min'
    (let ⟨d, hd, _⟩ := existsUnique_base_apex δ; ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩⟩)

/-- Defining property of `δ.baseApex`. -/
theorem baseApex_spec {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    1 < δ.baseApex.val ∧ δ.fullGraph.Adj 0 δ.baseApex ∧ δ.fullGraph.Adj 1 δ.baseApex :=
  (mem_filter.mp (min'_mem
    (univ.filter fun d : Fin (m + 3) ↦ 1 < d.val ∧ δ.fullGraph.Adj 0 d ∧ δ.fullGraph.Adj 1 d)
    (let ⟨d, hd, _⟩ := existsUnique_base_apex δ; ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩⟩))).2

/-- Uniqueness characterization of `δ.baseApex`. -/
theorem eq_baseApex_iff {m : ℕ} (δ : ChordalDecomposition (m + 3)) (d : Fin (m + 3)) :
    d = δ.baseApex ↔ 1 < d.val ∧ δ.fullGraph.Adj 0 d ∧ δ.fullGraph.Adj 1 d :=
  ⟨fun h ↦ h ▸ δ.baseApex_spec, fun hd ↦ by
    have hu := (existsUnique_base_apex δ).choose_spec.2
    exact (hu d hd).trans (hu δ.baseApex δ.baseApex_spec).symm⟩

/-- Four-way classification of `δ.baseApex`: terminal triangle (`m = 0`), internal split `(a)`,
left-boundary split `(b^L)`, or right-boundary split `(b^R)`. -/
theorem baseApex_cases {m : ℕ} (δ : ChordalDecomposition (m + 3)) :
    (m = 0 ∧ δ.baseApex.val = 2) ∨
    (2 < δ.baseApex.val ∧ δ.baseApex.val < m + 2 ∧
      s(0, δ.baseApex) ∈ δ.chords ∧ s(1, δ.baseApex) ∈ δ.chords) ∨
    (1 ≤ m ∧ δ.baseApex.val = m + 2 ∧
      s(0, δ.baseApex) ∉ δ.chords ∧ s(1, δ.baseApex) ∈ δ.chords) ∨
    (1 ≤ m ∧ δ.baseApex.val = 2 ∧
      s(0, δ.baseApex) ∈ δ.chords ∧ s(1, δ.baseApex) ∉ δ.chords) := by
  obtain ⟨hd, h0, h1⟩ := δ.baseApex_spec
  have h0' := (fullGraph_adj_zero_iff δ hd).mp h0; have h1' := (fullGraph_adj_one_iff δ hd).mp h1
  have := δ.baseApex.isLt
  rcases eq_or_ne m 0 with rfl | hm
  · exact Or.inl ⟨rfl, by omega⟩
  · by_cases hd2 : δ.baseApex.val = 2
    · refine Or.inr (Or.inr (Or.inr ⟨by omega, hd2, h0'.resolve_left (by omega), fun hc ↦ ?_⟩))
      have := (isPolygonChord_mk_iff_of_lt (by omega)
        (Fin.lt_def.mpr (by rw [val_one_fin_add_three]; omega))).mp (δ.isChord _ hc)
      rw [val_one_fin_add_three] at this; omega
    · by_cases hdm : δ.baseApex.val = m + 2
      · refine Or.inr (Or.inr (Or.inl ⟨by omega, hdm, fun hc ↦ ?_, h1'.resolve_left hd2⟩))
        have := (isPolygonChord_mk_iff_of_lt (by omega)
          (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega))).mp (δ.isChord _ hc)
        rw [Fin.val_zero] at this; omega
      · exact Or.inr (Or.inl ⟨by omega, by omega, h0'.resolve_left hdm, h1'.resolve_left hd2⟩)

end ChordalDecomposition

end Papers.arxiv_2603_08757

end
