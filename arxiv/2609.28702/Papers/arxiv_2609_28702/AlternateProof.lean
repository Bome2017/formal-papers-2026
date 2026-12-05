module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Aboulker, Martin Milanič, Peter
   Muršič, Miguel A. Pizaña, "There are no nontrivial chordal square-complementary graphs",
   arXiv:2609.28702, https://arxiv.org/abs/2609.28702. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28702.Defs
public import Papers.arxiv_2609_28702.RadiusDiameter
public import PaperLib.Combinatorics.SimpleGraph.ChordalMetric

import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Alternate Proof That No Nontrivial Chordal Graph Is Square-Complementary

Formalization under standard Lean axioms of Section 4 of
`chordal-squco.tex` (`arXiv:2609.28702`): connecting the three
cited external/background results (`thm:chordal-radius-diameter`, `lem:minimal-separators`, and
`thm:Dirac`) to `PaperLib.Combinatorics.SimpleGraph.ChordalMetric`, and carrying out the
minimal-separator five-part partition proof that no finite nontrivial square-complementary simple
graph is chordal.

## Main declarations

- `Papers.arxiv_2609_28702.chordal_two_mul_radius_sub_two_le_diam`:
  Chang–Nemhauser bound `2 * r(G) - 2 ≤ d(G)` for finite connected chordal graphs.
- `Papers.arxiv_2609_28702.isMinimalSeparator_iff_exists_two_components`:
  component characterization of minimal separators via two distinct full components of `G - S`.
- `Papers.arxiv_2609_28702.chordal_isClique_of_isMinimalSeparator`:
  Dirac's theorem that every minimal separator of a chordal graph is a clique.
- `Papers.arxiv_2609_28702.not_isChordal_of_isSquco_alt`:
  alternate proof that no finite nontrivial square-complementary graph is chordal.
- `Papers.arxiv_2609_28702.not_isChordal_cycleGraph_seven_alt`:
  concrete non-vacuity sanity check on `cycleGraph 7`.

## Source correspondence

- `chordal-squco.tex` (Section 4, lines 269–368,
  and the alternate proof of `\label{thm:nochordal}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28702

open SimpleGraph

/-! ### 1. Section 4 Bridge Theorems -/

section Bridges

/-- Chang–Nemhauser radius–diameter inequality: every finite connected chordal simple graph `G`
satisfies `2 * G.radius.toNat - 2 ≤ G.diam`. -/
theorem chordal_two_mul_radius_sub_two_le_diam {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.IsChordal) : 2 * G.radius.toNat - 2 ≤ G.diam :=
  hG.two_mul_radius_toNat_sub_two_le_diam hconn

/-- Component characterization of minimal separators: `S` is a minimal separator of `G` if and
only if `G - S` has two distinct connected components whose external neighborhoods in `G` both
equal `S`. -/
theorem isMinimalSeparator_iff_exists_two_components {V : Type*} {G : SimpleGraph V}
    {S : Set V} :
    G.IsMinimalSeparator S ↔
      ∃ C D : (G.induce Sᶜ).ConnectedComponent,
        C ≠ D ∧
        G.externalNeighborSet (Subtype.val '' C.supp) = S ∧
        G.externalNeighborSet (Subtype.val '' D.supp) = S :=
  isMinimalSeparator_iff_exists_two_connectedComponent

/-- Dirac's minimal-separator theorem: every minimal separator of a chordal simple graph is a
clique. -/
theorem chordal_isClique_of_isMinimalSeparator {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChordal) {S : Set V} (hS : G.IsMinimalSeparator S) : G.IsClique S :=
  hG.isClique_of_isMinimalSeparator hS

end Bridges

/-! ### 2. Metric Layer, Separator Partition, and `H`-Adjacency Helpers -/

section Helpers

private lemma dist_getVert_eq {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have h1 : G.dist u (p.getVert i) ≤ i := by
    have htake : (p.take i).length ≤ i := (Walk.take_length p i).trans_le (min_le_left _ _)
    exact (G.dist_le (p.take i)).trans htake
  have h2 : G.dist (p.getVert i) v ≤ p.length - i := by
    simpa [Walk.drop_length] using G.dist_le (p.drop i)
  have htri : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v :=
    hconn.dist_triangle
  omega

private lemma dist_diff_le_one_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (u : V) {x y : V} (hxy : G.Adj x y) :
    G.dist u x ≤ G.dist u y + 1 ∧ G.dist u y ≤ G.dist u x + 1 := by
  have h1 : G.dist u x ≤ G.dist u y + G.dist y x := hconn.dist_triangle
  have h2 : G.dist u y ≤ G.dist u x + G.dist x y := hconn.dist_triangle
  have hd : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hxy
  have hd' : G.dist y x = 1 := dist_eq_one_iff_adj.mpr hxy.symm
  omega

private lemma exists_adj_dist_sub_one {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (u : V) {i : ℕ} (hi : 1 ≤ i) {x : V} (hx : G.dist u x = i) :
    ∃ y : V, G.dist u y = i - 1 ∧ G.Adj y x := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u x
  have hlen : p.length = i := hp.trans hx
  have hnp : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  refine ⟨p.penultimate, ?_, p.adj_penultimate hnp⟩
  have hdrop : (p.dropLast).length = i - 1 := by rw [Walk.length_dropLast]; omega
  have hle : G.dist u p.penultimate ≤ i - 1 := by simpa [hdrop] using G.dist_le p.dropLast
  have hge := (dist_diff_le_one_of_adj hconn u (p.adj_penultimate hnp)).2
  omega

private lemma mem_of_walk_notMem_externalNeighborSet {V : Type*} {G : SimpleGraph V}
    {C : Set V} {x y : V} (p : G.Walk x y) (hx : x ∈ C)
    (hp : ∀ w ∈ p.support, w ∉ G.externalNeighborSet C) : y ∈ C := by
  induction p with
  | nil => exact hx
  | @cons a b c hab q ih =>
    have hb : b ∈ C := by
      by_contra hbC
      exact hp b (by simp) (G.mem_externalNeighborSet_iff.mpr ⟨hbC, a, hx, hab⟩)
    exact ih hb fun w hw ↦ hp w (by simp [hw])

private lemma exists_mem_support_externalNeighborSet_of_mem_of_notMem {V : Type*}
    {G : SimpleGraph V} {C : Set V} {x y : V} (p : G.Walk x y) (hx : x ∈ C) (hy : y ∉ C) :
    ∃ s ∈ p.support, s ∈ G.externalNeighborSet C := by
  by_contra! hno
  exact hy (mem_of_walk_notMem_externalNeighborSet p hx hno)

private lemma externalNeighborSet_component_subset {V : Type*} {G : SimpleGraph V} {S : Set V}
    (K : (G.induce Sᶜ).ConnectedComponent) :
    G.externalNeighborSet (Subtype.val '' K.supp) ⊆ S := by
  intro x hx
  obtain ⟨hxK, y, ⟨y', hy'K, rfl⟩, hyx⟩ := G.mem_externalNeighborSet_iff.mp hx
  by_contra hxS
  have hadj : (G.induce Sᶜ).Adj y' ⟨x, hxS⟩ := hyx
  exact hxK ⟨⟨x, hxS⟩, K.mem_supp_of_adj_mem_supp hy'K hadj, rfl⟩

private lemma one_le_edistToSet_of_notMem {V : Type*} {G : SimpleGraph V} {S : Set V} {w : V}
    (hw : w ∉ S) : (1 : ℕ∞) ≤ G.edistToSet w S := by
  rw [le_edistToSet_iff]
  intro y hy
  exact Order.one_le_iff_pos.mpr (G.edist_pos_of_ne fun h ↦ hw (h ▸ hy))

private lemma edistToSet_add_edistToSet_le_edist {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {C : Set V} {x y : V} (hx : x ∈ C) (hy : y ∉ C) :
    G.edistToSet x (G.externalNeighborSet C) + G.edistToSet y (G.externalNeighborSet C) ≤
      G.edist x y := by
  classical
  obtain ⟨q, hq⟩ := (hconn x y).exists_walk_length_eq_edist
  obtain ⟨s, hs, hsS⟩ := exists_mem_support_externalNeighborSet_of_mem_of_notMem q hx hy
  have h1 : G.edistToSet x (G.externalNeighborSet C) ≤ ((q.takeUntil s hs).length : ℕ∞) :=
    (G.edistToSet_le_of_mem hsS).trans (q.takeUntil s hs).edist_le
  have h2 : G.edistToSet y (G.externalNeighborSet C) ≤ ((q.dropUntil s hs).length : ℕ∞) := by
    calc G.edistToSet y (G.externalNeighborSet C)
        ≤ G.edist y s := G.edistToSet_le_of_mem hsS
      _ = G.edist s y := G.edist_comm
      _ ≤ ((q.dropUntil s hs).length : ℕ∞) := (q.dropUntil s hs).edist_le
  have hlen : (q.takeUntil s hs).length + (q.dropUntil s hs).length = q.length := by
    rw [← Walk.length_append, Walk.take_spec]
  calc G.edistToSet x (G.externalNeighborSet C) + G.edistToSet y (G.externalNeighborSet C)
      ≤ ((q.takeUntil s hs).length : ℕ∞) + ((q.dropUntil s hs).length : ℕ∞) := add_le_add h1 h2
    _ = (q.length : ℕ∞) := by exact_mod_cast hlen
    _ = G.edist x y := hq

private lemma not_adj_compl_graphPower_two_of_edistToSet_eq_one {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : G.IsClique S) {x y : V} (hxS : x ∉ S) (hx1 : G.edistToSet x S = 1)
    (hyS : y ∈ S) : ¬ ((G.graphPower 2)ᶜ).Adj x y := by
  have hex : ∃ z ∈ S, G.Adj x z := by
    by_contra! hno
    have h2le : (2 : ℕ∞) ≤ G.edistToSet x S := by
      rw [le_edistToSet_iff]
      intro z hz
      have hnot : ¬ G.edist x z ≤ 1 := by
        rw [edist_le_one_iff_adj_or_eq]
        rintro (hadj | rfl)
        · exact hno z hz hadj
        · exact hxS hz
      have hlt : ((1 : ℕ) : ℕ∞) < G.edist x z := lt_of_not_ge hnot
      simpa [one_add_one_eq_two] using Order.add_one_le_of_lt hlt
    rw [hx1] at h2le
    exact absurd h2le (by decide)
  obtain ⟨z, hzS, hxz⟩ := hex
  have hxy2 : G.edist x y ≤ 2 := by
    rcases eq_or_ne z y with rfl | hzy
    · exact (edist_eq_one_iff_adj.mpr hxz).le.trans (by decide)
    · have hzy_adj : G.Adj z y := hS hzS hyS hzy
      have hed1 : G.edist x z ≤ 1 := (edist_eq_one_iff_adj.mpr hxz).le
      have hed2 : G.edist z y ≤ 1 := (edist_eq_one_iff_adj.mpr hzy_adj).le
      calc G.edist x y ≤ G.edist x z + G.edist z y := G.edist_triangle
        _ ≤ 1 + 1 := add_le_add hed1 hed2
        _ = 2 := one_add_one_eq_two
  rw [compl_graphPower_two_adj_iff]
  intro h3
  exact absurd (h3.trans hxy2) (by decide)

private def cycleGraphFourEmbedding {V : Type*} {H : SimpleGraph V} {A₂ B₂ : Set V}
    {a a' b b' : V} (ha : a ∈ A₂) (ha' : a' ∈ A₂) (hb : b ∈ B₂) (hb' : b' ∈ B₂)
    (haa' : a ≠ a') (hbb' : b ≠ b') (hnaa' : ¬ H.Adj a a') (hnbb' : ¬ H.Adj b b')
    (hcomp : H.IsCompleteBetween A₂ B₂) : cycleGraph 4 ↪g H where
  toFun := ![a, b, a', b']
  inj' := by
    have hdisj := hcomp.disjoint
    have hne {x : V} (hx : x ∈ A₂) {y : V} (hy : y ∈ B₂) : x ≠ y := fun h ↦
      Set.disjoint_left.mp hdisj hx (h ▸ hy)
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij (hne ha hb)
      | exact absurd hij (hne ha hb).symm
      | exact absurd hij (hne ha hb')
      | exact absurd hij (hne ha hb').symm
      | exact absurd hij (hne ha' hb)
      | exact absurd hij (hne ha' hb).symm
      | exact absurd hij (hne ha' hb')
      | exact absurd hij (hne ha' hb').symm
      | exact absurd hij haa'
      | exact absurd hij haa'.symm
      | exact absurd hij hbb'
      | exact absurd hij hbb'.symm
  map_rel_iff' {i j} := by
    have hab : H.Adj a b := hcomp ha hb
    have hab' : H.Adj a b' := hcomp ha hb'
    have ha'b : H.Adj a' b := hcomp ha' hb
    have ha'b' : H.Adj a' b' := hcomp ha' hb'
    change H.Adj (![a, b, a', b'] i) (![a, b, a', b'] j) ↔ (cycleGraph 4).Adj i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact iff_of_false (H.loopless.irrefl _) (by decide)
      | exact iff_of_false hnaa' (by decide)
      | exact iff_of_false (fun h ↦ hnaa' h.symm) (by decide)
      | exact iff_of_false hnbb' (by decide)
      | exact iff_of_false (fun h ↦ hnbb' h.symm) (by decide)
      | exact iff_of_true hab (by decide)
      | exact iff_of_true hab.symm (by decide)
      | exact iff_of_true hab' (by decide)
      | exact iff_of_true hab'.symm (by decide)
      | exact iff_of_true ha'b (by decide)
      | exact iff_of_true ha'b.symm (by decide)
      | exact iff_of_true ha'b' (by decide)
      | exact iff_of_true ha'b'.symm (by decide)

private lemma eccent_le_two_of_partition {V : Type*} [Nontrivial V] {H : SimpleGraph V}
    (hHconn : H.Connected) {X₂ X₁ S Y₁ Y₂ : Set V}
    (hpart : ∀ z : V, z ∈ X₂ ∨ z ∈ X₁ ∨ z ∈ S ∨ z ∈ Y₁ ∨ z ∈ Y₂)
    (hclique : H.IsClique X₂) (hX₂Y : H.IsCompleteBetween X₂ (Y₁ ∪ Y₂))
    (hX₁Y₂ : H.IsCompleteBetween X₁ Y₂) (hSindep : H.IsIndepSet S)
    (hSX₁ : H.IsAntiCompleteBetween S X₁) (hSY₁ : H.IsAntiCompleteBetween S Y₁)
    (hY₂ne : Y₂.Nonempty) {c : V} (hc : c ∈ X₂) : H.eccent c ≤ 2 := by
  rw [isIndepSet_iff] at hSindep
  rw [eccent_le_iff]
  intro z
  rcases hpart z with hz | hz | hz | hz | hz
  · rcases eq_or_ne c z with rfl | hne
    · simp
    · exact (edist_eq_one_iff_adj.mpr (hclique hc hz hne)).le.trans (by decide)
  · obtain ⟨b, hb⟩ := hY₂ne
    have hcb : H.Adj c b := hX₂Y hc (Or.inr hb)
    have hbz : H.Adj b z := (hX₁Y₂ hz hb).symm
    have hlen := (Walk.cons hcb (Walk.cons hbz Walk.nil) : H.Walk c z).edist_le
    simpa [one_add_one_eq_two] using hlen
  · obtain ⟨z', hz'⟩ := exists_ne z
    obtain ⟨y, hzy⟩ := (hHconn z z').nonempty_neighborSet_left hz'.symm
    have hy_or : y ∈ X₂ ∨ y ∈ Y₂ := by
      rcases hpart y with hy | hy | hy | hy | hy
      · exact Or.inl hy
      · exact absurd hzy ((isAntiCompleteBetween_iff.mp hSX₁) hz hy)
      · exact absurd hzy (hSindep hz hy (H.ne_of_adj hzy))
      · exact absurd hzy ((isAntiCompleteBetween_iff.mp hSY₁) hz hy)
      · exact Or.inr hy
    rcases hy_or with hy | hy
    · rcases eq_or_ne c y with rfl | hcy
      · exact (edist_eq_one_iff_adj.mpr hzy.symm).le.trans (by decide)
      · have hcy_adj : H.Adj c y := hclique hc hy hcy
        have hlen := (Walk.cons hcy_adj (Walk.cons hzy.symm Walk.nil) : H.Walk c z).edist_le
        simpa [one_add_one_eq_two] using hlen
    · have hcy_adj : H.Adj c y := hX₂Y hc (Or.inr hy)
      have hlen := (Walk.cons hcy_adj (Walk.cons hzy.symm Walk.nil) : H.Walk c z).edist_le
      simpa [one_add_one_eq_two] using hlen
  · exact (edist_eq_one_iff_adj.mpr (hX₂Y hc (Or.inl hz))).le.trans (by decide)
  · exact (edist_eq_one_iff_adj.mpr (hX₂Y hc (Or.inr hz))).le.trans (by decide)

end Helpers

/-! ### 3. Alternate Proof of Non-Chordality and Concrete Witness -/

section AlternateProof

/-- Every finite nontrivial square-complementary graph is non-chordal (alternate proof via the
Chang–Nemhauser inequality, Dirac's theorem, and a five-part separator partition). -/
theorem not_isChordal_of_isSquco_alt {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : IsSquco G) : ¬ G.IsChordal := by
  classical
  intro hchord
  obtain ⟨hconn, hrad3, hdiam_or⟩ := hG.connected_radius_diam
  have hcn := chordal_two_mul_radius_sub_two_le_diam hconn hchord
  rw [hrad3] at hcn
  have hdiam4 : G.diam = 4 := by
    rcases hdiam_or with h3 | h4
    · omega
    · exact h4
  have hediam4 : G.ediam = 4 := by
    rw [← natCast_diam_eq_ediam_iff.mpr hconn.ediam_ne_top, hdiam4]
    rfl
  obtain ⟨u, v, huv_dist⟩ := G.exists_dist_eq_diam
  rw [hdiam4] at huv_dist
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hp_len : p.length = 4 := hp.trans huv_dist
  let L : ℕ → Set V := fun i ↦ {w : V | G.dist u w = i}
  have hdist_le4 : ∀ w : V, G.dist u w ≤ 4 := fun w ↦
    hdiam4 ▸ dist_le_diam hconn.ediam_ne_top
  have hp_mem : ∀ i ≤ 4, p.getVert i ∈ L i := fun i hi ↦
    dist_getVert_eq hconn p hp (hp_len ▸ hi)
  have hL34_v : v ∈ L 3 ∪ L 4 := Or.inr huv_dist
  let G' := G.induce (L 3 ∪ L 4)
  let C₀ : G'.ConnectedComponent := G'.connectedComponentMk ⟨v, hL34_v⟩
  let C : Set V := Subtype.val '' C₀.supp
  let S : Set V := G.externalNeighborSet C
  have hvC : v ∈ C := ⟨⟨v, hL34_v⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
  have hC_sub34 : C ⊆ L 3 ∪ L 4 := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have hS_sub2 : S ⊆ L 2 := by
    intro x hxS
    obtain ⟨hxC, y, hyC, hyx⟩ := G.mem_externalNeighborSet_iff.mp hxS
    have hy34 : G.dist u y = 3 ∨ G.dist u y = 4 := hC_sub34 hyC
    have hx_not34 : x ∉ L 3 ∪ L 4 := by
      intro hx34
      obtain ⟨y', hy'C, rfl⟩ := hyC
      have hadj' : G'.Adj y' ⟨x, hx34⟩ := hyx
      exact hxC ⟨⟨x, hx34⟩, C₀.mem_supp_of_adj_mem_supp hy'C hadj', rfl⟩
    have hx_le4 : G.dist u x ≤ 4 := hdist_le4 x
    have hdiff := (dist_diff_le_one_of_adj hconn u hyx).1
    have hx_ne3 : G.dist u x ≠ 3 := fun h ↦ hx_not34 (Or.inl h)
    have hx_ne4 : G.dist u x ≠ 4 := fun h ↦ hx_not34 (Or.inr h)
    change G.dist u x = 2
    omega
  have hC_disj_S : Disjoint C S := G.disjoint_externalNeighborSet C
  have hC_sub_Sc : C ⊆ Sᶜ := hC_disj_S.subset_compl_right
  have hvS : v ∉ S := hC_sub_Sc hvC
  have huS : u ∉ S := fun huS ↦ by
    have hu2 : G.dist u u = 2 := hS_sub2 huS
    simp at hu2
  have h34_sub_Sc : L 3 ∪ L 4 ⊆ Sᶜ := fun x hx34 hxS ↦ by
    have hx2 : G.dist u x = 2 := hS_sub2 hxS
    rcases hx34 with hx3 | hx4
    · have h3 : G.dist u x = 3 := hx3; omega
    · have h4 : G.dist u x = 4 := hx4; omega
  let C_comp : (G.induce Sᶜ).ConnectedComponent := (G.induce Sᶜ).connectedComponentMk ⟨v, hvS⟩
  let D_comp : (G.induce Sᶜ).ConnectedComponent := (G.induce Sᶜ).connectedComponentMk ⟨u, huS⟩
  have hC_supp : Subtype.val '' C_comp.supp = C := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨y, hyS⟩, hy_supp, rfl⟩
      rw [ConnectedComponent.mem_supp_iff, eq_comm, ConnectedComponent.eq] at hy_supp
      obtain ⟨q⟩ := hy_supp
      let q' : G.Walk v y := q.map (Embedding.induce Sᶜ).toHom
      refine mem_of_walk_notMem_externalNeighborSet q' hvC ?_
      intro w hw hwS
      have hw' : w ∈ (q.map (Embedding.induce Sᶜ).toHom).support := hw
      rw [Walk.support_map, List.mem_map] at hw'
      obtain ⟨z, -, rfl⟩ := hw'
      exact z.2 hwS
    · intro y hyC
      obtain ⟨y', hy'C, rfl⟩ := hyC
      have hreach' : G'.Reachable ⟨v, hL34_v⟩ y' := by
        rw [ConnectedComponent.mem_supp_iff, eq_comm, ConnectedComponent.eq] at hy'C
        exact hy'C
      let ι : G' →g G.induce Sᶜ :=
        { toFun := fun x ↦ ⟨x.1, h34_sub_Sc x.2⟩
          map_rel' := id }
      refine ⟨⟨y'.1, h34_sub_Sc y'.2⟩, ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff, eq_comm, ConnectedComponent.eq]
      exact hreach'.map ι
  have hCD_ne : C_comp ≠ D_comp := by
    intro hEq
    have huC : u ∈ C :=
      hC_supp ▸ ⟨⟨u, huS⟩, hEq ▸ ConnectedComponent.connectedComponentMk_mem, rfl⟩
    rcases hC_sub34 huC with hu3 | hu4
    · have h3 : G.dist u u = 3 := hu3; simp at h3
    · have h4 : G.dist u u = 4 := hu4; simp at h4
  have hNC : G.externalNeighborSet (Subtype.val '' C_comp.supp) = S := by rw [hC_supp]
  have hND : G.externalNeighborSet (Subtype.val '' D_comp.supp) = S := by
    refine Set.Subset.antisymm (externalNeighborSet_component_subset D_comp) fun w hwS ↦ ?_
    have hw_notD : w ∉ Subtype.val '' D_comp.supp := by
      rintro ⟨⟨x, hxS⟩, -, rfl⟩
      exact hxS hwS
    have hw2 : G.dist u w = 2 := hS_sub2 hwS
    obtain ⟨z, hz1, hzw⟩ := exists_adj_dist_sub_one hconn u (by decide) hw2
    have hzS : z ∉ S := fun hzS ↦ by
      have hz2 : G.dist u z = 2 := hS_sub2 hzS
      omega
    have huz : G.Adj u z := dist_eq_one_iff_adj.mp hz1
    have hadj_sc : (G.induce Sᶜ).Adj ⟨u, huS⟩ ⟨z, hzS⟩ := huz
    have hzD : z ∈ Subtype.val '' D_comp.supp :=
      ⟨⟨z, hzS⟩, D_comp.mem_supp_of_adj_mem_supp ConnectedComponent.connectedComponentMk_mem
        hadj_sc, rfl⟩
    exact G.mem_externalNeighborSet_iff.mpr ⟨hw_notD, z, hzD, hzw⟩
  have hS_minsep : G.IsMinimalSeparator S :=
    isMinimalSeparator_iff_exists_two_components.mpr ⟨C_comp, D_comp, hCD_ne, hNC, hND⟩
  have hS_clique : G.IsClique S := chordal_isClique_of_isMinimalSeparator hchord hS_minsep
  let A : ℕ → Set V := fun i ↦ {w ∈ C | G.edistToSet w S = i}
  let B : ℕ → Set V := fun i ↦ {w ∈ (C ∪ S)ᶜ | G.edistToSet w S = i}
  have hCL3_exS : ∀ w ∈ C ∩ L 3, ∃ y ∈ S, G.Adj w y := by
    rintro w ⟨hwC, hw3⟩
    obtain ⟨y, hy2, hyw⟩ := exists_adj_dist_sub_one hconn u (by decide : 1 ≤ 3) hw3
    have hyC : y ∉ C := fun hyC ↦ by
      rcases hC_sub34 hyC with hy3 | hy4
      · have h3 : G.dist u y = 3 := hy3; omega
      · have h4 : G.dist u y = 4 := hy4; omega
    exact ⟨y, G.mem_externalNeighborSet_iff.mpr ⟨hyC, w, hwC, hyw.symm⟩, hyw.symm⟩
  have hS_le_dist : ∀ {w : V} {k : ℕ}, k ≥ 2 → G.dist u w = k →
      ((k - 2 : ℕ) : ℕ∞) ≤ G.edistToSet w S := by
    intro w k hk hw
    rw [le_edistToSet_iff]
    intro y hyS
    have hy2 : G.dist u y = 2 := hS_sub2 hyS
    have htri : G.dist u w ≤ G.dist u y + G.dist y w := hconn.dist_triangle
    have hnat : k - 2 ≤ G.dist w y := by rw [SimpleGraph.dist_comm]; omega
    rw [← (hconn w y).coe_dist_eq_edist]
    exact Nat.cast_le.mpr hnat
  have hA1_eq : A 1 = C ∩ L 3 := by
    ext w
    refine ⟨fun ⟨hwC, hw1⟩ ↦ ⟨hwC, ?_⟩, fun ⟨hwC, hw3⟩ ↦ ⟨hwC, ?_⟩⟩
    · rcases hC_sub34 hwC with hw3 | hw4
      · exact hw3
      · have h2le := hS_le_dist (by decide : 2 ≤ 4) hw4
        rw [hw1] at h2le
        exact absurd h2le (by decide)
    · have h1le := hS_le_dist (by decide : 2 ≤ 3) hw3
      obtain ⟨y, hyS, hwy⟩ := hCL3_exS w ⟨hwC, hw3⟩
      have hle1 : G.edistToSet w S ≤ 1 :=
        (G.edistToSet_le_of_mem hyS).trans (edist_eq_one_iff_adj.mpr hwy).le
      exact le_antisymm hle1 (by simpa using h1le)
  have hA2_eq : A 2 = C ∩ L 4 := by
    ext w
    refine ⟨fun ⟨hwC, hw2⟩ ↦ ⟨hwC, ?_⟩, fun ⟨hwC, hw4⟩ ↦ ⟨hwC, ?_⟩⟩
    · rcases hC_sub34 hwC with hw3 | hw4
      · obtain ⟨y, hyS, hwy⟩ := hCL3_exS w ⟨hwC, hw3⟩
        have hle1 : G.edistToSet w S ≤ 1 :=
          (G.edistToSet_le_of_mem hyS).trans (edist_eq_one_iff_adj.mpr hwy).le
        rw [hw2] at hle1
        exact absurd hle1 (by decide)
      · exact hw4
    · have h2le := hS_le_dist (by decide : 2 ≤ 4) hw4
      obtain ⟨z, hz3, hzw⟩ := exists_adj_dist_sub_one hconn u (by decide : 1 ≤ 4) hw4
      have hzC : z ∈ C := by
        obtain ⟨w', hw'C, rfl⟩ := hwC
        have hadj' : G'.Adj w' ⟨z, Or.inl hz3⟩ := hzw.symm
        exact ⟨⟨z, Or.inl hz3⟩, C₀.mem_supp_of_adj_mem_supp hw'C hadj', rfl⟩
      obtain ⟨y, hyS, hzy⟩ := hCL3_exS z ⟨hzC, hz3⟩
      have hle2 : G.edistToSet w S ≤ 2 := by
        calc G.edistToSet w S ≤ G.edist w y := G.edistToSet_le_of_mem hyS
          _ ≤ G.edist w z + G.edist z y := G.edist_triangle
          _ ≤ 1 + 1 := add_le_add (edist_eq_one_iff_adj.mpr hzw.symm).le
              (edist_eq_one_iff_adj.mpr hzy).le
          _ = 2 := one_add_one_eq_two
      exact le_antisymm hle2 (by simpa using h2le)
  let v₃ := p.getVert 3
  let v₂ := p.getVert 2
  let v₁ := p.getVert 1
  have hv₃L : v₃ ∈ L 3 := hp_mem 3 (by decide)
  have hv₂L : v₂ ∈ L 2 := hp_mem 2 (by decide)
  have hv₁L : v₁ ∈ L 1 := hp_mem 1 (by decide)
  have hv₄eq : p.getVert 4 = v := hp_len ▸ p.getVert_length
  have hv₃v : G.Adj v₃ v := hv₄eq ▸ p.adj_getVert_succ (by omega : 3 < p.length)
  have hv₂v₃ : G.Adj v₂ v₃ := p.adj_getVert_succ (by omega : 2 < p.length)
  have hv₁v₂ : G.Adj v₁ v₂ := p.adj_getVert_succ (by omega : 1 < p.length)
  have hv₃C : v₃ ∈ C :=
    ⟨⟨v₃, Or.inl hv₃L⟩, C₀.mem_supp_of_adj_mem_supp ConnectedComponent.connectedComponentMk_mem
      (hv₃v.symm : G'.Adj ⟨v, hL34_v⟩ ⟨v₃, Or.inl hv₃L⟩), rfl⟩
  have hv₂S : v₂ ∈ S := by
    have hv₂C : v₂ ∉ C := fun h ↦ by
      have h2 : G.dist u v₂ = 2 := hv₂L
      rcases hC_sub34 h with h3 | h4
      · have h3' : G.dist u v₂ = 3 := h3; omega
      · have h4' : G.dist u v₂ = 4 := h4; omega
    exact G.mem_externalNeighborSet_iff.mpr ⟨hv₂C, v₃, hv₃C, hv₂v₃.symm⟩
  have hA1_ne : (A 1).Nonempty := ⟨v₃, hA1_eq ▸ ⟨hv₃C, hv₃L⟩⟩
  have hA2_ne : (A 2).Nonempty := ⟨v, hA2_eq ▸ ⟨hvC, huv_dist⟩⟩
  have hv₁CS : v₁ ∈ (C ∪ S)ᶜ := by
    have h1 : G.dist u v₁ = 1 := hv₁L
    rintro (h | h)
    · rcases hC_sub34 h with h3 | h4
      · have h3' : G.dist u v₁ = 3 := h3; omega
      · have h4' : G.dist u v₁ = 4 := h4; omega
    · have h2 : G.dist u v₁ = 2 := hS_sub2 h
      omega
  have hv₁B1 : v₁ ∈ B 1 := by
    refine ⟨hv₁CS, le_antisymm ?_ (one_le_edistToSet_of_notMem fun h ↦ hv₁CS (Or.inr h))⟩
    exact (G.edistToSet_le_of_mem hv₂S).trans (edist_eq_one_iff_adj.mpr hv₁v₂).le
  have huCS : u ∈ (C ∪ S)ᶜ := by
    rintro (h | h)
    · rcases hC_sub34 h with h3 | h4
      · have h3' : G.dist u u = 3 := h3; simp at h3'
      · have h4' : G.dist u u = 4 := h4; simp at h4'
    · exact huS h
  have huB2 : u ∈ B 2 := by
    refine ⟨huCS, le_antisymm ?_ ?_⟩
    · calc G.edistToSet u S ≤ G.edist u v₂ := G.edistToSet_le_of_mem hv₂S
        _ = (G.dist u v₂ : ℕ∞) := (hconn u v₂).coe_dist_eq_edist.symm
        _ = 2 := by rw [show G.dist u v₂ = 2 from hv₂L]; rfl
    · rw [le_edistToSet_iff]
      intro y hyS
      rw [← (hconn u y).coe_dist_eq_edist, show G.dist u y = 2 from hS_sub2 hyS]
  have hB1_ne : (B 1).Nonempty := ⟨v₁, hv₁B1⟩
  have hB2_ne : (B 2).Nonempty := ⟨u, huB2⟩
  have hA_empty : ∀ i ≥ 3, A i = ∅ := by
    intro i hi
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hwC, hwi⟩
    have hw_eq : G.edistToSet w S = 1 ∨ G.edistToSet w S = 2 := by
      rcases hC_sub34 hwC with hw3 | hw4
      · exact Or.inl (hA1_eq ▸ ⟨hwC, hw3⟩ : w ∈ A 1).2
      · exact Or.inr (hA2_eq ▸ ⟨hwC, hw4⟩ : w ∈ A 2).2
    rcases hw_eq with h1 | h1 <;> rw [h1] at hwi <;> norm_cast at hwi <;> omega
  have hB_le2 : ∀ w ∈ (C ∪ S)ᶜ, G.edistToSet w S ≤ 2 := by
    intro w hwCS
    have hwC : w ∉ C := fun h ↦ hwCS (Or.inl h)
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w v
    have hq_le4 : q.length ≤ 4 := by
      rw [hq, ← hdiam4]
      exact dist_le_diam hconn.ediam_ne_top
    obtain ⟨s, hs_rev, hsS⟩ :=
      exists_mem_support_externalNeighborSet_of_mem_of_notMem q.reverse hvC hwC
    have hs : s ∈ q.support := by simpa [Walk.support_reverse] using hs_rev
    have hlen : (q.takeUntil s hs).length + (q.dropUntil s hs).length = q.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hs2 : G.dist u s = 2 := hS_sub2 hsS
    have hsv2 : 2 ≤ G.dist s v := by
      have htri : G.dist u v ≤ G.dist u s + G.dist s v := hconn.dist_triangle
      omega
    have hdrop2 : 2 ≤ (q.dropUntil s hs).length := hsv2.trans (G.dist_le (q.dropUntil s hs))
    have htake2 : (q.takeUntil s hs).length ≤ 2 := by omega
    calc G.edistToSet w S ≤ G.edist w s := G.edistToSet_le_of_mem hsS
      _ ≤ ((q.takeUntil s hs).length : ℕ∞) := (q.takeUntil s hs).edist_le
      _ ≤ 2 := by exact_mod_cast htake2
  have hB_empty : ∀ i ≥ 3, B i = ∅ := by
    intro i hi
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hwCS, hwi⟩
    have hle := hB_le2 w hwCS
    rw [hwi] at hle
    norm_cast at hle
    omega
  have hpart : ∀ z : V, z ∈ A 2 ∨ z ∈ A 1 ∨ z ∈ S ∨ z ∈ B 1 ∨ z ∈ B 2 := by
    intro z
    by_cases hzC : z ∈ C
    · rcases hC_sub34 hzC with hz3 | hz4
      · exact Or.inr (Or.inl (hA1_eq ▸ ⟨hzC, hz3⟩))
      · exact Or.inl (hA2_eq ▸ ⟨hzC, hz4⟩)
    · by_cases hzS : z ∈ S
      · exact Or.inr (Or.inr (Or.inl hzS))
      · have hzCS : z ∈ (C ∪ S)ᶜ := fun h ↦ h.elim hzC hzS
        have h1 : (1 : ℕ∞) ≤ G.edistToSet z S := one_le_edistToSet_of_notMem hzS
        have h2 : G.edistToSet z S ≤ 2 := hB_le2 z hzCS
        have h12 : G.edistToSet z S = 1 ∨ G.edistToSet z S = 2 := by
          cases hval : G.edistToSet z S with
          | top => rw [hval] at h2; exact absurd h2 (by decide)
          | coe n =>
            rw [hval] at h1 h2
            norm_cast at h1 h2
            rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> simp
        rcases h12 with h1 | h2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hzCS, h1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hzCS, h2⟩)))
  let H := (G.graphPower 2)ᶜ
  have hA2_B12 : H.IsCompleteBetween (A 2) (B 1 ∪ B 2) := by
    intro x ⟨hxC, hx2⟩ y hy
    have hyCS : y ∈ (C ∪ S)ᶜ := hy.elim (fun h ↦ h.1) (fun h ↦ h.1)
    have hy1 : (1 : ℕ∞) ≤ G.edistToSet y S :=
      hy.elim (fun h ↦ h.2 ▸ le_rfl) (fun h ↦ h.2 ▸ (by decide : (1 : ℕ∞) ≤ 2))
    have hsum := edistToSet_add_edistToSet_le_edist hconn hxC (fun h ↦ hyCS (Or.inl h))
    rw [hx2] at hsum
    have h3 : (3 : ℕ∞) ≤ G.edist x y := by
      calc (3 : ℕ∞) = 2 + 1 := by norm_num
        _ ≤ 2 + G.edistToSet y S := add_le_add le_rfl hy1
        _ ≤ G.edist x y := hsum
    exact compl_graphPower_two_adj_iff.mpr h3
  have hA1_B2 : H.IsCompleteBetween (A 1) (B 2) := by
    intro x ⟨hxC, hx1⟩ y ⟨hyCS, hy2⟩
    have hsum := edistToSet_add_edistToSet_le_edist hconn hxC (fun h ↦ hyCS (Or.inl h))
    rw [hx1, hy2] at hsum
    have h3 : (3 : ℕ∞) ≤ G.edist x y := by
      calc (3 : ℕ∞) = 1 + 2 := by norm_num
        _ ≤ G.edist x y := hsum
    exact compl_graphPower_two_adj_iff.mpr h3
  have hS_indep : H.IsIndepSet S := by
    rw [isIndepSet_iff]
    intro x hxS y hyS hne hadj
    have h1 : G.edist x y ≤ 1 := (edist_eq_one_iff_adj.mpr (hS_clique hxS hyS hne)).le
    have h3 : (3 : ℕ∞) ≤ G.edist x y := compl_graphPower_two_adj_iff.mp hadj
    exact absurd (h3.trans h1) (by decide)
  have hA1_S : H.IsAntiCompleteBetween (A 1) S := by
    rw [isAntiCompleteBetween_iff]
    intro x ⟨hxC, hx1⟩ y hyS
    exact not_adj_compl_graphPower_two_of_edistToSet_eq_one hS_clique
      (fun h ↦ Set.disjoint_left.mp hC_disj_S hxC h) hx1 hyS
  have hB1_S : H.IsAntiCompleteBetween (B 1) S := by
    rw [isAntiCompleteBetween_iff]
    intro x ⟨hxCS, hx1⟩ y hyS
    exact not_adj_compl_graphPower_two_of_edistToSet_eq_one hS_clique
      (fun h ↦ hxCS (Or.inr h)) hx1 hyS
  obtain ⟨e⟩ := isSquco_iff_iso_compl_graphPower.mp hG
  have hHchord : H.IsChordal := (e.isChordal_iff).mp hchord
  have hclique_or : H.IsClique (A 2) ∨ H.IsClique (B 2) := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnotA, hnotB⟩
    simp only [SimpleGraph.isClique_iff, Set.Pairwise] at hnotA hnotB
    push Not at hnotA hnotB
    obtain ⟨a, ha, a', ha', haa', hnaa'⟩ := hnotA
    obtain ⟨b, hb, b', hb', hbb', hnbb'⟩ := hnotB
    have hcomp2 : H.IsCompleteBetween (A 2) (B 2) := fun x hx y hy ↦ hA2_B12 hx (Or.inr hy)
    have h4 : IsEmpty (cycleGraph 4 ↪g H) :=
      isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hHchord 4 (le_refl 4)
    exact h4.false (cycleGraphFourEmbedding ha ha' hb hb' haa' hbb' hnaa' hnbb' hcomp2)
  have hHconn : H.Connected := e.connected_iff.mp hconn
  have hHrad2 : H.radius ≤ 2 := by
    rcases hclique_or with hA2_cl | hB2_cl
    · have hvA2 : v ∈ A 2 := hA2_eq ▸ ⟨hvC, huv_dist⟩
      exact radius_le_eccent.trans (eccent_le_two_of_partition hHconn hpart hA2_cl hA2_B12 hA1_B2
        hS_indep hA1_S.symm hB1_S.symm hB2_ne hvA2)
    · have hB2_A12 : H.IsCompleteBetween (B 2) (A 1 ∪ A 2) := fun x hx y hy ↦ by
        rcases hy with hy1 | hy2
        · exact (hA1_B2 hy1 hx).symm
        · exact (hA2_B12 hy2 (Or.inr hx)).symm
      have hB1_A2 : H.IsCompleteBetween (B 1) (A 2) := fun x hx y hy ↦
        (hA2_B12 hy (Or.inl hx)).symm
      have hpart' : ∀ z : V, z ∈ B 2 ∨ z ∈ B 1 ∨ z ∈ S ∨ z ∈ A 1 ∨ z ∈ A 2 := fun z ↦ by
        rcases hpart z with hz | hz | hz | hz | hz
        · exact Or.inr (Or.inr (Or.inr (Or.inr hz)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hz)))
        · exact Or.inr (Or.inr (Or.inl hz))
        · exact Or.inr (Or.inl hz)
        · exact Or.inl hz
      exact radius_le_eccent.trans (eccent_le_two_of_partition hHconn hpart' hB2_cl hB2_A12
        hB1_A2 hS_indep hB1_S.symm hA1_S.symm hA2_ne huB2)
  have hGrad2 : G.radius ≤ 2 := e.radius_eq ▸ hHrad2
  rw [hG.radius_eq_three] at hGrad2
  exact absurd hGrad2 (by decide)

/-- Concrete non-vacuity check: `cycleGraph 7` is not chordal (via the alternate proof). -/
theorem not_isChordal_cycleGraph_seven_alt : ¬ (cycleGraph 7).IsChordal :=
  not_isChordal_of_isSquco_alt isSquco_cycleGraph_seven

end AlternateProof

end Papers.arxiv_2609_28702
