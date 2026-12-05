module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Gupta, "Stability of Shifted
   Complexes via the Second-Moment Defect of the Up-Laplacian", arXiv:2608.15358,
   https://arxiv.org/abs/2608.15358v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2608_15358.Spectral

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple Graphs, Threshold Graphs, and the Laplacian Second-Moment Gap

Canonical correspondence between finite simple graphs on `Fin n` and `2`-uniform set families,
equivalence between shifted `2`-uniform families (under nonincreasing vertex degrees) and threshold
graphs (`SimpleGraph.IsThresholdGraph`), conjugate vertex-degree sequences `graphConjDegree`,
closed-form second spectral moment of the graph Laplacian `G.lapMatrix ℝ`, and the graph
second-moment defect identity equating the Laplacian second-moment gap to twice
`shdef (edgeFamily G)`.

## Main declarations

- `edgeFamily`, `edgeFamily_def`, `mem_edgeFamily_iff`, `edgeFamily_bot`,
  `isUniform_edgeFamily`, `card_edgeFamily`, `vertexDegree_edgeFamily`,
  `card_symmDiff_edgeFamily`, `graphOfEdgeFamily`, `graphOfEdgeFamily_def`,
  `graphOfEdgeFamily_adj`, `graphOfEdgeFamily_empty`, `edgeFamily_graphOfEdgeFamily`,
  `graphOfEdgeFamily_edgeFamily`: canonical correspondence between simple graphs on `Fin n` and
  `2`-uniform families.
- `isThresholdGraph_graphOfEdgeFamily`, `isShifted_edgeFamily_of_isThresholdGraph`,
  `isShifted_edgeFamily_iff_isThresholdGraph`,
  `exists_perm_isShifted_edgeFamily_iff_isThresholdGraph`: equivalence between shiftedness of
  `2`-uniform families and `SimpleGraph.IsThresholdGraph`.
- `graphConjDegree`, `graphConjDegree_def`, `graphConjDegree_eq_card_filter`,
  `graphConjDegree_eq_zero_of_lt`, `tsum_graphConjDegree_sq_eq`, `sum_eigenvalues_sq_lapMatrix`,
  `graphSecondMomentDefect_eq_two_mul_shdef`, `tsum_graphSecondMomentDefect_eq_two_mul_shdef`:
  conjugate vertex-degree sequence of a graph, second spectral moment of the graph Laplacian, and
  graph second-moment defect identity.

## Source correspondence

From `stability_1_.tex` (`arXiv:2608.15358v1`):

- Section 1 & Section 6:
  - Bridge between graphs and `2`-uniform families: `edgeFamily`, `graphOfEdgeFamily`,
    `edgeFamily_graphOfEdgeFamily`, `graphOfEdgeFamily_edgeFamily`.
  - Equivalence between shifted `2`-uniform families and threshold graphs:
    `isThresholdGraph_graphOfEdgeFamily`, `isShifted_edgeFamily_of_isThresholdGraph`,
    `isShifted_edgeFamily_iff_isThresholdGraph`,
    `exists_perm_isShifted_edgeFamily_iff_isThresholdGraph`.
  - Graph Laplacian second moment and defect identity: `graphConjDegree`,
    `sum_eigenvalues_sq_lapMatrix`, `graphSecondMomentDefect_eq_two_mul_shdef`,
    `tsum_graphSecondMomentDefect_eq_two_mul_shdef`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15358

/-! ### 1. Bridge between simple graphs and `2`-uniform families -/

private lemma injOn_sym2_toFinset_not_isDiag {α : Type*} [DecidableEq α] :
    Set.InjOn Sym2.toFinset {s : Sym2 α | ¬ s.IsDiag} := by
  intro s₁ hs₁ s₂ hs₂ heq
  induction s₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction s₂ using Sym2.ind with
    | _ a₂ b₂ =>
      change ¬ s(a₁, b₁).IsDiag at hs₁
      change ¬ s(a₂, b₂).IsDiag at hs₂
      rw [Sym2.mk_isDiag_iff] at hs₁ hs₂
      rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at heq
      have ha₁ : a₁ ∈ ({a₂, b₂} : Finset α) := heq ▸ Finset.mem_insert_self a₁ {b₁}
      have hb₁ : b₁ ∈ ({a₂, b₂} : Finset α) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
      rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
      · exact absurd rfl hs₁
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hs₁

/-- The `2`-uniform set family on `Fin n` formed by the edge set of a finite simple graph `G`. -/
def edgeFamily {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Finset (Fin n)) :=
  G.edgeFinset.image Sym2.toFinset

/-- Definitional unfolding of `edgeFamily`. -/
theorem edgeFamily_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edgeFamily G = G.edgeFinset.image Sym2.toFinset := rfl

/-- Membership characterization for `edgeFamily G`: `A ∈ edgeFamily G` if and only if `A = {u, v}`
for some adjacent vertices `u` and `v` in `G`. -/
@[simp, grind =]
theorem mem_edgeFamily_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Finset (Fin n)} :
    A ∈ edgeFamily G ↔ ∃ u v : Fin n, G.Adj u v ∧ {u, v} = A := by
  rw [edgeFamily_def, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      exact ⟨u, v, he, Sym2.toFinset_mk_eq.symm⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, Sym2.toFinset_mk_eq⟩

/-- The edge family of the edgeless graph `⊥` is empty. -/
@[simp, grind =]
theorem edgeFamily_bot {n : ℕ} :
    edgeFamily (⊥ : SimpleGraph (Fin n)) = ∅ := by
  simp [edgeFamily_def]

/-- The edge family `edgeFamily G` of any simple graph `G` is `2`-uniform. -/
theorem isUniform_edgeFamily {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsUniform 2 (edgeFamily G) := by
  rw [isUniform_iff]
  intro A hA
  obtain ⟨u, v, huv, rfl⟩ := mem_edgeFamily_iff.mp hA
  exact Finset.card_pair huv.ne

/-- The number of members of `edgeFamily G` equals `G.edgeFinset.card`. -/
theorem card_edgeFamily {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (edgeFamily G).card = G.edgeFinset.card := by
  rw [edgeFamily_def]
  refine Finset.card_image_of_injOn ?_
  intro s₁ hs₁ s₂ hs₂ heq
  exact injOn_sym2_toFinset_not_isDiag
    (G.not_isDiag_of_mem_edgeFinset hs₁) (G.not_isDiag_of_mem_edgeFinset hs₂) heq

/-- The degree of a vertex `v` in `edgeFamily G` equals `G.degree v`. -/
theorem vertexDegree_edgeFamily {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    vertexDegree (edgeFamily G) v = G.degree v := by
  rw [vertexDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij
    (fun (u : Fin n) (_ : u ∈ G.neighborFinset v) ↦ ({v, u} : Finset (Fin n))) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact Finset.mem_filter.mpr
      ⟨mem_edgeFamily_iff.mpr ⟨v, u, hu, rfl⟩, Finset.mem_insert_self v {u}⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [SimpleGraph.mem_neighborFinset] at hu₁ hu₂
    have hmem : u₁ ∈ ({v, u₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self u₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left hu₁.ne.symm
  · intro A hA
    rw [Finset.mem_filter, mem_edgeFamily_iff] at hA
    obtain ⟨⟨a, b, hab, rfl⟩, hv⟩ := hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, (G.mem_neighborFinset v b).mpr hab, rfl⟩
    · exact ⟨a, (G.mem_neighborFinset v a).mpr hab.symm, Finset.pair_comm v a⟩

/-- The cardinality of the symmetric difference of `edgeFamily G` and `edgeFamily H` equals
`(symmDiff G.edgeFinset H.edgeFinset).card`. -/
theorem card_symmDiff_edgeFamily {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (symmDiff (edgeFamily G) (edgeFamily H)).card = (symmDiff G.edgeFinset H.edgeFinset).card := by
  have himg : symmDiff (edgeFamily G) (edgeFamily H) =
      (symmDiff G.edgeFinset H.edgeFinset).image Sym2.toFinset := by
    ext A
    simp only [Finset.mem_symmDiff, edgeFamily_def, Finset.mem_image]
    constructor
    · rintro (⟨⟨e, heG, rfl⟩, hnotH⟩ | ⟨⟨e, heH, rfl⟩, hnotG⟩)
      · exact ⟨e, Or.inl ⟨heG, fun h ↦ hnotH ⟨e, h, rfl⟩⟩, rfl⟩
      · exact ⟨e, Or.inr ⟨heH, fun h ↦ hnotG ⟨e, h, rfl⟩⟩, rfl⟩
    · rintro ⟨e, ⟨heG, hnotH⟩ | ⟨heH, hnotG⟩, rfl⟩
      · refine Or.inl ⟨⟨e, heG, rfl⟩, fun ⟨e', he', heq⟩ ↦ hnotH ?_⟩
        have h1 := G.not_isDiag_of_mem_edgeFinset heG
        have h2 := H.not_isDiag_of_mem_edgeFinset he'
        rwa [injOn_sym2_toFinset_not_isDiag h1 h2 heq.symm]
      · refine Or.inr ⟨⟨e, heH, rfl⟩, fun ⟨e', he', heq⟩ ↦ hnotG ?_⟩
        have h1 := H.not_isDiag_of_mem_edgeFinset heH
        have h2 := G.not_isDiag_of_mem_edgeFinset he'
        rwa [injOn_sym2_toFinset_not_isDiag h1 h2 heq.symm]
  rw [himg]
  refine Finset.card_image_of_injOn ?_
  intro e₁ he₁ e₂ he₂ heq
  have hnd : ∀ e ∈ symmDiff G.edgeFinset H.edgeFinset, ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨h, _⟩ | ⟨h, _⟩
    · exact G.not_isDiag_of_mem_edgeFinset h
    · exact H.not_isDiag_of_mem_edgeFinset h
  exact injOn_sym2_toFinset_not_isDiag (hnd e₁ he₁) (hnd e₂ he₂) heq

/-- The simple graph on `Fin n` whose edges are pairs `{u, v}` (`u ≠ v`) belonging to `F`. -/
def graphOfEdgeFamily {n : ℕ} (F : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ {u, v} ∈ F
  symm := ⟨fun u v h ↦ ⟨h.1.symm, Finset.pair_comm u v ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `graphOfEdgeFamily F`. -/
instance instDecidableRelGraphOfEdgeFamilyAdj {n : ℕ} (F : Finset (Finset (Fin n))) :
    DecidableRel (graphOfEdgeFamily F).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ {u, v} ∈ F))

/-- Definitional unfolding of `graphOfEdgeFamily`. -/
theorem graphOfEdgeFamily_def {n : ℕ} (F : Finset (Finset (Fin n))) :
    graphOfEdgeFamily F =
      { Adj := fun u v ↦ u ≠ v ∧ {u, v} ∈ F
        symm := ⟨fun u v h ↦ ⟨h.1.symm, Finset.pair_comm u v ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `graphOfEdgeFamily F`. -/
@[simp, grind =]
theorem graphOfEdgeFamily_adj {n : ℕ} (F : Finset (Finset (Fin n))) (u v : Fin n) :
    (graphOfEdgeFamily F).Adj u v ↔ u ≠ v ∧ {u, v} ∈ F := Iff.rfl

/-- The graph induced by the empty family is `⊥`. -/
@[simp, grind =]
theorem graphOfEdgeFamily_empty {n : ℕ} :
    graphOfEdgeFamily (∅ : Finset (Finset (Fin n))) = ⊥ := by
  ext u v
  simp

/-- For any `2`-uniform family `F` on `Fin n`, `edgeFamily (graphOfEdgeFamily F) = F`. -/
theorem edgeFamily_graphOfEdgeFamily {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsUniform 2 F) :
    edgeFamily (graphOfEdgeFamily F) = F := by
  ext A
  rw [mem_edgeFamily_iff]
  constructor
  · rintro ⟨u, v, ⟨_, huvF⟩, rfl⟩
    exact huvF
  · intro hAF
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hF A hAF)
    exact ⟨u, v, ⟨huv, hAF⟩, rfl⟩

/-- For any simple graph `G` on `Fin n`, `graphOfEdgeFamily (edgeFamily G) = G`. -/
theorem graphOfEdgeFamily_edgeFamily {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphOfEdgeFamily (edgeFamily G) = G := by
  ext u v
  rw [graphOfEdgeFamily_adj, mem_edgeFamily_iff]
  constructor
  · rintro ⟨huv, a, b, hab, heq⟩
    have hu : u ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self u {v}
    have hv : v ∈ ({a, b} : Finset (Fin n)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hab
    · exact hab.symm
    · exact absurd rfl huv
  · intro huv
    exact ⟨huv.ne, u, v, huv, rfl⟩

/-! ### 2. Shifted `2`-uniform families and threshold graphs -/

private lemma shifted_pair_left {n : ℕ} {F : Finset (Finset (Fin n))} (hFs : IsShifted F)
    {a a' b : Fin n} (hab : a < b) (ha' : a' ≤ a) (hmem : {a, b} ∈ F) :
    {a', b} ∈ F := by
  rcases eq_or_lt_of_le ha' with rfl | hlt
  · exact hmem
  · have ha_mem : a ∈ ({a, b} : Finset (Fin n)) := Finset.mem_insert_self a {b}
    have ha'_not : a' ∉ ({a, b} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hlt.ne, (hlt.trans hab).ne⟩
    have hshift := (isShifted_iff F).mp hFs {a, b} hmem a' a hlt ha_mem ha'_not
    have heq : elementaryShift a' a ({a, b} : Finset (Fin n)) = {a', b} := by
      ext x
      simp only [elementaryShift_apply, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨_, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact absurd rfl ‹_›
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨hab.ne.symm, Or.inr rfl⟩
    rwa [heq] at hshift

private lemma shifted_pair_right {n : ℕ} {F : Finset (Finset (Fin n))} (hFs : IsShifted F)
    {a b b' : Fin n} (hab : a < b) (hab' : a < b') (hb' : b' ≤ b) (hmem : {a, b} ∈ F) :
    {a, b'} ∈ F := by
  rcases eq_or_lt_of_le hb' with rfl | hlt
  · exact hmem
  · have hb_mem : b ∈ ({a, b} : Finset (Fin n)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hb'_not : b' ∉ ({a, b} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab'.ne.symm, hlt.ne⟩
    have hshift := (isShifted_iff F).mp hFs {a, b} hmem b' b hlt hb_mem hb'_not
    have heq : elementaryShift b' b ({a, b} : Finset (Fin n)) = {a, b'} := by
      ext x
      simp only [elementaryShift_apply, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨_, rfl | rfl⟩)
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact absurd rfl ‹_›
      · rintro (rfl | rfl)
        · exact Or.inr ⟨hab.ne, Or.inl rfl⟩
        · exact Or.inl rfl
    rwa [heq] at hshift

private lemma card_filter_lt_sub_eq {n m a : ℕ} (hma : m + a ≤ n) :
    (Finset.univ.filter fun z : Fin n ↦ m ≤ z.1 ∧ z.1 - m < a).card = a := by
  refine (Finset.card_bij
    (s := Finset.univ.filter fun z : Fin n ↦ m ≤ z.1 ∧ z.1 - m < a)
    (t := (Finset.univ : Finset (Fin a)))
    (fun (z : Fin n) (hz : z ∈ Finset.univ.filter fun z : Fin n ↦ m ≤ z.1 ∧ z.1 - m < a) ↦
      (⟨z.1 - m, (Finset.mem_filter.mp hz).2.2⟩ : Fin a))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (Finset.card_fin a)
  · intro x hx y hy hxy
    have hx1 := (Finset.mem_filter.mp hx).2.1
    have hy1 := (Finset.mem_filter.mp hy).2.1
    ext
    have := Fin.mk.inj hxy
    omega
  · intro j _
    refine ⟨⟨m + j.1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
    ext
    dsimp
    omega

/-- Every shifted `2`-uniform family `F` on `Fin n` induces a threshold graph
`graphOfEdgeFamily F`. -/
theorem isThresholdGraph_graphOfEdgeFamily {n : ℕ} {F : Finset (Finset (Fin n))}
    (hFu : IsUniform 2 F) (hFs : IsShifted F) :
    (graphOfEdgeFamily F).IsThresholdGraph := by
  by_cases hF : F = ∅
  · subst hF
    rw [graphOfEdgeFamily_empty]
    exact SimpleGraph.isThresholdGraph_bot
  · obtain ⟨A₀, hA₀⟩ := Finset.nonempty_iff_ne_empty.mpr hF
    obtain ⟨a₀, b₀, hab₀, rfl⟩ := Finset.card_eq_two.mp (hFu A₀ hA₀)
    obtain ⟨kstar, hclique, hindep⟩ :
        ∃ kstar : Fin n,
          (∀ u v : Fin n, u ≤ kstar → v ≤ kstar → u ≠ v → {u, v} ∈ F) ∧
          (∀ x y : Fin n, kstar < x → kstar < y → {x, y} ∉ F) := by
      let Kset : Finset (Fin n) :=
        Finset.univ.filter fun u : Fin n ↦ ∃ v : Fin n, u < v ∧ {u, v} ∈ F
      have hKset : Kset.Nonempty := by
        rcases lt_or_gt_of_ne hab₀ with hlt | hgt
        · exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₀, hlt, hA₀⟩⟩
        · exact ⟨b₀, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, a₀, hgt, Finset.pair_comm a₀ b₀ ▸ hA₀⟩⟩
      let kstar : Fin n := Kset.max' hKset
      obtain ⟨v₀, hv₀_gt, hv₀_mem⟩ := (Finset.mem_filter.mp (Kset.max'_mem hKset)).2
      refine ⟨kstar, ?_, ?_⟩
      · suffices hlt : ∀ u v : Fin n, u < v → v ≤ kstar → {u, v} ∈ F by
          intro u v hu hv huv
          rcases lt_or_gt_of_ne huv with h | h
          · exact hlt u v h hv
          · rw [Finset.pair_comm]
            exact hlt v u h hu
        intro u v huv hvk
        have huv₀ : {u, v₀} ∈ F :=
          shifted_pair_left hFs hv₀_gt (huv.le.trans hvk) hv₀_mem
        exact shifted_pair_right hFs (huv.trans (hvk.trans_lt hv₀_gt))
          huv (hvk.trans_lt hv₀_gt).le huv₀
      · intro x y hx hy hmem
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · have hxK : x ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hxy, hmem⟩
          exact absurd (Kset.le_max' x hxK) (not_le_of_gt hx)
        · have hcard := hFu {x, x} hmem
          simp at hcard
        · have hyK : y ∈ Kset := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, x, hyx, Finset.pair_comm x y ▸ hmem⟩
          exact absurd (Kset.le_max' y hyK) (not_le_of_gt hy)
    obtain ⟨sCard, hsCard_iff⟩ :
        ∃ sCard : Fin n → ℕ,
          ∀ u y : Fin n, u ≤ kstar → kstar < y →
            ({u, y} ∈ F ↔ y.1 - (kstar.1 + 1) < sCard u) := by
      let S : Fin n → Finset (Fin n) := fun u ↦
        Finset.univ.filter fun y : Fin n ↦ kstar < y ∧ {u, y} ∈ F
      refine ⟨fun u ↦ (S u).card, fun u y huk hky ↦ ?_⟩
      have hdown : ∀ y₁ y₂ : Fin n, kstar < y₁ → y₁ ≤ y₂ → y₂ ∈ S u → y₁ ∈ S u := by
        intro y₁ y₂ hky₁ hy₁₂ hy₂
        rw [Finset.mem_filter] at hy₂ ⊢
        refine ⟨Finset.mem_univ _, hky₁, ?_⟩
        exact shifted_pair_right hFs (huk.trans_lt hy₂.2.1) (huk.trans_lt hky₁) hy₁₂ hy₂.2.2
      have hcard_le : kstar.1 + 1 + (S u).card ≤ n := by
        let T : Finset (Fin n) :=
          Finset.univ.filter fun z : Fin n ↦
            kstar.1 + 1 ≤ z.1 ∧ z.1 - (kstar.1 + 1) < n - (kstar.1 + 1)
        have hST : S u ⊆ T := by
          intro z hz
          have hz' := (Finset.mem_filter.mp hz).2.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz', by omega⟩
        have hTcard : T.card = n - (kstar.1 + 1) :=
          card_filter_lt_sub_eq (by omega)
        have hle := (Finset.card_le_card hST).trans_eq hTcard
        omega
      let I : Finset (Fin n) := Finset.univ.filter fun z : Fin n ↦
        kstar.1 + 1 ≤ z.1 ∧ z.1 - (kstar.1 + 1) < (S u).card
      have hSI : S u = I := by
        refine Finset.eq_of_subset_of_card_le ?_ (card_filter_lt_sub_eq hcard_le).le
        intro z hz
        have hz_filt := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_filt.2.1, ?_⟩
        by_contra hnot
        have hge : (S u).card ≤ z.1 - (kstar.1 + 1) := not_lt.mp hnot
        let J : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦
          kstar.1 + 1 ≤ w.1 ∧ w.1 - (kstar.1 + 1) < (S u).card + 1
        have hJS : J ⊆ S u := by
          intro w hw
          obtain ⟨_, hkw, hwle⟩ := Finset.mem_filter.mp hw
          exact hdown w z hkw (Fin.le_def.mpr (by omega)) hz
        have hJcard : J.card = (S u).card + 1 :=
          card_filter_lt_sub_eq (by omega)
        have hcontra := hJcard.symm.trans_le (Finset.card_le_card hJS)
        omega
      have hmemI : ({u, y} ∈ F) ↔ y ∈ S u := by
        rw [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨Finset.mem_univ _, hky, h⟩, fun h ↦ h.2.2⟩
      rw [hmemI, hSI]
      dsimp [I]
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨Finset.mem_univ _, hky, h⟩⟩
    let w : Fin n → ℝ := fun x ↦
      if x ≤ kstar then (n : ℝ) + (sCard x : ℝ) + 1 / 2
      else (n : ℝ) - ((x.1 - (kstar.1 + 1) : ℕ) : ℝ)
    let t : ℝ := 2 * (n : ℝ) + 1 / 2
    refine ⟨w, t, ?_⟩
    ext x y
    rw [graphOfEdgeFamily_adj, SimpleGraph.weightedThresholdGraph_adj]
    refine and_congr_right fun hxy ↦ ?_
    by_cases hx : x ≤ kstar <;> by_cases hy : y ≤ kstar
    · have hmem : {x, y} ∈ F := hclique x y hx hy hxy
      have hwx : w x = (n : ℝ) + (sCard x : ℝ) + 1 / 2 := by simp [w, hx]
      have hwy : w y = (n : ℝ) + (sCard y : ℝ) + 1 / 2 := by simp [w, hy]
      rw [hwx, hwy]
      have hpos : (0 : ℝ) ≤ (sCard x : ℝ) + (sCard y : ℝ) := by positivity
      exact iff_of_true hmem (by dsimp [t]; linarith)
    · have hky : kstar < y := lt_of_not_ge hy
      have hwx : w x = (n : ℝ) + (sCard x : ℝ) + 1 / 2 := by simp [w, hx]
      have hwy : w y = (n : ℝ) - ((y.1 - (kstar.1 + 1) : ℕ) : ℝ) := by simp [w, hy]
      rw [hsCard_iff x y hx hky, hwx, hwy]
      dsimp [t]
      constructor
      · intro hlt
        have hle : y.1 - (kstar.1 + 1) + 1 ≤ sCard x := hlt
        have hreal : ((y.1 - (kstar.1 + 1) : ℕ) : ℝ) + 1 ≤ (sCard x : ℝ) := by
          exact_mod_cast hle
        linarith
      · intro hlt
        have hreal : ((y.1 - (kstar.1 + 1) : ℕ) : ℝ) < (sCard x : ℝ) := by linarith
        exact_mod_cast hreal
    · have hkx : kstar < x := lt_of_not_ge hx
      have hwx : w x = (n : ℝ) - ((x.1 - (kstar.1 + 1) : ℕ) : ℝ) := by simp [w, hx]
      have hwy : w y = (n : ℝ) + (sCard y : ℝ) + 1 / 2 := by simp [w, hy]
      rw [Finset.pair_comm, hsCard_iff y x hy hkx, hwx, hwy]
      dsimp [t]
      constructor
      · intro hlt
        have hle : x.1 - (kstar.1 + 1) + 1 ≤ sCard y := hlt
        have hreal : ((x.1 - (kstar.1 + 1) : ℕ) : ℝ) + 1 ≤ (sCard y : ℝ) := by
          exact_mod_cast hle
        linarith
      · intro hlt
        have hreal : ((x.1 - (kstar.1 + 1) : ℕ) : ℝ) < (sCard y : ℝ) := by linarith
        exact_mod_cast hreal
    · have hkx : kstar < x := lt_of_not_ge hx
      have hky : kstar < y := lt_of_not_ge hy
      have hnmem : {x, y} ∉ F := hindep x y hkx hky
      have hwx : w x = (n : ℝ) - ((x.1 - (kstar.1 + 1) : ℕ) : ℝ) := by simp [w, hx]
      have hwy : w y = (n : ℝ) - ((y.1 - (kstar.1 + 1) : ℕ) : ℝ) := by simp [w, hy]
      rw [hwx, hwy]
      have hx0 : (0 : ℝ) ≤ ((x.1 - (kstar.1 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hy0 : (0 : ℝ) ≤ ((y.1 - (kstar.1 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      exact iff_of_false hnmem (by dsimp [t]; linarith)

/-- Converse correspondence: if `G` is a threshold graph on `Fin n` whose vertex degrees are
nonincreasing (`Antitone`), then `edgeFamily G` is shifted. -/
theorem isShifted_edgeFamily_of_isThresholdGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (hdeg : Antitone fun v ↦ G.degree v) :
    IsShifted (edgeFamily G) := by
  classical
  obtain ⟨w, t, rfl⟩ := hG
  rw [isShifted_iff]
  intro A hA i j hij hj hi
  obtain ⟨a, b, hab, rfl⟩ := mem_edgeFamily_iff.mp hA
  have hv : ∃ v : Fin n, ({a, b} : Finset (Fin n)) = {j, v} ∧
      (SimpleGraph.weightedThresholdGraph w t).Adj j v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ⟨b, rfl, hab⟩
    · exact ⟨a, Finset.pair_comm a j, hab.symm⟩
  obtain ⟨v, heq, hjv⟩ := hv
  have hvi : v ≠ i := by
    intro h
    apply hi
    rw [heq, h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i)
  have heq_shift : elementaryShift i j ({a, b} : Finset (Fin n)) = {i, v} := by
    rw [heq]
    ext x
    simp only [elementaryShift_apply, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨_, rfl | rfl⟩)
      · exact Or.inl rfl
      · exact absurd rfl ‹_›
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨hjv.ne.symm, Or.inr rfl⟩
  rw [heq_shift, mem_edgeFamily_iff]
  refine ⟨i, v, ?_, rfl⟩
  by_cases hwi : w j ≤ w i
  · exact SimpleGraph.weightedThresholdGraph_neighbor_mono hjv hwi hvi.symm
  · have hwlt : w i < w j := lt_of_not_ge hwi
    let H := SimpleGraph.weightedThresholdGraph w t
    have hsub : (H.neighborFinset i).image (Equiv.swap i j) ⊆ H.neighborFinset j := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [SimpleGraph.mem_neighborFinset] at hu ⊢
      by_cases huj : u = j
      · rw [huj, Equiv.swap_apply_right]
        exact (huj ▸ hu).symm
      · rw [Equiv.swap_apply_of_ne_of_ne hu.ne.symm huj]
        exact SimpleGraph.weightedThresholdGraph_neighbor_mono hu hwlt.le (Ne.symm huj)
    have hdeg_le : (H.neighborFinset j).card ≤ (H.neighborFinset i).card :=
      hdeg hij.le
    have himg_eq : (H.neighborFinset i).image (Equiv.swap i j) = H.neighborFinset j :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ (Equiv.swap i j).injective]
        exact hdeg_le)
    have hv_mem : v ∈ (H.neighborFinset i).image (Equiv.swap i j) := by
      rw [himg_eq, SimpleGraph.mem_neighborFinset]
      exact hjv
    obtain ⟨u, hu, huv_eq⟩ := Finset.mem_image.mp hv_mem
    have hu_eq : u = v := by
      have h1 : u = Equiv.swap i j v :=
        (Equiv.swap_apply_self i j u).symm.trans (congrArg (Equiv.swap i j) huv_eq)
      rwa [Equiv.swap_apply_of_ne_of_ne hvi hjv.ne.symm] at h1
    rwa [← hu_eq, ← SimpleGraph.mem_neighborFinset]

/-- Characterization of threshold graphs among graphs on `Fin n` with nonincreasing vertex degrees:
`edgeFamily G` is shifted if and only if `G.IsThresholdGraph`. -/
theorem isShifted_edgeFamily_iff_isThresholdGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hdeg : Antitone fun v ↦ G.degree v) :
    IsShifted (edgeFamily G) ↔ G.IsThresholdGraph := by
  refine ⟨fun hs ↦ ?_, fun hG ↦ isShifted_edgeFamily_of_isThresholdGraph hG hdeg⟩
  have h := isThresholdGraph_graphOfEdgeFamily (isUniform_edgeFamily G) hs
  rwa [graphOfEdgeFamily_edgeFamily] at h

/-- Unlabeled characterization of threshold graphs: a finite simple graph `G` on `Fin n` is a
threshold graph if and only if there exists a vertex permutation `σ : Equiv.Perm (Fin n)` such
that `edgeFamily (G.comap σ.symm)` is shifted. -/
theorem exists_perm_isShifted_edgeFamily_iff_isThresholdGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∃ σ : Equiv.Perm (Fin n),
        ∃ _ : DecidableRel (G.comap σ.symm).Adj, IsShifted (edgeFamily (G.comap σ.symm))) ↔
      G.IsThresholdGraph := by
  classical
  constructor
  · rintro ⟨σ, _, hshift⟩
    have hthr : (G.comap σ.symm).IsThresholdGraph := by
      have h := isThresholdGraph_graphOfEdgeFamily (isUniform_edgeFamily (G.comap σ.symm)) hshift
      rwa [graphOfEdgeFamily_edgeFamily] at h
    let e : G ≃g G.comap σ.symm :=
      { toFun := σ
        invFun := σ.symm
        left_inv := σ.symm_apply_apply
        right_inv := σ.apply_symm_apply
        map_rel_iff' := by simp }
    exact (e.isThresholdGraph_iff).mpr hthr
  · intro hG
    let π : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort fun v ↦ G.degree v)
    let σ : Equiv.Perm (Fin n) := π.symm
    let e : G ≃g G.comap σ.symm :=
      { toFun := σ
        invFun := σ.symm
        left_inv := σ.symm_apply_apply
        right_inv := σ.apply_symm_apply
        map_rel_iff' := by simp }
    have hG' : (G.comap σ.symm).IsThresholdGraph := (e.isThresholdGraph_iff).mp hG
    have hdeg' : Antitone fun v ↦ (G.comap σ.symm).degree v := by
      have hdeg_eq : ∀ v : Fin n, (G.comap σ.symm).degree v = G.degree (σ.symm v) := by
        intro v
        have h := e.degree_eq (σ.symm v)
        have hev : e (σ.symm v) = v := σ.apply_symm_apply v
        rwa [hev] at h
      intro x y hxy
      dsimp only
      rw [hdeg_eq y, hdeg_eq x]
      simp only [Equiv.symm_symm, σ, π, Equiv.trans_apply]
      exact Tuple.monotone_sort (fun v ↦ G.degree v) (Fin.rev_le_rev.mpr hxy)
    exact ⟨σ, inferInstance, isShifted_edgeFamily_of_isThresholdGraph hG' hdeg'⟩

/-! ### 3. Conjugate degree sequence and Laplacian second moment of a graph -/

/-- The `r`-th conjugate vertex degree `graphConjDegree G r` of a finite simple graph `G` on
`Fin n`, counting vertices `v` with `r ≤ G.degree v`. -/
def graphConjDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ r ≤ G.degree v).card

/-- Definitional unfolding of `graphConjDegree`. -/
theorem graphConjDegree_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) :
    graphConjDegree G r = (Finset.univ.filter fun v : Fin n ↦ r ≤ G.degree v).card := rfl

/-- Evaluation of `graphConjDegree` as the cardinality of the filtered vertex finset. -/
@[simp, grind =]
theorem graphConjDegree_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) :
    graphConjDegree G r = (Finset.univ.filter fun v : Fin n ↦ r ≤ G.degree v).card := rfl

/-- When `r` exceeds the number of edges of `G`, `graphConjDegree G r = 0`. -/
theorem graphConjDegree_eq_zero_of_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {r : ℕ} (hr : G.edgeFinset.card < r) :
    graphConjDegree G r = 0 := by
  rw [graphConjDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  have hle : G.degree v ≤ G.edgeFinset.card := by
    rw [← vertexDegree_edgeFamily G v, ← card_edgeFamily G]
    exact vertexDegree_le_card (edgeFamily G) v
  omega

/-- The infinite-sum (`PNat`) second power sum of `graphConjDegree G` equals the finite sum over
`1 ≤ r ≤ G.edgeFinset.card`. -/
theorem tsum_graphConjDegree_sq_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑' r : ℕ+, ((graphConjDegree G r : ℝ) ^ 2)) =
      ∑ r ∈ Finset.Icc 1 G.edgeFinset.card, ((graphConjDegree G r : ℝ) ^ 2) := by
  let f : {x : ℕ // x ∈ Finset.Icc 1 G.edgeFinset.card} ↪ ℕ+ :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let S : Finset ℕ+ := (Finset.Icc 1 G.edgeFinset.card).attach.map f
  have htsum :
      (∑' r : ℕ+, ((graphConjDegree G r : ℝ) ^ 2)) =
        ∑ r ∈ S, ((graphConjDegree G r : ℝ) ^ 2) := by
    refine tsum_eq_sum fun r hr ↦ ?_
    have hnot : ¬ ((r : ℕ) ≤ G.edgeFinset.card) := by
      intro hle
      exact hr (Finset.mem_map.mpr
        ⟨⟨(r : ℕ), Finset.mem_Icc.mpr ⟨r.pos, hle⟩⟩, Finset.mem_attach _ _, rfl⟩)
    rw [graphConjDegree_eq_zero_of_lt G (Nat.lt_of_not_le hnot)]
    norm_num
  rw [htsum]
  refine Finset.sum_bij (fun (r : ℕ+) _ ↦ (r : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro r hr
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_map.mp hr
    exact ha
  · intro r₁ _ r₂ _ h
    exact PNat.eq h
  · intro a ha
    exact ⟨⟨a, (Finset.mem_Icc.mp ha).1⟩,
      Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩

/-- Second spectral moment of the graph Laplacian `G.lapMatrix ℝ`: the sum of squares of its
eigenvalues equals `∑ v, (G.degree v)^2 + ∑ v, G.degree v`. -/
theorem sum_eigenvalues_sq_lapMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2 =
      ∑ v : Fin n, (G.degree v : ℝ) ^ 2 + ∑ v : Fin n, (G.degree v : ℝ) := by
  let L : Matrix (Fin n) (Fin n) ℝ := G.lapMatrix ℝ
  have hL : L.IsHermitian := G.isHermitian_lapMatrix ℝ
  let U : Matrix (Fin n) (Fin n) ℝ := (hL.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hL.eigenvalues
  have hspec : L = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hL.spectral_theorem
  have hLL : L * L = U * (D * D) * star U := by
    calc
      L * L = (U * D * star U) * (U * D * star U) := by rw [hspec]
      _ = U * (D * (star U * U) * D) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * 1 * D) * star U := by rw [Unitary.coe_star_mul_self hL.eigenvectorUnitary]
      _ = U * (D * D) * star U := by simp only [Matrix.mul_one]
  have htr_eig : (L * L).trace = ∑ i : Fin n, (hL.eigenvalues i) ^ 2 := by
    rw [hLL, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self hL.eigenvectorUnitary, Matrix.one_mul]
    have hDD : D * D = Matrix.diagonal fun i : Fin n ↦ (hL.eigenvalues i) ^ 2 := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact (sq (hL.eigenvalues i)).symm
    rw [hDD, Matrix.trace_diagonal]
  have htr_comb : (L * L).trace =
      ∑ v : Fin n, (G.degree v : ℝ) ^ 2 + ∑ v : Fin n, (G.degree v : ℝ) := by
    change (∑ u : Fin n, ∑ v : Fin n, L u v * L v u) = _
    have hsym : ∀ u v : Fin n, L u v * L v u = (L u v) ^ 2 := by
      intro u v
      have huv : L v u = L u v := (G.isSymm_lapMatrix ℝ).apply u v
      rw [huv, sq]
    simp_rw [hsym]
    have hrow : ∀ u : Fin n,
        ∑ v : Fin n, (L u v) ^ 2 = (G.degree u : ℝ) ^ 2 + (G.degree u : ℝ) := by
      intro u
      rw [← Finset.add_sum_erase Finset.univ (fun v : Fin n ↦ (L u v) ^ 2) (Finset.mem_univ u)]
      have hdiag : (L u u) ^ 2 = (G.degree u : ℝ) ^ 2 := by
        simp [L, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
      have hoff : ∑ v ∈ Finset.univ.erase u, (L u v) ^ 2 = (G.degree u : ℝ) := by
        have hterm : ∀ v ∈ Finset.univ.erase u,
            (L u v) ^ 2 = if G.Adj u v then (1 : ℝ) else 0 := by
          intro v hv
          have hvu : u ≠ v := (Finset.mem_erase.mp hv).1.symm
          by_cases hadj : G.Adj u v
          · have hval : L u v = -1 := by
              simp [L, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hvu, hadj]
            simp [hval, hadj]
          · have hval : L u v = 0 := by
              simp [L, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hvu, hadj]
            simp [hval, hadj]
        have hdeg_real :
            (∑ v : Fin n, if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
          have hnat : (∑ v : Fin n, if G.Adj u v then 1 else 0) = G.degree u :=
            (G.degree_eq_sum_if_adj u).symm
          exact_mod_cast hnat
        have hadd := Finset.add_sum_erase Finset.univ
          (fun v : Fin n ↦ if G.Adj u v then (1 : ℝ) else 0) (Finset.mem_univ u)
        have hself : (if G.Adj u u then (1 : ℝ) else 0) = 0 := by simp
        rw [hself, zero_add] at hadd
        rw [Finset.sum_congr rfl hterm, hadd, hdeg_real]
      rw [hdiag, hoff]
    rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_add_distrib]
  exact htr_eig.symm.trans htr_comb

private lemma sum_vertexDegree_sq_eq {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsUniform 2 F) :
    ∑ v : Fin n, (vertexDegree F v) ^ 2 = 2 * F.card + 2 * adjCount 2 F := by
  have hsq : ∀ v : Fin n,
      (vertexDegree F v) ^ 2 =
        ∑ A ∈ F, ∑ B ∈ F, if v ∈ A ∧ v ∈ B then 1 else 0 := by
    intro v
    rw [vertexDegree_eq_card_filter, Finset.card_filter, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;> simp [hvA, hvB]
  rw [Finset.sum_congr rfl fun v _ ↦ hsq v, Finset.sum_comm]
  have hswap2 :
      (∑ A ∈ F, ∑ v : Fin n, ∑ B ∈ F, if v ∈ A ∧ v ∈ B then 1 else 0) =
        ∑ A ∈ F, ∑ B ∈ F, (A ∩ B).card := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [Finset.mem_inter]
  rw [hswap2, ← Finset.sum_product']
  have hunion :
      (F ×ˢ F).filter (fun p ↦ p.1 = p.2) ∪ (F ×ˢ F).filter (fun p ↦ p.1 ≠ p.2) = F ×ˢ F :=
    Finset.filter_union_filter_not_eq _ _
  have hdisj : Disjoint
      ((F ×ˢ F).filter fun p ↦ p.1 = p.2)
      ((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2) :=
    Finset.disjoint_filter_filter_not _ _ _
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj]
  have hdiag :
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ p.1 = p.2), (p.1 ∩ p.2).card = 2 * F.card := by
    have hbij :
        ∑ p ∈ (F ×ˢ F).filter (fun p ↦ p.1 = p.2), (p.1 ∩ p.2).card = ∑ A ∈ F, (A ∩ A).card := by
      symm
      refine Finset.sum_nbij (fun A : Finset (Fin n) ↦ (A, A)) ?_ ?_ ?_ ?_
      · intro A hA
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hA⟩, rfl⟩
      · intro A₁ _ A₂ _ h
        exact (Prod.mk.inj h).1
      · rintro ⟨A, B⟩ hp
        obtain ⟨hpF, hAB⟩ := Finset.mem_filter.mp hp
        change A = B at hAB
        rw [hAB]
        exact ⟨B, (Finset.mem_product.mp hpF).2, rfl⟩
      · intro A _; rfl
    rw [hbij]
    have hA2 : ∀ A ∈ F, (A ∩ A).card = 2 := by
      intro A hA
      rw [Finset.inter_self]
      exact hF A hA
    rw [Finset.sum_congr rfl hA2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hoff :
      ∑ p ∈ (F ×ˢ F).filter (fun p ↦ p.1 ≠ p.2), (p.1 ∩ p.2).card = 2 * adjCount 2 F := by
    rw [← card_orderedAdjPairs_eq_two_mul_adjCount 2 F]
    have hfilt :
        orderedAdjPairs 2 F =
          ((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2).filter fun p ↦ (p.1 ∩ p.2).card = 1 := by
      ext p
      simp only [mem_orderedAdjPairs_iff, Finset.mem_filter, Finset.mem_product, and_assoc]
    rw [hfilt, Finset.card_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpF, hpne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpF
    have hle : (p.1 ∩ p.2).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (hF p.1 hp1)
    have hne2 : (p.1 ∩ p.2).card ≠ 2 := by
      intro heq
      apply hpne
      have h1 : p.1 ∩ p.2 = p.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hF p.1 hp1, heq])
      have h2 : p.1 ∩ p.2 = p.2 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hF p.2 hp2, heq])
      exact h1.symm.trans h2
    rcases Nat.lt_trichotomy (p.1 ∩ p.2).card 1 with h0 | h1 | hgt
    · have hz : (p.1 ∩ p.2).card = 0 := by omega
      simp [hz]
    · simp [h1]
    · omega
  rw [hdiag, hoff]

/-- Combinatorial formula for the second spectral moment of the graph Laplacian `L(G)`:
`∑ i, μᵢ(G)^2 = 4 * |E(G)| + 2 * A(edgeFamily G)`, where `A` counts pairs of distinct edges
sharing a vertex. -/
theorem sum_eigenvalues_sq_lapMatrix_eq_adjCount {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2 =
      4 * (G.edgeFinset.card : ℝ) + 2 * (adjCount 2 (edgeFamily G) : ℝ) := by
  have hsq : ∑ v : Fin n, (vertexDegree (edgeFamily G) v) ^ 2 =
      2 * (edgeFamily G).card + 2 * adjCount 2 (edgeFamily G) :=
    sum_vertexDegree_sq_eq (isUniform_edgeFamily G)
  have hsum : ∑ v : Fin n, vertexDegree (edgeFamily G) v = 2 * (edgeFamily G).card :=
    sum_vertexDegree_eq_mul_card (isUniform_edgeFamily G)
  rw [sum_eigenvalues_sq_lapMatrix G]
  have hv1 : ∑ v : Fin n, (G.degree v : ℝ) ^ 2 =
      ∑ v : Fin n, ((vertexDegree (edgeFamily G) v : ℕ) : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun v _ ↦ by rw [vertexDegree_edgeFamily G v]
  have hv2 : ∑ v : Fin n, (G.degree v : ℝ) =
      ∑ v : Fin n, ((vertexDegree (edgeFamily G) v : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [vertexDegree_edgeFamily G v]
  have h1 : (∑ v : Fin n, ((vertexDegree (edgeFamily G) v : ℕ) : ℝ) ^ 2) =
      ((2 * (edgeFamily G).card + 2 * adjCount 2 (edgeFamily G) : ℕ) : ℝ) := by
    exact_mod_cast hsq
  have h2 : (∑ v : Fin n, ((vertexDegree (edgeFamily G) v : ℕ) : ℝ)) =
      ((2 * (edgeFamily G).card : ℕ) : ℝ) := by
    exact_mod_cast hsum
  rw [hv1, hv2, h1, h2, card_edgeFamily G]
  push_cast
  ring

/-- Second-moment defect identity for finite simple graphs (`\eqref{eq:defect}` for `k = 1`):
when `G` has nonincreasing vertex degrees, the gap between the second power sum of
`graphConjDegree G` and the second power sum of the Laplacian eigenvalues equals
`2 * shdef (edgeFamily G)`. -/
theorem graphSecondMomentDefect_eq_two_mul_shdef {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : Antitone fun v ↦ G.degree v) :
    (∑ r ∈ Finset.Icc 1 G.edgeFinset.card, ((graphConjDegree G r : ℝ) ^ 2)) -
      (∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) =
      2 * (shdef (edgeFamily G) : ℝ) := by
  have hshdef := shdef_eq_real (by decide : 2 ≤ 2) (isUniform_edgeFamily G)
  have hcard : (edgeFamily G).card = G.edgeFinset.card := card_edgeFamily G
  have hsum : ∑ v : Fin n, vertexDegree (edgeFamily G) v = 2 * (edgeFamily G).card :=
    sum_vertexDegree_eq_mul_card (isUniform_edgeFamily G)
  have hspec :
      ∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2 =
        4 * ((edgeFamily G).card : ℝ) + 2 * (adjCount 2 (edgeFamily G) : ℝ) := by
    rw [sum_eigenvalues_sq_lapMatrix_eq_adjCount G, hcard]
  have hconj :
      ∑ r ∈ Finset.Icc 1 G.edgeFinset.card, ((graphConjDegree G r : ℝ) ^ 2) =
        2 * ((edgeFamily G).card : ℝ) + 2 * (weightedDegreeSum (edgeFamily G) : ℝ) := by
    let F := edgeFamily G
    let d := vertexDegree F
    have hd_eq : d = fun v ↦ G.degree v := funext (vertexDegree_edgeFamily G)
    have hdegF : Antitone d := hd_eq ▸ hdeg
    have hconj_eq :
        ∀ r : ℕ, graphConjDegree G r = (Finset.univ.filter fun v : Fin n ↦ r ≤ d v).card := by
      intro r
      rw [graphConjDegree_eq_card_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← vertexDegree_edgeFamily G v]
    have hnat :
        ∑ r ∈ Finset.Icc 1 F.card, (graphConjDegree G r) ^ 2 =
          2 * F.card + 2 * weightedDegreeSum F := by
      have hsq_r : ∀ r : ℕ,
          (graphConjDegree G r) ^ 2 =
            ∑ u : Fin n, ∑ v : Fin n, if r ≤ min (d u) (d v) then 1 else 0 := by
        intro r
        rw [hconj_eq r, Finset.card_filter, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hu : r ≤ d u <;> by_cases hv : r ≤ d v <;> simp [hu, hv, le_min_iff]
      have hswap :
          (∑ r ∈ Finset.Icc 1 F.card, (graphConjDegree G r) ^ 2) =
            ∑ u : Fin n, ∑ v : Fin n, min (d u) (d v) := by
        simp_rw [hsq_r]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hle : min (d u) (d v) ≤ F.card :=
          (min_le_left _ _).trans (vertexDegree_le_card F u)
        rw [← Finset.card_filter]
        have hfilt : (Finset.Icc 1 F.card).filter (· ≤ min (d u) (d v)) =
            Finset.Icc 1 (min (d u) (d v)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
        rw [hfilt, Nat.card_Icc]
        omega
      have hmin : ∀ u v : Fin n,
          min (d u) (d v) =
            (if u = v then d u else 0) + (if u < v then d v else 0) +
              (if v < u then d u else 0) := by
        intro u v
        rcases lt_trichotomy u v with huv | rfl | hvu
        · have hne : u ≠ v := huv.ne
          have hnlt : ¬ (v < u) := fun h ↦ lt_asymm huv h
          have hdv : d v ≤ d u := hdegF huv.le
          simp [hne, huv, hnlt, min_eq_right hdv]
        · simp
        · have hne : v ≠ u := hvu.ne
          have hnlt : ¬ (u < v) := fun h ↦ lt_asymm hvu h
          have hdu : d u ≤ d v := hdegF hvu.le
          simp [hne.symm, hnlt, hvu, min_eq_left hdu]
      have hsplit :
          (∑ u : Fin n, ∑ v : Fin n, min (d u) (d v)) =
            (∑ u : Fin n, ∑ v : Fin n, if u = v then d u else 0) +
              (∑ u : Fin n, ∑ v : Fin n, if u < v then d v else 0) +
              (∑ u : Fin n, ∑ v : Fin n, if v < u then d u else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hmin u v
      have hdiag : (∑ u : Fin n, ∑ v : Fin n, if u = v then d u else 0) = 2 * F.card := by
        have hu : ∀ u : Fin n, (∑ v : Fin n, if u = v then d u else 0) = d u := by
          intro u
          rw [Finset.sum_eq_single u]
          · simp
          · intro v _ hvu
            simp [hvu.symm]
          · simp
        rw [Finset.sum_congr rfl fun u _ ↦ hu u]
        exact hsum
      have hlt_val : ∀ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ i < j).card = j.1 := by
        intro j
        rw [← Fintype.card_fin j.1, ← Finset.card_univ]
        refine Finset.card_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (· < j)) ↦
            (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin j.1))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          fun k _ ↦ ⟨⟨k.1, k.2.trans j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
      have hupper : (∑ u : Fin n, ∑ v : Fin n, if u < v then d v else 0) =
          weightedDegreeSum F := by
        rw [Finset.sum_comm, weightedDegreeSum_def]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hlt_val v]
      have hlower : (∑ u : Fin n, ∑ v : Fin n, if v < u then d u else 0) =
          weightedDegreeSum F := by
        rw [weightedDegreeSum_def]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hlt_val u]
      rw [hswap, hsplit, hdiag, hupper, hlower]
      omega
    rw [← hcard]
    exact_mod_cast hnat
  rw [hconj, hspec, hshdef]
  have hch : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
  rw [hch, one_mul]
  ring

/-- Infinite-sum (`PNat`) form of the graph second-moment defect identity. -/
theorem tsum_graphSecondMomentDefect_eq_two_mul_shdef {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : Antitone fun v ↦ G.degree v) :
    (∑' r : ℕ+, ((graphConjDegree G r : ℝ) ^ 2)) -
      (∑ i : Fin n, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) =
      2 * (shdef (edgeFamily G) : ℝ) := by
  rw [tsum_graphConjDegree_sq_eq]
  exact graphSecondMomentDefect_eq_two_mul_shdef G hdeg

end Papers.arxiv_2608_15358
