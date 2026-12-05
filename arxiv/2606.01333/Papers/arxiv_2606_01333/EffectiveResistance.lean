module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah Gold, "Adversarial Configurations for
   the ReCom Transition Function", arXiv:2606.01333, https://arxiv.org/abs/2606.01333. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_01333/README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatrixTree

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective Resistance and Uniform Spanning Trees

This module formalizes the electrical-network and uniform-spanning-tree preliminaries from
Section 2.2 of Micah Gold's *"Adversarial Configurations for the ReCom Transition Function"*
(`arXiv:2606.01333`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
on top of Kirchhoff's weighted matrix-tree theorem
(`SimpleGraph.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree`) and finite multigraphs
(`Cslib.Multigraph.toSimpleGraph`).

## Main definitions

- `Papers.arxiv_2606_01333.IsMultigraphSpanningTree`: a finite subset of edges of a multigraph
  `ends : E → Sym2 V` forming a spanning tree on `V`.
- `Papers.arxiv_2606_01333.multigraphLaplacian`, `Papers.arxiv_2606_01333.reducedLaplacian`:
  the combinatorial Laplacian and ground-deleted reduced Laplacian of a finite multigraph with unit
  resistors on every edge.
- `Papers.arxiv_2606_01333.effectiveResistance`: the effective resistance `R_{ab}` between
  vertices `a` and `b` in a finite multigraph (unit resistors per edge), characterized via
  Kirchhoff's current law (`multigraphLaplacian_mulVec_unitCurrentPotential`).
- `Papers.arxiv_2606_01333.simpleEffectiveResistance`: specialization to a finite simple graph.
- `Papers.arxiv_2606_01333.uniformSpanningTreePMF`,
  `Papers.arxiv_2606_01333.simpleUniformSpanningTreePMF`: uniform distributions over spanning
  trees of a connected finite multigraph or simple graph.

## Main results

- `Papers.arxiv_2606_01333.det_reducedLaplacian_eq_card_spanningTrees`: multigraph matrix-tree
  theorem relating the reduced Laplacian determinant to the spanning-tree count.
- `Papers.arxiv_2606_01333.effectiveResistance_eq_prob_mem_ust` and
  `Papers.arxiv_2606_01333.simpleEffectiveResistance_eq_prob_mem_ust`: Lemma 1
  (`lem:resistance-tree`), `R_{ab} = ℙ[e* ∈ T]` for a uniform spanning tree `T`.
- `Papers.arxiv_2606_01333.one_div_deg_le_effectiveResistance` and
  `Papers.arxiv_2606_01333.one_div_degree_le_simpleEffectiveResistance`: Lemma 2
  (`lem:degree-bound`), `R_{ab} ≥ 1 / deg(a)`.
-/

public section

open scoped BigOperators
open Matrix Finset

namespace Papers.arxiv_2606_01333

section MultigraphSpanningTrees

variable {V E : Type*}

/-- The edge multiplicity of an unordered vertex pair `s` in the multigraph `ends : E → Sym2 V`. -/
noncomputable def edgeMultiplicity [Fintype E] (ends : E → Sym2 V) (s : Sym2 V) : ℕ := by
  classical
  exact #(Finset.univ.filter fun e => ends e = s)

/-- The non-loop degree of a vertex `v` in the multigraph `ends : E → Sym2 V`, equal to the number
of non-loop edges incident to `v`. -/
noncomputable def multigraphDeg [Fintype E] (ends : E → Sym2 V) (v : V) : ℕ := by
  classical
  exact #(Finset.univ.filter fun e => v ∈ ends e ∧ ¬(ends e).IsDiag)

theorem multigraphDeg_eq_card_filter [Fintype E] [DecidableEq V] (ends : E → Sym2 V) (v : V) :
    multigraphDeg ends v = #(Finset.univ.filter fun e => v ∈ ends e ∧ ¬(ends e).IsDiag) := by
  classical
  rw [multigraphDeg]
  congr 1; ext e; simp

/-- A finite set `F : Finset E` is a **spanning tree** of the multigraph `ends : E → Sym2 V` if its
image forms a simple tree on `V` and `F.card + 1 = Fintype.card V` (which forces `F` to contain no
self-loops and no parallel edges). -/
def IsMultigraphSpanningTree [Fintype V] (ends : E → Sym2 V) (F : Finset E) : Prop :=
  (SimpleGraph.fromEdgeSet (ends '' (F : Set E))).IsTree ∧ F.card + 1 = Fintype.card V

theorem isMultigraphSpanningTree_iff [Fintype V] {ends : E → Sym2 V} {F : Finset E} :
    IsMultigraphSpanningTree ends F ↔
      (SimpleGraph.fromEdgeSet (ends '' (F : Set E))).IsTree ∧ F.card + 1 = Fintype.card V :=
  Iff.rfl

/-- The finite set of all spanning trees of a finite multigraph `ends : E → Sym2 V`. -/
noncomputable def multigraphSpanningTrees [Fintype V] [Fintype E] (ends : E → Sym2 V) :
    Finset (Finset E) := by
  classical
  exact Finset.univ.filter (IsMultigraphSpanningTree ends)

@[simp]
theorem mem_multigraphSpanningTrees [Fintype V] [Fintype E] {ends : E → Sym2 V} {F : Finset E} :
    F ∈ multigraphSpanningTrees ends ↔ IsMultigraphSpanningTree ends F := by
  classical
  simp [multigraphSpanningTrees]

theorem IsMultigraphSpanningTree.fromEdgeSet_le [Fintype V] {ends : E → Sym2 V} {F : Finset E}
    (_ : IsMultigraphSpanningTree ends F) :
    SimpleGraph.fromEdgeSet (ends '' (F : Set E)) ≤ Cslib.Multigraph.toSimpleGraph ends := by
  intro u v huv
  rw [SimpleGraph.fromEdgeSet_adj] at huv
  rw [Cslib.Multigraph.toSimpleGraph_adj]
  rcases huv with ⟨⟨e, _, he⟩, hne⟩
  exact ⟨hne, e, he⟩

theorem IsMultigraphSpanningTree.not_isDiag_of_mem [Fintype V] {ends : E → Sym2 V} {F : Finset E}
    (hF : IsMultigraphSpanningTree ends F) {e : E} (he : e ∈ F) : ¬(ends e).IsDiag := by
  classical
  set T := SimpleGraph.fromEdgeSet (ends '' (F : Set E))
  have hTcard : #(T.edgeFinset) + 1 = Fintype.card V := hF.1.card_edgeFinset
  have hsub : T.edgeFinset ⊆ F.image ends := by
    intro s hs
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet] at hs
    rcases hs.1 with ⟨e', he', rfl⟩
    exact Finset.mem_image_of_mem ends he'
  intro hdiag
  have hlt : #(T.edgeFinset) < #(F.image ends) := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩)
    have hmem : ends e ∈ T.edgeFinset := heq ▸ Finset.mem_image_of_mem ends he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet] at hmem
    exact hmem.2 hdiag
  have hle : #(F.image ends) ≤ F.card := Finset.card_image_le
  have hFcard := hF.2
  omega

theorem IsMultigraphSpanningTree.injOn_ends [Fintype V] {ends : E → Sym2 V} {F : Finset E}
    (hF : IsMultigraphSpanningTree ends F) : Set.InjOn ends (F : Set E) := by
  classical
  set T := SimpleGraph.fromEdgeSet (ends '' (F : Set E))
  have hTcard : #(T.edgeFinset) + 1 = Fintype.card V := hF.1.card_edgeFinset
  have hsub : T.edgeFinset ⊆ F.image ends := by
    intro s hs
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet] at hs
    rcases hs.1 with ⟨e', he', rfl⟩
    exact Finset.mem_image_of_mem ends he'
  have hcard_eq : #(F.image ends) = F.card := by
    have h1 := Finset.card_le_card hsub
    have h2 : #(F.image ends) ≤ F.card := Finset.card_image_le
    have hFcard := hF.2
    omega
  exact Finset.injOn_of_card_image_eq hcard_eq

theorem IsMultigraphSpanningTree.edgeSet_fromEdgeSet [Fintype V] {ends : E → Sym2 V} {F : Finset E}
    (hF : IsMultigraphSpanningTree ends F) :
    (SimpleGraph.fromEdgeSet (ends '' (F : Set E))).edgeSet = ends '' (F : Set E) := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext s
  simp only [Set.mem_sdiff, and_iff_left_iff_imp]
  rintro ⟨e, he, rfl⟩
  exact hF.not_isDiag_of_mem he

/-- A connected spanning edge-set `F` of size `|V| - 1` is automatically a spanning tree. -/
theorem isMultigraphSpanningTree_iff_connected [Fintype V] {ends : E → Sym2 V} {F : Finset E} :
    IsMultigraphSpanningTree ends F ↔
      (SimpleGraph.fromEdgeSet (ends '' (F : Set E))).Connected ∧
        F.card + 1 = Fintype.card V := by
  classical
  constructor
  · intro h
    exact ⟨h.1.connected, h.2⟩
  · rintro ⟨hconn, hcard⟩
    refine ⟨SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩, hcard⟩
    set T := SimpleGraph.fromEdgeSet (ends '' (F : Set E))
    have hge : Fintype.card V ≤ #(T.edgeFinset) + 1 := by
      obtain ⟨S, hST, hStree⟩ := hconn.exists_isTree_le
      have hScard : #(S.edgeFinset) + 1 = Fintype.card V := hStree.card_edgeFinset
      have hle : #(S.edgeFinset) ≤ #(T.edgeFinset) :=
        Finset.card_le_card (by
          intro s hs
          rw [SimpleGraph.mem_edgeFinset] at hs ⊢
          exact SimpleGraph.edgeSet_mono hST hs)
      omega
    have hle : #(T.edgeFinset) ≤ F.card := by
      calc #(T.edgeFinset) ≤ #(F.image ends) := Finset.card_le_card (by
            intro s hs
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet] at hs
            rcases hs.1 with ⟨e', he', rfl⟩
            exact Finset.mem_image_of_mem ends he')
        _ ≤ F.card := Finset.card_image_le
    have hTedge : Fintype.card T.edgeSet = #(T.edgeFinset) := (Set.toFinset_card _).symm
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hTedge]
    omega

/-- A finite connected multigraph has at least one spanning tree. -/
theorem multigraphSpanningTrees_nonempty [Fintype V] [Fintype E] {ends : E → Sym2 V}
    (hconn : (Cslib.Multigraph.toSimpleGraph ends).Connected) :
    (multigraphSpanningTrees ends).Nonempty := by
  classical
  obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
  have hex : ∀ s ∈ T.edgeFinset, ∃ e : E, ends e = s := by
    intro s hs
    rw [SimpleGraph.mem_edgeFinset] at hs
    have hmem : s ∈ (Cslib.Multigraph.toSimpleGraph ends).edgeSet :=
      SimpleGraph.edgeSet_mono hTle hs
    rw [Cslib.Multigraph.edgeSet_toSimpleGraph] at hmem
    exact hmem.1
  choose f hf using fun s : T.edgeFinset => hex s.1 s.2
  let F : Finset E := Finset.univ.image f
  have hfinj : Function.Injective f := by
    intro s₁ s₂ h
    apply Subtype.ext
    rw [← hf s₁, ← hf s₂, h]
  have himg : ends '' (F : Set E) = T.edgeSet := by
    ext s
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases Finset.mem_image.mp he with ⟨x, -, rfl⟩
      rw [hf x]
      exact SimpleGraph.mem_edgeFinset.mp x.2
    · intro hs
      let x : T.edgeFinset := ⟨s, SimpleGraph.mem_edgeFinset.mpr hs⟩
      exact ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x), hf x⟩
  refine ⟨F, mem_multigraphSpanningTrees.mpr ⟨?_, ?_⟩⟩
  · rw [himg, SimpleGraph.fromEdgeSet_edgeSet]
    exact hTtree
  · have hcardF : F.card = #(T.edgeFinset) := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe]
    rw [hcardF]
    exact hTtree.card_edgeFinset

/-- Grouping multigraph spanning trees by their underlying simple tree `T ≤ toSimpleGraph ends`:
the count of multigraph spanning trees equals the weighted sum over simple spanning trees. -/
theorem card_multigraphSpanningTrees_eq_sum_simple [Fintype V] [Fintype E]
    (ends : E → Sym2 V) :
    ((#(multigraphSpanningTrees ends) : ℕ) : ℝ) =
      ∑ᶠ (T : SimpleGraph V) (_ : T ≤ Cslib.Multigraph.toSimpleGraph ends ∧ T.IsTree),
        ∏ᶠ s ∈ T.edgeSet, (edgeMultiplicity ends s : ℝ) := by
  classical
  let G := Cslib.Multigraph.toSimpleGraph ends
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter fun T => T ≤ G ∧ T.IsTree
  have hpart : #(multigraphSpanningTrees ends) =
      ∑ T ∈ S, #(Finset.univ.filter fun F : Finset E =>
        IsMultigraphSpanningTree ends F ∧ SimpleGraph.fromEdgeSet (ends '' (F : Set E)) = T) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext F
      simp only [mem_multigraphSpanningTrees, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, S, G]
      constructor
      · intro hF
        exact ⟨SimpleGraph.fromEdgeSet (ends '' (F : Set E)), ⟨hF.fromEdgeSet_le, hF.1⟩, hF, rfl⟩
      · rintro ⟨_, _, hF, _⟩
        exact hF
    · intro T₁ _ T₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro F h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hfiber : ∀ T ∈ S,
      #(Finset.univ.filter fun F : Finset E =>
        IsMultigraphSpanningTree ends F ∧ SimpleGraph.fromEdgeSet (ends '' (F : Set E)) = T) =
      ∏ s ∈ T.edgeFinset, edgeMultiplicity ends s := by
    intro T hT
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    let Fib := {F : Finset E // IsMultigraphSpanningTree ends F ∧
      SimpleGraph.fromEdgeSet (ends '' (F : Set E)) = T}
    let Sec := (s : T.edgeFinset) → {e : E // ends e = s.1}
    let toSec : Fib → Sec := fun F s =>
      have hs : s.1 ∈ ends '' (F.1 : Set E) := by
        rw [← F.2.1.edgeSet_fromEdgeSet, F.2.2]
        exact SimpleGraph.mem_edgeFinset.mp s.2
      ⟨Classical.choose hs, (Classical.choose_spec hs).2⟩
    let ofSec : Sec → Fib := fun g =>
      let F : Finset E := Finset.univ.image fun s => (g s).1
      have hginj : Function.Injective (fun s => (g s).1) := by
        intro s₁ s₂ h
        dsimp only at h
        apply Subtype.ext
        rw [← (g s₁).2, ← (g s₂).2, h]
      have himg : ends '' (F : Set E) = T.edgeSet := by
        ext x
        constructor
        · rintro ⟨e, he, rfl⟩
          rcases Finset.mem_image.mp he with ⟨s, -, rfl⟩
          rw [(g s).2]
          exact SimpleGraph.mem_edgeFinset.mp s.2
        · intro hx
          let s : T.edgeFinset := ⟨x, SimpleGraph.mem_edgeFinset.mpr hx⟩
          exact ⟨(g s).1, Finset.mem_image_of_mem _ (Finset.mem_univ s), (g s).2⟩
      have hF : IsMultigraphSpanningTree ends F := by
        refine ⟨?_, ?_⟩
        · rw [himg, SimpleGraph.fromEdgeSet_edgeSet]
          exact hT.2
        · have hcardF : F.card = #(T.edgeFinset) := by
            rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe]
          rw [hcardF]
          exact hT.2.card_edgeFinset
      ⟨F, hF, by rw [himg, SimpleGraph.fromEdgeSet_edgeSet]⟩
    have hEquiv : Fib ≃ Sec :=
      { toFun := toSec
        invFun := ofSec
        left_inv := fun F => by
          apply Subtype.ext
          ext e
          simp only [ofSec, toSec, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨s, hs⟩
            rw [← hs]
            exact (Classical.choose_spec (by
              rw [← F.2.1.edgeSet_fromEdgeSet, F.2.2]
              exact SimpleGraph.mem_edgeFinset.mp s.2 : s.1 ∈ ends '' (F.1 : Set E))).1
          · intro he
            have hes : ends e ∈ T.edgeFinset := by
              rw [SimpleGraph.mem_edgeFinset, ← F.2.2, F.2.1.edgeSet_fromEdgeSet]
              exact ⟨e, he, rfl⟩
            let s : T.edgeFinset := ⟨ends e, hes⟩
            refine ⟨s, ?_⟩
            have hspec := Classical.choose_spec (by
              rw [← F.2.1.edgeSet_fromEdgeSet, F.2.2]
              exact SimpleGraph.mem_edgeFinset.mp s.2 : s.1 ∈ ends '' (F.1 : Set E))
            exact F.2.1.injOn_ends hspec.1 he hspec.2
        right_inv := fun g => by
          funext s
          apply Subtype.ext
          dsimp [toSec, ofSec]
          have hspec := Classical.choose_spec (by
            rw [← (ofSec g).2.1.edgeSet_fromEdgeSet, (ofSec g).2.2]
            exact SimpleGraph.mem_edgeFinset.mp s.2 : s.1 ∈ ends '' ((ofSec g).1 : Set E))
          rcases Finset.mem_image.mp hspec.1 with ⟨s', -, hs'⟩
          have hss : s' = s := Subtype.ext (by rw [← (g s').2, hs', hspec.2])
          exact hs'.symm.trans (by rw [hss]) }
    have hcard_fib :
        #(Finset.univ.filter fun F : Finset E =>
          IsMultigraphSpanningTree ends F ∧
            SimpleGraph.fromEdgeSet (ends '' (F : Set E)) = T) = Fintype.card Fib := by
      rw [Fintype.card_subtype]
    rw [hcard_fib, Fintype.card_congr hEquiv, Fintype.card_pi]
    rw [← Finset.prod_coe_sort T.edgeFinset (fun s => edgeMultiplicity ends s)]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [edgeMultiplicity, Fintype.card_subtype]
  rw [hpart, Finset.sum_congr rfl hfiber]
  push_cast
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  symm
  rw [Finset.sum_subtype S (p := fun T => T ≤ G ∧ T.IsTree) (fun T => by simp [S])]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype]
  rw [← Finset.prod_coe_sort T.1.edgeFinset (fun s => (edgeMultiplicity ends s : ℝ))]
  refine Finset.prod_bij (fun x _ => ⟨x.1, SimpleGraph.mem_edgeFinset.mpr x.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (by simpa using congr_arg Subtype.val h))
    (fun y _ => ⟨⟨y.1, SimpleGraph.mem_edgeFinset.mp y.2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Fiber count for spanning trees containing a fixed non-loop edge `e₀`:
the count of spanning trees `F` with `e₀ ∈ F` equals the weighted sum over simple spanning trees
containing `ends e₀`, omitting the weight of `ends e₀`. -/
theorem card_multigraphSpanningTrees_mem_eq_sum_simple [Fintype V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) {e₀ : E} (hne : ¬(ends e₀).IsDiag) :
    ((#((multigraphSpanningTrees ends).filter fun F => e₀ ∈ F) : ℕ) : ℝ) =
      ∑ᶠ (T : SimpleGraph V) (_ : T ≤ Cslib.Multigraph.toSimpleGraph ends ∧ T.IsTree),
        @ite _ (ends e₀ ∈ T.edgeSet) (Classical.propDecidable _)
          (∏ᶠ s ∈ T.edgeSet \ {ends e₀}, (edgeMultiplicity ends s : ℝ))
          0 := by
  classical
  let G := Cslib.Multigraph.toSimpleGraph ends
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter fun T => T ≤ G ∧ T.IsTree
  have hpart : #((multigraphSpanningTrees ends).filter fun F => e₀ ∈ F) =
      ∑ T ∈ S, #(Finset.univ.filter fun F : Finset E =>
        IsMultigraphSpanningTree ends F ∧ e₀ ∈ F ∧
          SimpleGraph.fromEdgeSet (ends '' (F : Set E)) = T) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext F
      simp only [Finset.mem_filter, mem_multigraphSpanningTrees, Finset.mem_biUnion,
        Finset.mem_univ, true_and, S, G]
      constructor
      · rintro ⟨hF, he₀⟩
        exact ⟨SimpleGraph.fromEdgeSet (ends '' (F : Set E)),
          ⟨hF.fromEdgeSet_le, hF.1⟩, hF, he₀, rfl⟩
      · rintro ⟨_, _, hF, he₀, _⟩
        exact ⟨hF, he₀⟩
    · intro T₁ _ T₂ _ hne'
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro F h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne' (h1.2.2.symm.trans h2.2.2)
  have hfiber : ∀ T ∈ S,
      #(Finset.univ.filter fun F : Finset E =>
        IsMultigraphSpanningTree ends F ∧ e₀ ∈ F ∧
          SimpleGraph.fromEdgeSet (ends '' (F : Set E)) = T) =
      if ends e₀ ∈ T.edgeFinset then
        ∏ s ∈ T.edgeFinset.erase (ends e₀), edgeMultiplicity ends s
      else 0 := by
    intro T hT
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    split_ifs with hmem
    · let Fib := {F : Finset E // IsMultigraphSpanningTree ends F ∧ e₀ ∈ F ∧
        SimpleGraph.fromEdgeSet (ends '' (F : Set E)) = T}
      let Sec := (s : (T.edgeFinset.erase (ends e₀))) → {e : E // ends e = s.1}
      let toSec : Fib → Sec := fun F s =>
        have hs : s.1 ∈ ends '' (F.1 : Set E) := by
          rw [← F.2.1.edgeSet_fromEdgeSet, F.2.2.2]
          exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase s.2)
        ⟨Classical.choose hs, (Classical.choose_spec hs).2⟩
      let ofSec : Sec → Fib := fun g =>
        let F' : Finset E := Finset.univ.image fun s => (g s).1
        let F : Finset E := insert e₀ F'
        have hginj : Function.Injective (fun s => (g s).1) := by
          intro s₁ s₂ h
          dsimp only at h
          apply Subtype.ext
          rw [← (g s₁).2, ← (g s₂).2, h]
        have he₀_notMem : e₀ ∉ F' := by
          intro h
          rcases Finset.mem_image.mp h with ⟨s, -, hs⟩
          exact (Finset.ne_of_mem_erase s.2) (by rw [← (g s).2, hs])
        have himg : ends '' (F : Set E) = T.edgeSet := by
          ext x
          constructor
          · rintro ⟨e, he, rfl⟩
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact SimpleGraph.mem_edgeFinset.mp hmem
            · rcases Finset.mem_image.mp he' with ⟨s, -, rfl⟩
              rw [(g s).2]
              exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase s.2)
          · intro hx
            by_cases hxe : x = ends e₀
            · subst hxe
              exact ⟨e₀, Finset.mem_insert_self e₀ F', rfl⟩
            · let s : (T.edgeFinset.erase (ends e₀)) :=
                ⟨x, Finset.mem_erase.mpr ⟨hxe, SimpleGraph.mem_edgeFinset.mpr hx⟩⟩
              exact ⟨(g s).1, Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_univ s)), (g s).2⟩
        have hF : IsMultigraphSpanningTree ends F := by
          refine ⟨?_, ?_⟩
          · rw [himg, SimpleGraph.fromEdgeSet_edgeSet]
            exact hT.2
          · have hcardF : F.card = #(T.edgeFinset) := by
              rw [Finset.card_insert_of_notMem he₀_notMem,
                Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe,
                Finset.card_erase_add_one hmem]
            rw [hcardF]
            exact hT.2.card_edgeFinset
        ⟨F, hF, Finset.mem_insert_self e₀ F', by rw [himg, SimpleGraph.fromEdgeSet_edgeSet]⟩
      have hEquiv : Fib ≃ Sec :=
        { toFun := toSec
          invFun := ofSec
          left_inv := fun F => by
            apply Subtype.ext
            ext e
            simp only [ofSec, toSec, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨s, hs⟩)
              · exact F.2.2.1
              · rw [← hs]
                exact (Classical.choose_spec (by
                  rw [← F.2.1.edgeSet_fromEdgeSet, F.2.2.2]
                  exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase s.2) :
                    s.1 ∈ ends '' (F.1 : Set E))).1
            · intro he
              by_cases hee₀ : e = e₀
              · exact Or.inl hee₀
              · right
                have hne_ends : ends e ≠ ends e₀ := fun h =>
                  hee₀ (F.2.1.injOn_ends he F.2.2.1 h)
                have hes : ends e ∈ T.edgeFinset.erase (ends e₀) :=
                  Finset.mem_erase.mpr ⟨hne_ends, by
                    rw [SimpleGraph.mem_edgeFinset, ← F.2.2.2, F.2.1.edgeSet_fromEdgeSet]
                    exact ⟨e, he, rfl⟩⟩
                let s : (T.edgeFinset.erase (ends e₀)) := ⟨ends e, hes⟩
                refine ⟨s, ?_⟩
                have hspec := Classical.choose_spec (by
                  rw [← F.2.1.edgeSet_fromEdgeSet, F.2.2.2]
                  exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase s.2) :
                    s.1 ∈ ends '' (F.1 : Set E))
                exact F.2.1.injOn_ends hspec.1 he hspec.2
          right_inv := fun g => by
            funext s
            apply Subtype.ext
            dsimp [toSec, ofSec]
            have hspec := Classical.choose_spec (by
              rw [← (ofSec g).2.1.edgeSet_fromEdgeSet, (ofSec g).2.2.2]
              exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase s.2) :
                s.1 ∈ ends '' ((ofSec g).1 : Set E))
            rcases Finset.mem_insert.mp hspec.1 with hEq | hMem
            · exfalso
              exact (Finset.ne_of_mem_erase s.2) (by rw [← hspec.2, hEq])
            · rcases Finset.mem_image.mp hMem with ⟨s', -, hs'⟩
              have hss : s' = s := Subtype.ext (by rw [← (g s').2, hs', hspec.2])
              exact hs'.symm.trans (by rw [hss]) }
      have hcard_fib :
          #(Finset.univ.filter fun F : Finset E =>
            IsMultigraphSpanningTree ends F ∧ e₀ ∈ F ∧
              SimpleGraph.fromEdgeSet (ends '' (F : Set E)) = T) = Fintype.card Fib := by
        rw [Fintype.card_subtype]
      rw [hcard_fib, Fintype.card_congr hEquiv, Fintype.card_pi]
      rw [← Finset.prod_coe_sort (T.edgeFinset.erase (ends e₀))
        (fun s => edgeMultiplicity ends s)]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [edgeMultiplicity, Fintype.card_subtype]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro F _ h
      apply hmem
      rw [SimpleGraph.mem_edgeFinset, ← h.2.2, h.1.edgeSet_fromEdgeSet]
      exact ⟨e₀, h.2.1, rfl⟩
  rw [hpart, Finset.sum_congr rfl hfiber]
  push_cast
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  symm
  rw [Finset.sum_subtype S (p := fun T => T ≤ G ∧ T.IsTree) (fun T => by simp [S])]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hmem : ends e₀ ∈ T.1.edgeSet
  · have hmem' : ends e₀ ∈ T.1.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hmem
    simp only [hmem, hmem', ↓reduceIte]
    rw [← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype]
    rw [← Finset.prod_coe_sort (T.1.edgeFinset.erase (ends e₀))
      (fun s => (edgeMultiplicity ends s : ℝ))]
    refine Finset.prod_bij
      (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2.2, SimpleGraph.mem_edgeFinset.mpr x.2.1⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (by simpa using congr_arg Subtype.val h))
      (fun y _ => ⟨⟨y.1, SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase y.2),
        Finset.ne_of_mem_erase y.2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  · have hmem' : ends e₀ ∉ T.1.edgeFinset := by
      simpa [SimpleGraph.mem_edgeFinset] using hmem
    simp [hmem, hmem']

end MultigraphSpanningTrees

section EffectiveResistanceCore

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The real edge-weight function of a multigraph with unit resistors on every edge:
the conductance between two vertices is the number of edges connecting them. -/
noncomputable def unitWeight (ends : E → Sym2 V) (s : Sym2 V) : ℝ :=
  (edgeMultiplicity ends s : ℝ)

/-- The combinatorial Laplacian matrix of a finite multigraph with unit resistors on every edge. -/
noncomputable def multigraphLaplacian (ends : E → Sym2 V) : Matrix V V ℝ := by
  classical
  exact ((Cslib.Multigraph.toSimpleGraph ends).weightedAdjMatrix (unitWeight ends)).laplacian

/-- The reduced Laplacian obtained by grounding vertex `b` (deleting row and column `b`). -/
noncomputable def reducedLaplacian (ends : E → Sym2 V) (b : V) :
    Matrix {v // v ≠ b} {v // v ≠ b} ℝ :=
  (multigraphLaplacian ends).submatrix Subtype.val Subtype.val

/-- Multigraph matrix-tree theorem: for every vertex `b`, the determinant of the reduced Laplacian
equals the number of spanning trees of the multigraph `ends : E → Sym2 V`. -/
theorem det_reducedLaplacian_eq_card_spanningTrees (ends : E → Sym2 V) (b : V) :
    (reducedLaplacian ends b).det = (#(multigraphSpanningTrees ends) : ℝ) := by
  classical
  rw [reducedLaplacian, multigraphLaplacian]
  convert SimpleGraph.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree
    (G := Cslib.Multigraph.toSimpleGraph ends) (unitWeight ends) b using 1
  exact card_multigraphSpanningTrees_eq_sum_simple ends

/-- In a connected finite multigraph, the reduced Laplacian has strictly positive determinant. -/
theorem det_reducedLaplacian_pos {ends : E → Sym2 V}
    (hconn : (Cslib.Multigraph.toSimpleGraph ends).Connected) (b : V) :
    0 < (reducedLaplacian ends b).det := by
  rw [det_reducedLaplacian_eq_card_spanningTrees]
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr (multigraphSpanningTrees_nonempty hconn))

theorem det_reducedLaplacian_ne_zero {ends : E → Sym2 V}
    (hconn : (Cslib.Multigraph.toSimpleGraph ends).Connected) (b : V) :
    (reducedLaplacian ends b).det ≠ 0 :=
  (det_reducedLaplacian_pos hconn b).ne'

/-- The unit-current electrical potential `φ : V → ℝ` grounded at `b` (`φ b = 0`) driving one unit
of current from `a` to `b` (`L φ = e_a - e_b`). -/
noncomputable def unitCurrentPotential (ends : E → Sym2 V) (a b : V) : V → ℝ := by
  classical
  exact fun v =>
    if hv : v = b then 0
    else if hab : a = b then 0
    else ((reducedLaplacian ends b)⁻¹.mulVec (Pi.single ⟨a, hab⟩ 1)) ⟨v, hv⟩

/-- The **effective resistance** `R_{ab}` between vertices `a` and `b` in the finite multigraph
`ends : E → Sym2 V` with unit resistors on every edge: the voltage `φ(a) - φ(b)` required to drive
one unit of current from `a` to `b`. -/
noncomputable def effectiveResistance (ends : E → Sym2 V) (a b : V) : ℝ :=
  unitCurrentPotential ends a b a - unitCurrentPotential ends a b b

theorem effectiveResistance_self (ends : E → Sym2 V) (a : V) :
    effectiveResistance ends a a = 0 := by
  simp [effectiveResistance, unitCurrentPotential]

theorem effectiveResistance_eq_inv_apply (ends : E → Sym2 V) {a b : V} (hab : a ≠ b) :
    effectiveResistance ends a b = (reducedLaplacian ends b)⁻¹ ⟨a, hab⟩ ⟨a, hab⟩ := by
  classical
  simp only [effectiveResistance, unitCurrentPotential, hab, ↓reduceDIte, sub_zero]
  rw [Matrix.mulVec_single_one]
  rfl

theorem unitCurrentPotential_ground (ends : E → Sym2 V) (a b : V) :
    unitCurrentPotential ends a b b = 0 := by
  simp [unitCurrentPotential]

private theorem multigraphLaplacian_isSymm (ends : E → Sym2 V) :
    (multigraphLaplacian ends).IsSymm := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, multigraphLaplacian, Matrix.laplacian_apply,
    SimpleGraph.weightedAdjMatrix_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · simp only [huv, Ne.symm huv, ↓reduceIte, zero_sub, neg_inj]
    by_cases hadj : (Cslib.Multigraph.toSimpleGraph ends).Adj u v
    · have hadj' : (Cslib.Multigraph.toSimpleGraph ends).Adj v u := hadj.symm
      simp [hadj, hadj', Sym2.eq_swap]
    · have hadj' : ¬(Cslib.Multigraph.toSimpleGraph ends).Adj v u := fun h => hadj h.symm
      simp [hadj, hadj']

/-- The potential `unitCurrentPotential ends a b` solves Kirchhoff's current law
`L φ = e_a - e_b` on any connected finite multigraph. -/
theorem multigraphLaplacian_mulVec_unitCurrentPotential {ends : E → Sym2 V}
    (hconn : (Cslib.Multigraph.toSimpleGraph ends).Connected) (a b : V) :
    (multigraphLaplacian ends).mulVec (unitCurrentPotential ends a b) =
      Pi.single a 1 - Pi.single b 1 := by
  classical
  by_cases hab : a = b
  · subst hab
    have hzero : unitCurrentPotential ends a a = 0 := by
      ext v
      by_cases hv : v = a <;> simp [unitCurrentPotential, hv]
    rw [hzero, Matrix.mulVec_zero, sub_self]
  have hunit : IsUnit (reducedLaplacian ends b).det :=
    isUnit_iff_ne_zero.mpr (det_reducedLaplacian_ne_zero hconn b)
  have hmul : reducedLaplacian ends b * (reducedLaplacian ends b)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hrowsum : ∀ u : V, ∑ v : V, multigraphLaplacian ends u v = 0 := by
    intro u
    simp only [multigraphLaplacian, Matrix.laplacian_apply, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  have hsymm := multigraphLaplacian_isSymm ends
  have hcolsum : ∀ v : V, ∑ u : V, multigraphLaplacian ends u v = 0 := by
    intro v
    have h' : ∀ u, multigraphLaplacian ends u v = multigraphLaplacian ends v u := fun u => by
      have := congr_fun (congr_fun hsymm v) u
      simpa using this
    simp_rw [h']
    exact hrowsum v
  have hne_eq : ∀ u : {v // v ≠ b},
      (multigraphLaplacian ends).mulVec (unitCurrentPotential ends a b) u.1 =
        (Pi.single (M := fun _ => ℝ) (⟨a, hab⟩ : {v // v ≠ b}) (1 : ℝ)) u := by
    intro u
    have h1 : (multigraphLaplacian ends).mulVec (unitCurrentPotential ends a b) u.1 =
        ((reducedLaplacian ends b).mulVec
          ((reducedLaplacian ends b)⁻¹.mulVec
            (Pi.single (M := fun _ => ℝ) (⟨a, hab⟩ : {v // v ≠ b}) (1 : ℝ)))) u := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      rw [unitCurrentPotential_ground, mul_zero, zero_add]
      symm
      refine Finset.sum_bij (fun x _ => x.1)
        (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun x₁ _ x₂ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩) ?_
      intro x _
      simp [reducedLaplacian, unitCurrentPotential, x.2, hab]
    rw [h1, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  ext v
  by_cases hv : v = b
  · subst v
    have hsum_zero :
        ∑ u : V, (multigraphLaplacian ends).mulVec (unitCurrentPotential ends a b) u = 0 := by
      simp_rw [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [← Finset.sum_mul, hcolsum w, zero_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hsum_zero
    have hrest :
        ∑ u ∈ Finset.univ.erase b,
            (multigraphLaplacian ends).mulVec (unitCurrentPotential ends a b) u = 1 := by
      have hbij :
          ∑ u ∈ Finset.univ.erase b,
              (multigraphLaplacian ends).mulVec (unitCurrentPotential ends a b) u =
            ∑ u : {x // x ≠ b}, (Pi.single (⟨a, hab⟩ : {x // x ≠ b}) (1 : ℝ)) u := by
        symm
        refine Finset.sum_bij (fun x _ => x.1)
          (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
          (fun x₁ _ x₂ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩) ?_
        intro x _
        exact (hne_eq x).symm
      rw [hbij]
      simp
    simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hab), zero_sub]
    linarith
  · have h := hne_eq ⟨v, hv⟩
    simp only [Pi.sub_apply, Pi.single_eq_of_ne hv, sub_zero]
    by_cases hva : v = a
    · subst hva
      simpa using h
    · have hne' : (⟨v, hv⟩ : {x // x ≠ b}) ≠ ⟨a, hab⟩ := fun heq => hva (congr_arg Subtype.val heq)
      simpa [hva, hne'] using h

/-- The reduced Laplacian is symmetric positive semidefinite: `x ⬝ᵥ (L_b *ᵥ x) ≥ 0` for all `x`. -/
theorem reducedLaplacian_quadForm_nonneg (ends : E → Sym2 V) (b : V) (x : {v // v ≠ b} → ℝ) :
    0 ≤ x ⬝ᵥ (reducedLaplacian ends b).mulVec x := by
  classical
  let G := Cslib.Multigraph.toSimpleGraph ends
  let N : Matrix {v // v ≠ b} G.edgeSet ℝ :=
    (G.orientedIncMatrix.map (Int.cast : ℤ → ℝ)).submatrix Subtype.val id
  have hfac : reducedLaplacian ends b =
      (N * Matrix.diagonal fun e : G.edgeSet => unitWeight ends e) * Nᵀ := by
    rw [reducedLaplacian, multigraphLaplacian]
    convert (by
      rw [← SimpleGraph.orientedIncMatrix_map_mul_diagonal_mul_transpose
            (G := G) (w := unitWeight ends),
        Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
      rfl :
        ((G.weightedAdjMatrix (unitWeight ends)).laplacian).submatrix Subtype.val Subtype.val =
          (N * Matrix.diagonal fun e : G.edgeSet => unitWeight ends e) * Nᵀ)
  rw [hfac, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec]
  rw [← Matrix.mulVec_transpose, dotProduct]
  refine Finset.sum_nonneg fun e _ => ?_
  simp only [Matrix.mulVec_diagonal]
  have hw : 0 ≤ unitWeight ends e := Nat.cast_nonneg _
  have hsq : Nᵀ.mulVec x e * (unitWeight ends e * Nᵀ.mulVec x e) =
      unitWeight ends e * (Nᵀ.mulVec x e) ^ 2 := by ring
  rw [hsq]
  positivity

/-- The `(a, a)` diagonal entry of the reduced Laplacian equals the non-loop degree of `a`. -/
theorem reducedLaplacian_diag_eq_deg (ends : E → Sym2 V) {a b : V} (hab : a ≠ b) :
    reducedLaplacian ends b ⟨a, hab⟩ ⟨a, hab⟩ = (multigraphDeg ends a : ℝ) := by
  classical
  let G := Cslib.Multigraph.toSimpleGraph ends
  have hcard : multigraphDeg ends a =
      ∑ v ∈ Finset.univ.filter (G.Adj a), edgeMultiplicity ends s(a, v) := by
    rw [multigraphDeg]
    have hbi :
        ∑ v ∈ Finset.univ.filter (G.Adj a), edgeMultiplicity ends s(a, v) =
          #((Finset.univ.filter (G.Adj a)).biUnion fun v =>
            Finset.univ.filter fun e : E => ends e = s(a, v)) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [edgeMultiplicity]; congr 1; ext e; simp
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (Sym2.congr_right.mp (h1.symm.trans h2))
    rw [hbi]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨ha, hnd⟩
      obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp ha
      have hav : a ≠ v := fun h => hnd (by rw [hv, h]; simp)
      refine ⟨v, ?_, hv⟩
      rw [Cslib.Multigraph.toSimpleGraph_adj]
      exact ⟨hav, e, hv⟩
    · rintro ⟨v, hadj, he⟩
      rw [Cslib.Multigraph.toSimpleGraph_adj] at hadj
      refine ⟨by rw [he]; exact Sym2.mem_mk_left a v, ?_⟩
      rw [he, Sym2.mk_isDiag_iff]
      exact hadj.1
  rw [reducedLaplacian, Matrix.submatrix_apply, multigraphLaplacian, Matrix.laplacian_apply]
  simp only [↓reduceIte, SimpleGraph.weightedAdjMatrix_apply]
  have hirr : ¬(Cslib.Multigraph.toSimpleGraph ends).Adj a a :=
    (Cslib.Multigraph.toSimpleGraph ends).loopless.irrefl a
  simp only [hirr, ↓reduceIte, sub_zero]
  rw [← Finset.sum_filter, hcard]
  push_cast
  refine Finset.sum_congr ?_ fun v _ => rfl
  ext v; simp [G]

/-- **Lemma 2 (`lem:degree-bound`, Procaccia–Tucker-Foltz 2022, Lemma 2.4)** for connected finite
multigraphs with unit resistors: for any distinct vertices `a, b`, `R_{ab} ≥ 1 / deg_H(a)`. -/
theorem one_div_deg_le_effectiveResistance {ends : E → Sym2 V}
    (hconn : (Cslib.Multigraph.toSimpleGraph ends).Connected) {a b : V} (hab : a ≠ b) :
    (1 : ℝ) / (multigraphDeg ends a : ℝ) ≤ effectiveResistance ends a b := by
  classical
  set L := reducedLaplacian ends b
  set a' : {v // v ≠ b} := ⟨a, hab⟩
  set d : ℝ := (multigraphDeg ends a : ℝ)
  set R : ℝ := effectiveResistance ends a b
  have hdeg_pos : 0 < multigraphDeg ends a := by
    obtain ⟨w⟩ := hconn.preconnected a b
    cases w with
    | nil => exact absurd rfl hab
    | @cons _ c _ hac _ =>
      rw [Cslib.Multigraph.toSimpleGraph_adj] at hac
      rcases hac with ⟨hne, e, he⟩
      rw [multigraphDeg]
      refine Finset.card_pos.mpr ⟨e, ?_⟩
      simp [he, hne]
  have hd_pos : 0 < d := Nat.cast_pos.mpr hdeg_pos
  have hunit : IsUnit L.det := isUnit_iff_ne_zero.mpr (det_reducedLaplacian_ne_zero hconn b)
  have hmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hunit
  have hsymm : L.IsSymm := by
    ext u v
    have := congr_fun (congr_fun (multigraphLaplacian_isSymm ends) u.1) v.1
    simpa [L, reducedLaplacian] using this
  let ea : {v // v ≠ b} → ℝ := Pi.single a' 1
  let phi : {v // v ≠ b} → ℝ := L⁻¹.mulVec ea
  have hLphi : L.mulVec phi = ea := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hLaa : ea ⬝ᵥ L.mulVec ea = d := by
    rw [Matrix.mulVec_single_one, dotProduct_comm, dotProduct_single_one]
    exact reducedLaplacian_diag_eq_deg ends hab
  have hphi_ea : phi ⬝ᵥ ea = R := by
    change phi ⬝ᵥ Pi.single a' 1 = effectiveResistance ends a b
    rw [dotProduct_single_one, effectiveResistance_eq_inv_apply ends hab]
    simp only [phi, ea, Matrix.mulVec_single_one]
    rfl
  have hphi_Lea : phi ⬝ᵥ L.mulVec ea = 1 := by
    calc phi ⬝ᵥ L.mulVec ea
        = (phi ᵥ* L) ⬝ᵥ ea := Matrix.dotProduct_mulVec phi L ea
      _ = (Lᵀ.mulVec phi) ⬝ᵥ ea := by rw [Matrix.mulVec_transpose]
      _ = (L.mulVec phi) ⬝ᵥ ea := by rw [hsymm.eq]
      _ = ea ⬝ᵥ ea := by rw [hLphi]
      _ = 1 := by simp [ea]
  have hea_ea : ea ⬝ᵥ ea = 1 := by simp [ea]
  have hquad : 0 ≤ (d • phi - ea) ⬝ᵥ L.mulVec (d • phi - ea) :=
    reducedLaplacian_quadForm_nonneg ends b (d • phi - ea)
  have hexpand : (d • phi - ea) ⬝ᵥ L.mulVec (d • phi - ea) = d * (d * R - 1) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hLphi,
      sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hphi_ea, hLaa, hphi_Lea, hea_ea]
    ring
  rw [hexpand] at hquad
  have hge : 1 ≤ d * R := by nlinarith
  rw [div_le_iff₀ hd_pos]
  linarith

/-- Adjugate diagonal identity: for any non-loop edge `e₀` with endpoints `a ≠ b`, the `(a, a)`
cofactor of the reduced Laplacian `L_b` equals the number of multigraph spanning trees containing
`e₀`. -/
theorem adjugate_reducedLaplacian_eq_card_spanningTrees_mem [DecidableEq E] {ends : E → Sym2 V}
    {e₀ : E} {a b : V} (he₀ : ends e₀ = s(a, b)) (hab : a ≠ b) :
    (reducedLaplacian ends b).adjugate ⟨a, hab⟩ ⟨a, hab⟩ =
      (#((multigraphSpanningTrees ends).filter fun F => e₀ ∈ F) : ℝ) := by
  classical
  let G := Cslib.Multigraph.toSimpleGraph ends
  have hadj : G.Adj a b := (Cslib.Multigraph.toSimpleGraph_adj).mpr ⟨hab, e₀, he₀⟩
  have hnd : ¬(ends e₀).IsDiag := by rw [he₀, Sym2.mk_isDiag_iff]; exact hab
  let w : Sym2 V → ℝ := unitWeight ends
  let w0 : Sym2 V → ℝ := fun s => if s = s(a, b) then 0 else w s
  let w1 : Sym2 V → ℝ := fun s => if s = s(a, b) then 1 else w s
  let L0 : Matrix {v // v ≠ b} {v // v ≠ b} ℝ :=
    ((G.weightedAdjMatrix w0).laplacian).submatrix Subtype.val Subtype.val
  let L1 : Matrix {v // v ≠ b} {v // v ≠ b} ℝ :=
    ((G.weightedAdjMatrix w1).laplacian).submatrix Subtype.val Subtype.val
  set a' : {v // v ≠ b} := ⟨a, hab⟩
  have hrow_ne : ∀ (u : {v // v ≠ b}), u ≠ a' →
      L0 u = reducedLaplacian ends b u ∧ L1 u = reducedLaplacian ends b u := by
    intro u hu
    have hua : u.1 ≠ a := fun h => hu (Subtype.ext h)
    have hnot : ∀ x : V, s(u.1, x) ≠ s(a, b) := fun x h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hua h1
      · exact u.2 h1
    constructor <;> (
      ext v
      simp only [L0, L1, reducedLaplacian, multigraphLaplacian, Matrix.submatrix_apply,
        Matrix.laplacian_apply, SimpleGraph.weightedAdjMatrix_apply, w0, w1, w, G]
      simp [hnot])
  have hL1_eq : L1 = L0.updateRow a' (L0 a' + Pi.single a' 1) := by
    ext u v
    by_cases hu : u = a'
    · subst hu
      rw [Matrix.updateRow_self]
      simp only [Pi.add_apply, L1, L0, Matrix.submatrix_apply, Matrix.laplacian_apply,
        SimpleGraph.weightedAdjMatrix_apply, w1, w0, a']
      by_cases hv : v = ⟨a, hab⟩
      · subst hv
        simp only [↓reduceIte, G.loopless.irrefl, sub_zero, Pi.single_eq_same]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
        have hsum_eq :
            ∑ x ∈ Finset.univ.erase b,
                (if G.Adj a x then if s(a, x) = s(a, b) then (0 : ℝ) else w s(a, x) else 0) =
            ∑ x ∈ Finset.univ.erase b,
                (if G.Adj a x then if s(a, x) = s(a, b) then (1 : ℝ) else w s(a, x) else 0) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
          have hne : s(a, x) ≠ s(a, b) := fun h => hxb (Sym2.congr_right.mp h)
          simp [hne]
        simp only [hadj, ↓reduceIte, hsum_eq]
        ring
      · have hva : v.1 ≠ a := fun h => hv (Subtype.ext h)
        have hne_ab : s(a, v.1) ≠ s(a, b) := fun h => v.2 (Sym2.congr_right.mp h)
        simp [Ne.symm hva, hv, hne_ab]
    · rw [Matrix.updateRow_ne hu, (hrow_ne u hu).1, (hrow_ne u hu).2]
  have hupd_eq : L0.updateRow a' (Pi.single a' 1) =
      (reducedLaplacian ends b).updateRow a' (Pi.single a' 1) := by
    ext u v
    by_cases hu : u = a'
    · subst hu; simp
    · rw [Matrix.updateRow_ne hu, Matrix.updateRow_ne hu, (hrow_ne u hu).1]
  have hadj_eq : (reducedLaplacian ends b).adjugate a' a' = L1.det - L0.det := by
    rw [hL1_eq, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, hupd_eq,
      ← Matrix.adjugate_apply]
    ring
  rw [hadj_eq,
    SimpleGraph.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree,
    SimpleGraph.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree,
    card_multigraphSpanningTrees_mem_eq_sum_simple ends hnd]
  let S : Finset (SimpleGraph V) := Finset.univ.filter fun T => T ≤ G ∧ T.IsTree
  have hsum_eq : ∀ f : SimpleGraph V → ℝ,
      (∑ᶠ (T : SimpleGraph V) (_ : T ≤ G ∧ T.IsTree), f T) = ∑ T ∈ S, f T := by
    intro f
    rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype S (p := fun T => T ≤ G ∧ T.IsTree) (fun T => by simp [S]) f).symm
  rw [hsum_eq, hsum_eq, hsum_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [he₀]
  by_cases hmem : s(a, b) ∈ T.edgeSet
  · simp only [hmem, ↓reduceIte]
    have hzero : ∏ᶠ s ∈ T.edgeSet, w0 s = 0 := by
      rw [← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨s(a, b), hmem⟩ : T.edgeSet)) (by simp [w0])
    have hone : ∏ᶠ s ∈ T.edgeSet, w1 s =
        ∏ᶠ s ∈ T.edgeSet \ {s(a, b)}, (edgeMultiplicity ends s : ℝ) := by
      rw [← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype,
        ← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s(a, b), hmem⟩ : T.edgeSet))]
      simp only [w1, ↓reduceIte, one_mul]
      refine Finset.prod_bij (fun x hx => ⟨x.1, x.2, by
          intro h
          exact (Finset.mem_erase.mp hx).1 (Subtype.ext h)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => Subtype.ext (by simpa using congr_arg Subtype.val h))
        (fun y _ => ⟨⟨y.1, y.2.1⟩,
          Finset.mem_erase.mpr ⟨fun h => y.2.2 (congr_arg Subtype.val h), Finset.mem_univ _⟩,
          rfl⟩) ?_
      intro x hx
      have hne' : x.1 ≠ s(a, b) := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      simp [hne', w, unitWeight]
    rw [hone, hzero, sub_zero]
  · simp only [hmem, ↓reduceIte]
    have heq : (∏ᶠ s ∈ T.edgeSet, w1 s) = ∏ᶠ s ∈ T.edgeSet, w0 s := by
      rw [← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype,
        ← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype]
      refine Finset.prod_congr rfl fun s _ => ?_
      have hne' : s.1 ≠ s(a, b) := fun h => hmem (h ▸ s.2)
      simp [w1, w0, hne']
    rw [heq, sub_self]

/-- The uniform probability mass function over all spanning trees of a connected finite
multigraph. -/
noncomputable def uniformSpanningTreePMF {ends : E → Sym2 V}
    (hconn : (Cslib.Multigraph.toSimpleGraph ends).Connected) : PMF (Finset E) :=
  Cslib.Probability.PMF.uniformOfFinset
    (multigraphSpanningTrees ends) (multigraphSpanningTrees_nonempty hconn)

omit [DecidableEq V] in
theorem uniformSpanningTreePMF_apply [DecidableEq E] {ends : E → Sym2 V}
    (hconn : (Cslib.Multigraph.toSimpleGraph ends).Connected) (F : Finset E) :
    uniformSpanningTreePMF hconn F =
      if F ∈ multigraphSpanningTrees ends then (#(multigraphSpanningTrees ends) : ENNReal)⁻¹
      else 0 := by
  classical
  rw [uniformSpanningTreePMF, Cslib.Probability.PMF.uniformOfFinset_apply]
  by_cases h : F ∈ multigraphSpanningTrees ends <;> simp [h]

/-- Bernoulli coin-flip PMF on `Bool` returning `true` with probability `p ≤ 1` and `false` with
probability `1 - p`. -/
noncomputable def coinPMF (p : NNReal) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (p : ENNReal) else ((1 - p : NNReal) : ENNReal)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])

@[simp]
theorem coinPMF_apply (p : NNReal) (hp : p ≤ 1) (b : Bool) :
    coinPMF p hp b = if b then (p : ENNReal) else ((1 - p : NNReal) : ENNReal) := by
  rw [coinPMF, PMF.ofFintype_apply]

/-- **Lemma 1 (`lem:resistance-tree`, Procaccia–Tucker-Foltz 2022, Lemma 2.1)** for connected finite
multigraphs: for any edge `e₀` with distinct endpoints `a, b`, the effective resistance `R_{ab}`
equals the probability that `e₀` appears in a uniformly random spanning tree. -/
theorem effectiveResistance_eq_prob_mem_ust {ends : E → Sym2 V}
    (hconn : (Cslib.Multigraph.toSimpleGraph ends).Connected) {e₀ : E} {a b : V}
    (he₀ : ends e₀ = s(a, b)) (hab : a ≠ b) :
    effectiveResistance ends a b =
      ((uniformSpanningTreePMF hconn).toOuterMeasure {F | e₀ ∈ F}).toReal := by
  classical
  rw [effectiveResistance_eq_inv_apply ends hab, Matrix.inv_def, Matrix.smul_apply,
    smul_eq_mul, Ring.inverse_eq_inv',
    det_reducedLaplacian_eq_card_spanningTrees,
    adjugate_reducedLaplacian_eq_card_spanningTrees_mem he₀ hab,
    uniformSpanningTreePMF,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal, div_eq_inv_mul]
  rfl

omit [DecidableEq V] in
/-- Counting form of Lemmas 1 & 2 combined: for any non-loop edge `e₀` with endpoint `a`, at least
a `1 / deg(a)` fraction of all spanning trees contain `e₀`. -/
theorem card_spanningTrees_le_deg_mul_card_mem [DecidableEq E] {ends : E → Sym2 V}
    (hconn : (Cslib.Multigraph.toSimpleGraph ends).Connected) {e₀ : E} {a b : V}
    (he₀ : ends e₀ = s(a, b)) (hab : a ≠ b) :
    (#(multigraphSpanningTrees ends) : ℝ) ≤
      (multigraphDeg ends a : ℝ) *
        (#((multigraphSpanningTrees ends).filter fun F => e₀ ∈ F) : ℝ) := by
  classical
  have hdeg_le := one_div_deg_le_effectiveResistance hconn hab
  rw [effectiveResistance_eq_inv_apply ends hab, Matrix.inv_def, Matrix.smul_apply,
    smul_eq_mul, Ring.inverse_eq_inv',
    det_reducedLaplacian_eq_card_spanningTrees,
    adjugate_reducedLaplacian_eq_card_spanningTrees_mem he₀ hab] at hdeg_le
  have htot_pos : (0 : ℝ) < (#(multigraphSpanningTrees ends) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (multigraphSpanningTrees_nonempty hconn))
  have hdeg_pos : (0 : ℝ) < (multigraphDeg ends a : ℝ) := by
    have h : 0 < multigraphDeg ends a := by
      rw [multigraphDeg]
      refine Finset.card_pos.mpr ⟨e₀, ?_⟩
      simp [he₀, hab]
    exact Nat.cast_pos.mpr h
  rw [div_le_iff₀ hdeg_pos] at hdeg_le
  have hmul := mul_le_mul_of_nonneg_left hdeg_le htot_pos.le
  have hcancel : (#(multigraphSpanningTrees ends) : ℝ) *
      ((#(multigraphSpanningTrees ends) : ℝ)⁻¹ *
        (#((multigraphSpanningTrees ends).filter fun F => e₀ ∈ F) : ℝ) *
        (multigraphDeg ends a : ℝ)) =
      (multigraphDeg ends a : ℝ) *
        (#((multigraphSpanningTrees ends).filter fun F => e₀ ∈ F) : ℝ) := by
    field_simp [htot_pos.ne']
  linarith

end EffectiveResistanceCore

section SimpleGraphBridge

variable {V : Type*}

/-- View a simple graph `G` as a multigraph whose edge set is `G.edgeSet` and `ends = Subtype.val`.
-/
abbrev simpleGraphEnds (G : SimpleGraph V) : G.edgeSet → Sym2 V := Subtype.val

theorem toSimpleGraph_simpleGraphEnds (G : SimpleGraph V) :
    Cslib.Multigraph.toSimpleGraph (simpleGraphEnds G) = G := by
  ext u v
  rw [Cslib.Multigraph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, e, he⟩
    have hmem : s(u, v) ∈ G.edgeSet := he ▸ e.2
    exact G.mem_edgeSet.mp hmem
  · intro huv
    exact ⟨huv.ne, ⟨s(u, v), G.mem_edgeSet.mpr huv⟩, rfl⟩

theorem multigraphDeg_simpleGraphEnds [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (v : V) :
    multigraphDeg (simpleGraphEnds G) v = G.degree v := by
  classical
  rw [multigraphDeg, SimpleGraph.degree, SimpleGraph.neighborFinset]
  refine Finset.card_bij (fun e he => Sym2.Mem.other (Finset.mem_filter.mp he).2.1) ?_ ?_ ?_
  · intro e he
    have hmem := (Finset.mem_filter.mp he).2.1
    rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
    have hspec : s(v, Sym2.Mem.other hmem) = e.1 := Sym2.other_spec hmem
    exact G.mem_edgeSet.mp (hspec ▸ e.2)
  · intro e₁ he₁ e₂ he₂ h
    apply Subtype.ext
    change simpleGraphEnds G e₁ = simpleGraphEnds G e₂
    rw [← Sym2.other_spec (Finset.mem_filter.mp he₁).2.1,
      ← Sym2.other_spec (Finset.mem_filter.mp he₂).2.1, h]
  · intro w hw
    rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hw
    let e : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr hw⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Sym2.mem_mk_left v w, ?_⟩, ?_⟩
    · change ¬(s(v, w)).IsDiag
      rw [Sym2.mk_isDiag_iff]
      exact hw.ne
    · exact Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left v w))

/-- The finite set of spanning trees `T ≤ G` of a finite simple graph `G`. -/
noncomputable def simpleSpanningTrees [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (SimpleGraph V) := by
  classical
  exact Finset.univ.filter fun T => T ≤ G ∧ T.IsTree

@[simp]
theorem mem_simpleSpanningTrees [Fintype V] [DecidableEq V] {G T : SimpleGraph V} :
    T ∈ simpleSpanningTrees G ↔ T ≤ G ∧ T.IsTree := by
  classical
  simp [simpleSpanningTrees]

/-- Bijection between multigraph spanning trees of `simpleGraphEnds G` and simple spanning trees
`T ≤ G`. -/
noncomputable def multigraphSpanningTreesEquivSimple [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    {F : Finset G.edgeSet // F ∈ multigraphSpanningTrees (simpleGraphEnds G)} ≃
      {T : SimpleGraph V // T ∈ simpleSpanningTrees G} := by
  classical
  exact
    { toFun := fun F =>
        ⟨SimpleGraph.fromEdgeSet (Subtype.val '' (F.1 : Set G.edgeSet)),
          mem_simpleSpanningTrees.mpr
            ⟨by
                have hle := (mem_multigraphSpanningTrees.mp F.2).fromEdgeSet_le
                rwa [toSimpleGraph_simpleGraphEnds] at hle,
              (mem_multigraphSpanningTrees.mp F.2).1⟩⟩
      invFun := fun T =>
        let F : Finset G.edgeSet := Finset.univ.filter fun e => e.1 ∈ T.1.edgeSet
        have hT := mem_simpleSpanningTrees.mp T.2
        have himg : Subtype.val '' (F : Set G.edgeSet) = T.1.edgeSet := by
          ext s
          constructor
          · rintro ⟨e, he, rfl⟩
            exact (Finset.mem_filter.mp he).2
          · intro hs
            exact ⟨⟨s, SimpleGraph.edgeSet_mono hT.1 hs⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
        have hcard : F.card + 1 = Fintype.card V := by
          have h1 : F.card = #(T.1.edgeFinset) := by
            refine Finset.card_bij (fun e _ => e.1)
              (fun e he => SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp he).2)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun s hs => ⟨⟨s, SimpleGraph.edgeSet_mono hT.1 (SimpleGraph.mem_edgeFinset.mp hs)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.mem_edgeFinset.mp hs⟩, rfl⟩)
          rw [h1]
          exact hT.2.card_edgeFinset
        ⟨F, mem_multigraphSpanningTrees.mpr
          ⟨by rw [show simpleGraphEnds G '' (F : Set G.edgeSet) = T.1.edgeSet from himg,
                SimpleGraph.fromEdgeSet_edgeSet]; exact hT.2, hcard⟩⟩
      left_inv := fun F => by
        apply Subtype.ext
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [(mem_multigraphSpanningTrees.mp F.2).edgeSet_fromEdgeSet]
        constructor
        · rintro ⟨e', he', heq⟩
          exact Subtype.ext heq ▸ he'
        · intro he
          exact ⟨e, he, rfl⟩
      right_inv := fun T => by
        apply Subtype.ext
        have hT := mem_simpleSpanningTrees.mp T.2
        have himg : Subtype.val ''
            ((Finset.univ.filter fun e : G.edgeSet => e.1 ∈ T.1.edgeSet : Finset G.edgeSet) :
              Set G.edgeSet) = T.1.edgeSet := by
          ext s
          constructor
          · rintro ⟨e, he, rfl⟩
            exact (Finset.mem_filter.mp he).2
          · intro hs
            exact ⟨⟨s, SimpleGraph.edgeSet_mono hT.1 hs⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
        dsimp only
        rw [himg, SimpleGraph.fromEdgeSet_edgeSet] }

theorem multigraphSpanningTreesEquivSimple_apply_val [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (F : {F : Finset G.edgeSet // F ∈ multigraphSpanningTrees (simpleGraphEnds G)}) :
    (multigraphSpanningTreesEquivSimple G F).1 =
      SimpleGraph.fromEdgeSet (Subtype.val '' (F.1 : Set G.edgeSet)) := by
  rw [multigraphSpanningTreesEquivSimple]
  rfl

theorem simpleSpanningTrees_nonempty [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    (simpleSpanningTrees G).Nonempty := by
  obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
  exact ⟨T, mem_simpleSpanningTrees.mpr ⟨hTle, hTtree⟩⟩

/-- Uniform spanning tree distribution on a connected finite simple graph `G`. -/
noncomputable def simpleUniformSpanningTreePMF [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) : PMF (SimpleGraph V) :=
  Cslib.Probability.PMF.uniformOfFinset
    (simpleSpanningTrees G) (simpleSpanningTrees_nonempty hconn)

theorem simpleUniformSpanningTreePMF_apply [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (T : SimpleGraph V) [Decidable (T ∈ simpleSpanningTrees G)] :
    simpleUniformSpanningTreePMF hconn T =
      if T ∈ simpleSpanningTrees G then (#(simpleSpanningTrees G) : ENNReal)⁻¹ else 0 := by
  classical
  rw [simpleUniformSpanningTreePMF, Cslib.Probability.PMF.uniformOfFinset_apply]
  by_cases h : T ∈ simpleSpanningTrees G <;> simp [h]

theorem simpleUniformSpanningTreePMF_toOuterMeasure_toReal [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (event : Set (SimpleGraph V))
    [DecidablePred (· ∈ event)] :
    ((simpleUniformSpanningTreePMF hconn).toOuterMeasure event).toReal =
      (#((simpleSpanningTrees G).filter (· ∈ event)) : ℝ) /
        (#(simpleSpanningTrees G) : ℝ) := by
  rw [simpleUniformSpanningTreePMF, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]

/-- Effective resistance `R_{ab}` in a finite simple graph `G` with unit resistors. -/
noncomputable def simpleEffectiveResistance [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (a b : V) : ℝ := by
  classical
  exact effectiveResistance (simpleGraphEnds G) a b

/-- **Lemma 1 (`lem:resistance-tree`, Procaccia–Tucker-Foltz 2022, Lemma 2.1)** for simple graphs:
for any edge `{a, b} ∈ E(G)`, the effective resistance `R_{ab}` equals the probability that
`s(a, b)` appears in a uniformly random spanning tree of `G`. -/
theorem simpleEffectiveResistance_eq_prob_mem_ust [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} (hab : G.Adj a b) :
    simpleEffectiveResistance G a b =
      ((simpleUniformSpanningTreePMF hconn).toOuterMeasure
        {T : SimpleGraph V | s(a, b) ∈ T.edgeSet}).toReal := by
  classical
  have hconn' : (Cslib.Multigraph.toSimpleGraph (simpleGraphEnds G)).Connected := by
    rw [toSimpleGraph_simpleGraphEnds]; exact hconn
  let e₀ : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
  have hres := effectiveResistance_eq_prob_mem_ust hconn' (e₀ := e₀) rfl hab.ne
  rw [simpleEffectiveResistance]
  convert hres using 1
  rw [uniformSpanningTreePMF, simpleUniformSpanningTreePMF,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  have hcard_all : #(multigraphSpanningTrees (simpleGraphEnds G)) = #(simpleSpanningTrees G) := by
    have h := Fintype.card_congr (multigraphSpanningTreesEquivSimple G)
    rwa [Fintype.card_coe, Fintype.card_coe] at h
  have hcard_mem :
      #((multigraphSpanningTrees (simpleGraphEnds G)).filter fun F => e₀ ∈ F) =
        #((simpleSpanningTrees G).filter fun T => s(a, b) ∈ T.edgeSet) := by
    refine Finset.card_bij
      (fun F hF => (multigraphSpanningTreesEquivSimple G ⟨F, (Finset.mem_filter.mp hF).1⟩).1)
      ?_ ?_ ?_
    · intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hFst, he₀⟩
      refine Finset.mem_filter.mpr ⟨(multigraphSpanningTreesEquivSimple G ⟨F, hFst⟩).2, ?_⟩
      change s(a, b) ∈ (SimpleGraph.fromEdgeSet (Subtype.val '' (F : Set G.edgeSet))).edgeSet
      rw [(mem_multigraphSpanningTrees.mp hFst).edgeSet_fromEdgeSet]
      exact ⟨e₀, he₀, rfl⟩
    · intro F₁ hF₁ F₂ hF₂ hEq
      have h := (multigraphSpanningTreesEquivSimple G).injective (Subtype.ext hEq)
      exact congr_arg Subtype.val h
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTst, hmem⟩
      let x := (multigraphSpanningTreesEquivSimple G).symm ⟨T, hTst⟩
      refine ⟨x.1, Finset.mem_filter.mpr ⟨x.2, ?_⟩, ?_⟩
      · have hx := (multigraphSpanningTreesEquivSimple G).apply_symm_apply ⟨T, hTst⟩
        have hT_eq : SimpleGraph.fromEdgeSet (Subtype.val '' (x.1 : Set G.edgeSet)) = T :=
          congr_arg Subtype.val hx
        rw [← hT_eq, (mem_multigraphSpanningTrees.mp x.2).edgeSet_fromEdgeSet] at hmem
        rcases hmem with ⟨e', he', heq⟩
        exact (Subtype.ext heq : e' = e₀) ▸ he'
      · exact congr_arg Subtype.val
          ((multigraphSpanningTreesEquivSimple G).apply_symm_apply ⟨T, hTst⟩)
  have hmem_eq :
      #((simpleSpanningTrees G).filter (· ∈ {T : SimpleGraph V | s(a, b) ∈ T.edgeSet})) =
        #((multigraphSpanningTrees (simpleGraphEnds G)).filter (· ∈ {F | e₀ ∈ F})) := by
    convert hcard_mem.symm
  rw [hmem_eq, hcard_all]

/-- **Lemma 2 (`lem:degree-bound`, Procaccia–Tucker-Foltz 2022, Lemma 2.4)** for simple graphs:
for any pair of adjacent vertices `a, b` in a connected finite simple graph `G` with unit
resistors, `R_{ab} ≥ 1 / deg_G(a)`. -/
theorem one_div_degree_le_simpleEffectiveResistance [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {a b : V} (hab : G.Adj a b) :
    (1 : ℝ) / (G.degree a : ℝ) ≤ simpleEffectiveResistance G a b := by
  classical
  have hconn' : (Cslib.Multigraph.toSimpleGraph (simpleGraphEnds G)).Connected := by
    rw [toSimpleGraph_simpleGraphEnds]; exact hconn
  rw [simpleEffectiveResistance]
  have hdeg := multigraphDeg_simpleGraphEnds G a
  have hres := one_div_deg_le_effectiveResistance hconn' hab.ne
  convert hres using 2
  rw [hdeg]

end SimpleGraphBridge

end Papers.arxiv_2606_01333
