module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Heejae Jung,
"A 15/31 Counterexample Family to the Albertson-Berman Conjecture",
arXiv:2608.17350 (v1), https://arxiv.org/abs/2608.17350v1.
Original paper copyright (c) 2026 Heejae Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2608_17350/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.InducedForest.Gluing
public import Papers.arxiv_2608_17350.Bipyramid
public import Papers.arxiv_2608_17350.GadgetProfile

import PaperLib.Combinatorics.StructuralDecomposition.PlanarLensGluing

/-!
# Selected-Edge Substitution and the Induced-Forest Transfer Law

Formalizes the selected-edge gadget substitution $X(B, Q)$ (`abSelectedEdgeSub`) of the
`14`-vertex two-terminal plane triangulation gadget $X$ (`abGadget`) onto any decorated
edge set $Q \subseteq E(B)$ of a base simple graph $B$, proves orientation invariance up to
canonical graph isomorphism (`abSelectedEdgeSubOrientedIso`), establishes vertex and
edge counts together with topological planarity preservation
(`isTopologicallyPlanar_abSelectedEdgeSub`), proves the selected-edge induced-forest
transfer law $a(X(B, Q)) = 6|Q| + \beta(B, Q)$ (`inducedForestNum_abSelectedEdgeSub`),
derives the full-edge specialization $a(X(B, E(B))) = 6|E(B)| + \alpha(B)$ and its $B = K_4$
benchmark (`76` vertices, induced-forest number `37`), and evaluates the substituted pentagonal
bipyramid $H = X(B, Q)$ (`31` vertices, `85` edges, $a(H) = 15$, planar) as well as the general
substituted odd-bipyramid family $X(B_r, Q_r)$ for $r \ge 2$.

## Main declarations

* **Selected-edge substitution and orientation invariance**:
  `Papers.arxiv_2608_17350.AbSelectedEdgeSubVert`,
  `Papers.arxiv_2608_17350.abSelectedEdgeSubOriented`,
  `Papers.arxiv_2608_17350.abSelectedEdgeSub`,
  `Papers.arxiv_2608_17350.abSelectedEdgeSubOrientedIso`,
  `Papers.arxiv_2608_17350.abSelectedEdgeSubBaseEmbed`,
  `Papers.arxiv_2608_17350.abGadgetCopyEmbed`,
  `Papers.arxiv_2608_17350.abSelectedEdgeSubCopyIso`.
* **Basic counts and planarity preservation**:
  `Papers.arxiv_2608_17350.natCard_abSelectedEdgeSubVert`,
  `Papers.arxiv_2608_17350.ncard_edgeSet_abSelectedEdgeSub`,
  `Papers.arxiv_2608_17350.isTopologicallyPlanar_abSelectedEdgeSub`.
* **Penalized forest functional $\beta(B, Q)$ and transfer law**:
  `Papers.arxiv_2608_17350.abEdgeCountIn`,
  `Papers.arxiv_2608_17350.abEdgeCountIn_le_ncard_edgeSet_induce`,
  `Papers.arxiv_2608_17350.ncard_edgeSet_induce_le_ncard_of_isInducedForest`,
  `Papers.arxiv_2608_17350.abEdgeCountIn_le_ncard_of_isInducedForest`,
  `Papers.arxiv_2608_17350.abPenalizedForestNum`,
  `Papers.arxiv_2608_17350.exists_finset_isInducedForest_abPenalizedForestNum`,
  `Papers.arxiv_2608_17350.le_abPenalizedForestNum_of_isInducedForest`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSelectedEdgeSub`.
* **Full-edge specialization, $K_4$ benchmark, and bipyramid consequences**:
  `Papers.arxiv_2608_17350.abPenalizedForestNum_edgeSet`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSelectedEdgeSub_edgeSet`,
  `Papers.arxiv_2608_17350.natCard_abSelectedEdgeSubVert_completeGraph_fin_four`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSelectedEdgeSub_completeGraph_fin_four`,
  `Papers.arxiv_2608_17350.abPenalizedForestNum_abPentagonalBipyramid`,
  `Papers.arxiv_2608_17350.natCard_abSelectedEdgeSubVert_abPentagonalBipyramid`,
  `Papers.arxiv_2608_17350.ncard_edgeSet_abSelectedEdgeSub_abPentagonalBipyramid`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSelectedEdgeSub_abPentagonalBipyramid`,
  `Papers.arxiv_2608_17350.isTopologicallyPlanar_abSelectedEdgeSub_abPentagonalBipyramid`,
  `Papers.arxiv_2608_17350.abPenalizedForestNum_abOddBipyramid`,
  `Papers.arxiv_2608_17350.natCard_abSelectedEdgeSubVert_abOddBipyramid`,
  `Papers.arxiv_2608_17350.inducedForestNum_abSelectedEdgeSub_abOddBipyramid`,
  `Papers.arxiv_2608_17350.abSelectedEdgeSub_abOddBipyramid_ratio_eq`,
  `Papers.arxiv_2608_17350.fifteen_div_thirtyOne_le_abSelectedEdgeSub_abOddBipyramid_ratio`.

## Source correspondence

Corresponds to Section 3 ("Selected-edge substitution", lines 357–506) and Section 4's substituted
consequences (lines 575–624) of Heejae Jung, *A 15/31 Counterexample Family to the
Albertson--Berman Conjecture*, `arXiv:2608.17350v1`:
* Section 3 construction & Eq. `(2)` —
  `AbSelectedEdgeSubVert`, `abSelectedEdgeSubOriented`,
  `abSelectedEdgeSub`, `abSelectedEdgeSubOrientedIso`,
  `abSelectedEdgeSubCopyIso`, `natCard_abSelectedEdgeSubVert`,
  `ncard_edgeSet_abSelectedEdgeSub`,
  `isTopologicallyPlanar_abSelectedEdgeSub`.
* Theorem 3.1 — `abEdgeCountIn`,
  `abPenalizedForestNum`, `inducedForestNum_abSelectedEdgeSub`.
* Subsection 3.1, Eq. `(3)` & $B = K_4$ comparison —
  `abPenalizedForestNum_edgeSet`,
  `inducedForestNum_abSelectedEdgeSub_edgeSet`,
  `natCard_abSelectedEdgeSubVert_completeGraph_fin_four`,
  `inducedForestNum_abSelectedEdgeSub_completeGraph_fin_four`.
* Lemma 4.1 (`\label{lem:bipyramid}` $\beta(B, Q) = 3$), Eq. `(4)`, and
  Remark 4.2 — `abPenalizedForestNum_abPentagonalBipyramid`,
  `natCard_abSelectedEdgeSubVert_abPentagonalBipyramid`,
  `ncard_edgeSet_abSelectedEdgeSub_abPentagonalBipyramid`,
  `inducedForestNum_abSelectedEdgeSub_abPentagonalBipyramid`,
  `isTopologicallyPlanar_abSelectedEdgeSub_abPentagonalBipyramid`,
  `abPenalizedForestNum_abOddBipyramid`,
  `natCard_abSelectedEdgeSubVert_abOddBipyramid`,
  `inducedForestNum_abSelectedEdgeSub_abOddBipyramid`,
  `abSelectedEdgeSub_abOddBipyramid_ratio_eq`,
  `fifteen_div_thirtyOne_le_abSelectedEdgeSub_abOddBipyramid_ratio`.

## Formalization Notes

None.
-/

public section

namespace SimpleGraph
export PaperLib.SimpleGraph (IsInducedForest inducedForestNum)
end SimpleGraph

namespace Papers.arxiv_2608_17350

open SimpleGraph

/-! ### 1. Selected-Edge Substitution $X(B, Q)$ and Orientation Invariance -/

/-- Vertex type of the selected-edge substitution $X(B, Q)$: the disjoint union of the base
vertices `V` and `12` internal gadget vertices for each edge `e ∈ Q ∩ B.edgeSet`. -/
abbrev AbSelectedEdgeSubVert {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V)) : Type _ :=
  V ⊕ ({e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} × Fin 12)

/-- Selected-edge substitution of `abGadget` onto `Q ∩ B.edgeSet` in `B` with an explicit endpoint
orientation `orient` mapping each decorated edge `e` to the ordered pair `(u, v)` identified with
`(abTermG, abTermH)`. -/
@[expose]
def abSelectedEdgeSubOriented {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (orient : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} → V × V) :
    SimpleGraph (AbSelectedEdgeSubVert B Q) where
  Adj w₁ w₂ :=
    match w₁, w₂ with
    | Sum.inl u, Sum.inl v => B.Adj u v
    | Sum.inr p₁, Sum.inr p₂ => p₁.1 = p₂.1 ∧ abInternalGraph.Adj p₁.2 p₂.2
    | Sum.inl v, Sum.inr p =>
      (v = (orient p.1).1 ∧ abGadget.Adj abTermG (abInternalEmbed p.2)) ∨
        (v = (orient p.1).2 ∧ abGadget.Adj abTermH (abInternalEmbed p.2))
    | Sum.inr p, Sum.inl v =>
      (v = (orient p.1).1 ∧ abGadget.Adj abTermG (abInternalEmbed p.2)) ∨
        (v = (orient p.1).2 ∧ abGadget.Adj abTermH (abInternalEmbed p.2))
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | inl u => exact B.loopless.irrefl u h
    | inr p => exact abInternalGraph.loopless.irrefl p.2 h.2⟩

/-- Definitional expansion of `abSelectedEdgeSubOriented` on arbitrary vertex pairs. -/
theorem abSelectedEdgeSubOriented_def {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (orient : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} → V × V)
    (w₁ w₂ : AbSelectedEdgeSubVert B Q) :
    (abSelectedEdgeSubOriented B Q orient).Adj w₁ w₂ =
      match w₁, w₂ with
      | Sum.inl u, Sum.inl v => B.Adj u v
      | Sum.inr p₁, Sum.inr p₂ => p₁.1 = p₂.1 ∧ abInternalGraph.Adj p₁.2 p₂.2
      | Sum.inl v, Sum.inr p =>
        (v = (orient p.1).1 ∧ abGadget.Adj abTermG (abInternalEmbed p.2)) ∨
          (v = (orient p.1).2 ∧ abGadget.Adj abTermH (abInternalEmbed p.2))
      | Sum.inr p, Sum.inl v =>
        (v = (orient p.1).1 ∧ abGadget.Adj abTermG (abInternalEmbed p.2)) ∨
          (v = (orient p.1).2 ∧ abGadget.Adj abTermH (abInternalEmbed p.2)) := rfl

/-- Adjacency characterization of `abSelectedEdgeSubOriented` on base vertices. -/
@[simp, grind =]
theorem abSelectedEdgeSubOriented_adj_inl_inl {V : Type*} {B : SimpleGraph V} {Q : Set (Sym2 V)}
    {orient : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} → V × V} {u v : V} :
    (abSelectedEdgeSubOriented B Q orient).Adj (Sum.inl u) (Sum.inl v) ↔ B.Adj u v := Iff.rfl

/-- Adjacency characterization of `abSelectedEdgeSubOriented` on internal vertices. -/
@[simp, grind =]
theorem abSelectedEdgeSubOriented_adj_inr_inr {V : Type*} {B : SimpleGraph V} {Q : Set (Sym2 V)}
    {orient : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} → V × V}
    {p₁ p₂ : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} × Fin 12} :
    (abSelectedEdgeSubOriented B Q orient).Adj (Sum.inr p₁) (Sum.inr p₂) ↔
      p₁.1 = p₂.1 ∧ abInternalGraph.Adj p₁.2 p₂.2 := Iff.rfl

/-- Adjacency characterization of `abSelectedEdgeSubOriented` between a base vertex and
an internal gadget vertex. -/
@[simp, grind =]
theorem abSelectedEdgeSubOriented_adj_inl_inr {V : Type*} {B : SimpleGraph V} {Q : Set (Sym2 V)}
    {orient : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} → V × V} {v : V}
    {p : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} × Fin 12} :
    (abSelectedEdgeSubOriented B Q orient).Adj (Sum.inl v) (Sum.inr p) ↔
      (v = (orient p.1).1 ∧ abGadget.Adj abTermG (abInternalEmbed p.2)) ∨
        (v = (orient p.1).2 ∧ abGadget.Adj abTermH (abInternalEmbed p.2)) := Iff.rfl

/-- Symmetric adjacency characterization of `abSelectedEdgeSubOriented` between an
internal gadget vertex and a base vertex. -/
@[simp, grind =]
theorem abSelectedEdgeSubOriented_adj_inr_inl {V : Type*} {B : SimpleGraph V} {Q : Set (Sym2 V)}
    {orient : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} → V × V}
    {p : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} × Fin 12} {v : V} :
    (abSelectedEdgeSubOriented B Q orient).Adj (Sum.inr p) (Sum.inl v) ↔
      (v = (orient p.1).1 ∧ abGadget.Adj abTermG (abInternalEmbed p.2)) ∨
        (v = (orient p.1).2 ∧ abGadget.Adj abTermH (abInternalEmbed p.2)) := Iff.rfl

/-- Canonical unoriented selected-edge substitution $X(B, Q)$ of the `14`-vertex gadget `abGadget`
onto every edge in `Q ∩ B.edgeSet` of `B`. By `abSelectedEdgeSubOrientedIso`, the
resulting graph is independent of the choice of endpoint orientation up to canonical isomorphism. -/
@[expose]
noncomputable def abSelectedEdgeSub {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V)) :
    SimpleGraph (AbSelectedEdgeSubVert B Q) :=
  abSelectedEdgeSubOriented B Q (fun e ↦ Quot.out e.1)

/-- Definitional expansion of `abSelectedEdgeSub`. -/
theorem abSelectedEdgeSub_def {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V)) :
    abSelectedEdgeSub B Q = abSelectedEdgeSubOriented B Q (fun e ↦ Quot.out e.1) := rfl

/-- Adjacency characterization of `abSelectedEdgeSub` on base vertices. -/
@[simp, grind =]
theorem abSelectedEdgeSub_adj_inl_inl {V : Type*} {B : SimpleGraph V} {Q : Set (Sym2 V)}
    {u v : V} :
    (abSelectedEdgeSub B Q).Adj (Sum.inl u) (Sum.inl v) ↔ B.Adj u v := Iff.rfl

/-- Adjacency characterization of `abSelectedEdgeSub` on internal vertices. -/
@[simp, grind =]
theorem abSelectedEdgeSub_adj_inr_inr {V : Type*} {B : SimpleGraph V} {Q : Set (Sym2 V)}
    {p₁ p₂ : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} × Fin 12} :
    (abSelectedEdgeSub B Q).Adj (Sum.inr p₁) (Sum.inr p₂) ↔
      p₁.1 = p₂.1 ∧ abInternalGraph.Adj p₁.2 p₂.2 := Iff.rfl

/-- Adjacency characterization of `abSelectedEdgeSub` between a base vertex and an
internal gadget vertex. -/
@[simp, grind =]
theorem abSelectedEdgeSub_adj_inl_inr {V : Type*} {B : SimpleGraph V} {Q : Set (Sym2 V)}
    {v : V} {p : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} × Fin 12} :
    (abSelectedEdgeSub B Q).Adj (Sum.inl v) (Sum.inr p) ↔
      (v = (Quot.out p.1.1).1 ∧ abGadget.Adj abTermG (abInternalEmbed p.2)) ∨
        (v = (Quot.out p.1.1).2 ∧ abGadget.Adj abTermH (abInternalEmbed p.2)) := Iff.rfl

/-- Symmetric adjacency characterization of `abSelectedEdgeSub` between an internal
gadget vertex and a base vertex. -/
@[simp, grind =]
theorem abSelectedEdgeSub_adj_inr_inl {V : Type*} {B : SimpleGraph V} {Q : Set (Sym2 V)}
    {p : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} × Fin 12} {v : V} :
    (abSelectedEdgeSub B Q).Adj (Sum.inr p) (Sum.inl v) ↔
      (v = (Quot.out p.1.1).1 ∧ abGadget.Adj abTermG (abInternalEmbed p.2)) ∨
        (v = (Quot.out p.1.1).2 ∧ abGadget.Adj abTermH (abInternalEmbed p.2)) := Iff.rfl

private lemma abInternalGraph_adj_abIcosahedralSwapIso {x y : Fin 12} :
    abInternalGraph.Adj (abIcosahedralSwapIso x) (abIcosahedralSwapIso y) ↔
      abInternalGraph.Adj x y := by
  rw [abInternalGraph_adj, abInternalEmbed_abIcosahedralSwapIso,
    abInternalEmbed_abIcosahedralSwapIso, abGadgetSwapIso.map_rel_iff, ← abInternalGraph_adj]

private lemma abGadget_adj_abTermG_swap {x : Fin 12} :
    abGadget.Adj abTermG (abInternalEmbed (abIcosahedralSwapIso x)) ↔
      abGadget.Adj abTermH (abInternalEmbed x) := by
  rw [abInternalEmbed_abIcosahedralSwapIso, ← abGadgetSwapIso_abTermH, abGadgetSwapIso.map_rel_iff]

private lemma abGadget_adj_abTermH_swap {x : Fin 12} :
    abGadget.Adj abTermH (abInternalEmbed (abIcosahedralSwapIso x)) ↔
      abGadget.Adj abTermG (abInternalEmbed x) := by
  rw [abInternalEmbed_abIcosahedralSwapIso, ← abGadgetSwapIso_abTermG, abGadgetSwapIso.map_rel_iff]

/-- **Orientation invariance of $X(B, Q)$**: for any endpoint orientation `orient` satisfying
`∀ e, s((orient e).1, (orient e).2) = e.1`, `abSelectedEdgeSubOriented B Q orient` is canonically
isomorphic to `abSelectedEdgeSub B Q`, fixing `V` pointwise and applying `abIcosahedralSwapIso` on
any gadget copy whose orientation reverses `Quot.out e.1`. -/
@[expose]
noncomputable def abSelectedEdgeSubOrientedIso {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (orient : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} → V × V)
    (horient : ∀ e, s((orient e).1, (orient e).2) = e.1) :
    abSelectedEdgeSubOriented B Q orient ≃g abSelectedEdgeSub B Q where
  toFun
    | Sum.inl v => Sum.inl v
    | Sum.inr (e, x) =>
      Sum.inr (e, @ite _ (orient e = Quot.out e.1) (Classical.propDecidable _)
        x (abIcosahedralSwapIso x))
  invFun
    | Sum.inl v => Sum.inl v
    | Sum.inr (e, x) =>
      Sum.inr (e, @ite _ (orient e = Quot.out e.1) (Classical.propDecidable _)
        x (abIcosahedralSwapIso x))
  left_inv w := by
    rcases w with _ | ⟨_, x⟩
    · rfl
    · dsimp only; split_ifs <;> [rfl; rw [abIcosahedralSwapIso_apply_apply]]
  right_inv w := by
    rcases w with _ | ⟨_, x⟩
    · rfl
    · dsimp only; split_ifs <;> [rfl; rw [abIcosahedralSwapIso_apply_apply]]
  map_rel_iff' {w₁ w₂} := by
    have hcross : ∀ (v : V) (e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}) (x : Fin 12),
        ((abSelectedEdgeSub B Q).Adj (Sum.inl v)
          (Sum.inr (e, @ite _ (orient e = Quot.out e.1) (Classical.propDecidable _)
            x (abIcosahedralSwapIso x)))) ↔
          (abSelectedEdgeSubOriented B Q orient).Adj (Sum.inl v) (Sum.inr (e, x)) := by
      intro v e x
      have heq : s((orient e).1, (orient e).2) = s((Quot.out e.1).1, (Quot.out e.1).2) :=
        (horient e).trans (Sym2.mk_fst_out_snd_out e.1).symm
      split_ifs with h
      · rw [abSelectedEdgeSub_adj_inl_inr, abSelectedEdgeSubOriented_adj_inl_inr, h]
      · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (h (Prod.ext h1 h2)).elim
        · rw [abSelectedEdgeSub_adj_inl_inr, abSelectedEdgeSubOriented_adj_inl_inr,
            abGadget_adj_abTermG_swap, abGadget_adj_abTermH_swap, h1, h2, or_comm]
    rcases w₁ with u | ⟨e₁, x₁⟩ <;> rcases w₂ with v | ⟨e₂, x₂⟩
    · exact Iff.rfl
    · exact hcross u e₂ x₂
    · exact ((abSelectedEdgeSub B Q).adj_comm _ _).trans
        ((hcross v e₁ x₁).trans ((abSelectedEdgeSubOriented B Q orient).adj_comm _ _))
    · change (abSelectedEdgeSub B Q).Adj (Sum.inr _) (Sum.inr _) ↔ _
      rw [abSelectedEdgeSub_adj_inr_inr, abSelectedEdgeSubOriented_adj_inr_inr]
      constructor <;> rintro ⟨rfl, hadj⟩ <;> refine ⟨rfl, ?_⟩
      · split_ifs at hadj
        · exact hadj
        · exact abInternalGraph_adj_abIcosahedralSwapIso.mp hadj
      · split_ifs
        · exact hadj
        · exact abInternalGraph_adj_abIcosahedralSwapIso.mpr hadj

/-- Action of `abSelectedEdgeSubOrientedIso` on base vertices. -/
@[simp, grind =]
theorem abSelectedEdgeSubOrientedIso_apply_inl {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (orient : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} → V × V)
    (horient : ∀ e, s((orient e).1, (orient e).2) = e.1) (v : V) :
    abSelectedEdgeSubOrientedIso B Q orient horient (Sum.inl v) = Sum.inl v := rfl

/-- Inverse action of `abSelectedEdgeSubOrientedIso` on base vertices. -/
@[simp, grind =]
theorem abSelectedEdgeSubOrientedIso_symm_apply_inl {V : Type*} (B : SimpleGraph V)
    (Q : Set (Sym2 V)) (orient : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} → V × V)
    (horient : ∀ e, s((orient e).1, (orient e).2) = e.1) (v : V) :
    (abSelectedEdgeSubOrientedIso B Q orient horient).symm (Sum.inl v) = Sum.inl v := rfl

/-- Action of `abSelectedEdgeSubOrientedIso` on internal vertices. -/
theorem abSelectedEdgeSubOrientedIso_apply_inr {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (orient : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} → V × V)
    (horient : ∀ e, s((orient e).1, (orient e).2) = e.1)
    (e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}) (x : Fin 12)
    [Decidable (orient e = Quot.out e.1)] :
    abSelectedEdgeSubOrientedIso B Q orient horient (Sum.inr (e, x)) =
      Sum.inr (e, if orient e = Quot.out e.1 then x else abIcosahedralSwapIso x) := by
  change Sum.inr (e, @ite _ (orient e = Quot.out e.1) (Classical.propDecidable _)
    x (abIcosahedralSwapIso x)) = _
  split_ifs <;> rfl

/-- Definitional characterization of `abSelectedEdgeSubOrientedIso`. -/
theorem abSelectedEdgeSubOrientedIso_def {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (orient : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet} → V × V)
    (horient : ∀ e, s((orient e).1, (orient e).2) = e.1) (w : AbSelectedEdgeSubVert B Q) :
    abSelectedEdgeSubOrientedIso B Q orient horient w =
      match w with
      | Sum.inl v => Sum.inl v
      | Sum.inr (e, x) =>
        Sum.inr (e, @ite _ (orient e = Quot.out e.1) (Classical.propDecidable _)
          x (abIcosahedralSwapIso x)) := rfl

/-- Canonical induced graph embedding `Sum.inl` of the base graph `B` into
`abSelectedEdgeSub B Q`. -/
@[expose]
def abSelectedEdgeSubBaseEmbed {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V)) :
    B ↪g abSelectedEdgeSub B Q where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Definitional expansion of `abSelectedEdgeSubBaseEmbed`. -/
theorem abSelectedEdgeSubBaseEmbed_def {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V)) (v : V) :
    abSelectedEdgeSubBaseEmbed B Q v = Sum.inl v := rfl

@[simp, grind =]
theorem abSelectedEdgeSubBaseEmbed_apply {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (v : V) :
    abSelectedEdgeSubBaseEmbed B Q v = Sum.inl v := rfl

private lemma adj_out_of_mem_edgeSet {V : Type*} {B : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ B.edgeSet) : B.Adj (Quot.out e).1 (Quot.out e).2 := by
  rwa [← B.mem_edgeSet, Sym2.mk_fst_out_snd_out]

private lemma fin14_tri {z : Fin 14} :
    z = abTermG ∨ z = abTermH ∨ ∃ x : Fin 12, z = abInternalEmbed x := by
  by_cases hg : z = abTermG
  · exact Or.inl hg
  · by_cases hh : z = abTermH
    · exact Or.inr (Or.inl hh)
    · obtain ⟨x, rfl⟩ := mem_range_abInternalEmbed_of_ne hg hh
      exact Or.inr (Or.inr ⟨x, rfl⟩)

/-- Canonical induced graph embedding `abGadget ↪g abSelectedEdgeSub B Q` of the gadget copy on a
decorated edge `e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}`, mapping `abTermG` and `abTermH` to
`(Quot.out e.1).1` and `(Quot.out e.1).2` and `abInternalEmbed x` to `Sum.inr (e, x)`. -/
@[expose]
noncomputable def abGadgetCopyEmbed {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}) :
    abGadget ↪g abSelectedEdgeSub B Q := by
  let f : Fin 14 → AbSelectedEdgeSubVert B Q := fun z ↦
    if hlt : z.val < 6 then
      Sum.inr (e, ⟨z.val, by omega⟩)
    else if z.val = 6 then
      Sum.inl (Quot.out e.1).1
    else if z.val = 7 then
      Sum.inl (Quot.out e.1).2
    else
      Sum.inr (e, ⟨z.val - 2, by omega⟩)
  have hfG : f abTermG = Sum.inl (Quot.out e.1).1 := by
    have hv : abTermG.val = 6 := by rw [abTermG_def]; rfl
    simp [f, hv]
  have hfH : f abTermH = Sum.inl (Quot.out e.1).2 := by
    have hv : abTermH.val = 7 := by rw [abTermH_def]; rfl
    simp [f, hv]
  have hfI : ∀ x : Fin 12, f (abInternalEmbed x) = Sum.inr (e, x) := by
    intro x
    have hv := val_abInternalEmbed x
    by_cases hx : x.val < 6
    · have hz : (abInternalEmbed x).val = x.val := by rw [hv]; simp [hx]
      simp [f, hz, hx]
    · have hz : (abInternalEmbed x).val = x.val + 2 := by rw [hv]; simp [hx]
      have hnot6 : ¬ (x.val + 2 < 6) := by omega
      have hne6 : x.val + 2 ≠ 6 := by omega
      have hne7 : x.val + 2 ≠ 7 := by omega
      simp only [f, hz, hnot6, ↓reduceDIte, hne6, hne7, ↓reduceIte]
      congr 2
  exact
    { toFun := f
      inj' := fun z₁ z₂ h ↦ by
        have hadj := adj_out_of_mem_edgeSet e.2.2
        rcases fin14_tri (z := z₁) with rfl | rfl | ⟨x₁, rfl⟩ <;>
          rcases fin14_tri (z := z₂) with rfl | rfl | ⟨x₂, rfl⟩
        · rfl
        · rw [hfG, hfH] at h; exact (hadj.ne (Sum.inl.inj h)).elim
        · rw [hfG, hfI] at h; exact nomatch h
        · rw [hfH, hfG] at h; exact (hadj.ne (Sum.inl.inj h).symm).elim
        · rfl
        · rw [hfH, hfI] at h; exact nomatch h
        · rw [hfI, hfG] at h; exact nomatch h
        · rw [hfI, hfH] at h; exact nomatch h
        · rw [hfI, hfI] at h
          exact congrArg abInternalEmbed (Prod.mk.inj (Sum.inr.inj h)).2
      map_rel_iff' := @fun z₁ z₂ ↦ by
        change (abSelectedEdgeSub B Q).Adj (f z₁) (f z₂) ↔ abGadget.Adj z₁ z₂
        have hadj := adj_out_of_mem_edgeSet e.2.2
        have hne := hadj.ne
        rcases fin14_tri (z := z₁) with rfl | rfl | ⟨x₁, rfl⟩ <;>
          rcases fin14_tri (z := z₂) with rfl | rfl | ⟨x₂, rfl⟩
        · rw [hfG, abSelectedEdgeSub_adj_inl_inl]
          exact ⟨fun h ↦ (B.loopless.irrefl _ h).elim,
            fun h ↦ (abGadget.loopless.irrefl _ h).elim⟩
        · rw [hfG, hfH, abSelectedEdgeSub_adj_inl_inl]
          exact ⟨fun _ ↦ abGadget_adj_term, fun _ ↦ hadj⟩
        · rw [hfG, hfI, abSelectedEdgeSub_adj_inl_inr]
          simp [hne]
        · rw [hfH, hfG, abSelectedEdgeSub_adj_inl_inl]
          exact ⟨fun _ ↦ abGadget_adj_term_symm, fun _ ↦ hadj.symm⟩
        · rw [hfH, abSelectedEdgeSub_adj_inl_inl]
          exact ⟨fun h ↦ (B.loopless.irrefl _ h).elim,
            fun h ↦ (abGadget.loopless.irrefl _ h).elim⟩
        · rw [hfH, hfI, abSelectedEdgeSub_adj_inl_inr]
          simp [hne.symm]
        · rw [hfI, hfG, abSelectedEdgeSub_adj_inr_inl]
          simp only [hne, false_and, true_and, or_false]
          exact abGadget.adj_comm _ _
        · rw [hfI, hfH, abSelectedEdgeSub_adj_inr_inl]
          simp only [hne.symm, false_and, true_and, false_or]
          exact abGadget.adj_comm _ _
        · rw [hfI, hfI, abSelectedEdgeSub_adj_inr_inr, abInternalGraph_adj]
          simp }

/-- Definitional characterization of `abGadgetCopyEmbed`. -/
theorem abGadgetCopyEmbed_def {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}) (z : Fin 14) :
    abGadgetCopyEmbed B Q e z =
      if hlt : z.val < 6 then
        Sum.inr (e, ⟨z.val, by omega⟩)
      else if z.val = 6 then
        Sum.inl (Quot.out e.1).1
      else if z.val = 7 then
        Sum.inl (Quot.out e.1).2
      else
        Sum.inr (e, ⟨z.val - 2, by omega⟩) := rfl

@[simp, grind =]
theorem abGadgetCopyEmbed_abTermG {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}) :
    abGadgetCopyEmbed B Q e abTermG = Sum.inl (Quot.out e.1).1 := by
  have hv : abTermG.val = 6 := by rw [abTermG_def]; rfl
  simp [abGadgetCopyEmbed_def, hv]

@[simp, grind =]
theorem abGadgetCopyEmbed_abTermH {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}) :
    abGadgetCopyEmbed B Q e abTermH = Sum.inl (Quot.out e.1).2 := by
  have hv : abTermH.val = 7 := by rw [abTermH_def]; rfl
  simp [abGadgetCopyEmbed_def, hv]

@[simp, grind =]
theorem abGadgetCopyEmbed_abInternalEmbed {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}) (x : Fin 12) :
    abGadgetCopyEmbed B Q e (abInternalEmbed x) = Sum.inr (e, x) := by
  have hv := val_abInternalEmbed x
  by_cases hx : x.val < 6
  · have hz : (abInternalEmbed x).val = x.val := by rw [hv]; simp [hx]
    simp [abGadgetCopyEmbed_def, hz, hx]
  · have hz : (abInternalEmbed x).val = x.val + 2 := by rw [hv]; simp [hx]
    have hnot6 : ¬ (x.val + 2 < 6) := by omega
    have hne6 : x.val + 2 ≠ 6 := by omega
    have hne7 : x.val + 2 ≠ 7 := by omega
    simp only [abGadgetCopyEmbed_def, hz, hnot6, ↓reduceDIte, hne6, hne7, ↓reduceIte]
    congr 2

/-- Exact range of `abGadgetCopyEmbed`: the two base endpoints `(Quot.out e.1).1` and
`(Quot.out e.1).2` together with the `12` internal vertices of copy `e`. -/
@[simp, grind =]
theorem range_abGadgetCopyEmbed {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}) :
    Set.range (abGadgetCopyEmbed B Q e) =
      {Sum.inl (Quot.out e.1).1, Sum.inl (Quot.out e.1).2} ∪
        Set.range (fun x : Fin 12 ↦ Sum.inr (e, x)) := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    rcases fin14_tri (z := z) with rfl | rfl | ⟨x, rfl⟩
    · rw [abGadgetCopyEmbed_abTermG]; exact Or.inl (Or.inl rfl)
    · rw [abGadgetCopyEmbed_abTermH]; exact Or.inl (Or.inr rfl)
    · rw [abGadgetCopyEmbed_abInternalEmbed]; exact Or.inr ⟨x, rfl⟩
  · rintro ((rfl | rfl) | ⟨x, rfl⟩)
    · exact ⟨abTermG, abGadgetCopyEmbed_abTermG B Q e⟩
    · exact ⟨abTermH, abGadgetCopyEmbed_abTermH B Q e⟩
    · exact ⟨abInternalEmbed x, abGadgetCopyEmbed_abInternalEmbed B Q e x⟩

/-- Canonical graph isomorphism between the induced subgraph of `abSelectedEdgeSub B Q` on the
vertices `{Sum.inl (Quot.out e.1).1, Sum.inl (Quot.out e.1).2} ∪ Set.range (fun x ↦ Sum.inr (e, x))`
of copy `e` and `abGadget`. -/
@[expose]
noncomputable def abSelectedEdgeSubCopyIso {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}) :
    (abSelectedEdgeSub B Q).induce
      ({Sum.inl (Quot.out e.1).1, Sum.inl (Quot.out e.1).2} ∪
        Set.range (fun x : Fin 12 ↦ Sum.inr (e, x))) ≃g abGadget :=
  ({ toEquiv :=
      (_root_.Equiv.ofInjective (abGadgetCopyEmbed B Q e)
        (abGadgetCopyEmbed B Q e).injective).trans
        { toFun := fun x ↦ ⟨x.1, range_abGadgetCopyEmbed B Q e ▸ x.2⟩
          invFun := fun x ↦ ⟨x.1, (range_abGadgetCopyEmbed B Q e).symm ▸ x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
     map_rel_iff' := @fun _ _ ↦ (abGadgetCopyEmbed B Q e).map_rel_iff } :
    abGadget ≃g _).symm

/-- Inverse evaluation of `abSelectedEdgeSubCopyIso` on every `z : Fin 14`. -/
@[simp, grind =]
theorem coe_abSelectedEdgeSubCopyIso_symm_apply {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}) (z : Fin 14) :
    ((abSelectedEdgeSubCopyIso B Q e).symm z : AbSelectedEdgeSubVert B Q) =
      abGadgetCopyEmbed B Q e z := rfl

/-- Definitional characterization of `abSelectedEdgeSubCopyIso` via its inverse. -/
theorem abSelectedEdgeSubCopyIso_def {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V))
    (e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet})
    (w : ↥({Sum.inl (Quot.out e.1).1, Sum.inl (Quot.out e.1).2} ∪
      Set.range (fun x : Fin 12 ↦ Sum.inr (e, x)) : Set (AbSelectedEdgeSubVert B Q)))
    (z : Fin 14) :
    abSelectedEdgeSubCopyIso B Q e w = z ↔ w.1 = abGadgetCopyEmbed B Q e z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, ← coe_abSelectedEdgeSubCopyIso_symm_apply, RelIso.symm_apply_apply]
  · apply (abSelectedEdgeSubCopyIso B Q e).symm.injective
    rw [RelIso.symm_apply_apply]
    exact Subtype.ext (h.trans (coe_abSelectedEdgeSubCopyIso_symm_apply B Q e z).symm)

/-! ### 2. Basic Counts and Planarity Preservation -/

/-- **Vertex count of $X(B, Q)$**: for every finite simple graph `B` and `Q ⊆ B.edgeSet`,
`Nat.card (AbSelectedEdgeSubVert B Q) = Nat.card V + 12 * Q.ncard`. -/
theorem natCard_abSelectedEdgeSubVert {V : Type*} [Finite V]
    {B : SimpleGraph V} {Q : Set (Sym2 V)} (hQ : Q ⊆ B.edgeSet) :
    Nat.card (AbSelectedEdgeSubVert B Q) = Nat.card V + 12 * Q.ncard := by
  have heq : {e : Sym2 V | e ∈ Q ∧ e ∈ B.edgeSet} = Q :=
    Set.inter_eq_self_of_subset_left hQ
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin]
  change Nat.card V + Nat.card ↥{e : Sym2 V | e ∈ Q ∧ e ∈ B.edgeSet} * 12 = _
  rw [Nat.card_coe_set_eq, heq, mul_comm]

/-- **Edge count of $X(B, Q)$**: for every finite simple graph `B` and `Q ⊆ B.edgeSet`,
`(abSelectedEdgeSub B Q).edgeSet.ncard = B.edgeSet.ncard + 35 * Q.ncard`, as each decorated copy of
`abGadget` retains the shared base edge and contributes `36 - 1 = 35` new edges. -/
theorem ncard_edgeSet_abSelectedEdgeSub {V : Type*} [Finite V]
    {B : SimpleGraph V} {Q : Set (Sym2 V)} (hQ : Q ⊆ B.edgeSet) :
    (abSelectedEdgeSub B Q).edgeSet.ncard = B.edgeSet.ncard + 35 * Q.ncard := by
  let D := {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}
  let G := abSelectedEdgeSub B Q
  let Ebase : Set (Sym2 (AbSelectedEdgeSubVert B Q)) :=
    Sym2.map (Sum.inl : V → AbSelectedEdgeSubVert B Q) '' B.edgeSet
  let Enew : Set (Sym2 (AbSelectedEdgeSubVert B Q)) := G.edgeSet \ Ebase
  have hEbase_sub : Ebase ⊆ G.edgeSet := by
    rintro _ ⟨ε, hε, rfl⟩
    have hadj : B.Adj (Quot.out ε).1 (Quot.out ε).2 := adj_out_of_mem_edgeSet hε
    rw [← Sym2.mk_fst_out_snd_out ε]
    exact G.mem_edgeSet.mpr hadj
  have hEbase_ncard : Ebase.ncard = B.edgeSet.ncard :=
    Set.ncard_image_of_injective B.edgeSet (Sym2.map.injective Sum.inl_injective)
  let nonTermEdges : Set (Sym2 (Fin 14)) := abGadget.edgeSet \ {s(abTermG, abTermH)}
  have hterm_mem : s(abTermG, abTermH) ∈ abGadget.edgeSet :=
    abGadget.mem_edgeSet.mpr abGadget_adj_term
  have h35 : Nat.card ↥nonTermEdges = 35 := by
    rw [Nat.card_coe_set_eq]
    change (abGadget.edgeSet \ {s(abTermG, abTermH)}).ncard = 35
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hterm_mem) (Set.toFinite _),
      ncard_edgeSet_abGadget, Set.ncard_singleton]
  have hex_int : ∀ ε : ↥nonTermEdges, ∃ x : Fin 12, abInternalEmbed x ∈ ε.1 := by
    rintro ⟨ε, hε_mem, hε_ne⟩
    have hadj : abGadget.Adj (Quot.out ε).1 (Quot.out ε).2 := adj_out_of_mem_edgeSet hε_mem
    have hmk := Sym2.mk_fst_out_snd_out ε
    rcases fin14_tri (z := (Quot.out ε).1) with h1 | h1 | ⟨x, h1⟩
    · rcases fin14_tri (z := (Quot.out ε).2) with h2 | h2 | ⟨x, h2⟩
      · exact (hadj.ne (h1.trans h2.symm)).elim
      · exfalso; refine hε_ne ?_; rw [← hmk, h1, h2]; rfl
      · exact ⟨x, h2 ▸ Sym2.out_snd_mem ε⟩
    · rcases fin14_tri (z := (Quot.out ε).2) with h2 | h2 | ⟨x, h2⟩
      · exfalso; refine hε_ne ?_; rw [← hmk, h1, h2, Sym2.eq_swap]; rfl
      · exact (hadj.ne (h1.trans h2.symm)).elim
      · exact ⟨x, h2 ▸ Sym2.out_snd_mem ε⟩
    · exact ⟨x, h1 ▸ Sym2.out_fst_mem ε⟩
  let φ : D × ↥nonTermEdges → Sym2 (AbSelectedEdgeSubVert B Q) :=
    fun p ↦ Sym2.map (abGadgetCopyEmbed B Q p.1) p.2.1
  have hφ_mem : ∀ p : D × ↥nonTermEdges, φ p ∈ Enew := by
    rintro ⟨e, ε⟩
    refine ⟨?_, ?_⟩
    · have hadj := adj_out_of_mem_edgeSet ε.2.1
      change Sym2.map (abGadgetCopyEmbed B Q e) ε.1 ∈ G.edgeSet
      rw [← Sym2.mk_fst_out_snd_out ε.1]
      exact G.mem_edgeSet.mpr ((abGadgetCopyEmbed B Q e).map_rel_iff.mpr hadj)
    · rintro ⟨eB, _, heq⟩
      obtain ⟨x, hx⟩ := hex_int ε
      have hinr : (Sum.inr (e, x) : AbSelectedEdgeSubVert B Q) ∈ φ (e, ε) :=
        Sym2.mem_map.mpr ⟨abInternalEmbed x, hx, abGadgetCopyEmbed_abInternalEmbed B Q e x⟩
      rw [← heq] at hinr
      obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hinr
      exact nomatch hv
  have hφ_inj : Function.Injective φ := by
    rintro ⟨e₁, ε₁⟩ ⟨e₂, ε₂⟩ heq
    obtain ⟨x₁, hx₁⟩ := hex_int ε₁
    have hinr : (Sum.inr (e₁, x₁) : AbSelectedEdgeSubVert B Q) ∈ φ (e₂, ε₂) := by
      rw [← heq]
      exact Sym2.mem_map.mpr ⟨abInternalEmbed x₁, hx₁, abGadgetCopyEmbed_abInternalEmbed B Q e₁ x₁⟩
    obtain ⟨z₂, _, hz₂⟩ := Sym2.mem_map.mp hinr
    obtain rfl : e₁ = e₂ := by
      rcases fin14_tri (z := z₂) with rfl | rfl | ⟨x₂, rfl⟩
      · rw [abGadgetCopyEmbed_abTermG] at hz₂; exact nomatch hz₂
      · rw [abGadgetCopyEmbed_abTermH] at hz₂; exact nomatch hz₂
      · rw [abGadgetCopyEmbed_abInternalEmbed] at hz₂
        exact (Prod.mk.inj (Sum.inr.inj hz₂)).1.symm
    refine Prod.ext rfl (Subtype.ext ?_)
    exact Sym2.map.injective (abGadgetCopyEmbed B Q e₁).injective heq
  have hφ_range : Set.range φ = Enew := by
    refine Set.Subset.antisymm (Set.range_subset_iff.mpr hφ_mem) ?_
    rintro ε ⟨hεG, hε_not_base⟩
    have hadj : G.Adj (Quot.out ε).1 (Quot.out ε).2 := adj_out_of_mem_edgeSet hεG
    have hmk := Sym2.mk_fst_out_snd_out ε
    have hne_int : ∀ (x : Fin 12) (z : Fin 14),
        s(z, abInternalEmbed x) ≠ s(abTermG, abTermH) ∧
        s(abInternalEmbed x, z) ≠ s(abTermG, abTermH) := by
      intro x z
      have h1 : s(abInternalEmbed x, z) ≠ s(abTermG, abTermH) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact abInternalEmbed_ne_abTermG x hx
        · exact abInternalEmbed_ne_abTermH x hx
      exact ⟨fun h ↦ h1 (Sym2.eq_swap.trans h), h1⟩
    have hcopy : ∃ (e : D) (z₁ z₂ : Fin 14),
        abGadgetCopyEmbed B Q e z₁ = (Quot.out ε).1 ∧
        abGadgetCopyEmbed B Q e z₂ = (Quot.out ε).2 ∧
        s(z₁, z₂) ≠ s(abTermG, abTermH) := by
      rcases h1 : (Quot.out ε).1 with u₁ | ⟨e₁, x₁⟩ <;>
        rcases h2 : (Quot.out ε).2 with u₂ | ⟨e₂, x₂⟩
      · rw [h1, h2] at hadj
        exfalso
        exact hε_not_base ⟨s(u₁, u₂), B.mem_edgeSet.mpr hadj, by rw [← hmk, h1, h2]; rfl⟩
      · rw [h1, h2, abSelectedEdgeSub_adj_inl_inr] at hadj
        rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ⟨e₂, abTermG, abInternalEmbed x₂, abGadgetCopyEmbed_abTermG B Q e₂,
            abGadgetCopyEmbed_abInternalEmbed B Q e₂ x₂, (hne_int x₂ abTermG).1⟩
        · exact ⟨e₂, abTermH, abInternalEmbed x₂, abGadgetCopyEmbed_abTermH B Q e₂,
            abGadgetCopyEmbed_abInternalEmbed B Q e₂ x₂, (hne_int x₂ abTermH).1⟩
      · rw [h1, h2, abSelectedEdgeSub_adj_inr_inl] at hadj
        rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ⟨e₁, abInternalEmbed x₁, abTermG, abGadgetCopyEmbed_abInternalEmbed B Q e₁ x₁,
            abGadgetCopyEmbed_abTermG B Q e₁, (hne_int x₁ abTermG).2⟩
        · exact ⟨e₁, abInternalEmbed x₁, abTermH, abGadgetCopyEmbed_abInternalEmbed B Q e₁ x₁,
            abGadgetCopyEmbed_abTermH B Q e₁, (hne_int x₁ abTermH).2⟩
      · rw [h1, h2, abSelectedEdgeSub_adj_inr_inr] at hadj
        rcases hadj with ⟨rfl, _⟩
        exact ⟨e₁, abInternalEmbed x₁, abInternalEmbed x₂,
          abGadgetCopyEmbed_abInternalEmbed B Q e₁ x₁,
          abGadgetCopyEmbed_abInternalEmbed B Q e₁ x₂, (hne_int x₁ (abInternalEmbed x₂)).2⟩
    obtain ⟨e, z₁, z₂, hz₁, hz₂, hne_term⟩ := hcopy
    have hadj_gad : abGadget.Adj z₁ z₂ := by
      apply (abGadgetCopyEmbed B Q e).map_rel_iff.mp
      rwa [hz₁, hz₂]
    refine ⟨(e, ⟨s(z₁, z₂), abGadget.mem_edgeSet.mpr hadj_gad, hne_term⟩), ?_⟩
    change s(abGadgetCopyEmbed B Q e z₁, abGadgetCopyEmbed B Q e z₂) = ε
    rw [hz₁, hz₂, hmk]
  have hEnew_ncard : Enew.ncard = 35 * Q.ncard := by
    have heqQ : {e : Sym2 V | e ∈ Q ∧ e ∈ B.edgeSet} = Q :=
      Set.inter_eq_self_of_subset_left hQ
    rw [← hφ_range, Set.ncard_range_of_injective hφ_inj, Nat.card_prod, h35, mul_comm]
    congr 1
    change Nat.card ↥{e : Sym2 V | e ∈ Q ∧ e ∈ B.edgeSet} = Q.ncard
    rw [Nat.card_coe_set_eq, heqQ]
  have hunion : Ebase ∪ Enew = G.edgeSet :=
    Set.union_sdiff_self.trans (Set.union_eq_right.mpr hEbase_sub)
  have hdisj : Disjoint Ebase Enew := disjoint_sdiff_self_right
  cases nonempty_fintype V
  have hfin_base : Ebase.Finite := Set.toFinite _
  have hfin_new : Enew.Finite := Set.toFinite _
  change G.edgeSet.ncard = _
  rw [← hunion, Set.ncard_union_eq hdisj hfin_base hfin_new, hEbase_ncard, hEnew_ncard]

private noncomputable def abSelectedEdgeSubInterIso {V : Type*} (B : SimpleGraph V)
    (Q₁ Q₂ : Set (Sym2 V)) (h : Q₁ ∩ B.edgeSet = Q₂ ∩ B.edgeSet) :
    abSelectedEdgeSub B Q₁ ≃g abSelectedEdgeSub B Q₂ where
  toFun
    | Sum.inl v => Sum.inl v
    | Sum.inr (e, x) =>
      have he : e.1 ∈ Q₂ ∩ B.edgeSet := h ▸ ⟨e.2.1, e.2.2⟩
      Sum.inr (⟨e.1, he.1, he.2⟩, x)
  invFun
    | Sum.inl v => Sum.inl v
    | Sum.inr (e, x) =>
      have he : e.1 ∈ Q₁ ∩ B.edgeSet := h.symm ▸ ⟨e.2.1, e.2.2⟩
      Sum.inr (⟨e.1, he.1, he.2⟩, x)
  left_inv w := by cases w <;> rfl
  right_inv w := by cases w <;> rfl
  map_rel_iff' {w₁ w₂} := by
    rcases w₁ with u | ⟨e₁, x₁⟩ <;> rcases w₂ with v | ⟨e₂, x₂⟩
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · dsimp only [_root_.Equiv.coe_fn_mk]
      rw [abSelectedEdgeSub_adj_inr_inr, abSelectedEdgeSub_adj_inr_inr]
      refine and_congr_left' ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · have hv : e₁.1 = e₂.1 :=
          congrArg (Subtype.val : {e : Sym2 V // e ∈ Q₂ ∧ e ∈ B.edgeSet} → Sym2 V) he
        exact Subtype.ext hv
      · have hv : e₁.1 = e₂.1 :=
          congrArg (Subtype.val : {e : Sym2 V // e ∈ Q₁ ∧ e ∈ B.edgeSet} → Sym2 V) he
        exact Subtype.ext hv

private def abSelectedEdgeSubEmptyIso {V : Type*} (B : SimpleGraph V) :
    abSelectedEdgeSub B ∅ ≃g B where
  toFun
    | Sum.inl v => v
    | Sum.inr (e, _) => (Set.notMem_empty e.1 e.2.1).elim
  invFun := Sum.inl
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr (e, _) => (Set.notMem_empty e.1 e.2.1).elim
  right_inv _ := rfl
  map_rel_iff' {w₁ w₂} := by
    rcases w₁ with u | ⟨e₁, _⟩
    · rcases w₂ with v | ⟨e₂, _⟩
      · exact Iff.rfl
      · exact (Set.notMem_empty e₂.1 e₂.2.1).elim
    · exact (Set.notMem_empty e₁.1 e₁.2.1).elim

/-- **Topological planarity preservation**: if `B` is a finite topologically planar simple graph,
then `abSelectedEdgeSub B Q` is topologically planar for every `Q : Set (Sym2 V)`. -/
theorem isTopologicallyPlanar_abSelectedEdgeSub {V : Type*} [Finite V]
    {B : SimpleGraph V} (hB : B.IsTopologicallyPlanar) (Q : Set (Sym2 V)) :
    (abSelectedEdgeSub B Q).IsTopologicallyPlanar := by
  classical
  cases nonempty_fintype V
  suffices hfin : ∀ (S : Finset (Sym2 V)), (S : Set (Sym2 V)) ⊆ B.edgeSet →
      (abSelectedEdgeSub B (S : Set (Sym2 V))).IsTopologicallyPlanar by
    let S₀ : Finset (Sym2 V) := (Set.toFinite (Q ∩ B.edgeSet)).toFinset
    have hS₀_sub : (S₀ : Set (Sym2 V)) ⊆ B.edgeSet := by
      rw [Set.Finite.coe_toFinset]; exact Set.inter_subset_right
    have hinter : Q ∩ B.edgeSet = (S₀ : Set (Sym2 V)) ∩ B.edgeSet := by
      rw [Set.Finite.coe_toFinset, Set.inter_assoc, Set.inter_self]
    exact (abSelectedEdgeSubInterIso B Q (S₀ : Set (Sym2 V)) hinter).toCopy.isTopologicallyPlanar
      (hfin S₀ hS₀_sub)
  intro S
  refine Finset.induction_on S ?_ ?_
  · intro _
    rw [Finset.coe_empty]
    exact (abSelectedEdgeSubEmptyIso B).toCopy.isTopologicallyPlanar hB
  · intro e₀ S he₀ ih hsub
    have hS_sub : (S : Set (Sym2 V)) ⊆ B.edgeSet :=
      fun e he ↦ hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem he))
    have ihS := ih hS_sub
    have he₀B : e₀ ∈ B.edgeSet := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self e₀ S))
    let Q' : Set (Sym2 V) := ((insert e₀ S : Finset (Sym2 V)) : Set (Sym2 V))
    let M := abSelectedEdgeSub B Q'
    let e₀' : {e : Sym2 V // e ∈ Q' ∧ e ∈ B.edgeSet} :=
      ⟨e₀, Finset.mem_coe.mpr (Finset.mem_insert_self e₀ S), he₀B⟩
    let u : V := (Quot.out e₀).1
    let v : V := (Quot.out e₀).2
    have huv : B.Adj u v := adj_out_of_mem_edgeSet he₀B
    let x : AbSelectedEdgeSubVert B Q' := Sum.inl u
    let y : AbSelectedEdgeSubVert B Q' := Sum.inl v
    have hxy : M.Adj x y := abSelectedEdgeSub_adj_inl_inl.mpr huv
    let Bside : Set (AbSelectedEdgeSubVert B Q') :=
      Set.range (fun z : Fin 12 ↦ Sum.inr (e₀', z))
    let Aside : Set (AbSelectedEdgeSubVert B Q') := (Bside ∪ {x, y})ᶜ
    have hBne : Bside.Nonempty := ⟨Sum.inr (e₀', 0), 0, rfl⟩
    have hB_union_eq : Bside ∪ {x, y} =
        {Sum.inl (Quot.out e₀'.1).1, Sum.inl (Quot.out e₀'.1).2} ∪
          Set.range (fun z : Fin 12 ↦ Sum.inr (e₀', z)) := Set.union_comm _ _
    have hB_sl : (M.induce (Bside ∪ {x, y})).IsStraightLinePlanar := by
      let isoEq : M.induce (Bside ∪ {x, y}) ≃g
          M.induce ({Sum.inl (Quot.out e₀'.1).1, Sum.inl (Quot.out e₀'.1).2} ∪
            Set.range (fun z : Fin 12 ↦ Sum.inr (e₀', z))) :=
        { toFun := fun w ↦ ⟨w.1, hB_union_eq ▸ w.2⟩
          invFun := fun w ↦ ⟨w.1, hB_union_eq.symm ▸ w.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      let isoB : M.induce (Bside ∪ {x, y}) ≃g abGadget :=
        isoEq.trans (abSelectedEdgeSubCopyIso B Q' e₀')
      exact isoB.isStraightLinePlanar_iff.mpr
        ((isTopologicallyPlanar_iff_isStraightLinePlanar abGadget).mp
          isTopologicallyPlanar_abGadget)
    by_cases hAne : Aside.Nonempty
    · have hinl_A : ∀ v₀ : V, (Sum.inl v₀ : AbSelectedEdgeSubVert B Q') ∈ Aside ∪ {x, y} := by
        intro v₀
        by_cases hxy0 : (Sum.inl v₀ : AbSelectedEdgeSubVert B Q') ∈ ({x, y} : Set _)
        · exact Or.inr hxy0
        · exact Or.inl fun h ↦ h.elim (fun ⟨_, hz⟩ ↦ nomatch hz) hxy0
      have hinr_A : ∀ (e : {e : Sym2 V // e ∈ Q' ∧ e ∈ B.edgeSet}) (z : Fin 12),
          e.1 ∈ S → (Sum.inr (e, z) : AbSelectedEdgeSubVert B Q') ∈ Aside ∪ {x, y} := by
        intro e z heS
        refine Or.inl fun h ↦ h.elim (fun ⟨_, hz⟩ ↦ ?_) (fun hxy' ↦ ?_)
        · have he_val : e.1 = e₀ := congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj hz)).1.symm
          exact he₀ (he_val ▸ heS)
        · exact hxy'.elim (fun h ↦ nomatch h) (fun h ↦ nomatch h)
      have hinr_S : ∀ (e : {e : Sym2 V // e ∈ Q' ∧ e ∈ B.edgeSet}) (z : Fin 12),
          (Sum.inr (e, z) : AbSelectedEdgeSubVert B Q') ∈ Aside ∪ {x, y} →
            e.1 ∈ (S : Set (Sym2 V)) := by
        intro e z hw
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp e.2.1) with he_eq | heS
        · exfalso
          have he_eq' : e = e₀' := Subtype.ext he_eq
          exact hw.elim (fun hwA ↦ hwA (Or.inl ⟨z, by rw [he_eq']⟩))
            (fun hxy' ↦ hxy'.elim (fun h ↦ nomatch h) (fun h ↦ nomatch h))
        · exact Finset.mem_coe.mpr heS
      let isoA : abSelectedEdgeSub B (S : Set (Sym2 V)) ≃g
          M.induce (Aside ∪ {x, y}) :=
        { toFun
            | Sum.inl v₀ => ⟨Sum.inl v₀, hinl_A v₀⟩
            | Sum.inr (e, z) =>
              ⟨Sum.inr (⟨e.1, Finset.mem_coe.mpr
                  (Finset.mem_insert_of_mem (Finset.mem_coe.mp e.2.1)), e.2.2⟩, z),
                hinr_A _ z (Finset.mem_coe.mp e.2.1)⟩
          invFun
            | ⟨Sum.inl v₀, _⟩ => Sum.inl v₀
            | ⟨Sum.inr (e, z), hw⟩ => Sum.inr (⟨e.1, hinr_S e z hw, e.2.2⟩, z)
          left_inv := fun w ↦ by rcases w with _ | ⟨_, _⟩ <;> rfl
          right_inv := fun w ↦ by rcases w with ⟨_ | ⟨_, _⟩, _⟩ <;> rfl
          map_rel_iff' := @fun w₁ w₂ ↦ by
            rcases w₁ with v₁ | ⟨e₁, z₁⟩ <;> rcases w₂ with v₂ | ⟨e₂, z₂⟩
            · exact Iff.rfl
            · exact Iff.rfl
            · exact Iff.rfl
            · dsimp only [_root_.Equiv.coe_fn_mk]
              change M.Adj (Sum.inr _) (Sum.inr _) ↔ _
              rw [abSelectedEdgeSub_adj_inr_inr, abSelectedEdgeSub_adj_inr_inr]
              refine and_congr_left' ⟨fun he ↦ ?_, fun he ↦ ?_⟩
              · have hv : e₁.1 = e₂.1 :=
                  congrArg (Subtype.val : {e : Sym2 V // e ∈ Q' ∧ e ∈ B.edgeSet} → Sym2 V) he
                exact Subtype.ext hv
              · have hv : e₁.1 = e₂.1 :=
                  congrArg (Subtype.val : {e : Sym2 V // e ∈ (S : Set (Sym2 V)) ∧
                    e ∈ B.edgeSet} → Sym2 V) he
                exact Subtype.ext hv }
      have hA_sl : (M.induce (Aside ∪ {x, y})).IsStraightLinePlanar :=
        isoA.isStraightLinePlanar_iff.mp
          ((isTopologicallyPlanar_iff_isStraightLinePlanar _).mp ihS)
      have hdisj : Disjoint Aside Bside :=
        Set.disjoint_left.mpr fun _ hwA hwB ↦ hwA (Or.inl hwB)
      have hxA : x ∉ Aside := fun hx_in ↦ hx_in (Or.inr (Or.inl rfl))
      have hyA : y ∉ Aside := fun hy_in ↦ hy_in (Or.inr (Or.inr rfl))
      have hxB : x ∉ Bside := by rintro ⟨_, hz⟩; exact nomatch hz
      have hyB : y ∉ Bside := by rintro ⟨_, hz⟩; exact nomatch hz
      have hcover : Aside ∪ Bside ∪ ({x, y} : Set _) = Set.univ := by
        rw [Set.union_assoc]
        exact Set.compl_union_self (Bside ∪ {x, y})
      have hnoedge : ∀ a ∈ Aside, ∀ b ∈ Bside, ¬ M.Adj a b := by
        rintro a ha _ ⟨z, rfl⟩ hadj
        rcases a with v₀ | ⟨e, z'⟩
        · rw [abSelectedEdgeSub_adj_inl_inr] at hadj
          rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hxA ha
          · exact hyA ha
        · rw [abSelectedEdgeSub_adj_inr_inr] at hadj
          rcases hadj with ⟨rfl, _⟩
          exact ha (Or.inl ⟨z', rfl⟩)
      obtain ⟨a, _, b, _, htop⟩ := exists_isTopologicallyPlanar_sup_edge_of_two_separator
        hxy hAne hBne hdisj hxA hyA hxB hyB hcover hnoedge hA_sl hB_sl
      exact htop.mono le_sup_left
    · rw [Set.not_nonempty_iff_eq_empty] at hAne
      have huniv : Bside ∪ {x, y} = Set.univ := by
        rw [← Set.compl_empty_iff]
        exact hAne
      let isoUniv : M ≃g M.induce (Bside ∪ {x, y}) :=
        { toFun := fun w ↦ ⟨w, huniv.symm ▸ Set.mem_univ w⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact isoUniv.toCopy.isTopologicallyPlanar hB_sl.isTopologicallyPlanar

/-! ### 3. Penalized Forest Functional $\beta(B, Q)$ and Selected-Edge Transfer Law -/

/-- Number of edges $e_Q(S) = |\{uv \in Q : u, v \in S\}|$ in `Q` with both endpoints in `S`. -/
@[expose]
noncomputable def abEdgeCountIn {V : Type*} (Q : Set (Sym2 V)) (S : Set V) : ℕ :=
  {e ∈ Q | ∀ v ∈ e, v ∈ S}.ncard

/-- Definitional expansion of `abEdgeCountIn`. -/
theorem abEdgeCountIn_def {V : Type*} (Q : Set (Sym2 V)) (S : Set V) :
    abEdgeCountIn Q S = {e ∈ Q | ∀ v ∈ e, v ∈ S}.ncard := rfl

@[simp, grind =]
theorem abEdgeCountIn_empty_left {V : Type*} (S : Set V) :
    abEdgeCountIn (∅ : Set (Sym2 V)) S = 0 := by
  simp [abEdgeCountIn_def]

@[simp, grind =]
theorem abEdgeCountIn_empty_right {V : Type*} (Q : Set (Sym2 V)) :
    abEdgeCountIn Q (∅ : Set V) = 0 := by
  have hempty : {e ∈ Q | ∀ v ∈ e, v ∈ (∅ : Set V)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun e ⟨_, he⟩ ↦ he e.out.1 (Sym2.out_fst_mem e)
  rw [abEdgeCountIn_def, hempty, Set.ncard_empty]

/-- When `Q = B.edgeSet`, `abEdgeCountIn B.edgeSet S` coincides with
`(B.induce S).edgeSet.ncard`. -/
@[simp, grind =]
theorem abEdgeCountIn_edgeSet {V : Type*} (B : SimpleGraph V) (S : Set V) :
    abEdgeCountIn B.edgeSet S = (B.induce S).edgeSet.ncard := by
  have himg : Sym2.map (Subtype.val : S → V) '' (B.induce S).edgeSet =
      {e ∈ B.edgeSet | ∀ v ∈ e, v ∈ S} := by
    ext e
    constructor
    · rintro ⟨ε, hε, rfl⟩
      have hadj : (B.induce S).Adj (Quot.out ε).1 (Quot.out ε).2 := adj_out_of_mem_edgeSet hε
      rw [← Sym2.mk_fst_out_snd_out ε]
      refine ⟨B.mem_edgeSet.mpr hadj, ?_⟩
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact (Quot.out ε).1.2
      · exact (Quot.out ε).2.2
    · rintro ⟨heB, heS⟩
      have hadj : B.Adj (Quot.out e).1 (Quot.out e).2 := adj_out_of_mem_edgeSet heB
      let uS : S := ⟨(Quot.out e).1, heS _ (Sym2.out_fst_mem e)⟩
      let vS : S := ⟨(Quot.out e).2, heS _ (Sym2.out_snd_mem e)⟩
      refine ⟨s(uS, vS), (B.induce S).mem_edgeSet.mpr hadj, ?_⟩
      exact Sym2.mk_fst_out_snd_out e
  rw [abEdgeCountIn_def, ← himg,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- Monotonicity bound: for `Q ⊆ B.edgeSet` on a finite vertex type,
`abEdgeCountIn Q S ≤ (B.induce S).edgeSet.ncard`. -/
theorem abEdgeCountIn_le_ncard_edgeSet_induce {V : Type*} [Finite V]
    {B : SimpleGraph V} {Q : Set (Sym2 V)} (hQ : Q ⊆ B.edgeSet) (S : Set V) :
    abEdgeCountIn Q S ≤ (B.induce S).edgeSet.ncard := by
  cases nonempty_fintype V
  rw [← abEdgeCountIn_edgeSet B S, abEdgeCountIn_def, abEdgeCountIn_def]
  exact Set.ncard_le_ncard (fun _ ⟨heQ, heS⟩ ↦ ⟨hQ heQ, heS⟩) (Set.toFinite _)

/-- Every finite induced forest `S` spans at most `S.ncard` edges:
`(B.induce S).edgeSet.ncard ≤ S.ncard`. -/
theorem ncard_edgeSet_induce_le_ncard_of_isInducedForest {V : Type*} [Finite V]
    {B : SimpleGraph V} {S : Set V} (hS : B.IsInducedForest S) :
    (B.induce S).edgeSet.ncard ≤ S.ncard := by
  have heuler := hS.ncard_eq_ncard_edgeSet_add_components
  omega

/-- No-truncation inequality for induced forests: for `Q ⊆ B.edgeSet` and any induced forest `S`
of `B`, `abEdgeCountIn Q S ≤ S.ncard`. -/
theorem abEdgeCountIn_le_ncard_of_isInducedForest {V : Type*} [Finite V]
    {B : SimpleGraph V} {Q : Set (Sym2 V)} (hQ : Q ⊆ B.edgeSet)
    {S : Set V} (hS : B.IsInducedForest S) :
    abEdgeCountIn Q S ≤ S.ncard :=
  (abEdgeCountIn_le_ncard_edgeSet_induce hQ S).trans
  (ncard_edgeSet_induce_le_ncard_of_isInducedForest hS)

/-- `Finset` specialization of `abEdgeCountIn_le_ncard_of_isInducedForest`:
`abEdgeCountIn Q (S : Set V) ≤ S.card`. -/
theorem abEdgeCountIn_le_card_of_isInducedForest {V : Type*} [Finite V]
    {B : SimpleGraph V} {Q : Set (Sym2 V)} (hQ : Q ⊆ B.edgeSet)
    {S : Finset V} (hS : B.IsInducedForest (S : Set V)) :
    abEdgeCountIn Q (S : Set V) ≤ S.card := by
  rw [← Set.ncard_coe_finset]
  exact abEdgeCountIn_le_ncard_of_isInducedForest hQ hS

/-- Penalized induced-forest functional
$\beta(B, Q) = \max\{|S| - e_Q(S) : S \subseteq V(B),\ B[S]\text{ is a forest}\}$. -/
@[expose]
noncomputable def abPenalizedForestNum {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V)) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset V, B.IsInducedForest (S : Set V) ∧
    n = S.card - abEdgeCountIn Q (S : Set V)}

/-- Definitional expansion of `abPenalizedForestNum`. -/
theorem abPenalizedForestNum_def {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V)) :
    abPenalizedForestNum B Q =
      sSup {n : ℕ | ∃ S : Finset V, B.IsInducedForest (S : Set V) ∧
        n = S.card - abEdgeCountIn Q (S : Set V)} := rfl

private lemma nonempty_abPenalizedForestSet {V : Type*} (B : SimpleGraph V) (Q : Set (Sym2 V)) :
    {n : ℕ | ∃ S : Finset V, B.IsInducedForest (S : Set V) ∧
      n = S.card - abEdgeCountIn Q (S : Set V)}.Nonempty :=
  ⟨0, ∅, by rw [Finset.coe_empty]; exact PaperLib.SimpleGraph.isInducedForest_empty, by simp⟩

private lemma bddAbove_abPenalizedForestSet {V : Type*} [Finite V]
    (B : SimpleGraph V) (Q : Set (Sym2 V)) :
    BddAbove {n : ℕ | ∃ S : Finset V, B.IsInducedForest (S : Set V) ∧
      n = S.card - abEdgeCountIn Q (S : Set V)} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, fun _ ⟨S, _, hn⟩ ↦ hn ▸ (Nat.sub_le _ _).trans S.card_le_univ⟩

/-- Upper-bound property of `abPenalizedForestNum`: every finite induced forest `S`
satisfies `S.card - abEdgeCountIn Q (S : Set V) ≤ abPenalizedForestNum B Q`. -/
theorem le_abPenalizedForestNum_of_isInducedForest {V : Type*} [Finite V]
    {B : SimpleGraph V} (Q : Set (Sym2 V)) {S : Finset V}
    (hS : B.IsInducedForest (S : Set V)) :
    S.card - abEdgeCountIn Q (S : Set V) ≤ abPenalizedForestNum B Q :=
  le_csSup (bddAbove_abPenalizedForestSet B Q) ⟨S, hS, rfl⟩

/-- Attainment of `abPenalizedForestNum`: on any finite vertex type, there exists a
finite induced forest `S` of `B` with
`S.card - abEdgeCountIn Q (S : Set V) = abPenalizedForestNum B Q`. -/
theorem exists_finset_isInducedForest_abPenalizedForestNum {V : Type*} [Finite V]
    (B : SimpleGraph V) (Q : Set (Sym2 V)) :
    ∃ S : Finset V, B.IsInducedForest (S : Set V) ∧
      S.card - abEdgeCountIn Q (S : Set V) = abPenalizedForestNum B Q := by
  obtain ⟨S, hS, hn⟩ :=
    Nat.sSup_mem (nonempty_abPenalizedForestSet B Q) (bddAbove_abPenalizedForestSet B Q)
  exact ⟨S, hS, hn.symm⟩

/-- Upper-bound characterization of `abPenalizedForestNum` on finite vertex types. -/
theorem abPenalizedForestNum_le_iff {V : Type*} [Finite V]
    {B : SimpleGraph V} {Q : Set (Sym2 V)} {n : ℕ} :
    abPenalizedForestNum B Q ≤ n ↔
      ∀ S : Finset V, B.IsInducedForest (S : Set V) →
        S.card - abEdgeCountIn Q (S : Set V) ≤ n := by
  refine ⟨fun h S hS ↦ (le_abPenalizedForestNum_of_isInducedForest Q hS).trans h, fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_finset_isInducedForest_abPenalizedForestNum B Q
  exact hcard ▸ h S hS

private lemma isInducedForest_preimage_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) {T : Set W} (hT : H.IsInducedForest T) :
    G.IsInducedForest (f ⁻¹' T) := by
  rw [PaperLib.SimpleGraph.isInducedForest_iff] at hT ⊢
  exact hT.embedding
    { toFun := fun x ↦ ⟨f x.1, x.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h))
      map_rel_iff' := f.map_rel_iff }

private lemma isInducedForest_image_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) {S : Set V} (hS : G.IsInducedForest S) :
    H.IsInducedForest (f '' S) := by
  rw [PaperLib.SimpleGraph.isInducedForest_iff] at hS ⊢
  refine hS.embedding ?_
  let e : S ≃ (f '' S) := Equiv.Set.image f S f.injective
  exact
    { toFun := e.symm
      inj' := e.symm.injective
      map_rel_iff' := @fun a b ↦ by
        have ha : f (e.symm a).1 = a.1 := congrArg Subtype.val (e.apply_symm_apply a)
        have hb : f (e.symm b).1 = b.1 := congrArg Subtype.val (e.apply_symm_apply b)
        change G.Adj (e.symm a).1 (e.symm b).1 ↔ H.Adj a.1 b.1
        rw [← f.map_rel_iff, ha, hb] }

private lemma sum_indicator_decorated_edges {V : Type*} [DecidableEq V]
    {B : SimpleGraph V} {Q : Set (Sym2 V)}
    [Fintype {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}]
    (hQ : Q ⊆ B.edgeSet) (S : Finset V) :
    (∑ e : {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet},
      if (Quot.out e.1).1 ∈ S ∧ (Quot.out e.1).2 ∈ S then (1 : ℕ) else 0) =
      abEdgeCountIn Q (S : Set V) := by
  classical
  let D := {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}
  let M : Finset D := Finset.univ.filter fun e : D ↦
    (Quot.out e.1).1 ∈ S ∧ (Quot.out e.1).2 ∈ S
  have hsum : (∑ e : D, if (Quot.out e.1).1 ∈ S ∧ (Quot.out e.1).2 ∈ S then (1 : ℕ) else 0) =
      M.card := (Finset.card_filter _ _).symm
  have himg : Subtype.val '' (M : Set D) = {e ∈ Q | ∀ v ∈ e, v ∈ (S : Set V)} := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, M, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
      refine ⟨e'.2.1, ?_⟩
      rw [← Sym2.mk_fst_out_snd_out e'.1, Sym2.ball]
      exact ⟨h1, h2⟩
    · rintro ⟨heQ, heS⟩
      have he' : e ∈ Q ∧ e ∈ B.edgeSet := ⟨heQ, hQ heQ⟩
      refine ⟨⟨e, he'⟩, ?_, rfl⟩
      rw [← Sym2.mk_fst_out_snd_out e, Sym2.ball] at heS
      exact heS
  rw [hsum, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective (M : Set D) Subtype.val_injective, himg, abEdgeCountIn_def]

/-- **Theorem 3.1 (Selected-Edge Transfer Law)**: for every finite simple graph `B` and every
decorated edge subset `Q ⊆ B.edgeSet`,
`(abSelectedEdgeSub B Q).inducedForestNum = 6 * Q.ncard + abPenalizedForestNum B Q`. -/
theorem inducedForestNum_abSelectedEdgeSub {V : Type*} [Finite V]
    (B : SimpleGraph V) {Q : Set (Sym2 V)} (hQ : Q ⊆ B.edgeSet) :
    (abSelectedEdgeSub B Q).inducedForestNum = 6 * Q.ncard + abPenalizedForestNum B Q := by
  classical
  cases nonempty_fintype V
  let D := {e : Sym2 V // e ∈ Q ∧ e ∈ B.edgeSet}
  let instFintypeD : Fintype D := Fintype.ofFinite D
  have hcardD : Fintype.card D = Q.ncard := by
    have heq : {e : Sym2 V | e ∈ Q ∧ e ∈ B.edgeSet} = Q :=
      Set.inter_eq_self_of_subset_left hQ
    rw [← Nat.card_eq_fintype_card]
    change Nat.card ↥{e : Sym2 V | e ∈ Q ∧ e ∈ B.edgeSet} = Q.ncard
    rw [Nat.card_coe_set_eq, heq]
  refine le_antisymm ?_ ?_
  · -- Upper bound: decompose any induced forest F into S ⊆ V and internal slices Y_e
    refine PaperLib.SimpleGraph.inducedForestNum_le_iff.mpr fun F hF ↦ ?_
    let S : Finset V := Finset.univ.filter fun v : V ↦ (Sum.inl v : AbSelectedEdgeSubVert B Q) ∈ F
    let Y : D → Finset (Fin 12) := fun e ↦
      Finset.univ.filter fun x : Fin 12 ↦ (Sum.inr (e, x) : AbSelectedEdgeSubVert B Q) ∈ F
    have hF_card : F.card = S.card + ∑ e : D, (Y e).card := by
      have hF_univ : F = Finset.univ.filter (· ∈ F) := by ext w; simp
      conv_lhs => rw [hF_univ]
      rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp_rw [← Finset.card_filter]
      rfl
    have hS_pre : (S : Set V) = abSelectedEdgeSubBaseEmbed B Q ⁻¹' (F : Set _) := by
      ext v; simp [S]
    have hS_forest : B.IsInducedForest (S : Set V) := by
      rw [hS_pre]
      exact isInducedForest_preimage_embedding (abSelectedEdgeSubBaseEmbed B Q) hF
    have hY_le : ∀ e : D,
        (Y e).card + (if (Quot.out e.1).1 ∈ S ∧ (Quot.out e.1).2 ∈ S then 1 else 0) ≤ 6 := by
      intro e
      let Te : Set (Fin 14) := abGadgetCopyEmbed B Q e ⁻¹' (F : Set _)
      have hTe_acyc : (abGadget.induce Te).IsAcyclic :=
        isInducedForest_preimage_embedding (abGadgetCopyEmbed B Q e) hF
      have hub := card_filter_abInternalEmbed_le_of_isAcyclic (S := Te) hTe_acyc
      have hYe_eq : Y e = Finset.univ.filter (fun x : Fin 12 ↦ abInternalEmbed x ∈ Te) := by
        ext x
        simp only [Y, Te, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
          abGadgetCopyEmbed_abInternalEmbed, Finset.mem_coe]
      have hg_iff : abTermG ∈ Te ↔ (Quot.out e.1).1 ∈ S := by
        simp [Te, S]
      have hh_iff : abTermH ∈ Te ↔ (Quot.out e.1).2 ∈ S := by
        simp [Te, S]
      rw [← hYe_eq] at hub
      split_ifs with h12
      · obtain ⟨hg, hh⟩ := (⟨hg_iff.mpr h12.1, hh_iff.mpr h12.2⟩ : abTermG ∈ Te ∧ abTermH ∈ Te)
        simp only [hg, hh, and_self, ↓reduceIte] at hub
        omega
      · have hnotgh : ¬ (abTermG ∈ Te ∧ abTermH ∈ Te) :=
          fun ⟨hg, hh⟩ ↦ h12 ⟨hg_iff.mp hg, hh_iff.mp hh⟩
        simp only [hnotgh] at hub
        omega
    have hsum_Y : (∑ e : D, (Y e).card) + abEdgeCountIn Q (S : Set V) ≤ 6 * Q.ncard := by
      rw [← sum_indicator_decorated_edges hQ S, ← Finset.sum_add_distrib]
      calc ∑ e : D,
            ((Y e).card + if (Quot.out e.1).1 ∈ S ∧ (Quot.out e.1).2 ∈ S then 1 else 0)
          ≤ ∑ _e : D, 6 := Finset.sum_le_sum fun e _ ↦ hY_le e
        _ = 6 * Q.ncard := by
          rw [Finset.sum_const, Finset.card_univ, hcardD, smul_eq_mul, mul_comm]
    have hab_le := abEdgeCountIn_le_card_of_isInducedForest hQ hS_forest
    have hpen_le := le_abPenalizedForestNum_of_isInducedForest Q hS_forest
    omega
  · -- Lower bound: glue local witnesses from Lemma 2.2 onto an optimal base forest S
    obtain ⟨S, hS_forest, hS_opt⟩ := exists_finset_isInducedForest_abPenalizedForestNum B Q
    have hab_le := abEdgeCountIn_le_card_of_isInducedForest hQ hS_forest
    let gIn : D → Bool := fun e ↦ decide ((Quot.out e.1).1 ∈ S)
    let hIn : D → Bool := fun e ↦ decide ((Quot.out e.1).2 ∈ S)
    let W : D → Finset (Fin 12) := fun e ↦ abGadgetWitness (gIn e) (hIn e)
    let U : D → Set (Fin 14) := fun e ↦
      {z : Fin 14 | (z = abTermG ∧ gIn e = true) ∨ (z = abTermH ∧ hIn e = true)} ∪
        abInternalEmbed '' (W e : Set (Fin 12))
    let L : D → Set (AbSelectedEdgeSubVert B Q) := fun e ↦
      abGadgetCopyEmbed B Q e '' U e
    have hL_forest : ∀ e : D, (abSelectedEdgeSub B Q).IsInducedForest (L e) := fun e ↦
      isInducedForest_image_embedding (abGadgetCopyEmbed B Q e)
        (isAcyclic_induce_abGadgetWitness (gIn e) (hIn e))
    have hL_mem : ∀ (e : D) (w : AbSelectedEdgeSubVert B Q),
        w ∈ L e ↔
          (w = Sum.inl (Quot.out e.1).1 ∧ (Quot.out e.1).1 ∈ S) ∨
          (w = Sum.inl (Quot.out e.1).2 ∧ (Quot.out e.1).2 ∈ S) ∨
          ∃ x ∈ W e, w = Sum.inr (e, x) := by
      intro e w
      simp only [L, U, gIn, hIn, decide_eq_true_eq]
      constructor
      · rintro ⟨z, (⟨rfl, hg⟩ | ⟨rfl, hh⟩) | ⟨x, hx, rfl⟩, rfl⟩
        · rw [abGadgetCopyEmbed_abTermG]; exact Or.inl ⟨rfl, hg⟩
        · rw [abGadgetCopyEmbed_abTermH]; exact Or.inr (Or.inl ⟨rfl, hh⟩)
        · rw [abGadgetCopyEmbed_abInternalEmbed]
          exact Or.inr (Or.inr ⟨x, Finset.mem_coe.mp hx, rfl⟩)
      · rintro (⟨rfl, hg⟩ | ⟨rfl, hh⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨abTermG, Or.inl (Or.inl ⟨rfl, hg⟩), abGadgetCopyEmbed_abTermG B Q e⟩
        · exact ⟨abTermH, Or.inl (Or.inr ⟨rfl, hh⟩), abGadgetCopyEmbed_abTermH B Q e⟩
        · exact ⟨abInternalEmbed x, Or.inr ⟨x, Finset.mem_coe.mpr hx, rfl⟩,
            abGadgetCopyEmbed_abInternalEmbed B Q e x⟩
    let Fset : Finset D → Set (AbSelectedEdgeSubVert B Q) := fun A ↦
      (Sum.inl '' (S : Set V)) ∪ ⋃ e ∈ A, L e
    have hFset_mem : ∀ (A : Finset D) (w : AbSelectedEdgeSubVert B Q),
        w ∈ Fset A ↔ (∃ v ∈ S, w = Sum.inl v) ∨ ∃ e ∈ A, ∃ x ∈ W e, w = Sum.inr (e, x) := by
      intro A w
      simp only [Fset, Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_iUnion, exists_prop]
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨e, heA, hwL⟩)
        · exact Or.inl ⟨v, hv, rfl⟩
        · rcases (hL_mem e w).mp hwL with ⟨rfl, huS⟩ | ⟨rfl, hvS⟩ | ⟨x, hx, rfl⟩
          · exact Or.inl ⟨_, huS, rfl⟩
          · exact Or.inl ⟨_, hvS, rfl⟩
          · exact Or.inr ⟨e, heA, x, hx, rfl⟩
      · rintro (⟨v, hv, rfl⟩ | ⟨e, heA, x, hx, rfl⟩)
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨e, heA, (hL_mem e _).mpr (Or.inr (Or.inr ⟨x, hx, rfl⟩))⟩
    have hFset_forest : ∀ A : Finset D, (abSelectedEdgeSub B Q).IsInducedForest (Fset A) := by
      intro A
      refine Finset.induction_on A ?_ ?_
      · simp only [Fset, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
          Set.union_empty]
        exact isInducedForest_image_embedding (abSelectedEdgeSubBaseEmbed B Q) hS_forest
      · intro e₀ A he₀ ih
        have hF_ins : Fset (insert e₀ A) = Fset A ∪ L e₀ := by
          ext w
          simp only [Fset, Finset.mem_insert, Set.mem_union, Set.mem_iUnion]
          exact ⟨fun h ↦ h.elim (Or.inl ∘ Or.inl) fun ⟨e, he, hw⟩ ↦
              he.elim (fun h0 ↦ Or.inr (h0 ▸ hw)) fun heA ↦ Or.inl (Or.inr ⟨e, heA, hw⟩),
            fun h ↦ h.elim (fun hA ↦ hA.elim Or.inl fun ⟨e, heA, hw⟩ ↦
              Or.inr ⟨e, Or.inr heA, hw⟩) fun hw ↦ Or.inr ⟨e₀, Or.inl rfl, hw⟩⟩
        rw [hF_ins]
        let x₀ : AbSelectedEdgeSubVert B Q := Sum.inl (Quot.out e₀.1).1
        let y₀ : AbSelectedEdgeSubVert B Q := Sum.inl (Quot.out e₀.1).2
        have hx₀y₀_adj : (abSelectedEdgeSub B Q).Adj x₀ y₀ :=
          abSelectedEdgeSub_adj_inl_inl.mpr (adj_out_of_mem_edgeSet e₀.2.2)
        refine ih.union_of_pair_inter_adj (hL_forest e₀) (u := x₀) (v := y₀) ?_
          (fun _ _ ↦ Or.inr hx₀y₀_adj) ?_
        · intro w ⟨hwA, hwL⟩
          rcases (hL_mem e₀ w).mp hwL with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨x, _, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso
            rcases (hFset_mem A _).mp hwA with ⟨_, _, hv⟩ | ⟨e, heA, _, _, h⟩
            · exact nomatch hv
            · exact he₀ ((Prod.mk.inj (Sum.inr.inj h)).1 ▸ heA)
        · intro a b ⟨ha_in, ha_notL⟩ ⟨hb_inL, hb_notA⟩ hadj
          obtain ⟨x, _, rfl⟩ : ∃ x ∈ W e₀, b = Sum.inr (e₀, x) := by
            rcases (hL_mem e₀ b).mp hb_inL with ⟨rfl, huS⟩ | ⟨rfl, hvS⟩ | hx
            · exfalso; exact hb_notA (Or.inl ⟨_, Finset.mem_coe.mpr huS, rfl⟩)
            · exfalso; exact hb_notA (Or.inl ⟨_, Finset.mem_coe.mpr hvS, rfl⟩)
            · exact hx
          rcases (hFset_mem A a).mp ha_in with ⟨v, hvS, rfl⟩ | ⟨e, heA, x', _, rfl⟩
          · rw [abSelectedEdgeSub_adj_inl_inr] at hadj
            rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact ha_notL ((hL_mem e₀ _).mpr (Or.inl ⟨rfl, hvS⟩))
            · exact ha_notL ((hL_mem e₀ _).mpr (Or.inr (Or.inl ⟨rfl, hvS⟩)))
          · rw [abSelectedEdgeSub_adj_inr_inr] at hadj
            have he_eq : e = e₀ := hadj.1
            exact he₀ (he_eq ▸ heA)
    let inrEmb : D → (Fin 12 ↪ AbSelectedEdgeSubVert B Q) :=
      fun e ↦ ⟨fun x ↦ Sum.inr (e, x), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
    let Ffin : Finset (AbSelectedEdgeSubVert B Q) :=
      S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        Finset.univ.biUnion fun e : D ↦ (W e).map (inrEmb e)
    have hFfin_coe : (Ffin : Set (AbSelectedEdgeSubVert B Q)) = Fset Finset.univ := by
      ext w
      rw [hFset_mem]
      simp only [Ffin, Finset.mem_coe, Finset.mem_union, Finset.mem_map, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, inrEmb]
      exact ⟨fun h ↦ h.elim (fun ⟨v, hv, hvw⟩ ↦ Or.inl ⟨v, hv, hvw.symm⟩)
          fun ⟨e, x, hx, hxw⟩ ↦ Or.inr ⟨e, x, hx, hxw.symm⟩,
        fun h ↦ h.elim (fun ⟨v, hv, hvw⟩ ↦ Or.inl ⟨v, hv, hvw.symm⟩)
          fun ⟨e, x, hx, hxw⟩ ↦ Or.inr ⟨e, x, hx, hxw.symm⟩⟩
    have hFfin_forest : (abSelectedEdgeSub B Q).IsInducedForest (Ffin : Set _) := by
      rw [hFfin_coe]; exact hFset_forest Finset.univ
    have hdisj_union : Disjoint (S.map ⟨Sum.inl, Sum.inl_injective⟩)
        (Finset.univ.biUnion fun e : D ↦ (W e).map (inrEmb e)) := by
      rw [Finset.disjoint_left]
      intro w hwS hwW
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hwS
      obtain ⟨e, _, hwWe⟩ := Finset.mem_biUnion.mp hwW
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hwWe
      exact nomatch h
    have hFfin_card : Ffin.card = S.card + ∑ e : D, (W e).card := by
      rw [Finset.card_union_of_disjoint hdisj_union, Finset.card_map, Finset.card_biUnion]
      · simp_rw [Finset.card_map]
      · intro e₁ _ e₂ _ hne
        change Disjoint ((W e₁).map (inrEmb e₁)) ((W e₂).map (inrEmb e₂))
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_map.mp hw₁
        obtain ⟨x₂, _, h⟩ := Finset.mem_map.mp hw₂
        exact hne (Prod.mk.inj (Sum.inr.inj h)).1.symm
    have hW_sum : (∑ e : D, (W e).card) + abEdgeCountIn Q (S : Set V) = 6 * Q.ncard := by
      rw [← sum_indicator_decorated_edges hQ S, ← Finset.sum_add_distrib]
      have hterm : ∀ e : D,
          (W e).card + (if (Quot.out e.1).1 ∈ S ∧ (Quot.out e.1).2 ∈ S then 1 else 0) = 6 := by
        intro e
        dsimp only [W]
        rw [card_abGadgetWitness]
        have hand : (gIn e && hIn e) = true ↔
            (Quot.out e.1).1 ∈ S ∧ (Quot.out e.1).2 ∈ S := by
          simp [gIn, hIn]
        by_cases h12 : (Quot.out e.1).1 ∈ S ∧ (Quot.out e.1).2 ∈ S
        · have hb : (gIn e && hIn e) = true := hand.mpr h12
          simp [hb, h12]
        · have hf : (gIn e && hIn e) = false := Bool.eq_false_iff.mpr (mt hand.mp h12)
          simp [hf, h12]
      rw [Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_const, Finset.card_univ, hcardD,
        smul_eq_mul, mul_comm]
    have hcard_eq : Ffin.card = 6 * Q.ncard + abPenalizedForestNum B Q := by omega
    exact hcard_eq ▸ hFfin_forest.card_le_inducedForestNum

/-! ### 4. Full-Edge Specialization, $K_4$ Benchmark, and Bipyramid Consequences -/

/-- **Full-edge penalized forest number**: when every edge of `B` is decorated (`Q = B.edgeSet`),
`abPenalizedForestNum B B.edgeSet = B.indepNum`. -/
@[simp, grind =]
theorem abPenalizedForestNum_edgeSet {V : Type*} [Finite V] (B : SimpleGraph V) :
    abPenalizedForestNum B B.edgeSet = B.indepNum := by
  refine le_antisymm ?_ ?_
  · refine abPenalizedForestNum_le_iff.mpr fun S hS ↦ ?_
    rw [abEdgeCountIn_edgeSet, ← Set.ncard_coe_finset]
    exact hS.ncard_sub_ncard_edgeSet_le_indepNum
  · obtain ⟨S, hS⟩ := B.maximumIndepSet_exists
    have hpen := le_abPenalizedForestNum_of_isInducedForest B.edgeSet
      (PaperLib.SimpleGraph.IsIndepSet.isInducedForest hS.isIndepSet)
    rw [abEdgeCountIn_edgeSet, ← Set.ncard_coe_finset,
      PaperLib.SimpleGraph.IsMaximumIndepSet.ncard_sub_ncard_edgeSet_eq_indepNum hS] at hpen
    exact hpen

/-- **Full-edge substitution formula (`\eqref{eq:full}`)**: for every finite simple graph `B`,
`(abSelectedEdgeSub B B.edgeSet).inducedForestNum = 6 * B.edgeSet.ncard + B.indepNum`. -/
theorem inducedForestNum_abSelectedEdgeSub_edgeSet {V : Type*} [Finite V] (B : SimpleGraph V) :
    (abSelectedEdgeSub B B.edgeSet).inducedForestNum = 6 * B.edgeSet.ncard + B.indepNum := by
  rw [inducedForestNum_abSelectedEdgeSub B Set.Subset.rfl, abPenalizedForestNum_edgeSet]

private lemma ncard_edgeSet_completeGraph_fin_four :
    (completeGraph (Fin 4)).edgeSet.ncard = 6 := by
  have hcard : (completeGraph (Fin 4)).edgeFinset.card = 6 := by decide
  rw [← (completeGraph (Fin 4)).coe_edgeFinset, Set.ncard_coe_finset, hcard]

private lemma indepNum_completeGraph_fin_four :
    (completeGraph (Fin 4)).indepNum = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (completeGraph (Fin 4)).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    exact Finset.card_le_one.mpr fun u hu v hv ↦
      by_contra fun huv ↦ hS.isIndepSet hu hv huv huv
  · have hind : (completeGraph (Fin 4)).IsIndepSet (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [Finset.coe_singleton]; exact Set.pairwise_singleton _ _
    simpa using hind.card_le_indepNum

/-- Full-edge substitution on $B = K_4$ (`completeGraph (Fin 4)`) has `76` vertices. -/
theorem natCard_abSelectedEdgeSubVert_completeGraph_fin_four :
    Nat.card (AbSelectedEdgeSubVert (completeGraph (Fin 4)) (completeGraph (Fin 4)).edgeSet) =
      76 := by
  rw [natCard_abSelectedEdgeSubVert Set.Subset.rfl, Nat.card_fin,
    ncard_edgeSet_completeGraph_fin_four]

/-- Full-edge substitution on $B = K_4$ (`completeGraph (Fin 4)`) has induced-forest number `37`. -/
theorem inducedForestNum_abSelectedEdgeSub_completeGraph_fin_four :
    (abSelectedEdgeSub (completeGraph (Fin 4)) (completeGraph (Fin 4)).edgeSet).inducedForestNum =
      37 := by
  rw [inducedForestNum_abSelectedEdgeSub_edgeSet, ncard_edgeSet_completeGraph_fin_four,
    indepNum_completeGraph_fin_four]

/-- **Remark 4.2 (`\label{rem:odd}` — penalized forest number)**: for every `r ≥ 2`, the odd
bipyramid `abOddBipyramid r` with decorated maximum rim matching `abOddBipyramidMatching r`
satisfies `abPenalizedForestNum (abOddBipyramid r) (abOddBipyramidMatching r) = r + 1`. -/
theorem abPenalizedForestNum_abOddBipyramid {r : ℕ} (hr : 2 ≤ r) :
    abPenalizedForestNum (abOddBipyramid r) (abOddBipyramidMatching r) = r + 1 := by
  refine le_antisymm ?_ ?_
  · refine abPenalizedForestNum_le_iff.mpr fun S hS ↦ ?_
    rw [abEdgeCountIn_def]
    exact card_sub_ncard_abOddBipyramidMatching_le_of_isAcyclic hr S hS
  · have hwit_forest : (abOddBipyramid r).IsInducedForest
        (abOddBipyramidWitness r : Set (Fin (2 * r + 3))) :=
      isAcyclic_induce_abOddBipyramidWitness r
    have hle := le_abPenalizedForestNum_of_isInducedForest (abOddBipyramidMatching r) hwit_forest
    rw [abEdgeCountIn_def] at hle
    simpa only [Finset.mem_coe,
      card_sub_ncard_abOddBipyramidMatching_abOddBipyramidWitness r] using hle

/-- **Remark 4.2 (`\label{rem:odd}` — vertex count)**: for every `r : ℕ`, the substituted odd
bipyramid $X(B_r, Q_r)$ has `14 * r + 3` vertices. -/
theorem natCard_abSelectedEdgeSubVert_abOddBipyramid (r : ℕ) :
    Nat.card (AbSelectedEdgeSubVert (abOddBipyramid r) (abOddBipyramidMatching r)) =
      14 * r + 3 := by
  rw [natCard_abSelectedEdgeSubVert (abOddBipyramidMatching_subset_edgeSet r), Nat.card_fin,
    ncard_abOddBipyramidMatching]
  omega

/-- **Remark 4.2 (`\label{rem:odd}` — induced-forest number)**: for every `r ≥ 2`, the substituted
odd bipyramid $X(B_r, Q_r)$ has induced-forest number `7 * r + 1`. -/
theorem inducedForestNum_abSelectedEdgeSub_abOddBipyramid {r : ℕ} (hr : 2 ≤ r) :
    (abSelectedEdgeSub (abOddBipyramid r) (abOddBipyramidMatching r)).inducedForestNum =
      7 * r + 1 := by
  rw [inducedForestNum_abSelectedEdgeSub (abOddBipyramid r)
      (abOddBipyramidMatching_subset_edgeSet r),
    ncard_abOddBipyramidMatching, abPenalizedForestNum_abOddBipyramid hr]
  omega

/-- **Remark 4.2 (`\label{rem:odd}` — exact induced-forest density)**: for every `r ≥ 2`, the
induced-forest density of $X(B_r, Q_r)$ equals $1/2 - 1/(2(14r + 3))$. -/
theorem abSelectedEdgeSub_abOddBipyramid_ratio_eq {r : ℕ} (hr : 2 ≤ r) :
    ((abSelectedEdgeSub (abOddBipyramid r) (abOddBipyramidMatching r)).inducedForestNum : ℝ) /
        (Nat.card (AbSelectedEdgeSubVert (abOddBipyramid r) (abOddBipyramidMatching r)) : ℝ) =
      1 / 2 - 1 / (2 * (14 * (r : ℝ) + 3)) := by
  rw [inducedForestNum_abSelectedEdgeSub_abOddBipyramid hr,
    natCard_abSelectedEdgeSubVert_abOddBipyramid]
  push_cast
  exact abOddBipyramid_ratio_eq_half_sub r

/-- **Remark 4.2 (`\label{rem:odd}` — minimization at $r = 2$)**: for every `r ≥ 2`, the
induced-forest density of $X(B_r, Q_r)$ is at least `15 / 31`. -/
theorem fifteen_div_thirtyOne_le_abSelectedEdgeSub_abOddBipyramid_ratio {r : ℕ} (hr : 2 ≤ r) :
    (15 : ℝ) / 31 ≤
      ((abSelectedEdgeSub (abOddBipyramid r) (abOddBipyramidMatching r)).inducedForestNum : ℝ) /
        (Nat.card (AbSelectedEdgeSubVert (abOddBipyramid r) (abOddBipyramidMatching r)) : ℝ) := by
  rw [inducedForestNum_abSelectedEdgeSub_abOddBipyramid hr,
    natCard_abSelectedEdgeSubVert_abOddBipyramid]
  push_cast
  exact fifteen_div_thirtyOne_le_abOddBipyramid_ratio hr

/-- **Lemma 4.1 (`\label{lem:bipyramid}` — penalized forest number $\beta(B, Q) = 3$)**: the
pentagonal bipyramid `abPentagonalBipyramid` with decorated rim matching `abBipyramidDecorated`
satisfies `abPenalizedForestNum abPentagonalBipyramid abBipyramidDecorated = 3`. -/
@[simp, grind =]
theorem abPenalizedForestNum_abPentagonalBipyramid :
    abPenalizedForestNum abPentagonalBipyramid abBipyramidDecorated = 3 := by
  rw [← abOddBipyramid_two_eq, ← abOddBipyramidMatching_two]
  exact abPenalizedForestNum_abOddBipyramid (le_refl 2)

/-- **Eq. `\eqref{eq:H}` — vertex count**: the substituted pentagonal bipyramid
$H = X(B, Q)$ has `31` vertices. -/
theorem natCard_abSelectedEdgeSubVert_abPentagonalBipyramid :
    Nat.card (AbSelectedEdgeSubVert abPentagonalBipyramid abBipyramidDecorated) = 31 := by
  rw [natCard_abSelectedEdgeSubVert abBipyramidDecorated_subset_edgeSet, Nat.card_fin,
    ncard_abBipyramidDecorated]

/-- **Eq. `\eqref{eq:H}` — edge count**: the substituted pentagonal bipyramid
$H = X(B, Q)$ has `85` edges. -/
theorem ncard_edgeSet_abSelectedEdgeSub_abPentagonalBipyramid :
    (abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated).edgeSet.ncard = 85 := by
  rw [ncard_edgeSet_abSelectedEdgeSub abBipyramidDecorated_subset_edgeSet,
    ncard_edgeSet_abPentagonalBipyramid, ncard_abBipyramidDecorated]

/-- **Eq. `\eqref{eq:H}` — induced-forest number**: the substituted pentagonal bipyramid
$H = X(B, Q)$ has induced-forest number `15`. -/
theorem inducedForestNum_abSelectedEdgeSub_abPentagonalBipyramid :
    (abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated).inducedForestNum = 15 := by
  rw [inducedForestNum_abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated_subset_edgeSet,
    ncard_abBipyramidDecorated, abPenalizedForestNum_abPentagonalBipyramid]

/-- **Planarity of $H = X(B, Q)$**: the `31`-vertex substituted pentagonal bipyramid is
topologically planar. -/
theorem isTopologicallyPlanar_abSelectedEdgeSub_abPentagonalBipyramid :
    (abSelectedEdgeSub abPentagonalBipyramid abBipyramidDecorated).IsTopologicallyPlanar :=
  isTopologicallyPlanar_abSelectedEdgeSub isTopologicallyPlanar_abPentagonalBipyramid
  abBipyramidDecorated

end Papers.arxiv_2608_17350
