module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Hibi, Selvi Kara, Dalena Vien,
   "Pseudo-Gorenstein$^{*}$ Graphs", arXiv:2603.08502 (v1), https://arxiv.org/abs/2603.08502v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2603_08502.Defs
public import Papers.arxiv_2603_08502.Preliminaries
public import Papers.arxiv_2603_08502.CyclesAndPaths

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Suspensions over Vertex Covers and Pseudo-Gorenstein$^{*}$ Graphs

This module formalizes Section 5 (`Suspension over vertex covers`) of Takayuki Hibi, Selvi Kara,
and Dalena Vien, *"Pseudo-Gorenstein$^{*}$ Graphs"* (`arXiv:2603.08502v1`), proved under standard
Lean axioms.

Given a simple graph $G = (V(G), E(G))$ and a vertex subset $C \subseteq V(G)$, the
$C$-suspension $G(C)$ (defined in `Defs.lean`) adjoins a new apex vertex adjacent precisely to
the vertices in $C$; when $C = V(G)$, this is the full suspension (cone) $\widehat{G}$. We
establish:
1. Isomorphism invariance of $G(C)$, vertex-deletion and closed-neighborhood deletion isomorphisms
   $G(C) - z \simeq G$ and $G(C) - N[z] \simeq G \setminus C$, the independence polynomial
   recursion $P_{G(C)}(x) = P_G(x) + x \, P_{G \setminus C}(x)$, and
   $\alpha(G(C)) = \max(\alpha(G), 1 + \alpha(G \setminus C))$, together with multiplicative
   independence-polynomial identities for disjoint sums and indexed disjoint unions.
2. Preservation of the pseudo-Gorenstein$^{*}$ property under $C$-suspension over a vertex cover
   $C$ whenever $\alpha(G) \ge 2$ and $1 \le |V(G) \setminus C| \le \alpha(G) - 1$, via the
   exact $h$-polynomial identity
   $$h_{G(C)}(t) = h_G(t) + t (1 - t)^{\alpha(G) - |V(G) \setminus C| - 1}.$$
3. Failure of preservation at both extreme vertex covers $|V(G) \setminus C| = 0$ (full
   suspension, witnessed by $\widehat{C_5}$ with $\mathfrak{a}(\widehat{C_5}) < 0$) and
   $|V(G) \setminus C| = \alpha(G)$ (where $\alpha(G(C)) = \alpha(G) + 1$,
   $h_{G(C)}(t) = (1 - t) h_G(t) + t$, and $h_{\alpha(G)+1}(G(C)) = -1$).
4. Complete classifications of pseudo-Gorenstein$^{*}$ full suspensions of cycles and paths:
   $\widehat{C_n}$ ($n \ge 3$) is pseudo-Gorenstein$^{*}$ if and only if $n \equiv 0 \pmod{12}$,
   and $\widehat{P_n}$ ($n \ge 1$) is pseudo-Gorenstein$^{*}$ if and only if
   $n \equiv 1, 10 \pmod{12}$.

## Main declarations

- **Suspension isomorphism invariance**: `vertexSuspensionIsoOfIso`.
- **Deletion isomorphisms and independence polynomial calculus**:
  `deleteVertex_vertexSuspension_none_iso`, `deleteClosedNeighbor_vertexSuspension_none_iso`,
  `independencePolynomial_vertexSuspension`, `eval_neg_one_independencePolynomial_vertexSuspension`,
  `indepNum_vertexSuspension`, `independencePolynomial_bot`, `independencePolynomial_top`,
  `independencePolynomial_top_fin_two`, `independencePolynomial_sum`,
  `independencePolynomial_disjointUnion`, `independencePolynomial_edges_add_isolated`,
  `indepNum_edges_add_isolated`.
- **Non-extreme vertex-cover suspensions**: `indepNum_vertexSuspension_of_isVertexCover`,
  `graphHPoly_vertexSuspension_of_isVertexCover`, `isPseudoGorensteinStar_vertexSuspension_iff`.
- **Extreme vertex-cover cases**: `independencePolynomial_fullSuspension`,
  `eval_neg_one_independencePolynomial_fullSuspension`, `indepNum_fullSuspension`,
  `aInvariant_fullSuspension_cycleGraph_five_lt_zero`,
  `not_isPseudoGorensteinStar_fullSuspension_cycleGraph_five`,
  `indepNum_vertexSuspension_of_card_compl_eq`, `graphHPoly_vertexSuspension_of_card_compl_eq`,
  `not_isPseudoGorensteinStar_vertexSuspension_of_card_compl_eq`,
  `hCoeff_vertexSuspension_of_card_compl_eq`,
  `leadingCoeff_graphHPoly_vertexSuspension_of_card_compl_eq`.
- **Full suspensions of cycles and paths and witnesses**:
  `isPseudoGorensteinStar_fullSuspension_cycleGraph_iff`,
  `isPseudoGorensteinStar_fullSuspension_pathGraph_iff`,
  `isPseudoGorensteinStar_fullSuspension_cycleGraph_twelve`,
  `not_isPseudoGorensteinStar_fullSuspension_cycleGraph_six`,
  `isPseudoGorensteinStar_fullSuspension_pathGraph_ten`,
  `isPseudoGorensteinStar_vertexSuspension_cycleGraph_five_nonExtreme`,
  `not_isPseudoGorensteinStar_vertexSuspension_cycleGraph_five_maxCompl`.

## Source correspondence

Corresponds to Section 5 (`Suspension over vertex covers`, lines 664–863) of
`main_paper1.tex`:
- Suspension definition (lines 671–678): `vertexSuspension` & `fullSuspension` (`Defs.lean`),
  `vertexSuspensionIsoOfIso`.
- `\label{rem:C-suspension}`: `deleteVertex_vertexSuspension_none_iso`,
  `deleteClosedNeighbor_vertexSuspension_none_iso`, `independencePolynomial_vertexSuspension`,
  `eval_neg_one_independencePolynomial_vertexSuspension`, `indepNum_vertexSuspension`.
- `\label{thm:co-suspension-preserves-PG-general}`: `indepNum_vertexSuspension_of_isVertexCover`,
  `graphHPoly_vertexSuspension_of_isVertexCover`, `isPseudoGorensteinStar_vertexSuspension_iff`.
- `\label{rem:susp_ver_cover_extreme_cases}`: `independencePolynomial_fullSuspension`,
  `eval_neg_one_independencePolynomial_fullSuspension`, `indepNum_fullSuspension`,
  `aInvariant_fullSuspension_cycleGraph_five_lt_zero`,
  `not_isPseudoGorensteinStar_fullSuspension_cycleGraph_five`,
  `indepNum_vertexSuspension_of_card_compl_eq`, `graphHPoly_vertexSuspension_of_card_compl_eq`,
  `not_isPseudoGorensteinStar_vertexSuspension_of_card_compl_eq`,
  `hCoeff_vertexSuspension_of_card_compl_eq`.
- `\label{thm:PGstar-full-susp-path-cycle}`:
  `isPseudoGorensteinStar_fullSuspension_cycleGraph_iff`,
  `isPseudoGorensteinStar_fullSuspension_pathGraph_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_08502

/-! ### 1. Isomorphism Invariance of $C$-Suspensions -/

section SuspensionIso

/-- A graph isomorphism `e : G ≃g H` induces a graph isomorphism
`vertexSuspension G C ≃g vertexSuspension H (e '' C)`. -/
@[expose] def vertexSuspensionIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : Set V) :
    vertexSuspension G C ≃g vertexSuspension H (e '' C) where
  toEquiv := Equiv.optionCongr e.toEquiv
  map_rel_iff' := by
    intro u v
    rcases u with _ | u <;> rcases v with _ | v
    · simp
    · simp [e.injective.mem_set_image]
    · simp [e.injective.mem_set_image]
    · simp [e.map_adj_iff]

/-- Evaluation of `vertexSuspensionIsoOfIso e C` at `none`. -/
@[simp]
lemma vertexSuspensionIsoOfIso_apply_none {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (C : Set V) :
    vertexSuspensionIsoOfIso e C none = none := rfl

/-- Evaluation of `vertexSuspensionIsoOfIso e C` at `some v`. -/
@[simp]
lemma vertexSuspensionIsoOfIso_apply_some {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (C : Set V) (v : V) :
    vertexSuspensionIsoOfIso e C (some v) = some (e v) := rfl

/-- Evaluation of `(vertexSuspensionIsoOfIso e C).symm` at `none`. -/
@[simp]
lemma vertexSuspensionIsoOfIso_symm_apply_none {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (C : Set V) :
    (vertexSuspensionIsoOfIso e C).symm none = none := rfl

/-- Evaluation of `(vertexSuspensionIsoOfIso e C).symm` at `some w`. -/
@[simp]
lemma vertexSuspensionIsoOfIso_symm_apply_some {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (C : Set V) (w : W) :
    (vertexSuspensionIsoOfIso e C).symm (some w) = some (e.symm w) := rfl

end SuspensionIso

/-! ### 2. Deletion Isomorphisms and Independence Polynomial Calculus -/

section SuspensionCalculus

/-- Deleting the suspension vertex `none` from `vertexSuspension G C` recovers `G`. -/
@[expose] def deleteVertex_vertexSuspension_none_iso {V : Type*} (G : SimpleGraph V) (C : Set V) :
    (vertexSuspension G C).deleteVertex none ≃g G where
  toFun w := Option.casesOn w.1 (fun h ↦ (h rfl).elim) (fun v _ ↦ v) w.2
  invFun v := ⟨some v, Option.some_ne_none v⟩
  left_inv := by
    rintro ⟨_ | v, h⟩
    · exact (h rfl).elim
    · rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨_ | u, hu⟩ ⟨_ | v, hv⟩
    · exact (hu rfl).elim
    · exact (hu rfl).elim
    · exact (hv rfl).elim
    · rw [SimpleGraph.deleteVertex_adj, vertexSuspension_adj_some_some]
      rfl

/-- Forward map of `deleteVertex_vertexSuspension_none_iso` extracts the underlying `V` vertex. -/
@[simp]
lemma deleteVertex_vertexSuspension_none_iso_apply {V : Type*} (G : SimpleGraph V) (C : Set V)
    (v : V) (hv : (some v : Option V) ≠ none) :
    deleteVertex_vertexSuspension_none_iso G C ⟨some v, hv⟩ = v := rfl

/-- Inverse map of `deleteVertex_vertexSuspension_none_iso` embeds `v : V` as `some v`. -/
@[simp]
lemma deleteVertex_vertexSuspension_none_iso_symm_apply {V : Type*} (G : SimpleGraph V)
    (C : Set V) (v : V) :
    ((deleteVertex_vertexSuspension_none_iso G C).symm v).1 = some v := rfl

/-- Deleting the closed neighborhood of `none` from `vertexSuspension G C` yields the induced
subgraph `G.induce Cᶜ`. -/
@[expose] def deleteClosedNeighbor_vertexSuspension_none_iso {V : Type*} (G : SimpleGraph V)
    (C : Set V) :
    (vertexSuspension G C).deleteClosedNeighborhood none ≃g G.induce Cᶜ where
  toFun w := Option.casesOn w.1
    (fun h ↦ ((SimpleGraph.mem_closedNeighborSet _ none none).not.mp h (Or.inl rfl)).elim)
    (fun v h ↦ ⟨v, fun hvC ↦
      h ((SimpleGraph.mem_closedNeighborSet _ none (some v)).mpr (Or.inr hvC))⟩)
    w.2
  invFun v := ⟨some v.1, fun h ↦ by
    rw [SimpleGraph.mem_closedNeighborSet] at h
    rcases h with h | h
    · cases h
    · exact v.2 h⟩
  left_inv := by
    rintro ⟨_ | v, h⟩
    · exact ((SimpleGraph.mem_closedNeighborSet _ none none).not.mp h (Or.inl rfl)).elim
    · rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨_ | u, hu⟩ ⟨_ | v, hv⟩
    · exact ((SimpleGraph.mem_closedNeighborSet _ none none).not.mp hu (Or.inl rfl)).elim
    · exact ((SimpleGraph.mem_closedNeighborSet _ none none).not.mp hu (Or.inl rfl)).elim
    · exact ((SimpleGraph.mem_closedNeighborSet _ none none).not.mp hv (Or.inl rfl)).elim
    · rw [SimpleGraph.deleteClosedNeighborhood_adj, vertexSuspension_adj_some_some,
        SimpleGraph.induce_adj]
      rfl

/-- Forward map of `deleteClosedNeighbor_vertexSuspension_none_iso` projects `some v` to `v`. -/
@[simp]
lemma deleteClosedNeighbor_vertexSuspension_none_iso_apply {V : Type*} (G : SimpleGraph V)
    (C : Set V) (v : V)
    (hv : (some v : Option V) ∉ (vertexSuspension G C).closedNeighborSet none) :
    (deleteClosedNeighbor_vertexSuspension_none_iso G C ⟨some v, hv⟩).1 = v := rfl

/-- Inverse map of `deleteClosedNeighbor_vertexSuspension_none_iso` lifts `v : Cᶜ` to `some v.1`. -/
@[simp]
lemma deleteClosedNeighbor_vertexSuspension_none_iso_symm_apply {V : Type*} (G : SimpleGraph V)
    (C : Set V) (v : (Cᶜ : Set V)) :
    ((deleteClosedNeighbor_vertexSuspension_none_iso G C).symm v).1 = some v.1 := rfl

/-- Independence polynomial of a $C$-suspension:
$$P_{G(C)}(x) = P_G(x) + x \, P_{G \setminus C}(x).$$ -/
theorem independencePolynomial_vertexSuspension {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) [Fintype (Cᶜ : Set V)] :
    (vertexSuspension G C).independencePolynomial =
      G.independencePolynomial + Polynomial.X * (G.induce Cᶜ).independencePolynomial := by
  classical
  rw [PaperLib.SimpleGraph.independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood
      (vertexSuspension G C) none,
    (deleteVertex_vertexSuspension_none_iso G C).independencePolynomial_eq,
    (deleteClosedNeighbor_vertexSuspension_none_iso G C).independencePolynomial_eq]

/-- Evaluation at $x = -1$ of the independence polynomial of a $C$-suspension:
$$P_{G(C)}(-1) = P_G(-1) - P_{G \setminus C}(-1).$$ -/
theorem eval_neg_one_independencePolynomial_vertexSuspension {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) [Fintype (Cᶜ : Set V)] :
    (vertexSuspension G C).independencePolynomial.eval (-1) =
      G.independencePolynomial.eval (-1) - (G.induce Cᶜ).independencePolynomial.eval (-1) := by
  rw [independencePolynomial_vertexSuspension, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X]
  ring

/-- Independence number of a $C$-suspension:
$$\alpha(G(C)) = \max(\alpha(G), 1 + \alpha(G \setminus C)).$$ -/
theorem indepNum_vertexSuspension {V : Type*} [Finite V] (G : SimpleGraph V) (C : Set V) :
    (vertexSuspension G C).indepNum = max G.indepNum (1 + (G.induce Cᶜ).indepNum) := by
  rw [indepNum_eq_max_deleteVertex_succ_deleteClosedNeighbor (vertexSuspension G C) none,
    SimpleGraph.indepNum_eq_of_iso (deleteVertex_vertexSuspension_none_iso G C),
    SimpleGraph.indepNum_eq_of_iso (deleteClosedNeighbor_vertexSuspension_none_iso G C)]

/-- The independence polynomial of an edgeless graph on `V` is $(1 + x)^{|V|}$. -/
theorem independencePolynomial_bot (V : Type*) [Fintype V] :
    (⊥ : SimpleGraph V).independencePolynomial = (1 + Polynomial.X) ^ Fintype.card V := by
  classical
  have hind : (⊥ : SimpleGraph V).indepFinsets = Finset.univ := by
    ext I
    rw [SimpleGraph.mem_indepFinsets, SimpleGraph.isIndepSet_iff]
    simp [Set.Pairwise]
  rw [SimpleGraph.independencePolynomial_def, hind]
  have hprod := (Finset.prod_one_add (Finset.univ : Finset V)
    (f := fun _ ↦ (Polynomial.X : Polynomial ℤ))).symm
  simpa [Finset.prod_const, Finset.card_univ, Finset.powerset_univ] using hprod

/-- The independence polynomial of a complete graph `⊤` on `V` is $1 + |V| x$. -/
theorem independencePolynomial_top (V : Type*) [Fintype V] :
    (⊤ : SimpleGraph V).independencePolynomial =
      1 + Polynomial.C (Fintype.card V : ℤ) * Polynomial.X := by
  classical
  have hmem : ∀ I : Finset V,
      I ∈ (⊤ : SimpleGraph V).indepFinsets ↔ I = ∅ ∨ ∃ v : V, I = {v} := by
    intro I
    rw [SimpleGraph.mem_indepFinsets, SimpleGraph.isIndepSet_iff]
    constructor
    · intro hI
      rcases I.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨v, Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw ↦ ?_⟩⟩
        by_contra hne
        exact hI hw hv hne hne
    · rintro (rfl | ⟨v, rfl⟩)
      · intro _ h
        simp at h
      · intro a ha b hb hab _
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact hab (ha.trans hb.symm)
  have hind : (⊤ : SimpleGraph V).indepFinsets =
      insert (∅ : Finset V)
        ((Finset.univ : Finset V).image fun v : V ↦ ({v} : Finset V)) := by
    ext I
    rw [hmem, Finset.mem_insert, Finset.mem_image]
    simp [eq_comm]
  have hnot : (∅ : Finset V) ∉
      (Finset.univ : Finset V).image fun v : V ↦ ({v} : Finset V) := by
    simp
  rw [SimpleGraph.independencePolynomial_def, hind, Finset.sum_insert hnot, Finset.card_empty,
    pow_zero, Finset.sum_image fun a _ b _ h ↦
      Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self a)]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The independence polynomial of the single-edge graph $K_2$ on `Fin 2` is $1 + 2x$. -/
theorem independencePolynomial_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).independencePolynomial = 1 + 2 * Polynomial.X := by
  rw [independencePolynomial_top]
  simp

/-- The independence polynomial is multiplicative over binary disjoint sums:
$$P_{G \oplus H}(x) = P_G(x) \, P_H(x).$$ -/
theorem independencePolynomial_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).independencePolynomial =
      G.independencePolynomial * H.independencePolynomial :=
  PaperLib.SimpleGraph.independencePolynomial_sum G H

/-- The independence polynomial is multiplicative over finite indexed disjoint unions:
$$P_{\bigsqcup_i G_i}(x) = \prod_i P_{G_i}(x).$$ -/
theorem independencePolynomial_disjointUnion {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (SimpleGraph.disjointUnion G).independencePolynomial =
      ∏ i : ι, (G i).independencePolynomial := by
  classical
  simp only [SimpleGraph.independencePolynomial_def]
  have hprod :
      ∏ i : ι, ∑ I ∈ (G i).indepFinsets, (Polynomial.X : Polynomial ℤ) ^ I.card =
        ∑ x ∈ Fintype.piFinset fun i : ι ↦ (G i).indepFinsets,
          ∏ i : ι, (Polynomial.X : Polynomial ℤ) ^ (x i).card :=
    Finset.prod_univ_sum _ _
  calc
    ∑ I ∈ (SimpleGraph.disjointUnion G).indepFinsets, (Polynomial.X : Polynomial ℤ) ^ I.card
        = ∑ x ∈ Fintype.piFinset fun i : ι ↦ (G i).indepFinsets,
            ∏ i : ι, (Polynomial.X : Polynomial ℤ) ^ (x i).card := ?_
    _ = ∏ i : ι, ∑ I ∈ (G i).indepFinsets, (Polynomial.X : Polynomial ℤ) ^ I.card := hprod.symm
  refine (Finset.sum_bij
    (s := Fintype.piFinset fun i : ι ↦ (G i).indepFinsets)
    (t := (SimpleGraph.disjointUnion G).indepFinsets)
    (fun x _ ↦ Finset.univ.sigma x) ?_ ?_ ?_ ?_).symm
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    rw [SimpleGraph.mem_indepFinsets]
    rintro ⟨i, u⟩ hu ⟨j, v⟩ hv huv hadj
    obtain ⟨hij, hadj'⟩ := (SimpleGraph.disjointUnion_adj G ⟨i, u⟩ ⟨j, v⟩).mp hadj
    dsimp only at hij hadj'
    subst hij
    have hxi := (SimpleGraph.mem_indepFinsets (G i) (x i)).mp (hx i)
    exact hxi (Finset.mem_sigma.mp hu).2 (Finset.mem_sigma.mp hv).2
      (fun h ↦ huv (congrArg (Sigma.mk i) h)) hadj'
  · intro x₁ _ x₂ _ h
    ext i w
    have hw := Finset.ext_iff.mp h ⟨i, w⟩
    simpa only [Finset.mem_sigma, Finset.mem_univ, true_and] using hw
  · intro S hS
    rw [SimpleGraph.mem_indepFinsets] at hS
    let fiber : ∀ i : ι, Finset (W i) := fun i ↦
      S.preimage (Sigma.mk i) (fun _ _ _ _ h ↦ by cases h; rfl)
    refine ⟨fiber, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [SimpleGraph.mem_indepFinsets]
      intro u hu v hv huv hadj
      exact hS (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv)
        (fun h ↦ huv (by cases h; rfl)) ((SimpleGraph.disjointUnion_adj_mk_mk G i u v).mpr hadj)
    · ext ⟨i, w⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, fiber]
      exact Finset.mem_preimage
  · intro x _
    rw [Finset.card_sigma,
      Finset.prod_pow_eq_pow_sum (s := Finset.univ) (f := fun i ↦ (x i).card)
        (a := (Polynomial.X : Polynomial ℤ))]

/-- Independence polynomial of $l$ disjoint edges plus $e$ isolated vertices:
$$P_{l K_2 \sqcup e K_1}(x) = (1 + x)^e (1 + 2x)^l.$$ -/
theorem independencePolynomial_edges_add_isolated (l e : ℕ) :
    ((SimpleGraph.disjointUnion (fun _ : Fin l ↦ (⊤ : SimpleGraph (Fin 2)))) ⊕g
        (⊥ : SimpleGraph (Fin e))).independencePolynomial =
      (1 + Polynomial.X) ^ e * (1 + 2 * Polynomial.X) ^ l := by
  rw [independencePolynomial_sum, independencePolynomial_disjointUnion,
    independencePolynomial_top_fin_two, independencePolynomial_bot,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- Independence number of $l$ disjoint edges plus $e$ isolated vertices:
$$\alpha(l K_2 \sqcup e K_1) = l + e.$$ -/
theorem indepNum_edges_add_isolated (l e : ℕ) :
    ((SimpleGraph.disjointUnion (fun _ : Fin l ↦ (⊤ : SimpleGraph (Fin 2)))) ⊕g
        (⊥ : SimpleGraph (Fin e))).indepNum = l + e := by
  rw [SimpleGraph.indepNum_sum_eq_add, SimpleGraph.indepNum_disjointUnion,
    SimpleGraph.indepNum_top_of_nonempty, SimpleGraph.indepNum_bot, Nat.card_fin,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

end SuspensionCalculus

/-! ### 3. Suspensions over Non-Extreme Vertex Covers -/

section VertexCoverPreservation

private lemma one_le_indepNum_of_nonempty {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.indepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hind : G.IsIndepSet (({v} : Finset V) : Set V) := by
    simp [SimpleGraph.IsIndepSet]
  simpa using hind.card_le_indepNum

private lemma nonempty_of_two_le_indepNum {V : Type*} (G : SimpleGraph V)
    (hα : 2 ≤ G.indepNum) : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 := SimpleGraph.indepNum_of_isEmpty G
  omega

private lemma induce_compl_eq_bot_of_isVertexCover {V : Type*} (G : SimpleGraph V)
    (C : Set V) (hC : G.IsVertexCover C) : G.induce Cᶜ = ⊥ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
  intro hadj
  rcases hC hadj with huC | hvC
  · exact hu huC
  · exact hv hvC

private lemma card_subtype_compl_finset {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset V) [Fintype ((C : Set V)ᶜ : Set V)] :
    Fintype.card ((C : Set V)ᶜ : Set V) = (Finset.univ \ C).card := by
  rw [← Fintype.card_coe (Finset.univ \ C)]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma indepNum_induce_compl_of_isVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) (hC : G.IsVertexCover (C : Set V)) :
    (G.induce (C : Set V)ᶜ).indepNum = (Finset.univ \ C).card := by
  classical
  rw [induce_compl_eq_bot_of_isVertexCover G (C : Set V) hC, SimpleGraph.indepNum_bot,
    Nat.card_eq_fintype_card, card_subtype_compl_finset C]

private lemma independencePolynomial_induce_compl_of_isVertexCover {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (C : Finset V) (hC : G.IsVertexCover (C : Set V))
    [Fintype ((C : Set V)ᶜ : Set V)] :
    (G.induce (C : Set V)ᶜ).independencePolynomial =
      (1 + Polynomial.X) ^ (Finset.univ \ C).card := by
  rw [induce_compl_eq_bot_of_isVertexCover G (C : Set V) hC, independencePolynomial_bot,
    card_subtype_compl_finset C]

private noncomputable def suspHomogPoly (d : ℕ) (p u v : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (p.coeff j) * u ^ j * v ^ (d - j)

private lemma suspHomogPoly_independencePolynomial {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    suspHomogPoly G.indepNum G.independencePolynomial Polynomial.X (1 - Polynomial.X) =
      graphHPoly G := by
  simp only [suspHomogPoly, PaperLib.SimpleGraph.coeff_independencePolynomial, graphHPoly_def]

private lemma suspHomogPoly_add (d : ℕ) (p q u v : Polynomial ℤ) :
    suspHomogPoly d (p + q) u v = suspHomogPoly d p u v + suspHomogPoly d q u v := by
  simp only [suspHomogPoly, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

private lemma suspHomogPoly_mul {d₁ d₂ : ℕ} {p q : Polynomial ℤ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) (u v : Polynomial ℤ) :
    suspHomogPoly (d₁ + d₂) (p * q) u v =
      suspHomogPoly d₁ p u v * suspHomogPoly d₂ q u v := by
  rw [suspHomogPoly, suspHomogPoly, suspHomogPoly, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ x ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1),
      x.1 + x.2 ∈ Finset.range (d₁ + d₂ + 1) := fun x hx ↦ by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx; rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ ↦ x.1 + x.2) hmaps]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Polynomial.coeff_mul]
  have hsub : (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun x ↦ x.1 + x.2 = s) ⊆
      Finset.antidiagonal s := fun _ hx ↦ Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2
  have hzero : ∀ x ∈ Finset.antidiagonal s,
      x ∉ (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun x ↦ x.1 + x.2 = s) →
      p.coeff x.1 * q.coeff x.2 = 0 := fun x hx hnot ↦ by
    have hsum : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hnot
    by_cases h1 : x.1 < d₁ + 1
    · by_cases h2 : x.2 < d₂ + 1
      · exact (hnot ⟨h1, h2⟩ hsum).elim
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega), zero_mul]
  rw [(Finset.sum_subset hsub hzero).symm, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hmem, hsum⟩ := Finset.mem_filter.mp hx
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
  rw [map_mul, ← show (d₁ - x.1) + (d₂ - x.2) = d₁ + d₂ - s by omega, ← hsum]
  simp only [pow_add]; ring

private lemma natDegree_one_add_X_pow (k : ℕ) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ k).natDegree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 + Polynomial.X : Polynomial ℤ) ≠ 0 := by
      rw [add_comm]; exact Polynomial.X_add_C_ne_zero 1
    rw [pow_succ, Polynomial.natDegree_mul (pow_ne_zero k h1) h1, ih,
      show (1 + Polynomial.X : Polynomial ℤ).natDegree = 1 by compute_degree!]

private lemma suspHomogPoly_one_add_X_pow (k : ℕ) (u v : Polynomial ℤ) :
    suspHomogPoly k ((1 + Polynomial.X) ^ k) u v = (u + v) ^ k := by
  induction k with
  | zero => simp [suspHomogPoly]
  | succ k ih =>
    rw [pow_succ, suspHomogPoly_mul (natDegree_one_add_X_pow k).le
      (show (1 + Polynomial.X : Polynomial ℤ).natDegree ≤ 1 by compute_degree!), ih, pow_succ]
    congr 1; rw [suspHomogPoly, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Polynomial.coeff_one, add_comm]

private lemma suspHomogPoly_one (k : ℕ) (u v : Polynomial ℤ) :
    suspHomogPoly k (1 : Polynomial ℤ) u v = v ^ k := by
  rw [suspHomogPoly, Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (fun j _ ↦ by simp [Polynomial.coeff_one]), zero_add]
  simp

private lemma suspHomogPoly_X_mul_one_add_X_pow (s k : ℕ) :
    suspHomogPoly (1 + s + k) (Polynomial.X * (1 + Polynomial.X) ^ s)
      Polynomial.X (1 - Polynomial.X) =
    Polynomial.X * (1 - Polynomial.X) ^ k := by
  have hdegX : (Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by compute_degree!
  have hdegPow : ((1 + Polynomial.X : Polynomial ℤ) ^ s).natDegree ≤ s :=
    (natDegree_one_add_X_pow s).le
  have hdegMul : (Polynomial.X * (1 + Polynomial.X : Polynomial ℤ) ^ s).natDegree ≤ 1 + s :=
    (Polynomial.natDegree_mul_le).trans (add_le_add hdegX hdegPow)
  rw [show Polynomial.X * (1 + Polynomial.X : Polynomial ℤ) ^ s =
      (Polynomial.X * (1 + Polynomial.X : Polynomial ℤ) ^ s) * 1 from (mul_one _).symm,
    suspHomogPoly_mul hdegMul (by simp : (1 : Polynomial ℤ).natDegree ≤ k),
    suspHomogPoly_mul hdegX hdegPow, suspHomogPoly_one_add_X_pow, suspHomogPoly_one]
  have h1X : suspHomogPoly 1 Polynomial.X Polynomial.X (1 - Polynomial.X) = Polynomial.X := by
    rw [suspHomogPoly, Finset.sum_range_succ, Finset.sum_range_one]; simp [Polynomial.coeff_X]
  rw [h1X, show (Polynomial.X + (1 - Polynomial.X) : Polynomial ℤ) = 1 by ring, one_pow, mul_one]

private lemma natDegree_independencePolynomial_le_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) : G.independencePolynomial.natDegree ≤ G.indepNum :=
  (PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum G).le

/-- For a nonempty finite graph `G` and a vertex cover `C` with
$|V(G) \setminus C| \le \alpha(G) - 1$, the $C$-suspension $G(C)$ has independence number
$\alpha(G(C)) = \alpha(G)$. -/
theorem indepNum_vertexSuspension_of_isVertexCover {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) (C : Finset V)
    (hC : G.IsVertexCover (C : Set V)) (hS : (Finset.univ \ C).card ≤ G.indepNum - 1) :
    (vertexSuspension G (C : Set V)).indepNum = G.indepNum := by
  rw [indepNum_vertexSuspension, indepNum_induce_compl_of_isVertexCover G C hC]
  have hα : 1 ≤ G.indepNum := one_le_indepNum_of_nonempty G
  exact max_eq_left (by omega)

/-- For a finite graph `G` with $\alpha(G) \ge 2$ and a vertex cover `C` satisfying
$|V(G) \setminus C| \le \alpha(G) - 1$, the $h$-polynomial of $G(C)$ is
$$h_{G(C)}(t) = h_G(t) + t (1 - t)^{\alpha(G) - |V(G) \setminus C| - 1}.$$ -/
theorem graphHPoly_vertexSuspension_of_isVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hα : 2 ≤ G.indepNum) (C : Finset V)
    (hC : G.IsVertexCover (C : Set V))
    (hS2 : (Finset.univ \ C).card ≤ G.indepNum - 1) :
    graphHPoly (vertexSuspension G (C : Set V)) =
      graphHPoly G +
        Polynomial.X * (1 - Polynomial.X) ^ (G.indepNum - (Finset.univ \ C).card - 1) := by
  have hne : Nonempty V := nonempty_of_two_le_indepNum G hα
  have hindep : (vertexSuspension G (C : Set V)).indepNum = G.indepNum :=
    indepNum_vertexSuspension_of_isVertexCover G C hC hS2
  rw [← suspHomogPoly_independencePolynomial, hindep, independencePolynomial_vertexSuspension,
    independencePolynomial_induce_compl_of_isVertexCover G C hC, suspHomogPoly_add,
    suspHomogPoly_independencePolynomial]
  have hexp : 1 + (Finset.univ \ C).card + (G.indepNum - (Finset.univ \ C).card - 1) =
      G.indepNum := by omega
  conv_lhs =>
    rhs
    rw [← hexp, suspHomogPoly_X_mul_one_add_X_pow]

/-- When $\alpha(G) \ge 2$ and $C$ is a vertex cover of $G$ satisfying
$1 \le |V(G) \setminus C| \le \alpha(G) - 1$, the $C$-suspension $G(C)$ is pseudo-Gorenstein$^{*}$
if and only if $G$ is pseudo-Gorenstein$^{*}$. -/
theorem isPseudoGorensteinStar_vertexSuspension_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hα : 2 ≤ G.indepNum) (C : Finset V)
    (hC : G.IsVertexCover (C : Set V)) (hS1 : 1 ≤ (Finset.univ \ C).card)
    (hS2 : (Finset.univ \ C).card ≤ G.indepNum - 1) :
    IsPseudoGorensteinStar (vertexSuspension G (C : Set V)) ↔ IsPseudoGorensteinStar G := by
  have hne : Nonempty V := nonempty_of_two_le_indepNum G hα
  have hindep : (vertexSuspension G (C : Set V)).indepNum = G.indepNum :=
    indepNum_vertexSuspension_of_isVertexCover G C hC hS2
  rw [isPseudoGorensteinStar_iff, isPseudoGorensteinStar_iff, hindep,
    eval_neg_one_independencePolynomial_vertexSuspension,
    independencePolynomial_induce_compl_of_isVertexCover G C hC,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  have hzero : ((1 + (-1 : ℤ)) ^ (Finset.univ \ C).card) = 0 := by
    rw [add_neg_cancel, zero_pow (by omega)]
  rw [hzero, sub_zero]

end VertexCoverPreservation

/-! ### 4. Extreme Vertex-Cover Cases ($|S| = 0$ and $|S| = \alpha(G)$) -/

section ExtremeCases

private lemma independencePolynomial_induce_univ_compl {V : Type*}
    (G : SimpleGraph V) [Fintype ((Set.univ : Set V)ᶜ : Set V)] :
    (G.induce (Set.univ : Set V)ᶜ).independencePolynomial = 1 := by
  have hemp : IsEmpty ((Set.univ : Set V)ᶜ : Set V) :=
    ⟨fun ⟨_, h⟩ ↦ h (Set.mem_univ _)⟩
  have hbot : G.induce (Set.univ : Set V)ᶜ = ⊥ := Subsingleton.elim _ _
  rw [hbot, independencePolynomial_bot, Fintype.card_eq_zero, pow_zero]

/-- The independence polynomial of the full suspension $\widehat{G}$ is
$P_{\widehat{G}}(x) = P_G(x) + x$. -/
theorem independencePolynomial_fullSuspension {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (fullSuspension G).independencePolynomial = G.independencePolynomial + Polynomial.X := by
  rw [fullSuspension_def, independencePolynomial_vertexSuspension,
    independencePolynomial_induce_univ_compl G, mul_one]

/-- Evaluating the independence polynomial of $\widehat{G}$ at $x = -1$ gives
$P_{\widehat{G}}(-1) = P_G(-1) - 1$. -/
theorem eval_neg_one_independencePolynomial_fullSuspension {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (fullSuspension G).independencePolynomial.eval (-1) =
      G.independencePolynomial.eval (-1) - 1 := by
  rw [independencePolynomial_fullSuspension, Polynomial.eval_add, Polynomial.eval_X]
  ring

/-- For every nonempty finite graph `G`, the full suspension $\widehat{G}$ satisfies
$\alpha(\widehat{G}) = \alpha(G)$. -/
theorem indepNum_fullSuspension {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (fullSuspension G).indepNum = G.indepNum := by
  rw [fullSuspension_def, indepNum_vertexSuspension]
  have hemp : IsEmpty ((Set.univ : Set V)ᶜ : Set V) :=
    ⟨fun ⟨_, h⟩ ↦ h (Set.mem_univ _)⟩
  rw [SimpleGraph.indepNum_of_isEmpty (G.induce (Set.univ : Set V)ᶜ), add_zero]
  exact max_eq_left (one_le_indepNum_of_nonempty G)

/-- Witness for the $|S| = 0$ extreme case: the full suspension $\widehat{C_5}$ of the
pseudo-Gorenstein$^{*}$ cycle $C_5$ satisfies $\mathfrak{a}(\widehat{C_5}) < 0$. -/
theorem aInvariant_fullSuspension_cycleGraph_five_lt_zero :
    aInvariant (fullSuspension (SimpleGraph.cycleGraph 5)) < 0 := by
  have hc5 : (SimpleGraph.cycleGraph 5).independencePolynomial.eval (-1) = 1 := by
    have h := (isPseudoGorensteinStar_iff (SimpleGraph.cycleGraph 5)).mp
      isPseudoGorensteinStar_cycleGraph_five
    rw [indepNum_cycleGraph (by decide)] at h
    simpa using h
  have heval :
      (fullSuspension (SimpleGraph.cycleGraph 5)).independencePolynomial.eval (-1) = 0 := by
    rw [eval_neg_one_independencePolynomial_fullSuspension, hc5, sub_self]
  have hne : aInvariant (fullSuspension (SimpleGraph.cycleGraph 5)) ≠ 0 := by
    rw [ne_eq, aInvariant_eq_zero_iff]
    exact not_not.mpr heval
  exact lt_of_le_of_ne (aInvariant_nonpos _) hne

/-- The full suspension $\widehat{C_5}$ is not pseudo-Gorenstein$^{*}$, showing that full
suspension does not preserve the pseudo-Gorenstein$^{*}$ property in general. -/
theorem not_isPseudoGorensteinStar_fullSuspension_cycleGraph_five :
    ¬ IsPseudoGorensteinStar (fullSuspension (SimpleGraph.cycleGraph 5)) := by
  rw [isPseudoGorensteinStar_def]
  intro ⟨_, ha⟩
  exact (ne_of_lt aInvariant_fullSuspension_cycleGraph_five_lt_zero) ha

/-- When $C$ is a vertex cover of $G$ with $|V(G) \setminus C| = \alpha(G)$, the $C$-suspension
$G(C)$ satisfies $\alpha(G(C)) = \alpha(G) + 1$. -/
theorem indepNum_vertexSuspension_of_card_compl_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) (hC : G.IsVertexCover (C : Set V))
    (hS : (Finset.univ \ C).card = G.indepNum) :
    (vertexSuspension G (C : Set V)).indepNum = G.indepNum + 1 := by
  rw [indepNum_vertexSuspension, indepNum_induce_compl_of_isVertexCover G C hC, hS]
  omega

/-- When $C$ is a vertex cover of $G$ with $|V(G) \setminus C| = \alpha(G)$, the $h$-polynomial
of $G(C)$ satisfies
$$h_{G(C)}(t) = (1 - t) h_G(t) + t.$$ -/
theorem graphHPoly_vertexSuspension_of_card_compl_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) (hC : G.IsVertexCover (C : Set V))
    (hS : (Finset.univ \ C).card = G.indepNum) :
    graphHPoly (vertexSuspension G (C : Set V)) =
      (1 - Polynomial.X) * graphHPoly G + Polynomial.X := by
  have hindep : (vertexSuspension G (C : Set V)).indepNum = 1 + G.indepNum := by
    rw [indepNum_vertexSuspension_of_card_compl_eq G C hC hS, add_comm]
  rw [← suspHomogPoly_independencePolynomial, hindep, independencePolynomial_vertexSuspension,
    independencePolynomial_induce_compl_of_isVertexCover G C hC, hS, suspHomogPoly_add]
  have hdegOne : (1 : Polynomial ℤ).natDegree ≤ 1 := by simp
  have hdegG : G.independencePolynomial.natDegree ≤ G.indepNum :=
    natDegree_independencePolynomial_le_indepNum G
  have hmul1 : G.independencePolynomial = 1 * G.independencePolynomial := (one_mul _).symm
  conv_lhs =>
    lhs
    rw [hmul1, suspHomogPoly_mul hdegOne hdegG, suspHomogPoly_one, pow_one,
      suspHomogPoly_independencePolynomial]
  have hexp : 1 + G.indepNum + 0 = 1 + G.indepNum := add_zero _
  conv_lhs =>
    rhs
    rw [← hexp, suspHomogPoly_X_mul_one_add_X_pow, pow_zero, mul_one]

/-- When $G$ is pseudo-Gorenstein$^{*}$ and $C$ is a vertex cover with
$|V(G) \setminus C| = \alpha(G)$, the $C$-suspension $G(C)$ is never pseudo-Gorenstein$^{*}$. -/
theorem not_isPseudoGorensteinStar_vertexSuspension_of_card_compl_eq {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (C : Finset V) (hC : G.IsVertexCover (C : Set V))
    (hS : (Finset.univ \ C).card = G.indepNum) (hPG : IsPseudoGorensteinStar G) :
    ¬ IsPseudoGorensteinStar (vertexSuspension G (C : Set V)) := by
  have hPG_eval : G.independencePolynomial.eval (-1) = (-1 : ℤ) ^ G.indepNum :=
    (isPseudoGorensteinStar_iff G).mp hPG
  rw [isPseudoGorensteinStar_iff, indepNum_vertexSuspension_of_card_compl_eq G C hC hS,
    eval_neg_one_independencePolynomial_vertexSuspension,
    independencePolynomial_induce_compl_of_isVertexCover G C hC, hS,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    hPG_eval, add_neg_cancel]
  cases hα : G.indepNum with
  | zero =>
    norm_num
  | succ k =>
    rw [zero_pow (Nat.succ_ne_zero k), sub_zero, pow_succ]
    have hne : (-1 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by decide)
    omega

/-- When `G` is a nonempty pseudo-Gorenstein$^{*}$ graph and $C$ is a vertex cover with
$|V(G) \setminus C| = \alpha(G)$, the top coefficient $h_{\alpha(G)+1}(G(C))$ equals `-1`. -/
theorem hCoeff_vertexSuspension_of_card_compl_eq {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) (C : Finset V) (hC : G.IsVertexCover (C : Set V))
    (hS : (Finset.univ \ C).card = G.indepNum) (hPG : IsPseudoGorensteinStar G) :
    hCoeff (vertexSuspension G (C : Set V)) (G.indepNum + 1) = -1 := by
  have hindep : (vertexSuspension G (C : Set V)).indepNum = G.indepNum + 1 :=
    indepNum_vertexSuspension_of_card_compl_eq G C hC hS
  have hPG_eval : G.independencePolynomial.eval (-1) = (-1 : ℤ) ^ G.indepNum :=
    (isPseudoGorensteinStar_iff G).mp hPG
  have hα : 1 ≤ G.indepNum := one_le_indepNum_of_nonempty G
  rw [← hindep, hCoeff_indepNum_eq, hindep,
    eval_neg_one_independencePolynomial_vertexSuspension,
    independencePolynomial_induce_compl_of_isVertexCover G C hC, hS,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    hPG_eval, add_neg_cancel, zero_pow (by omega), sub_zero, pow_succ,
    mul_comm ((-1 : ℤ) ^ G.indepNum) (-1), mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- When `G` is a nonempty pseudo-Gorenstein$^{*}$ graph and $C$ is a vertex cover with
$|V(G) \setminus C| = \alpha(G)$, the $h$-polynomial of $G(C)$ has degree $\alpha(G) + 1$
($\mathfrak{a}(G(C)) = 0$) and leading coefficient `-1`. -/
theorem leadingCoeff_graphHPoly_vertexSuspension_of_card_compl_eq {V : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] (G : SimpleGraph V) (C : Finset V)
    (hC : G.IsVertexCover (C : Set V)) (hS : (Finset.univ \ C).card = G.indepNum)
    (hPG : IsPseudoGorensteinStar G) :
    (graphHPoly (vertexSuspension G (C : Set V))).leadingCoeff = -1 := by
  have hc := hCoeff_vertexSuspension_of_card_compl_eq G C hC hS hPG
  have hindep : (vertexSuspension G (C : Set V)).indepNum = G.indepNum + 1 :=
    indepNum_vertexSuspension_of_card_compl_eq G C hC hS
  have hle : hPolyDegree (vertexSuspension G (C : Set V)) ≤ G.indepNum + 1 := by
    rw [← hindep]
    exact hPolyDegree_le_indepNum (vertexSuspension G (C : Set V))
  have hge : G.indepNum + 1 ≤ hPolyDegree (vertexSuspension G (C : Set V)) := by
    rw [hPolyDegree_def]
    exact Polynomial.le_natDegree_of_ne_zero (by rw [← hCoeff_def, hc]; decide)
  rw [← hCoeff_hPolyDegree, show hPolyDegree (vertexSuspension G (C : Set V)) = G.indepNum + 1
    from le_antisymm hle hge, hc]

end ExtremeCases

/-! ### 5. Full Suspensions of Cycles and Paths -/

section FullSuspensionCyclesAndPaths

private lemma neg_one_pow_eq_mod_two_susp (k : ℕ) :
    (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k % 2) := by
  conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul]
  norm_num

private lemma neg_one_pow_div_two_eq_susp (n : ℕ) :
    (-1 : ℤ) ^ (n / 2) = (-1 : ℤ) ^ ((n % 12) / 2) := by
  rw [neg_one_pow_eq_mod_two_susp (n / 2), neg_one_pow_eq_mod_two_susp ((n % 12) / 2),
    show (n / 2) % 2 = ((n % 12) / 2) % 2 from by omega]

private lemma neg_one_pow_succ_div_two_eq_susp (n : ℕ) :
    (-1 : ℤ) ^ ((n + 1) / 2) = (-1 : ℤ) ^ ((n % 12 + 1) / 2) := by
  rw [neg_one_pow_eq_mod_two_susp ((n + 1) / 2), neg_one_pow_eq_mod_two_susp ((n % 12 + 1) / 2),
    show ((n + 1) / 2) % 2 = ((n % 12 + 1) / 2) % 2 from by omega]

private lemma mod_twelve_cases_susp (n : ℕ) :
    n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨
    n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11 := by
  omega

/-- For $n \ge 3$, the full suspension $\widehat{C_n}$ of the cycle graph $C_n$ is
pseudo-Gorenstein$^{*}$ if and only if $n \equiv 0 \pmod{12}$. -/
theorem isPseudoGorensteinStar_fullSuspension_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    IsPseudoGorensteinStar (fullSuspension (SimpleGraph.cycleGraph n)) ↔ n % 12 = 0 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [isPseudoGorensteinStar_iff, indepNum_fullSuspension, indepNum_cycleGraph hn,
    eval_neg_one_independencePolynomial_fullSuspension, ← cycleEvalNegOne_def,
    cycleEvalNegOne_mod_six hn, neg_one_pow_div_two_eq_susp n,
    show n % 6 = (n % 12) % 6 from by omega]
  rcases mod_twelve_cases_susp n with
    h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- For $n \ge 1$, the full suspension $\widehat{P_n}$ of the path graph $P_n$ is
pseudo-Gorenstein$^{*}$ if and only if $n \equiv 1, 10 \pmod{12}$. -/
theorem isPseudoGorensteinStar_fullSuspension_pathGraph_iff {n : ℕ} (hn : 1 ≤ n) :
    IsPseudoGorensteinStar (fullSuspension (SimpleGraph.pathGraph n)) ↔
      n % 12 = 1 ∨ n % 12 = 10 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [isPseudoGorensteinStar_iff, indepNum_fullSuspension, indepNum_pathGraph n,
    eval_neg_one_independencePolynomial_fullSuspension, ← pathEvalNegOne_def,
    pathEvalNegOne_mod_six n, neg_one_pow_succ_div_two_eq_susp n,
    show n % 6 = (n % 12) % 6 from by omega]
  rcases mod_twelve_cases_susp n with
    h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- Concrete witness: the full suspension $\widehat{C_{12}}$ is pseudo-Gorenstein$^{*}$. -/
theorem isPseudoGorensteinStar_fullSuspension_cycleGraph_twelve :
    IsPseudoGorensteinStar (fullSuspension (SimpleGraph.cycleGraph 12)) := by
  rw [isPseudoGorensteinStar_fullSuspension_cycleGraph_iff (by decide)]

/-- Concrete witness: the full suspension $\widehat{C_6}$ is not pseudo-Gorenstein$^{*}$. -/
theorem not_isPseudoGorensteinStar_fullSuspension_cycleGraph_six :
    ¬ IsPseudoGorensteinStar (fullSuspension (SimpleGraph.cycleGraph 6)) := by
  rw [isPseudoGorensteinStar_fullSuspension_cycleGraph_iff (by decide)]
  decide

/-- Concrete witness: the full suspension $\widehat{P_{10}}$ is pseudo-Gorenstein$^{*}$. -/
theorem isPseudoGorensteinStar_fullSuspension_pathGraph_ten :
    IsPseudoGorensteinStar (fullSuspension (SimpleGraph.pathGraph 10)) := by
  rw [isPseudoGorensteinStar_fullSuspension_pathGraph_iff (by decide)]
  decide

/-- Concrete witness for non-extreme vertex-cover suspension: suspending $C_5$ over the
4-vertex cover $\{1, 2, 3, 4\}$ (leaving $|S| = 1 \le \alpha(C_5) - 1$) preserves the
pseudo-Gorenstein$^{*}$ property. -/
theorem isPseudoGorensteinStar_vertexSuspension_cycleGraph_five_nonExtreme :
    IsPseudoGorensteinStar
      (vertexSuspension (SimpleGraph.cycleGraph 5) (({1, 2, 3, 4} : Finset (Fin 5)) : Set _)) := by
  have hα : 2 ≤ (SimpleGraph.cycleGraph 5).indepNum := by
    rw [indepNum_cycleGraph (by decide)]
  have hC : (SimpleGraph.cycleGraph 5).IsVertexCover
      (({1, 2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
    intro v w hadj
    fin_cases v <;> fin_cases w <;> revert hadj <;> decide
  rw [isPseudoGorensteinStar_vertexSuspension_iff (SimpleGraph.cycleGraph 5) hα
    {1, 2, 3, 4} hC (by decide) (by rw [indepNum_cycleGraph (by decide)]; decide)]
  exact isPseudoGorensteinStar_cycleGraph_five

/-- Concrete witness for the $|S| = \alpha(G)$ extreme case: suspending $C_5$ over the
minimum vertex cover $\{1, 3, 4\}$ (leaving $|S| = 2 = \alpha(C_5)$) destroys the
pseudo-Gorenstein$^{*}$ property and yields top $h$-coefficient $-1$. -/
theorem not_isPseudoGorensteinStar_vertexSuspension_cycleGraph_five_maxCompl :
    ¬ IsPseudoGorensteinStar
        (vertexSuspension (SimpleGraph.cycleGraph 5) (({1, 3, 4} : Finset (Fin 5)) : Set _)) ∧
      hCoeff
        (vertexSuspension (SimpleGraph.cycleGraph 5) (({1, 3, 4} : Finset (Fin 5)) : Set _))
        3 = -1 := by
  have hα : (SimpleGraph.cycleGraph 5).indepNum = 2 := indepNum_cycleGraph (by decide)
  have hC : (SimpleGraph.cycleGraph 5).IsVertexCover
      (({1, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
    intro v w hadj
    fin_cases v <;> fin_cases w <;> revert hadj <;> decide
  have hS : (Finset.univ \ ({1, 3, 4} : Finset (Fin 5))).card =
      (SimpleGraph.cycleGraph 5).indepNum := by
    rw [hα]
    decide
  refine ⟨not_isPseudoGorensteinStar_vertexSuspension_of_card_compl_eq
    (SimpleGraph.cycleGraph 5) {1, 3, 4} hC hS isPseudoGorensteinStar_cycleGraph_five, ?_⟩
  have hc := hCoeff_vertexSuspension_of_card_compl_eq
    (SimpleGraph.cycleGraph 5) {1, 3, 4} hC hS isPseudoGorensteinStar_cycleGraph_five
  rwa [hα] at hc

end FullSuspensionCyclesAndPaths

end Papers.arxiv_2603_08502
