module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Troyanov, "The Isoperimetric Problem
   in Regular Trees", arXiv:2604.18769, https://arxiv.org/abs/2604.18769. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18769.OptimalDomains

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Figure 2 Examples and Vertex Gluing of Domains

Formalization of the Section 4 Figure 2 examples and Section 6
vertex gluing from Marc Troyanov, *The Isoperimetric Problem in Regular
Trees* (`arXiv:2604.18769`, `RegularTrees.tex`), using standard
Lean axioms.

## Main declarations

- **Figure 2 examples**: `fig2aGraph`, `fig2bGraph`,
  `innerIsoperimetricProfile_regularTree_five_sixteen`, `fig2a_optimal_example`,
  `fig2b_nonoptimal_example`.
- **Vertex gluing definitions**: `IsGluing`, `isGluing_def`, `isGluing_iff`, `IsLiteralGluing`,
  `isLiteralGluing_def`, `isLiteralGluing_iff`, `counterexample_literal_gluing`,
  `isGluing_attachLeaf`.
- **Gluing structure and degree sum**: `IsGluing.isDomain`,
  `IsGluing.two_le_ncard`, `IsGluing.degIn_gluingVertex`, `IsGluing.le_degree`,
  `IsGluing.mem_innerBoundary_gluingVertex_iff`, `IsGluing.degIn_of_ne`,
  `IsGluing.mem_innerBoundary_iff_of_ne`.
- **Branching excess under gluing**:
  `IsGluing.tau_eq_of_mem_innerBoundary`, `IsGluing.tau_add_sub_of_notMem_innerBoundary`,
  `IsGluing.tau_int_eq`.
- **Optimality criterion under gluing**:
  `IsGluing.isOptimalDomain_iff_of_mem_innerBoundary`,
  `IsGluing.isOptimalDomain_iff_of_notMem_innerBoundary`, `IsGluing.isOptimalDomain_iff`.
- **Full-subdomain specialization & indecomposability**:
  `IsGluing.of_forall_isFullDomain_mem`, `IsGluing.of_forall_isFullDomain_notMem`,
  `IsFullDomain.not_isGluing_of_mem_innerBoundary`.

## Source correspondence

- Section 4, Figure 2 (`\label{figaa}`, `RegularTrees.tex:822-938`):
  `fig2aGraph`, `fig2bGraph`, `innerIsoperimetricProfile_regularTree_five_sixteen`,
  `fig2a_optimal_example`, `fig2b_nonoptimal_example`.
- Section 6 (`\label{sec.gluing}`, `RegularTrees.tex:1060-1155`):
  - Gluing definition (`RegularTrees.tex:1064-1072`): `IsGluing` (repaired pairwise intersection
    `D_i ∩ D_j = {p}`), `IsLiteralGluing` (literal `∂D_i ∩ ∂D_j = {p}`),
    `counterexample_literal_gluing`.
  - Degree sum (`\label{eq.degree-sum}`, `RegularTrees.tex:1074-1081`):
    `IsGluing.degIn_gluingVertex`, `IsGluing.mem_innerBoundary_gluingVertex_iff`.
  - Leaf-attachment example (`RegularTrees.tex:1082-1084`): `isGluing_attachLeaf`.
  - `\label{prop:tau-gluing}` (`RegularTrees.tex:1088-1123`):
    `IsGluing.tau_eq_of_mem_innerBoundary`, `IsGluing.tau_add_sub_of_notMem_innerBoundary`,
    `IsGluing.tau_int_eq`.
  - `\label{cor:gluing-optimal}` (`RegularTrees.tex:1128-1141`):
    `IsGluing.isOptimalDomain_iff_of_mem_innerBoundary`,
    `IsGluing.isOptimalDomain_iff_of_notMem_innerBoundary`, `IsGluing.isOptimalDomain_iff`.
  - Full-subdomain gluing (`RegularTrees.tex:1143-1153`):
    `IsGluing.of_forall_isFullDomain_mem`, `IsGluing.of_forall_isFullDomain_notMem`.
- Section 7.1 (`\label{lem:full-no-boundary-gluing}`, `RegularTrees.tex:1169-1180`):
  `IsFullDomain.not_isGluing_of_mem_innerBoundary`.

## Formalization Notes

The literal gluing definition in Section 6 (`RegularTrees.tex:1070`) requires only
`∂D_i ∩ ∂D_j = {p}` for `i ≠ j`, which allows one domain to be strictly contained in another
(for example, `D₁ = B(c, 1)` and `D₂ = {c, p}` in `T_3`, formalized in
`counterexample_literal_gluing`) and causes both `\label{eq.degree-sum}` and
`\label{prop:tau-gluing}` to fail. Strengthening condition (ii) to `D_i ∩ D_j = {p}` (matching the
geometric description at `RegularTrees.tex:1074`) repairs the definition and makes all Section 6
results hold; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_18769

open SimpleGraph

/-! ### 1. Section 4 Figure 2 Examples -/

section FigureTwoExamples

/-- Exact isoperimetric profile value for `T_5` at `k = 16`: `I_{T_5}(16) = 13`. -/
theorem innerIsoperimetricProfile_regularTree_five_sixteen :
    innerIsoperimetricProfile (regularTree 5) 16 = 13 := by
  rw [innerIsoperimetricProfile_eq_div (isTree_regularTree 5)
    (isRegularOfDegree_regularTree 5) (by omega) (by omega)]

private def parentGraph {n : ℕ} (par : Fin n → Fin n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (par u = v ∨ par v = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelParentGraph {n : ℕ} (par : Fin n → Fin n) :
    DecidableRel (parentGraph par).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (par u = v ∨ par v = u)))

private theorem isTree_parentGraph {n : ℕ} (hn : 1 ≤ n) (par : Fin n → Fin n)
    (hpar0 : par ⟨0, hn⟩ = ⟨0, hn⟩)
    (hpar : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → par i < i) :
    (parentGraph par).IsTree := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hreach0 : ∀ k : ℕ, ∀ v : Fin n, v.val ≤ k → (parentGraph par).Reachable ⟨0, hn⟩ v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hv0 : v = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero hv)
      rw [hv0]
    | succ k ih =>
      intro v hv
      by_cases hv0 : v = ⟨0, hn⟩
      · rw [hv0]
      · have hlt : par v < v := hpar v hv0
        have hp_le : (par v).val ≤ k := Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hv)
        have hadj : (parentGraph par).Adj (par v) v := ⟨ne_of_lt hlt, Or.inr rfl⟩
        exact (ih (par v) hp_le).trans hadj.reachable
  have hconn : (parentGraph par).Connected :=
    ⟨fun u v ↦ (hreach0 u.val u le_rfl).symm.trans (hreach0 v.val v le_rfl)⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let f : {v : Fin n // v ≠ ⟨0, hn⟩} → (parentGraph par).edgeSet :=
    fun v ↦ ⟨s(par v.1, v.1), by
      rw [mem_edgeSet]
      exact ⟨ne_of_lt (hpar v.1 v.2), Or.inr rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro u v huv
      have hsym : s(par u.1, u.1) = s(par v.1, v.1) := congrArg Subtype.val huv
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h2
      · have hu := hpar u.1 u.2
        have hv := hpar v.1 v.2
        rw [h1] at hu
        rw [← h2] at hv
        exact absurd (lt_trans hu hv) (lt_irrefl _)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet] at he
        rcases he with ⟨hab, hpa | hpb⟩
        · have ha : a ≠ ⟨0, hn⟩ := by
            intro h0
            rw [h0, hpar0] at hpa
            exact hab (h0.trans hpa)
          refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
          dsimp only [f]
          rw [hpa, Sym2.eq_swap]
        · have hb : b ≠ ⟨0, hn⟩ := by
            intro h0
            rw [h0, hpar0] at hpb
            exact hab (hpb.symm.trans h0.symm)
          refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
          dsimp only [f]
          rw [hpb]
  have hcard_e : Nat.card (parentGraph par).edgeSet = Nat.card {v : Fin n // v ≠ ⟨0, hn⟩} :=
    Nat.card_congr (Equiv.ofBijective f hbij).symm
  have hcard_sub : Nat.card {v : Fin n // v ≠ ⟨0, hn⟩} + 1 = Nat.card (Fin n) := by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  rw [hcard_e, hcard_sub]

private def fig2aParent (i : Fin 16) : Fin 16 :=
  match i.val with
  | 0 | 1 | 2 | 3 => 0
  | 4 | 5 | 6 | 7 => 1
  | 8 | 9 | 10 | 11 => 2
  | _ => 3

private def fig2bParent (i : Fin 16) : Fin 16 :=
  match i.val with
  | 0 | 1 | 2 | 3 | 10 => 0
  | 4 | 5 | 6 | 7 => 1
  | 8 | 9 | 11 => 2
  | _ => 3

/-- The 16-vertex finite tree depicted in Figure 2a (`\label{figaa}`, `RegularTrees.tex:850-884`):
central vertex `0` (`p`) adjacent to `1, 2, 3` (`c1, c2, c3`), each adjacent to four leaves
(`4..7`, `8..11`, `12..15`). -/
def fig2aGraph : SimpleGraph (Fin 16) :=
  parentGraph fig2aParent

/-- The 16-vertex finite tree depicted in Figure 2b (`\label{figab}`, `RegularTrees.tex:892-934`),
obtained from Figure 2a by moving leaf `10` (`a23`) from `2` (`c2`, marked `q`) to `0` (`p`). -/
def fig2bGraph : SimpleGraph (Fin 16) :=
  parentGraph fig2bParent

private instance instDecidableRelFig2aGraph : DecidableRel fig2aGraph.Adj :=
  instDecidableRelParentGraph fig2aParent

private instance instDecidableRelFig2bGraph : DecidableRel fig2bGraph.Adj :=
  instDecidableRelParentGraph fig2bParent

private theorem isTree_fig2aGraph : fig2aGraph.IsTree :=
  isTree_parentGraph (by omega) fig2aParent rfl (by decide)

private theorem isTree_fig2bGraph : fig2bGraph.IsTree :=
  isTree_parentGraph (by omega) fig2bParent rfl (by decide)

private theorem degree_fig2aGraph_le : ∀ w : Fin 16, fig2aGraph.degree w ≤ 5 := by
  decide

private theorem degree_fig2bGraph_le : ∀ w : Fin 16, fig2bGraph.degree w ≤ 5 := by
  decide

private theorem degIn_of_iso_induce {G : SimpleGraph (Fin 16)} [G.LocallyFinite]
    {D : Set (ReducedTreeWord 5)} (e : G ≃g (regularTree 5).induce D) (w : Fin 16) :
    degIn (regularTree 5) D (e w).1 = G.degree w := by
  classical
  let _ : Fintype D := Fintype.ofEquiv (Fin 16) e.toEquiv
  rw [degIn_eq_induce_degree (e w).2, ← e.degree_eq w]

private theorem mem_innerBoundary_of_iso_induce {G : SimpleGraph (Fin 16)} [G.LocallyFinite]
    {D : Set (ReducedTreeWord 5)} (e : G ≃g (regularTree 5).induce D) (w : Fin 16) :
    (e w).1 ∈ (regularTree 5).innerBoundary D ↔ G.degree w < 5 := by
  rw [mem_innerBoundary_iff_degIn_lt (regularTree 5) (e w).2, degIn_of_iso_induce e w,
    degree_regularTree 5]

private theorem mem_leafBoundary_of_iso_induce {G : SimpleGraph (Fin 16)} [G.LocallyFinite]
    {D : Set (ReducedTreeWord 5)} (e : G ≃g (regularTree 5).induce D) (w : Fin 16) :
    (e w).1 ∈ leafBoundary (regularTree 5) D ↔ G.degree w = 1 := by
  rw [mem_leafBoundary_iff, mem_innerBoundary_of_iso_induce e w, degIn_of_iso_induce e w]
  omega

private theorem mem_residualBoundary_of_iso_induce {G : SimpleGraph (Fin 16)} [G.LocallyFinite]
    {D : Set (ReducedTreeWord 5)} (e : G ≃g (regularTree 5).induce D) (w : Fin 16) :
    (e w).1 ∈ residualBoundary (regularTree 5) D ↔ 2 ≤ G.degree w ∧ G.degree w < 5 := by
  rw [mem_residualBoundary_iff, mem_innerBoundary_of_iso_induce e w, degIn_of_iso_induce e w]
  tauto

private theorem ncard_subset_of_iso_induce {G : SimpleGraph (Fin 16)}
    {D : Set (ReducedTreeWord 5)} (e : G ≃g (regularTree 5).induce D)
    {S : Set (ReducedTreeWord 5)} (hSD : S ⊆ D) (P : Fin 16 → Prop) [DecidablePred P]
    (hP : ∀ w : Fin 16, (e w).1 ∈ S ↔ P w) :
    S.ncard = (Finset.univ.filter P).card := by
  have himg : S = (fun w : Fin 16 ↦ (e w).1) '' ((Finset.univ.filter P : Finset (Fin 16)) :
      Set (Fin 16)) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨e.symm ⟨x, hSD hx⟩, ?_, ?_⟩
      · rw [← hP, e.apply_symm_apply]
        exact hx
      · simp
    · rintro ⟨w, hw, rfl⟩
      exact (hP w).mpr hw
  have hinj : Function.Injective (fun w : Fin 16 ↦ (e w).1) :=
    Subtype.val_injective.comp e.injective
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

private theorem fig2aGraph_residual_iff (w : Fin 16) :
    (2 ≤ fig2aGraph.degree w ∧ fig2aGraph.degree w < 5) ↔ w = 0 := by
  fin_cases w <;> decide

private theorem fig2bGraph_residual_iff (w : Fin 16) :
    (2 ≤ fig2bGraph.degree w ∧ fig2bGraph.degree w < 5) ↔ w = 0 ∨ w = 2 := by
  fin_cases w <;> decide

/-- **Figure 2a (`\label{figaa}`, `RegularTrees.tex:826-833, 850-887`)**: `T_5` contains an
optimal 16-vertex domain `D` with `|∂D| = 13`, `|L(D)| = 12`, `R(D) = {p}`, `deg_D(p) = 3`,
and `τ(D) = 2`. -/
theorem fig2a_optimal_example :
    ∃ D : Set (ReducedTreeWord 5), ∃ p ∈ D,
      IsDomain (regularTree 5) D ∧
      D.ncard = 16 ∧
      ((regularTree 5).innerBoundary D).ncard = 13 ∧
      (leafBoundary (regularTree 5) D).ncard = 12 ∧
      residualBoundary (regularTree 5) D = {p} ∧
      degIn (regularTree 5) D p = 3 ∧
      tau (regularTree 5) D = 2 ∧
      IsOptimalDomain (regularTree 5) D := by
  obtain ⟨D, e, hD, _⟩ := exists_domain_iso_of_isTree isTree_fig2aGraph degree_fig2aGraph_le
    (isTree_regularTree 5) (isRegularOfDegree_regularTree 5) 0 (reducedTreeRoot 5)
  have hcard : D.ncard = 16 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv.symm, Nat.card_fin]
  have hbd : ((regularTree 5).innerBoundary D).ncard = 13 := by
    rw [ncard_subset_of_iso_induce e ((regularTree 5).innerBoundary_subset D)
      (fun w ↦ fig2aGraph.degree w < 5) (mem_innerBoundary_of_iso_induce e)]
    decide
  have hleaf : (leafBoundary (regularTree 5) D).ncard = 12 := by
    rw [ncard_subset_of_iso_induce e (leafBoundary_subset (regularTree 5) D)
      (fun w ↦ fig2aGraph.degree w = 1) (mem_leafBoundary_of_iso_induce e)]
    decide
  have hR : residualBoundary (regularTree 5) D = {(e 0).1} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      have hxD : x ∈ D := residualBoundary_subset (regularTree 5) D hx
      have hwx : (e (e.symm ⟨x, hxD⟩)).1 = x := by simp
      have hdeg := (mem_residualBoundary_of_iso_induce e (e.symm ⟨x, hxD⟩)).mp (hwx.symm ▸ hx)
      have hw0 : e.symm ⟨x, hxD⟩ = 0 := (fig2aGraph_residual_iff _).mp hdeg
      rw [← hwx, hw0]
    · rintro rfl
      exact (mem_residualBoundary_of_iso_induce e 0).mpr (by decide)
  have hdegp : degIn (regularTree 5) D (e 0).1 = 3 := by
    rw [degIn_of_iso_induce e 0]; decide
  refine ⟨D, (e 0).1, (e 0).2, hD, hcard, hbd, hleaf, hR, hdegp, ?_, ?_⟩
  · have hRfin : residualBoundaryFinset (regularTree 5) hD = {(e 0).1} := by
      ext x
      rw [mem_residualBoundaryFinset, hR, Set.mem_singleton_iff, Finset.mem_singleton]
    rw [tau_eq_sum_residualBoundaryFinset hD (by omega), hRfin, Finset.sum_singleton, hdegp]
  · rw [isOptimalDomain_iff, hcard, hbd, innerIsoperimetricProfile_regularTree_five_sixteen]
    exact ⟨hD, rfl⟩

/-- **Figure 2b (`\label{figab}`, `RegularTrees.tex:837-841, 892-936`)**: `T_5` contains a
non-optimal 16-vertex domain `D` with `|∂D| = 14`, `R(D) = {p, q}` (`p ≠ q`),
`deg_D(p) = deg_D(q) = 4`, and `τ(D) = 6`. -/
theorem fig2b_nonoptimal_example :
    ∃ D : Set (ReducedTreeWord 5), ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧
      IsDomain (regularTree 5) D ∧
      D.ncard = 16 ∧
      ((regularTree 5).innerBoundary D).ncard = 14 ∧
      residualBoundary (regularTree 5) D = {p, q} ∧
      degIn (regularTree 5) D p = 4 ∧
      degIn (regularTree 5) D q = 4 ∧
      tau (regularTree 5) D = 6 ∧
      ¬ IsOptimalDomain (regularTree 5) D := by
  obtain ⟨D, e, hD, _⟩ := exists_domain_iso_of_isTree isTree_fig2bGraph degree_fig2bGraph_le
    (isTree_regularTree 5) (isRegularOfDegree_regularTree 5) 0 (reducedTreeRoot 5)
  have hpq : (e 0).1 ≠ (e 2).1 := fun h ↦ by
    have h02 : (0 : Fin 16) = 2 := e.injective (Subtype.ext h)
    exact absurd h02 (by decide)
  have hcard : D.ncard = 16 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv.symm, Nat.card_fin]
  have hbd : ((regularTree 5).innerBoundary D).ncard = 14 := by
    rw [ncard_subset_of_iso_induce e ((regularTree 5).innerBoundary_subset D)
      (fun w ↦ fig2bGraph.degree w < 5) (mem_innerBoundary_of_iso_induce e)]
    decide
  have hR : residualBoundary (regularTree 5) D = {(e 0).1, (e 2).1} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hxD : x ∈ D := residualBoundary_subset (regularTree 5) D hx
      have hwx : (e (e.symm ⟨x, hxD⟩)).1 = x := by simp
      have hdeg := (mem_residualBoundary_of_iso_induce e (e.symm ⟨x, hxD⟩)).mp (hwx.symm ▸ hx)
      rcases (fig2bGraph_residual_iff _).mp hdeg with hw0 | hw2
      · exact Or.inl (by rw [← hwx, hw0])
      · exact Or.inr (by rw [← hwx, hw2])
    · rintro (rfl | rfl)
      · exact (mem_residualBoundary_of_iso_induce e 0).mpr (by decide)
      · exact (mem_residualBoundary_of_iso_induce e 2).mpr (by decide)
  have hdegp : degIn (regularTree 5) D (e 0).1 = 4 := by
    rw [degIn_of_iso_induce e 0]; decide
  have hdegq : degIn (regularTree 5) D (e 2).1 = 4 := by
    rw [degIn_of_iso_induce e 2]; decide
  refine ⟨D, (e 0).1, (e 0).2, (e 2).1, (e 2).2, hpq, hD, hcard, hbd, hR, hdegp, hdegq, ?_, ?_⟩
  · have hRfin : residualBoundaryFinset (regularTree 5) hD = {(e 0).1, (e 2).1} := by
      ext x
      rw [mem_residualBoundaryFinset, hR]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
        Finset.mem_singleton]
    rw [tau_eq_sum_residualBoundaryFinset hD (by omega), hRfin, Finset.sum_pair hpq, hdegp, hdegq]
  · rw [isOptimalDomain_iff, hcard, hbd, innerIsoperimetricProfile_regularTree_five_sixteen]
    omega

end FigureTwoExamples

/-! ### 2. Gluing Definitions, Counterexample, and Leaf Attachment -/

section GluingDefinitions

variable {V : Type*}

/-- **Vertex gluing of domains** (repaired Section 6 definition, `RegularTrees.tex:1064-1074`):
`D` is obtained by gluing `m ≥ 2` domains `F i` (each with `|F i| ≥ 2` and `p ∈ ∂(F i)`) along
the single common vertex `p` if `D = ⋃ i, F i` and `F i ∩ F j = {p}` for all `i ≠ j`. -/
def IsGluing (G : SimpleGraph V) {m : ℕ} (F : Fin m → Set V) (p : V) (D : Set V) : Prop :=
  2 ≤ m ∧ (∀ i, IsDomain G (F i)) ∧ (∀ i, 2 ≤ (F i).ncard) ∧
    (∀ i, p ∈ G.innerBoundary (F i)) ∧ D = ⋃ i, F i ∧ (∀ i j, i ≠ j → F i ∩ F j = {p})

/-- Definitional expansion of `IsGluing`. -/
theorem isGluing_def (G : SimpleGraph V) {m : ℕ} (F : Fin m → Set V) (p : V) (D : Set V) :
    IsGluing G F p D =
      (2 ≤ m ∧ (∀ i, IsDomain G (F i)) ∧ (∀ i, 2 ≤ (F i).ncard) ∧
        (∀ i, p ∈ G.innerBoundary (F i)) ∧ D = ⋃ i, F i ∧
        (∀ i j, i ≠ j → F i ∩ F j = {p})) := by
  rfl

/-- Equivalence characterization of `IsGluing`. -/
@[simp]
theorem isGluing_iff {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V} :
    IsGluing G F p D ↔
      2 ≤ m ∧ (∀ i, IsDomain G (F i)) ∧ (∀ i, 2 ≤ (F i).ncard) ∧
        (∀ i, p ∈ G.innerBoundary (F i)) ∧ D = ⋃ i, F i ∧
        (∀ i j, i ≠ j → F i ∩ F j = {p}) := by
  rfl

theorem IsGluing.two_le {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V}
    (hG : IsGluing G F p D) : 2 ≤ m :=
  (isGluing_iff.mp hG).1

theorem IsGluing.isDomain_piece {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V}
    {D : Set V} (hG : IsGluing G F p D) (i : Fin m) : IsDomain G (F i) :=
  (isGluing_iff.mp hG).2.1 i

theorem IsGluing.two_le_ncard_piece {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V}
    {D : Set V} (hG : IsGluing G F p D) (i : Fin m) : 2 ≤ (F i).ncard :=
  (isGluing_iff.mp hG).2.2.1 i

theorem IsGluing.mem_innerBoundary_piece {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V}
    {D : Set V} (hG : IsGluing G F p D) (i : Fin m) : p ∈ G.innerBoundary (F i) :=
  (isGluing_iff.mp hG).2.2.2.1 i

theorem IsGluing.mem_piece {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V}
    (hG : IsGluing G F p D) (i : Fin m) : p ∈ F i :=
  G.innerBoundary_subset (F i) (hG.mem_innerBoundary_piece i)

theorem IsGluing.eq_iUnion {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V}
    (hG : IsGluing G F p D) : D = ⋃ i, F i :=
  (isGluing_iff.mp hG).2.2.2.2.1

theorem IsGluing.inter_eq_singleton {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V}
    {D : Set V} (hG : IsGluing G F p D) {i j : Fin m} (hij : i ≠ j) : F i ∩ F j = {p} :=
  (isGluing_iff.mp hG).2.2.2.2.2 i j hij

theorem IsGluing.subset {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V}
    (hG : IsGluing G F p D) (i : Fin m) : F i ⊆ D := by
  rw [hG.eq_iUnion]
  exact Set.subset_iUnion F i

theorem IsGluing.mem_domain {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V}
    (hG : IsGluing G F p D) : p ∈ D :=
  hG.subset ⟨0, by have := hG.two_le; omega⟩ (hG.mem_piece ⟨0, by have := hG.two_le; omega⟩)

/-- **Literal Section 6 gluing definition** (`RegularTrees.tex:1064-1071`), requiring only
`∂(F i) ∩ ∂(F j) = {p}` for `i ≠ j` instead of `F i ∩ F j = {p}`. -/
def IsLiteralGluing (G : SimpleGraph V) {m : ℕ} (F : Fin m → Set V) (p : V) (D : Set V) : Prop :=
  2 ≤ m ∧ (∀ i, IsDomain G (F i)) ∧ (∀ i, 2 ≤ (F i).ncard) ∧
    (∀ i, p ∈ G.innerBoundary (F i)) ∧ D = ⋃ i, F i ∧
    (∀ i j, i ≠ j → G.innerBoundary (F i) ∩ G.innerBoundary (F j) = {p})

/-- Definitional expansion of `IsLiteralGluing`. -/
theorem isLiteralGluing_def (G : SimpleGraph V) {m : ℕ} (F : Fin m → Set V) (p : V) (D : Set V) :
    IsLiteralGluing G F p D =
      (2 ≤ m ∧ (∀ i, IsDomain G (F i)) ∧ (∀ i, 2 ≤ (F i).ncard) ∧
        (∀ i, p ∈ G.innerBoundary (F i)) ∧ D = ⋃ i, F i ∧
        (∀ i j, i ≠ j → G.innerBoundary (F i) ∩ G.innerBoundary (F j) = {p})) := by
  rfl

/-- Equivalence characterization of `IsLiteralGluing`. -/
@[simp]
theorem isLiteralGluing_iff {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V} :
    IsLiteralGluing G F p D ↔
      2 ≤ m ∧ (∀ i, IsDomain G (F i)) ∧ (∀ i, 2 ≤ (F i).ncard) ∧
        (∀ i, p ∈ G.innerBoundary (F i)) ∧ D = ⋃ i, F i ∧
        (∀ i j, i ≠ j → G.innerBoundary (F i) ∩ G.innerBoundary (F j) = {p}) := by
  rfl

/-- Every repaired gluing `IsGluing` satisfies `IsLiteralGluing`. -/
theorem IsGluing.isLiteralGluing {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V}
    {D : Set V} (hG : IsGluing G F p D) : IsLiteralGluing G F p D := by
  rw [isLiteralGluing_iff]
  refine ⟨hG.two_le, hG.isDomain_piece, hG.two_le_ncard_piece, hG.mem_innerBoundary_piece,
    hG.eq_iUnion, fun i j hij ↦ ?_⟩
  refine Set.Subset.antisymm ?_ ?_
  · calc
      G.innerBoundary (F i) ∩ G.innerBoundary (F j) ⊆ F i ∩ F j :=
        Set.inter_subset_inter (G.innerBoundary_subset (F i)) (G.innerBoundary_subset (F j))
      _ = {p} := hG.inter_eq_singleton hij
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact ⟨hG.mem_innerBoundary_piece i, hG.mem_innerBoundary_piece j⟩

private theorem isDomain_pair_of_adj {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    IsDomain G ({u, v} : Set V) := by
  rw [isDomain_iff]
  refine ⟨Set.toFinite _, ?_⟩
  have hadj : (G.induce ({u, v} : Set V)).Adj ⟨u, Or.inl rfl⟩ ⟨v, Or.inr rfl⟩ := huv
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Reachable.refl _
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact Reachable.refl _

private theorem degIn_pair_left {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    degIn G ({u, v} : Set V) u = 1 := by
  have heq : G.neighborSet u ∩ ({u, v} : Set V) = {v} := by
    ext x
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hux, rfl | rfl⟩
      · exact absurd hux (G.loopless.irrefl x)
      · rfl
    · rintro rfl
      exact ⟨huv, Or.inr rfl⟩
  rw [degIn_def, heq, Set.ncard_singleton]

private theorem degIn_pair_right {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    degIn G ({u, v} : Set V) v = 1 := by
  rw [Set.pair_comm]
  exact degIn_pair_left huv.symm

/-- **Counterexample to the literal Section 6 gluing definition** (`RegularTrees.tex:1070`):
in `T_3`, taking `D₁ = B(c, 1)` and `D₂ = {c, p}` for a neighbor `p` of `c` satisfies
`IsLiteralGluing (regularTree 3) ![D₁, D₂] p (D₁ ∪ D₂)` with `p ∈ ∂(D₁ ∪ D₂)`, yet both the
degree-sum identity and `\label{prop:tau-gluing}` fail. -/
theorem counterexample_literal_gluing :
    ∃ (D₁ D₂ : Set (ReducedTreeWord 3)) (p : ReducedTreeWord 3),
      IsLiteralGluing (regularTree 3) ![D₁, D₂] p (D₁ ∪ D₂) ∧
      p ∈ (regularTree 3).innerBoundary (D₁ ∪ D₂) ∧
      degIn (regularTree 3) (D₁ ∪ D₂) p ≠
        degIn (regularTree 3) D₁ p + degIn (regularTree 3) D₂ p ∧
      tau (regularTree 3) (D₁ ∪ D₂) ≠
        tau (regularTree 3) D₁ + tau (regularTree 3) D₂ + (2 - 1) := by
  let T := regularTree 3
  have hT : T.IsTree := isTree_regularTree 3
  have hreg : T.IsRegularOfDegree 3 := isRegularOfDegree_regularTree 3
  let c : ReducedTreeWord 3 := reducedTreeRoot 3
  let p : ReducedTreeWord 3 := ⟨[0], List.isChain_singleton 0⟩
  have hcp : T.Adj c p := by
    rw [regularTree_adj]
    exact Or.inl ⟨0, rfl⟩
  have hne : c ≠ p := hcp.ne
  let D₁ : Set (ReducedTreeWord 3) := T.metricBall c 1
  let D₂ : Set (ReducedTreeWord 3) := {c, p}
  have hD₁ : IsDomain T D₁ := metricBall_isDomain hT c 1
  have hD₂ : IsDomain T D₂ := isDomain_pair_of_adj hcp
  have hcard₁ : D₁.ncard = 4 := by
    rw [hT.ncard_metricBall_of_isRegularOfDegree hreg c 1]
    simp
  have hcard₂ : D₂.ncard = 2 := Set.ncard_pair hne
  have hbd₁ : T.innerBoundary D₁ = T.metricSphere c 1 :=
    hT.innerBoundary_metricBall_eq_metricSphere hreg (by omega) c 1
  have hp_edist : T.edist c p = 1 := edist_eq_one_iff_adj.mpr hcp
  have hp_bd₁ : p ∈ T.innerBoundary D₁ := by
    rw [hbd₁, mem_metricSphere_iff]
    exact hp_edist
  have hc_not_bd₁ : c ∉ T.innerBoundary D₁ := by
    rw [hbd₁, mem_metricSphere_iff, SimpleGraph.edist_self]
    simp
  have hdeg₂_c : degIn T D₂ c = 1 := degIn_pair_left hcp
  have hdeg₂_p : degIn T D₂ p = 1 := degIn_pair_right hcp
  have hbd₂ : T.innerBoundary D₂ = D₂ := by
    ext x
    constructor
    · exact fun hx ↦ T.innerBoundary_subset D₂ hx
    · rintro (rfl | rfl)
      · rw [mem_innerBoundary_iff_degIn_lt T (Or.inl rfl), hdeg₂_c, hreg c]; omega
      · rw [mem_innerBoundary_iff_degIn_lt T (Or.inr rfl), hdeg₂_p, hreg p]; omega
  have hsub : D₂ ⊆ D₁ := by
    rintro x (rfl | rfl)
    · exact T.self_mem_metricBall c 1
    · exact T.innerBoundary_subset D₁ hp_bd₁
  have hunion_eq : D₁ ∪ D₂ = D₁ := Set.union_eq_left.mpr hsub
  have hiUnion : D₁ ∪ D₂ = ⋃ i : Fin 2, ![D₁, D₂] i := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hinter_bd : T.innerBoundary D₁ ∩ T.innerBoundary D₂ = {p} := by
    rw [hbd₂]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx1, rfl | rfl⟩
      · exact absurd hx1 hc_not_bd₁
      · rfl
    · rintro rfl
      exact ⟨hp_bd₁, Or.inr rfl⟩
  have hdeg₁_of_sph : ∀ x ∈ T.metricSphere c 1, degIn T D₁ x = 1 := by
    intro x hx
    rw [mem_metricSphere_iff] at hx
    have hcx : T.Adj c x := edist_eq_one_iff_adj.mp hx
    have hnb : T.neighborSet x ∩ D₁ = {c} := by
      ext y
      simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxy, hcy⟩
        have hy_le : T.edist c y ≤ (1 : ℕ) := mem_metricBall_iff.mp hcy
        by_contra hyc
        have hpos : (0 : ENat) < T.edist c y := by
          rw [pos_iff_ne_zero]
          intro hz
          exact hyc (edist_eq_zero_iff.mp hz).symm
        have hcy1 : T.edist c y = 1 := by
          rcases eq_or_lt_of_le hy_le with h1 | hlt
          · exact h1
          · exact absurd hpos (by
              have : T.edist c y = 0 := by
                cases h : T.edist c y with
                | top => simp [h] at hlt
                | coe k =>
                  simp only [h, Nat.cast_one, Nat.cast_lt_one] at hlt
                  simp [hlt]
              simp [this])
        have hadj_cy : T.Adj c y := edist_eq_one_iff_adj.mp hcy1
        have hp1 : (Walk.cons hadj_cy Walk.nil).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj_cy.ne])
        have hp2 : (Walk.cons hcx (Walk.cons hxy Walk.nil)).IsPath :=
          Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne]))
            (by simp [hcx.ne, hadj_cy.ne])
        have heq := (hT.isAcyclic.subsingleton_path c y).elim
          ⟨Walk.cons hadj_cy Walk.nil, hp1⟩
          ⟨Walk.cons hcx (Walk.cons hxy Walk.nil), hp2⟩
        have hlen := congrArg (fun q : T.Path c y ↦ q.1.length) heq
        simp at hlen
      · rintro rfl
        exact ⟨hcx.symm, T.self_mem_metricBall c 1⟩
    rw [degIn_def, hnb, Set.ncard_singleton]
  have hdeg₁_p : degIn T D₁ p = 1 := hdeg₁_of_sph p (hbd₁ ▸ hp_bd₁)
  have htau₁ : tau T D₁ = 0 := by
    rw [tau_eq_sum_boundaryFinset hD₁]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxB : x ∈ T.metricSphere c 1 := hbd₁ ▸ (mem_boundaryFinset T hD₁).mp hx
    rw [hdeg₁_of_sph x hxB, Nat.sub_self]
  have htau₂ : tau T D₂ = 0 :=
    (tau_eq_zero_iff_isFullDomain hD₂ (by omega)).mpr (isFullDomain_of_ncard_eq_two hD₂ hcard₂)
  refine ⟨D₁, D₂, p, ?_, ?_, ?_, ?_⟩
  · rw [isLiteralGluing_iff]
    refine ⟨le_rfl, ?_, ?_, ?_, hiUnion, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> simp [hcard₁, hcard₂]
    · intro i; fin_cases i
      · exact hp_bd₁
      · change p ∈ T.innerBoundary D₂
        rw [hbd₂]
        exact Or.inr rfl
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hinter_bd
      · rw [Set.inter_comm]; exact hinter_bd
      · exact absurd rfl hij
  · rwa [hunion_eq]
  · rw [hunion_eq, hdeg₁_p, hdeg₂_p]; omega
  · rw [hunion_eq, htau₁, htau₂]; omega

/-- **Section 6 Example (`RegularTrees.tex:1082-1084`)**: attaching a leaf `y ∈ ∂'D₁` adjacent to
`p ∈ ∂D₁` (with `|D₁| ≥ 2`) is the gluing of `D₁` and `{p, y}` at `p`. -/
theorem isGluing_attachLeaf {G : SimpleGraph V} {D₁ : Set V} (hD₁ : IsDomain G D₁)
    (h2 : 2 ≤ D₁.ncard) {p y : V} (hp : p ∈ G.innerBoundary D₁) (hy : y ∈ G.outerBoundary D₁)
    (hpy : G.Adj p y) :
    IsGluing G ![D₁, {p, y}] p (insert y D₁) := by
  have hpD₁ : p ∈ D₁ := G.innerBoundary_subset D₁ hp
  have hyD₁ : y ∉ D₁ := (mem_outerBoundary_iff.mp hy).1
  have hD₂ : IsDomain G ({p, y} : Set V) := isDomain_pair_of_adj hpy
  have hcard₂ : ({p, y} : Set V).ncard = 2 := Set.ncard_pair hpy.ne
  have hp_bd₂ : p ∈ G.innerBoundary ({p, y} : Set V) := by
    have hpos : 1 ≤ degIn G D₁ p := degIn_pos_of_isDomain hD₁ h2 hpD₁
    have hne_nb : (G.neighborSet p ∩ D₁).Nonempty := by
      rw [degIn_def] at hpos
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    rcases hne_nb with ⟨z, hzN, hzD₁⟩
    refine ⟨Or.inl rfl, z, ?_, hzN⟩
    rintro (rfl | rfl)
    · exact G.loopless.irrefl z hzN
    · exact hyD₁ hzD₁
  have hiUnion : insert y D₁ = ⋃ i : Fin 2, ![D₁, ({p, y} : Set V)] i := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | hx)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl hx
    · rintro (hx | rfl | rfl)
      · exact Or.inr hx
      · exact Or.inr hpD₁
      · exact Or.inl rfl
  have hinter : D₁ ∩ ({p, y} : Set V) = {p} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · rfl
      · exact absurd hx hyD₁
    · rintro rfl
      exact ⟨hpD₁, Or.inl rfl⟩
  rw [isGluing_iff]
  refine ⟨le_rfl, ?_, ?_, ?_, hiUnion, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i
    · exact h2
    · exact le_of_eq hcard₂.symm
  · intro i; fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hinter
    · rw [Set.inter_comm]; exact hinter
    · exact absurd rfl hij

end GluingDefinitions

/-! ### 3. Gluing Structure, and `\label{cor:gluing-optimal}` -/

section GluingTheorems

variable {V : Type*}

/-- Gluing domains along a common vertex produces a domain. -/
theorem IsGluing.isDomain {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V}
    (hG : IsGluing G F p D) : IsDomain G D := by
  rw [isDomain_iff]
  refine ⟨?_, ?_⟩
  · rw [hG.eq_iUnion]
    exact Set.finite_iUnion fun i ↦ (hG.isDomain_piece i).finite
  · have _ : Nonempty D := ⟨⟨p, hG.mem_domain⟩⟩
    have hreach_p : ∀ x : D, (G.induce D).Reachable x ⟨p, hG.mem_domain⟩ := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ ⋃ i, F i := hG.eq_iUnion ▸ hx
      rcases Set.mem_iUnion.mp hx' with ⟨i, hxi⟩
      have hconn := (hG.isDomain_piece i).connected
      obtain ⟨w⟩ := hconn ⟨x, hxi⟩ ⟨p, hG.mem_piece i⟩
      let incl : G.induce (F i) →g G.induce D :=
        { toFun := fun u ↦ ⟨u.1, hG.subset i u.2⟩
          map_rel' := fun h ↦ h }
      exact ⟨w.map incl⟩
    exact ⟨fun x y ↦ (hreach_p x).trans (hreach_p y).symm⟩

/-- Every glued domain has cardinality at least `2`. -/
theorem IsGluing.two_le_ncard {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V}
    (hG : IsGluing G F p D) : 2 ≤ D.ncard := by
  let i₀ : Fin m := ⟨0, by have := hG.two_le; omega⟩
  exact (hG.two_le_ncard_piece i₀).trans
    (Set.ncard_le_ncard (hG.subset i₀) hG.isDomain.finite)

/-- **Degree-sum identity (`\label{eq.degree-sum}`, `RegularTrees.tex:1075-1077`)**:
`deg_D(p) = ∑ i, deg_{F i}(p)`. -/
theorem IsGluing.degIn_gluingVertex {G : SimpleGraph V} {m : ℕ} {F : Fin m → Set V} {p : V}
    {D : Set V} (hG : IsGluing G F p D) :
    degIn G D p = ∑ i : Fin m, degIn G (F i) p := by
  classical
  have hfin : ∀ i : Fin m, (G.neighborSet p ∩ F i).Finite :=
    fun i ↦ (hG.isDomain_piece i).finite.inter_of_right _
  have hfinD : (G.neighborSet p ∩ D).Finite := hG.isDomain.finite.inter_of_right _
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun i ↦ (hfin i).toFinset) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Set.Finite.mem_toFinset] at hxi hxj
    have hxij : x ∈ F i ∩ F j := ⟨hxi.2, hxj.2⟩
    rw [hG.inter_eq_singleton hij, Set.mem_singleton_iff] at hxij
    rw [hxij] at hxi
    exact G.loopless.irrefl p hxi.1
  have hbiUnion : hfinD.toFinset = Finset.univ.biUnion (fun i : Fin m ↦ (hfin i).toFinset) := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    rw [hG.eq_iUnion, Set.mem_iUnion]
    exact ⟨fun ⟨hxN, i, hxi⟩ ↦ ⟨i, hxN, hxi⟩, fun ⟨i, hxN, hxi⟩ ↦ ⟨hxN, i, hxi⟩⟩
  rw [degIn_def, Set.ncard_eq_toFinset_card _ hfinD, hbiUnion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [degIn_def, Set.ncard_eq_toFinset_card _ (hfin i)]

/-- In a locally finite `d`-regular graph, a gluing of `m` domains satisfies `m ≤ d`. -/
theorem IsGluing.le_degree {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V}
    (hG : IsGluing G F p D) : m ≤ d := by
  calc
    m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, degIn G (F i) p := Finset.sum_le_sum fun i _ ↦
      degIn_pos_of_isDomain (hG.isDomain_piece i) (hG.two_le_ncard_piece i) (hG.mem_piece i)
    _ = degIn G D p := hG.degIn_gluingVertex.symm
    _ ≤ d := degIn_le_of_isRegularOfDegree hreg D p

/-- **Gluing vertex boundary criterion (`RegularTrees.tex:1078-1081`)**:
`p ∈ ∂D` if and only if `∑ i, deg_{F i}(p) < d`. -/
theorem IsGluing.mem_innerBoundary_gluingVertex_iff {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V}
    (hG : IsGluing G F p D) :
    p ∈ G.innerBoundary D ↔ ∑ i : Fin m, degIn G (F i) p < d := by
  rw [mem_innerBoundary_iff_degIn_lt G hG.mem_domain, hreg p, hG.degIn_gluingVertex]

private theorem IsGluing.not_adj_of_ne_piece {T : SimpleGraph V} (hT : T.IsTree) {m : ℕ}
    {F : Fin m → Set V} {p : V} {D : Set V} (hG : IsGluing T F p D)
    {i j : Fin m} (hij : i ≠ j) {x y : V} (hx : x ∈ F i) (hxp : x ≠ p)
    (hy : y ∈ F j) (hyp : y ≠ p) : ¬ T.Adj x y := by
  classical
  intro hxy
  obtain ⟨w₁⟩ := (hG.isDomain_piece i).connected ⟨x, hx⟩ ⟨p, hG.mem_piece i⟩
  obtain ⟨w₂⟩ := (hG.isDomain_piece j).connected ⟨p, hG.mem_piece j⟩ ⟨y, hy⟩
  let f₁ : T.induce (F i) →g T := (Embedding.induce (F i)).toHom
  let f₂ : T.induce (F j) →g T := (Embedding.induce (F j)).toHom
  let q₁ : T.Walk x p := w₁.toPath.1.map f₁
  let q₂ : T.Walk p y := w₂.toPath.1.map f₂
  have hq₁_path : q₁.IsPath := w₁.toPath.2.map Subtype.val_injective
  have hq₂_path : q₂.IsPath := w₂.toPath.2.map Subtype.val_injective
  have hq₁_supp : q₁.support = List.map f₁ w₁.toPath.1.support :=
    Walk.support_map f₁ w₁.toPath.1
  have hq₂_supp : q₂.support = List.map f₂ w₂.toPath.1.support :=
    Walk.support_map f₂ w₂.toPath.1
  have hq₁_mem : ∀ z ∈ q₁.support, z ∈ F i := by
    intro z hz
    rw [hq₁_supp] at hz
    rcases List.mem_map.mp hz with ⟨⟨u, hu⟩, _, rfl⟩
    exact hu
  have hq₂_mem : ∀ z ∈ q₂.support, z ∈ F j := by
    intro z hz
    rw [hq₂_supp] at hz
    rcases List.mem_map.mp hz with ⟨⟨u, hu⟩, _, rfl⟩
    exact hu
  have hnot_tail : p ∉ q₂.support.tail := by
    generalize q₂ = q at hq₂_path
    cases q with
    | nil => simp
    | cons _ _ =>
      have hnd := hq₂_path.support_nodup
      simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd ⊢
      exact hnd.1
  have hdisj : ∀ z ∈ q₁.support, z ∉ q₂.support.tail := by
    intro z hz1 hz2
    have hz2' : z ∈ q₂.support := List.mem_of_mem_tail hz2
    have hzij : z ∈ F i ∩ F j := ⟨hq₁_mem z hz1, hq₂_mem z hz2'⟩
    rw [hG.inter_eq_singleton hij, Set.mem_singleton_iff] at hzij
    rw [hzij] at hz2
    exact hnot_tail hz2
  have happ_path : (q₁.append q₂).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    exact ⟨hq₁_path.support_nodup, hq₂_path.support_nodup.tail, fun z hz1 w hw2 hzw ↦
      hdisj z hz1 (hzw ▸ hw2)⟩
  have hsingle_path : (Walk.cons hxy Walk.nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by
    simp [hxy.ne])
  have heq : (⟨q₁.append q₂, happ_path⟩ : T.Path x y) = ⟨Walk.cons hxy Walk.nil, hsingle_path⟩ :=
    (hT.isAcyclic.subsingleton_path x y).elim _ _
  have hlen : (q₁.append q₂).length = 1 := by
    have := congrArg (fun q : T.Path x y ↦ q.1.length) heq
    simpa using this
  rw [Walk.length_append] at hlen
  have hq₁_pos : 1 ≤ q₁.length := by
    cases q₁ with
    | nil => exact absurd rfl hxp
    | cons _ _ => simp
  have hq₂_pos : 1 ≤ q₂.length := by
    cases q₂ with
    | nil => exact absurd rfl hyp.symm
    | cons _ _ => simp
  omega

/-- For any non-gluing vertex `x ∈ F i \ {p}` in a tree gluing, `deg_D(x) = deg_{F i}(x)`
(`RegularTrees.tex:1100`). -/
theorem IsGluing.degIn_of_ne {T : SimpleGraph V} (hT : T.IsTree) {m : ℕ}
    {F : Fin m → Set V} {p : V} {D : Set V} (hG : IsGluing T F p D)
    {i : Fin m} {x : V} (hx : x ∈ F i) (hxp : x ≠ p) :
    degIn T D x = degIn T (F i) x := by
  symm
  refine degIn_eq_of_subset (hG.subset i) ?_
  rintro y ⟨hyN, hyD⟩
  have hy' : y ∈ ⋃ j, F j := hG.eq_iUnion ▸ hyD
  rcases Set.mem_iUnion.mp hy' with ⟨j, hyj⟩
  by_cases hyp : y = p
  · exact hyp ▸ hG.mem_piece i
  · by_cases hij : i = j
    · exact hij ▸ hyj
    · exact absurd hyN (hG.not_adj_of_ne_piece hT hij hx hxp hyj hyp)

/-- For any non-gluing vertex `x ∈ F i \ {p}` in a tree gluing,
`x ∈ ∂D ↔ x ∈ ∂(F i)`. -/
theorem IsGluing.mem_innerBoundary_iff_of_ne {T : SimpleGraph V} (hT : T.IsTree) {m : ℕ}
    {F : Fin m → Set V} {p : V} {D : Set V} (hG : IsGluing T F p D)
    {i : Fin m} {x : V} (hx : x ∈ F i) (hxp : x ≠ p) :
    x ∈ T.innerBoundary D ↔ x ∈ T.innerBoundary (F i) := by
  rw [mem_innerBoundary_iff, mem_innerBoundary_iff]
  refine ⟨fun ⟨_, y, hyD, hxy⟩ ↦ ⟨hx, y, fun hyi ↦ hyD (hG.subset i hyi), hxy⟩,
    fun ⟨_, y, hyi, hxy⟩ ↦ ⟨hG.subset i hx, y, fun hyD ↦ ?_, hxy⟩⟩
  have hy' : y ∈ ⋃ j, F j := hG.eq_iUnion ▸ hyD
  rcases Set.mem_iUnion.mp hy' with ⟨j, hyj⟩
  by_cases hyp : y = p
  · exact hyi (hyp ▸ hG.mem_piece i)
  · by_cases hij : i = j
    · exact hyi (hij ▸ hyj)
    · exact hG.not_adj_of_ne_piece hT hij hx hxp hyj hyp hxy

private theorem IsGluing.sum_boundaryFinset_sdiff_singleton [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V} (hG : IsGluing T F p D) :
    ∑ x ∈ boundaryFinset T hG.isDomain \ {p}, (degIn T D x - 1) =
      ∑ i : Fin m, ∑ x ∈ boundaryFinset T (hG.isDomain_piece i) \ {p}, (degIn T (F i) x - 1) := by
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun i ↦ boundaryFinset T (hG.isDomain_piece i) \ {p}) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_sdiff, mem_boundaryFinset, Finset.mem_singleton] at hxi hxj
    have hxij : x ∈ F i ∩ F j :=
      ⟨T.innerBoundary_subset (F i) hxi.1, T.innerBoundary_subset (F j) hxj.1⟩
    rw [hG.inter_eq_singleton hij, Set.mem_singleton_iff] at hxij
    exact hxi.2 hxij
  have hbiUnion : boundaryFinset T hG.isDomain \ {p} =
      Finset.univ.biUnion (fun i : Fin m ↦ boundaryFinset T (hG.isDomain_piece i) \ {p}) := by
    ext x
    simp only [Finset.mem_sdiff, mem_boundaryFinset, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxB, hxp⟩
      have hxD : x ∈ ⋃ i, F i := hG.eq_iUnion ▸ T.innerBoundary_subset D hxB
      rcases Set.mem_iUnion.mp hxD with ⟨i, hxi⟩
      exact ⟨i, (hG.mem_innerBoundary_iff_of_ne hT hxi hxp).mp hxB, hxp⟩
    · rintro ⟨i, hxBi, hxp⟩
      exact ⟨(hG.mem_innerBoundary_iff_of_ne hT (T.innerBoundary_subset (F i) hxBi) hxp).mpr hxBi,
        hxp⟩
  rw [hbiUnion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_sdiff, mem_boundaryFinset, Finset.mem_singleton] at hx
  rw [hG.degIn_of_ne hT (T.innerBoundary_subset (F i) hx.1) hx.2]

private theorem IsGluing.sum_tau_pieces_eq [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V} (hG : IsGluing T F p D) :
    ∑ i : Fin m, tau T (F i) =
      (∑ x ∈ boundaryFinset T hG.isDomain \ {p}, (degIn T D x - 1)) +
        ∑ i : Fin m, (degIn T (F i) p - 1) := by
  rw [hG.sum_boundaryFinset_sdiff_singleton hT, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tau_eq_sum_boundaryFinset (hG.isDomain_piece i)]
  have hp_mem : p ∈ boundaryFinset T (hG.isDomain_piece i) :=
    (mem_boundaryFinset T (hG.isDomain_piece i)).mpr (hG.mem_innerBoundary_piece i)
  have hs := Finset.add_sum_erase (boundaryFinset T (hG.isDomain_piece i))
    (fun x ↦ degIn T (F i) x - 1) hp_mem
  rw [← Finset.sdiff_singleton_eq_erase] at hs
  omega

private theorem IsGluing.sum_degIn_sub_one_add_card {G : SimpleGraph V} {m : ℕ}
    {F : Fin m → Set V} {p : V} {D : Set V} (hG : IsGluing G F p D) :
    (∑ i : Fin m, (degIn G (F i) p - 1)) + m = degIn G D p := by
  calc
    (∑ i : Fin m, (degIn G (F i) p - 1)) + m
      = (∑ i : Fin m, (degIn G (F i) p - 1)) + ∑ _i : Fin m, 1 := by simp
    _ = ∑ i : Fin m, ((degIn G (F i) p - 1) + 1) := (Finset.sum_add_distrib).symm
    _ = ∑ i : Fin m, degIn G (F i) p := Finset.sum_congr rfl fun i _ ↦ by
      have hpos := degIn_pos_of_isDomain (hG.isDomain_piece i) (hG.two_le_ncard_piece i)
        (hG.mem_piece i)
      omega
    _ = degIn G D p := hG.degIn_gluingVertex.symm

/-- **Proposition (`\label{prop:tau-gluing}`, case `p ∈ ∂D`)**:
if `p ∈ ∂D`, then `τ(D) = ∑ i, τ(F i) + (m - 1)`. -/
theorem IsGluing.tau_eq_of_mem_innerBoundary {T : SimpleGraph V} (hT : T.IsTree) {m : ℕ}
    {F : Fin m → Set V} {p : V} {D : Set V} (hG : IsGluing T F p D)
    (hp : p ∈ T.innerBoundary D) :
    tau T D = (∑ i : Fin m, tau T (F i)) + (m - 1) := by
  classical
  have hp_mem : p ∈ boundaryFinset T hG.isDomain :=
    (mem_boundaryFinset T hG.isDomain).mpr hp
  have htauD : tau T D =
      (∑ x ∈ boundaryFinset T hG.isDomain \ {p}, (degIn T D x - 1)) + (degIn T D p - 1) := by
    rw [tau_eq_sum_boundaryFinset hG.isDomain]
    have hs := Finset.add_sum_erase (boundaryFinset T hG.isDomain)
      (fun x ↦ degIn T D x - 1) hp_mem
    rw [← Finset.sdiff_singleton_eq_erase] at hs
    omega
  have hsum := hG.sum_tau_pieces_eq hT
  have hdeg := hG.sum_degIn_sub_one_add_card
  have hm := hG.two_le
  omega

/-- **Proposition (`\label{prop:tau-gluing}`, case `p ∉ ∂D`, natural-number form)**:
if `p ∉ ∂D`, then `τ(D) + (d - m) = ∑ i, τ(F i)`. -/
theorem IsGluing.tau_add_sub_of_notMem_innerBoundary {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) {m : ℕ} {F : Fin m → Set V} {p : V}
    {D : Set V} (hG : IsGluing T F p D) (hp : p ∉ T.innerBoundary D) :
    tau T D + (d - m) = ∑ i : Fin m, tau T (F i) := by
  classical
  have hp_notMem : p ∉ boundaryFinset T hG.isDomain := by
    rwa [mem_boundaryFinset]
  have hsdiff : boundaryFinset T hG.isDomain \ {p} = boundaryFinset T hG.isDomain := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hp_notMem]
  have htauD : tau T D = ∑ x ∈ boundaryFinset T hG.isDomain \ {p}, (degIn T D x - 1) := by
    rw [hsdiff, tau_eq_sum_boundaryFinset hG.isDomain]
  have hsum := hG.sum_tau_pieces_eq hT
  have hdeg := hG.sum_degIn_sub_one_add_card
  have hdegD : degIn T D p = d :=
    degIn_eq_of_notMem_innerBoundary_of_isRegularOfDegree hreg hG.mem_domain hp
  have hle : m ≤ d := hG.le_degree hreg
  omega

/-- **Proposition (`\label{prop:tau-gluing}`, combined `ℤ`-form, `RegularTrees.tex:1088-1095`)**:
`τ(D) = ∑ i, τ(F i) + (m - 1)` if `p ∈ ∂D`, and `τ(D) = ∑ i, τ(F i) - (d - m)` if `p ∉ ∂D`. -/
theorem IsGluing.tau_int_eq {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) {m : ℕ} {F : Fin m → Set V} {p : V}
    {D : Set V} (hG : IsGluing T F p D) :
    let _ := Classical.propDecidable (p ∈ T.innerBoundary D)
    (tau T D : ℤ) =
      if p ∈ T.innerBoundary D then
        (∑ i : Fin m, (tau T (F i) : ℤ)) + ((m : ℤ) - 1)
      else
        (∑ i : Fin m, (tau T (F i) : ℤ)) - ((d : ℤ) - m) := by
  dsimp only
  split_ifs with hp
  · have hnat := hG.tau_eq_of_mem_innerBoundary hT hp
    have hm1 : 1 ≤ m := by have := hG.two_le; omega
    have hcast : (tau T D : ℤ) = ((∑ i : Fin m, tau T (F i)) + (m - 1) : ℕ) := by
      exact_mod_cast hnat
    push_cast [hm1] at hcast
    exact hcast
  · have hnat := hG.tau_add_sub_of_notMem_innerBoundary hT hreg hp
    have hle : m ≤ d := hG.le_degree hreg
    have hcast : ((tau T D + (d - m) : ℕ) : ℤ) = ((∑ i : Fin m, tau T (F i) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast [hle] at hcast
    linarith

/-- **Corollary (`\label{cor:gluing-optimal}` (i))**: when `p ∈ ∂D`, the glued domain `D` is
optimal if and only if `∑ i, τ(F i) + (m - 1) ≤ d - 2`. -/
theorem IsGluing.isOptimalDomain_iff_of_mem_innerBoundary {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V} (hG : IsGluing T F p D)
    (hp : p ∈ T.innerBoundary D) :
    IsOptimalDomain T D ↔ (∑ i : Fin m, tau T (F i)) + (m - 1) ≤ d - 2 := by
  rw [isOptimalDomain_iff_tau_le hT hreg hd hG.isDomain hG.two_le_ncard,
    hG.tau_eq_of_mem_innerBoundary hT hp]

/-- **Corollary (`\label{cor:gluing-optimal}` (ii))**: when `p ∉ ∂D`, the glued domain `D` is
optimal if and only if `∑ i, τ(F i) - (d - m) ≤ d - 2` (in `ℤ`). -/
theorem IsGluing.isOptimalDomain_iff_of_notMem_innerBoundary {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V} (hG : IsGluing T F p D)
    (hp : p ∉ T.innerBoundary D) :
    IsOptimalDomain T D ↔
      (∑ i : Fin m, (tau T (F i) : ℤ)) - ((d : ℤ) - m) ≤ (d : ℤ) - 2 := by
  rw [isOptimalDomain_iff_tau_le hT hreg hd hG.isDomain hG.two_le_ncard]
  have hnat := hG.tau_add_sub_of_notMem_innerBoundary hT hreg hp
  have hle : m ≤ d := hG.le_degree hreg
  have hcast : ((tau T D + (d - m) : ℕ) : ℤ) = ((∑ i : Fin m, tau T (F i) : ℕ) : ℤ) := by
    exact_mod_cast hnat
  push_cast [hle] at hcast
  constructor
  · intro hopt
    have hopt_z : (tau T D : ℤ) ≤ ((d - 2 : ℕ) : ℤ) := by exact_mod_cast hopt
    rw [Nat.cast_sub hd, Nat.cast_ofNat] at hopt_z
    linarith
  · intro hopt_z
    have htau_z : (tau T D : ℤ) ≤ ((d - 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hd, Nat.cast_ofNat]
      linarith
    exact_mod_cast htau_z

/-- **Corollary (`\label{cor:gluing-optimal}`, combined, `RegularTrees.tex:1128-1141`)**:
characterization of optimality for a glued domain `D`. -/
theorem IsGluing.isOptimalDomain_iff {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V} (hG : IsGluing T F p D) :
    IsOptimalDomain T D ↔
      (p ∈ T.innerBoundary D ∧ (∑ i : Fin m, tau T (F i)) + (m - 1) ≤ d - 2) ∨
      (p ∉ T.innerBoundary D ∧
        (∑ i : Fin m, (tau T (F i) : ℤ)) - ((d : ℤ) - m) ≤ (d : ℤ) - 2) := by
  by_cases hp : p ∈ T.innerBoundary D
  · simp only [hp, true_and, not_true_eq_false, false_and, or_false]
    exact hG.isOptimalDomain_iff_of_mem_innerBoundary hT hreg hd hp
  · simp only [hp, false_and, not_false_eq_true, true_and, false_or]
    exact hG.isOptimalDomain_iff_of_notMem_innerBoundary hT hreg hd hp

/-- **Full-subdomain gluing (`RegularTrees.tex:1143-1153`, case `p ∈ ∂D`)**: if every glued
piece `F i` is a full domain and `p ∈ ∂D`, then `τ(D) = m - 1`, `R(D) = {p}`, and `D` is
optimal. -/
theorem IsGluing.of_forall_isFullDomain_mem {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V} (hG : IsGluing T F p D)
    (hfull : ∀ i, IsFullDomain T (F i)) (hp : p ∈ T.innerBoundary D) :
    tau T D = m - 1 ∧ residualBoundary T D = {p} ∧ IsOptimalDomain T D := by
  have htau_zero : ∀ i : Fin m, tau T (F i) = 0 := fun i ↦
    (tau_eq_zero_iff_isFullDomain (hG.isDomain_piece i) (hG.two_le_ncard_piece i)).mpr (hfull i)
  have htau : tau T D = m - 1 := by
    rw [hG.tau_eq_of_mem_innerBoundary hT hp]
    simp [htau_zero]
  have hdeg_ge : 2 ≤ degIn T D p := by
    calc
      2 ≤ m := hG.two_le
      _ = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, degIn T (F i) p := Finset.sum_le_sum fun i _ ↦
        degIn_pos_of_isDomain (hG.isDomain_piece i) (hG.two_le_ncard_piece i) (hG.mem_piece i)
      _ = degIn T D p := hG.degIn_gluingVertex.symm
  have hR : residualBoundary T D = {p} := by
    ext x
    simp only [Set.mem_singleton_iff, mem_residualBoundary_iff]
    constructor
    · rintro ⟨hxB, hx2⟩
      by_contra hxp
      have hxD : x ∈ ⋃ i, F i := hG.eq_iUnion ▸ T.innerBoundary_subset D hxB
      rcases Set.mem_iUnion.mp hxD with ⟨i, hxi⟩
      have hxBi : x ∈ T.innerBoundary (F i) := (hG.mem_innerBoundary_iff_of_ne hT hxi hxp).mp hxB
      have hdeg_eq : degIn T D x = degIn T (F i) x := hG.degIn_of_ne hT hxi hxp
      have hxR : x ∈ residualBoundary T (F i) := mem_residualBoundary_iff.mpr ⟨hxBi, hdeg_eq ▸ hx2⟩
      rw [(hfull i).residualBoundary_empty] at hxR
      exact hxR
    · rintro rfl
      exact ⟨hp, hdeg_ge⟩
  have hopt : IsOptimalDomain T D := by
    refine isOptimalDomain_of_ncard_residualBoundary_eq_one hT hreg hd hG.isDomain
      hG.two_le_ncard ?_
    rw [hR, Set.ncard_singleton]
  exact ⟨htau, hR, hopt⟩

/-- **Full-subdomain gluing (`RegularTrees.tex:1143-1153`, case `p ∉ ∂D`)**: if every glued
piece `F i` is a full domain and `p ∉ ∂D`, then `m = d`, `τ(D) = 0`, `D` is full, and `D` is
optimal. -/
theorem IsGluing.of_forall_isFullDomain_notMem {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V} (hG : IsGluing T F p D)
    (hfull : ∀ i, IsFullDomain T (F i)) (hp : p ∉ T.innerBoundary D) :
    m = d ∧ tau T D = 0 ∧ IsFullDomain T D ∧ IsOptimalDomain T D := by
  have hdeg_one : ∀ i : Fin m, degIn T (F i) p = 1 := fun i ↦ by
    have hpL : p ∈ leafBoundary T (F i) :=
      (hfull i).innerBoundary_eq_leafBoundary ▸ hG.mem_innerBoundary_piece i
    exact (mem_leafBoundary_iff.mp hpL).2
  have hm_eq : m = d := by
    have hdegD : degIn T D p = d :=
      degIn_eq_of_notMem_innerBoundary_of_isRegularOfDegree hreg hG.mem_domain hp
    rw [hG.degIn_gluingVertex] at hdegD
    simp only [hdeg_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hdegD
    exact hdegD
  have htau_zero : ∀ i : Fin m, tau T (F i) = 0 := fun i ↦
    (tau_eq_zero_iff_isFullDomain (hG.isDomain_piece i) (hG.two_le_ncard_piece i)).mpr (hfull i)
  have htau : tau T D = 0 := by
    have h := hG.tau_add_sub_of_notMem_innerBoundary hT hreg hp
    simp only [htau_zero, Finset.sum_const_zero, hm_eq, Nat.sub_self, add_zero] at h
    exact h
  have hfullD : IsFullDomain T D :=
    (tau_eq_zero_iff_isFullDomain hG.isDomain hG.two_le_ncard).mp htau
  have hopt : IsOptimalDomain T D := isOptimalDomain_of_isFullDomain hT hreg hd hfullD
  exact ⟨hm_eq, htau, hfullD, hopt⟩

/-- **Lemma (`\label{lem:full-no-boundary-gluing}`, `RegularTrees.tex:1169-1180`)**: a full domain
cannot be written as a nontrivial gluing of domains along a boundary vertex `p ∈ ∂D`. -/
theorem IsFullDomain.not_isGluing_of_mem_innerBoundary {T : SimpleGraph V}
    {m : ℕ} {F : Fin m → Set V} {p : V} {D : Set V}
    (hfull : IsFullDomain T D) (hG : IsGluing T F p D) (hp : p ∈ T.innerBoundary D) : False := by
  have hdeg_ge : m ≤ degIn T D p := by
    rw [hG.degIn_gluingVertex]
    calc
      m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, degIn T (F i) p :=
        Finset.sum_le_sum fun i _ ↦
          degIn_pos_of_isDomain (hG.isDomain_piece i) (hG.two_le_ncard_piece i) (hG.mem_piece i)
  have hpL : p ∈ leafBoundary T D := hfull.innerBoundary_eq_leafBoundary ▸ hp
  have hdeg1 : degIn T D p = 1 := (mem_leafBoundary_iff.mp hpL).2
  have hm2 : 2 ≤ m := hG.two_le
  omega

end GluingTheorems

end Papers.arxiv_2604_18769
