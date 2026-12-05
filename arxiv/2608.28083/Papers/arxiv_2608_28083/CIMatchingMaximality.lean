module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Rinaldo, Francesco Romeo,
   "Diagonal F-threshold of binomial edge ideals", arXiv:2608.28083,
   https://arxiv.org/abs/2608.28083. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28083/README.md.
-/

public import Papers.arxiv_2608_28083.CIMatchings
public import Papers.arxiv_2608_28083.IndepAndMatching
public import Papers.arxiv_2608_28083.Cycles

import Mathlib.Tactic.FinCases

/-!
# `CI`-Matching Maximality, Reductions, Enlargement Criterion, and Examples

Formalization in Lean with standard axioms of `Bounds.tex` (lines 41–215) and Eqs.
`\label{eq:2nbg}`–`\label{eq:bounds}` (`Introduction.tex`, lines 52–57):
- Basic properties of `L`- and `R`-maximality, attainment, and $c_G(\mathfrak{m}) \le 2n - b(G)$.
- Example `\label{exa:equi}`, Lemma `\label{lem:notred}`, sequential reduction, and errata
  counterexamples for the literal reduction algorithm (`P_3` collision, `C_4` fixed point).
- Whisker lemma and simultaneous free-vertex coverage (`\label{rem:Lmax}`).
- Lemma `\label{lem:LRmax}` (with `[Nontrivial V]` and `K_1` witness), enlargement
  (`\label{rmk:alg}`), Proposition `\label{prop:eq}`, sharp repair `cor_LR_repair` and `P_3`
  refutation of literal `\label{cor:LR}`, bipartite graphs, and `C_5` (refuting `Bounds.tex:193`).

## Main declarations

- `Papers.arxiv_2608_28083.CIMatching.isRMaximal_iff_two_mul_card_sub_le`,
  `Papers.arxiv_2608_28083.CIMatching.isRMaximal_iff_bVal_eq_cliqueMatchingNumber`,
  `Papers.arxiv_2608_28083.exists_isLMaximal`,
  `Papers.arxiv_2608_28083.exists_isRMaximal`,
  `Papers.arxiv_2608_28083.diagFThreshold_le_two_mul_card_sub_cliqueMatchingNumber`.
- `Papers.arxiv_2608_28083.exaEquiGraph`, `Papers.arxiv_2608_28083.exaEquiP`,
  `Papers.arxiv_2608_28083.exaEquiP'`.
- `Papers.arxiv_2608_28083.not_isReduced_of_exists_unique_neighbor_in_A`,
  `Papers.arxiv_2608_28083.exists_equiv_forall_unique_neighbor_false`,
  `Papers.arxiv_2608_28083.algorithm_simultaneous_conflict_pathGraph_three`,
  `Papers.arxiv_2608_28083.algorithm_fixedPoint_not_isReduced_cycleGraph_four`.
- `Papers.arxiv_2608_28083.exists_isLMaximal_mem_verts_of_whisker`,
  `Papers.arxiv_2608_28083.not_mem_verts_and_free_mem_A_of_two_whiskers`,
  `Papers.arxiv_2608_28083.exists_isLMaximal_forall_free_mem_verts`.
- `Papers.arxiv_2608_28083.not_isRMaximal_of_isLMaximal_of_aVal_pos`,
  `Papers.arxiv_2608_28083.IsEnlargedCliqueMatching`,
  `Papers.arxiv_2608_28083.enlarged_compl_subset_A_iff_eq`,
  `Papers.arxiv_2608_28083.cor_LR_repair`,
  `Papers.arxiv_2608_28083.not_exists_isLMaximal_and_isRMaximal_pathGraph_three`.
- `Papers.arxiv_2608_28083.cliqueMatchingNumber_eq_two_mul_matchingNum_of_isBipartite`,
  `Papers.arxiv_2608_28083.diagFThreshold_bipartite_eq_two_mul_card_sub_cliqueMatchingNumber`,
  `Papers.arxiv_2608_28083.exists_isLMaximal_and_isRMaximal_cycleGraph_five`.

## Notes

- `Bounds.tex` (131–133, `\label{lem:LRmax}`): tacitly assumes `Nontrivial V` (at least two
  vertices so every vertex has a neighbor; `k1_isLMaximal_isRMaximal_aVal_pos` notes the `K_1`
  boundary case).
-/

public section

namespace Papers.arxiv_2608_28083

/-! ### Private Combinatorial Helpers -/

section Helpers

private theorem isClique_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : G.IsClique (({u, v} : Finset V) : Set V) := by
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [False.elim (hxy rfl), h, h.symm, False.elim (hxy rfl)]

theorem isCliqueMatching_of_fin {n : ℕ} {G : SimpleGraph (Fin n)}
    (B : Finset (Finset (Fin n)))
    (h1 : ∀ C ∈ B, (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧ 2 ≤ C.card)
    (h2 : ∀ C₁ ∈ B, ∀ C₂ ∈ B, C₁ ≠ C₂ → Disjoint C₁ C₂) : IsCliqueMatching G B :=
  ⟨fun C hC ↦ ⟨fun x hx y hy hxy ↦ (h1 C hC).1 x hx y hy hxy, (h1 C hC).2⟩,
   fun C₁ h₁ C₂ h₂ hne ↦ h2 C₁ h₁ C₂ h₂ hne⟩

theorem no_edge_of_fin {n : ℕ} {G : SimpleGraph (Fin n)}
    (A : Finset (Fin n)) (B : Finset (Finset (Fin n)))
    (h : ∀ a ∈ A, ∀ C ∈ B, ∀ b ∈ C, ¬ G.Adj a b) :
    ∀ a ∈ A, ∀ b ∈ cliqueMatchingVerts B, ¬ G.Adj a b := fun a ha b hb ↦ by
  obtain ⟨C, hC, hbC⟩ := mem_cliqueMatchingVerts.mp hb
  exact h a ha C hC b hbC

private theorem adj_and_eq_of_neighborSet_eq_singleton {V : Type*} {G : SimpleGraph V} {v w : V}
    (hfree : G.neighborSet w = {v}) : G.Adj v w ∧ (∀ x, G.Adj w x → x = v) ∧ v ≠ w := by
  have hwv : G.Adj w v := (SimpleGraph.mem_neighborSet G w v).mp (by rw [hfree]; simp)
  have huniq : ∀ x, G.Adj w x → x = v := fun x hx ↦ by
    have hx' : x ∈ G.neighborSet w := (SimpleGraph.mem_neighborSet G w x).mpr hx
    rwa [hfree, Set.mem_singleton_iff] at hx'
  exact ⟨hwv.symm, huniq, hwv.symm.ne⟩

private theorem aVal_eq {V : Type*} {G : SimpleGraph V} (P : CIMatching G) :
    P.aVal = P.A.card := rfl

private theorem bVal_eq {V : Type*} {G : SimpleGraph V} (P : CIMatching G) :
    P.bVal = cliqueMatchingSize P.B := rfl

end Helpers

/-! ### 1. Basic Maximality Properties and `b(G)` Upper Bound (`Bounds.tex:41-51`) -/

section BasicMaximality

theorem CIMatching.Equiv.refl {V : Type*} {G : SimpleGraph V} (P : CIMatching G) : P.Equiv P :=
  (CIMatching.equiv_iff).mpr rfl

theorem CIMatching.Equiv.symm {V : Type*} {G : SimpleGraph V} {P Q : CIMatching G}
    (h : P.Equiv Q) : Q.Equiv P :=
  (CIMatching.equiv_iff).mpr ((CIMatching.equiv_iff).mp h).symm

theorem CIMatching.Equiv.trans {V : Type*} {G : SimpleGraph V} {P Q R : CIMatching G}
    (h₁ : P.Equiv Q) (h₂ : Q.Equiv R) : P.Equiv R :=
  (CIMatching.equiv_iff).mpr (((CIMatching.equiv_iff).mp h₁).trans ((CIMatching.equiv_iff).mp h₂))

/-- For any `CI`-matching `P` on a finite graph, `P.bVal ≤ cliqueMatchingNumber G`. -/
theorem CIMatching.bVal_le_cliqueMatchingNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : CIMatching G) : P.bVal ≤ cliqueMatchingNumber G :=
  cliqueMatchingSize_le_cliqueMatchingNumber P.cliqueMatching

/-- Equivalence between `P.IsRMaximal` and minimizing `2 * Fintype.card V - P.bVal`
(`Bounds.tex:45`). -/
theorem CIMatching.isRMaximal_iff_two_mul_card_sub_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : CIMatching G) :
    P.IsRMaximal ↔
      ∀ P' : CIMatching G, 2 * Fintype.card V - P.bVal ≤ 2 * Fintype.card V - P'.bVal := by
  rw [CIMatching.isRMaximal_iff]
  have hP := P.aVal_add_bVal_le_card
  exact ⟨fun h P' ↦ by have := h P'; omega,
    fun h P' ↦ by have := h P'; have := P'.aVal_add_bVal_le_card; omega⟩

/-- A `CI`-matching `P` on a finite graph is `R`-maximal iff `P.bVal = cliqueMatchingNumber G`. -/
theorem CIMatching.isRMaximal_iff_bVal_eq_cliqueMatchingNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} (P : CIMatching G) :
    P.IsRMaximal ↔ P.bVal = cliqueMatchingNumber G := by
  rw [CIMatching.isRMaximal_iff]
  refine ⟨fun h ↦ le_antisymm P.bVal_le_cliqueMatchingNumber ?_,
    fun h P' ↦ P'.bVal_le_cliqueMatchingNumber.trans_eq h.symm⟩
  obtain ⟨Q, hQ, hQcard⟩ := exists_isCliqueMatching_cliqueMatchingNumber G
  simpa [hQcard] using h (CIMatching.ofCliqueMatching G hQ)

/-- Every finite graph admits an `L`-maximal `CI`-matching. -/
theorem exists_isLMaximal {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ P : CIMatching G, P.IsLMaximal := by
  let _ : Fintype V := Fintype.ofFinite V
  let S : Set ℕ := {m : ℕ | ∃ P : CIMatching G, 2 * P.aVal + P.bVal = m}
  have hne : S.Nonempty := ⟨0, CIMatching.empty G, by
    change 2 * (∅ : Finset V).card + cliqueMatchingSize (∅ : Finset (Finset V)) = 0; simp⟩
  have hbdd : BddAbove S := ⟨2 * Fintype.card V, by
    rintro _ ⟨P, rfl⟩; have := P.aVal_add_bVal_le_card; omega⟩
  obtain ⟨P, hP⟩ := Nat.sSup_mem hne hbdd
  refine ⟨P, (CIMatching.isLMaximal_iff).mpr fun P' ↦ ?_⟩
  have hle : 2 * P'.aVal + P'.bVal ≤ sSup S := le_csSup hbdd ⟨P', rfl⟩
  omega

/-- Every finite graph admits an `R`-maximal `CI`-matching. -/
theorem exists_isRMaximal {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ P : CIMatching G, P.IsRMaximal := by
  obtain ⟨Q, hQ, hQcard⟩ := exists_isCliqueMatching_cliqueMatchingNumber G
  exact ⟨CIMatching.ofCliqueMatching G hQ,
    (CIMatching.isRMaximal_iff_bVal_eq_cliqueMatchingNumber _).mpr hQcard⟩

/-- Remark (`Bounds.tex:49-51`): a clique matching of size `b(G)` yields an `R`-maximal
`CI`-matching. -/
theorem isRMaximal_ofCliqueMatching_of_eq_cliqueMatchingNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} {Q : Finset (Finset V)} (hQ : IsCliqueMatching G Q)
    (hcard : cliqueMatchingSize Q = cliqueMatchingNumber G) :
    (CIMatching.ofCliqueMatching G hQ).IsRMaximal :=
  (CIMatching.isRMaximal_iff_bVal_eq_cliqueMatchingNumber _).mpr hcard

/-- Upper bound on `diagNu` in terms of `b(G)`:
`diagNu G K k ≤ (2 * Fintype.card V - cliqueMatchingNumber G) * (k - 1)` (`Introduction.tex:52`). -/
theorem diagNu_le_two_mul_card_sub_cliqueMatchingNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ (2 * Fintype.card V - cliqueMatchingNumber G) * (k - 1) := by
  obtain ⟨Q, hQ, hQcard⟩ := exists_isCliqueMatching_cliqueMatchingNumber G
  simpa [hQcard] using diagNu_le_two_mul_card_sub_bVal (CIMatching.ofCliqueMatching G hQ) K hk

/-- Upper bound `\label{eq:2nbg}` (`Introduction.tex:52`):
`diagFThreshold G K ≤ 2 * Fintype.card V - cliqueMatchingNumber G`. -/
theorem diagFThreshold_le_two_mul_card_sub_cliqueMatchingNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤ 2 * (Fintype.card V : ℝ) - (cliqueMatchingNumber G : ℝ) := by
  obtain ⟨Q, hQ, hQcard⟩ := exists_isCliqueMatching_cliqueMatchingNumber G
  simpa [hQcard] using diagFThreshold_le_two_mul_card_sub_bVal (CIMatching.ofCliqueMatching G hQ) K

/-- Two-sided general bounds `\label{eq:bounds}` (`Introduction.tex:56`):
`Fintype.card V ≤ diagFThreshold G K ≤ 2 * Fintype.card V - cliqueMatchingNumber G`. -/
theorem card_le_and_diagFThreshold_le_two_mul_card_sub_cliqueMatchingNumber {V : Type*}
    [Fintype V] (G : SimpleGraph V) (K : Type*) [CommRing K] [Nontrivial K] :
    (Fintype.card V : ℝ) ≤ diagFThreshold G K ∧
      diagFThreshold G K ≤ 2 * (Fintype.card V : ℝ) - (cliqueMatchingNumber G : ℝ) :=
  ⟨card_le_diagFThreshold G K, diagFThreshold_le_two_mul_card_sub_cliqueMatchingNumber G K⟩

end BasicMaximality

/-! ### 2. Example `\label{exa:equi}` (`Bounds.tex:53-69`) -/

section ExaEqui

/-- The `6`-vertex graph of Example `\label{exa:equi}` (`Bounds.tex:54-69`), with cutpoint `0`,
triangles `{0, 1, 2}` and `{0, 3, 4}`, and whisker `{0, 5}`. -/
@[expose] def exaEquiGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

@[simp]
theorem exaEquiGraph_adj (u v : Fin 6) :
    exaEquiGraph.Adj u v ↔
      (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) :=
  Iff.rfl

/-- Decidable adjacency for `exaEquiGraph`. -/
local instance instDecidableRelExaEquiGraphAdj : DecidableRel exaEquiGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (exaEquiGraph_adj u v)

/-- The `CI`-matching `P = ({5}, {{1, 2}, {3, 4}})` in Example `\label{exa:equi}`. -/
@[expose] noncomputable def exaEquiP : CIMatching exaEquiGraph where
  A := {5}
  B := {{1, 2}, {3, 4}}
  indep := by simp
  cliqueMatching := isCliqueMatching_of_fin _ (by decide) (by decide)
  no_edge := no_edge_of_fin _ _ (by decide)

@[simp] theorem exaEquiP_A : exaEquiP.A = {5} := rfl
@[simp] theorem exaEquiP_B : exaEquiP.B = {{1, 2}, {3, 4}} := rfl

/-- The equivalent reduced `CI`-matching `P' = (∅, {{1, 2}, {3, 4}, {0, 5}})` in Example
`\label{exa:equi}`. -/
@[expose] noncomputable def exaEquiP' : CIMatching exaEquiGraph :=
  CIMatching.ofCliqueMatching exaEquiGraph
    (isCliqueMatching_of_fin ({{1, 2}, {3, 4}, {0, 5}} : Finset (Finset (Fin 6)))
      (by decide) (by decide))

@[simp] theorem exaEquiP'_A : exaEquiP'.A = ∅ := rfl
@[simp] theorem exaEquiP'_B : exaEquiP'.B = {{1, 2}, {3, 4}, {0, 5}} := rfl

theorem exaEquiP_aVal : exaEquiP.aVal = 1 := by rw [aVal_eq, exaEquiP_A]; decide

theorem exaEquiP_bVal : exaEquiP.bVal = 4 := by
  rw [bVal_eq, cliqueMatchingSize_eq_sum exaEquiP.cliqueMatching.2, exaEquiP_B,
    Finset.sum_pair (by decide)]
  decide

theorem exaEquiP'_aVal : exaEquiP'.aVal = 0 := by rw [aVal_eq, exaEquiP'_A]; decide

theorem exaEquiP'_bVal : exaEquiP'.bVal = 6 := by
  rw [bVal_eq, cliqueMatchingSize_eq_sum exaEquiP'.cliqueMatching.2, exaEquiP'_B,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  decide

theorem exaEquiP_equiv_exaEquiP' : exaEquiP.Equiv exaEquiP' := by
  rw [CIMatching.equiv_iff, exaEquiP_aVal, exaEquiP_bVal, exaEquiP'_aVal, exaEquiP'_bVal]

theorem not_isReduced_exaEquiP : ¬ exaEquiP.IsReduced := by
  rw [CIMatching.isReduced_iff]; push Not
  exact ⟨exaEquiP', exaEquiP_equiv_exaEquiP', by rw [exaEquiP_bVal, exaEquiP'_bVal]; omega⟩

theorem isReduced_exaEquiP' : exaEquiP'.IsReduced := by
  rw [CIMatching.isReduced_iff]; intro Q _
  have hQ := Q.aVal_add_bVal_le_card; rw [Fintype.card_fin] at hQ
  rw [exaEquiP'_bVal]; omega

end ExaEqui

/-! ### 3. Lemma `\label{lem:notred}`, Reduction, and Algorithm Errata (`Bounds.tex:75-97`) -/

section ReductionLemma

/-- Single-step reduction of Lemma `\label{lem:notred}`: `P' = (P.A.erase w, insert {v, w} P.B)`. -/
noncomputable def CIMatching.reduceStep {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : CIMatching G) {v w : V} (hv : v ∉ P.verts) (hw : w ∈ P.A)
    (huniq : ∀ a ∈ P.A, G.Adj v a ↔ a = w) : CIMatching G where
  A := P.A.erase w
  B := insert {v, w} P.B
  indep := P.indep.mono (Finset.coe_subset.mpr (Finset.erase_subset w P.A))
  cliqueMatching := by
    have hvw : G.Adj v w := (huniq w hw).mpr rfl
    have hdisj : Disjoint ({v, w} : Finset V) (cliqueMatchingVerts P.B) := by
      refine Finset.disjoint_left.mpr fun x hx hxB ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv (P.cliqueMatchingVerts_subset_verts hxB)
      · exact Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts hw hxB
    exact P.cliqueMatching.insert (isClique_pair hvw) (by rw [Finset.card_pair hvw.ne]) hdisj
  no_edge := by
    intro a ha b hb hadj
    have haA : a ∈ P.A := Finset.mem_of_mem_erase ha
    obtain ⟨C, hC, hbC⟩ := mem_cliqueMatchingVerts.mp hb
    rcases Finset.mem_insert.mp hC with rfl | hCB
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hbC
      rcases hbC with rfl | rfl
      · exact Finset.ne_of_mem_erase ha ((huniq a haA).mp hadj.symm)
      · exact P.indep haA hw (Finset.ne_of_mem_erase ha) hadj
    · exact P.no_edge a haA b (mem_cliqueMatchingVerts.mpr ⟨C, hCB, hbC⟩) hadj

theorem CIMatching.reduceStep_aVal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : CIMatching G) {v w : V} (hv : v ∉ P.verts) (hw : w ∈ P.A)
    (huniq : ∀ a ∈ P.A, G.Adj v a ↔ a = w) :
    (P.reduceStep hv hw huniq).aVal = P.aVal - 1 :=
  Finset.card_erase_of_mem hw

theorem CIMatching.reduceStep_bVal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : CIMatching G) {v w : V} (hv : v ∉ P.verts) (hw : w ∈ P.A)
    (huniq : ∀ a ∈ P.A, G.Adj v a ↔ a = w) :
    (P.reduceStep hv hw huniq).bVal = P.bVal + 2 := by
  have hvw : G.Adj v w := (huniq w hw).mpr rfl
  have hdisj : Disjoint ({v, w} : Finset V) (cliqueMatchingVerts P.B) := by
    refine Finset.disjoint_left.mpr fun x hx hxB ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv (P.cliqueMatchingVerts_subset_verts hxB)
    · exact Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts hw hxB
  change cliqueMatchingSize (insert {v, w} P.B) = P.bVal + 2
  rw [cliqueMatchingSize_insert hdisj, Finset.card_pair hvw.ne, bVal_eq, add_comm]

theorem CIMatching.reduceStep_equiv {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : CIMatching G) {v w : V} (hv : v ∉ P.verts) (hw : w ∈ P.A)
    (huniq : ∀ a ∈ P.A, G.Adj v a ↔ a = w) :
    P.Equiv (P.reduceStep hv hw huniq) := by
  rw [CIMatching.equiv_iff, P.reduceStep_aVal hv hw huniq, P.reduceStep_bVal hv hw huniq]
  have hpos : 1 ≤ P.aVal := Finset.card_pos.mpr ⟨w, hw⟩
  omega

/-- Lemma `\label{lem:notred}` (`Bounds.tex:75-84`): if `v ∉ P.verts` has a unique neighbor
`w ∈ P.A`, then `P` is not reduced. -/
theorem not_isReduced_of_exists_unique_neighbor_in_A {V : Type*} {G : SimpleGraph V}
    {P : CIMatching G} {v w : V} (hv : v ∉ P.verts) (hw : w ∈ P.A)
    (huniq : ∀ a ∈ P.A, G.Adj v a ↔ a = w) : ¬ P.IsReduced := by
  classical
  rw [CIMatching.isReduced_iff]; push Not
  refine ⟨P.reduceStep hv hw huniq, P.reduceStep_equiv hv hw huniq, ?_⟩
  rw [P.reduceStep_bVal hv hw huniq]; omega

/-- `Finset` cardinality form of Lemma `\label{lem:notred}` (`Bounds.tex:75-84`). -/
theorem not_isReduced_of_filter_adj_card_eq_one {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : CIMatching G} {v : V} (hv : v ∉ P.verts)
    (hcard : (P.A.filter (G.Adj v)).card = 1) : ¬ P.IsReduced := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hmem : w ∈ P.A.filter (G.Adj v) := by rw [hw]; exact Finset.mem_singleton_self w
  refine not_isReduced_of_exists_unique_neighbor_in_A hv (Finset.mem_filter.mp hmem).1
    fun a ha ↦ ?_
  have hiff : a ∈ P.A.filter (G.Adj v) ↔ a = w := by rw [hw, Finset.mem_singleton]
  simpa [Finset.mem_filter, ha] using hiff

/-- Terminating sequential reduction via Lemma `\label{lem:notred}`. -/
theorem exists_equiv_forall_unique_neighbor_false {V : Type*} {G : SimpleGraph V}
    (P : CIMatching G) :
    ∃ P' : CIMatching G,
      P.Equiv P' ∧ P.bVal ≤ P'.bVal ∧ ∀ v ∉ P'.verts, ¬ ∃! w, w ∈ P'.A ∧ G.Adj v w := by
  classical
  suffices h : ∀ n : ℕ, ∀ Q : CIMatching G, Q.aVal = n →
      ∃ P' : CIMatching G,
        Q.Equiv P' ∧ Q.bVal ≤ P'.bVal ∧ ∀ v ∉ P'.verts, ¬ ∃! w, w ∈ P'.A ∧ G.Adj v w from
    h P.aVal P rfl
  refine fun n ↦ Nat.strong_induction_on n fun n ih Q hQa ↦ ?_
  by_cases hstep : ∃ v ∉ Q.verts, ∃! w, w ∈ Q.A ∧ G.Adj v w
  · obtain ⟨v, hv, w, ⟨hwA, hvw⟩, hwuniq⟩ := hstep
    have huniq : ∀ a ∈ Q.A, G.Adj v a ↔ a = w :=
      fun a ha ↦ ⟨fun h ↦ hwuniq a ⟨ha, h⟩, fun h ↦ h ▸ hvw⟩
    let Q₁ := Q.reduceStep hv hwA huniq
    have ha_pos : 1 ≤ Q.aVal := Finset.card_pos.mpr ⟨w, hwA⟩
    have hQ₁_a : Q₁.aVal < n := by rw [Q.reduceStep_aVal hv hwA huniq, hQa]; omega
    obtain ⟨P', hEq₁, hb₁, hdone⟩ := ih Q₁.aVal hQ₁_a Q₁ rfl
    refine ⟨P', (Q.reduceStep_equiv hv hwA huniq).trans hEq₁, ?_, hdone⟩
    have hb₀ : Q.bVal ≤ Q₁.bVal := by rw [Q.reduceStep_bVal hv hwA huniq]; omega
    exact hb₀.trans hb₁
  · push Not at hstep
    exact ⟨Q, CIMatching.Equiv.refl Q, le_rfl, hstep⟩

/-- Erratum witness on `P_3` against the literal Algorithm (`Bounds.tex:87-97`). -/
theorem algorithm_simultaneous_conflict_pathGraph_three :
    ∃ P : CIMatching (SimpleGraph.pathGraph 3),
      0 ∉ P.verts ∧ 2 ∉ P.verts ∧
      (∃! w, w ∈ P.A ∧ (SimpleGraph.pathGraph 3).Adj 0 w) ∧
      (∃! w, w ∈ P.A ∧ (SimpleGraph.pathGraph 3).Adj 2 w) ∧
      ¬ Disjoint ({0, 1} : Finset (Fin 3)) {2, 1} ∧
      ¬ IsCliqueMatching (SimpleGraph.pathGraph 3)
          ({{0, 1}, {2, 1}} : Finset (Finset (Fin 3))) := by
  let P : CIMatching (SimpleGraph.pathGraph 3) :=
    CIMatching.ofIndepSet (SimpleGraph.pathGraph 3) (A := ({1} : Finset (Fin 3))) (by simp)
  have hPA : P.A = {1} := rfl
  have hPB : P.B = ∅ := rfl
  have hPverts : P.verts = {1} := by ext v; simp [hPA, hPB]
  refine ⟨P, by rw [hPverts]; decide, by rw [hPverts]; decide, ?_, ?_, by decide, ?_⟩
  · refine ⟨1, ⟨by simp [hPA], by decide⟩, fun y hy ↦ ?_⟩
    simpa [hPA] using hy.1
  · refine ⟨1, ⟨by simp [hPA], by decide⟩, fun y hy ↦ ?_⟩
    simpa [hPA] using hy.1
  · intro hcm
    have hdisj := @hcm.2 {0, 1} (by simp) {2, 1} (by simp) (by decide)
    exact absurd hdisj (by decide)

/-- Erratum witness on `C_4` against the literal Algorithm (`Bounds.tex:87-97`): `P = ({0, 2}, ∅)`
is a fixed point (`F = ∅`), yet `P` is not reduced. -/
theorem algorithm_fixedPoint_not_isReduced_cycleGraph_four :
    ∃ P : CIMatching (SimpleGraph.cycleGraph 4),
      (∀ v ∉ P.verts, ¬ ∃! w, w ∈ P.A ∧ (SimpleGraph.cycleGraph 4).Adj v w) ∧
      ¬ P.IsReduced := by
  have hA : (SimpleGraph.cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  let P := CIMatching.ofIndepSet (SimpleGraph.cycleGraph 4) hA
  have hPA : P.A = {0, 2} := rfl
  have hPB : P.B = ∅ := rfl
  have hB' : IsCliqueMatching (SimpleGraph.cycleGraph 4)
      ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) :=
    isCliqueMatching_of_fin _ (by decide) (by decide)
  let P' := CIMatching.ofCliqueMatching (SimpleGraph.cycleGraph 4) hB'
  refine ⟨P, fun v hv ⟨w, ⟨_, hw⟩⟩ ↦ ?_, ?_⟩
  · have hPverts : P.verts = {0, 2} := by ext x; simp [hPA, hPB]
    rw [hPverts] at hv
    have h02 : ∀ u : Fin 4, u ∈ ({0, 2} : Finset (Fin 4)) →
        (SimpleGraph.cycleGraph 4).Adj v u → u = w := fun u hu hadj ↦
      hw u ⟨by simpa [hPA] using hu, hadj⟩
    fin_cases v <;>
      first | exact absurd (by decide) hv |
        exact absurd ((h02 0 (by simp) (by decide)).trans (h02 2 (by simp) (by decide)).symm)
          (by decide)
  · rw [CIMatching.isReduced_iff]; push Not
    have hPa : P.aVal = 2 := by simp [P]
    have hPb : P.bVal = 0 := by simp [P]
    have hP'b : P'.bVal = 4 := by
      rw [CIMatching.bVal_ofCliqueMatching, cliqueMatchingSize_eq_sum hB'.2,
        Finset.sum_pair (by decide)]
      decide
    refine ⟨P', ?_, by omega⟩
    rw [CIMatching.equiv_iff, CIMatching.aVal_ofCliqueMatching, hPa, hPb, hP'b]

end ReductionLemma

/-! ### 4. Whisker Lemma for `L`-Maximal `CI`-Matchings (`Bounds.tex:99-129`) -/

section WhiskerLemma

private theorem not_isLMaximal_of_free_compl {V : Type*} {G : SimpleGraph V}
    {P : CIMatching G} {v w : V} (hfree : G.neighborSet w = {v})
    (hw : w ∉ P.verts) (hv : v ∉ P.verts) : ¬ P.IsLMaximal := by
  classical
  intro hP
  obtain ⟨-, huniq, -⟩ := adj_and_eq_of_neighborSet_eq_singleton hfree
  have hw_notA : w ∉ P.A := fun h ↦ hw (P.A_subset_verts h)
  let P' : CIMatching G :=
    { A := insert w P.A
      B := P.B
      indep := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hx' | hx' <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hy' | hy'
        · exact absurd (hx'.trans hy'.symm) hxy
        · rw [hx']; exact fun hadj ↦ hv (P.A_subset_verts ((huniq y hadj) ▸ hy'))
        · rw [hy']; exact fun hadj ↦ hv (P.A_subset_verts ((huniq x hadj.symm) ▸ hx'))
        · exact P.indep hx' hy' hxy
      cliqueMatching := P.cliqueMatching
      no_edge := by
        intro a ha b hb hadj
        rcases Finset.mem_insert.mp ha with ha' | ha'
        · rw [ha'] at hadj; exact hv (P.cliqueMatchingVerts_subset_verts ((huniq b hadj) ▸ hb))
        · exact P.no_edge a ha' b hb hadj }
  have ha' : P'.aVal = P.aVal + 1 := Finset.card_insert_of_notMem hw_notA
  have hb' : P'.bVal = P.bVal := rfl
  have hmax := (CIMatching.isLMaximal_iff).mp hP P'
  omega

private theorem not_isLMaximal_of_free_in_clique_ge_three {V : Type*} {G : SimpleGraph V}
    {P : CIMatching G} {v w : V} (hfree : G.neighborSet w = {v}) (hw : w ∉ P.verts)
    {C : Finset V} (hCB : C ∈ P.B) (hvC : v ∈ C) (h3 : 3 ≤ C.card) : ¬ P.IsLMaximal := by
  classical
  intro hP
  obtain ⟨hvw, huniq, hvne⟩ := adj_and_eq_of_neighborSet_eq_singleton hfree
  have hw_notA : w ∉ P.A := fun h ↦ hw (P.A_subset_verts h)
  have hw_notB : w ∉ cliqueMatchingVerts P.B := fun h ↦ hw (P.cliqueMatchingVerts_subset_verts h)
  have hvB : v ∈ cliqueMatchingVerts P.B := mem_cliqueMatchingVerts.mpr ⟨C, hCB, hvC⟩
  have hdisj_er : Disjoint (C.erase v) (cliqueMatchingVerts (P.B.erase C)) :=
    Finset.disjoint_left.mpr fun x hx hmem ↦ by
      obtain ⟨C', hC', hxC'⟩ := mem_cliqueMatchingVerts.mp hmem
      exact (Finset.ne_of_mem_erase hC').symm (mem_cliqueMatchingVerts_unique P.cliqueMatching.2
        hCB (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hC') hxC')
  have hBer : IsCliqueMatching G (insert (C.erase v) (P.B.erase C)) :=
    (P.cliqueMatching.erase C).insert
      ((P.cliqueMatching.isClique hCB).subset (Finset.erase_subset v C))
      (by rw [Finset.card_erase_of_mem hvC]; omega) hdisj_er
  have hdisj_vw : Disjoint ({v, w} : Finset V)
      (cliqueMatchingVerts (insert (C.erase v) (P.B.erase C))) := by
    refine Finset.disjoint_left.mpr fun x hx hmem ↦ ?_
    rw [cliqueMatchingVerts_insert, Finset.mem_union] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxv | hxw <;> rcases hmem with hmem | hmem
    · exact Finset.notMem_erase v C (hxv ▸ hmem)
    · obtain ⟨C', hC', hvC'⟩ := mem_cliqueMatchingVerts.mp hmem
      exact (Finset.ne_of_mem_erase hC').symm (mem_cliqueMatchingVerts_unique
        P.cliqueMatching.2 hCB hvC (Finset.mem_of_mem_erase hC') (hxv ▸ hvC'))
    · exact hw_notB (mem_cliqueMatchingVerts.mpr
        ⟨C, hCB, Finset.mem_of_mem_erase (hxw ▸ hmem)⟩)
    · exact hw_notB (cliqueMatchingVerts_mono (Finset.erase_subset C P.B) (hxw ▸ hmem))
  let B' := insert {v, w} (insert (C.erase v) (P.B.erase C))
  have hB' : IsCliqueMatching G B' :=
    hBer.insert (isClique_pair hvw) (by rw [Finset.card_pair hvne]) hdisj_vw
  have hv_notA : v ∉ P.A := fun h ↦ Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts h hvB
  have hno : ∀ a ∈ P.A, ∀ b ∈ cliqueMatchingVerts B', ¬ G.Adj a b := by
    intro a ha b hb hadj
    simp only [B', cliqueMatchingVerts_insert, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hb
    rcases hb with (hbv | hbw) | hmem | hmem
    · exact P.no_edge a ha v hvB (hbv ▸ hadj)
    · exact hv_notA ((huniq a (hbw ▸ hadj.symm)) ▸ ha)
    · exact P.no_edge a ha b
        (mem_cliqueMatchingVerts.mpr ⟨C, hCB, Finset.mem_of_mem_erase hmem⟩) hadj
    · exact P.no_edge a ha b (cliqueMatchingVerts_mono (Finset.erase_subset C P.B) hmem) hadj
  let P' : CIMatching G := ⟨P.A, B', P.indep, hB', hno⟩
  have hb' : P'.bVal = P.bVal + 1 := by
    change cliqueMatchingSize B' = P.bVal + 1
    rw [show B' = insert {v, w} (insert (C.erase v) (P.B.erase C)) from rfl,
      cliqueMatchingSize_insert hdisj_vw, Finset.card_pair hvne,
      cliqueMatchingSize_insert hdisj_er, Finset.card_erase_of_mem hvC]
    have hsz := cliqueMatchingSize_erase P.cliqueMatching.2 hCB
    rw [← bVal_eq] at hsz; omega
  have ha' : P'.aVal = P.aVal := rfl
  have hmax := (CIMatching.isLMaximal_iff).mp hP P'
  omega

private theorem clique_card_le_two_of_mem_free {V : Type*} {G : SimpleGraph V} {v w : V}
    (hfree : G.neighborSet w = {v}) {C : Finset V} (hC : G.IsClique (C : Set V)) (hwC : w ∈ C) :
    C.card ≤ 2 := by
  classical
  have huniq := (adj_and_eq_of_neighborSet_eq_singleton hfree).2.1
  have hsub : C ⊆ {v, w} := fun z hz ↦ by
    by_cases hzw : z = w
    · simp [hzw]
    · simp [huniq z (hC hwC hz (Ne.symm hzw))]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- If `v` has two distinct free neighbors `w₁ ≠ w₂`, then for every `L`-maximal `CI`-matching
`P`, `v ∉ P.verts`, `w₁ ∈ P.A`, and `w₂ ∈ P.A`. -/
theorem not_mem_verts_and_free_mem_A_of_two_whiskers {V : Type*} {G : SimpleGraph V}
    {P : CIMatching G} (hP : P.IsLMaximal) {v w₁ w₂ : V} (hne : w₁ ≠ w₂)
    (hw₁ : G.neighborSet w₁ = {v}) (hw₂ : G.neighborSet w₂ = {v}) :
    v ∉ P.verts ∧ w₁ ∈ P.A ∧ w₂ ∈ P.A := by
  classical
  obtain ⟨hvw₁, huniq₁, hvne₁⟩ := adj_and_eq_of_neighborSet_eq_singleton hw₁
  obtain ⟨hvw₂, huniq₂, hvne₂⟩ := adj_and_eq_of_neighborSet_eq_singleton hw₂
  have hv_not : v ∉ P.verts := by
    intro hv
    rcases CIMatching.mem_verts.mp hv with hvA | hvB
    · have hw₁_notE : w₁ ∉ P.A.erase v := fun h ↦
        P.indep hvA (Finset.mem_of_mem_erase h) hvne₁ hvw₁
      have hw₂_notE : w₂ ∉ P.A.erase v := fun h ↦
        P.indep hvA (Finset.mem_of_mem_erase h) hvne₂ hvw₂
      let A' : Finset V := insert w₁ (insert w₂ (P.A.erase v))
      have hA' : G.IsIndepSet (A' : Set V) := fun x hx y hy hxy ↦ by
        simp only [A', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with hx1 | hx2 | hx3 <;> rcases hy with hy1 | hy2 | hy3
        · exact absurd (hx1.trans hy1.symm) hxy
        · rw [hx1, hy2]; exact fun hadj ↦ hvne₂ (huniq₁ w₂ hadj).symm
        · rw [hx1]; exact fun hadj ↦ Finset.ne_of_mem_erase hy3 (huniq₁ y hadj)
        · rw [hx2, hy1]; exact fun hadj ↦ hvne₂ (huniq₁ w₂ hadj.symm).symm
        · exact absurd (hx2.trans hy2.symm) hxy
        · rw [hx2]; exact fun hadj ↦ Finset.ne_of_mem_erase hy3 (huniq₂ y hadj)
        · rw [hy1]; exact fun hadj ↦ Finset.ne_of_mem_erase hx3 (huniq₁ x hadj.symm)
        · rw [hy2]; exact fun hadj ↦ Finset.ne_of_mem_erase hx3 (huniq₂ x hadj.symm)
        · exact P.indep (Finset.mem_of_mem_erase hx3) (Finset.mem_of_mem_erase hy3) hxy
      have hno : ∀ a ∈ A', ∀ b ∈ cliqueMatchingVerts P.B, ¬ G.Adj a b := fun a ha b hb hadj ↦ by
        have hbv : b ≠ v := fun h ↦
          Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts hvA (h ▸ hb)
        rcases Finset.mem_insert.mp ha with ha₁ | ha'
        · exact hbv (huniq₁ b (ha₁ ▸ hadj))
        · rcases Finset.mem_insert.mp ha' with ha₂ | ha₃
          · exact hbv (huniq₂ b (ha₂ ▸ hadj))
          · exact P.no_edge a (Finset.mem_of_mem_erase ha₃) b hb hadj
      let P' : CIMatching G := ⟨A', P.B, hA', P.cliqueMatching, hno⟩
      have ha' : P'.aVal = P.aVal + 1 := by
        have hpos : 1 ≤ P.A.card := Finset.card_pos.mpr ⟨v, hvA⟩
        change A'.card = P.aVal + 1
        dsimp only [A']
        rw [Finset.card_insert_of_notMem (by simp [hne, hw₁_notE]),
          Finset.card_insert_of_notMem hw₂_notE, aVal_eq, Finset.card_erase_of_mem hvA]
        omega
      have hb' : P'.bVal = P.bVal := rfl
      have hmax := (CIMatching.isLMaximal_iff).mp hP P'
      omega
    · obtain ⟨C, hCB, hvC⟩ := mem_cliqueMatchingVerts.mp hvB
      have hw₁_notA : w₁ ∉ P.A := fun h ↦ P.no_edge w₁ h v hvB hvw₁.symm
      have hw₂_notA : w₂ ∉ P.A := fun h ↦ P.no_edge w₂ h v hvB hvw₂.symm
      by_cases h3 : 3 ≤ C.card
      · have hw₁_notP : w₁ ∉ P.verts := fun hm ↦ by
          rcases CIMatching.mem_verts.mp hm with h1 | h1
          · exact hw₁_notA h1
          · obtain ⟨C', hC', hw₁C'⟩ := mem_cliqueMatchingVerts.mp h1
            obtain ⟨x, hxC', hxw₁⟩ := Finset.exists_mem_ne
              (lt_of_lt_of_le (by decide) (P.cliqueMatching.two_le_card hC')) w₁
            have hxv : x = v := huniq₁ x ((P.cliqueMatching.isClique hC') hw₁C' hxC' hxw₁.symm)
            have hCeq := mem_cliqueMatchingVerts_unique P.cliqueMatching.2 hC' (hxv ▸ hxC') hCB hvC
            have := clique_card_le_two_of_mem_free hw₁ (P.cliqueMatching.isClique hC') hw₁C'
            rw [hCeq] at this; omega
        exact not_isLMaximal_of_free_in_clique_ge_three hw₁ hw₁_notP hCB hvC h3 hP
      · have hC2 : C.card = 2 := by have := P.cliqueMatching.two_le_card hCB; omega
        let A' : Finset V := insert w₁ (insert w₂ P.A)
        have hv_notA : v ∉ P.A :=
          fun h ↦ Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts h hvB
        have hA' : G.IsIndepSet (A' : Set V) := fun x hx y hy hxy ↦ by
          simp only [A', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with hx1 | hx2 | hx3 <;> rcases hy with hy1 | hy2 | hy3
          · exact absurd (hx1.trans hy1.symm) hxy
          · rw [hx1, hy2]; exact fun hadj ↦ hvne₂ (huniq₁ w₂ hadj).symm
          · rw [hx1]; exact fun hadj ↦ hv_notA ((huniq₁ y hadj) ▸ hy3)
          · rw [hx2, hy1]; exact fun hadj ↦ hvne₂ (huniq₁ w₂ hadj.symm).symm
          · exact absurd (hx2.trans hy2.symm) hxy
          · rw [hx2]; exact fun hadj ↦ hv_notA ((huniq₂ y hadj) ▸ hy3)
          · rw [hy1]; exact fun hadj ↦ hv_notA ((huniq₁ x hadj.symm) ▸ hx3)
          · rw [hy2]; exact fun hadj ↦ hv_notA ((huniq₂ x hadj.symm) ▸ hx3)
          · exact P.indep hx3 hy3 hxy
        have hno : ∀ a ∈ A', ∀ b ∈ cliqueMatchingVerts (P.B.erase C), ¬ G.Adj a b :=
          fun a ha b hb hadj ↦ by
            have hbv : b ≠ v := fun h ↦ by
              obtain ⟨C', hC', hvC'⟩ := mem_cliqueMatchingVerts.mp (h ▸ hb)
              exact (Finset.ne_of_mem_erase hC').symm (mem_cliqueMatchingVerts_unique
                P.cliqueMatching.2 hCB hvC (Finset.mem_of_mem_erase hC') hvC')
            rcases Finset.mem_insert.mp ha with ha₁ | ha'
            · exact hbv (huniq₁ b (ha₁ ▸ hadj))
            · rcases Finset.mem_insert.mp ha' with ha₂ | ha₃
              · exact hbv (huniq₂ b (ha₂ ▸ hadj))
              · exact P.no_edge a ha₃ b (cliqueMatchingVerts_mono (Finset.erase_subset C P.B) hb)
                  hadj
        let P' : CIMatching G := ⟨A', P.B.erase C, hA', P.cliqueMatching.erase C, hno⟩
        have ha' : P'.aVal = P.aVal + 2 := by
          change A'.card = P.aVal + 2
          dsimp only [A']
          rw [Finset.card_insert_of_notMem (by simp [hne, hw₁_notA]),
            Finset.card_insert_of_notMem hw₂_notA, aVal_eq]
        have hb' : P'.bVal + 2 = P.bVal := by
          have hsz := cliqueMatchingSize_erase P.cliqueMatching.2 hCB
          rw [hC2] at hsz; exact hsz
        have hmax := (CIMatching.isLMaximal_iff).mp hP P'
        omega
  have hw_mem : ∀ w, G.neighborSet w = {v} → w ∈ P.A := fun w hw_free ↦ by
    obtain ⟨_, huniq, _⟩ := adj_and_eq_of_neighborSet_eq_singleton hw_free
    by_contra hw_notA
    have hw_notB : w ∉ cliqueMatchingVerts P.B := fun hmem ↦ by
      obtain ⟨C, hC, hwC⟩ := mem_cliqueMatchingVerts.mp hmem
      obtain ⟨x, hxC, hxw⟩ := Finset.exists_mem_ne
        (lt_of_lt_of_le (by decide) (P.cliqueMatching.two_le_card hC)) w
      exact hv_not (P.cliqueMatchingVerts_subset_verts (mem_cliqueMatchingVerts.mpr
        ⟨C, hC, (huniq x ((P.cliqueMatching.isClique hC) hwC hxC hxw.symm)) ▸ hxC⟩))
    exact not_isLMaximal_of_free_compl hw_free
      (fun h ↦ by rcases CIMatching.mem_verts.mp h with h1 | h1; exacts [hw_notA h1, hw_notB h1])
      hv_not hP
  exact ⟨hv_not, hw_mem w₁ hw₁, hw_mem w₂ hw₂⟩

private theorem exists_isLMaximal_mem_verts_of_whisker_aux {V : Type*} {G : SimpleGraph V}
    {P : CIMatching G} (hP : P.IsLMaximal) {v w : V} (hw_not : w ∉ P.verts)
    (hfree : G.neighborSet w = {v}) :
    ∃ P' : CIMatching G,
      P'.IsLMaximal ∧ P.bVal ≤ P'.bVal ∧ w ∈ P'.verts ∧
      (∀ x, (∃ u, G.neighborSet x = {u}) → x ∈ P.verts → x ∈ P'.verts) := by
  classical
  obtain ⟨hvw, huniq, hvne⟩ := adj_and_eq_of_neighborSet_eq_singleton hfree
  have hw_notA : w ∉ P.A := fun h ↦ hw_not (P.A_subset_verts h)
  have hw_notB : w ∉ cliqueMatchingVerts P.B :=
    fun h ↦ hw_not (P.cliqueMatchingVerts_subset_verts h)
  by_cases hv : v ∈ P.verts
  · rcases CIMatching.mem_verts.mp hv with hvA | hvB
    · by_cases hvfree : G.neighborSet v = {w}
      · have hdisj : Disjoint ({v, w} : Finset V) (cliqueMatchingVerts P.B) := by
          refine Finset.disjoint_left.mpr fun x hx hxB ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          exacts [Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts hvA hxB, hw_notB hxB]
        let P' : CIMatching G :=
          { A := P.A.erase v
            B := insert {v, w} P.B
            indep := P.indep.mono (Finset.coe_subset.mpr (Finset.erase_subset v P.A))
            cliqueMatching := P.cliqueMatching.insert (isClique_pair hvw)
              (by rw [Finset.card_pair hvne]) hdisj
            no_edge := fun a ha b hb hadj ↦ by
              have haA : a ∈ P.A := Finset.mem_of_mem_erase ha
              obtain ⟨C, hC, hbC⟩ := mem_cliqueMatchingVerts.mp hb
              rcases Finset.mem_insert.mp hC with rfl | hCB
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hbC
                rcases hbC with rfl | rfl
                · exact P.indep haA hvA (Finset.ne_of_mem_erase ha) hadj
                · exact Finset.ne_of_mem_erase ha (huniq a hadj.symm)
              · exact P.no_edge a haA b (mem_cliqueMatchingVerts.mpr ⟨C, hCB, hbC⟩) hadj }
        have ha' : P'.aVal = P.aVal - 1 := Finset.card_erase_of_mem hvA
        have hb' : P'.bVal = P.bVal + 2 := by
          change cliqueMatchingSize (insert {v, w} P.B) = P.bVal + 2
          rw [cliqueMatchingSize_insert hdisj, Finset.card_pair hvne, bVal_eq, add_comm]
        have ha_pos : 1 ≤ P.aVal := Finset.card_pos.mpr ⟨v, hvA⟩
        have hmax' : P'.IsLMaximal := (CIMatching.isLMaximal_iff).mpr fun Q ↦ by
          have := (CIMatching.isLMaximal_iff).mp hP Q; omega
        refine ⟨P', hmax', by omega, P'.cliqueMatchingVerts_subset_verts
          (mem_cliqueMatchingVerts.mpr ⟨{v, w}, Finset.mem_insert_self _ _, by simp⟩),
          fun x _ hx ↦ ?_⟩
        rcases CIMatching.mem_verts.mp hx with hxA | hxB
        · by_cases hxv : x = v
          · exact hxv ▸ P'.cliqueMatchingVerts_subset_verts
              (mem_cliqueMatchingVerts.mpr ⟨{v, w}, Finset.mem_insert_self _ _, by simp⟩)
          · exact P'.A_subset_verts (Finset.mem_erase.mpr ⟨hxv, hxA⟩)
        · exact P'.cliqueMatchingVerts_subset_verts
            (cliqueMatchingVerts_mono (Finset.subset_insert _ _) hxB)
      · have hv_notfree : ¬ ∃ u, G.neighborSet v = {u} := by
          rintro ⟨u, hu⟩
          have hwv : w ∈ G.neighborSet v := (SimpleGraph.mem_neighborSet G v w).mpr hvw
          rw [hu, Set.mem_singleton_iff] at hwv; exact hvfree (hwv ▸ hu)
        let P' : CIMatching G :=
          { A := insert w (P.A.erase v)
            B := P.B
            indep := fun x hx y hy hxy ↦ by
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hx' | hx' <;>
                rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hy' | hy'
              · exact absurd (hx'.trans hy'.symm) hxy
              · rw [hx']; exact fun hadj ↦ Finset.ne_of_mem_erase hy' (huniq y hadj)
              · rw [hy']; exact fun hadj ↦ Finset.ne_of_mem_erase hx' (huniq x hadj.symm)
              · exact P.indep (Finset.mem_of_mem_erase hx') (Finset.mem_of_mem_erase hy') hxy
            cliqueMatching := P.cliqueMatching
            no_edge := fun a ha b hb hadj ↦ by
              rcases Finset.mem_insert.mp ha with ha' | ha'
              · have hbv : b ≠ v := fun h ↦
                  Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts hvA (h ▸ hb)
                exact hbv (huniq b (ha' ▸ hadj))
              · exact P.no_edge a (Finset.mem_of_mem_erase ha') b hb hadj }
        have ha' : P'.aVal = P.aVal := by
          have hpos : 1 ≤ P.A.card := Finset.card_pos.mpr ⟨v, hvA⟩
          have hw_notE : w ∉ P.A.erase v := fun h ↦ hw_notA (Finset.mem_of_mem_erase h)
          change (insert w (P.A.erase v)).card = P.A.card
          rw [Finset.card_insert_of_notMem hw_notE, Finset.card_erase_of_mem hvA,
            Nat.sub_add_cancel hpos]
        have hb' : P'.bVal = P.bVal := rfl
        have hmax' : P'.IsLMaximal := (CIMatching.isLMaximal_iff).mpr fun Q ↦ by
          have := (CIMatching.isLMaximal_iff).mp hP Q; omega
        refine ⟨P', hmax', hb'.ge, P'.A_subset_verts (Finset.mem_insert_self _ _),
          fun x hxfree hx ↦ ?_⟩
        rcases CIMatching.mem_verts.mp hx with hxA | hxB
        · exact P'.A_subset_verts (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun h ↦ hv_notfree (h ▸ hxfree), hxA⟩))
        · exact P'.cliqueMatchingVerts_subset_verts hxB
    · obtain ⟨C, hCB, hvC⟩ := mem_cliqueMatchingVerts.mp hvB
      by_cases h3 : 3 ≤ C.card
      · exact absurd hP (not_isLMaximal_of_free_in_clique_ge_three hfree hw_not hCB hvC h3)
      · have hC2 : C.card = 2 := by have := P.cliqueMatching.two_le_card hCB; omega
        obtain ⟨u, huC, huv⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) v
        have hCeq : C = {v, u} := by
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair huv.symm, hC2])).symm
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exacts [hvC, huC]
        have hu_notfree : ¬ ∃ y, G.neighborSet u = {y} := by
          rintro ⟨y, hy⟩
          have hvy : v = y := by
            have : v ∈ G.neighborSet u :=
              (SimpleGraph.mem_neighborSet G u v).mpr ((P.cliqueMatching.isClique hCB) huC hvC huv)
            rwa [hy, Set.mem_singleton_iff] at this
          have huw_ne : u ≠ w := fun h ↦ hw_notB (mem_cliqueMatchingVerts.mpr ⟨C, hCB, h ▸ huC⟩)
          exact (not_mem_verts_and_free_mem_A_of_two_whiskers hP huw_ne (hvy ▸ hy) hfree).1 hv
        have hdisj : Disjoint ({v, w} : Finset V) (cliqueMatchingVerts (P.B.erase C)) := by
          refine Finset.disjoint_left.mpr fun x hx hxB ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · obtain ⟨C', hC', hvC'⟩ := mem_cliqueMatchingVerts.mp hxB
            exact (Finset.ne_of_mem_erase hC').symm (mem_cliqueMatchingVerts_unique
              P.cliqueMatching.2 hCB hvC (Finset.mem_of_mem_erase hC') hvC')
          · exact hw_notB (cliqueMatchingVerts_mono (Finset.erase_subset C P.B) hxB)
        let P' : CIMatching G :=
          { A := P.A
            B := insert {v, w} (P.B.erase C)
            indep := P.indep
            cliqueMatching := (P.cliqueMatching.erase C).insert (isClique_pair hvw)
              (by rw [Finset.card_pair hvne]) hdisj
            no_edge := fun a ha b hb hadj ↦ by
              rw [cliqueMatchingVerts_insert, Finset.mem_union] at hb
              rcases hb with hb | hb
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with hbv | hbw
                · exact P.no_edge a ha v hvB (hbv ▸ hadj)
                · exact Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts
                    ((huniq a (hbw ▸ hadj.symm)) ▸ ha) hvB
              · exact P.no_edge a ha b
                  (cliqueMatchingVerts_mono (Finset.erase_subset C P.B) hb) hadj }
        have hb' : P'.bVal = P.bVal := by
          change cliqueMatchingSize (insert {v, w} (P.B.erase C)) = P.bVal
          rw [cliqueMatchingSize_insert hdisj, Finset.card_pair hvne]
          have hsz := cliqueMatchingSize_erase P.cliqueMatching.2 hCB
          rw [hC2, ← bVal_eq] at hsz; omega
        have ha' : P'.aVal = P.aVal := rfl
        have hmax' : P'.IsLMaximal := (CIMatching.isLMaximal_iff).mpr fun Q ↦ by
          have := (CIMatching.isLMaximal_iff).mp hP Q; omega
        refine ⟨P', hmax', hb'.ge, P'.cliqueMatchingVerts_subset_verts
          (mem_cliqueMatchingVerts.mpr ⟨{v, w}, Finset.mem_insert_self _ _, by simp⟩),
          fun x hxfree hx ↦ ?_⟩
        rcases CIMatching.mem_verts.mp hx with hxA | hxB
        · exact P'.A_subset_verts hxA
        · obtain ⟨C', hC', hxC'⟩ := mem_cliqueMatchingVerts.mp hxB
          by_cases hCC' : C' = C
          · rw [hCC', hCeq] at hxC'
            rcases Finset.mem_insert.mp hxC' with hxv | hx_u
            · exact hxv ▸ P'.cliqueMatchingVerts_subset_verts
                (mem_cliqueMatchingVerts.mpr ⟨{v, w}, Finset.mem_insert_self _ _, by simp⟩)
            · rw [Finset.mem_singleton] at hx_u; exact False.elim (hu_notfree (hx_u ▸ hxfree))
          · exact P'.cliqueMatchingVerts_subset_verts (mem_cliqueMatchingVerts.mpr
              ⟨C', Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCC', hC'⟩), hxC'⟩)
  · exact absurd hP (not_isLMaximal_of_free_compl hfree hw_not hv)

/-- Whisker Lemma (`Bounds.tex:99-129`): if `P` is `L`-maximal and `w` is a free vertex
(`G.neighborSet w = {v}`), then there exists an `L`-maximal `P'` with `w ∈ P'.verts`. -/
theorem exists_isLMaximal_mem_verts_of_whisker {V : Type*} {G : SimpleGraph V}
    {P : CIMatching G} (hP : P.IsLMaximal) {v w : V} (hfree : G.neighborSet w = {v}) :
    ∃ P' : CIMatching G, P'.IsLMaximal ∧ w ∈ P'.verts := by
  by_cases hw : w ∈ P.verts
  · exact ⟨P, hP, hw⟩
  · obtain ⟨P', hP', -, hw', -⟩ := exists_isLMaximal_mem_verts_of_whisker_aux hP hw hfree
    exact ⟨P', hP', hw'⟩

/-- If every free vertex of `G` belongs to `P.verts`, then no vertex `v` adjacent to a free
vertex can belong to `P.A`. -/
theorem not_mem_A_of_adj_free_of_forall_free_mem_verts {V : Type*} {G : SimpleGraph V}
    {P : CIMatching G} (hfree : ∀ w : V, (∃ u : V, G.neighborSet w = {u}) → w ∈ P.verts)
    {v w : V} (hvw : G.Adj v w) (hw : ∃ u : V, G.neighborSet w = {u}) : v ∉ P.A := by
  intro hvA
  rcases CIMatching.mem_verts.mp (hfree w hw) with hwA | hwB
  · exact P.indep hvA hwA (G.ne_of_adj hvw) hvw
  · exact P.no_edge v hvA w hwB hvw

/-- Simultaneous free-vertex and reducedness existence (`Block.tex:162-168`, `\label{rem:Lmax}`). -/
theorem exists_isLMaximal_isReduced_forall_free_mem_verts {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∃ P : CIMatching G,
      P.IsLMaximal ∧ P.IsReduced ∧
      (∀ w : V, (∃ v : V, G.neighborSet w = {v}) → w ∈ P.verts) ∧
      (∀ v w : V, G.Adj v w → (∃ u : V, G.neighborSet w = {u}) → v ∉ P.A) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Sb : Set ℕ := {m : ℕ | ∃ P : CIMatching G, P.IsLMaximal ∧ P.bVal = m}
  have hne_b : Sb.Nonempty := let ⟨P₀, hP₀⟩ := exists_isLMaximal G; ⟨P₀.bVal, P₀, hP₀, rfl⟩
  have hbdd_b : BddAbove Sb := ⟨Fintype.card V, by
    rintro _ ⟨P, -, rfl⟩; have := P.aVal_add_bVal_le_card; omega⟩
  obtain ⟨P₀, hP₀, hP₀_b⟩ := Nat.sSup_mem hne_b hbdd_b
  let freeCnt : CIMatching G → ℕ :=
    fun Q ↦ (Finset.univ.filter fun w : V ↦ (∃ v : V, G.neighborSet w = {v}) ∧ w ∈ Q.verts).card
  let Sf : Set ℕ := {k : ℕ | ∃ Q : CIMatching G, Q.IsLMaximal ∧ P₀.bVal ≤ Q.bVal ∧ freeCnt Q = k}
  have hne_f : Sf.Nonempty := ⟨freeCnt P₀, P₀, hP₀, le_rfl, rfl⟩
  have hbdd_f : BddAbove Sf := ⟨Fintype.card V, by
    rintro _ ⟨Q, -, -, rfl⟩; exact Finset.card_le_univ _⟩
  obtain ⟨P, hPL, hPb_ge, hPf⟩ := Nat.sSup_mem hne_f hbdd_f
  have hred : P.IsReduced := by
    rw [CIMatching.isReduced_iff]; intro Q hPQ
    have hQL : Q.IsLMaximal := (CIMatching.isLMaximal_iff).mpr fun R ↦ by
      have := (CIMatching.isLMaximal_iff).mp hPL R
      have := (CIMatching.equiv_iff).mp hPQ; omega
    have hQb_le : Q.bVal ≤ sSup Sb := le_csSup hbdd_b ⟨Q, hQL, rfl⟩
    omega
  have hfree : ∀ w : V, (∃ v : V, G.neighborSet w = {v}) → w ∈ P.verts := by
    intro w ⟨v, hvw⟩
    by_contra hw_not
    obtain ⟨P', hP'L, hP'b, hw', hkeep⟩ :=
      exists_isLMaximal_mem_verts_of_whisker_aux hPL hw_not hvw
    have hsub :
        Finset.univ.filter (fun x : V ↦ (∃ u : V, G.neighborSet x = {u}) ∧ x ∈ P.verts) ⊂
        Finset.univ.filter (fun x : V ↦ (∃ u : V, G.neighborSet x = {u}) ∧ x ∈ P'.verts) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
      · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hkeep x hx.2.1 hx.2.2⟩
      · have hw_mem : w ∈ Finset.univ.filter
            (fun x : V ↦ (∃ u : V, G.neighborSet x = {u}) ∧ x ∈ P'.verts) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨v, hvw⟩, hw'⟩
        rw [← heq, Finset.mem_filter] at hw_mem; exact hw_not hw_mem.2.2
    have hlt : freeCnt P < freeCnt P' := Finset.card_lt_card hsub
    have hle : freeCnt P' ≤ sSup Sf :=
      le_csSup hbdd_f ⟨P', hP'L, hPb_ge.trans hP'b, rfl⟩
    omega
  exact ⟨P, hPL, hred, hfree, fun v w hvw hw ↦
    not_mem_A_of_adj_free_of_forall_free_mem_verts hfree hvw hw⟩

/-- Existence of an `L`-maximal `CI`-matching covering every free vertex (`Bounds.tex:99-129`,
`Block.tex:165`). -/
theorem exists_isLMaximal_forall_free_mem_verts {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ P : CIMatching G,
      P.IsLMaximal ∧
      (∀ w : V, (∃ v : V, G.neighborSet w = {v}) → w ∈ P.verts) ∧
      (∀ v w : V, G.Adj v w → (∃ u : V, G.neighborSet w = {u}) → v ∉ P.A) := by
  obtain ⟨P, hPL, -, hfree, hnotA⟩ := exists_isLMaximal_isReduced_forall_free_mem_verts G
  exact ⟨P, hPL, hfree, hnotA⟩

end WhiskerLemma

/-! ### 5. Lemma `\label{lem:LRmax}`, Enlargement, Proposition `\label{prop:eq}`, and `cor:LR` -/

section EnlargementAndCorLR

/-- Generalization of Lemma `\label{lem:LRmax}`: if every vertex of `G` has a neighbor and
`0 < P.aVal`, then `P` is not `R`-maximal. -/
theorem not_isRMaximal_of_forall_neighborSet_nonempty_of_aVal_pos {V : Type*} {G : SimpleGraph V}
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) {P : CIMatching G} (ha : 0 < P.aVal) :
    ¬ P.IsRMaximal := by
  classical
  intro hR
  obtain ⟨v, hvA⟩ := Finset.card_pos.mp ha
  obtain ⟨w, hvw⟩ := hdeg v
  have hw_notA : w ∉ P.A := fun hwA ↦ P.indep hvA hwA (G.ne_of_adj hvw) hvw
  have hw_notB : w ∉ cliqueMatchingVerts P.B := fun hwB ↦ P.no_edge v hvA w hwB hvw
  have hv_notB : v ∉ cliqueMatchingVerts P.B :=
    Finset.disjoint_left.mp P.disjoint_A_cliqueMatchingVerts hvA
  have hdisj : Disjoint ({v, w} : Finset V) (cliqueMatchingVerts P.B) := by
    refine Finset.disjoint_left.mpr fun x hx hxB ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exacts [hv_notB hxB, hw_notB hxB]
  let P' := CIMatching.ofCliqueMatching G
    (P.cliqueMatching.insert (isClique_pair hvw) (by rw [Finset.card_pair (G.ne_of_adj hvw)]) hdisj)
  have hb' : P'.bVal = P.bVal + 2 := by
    rw [CIMatching.bVal_ofCliqueMatching, cliqueMatchingSize_insert hdisj,
      Finset.card_pair (G.ne_of_adj hvw), bVal_eq, add_comm]
  have hle := (CIMatching.isRMaximal_iff).mp hR P'
  omega

/-- Lemma `\label{lem:LRmax}` (`Bounds.tex:131-140`), repaired with `[Nontrivial V]`: on a
nontrivial connected graph `G`, no `CI`-matching `P` with `0 < P.aVal` is `R`-maximal. -/
theorem not_isRMaximal_of_isLMaximal_of_aVal_pos {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] {P : CIMatching G} (ha : 0 < P.aVal) :
    ¬ P.IsRMaximal := by
  refine not_isRMaximal_of_forall_neighborSet_nonempty_of_aVal_pos (fun v ↦ ?_) ha
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ => exact ⟨_, hadj⟩

/-- Counterexample showing `[Nontrivial V]` is required in `\label{lem:LRmax}`: on `K_1`,
`({0}, ∅)` is `L`-maximal and `R`-maximal with `aVal = 1`. -/
theorem k1_isLMaximal_isRMaximal_aVal_pos :
    ∃ P : CIMatching (⊥ : SimpleGraph (Fin 1)),
      (⊥ : SimpleGraph (Fin 1)).Connected ∧ 0 < P.aVal ∧ P.IsLMaximal ∧ P.IsRMaximal := by
  let P : CIMatching (⊥ : SimpleGraph (Fin 1)) :=
    CIMatching.ofIndepSet (⊥ : SimpleGraph (Fin 1)) (A := ({0} : Finset (Fin 1))) (by simp)
  have hconn : (⊥ : SimpleGraph (Fin 1)).Connected := ⟨fun u v ↦ by
    fin_cases u; fin_cases v; exact ⟨SimpleGraph.Walk.nil⟩⟩
  have hPa : P.aVal = 1 := by simp [P, CIMatching.aVal_ofIndepSet]
  have hPb : P.bVal = 0 := CIMatching.bVal_ofIndepSet _ _
  refine ⟨P, hconn, by omega, (CIMatching.isLMaximal_iff).mpr fun Q ↦ ?_, ?_⟩
  · have hQ := Q.aVal_add_bVal_le_card; rw [Fintype.card_fin] at hQ; omega
  · rw [CIMatching.isRMaximal_iff]; intro Q
    by_cases hB : Q.B = ∅
    · rw [bVal_eq, hB, cliqueMatchingSize_empty]; exact Nat.zero_le _
    · obtain ⟨C, hCB⟩ := Finset.nonempty_iff_ne_empty.mpr hB
      have hC := Q.cliqueMatching.two_le_card hCB
      have hCle : C.card ≤ 1 := by simpa using Finset.card_le_univ C
      omega

/-- Enlarged clique matching `B'` of `P` as in Remark `\label{rmk:alg}` (`Bounds.tex:141-152`). -/
def IsEnlargedCliqueMatching {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : CIMatching G) (B' : Finset (Finset V)) : Prop :=
  IsCliqueMatching G B' ∧ P.B ⊆ B' ∧ ∀ C ∈ B' \ P.B, ∃ v ∈ P.A, ∃ w ∉ P.verts, C = {v, w}

theorem isEnlargedCliqueMatching_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : CIMatching G} {B' : Finset (Finset V)} :
    IsEnlargedCliqueMatching P B' ↔
      IsCliqueMatching G B' ∧ P.B ⊆ B' ∧ ∀ C ∈ B' \ P.B, ∃ v ∈ P.A, ∃ w ∉ P.verts, C = {v, w} :=
  Iff.rfl

theorem IsEnlargedCliqueMatching.isCliqueMatching {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {P : CIMatching G} {B' : Finset (Finset V)}
    (h : IsEnlargedCliqueMatching P B') : IsCliqueMatching G B' :=
  ((isEnlargedCliqueMatching_iff).mp h).1

theorem IsEnlargedCliqueMatching.subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : CIMatching G} {B' : Finset (Finset V)} (h : IsEnlargedCliqueMatching P B') :
    P.B ⊆ B' :=
  ((isEnlargedCliqueMatching_iff).mp h).2.1

theorem IsEnlargedCliqueMatching.mem_sdiff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : CIMatching G} {B' : Finset (Finset V)} (h : IsEnlargedCliqueMatching P B')
    {C : Finset V} (hC : C ∈ B' \ P.B) : ∃ v ∈ P.A, ∃ w ∉ P.verts, C = {v, w} :=
  ((isEnlargedCliqueMatching_iff).mp h).2.2 C hC

theorem isEnlargedCliqueMatching_self {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : CIMatching G) : IsEnlargedCliqueMatching P P.B :=
  (isEnlargedCliqueMatching_iff).mpr ⟨P.cliqueMatching, Finset.Subset.rfl, by simp⟩

/-- Existence of a maximal enlarged clique matching `B'` of `P` (`Bounds.tex:141-152`). -/
theorem exists_isEnlargedCliqueMatching_maximal {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (P : CIMatching G) :
    ∃ B' : Finset (Finset V),
      IsEnlargedCliqueMatching P B' ∧
      (∀ B'' : Finset (Finset V), IsEnlargedCliqueMatching P B'' → B' ⊆ B'' → B'' = B') ∧
      (∀ v ∈ P.A, v ∉ cliqueMatchingVerts B' →
        ∀ w ∉ P.verts, w ∉ cliqueMatchingVerts B' → ¬ G.Adj v w) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset (Finset (Finset V)) := Finset.univ.filter (IsEnlargedCliqueMatching P)
  have hS : S.Nonempty := ⟨P.B, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isEnlargedCliqueMatching_self P⟩⟩
  obtain ⟨B', hB'mem, hB'max⟩ := Finset.exists_max_image S Finset.card hS
  have hB' : IsEnlargedCliqueMatching P B' := (Finset.mem_filter.mp hB'mem).2
  refine ⟨B', hB', fun B'' hB'' hsub ↦ ?_, fun v hvA hvB' w hwP hwB' hadj ↦ ?_⟩
  · have hcard := hB'max B'' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB''⟩)
    exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
  · have hvw_ne : v ≠ w := fun h ↦ hwP (P.A_subset_verts (h ▸ hvA))
    have hdisj : Disjoint ({v, w} : Finset V) (cliqueMatchingVerts B') := by
      refine Finset.disjoint_left.mpr fun x hx hxB' ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exacts [hvB' hxB', hwB' hxB']
    have hB'' : IsEnlargedCliqueMatching P (insert {v, w} B') := by
      refine (isEnlargedCliqueMatching_iff).mpr ⟨hB'.isCliqueMatching.insert (isClique_pair hadj)
        (by rw [Finset.card_pair hvw_ne]) hdisj, hB'.subset.trans (Finset.subset_insert _ _),
        fun C hC ↦ ?_⟩
      rw [Finset.mem_sdiff] at hC
      rcases Finset.mem_insert.mp hC.1 with rfl | hCB'
      · exact ⟨v, hvA, w, hwP, rfl⟩
      · exact hB'.mem_sdiff (Finset.mem_sdiff.mpr ⟨hCB', hC.2⟩)
    have hnot : ({v, w} : Finset V) ∉ B' := fun hmem ↦
      hvB' (mem_cliqueMatchingVerts.mpr ⟨{v, w}, hmem, by simp⟩)
    have hcard := hB'max (insert {v, w} B') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB''⟩)
    rw [Finset.card_insert_of_notMem hnot] at hcard; omega

/-- Exact identity underlying Proposition `\label{prop:eq}`:
`2 * a' + b' = 2 * P.aVal + P.bVal + 2 * (F \ cliqueMatchingVerts B').card`,
where `F = Finset.univ \ P.verts`. -/
theorem enlarged_two_mul_compl_add_size_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : CIMatching G} {B' : Finset (Finset V)}
    (hB' : IsEnlargedCliqueMatching P B') :
    2 * (Finset.univ \ cliqueMatchingVerts B').card + cliqueMatchingSize B' =
      2 * P.aVal + P.bVal + 2 * ((Finset.univ \ P.verts) \ cliqueMatchingVerts B').card := by
  classical
  let F : Finset V := Finset.univ \ P.verts
  let s : ℕ := (B' \ P.B).card
  have hCM := hB'.isCliqueMatching
  have hcard2 : ∀ C ∈ B' \ P.B, C.card = 2 := fun C hC ↦ by
    obtain ⟨v, hvA, w, hwP, rfl⟩ := hB'.mem_sdiff hC
    exact Finset.card_pair (fun h ↦ hwP (P.A_subset_verts (h ▸ hvA)))
  have hb'_eq : cliqueMatchingSize B' = P.bVal + 2 * s := by
    rw [cliqueMatchingSize_eq_sum hCM.2, ← Finset.union_sdiff_of_subset hB'.subset,
      Finset.sum_union disjoint_sdiff_self_right, ← cliqueMatchingSize_eq_sum P.cliqueMatching.2]
    have hsum2 : ∑ C ∈ B' \ P.B, C.card = 2 * s := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum2]; rfl
  have hbi_eq : ∀ X : Finset V, Disjoint X (cliqueMatchingVerts P.B) →
      X ∩ cliqueMatchingVerts B' = (B' \ P.B).biUnion (fun C ↦ X ∩ C) := fun X hX ↦ by
    ext x
    simp only [Finset.mem_inter, mem_cliqueMatchingVerts, Finset.mem_biUnion, Finset.mem_sdiff]
    exact ⟨fun ⟨hxX, C, hCB', hxC⟩ ↦ ⟨C, ⟨hCB', fun hCPB ↦ Finset.disjoint_left.mp hX hxX
      (mem_cliqueMatchingVerts.mpr ⟨C, hCPB, hxC⟩)⟩, hxX, hxC⟩,
      fun ⟨C, ⟨hCB', _⟩, hxX, hxC⟩ ↦ ⟨hxX, C, hCB', hxC⟩⟩
  have hpw : ∀ X : Finset V, ((B' \ P.B : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      (fun C ↦ X ∩ C) := fun X C₁ h₁ C₂ h₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
    Finset.disjoint_left.mp (hCM.2 (Finset.sdiff_subset h₁) (Finset.sdiff_subset h₂) hne)
      (Finset.mem_inter.mp hx₁).2 (Finset.mem_inter.mp hx₂).2
  have hF_disj : Disjoint F (cliqueMatchingVerts P.B) :=
    Finset.disjoint_left.mpr fun x hxF hxB ↦
      (Finset.mem_sdiff.mp hxF).2 (P.cliqueMatchingVerts_subset_verts hxB)
  have hA_inter : (P.A ∩ cliqueMatchingVerts B').card = s := by
    rw [hbi_eq P.A P.disjoint_A_cliqueMatchingVerts, Finset.card_biUnion (hpw P.A)]
    have h1 : ∀ C ∈ B' \ P.B, (P.A ∩ C).card = 1 := fun C hC ↦ by
      obtain ⟨v, hvA, w, hwP, rfl⟩ := hB'.mem_sdiff hC
      have hweq : w ∉ P.A := fun h ↦ hwP (P.A_subset_verts h)
      have heq : P.A ∩ {v, w} = {v} := by ext x; simp [hvA, hweq]
      rw [heq, Finset.card_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hF_inter : (F ∩ cliqueMatchingVerts B').card = s := by
    rw [hbi_eq F hF_disj, Finset.card_biUnion (hpw F)]
    have h1 : ∀ C ∈ B' \ P.B, (F ∩ C).card = 1 := fun C hC ↦ by
      obtain ⟨v, hvA, w, hwP, rfl⟩ := hB'.mem_sdiff hC
      have hvF : v ∉ F := fun h ↦ (Finset.mem_sdiff.mp h).2 (P.A_subset_verts hvA)
      have hwF : w ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwP⟩
      have heq : F ∩ {v, w} = {w} := by ext x; simp [hvF, hwF]
      rw [heq, Finset.card_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hA_le : s ≤ P.aVal := by
    rw [← hA_inter]; exact Finset.card_le_card Finset.inter_subset_left
  have hF_split : (F ∩ cliqueMatchingVerts B').card + (F \ cliqueMatchingVerts B').card = F.card :=
    Finset.card_inter_add_card_sdiff F (cliqueMatchingVerts B')
  have hP_part : P.aVal + P.bVal + F.card = Fintype.card V := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P.verts)
    rw [P.verts_card] at h1
    change F.card + (P.aVal + P.bVal) = Fintype.card V at h1; omega
  have hB'_part :
      (Finset.univ \ cliqueMatchingVerts B').card + cliqueMatchingSize B' = Fintype.card V :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (cliqueMatchingVerts B'))
  change 2 * (Finset.univ \ cliqueMatchingVerts B').card + cliqueMatchingSize B' =
    2 * P.aVal + P.bVal + 2 * (F \ cliqueMatchingVerts B').card
  omega

/-- Lower bound `2 * P.aVal + P.bVal ≤ 2 * a' + b'` for any enlarged clique matching `B'`. -/
theorem two_mul_aVal_add_bVal_le_two_mul_a'_add_b' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : CIMatching G} {B' : Finset (Finset V)}
    (hB' : IsEnlargedCliqueMatching P B') :
    2 * P.aVal + P.bVal ≤
      2 * (Finset.univ \ cliqueMatchingVerts B').card + cliqueMatchingSize B' := by
  have h := enlarged_two_mul_compl_add_size_eq hB'; omega

/-- Upper bound `diagFThreshold G K ≤ 2 * a' + b'` (`Bounds.tex:151`). -/
theorem diagFThreshold_le_two_mul_a'_add_b' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : CIMatching G} {B' : Finset (Finset V)}
    (hB' : IsEnlargedCliqueMatching P B') (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤
      ((2 * (Finset.univ \ cliqueMatchingVerts B').card + cliqueMatchingSize B' : ℕ) : ℝ) := by
  have hup := diagFThreshold_le_two_mul_card_sub_bVal
    (CIMatching.ofCliqueMatching G hB'.isCliqueMatching) K
  have hpart : (Finset.univ \ cliqueMatchingVerts B').card + cliqueMatchingSize B' =
      Fintype.card V :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (cliqueMatchingVerts B'))
  have hle : cliqueMatchingSize B' ≤ 2 * Fintype.card V := by omega
  have heq : 2 * Fintype.card V - cliqueMatchingSize B' =
      2 * (Finset.univ \ cliqueMatchingVerts B').card + cliqueMatchingSize B' := by omega
  rw [CIMatching.bVal_ofCliqueMatching] at hup
  have hcast : 2 * (Fintype.card V : ℝ) - (cliqueMatchingSize B' : ℝ) =
      ((2 * Fintype.card V - cliqueMatchingSize B' : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
  rwa [hcast, heq] at hup

/-- Proposition `\label{prop:eq}` (`Bounds.tex:153-183`): for any enlarged clique matching `B'` of
`P`, `(Finset.univ \ cliqueMatchingVerts B') ⊆ P.A ↔ 2 * P.aVal + P.bVal = 2 * a' + b'`. -/
theorem enlarged_compl_subset_A_iff_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : CIMatching G} {B' : Finset (Finset V)}
    (hB' : IsEnlargedCliqueMatching P B') :
    (Finset.univ \ cliqueMatchingVerts B') ⊆ P.A ↔
      2 * P.aVal + P.bVal =
        2 * (Finset.univ \ cliqueMatchingVerts B').card + cliqueMatchingSize B' := by
  have heq := enlarged_two_mul_compl_add_size_eq hB'
  have hsub_iff : (Finset.univ \ cliqueMatchingVerts B') ⊆ P.A ↔
      ((Finset.univ \ P.verts) \ cliqueMatchingVerts B').card = 0 := by
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    refine ⟨fun h x hx ↦ by_contra fun hxB' ↦ (Finset.mem_sdiff.mp hx).2
      (P.A_subset_verts (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxB'⟩))),
      fun h x hx ↦ ?_⟩
    have hxB' := (Finset.mem_sdiff.mp hx).2
    by_contra hxA
    have hxV : x ∉ P.verts := fun hmem ↦ by
      rcases CIMatching.mem_verts.mp hmem with ha | hb
      exacts [hxA ha, hxB' (cliqueMatchingVerts_mono hB'.subset hb)]
    exact hxB' (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxV⟩))
  rw [hsub_iff]; omega

/-- Sharp repair of Corollary `\label{cor:LR}` (`Bounds.tex:184-189`): when an enlarged clique
matching `B'` of `P` satisfies `A' ⊆ P.A`, `P` is `L`-maximal, `ofCliqueMatching G B'` is
`R`-maximal, `b' = b(G)`, `v_G(k) = (2n - b(G))(k - 1)`, and `c_G(\mathfrak{m}) = 2n - b(G)`. -/
theorem cor_LR_repair {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : CIMatching G} {B' : Finset (Finset V)} (hB' : IsEnlargedCliqueMatching P B')
    (hsub : (Finset.univ \ cliqueMatchingVerts B') ⊆ P.A)
    (K : Type*) [CommRing K] [Nontrivial K] :
    P.IsLMaximal ∧
      (CIMatching.ofCliqueMatching G hB'.isCliqueMatching).IsRMaximal ∧
      cliqueMatchingSize B' = cliqueMatchingNumber G ∧
      (∀ {k : ℕ}, 1 ≤ k →
        diagNu G K k = (2 * Fintype.card V - cliqueMatchingNumber G) * (k - 1)) ∧
      diagFThreshold G K = 2 * (Fintype.card V : ℝ) - (cliqueMatchingNumber G : ℝ) := by
  have heq := (enlarged_compl_subset_A_iff_eq hB').mp hsub
  have hpart : (Finset.univ \ cliqueMatchingVerts B').card + cliqueMatchingSize B' =
      Fintype.card V :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (cliqueMatchingVerts B'))
  have h2n : 2 * Fintype.card V - cliqueMatchingSize B' = 2 * P.aVal + P.bVal := by omega
  have hL : P.IsLMaximal := (CIMatching.isLMaximal_iff).mpr fun Q ↦ by
    have hlo := two_mul_aVal_add_bVal_mul_pred_le_diagNu Q ℤ (by decide : 1 ≤ 2)
    have hhi := diagNu_le_two_mul_card_sub_bVal
      (CIMatching.ofCliqueMatching G hB'.isCliqueMatching) ℤ (by decide : 1 ≤ 2)
    rw [CIMatching.bVal_ofCliqueMatching] at hhi; omega
  have hR : (CIMatching.ofCliqueMatching G hB'.isCliqueMatching).IsRMaximal :=
    (CIMatching.isRMaximal_iff).mpr fun Q ↦ by
      have hlo := two_mul_aVal_add_bVal_mul_pred_le_diagNu P ℤ (by decide : 1 ≤ 2)
      have hhi := diagNu_le_two_mul_card_sub_bVal Q ℤ (by decide : 1 ≤ 2)
      have hQb := Q.aVal_add_bVal_le_card
      rw [CIMatching.bVal_ofCliqueMatching]; omega
  have hbG : cliqueMatchingSize B' = cliqueMatchingNumber G :=
    (CIMatching.isRMaximal_iff_bVal_eq_cliqueMatchingNumber _).mp hR
  have hnu : ∀ {k : ℕ}, 1 ≤ k →
      diagNu G K k = (2 * Fintype.card V - cliqueMatchingNumber G) * (k - 1) := fun hk ↦ by
    refine le_antisymm (diagNu_le_two_mul_card_sub_cliqueMatchingNumber G K hk) ?_
    have hlo := two_mul_aVal_add_bVal_mul_pred_le_diagNu P K hk
    rwa [← h2n, hbG] at hlo
  have hft : diagFThreshold G K = 2 * (Fintype.card V : ℝ) - (cliqueMatchingNumber G : ℝ) := by
    have h := diagFThreshold_eq_of_diagNu_eq G K (fun hk ↦ hnu hk)
    have hle : cliqueMatchingNumber G ≤ 2 * Fintype.card V :=
      (cliqueMatchingNumber_le_card G).trans (by omega)
    rwa [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat] at h
  exact ⟨hL, hR, hbG, hnu, hft⟩

/-- Equality form of `cor_LR_repair` (`Bounds.tex:184-189`). -/
theorem cor_LR_repair_of_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : CIMatching G} {B' : Finset (Finset V)} (hB' : IsEnlargedCliqueMatching P B')
    (heq : 2 * P.aVal + P.bVal =
      2 * (Finset.univ \ cliqueMatchingVerts B').card + cliqueMatchingSize B')
    (K : Type*) [CommRing K] [Nontrivial K] :
    P.IsLMaximal ∧
      (CIMatching.ofCliqueMatching G hB'.isCliqueMatching).IsRMaximal ∧
      cliqueMatchingSize B' = cliqueMatchingNumber G ∧
      (∀ {k : ℕ}, 1 ≤ k →
        diagNu G K k = (2 * Fintype.card V - cliqueMatchingNumber G) * (k - 1)) ∧
      diagFThreshold G K = 2 * (Fintype.card V : ℝ) - (cliqueMatchingNumber G : ℝ) :=
  cor_LR_repair hB' ((enlarged_compl_subset_A_iff_eq hB').mpr heq) K

/-- `SimpleGraph.pathGraph 3` satisfies both conditions of Proposition `\label{prop:eq}` via
`P = ({0, 2}, ∅)` and `B' = {{0, 1}}`. -/
theorem pathGraph_three_satisfies_prop_eq :
    ∃ (P : CIMatching (SimpleGraph.pathGraph 3)) (B' : Finset (Finset (Fin 3))),
      0 < P.aVal ∧ 2 * P.aVal + P.bVal = 4 ∧ IsEnlargedCliqueMatching P B' ∧
      (Finset.univ \ cliqueMatchingVerts B') ⊆ P.A ∧
      2 * P.aVal + P.bVal =
        2 * (Finset.univ \ cliqueMatchingVerts B').card + cliqueMatchingSize B' := by
  have hA : (SimpleGraph.pathGraph 3).IsIndepSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  let P := CIMatching.ofIndepSet (SimpleGraph.pathGraph 3) hA
  have hPA : P.A = {0, 2} := rfl
  have hPB : P.B = ∅ := rfl
  let B' : Finset (Finset (Fin 3)) := {{0, 1}}
  have hB' : IsEnlargedCliqueMatching P B' := by
    refine (isEnlargedCliqueMatching_iff).mpr
      ⟨isCliqueMatching_of_fin _ (by decide) (by decide), Finset.empty_subset B', fun C hC ↦ ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hC
    refine ⟨0, by simp [hPA], 1, ?_, hC.1⟩
    simp [hPA, hPB]
  have hsub : (Finset.univ \ cliqueMatchingVerts B') ⊆ P.A := fun x hx ↦ by
    have hxB' : x ∉ cliqueMatchingVerts B' := (Finset.mem_sdiff.mp hx).2
    fin_cases x
    · simp [hPA]
    · exact False.elim (hxB' (mem_cliqueMatchingVerts.mpr ⟨{0, 1}, by simp [B'], by simp⟩))
    · simp [hPA]
  have hPa : P.aVal = 2 := by simp [P, CIMatching.aVal_ofIndepSet]
  have hPb : P.bVal = 0 := CIMatching.bVal_ofIndepSet _ _
  exact ⟨P, B', by omega, by omega, hB', hsub, (enlarged_compl_subset_A_iff_eq hB').mp hsub⟩

/-- Counterexample refuting the literal statement of Corollary `\label{cor:LR}` (`Bounds.tex:185`):
`SimpleGraph.pathGraph 3` admits no `CI`-matching that is both `L`-maximal and `R`-maximal. -/
theorem not_exists_isLMaximal_and_isRMaximal_pathGraph_three :
    ¬ ∃ Q : CIMatching (SimpleGraph.pathGraph 3), Q.IsLMaximal ∧ Q.IsRMaximal := by
  rintro ⟨Q, hQL, hQR⟩
  obtain ⟨P, -, -, hP4, -, -, -⟩ := pathGraph_three_satisfies_prop_eq
  have h4 : 4 ≤ 2 * Q.aVal + Q.bVal := by have := (CIMatching.isLMaximal_iff).mp hQL P; omega
  have hQle := Q.aVal_add_bVal_le_card; rw [Fintype.card_fin] at hQle
  have ha_pos : 0 < Q.aVal := by omega
  have hconn : (SimpleGraph.pathGraph 3).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by decide
    have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by decide
    fin_cases u <;> fin_cases v
    exacts [⟨SimpleGraph.Walk.nil⟩, ⟨h01.toWalk⟩, ⟨h01.toWalk.append h12.toWalk⟩,
      ⟨h01.symm.toWalk⟩, ⟨SimpleGraph.Walk.nil⟩, ⟨h12.toWalk⟩,
      ⟨h12.symm.toWalk.append h01.symm.toWalk⟩, ⟨h12.symm.toWalk⟩, ⟨SimpleGraph.Walk.nil⟩]
  exact not_isRMaximal_of_isLMaximal_of_aVal_pos hconn ha_pos hQR

end EnlargementAndCorLR

/-! ### 6. Bipartite Remark and Example `C_5` (`Bounds.tex:190-212`) -/

section BipartiteAndC5

/-- Every finite clique in a bipartite graph has cardinality at most `2`. -/
theorem clique_card_le_two_of_isBipartite {V : Type*} {G : SimpleGraph V} (hG : G.IsBipartite)
    {C : Finset V} (hC : G.IsClique (C : Set V)) : C.card ≤ 2 := by
  obtain ⟨col⟩ := hG
  have hinj : Set.InjOn col (C : Set V) := fun x hx y hy hxy ↦ by
    by_contra hne; exact col.valid (hC hx hy hne) hxy
  simpa [Fintype.card_fin] using Finset.card_le_card_of_injOn col (fun _ _ ↦ Finset.mem_univ _) hinj

/-- Remark (`Bounds.tex:190-192`): for any finite bipartite graph `G`,
`cliqueMatchingNumber G = 2 * matchingNum G`. -/
theorem cliqueMatchingNumber_eq_two_mul_matchingNum_of_isBipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    cliqueMatchingNumber G = 2 * matchingNum G := by
  classical
  refine le_antisymm ?_ (two_mul_matchingNum_le_cliqueMatchingNumber G)
  obtain ⟨B, hB, hBcard⟩ := exists_isCliqueMatching_cliqueMatchingNumber G
  have h2 : ∀ C ∈ B, C.card = 2 := fun C hC ↦
    le_antisymm (clique_card_le_two_of_isBipartite hG (hB.isClique hC)) (hB.two_le_card hC)
  let M : G.Subgraph :=
    { verts := (cliqueMatchingVerts B : Set V)
      Adj := fun u v ↦ ∃ C ∈ B, u ∈ C ∧ v ∈ C ∧ u ≠ v
      adj_sub := fun ⟨_, hC, hu, hv, huv⟩ ↦ (hB.isClique hC) hu hv huv
      edge_vert := fun ⟨_, hC, hu, _, _⟩ ↦
        Finset.mem_coe.mpr (mem_cliqueMatchingVerts.mpr ⟨_, hC, hu⟩)
      symm := ⟨fun _ _ ⟨C, hC, hu, hv, huv⟩ ↦ ⟨C, hC, hv, hu, huv.symm⟩⟩ }
  have hM : M.IsMatching := by
    intro v hv
    obtain ⟨C, hCB, hvC⟩ := mem_cliqueMatchingVerts.mp (Finset.mem_coe.mp hv)
    obtain ⟨w, hwC, hwv⟩ := Finset.exists_mem_ne (by rw [h2 C hCB]; decide) v
    refine ⟨w, ⟨C, hCB, hvC, hwC, hwv.symm⟩, fun y ⟨C', hC', hvC', hyC', hvy⟩ ↦ ?_⟩
    have hCeq : C' = C := mem_cliqueMatchingVerts_unique hB.2 hC' hvC' hCB hvC
    rw [hCeq] at hyC'
    by_contra hyw
    have hsub : ({v, w, y} : Finset V) ⊆ C := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl; exacts [hvC, hwC, hyC']
    have h3 : ({v, w, y} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hwv.symm, hvy]), Finset.card_pair (Ne.symm hyw)]
    have hle := Finset.card_le_card hsub
    rw [h3, h2 C hCB] at hle; omega
  have hverts : M.verts.ncard = cliqueMatchingSize B := by
    change Set.ncard (cliqueMatchingVerts B : Set V) = (cliqueMatchingVerts B).card
    exact Set.ncard_coe_finset _
  rw [← hBcard, ← hverts, verts_ncard_eq_two_mul_edgeSet_ncard_of_isMatching hM]
  exact Nat.mul_le_mul_left 2 (edgeSet_ncard_le_matchingNum hM)

/-- For any finite bipartite graph `G`,
`diagFThreshold G K = 2 * Fintype.card V - cliqueMatchingNumber G` (`Bounds.tex:190-192`). -/
theorem diagFThreshold_bipartite_eq_two_mul_card_sub_cliqueMatchingNumber {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = 2 * (Fintype.card V : ℝ) - (cliqueMatchingNumber G : ℝ) := by
  rw [diagFThreshold_bipartite_matchingNum hG K,
    cliqueMatchingNumber_eq_two_mul_matchingNum_of_isBipartite hG]
  push_cast; ring

/-- The `CI`-matching `P = ({0}, {{2, 3}})` on `SimpleGraph.cycleGraph 5` (`Bounds.tex:195`). -/
@[expose] noncomputable def c5P : CIMatching (SimpleGraph.cycleGraph 5) where
  A := {0}
  B := {{2, 3}}
  indep := by simp
  cliqueMatching := isCliqueMatching_of_fin _ (by decide) (by decide)
  no_edge := no_edge_of_fin _ _ (by decide)

@[simp] theorem c5P_A : c5P.A = {0} := rfl
@[simp] theorem c5P_B : c5P.B = {{2, 3}} := rfl

/-- The enlarged clique matching `B' = {{0, 1}, {2, 3}}` on `SimpleGraph.cycleGraph 5`. -/
@[expose] def c5B' : Finset (Finset (Fin 5)) := {{0, 1}, {2, 3}}

theorem c5B'_isCliqueMatching : IsCliqueMatching (SimpleGraph.cycleGraph 5) c5B' :=
  isCliqueMatching_of_fin _ (by decide) (by decide)

/-- The `CI`-matching `P' = (∅, {{0, 1}, {2, 3}})` on `SimpleGraph.cycleGraph 5`. -/
@[expose] noncomputable def c5P' : CIMatching (SimpleGraph.cycleGraph 5) :=
  CIMatching.ofCliqueMatching (SimpleGraph.cycleGraph 5) c5B'_isCliqueMatching

theorem c5P_aVal : c5P.aVal = 1 := by rw [aVal_eq, c5P_A]; decide

theorem c5P_bVal : c5P.bVal = 2 := by
  rw [bVal_eq, cliqueMatchingSize_eq_sum c5P.cliqueMatching.2, c5P_B, Finset.sum_singleton]
  decide

theorem two_mul_c5P_aVal_add_bVal : 2 * c5P.aVal + c5P.bVal = 4 := by
  rw [c5P_aVal, c5P_bVal]

private theorem cycleGraph_five_clique_card_le_two (C : Finset (Fin 5))
    (hC : (SimpleGraph.cycleGraph 5).IsClique (C : Set (Fin 5))) : C.card ≤ 2 := by
  by_contra h3
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have hlt : 1 < (C.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨z, hz⟩ := Finset.exists_mem_ne hlt y
  have hdec : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      ¬ ((SimpleGraph.cycleGraph 5).Adj a b ∧ (SimpleGraph.cycleGraph 5).Adj a c ∧
        (SimpleGraph.cycleGraph 5).Adj b c) := by decide
  exact hdec x y z hxy (Finset.ne_of_mem_erase hz.1).symm hz.2.symm
    ⟨hC hx hy hxy, hC hx (Finset.mem_of_mem_erase hz.1) (Finset.ne_of_mem_erase hz.1).symm,
     hC hy (Finset.mem_of_mem_erase hz.1) hz.2.symm⟩

private theorem cycleGraph_five_even_bVal (B : Finset (Finset (Fin 5)))
    (hB : IsCliqueMatching (SimpleGraph.cycleGraph 5) B) : Even (cliqueMatchingSize B) := by
  rw [cliqueMatchingSize_eq_sum hB.2]
  have h2 : ∀ C ∈ B, C.card = 2 := fun C hC ↦
    le_antisymm (cycleGraph_five_clique_card_le_two C (hB.isClique hC)) (hB.two_le_card hC)
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  exact ⟨B.card, by ring⟩

private theorem cycleGraph_five_two_mul_aVal_add_bVal_le_four
    (Q : CIMatching (SimpleGraph.cycleGraph 5)) : 2 * Q.aVal + Q.bVal ≤ 4 := by
  have hind : ∀ A : Finset (Fin 5), (SimpleGraph.cycleGraph 5).IsIndepSet (A : Set (Fin 5)) →
      A.card ≤ 2 := fun A hA ↦ by
    by_contra h3
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hlt : 1 < (A.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨z, hz⟩ := Finset.exists_mem_ne hlt y
    have hdec : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
        ¬ (¬ (SimpleGraph.cycleGraph 5).Adj a b ∧ ¬ (SimpleGraph.cycleGraph 5).Adj a c ∧
          ¬ (SimpleGraph.cycleGraph 5).Adj b c) := by decide
    exact hdec x y z hxy (Finset.ne_of_mem_erase hz.1).symm hz.2.symm
      ⟨hA hx hy hxy, hA hx (Finset.mem_of_mem_erase hz.1) (Finset.ne_of_mem_erase hz.1).symm,
       hA hy (Finset.mem_of_mem_erase hz.1) hz.2.symm⟩
  have heven : Even Q.bVal := cycleGraph_five_even_bVal Q.B Q.cliqueMatching
  have hQle := Q.aVal_add_bVal_le_card; rw [Fintype.card_fin] at hQle
  have hAle : Q.aVal ≤ 2 := hind Q.A Q.indep
  rcases Nat.lt_trichotomy Q.aVal 1 with ha0 | ha1 | ha2
  · rcases heven with ⟨m, hm⟩; omega
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ha1
    have hdisj_N : Disjoint ((SimpleGraph.cycleGraph 5).neighborFinset a) Q.verts := by
      refine Finset.disjoint_left.mpr fun v hv hvP ↦ ?_
      have hadj : (SimpleGraph.cycleGraph 5).Adj a v :=
        (SimpleGraph.mem_neighborFinset _ a v).mp hv
      rcases CIMatching.mem_verts.mp hvP with hvA | hvB
      · exact Q.indep (ha ▸ Finset.mem_singleton_self a) hvA (G := SimpleGraph.cycleGraph 5)
          hadj.ne hadj
      · exact Q.no_edge a (ha ▸ Finset.mem_singleton_self a) v hvB hadj
    have hcard_N : ((SimpleGraph.cycleGraph 5).neighborFinset a).card = 2 := by
      fin_cases a <;> decide
    have hle5 : ((SimpleGraph.cycleGraph 5).neighborFinset a).card + Q.verts.card ≤ 5 := by
      rw [← Finset.card_union_of_disjoint hdisj_N]; exact Finset.card_le_univ _
    rw [hcard_N, Q.verts_card] at hle5; omega
  · have hA2 : Q.A.card = 2 := by change Q.aVal = 2; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < Q.A.card)
    have hfil : ∀ a b : Fin 5, a ≠ b → ¬ (SimpleGraph.cycleGraph 5).Adj a b →
        (Finset.univ.filter fun v : Fin 5 ↦
          v ≠ a ∧ v ≠ b ∧ ¬ (SimpleGraph.cycleGraph 5).Adj a v ∧
            ¬ (SimpleGraph.cycleGraph 5).Adj b v).card ≤ 1 := by decide
    have hBle1 : Q.bVal ≤ 1 := by
      refine (Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        fun h ↦ Finset.disjoint_left.mp Q.disjoint_A_cliqueMatchingVerts (h ▸ hx) hv,
        fun h ↦ Finset.disjoint_left.mp Q.disjoint_A_cliqueMatchingVerts (h ▸ hy) hv,
        Q.no_edge x hx v hv, Q.no_edge y hy v hv⟩).trans (hfil x y hxy (Q.indep hx hy hxy))
    rcases heven with ⟨m, hm⟩; omega

theorem c5P_isLMaximal : c5P.IsLMaximal := by
  rw [CIMatching.isLMaximal_iff]; intro Q
  rw [two_mul_c5P_aVal_add_bVal]
  exact cycleGraph_five_two_mul_aVal_add_bVal_le_four Q

theorem isEnlargedCliqueMatching_c5P_c5B' : IsEnlargedCliqueMatching c5P c5B' := by
  refine (isEnlargedCliqueMatching_iff).mpr ⟨c5B'_isCliqueMatching, ?_, fun C hC ↦ ?_⟩
  · intro C hC; rw [c5P_B, Finset.mem_singleton] at hC; subst hC; simp [c5B']
  · rw [Finset.mem_sdiff, c5P_B, Finset.mem_singleton] at hC
    simp only [c5B', Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC.1 with rfl | rfl
    · refine ⟨0, by simp, 1, ?_, rfl⟩
      intro hmem
      rcases CIMatching.mem_verts.mp hmem with h1 | h1 <;> simp [c5P_B] at h1
    · exact absurd rfl hC.2

theorem univ_sdiff_cliqueMatchingVerts_c5B' :
    Finset.univ \ cliqueMatchingVerts c5B' = ({4} : Finset (Fin 5)) := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_cliqueMatchingVerts,
    Finset.mem_singleton, c5B', Finset.mem_insert]
  fin_cases v <;> decide

theorem two_mul_c5B'_compl_add_size :
    2 * (Finset.univ \ cliqueMatchingVerts c5B').card + cliqueMatchingSize c5B' = 6 := by
  rw [univ_sdiff_cliqueMatchingVerts_c5B', Finset.card_singleton,
    cliqueMatchingSize_eq_sum c5B'_isCliqueMatching.2, c5B', Finset.sum_pair (by decide)]
  decide

theorem cliqueMatchingNumber_cycleGraph_five :
    cliqueMatchingNumber (SimpleGraph.cycleGraph 5) = 4 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (cliqueMatchingNumberSet_nonempty _) ?_
    rintro m ⟨B, hB, rfl⟩
    have hle : cliqueMatchingSize B ≤ 5 := by simpa using cliqueMatchingSize_le_card B
    obtain ⟨t, ht⟩ := cycleGraph_five_even_bVal B hB
    omega
  · have hsz : cliqueMatchingSize c5B' = 4 := by
      rw [cliqueMatchingSize_eq_sum c5B'_isCliqueMatching.2, c5B', Finset.sum_pair (by decide)]
      decide
    exact hsz ▸ cliqueMatchingSize_le_cliqueMatchingNumber c5B'_isCliqueMatching

theorem diagFThreshold_cycleGraph_five (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold (SimpleGraph.cycleGraph 5) K = 5 := by
  simpa using diagFThreshold_odd_cycle (n := 5) (by decide) (by decide) K

/-- Erratum refuting `Bounds.tex:193`: `c5P' = (∅, {{0, 1}, {2, 3}})` on `C_5` is both `L`-maximal
and `R`-maximal. -/
theorem c5P'_isLMaximal_and_isRMaximal : c5P'.IsLMaximal ∧ c5P'.IsRMaximal := by
  have hb : c5P'.bVal = 4 := by
    rw [c5P', CIMatching.bVal_ofCliqueMatching, cliqueMatchingSize_eq_sum c5B'_isCliqueMatching.2,
      c5B', Finset.sum_pair (by decide)]
    decide
  refine ⟨(CIMatching.isLMaximal_iff).mpr fun Q ↦ ?_, ?_⟩
  · have ha : c5P'.aVal = 0 := CIMatching.aVal_ofCliqueMatching _ _
    rw [ha, hb]
    exact cycleGraph_five_two_mul_aVal_add_bVal_le_four Q
  · exact (CIMatching.isRMaximal_iff_bVal_eq_cliqueMatchingNumber _).mpr
      (hb.trans cliqueMatchingNumber_cycleGraph_five.symm)

theorem exists_isLMaximal_and_isRMaximal_cycleGraph_five :
    ∃ P : CIMatching (SimpleGraph.cycleGraph 5), P.IsLMaximal ∧ P.IsRMaximal :=
  ⟨c5P', c5P'_isLMaximal_and_isRMaximal⟩

end BipartiteAndC5

end Papers.arxiv_2608_28083
