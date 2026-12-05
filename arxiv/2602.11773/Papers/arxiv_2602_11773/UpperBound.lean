module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Gutowski, Mikołaj Rams, "A Note on
   the Complexity of Directed Clique", arXiv:2602.11773 (v1), https://arxiv.org/abs/2602.11773v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedClique
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Order.Sum.Order
import Mathlib.Tactic

/-!
# Tournament Upper Bound on the Directed Clique Number

This module formalizes Section 3 ("Upper bound") of Grzegorz Gutowski and Mikołaj Rams,
"A Note on the Complexity of Directed Clique" (`arXiv:2602.11773v1`), under standard Lean
axioms:

1. **Quadratic vertex lower bound (`upper_bound_card`, `upper_bound_natCard`)**:
   every finite tournament `T` with `1 ≤ t ≤ T.directedCliqueNum` satisfies
   `(t + 1).choose 2 ≤ Fintype.card V` (and `≤ Nat.card V`). The proof proceeds by induction on
   `t`: for `t + 1` (`1 ≤ t`), any linear ordering `l₀` yields a `(t + 1)`-clique `U` in
   `T.backedgeGraph l₀`, hence a transitive subtournament on `U`; concatenating an optimal linear
   ordering `l'` on `Uᶜ` before the reversed restriction `l''` on `U` gives a linear ordering `l`
   whose backedge graph contains no edges inside `U`, forcing any `(t + 1)`-clique in
   `T.backedgeGraph l` to leave at least `t` vertices in `Uᶜ` and yielding
   `t ≤ (T.induce (U : Set V)ᶜ).directedCliqueNum`.
2. **Square-root upper bound (`cor_upper_bound`, `cor_upper_bound_natCard`)**:
   every finite tournament `T` satisfies `(T.directedCliqueNum : ℝ) ≤ Real.sqrt (2 * card V)`.
3. **Non-vacuity witnesses (`upper_bound_boundary_witnesses`)**:
   concrete checks on `Fin 0` (empty tournament), the transitive `1`-vertex tournament on `Fin 1`,
   and the cyclic `3`-tournament `Digraph.cycTournamentFinThree` (`t = 2`, `(2 + 1).choose 2 = 3`).

## Main declarations

- `Papers.arxiv_2602_11773.upper_bound_card`
- `Papers.arxiv_2602_11773.upper_bound_natCard`
- `Papers.arxiv_2602_11773.cor_upper_bound`
- `Papers.arxiv_2602_11773.cor_upper_bound_natCard`
- `Papers.arxiv_2602_11773.upper_bound_boundary_witnesses`

## Source correspondence

- `directed_clique.tex` (`arXiv:2602.11773v1`):
  - `\label{thm:upper_bound}`: `upper_bound_card`, `upper_bound_natCard`.
  - `\label{cor:upper_bound}`: `cor_upper_bound`, `cor_upper_bound_natCard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_11773

@[instance_reducible]
private def revLinearOrder {V : Type*} (l : LinearOrder V) : LinearOrder V :=
  let _ := l
  LinearOrder.lift' (OrderDual.toDual : V → Vᵒᵈ) OrderDual.toDual.injective

private noncomputable def concatMap {V : Type*} (U : Set V) (v : V) : ↥Uᶜ ⊕ₗ ↥U :=
  let _ := Classical.decPred (· ∈ U)
  if hv : v ∈ U then toLex (.inr ⟨v, hv⟩) else toLex (.inl ⟨v, hv⟩)

private lemma concatMap_injective {V : Type*} (U : Set V) :
    Function.Injective (concatMap U) := by
  classical
  intro u v huv
  dsimp only [concatMap] at huv
  split_ifs at huv with hu hv hv
  · exact congrArg Subtype.val (Sum.inr.inj (congrArg ofLex huv))
  · exact nomatch (by simpa using congrArg ofLex huv :
      (Sum.inr ⟨u, hu⟩ : ↥Uᶜ ⊕ ↥U) = Sum.inl ⟨v, hv⟩)
  · exact nomatch (by simpa using congrArg ofLex huv :
      (Sum.inl ⟨u, hu⟩ : ↥Uᶜ ⊕ ↥U) = Sum.inr ⟨v, hv⟩)
  · exact congrArg Subtype.val (Sum.inl.inj (congrArg ofLex huv))

@[instance_reducible]
private noncomputable def concatLinearOrder {V : Type*} (U : Set V)
    (l' : LinearOrder ↥Uᶜ) (l'' : LinearOrder ↥U) : LinearOrder V :=
  let lsum : LinearOrder (↥Uᶜ ⊕ₗ ↥U) := @Sum.Lex.linearOrder ↥Uᶜ ↥U l' l''
  @LinearOrder.lift' V (↥Uᶜ ⊕ₗ ↥U) lsum (concatMap U) (concatMap_injective U)

private lemma concatLinearOrder_lt_of_mem {V : Type*} (U : Set V)
    (l' : LinearOrder ↥Uᶜ) (l'' : LinearOrder ↥U) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    @LT.lt V (concatLinearOrder U l' l'').toLT x y ↔ @LT.lt ↥U l''.toLT ⟨x, hx⟩ ⟨y, hy⟩ := by
  change @LT.lt (↥Uᶜ ⊕ₗ ↥U) (@Sum.Lex.linearOrder ↥Uᶜ ↥U l' l'').toLT
      (concatMap U x) (concatMap U y) ↔ _
  dsimp only [concatMap]
  split_ifs
  exact @Sum.Lex.inr_lt_inr_iff ↥Uᶜ ↥U l'.toLT l''.toLT ⟨x, hx⟩ ⟨y, hy⟩

private lemma concatLinearOrder_lt_of_notMem {V : Type*} (U : Set V)
    (l' : LinearOrder ↥Uᶜ) (l'' : LinearOrder ↥U) {x y : V} (hx : x ∉ U) (hy : y ∉ U) :
    @LT.lt V (concatLinearOrder U l' l'').toLT x y ↔ @LT.lt ↥Uᶜ l'.toLT ⟨x, hx⟩ ⟨y, hy⟩ := by
  change @LT.lt (↥Uᶜ ⊕ₗ ↥U) (@Sum.Lex.linearOrder ↥Uᶜ ↥U l' l'').toLT
      (concatMap U x) (concatMap U y) ↔ _
  dsimp only [concatMap]
  split_ifs
  exact @Sum.Lex.inl_lt_inl_iff ↥Uᶜ ↥U l'.toLT l''.toLT ⟨x, hx⟩ ⟨y, hy⟩

private lemma backedgeGraph_induce_rev_eq_bot {V : Type*} {T : Digraph V}
    (hT : T.IsOriented) {l₀ : LinearOrder V} {S : Set V}
    (hS : (T.backedgeGraph l₀).IsClique S) :
    (T.induce S).backedgeGraph (revLinearOrder (@Subtype.instLinearOrder V l₀ (· ∈ S))) = ⊥ := by
  let l'' := revLinearOrder (@Subtype.instLinearOrder V l₀ (· ∈ S))
  have hcontra : ∀ ⦃a b : ↥S⦄, @LT.lt V l₀.toLT b.1 a.1 → T.Adj b.1 a.1 → False := by
    intro a b hlt hba
    have hadj := hS b.2 a.2 (@ne_of_lt V l₀.toPreorder b.1 a.1 hlt)
    rw [Digraph.backedgeGraph_adj] at hadj
    rcases hadj with ⟨_, hab⟩ | ⟨hgt, _⟩
    · exact hT.not_adj_symm hab hba
    · exact @lt_asymm V l₀.toPreorder b.1 a.1 hlt hgt
  ext x y
  simp only [Digraph.backedgeGraph_adj, Digraph.induce_adj, SimpleGraph.bot_adj, iff_false]
  rintro (⟨hlt, hyx⟩ | ⟨hlt, hxy⟩)
  · exact hcontra hlt hyx
  · exact hcontra hlt hxy

/-- Every finite tournament `T` with `1 ≤ t ≤ T.directedCliqueNum` has at least
`(t + 1).choose 2` vertices. -/
theorem upper_bound_card {V : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ T.directedCliqueNum) :
    (t + 1).choose 2 ≤ Fintype.card V := by
  induction t generalizing V with
  | zero => omega
  | succ t' ih =>
    by_cases ht0 : t' = 0
    · subst ht0
      have hne : Nonempty V := by
        by_contra h
        rw [not_nonempty_iff] at h
        have h0 := Digraph.directedCliqueNum_of_isEmpty T
        omega
      simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := V))
    · have ht' : 1 ≤ t' := by omega
      let l₀ : LinearOrder V :=
        LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
      obtain ⟨s, hs⟩ := (T.backedgeGraph l₀).exists_isNClique_cliqueNum
      have hcard_le : t' + 1 ≤ s.card :=
        hs.card_eq ▸ ht2.trans (T.directedCliqueNum_le_cliqueNum l₀)
      obtain ⟨U, hUs, hUcard⟩ := Finset.exists_subset_card_eq hcard_le
      have hUclique : (T.backedgeGraph l₀).IsClique (U : Set V) := hs.isClique.subset hUs
      let U' : Set V := (U : Set V)ᶜ
      let T' : Digraph ↥U' := T.induce U'
      have hT' : T'.IsTournament := hT.induce U'
      let l'' : LinearOrder ↥(U : Set V) :=
        revLinearOrder (@Subtype.instLinearOrder V l₀ (· ∈ (U : Set V)))
      have hbot : (T.induce (U : Set V)).backedgeGraph l'' = ⊥ :=
        backedgeGraph_induce_rev_eq_bot hT.isOriented hUclique
      obtain ⟨l', hl'⟩ := T'.exists_linearOrder_cliqueFree
      classical
      let l : LinearOrder V := concatLinearOrder (U : Set V) l' l''
      obtain ⟨s₁, hs₁⟩ := (T.backedgeGraph l).exists_isNClique_cliqueNum
      have hKcard_le : t' + 1 ≤ s₁.card :=
        hs₁.card_eq ▸ ht2.trans (T.directedCliqueNum_le_cliqueNum l)
      obtain ⟨K, hKs₁, hKcard⟩ := Finset.exists_subset_card_eq hKcard_le
      have hKclique : (T.backedgeGraph l).IsClique (K : Set V) := hs₁.isClique.subset hKs₁
      have hKU_le : (K ∩ U).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
        by_contra hne
        obtain ⟨hxK, hxU⟩ := Finset.mem_inter.mp hx
        obtain ⟨hyK, hyU⟩ := Finset.mem_inter.mp hy
        have hadj : (T.backedgeGraph l).Adj x y := hKclique hxK hyK hne
        rw [Digraph.backedgeGraph_adj] at hadj
        have hadj_U : ((T.induce (U : Set V)).backedgeGraph l'').Adj ⟨x, hxU⟩ ⟨y, hyU⟩ := by
          rw [Digraph.backedgeGraph_adj, Digraph.induce_adj, Digraph.induce_adj]
          rcases hadj with ⟨hlt, hyx⟩ | ⟨hlt, hxy⟩
          · exact .inl ⟨(concatLinearOrder_lt_of_mem (U : Set V) l' l'' hxU hyU).mp hlt, hyx⟩
          · exact .inr ⟨(concatLinearOrder_lt_of_mem (U : Set V) l' l'' hyU hxU).mp hlt, hxy⟩
        rw [hbot] at hadj_U
        exact hadj_U
      let K' : Finset ↥U' := K.subtype (· ∈ U')
      have hK'card : t' ≤ K'.card := by
        have hpart := Finset.card_sdiff_add_card_inter K U
        have hsdiff_eq : K \ U = K.filter (· ∈ U') := by
          ext v
          simp [U']
        rw [Finset.card_subtype, ← hsdiff_eq]
        omega
      have hK'clique : (T'.backedgeGraph l').IsClique (K' : Set ↥U') := by
        intro a ha b hb hab
        have haK : a.1 ∈ K := Finset.mem_subtype.mp ha
        have hbK : b.1 ∈ K := Finset.mem_subtype.mp hb
        have hadj : (T.backedgeGraph l).Adj a.1 b.1 :=
          hKclique haK hbK (Subtype.val_injective.ne hab)
        rw [Digraph.backedgeGraph_adj] at hadj ⊢
        rcases hadj with ⟨hlt, hba⟩ | ⟨hlt, hab'⟩
        · exact .inl ⟨(concatLinearOrder_lt_of_notMem (U : Set V) l' l'' a.2 b.2).mp hlt,
            Digraph.induce_adj.mpr hba⟩
        · exact .inr ⟨(concatLinearOrder_lt_of_notMem (U : Set V) l' l'' b.2 a.2).mp hlt,
            Digraph.induce_adj.mpr hab'⟩
      obtain ⟨K₀, hK₀sub, hK₀card⟩ := Finset.exists_subset_card_eq hK'card
      have hK₀ : (T'.backedgeGraph l').IsNClique t' K₀ := ⟨hK'clique.subset hK₀sub, hK₀card⟩
      have ht'_le_dc : t' ≤ T'.directedCliqueNum := by
        by_contra! hlt
        exact (hl'.mono hlt) K₀ hK₀
      have hIH : (t' + 1).choose 2 ≤ Fintype.card ↥U' := ih hT' ht' ht'_le_dc
      have hcard_sum : Fintype.card ↥U' + U.card = Fintype.card V := by
        have hc :
            Fintype.card {v : V // v ∉ U} = Fintype.card V - Fintype.card {v : V // v ∈ U} :=
          Fintype.card_subtype_compl (· ∈ U)
        have hcoe : Fintype.card {v : V // v ∈ U} = U.card := Fintype.card_coe U
        have hle : U.card ≤ Fintype.card V := Finset.card_le_univ U
        change Fintype.card {v : V // v ∈ U'} + U.card = Fintype.card V
        have hU' : Fintype.card {v : V // v ∈ U'} = Fintype.card {v : V // v ∉ U} := by
          refine Fintype.card_congr ?_
          exact ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        omega
      rw [Nat.choose_succ_succ' (t' + 1) 1, Nat.choose_one_right]
      change (t' + 1) + (t' + 1).choose 2 ≤ Fintype.card V
      omega

/-- Every finite tournament `T` with `1 ≤ t ≤ T.directedCliqueNum` satisfies
`(t + 1).choose 2 ≤ Nat.card V`. -/
theorem upper_bound_natCard {V : Type*} [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ T.directedCliqueNum) :
    (t + 1).choose 2 ≤ Nat.card V := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact upper_bound_card hT ht1 ht2

private lemma two_mul_choose_two_succ (n : ℕ) : 2 * (n + 1).choose 2 = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]
    change 2 * ((n + 1) + (n + 1).choose 2) = (n + 1) * (n + 1 + 1)
    linarith

/-- For every finite tournament `T`,
`(T.directedCliqueNum : ℝ) ≤ Real.sqrt (2 * (Fintype.card V : ℝ))`. -/
theorem cor_upper_bound {V : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament) :
    (T.directedCliqueNum : ℝ) ≤ Real.sqrt (2 * (Fintype.card V : ℝ)) := by
  by_cases ht0 : T.directedCliqueNum = 0
  · rw [ht0]
    simp
  · have ht1 : 1 ≤ T.directedCliqueNum := Nat.pos_of_ne_zero ht0
    have hchoose := upper_bound_card hT ht1 le_rfl
    have hsq_nat : T.directedCliqueNum ^ 2 ≤ 2 * Fintype.card V := by
      have h1 : T.directedCliqueNum ^ 2 ≤ T.directedCliqueNum * (T.directedCliqueNum + 1) := by
        rw [sq]
        exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      have h2 : T.directedCliqueNum * (T.directedCliqueNum + 1) ≤ 2 * Fintype.card V := by
        rw [← two_mul_choose_two_succ]
        exact Nat.mul_le_mul_left 2 hchoose
      exact h1.trans h2
    have hsq_real : (T.directedCliqueNum : ℝ) ^ 2 ≤ 2 * (Fintype.card V : ℝ) := by
      exact_mod_cast hsq_nat
    exact Real.le_sqrt_of_sq_le hsq_real

/-- For every finite tournament `T`,
`(T.directedCliqueNum : ℝ) ≤ Real.sqrt (2 * (Nat.card V : ℝ))`. -/
theorem cor_upper_bound_natCard {V : Type*} [Finite V] {T : Digraph V} (hT : T.IsTournament) :
    (T.directedCliqueNum : ℝ) ≤ Real.sqrt (2 * (Nat.card V : ℝ)) := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact cor_upper_bound hT

/-- Concrete non-vacuity and sharpness witnesses on `Fin 0`, the `1`-vertex transitive tournament,
and the cyclic `3`-tournament `Digraph.cycTournamentFinThree`. -/
theorem upper_bound_boundary_witnesses :
    ((⊥ : Digraph (Fin 0)).directedCliqueNum = 0 ∧
        ((⊥ : Digraph (Fin 0)).directedCliqueNum : ℝ) ≤
          Real.sqrt (2 * (Fintype.card (Fin 0) : ℝ))) ∧
      ((1 + 1).choose 2 ≤ Fintype.card (Fin 1) ∧
        ((Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin 1))).directedCliqueNum : ℝ) ≤
          Real.sqrt (2 * (Fintype.card (Fin 1) : ℝ))) ∧
      ((2 + 1).choose 2 ≤ Fintype.card (Fin 3) ∧
        (Digraph.cycTournamentFinThree.directedCliqueNum : ℝ) ≤
          Real.sqrt (2 * (Fintype.card (Fin 3) : ℝ))) := by
  have hT0 : (⊥ : Digraph (Fin 0)).IsTournament :=
    Digraph.isTournament_iff_isLoopless_and_forall_ne.mpr
      ⟨Digraph.isLoopless_bot, fun u _ _ ↦ Fin.elim0 u⟩
  refine ⟨⟨Digraph.directedCliqueNum_of_isEmpty _, cor_upper_bound hT0⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact upper_bound_card
      (Digraph.isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin 1)))
      le_rfl (by rw [Digraph.directedCliqueNum_ofLinearOrder])
  · exact cor_upper_bound (Digraph.isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin 1)))
  · exact upper_bound_card Digraph.isTournament_cycTournamentFinThree (by decide)
      (by rw [Digraph.directedCliqueNum_cycTournamentFinThree])
  · exact cor_upper_bound Digraph.isTournament_cycTournamentFinThree

end Papers.arxiv_2602_11773
