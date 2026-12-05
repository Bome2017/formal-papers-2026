module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa-Marie Jaser, Jacobo Torán, "The blue
   pebbling cost and the space in tree-like and negative Resolution", arXiv:2608.06443,
   https://arxiv.org/abs/2608.06443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06443.NegativeResolutionBase
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Sharp Rooted Negative Resolution Space on `P_4` (Disproof of Literal Lemma 4)

This module proves that on the 4-vertex directed path `P_4 = (0 → 1 → 2 → 3)`:
- `Blue(P_4, 3) = 2`, so the literal rooted clause-space bound `Blue(G_{B,t}) + 4` stated in
  Lemma 4 (`newversion-3.tex:1358-1361`) equals `6`;
- `pebOr P_4 3` admits **no** rooted negative Resolution refutation in clause space `6`
  (`not_rootedNRefutableInSpace_pebOr_P4_six`), proved via an inductive invariant;
- `pebOr P_4 3` **does** admit a rooted negative Resolution refutation in clause space `7`
  (`rootedNRefutableInSpace_pebOr_P4_seven`), showing the exact rooted clause space is `7`.

## Main definitions

* `Papers.arxiv_2608_06443.path4Digraph`: the 4-vertex directed path `0 → 1 → 2 → 3`.

## Main results

* `Papers.arxiv_2608_06443.bluePrice_path4Digraph`: `bluePrice path4Digraph 3 = 2`.
* `Papers.arxiv_2608_06443.not_rootedNRefutableInSpace_pebOr_P4_six`: refutation of the literal
  rooted space-`6` bound on `P_4`.
* `Papers.arxiv_2608_06443.rootedNRefutableInSpace_pebOr_P4_seven`: explicit space-`7` rooted
  negative Resolution refutation of `pebOr P_4 3`.
-/

public section

namespace Papers.arxiv_2608_06443

open Cslib.Pebbling Cslib.Logic.PL

section P4Disproof

/-- The 4-vertex directed path `P_4 = (0 → 1 → 2 → 3)` on `Fin 4`. -/
def path4Digraph : Digraph (Fin 4) where
  Adj u v := v.val = u.val + 1

/-- Well-foundedness of `path4Digraph`. -/
theorem wellFounded_path4Digraph : WellFounded path4Digraph.Adj :=
  (InvImage.wf Fin.val wellFounded_lt).mono fun _ _ huv => by
    change _ < _; change _ = _ at huv; omega

/-- `Blue(P_4, 3) = 2`. -/
theorem bluePrice_path4Digraph : bluePrice path4Digraph (3 : Fin 4) = 2 := by
  have hwin1 : BlueWins path4Digraph 1 ∅ {(3 : Fin 4)} := by
    refine .step_any (2 : Fin 4)
      (.win (Finset.mem_singleton_self _) fun u hu => by
        have : u = (2 : Fin 4) := Fin.ext (by change 3 = u.val + 1 at hu; omega)
        exact this ▸ Finset.mem_insert_self _ _) ?_
    refine .step_any (1 : Fin 4)
      (.win (Finset.mem_insert_self _ _) fun u hu => by
        have : u = (1 : Fin 4) := Fin.ext (by change 2 = u.val + 1 at hu; omega)
        exact this ▸ Finset.mem_insert_self _ _) ?_
    refine .step_any (0 : Fin 4)
      (.win (Finset.mem_insert_self _ _) fun u hu => by
        have : u = (0 : Fin 4) := Fin.ext (by change 1 = u.val + 1 at hu; omega)
        exact this ▸ Finset.mem_insert_self _ _) ?_
    exact .win (Finset.mem_insert_self _ _) fun u hu => by change 0 = u.val + 1 at hu; omega
  apply le_antisymm (bluePriceFrom_le hwin1)
  obtain ⟨h1, hw⟩ := blueWins_bluePriceFrom_sub_one (Finset.notMem_empty (3 : Fin 4)) hwin1
  by_contra hlt
  have h0 : bluePriceFrom path4Digraph ∅ (3 : Fin 4) - 1 = 0 := by omega
  rw [h0] at hw
  cases hw with
  | win hr hpred =>
    have hreq : _ = (3 : Fin 4) := Finset.mem_singleton.1 hr
    rw [hreq] at hpred
    exact Finset.notMem_empty (2 : Fin 4) (hpred (2 : Fin 4) rfl)

/-- Helper constructors for clauses of `pebOr path4Digraph 3`. -/
private def p4Lit (v : Fin 4) (b s : Bool) : Literal (Fin 4 × Bool) := ((v, b), s)
private def p4UnitNeg (v : Fin 4) (b : Bool) : SetClause (Fin 4 × Bool) := {p4Lit v b false}
private def p4UnitPos0 (b : Bool) : SetClause (Fin 4 × Bool) := {p4Lit (0 : Fin 4) b true}
private def p4Src : SetClause (Fin 4 × Bool) :=
  {p4Lit (0 : Fin 4) false true, p4Lit (0 : Fin 4) true true}
private def p4Ax (v : Fin 4) (hv : v.val < 3) (b : Bool) : SetClause (Fin 4 × Bool) :=
  {p4Lit v b false, p4Lit ⟨v.val + 1, by omega⟩ false true, p4Lit ⟨v.val + 1, by omega⟩ true true}
private def p4Half (v : Fin 4) (hv : v.val < 3) (b c : Bool) : SetClause (Fin 4 × Bool) :=
  {p4Lit v b false, p4Lit ⟨v.val + 1, by omega⟩ c true}

/-- The set of 29 clauses that can ever be formed without reaching `∅` in `pebOr path4Digraph 3`. -/
private def p4Allowed (C : SetClause (Fin 4 × Bool)) : Prop :=
  (∃ (v : Fin 4) (b : Bool), C = p4UnitNeg v b) ∨
  (∃ b : Bool, C = p4UnitPos0 b) ∨
  C = p4Src ∨
  (∃ (v : Fin 4) (hv : v.val < 3) (b : Bool), C = p4Ax v hv b) ∨
  (∃ (v : Fin 4) (hv : v.val < 3) (b c : Bool), C = p4Half v hv b c)

/-- Color-`b` level-0 unit clauses: `¬0_b` or `0_{!b}`. -/
private def p4InL0 (M : Finset (SetClause (Fin 4 × Bool))) (b : Bool) : Prop :=
  p4UnitNeg (0 : Fin 4) b ∈ M ∨ p4UnitPos0 (!b) ∈ M

/-- The exact 5-condition inductive invariant ruling out `∅` in rooted space `≤ 6` on `P_4`. -/
private def p4Inv (M : Finset (SetClause (Fin 4 × Bool))) : Prop :=
  let v0 : Fin 4 := 0
  let v1 : Fin 4 := 1
  (∀ C ∈ M, p4Allowed C) ∧
  ¬ (p4InL0 M false ∧ p4InL0 M true) ∧
  (∀ b c : Bool, p4InL0 M (!b) → p4Half v0 (by decide) b c ∈ M →
    p4UnitNeg v1 c ∉ M ∧ ∀ d : Bool, p4Half v1 (by decide) c d ∉ M) ∧
  (∀ c : Bool, p4Half v0 (by decide) false c ∈ M → p4Half v0 (by decide) true c ∈ M →
    p4UnitNeg v1 c ∉ M ∧ ∀ d : Bool, p4Half v1 (by decide) c d ∉ M)

/-- Helper computing `predList path4Digraph` at each vertex of `Fin 4`. -/
private theorem predList_path4_zero : predList path4Digraph (0 : Fin 4) = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun u hu => by
    have := (mem_predList path4Digraph).1 hu; change 0 = u.val + 1 at this; omega

private theorem predList_path4_succ (v : Fin 4) (hv : v.val < 3) :
    predList path4Digraph ⟨v.val + 1, by omega⟩ = [v] := by
  have hnodup : (predList path4Digraph ⟨v.val + 1, by omega⟩).Nodup :=
    nodup_predList path4Digraph _
  have hmem : ∀ u : Fin 4, u ∈ predList path4Digraph ⟨v.val + 1, by omega⟩ ↔ u = v := by
    intro u; rw [mem_predList]; constructor
    · intro h; exact Fin.ext (by change v.val + 1 = u.val + 1 at h; omega)
    · rintro rfl; rfl
  cases hl : predList path4Digraph ⟨v.val + 1, by omega⟩ with
  | nil => exact absurd ((hmem v).2 rfl) (by simp [hl])
  | cons a tl =>
    have ha : a = v := (hmem a).1 (by simp [hl])
    subst ha
    cases tl with
    | nil => rfl
    | cons b tl' =>
      have hb : b = a := (hmem b).1 (by simp [hl])
      subst hb
      rw [hl] at hnodup; simp at hnodup

/-- Every axiom of `toSetCNF (pebOr path4Digraph 3)` is one of the 9 explicit clauses of `P_4`. -/
private theorem mem_toSetCNF_pebOr_path4 {C : SetClause (Fin 4 × Bool)}
    (hC : C ∈ toSetCNF (pebOr path4Digraph (3 : Fin 4))) :
    C = p4UnitNeg (3 : Fin 4) false ∨ C = p4UnitNeg (3 : Fin 4) true ∨
    C = p4Src ∨ ∃ (v : Fin 4) (hv : v.val < 3) (b : Bool), C = p4Ax v hv b := by
  simp only [toSetCNF_eq_toFinset, List.mem_toFinset, List.mem_map, pebOr_eq_liftOrCNF,
    pebFormula_eq_cons, liftOrCNF_eq_flatMap,
    List.mem_flatMap] at hC
  obtain ⟨c, ⟨c₀, hc₀, hc_lift⟩, rfl⟩ := hC
  rcases List.mem_cons.1 hc₀ with rfl | hrest
  · simp only [liftOrClause_nil, liftOrClause_cons_false, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc_lift
    rcases hc_lift with rfl | rfl
    · exact Or.inl (by ext x; simp [p4UnitNeg, p4Lit])
    · exact Or.inr (Or.inl (by ext x; simp [p4UnitNeg, p4Lit]))
  · rcases List.mem_map.1 hrest with ⟨w, _, rfl⟩
    fin_cases w
    · change c ∈ liftOrClause (pebClause path4Digraph (0 : Fin 4)) at hc_lift
      simp only [pebClause_eq_append, predList_path4_zero, List.map_nil, List.nil_append,
        liftOrClause_nil, liftOrClause_cons_true,
        List.map_cons, List.map_nil, List.mem_singleton] at hc_lift
      subst hc_lift
      exact Or.inr (Or.inr (Or.inl (by ext x; simp [p4Src, p4Lit])))
    · change c ∈ liftOrClause (pebClause path4Digraph (1 : Fin 4)) at hc_lift
      have hpr : predList path4Digraph (1 : Fin 4) = [(0 : Fin 4)] :=
        predList_path4_succ (0 : Fin 4) (by decide)
      simp only [pebClause_eq_append, hpr, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append,
        liftOrClause_nil, liftOrClause_cons_true, liftOrClause_cons_false, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hc_lift
      rcases hc_lift with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨(0 : Fin 4), by decide, false,
          by ext x; simp [p4Ax, p4Lit]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨(0 : Fin 4), by decide, true,
          by ext x; simp [p4Ax, p4Lit]⟩))
    · change c ∈ liftOrClause (pebClause path4Digraph (2 : Fin 4)) at hc_lift
      have hpr : predList path4Digraph (2 : Fin 4) = [(1 : Fin 4)] :=
        predList_path4_succ (1 : Fin 4) (by decide)
      simp only [pebClause_eq_append, hpr, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append,
        liftOrClause_nil, liftOrClause_cons_true, liftOrClause_cons_false, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hc_lift
      rcases hc_lift with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨(1 : Fin 4), by decide, false,
          by ext x; simp [p4Ax, p4Lit]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨(1 : Fin 4), by decide, true,
          by ext x; simp [p4Ax, p4Lit]⟩))
    · change c ∈ liftOrClause (pebClause path4Digraph (3 : Fin 4)) at hc_lift
      have hpr : predList path4Digraph (3 : Fin 4) = [(2 : Fin 4)] :=
        predList_path4_succ (2 : Fin 4) (by decide)
      simp only [pebClause_eq_append, hpr, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append,
        liftOrClause_nil, liftOrClause_cons_true, liftOrClause_cons_false, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hc_lift
      rcases hc_lift with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨(2 : Fin 4), by decide, false,
          by ext x; simp [p4Ax, p4Lit]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨(2 : Fin 4), by decide, true,
          by ext x; simp [p4Ax, p4Lit]⟩))

/-- Membership of `p4Src` in `toSetCNF (pebOr path4Digraph 3)`. -/
private theorem p4Src_mem : p4Src ∈ toSetCNF (pebOr path4Digraph (3 : Fin 4)) := by
  simp only [toSetCNF_eq_toFinset, List.mem_toFinset, List.mem_map, pebOr_eq_liftOrCNF,
    pebFormula_eq_cons, liftOrCNF_eq_flatMap,
    List.mem_flatMap]
  refine ⟨[p4Lit (0 : Fin 4) false true, p4Lit (0 : Fin 4) true true], ?_, ?_⟩
  · refine ⟨pebClause path4Digraph (0 : Fin 4), List.mem_cons_of_mem _
      (List.mem_map.2 ⟨(0 : Fin 4), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩), ?_⟩
    simp [pebClause_eq_append, predList_path4_zero, liftOrClause_nil, liftOrClause_cons_true, p4Lit]
  · ext x; simp [p4Src, p4Lit]

/-- Membership of `p4Ax v hv b` in `toSetCNF (pebOr path4Digraph 3)`. -/
private theorem p4Ax_mem (v : Fin 4) (hv : v.val < 3) (b : Bool) :
    p4Ax v hv b ∈ toSetCNF (pebOr path4Digraph (3 : Fin 4)) := by
  simp only [toSetCNF_eq_toFinset, List.mem_toFinset, List.mem_map, pebOr_eq_liftOrCNF,
    pebFormula_eq_cons, liftOrCNF_eq_flatMap,
    List.mem_flatMap]
  refine ⟨[p4Lit v b false, p4Lit ⟨v.val + 1, by omega⟩ false true,
      p4Lit ⟨v.val + 1, by omega⟩ true true], ?_, ?_⟩
  · refine ⟨pebClause path4Digraph ⟨v.val + 1, by omega⟩, List.mem_cons_of_mem _
      (List.mem_map.2 ⟨⟨v.val + 1, by omega⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩), ?_⟩
    simp only [pebClause_eq_append, predList_path4_succ v hv, List.map_cons, List.map_nil,
      List.cons_append,
      List.nil_append, liftOrClause_nil, liftOrClause_cons_true, liftOrClause_cons_false,
        List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · ext x; simp [p4Ax, p4Lit]

/-- Helper: if `S ⊆ M` has `S.card = 7` and `M.card ≤ 6`, contradiction. -/
private theorem card_seven_not_le_six {α : Type*} {M : Finset α}
    (hM : M.card ≤ 6) {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α}
    (h1 : a₁ ∈ M) (h2 : a₂ ∈ M) (h3 : a₃ ∈ M) (h4 : a₄ ∈ M)
    (h5 : a₅ ∈ M) (h6 : a₆ ∈ M) (h7 : a₇ ∈ M)
    (hnd : ([a₁, a₂, a₃, a₄, a₅, a₆, a₇] : List α).Nodup) : False := by
  classical
  have hsub : ([a₁, a₂, a₃, a₄, a₅, a₆, a₇] : List α).toFinset ⊆ M := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at hcard
  simp at hcard
  omega

/-- Every negative resolution step between two `p4Allowed` clauses produces one of four explicit
resolvent forms. -/
private theorem p4_neg_resolvent_cases {c₁ c₂ : SetClause (Fin 4 × Bool)} {x : Fin 4 × Bool}
    (h1 : p4Allowed c₁) (h2 : p4Allowed c₂) (hneg : IsNegSetClause c₂)
    (hx1 : (x, true) ∈ c₁) (hx2 : (x, false) ∈ c₂) :
    (∃ b : Bool, c₁ = p4UnitPos0 b ∧ c₂ = p4UnitNeg (0 : Fin 4) b ∧
      setResolvent c₁ c₂ x = ∅) ∨
    (∃ b : Bool, c₁ = p4Src ∧ c₂ = p4UnitNeg (0 : Fin 4) b ∧
      setResolvent c₁ c₂ x = p4UnitPos0 (!b)) ∨
    (∃ (v : Fin 4) (hv : v.val < 3) (b c : Bool),
      c₁ = p4Ax v hv b ∧ c₂ = p4UnitNeg ⟨v.val + 1, by omega⟩ c ∧
      setResolvent c₁ c₂ x = p4Half v hv b (!c)) ∨
    (∃ (v : Fin 4) (hv : v.val < 3) (b c : Bool),
      c₁ = p4Half v hv b c ∧ c₂ = p4UnitNeg ⟨v.val + 1, by omega⟩ c ∧
      setResolvent c₁ c₂ x = p4UnitNeg v b) := by
  have hc2 : ∃ (w : Fin 4) (d : Bool), c₂ = p4UnitNeg w d := by
    rcases h2 with ⟨w, d, rfl⟩ | ⟨b, rfl⟩ | rfl | ⟨v, hv, b, rfl⟩ | ⟨v, hv, b, c, rfl⟩
    · exact ⟨w, d, rfl⟩
    · have := hneg (p4Lit (0 : Fin 4) b true) (by simp [p4UnitPos0]); simp [p4Lit] at this
    · have := hneg (p4Lit (0 : Fin 4) false true) (by simp [p4Src]); simp [p4Lit] at this
    · have := hneg (p4Lit ⟨v.val + 1, by omega⟩ false true) (by simp [p4Ax]); simp [p4Lit] at this
    · have := hneg (p4Lit ⟨v.val + 1, by omega⟩ c true) (by simp [p4Half]); simp [p4Lit] at this
  obtain ⟨w, d, rfl⟩ := hc2
  have hx_eq : x = (w, d) := by
    simp only [p4UnitNeg, p4Lit, Finset.mem_singleton, Prod.mk.injEq] at hx2
    exact hx2.1
  subst hx_eq
  rcases h1 with ⟨v, b, rfl⟩ | ⟨b, rfl⟩ | rfl | ⟨v, hv, b, rfl⟩ | ⟨v, hv, b, c, rfl⟩
  · simp [p4UnitNeg, p4Lit] at hx1
  · simp only [p4UnitPos0, p4Lit, Finset.mem_singleton, Prod.mk.injEq] at hx1
    rcases hx1 with ⟨⟨hw, hdb⟩, _⟩
    subst hw; subst hdb
    left; refine ⟨d, rfl, rfl, ?_⟩
    ext l; simp [setResolvent_eq_union, p4UnitPos0, p4UnitNeg, p4Lit]
  · simp only [p4Src, p4Lit, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx1
    rcases hx1 with ⟨⟨hw, hd⟩, _⟩ | ⟨⟨hw, hd⟩, _⟩
    · subst hw; subst hd
      right; left; refine ⟨false, rfl, rfl, ?_⟩
      decide
    · subst hw; subst hd
      right; left; refine ⟨true, rfl, rfl, ?_⟩
      decide
  · simp only [p4Ax, p4Lit, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx1
    rcases hx1 with ⟨_, hfl⟩ | ⟨⟨hw, hd⟩, _⟩ | ⟨⟨hw, hd⟩, _⟩
    · cases hfl
    · subst hw; subst hd
      right; right; left; refine ⟨v, hv, b, false, rfl, rfl, ?_⟩
      ext l
      simp only [setResolvent_eq_union, p4Ax, p4UnitNeg, p4Half, p4Lit, Finset.mem_union,
        Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl⟩)
        · exact Or.inl rfl
        · exact (hne rfl).elim
        · exact Or.inr rfl
        · exact (hne rfl).elim
      · rintro (rfl | rfl)
        · left; exact ⟨by simp, Or.inl rfl⟩
        · left; exact ⟨by simp, Or.inr (Or.inr rfl)⟩
    · subst hw; subst hd
      right; right; left; refine ⟨v, hv, b, true, rfl, rfl, ?_⟩
      ext l
      simp only [setResolvent_eq_union, p4Ax, p4UnitNeg, p4Half, p4Lit, Finset.mem_union,
        Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hne rfl).elim
        · exact (hne rfl).elim
      · rintro (rfl | rfl)
        · left; exact ⟨by simp, Or.inl rfl⟩
        · left; exact ⟨by simp, Or.inr (Or.inl rfl)⟩
  · simp only [p4Half, p4Lit, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx1
    rcases hx1 with ⟨_, hfl⟩ | ⟨⟨hw, hd⟩, _⟩
    · cases hfl
    · subst hw; subst hd
      right; right; right; refine ⟨v, hv, b, d, rfl, rfl, ?_⟩
      ext l
      simp only [setResolvent_eq_union, p4Half, p4UnitNeg, p4Lit, Finset.mem_union,
        Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hne, rfl | rfl⟩ | ⟨hne, rfl⟩)
        · rfl
        · exact (hne rfl).elim
        · exact (hne rfl).elim
      · rintro rfl
        left; exact ⟨by simp, Or.inl rfl⟩

/-- **Disproof of literal Lemma 4 (`newversion-3.tex:1358-1361`)**: on the 4-vertex path `P_4`,
`Blue(P_4) = 2` (so `Blue(P_4) + 4 = 6`), yet `pebOr P_4 3` admits **no** rooted negative
Resolution refutation in clause space `6`. -/
theorem not_rootedNRefutableInSpace_pebOr_P4_six :
    ¬ RootedNRefutableInSpace (toSetCNF (pebOr path4Digraph (3 : Fin 4))) (3 : Fin 4) 6 := by
  rintro ⟨f, N, hf0, hfN, hkeep, hstep⟩
  have hinv : ∀ t ≤ N, p4Inv (f t) := by
    intro t ht
    induction t with
    | zero =>
      rw [hf0]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro C hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl
        · exact Or.inl ⟨(3 : Fin 4), false, rfl⟩
        · exact Or.inl ⟨(3 : Fin 4), true, rfl⟩
      · rintro ⟨h0 | h0, _⟩ <;> simp [p4UnitNeg, p4UnitPos0, p4Lit, Finset.ext_iff] at h0
      · intro b c hL0 _
        exfalso
        rcases hL0 with h | h <;> simp [p4UnitNeg, p4UnitPos0, p4Lit, Finset.ext_iff] at h
      · intro c hH _
        exfalso
        cases c <;> revert hH <;> decide
    | succ t ih =>
      have htN : t < N := ht
      obtain ⟨hAll, hNoL0, hCond3, hCond4⟩ := ih (Nat.le_of_lt htN)
      obtain ⟨hr0, hr1, hcard⟩ := hkeep (t + 1) ht
      obtain ⟨m, hm⟩ := hstep t htN
      generalize f (t + 1) = M_next at hm hr0 hr1 hcard ⊢
      cases hm with
      | @download c hc =>
        have hcax := mem_toSetCNF_pebOr_path4 hc
        have hnotL0 : ∀ b, c ≠ p4UnitNeg (0 : Fin 4) b ∧ c ≠ p4UnitPos0 b := by
          intro b
          rcases hcax with rfl | rfl | rfl | ⟨v, hv, b', rfl⟩ <;>
            constructor <;> intro heq <;>
            · have := congrArg (fun S => p4Lit (0 : Fin 4) b false ∈ S) heq
              have := congrArg (fun S => p4Lit (0 : Fin 4) b true ∈ S) heq
              have := congrArg (fun S => p4Lit (3 : Fin 4) false false ∈ S) heq
              have := congrArg (fun S => p4Lit (3 : Fin 4) true false ∈ S) heq
              have := congrArg Finset.card heq
              simp [p4UnitNeg, p4UnitPos0, p4Src, p4Ax, p4Lit] at *
        have hnotHalf : ∀ (v : Fin 4) (hv : v.val < 3) (b d : Bool), c ≠ p4Half v hv b d := by
          intro v hv b d heq
          have hcard_eq := congrArg Finset.card heq
          rcases hcax with rfl | rfl | rfl | ⟨v', hv', b', rfl⟩
          · simp [p4UnitNeg, p4Half, p4Lit] at hcard_eq
          · simp [p4UnitNeg, p4Half, p4Lit] at hcard_eq
          · have hmem := congrArg (fun S => p4Lit v b false ∈ S) heq
            simp [p4Src, p4Half, p4Lit] at hmem
          · have h3 : (p4Ax v' hv' b').card = 3 := by
              have hne1 : p4Lit v' b' false ≠ p4Lit ⟨v'.val + 1, by omega⟩ false true := by
                simp [p4Lit]
              have hne2 : p4Lit v' b' false ≠ p4Lit ⟨v'.val + 1, by omega⟩ true true := by
                simp [p4Lit]
              have hne3 : p4Lit ⟨v'.val + 1, by omega⟩ false true ≠
                  p4Lit ⟨v'.val + 1, by omega⟩ true true := by simp [p4Lit]
              exact Finset.card_eq_three.2 ⟨_, _, _, hne1, hne2, hne3, rfl⟩
            have h2 : (p4Half v hv b d).card ≤ 2 := Finset.card_le_two
            omega
        have hnotU1 : ∀ d : Bool, c ≠ p4UnitNeg (1 : Fin 4) d := by
          intro d heq
          rcases hcax with rfl | rfl | rfl | ⟨v, hv, b', rfl⟩
          · have := congrArg (fun S => p4Lit (1 : Fin 4) d false ∈ S) heq
            simp [p4UnitNeg, p4Lit] at this
          · have := congrArg (fun S => p4Lit (1 : Fin 4) d false ∈ S) heq
            simp [p4UnitNeg, p4Lit] at this
          · have := congrArg (fun S => p4Lit (1 : Fin 4) d false ∈ S) heq
            simp [p4Src, p4UnitNeg, p4Lit] at this
          · have := congrArg (fun S => p4Lit ⟨v.val + 1, by omega⟩ false true ∈ S) heq
            simp [p4Ax, p4UnitNeg, p4Lit] at this
        have hL0_iff : ∀ b, p4InL0 (insert c (f t)) b ↔ p4InL0 (f t) b := by
          intro b
          simp only [p4InL0, Finset.mem_insert]
          exact ⟨fun h => h.elim (fun h1 => Or.inl (h1.resolve_left (hnotL0 b).1.symm))
            (fun h2 => Or.inr (h2.resolve_left (hnotL0 (!b)).2.symm)),
            fun h => h.imp Or.inr Or.inr⟩
        refine ⟨fun C hC => (Finset.mem_insert.1 hC).elim (fun h => h ▸ ?_) (hAll C),
          by rw [hL0_iff false, hL0_iff true]; exact hNoL0, ?_, ?_⟩
        · rcases hcax with rfl | rfl | rfl | ⟨v, hv, b, rfl⟩
          · exact Or.inl ⟨(3 : Fin 4), false, rfl⟩
          · exact Or.inl ⟨(3 : Fin 4), true, rfl⟩
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, b, rfl⟩)))
        · intro b d hL0 hH
          rw [hL0_iff] at hL0
          have hH' : p4Half (0 : Fin 4) (by decide) b d ∈ f t :=
            (Finset.mem_insert.1 hH).resolve_left (hnotHalf _ _ b d).symm
          obtain ⟨hU, hH1⟩ := hCond3 b d hL0 hH'
          exact ⟨fun hm => (Finset.mem_insert.1 hm).elim (hnotU1 d).symm hU,
            fun e hm => (Finset.mem_insert.1 hm).elim (hnotHalf _ _ d e).symm (hH1 e)⟩
        · intro d hH0 hH1
          have h0' : p4Half (0 : Fin 4) (by decide) false d ∈ f t :=
            (Finset.mem_insert.1 hH0).resolve_left (hnotHalf _ _ false d).symm
          have h1' : p4Half (0 : Fin 4) (by decide) true d ∈ f t :=
            (Finset.mem_insert.1 hH1).resolve_left (hnotHalf _ _ true d).symm
          obtain ⟨hU, hH1'⟩ := hCond4 d h0' h1'
          exact ⟨fun hm => (Finset.mem_insert.1 hm).elim (hnotU1 d).symm hU,
            fun e hm => (Finset.mem_insert.1 hm).elim (hnotHalf _ _ d e).symm (hH1' e)⟩
      | @erase c =>
        have hsub : (f t).erase c ⊆ f t := Finset.erase_subset _ _
        have hL0_sub : ∀ b, p4InL0 ((f t).erase c) b → p4InL0 (f t) b :=
          fun _ h => h.imp (fun m => hsub m) (fun m => hsub m)
        exact ⟨fun C hC => hAll C (hsub hC),
          fun ⟨h0, h1⟩ => hNoL0 ⟨hL0_sub false h0, hL0_sub true h1⟩,
          fun b d hL0 hH =>
            let ⟨hU, hH1⟩ := hCond3 b d (hL0_sub (!b) hL0) (hsub hH)
            ⟨fun m => hU (hsub m), fun e m => hH1 e (hsub m)⟩,
          fun d h0 h1 =>
            let ⟨hU, hH1⟩ := hCond4 d (hsub h0) (hsub h1)
            ⟨fun m => hU (hsub m), fun e m => hH1 e (hsub m)⟩⟩
      | @infer c₁ c₂ x h1 h2 hx1 hx2 hneg =>
        set res := setResolvent c₁ c₂ x
        set M' := insert res (f t)
        have hft_sub : f t ⊆ M' := Finset.subset_insert _ _
        have hcases := p4_neg_resolvent_cases (hAll c₁ h1) (hAll c₂ h2) hneg hx1 hx2
        have hnotnil : res ≠ ∅ := by
          rcases hcases with ⟨b, rfl, rfl, hres⟩ | ⟨b, _, _, hres⟩ |
              ⟨v, hv, b, c, _, _, hres⟩ | ⟨v, hv, b, c, _, _, hres⟩
          · exfalso
            cases b
            · exact hNoL0 ⟨Or.inl h2, Or.inr h1⟩
            · exact hNoL0 ⟨Or.inr h1, Or.inl h2⟩
          · rw [show res = p4UnitPos0 (!b) from hres]; exact Finset.singleton_ne_empty _
          · rw [show res = p4Half v hv b (!c) from hres]; exact Finset.insert_ne_empty _ _
          · rw [show res = p4UnitNeg v b from hres]; exact Finset.singleton_ne_empty _
        have h5 : ∀ a₁ a₂ a₃ a₄ a₅ : SetClause (Fin 4 × Bool),
            a₁ ∈ M' → a₂ ∈ M' → a₃ ∈ M' → a₄ ∈ M' → a₅ ∈ M' →
            ([p4UnitNeg (3 : Fin 4) false, p4UnitNeg (3 : Fin 4) true,
              a₁, a₂, a₃, a₄, a₅] : List _).Nodup → False :=
          fun a₁ a₂ a₃ a₄ a₅ ha1 ha2 ha3 ha4 ha5 hnd =>
            card_seven_not_le_six hcard hr0 hr1 ha1 ha2 ha3 ha4 ha5 hnd
        have hres_all : p4Allowed res := by
          rcases hcases with ⟨b, rfl, rfl, hres⟩ | ⟨b, rfl, rfl, hres⟩ |
              ⟨v, hv, b, c, rfl, rfl, hres⟩ | ⟨v, hv, b, c, rfl, rfl, hres⟩
          · exact (hnotnil hres).elim
          · rw [show res = p4UnitPos0 (!b) from hres]; exact Or.inr (Or.inl ⟨!b, rfl⟩)
          · rw [show res = p4Half v hv b (!c) from hres]
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, b, !c, rfl⟩)))
          · rw [show res = p4UnitNeg v b from hres]; exact Or.inl ⟨v, b, rfl⟩
        have hL0_src : ∀ b, p4InL0 M' b →
            p4InL0 (f t) b ∨ (res = p4UnitNeg (0 : Fin 4) b ∧
              ∃ c : Bool, p4Half (0 : Fin 4) (by decide) b c ∈ f t ∧
                p4UnitNeg (1 : Fin 4) c ∈ f t) := by
          intro b hb
          rcases hb with hneg0 | hpos0
          · rcases Finset.mem_insert.1 hneg0 with hres_eq | hmem
            · right
              rcases hcases with ⟨b', _, _, hres⟩ | ⟨b', _, _, hres⟩ |
                  ⟨v, hv, b', c, _, _, hres⟩ | ⟨v, hv, b', c, hc1, hc2, hres⟩
              · exact (hnotnil hres).elim
              · exfalso
                have := congrArg (fun S => p4Lit (0 : Fin 4) b false ∈ S)
                  (hres_eq.trans hres)
                simp [p4UnitPos0, p4UnitNeg, p4Lit] at this
              · exfalso
                have := congrArg (fun S => p4Lit ⟨v.val + 1, by omega⟩ (!c) true ∈ S)
                  (hres_eq.trans hres)
                simp [p4Half, p4UnitNeg, p4Lit] at this
              · have heq := hres_eq.trans hres
                have hmem_l := congrArg (fun S => p4Lit v b' false ∈ S) heq
                have hv0 : v = (0 : Fin 4) ∧ b' = b := by
                  simpa [p4UnitNeg, p4Lit] using hmem_l
                rcases hv0 with ⟨rfl, rfl⟩
                exact ⟨hres_eq.symm, c, hc1 ▸ h1, hc2 ▸ h2⟩
            · exact Or.inl (Or.inl hmem)
          · rcases Finset.mem_insert.1 hpos0 with hres_eq | hmem
            · left
              rcases hcases with ⟨b', _, _, hres⟩ | ⟨b', _, hc2, hres⟩ |
                  ⟨v, hv, b', c, _, _, hres⟩ | ⟨v, hv, b', c, _, _, hres⟩
              · exact (hnotnil hres).elim
              · have heq := hres_eq.trans hres
                have hmem_l := congrArg (fun S => p4Lit (0 : Fin 4) (!b') true ∈ S) heq
                have hbb : b' = b := by simpa [p4UnitPos0, p4Lit] using hmem_l
                exact Or.inl (hbb ▸ hc2 ▸ h2)
              · exfalso
                have := congrArg (fun S => p4Lit v b' false ∈ S) (hres_eq.trans hres)
                simp [p4Half, p4UnitPos0, p4Lit] at this
              · exfalso
                have := congrArg (fun S => p4Lit v b' false ∈ S) (hres_eq.trans hres)
                simp [p4UnitNeg, p4UnitPos0, p4Lit] at this
            · exact Or.inl (Or.inr hmem)
        have hNoL0' : ¬ (p4InL0 M' false ∧ p4InL0 M' true) := by
          rintro ⟨h0, h1'⟩
          rcases hL0_src false h0 with h0f | ⟨hres0, c, hHc, hUc⟩
          · rcases hL0_src true h1' with h1f | ⟨hres1, c, hHc, hUc⟩
            · exact hNoL0 ⟨h0f, h1f⟩
            · exact (hCond3 true c h0f hHc).1 hUc
          · rcases hL0_src true h1' with h1f | ⟨hres1, _, _, _⟩
            · exact (hCond3 false c h1f hHc).1 hUc
            · have := congrArg (fun S => p4Lit (0 : Fin 4) false false ∈ S)
                (hres0.symm.trans hres1)
              simp [p4UnitNeg, p4Lit] at this
        refine ⟨fun C hC => (Finset.mem_insert.1 hC).elim (fun h => h ▸ hres_all) (hAll C),
          hNoL0', ?_, ?_⟩
        · intro b c hL0 hH0
          constructor
          · intro hU1
            rcases hL0_src (!b) hL0 with hL0_old | ⟨hres_nb, c', hH_nb, hU_nb⟩
            · have hxL0 : ∃ xL0 ∈ f t,
                  (xL0 = p4UnitNeg (0 : Fin 4) (!b) ∨ xL0 = p4UnitPos0 b) :=
                hL0_old.elim (fun m => ⟨_, m, Or.inl rfl⟩) (fun m => ⟨_, m, Or.inr (by simp)⟩)
              obtain ⟨xL0, hxL0_mem, hxL0_eq⟩ := hxL0
              rcases Finset.mem_insert.1 hH0 with hres_H0 | hH0_old
              · rcases hcases with ⟨_, _, _, hres⟩ | ⟨_, _, _, hres⟩ |
                    ⟨v, hv, b', d, hc1, hc2, hres⟩ | ⟨v, hv, b', d, _, _, hres⟩
                · exact (hnotnil hres).elim
                · exfalso; have := congrArg Finset.card (hres_H0.trans hres)
                  simp [p4UnitPos0, p4Half, p4Lit] at this
                · have heq := hres_H0.trans hres
                  have hm1 := congrArg (fun S => p4Lit v b' false ∈ S) heq
                  have hm2 := congrArg (fun S => p4Lit ⟨v.val + 1, by omega⟩ (!d) true ∈ S) heq
                  have hv0 : v = (0 : Fin 4) ∧ b' = b := by simpa [p4Half, p4Lit] using hm1
                  rcases hv0 with ⟨rfl, hbb⟩; subst b'
                  have hdc : d = !c := by simpa [p4Half, p4Lit] using hm2
                  subst hdc
                  refine h5 xL0 (p4Ax (0 : Fin 4) (by decide) b)
                    (p4UnitNeg (1 : Fin 4) (!c)) (p4Half (0 : Fin 4) (by decide) b c)
                    (p4UnitNeg (1 : Fin 4) c)
                    (hft_sub hxL0_mem) (hft_sub (hc1 ▸ h1)) (hft_sub (hc2 ▸ h2)) hH0 hU1 ?_
                  rcases hxL0_eq with rfl | rfl <;> cases b <;> cases c <;> decide
                · exfalso; have := congrArg Finset.card (hres_H0.trans hres)
                  simp [p4UnitNeg, p4Half, p4Lit] at this
              · have hres_U1 : res = p4UnitNeg (1 : Fin 4) c :=
                  (Finset.mem_insert.1 hU1).resolve_right (hCond3 b c hL0_old hH0_old).1 |>.symm
                rcases hcases with ⟨_, _, _, hres⟩ | ⟨_, _, _, hres⟩ |
                    ⟨v, hv, b', d, _, _, hres⟩ | ⟨v, hv, b', d, hc1, _, hres⟩
                · exact (hnotnil hres).elim
                · exfalso; have := congrArg (fun S => p4Lit (1 : Fin 4) c false ∈ S)
                    (hres.symm.trans hres_U1); simp [p4UnitPos0, p4UnitNeg, p4Lit] at this
                · exfalso; have := congrArg (fun S => p4Lit ⟨v.val + 1, by omega⟩ (!d) true ∈ S)
                    (hres.symm.trans hres_U1); simp [p4Half, p4UnitNeg, p4Lit] at this
                · have heq := hres.symm.trans hres_U1
                  have hm := congrArg (fun S => p4Lit v b' false ∈ S) heq
                  have hv1 : v = (1 : Fin 4) ∧ b' = c := by simpa [p4UnitNeg, p4Lit] using hm
                  rcases hv1 with ⟨rfl, hbc⟩; subst b'
                  exact (hCond3 b c hL0_old hH0_old).2 d (hc1 ▸ h1)
            · have hH0_old : p4Half (0 : Fin 4) (by decide) b c ∈ f t :=
                (Finset.mem_insert.1 hH0).resolve_left fun he => by
                  have := congrArg Finset.card (he.trans hres_nb)
                  simp [p4Half, p4UnitNeg, p4Lit] at this
              have hU1_old : p4UnitNeg (1 : Fin 4) c ∈ f t :=
                (Finset.mem_insert.1 hU1).resolve_left fun he => by
                  have := congrArg (fun S => p4Lit (1 : Fin 4) c false ∈ S)
                    (he.trans hres_nb)
                  simp [p4UnitNeg, p4Lit] at this
              by_cases hcc : c' = c
              · subst hcc
                cases b
                · exact (hCond4 c' hH0_old hH_nb).1 hU1_old
                · exact (hCond4 c' hH_nb hH0_old).1 hU1_old
              · refine h5 (p4UnitNeg (0 : Fin 4) (!b))
                  (p4Half (0 : Fin 4) (by decide) (!b) c') (p4UnitNeg (1 : Fin 4) c')
                  (p4Half (0 : Fin 4) (by decide) b c) (p4UnitNeg (1 : Fin 4) c)
                  (hres_nb ▸ Finset.mem_insert_self _ _) (hft_sub hH_nb) (hft_sub hU_nb) hH0 hU1 ?_
                cases b <;> cases c <;> cases c' <;> first | exact absurd rfl hcc | decide
          · intro d hH1
            rcases hL0_src (!b) hL0 with hL0_old | ⟨hres_nb, c', hH_nb, hU_nb⟩
            · have hxL0 : ∃ xL0 ∈ f t,
                  (xL0 = p4UnitNeg (0 : Fin 4) (!b) ∨ xL0 = p4UnitPos0 b) :=
                hL0_old.elim (fun m => ⟨_, m, Or.inl rfl⟩) (fun m => ⟨_, m, Or.inr (by simp)⟩)
              obtain ⟨xL0, hxL0_mem, hxL0_eq⟩ := hxL0
              rcases Finset.mem_insert.1 hH0 with hres_H0 | hH0_old
              · rcases hcases with ⟨_, _, _, hres⟩ | ⟨_, _, _, hres⟩ |
                    ⟨v, hv, b', e, hc1, hc2, hres⟩ | ⟨v, hv, b', e, _, _, hres⟩
                · exact (hnotnil hres).elim
                · exfalso; have := congrArg Finset.card (hres_H0.trans hres)
                  simp [p4UnitPos0, p4Half, p4Lit] at this
                · have heq := hres_H0.trans hres
                  have hm1 := congrArg (fun S => p4Lit v b' false ∈ S) heq
                  have hm2 := congrArg (fun S => p4Lit ⟨v.val + 1, by omega⟩ (!e) true ∈ S) heq
                  have hv0 : v = (0 : Fin 4) ∧ b' = b := by simpa [p4Half, p4Lit] using hm1
                  rcases hv0 with ⟨rfl, hbb⟩; subst b'
                  have hec : e = !c := by simpa [p4Half, p4Lit] using hm2
                  subst hec
                  refine h5 xL0 (p4Ax (0 : Fin 4) (by decide) b)
                    (p4UnitNeg (1 : Fin 4) (!c)) (p4Half (0 : Fin 4) (by decide) b c)
                    (p4Half (1 : Fin 4) (by decide) c d)
                    (hft_sub hxL0_mem) (hft_sub (hc1 ▸ h1)) (hft_sub (hc2 ▸ h2)) hH0 hH1 ?_
                  rcases hxL0_eq with rfl | rfl <;> cases b <;> cases c <;> cases d <;> decide
                · exfalso; have := congrArg Finset.card (hres_H0.trans hres)
                  simp [p4UnitNeg, p4Half, p4Lit] at this
              · have hres_H1 : res = p4Half (1 : Fin 4) (by decide) c d :=
                  (Finset.mem_insert.1 hH1).resolve_right ((hCond3 b c hL0_old hH0_old).2 d) |>.symm
                rcases hcases with ⟨_, _, _, hres⟩ | ⟨_, _, _, hres⟩ |
                    ⟨v, hv, b', e, hc1, hc2, hres⟩ | ⟨v, hv, b', e, _, _, hres⟩
                · exact (hnotnil hres).elim
                · exfalso; have := congrArg Finset.card (hres.symm.trans hres_H1)
                  simp [p4UnitPos0, p4Half, p4Lit] at this
                · have heq := hres.symm.trans hres_H1
                  have hm1 := congrArg (fun S => p4Lit v b' false ∈ S) heq
                  have hm2 := congrArg (fun S => p4Lit ⟨v.val + 1, by omega⟩ (!e) true ∈ S) heq
                  have hv1 : v = (1 : Fin 4) ∧ b' = c := by simpa [p4Half, p4Lit] using hm1
                  rcases hv1 with ⟨rfl, hbc⟩; subst b'
                  have hed : e = !d := by simpa [p4Half, p4Lit] using hm2
                  subst hed
                  refine h5 xL0 (p4Half (0 : Fin 4) (by decide) b c)
                    (p4Ax (1 : Fin 4) (by decide) c) (p4UnitNeg (2 : Fin 4) (!d))
                    (p4Half (1 : Fin 4) (by decide) c d)
                    (hft_sub hxL0_mem) hH0 (hft_sub (hc1 ▸ h1)) (hft_sub (hc2 ▸ h2)) hH1 ?_
                  rcases hxL0_eq with rfl | rfl <;> cases b <;> cases c <;> cases d <;> decide
                · exfalso; have := congrArg Finset.card (hres.symm.trans hres_H1)
                  simp [p4UnitNeg, p4Half, p4Lit] at this
            · have hH0_old : p4Half (0 : Fin 4) (by decide) b c ∈ f t :=
                (Finset.mem_insert.1 hH0).resolve_left fun he => by
                  have := congrArg Finset.card (he.trans hres_nb)
                  simp [p4Half, p4UnitNeg, p4Lit] at this
              have hH1_old : p4Half (1 : Fin 4) (by decide) c d ∈ f t :=
                (Finset.mem_insert.1 hH1).resolve_left fun he => by
                  have := congrArg Finset.card (he.trans hres_nb)
                  simp [p4Half, p4UnitNeg, p4Lit] at this
              by_cases hcc : c' = c
              · subst hcc
                cases b
                · exact (hCond4 c' hH0_old hH_nb).2 d hH1_old
                · exact (hCond4 c' hH_nb hH0_old).2 d hH1_old
              · refine h5 (p4UnitNeg (0 : Fin 4) (!b))
                  (p4Half (0 : Fin 4) (by decide) (!b) c') (p4UnitNeg (1 : Fin 4) c')
                  (p4Half (0 : Fin 4) (by decide) b c) (p4Half (1 : Fin 4) (by decide) c d)
                  (hres_nb ▸ Finset.mem_insert_self _ _) (hft_sub hH_nb) (hft_sub hU_nb) hH0 hH1 ?_
                cases b <;> cases c <;> cases c' <;> cases d <;>
                  first | exact absurd rfl hcc | decide
        · intro c hH0f hH0t
          have hStep4 : ∀ (y : SetClause (Fin 4 × Bool)), y ∈ M' →
              (y = p4UnitNeg (1 : Fin 4) c ∨
                ∃ d : Bool, y = p4Half (1 : Fin 4) (by decide) c d) → False := by
            intro y hy hy_eq
            have hIfResH0 : ∀ b : Bool, res = p4Half (0 : Fin 4) (by decide) b c → False := by
              intro b hres_H
              rcases hcases with ⟨_, _, _, hres⟩ | ⟨_, _, _, hres⟩ |
                  ⟨v, hv, b', e, hc1, hc2, hres⟩ | ⟨v, hv, b', e, _, _, hres⟩
              · exact (hnotnil hres).elim
              · have := congrArg Finset.card (hres.symm.trans hres_H)
                simp [p4UnitPos0, p4Half, p4Lit] at this
              · have heq := hres.symm.trans hres_H
                have hm1 := congrArg (fun S => p4Lit v b' false ∈ S) heq
                have hm2 := congrArg (fun S => p4Lit ⟨v.val + 1, by omega⟩ (!e) true ∈ S) heq
                have hv0 : v = (0 : Fin 4) ∧ b' = b := by simpa [p4Half, p4Lit] using hm1
                rcases hv0 with ⟨rfl, hbb⟩; subst b'
                have hec : e = !c := by simpa [p4Half, p4Lit] using hm2
                subst hec
                have hother : p4Half (0 : Fin 4) (by decide) (!b) c ∈ M' := by
                  cases b <;> assumption
                refine h5 (p4Half (0 : Fin 4) (by decide) (!b) c)
                  (p4Ax (0 : Fin 4) (by decide) b) (p4UnitNeg (1 : Fin 4) (!c))
                  (p4Half (0 : Fin 4) (by decide) b c) y
                  hother (hft_sub (hc1 ▸ h1)) (hft_sub (hc2 ▸ h2))
                  (by rw [← hres_H]; exact Finset.mem_insert_self res (f t)) hy ?_
                rcases hy_eq with rfl | ⟨d, rfl⟩
                · cases b <;> cases c <;> decide
                · cases b <;> cases c <;> cases d <;> decide
              · have := congrArg Finset.card (hres.symm.trans hres_H)
                simp [p4UnitNeg, p4Half, p4Lit] at this
            rcases Finset.mem_insert.1 hH0f with hrf | hH0f_old
            · exact hIfResH0 false hrf.symm
            · rcases Finset.mem_insert.1 hH0t with hrt | hH0t_old
              · exact hIfResH0 true hrt.symm
              · rcases hy_eq with rfl | ⟨d, rfl⟩
                · have hres_U : res = p4UnitNeg (1 : Fin 4) c :=
                    (Finset.mem_insert.1 hy).resolve_right (hCond4 c hH0f_old hH0t_old).1 |>.symm
                  rcases hcases with ⟨_, _, _, hres⟩ | ⟨_, _, _, hres⟩ |
                      ⟨v, hv, b', e, _, _, hres⟩ | ⟨v, hv, b', e, hc1, _, hres⟩
                  · exact (hnotnil hres).elim
                  · have := congrArg (fun S => p4Lit (1 : Fin 4) c false ∈ S)
                      (hres.symm.trans hres_U); simp [p4UnitPos0, p4UnitNeg, p4Lit] at this
                  · have := congrArg (fun S => p4Lit ⟨v.val + 1, by omega⟩ (!e) true ∈ S)
                      (hres.symm.trans hres_U); simp [p4Half, p4UnitNeg, p4Lit] at this
                  · have heq := hres.symm.trans hres_U
                    have hm := congrArg (fun S => p4Lit v b' false ∈ S) heq
                    have hv1 : v = (1 : Fin 4) ∧ b' = c := by simpa [p4UnitNeg, p4Lit] using hm
                    rcases hv1 with ⟨rfl, hbc⟩; subst b'
                    exact (hCond4 c hH0f_old hH0t_old).2 e (hc1 ▸ h1)
                · have hres_H1 : res = p4Half (1 : Fin 4) (by decide) c d :=
                    (Finset.mem_insert.1 hy).resolve_right
                      ((hCond4 c hH0f_old hH0t_old).2 d) |>.symm
                  rcases hcases with ⟨_, _, _, hres⟩ | ⟨_, _, _, hres⟩ |
                      ⟨v, hv, b', e, hc1, hc2, hres⟩ | ⟨v, hv, b', e, _, _, hres⟩
                  · exact (hnotnil hres).elim
                  · have := congrArg Finset.card (hres.symm.trans hres_H1)
                    simp [p4UnitPos0, p4Half, p4Lit] at this
                  · have heq := hres.symm.trans hres_H1
                    have hm1 := congrArg (fun S => p4Lit v b' false ∈ S) heq
                    have hm2 := congrArg (fun S => p4Lit ⟨v.val + 1, by omega⟩ (!e) true ∈ S) heq
                    have hv1 : v = (1 : Fin 4) ∧ b' = c := by simpa [p4Half, p4Lit] using hm1
                    rcases hv1 with ⟨rfl, hbc⟩; subst b'
                    have hed : e = !d := by simpa [p4Half, p4Lit] using hm2
                    subst hed
                    refine h5 (p4Half (0 : Fin 4) (by decide) false c)
                      (p4Half (0 : Fin 4) (by decide) true c)
                      (p4Ax (1 : Fin 4) (by decide) c) (p4UnitNeg (2 : Fin 4) (!d))
                      (p4Half (1 : Fin 4) (by decide) c d)
                      hH0f hH0t (hft_sub (hc1 ▸ h1)) (hft_sub (hc2 ▸ h2)) hy ?_
                    cases c <;> cases d <;> decide
                  · have := congrArg Finset.card (hres.symm.trans hres_H1)
                    simp [p4UnitNeg, p4Half, p4Lit] at this
          exact ⟨fun m => hStep4 _ m (Or.inl rfl), fun d m => hStep4 _ m (Or.inr ⟨d, rfl⟩)⟩
  have hfinal := (hinv N le_rfl).1 ∅ hfN
  rcases hfinal with ⟨v, b, h⟩ | ⟨b, h⟩ | h | ⟨v, hv, b, h⟩ | ⟨v, hv, b, c, h⟩
  · exact absurd h.symm (Finset.singleton_ne_empty _)
  · exact absurd h.symm (Finset.singleton_ne_empty _)
  · exact absurd h.symm (Finset.insert_ne_empty _ _)
  · exact absurd h.symm (Finset.insert_ne_empty _ _)
  · exact absurd h.symm (Finset.insert_ne_empty _ _)

/-- Helper: rooted multi-step run in space `s` retaining both sink unit clauses `{¬3_0}, {¬3_1}`. -/
private inductive P4RootedRun (s : ℕ) :
    Finset (SetClause (Fin 4 × Bool)) → Finset (SetClause (Fin 4 × Bool)) → Prop where
  | refl {M : Finset (SetClause (Fin 4 × Bool))}
      (hr0 : p4UnitNeg (3 : Fin 4) false ∈ M) (hr1 : p4UnitNeg (3 : Fin 4) true ∈ M)
      (hcard : M.card ≤ s) : P4RootedRun s M M
  | step {M₁ M₂ M₃ : Finset (SetClause (Fin 4 × Bool))} {m : SetConfigMove (Fin 4 × Bool)}
      (hr0 : p4UnitNeg (3 : Fin 4) false ∈ M₁) (hr1 : p4UnitNeg (3 : Fin 4) true ∈ M₁)
      (hcard : M₁.card ≤ s)
      (hstep : NConfigStep (toSetCNF (pebOr path4Digraph (3 : Fin 4))) M₁ m M₂)
      (hrest : P4RootedRun s M₂ M₃) : P4RootedRun s M₁ M₃

private theorem p4RootedRun_trans {s : ℕ} {A B C : Finset (SetClause (Fin 4 × Bool))}
    (h1 : P4RootedRun s A B) (h2 : P4RootedRun s B C) : P4RootedRun s A C := by
  induction h1 with
  | refl => exact h2
  | step hr0 hr1 hcard hstep _ ih => exact .step hr0 hr1 hcard hstep (ih h2)

private theorem p4RootedRun_to_refutable {s : ℕ} {M_end : Finset (SetClause (Fin 4 × Bool))}
    (h : P4RootedRun s {p4UnitNeg (3 : Fin 4) false, p4UnitNeg (3 : Fin 4) true} M_end)
    (hemp : (∅ : SetClause (Fin 4 × Bool)) ∈ M_end) :
    RootedNRefutableInSpace (toSetCNF (pebOr path4Digraph (3 : Fin 4))) (3 : Fin 4) s := by
  have hlist : ∀ {A B : Finset (SetClause (Fin 4 × Bool))}, P4RootedRun s A B →
      ∃ (f : ℕ → Finset (SetClause (Fin 4 × Bool))) (N : ℕ),
        f 0 = A ∧ f N = B ∧
        (∀ t ≤ N, p4UnitNeg (3 : Fin 4) false ∈ f t ∧
          p4UnitNeg (3 : Fin 4) true ∈ f t ∧ (f t).card ≤ s) ∧
        (∀ t < N, ∃ m,
          NConfigStep (toSetCNF (pebOr path4Digraph (3 : Fin 4))) (f t) m (f (t + 1))) := by
    intro A B hr
    induction hr with
    | @refl M hr0 hr1 hcard =>
      refine ⟨fun _ => M, 0, rfl, rfl, fun t ht => ⟨hr0, hr1, hcard⟩, fun t ht => by omega⟩
    | @step M₁ M₂ M₃ m hr0 hr1 hcard hstep _ ih =>
      obtain ⟨f, N, hf0, hfN, hkeep, hst⟩ := ih
      refine ⟨fun t => match t with | 0 => M₁ | k + 1 => f k, N + 1, rfl, hfN, ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => exact ⟨hr0, hr1, hcard⟩
        | succ k => exact hkeep k (by omega)
      · intro t ht
        cases t with
        | zero =>
          refine ⟨m, ?_⟩
          change NConfigStep _ M₁ m (f 0)
          rw [hf0]
          exact hstep
        | succ k => exact hst k (by omega)
  obtain ⟨f, N, hf0, hfN, hkeep, hst⟩ := hlist h
  exact ⟨f, N, hf0, hfN ▸ hemp, hkeep, hst⟩

/-- Helper: resolving `p4Ax v hv b` with `p4UnitNeg (v+1) false` yields `p4Half v hv b true`. -/
private theorem setResolvent_p4Ax_false (v : Fin 4) (hv : v.val < 3) (b : Bool) :
    setResolvent (p4Ax v hv b) (p4UnitNeg ⟨v.val + 1, by omega⟩ false)
      (⟨v.val + 1, by omega⟩, false) = p4Half v hv b true := by
  ext l
  simp only [setResolvent_eq_union, p4Ax, p4UnitNeg, p4Half, p4Lit, Finset.mem_union,
    Finset.mem_erase,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl⟩)
    · exact Or.inl rfl
    · exact (hne rfl).elim
    · exact Or.inr rfl
    · exact (hne rfl).elim
  · rintro (rfl | rfl)
    · left; exact ⟨by simp, Or.inl rfl⟩
    · left; exact ⟨by simp, Or.inr (Or.inr rfl)⟩

/-- Helper: resolving `p4Half v hv b true` with `p4UnitNeg (v+1) true` yields `p4UnitNeg v b`. -/
private theorem setResolvent_p4Half_true (v : Fin 4) (hv : v.val < 3) (b : Bool) :
    setResolvent (p4Half v hv b true) (p4UnitNeg ⟨v.val + 1, by omega⟩ true)
      (⟨v.val + 1, by omega⟩, true) = p4UnitNeg v b := by
  ext l
  simp only [setResolvent_eq_union, p4Half, p4UnitNeg, p4Lit, Finset.mem_union, Finset.mem_erase,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨hne, rfl | rfl⟩ | ⟨hne, rfl⟩)
    · rfl
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  · rintro rfl
    left; exact ⟨by simp, Or.inl rfl⟩

/-- Derive `p4UnitNeg 2 b` on top of any `M` containing `{r0, r1}` (`M.card ≤ 5`) in space `7`. -/
private theorem p4_derive_v2 {M : Finset (SetClause (Fin 4 × Bool))} (b : Bool)
    (hr0 : p4UnitNeg (3 : Fin 4) false ∈ M) (hr1 : p4UnitNeg (3 : Fin 4) true ∈ M)
    (hcard : M.card ≤ 5)
    (hnoAx : p4Ax (2 : Fin 4) (by decide) b ∉ M)
    (hnoHalf : p4Half (2 : Fin 4) (by decide) b true ∉ M) :
    P4RootedRun 7 M (insert (p4UnitNeg (2 : Fin 4) b) M) := by
  set ax := p4Ax (2 : Fin 4) (by decide) b
  set hf := p4Half (2 : Fin 4) (by decide) b true
  set u2 := p4UnitNeg (2 : Fin 4) b
  have hM1 : (insert ax M).card ≤ 6 := (Finset.card_insert_le _ _).trans (by omega)
  have hM2 : (insert hf (insert ax M)).card ≤ 7 := (Finset.card_insert_le _ _).trans (by omega)
  have hax_ne_hf : hf ≠ ax := fun heq => by
    have := congrArg (fun S => p4Lit (3 : Fin 4) false true ∈ S) heq
    simp [hf, ax, p4Half, p4Ax, p4Lit] at this
  have her1 : (insert hf (insert ax M)).erase ax = insert hf M := by
    rw [Finset.erase_insert_of_ne hax_ne_hf, Finset.erase_insert hnoAx]
  have hM3 : (insert hf M).card ≤ 6 := (Finset.card_insert_le _ _).trans (by omega)
  have hM4 : (insert u2 (insert hf M)).card ≤ 7 := (Finset.card_insert_le _ _).trans (by omega)
  have hu2_ne_hf : u2 ≠ hf := fun heq => by
    have := congrArg (fun S => p4Lit (3 : Fin 4) true true ∈ S) heq
    simp [u2, hf, p4UnitNeg, p4Half, p4Lit] at this
  have her2 : (insert u2 (insert hf M)).erase hf = insert u2 M := by
    rw [Finset.erase_insert_of_ne hu2_ne_hf, Finset.erase_insert hnoHalf]
  have hM5 : (insert u2 M).card ≤ 6 := (Finset.card_insert_le _ _).trans (by omega)
  refine .step hr0 hr1 (by omega) (.download (p4Ax_mem (2 : Fin 4) (by decide) b)) ?_
  refine .step (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1) (hM1.trans (by omega))
    (setResolvent_p4Ax_false (2 : Fin 4) (by decide) b ▸ NConfigStep.infer ((3 : Fin 4), false)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hr0)
      (by simp [p4Ax, p4Lit]) (by simp [p4UnitNeg, p4Lit])
      (fun l hl => by rw [Finset.mem_singleton.1 hl]; rfl)) ?_
  refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1)) hM2 (her1 ▸ NConfigStep.erase ax) ?_
  refine .step (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1) (hM3.trans (by omega))
    (setResolvent_p4Half_true (2 : Fin 4) (by decide) b ▸ NConfigStep.infer ((3 : Fin 4), true)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hr1)
      (by simp [p4Half, p4Lit]) (by simp [p4UnitNeg, p4Lit])
      (fun l hl => by rw [Finset.mem_singleton.1 hl]; rfl)) ?_
  refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1)) hM4 (her2 ▸ NConfigStep.erase hf) ?_
  exact .refl (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1) (hM5.trans (by omega))

/-- Derive `p4UnitNeg 1 c` on top of any `M` containing `{r0, r1}` with `M.card ≤ 4` (containing
no level-1/2 working clauses) in rooted space `7`. -/
private theorem p4_derive_v1 {M : Finset (SetClause (Fin 4 × Bool))} (c : Bool)
    (hr0 : p4UnitNeg (3 : Fin 4) false ∈ M) (hr1 : p4UnitNeg (3 : Fin 4) true ∈ M)
    (hcard : M.card ≤ 4)
    (hclean : ∀ C ∈ M, C ≠ p4Ax (2 : Fin 4) (by decide) false ∧
      C ≠ p4Ax (2 : Fin 4) (by decide) true ∧
      C ≠ p4Half (2 : Fin 4) (by decide) false true ∧
      C ≠ p4Half (2 : Fin 4) (by decide) true true ∧
      C ≠ p4UnitNeg (2 : Fin 4) false ∧ C ≠ p4UnitNeg (2 : Fin 4) true ∧
      C ≠ p4Ax (1 : Fin 4) (by decide) c ∧ C ≠ p4Half (1 : Fin 4) (by decide) c true) :
    P4RootedRun 7 M (insert (p4UnitNeg (1 : Fin 4) c) M) := by
  set u2f := p4UnitNeg (2 : Fin 4) false
  set u2t := p4UnitNeg (2 : Fin 4) true
  set ax1 := p4Ax (1 : Fin 4) (by decide) c
  set hf1 := p4Half (1 : Fin 4) (by decide) c true
  set u1 := p4UnitNeg (1 : Fin 4) c
  have h1 : P4RootedRun 7 M (insert u2f M) :=
    p4_derive_v2 false hr0 hr1 (by omega) (fun h => (hclean _ h).1 rfl)
      (fun h => (hclean _ h).2.2.1 rfl)
  have hM1 : (insert u2f M).card ≤ 5 := (Finset.card_insert_le _ _).trans (by omega)
  have hM2 : (insert ax1 (insert u2f M)).card ≤ 6 := (Finset.card_insert_le _ _).trans (by omega)
  have hM3 : (insert hf1 (insert ax1 (insert u2f M))).card ≤ 7 :=
    (Finset.card_insert_le _ _).trans (by omega)
  have hax1_not : ax1 ∉ insert u2f M := by
    intro h; rcases Finset.mem_insert.1 h with h | h
    · have := congrArg (fun S => p4Lit (2 : Fin 4) true true ∈ S) h
      simp [ax1, u2f, p4Ax, p4UnitNeg, p4Lit] at this
    · exact (hclean _ h).2.2.2.2.2.2.1 rfl
  have hhf1_ne_ax1 : hf1 ≠ ax1 := fun h => by
    have := congrArg (fun S => p4Lit (2 : Fin 4) false true ∈ S) h
    simp [hf1, ax1, p4Half, p4Ax, p4Lit] at this
  have hhf1_ne_u2f : hf1 ≠ u2f := fun h => by
    have := congrArg (fun S => p4Lit (2 : Fin 4) true true ∈ S) h
    simp [hf1, u2f, p4Half, p4UnitNeg, p4Lit] at this
  have her1 : (insert hf1 (insert ax1 (insert u2f M))).erase ax1 = insert hf1 (insert u2f M) := by
    rw [Finset.erase_insert_of_ne hhf1_ne_ax1, Finset.erase_insert hax1_not]
  have her2 : (insert hf1 (insert u2f M)).erase u2f = insert hf1 M := by
    rw [Finset.erase_insert_of_ne hhf1_ne_u2f,
      Finset.erase_insert (fun h => (hclean _ h).2.2.2.2.1 rfl)]
  have hM4 : (insert hf1 M).card ≤ 5 := (Finset.card_insert_le _ _).trans (by omega)
  have h2 : P4RootedRun 7 (insert u2f M) (insert hf1 M) := by
    refine .step (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1)
      (hM1.trans (by omega))
      (.download (p4Ax_mem (1 : Fin 4) (by decide) c)) ?_
    refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1)) (hM2.trans (by omega))
      (setResolvent_p4Ax_false (1 : Fin 4) (by decide) c ▸ NConfigStep.infer ((2 : Fin 4), false)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (by simp [p4Ax, p4Lit]) (by simp [p4UnitNeg, p4Lit])
        (fun l hl => by rw [Finset.mem_singleton.1 hl]; rfl)) ?_
    refine .step
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1))) hM3
      (her1 ▸ NConfigStep.erase ax1) ?_
    refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1))
      ((Finset.card_insert_le _ _).trans (by omega)) (her2 ▸ NConfigStep.erase u2f) ?_
    exact .refl (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1) (by omega)
  have h3 : P4RootedRun 7 (insert hf1 M) (insert u2t (insert hf1 M)) := by
    refine p4_derive_v2 true (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1)
      hM4 ?_ ?_
    · intro h; rcases Finset.mem_insert.1 h with h | h
      · have := congrArg (fun S => p4Lit (3 : Fin 4) false true ∈ S) h
        simp [hf1, p4Half, p4Ax, p4Lit] at this
      · exact (hclean _ h).2.1 rfl
    · intro h; rcases Finset.mem_insert.1 h with h | h
      · have := congrArg (fun S => p4Lit (3 : Fin 4) true true ∈ S) h
        simp [hf1, p4Half, p4Lit] at this
      · exact (hclean _ h).2.2.2.1 rfl
  have hM5 : (insert u2t (insert hf1 M)).card ≤ 6 := (Finset.card_insert_le _ _).trans (by omega)
  have hM6 : (insert u1 (insert u2t (insert hf1 M))).card ≤ 7 :=
    (Finset.card_insert_le _ _).trans (by omega)
  have hu2t_not : u2t ∉ insert hf1 M := by
    intro h; rcases Finset.mem_insert.1 h with h | h
    · have := congrArg (fun S => p4Lit (2 : Fin 4) true true ∈ S) h
      simp [u2t, hf1, p4UnitNeg, p4Half, p4Lit] at this
    · exact (hclean _ h).2.2.2.2.2.1 rfl
  have hu1_ne_u2t : u1 ≠ u2t := fun h => by
    have := congrArg (fun S => p4Lit (1 : Fin 4) c false ∈ S) h
    simp [u1, u2t, p4UnitNeg, p4Lit] at this
  have hu1_ne_hf1 : u1 ≠ hf1 := fun h => by
    have := congrArg (fun S => p4Lit (2 : Fin 4) true true ∈ S) h
    simp [u1, hf1, p4UnitNeg, p4Half, p4Lit] at this
  have her3 : (insert u1 (insert u2t (insert hf1 M))).erase u2t = insert u1 (insert hf1 M) := by
    rw [Finset.erase_insert_of_ne hu1_ne_u2t, Finset.erase_insert hu2t_not]
  have her4 : (insert u1 (insert hf1 M)).erase hf1 = insert u1 M := by
    rw [Finset.erase_insert_of_ne hu1_ne_hf1,
      Finset.erase_insert (fun h => (hclean _ h).2.2.2.2.2.2.2 rfl)]
  have h4 : P4RootedRun 7 (insert u2t (insert hf1 M)) (insert u1 M) := by
    refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1)) (hM5.trans (by omega))
      (setResolvent_p4Half_true (1 : Fin 4) (by decide) c ▸ NConfigStep.infer ((2 : Fin 4), true)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
        (by simp [p4Half, p4Lit]) (by simp [p4UnitNeg, p4Lit])
        (fun l hl => by rw [Finset.mem_singleton.1 hl]; rfl)) ?_
    refine .step
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1))) hM6
      (her3 ▸ NConfigStep.erase u2t) ?_
    refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1))
      ((Finset.card_insert_le _ _).trans (by omega)) (her4 ▸ NConfigStep.erase hf1) ?_
    exact .refl (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1)
      ((Finset.card_insert_le _ _).trans (by omega))
  exact p4RootedRun_trans h1 (p4RootedRun_trans h2 (p4RootedRun_trans h3 h4))

/-- Derive `p4UnitNeg 0 b` on top of any `M` containing `{r0, r1}` with `M.card ≤ 3` (containing
only root/level-0 clauses) in rooted space `7`. -/
private theorem p4_derive_v0 {M : Finset (SetClause (Fin 4 × Bool))} (b : Bool)
    (hr0 : p4UnitNeg (3 : Fin 4) false ∈ M) (hr1 : p4UnitNeg (3 : Fin 4) true ∈ M)
    (hcard : M.card ≤ 3)
    (honly : ∀ C ∈ M, C = p4UnitNeg (3 : Fin 4) false ∨ C = p4UnitNeg (3 : Fin 4) true ∨
      C = p4UnitPos0 true) :
    P4RootedRun 7 M (insert (p4UnitNeg (0 : Fin 4) b) M) := by
  set u1f := p4UnitNeg (1 : Fin 4) false
  set u1t := p4UnitNeg (1 : Fin 4) true
  set ax0 := p4Ax (0 : Fin 4) (by decide) b
  set hf0 := p4Half (0 : Fin 4) (by decide) b true
  set u0 := p4UnitNeg (0 : Fin 4) b
  have hcleanM : ∀ (c : Bool) (C : SetClause (Fin 4 × Bool)), C ∈ M →
      C ≠ p4Ax (2 : Fin 4) (by decide) false ∧ C ≠ p4Ax (2 : Fin 4) (by decide) true ∧
      C ≠ p4Half (2 : Fin 4) (by decide) false true ∧
      C ≠ p4Half (2 : Fin 4) (by decide) true true ∧
      C ≠ p4UnitNeg (2 : Fin 4) false ∧ C ≠ p4UnitNeg (2 : Fin 4) true ∧
      C ≠ p4Ax (1 : Fin 4) (by decide) c ∧ C ≠ p4Half (1 : Fin 4) (by decide) c true := by
    intro c C hC
    rcases honly C hC with rfl | rfl | rfl <;> cases c <;> decide
  have h1 : P4RootedRun 7 M (insert u1f M) :=
    p4_derive_v1 false hr0 hr1 (by omega) (hcleanM false)
  have hM1 : (insert u1f M).card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
  have hM2 : (insert ax0 (insert u1f M)).card ≤ 5 := (Finset.card_insert_le _ _).trans (by omega)
  have hM3 : (insert hf0 (insert ax0 (insert u1f M))).card ≤ 6 :=
    (Finset.card_insert_le _ _).trans (by omega)
  have hax0_not : ax0 ∉ insert u1f M := by
    intro h; rcases Finset.mem_insert.1 h with h | h
    · cases b <;> revert h <;> decide
    · rcases honly _ h with h | h | h <;> cases b <;> revert h <;> decide
  have hu1f_not : u1f ∉ M := fun h => by
    rcases honly _ h with h | h | h <;> revert h <;> decide
  have hhf0_ne_ax0 : hf0 ≠ ax0 := by cases b <;> decide
  have hhf0_ne_u1f : hf0 ≠ u1f := by cases b <;> decide
  have her1 : (insert hf0 (insert ax0 (insert u1f M))).erase ax0 = insert hf0 (insert u1f M) := by
    rw [Finset.erase_insert_of_ne hhf0_ne_ax0, Finset.erase_insert hax0_not]
  have her2 : (insert hf0 (insert u1f M)).erase u1f = insert hf0 M := by
    rw [Finset.erase_insert_of_ne hhf0_ne_u1f, Finset.erase_insert hu1f_not]
  have h2 : P4RootedRun 7 (insert u1f M) (insert hf0 M) := by
    refine .step (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1)
      (hM1.trans (by omega))
      (.download (p4Ax_mem (0 : Fin 4) (by decide) b)) ?_
    refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1)) (hM2.trans (by omega))
      (setResolvent_p4Ax_false (0 : Fin 4) (by decide) b ▸ NConfigStep.infer ((1 : Fin 4), false)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (by simp [p4Ax, p4Lit]) (by simp [p4UnitNeg, p4Lit])
        (fun l hl => by rw [Finset.mem_singleton.1 hl]; rfl)) ?_
    refine .step
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1)))
      (hM3.trans (by omega)) (her1 ▸ NConfigStep.erase ax0) ?_
    refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1))
      ((Finset.card_insert_le _ _).trans (by omega)) (her2 ▸ NConfigStep.erase u1f) ?_
    exact .refl (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1)
      ((Finset.card_insert_le _ _).trans (by omega))
  have hM4 : (insert hf0 M).card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
  have h3 : P4RootedRun 7 (insert hf0 M) (insert u1t (insert hf0 M)) := by
    refine p4_derive_v1 true (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1) hM4 ?_
    intro C hC
    rcases Finset.mem_insert.1 hC with rfl | hCM
    · cases b <;> decide
    · exact hcleanM true C hCM
  have hu1t_not : u1t ∉ insert hf0 M := by
    intro h; rcases Finset.mem_insert.1 h with h | h
    · cases b <;> revert h <;> decide
    · rcases honly _ h with h | h | h <;> revert h <;> decide
  have hhf0_not : hf0 ∉ M := fun h => by
    rcases honly _ h with h | h | h <;> cases b <;> revert h <;> decide
  have hu0_ne_u1t : u0 ≠ u1t := by cases b <;> decide
  have hu0_ne_hf0 : u0 ≠ hf0 := by cases b <;> decide
  have her3 : (insert u0 (insert u1t (insert hf0 M))).erase u1t = insert u0 (insert hf0 M) := by
    rw [Finset.erase_insert_of_ne hu0_ne_u1t, Finset.erase_insert hu1t_not]
  have her4 : (insert u0 (insert hf0 M)).erase hf0 = insert u0 M := by
    rw [Finset.erase_insert_of_ne hu0_ne_hf0, Finset.erase_insert hhf0_not]
  have h4 : P4RootedRun 7 (insert u1t (insert hf0 M)) (insert u0 M) := by
    have hM5 : (insert u1t (insert hf0 M)).card ≤ 5 := (Finset.card_insert_le _ _).trans (by omega)
    have hM6 : (insert u0 (insert u1t (insert hf0 M))).card ≤ 6 :=
      (Finset.card_insert_le _ _).trans (by omega)
    have hM7 : (insert u0 (insert hf0 M)).card ≤ 5 := (Finset.card_insert_le _ _).trans (by omega)
    have hM8 : (insert u0 M).card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
    refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1)) (hM5.trans (by omega))
      (setResolvent_p4Half_true (0 : Fin 4) (by decide) b ▸ NConfigStep.infer ((1 : Fin 4), true)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
        (by simp [p4Half, p4Lit]) (by simp [p4UnitNeg, p4Lit])
        (fun l hl => by rw [Finset.mem_singleton.1 hl]; rfl)) ?_
    refine .step
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1)))
      (hM6.trans (by omega)) (her3 ▸ NConfigStep.erase u1t) ?_
    refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1))
      (hM7.trans (by omega)) (her4 ▸ NConfigStep.erase hf0) ?_
    exact .refl (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1) (hM8.trans (by omega))
  exact p4RootedRun_trans h1 (p4RootedRun_trans h2 (p4RootedRun_trans h3 h4))

/-- Sharp companion to `not_rootedNRefutableInSpace_pebOr_P4_six`: `pebOr P_4 3` admits a rooted
negative Resolution refutation in clause space `7`. -/
theorem rootedNRefutableInSpace_pebOr_P4_seven :
    RootedNRefutableInSpace (toSetCNF (pebOr path4Digraph (3 : Fin 4))) (3 : Fin 4) 7 := by
  set r0 := p4UnitNeg (3 : Fin 4) false
  set r1 := p4UnitNeg (3 : Fin 4) true
  set M0 : Finset (SetClause (Fin 4 × Bool)) := {r0, r1}
  set u0f := p4UnitNeg (0 : Fin 4) false
  set u0t := p4UnitNeg (0 : Fin 4) true
  set p0t := p4UnitPos0 true
  have hr0 : r0 ∈ M0 := Finset.mem_insert_self _ _
  have hr1 : r1 ∈ M0 := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hM0_card : M0.card ≤ 2 := Finset.card_le_two
  have h1 : P4RootedRun 7 M0 (insert u0f M0) :=
    p4_derive_v0 false hr0 hr1 (by omega) fun C hC => by
      simp only [M0, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hres_src : setResolvent p4Src u0f ((0 : Fin 4), false) = p0t := by decide
  have hres_nil : setResolvent p0t u0t ((0 : Fin 4), true) = ∅ := by decide
  have hp4Src_not : p4Src ∉ insert u0f M0 := by decide
  have hu0f_not : u0f ∉ M0 := by decide
  have hp0t_ne_src : p0t ≠ p4Src := by decide
  have hp0t_ne_u0f : p0t ≠ u0f := by decide
  have her1 : (insert p0t (insert p4Src (insert u0f M0))).erase p4Src =
      insert p0t (insert u0f M0) := by
    rw [Finset.erase_insert_of_ne hp0t_ne_src, Finset.erase_insert hp4Src_not]
  have her2 : (insert p0t (insert u0f M0)).erase u0f = insert p0t M0 := by
    rw [Finset.erase_insert_of_ne hp0t_ne_u0f, Finset.erase_insert hu0f_not]
  have h2 : P4RootedRun 7 (insert u0f M0) (insert p0t M0) := by
    have hM1 : (insert u0f M0).card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
    have hM2 : (insert p4Src (insert u0f M0)).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (by omega)
    have hM3 : (insert p0t (insert p4Src (insert u0f M0))).card ≤ 5 :=
      (Finset.card_insert_le _ _).trans (by omega)
    have hM4 : (insert p0t (insert u0f M0)).card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
    have hM5 : (insert p0t M0).card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
    refine .step (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1)
      (by omega) (.download p4Src_mem) ?_
    refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1)) (by omega)
      (hres_src ▸ NConfigStep.infer ((0 : Fin 4), false)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (by decide) (by decide) (fun l hl => by rw [Finset.mem_singleton.1 hl]; rfl)) ?_
    refine .step
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1)))
      (by omega) (her1 ▸ NConfigStep.erase p4Src) ?_
    refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1))
      (by omega) (her2 ▸ NConfigStep.erase u0f) ?_
    exact .refl (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1) (by omega)
  have h3 : P4RootedRun 7 (insert p0t M0) (insert u0t (insert p0t M0)) :=
    p4_derive_v0 true (Finset.mem_insert_of_mem hr0) (Finset.mem_insert_of_mem hr1)
      ((Finset.card_insert_le _ _).trans (by omega)) fun C hC => by
        simp only [M0, Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
  have h4 : P4RootedRun 7 (insert u0t (insert p0t M0)) (insert ∅ (insert u0t (insert p0t M0))) := by
    have hM5 : (insert p0t M0).card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
    have hM6 : (insert u0t (insert p0t M0)).card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
    have hM7 : (insert (∅ : SetClause (Fin 4 × Bool)) (insert u0t (insert p0t M0))).card ≤ 5 :=
      (Finset.card_insert_le _ _).trans (by omega)
    refine .step (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1)) (by omega)
      (hres_nil ▸ NConfigStep.infer ((0 : Fin 4), true)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
        (by decide) (by decide) (fun l hl => by rw [Finset.mem_singleton.1 hl]; rfl)) ?_
    exact .refl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr0)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr1)))
      (by omega)
  exact p4RootedRun_to_refutable
    (p4RootedRun_trans h1 (p4RootedRun_trans h2 (p4RootedRun_trans h3 h4)))
    (Finset.mem_insert_self _ _)

end P4Disproof

end Papers.arxiv_2608_06443
