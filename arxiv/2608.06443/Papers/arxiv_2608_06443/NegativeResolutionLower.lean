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

public import Papers.arxiv_2608_06443.NegativeResolutionUpper
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card

/-!
# Negative Resolution Clause-Space Lower Bound for `Peb_G[∨]`

This module formalizes Section 5.2 (the lower bound for OR-lifted pebbling formulas):
- Semantic projections `InProj`, `InMProj`, `InBigMProj`, and `InNMProj` (`def:projection`,
  `def:min-projection`);
- **Lemma `lem:cs>nproj`** (`card_negVars_lt_card`): for every nonempty set `D` of clauses over
  `V × Bool`, `|negVars G z D| < |D|`, proved via Hall's Marriage Theorem;
- **Lemma `lem:negative-res`** (`neg_res_step_of_download_pebOr`): projecting a single download
  of a lifted pebbling axiom onto a purely negative memory configuration;
- **Lemma `lem:normal-form`** & **Theorem `thm:translated-refutation`**
  (`nRefutableInNegWidth_of_nRefutableInSpace_pebOr`): translating a space-`s` negative Resolution
  refutation of `Peb_G[∨]` into a negative Resolution refutation of `Peb_G` of negative width at
  most `s - 1` (hence at most `s`);
- **Lemma `lem:white-pebbling`** (`blackPebblable_of_nRefutableInNegWidth`): extracting a black
  pebbling strategy of `G` with `w + 1` pebbles from a negative Resolution refutation of `Peb_G`
  of negative width `w`;
- **Theorem L1782** (`blackPebblingPrice_le_nClauseSpace_pebOr`): `Black(G, z) ≤ N-CS(Peb_G[∨])`.

## Main definitions

* `Papers.arxiv_2608_06443.SetClauseSat`, `Papers.arxiv_2608_06443.SetCNFSat`: truth
  assignment satisfaction for set-clauses and set-CNFs.
* `Papers.arxiv_2608_06443.InProj`, `Papers.arxiv_2608_06443.InMProj`,
  `Papers.arxiv_2608_06443.InBigMProj`, `Papers.arxiv_2608_06443.InNMProj`,
  `Papers.arxiv_2608_06443.negVars`: OR-lifted clause projections and negative projections.
* `Papers.arxiv_2608_06443.NDerivNegWidth`, `Papers.arxiv_2608_06443.NRefutableInNegWidth`:
  negative Resolution derivations bounded by negative width.

## Main results

* `Papers.arxiv_2608_06443.card_negVars_lt_card`: Lemma `lem:cs>nproj`.
* `Papers.arxiv_2608_06443.nRefutableInNegWidth_of_nRefutableInSpace_pebOr`: Theorem
  `thm:translated-refutation` (in sharpened `s - 1` form).
* `Papers.arxiv_2608_06443.blackPebblable_of_nRefutableInNegWidth`: Lemma `lem:white-pebbling`.
* `Papers.arxiv_2608_06443.blackPebblingPrice_le_nClauseSpace_pebOr`: Theorem L1782,
  `Black(G, z) ≤ N-CS(Peb_G[∨])`.
-/

public section

namespace Papers.arxiv_2608_06443

open Cslib.Pebbling Cslib.Logic.PL

section Projections

variable {V W : Type*}

/-- Truth assignment `σ` satisfies a set-clause `c`. -/
def SetClauseSat (σ : W → Bool) (c : SetClause W) : Prop :=
  ∃ l ∈ c, σ l.1 = l.2

/-- Truth assignment `σ` satisfies every clause in a set-CNF `Φ`. -/
def SetCNFSat (σ : W → Bool) (Φ : SetCNF W) : Prop :=
  ∀ c ∈ Φ, SetClauseSat σ c

/-- The OR-collapse `v ↦ σ (v, false) || σ (v, true)` of an assignment over `V × Bool`. -/
def orCollapse (σ : V × Bool → Bool) : V → Bool :=
  fun v => σ (v, false) || σ (v, true)

/-- **Definition `def:projection`**: `C ∈ proj(D)` iff `D ⊨ C[∨]`, equivalently every assignment
`σ` satisfying `D` makes `orCollapse σ` satisfy `C`. -/
def InProj (D : SetCNF (V × Bool)) (C : SetClause V) : Prop :=
  ∀ σ : V × Bool → Bool, SetCNFSat σ D → SetClauseSat (orCollapse σ) C

/-- **Definition `def:min-projection` (part 1)**: `C ∈ mproj(D)` iff `C ∈ proj(D)` and no proper
subclause `C' ⊂ C` lies in `proj(D)`. -/
def InMProj (D : SetCNF (V × Bool)) (C : SetClause V) : Prop :=
  InProj D C ∧ ∀ C' : SetClause V, C' ⊂ C → ¬ InProj D C'

/-- **Definition `def:min-projection` (part 2)**: `C ∈ Mproj(D)` iff `C ∈ mproj(D')` for some
subset `D' ⊆ D`. -/
def InBigMProj (D : SetCNF (V × Bool)) (C : SetClause V) : Prop :=
  ∃ D' ⊆ D, InMProj D' C

/-- Negative projection `NMproj(D)`: clauses in `Mproj(D)` that are either purely negative or
axioms of `pebFormula G z`. -/
def InNMProj [DecidableEq V] [Fintype V] (G : Digraph V) (z : V)
    (D : SetCNF (V × Bool)) (C : SetClause V) : Prop :=
  InBigMProj D C ∧ (IsNegSetClause C ∨ C ∈ toSetCNF (pebFormula G z))

/-- The set `V⁻` of variables appearing negated in some clause of `NMproj(D)`. -/
noncomputable def negVars [DecidableEq V] [Fintype V] (G : Digraph V) (z : V)
    (D : SetCNF (V × Bool)) : Finset V := by
  classical
  exact Finset.univ.filter fun x => ∃ C, InNMProj G z D C ∧ (x, false) ∈ C

/-- Any clause `C ∈ InProj D` contains a minimal subclause `C' ⊆ C` with `InMProj D C'`. -/
theorem exists_inMProj_subset {D : SetCNF (V × Bool)} {C : SetClause V}
    (h : InProj D C) : ∃ C' ⊆ C, InMProj D C' := by
  induction hcard : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases hmin : ∀ C' : SetClause V, C' ⊂ C → ¬ InProj D C'
    · exact ⟨C, le_rfl, h, hmin⟩
    · push Not at hmin
      obtain ⟨C', hss, hproj⟩ := hmin
      have hlt : C'.card < n := hcard ▸ Finset.card_lt_card hss
      obtain ⟨C'', hsub'', hm''⟩ := ih C'.card hlt hproj rfl
      exact ⟨C'', hsub''.trans hss.subset, hm''⟩

end Projections

/-- Every nonempty `Finset V` has a `G`-maximal element (no outgoing edge into the set) when
`G.Adj` is well-founded. -/
private theorem exists_maximal_in_finset {V : Type*} [Finite V] {G : Digraph V}
    (hG : WellFounded G.Adj) {S : Finset V} (hS : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
  classical
  have := Fintype.ofFinite V
  let desc : V → ℕ := fun x => (Finset.univ.filter fun y => Relation.TransGen G.Adj x y).card
  obtain ⟨x, hxS, hmin⟩ := Finset.exists_min_image S desc hS
  refine ⟨x, hxS, fun y hyS hxy => ?_⟩
  have hsub : (Finset.univ.filter fun w => Relation.TransGen G.Adj y w) ⊂
      (Finset.univ.filter fun w => Relation.TransGen G.Adj x w) := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun w hw => ?_, fun heq => ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Relation.TransGen.head hxy (Finset.mem_filter.1 hw).2⟩
    · have hy_in : y ∈ Finset.univ.filter fun w => Relation.TransGen G.Adj x w :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.TransGen.single hxy⟩
      rw [← heq] at hy_in
      exact not_transGen_self hG y (Finset.mem_filter.1 hy_in).2
  have hlt : desc y < desc x := Finset.card_lt_card hsub
  have hle := hmin y hyS
  omega

section HallBound

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Lemma `lem:cs>nproj`**: for any finite acyclic digraph `G`, sink `z`, and nonempty clause
set `D` over `V × Bool`, `|negVars G z D| < |D|`. -/
theorem card_negVars_lt_card {G : Digraph V} (hG : WellFounded G.Adj) (z : V)
    {D : SetCNF (V × Bool)} (hD : D.Nonempty) :
    (negVars G z D).card < D.card := by
  classical
  set Vneg := negVars G z D
  by_cases hVne : Vneg.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hVne, Finset.card_empty]
    exact Finset.card_pos.2 hD
  by_contra hle
  push Not at hle
  -- Full literal incidence between clauses `c ∈ D` and variables `x ∈ Vneg`.
  let adjC : SetClause (V × Bool) → Finset V := fun c =>
    Vneg.filter fun x => ∃ a b : Bool, ((x, a), b) ∈ c
  let nbr : Finset (SetClause (V × Bool)) → Finset V := fun E => E.biUnion adjC
  -- Find a partition `D = D₁ ∪ D₂`, `Vneg = V₁ ∪ V₂` with `V₂.Nonempty`, `nbr D₁ ⊆ V₁` (so no
  -- clause in `D₁` mentions any variable in `V₂`), and Hall's condition from `D₂` into `V₂`.
  have hpart : ∃ (D₁ D₂ : Finset (SetClause (V × Bool))) (V₂ : Finset V),
      D₁ ⊆ D ∧ D₂ ⊆ D ∧ D₁ ∪ D₂ = D ∧ V₂ ⊆ Vneg ∧ V₂.Nonempty ∧
      (∀ c ∈ D₁, ∀ x ∈ V₂, ∀ a b : Bool, ((x, a), b) ∉ c) ∧
      ∃ f : {c // c ∈ D₂} → V, Function.Injective f ∧ ∀ c, f c ∈ adjC c.1 ∩ V₂ := by
    let bad : Finset (Finset (SetClause (V × Bool))) :=
      D.powerset.filter fun E => (nbr E).card < E.card
    by_cases hbad : bad.Nonempty
    · obtain ⟨D₁, hD₁_mem, hD₁_max⟩ := Finset.exists_max_image bad Finset.card hbad
      obtain ⟨hD₁_pow, hD₁_lt⟩ := Finset.mem_filter.1 hD₁_mem
      have hD₁_sub : D₁ ⊆ D := Finset.mem_powerset.1 hD₁_pow
      let D₂ := D \ D₁
      let V₁ := nbr D₁
      let V₂ := Vneg \ V₁
      have hV₁_sub : V₁ ⊆ Vneg := Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _
      have hV₂_ne : V₂.Nonempty := by
        have h1 : V₁.card < D₁.card := hD₁_lt
        have h2 : D₁.card ≤ D.card := Finset.card_le_card hD₁_sub
        have h3 : V₁.card < Vneg.card := lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hle
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Vneg ⊆ V₁ := Finset.sdiff_eq_empty_iff_subset.1 hemp
        have := Finset.card_le_card hsub
        omega
      have hhall : ∀ s : Finset {c // c ∈ D₂},
          s.card ≤ (s.biUnion fun c => adjC c.1 ∩ V₂).card := by
        intro s
        by_contra hlt_s
        push Not at hlt_s
        let E : Finset (SetClause (V × Bool)) := s.image Subtype.val
        have hE_sub : E ⊆ D₂ := by
          intro c hc; rcases Finset.mem_image.1 hc with ⟨x, _, rfl⟩; exact x.2
        have hE_card : E.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
        have hE_ne : E.Nonempty := Finset.card_pos.1 (by omega)
        have hdisj : Disjoint D₁ E :=
          Finset.disjoint_sdiff.mono_right hE_sub
        have hnbr_sub : nbr (D₁ ∪ E) ⊆ V₁ ∪ (s.biUnion fun c => adjC c.1 ∩ V₂) := by
          intro x hx
          rcases Finset.mem_biUnion.1 hx with ⟨c, hc, hxc⟩
          rcases Finset.mem_union.1 hc with hc1 | hcE
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨c, hc1, hxc⟩)
          · by_cases hx1 : x ∈ V₁
            · exact Finset.mem_union_left _ hx1
            · rcases Finset.mem_image.1 hcE with ⟨⟨c', hc'⟩, hc's, rfl⟩
              exact Finset.mem_union_right _
                (Finset.mem_biUnion.2 ⟨⟨c', hc'⟩, hc's, Finset.mem_inter.2
                  ⟨hxc, Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hxc).1, hx1⟩⟩⟩)
        have hlt_union : (nbr (D₁ ∪ E)).card < (D₁ ∪ E).card := by
          have h1 := Finset.card_le_card hnbr_sub
          have h2 := Finset.card_union_le V₁ (s.biUnion fun c => adjC c.1 ∩ V₂)
          have hV₁_eq : V₁.card = (nbr D₁).card := rfl
          rw [Finset.card_union_of_disjoint hdisj]
          omega
        have hin_bad : D₁ ∪ E ∈ bad :=
          Finset.mem_filter.2 ⟨Finset.mem_powerset.2
            (Finset.union_subset hD₁_sub (hE_sub.trans Finset.sdiff_subset)), hlt_union⟩
        have hle_max := hD₁_max (D₁ ∪ E) hin_bad
        rw [Finset.card_union_of_disjoint hdisj] at hle_max
        have : 0 < E.card := Finset.card_pos.2 hE_ne
        omega
      obtain ⟨f, hfinj, hfmem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective
          (t := fun c : {c // c ∈ D₂} => adjC c.1 ∩ V₂)).1 hhall
      refine ⟨D₁, D₂, V₂, hD₁_sub, Finset.sdiff_subset, Finset.union_sdiff_of_subset hD₁_sub,
        Finset.sdiff_subset, hV₂_ne, ?_, f, hfinj, hfmem⟩
      intro c hcD₁ x hxV₂ a b hmem
      have hxVneg : x ∈ Vneg := (Finset.mem_sdiff.1 hxV₂).1
      have hxV₁ : x ∈ V₁ := Finset.mem_biUnion.2
        ⟨c, hcD₁, Finset.mem_filter.2 ⟨hxVneg, a, b, hmem⟩⟩
      exact (Finset.mem_sdiff.1 hxV₂).2 hxV₁
    · -- No deficient subset exists: `D₁ = ∅`, `D₂ = D`, `V₂ = Vneg`.
      have hhall : ∀ s : Finset {c // c ∈ D},
          s.card ≤ (s.biUnion fun c => adjC c.1 ∩ Vneg).card := by
        intro s
        let E : Finset (SetClause (V × Bool)) := s.image Subtype.val
        have hE_sub : E ⊆ D := fun c hc => by
          rcases Finset.mem_image.1 hc with ⟨x, _, rfl⟩; exact x.2
        have hE_card : E.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
        have hnotbad : ¬ (nbr E).card < E.card := fun hlt =>
          hbad ⟨E, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hE_sub, hlt⟩⟩
        have hbi : s.biUnion (fun c => adjC c.1 ∩ Vneg) = nbr E := by
          ext x
          simp only [nbr, E, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_image, adjC,
            Finset.mem_filter]
          constructor
          · rintro ⟨⟨c, hc⟩, hcs, ⟨hxV, hlit⟩, _⟩
            exact ⟨c, ⟨⟨c, hc⟩, hcs, rfl⟩, hxV, hlit⟩
          · rintro ⟨c, ⟨⟨c', hc'⟩, hcs, rfl⟩, hxV, hlit⟩
            exact ⟨⟨c', hc'⟩, hcs, ⟨hxV, hlit⟩, hxV⟩
        rw [hbi]; omega
      obtain ⟨f, hfinj, hfmem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective
          (t := fun c : {c // c ∈ D} => adjC c.1 ∩ Vneg)).1 hhall
      exact ⟨∅, D, Vneg, Finset.empty_subset _, le_rfl, Finset.empty_union _, le_rfl, hVne,
        fun _ h => absurd h (Finset.notMem_empty _), f, hfinj, hfmem⟩
  obtain ⟨D₁, D₂, V₂, _, _, hDunion, hV₂_sub, hV₂_ne, hD₁_disj, f, hfinj, hfmem⟩ := hpart
  -- Build `α₂ : V × Bool → Bool` satisfying every `c ∈ D₂` via `f c ∈ V₂` while keeping
  -- `orCollapse α₂ x = true` for EVERY `x ∈ V₂`!
  let α₂ : V × Bool → Bool := fun p =>
    if h : ∃ c : {c // c ∈ D₂}, f c = p.1 then
      let c₀ := h.choose
      have hlit : ∃ a b : Bool, ((p.1, a), b) ∈ c₀.1 :=
        h.choose_spec ▸ (Finset.mem_filter.1 (Finset.mem_inter.1 (hfmem c₀)).1).2
      let a₀ := hlit.choose
      let b₀ := hlit.choose_spec.choose
      if p.2 = a₀ then b₀ else true
    else true
  have hα₂_sat : ∀ c ∈ D₂, ∃ x ∈ V₂, ∃ a : Bool, ((x, a), α₂ (x, a)) ∈ c := by
    intro c hc
    set c' : {c // c ∈ D₂} := ⟨c, hc⟩
    have hfx : f c' ∈ V₂ := (Finset.mem_inter.1 (hfmem c')).2
    have hex : ∃ d : {c // c ∈ D₂}, f d = f c' := ⟨c', rfl⟩
    have hch : hex.choose = c' := hfinj hex.choose_spec
    have hlit : ∃ a b : Bool, ((f c', a), b) ∈ hex.choose.1 := by
      have h0 : ∃ a b : Bool, ((f hex.choose, a), b) ∈ hex.choose.1 :=
        (Finset.mem_filter.1 (Finset.mem_inter.1 (hfmem hex.choose)).1).2
      simpa [hex.choose_spec] using h0
    let a₀ := hlit.choose
    let b₀ := hlit.choose_spec.choose
    have hmem_lit : ((f c', a₀), b₀) ∈ c := by
      have h1 : ((f c', a₀), b₀) ∈ hex.choose.1 := hlit.choose_spec.choose_spec
      exact (show hex.choose.1 = c from congrArg Subtype.val hch) ▸ h1
    have hval : α₂ (f c', a₀) = b₀ := by
      simp only [α₂, hex, ↓reduceDIte, a₀, b₀, ↓reduceIte]
    exact ⟨f c', hfx, a₀, hval ▸ hmem_lit⟩
  have hα₂_or : ∀ x : V, orCollapse α₂ x = true := by
    intro x
    unfold orCollapse
    by_cases hex : ∃ c : {c // c ∈ D₂}, f c = x
    · simp only [α₂, hex, ↓reduceDIte]
      split_ifs with h1 h2
      · rw [← h1] at h2; cases h2
      · simp
      · simp
      · simp
    · simp only [α₂, hex, ↓reduceDIte]; rfl
  -- Pick a clause `C ∈ InNMProj G z D` whose `V₂`-part is nonempty and purely negative!
  have hC_pick : ∃ C : SetClause V, InNMProj G z D C ∧
      (∃ l ∈ C, l.1 ∈ V₂) ∧ (∀ l ∈ C, l.1 ∈ V₂ → l.2 = false) := by
    by_cases hneg_ex : ∃ C, InNMProj G z D C ∧ IsNegSetClause C ∧ ∃ x ∈ V₂, (x, false) ∈ C
    · obtain ⟨C, hC_nm, hC_neg, x, hxV₂, hxC⟩ := hneg_ex
      exact ⟨C, hC_nm, ⟨(x, false), hxC, hxV₂⟩, fun l hl _ => hC_neg l hl⟩
    · -- No purely negative clause in `InNMProj G z D` mentions `V₂`; take a `G`-maximal `x₀ ∈ V₂`.
      obtain ⟨x₀, hx₀V₂, hx₀max⟩ := exists_maximal_in_finset hG hV₂_ne
      obtain ⟨C, hC_nm, hx₀C⟩ := (Finset.mem_filter.1 (hV₂_sub hx₀V₂)).2
      have hC_not_neg : ¬ IsNegSetClause C := fun hn => hneg_ex ⟨C, hC_nm, hn, x₀, hx₀V₂, hx₀C⟩
      have hC_ax : C ∈ toSetCNF (pebFormula G z) := hC_nm.2.resolve_left hC_not_neg
      simp only [toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
        List.mem_cons] at hC_ax
      obtain ⟨c, rfl | hc_map, rfl⟩ := hC_ax
      · exfalso
        exact hC_not_neg fun l hl => by rw [List.mem_singleton.1 (List.mem_toFinset.1 hl)]
      · rcases hc_map with ⟨y, _, rfl⟩
        have hx₀y : G.Adj x₀ y := by
          simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append, List.mem_map,
            List.mem_singleton, Prod.mk.injEq] at hx₀C
          rcases hx₀C with ⟨u, hu, rfl, _⟩ | ⟨_, hfl⟩
          · exact (mem_predList G).1 hu
          · cases hfl
        have hy_not_V₂ : y ∉ V₂ := fun hyV₂ => hx₀max y hyV₂ hx₀y
        refine ⟨(pebClause G y).toFinset, hC_nm, ⟨(x₀, false), hx₀C, hx₀V₂⟩, fun l hl hlV₂ => ?_⟩
        simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append, List.mem_map,
          List.mem_singleton] at hl
        rcases hl with ⟨u, _, rfl⟩ | rfl
        · rfl
        · exact (hy_not_V₂ hlV₂).elim
  obtain ⟨C, ⟨⟨Dhat, hDhat_sub, hC_proj, hC_min⟩, _⟩, ⟨l₀, hl₀C, hl₀V₂⟩, hC_V₂_neg⟩ := hC_pick
  -- Split `C` into `C₁ = {l ∈ C | l.1 ∉ V₂} ⊂ C` and `C₂ = {l ∈ C | l.1 ∈ V₂}`.
  let C₁ := C.filter fun l => l.1 ∉ V₂
  have hC₁_ss : C₁ ⊂ C := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hm : l₀ ∈ C₁ := heq ▸ hl₀C
    exact (Finset.mem_filter.1 hm).2 hl₀V₂
  have hnot_proj : ¬ InProj Dhat C₁ := hC_min C₁ hC₁_ss
  unfold InProj at hnot_proj
  push Not at hnot_proj
  obtain ⟨σ₁, hσ₁_sat, hσ₁_fal⟩ := hnot_proj
  -- Hybrid assignment `σ`: `α₂` on `V₂ × Bool`, `σ₁` outside `V₂ × Bool`.
  let σ : V × Bool → Bool := fun p => if p.1 ∈ V₂ then α₂ p else σ₁ p
  have hσ_sat : SetCNFSat σ Dhat := by
    intro c hcDhat
    have hcD : c ∈ D := hDhat_sub hcDhat
    rw [← hDunion] at hcD
    rcases Finset.mem_union.1 hcD with hcD₁ | hcD₂
    · obtain ⟨⟨⟨x, b⟩, a⟩, hxba_c, hval⟩ := hσ₁_sat c hcDhat
      have hx_not : x ∉ V₂ := fun hxV₂ => hD₁_disj c hcD₁ x hxV₂ b a hxba_c
      exact ⟨((x, b), a), hxba_c, by simp [σ, hx_not, hval]⟩
    · obtain ⟨x, hxV₂, a, hxa_c⟩ := hα₂_sat c hcD₂
      exact ⟨((x, a), α₂ (x, a)), hxa_c, by simp [σ, hxV₂]⟩
  obtain ⟨l, hlC, hl_sat⟩ := hC_proj σ hσ_sat
  by_cases hlV₂ : l.1 ∈ V₂
  · have hlf : l.2 = false := hC_V₂_neg l hlC hlV₂
    have hor : orCollapse σ l.1 = true := by
      simp only [orCollapse, σ, hlV₂, ↓reduceIte]
      exact hα₂_or l.1
    rw [hor, hlf] at hl_sat
    cases hl_sat
  · have hor : orCollapse σ l.1 = orCollapse σ₁ l.1 := by
      simp only [orCollapse, σ, hlV₂, ↓reduceIte]
    rw [hor] at hl_sat
    exact hσ₁_fal ⟨l, Finset.mem_filter.2 ⟨hlC, hlV₂⟩, hl_sat⟩

end HallBound

section NegWidthAndWhitePebbling

variable {V : Type*} [DecidableEq V]

/-- Negative Resolution derivation from `Φ` in which every derived (purely negative) clause has
size at most `w`. On Horn formulas (`pebFormula G z`), every resolution step resolves an axiom
`c₁ ∈ Φ` with a purely negative derived clause `c₂`. -/
inductive NDerivNegWidth (Φ : SetCNF V) (w : ℕ) : SetClause V → Prop where
  | ax_neg {c : SetClause V} (hc : c ∈ Φ) (hneg : IsNegSetClause c) (hcard : c.card ≤ w) :
      NDerivNegWidth Φ w c
  | res {c₁ c₂ : SetClause V} (v : V) (hc₁ : c₁ ∈ Φ) (h₂ : NDerivNegWidth Φ w c₂)
      (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
      (hres_neg : IsNegSetClause (setResolvent c₁ c₂ v))
      (hcard : (setResolvent c₁ c₂ v).card ≤ w) :
      NDerivNegWidth Φ w (setResolvent c₁ c₂ v)

/-- `NRefutableInNegWidth φ w` holds when `φ` has a negative Resolution refutation of negative
width at most `w`. -/
def NRefutableInNegWidth (φ : CNF V) (w : ℕ) : Prop :=
  NDerivNegWidth (toSetCNF φ) w ∅

/-- Monotonicity of `NDerivNegWidth` in `w`. -/
theorem nDerivNegWidth_mono {Φ : SetCNF V} {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) {c : SetClause V}
    (hd : NDerivNegWidth Φ w₁ c) : NDerivNegWidth Φ w₂ c := by
  induction hd with
  | ax_neg hc hneg hcard => exact .ax_neg hc hneg (hcard.trans h)
  | res v hc₁ _ hv₁ hv₂ hneg hcard ih => exact .res v hc₁ ih hv₁ hv₂ hneg (hcard.trans h)

/-- Helper: removing black pebbles from `A` down to any subset `B ⊆ A` in `blackPebbleGame G k`. -/
private theorem exists_blackPebbleGame_remove_subset {G : Digraph V} {k : ℕ}
    {A B : Finset V} (hBA : B ⊆ A) (hA : A.card ≤ k) :
    ∃ ms, (blackPebbleGame G k).MTr A ms B := by
  induction h : (A \ B).card generalizing A with
  | zero =>
    obtain rfl : A = B :=
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h)).antisymm hBA
    exact ⟨[], .refl⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ : (A \ B).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨_, hxB⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨ms, hms⟩ := ih (A := A.erase x)
      (fun u hu => Finset.mem_erase.2 ⟨fun hux => hxB (hux ▸ hu), hBA hu⟩)
      (Finset.card_erase_le.trans hA)
      (by rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hx, h]; rfl)
    exact ⟨.remove x :: ms, .stepL ⟨.remove, Finset.card_erase_le.trans hA⟩ hms⟩

/-- **Lemma `lem:white-pebbling`** (via exact time-reversal to black pebbling): if `pebFormula G z`
has a negative Resolution refutation of negative width at most `w`, then
`BlackPebblable G (w + 1) z` (hence `Black(G, z) ≤ w + 1`). -/
theorem blackPebblable_of_nRefutableInNegWidth [Fintype V] {G : Digraph V}
    {z : V} {w : ℕ}
    (h : NRefutableInNegWidth (pebFormula G z) w) :
    BlackPebblable G (w + 1) z := by
  have hrev : ∀ {C : SetClause V}, NDerivNegWidth (toSetCNF (pebFormula G z)) w C →
      IsNegSetClause C ∧ C.card ≤ w ∧
      ∃ ms, (blackPebbleGame G (w + 1)).MTr (C.image Prod.fst) ms {z} := by
    intro C hC
    induction hC with
    | @ax_neg c hc hneg hcard =>
      simp only [toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
        List.mem_cons] at hc
      obtain ⟨cl, rfl | hmap, rfl⟩ := hc
      · refine ⟨hneg, hcard, [], ?_⟩
        have heq : ([(z, false)].toFinset.image Prod.fst) = {z} := by ext x; simp
        rw [heq]; exact .refl
      · exfalso
        rcases hmap with ⟨v, _, rfl⟩
        have hpos : (v, true) ∈ (pebClause G v).toFinset := by
          simp [pebClause_eq_append]
        have := hneg (v, true) hpos
        simp at this
    | @res c₁ c₂ v hc₁ h₂ hv₁ hv₂ hres_neg hcard ih =>
      obtain ⟨hneg2, hcard2, ms2, hms2⟩ := ih
      -- `c₁` contains `(v, true)` and lies in `toSetCNF (pebFormula G z)`, so `c₁ = pebClause G v`.
      have hc₁_eq : c₁ = (pebClause G v).toFinset := by
        simp only [toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
          List.mem_cons] at hc₁
        obtain ⟨cl, rfl | hmap, rfl⟩ := hc₁
        · simp at hv₁
        · rcases hmap with ⟨u, _, rfl⟩
          simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append, List.mem_map,
            List.mem_singleton, Prod.mk.injEq] at hv₁
          rcases hv₁ with ⟨_, _, _, hfl⟩ | ⟨rfl, _⟩
          · cases hfl
          · rfl
      set R := setResolvent c₁ c₂ v
      have hR_card : (R.image Prod.fst).card ≤ w := Finset.card_image_le.trans hcard
      have hpreds : ∀ u, G.Adj u v → u ∈ R.image Prod.fst := by
        intro u huv
        refine Finset.mem_image.2 ⟨(u, false), ?_, rfl⟩
        refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨by simp, ?_⟩)
        rw [hc₁_eq]
        simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append, List.mem_map]
        exact Or.inl ⟨u, (mem_predList G).2 huv, rfl⟩
      have hstep_v : (blackPebbleGame G (w + 1)).Tr (R.image Prod.fst) (.place v)
          (insert v (R.image Prod.fst)) :=
        ⟨.place hpreds, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hR_card 1)⟩
      have hsub2 : c₂.image Prod.fst ⊆ insert v (R.image Prod.fst) := by
        intro u hu
        rcases Finset.mem_image.1 hu with ⟨⟨u', b⟩, hu'c₂, rfl⟩
        have hb : b = false := hneg2 (u', b) hu'c₂
        subst hb
        by_cases huv : u' = v
        · exact huv ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(u', false), ?_, rfl⟩)
          exact Finset.mem_union_right _
            (Finset.mem_erase.2 ⟨fun heq => huv (Prod.mk.inj heq).1, hu'c₂⟩)
      obtain ⟨ms_rem, hms_rem⟩ := exists_blackPebbleGame_remove_subset (G := G) (k := w + 1)
        hsub2 hstep_v.2
      exact ⟨hres_neg, hcard, .place v :: (ms_rem ++ ms2),
        .stepL hstep_v (Cslib.LTS.MTr.comp _ hms_rem hms2)⟩
  obtain ⟨_, _, ms, hms⟩ := hrev h
  rw [Finset.image_empty] at hms
  exact ⟨ms, {z}, hms, Finset.mem_singleton_self z⟩

end NegWidthAndWhitePebbling

section TranslationAndLowerBound

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Every axiom `A ∈ pebOrBody G` comes from `liftOrClause (pebClause G w)` for some `w : V`:
its positive literals are precisely `((w, false), true)` and `((w, true), true)`, and for every
predecessor `u` of `w` (`G.Adj u w`), some `((u, b_u), false)` lies in `A`. -/
private theorem pebOrBody_spec {G : Digraph V} {A : SetClause (V × Bool)} (hA : A ∈ pebOrBody G) :
    ∃ w : V,
      ((w, false), true) ∈ A ∧ ((w, true), true) ∈ A ∧
      (∀ l ∈ A, l.2 = true → l = ((w, false), true) ∨ l = ((w, true), true)) ∧
      (∀ u, G.Adj u w → ∃ b : Bool, ((u, b), false) ∈ A) := by
  simp only [pebOrBody_eq_flatMap, toSetCNF_eq_toFinset, List.mem_toFinset, List.mem_map,
    List.mem_flatMap] at hA
  obtain ⟨c, ⟨cl, hcl, hc_lift⟩, rfl⟩ := hA
  rcases hcl with ⟨w, _, rfl⟩
  have haux : ∀ (l : List V) (c' : Clause (V × Bool)),
      c' ∈ liftOrClause (l.map (fun u => (u, false)) ++ [(w, true)]) →
      ((w, false), true) ∈ c' ∧ ((w, true), true) ∈ c' ∧
      (∀ lit ∈ c', lit.2 = true → lit = ((w, false), true) ∨ lit = ((w, true), true)) ∧
      (∀ u ∈ l, ∃ b : Bool, ((u, b), false) ∈ c') := by
    intro l
    induction l with
    | nil =>
      intro c' hc'
      simp only [List.map_nil, List.nil_append, liftOrClause_nil, liftOrClause_cons_true,
        List.map_cons, List.map_nil,
        List.mem_singleton] at hc'
      subst hc'
      refine ⟨by simp, by simp, fun lit hlit _ => by simpa using hlit, fun _ h => by cases h⟩
    | cons u rest ih =>
      intro c' hc'
      simp only [List.map_cons, List.cons_append,
        liftOrClause_cons_false, List.mem_append,
        List.mem_map] at hc'
      rcases hc' with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih d hd
        refine ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, fun lit hlit ht => ?_,
          fun x hx => ?_⟩
        · rcases List.mem_cons.1 hlit with rfl | hlit'
          · simp at ht
          · exact h3 lit hlit' ht
        · rcases List.mem_cons.1 hx with rfl | hx'
          · exact ⟨false, List.mem_cons_self⟩
          · obtain ⟨b, hb⟩ := h4 x hx'; exact ⟨b, List.mem_cons_of_mem _ hb⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih d hd
        refine ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, fun lit hlit ht => ?_,
          fun x hx => ?_⟩
        · rcases List.mem_cons.1 hlit with rfl | hlit'
          · simp at ht
          · exact h3 lit hlit' ht
        · rcases List.mem_cons.1 hx with rfl | hx'
          · exact ⟨true, List.mem_cons_self⟩
          · obtain ⟨b, hb⟩ := h4 x hx'; exact ⟨b, List.mem_cons_of_mem _ hb⟩
  obtain ⟨h1, h2, h3, h4⟩ := haux (predList G w) c hc_lift
  exact ⟨w, List.mem_toFinset.2 h1, List.mem_toFinset.2 h2,
    fun l hl ht => h3 l (List.mem_toFinset.1 hl) ht,
    fun u huv => let ⟨b, hb⟩ := h4 u ((mem_predList G).2 huv); ⟨b, List.mem_toFinset.2 hb⟩⟩

/-- **Lemma `lem:negative-res` (single-axiom projection step)**:
Suppose `N` is a purely negative set of clauses over `V × Bool`, `A ∈ pebOrBody G` is a lifted
pebbling axiom for vertex `w`, and every purely negative clause in `InNMProj G z N` is subsumed
by some `NDerivNegWidth (toSetCNF (pebFormula G z)) w_max` clause.
Then for any purely negative clause `C` with `InProj (insert A N) C` and `C.card ≤ w_max`, `C` is
also subsumed by some `NDerivNegWidth (toSetCNF (pebFormula G z)) w_max` clause! -/
theorem neg_res_step_of_download_pebOr {G : Digraph V} {z : V} {w_max : ℕ}
    {N : SetCNF (V × Bool)} (hN_neg : ∀ D ∈ N, IsNegSetClause D)
    (hIH : ∀ C₀ : SetClause V, IsNegSetClause C₀ → InNMProj G z N C₀ →
      ∃ C₁ ⊆ C₀, NDerivNegWidth (toSetCNF (pebFormula G z)) w_max C₁)
    {A : SetClause (V × Bool)} (hA : A ∈ pebOrBody G)
    {C : SetClause V} (hC_neg : IsNegSetClause C) (hC_card : C.card ≤ w_max)
    (hC_proj : InProj (insert A N) C) :
    ∃ C₁ ⊆ C, NDerivNegWidth (toSetCNF (pebFormula G z)) w_max C₁ := by
  by_cases hprojN : InProj N C
  · obtain ⟨C', hC'_sub, hC'_min⟩ := exists_inMProj_subset hprojN
    have hC'_neg : IsNegSetClause C' := fun l hl => hC_neg l (hC'_sub hl)
    have hC'_nm : InNMProj G z N C' := ⟨⟨N, le_rfl, hC'_min⟩, Or.inl hC'_neg⟩
    obtain ⟨C₁, hsub1, hd1⟩ := hIH C' hC'_neg hC'_nm
    exact ⟨C₁, hsub1.trans hC'_sub, hd1⟩
  · obtain ⟨w, hw0, hw1, _, hpreds⟩ := pebOrBody_spec hA
    -- Step 1: `InProj N (insert (w, false) C)`.
    have hproj_w : InProj N (insert (w, false) C) := by
      intro σ hσN
      by_cases hC_sat : SetClauseSat (orCollapse σ) C
      · obtain ⟨l, hlC, hl⟩ := hC_sat
        exact ⟨l, Finset.mem_insert_of_mem hlC, hl⟩
      · have hA_fal : ¬ SetClauseSat σ A := fun hAsat =>
          hC_sat (hC_proj σ fun D hD => (Finset.mem_insert.1 hD).elim (· ▸ hAsat) (hσN D))
        have h0 : σ (w, false) = false := by
          cases h : σ (w, false)
          · rfl
          · exact (hA_fal ⟨((w, false), true), hw0, h⟩).elim
        have h1 : σ (w, true) = false := by
          cases h : σ (w, true)
          · rfl
          · exact (hA_fal ⟨((w, true), true), hw1, h⟩).elim
        exact ⟨(w, false), Finset.mem_insert_self _ _, by simp [orCollapse, h0, h1]⟩
    -- Step 2: Take a minimal projected subclause `D₀ ⊆ insert (w, false) C`.
    obtain ⟨D₀, hD₀_sub, hD₀_min⟩ := exists_inMProj_subset hproj_w
    have hD₀_neg : IsNegSetClause D₀ := fun l hl =>
      (Finset.mem_insert.1 (hD₀_sub hl)).elim (fun h => h ▸ rfl) (hC_neg l)
    have hD₀_nm : InNMProj G z N D₀ := ⟨⟨N, le_rfl, hD₀_min⟩, Or.inl hD₀_neg⟩
    obtain ⟨C₀, hC₀_sub, hC₀_der⟩ := hIH D₀ hD₀_neg hD₀_nm
    by_cases hw_in : (w, false) ∈ C₀
    · -- Step 3: Every predecessor `u` of `w` has `(u, false) ∈ C`!
      have hu_in_C : ∀ u, G.Adj u w → (u, false) ∈ C := by
        intro u huw
        by_contra hu_not
        unfold InProj at hprojN
        push Not at hprojN
        obtain ⟨σ, hσN, hσC⟩ := hprojN
        -- Lower `(u, false)` and `(u, true)` to `false`!
        let σ' : V × Bool → Bool := fun p => if p.1 = u then false else σ p
        have hσ'_N : SetCNFSat σ' N := by
          intro D hDN
          obtain ⟨⟨⟨x, b'⟩, a⟩, hxa, hval⟩ := hσN D hDN
          have ha : a = false := hN_neg D hDN ((x, b'), a) hxa
          subst ha
          refine ⟨((x, b'), false), hxa, ?_⟩
          by_cases hxu : x = u
          · simp [σ', hxu]
          · simp [σ', hxu, hval]
        have hσ'_A : SetClauseSat σ' A := by
          obtain ⟨b, hb⟩ := hpreds u huw
          exact ⟨((u, b), false), hb, by simp [σ']⟩
        have hσ'_ins : SetCNFSat σ' (insert A N) :=
          fun D hD => (Finset.mem_insert.1 hD).elim (· ▸ hσ'_A) (hσ'_N D)
        obtain ⟨l, hlC, hl_sat⟩ := hC_proj σ' hσ'_ins
        have hlf : l.2 = false := hC_neg l hlC
        have hlu : l.1 ≠ u := fun heq =>
          have hle : l = (u, false) := Prod.ext heq hlf
          hu_not (hle ▸ hlC)
        have hor : orCollapse σ' l.1 = orCollapse σ l.1 := by simp [orCollapse, σ', hlu]
        exact hσC ⟨l, hlC, hor ▸ hl_sat⟩
      -- Step 4: Resolve `(pebClause G w).toFinset` with `C₀` on `w`!
      set R := setResolvent (pebClause G w).toFinset C₀ w
      have hR_sub : R ⊆ C := by
        intro l hl
        rcases Finset.mem_union.1 hl with h1 | h2
        · rcases Finset.mem_erase.1 h1 with ⟨hne, hlp⟩
          simp only [pebClause_eq_append, List.mem_toFinset, List.mem_append, List.mem_map,
            List.mem_singleton] at hlp
          rcases hlp with ⟨u, hu, rfl⟩ | rfl
          · exact hu_in_C u ((mem_predList G).1 hu)
          · exact (hne rfl).elim
        · rcases Finset.mem_erase.1 h2 with ⟨hne, hl0⟩
          exact (Finset.mem_insert.1 (hD₀_sub (hC₀_sub hl0))).resolve_left hne
      have hR_neg : IsNegSetClause R := fun l hl => hC_neg l (hR_sub hl)
      have hR_card : R.card ≤ w_max := (Finset.card_le_card hR_sub).trans hC_card
      have hpeb_mem : (pebClause G w).toFinset ∈ toSetCNF (pebFormula G z) := by
        simp only [toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
          List.mem_cons]
        exact ⟨pebClause G w, Or.inr ⟨w, Finset.mem_toList.2 (Finset.mem_univ w), rfl⟩, rfl⟩
      exact ⟨R, hR_sub,
        .res w hpeb_mem hC₀_der (by simp [pebClause_eq_append]) hw_in hR_neg hR_card⟩
    · -- `(w, false) ∉ C₀`, so `C₀ ⊆ C` directly!
      have hC₀_sub_C : C₀ ⊆ C := fun l hl =>
        (Finset.mem_insert.1 (hD₀_sub (hC₀_sub hl))).resolve_left fun heq => hw_in (heq ▸ hl)
      exact ⟨C₀, hC₀_sub_C, hC₀_der⟩

/-- Soundness of a single `setResolvent` step under any truth assignment `σ`. -/
private theorem setClauseSat_setResolvent {W : Type*} [DecidableEq W] {σ : W → Bool}
    {c₁ c₂ : SetClause W} {x : W}
    (h1 : SetClauseSat σ c₁) (h2 : SetClauseSat σ c₂) :
    SetClauseSat σ (setResolvent c₁ c₂ x) := by
  obtain ⟨l₁, hl₁, hval1⟩ := h1
  obtain ⟨l₂, hl₂, hval2⟩ := h2
  by_cases h1x : l₁ = (x, true)
  · by_cases h2x : l₂ = (x, false)
    · rw [h1x] at hval1; rw [h2x] at hval2; rw [hval1] at hval2; cases hval2
    · exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨h2x, hl₂⟩), hval2⟩
  · exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h1x, hl₁⟩), hval1⟩

/-- Helper: semantic projection of a purely negative clause under adding a sink unit clause. -/
private theorem neg_res_step_of_sink_unit {G : Digraph V} {z : V} {w_max : ℕ}
    {N : SetCNF (V × Bool)} (hN_neg : ∀ D ∈ N, IsNegSetClause D)
    (hIH : ∀ C₀ : SetClause V, IsNegSetClause C₀ → InNMProj G z N C₀ →
      ∃ C₁ ⊆ C₀, NDerivNegWidth (toSetCNF (pebFormula G z)) w_max C₁)
    (b : Bool) (h1w : 1 ≤ w_max)
    {C : SetClause V} (hC_neg : IsNegSetClause C)
    (hC_proj : InProj (insert {((z, b), false)} N) C) :
    ∃ C₁ ⊆ C, NDerivNegWidth (toSetCNF (pebFormula G z)) w_max C₁ := by
  by_cases hz : (z, false) ∈ C
  · have hmem : ({(z, false)} : SetClause V) ∈ toSetCNF (pebFormula G z) := by
      simp only [toSetCNF_eq_toFinset, pebFormula_eq_cons, List.mem_toFinset, List.mem_map,
        List.mem_cons]
      exact ⟨[(z, false)], Or.inl rfl, by ext l; simp⟩
    exact ⟨{(z, false)}, Finset.singleton_subset_iff.2 hz,
      .ax_neg hmem (fun l hl => by rw [Finset.mem_singleton.1 hl]) (by simpa using h1w)⟩
  · -- Show `InProj N C` directly! Lowering `(z, false)` and `(z, true)` to `false` satisfies
    -- `{((z, b), false)}` and preserves `SetCNFSat σ N` without affecting `C`!
    have hprojN : InProj N C := by
      intro σ hσN
      let σ' : V × Bool → Bool := fun p => if p.1 = z then false else σ p
      have hσ'_N : SetCNFSat σ' N := by
        intro D hDN
        obtain ⟨⟨⟨x, b'⟩, a⟩, hxa, hval⟩ := hσN D hDN
        have ha : a = false := hN_neg D hDN ((x, b'), a) hxa
        subst ha
        refine ⟨((x, b'), false), hxa, ?_⟩
        by_cases hxz : x = z
        · simp [σ', hxz]
        · simp [σ', hxz, hval]
      have hσ'_ins : SetCNFSat σ' (insert {((z, b), false)} N) := fun D hD =>
        (Finset.mem_insert.1 hD).elim
          (fun heq => heq ▸ ⟨((z, b), false), Finset.mem_singleton_self _, by simp [σ']⟩)
          (hσ'_N D)
      obtain ⟨l, hlC, hl_sat⟩ := hC_proj σ' hσ'_ins
      have hlf : l.2 = false := hC_neg l hlC
      have hlz : l.1 ≠ z := fun heq =>
        have hle : l = (z, false) := Prod.ext heq hlf
        hz (hle ▸ hlC)
      have hor : orCollapse σ' l.1 = orCollapse σ l.1 := by simp [orCollapse, σ', hlz]
      exact ⟨l, hlC, hor ▸ hl_sat⟩
    obtain ⟨C', hC'_sub, hC'_min⟩ := exists_inMProj_subset hprojN
    have hC'_neg : IsNegSetClause C' := fun l hl => hC_neg l (hC'_sub hl)
    have hC'_nm : InNMProj G z N C' := ⟨⟨N, le_rfl, hC'_min⟩, Or.inl hC'_neg⟩
    obtain ⟨C₁, hsub1, hd1⟩ := hIH C' hC'_neg hC'_nm
    exact ⟨C₁, hsub1.trans hC'_sub, hd1⟩

/-- **Theorem `thm:translated-refutation`** (sharpened to `s - 1`, incorporating Lemma
`lem:normal-form` via purely negative snapshots):
if `pebOr G z` has a negative Resolution refutation in clause space `s`, then `1 ≤ s` and
`pebFormula G z` has a negative Resolution refutation of negative width at most `s - 1`. -/
theorem nRefutableInNegWidth_of_nRefutableInSpace_pebOr {G : Digraph V} (hG : WellFounded G.Adj)
    {z : V} {s : ℕ} (h : NRefutableInSpace (pebOr G z) s) :
    1 ≤ s ∧ NRefutableInNegWidth (pebFormula G z) (s - 1) := by
  classical
  obtain ⟨ms, M_end, hm, hemp⟩ := h
  -- First check `1 ≤ s` (since `∅ ∈ M_end` and `M_end` was reached from `∅` in `nConfigLTS`).
  have hs1 : 1 ≤ s := by
    have hcard : M_end.card ≤ s := by
      have haux : ∀ {A B : Finset (SetClause (V × Bool))} {ms : List _},
          (nConfigLTS (toSetCNF (pebOr G z)) s).MTr A ms B → A.card ≤ s → B.card ≤ s := by
        intro A B ms htr hA
        induction htr with | refl => exact hA | stepL hst _ ih => exact ih hst.2
      exact haux hm (by simp)
    have hpos : 0 < M_end.card := Finset.card_pos.2 ⟨∅, hemp⟩
    omega
  -- Check `2 ≤ s` (actually wait: if `s = 1`, `M_end = {∅}`, how did `∅` arise? Every axiom of
  -- `pebOr G z` is nonempty, and any `infer` produces `insert res M` with `c₁, c₂ ∈ M` (`c₁ ≠ c₂`
  -- since `c₁` has a positive literal and `c₂` is purely negative!), so `M.card ≥ 2`, hence
  -- `2 ≤ s`! Let's prove `2 ≤ s` only if needed — wait, we need `1 ≤ s - 1` for `sink_unit`!).
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs_eq : s = 1 := by omega
    subst hs_eq
    have hno_emp : ∀ {A B : Finset (SetClause (V × Bool))} {ms : List _},
        (nConfigLTS (toSetCNF (pebOr G z)) 1).MTr A ms B →
        (∅ : SetClause (V × Bool)) ∉ A → (∅ : SetClause (V × Bool)) ∉ B := by
      intro A B ms htr
      induction htr with
      | refl => exact id
      | @stepL M₁ mv M₂ rest M₃ hst _ ih =>
        intro hnotA
        apply ih
        cases hst.1 with
        | @download c hc =>
          intro hm
          rcases Finset.mem_insert.1 hm with rfl | hcM
          · rw [toSetCNF_pebOr_eq] at hc
            rcases Finset.mem_insert.1 hc with h | hc'
            · simp at h
            · rcases Finset.mem_insert.1 hc' with h | hc''
              · simp at h
              · obtain ⟨w, hw0, _⟩ := pebOrBody_spec hc''
                exact Finset.notMem_empty _ hw0
          · exact hnotA hcM
        | @infer c₁ c₂ x h1 h2 hx1 hx2 hneg =>
          exfalso
          have hne : c₁ ≠ c₂ := fun heq => by
            have := hneg (x, true) (heq ▸ hx1); simp at this
          have h2le : 2 ≤ M₁.card := by
            have hsub : ({c₁, c₂} : Finset (SetClause (V × Bool))) ⊆ M₁ :=
              Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2)
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hne] at this
            exact this
          have hle1 : M₁.card ≤ (insert (setResolvent c₁ c₂ x) M₁).card :=
            Finset.card_le_card (Finset.subset_insert _ _)
          have := hst.2
          omega
        | @erase c =>
          exact fun hm => hnotA (Finset.mem_of_mem_erase hm)
    exact hno_emp hm (Finset.notMem_empty _) hemp
  -- Induct along the `nConfigLTS` run using `MTr.rec` (or reverse list) maintaining a purely
  -- negative snapshot `N` with `N.card ≤ M.card`, `ClauseRep`, and the derivation invariant!
  have hinv : ∀ {M₀ M₁ : Finset (SetClause (V × Bool))} {ms : List _},
      (nConfigLTS (toSetCNF (pebOr G z)) s).MTr M₀ ms M₁ →
      ∀ (f₀ : SetClause (V × Bool) → Option (SetClause (V × Bool))),
        let N₀ := M₀.biUnion fun c => (f₀ c).toFinset
        (∀ D ∈ N₀, IsNegSetClause D) →
        (∀ c ∈ M₀, (IsNegSetClause c ∧ f₀ c = some c) ∨
          (∃ A ∈ pebOrBody G, ∃ P, f₀ c = some P ∧ P ∈ N₀ ∧ ∃ w b,
            ((w, b), true) ∈ A ∧ ((w, b), false) ∈ P ∧
            c = setResolvent A P (w, b) ∧
            ∀ l ∈ c, l.2 = true → l = ((w, !b), true)) ∨
          (c ∈ pebOrBody G ∧ f₀ c = none)) →
        (∀ C : SetClause V, IsNegSetClause C → InNMProj G z N₀ C →
          ∃ C₁ ⊆ C, NDerivNegWidth (toSetCNF (pebFormula G z)) (s - 1) C₁) →
        ∃ (f₁ : SetClause (V × Bool) → Option (SetClause (V × Bool))),
          let N₁ := M₁.biUnion fun c => (f₁ c).toFinset
          (∀ D ∈ N₁, IsNegSetClause D) ∧
          (∀ c ∈ M₁, (IsNegSetClause c ∧ f₁ c = some c) ∨
            (∃ A ∈ pebOrBody G, ∃ P, f₁ c = some P ∧ P ∈ N₁ ∧ ∃ w b,
              ((w, b), true) ∈ A ∧ ((w, b), false) ∈ P ∧
              c = setResolvent A P (w, b) ∧
              ∀ l ∈ c, l.2 = true → l = ((w, !b), true)) ∨
            (c ∈ pebOrBody G ∧ f₁ c = none)) ∧
          (∀ C : SetClause V, IsNegSetClause C → InNMProj G z N₁ C →
            ∃ C₁ ⊆ C, NDerivNegWidth (toSetCNF (pebFormula G z)) (s - 1) C₁) := by
    intro M₀ M₁ ms htr
    induction htr with
    | refl =>
      intro f₀ N₀ hNneg hrep hder
      exact ⟨f₀, hNneg, hrep, hder⟩
    | @stepL M₁ mv M₂ rest M₃ hst _ ih =>
      intro f₀ N₀ hNneg hrep hder
      have hN₀_card : ∀ (M : Finset (SetClause (V × Bool)))
          (f : SetClause (V × Bool) → Option (SetClause (V × Bool))),
          (M.biUnion fun c => (f c).toFinset).card ≤ M.card := by
        intro M f
        refine (Finset.card_biUnion_le).trans ?_
        have hle1 : ∀ c ∈ M, (f c).toFinset.card ≤ 1 := fun c _ => by cases f c <;> simp
        exact (Finset.sum_le_sum hle1).trans (by simp)
      cases hst.1 with
      | @download c hc =>
        rw [toSetCNF_pebOr_eq] at hc
        by_cases hcM₁ : c ∈ M₁
        · rw [Finset.insert_eq_of_mem hcM₁] at ih
          exact ih f₀ hNneg hrep hder
        · rcases Finset.mem_insert.1 hc with rfl | hc'
          · -- Sink axiom `{((z, false), false)}`.
            let f₁ : SetClause (V × Bool) → Option (SetClause (V × Bool)) :=
              fun d => if d = {((z, false), false)} then some {((z, false), false)} else f₀ d
            have hN₁_eq : ((insert {((z, false), false)} M₁).biUnion fun d => (f₁ d).toFinset) =
                insert {((z, false), false)} N₀ := by
              ext D
              simp only [N₀, f₁, Finset.mem_biUnion, Finset.mem_insert, Option.mem_toFinset]
              constructor
              · rintro ⟨d, rfl | hdM, hD⟩
                · simp at hD; exact Or.inl hD.symm
                · have hne : d ≠ {((z, false), false)} := fun h => hcM₁ (h ▸ hdM)
                  exact Or.inr ⟨d, hdM, by simpa [hne] using hD⟩
              · rintro (rfl | ⟨d, hdM, hD⟩)
                · exact ⟨{((z, false), false)}, Or.inl rfl, by simp⟩
                · have hne : d ≠ {((z, false), false)} := fun h => hcM₁ (h ▸ hdM)
                  exact ⟨d, Or.inr hdM, by simp [hne, hD]⟩
            apply ih f₁
            · intro D hD; rw [hN₁_eq] at hD
              rcases Finset.mem_insert.1 hD with rfl | hD'
              · intro l hl; rw [Finset.mem_singleton.1 hl]
              · exact hNneg D hD'
            · intro d hd
              rcases Finset.mem_insert.1 hd with rfl | hdM
              · exact Or.inl ⟨fun l hl => by rw [Finset.mem_singleton.1 hl], by simp [f₁]⟩
              · have hne : d ≠ {((z, false), false)} := fun h => hcM₁ (h ▸ hdM)
                rcases hrep d hdM with ⟨hn, hf⟩ | ⟨A, hA, P, hf, hPN, w, b, hwb1, hwb2, heq, hpos⟩ |
                    ⟨hA, hf⟩
                · exact Or.inl ⟨hn, by simp [f₁, hne, hf]⟩
                · exact Or.inr (Or.inl ⟨A, hA, P, by simp [f₁, hne, hf],
                    hN₁_eq ▸ Finset.mem_insert_of_mem hPN, w, b, hwb1, hwb2, heq, hpos⟩)
                · exact Or.inr (Or.inr ⟨hA, by simp [f₁, hne, hf]⟩)
            · intro C hCneg hCnm
              rw [hN₁_eq] at hCnm
              obtain ⟨⟨Dhat, hDhat_sub, hC_proj, _⟩, _⟩ := hCnm
              have hC_proj' : InProj (insert {((z, false), false)} N₀) C :=
                fun σ hσ => hC_proj σ fun D hD => hσ D (hDhat_sub hD)
              exact neg_res_step_of_sink_unit hNneg hder false (by omega) hCneg hC_proj'
          · rcases Finset.mem_insert.1 hc' with rfl | hc_body
            · -- Sink axiom `{((z, true), false)}`.
              let f₁ : SetClause (V × Bool) → Option (SetClause (V × Bool)) :=
                fun d => if d = {((z, true), false)} then some {((z, true), false)} else f₀ d
              have hN₁_eq : ((insert {((z, true), false)} M₁).biUnion fun d => (f₁ d).toFinset) =
                  insert {((z, true), false)} N₀ := by
                ext D
                simp only [N₀, f₁, Finset.mem_biUnion, Finset.mem_insert, Option.mem_toFinset]
                constructor
                · rintro ⟨d, rfl | hdM, hD⟩
                  · simp at hD; exact Or.inl hD.symm
                  · have hne : d ≠ {((z, true), false)} := fun h => hcM₁ (h ▸ hdM)
                    exact Or.inr ⟨d, hdM, by simpa [hne] using hD⟩
                · rintro (rfl | ⟨d, hdM, hD⟩)
                  · exact ⟨{((z, true), false)}, Or.inl rfl, by simp⟩
                  · have hne : d ≠ {((z, true), false)} := fun h => hcM₁ (h ▸ hdM)
                    exact ⟨d, Or.inr hdM, by simp [hne, hD]⟩
              apply ih f₁
              · intro D hD; rw [hN₁_eq] at hD
                rcases Finset.mem_insert.1 hD with rfl | hD'
                · intro l hl; rw [Finset.mem_singleton.1 hl]
                · exact hNneg D hD'
              · intro d hd
                rcases Finset.mem_insert.1 hd with rfl | hdM
                · exact Or.inl ⟨fun l hl => by rw [Finset.mem_singleton.1 hl], by simp [f₁]⟩
                · have hne : d ≠ {((z, true), false)} := fun h => hcM₁ (h ▸ hdM)
                  rcases hrep d hdM with ⟨hn, hf⟩ |
                      ⟨A, hA, P, hf, hPN, w, b, hwb1, hwb2, heq, hpos⟩ | ⟨hA, hf⟩
                  · exact Or.inl ⟨hn, by simp [f₁, hne, hf]⟩
                  · exact Or.inr (Or.inl ⟨A, hA, P, by simp [f₁, hne, hf],
                      hN₁_eq ▸ Finset.mem_insert_of_mem hPN, w, b, hwb1, hwb2, heq, hpos⟩)
                  · exact Or.inr (Or.inr ⟨hA, by simp [f₁, hne, hf]⟩)
              · intro C hCneg hCnm
                rw [hN₁_eq] at hCnm
                obtain ⟨⟨Dhat, hDhat_sub, hC_proj, _⟩, _⟩ := hCnm
                have hC_proj' : InProj (insert {((z, true), false)} N₀) C :=
                  fun σ hσ => hC_proj σ fun D hD => hσ D (hDhat_sub hD)
                exact neg_res_step_of_sink_unit hNneg hder true (by omega) hCneg hC_proj'
            · -- Body axiom `c ∈ pebOrBody G` (2 positive literals): `f₁ c = none`, `N₁ = N₀`!
              let f₁ : SetClause (V × Bool) → Option (SetClause (V × Bool)) :=
                fun d => if d = c then none else f₀ d
              have hN₁_eq : ((insert c M₁).biUnion fun d => (f₁ d).toFinset) = N₀ := by
                ext D
                simp only [N₀, f₁, Finset.mem_biUnion, Finset.mem_insert, Option.mem_toFinset]
                constructor
                · rintro ⟨d, rfl | hdM, hD⟩
                  · simp at hD
                  · have hne : d ≠ c := fun h => hcM₁ (h ▸ hdM)
                    exact ⟨d, hdM, by simpa [hne] using hD⟩
                · rintro ⟨d, hdM, hD⟩
                  have hne : d ≠ c := fun h => hcM₁ (h ▸ hdM)
                  exact ⟨d, Or.inr hdM, by simp [hne, hD]⟩
              apply ih f₁
              · simpa [hN₁_eq] using hNneg
              · intro d hd
                rcases Finset.mem_insert.1 hd with rfl | hdM
                · exact Or.inr (Or.inr ⟨hc_body, by simp [f₁]⟩)
                · have hne : d ≠ c := fun h => hcM₁ (h ▸ hdM)
                  rcases hrep d hdM with ⟨hn, hf⟩ |
                      ⟨A, hA, P, hf, hPN, w, b, hwb1, hwb2, heq, hpos⟩ | ⟨hA, hf⟩
                  · exact Or.inl ⟨hn, by simp [f₁, hne, hf]⟩
                  · exact Or.inr (Or.inl ⟨A, hA, P, by simp [f₁, hne, hf],
                      hN₁_eq.symm ▸ hPN, w, b, hwb1, hwb2, heq, hpos⟩)
                  · exact Or.inr (Or.inr ⟨hA, by simp [f₁, hne, hf]⟩)
              · simpa [hN₁_eq] using hder
      | @erase c =>
        -- Keep the same `f₀`; `N₁ ⊆ N₀`!
        have hN₁_sub : ((M₁.erase c).biUnion fun d => (f₀ d).toFinset) ⊆ N₀ :=
          Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)
        apply ih f₀
        · exact fun D hD => hNneg D (hN₁_sub hD)
        · intro d hd
          have hdM : d ∈ M₁ := Finset.mem_of_mem_erase hd
          rcases hrep d hdM with ⟨hn, hf⟩ | ⟨A, hA, P, hf, _, w, b, hwb1, hwb2, heq, hpos⟩ |
              ⟨hA, hf⟩
          · exact Or.inl ⟨hn, hf⟩
          · refine Or.inr (Or.inl ⟨A, hA, P, hf, ?_, w, b, hwb1, hwb2, heq, hpos⟩)
            exact Finset.mem_biUnion.2 ⟨d, hd, Option.mem_toFinset.2 hf⟩
          · exact Or.inr (Or.inr ⟨hA, hf⟩)
        · intro C hCneg ⟨⟨Dhat, hDhat_sub, hmin⟩, hty⟩
          exact hder C hCneg ⟨⟨Dhat, hDhat_sub.trans hN₁_sub, hmin⟩, hty⟩
      | @infer c₁ c₂ x h1 h2 hx1 hx2 hneg2 =>
        set res := setResolvent c₁ c₂ x
        by_cases hrM₁ : res ∈ M₁
        · rw [Finset.insert_eq_of_mem hrM₁] at ih
          exact ih f₀ hNneg hrep hder
        · -- `c₂` is purely negative, so `f₀ c₂ = some c₂` and `c₂ ∈ N₀`.
          have hc₂_N₀ : c₂ ∈ N₀ := by
            rcases hrep c₂ h2 with ⟨_, hf⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _⟩ | ⟨hA, _⟩
            · exact Finset.mem_biUnion.2 ⟨c₂, h2, Option.mem_toFinset.2 hf⟩
            · -- Wait: `c₂` could have `f₀ c₂ = some P` ONLY if `c₂` has 1 positive literal,
              -- Wait: actually our `hrep` didn't forbid `IsNegSetClause c₂` in the middle branch!
              -- Even better: if `c₂` is in the middle branch, `c₂ = setResolvent A P (w, b)` STILL
              -- contains `((w, !b), true)` because `A` has both `((w, false), true)` and
              -- `((w, true), true)`! Let's check directly from `pebOrBody_spec`!
              rename_i A hA P _ _ w b hwb1 _ heq _
              exfalso
              obtain ⟨w', hw'0, hw'1, hposA, _⟩ := pebOrBody_spec hA
              have hww : w' = w := by
                rcases hposA _ hwb1 rfl with h | h
                · exact (Prod.mk.inj (Prod.mk.inj h).1).1.symm
                · exact (Prod.mk.inj (Prod.mk.inj h).1).1.symm
              subst hww
              have hmem_other : ((w', !b), true) ∈ c₂ := by
                rw [heq]
                refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨by cases b <;> simp, ?_⟩)
                cases b
                · exact hw'1
                · exact hw'0
              have := hneg2 _ hmem_other; simp at this
            · obtain ⟨w, hw0, _⟩ := pebOrBody_spec hA
              have := hneg2 _ hw0; simp at this
          -- Case split on `hrep c₁ h1`!
          rcases hrep c₁ h1 with ⟨hn1, _⟩ |
              ⟨A, hA, P, hf1, hPN₀, w, b, hwb1, hwb2, hc₁_eq, hpos1⟩ | ⟨hA, _⟩
          · -- Impossible: `c₁` has `(x, true) ∈ c₁`, so not purely negative.
            have := hn1 (x, true) hx1; simp at this
          · -- `c₁` has 1 positive literal `((w, !b), true)` (from `A ∈ pebOrBody G` and `P ∈ N₀`):
            -- so `x = (w, !b)` and `res` is PURELY NEGATIVE!
            have hx_eq : x = (w, !b) := by
              have := hpos1 (x, true) hx1 rfl
              exact (Prod.mk.inj this).1
            have hres_neg : IsNegSetClause res := by
              intro l hl
              rcases Finset.mem_union.1 hl with h | h
              · rcases Finset.mem_erase.1 h with ⟨hne, hl1⟩
                cases hb : l.2
                · rfl
                · exfalso
                  have := hpos1 l hl1 hb
                  rw [← hx_eq] at this
                  exact hne this
              · exact hneg2 l (Finset.mem_of_mem_erase h)
            let f₁ : SetClause (V × Bool) → Option (SetClause (V × Bool)) :=
              fun d => if d = res then some res else f₀ d
            have hN₁_eq : ((insert res M₁).biUnion fun d => (f₁ d).toFinset) = insert res N₀ := by
              ext D
              simp only [N₀, f₁, Finset.mem_biUnion, Finset.mem_insert, Option.mem_toFinset]
              constructor
              · rintro ⟨d, rfl | hdM, hD⟩
                · simp at hD; exact Or.inl hD.symm
                · have hne : d ≠ res := fun h => hrM₁ (h ▸ hdM)
                  exact Or.inr ⟨d, hdM, by simpa [hne] using hD⟩
              · rintro (rfl | ⟨d, hdM, hD⟩)
                · exact ⟨res, Or.inl rfl, by simp⟩
                · have hne : d ≠ res := fun h => hrM₁ (h ▸ hdM)
                  exact ⟨d, Or.inr hdM, by simp [hne, hD]⟩
            have hN₁_card : (insert res N₀).card ≤ s := by
              rw [← hN₁_eq]
              exact (hN₀_card (insert res M₁) f₁).trans hst.2
            apply ih f₁
            · intro D hD; rw [hN₁_eq] at hD
              exact (Finset.mem_insert.1 hD).elim (· ▸ hres_neg) (hNneg D)
            · intro d hd
              rcases Finset.mem_insert.1 hd with rfl | hdM
              · exact Or.inl ⟨hres_neg, by simp [f₁]⟩
              · have hne : d ≠ res := fun h => hrM₁ (h ▸ hdM)
                rcases hrep d hdM with ⟨hn, hf⟩ |
                    ⟨A', hA', P', hf, hPN', w', b', h1', h2', heq', hp'⟩ | ⟨hA', hf⟩
                · exact Or.inl ⟨hn, by simp [f₁, hne, hf]⟩
                · exact Or.inr (Or.inl ⟨A', hA', P', by simp [f₁, hne, hf],
                    hN₁_eq ▸ Finset.mem_insert_of_mem hPN', w', b', h1', h2', heq', hp'⟩)
                · exact Or.inr (Or.inr ⟨hA', by simp [f₁, hne, hf]⟩)
            · intro C hCneg hCnm
              rw [hN₁_eq] at hCnm
              -- Bound `C.card ≤ (negVars G z (insert res N₀)).card < (insert res N₀).card ≤ s`!
              have hC_card : C.card ≤ s - 1 := by
                have hlt := card_negVars_lt_card hG z (D := insert res N₀)
                  (Finset.insert_nonempty _ _)
                have hsub_v : C.image Prod.fst ⊆ negVars G z (insert res N₀) := by
                  intro u hu
                  rcases Finset.mem_image.1 hu with ⟨⟨u', a⟩, hu'C, rfl⟩
                  have ha : a = false := hCneg (u', a) hu'C
                  subst ha
                  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, C, hCnm, hu'C⟩
                have hinj_fst : Set.InjOn Prod.fst (C : Set (Literal V)) := by
                  intro l₁ hl₁ l₂ hl₂ heq
                  exact Prod.ext heq ((hCneg l₁ hl₁).trans (hCneg l₂ hl₂).symm)
                have hcard_eq : (C.image Prod.fst).card = C.card :=
                  Finset.card_image_of_injOn hinj_fst
                have hle_v := Finset.card_le_card hsub_v
                omega
              -- Show `InProj (insert A N₀) C` since `res` is entailed by `{A, P, c₂}`.
              obtain ⟨⟨Dhat, hDhat_sub, hC_proj, _⟩, _⟩ := hCnm
              have hC_proj_A : InProj (insert A N₀) C := by
                intro σ hσ
                refine hC_proj σ fun D hD => ?_
                rcases Finset.mem_insert.1 (hDhat_sub hD) with rfl | hDN₀
                · have hA_sat : SetClauseSat σ A := hσ A (Finset.mem_insert_self _ _)
                  have hP_sat : SetClauseSat σ P := hσ P (Finset.mem_insert_of_mem hPN₀)
                  have hc₂_sat : SetClauseSat σ c₂ := hσ c₂ (Finset.mem_insert_of_mem hc₂_N₀)
                  have hc₁_sat : SetClauseSat σ c₁ :=
                    hc₁_eq ▸ setClauseSat_setResolvent hA_sat hP_sat
                  exact setClauseSat_setResolvent hc₁_sat hc₂_sat
                · exact hσ D (Finset.mem_insert_of_mem hDN₀)
              exact neg_res_step_of_download_pebOr hNneg hder hA hCneg hC_card hC_proj_A
          · -- `c₁ ∈ pebOrBody G` (2 positive literals): `res` has 1 positive literal,
            -- `f₁ res = some c₂`, and `N₁ = N₀` (since `c₂ ∈ N₀` already).
            obtain ⟨w, hw0, hw1, hposA, _⟩ := pebOrBody_spec hA
            obtain ⟨b, rfl⟩ : ∃ b : Bool, x = (w, b) := by
              rcases hposA (x, true) hx1 rfl with h | h
              · exact ⟨false, (Prod.mk.inj h).1⟩
              · exact ⟨true, (Prod.mk.inj h).1⟩
            let f₁ : SetClause (V × Bool) → Option (SetClause (V × Bool)) :=
              fun d => if d = res then some c₂ else f₀ d
            have hN₁_eq : ((insert res M₁).biUnion fun d => (f₁ d).toFinset) = N₀ := by
              ext D
              simp only [N₀, f₁, Finset.mem_biUnion, Finset.mem_insert, Option.mem_toFinset]
              constructor
              · rintro ⟨d, rfl | hdM, hD⟩
                · have hDc : c₂ = D := by simpa using hD
                  subst hDc
                  simpa [N₀, Finset.mem_biUnion, Option.mem_toFinset] using hc₂_N₀
                · have hne : d ≠ res := fun h => hrM₁ (h ▸ hdM)
                  exact ⟨d, hdM, by simpa [hne] using hD⟩
              · rintro ⟨d, hdM, hD⟩
                have hne : d ≠ res := fun h => hrM₁ (h ▸ hdM)
                exact ⟨d, Or.inr hdM, by simp [hne, hD]⟩
            apply ih f₁
            · simpa [hN₁_eq] using hNneg
            · intro d hd
              rcases Finset.mem_insert.1 hd with rfl | hdM
              · refine Or.inr (Or.inl ⟨c₁, hA, c₂, by simp [f₁], hN₁_eq.symm ▸ hc₂_N₀, w, b,
                  hx1, hx2, rfl, fun l hl ht => ?_⟩)
                rcases Finset.mem_union.1 hl with h | h
                · rcases Finset.mem_erase.1 h with ⟨hne, hlA⟩
                  rcases hposA l hlA ht with rfl | rfl
                  · cases b with
                    | false => exact (hne rfl).elim
                    | true => rfl
                  · cases b with
                    | false => rfl
                    | true => exact (hne rfl).elim
                · have := hneg2 l (Finset.mem_of_mem_erase h); rw [ht] at this; cases this
              · have hne : d ≠ res := fun h => hrM₁ (h ▸ hdM)
                rcases hrep d hdM with ⟨hn, hf⟩ |
                    ⟨A', hA', P', hf, hPN', w', b', h1', h2', heq', hp'⟩ | ⟨hA', hf⟩
                · exact Or.inl ⟨hn, by simp [f₁, hne, hf]⟩
                · exact Or.inr (Or.inl ⟨A', hA', P', by simp [f₁, hne, hf],
                    hN₁_eq.symm ▸ hPN', w', b', h1', h2', heq', hp'⟩)
                · exact Or.inr (Or.inr ⟨hA', by simp [f₁, hne, hf]⟩)
            · simpa [hN₁_eq] using hder
  obtain ⟨f_end, _, hrep_end, hder_end⟩ := hinv hm (fun _ => none)
    (fun _ h => absurd h (by simp))
    (fun _ h => absurd h (Finset.notMem_empty _))
    (fun C hCneg ⟨⟨Dhat, hDhat_sub, hC_proj, _⟩, _⟩ => by
      exfalso
      have hD_emp : Dhat = ∅ := Finset.subset_empty.1 (by simpa using hDhat_sub)
      subst hD_emp
      obtain ⟨l, hlC, hl_sat⟩ :=
        hC_proj (fun _ => true) (fun _ h => absurd h (Finset.notMem_empty _))
      have hlf := hCneg l hlC
      simp [orCollapse, hlf] at hl_sat)
  -- Since `∅ ∈ M_end` and `IsNegSetClause ∅`, we have `∅ ∈ N_end`, so `InNMProj G z N_end ∅`!
  have hemp_N : (∅ : SetClause (V × Bool)) ∈ M_end.biUnion fun c => (f_end c).toFinset := by
    rcases hrep_end ∅ hemp with ⟨_, hf⟩ | ⟨A, hA, _, _, _, w, b, hwb1, _, heq, _⟩ | ⟨hA, _⟩
    · exact Finset.mem_biUnion.2 ⟨∅, hemp, Option.mem_toFinset.2 hf⟩
    · exfalso
      obtain ⟨w', hw'0, hw'1, hposA, _⟩ := pebOrBody_spec hA
      have hww : w' = w := by
        rcases hposA _ hwb1 rfl with h | h
        · exact (Prod.mk.inj (Prod.mk.inj h).1).1.symm
        · exact (Prod.mk.inj (Prod.mk.inj h).1).1.symm
      subst hww
      have hmem : ((w', !b), true) ∈ (∅ : SetClause (V × Bool)) := by
        rw [heq]; refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨by cases b <;> simp, ?_⟩)
        cases b
        · exact hw'1
        · exact hw'0
      exact Finset.notMem_empty _ hmem
    · exfalso
      obtain ⟨w, hw0, _⟩ := pebOrBody_spec hA
      exact Finset.notMem_empty _ hw0
  have hnm_emp : InNMProj G z (M_end.biUnion fun c => (f_end c).toFinset) ∅ :=
    ⟨⟨{∅}, Finset.singleton_subset_iff.2 hemp_N,
      fun σ hσ => by
        obtain ⟨l, hl, _⟩ := hσ ∅ (Finset.mem_singleton_self _)
        exact (Finset.notMem_empty l hl).elim,
      fun C' hss => (Finset.not_ssubset_empty C' hss).elim⟩,
      Or.inl fun _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨C₁, hsub1, hd1⟩ := hder_end ∅ (fun _ h => absurd h (Finset.notMem_empty _)) hnm_emp
  have hC₁ : C₁ = ∅ := Finset.subset_empty.1 hsub1
  exact ⟨hs1, by change NDerivNegWidth _ _ _; rw [← hC₁]; exact hd1⟩

/-- **Theorem L1782 (`newversion-3.tex:1782-1784`)**: for every finite acyclic digraph `G` with sink
`z`, `Black(G, z) ≤ N-CS(Peb_G[∨])`. -/
theorem blackPebblingPrice_le_nClauseSpace_pebOr {G : Digraph V} (hG : WellFounded G.Adj) (z : V) :
    blackPebblingPrice G z ≤ nClauseSpace (pebOr G z) := by
  refine le_nClauseSpace ⟨_, nRefutableInSpace_pebOr_le hG z⟩ fun s hs => ?_
  obtain ⟨hs1, hnw⟩ := nRefutableInNegWidth_of_nRefutableInSpace_pebOr hG hs
  have hbp := blackPebblable_of_nRefutableInNegWidth hnw
  have hle := blackPebblingPrice_le hbp
  omega

end TranslationAndLowerBound

end Papers.arxiv_2608_06443
