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

/-!
# Negative Resolution Clause-Space Upper Bounds for Lifted Pebbling Formulas

This module establishes the negative Resolution clause-space upper bounds of Section 5.1:
- **Repaired Lemma 4 (L1358) & Theorem `thm:upper-peb-nres-space` Part 1**
  (`semiRootedNRefutableInSpace_pebOr_le`, `rootedNRefutableInSpace_pebOr_le`,
  `nClauseSpace_pebOr_le`): for every finite acyclic digraph `G` with sink `z`,
  `N-CS(Peb_G[∨]) ≤ 2 * Blue(G, z) + 2` (and rooted space `≤ 2 * Blue(G, z) + 4`), repairing the
  refuted literal `Blue(G_{B,t}) + 4` rooted bound of Lemma 4 (see `NegativeResolutionP4.lean`).
- **Lemma L1391 & Theorem `thm:upper-peb-nres-space` Part 2**
  (`nRefutable_restrict_pebXorBody_of_rbWins`, `nClauseSpace_pebXor_le`): for every finite acyclic
  digraph `G` with sink `z`,
  `N-CS(Peb_G[⊕]) ≤ 2 * Rev(G, z) + 4` (literally `≤ 2 * Rev(G, z) + 2`).

## Main definitions

* `Papers.arxiv_2608_06443.pebOrBody`, `Papers.arxiv_2608_06443.pebXorBody`: the non-sink
  lifted clauses of `pebOr G` and `pebXor G`.

## Main results

* `Papers.arxiv_2608_06443.semiRootedNRefutableInSpace_pebOr_le`: semi-rooted negative
  Resolution space `≤ 2 * Blue(G_{B,t}) + 2`.
* `Papers.arxiv_2608_06443.rootedNRefutableInSpace_pebOr_le`: rooted negative Resolution space
  `≤ 2 * Blue(G_{B,t}) + 4`.
* `Papers.arxiv_2608_06443.nClauseSpace_pebOr_le`: `N-CS(Peb_G[∨]) ≤ 2 * Blue(G, z) + 2`.
* `Papers.arxiv_2608_06443.nClauseSpace_pebXor_le`: Theorem `thm:upper-peb-nres-space` Part 2,
  `N-CS(Peb_G[⊕]) ≤ 2 * Rev(G, z) + 4`.
-/

public section

namespace Papers.arxiv_2608_06443

open Cslib.Pebbling Cslib.Logic.PL

section Helpers

variable {V : Type*} [DecidableEq V]

/-- Non-sink clauses of `pebOr G z` as a `SetCNF`. -/
@[expose] noncomputable def pebOrBody [Fintype V] (G : Digraph V) : SetCNF (V × Bool) :=
  toSetCNF (((Finset.univ : Finset V).toList.map (pebClause G)).flatMap liftOrClause)

/-- FlatMap characterization of `pebOrBody`. -/
theorem pebOrBody_eq_flatMap [Fintype V] (G : Digraph V) :
    pebOrBody G =
      toSetCNF (((Finset.univ : Finset V).toList.map (pebClause G)).flatMap liftOrClause) := rfl

/-- Non-sink clauses of `pebXor G z` as a `SetCNF`. -/
@[expose] noncomputable def pebXorBody [Fintype V] (G : Digraph V) : SetCNF (V × Bool) :=
  toSetCNF (((Finset.univ : Finset V).toList.map (pebClause G)).flatMap liftXorClause)

/-- `toSetCNF (pebOr G z)` decomposes as the two sink unit clauses plus `pebOrBody G`. -/
theorem toSetCNF_pebOr_eq [Fintype V] (G : Digraph V) (z : V) :
    toSetCNF (pebOr G z) =
      insert {((z, false), false)} (insert {((z, true), false)} (pebOrBody G)) := by
  ext c
  simp only [toSetCNF_eq_toFinset, pebOr_eq_liftOrCNF, pebFormula_eq_cons, pebOrBody,
    liftOrCNF_eq_flatMap, List.flatMap_cons,
    List.mem_toFinset, List.mem_map, List.mem_append, Finset.mem_insert]
  constructor
  · rintro ⟨d, hd | hd, rfl⟩
    · simp only [liftOrClause_nil, liftOrClause_cons_false, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact Or.inl (by ext x; simp)
      · exact Or.inr (Or.inl (by ext x; simp))
    · exact Or.inr (Or.inr ⟨d, hd, rfl⟩)
  · rintro (rfl | rfl | ⟨d, hd, rfl⟩)
    · refine ⟨[((z, false), false)], Or.inl (by simp [liftOrClause_nil,
      liftOrClause_cons_false]), by ext x; simp⟩
    · refine ⟨[((z, true), false)], Or.inl (by simp [liftOrClause_nil,
      liftOrClause_cons_false]), by ext x; simp⟩
    · exact ⟨d, Or.inr hd, rfl⟩
/-- `toSetCNF (pebXor G z)` decomposes as the two sink XOR clauses plus `pebXorBody G`. -/
theorem toSetCNF_pebXor_eq [Fintype V] (G : Digraph V) (z : V) :
    toSetCNF (pebXor G z) =
      insert {((z, false), true), ((z, true), false)}
        (insert {((z, false), false), ((z, true), true)} (pebXorBody G)) := by
  ext c
  simp only [toSetCNF_eq_toFinset, pebXor_eq_liftXorCNF, pebFormula_eq_cons, pebXorBody,
    liftXorCNF_eq_flatMap, List.flatMap_cons,
    List.mem_toFinset, List.mem_map, List.mem_append, Finset.mem_insert]
  constructor
  · rintro ⟨d, hd | hd, rfl⟩
    · simp only [liftXorClause_nil, liftXorClause_cons_false,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact Or.inl (by ext x; simp)
      · exact Or.inr (Or.inl (by ext x; simp))
    · exact Or.inr (Or.inr ⟨d, hd, rfl⟩)
  · rintro (rfl | rfl | ⟨d, hd, rfl⟩)
    · refine ⟨[((z, false), true), ((z, true), false)], Or.inl (by simp [liftXorClause_nil,
      liftXorClause_cons_false]),
        by ext x; simp⟩
    · refine ⟨[((z, false), false), ((z, true), true)], Or.inl (by simp [liftXorClause_nil,
      liftXorClause_cons_false]),
        by ext x; simp⟩
    · exact ⟨d, Or.inr hd, rfl⟩
/-- Composing two partial-assignment restrictions with disjoint supports. -/
private theorem restrictSetCNF_compose {W : Type*} [DecidableEq W]
    (ρ₁ ρ₂ : W → Option Bool) (hdisj : ∀ x, ρ₁ x ≠ none → ρ₂ x = none) (Φ : SetCNF W) :
    restrictSetCNF ρ₂ (restrictSetCNF ρ₁ Φ) =
      restrictSetCNF (fun x => match ρ₁ x with | some b => some b | none => ρ₂ x) Φ := by
  classical
  let ρ₁₂ : W → Option Bool := fun x => match ρ₁ x with | some b => some b | none => ρ₂ x
  have hcl : ∀ c : SetClause W,
      restrictSetClause ρ₂ (restrictSetClause ρ₁ c) = restrictSetClause ρ₁₂ c := by
    intro c
    ext ⟨x, b⟩
    simp only [restrictSetClause_eq_filter, Finset.mem_filter, ρ₁₂]
    cases h1 : ρ₁ x with
    | none => simp
    | some a =>
      have h2 := hdisj x (by simp [h1])
      simp [h2]
  ext d
  simp only [restrictSetCNF_eq_image, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨c₁, ⟨⟨A, ⟨hAΦ, hAsat1⟩, rfl⟩, hAsat2⟩, rfl⟩
    refine ⟨A, ⟨hAΦ, ?_⟩, (hcl A).symm⟩
    rintro ⟨⟨x, b⟩, hxb, hρ⟩
    dsimp only [ρ₁₂] at hρ
    cases h1 : ρ₁ x with
    | some a =>
      rw [h1] at hρ
      exact hAsat1 ⟨(x, b), hxb, h1.trans hρ⟩
    | none =>
      rw [h1] at hρ
      refine hAsat2 ⟨(x, b), Finset.mem_filter.2 ⟨hxb, by simp [h1]⟩, hρ⟩
  · rintro ⟨A, ⟨hAΦ, hAsat12⟩, rfl⟩
    refine ⟨restrictSetClause ρ₁ A, ⟨⟨A, ⟨hAΦ, ?_⟩, rfl⟩, ?_⟩, hcl A⟩
    · rintro ⟨⟨x, b⟩, hxb, h1⟩
      exact hAsat12 ⟨(x, b), hxb, by simp [h1]⟩
    · rintro ⟨⟨x, b⟩, hxb, h2⟩
      obtain ⟨hxbA, _⟩ := Finset.mem_filter.1 hxb
      have h1 : ρ₁ x = none := by
        by_contra hne
        have := hdisj x hne
        rw [this] at h2; cases h2
      exact hAsat12 ⟨(x, b), hxbA, by simp [h1, h2]⟩

/-- Converting any `nConfigLTS Φ s` refutation from `∅` (with `2 ≤ s`) to a `LazyNRun`, handling
the case `∅ ∈ Φ` directly in one download step. -/
private theorem exists_lazyNRun_of_mTr_empty {W : Type*} [DecidableEq W]
    {Φ : SetCNF W} {s : ℕ} (hs : 2 ≤ s) {M_end : Finset (SetClause W)}
    {ms : List (SetConfigMove W)} (h : (nConfigLTS Φ s).MTr ∅ ms M_end)
    (hend : (∅ : SetClause W) ∈ M_end) :
    ∃ M', LazyNRun Φ s ∅ M' ∧ (∅ : SetClause W) ∈ M' := by
  by_cases hnil : (∅ : SetClause W) ∈ Φ
  · exact ⟨{∅}, .download hnil (by simpa using hs) .refl, Finset.mem_singleton_self _⟩
  · exact exists_lazyNRun_of_mTr hnil ms.length le_rfl (by simp) h hend

/-- Lifting an arbitrary `nConfigLTS` run under `x ↦ some true` (`K = ∅`, zero extra space). -/
private theorem lift_nConfigLTS_true {W : Type*} [DecidableEq W]
    {Φ : SetCNF W} {x : W} {s : ℕ}
    {M₀ M_end : Finset (SetClause W)} {ms : List (SetConfigMove W)}
    (h : (nConfigLTS (restrictSetCNF (fun y => if y = x then some true else none) Φ) s).MTr
      M₀ ms M_end) :
    ∀ (L₀ : Finset (SetClause W)),
      M₀.card ≤ s → L₀.card ≤ M₀.card →
      (∀ c ∈ M₀, ∃ c' ∈ L₀, c' = c ∨ c' = insert (x, false) c) →
      ∃ (ms' : List (SetConfigMove W)) (L_end : Finset (SetClause W)),
        (nConfigLTS Φ s).MTr L₀ ms' L_end ∧
        ∀ c ∈ M_end, ∃ c' ∈ L_end, c' = c ∨ c' = insert (x, false) c := by
  classical
  let ρ : W → Option Bool := fun y => if y = x then some true else none
  induction h with
  | refl => intro L₀ _ _ hcov; exact ⟨[], L₀, .refl, hcov⟩
  | @stepL M₁ mv M₂ rest M₃ hstep _ ih =>
    intro L₀ hM₁le hcard0 hcov
    cases hstep.1 with
    | @download c hc =>
      simp only [restrictSetCNF_eq_image, Finset.mem_image, Finset.mem_filter] at hc
      obtain ⟨A, ⟨hAΦ, hAsat⟩, rfl⟩ := hc
      have hAeq : A = restrictSetClause ρ A ∨ A = insert (x, false) (restrictSetClause ρ A) := by
        by_cases hxA : (x, false) ∈ A
        · right; ext ⟨u, b⟩
          simp only [Finset.mem_insert, restrictSetClause_eq_filter, Finset.mem_filter,
            Prod.mk.injEq, ρ]
          constructor
          · intro hu
            by_cases hux : u = x
            · subst hux
              cases b
              · exact Or.inl ⟨rfl, rfl⟩
              · exfalso; exact hAsat ⟨(u, true), hu, by simp⟩
            · exact Or.inr ⟨hu, by simp [hux]⟩
          · rintro (⟨rfl, rfl⟩ | ⟨hu, _⟩)
            · exact hxA
            · exact hu
        · left; ext ⟨u, b⟩
          simp only [restrictSetClause_eq_filter, Finset.mem_filter, ρ]
          constructor
          · intro hu; refine ⟨hu, ?_⟩
            by_cases hux : u = x
            · subst hux; cases b
              · exact (hxA hu).elim
              · simp
            · simp [hux]
          · exact And.left
      by_cases hcM₁ : restrictSetClause ρ A ∈ M₁
      · rw [Finset.insert_eq_of_mem hcM₁] at ih
        exact ih L₀ hM₁le hcard0 hcov
      · have hcardL : (insert A L₀).card ≤ (insert (restrictSetClause ρ A) M₁).card := by
          rw [Finset.card_insert_of_notMem hcM₁]
          exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard0 1)
        obtain ⟨ms', L_end, hm', hcov'⟩ := ih (insert A L₀) hstep.2 hcardL
          (fun d hd => (Finset.mem_insert.1 hd).elim
            (fun he => ⟨A, Finset.mem_insert_self _ _, he ▸ hAeq⟩)
            (fun hm => let ⟨d', hd', heq⟩ := hcov d hm; ⟨d', Finset.mem_insert_of_mem hd', heq⟩))
        exact ⟨.download A :: ms', L_end,
          .stepL ⟨.download hAΦ, hcardL.trans hstep.2⟩ hm', hcov'⟩
    | @infer c₁ c₂ v h1 h2 hv1 hv2 hneg =>
      obtain ⟨c₁', hc₁', heq1⟩ := hcov c₁ h1
      obtain ⟨c₂', hc₂', heq2⟩ := hcov c₂ h2
      have hv1' : (v, true) ∈ c₁' :=
        heq1.elim (· ▸ hv1) (fun h => h ▸ Finset.mem_insert_of_mem hv1)
      have hv2' : (v, false) ∈ c₂' :=
        heq2.elim (· ▸ hv2) (fun h => h ▸ Finset.mem_insert_of_mem hv2)
      have hneg' : IsNegSetClause c₂' := by
        rcases heq2 with rfl | rfl
        · exact hneg
        · intro l hl
          rcases Finset.mem_insert.1 hl with rfl | hl'
          · rfl
          · exact hneg l hl'
      have hres_eq : setResolvent c₁' c₂' v = setResolvent c₁ c₂ v ∨
          setResolvent c₁' c₂' v = insert (x, false) (setResolvent c₁ c₂ v) := by
        have hsub1 : c₁ ⊆ c₁' := heq1.elim (fun h => h ▸ subset_rfl)
          (fun h => h ▸ Finset.subset_insert _ _)
        have hsub2 : c₂ ⊆ c₂' := heq2.elim (fun h => h ▸ subset_rfl)
          (fun h => h ▸ Finset.subset_insert _ _)
        have hiff : ∀ l, l ≠ (x, false) →
            (l ∈ setResolvent c₁' c₂' v ↔ l ∈ setResolvent c₁ c₂ v) := by
          intro l hl
          have h1iff : l ∈ c₁' ↔ l ∈ c₁ :=
            heq1.elim (fun h => by rw [h]) (fun h => by rw [h, Finset.mem_insert]; simp [hl])
          have h2iff : l ∈ c₂' ↔ l ∈ c₂ :=
            heq2.elim (fun h => by rw [h]) (fun h => by rw [h, Finset.mem_insert]; simp [hl])
          simp only [setResolvent_eq_union, Finset.mem_union, Finset.mem_erase, h1iff, h2iff]
        by_cases hmem : (x, false) ∈ setResolvent c₁' c₂' v
        · right; ext l
          by_cases hl : l = (x, false)
          · subst hl; simp [hmem]
          · simp [Finset.mem_insert, hl, hiff l hl]
        · left; ext l
          by_cases hl : l = (x, false)
          · subst hl
            refine iff_of_false hmem fun hm => hmem ?_
            simp only [setResolvent_eq_union, Finset.mem_union, Finset.mem_erase] at hm ⊢
            exact hm.imp (fun h => ⟨h.1, hsub1 h.2⟩) (fun h => ⟨h.1, hsub2 h.2⟩)
          · exact hiff l hl
      by_cases hrM₁ : setResolvent c₁ c₂ v ∈ M₁
      · rw [Finset.insert_eq_of_mem hrM₁] at ih
        exact ih L₀ hM₁le hcard0 hcov
      · have hcardL : (insert (setResolvent c₁' c₂' v) L₀).card ≤
            (insert (setResolvent c₁ c₂ v) M₁).card := by
          rw [Finset.card_insert_of_notMem hrM₁]
          exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard0 1)
        obtain ⟨ms', L_end, hm', hcov'⟩ := ih (insert (setResolvent c₁' c₂' v) L₀) hstep.2 hcardL
          (fun d hd => (Finset.mem_insert.1 hd).elim
            (fun he => ⟨setResolvent c₁' c₂' v, Finset.mem_insert_self _ _, he ▸ hres_eq⟩)
            (fun hm => let ⟨d', hd', heq⟩ := hcov d hm; ⟨d', Finset.mem_insert_of_mem hd', heq⟩))
        exact ⟨.infer c₁' c₂' v :: ms', L_end,
          .stepL ⟨.infer v hc₁' hc₂' hv1' hv2' hneg', hcardL.trans hstep.2⟩ hm', hcov'⟩
    | @erase c =>
      let pick : SetClause W → SetClause W := fun d =>
        if hd : d ∈ M₁.erase c then (hcov d (Finset.mem_of_mem_erase hd)).choose else ∅
      let L₁ := (M₁.erase c).image pick
      have hL₁_sub : L₁ ⊆ L₀ := by
        intro a ha
        rcases Finset.mem_image.1 ha with ⟨d, hd, rfl⟩
        simp only [pick, hd, ↓reduceDIte]
        exact (hcov d (Finset.mem_of_mem_erase hd)).choose_spec.1
      have hL₁_card : L₁.card ≤ (M₁.erase c).card := Finset.card_image_le
      have hL₁_cov : ∀ d ∈ M₁.erase c, ∃ d' ∈ L₁, d' = d ∨ d' = insert (x, false) d := fun d hd =>
        ⟨pick d, Finset.mem_image_of_mem pick hd, by
          simp only [pick, hd, ↓reduceDIte]
          exact (hcov d (Finset.mem_of_mem_erase hd)).choose_spec.2⟩
      obtain ⟨ms_er, hm_er⟩ :=
        exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := s) hL₁_sub (hcard0.trans hM₁le)
      obtain ⟨ms', L_end, hm', hcov'⟩ := ih L₁ hstep.2 hL₁_card hL₁_cov
      exact ⟨ms_er ++ ms', L_end, Cslib.LTS.MTr.comp _ hm_er hm', hcov'⟩

/-- Helper: end-cardinality bound for an `nConfigLTS` multi-step transition. -/
private theorem nConfigLTS_mTr_card_le {W : Type*} [DecidableEq W] {Φ : SetCNF W} {s : ℕ}
    {A B : Finset (SetClause W)} {ms : List (SetConfigMove W)}
    (h : (nConfigLTS Φ s).MTr A ms B) (hA : A.card ≤ s) : B.card ≤ s := by
  induction h with
  | refl => exact hA
  | stepL hstep _ ih => exact ih hstep.2

end Helpers

section PebOrUpperBound

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Partial assignment setting one twin of each `u ∈ B` to `true` and leaving all other vertices
unassigned. -/
def OrBlueAssign (B : Finset V) (ρ : V × Bool → Option Bool) : Prop :=
  (∀ u ∈ B, ∃ b : Bool, ρ (u, b) = some true ∧ ρ (u, !b) = none) ∧
  (∀ u, u ∉ B → ρ (u, false) = none ∧ ρ (u, true) = none)

/-- Lifting an axiom of `pebClause G t` when all predecessors of `t` are satisfied by `ρ`:
`{((t, false), true), ((t, true), true)}` lies in `restrictSetCNF ρ (pebOrBody G)`. -/
private theorem mem_restrict_pebOrBody_of_preds {G : Digraph V} {B : Finset V} {t : V}
    (htB : t ∉ B) (hpred : ∀ u, G.Adj u t → u ∈ B) {ρ : V × Bool → Option Bool}
    (hρ : OrBlueAssign B ρ) :
    {((t, false), true), ((t, true), true)} ∈ restrictSetCNF ρ (pebOrBody G) := by
  classical
  -- Build a specific lifted clause of `pebClause G t` picking, for each predecessor `u`, the twin
  -- `b_u` with `ρ (u, b_u) = some true` (so `((u, b_u), false)` is falsified by `ρ` and drops!).
  have hbuild : ∀ (l : List V), (∀ u ∈ l, u ∈ B) →
      ∃ c ∈ liftOrClause (l.map (fun u => (u, false)) ++ [(t, true)]),
        ¬ SetClauseSatisfiedBy ρ c.toFinset ∧
        restrictSetClause ρ c.toFinset = {((t, false), true), ((t, true), true)} := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨[((t, false), true), ((t, true), true)], by simp [liftOrClause_nil,
        liftOrClause_cons_true], ?_, ?_⟩
      · rintro ⟨⟨w, b⟩, hmem, hval⟩
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
        · rw [(hρ.2 t htB).1] at hval; cases hval
        · rw [(hρ.2 t htB).2] at hval; cases hval
      · ext l
        simp only [restrictSetClause_eq_filter, Finset.mem_filter, List.mem_toFinset, List.mem_cons,
          List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.left
        · intro h; refine ⟨h, ?_⟩
          rcases h with rfl | rfl
          · simp [(hρ.2 t htB).1]
          · simp [(hρ.2 t htB).2]
    | cons u rest ih =>
      obtain ⟨c, hc, hnsat, hres⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
      obtain ⟨b, hb_true, _⟩ := hρ.1 u (hl u List.mem_cons_self)
      refine ⟨((u, b), false) :: c, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.cons_append,
        liftOrClause_cons_false, List.mem_append, List.mem_map]
        cases b
        · exact Or.inl ⟨c, hc, rfl⟩
        · exact Or.inr ⟨c, hc, rfl⟩
      · rintro ⟨lit, hlit, hval⟩
        simp only [List.toFinset_cons, Finset.mem_insert] at hlit
        rcases hlit with rfl | hlit'
        · rw [hb_true] at hval; cases hval
        · exact hnsat ⟨lit, hlit', hval⟩
      · ext lit
        simp only [restrictSetClause_eq_filter, Finset.mem_filter, List.toFinset_cons]
        constructor
        · rintro ⟨hlit, hneq⟩
          rcases Finset.mem_insert.1 hlit with rfl | hlit'
          · simp [hb_true] at hneq
          · rw [← hres]; exact Finset.mem_filter.2 ⟨hlit', hneq⟩
        · intro h
          rw [← hres] at h
          have hm := Finset.mem_filter.1 h
          exact ⟨Finset.mem_insert_of_mem hm.1, hm.2⟩
  obtain ⟨c, hc, hnsat, hres⟩ := hbuild (predList G t) fun u hu => hpred u ((mem_predList G).1 hu)
  have hc_body : c.toFinset ∈ pebOrBody G := by
    simp only [pebOrBody, toSetCNF_eq_toFinset, List.mem_toFinset, List.mem_map, List.mem_flatMap]
    exact ⟨c, ⟨pebClause G t, ⟨t, Finset.mem_toList.2 (Finset.mem_univ t), rfl⟩, hc⟩, rfl⟩
  simp only [restrictSetCNF_eq_image, Finset.mem_image, Finset.mem_filter]
  exact ⟨c.toFinset, ⟨hc_body, hnsat⟩, hres⟩

/-- **Repaired Lemma 4 (semi-rooted bound)**: starting from the sink unit pair
`{{¬t_false}, {¬t_true}}`, `restrictSetCNF ρ (pebOrBody G)` can be refuted in negative Resolution
within clause space `2 * bluePriceFrom G B t + 2`. -/
theorem semiRootedNRefutableInSpace_pebOr_le {G : Digraph V} (hG : WellFounded G.Adj) :
    ∀ (k : ℕ) (t : V) (B : Finset V) (ρ : V × Bool → Option Bool),
      t ∉ B → bluePriceFrom G B t ≤ k → OrBlueAssign B ρ →
      ∃ (ms : List (SetConfigMove (V × Bool))) (M : Finset (SetClause (V × Bool))),
        (nConfigLTS (restrictSetCNF ρ (pebOrBody G)) (2 * k + 2)).MTr
          {{((t, false), false)}, {((t, true), false)}} ms M ∧
        (∅ : SetClause (V × Bool)) ∈ M := by
  intro k
  induction k with
  | zero =>
    intro t B ρ _ hle _
    have := one_le_bluePriceFrom hG B t
    omega
  | succ k ihk =>
    intro t
    induction t using hG.transGen.induction with
    | _ t iht =>
      intro B ρ htB hle hρ
      set rt0 : SetClause (V × Bool) := {((t, false), false)}
      set rt1 : SetClause (V × Bool) := {((t, true), false)}
      set M0 : Finset (SetClause (V × Bool)) := {rt0, rt1}
      by_cases h1 : bluePriceFrom G B t ≤ 1
      · -- Base case: all predecessors of `t` are in `B`, so `{t_false, t_true}` is an axiom!
        have hpred : ∀ u, G.Adj u t → u ∈ B := by
          obtain ⟨_, hw⟩ := blueWins_bluePriceFrom_sub_one htB (exists_blueWins hG B t).choose_spec
          have h0 : bluePriceFrom G B t - 1 = 0 := by omega
          rw [h0] at hw
          cases hw with
          | win hr hpr =>
            rw [Finset.mem_singleton.1 hr] at hpr
            exact hpr
        have hax := mem_restrict_pebOrBody_of_preds htB hpred hρ
        set ax : SetClause (V × Bool) := {((t, false), true), ((t, true), true)}
        set pos1 : SetClause (V × Bool) := {((t, true), true)}
        have hres1 : setResolvent ax rt0 (t, false) = pos1 := by
          ext ⟨⟨w, a⟩, b⟩
          simp only [setResolvent_eq_union, ax, rt0, pos1, Finset.mem_union, Finset.mem_erase,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro (⟨hne, ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩⟩ | ⟨hne, ⟨⟨rfl, rfl⟩, rfl⟩⟩)
            · exact (hne rfl).elim
            · exact ⟨⟨rfl, rfl⟩, rfl⟩
            · exact (hne rfl).elim
          · rintro ⟨⟨rfl, rfl⟩, rfl⟩
            left; exact ⟨by simp, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩⟩
        have hres2 : setResolvent pos1 rt1 (t, true) = ∅ := by
          ext l; simp [setResolvent_eq_union, pos1, rt1]
        have hM0_card : M0.card ≤ 2 := Finset.card_le_two
        have hM1_3 : (insert ax M0).card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
        have hM1_card : (insert ax M0).card ≤ 2 * (k + 1) + 2 := by omega
        have hM2_card : (insert pos1 (insert ax M0)).card ≤ 2 * (k + 1) + 2 :=
          (Finset.card_insert_le _ _).trans (by omega)
        have hsub_er : ({pos1, rt1} : Finset (SetClause (V × Bool))) ⊆
            insert pos1 (insert ax M0) := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.1 hx']
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        obtain ⟨ms_er, hms_er⟩ := exists_nConfigLTS_erase_to_subset
          (Φ := restrictSetCNF ρ (pebOrBody G)) (s := 2 * (k + 1) + 2) hsub_er hM2_card
        have hM3_card : (insert (∅ : SetClause (V × Bool))
            ({pos1, rt1} : Finset (SetClause (V × Bool)))).card ≤ 2 * (k + 1) + 2 := by
          have h1 := Finset.card_insert_le (∅ : SetClause (V × Bool))
            ({pos1, rt1} : Finset (SetClause (V × Bool)))
          have h2 : ({pos1, rt1} : Finset (SetClause (V × Bool))).card ≤ 2 := Finset.card_le_two
          omega
        refine ⟨.download ax :: .infer ax rt0 (t, false) :: (ms_er ++ [.infer pos1 rt1 (t, true)]),
          insert ∅ {pos1, rt1}, ?_, Finset.mem_insert_self _ _⟩
        refine .stepL ⟨.download hax, hM1_card⟩ ?_
        refine .stepL ⟨hres1 ▸ NConfigStep.infer (t, false) (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _)
          (fun l hl => by rw [Finset.mem_singleton.1 hl]), hM2_card⟩ ?_
        exact Cslib.LTS.MTr.comp _ hms_er (.stepL ⟨hres2 ▸ NConfigStep.infer (t, true)
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
          (fun l hl => by rw [Finset.mem_singleton.1 hl]), hM3_card⟩ .refl)
      · -- Inductive step: pick strict ancestor `v ∉ B` with `Blue(B ∪ {v}, t) ≤ k` and
        -- `Blue(B, v) ≤ k + 1`.
        obtain ⟨v, hvB, hvt, hv_anc, hlt_v, hle_v⟩ :=
          exists_bluePriceFrom_insert_lt hG B t (by omega)
        have htv : t ∉ insert v B := fun hm => (Finset.mem_insert.1 hm).elim hvt.symm htB
        have hstep_b : ∀ (b : Bool),
            ∃ (ms : List (SetConfigMove (V × Bool))) (L : Finset (SetClause (V × Bool))),
              (nConfigLTS (restrictSetCNF ρ (pebOrBody G)) (2 * k + 2)).MTr M0 ms L ∧
              ((∅ : SetClause (V × Bool)) ∈ L ∨ {((v, b), false)} ∈ L) := by
          intro b
          let ρ_vb : V × Bool → Option Bool := fun x => if x = (v, b) then some true else none
          let ρ' : V × Bool → Option Bool := fun x =>
            match ρ x with | some a => some a | none => ρ_vb x
          have hdisj : ∀ x, ρ x ≠ none → ρ_vb x = none := by
            intro ⟨u, c⟩ hne
            have huv : u ≠ v := fun heq => by
              subst heq
              cases c
              · exact hne (hρ.2 u hvB).1
              · exact hne (hρ.2 u hvB).2
            simp [ρ_vb, huv]
          have hρ' : OrBlueAssign (insert v B) ρ' := by
            constructor
            · intro u hu
              rcases Finset.mem_insert.1 hu with huv | huB
              · subst huv
                refine ⟨b, ?_, ?_⟩
                · have hnone : ρ (u, b) = none := by
                    cases b
                    · exact (hρ.2 u hvB).1
                    · exact (hρ.2 u hvB).2
                  simp [ρ', ρ_vb, hnone]
                · have hnone : ρ (u, !b) = none := by
                    cases b
                    · exact (hρ.2 u hvB).2
                    · exact (hρ.2 u hvB).1
                  simp [ρ', ρ_vb, hnone]
              · obtain ⟨c, hc1, hc2⟩ := hρ.1 u huB
                have huv : u ≠ v := fun heq => hvB (heq ▸ huB)
                refine ⟨c, by simp [ρ', hc1], by simp [ρ', ρ_vb, hc2, huv]⟩
            · intro u hu
              have huv : u ≠ v := fun heq => hu (heq ▸ Finset.mem_insert_self _ _)
              have huB : u ∉ B := fun hm => hu (Finset.mem_insert_of_mem hm)
              exact ⟨by simp [ρ', ρ_vb, (hρ.2 u huB).1, huv],
                by simp [ρ', ρ_vb, (hρ.2 u huB).2, huv]⟩
          obtain ⟨ms_ih, M_ih, hm_ih, hemp_ih⟩ := ihk t (insert v B) ρ' htv (by omega) hρ'
          rw [← restrictSetCNF_compose ρ ρ_vb hdisj] at hm_ih
          obtain ⟨ms_l, L_l, hm_l, hcov_l⟩ := lift_nConfigLTS_true hm_ih M0
            (Finset.card_le_two.trans (by omega)) le_rfl (fun c hc => ⟨c, hc, Or.inl rfl⟩)
          obtain ⟨c', hc', heq⟩ := hcov_l ∅ hemp_ih
          refine ⟨ms_l, L_l, hm_l, ?_⟩
          rcases heq with rfl | rfl
          · exact Or.inl hc'
          · exact Or.inr (by simpa using hc')
        -- Phase 1: run `b = false` keeping `M0 = {rt0, rt1}` (`+2` space -> `2*(k+1) + 2`).
        obtain ⟨ms1, L1, hm1, hres1⟩ := hstep_b false
        obtain ⟨ms1', hm1'⟩ := exists_nConfigLTS_mTr_union hm1 M0
        rw [Finset.union_idempotent] at hm1'
        have hM0_le2 : M0.card ≤ 2 := Finset.card_le_two
        have hm1_sp : (nConfigLTS (restrictSetCNF ρ (pebOrBody G)) (2 * (k + 1) + 2)).MTr
            M0 ms1' (L1 ∪ M0) := nConfigLTS_mTr_mono (by omega) hm1'
        rcases hres1 with hemp1 | hv0_mem
        · exact ⟨ms1', L1 ∪ M0, hm1_sp, Finset.mem_union_left _ hemp1⟩
        · -- Erase `L1 ∪ M0` down to `M0 ∪ {¬v_0}` (size `≤ 3`).
          set rv0 : SetClause (V × Bool) := {((v, false), false)}
          set rv1 : SetClause (V × Bool) := {((v, true), false)}
          have hm1_card_end : (L1 ∪ M0).card ≤ 2 * (k + 1) + 2 :=
            nConfigLTS_mTr_card_le hm1_sp (hM0_le2.trans (by omega))
          have hsub1 : M0 ∪ {rv0} ⊆ L1 ∪ M0 := by
            intro x hx
            rcases Finset.mem_union.1 hx with h | h
            · exact Finset.mem_union_right _ h
            · rw [Finset.mem_singleton.1 h]; exact Finset.mem_union_left _ hv0_mem
          obtain ⟨ms_er1, hms_er1⟩ := exists_nConfigLTS_erase_to_subset
            (Φ := restrictSetCNF ρ (pebOrBody G)) (s := 2 * (k + 1) + 2) hsub1 hm1_card_end
          -- Phase 2: run `b = true` keeping `{rv0}` (`+1` space -> `2*k + 3 ≤ 2*(k+1) + 2`).
          obtain ⟨ms2, L2, hm2, hres2⟩ := hstep_b true
          obtain ⟨ms2', hm2'⟩ := exists_nConfigLTS_mTr_union hm2 {rv0}
          rw [Finset.card_singleton] at hm2'
          have hm2_sp : (nConfigLTS (restrictSetCNF ρ (pebOrBody G)) (2 * (k + 1) + 2)).MTr
              (M0 ∪ {rv0}) ms2' (L2 ∪ {rv0}) := nConfigLTS_mTr_mono (by omega) hm2'
          have hm12 := Cslib.LTS.MTr.comp _ hm1_sp (Cslib.LTS.MTr.comp _ hms_er1 hm2_sp)
          rcases hres2 with hemp2 | hv1_mem
          · exact ⟨_, L2 ∪ {rv0}, hm12, Finset.mem_union_left _ hemp2⟩
          · -- Erase `L2 ∪ {rv0}` down to `{rv0, rv1}`!
            have hm2_card_end : (L2 ∪ {rv0}).card ≤ 2 * (k + 1) + 2 :=
              nConfigLTS_mTr_card_le hm12 (hM0_le2.trans (by omega))
            have hsub2 : ({rv0, rv1} : Finset (SetClause (V × Bool))) ⊆ L2 ∪ {rv0} := by
              intro x hx
              rcases Finset.mem_insert.1 hx with rfl | hx'
              · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
              · rw [Finset.mem_singleton.1 hx']; exact Finset.mem_union_left _ hv1_mem
            obtain ⟨ms_er2, hms_er2⟩ := exists_nConfigLTS_erase_to_subset
              (Φ := restrictSetCNF ρ (pebOrBody G)) (s := 2 * (k + 1) + 2) hsub2 hm2_card_end
            -- Phase 3: run `iht` on strict ancestor `v` with `bluePriceFrom G B v ≤ k + 1`!
            obtain ⟨ms3, M3, hm3, hemp3⟩ := iht v hv_anc B ρ hvB (hle_v.trans hle) hρ
            exact ⟨_, M3, Cslib.LTS.MTr.comp _ hm12 (Cslib.LTS.MTr.comp _ hms_er2 hm3), hemp3⟩

/-- **Repaired Lemma 4 (rooted bound)**: for every finite acyclic digraph `G`, `B ⊆ V`, `t ∉ B`,
and `OrBlueAssign B ρ`, `restrictSetCNF ρ (pebOrBody G)` admits a **rooted** negative Resolution
refutation in clause space `2 * bluePriceFrom G B t + 4`. -/
theorem rootedNRefutableInSpace_pebOr_le {G : Digraph V} (hG : WellFounded G.Adj)
    {B : Finset V} {t : V} (htB : t ∉ B) {ρ : V × Bool → Option Bool} (hρ : OrBlueAssign B ρ) :
    RootedNRefutableInSpace (restrictSetCNF ρ (pebOrBody G)) t
      (2 * bluePriceFrom G B t + 4) := by
  set r0 : SetClause (V × Bool) := {((t, false), false)}
  set r1 : SetClause (V × Bool) := {((t, true), false)}
  set R0 : Finset (SetClause (V × Bool)) := {r0, r1}
  obtain ⟨ms, M, hm, hemp⟩ :=
    semiRootedNRefutableInSpace_pebOr_le hG (bluePriceFrom G B t) t B ρ htB le_rfl hρ
  have hR0_card : R0.card ≤ 2 := Finset.card_le_two
  -- Build a rooted run by keeping `R0` throughout!
  have hbuild : ∀ {A B' : Finset (SetClause (V × Bool))} {ms : List _},
      (nConfigLTS (restrictSetCNF ρ (pebOrBody G)) (2 * bluePriceFrom G B t + 2)).MTr A ms B' →
      A.card ≤ 2 * bluePriceFrom G B t + 2 →
      ∃ (f : ℕ → Finset (SetClause (V × Bool))) (N : ℕ),
        f 0 = A ∪ R0 ∧ f N = B' ∪ R0 ∧
        (∀ i ≤ N, r0 ∈ f i ∧ r1 ∈ f i ∧ (f i).card ≤ 2 * bluePriceFrom G B t + 4) ∧
        (∀ i < N, ∃ m, NConfigStep (restrictSetCNF ρ (pebOrBody G)) (f i) m (f (i + 1))) := by
    intro A B' ms htr hA
    induction htr with
    | @refl A' =>
      refine ⟨fun _ => A' ∪ R0, 0, rfl, rfl, fun i hi => ?_, fun i hi => by omega⟩
      exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        (Finset.card_union_le _ _).trans (by omega)⟩
    | @stepL M₁ mv M₂ rest M₃ hstep _ ih =>
      obtain ⟨f, N, hf0, hfN, hkeep, hst⟩ := ih hstep.2
      have hcard1 : (M₁ ∪ R0).card ≤ 2 * bluePriceFrom G B t + 4 :=
        (Finset.card_union_le _ _).trans (by omega)
      cases hstep.1 with
      | @download c hc =>
        refine ⟨fun i => match i with | 0 => M₁ ∪ R0 | j + 1 => f j, N + 1, rfl, hfN, ?_, ?_⟩
        · intro i hi; cases i with
          | zero => exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
              Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
              hcard1⟩
          | succ j => exact hkeep j (by omega)
        · intro i hi; cases i with
          | zero =>
            refine ⟨.download c, ?_⟩
            change NConfigStep _ (M₁ ∪ R0) _ (f 0)
            rw [hf0, Finset.insert_union]
            exact .download hc
          | succ j => exact hst j (by omega)
      | @infer c₁ c₂ x h1 h2 hx1 hx2 hneg =>
        refine ⟨fun i => match i with | 0 => M₁ ∪ R0 | j + 1 => f j, N + 1, rfl, hfN, ?_, ?_⟩
        · intro i hi; cases i with
          | zero => exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
              Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
              hcard1⟩
          | succ j => exact hkeep j (by omega)
        · intro i hi; cases i with
          | zero =>
            refine ⟨.infer c₁ c₂ x, ?_⟩
            change NConfigStep _ (M₁ ∪ R0) _ (f 0)
            rw [hf0, Finset.insert_union]
            exact .infer x (Finset.mem_union_left _ h1) (Finset.mem_union_left _ h2) hx1 hx2 hneg
          | succ j => exact hst j (by omega)
      | @erase c =>
        by_cases hcR : c ∈ R0
        · rw [Finset.erase_union_of_mem hcR M₁] at hf0
          exact ⟨f, N, hf0, hfN, hkeep, hst⟩
        · refine ⟨fun i => match i with | 0 => M₁ ∪ R0 | j + 1 => f j, N + 1, rfl, hfN, ?_, ?_⟩
          · intro i hi; cases i with
            | zero => exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
                Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                hcard1⟩
            | succ j => exact hkeep j (by omega)
          · intro i hi; cases i with
            | zero =>
              refine ⟨.erase c, ?_⟩
              change NConfigStep _ (M₁ ∪ R0) _ (f 0)
              have her : M₁.erase c ∪ R0 = (M₁ ∪ R0).erase c := by
                rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hcR]
              rw [hf0, her]
              exact .erase c
            | succ j => exact hst j (by omega)
  obtain ⟨f, N, hf0, hfN, hkeep, hst⟩ := hbuild hm (Finset.card_le_two.trans (by omega))
  rw [Finset.union_idempotent] at hf0
  exact ⟨f, N, hf0, hfN ▸ Finset.mem_union_left _ hemp, hkeep, hst⟩

/-- **Repaired Theorem `thm:upper-peb-nres-space` Part 1 (explicit refutation witness)**:
for every finite acyclic digraph `G` with sink `z`, `pebOr G z` is refutable in negative Resolution
in clause space `2 * Blue(G, z) + 2`. -/
theorem nRefutableInSpace_pebOr_le {G : Digraph V} (hG : WellFounded G.Adj) (z : V) :
    NRefutableInSpace (pebOr G z) (2 * bluePrice G z + 2) := by
  have hρ0 : OrBlueAssign (∅ : Finset V) (fun _ => none) :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨ms, M, hm, hemp⟩ :=
    semiRootedNRefutableInSpace_pebOr_le hG (bluePrice G z) z ∅ (fun _ => none)
      (Finset.notMem_empty z) le_rfl hρ0
  have hsub : restrictSetCNF (fun _ => none) (pebOrBody G) ⊆ toSetCNF (pebOr G z) := by
    intro c hc
    classical
    simp only [restrictSetCNF_eq_image, Finset.mem_image, Finset.mem_filter] at hc
    obtain ⟨A, ⟨hA, _⟩, rfl⟩ := hc
    have hcl : restrictSetClause (fun _ => none) A = A := by
      ext l; simp [restrictSetClause_eq_filter]
    rw [hcl, toSetCNF_pebOr_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hA)
  have hm' := nConfigLTS_mTr_mono_formula hsub hm
  set r0 : SetClause (V × Bool) := {((z, false), false)}
  set r1 : SetClause (V × Bool) := {((z, true), false)}
  have hr0 : r0 ∈ toSetCNF (pebOr G z) := by
    rw [toSetCNF_pebOr_eq]; exact Finset.mem_insert_self _ _
  have hr1 : r1 ∈ toSetCNF (pebOr G z) := by
    rw [toSetCNF_pebOr_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hpair : insert r0 (insert r1 ∅) = ({r0, r1} : Finset (SetClause (V × Bool))) := rfl
  refine ⟨.download r1 :: .download r0 :: ms, M, ?_, hemp⟩
  refine .stepL ⟨.download hr1, by simp⟩ ?_
  refine .stepL ⟨.download hr0, (Finset.card_insert_le _ _).trans (by simp)⟩ ?_
  exact hpair ▸ hm'

/-- **Repaired Theorem `thm:upper-peb-nres-space` Part 1**: for every finite acyclic digraph `G`
with sink `z`, `N-CS(Peb_G[∨]) ≤ 2 * Blue(G, z) + 2`. -/
theorem nClauseSpace_pebOr_le {G : Digraph V} (hG : WellFounded G.Adj) (z : V) :
    nClauseSpace (pebOr G z) ≤ 2 * bluePrice G z + 2 :=
  nClauseSpace_le (nRefutableInSpace_pebOr_le hG z)

end PebOrUpperBound

section PebXorUpperBound

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Partial assignment setting each `u ∈ B` to XOR-`1` (`a ≠ b`), each `v ∈ R` to XOR-`0` (`b = b`),
and leaving all vertices outside `B ∪ R` unassigned. -/
def XorRBAssign (B R : Finset V) (ρ : V × Bool → Option Bool) : Prop :=
  (∀ u ∈ B, ∃ a : Bool, ρ (u, false) = some a ∧ ρ (u, true) = some (!a)) ∧
  (∀ v ∈ R, ∃ b : Bool, ρ (v, false) = some b ∧ ρ (v, true) = some b) ∧
  (∀ w, w ∉ B → w ∉ R → ρ (w, false) = none ∧ ρ (w, true) = none)

/-- When `r ∈ R` has all predecessors in `B` and `XorRBAssign B R ρ`, the empty clause lies in
`restrictSetCNF ρ (pebXorBody G)`. -/
private theorem empty_mem_restrict_pebXorBody_of_preds {G : Digraph V} {B R : Finset V} {r : V}
    (hr : r ∈ R) (hpred : ∀ u, G.Adj u r → u ∈ B) {ρ : V × Bool → Option Bool}
    (hρ : XorRBAssign B R ρ) :
    (∅ : SetClause (V × Bool)) ∈ restrictSetCNF ρ (pebXorBody G) := by
  classical
  have hbuild : ∀ (l : List V), (∀ u ∈ l, u ∈ B) →
      ∃ c ∈ liftXorClause (l.map (fun u => (u, false)) ++ [(r, true)]),
        ¬ SetClauseSatisfiedBy ρ c.toFinset ∧ restrictSetClause ρ c.toFinset = ∅ := by
    intro l hl
    induction l with
    | nil =>
      obtain ⟨b, hb0, hb1⟩ := hρ.2.1 r hr
      cases b
      · refine ⟨[((r, false), true), ((r, true), true)], by simp [liftXorClause_nil,
        liftXorClause_cons_true], ?_, ?_⟩
        · rintro ⟨lit, hlit, hval⟩
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl
          · rw [hb0] at hval; cases hval
          · rw [hb1] at hval; cases hval
        · ext lit
          simp only [restrictSetClause_eq_filter, Finset.mem_filter, List.mem_toFinset,
            List.mem_cons,
            List.not_mem_nil, or_false, Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) hne
          · exact hne hb0
          · exact hne hb1
      · refine ⟨[((r, false), false), ((r, true), false)], by simp [liftXorClause_nil,
        liftXorClause_cons_true], ?_, ?_⟩
        · rintro ⟨lit, hlit, hval⟩
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl
          · rw [hb0] at hval; cases hval
          · rw [hb1] at hval; cases hval
        · ext lit
          simp only [restrictSetClause_eq_filter, Finset.mem_filter, List.mem_toFinset,
            List.mem_cons,
            List.not_mem_nil, or_false, Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) hne
          · exact hne hb0
          · exact hne hb1
    | cons u rest ih =>
      obtain ⟨c, hc, hnsat, hres⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
      obtain ⟨a, ha0, ha1⟩ := hρ.1 u (hl u List.mem_cons_self)
      cases a
      · refine ⟨((u, false), true) :: ((u, true), false) :: c, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.cons_append,
          liftXorClause_cons_false, List.mem_append, List.mem_map]
          exact Or.inl ⟨c, hc, rfl⟩
        · rintro ⟨lit, hlit, hval⟩
          simp only [List.toFinset_cons, Finset.mem_insert] at hlit
          rcases hlit with rfl | rfl | hlit'
          · rw [ha0] at hval; cases hval
          · rw [ha1] at hval; cases hval
          · exact hnsat ⟨lit, hlit', hval⟩
        · ext lit
          simp only [restrictSetClause_eq_filter, Finset.mem_filter, List.toFinset_cons,
            Finset.mem_insert,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl | hlit') hne
          · exact hne ha0
          · exact hne ha1
          · have hm : lit ∈ restrictSetClause ρ c.toFinset := Finset.mem_filter.2 ⟨hlit', hne⟩
            rw [hres] at hm; exact Finset.notMem_empty lit hm
      · refine ⟨((u, false), false) :: ((u, true), true) :: c, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.cons_append,
          liftXorClause_cons_false, List.mem_append, List.mem_map]
          exact Or.inr ⟨c, hc, rfl⟩
        · rintro ⟨lit, hlit, hval⟩
          simp only [List.toFinset_cons, Finset.mem_insert] at hlit
          rcases hlit with rfl | rfl | hlit'
          · rw [ha0] at hval; cases hval
          · rw [ha1] at hval; cases hval
          · exact hnsat ⟨lit, hlit', hval⟩
        · ext lit
          simp only [restrictSetClause_eq_filter, Finset.mem_filter, List.toFinset_cons,
            Finset.mem_insert,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl | hlit') hne
          · exact hne ha0
          · exact hne ha1
          · have hm : lit ∈ restrictSetClause ρ c.toFinset := Finset.mem_filter.2 ⟨hlit', hne⟩
            rw [hres] at hm; exact Finset.notMem_empty lit hm
  obtain ⟨c, hc, hnsat, hres⟩ := hbuild (predList G r) fun u hu => hpred u ((mem_predList G).1 hu)
  have hc_body : c.toFinset ∈ pebXorBody G := by
    simp only [pebXorBody, toSetCNF_eq_toFinset, List.mem_toFinset, List.mem_map, List.mem_flatMap]
    exact ⟨c, ⟨pebClause G r, ⟨r, Finset.mem_toList.2 (Finset.mem_univ r), rfl⟩, hc⟩, rfl⟩
  simp only [restrictSetCNF_eq_image, Finset.mem_image, Finset.mem_filter]
  exact ⟨c.toFinset, ⟨hc_body, hnsat⟩, hres⟩

/-- **Lemma L1391 (generalized to `RBWins`)**: if `RBWins G k B R` and `XorRBAssign B R ρ`, then
`restrictSetCNF ρ (pebXorBody G)` has a negative Resolution refutation in clause space `2 * k + 2`.
-/
theorem nRefutable_restrict_pebXorBody_of_rbWins {G : Digraph V} :
    ∀ {k : ℕ} {B R : Finset V}, RBWins G k B R →
      ∀ (ρ : V × Bool → Option Bool), XorRBAssign B R ρ →
      ∃ (ms : List (SetConfigMove (V × Bool))) (M : Finset (SetClause (V × Bool))),
        (nConfigLTS (restrictSetCNF ρ (pebXorBody G)) (2 * k + 2)).MTr ∅ ms M ∧
        (∅ : SetClause (V × Bool)) ∈ M := by
  intro k B R hrb
  induction hrb with
  | win hr hpred =>
    intro ρ hρ
    have hnil := empty_mem_restrict_pebXorBody_of_preds hr hpred hρ
    exact ⟨[.download ∅], {∅}, .stepL ⟨.download hnil, by simp⟩ .refl, Finset.mem_singleton_self _⟩
  | @step k' B' R' v hvB hvR h1 h2 ih1 ih2 =>
    intro ρ hρ
    -- Here `v ∉ B'` and `v ∉ R'`, so `ρ` is `none` on `(v, false)` and `(v, true)`.
    set s := 2 * k' + 2
    set Φ := restrictSetCNF ρ (pebXorBody G)
    -- Helper to produce a `LazyNRun` on `restrictSetCNF ρ_v Φ` in space `s`.
    have hbranch : ∀ (b₀ b₁ : Bool),
        let ρv : V × Bool → Option Bool :=
          fun x => if x = (v, false) then some b₀ else if x = (v, true) then some b₁ else none
        ∃ M', LazyNRun (restrictSetCNF ρv Φ) s ∅ M' ∧ (∅ : SetClause (V × Bool)) ∈ M' := by
      intro b₀ b₁
      dsimp only
      let ρv : V × Bool → Option Bool :=
        fun x => if x = (v, false) then some b₀ else if x = (v, true) then some b₁ else none
      let ρ' : V × Bool → Option Bool := fun x =>
        match ρ x with | some a => some a | none => ρv x
      have hdisj : ∀ x, ρ x ≠ none → ρv x = none := by
        intro ⟨u, c⟩ hne
        have huv : u ≠ v := fun heq => by
          subst heq; cases c
          · exact hne (hρ.2.2 u hvB hvR).1
          · exact hne (hρ.2.2 u hvB hvR).2
        simp [ρv, huv]
      have hcomp : restrictSetCNF ρv Φ = restrictSetCNF ρ' (pebXorBody G) :=
        restrictSetCNF_compose ρ ρv hdisj (pebXorBody G)
      rw [hcomp]
      cases b₀ <;> cases b₁
      · -- `(false, false)`: `v ∈ insert v R'`
        have hρ' : XorRBAssign B' (insert v R') ρ' := by
          refine ⟨?_, ?_, ?_⟩
          · intro u hu; obtain ⟨a, h0, h1'⟩ := hρ.1 u hu
            exact ⟨a, by simp [ρ', h0], by simp [ρ', h1']⟩
          · intro u hu; rcases Finset.mem_insert.1 hu with huv | huR
            · subst huv
              exact ⟨false, by simp [ρ', ρv, (hρ.2.2 u hvB hvR).1],
                by simp [ρ', ρv, (hρ.2.2 u hvB hvR).2]⟩
            · obtain ⟨b, h0, h1'⟩ := hρ.2.1 u huR
              exact ⟨b, by simp [ρ', h0], by simp [ρ', h1']⟩
          · intro w hwB hwR
            have hwv : w ≠ v := fun h => hwR (h ▸ Finset.mem_insert_self _ _)
            have hwR' : w ∉ R' := fun h => hwR (Finset.mem_insert_of_mem h)
            exact ⟨by simp [ρ', ρv, (hρ.2.2 w hwB hwR').1, hwv],
              by simp [ρ', ρv, (hρ.2.2 w hwB hwR').2, hwv]⟩
        obtain ⟨ms, M, hm, hemp⟩ := ih2 ρ' hρ'
        exact exists_lazyNRun_of_mTr_empty (by omega) hm hemp
      · -- `(false, true)`: `v ∈ insert v B'`
        have hρ' : XorRBAssign (insert v B') R' ρ' := by
          refine ⟨?_, ?_, ?_⟩
          · intro u hu; rcases Finset.mem_insert.1 hu with huv | huB
            · subst huv
              exact ⟨false, by simp [ρ', ρv, (hρ.2.2 u hvB hvR).1],
                by simp [ρ', ρv, (hρ.2.2 u hvB hvR).2]⟩
            · obtain ⟨a, h0, h1'⟩ := hρ.1 u huB
              exact ⟨a, by simp [ρ', h0], by simp [ρ', h1']⟩
          · intro u hu; obtain ⟨b, h0, h1'⟩ := hρ.2.1 u hu
            exact ⟨b, by simp [ρ', h0], by simp [ρ', h1']⟩
          · intro w hwB hwR
            have hwv : w ≠ v := fun h => hwB (h ▸ Finset.mem_insert_self _ _)
            have hwB' : w ∉ B' := fun h => hwB (Finset.mem_insert_of_mem h)
            exact ⟨by simp [ρ', ρv, (hρ.2.2 w hwB' hwR).1, hwv],
              by simp [ρ', ρv, (hρ.2.2 w hwB' hwR).2, hwv]⟩
        obtain ⟨ms, M, hm, hemp⟩ := ih1 ρ' hρ'
        exact exists_lazyNRun_of_mTr_empty (by omega) hm hemp
      · -- `(true, false)`: `v ∈ insert v B'`
        have hρ' : XorRBAssign (insert v B') R' ρ' := by
          refine ⟨?_, ?_, ?_⟩
          · intro u hu; rcases Finset.mem_insert.1 hu with huv | huB
            · subst huv
              exact ⟨true, by simp [ρ', ρv, (hρ.2.2 u hvB hvR).1],
                by simp [ρ', ρv, (hρ.2.2 u hvB hvR).2]⟩
            · obtain ⟨a, h0, h1'⟩ := hρ.1 u huB
              exact ⟨a, by simp [ρ', h0], by simp [ρ', h1']⟩
          · intro u hu; obtain ⟨b, h0, h1'⟩ := hρ.2.1 u hu
            exact ⟨b, by simp [ρ', h0], by simp [ρ', h1']⟩
          · intro w hwB hwR
            have hwv : w ≠ v := fun h => hwB (h ▸ Finset.mem_insert_self _ _)
            have hwB' : w ∉ B' := fun h => hwB (Finset.mem_insert_of_mem h)
            exact ⟨by simp [ρ', ρv, (hρ.2.2 w hwB' hwR).1, hwv],
              by simp [ρ', ρv, (hρ.2.2 w hwB' hwR).2, hwv]⟩
        obtain ⟨ms, M, hm, hemp⟩ := ih1 ρ' hρ'
        exact exists_lazyNRun_of_mTr_empty (by omega) hm hemp
      · -- `(true, true)`: `v ∈ insert v R'`
        have hρ' : XorRBAssign B' (insert v R') ρ' := by
          refine ⟨?_, ?_, ?_⟩
          · intro u hu; obtain ⟨a, h0, h1'⟩ := hρ.1 u hu
            exact ⟨a, by simp [ρ', h0], by simp [ρ', h1']⟩
          · intro u hu; rcases Finset.mem_insert.1 hu with huv | huR
            · subst huv
              exact ⟨true, by simp [ρ', ρv, (hρ.2.2 u hvB hvR).1],
                by simp [ρ', ρv, (hρ.2.2 u hvB hvR).2]⟩
            · obtain ⟨b, h0, h1'⟩ := hρ.2.1 u huR
              exact ⟨b, by simp [ρ', h0], by simp [ρ', h1']⟩
          · intro w hwB hwR
            have hwv : w ≠ v := fun h => hwR (h ▸ Finset.mem_insert_self _ _)
            have hwR' : w ∉ R' := fun h => hwR (Finset.mem_insert_of_mem h)
            exact ⟨by simp [ρ', ρv, (hρ.2.2 w hwB hwR').1, hwv],
              by simp [ρ', ρv, (hρ.2.2 w hwB hwR').2, hwv]⟩
        obtain ⟨ms, M, hm, hemp⟩ := ih2 ρ' hρ'
        exact exists_lazyNRun_of_mTr_empty (by omega) hm hemp
    -- Continuation from `{¬v_1}`: run `R₂` `(true, false)` then `R₃` `(false, false)` in `s + 2`.
    set nv0 : SetClause (V × Bool) := {((v, false), false)}
    set nv1 : SetClause (V × Bool) := {((v, true), false)}
    have hfrom_nv1 : ∀ {L : Finset (SetClause (V × Bool))} {ms_pre : List _},
        (nConfigLTS Φ (s + 2)).MTr ∅ ms_pre L → nv1 ∈ L →
        ∃ (ms : List (SetConfigMove (V × Bool))) (M : Finset (SetClause (V × Bool))),
          (nConfigLTS Φ (s + 2)).MTr ∅ ms M ∧ (∅ : SetClause (V × Bool)) ∈ M := by
      intro L ms_pre hm_pre hnv1_L
      have hLcard := nConfigLTS_mTr_card_le hm_pre (by simp)
      obtain ⟨ms_er1, hms_er1⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := s + 2)
        (Finset.singleton_subset_iff.2 hnv1_L) hLcard
      -- Lift `R₂` `(true, false)` with `K = {nv1}`, `T = {(v, false)}`: space `s + 1 ≤ s + 2`!
      obtain ⟨M₂, hR₂, hE₂⟩ := hbranch true false
      obtain ⟨ms₂, L₂, hm₂, hK₂, hcov₂⟩ := lift_lazyNRun_neg (K := {nv1}) (T := {(v, false)})
        (ρ := fun x =>
          if x = (v, false) then some true else if x = (v, true) then some false else none)
        (fun C hC => by rw [Finset.mem_singleton.1 hC]; intro l hl; rw [Finset.mem_singleton.1 hl])
        (fun x hx => by
          by_cases h0 : x = (v, false)
          · simp [h0] at hx
          · by_cases h1' : x = (v, true)
            · subst h1'
              refine ⟨nv1, Finset.mem_singleton_self _, Finset.mem_singleton_self _,
                fun l hl => Or.inl (Finset.mem_singleton.1 hl)⟩
            · simp [h0, h1'] at hx)
        (fun x b hx => by
          by_cases h0 : x = (v, false)
          · subst h0; exact Or.inr (Finset.mem_singleton_self _)
          · by_cases h1' : x = (v, true)
            · exact Or.inl (by simpa [h1'] using hx)
            · simp [h0, h1'] at hx)
        hR₂ {nv1} le_rfl (by simp) (by simp) (by simp)
      rw [Finset.card_singleton] at hm₂
      have hm₂' := nConfigLTS_mTr_mono (by omega : s + 1 ≤ s + 2) hm₂
      have hm_mid := Cslib.LTS.MTr.comp _ hm_pre (Cslib.LTS.MTr.comp _ hms_er1 hm₂')
      obtain ⟨c₂, hc₂_mem, _, hc₂_lits⟩ := hcov₂ ∅ hE₂
      by_cases hc₂_emp : c₂ = ∅
      · exact ⟨_, L₂, hm_mid, hc₂_emp ▸ hc₂_mem⟩
      · have hc₂_eq : c₂ = nv0 := by
          ext l
          simp only [nv0, Finset.mem_singleton]
          constructor
          · intro hl
            rcases hc₂_lits l hl with h | ⟨hf, hT⟩
            · exact (Finset.notMem_empty l h).elim
            · exact Prod.ext (Finset.mem_singleton.1 hT) hf
          · rintro rfl
            obtain ⟨l', hl'⟩ := Finset.nonempty_iff_ne_empty.2 hc₂_emp
            rcases hc₂_lits l' hl' with h | ⟨hf, hT⟩
            · exact (Finset.notMem_empty l' h).elim
            · have heq : l' = ((v, false), false) := Prod.ext (Finset.mem_singleton.1 hT) hf
              exact heq ▸ hl'
        subst hc₂_eq
        have hpair_sub : ({nv0, nv1} : Finset (SetClause (V × Bool))) ⊆ L₂ := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact hc₂_mem
          · rw [Finset.mem_singleton.1 hx']; exact hK₂ (Finset.mem_singleton_self _)
        obtain ⟨ms_er2, hms_er2⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := s + 2)
          hpair_sub (nConfigLTS_mTr_card_le hm_mid (by simp))
        -- Lift `R₃` `(false, false)` with `K = {nv0, nv1}`, `T = ∅`: space `s + |K| ≤ s + 2`!
        obtain ⟨M₃, hR₃, hE₃⟩ := hbranch false false
        obtain ⟨ms₃, L₃, hm₃, _, hcov₃⟩ := lift_lazyNRun_neg (K := {nv0, nv1}) (T := ∅)
          (ρ := fun x =>
            if x = (v, false) then some false else if x = (v, true) then some false else none)
          (fun C hC => by
            rcases Finset.mem_insert.1 hC with rfl | hC'
            · intro l hl; rw [Finset.mem_singleton.1 hl]
            · rw [Finset.mem_singleton.1 hC']; intro l hl; rw [Finset.mem_singleton.1 hl])
          (fun x hx => by
            by_cases h0 : x = (v, false)
            · subst h0
              exact ⟨nv0, Finset.mem_insert_self _ _, Finset.mem_singleton_self _,
                fun l hl => Or.inl (Finset.mem_singleton.1 hl)⟩
            · by_cases h1' : x = (v, true)
              · subst h1'
                exact ⟨nv1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
                  Finset.mem_singleton_self _, fun l hl => Or.inl (Finset.mem_singleton.1 hl)⟩
              · simp [h0, h1'] at hx)
          (fun x b hx => by
            by_cases h0 : x = (v, false)
            · exact Or.inl (by simpa [h0] using hx)
            · by_cases h1' : x = (v, true)
              · exact Or.inl (by simpa [h1'] using hx)
              · simp [h0, h1'] at hx)
          hR₃ {nv0, nv1} le_rfl (by simp) (by simp) (by simp)
        have hcardK3 : ({nv0, nv1} : Finset (SetClause (V × Bool))).card ≤ 2 := Finset.card_le_two
        have hm₃' := nConfigLTS_mTr_mono (by omega : s + ({nv0, nv1} : Finset _).card ≤ s + 2) hm₃
        obtain ⟨c₃, hc₃_mem, _, hc₃_lits⟩ := hcov₃ ∅ hE₃
        have hc₃_emp : c₃ = ∅ := Finset.eq_empty_of_forall_notMem fun l hl => by
          rcases hc₃_lits l hl with h | ⟨_, hT⟩
          · exact Finset.notMem_empty l h
          · exact Finset.notMem_empty l.1 hT
        exact ⟨_, L₃, Cslib.LTS.MTr.comp _ hm_mid (Cslib.LTS.MTr.comp _ hms_er2 hm₃'),
          hc₃_emp ▸ hc₃_mem⟩
    -- Phase 0: Lift `R₀` `(true, true)` with `K = ∅`, `T = {(v, false), (v, true)}`: space `s`.
    obtain ⟨M₀, hR₀, hE₀⟩ := hbranch true true
    obtain ⟨ms₀, L₀, hm₀, _, hcov₀⟩ := lift_lazyNRun_neg (K := ∅) (T := {(v, false), (v, true)})
      (ρ := fun x =>
        if x = (v, false) then some true else if x = (v, true) then some true else none)
      (fun _ h => absurd h (Finset.notMem_empty _))
      (fun x hx => by
        by_cases h0 : x = (v, false)
        · simp [h0] at hx
        · by_cases h1' : x = (v, true)
          · simp [h1'] at hx
          · simp [h0, h1'] at hx)
      (fun x b hx => by
        by_cases h0 : x = (v, false)
        · subst h0; exact Or.inr (Finset.mem_insert_self _ _)
        · by_cases h1' : x = (v, true)
          · subst h1'; exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · simp [h0, h1'] at hx)
      hR₀ ∅ le_rfl (by simp) (by simp) (by simp)
    rw [Finset.card_empty, Nat.add_zero] at hm₀
    have hm₀' : (nConfigLTS Φ (s + 2)).MTr ∅ ms₀ L₀ := nConfigLTS_mTr_mono (by omega) hm₀
    obtain ⟨c₀, hc₀_mem, _, hc₀_lits⟩ := hcov₀ ∅ hE₀
    by_cases hc₀_emp : c₀ = ∅
    · exact ⟨ms₀, L₀, hm₀', hc₀_emp ▸ hc₀_mem⟩
    · by_cases hv0_in : ((v, false), false) ∈ c₀
      · -- Phase 1: Lift `R₁` `(false, true)` with `K = {c₀}`, `T = {(v, true)}`: space `s + 1`.
        have hc₀_neg : IsNegSetClause c₀ := fun l hl => by
          rcases hc₀_lits l hl with h | ⟨hf, _⟩
          · exact (Finset.notMem_empty l h).elim
          · exact hf
        have hL₀_card := nConfigLTS_mTr_card_le hm₀' (by simp)
        obtain ⟨ms_er0, hms_er0⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := s + 2)
          (Finset.singleton_subset_iff.2 hc₀_mem) hL₀_card
        obtain ⟨M₁, hR₁, hE₁⟩ := hbranch false true
        obtain ⟨ms₁, L₁, hm₁, _, hcov₁⟩ := lift_lazyNRun_neg (K := {c₀}) (T := {(v, true)})
          (ρ := fun x =>
            if x = (v, false) then some false else if x = (v, true) then some true else none)
          (fun C hC => by rw [Finset.mem_singleton.1 hC]; exact hc₀_neg)
          (fun x hx => by
            by_cases h0 : x = (v, false)
            · subst h0
              refine ⟨c₀, Finset.mem_singleton_self _, hv0_in, fun l hl => ?_⟩
              rcases hc₀_lits l hl with h | ⟨hf, hT⟩
              · exact (Finset.notMem_empty l h).elim
              · rcases Finset.mem_insert.1 hT with hvf | hvt
                · exact Or.inl (Prod.ext hvf hf)
                · exact Or.inr ⟨hf, hvt⟩
            · by_cases h1' : x = (v, true)
              · simp [h1'] at hx
              · simp [h0, h1'] at hx)
          (fun x b hx => by
            by_cases h0 : x = (v, false)
            · exact Or.inl (by simpa [h0] using hx)
            · by_cases h1' : x = (v, true)
              · subst h1'; exact Or.inr (Finset.mem_singleton_self _)
              · simp [h0, h1'] at hx)
          hR₁ {c₀} le_rfl (by simp) (by simp) (by simp)
        rw [Finset.card_singleton] at hm₁
        have hm₁' := nConfigLTS_mTr_mono (by omega : s + 1 ≤ s + 2) hm₁
        have hm01 := Cslib.LTS.MTr.comp _ hm₀' (Cslib.LTS.MTr.comp _ hms_er0 hm₁')
        obtain ⟨c₁, hc₁_mem, _, hc₁_lits⟩ := hcov₁ ∅ hE₁
        by_cases hc₁_emp : c₁ = ∅
        · exact ⟨_, L₁, hm01, hc₁_emp ▸ hc₁_mem⟩
        · have hc₁_eq : c₁ = nv1 := by
            ext l
            simp only [nv1, Finset.mem_singleton]
            constructor
            · intro hl
              rcases hc₁_lits l hl with h | ⟨hf, hT⟩
              · exact (Finset.notMem_empty l h).elim
              · exact Prod.ext (Finset.mem_singleton.1 hT) hf
            · rintro rfl
              obtain ⟨l', hl'⟩ := Finset.nonempty_iff_ne_empty.2 hc₁_emp
              rcases hc₁_lits l' hl' with h | ⟨hf, hT⟩
              · exact (Finset.notMem_empty l' h).elim
              · have heq : l' = ((v, true), false) := Prod.ext (Finset.mem_singleton.1 hT) hf
                exact heq ▸ hl'
          exact hfrom_nv1 hm01 (hc₁_eq ▸ hc₁_mem)
      · -- Otherwise `c₀ = nv1` already! Jump directly to `hfrom_nv1`.
        have hc₀_eq : c₀ = nv1 := by
          ext l
          simp only [nv1, Finset.mem_singleton]
          constructor
          · intro hl
            rcases hc₀_lits l hl with h | ⟨hf, hT⟩
            · exact (Finset.notMem_empty l h).elim
            · rcases Finset.mem_insert.1 hT with hvf | hvt
              · have heq : l = ((v, false), false) := Prod.ext hvf hf
                exact (hv0_in (heq ▸ hl)).elim
              · exact Prod.ext (Finset.mem_singleton.1 hvt) hf
          · rintro rfl
            obtain ⟨l', hl'⟩ := Finset.nonempty_iff_ne_empty.2 hc₀_emp
            rcases hc₀_lits l' hl' with h | ⟨hf, hT⟩
            · exact (Finset.notMem_empty l' h).elim
            · rcases Finset.mem_insert.1 hT with hvf | hvt
              · have heq : l' = ((v, false), false) := Prod.ext hvf hf
                exact (hv0_in (heq ▸ hl')).elim
              · have heq : l' = ((v, true), false) := Prod.ext (Finset.mem_singleton.1 hvt) hf
                exact heq ▸ hl'
        exact hfrom_nv1 hm₀' (hc₀_eq ▸ hc₀_mem)

/-- **Theorem `thm:upper-peb-nres-space` Part 2 (explicit refutation witness)**: for every finite
acyclic digraph `G` with sink `z`, `pebXor G z` is refutable in negative Resolution in clause space
`2 * Rev(G, z) + 4`. -/
theorem nRefutableInSpace_pebXor_le {G : Digraph V} (hG : WellFounded G.Adj) (z : V) :
    NRefutableInSpace (pebXor G z) (2 * persistentReversiblePebblingPrice G z + 4) := by
  rw [← rbPrice_eq_persistentReversiblePebblingPrice hG z]
  -- Extract `RBWins G k ∅ {z}` with `k = rbPrice G z - 1`.
  obtain ⟨k0, hk0⟩ := rbWins_of_wellFounded hG ∅ z
  obtain ⟨h1z, hwin⟩ := rbWins_rbPriceFrom_sub_one hk0
  set k := rbPrice G z - 1
  set s := 2 * k + 2
  set Φ := toSetCNF (pebXor G z)
  have hbody_sub : pebXorBody G ⊆ Φ := by
    intro c hc; dsimp only [Φ]; rw [toSetCNF_pebXor_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)
  have hax01 : ({((z, false), true), ((z, true), false)} : SetClause (V × Bool)) ∈ Φ := by
    dsimp only [Φ]; rw [toSetCNF_pebXor_eq]; exact Finset.mem_insert_self _ _
  have hax10 : ({((z, false), false), ((z, true), true)} : SetClause (V × Bool)) ∈ Φ := by
    dsimp only [Φ]; rw [toSetCNF_pebXor_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  -- Helper: lazy run on `pebXorBody G` restricted by `(z, false) ↦ b, (z, true) ↦ b`.
  have hrun_eq : ∀ (b : Bool),
      let ρz : V × Bool → Option Bool :=
        fun x => if x = (z, false) then some b else if x = (z, true) then some b else none
      ∃ M', LazyNRun (restrictSetCNF ρz (pebXorBody G)) s ∅ M' ∧
        (∅ : SetClause (V × Bool)) ∈ M' := by
    intro b
    dsimp only
    let ρz : V × Bool → Option Bool :=
      fun x => if x = (z, false) then some b else if x = (z, true) then some b else none
    have hρz : XorRBAssign ∅ {z} ρz := by
      refine ⟨fun _ h => absurd h (Finset.notMem_empty _), fun v hv => ?_, fun w _ hwR => ?_⟩
      · rw [Finset.mem_singleton.1 hv]; exact ⟨b, by simp [ρz], by simp [ρz]⟩
      · have hwz : w ≠ z := fun h => hwR (h ▸ Finset.mem_singleton_self _)
        exact ⟨by simp [ρz, hwz], by simp [ρz, hwz]⟩
    obtain ⟨ms, M, hm, hemp⟩ := nRefutable_restrict_pebXorBody_of_rbWins hwin ρz hρz
    exact exists_lazyNRun_of_mTr_empty (by omega) hm hemp
  set nz0 : SetClause (V × Bool) := {((z, false), false)}
  set nz1 : SetClause (V × Bool) := {((z, true), false)}
  set ax01 : SetClause (V × Bool) := {((z, false), true), ((z, true), false)}
  set ax10 : SetClause (V × Bool) := {((z, false), false), ((z, true), true)}
  -- Note `s + 2 = 2 * k + 4 ≤ 2 * rbPrice G z + 4` (and `4 ≤ s + 2`).
  have hs_le : s + 2 ≤ 2 * rbPrice G z + 4 := by dsimp only [s, k]; omega
  -- Continuation from `{nz0, nz1}`: lift `hrun_eq false` in space `s + 2`!
  have hfrom_pair : ∀ {ms_pre : List _},
      (nConfigLTS Φ (s + 2)).MTr ∅ ms_pre {nz0, nz1} →
      ∃ (ms : List (SetConfigMove (V × Bool))) (M : Finset (SetClause (V × Bool))),
        (nConfigLTS Φ (2 * rbPrice G z + 4)).MTr ∅ ms M ∧ (∅ : SetClause (V × Bool)) ∈ M := by
    intro ms_pre hm_pre
    obtain ⟨M₃, hR₃, hE₃⟩ := hrun_eq false
    obtain ⟨ms₃, L₃, hm₃, _, hcov₃⟩ := lift_lazyNRun_neg (K := {nz0, nz1}) (T := ∅)
      (ρ := fun x =>
        if x = (z, false) then some false else if x = (z, true) then some false else none)
      (fun C hC => by
        rcases Finset.mem_insert.1 hC with rfl | hC'
        · intro l hl; rw [Finset.mem_singleton.1 hl]
        · rw [Finset.mem_singleton.1 hC']; intro l hl; rw [Finset.mem_singleton.1 hl])
      (fun x hx => by
        by_cases h0 : x = (z, false)
        · subst h0
          exact ⟨nz0, Finset.mem_insert_self _ _, Finset.mem_singleton_self _,
            fun l hl => Or.inl (Finset.mem_singleton.1 hl)⟩
        · by_cases h1' : x = (z, true)
          · subst h1'
            exact ⟨nz1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
              Finset.mem_singleton_self _, fun l hl => Or.inl (Finset.mem_singleton.1 hl)⟩
          · simp [h0, h1'] at hx)
      (fun x b hx => by
        by_cases h0 : x = (z, false)
        · exact Or.inl (by simpa [h0] using hx)
        · by_cases h1' : x = (z, true)
          · exact Or.inl (by simpa [h1'] using hx)
          · simp [h0, h1'] at hx)
      hR₃ {nz0, nz1} le_rfl (by simp) (by simp) (by simp)
    have hcardK : ({nz0, nz1} : Finset (SetClause (V × Bool))).card ≤ 2 := Finset.card_le_two
    have hm₃' := nConfigLTS_mTr_mono_formula hbody_sub
      (nConfigLTS_mTr_mono (by omega : s + ({nz0, nz1} : Finset _).card ≤ s + 2) hm₃)
    obtain ⟨c₃, hc₃_mem, _, hc₃_lits⟩ := hcov₃ ∅ hE₃
    have hc₃_emp : c₃ = ∅ := Finset.eq_empty_of_forall_notMem fun l hl => by
      rcases hc₃_lits l hl with h | ⟨_, hT⟩
      · exact Finset.notMem_empty l h
      · exact Finset.notMem_empty l.1 hT
    exact ⟨_, L₃, nConfigLTS_mTr_mono hs_le (Cslib.LTS.MTr.comp _ hm_pre hm₃'), hc₃_emp ▸ hc₃_mem⟩
  -- Phase 0: Lift `hrun_eq true` with `K = ∅, T = {(z, false), (z, true)}` in space `s`.
  obtain ⟨M₀, hR₀, hE₀⟩ := hrun_eq true
  obtain ⟨ms₀, L₀, hm₀, _, hcov₀⟩ := lift_lazyNRun_neg (K := ∅) (T := {(z, false), (z, true)})
    (ρ := fun x => if x = (z, false) then some true else if x = (z, true) then some true else none)
    (fun _ h => absurd h (Finset.notMem_empty _))
    (fun x hx => by
      by_cases h0 : x = (z, false)
      · simp [h0] at hx
      · by_cases h1' : x = (z, true)
        · simp [h1'] at hx
        · simp [h0, h1'] at hx)
    (fun x b hx => by
      by_cases h0 : x = (z, false)
      · subst h0; exact Or.inr (Finset.mem_insert_self _ _)
      · by_cases h1' : x = (z, true)
        · subst h1'; exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · simp [h0, h1'] at hx)
    hR₀ ∅ le_rfl (by simp) (by simp) (by simp)
  rw [Finset.card_empty, Nat.add_zero] at hm₀
  have hm₀' : (nConfigLTS Φ (s + 2)).MTr ∅ ms₀ L₀ :=
    nConfigLTS_mTr_mono_formula hbody_sub (nConfigLTS_mTr_mono (by omega) hm₀)
  obtain ⟨c₀, hc₀_mem, _, hc₀_lits⟩ := hcov₀ ∅ hE₀
  by_cases hc₀_emp : c₀ = ∅
  · exact ⟨ms₀, L₀, nConfigLTS_mTr_mono hs_le hm₀', hc₀_emp ▸ hc₀_mem⟩
  · -- Erase `L₀` down to `{c₀}`, then resolve with `ax01` / `ax10` to reach `{nz0, nz1}` in `≤ 4`!
    obtain ⟨ms_er0, hms_er0⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := s + 2)
      (Finset.singleton_subset_iff.2 hc₀_mem) (nConfigLTS_mTr_card_le hm₀' (by simp))
    have hm_c0 := Cslib.LTS.MTr.comp _ hm₀' hms_er0
    have h4 : 4 ≤ s + 2 := by omega
    have hres_01_pair : setResolvent ax01 {((z, false), false), ((z, true), false)} (z, false) =
        nz1 := by
      ext ⟨⟨w, a⟩, b⟩
      simp only [setResolvent_eq_union, ax01, nz1, Finset.mem_union, Finset.mem_erase,
        Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (⟨hne, ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩⟩ |
          ⟨hne, ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩⟩)
        · exact (hne rfl).elim
        · exact ⟨⟨rfl, rfl⟩, rfl⟩
        · exact (hne rfl).elim
        · exact ⟨⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        left; exact ⟨by simp, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩⟩
    have hres_01_nz0 : setResolvent ax01 nz0 (z, false) = nz1 := by
      ext ⟨⟨w, a⟩, b⟩
      simp only [setResolvent_eq_union, ax01, nz0, nz1, Finset.mem_union, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (⟨hne, ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩⟩ | ⟨hne, ⟨⟨rfl, rfl⟩, rfl⟩⟩)
        · exact (hne rfl).elim
        · exact ⟨⟨rfl, rfl⟩, rfl⟩
        · exact (hne rfl).elim
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        left; exact ⟨by simp, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩⟩
    have hres_10_nz1 : setResolvent ax10 nz1 (z, true) = nz0 := by
      ext ⟨⟨w, a⟩, b⟩
      simp only [setResolvent_eq_union, ax10, nz0, nz1, Finset.mem_union, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (⟨hne, ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩⟩ | ⟨hne, ⟨⟨rfl, rfl⟩, rfl⟩⟩)
        · exact ⟨⟨rfl, rfl⟩, rfl⟩
        · exact (hne rfl).elim
        · exact (hne rfl).elim
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        left; exact ⟨by simp, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
    -- Helper: from `{nz1}` reach `{nz0, nz1}` in space `s + 2` (peak 3).
    have hfrom_nz1 : ∀ {ms1 : List _}, (nConfigLTS Φ (s + 2)).MTr ∅ ms1 {nz1} →
        ∃ ms2, (nConfigLTS Φ (s + 2)).MTr ∅ ms2 {nz0, nz1} := by
      intro ms1 hm1
      have hsub : ({nz0, nz1} : Finset (SetClause (V × Bool))) ⊆
          insert nz0 (insert ax10 {nz1}) := by
        intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.1 hx']
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hcard2 : (insert ax10 ({nz1} : Finset (SetClause (V × Bool)))).card ≤ s + 2 := by
        have h2 := Finset.card_insert_le ax10 ({nz1} : Finset (SetClause (V × Bool)))
        simp only [Finset.card_singleton] at h2
        omega
      have hcard3 :
          (insert nz0 (insert ax10 ({nz1} : Finset (SetClause (V × Bool))))).card ≤ s + 2 := by
        have h1 := Finset.card_insert_le nz0 (insert ax10 ({nz1} : Finset (SetClause (V × Bool))))
        have h2 := Finset.card_insert_le ax10 ({nz1} : Finset (SetClause (V × Bool)))
        simp only [Finset.card_singleton] at h2
        omega
      obtain ⟨ms_er, hms_er⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := s + 2) hsub hcard3
      refine ⟨ms1 ++ .download ax10 :: .infer ax10 nz1 (z, true) :: ms_er,
        Cslib.LTS.MTr.comp _ hm1 ?_⟩
      refine .stepL ⟨.download hax10, hcard2⟩ ?_
      refine .stepL ⟨hres_10_nz1 ▸ NConfigStep.infer (z, true) (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_singleton_self _)
        (fun l hl => by rw [Finset.mem_singleton.1 hl]), hcard3⟩ hms_er
    -- Classify `c₀` into `{nz0}`, `{nz1}`, or `{¬z_0, ¬z_1}`.
    by_cases h0 : ((z, false), false) ∈ c₀
    · by_cases h1' : ((z, true), false) ∈ c₀
      · have hc0_eq : c₀ = {((z, false), false), ((z, true), false)} := by
          ext l; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hl; rcases hc₀_lits l hl with h | ⟨hf, hT⟩
            · exact (Finset.notMem_empty l h).elim
            · rcases Finset.mem_insert.1 hT with hzf | hzt
              · exact Or.inl (Prod.ext hzf hf)
              · exact Or.inr (Prod.ext (Finset.mem_singleton.1 hzt) hf)
          · rintro (rfl | rfl)
            · exact h0
            · exact h1'
        rw [hc0_eq] at hm_c0
        set pairC : SetClause (V × Bool) := {((z, false), false), ((z, true), false)}
        have hcard2 : (insert ax01 ({pairC} : Finset (SetClause (V × Bool)))).card ≤ s + 2 := by
          have h2 := Finset.card_insert_le ax01 ({pairC} : Finset (SetClause (V × Bool)))
          simp only [Finset.card_singleton] at h2
          omega
        have hcard3 :
            (insert nz1 (insert ax01 ({pairC} : Finset (SetClause (V × Bool))))).card ≤ s + 2 := by
          have h1 := Finset.card_insert_le nz1
            (insert ax01 ({pairC} : Finset (SetClause (V × Bool))))
          have h2 := Finset.card_insert_le ax01 ({pairC} : Finset (SetClause (V × Bool)))
          simp only [Finset.card_singleton] at h2
          omega
        obtain ⟨ms_er, hms_er⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := s + 2)
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self nz1 _)) hcard3
        have hm_nz1 : (nConfigLTS Φ (s + 2)).MTr ∅ _ {nz1} :=
          Cslib.LTS.MTr.comp _ hm_c0
            (.stepL ⟨.download hax01, hcard2⟩
              (.stepL ⟨hres_01_pair ▸ NConfigStep.infer (z, false) (Finset.mem_insert_self _ _)
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
                (fun l hl => by
                  rcases Finset.mem_insert.1 hl with rfl | hl'
                  · rfl
                  · rw [Finset.mem_singleton.1 hl']), hcard3⟩ hms_er))
        obtain ⟨ms2, hm2⟩ := hfrom_nz1 hm_nz1
        exact hfrom_pair hm2
      · have hc0_eq : c₀ = nz0 := by
          ext l; simp only [nz0, Finset.mem_singleton]
          constructor
          · intro hl; rcases hc₀_lits l hl with h | ⟨hf, hT⟩
            · exact (Finset.notMem_empty l h).elim
            · rcases Finset.mem_insert.1 hT with hzf | hzt
              · exact Prod.ext hzf hf
              · have heq : l = ((z, true), false) := Prod.ext (Finset.mem_singleton.1 hzt) hf
                exact (h1' (heq ▸ hl)).elim
          · rintro rfl; exact h0
        rw [hc0_eq] at hm_c0
        have hsub : ({nz0, nz1} : Finset (SetClause (V × Bool))) ⊆
            insert nz1 (insert ax01 {nz0}) := by
          intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · rw [Finset.mem_singleton.1 hx']; exact Finset.mem_insert_self _ _
        have hcard2 : (insert ax01 ({nz0} : Finset (SetClause (V × Bool)))).card ≤ s + 2 := by
          have h2 := Finset.card_insert_le ax01 ({nz0} : Finset (SetClause (V × Bool)))
          simp only [Finset.card_singleton] at h2
          omega
        have hcard3 :
            (insert nz1 (insert ax01 ({nz0} : Finset (SetClause (V × Bool))))).card ≤ s + 2 := by
          have h1 := Finset.card_insert_le nz1 (insert ax01 ({nz0} : Finset (SetClause (V × Bool))))
          have h2 := Finset.card_insert_le ax01 ({nz0} : Finset (SetClause (V × Bool)))
          simp only [Finset.card_singleton] at h2
          omega
        obtain ⟨ms_er, hms_er⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := s + 2)
          hsub hcard3
        refine hfrom_pair (Cslib.LTS.MTr.comp _ hm_c0
          (.stepL ⟨.download hax01, hcard2⟩
            (.stepL ⟨hres_01_nz0 ▸ NConfigStep.infer (z, false) (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _)
              (fun l hl => by rw [Finset.mem_singleton.1 hl]), hcard3⟩ hms_er)))
    · have hc0_eq : c₀ = nz1 := by
        ext l; simp only [nz1, Finset.mem_singleton]
        constructor
        · intro hl; rcases hc₀_lits l hl with h | ⟨hf, hT⟩
          · exact (Finset.notMem_empty l h).elim
          · rcases Finset.mem_insert.1 hT with hzf | hzt
            · have heq : l = ((z, false), false) := Prod.ext hzf hf
              exact (h0 (heq ▸ hl)).elim
            · exact Prod.ext (Finset.mem_singleton.1 hzt) hf
        · rintro rfl
          obtain ⟨l', hl'⟩ := Finset.nonempty_iff_ne_empty.2 hc₀_emp
          rcases hc₀_lits l' hl' with h | ⟨hf, hT⟩
          · exact (Finset.notMem_empty l' h).elim
          · rcases Finset.mem_insert.1 hT with hzf | hzt
            · have heq : l' = ((z, false), false) := Prod.ext hzf hf
              exact (h0 (heq ▸ hl')).elim
            · have heq : l' = ((z, true), false) := Prod.ext (Finset.mem_singleton.1 hzt) hf
              exact heq ▸ hl'
      rw [hc0_eq] at hm_c0
      obtain ⟨ms2, hm2⟩ := hfrom_nz1 hm_c0
      exact hfrom_pair hm2

/-- **Theorem `thm:upper-peb-nres-space` Part 2**: for every finite acyclic digraph `G` with sink
`z`, `N-CS(Peb_G[⊕]) ≤ 2 * Rev(G, z) + 4`. -/
theorem nClauseSpace_pebXor_le {G : Digraph V} (hG : WellFounded G.Adj) (z : V) :
    nClauseSpace (pebXor G z) ≤ 2 * persistentReversiblePebblingPrice G z + 4 :=
  nClauseSpace_le (nRefutableInSpace_pebXor_le hG z)

end PebXorUpperBound

end Papers.arxiv_2608_06443
