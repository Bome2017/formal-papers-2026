module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kusper, "Subsumption-Free
   Private-Pivot Learning in Resolvable Network-Based SAT Solving", arXiv:2609.34880,
   https://arxiv.org/abs/2609.34880, DOI: https://doi.org/10.4204/EPTCS.452.3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34880.TokenDistribution

/-!
# Private-Pivot Learning, Subsumption Freedom, Soundness, and Refinement

This module formalizes the core theoretical results of Section 4 of `arXiv:2609.34880`:

- The private-pivot white tail construction `privatePivotTail` ($B_{\mathrm{new}}$) and its
  representation via private witnesses.
- The $C$-Falsified Private-Pivot Complement Lemma (`privatePivotTail_subset_sdiff`) and the
  Subsumption-Free Private-Pivot Theorem (`not_white_subsumes_privatePivotTail`).
- Binary reach resolution (`Reach.resolve`), inductive resolution derivations
  (`ResolutionDeriv`), and the private-pivot resolution chain construction
  (`resolutionDeriv_privatePivotTail`), proving soundness without subsumption.
- The Strict White Refinement Theorem (`strict_white_refinement`) and Token-Distribution
  Elimination Corollary (`not_mem_dnf_addWhiteTails_singleton`).
- Productivity of active token distributions (`exists_nonSubsumed_privatePivot_of_isActive`),
  Snapshot Decide-or-Refine (`snapshot_decide_or_refine`), and the concrete counterexample
  (`exists_terminal_and_active_privatePivot`) showing that terminal SAT witnesses and active
  new-reach generation are not mutually exclusive.
- The unit-generation characterization (`privatePivotTail_eq_singleton_iff`,
  `privatePivotTail_unit_pair_witness`, `exists_nonUnit_privatePivotTail_of_unit_config`), the
  lost-private heuristic (`insert_mem_dnf_insert_iff`), and the partial-DNF update counterexample.

## Main declarations

- `Papers.arxiv_2609_34880.privatePivotTail`,
  `Papers.arxiv_2609_34880.privatePivotTail_subset_sdiff`,
  `Papers.arxiv_2609_34880.not_white_subsumes_privatePivotTail`
- `Papers.arxiv_2609_34880.Reach.ofClause`, `Papers.arxiv_2609_34880.Reach.resolve`,
  `Papers.arxiv_2609_34880.ResolutionDeriv`,
  `Papers.arxiv_2609_34880.resolutionDeriv_privatePivotTail`
- `Papers.arxiv_2609_34880.strict_white_refinement`,
  `Papers.arxiv_2609_34880.not_mem_dnf_addWhiteTails_singleton`,
  `Papers.arxiv_2609_34880.exists_nonSubsumed_privatePivot_of_isActive`,
  `Papers.arxiv_2609_34880.snapshot_decide_or_refine`,
  `Papers.arxiv_2609_34880.not_terminal_and_forall_blackBlocked`,
  `Papers.arxiv_2609_34880.not_forall_blackBlocked_and_active`,
  `Papers.arxiv_2609_34880.exists_terminal_and_active_privatePivot`
- `Papers.arxiv_2609_34880.privatePivotTail_eq_singleton_iff`,
  `Papers.arxiv_2609_34880.exists_nonUnit_privatePivotTail_of_unit_config`,
  `Papers.arxiv_2609_34880.insert_mem_dnf_insert_iff`

## Source correspondence

- `rn_subsumption_free_draft_v4.0.tex`, Section 3, Section 4: Complement Lemma, Subsumption-Free
  Private-Pivot Theorem, Private-pivot soundness without subsumption, Strict White Refinement,
  Token-distribution elimination, Snapshot active distributions are productive, Snapshot
  decide-or-refine, Unit generation, and Exploratory DNF-control observations.

## Formalization Notes

- In Theorem "Snapshot decide-or-refine" (Section 4, lines 332–335), the text states that one
  snapshot-based iteration satisfies "exactly one" of the three outcomes (terminal SAT, all
  black-blocked UNSAT, or at least one non-subsumed new white reach). While all-black-blocked is
  disjoint from both other outcomes, a single snapshot can simultaneously have a terminal token
  distribution and an active token distribution generating a non-subsumed white reach (verified
  in `exists_terminal_and_active_privatePivot`).
-/

@[expose] public section

namespace Papers.arxiv_2609_34880

/-! ### 1. Private-Pivot White Tail, Complement Lemma, and Non-Subsumption -/

section PrivatePivotTail

variable {V : Type*} [DecidableEq V]

/-- The private-pivot white tail `B_new = ((⋃_{g ∈ G} B_{j(g)}) ∪ H) \ G` constructed from a
`C`-falsified mixed reach `(G, H)` and private-witness map `witness : V → Finset V`. -/
def privatePivotTail (G H : Finset V) (witness : V → Finset V) : Finset V :=
  ((G.biUnion witness) ∪ H) \ G

lemma privatePivotTail_def (G H : Finset V) (witness : V → Finset V) :
    privatePivotTail G H witness = ((G.biUnion witness) ∪ H) \ G := rfl

@[simp, grind =]
theorem mem_privatePivotTail_iff {G H : Finset V} {witness : V → Finset V} {x : V} :
    x ∈ privatePivotTail G H witness ↔ ((∃ g ∈ G, x ∈ witness g) ∨ x ∈ H) ∧ x ∉ G := by
  simp [privatePivotTail_def]

/-- Whenever `G` and `H` are disjoint and `H` is non-empty, `privatePivotTail G H witness` contains
`H` and is therefore non-empty. -/
theorem subset_privatePivotTail_of_disjoint {G H : Finset V} {witness : V → Finset V}
    (hdisj : Disjoint G H) : H ⊆ privatePivotTail G H witness := by
  intro x hxH
  exact mem_privatePivotTail_iff.mpr ⟨Or.inr hxH, Finset.disjoint_right.mp hdisj hxH⟩

/-- Whenever `G` and `H` are disjoint and `H` is non-empty, `privatePivotTail G H witness` contains
`H` and is therefore non-empty. -/
theorem privatePivotTail_nonempty {G H : Finset V} {witness : V → Finset V}
    (hH : H.Nonempty) (hdisj : Disjoint G H) :
    (privatePivotTail G H witness).Nonempty :=
  hH.mono (subset_privatePivotTail_of_disjoint hdisj)

/-- Under the private-witness condition `witness g ∩ C = {g}` with `G ⊆ C` and `Disjoint G H`,
`privatePivotTail G H witness` equals `H ∪ ⋃_{g ∈ G} (witness g \ {g})`. -/
theorem privatePivotTail_eq_union_biUnion_erase {C G H : Finset V} {witness : V → Finset V}
    (hGC : G ⊆ C) (hdisj : Disjoint G H)
    (hwit : ∀ g ∈ G, witness g ∩ C = {g}) :
    privatePivotTail G H witness = H ∪ G.biUnion (fun g ↦ (witness g).erase g) := by
  ext x
  simp only [mem_privatePivotTail_iff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · rintro ⟨⟨g, hgG, hxg⟩ | hxH, hxG⟩
    · refine Or.inr ⟨g, hgG, fun h ↦ hxG (h ▸ hgG), hxg⟩
    · exact Or.inl hxH
  · rintro (hxH | ⟨g, hgG, hxg_ne, hxg⟩)
    · exact ⟨Or.inr hxH, Finset.disjoint_right.mp hdisj hxH⟩
    · refine ⟨Or.inl ⟨g, hgG, hxg⟩, fun hxG ↦ ?_⟩
      have hx_inter : x ∈ witness g ∩ C := Finset.mem_inter.mpr ⟨hxg, hGC hxG⟩
      rw [hwit g hgG, Finset.mem_singleton] at hx_inter
      exact hxg_ne hx_inter

/-- If `H ⊆ U` and every `witness g ⊆ U`, then `privatePivotTail G H witness ⊆ U`. -/
theorem privatePivotTail_subset_of_subset {U G H : Finset V} {witness : V → Finset V}
    (hHU : H ⊆ U) (hwU : ∀ g ∈ G, witness g ⊆ U) :
    privatePivotTail G H witness ⊆ U := by
  intro x hx
  rcases (mem_privatePivotTail_iff.mp hx).1 with ⟨g, hgG, hxg⟩ | hxH
  · exact hwU g hgG hxg
  · exact hHU hxH

/-- **Lemma (C-Falsified Private-Pivot Complement).** If `(G, H)` is a `C`-falsified mixed reach
in `N`, and `witness` assigns to each `g ∈ G` a white tail `witness g ∈ N.whiteTails` with
`witness g ∩ C = {g}`, then `B_new ⊆ N.varUniverse \ C` (in particular, `B_new ∩ C = ∅`). -/
theorem privatePivotTail_subset_sdiff {N : ResolvableNetwork V} {C G H : Finset V}
    {witness : V → Finset V} (hGH : Reach.mixed G H ∈ N.reaches)
    (hfals : (Reach.mixed G H).IsCFalsified C)
    (hwit : ∀ g ∈ G, witness g ∈ N.whiteTails ∧ witness g ∩ C = {g}) :
    privatePivotTail G H witness ⊆ N.varUniverse \ C := by
  have hvalid := N.valid_of_mem_reaches (.mixed G H) hGH
  have hHU : H ⊆ N.varUniverse := N.subset_varUniverse_of_mem_subnetworks hvalid.2.1
  have hHdisj : H ∩ C = ∅ := (Reach.isCFalsified_mixed_iff.mp hfals).2
  rw [Finset.subset_sdiff]
  refine ⟨privatePivotTail_subset_of_subset hHU
      (fun g hg ↦ N.subset_varUniverse_of_mem_whiteTails (hwit g hg).1), ?_⟩
  rw [Finset.disjoint_left]
  intro x hx hxC
  obtain ⟨hmem, hxG⟩ := mem_privatePivotTail_iff.mp hx
  rcases hmem with ⟨g, hgG, hxg⟩ | hxH
  · have hx_inter : x ∈ witness g ∩ C := Finset.mem_inter.mpr ⟨hxg, hxC⟩
    rw [(hwit g hgG).2, Finset.mem_singleton] at hx_inter
    exact hxG (hx_inter ▸ hgG)
  · have hx_inter : x ∈ H ∩ C := Finset.mem_inter.mpr ⟨hxH, hxC⟩
    rw [hHdisj] at hx_inter
    exact Finset.notMem_empty _ hx_inter

/-- Disjointness corollary of the complement lemma: `privatePivotTail G H witness` is disjoint from
`C` whenever `(G, H)` is `C`-falsified and `witness` satisfies the private-witness condition. -/
theorem disjoint_privatePivotTail {N : ResolvableNetwork V} {C G H : Finset V}
    {witness : V → Finset V} (hGH : Reach.mixed G H ∈ N.reaches)
    (hfals : (Reach.mixed G H).IsCFalsified C)
    (hwit : ∀ g ∈ G, witness g ∈ N.whiteTails ∧ witness g ∩ C = {g}) :
    Disjoint (privatePivotTail G H witness) C :=
  (Finset.subset_sdiff.mp (privatePivotTail_subset_sdiff hGH hfals hwit)).2

/-- **Theorem (Subsumption-Free Private-Pivot).** Under the hypotheses of the complement lemma
with `C ∈ N.dnf`, no old white reach `(Source, B_i)` of `N` subsumes `(Source, B_new)`. -/
theorem not_white_subsumes_privatePivotTail {N : ResolvableNetwork V} {C G H : Finset V}
    {witness : V → Finset V} (hC : C ∈ N.dnf) (hGH : Reach.mixed G H ∈ N.reaches)
    (hfals : (Reach.mixed G H).IsCFalsified C)
    (hwit : ∀ g ∈ G, witness g ∈ N.whiteTails ∧ witness g ∩ C = {g})
    {B : Finset V} (hB : B ∈ N.whiteTails) :
    ¬ (Reach.white B).Subsumes (Reach.white (privatePivotTail G H witness)) := by
  rw [Reach.white_subsumes_white_iff]
  intro hsub
  obtain ⟨x, hx⟩ := isTransversal_of_mem_dnf hC B hB
  rw [Finset.mem_inter] at hx
  exact Finset.disjoint_left.mp (disjoint_privatePivotTail hGH hfals hwit) (hsub hx.2) hx.1

end PrivatePivotTail

/-! ### 2. Reach Resolution and Soundness Without Subsumption -/

section Resolution

variable {V : Type*}

/-- Constructs a `Reach V` from negative and positive literal sets `(neg, pos)`. -/
def Reach.ofClause (neg pos : Finset V) : Reach V :=
  if neg.Nonempty then
    if pos.Nonempty then .mixed neg pos else .black neg
  else
    if pos.Nonempty then .white pos else .empty

lemma Reach.ofClause_def (neg pos : Finset V) :
    Reach.ofClause neg pos =
      if neg.Nonempty then
        if pos.Nonempty then .mixed neg pos else .black neg
      else
        if pos.Nonempty then .white pos else .empty := rfl

@[simp]
theorem Reach.ofClause_empty_left {pos : Finset V} (hpos : pos.Nonempty) :
    Reach.ofClause ∅ pos = .white pos := by
  simp [Reach.ofClause_def, hpos]

@[simp]
theorem Reach.ofClause_nonempty {neg pos : Finset V} (hneg : neg.Nonempty) (hpos : pos.Nonempty) :
    Reach.ofClause neg pos = .mixed neg pos := by
  simp [Reach.ofClause_def, hneg, hpos]

@[simp]
theorem Reach.negLits_ofClause (neg pos : Finset V) :
    (Reach.ofClause neg pos).negLits = neg := by
  rw [Reach.ofClause_def]
  split_ifs with hneg hpos <;> simp_all

@[simp]
theorem Reach.posLits_ofClause (neg pos : Finset V) :
    (Reach.ofClause neg pos).posLits = pos := by
  rw [Reach.ofClause_def]
  split_ifs with hneg hpos <;> simp_all

@[simp]
theorem Reach.eval_ofClause (α : V → Bool) (neg pos : Finset V) :
    (Reach.ofClause neg pos).eval α =
      decide ((∃ a ∈ neg, α a = false) ∨ (∃ b ∈ pos, α b = true)) := by
  simp [Reach.eval_def]

variable [DecidableEq V]

/-- Binary reach resolution of `r₁` and `r₂` on pivot `p` (`p ∈ r₁.negLits` and
`p ∈ r₂.posLits`). -/
def Reach.resolve (r₁ r₂ : Reach V) (p : V) : Reach V :=
  Reach.ofClause (r₁.negLits.erase p ∪ r₂.negLits) (r₁.posLits ∪ r₂.posLits.erase p)

lemma Reach.resolve_def (r₁ r₂ : Reach V) (p : V) :
    r₁.resolve r₂ p =
      Reach.ofClause (r₁.negLits.erase p ∪ r₂.negLits) (r₁.posLits ∪ r₂.posLits.erase p) := rfl

/-- Binary reach resolution is sound with respect to Boolean clause evaluation. -/
theorem Reach.eval_resolve_of_eval {r₁ r₂ : Reach V} {p : V} {α : V → Bool}
    (h₁ : r₁.eval α = true) (h₂ : r₂.eval α = true) :
    (r₁.resolve r₂ p).eval α = true := by
  rw [Reach.resolve_def, Reach.eval_ofClause, decide_eq_true_iff]
  rw [Reach.eval_eq_true_iff] at h₁ h₂
  by_cases hαp : α p = true
  · rcases h₁ with ⟨a, ha, hαa⟩ | ⟨b, hb, hαb⟩
    · have hap : a ≠ p := fun heq ↦ by simp [heq, hαp] at hαa
      exact Or.inl ⟨a, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hap, ha⟩), hαa⟩
    · exact Or.inr ⟨b, Finset.mem_union_left _ hb, hαb⟩
  · have hαp_false : α p = false := Bool.eq_false_iff.mpr hαp
    rcases h₂ with ⟨a, ha, hαa⟩ | ⟨b, hb, hαb⟩
    · exact Or.inl ⟨a, Finset.mem_union_right _ ha, hαa⟩
    · have hbp : b ≠ p := fun heq ↦ by simp [heq, hαp_false] at hαb
      exact Or.inr ⟨b, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hbp, hb⟩), hαb⟩

/-- Inductive predicate of reaches derivable from a resolvable network `N` by a finite sequence of
non-tautological binary reach-resolution steps. -/
inductive ResolutionDeriv (N : ResolvableNetwork V) : Reach V → Prop where
  | base {r : Reach V} : r ∈ N.reaches → ResolutionDeriv N r
  | resolve {r₁ r₂ : Reach V} {p : V} :
      ResolutionDeriv N r₁ → ResolutionDeriv N r₂ →
      p ∈ r₁.negLits → p ∈ r₂.posLits →
      Disjoint (r₁.negLits.erase p ∪ r₂.negLits) (r₁.posLits ∪ r₂.posLits.erase p) →
      ResolutionDeriv N (r₁.resolve r₂ p)

/-- Soundness of resolution derivations: every derived reach evaluates to `true` under every
satisfying assignment of `N`. -/
theorem ResolutionDeriv.eval_eq_true {N : ResolvableNetwork V} {r : Reach V}
    (hd : ResolutionDeriv N r) {α : V → Bool} (hN : N.eval α = true) :
    r.eval α = true := by
  induction hd with
  | base hr => exact (ResolvableNetwork.eval_eq_true_iff.mp hN) _ hr
  | resolve _ _ _ _ _ ih₁ ih₂ => exact Reach.eval_resolve_of_eval ih₁ ih₂

/-- **Private-pivot chain construction.** Given a mixed reach `(G, H)` in `N` and private
witnesses `witness g ∈ N.whiteTails` (`witness g ∩ C = {g}` for all `g ∈ G`), the white reach
`(Source, privatePivotTail G H witness)` is derivable from `N` by a finite sequence of binary
reach-resolution steps (one per pivot `g ∈ G`), regardless of whether `H ∩ C = ∅` or whether
`privatePivotTail G H witness` is subsumed. -/
theorem resolutionDeriv_privatePivotTail {N : ResolvableNetwork V} {C G H : Finset V}
    {witness : V → Finset V} (hGH : Reach.mixed G H ∈ N.reaches)
    (hwit : ∀ g ∈ G, witness g ∈ N.whiteTails ∧ witness g ∩ C = {g}) :
    ResolutionDeriv N (Reach.white (privatePivotTail G H witness)) := by
  have hvalid := N.valid_of_mem_reaches (.mixed G H) hGH
  have hGne : G.Nonempty := N.nonempty_of_mem_subnetworks G hvalid.1
  have hHne : H.Nonempty := N.nonempty_of_mem_subnetworks H hvalid.2.1
  have hGH_disj : Disjoint G H := hvalid.2.2
  have hGC : G ⊆ C := by
    intro g hgG
    have hg_inter : g ∈ witness g ∩ C := by
      rw [(hwit g hgG).2]
      exact Finset.mem_singleton_self g
    exact (Finset.mem_inter.mp hg_inter).2
  have hstep : ∀ S : Finset V, S ⊆ G →
      ResolutionDeriv N (Reach.ofClause (G \ S) (H ∪ S.biUnion (fun x ↦ witness x \ G))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have h0 : Reach.ofClause (G \ ∅) (H ∪ (∅ : Finset V).biUnion fun x ↦ witness x \ G) =
          Reach.mixed G H := by
        simp [hGne, hHne]
      rw [h0]
      exact ResolutionDeriv.base hGH
    | insert g S hgS ih =>
      intro hSG
      have hgG : g ∈ G := hSG (Finset.mem_insert_self g S)
      have hS_sub : S ⊆ G := fun x hx ↦ hSG (Finset.mem_insert_of_mem hx)
      have hderiv_prev := ih hS_sub
      have hw_deriv : ResolutionDeriv N (Reach.white (witness g)) :=
        ResolutionDeriv.base (ResolvableNetwork.mem_whiteTails_iff.mp (hwit g hgG).1)
      have hg_neg :
          g ∈ (Reach.ofClause (G \ S) (H ∪ S.biUnion (fun x ↦ witness x \ G))).negLits := by
        rw [Reach.negLits_ofClause]
        exact Finset.mem_sdiff.mpr ⟨hgG, hgS⟩
      have hg_pos : g ∈ (Reach.white (witness g)).posLits := by
        rw [Reach.posLits_white]
        have hg_inter : g ∈ witness g ∩ C := by
          rw [(hwit g hgG).2]
          exact Finset.mem_singleton_self g
        exact (Finset.mem_inter.mp hg_inter).1
      have hw_erase_eq : (witness g).erase g = witness g \ G := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_sdiff]
        refine ⟨fun ⟨hyne, hyw⟩ ↦ ⟨hyw, fun hyG ↦ ?_⟩,
          fun ⟨hyw, hyG⟩ ↦ ⟨fun h ↦ hyG (h ▸ hgG), hyw⟩⟩
        have hy_inter : y ∈ witness g ∩ C := Finset.mem_inter.mpr ⟨hyw, hGC hyG⟩
        rw [(hwit g hgG).2, Finset.mem_singleton] at hy_inter
        exact hyne hy_inter
      have hneg_eq :
          (Reach.ofClause (G \ S) (H ∪ S.biUnion (fun x ↦ witness x \ G))).negLits.erase g ∪
            (Reach.white (witness g)).negLits = G \ insert g S := by
        rw [Reach.negLits_ofClause, Reach.negLits_white, Finset.union_empty]
        ext y
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
        tauto
      have hpos_eq :
          (Reach.ofClause (G \ S) (H ∪ S.biUnion (fun x ↦ witness x \ G))).posLits ∪
            ((Reach.white (witness g)).posLits).erase g =
            H ∪ (insert g S).biUnion (fun x ↦ witness x \ G) := by
        rw [Reach.posLits_ofClause, Reach.posLits_white, hw_erase_eq, Finset.biUnion_insert]
        ext y
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
        constructor
        · rintro ((hyH | ⟨x, hxS, hyx⟩) | ⟨hyw, hyG⟩)
          · exact Or.inl hyH
          · exact Or.inr (Or.inr ⟨x, hxS, hyx⟩)
          · exact Or.inr (Or.inl ⟨hyw, hyG⟩)
        · rintro (hyH | (⟨hyw, hyG⟩ | ⟨x, hxS, hyx⟩))
          · exact Or.inl (Or.inl hyH)
          · exact Or.inr ⟨hyw, hyG⟩
          · exact Or.inl (Or.inr ⟨x, hxS, hyx⟩)
      have hdisj : Disjoint
          ((Reach.ofClause (G \ S) (H ∪ S.biUnion (fun x ↦ witness x \ G))).negLits.erase g ∪
            (Reach.white (witness g)).negLits)
          ((Reach.ofClause (G \ S) (H ∪ S.biUnion (fun x ↦ witness x \ G))).posLits ∪
            ((Reach.white (witness g)).posLits).erase g) := by
        rw [hneg_eq, hpos_eq, Finset.disjoint_left]
        intro y hy_neg hy_pos
        have hyG : y ∈ G := (Finset.mem_sdiff.mp hy_neg).1
        rcases Finset.mem_union.mp hy_pos with hyH | hyU
        · exact Finset.disjoint_left.mp hGH_disj hyG hyH
        · obtain ⟨x, _, hyx⟩ := Finset.mem_biUnion.mp hyU
          exact (Finset.mem_sdiff.mp hyx).2 hyG
      have hres := ResolutionDeriv.resolve hderiv_prev hw_deriv hg_neg hg_pos hdisj
      rw [Reach.resolve_def, hneg_eq, hpos_eq] at hres
      exact hres
  have hfinal := hstep G Finset.Subset.rfl
  have htail_eq : H ∪ G.biUnion (fun x ↦ witness x \ G) = privatePivotTail G H witness := by
    ext y
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff, mem_privatePivotTail_iff]
    constructor
    · rintro (hyH | ⟨g, hgG, hyw, hyG⟩)
      · exact ⟨Or.inr hyH, Finset.disjoint_right.mp hGH_disj hyH⟩
      · exact ⟨Or.inl ⟨g, hgG, hyw⟩, hyG⟩
    · rintro ⟨⟨g, hgG, hyw⟩ | hyH, hyG⟩
      · exact Or.inr ⟨g, hgG, hyw, hyG⟩
      · exact Or.inl hyH
  have htail_ne : (privatePivotTail G H witness).Nonempty :=
    privatePivotTail_nonempty hHne hGH_disj
  rw [Finset.sdiff_self, htail_eq, Reach.ofClause_empty_left htail_ne] at hfinal
  exact hfinal

/-- **Lemma (Private-pivot soundness without subsumption).** Every private-pivot white reach
obtained by resolving a mixed reach `(G, H)` of `N` against private witnesses
`witness g ∈ N.whiteTails` (`witness g ∩ C = {g}`) is a logical consequence of `N`, regardless of
whether it is subsumed or whether `H ∩ C = ∅`. -/
theorem privatePivotTail_entails {N : ResolvableNetwork V} {C G H : Finset V}
    {witness : V → Finset V} (hGH : Reach.mixed G H ∈ N.reaches)
    (hwit : ∀ g ∈ G, witness g ∈ N.whiteTails ∧ witness g ∩ C = {g}) :
    PropositionalLogic.Entails N.toPropFormula
      (Reach.white (privatePivotTail G H witness)).toPropFormula := by
  rw [N.entails_reach_iff]
  intro α hα
  exact (resolutionDeriv_privatePivotTail hGH hwit).eval_eq_true hα

/-- **Lemma (Private-pivot satisfiability preservation without subsumption).** Adjoining a
private-pivot white reach obtained from reaches of `N` preserves satisfiability, regardless of
whether it is subsumed or whether `H ∩ C = ∅`. -/
theorem addWhiteTails_singleton_privatePivot_isSatisfiable_iff
    {N : ResolvableNetwork V} {C G H : Finset V} {witness : V → Finset V}
    (hGH : Reach.mixed G H ∈ N.reaches)
    (hwit : ∀ g ∈ G, witness g ∈ N.whiteTails ∧ witness g ∩ C = {g}) :
    let Bnew := privatePivotTail G H witness
    (N.addWhiteTails {Bnew} (fun B hB ↦ by
      rw [Finset.mem_singleton] at hB
      subst hB
      have hvalid := N.valid_of_mem_reaches (.mixed G H) hGH
      exact privatePivotTail_nonempty
        (N.nonempty_of_mem_subnetworks H hvalid.2.1) hvalid.2.2)).IsSatisfiable ↔
      N.IsSatisfiable := by
  intro Bnew
  refine N.addWhiteTails_isSatisfiable_iff _ fun B hB α hα ↦ ?_
  rw [Finset.mem_singleton] at hB
  subst hB
  exact (resolutionDeriv_privatePivotTail hGH hwit).eval_eq_true hα

/-! ### 3. Strict White Refinement, Elimination, Productivity, and Decide-or-Refine -/

/-- **Theorem (Strict White Refinement).** Let `F_{W_t}` be the old white abstraction of `N`.
If `B_new` is generated from a `C`-falsified mixed reach of `N` with `C ∈ N.dnf`, then
`N ⊨ ⋁_{b ∈ B_new} b` while `F_{W_t} ⊭ ⋁_{b ∈ B_new} b`. -/
theorem strict_white_refinement {N : ResolvableNetwork V} {C G H : Finset V}
    {witness : V → Finset V} (hC : C ∈ N.dnf) (hGH : Reach.mixed G H ∈ N.reaches)
    (hfals : (Reach.mixed G H).IsCFalsified C)
    (hwit : ∀ g ∈ G, witness g ∈ N.whiteTails ∧ witness g ∩ C = {g}) :
    let Bnew := privatePivotTail G H witness
    PropositionalLogic.Entails N.toPropFormula (Reach.white Bnew).toPropFormula ∧
      ¬ PropositionalLogic.Entails N.whiteFormula (Reach.white Bnew).toPropFormula := by
  intro Bnew
  refine ⟨privatePivotTail_entails hGH hwit, ?_⟩
  rw [PropositionalLogic.entails_iff_eval]
  push Not
  refine ⟨valOfSet C, ?_, ?_⟩
  · rw [N.propEval_whiteFormula_eq_true_iff]
    intro B hB
    obtain ⟨b, hb⟩ := isTransversal_of_mem_dnf hC B hB
    rw [Finset.mem_inter] at hb
    exact ⟨b, hb.2, valOfSet_eq_true_iff.mpr hb.1⟩
  · rw [Reach.propEval_toPropFormula, ne_eq, Reach.eval_white_eq_true_iff]
    push Not
    intro b hb
    rw [ne_eq, valOfSet_eq_true_iff]
    exact Finset.disjoint_left.mp (disjoint_privatePivotTail hGH hfals hwit) hb

/-- **Corollary (Token-distribution elimination).** After adding `(Source, B_new)` to `N`, the
generating token distribution `C` is no longer in `(N ∪ {(Source, B_new)}).dnf`. -/
theorem not_mem_dnf_addWhiteTails_singleton {N : ResolvableNetwork V} {C G H : Finset V}
    {witness : V → Finset V} (hGH : Reach.mixed G H ∈ N.reaches)
    (hfals : (Reach.mixed G H).IsCFalsified C)
    (hwit : ∀ g ∈ G, witness g ∈ N.whiteTails ∧ witness g ∩ C = {g}) :
    let Bnew := privatePivotTail G H witness
    C ∉ (N.addWhiteTails {Bnew} (fun B hB ↦ by
      rw [Finset.mem_singleton] at hB
      subst hB
      have hvalid := N.valid_of_mem_reaches (.mixed G H) hGH
      exact privatePivotTail_nonempty
        (N.nonempty_of_mem_subnetworks H hvalid.2.1) hvalid.2.2)).dnf := by
  intro Bnew hC'
  rw [ResolvableNetwork.mem_dnf_iff] at hC'
  have hmem : Bnew ∈ (N.addWhiteTails {Bnew} (fun B hB ↦ by
      rw [Finset.mem_singleton] at hB
      subst hB
      have hvalid := N.valid_of_mem_reaches (.mixed G H) hGH
      exact privatePivotTail_nonempty
        (N.nonempty_of_mem_subnetworks H hvalid.2.1) hvalid.2.2)).whiteTails := by
    simp
  obtain ⟨x, hx⟩ := hC'.1 Bnew hmem
  rw [Finset.mem_inter] at hx
  exact Finset.disjoint_left.mp (disjoint_privatePivotTail hGH hfals hwit) hx.2 hx.1

/-- **Theorem (Snapshot active distributions are productive).** In a snapshot `N` with no empty
reach `(Source, Sink)`, every active `C ∈ N.dnf` yields a `C`-falsified mixed reach and a
non-empty private-pivot white tail `B_new ⊆ N.varUniverse \ C` derivable from `N` that is not
subsumed by any old white reach of `N`. -/
theorem exists_nonSubsumed_privatePivot_of_isActive {N : ResolvableNetwork V}
    (hnoempty : Reach.empty ∉ N.reaches) {C : Finset V} (hC : C ∈ N.dnf)
    (hact : N.IsActive C) :
    ∃ (G H : Finset V) (witness : V → Finset V),
      Reach.mixed G H ∈ N.reaches ∧
      (Reach.mixed G H).IsCFalsified C ∧
      (∀ g ∈ G, witness g ∈ N.whiteTails ∧ witness g ∩ C = {g}) ∧
      (privatePivotTail G H witness).Nonempty ∧
      privatePivotTail G H witness ⊆ N.varUniverse \ C ∧
      ResolutionDeriv N (Reach.white (privatePivotTail G H witness)) ∧
      ∀ B ∈ N.whiteTails,
        ¬ (Reach.white B).Subsumes (Reach.white (privatePivotTail G H witness)) := by
  classical
  obtain ⟨G, H, hGH, hfals⟩ := N.exists_mixed_isCFalsified_of_isActive hnoempty hC hact
  have hGC : G ⊆ C := (Reach.isCFalsified_mixed_iff.mp hfals).1
  have hwit_exists : ∀ g ∈ G, ∃ B ∈ N.whiteTails, B ∩ C = {g} :=
    fun g hg ↦ private_witness_of_mem_dnf hC (hGC hg)
  let witness : V → Finset V := fun g ↦
    if hg : g ∈ G then (hwit_exists g hg).choose else ∅
  have hwit : ∀ g ∈ G, witness g ∈ N.whiteTails ∧ witness g ∩ C = {g} := by
    intro g hg
    dsimp only [witness]
    rw [dite_eq_left_of_eq_true (eq_true hg)]
    exact (hwit_exists g hg).choose_spec
  have hvalid := N.valid_of_mem_reaches (.mixed G H) hGH
  exact ⟨G, H, witness, hGH, hfals, hwit,
    privatePivotTail_nonempty (N.nonempty_of_mem_subnetworks H hvalid.2.1) hvalid.2.2,
    privatePivotTail_subset_sdiff hGH hfals hwit,
    resolutionDeriv_privatePivotTail hGH hwit,
    fun B hB ↦ not_white_subsumes_privatePivotTail hC hGH hfals hwit hB⟩

/-- **Theorem (Snapshot decide-or-refine).** In a snapshot `N` with no empty reach, either:
(1) some `C ∈ N.dnf` is terminal (witnessing SAT),
(2) every `C ∈ N.dnf` is black-blocked (witnessing UNSAT), or
(3) some active `C ∈ N.dnf` generates a non-empty private-pivot white reach `(Source, B_new)`
contained in `N.varUniverse`, derivable from `N`, and not subsumed by any old white reach. -/
theorem snapshot_decide_or_refine {N : ResolvableNetwork V}
    (hnoempty : Reach.empty ∉ N.reaches) :
    (∃ C ∈ N.dnf, N.IsTerminal C) ∨
    (∀ C ∈ N.dnf, N.IsBlackBlocked C) ∨
    (∃ C ∈ N.dnf, N.IsActive C ∧
      ∃ Bnew : Finset V,
        Bnew.Nonempty ∧ Bnew ⊆ N.varUniverse ∧
        ResolutionDeriv N (Reach.white Bnew) ∧
        ∀ B ∈ N.whiteTails, ¬ (Reach.white B).Subsumes (Reach.white Bnew)) := by
  by_cases hterm : ∃ C ∈ N.dnf, N.IsTerminal C
  · exact Or.inl hterm
  · by_cases hbb : ∀ C ∈ N.dnf, N.IsBlackBlocked C
    · exact Or.inr (Or.inl hbb)
    · push Not at hterm hbb
      obtain ⟨C, hC, hnotbb⟩ := hbb
      have hact : N.IsActive C := ⟨hterm C hC, hnotbb⟩
      obtain ⟨G, H, witness, _, _, _, hne, hsub, hderiv, hnonsub⟩ :=
        exists_nonSubsumed_privatePivot_of_isActive hnoempty hC hact
      exact Or.inr (Or.inr ⟨C, hC, hact, privatePivotTail G H witness, hne,
        hsub.trans Finset.sdiff_subset, hderiv, hnonsub⟩)

/-- Mutual exclusion of the SAT and UNSAT decision outcomes: no snapshot can both have a
terminal token distribution in `N.dnf` and have every distribution in `N.dnf` black-blocked. -/
theorem not_terminal_and_forall_blackBlocked {N : ResolvableNetwork V} :
    ¬ ((∃ C ∈ N.dnf, N.IsTerminal C) ∧ (∀ C ∈ N.dnf, N.IsBlackBlocked C)) := by
  rintro ⟨⟨C, hC, hterm⟩, hbb⟩
  exact N.not_isBlackBlocked_of_isTerminal hterm (hbb C hC)

/-- Mutual exclusion of the UNSAT decision outcome and the active-refinement outcome: no snapshot
can both have every distribution in `N.dnf` black-blocked and contain an active distribution in
`N.dnf`. -/
theorem not_forall_blackBlocked_and_active {N : ResolvableNetwork V} :
    ¬ ((∀ C ∈ N.dnf, N.IsBlackBlocked C) ∧ ∃ C ∈ N.dnf, N.IsActive C) := by
  rintro ⟨hbb, ⟨C, hC, hact⟩⟩
  exact hact.2 (hbb C hC)

/-- **Statement discrepancy witness for Theorem "Snapshot decide-or-refine" (Section 4).**
On a valid snapshot with no empty reach (`W = {{0, 1}}`, `M = {({0}, {2})}`, `B = ∅` over
`Fin 3`), a terminal SAT witness (`C = {1}`) and an active token distribution (`C = {0}`)
yielding a non-subsumed private-pivot white reach (`B_new = {1, 2}`) coexist simultaneously; thus
outcomes (1) and (3) of the theorem are not mutually exclusive. -/
theorem exists_terminal_and_active_privatePivot :
    ∃ N : ResolvableNetwork (Fin 3),
      Reach.empty ∉ N.reaches ∧
      (∃ C ∈ N.dnf, N.IsTerminal C) ∧
      (∃ C ∈ N.dnf, N.IsActive C) ∧
      (∃ Bnew : Finset (Fin 3),
        Bnew.Nonempty ∧ Bnew ⊆ N.varUniverse ∧
        ResolutionDeriv N (Reach.white Bnew) ∧
        ∀ B ∈ N.whiteTails, ¬ (Reach.white B).Subsumes (Reach.white Bnew)) := by
  let N : ResolvableNetwork (Fin 3) :=
    { subnetworks := {{0, 1}, {0}, {2}}
      reaches := {Reach.white {0, 1}, Reach.mixed {0} {2}}
      nonempty_of_mem_subnetworks := fun S hS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl <;> simp
      valid_of_mem_reaches := fun r hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · simp
        · exact ⟨by simp, by simp, by decide⟩ }
  have hnoempty : Reach.empty ∉ N.reaches := by simp [N]
  have hW : N.whiteTails = {{0, 1}} := by
    ext B
    simp [N, ResolvableNetwork.mem_whiteTails_iff]
  have h0_dnf : ({0} : Finset (Fin 3)) ∈ N.dnf := by
    rw [ResolvableNetwork.mem_dnf_iff, hW, Finset.isMinimalTransversal_iff]
    refine ⟨fun B hB ↦ ?_, fun C' hssub htr ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hB]
      exact ⟨0, by simp⟩
    · rw [Finset.ssubset_singleton_iff] at hssub
      subst hssub
      obtain ⟨x, hx⟩ := htr {0, 1} (Finset.mem_singleton_self _)
      simp at hx
  have h1_dnf : ({1} : Finset (Fin 3)) ∈ N.dnf := by
    rw [ResolvableNetwork.mem_dnf_iff, hW, Finset.isMinimalTransversal_iff]
    refine ⟨fun B hB ↦ ?_, fun C' hssub htr ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hB]
      exact ⟨1, by simp⟩
    · rw [Finset.ssubset_singleton_iff] at hssub
      subst hssub
      obtain ⟨x, hx⟩ := htr {0, 1} (Finset.mem_singleton_self _)
      simp at hx
  have h1_term : N.IsTerminal {1} := by
    rw [ResolvableNetwork.isTerminal_iff_forall_not_isCFalsified]
    intro r hr
    simp only [N, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · rw [Reach.isCFalsified_white_iff]
      decide
    · rw [Reach.isCFalsified_mixed_iff]
      intro ⟨hsub, _⟩
      have h01 : (0 : Fin 3) ∈ ({1} : Finset (Fin 3)) := hsub (Finset.mem_singleton_self 0)
      simp at h01
  have h0_act : N.IsActive {0} := by
    rw [ResolvableNetwork.isActive_iff, ResolvableNetwork.isTerminal_iff_forall_not_isCFalsified,
      ResolvableNetwork.isBlackBlocked_iff]
    refine ⟨?_, ?_⟩
    · push Not
      refine ⟨Reach.mixed {0} {2}, by simp [N], ?_⟩
      rw [Reach.isCFalsified_mixed_iff]
      exact ⟨Finset.Subset.rfl, by decide⟩
    · rintro ⟨G, hG, _⟩
      rw [ResolvableNetwork.mem_blackHeads_iff] at hG
      simp [N] at hG
  obtain ⟨G, H, witness, _, _, _, hne, hsub, hderiv, hnonsub⟩ :=
    exists_nonSubsumed_privatePivot_of_isActive hnoempty h0_dnf h0_act
  exact ⟨N, hnoempty, ⟨{1}, h1_dnf, h1_term⟩, ⟨{0}, h0_dnf, h0_act⟩,
    privatePivotTail G H witness, hne, hsub.trans Finset.sdiff_subset, hderiv, hnonsub⟩

/-! ### 4. Unit Generation and Exploratory DNF-Control Observations -/

/-- **Unit generation characterization.** For a `C`-falsified mixed reach `(G, H)` (with
`H.Nonempty` and `Disjoint G H`) and private witnesses `witness g ∩ C = {g}`, the private-pivot
tail equals `{u}` if and only if `H = {u}` and `(witness g).erase g ⊆ {u}` for all `g ∈ G`. -/
theorem privatePivotTail_eq_singleton_iff {C G H : Finset V} {witness : V → Finset V} {u : V}
    (hHne : H.Nonempty) (hdisj : Disjoint G H) (hGC : G ⊆ C)
    (hwit : ∀ g ∈ G, witness g ∩ C = {g}) :
    privatePivotTail G H witness = {u} ↔ H = {u} ∧ ∀ g ∈ G, (witness g).erase g ⊆ {u} := by
  rw [privatePivotTail_eq_union_biUnion_erase hGC hdisj hwit]
  constructor
  · intro heq
    have hH_sub : H ⊆ {u} := Finset.subset_union_left.trans heq.le
    have hHu : H = {u} := by
      obtain ⟨x, hx⟩ := hHne
      have hxu : x = u := Finset.mem_singleton.mp (hH_sub hx)
      exact Finset.Subset.antisymm hH_sub (Finset.singleton_subset_iff.mpr (hxu ▸ hx))
    refine ⟨hHu, fun g hg x hx ↦ ?_⟩
    exact heq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg, hx⟩)
  · rintro ⟨rfl, hall⟩
    refine Finset.Subset.antisymm (Finset.union_subset Finset.Subset.rfl ?_)
      Finset.subset_union_left
    exact Finset.biUnion_subset.mpr hall

/-- **Unit-pair private witness pattern.** If `(G, {u})` is `C`-falsified (so `G ⊆ C` and
`u ∉ C`) and `{g, u} ∈ N.whiteTails` for every `g ∈ G`, then `fun g ↦ {g, u}` is a valid
private-witness assignment producing `privatePivotTail G {u} (fun g ↦ {g, u}) = {u}`. -/
theorem privatePivotTail_unit_pair_witness {N : ResolvableNetwork V} {C G : Finset V} {u : V}
    (hGu : Reach.mixed G {u} ∈ N.reaches) (hfals : (Reach.mixed G {u}).IsCFalsified C)
    (hpairs : ∀ g ∈ G, ({g, u} : Finset V) ∈ N.whiteTails) :
    (∀ g ∈ G, ({g, u} : Finset V) ∈ N.whiteTails ∧ ({g, u} : Finset V) ∩ C = {g}) ∧
      privatePivotTail G {u} (fun g ↦ {g, u}) = {u} := by
  have hGC : G ⊆ C := (Reach.isCFalsified_mixed_iff.mp hfals).1
  have huC : u ∉ C := by
    have hdisj := (Reach.isCFalsified_mixed_iff.mp hfals).2
    intro hu
    have hu_inter : u ∈ ({u} : Finset V) ∩ C :=
      Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, hu⟩
    rw [hdisj] at hu_inter
    exact Finset.notMem_empty _ hu_inter
  have hwit : ∀ g ∈ G, ({g, u} : Finset V) ∈ N.whiteTails ∧ ({g, u} : Finset V) ∩ C = {g} := by
    intro g hg
    refine ⟨hpairs g hg, ?_⟩
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hxC⟩ ↦ hx.elim id (fun h ↦ absurd (h ▸ hxC) huC),
      fun hx ↦ ⟨Or.inl hx, hx ▸ hGC hg⟩⟩
  have hvalid := N.valid_of_mem_reaches (.mixed G {u}) hGu
  refine ⟨hwit, ?_⟩
  rw [privatePivotTail_eq_singleton_iff (Finset.singleton_nonempty u) hvalid.2.2 hGC
      (fun g hg ↦ (hwit g hg).2)]
  refine ⟨rfl, fun g _ x hx ↦ ?_⟩
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  tauto

/-- **Non-unit alternative private-witness example.** Even when `(G, {u})` and `{g, u}` are
present so choosing `{g, u}` yields the unit `{u}`, another valid private witness choice for `C`
need not yield a unit: with `W = {{0, 1}, {0, 2}}`, `C = {0}`, and mixed reach `({0}, {1})`,
the witness `{0, 1}` gives the unit `{1}`, whereas `{0, 2}` gives `{1, 2}`. -/
theorem exists_nonUnit_privatePivotTail_of_unit_config :
    ∃ (N : ResolvableNetwork (Fin 3)) (C : Finset (Fin 3)) (w₁ w₂ : Fin 3 → Finset (Fin 3)),
      C ∈ N.dnf ∧
      Reach.mixed {0} {1} ∈ N.reaches ∧
      (Reach.mixed {0} {1}).IsCFalsified C ∧
      (∀ g ∈ ({0} : Finset (Fin 3)), w₁ g ∈ N.whiteTails ∧ w₁ g ∩ C = {g}) ∧
      (∀ g ∈ ({0} : Finset (Fin 3)), w₂ g ∈ N.whiteTails ∧ w₂ g ∩ C = {g}) ∧
      privatePivotTail {0} {1} w₁ = {1} ∧
      privatePivotTail {0} {1} w₂ = {1, 2} := by
  let N : ResolvableNetwork (Fin 3) :=
    { subnetworks := {{0, 1}, {0, 2}, {0}, {1}}
      reaches := {Reach.white {0, 1}, Reach.white {0, 2}, Reach.mixed {0} {1}}
      nonempty_of_mem_subnetworks := fun S hS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl <;> simp
      valid_of_mem_reaches := fun r hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · simp
        · simp
        · exact ⟨by simp, by simp, by decide⟩ }
  have hW : N.whiteTails = {{0, 1}, {0, 2}} := by
    ext B
    simp [N, ResolvableNetwork.mem_whiteTails_iff]
  have hC : ({0} : Finset (Fin 3)) ∈ N.dnf := by
    rw [ResolvableNetwork.mem_dnf_iff, hW, Finset.isMinimalTransversal_iff]
    refine ⟨fun E hE ↦ ?_, fun C' hssub htr ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl <;> exact ⟨0, by simp⟩
    · rw [Finset.ssubset_singleton_iff] at hssub
      subst hssub
      obtain ⟨x, hx⟩ := htr {0, 1} (by simp)
      simp at hx
  have hfals : (Reach.mixed {0} {1}).IsCFalsified ({0} : Finset (Fin 3)) := by
    rw [Reach.isCFalsified_mixed_iff]
    exact ⟨Finset.Subset.rfl, by decide⟩
  refine ⟨N, {0}, fun _ ↦ {0, 1}, fun _ ↦ {0, 2}, hC, by simp [N], hfals, ?_, ?_,
    by decide, by decide⟩
  · intro g hg
    rw [Finset.mem_singleton.mp hg, hW]
    exact ⟨by simp, by decide⟩
  · intro g hg
    rw [Finset.mem_singleton.mp hg, hW]
    exact ⟨by simp, by decide⟩

/-- **Lost-private heuristic characterization.** If `C ∈ dnf U W`, `Bnew ⊆ U`, `Bnew ∩ C = ∅`,
and `b ∈ Bnew`, then `insert b C ∈ dnf U (insert Bnew W)` if and only if every element `x ∈ C` has
a private witness `B ∈ W` (`B ∩ C = {x}`) avoiding `b`. -/
theorem insert_mem_dnf_insert_iff {U : Finset V} {W : Finset (Finset V)} {C Bnew : Finset V}
    {b : V} (hC : C ∈ dnf U W) (hBnewU : Bnew ⊆ U) (hdisj : Bnew ∩ C = ∅) (hb : b ∈ Bnew) :
    insert b C ∈ dnf U (insert Bnew W) ↔
      ∀ x ∈ C, ∃ B ∈ W, B ∩ C = {x} ∧ b ∉ B := by
  have hbC : b ∉ C := by
    intro hbC
    have hb_inter : b ∈ Bnew ∩ C := Finset.mem_inter.mpr ⟨hb, hbC⟩
    rw [hdisj] at hb_inter
    exact Finset.notMem_empty _ hb_inter
  have hCU : C ⊆ U := (mem_dnf_iff.mp hC).1
  have hWtr := isTransversal_of_mem_dnf hC
  have hins_sub : insert b C ⊆ U := Finset.insert_subset_iff.mpr ⟨hBnewU hb, hCU⟩
  have hins_tr : (insert Bnew W).IsTransversal (insert b C) := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hBW
    · exact ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_insert_self b C, hb⟩⟩
    · exact (hWtr B hBW).mono (Finset.inter_subset_inter_right (Finset.subset_insert b C))
  rw [mem_dnf_iff]
  constructor
  · rintro ⟨_, hmin⟩ x hxC
    have hx_ins : x ∈ insert b C := Finset.mem_insert_of_mem hxC
    have hnot := hmin.2 ((insert b C).erase x) (Finset.erase_ssubset hx_ins)
    rw [Finset.isTransversal_iff] at hnot
    push Not at hnot
    obtain ⟨B, hB_ins, hB_empty⟩ := hnot
    rcases Finset.mem_insert.mp hB_ins with hBeq | hBW
    · exfalso
      subst hBeq
      have hxne : b ≠ x := fun h ↦ hbC (h ▸ hxC)
      have hb_mem : b ∈ (insert b C).erase x ∩ B :=
        Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxne, Finset.mem_insert_self b C⟩, hb⟩
      rw [hB_empty] at hb_mem
      exact Finset.notMem_empty _ hb_mem
    · refine ⟨B, hBW, ?_, ?_⟩
      · ext y
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hyB, hyC⟩
          by_contra hyx
          have hy_mem : y ∈ (insert b C).erase x ∩ B :=
            Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, Finset.mem_insert_of_mem hyC⟩, hyB⟩
          rw [hB_empty] at hy_mem
          exact Finset.notMem_empty _ hy_mem
        · intro hyx
          subst hyx
          obtain ⟨z, hz⟩ := hWtr B hBW
          rw [Finset.mem_inter] at hz
          have hzx : z = y := by
            by_contra hne
            have hz_mem : z ∈ (insert b C).erase y ∩ B :=
              Finset.mem_inter.mpr
                ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem hz.1⟩, hz.2⟩
            rw [hB_empty] at hz_mem
            exact Finset.notMem_empty _ hz_mem
          exact hzx ▸ ⟨hz.2, hz.1⟩
      · intro hbB
        have hbx : b ≠ x := fun h ↦ hbC (h ▸ hxC)
        have hb_mem : b ∈ (insert b C).erase x ∩ B :=
          Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hbx, Finset.mem_insert_self b C⟩, hbB⟩
        rw [hB_empty] at hb_mem
        exact Finset.notMem_empty _ hb_mem
  · intro hall
    refine ⟨hins_sub, hins_tr, fun C' hC' hC'tr ↦ ?_⟩
    obtain ⟨y, hy_ins, hyC'⟩ := Finset.not_subset.mp (fun h ↦ hC'.not_subset h)
    rcases Finset.mem_insert.mp hy_ins with rfl | hyC
    · obtain ⟨z, hz⟩ := hC'tr Bnew (Finset.mem_insert_self Bnew W)
      rw [Finset.mem_inter] at hz
      have hz_ins := hC'.subset hz.1
      rcases Finset.mem_insert.mp hz_ins with rfl | hzC
      · exact hyC' hz.1
      · have hz_inter : z ∈ Bnew ∩ C := Finset.mem_inter.mpr ⟨hz.2, hzC⟩
        rw [hdisj] at hz_inter
        exact Finset.notMem_empty _ hz_inter
    · obtain ⟨B, hBW, hBC, hbB⟩ := hall y hyC
      obtain ⟨z, hz⟩ := hC'tr B (Finset.mem_insert_of_mem hBW)
      rw [Finset.mem_inter] at hz
      rcases Finset.mem_insert.mp (hC'.subset hz.1) with rfl | hzC
      · exact hbB hz.2
      · have hz_inter : z ∈ B ∩ C := Finset.mem_inter.mpr ⟨hz.2, hzC⟩
        rw [hBC, Finset.mem_singleton] at hz_inter
        exact hyC' (hz_inter ▸ hz.1)

/-- **Partial DNF update counterexample.** For `W = {{0, 1}}` and `B_new = {1, 2}` over
`U = {0, 1, 2}`, knowing only the partial DNF `{{0}}` is insufficient because `{1} ∈ dnf U W`
survives while `{0}` must expand to `{0, 2}` in `dnf U {{0, 1}, {1, 2}} = {{1}, {0, 2}}`. -/
theorem partial_dnf_update_counterexample :
    let U : Finset (Fin 3) := {0, 1, 2}
    let W : Finset (Finset (Fin 3)) := {{0, 1}}
    let Bnew : Finset (Fin 3) := {1, 2}
    ({0} : Finset (Fin 3)) ∈ dnf U W ∧
    ({1} : Finset (Fin 3)) ∈ dnf U W ∧
    ({1} : Finset (Fin 3)) ∈ dnf U (insert Bnew W) ∧
    ({0, 2} : Finset (Fin 3)) ∈ dnf U (insert Bnew W) ∧
    ({0} : Finset (Fin 3)) ∉ dnf U (insert Bnew W) ∧
    dnf U (insert Bnew W) = {{1}, {0, 2}} := by
  have h1_old : ({1} : Finset (Fin 3)) ∈ dnf {0, 1, 2} {{0, 1}} := by
    rw [mem_dnf_iff, Finset.isMinimalTransversal_iff]
    refine ⟨by decide, ⟨fun E hE ↦ ?_, fun C' hssub htr ↦ ?_⟩⟩
    · rw [Finset.mem_singleton.mp hE]; exact ⟨1, by simp⟩
    · rw [Finset.ssubset_singleton_iff] at hssub
      subst hssub
      obtain ⟨x, hx⟩ := htr {0, 1} (Finset.mem_singleton_self _)
      simp at hx
  have h1_new : ({1} : Finset (Fin 3)) ∈ dnf {0, 1, 2} (insert {1, 2} {{0, 1}}) := by
    rw [mem_dnf_iff, Finset.isMinimalTransversal_iff]
    refine ⟨by decide, ⟨fun E hE ↦ ?_, fun C' hssub htr ↦ ?_⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl <;> exact ⟨1, by simp⟩
    · rw [Finset.ssubset_singleton_iff] at hssub
      subst hssub
      obtain ⟨x, hx⟩ := htr {0, 1} (by simp)
      simp at hx
  have h02_new : ({0, 2} : Finset (Fin 3)) ∈ dnf {0, 1, 2} (insert {1, 2} {{0, 1}}) := by
    rw [mem_dnf_iff, Finset.isMinimalTransversal_iff]
    refine ⟨by decide, ⟨fun E hE ↦ ?_, fun C' hssub htr ↦ ?_⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl
      · exact ⟨2, by simp⟩
      · exact ⟨0, by simp⟩
    · have h01 : (C' ∩ {0, 1}).Nonempty := htr {0, 1} (by simp)
      have h12 : (C' ∩ {1, 2}).Nonempty := htr {1, 2} (by simp)
      have h1n : (1 : Fin 3) ∉ C' := fun h1 ↦ by
        have hsub := hssub.subset h1
        simp at hsub
      obtain ⟨x, hx⟩ := h01
      obtain ⟨y, hy⟩ := h12
      rw [Finset.mem_inter] at hx hy
      have hx0 : x = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.2 with rfl | rfl <;> tauto
      have hy2 : y = 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy.2 with rfl | rfl <;> tauto
      have h0C : (0 : Fin 3) ∈ C' := hx0 ▸ hx.1
      have h2C : (2 : Fin 3) ∈ C' := hy2 ▸ hy.1
      have hsub2 : ({0, 2} : Finset (Fin 3)) ⊆ C' := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact hssub.not_subset hsub2
  refine ⟨?_, h1_old, h1_new, h02_new, ?_, ?_⟩
  · rw [mem_dnf_iff, Finset.isMinimalTransversal_iff]
    refine ⟨by decide, ⟨fun E hE ↦ ?_, fun C' hssub htr ↦ ?_⟩⟩
    · rw [Finset.mem_singleton.mp hE]; exact ⟨0, by simp⟩
    · rw [Finset.ssubset_singleton_iff] at hssub
      subst hssub
      obtain ⟨x, hx⟩ := htr {0, 1} (Finset.mem_singleton_self _)
      simp at hx
  · intro h0
    rw [mem_dnf_iff] at h0
    have h12 : (({0} : Finset (Fin 3)) ∩ {1, 2}).Nonempty := h0.2.1 {1, 2} (by simp)
    revert h12
    decide
  · ext C
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hC
      rw [mem_dnf_iff, Finset.isMinimalTransversal_iff] at hC
      by_cases h1 : (1 : Fin 3) ∈ C
      · left
        exact Finset.Subset.antisymm
          (fun x hx ↦ by
            by_contra hx1
            have hsub : ({1} : Finset (Fin 3)) ⊂ C :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.singleton_subset_iff.mpr h1, fun heq ↦ hx1 (heq ▸ hx)⟩
            exact hC.2.2 {1} hsub (mem_dnf_iff.mp h1_new).2.1)
          (Finset.singleton_subset_iff.mpr h1)
      · right
        have h01 : (C ∩ {0, 1}).Nonempty := hC.2.1 {0, 1} (by simp)
        have h12 : (C ∩ {1, 2}).Nonempty := hC.2.1 {1, 2} (by simp)
        obtain ⟨x, hx⟩ := h01
        obtain ⟨y, hy⟩ := h12
        rw [Finset.mem_inter] at hx hy
        have hx0 : x = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx.2 with rfl | rfl <;> tauto
        have hy2 : y = 2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy.2 with rfl | rfl <;> tauto
        have hsub02 : ({0, 2} : Finset (Fin 3)) ⊆ C := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hx0 ▸ hx.1
          · exact hy2 ▸ hy.1
        by_contra hne
        have hssub : ({0, 2} : Finset (Fin 3)) ⊂ C :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub02, Ne.symm hne⟩
        exact hC.2.2 {0, 2} hssub (mem_dnf_iff.mp h02_new).2.1
    · rintro (rfl | rfl)
      · exact h1_new
      · exact h02_new

end Resolution

end Papers.arxiv_2609_34880
