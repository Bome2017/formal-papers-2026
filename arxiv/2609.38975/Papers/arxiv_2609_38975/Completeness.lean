module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borja Sierra Miranda, Yunsong Wang, and
   Lukas Zenger, "Proof Theory for Non-Contingency Logic", arXiv:2609.38975,
   https://arxiv.org/abs/2609.38975. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38975.ProofSearch

/-!
# Completeness of $\mathrm{NCL}_{\mathbf{G}}$ via Fair Proof-Search Trees

Formalization of the countermodel construction and semantic completeness of the labelled sequent
calculi $\mathrm{NCL}_{\mathbf{G}}$ over generalized path condition frame classes
`gpcFrameClass G`:
- Proof-search tree dichotomy `proofSearchTree_provable_or_nonAxiomBranch`: every proof-search tree
  for `σ` either yields a proof of `σ` or contains a non-axiom branch.
- Canonical countermodel construction `proofSearchTree_provable_or_falsifiable`: any non-axiom fair
  branch yields a Kripke countermodel in `gpcFrameClass G` falsifying the root sequent `σ`.
- Sequent completeness `sequent_completeness` and soundness-and-completeness equivalence
  `sequent_provable_iff_validOver` over countable infinite label types and countable propositional
  variable types.
- Formula completeness `formula_completeness`, equivalence `formula_provable_iff_validOver`, and
  specializations to all frames, reflexive, transitive, symmetric, $\mathbf{S4}$, and
  $\mathbf{S5}$ frames.

## Main declarations

- `proofSearchTree_provable_or_nonAxiomBranch`
- `proofSearchTree_provable_or_falsifiable`
- `sequent_completeness`
- `sequent_provable_iff_validOver`
- `formula_completeness`
- `formula_provable_iff_validOver`

## Source correspondence

- `Conference_Final_Version.tex` (Section 4,
  , Proposition `\ref{prop:proof-search}` and Theorem
  `\ref{thm:completeness}`): countermodel extraction from non-axiom fair branches and completeness
  of $\mathrm{NCL}_{\mathbf{G}}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_38975

universe u v w

/-! ### Proof-Search Tree Dichotomy -/

section TreeDichotomy

variable {V : Type v} {K : Type u}

private noncomputable def unprovChild {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (p : List Bool) (hp : T.inTree p) (hunp : ¬ Provable G (T.seq p))
    (step : RuleStep G (T.seq p)) (hstep : T.nodeStep p hp = some step) :
    { q : List Bool // (∃ b : Bool, q = p ++ [b]) ∧ T.inTree q ∧ ¬ Provable G (T.seq q) } := by
  classical
  by_cases hL : Provable G step.leftPremise
  · have hrc : step.hasRightChild = true := by
      by_contra hrc'
      have hrcF : step.hasRightChild = false := Bool.eq_false_iff.mpr hrc'
      exact hunp (step.provable_of_leftPremise hrcF hL)
    have hR : ¬ Provable G step.rightPremise := fun hR ↦
      hunp (step.provable_of_premises hL (fun _ ↦ hR))
    have hinR : T.inTree (p ++ [true]) :=
      (T.child_mem_true_iff p hp step hstep).mpr hrc
    have hseqR : T.seq (p ++ [true]) = step.rightPremise :=
      T.child_seq_true p hp step hstep hrc
    exact ⟨p ++ [true], ⟨true, rfl⟩, hinR, hseqR ▸ hR⟩
  · have hinL : T.inTree (p ++ [false]) := T.child_mem_false p hp step hstep
    have hseqL : T.seq (p ++ [false]) = step.leftPremise :=
      T.child_seq_false p hp step hstep
    exact ⟨p ++ [false], ⟨false, rfl⟩, hinL, hseqL ▸ hL⟩

/-- Every proof-search tree `T` for a sequent `σ` either establishes `Provable G σ` or contains
a finite or infinite non-axiom branch `b : SearchBranch T`. -/
theorem proofSearchTree_provable_or_nonAxiomBranch [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ) :
    Provable G σ ∨ ∃ b : SearchBranch T, ¬ b.IsAxiomBranch := by
  classical
  by_cases hprov : Provable G σ
  · exact Or.inl hprov
  · refine Or.inr ?_
    let Unprov : List Bool → Prop := fun p ↦ T.inTree p ∧ ¬ Provable G (T.seq p)
    by_cases hleaf : ∃ (p : List Bool) (hp : Unprov p), T.nodeStep p hp.1 = none
    · obtain ⟨leaf, ⟨hmem, hunp⟩, hnone⟩ := hleaf
      refine ⟨SearchBranch.finite leaf hmem hnone, fun hax ↦ ?_⟩
      exact hunp (provable_of_isInitial hax)
    · push Not at hleaf
      have hnext : ∀ q : {p : List Bool // Unprov p},
          { q' : {p : List Bool // Unprov p} // ∃ b : Bool, q'.1 = q.1 ++ [b] } := by
        rintro ⟨p, hp, hunp⟩
        cases hns : T.nodeStep p hp with
        | none => exact False.elim (hleaf p ⟨hp, hunp⟩ hns)
        | some step =>
          obtain ⟨q', hb, hin', hunp'⟩ := unprovChild T p hp hunp step hns
          exact ⟨⟨q', hin', hunp'⟩, hb⟩
      let state : ℕ → {p : List Bool // Unprov p} :=
        Nat.rec ⟨[], T.root_mem, T.root_seq.symm ▸ hprov⟩ (fun n s ↦ (hnext s).1)
      let path : ℕ → List Bool := fun n ↦ (state n).1
      have hroot : path 0 = [] := rfl
      have hstep : ∀ n : ℕ, ∃ b : Bool, path (n + 1) = path n ++ [b] :=
        fun n ↦ (hnext (state n)).2
      have hmem : ∀ n : ℕ, T.inTree (path n) := fun n ↦ (state n).2.1
      exact ⟨SearchBranch.infinite path hroot hstep hmem, id⟩

end TreeDichotomy

/-! ### Countermodel Construction from Non-Axiom Fair Branches -/

section CountermodelConstruction

variable {V : Type v} {K : Type u}

private def branchVars [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    (b : SearchBranch T) : Set V :=
  {x | ∃ i : ℕ, b.HasIndex i ∧ x ∈ (b.seqAt i).vars}

private def branchControl [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    (b : SearchBranch T) : Set (RelAtom V) :=
  {a | ∃ i : ℕ, b.HasIndex i ∧ a ∈ (b.seqAt i).control}

private def branchAnt [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    (b : SearchBranch T) : Set (LabelledFormula V K) :=
  {f | ∃ i : ℕ, b.HasIndex i ∧ f ∈ (b.seqAt i).ant}

private def branchSucc [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    (b : SearchBranch T) : Set (LabelledFormula V K) :=
  {f | ∃ i : ℕ, b.HasIndex i ∧ f ∈ (b.seqAt i).succ}

private lemma searchBranch_hasIndex_zero [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    (b : SearchBranch T) :
    b.HasIndex 0 := by
  cases b with
  | finite _ _ _ => exact Nat.zero_le _
  | infinite _ _ _ _ => trivial

private lemma searchBranch_seqAt_zero [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    (b : SearchBranch T) :
    b.seqAt 0 = σ := by
  cases b with
  | finite leaf _ _ =>
    rw [SearchBranch.seqAt_apply, SearchBranch.nodeAt_finite, List.take_zero]
    exact T.root_seq
  | infinite path hroot _ _ =>
    rw [SearchBranch.seqAt_apply, SearchBranch.nodeAt_infinite, hroot]
    exact T.root_seq

private lemma searchBranch_common_stage [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    {b : SearchBranch T} {i j : ℕ} (hi : b.HasIndex i) (hj : b.HasIndex j) :
    b.HasIndex (max i j) ∧
      (b.seqAt i).Preserves (b.seqAt (max i j)) ∧
      (b.seqAt j).Preserves (b.seqAt (max i j)) := by
  have hm : b.HasIndex (max i j) := by
    cases b with
    | finite _ _ _ => exact max_le hi hj
    | infinite _ _ _ _ => trivial
  exact ⟨hm, b.preserves_of_le (le_max_left i j) hm, b.preserves_of_le (le_max_right i j) hm⟩

private lemma not_bot_mem_branchAnt [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    {b : SearchBranch T} (hnax : ¬ b.IsAxiomBranch) (x : V) :
    ⟨x, .bot⟩ ∉ branchAnt b := by
  rintro ⟨i, hi, hx⟩
  exact hnax ((b.isAxiomBranch_iff_exists_isInitial).mpr
    ⟨i, hi, isInitial_iff.mpr (Or.inl ⟨x, hx⟩)⟩)

private lemma not_mem_branchAnt_and_branchSucc [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    {b : SearchBranch T} (hnax : ¬ b.IsAxiomBranch) (f : LabelledFormula V K) :
    ¬ (f ∈ branchAnt b ∧ f ∈ branchSucc b) := by
  rintro ⟨⟨i, hi, hfi⟩, ⟨j, hj, hfj⟩⟩
  obtain ⟨hm, hpi, hpj⟩ := searchBranch_common_stage hi hj
  exact hnax ((b.isAxiomBranch_iff_exists_isInitial).mpr
    ⟨max i j, hm, isInitial_iff.mpr (Or.inr ⟨f, hpi.2.1 hfi, hpj.2.2 hfj⟩)⟩)

private lemma mem_branchVars_of_mem_branchControl [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    {b : SearchBranch T} {a : RelAtom V} (ha : a ∈ branchControl b) :
    a.lhs ∈ branchVars b ∧ a.rhs ∈ branchVars b := by
  obtain ⟨i, hi, hai⟩ := ha
  exact ⟨⟨i, hi, control_lhs_mem_vars hai⟩, ⟨i, hi, control_rhs_mem_vars hai⟩⟩

private lemma label_mem_branchVars_of_mem_branchAnt [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    {b : SearchBranch T} {f : LabelledFormula V K} (hf : f ∈ branchAnt b) :
    f.label ∈ branchVars b := by
  obtain ⟨i, hi, hfi⟩ := hf
  exact ⟨i, hi, ant_label_mem_vars hfi⟩

private lemma label_mem_branchVars_of_mem_branchSucc [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    {b : SearchBranch T} {f : LabelledFormula V K} (hf : f ∈ branchSucc b) :
    f.label ∈ branchVars b := by
  obtain ⟨i, hi, hfi⟩ := hf
  exact ⟨i, hi, succ_label_mem_vars hfi⟩

private def branchCoreRel [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) :
    SetRel {x : V // x ∈ branchVars b} {x : V // x ∈ branchVars b} :=
  {p | RelAtom.mk p.1.1 p.2.1 ∈ branchControl b}

private lemma mem_branchCoreRel_iff [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) (x y : {x : V // x ∈ branchVars b}) :
    (x, y) ∈ branchCoreRel T b ↔ RelAtom.mk x.1 y.1 ∈ branchControl b := Iff.rfl

private lemma inducedRel_wordRel_mono [DecidableEq V]
    {σ₁ σ₂ : Sequent V K} (hp : σ₁.Preserves σ₂) (β : SetRel.PathWord)
    {u v : V} (hu₁ : u ∈ σ₁.vars) (hv₁ : v ∈ σ₁.vars)
    (hu₂ : u ∈ σ₂.vars) (hv₂ : v ∈ σ₂.vars)
    (h : (⟨u, hu₁⟩, ⟨v, hv₁⟩) ∈ σ₁.inducedRel.wordRel β) :
    (⟨u, hu₂⟩, ⟨v, hv₂⟩) ∈ σ₂.inducedRel.wordRel β := by
  induction β generalizing u hu₁ hu₂ with
  | nil =>
    rw [SetRel.wordRel_nil, SetRel.mem_id] at h ⊢
    exact Subtype.ext (Subtype.mk.inj h)
  | cons z γ ih =>
    rw [SetRel.wordRel_cons, SetRel.mem_comp] at h ⊢
    obtain ⟨w, huw, hwv⟩ := h
    have hw₂ : w.1 ∈ σ₂.vars := hp.vars_subset w.2
    refine ⟨⟨w.1, hw₂⟩, ?_, ih w.2 hw₂ hwv⟩
    cases z
    · rw [SetRel.letterRel_fwd, Sequent.mem_inducedRel_iff] at huw ⊢
      exact hp.1 huw
    · rw [SetRel.letterRel_bwd, SetRel.mem_inv, Sequent.mem_inducedRel_iff] at huw ⊢
      exact hp.1 huw

private lemma exists_stage_wordRel_of_mem_wordRel_branchCoreRel [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) (β : SetRel.PathWord) :
    ∀ x y : {x : V // x ∈ branchVars b},
      (x, y) ∈ (branchCoreRel T b).wordRel β →
      ∃ (i : ℕ) (_ : b.HasIndex i)
        (hx : x.1 ∈ (b.seqAt i).vars) (hy : y.1 ∈ (b.seqAt i).vars),
        (⟨x.1, hx⟩, ⟨y.1, hy⟩) ∈ (b.seqAt i).inducedRel.wordRel β := by
  induction β with
  | nil =>
    intro x y hxy
    rw [SetRel.wordRel_nil, SetRel.mem_id] at hxy
    subst hxy
    obtain ⟨i, hi, hxi⟩ := x.2
    refine ⟨i, hi, hxi, hxi, ?_⟩
    rw [SetRel.wordRel_nil, SetRel.mem_id]
  | cons z γ ih =>
    intro x y hxy
    rw [SetRel.wordRel_cons, SetRel.mem_comp] at hxy
    obtain ⟨u, hxu, huy⟩ := hxy
    obtain ⟨i₁, hi₁, hu₁, hy₁, hword₁⟩ := ih u y huy
    have hstep : ∃ i₀ : ℕ, b.HasIndex i₀ ∧
        ((z = .fwd ∧ RelAtom.mk x.1 u.1 ∈ (b.seqAt i₀).control) ∨
         (z = .bwd ∧ RelAtom.mk u.1 x.1 ∈ (b.seqAt i₀).control)) := by
      cases z with
      | fwd =>
        rw [SetRel.letterRel_fwd, mem_branchCoreRel_iff] at hxu
        obtain ⟨i₀, hi₀, ha⟩ := hxu
        exact ⟨i₀, hi₀, Or.inl ⟨rfl, ha⟩⟩
      | bwd =>
        rw [SetRel.letterRel_bwd, SetRel.mem_inv, mem_branchCoreRel_iff] at hxu
        obtain ⟨i₀, hi₀, ha⟩ := hxu
        exact ⟨i₀, hi₀, Or.inr ⟨rfl, ha⟩⟩
    obtain ⟨i₀, hi₀, (⟨rfl, ha⟩ | ⟨rfl, ha⟩)⟩ := hstep
    · obtain ⟨hm, hp₀, hp₁⟩ := searchBranch_common_stage hi₀ hi₁
      have hxm : x.1 ∈ (b.seqAt (max i₀ i₁)).vars :=
        hp₀.vars_subset (control_lhs_mem_vars ha)
      have hum : u.1 ∈ (b.seqAt (max i₀ i₁)).vars := hp₁.vars_subset hu₁
      have hym : y.1 ∈ (b.seqAt (max i₀ i₁)).vars := hp₁.vars_subset hy₁
      refine ⟨max i₀ i₁, hm, hxm, hym, ?_⟩
      rw [SetRel.wordRel_cons, SetRel.mem_comp]
      refine ⟨⟨u.1, hum⟩, ?_, inducedRel_wordRel_mono hp₁ γ hu₁ hy₁ hum hym hword₁⟩
      rw [SetRel.letterRel_fwd, Sequent.mem_inducedRel_iff]
      exact hp₀.1 ha
    · obtain ⟨hm, hp₀, hp₁⟩ := searchBranch_common_stage hi₀ hi₁
      have hxm : x.1 ∈ (b.seqAt (max i₀ i₁)).vars :=
        hp₀.vars_subset (control_rhs_mem_vars ha)
      have hum : u.1 ∈ (b.seqAt (max i₀ i₁)).vars := hp₁.vars_subset hu₁
      have hym : y.1 ∈ (b.seqAt (max i₀ i₁)).vars := hp₁.vars_subset hy₁
      refine ⟨max i₀ i₁, hm, hxm, hym, ?_⟩
      rw [SetRel.wordRel_cons, SetRel.mem_comp]
      refine ⟨⟨u.1, hum⟩, ?_, inducedRel_wordRel_mono hp₁ γ hu₁ hy₁ hum hym hword₁⟩
      rw [SetRel.letterRel_bwd, SetRel.mem_inv, Sequent.mem_inducedRel_iff]
      exact hp₀.1 ha

private lemma isGpcFrame_branchCoreRel [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) (hnax : ¬ b.IsAxiomBranch) :
    (branchCoreRel T b).IsGpcFrame (G : Set SetRel.PathWord) := by
  rw [SetRel.isGpcFrame_iff_forall_wordRel_subset]
  intro α hα ⟨x, y⟩ hxy
  obtain ⟨i, hi, hx, hy, hword⟩ :=
    exists_stage_wordRel_of_mem_wordRel_branchCoreRel T b α x y hxy
  have hlang : α ∈ (SetRel.PathGrammar.ofGpcSet (G : Set SetRel.PathWord)).lang [.fwd] :=
    Relation.ReflTransGen.single
      (SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, α⟩)
        (SetRel.PathGrammar.mem_ofGpcSet_iff.mpr ⟨α, hα, Or.inl rfl⟩))
  have hclose : RelAtom.mk x.1 y.1 ∈ (b.seqAt i).closeControl G :=
    (b.seqAt i).mem_closeControl_iff.mpr
      ⟨hx, hy, (b.seqAt i).mem_closeRel_iff.mpr ⟨α, hlang, hword⟩⟩
  rw [mem_branchCoreRel_iff]
  by_cases hsat : ControlSaturated G (b.seqAt i)
  · exact ⟨i, hi, hsat ▸ hclose⟩
  · obtain ⟨j, hij, hj, hsatj⟩ := (T.branch_isFair b hnax).1 i hi hsat
    have hclosej : RelAtom.mk x.1 y.1 ∈ (b.seqAt j).closeControl G :=
      (b.preserves_of_le hij hj).closeControl_subset G hclose
    exact ⟨j, hj, hsatj ▸ hclosej⟩

private abbrev counterWorld [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) : Type (max v w) :=
  ULift.{w} (Option {x : V // x ∈ branchVars b})

private def counterStar [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) : counterWorld.{u, v, w} T b :=
  ULift.up none

private def counterEmbed [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) (x : {x : V // x ∈ branchVars b}) :
    counterWorld.{u, v, w} T b :=
  ULift.up (some x)

private def counterWorldEquivSum [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) :
    counterWorld.{u, v, w} T b ≃ {x : V // x ∈ branchVars b} ⊕ PUnit.{1} where
  toFun w := match w.down with
    | some x => Sum.inl x
    | none => Sum.inr PUnit.unit
  invFun s := match s with
    | Sum.inl x => ULift.up (some x)
    | Sum.inr _ => ULift.up none
  left_inv w := by
    rcases w with ⟨_ | x⟩ <;> rfl
  right_inv s := by
    rcases s with x | ⟨⟩ <;> rfl

private def counterRel [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) :
    SetRel (counterWorld.{u, v, w} T b) (counterWorld.{u, v, w} T b) :=
  {p | (counterWorldEquivSum T b p.1, counterWorldEquivSum T b p.2) ∈
    (branchCoreRel T b).disjUnion (Set.univ : SetRel PUnit.{1} PUnit.{1})}

private lemma mem_counterRel_embed_iff [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) (x y : {x : V // x ∈ branchVars b}) :
    (counterEmbed.{u, v, w} T b x, counterEmbed.{u, v, w} T b y) ∈
      counterRel.{u, v, w} T b ↔
      RelAtom.mk x.1 y.1 ∈ branchControl b := by
  simp [counterRel, counterEmbed, counterWorldEquivSum, branchCoreRel]

private lemma eq_counterEmbed_of_mem_counterRel [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) (x : {x : V // x ∈ branchVars b})
    (z : counterWorld.{u, v, w} T b)
    (hz : (counterEmbed.{u, v, w} T b x, z) ∈ counterRel.{u, v, w} T b) :
    ∃ y : {x : V // x ∈ branchVars b},
      z = counterEmbed.{u, v, w} T b y ∧ RelAtom.mk x.1 y.1 ∈ branchControl b := by
  rcases z with ⟨_ | y⟩
  · simp [counterRel, counterEmbed, counterWorldEquivSum] at hz
  · exact ⟨y, rfl, (mem_counterRel_embed_iff.{u, v, w} T b x y).mp hz⟩

private lemma wordRel_pullback_equiv {X : Type*} {Y : Type*} (e : X ≃ Y)
    (R : SetRel Y Y) (β : SetRel.PathWord) (x₁ x₂ : X) :
    (x₁, x₂) ∈ SetRel.wordRel {p : X × X | (e p.1, e p.2) ∈ R} β ↔
      (e x₁, e x₂) ∈ R.wordRel β := by
  induction β generalizing x₁ with
  | nil =>
    rw [SetRel.wordRel_nil, SetRel.mem_id, SetRel.wordRel_nil, SetRel.mem_id]
    exact e.apply_eq_iff_eq.symm
  | cons z γ ih =>
    rw [SetRel.wordRel_cons, SetRel.mem_comp, SetRel.wordRel_cons, SetRel.mem_comp]
    constructor
    · rintro ⟨u, hxu, huy⟩
      refine ⟨e u, ?_, (ih u).mp huy⟩
      cases z <;> simpa using hxu
    · rintro ⟨v, hxv, hvx₂⟩
      refine ⟨e.symm v, ?_, ?_⟩
      · cases z
        · rw [SetRel.letterRel_fwd, Set.mem_ofPred_eq, e.apply_symm_apply]
          simpa using hxv
        · rw [SetRel.letterRel_bwd, SetRel.mem_inv, Set.mem_ofPred_eq, e.apply_symm_apply]
          simpa using hxv
      · rw [ih, e.apply_symm_apply]
        exact hvx₂

private lemma isGpcFrame_counterRel [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) (hnax : ¬ b.IsAxiomBranch) :
    (counterRel.{u, v, w} T b).IsGpcFrame (G : Set SetRel.PathWord) := by
  have hcore : (branchCoreRel T b).IsGpcFrame (G : Set SetRel.PathWord) :=
    isGpcFrame_branchCoreRel T b hnax
  have huniv : SetRel.IsGpcFrame (Set.univ : SetRel PUnit.{1} PUnit.{1})
      (G : Set SetRel.PathWord) := by
    rw [SetRel.isGpcFrame_iff_forall_wordRel_subset]
    intro α _
    exact SetRel.wordRel_univ_subset α
  have hsum : ((branchCoreRel T b).disjUnion (Set.univ : SetRel PUnit.{1} PUnit.{1})).IsGpcFrame
      (G : Set SetRel.PathWord) := by
    rw [SetRel.isGpcFrame_iff_forall_wordRel_subset]
    intro α hα ⟨s₁, s₂⟩ hs
    rw [SetRel.wordRel_disjUnion] at hs
    rcases s₁ with x₁ | u₁ <;> rcases s₂ with x₂ | u₂
    · rw [SetRel.inl_inl_mem_disjUnion] at hs ⊢
      exact (SetRel.isGpcFrame_iff_forall_wordRel_subset.mp hcore) α hα hs
    · exact absurd hs SetRel.not_inl_inr_mem_disjUnion
    · exact absurd hs SetRel.not_inr_inl_mem_disjUnion
    · rw [SetRel.inr_inr_mem_disjUnion] at hs ⊢
      exact (SetRel.isGpcFrame_iff_forall_wordRel_subset.mp huniv) α hα hs
  rw [SetRel.isGpcFrame_iff_forall_wordRel_subset]
  intro α hα ⟨w₁, w₂⟩ hw
  rw [counterRel, wordRel_pullback_equiv] at hw
  exact (SetRel.isGpcFrame_iff_forall_wordRel_subset.mp hsum) α hα hw

private def counterModel [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) : KripkeModel.{u, max v w} K where
  carrier := counterWorld.{u, v, w} T b
  nonempty := ⟨counterStar.{u, v, w} T b⟩
  rel := counterRel.{u, v, w} T b
  val k := {w | ∃ x : {x : V // x ∈ branchVars b},
    w = counterEmbed.{u, v, w} T b x ∧ ⟨x.1, .var k⟩ ∈ branchAnt b}

private lemma counterModel_mem_gpcFrameClass [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) (hnax : ¬ b.IsAxiomBranch) :
    (counterModel.{u, v, w} T b).toKripkeFrame ∈ (gpcFrameClass.{max v w} G : Set KripkeFrame) :=
  mem_gpcFrameClass_iff.mpr (isGpcFrame_counterRel T b hnax)

private noncomputable def counterAssignment [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) : V → (counterModel.{u, v, w} T b).carrier := by
  classical
  exact fun v ↦ if hv : v ∈ branchVars b then counterEmbed.{u, v, w} T b ⟨v, hv⟩
    else counterStar.{u, v, w} T b

private lemma counterAssignment_eq_embed [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) {v : V} (hv : v ∈ branchVars b) :
    counterAssignment.{u, v, w} T b v = counterEmbed.{u, v, w} T b ⟨v, hv⟩ :=
  dite_eq_left_of_eq_true (eq_true hv)

private lemma truth_lemma_aux [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) (hnax : ¬ b.IsAxiomBranch) (φ : NclFormula K) :
    (∀ (x : V) (hx : x ∈ branchVars b),
      ⟨x, φ⟩ ∈ branchAnt b →
        (counterModel.{u, v, w} T b).Forces (counterEmbed.{u, v, w} T b ⟨x, hx⟩) φ) ∧
    (∀ (x : V) (hx : x ∈ branchVars b),
      ⟨x, φ⟩ ∈ branchSucc b →
        ¬ (counterModel.{u, v, w} T b).Forces (counterEmbed.{u, v, w} T b ⟨x, hx⟩) φ) := by
  have hfair := T.branch_isFair b hnax
  let M : KripkeModel.{u, max v w} K := counterModel.{u, v, w} T b
  let emb : {x : V // x ∈ branchVars b} → M.carrier := counterEmbed.{u, v, w} T b
  change (∀ (x : V) (hx : x ∈ branchVars b), ⟨x, φ⟩ ∈ branchAnt b → M.Forces (emb ⟨x, hx⟩) φ) ∧
    (∀ (x : V) (hx : x ∈ branchVars b), ⟨x, φ⟩ ∈ branchSucc b → ¬ M.Forces (emb ⟨x, hx⟩) φ)
  induction φ with
  | bot =>
    refine ⟨?_, ?_⟩
    · intro x _ hmem
      exact absurd hmem (not_bot_mem_branchAnt hnax x)
    · intro x _ _
      exact NclFormula.forces_bot.not.mpr id
  | var k =>
    refine ⟨?_, ?_⟩
    · intro x hx hmem
      rw [NclFormula.forces_var]
      exact ⟨⟨x, hx⟩, rfl, hmem⟩
    · intro x hx hmem hforce
      rw [NclFormula.forces_var] at hforce
      obtain ⟨y, hy, hyant⟩ := hforce
      have hxy : (⟨x, hx⟩ : {v : V // v ∈ branchVars b}) = y := by
        simpa [emb, counterEmbed] using hy
      subst hxy
      exact not_mem_branchAnt_and_branchSucc hnax ⟨x, .var k⟩ ⟨hyant, hmem⟩
  | imp ψ χ ihψ ihχ =>
    refine ⟨?_, ?_⟩
    · intro x hx ⟨i, hi, hmem⟩
      rw [NclFormula.forces_imp]
      intro hψ
      have hsat : ∃ j ≥ i, b.HasIndex j ∧ LeftFormulaSaturated (b.seqAt j) ⟨x, ψ.imp χ⟩ := by
        by_cases hs : LeftFormulaSaturated (b.seqAt i) ⟨x, ψ.imp χ⟩
        · exact ⟨i, le_rfl, hi, hs⟩
        · exact hfair.2.1 i ⟨x, ψ.imp χ⟩ hi hmem hs
      obtain ⟨j, _, hj, hs⟩ := hsat
      rw [leftFormulaSaturated_imp] at hs
      rcases hs with hsucc | hant
      · exact False.elim (ihψ.2 x hx ⟨j, hj, hsucc⟩ hψ)
      · exact ihχ.1 x hx ⟨j, hj, hant⟩
    · intro x hx ⟨i, hi, hmem⟩ himp
      rw [NclFormula.forces_imp] at himp
      have hsat : ∃ j ≥ i, b.HasIndex j ∧ RightFormulaSaturated (b.seqAt j) ⟨x, ψ.imp χ⟩ := by
        by_cases hs : RightFormulaSaturated (b.seqAt i) ⟨x, ψ.imp χ⟩
        · exact ⟨i, le_rfl, hi, hs⟩
        · exact hfair.2.2 i ⟨x, ψ.imp χ⟩ hi hmem hs
      obtain ⟨j, _, hj, hs⟩ := hsat
      rw [rightFormulaSaturated_imp] at hs
      exact ihχ.2 x hx ⟨j, hj, hs.2⟩ (himp (ihψ.1 x hx ⟨j, hj, hs.1⟩))
  | nonCont ψ ihψ =>
    refine ⟨?_, ?_⟩
    · intro x hx ⟨i₀, hi₀, hmem⟩
      rw [NclFormula.forces_nonCont]
      by_contra hnot
      rw [not_or] at hnot
      obtain ⟨hnall, hnnone⟩ := hnot
      push Not at hnall hnnone
      obtain ⟨w₁, hw₁rel, hw₁nforce⟩ := hnall
      obtain ⟨w₂, hw₂rel, hw₂force⟩ := hnnone
      obtain ⟨y₁, rfl, ⟨i₁, hi₁, ha₁⟩⟩ :=
        eq_counterEmbed_of_mem_counterRel.{u, v, w} T b ⟨x, hx⟩ w₁ hw₁rel
      obtain ⟨y₂, rfl, ⟨i₂, hi₂, ha₂⟩⟩ :=
        eq_counterEmbed_of_mem_counterRel.{u, v, w} T b ⟨x, hx⟩ w₂ hw₂rel
      obtain ⟨hm₀₁, hp₀, hp₁⟩ := searchBranch_common_stage hi₀ hi₁
      obtain ⟨hm, hp₀₁, hp₂⟩ := searchBranch_common_stage hm₀₁ hi₂
      let m := max (max i₀ i₁) i₂
      have hmem_m : ⟨x, ψ.nonCont⟩ ∈ (b.seqAt m).ant := (hp₀.trans hp₀₁).2.1 hmem
      have ha₁_m : RelAtom.mk x y₁.1 ∈ (b.seqAt m).control := (hp₁.trans hp₀₁).1 ha₁
      have ha₂_m : RelAtom.mk x y₂.1 ∈ (b.seqAt m).control := hp₂.1 ha₂
      have hsat : ∃ j ≥ m, b.HasIndex j ∧ LeftFormulaSaturated (b.seqAt j) ⟨x, ψ.nonCont⟩ := by
        by_cases hs : LeftFormulaSaturated (b.seqAt m) ⟨x, ψ.nonCont⟩
        · exact ⟨m, le_rfl, hm, hs⟩
        · exact hfair.2.1 m ⟨x, ψ.nonCont⟩ hm hmem_m hs
      obtain ⟨j, hmj, hj, hs⟩ := hsat
      have ha₁_j : RelAtom.mk x y₁.1 ∈ (b.seqAt j).control :=
        (b.preserves_of_le hmj hj).1 ha₁_m
      have ha₂_j : RelAtom.mk x y₂.1 ∈ (b.seqAt j).control :=
        (b.preserves_of_le hmj hj).1 ha₂_m
      rw [leftFormulaSaturated_nonCont] at hs
      rcases hs with hant | hsucc
      · exact hw₁nforce (ihψ.1 y₁.1 y₁.2 ⟨j, hj, hant ⟨x, y₁.1⟩ ha₁_j rfl⟩)
      · exact ihψ.2 y₂.1 y₂.2 ⟨j, hj, hsucc ⟨x, y₂.1⟩ ha₂_j rfl⟩ hw₂force
    · intro x hx ⟨i, hi, hmem⟩ hforce
      rw [NclFormula.forces_nonCont] at hforce
      have hsat : ∃ j ≥ i, b.HasIndex j ∧
          RightFormulaSaturated (b.seqAt j) ⟨x, ψ.nonCont⟩ := by
        by_cases hs : RightFormulaSaturated (b.seqAt i) ⟨x, ψ.nonCont⟩
        · exact ⟨i, le_rfl, hi, hs⟩
        · exact hfair.2.2 i ⟨x, ψ.nonCont⟩ hi hmem hs
      obtain ⟨j, _, hj, hs⟩ := hsat
      rw [rightFormulaSaturated_nonCont] at hs
      obtain ⟨y, z, _, hxy, hxz, hyant, hzsucc⟩ := hs
      have hy : y ∈ branchVars b := ⟨j, hj, ant_label_mem_vars hyant⟩
      have hz : z ∈ branchVars b := ⟨j, hj, succ_label_mem_vars hzsucc⟩
      have hrely : (emb ⟨x, hx⟩, emb ⟨y, hy⟩) ∈ M.rel :=
        (mem_counterRel_embed_iff.{u, v, w} T b ⟨x, hx⟩ ⟨y, hy⟩).mpr ⟨j, hj, hxy⟩
      have hrelz : (emb ⟨x, hx⟩, emb ⟨z, hz⟩) ∈ M.rel :=
        (mem_counterRel_embed_iff.{u, v, w} T b ⟨x, hx⟩ ⟨z, hz⟩).mpr ⟨j, hj, hxz⟩
      have hyforce := ihψ.1 y hy ⟨j, hj, hyant⟩
      have hznforce := ihψ.2 z hz ⟨j, hj, hzsucc⟩
      rcases hforce with hall | hnone
      · exact hznforce (hall _ hrelz)
      · exact hnone _ hrely hyforce

private theorem falsifiableOver_of_nonAxiomBranch [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ)
    (b : SearchBranch T) (hnax : ¬ b.IsAxiomBranch) :
    σ.FalsifiableOver (gpcFrameClass.{max v w} G) := by
  rw [Sequent.falsifiableOver_iff]
  refine ⟨counterModel.{u, v, w} T b, counterModel_mem_gpcFrameClass.{u, v, w} T b hnax,
    counterAssignment.{u, v, w} T b, ?_, ?_, ?_⟩
  · intro a ha
    have ha0 : a ∈ (b.seqAt 0).control := (searchBranch_seqAt_zero b).symm ▸ ha
    have ha_branch : a ∈ branchControl b := ⟨0, searchBranch_hasIndex_zero b, ha0⟩
    obtain ⟨hl, hr⟩ := mem_branchVars_of_mem_branchControl ha_branch
    rw [counterAssignment_eq_embed.{u, v, w} T b hl, counterAssignment_eq_embed.{u, v, w} T b hr]
    exact (mem_counterRel_embed_iff.{u, v, w} T b ⟨a.lhs, hl⟩ ⟨a.rhs, hr⟩).mpr ha_branch
  · intro f hf
    have hf0 : f ∈ (b.seqAt 0).ant := (searchBranch_seqAt_zero b).symm ▸ hf
    have hf_branch : f ∈ branchAnt b := ⟨0, searchBranch_hasIndex_zero b, hf0⟩
    have hl : f.label ∈ branchVars b := label_mem_branchVars_of_mem_branchAnt hf_branch
    rw [counterAssignment_eq_embed.{u, v, w} T b hl]
    exact (truth_lemma_aux.{u, v, w} T b hnax f.formula).1 f.label hl hf_branch
  · intro g hg
    have hg0 : g ∈ (b.seqAt 0).succ := (searchBranch_seqAt_zero b).symm ▸ hg
    have hg_branch : g ∈ branchSucc b := ⟨0, searchBranch_hasIndex_zero b, hg0⟩
    have hl : g.label ∈ branchVars b := label_mem_branchVars_of_mem_branchSucc hg_branch
    rw [counterAssignment_eq_embed.{u, v, w} T b hl]
    exact (truth_lemma_aux.{u, v, w} T b hnax g.formula).2 g.label hl hg_branch

/-- Every proof-search tree `T` for a sequent `σ` either yields a proof `Provable G σ` or
exhibits a countermodel showing `σ.FalsifiableOver (gpcFrameClass G)`. -/
theorem proofSearchTree_provable_or_falsifiable [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ) :
    Provable G σ ∨ σ.FalsifiableOver (gpcFrameClass.{max v w} G) := by
  rcases proofSearchTree_provable_or_nonAxiomBranch T with hprov | ⟨b, hnax⟩
  · exact Or.inl hprov
  · exact Or.inr (falsifiableOver_of_nonAxiomBranch.{u, v, w} T b hnax)

end CountermodelConstruction

/-! ### Completeness of $\mathrm{NCL}_{\mathbf{G}}$ -/

section CompletenessTheorems

/-- **Sequent Completeness**: Every sequent `σ` over a countable infinite label type `V` and a
countable propositional variable type `K` that is valid over `gpcFrameClass G` is provable in
$\mathrm{NCL}_{\mathbf{G}}$. -/
theorem sequent_completeness {V : Type v} {K : Type u}
    [Countable V] [Infinite V] [DecidableEq V] [Countable K] [DecidableEq K]
    (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    σ.ValidOver (gpcFrameClass.{max v w} G) → Provable G σ := by
  intro hvalid
  obtain ⟨T⟩ := exists_proofSearchTree G σ
  rcases proofSearchTree_provable_or_falsifiable.{u, v, w} T with hprov | hfals
  · exact hprov
  · exact False.elim (hfals hvalid)

/-- **Soundness and Completeness for Sequents**: Over a countable infinite label type `V` and a
countable propositional variable type `K`, a sequent `σ` is provable in $\mathrm{NCL}_{\mathbf{G}}$
if and only if `σ` is valid over `gpcFrameClass G`. -/
theorem sequent_provable_iff_validOver {V : Type v} {K : Type u}
    [Countable V] [Infinite V] [DecidableEq V] [Countable K] [DecidableEq K]
    (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    Provable G σ ↔ σ.ValidOver (gpcFrameClass.{max v w} G) :=
  ⟨soundness G σ, sequent_completeness G σ⟩

/-- **Formula Completeness**: Every $\mathcal{L}_{\mathsf{NCL}}$-formula `φ` over a countable
propositional variable type `K` that is valid over `gpcFrameClass G` is provable in
$\mathrm{NCL}_{\mathbf{G}}$ as the singleton sequent `∅ ⊢ ∅ ⇒ 0 : φ`. -/
theorem formula_completeness {K : Type u} [Countable K] [DecidableEq K]
    (G : Finset SetRel.PathWord) (φ : NclFormula K) :
    φ.ValidOver (gpcFrameClass.{w} G) →
      Provable G (Sequent.mk (V := ℕ) ∅ ∅ {⟨0, φ⟩}) := by
  intro hvalid
  refine sequent_completeness.{u, 0, w} G (Sequent.mk ∅ ∅ {⟨0, φ⟩}) ?_
  intro M hM assignment _ _
  exact ⟨⟨0, φ⟩, Finset.mem_singleton_self _, hvalid M hM (assignment 0)⟩

/-- **Soundness and Completeness for Formulas**: Over a countable propositional variable type `K`,
the singleton sequent `∅ ⊢ ∅ ⇒ 0 : φ` is provable in $\mathrm{NCL}_{\mathbf{G}}$ if and only if
`φ` is valid over `gpcFrameClass G`. -/
theorem formula_provable_iff_validOver {K : Type u} [Countable K] [DecidableEq K]
    (G : Finset SetRel.PathWord) (φ : NclFormula K) :
    Provable G (Sequent.mk (V := ℕ) ∅ ∅ {⟨0, φ⟩}) ↔
      φ.ValidOver (gpcFrameClass.{w} G) := by
  constructor
  · intro hprov M hM w₀
    have hseq := soundness G (Sequent.mk (V := ℕ) ∅ ∅ {⟨0, φ⟩}) hprov
    obtain ⟨g, hg, hfg⟩ := hseq M hM (fun _ ↦ w₀) (by simp) (by simp)
    rw [Finset.mem_singleton] at hg
    subst hg
    exact hfg
  · exact formula_completeness G φ

/-- Completeness of $\mathrm{NCL}_{\emptyset}$ over the class of all Kripke frames. -/
theorem completeness_univ {K : Type u} [Countable K] [DecidableEq K] (φ : NclFormula K) :
    φ.ValidOver (Set.univ : Set KripkeFrame.{w}) →
      Provable (∅ : Finset SetRel.PathWord) (Sequent.mk (V := ℕ) ∅ ∅ {⟨0, φ⟩}) := by
  intro hvalid
  exact formula_completeness ∅ φ (by simpa [gpcFrameClass_empty] using hvalid)

/-- Completeness of $\mathrm{NCL}_{\{\varepsilon\}}$ over the class of reflexive Kripke frames. -/
theorem completeness_reflexive {K : Type u} [Countable K] [DecidableEq K] (φ : NclFormula K) :
    φ.ValidOver KripkeFrame.reflexiveFrames.{w} →
      Provable ({[]} : Finset SetRel.PathWord) (Sequent.mk (V := ℕ) ∅ ∅ {⟨0, φ⟩}) := by
  intro hvalid
  exact formula_completeness {[]} φ (by simpa [gpcFrameClass_singleton_nil] using hvalid)

/-- Completeness of $\mathrm{NCL}_{\{\mathrm{fwd}\,\mathrm{fwd}\}}$ over the class of transitive
Kripke frames. -/
theorem completeness_transitive {K : Type u} [Countable K] [DecidableEq K] (φ : NclFormula K) :
    φ.ValidOver KripkeFrame.transitiveFrames.{w} →
      Provable ({[.fwd, .fwd]} : Finset SetRel.PathWord)
        (Sequent.mk (V := ℕ) ∅ ∅ {⟨0, φ⟩}) := by
  intro hvalid
  exact formula_completeness {[.fwd, .fwd]} φ
    (by simpa [gpcFrameClass_singleton_fwd_fwd] using hvalid)

/-- Completeness of $\mathrm{NCL}_{\{\mathrm{bwd}\}}$ over the class of symmetric Kripke frames. -/
theorem completeness_symmetric {K : Type u} [Countable K] [DecidableEq K] (φ : NclFormula K) :
    φ.ValidOver KripkeFrame.symmetricFrames.{w} →
      Provable ({[.bwd]} : Finset SetRel.PathWord) (Sequent.mk (V := ℕ) ∅ ∅ {⟨0, φ⟩}) := by
  intro hvalid
  exact formula_completeness {[.bwd]} φ (by simpa [gpcFrameClass_singleton_bwd] using hvalid)

/-- Completeness of $\mathrm{NCL}_{\{\varepsilon, \mathrm{fwd}\,\mathrm{fwd}\}}$ over
$\mathbf{S4}$-frames. -/
theorem completeness_s4 {K : Type u} [Countable K] [DecidableEq K] (φ : NclFormula K) :
    φ.ValidOver KripkeFrame.s4Frames.{w} →
      Provable ({[], [.fwd, .fwd]} : Finset SetRel.PathWord)
        (Sequent.mk (V := ℕ) ∅ ∅ {⟨0, φ⟩}) := by
  intro hvalid
  exact formula_completeness {[], [.fwd, .fwd]} φ (by simpa [gpcFrameClass_s4] using hvalid)

/-- Completeness of $\mathrm{NCL}_{\{\varepsilon, \mathrm{fwd}\,\mathrm{fwd}, \mathrm{bwd}\}}$
over $\mathbf{S5}$-frames. -/
theorem completeness_s5 {K : Type u} [Countable K] [DecidableEq K] (φ : NclFormula K) :
    φ.ValidOver KripkeFrame.s5Frames.{w} →
      Provable ({[], [.fwd, .fwd], [.bwd]} : Finset SetRel.PathWord)
        (Sequent.mk (V := ℕ) ∅ ∅ {⟨0, φ⟩}) := by
  intro hvalid
  exact formula_completeness {[], [.fwd, .fwd], [.bwd]} φ
    (by simpa [gpcFrameClass_s5] using hvalid)

/-- **Formula Completeness (arbitrary label variable)**: For any countable infinite label type `V`,
fixed label `x : V`, and countable propositional variable type `K`, every
$\mathcal{L}_{\mathsf{NCL}}$-formula `φ` valid over `gpcFrameClass G` is provable in
$\mathrm{NCL}_{\mathbf{G}}$ as `∅ ⊢ ∅ ⇒ x : φ`. -/
theorem formula_completeness_on {V : Type v} {K : Type u}
    [Countable V] [Infinite V] [DecidableEq V] [Countable K] [DecidableEq K]
    (G : Finset SetRel.PathWord) (x : V) (φ : NclFormula K) :
    φ.ValidOver (gpcFrameClass.{max v w} G) →
      Provable G (Sequent.mk ∅ ∅ {⟨x, φ⟩}) := by
  intro hvalid
  refine sequent_completeness.{u, v, w} G (Sequent.mk ∅ ∅ {⟨x, φ⟩}) ?_
  intro M hM assignment _ _
  exact ⟨⟨x, φ⟩, Finset.mem_singleton_self _, hvalid M hM (assignment x)⟩

/-- Every generalized path condition frame class `gpcFrameClass G` is inhabited by a nontrivial
universal frame, ensuring semantic validity over `gpcFrameClass G` is non-vacuous. -/
theorem gpcFrameClass_nonempty (G : Finset SetRel.PathWord) :
    (gpcFrameClass.{w} G).Nonempty := by
  refine ⟨{ carrier := ULift.{w} (Fin 3), nonempty := ⟨ULift.up 0⟩, rel := Set.univ }, ?_⟩
  rw [mem_gpcFrameClass_iff, SetRel.isGpcFrame_iff_forall_wordRel_subset]
  intro α _
  exact SetRel.wordRel_univ_subset α

/-- Intended-domain non-vacuity witness: for every finite set `G` of generalized path conditions
and nonempty countable variable type `K`, the mirror-invariance equivalence
$\K\neg p \leftrightarrow \K p$ is both provable in $\mathrm{NCL}_{\mathbf{G}}$ and valid over
`gpcFrameClass G`. -/
theorem exists_provable_and_validOver_nontrivial {K : Type u}
    [Countable K] [DecidableEq K] [Nonempty K] (G : Finset SetRel.PathWord) :
    ∃ φ : NclFormula K,
      Provable G (Sequent.mk (V := ℕ) ∅ ∅ {⟨0, φ⟩}) ∧
        φ.ValidOver (gpcFrameClass.{w} G) := by
  obtain ⟨k⟩ := ‹Nonempty K›
  let φ : NclFormula K := (NclFormula.var k).neg.nonCont.iff (NclFormula.var k).nonCont
  have hvalid : φ.ValidOver (gpcFrameClass.{w} G) :=
    NclFormula.validOver_mono (Set.subset_univ _)
      (NclFormula.validOver_univ_nonCont_neg_iff (.var k))
  exact ⟨φ, formula_completeness G φ hvalid, hvalid⟩

/-- Intended-domain non-triviality witness: for every finite set `G` of generalized path
conditions and nontrivial countable variable type `K`, the non-normality formula
$\K(p \to q) \to (\K p \to \K q)$ ($p \ne q$) is both unprovable in $\mathrm{NCL}_{\mathbf{G}}$ and
falsifiable over `gpcFrameClass G`. -/
theorem exists_unprovable_and_falsifiableOver_nontrivial {K : Type u}
    [Countable K] [DecidableEq K] [Nontrivial K] (G : Finset SetRel.PathWord) :
    ∃ φ : NclFormula K,
      ¬ Provable G (Sequent.mk (V := ℕ) ∅ ∅ {⟨0, φ⟩}) ∧
        φ.FalsifiableOver (gpcFrameClass.{w} G) := by
  obtain ⟨p, q, hpq⟩ := ‹Nontrivial K›
  let φ : NclFormula K :=
    ((NclFormula.var p).imp (NclFormula.var q)).nonCont.imp
      ((NclFormula.var p).nonCont.imp (NclFormula.var q).nonCont)
  have hfals : φ.FalsifiableOver (gpcFrameClass.{w} G) := by
    have hsub : KripkeFrame.s5Frames.{w} ⊆ gpcFrameClass.{w} G := by
      intro F hF
      rcases KripkeFrame.mem_s5Frames_iff.mp hF with ⟨hrefl, htrans, hsymm⟩
      have : F.rel.IsRefl := hrefl
      have : F.rel.IsTrans := htrans
      have : F.rel.IsSymm := hsymm
      have hword : ∀ α : SetRel.PathWord, F.rel.wordRel α ⊆ F.rel := by
        intro α
        induction α with
        | nil =>
          rw [SetRel.wordRel_nil]
          intro ⟨x, y⟩ hxy
          rw [SetRel.mem_id] at hxy
          subst hxy
          exact F.rel.refl x
        | cons z β ih =>
          rw [SetRel.wordRel_cons]
          intro ⟨x, y⟩ ⟨u, hxu, huy⟩
          have hub : (u, y) ∈ F.rel := ih huy
          cases z with
          | fwd =>
            rw [SetRel.letterRel_fwd] at hxu
            exact F.rel.trans hxu hub
          | bwd =>
            rw [SetRel.letterRel_bwd, SetRel.mem_inv] at hxu
            exact F.rel.trans (F.rel.symm hxu) hub
      rw [mem_gpcFrameClass_iff, SetRel.isGpcFrame_iff_forall_wordRel_subset]
      exact fun α _ ↦ hword α
    exact NclFormula.falsifiableOver_mono hsub (NclFormula.falsifiableOver_s5_nonCont_imp_dist hpq)
  exact ⟨φ, fun hprov ↦ hfals ((formula_provable_iff_validOver G φ).mp hprov), hfals⟩

end CompletenessTheorems

end Papers.arxiv_2609_38975
