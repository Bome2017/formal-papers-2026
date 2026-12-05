module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Becker, Anupam Das, Sonia Marin,
   Paaras Padhiar, "The proof theory and semantics of second-order (intuitionistic) tense
   logic", arXiv:2602.06253 (v1), https://arxiv.org/abs/2602.06253. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06253.Semantics
import all Papers.arxiv_2602_06253.Semantics
public import Papers.arxiv_2602_06253.SequentAdmissibility

/-!
# Intuitionistic Cut-Free Completeness via Proof Search and Finite Core Reduction

Formalizes Section 6 (`CutElim.tex`) of `arXiv:2602.06253v1`:
- infinite sequents (`InfSeq`, `InfSeq.Provable`) and countable fair enumeration of left
  activities (`IntActivity`);
- proof search tree (`TreeNode`, `nodeAt`) with **Finite Core Reduction** repairing the
  unstratified `allL` freshness issue (`CutElim.tex:84-88`, witnessed by
  `erratum_unstratified_propSyms_eq_univ`) while preserving constant-domain `PredModel`s;
- `TreeNode.limit_unprovable` (`limit-stages-remain-unprovable`), `TreeNode.disjoint`
  (`LHS-RHS-disjoint-prf-search-intuitionistic`), and `t-induces-partial-val` (1–8, with
  `CutElim.tex:134` `∀ τ ⊑ σ` refuted by `not_tree_partial_boxL_literal` and repaired to
  `σ <:+ τ`);
- canonical predicate countermodel (`counterPredModel`), `sat_compatible_tree`
  (`sat-compatible-tree`), `counterPredModel_isComprehensive` (`P-is-comprehensive`),
  `intuitionistic_cut_free_completeness` (`thm:completeness`), and
  `birel_cut_free_completeness`.
-/

namespace Papers.arxiv_2602_06253

public section

universe u

private theorem consSubst_zero_eq (C : Formula) (σ : ℕ → Formula) :
    Formula.consSubst C σ 0 = C := rfl
private theorem consSubst_succ_eq (C : Formula) (σ : ℕ → Formula) (j : ℕ) :
    Formula.consSubst C σ (j + 1) = σ j := rfl

/-! ### Infinite Sequents and Left Proof-Search Activities -/

/-- A possibly infinite labelled sequent `R | Γ ⇒ Δ` (`CutElim.tex` Section 6.1). -/
structure InfSeq where
  /-- Possibly infinite set of relational atoms `R`. -/
  rel : Set RelAtom
  /-- Possibly infinite left-hand set of labelled formulas `Γ`. -/
  lhs : Set LabFormula
  /-- Possibly infinite right-hand set of labelled formulas `Δ`. -/
  rhs : Set LabFormula
  /-- Closedness of all formulas in `lhs`. -/
  closedL : ∀ lf ∈ lhs, lf.formula.IsClosed
  /-- Closedness of all formulas in `rhs`. -/
  closedR : ∀ lf ∈ rhs, lf.formula.IsClosed

/-- Provability of an infinite sequent via finite sub-sequents in cut-free `MLabIKt2`. -/
def InfSeq.Provable (S : InfSeq) : Prop :=
  ∃ (R' : RelCtx) (Γ' Δ' : Cedent),
    (∀ a ∈ R', a ∈ S.rel) ∧ (∀ x ∈ Γ', x ∈ S.lhs) ∧ (∀ y ∈ Δ', y ∈ S.rhs) ∧
    MLabIKt2 false R' Γ' Δ'

/-- Witness for the Case-1 erratum on `CutElim.tex:84-88`: closing an infinite LHS under
unrestricted `allL` on `0 : ∀ X (P₀ → X)` populates every propositional symbol `Q : ℕ`,
leaving no fresh symbol `Q ∉ propSyms(Γ^σ)` without Finite Core Reduction. -/
theorem erratum_unstratified_propSyms_eq_univ (P₀ : ℕ) (Γ : Set LabFormula)
    (hmem : ⟨0, .all (.imp (.prop P₀) (.bvar 0))⟩ ∈ Γ)
    (hclosed : ∀ v A C, ⟨v, .all A⟩ ∈ Γ → C.IsClosed → ⟨v, A.subst0 C⟩ ∈ Γ) :
    ∀ Q : ℕ, ∃ lf ∈ Γ, Q ∈ lf.formula.propSyms := by
  intro Q
  refine ⟨⟨0, (Formula.imp (.prop P₀) (.bvar 0)).subst0 (.prop Q)⟩,
    hclosed 0 (.imp (.prop P₀) (.bvar 0)) (.prop Q) hmem trivial, ?_⟩
  simp

/-- Left-hand proof-search activities for the LHS phase (`CutElim.tex` Section 6.1). -/
inductive IntActivity : Type
  | impL (v : WorldSym) (A B : Formula)
  | allL (v : WorldSym) (A C : Formula)
  | boxL (v w : WorldSym) (A : Formula)
  | bboxL (u v : WorldSym) (A : Formula)
  deriving DecidableEq

namespace IntActivity

private def encode : IntActivity → ℕ
  | impL v A B => Nat.pair 0 (Nat.pair v (Nat.pair A.encode B.encode))
  | allL v A C => Nat.pair 1 (Nat.pair v (Nat.pair A.encode C.encode))
  | boxL v w A => Nat.pair 2 (Nat.pair v (Nat.pair w A.encode))
  | bboxL u v A => Nat.pair 3 (Nat.pair u (Nat.pair v A.encode))

private theorem encode_injective : Function.Injective encode := by
  intro a b h
  cases a <;> cases b <;>
    simp only [encode, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and] at h
  · rcases h with ⟨_, rfl, h1, h2⟩
    rw [Formula.encode_injective h1, Formula.encode_injective h2]
  · rcases h with ⟨_, rfl, h1, h2⟩
    rw [Formula.encode_injective h1, Formula.encode_injective h2]
  · rcases h with ⟨_, rfl, rfl, h1⟩
    rw [Formula.encode_injective h1]
  · rcases h with ⟨_, rfl, rfl, h1⟩
    rw [Formula.encode_injective h1]

private noncomputable def enumAt (i : ℕ) : IntActivity := by
  classical
  let k := (Nat.unpair i).1
  exact if h : ∃ a : IntActivity, a.encode = k then Classical.choose h else .boxL 0 0 (.prop 0)

private theorem enumAt_surjective_after (α : IntActivity) (n : ℕ) :
    ∃ j ≥ n, enumAt j = α := by
  refine ⟨Nat.pair α.encode n, Nat.right_le_pair α.encode n, ?_⟩
  dsimp [enumAt]
  rw [Nat.unpair_pair]
  have hex : ∃ a : IntActivity, a.encode = α.encode := ⟨α, rfl⟩
  rw [dite_eq_left hex]
  exact encode_injective (Classical.choose_spec hex)

end IntActivity

/-! ### Finite Core Reduction and LHS Phase -/

/-- Node of the intuitionistic proof-search tree carrying its finite relational context `rel`,
finite LHS core `core`, initial LHS `lhs0`, initial RHS `rhs0`, and Finite Core Reduction
invariant `coreRed`. -/
structure TreeNode where
  /-- Finite relational context `R` accumulated up to this node. -/
  rel : RelCtx
  /-- Finite LHS core cedent preserved by Finite Core Reduction. -/
  core : Cedent
  /-- Closedness of all formulas in `core`. -/
  closedCore : IsClosedCedent core
  /-- Saturated infinite LHS set `Γ₀` of the node. -/
  lhs0 : Set LabFormula
  /-- Closedness of all formulas in `lhs0`. -/
  closedL0 : ∀ lf ∈ lhs0, lf.formula.IsClosed
  /-- Containment of `core` in `lhs0`. -/
  coreSub : ∀ x ∈ core, x ∈ lhs0
  /-- Finite RHS cedent `Δ₀` of the node. -/
  rhs0 : Cedent
  /-- Closedness of all formulas in `rhs0`. -/
  closedR0 : IsClosedCedent rhs0
  /-- Unprovability of the finite core sequent `rel | core ⇒ rhs0`. -/
  unprovCore : ¬ MLabIKt2 false rel core rhs0
  /-- Finite Core Reduction invariant from `lhs0` back to `core`. -/
  coreRed : ∀ {R' : RelCtx} {Γ' Θ Δ' : Cedent},
    rel ⊆ R' → (∀ x ∈ Γ', x ∈ lhs0) → IsClosedCedent Θ → IsClosedCedent Δ' →
    MLabIKt2 false R' (Γ' + Θ) Δ' → MLabIKt2 false R' (core + Θ) Δ'

private structure PhaseState (N : TreeNode) where
  lhs : Set LabFormula
  closedL : ∀ lf ∈ lhs, lf.formula.IsClosed
  lhs0Sub : ∀ x ∈ N.lhs0, x ∈ lhs
  rhs : Cedent
  closedR : IsClosedCedent rhs
  rhs0Sub : ∀ y ∈ N.rhs0, y ∈ rhs
  unprov : ¬ MLabIKt2 false N.rel N.core rhs
  stepRed : ∀ {R' : RelCtx} {Γ' Θ Δ' : Cedent},
    N.rel ⊆ R' → (∀ x ∈ Γ', x ∈ lhs) → IsClosedCedent Θ → IsClosedCedent Δ' →
    MLabIKt2 false R' (Γ' + Θ) Δ' → MLabIKt2 false R' (N.core + Θ) Δ'

private def PhaseState.init (N : TreeNode) : PhaseState N where
  lhs := N.lhs0
  closedL := N.closedL0
  lhs0Sub _ h := h
  rhs := N.rhs0
  closedR := N.closedR0
  rhs0Sub _ h := h
  unprov := N.unprovCore
  stepRed := N.coreRed

private theorem filter_split_mem {Γ' Θ : Cedent} (lf : LabFormula)
    (x : LabFormula) (hx : x ∈ Γ' + Θ) :
    x ∈ Γ'.filter (· ≠ lf) + (lf ::ₘ Θ) := by
  simp only [Multiset.mem_add, Multiset.mem_filter, Multiset.mem_cons] at hx ⊢
  rcases hx with hΓ | hΘ
  · by_cases heq : x = lf
    · exact Or.inr (Or.inl heq)
    · exact Or.inl ⟨hΓ, heq⟩
  · exact Or.inr (Or.inr hΘ)

private theorem isClosedCedent_of_mem_set {Γ : Cedent} {S : Set LabFormula}
    (hS : ∀ x ∈ S, x.formula.IsClosed) (hΓ : ∀ x ∈ Γ, x ∈ S) : IsClosedCedent Γ :=
  fun x hx => hS x (hΓ x hx)

private theorem stepRed_insert_of_rule {N : TreeNode} (st : PhaseState N) (lfNew : LabFormula)
    (hlfNew : lfNew.formula.IsClosed)
    (hrule : ∀ {R' : RelCtx} {Θ Δ' : Cedent}, N.rel ⊆ R' → IsClosedCedent Θ →
      IsClosedCedent Δ' → MLabIKt2 false R' (lfNew ::ₘ (N.core + Θ)) Δ' →
      ∃ lfOld ∈ st.lhs, MLabIKt2 false R' (lfOld ::ₘ (N.core + Θ)) Δ') :
    ∀ {R' : RelCtx} {Γ' Θ Δ' : Cedent},
      N.rel ⊆ R' → (∀ x ∈ Γ', x ∈ insert lfNew st.lhs) → IsClosedCedent Θ →
      IsClosedCedent Δ' → MLabIKt2 false R' (Γ' + Θ) Δ' →
      MLabIKt2 false R' (N.core + Θ) Δ' := by
  intro R' Γ' Θ Δ' hR hΓ hΘ hΔ' hderiv
  let Γ'' := Γ'.filter (· ≠ lfNew)
  have hΓ'' : ∀ x ∈ Γ'', x ∈ st.lhs := by
    intro x hx
    simp only [Γ'', Multiset.mem_filter] at hx
    rcases hΓ x hx.1 with rfl | hxst
    · exact absurd rfl hx.2
    · exact hxst
  have hcΓ'' : IsClosedCedent Γ'' := isClosedCedent_of_mem_set st.closedL hΓ''
  have h1 : MLabIKt2 false R' (Γ'' + (lfNew ::ₘ Θ)) Δ' :=
    hderiv.wkL_subset (fun x hx => filter_split_mem lfNew x hx)
      (isClosedCedent_add.mpr ⟨hcΓ'', isClosedCedent_cons.mpr ⟨hlfNew, hΘ⟩⟩)
  have h2 : MLabIKt2 false R' (N.core + (lfNew ::ₘ Θ)) Δ' :=
    st.stepRed hR hΓ'' (isClosedCedent_cons.mpr ⟨hlfNew, hΘ⟩) hΔ' h1
  rw [Multiset.add_cons] at h2
  rcases hrule hR hΘ hΔ' h2 with ⟨lfOld, hOldMem, hOldDeriv⟩
  have h3 : MLabIKt2 false R' ({lfOld} + (N.core + Θ)) Δ' := by
    simpa [Multiset.singleton_add] using hOldDeriv
  have h4 : MLabIKt2 false R' (N.core + (N.core + Θ)) Δ' :=
    st.stepRed hR (fun x hx => by simp only [Multiset.mem_singleton] at hx; exact hx ▸ hOldMem)
      (isClosedCedent_add.mpr ⟨N.closedCore, hΘ⟩) hΔ' h3
  exact h4.wkL_subset (fun x hx => by
    simp only [Multiset.mem_add] at hx ⊢
    rcases hx with h | (h | h)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h) (isClosedCedent_add.mpr ⟨N.closedCore, hΘ⟩)

private noncomputable def phaseStep {N : TreeNode} (st : PhaseState N)
    (α : IntActivity) : PhaseState N :=
  match α with
  | .impL v A B =>
    by
      classical
      exact if hm : ⟨v, .imp A B⟩ ∈ st.lhs then
        have hc := st.closedL ⟨v, .imp A B⟩ hm
        if hL : MLabIKt2 false N.rel N.core (⟨v, A⟩ ::ₘ st.rhs) then
          { lhs := insert ⟨v, B⟩ st.lhs
            closedL := by rintro x (rfl | hx); exacts [hc.2, st.closedL x hx]
            lhs0Sub := fun x hx => Or.inr (st.lhs0Sub x hx)
            rhs := st.rhs
            closedR := st.closedR
            rhs0Sub := st.rhs0Sub
            unprov := st.unprov
            stepRed := stepRed_insert_of_rule st ⟨v, B⟩ hc.2 (by
              intro R' Θ Δ' hR hΘ hΔ' hderiv
              rcases mlabIKt2_to_labIKt2 hL with ⟨lf, hlf, d⟩
              simp only [Multiset.mem_cons] at hlf
              rcases hlf with rfl | hlfrhs
              · have hL' : MLabIKt2 false R' N.core {⟨v, A⟩} := d.toMLabIKt2.rel_wk hR
                have himp := MLabIKt2.impL hL' hderiv
                have hcon : MLabIKt2 false R' (⟨v, .imp A B⟩ ::ₘ (N.core + Θ)) Δ' :=
                  himp.of_subset_set Finset.Subset.rfl
                    (fun x hx => by
                      simp only [Multiset.mem_cons, Multiset.mem_add] at hx ⊢
                      tauto)
                    (fun y hy => by simpa using hy)
                    (isClosedCedent_cons.mpr ⟨hc, isClosedCedent_add.mpr ⟨N.closedCore, hΘ⟩⟩)
                    hΔ'
                exact ⟨⟨v, .imp A B⟩, hm, hcon⟩
              · have hmabs : MLabIKt2 false N.rel N.core st.rhs :=
                  d.toMLabIKt2.wkR_subset
                    (fun y hy => by simp only [Multiset.mem_singleton] at hy; exact hy ▸ hlfrhs)
                    st.closedR
                exact absurd hmabs st.unprov) }
        else
          { lhs := st.lhs
            closedL := st.closedL
            lhs0Sub := st.lhs0Sub
            rhs := ⟨v, A⟩ ::ₘ st.rhs
            closedR := isClosedCedent_cons.mpr ⟨hc.1, st.closedR⟩
            rhs0Sub := fun y hy => Multiset.mem_cons_of_mem (st.rhs0Sub y hy)
            unprov := hL
            stepRed := st.stepRed }
      else st
  | .allL v A C =>
    by
      classical
      exact if hm : ⟨v, .all A⟩ ∈ st.lhs ∧ C.IsClosed then
        have hc := st.closedL ⟨v, .all A⟩ hm.1
        { lhs := insert ⟨v, A.subst0 C⟩ st.lhs
          closedL := by
            rintro x (rfl | hx)
            · exact Formula.isClosed_subst0 hc hm.2
            · exact st.closedL x hx
          lhs0Sub := fun x hx => Or.inr (st.lhs0Sub x hx)
          rhs := st.rhs
          closedR := st.closedR
          rhs0Sub := st.rhs0Sub
          unprov := st.unprov
          stepRed := stepRed_insert_of_rule st ⟨v, A.subst0 C⟩
            (Formula.isClosed_subst0 hc hm.2) (by
              intro R' Θ Δ' _ _ _ hderiv
              exact ⟨⟨v, .all A⟩, hm.1, MLabIKt2.allL hc hm.2 hderiv⟩) }
      else st
  | .boxL v w A =>
    by
      classical
      exact if hm : ⟨v, w⟩ ∈ N.rel ∧ ⟨v, .box A⟩ ∈ st.lhs then
        have hc := st.closedL ⟨v, .box A⟩ hm.2
        { lhs := insert ⟨w, A⟩ st.lhs
          closedL := by rintro x (rfl | hx); exacts [hc, st.closedL x hx]
          lhs0Sub := fun x hx => Or.inr (st.lhs0Sub x hx)
          rhs := st.rhs
          closedR := st.closedR
          rhs0Sub := st.rhs0Sub
          unprov := st.unprov
          stepRed := stepRed_insert_of_rule st ⟨w, A⟩ hc (by
            intro R' Θ Δ' hR _ _ hderiv
            exact ⟨⟨v, .box A⟩, hm.2, MLabIKt2.boxL (hR hm.1) hderiv⟩) }
      else st
  | .bboxL u v A =>
    by
      classical
      exact if hm : ⟨u, v⟩ ∈ N.rel ∧ ⟨v, .bbox A⟩ ∈ st.lhs then
        have hc := st.closedL ⟨v, .bbox A⟩ hm.2
        { lhs := insert ⟨u, A⟩ st.lhs
          closedL := by rintro x (rfl | hx); exacts [hc, st.closedL x hx]
          lhs0Sub := fun x hx => Or.inr (st.lhs0Sub x hx)
          rhs := st.rhs
          closedR := st.closedR
          rhs0Sub := st.rhs0Sub
          unprov := st.unprov
          stepRed := stepRed_insert_of_rule st ⟨u, A⟩ hc (by
            intro R' Θ Δ' hR _ _ hderiv
            exact ⟨⟨v, .bbox A⟩, hm.2, MLabIKt2.bboxL (hR hm.1) hderiv⟩) }
      else st

private theorem phaseStep_mono {N : TreeNode} (st : PhaseState N) (α : IntActivity) :
    (∀ x ∈ st.lhs, x ∈ (phaseStep st α).lhs) ∧
    (∀ y ∈ st.rhs, y ∈ (phaseStep st α).rhs) := by
  cases α with
  | impL v A B =>
    dsimp [phaseStep]
    split_ifs <;> refine ⟨fun _ hx => by simp [hx], fun _ hy => by simp [hy]⟩
  | allL v A C =>
    dsimp [phaseStep]
    split_ifs <;> refine ⟨fun _ hx => by simp [hx], fun _ hy => by simp [hy]⟩
  | boxL v w A =>
    dsimp [phaseStep]
    split_ifs <;> refine ⟨fun _ hx => by simp [hx], fun _ hy => by simp [hy]⟩
  | bboxL u v A =>
    dsimp [phaseStep]
    split_ifs <;> refine ⟨fun _ hx => by simp [hx], fun _ hy => by simp [hy]⟩

private noncomputable def lhsPhase (N : TreeNode) : ℕ → PhaseState N
  | 0 => PhaseState.init N
  | i + 1 => phaseStep (lhsPhase N i) (IntActivity.enumAt i)

private theorem lhsPhase_mono (N : TreeNode) {i j : ℕ} (hij : i ≤ j) :
    (∀ x ∈ (lhsPhase N i).lhs, x ∈ (lhsPhase N j).lhs) ∧
    (∀ y ∈ (lhsPhase N i).rhs, y ∈ (lhsPhase N j).rhs) := by
  induction hij with
  | refl => exact ⟨fun _ hx => hx, fun _ hy => hy⟩
  | @step m _ ih =>
    have hs := phaseStep_mono (lhsPhase N m) (IntActivity.enumAt m)
    exact ⟨fun x hx => hs.1 x (ih.1 x hx), fun y hy => hs.2 y (ih.2 y hy)⟩

/-- Limit LHS `Γ^σ` of the LHS phase at node `N`. -/
def TreeNode.lhsLimit (N : TreeNode) : Set LabFormula :=
  { lf | ∃ i, lf ∈ (lhsPhase N i).lhs }

/-- Limit RHS `Δ^σ` of the LHS phase at node `N`. -/
def TreeNode.rhsLimit (N : TreeNode) : Set LabFormula :=
  { lf | ∃ i, lf ∈ (lhsPhase N i).rhs }

/-- Every labelled formula in the limit LHS `N.lhsLimit` is closed. -/
theorem TreeNode.closedL_limit (N : TreeNode) {lf : LabFormula}
    (h : lf ∈ N.lhsLimit) : lf.formula.IsClosed := by
  rcases h with ⟨i, hi⟩
  exact (lhsPhase N i).closedL lf hi

/-- Every labelled formula in the limit RHS `N.rhsLimit` is closed. -/
theorem TreeNode.closedR_limit (N : TreeNode) {lf : LabFormula}
    (h : lf ∈ N.rhsLimit) : lf.formula.IsClosed := by
  rcases h with ⟨i, hi⟩
  exact (lhsPhase N i).closedR lf hi

private theorem TreeNode.lhs0_sub_lhsLimit (N : TreeNode) {lf : LabFormula}
    (h : lf ∈ N.lhs0) : lf ∈ N.lhsLimit :=
  ⟨0, h⟩

private theorem TreeNode.limitRed (N : TreeNode) {R' : RelCtx} {Γ' Θ Δ' : Cedent}
    (hR : N.rel ⊆ R') (hΓ : ∀ x ∈ Γ', x ∈ N.lhsLimit)
    (hΘ : IsClosedCedent Θ) (hΔ' : IsClosedCedent Δ')
    (hderiv : MLabIKt2 false R' (Γ' + Θ) Δ') :
    MLabIKt2 false R' (N.core + Θ) Δ' := by
  have hStage : ∃ k : ℕ, ∀ x ∈ Γ', x ∈ (lhsPhase N k).lhs := by
    clear hderiv
    induction Γ' using Multiset.induction_on with
    | empty => exact ⟨0, fun _ hx => absurd hx (Multiset.notMem_zero _)⟩
    | cons a Γ₀ ih =>
      rcases ih (fun x hx => hΓ x (Multiset.mem_cons_of_mem hx)) with ⟨k₁, hk₁⟩
      rcases hΓ a (Multiset.mem_cons_self _ _) with ⟨k₂, hk₂⟩
      refine ⟨max k₁ k₂, fun x hx => ?_⟩
      simp only [Multiset.mem_cons] at hx
      rcases hx with rfl | hx₀
      · exact (lhsPhase_mono N (Nat.le_max_right k₁ k₂)).1 _ hk₂
      · exact (lhsPhase_mono N (Nat.le_max_left k₁ k₂)).1 _ (hk₁ x hx₀)
  rcases hStage with ⟨k, hk⟩
  exact (lhsPhase N k).stepRed hR hk hΘ hΔ' hderiv

private theorem TreeNode.not_provable_singleton_rhs (N : TreeNode) {lf : LabFormula}
    (hlf : lf ∈ N.rhsLimit) : ¬ MLabIKt2 false N.rel N.core {lf} := by
  intro h
  rcases hlf with ⟨i, hi⟩
  have hsub := h.wkR_subset (fun y hy => by simp only [Multiset.mem_singleton] at hy; exact hy ▸ hi)
    (lhsPhase N i).closedR
  exact (lhsPhase N i).unprov hsub

/-- Observation `limit-stages-remain-unprovable` (`CutElim.tex` L50):
the infinite limit sequent at every tree node remains unprovable in cut-free `MLabIKt2`. -/
theorem TreeNode.limit_unprovable (N : TreeNode) :
    ¬ InfSeq.Provable
      ⟨↑N.rel, N.lhsLimit, N.rhsLimit, fun _ => N.closedL_limit, fun _ => N.closedR_limit⟩ := by
  rintro ⟨R', Γ', Δ', hR', hΓ', hΔ', hderiv⟩
  have hΔStage : ∃ k : ℕ, ∀ y ∈ Δ', y ∈ (lhsPhase N k).rhs := by
    clear hderiv
    induction Δ' using Multiset.induction_on with
    | empty => exact ⟨0, fun _ hy => absurd hy (Multiset.notMem_zero _)⟩
    | cons a Δ₀ ih =>
      rcases ih (fun y hy => hΔ' y (Multiset.mem_cons_of_mem hy)) with ⟨k₁, hk₁⟩
      rcases hΔ' a (Multiset.mem_cons_self _ _) with ⟨k₂, hk₂⟩
      refine ⟨max k₁ k₂, fun y hy => ?_⟩
      simp only [Multiset.mem_cons] at hy
      rcases hy with rfl | hy₀
      · exact (lhsPhase_mono N (Nat.le_max_right k₁ k₂)).2 _ hk₂
      · exact (lhsPhase_mono N (Nat.le_max_left k₁ k₂)).2 _ (hk₁ y hy₀)
  rcases hΔStage with ⟨k, hk⟩
  have hRsub : R' ⊆ N.rel := fun a ha => hR' a ha
  have h1 : MLabIKt2 false N.rel (Γ' + 0) Δ' := by
    simpa [Multiset.add_zero] using hderiv.rel_wk hRsub
  have h2 : MLabIKt2 false N.rel (N.core + 0) Δ' :=
    N.limitRed Finset.Subset.rfl hΓ' isClosedCedent_zero hderiv.isClosed_right h1
  rw [Multiset.add_zero] at h2
  exact (lhsPhase N k).unprov (h2.wkR_subset hk (lhsPhase N k).closedR)

/-- Proposition `LHS-RHS-disjoint-prf-search-intuitionistic` (`CutElim.tex` L96):
`Γ^σ ∩ Δ^σ = ∅` at every node `σ` of the proof-search tree. -/
theorem TreeNode.disjoint (N : TreeNode) (lf : LabFormula) :
    ¬ (lf ∈ N.lhsLimit ∧ lf ∈ N.rhsLimit) := by
  rintro ⟨hL, hR⟩
  have hcl := N.closedL_limit hL
  exact N.limit_unprovable ⟨N.rel, {lf}, {lf}, fun _ h => h,
    fun x hx => by simp only [Multiset.mem_singleton] at hx; exact hx ▸ hL,
    fun y hy => by simp only [Multiset.mem_singleton] at hy; exact hy ▸ hR,
    MLabIKt2.id hcl⟩

/-! ### RHS Branching Steps and Tree Nodes (`dfn:prf-srch-tree`) -/

private noncomputable def TreeNode.step? (N : TreeNode) (lf : LabFormula) : Option TreeNode :=
  by
    classical
    exact if h : lf ∈ N.rhsLimit then
      match lf with
      | ⟨v, .imp B C⟩ =>
        have hc := N.closedR_limit h
        some
          { rel := N.rel
            core := ⟨v, B⟩ ::ₘ N.core
            closedCore := isClosedCedent_cons.mpr ⟨hc.1, N.closedCore⟩
            lhs0 := insert ⟨v, B⟩ N.lhsLimit
            closedL0 := by rintro x (rfl | hx); exacts [hc.1, N.closedL_limit hx]
            coreSub := fun x hx => by
              simp only [Multiset.mem_cons] at hx
              rcases hx with rfl | hcore
              · exact Or.inl rfl
              · exact Or.inr (N.lhs0_sub_lhsLimit (N.coreSub x hcore))
            rhs0 := {⟨v, C⟩}
            closedR0 := isClosedCedent_singleton.mpr hc.2
            unprovCore := fun hderiv =>
              N.not_provable_singleton_rhs h (MLabIKt2.impR hderiv)
            coreRed := fun {R' Γ' Θ Δ'} hR hΓ hΘ hΔ' hderiv => by
              let Γ'' := Γ'.filter (· ≠ ⟨v, B⟩)
              have hΓ'' : ∀ x ∈ Γ'', x ∈ N.lhsLimit := by
                intro x hx
                simp only [Γ'', Multiset.mem_filter] at hx
                rcases hΓ x hx.1 with rfl | hxN
                · exact absurd rfl hx.2
                · exact hxN
              have hcΓ'' : IsClosedCedent Γ'' :=
                isClosedCedent_of_mem_set (fun _ => N.closedL_limit) hΓ''
              have h1 := hderiv.wkL_subset (fun x hx => filter_split_mem ⟨v, B⟩ x hx)
                (isClosedCedent_add.mpr ⟨hcΓ'', isClosedCedent_cons.mpr ⟨hc.1, hΘ⟩⟩)
              have h2 := N.limitRed hR hΓ'' (isClosedCedent_cons.mpr ⟨hc.1, hΘ⟩) hΔ' h1
              rw [Multiset.add_cons] at h2
              rwa [Multiset.cons_add] }
      | ⟨v, .all B⟩ =>
        have hc := N.closedR_limit h
        let P := Formula.freshNat (propSymsCedent N.core ∪ B.propSyms)
        have hP : P ∉ propSymsCedent N.core ∧ P ∉ B.propSyms := by
          have hf := Formula.freshNat_not_mem (propSymsCedent N.core ∪ B.propSyms)
          simp only [Finset.mem_union, not_or] at hf
          exact hf
        some
          { rel := N.rel
            core := N.core
            closedCore := N.closedCore
            lhs0 := N.lhsLimit
            closedL0 := fun _ => N.closedL_limit
            coreSub := fun x hx => N.lhs0_sub_lhsLimit (N.coreSub x hx)
            rhs0 := {⟨v, B.subst0 (.prop P)⟩}
            closedR0 := isClosedCedent_singleton.mpr
              (Formula.isClosed_subst0 (C := .prop P) hc trivial)
            unprovCore := fun hderiv =>
              N.not_provable_singleton_rhs h (MLabIKt2.allR hc hP.1 hP.2 hderiv)
            coreRed := fun hR hΓ hΘ hΔ' hderiv => N.limitRed hR hΓ hΘ hΔ' hderiv }
      | ⟨v, .box B⟩ =>
        have hc := N.closedR_limit h
        let w := Formula.freshNat (worldSymsRel N.rel ∪ worldSymsCedent N.core ∪ {v})
        have hw : w ∉ worldSymsRel N.rel ∧ w ∉ worldSymsCedent N.core ∧ w ≠ v := by
          have hf := Formula.freshNat_not_mem
            (worldSymsRel N.rel ∪ worldSymsCedent N.core ∪ {v})
          simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hf
          exact ⟨hf.1.1, hf.1.2, hf.2⟩
        some
          { rel := insert ⟨v, w⟩ N.rel
            core := N.core
            closedCore := N.closedCore
            lhs0 := N.lhsLimit
            closedL0 := fun _ => N.closedL_limit
            coreSub := fun x hx => N.lhs0_sub_lhsLimit (N.coreSub x hx)
            rhs0 := {⟨w, B⟩}
            closedR0 := isClosedCedent_singleton.mpr hc
            unprovCore := fun hderiv =>
              N.not_provable_singleton_rhs h (MLabIKt2.boxR hw.1 hw.2.1 hw.2.2 hderiv)
            coreRed := fun hR hΓ hΘ hΔ' hderiv =>
              N.limitRed ((Finset.subset_insert _ _).trans hR) hΓ hΘ hΔ' hderiv }
      | ⟨v, .bbox B⟩ =>
        have hc := N.closedR_limit h
        let u := Formula.freshNat (worldSymsRel N.rel ∪ worldSymsCedent N.core ∪ {v})
        have hu : u ∉ worldSymsRel N.rel ∧ u ∉ worldSymsCedent N.core ∧ u ≠ v := by
          have hf := Formula.freshNat_not_mem
            (worldSymsRel N.rel ∪ worldSymsCedent N.core ∪ {v})
          simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hf
          exact ⟨hf.1.1, hf.1.2, hf.2⟩
        some
          { rel := insert ⟨u, v⟩ N.rel
            core := N.core
            closedCore := N.closedCore
            lhs0 := N.lhsLimit
            closedL0 := fun _ => N.closedL_limit
            coreSub := fun x hx => N.lhs0_sub_lhsLimit (N.coreSub x hx)
            rhs0 := {⟨u, B⟩}
            closedR0 := isClosedCedent_singleton.mpr hc
            unprovCore := fun hderiv =>
              N.not_provable_singleton_rhs h (MLabIKt2.bboxR hu.1 hu.2.1 hu.2.2 hderiv)
            coreRed := fun hR hΓ hΘ hΔ' hderiv =>
              N.limitRed ((Finset.subset_insert _ _).trans hR) hΓ hΘ hΔ' hderiv }
      | ⟨_, .prop _⟩ | ⟨_, .bvar _⟩ => none
    else none

private theorem TreeNode.step?_mono {N N' : TreeNode} {lf : LabFormula}
    (h : N.step? lf = some N') :
    N.rel ⊆ N'.rel ∧ (∀ x ∈ N.lhsLimit, x ∈ N'.lhsLimit) := by
  dsimp [TreeNode.step?] at h
  split_ifs at h with hrhs
  rcases lf with ⟨v, F⟩
  cases F <;> simp only at h
  · cases h
  · cases h
  · cases h
    exact ⟨Finset.Subset.rfl, fun x hx => TreeNode.lhs0_sub_lhsLimit _ (Or.inr hx)⟩
  · cases h
    exact ⟨Finset.subset_insert _ _, fun x hx => TreeNode.lhs0_sub_lhsLimit _ hx⟩
  · cases h
    exact ⟨Finset.subset_insert _ _, fun x hx => TreeNode.lhs0_sub_lhsLimit _ hx⟩
  · cases h
    exact ⟨Finset.Subset.rfl, fun x hx => TreeNode.lhs0_sub_lhsLimit _ hx⟩

/-- Tree lookup `nodeAt root σ` for reversed branch paths `σ : List LabFormula`
(where `[]` is the root `ε` and `lf :: σ` is `σ :: lf`). -/
noncomputable def nodeAt (root : TreeNode) : List LabFormula → Option TreeNode
  | [] => some root
  | lf :: σ => (nodeAt root σ).bind (fun N => N.step? lf)

/-- Suffix monotonicity of relational contexts and limit LHS along the proof-search tree. -/
theorem nodeAt_suffix_mono {root : TreeNode} {σ τ : List LabFormula}
    (hsuf : σ <:+ τ) {N₁ N₂ : TreeNode}
    (h₁ : nodeAt root σ = some N₁) (h₂ : nodeAt root τ = some N₂) :
    N₁.rel ⊆ N₂.rel ∧ (∀ x ∈ N₁.lhsLimit, x ∈ N₂.lhsLimit) := by
  induction τ generalizing N₂ with
  | nil =>
    have heq : σ = [] := List.eq_nil_of_subset_nil hsuf.subset
    subst heq
    rw [h₁] at h₂
    cases h₂
    exact ⟨Finset.Subset.rfl, fun _ hx => hx⟩
  | cons a τ' ih =>
    rcases List.suffix_cons_iff.mp hsuf with rfl | hsuf'
    · rw [h₁] at h₂
      cases h₂
      exact ⟨Finset.Subset.rfl, fun _ hx => hx⟩
    · dsimp [nodeAt] at h₂
      cases hτ' : nodeAt root τ' with
      | none => rw [hτ'] at h₂; simp at h₂
      | some Npar =>
        rw [hτ'] at h₂
        simp only [Option.bind_some] at h₂
        have ih' := ih hsuf' hτ'
        have hstep := TreeNode.step?_mono h₂
        exact ⟨ih'.1.trans hstep.1, fun x hx => hstep.2 x (ih'.2 x hx)⟩

/-! ### Partial Valuation Properties Along the Search Tree (`t-induces-partial-val`) -/

private theorem tree_partial_impL {root : TreeNode} {σ τ : List LabFormula}
    {N₁ N₂ : TreeNode} (hsuf : σ <:+ τ) (h₁ : nodeAt root σ = some N₁)
    (h₂ : nodeAt root τ = some N₂) {v : WorldSym} {A B : Formula}
    (hmem : ⟨v, .imp A B⟩ ∈ N₁.lhsLimit) :
    ⟨v, A⟩ ∈ N₂.rhsLimit ∨ ⟨v, B⟩ ∈ N₂.lhsLimit := by
  have ⟨i, hi⟩ := (nodeAt_suffix_mono hsuf h₁ h₂).2 _ hmem
  rcases IntActivity.enumAt_surjective_after (.impL v A B) i with ⟨j, hij, hj⟩
  have hmemj : ⟨v, .imp A B⟩ ∈ (lhsPhase N₂ j).lhs := (lhsPhase_mono N₂ hij).1 _ hi
  have hnext : lhsPhase N₂ (j + 1) = phaseStep (lhsPhase N₂ j) (.impL v A B) := by
    simp [lhsPhase, hj]
  dsimp [phaseStep] at hnext
  rw [dite_eq_left hmemj] at hnext
  by_cases hL : MLabIKt2 false N₂.rel N₂.core (⟨v, A⟩ ::ₘ (lhsPhase N₂ j).rhs)
  · refine Or.inr ⟨j + 1, ?_⟩
    rw [hnext, dite_eq_left hL]
    exact Set.mem_insert _ _
  · refine Or.inl ⟨j + 1, ?_⟩
    rw [hnext, dite_eq_right hL]
    exact Multiset.mem_cons_self _ _

private theorem tree_partial_impR {root : TreeNode} {σ : List LabFormula} {N : TreeNode}
    (hσ : nodeAt root σ = some N) {v : WorldSym} {A B : Formula}
    (hmem : ⟨v, .imp A B⟩ ∈ N.rhsLimit) :
    ∃ (τ : List LabFormula) (N' : TreeNode),
      σ <:+ τ ∧ nodeAt root τ = some N' ∧ ⟨v, A⟩ ∈ N'.lhsLimit ∧ ⟨v, B⟩ ∈ N'.rhsLimit := by
  have hne : (N.step? ⟨v, .imp A B⟩).isSome = true := by
    dsimp [TreeNode.step?]
    rw [dite_eq_left hmem]
    rfl
  obtain ⟨stepN, hstep⟩ := Option.isSome_iff_exists.mp hne
  refine ⟨⟨v, .imp A B⟩ :: σ, stepN, List.suffix_cons _ _, ?_, ?_, ?_⟩
  · simp [nodeAt, hσ, hstep]
  · dsimp [TreeNode.step?] at hstep
    rw [dite_eq_left hmem] at hstep
    cases hstep
    exact TreeNode.lhs0_sub_lhsLimit _ (Or.inl rfl)
  · dsimp [TreeNode.step?] at hstep
    rw [dite_eq_left hmem] at hstep
    cases hstep
    exact ⟨0, Multiset.mem_singleton_self _⟩

private theorem tree_partial_boxL {root : TreeNode} {σ τ : List LabFormula}
    {N₁ N₂ : TreeNode} (hsuf : σ <:+ τ) (h₁ : nodeAt root σ = some N₁)
    (h₂ : nodeAt root τ = some N₂) {v w : WorldSym} {A : Formula}
    (hmem : ⟨v, .box A⟩ ∈ N₁.lhsLimit) (hrel : ⟨v, w⟩ ∈ N₂.rel) :
    ⟨w, A⟩ ∈ N₂.lhsLimit := by
  have ⟨i, hi⟩ := (nodeAt_suffix_mono hsuf h₁ h₂).2 _ hmem
  rcases IntActivity.enumAt_surjective_after (.boxL v w A) i with ⟨j, hij, hj⟩
  have hmemj : ⟨v, .box A⟩ ∈ (lhsPhase N₂ j).lhs := (lhsPhase_mono N₂ hij).1 _ hi
  have hnext : lhsPhase N₂ (j + 1) = phaseStep (lhsPhase N₂ j) (.boxL v w A) := by
    simp [lhsPhase, hj]
  dsimp [phaseStep] at hnext
  rw [dite_eq_left ⟨hrel, hmemj⟩] at hnext
  refine ⟨j + 1, ?_⟩
  rw [hnext]
  exact Set.mem_insert _ _

private theorem not_mlabIKt2_err3_aux {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (h : MLabIKt2 cut R Γ Δ) (hcut : cut = false) (hR : R = {⟨0, 1⟩})
    (hΓ : ∀ lf ∈ Γ, lf = ⟨0, .box (.prop 0)⟩ ∨ lf = ⟨1, .prop 0⟩)
    (hΔ : ∀ lf ∈ Δ, lf = ⟨0, .imp (.box (.prop 0)) (.prop 1)⟩ ∨ lf = ⟨0, .prop 1⟩) :
    False := by
  induction h with
  | id _ =>
    have h1 := hΓ _ (Multiset.mem_singleton_self _)
    have h2 := hΔ _ (Multiset.mem_singleton_self _)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> cases h2
  | cut hc =>
    rw [hc] at hcut
    cases hcut
  | wkL _ _ ih =>
    exact ih hR (fun x hx => hΓ x (Multiset.mem_cons_of_mem hx)) hΔ
  | wkR _ _ ih =>
    exact ih hR hΓ (fun x hx => hΔ x (Multiset.mem_cons_of_mem hx))
  | cntrL _ ih =>
    refine ih hR (fun x hx => ?_) hΔ
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact hΓ _ (Multiset.mem_cons_self _ _)
    · exact hΓ x hx'
  | cntrR _ ih =>
    refine ih hR hΓ (fun x hx => ?_)
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact hΔ _ (Multiset.mem_cons_self _ _)
    · exact hΔ x hx'
  | impL _ _ _ _ =>
    rcases hΓ _ (Multiset.mem_cons_self _ _) with h1 | h1 <;> cases h1
  | impR _ ih =>
    rcases hΔ _ (Multiset.mem_singleton_self _) with h1 | h1
    · cases h1
      refine ih hR (fun x hx => ?_) (fun x hx => ?_)
      · rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · exact hΓ x hx'
      · simp only [Multiset.mem_singleton] at hx
        subst hx
        exact Or.inr rfl
    · cases h1
  | allL _ _ _ =>
    rcases hΓ _ (Multiset.mem_cons_self _ _) with h1 | h1 <;> cases h1
  | allR _ _ _ _ =>
    rcases hΔ _ (Multiset.mem_singleton_self _) with h1 | h1 <;> cases h1
  | boxL hr _ ih =>
    rcases hΓ _ (Multiset.mem_cons_self _ _) with h1 | h1
    · cases h1
      subst hR
      simp only [Finset.mem_singleton] at hr
      cases hr
      refine ih rfl (fun x hx => ?_) hΔ
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · exact Or.inr rfl
      · exact hΓ x (Multiset.mem_cons_of_mem hx')
    · cases h1
  | boxR _ _ _ _ =>
    rcases hΔ _ (Multiset.mem_singleton_self _) with h1 | h1 <;> cases h1
  | bboxL _ _ =>
    rcases hΓ _ (Multiset.mem_cons_self _ _) with h1 | h1 <;> cases h1
  | bboxR _ _ _ _ =>
    rcases hΔ _ (Multiset.mem_singleton_self _) with h1 | h1 <;> cases h1

private theorem phaseStep_empty_lhs {N : TreeNode} (st : PhaseState N)
    (h : st.lhs = ∅) (α : IntActivity) : (phaseStep st α).lhs = ∅ := by
  cases α with
  | impL v A B =>
    dsimp [phaseStep]
    rw [dite_eq_right (fun hm => absurd hm (by rw [h]; exact Set.notMem_empty _))]
    exact h
  | allL v A C =>
    dsimp [phaseStep]
    rw [dite_eq_right (fun hm => absurd hm.1 (by rw [h]; exact Set.notMem_empty _))]
    exact h
  | boxL v w A =>
    dsimp [phaseStep]
    rw [dite_eq_right (fun hm => absurd hm.2 (by rw [h]; exact Set.notMem_empty _))]
    exact h
  | bboxL u v A =>
    dsimp [phaseStep]
    rw [dite_eq_right (fun hm => absurd hm.2 (by rw [h]; exact Set.notMem_empty _))]
    exact h

private theorem lhsPhase_empty_lhs {N : TreeNode} (h0 : N.lhs0 = ∅) (j : ℕ) :
    (lhsPhase N j).lhs = ∅ := by
  induction j with
  | zero => exact h0
  | succ j ih => exact phaseStep_empty_lhs (lhsPhase N j) ih (IntActivity.enumAt j)

/-- Counterexample refuting the literal `∀ τ ⊑ σ` direction of `t-induces-partial-val` item 3
(`CutElim.tex:134`): `v : □A ∈ Γ^σ` and `v R^τ w` with `τ ⊑ σ` (`τ <:+ σ` in reversed branch
paths) does not imply `w : A ∈ Γ^τ`. -/
theorem not_tree_partial_boxL_literal :
    ∃ (root Nτ Nσ : TreeNode) (τ σ : List LabFormula) (v w : WorldSym) (A : Formula),
      τ <:+ σ ∧ nodeAt root τ = some Nτ ∧ nodeAt root σ = some Nσ ∧
      ⟨v, .box A⟩ ∈ Nσ.lhsLimit ∧ ⟨v, w⟩ ∈ Nτ.rel ∧ ⟨w, A⟩ ∉ Nτ.lhsLimit := by
  let lfRoot : LabFormula := ⟨0, .imp (.box (.prop 0)) (.prop 1)⟩
  let root : TreeNode :=
    { rel := {⟨0, 1⟩}
      core := 0
      closedCore := isClosedCedent_zero
      lhs0 := ∅
      closedL0 := fun _ h => absurd h (Set.notMem_empty _)
      coreSub := fun _ h => absurd h (Multiset.notMem_zero _)
      rhs0 := {lfRoot}
      closedR0 := isClosedCedent_singleton.mpr ⟨trivial, trivial⟩
      unprovCore := fun h => not_mlabIKt2_err3_aux h rfl rfl
        (fun _ hx => absurd hx (Multiset.notMem_zero _))
        (fun _ hx => by simp only [Multiset.mem_singleton] at hx; exact Or.inl hx)
      coreRed := fun {R' Γ' Θ Δ'} _ hΓ _ _ hderiv => by
        have hΓ0 : Γ' = 0 := Multiset.eq_zero_of_forall_notMem hΓ
        simpa [hΓ0] using hderiv }
  have hmemRhs : lfRoot ∈ root.rhsLimit := ⟨0, Multiset.mem_singleton_self _⟩
  have hstep : (root.step? lfRoot).isSome = true := by
    dsimp [TreeNode.step?, lfRoot]
    rw [dite_eq_left hmemRhs]
    rfl
  obtain ⟨Nσ, hNσ⟩ := Option.isSome_iff_exists.mp hstep
  have hLhsNσ : ⟨0, .box (.prop 0)⟩ ∈ Nσ.lhsLimit := by
    dsimp [TreeNode.step?, lfRoot] at hNσ
    rw [dite_eq_left hmemRhs] at hNσ
    cases hNσ
    exact TreeNode.lhs0_sub_lhsLimit _ (Or.inl rfl)
  refine ⟨root, root, Nσ, [], [lfRoot], 0, 1, .prop 0,
    List.nil_suffix, rfl, ?_, hLhsNσ, Finset.mem_singleton_self _, ?_⟩
  · simp [nodeAt, hNσ]
  · rintro ⟨j, hj⟩
    rw [lhsPhase_empty_lhs (N := root) rfl j] at hj
    exact Set.notMem_empty _ hj

private theorem tree_partial_boxR {root : TreeNode} {σ : List LabFormula} {N : TreeNode}
    (hσ : nodeAt root σ = some N) {v : WorldSym} {A : Formula}
    (hmem : ⟨v, .box A⟩ ∈ N.rhsLimit) :
    ∃ (τ : List LabFormula) (N' : TreeNode) (w : WorldSym),
      σ <:+ τ ∧ nodeAt root τ = some N' ∧ ⟨v, w⟩ ∈ N'.rel ∧ ⟨w, A⟩ ∈ N'.rhsLimit := by
  let w := Formula.freshNat (worldSymsRel N.rel ∪ worldSymsCedent N.core ∪ {v})
  have hne : (N.step? ⟨v, .box A⟩).isSome = true := by
    dsimp [TreeNode.step?]
    rw [dite_eq_left hmem]
    rfl
  obtain ⟨stepN, hstep⟩ := Option.isSome_iff_exists.mp hne
  refine ⟨⟨v, .box A⟩ :: σ, stepN, w, List.suffix_cons _ _, ?_, ?_, ?_⟩
  · simp [nodeAt, hσ, hstep]
  · dsimp [TreeNode.step?] at hstep
    rw [dite_eq_left hmem] at hstep
    cases hstep
    exact Finset.mem_insert_self _ _
  · dsimp [TreeNode.step?] at hstep
    rw [dite_eq_left hmem] at hstep
    cases hstep
    exact ⟨0, Multiset.mem_singleton_self _⟩

private theorem tree_partial_bboxL {root : TreeNode} {σ τ : List LabFormula}
    {N₁ N₂ : TreeNode} (hsuf : σ <:+ τ) (h₁ : nodeAt root σ = some N₁)
    (h₂ : nodeAt root τ = some N₂) {u v : WorldSym} {A : Formula}
    (hmem : ⟨v, .bbox A⟩ ∈ N₁.lhsLimit) (hrel : ⟨u, v⟩ ∈ N₂.rel) :
    ⟨u, A⟩ ∈ N₂.lhsLimit := by
  have ⟨i, hi⟩ := (nodeAt_suffix_mono hsuf h₁ h₂).2 _ hmem
  rcases IntActivity.enumAt_surjective_after (.bboxL u v A) i with ⟨j, hij, hj⟩
  have hmemj : ⟨v, .bbox A⟩ ∈ (lhsPhase N₂ j).lhs := (lhsPhase_mono N₂ hij).1 _ hi
  have hnext : lhsPhase N₂ (j + 1) = phaseStep (lhsPhase N₂ j) (.bboxL u v A) := by
    simp [lhsPhase, hj]
  dsimp [phaseStep] at hnext
  rw [dite_eq_left ⟨hrel, hmemj⟩] at hnext
  refine ⟨j + 1, ?_⟩
  rw [hnext]
  exact Set.mem_insert _ _

private theorem tree_partial_bboxR {root : TreeNode} {σ : List LabFormula} {N : TreeNode}
    (hσ : nodeAt root σ = some N) {v : WorldSym} {A : Formula}
    (hmem : ⟨v, .bbox A⟩ ∈ N.rhsLimit) :
    ∃ (τ : List LabFormula) (N' : TreeNode) (u : WorldSym),
      σ <:+ τ ∧ nodeAt root τ = some N' ∧ ⟨u, v⟩ ∈ N'.rel ∧ ⟨u, A⟩ ∈ N'.rhsLimit := by
  let u := Formula.freshNat (worldSymsRel N.rel ∪ worldSymsCedent N.core ∪ {v})
  have hne : (N.step? ⟨v, .bbox A⟩).isSome = true := by
    dsimp [TreeNode.step?]
    rw [dite_eq_left hmem]
    rfl
  obtain ⟨stepN, hstep⟩ := Option.isSome_iff_exists.mp hne
  refine ⟨⟨v, .bbox A⟩ :: σ, stepN, u, List.suffix_cons _ _, ?_, ?_, ?_⟩
  · simp [nodeAt, hσ, hstep]
  · dsimp [TreeNode.step?] at hstep
    rw [dite_eq_left hmem] at hstep
    cases hstep
    exact Finset.mem_insert_self _ _
  · dsimp [TreeNode.step?] at hstep
    rw [dite_eq_left hmem] at hstep
    cases hstep
    exact ⟨0, Multiset.mem_singleton_self _⟩

private theorem tree_partial_allL {root : TreeNode} {σ τ : List LabFormula}
    {N₁ N₂ : TreeNode} (hsuf : σ <:+ τ) (h₁ : nodeAt root σ = some N₁)
    (h₂ : nodeAt root τ = some N₂) {v : WorldSym} {A : Formula}
    (hmem : ⟨v, .all A⟩ ∈ N₁.lhsLimit) :
    ∀ C : Formula, C.IsClosed → ⟨v, A.subst0 C⟩ ∈ N₂.lhsLimit := by
  intro C hC
  have ⟨i, hi⟩ := (nodeAt_suffix_mono hsuf h₁ h₂).2 _ hmem
  rcases IntActivity.enumAt_surjective_after (.allL v A C) i with ⟨j, hij, hj⟩
  have hmemj : ⟨v, .all A⟩ ∈ (lhsPhase N₂ j).lhs := (lhsPhase_mono N₂ hij).1 _ hi
  have hnext : lhsPhase N₂ (j + 1) = phaseStep (lhsPhase N₂ j) (.allL v A C) := by
    simp [lhsPhase, hj]
  dsimp [phaseStep] at hnext
  rw [dite_eq_left ⟨hmemj, hC⟩] at hnext
  refine ⟨j + 1, ?_⟩
  rw [hnext]
  exact Set.mem_insert _ _

private theorem tree_partial_allR {root : TreeNode} {σ : List LabFormula} {N : TreeNode}
    (hσ : nodeAt root σ = some N) {v : WorldSym} {A : Formula}
    (hmem : ⟨v, .all A⟩ ∈ N.rhsLimit) :
    ∃ (τ : List LabFormula) (N' : TreeNode) (C : Formula),
      σ <:+ τ ∧ nodeAt root τ = some N' ∧ C.IsClosed ∧ ⟨v, A.subst0 C⟩ ∈ N'.rhsLimit := by
  let P := Formula.freshNat (propSymsCedent N.core ∪ A.propSyms)
  have hne : (N.step? ⟨v, .all A⟩).isSome = true := by
    dsimp [TreeNode.step?]
    rw [dite_eq_left hmem]
    rfl
  obtain ⟨stepN, hstep⟩ := Option.isSome_iff_exists.mp hne
  refine ⟨⟨v, .all A⟩ :: σ, stepN, .prop P, List.suffix_cons _ _, ?_, trivial, ?_⟩
  · simp [nodeAt, hσ, hstep]
  · dsimp [TreeNode.step?] at hstep
    rw [dite_eq_left hmem] at hstep
    cases hstep
    exact ⟨0, Multiset.mem_singleton_self _⟩

/-! ### Canonical Predicate Countermodel and Cut-Free Completeness (`thm:completeness`) -/

/-- Node type of the intuitionistic search tree for a given `root`. -/
abbrev SearchState (root : TreeNode) : Type :=
  { σ : List LabFormula // (nodeAt root σ).isSome }

/-- The proof-search tree node located at a valid search state `s : SearchState root`. -/
noncomputable def searchNodeOf {root : TreeNode} (s : SearchState root) : TreeNode :=
  Option.get (nodeAt root s.1) s.2

/-- Lookup identity recovering `searchNodeOf s` from `nodeAt root s.1`. -/
theorem nodeAt_searchNodeOf {root : TreeNode} (s : SearchState root) :
    nodeAt root s.1 = some (searchNodeOf s) :=
  (Option.some_get s.2).symm

/-- Possible extension `V` of a formula `C` over the proof-search tree `root`
(`def:possible-extensions`). -/
def PossExtTree (root : TreeNode) (C : Formula)
    (V : ULift.{u} (SearchState root) → ULift.{u} WorldSym → Prop) : Prop :=
  (∀ {s₁ s₂ w}, s₁.down.1 <:+ s₂.down.1 → V s₁ w → V s₂ w) ∧
  (∀ (s : ULift.{u} (SearchState root)) (v : WorldSym),
    ⟨v, C⟩ ∈ (searchNodeOf s.down).lhsLimit → V s (ULift.up v)) ∧
  (∀ (s : ULift.{u} (SearchState root)) (v : WorldSym),
    ⟨v, C⟩ ∈ (searchNodeOf s.down).rhsLimit → ¬ V s (ULift.up v))

/-- Minimal possible extension `C^−` of formula `C` over the proof-search tree `root`. -/
noncomputable def minExtTree (root : TreeNode) (C : Formula) :
    ULift.{u} (SearchState root) → ULift.{u} WorldSym → Prop :=
  fun s w => ⟨w.down, C⟩ ∈ (searchNodeOf s.down).lhsLimit

/-- The minimal extension `minExtTree root C` is a possible extension of `C`. -/
theorem minExtTree_possExt (root : TreeNode) (C : Formula) :
    PossExtTree.{u} root C (minExtTree.{u} root C) := by
  refine ⟨?_, fun _ _ h => h, fun s v hR hL => (searchNodeOf s.down).disjoint ⟨v, C⟩ ⟨hL, hR⟩⟩
  intro s₁ s₂ w hsuf hV
  exact (nodeAt_suffix_mono hsuf (nodeAt_searchNodeOf s₁.down)
    (nodeAt_searchNodeOf s₂.down)).2 ⟨w.down, C⟩ hV

/-- Antisymmetry of the list suffix relation. -/
theorem list_suffix_antisymm {α : Type*} {l₁ l₂ : List α} (h1 : l₁ <:+ l₂) (h2 : l₂ <:+ l₁) :
    l₁ = l₂ := by
  rcases h1 with ⟨t, ht⟩
  have hlen := h2.length_le
  rw [← ht, List.length_append] at hlen
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ht0
  simpa using ht

/-- Canonical constant-domain predicate countermodel extracted from the proof-search tree
`root` (`CutElim.tex` Section 6.5). -/
noncomputable abbrev counterPredModel (root : TreeNode) : PredModel.{u} where
  State := ULift.{u} (SearchState root)
  le s₁ s₂ := s₁.down.1 <:+ s₂.down.1
  le_refl _ := List.suffix_refl _
  le_trans h1 h2 := h1.trans h2
  le_antisymm h1 h2 := ULift.ext (Subtype.ext (list_suffix_antisymm h1 h2))
  World := ULift.{u} WorldSym
  rel s w₁ w₂ := ⟨w₁.down, w₂.down⟩ ∈ (searchNodeOf s.down).rel
  rel_mono hsuf hr :=
    (nodeAt_suffix_mono hsuf (nodeAt_searchNodeOf _) (nodeAt_searchNodeOf _)).1 hr
  predDom := {V | ∃ C : Formula, C.IsClosed ∧ PossExtTree.{u} root C V}
  predDom_mono := fun {_} hV {_ _ _} hsuf hVa => by
    rcases hV with ⟨_, _, hmono, _⟩
    exact hmono hsuf hVa
  interp P := minExtTree.{u} root (.prop P)
  interp_mem P := ⟨.prop P, trivial, minExtTree_possExt root (.prop P)⟩

/-- Lemma `sat-compatible-tree` (`CutElim.tex` L195): forcing in `counterPredModel`
is compatible with possible extensions along the proof-search tree. -/
theorem sat_compatible_tree (root : TreeNode) (A : Formula) (σ : ℕ → Formula)
    (hσ : ∀ i, (σ i).IsClosed)
    (ρ : ℕ → (counterPredModel.{u} root).State → (counterPredModel.{u} root).World → Prop)
    (hρ : ∀ i, PossExtTree.{u} root (σ i) (ρ i))
    (s : (counterPredModel.{u} root).State) (v : WorldSym) :
    (⟨v, A.psubst σ⟩ ∈ (searchNodeOf s.down).lhsLimit →
      (counterPredModel.{u} root).sat ρ s (ULift.up v) A) ∧
    (⟨v, A.psubst σ⟩ ∈ (searchNodeOf s.down).rhsLimit →
      ¬ (counterPredModel.{u} root).sat ρ s (ULift.up v) A) := by
  induction A generalizing σ ρ s v with
  | prop P =>
    rw [Formula.psubst_prop]
    simp only [PredModel.sat_prop]
    exact ⟨fun hL => hL,
      fun hR hL => (searchNodeOf s.down).disjoint ⟨v, .prop P⟩ ⟨hL, hR⟩⟩
  | bvar i =>
    rw [Formula.psubst_bvar]
    simp only [PredModel.sat_bvar]
    exact ⟨fun hL => (hρ i).2.1 s v hL, fun hR => (hρ i).2.2 s v hR⟩
  | imp A B ihA ihB =>
    rw [Formula.psubst_imp]
    simp only [PredModel.sat_imp]
    constructor
    · intro hL s' hsuf hAsat
      rcases tree_partial_impL hsuf (nodeAt_searchNodeOf s.down)
          (nodeAt_searchNodeOf s'.down) hL with hAR | hBL
      · exact absurd hAsat ((ihA σ hσ ρ hρ s' v).2 hAR)
      · exact (ihB σ hσ ρ hρ s' v).1 hBL
    · intro hR hall
      rcases tree_partial_impR (nodeAt_searchNodeOf s.down) hR with
        ⟨τ, N', hsuf, hτ, hAL, hBR⟩
      let s' : (counterPredModel.{u} root).State :=
        ULift.up ⟨τ, Option.isSome_iff_exists.mpr ⟨N', hτ⟩⟩
      have hN' : searchNodeOf s'.down = N' := by
        have := nodeAt_searchNodeOf s'.down
        rw [hτ] at this
        exact Option.some.inj this.symm
      rw [← hN'] at hAL hBR
      exact (ihB σ hσ ρ hρ s' v).2 hBR (hall s' hsuf ((ihA σ hσ ρ hρ s' v).1 hAL))
  | box A ih =>
    rw [Formula.psubst_box]
    simp only [PredModel.sat_box]
    constructor
    · intro hL s' w hsuf hrel
      have hwL := tree_partial_boxL hsuf (nodeAt_searchNodeOf s.down)
        (nodeAt_searchNodeOf s'.down) hL hrel
      exact (ih σ hσ ρ hρ s' w.down).1 hwL
    · intro hR hbox
      rcases tree_partial_boxR (nodeAt_searchNodeOf s.down) hR with
        ⟨τ, N', w, hsuf, hτ, hrel, hwR⟩
      let s' : (counterPredModel.{u} root).State :=
        ULift.up ⟨τ, Option.isSome_iff_exists.mpr ⟨N', hτ⟩⟩
      have hN' : searchNodeOf s'.down = N' := by
        have := nodeAt_searchNodeOf s'.down
        rw [hτ] at this
        exact Option.some.inj this.symm
      rw [← hN'] at hrel hwR
      exact (ih σ hσ ρ hρ s' w).2 hwR (hbox s' (ULift.up w) hsuf hrel)
  | bbox A ih =>
    rw [Formula.psubst_bbox]
    simp only [PredModel.sat_bbox]
    constructor
    · intro hL s' u hsuf hrel
      have huL := tree_partial_bboxL hsuf (nodeAt_searchNodeOf s.down)
        (nodeAt_searchNodeOf s'.down) hL hrel
      exact (ih σ hσ ρ hρ s' u.down).1 huL
    · intro hR hbbox
      rcases tree_partial_bboxR (nodeAt_searchNodeOf s.down) hR with
        ⟨τ, N', u, hsuf, hτ, hrel, huR⟩
      let s' : (counterPredModel.{u} root).State :=
        ULift.up ⟨τ, Option.isSome_iff_exists.mpr ⟨N', hτ⟩⟩
      have hN' : searchNodeOf s'.down = N' := by
        have := nodeAt_searchNodeOf s'.down
        rw [hτ] at this
        exact Option.some.inj this.symm
      rw [← hN'] at hrel huR
      exact (ih σ hσ ρ hρ s' u).2 huR (hbbox s' (ULift.up u) hsuf hrel)
  | all A ih =>
    rw [Formula.psubst_all]
    simp only [PredModel.sat_all]
    constructor
    · intro hL s' hsuf V hV
      rcases hV with ⟨C, hC, hCV⟩
      have hCL := tree_partial_allL hsuf (nodeAt_searchNodeOf s.down)
        (nodeAt_searchNodeOf s'.down) hL C hC
      rw [Formula.subst0_psubst_lift] at hCL
      refine (ih (Formula.consSubst C σ) ?_ (consEnv V ρ) ?_ s' v).1 hCL
      · intro i
        cases i with
        | zero => rw [consSubst_zero_eq]; exact hC
        | succ j => rw [consSubst_succ_eq]; exact hσ j
      · intro i
        cases i with
        | zero => rw [consSubst_zero_eq, consEnv_zero]; exact hCV
        | succ j => rw [consSubst_succ_eq, consEnv_succ]; exact hρ j
    · intro hR hall
      rcases tree_partial_allR (nodeAt_searchNodeOf s.down) hR with
        ⟨τ, N', C, hsuf, hτ, hC, hCR⟩
      let s' : (counterPredModel.{u} root).State :=
        ULift.up ⟨τ, Option.isSome_iff_exists.mpr ⟨N', hτ⟩⟩
      have hN' : searchNodeOf s'.down = N' := by
        have := nodeAt_searchNodeOf s'.down
        rw [hτ] at this
        exact Option.some.inj this.symm
      rw [← hN'] at hCR
      rw [Formula.subst0_psubst_lift] at hCR
      have hVmem : minExtTree.{u} root C ∈ (counterPredModel.{u} root).predDom :=
        ⟨C, hC, minExtTree_possExt root C⟩
      have hmin := hall s' hsuf (minExtTree.{u} root C) hVmem
      refine (ih (Formula.consSubst C σ) ?_ (consEnv (minExtTree.{u} root C) ρ) ?_ s' v).2
        hCR hmin
      · intro i
        cases i with
        | zero => rw [consSubst_zero_eq]; exact hC
        | succ j => rw [consSubst_succ_eq]; exact hσ j
      · intro i
        cases i with
        | zero => rw [consSubst_zero_eq, consEnv_zero]; exact minExtTree_possExt root C
        | succ j => rw [consSubst_succ_eq, consEnv_succ]; exact hρ j

private theorem exists_closedAt (C : Formula) : ∃ k, C.ClosedAt k := by
  induction C with
  | prop _ => exact ⟨0, trivial⟩
  | bvar i => exact ⟨i + 1, Nat.lt_succ_self i⟩
  | imp A B ihA ihB =>
    rcases ihA with ⟨k₁, h1⟩
    rcases ihB with ⟨k₂, h2⟩
    exact ⟨max k₁ k₂, h1.mono (Nat.le_max_left _ _), h2.mono (Nat.le_max_right _ _)⟩
  | box A ih | bbox A ih => exact ih
  | all A ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k, hk.mono (Nat.le_succ k)⟩

/-- Corollary `P-is-comprehensive` (`CutElim.tex` L294): the canonical predicate countermodel
satisfies full comprehension. -/
theorem counterPredModel_isComprehensive (root : TreeNode) :
    (counterPredModel.{u} root).IsComprehensive := by
  intro C ρ hρ
  have hEx : ∀ i, ∃ D : Formula, D.IsClosed ∧ PossExtTree.{u} root D (ρ i) := hρ
  let σ : ℕ → Formula := fun i => Classical.choose (hEx i)
  have hσClosed : ∀ i, (σ i).IsClosed := fun i => (Classical.choose_spec (hEx i)).1
  have hσExt : ∀ i, PossExtTree.{u} root (σ i) (ρ i) :=
    fun i => (Classical.choose_spec (hEx i)).2
  rcases exists_closedAt C with ⟨k, hk⟩
  refine ⟨C.psubst σ, Formula.closedAt_psubst hk (fun i _ => hσClosed i), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s₁ s₂ w hsuf hsat
    have hρmem : ∀ i, ρ i ∈ (counterPredModel.{u} root).predDom := hρ
    exact (counterPredModel.{u} root).sat_mono hρmem hsuf w hsat
  · intro s v hL
    exact (sat_compatible_tree root C σ hσClosed ρ hσExt s v).1 hL
  · intro s v hR
    exact (sat_compatible_tree root C σ hσClosed ρ hσExt s v).2 hR

/-- Theorem `thm:completeness` (`CutElim.tex` L20): validity in all comprehensive
constant-domain predicate models implies cut-free `MLabIKt2` provability. -/
theorem intuitionistic_cut_free_completeness {A : Formula} (hA : A.IsClosed)
    (hvalid : ∀ (M : PredModel.{u}), M.IsComprehensive → M.Valid A) :
    MLabIKt2.ProvableFormula false A := by
  by_contra hun
  let root : TreeNode :=
    { rel := ∅
      core := 0
      closedCore := isClosedCedent_zero
      lhs0 := ∅
      closedL0 := fun _ h => absurd h (Set.notMem_empty _)
      coreSub := fun _ h => absurd h (Multiset.notMem_zero _)
      rhs0 := {⟨0, A⟩}
      closedR0 := isClosedCedent_singleton.mpr hA
      unprovCore := hun
      coreRed := fun {R' Γ' Θ Δ'} _ hΓ _ _ hderiv => by
        have hΓ0 : Γ' = 0 := Multiset.eq_zero_of_forall_notMem hΓ
        simpa [hΓ0] using hderiv }
  let M := counterPredModel.{u} root
  have hcomp : M.IsComprehensive := counterPredModel_isComprehensive root
  let s₀ : M.State := ULift.up ⟨[], by simp [nodeAt]⟩
  have hval := hvalid M hcomp s₀ (ULift.up 0)
  have hN0 : searchNodeOf s₀.down = root := by
    have h := nodeAt_searchNodeOf s₀.down
    simp only [s₀, nodeAt] at h
    exact Option.some.inj h.symm
  have hR : ⟨0, A.psubst (fun _ => .prop 0)⟩ ∈ (searchNodeOf s₀.down).rhsLimit := by
    rw [hN0, Formula.psubst_closed hA]
    exact ⟨0, Multiset.mem_singleton_self _⟩
  have hnot := (sat_compatible_tree.{u} root A (fun _ => .prop 0) (fun _ => trivial)
    (fun _ => M.interp 0) (fun _ => minExtTree_possExt root (.prop 0)) s₀ 0).2 hR
  exact hnot hval

/-- Corollary (`CutElim.tex` L24): validity in all comprehensive birelational models implies
cut-free `LabIKt2` provability. -/
theorem birel_cut_free_completeness {A : Formula} (hA : A.IsClosed)
    (hvalid : ∀ (B : BirelModel.{u}), B.IsComprehensive → B.Valid A) :
    LabIKt2.ProvableFormula false A :=
  mlabIKt2_to_labIKt2_formula
    (intuitionistic_cut_free_completeness hA (birel_valid_to_pred_valid hvalid))

end

end Papers.arxiv_2602_06253
