module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Steffen Staab,
   "Causality and Minimal Supports in Recursive Datalog", arXiv:2607.16443,
   https://arxiv.org/abs/2607.16443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16443.Reachability
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Program Invariance, Support Invariance, and Proof-Tree Divergence

Formalizes Section 5 of *Causality and Minimal Supports in Recursive Datalog*
(`arXiv:2607.16443`, `main.tex:443-548`), including Example `ex:two-tc-programs`, Theorem
`thm:program-invariance`, Corollary `cor:support-invariance`, and Proposition
`prop:proof-tree-divergence`.

## Main definitions

* `Papers.arxiv_2607_16443.FixedGoalEquiv`: fixed-goal equivalence of two positive Datalog
  programs `P₁, P₂` for a ground atom `A` over finite extensional databases (`main.tex:478-484`).
* `Papers.arxiv_2607_16443.tcRightRecRule`, `tcRightProg`: right-recursive transitive-closure
  formulation (`ex:two-tc-programs`).
* `Papers.arxiv_2607_16443.loopDb`, `loopInstance`, `loopProofTree`: concrete self-loop instance
  and infinite family of finite proof trees (`prop:proof-tree-divergence`).

## Main results

* `Papers.arxiv_2607_16443.thm_program_invariance`: Theorem `thm:program-invariance`
  (`main.tex:491-498`).
* `Papers.arxiv_2607_16443.cor_support_invariance`: Corollary `cor:support-invariance`
  (`main.tex:506-516`).
* `Papers.arxiv_2607_16443.tc_left_right_fixedGoalEquiv` and
  `Papers.arxiv_2607_16443.tc_left_right_minimalSupports_eq`: Example `ex:two-tc-programs`.
* `Papers.arxiv_2607_16443.prop_proof_tree_divergence`: Proposition `prop:proof-tree-divergence`
  (`main.tex:523-528`).
-/

public section

namespace Papers.arxiv_2607_16443

universe u v w₁ w₂ t

section ProgramAndSupportInvariance

variable {Sig : Signature.{u, v}} {Var₁ : Type w₁} {Var₂ : Type w₂} {Const : Type t}

/-- Fixed-goal equivalence (`main.tex:478-484`): positive Datalog programs `P₁` and `P₂` over the
same signature are equivalent for ground atom `A` over all finite extensional databases. -/
def FixedGoalEquiv [DecidableEq Const] (P₁ : Program Sig Var₁ Const)
    (P₂ : Program Sig Var₂ Const) (A : GroundAtom Sig Const) : Prop :=
  ∀ E : Database Sig Const, Entails P₁ E A ↔ Entails P₂ E A

/-- **Theorem `thm:program-invariance`** (`main.tex:491-498`):
if `P₁` and `P₂` are fixed-goal equivalent for `I.goal` over finite extensional databases, then
they induce the same minimal endogenous supports and the same support hypergraph over `I`. -/
theorem thm_program_invariance [DecidableEq Const]
    {P₁ : Program Sig Var₁ Const} {P₂ : Program Sig Var₂ Const}
    {I : PartitionedInstance Sig Const} (hEq : FixedGoalEquiv P₁ P₂ I.goal) :
    minimalSupports P₁ I = minimalSupports P₂ I ∧
      supportHypergraph P₁ I = supportHypergraph P₂ I := by
  have hSupp : minimalSupports P₁ I = minimalSupports P₂ I := by
    ext S
    rw [mem_minimalSupports_iff, mem_minimalSupports_iff, isMinimalSupport_iff,
      isMinimalSupport_iff]
    constructor
    · rintro ⟨⟨hsub, hEnt⟩, hMin⟩
      refine ⟨⟨hsub, (hEq _).mp hEnt⟩, fun S' hS' hEnt' => hMin S' hS' ((hEq _).mpr hEnt')⟩
    · rintro ⟨⟨hsub, hEnt⟩, hMin⟩
      refine ⟨⟨hsub, (hEq _).mpr hEnt⟩, fun S' hS' hEnt' => hMin S' hS' ((hEq _).mp hEnt')⟩
  refine ⟨hSupp, ?_⟩
  cases h1 : supportHypergraph P₁ I
  cases h2 : supportHypergraph P₂ I
  have hV : (supportHypergraph P₁ I).vertexSet = (supportHypergraph P₂ I).vertexSet := by
    rw [supportHypergraph_vertexSet, supportHypergraph_vertexSet]
  have hE : (supportHypergraph P₁ I).edgeSet = (supportHypergraph P₂ I).edgeSet := by
    ext e
    rw [mem_supportHypergraph_edgeSet_iff, mem_supportHypergraph_edgeSet_iff, hSupp]
  rw [h1, h2] at hV hE
  cases hV
  cases hE
  rfl

/-- **Corollary `cor:support-invariance`** (`main.tex:506-516`):
if `S_{P₁, D, A} = S_{P₂, D, A}`, then `P₁` and `P₂` induce the same actual causes, counterfactual
causes, responsibilities, and deletion robustness radius for `A` over `D`. -/
theorem cor_support_invariance [DecidableEq Const]
    {P₁ : Program Sig Var₁ Const} {P₂ : Program Sig Var₂ Const}
    {I : PartitionedInstance Sig Const}
    (hEq : minimalSupports P₁ I = minimalSupports P₂ I) :
    (∀ τ ∈ I.endog, IsActualCause P₁ I τ ↔ IsActualCause P₂ I τ) ∧
      (∀ τ ∈ I.endog, IsCounterfactualCause P₁ I τ ↔ IsCounterfactualCause P₂ I τ) ∧
      (∀ τ ∈ I.endog, responsibility P₁ I τ = responsibility P₂ I τ) ∧
      robustnessRadius P₁ I = robustnessRadius P₂ I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ hτ
    rw [isActualCause_iff_exists_mem_minimalSupports hτ,
      isActualCause_iff_exists_mem_minimalSupports hτ, hEq]
  · intro τ hτ
    rw [isCounterfactualCause_iff_forall_mem_minimalSupports hτ,
      isCounterfactualCause_iff_forall_mem_minimalSupports hτ, hEq]
  · intro τ hτ
    rw [(prop_responsibility P₁ I hτ).1, (prop_responsibility P₂ I hτ).1, hEq]
  · rw [robustnessRadius_eq_transversalNumber, robustnessRadius_eq_transversalNumber, hEq]

end ProgramAndSupportInvariance

section TwoTransitiveClosurePrograms

variable {Const : Type*}

/-- Right-recursive rule `Path(x, y) ← Path(x, z), Edge(z, y)` (`ex:two-tc-programs`,
`main.tex:463`). -/
def tcRightRecRule (Const : Type*) : Rule tcSig (Fin 3) Const where
  head := pathTermAtom (.var 0) (.var 1)
  body := [.inr (pathTermAtom (.var 0) (.var 2)), .inl (edgeTermAtom (.var 2) (.var 1))]
  safe v hv := by
    obtain ⟨i, hi⟩ := Atom.hasVar_iff.mp hv
    fin_cases i
    · refine ⟨.inr (pathTermAtom (.var 0) (.var 2)), List.mem_cons_self,
        (termAtomHasVar_inr v _).mpr (Atom.hasVar_iff.mpr ⟨0, hi⟩)⟩
    · refine ⟨.inl (edgeTermAtom (.var 2) (.var 1)),
        List.mem_cons_of_mem _ List.mem_cons_self,
        (termAtomHasVar_inl v _).mpr (Atom.hasVar_iff.mpr ⟨1, hi⟩)⟩

/-- Right-recursive positive-length transitive-closure program (`ex:two-tc-programs`,
`main.tex:457-464`). -/
def tcRightProg (Const : Type*) [DecidableEq Const] : Program tcSig (Fin 3) Const :=
  {tcBaseRule Const, tcRightRecRule Const}

/-- Exact reachability characterization of the right-recursive transitive-closure program. -/
theorem tcRightProg_entails_path_iff [DecidableEq Const] (S : Database tcSig Const) (a b : Const) :
    Entails (tcRightProg Const) S (.inr (pathAtom a b)) ↔
      Relation.TransGen (dbDigraph S).Adj a b := by
  constructor
  · intro hEnt
    obtain ⟨n, hn⟩ := mem_leastFixpoint_iff.mp ((entails_inr_iff _ _ _).mp hEnt)
    clear hEnt
    induction n generalizing a b with
    | zero =>
      rw [kleeneSeq_zero] at hn
      exact False.elim hn
    | succ n ih =>
      rw [kleeneSeq_succ] at hn
      rcases hn with hprev | hstep
      · exact ih a b hprev
      · obtain ⟨r, hr, ν, _, hbody, hhead⟩ := mem_immediateConsequence_iff.mp hstep
        simp only [tcRightProg, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · rw [tcBaseRule_head, pathTermAtom_eval, Term.eval_var, Term.eval_var] at hhead
          obtain ⟨rfl, rfl⟩ := pathAtom_eq_iff.mp hhead
          have he : edgeAtom (ν 0) (ν 1) ∈ S := by
            have hmem := hbody (.inl (edgeTermAtom (.var 0) (.var 1)))
              (by rw [tcBaseRule_body]; exact List.mem_singleton_self _)
            rw [bodyAtomSatisfied_inl, edgeTermAtom_eval, Term.eval_var, Term.eval_var] at hmem
            exact hmem
          exact Relation.TransGen.single (dbDigraph_adj_iff.mpr he)
        · dsimp only [tcRightRecRule] at hhead
          rw [pathTermAtom_eval, Term.eval_var, Term.eval_var] at hhead
          obtain ⟨rfl, rfl⟩ := pathAtom_eq_iff.mp hhead
          have hp : pathAtom (ν 0) (ν 2) ∈ kleeneSeq (tcRightProg Const) S n := by
            have hmem := hbody (.inr (pathTermAtom (.var 0) (.var 2))) (by simp [tcRightRecRule])
            rw [bodyAtomSatisfied_inr, pathTermAtom_eval, Term.eval_var, Term.eval_var] at hmem
            exact hmem
          have he : edgeAtom (ν 2) (ν 1) ∈ S := by
            have hmem := hbody (.inl (edgeTermAtom (.var 2) (.var 1))) (by simp [tcRightRecRule])
            rw [bodyAtomSatisfied_inl, edgeTermAtom_eval, Term.eval_var, Term.eval_var] at hmem
            exact hmem
          exact Relation.TransGen.tail (ih (ν 0) (ν 2) hp) (dbDigraph_adj_iff.mpr he)
  · intro hWalk
    induction hWalk with
    | @single y hEdge =>
      let ν : Fin 3 → Const := fun i => if i.1 = 0 then a else y
      have hhead : (tcBaseRule Const).head.eval ν = pathAtom a y := by
        rw [tcBaseRule_head, pathTermAtom_eval, Term.eval_var, Term.eval_var]
        rfl
      rw [← hhead]
      refine entails_of_rule (by simp [tcRightProg]) fun atm hatm => ?_
      rw [tcBaseRule_body, List.mem_singleton] at hatm
      subst hatm
      rw [evalTermAtom_inl, edgeTermAtom_eval, Term.eval_var, Term.eval_var, entails_inl_iff]
      exact dbDigraph_adj_iff.mp hEdge
    | @tail y z _ hEdge ih =>
      let ν : Fin 3 → Const := fun i => if i.1 = 0 then a else if i.1 = 1 then z else y
      have hhead : (tcRightRecRule Const).head.eval ν = pathAtom a z := by
        dsimp only [tcRightRecRule]
        rw [pathTermAtom_eval, Term.eval_var, Term.eval_var]
        rfl
      rw [← hhead]
      refine entails_of_rule (by simp [tcRightProg]) fun atm hatm => ?_
      simp only [tcRightRecRule, List.mem_cons, List.not_mem_nil, or_false] at hatm
      rcases hatm with rfl | rfl
      · rw [evalTermAtom_inr, pathTermAtom_eval, Term.eval_var, Term.eval_var]
        exact ih
      · rw [evalTermAtom_inl, edgeTermAtom_eval, Term.eval_var, Term.eval_var, entails_inl_iff]
        exact dbDigraph_adj_iff.mp hEdge

/-- **Example `ex:two-tc-programs`** (`main.tex:452-472`):
left- and right-recursive transitive closure are fixed-goal equivalent for every `Path(s, t)`
and therefore induce identical minimal endogenous supports. -/
theorem tc_left_right_fixedGoalEquiv [DecidableEq Const] (s t : Const) :
    FixedGoalEquiv (tcProg Const) (tcRightProg Const) (.inr (pathAtom s t)) := fun E =>
  (tcProg_entails_path_iff E s t).trans (tcRightProg_entails_path_iff E s t).symm

theorem tc_left_right_minimalSupports_eq [DecidableEq Const] {s t : Const}
    {I : PartitionedInstance tcSig Const} (hgoal : I.goal = .inr (pathAtom s t)) :
    minimalSupports (tcProg Const) I = minimalSupports (tcRightProg Const) I :=
  (thm_program_invariance (hgoal ▸ tc_left_right_fixedGoalEquiv s t)).1

end TwoTransitiveClosurePrograms

section ProofTreeDivergence

/-- The three-edge self-loop database `D = {Edge(0, 1), Edge(1, 1), Edge(1, 2)}` representing
`s = 0, a = 1, t = 2` (`prop:proof-tree-divergence`, `main.tex:531, 940`). -/
def loopDb : Database tcSig ℕ :=
  {edgeAtom 0 1, edgeAtom 1 1, edgeAtom 1 2}

/-- All-endogenous partitioned instance `(∅, loopDb, Path(0, 2))` (`main.tex:531-532`). -/
def loopInstance : PartitionedInstance tcSig ℕ where
  exog := ∅
  endog := loopDb
  goal := .inr (pathAtom 0 2)
  disjoint := Finset.disjoint_empty_left _

private theorem mem_loopDb_01 : edgeAtom 0 1 ∈ loopDb := by simp [loopDb]

private theorem mem_loopDb_11 : edgeAtom 1 1 ∈ loopDb := by simp [loopDb]

private theorem mem_loopDb_12 : edgeAtom 1 2 ∈ loopDb := by simp [loopDb]

/-- Auxiliary family of finite proof trees for `Path(1, 2)` unfolding the self-loop
`Path(1, 2) ← Edge(1, 1), Path(1, 2)` exactly `k` times before closing with the base rule
(`main.tex:534-537, 949-957`). -/
def loopProofTreeAux : ℕ → ProofTree (tcProg ℕ) loopDb (.inr (pathAtom 1 2))
  | 0 => ProofTree.tcBase mem_loopDb_12
  | k + 1 => ProofTree.tcRec mem_loopDb_11 (loopProofTreeAux k)

/-- Infinite family of distinct finite proof trees for `Path(0, 2)` over `loopDb`
(`main.tex:532-537, 945-957`). -/
def loopProofTree (k : ℕ) : ProofTree (tcProg ℕ) loopDb (.inr (pathAtom 0 2)) :=
  ProofTree.tcRec mem_loopDb_01 (loopProofTreeAux k)

private theorem loopProofTreeAux_depth (k : ℕ) : (loopProofTreeAux k).depth = k + 1 := by
  induction k with
  | zero => exact ProofTree.tcBase_depth _
  | succ k ih =>
    rw [loopProofTreeAux, ProofTree.tcRec_depth, ih]
    omega

theorem loopProofTree_depth (k : ℕ) : (loopProofTree k).depth = k + 2 := by
  rw [loopProofTree, ProofTree.tcRec_depth, loopProofTreeAux_depth]
  omega

theorem loopProofTree_injective : Function.Injective loopProofTree := by
  intro k₁ k₂ h
  have hd := congrArg ProofTree.depth h
  rw [loopProofTree_depth, loopProofTree_depth] at hd
  omega

theorem loopInstance_proofTree_infinite :
    Infinite (ProofTree (tcProg ℕ) loopDb (.inr (pathAtom 0 2))) :=
  Infinite.of_injective loopProofTree loopProofTree_injective

/-- Every support of `Path(0, 2)` inside `loopDb` contains `{Edge(0, 1), Edge(1, 2)}`, which is
the unique minimal endogenous support (`main.tex:539-542, 959-973`). -/
theorem loopInstance_minimalSupports_eq :
    minimalSupports (tcProg ℕ) loopInstance = {{edgeAtom 0 1, edgeAtom 1 2}} := by
  let S₀ : Database tcSig ℕ := {edgeAtom 0 1, edgeAtom 1 2}
  have hS₀_ent : Entails (tcProg ℕ) S₀ (.inr (pathAtom 0 2)) := by
    rw [tcProg_entails_path_iff]
    exact Relation.TransGen.head (b := 1) (dbDigraph_adj_iff.mpr (by simp [S₀]))
      (Relation.TransGen.single (dbDigraph_adj_iff.mpr (by simp [S₀])))
  have hS₀_sub_all : ∀ S ⊆ loopDb, Entails (tcProg ℕ) S (.inr (pathAtom 0 2)) → S₀ ⊆ S := by
    intro S hS hEnt
    have hWalk := (tcProg_entails_path_iff S 0 2).mp hEnt
    have h01 : edgeAtom 0 1 ∈ S := by
      have hhead : ∃ y, (dbDigraph S).Adj 0 y := by
        have hstep : ∀ {a b}, Relation.TransGen (dbDigraph S).Adj a b →
            ∃ y, (dbDigraph S).Adj a y := by
          intro a b hab
          induction hab using Relation.TransGen.head_induction_on with
          | single h => exact ⟨_, h⟩
          | head h _ _ => exact ⟨_, h⟩
        exact hstep hWalk
      obtain ⟨y, hy⟩ := hhead
      have hmem := hS (dbDigraph_adj_iff.mp hy)
      simp only [loopDb, Finset.mem_insert, Finset.mem_singleton, edgeAtom_eq_iff] at hmem
      have hy1 : y = 1 := by omega
      subst hy1
      exact dbDigraph_adj_iff.mp hy
    have h12 : edgeAtom 1 2 ∈ S := by
      have htail : ∃ y, (dbDigraph S).Adj y 2 := by
        cases hWalk with
        | single h => exact ⟨0, h⟩
        | tail _ h => exact ⟨_, h⟩
      obtain ⟨y, hy⟩ := htail
      have hmem := hS (dbDigraph_adj_iff.mp hy)
      simp only [loopDb, Finset.mem_insert, Finset.mem_singleton, edgeAtom_eq_iff] at hmem
      have hy1 : y = 1 := by omega
      subst hy1
      exact dbDigraph_adj_iff.mp hy
    intro e he
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  ext S
  rw [mem_minimalSupports_iff (P := tcProg ℕ), isMinimalSupport_iff (P := tcProg ℕ),
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hSsub, hEnt⟩, hMin⟩
    have hEnt' : Entails (tcProg ℕ) S (.inr (pathAtom 0 2)) := by
      simpa only [loopInstance, Finset.empty_union] using hEnt
    have hSub : S₀ ⊆ S := hS₀_sub_all S hSsub hEnt'
    by_contra hne
    have hssub : S₀ ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hSub, Ne.symm hne⟩
    exact hMin S₀ hssub (by simpa only [loopInstance, Finset.empty_union] using hS₀_ent)
  · rintro rfl
    refine ⟨⟨?_, by simpa only [loopInstance, Finset.empty_union] using hS₀_ent⟩, ?_⟩
    · intro e he
      simp only [loopInstance, loopDb, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      tauto
    · intro S' hS' hEnt'
      simp only [loopInstance, Finset.empty_union] at hEnt'
      have hS'sub : S' ⊆ loopDb := hS'.subset.trans fun e he => by
        simp only [loopDb, Finset.mem_insert, Finset.mem_singleton] at he ⊢
        tauto
      exact hS'.not_subset (hS₀_sub_all S' hS'sub hEnt')

/-- **Proposition `prop:proof-tree-divergence`** (`main.tex:523-528`):
there exist a fixed positive recursive Datalog program (`Π_tc`), a finite all-endogenous database
`D`, and a ground atom `A` such that `A` has infinitely many finite proof trees over `D`, while
`S_{Π_tc, D, A}` contains exactly one minimal endogenous support. -/
theorem prop_proof_tree_divergence :
    ¬ IsNonrecursive (tcProg ℕ) ∧
      ∃ (D : Database tcSig ℕ) (A : GroundAtom tcSig ℕ),
        let I : PartitionedInstance tcSig ℕ := ⟨∅, D, A, Finset.disjoint_empty_left _⟩
        Entails (tcProg ℕ) D A ∧
          Infinite (ProofTree (tcProg ℕ) D A) ∧
          (minimalSupports (tcProg ℕ) I).card = 1 := by
  refine ⟨?_, loopDb, .inr (pathAtom 0 2), ?_, loopInstance_proofTree_infinite, ?_⟩
  · intro hNonrec
    apply isNonrecursive_iff.mp hNonrec .path
    refine Relation.TransGen.single (idbDepRel_iff.mpr ⟨tcRecRule ℕ, tcRecRule_mem_tcProg, ?_,
      .inr (pathTermAtom (.var 2) (.var 1)), ?_, pathTermAtom (.var 2) (.var 1), rfl, rfl⟩)
    · rw [tcRecRule_head]
    · rw [tcRecRule_body]; simp
  · exact (loopProofTree 0).entails
  · change (minimalSupports (tcProg ℕ) loopInstance).card = 1
    rw [loopInstance_minimalSupports_eq, Finset.card_singleton]

end ProofTreeDivergence

end Papers.arxiv_2607_16443
