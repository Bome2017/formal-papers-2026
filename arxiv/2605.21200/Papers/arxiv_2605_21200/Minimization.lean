module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lydia Kondylidou, Jasmin Blanchette, Marijn
   J. H. Heule, "Tao's Equational Proof Challenge Accepted (Technical Report)",
   arXiv:2605.21200, https://arxiv.org/abs/2605.21200. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2605_21200.Superposition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Lemma Abstraction, Dependency DAGs, and Three-Segment Proof Minimization

This module formalizes Sections 4 and 5 of Lydia Kondylidou, Jasmin Blanchette, and
Marijn J. H. Heule, *Tao's Equational Proof Challenge Accepted (Technical Report)*
(`arXiv:2605.21200`):

- The three lemma problem variants (big-step, small-step, abstracted) and soundness of replacing
  a lemma in small-step problems with its proved abstraction (Section 4).
- Mixed Vampire/Twee equational proof steps and sequential mixed proofs (`MixedProof`), where
  Vampire steps count as 1 step and Twee equality chains count by cumulative rewrite steps
  (Sections 4 and 5.3).
- Acyclic lemma dependency graphs (`LemmaDAG`) built on Mathlib's `Digraph` and `Cslib`'s
  `Relation.Acyclic`, direct vs. indirect (transitive) dependencies, soundness via well-founded
  induction on finite DAGs, unreferenced-lemma pruning, and α-equivalence merging
  (Section 5.1).
- Three-segment proof construction (departure lemma, arrival lemma, conjecture), concatenation,
  exclusion of Segment 2 when Segment 3 does not depend on the arrival lemma, and shortest-proof
  selection (Sections 5.2–5.3).
- Concrete instantiation of Example 7 (`ex:landing-kickoff-example`, 7 steps reduced to 5 steps).

## Main definitions

- `ProblemVariant`, `problemAxioms`: big-step, small-step, and abstracted problem axiom sets.
- `LemmaProofStep`, `MixedProof`: mixed superposition / Twee chain steps and sequential proofs.
- `LemmaDAG`: finite dependency DAG on lemmas with direct/indirect dependencies and step counts.
- `ThreeSegmentProof`: three-segment departure/arrival proof decomposition.

## Main results

- `smallStep_replace_abstraction_sound`: soundness of abstracted-lemma substitution in small-step
  problems (Section 4).
- `LemmaDAG.sound`, `LemmaDAG.prunedSteps_le_totalSteps`, `LemmaDAG.pruneTo_valid`: soundness and
  non-increasing step count of dependency-DAG pruning (Section 5.1).
- `LemmaDAG.alphaMerge_sound`: semantic preservation under α-equivalence merging (Section 5.1).
- `ThreeSegmentProof.concat_sound`, `ThreeSegmentProof.pruneSeg2_sound`,
  `ThreeSegmentProof.pruneSeg2_length_le`: soundness and length reduction of three-segment proof
  combination and Segment-2 exclusion (Sections 5.2–5.3).
- `example7_baseline_acyclic`, `example7_pruned_shorter`: Example 7 (`ex:landing-kickoff-example`).
-/

namespace Papers.arxiv_2605_21200

open FirstOrder FirstOrder.Language

universe u v w

public section

/-! ### Section 4: Problem Variants and Mixed Vampire/Twee Steps -/

/-- The three problem variants generated for each lemma in a baseline direct proof
(Section 4, `main.tex:450-471`). -/
inductive ProblemVariant : Type where
  /-- Big-step problem: original axioms only. -/
  | bigStep
  /-- Small-step problem: original axioms together with all previously derived lemmas. -/
  | smallStep
  /-- Abstracted problem: original axioms only, targeting a generalized lemma. -/
  | abstracted
  deriving DecidableEq

/-- Axiom set supplied to the provers for each `ProblemVariant` given base axioms `Ax` and
previously derived lemmas `prior` (Section 4). -/
def problemAxioms {L : Language.{u, v}} {α : Type w}
    (Ax prior : Set (UnitEq L α)) : ProblemVariant → Set (UnitEq L α)
  | ProblemVariant.bigStep => Ax
  | ProblemVariant.smallStep => Ax ∪ prior
  | ProblemVariant.abstracted => Ax

/-- A single mixed-prover lemma derivation step from available equations `Ax`, recording its
exact step count `n` (Sections 4 and 5.3):
- a Vampire superposition step derives `e` in `1` step;
- a Twee equality chain derives `e` in `n` single-rewrite steps;
- an abstracted derivation proves a generalization `eAbs` of `e` in `n` steps. -/
inductive LemmaProofStep {L : Language.{u, v}} {α : Type w}
    (Ax : Set (UnitEq L α)) : UnitEq L α → ℕ → Prop where
  /-- One Vampire superposition (or parallel superposition) step deriving a positive equation. -/
  | vampire {e : UnitEq L α}
      (h : SupStep ((fun eq ↦ UnitClause.eq eq.lhs eq.rhs) '' Ax) (UnitClause.eq e.lhs e.rhs)) :
      LemmaProofStep Ax e 1
  /-- A Twee equality chain of length `n` deriving `e.lhs = e.rhs`. -/
  | twee {e : UnitEq L α} {n : ℕ} (h : TweeChain Ax e.lhs e.rhs n) :
      LemmaProofStep Ax e n
  /-- Proof of an abstraction `eAbs` of `e` in `n` steps (Section 4, abstracted problems). -/
  | abstract {e eAbs : UnitEq L α} {n : ℕ}
      (hAbs : eAbs.IsAbstraction e) (h : LemmaProofStep Ax eAbs n) :
      LemmaProofStep Ax e n

private theorem supStep_mono {L : Language.{u, v}} {α : Type w}
    {P₁ P₂ : Set (UnitClause L α)} {c : UnitClause L α}
    (hsub : P₁ ⊆ P₂) (h : SupStep P₁ c) : SupStep P₂ c := by
  cases h with
  | eqRes hmem hu => exact SupStep.eqRes (hsub hmem) hu
  | sup h₁ h₂ hμ =>
    exact SupStep.sup (h₁.imp (fun h ↦ hsub h) (fun h ↦ hsub h))
      (h₂.imp (fun h ↦ hsub h) (fun h ↦ hsub h)) hμ
  | parSup h₁ h₂ hμ =>
    exact SupStep.parSup (h₁.imp (fun h ↦ hsub h) (fun h ↦ hsub h)) (hsub h₂) hμ

/-- Monotonicity of `LemmaProofStep` with respect to available axioms. -/
theorem LemmaProofStep.mono {L : Language.{u, v}} {α : Type w}
    {Ax₁ Ax₂ : Set (UnitEq L α)} {e : UnitEq L α} {n : ℕ}
    (hsub : Ax₁ ⊆ Ax₂) (h : LemmaProofStep Ax₁ e n) : LemmaProofStep Ax₂ e n := by
  induction h with
  | vampire hsup =>
    exact LemmaProofStep.vampire (supStep_mono (Set.image_mono hsub) hsup)
  | twee hch =>
    exact LemmaProofStep.twee (tweeChain_mono hsub hch)
  | abstract hAbs _ ih =>
    exact LemmaProofStep.abstract hAbs ih

/-- Soundness of `LemmaProofStep`: every derived equation holds universally in any nonempty
`L`-structure `M` satisfying `Ax`. -/
theorem LemmaProofStep.sound {L : Language.{u, v}} {α : Type w} {M : Type*}
    [L.Structure M] [Nonempty M] {Ax : Set (UnitEq L α)} {e : UnitEq L α} {n : ℕ}
    (hAx : UnitEq.RealizeSet M Ax) (h : LemmaProofStep Ax e n) : e.Realize M := by
  induction h with
  | @vampire e hsup =>
    have hP : ∀ cl ∈ (fun eq : UnitEq L α ↦ UnitClause.eq eq.lhs eq.rhs) '' Ax, cl.Realize M := by
      rintro _ ⟨eq, heq, rfl⟩
      exact (UnitClause.realize_eq_iff eq.lhs eq.rhs).mpr ((UnitEq.realizeSet_iff Ax).mp hAx eq heq)
    exact (UnitClause.realize_eq_iff e.lhs e.rhs).mp (hsup.sound hP)
  | @twee e _ hch =>
    exact tweeChain_sound hAx hch
  | abstract hAbs _ ih =>
    exact hAbs.realize ih

/-- Soundness of abstracted-lemma replacement in small-step problems (Section 4,
`main.tex:479-483`): if `eAbs` is a proved abstraction of `e`, replacing `e` by `eAbs` in the
available axioms of a small-step problem preserves semantic soundness for every downstream
lemma derived from the updated small-step problem. -/
theorem smallStep_replace_abstraction_sound {L : Language.{u, v}} {α : Type w} {M : Type*}
    [L.Structure M] [Nonempty M] {Ax prior : Set (UnitEq L α)}
    {e eAbs target : UnitEq L α} {nAbs nTarget : ℕ}
    (hAx : UnitEq.RealizeSet M Ax)
    (hPrior : UnitEq.RealizeSet M prior)
    (hAbs : eAbs.IsAbstraction e)
    (hProvAbs : LemmaProofStep (problemAxioms Ax prior ProblemVariant.abstracted) eAbs nAbs)
    (hProvTarget : LemmaProofStep (problemAxioms Ax (prior ∪ {eAbs}) ProblemVariant.smallStep)
      target nTarget) :
    e.Realize M ∧ target.Realize M := by
  have heAbs : eAbs.Realize M := hProvAbs.sound hAx
  have hAll : UnitEq.RealizeSet M (problemAxioms Ax (prior ∪ {eAbs}) ProblemVariant.smallStep) := by
    rw [UnitEq.realizeSet_iff]
    intro eq heq
    rcases heq with hA | hP
    · exact (UnitEq.realizeSet_iff Ax).mp hAx eq hA
    · rcases hP with hPr | rfl
      · exact (UnitEq.realizeSet_iff prior).mp hPrior eq hPr
      · exact heAbs
  exact ⟨hAbs.realize heAbs, hProvTarget.sound hAll⟩

/-! ### Section 5.1: Acyclic Dependency Graphs (`LemmaDAG`) -/

/-- Helper: on a finite type `V`, the reverse transitive closure of an acyclic relation `r`
(`Cslib`'s `Relation.Acyclic`) is well-founded via `Finite.wellFounded_of_trans_of_irrefl`. -/
private theorem wellFounded_revTransGen_of_acyclic {V : Type*} [Finite V] {r : V → V → Prop}
    (hacyc : Relation.Acyclic r) : WellFounded (fun a b ↦ Relation.TransGen r b a) := by
  have _ : IsTrans V (fun a b ↦ Relation.TransGen r b a) :=
    ⟨fun _ _ _ hab hbc ↦ Relation.TransGen.trans hbc hab⟩
  have _ : Std.Irrefl (fun a b ↦ Relation.TransGen r b a) :=
    ⟨fun a ha ↦ hacyc.irrefl a ha⟩
  exact Finite.wellFounded_of_trans_of_irrefl (fun a b ↦ Relation.TransGen r b a)

/-- A dependency graph `(V, E)` on a finite set of lemmas `V` (Section 5.1, `main.tex:698-706`),
built on Mathlib's `Digraph V`:
- `lemmaEq v` is the equation represented by vertex `v`;
- `depGraph.Adj v w` means `v` directly depends on `w` (`main.tex:435-437`);
- `steps v` is the step count of the shortest proof of `v`. -/
structure LemmaDAG (L : Language.{u, v}) (α : Type w) (V : Type*) where
  /-- Unit equation attached to each lemma vertex. -/
  lemmaEq : V → UnitEq L α
  /-- Directed graph whose edge `(v, w)` records that lemma `v` directly depends on `w`. -/
  depGraph : Digraph V
  /-- Step count of the selected shortest proof for each lemma vertex. -/
  steps : V → ℕ

namespace LemmaDAG

variable {L : Language.{u, v}} {α : Type w} {V : Type*}

/-- Indirect (transitive) dependency relation between lemmas (Section 3, `main.tex:438-440`). -/
def IndirectDep (G : LemmaDAG L α V) (v w : V) : Prop :=
  Relation.TransGen G.depGraph.Adj v w

/-- Acyclicity of the dependency graph (`Cslib`'s `Relation.Acyclic`, Section 5.1). -/
def IsAcyclic (G : LemmaDAG L α V) : Prop :=
  Relation.Acyclic G.depGraph.Adj

/-- Validity of a `LemmaDAG` from base axioms `Ax`: the dependency graph is acyclic and every
vertex `v` has a `LemmaProofStep` of length `G.steps v` from `Ax` and its direct dependencies. -/
def ValidFrom (G : LemmaDAG L α V) (Ax : Set (UnitEq L α)) : Prop :=
  G.IsAcyclic ∧
    ∀ v : V,
      LemmaProofStep (Ax ∪ {e | ∃ w, G.depGraph.Adj v w ∧ G.lemmaEq w = e})
        (G.lemmaEq v) (G.steps v)

/-- Soundness of finite acyclic dependency graphs (Section 5.1): every lemma in a valid
`LemmaDAG` holds universally in every nonempty `L`-structure `M` satisfying `Ax`. -/
theorem sound [Finite V] {M : Type*} [L.Structure M] [Nonempty M]
    {G : LemmaDAG L α V} {Ax : Set (UnitEq L α)}
    (hAx : UnitEq.RealizeSet M Ax) (hvalid : G.ValidFrom Ax) (v : V) :
    (G.lemmaEq v).Realize M := by
  have hwf := wellFounded_revTransGen_of_acyclic hvalid.1
  refine hwf.induction (C := fun x ↦ (G.lemmaEq x).Realize M) v (fun u ih ↦ ?_)
  refine (hvalid.2 u).sound ?_
  rw [UnitEq.realizeSet_iff]
  intro e he
  rcases he with hA | ⟨w, hadj, rfl⟩
  · exact (UnitEq.realizeSet_iff Ax).mp hAx e hA
  · exact ih w (Relation.TransGen.single hadj)

/-- Total step count summed over all vertices in a finite `LemmaDAG`. -/
def totalSteps [Fintype V] (G : LemmaDAG L α V) : ℕ :=
  ∑ v : V, G.steps v

/-- Reachable dependency cone of a target vertex `target` (including `target` itself). -/
def Reachable (G : LemmaDAG L α V) (target : V) : Set V :=
  {w : V | Relation.ReflTransGen G.depGraph.Adj target w}

/-- Pruned step count obtained by discarding all lemmas unreachable from `target`
(Section 5.3, `main.tex:751-752`). -/
noncomputable def prunedSteps [Fintype V] (G : LemmaDAG L α V) (target : V) : ℕ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (fun w ↦ w ∈ G.Reachable target), G.steps v

/-- Pruning unreferenced lemmas never increases total proof length (Section 5.3). -/
theorem prunedSteps_le_totalSteps [Fintype V] (G : LemmaDAG L α V) (target : V) :
    G.prunedSteps target ≤ G.totalSteps := by
  classical
  unfold prunedSteps totalSteps
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Strict length reduction when at least one unreferenced lemma has positive step count. -/
theorem prunedSteps_lt_totalSteps [Fintype V] (G : LemmaDAG L α V) (target : V)
    {u : V} (hunreach : u ∉ G.Reachable target) (hpos : 0 < G.steps u) :
    G.prunedSteps target < G.totalSteps := by
  classical
  unfold prunedSteps totalSteps
  have hsub : Finset.univ.filter (fun w ↦ w ∈ G.Reachable target) ⊆ Finset.univ :=
    Finset.filter_subset _ _
  have hu : u ∈ Finset.univ \ Finset.univ.filter (fun w ↦ w ∈ G.Reachable target) := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
    exact fun h ↦ hunreach h
  have hsplit := Finset.sum_sdiff hsub (f := G.steps)
  have hle : G.steps u ≤
      ∑ v ∈ Finset.univ \ Finset.univ.filter (fun w ↦ w ∈ G.Reachable target), G.steps v :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
  omega

/-- The pruned sub-DAG induced on `{w // w ∈ G.Reachable target}`. -/
def pruneTo (G : LemmaDAG L α V) (target : V) : LemmaDAG L α {w : V // w ∈ G.Reachable target} where
  lemmaEq w := G.lemmaEq w.1
  depGraph := ⟨fun a b ↦ G.depGraph.Adj a.1 b.1⟩
  steps w := G.steps w.1

private theorem transGen_subtype_of_adj {G : LemmaDAG L α V} {target : V}
    {a b : {w : V // w ∈ G.Reachable target}}
    (h : Relation.TransGen (G.pruneTo target).depGraph.Adj a b) :
    Relation.TransGen G.depGraph.Adj a.1 b.1 := by
  induction h with
  | single hab => exact Relation.TransGen.single hab
  | tail _ hbc ih => exact Relation.TransGen.tail ih hbc

/-- Pruning unreferenced lemmas preserves DAG validity (Section 5.3). -/
theorem pruneTo_valid {G : LemmaDAG L α V} {Ax : Set (UnitEq L α)}
    (hvalid : G.ValidFrom Ax) (target : V) :
    (G.pruneTo target).ValidFrom Ax := by
  refine ⟨⟨fun a hcyc ↦ hvalid.1.irrefl a.1 (transGen_subtype_of_adj hcyc)⟩, fun v ↦ ?_⟩
  refine (hvalid.2 v.1).mono ?_
  intro e he
  rcases he with hA | ⟨w, hadj, rfl⟩
  · exact Or.inl hA
  · have hw : w ∈ G.Reachable target := Relation.ReflTransGen.tail v.2 hadj
    exact Or.inr ⟨⟨w, hw⟩, hadj, rfl⟩

/-- Semantic preservation of α-equivalence merging (Section 5.1, `main.tex:705-706`):
if two vertices `v₁, v₂` hold α-equivalent equations, any model validating `v₁` validates `v₂`,
so redirecting dependencies of `v₂` to `v₁` preserves soundness. -/
theorem alphaMerge_sound {M : Type*} [L.Structure M]
    (G : LemmaDAG L α V) {v₁ v₂ : V}
    (hα : UnitEq.IsAlphaEquiv (G.lemmaEq v₁) (G.lemmaEq v₂)) :
    (G.lemmaEq v₁).Realize M ↔ (G.lemmaEq v₂).Realize M :=
  hα.realize_iff

end LemmaDAG

/-! ### Sections 5.2–5.3: Sequential Mixed Proofs and Three-Segment Construction -/

/-- A sequential mixed equational proof (combining Vampire superposition steps and Twee equality
chains, Sections 4–7): a list of `(lemma, stepCount)` pairs. -/
structure MixedProof (L : Language.{u, v}) (α : Type w) : Type (max u w) where
  /-- Ordered list of derived lemmas together with each lemma's step count. -/
  entries : List (UnitEq L α × ℕ)

namespace MixedProof

variable {L : Language.{u, v}} {α : Type w}

/-- Total length of a mixed proof: sum of step counts of all lemmas (Section 4). -/
def length (p : MixedProof L α) : ℕ :=
  (p.entries.map Prod.snd).sum

@[simp]
theorem length_mk (es : List (UnitEq L α × ℕ)) :
    (MixedProof.mk es).length = (es.map Prod.snd).sum := by
  rfl

/-- Set of lemma equations established by `p` (exposed to subsequent segments, Section 5.3). -/
def lemmas (p : MixedProof L α) : Set (UnitEq L α) :=
  {e | ∃ n, (e, n) ∈ p.entries}

theorem mem_lemmas_iff (p : MixedProof L α) (e : UnitEq L α) :
    e ∈ p.lemmas ↔ ∃ n, (e, n) ∈ p.entries := by
  rfl

/-- Sequential validity of a list of mixed proof entries from axiom set `Ax`. -/
def ValidEntries (Ax : Set (UnitEq L α)) : List (UnitEq L α × ℕ) → Prop
  | [] => True
  | (e, n) :: rest =>
      LemmaProofStep Ax e n ∧ ValidEntries (Ax ∪ {e}) rest

/-- Validity of a `MixedProof` from axioms `Ax`. -/
def Valid (Ax : Set (UnitEq L α)) (p : MixedProof L α) : Prop :=
  ValidEntries Ax p.entries

theorem valid_mk_nil (Ax : Set (UnitEq L α)) : (MixedProof.mk []).Valid Ax :=
  trivial

theorem valid_mk_cons (Ax : Set (UnitEq L α)) (e : UnitEq L α) (n : ℕ)
    (rest : List (UnitEq L α × ℕ)) :
    (MixedProof.mk ((e, n) :: rest)).Valid Ax ↔
      LemmaProofStep Ax e n ∧ (MixedProof.mk rest).Valid (Ax ∪ {e}) := by
  rfl

/-- Concatenation of two sequential mixed proofs (Section 5.3, `main.tex:748-751`). -/
def append (p₁ p₂ : MixedProof L α) : MixedProof L α :=
  ⟨p₁.entries ++ p₂.entries⟩

@[simp]
theorem length_append (p₁ p₂ : MixedProof L α) :
    (p₁.append p₂).length = p₁.length + p₂.length := by
  simp only [append, length, List.map_append, List.sum_append]

theorem lemmas_append (p₁ p₂ : MixedProof L α) :
    (p₁.append p₂).lemmas = p₁.lemmas ∪ p₂.lemmas := by
  ext e
  simp only [append, lemmas, Set.mem_ofPred_eq, Set.mem_union, List.mem_append]
  constructor
  · rintro ⟨n, h | h⟩
    · exact Or.inl ⟨n, h⟩
    · exact Or.inr ⟨n, h⟩
  · rintro (⟨n, h⟩ | ⟨n, h⟩)
    · exact ⟨n, Or.inl h⟩
    · exact ⟨n, Or.inr h⟩

private theorem validEntries_mono {Ax₁ Ax₂ : Set (UnitEq L α)} {es : List (UnitEq L α × ℕ)}
    (hsub : Ax₁ ⊆ Ax₂) (hv : ValidEntries Ax₁ es) : ValidEntries Ax₂ es := by
  induction es generalizing Ax₁ Ax₂ with
  | nil => trivial
  | cons hd rest ih =>
    rcases hd with ⟨e, n⟩
    rcases hv with ⟨hstep, hrest⟩
    exact ⟨hstep.mono hsub, ih (Set.union_subset_union_left _ hsub) hrest⟩

/-- Monotonicity of `MixedProof.Valid` under enlarging the axiom set. -/
theorem valid_mono {Ax₁ Ax₂ : Set (UnitEq L α)} {p : MixedProof L α}
    (hsub : Ax₁ ⊆ Ax₂) (hv : p.Valid Ax₁) : p.Valid Ax₂ :=
  validEntries_mono hsub hv

private theorem validEntries_append {Ax : Set (UnitEq L α)}
    {es₁ es₂ : List (UnitEq L α × ℕ)}
    (hv₁ : ValidEntries Ax es₁)
    (hv₂ : ValidEntries (Ax ∪ {e | ∃ n, (e, n) ∈ es₁}) es₂) :
    ValidEntries Ax (es₁ ++ es₂) := by
  induction es₁ generalizing Ax with
  | nil =>
    have heq : Ax ∪ {e | ∃ n, (e, n) ∈ ([] : List (UnitEq L α × ℕ))} = Ax := by
      ext e
      simp
    rw [heq] at hv₂
    exact hv₂
  | cons hd rest ih =>
    rcases hd with ⟨e₀, n₀⟩
    rcases hv₁ with ⟨hstep, hrest⟩
    refine ⟨hstep, ih hrest ?_⟩
    refine validEntries_mono ?_ hv₂
    intro e he
    rcases he with hA | ⟨n, hmem⟩
    · exact Or.inl (Or.inl hA)
    · simp only [List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩ | htail
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨n, htail⟩

/-- Concatenation preserves validity when `p₂` uses axioms `Ax` plus lemmas proved in `p₁`
(Section 5.3). -/
theorem valid_append {Ax : Set (UnitEq L α)} {p₁ p₂ : MixedProof L α}
    (hv₁ : p₁.Valid Ax) (hv₂ : p₂.Valid (Ax ∪ p₁.lemmas)) :
    (p₁.append p₂).Valid Ax :=
  validEntries_append hv₁ hv₂

private theorem validEntries_sound {M : Type*} [L.Structure M] [Nonempty M]
    {Ax : Set (UnitEq L α)} {es : List (UnitEq L α × ℕ)}
    (hAx : UnitEq.RealizeSet M Ax) (hv : ValidEntries Ax es) :
    UnitEq.RealizeSet M (Ax ∪ {e | ∃ n, (e, n) ∈ es}) := by
  induction es generalizing Ax with
  | nil =>
    rw [UnitEq.realizeSet_iff]
    intro e he
    rcases he with hA | ⟨_, hmem⟩
    · exact (UnitEq.realizeSet_iff Ax).mp hAx e hA
    · simp at hmem
  | cons hd rest ih =>
    rcases hd with ⟨e₀, n₀⟩
    rcases hv with ⟨hstep, hrest⟩
    have he₀ : e₀.Realize M := hstep.sound hAx
    have hAx' : UnitEq.RealizeSet M (Ax ∪ {e₀}) := by
      rw [UnitEq.realizeSet_iff]
      intro e he
      rcases he with hA | rfl
      · exact (UnitEq.realizeSet_iff Ax).mp hAx e hA
      · exact he₀
    have hsub := (UnitEq.realizeSet_iff _).mp (ih hAx' hrest)
    rw [UnitEq.realizeSet_iff]
    intro e he
    rcases he with hA | ⟨n, hmem⟩
    · exact (UnitEq.realizeSet_iff Ax).mp hAx e hA
    · simp only [List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩ | htail
      · exact he₀
      · exact hsub e (Or.inr ⟨n, htail⟩)

/-- Soundness of sequential mixed proofs: every lemma in `p.lemmas` holds universally in every
nonempty `L`-structure `M` satisfying `Ax`. -/
theorem sound {M : Type*} [L.Structure M] [Nonempty M]
    {Ax : Set (UnitEq L α)} {p : MixedProof L α}
    (hAx : UnitEq.RealizeSet M Ax) (hv : p.Valid Ax) {e : UnitEq L α} (he : e ∈ p.lemmas) :
    e.Realize M :=
  (UnitEq.realizeSet_iff _).mp (validEntries_sound hAx hv) e (Or.inr he)

end MixedProof

/-- A three-segment Krympa proof decomposition (Section 5, `main.tex:542-571, 711-753`):
- Segment 1 proves the *departure* lemma from the base axioms;
- Segment 2 proves the *arrival* lemma from the axioms and Segment 1's lemmas;
- Segment 3 proves the target *conjecture* from the axioms and Segments 1–2's lemmas. -/
structure ThreeSegmentProof (L : Language.{u, v}) (α : Type w) : Type (max u w) where
  /-- Departure lemma proved at the end of Segment 1. -/
  departure : UnitEq L α
  /-- Arrival lemma proved at the end of Segment 2. -/
  arrival : UnitEq L α
  /-- Original conjecture proved at the end of Segment 3. -/
  conjecture : UnitEq L α
  /-- First segment deriving `departure`. -/
  seg1 : MixedProof L α
  /-- Second segment deriving `arrival`. -/
  seg2 : MixedProof L α
  /-- Third segment deriving `conjecture`. -/
  seg3 : MixedProof L α

namespace ThreeSegmentProof

variable {L : Language.{u, v}} {α : Type w}

/-- Validity of a three-segment proof decomposition from base axioms `Ax`. -/
def Valid (Ax : Set (UnitEq L α)) (t : ThreeSegmentProof L α) : Prop :=
  t.seg1.Valid Ax ∧ t.departure ∈ t.seg1.lemmas ∧
    t.seg2.Valid (Ax ∪ t.seg1.lemmas) ∧ t.arrival ∈ t.seg2.lemmas ∧
    t.seg3.Valid (Ax ∪ t.seg1.lemmas ∪ t.seg2.lemmas) ∧ t.conjecture ∈ t.seg3.lemmas

theorem valid_iff (Ax : Set (UnitEq L α)) (t : ThreeSegmentProof L α) :
    t.Valid Ax ↔
      t.seg1.Valid Ax ∧ t.departure ∈ t.seg1.lemmas ∧
        t.seg2.Valid (Ax ∪ t.seg1.lemmas) ∧ t.arrival ∈ t.seg2.lemmas ∧
        t.seg3.Valid (Ax ∪ t.seg1.lemmas ∪ t.seg2.lemmas) ∧ t.conjecture ∈ t.seg3.lemmas := by
  rfl

/-- Concatenates all three segments into a single sequential mixed proof. -/
def concat (t : ThreeSegmentProof L α) : MixedProof L α :=
  (t.seg1.append t.seg2).append t.seg3

/-- Concatenates only Segments 1 and 3, excluding Segment 2 (when Segment 3 does not depend on
the arrival lemma, Section 5, Example 7, `main.tex:650-653`). -/
def pruneSeg2 (t : ThreeSegmentProof L α) : MixedProof L α :=
  t.seg1.append t.seg3

theorem concat_length (t : ThreeSegmentProof L α) :
    t.concat.length = t.seg1.length + t.seg2.length + t.seg3.length := by
  simp only [concat, MixedProof.length_append]

theorem pruneSeg2_length (t : ThreeSegmentProof L α) :
    t.pruneSeg2.length = t.seg1.length + t.seg3.length := by
  simp only [pruneSeg2, MixedProof.length_append]

theorem pruneSeg2_length_le (t : ThreeSegmentProof L α) :
    t.pruneSeg2.length ≤ t.concat.length := by
  rw [pruneSeg2_length, concat_length]
  omega

/-- Concatenation of a valid three-segment proof is a valid mixed proof deriving `conjecture`
(Section 5.3). -/
theorem concat_valid {Ax : Set (UnitEq L α)} {t : ThreeSegmentProof L α} (hv : t.Valid Ax) :
    t.concat.Valid Ax ∧ t.conjecture ∈ t.concat.lemmas := by
  rcases hv with ⟨h1, _, h2, _, h3, hc⟩
  have h12 : (t.seg1.append t.seg2).Valid Ax := MixedProof.valid_append h1 h2
  have h3' : t.seg3.Valid (Ax ∪ (t.seg1.append t.seg2).lemmas) := by
    rw [MixedProof.lemmas_append, ← Set.union_assoc]
    exact h3
  refine ⟨MixedProof.valid_append h12 h3', ?_⟩
  rw [concat, MixedProof.lemmas_append]
  exact Or.inr hc

/-- Soundness of three-segment proof combination (Section 5.3). -/
theorem concat_sound {M : Type*} [L.Structure M] [Nonempty M]
    {Ax : Set (UnitEq L α)} {t : ThreeSegmentProof L α}
    (hAx : UnitEq.RealizeSet M Ax) (hv : t.Valid Ax) :
    t.conjecture.Realize M := by
  have hc := concat_valid hv
  exact MixedProof.sound hAx hc.1 hc.2

/-- Soundness of excluding Segment 2 when Segment 3 does not depend on Segment 2
(Section 5, Example 7, `main.tex:650-653`). -/
theorem pruneSeg2_valid {Ax : Set (UnitEq L α)} {t : ThreeSegmentProof L α}
    (h1 : t.seg1.Valid Ax)
    (h3 : t.seg3.Valid (Ax ∪ t.seg1.lemmas))
    (hc : t.conjecture ∈ t.seg3.lemmas) :
    t.pruneSeg2.Valid Ax ∧ t.conjecture ∈ t.pruneSeg2.lemmas := by
  refine ⟨MixedProof.valid_append h1 h3, ?_⟩
  rw [pruneSeg2, MixedProof.lemmas_append]
  exact Or.inr hc

theorem pruneSeg2_sound {M : Type*} [L.Structure M] [Nonempty M]
    {Ax : Set (UnitEq L α)} {t : ThreeSegmentProof L α}
    (hAx : UnitEq.RealizeSet M Ax)
    (h1 : t.seg1.Valid Ax)
    (h3 : t.seg3.Valid (Ax ∪ t.seg1.lemmas))
    (hc : t.conjecture ∈ t.seg3.lemmas) :
    t.conjecture.Realize M := by
  have hp := pruneSeg2_valid h1 h3 hc
  exact MixedProof.sound hAx hp.1 hp.2

end ThreeSegmentProof

/-- Shortest-proof selection among candidate proofs (Section 5, `main.tex:546-547, 663-664`):
given a nonempty list of valid proofs of `conjecture` from `Ax`, there exists a valid proof in
the list whose length is `≤` every candidate's length. -/
theorem exists_shortest_valid_proof {L : Language.{u, v}} {α : Type w}
    {Ax : Set (UnitEq L α)} {conjecture : UnitEq L α}
    (candidates : List (MixedProof L α)) (hne : candidates ≠ [])
    (hvalid : ∀ p ∈ candidates, p.Valid Ax ∧ conjecture ∈ p.lemmas) :
    ∃ p ∈ candidates, p.Valid Ax ∧ conjecture ∈ p.lemmas ∧
      ∀ q ∈ candidates, p.length ≤ q.length := by
  induction candidates with
  | nil => exact False.elim (hne rfl)
  | cons p rest ih =>
    by_cases hrest : rest = []
    · subst hrest
      refine ⟨p, List.mem_cons_self, (hvalid p List.mem_cons_self).1,
        (hvalid p List.mem_cons_self).2, ?_⟩
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact le_refl _
    · obtain ⟨p', hp'mem, hp'val, hp'c, hp'min⟩ :=
        ih hrest (fun q hq ↦ hvalid q (List.mem_cons_of_mem p hq))
      by_cases hle : p.length ≤ p'.length
      · refine ⟨p, List.mem_cons_self, (hvalid p List.mem_cons_self).1,
          (hvalid p List.mem_cons_self).2, ?_⟩
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact le_refl _
        · exact le_trans hle (hp'min q hq')
      · refine ⟨p', List.mem_cons_of_mem p hp'mem, hp'val, hp'c, ?_⟩
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · omega
        · exact hp'min q hq'

/-! ### Concrete Instantiation: Example 7 (`ex:landing-kickoff-example`, `main.tex:578-666`) -/

/-- Direct dependency digraph of the 7-step baseline proof in Example 7
(`ex:landing-kickoff-example`, `main.tex:587-595`): vertices `0..5` represent `L₁..L₆` and
vertex `6` represents the conjecture `C`, with edges `(v, w)` recording direct dependencies:
`L₂ → L₁`, `L₃ → L₁, L₂`, `L₄ → L₂, L₃`, `L₅ → L₃, L₄`, `L₆ → L₅`, `C → L₅, L₆`. -/
def example7_baselineDigraph : Digraph (Fin 7) where
  Adj v w :=
    (v = 1 ∧ w = 0) ∨
    (v = 2 ∧ (w = 0 ∨ w = 1)) ∨
    (v = 3 ∧ (w = 1 ∨ w = 2)) ∨
    (v = 4 ∧ (w = 2 ∨ w = 3)) ∨
    (v = 5 ∧ w = 4) ∨
    (v = 6 ∧ (w = 4 ∨ w = 5))

private theorem example7_adj_lt {v w : Fin 7} (h : example7_baselineDigraph.Adj v w) :
    w.val < v.val := by
  change (v = 1 ∧ w = 0) ∨ (v = 2 ∧ (w = 0 ∨ w = 1)) ∨ (v = 3 ∧ (w = 1 ∨ w = 2)) ∨
    (v = 4 ∧ (w = 2 ∨ w = 3)) ∨ (v = 5 ∧ w = 4) ∨ (v = 6 ∧ (w = 4 ∨ w = 5)) at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

private theorem example7_transGen_lt {v w : Fin 7}
    (h : Relation.TransGen example7_baselineDigraph.Adj v w) : w.val < v.val := by
  induction h with
  | single hvw => exact example7_adj_lt hvw
  | tail _ hbc ih => exact lt_trans (example7_adj_lt hbc) ih

/-- **Example 7** (`ex:landing-kickoff-example`, `main.tex:578-666`): the 7-step baseline
dependency graph is strictly acyclic (`Relation.Acyclic`). -/
theorem example7_baseline_acyclic : Relation.Acyclic example7_baselineDigraph.Adj :=
  ⟨fun v hcyc ↦ Nat.lt_irrefl v.val (example7_transGen_lt hcyc)⟩

/-- **Example 7** (`ex:landing-kickoff-example`, `main.tex:650-661`): abstract three-segment
step-count verification. Segment 1 (`L₁`, `L₂'`, `L₃`) takes `1 + 2 = 3` steps, Segment 2
(`L₆`) takes `2` steps, and Segment 3 (`C` from `L₂'` and `L₃`, not using `L₆`) takes `2` steps;
pruning Segment 2 yields a 5-step proof, strictly 2 steps shorter than the 7-step baseline. -/
theorem example7_pruned_shorter {L : Language.{u, v}} {α : Type w}
    (t : ThreeSegmentProof L α)
    (h1 : t.seg1.length = 3) (h2 : t.seg2.length = 2) (h3 : t.seg3.length = 2) :
    t.concat.length = 7 ∧ t.pruneSeg2.length = 5 ∧ t.pruneSeg2.length + 2 = t.concat.length := by
  rw [t.concat_length, t.pruneSeg2_length, h1, h2, h3]
  omega

end

end Papers.arxiv_2605_21200
