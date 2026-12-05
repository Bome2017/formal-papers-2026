module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric polynomials on set-theoretic quiver representations", arXiv:2606.16956,
   https://arxiv.org/abs/2606.16956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16956.Graphs
public import Papers.arxiv_2606_16956.QuiverReps
public import Papers.arxiv_2606_16956.GraphEncoding
public import Mathlib.Combinatorics.Quiver.SingleObj
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Fintype.Pi

/-!
# Partition Algorithm for the Jordan Quiver

Formalizes Section 6 of Radford Green, Cornell Holmes, and Mee Seong Im,
"Multisymmetric polynomials on set-theoretic quiver representations" (`arXiv:2606.16956`).

## Main declarations

- `jordanRepEquiv`, `wordEval`, `evalPath_listToPath_eq_wordEval`, `jordanRepTargetWeight`,
  `targetSpec_repGraph_jordanRep`, `jordan_quiverNonterminal`: Jordan quiver bridge.
- `PartitionTransition`, `IsInitialTransition`, `initialTransitions`, `IsTerminalTransition`,
  `terminalTransitions`, `quotientBlock`, `phiBar`, `succTransition`: transition states
  $\mathcal{S}(c)$, initial/terminal subsets $\mathcal{S}_I(c), \mathcal{S}_T(c)$, and successor.
- `fixingReps`, `initTransition`, `seqTransition`, `mem_part_seqTransition_iff`,
  `seqTransition_phi_apply`, `seqTransition_stabilizes`,
  `seqTransition_terminal_iff_isEventuallyConstant`, `fixingRepsEquivInitialTransitions`:
  recursive sequence $(\mathsf{S}_m(W))_{m=1}^{n-1}$, eventual constancy, and bijection
  $\mathcal{M}(c) \simeq \mathcal{S}_I(c)$.
- `stateWeight`, `stateWeight_eq_sum_seqTransition`, `sum_terminal_stateWeight`,
  `targetGenFun_jordan_eq_sum_stateWeight`: recursive weights $\mu_m$ and generating function.

## Source correspondence & errata

- `main.tex`: Section 6
  (`\label{sec:partition_algorithm_Jordan_quiver}`, lines 1393–1458). Source discrepancies: none.
-/

@[expose] public section

namespace Papers.arxiv_2606_16956

open Finset
open scoped Papers.arxiv_2606_16956

/-! ### Scoped Quiver Instances for `Quiver.SingleObj` -/

section SingleObjInstances

/-- Decidable equality on `Quiver.SingleObj α`. -/
scoped instance instDecidableEqSingleObj {α : Type*} : DecidableEq (Quiver.SingleObj α) :=
  fun _ _ ↦ isTrue Quiver.SingleObj.ext
/-- Finite hom-sets on `Quiver.SingleObj α` inherited from `[Fintype α]`. -/
scoped instance instFintypeSingleObjHom {α : Type*} [Fintype α] (a b : Quiver.SingleObj α) :
    Fintype (a ⟶ b) := inferInstanceAs (Fintype α)
/-- Decidable equality on hom-sets of `Quiver.SingleObj α` inherited from `[DecidableEq α]`. -/
scoped instance instDecidableEqSingleObjHom {α : Type*} [DecidableEq α]
    (a b : Quiver.SingleObj α) : DecidableEq (a ⟶ b) := inferInstanceAs (DecidableEq α)

end SingleObjInstances

/-! ### Jordan Quiver Representation Bridge -/

section JordanBridge

private lemma length_listToPath {α : Type*} (l : List α) :
    (Quiver.SingleObj.listToPath l).length = l.length := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]
private lemma length_pathToList {α : Type*} {x : Quiver.SingleObj α}
    (p : Quiver.Path (Quiver.SingleObj.star α) x) :
    (Quiver.SingleObj.pathToList p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [Quiver.SingleObj.pathToList, ih]

/-- Equivalence between set-valued representations of the $j$-loop Jordan quiver on `V` and
$j$-tuples of endomorphisms `Fin j → V → V`. -/
def jordanRepEquiv (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) :
    RepOn (fun _ : Quiver.SingleObj (Fin j) ↦ V) Finset.univ ≃ (Fin j → V → V) where
  toFun W i u := (W.map (Quiver.SingleObj.toHom i) ⟨u, mem_fiber.2 (Finset.mem_univ _)⟩).1
  invFun W := { map := fun {a b} i u ↦ ⟨W i u.1, mem_fiber.2 (Finset.mem_univ _)⟩ }
  left_inv W := by
    ext a b i u
    obtain rfl := Subsingleton.elim a (Quiver.SingleObj.star (Fin j))
    obtain rfl := Subsingleton.elim b (Quiver.SingleObj.star (Fin j)); rfl
  right_inv _ := rfl
theorem jordanRepEquiv_apply {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (W : RepOn (fun _ : Quiver.SingleObj (Fin j) ↦ V) Finset.univ) (i : Fin j) (u : V) :
    jordanRepEquiv V j W i u =
      (W.map (Quiver.SingleObj.toHom i) ⟨u, mem_fiber.2 (Finset.mem_univ _)⟩).1 := rfl
@[simp] theorem jordanRepEquiv_symm_map {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (W : Fin j → V → V) {a b : Quiver.SingleObj (Fin j)} (i : a ⟶ b)
    (u : ↥(fiber (Finset.univ : Finset (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V))) a)) :
    (((jordanRepEquiv V j).symm W).map i u).1 = W i u.1 := rfl

/-- Evaluation of a word `l : List (Fin j)` under a $j$-tuple of endomorphisms `W`,
applying letters right-to-left (`W_{i_m} ∘ ⋯ ∘ W_{i_1}`). -/
def wordEval {V : Type*} {j : ℕ} (W : Fin j → V → V) : List (Fin j) → V → V
  | [] => id
  | i :: l => W i ∘ wordEval W l
@[simp] theorem wordEval_nil {V : Type*} {j : ℕ} (W : Fin j → V → V) (u : V) :
    wordEval W [] u = u := rfl
@[simp] theorem wordEval_cons {V : Type*} {j : ℕ} (W : Fin j → V → V) (i : Fin j)
    (l : List (Fin j)) (u : V) : wordEval W (i :: l) u = W i (wordEval W l u) := rfl
@[simp] theorem wordEval_append {V : Type*} {j : ℕ} (W : Fin j → V → V) (l₁ l₂ : List (Fin j))
    (u : V) : wordEval W (l₁ ++ l₂) u = wordEval W l₁ (wordEval W l₂ u) := by
  induction l₁ with | nil => rfl | cons _ _ ih => simp [ih]

/-- Path evaluation in `Quiver.SingleObj (Fin j)` along `listToPath l` matches `wordEval`. -/
theorem evalPath_listToPath_eq_wordEval {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (W : RepOn (fun _ : Quiver.SingleObj (Fin j) ↦ V) Finset.univ) (l : List (Fin j))
    (u : ↥(fiber (Finset.univ : Finset (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V)))
      (Quiver.SingleObj.star (Fin j)))) :
    (W.evalPath (Quiver.SingleObj.listToPath l) u).1 = wordEval (jordanRepEquiv V j W) l u.1 := by
  induction l with
  | nil => rfl
  | cons i _ ih =>
    simp only [Quiver.SingleObj.listToPath, SetRep.evalPath_cons, wordEval_cons,
      jordanRepEquiv_apply]
    exact congrArg (fun x ↦ (W.map (Quiver.SingleObj.toHom i) x).1) (Subtype.ext ih)

private lemma evalPath_eq_wordEval {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (W : Fin j → V → V)
    (p : Quiver.Path (Quiver.SingleObj.star (Fin j)) (Quiver.SingleObj.star (Fin j)))
    (u : ↥(fiber (Finset.univ : Finset (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V)))
      (Quiver.SingleObj.star (Fin j)))) :
    (((jordanRepEquiv V j).symm W).evalPath p u).1 =
      wordEval W (Quiver.SingleObj.pathToList p) u.1 :=
  (congrArg (fun q ↦ (((jordanRepEquiv V j).symm W).evalPath q u).1)
    (Quiver.SingleObj.listToPath_pathToList p).symm).trans
    (by rw [evalPath_listToPath_eq_wordEval, Equiv.apply_symm_apply])

/-- Target-specialized weight $w(W) = \prod_{i=1}^j \prod_{u \in V} x_{W_i(u)} \in R_V$. -/
noncomputable def jordanRepTargetWeight {V : Type*} [Fintype V] {j : ℕ} (W : Fin j → V → V) :
    VertexPoly V := ∏ i : Fin j, ∏ u : V, MvPolynomial.X (W i u)
theorem jordanRepTargetWeight_def {V : Type*} [Fintype V] {j : ℕ} (W : Fin j → V → V) :
    jordanRepTargetWeight W = ∏ i : Fin j, ∏ u : V, MvPolynomial.X (W i u) := rfl

/-- Target specialization of the representation graph weight $G(W)$ equals
`jordanRepTargetWeight W`. -/
theorem targetSpec_repGraph_jordanRep {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (W : Fin j → V → V) :
    MvPolynomial.rename RepVertex.elem
        (targetSpec _ (graphWeight (repGraph ((jordanRepEquiv V j).symm W)))) =
      jordanRepTargetWeight W := by
  let V' := fun _ : Quiver.SingleObj (Fin j) ↦ V
  let f : Fin j × V → Quiver.Total (RepVertex V') := fun p ↦
    ⟨⟨Quiver.SingleObj.star (Fin j), p.2⟩,
      ⟨Quiver.SingleObj.star (Fin j), W p.1 p.2⟩, Quiver.SingleObj.toHom p.1⟩
  have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext
    (congrArg (fun e : Quiver.Total (RepVertex V') ↦ (e.hom : Fin j)) h)
    (congrArg (fun e : Quiver.Total (RepVertex V') ↦ e.left.elem) h)
  have hedges : (repGraph ((jordanRepEquiv V j).symm W)).edges =
      (Finset.univ : Finset (Fin j × V)).image f := by
    ext ⟨⟨a, u⟩, ⟨b, v⟩, i⟩
    obtain rfl := Subsingleton.elim a (Quiver.SingleObj.star (Fin j))
    obtain rfl := Subsingleton.elim b (Quiver.SingleObj.star (Fin j))
    rw [mem_repGraph_edges, Finset.mem_image]
    refine ⟨fun ⟨_, heq⟩ ↦ ⟨(i, u), Finset.mem_univ _,
        by change W i u = v at heq; dsimp [f]; rw [heq]; rfl⟩,
      fun ⟨⟨i', u'⟩, _, h⟩ ↦ ⟨Finset.mem_univ _, ?_⟩⟩
    have hi : i' = i := congrArg (fun e : Quiver.Total (RepVertex V') ↦ (e.hom : Fin j)) h
    have hu : u' = u := congrArg (fun e : Quiver.Total (RepVertex V') ↦ e.left.elem) h
    have hv : W i' u' = v := congrArg (fun e : Quiver.Total (RepVertex V') ↦ e.right.elem) h
    change W i u = v; rw [← hi, ← hu]; exact hv
  rw [graphWeight_def, map_prod, map_prod]
  simp_rw [targetSpec_X, MvPolynomial.rename_X]
  rw [hedges, Finset.prod_image (fun _ _ _ _ h ↦ hf_inj h), Fintype.prod_prod_type]
  rfl

/-- For `0 < j`, the $j$-loop Jordan quiver `Quiver.SingleObj (Fin j)` satisfies
`QuiverNonterminal`. -/
theorem jordan_quiverNonterminal {j : ℕ} (hj : 0 < j) :
    QuiverNonterminal (Quiver.SingleObj (Fin j)) where
  no_sink a := ⟨a, ⟨Quiver.SingleObj.toHom ⟨0, hj⟩⟩⟩
  long_path b := ⟨b, Quiver.Hom.toPath (⟨0, hj⟩ : b ⟶ b), by
    rw [Quiver.Path.length_toPath, Fintype.card_unique]⟩

end JordanBridge

/-! ### Partition Transitions and Successor Operator -/

section PartitionTransitions

/-- A transition state $\mathsf{S} = (\mathcal{P}, \mathcal{P}', \Phi) \in \mathcal{S}(c)$ at
`c : V`, consisting of partitions `prev ≤ curr` of `V` and an injective transition map
`phi : curr.parts → Fin j → prev.parts` preserving the block containing `c`. -/
structure PartitionTransition (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) (c : V) where
  /-- The previous (finer) partition $\mathcal{P}$. -/
  prev : Finpartition (Finset.univ : Finset V)
  /-- The current (coarser) partition $\mathcal{P}'$. -/
  curr : Finpartition (Finset.univ : Finset V)
  /-- Refinement order $\mathcal{P} \leq \mathcal{P}'$. -/
  le : prev ≤ curr
  /-- Injective label map $\Phi : \mathcal{P}' \to \mathcal{P}^j$. -/
  phi : ↥curr.parts → Fin j → ↥prev.parts
  /-- Injectivity of `phi`. -/
  phi_inj : Function.Injective phi
  /-- `phi` sends `[c]_{\mathcal{P}'}` to `([c]_{\mathcal{P}}, \dots, [c]_{\mathcal{P}})`. -/
  phi_c : phi ⟨curr.part c, curr.part_mem.2 (Finset.mem_univ c)⟩ =
    fun _ ↦ ⟨prev.part c, prev.part_mem.2 (Finset.mem_univ c)⟩

namespace PartitionTransition

variable {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ} {c : V}

@[ext] theorem ext {S₁ S₂ : PartitionTransition V j c}
    (hprev : S₁.prev = S₂.prev) (hcurr : S₁.curr = S₂.curr)
    (hphi : ∀ (U : Finset V) (h₁ : U ∈ S₁.curr.parts) (h₂ : U ∈ S₂.curr.parts) (i : Fin j),
      (S₁.phi ⟨U, h₁⟩ i).1 = (S₂.phi ⟨U, h₂⟩ i).1) : S₁ = S₂ := by
  cases S₁; cases S₂; dsimp at hprev hcurr; subst hprev; subst hcurr
  congr 1; funext ⟨U, hU⟩ i; exact Subtype.ext (hphi U hU hU i)

noncomputable instance instDecidableEq : DecidableEq (PartitionTransition V j c) :=
  fun _ _ ↦ by classical exact inferInstance

noncomputable instance instFintype : Fintype (PartitionTransition V j c) := by
  classical
  exact Fintype.ofEquiv _ (Equiv.symm
    { toFun := fun S : PartitionTransition V j c ↦
        (⟨⟨(S.prev, S.curr), S.phi⟩, S.le, S.phi_inj, S.phi_c⟩ :
          { p : Σ (PQ : Finpartition (Finset.univ : Finset V) ×
              Finpartition (Finset.univ : Finset V)), ↥PQ.2.parts → Fin j → ↥PQ.1.parts //
            p.1.1 ≤ p.1.2 ∧ Function.Injective p.2 ∧
              p.2 ⟨p.1.2.part c, p.1.2.part_mem.2 (Finset.mem_univ c)⟩ =
                fun _ ↦ ⟨p.1.1.part c, p.1.1.part_mem.2 (Finset.mem_univ c)⟩ })
      invFun := fun p ↦ ⟨p.1.1.1, p.1.1.2, p.2.1, p.1.2, p.2.2.1, p.2.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })

end PartitionTransition

section InitialAndTerminal

/-- A partition transition is initial ($\mathsf{S} \in \mathcal{S}_I(c)$) if `S.prev = ⊥`. -/
def IsInitialTransition {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ} {c : V}
    (S : PartitionTransition V j c) : Prop := S.prev = ⊥
theorem isInitialTransition_def {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ} {c : V}
    (S : PartitionTransition V j c) : IsInitialTransition S = (S.prev = ⊥) := rfl
@[simp, grind =] theorem isInitialTransition_iff {V : Type*} [Fintype V] [DecidableEq V]
    {j : ℕ} {c : V} {S : PartitionTransition V j c} : IsInitialTransition S ↔ S.prev = ⊥ := Iff.rfl

/-- The finite set $\mathcal{S}_I(c)$ of initial transitions at `c`. -/
noncomputable def initialTransitions (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) (c : V) :
    Finset (PartitionTransition V j c) := by classical exact Finset.univ.filter IsInitialTransition
theorem initialTransitions_def (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) (c : V) :
    initialTransitions V j c = by classical exact Finset.univ.filter IsInitialTransition := rfl
@[simp, grind =] theorem mem_initialTransitions {V : Type*} [Fintype V] [DecidableEq V]
    {j : ℕ} {c : V} {S : PartitionTransition V j c} :
    S ∈ initialTransitions V j c ↔ IsInitialTransition S := by classical simp [initialTransitions]

/-- A partition transition is terminal ($\mathsf{S} \in \mathcal{S}_T(c)$) if `S.curr = ⊤`. -/
def IsTerminalTransition {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ} {c : V}
    (S : PartitionTransition V j c) : Prop := S.curr = ⊤
theorem isTerminalTransition_def {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ} {c : V}
    (S : PartitionTransition V j c) : IsTerminalTransition S = (S.curr = ⊤) := rfl
@[simp, grind =] theorem isTerminalTransition_iff {V : Type*} [Fintype V] [DecidableEq V]
    {j : ℕ} {c : V} {S : PartitionTransition V j c} : IsTerminalTransition S ↔ S.curr = ⊤ := Iff.rfl

/-- The finite set $\mathcal{S}_T(c)$ of terminal transitions at `c`. -/
noncomputable def terminalTransitions (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) (c : V) :
    Finset (PartitionTransition V j c) := by classical exact Finset.univ.filter IsTerminalTransition
theorem terminalTransitions_def (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) (c : V) :
    terminalTransitions V j c = by classical exact Finset.univ.filter IsTerminalTransition := rfl
@[simp, grind =] theorem mem_terminalTransitions {V : Type*} [Fintype V] [DecidableEq V]
    {j : ℕ} {c : V} {S : PartitionTransition V j c} :
    S ∈ terminalTransitions V j c ↔ IsTerminalTransition S := by
  classical simp [terminalTransitions]

end InitialAndTerminal

section QuotientAndSuccessor

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma finpartition_eq_of_part_eq {P Q : Finpartition (Finset.univ : Finset V)}
    (h : ∀ u : V, P.part u = Q.part u) : P = Q := by
  ext B; refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB hu, h u]; exact Q.part_mem.2 (Finset.mem_univ u)
  · obtain ⟨u, hu⟩ := Q.nonempty_of_mem_parts hB
    rw [← Q.part_eq_of_mem hB hu, ← h u]; exact P.part_mem.2 (Finset.mem_univ u)

private lemma part_bot_eq_singleton (u : V) :
    (⊥ : Finpartition (Finset.univ : Finset V)).part u = {u} :=
  (⊥ : Finpartition (Finset.univ : Finset V)).part_eq_of_mem
    (Finpartition.mem_bot_iff.2 ⟨u, Finset.mem_univ u, rfl⟩) (Finset.mem_singleton_self u)

/-- The canonical surjective quotient map $\mathcal{P} \twoheadrightarrow \mathcal{P}'$ sending each
block `U ∈ P.parts` to the unique block `[U]_{\mathcal{P}'} ∈ P'.parts` containing `U`. -/
noncomputable def quotientBlock {P P' : Finpartition (Finset.univ : Finset V)} (hle : P ≤ P')
    (U : ↥P.parts) : ↥P'.parts :=
  ⟨Classical.choose (hle U.2), (Classical.choose_spec (hle U.2)).1⟩
theorem subset_quotientBlock {P P' : Finpartition (Finset.univ : Finset V)} (hle : P ≤ P')
    (U : ↥P.parts) : U.1 ⊆ (quotientBlock hle U).1 := (Classical.choose_spec (hle U.2)).2
theorem quotientBlock_eq_iff {P P' : Finpartition (Finset.univ : Finset V)} (hle : P ≤ P')
    {U : ↥P.parts} {B : ↥P'.parts} : quotientBlock hle U = B ↔ U.1 ⊆ B.1 := by
  refine ⟨fun h ↦ h ▸ subset_quotientBlock hle U, fun hsub ↦ ?_⟩
  obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts U.2
  exact Subtype.ext (P'.eq_of_mem_parts (quotientBlock hle U).2 B.2
    (subset_quotientBlock hle U hu) (hsub hu))
theorem quotientBlock_eq_of_mem {P P' : Finpartition (Finset.univ : Finset V)} (hle : P ≤ P')
    {U : ↥P.parts} {u : V} (hu : u ∈ U.1) : (quotientBlock hle U).1 = P'.part u :=
  (P'.part_eq_of_mem (quotientBlock hle U).2 (subset_quotientBlock hle U hu)).symm
theorem quotientBlock_part {P P' : Finpartition (Finset.univ : Finset V)} (hle : P ≤ P') (u : V) :
    quotientBlock hle ⟨P.part u, P.part_mem.2 (Finset.mem_univ u)⟩ =
      ⟨P'.part u, P'.part_mem.2 (Finset.mem_univ u)⟩ :=
  (quotientBlock_eq_iff hle).2 (by
    obtain ⟨B, hB, hsub⟩ := hle (P.part_mem.2 (Finset.mem_univ u))
    exact (P'.part_eq_of_mem hB (hsub (P.mem_part (Finset.mem_univ u)))) ▸ hsub)

/-- The induced quotient map $\overline{\Phi} : \mathcal{P}' \to (\mathcal{P}')^j$ sending
`U` to `([Φ(U)₁]_{\mathcal{P}'}, …, [Φ(U)_j]_{\mathcal{P}'})`. -/
noncomputable def phiBar {j : ℕ} {c : V} (S : PartitionTransition V j c)
    (U : ↥S.curr.parts) (i : Fin j) : ↥S.curr.parts := quotientBlock S.le (S.phi U i)
theorem phiBar_apply {j : ℕ} {c : V} (S : PartitionTransition V j c)
    (U : ↥S.curr.parts) (i : Fin j) : phiBar S U i = quotientBlock S.le (S.phi U i) := rfl

/-- The partition $\mathcal{P}''$ induced by the fibers of `u ↦ phiBar S [u]_{P'}`. -/
noncomputable def succPartition {j : ℕ} {c : V} (S : PartitionTransition V j c) :
    Finpartition (Finset.univ : Finset V) := by
  classical
  exact Finpartition.ofSetoid
    (Setoid.ker fun u : V ↦ phiBar S ⟨S.curr.part u, S.curr.part_mem.2 (Finset.mem_univ u)⟩)
theorem mem_part_succPartition_iff {j : ℕ} {c : V} (S : PartitionTransition V j c) {u v : V} :
    v ∈ (succPartition S).part u ↔
      phiBar S ⟨S.curr.part u, S.curr.part_mem.2 (Finset.mem_univ u)⟩ =
        phiBar S ⟨S.curr.part v, S.curr.part_mem.2 (Finset.mem_univ v)⟩ := by
  classical exact Finpartition.mem_part_ofSetoid_iff_rel
theorem curr_le_succPartition {j : ℕ} {c : V} (S : PartitionTransition V j c) :
    S.curr ≤ succPartition S := fun B hB ↦ by
  obtain ⟨u, hu⟩ := S.curr.nonempty_of_mem_parts hB
  refine ⟨(succPartition S).part u, (succPartition S).part_mem.2 (Finset.mem_univ u), fun v hv ↦ ?_⟩
  rw [mem_part_succPartition_iff]
  exact congrArg (phiBar S)
    (Subtype.ext ((S.curr.part_eq_of_mem hB hu).trans (S.curr.part_eq_of_mem hB hv).symm))

/-- The successor state $\mathsf{S}' = (\mathcal{P}', \mathcal{P}'', \Phi') \in \mathcal{S}(c)$
of a partition transition $\mathsf{S} = (\mathcal{P}, \mathcal{P}', \Phi)$. -/
noncomputable def succTransition {j : ℕ} {c : V} (S : PartitionTransition V j c) :
    PartitionTransition V j c where
  prev := S.curr
  curr := succPartition S
  le := curr_le_succPartition S
  phi U :=
    let u := ((succPartition S).nonempty_of_mem_parts U.2).choose
    phiBar S ⟨S.curr.part u, S.curr.part_mem.2 (Finset.mem_univ u)⟩
  phi_inj U₁ U₂ h := by
    dsimp only at h
    have hm₁ := ((succPartition S).nonempty_of_mem_parts U₁.2).choose_spec
    have hm₂ := ((succPartition S).nonempty_of_mem_parts U₂.2).choose_spec
    have hmem := (mem_part_succPartition_iff S).2 h
    rw [(succPartition S).part_eq_of_mem U₁.2 hm₁] at hmem
    exact Subtype.ext ((succPartition S).eq_of_mem_parts U₁.2 U₂.2 hmem hm₂)
  phi_c := by
    dsimp only
    have hu := ((succPartition S).nonempty_of_mem_parts
      ((succPartition S).part_mem.2 (Finset.mem_univ c))).choose_spec
    rw [((mem_part_succPartition_iff S).1 hu).symm]
    funext i; rw [phiBar_apply, S.phi_c]; exact quotientBlock_part S.le c
@[simp] theorem succTransition_prev {j : ℕ} {c : V} (S : PartitionTransition V j c) :
    (succTransition S).prev = S.curr := rfl
theorem mem_part_succTransition_curr_iff {j : ℕ} {c : V} (S : PartitionTransition V j c)
    {u v : V} :
    v ∈ (succTransition S).curr.part u ↔
      phiBar S ⟨S.curr.part u, S.curr.part_mem.2 (Finset.mem_univ u)⟩ =
        phiBar S ⟨S.curr.part v, S.curr.part_mem.2 (Finset.mem_univ v)⟩ :=
  mem_part_succPartition_iff S
theorem succTransition_phi_part {j : ℕ} {c : V} (S : PartitionTransition V j c) (u : V) :
    (succTransition S).phi
        ⟨(succTransition S).curr.part u,
          (succTransition S).curr.part_mem.2 (Finset.mem_univ u)⟩ =
      phiBar S ⟨S.curr.part u, S.curr.part_mem.2 (Finset.mem_univ u)⟩ :=
  ((mem_part_succPartition_iff S).1 ((succPartition S).nonempty_of_mem_parts
    ((succPartition S).part_mem.2 (Finset.mem_univ u))).choose_spec).symm

theorem succTransition_curr_eq_of_prev_eq_curr {j : ℕ} {c : V}
    (S : PartitionTransition V j c) (h : S.prev = S.curr) :
    (succTransition S).curr = S.curr := by
  refine le_antisymm (fun B hB ↦ ?_) (succTransition S).le
  obtain ⟨u, hu⟩ := (succTransition S).curr.nonempty_of_mem_parts hB
  refine ⟨S.curr.part u, S.curr.part_mem.2 (Finset.mem_univ u), fun v hv ↦ ?_⟩
  have hbar := (mem_part_succTransition_curr_iff S).1
    (by rwa [(succTransition S).curr.part_eq_of_mem hB hu])
  have hq (x : V) (i : Fin j) :
      (quotientBlock S.le (S.phi ⟨S.curr.part x,
        S.curr.part_mem.2 (Finset.mem_univ x)⟩ i)).1 =
        (S.phi ⟨S.curr.part x, S.curr.part_mem.2 (Finset.mem_univ x)⟩ i).1 := by
    let B := S.phi ⟨S.curr.part x, S.curr.part_mem.2 (Finset.mem_univ x)⟩ i
    obtain ⟨w, hw⟩ := S.prev.nonempty_of_mem_parts B.2
    exact S.curr.eq_of_mem_parts (quotientBlock S.le B).2
      (Eq.mp (congrArg (B.1 ∈ ·) (congrArg Finpartition.parts h)) B.2)
      (subset_quotientBlock S.le B hw) hw
  have hphi_eq : S.phi ⟨S.curr.part u, S.curr.part_mem.2 (Finset.mem_univ u)⟩ =
      S.phi ⟨S.curr.part v, S.curr.part_mem.2 (Finset.mem_univ v)⟩ := by
    funext i
    exact Subtype.ext (by rw [← hq u i, ← hq v i]; exact congrArg Subtype.val (congrFun hbar i))
  have hpart : S.curr.part u = S.curr.part v := congrArg Subtype.val (S.phi_inj hphi_eq)
  rw [hpart]; exact S.curr.mem_part (Finset.mem_univ v)

end QuotientAndSuccessor

end PartitionTransitions

/-! ### Recursive Sequence and Eventual Constancy Criterion -/

section RecursiveSequence

/-- The finite set $\mathcal{M}(c)$ of representations $W \in \mathrm{End}(V)^j$ whose
endomorphisms all fix `c : V`. -/
def fixingReps (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) (c : V) :
    Finset (Fin j → V → V) := Finset.univ.filter fun W ↦ ∀ i : Fin j, W i c = c
theorem fixingReps_def (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) (c : V) :
    fixingReps V j c = Finset.univ.filter fun W ↦ ∀ i : Fin j, W i c = c := rfl

section RecursiveSequenceOps

variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp, grind =] theorem mem_fixingReps {j : ℕ} {c : V} {W : Fin j → V → V} :
    W ∈ fixingReps V j c ↔ ∀ i : Fin j, W i c = c := by simp [fixingReps]

theorem wordEval_fixing {j : ℕ} {c : V} {W : Fin j → V → V}
    (hW : W ∈ fixingReps V j c) (l : List (Fin j)) : wordEval W l c = c := by
  induction l with | nil => rfl | cons i _ ih => simp [ih, mem_fixingReps.1 hW i]

/-- The partition $\mathcal{P}_1$ induced by the fibers of `u ↦ fun i ↦ W i u`. -/
noncomputable def initPartition {j : ℕ} (W : Fin j → V → V) :
    Finpartition (Finset.univ : Finset V) := by
  classical exact Finpartition.ofSetoid (Setoid.ker fun (u : V) (i : Fin j) ↦ W i u)
theorem mem_part_initPartition_iff {j : ℕ} (W : Fin j → V → V) {u v : V} :
    v ∈ (initPartition W).part u ↔ ∀ i : Fin j, W i u = W i v := by
  classical
  simpa [initPartition, funext_iff] using
    (Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker fun (u : V) (i : Fin j) ↦ W i u)
      (a := u) (b := v))

/-- The initial state $\mathsf{S}_1(W) = (\mathcal{P}_0, \mathcal{P}_1, \Phi_1) \in
\mathcal{S}_I(c)$ induced by `W ∈ fixingReps V j c`. -/
noncomputable def initTransition {j : ℕ} {c : V} (W : ↥(fixingReps V j c)) :
    PartitionTransition V j c where
  prev := ⊥
  curr := initPartition W.1
  le := bot_le
  phi B i :=
    let u := ((initPartition W.1).nonempty_of_mem_parts B.2).choose
    ⟨{W.1 i u}, Finpartition.mem_bot_iff.2 ⟨W.1 i u, Finset.mem_univ _, rfl⟩⟩
  phi_inj B₁ B₂ h := by
    dsimp only at h
    have hm₁ := ((initPartition W.1).nonempty_of_mem_parts B₁.2).choose_spec
    have hm₂ := ((initPartition W.1).nonempty_of_mem_parts B₂.2).choose_spec
    have hmem : _ ∈ (initPartition W.1).part _ := (mem_part_initPartition_iff W.1).2
      fun i ↦ Finset.singleton_injective (congrArg Subtype.val (congrFun h i))
    rw [(initPartition W.1).part_eq_of_mem B₁.2 hm₁] at hmem
    exact Subtype.ext ((initPartition W.1).eq_of_mem_parts B₁.2 B₂.2 hmem hm₂)
  phi_c := by
    dsimp only
    have hu := ((initPartition W.1).nonempty_of_mem_parts
      ((initPartition W.1).part_mem.2 (Finset.mem_univ c))).choose_spec
    funext i; apply Subtype.ext; dsimp only
    rw [← (mem_part_initPartition_iff W.1).1 hu i, mem_fixingReps.1 W.2 i, part_bot_eq_singleton]
@[simp] theorem initTransition_prev {j : ℕ} {c : V} (W : ↥(fixingReps V j c)) :
    (initTransition W).prev = ⊥ := rfl
theorem initTransition_mem_initialTransitions {j : ℕ} {c : V} (W : ↥(fixingReps V j c)) :
    initTransition W ∈ initialTransitions V j c := mem_initialTransitions.2 rfl
theorem mem_part_initTransition_curr_iff {j : ℕ} {c : V} (W : ↥(fixingReps V j c)) {u v : V} :
    v ∈ (initTransition W).curr.part u ↔ ∀ i : Fin j, W.1 i u = W.1 i v :=
  mem_part_initPartition_iff W.1
theorem initTransition_phi_part {j : ℕ} {c : V} (W : ↥(fixingReps V j c)) (u : V) (i : Fin j) :
    ((initTransition W).phi
        ⟨(initTransition W).curr.part u,
          (initTransition W).curr.part_mem.2 (Finset.mem_univ u)⟩ i).1 = {W.1 i u} := by
  let u₀ := ((initPartition W.1).nonempty_of_mem_parts
    ((initPartition W.1).part_mem.2 (Finset.mem_univ u))).choose
  have hu₀ : u₀ ∈ (initPartition W.1).part u := ((initPartition W.1).nonempty_of_mem_parts
    ((initPartition W.1).part_mem.2 (Finset.mem_univ u))).choose_spec
  change ({W.1 i u₀} : Finset V) = {W.1 i u}; rw [(mem_part_initPartition_iff W.1).1 hu₀ i]

/-- The recursive sequence of transition states $\mathsf{S}_m(W)$ for `m ≥ 1`, defined by
$\mathsf{S}_1(W) = \mathrm{initTransition}(W)$ and
$\mathsf{S}_{m+1}(W) = \mathrm{succTransition}(\mathsf{S}_m(W))$. -/
noncomputable def seqTransition {j : ℕ} {c : V} (m : ℕ) (W : ↥(fixingReps V j c)) :
    PartitionTransition V j c := succTransition^[m - 1] (initTransition W)
@[simp] theorem seqTransition_one {j : ℕ} {c : V} (W : ↥(fixingReps V j c)) :
    seqTransition 1 W = initTransition W := rfl
theorem seqTransition_succ {j : ℕ} {c : V} {m : ℕ} (hm : 1 ≤ m) (W : ↥(fixingReps V j c)) :
    seqTransition (m + 1) W = succTransition (seqTransition m W) := by
  have heq : (m + 1) - 1 = (m - 1) + 1 := by omega
  simp only [seqTransition, heq, Function.iterate_succ_apply']

/-- For `m ≥ 1`, $\Phi_m([u]_m)_i = [W_i(u)]_{m-1}$. -/
theorem seqTransition_phi_apply {j : ℕ} {c : V} {m : ℕ} (hm : 1 ≤ m)
    (W : ↥(fixingReps V j c)) (u : V) (i : Fin j) :
    ((seqTransition m W).phi
        ⟨(seqTransition m W).curr.part u,
          (seqTransition m W).curr.part_mem.2 (Finset.mem_univ u)⟩ i).1 =
      (seqTransition m W).prev.part (W.1 i u) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [seqTransition_one, initTransition_phi_part, initTransition_prev, part_bot_eq_singleton]
  | succ k hk ih =>
    rw [seqTransition_succ hk, succTransition_phi_part, phiBar_apply]
    refine quotientBlock_eq_of_mem (seqTransition k W).le ?_
    rw [ih]; exact (seqTransition k W).prev.mem_part (Finset.mem_univ _)

private lemma list_eq_append_singleton {α : Type*} {m : ℕ} {l : List α}
    (hl : l.length = m + 1) : ∃ (l' : List α) (a : α), l'.length = m ∧ l = l' ++ [a] := by
  have hrev : l.reverse ≠ [] := by simp [← List.length_pos_iff, hl]
  cases hr : l.reverse with
  | nil => exact (hrev hr).elim
  | cons a r =>
    refine ⟨r.reverse, a, ?_, by have := congrArg List.reverse hr; simpa using this⟩
    have hlen := congrArg List.length hr
    rw [List.length_reverse, hl, List.length_cons] at hlen; rw [List.length_reverse]; omega

/-- For `m ≥ 1`, vertices `u, v ∈ V` lie in the same block of `(seqTransition m W).curr` if and
only if every word of length `m` takes the same value at `u` and `v`. -/
theorem mem_part_seqTransition_iff {j : ℕ} {c : V} {m : ℕ} (hm : 1 ≤ m)
    (W : ↥(fixingReps V j c)) {u v : V} :
    v ∈ (seqTransition m W).curr.part u ↔
      ∀ l : List (Fin j), l.length = m → wordEval W.1 l u = wordEval W.1 l v := by
  induction m, hm using Nat.le_induction generalizing u v with
  | base =>
    rw [seqTransition_one, mem_part_initTransition_curr_iff]
    refine ⟨fun h l hl ↦ ?_, fun h i ↦ h [i] rfl⟩
    rcases l with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> simp_all
  | succ k hk ih =>
    have hq (x : V) (i : Fin j) :
        (quotientBlock (seqTransition k W).le
          ((seqTransition k W).phi ⟨(seqTransition k W).curr.part x,
            (seqTransition k W).curr.part_mem.2 (Finset.mem_univ x)⟩ i)).1 =
          (seqTransition k W).curr.part (W.1 i x) :=
      quotientBlock_eq_of_mem (seqTransition k W).le (by
        rw [seqTransition_phi_apply hk]
        exact (seqTransition k W).prev.mem_part (Finset.mem_univ _))
    rw [seqTransition_succ hk, mem_part_succTransition_curr_iff, funext_iff]
    simp_rw [phiBar_apply, Subtype.ext_iff, hq, ← (seqTransition k W).curr.mem_part_iff_part_eq_part
      (Finset.mem_univ _) (Finset.mem_univ _), ih]
    refine ⟨fun h l hl ↦ ?_, fun h i l' hl' ↦ ?_⟩
    · obtain ⟨l', i, hl', rfl⟩ := list_eq_append_singleton hl
      simpa [wordEval_append] using (h i l' hl').symm
    · simpa [wordEval_append] using (h (l' ++ [i]) (by simp [hl'])).symm

/-- If `(seqTransition m W).prev = (seqTransition m W).curr` (`1 ≤ m`), the sequence stabilizes:
`(seqTransition (m + 1) W).curr = (seqTransition m W).curr`. -/
theorem seqTransition_stabilizes {j : ℕ} {c : V} {m : ℕ} (hm : 1 ≤ m)
    (W : ↥(fixingReps V j c))
    (hstab : (seqTransition m W).prev = (seqTransition m W).curr) :
    (seqTransition (m + 1) W).curr = (seqTransition m W).curr := by
  rw [seqTransition_succ hm]; exact succTransition_curr_eq_of_prev_eq_curr (seqTransition m W) hstab

private def stepTrace {j : ℕ} (W : Fin j → V → V) : List (Fin j) → V → List V
  | [], u => [u]
  | i :: l, u => wordEval W (i :: l) u :: stepTrace W l u

omit [Fintype V] [DecidableEq V] in
private lemma length_stepTrace {j : ℕ} (W : Fin j → V → V) (l : List (Fin j)) (u : V) :
    (stepTrace W l u).length = l.length + 1 := by
  induction l with | nil => rfl | cons _ _ ih => simp [stepTrace, ih]

omit [Fintype V] [DecidableEq V] in
private lemma mem_stepTrace_suffix {j : ℕ} (W : Fin j → V → V) (l : List (Fin j)) (u : V)
    {x : V} (hx : x ∈ stepTrace W l u) :
    ∃ l₁ : List (Fin j), wordEval W l u = wordEval W l₁ x := by
  induction l with
  | nil => simp only [stepTrace, List.mem_singleton] at hx; exact ⟨[], by simp [hx]⟩
  | cons i r ih =>
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact ⟨[], rfl⟩
    · obtain ⟨l₁, hl₁⟩ := ih hx'; exact ⟨i :: l₁, by simp [hl₁]⟩

omit [Fintype V] [DecidableEq V] in
private lemma exists_cycle_of_stepTrace_not_nodup {j : ℕ} (W : Fin j → V → V) (l : List (Fin j))
    (u : V) (hnd : ¬ (stepTrace W l u).Nodup) :
    ∃ (v : V) (cyc l₁ : List (Fin j)),
      0 < cyc.length ∧ wordEval W cyc v = v ∧ wordEval W l₁ v = wordEval W l u := by
  induction l with
  | nil => simp [stepTrace] at hnd
  | cons i r ih =>
    rw [stepTrace, List.nodup_cons] at hnd
    by_cases hmem : wordEval W (i :: r) u ∈ stepTrace W r u
    · obtain ⟨l₁, hl₁⟩ := mem_stepTrace_suffix W r u hmem
      exact ⟨wordEval W (i :: r) u, i :: l₁, [], by simp,
        by rw [wordEval_cons, ← hl₁, wordEval_cons], rfl⟩
    · obtain ⟨v, cyc, l₁, hcyc, hfix, hl₁⟩ := ih (fun hr ↦ hnd ⟨hmem, hr⟩)
      exact ⟨v, cyc, i :: l₁, hcyc, hfix, by rw [wordEval_cons, hl₁, wordEval_cons]⟩

private lemma wordEval_eq_const_of_eventuallyConstant {j : ℕ} {c : V}
    (hj : 0 < j) (W : ↥(fixingReps V j c))
    (hEC : IsEventuallyConstant ((jordanRepEquiv V j).symm W.1))
    {l : List (Fin j)} (hl : l.length = Fintype.card V - 1) (u : V) :
    wordEval W.1 l u = c := by
  obtain ⟨C, hC, _, _, l₀, hl₀⟩ := hEC
  have hc_mem : c ∈ fiber C (Quiver.SingleObj.star (Fin j)) := by
    have hmem := hl₀ (Quiver.SingleObj.listToPath (List.replicate (l₀ + 1) (⟨0, hj⟩ : Fin j)))
      (by simp [length_listToPath]) ⟨c, mem_fiber.2 (Finset.mem_univ _)⟩
    rwa [evalPath_listToPath_eq_wordEval, Equiv.apply_symm_apply, wordEval_fixing W.2] at hmem
  rw [fiber_transversal_eq_singleton hC, Finset.mem_singleton] at hc_mem
  have hfibC : fiber C (Quiver.SingleObj.star (Fin j)) = {c} := by
    rw [fiber_transversal_eq_singleton hC, hc_mem]
  by_contra hne
  have hnot_nodup : ¬ (stepTrace W.1 l u).Nodup := fun hnd ↦ by
    have hsub : (stepTrace W.1 l u).toFinset ⊆ Finset.univ.erase c := fun x hx ↦
      Finset.mem_erase.2 ⟨fun hxc ↦ by
        obtain ⟨l₁, hl₁⟩ := mem_stepTrace_suffix W.1 l u (List.mem_toFinset.1 hx)
        rw [hxc, wordEval_fixing W.2] at hl₁; exact hne hl₁, Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, length_stepTrace, hl,
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ] at hcard; omega
  obtain ⟨v, cyc, l₁, hcyc, hfix, hl₁⟩ := exists_cycle_of_stepTrace_not_nodup W.1 l u hnot_nodup
  have hlen : l₀ < (l₁ ++ (List.replicate (l₀ + 1) cyc).flatten).length := by
    have hmul : l₀ + 1 ≤ (l₀ + 1) * cyc.length := Nat.le_mul_of_pos_right _ hcyc
    simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul]; omega
  have hpow : wordEval W.1 (List.replicate (l₀ + 1) cyc).flatten v = v := by
    induction (l₀ + 1) with | zero => rfl | succ _ ih => simp [List.replicate_succ, ih, hfix]
  have hmem := hl₀ (Quiver.SingleObj.listToPath (l₁ ++ (List.replicate (l₀ + 1) cyc).flatten))
    (by simpa [length_listToPath] using hlen) ⟨v, mem_fiber.2 (Finset.mem_univ _)⟩
  rw [evalPath_listToPath_eq_wordEval, Equiv.apply_symm_apply, hfibC, Finset.mem_singleton] at hmem
  exact hne (by simpa [hpow, hl₁] using hmem)

/-- Main equivalence (Section 6.2): for `2 ≤ |V|`, `0 < j`, and `W ∈ fixingReps V j c`,
the `(n - 1)`-th partition state `seqTransition (|V| - 1) W` is terminal if and only if
`W` corresponds to an eventually constant representation. -/
theorem seqTransition_terminal_iff_isEventuallyConstant {j : ℕ} {c : V}
    (hn : 2 ≤ Fintype.card V) (hj : 0 < j) (W : ↥(fixingReps V j c)) :
    seqTransition (Fintype.card V - 1) W ∈ terminalTransitions V j c ↔
      IsEventuallyConstant ((jordanRepEquiv V j).symm W.1) := by
  have hm : 1 ≤ Fintype.card V - 1 := by omega
  rw [mem_terminalTransitions, isTerminalTransition_iff]
  constructor
  · intro htop
    refine ⟨mkTransversal (fun _ ↦ c), mkTransversal_mem_transversals _, Finset.subset_univ _,
      ?_, Fintype.card V - 1, ?_⟩
    · intro _ _ i u hu; rw [fiber_mkTransversal, Finset.mem_singleton] at hu ⊢
      simp [hu, mem_fixingReps.1 W.2 i]
    · intro a b p hp u
      obtain rfl := Subsingleton.elim a (Quiver.SingleObj.star (Fin j))
      obtain rfl := Subsingleton.elim b (Quiver.SingleObj.star (Fin j))
      let l := Quiver.SingleObj.pathToList p
      have hl_len : Fintype.card V - 1 ≤ l.length := by simpa [l, length_pathToList] using hp.le
      let k := l.length - (Fintype.card V - 1)
      have hc_top : (⊤ : Finpartition (Finset.univ : Finset V)).part c = Finset.univ :=
        Finset.mem_singleton.1 (Finpartition.parts_top_subset _
          ((⊤ : Finpartition (Finset.univ : Finset V)).part_mem.2 (Finset.mem_univ c)))
      have heq₂ : wordEval W.1 (l.drop k) c = wordEval W.1 (l.drop k) u.1 :=
        (mem_part_seqTransition_iff hm W).1 (by rw [htop, hc_top]; exact Finset.mem_univ _)
          (l.drop k) (by simp [List.length_drop]; omega)
      rw [evalPath_eq_wordEval, show Quiver.SingleObj.pathToList p = l from rfl,
        ← List.take_append_drop k l, wordEval_append, ← heq₂, wordEval_fixing W.2,
        wordEval_fixing W.2, fiber_mkTransversal]; exact Finset.mem_singleton_self c
  · intro hEC
    have hpart_eq : (seqTransition (Fintype.card V - 1) W).curr.part c = Finset.univ :=
      Finset.eq_univ_of_forall fun u ↦ (mem_part_seqTransition_iff hm W).2 fun l hl ↦ by
        rw [wordEval_fixing W.2 l, wordEval_eq_const_of_eventuallyConstant hj W hEC hl u]
    refine le_antisymm le_top fun B hB ↦ ⟨(seqTransition (Fintype.card V - 1) W).curr.part c,
      (seqTransition (Fintype.card V - 1) W).curr.part_mem.2 (Finset.mem_univ c), ?_⟩
    rw [hpart_eq]; exact (⊤ : Finpartition (Finset.univ : Finset V)).le hB

/-- Endomorphism tuple extracted from an initial transition `S ∈ initialTransitions V j c`. -/
noncomputable def initialTransitionMap {j : ℕ} {c : V} (S : ↥(initialTransitions V j c))
    (i : Fin j) (u : V) : V :=
  have hmem : (S.1.phi ⟨S.1.curr.part u, S.1.curr.part_mem.2 (Finset.mem_univ u)⟩ i).1 ∈
      (⊥ : Finpartition (Finset.univ : Finset V)).parts := (mem_initialTransitions.1 S.2) ▸
    (S.1.phi ⟨S.1.curr.part u, S.1.curr.part_mem.2 (Finset.mem_univ u)⟩ i).2
  (Finpartition.mem_bot_iff.1 hmem).choose

theorem singleton_initialTransitionMap {j : ℕ} {c : V} (S : ↥(initialTransitions V j c))
    (i : Fin j) (u : V) :
    {initialTransitionMap S i u} =
      (S.1.phi ⟨S.1.curr.part u, S.1.curr.part_mem.2 (Finset.mem_univ u)⟩ i).1 :=
  (Finpartition.mem_bot_iff.1 ((mem_initialTransitions.1 S.2) ▸
    (S.1.phi ⟨S.1.curr.part u, S.1.curr.part_mem.2 (Finset.mem_univ u)⟩ i).2 :
      _ ∈ (⊥ : Finpartition (Finset.univ : Finset V)).parts)).choose_spec.2

theorem initialTransitionMap_mem_fixingReps {j : ℕ} {c : V}
    (S : ↥(initialTransitions V j c)) : initialTransitionMap S ∈ fixingReps V j c := by
  refine mem_fixingReps.2 fun i ↦ ?_
  have hphic := congrArg Subtype.val (congrFun S.1.phi_c i)
  have hpart_c : S.1.prev.part c = {c} := by
    rw [mem_initialTransitions.1 S.2, part_bot_eq_singleton c]
  exact Finset.singleton_injective
    ((singleton_initialTransitionMap S i c).trans (hphic.trans hpart_c))

end RecursiveSequenceOps

/-- Bijection $\mathcal{M}(c) \simeq \mathcal{S}_I(c)$ sending `W` to `initTransition W`. -/
noncomputable def fixingRepsEquivInitialTransitions (V : Type*) [Fintype V] [DecidableEq V]
    (j : ℕ) (c : V) : ↥(fixingReps V j c) ≃ ↥(initialTransitions V j c) where
  toFun W := ⟨initTransition W, initTransition_mem_initialTransitions W⟩
  invFun S := ⟨initialTransitionMap S, initialTransitionMap_mem_fixingReps S⟩
  left_inv W := Subtype.ext (funext fun i ↦ funext fun u ↦ Finset.singleton_injective
    ((singleton_initialTransitionMap
      ⟨initTransition W, initTransition_mem_initialTransitions W⟩ i u).trans
      (initTransition_phi_part W u i)))
  right_inv S := by
    apply Subtype.ext; dsimp only
    let W₀ : ↥(fixingReps V j c) :=
      ⟨initialTransitionMap S, initialTransitionMap_mem_fixingReps S⟩
    have hcurr : initPartition W₀.1 = S.1.curr := by
      refine finpartition_eq_of_part_eq fun u ↦ ?_; ext v
      rw [mem_part_initPartition_iff,
        S.1.curr.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u), eq_comm,
        ← Subtype.ext_iff (a1 := ⟨S.1.curr.part u, S.1.curr.part_mem.2 (Finset.mem_univ u)⟩)
          (a2 := ⟨S.1.curr.part v, S.1.curr.part_mem.2 (Finset.mem_univ v)⟩),
        ← S.1.phi_inj.eq_iff, funext_iff]
      refine forall_congr' fun i ↦ ?_
      rw [Subtype.ext_iff, ← singleton_initialTransitionMap S i u,
        ← singleton_initialTransitionMap S i v, Finset.singleton_inj]
    refine PartitionTransition.ext (mem_initialTransitions.1 S.2).symm hcurr fun U h₁ h₂ i ↦ ?_
    obtain ⟨u, hu⟩ := S.1.curr.nonempty_of_mem_parts h₂
    have hu_eq : S.1.curr.part u = U := S.1.curr.part_eq_of_mem h₂ hu
    have h₁' : (⟨U, h₁⟩ : ↥(initTransition W₀).curr.parts) =
        ⟨(initTransition W₀).curr.part u,
          (initTransition W₀).curr.part_mem.2 (Finset.mem_univ u)⟩ :=
      (Subtype.ext (by change (initPartition W₀.1).part u = U; rw [hcurr, hu_eq])).symm
    change ((initTransition W₀).phi ⟨U, h₁⟩ i).1 = (S.1.phi ⟨U, h₂⟩ i).1
    rw [h₁', initTransition_phi_part W₀ u i,
      show (⟨U, h₂⟩ : ↥S.1.curr.parts) =
        ⟨S.1.curr.part u, S.1.curr.part_mem.2 (Finset.mem_univ u)⟩ from Subtype.ext hu_eq.symm,
      ← singleton_initialTransitionMap S i u]

end RecursiveSequence

/-! ### Recursive State Weights and Target Generating Function -/

section StateWeights

/-- Recursive weight $\mu_m(\mathsf{S}) \in R_V$ assigned to a partition transition $\mathsf{S}$
at `c : V`: at `m = 1` it is `jordanRepTargetWeight W` when `S = initTransition W` and `0`
otherwise; at `m + 1` (`m ≥ 1`) it sums `stateWeight V j c m T` over predecessors `T` with
`succTransition T = S`. -/
noncomputable def stateWeight (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) (c : V) :
    ℕ → PartitionTransition V j c → VertexPoly V
  | 0, _ => 0
  | 1, S =>
    if h : S ∈ initialTransitions V j c then
      jordanRepTargetWeight ((fixingRepsEquivInitialTransitions V j c).symm ⟨S, h⟩).1
    else 0
  | m + 2, S =>
    ∑ T ∈ Finset.univ.filter (fun T : PartitionTransition V j c ↦ succTransition T = S),
      stateWeight V j c (m + 1) T

/-- The subset of `fixingReps V j c` consisting of eventually constant representations. -/
noncomputable def fixingECReps (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) (c : V) :
    Finset (Fin j → V → V) := by
  classical
  exact (fixingReps V j c).filter fun W ↦ IsEventuallyConstant ((jordanRepEquiv V j).symm W)

theorem fixingECReps_def (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) (c : V) :
    fixingECReps V j c = by
      classical
      exact (fixingReps V j c).filter fun W ↦ IsEventuallyConstant ((jordanRepEquiv V j).symm W) :=
  rfl

section StateWeightLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp] theorem stateWeight_one_of_mem {j : ℕ} {c : V} {S : PartitionTransition V j c}
    (h : S ∈ initialTransitions V j c) :
    stateWeight V j c 1 S =
      jordanRepTargetWeight ((fixingRepsEquivInitialTransitions V j c).symm ⟨S, h⟩).1 := by
  simp [stateWeight, h]
@[simp] theorem stateWeight_one_of_notMem {j : ℕ} {c : V} {S : PartitionTransition V j c}
    (h : S ∉ initialTransitions V j c) : stateWeight V j c 1 S = 0 := by simp [stateWeight, h]
theorem stateWeight_succ {j : ℕ} {c : V} {m : ℕ} (hm : 1 ≤ m) (S : PartitionTransition V j c) :
    stateWeight V j c (m + 1) S =
      ∑ T ∈ Finset.univ.filter (fun T : PartitionTransition V j c ↦ succTransition T = S),
        stateWeight V j c m T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rfl

/-- Weight characterization for `m ≥ 1`: $\mu_m(\mathsf{S})$ equals the sum of
`jordanRepTargetWeight` over all `W ∈ fixingReps V j c` whose `m`-th state is `S`. -/
theorem stateWeight_eq_sum_seqTransition {j : ℕ} {c : V} {m : ℕ} (hm : 1 ≤ m)
    (S : PartitionTransition V j c) :
    stateWeight V j c m S =
      ∑ W ∈ (fixingReps V j c).attach.filter (fun W ↦ seqTransition m W = S),
        jordanRepTargetWeight W.1 := by
  induction m, hm using Nat.le_induction generalizing S with
  | base =>
    by_cases hS : S ∈ initialTransitions V j c
    · rw [stateWeight_one_of_mem hS]
      have hfilt : (fixingReps V j c).attach.filter (fun W ↦ seqTransition 1 W = S) =
          {(fixingRepsEquivInitialTransitions V j c).symm ⟨S, hS⟩} := by
        ext W; rw [Finset.mem_filter, Finset.mem_singleton, seqTransition_one]
        exact ⟨fun ⟨_, hW⟩ ↦ (Equiv.eq_symm_apply _).2 (Subtype.ext hW),
          fun hW ↦ hW ▸ ⟨Finset.mem_attach _ _, congrArg Subtype.val
            ((fixingRepsEquivInitialTransitions V j c).apply_symm_apply ⟨S, hS⟩)⟩⟩
      rw [hfilt, Finset.sum_singleton]
    · rw [stateWeight_one_of_notMem hS]; symm
      exact Finset.sum_eq_zero fun W hW ↦ False.elim (hS ((seqTransition_one W ▸
        (Finset.mem_filter.1 hW).2) ▸ initTransition_mem_initialTransitions W))
  | succ k hk ih =>
    rw [stateWeight_succ hk]; simp_rw [ih]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (fixingReps V j c).attach.filter (fun W ↦ seqTransition (k + 1) W = S))
      (t := Finset.univ.filter (fun T : PartitionTransition V j c ↦ succTransition T = S))
      (g := fun W ↦ seqTransition k W) (fun W hW ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ _, by rw [← seqTransition_succ hk, (Finset.mem_filter.1 hW).2]⟩)]
    refine Finset.sum_congr rfl fun T hT ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext W; simp only [Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun hWT ↦ ⟨by rw [seqTransition_succ hk, hWT, (Finset.mem_filter.1 hT).2], hWT⟩,
      fun ⟨_, hWT⟩ ↦ hWT⟩

@[simp, grind =] theorem mem_fixingECReps {j : ℕ} {c : V} {W : Fin j → V → V} :
    W ∈ fixingECReps V j c ↔
      W ∈ fixingReps V j c ∧ IsEventuallyConstant ((jordanRepEquiv V j).symm W) := by
  classical simp [fixingECReps]

/-- Summing $\mu_{n-1}(\mathsf{S})$ over terminal states $\mathsf{S} \in \mathcal{S}_T(c)$ gives
the weight of eventually constant representations fixing `c`. -/
theorem sum_terminal_stateWeight {j : ℕ} {c : V}
    (hn : 2 ≤ Fintype.card V) (hj : 0 < j) :
    ∑ S ∈ terminalTransitions V j c, stateWeight V j c (Fintype.card V - 1) S =
      ∑ W ∈ fixingECReps V j c, jordanRepTargetWeight W := by
  have hm : 1 ≤ Fintype.card V - 1 := by omega
  simp_rw [stateWeight_eq_sum_seqTransition hm]
  have hfib :
      ∑ S ∈ terminalTransitions V j c,
        ∑ W ∈ (fixingReps V j c).attach.filter
            (fun W ↦ seqTransition (Fintype.card V - 1) W = S),
          jordanRepTargetWeight W.1 =
        ∑ W ∈ (fixingReps V j c).attach.filter
            (fun W ↦ seqTransition (Fintype.card V - 1) W ∈ terminalTransitions V j c),
          jordanRepTargetWeight W.1 := by
    refine (Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl).trans
      (Finset.sum_fiberwise_of_maps_to (g := fun W ↦ seqTransition (Fintype.card V - 1) W)
        (fun _ hW ↦ (Finset.mem_filter.1 hW).2) (fun W ↦ jordanRepTargetWeight W.1))
    ext W; simp only [Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun hW ↦ ⟨hW ▸ hS, hW⟩, fun ⟨_, hW⟩ ↦ hW⟩
  rw [hfib]
  refine Finset.sum_bij (fun W _ ↦ W.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
  · intro W hW; rw [Finset.mem_filter] at hW
    exact mem_fixingECReps.2 ⟨W.2, (seqTransition_terminal_iff_isEventuallyConstant hn hj W).1 hW.2⟩
  · intro W hW; rw [mem_fixingECReps] at hW
    exact ⟨⟨W, hW.1⟩, Finset.mem_filter.2 ⟨Finset.mem_attach _ _,
      (seqTransition_terminal_iff_isEventuallyConstant hn hj ⟨W, hW.1⟩).2 hW.2⟩, rfl⟩

end StateWeightLemmas

/-- Partition algorithm formula for the target-specialized generating function of the $j$-loop
Jordan quiver (Section 6.2):
$P(\mathbf{x}) = \sum_{c \in V} \sum_{\mathsf{S} \in \mathcal{S}_T(c)} \mu_{n-1}(\mathsf{S})$. -/
theorem targetGenFun_jordan_eq_sum_stateWeight (V : Type*) [Fintype V] [DecidableEq V]
    {j : ℕ} (hn : 2 ≤ Fintype.card V) (hj : 0 < j) :
    MvPolynomial.rename RepVertex.elem
        (targetGenFun (fun _ : Quiver.SingleObj (Fin j) ↦ V)) =
      ∑ c : V, ∑ S ∈ terminalTransitions V j c,
        stateWeight V j c (Fintype.card V - 1) S := by
  classical
  let V' := fun _ : Quiver.SingleObj (Fin j) ↦ V
  rw [targetGenFun_def, edgeGenFun_def, edgeGenFunOn_def, map_sum, map_sum]
  have hsum_ec :
      ∑ W ∈ eventuallyConstantRepsOn V' Finset.univ,
          MvPolynomial.rename RepVertex.elem (targetSpec _ (graphWeight (repGraph W))) =
        ∑ W ∈ Finset.univ.filter
            (fun W : Fin j → V → V ↦ IsEventuallyConstant ((jordanRepEquiv V j).symm W)),
          jordanRepTargetWeight W := by
    refine Finset.sum_bij (fun W _ ↦ jordanRepEquiv V j W) ?_
      (fun _ _ _ _ h ↦ (jordanRepEquiv V j).injective h) ?_ ?_
    · intro W hW; rw [mem_eventuallyConstantRepsOn] at hW
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hW⟩
    · intro W hW; rw [Finset.mem_filter] at hW
      exact ⟨(jordanRepEquiv V j).symm W, mem_eventuallyConstantRepsOn.2 hW.2,
        Equiv.apply_symm_apply _ _⟩
    · intro W _; conv_lhs => rw [← (jordanRepEquiv V j).symm_apply_apply W]
      exact targetSpec_repGraph_jordanRep _
  have hsplit :
      (Finset.univ : Finset (Fin j → V → V)).filter
          (fun W ↦ IsEventuallyConstant ((jordanRepEquiv V j).symm W)) =
        (Finset.univ : Finset V).biUnion fun c ↦ fixingECReps V j c := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, mem_fixingECReps]
    refine ⟨fun hEC ↦ ?_, fun ⟨_, hEC⟩ ↦ hEC.2⟩
    have ⟨C, hC, _, hclosed, _⟩ := hEC
    refine ⟨transversalElem hC (Quiver.SingleObj.star (Fin j)), mem_fixingReps.2 fun i ↦ ?_, hEC⟩
    have hmap := hclosed (Quiver.SingleObj.toHom i)
      ⟨transversalElem hC _, mem_fiber.2 (Finset.mem_univ _)⟩
      (by rw [fiber_transversal_eq_singleton hC]; exact Finset.mem_singleton_self _)
    rwa [fiber_transversal_eq_singleton hC, Finset.mem_singleton] at hmap
  have hdisj :
      ((Finset.univ : Finset V) : Set V).PairwiseDisjoint fun c ↦ fixingECReps V j c := by
    intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro W hW₁ hW₂; rw [mem_fixingECReps] at hW₁ hW₂
    obtain ⟨C, hC, _, _, l₀, hl₀⟩ := hW₁.2
    have hp (x : V) (hx : W ∈ fixingReps V j x) :
        x = transversalElem hC (Quiver.SingleObj.star (Fin j)) := by
      have hm := hl₀ (Quiver.SingleObj.listToPath (List.replicate (l₀ + 1) (⟨0, hj⟩ : Fin j)))
        (by simp [length_listToPath]) ⟨x, mem_fiber.2 (Finset.mem_univ _)⟩
      rwa [evalPath_listToPath_eq_wordEval, Equiv.apply_symm_apply, wordEval_fixing hx,
        fiber_transversal_eq_singleton hC, Finset.mem_singleton] at hm
    exact hne ((hp c₁ hW₁.1).trans (hp c₂ hW₂.1).symm)
  rw [hsum_ec, hsplit, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [(sum_terminal_stateWeight (c := c) hn hj).symm]

end StateWeights

end Papers.arxiv_2606_16956
