module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2606_03484.SequentHelpers
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases

/-!
# Labeled Tree-Sequent Calculus $\mathsf{CSGL}$, Derivations, Soundness, and Rule Schemata

This module formalizes the labeled tree-sequent calculus $\mathsf{CSGL}$ for Gödel–Löb provability
logic $\mathsf{GL}$, together with potentially infinite derivations, proof branches, proof height,
label equivariance, line-like and end-active proofs, soundness, rule admissibility and
invertibility predicates, Poggiolesi's binary $\Box\mathsf{L}'$ rule, and the explicit Löb axiom
derivation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.CSGLProof`: finite proof trees in $\mathsf{CSGL}$ under set-union
  context semantics, with cumulative rule constructors (`CSGLProof.impL_cum`,
  `CSGLProof.impR_cum`, `CSGLProof.fourL_cum`, `CSGLProof.boxL_cum`, `CSGLProof.boxR_cum`),
  `CSGLProof.branches`, `CSGLProof.height`, `CSGLProof.mapLabels`, `CSGLProof.IsLineLike`, and
  `CSGLProof.IsEndActive`.
- `Papers.arxiv_2606_03484.CSGLRuleStep`, `Papers.arxiv_2606_03484.CSGLDeriv`: single-step
  $\mathsf{CSGL}$ inference relation and potentially infinite derivations, connected to finite
  proofs via `CSGLProof.toDeriv` and `CSGLDeriv.nonempty_csglProof_of_finite_initial`.
- `Papers.arxiv_2606_03484.CSGLProof.isValidUniv`, `Papers.arxiv_2606_03484.CSGLProof.isValid`:
  soundness of $\mathsf{CSGL}$ with respect to relational $\mathsf{GL}$-models.
- `Papers.arxiv_2606_03484.SequentRule`: general $n$-ary tree-sequent rules with
  `SequentRule.IsAdmissible`, `SequentRule.IsHPAdmissible`, `SequentRule.inverse`,
  `SequentRule.IsInvertible`, and `SequentRule.IsHPInvertible`, together with `impLRule`,
  `fourLRule`, `impRRule`, `boxLRule`, `boxRRule`, `wkRule`, and `cutRule`.
- `Papers.arxiv_2606_03484.boxLPrimeRule`, `Papers.arxiv_2606_03484.CSGLProof.boxLPrimeLeft`,
  `Papers.arxiv_2606_03484.CSGLProof.boxLPrime`, `Papers.arxiv_2606_03484.lobExampleProof`:
  derivable left premise of Poggiolesi's binary $\Box\mathsf{L}'$ rule and the explicit line-like,
  end-active proof of Löb's axiom instance $\Box(\Box p \to p) \to \Box p$.

## Source correspondence

- `sec-tree-sequents.tex`: `CSGLProof`, `CSGLRuleStep`, `CSGLDeriv`, `CSGLProof.branches`,
  `CSGLProof.height`, `CSGLProof.isValidUniv`, `CSGLProof.isValid`.
- `sec-tree-sequents.tex`:
  `boxLPrimeRule`, `CSGLProof.boxLPrimeLeft`, `CSGLProof.boxLPrime`, `lobExampleProof`,
  `wkRule`, `cutRule`, `SequentRule.IsAdmissible`, `SequentRule.IsHPAdmissible`,
  `SequentRule.inverse`, `SequentRule.IsInvertible`, `SequentRule.IsHPInvertible`.
- `sec-proof-search.tex` (line-like and end-active definitions):
  `CSGLProof.IsLineLike`, `CSGLProof.IsEndActive`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_03484

section CalculusAndDerivations

universe u v v' w

variable {Atm : Type u} {Lab : Type v} {Lab' : Type v'}

/-- Finite proof trees in the labeled tree-sequent calculus $\mathsf{CSGL}$ for Gödel–Löb logic,
formulated under set-union context semantics. -/
inductive CSGLProof : TreeSequent Atm Lab → Type (max u v)
  /-- Atomic initial rule $\mathsf{id}_1$: $\mathcal{T}, \Gamma, x : p \vdash x : p, \Delta$. -/
  | id1 {S : TreeSequent Atm Lab} (x : Lab) (p : Atm)
      (ha : (x, .var p) ∈ S.ant) (hc : (x, .var p) ∈ S.con) : CSGLProof S
  /-- Boxed initial rule $\mathsf{id}_2$:
  $\mathcal{T}, \Gamma, x : \Box \varphi \vdash x : \Box \varphi, \Delta$. -/
  | id2 {S : TreeSequent Atm Lab} (x : Lab) (φ : Formula Atm)
      (ha : (x, φ.box) ∈ S.ant) (hc : (x, φ.box) ∈ S.con) : CSGLProof S
  /-- Falsum left initial rule $\bot\mathsf{L}$: $\mathcal{T}, \Gamma, x : \bot \vdash \Delta$. -/
  | botL {S : TreeSequent Atm Lab} (x : Lab) (ha : (x, .bot) ∈ S.ant) : CSGLProof S
  /-- Left implication rule $\to\mathsf{L}$ with context $\Gamma$. -/
  | impL {S S₁ S₂ : TreeSequent Atm Lab} (Γ : Finset (Lab × Formula Atm))
      (x : Lab) (φ ψ : Formula Atm) (hrel₁ : S₁.rel = S.rel) (hrel₂ : S₂.rel = S.rel)
      (hant : S.ant = insertForm x (φ.imp ψ) Γ)
      (hant₁ : S₁.ant = insertForm x ψ Γ) (hcon₁ : S₁.con = S.con)
      (hant₂ : S₂.ant = Γ) (hcon₂ : S₂.con = insertForm x φ S.con)
      (d₁ : CSGLProof S₁) (d₂ : CSGLProof S₂) : CSGLProof S
  /-- Transitivity propagation rule $\mathsf{4L}$ along $xRy \in \mathcal{T}$. -/
  | fourL {S S₁ : TreeSequent Atm Lab} (x y : Lab) (φ : Formula Atm)
      (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant)
      (hrel₁ : S₁.rel = S.rel) (hant₁ : S₁.ant = insertForm y φ.box S.ant)
      (hcon₁ : S₁.con = S.con) (d₁ : CSGLProof S₁) : CSGLProof S
  /-- Right implication rule $\to\mathsf{R}$ with consequent context $\Delta$. -/
  | impR {S S₁ : TreeSequent Atm Lab} (Δ : Finset (Lab × Formula Atm))
      (x : Lab) (φ ψ : Formula Atm) (hcon : S.con = insertForm x (φ.imp ψ) Δ)
      (hrel₁ : S₁.rel = S.rel) (hant₁ : S₁.ant = insertForm x φ S.ant)
      (hcon₁ : S₁.con = insertForm x ψ Δ) (d₁ : CSGLProof S₁) : CSGLProof S
  /-- Modal left propagation rule $\Box\mathsf{L}$ along $xRy \in \mathcal{T}$. -/
  | boxL {S S₁ : TreeSequent Atm Lab} (x y : Lab) (φ : Formula Atm)
      (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant)
      (hrel₁ : S₁.rel = S.rel) (hant₁ : S₁.ant = insertForm y φ S.ant)
      (hcon₁ : S₁.con = S.con) (d₁ : CSGLProof S₁) : CSGLProof S
  /-- Modal right rule $\Box\mathsf{R}$ introducing a fresh leaf label $y \notin \mathsf{Lab}(S)$
  and diagonal formula $y : \Box \varphi$. -/
  | boxR {S S₁ : TreeSequent Atm Lab} (Δ : Finset (Lab × Formula Atm))
      (x y : Lab) (φ : Formula Atm) (hy : y ∉ S.labels) (hcon : S.con = insertForm x φ.box Δ)
      (hrel₁ : S₁.rel = insertEdge x y S.rel) (hant₁ : S₁.ant = insertForm y φ.box S.ant)
      (hcon₁ : S₁.con = insertForm y φ Δ) (d₁ : CSGLProof S₁) : CSGLProof S

namespace CSGLProof

/-- Every initial tree sequent admits a one-step $\mathsf{CSGL}$ proof. -/
theorem ofIsInitial {S : TreeSequent Atm Lab} (h : S.IsInitial) : Nonempty (CSGLProof S) := by
  rcases h with ⟨x, p, ha, hc⟩ | ⟨x, φ, ha, hc⟩ | ⟨x, ha⟩
  · exact ⟨.id1 x p ha hc⟩
  · exact ⟨.id2 x φ ha hc⟩
  · exact ⟨.botL x ha⟩

/-- Cumulative $\to\mathsf{L}$ constructor retaining $x : \varphi \to \psi$ in both premises. -/
noncomputable def impL_cum {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
    (h : (x, φ.imp ψ) ∈ S.ant)
    (d₁ : CSGLProof (S.insertAnt x (S.mem_labels_of_mem_ant h) ψ))
    (d₂ : CSGLProof (S.insertCon x (S.mem_labels_of_mem_ant h) φ)) : CSGLProof S :=
  .impL (S := S) (S₁ := S.insertAnt x (S.mem_labels_of_mem_ant h) ψ)
    (S₂ := S.insertCon x (S.mem_labels_of_mem_ant h) φ)
    S.ant x φ ψ rfl rfl (insertForm_eq_self_of_mem h).symm rfl rfl rfl rfl d₁ d₂

/-- Cumulative $\to\mathsf{R}$ constructor retaining $x : \varphi \to \psi$ in the premise. -/
noncomputable def impR_cum {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
    (h : (x, φ.imp ψ) ∈ S.con)
    (d₁ : CSGLProof ((S.insertAnt x (S.mem_labels_of_mem_con h) φ).insertCon x
      (by rw [S.labels_insertAnt]; exact S.mem_labels_of_mem_con h) ψ)) : CSGLProof S :=
  .impR (S := S)
    (S₁ := (S.insertAnt x (S.mem_labels_of_mem_con h) φ).insertCon x
      (by rw [S.labels_insertAnt]; exact S.mem_labels_of_mem_con h) ψ)
    S.con x φ ψ (insertForm_eq_self_of_mem h).symm rfl rfl rfl d₁

/-- Cumulative $\mathsf{4L}$ constructor expressed on `TreeSequent.insertAnt`. -/
noncomputable def fourL_cum {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant)
    (d₁ : CSGLProof (S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ.box)) : CSGLProof S :=
  .fourL (S := S) (S₁ := S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ.box)
    x y φ hxy hbox rfl rfl rfl d₁

/-- Cumulative $\Box\mathsf{L}$ constructor expressed on `TreeSequent.insertAnt`. -/
noncomputable def boxL_cum {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant)
    (d₁ : CSGLProof (S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ)) : CSGLProof S :=
  .boxL (S := S) (S₁ := S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ)
    x y φ hxy hbox rfl rfl rfl d₁

/-- Cumulative $\Box\mathsf{R}$ constructor retaining $x : \Box \varphi$ in the consequent while
extending $S$ by a fresh leaf $y$. -/
noncomputable def boxR_cum {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (h : (x, φ.box) ∈ S.con) (hy : y ∉ S.labels)
    (d₁ : CSGLProof (((S.extendLeaf x y (S.mem_labels_of_mem_con h) hy).insertAnt y
      ((S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
      φ.box).insertCon y
      (by
        rw [TreeSequent.labels_insertAnt]
        exact (S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
      φ)) : CSGLProof S :=
  .boxR (S := S)
    (S₁ := ((S.extendLeaf x y (S.mem_labels_of_mem_con h) hy).insertAnt y
      ((S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
      φ.box).insertCon y
      (by
        rw [TreeSequent.labels_insertAnt]
        exact (S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
      φ)
    S.con x y φ hy (insertForm_eq_self_of_mem h).symm rfl rfl rfl d₁

lemma impL_cum_def {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
    (h : (x, φ.imp ψ) ∈ S.ant)
    (d₁ : CSGLProof (S.insertAnt x (S.mem_labels_of_mem_ant h) ψ))
    (d₂ : CSGLProof (S.insertCon x (S.mem_labels_of_mem_ant h) φ)) :
    impL_cum h d₁ d₂ = .impL (S := S) (S₁ := S.insertAnt x (S.mem_labels_of_mem_ant h) ψ)
      (S₂ := S.insertCon x (S.mem_labels_of_mem_ant h) φ)
      S.ant x φ ψ rfl rfl (insertForm_eq_self_of_mem h).symm rfl rfl rfl rfl d₁ d₂ := rfl

lemma impR_cum_def {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
    (h : (x, φ.imp ψ) ∈ S.con)
    (d₁ : CSGLProof ((S.insertAnt x (S.mem_labels_of_mem_con h) φ).insertCon x
      (by rw [S.labels_insertAnt]; exact S.mem_labels_of_mem_con h) ψ)) :
    impR_cum h d₁ = .impR (S := S)
      (S₁ := (S.insertAnt x (S.mem_labels_of_mem_con h) φ).insertCon x
        (by rw [S.labels_insertAnt]; exact S.mem_labels_of_mem_con h) ψ)
      S.con x φ ψ (insertForm_eq_self_of_mem h).symm rfl rfl rfl d₁ := rfl

lemma fourL_cum_def {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant)
    (d₁ : CSGLProof (S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ.box)) :
    fourL_cum hxy hbox d₁ =
      .fourL (S := S) (S₁ := S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ.box)
        x y φ hxy hbox rfl rfl rfl d₁ := rfl

lemma boxL_cum_def {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant)
    (d₁ : CSGLProof (S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ)) :
    boxL_cum hxy hbox d₁ =
      .boxL (S := S) (S₁ := S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ)
        x y φ hxy hbox rfl rfl rfl d₁ := rfl

lemma boxR_cum_def {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (h : (x, φ.box) ∈ S.con) (hy : y ∉ S.labels)
    (d₁ : CSGLProof (((S.extendLeaf x y (S.mem_labels_of_mem_con h) hy).insertAnt y
      ((S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
      φ.box).insertCon y
      (by
        rw [TreeSequent.labels_insertAnt]
        exact (S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
      φ)) :
    boxR_cum h hy d₁ = .boxR (S := S)
      (S₁ := ((S.extendLeaf x y (S.mem_labels_of_mem_con h) hy).insertAnt y
        ((S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
        φ.box).insertCon y
        (by
          rw [TreeSequent.labels_insertAnt]
          exact (S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
        φ)
      S.con x y φ hy (insertForm_eq_self_of_mem h).symm rfl rfl rfl d₁ := rfl

end CSGLProof

/-- Single-step inference relation of $\mathsf{CSGL}$ relating a conclusion tree sequent to its
ordered list of premise tree sequents. -/
inductive CSGLRuleStep : TreeSequent Atm Lab → List (TreeSequent Atm Lab) → Prop
  | id1 {S : TreeSequent Atm Lab} (x : Lab) (p : Atm)
      (ha : (x, .var p) ∈ S.ant) (hc : (x, .var p) ∈ S.con) : CSGLRuleStep S []
  | id2 {S : TreeSequent Atm Lab} (x : Lab) (φ : Formula Atm)
      (ha : (x, φ.box) ∈ S.ant) (hc : (x, φ.box) ∈ S.con) : CSGLRuleStep S []
  | botL {S : TreeSequent Atm Lab} (x : Lab) (ha : (x, .bot) ∈ S.ant) : CSGLRuleStep S []
  | impL {S S₁ S₂ : TreeSequent Atm Lab} (Γ : Finset (Lab × Formula Atm))
      (x : Lab) (φ ψ : Formula Atm) (hrel₁ : S₁.rel = S.rel) (hrel₂ : S₂.rel = S.rel)
      (hant : S.ant = insertForm x (φ.imp ψ) Γ)
      (hant₁ : S₁.ant = insertForm x ψ Γ) (hcon₁ : S₁.con = S.con)
      (hant₂ : S₂.ant = Γ) (hcon₂ : S₂.con = insertForm x φ S.con) :
      CSGLRuleStep S [S₁, S₂]
  | fourL {S S₁ : TreeSequent Atm Lab} (x y : Lab) (φ : Formula Atm)
      (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant)
      (hrel₁ : S₁.rel = S.rel) (hant₁ : S₁.ant = insertForm y φ.box S.ant)
      (hcon₁ : S₁.con = S.con) : CSGLRuleStep S [S₁]
  | impR {S S₁ : TreeSequent Atm Lab} (Δ : Finset (Lab × Formula Atm))
      (x : Lab) (φ ψ : Formula Atm) (hcon : S.con = insertForm x (φ.imp ψ) Δ)
      (hrel₁ : S₁.rel = S.rel) (hant₁ : S₁.ant = insertForm x φ S.ant)
      (hcon₁ : S₁.con = insertForm x ψ Δ) : CSGLRuleStep S [S₁]
  | boxL {S S₁ : TreeSequent Atm Lab} (x y : Lab) (φ : Formula Atm)
      (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant)
      (hrel₁ : S₁.rel = S.rel) (hant₁ : S₁.ant = insertForm y φ S.ant)
      (hcon₁ : S₁.con = S.con) : CSGLRuleStep S [S₁]
  | boxR {S S₁ : TreeSequent Atm Lab} (Δ : Finset (Lab × Formula Atm))
      (x y : Lab) (φ : Formula Atm) (hy : y ∉ S.labels) (hcon : S.con = insertForm x φ.box Δ)
      (hrel₁ : S₁.rel = insertEdge x y S.rel) (hant₁ : S₁.ant = insertForm y φ.box S.ant)
      (hcon₁ : S₁.con = insertForm y φ Δ) : CSGLRuleStep S [S₁]

@[simp, grind =] theorem csglRuleStep_nil_iff {S : TreeSequent Atm Lab} :
    CSGLRuleStep S [] ↔ S.IsInitial := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h with
    | id1 x p ha hc => exact Or.inl ⟨x, p, ha, hc⟩
    | id2 x φ ha hc => exact Or.inr (Or.inl ⟨x, φ, ha, hc⟩)
    | botL x ha => exact Or.inr (Or.inr ⟨x, ha⟩)
  · rcases h with ⟨x, p, ha, hc⟩ | ⟨x, φ, ha, hc⟩ | ⟨x, ha⟩
    · exact .id1 x p ha hc
    · exact .id2 x φ ha hc
    · exact .botL x ha

/-- Potentially infinite $\mathsf{CSGL}$ derivation tree rooted at $S$, represented as a
prefix-closed binary-address tree in which every internal node is justified by a $\mathsf{CSGL}$
rule step with its children as premises. -/
structure CSGLDeriv (S : TreeSequent Atm Lab) : Type (max u v) where
  /-- Prefix-closed set of node addresses (`false` for sole/left child, `true` for right child). -/
  nodes : Set (List Bool)
  /-- The root address `[]` belongs to the derivation tree. -/
  root_mem : [] ∈ nodes
  /-- Prefix closure under parent steps. -/
  prefix_closed : ∀ {p : List Bool} {b : Bool}, p ++ [b] ∈ nodes → p ∈ nodes
  /-- Tree sequent labeling each node of the derivation. -/
  seq : ∀ p : List Bool, p ∈ nodes → TreeSequent Atm Lab
  /-- The root node is labeled by the conclusion $S$. -/
  seq_root : seq [] root_mem = S
  /-- Every node possessing at least one child is justified by a unary or binary $\mathsf{CSGL}$
  rule step. -/
  step_of_child : ∀ (p : List Bool) (hp : p ∈ nodes), (∃ b : Bool, p ++ [b] ∈ nodes) →
    (∃ h₀ : p ++ [false] ∈ nodes,
      p ++ [true] ∉ nodes ∧ CSGLRuleStep (seq p hp) [seq (p ++ [false]) h₀]) ∨
    (∃ (h₀ : p ++ [false] ∈ nodes) (h₁ : p ++ [true] ∈ nodes),
      CSGLRuleStep (seq p hp) [seq (p ++ [false]) h₀, seq (p ++ [true]) h₁])

namespace CSGLDeriv

/-- Leaf node predicate in a `CSGLDeriv`: a node in `D.nodes` with no children in `D.nodes`. -/
def IsLeafNode {S : TreeSequent Atm Lab} (D : CSGLDeriv S) (p : List Bool) : Prop :=
  p ∈ D.nodes ∧ ∀ b : Bool, p ++ [b] ∉ D.nodes
lemma isLeafNode_def {S : TreeSequent Atm Lab} (D : CSGLDeriv S) (p : List Bool) :
    D.IsLeafNode p = (p ∈ D.nodes ∧ ∀ b : Bool, p ++ [b] ∉ D.nodes) := rfl
@[simp, grind =] theorem isLeafNode_iff {S : TreeSequent Atm Lab} {D : CSGLDeriv S}
    {p : List Bool} : D.IsLeafNode p ↔ p ∈ D.nodes ∧ ∀ b : Bool, p ++ [b] ∉ D.nodes := Iff.rfl

/-- Every finite $\mathsf{CSGL}$ derivation whose leaves are initial sequents yields a
$\mathsf{CSGL}$ proof of its root sequent. -/
theorem nonempty_csglProof_of_finite_initial {S : TreeSequent Atm Lab} (D : CSGLDeriv S)
    (hfin : D.nodes.Finite)
    (hinit : ∀ (p : List Bool) (hp : p ∈ D.nodes),
      (∀ b : Bool, p ++ [b] ∉ D.nodes) → (D.seq p hp).IsInitial) :
    Nonempty (CSGLProof S) := by
  classical
  let N : Finset (List Bool) := hfin.toFinset
  let M : ℕ := N.sup List.length + 1
  have hwf : WellFounded (fun q p : {p : List Bool // p ∈ D.nodes} ↦
      ∃ b : Bool, q.1 = p.1 ++ [b]) := by
    refine Subrelation.wf (r := InvImage (· < ·) (fun x : {p // p ∈ D.nodes} ↦ M - x.1.length))
      (fun {q p} ⟨b, hqb⟩ ↦ ?_) (measure (fun x : {p // p ∈ D.nodes} ↦ M - x.1.length)).wf
    have hq_le : q.1.length ≤ N.sup List.length :=
      Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr q.2)
    have hlen : q.1.length = p.1.length + 1 := by simp [hqb]
    change M - q.1.length < M - p.1.length
    dsimp only [M] at *; omega
  have hrec : ∀ x : {p : List Bool // p ∈ D.nodes}, Nonempty (CSGLProof (D.seq x.1 x.2)) :=
    hwf.fix fun ⟨p, hp⟩ ih ↦ by
      by_cases hch : ∃ b : Bool, p ++ [b] ∈ D.nodes
      · rcases D.step_of_child p hp hch with ⟨h₀, _, hstep⟩ | ⟨h₀, h₁, hstep⟩
        · obtain ⟨d₀⟩ := ih ⟨p ++ [false], h₀⟩ ⟨false, rfl⟩
          cases hstep with
          | fourL x y φ hxy hbox hr₁ ha₁ hc₁ => exact ⟨.fourL x y φ hxy hbox hr₁ ha₁ hc₁ d₀⟩
          | impR Δ x φ ψ hcon hr₁ ha₁ hc₁ => exact ⟨.impR Δ x φ ψ hcon hr₁ ha₁ hc₁ d₀⟩
          | boxL x y φ hxy hbox hr₁ ha₁ hc₁ => exact ⟨.boxL x y φ hxy hbox hr₁ ha₁ hc₁ d₀⟩
          | boxR Δ x y φ hy hcon hr₁ ha₁ hc₁ => exact ⟨.boxR Δ x y φ hy hcon hr₁ ha₁ hc₁ d₀⟩
        · obtain ⟨d₀⟩ := ih ⟨p ++ [false], h₀⟩ ⟨false, rfl⟩
          obtain ⟨d₁⟩ := ih ⟨p ++ [true], h₁⟩ ⟨true, rfl⟩
          cases hstep with
          | impL Γ x φ ψ hr₁ hr₂ ha ha₁ hc₁ ha₂ hc₂ =>
              exact ⟨.impL Γ x φ ψ hr₁ hr₂ ha ha₁ hc₁ ha₂ hc₂ d₀ d₁⟩
      · push Not at hch; exact CSGLProof.ofIsInitial (hinit p hp hch)
  simpa [D.seq_root] using hrec ⟨[], D.root_mem⟩

end CSGLDeriv

namespace CSGLProof

/-- Address membership predicate for the derivation tree underlying a finite `CSGLProof`. -/
def MemDerivNodes : {S : TreeSequent Atm Lab} → CSGLProof S → List Bool → Prop
  | _, _, [] => True
  | _, .id1 .., _ :: _ | _, .id2 .., _ :: _ | _, .botL .., _ :: _ => False
  | _, .impL _ _ _ _ _ _ _ _ _ _ _ d₁ _, false :: q => d₁.MemDerivNodes q
  | _, .impL _ _ _ _ _ _ _ _ _ _ _ _ d₂, true :: q => d₂.MemDerivNodes q
  | _, .fourL _ _ _ _ _ _ _ _ d₁, false :: q
  | _, .impR _ _ _ _ _ _ _ _ d₁, false :: q
  | _, .boxL _ _ _ _ _ _ _ _ d₁, false :: q
  | _, .boxR _ _ _ _ _ _ _ _ _ d₁, false :: q => d₁.MemDerivNodes q
  | _, .fourL .., true :: _ | _, .impR .., true :: _
  | _, .boxL .., true :: _ | _, .boxR .., true :: _ => False

theorem memDerivNodes_prefix {S : TreeSequent Atm Lab} (d : CSGLProof S) :
    ∀ {p : List Bool} {b : Bool}, d.MemDerivNodes (p ++ [b]) → d.MemDerivNodes p := by
  induction d with
  | id1 | id2 | botL => intro p _ h; cases p <;> exact False.elim h
  | impL _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      intro p _ h; cases p with
      | nil => trivial
      | cons c _ => cases c; exacts [ih₁ h, ih₂ h]
  | fourL _ _ _ _ _ _ _ _ _ ih₁ | impR _ _ _ _ _ _ _ _ _ ih₁
  | boxL _ _ _ _ _ _ _ _ _ ih₁ | boxR _ _ _ _ _ _ _ _ _ _ ih₁ =>
      intro p _ h; cases p with
      | nil => trivial
      | cons c _ => cases c; exacts [ih₁ h, False.elim h]

/-- Node sequent lookup for the derivation tree underlying a finite `CSGLProof`. -/
def derivNodeSeq : {S : TreeSequent Atm Lab} → (d : CSGLProof S) →
    (p : List Bool) → d.MemDerivNodes p → TreeSequent Atm Lab
  | S, _, [], _ => S
  | _, .id1 .., _ :: _, h | _, .id2 .., _ :: _, h | _, .botL .., _ :: _, h => False.elim h
  | _, .impL _ _ _ _ _ _ _ _ _ _ _ d₁ _, false :: q, h => d₁.derivNodeSeq q h
  | _, .impL _ _ _ _ _ _ _ _ _ _ _ _ d₂, true :: q, h => d₂.derivNodeSeq q h
  | _, .fourL _ _ _ _ _ _ _ _ d₁, false :: q, h
  | _, .impR _ _ _ _ _ _ _ _ d₁, false :: q, h
  | _, .boxL _ _ _ _ _ _ _ _ d₁, false :: q, h
  | _, .boxR _ _ _ _ _ _ _ _ _ d₁, false :: q, h => d₁.derivNodeSeq q h
  | _, .fourL .., true :: _, h | _, .impR .., true :: _, h
  | _, .boxL .., true :: _, h | _, .boxR .., true :: _, h => False.elim h

@[simp] theorem memDerivNodes_nil {S : TreeSequent Atm Lab} (d : CSGLProof S) :
    d.MemDerivNodes [] := by cases d <;> trivial

@[simp] theorem derivNodeSeq_nil {S : TreeSequent Atm Lab} (d : CSGLProof S)
    (h : d.MemDerivNodes [] := d.memDerivNodes_nil) : d.derivNodeSeq [] h = S := by
  cases d <;> rfl

/-- Embeds a finite $\mathsf{CSGL}$ proof tree into a `CSGLDeriv`. -/
def toDeriv {S : TreeSequent Atm Lab} (d : CSGLProof S) : CSGLDeriv S where
  nodes := {p : List Bool | d.MemDerivNodes p}
  root_mem := d.memDerivNodes_nil
  prefix_closed h := d.memDerivNodes_prefix h
  seq p hp := d.derivNodeSeq p hp
  seq_root := d.derivNodeSeq_nil
  step_of_child := by
    induction d with
    | id1 | id2 | botL =>
        intro p hp ⟨_, hb⟩; cases p with
        | nil => exact False.elim hb
        | cons _ _ => exact False.elim hp
    | @impL S S₁ S₂ Γ x φ ψ hr₁ hr₂ ha ha₁ hc₁ ha₂ hc₂ d₁ d₂ ih₁ ih₂ =>
        intro p hp hch; cases p with
        | nil =>
            refine Or.inr ⟨d₁.memDerivNodes_nil, d₂.memDerivNodes_nil, ?_⟩
            simpa [derivNodeSeq, derivNodeSeq_nil] using
              CSGLRuleStep.impL Γ x φ ψ hr₁ hr₂ ha ha₁ hc₁ ha₂ hc₂
        | cons c q =>
            cases c
            · exact ih₁ q hp hch
            · exact ih₂ q hp hch
    | @fourL S S₁ x y φ hxy hbox hr₁ ha₁ hc₁ d₁ ih₁ =>
        intro p hp hch; cases p with
        | nil =>
            refine Or.inl ⟨d₁.memDerivNodes_nil, id, ?_⟩
            simpa [derivNodeSeq, derivNodeSeq_nil] using
              CSGLRuleStep.fourL x y φ hxy hbox hr₁ ha₁ hc₁
        | cons c q =>
            cases c
            · exact ih₁ q hp hch
            · exact False.elim hp
    | @impR S S₁ Δ x φ ψ hcon hr₁ ha₁ hc₁ d₁ ih₁ =>
        intro p hp hch; cases p with
        | nil =>
            refine Or.inl ⟨d₁.memDerivNodes_nil, id, ?_⟩
            simpa [derivNodeSeq, derivNodeSeq_nil] using
              CSGLRuleStep.impR Δ x φ ψ hcon hr₁ ha₁ hc₁
        | cons c q =>
            cases c
            · exact ih₁ q hp hch
            · exact False.elim hp
    | @boxL S S₁ x y φ hxy hbox hr₁ ha₁ hc₁ d₁ ih₁ =>
        intro p hp hch; cases p with
        | nil =>
            refine Or.inl ⟨d₁.memDerivNodes_nil, id, ?_⟩
            simpa [derivNodeSeq, derivNodeSeq_nil] using
              CSGLRuleStep.boxL x y φ hxy hbox hr₁ ha₁ hc₁
        | cons c q =>
            cases c
            · exact ih₁ q hp hch
            · exact False.elim hp
    | @boxR S S₁ Δ x y φ hy hcon hr₁ ha₁ hc₁ d₁ ih₁ =>
        intro p hp hch; cases p with
        | nil =>
            refine Or.inl ⟨d₁.memDerivNodes_nil, id, ?_⟩
            simpa [derivNodeSeq, derivNodeSeq_nil] using
              CSGLRuleStep.boxR Δ x y φ hy hcon hr₁ ha₁ hc₁
        | cons c q =>
            cases c
            · exact ih₁ q hp hch
            · exact False.elim hp

private lemma mem_toDeriv_nodes_iff {S : TreeSequent Atm Lab} (d : CSGLProof S)
    {p : List Bool} : p ∈ d.toDeriv.nodes ↔ d.MemDerivNodes p := Iff.rfl

/-- The node set of `d.toDeriv` is finite. -/
theorem toDeriv_nodes_finite {S : TreeSequent Atm Lab} (d : CSGLProof S) :
    d.toDeriv.nodes.Finite := by
  induction d with
  | id1 | id2 | botL =>
      refine Set.Finite.subset (Set.finite_singleton []) fun p hp ↦ ?_
      rw [mem_toDeriv_nodes_iff] at hp
      cases p with | nil => exact Set.mem_singleton [] | cons _ _ => exact False.elim hp
  | impL _ _ _ _ _ _ _ _ _ _ _ d₁ d₂ ih₁ ih₂ =>
      refine Set.Finite.subset
        ((Set.finite_singleton []).union ((ih₁.image (false :: ·)).union (ih₂.image (true :: ·))))
        fun p hp ↦ ?_
      rw [mem_toDeriv_nodes_iff] at hp
      cases p with
      | nil => exact Or.inl (Set.mem_singleton [])
      | cons c q =>
          cases c
          · exact Or.inr (Or.inl ⟨q, (mem_toDeriv_nodes_iff d₁).mpr hp, rfl⟩)
          · exact Or.inr (Or.inr ⟨q, (mem_toDeriv_nodes_iff d₂).mpr hp, rfl⟩)
  | fourL _ _ _ _ _ _ _ _ d₁ ih₁ | impR _ _ _ _ _ _ _ _ d₁ ih₁
  | boxL _ _ _ _ _ _ _ _ d₁ ih₁ | boxR _ _ _ _ _ _ _ _ _ d₁ ih₁ =>
      refine Set.Finite.subset ((Set.finite_singleton []).union (ih₁.image (false :: ·)))
        fun p hp ↦ ?_
      rw [mem_toDeriv_nodes_iff] at hp
      cases p with
      | nil => exact Or.inl (Set.mem_singleton [])
      | cons c q =>
          cases c
          · exact Or.inr ⟨q, (mem_toDeriv_nodes_iff d₁).mpr hp, rfl⟩
          · exact False.elim hp

/-- Every leaf of `d.toDeriv` is labeled by an initial sequent. -/
theorem toDeriv_leaf_isInitial {S : TreeSequent Atm Lab} (d : CSGLProof S) :
    ∀ (p : List Bool) (hp : p ∈ d.toDeriv.nodes),
      (∀ b : Bool, p ++ [b] ∉ d.toDeriv.nodes) → (d.toDeriv.seq p hp).IsInitial := by
  induction d with
  | id1 x p₀ ha hc =>
      intro p hp _; cases p with
      | nil => simpa [toDeriv, derivNodeSeq] using Or.inl ⟨x, p₀, ha, hc⟩
      | cons _ _ => simp [mem_toDeriv_nodes_iff, MemDerivNodes] at hp
  | id2 x φ ha hc =>
      intro p hp _; cases p with
      | nil => simpa [toDeriv, derivNodeSeq] using Or.inr (Or.inl ⟨x, φ, ha, hc⟩)
      | cons _ _ => simp [mem_toDeriv_nodes_iff, MemDerivNodes] at hp
  | botL x ha =>
      intro p hp _; cases p with
      | nil => simpa [toDeriv, derivNodeSeq] using Or.inr (Or.inr ⟨x, ha⟩)
      | cons _ _ => simp [mem_toDeriv_nodes_iff, MemDerivNodes] at hp
  | impL _ _ _ _ _ _ _ _ _ _ _ d₁ d₂ ih₁ ih₂ =>
      intro p hp hleaf; cases p with
      | nil => exact False.elim (hleaf false ((mem_toDeriv_nodes_iff _).mpr d₁.memDerivNodes_nil))
      | cons c q =>
          cases c
          · exact ih₁ q ((mem_toDeriv_nodes_iff d₁).mpr ((mem_toDeriv_nodes_iff _).mp hp))
              fun b hb ↦ hleaf b ((mem_toDeriv_nodes_iff _).mpr ((mem_toDeriv_nodes_iff d₁).mp hb))
          · exact ih₂ q ((mem_toDeriv_nodes_iff d₂).mpr ((mem_toDeriv_nodes_iff _).mp hp))
              fun b hb ↦ hleaf b ((mem_toDeriv_nodes_iff _).mpr ((mem_toDeriv_nodes_iff d₂).mp hb))
  | fourL _ _ _ _ _ _ _ _ d₁ ih₁ | impR _ _ _ _ _ _ _ _ d₁ ih₁
  | boxL _ _ _ _ _ _ _ _ d₁ ih₁ | boxR _ _ _ _ _ _ _ _ _ d₁ ih₁ =>
      intro p hp hleaf; cases p with
      | nil => exact False.elim (hleaf false ((mem_toDeriv_nodes_iff _).mpr d₁.memDerivNodes_nil))
      | cons c q =>
          cases c
          · exact ih₁ q ((mem_toDeriv_nodes_iff d₁).mpr ((mem_toDeriv_nodes_iff _).mp hp))
              fun b hb ↦ hleaf b ((mem_toDeriv_nodes_iff _).mpr ((mem_toDeriv_nodes_iff d₁).mp hb))
          · simp [mem_toDeriv_nodes_iff, MemDerivNodes] at hp

/-- List of all maximal root-to-leaf branches `[S, ..., S_leaf]` of a finite $\mathsf{CSGL}$
proof. -/
def branches : {S : TreeSequent Atm Lab} → CSGLProof S → List (List (TreeSequent Atm Lab))
  | S, .id1 .. | S, .id2 .. | S, .botL .. => [[S]]
  | S, .impL _ _ _ _ _ _ _ _ _ _ _ d₁ d₂ => (d₁.branches ++ d₂.branches).map (S :: ·)
  | S, .fourL _ _ _ _ _ _ _ _ d₁ | S, .impR _ _ _ _ _ _ _ _ d₁
  | S, .boxL _ _ _ _ _ _ _ _ d₁ | S, .boxR _ _ _ _ _ _ _ _ _ d₁ => d₁.branches.map (S :: ·)

lemma branches_def {S : TreeSequent Atm Lab} (d : CSGLProof S) :
    d.branches = match d with
      | .id1 .. | .id2 .. | .botL .. => [[S]]
      | .impL _ _ _ _ _ _ _ _ _ _ _ d₁ d₂ => (d₁.branches ++ d₂.branches).map (S :: ·)
      | .fourL _ _ _ _ _ _ _ _ d₁ | .impR _ _ _ _ _ _ _ _ d₁
      | .boxL _ _ _ _ _ _ _ _ d₁ | .boxR _ _ _ _ _ _ _ _ _ d₁ => d₁.branches.map (S :: ·) := by
  cases d <;> rfl

/-- Height of a $\mathsf{CSGL}$ proof, defined as the maximal length of a branch in the proof. -/
@[simp, grind =] def height : {S : TreeSequent Atm Lab} → CSGLProof S → ℕ
  | _, .id1 .. | _, .id2 .. | _, .botL .. => 1
  | _, .impL _ _ _ _ _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, .fourL _ _ _ _ _ _ _ _ d₁ | _, .impR _ _ _ _ _ _ _ _ d₁
  | _, .boxL _ _ _ _ _ _ _ _ d₁ | _, .boxR _ _ _ _ _ _ _ _ _ d₁ => d₁.height + 1

lemma height_def {S : TreeSequent Atm Lab} (d : CSGLProof S) :
    d.height = match d with
      | .id1 .. | .id2 .. | .botL .. => 1
      | .impL _ _ _ _ _ _ _ _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
      | .fourL _ _ _ _ _ _ _ _ d₁ | .impR _ _ _ _ _ _ _ _ d₁
      | .boxL _ _ _ _ _ _ _ _ d₁ | .boxR _ _ _ _ _ _ _ _ _ d₁ => d₁.height + 1 := by
  cases d <;> rfl

@[simp] theorem height_id1 {S : TreeSequent Atm Lab} (x : Lab) (p : Atm)
    (ha : (x, Formula.var p) ∈ S.ant) (hc : (x, Formula.var p) ∈ S.con) :
    (CSGLProof.id1 x p ha hc).height = 1 := rfl
@[simp] theorem height_id2 {S : TreeSequent Atm Lab} (x : Lab) (φ : Formula Atm)
    (ha : (x, φ.box) ∈ S.ant) (hc : (x, φ.box) ∈ S.con) :
    (CSGLProof.id2 x φ ha hc).height = 1 := rfl
@[simp] theorem height_botL {S : TreeSequent Atm Lab} (x : Lab) (ha : (x, Formula.bot) ∈ S.ant) :
    (CSGLProof.botL x ha).height = 1 := rfl
@[simp] theorem height_impL {S S₁ S₂ : TreeSequent Atm Lab} (Γ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (hr₁ : S₁.rel = S.rel) (hr₂ : S₂.rel = S.rel)
    (ha : S.ant = insertForm x (φ.imp ψ) Γ) (ha₁ : S₁.ant = insertForm x ψ Γ) (hc₁ : S₁.con = S.con)
    (ha₂ : S₂.ant = Γ) (hc₂ : S₂.con = insertForm x φ S.con)
    (d₁ : CSGLProof S₁) (d₂ : CSGLProof S₂) :
    (CSGLProof.impL Γ x φ ψ hr₁ hr₂ ha ha₁ hc₁ ha₂ hc₂ d₁ d₂).height =
      max d₁.height d₂.height + 1 := rfl
@[simp] theorem height_fourL {S S₁ : TreeSequent Atm Lab} (x y : Lab) (φ : Formula Atm)
    (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant) (hr₁ : S₁.rel = S.rel)
    (ha₁ : S₁.ant = insertForm y φ.box S.ant) (hc₁ : S₁.con = S.con) (d₁ : CSGLProof S₁) :
    (CSGLProof.fourL x y φ hxy hbox hr₁ ha₁ hc₁ d₁).height = d₁.height + 1 := rfl
@[simp] theorem height_impR {S S₁ : TreeSequent Atm Lab} (Δ : Finset (Lab × Formula Atm))
    (x : Lab) (φ ψ : Formula Atm) (hcon : S.con = insertForm x (φ.imp ψ) Δ)
    (hr₁ : S₁.rel = S.rel) (ha₁ : S₁.ant = insertForm x φ S.ant) (hc₁ : S₁.con = insertForm x ψ Δ)
    (d₁ : CSGLProof S₁) :
    (CSGLProof.impR Δ x φ ψ hcon hr₁ ha₁ hc₁ d₁).height = d₁.height + 1 := rfl
@[simp] theorem height_boxL {S S₁ : TreeSequent Atm Lab} (x y : Lab) (φ : Formula Atm)
    (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant) (hr₁ : S₁.rel = S.rel)
    (ha₁ : S₁.ant = insertForm y φ S.ant) (hc₁ : S₁.con = S.con) (d₁ : CSGLProof S₁) :
    (CSGLProof.boxL x y φ hxy hbox hr₁ ha₁ hc₁ d₁).height = d₁.height + 1 := rfl
@[simp] theorem height_boxR {S S₁ : TreeSequent Atm Lab} (Δ : Finset (Lab × Formula Atm))
    (x y : Lab) (φ : Formula Atm) (hy : y ∉ S.labels) (hcon : S.con = insertForm x φ.box Δ)
    (hr₁ : S₁.rel = insertEdge x y S.rel) (ha₁ : S₁.ant = insertForm y φ.box S.ant)
    (hc₁ : S₁.con = insertForm y φ Δ) (d₁ : CSGLProof S₁) :
    (CSGLProof.boxR Δ x y φ hy hcon hr₁ ha₁ hc₁ d₁).height = d₁.height + 1 := rfl

@[simp] theorem height_impL_cum {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
    (h : (x, φ.imp ψ) ∈ S.ant)
    (d₁ : CSGLProof (S.insertAnt x (S.mem_labels_of_mem_ant h) ψ))
    (d₂ : CSGLProof (S.insertCon x (S.mem_labels_of_mem_ant h) φ)) :
    (impL_cum h d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

@[simp] theorem height_impR_cum {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
    (h : (x, φ.imp ψ) ∈ S.con)
    (d₁ : CSGLProof ((S.insertAnt x (S.mem_labels_of_mem_con h) φ).insertCon x
      (by rw [S.labels_insertAnt]; exact S.mem_labels_of_mem_con h) ψ)) :
    (impR_cum h d₁).height = d₁.height + 1 := rfl

@[simp] theorem height_fourL_cum {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant)
    (d₁ : CSGLProof (S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ.box)) :
    (fourL_cum hxy hbox d₁).height = d₁.height + 1 := rfl

@[simp] theorem height_boxL_cum {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant)
    (d₁ : CSGLProof (S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ)) :
    (boxL_cum hxy hbox d₁).height = d₁.height + 1 := rfl

@[simp] theorem height_boxR_cum {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (h : (x, φ.box) ∈ S.con) (hy : y ∉ S.labels)
    (d₁ : CSGLProof (((S.extendLeaf x y (S.mem_labels_of_mem_con h) hy).insertAnt y
      ((S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
      φ.box).insertCon y
      (by
        rw [TreeSequent.labels_insertAnt]
        exact (S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
      φ)) :
    (boxR_cum h hy d₁).height = d₁.height + 1 := rfl

theorem height_pos {S : TreeSequent Atm Lab} (d : CSGLProof S) : 0 < d.height := by
  cases d <;> simp [height]

theorem branches_ne_nil {S : TreeSequent Atm Lab} (d : CSGLProof S) : d.branches ≠ [] := by
  induction d with
  | id1 | id2 | botL => simp [branches]
  | impL _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ _ => simp [branches, ih₁]
  | fourL _ _ _ _ _ _ _ _ _ ih₁ | impR _ _ _ _ _ _ _ _ _ ih₁
  | boxL _ _ _ _ _ _ _ _ _ ih₁ | boxR _ _ _ _ _ _ _ _ _ _ ih₁ => simp [branches, ih₁]

theorem length_le_height_of_mem_branches {S : TreeSequent Atm Lab} (d : CSGLProof S)
    {b : List (TreeSequent Atm Lab)} (hb : b ∈ d.branches) : b.length ≤ d.height := by
  induction d generalizing b with
  | id1 | id2 | botL =>
      simp only [branches, List.mem_singleton] at hb; subst hb; simp [height]
  | impL _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      simp only [branches, List.mem_map, List.mem_append] at hb
      rcases hb with ⟨b', hb' | hb', rfl⟩
      · have := ih₁ hb'; simp only [List.length_cons, height]; omega
      · have := ih₂ hb'; simp only [List.length_cons, height]; omega
  | fourL _ _ _ _ _ _ _ _ _ ih₁ | impR _ _ _ _ _ _ _ _ _ ih₁
  | boxL _ _ _ _ _ _ _ _ _ ih₁ | boxR _ _ _ _ _ _ _ _ _ _ ih₁ =>
      simp only [branches, List.mem_map] at hb; obtain ⟨b', hb', rfl⟩ := hb
      have := ih₁ hb'; simp only [List.length_cons, height]; omega

theorem exists_mem_branches_length_eq_height {S : TreeSequent Atm Lab} (d : CSGLProof S) :
    ∃ b ∈ d.branches, b.length = d.height := by
  induction d with
  | @id1 S₀ _ _ _ _ => exact ⟨[S₀], by simp [branches], by simp [height]⟩
  | @id2 S₀ _ _ _ _ => exact ⟨[S₀], by simp [branches], by simp [height]⟩
  | @botL S₀ _ _ => exact ⟨[S₀], by simp [branches], by simp [height]⟩
  | impL _ _ _ _ _ _ _ _ _ _ _ d₁ d₂ ih₁ ih₂ =>
      obtain ⟨b₁, hb₁, hlen₁⟩ := ih₁; obtain ⟨b₂, hb₂, hlen₂⟩ := ih₂
      by_cases hle : d₁.height ≤ d₂.height
      · exact ⟨_ :: b₂, List.mem_map.mpr ⟨b₂, List.mem_append_right _ hb₂, rfl⟩,
          by simp [height, hlen₂, Nat.max_eq_right hle]⟩
      · exact ⟨_ :: b₁, List.mem_map.mpr ⟨b₁, List.mem_append_left _ hb₁, rfl⟩,
          by simp [height, hlen₁, Nat.max_eq_left (Nat.le_of_not_le hle)]⟩
  | fourL _ _ _ _ _ _ _ _ _ ih₁ | impR _ _ _ _ _ _ _ _ _ ih₁
  | boxL _ _ _ _ _ _ _ _ _ ih₁ | boxR _ _ _ _ _ _ _ _ _ _ ih₁ =>
      obtain ⟨b₁, hb₁, hlen₁⟩ := ih₁
      exact ⟨_ :: b₁, List.mem_map.mpr ⟨b₁, hb₁, rfl⟩, by simp [height, hlen₁]⟩

/-- Proof height coincides with the maximum `List.length` across `d.branches`. -/
theorem foldr_max_length_branches_eq_height {S : TreeSequent Atm Lab} (d : CSGLProof S) :
    (d.branches.map List.length).foldr max 0 = d.height := by
  have hle : ∀ l : List ℕ, (∀ n ∈ l, n ≤ d.height) → l.foldr max 0 ≤ d.height := by
    intro l hl; induction l with
    | nil => exact Nat.zero_le _
    | cons a s ih =>
        exact max_le (hl a List.mem_cons_self) (ih fun n hn ↦ hl n (List.mem_cons_of_mem _ hn))
  have hge : ∀ l : List ℕ, ∀ n ∈ l, n ≤ l.foldr max 0 := by
    intro l n hn; induction l with
    | nil => simp at hn
    | cons a s ih =>
        exact (List.mem_cons.mp hn).elim (fun h ↦ h ▸ le_max_left _ _)
          fun hns ↦ le_trans (ih hns) (le_max_right _ _)
  refine le_antisymm (hle _ fun n hn ↦ ?_) ?_
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn; exact d.length_le_height_of_mem_branches hb
  · obtain ⟨b, hb, hlen⟩ := d.exists_mem_branches_length_eq_height
    exact hlen ▸ hge _ b.length (List.mem_map.mpr ⟨b, hb, rfl⟩)

/-- Relabels every sequent and rule parameter in a $\mathsf{CSGL}$ proof along a label bijection
$\sigma : \mathsf{Lab} \simeq \mathsf{Lab}'$. -/
def mapLabels {S : TreeSequent Atm Lab} (d : CSGLProof S) (σ : Lab ≃ Lab') :
    CSGLProof (S.mapLabels σ) :=
  match d with
  | .id1 x p ha hc => .id1 (σ x) p (by simpa using ha) (by simpa using hc)
  | .id2 x φ ha hc => .id2 (σ x) φ (by simpa using ha) (by simpa using hc)
  | .botL x ha => .botL (σ x) (by simpa using ha)
  | @CSGLProof.impL _ _ _ S₁ S₂ Γ x φ ψ hr₁ hr₂ ha ha₁ hc₁ ha₂ hc₂ d₁ d₂ =>
      let eF := (Equiv.prodCongr σ (Equiv.refl (Formula Atm))).toEmbedding
      .impL (S := S.mapLabels σ) (S₁ := S₁.mapLabels σ) (S₂ := S₂.mapLabels σ)
        (Γ.map eF) (σ x) φ ψ
        (by rw [S₁.rel_mapLabels, S.rel_mapLabels, hr₁])
        (by rw [S₂.rel_mapLabels, S.rel_mapLabels, hr₂])
        (by rw [S.ant_mapLabels, ha, map_insertForm_equiv])
        (by rw [S₁.ant_mapLabels, ha₁, map_insertForm_equiv])
        (by rw [S₁.con_mapLabels, S.con_mapLabels, hc₁])
        (by rw [S₂.ant_mapLabels, ha₂])
        (by rw [S₂.con_mapLabels, S.con_mapLabels, hc₂, map_insertForm_equiv])
        (d₁.mapLabels σ) (d₂.mapLabels σ)
  | @CSGLProof.fourL _ _ _ S₁ x y φ hxy hbox hr₁ ha₁ hc₁ d₁ =>
      .fourL (S := S.mapLabels σ) (S₁ := S₁.mapLabels σ) (σ x) (σ y) φ
        (by simpa using hxy) (by simpa using hbox)
        (by rw [S₁.rel_mapLabels, S.rel_mapLabels, hr₁])
        (by rw [S₁.ant_mapLabels, S.ant_mapLabels, ha₁, map_insertForm_equiv])
        (by rw [S₁.con_mapLabels, S.con_mapLabels, hc₁])
        (d₁.mapLabels σ)
  | @CSGLProof.impR _ _ _ S₁ Δ x φ ψ hcon hr₁ ha₁ hc₁ d₁ =>
      let eF := (Equiv.prodCongr σ (Equiv.refl (Formula Atm))).toEmbedding
      .impR (S := S.mapLabels σ) (S₁ := S₁.mapLabels σ) (Δ.map eF) (σ x) φ ψ
        (by rw [S.con_mapLabels, hcon, map_insertForm_equiv])
        (by rw [S₁.rel_mapLabels, S.rel_mapLabels, hr₁])
        (by rw [S₁.ant_mapLabels, S.ant_mapLabels, ha₁, map_insertForm_equiv])
        (by rw [S₁.con_mapLabels, hc₁, map_insertForm_equiv])
        (d₁.mapLabels σ)
  | @CSGLProof.boxL _ _ _ S₁ x y φ hxy hbox hr₁ ha₁ hc₁ d₁ =>
      .boxL (S := S.mapLabels σ) (S₁ := S₁.mapLabels σ) (σ x) (σ y) φ
        (by simpa using hxy) (by simpa using hbox)
        (by rw [S₁.rel_mapLabels, S.rel_mapLabels, hr₁])
        (by rw [S₁.ant_mapLabels, S.ant_mapLabels, ha₁, map_insertForm_equiv])
        (by rw [S₁.con_mapLabels, S.con_mapLabels, hc₁])
        (d₁.mapLabels σ)
  | @CSGLProof.boxR _ _ _ S₁ Δ x y φ hy hcon hr₁ ha₁ hc₁ d₁ =>
      let eF := (Equiv.prodCongr σ (Equiv.refl (Formula Atm))).toEmbedding
      .boxR (S := S.mapLabels σ) (S₁ := S₁.mapLabels σ) (Δ.map eF) (σ x) (σ y) φ
        (by rw [S.mem_labels_mapLabels_iff, σ.symm_apply_apply]; exact hy)
        (by rw [S.con_mapLabels, hcon, map_insertForm_equiv])
        (by rw [S₁.rel_mapLabels, S.rel_mapLabels, hr₁, map_insertEdge_equiv])
        (by rw [S₁.ant_mapLabels, S.ant_mapLabels, ha₁, map_insertForm_equiv])
        (by rw [S₁.con_mapLabels, hc₁, map_insertForm_equiv])
        (d₁.mapLabels σ)

@[simp] theorem height_mapLabels {S : TreeSequent Atm Lab} (d : CSGLProof S) (σ : Lab ≃ Lab') :
    (d.mapLabels σ).height = d.height := by
  induction d with
  | id1 | id2 | botL => rfl
  | impL _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ => simp [mapLabels, ih₁, ih₂]
  | fourL _ _ _ _ _ _ _ _ _ ih₁ | impR _ _ _ _ _ _ _ _ _ ih₁
  | boxL _ _ _ _ _ _ _ _ _ ih₁ | boxR _ _ _ _ _ _ _ _ _ _ ih₁ => simp [mapLabels, ih₁]

/-- Line-like predicate on $\mathsf{CSGL}$ proofs: every tree sequent occurring in the proof is a
line sequent. -/
def IsLineLike : {S : TreeSequent Atm Lab} → CSGLProof S → Prop
  | S, .id1 .. | S, .id2 .. | S, .botL .. => S.IsLine
  | S, .impL _ _ _ _ _ _ _ _ _ _ _ d₁ d₂ => S.IsLine ∧ d₁.IsLineLike ∧ d₂.IsLineLike
  | S, .fourL _ _ _ _ _ _ _ _ d₁ | S, .impR _ _ _ _ _ _ _ _ d₁
  | S, .boxL _ _ _ _ _ _ _ _ d₁ | S, .boxR _ _ _ _ _ _ _ _ _ d₁ => S.IsLine ∧ d₁.IsLineLike

lemma isLineLike_def {S : TreeSequent Atm Lab} (d : CSGLProof S) :
    d.IsLineLike = match d with
      | .id1 .. | .id2 .. | .botL .. => S.IsLine
      | .impL _ _ _ _ _ _ _ _ _ _ _ d₁ d₂ => S.IsLine ∧ d₁.IsLineLike ∧ d₂.IsLineLike
      | .fourL _ _ _ _ _ _ _ _ d₁ | .impR _ _ _ _ _ _ _ _ d₁
      | .boxL _ _ _ _ _ _ _ _ d₁ | .boxR _ _ _ _ _ _ _ _ _ d₁ => S.IsLine ∧ d₁.IsLineLike := by
  cases d <;> rfl

theorem IsLineLike.conclusion_isLine {S : TreeSequent Atm Lab} {d : CSGLProof S}
    (h : d.IsLineLike) : S.IsLine := by cases d <;> first | exact h | exact h.1

theorem isLineLike_iff_forall_branches {S : TreeSequent Atm Lab} (d : CSGLProof S) :
    d.IsLineLike ↔ ∀ b ∈ d.branches, ∀ T ∈ b, T.IsLine := by
  induction d with
  | id1 | id2 | botL => simp [IsLineLike, branches]
  | impL _ _ _ _ _ _ _ _ _ _ _ d₁ _ ih₁ ih₂ =>
      simp only [IsLineLike, ih₁, ih₂, branches, List.mem_map, List.mem_append]
      refine ⟨fun ⟨hS, h₁, h₂⟩ b hb T hT ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
      · rcases hb with ⟨b', hb' | hb', rfl⟩
        · exact (List.mem_cons.mp hT).elim (fun heq ↦ heq ▸ hS) (h₁ b' hb' T)
        · exact (List.mem_cons.mp hT).elim (fun heq ↦ heq ▸ hS) (h₂ b' hb' T)
      · obtain ⟨b₁, hb₁⟩ := List.exists_mem_of_ne_nil _ d₁.branches_ne_nil
        exact h (_ :: b₁) ⟨b₁, Or.inl hb₁, rfl⟩ _ List.mem_cons_self
      · exact fun b hb T hT ↦ h (_ :: b) ⟨b, Or.inl hb, rfl⟩ T (List.mem_cons_of_mem _ hT)
      · exact fun b hb T hT ↦ h (_ :: b) ⟨b, Or.inr hb, rfl⟩ T (List.mem_cons_of_mem _ hT)
  | fourL _ _ _ _ _ _ _ _ d₁ ih₁ | impR _ _ _ _ _ _ _ _ d₁ ih₁
  | boxL _ _ _ _ _ _ _ _ d₁ ih₁ | boxR _ _ _ _ _ _ _ _ _ d₁ ih₁ =>
      simp only [IsLineLike, ih₁, branches, List.mem_map]
      refine ⟨fun ⟨hS, h₁⟩ b ⟨b', hb', hbeq⟩ T hT ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
      · subst hbeq; exact (List.mem_cons.mp hT).elim (fun heq ↦ heq ▸ hS) (h₁ b' hb' T)
      · obtain ⟨b₁, hb₁⟩ := List.exists_mem_of_ne_nil _ d₁.branches_ne_nil
        exact h (_ :: b₁) ⟨b₁, hb₁, rfl⟩ _ List.mem_cons_self
      · exact fun b hb T hT ↦ h (_ :: b) ⟨b, hb, rfl⟩ T (List.mem_cons_of_mem _ hT)

/-- End-active predicate on $\mathsf{CSGL}$ proofs: principal formulas of initial rules and
auxiliary formulas of all logical rules occur at leaf labels of the respective sequents. -/
def IsEndActive : {S : TreeSequent Atm Lab} → CSGLProof S → Prop
  | S, .id1 x _ _ _ => S.IsLeaf x
  | S, .id2 x _ _ _ => S.IsLeaf x
  | S, .botL x _ => S.IsLeaf x
  | _, @CSGLProof.impL _ _ _ S₁ S₂ _ x _ _ _ _ _ _ _ _ _ d₁ d₂ =>
      S₁.IsLeaf x ∧ S₂.IsLeaf x ∧ d₁.IsEndActive ∧ d₂.IsEndActive
  | _, @CSGLProof.fourL _ _ _ S₁ _ y _ _ _ _ _ _ d₁ => S₁.IsLeaf y ∧ d₁.IsEndActive
  | _, @CSGLProof.impR _ _ _ S₁ _ x _ _ _ _ _ _ d₁ => S₁.IsLeaf x ∧ d₁.IsEndActive
  | _, @CSGLProof.boxL _ _ _ S₁ _ y _ _ _ _ _ _ d₁ => S₁.IsLeaf y ∧ d₁.IsEndActive
  | _, @CSGLProof.boxR _ _ _ S₁ _ _ y _ _ _ _ _ _ d₁ => S₁.IsLeaf y ∧ d₁.IsEndActive

lemma isEndActive_def {S : TreeSequent Atm Lab} (d : CSGLProof S) :
    d.IsEndActive = match d with
      | .id1 x _ _ _ => S.IsLeaf x
      | .id2 x _ _ _ => S.IsLeaf x
      | .botL x _ => S.IsLeaf x
      | @CSGLProof.impL _ _ _ S₁ S₂ _ x _ _ _ _ _ _ _ _ _ d₁ d₂ =>
          S₁.IsLeaf x ∧ S₂.IsLeaf x ∧ d₁.IsEndActive ∧ d₂.IsEndActive
      | @CSGLProof.fourL _ _ _ S₁ _ y _ _ _ _ _ _ d₁ => S₁.IsLeaf y ∧ d₁.IsEndActive
      | @CSGLProof.impR _ _ _ S₁ _ x _ _ _ _ _ _ d₁ => S₁.IsLeaf x ∧ d₁.IsEndActive
      | @CSGLProof.boxL _ _ _ S₁ _ y _ _ _ _ _ _ d₁ => S₁.IsLeaf y ∧ d₁.IsEndActive
      | @CSGLProof.boxR _ _ _ S₁ _ _ y _ _ _ _ _ _ d₁ => S₁.IsLeaf y ∧ d₁.IsEndActive := by
  cases d <;> rfl

@[simp] theorem isLineLike_mapLabels_iff {S : TreeSequent Atm Lab} (d : CSGLProof S)
    (σ : Lab ≃ Lab') : (d.mapLabels σ).IsLineLike ↔ d.IsLineLike := by
  induction d with
  | id1 | id2 | botL => simp [mapLabels, IsLineLike]
  | impL _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ => simp [mapLabels, IsLineLike, ih₁, ih₂]
  | fourL _ _ _ _ _ _ _ _ _ ih₁ | impR _ _ _ _ _ _ _ _ _ ih₁
  | boxL _ _ _ _ _ _ _ _ _ ih₁ | boxR _ _ _ _ _ _ _ _ _ _ ih₁ => simp [mapLabels, IsLineLike, ih₁]

@[simp] theorem isEndActive_mapLabels_iff {S : TreeSequent Atm Lab} (d : CSGLProof S)
    (σ : Lab ≃ Lab') : (d.mapLabels σ).IsEndActive ↔ d.IsEndActive := by
  induction d with
  | id1 x | id2 x | botL x => simp only [mapLabels, IsEndActive, TreeSequent.isLeaf_mapLabels_iff]
  | impL _ x _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      simp only [mapLabels, IsEndActive, TreeSequent.isLeaf_mapLabels_iff, ih₁, ih₂]
  | fourL _ y _ _ _ _ _ _ _ ih₁ | impR _ y _ _ _ _ _ _ _ ih₁
  | boxL _ y _ _ _ _ _ _ _ ih₁ | boxR _ _ y _ _ _ _ _ _ _ ih₁ =>
      simp only [mapLabels, IsEndActive, TreeSequent.isLeaf_mapLabels_iff, ih₁]

theorem isLineLike_impL_cum {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
    (h : (x, φ.imp ψ) ∈ S.ant)
    {d₁ : CSGLProof (S.insertAnt x (S.mem_labels_of_mem_ant h) ψ)}
    {d₂ : CSGLProof (S.insertCon x (S.mem_labels_of_mem_ant h) φ)}
    (hd₁ : d₁.IsLineLike) (hd₂ : d₂.IsLineLike) : (impL_cum h d₁ d₂).IsLineLike :=
  ⟨(S.isLine_insertAnt_iff x _ ψ).mp hd₁.conclusion_isLine, hd₁, hd₂⟩

theorem isEndActive_impL_cum {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
    (h : (x, φ.imp ψ) ∈ S.ant) (hxLeaf : S.IsLeaf x)
    {d₁ : CSGLProof (S.insertAnt x (S.mem_labels_of_mem_ant h) ψ)}
    {d₂ : CSGLProof (S.insertCon x (S.mem_labels_of_mem_ant h) φ)}
    (hd₁ : d₁.IsEndActive) (hd₂ : d₂.IsEndActive) : (impL_cum h d₁ d₂).IsEndActive :=
  ⟨by simpa using hxLeaf, by simpa using hxLeaf, hd₁, hd₂⟩

theorem isLineLike_impR_cum {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
    (h : (x, φ.imp ψ) ∈ S.con)
    {d₁ : CSGLProof ((S.insertAnt x (S.mem_labels_of_mem_con h) φ).insertCon x
      (by rw [S.labels_insertAnt]; exact S.mem_labels_of_mem_con h) ψ)}
    (hd₁ : d₁.IsLineLike) : (impR_cum h d₁).IsLineLike := by
  have hL := hd₁.conclusion_isLine
  rw [TreeSequent.isLine_insertCon_iff, TreeSequent.isLine_insertAnt_iff] at hL
  exact ⟨hL, hd₁⟩

theorem isEndActive_impR_cum {S : TreeSequent Atm Lab} {x : Lab} {φ ψ : Formula Atm}
    (h : (x, φ.imp ψ) ∈ S.con) (hxLeaf : S.IsLeaf x)
    {d₁ : CSGLProof ((S.insertAnt x (S.mem_labels_of_mem_con h) φ).insertCon x
      (by rw [S.labels_insertAnt]; exact S.mem_labels_of_mem_con h) ψ)}
    (hd₁ : d₁.IsEndActive) : (impR_cum h d₁).IsEndActive :=
  ⟨by simpa using hxLeaf, hd₁⟩

theorem isLineLike_fourL_cum {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant)
    {d₁ : CSGLProof (S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ.box)}
    (hd₁ : d₁.IsLineLike) : (fourL_cum hxy hbox d₁).IsLineLike :=
  ⟨(S.isLine_insertAnt_iff y _ φ.box).mp hd₁.conclusion_isLine, hd₁⟩

theorem isEndActive_fourL_cum {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant) (hyLeaf : S.IsLeaf y)
    {d₁ : CSGLProof (S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ.box)}
    (hd₁ : d₁.IsEndActive) : (fourL_cum hxy hbox d₁).IsEndActive :=
  ⟨by simpa using hyLeaf, hd₁⟩

theorem isLineLike_boxL_cum {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant)
    {d₁ : CSGLProof (S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ)}
    (hd₁ : d₁.IsLineLike) : (boxL_cum hxy hbox d₁).IsLineLike :=
  ⟨(S.isLine_insertAnt_iff y _ φ).mp hd₁.conclusion_isLine, hd₁⟩

theorem isEndActive_boxL_cum {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (hxy : (x, y) ∈ S.rel) (hbox : (x, φ.box) ∈ S.ant) (hyLeaf : S.IsLeaf y)
    {d₁ : CSGLProof (S.insertAnt y (S.snd_mem_labels_of_mem_rel hxy) φ)}
    (hd₁ : d₁.IsEndActive) : (boxL_cum hxy hbox d₁).IsEndActive :=
  ⟨by simpa using hyLeaf, hd₁⟩

theorem isLineLike_boxR_cum {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (h : (x, φ.box) ∈ S.con) (hy : y ∉ S.labels) (hS : S.IsLine)
    {d₁ : CSGLProof (((S.extendLeaf x y (S.mem_labels_of_mem_con h) hy).insertAnt y
      ((S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
      φ.box).insertCon y
      (by
        rw [TreeSequent.labels_insertAnt]
        exact (S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
      φ)}
    (hd₁ : d₁.IsLineLike) : (boxR_cum h hy d₁).IsLineLike := ⟨hS, hd₁⟩

theorem isEndActive_boxR_cum {S : TreeSequent Atm Lab} {x y : Lab} {φ : Formula Atm}
    (h : (x, φ.box) ∈ S.con) (hy : y ∉ S.labels)
    {d₁ : CSGLProof (((S.extendLeaf x y (S.mem_labels_of_mem_con h) hy).insertAnt y
      ((S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
      φ.box).insertCon y
      (by
        rw [TreeSequent.labels_insertAnt]
        exact (S.mem_labels_extendLeaf_iff x y (S.mem_labels_of_mem_con h) hy).mpr (Or.inl rfl))
      φ)}
    (hd₁ : d₁.IsEndActive) : (boxR_cum h hy d₁).IsEndActive := by
  refine ⟨?_, hd₁⟩
  rw [TreeSequent.isLeaf_insertCon_iff, TreeSequent.isLeaf_insertAnt_iff]
  exact S.isLeaf_extendLeaf_self x y (S.mem_labels_of_mem_con h) hy

end CSGLProof

end CalculusAndDerivations

section SoundnessAndExamples

universe u v w

variable {Atm : Type u} {Lab : Type v}

namespace CSGLProof

/-- Universe-polymorphic soundness of $\mathsf{CSGL}$: every $\mathsf{CSGL}$-provable tree sequent
is valid across all `GLModel`s in `Type w`. -/
theorem isValidUniv {S : TreeSequent Atm Lab} (d : CSGLProof S) :
    TreeSequent.IsValidUniv.{u, v, w} S := by
  induction d with
  | id1 x p ha hc => exact fun _ μ ⟨_, hA⟩ ↦ ⟨x, .var p, hc, hA x (.var p) ha⟩
  | id2 x φ ha hc => exact fun _ μ ⟨_, hA⟩ ↦ ⟨x, φ.box, hc, hA x φ.box ha⟩
  | botL x ha => exact fun M μ ⟨_, hA⟩ ↦ False.elim (M.not_satisfies_bot (μ x) (hA x .bot ha))
  | impL Γ x φ ψ hr₁ hr₂ ha ha₁ hc₁ ha₂ hc₂ _ _ ih₁ ih₂ =>
      intro M μ ⟨hR, hA⟩
      have himp := hA x (φ.imp ψ) (ha ▸ mem_insertForm_self x (φ.imp ψ) Γ)
      have hAΓ : ∀ (a : Lab) (χ : Formula Atm), (a, χ) ∈ Γ → M.Satisfies (μ a) χ :=
        fun a χ hmem ↦ hA a χ (ha ▸ subset_insertForm x (φ.imp ψ) Γ hmem)
      obtain ⟨z, θ, hz_con, hsat⟩ := ih₂ M μ ⟨hr₂ ▸ hR, ha₂ ▸ hAΓ⟩
      rcases mem_insertForm_iff.mp (hc₂ ▸ hz_con) with heq | hzS
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hψ : M.Satisfies (μ z) ψ := himp hsat
        obtain ⟨z', θ', hz'_con, hsat'⟩ := ih₁ M μ ⟨hr₁ ▸ hR, fun a χ hm ↦ by
          rcases mem_insertForm_iff.mp (ha₁ ▸ hm) with hpair | hmΓ
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact hψ
          · exact hAΓ a χ hmΓ⟩
        exact ⟨z', θ', hc₁ ▸ hz'_con, hsat'⟩
      · exact ⟨z, θ, hzS, hsat⟩
  | fourL x y φ hxy hbox hr₁ ha₁ hc₁ _ ih₁ =>
      intro M μ ⟨hR, hA⟩
      have hy_box : M.Satisfies (μ y) φ.box := fun u hyu ↦
        hA x φ.box hbox u (M.rel_trans (hR x y hxy) hyu)
      obtain ⟨z, θ, hz_con, hsat⟩ := ih₁ M μ ⟨hr₁ ▸ hR, fun a χ hm ↦ by
        rcases mem_insertForm_iff.mp (ha₁ ▸ hm) with hpair | hmS
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact hy_box
        · exact hA a χ hmS⟩
      exact ⟨z, θ, hc₁ ▸ hz_con, hsat⟩
  | impR Δ x φ ψ hcon hr₁ ha₁ hc₁ _ ih₁ =>
      intro M μ ⟨hR, hA⟩; classical
      by_contra hnone; push Not at hnone
      have hnot_imp := hnone x (φ.imp ψ) (hcon ▸ mem_insertForm_self x (φ.imp ψ) Δ)
      rw [GLModel.satisfies_imp, not_imp] at hnot_imp; obtain ⟨hφ, hnψ⟩ := hnot_imp
      obtain ⟨z, θ, hz_con, hsat⟩ := ih₁ M μ ⟨hr₁ ▸ hR, fun a χ hm ↦ by
        rcases mem_insertForm_iff.mp (ha₁ ▸ hm) with hpair | hmS
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact hφ
        · exact hA a χ hmS⟩
      rcases mem_insertForm_iff.mp (hc₁ ▸ hz_con) with hpair | hzΔ
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact hnψ hsat
      · exact hnone z θ (hcon ▸ subset_insertForm x (φ.imp ψ) Δ hzΔ) hsat
  | boxL x y φ hxy hbox hr₁ ha₁ hc₁ _ ih₁ =>
      intro M μ ⟨hR, hA⟩
      have hyφ : M.Satisfies (μ y) φ := hA x φ.box hbox (μ y) (hR x y hxy)
      obtain ⟨z, θ, hz_con, hsat⟩ := ih₁ M μ ⟨hr₁ ▸ hR, fun a χ hm ↦ by
        rcases mem_insertForm_iff.mp (ha₁ ▸ hm) with hpair | hmS
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact hyφ
        · exact hA a χ hmS⟩
      exact ⟨z, θ, hc₁ ▸ hz_con, hsat⟩
  | @boxR S S₁ Δ x y φ hy hcon hr₁ ha₁ hc₁ _ ih₁ =>
      intro M μ ⟨hR, hA⟩; classical
      by_contra hnone; push Not at hnone
      have hx_mem : x ∈ S.labels := S.mem_labels_of_mem_con (hcon ▸ mem_insertForm_self x φ.box Δ)
      have hnot_box := hnone x φ.box (hcon ▸ mem_insertForm_self x φ.box Δ)
      simp only [GLModel.satisfies_box, not_forall] at hnot_box
      obtain ⟨w₀, hw₀_rel, hw₀_not⟩ := hnot_box
      obtain ⟨wStar, ⟨hwStar_rel, hwStar_not⟩, hwStar_min⟩ :=
        M.convWellFounded_rel.has_min {w : M.World | (μ x, w) ∈ M.rel ∧ ¬ M.Satisfies w φ}
          ⟨w₀, hw₀_rel, hw₀_not⟩
      have hwStar_box : M.Satisfies wStar φ.box := fun v hwv ↦ by
        by_contra hnv; exact hwStar_min v ⟨M.rel_trans hwStar_rel hwv, hnv⟩ hwv
      let μ' : Assignment Lab M := Function.update μ y wStar
      have hμ'_eq : ∀ z ∈ S.labels, μ' z = μ z := fun z hz ↦
        Function.update_of_ne (fun hzy : z = y ↦ hy (hzy ▸ hz)) wStar μ
      obtain ⟨z, θ, hz_con, hsat⟩ := ih₁ M μ' ⟨fun a b hab ↦ by
        rcases mem_insertEdge_iff.mp (hr₁ ▸ hab) with hpair | habS
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; simpa [μ', hμ'_eq a hx_mem] using hwStar_rel
        · rw [hμ'_eq a (S.fst_mem_labels_of_mem_rel habS),
            hμ'_eq b (S.snd_mem_labels_of_mem_rel habS)]; exact hR a b habS, fun a χ hm ↦ by
        rcases mem_insertForm_iff.mp (ha₁ ▸ hm) with hpair | hmS
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; simpa [μ'] using hwStar_box
        · rw [hμ'_eq a (S.mem_labels_of_mem_ant hmS)]; exact hA a χ hmS⟩
      rcases mem_insertForm_iff.mp (hc₁ ▸ hz_con) with hpair | hzΔ
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact hwStar_not (by simpa [μ'] using hsat)
      · have hzS : (z, θ) ∈ S.con := hcon ▸ subset_insertForm x φ.box Δ hzΔ
        rw [hμ'_eq z (S.mem_labels_of_mem_con hzS)] at hsat; exact hnone z θ hzS hsat

/-- Soundness of $\mathsf{CSGL}$: every $\mathsf{CSGL}$-provable tree sequent is valid. -/
theorem isValid {S : TreeSequent Atm Lab} (d : CSGLProof S) : S.IsValid :=
  d.isValidUniv.{u, v, 0}

end CSGLProof

/-- An $n$-ary inference rule on tree sequents, relating an $n$-tuple of premise tree sequents to a
conclusion tree sequent. -/
abbrev SequentRule (Atm : Type u) (Lab : Type v) (n : ℕ) : Type (max u v) :=
  (Fin n → TreeSequent Atm Lab) → TreeSequent Atm Lab → Prop

namespace SequentRule

/-- Admissibility of an $n$-ary rule in $\mathsf{CSGL}$. -/
def IsAdmissible {n : ℕ} (R : SequentRule Atm Lab n) : Prop :=
  ∀ (Ps : Fin n → TreeSequent Atm Lab) (C : TreeSequent Atm Lab),
    R Ps C → (∀ i : Fin n, Nonempty (CSGLProof (Ps i))) → Nonempty (CSGLProof C)
lemma isAdmissible_def {n : ℕ} (R : SequentRule Atm Lab n) :
    R.IsAdmissible = ∀ (Ps : Fin n → TreeSequent Atm Lab) (C : TreeSequent Atm Lab),
      R Ps C → (∀ i : Fin n, Nonempty (CSGLProof (Ps i))) → Nonempty (CSGLProof C) := rfl
@[simp, grind =] theorem isAdmissible_iff {n : ℕ} {R : SequentRule Atm Lab n} :
    R.IsAdmissible ↔ ∀ (Ps : Fin n → TreeSequent Atm Lab) (C : TreeSequent Atm Lab),
      R Ps C → (∀ i : Fin n, Nonempty (CSGLProof (Ps i))) → Nonempty (CSGLProof C) := Iff.rfl

/-- Height-preserving admissibility of an $n$-ary rule in $\mathsf{CSGL}$. -/
def IsHPAdmissible {n : ℕ} (R : SequentRule Atm Lab n) : Prop :=
  ∀ (Ps : Fin n → TreeSequent Atm Lab) (C : TreeSequent Atm Lab),
    R Ps C → ∀ ds : (i : Fin n) → CSGLProof (Ps i),
      ∃ d : CSGLProof C, d.height ≤ Finset.univ.sup (fun i : Fin n ↦ (ds i).height)
lemma isHPAdmissible_def {n : ℕ} (R : SequentRule Atm Lab n) :
    R.IsHPAdmissible = ∀ (Ps : Fin n → TreeSequent Atm Lab) (C : TreeSequent Atm Lab),
      R Ps C → ∀ ds : (i : Fin n) → CSGLProof (Ps i),
        ∃ d : CSGLProof C, d.height ≤ Finset.univ.sup (fun i : Fin n ↦ (ds i).height) := rfl
@[simp, grind =] theorem isHPAdmissible_iff {n : ℕ} {R : SequentRule Atm Lab n} :
    R.IsHPAdmissible ↔ ∀ (Ps : Fin n → TreeSequent Atm Lab) (C : TreeSequent Atm Lab),
      R Ps C → ∀ ds : (i : Fin n) → CSGLProof (Ps i),
        ∃ d : CSGLProof C, d.height ≤ Finset.univ.sup (fun i : Fin n ↦ (ds i).height) := Iff.rfl

theorem IsHPAdmissible.isAdmissible {n : ℕ} {R : SequentRule Atm Lab n}
    (h : R.IsHPAdmissible) : R.IsAdmissible := fun Ps C hR hne ↦ by
  obtain ⟨d, _⟩ := h Ps C hR (fun i ↦ Classical.choice (hne i)); exact ⟨d⟩

/-- The $i$-inverse $\mathsf{r}^{-1}_i$ of an $n$-ary rule $\mathsf{r}$. -/
def inverse {n : ℕ} (R : SequentRule Atm Lab n) (i : Fin n) : SequentRule Atm Lab 1 :=
  fun P₀ Sᵢ ↦ ∃ Ps : Fin n → TreeSequent Atm Lab, R Ps (P₀ 0) ∧ Ps i = Sᵢ
lemma inverse_def {n : ℕ} (R : SequentRule Atm Lab n) (i : Fin n) :
    R.inverse i = fun P₀ Sᵢ ↦ ∃ Ps : Fin n → TreeSequent Atm Lab, R Ps (P₀ 0) ∧ Ps i = Sᵢ := rfl
@[simp, grind =] theorem inverse_apply {n : ℕ} {R : SequentRule Atm Lab n} {i : Fin n}
    {P₀ : Fin 1 → TreeSequent Atm Lab} {Sᵢ : TreeSequent Atm Lab} :
    R.inverse i P₀ Sᵢ ↔ ∃ Ps : Fin n → TreeSequent Atm Lab, R Ps (P₀ 0) ∧ Ps i = Sᵢ := Iff.rfl

/-- Invertibility of an $n$-ary rule: every $i$-inverse is admissible in $\mathsf{CSGL}$. -/
def IsInvertible {n : ℕ} (R : SequentRule Atm Lab n) : Prop :=
  ∀ i : Fin n, (R.inverse i).IsAdmissible
lemma isInvertible_def {n : ℕ} (R : SequentRule Atm Lab n) :
    R.IsInvertible = ∀ i : Fin n, (R.inverse i).IsAdmissible := rfl
@[simp, grind =] theorem isInvertible_iff {n : ℕ} {R : SequentRule Atm Lab n} :
    R.IsInvertible ↔ ∀ i : Fin n, (R.inverse i).IsAdmissible := Iff.rfl

/-- Height-preserving invertibility of an $n$-ary rule. -/
def IsHPInvertible {n : ℕ} (R : SequentRule Atm Lab n) : Prop :=
  ∀ i : Fin n, (R.inverse i).IsHPAdmissible
lemma isHPInvertible_def {n : ℕ} (R : SequentRule Atm Lab n) :
    R.IsHPInvertible = ∀ i : Fin n, (R.inverse i).IsHPAdmissible := rfl
@[simp, grind =] theorem isHPInvertible_iff {n : ℕ} {R : SequentRule Atm Lab n} :
    R.IsHPInvertible ↔ ∀ i : Fin n, (R.inverse i).IsHPAdmissible := Iff.rfl

theorem IsHPInvertible.isInvertible {n : ℕ} {R : SequentRule Atm Lab n}
    (h : R.IsHPInvertible) : R.IsInvertible := fun i ↦ (h i).isAdmissible

end SequentRule

/-- The binary $\to\mathsf{L}$ rule packaged as a `SequentRule Atm Lab 2`. -/
def impLRule : SequentRule Atm Lab 2 := fun Ps S ↦
  ∃ (Γ : Finset (Lab × Formula Atm)) (x : Lab) (φ ψ : Formula Atm),
    (Ps 0).rel = S.rel ∧ (Ps 1).rel = S.rel ∧ S.ant = insertForm x (φ.imp ψ) Γ ∧
    (Ps 0).ant = insertForm x ψ Γ ∧ (Ps 0).con = S.con ∧
    (Ps 1).ant = Γ ∧ (Ps 1).con = insertForm x φ S.con

/-- The unary $\mathsf{4L}$ rule packaged as a `SequentRule Atm Lab 1`. -/
def fourLRule : SequentRule Atm Lab 1 := fun Ps S ↦
  ∃ (x y : Lab) (φ : Formula Atm), (x, y) ∈ S.rel ∧ (x, φ.box) ∈ S.ant ∧
    (Ps 0).rel = S.rel ∧ (Ps 0).ant = insertForm y φ.box S.ant ∧ (Ps 0).con = S.con

/-- The unary $\to\mathsf{R}$ rule packaged as a `SequentRule Atm Lab 1`. -/
def impRRule : SequentRule Atm Lab 1 := fun Ps S ↦
  ∃ (Δ : Finset (Lab × Formula Atm)) (x : Lab) (φ ψ : Formula Atm),
    S.con = insertForm x (φ.imp ψ) Δ ∧
    (Ps 0).rel = S.rel ∧ (Ps 0).ant = insertForm x φ S.ant ∧ (Ps 0).con = insertForm x ψ Δ

/-- The unary $\Box\mathsf{L}$ rule packaged as a `SequentRule Atm Lab 1`. -/
def boxLRule : SequentRule Atm Lab 1 := fun Ps S ↦
  ∃ (x y : Lab) (φ : Formula Atm), (x, y) ∈ S.rel ∧ (x, φ.box) ∈ S.ant ∧
    (Ps 0).rel = S.rel ∧ (Ps 0).ant = insertForm y φ S.ant ∧ (Ps 0).con = S.con

/-- The unary $\Box\mathsf{R}$ rule packaged as a `SequentRule Atm Lab 1`. -/
def boxRRule : SequentRule Atm Lab 1 := fun Ps S ↦
  ∃ (Δ : Finset (Lab × Formula Atm)) (x y : Lab) (φ : Formula Atm),
    y ∉ S.labels ∧ S.con = insertForm x φ.box Δ ∧
    (Ps 0).rel = insertEdge x y S.rel ∧
    (Ps 0).ant = insertForm y φ.box S.ant ∧ (Ps 0).con = insertForm y φ Δ

/-- The tree-preserving weakening rule $\mathsf{w}$ packaged as a `SequentRule Atm Lab 1`. -/
def wkRule : SequentRule Atm Lab 1 := fun Ps S' ↦
  (Ps 0).rel ⊆ S'.rel ∧ (Ps 0).ant ⊆ S'.ant ∧ (Ps 0).con ⊆ S'.con

/-- The binary cut rule $\mathsf{cut}$ packaged as a `SequentRule Atm Lab 2`. -/
def cutRule : SequentRule Atm Lab 2 := fun Ps S ↦
  ∃ (x : Lab) (φ : Formula Atm),
    (Ps 0).rel = S.rel ∧ (Ps 0).ant = S.ant ∧ (Ps 0).con = insertForm x φ S.con ∧
    (Ps 1).rel = S.rel ∧ (Ps 1).ant = insertForm x φ S.ant ∧ (Ps 1).con = S.con

/-- Poggiolesi's binary rule $\Box\mathsf{L}'$ packaged as a `SequentRule Atm Lab 2`. -/
def boxLPrimeRule : SequentRule Atm Lab 2 := fun Ps S ↦
  ∃ (x y : Lab) (φ : Formula Atm), (x, y) ∈ S.rel ∧ (x, φ.box) ∈ S.ant ∧
    (Ps 0).rel = S.rel ∧ (Ps 0).ant = S.ant ∧ (Ps 0).con = insertForm y φ.box S.con ∧
    (Ps 1).rel = S.rel ∧ (Ps 1).ant = insertForm y φ S.ant ∧ (Ps 1).con = S.con

/-- Explicit $\mathsf{CSGL}$ proof of the left premise $\mathcal{T}, xRy, \Gamma, x : \Box \varphi
\vdash y : \Box \varphi, \Delta$ of Poggiolesi's $\Box\mathsf{L}'$ rule via $\mathsf{4L}$ and
$\mathsf{id}_2$. -/
noncomputable def CSGLProof.boxLPrimeLeft {S : TreeSequent Atm Lab} (x y : Lab) (φ : Formula Atm)
    (hxy : (x, y) ∈ S.rel) (ha : (x, φ.box) ∈ S.ant) (hc : (y, φ.box) ∈ S.con) : CSGLProof S :=
  CSGLProof.fourL_cum hxy ha (.id2 y φ (mem_insertForm_self y φ.box S.ant) hc)

/-- Derives the conclusion of Poggiolesi's binary $\Box\mathsf{L}'$ rule in $\mathsf{CSGL}$ from
proofs of its premises. -/
noncomputable def CSGLProof.boxLPrime {Ps : Fin 2 → TreeSequent Atm Lab}
    {S : TreeSequent Atm Lab} (hR : boxLPrimeRule Ps S)
    (ds : (i : Fin 2) → CSGLProof (Ps i)) : CSGLProof S :=
  let x := Classical.choose hR; have hx := Classical.choose_spec hR
  let y := Classical.choose hx; have hy := Classical.choose_spec hx
  let φ := Classical.choose hy; have hs := Classical.choose_spec hy
  .boxL (S := S) (S₁ := Ps 1) x y φ hs.1 hs.2.1
    hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 (ds 1)

theorem isAdmissible_boxLPrimeRule : (boxLPrimeRule (Atm := Atm) (Lab := Lab)).IsAdmissible :=
  fun _ _ hR hne ↦ ⟨CSGLProof.boxLPrime hR (fun i ↦ Classical.choice (hne i))⟩

/-- Flat sequent $x : \varphi \vdash x : \psi$ used in the explicit Löb derivation. -/
def CSGLProof.lobFlatSequent (x : Lab) (φ ψ : Formula Atm) : TreeSequent Atm Lab where
  rel := ∅; ant := {(x, φ)}; con := {(x, ψ)}; isRelTree_rel := isRelTree_empty
  formLabels_subset h := False.elim (Finset.not_nonempty_empty h)
  card_formLabels_eq_one _ := by
    have heq : seqFormLabels ({(x, φ)} : Finset (Lab × Formula Atm)) {(x, ψ)} = {x} := by
      ext z; simp
    rw [heq, Finset.card_singleton]

/-- One-edge sequent $xRy, x : \Box(\Box p \to p), y : \Box p \vdash y : p$ used in the explicit
Löb derivation. -/
noncomputable def CSGLProof.lobEdgeSequent {x y : Lab} (hxy : x ≠ y) (p : Atm) :
    TreeSequent Atm Lab where
  rel := insertEdge x y ∅
  ant := insertForm y (Formula.var p).box {(x, ((Formula.var p).box.imp (Formula.var p)).box)}
  con := {(y, Formula.var p)}
  isRelTree_rel := by
    have heq : insertEdge x y (∅ : Finset (Lab × Lab)) = {(x, y)} := by ext e; simp
    rw [heq]; exact isRelTree_singleton hxy
  formLabels_subset _ z hz := by
    rw [mem_seqFormLabels_insertForm_left] at hz
    rcases hz with hzy | hz'
    · rw [hzy]; exact snd_mem_relLabels (mem_insertEdge_self x y ∅)
    · rw [mem_seqFormLabels_iff, mem_formLabels_iff, mem_formLabels_iff] at hz'
      rcases hz' with ⟨_, h⟩ | ⟨_, h⟩
      · rw [(Prod.mk.inj (Finset.mem_singleton.mp h)).1]
        exact fst_mem_relLabels (mem_insertEdge_self x y ∅)
      · rw [(Prod.mk.inj (Finset.mem_singleton.mp h)).1]
        exact snd_mem_relLabels (mem_insertEdge_self x y ∅)
  card_formLabels_eq_one hemp :=
    False.elim (Finset.ne_empty_of_mem (mem_insertEdge_self x y ∅) hemp)

/-- Explicit 6-step line-like, end-active $\mathsf{CSGL}$ proof of the Löb axiom instance
$\vdash x : \Box(\Box p \to p) \to \Box p$ using fresh label $y \ne x$. -/
noncomputable def lobExampleProof {x y : Lab} (hxy : x ≠ y) (p : Atm) :
    CSGLProof (TreeSequent.initSequent x
      (((Formula.var p).box.imp (Formula.var p)).box.imp (Formula.var p).box)) :=
  let φp : Formula Atm := Formula.var p
  let lobAnt : Formula Atm := (φp.box.imp φp).box
  let S₀ := TreeSequent.initSequent x (lobAnt.imp φp.box)
  let S₁ := CSGLProof.lobFlatSequent x lobAnt φp.box
  let S₂ := CSGLProof.lobEdgeSequent hxy p
  have hy_S₂ : y ∈ S₂.labels := S₂.snd_mem_labels_of_mem_rel (mem_insertEdge_self x y ∅)
  let S₃ := S₂.insertAnt y hy_S₂ (φp.box.imp φp)
  let S₄L := S₂.insertAnt y hy_S₂ φp
  let S₄R := S₂.insertCon y hy_S₂ φp.box
  have dL : CSGLProof S₄L :=
    .id1 (S := S₄L) y p (mem_insertForm_self y φp S₂.ant) (Finset.mem_singleton_self (y, φp))
  have dR : CSGLProof S₄R :=
    .id2 (S := S₄R) y φp (mem_insertForm_self y φp.box _) (mem_insertForm_self y φp.box S₂.con)
  have d₃ : CSGLProof S₃ :=
    .impL (S := S₃) (S₁ := S₄L) (S₂ := S₄R) S₂.ant y φp.box φp rfl rfl rfl rfl rfl rfl rfl dL dR
  have d₂ : CSGLProof S₂ :=
    CSGLProof.boxL_cum (S := S₂) (x := x) (y := y) (φ := φp.box.imp φp)
      (mem_insertEdge_self x y ∅) (subset_insertForm y φp.box _ (Finset.mem_singleton_self _)) d₃
  have hy_not_S₁ : y ∉ S₁.labels := by
    simp only [S₁, CSGLProof.lobFlatSequent, TreeSequent.mem_labels_iff, relLabels_empty,
      Finset.notMem_empty, mem_seqFormLabels_iff, formLabels_singleton, Finset.mem_singleton,
      false_or, or_self]
    exact hxy.symm
  have d₁ : CSGLProof S₁ :=
    .boxR (S := S₁) (S₁ := S₂) ∅ x y φp hy_not_S₁
      (by ext q; simp [S₁, CSGLProof.lobFlatSequent]) rfl rfl
      (by ext q; simp [S₂, CSGLProof.lobEdgeSequent, φp]) d₂
  .impR (S := S₀) (S₁ := S₁) ∅ x lobAnt φp.box
    (by
      change (TreeSequent.initSequent x (lobAnt.imp φp.box)).con =
        insertForm x (lobAnt.imp φp.box) ∅
      rw [TreeSequent.con_initSequent]
      ext q; simp) rfl
    (by
      change (CSGLProof.lobFlatSequent x lobAnt φp.box).ant =
        insertForm x lobAnt (TreeSequent.initSequent x (lobAnt.imp φp.box)).ant
      rw [TreeSequent.ant_initSequent]
      ext q; simp [CSGLProof.lobFlatSequent])
    (by ext q; simp [S₁, CSGLProof.lobFlatSequent]) d₁

theorem lobExampleProof_isLineLike {x y : Lab} (hxy : x ≠ y) (p : Atm) :
    (lobExampleProof hxy p).IsLineLike := by
  have hS₁ : (CSGLProof.lobFlatSequent x (((Formula.var p).box.imp (.var p)).box)
      (Formula.var p).box).IsLine := TreeSequent.IsFlat.isLine rfl
  have hS₂ : (CSGLProof.lobEdgeSequent hxy p).IsLine :=
    ⟨[x, y], List.cons_ne_nil _ _, by simp [hxy], by ext e; simp [CSGLProof.lobEdgeSequent]⟩
  exact ⟨TreeSequent.isLine_initSequent _ _, hS₁, hS₂,
    (TreeSequent.isLine_insertAnt_iff _ _ _ _).mpr hS₂,
    (TreeSequent.isLine_insertAnt_iff _ _ _ _).mpr hS₂,
    (TreeSequent.isLine_insertCon_iff _ _ _ _).mpr hS₂⟩

theorem lobExampleProof_isEndActive {x y : Lab} (hxy : x ≠ y) (p : Atm) :
    (lobExampleProof hxy p).IsEndActive := by
  have hLeaf₁ : (CSGLProof.lobFlatSequent x (((Formula.var p).box.imp (.var p)).box)
      (Formula.var p).box).IsLeaf x :=
    ⟨by simp [CSGLProof.lobFlatSequent], fun z hz ↦ by simp [CSGLProof.lobFlatSequent] at hz⟩
  have hLeaf₂ : (CSGLProof.lobEdgeSequent hxy p).IsLeaf y := by
    refine ⟨(CSGLProof.lobEdgeSequent hxy p).snd_mem_labels_of_mem_rel
      (mem_insertEdge_self x y ∅), fun z hz ↦ ?_⟩
    simp only [CSGLProof.lobEdgeSequent, mem_insertEdge_iff, Finset.notMem_empty, or_false,
      Prod.mk.injEq] at hz
    exact hxy hz.1.symm
  exact ⟨hLeaf₁, hLeaf₂, (TreeSequent.isLeaf_insertAnt_iff _ _ _ _).mpr hLeaf₂,
    (TreeSequent.isLeaf_insertAnt_iff _ _ _ _).mpr hLeaf₂,
    (TreeSequent.isLeaf_insertCon_iff _ _ _ _).mpr hLeaf₂,
    (TreeSequent.isLeaf_insertAnt_iff _ _ _ _).mpr hLeaf₂,
    (TreeSequent.isLeaf_insertCon_iff _ _ _ _).mpr hLeaf₂⟩

end SoundnessAndExamples

end Papers.arxiv_2606_03484
