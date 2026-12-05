module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Xu, Chun Li, Siyuan Qiu, Zeyan Li,
   Jianfeng Xu, "SemRD-V2X: Closure-Guided Communication with Bounded Inference for Cooperative
   Perception", arXiv:2609.34353 (v1), https://arxiv.org/abs/2609.34353. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Closure

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ego-Conditioned Contextual Closure, Irredundant Core, and Closure Distortion

This module formalizes the finite deductive abstraction for ego-conditioned V2X cooperative
perception:

1. **Contextual deductive closure (`contextualClosure`)**: given a shared closure operator
   `Cn : ClosureOperator (Finset (𝕊_e ⊕ 𝕊_r))` on joint ego-remote statement sets and a fixed
   ego observation set `E : Finset 𝕊_e`, the induced closure operator on remote statement sets
   `T : Finset 𝕊_r` given by `Cn_E(T) = {s ∈ 𝕊_r | E ∪ T ⊢ s}`.
2. **Ego-conditioned irredundant core (`greedyCore`, `irredundantCore`)**: greedy deletion along
   a canonical ordering of `S : Finset 𝕊`, yielding an irredundant subset `A ⊆ S` with
   `cn A = cn S` and `a ∉ cn (A.erase a)` for every `a ∈ A`.
3. **Closure distortion (`closureDistortion`)**: the Jaccard-complement distance
   `d_V2X(s, sHat | S) = 1 - |C ∩ C_hat| / |C ∪ C_hat|` between `C = cn S` and
   `C_hat = cn ((S \ {s}) ∪ {sHat})`, together with unconditional non-emptiness of `C ∪ C_hat`,
   unit-interval bounds, zero-distortion characterization `C = C_hat`, and distortion-freeness of
   closure-redundant statements `j ∈ S \ A`.
4. **Concrete V2X deductive witness (`v2xExampleClosure`, `v2xExampleCore`)**: an explicit
   three-statement remote perceptual system conditioned on an ego context, verifying non-vacuity
   and strict core reduction.

## Main declarations

- `Papers.«arxiv-2609.34353».contextualClosure`, `Papers.«arxiv-2609.34353».mem_contextualClosure`
- `Papers.«arxiv-2609.34353».greedyCore`, `Papers.«arxiv-2609.34353».irredundantCore`,
  `Papers.«arxiv-2609.34353».irredundantCore_subset`,
  `Papers.«arxiv-2609.34353».closure_irredundantCore`,
  `Papers.«arxiv-2609.34353».not_mem_closure_erase_of_mem_irredundantCore`
- `Papers.«arxiv-2609.34353».replaceStmt`, `Papers.«arxiv-2609.34353».closureDistortion`,
  `Papers.«arxiv-2609.34353».one_le_card_closure_union_replaceStmt`,
  `Papers.«arxiv-2609.34353».closureDistortion_nonneg`,
  `Papers.«arxiv-2609.34353».closureDistortion_le_one`,
  `Papers.«arxiv-2609.34353».closureDistortion_eq_zero_iff`,
  `Papers.«arxiv-2609.34353».closureDistortion_eq_zero_of_redundant`
- `Papers.«arxiv-2609.34353».v2xExampleClosure`, `Papers.«arxiv-2609.34353».v2xExampleCore`,
  `Papers.«arxiv-2609.34353».v2xExampleCore_eq`

## Source correspondence

In `paper.tex` (`arXiv:2609.34353v1`, Section 3.1):
- `\label{eq:contextual-closure}`: `contextualClosure`, `mem_contextualClosure`.
- Irredundant generator $A = \mathrm{Atom}(\mathcal{S})$ (Section 3.1, inline): `greedyCore`,
  `irredundantCore`, `irredundantCore_subset`, `closure_irredundantCore`,
  `not_mem_closure_erase_of_mem_irredundantCore`.
- `\label{eq:closure-distortion}`: `replaceStmt`, `closureDistortion`,
  `one_le_card_closure_union_replaceStmt`, `closureDistortion_nonneg`,
  `closureDistortion_le_one`, `closureDistortion_eq_zero_iff`, `closureDistortion_self`,
  `closureDistortion_eq_zero_of_redundant`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_34353

section ContextualClosure

variable {𝕊_e 𝕊_r : Type*} [DecidableEq 𝕊_e] [DecidableEq 𝕊_r]

/-- Joint ego-remote statement finset `E ∪ T` embedded into `𝕊_e ⊕ 𝕊_r`. -/
def jointStatementSet (E : Finset 𝕊_e) (T : Finset 𝕊_r) : Finset (𝕊_e ⊕ 𝕊_r) :=
  E.map Function.Embedding.inl ∪ T.map Function.Embedding.inr

/-- Definitional unfolding of `jointStatementSet`. -/
lemma jointStatementSet_def (E : Finset 𝕊_e) (T : Finset 𝕊_r) :
    jointStatementSet E T = E.map Function.Embedding.inl ∪ T.map Function.Embedding.inr := rfl

@[simp, grind =]
lemma mem_jointStatementSet_inl (E : Finset 𝕊_e) (T : Finset 𝕊_r) (e : 𝕊_e) :
    Sum.inl e ∈ jointStatementSet E T ↔ e ∈ E := by
  simp [jointStatementSet_def]

@[simp, grind =]
lemma mem_jointStatementSet_inr (E : Finset 𝕊_e) (T : Finset 𝕊_r) (s : 𝕊_r) :
    Sum.inr s ∈ jointStatementSet E T ↔ s ∈ T := by
  simp [jointStatementSet_def]

private lemma jointStatementSet_mono_right (E : Finset 𝕊_e) {T₁ T₂ : Finset 𝕊_r}
    (h : T₁ ⊆ T₂) : jointStatementSet E T₁ ⊆ jointStatementSet E T₂ :=
  Finset.union_subset_union_right (Finset.map_subset_map.mpr h)

/-- Ego-conditioned contextual deductive closure operator
$\mathrm{Cn}_{\mathcal{E}}(\mathcal{T}) = \{s \in \mathbb{S}_r : \mathcal{E} \cup \mathcal{T}
\vdash s\}$ induced by a shared proof-system closure operator `Cn` on `Finset (𝕊_e ⊕ 𝕊_r)` and
fixed ego context `E : Finset 𝕊_e`. -/
noncomputable def contextualClosure (Cn : ClosureOperator (Finset (𝕊_e ⊕ 𝕊_r)))
    (E : Finset 𝕊_e) : ClosureOperator (Finset 𝕊_r) where
  toFun T := (Cn (jointStatementSet E T)).preimage Sum.inr Sum.inr_injective.injOn
  monotone' _ _ h s hs := by
    rw [Finset.mem_preimage] at hs ⊢
    exact Cn.monotone (jointStatementSet_mono_right E h) hs
  le_closure' T s hs := by
    rw [Finset.mem_preimage]
    exact Cn.le_closure _ ((mem_jointStatementSet_inr E T s).2 hs)
  idempotent' T := by
    refine le_antisymm ?_ ?_
    · have hsub : jointStatementSet E
          ((Cn (jointStatementSet E T)).preimage Sum.inr Sum.inr_injective.injOn) ⊆
          Cn (jointStatementSet E T) := by
        intro x hx
        rcases Finset.mem_union.1 hx with hL | hR
        · obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hL
          exact Cn.le_closure _ ((mem_jointStatementSet_inl E T e).2 he)
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hR
          exact Finset.mem_preimage.1 hs
      intro s hs
      rw [Finset.mem_preimage] at hs ⊢
      have hidem := Cn.monotone hsub hs
      rwa [Cn.idempotent] at hidem
    · intro s hs
      rw [Finset.mem_preimage]
      exact Cn.le_closure _ ((mem_jointStatementSet_inr E _ s).2 hs)

/-- Definitional characterization of membership in `contextualClosure Cn E T`. -/
@[simp, grind =]
theorem mem_contextualClosure (Cn : ClosureOperator (Finset (𝕊_e ⊕ 𝕊_r)))
    (E : Finset 𝕊_e) (T : Finset 𝕊_r) (s : 𝕊_r) :
    s ∈ contextualClosure Cn E T ↔ Sum.inr s ∈ Cn (jointStatementSet E T) :=
  Finset.mem_preimage (hf := Sum.inr_injective.injOn)

end ContextualClosure

section IrredundantCore

variable {𝕊 : Type*} [DecidableEq 𝕊]

/-- Auxiliary greedy deletion pass scanning a candidate list `L` and removing any statement `s`
derivable from the remaining retained set `A.erase s`. -/
def greedyCore (cn : ClosureOperator (Finset 𝕊)) : List 𝕊 → Finset 𝕊 → Finset 𝕊
  | [], A => A
  | s :: rest, A =>
    if s ∈ cn (A.erase s) then
      greedyCore cn rest (A.erase s)
    else
      greedyCore cn rest A

/-- Definitional unfolding of `greedyCore` on the empty list. -/
@[simp]
lemma greedyCore_nil (cn : ClosureOperator (Finset 𝕊)) (A : Finset 𝕊) :
    greedyCore cn [] A = A := rfl

/-- Definitional unfolding of `greedyCore` on a cons list. -/
lemma greedyCore_cons (cn : ClosureOperator (Finset 𝕊)) (s : 𝕊) (rest : List 𝕊) (A : Finset 𝕊) :
    greedyCore cn (s :: rest) A =
      if s ∈ cn (A.erase s) then greedyCore cn rest (A.erase s)
      else greedyCore cn rest A := rfl

private lemma closure_erase_eq_of_mem (cn : ClosureOperator (Finset 𝕊))
    {A : Finset 𝕊} {s : 𝕊} (hs : s ∈ cn (A.erase s)) :
    cn (A.erase s) = cn A := by
  refine le_antisymm (cn.monotone (Finset.erase_subset s A)) ?_
  have hsub : A ⊆ cn (A.erase s) := by
    intro x hx
    by_cases hxs : x = s
    · subst hxs; exact hs
    · exact cn.le_closure _ (Finset.mem_erase.2 ⟨hxs, hx⟩)
  exact (cn.monotone hsub).trans (cn.idempotent _).le

/-- Every statement retained by `greedyCore cn L A` belongs to `A`. -/
theorem greedyCore_subset (cn : ClosureOperator (Finset 𝕊)) :
    ∀ (L : List 𝕊) (A : Finset 𝕊), greedyCore cn L A ⊆ A
  | [], _ => Finset.Subset.rfl
  | s :: rest, A => by
    rw [greedyCore_cons]
    split_ifs
    · exact (greedyCore_subset cn rest (A.erase s)).trans (Finset.erase_subset s A)
    · exact greedyCore_subset cn rest A

/-- Greedy deletion preserves the deductive closure of `A`. -/
theorem closure_greedyCore (cn : ClosureOperator (Finset 𝕊)) :
    ∀ (L : List 𝕊) (A : Finset 𝕊), cn (greedyCore cn L A) = cn A
  | [], _ => rfl
  | s :: rest, A => by
    rw [greedyCore_cons]
    split_ifs with hs
    · rw [closure_greedyCore cn rest (A.erase s), closure_erase_eq_of_mem cn hs]
    · exact closure_greedyCore cn rest A

private theorem not_mem_closure_erase_of_mem_greedyCore_aux
    (cn : ClosureOperator (Finset 𝕊)) :
    ∀ (L : List 𝕊) (A : Finset 𝕊),
      (∀ x ∈ A, x ∈ L ∨ x ∉ cn (A.erase x)) →
      ∀ {a : 𝕊}, a ∈ greedyCore cn L A → a ∉ cn ((greedyCore cn L A).erase a)
  | [], A, hinv, _, ha => by
    rcases hinv _ ha with hmem | hnot
    · simp at hmem
    · exact hnot
  | s :: rest, A, hinv, a, ha => by
    rw [greedyCore_cons] at ha ⊢
    split_ifs at ha ⊢ with hs
    · refine not_mem_closure_erase_of_mem_greedyCore_aux cn rest (A.erase s) ?_ ha
      intro x hx
      have hx_ne : x ≠ s := (Finset.mem_erase.1 hx).1
      have hxA : x ∈ A := (Finset.mem_erase.1 hx).2
      rcases hinv x hxA with hmem | hnot
      · left
        exact (List.mem_cons.1 hmem).resolve_left hx_ne
      · right
        intro hder
        exact hnot (cn.monotone (Finset.erase_subset_erase x (Finset.erase_subset s A)) hder)
    · refine not_mem_closure_erase_of_mem_greedyCore_aux cn rest A ?_ ha
      intro x hxA
      by_cases hxs : x = s
      · subst hxs; exact Or.inr hs
      · rcases hinv x hxA with hmem | hnot
        · exact Or.inl ((List.mem_cons.1 hmem).resolve_left hxs)
        · exact Or.inr hnot

/-- Whenever the scan list `L` covers `A`, no element of `greedyCore cn L A` is derivable from
the remaining retained elements. -/
theorem not_mem_closure_erase_of_mem_greedyCore
    (cn : ClosureOperator (Finset 𝕊)) (L : List 𝕊) (A : Finset 𝕊)
    (hcov : ∀ x ∈ A, x ∈ L) {a : 𝕊} (ha : a ∈ greedyCore cn L A) :
    a ∉ cn ((greedyCore cn L A).erase a) :=
  not_mem_closure_erase_of_mem_greedyCore_aux cn L A (fun _ hx ↦ Or.inl (hcov _ hx)) ha

/-- Canonical irredundant core $A = \mathrm{Atom}(\mathcal{S})$ constructed by greedy deletion
along the canonical ascending order `S.sort (· ≤ ·)`. -/
def irredundantCore [LinearOrder 𝕊] (cn : ClosureOperator (Finset 𝕊))
    (S : Finset 𝕊) : Finset 𝕊 :=
  greedyCore cn (S.sort (· ≤ ·)) S

/-- Definitional unfolding of `irredundantCore`. -/
lemma irredundantCore_def [LinearOrder 𝕊] (cn : ClosureOperator (Finset 𝕊))
    (S : Finset 𝕊) :
    irredundantCore cn S = greedyCore cn (S.sort (· ≤ ·)) S := rfl

/-- The irredundant core is a subset of `S`. -/
theorem irredundantCore_subset [LinearOrder 𝕊] (cn : ClosureOperator (Finset 𝕊))
    (S : Finset 𝕊) :
    irredundantCore cn S ⊆ S :=
  greedyCore_subset cn (S.sort (· ≤ ·)) S

/-- The irredundant core has the same deductive closure as `S`:
$\mathrm{Cn}_{\mathcal{E}}(A) = \mathrm{Cn}_{\mathcal{E}}(\mathcal{S})$. -/
@[simp]
theorem closure_irredundantCore [LinearOrder 𝕊] (cn : ClosureOperator (Finset 𝕊))
    (S : Finset 𝕊) :
    cn (irredundantCore cn S) = cn S :=
  closure_greedyCore cn (S.sort (· ≤ ·)) S

/-- No element of the irredundant core is derivable from the remaining core elements:
$\forall a \in A,\; a \notin \mathrm{Cn}_{\mathcal{E}}(A \setminus \{a\})$. -/
theorem not_mem_closure_erase_of_mem_irredundantCore [LinearOrder 𝕊]
    (cn : ClosureOperator (Finset 𝕊)) (S : Finset 𝕊)
    {a : 𝕊} (ha : a ∈ irredundantCore cn S) :
    a ∉ cn ((irredundantCore cn S).erase a) :=
  not_mem_closure_erase_of_mem_greedyCore cn (S.sort (· ≤ ·)) S
    (fun _ hx ↦ (Finset.mem_sort (· ≤ ·)).2 hx) ha

end IrredundantCore

section ClosureDistortion

variable {𝕊 : Type*} [DecidableEq 𝕊]

/-- Single-statement replacement $\mathcal{S}_{s \to \hat{s}} = (\mathcal{S} \setminus \{s\})
\cup \{\hat{s}\}$. -/
def replaceStmt (S : Finset 𝕊) (s sHat : 𝕊) : Finset 𝕊 :=
  insert sHat (S.erase s)

/-- Definitional unfolding of `replaceStmt`. -/
lemma replaceStmt_def (S : Finset 𝕊) (s sHat : 𝕊) :
    replaceStmt S s sHat = insert sHat (S.erase s) := rfl

@[simp, grind =]
lemma mem_replaceStmt (S : Finset 𝕊) (s sHat x : 𝕊) :
    x ∈ replaceStmt S s sHat ↔ x = sHat ∨ (x ≠ s ∧ x ∈ S) := by
  simp [replaceStmt_def]

@[simp]
lemma replaceStmt_self (S : Finset 𝕊) {s : 𝕊} (hs : s ∈ S) :
    replaceStmt S s s = S :=
  Finset.insert_erase hs

/-- Ego-conditioned closure distortion
$d_{\mathrm{V2X}}(s, \hat{s} \mid \mathcal{S}) = 1 - \frac{|\mathcal{C} \cap \widehat{\mathcal{C}}|}
{|\mathcal{C} \cup \widehat{\mathcal{C}}|}$, where $\mathcal{C} = \mathrm{Cn}_{\mathcal{E}}
(\mathcal{S})$ and $\widehat{\mathcal{C}} = \mathrm{Cn}_{\mathcal{E}}(\mathcal{S}_{s \to \hat{s}})$.
-/
noncomputable def closureDistortion (cn : ClosureOperator (Finset 𝕊))
    (S : Finset 𝕊) (s sHat : 𝕊) : ℝ :=
  let C := cn S
  let CHat := cn (replaceStmt S s sHat)
  1 - ((C ∩ CHat).card : ℝ) / ((C ∪ CHat).card : ℝ)

/-- Definitional unfolding of `closureDistortion`. -/
lemma closureDistortion_def (cn : ClosureOperator (Finset 𝕊))
    (S : Finset 𝕊) (s sHat : 𝕊) :
    closureDistortion cn S s sHat =
      1 - ((cn S ∩ cn (replaceStmt S s sHat)).card : ℝ) /
        ((cn S ∪ cn (replaceStmt S s sHat)).card : ℝ) := rfl

/-- Because `sHat ∈ replaceStmt S s sHat ⊆ cn (replaceStmt S s sHat)`, the union
`cn S ∪ cn (replaceStmt S s sHat)` always has cardinality at least `1`. -/
theorem one_le_card_closure_union_replaceStmt (cn : ClosureOperator (Finset 𝕊))
    (S : Finset 𝕊) (s sHat : 𝕊) :
    1 ≤ (cn S ∪ cn (replaceStmt S s sHat)).card := by
  refine Finset.one_le_card.2 ⟨sHat, Finset.mem_union_right _ ?_⟩
  exact cn.le_closure _ (Finset.mem_insert_self sHat _)

/-- Closure distortion is always nonnegative: `0 ≤ closureDistortion cn S s sHat`. -/
theorem closureDistortion_nonneg (cn : ClosureOperator (Finset 𝕊))
    (S : Finset 𝕊) (s sHat : 𝕊) :
    0 ≤ closureDistortion cn S s sHat := by
  rw [closureDistortion_def]
  have hunion_pos : (0 : ℝ) < ((cn S ∪ cn (replaceStmt S s sHat)).card : ℝ) := by
    exact_mod_cast (one_le_card_closure_union_replaceStmt cn S s sHat)
  have hle : ((cn S ∩ cn (replaceStmt S s sHat)).card : ℝ) ≤
      ((cn S ∪ cn (replaceStmt S s sHat)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_union
  rw [sub_nonneg, div_le_one hunion_pos]
  exact hle

/-- Closure distortion never exceeds `1`: `closureDistortion cn S s sHat ≤ 1`. -/
theorem closureDistortion_le_one (cn : ClosureOperator (Finset 𝕊))
    (S : Finset 𝕊) (s sHat : 𝕊) :
    closureDistortion cn S s sHat ≤ 1 := by
  rw [closureDistortion_def]
  have hdiv : (0 : ℝ) ≤ ((cn S ∩ cn (replaceStmt S s sHat)).card : ℝ) /
      ((cn S ∪ cn (replaceStmt S s sHat)).card : ℝ) := by
    positivity
  linarith

/-- Zero closure distortion is equivalent to equality of the contextual deductive closures
$\mathrm{Cn}_{\mathcal{E}}(\mathcal{S}) = \mathrm{Cn}_{\mathcal{E}}(\mathcal{S}_{s \to \hat{s}})$.
-/
theorem closureDistortion_eq_zero_iff (cn : ClosureOperator (Finset 𝕊))
    (S : Finset 𝕊) (s sHat : 𝕊) :
    closureDistortion cn S s sHat = 0 ↔ cn S = cn (replaceStmt S s sHat) := by
  rw [closureDistortion_def, sub_eq_zero]
  have hunion_ne : ((cn S ∪ cn (replaceStmt S s sHat)).card : ℝ) ≠ 0 := by
    have hpos : 0 < (cn S ∪ cn (replaceStmt S s sHat)).card :=
      one_le_card_closure_union_replaceStmt cn S s sHat
    exact Nat.cast_ne_zero.2 hpos.ne'
  rw [eq_comm, div_eq_one_iff_eq hunion_ne]
  norm_cast
  refine ⟨fun hcard ↦ ?_, fun heq ↦ by rw [heq, Finset.inter_self, Finset.union_self]⟩
  have hsub : cn S ∩ cn (replaceStmt S s sHat) = cn S ∪ cn (replaceStmt S s sHat) :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_union hcard.ge
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx' : x ∈ cn S ∩ cn (replaceStmt S s sHat) :=
      hsub.symm ▸ Finset.mem_union_left _ hx
    exact (Finset.mem_inter.1 hx').2
  · intro x hx
    have hx' : x ∈ cn S ∩ cn (replaceStmt S s sHat) :=
      hsub.symm ▸ Finset.mem_union_right _ hx
    exact (Finset.mem_inter.1 hx').1

/-- Exact self-reconstruction incurs zero closure distortion for any `s ∈ S`. -/
@[simp]
theorem closureDistortion_self (cn : ClosureOperator (Finset 𝕊))
    (S : Finset 𝕊) {s : 𝕊} (hs : s ∈ S) :
    closureDistortion cn S s s = 0 := by
  rw [closureDistortion_eq_zero_iff, replaceStmt_self S hs]

/-- **Redundant statements are distortion-free**: if `A ⊆ S` generates the same closure
`cn A = cn S`, then replacing any redundant statement `j ∈ S \ A` by any `sHat ∈ cn S` incurs
zero closure distortion. -/
theorem closureDistortion_eq_zero_of_redundant (cn : ClosureOperator (Finset 𝕊))
    {S A : Finset 𝕊} (hAS : A ⊆ S) (hcnA : cn A = cn S)
    {j sHat : 𝕊} (hj : j ∈ S \ A) (hsHat : sHat ∈ cn S) :
    closureDistortion cn S j sHat = 0 := by
  rw [closureDistortion_eq_zero_iff]
  have hjA : j ∉ A := (Finset.mem_sdiff.1 hj).2
  have hA_erase : A ⊆ S.erase j := fun x hx ↦
    Finset.mem_erase.2 ⟨fun hxj ↦ hjA (hxj ▸ hx), hAS hx⟩
  have hcn_erase : cn (S.erase j) = cn S := by
    refine le_antisymm (cn.monotone (Finset.erase_subset j S)) ?_
    rw [← hcnA]
    exact cn.monotone hA_erase
  refine le_antisymm ?_ ?_
  · rw [← hcn_erase]
    exact cn.monotone (Finset.subset_insert sHat (S.erase j))
  · have hsub : replaceStmt S j sHat ⊆ cn S := by
      intro x hx
      rcases (mem_replaceStmt S j sHat x).1 hx with rfl | ⟨_, hxS⟩
      · exact hsHat
      · exact cn.le_closure S hxS
    exact (cn.monotone hsub).trans (cn.idempotent S).le

end ClosureDistortion

section ConcreteWitness

/-- Deductive rule set on one ego statement (`Fin 1`) and three remote perceptual statements
(`Fin 3`): whenever ego observation `0` and remote vehicle detection `0` are both present,
remote occluded-region context `2` is derived. -/
def v2xRawRules (B : Finset (Fin 1 ⊕ Fin 3)) : Finset (Fin 1 ⊕ Fin 3) :=
  if Sum.inl 0 ∈ B ∧ Sum.inr 0 ∈ B then insert (Sum.inr 2) B else B

/-- Definitional unfolding of `v2xRawRules`. -/
lemma v2xRawRules_def (B : Finset (Fin 1 ⊕ Fin 3)) :
    v2xRawRules B = if Sum.inl 0 ∈ B ∧ Sum.inr 0 ∈ B then insert (Sum.inr 2) B else B := rfl

/-- Concrete shared closure operator on `Finset (Fin 1 ⊕ Fin 3)` generated by `v2xRawRules`. -/
def v2xExampleSharedClosure : ClosureOperator (Finset (Fin 1 ⊕ Fin 3)) where
  toFun := v2xRawRules
  monotone' B₁ B₂ h x hx := by
    dsimp only [v2xRawRules] at hx ⊢
    by_cases h1 : Sum.inl 0 ∈ B₁ ∧ Sum.inr 0 ∈ B₁
    · rw [ite_eq_left h1] at hx
      rw [ite_eq_left ⟨h h1.1, h h1.2⟩]
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (h hx')
    · rw [ite_eq_right h1] at hx
      by_cases h2 : Sum.inl 0 ∈ B₂ ∧ Sum.inr 0 ∈ B₂
      · rw [ite_eq_left h2]
        exact Finset.mem_insert_of_mem (h hx)
      · rw [ite_eq_right h2]
        exact h hx
  le_closure' B x hx := by
    dsimp only [v2xRawRules]
    split_ifs
    · exact Finset.mem_insert_of_mem hx
    · exact hx
  idempotent' B := by
    dsimp only [v2xRawRules]
    by_cases h1 : Sum.inl 0 ∈ B ∧ Sum.inr 0 ∈ B
    · have h1' : Sum.inl 0 ∈ insert (Sum.inr 2) B ∧ Sum.inr 0 ∈ insert (Sum.inr 2) B :=
        ⟨Finset.mem_insert_of_mem h1.1, Finset.mem_insert_of_mem h1.2⟩
      rw [ite_eq_left h1, ite_eq_left h1']
      exact Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)
    · rw [ite_eq_right h1, ite_eq_right h1]

/-- Concrete ego-conditioned contextual closure on `Fin 3` with ego context `{0}`. -/
noncomputable def v2xExampleClosure : ClosureOperator (Finset (Fin 3)) :=
  contextualClosure v2xExampleSharedClosure {0}

/-- Definitional unfolding of `v2xExampleClosure`. -/
lemma v2xExampleClosure_def :
    v2xExampleClosure = contextualClosure v2xExampleSharedClosure {0} := rfl

/-- Irredundant core of the full three-statement remote set `Finset.univ : Finset (Fin 3)` under
`v2xExampleClosure`. -/
noncomputable def v2xExampleCore : Finset (Fin 3) :=
  irredundantCore v2xExampleClosure Finset.univ

@[simp]
private lemma mem_v2xExampleClosure_iff (T : Finset (Fin 3)) (s : Fin 3) :
    s ∈ v2xExampleClosure T ↔ Sum.inr s ∈ v2xRawRules (jointStatementSet {0} T) :=
  mem_contextualClosure v2xExampleSharedClosure {0} T s

/-- In `v2xExampleClosure`, remote statement `2` is deduced from `{0}` given the ego context,
so the irredundant core of `{0, 1, 2}` is strictly `{0, 1}` of cardinality `2`. -/
theorem v2xExampleCore_eq : v2xExampleCore = {0, 1} := by
  rw [v2xExampleCore, irredundantCore_def, Fin.sort_univ 3]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, greedyCore_cons, greedyCore_nil,
    mem_v2xExampleClosure_iff, v2xRawRules]
  ext i
  fin_cases i <;> simp

end ConcreteWitness

end Papers.arxiv_2609_34353
