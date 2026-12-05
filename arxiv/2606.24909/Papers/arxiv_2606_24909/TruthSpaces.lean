module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehwan Kim, "Closure Atlases and
   Local-to-Global Obstructions in Finite Closure Systems", arXiv:2606.24909 (v1),
   https://arxiv.org/abs/2606.24909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Closure
public import Mathlib.Basic.Finite.Prod

import Mathlib.Data.Fintype.Powerset

/-!
# Finite Closure Systems and Indexed Truth Spaces

Formalizes Section 3 (`sec:finite-closure-systems`) of Jaehwan Kim, *Closure Atlases and
Local-to-Global Obstructions in Finite Closure Systems* (`arXiv:2606.24909v1`).

## Main declarations

* `ClosureEntails`: closure consequence `S ⊢[cl] φ` (`φ ∈ cl S`).
* `truthRegion`, `setTruthRegion`: truth regions `V_X(φ)` and `V_X(S)` in an indexed truth space.
* `RegionEntails`: region consequence `S ⊨[τ] φ` (`V_X(S) ⊆ V_X(φ)`).
* `truthRegion_soundness`: closure consequence implies truth-region inclusion.
* `full_truthRegion_representation`, `full_truthRegion_representation_set`: exact equivalence
  between region inclusion and closure consequence in the full indexed truth space `Fix(cl)`.
* `pqClosure`, `example_p_implies_q_full`, `counterexample_reduced_index_spurious`: the two-sentence
  `p ⊢ q` example, its strict truth-region inclusion diagram, and the reduced-index spurious
  consequence counterexample.

## Source correspondence

* Definition (Finite closure system, consequence, and closed theories): `ClosureEntails`,
  `ClosureOperator.Closeds`.
* Definition (Finite indexed truth space and truth regions): `truthRegion`, `setTruthRegion`,
  `setTruthRegion_eq_iInter`.
* Definition (Region consequence): `RegionEntails`.
* Lemma `lem:truth-region-soundness`: `truthRegion_soundness`.
* Definition (Full indexed truth space): `closeds_finite`, `closeds_nonempty`.
* Theorem `thm:full-truth-region-representation`: `full_truthRegion_representation`,
  `full_truthRegion_representation_set`.
* Example `ex:p-implies-q-full` and Figure `fig:full-truth-region-pq`: `pqClosure`,
  `example_p_implies_q_full`, `example_p_implies_q_full_regions`.
* Counterexample `cex:reduced-index-spurious-region-consequence`:
  `counterexample_reduced_index_spurious`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24909

section Core

variable {α I : Type*} {cl : ClosureOperator (Set α)}

/-- Closure consequence `S ⊢_{cl} φ`, defined as `φ ∈ cl S`. -/
def ClosureEntails (cl : ClosureOperator (Set α)) (S : Set α) (φ : α) : Prop :=
  φ ∈ cl S

/-- Notation `S ⊢[cl] φ` for closure consequence `φ ∈ cl S`. -/
scoped notation:50 S " ⊢[" cl "] " φ => ClosureEntails cl S φ

/-- Definitional characterization of `ClosureEntails`. -/
theorem closureEntails_def (cl : ClosureOperator (Set α)) (S : Set α) (φ : α) :
    ClosureEntails cl S φ ↔ φ ∈ cl S :=
  Iff.rfl

@[simp]
theorem closureEntails_iff {S : Set α} {φ : α} :
    ClosureEntails cl S φ ↔ φ ∈ cl S :=
  Iff.rfl

/-- The truth region `V_X(φ) = {i ∈ I : φ ∈ τ(i)}` of a sentence `φ` in an indexed truth space
`τ : I → cl.Closeds`. -/
def truthRegion (τ : I → cl.Closeds) (φ : α) : Set I :=
  {i : I | φ ∈ (τ i : Set α)}

/-- Definitional equality for `truthRegion`. -/
theorem truthRegion_def (τ : I → cl.Closeds) (φ : α) :
    truthRegion τ φ = {i : I | φ ∈ (τ i : Set α)} := by rfl

@[simp]
theorem mem_truthRegion_iff {τ : I → cl.Closeds} {φ : α} {i : I} :
    i ∈ truthRegion τ φ ↔ φ ∈ (τ i : Set α) :=
  Iff.rfl

/-- The truth region `V_X(S) = {i ∈ I : S ⊆ τ(i)}` of a premise set `S` in an indexed truth space
`τ : I → cl.Closeds`. -/
def setTruthRegion (τ : I → cl.Closeds) (S : Set α) : Set I :=
  {i : I | S ⊆ (τ i : Set α)}

/-- Definitional equality for `setTruthRegion`. -/
theorem setTruthRegion_def (τ : I → cl.Closeds) (S : Set α) :
    setTruthRegion τ S = {i : I | S ⊆ (τ i : Set α)} := by rfl

@[simp]
theorem mem_setTruthRegion_iff {τ : I → cl.Closeds} {S : Set α} {i : I} :
    i ∈ setTruthRegion τ S ↔ S ⊆ (τ i : Set α) :=
  Iff.rfl

/-- Representation of `V_X(S)` as the intersection `⋂ ψ ∈ S, V_X(ψ)`. -/
theorem setTruthRegion_eq_iInter (τ : I → cl.Closeds) (S : Set α) :
    setTruthRegion τ S = ⋂ ψ ∈ S, truthRegion τ ψ := by
  ext i
  simp [Set.subset_def]

@[simp]
theorem setTruthRegion_empty (τ : I → cl.Closeds) :
    setTruthRegion τ ∅ = Set.univ := by
  ext i
  simp

@[simp]
theorem setTruthRegion_singleton (τ : I → cl.Closeds) (φ : α) :
    setTruthRegion τ {φ} = truthRegion τ φ := by
  ext i
  simp

/-- Antitonicity of `V_X(S)` in the premise set `S`. -/
theorem setTruthRegion_anti (τ : I → cl.Closeds) {S U : Set α} (h : S ⊆ U) :
    setTruthRegion τ U ⊆ setTruthRegion τ S :=
  fun _ hi ↦ h.trans hi

/-- Region consequence `S ⊨_X φ`, defined as `V_X(S) ⊆ V_X(φ)`. -/
def RegionEntails (τ : I → cl.Closeds) (S : Set α) (φ : α) : Prop :=
  setTruthRegion τ S ⊆ truthRegion τ φ

/-- Definitional characterization of `RegionEntails`. -/
theorem regionEntails_def (τ : I → cl.Closeds) (S : Set α) (φ : α) :
    RegionEntails τ S φ ↔ setTruthRegion τ S ⊆ truthRegion τ φ :=
  Iff.rfl

/-- Notation `S ⊨[τ] φ` for region consequence `V_X(S) ⊆ V_X(φ)`. -/
scoped notation:50 S " ⊨[" τ "] " φ => RegionEntails τ S φ

@[simp]
theorem regionEntails_iff {τ : I → cl.Closeds} {S : Set α} {φ : α} :
    RegionEntails τ S φ ↔ setTruthRegion τ S ⊆ truthRegion τ φ :=
  Iff.rfl

/-- Truth-region soundness: closure consequence `S ⊢_{cl} φ` implies region consequence
`S ⊨_X φ` in every indexed truth space `τ : I → cl.Closeds`. -/
theorem truthRegion_soundness (τ : I → cl.Closeds) {S : Set α} {φ : α}
    (h : ClosureEntails cl S φ) : RegionEntails τ S φ := by
  intro i hi
  have hcl : cl S ⊆ cl (τ i : Set α) := cl.monotone hi
  rw [(τ i).2.closure_eq] at hcl
  exact hcl h

/-- The set `Fix(cl)` of closed theories of a finite closure system is finite. -/
theorem closeds_finite [Finite α] (cl : ClosureOperator (Set α)) :
    Finite cl.Closeds :=
  Subtype.finite

/-- The set `Fix(cl)` of closed theories is always nonempty, containing `cl ∅`. -/
theorem closeds_nonempty (cl : ClosureOperator (Set α)) :
    Nonempty cl.Closeds :=
  ⟨cl.toCloseds ∅⟩

/-- Full truth-region representation (sentence form): in the full indexed truth space
`F_C = (Σ, cl, Fix(cl), id)`, region consequence coincides with closure consequence. -/
theorem full_truthRegion_representation (cl : ClosureOperator (Set α)) (S : Set α) (φ : α) :
    RegionEntails (id : cl.Closeds → cl.Closeds) S φ ↔ ClosureEntails cl S φ := by
  constructor
  · intro h
    have hmem : cl.toCloseds S ∈ setTruthRegion (id : cl.Closeds → cl.Closeds) S :=
      cl.le_closure S
    exact h hmem
  · exact truthRegion_soundness (id : cl.Closeds → cl.Closeds)

/-- Full truth-region representation (set form): in the full indexed truth space `F_C`,
`V_{F_C}(S) ⊆ V_{F_C}(U)` holds if and only if `U ⊆ cl(S)`. -/
theorem full_truthRegion_representation_set (cl : ClosureOperator (Set α)) (S U : Set α) :
    setTruthRegion (id : cl.Closeds → cl.Closeds) S ⊆
      setTruthRegion (id : cl.Closeds → cl.Closeds) U ↔ U ⊆ cl S := by
  constructor
  · intro h ψ hψ
    have hmem : cl.toCloseds S ∈ setTruthRegion (id : cl.Closeds → cl.Closeds) S :=
      cl.le_closure S
    exact h hmem hψ
  · intro hU T hT
    have hcl : cl S ⊆ (T : Set α) := by
      calc cl S ⊆ cl (T : Set α) := cl.monotone hT
        _ = (T : Set α) := T.2.closure_eq
    exact hU.trans hcl

end Core

section Examples

/-- Two-element sentence alphabet `{p, q}` for the single-rule closure examples. -/
inductive TwoSent : Type
  | p
  | q
  deriving DecidableEq, Repr

instance : Fintype TwoSent where
  elems := {.p, .q}
  complete x := by cases x <;> simp

private def pqClosureFun (S : Set TwoSent) : Set TwoSent :=
  {x | x ∈ S ∨ (TwoSent.p ∈ S ∧ x = .q)}

private theorem pqClosureFun_monotone : Monotone pqClosureFun := by
  intro S U hSU x hx
  rcases hx with hxS | ⟨hpS, rfl⟩
  · exact Or.inl (hSU hxS)
  · exact Or.inr ⟨hSU hpS, rfl⟩

private theorem pqClosureFun_extensive (S : Set TwoSent) : S ⊆ pqClosureFun S :=
  fun _ hx ↦ Or.inl hx

private theorem pqClosureFun_idempotent (S : Set TwoSent) :
    pqClosureFun (pqClosureFun S) ≤ pqClosureFun S := by
  intro x hx
  rcases hx with (hxS | ⟨hpS, rfl⟩) | ⟨hp | ⟨hpS, hq⟩, rfl⟩
  · exact Or.inl hxS
  · exact Or.inr ⟨hpS, rfl⟩
  · exact Or.inr ⟨hp, rfl⟩
  · cases hq

/-- Closure operator on `{p, q}` generated by the single rule `p ⊢ q`. -/
def pqClosure : ClosureOperator (Set TwoSent) :=
  ClosureOperator.mk' pqClosureFun pqClosureFun_monotone pqClosureFun_extensive
    pqClosureFun_idempotent

@[simp]
theorem mem_pqClosure_iff {S : Set TwoSent} {x : TwoSent} :
    x ∈ pqClosure S ↔ x ∈ S ∨ (TwoSent.p ∈ S ∧ x = .q) :=
  Iff.rfl

/-- Closed theory `T₀ = ∅` of `pqClosure`. -/
def pqClosedEmpty : pqClosure.Closeds :=
  ⟨∅, by ext x; simp [pqClosureFun]⟩

@[simp]
theorem coe_pqClosedEmpty : (pqClosedEmpty : Set TwoSent) = ∅ := by rfl

/-- Closed theory `T₁ = {q}` of `pqClosure`. -/
def pqClosedQ : pqClosure.Closeds :=
  ⟨{.q}, by ext x; cases x <;> simp [pqClosureFun]⟩

@[simp]
theorem coe_pqClosedQ : (pqClosedQ : Set TwoSent) = {.q} := by rfl

/-- Closed theory `T₂ = {p, q}` of `pqClosure`. -/
def pqClosedPQ : pqClosure.Closeds :=
  ⟨{.p, .q}, by ext x; cases x <;> simp [pqClosureFun]⟩

@[simp]
theorem coe_pqClosedPQ : (pqClosedPQ : Set TwoSent) = {.p, .q} := by rfl

private lemma pqClosedEmpty_ne_pqClosedQ : pqClosedEmpty ≠ pqClosedQ := by
  intro h
  have := congrArg (fun T : pqClosure.Closeds ↦ TwoSent.q ∈ (T : Set TwoSent)) h
  simp at this

private lemma pqClosedEmpty_ne_pqClosedPQ : pqClosedEmpty ≠ pqClosedPQ := by
  intro h
  have := congrArg (fun T : pqClosure.Closeds ↦ TwoSent.p ∈ (T : Set TwoSent)) h
  simp at this

private lemma pqClosedQ_ne_pqClosedPQ : pqClosedQ ≠ pqClosedPQ := by
  intro h
  have := congrArg (fun T : pqClosure.Closeds ↦ TwoSent.p ∈ (T : Set TwoSent)) h
  simp at this

/-- Full-space separating theory example (`ex:p-implies-q-full` and `fig:full-truth-region-pq`):
in the full indexed truth space of `pqClosure`, `V(p) ⊂ V(q)` strictly, with `T₁ = {q}` in
`V(q) \ V(p)` witnessing `q ⊬ p`. -/
theorem example_p_implies_q_full :
    pqClosure ∅ = ∅ ∧
    pqClosure {.q} = {.q} ∧
    pqClosure {.p} = {.p, .q} ∧
    pqClosure {.p, .q} = {.p, .q} ∧
    truthRegion (id : pqClosure.Closeds → pqClosure.Closeds) .p ⊂
      truthRegion (id : pqClosure.Closeds → pqClosure.Closeds) .q ∧
    pqClosedQ ∈ truthRegion (id : pqClosure.Closeds → pqClosure.Closeds) .q \
      truthRegion (id : pqClosure.Closeds → pqClosure.Closeds) .p ∧
    ¬ ClosureEntails pqClosure {.q} .p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp
  · ext x; cases x <;> simp
  · ext x; cases x <;> simp
  · ext x; cases x <;> simp
  · rw [Set.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro T hT
      have hcl : pqClosure {.p} ⊆ (T : Set TwoSent) := by
        calc pqClosure {.p} ⊆ pqClosure (T : Set TwoSent) :=
              pqClosure.monotone (Set.singleton_subset_iff.mpr hT)
          _ = (T : Set TwoSent) := T.2.closure_eq
      exact hcl (by simp)
    · intro heq
      have hq : pqClosedQ ∈ truthRegion (id : pqClosure.Closeds → pqClosure.Closeds) .q := by
        simp
      rw [← heq] at hq
      simp at hq
  · constructor <;> simp
  · intro h
    simp at h

/-- Explicit closed-theory classification and truth regions for `pqClosure`
(`ex:p-implies-q-full` and `fig:full-truth-region-pq`): `Fix(cl) = {T₀, T₁, T₂}`,
`V(p) = {T₂}`, and `V(q) = {T₁, T₂}`. -/
theorem example_p_implies_q_full_regions :
    (∀ T : pqClosure.Closeds, T = pqClosedEmpty ∨ T = pqClosedQ ∨ T = pqClosedPQ) ∧
    truthRegion (id : pqClosure.Closeds → pqClosure.Closeds) .p = {pqClosedPQ} ∧
    truthRegion (id : pqClosure.Closeds → pqClosure.Closeds) .q = {pqClosedQ, pqClosedPQ} := by
  have hclass : ∀ T : pqClosure.Closeds,
      T = pqClosedEmpty ∨ T = pqClosedQ ∨ T = pqClosedPQ := by
    intro T
    by_cases hp : TwoSent.p ∈ (T : Set TwoSent)
    · have hq : TwoSent.q ∈ (T : Set TwoSent) := by
        have hcl : pqClosure (T : Set TwoSent) = (T : Set TwoSent) := T.2.closure_eq
        rw [← hcl]
        simp [hp]
      right; right
      ext x
      cases x with
      | p => simpa using hp
      | q => simpa using hq
    · by_cases hq : TwoSent.q ∈ (T : Set TwoSent)
      · right; left
        ext x
        cases x with
        | p => simpa using hp
        | q => simpa using hq
      · left
        ext x
        cases x with
        | p => simpa using hp
        | q => simpa using hq
  refine ⟨hclass, ?_, ?_⟩
  · ext T
    rcases hclass T with rfl | rfl | rfl
    · simp [pqClosedEmpty_ne_pqClosedPQ]
    · simp [pqClosedQ_ne_pqClosedPQ]
    · simp
  · ext T
    rcases hclass T with rfl | rfl | rfl
    · simp [pqClosedEmpty_ne_pqClosedQ, pqClosedEmpty_ne_pqClosedPQ]
    · simp
    · simp

/-- Reduced truth-space assignment `I' = {T₀, T₂}` omitting `T₁ = {q}`. -/
def pqReducedAssign : Bool → pqClosure.Closeds
  | false => pqClosedEmpty
  | true => pqClosedPQ

@[simp]
theorem pqReducedAssign_false : pqReducedAssign false = pqClosedEmpty := by rfl

@[simp]
theorem pqReducedAssign_true : pqReducedAssign true = pqClosedPQ := by rfl

/-- Reduced space and spurious region consequence (`cex:reduced-index-spurious-region-consequence`):
omitting `T₁ = {q}` equates `V_{I'}(p) = V_{I'}(q)`, yielding the spurious region consequence
`{q} ⊨_{I'} p` even though `{q} ⊬ p`. -/
theorem counterexample_reduced_index_spurious :
    Set.range pqReducedAssign = {pqClosedEmpty, pqClosedPQ} ∧
    truthRegion pqReducedAssign .p = {true} ∧
    truthRegion pqReducedAssign .p = truthRegion pqReducedAssign .q ∧
    RegionEntails pqReducedAssign {.q} .p ∧
    ¬ ClosureEntails pqClosure {.q} .p := by
  have heq : truthRegion pqReducedAssign .p = truthRegion pqReducedAssign .q := by
    ext b
    cases b <;> simp
  refine ⟨?_, ?_, heq, ?_, ?_⟩
  · ext T
    simp only [Set.mem_range, Bool.exists_bool, pqReducedAssign_false, pqReducedAssign_true,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro (rfl | rfl) <;> simp
  · ext b
    cases b <;> simp
  · intro b hb
    rw [heq]
    exact hb (Set.mem_singleton TwoSent.q)
  · intro h
    simp at h

end Examples

end Papers.arxiv_2606_24909
