module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Sun, Sarah Evans, "Composable
   Attestation: A Generalized Framework for Continuous and Incremental Trust in AI-Driven
   Distributed Systems", arXiv:2603.02451, https://arxiv.org/abs/2603.02451. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-!
# Mathematical Foundations of Composable Attestation

Formalizes Section II ("Mathematical Foundations of Composable Attestation", equations (1)–(7))
and the algebraic composition and incremental runtime update laws of Section V (LLM subsystem
composition and Figure 3) of Sheng Sun and Sarah Evans, *Composable Attestation: A Generalized
Framework for Continuous and Incremental Trust in AI-Driven Distributed Systems*
(`arXiv:2603.02451`, `main.tex`).

## Main definitions

* `Papers.arxiv_2603_02451.AttestationScheme`: ordered sequence-level attestation proof
  generation `A : List C → Pi` and verification `V : Pi → List C → Bool` (eqs. (1)–(2)),
  preserving order sensitivity so order independence (eq. (4)) is non-trivial.
* `Papers.arxiv_2603_02451.SetAttestationScheme`: finite-set attestation proof generation
  `A : Finset C → Pi` and verification `V : Pi → Finset C → Bool` (eqs. (1)–(2)).
* `Papers.arxiv_2603_02451.IsComposable` and `IsDisjointlyComposable`: literal eq. (3)
  (`A(S₁ ∪ S₂) = A(S₁) ⊕ A(S₂)`) and its sharp disjoint-union form.
* `Papers.arxiv_2603_02451.IsOrderIndependent`, `IsTransitive`, `IsDeterministic`,
  `HasInclusion`, `HasFreshInclusion`, `HasIncrementalUpdate`: the core properties of Section II.B
  (eqs. (4)–(7)).

## Main results

* `Papers.arxiv_2603_02451.isOrderIndependent_iff_equivPerm`: equivalence between `List.Perm`
  invariance and indexed permutation invariance over `Equiv.Perm (Fin n)` (eq. (4)).
* `Papers.arxiv_2603_02451.composable_op_idempotent`, `composable_op_comm`,
  `composable_op_assoc`: literal eq. (3) over all finite subsets forces the aggregation operator
  `⊕` to be an idempotent, commutative, associative semilattice operation on `Set.range A`.
* `Papers.arxiv_2603_02451.not_isComposable_of_non_idempotent`: obstruction showing why
  non-idempotent group aggregations require the disjointness precondition.
* `Papers.arxiv_2603_02451.llm_attestation_compose`: four-domain LLM subsystem composition
  `A(S_env ∪ S_hw ∪ S_model ∪ S_lib)` (Section V.A, `main.tex:336`).
* `Papers.arxiv_2603_02451.incremental_attestation_foldl`,
  `Papers.arxiv_2603_02451.incremental_attestation_valid`,
  `Papers.arxiv_2603_02451.incremental_update_foldl`: runtime incremental attestation preserving
  validity across dynamic component additions (Section V.B, Figure 3, `main.tex:340-391`).
* `Papers.arxiv_2603_02451.foundations_nonvacuity`: unconditional joint non-vacuity witness on
  a concrete four-component system.
-/

public section

namespace Papers.arxiv_2603_02451

universe u v

/-! ### Section II.A: Attestation Proof Generation and Verification (eqs. (1)–(2)) -/

/-- A sequence-level attestation scheme (`main.tex:49-62`, eqs. (1)–(2)), mapping an ordered list
of system components `C` to an attestation proof `Pi` and deciding proof validity via a Boolean
verification function `V : Pi → List C → Bool`. Keeping input sequences ordered allows faithful
analysis of order independence (`main.tex:73-77`, eq. (4)). -/
@[ext]
structure AttestationScheme (C : Type u) (Pi : Type v) where
  /-- Attestation proof generation function `A` (eq. (1)). -/
  attest : List C → Pi
  /-- Verification function `V : (π, S) → {0, 1}` (eq. (2)). -/
  verify : Pi → List C → Bool

/-- A finite-set attestation scheme (`main.tex:49-62`, eqs. (1)–(2)), mapping a finite set of
components `S : Finset C` to an attestation proof `Pi` and verifying `(π, S)`. -/
@[ext]
structure SetAttestationScheme (C : Type u) (Pi : Type v) where
  /-- Attestation proof generation function `A : S → π` (eq. (1)). -/
  attest : Finset C → Pi
  /-- Verification function `V : (π, S) → {0, 1}` (eq. (2)). -/
  verify : Pi → Finset C → Bool

/-- Lift a finite-set attestation scheme to an ordered-sequence scheme by viewing a component list
as its underlying finite set. -/
@[expose, simps]
def SetAttestationScheme.toListScheme {C : Type u} {Pi : Type v} [DecidableEq C]
    (scheme : SetAttestationScheme C Pi) : AttestationScheme C Pi where
  attest cs := scheme.attest cs.toFinset
  verify pi cs := scheme.verify pi cs.toFinset

/-! ### Section II.B: Core Properties of Composable Attestation (eqs. (3)–(7)) -/

section ListProperties

variable {C : Type u} {Pi : Type v}

/-- Completeness of a sequence-level attestation scheme (`main.tex:62`): every honestly generated
proof `A(S)` is accepted by `V`. -/
def AttestationScheme.IsComplete (scheme : AttestationScheme C Pi) : Prop :=
  ∀ cs : List C, scheme.verify (scheme.attest cs) cs = true

/-- Characterization of sequence-level completeness. -/
theorem AttestationScheme.isComplete_iff (scheme : AttestationScheme C Pi) :
    scheme.IsComplete ↔ ∀ cs : List C, scheme.verify (scheme.attest cs) cs = true :=
  Iff.rfl

/-- Order independence (`main.tex:73-77`, eq. (4)): permuting the order in which components are
processed yields an identical attestation proof. -/
def AttestationScheme.IsOrderIndependent (scheme : AttestationScheme C Pi) : Prop :=
  ∀ l₁ l₂ : List C, l₁.Perm l₂ → scheme.attest l₁ = scheme.attest l₂

/-- Characterization of sequence-level order independence. -/
theorem AttestationScheme.isOrderIndependent_iff (scheme : AttestationScheme C Pi) :
    scheme.IsOrderIndependent ↔
      ∀ l₁ l₂ : List C, l₁.Perm l₂ → scheme.attest l₁ = scheme.attest l₂ :=
  Iff.rfl

/-- Determinism of a sequence-level attestation scheme (`main.tex:85-89`, eq. (6)): equal component
sequences produce identical proofs upon repeated evaluation. -/
def AttestationScheme.IsDeterministic (scheme : AttestationScheme C Pi) : Prop :=
  ∀ l₁ l₂ : List C, l₁ = l₂ → scheme.attest l₁ = scheme.attest l₂

/-- Every pure functional `AttestationScheme` is deterministic (`main.tex:85-89`, eq. (6)). -/
theorem AttestationScheme.isDeterministic (scheme : AttestationScheme C Pi) :
    scheme.IsDeterministic := by
  intro l₁ l₂ h
  rw [h]

private def liftPermCons {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv i := by
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp
  right_inv i := by
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp

private theorem exists_equiv_of_perm {l₁ l₂ : List C} (hperm : l₁.Perm l₂) :
    ∃ σ : Equiv.Perm (Fin l₁.length), l₂ = List.ofFn (fun i : Fin l₁.length ↦ l₁[σ i]) := by
  induction hperm with
  | nil =>
    exact ⟨Equiv.refl _, rfl⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨σ, hσ⟩
    refine ⟨liftPermCons σ, ?_⟩
    apply List.ext_getElem
    · simp [hσ]
    · intro i hi₁ hi₂
      cases i with
      | zero =>
        simp [liftPermCons]
      | succ j =>
        have hj₁ : j < l₂.length := by simp only [List.length_cons] at hi₁; omega
        have hj₂ : j < l₁.length := by
          simp only [List.length_ofFn, List.length_cons] at hi₂; omega
        simp only [List.getElem_cons_succ, List.getElem_ofFn]
        have hget : l₂[j]'hj₁ = (List.ofFn (fun k : Fin l₁.length ↦ l₁[σ k]))[j]'(by
            simp [hj₂]) := by
          simp [hσ]
        rw [hget, List.getElem_ofFn]
        change l₁[(σ ⟨j, hj₂⟩).val] = (x :: l₁)[(liftPermCons σ (Fin.succ ⟨j, hj₂⟩)).val]
        simp [liftPermCons]
  | @swap x y l =>
    let i0 : Fin (l.length + 2) := ⟨0, by omega⟩
    let i1 : Fin (l.length + 2) := ⟨1, by omega⟩
    refine ⟨Equiv.swap i0 i1, ?_⟩
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      match i with
      | 0 => simp [i0, i1, Equiv.swap_apply_left]
      | 1 => simp [i0, i1, Equiv.swap_apply_right]
      | j + 2 =>
        have hne0 : (⟨j + 2, by simp only [List.length_cons] at hi₂; omega⟩ :
            Fin (l.length + 2)) ≠ i0 := by intro h; simp [i0] at h
        have hne1 : (⟨j + 2, by simp only [List.length_cons] at hi₂; omega⟩ :
            Fin (l.length + 2)) ≠ i1 := by intro h; simp [i1] at h
        simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    rcases ih₁ with ⟨σ₁, hσ₁⟩
    rcases ih₂ with ⟨σ₂, hσ₂⟩
    have hlen : l₁.length = l₂.length := h₁₂.length_eq
    let e : Fin l₁.length ≃ Fin l₂.length := finCongr hlen
    refine ⟨e.trans (σ₂.trans (e.symm.trans σ₁)), ?_⟩
    apply List.ext_getElem
    · simp [hσ₂, hlen]
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn]
      have hi₂' : i < l₂.length := by simpa [hlen] using hi₂
      have hget3 : l₃[i] = (List.ofFn (fun k : Fin l₂.length ↦ l₂[σ₂ k]))[i]'(by
          simp [hi₂']) := by
        simp [hσ₂]
      rw [hget3, List.getElem_ofFn]
      have hidx : (σ₂ ⟨i, hi₂'⟩).val < l₁.length := by
        have := (σ₂ ⟨i, hi₂'⟩).isLt
        omega
      have hget2 : l₂[σ₂ ⟨i, hi₂'⟩] =
          (List.ofFn (fun k : Fin l₁.length ↦ l₁[σ₁ k]))[(σ₂ ⟨i, hi₂'⟩).val]'(by
            simp [hidx]) := by
        simp [hσ₁]
      rw [hget2, List.getElem_ofFn]
      rfl

/-- Equivalence between `List.Perm` order independence and the indexed permutation formulation of
equation (4) (`main.tex:75`): `A([C₁, …, Cₙ]) = A([C_{σ(1)}, …, C_{σ(n)}])` for every permutation
`σ : Equiv.Perm (Fin n)`. -/
theorem isOrderIndependent_iff_equivPerm (scheme : AttestationScheme C Pi) :
    scheme.IsOrderIndependent ↔
      ∀ (n : ℕ) (f : Fin n → C) (σ : Equiv.Perm (Fin n)),
        scheme.attest (List.ofFn f) = scheme.attest (List.ofFn (f ∘ σ)) := by
  constructor
  · intro h n f σ
    exact h _ _ (Equiv.Perm.ofFn_comp_perm σ f).symm
  · intro h l₁ l₂ hperm
    obtain ⟨σ, hσ⟩ := exists_equiv_of_perm hperm
    have h1 : l₁ = List.ofFn (fun i : Fin l₁.length ↦ l₁[i]) :=
      (List.ofFn_getElem (xs := l₁)).symm
    rw [h1, hσ]
    exact h l₁.length (fun i ↦ l₁[i]) σ

/-- Lifting any finite-set attestation scheme to lists automatically satisfies order independence
(`main.tex:73-77`, eq. (4)). -/
theorem SetAttestationScheme.isOrderIndependent_toListScheme [DecidableEq C]
    (scheme : SetAttestationScheme C Pi) : scheme.toListScheme.IsOrderIndependent := by
  intro l₁ l₂ hperm
  simp only [toListScheme_attest]
  congr 1
  ext x
  simp [hperm.mem_iff]

end ListProperties

section SetProperties

variable {C : Type u} {Pi : Type v}

/-- Completeness of a set-level attestation scheme (`main.tex:62`): every honestly generated proof
`A(S)` verifies against `S`. -/
def SetAttestationScheme.IsComplete (scheme : SetAttestationScheme C Pi) : Prop :=
  ∀ S : Finset C, scheme.verify (scheme.attest S) S = true

/-- Characterization of set-level completeness. -/
theorem SetAttestationScheme.isComplete_iff (scheme : SetAttestationScheme C Pi) :
    scheme.IsComplete ↔ ∀ S : Finset C, scheme.verify (scheme.attest S) S = true :=
  Iff.rfl

/-- Literal composability (`main.tex:67-71`, eq. (3)): for all subsets `S₁, S₂`,
`A(S₁ ∪ S₂) = A(S₁) ⊕ A(S₂)` without requiring disjointness. -/
def SetAttestationScheme.IsComposable [DecidableEq C]
    (scheme : SetAttestationScheme C Pi) (op : Pi → Pi → Pi) : Prop :=
  ∀ S₁ S₂ : Finset C, scheme.attest (S₁ ∪ S₂) = op (scheme.attest S₁) (scheme.attest S₂)

/-- Characterization of literal composability. -/
theorem SetAttestationScheme.isComposable_iff [DecidableEq C]
    (scheme : SetAttestationScheme C Pi) (op : Pi → Pi → Pi) :
    scheme.IsComposable op ↔
      ∀ S₁ S₂ : Finset C, scheme.attest (S₁ ∪ S₂) = op (scheme.attest S₁) (scheme.attest S₂) :=
  Iff.rfl

/-- Sharp disjoint composability (`main.tex:67-71`, eq. (3)): for disjoint component sets
`S₁, S₂`, `A(S₁ ∪ S₂) = A(S₁) ⊕ A(S₂)`. This is the sharp form satisfied by non-idempotent
cryptographic aggregations such as BLS multi-signatures. -/
def SetAttestationScheme.IsDisjointlyComposable [DecidableEq C]
    (scheme : SetAttestationScheme C Pi) (op : Pi → Pi → Pi) : Prop :=
  ∀ S₁ S₂ : Finset C, Disjoint S₁ S₂ →
    scheme.attest (S₁ ∪ S₂) = op (scheme.attest S₁) (scheme.attest S₂)

/-- Characterization of disjoint composability. -/
theorem SetAttestationScheme.isDisjointlyComposable_iff [DecidableEq C]
    (scheme : SetAttestationScheme C Pi) (op : Pi → Pi → Pi) :
    scheme.IsDisjointlyComposable op ↔
      ∀ S₁ S₂ : Finset C, Disjoint S₁ S₂ →
        scheme.attest (S₁ ∪ S₂) = op (scheme.attest S₁) (scheme.attest S₂) :=
  Iff.rfl

/-- Transitivity (`main.tex:79-83`, eq. (5)): if an extended system `S' = S ∪ S₃` has a valid
attestation proof, then the subsystem `S` also has a valid attestation proof. -/
def SetAttestationScheme.IsTransitive [DecidableEq C]
    (scheme : SetAttestationScheme C Pi) : Prop :=
  ∀ S S₃ : Finset C,
    scheme.verify (scheme.attest (S ∪ S₃)) (S ∪ S₃) = true →
      scheme.verify (scheme.attest S) S = true

/-- Determinism (`main.tex:85-89`, eq. (6)): equal component sets produce identical proofs. -/
def SetAttestationScheme.IsDeterministic (scheme : SetAttestationScheme C Pi) : Prop :=
  ∀ S₁ S₂ : Finset C, S₁ = S₂ → scheme.attest S₁ = scheme.attest S₂

/-- Literal incremental inclusion (`main.tex:91-95`, eq. (7)): adding any component `c` satisfies
`A(S ∪ {c}) = A(S) ⊕ A({c})`. -/
def SetAttestationScheme.HasInclusion [DecidableEq C]
    (scheme : SetAttestationScheme C Pi) (op : Pi → Pi → Pi) : Prop :=
  ∀ (S : Finset C) (c : C),
    scheme.attest (insert c S) = op (scheme.attest S) (scheme.attest {c})

/-- Fresh incremental inclusion (`main.tex:91-95`, eq. (7)): introducing a new component `c ∉ S`
satisfies `A(S ∪ {c}) = A(S) ⊕ A({c})`. -/
def SetAttestationScheme.HasFreshInclusion [DecidableEq C]
    (scheme : SetAttestationScheme C Pi) (op : Pi → Pi → Pi) : Prop :=
  ∀ (S : Finset C) (c : C), c ∉ S →
    scheme.attest (insert c S) = op (scheme.attest S) (scheme.attest {c})

/-- Characterization of fresh incremental inclusion. -/
theorem SetAttestationScheme.hasFreshInclusion_iff [DecidableEq C]
    (scheme : SetAttestationScheme C Pi) (op : Pi → Pi → Pi) :
    scheme.HasFreshInclusion op ↔
      ∀ (S : Finset C) (c : C), c ∉ S →
        scheme.attest (insert c S) = op (scheme.attest S) (scheme.attest {c}) :=
  Iff.rfl

/-- Direct incremental update (`main.tex:91-97, 207-229`): adding a fresh component `c ∉ S`
updates the proof via a component-update operator `add : Pi → C → Pi` without re-attesting `S`.
This captures accumulator constructions (`AccAdd`). -/
def SetAttestationScheme.HasIncrementalUpdate [DecidableEq C]
    (scheme : SetAttestationScheme C Pi) (add : Pi → C → Pi) : Prop :=
  ∀ (S : Finset C) (c : C), c ∉ S →
    scheme.attest (insert c S) = add (scheme.attest S) c

/-- Characterization of direct incremental update. -/
theorem SetAttestationScheme.hasIncrementalUpdate_iff [DecidableEq C]
    (scheme : SetAttestationScheme C Pi) (add : Pi → C → Pi) :
    scheme.HasIncrementalUpdate add ↔
      ∀ (S : Finset C) (c : C), c ∉ S →
        scheme.attest (insert c S) = add (scheme.attest S) c :=
  Iff.rfl

/-- Every pure `SetAttestationScheme` satisfies determinism (`main.tex:85-89`, eq. (6)). -/
theorem SetAttestationScheme.isDeterministic (scheme : SetAttestationScheme C Pi) :
    scheme.IsDeterministic := by
  intro S₁ S₂ h
  rw [h]

/-- Completeness implies transitivity (`main.tex:79-83`, eq. (5)). -/
theorem SetAttestationScheme.isTransitive_of_isComplete [DecidableEq C]
    {scheme : SetAttestationScheme C Pi} (hcomp : scheme.IsComplete) :
    scheme.IsTransitive := by
  intro S _ _
  exact hcomp S

/-- Literal composability (eq. (3)) implies disjoint composability. -/
theorem SetAttestationScheme.isDisjointlyComposable_of_isComposable [DecidableEq C]
    {scheme : SetAttestationScheme C Pi} {op : Pi → Pi → Pi}
    (h : scheme.IsComposable op) : scheme.IsDisjointlyComposable op :=
  fun S₁ S₂ _ ↦ h S₁ S₂

/-- Literal composability (eq. (3)) implies literal inclusion (eq. (7)). -/
theorem SetAttestationScheme.hasInclusion_of_isComposable [DecidableEq C]
    {scheme : SetAttestationScheme C Pi} {op : Pi → Pi → Pi}
    (h : scheme.IsComposable op) : scheme.HasInclusion op := by
  intro S c
  have hins : insert c S = S ∪ {c} := by ext x; simp [or_comm]
  rw [hins]
  exact h S {c}

/-- Disjoint composability implies fresh inclusion (`c ∉ S`, eq. (7)). -/
theorem SetAttestationScheme.hasFreshInclusion_of_isDisjointlyComposable [DecidableEq C]
    {scheme : SetAttestationScheme C Pi} {op : Pi → Pi → Pi}
    (h : scheme.IsDisjointlyComposable op) : scheme.HasFreshInclusion op := by
  intro S c hc
  have hins : insert c S = S ∪ {c} := by ext x; simp [or_comm]
  rw [hins]
  exact h S {c} (Finset.disjoint_singleton_right.mpr hc)

/-- Fresh inclusion implies direct incremental update with `add π c = op π (A {c})`. -/
theorem SetAttestationScheme.hasIncrementalUpdate_of_hasFreshInclusion [DecidableEq C]
    {scheme : SetAttestationScheme C Pi} {op : Pi → Pi → Pi}
    (h : scheme.HasFreshInclusion op) :
    scheme.HasIncrementalUpdate (fun pi c ↦ op pi (scheme.attest {c})) :=
  h

/-! ### Algebraic Consequences of Literal Composability (eq. (3)) -/

/-- Literal composability (eq. (3)) over all finite sets forces the aggregation operator `⊕` to
be idempotent on every attestation proof `A(S)`. -/
theorem composable_op_idempotent [DecidableEq C] {scheme : SetAttestationScheme C Pi}
    {op : Pi → Pi → Pi} (h : scheme.IsComposable op) (S : Finset C) :
    op (scheme.attest S) (scheme.attest S) = scheme.attest S := by
  have hS := h S S
  rw [Finset.union_idempotent] at hS
  exact hS.symm

/-- Literal composability (eq. (3)) forces `⊕` to be commutative on `Set.range A`. -/
theorem composable_op_comm [DecidableEq C] {scheme : SetAttestationScheme C Pi}
    {op : Pi → Pi → Pi} (h : scheme.IsComposable op) (S₁ S₂ : Finset C) :
    op (scheme.attest S₁) (scheme.attest S₂) = op (scheme.attest S₂) (scheme.attest S₁) := by
  rw [← h S₁ S₂, Finset.union_comm, h S₂ S₁]

/-- Literal composability (eq. (3)) forces `⊕` to be associative on `Set.range A`. -/
theorem composable_op_assoc [DecidableEq C] {scheme : SetAttestationScheme C Pi}
    {op : Pi → Pi → Pi} (h : scheme.IsComposable op) (S₁ S₂ S₃ : Finset C) :
    op (op (scheme.attest S₁) (scheme.attest S₂)) (scheme.attest S₃) =
      op (scheme.attest S₁) (op (scheme.attest S₂) (scheme.attest S₃)) := by
  rw [← h S₁ S₂, ← h (S₁ ∪ S₂) S₃, Finset.union_assoc, h S₁ (S₂ ∪ S₃), h S₂ S₃]

/-- Obstruction theorem (`## Formalization Notes` for eq. (3), `main.tex:69`): if `⊕` fails
idempotence on some `A(S)` (as occurs in every non-trivial group-addition aggregation such as BLS
multi-signatures), then literal overlapping composability `IsComposable` cannot hold. -/
theorem not_isComposable_of_non_idempotent [DecidableEq C]
    {scheme : SetAttestationScheme C Pi} {op : Pi → Pi → Pi} {S : Finset C}
    (hne : op (scheme.attest S) (scheme.attest S) ≠ scheme.attest S) :
    ¬ scheme.IsComposable op :=
  fun h ↦ hne (composable_op_idempotent h S)

/-- Converse reconstruction: if `scheme` has fresh inclusion under an associative operator `op`
with `scheme.attest ∅` as a right identity on proofs, then `scheme` is disjointly composable. -/
theorem isDisjointlyComposable_of_hasFreshInclusion [DecidableEq C]
    {scheme : SetAttestationScheme C Pi} {op : Pi → Pi → Pi}
    (hinc : scheme.HasFreshInclusion op)
    (hassoc : ∀ a b c : Pi, op (op a b) c = op a (op b c))
    (hright : ∀ a : Pi, op a (scheme.attest ∅) = a) :
    scheme.IsDisjointlyComposable op := by
  intro S₁ S₂ hdisj
  induction S₂ using Finset.induction_on with
  | empty =>
    have he : S₁ ∪ ∅ = S₁ := by ext x; simp
    rw [he, hright]
  | @insert x s hx ih =>
    have hdisj_s : Disjoint S₁ s :=
      Disjoint.mono_right (Finset.subset_insert x s) hdisj
    have hxS₁ : x ∉ S₁ :=
      Finset.disjoint_right.mp hdisj (Finset.mem_insert_self x s)
    have hxU : x ∉ S₁ ∪ s := by
      simp [hxS₁, hx]
    have hins : S₁ ∪ insert x s = insert x (S₁ ∪ s) := by ext y; simp [or_left_comm]
    rw [hins, hinc (S₁ ∪ s) x hxU, ih hdisj_s, hinc s x hx, hassoc]

/-! ### Section V: LLM Multi-Subsystem Composition and Runtime Incremental Attestation -/

/-- Four-subsystem LLM attestation composition (`main.tex:336`, Section V.A): for pairwise disjoint
component sets covering execution environment (`S_env`), hardware (`S_hw`), model weights
(`S_model`), and software libraries (`S_lib`), a disjointly composable scheme aggregates their
individual proofs into a single system attestation proof. -/
theorem llm_attestation_compose [DecidableEq C] {scheme : SetAttestationScheme C Pi}
    {op : Pi → Pi → Pi} (hcomp : scheme.IsDisjointlyComposable op)
    {S_env S_hw S_model S_lib : Finset C}
    (h12 : Disjoint S_env S_hw)
    (h13 : Disjoint S_env S_model) (h23 : Disjoint S_hw S_model)
    (h14 : Disjoint S_env S_lib) (h24 : Disjoint S_hw S_lib) (h34 : Disjoint S_model S_lib) :
    scheme.attest (S_env ∪ S_hw ∪ S_model ∪ S_lib) =
      op (op (op (scheme.attest S_env) (scheme.attest S_hw)) (scheme.attest S_model))
        (scheme.attest S_lib) := by
  have hd12_3 : Disjoint (S_env ∪ S_hw) S_model := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
  have hd123_4 : Disjoint (S_env ∪ S_hw ∪ S_model) S_lib :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩
  rw [hcomp (S_env ∪ S_hw ∪ S_model) S_lib hd123_4,
    hcomp (S_env ∪ S_hw) S_model hd12_3, hcomp S_env S_hw h12]

/-- Single-step incremental update (`main.tex:340-391`, Figure 3: `π' = π₀ ⊕ π₄`): adding a new
component `c₄ ∉ S₀` composes the initial proof `π₀ = A(S₀)` with `π₄ = A({c₄})` and remains valid
without re-attesting `S₀`. -/
theorem fig3_incremental_step [DecidableEq C] {scheme : SetAttestationScheme C Pi}
    {op : Pi → Pi → Pi} (hinc : scheme.HasFreshInclusion op) (hcomp : scheme.IsComplete)
    {S₀ : Finset C} {c₄ : C} (hc₄ : c₄ ∉ S₀) :
    let pi0 := scheme.attest S₀
    let pi4 := scheme.attest {c₄}
    let pi' := op pi0 pi4
    pi' = scheme.attest (insert c₄ S₀) ∧ scheme.verify pi' (insert c₄ S₀) = true := by
  have heq : op (scheme.attest S₀) (scheme.attest {c₄}) = scheme.attest (insert c₄ S₀) :=
    (hinc S₀ c₄ hc₄).symm
  exact ⟨heq, heq ▸ hcomp (insert c₄ S₀)⟩

/-- Multi-step runtime incremental attestation via direct update `add` (`main.tex:97, 340-391`):
folding a list of pairwise distinct fresh component updates onto `A(S₀)` produces the exact proof
for `S₀ ∪ updates.toFinset`. -/
theorem incremental_update_foldl [DecidableEq C] {scheme : SetAttestationScheme C Pi}
    {add : Pi → C → Pi} (hupd : scheme.HasIncrementalUpdate add)
    (S₀ : Finset C) (updates : List C) (hnodup : updates.Nodup)
    (hfresh : ∀ c ∈ updates, c ∉ S₀) :
    updates.foldl add (scheme.attest S₀) = scheme.attest (S₀ ∪ updates.toFinset) := by
  induction updates generalizing S₀ with
  | nil =>
    simp
  | cons c cs ih =>
    rw [List.nodup_cons] at hnodup
    have hcS₀ : c ∉ S₀ := hfresh c (List.mem_cons_self ..)
    have hfresh' : ∀ x ∈ cs, x ∉ insert c S₀ := by
      intro x hx
      rw [Finset.mem_insert]
      push Not
      exact ⟨fun hxc ↦ hnodup.1 (hxc ▸ hx), hfresh x (List.mem_cons_of_mem c hx)⟩
    simp only [List.foldl_cons, List.toFinset_cons]
    have hu : insert c S₀ ∪ cs.toFinset = S₀ ∪ insert c cs.toFinset := by
      ext y
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [← hupd S₀ c hcS₀, ih (insert c S₀) hnodup.2 hfresh', hu]

/-- Multi-step runtime incremental attestation via aggregation `⊕` (`main.tex:97, 340-391`):
composing `A(S₀)` iteratively with singleton proofs `A({c})` yields `A(S₀ ∪ updates.toFinset)`. -/
theorem incremental_attestation_foldl [DecidableEq C] {scheme : SetAttestationScheme C Pi}
    {op : Pi → Pi → Pi} (hinc : scheme.HasFreshInclusion op)
    (S₀ : Finset C) (updates : List C) (hnodup : updates.Nodup)
    (hfresh : ∀ c ∈ updates, c ∉ S₀) :
    updates.foldl (fun acc c ↦ op acc (scheme.attest {c})) (scheme.attest S₀) =
      scheme.attest (S₀ ∪ updates.toFinset) :=
  incremental_update_foldl (scheme.hasIncrementalUpdate_of_hasFreshInclusion hinc)
    S₀ updates hnodup hfresh

/-- End-to-end validity of runtime incremental attestation (`main.tex:97, 340-391`): the
incrementally composed proof verifies against the updated component set `S₀ ∪ updates.toFinset`. -/
theorem incremental_attestation_valid [DecidableEq C] {scheme : SetAttestationScheme C Pi}
    {op : Pi → Pi → Pi} (hinc : scheme.HasFreshInclusion op) (hcomp : scheme.IsComplete)
    (S₀ : Finset C) (updates : List C) (hnodup : updates.Nodup)
    (hfresh : ∀ c ∈ updates, c ∉ S₀) :
    scheme.verify
      (updates.foldl (fun acc c ↦ op acc (scheme.attest {c})) (scheme.attest S₀))
      (S₀ ∪ updates.toFinset) = true := by
  rw [incremental_attestation_foldl hinc S₀ updates hnodup hfresh]
  exact hcomp (S₀ ∪ updates.toFinset)

end SetProperties

/-! ### Unconditional Non-Vacuity Witness -/

/-- Canonical finite-set witness scheme (`A(S) = S`, `V(π, S) = (π == S)`, `⊕ = ∪`) proving joint
satisfiability of all Section II properties simultaneously on a non-degenerate four-component
domain. -/
private def finsetWitnessScheme : SetAttestationScheme ℕ (Finset ℕ) where
  attest S := S
  verify pi S := decide (pi = S)

/-- Unconditional joint non-vacuity of the Section II foundations: there exists a non-degenerate
attestation scheme on `ℕ` (distinguishing distinct four-component configurations) that
simultaneously satisfies completeness, literal composability, order independence, transitivity,
determinism, and inclusion. -/
theorem foundations_nonvacuity :
    ∃ (scheme : SetAttestationScheme ℕ (Finset ℕ)) (op : Finset ℕ → Finset ℕ → Finset ℕ),
      scheme.IsComplete ∧
      scheme.IsComposable op ∧
      scheme.toListScheme.IsOrderIndependent ∧
      scheme.IsTransitive ∧
      scheme.IsDeterministic ∧
      scheme.HasInclusion op ∧
      scheme.attest {0, 1, 2, 3} ≠ scheme.attest {0, 1, 2, 4} := by
  refine ⟨finsetWitnessScheme, (· ∪ ·), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S
    simp [finsetWitnessScheme]
  · intro S₁ S₂
    rfl
  · exact finsetWitnessScheme.isOrderIndependent_toListScheme
  · exact SetAttestationScheme.isTransitive_of_isComplete (fun S ↦ by simp [finsetWitnessScheme])
  · exact finsetWitnessScheme.isDeterministic
  · intro S c
    ext x
    simp [finsetWitnessScheme, or_comm]
  · decide

end Papers.arxiv_2603_02451
