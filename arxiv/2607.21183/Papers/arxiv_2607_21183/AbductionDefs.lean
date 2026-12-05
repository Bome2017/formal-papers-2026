module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schmidt, Mohamed Maizia, Victor
   Lagerkvist, Johannes K. Fichte, "Representative Sets in Propositional Abduction",
   arXiv:2607.21183, https://arxiv.org/abs/2607.21183, DOI: https://doi.org/10.4204/EPTCS.450.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21183.BooleanRelations
public import Papers.arxiv_2607_21183.CoveringRadius
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.PolyTime.CSP.Gadget
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Propositional Abduction, Representative Sets, Running Examples, and Base Reductions

This module defines the propositional abduction problem `ABD(Γ)`, the representative explanation
problem `RepABD(Γ)`, its subset-minimal variant `RepABDsub(Γ)`, and the concrete clausal
languages `EP⁻` (`EPNegRel`) and `EN⁻` (`ENPosRel`). It also verifies the paper's running
medical-diagnosis examples (Section 2.3 `ex:running`, Section 3 Example), and proves
**Lemma 3.3**, **Lemma 4.3**, and
**Lemma 4.8** of `arXiv:2607.21183`.

## Main definitions

- `AbductionInstance`, `encAbductionInstance`, `IsExplanation`, `IsMinExplanation`, `ABD`.
- `RepABDInstance`, `encRepABDInstance`, `RepABD`, `RepABDsub`.
- `paramK`, `paramH`, `paramM`, `paramS`: the four parameters studied in Section 5.
- `EPNegRel`, `epNegArity`, `epNegSem`; `ENPosRel`, `enPosArity`, `enPosSem`.

## Main results

- `example_running_explanations`, `example_representative_sets`: verification of Example 2.2
  (`ex:running`) and Example 3.1.
- `lemma_baseIndneq`: Lemma 3.3, preserving all four parameters.
- `lemma_ABD_to_RepABD`: Lemma 4.3.
- `lemma_ABD_to_RepABDsub`: Lemma 4.8.
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

private theorem getD_eq_getElem_of_lt {α : Type*} {l : List α} {i : ℕ} {d : α}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem toFinset_map_eq_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (g : α → β) : (l.map g).toFinset = l.toFinset.image g := by
  ext y; simp

private theorem symmDiff_image_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (s t : Finset α) :
    symmDiff (s.image g) (t.image g) = (symmDiff s t).image g := by
  ext y
  simp only [Finset.mem_symmDiff, Finset.mem_image]
  constructor
  · rintro (⟨⟨a, ha, rfl⟩, hnt⟩ | ⟨⟨a, ha, rfl⟩, hns⟩)
    · exact ⟨a, Or.inl ⟨ha, fun ht => hnt ⟨a, ht, rfl⟩⟩, rfl⟩
    · exact ⟨a, Or.inr ⟨ha, fun hs => hns ⟨a, hs, rfl⟩⟩, rfl⟩
  · rintro ⟨a, (⟨ha, hnt⟩ | ⟨ha, hns⟩), rfl⟩
    · exact Or.inl ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ => hnt (hg hba ▸ hb)⟩
    · exact Or.inr ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ => hns (hg hba ▸ hb)⟩

/-! ### Propositional Abduction and Representative Explanation Instances -/

/-- An instance `I = (KB, H, M)` of the positive propositional abduction problem `ABD(Γ)`. -/
@[ext]
structure AbductionInstance (Rel : Type) where
  /-- The knowledge base (conjunctive `Γ`-formula). -/
  kb : CSP Rel ℕ
  /-- The set of hypotheses (represented as a list of variable indices). -/
  H : List ℕ
  /-- The set of manifestations (represented as a list of variable indices). -/
  M : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `AbductionInstance`. -/
def encAbductionInstance {Rel : Type} (encRel : Rel ↪ List Bool) :
    AbductionInstance Rel ↪ List Bool :=
  Function.Embedding.trans
    ⟨fun I => ((I.kb, I.H), I.M),
     fun I₁ I₂ h => by
       cases I₁; cases I₂; simp only [Prod.mk.injEq] at h
       obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl⟩
    (encPair (encPair (encCSP encRel encNat) (encList encNat)) (encList encNat))

/-- Well-formedness of an abduction instance: `kb` satisfies exact arities and `H, M ⊆ var(kb)`. -/
@[expose]
def AbductionInstance.WellFormed {Rel : Type} (arity : Rel →
    ℕ) (I : AbductionInstance Rel) : Prop :=
  I.kb.WellFormed arity ∧ (∀ x ∈ I.H, x ∈ I.kb.vars) ∧ (∀ x ∈ I.M, x ∈ I.kb.vars)

/-- A subset `E ⊆ H` is a positive explanation for `I = (KB, H, M)` iff `KB ∧ E` is satisfiable
and `KB ∧ E ⊨ M`. -/
@[expose]
def IsExplanation {Rel : Type} (sem : Rel → List Bool → Bool) (I : AbductionInstance Rel)
    (E : Finset ℕ) : Prop :=
  E ⊆ I.H.toFinset ∧
  (∃ σ : ℕ → Bool, I.kb.eval sem σ = true ∧ ∀ x ∈ E, σ x = true) ∧
  (∀ σ : ℕ → Bool, I.kb.eval sem σ = true → (∀ x ∈ E, σ x = true) → ∀ m ∈ I.M, σ m = true)

/-- Characterization of `IsExplanation`. -/
theorem isExplanation_iff {Rel : Type} (sem : Rel → List Bool → Bool) (I : AbductionInstance Rel)
    (E : Finset ℕ) :
    IsExplanation sem I E ↔
      E ⊆ I.H.toFinset ∧
      (∃ σ : ℕ → Bool, I.kb.eval sem σ = true ∧ ∀ x ∈ E, σ x = true) ∧
      (∀ σ : ℕ → Bool, I.kb.eval sem σ = true → (∀ x ∈ E, σ x = true) → ∀ m ∈ I.M, σ m = true) :=
  Iff.rfl

/-- A positive explanation `E` is subset-minimal if no proper subset `E' ⊂ E` is an explanation. -/
@[expose]
def IsMinExplanation {Rel : Type} (sem : Rel → List Bool → Bool) (I : AbductionInstance Rel)
    (E : Finset ℕ) : Prop :=
  IsExplanation sem I E ∧ ∀ E' : Finset ℕ, E' ⊂ E → ¬ IsExplanation sem I E'

/-- Characterization of `IsMinExplanation`. -/
theorem isMinExplanation_iff {Rel : Type} (sem : Rel → List Bool → Bool) (I : AbductionInstance Rel)
    (E : Finset ℕ) :
    IsMinExplanation sem I E ↔
      IsExplanation sem I E ∧ ∀ E' : Finset ℕ, E' ⊂ E → ¬ IsExplanation sem I E' := Iff.rfl

/-- The positive propositional abduction problem `ABD(Γ)`: does a well-formed instance admit at
least one explanation? -/
@[expose]
def ABD {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    Set (AbductionInstance Rel) :=
  {I | I.WellFormed arity ∧ ∃ E : Finset ℕ, IsExplanation sem I E}

/-- Symmetric difference cardinality `|E₁ Δ E₂|` on finite sets of variables. -/
@[expose]
def symmDiffCard (E₁ E₂ : Finset ℕ) : ℕ :=
  (symmDiff E₁ E₂).card

/-- Formula for `symmDiffCard`. -/
theorem symmDiffCard_eq (E₁ E₂ : Finset ℕ) : symmDiffCard E₁ E₂ = (symmDiff E₁ E₂).card := rfl

/-- Computable symmetric difference cardinality on lists of variables (equal to `symmDiffCard`
on `toFinset`). -/
@[expose]
def symmDiffCardList (E₁ E₂ : List ℕ) : ℕ :=
  (E₁.dedup.countP fun x => !E₂.contains x) + (E₂.dedup.countP fun x => !E₁.contains x)

/-- `symmDiffCardList` agrees with `symmDiffCard` on `toFinset`. -/
theorem symmDiffCardList_eq (E₁ E₂ : List ℕ) :
    symmDiffCardList E₁ E₂ = symmDiffCard E₁.toFinset E₂.toFinset := by
  classical
  have hdisj : Disjoint (E₁.toFinset \ E₂.toFinset) (E₂.toFinset \ E₁.toFinset) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  simp only [symmDiffCardList, symmDiffCard, symmDiff_def,
    Finset.card_union_of_disjoint hdisj]
  have h1 : (E₁.dedup.countP fun x => !E₂.contains x) = (E₁.toFinset \ E₂.toFinset).card := by
    rw [List.countP_eq_length_filter]
    have hnd : (E₁.dedup.filter fun x => !E₂.contains x).Nodup :=
      (List.nodup_dedup E₁).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext x
    simp [List.mem_toFinset]
  have h2 : (E₂.dedup.countP fun x => !E₁.contains x) = (E₂.toFinset \ E₁.toFinset).card := by
    rw [List.countP_eq_length_filter]
    have hnd : (E₂.dedup.filter fun x => !E₁.contains x).Nodup :=
      (List.nodup_dedup E₂).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext x
    simp [List.mem_toFinset]
  rw [h1, h2]

/-- An instance `(KB, H, M, S, k)` of `RepABD(Γ)` and `RepABDsub(Γ)`. -/
@[ext]
structure RepABDInstance (Rel : Type) where
  /-- Knowledge base. -/
  kb : CSP Rel ℕ
  /-- Hypotheses. -/
  H : List ℕ
  /-- Manifestations. -/
  M : List ℕ
  /-- Candidate representative set of explanations. -/
  S : List (List ℕ)
  /-- Hamming distance threshold `k ≥ 1`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Underlying `AbductionInstance` of a `RepABDInstance`. -/
@[expose]
def RepABDInstance.toAbduction {Rel : Type} (x : RepABDInstance Rel) : AbductionInstance Rel :=
  ⟨x.kb, x.H, x.M⟩

/-- Knowledge-base projection of `RepABDInstance.toAbduction`. -/
theorem RepABDInstance.toAbduction_kb {Rel : Type} (x : RepABDInstance Rel) :
    x.toAbduction.kb = x.kb := rfl

/-- Hypotheses projection of `RepABDInstance.toAbduction`. -/
theorem RepABDInstance.toAbduction_H {Rel : Type} (x : RepABDInstance Rel) :
    x.toAbduction.H = x.H := rfl

/-- Manifestations projection of `RepABDInstance.toAbduction`. -/
theorem RepABDInstance.toAbduction_M {Rel : Type} (x : RepABDInstance Rel) :
    x.toAbduction.M = x.M := rfl

/-- Binary encoding of `RepABDInstance`. -/
def encRepABDInstance {Rel : Type} (encRel : Rel ↪ List Bool) :
    RepABDInstance Rel ↪ List Bool :=
  Function.Embedding.trans
    ⟨fun x => (((x.kb, x.H), x.M), (x.S, x.k)),
     fun x₁ x₂ h => by
       cases x₁; cases x₂; simp only [Prod.mk.injEq] at h
       obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩⟩ := h; rfl⟩
    (encPair
      (encPair (encPair (encCSP encRel encNat) (encList encNat)) (encList encNat))
      (encPair (encList (encList encNat)) encNat))

/-- Definitional equation for `encRepABDInstance`. -/
theorem encRepABDInstance_apply {Rel : Type} (encRel : Rel ↪ List Bool) (x : RepABDInstance Rel) :
    encRepABDInstance encRel x =
      encPair
        (encPair (encPair (encCSP encRel encNat) (encList encNat)) (encList encNat))
        (encPair (encList (encList encNat)) encNat)
        (((x.kb, x.H), x.M), (x.S, x.k)) := by
  rfl

/-- Well-formedness of a `RepABDInstance`: underlying abduction instance is well-formed,
`1 ≤ k`, and every `E ∈ S` is a subset of `H`. -/
@[expose]
def RepABDInstance.WellFormed {Rel : Type} (arity : Rel → ℕ) (x : RepABDInstance Rel) : Prop :=
  x.toAbduction.WellFormed arity ∧ 1 ≤ x.k ∧ ∀ E ∈ x.S, ∀ v ∈ E, v ∈ x.H

/-- `RepABD(Γ)`: given `S ⊆ E(I)` and `k ≥ 1`, is every explanation of `I = (KB, H, M)` within
Hamming distance `k` of at least one element of `S`? -/
@[expose]
def RepABD {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    Set (RepABDInstance Rel) :=
  {x | x.WellFormed arity ∧
    (∀ E' ∈ x.S, IsExplanation sem x.toAbduction E'.toFinset) ∧
    ∀ E : Finset ℕ, IsExplanation sem x.toAbduction E →
      ∃ E' ∈ x.S, symmDiffCard E E'.toFinset ≤ x.k}

/-- Membership characterization for `RepABD`. -/
theorem mem_RepABD_iff {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {x : RepABDInstance Rel} :
    x ∈ RepABD arity sem ↔
      x.WellFormed arity ∧
      (∀ E' ∈ x.S, IsExplanation sem x.toAbduction E'.toFinset) ∧
      ∀ E : Finset ℕ, IsExplanation sem x.toAbduction E →
        ∃ E' ∈ x.S, symmDiffCard E E'.toFinset ≤ x.k := Iff.rfl

/-- `RepABDsub(Γ)`: given `S ⊆ E_M(I)` and `k ≥ 1`, is every subset-minimal explanation of
`I = (KB, H, M)` within Hamming distance `k` of at least one element of `S`? -/
@[expose]
def RepABDsub {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    Set (RepABDInstance Rel) :=
  {x | x.WellFormed arity ∧
    (∀ E' ∈ x.S, IsMinExplanation sem x.toAbduction E'.toFinset) ∧
    ∀ E : Finset ℕ, IsMinExplanation sem x.toAbduction E →
      ∃ E' ∈ x.S, symmDiffCard E E'.toFinset ≤ x.k}

/-- Membership characterization for `RepABDsub`. -/
theorem mem_RepABDsub_iff {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {x : RepABDInstance Rel} :
    x ∈ RepABDsub arity sem ↔
      x.WellFormed arity ∧
      (∀ E' ∈ x.S, IsMinExplanation sem x.toAbduction E'.toFinset) ∧
      ∀ E : Finset ℕ, IsMinExplanation sem x.toAbduction E →
        ∃ E' ∈ x.S, symmDiffCard E E'.toFinset ≤ x.k := Iff.rfl

/-- Parameter `k` of `p-RepABD(Γ, k)`. -/
@[expose] def paramK {Rel : Type} (x : RepABDInstance Rel) : ℕ := x.k
/-- Formula for `paramK`. -/
theorem paramK_eq {Rel : Type} (x : RepABDInstance Rel) : paramK x = x.k := rfl

/-- Parameter `|H|` (number of distinct hypotheses) of `p-RepABD(Γ, |H|)`. -/
@[expose] def paramH {Rel : Type} (x : RepABDInstance Rel) : ℕ := x.H.dedup.length
/-- Formula for `paramH`. -/
theorem paramH_eq {Rel : Type} (x : RepABDInstance Rel) : paramH x = x.H.dedup.length := rfl

/-- Parameter `|M|` (number of distinct manifestations) of `p-RepABD(Γ, |M|)`. -/
@[expose] def paramM {Rel : Type} (x : RepABDInstance Rel) : ℕ := x.M.dedup.length
/-- Formula for `paramM`. -/
theorem paramM_eq {Rel : Type} (x : RepABDInstance Rel) : paramM x = x.M.dedup.length := rfl

/-- Parameter `|S|` (size of the candidate set) of `p-RepABD(Γ, |S|)`. -/
@[expose] def paramS {Rel : Type} (x : RepABDInstance Rel) : ℕ := x.S.length
/-- Formula for `paramS`. -/
theorem paramS_eq {Rel : Type} (x : RepABDInstance Rel) : paramS x = x.S.length := rfl

/-! ### Polynomial-time helpers for `AbductionInstance` and `RepABDInstance` -/

theorem encAbductionInstance_kb_polyTime {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun I : AbductionInstance Rel => I.kb)
      (encAbductionInstance encRel) (encCSP encRel encNat) :=
  ((fst _ _).comp (fst _ _)).comp (of_eq (f := fun I : AbductionInstance Rel =>
    ((I.kb, I.H), I.M)) fun _ => rfl)

theorem encAbductionInstance_H_polyTime {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun I : AbductionInstance Rel => I.H)
      (encAbductionInstance encRel) (encList encNat) :=
  ((snd _ _).comp (fst _ _)).comp (of_eq (f := fun I : AbductionInstance Rel =>
    ((I.kb, I.H), I.M)) fun _ => rfl)

theorem encAbductionInstance_M_polyTime {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun I : AbductionInstance Rel => I.M)
      (encAbductionInstance encRel) (encList encNat) :=
  (snd _ _).comp (of_eq (f := fun I : AbductionInstance Rel =>
    ((I.kb, I.H), I.M)) fun _ => rfl)

theorem encAbductionInstance_mk_polyTime {Rel : Type} {γ : Type} {encIn : γ ↪ List Bool}
    (encRel : Rel ↪ List Bool) {kb : γ → CSP Rel ℕ} {H M : γ → List ℕ}
    (hkb : ComputableInPolyTime kb encIn (encCSP encRel encNat))
    (hH : ComputableInPolyTime H encIn (encList encNat))
    (hM : ComputableInPolyTime M encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (⟨kb x, H x, M x⟩ : AbductionInstance Rel))
      encIn (encAbductionInstance encRel) :=
  (of_eq (f := fun p : (CSP Rel ℕ × List ℕ) × List ℕ =>
    (⟨p.1.1, p.1.2, p.2⟩ : AbductionInstance Rel)) fun _ => rfl).comp ((hkb.prod hH).prod hM)

theorem encRepABDInstance_kb_polyTime {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun x : RepABDInstance Rel => x.kb)
      (encRepABDInstance encRel) (encCSP encRel encNat) :=
  (((fst _ _).comp (fst _ _)).comp (fst _ _)).comp (of_eq (f := fun x : RepABDInstance Rel =>
    (((x.kb, x.H), x.M), (x.S, x.k))) fun _ => rfl)

theorem encRepABDInstance_H_polyTime {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun x : RepABDInstance Rel => x.H)
      (encRepABDInstance encRel) (encList encNat) :=
  (((snd _ _).comp (fst _ _)).comp (fst _ _)).comp (of_eq (f := fun x : RepABDInstance Rel =>
    (((x.kb, x.H), x.M), (x.S, x.k))) fun _ => rfl)

theorem encRepABDInstance_M_polyTime {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun x : RepABDInstance Rel => x.M)
      (encRepABDInstance encRel) (encList encNat) :=
  ((snd _ _).comp (fst _ _)).comp (of_eq (f := fun x : RepABDInstance Rel =>
    (((x.kb, x.H), x.M), (x.S, x.k))) fun _ => rfl)

theorem encRepABDInstance_S_polyTime {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun x : RepABDInstance Rel => x.S)
      (encRepABDInstance encRel) (encList (encList encNat)) :=
  ((fst _ _).comp (snd _ _)).comp (of_eq (f := fun x : RepABDInstance Rel =>
    (((x.kb, x.H), x.M), (x.S, x.k))) fun _ => rfl)

theorem encRepABDInstance_k_polyTime {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun x : RepABDInstance Rel => x.k)
      (encRepABDInstance encRel) encNat :=
  ((snd _ _).comp (snd _ _)).comp (of_eq (f := fun x : RepABDInstance Rel =>
    (((x.kb, x.H), x.M), (x.S, x.k))) fun _ => rfl)

theorem encRepABDInstance_mk_polyTime {Rel : Type} {γ : Type} {encIn : γ ↪ List Bool}
    (encRel : Rel ↪ List Bool) {kb : γ → CSP Rel ℕ} {H M : γ → List ℕ}
    {S : γ → List (List ℕ)} {k : γ → ℕ}
    (hkb : ComputableInPolyTime kb encIn (encCSP encRel encNat))
    (hH : ComputableInPolyTime H encIn (encList encNat))
    (hM : ComputableInPolyTime M encIn (encList encNat))
    (hS : ComputableInPolyTime S encIn (encList (encList encNat)))
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (⟨kb x, H x, M x, S x, k x⟩ : RepABDInstance Rel))
      encIn (encRepABDInstance encRel) :=
  (of_eq (f := fun p : ((CSP Rel ℕ × List ℕ) × List ℕ) × (List (List ℕ) × ℕ) =>
    (⟨p.1.1.1, p.1.1.2, p.1.2, p.2.1, p.2.2⟩ : RepABDInstance Rel))
    fun _ => rfl).comp (((hkb.prod hH).prod hM).prod (hS.prod hk))

/-- Decidable check for `AbductionInstance.WellFormed` (for fixed finite `Rel`). -/
@[expose]
def validAbduction {Rel : Type} (arity : Rel → ℕ) (I : AbductionInstance Rel) : Bool :=
  I.kb.validArity arity &&
  (I.H.all fun x => I.kb.vars.contains x) &&
  (I.M.all fun x => I.kb.vars.contains x)

/-- Formula for `validAbduction`. -/
theorem validAbduction_eq {Rel : Type} (arity : Rel → ℕ) (I : AbductionInstance Rel) :
    validAbduction arity I =
      (I.kb.validArity arity &&
        (I.H.all fun x => I.kb.vars.contains x) &&
        (I.M.all fun x => I.kb.vars.contains x)) := rfl

/-- `validAbduction` holds iff `AbductionInstance.WellFormed` holds. -/
theorem validAbduction_eq_true_iff {Rel : Type} (arity : Rel → ℕ) (I : AbductionInstance Rel) :
    validAbduction arity I = true ↔ I.WellFormed arity := by
  simp only [validAbduction, AbductionInstance.WellFormed, Bool.and_eq_true,
    CSP.validArity_eq_true_iff, List.all_eq_true, List.contains_iff_mem, and_assoc]

/-- Decidable check for `RepABDInstance.WellFormed`. -/
@[expose]
def validRepABD {Rel : Type} (arity : Rel → ℕ) (x : RepABDInstance Rel) : Bool :=
  validAbduction arity x.toAbduction &&
  decide (1 ≤ x.k) &&
  (x.S.all fun E => E.all fun v => x.H.contains v)

/-- Formula for `validRepABD`. -/
theorem validRepABD_eq {Rel : Type} (arity : Rel → ℕ) (x : RepABDInstance Rel) :
    validRepABD arity x =
      (validAbduction arity x.toAbduction &&
        decide (1 ≤ x.k) &&
        (x.S.all fun E => E.all fun v => x.H.contains v)) := rfl

/-- `validRepABD` holds iff `RepABDInstance.WellFormed` holds. -/
theorem validRepABD_eq_true_iff {Rel : Type} (arity : Rel → ℕ) (x : RepABDInstance Rel) :
    validRepABD arity x = true ↔ x.WellFormed arity := by
  simp only [validRepABD, RepABDInstance.WellFormed, Bool.and_eq_true,
    validAbduction_eq_true_iff, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem,
    and_assoc]

/-- `validRepABD` is computable in polynomial time for any fixed finite `Rel`. -/
theorem computableInPolyTime_validRepABD {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) :
    ComputableInPolyTime (validRepABD arity) (encRepABDInstance encRel) encBool := by
  have hkb := encRepABDInstance_kb_polyTime encRel
  have hH := encRepABDInstance_H_polyTime encRel
  have hM := encRepABDInstance_M_polyTime encRel
  have hS := encRepABDInstance_S_polyTime encRel
  have hk := encRepABDInstance_k_polyTime encRel
  have hval := (CSP.computableInPolyTime_validArity encRel arity).comp hkb
  have hvars : ComputableInPolyTime (fun x : RepABDInstance Rel => x.kb.vars)
      (encRepABDInstance encRel) (encList encNat) := by
    unfold CSP.vars
    exact flatMapWithInput hkb (encConstraint_scope_polyTime (snd _ _))
  have hHsub : ComputableInPolyTime
      (fun x : RepABDInstance Rel => x.H.all fun v => x.kb.vars.contains v)
      (encRepABDInstance encRel) encBool :=
    allWithInput hH (contains (hvars.comp (fst _ _)) (snd _ _))
  have hMsub : ComputableInPolyTime
      (fun x : RepABDInstance Rel => x.M.all fun v => x.kb.vars.contains v)
      (encRepABDInstance encRel) encBool :=
    allWithInput hM (contains (hvars.comp (fst _ _)) (snd _ _))
  have hk1 : ComputableInPolyTime (fun x : RepABDInstance Rel => decide (1 ≤ x.k))
      (encRepABDInstance encRel) encBool :=
    binary_le.comp ((const 1).prod hk)
  have hSsub : ComputableInPolyTime
      (fun x : RepABDInstance Rel => x.S.all fun E => E.all fun v => x.H.contains v)
      (encRepABDInstance encRel) encBool :=
    allWithInput hS (allWithInput (snd _ _)
      (contains ((hH.comp (fst _ _)).comp (fst _ _)) (snd _ _)))
  unfold validRepABD validAbduction RepABDInstance.toAbduction
  exact bool_and.comp
    ((bool_and.comp
      ((bool_and.comp ((bool_and.comp (hval.prod hHsub)).prod hMsub)).prod hk1)).prod hSsub)

/-! ### Concrete Clausal Languages `EP⁻` and `EN⁻` -/

/-- Relation alphabet for strictly essentially positive clauses `EP⁻`. -/
inductive EPNegRel
  | negUnit
  | posClause (n : ℕ)
  deriving DecidableEq, Repr

/-- Binary encoding of `EPNegRel`. -/
@[expose]
def encEPNegRel : EPNegRel ↪ List Bool :=
  Function.Embedding.trans
    ⟨fun r => match r with | .negUnit => Sum.inl false | .posClause n => Sum.inr n,
     fun r₁ r₂ h => by cases r₁ <;> cases r₂ <;> simp_all⟩
    (encSum encBool encUnary)

/-- Arity of `EPNegRel` symbols. -/
@[expose]
def epNegArity : EPNegRel → ℕ
  | .negUnit => 1
  | .posClause n => n
/-- `epNegArity` on `.negUnit`. -/
theorem epNegArity_negUnit : epNegArity .negUnit = 1 := rfl
/-- `epNegArity` on `.posClause n`. -/
theorem epNegArity_posClause (n : ℕ) : epNegArity (.posClause n) = n := rfl

/-- Semantics of `EPNegRel` symbols. -/
@[expose]
def epNegSem : EPNegRel → List Bool → Bool
  | .negUnit, [b] => !b
  | .negUnit, _ => false
  | .posClause _, bs => bs.any id
/-- `epNegSem .negUnit` on a singleton list. -/
theorem epNegSem_negUnit_singleton (b : Bool) : epNegSem .negUnit [b] = !b := rfl
/-- `epNegSem .negUnit` on the empty list. -/
theorem epNegSem_negUnit_nil : epNegSem .negUnit [] = false := rfl
/-- `epNegSem .negUnit` on a list of length ≥ 2. -/
theorem epNegSem_negUnit_cons_cons (b₁ b₂ : Bool) (tl : List Bool) :
    epNegSem .negUnit (b₁ :: b₂ :: tl) = false := rfl
/-- `epNegSem` on a positive clause. -/
theorem epNegSem_posClause (n : ℕ) (bs : List Bool) :
    epNegSem (.posClause n) bs = bs.any id := rfl

/-- `langOf epNegArity epNegSem` equals `langEPMinus`. -/
theorem langOf_epNeg : langOf epNegArity epNegSem = langEPMinus := by
  ext R
  simp only [mem_langOf_iff, langEPMinus_eq, Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, rfl⟩
    cases r with
    | negUnit =>
      left; ext
      · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change Fin 1 → Bool at a
        change epNegSem .negUnit (List.ofFn a) = true ↔ a 0 = false
        simp [List.ofFn_succ, epNegSem]
    | posClause n =>
      right; refine ⟨n, ?_⟩
      ext
      · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change (∃ i, a i = true) ↔ epNegSem (.posClause n) (List.ofFn a) = true
        simp [epNegSem]
  · rintro (rfl | ⟨n, rfl⟩)
    · refine ⟨.negUnit, ?_⟩
      ext
      · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change Fin 1 → Bool at a
        change epNegSem .negUnit (List.ofFn a) = true ↔ a 0 = false
        simp [List.ofFn_succ, epNegSem]
    · refine ⟨.posClause n, ?_⟩
      ext
      · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change epNegSem (.posClause n) (List.ofFn a) = true ↔ ∃ i, a i = true
        simp [epNegSem]

/-- Relation alphabet for strictly essentially negative clauses `EN⁻`. -/
inductive ENPosRel
  | posUnit
  | negClause (n : ℕ)
  deriving DecidableEq, Repr

/-- Binary encoding of `ENPosRel`. -/
@[expose]
def encENPosRel : ENPosRel ↪ List Bool :=
  Function.Embedding.trans
    ⟨fun r => match r with | .posUnit => Sum.inl true | .negClause n => Sum.inr n,
     fun r₁ r₂ h => by cases r₁ <;> cases r₂ <;> simp_all⟩
    (encSum encBool encUnary)

/-- Arity of `ENPosRel` symbols. -/
@[expose]
def enPosArity : ENPosRel → ℕ
  | .posUnit => 1
  | .negClause n => n
/-- `enPosArity` on `.posUnit`. -/
theorem enPosArity_posUnit : enPosArity .posUnit = 1 := rfl
/-- `enPosArity` on `.negClause n`. -/
theorem enPosArity_negClause (n : ℕ) : enPosArity (.negClause n) = n := rfl

/-- Semantics of `ENPosRel` symbols. -/
@[expose]
def enPosSem : ENPosRel → List Bool → Bool
  | .posUnit, [b] => b
  | .posUnit, _ => false
  | .negClause _, bs => bs.any (!·)
/-- `enPosSem .posUnit` on a singleton list. -/
theorem enPosSem_posUnit_singleton (b : Bool) : enPosSem .posUnit [b] = b := rfl
/-- `enPosSem .posUnit` on the empty list. -/
theorem enPosSem_posUnit_nil : enPosSem .posUnit [] = false := rfl
/-- `enPosSem .posUnit` on a list of length ≥ 2. -/
theorem enPosSem_posUnit_cons_cons (b₁ b₂ : Bool) (tl : List Bool) :
    enPosSem .posUnit (b₁ :: b₂ :: tl) = false := rfl
/-- `enPosSem` on a negative clause. -/
theorem enPosSem_negClause (n : ℕ) (bs : List Bool) :
    enPosSem (.negClause n) bs = bs.any (!·) := rfl

/-- `langOf enPosArity enPosSem` equals `langENMinus`. -/
theorem langOf_enPos : langOf enPosArity enPosSem = langENMinus := by
  ext R
  simp only [mem_langOf_iff, langENMinus_eq, Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, rfl⟩
    cases r with
    | posUnit =>
      left; ext
      · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change Fin 1 → Bool at a
        change enPosSem .posUnit (List.ofFn a) = true ↔ a 0 = true
        simp [List.ofFn_succ, enPosSem]
    | negClause n =>
      right; refine ⟨n, ?_⟩
      ext
      · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change (∃ i, a i = false) ↔ enPosSem (.negClause n) (List.ofFn a) = true
        simp [enPosSem]
  · rintro (rfl | ⟨n, rfl⟩)
    · refine ⟨.posUnit, ?_⟩
      ext
      · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change Fin 1 → Bool at a
        change enPosSem .posUnit (List.ofFn a) = true ↔ a 0 = true
        simp [List.ofFn_succ, enPosSem]
    · refine ⟨.negClause n, ?_⟩
      ext
      · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change enPosSem (.negClause n) (List.ofFn a) = true ↔ ∃ i, a i = false
        simp [enPosSem]

/-! ### Running Medical Diagnosis Examples (Example 2.2 `ex:running` & Example 3.1) -/

/-- Relation alphabet for the medical diagnosis example: `a ∧ b → m` and `¬(b ∧ c)`. -/
inductive MedRel
  | impl2
  | nand2
  deriving DecidableEq, Repr

/-- Arity of `MedRel`. -/
@[expose] def medArity : MedRel → ℕ | .impl2 => 3 | .nand2 => 2

/-- Semantics of `MedRel`. -/
@[expose] def medSem : MedRel → List Bool → Bool
  | .impl2, [x, y, z] => !(x && y) || z
  | .nand2, [x, y] => !(x && y)
  | _, _ => false

/-- The running medical diagnosis instance `I = (KB, H, M)` with variables
`a = 0, b = 1, c = 2, d = 3, m = 4`. -/
@[expose]
def medicalExampleInstance : AbductionInstance MedRel :=
  ⟨[⟨.impl2, [0, 1, 4]⟩, ⟨.impl2, [0, 2, 4]⟩, ⟨.impl2, [0, 3, 4]⟩, ⟨.nand2, [1, 2]⟩],
   [0, 1, 2, 3], [4]⟩

/-- Verification of **Example 2.2** of `arXiv:2607.21183`:
`E_M(I) = {{a,b}, {a,c}, {a,d}}` and `E(I) = {{a,b}, {a,c}, {a,d}, {a,b,d}, {a,c,d}}`. -/
theorem example_running_explanations :
    (∀ E : Finset ℕ, IsExplanation medSem medicalExampleInstance E ↔
      E ∈ ({({0, 1} : Finset ℕ), {0, 2}, {0, 3}, {0, 1, 3}, {0, 2, 3}} : Set (Finset ℕ))) ∧
    (∀ E : Finset ℕ, IsMinExplanation medSem medicalExampleInstance E ↔
      E ∈ ({({0, 1} : Finset ℕ), {0, 2}, {0, 3}} : Set (Finset ℕ))) := by
  have hexpl : ∀ E : Finset ℕ, IsExplanation medSem medicalExampleInstance E ↔
      E ∈ ({({0, 1} : Finset ℕ), {0, 2}, {0, 3}, {0, 1, 3}, {0, 2, 3}} : Set (Finset ℕ)) := by
    intro E
    constructor
    · rintro ⟨hsub, ⟨σ, hσkb, hσE⟩, hent⟩
      have hH : ∀ x ∈ E, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
        intro x hx; have := hsub hx
        simpa [medicalExampleInstance] using this
      have hnot12 : ¬(1 ∈ E ∧ 2 ∈ E) := by
        rintro ⟨h1, h2⟩
        have h4 : (medSem .nand2 [σ 1, σ 2]) = true := by
          simpa [CSP.eval, medicalExampleInstance, Constraint.eval] using (List.all_eq_true.mp hσkb)
            ⟨.nand2, [1, 2]⟩ (by simp [medicalExampleInstance])
        simp [medSem, hσE 1 h1, hσE 2 h2] at h4
      have h0 : 0 ∈ E := by
        by_contra h0'
        let τ : ℕ → Bool := fun x => if x = 0 ∨ x = 4 then false else if x ∈ E then true else false
        have hτkb : medicalExampleInstance.kb.eval medSem τ = true := by
          simp only [CSP.eval, medicalExampleInstance, List.all_cons, List.all_nil, Bool.and_true,
            Constraint.eval, medSem, List.map_cons, List.map_nil, τ]
          simp only [true_or, ↓reduceIte, Bool.false_and, Bool.not_false, Bool.true_or,
            Bool.true_and]
          by_cases h1 : 1 ∈ E <;> by_cases h2 : 2 ∈ E <;> simp_all
        have hτE : ∀ x ∈ E, τ x = true := fun x hx => by
          have : x ≠ 0 := fun h => h0' (h ▸ hx)
          have h4 : x ≠ 4 := fun h => by rcases hH x hx with rfl | rfl | rfl | rfl <;> omega
          simp [τ, this, h4, hx]
        have := hent τ hτkb hτE 4 (by simp [medicalExampleInstance])
        simp [τ] at this
      have h123 : 1 ∈ E ∨ 2 ∈ E ∨ 3 ∈ E := by
        by_contra hno
        push Not at hno
        let τ : ℕ → Bool := fun x => if x = 0 then true else false
        have hτkb : medicalExampleInstance.kb.eval medSem τ = true := by
          simp [CSP.eval, medicalExampleInstance, Constraint.eval, medSem, τ]
        have hτE : ∀ x ∈ E, τ x = true := fun x hx => by
          rcases hH x hx with rfl | rfl | rfl | rfl <;> simp_all [τ]
        have := hent τ hτkb hτE 4 (by simp [medicalExampleInstance])
        simp [τ] at this
      -- Exhaustively match `E ⊆ {0, 1, 2, 3}` with `0 ∈ E`, `¬(1 ∈ E ∧ 2 ∈ E)`, `1 ∨ 2 ∨ 3 ∈ E`.
      have hEeq : E = {0, 1} ∨ E = {0, 2} ∨ E = {0, 3} ∨ E = {0, 1, 3} ∨ E = {0, 2, 3} := by
        by_cases h1 : 1 ∈ E <;> by_cases h2 : 2 ∈ E <;> by_cases h3 : 3 ∈ E
        · exact (hnot12 ⟨h1, h2⟩).elim
        · exact (hnot12 ⟨h1, h2⟩).elim
        · right; right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx; rcases hH x hx with rfl | rfl | rfl | rfl <;> simp_all
          · rintro (rfl | rfl | rfl) <;> assumption
        · left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx; rcases hH x hx with rfl | rfl | rfl | rfl <;> simp_all
          · rintro (rfl | rfl) <;> assumption
        · right; right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx; rcases hH x hx with rfl | rfl | rfl | rfl <;> simp_all
          · rintro (rfl | rfl | rfl) <;> assumption
        · right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx; rcases hH x hx with rfl | rfl | rfl | rfl <;> simp_all
          · rintro (rfl | rfl) <;> assumption
        · right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx; rcases hH x hx with rfl | rfl | rfl | rfl <;> simp_all
          · rintro (rfl | rfl) <;> assumption
        · simp_all
      simpa using hEeq
    · intro hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · refine ⟨by intro x hx; simp [medicalExampleInstance] at hx ⊢; omega,
          ⟨fun x => x == 0 || x == 1 || x == 4, by decide, by decide⟩,
          fun σ hσ hE m hm => ?_⟩
        simp only [medicalExampleInstance, List.mem_singleton] at hm; subst hm
        have h1 := (List.all_eq_true.mp hσ) ⟨.impl2, [0, 1, 4]⟩ (by simp [medicalExampleInstance])
        simpa [Constraint.eval, medSem, hE 0 (by simp), hE 1 (by simp)] using h1
      · refine ⟨by intro x hx; simp [medicalExampleInstance] at hx ⊢; omega,
          ⟨fun x => x == 0 || x == 2 || x == 4, by decide, by decide⟩,
          fun σ hσ hE m hm => ?_⟩
        simp only [medicalExampleInstance, List.mem_singleton] at hm; subst hm
        have h1 := (List.all_eq_true.mp hσ) ⟨.impl2, [0, 2, 4]⟩ (by simp [medicalExampleInstance])
        simpa [Constraint.eval, medSem, hE 0 (by simp), hE 2 (by simp)] using h1
      · refine ⟨by intro x hx; simp [medicalExampleInstance] at hx ⊢; omega,
          ⟨fun x => x == 0 || x == 3 || x == 4, by decide, by decide⟩,
          fun σ hσ hE m hm => ?_⟩
        simp only [medicalExampleInstance, List.mem_singleton] at hm; subst hm
        have h1 := (List.all_eq_true.mp hσ) ⟨.impl2, [0, 3, 4]⟩ (by simp [medicalExampleInstance])
        simpa [Constraint.eval, medSem, hE 0 (by simp), hE 3 (by simp)] using h1
      · refine ⟨by intro x hx; simp [medicalExampleInstance] at hx ⊢; omega,
          ⟨fun x => x == 0 || x == 1 || x == 3 || x == 4, by decide, by decide⟩,
          fun σ hσ hE m hm => ?_⟩
        simp only [medicalExampleInstance, List.mem_singleton] at hm; subst hm
        have h1 := (List.all_eq_true.mp hσ) ⟨.impl2, [0, 1, 4]⟩ (by simp [medicalExampleInstance])
        simpa [Constraint.eval, medSem, hE 0 (by simp), hE 1 (by simp)] using h1
      · refine ⟨by intro x hx; simp [medicalExampleInstance] at hx ⊢; omega,
          ⟨fun x => x == 0 || x == 2 || x == 3 || x == 4, by decide, by decide⟩,
          fun σ hσ hE m hm => ?_⟩
        simp only [medicalExampleInstance, List.mem_singleton] at hm; subst hm
        have h1 := (List.all_eq_true.mp hσ) ⟨.impl2, [0, 2, 4]⟩ (by simp [medicalExampleInstance])
        simpa [Constraint.eval, medSem, hE 0 (by simp), hE 2 (by simp)] using h1
  refine ⟨hexpl, fun E => ?_⟩
  simp only [IsMinExplanation, hexpl, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl, hmin⟩
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · exact (hmin {0, 1} (by decide) (Or.inl rfl)).elim
    · exact (hmin {0, 2} (by decide) (Or.inr (Or.inl rfl))).elim
  · rintro (rfl | rfl | rfl)
    · refine ⟨Or.inl rfl, fun E' hE' h => ?_⟩
      rcases h with rfl | rfl | rfl | rfl | rfl <;> exact absurd hE' (by decide)
    · refine ⟨Or.inr (Or.inl rfl), fun E' hE' h => ?_⟩
      rcases h with rfl | rfl | rfl | rfl | rfl <;> exact absurd hE' (by decide)
    · refine ⟨Or.inr (Or.inr (Or.inl rfl)), fun E' hE' h => ?_⟩
      rcases h with rfl | rfl | rfl | rfl | rfl <;> exact absurd hE' (by decide)

/-- Verification of **Example 3.1** (Section 3) of `arXiv:2607.21183`: `S₁ = {{a, b}}` is not
2-representative for `medicalExampleInstance` (since `d({a,b}, {a,c,d}) = 3`), whereas
`S₂ = {{a, d}}` is 2-representative. -/
theorem example_representative_sets :
    (⟨medicalExampleInstance.kb, medicalExampleInstance.H, medicalExampleInstance.M,
      [[0, 1]], 2⟩ : RepABDInstance MedRel) ∉ RepABD medArity medSem ∧
    (⟨medicalExampleInstance.kb, medicalExampleInstance.H, medicalExampleInstance.M,
      [[0, 3]], 2⟩ : RepABDInstance MedRel) ∈ RepABD medArity medSem := by
  have hex := example_running_explanations.1
  constructor
  · rintro ⟨_, _, hrep⟩
    obtain ⟨E', hE', hdist⟩ := hrep {0, 2, 3} ((hex _).mpr (by simp))
    simp only [List.mem_singleton] at hE'
    subst hE'
    have hd : symmDiffCard ({0, 2, 3} : Finset ℕ) ([0, 1] : List ℕ).toFinset = 3 := by decide
    dsimp only at hdist
    omega
  · refine ⟨⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩,
      fun E' hE' => by
        simp only [List.mem_singleton] at hE'; subst hE'
        exact (hex _).mpr (by decide),
      fun E hE => ?_⟩
    refine ⟨[0, 3], List.mem_singleton_self _, ?_⟩
    have hm := (hex E).mp hE
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Lemma 3.3 (`lem:baseIndneq`): Efpp-Replacement Reduction -/

/-- Fixed YES-instance of `RepABD` and `RepABDsub` over any `Rel`: `([], [], [], [[]], 1)`. -/
@[expose] def repYesInstance (Rel : Type) : RepABDInstance Rel := ⟨[], [], [], [[]], 1⟩
/-- `k`-field of `repYesInstance`. -/
theorem repYesInstance_k (Rel : Type) : (repYesInstance Rel).k = 1 := rfl
/-- `M`-field of `repYesInstance`. -/
theorem repYesInstance_M (Rel : Type) : (repYesInstance Rel).M = [] := rfl

/-- Fixed NO-instance of `RepABD` and `RepABDsub` over any `Rel`: `([], [], [], [], 1)`. -/
@[expose] def repNoInstance (Rel : Type) : RepABDInstance Rel := ⟨[], [], [], [], 1⟩
/-- `k`-field of `repNoInstance`. -/
theorem repNoInstance_k (Rel : Type) : (repNoInstance Rel).k = 1 := rfl
/-- `M`-field of `repNoInstance`. -/
theorem repNoInstance_M (Rel : Type) : (repNoInstance Rel).M = [] := rfl

theorem repYesInstance_mem_RepABD {Rel : Type} (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) : repYesInstance Rel ∈ RepABD arity sem := by
  refine ⟨⟨⟨(fun _ hc => nomatch hc), (fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩,
    le_rfl, fun E hE _ hv => ?_⟩,
    fun E' hE' => ?_,
    fun E ⟨hsub, _, _⟩ => ⟨[], List.mem_singleton_self _, ?_⟩⟩
  · simp only [repYesInstance, List.mem_singleton] at hE; subst hE; exact nomatch hv
  · simp only [repYesInstance, List.mem_singleton] at hE'; subst hE'
    exact ⟨Finset.empty_subset _, ⟨fun _ => false, rfl, fun _ h => nomatch h⟩,
      fun _ _ _ _ hm => nomatch hm⟩
  · have hE : E = ∅ :=
      Finset.subset_empty.mp (by simpa [repYesInstance, RepABDInstance.toAbduction] using hsub)
    subst hE; dsimp only [repYesInstance]; decide

theorem repYesInstance_mem_RepABDsub {Rel : Type} (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) : repYesInstance Rel ∈ RepABDsub arity sem :=
  ⟨(repYesInstance_mem_RepABD arity sem).1,
    fun E' hE' => ⟨(repYesInstance_mem_RepABD arity sem).2.1 E' hE', fun E'' hss _ => by
      simp only [repYesInstance, List.mem_singleton] at hE'
      subst hE'
      exact Finset.not_ssubset_empty E'' hss⟩,
    fun E hE => (repYesInstance_mem_RepABD arity sem).2.2 E hE.1⟩

theorem repNoInstance_not_mem_RepABD {Rel : Type} (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) : repNoInstance Rel ∉ RepABD arity sem := by
  rintro ⟨_, _, hrep⟩
  have hex : IsExplanation sem (repNoInstance Rel).toAbduction ∅ :=
    ⟨Finset.empty_subset _, ⟨fun _ => false, rfl, fun _ hx => nomatch hx⟩,
      fun _ _ _ _ hm => nomatch hm⟩
  obtain ⟨_, hmem, _⟩ := hrep ∅ hex
  exact nomatch hmem

theorem repNoInstance_not_mem_RepABDsub {Rel : Type} (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) : repNoInstance Rel ∉ RepABDsub arity sem := by
  rintro ⟨_, _, hrep⟩
  have hex : IsMinExplanation sem (repNoInstance Rel).toAbduction ∅ :=
    ⟨⟨Finset.empty_subset _, ⟨fun _ => false, rfl, fun _ hx => nomatch hx⟩,
        fun _ _ _ _ hm => nomatch hm⟩,
      fun E' hE' _ => Finset.not_ssubset_empty E' hE'⟩
  obtain ⟨_, hmem, _⟩ := hrep ∅ hex
  exact nomatch hmem

private theorem relAtom_eval_iff_of_eq {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} {Γ : Set BooleanRelation} {V : Type}
    {c : RelAtom Γ V} {s : Rel}
    (hs : c.rel = ⟨arity s, CSP.booleanRelation arity sem s⟩) (v : V → Bool) :
    c.eval v ↔ sem s (List.ofFn fun j : Fin (arity s) =>
      v (c.scope (Fin.cast (congrArg BooleanRelation.arity hs).symm j))) = true := by
  rcases c with ⟨rel, mem, scope⟩
  dsimp only at hs ⊢
  subst hs
  rfl

/-- **Lemma 3.3** of `arXiv:2607.21183` (parameter-preserving form):
if `Γ' ⊆ ⟨Γ⟩_≠`, there is a single polynomial-time many-one reduction from `RepABD(Γ')` to
`RepABD(Γ)` and simultaneously from `RepABDsub(Γ')` to `RepABDsub(Γ)` that preserves all four
parameters `k`, `|H|`, `|M|`, and `|S|` up to `+ 1`. -/
theorem lemma_baseIndneq {Src Rel : Type} [Finite Src] [Finite Rel]
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    (srcArity : Src → ℕ) (srcSem : Src → List Bool → Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hsub : langOf srcArity srcSem ⊆ closNeq (langOf arity sem)) :
    ∃ f : RepABDInstance Src → RepABDInstance Rel,
      ComputableInPolyTime f (encRepABDInstance encSrc) (encRepABDInstance encRel) ∧
      (∀ x, x ∈ RepABD srcArity srcSem ↔ f x ∈ RepABD arity sem) ∧
      (∀ x, x ∈ RepABDsub srcArity srcSem ↔ f x ∈ RepABDsub arity sem) ∧
      (∀ x, paramK (f x) ≤ paramK x + 1) ∧
      (∀ x, paramH (f x) ≤ paramH x) ∧
      (∀ x, paramM (f x) ≤ paramM x) ∧
      (∀ x, paramS (f x) ≤ paramS x + 1) := by
  classical
  let _ : Fintype Src := Fintype.ofFinite Src
  let _ : Fintype Rel := Fintype.ofFinite Rel
  -- For every nonempty relation symbol `r : Src`, extract a `PPGadget` over `Rel` in which every
  -- free variable `Sum.inl i` actually occurs in `body.vars`!
  have hgad : ∀ r : Src, (CSP.booleanRelation srcArity srcSem r).Nonempty →
      ∃ (g : CSP.PPGadget arity sem (CSP.booleanRelation srcArity srcSem r)),
        ∀ i : Fin (srcArity r), Sum.inl i ∈ g.body.vars := by
    intro r hne
    have hmem : (⟨srcArity r, CSP.booleanRelation srcArity srcSem r⟩ : BooleanRelation) ∈
        closNeq (langOf arity sem) := hsub ⟨r, rfl⟩
    obtain ⟨m, atoms, hcov, hev⟩ := hmem
    -- Every atom in `atoms` must lie in `langOf arity sem` (not `emptyRels`), since `r` is
    -- nonempty.
    obtain ⟨t₀, ht₀⟩ := hne
    obtain ⟨b₀, hb₀⟩ := (hev t₀).mp ht₀
    have hat : ∀ c ∈ atoms, ∃ s : Rel,
        c.rel = ⟨arity s, CSP.booleanRelation arity sem s⟩ := by
      intro c hc
      rcases c.mem with ⟨s, hs⟩ | hce
      · exact ⟨s, hs.symm⟩
      · exfalso; have := hb₀ c hc; rw [RelAtom.eval_iff, hce] at this; exact this
    choose sym hsym using fun c : {c // c ∈ atoms} => hat c.val c.property
    let body : CSP Rel (Fin (srcArity r) ⊕ Fin m) :=
      atoms.attach.map fun c =>
        ⟨sym c, List.ofFn fun j => c.val.scope (Fin.cast (by rw [hsym c]) j)⟩
    refine ⟨⟨m, body, ?_, ?_⟩, ?_⟩
    · intro d hd
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
      simp
    · intro a
      rw [hev]
      refine exists_congr fun b => ?_
      simp only [CSP.eval, body, List.all_map, List.all_eq_true, List.mem_attach, forall_true_left,
        Function.comp_def, Constraint.eval, List.map_ofFn]
      constructor
      · intro h c
        exact (relAtom_eval_iff_of_eq (hsym c) (Sum.elim a b)).mp (h c.val c.property)
      · intro h c hc
        exact (relAtom_eval_iff_of_eq (hsym ⟨c, hc⟩) (Sum.elim a b)).mpr (h ⟨c, hc⟩)
    · intro i
      obtain ⟨c, hc, j, hj⟩ := hcov i
      simp only [CSP.vars, body, List.mem_flatMap, List.mem_map, List.mem_attach, true_and,
        Subtype.exists]
      refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
      simp only [List.mem_ofFn]
      refine ⟨Fin.cast (congrArg BooleanRelation.arity (hsym ⟨c, hc⟩)) j, ?_⟩
      convert hj using 2; exact Fin.ext rfl
  -- Build fixed templates for nonempty `r : Src`.
  let isNonEmpty : Src → Bool := fun r =>
    decide ((CSP.booleanRelation srcArity srcSem r).Nonempty)
  let dummyGad (r : Src) : ℕ × CSP Rel (Bool × ℕ) :=
    if h : (CSP.booleanRelation srcArity srcSem r).Nonempty then
      ((hgad r h).choose.numAux, (hgad r h).choose.template)
    else (0, [])
  let B : ℕ := (Finset.univ.sup fun r : Src => (dummyGad r).1) + 1
  let templates : Src → CSP Rel (Bool × ℕ) := fun r => (dummyGad r).2
  let f : RepABDInstance Src → RepABDInstance Rel := fun x =>
    if validRepABD srcArity x then
      if x.kb.all (fun c => isNonEmpty c.rel) then
        ⟨CSP.replaceGadgets B templates x.kb,
         x.H.map (2 * ·), x.M.map (2 * ·), x.S.map (List.map (2 * ·)), x.k⟩
      else if x.S.isEmpty then repYesInstance Rel else repNoInstance Rel
    else repNoInstance Rel
  -- Prove polynomial-time computability of `f`.
  have hf_poly : ComputableInPolyTime f (encRepABDInstance encSrc) (encRepABDInstance encRel) := by
    have hval := computableInPolyTime_validRepABD encSrc srcArity
    have hkb := encRepABDInstance_kb_polyTime encSrc
    have hH := encRepABDInstance_H_polyTime encSrc
    have hM := encRepABDInstance_M_polyTime encSrc
    have hS := encRepABDInstance_S_polyTime encSrc
    have hk := encRepABDInstance_k_polyTime encSrc
    have hne_chk : ComputableInPolyTime (fun x : RepABDInstance Src =>
        x.kb.all fun c => isNonEmpty c.rel) (encRepABDInstance encSrc) encBool :=
      allWithInput hkb ((of_finite isNonEmpty).comp (encConstraint_rel_polyTime (snd _ _)))
    have hrep := (CSP.computableInPolyTime_replaceGadgets encSrc encRel B templates).comp hkb
    have hmul2 : ComputableInPolyTime (fun v : ℕ => 2 * v) encNat encNat :=
      binary_mul.comp ((const 2).prod id')
    have hH2 : ComputableInPolyTime (fun x : RepABDInstance Src => x.H.map (2 * ·))
        (encRepABDInstance encSrc) (encList encNat) :=
      mapWithInput hH (hmul2.comp (snd _ _))
    have hM2 : ComputableInPolyTime (fun x : RepABDInstance Src => x.M.map (2 * ·))
        (encRepABDInstance encSrc) (encList encNat) :=
      mapWithInput hM (hmul2.comp (snd _ _))
    have hS2 : ComputableInPolyTime (fun x : RepABDInstance Src => x.S.map (List.map (2 * ·)))
        (encRepABDInstance encSrc) (encList (encList encNat)) :=
      mapWithInput hS (mapWithInput (snd _ _) (hmul2.comp (snd _ _)))
    exact hval.ite
      (hne_chk.ite (encRepABDInstance_mk_polyTime encRel hrep hH2 hM2 hS2 hk)
        (((listIsEmpty' (encList encNat)).comp hS).ite
          (const (repYesInstance Rel)) (const (repNoInstance Rel))))
      (const (repNoInstance Rel))
  -- Semantic equivalence helper on well-formed nonempty `x`: explanations correspond 1-to-1 via `v
  -- ↦ 2 * v`!
  have hbij : ∀ x : RepABDInstance Src, x.WellFormed srcArity →
      (∀ c ∈ x.kb, (CSP.booleanRelation srcArity srcSem c.rel).Nonempty) →
      (f x).WellFormed arity ∧
      (∀ E : Finset ℕ, IsExplanation sem (f x).toAbduction E →
        ∃ E₀ : Finset ℕ, E = E₀.image (2 * ·) ∧ IsExplanation srcSem x.toAbduction E₀) ∧
      (∀ E₀ : Finset ℕ, IsExplanation srcSem x.toAbduction E₀ ↔
        IsExplanation sem (f x).toAbduction (E₀.image (2 * ·))) := by
    intro x hWF hne
    have hval : validRepABD srcArity x = true := (validRepABD_eq_true_iff srcArity x).mpr hWF
    have hallne : (x.kb.all fun c => isNonEmpty c.rel) = true :=
      List.all_eq_true.mpr fun c hc => decide_eq_true (hne c hc)
    have hfx : f x = ⟨CSP.replaceGadgets B templates x.kb,
        x.H.map (2 * ·), x.M.map (2 * ·), x.S.map (List.map (2 * ·)), x.k⟩ := by
      dsimp only [f]; rw [hval, hallne]; rfl
    -- Satisfiability of `KB' ∧ (E₀.image (2 * ·))` equals satisfiability of `KB ∧ E₀`!
    have hsat_iff : ∀ (E₀ : Finset ℕ) (σ : ℕ → Bool),
        ((f x).kb.eval sem σ = true ∧ ∀ v ∈ E₀.image (2 * ·), σ v = true) →
        (x.kb.eval srcSem (fun v => σ (2 * v)) = true ∧ ∀ v ∈ E₀, σ (2 * v) = true) := by
      intro E₀ σ ⟨hσkb, hσE⟩
      refine ⟨?_, fun v hv => hσE (2 * v) (Finset.mem_image_of_mem _ hv)⟩
      rw [hfx] at hσkb
      rw [CSP.eval, List.all_eq_true, List.forall_mem_iff_getElem]
      intro i hi
      have hci := hne x.kb[i] (List.getElem_mem hi)
      let g := (hgad x.kb[i].rel hci).choose
      have hg_eval : (CSP.instantiate B i x.kb[i].scope g.template).eval sem σ = true := by
        rw [CSP.replaceGadgets, CSP.eval, List.all_flatMap] at hσkb
        have hzip := List.all_eq_true.mp hσkb (x.kb[i], i)
          (List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]))
        simpa only [CSP.eval, templates, dummyGad, hci, ↓reduceDIte, g] using hzip
      rw [CSP.eval_instantiate] at hg_eval
      have hr := (g.correct (fun j => σ (2 * x.kb[i].scope.getD j.val 0))).mpr ⟨_, hg_eval⟩
      have hscope : List.ofFn (fun j : Fin (srcArity x.kb[i].rel) =>
          σ (2 * x.kb[i].scope.getD j.val 0)) = x.kb[i].scope.map (fun v => σ (2 * v)) := by
        have hlen := hWF.1.1 x.kb[i] (List.getElem_mem hi)
        refine List.ext_getElem (by simp [hlen]) fun j hj hk => ?_
        simp only [List.getElem_ofFn, List.getElem_map]
        rw [getD_eq_getElem_of_lt (by simpa only [List.length_map] using hk)]
      change srcSem x.kb[i].rel (List.ofFn _) = true at hr
      rwa [hscope] at hr
    have hlift : ∀ (E₀ : Finset ℕ) (σ₀ : ℕ → Bool),
        (x.kb.eval srcSem σ₀ = true ∧ ∀ v ∈ E₀, σ₀ v = true) →
        ∃ σ : ℕ → Bool, (∀ v, σ (2 * v) = σ₀ v) ∧ (f x).kb.eval sem σ = true ∧
          ∀ v ∈ E₀.image (2 * ·), σ v = true := by
      intro E₀ σ₀ ⟨hσkb, hσE⟩
      have hex : ∀ (i : ℕ) (hi : i < x.kb.length),
          ∃ b : Fin (hgad x.kb[i].rel (hne x.kb[i] (List.getElem_mem hi))).choose.numAux → Bool,
            (hgad x.kb[i].rel (hne x.kb[i] (List.getElem_mem hi))).choose.body.eval sem
              (Sum.elim (fun j => σ₀ (x.kb[i].scope.getD j.val 0)) b) = true := by
        intro i hi
        have hci := hne x.kb[i] (List.getElem_mem hi)
        have hlen := hWF.1.1 x.kb[i] (List.getElem_mem hi)
        have hscope : List.ofFn (fun j : Fin (srcArity x.kb[i].rel) =>
            σ₀ (x.kb[i].scope.getD j.val 0)) = x.kb[i].scope.map σ₀ := by
          refine List.ext_getElem (by simp [hlen]) fun j hj hk => ?_
          simp only [List.getElem_ofFn, List.getElem_map]
          rw [getD_eq_getElem_of_lt (by simpa only [List.length_map] using hk)]
        exact ((hgad x.kb[i].rel hci).choose.correct _).mp
          (by change srcSem _ _ =
            true; rw [hscope]; exact (List.all_eq_true.mp hσkb) _ (List.getElem_mem hi))
      choose b hb using hex
      let aux : ℕ → ℕ → Bool := fun i j =>
        if hi : i < x.kb.length then
          if hj : j < (hgad x.kb[i].rel (hne x.kb[i] (List.getElem_mem hi))).choose.numAux then
            b i hi ⟨j, hj⟩
          else false
        else false
      let σ : ℕ → Bool := fun v =>
        if v % 2 = 0 then σ₀ (v / 2) else aux ((v / 2) / B) ((v / 2) % B)
      refine ⟨σ, fun v => by simp [σ], ?_, fun v hv => ?_⟩
      · rw [hfx, CSP.replaceGadgets, CSP.eval, List.all_flatMap]
        rw [List.all_eq_true]
        intro p hp
        obtain ⟨c, i⟩ := p
        have hget := List.mem_zipIdx_iff_getElem?.mp hp
        have hi : i < x.kb.length := by
          rcases lt_or_ge i x.kb.length with h | h
          · exact h
          · simp [List.getElem?_eq_none h] at hget
        have hc : c = x.kb[i] := by
          have := hget.symm.trans (List.getElem?_eq_getElem hi)
          exact Option.some.inj this
        subst hc
        have hci := hne x.kb[i] (List.getElem_mem hi)
        simp only [templates, dummyGad, hci, ↓reduceDIte]
        change (CSP.instantiate B i x.kb[i].scope (hgad x.kb[i].rel hci).choose.template).eval
          sem σ = true
        rw [CSP.eval_instantiate]
        have hB : (hgad x.kb[i].rel hci).choose.numAux ≤ B := by
          have hle : (dummyGad x.kb[i].rel).1 ≤ Finset.univ.sup fun r : Src => (dummyGad r).1 :=
            Finset.le_sup (f := fun r : Src => (dummyGad r).1) (Finset.mem_univ x.kb[i].rel)
          have hdg : (dummyGad x.kb[i].rel).1 = (hgad x.kb[i].rel hci).choose.numAux := by
            simp [dummyGad, hci]
          have hBdef : B = (Finset.univ.sup fun r : Src => (dummyGad r).1) + 1 := rfl
          omega
        have hfree (v : ℕ) : σ (2 * v) = σ₀ v := by simp [σ]
        have haux (j : Fin (hgad x.kb[i].rel hci).choose.numAux) :
            σ (2 * (B * i + j.val) + 1) = b i hi j := by
          have hj : j.val < B := Nat.lt_of_lt_of_le j.isLt hB
          have hhalf : (2 * (B * i + j.val) + 1) / 2 = B * i + j.val := by omega
          have hdiv : (B * i + j.val) / B = i := by
            rw [Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.add_zero]
          simp only [σ, ite_eq_right (by omega : (2 * (B * i + j.val) + 1) % 2 ≠ 0), hhalf, hdiv,
            Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]
          simp [aux, hi, j.isLt]
        simpa only [hfree, haux] using hb i hi
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        simp [σ, hσE u hu]
    -- Well-formedness of `f x`.
    have hvar_mem : ∀ u ∈ x.kb.vars, 2 * u ∈ (CSP.replaceGadgets B templates x.kb).vars := by
      intro u huv
      obtain ⟨c, hc, huc⟩ := List.mem_flatMap.mp huv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem huc
      have hci := hne x.kb[i] (List.getElem_mem hi)
      have hlen := hWF.1.1 x.kb[i] (List.getElem_mem hi)
      have hocc := (hgad x.kb[i].rel hci).choose_spec ⟨j, hlen ▸ hj⟩
      obtain ⟨d, hd, hjd⟩ := List.mem_flatMap.mp hocc
      let g := (hgad x.kb[i].rel hci).choose
      have htpl : d.relabel (Sum.elim (fun p => (false, p.val)) (fun p => (true, p.val))) ∈
          templates x.kb[i].rel := by
        simp only [templates, dummyGad, hci, ↓reduceDIte, CSP.PPGadget.template, CSP.relabel]
        exact List.mem_map.mpr ⟨d, hd, rfl⟩
      have hinst : Constraint.relabel
          (fun p : Bool × ℕ => if p.1 then 2 * (B * i + p.2) + 1 else 2 * x.kb[i].scope.getD p.2 0)
          (d.relabel (Sum.elim (fun p => (false, p.val)) (fun p => (true, p.val)))) ∈
          CSP.replaceGadgets B templates x.kb := by
        simp only [CSP.replaceGadgets, List.mem_flatMap]
        refine ⟨(x.kb[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]), ?_⟩
        simp only [CSP.instantiate, CSP.relabel]
        exact List.mem_map.mpr ⟨_, htpl, rfl⟩
      refine List.mem_flatMap.mpr ⟨_, hinst, ?_⟩
      simp only [Constraint.relabel, List.mem_map]
      refine ⟨(false, j), ?_, ?_⟩
      · exact ⟨Sum.inl ⟨j, hlen ▸ hj⟩, hjd, rfl⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [getD_eq_getElem_of_lt hj, hget]
    have hfx_WF : (f x).WellFormed arity := by
      rw [hfx]
      refine ⟨⟨?_, ?_, ?_⟩, hWF.2.1, ?_⟩
      · refine CSP.wellFormed_replaceGadgets B templates (fun r => ?_) x.kb
        simp only [templates, dummyGad]
        split_ifs with hr
        · exact (hgad r hr).choose.wellFormed_template
        · intro c hc; exact nomatch hc
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact hvar_mem u (hWF.1.2.1 u hu)
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact hvar_mem u (hWF.1.2.2 u hu)
      · intro E hE v hv
        obtain ⟨E₀, hE₀, rfl⟩ := List.mem_map.mp hE
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact List.mem_map.mpr ⟨u, hWF.2.2 E₀ hE₀ u hu, rfl⟩
    have heq : ∀ E₀ : Finset ℕ, IsExplanation srcSem x.toAbduction E₀ ↔
        IsExplanation sem (f x).toAbduction (E₀.image (2 * ·)) := by
      intro E₀
      have hsub_iff : E₀ ⊆ x.H.toFinset ↔ E₀.image (2 * ·) ⊆ (f x).H.toFinset := by
        rw [hfx, toFinset_map_eq_image]
        constructor
        · exact Finset.image_subset_image
        · intro h u hu
          have hmem := h (Finset.mem_image_of_mem (2 * ·) hu)
          obtain ⟨u', hu', hequ⟩ := Finset.mem_image.mp hmem
          have : u' = u := by omega
          rwa [← this]
      have hcons_iff : (∃ σ₀, x.kb.eval srcSem σ₀ = true ∧ ∀ v ∈ E₀, σ₀ v = true) ↔
          (∃ σ, (f x).kb.eval sem σ = true ∧ ∀ v ∈ E₀.image (2 * ·), σ v = true) :=
        ⟨fun ⟨σ₀, h⟩ => let ⟨σ, _, h1, h2⟩ := hlift E₀ σ₀ h; ⟨σ, h1, h2⟩,
         fun ⟨σ, h⟩ => ⟨fun v => σ (2 * v), hsat_iff E₀ σ h⟩⟩
      have hent_iff :
          (∀ σ₀, x.kb.eval srcSem σ₀ = true → (∀ v ∈ E₀, σ₀ v = true) →
            ∀ m ∈ x.M, σ₀ m = true) ↔
          (∀ σ, (f x).kb.eval sem σ = true → (∀ v ∈ E₀.image (2 * ·), σ v = true) →
            ∀ m ∈ (f x).M, σ m = true) := by
        constructor
        · intro hent σ hkb hE m hm
          rw [hfx] at hm
          obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
          obtain ⟨hkb₀, hE₀⟩ := hsat_iff E₀ σ ⟨hkb, hE⟩
          exact hent _ hkb₀ hE₀ m₀ hm₀
        · intro hent σ₀ hkb₀ hE₀ m₀ hm₀
          obtain ⟨σ, hσeq, hkb, hE⟩ := hlift E₀ σ₀ ⟨hkb₀, hE₀⟩
          rw [← hσeq m₀]
          exact hent σ hkb hE (2 * m₀) (by rw [hfx]; exact List.mem_map.mpr ⟨m₀, hm₀, rfl⟩)
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hsub_iff.mp h1, hcons_iff.mp h2, hent_iff.mp h3⟩,
             fun ⟨h1, h2, h3⟩ => ⟨hsub_iff.mpr h1, hcons_iff.mpr h2, hent_iff.mpr h3⟩⟩
    refine ⟨hfx_WF, fun E hE => ?_, heq⟩
    let E₀ : Finset ℕ := x.H.toFinset.filter (fun u => 2 * u ∈ E)
    have hEeq : E = E₀.image (2 * ·) := by
      ext v
      simp only [E₀, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
      constructor
      · intro hv
        have hvH := hE.1 hv
        rw [hfx, List.mem_toFinset] at hvH
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvH
        exact ⟨u, ⟨hu, hv⟩, rfl⟩
      · rintro ⟨u, ⟨_, hu⟩, rfl⟩
        exact hu
    exact ⟨E₀, hEeq, (heq E₀).mpr (hEeq ▸ hE)⟩
  -- Conclude all properties of `f`.
  refine ⟨f, hf_poly, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hWF : x.WellFormed srcArity
    · by_cases hne : ∀ c ∈ x.kb, (CSP.booleanRelation srcArity srcSem c.rel).Nonempty
      · obtain ⟨hfx_WF, hsurj, heq⟩ := hbij x hWF hne
        have hval : validRepABD srcArity x = true := (validRepABD_eq_true_iff srcArity x).mpr hWF
        have hallne : (x.kb.all fun c => isNonEmpty c.rel) = true :=
          List.all_eq_true.mpr fun c hc => decide_eq_true (hne c hc)
        have hfx : f x = ⟨CSP.replaceGadgets B templates x.kb,
            x.H.map (2 * ·), x.M.map (2 * ·), x.S.map (List.map (2 * ·)), x.k⟩ := by
          dsimp only [f]; rw [hval, hallne]; rfl
        refine ⟨fun ⟨_, hS_ok, hrep⟩ => ⟨hfx_WF, fun E' hE' => ?_, fun E hE => ?_⟩,
                fun ⟨_, hS_ok, hrep⟩ => ⟨hWF, fun E'₀ hE'₀ => ?_, fun E₀ hE₀ => ?_⟩⟩
        · rw [hfx] at hE'; obtain ⟨E'₀, hE'₀, rfl⟩ := List.mem_map.mp hE'
          rw [toFinset_map_eq_image]; exact (heq E'₀.toFinset).mp (hS_ok E'₀ hE'₀)
        · obtain ⟨E₀, rfl, hE₀⟩ := hsurj E hE
          obtain ⟨E', hE', hd⟩ := hrep E₀ hE₀
          refine ⟨E'.map (2 * ·), by rw [hfx]; exact List.mem_map.mpr ⟨E', hE', rfl⟩, ?_⟩
          have hcard : symmDiffCard (E₀.image (2 * ·)) (E'.map (2 * ·)).toFinset =
              symmDiffCard E₀ E'.toFinset := by
            rw [toFinset_map_eq_image, symmDiffCard, symmDiffCard,
              symmDiff_image_of_inj (fun a b h => by omega)]
            exact Finset.card_image_of_injective _ (fun a b h => by omega)
          rw [hcard, hfx]; exact hd
        · have h1 := toFinset_map_eq_image E'₀ (2 * ·)
          exact (heq E'₀.toFinset).mpr (h1 ▸ hS_ok (E'₀.map (2 * ·))
            (by rw [hfx]; exact List.mem_map.mpr ⟨E'₀, hE'₀, rfl⟩))
        · obtain ⟨E', hE', hd⟩ := hrep (E₀.image (2 * ·)) ((heq E₀).mp hE₀)
          rw [hfx] at hE' hd
          obtain ⟨E'₀, hE'₀, rfl⟩ := List.mem_map.mp hE'
          refine ⟨E'₀, hE'₀, ?_⟩
          have hcard : symmDiffCard (E₀.image (2 * ·)) (E'₀.map (2 * ·)).toFinset =
              symmDiffCard E₀ E'₀.toFinset := by
            rw [toFinset_map_eq_image, symmDiffCard, symmDiffCard,
              symmDiff_image_of_inj (fun a b h => by omega)]
            exact Finset.card_image_of_injective _ (fun a b h => by omega)
          rwa [hcard] at hd
      · -- Some atom in `x.kb` is empty ⇒ `x.kb` is unsatisfiable ⇒ `x ∈ RepABD ↔ x.S = []`.
        have hallne : (x.kb.all fun c => isNonEmpty c.rel) = false := by
          rw [List.all_eq_false]; push Not at hne; obtain ⟨c, hc, hce⟩ := hne
          exact ⟨c, hc, by simp [isNonEmpty, hce]⟩
        have hno_expl : ∀ E, ¬IsExplanation srcSem x.toAbduction E := by
          rintro E ⟨_, ⟨σ, hσ, _⟩, _⟩
          push Not at hne; obtain ⟨c, hc, hce⟩ := hne
          have := (List.all_eq_true.mp hσ) c hc
          have hlen := hWF.1.1 c hc
          have hmem : (fun i : Fin (srcArity c.rel) => σ (c.scope.getD i.val 0)) ∈
              CSP.booleanRelation srcArity srcSem c.rel := by
            change srcSem c.rel (List.ofFn _) = true
            have hsc : List.ofFn (fun i : Fin (srcArity c.rel) => σ (c.scope.getD i.val 0)) =
                c.scope.map σ := by
              refine List.ext_getElem (by simp [hlen]) fun j hj hk => ?_
              simp only [List.getElem_ofFn, List.getElem_map]
              rw [getD_eq_getElem_of_lt (by simpa only [List.length_map] using hk)]
            rwa [hsc]
          rw [hce] at hmem; exact hmem
        by_cases hSemp : x.S.isEmpty
        · have hfx : f x = repYesInstance Rel := by
            dsimp only [f]
            rw [(validRepABD_eq_true_iff srcArity x).mpr hWF, hallne, hSemp]; rfl
          rw [hfx]
          exact ⟨fun _ => repYesInstance_mem_RepABD arity sem,
            fun _ => ⟨hWF,
              (fun E' hE' => by rw [List.isEmpty_iff.mp hSemp] at hE'; exact nomatch hE'),
              fun E hE => (hno_expl E hE).elim⟩⟩
        · have hfx : f x = repNoInstance Rel := by
            dsimp only [f]
            rw [(validRepABD_eq_true_iff srcArity x).mpr hWF, hallne,
              Bool.eq_false_iff.mpr hSemp]; rfl
          rw [hfx]
          refine ⟨fun ⟨_, hS_ok, _⟩ => ?_, fun h => (repNoInstance_not_mem_RepABD arity sem h).elim⟩
          obtain ⟨E', hE'⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr hSemp)
          exact (hno_expl E'.toFinset (hS_ok E' hE')).elim
    · have hfx : f x = repNoInstance Rel := by
        dsimp only [f]
        rw [show validRepABD srcArity x = false from
          Bool.eq_false_iff.mpr (mt (validRepABD_eq_true_iff srcArity x).mp hWF)]; rfl
      rw [hfx]
      exact ⟨fun h => (hWF h.1).elim, fun h => (repNoInstance_not_mem_RepABD arity sem h).elim⟩
  · intro x
    by_cases hWF : x.WellFormed srcArity
    · by_cases hne : ∀ c ∈ x.kb, (CSP.booleanRelation srcArity srcSem c.rel).Nonempty
      · obtain ⟨hfx_WF, hsurj, heq⟩ := hbij x hWF hne
        have hval : validRepABD srcArity x = true := (validRepABD_eq_true_iff srcArity x).mpr hWF
        have hallne : (x.kb.all fun c => isNonEmpty c.rel) = true :=
          List.all_eq_true.mpr fun c hc => decide_eq_true (hne c hc)
        have hfx : f x = ⟨CSP.replaceGadgets B templates x.kb,
            x.H.map (2 * ·), x.M.map (2 * ·), x.S.map (List.map (2 * ·)), x.k⟩ := by
          dsimp only [f]; rw [hval, hallne]; rfl
        have hmin_iff : ∀ E₀ : Finset ℕ, IsMinExplanation srcSem x.toAbduction E₀ ↔
            IsMinExplanation sem (f x).toAbduction (E₀.image (2 * ·)) := by
          intro E₀
          refine ⟨fun ⟨hE₀, hmin⟩ => ⟨(heq E₀).mp hE₀, fun E' hss hE' => ?_⟩,
                  fun ⟨hE₀, hmin⟩ => ⟨(heq E₀).mpr hE₀, fun E'₀ hss hE'₀ => ?_⟩⟩
          · obtain ⟨E'₀, rfl, hE'₀⟩ := hsurj E' hE'
            have hss₀ : E'₀ ⊂ E₀ := by
              rw [Finset.ssubset_iff_subset_ne] at hss ⊢
              refine ⟨fun u hu => ?_, fun he => hss.2 (he ▸ rfl)⟩
              obtain ⟨v, hv, heq2⟩ := Finset.mem_image.mp (hss.1 (Finset.mem_image_of_mem _ hu))
              have : v = u := by omega
              rwa [← this]
            exact hmin E'₀ hss₀ hE'₀
          · have hss2 : E'₀.image (2 * ·) ⊂ E₀.image (2 * ·) := by
              rw [Finset.ssubset_iff_subset_ne] at hss ⊢
              refine ⟨Finset.image_subset_image hss.1, fun he => hss.2 ?_⟩
              ext u
              constructor
              · intro hu; exact hss.1 hu
              · intro hu
                have := he ▸ Finset.mem_image_of_mem (2 * ·) hu
                obtain ⟨v, hv, heq2⟩ := Finset.mem_image.mp this
                have : v = u := by omega
                rwa [← this]
            exact hmin (E'₀.image (2 * ·)) hss2 ((heq E'₀).mp hE'₀)
        refine ⟨fun ⟨_, hS_ok, hrep⟩ => ⟨hfx_WF, fun E' hE' => ?_, fun E hE => ?_⟩,
                fun ⟨_, hS_ok, hrep⟩ => ⟨hWF, fun E'₀ hE'₀ => ?_, fun E₀ hE₀ => ?_⟩⟩
        · rw [hfx] at hE'; obtain ⟨E'₀, hE'₀, rfl⟩ := List.mem_map.mp hE'
          rw [toFinset_map_eq_image]; exact (hmin_iff E'₀.toFinset).mp (hS_ok E'₀ hE'₀)
        · obtain ⟨E₀, rfl, hE₀⟩ := hsurj E hE.1
          obtain ⟨E', hE', hd⟩ := hrep E₀ ((hmin_iff E₀).mpr hE)
          refine ⟨E'.map (2 * ·), by rw [hfx]; exact List.mem_map.mpr ⟨E', hE', rfl⟩, ?_⟩
          have hcard : symmDiffCard (E₀.image (2 * ·)) (E'.map (2 * ·)).toFinset =
              symmDiffCard E₀ E'.toFinset := by
            rw [toFinset_map_eq_image, symmDiffCard, symmDiffCard,
              symmDiff_image_of_inj (fun a b h => by omega)]
            exact Finset.card_image_of_injective _ (fun a b h => by omega)
          rw [hcard, hfx]; exact hd
        · have h1 := toFinset_map_eq_image E'₀ (2 * ·)
          exact (hmin_iff E'₀.toFinset).mpr (h1 ▸ hS_ok (E'₀.map (2 * ·))
            (by rw [hfx]; exact List.mem_map.mpr ⟨E'₀, hE'₀, rfl⟩))
        · obtain ⟨E', hE', hd⟩ := hrep (E₀.image (2 * ·)) ((hmin_iff E₀).mp hE₀)
          rw [hfx] at hE' hd
          obtain ⟨E'₀, hE'₀, rfl⟩ := List.mem_map.mp hE'
          refine ⟨E'₀, hE'₀, ?_⟩
          have hcard : symmDiffCard (E₀.image (2 * ·)) (E'₀.map (2 * ·)).toFinset =
              symmDiffCard E₀ E'₀.toFinset := by
            rw [toFinset_map_eq_image, symmDiffCard, symmDiffCard,
              symmDiff_image_of_inj (fun a b h => by omega)]
            exact Finset.card_image_of_injective _ (fun a b h => by omega)
          rwa [hcard] at hd
      · have hallne : (x.kb.all fun c => isNonEmpty c.rel) = false := by
          rw [List.all_eq_false]; push Not at hne; obtain ⟨c, hc, hce⟩ := hne
          exact ⟨c, hc, by simp [isNonEmpty, hce]⟩
        have hno_expl : ∀ E, ¬IsExplanation srcSem x.toAbduction E := by
          rintro E ⟨_, ⟨σ, hσ, _⟩, _⟩
          push Not at hne; obtain ⟨c, hc, hce⟩ := hne
          have := (List.all_eq_true.mp hσ) c hc
          have hlen := hWF.1.1 c hc
          have hmem : (fun i : Fin (srcArity c.rel) => σ (c.scope.getD i.val 0)) ∈
              CSP.booleanRelation srcArity srcSem c.rel := by
            change srcSem c.rel (List.ofFn _) = true
            have hsc : List.ofFn (fun i : Fin (srcArity c.rel) => σ (c.scope.getD i.val 0)) =
                c.scope.map σ := by
              refine List.ext_getElem (by simp [hlen]) fun j hj hk => ?_
              simp only [List.getElem_ofFn, List.getElem_map]
              rw [getD_eq_getElem_of_lt (by simpa only [List.length_map] using hk)]
            rwa [hsc]
          rw [hce] at hmem; exact hmem
        by_cases hSemp : x.S.isEmpty
        · have hfx : f x = repYesInstance Rel := by
            dsimp only [f]
            rw [(validRepABD_eq_true_iff srcArity x).mpr hWF, hallne, hSemp]; rfl
          rw [hfx]
          exact ⟨fun _ => repYesInstance_mem_RepABDsub arity sem,
            fun _ => ⟨hWF,
              (fun E' hE' => by rw [List.isEmpty_iff.mp hSemp] at hE'; exact nomatch hE'),
              fun E hE => (hno_expl E hE.1).elim⟩⟩
        · have hfx : f x = repNoInstance Rel := by
            dsimp only [f]
            rw [(validRepABD_eq_true_iff srcArity x).mpr hWF, hallne,
              Bool.eq_false_iff.mpr hSemp]; rfl
          rw [hfx]
          refine ⟨fun ⟨_, hS_ok, _⟩ => ?_,
            fun h => (repNoInstance_not_mem_RepABDsub arity sem h).elim⟩
          obtain ⟨E', hE'⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr hSemp)
          exact (hno_expl E'.toFinset (hS_ok E' hE').1).elim
    · have hfx : f x = repNoInstance Rel := by
        dsimp only [f]
        rw [show validRepABD srcArity x = false from
          Bool.eq_false_iff.mpr (mt (validRepABD_eq_true_iff srcArity x).mp hWF)]; rfl
      rw [hfx]
      exact ⟨fun h => (hWF h.1).elim, fun h => (repNoInstance_not_mem_RepABDsub arity sem h).elim⟩
  · intro x; unfold f paramK; split_ifs <;> simp [repYesInstance, repNoInstance]
  · intro x; unfold f paramH
    split_ifs
    · have hsub : (x.H.map (2 * ·)).dedup.length = x.H.dedup.length := by
        rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),
            ← List.toFinset_card_of_nodup (List.nodup_dedup _),
            List.toFinset_dedup, List.toFinset_dedup, toFinset_map_eq_image]
        exact Finset.card_image_of_injective _ (fun a b h => by omega)
      exact le_of_eq hsub
    · simp [repYesInstance]
    · simp [repNoInstance]
    · simp [repNoInstance]
  · intro x; unfold f paramM
    split_ifs
    · have hsub : (x.M.map (2 * ·)).dedup.length = x.M.dedup.length := by
        rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),
            ← List.toFinset_card_of_nodup (List.nodup_dedup _),
            List.toFinset_dedup, List.toFinset_dedup, toFinset_map_eq_image]
        exact Finset.card_image_of_injective _ (fun a b h => by omega)
      exact le_of_eq hsub
    · simp [repYesInstance]
    · simp [repNoInstance]
    · simp [repNoInstance]
  · intro x; unfold f paramS; split_ifs <;> simp [repYesInstance, repNoInstance]

/-! ### Lemma 4.3 (`lem:ABD-to-RepABD`) and Lemma 4.8 (`lem:ABD-to-RepABDsub`) -/

/-- Every explanation contains a subset-minimal explanation (since `E` is finite). -/
theorem exists_minExplanation_of_explanation {Rel : Type} (sem : Rel → List Bool → Bool)
    (I : AbductionInstance Rel) {E : Finset ℕ} (hE : IsExplanation sem I E) :
    ∃ E₀ : Finset ℕ, E₀ ⊆ E ∧ IsMinExplanation sem I E₀ := by
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases hmin : ∀ E' ⊂ E, ¬IsExplanation sem I E'
    · exact ⟨E, Finset.Subset.refl E, hE, hmin⟩
    · push Not at hmin
      obtain ⟨E', hss, hE'⟩ := hmin
      have hlt : E'.card < n := hn ▸ Finset.card_lt_card hss
      obtain ⟨E₀, hE₀sub, hE₀min⟩ := ih E'.card hlt hE' rfl
      exact ⟨E₀, Finset.Subset.trans hE₀sub (Finset.ssubset_iff_subset_ne.mp hss).1, hE₀min⟩

/-- **Lemma 4.3** and **Lemma 4.8**
of `arXiv:2607.21183`: a single polynomial-time many-one reduction `I ↦ (KB, H, M, ∅, 1)` reduces
`¬ABD(Γ)` simultaneously to `RepABD(Γ)` and `RepABDsub(Γ)`, preserving `|H|` (`paramH (r I) ≤ |H|`)
and mapping to `|S| ≤ 1` (`|S| = 0` on well-formed inputs). -/
theorem lemma_ABD_to_RepABD_and_RepABDsub {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ∃ r : AbductionInstance Rel → RepABDInstance Rel,
      ComputableInPolyTime r (encAbductionInstance encRel) (encRepABDInstance encRel) ∧
      (∀ I, I ∈ (ABD arity sem)ᶜ ↔ r I ∈ RepABD arity sem) ∧
      (∀ I, I ∈ (ABD arity sem)ᶜ ↔ r I ∈ RepABDsub arity sem) ∧
      (∀ I, paramH (r I) ≤ I.H.dedup.length) ∧
      (∀ I, paramS (r I) ≤ 1) := by
  classical
  let r : AbductionInstance Rel → RepABDInstance Rel := fun I =>
    if validAbduction arity I then ⟨I.kb, I.H, I.M, [], 1⟩ else repYesInstance Rel
  have hr : ComputableInPolyTime r (encAbductionInstance encRel) (encRepABDInstance encRel) := by
    have hkb := encAbductionInstance_kb_polyTime encRel
    have hH := encAbductionInstance_H_polyTime encRel
    have hM := encAbductionInstance_M_polyTime encRel
    have hval : ComputableInPolyTime (validAbduction arity)
      (encAbductionInstance encRel) encBool := by
      have h1 := (CSP.computableInPolyTime_validArity encRel arity).comp hkb
      have hvars : ComputableInPolyTime (fun I : AbductionInstance Rel => I.kb.vars)
          (encAbductionInstance encRel) (encList encNat) := by
        unfold CSP.vars
        exact flatMapWithInput hkb (encConstraint_scope_polyTime (snd _ _))
      have h2 : ComputableInPolyTime
          (fun I : AbductionInstance Rel => I.H.all fun v => I.kb.vars.contains v)
          (encAbductionInstance encRel) encBool :=
        allWithInput hH (contains (hvars.comp (fst _ _)) (snd _ _))
      have h3 : ComputableInPolyTime
          (fun I : AbductionInstance Rel => I.M.all fun v => I.kb.vars.contains v)
          (encAbductionInstance encRel) encBool :=
        allWithInput hM (contains (hvars.comp (fst _ _)) (snd _ _))
      unfold validAbduction
      exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)
    exact hval.ite
      (encRepABDInstance_mk_polyTime encRel hkb hH hM (const []) (const 1))
      (const (repYesInstance Rel))
  refine ⟨r, hr, fun I => ?_, fun I => ?_, fun I => ?_, fun I => ?_⟩
  · by_cases hWF : I.WellFormed arity
    · have hval : validAbduction arity I = true := (validAbduction_eq_true_iff arity I).mpr hWF
      simp only [r, hval, ↓reduceIte, Set.mem_compl_iff, ABD, Set.mem_ofPred_eq, RepABD,
        RepABDInstance.WellFormed, RepABDInstance.toAbduction, List.not_mem_nil, false_and,
        exists_false, imp_false]
      exact ⟨fun h => ⟨⟨hWF, le_rfl, (fun _ hE => nomatch hE)⟩, (fun _ hE => nomatch hE),
        fun E hE => h ⟨hWF, E, hE⟩⟩,
             fun ⟨_, _, hno⟩ ⟨_, E, hE⟩ => hno E hE⟩
    · have hval : validAbduction arity I = false :=
        Bool.eq_false_iff.mpr (mt (validAbduction_eq_true_iff arity I).mp hWF)
      simp only [r, hval, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, ABD, Set.mem_ofPred_eq]
      exact ⟨fun _ => repYesInstance_mem_RepABD arity sem, fun _ h => hWF h.1⟩
  · by_cases hWF : I.WellFormed arity
    · have hval : validAbduction arity I = true := (validAbduction_eq_true_iff arity I).mpr hWF
      simp only [r, hval, ↓reduceIte, Set.mem_compl_iff, ABD, Set.mem_ofPred_eq, RepABDsub,
        RepABDInstance.WellFormed, RepABDInstance.toAbduction, List.not_mem_nil, false_and,
        exists_false, imp_false]
      exact ⟨fun h => ⟨⟨hWF, le_rfl, (fun _ hE => nomatch hE)⟩, (fun _ hE => nomatch hE),
        fun E hE => h ⟨hWF, E, hE.1⟩⟩,
             fun ⟨_, _, hno⟩ ⟨_, E, hE⟩ =>
               let ⟨E₀, _, hE₀⟩ := exists_minExplanation_of_explanation sem I hE
               hno E₀ hE₀⟩
    · have hval : validAbduction arity I = false :=
        Bool.eq_false_iff.mpr (mt (validAbduction_eq_true_iff arity I).mp hWF)
      simp only [r, hval, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, ABD, Set.mem_ofPred_eq]
      exact ⟨fun _ => repYesInstance_mem_RepABDsub arity sem, fun _ h => hWF h.1⟩
  · unfold r paramH; split_ifs <;> simp [repYesInstance]
  · unfold r paramS; split_ifs <;> simp [repYesInstance]

/-- **Lemma 4.3** of `arXiv:2607.21183`:
`¬ABD(Γ) ≤^P_m RepABD(Γ)`. -/
theorem lemma_ABD_to_RepABD {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    PolyTimeReducible (encAbductionInstance encRel) (encRepABDInstance encRel)
      (ABD arity sem)ᶜ (RepABD arity sem) :=
  let ⟨r, hr, hiff, _, _, _⟩ := lemma_ABD_to_RepABD_and_RepABDsub encRel arity sem
  ⟨r, hr, hiff⟩

/-- **Lemma 4.8** of `arXiv:2607.21183`:
`¬ABD(Γ) ≤^P_m RepABDsub(Γ)`. -/
theorem lemma_ABD_to_RepABDsub {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    PolyTimeReducible (encAbductionInstance encRel) (encRepABDInstance encRel)
      (ABD arity sem)ᶜ (RepABDsub arity sem) :=
  let ⟨r, hr, _, hiff, _, _⟩ := lemma_ABD_to_RepABD_and_RepABDsub encRel arity sem
  ⟨r, hr, hiff⟩

end Papers.arxiv_2607_21183
