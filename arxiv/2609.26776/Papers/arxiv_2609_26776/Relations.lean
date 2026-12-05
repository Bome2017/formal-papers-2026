module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Enrique Lincovil Curivil, Alexandre
   Galvão Patriota, "Birnbaum's principles in Venn diagrams: Extended version with Lean
   verification", arXiv:2609.26776, https://arxiv.org/abs/2609.26776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Prod
public import Mathlib.Logic.Relation

/-!
# Relation-Valued Statistical Procedures and Equivalence Closures

Abstract formalization of statistical procedures as binary relations `Ev ⊆ ι × α`, output sets
`Ev(I)`, preservation classes `G_D^(α)`, composite product reports, and the equivalence-closure
chain and containment lemmas (Section 3 and Appendix A of `arXiv:2609.26776`).

## Main declarations

- `Papers.arxiv_2609_26776.Procedure`, `Papers.arxiv_2609_26776.outputSet`,
  `Papers.arxiv_2609_26776.graphProcedure`, `Papers.arxiv_2609_26776.IsFunctionProcedure`:
  set-valued procedures as subsets of `ι × α` and graph identification of functions.
- `Papers.arxiv_2609_26776.PreservesRel`, `Papers.arxiv_2609_26776.preservesClass`,
  `Papers.arxiv_2609_26776.prodProcedure`: relation-preserving procedures and composite reports.
- `Papers.arxiv_2609_26776.eqvClass`, `Papers.arxiv_2609_26776.EqvChain`,
  `Papers.arxiv_2609_26776.eqvGen_iff_eqvChain`,
  `Papers.arxiv_2609_26776.not_eqvGen_iff_disjoint_eqvClass`,
  `Papers.arxiv_2609_26776.preservesClass_antitone`,
  `Papers.arxiv_2609_26776.preservesClass_union`,
  `Papers.arxiv_2609_26776.preservesClass_ssubset_of_ssubset`,
  `Papers.arxiv_2609_26776.preservesClass_eqvGen_eq`,
  `Papers.arxiv_2609_26776.preservesRel_prodProcedure_iff`: abstract equivalence-closure and
  preservation-class results.

## Source correspondence

- `\label{procedure}`: `Procedure`, `outputSet`, `graphProcedure`, `IsFunctionProcedure`,
  `isFunctionProcedure_iff_exists_fun`.
- `\label{preserving}`: `PreservesRel`.
- `\label{joint-preserving}`: `preservesClass`.
- `\label{bl:1}`: `EqvChain`, `eqvGen_iff_eqvChain`.
- `\label{bl:3}`: `eqvClass`, `not_eqvGen_iff_disjoint_eqvClass`,
  `not_eqvGen_iff_inter_eqvClass_eq_empty`.
- `\label{lemma-a}`: `preservesClass_antitone`, `preservesClass_union`.
- `\label{lemma-b}`: `preservesClass_ssubset_of_ssubset`.
- `\label{FT}`: `preservesClass_eqvGen_eq`.
- Section 4 composite-report remark: `prodProcedure`, `preservesRel_prodProcedure_of`,
  `preservesRel_prodProcedure_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2609_26776

section Procedures

universe u v w

variable {ι : Type u} {α : Type v} {β : Type w}

/-- A statistical procedure with domain `ι` and codomain `α` is a binary relation `Ev ⊆ ι × α`. -/
abbrev Procedure (ι : Type u) (α : Type v) : Type (max u v) := Set (ι × α)

/-- The output set `Ev(i) = {a ∈ α | (i, a) ∈ Ev}` assigned by procedure `Ev` at `i`. -/
def outputSet (Ev : Procedure ι α) (i : ι) : Set α := {a | (i, a) ∈ Ev}

/-- Definitional unfolding of `outputSet`. -/
lemma outputSet_def (Ev : Procedure ι α) (i : ι) :
    outputSet Ev i = {a | (i, a) ∈ Ev} := rfl

/-- Membership characterization for `outputSet`. -/
@[simp, grind =]
lemma mem_outputSet_iff (Ev : Procedure ι α) (i : ι) (a : α) :
    a ∈ outputSet Ev i ↔ (i, a) ∈ Ev := Iff.rfl

/-- Two procedures coincide iff all their output sets coincide. -/
theorem procedure_ext_outputSet {Ev₁ Ev₂ : Procedure ι α}
    (h : ∀ i, outputSet Ev₁ i = outputSet Ev₂ i) : Ev₁ = Ev₂ := by
  ext ⟨i, a⟩
  exact Set.ext_iff.mp (h i) a

/-- The graph relation `{(i, f i) | i ∈ ι}` identifying a function `f : ι → α` as a procedure. -/
def graphProcedure (f : ι → α) : Procedure ι α := {p | p.2 = f p.1}

/-- Definitional unfolding of `graphProcedure`. -/
lemma graphProcedure_def (f : ι → α) :
    graphProcedure f = {p | p.2 = f p.1} := rfl

/-- Membership characterization for `graphProcedure`. -/
@[simp, grind =]
lemma mem_graphProcedure_iff (f : ι → α) (p : ι × α) :
    p ∈ graphProcedure f ↔ p.2 = f p.1 := Iff.rfl

/-- The output set of `graphProcedure f` at `i` is the singleton `{f i}`. -/
@[simp, grind =]
lemma outputSet_graphProcedure (f : ι → α) (i : ι) :
    outputSet (graphProcedure f) i = {f i} := by
  ext a
  simp

/-- A procedure is an ordinary function iff every output set has a unique element. -/
def IsFunctionProcedure (Ev : Procedure ι α) : Prop :=
  ∀ i : ι, ∃! a : α, a ∈ outputSet Ev i

/-- Definitional unfolding of `IsFunctionProcedure`. -/
lemma isFunctionProcedure_def (Ev : Procedure ι α) :
    IsFunctionProcedure Ev = ∀ i : ι, ∃! a : α, a ∈ outputSet Ev i := rfl

/-- Characterization of `IsFunctionProcedure`. -/
@[simp, grind =]
lemma isFunctionProcedure_iff (Ev : Procedure ι α) :
    IsFunctionProcedure Ev ↔ ∀ i : ι, ∃! a : α, a ∈ outputSet Ev i := Iff.rfl

/-- Every `graphProcedure f` satisfies `IsFunctionProcedure`. -/
theorem isFunctionProcedure_graphProcedure (f : ι → α) :
    IsFunctionProcedure (graphProcedure f) := by
  intro i
  exact ⟨f i, by simp, fun a ha ↦ by simpa using ha⟩

/-- A procedure `Ev` satisfies `IsFunctionProcedure` iff it equals `graphProcedure f` for some
function `f : ι → α`. -/
theorem isFunctionProcedure_iff_exists_fun (Ev : Procedure ι α) :
    IsFunctionProcedure Ev ↔ ∃ f : ι → α, Ev = graphProcedure f := by
  constructor
  · intro h
    choose f hf using fun i ↦ (h i).exists
    refine ⟨f, procedure_ext_outputSet fun i ↦ ?_⟩
    rw [outputSet_graphProcedure]
    ext a
    exact ⟨fun ha ↦ (h i).unique ha (hf i), fun ha ↦ by
      rw [Set.mem_singleton_iff] at ha; exact ha ▸ hf i⟩
  · rintro ⟨f, rfl⟩
    exact isFunctionProcedure_graphProcedure f

/-- A procedure `Ev` preserves a binary relation `D` on `ι` if `D i₁ i₂` implies
`Ev(i₁) = Ev(i₂)`. -/
def PreservesRel (D : ι → ι → Prop) (Ev : Procedure ι α) : Prop :=
  ∀ ⦃i₁ i₂ : ι⦄, D i₁ i₂ → outputSet Ev i₁ = outputSet Ev i₂

/-- Definitional unfolding of `PreservesRel`. -/
lemma preservesRel_def (D : ι → ι → Prop) (Ev : Procedure ι α) :
    PreservesRel D Ev = ∀ ⦃i₁ i₂ : ι⦄, D i₁ i₂ → outputSet Ev i₁ = outputSet Ev i₂ := rfl

/-- Characterization of `PreservesRel`. -/
@[simp, grind =]
lemma preservesRel_iff (D : ι → ι → Prop) (Ev : Procedure ι α) :
    PreservesRel D Ev ↔ ∀ ⦃i₁ i₂ : ι⦄, D i₁ i₂ → outputSet Ev i₁ = outputSet Ev i₂ := Iff.rfl

/-- A graph procedure `graphProcedure f` preserves `D` iff `f` is constant on `D`-related pairs. -/
@[grind =]
lemma preservesRel_graphProcedure_iff (D : ι → ι → Prop) (f : ι → α) :
    PreservesRel D (graphProcedure f) ↔ ∀ ⦃i₁ i₂ : ι⦄, D i₁ i₂ → f i₁ = f i₂ := by
  simp [preservesRel_iff]

/-- The class `G_D^(α)` of all procedures with codomain `α` preserving `D`. -/
def preservesClass (D : ι → ι → Prop) (α : Type v) : Set (Procedure ι α) :=
  {Ev | PreservesRel D Ev}

/-- Definitional unfolding of `preservesClass`. -/
lemma preservesClass_def (D : ι → ι → Prop) (α : Type v) :
    preservesClass D α = {Ev | PreservesRel D Ev} := rfl

/-- Membership characterization for `preservesClass`. -/
@[simp, grind =]
lemma mem_preservesClass_iff (D : ι → ι → Prop) (Ev : Procedure ι α) :
    Ev ∈ preservesClass D α ↔ PreservesRel D Ev := Iff.rfl

/-- The empty procedure preserves every relation, so `preservesClass D α` is always nonempty. -/
theorem preservesClass_nonempty (D : ι → ι → Prop) (α : Type v) :
    (preservesClass D α).Nonempty :=
  ⟨∅, fun _ _ _ ↦ rfl⟩

/-- The composite product procedure associating `(i, (a₁, a₂))` iff `(i, a₁) ∈ Ev₁` and
`(i, a₂) ∈ Ev₂`. -/
def prodProcedure (Ev₁ : Procedure ι α) (Ev₂ : Procedure ι β) : Procedure ι (α × β) :=
  {p | (p.1, p.2.1) ∈ Ev₁ ∧ (p.1, p.2.2) ∈ Ev₂}

/-- Definitional unfolding of `prodProcedure`. -/
lemma prodProcedure_def (Ev₁ : Procedure ι α) (Ev₂ : Procedure ι β) :
    prodProcedure Ev₁ Ev₂ = {p | (p.1, p.2.1) ∈ Ev₁ ∧ (p.1, p.2.2) ∈ Ev₂} := rfl

/-- Membership characterization for `prodProcedure`. -/
@[simp, grind =]
lemma mem_prodProcedure_iff (Ev₁ : Procedure ι α) (Ev₂ : Procedure ι β) (p : ι × (α × β)) :
    p ∈ prodProcedure Ev₁ Ev₂ ↔ (p.1, p.2.1) ∈ Ev₁ ∧ (p.1, p.2.2) ∈ Ev₂ := Iff.rfl

/-- Output set of a composite product procedure. -/
@[simp, grind =]
theorem outputSet_prodProcedure (Ev₁ : Procedure ι α) (Ev₂ : Procedure ι β) (i : ι) :
    outputSet (prodProcedure Ev₁ Ev₂) i = outputSet Ev₁ i ×ˢ outputSet Ev₂ i := by
  ext ⟨a₁, a₂⟩
  simp

/-- If both components preserve `D`, then their composite product procedure preserves `D`. -/
theorem preservesRel_prodProcedure_of {D : ι → ι → Prop}
    {Ev₁ : Procedure ι α} {Ev₂ : Procedure ι β}
    (h₁ : PreservesRel D Ev₁) (h₂ : PreservesRel D Ev₂) :
    PreservesRel D (prodProcedure Ev₁ Ev₂) := by
  intro i₁ i₂ hij
  rw [outputSet_prodProcedure, outputSet_prodProcedure, h₁ hij, h₂ hij]

/-- A composite product procedure with everywhere nonempty component output sets preserves `D`
iff both components preserve `D`. -/
theorem preservesRel_prodProcedure_iff {D : ι → ι → Prop}
    {Ev₁ : Procedure ι α} {Ev₂ : Procedure ι β}
    (hne : ∀ i : ι, (outputSet Ev₁ i).Nonempty ∧ (outputSet Ev₂ i).Nonempty) :
    PreservesRel D (prodProcedure Ev₁ Ev₂) ↔ PreservesRel D Ev₁ ∧ PreservesRel D Ev₂ := by
  refine ⟨fun h ↦ ⟨fun i₁ i₂ hij ↦ ?_, fun i₁ i₂ hij ↦ ?_⟩,
    fun h ↦ preservesRel_prodProcedure_of h.1 h.2⟩
  · have hprod : outputSet Ev₁ i₁ ×ˢ outputSet Ev₂ i₁ = outputSet Ev₁ i₂ ×ˢ outputSet Ev₂ i₂ := by
      simpa only [outputSet_prodProcedure] using h hij
    obtain ⟨b₁, hb₁⟩ := (hne i₁).2
    obtain ⟨b₂, hb₂⟩ := (hne i₂).2
    ext a
    constructor
    · intro ha
      have hmem : (a, b₁) ∈ outputSet Ev₁ i₂ ×ˢ outputSet Ev₂ i₂ := by
        rw [← hprod]
        exact ⟨ha, hb₁⟩
      exact hmem.1
    · intro ha
      have hmem : (a, b₂) ∈ outputSet Ev₁ i₁ ×ˢ outputSet Ev₂ i₁ := by
        rw [hprod]
        exact ⟨ha, hb₂⟩
      exact hmem.1
  · have hprod : outputSet Ev₁ i₁ ×ˢ outputSet Ev₂ i₁ = outputSet Ev₁ i₂ ×ˢ outputSet Ev₂ i₂ := by
      simpa only [outputSet_prodProcedure] using h hij
    obtain ⟨a₁, ha₁⟩ := (hne i₁).1
    obtain ⟨a₂, ha₂⟩ := (hne i₂).1
    ext b
    constructor
    · intro hb
      have hmem : (a₁, b) ∈ outputSet Ev₁ i₂ ×ˢ outputSet Ev₂ i₂ := by
        rw [← hprod]
        exact ⟨ha₁, hb⟩
      exact hmem.2
    · intro hb
      have hmem : (a₂, b) ∈ outputSet Ev₁ i₁ ×ˢ outputSet Ev₂ i₁ := by
        rw [hprod]
        exact ⟨ha₂, hb⟩
      exact hmem.2

end Procedures

section EquivalenceClosures

universe u v

variable {ι : Type u} {α : Type v}

/-- Equivalence class of `i₀` under the equivalence closure `Relation.EqvGen D`. -/
def eqvClass (D : ι → ι → Prop) (i₀ : ι) : Set ι :=
  {i | Relation.EqvGen D i₀ i}

/-- Definitional unfolding of `eqvClass`. -/
lemma eqvClass_def (D : ι → ι → Prop) (i₀ : ι) :
    eqvClass D i₀ = {i | Relation.EqvGen D i₀ i} := rfl

/-- Membership characterization for `eqvClass`. -/
@[simp, grind =]
lemma mem_eqvClass_iff (D : ι → ι → Prop) (i₀ i : ι) :
    i ∈ eqvClass D i₀ ↔ Relation.EqvGen D i₀ i := Iff.rfl

/-- Explicit finite undirected chain predicate for `D ∪ Eq`: there exist `n ≥ 1` and points
`c 0, ..., c (n - 1)` joining `i'` to `i''` by forward or backward `(D ∪ Eq)`-steps. -/
def EqvChain (D : ι → ι → Prop) (i' i'' : ι) : Prop :=
  ∃ (n : ℕ) (hn : 1 ≤ n) (c : Fin n → ι),
    c ⟨0, hn⟩ = i' ∧
    c ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = i'' ∧
    ∀ (j : ℕ) (hj : j + 1 < n),
      (D (c ⟨j, Nat.lt_of_succ_lt hj⟩) (c ⟨j + 1, hj⟩) ∨
        c ⟨j, Nat.lt_of_succ_lt hj⟩ = c ⟨j + 1, hj⟩) ∨
      (D (c ⟨j + 1, hj⟩) (c ⟨j, Nat.lt_of_succ_lt hj⟩) ∨
        c ⟨j + 1, hj⟩ = c ⟨j, Nat.lt_of_succ_lt hj⟩)

/-- Definitional unfolding of `EqvChain`. -/
lemma eqvChain_def (D : ι → ι → Prop) (i' i'' : ι) :
    EqvChain D i' i'' =
      ∃ (n : ℕ) (hn : 1 ≤ n) (c : Fin n → ι),
        c ⟨0, hn⟩ = i' ∧
        c ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = i'' ∧
        ∀ (j : ℕ) (hj : j + 1 < n),
          (D (c ⟨j, Nat.lt_of_succ_lt hj⟩) (c ⟨j + 1, hj⟩) ∨
            c ⟨j, Nat.lt_of_succ_lt hj⟩ = c ⟨j + 1, hj⟩) ∨
          (D (c ⟨j + 1, hj⟩) (c ⟨j, Nat.lt_of_succ_lt hj⟩) ∨
            c ⟨j + 1, hj⟩ = c ⟨j, Nat.lt_of_succ_lt hj⟩) := rfl

private lemma eqvChain_refl (D : ι → ι → Prop) (i : ι) : EqvChain D i i := by
  refine ⟨1, le_rfl, fun _ ↦ i, rfl, rfl, fun j hj ↦ ?_⟩
  omega

private lemma eqvChain_single (D : ι → ι → Prop) {i₁ i₂ : ι} (h : D i₁ i₂) :
    EqvChain D i₁ i₂ := by
  refine ⟨2, by omega, fun k ↦ if k.val = 0 then i₁ else i₂, rfl, rfl, fun j hj ↦ ?_⟩
  have hj0 : j = 0 := by omega
  subst hj0
  exact Or.inl (Or.inl h)

private lemma eqvChain_symm (D : ι → ι → Prop) {i₁ i₂ : ι} (h : EqvChain D i₁ i₂) :
    EqvChain D i₂ i₁ := by
  rcases h with ⟨n, hn, c, h0, hlast, hstep⟩
  refine ⟨n, hn, fun k ↦ c ⟨n - 1 - k.val, by omega⟩, ?_, ?_, fun j hj ↦ ?_⟩
  · simpa using hlast
  · have heq : n - 1 - (n - 1) = 0 := by omega
    simpa [heq] using h0
  · have hstep' := hstep (n - 2 - j) (by omega)
    have hidx1 : n - 1 - j = n - 2 - j + 1 := by omega
    have hidx2 : n - 1 - (j + 1) = n - 2 - j := by omega
    rcases hstep' with hfwd | hbwd
    · right
      simpa [hidx1, hidx2] using hfwd
    · left
      simpa [hidx1, hidx2] using hbwd

private lemma eqvChain_trans (D : ι → ι → Prop) {i₁ i₂ i₃ : ι}
    (h₁₂ : EqvChain D i₁ i₂) (h₂₃ : EqvChain D i₂ i₃) : EqvChain D i₁ i₃ := by
  rcases h₁₂ with ⟨n, hn, c₁, h₁0, h₁last, h₁step⟩
  rcases h₂₃ with ⟨m, hm, c₂, h₂0, h₂last, h₂step⟩
  let c : Fin (n + m) → ι := fun k ↦
    if hk : k.val < n then c₁ ⟨k.val, hk⟩ else c₂ ⟨k.val - n, by omega⟩
  have hn0 : (0 : ℕ) < n := hn
  refine ⟨n + m, by omega, c, ?_, ?_, fun j hj ↦ ?_⟩
  · simpa [c, hn0] using h₁0
  · have hnot : ¬ (n + m - 1 < n) := by omega
    have hsub : n + m - 1 - n = m - 1 := by omega
    simp [c, hnot, hsub, h₂last]
  · by_cases hj1 : j + 1 < n
    · have hj0 : j < n := by omega
      simpa [c, hj0, hj1] using h₁step j hj1
    · by_cases hj0 : j < n
      · have hjn : j = n - 1 := by omega
        have hnot : ¬ (j + 1 < n) := hj1
        have hsub : j + 1 - n = 0 := by omega
        have heq1 : c ⟨j, by omega⟩ = i₂ := by
          simp only [c, hj0, ↓reduceDIte]
          subst hjn
          exact h₁last
        have heq2 : c ⟨j + 1, hj⟩ = i₂ := by
          simpa [c, hnot, hsub] using h₂0
        exact Or.inl (Or.inr (heq1.trans heq2.symm))
      · have hnot1 : ¬ (j + 1 < n) := hj1
        have hs : j + 1 - n = (j - n) + 1 := by omega
        have hs' : j - n + 1 < m := by omega
        simpa [c, hj0, hnot1, hs] using h₂step (j - n) hs'

private lemma eqvGen_of_eqvChain (D : ι → ι → Prop) {i' i'' : ι} (h : EqvChain D i' i'') :
    Relation.EqvGen D i' i'' := by
  rcases h with ⟨n, hn, c, h0, hlast, hstep⟩
  have hprefix : ∀ (k : ℕ) (hk : k < n), Relation.EqvGen D (c ⟨0, hn⟩) (c ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Relation.EqvGen.refl _
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hprev := ih hk'
      have hjk := hstep k hk
      rcases hjk with (hd | heq) | (hd | heq)
      · exact Relation.EqvGen.trans _ _ _ hprev (Relation.EqvGen.rel _ _ hd)
      · rw [heq] at hprev
        exact hprev
      · exact Relation.EqvGen.trans _ _ _ hprev
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hd))
      · rw [← heq] at hprev
        exact hprev
  rw [← h0, ← hlast]
  exact hprefix (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)

/-- Chain characterization of equivalence closure: `(i', i'') ∈ EqvGen D` iff `i'` and `i''`
are joined by a finite undirected chain of `(D ∪ Eq)`-steps. -/
theorem eqvGen_iff_eqvChain (D : ι → ι → Prop) (i' i'' : ι) :
    Relation.EqvGen D i' i'' ↔ EqvChain D i' i'' := by
  constructor
  · intro h
    induction h with
    | rel _ _ hrel => exact eqvChain_single D hrel
    | refl _ => exact eqvChain_refl D _
    | symm _ _ _ ih => exact eqvChain_symm D ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact eqvChain_trans D ih₁ ih₂
  · exact eqvGen_of_eqvChain D

/-- Disjointness criterion for equivalence classes: `¬ EqvGen D i₁ i₂` iff the equivalence
classes `eqvClass D i₁` and `eqvClass D i₂` are disjoint. -/
theorem not_eqvGen_iff_disjoint_eqvClass (D : ι → ι → Prop) (i₁ i₂ : ι) :
    ¬ Relation.EqvGen D i₁ i₂ ↔ Disjoint (eqvClass D i₁) (eqvClass D i₂) := by
  constructor
  · intro hnot
    rw [Set.disjoint_left]
    intro i hi₁ hi₂
    exact hnot (Relation.EqvGen.trans _ _ _ hi₁ (Relation.EqvGen.symm _ _ hi₂))
  · intro hdisj hij
    exact Set.disjoint_left.mp hdisj hij (Relation.EqvGen.refl i₂)

/-- Intersection characterization of disjoint equivalence classes: `¬ EqvGen D i₁ i₂` iff
`eqvClass D i₁ ∩ eqvClass D i₂ = ∅`. -/
theorem not_eqvGen_iff_inter_eqvClass_eq_empty (D : ι → ι → Prop) (i₁ i₂ : ι) :
    ¬ Relation.EqvGen D i₁ i₂ ↔ eqvClass D i₁ ∩ eqvClass D i₂ = ∅ := by
  rw [not_eqvGen_iff_disjoint_eqvClass, Set.disjoint_iff_inter_eq_empty]

/-- Antitonicity of preservation classes: if `D₁ ≤ D₂`, then `G_{D₂}^(α) ⊆ G_{D₁}^(α)`. -/
theorem preservesClass_antitone {D₁ D₂ : ι → ι → Prop} (h : ∀ i₁ i₂, D₁ i₁ i₂ → D₂ i₁ i₂)
    (α : Type v) : preservesClass D₂ α ⊆ preservesClass D₁ α := by
  intro Ev hEv i₁ i₂ h₁₂
  exact hEv (h i₁ i₂ h₁₂)

/-- Union-to-intersection law: `G_{D₁ ∪ D₂}^(α) = G_{D₁}^(α) ∩ G_{D₂}^(α)`. -/
theorem preservesClass_union (D₁ D₂ : ι → ι → Prop) (α : Type v) :
    preservesClass (fun i₁ i₂ ↦ D₁ i₁ i₂ ∨ D₂ i₁ i₂) α =
      preservesClass D₁ α ∩ preservesClass D₂ α := by
  ext Ev
  simp only [mem_preservesClass_iff, preservesRel_iff, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun i₁ i₂ h₁ ↦ h (Or.inl h₁), fun i₁ i₂ h₂ ↦ h (Or.inr h₂)⟩
  · rintro ⟨h₁, h₂⟩ i₁ i₂ (h12 | h12)
    · exact h₁ h12
    · exact h₂ h12

/-- Strict inclusion of preservation classes when `D₁` is an equivalence relation strictly
contained in `D₂` and the codomain `α` is nonempty. -/
theorem preservesClass_ssubset_of_ssubset [Nonempty α] {D₁ D₂ : ι → ι → Prop}
    (heq₁ : Equivalence D₁)
    (hsub : ∀ i₁ i₂, D₁ i₁ i₂ → D₂ i₁ i₂)
    (hstrict : ∃ i' i'' : ι, D₂ i' i'' ∧ ¬ D₁ i' i'') :
    preservesClass D₂ α ⊂ preservesClass D₁ α := by
  refine ⟨preservesClass_antitone hsub α, fun hrev ↦ ?_⟩
  rcases hstrict with ⟨i', i'', hD₂, hnotD₁⟩
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let Ev' : Procedure ι α := {p | D₁ i' p.1 ∧ p.2 = a₀}
  have hEv'1 : Ev' ∈ preservesClass D₁ α := by
    intro i₁ i₂ h₁₂
    ext a
    simp only [mem_outputSet_iff, Set.mem_ofPred_eq, Ev']
    exact ⟨fun ⟨hi₁, ha⟩ ↦ ⟨heq₁.trans hi₁ h₁₂, ha⟩,
      fun ⟨hi₂, ha⟩ ↦ ⟨heq₁.trans hi₂ (heq₁.symm h₁₂), ha⟩⟩
  have hEv'2 : Ev' ∈ preservesClass D₂ α := hrev hEv'1
  have hout : outputSet Ev' i' = outputSet Ev' i'' := hEv'2 hD₂
  have ha₀ : a₀ ∈ outputSet Ev' i' := ⟨heq₁.refl i', rfl⟩
  rw [hout] at ha₀
  exact hnotD₁ ha₀.1

/-- Preservation of `D` coincides with preservation of its equivalence closure `EqvGen D`:
`G_{EqvGen D}^(α) = G_D^(α)`. -/
theorem preservesClass_eqvGen_eq (D : ι → ι → Prop) (α : Type v) :
    preservesClass (Relation.EqvGen D) α = preservesClass D α := by
  refine Set.Subset.antisymm
    (preservesClass_antitone (fun _ _ h ↦ Relation.EqvGen.rel _ _ h) α)
    fun Ev hEv i₁ i₂ hcl ↦ ?_
  induction hcl with
  | rel _ _ hrel => exact hEv hrel
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end EquivalenceClosures

end Papers.arxiv_2609_26776
