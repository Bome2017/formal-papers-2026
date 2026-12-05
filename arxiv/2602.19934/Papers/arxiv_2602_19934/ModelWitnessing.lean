module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Substructures
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# General Model-Theoretic Witnessing, KPT, and Herbrand Saturation

This module formalizes Section 3.1 (`witnessing.tex:5-63`) and the General KPT Theorem
(`introduction.tex:175-186`) of Ježil and Tsintsilidas (`arXiv:2602.19934`) directly on
Mathlib's `FirstOrder.Language` model theory, strictly under standard Lean axioms:

- `IsExistsElementaryEmbedding`: `∃`-elementary extensions (`witnessing.tex:7-10`).
- `ClosedUnderDefByCases`: theories whose terms are closed under definition by cases by open
  formulas (`witnessing.tex:19-22`).
- `IsConservativeOver`: `Γ`-conservativity of one theory over another (`witnessing.tex:42-44`).
- `herbrand_theorem`: Herbrand's theorem for universal first-order theories.
- `general_kpt_theorem`: General KPT Witnessing Theorem for universal theories and `Σ₁` formulas
  (`introduction.tex:175-186`).
- `herbrand_saturation_counterexample`: 2-element counterexample showing that Avigad's Herbrand
  saturation theorem (`witnessing.tex:12-17`) requires parameters from the extended model `M̂` in
  the witnessing terms `t₁, …, tₖ` when the language lacks constants naming all elements.
- `general_witnessing_theorem`: General `∀∃∀`-witnessing theorem (`theoremwitnessing`,
  `witnessing.tex:46-63`).
-/

public section

namespace Papers.arxiv_2602_19934

open FirstOrder FirstOrder.Language

universe u v w w₁ w₂

/-! ### Helper lemmas for bounded formulas and substitutions -/

/-- Substitute a term for the single bound variable (`Fin 1`) of a bounded formula
`φ : L.BoundedFormula α 1`. -/
def substBound1 {L : Language.{u, v}} {α : Type*} (φ : L.BoundedFormula α 1) (t : L.Term α) :
    L.Formula α :=
  (φ.toFormula).subst (Sum.elim Term.var fun _ => t)

theorem realize_substBound1 {L : Language.{u, v}} {α : Type*} {M : Type*} [L.Structure M]
    (φ : L.BoundedFormula α 1) (t : L.Term α) (v : α → M) :
    (substBound1 φ t).Realize v ↔ φ.Realize v ![t.realize v] := by
  have h1 : (fun a : α ⊕ Fin 1 => (Sum.elim Term.var (fun _ => t) a).realize v) =
      Sum.elim v ![t.realize v] := by
    ext (a | i)
    · simp
    · fin_cases i; simp
  rw [substBound1, Formula.Realize, BoundedFormula.realize_subst, h1]
  exact (BoundedFormula.realize_toFormula φ (Sum.elim v ![t.realize v])).trans (by
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr])

theorem isQF_toFormula {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) : φ.toFormula.IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel R _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

theorem isQF_subst {L : Language.{u, v}} {α β : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (f : α → L.Term β) : (φ.subst f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel R _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

theorem isQF_substBound1 {L : Language.{u, v}} {α : Type*}
    {φ : L.BoundedFormula α 1} (hφ : φ.IsQF) (t : L.Term α) : (substBound1 φ t).IsQF :=
  isQF_subst (isQF_toFormula hφ) _

theorem isQF_onBoundedFormula {L : Language.{u, v}} {L' : Language.{w₁, w₂}}
    (g : L →ᴸ L') {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsQF) :
    (g.onBoundedFormula φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

theorem isUniversal_onBoundedFormula {L : Language.{u, v}} {L' : Language.{w₁, w₂}}
    (g : L →ᴸ L') {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsUniversal) :
    (g.onBoundedFormula φ).IsUniversal := by
  induction hφ with
  | of_isQF h => exact (isQF_onBoundedFormula g h).isUniversal
  | all _ ih => exact ih.all

theorem isUniversal_onTheory {L : Language.{u, v}} {L' : Language.{w₁, w₂}}
    (g : L →ᴸ L') {T : L.Theory} [hT : T.IsUniversal] : (g.onTheory T).IsUniversal := by
  refine ⟨fun ψ hψ => ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := hψ
  exact isUniversal_onBoundedFormula g (hT.isUniversal_of_mem hφ)

theorem isQF_constantsVarsEquiv_symm {L : Language.{u, v}} {γ α : Type*} {n : ℕ}
    {φ : L.BoundedFormula (γ ⊕ α) n} (hφ : φ.IsQF) :
    (BoundedFormula.constantsVarsEquiv.symm φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private theorem isQF_mapTermRel {L : Language.{u, v}} {α β : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n}
    (ft : ∀ k, L.Term (α ⊕ Fin k) → L.Term (β ⊕ Fin k))
    (fr : ∀ k, L.Relations k → L.Relations k)
    (hφ : φ.IsQF) : (φ.mapTermRel ft fr (fun _ => id)).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private theorem isQF_equivSentence {L : Language.{u, v}} {α : Type*}
    {φ : L.Formula α} (hφ : φ.IsQF) : (Formula.equivSentence φ).IsQF := by
  exact isQF_constantsVarsEquiv_symm (isQF_mapTermRel _ _ hφ)

/-- Map a language with constants `L[[α]]` to `L[[β]]` along a function `f : α → β`. -/
def lhomConstantsMap (L : Language.{u, v}) {α β : Type*} (f : α → β) : L[[α]] →ᴸ L[[β]] :=
  (LHom.id L).sumMap (LHom.constantsOnMap f)

theorem lhomConstantsMap_onFunction_inl (L : Language.{u, v}) {α β : Type*} (f : α → β)
    {n : ℕ} (g : L.Functions n) :
    (lhomConstantsMap L f).onFunction (Sum.inl g) = Sum.inl g := by rfl

theorem lhomConstantsMap_onFunction_inr (L : Language.{u, v}) {α β : Type*} (f : α → β)
    (a : α) :
    (lhomConstantsMap L f).onFunction (n := 0) (Sum.inr a) = Sum.inr (f a) := by rfl

theorem lhomConstantsMap_onRelation_inl (L : Language.{u, v}) {α β : Type*} (f : α → β)
    {n : ℕ} (R : L.Relations n) :
    (lhomConstantsMap L f).onRelation (Sum.inl R) = Sum.inl R := by rfl

theorem lhomConstantsMap_comp (L : Language.{u, v}) {α β γ : Type*} (g : β → γ) (f : α → β) :
    (lhomConstantsMap L g).comp (lhomConstantsMap L f) = lhomConstantsMap L (g ∘ f) := by
  apply LHom.funext
  · funext n s; cases s with
    | inl _ => rfl
    | inr a => cases n with | zero => rfl | succ _ => exact PEmpty.elim a
  · funext n R; cases R with | inl _ => rfl | inr r₀ => exact Empty.elim r₀

theorem lhomConstantsMap_injective (L : Language.{u, v}) {α β : Type*} {f : α → β}
    (hf : Function.Injective f) : (lhomConstantsMap L f).Injective := by
  refine ⟨fun {n} g₁ g₂ h => ?_, fun {n} r₁ r₂ h => ?_⟩
  · cases g₁ with
    | inl a₁ =>
      cases g₂ with
      | inl a₂ =>
        simp only [lhomConstantsMap, LHom.sumMap_onFunction, Sum.map_inl,
          LHom.id_onFunction] at h
        injection h with h'
        exact congrArg Sum.inl h'
      | inr b₂ => simp [lhomConstantsMap] at h
    | inr b₁ =>
      cases g₂ with
      | inl a₂ => simp [lhomConstantsMap] at h
      | inr b₂ =>
        cases n with
        | zero =>
          simp only [lhomConstantsMap, LHom.sumMap_onFunction, Sum.map_inr] at h
          injection h with h'
          exact congrArg Sum.inr (hf h')
        | succ m => exact PEmpty.elim b₁
  · cases r₁ with
    | inl a₁ =>
      cases r₂ with
      | inl a₂ =>
        simp only [lhomConstantsMap, LHom.sumMap_onRelation, Sum.map_inl,
          LHom.id_onRelation] at h
        injection h with h'
        exact congrArg Sum.inl h'
      | inr b₂ => exact Empty.elim b₂
    | inr b₁ => exact Empty.elim b₁

/-- Universal closure of a `Fin m`-formula into a sentence. -/
def closeAllFin {L : Language.{u, v}} {m : ℕ} (φ : L.Formula (Fin m)) : L.Sentence :=
  (BoundedFormula.relabel Sum.inr φ).alls

theorem realize_closeAllFin {L : Language.{u, v}} {m : ℕ} {M : Type*} [L.Structure M]
    (φ : L.Formula (Fin m)) :
    M ⊨ closeAllFin φ ↔ ∀ v : Fin m → M, φ.Realize v := by
  rw [closeAllFin, Sentence.Realize, BoundedFormula.realize_alls]
  refine forall_congr' fun v => ?_
  exact Formula.realize_relabel_sumInr φ

theorem isUniversal_alls {L : Language.{u, v}} {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUniversal → φ.alls.IsUniversal
  | 0, _, h => h
  | n + 1, _, h => isUniversal_alls (n := n) h.all

theorem isUniversal_closeAllFin {L : Language.{u, v}} {m : ℕ} {φ : L.Formula (Fin m)}
    (hφ : φ.IsQF) : (closeAllFin φ).IsUniversal :=
  isUniversal_alls (hφ.relabel Sum.inr).isUniversal

/-! ### Definitions from Section 3.1 (`witnessing.tex:7-44`) -/

/-- **Definition (`witnessing.tex:7-10`)**: An `L`-embedding `f : M ↪[L] N` is an
`∃`-elementary extension if for every quantifier-free formula `φ(x̄, ȳ)` and every tuple
`ā` in `M`, `M ⊨ ∃ ȳ, φ(ā, ȳ) ↔ N ⊨ ∃ ȳ, φ(f(ā), ȳ)`. -/
@[expose] def IsExistsElementaryEmbedding {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) : Prop :=
  ∀ (m k : ℕ) (φ : L.BoundedFormula (Fin m) k), φ.IsQF → ∀ a : Fin m → M,
    (∃ y : Fin k → M, φ.Realize a y) ↔ (∃ y : Fin k → N, φ.Realize (f ∘ a) y)

/-- In an `∃`-elementary extension `f : M ↪[L] N`, any `∀∃` formula holding in `N` also holds
in `M`. -/
theorem IsExistsElementaryEmbedding.reflect_forall_exists {L : Language.{u, v}}
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N] {f : M ↪[L] N}
    (hf : IsExistsElementaryEmbedding f) {m k : ℕ} {φ : L.BoundedFormula (Fin m) k}
    (hφ : φ.IsQF) (hN : ∀ a : Fin m → N, ∃ y : Fin k → N, φ.Realize a y) :
    ∀ a : Fin m → M, ∃ y : Fin k → M, φ.Realize a y := fun a =>
  (hf m k φ hφ a).mpr (hN (f ∘ a))

/-- **Definition (`witnessing.tex:19-22`)**: An `L`-theory `T` has terms *closed under definition
by cases by open formulas* if for every quantifier-free formula `φ(x̄)` and `L`-terms
`t₁(x̄), t₂(x̄)`, there is an `L`-term `t(x̄)` such that
`T ⊨ ∀ x̄, (φ(x̄) ∧ t(x̄) = t₁(x̄)) ∨ (¬φ(x̄) ∧ t(x̄) = t₂(x̄))`. -/
@[expose]
def ClosedUnderDefByCases {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (m : ℕ) (φ : L.Formula (Fin m)), φ.IsQF → ∀ t₁ t₂ : L.Term (Fin m),
    ∃ t : L.Term (Fin m),
      T ⊨ᵇ ((φ ⊓ (t.equal t₁)) ⊔ (φ.not ⊓ (t.equal t₂)))

/-- Combining a finite nonempty disjunction of `L`-terms into a single `L`-term when `T` is closed
under definition by cases by open formulas. -/
theorem ClosedUnderDefByCases.combine_finset {L : Language.{u, v}} {T : L.Theory}
    (hcases : ClosedUnderDefByCases T) {m : ℕ} {φ : L.BoundedFormula (Fin m) 1}
    (hφ : φ.IsQF) {ts : Finset (L.Term (Fin m))} (hne : ts.Nonempty)
    (hdisj : ∀ (M : Type max u v) [L.Structure M] [M ⊨ T] [Nonempty M] (v : Fin m → M),
      ∃ t ∈ ts, φ.Realize v ![t.realize v]) :
    ∃ t : L.Term (Fin m), T ⊨ᵇ substBound1 φ t := by
  classical
  have hcomb : ∀ l : List (L.Term (Fin m)), l ≠ [] →
      ∃ s : L.Term (Fin m),
        ∀ (M : Type max u v) [L.Structure M] [M ⊨ T] [Nonempty M] (v : Fin m → M),
          (∃ t ∈ l, φ.Realize v ![t.realize v]) → φ.Realize v ![s.realize v] := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons t₁ rest ih =>
      intro _
      cases rest with
      | nil =>
        refine ⟨t₁, fun M _ _ _ v ⟨t, ht, hreal⟩ => ?_⟩
        simp only [List.mem_singleton] at ht
        rwa [← ht]
      | cons t₂ tail =>
        obtain ⟨s₂, hs₂⟩ := ih (List.cons_ne_nil t₂ tail)
        obtain ⟨s, hs⟩ := hcases m (substBound1 φ t₁) (isQF_substBound1 hφ t₁) t₁ s₂
        refine ⟨s, fun M _ _ _ v ⟨t, ht, hreal⟩ => ?_⟩
        have hM := hs.realize_formula M (v := v)
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
          Formula.realize_equal, realize_substBound1] at hM
        rcases hM with ⟨h1, hseq⟩ | ⟨hnot1, hseq⟩
        · rwa [hseq]
        · rw [hseq]
          rcases List.mem_cons.mp ht with rfl | ht_rest
          · exact (hnot1 hreal).elim
          · exact hs₂ M v ⟨t, ht_rest, hreal⟩
  obtain ⟨s, hs⟩ := hcomb ts.toList (Finset.nonempty_iff_ne_empty.mp hne |>
    fun h => by simpa using h)
  refine ⟨s, Theory.models_formula_iff.mpr fun M v => ?_⟩
  rw [realize_substBound1]
  have ⟨t, ht, hreal⟩ := hdisj M v
  exact hs M v ⟨t, Finset.mem_toList.mpr ht, hreal⟩

/-- **Definition (`witnessing.tex:42-44`)**: Given a language embedding `e : L₁ →ᴸ L₂` and a class
`Γ` of `L₁`-sentences, `T₂` is `Γ`-conservative over `T₁` if for every `φ ∈ Γ`,
`T₁ ⊨ φ ↔ T₂ ⊨ e(φ)`. -/
@[expose]
def IsConservativeOver {L₁ : Language.{u, v}} {L₂ : Language.{w₁, w₂}}
    (Γ : Set L₁.Sentence) (e : L₁ →ᴸ L₂) (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∀ φ ∈ Γ, T₁ ⊨ᵇ φ ↔ T₂ ⊨ᵇ e.onSentence φ

/-- The class of `∀∃` sentences (`∀ x₁ … xₘ, ∃ y₁ … yₖ, ψ` with `ψ` quantifier-free). -/
@[expose]
def ForallExistsSentences (L : Language.{u, v}) : Set L.Sentence :=
  { σ | ∃ (m k : ℕ) (ψ : L.BoundedFormula (Fin m) k),
    ψ.IsQF ∧ σ = (BoundedFormula.relabel Sum.inr ψ.exs).alls }

/-- If every model `M ⊨ T₁` admits an `∃`-elementary extension `M̂ ⊨ T₁` that expands to a model
of `T₂` along `e : L₁ →ᴸ L₂` (with `e.onTheory T₁ ⊆ T₂`), then `T₂` is `∀∃`-conservative over
`T₁`. -/
theorem isConservativeOver_forallExists_of_existsElementary {L₁ : Language.{u, v}}
    {L₂ : Language.{w₁, w₂}} (e : L₁ →ᴸ L₂) (T₁ : L₁.Theory) (T₂ : L₂.Theory)
    (hsub : ∀ φ ∈ T₁, T₂ ⊨ᵇ e.onSentence φ)
    (hext : ∀ (M : Theory.ModelType.{u, v, max u v} T₁),
      ∃ (Mhat : Type max u v w₁ w₂) (_ : L₂.Structure Mhat) (_ : Nonempty Mhat),
        Mhat ⊨ T₂ ∧
        let _ : L₁.Structure Mhat := e.reduct Mhat
        ∃ f : M ↪[L₁] Mhat, IsExistsElementaryEmbedding f) :
    IsConservativeOver (ForallExistsSentences L₁) e T₁ T₂ := by
  rintro σ ⟨m, k, ψ, hψ, rfl⟩
  constructor
  · intro h1
    rw [Theory.models_sentence_iff]
    intro N
    let _ : L₁.Structure N := e.reduct N
    have hNred : N ⊨ T₁ := (LHom.onTheory_model e T₁).mp (by
      rw [Theory.model_iff]
      rintro _ ⟨φ, hφ, rfl⟩
      exact (hsub φ hφ).realize_sentence N)
    have hreal : N ⊨ (BoundedFormula.relabel Sum.inr ψ.exs).alls :=
      h1.realize_sentence (Theory.ModelType.of T₁ N)
    exact (e.realize_onFormula (M := N) _).mpr hreal
  · intro h2
    rw [Theory.models_sentence_iff]
    intro M
    obtain ⟨Mhat, _, _, hMhatT₂, f, hf⟩ := hext M
    let _ : L₁.Structure Mhat := e.reduct Mhat
    have hMhat_sat : Mhat ⊨ e.onSentence (BoundedFormula.relabel Sum.inr ψ.exs).alls :=
      h2.realize_sentence (Theory.ModelType.of T₂ Mhat)
    have hred_sat : Mhat ⊨ (BoundedFormula.relabel Sum.inr ψ.exs).alls :=
      (e.realize_onFormula (M := Mhat) _).mp hMhat_sat
    rw [Sentence.Realize, BoundedFormula.realize_alls] at hred_sat ⊢
    have hred' : ∀ a : Fin m → Mhat, ∃ y : Fin k → Mhat, ψ.Realize a y := fun a => by
      have ha := hred_sat a
      rwa [Formula.realize_relabel_sumInr, BoundedFormula.realize_exs] at ha
    intro a
    rw [Formula.realize_relabel_sumInr, BoundedFormula.realize_exs]
    exact hf.reflect_forall_exists hψ hred' a

/-! ### Herbrand's Theorem for Universal Theories -/

/-- Auxiliary `L[[Fin m]]`-sentence asserting `¬ φ(c, t(c))` for a term `t : L.Term (Fin m)`. -/
def negInstSentence {L : Language.{u, v}} {m : ℕ}
    (φ : L.BoundedFormula (Fin m) 1) (t : L.Term (Fin m)) : L[[Fin m]].Sentence :=
  Formula.equivSentence (substBound1 φ t).not

theorem realize_negInstSentence {L : Language.{u, v}} {m : ℕ} {M : Type*}
    [L.Structure M] [L[[Fin m]].Structure M] [(L.lhomWithConstants (Fin m)).IsExpansionOn M]
    (φ : L.BoundedFormula (Fin m) 1) (t : L.Term (Fin m)) :
    M ⊨ negInstSentence φ t ↔
      ¬ φ.Realize (fun i : Fin m => (L.con i : M))
          ![t.realize (fun i : Fin m => (L.con i : M))] := by
  simp only [negInstSentence, Formula.realize_equivSentence, Formula.realize_not,
    realize_substBound1]

/-- **Herbrand's Theorem for Universal Theories**: If a universal `L`-theory `T` models
`∀ x̄, ∃ y, φ(x̄, y)` with `φ` quantifier-free (and `L.Term (Fin m)` nonempty), then there is a
finite nonempty set `ts` of `L`-terms such that `T ⊨ ∀ x̄, ⋁_{t ∈ ts} φ(x̄, t(x̄))`. -/
theorem herbrand_theorem {L : Language.{u, v}} {T : L.Theory} [T.IsUniversal]
    {m : ℕ} [Nonempty (L.Term (Fin m))] {φ : L.BoundedFormula (Fin m) 1} (hφ : φ.IsQF)
    (hT : T ⊨ᵇ φ.ex) :
    ∃ ts : Finset (L.Term (Fin m)), ts.Nonempty ∧
      ∀ (M : Type max u v) [L.Structure M] [M ⊨ T] [Nonempty M] (v : Fin m → M),
        ∃ t ∈ ts, φ.Realize v ![t.realize v] := by
  classical
  by_contra hnone
  push Not at hnone
  let T_ext : L[[Fin m]].Theory :=
    (L.lhomWithConstants (Fin m)).onTheory T ∪ Set.range (negInstSentence φ)
  have hfin : T_ext.IsFinitelySatisfiable := by
    intro F hF
    let ts : Finset (L.Term (Fin m)) :=
      (F.filter fun s => s ∈ Set.range (negInstSentence φ)).image
        (fun s => if hs : s ∈ Set.range (negInstSentence φ) then hs.choose
          else Classical.arbitrary _)
    let ts' : Finset (L.Term (Fin m)) := insert (Classical.arbitrary _) ts
    obtain ⟨M, hstr, hmod, hne, v, hv⟩ := hnone ts' (Finset.insert_nonempty _ _)
    let _ : (constantsOn (Fin m)).Structure M := constantsOn.structure v
    have hM_T : M ⊨ (L.lhomWithConstants (Fin m)).onTheory T :=
      (LHom.onTheory_model _ _).mpr hmod
    have hM_F : M ⊨ (F : L[[Fin m]].Theory) := by
      rw [Theory.model_iff]
      intro s hsF
      have hs := hF hsF
      rcases hs with hsT | ⟨t, rfl⟩
      · exact Theory.realize_sentence_of_mem _ hsT
      · have hmem_filt :
            negInstSentence φ t ∈ F.filter (fun s => s ∈ Set.range (negInstSentence φ)) :=
          Finset.mem_filter.mpr ⟨hsF, ⟨t, rfl⟩⟩
        have hex : negInstSentence φ t ∈ Set.range (negInstSentence φ) := ⟨t, rfl⟩
        have hchoose_eq : negInstSentence φ hex.choose = negInstSentence φ t := hex.choose_spec
        set t' := hex.choose
        have ht'_mem : t' ∈ ts' := Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨negInstSentence φ t, hmem_filt, by
            simp only [hex, ↓reduceDIte, t']⟩)
        rw [← hchoose_eq, realize_negInstSentence]
        have hcon : (fun i : Fin m => (L.con i : M)) = v := rfl
        rw [hcon]
        exact hv t' ht'_mem
    exact Theory.Model.isSatisfiable M
  obtain ⟨N⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfin
  let _ : L.Structure N := (L.lhomWithConstants (Fin m)).reduct N
  have hNT : N ⊨ T := (LHom.onTheory_model (L.lhomWithConstants (Fin m)) T).mp
    (Theory.Model.mono N.is_model Set.subset_union_left)
  let c : Fin m → N := fun i => (L.con i : N)
  let S : L.Substructure N := Substructure.closure L (Set.range c)
  have hS_ne : Nonempty S := by
    let t₀ : L.Term (Fin m) := Classical.arbitrary _
    refine ⟨⟨t₀.realize c, Substructure.mem_closure_iff_exists_term.mpr ?_⟩⟩
    refine ⟨t₀.relabel (fun i => ⟨c i, ⟨i, rfl⟩⟩), ?_⟩
    simp [Term.realize_relabel, Function.comp_def]
  have hST : S ⊨ T := Substructure.models_of_isUniversal S T
  let vS : Fin m → S := fun i => ⟨c i, Substructure.subset_closure ⟨i, rfl⟩⟩
  have hSex : Formula.Realize φ.ex vS := hT.realize_formula (Theory.ModelType.of T S) (v := vS)
  rw [Formula.Realize, BoundedFormula.realize_ex] at hSex
  obtain ⟨⟨y, hyS⟩, hy_real⟩ := hSex
  obtain ⟨t_sub, ht_sub⟩ := Substructure.mem_closure_iff_exists_term.mp hyS
  let pick : Set.range c → Fin m := fun x => x.2.choose
  let t : L.Term (Fin m) := t_sub.relabel pick
  have ht_eq : t.realize c = y := by
    rw [← ht_sub]
    simp only [t, Term.realize_relabel]
    congr 1
    ext x
    exact x.2.choose_spec
  have hy_N : φ.Realize c ![t.realize c] := by
    have hsnoc : Fin.snoc (default : Fin 0 → S) ⟨y, hyS⟩ = ![⟨y, hyS⟩] := by
      ext i; fin_cases i; rfl
    rw [hsnoc] at hy_real
    have h1 := (hφ.realize_embedding S.subtype (v := vS) (xs := ![⟨y, hyS⟩])).mpr hy_real
    have hcomp : (S.subtype ∘ vS) = c := rfl
    have hxs : (S.subtype ∘ ![⟨y, hyS⟩]) = ![y] := by
      ext i; fin_cases i; rfl
    rw [hcomp, hxs, ← ht_eq] at h1
    exact h1
  have hN_neg : N ⊨ negInstSentence φ t :=
    Theory.realize_sentence_of_mem T_ext (Set.subset_union_right ⟨t, rfl⟩)
  rw [realize_negInstSentence] at hN_neg
  exact hN_neg hy_N

/-! ### General KPT Witnessing Theorem (`introduction.tex:175-186`) -/

/-- Inductive tree of terms built from a base variable `c`, function symbols of `L`, and a
counterexample constant `d s` for each previously constructed term `s`. -/
private inductive KptTreeTerm (L : Language.{u, v}) : Type u
  | c : KptTreeTerm L
  | d : KptTreeTerm L → KptTreeTerm L
  | func : ∀ {l : ℕ}, L.Functions l → (Fin l → KptTreeTerm L) → KptTreeTerm L

private def KptTreeTerm.size {L : Language.{u, v}} : KptTreeTerm L → ℕ
  | .c => 1
  | .d s => s.size + 1
  | .func _ ts => 1 + ∑ i, (ts i).size

private def KptTreeTerm.dDeps {L : Language.{u, v}} [DecidableEq (KptTreeTerm L)] :
    KptTreeTerm L → Finset (KptTreeTerm L)
  | .c => ∅
  | .d s => insert s s.dDeps
  | .func _ ts => Finset.univ.biUnion fun i => (ts i).dDeps

private theorem KptTreeTerm.size_lt_of_mem_dDeps {L : Language.{u, v}}
    [DecidableEq (KptTreeTerm L)] :
    ∀ {s t : KptTreeTerm L}, s ∈ t.dDeps → s.size < t.size
  | s, .c, h => by simp [dDeps] at h
  | s, .d u, h => by
    simp only [dDeps, Finset.mem_insert] at h
    rcases h with rfl | h'
    · simp [size]
    · have := size_lt_of_mem_dDeps h'
      simp [size]; omega
  | s, .func f ts, h => by
    simp only [dDeps, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    obtain ⟨i, hi⟩ := h
    have hlt := size_lt_of_mem_dDeps hi
    have hle : (ts i).size ≤ ∑ j, (ts j).size :=
      Finset.single_le_sum (f := fun j => (ts j).size) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [size]
    omega

private def KptTreeTerm.toLTerm {L : Language.{u, v}} :
    KptTreeTerm L → L[[Unit ⊕ KptTreeTerm L]].Term Empty
  | .c => Constants.term (L.con (Sum.inl ()))
  | .d s => Constants.term (L.con (Sum.inr s))
  | .func f ts => Term.func (Sum.inl f) (fun i => (ts i).toLTerm)

private def KptTreeTerm.toVarTerm {L : Language.{u, v}} [DecidableEq (KptTreeTerm L)]
    (l : List (KptTreeTerm L)) : KptTreeTerm L → L.Term (Unit ⊕ Fin l.length)
  | .c => Term.var (Sum.inl ())
  | .d s =>
    if h : s ∈ l then Term.var (Sum.inr ⟨l.idxOf s, List.idxOf_lt_length_of_mem h⟩)
    else Term.var (Sum.inl ())
  | .func f ts => Term.func f (fun i => (ts i).toVarTerm l)

private theorem KptTreeTerm.realize_toVarTerm {L : Language.{u, v}} [DecidableEq (KptTreeTerm L)]
    {M : Type*} [L.Structure M] (l : List (KptTreeTerm L))
    (x : M) (zs : Fin l.length → M)
    (s : KptTreeTerm L) (hdeps : ∀ u ∈ s.dDeps, u ∈ l) :
    let _ : (constantsOn (Unit ⊕ KptTreeTerm L)).Structure M :=
      constantsOn.structure (Sum.elim (fun _ => x) (fun u =>
        if h : u ∈ l then zs ⟨l.idxOf u, List.idxOf_lt_length_of_mem h⟩ else x))
    s.toLTerm.realize Empty.elim = (s.toVarTerm l).realize (Sum.elim (fun _ => x) zs) := by
  induction s with
  | c => rfl
  | d u _ =>
    have hu : u ∈ l := hdeps u (by simp [dDeps])
    simp only [toLTerm, toVarTerm, hu, ↓reduceDIte, Term.realize, Constants.term]
    change (if h : u ∈ l then zs ⟨l.idxOf u, List.idxOf_lt_length_of_mem h⟩ else x) = _
    simp [hu]
  | func f ts ih =>
    simp only [toLTerm, toVarTerm, Term.realize]
    change Structure.funMap f _ = Structure.funMap f _
    congr 1
    ext i
    exact ih i fun u hu => hdeps u (by
      simp only [dDeps, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hu⟩)

private noncomputable def KptTreeTerm.mkVarTerm {L : Language.{u, v}} [DecidableEq (KptTreeTerm L)]
    (sorted : List (KptTreeTerm L)) (j : Fin sorted.length) :
    (t : KptTreeTerm L) → (∀ u ∈ t.dDeps, ∃ i : Fin j.1, sorted[i.1] = u) →
      L.Term (Unit ⊕ Fin j.1)
  | .c, _ => Term.var (Sum.inl ())
  | .d u, h =>
    Term.var (Sum.inr (h u (by simp [KptTreeTerm.dDeps])).choose)
  | .func f ts, h =>
    Term.func f fun a => mkVarTerm sorted j (ts a) fun u hu => h u (by
      simp only [KptTreeTerm.dDeps, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨a, hu⟩)

/-- **General KPT Witnessing Theorem (`introduction.tex:175-186`)**: Let `T` be a universal
`L`-theory and let `φ(x, y, z)` be a `Σ₁`-formula (modeled as `ψ.exs` for a quantifier-free
`ψ : L.BoundedFormula (Fin 3) r`, where free variables `0, 1, 2` correspond to `x, y, z`).
If `T ⊨ ∀ x, ∃ y, ∀ z, φ(x, y, z)`, then there exist `k ≥ 1` and `L`-terms
`s j : L.Term (Unit ⊕ Fin j)` for `j : Fin k` (so `s j` depends only on `x` and `z₀, …, z_{j-1}`)
such that in every nonempty model `M ⊨ T`, for all `x` and `z : Fin k → M`, some `j : Fin k`
satisfies `φ(x, s_j(x, z_0, …, z_{j-1}), z_j)`. -/
theorem general_kpt_theorem {L : Language.{u, v}} {T : L.Theory} [T.IsUniversal]
    {r : ℕ} {ψ : L.BoundedFormula (Fin 3) r} (hψ : ψ.IsQF)
    (hT : ∀ (M : Type max u v) [L.Structure M] [M ⊨ T] [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M, ∃ w : Fin r → M, ψ.Realize ![x, y, z] w) :
    ∃ (k : ℕ) (s : ∀ j : Fin k, L.Term (Unit ⊕ Fin j.1)),
      0 < k ∧
      ∀ (M : Type max u v) [L.Structure M] [M ⊨ T] [Nonempty M] (x : M) (z : Fin k → M),
        ∃ j : Fin k, ∃ w : Fin r → M,
          ψ.Realize ![x, (s j).realize (Sum.elim (fun _ => x)
            (fun i : Fin j.1 => z ⟨i.1, i.2.trans j.2⟩)), z j] w := by
  classical
  by_contra hnone
  push Not at hnone
  let α := Unit ⊕ KptTreeTerm L
  let negEx (s : KptTreeTerm L) : L[[α]].Sentence :=
    (((L.lhomWithConstants α).onBoundedFormula ψ).subst
      (fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => KptTreeTerm.c.toLTerm
        | ⟨1, _⟩ => s.toLTerm
        | ⟨2, _⟩ => (KptTreeTerm.d s).toLTerm)).exs.not
  have hreal_negEx : ∀ (M : Type max u v) [L.Structure M] [L[[α]].Structure M]
      [(L.lhomWithConstants α).IsExpansionOn M] (s : KptTreeTerm L),
      M ⊨ negEx s ↔ ¬ ∃ w : Fin r → M,
        ψ.Realize ![(KptTreeTerm.c (L := L)).toLTerm.realize Empty.elim,
          s.toLTerm.realize Empty.elim, (KptTreeTerm.d s).toLTerm.realize Empty.elim] w := by
    intro M _ _ _ s
    dsimp only [negEx]
    rw [Sentence.Realize, Formula.realize_not, BoundedFormula.realize_exs]
    refine not_congr (exists_congr fun w => ?_)
    rw [BoundedFormula.realize_subst]
    rw [LHom.realize_onBoundedFormula (L.lhomWithConstants α) ψ]
    have hcomp :
        (fun i : Fin 3 =>
          (match i with
            | ⟨0, _⟩ => (KptTreeTerm.c (L := L)).toLTerm
            | ⟨1, _⟩ => s.toLTerm
            | ⟨2, _⟩ => (KptTreeTerm.d s).toLTerm).realize (M := M) default) =
        ![(KptTreeTerm.c (L := L)).toLTerm.realize Empty.elim,
          s.toLTerm.realize Empty.elim, (KptTreeTerm.d s).toLTerm.realize Empty.elim] := by
      have hdef : (default : Empty → M) = Empty.elim := funext fun x => x.elim
      rw [hdef]
      ext i
      fin_cases i <;> rfl
    rw [hcomp]
  let T_ext : L[[α]].Theory :=
    (L.lhomWithConstants α).onTheory T ∪ Set.range negEx
  have hfin : T_ext.IsFinitelySatisfiable := by
    intro F hF
    let raw : Finset (KptTreeTerm L) :=
      (F.filter fun σ => σ ∈ Set.range negEx).image
        (fun σ => if h : σ ∈ Set.range negEx then h.choose else .c)
    let closed : Finset (KptTreeTerm L) :=
      insert .c (raw ∪ raw.biUnion KptTreeTerm.dDeps)
    have hclosed_deps : ∀ s ∈ closed, ∀ u ∈ s.dDeps, u ∈ closed := by
      intro s hs u hu
      have htrans : ∀ {a b w : KptTreeTerm L}, a ∈ b.dDeps → b ∈ w.dDeps → a ∈ w.dDeps := by
        intro a b w hab hbw
        induction w with
        | c => simp [KptTreeTerm.dDeps] at hbw
        | d x ih =>
          simp only [KptTreeTerm.dDeps, Finset.mem_insert] at hbw ⊢
          rcases hbw with rfl | hbx
          · exact Or.inr hab
          · exact Or.inr (ih hbx)
        | func f ts ih =>
          simp only [KptTreeTerm.dDeps, Finset.mem_biUnion, Finset.mem_univ, true_and] at hbw ⊢
          obtain ⟨i, hi⟩ := hbw
          exact ⟨i, ih i hi⟩
      simp only [closed, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion] at hs ⊢
      rcases hs with rfl | hsraw | ⟨t, ht, hst⟩
      · simp [KptTreeTerm.dDeps] at hu
      · exact Or.inr (Or.inr ⟨s, hsraw, hu⟩)
      · exact Or.inr (Or.inr ⟨t, ht, htrans hu hst⟩)
    let sorted : List (KptTreeTerm L) :=
      closed.toList.mergeSort (fun a b => decide (a.size ≤ b.size))
    have hsorted_perm : sorted.Perm closed.toList := List.mergeSort_perm _ _
    have hsorted_nodup : sorted.Nodup := hsorted_perm.nodup_iff.mpr closed.nodup_toList
    have hsorted_mem : ∀ s, s ∈ sorted ↔ s ∈ closed := fun s =>
      hsorted_perm.mem_iff.trans Finset.mem_toList
    have hsorted_len : 0 < sorted.length := by
      have : KptTreeTerm.c ∈ sorted := (hsorted_mem .c).mpr (Finset.mem_insert_self _ _)
      exact List.length_pos_of_mem this
    have hsorted_mono : ∀ (i j : Fin sorted.length), i.1 < j.1 →
        sorted[i.1].size ≤ sorted[j.1].size := by
      intro i j hij
      have hpw : sorted.Pairwise (fun a b => decide (a.size ≤ b.size) = true) :=
        List.pairwise_mergeSort
          (le := fun a b => decide (a.size ≤ b.size))
          (fun a b w h1 h2 => decide_eq_true (Nat.le_trans (of_decide_eq_true h1)
            (of_decide_eq_true h2)))
          (fun a b => by
            rcases Nat.le_total a.size b.size with h | h <;> simp [h])
          closed.toList
      exact of_decide_eq_true (List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hij)
    have hdep_idx : ∀ (j : Fin sorted.length) (u : KptTreeTerm L),
        u ∈ sorted[j.1].dDeps → ∃ i : Fin j.1, sorted[i.1] = u := by
      intro j u hu
      have hu_mem : u ∈ sorted :=
        (hsorted_mem u).mpr (hclosed_deps _ ((hsorted_mem _).mp (List.getElem_mem j.2)) u hu)
      let idx := sorted.idxOf u
      have hidx_lt : idx < sorted.length := List.idxOf_lt_length_of_mem hu_mem
      have hidx_eq : sorted[idx] = u := List.getElem_idxOf hidx_lt
      have hsize_lt : sorted[idx].size < sorted[j.1].size := by
        rw [hidx_eq]; exact KptTreeTerm.size_lt_of_mem_dDeps hu
      have hlt : idx < j.1 := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · simp only [heq] at hsize_lt
          exact lt_irrefl _ hsize_lt
        · have hle : sorted[j.1].size ≤ sorted[idx].size :=
            hsorted_mono j ⟨idx, hidx_lt⟩ hgt
          omega
      exact ⟨⟨idx, hlt⟩, hidx_eq⟩
    let mkTerm (j : Fin sorted.length) : L.Term (Unit ⊕ Fin j.1) :=
      KptTreeTerm.mkVarTerm sorted j sorted[j.1] (hdep_idx j)
    obtain ⟨M, hstr, hmod, hne, x, zs, hzs⟩ := hnone sorted.length mkTerm hsorted_len
    let val (u : KptTreeTerm L) : M :=
      if h : u ∈ sorted then zs ⟨sorted.idxOf u, List.idxOf_lt_length_of_mem h⟩ else x
    let _ : (constantsOn α).Structure M :=
      constantsOn.structure (Sum.elim (fun _ => x) val)
    have hgo_real : ∀ (j : Fin sorted.length) (t : KptTreeTerm L)
        (ht : ∀ u ∈ t.dDeps, ∃ i : Fin j.1, sorted[i.1] = u),
        t.toLTerm.realize Empty.elim =
          (KptTreeTerm.mkVarTerm sorted j t ht).realize
            (Sum.elim (fun _ => x) (fun i : Fin j.1 => zs ⟨i.1, i.2.trans j.2⟩)) := by
      intro j t ht
      induction t with
      | c => rfl
      | d u _ =>
        have hspec := (ht u (by simp [KptTreeTerm.dDeps])).choose_spec
        set i := (ht u (by simp [KptTreeTerm.dDeps])).choose
        have hu_mem : u ∈ sorted := by
          rw [← hspec]; exact List.getElem_mem (i.2.trans j.2)
        have hidx_eq : sorted.idxOf u = i.1 := by
          rw [← hspec]
          exact List.Nodup.idxOf_getElem hsorted_nodup i.1 (i.2.trans j.2)
        simp only [KptTreeTerm.toLTerm, KptTreeTerm.mkVarTerm, Term.realize, Constants.term,
          Sum.elim_inr]
        change val u = zs ⟨i.1, i.2.trans j.2⟩
        simp only [val, hu_mem, ↓reduceDIte]
        congr 1
        exact Fin.ext hidx_eq
      | func f ts ih =>
        simp only [KptTreeTerm.toLTerm, KptTreeTerm.mkVarTerm, Term.realize]
        change Structure.funMap f _ = Structure.funMap f _
        congr 1
        ext a
        exact ih a _
    have hM_T : M ⊨ (L.lhomWithConstants α).onTheory T := (LHom.onTheory_model _ _).mpr hmod
    have hM_F : M ⊨ (F : L[[α]].Theory) := by
      rw [Theory.model_iff]
      intro σ hσF
      rcases hF hσF with hσT | ⟨t, rfl⟩
      · exact Theory.realize_sentence_of_mem _ hσT
      · have hmem_filt : negEx t ∈ F.filter (fun σ => σ ∈ Set.range negEx) :=
          Finset.mem_filter.mpr ⟨hσF, ⟨t, rfl⟩⟩
        have hex : negEx t ∈ Set.range negEx := ⟨t, rfl⟩
        set t' := hex.choose
        have hchoose_eq : negEx t' = negEx t := hex.choose_spec
        have ht'_raw : t' ∈ raw := Finset.mem_image.mpr ⟨negEx t, hmem_filt, by
          simp only [hex, ↓reduceDIte, t']⟩
        have ht'_sorted : t' ∈ sorted :=
          (hsorted_mem t').mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _ ht'_raw))
        let j : Fin sorted.length := ⟨sorted.idxOf t', List.idxOf_lt_length_of_mem ht'_sorted⟩
        have hj_eq : sorted[j.1] = t' := List.getElem_idxOf j.2
        rw [← hchoose_eq, hreal_negEx]
        have h1 : (KptTreeTerm.c (L := L)).toLTerm.realize (M := M) Empty.elim = x := by
          simp only [KptTreeTerm.toLTerm, Constants.term, Term.realize]
          rfl
        have h2 : t'.toLTerm.realize (M := M) Empty.elim =
            (mkTerm j).realize (Sum.elim (fun _ => x)
              (fun i : Fin j.1 => zs ⟨i.1, i.2.trans j.2⟩)) := by
          have := hgo_real j sorted[j.1] (hdep_idx j)
          simpa [hj_eq, mkTerm] using this
        have h3 : (KptTreeTerm.d t').toLTerm.realize (M := M) Empty.elim = zs j := by
          simp only [KptTreeTerm.toLTerm, Term.realize, Constants.term]
          change val t' = zs j
          simp [val, ht'_sorted, j]
        rw [h1, h2, h3]
        exact fun ⟨w, hw⟩ => hzs j w hw
    exact Theory.Model.isSatisfiable M
  obtain ⟨N⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfin
  let _ : L.Structure N := (L.lhomWithConstants α).reduct N
  have hNT : N ⊨ T := (LHom.onTheory_model (L.lhomWithConstants α) T).mp
    (Theory.Model.mono N.is_model Set.subset_union_left)
  let S : L[[α]].Substructure N := Substructure.closure L[[α]] ∅
  let Sred : L.Substructure N := (L.lhomWithConstants α).substructureReduct S
  have hTree_mem : ∀ s : KptTreeTerm L, s.toLTerm.realize (M := N) Empty.elim ∈ Sred := by
    intro s
    refine Substructure.mem_closure_iff_exists_term.mpr ⟨s.toLTerm.relabel Empty.elim, ?_⟩
    rw [Term.realize_relabel]
    congr 1; exact funext fun x => x.elim
  have hS_ne : Nonempty Sred := ⟨⟨KptTreeTerm.c.toLTerm.realize Empty.elim, hTree_mem .c⟩⟩
  have hST : Sred ⊨ T := Substructure.models_of_isUniversal Sred T
  have hmem_iff : ∀ y : N, y ∈ Sred → ∃ s : KptTreeTerm L, s.toLTerm.realize Empty.elim = y := by
    intro y hy
    obtain ⟨t, rfl⟩ := Substructure.mem_closure_iff_exists_term.mp hy
    induction t with
    | var a => exact False.elim a.2
    | func f ts ih =>
      cases f with
      | inl f₀ =>
        have hmem_i : ∀ i, (ts i).realize Subtype.val ∈ Sred := fun i =>
          Substructure.mem_closure_iff_exists_term.mpr ⟨ts i, rfl⟩
        refine ⟨.func f₀ fun i => (ih i (hmem_i i)).choose, ?_⟩
        simp only [KptTreeTerm.toLTerm, Term.realize]
        congr 1; ext i; exact (ih i (hmem_i i)).choose_spec
      | inr c₀ =>
        cases ‹ℕ› with
        | zero =>
          cases c₀ with
          | inl _ =>
            refine ⟨.c, ?_⟩
            simp only [KptTreeTerm.toLTerm, Constants.term, Term.realize]
            congr 1; ext i; exact Fin.elim0 i
          | inr s =>
            refine ⟨.d s, ?_⟩
            simp only [KptTreeTerm.toLTerm, Constants.term, Term.realize]
            congr 1; ext i; exact Fin.elim0 i
        | succ _ => exact PEmpty.elim c₀
  let xS : Sred := ⟨(KptTreeTerm.c (L := L)).toLTerm.realize Empty.elim, hTree_mem .c⟩
  obtain ⟨⟨y, hyS⟩, hy_all⟩ := hT Sred xS
  obtain ⟨s, hs⟩ := hmem_iff y hyS
  let zS : Sred := ⟨(KptTreeTerm.d s).toLTerm.realize Empty.elim, hTree_mem (.d s)⟩
  obtain ⟨wS, hwS⟩ := hy_all zS
  have hwN : ψ.Realize ![(KptTreeTerm.c (L := L)).toLTerm.realize (M := N) Empty.elim,
      s.toLTerm.realize Empty.elim, (KptTreeTerm.d s).toLTerm.realize Empty.elim]
      (Sred.subtype ∘ wS) := by
    have h1 := (hψ.realize_embedding Sred.subtype (v := ![xS, ⟨y, hyS⟩, zS]) (xs := wS)).mpr hwS
    have hcomp : (Sred.subtype ∘ ![xS, ⟨y, hyS⟩, zS]) =
        ![(KptTreeTerm.c (L := L)).toLTerm.realize (M := N) Empty.elim,
          s.toLTerm.realize Empty.elim, (KptTreeTerm.d s).toLTerm.realize Empty.elim] := by
      ext i; fin_cases i <;> simp [xS, zS, hs]
    rwa [hcomp] at h1
  have hN_neg : N ⊨ negEx s :=
    Theory.realize_sentence_of_mem T_ext (Set.subset_union_right ⟨s, rfl⟩)
  rw [hreal_negEx] at hN_neg
  exact hN_neg ⟨Sred.subtype ∘ wS, hwN⟩

/-! ### Counterexample to Parameterless Herbrand Saturation (`witnessing.tex:12-17`) -/

/-- Relation signature for the parameterless Herbrand-saturation counterexample: a single binary
relation symbol `relP`. -/
inductive CounterexRel : ℕ → Type
  | relP : CounterexRel 2

/-- Relational language with a single binary relation symbol `P` and no function or constant
symbols. -/
@[expose] def counterexLang : Language.{0, 0} :=
  ⟨fun _ => PEmpty, CounterexRel⟩

/-- The binary relation symbol `P` in `counterexLang`. -/
@[expose] def counterexRel : counterexLang.Relations 2 := CounterexRel.relP

/-- Structure on `Bool` interpreting `P(x, y)` as `y = false`. -/
@[instance_reducible] def counterexStruct : counterexLang.Structure Bool where
  funMap := fun f => PEmpty.elim f
  RelMap := fun R xs => match R with | .relP => xs 1 = false

/-- **Counterexample to parameterless Herbrand saturation (`witnessing.tex:12-17`)**:
In `counterexLang` (one binary relation `P`, no functions/constants) with the empty universal
theory `T = ∅` and model `M = Bool` (`P(x, y) ↔ y = false`), every `∃`-elementary extension `M̂`
of `M` still satisfies `M̂ ⊨ ∀ x, ∃ y, P(x, y)` (witnessed by the unnamed element `f false`), yet
no finite set of parameterless `L`-terms `t₁(x), …, tₖ(x)` satisfies
`M̂ ⊨ ∀ x, ⋁_j P(x, t_j(x))` because the only `L`-term in one variable is `x` itself and
`¬P(f true, f true)`. Thus Avigad's theorem requires terms with parameters from `M̂`. -/
theorem herbrand_saturation_counterexample :
    let _ : counterexLang.Structure Bool := counterexStruct
    let φ : counterexLang.BoundedFormula (Fin 1) 1 :=
      counterexRel.boundedFormula ![Term.var (Sum.inl 0), Term.var (Sum.inr 0)]
    φ.IsQF ∧
      ∀ (Mhat : Type) [counterexLang.Structure Mhat] (f : Bool ↪[counterexLang] Mhat),
        IsExistsElementaryEmbedding f →
          (∀ x : Mhat, ∃ y : Mhat, φ.Realize ![x] ![y]) ∧
          ¬ ∃ ts : Finset (counterexLang.Term (Fin 1)),
              ∀ x : Mhat, ∃ t ∈ ts, φ.Realize ![x] ![t.realize (![x])] := by
  let _ : counterexLang.Structure Bool := counterexStruct
  let φ : counterexLang.BoundedFormula (Fin 1) 1 :=
    counterexRel.boundedFormula ![Term.var (Sum.inl 0), Term.var (Sum.inr 0)]
  refine ⟨(BoundedFormula.IsAtomic.rel _ _).isQF, fun Mhat _ f hf => ⟨?_, ?_⟩⟩
  · -- Show `∀ x : Mhat, φ.Realize ![x] ![f false]` using `∃`-elementarity on `¬P(y, false)`
    let ψ : counterexLang.BoundedFormula (Fin 1) 1 :=
      (counterexRel.boundedFormula ![Term.var (Sum.inr 0), Term.var (Sum.inl 0)]).not
    have hψ_qf : ψ.IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF.not
    have hBool_no : ¬ ∃ y : Fin 1 → Bool, ψ.Realize ![false] y := by
      rintro ⟨y, hy⟩
      simp only [ψ, BoundedFormula.realize_not, BoundedFormula.realize_rel] at hy
      exact hy rfl
    have hMhat_no : ¬ ∃ y : Fin 1 → Mhat, ψ.Realize (f ∘ ![false]) y := by
      rwa [← hf 1 1 ψ hψ_qf (![false])]
    intro x
    refine ⟨f false, ?_⟩
    by_contra hnot
    apply hMhat_no
    refine ⟨![x], ?_⟩
    simp only [ψ, BoundedFormula.realize_not, BoundedFormula.realize_rel]
    simp only [BoundedFormula.realize_rel] at hnot
    intro hrel
    apply hnot
    convert hrel using 1
    ext i; fin_cases i <;> simp
  · rintro ⟨ts, hts⟩
    obtain ⟨t, -, ht⟩ := hts (f true)
    have ht_var : t = Term.var 0 := by
      cases t with
      | var i => fin_cases i; rfl
      | func g _ => exact PEmpty.elim g
    subst ht_var
    have htr : φ.Realize ![f true] ![f true] := by
      simpa only [Term.realize, Matrix.cons_val_fin_one] using ht
    have hbool : φ.Realize ![true] ![true] := by
      have hqf : φ.IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF
      have h1 := (hqf.realize_embedding f (v := ![true]) (xs := ![true])).mp
      have hc1 : (f ∘ ![true]) = ![f true] := by ext i; fin_cases i; rfl
      rw [hc1] at h1
      exact h1 htr
    simp only [φ, BoundedFormula.realize_rel] at hbool
    exact Bool.noConfusion hbool

/-! ### General Witnessing Theorem (`theoremwitnessing`, `witnessing.tex:46-63`) -/

/-- **Theorem (`theoremwitnessing`, `witnessing.tex:46-63`)**:
Let `L ↪ L_w` be a language embedding, let `α : L_w.Functions 2` be a binary function symbol of
`L_w`, let `T` be a universal `L_w`-theory with terms closed under definition by cases by open
formulas, let `T'` be an `L_w`-theory extending `S` (pushed along `e : L →ᴸ L_w`) that is
`∀∃`-conservative over `T`, and let `ψ(x, y, z)` be a quantifier-free `L`-formula.
If `S ⊨ ∀ x, ∃ y, ∀ z, ψ(x, y, z)`, then there is a single unary `L_w`-term `t(x)` such that
`T ⊨ ∀ x, ψ(x, t(x), α(x, t(x)))`. -/
theorem general_witnessing_theorem {L : Language.{u, v}} {L_w : Language.{u, v}}
    (e : L →ᴸ L_w) (α : L_w.Functions 2)
    (T T' : L_w.Theory) [T.IsUniversal] (S : L.Theory)
    (hcases : ClosedUnderDefByCases T)
    (hcons : IsConservativeOver (ForallExistsSentences L_w) (LHom.id L_w) T T')
    (hST' : e.onTheory S ⊆ T')
    (ψ : L.BoundedFormula (Fin 2) 1) (hψ : ψ.IsQF)
    (hS : ∀ (M : Type max u v) [L.Structure M] [M ⊨ S] [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M, ψ.Realize ![x, y] ![z]) :
    ∃ t : L_w.Term (Fin 1),
      ∀ (M : Type max u v) [L_w.Structure M] [M ⊨ T] [Nonempty M] (x : M),
        (e.onBoundedFormula ψ).Realize ![x, t.realize (![x])]
          ![Structure.funMap α (![x, t.realize (![x])])] := by
  -- Step 1: Build the Herbrandized QF formula `χ(x, y) := ψ(x, y, α(x, y))` in `L_w`.
  let χ₀ : L_w.Formula (Fin 1 ⊕ Fin 1) :=
    (e.onBoundedFormula ψ).toFormula.subst
      (fun a : Fin 2 ⊕ Fin 1 =>
        match a with
        | Sum.inl ⟨0, _⟩ => Term.var (Sum.inl 0)
        | Sum.inl ⟨1, _⟩ => Term.var (Sum.inr 0)
        | Sum.inr _ =>
          Term.func α ![Term.var (Sum.inl 0), Term.var (Sum.inr 0)])
  let χ : L_w.BoundedFormula (Fin 1) 1 :=
    BoundedFormula.relabel (fun x : Fin 1 ⊕ Fin 1 => x) χ₀
  have hχ_qf : χ.IsQF :=
    (isQF_subst (isQF_toFormula (isQF_onBoundedFormula e hψ)) _).relabel _
  have hχ_real : ∀ (M : Type max u v) [L_w.Structure M] (x y : M),
      χ.Realize ![x] ![y] ↔
        (e.onBoundedFormula ψ).Realize ![x, y] ![Structure.funMap α (![x, y])] := by
    intro M _ x y
    simp only [χ, χ₀, BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
    refine Iff.trans ?_ ((BoundedFormula.realize_toFormula (e.onBoundedFormula ψ)
      (Sum.elim ![x, y] ![Structure.funMap α (![x, y])])).trans (by
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]))
    apply iff_of_eq
    congr 1
    · ext (i | j)
      · fin_cases i <;> simp [Term.realize]
      · fin_cases j
        simp only [Term.realize, Sum.elim_inr, Matrix.cons_val_fin_one]
        congr 1; ext k; fin_cases k <;> simp
    · ext i; exact Fin.elim0 i
  -- Step 2: `T' ⊨ ∀ x, ∃ y, χ(x, y)` via Herbrandization on `z := α(x, y)`.
  let σ : L_w.Sentence := (BoundedFormula.relabel Sum.inr χ.exs).alls
  have hσ_mem : σ ∈ ForallExistsSentences L_w := ⟨1, 1, χ, hχ_qf, rfl⟩
  have hT'_σ : T' ⊨ᵇ σ := by
    rw [Theory.models_sentence_iff]
    intro M
    let _ : L.Structure M := e.reduct M
    have hMS : M ⊨ S := (LHom.onTheory_model e S).mp (Theory.Model.mono M.is_model hST')
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    intro v
    rw [Formula.realize_relabel_sumInr, BoundedFormula.realize_exs]
    obtain ⟨y, hy⟩ := hS M (v 0)
    refine ⟨![y], ?_⟩
    have hveq : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hveq, hχ_real]
    exact (e.realize_onBoundedFormula (M := M) ψ).mpr (hy (Structure.funMap α ![v 0, y]))
  -- Step 3: `∀∃`-conservativity transfers `σ` from `T'` to `T`.
  have hT_σ : T ⊨ᵇ σ :=
    (hcons σ hσ_mem).mpr (by simpa [LHom.onSentence, LHom.onFormula] using hT'_σ)
  have hT_ex : T ⊨ᵇ χ.ex := by
    rw [Theory.models_formula_iff]
    intro M v
    have hM := hT_σ.realize_sentence M
    rw [Sentence.Realize, BoundedFormula.realize_alls] at hM
    have hMv := hM v
    rw [Formula.realize_relabel_sumInr, BoundedFormula.realize_exs] at hMv
    obtain ⟨ys, hys⟩ := hMv
    rw [Formula.Realize, BoundedFormula.realize_ex]
    refine ⟨ys 0, ?_⟩
    have hsnoc : Fin.snoc (default : Fin 0 → M) (ys 0) = ys := by ext i; fin_cases i; rfl
    rwa [hsnoc]
  -- Step 4: Herbrand's theorem + closure under definition by cases give a single term `t`.
  obtain ⟨ts, hne, hdisj⟩ := herbrand_theorem hχ_qf hT_ex
  obtain ⟨t, ht⟩ := hcases.combine_finset hχ_qf hne hdisj
  refine ⟨t, fun M _ _ _ x => ?_⟩
  have hM : (substBound1 χ t).Realize (M := M) ![x] :=
    ht.realize_formula (Theory.ModelType.of T M) (v := ![x])
  rw [realize_substBound1, hχ_real] at hM
  exact hM

end Papers.arxiv_2602_19934
