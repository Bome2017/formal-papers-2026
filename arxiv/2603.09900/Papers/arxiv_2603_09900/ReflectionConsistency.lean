module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, "On the Concept of
   Arithmetic Conseqeunce", arXiv:2603.09900, https://arxiv.org/abs/2603.09900. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Arithmetic.LobIncompleteness
public import Papers.arxiv_2603_09900.ArithmeticCoding
public import Papers.arxiv_2603_09900.SoundnessCompleteness

/-!
# Equational Completeness, Formalized Reflection, and Consistency Support

Culminating theorems of `arXiv:2603.09900v1`: equational completeness for sufficiently strong
arithmetical theories, internal reflection `A ∪ Eq ⊩ Prov_P(⌈φ⌉) ⟹ φ` proved by strong
induction on coded proof length `n` over `substClosedVec` using maxiconsistent extension,
classical quantifier/disjunction unpacking, equational completeness, `Seq`, `Rule`, `Comp`,
`Pref`, `Len`, and local soundness (with no shortcut through `ℕ ⊨ φ`), consistency support
`A ∪ Eq ⊩ Con(P)` (including `peanoWithEq` and `robinsonQWithEq`), and the separation between
derivability and semantic support for `peanoTheory` and consistent arithmetical extensions.
The infinitary-signature contrast (`Language.arithmetic[[ℕ]]`, `peanoStar`) is developed in
`Papers.«arxiv-2603.09900».SignatureContrast`.

## Source correspondence

- `main.tex` (`arXiv:2603.09900v1`):
  - Section 4, `\label{prop:equationally-complete}` (`L670–689`):
    `hilbertProves_of_supports_isOrderDelta0`, `hilbertProves_of_supports_isOrderDelta0_theoryR`.
  - Section 4, `\label{thm:reflection}` (`L693–806`):
    `valid_reflection_of_presentation`, `valid_reflection_provSec3_of_presentation`,
    `valid_reflection_peano`, `valid_reflection_robinsonQ`.
  - Section 4, Corollary (`L809–811`) & Section 5 (`L836–840`, `L915`):
    `valid_conSentence_of_presentation`, `valid_conSentence_provSec3_of_presentation`,
    `valid_conSentence_peano`, `valid_conSentence_robinsonQ`,
    `valid_conSentence_iff_provBot_bot`, `not_valid_insert_conSentence_peanoWithEq_bot`,
    `peano_unprovable_yet_valid_conSentence`, `unprovable_yet_valid_conSentence_of_consistent_ext`.

## Formalization notes

In `main.tex` L510, the inline formula `\pa, \Con(\pa) \supp \bot` is a typographical slip for
`\pa, \Prov(\ulcorner \bot \urcorner) \supp \bot` (correctly stated at L915, formalized in
`valid_conSentence_iff_provBot_bot` and refuted at L510 by
`not_valid_insert_conSentence_peanoWithEq_bot`). In `main.tex` L744–748 and L800–801 of the proof
of `\label{thm:reflection}`, the inductive hypothesis writes `\psi` for `\varphi'` and treats `Gen`
as dropping to a closed formula `\psi`; formalization over `substClosedVec` on arbitrary arities
`k` handles open formulas under `Gen` and weakening faithfully.
-/

public section

namespace Papers.arxiv_2603_09900

open FirstOrder FirstOrder.Language FirstOrder.Arithmetic
open FirstOrder.Language.BoundedFormula FirstOrder.Arithmetic.ArithTheoryPresentation

universe u v

private lemma arity_el0 {α : Sort*} (f g : Fin 0 → α) : f = g :=
  funext fun i ↦ i.elim0

private lemma term_subst_relabel {L : Language.{u, v}} {α β γ : Type*} (f : α → β)
    (g : β → L.Term γ) (t : L.Term α) : (t.relabel f).subst g = t.subst (g ∘ f) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => exact congrArg (Term.func _) (funext fun i ↦ ih i)

private lemma term_relabel_subst {L : Language.{u, v}} {α β γ : Type*} (f : α → L.Term β)
    (g : β → γ) (t : L.Term α) : (t.subst f).relabel g = t.subst (Term.relabel g ∘ f) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => exact congrArg (Term.func _) (funext fun i ↦ ih i)

private lemma term_subst_subst {L : Language.{u, v}} {α β γ : Type*} (f : α → L.Term β)
    (g : β → L.Term γ) (t : L.Term α) :
    (t.subst f).subst g = t.subst (fun a ↦ (f a).subst g) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => exact congrArg (Term.func _) (funext fun i ↦ ih i)

private lemma sentence_realize_iff_rc {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (σ : L.Sentence) (xs : Fin 0 → M) :
    (M ⊨ σ) ↔ BoundedFormula.Realize σ Empty.elim xs := by
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) xs]

private lemma natCast_relabel_inl {k : ℕ} (n : ℕ) :
    ((n : Language.arithmetic.Term Empty).relabel (Sum.inl : Empty → Empty ⊕ Fin k)) = n := by
  induction n with
  | zero =>
    rw [natCast_zero, natCast_zero, zero_def, zero_def, Constants.term, Constants.term]
    exact congrArg (Term.func _) (arity_el0 _ _)
  | succ n ih =>
    rw [natCast_succ, natCast_succ, add_def, add_def, Functions.apply₂, Functions.apply₂]
    refine congrArg (Term.func _) (funext fun i ↦ ?_); fin_cases i
    · exact ih
    · rw [one_def, Constants.term]; exact congrArg (Term.func _) (arity_el0 _ _)

private lemma natCast_relabel_castSucc {k : ℕ} (n : ℕ) :
    ((n : Language.arithmetic.Term (Empty ⊕ Fin k)).relabel (Sum.map id Fin.castSucc)) = n := by
  induction n with
  | zero =>
    rw [natCast_zero, natCast_zero, zero_def, zero_def, Constants.term, Constants.term]
    exact congrArg (Term.func _) (arity_el0 _ _)
  | succ n ih =>
    rw [natCast_succ, natCast_succ, add_def, add_def, Functions.apply₂, Functions.apply₂]
    refine congrArg (Term.func _) (funext fun i ↦ ?_); fin_cases i
    · exact ih
    · rw [one_def, Constants.term]; exact congrArg (Term.func _) (arity_el0 _ _)

private lemma natCast_subst {n m : ℕ} (k : ℕ)
    (σ : Empty ⊕ Fin n → Language.arithmetic.Term (Empty ⊕ Fin m)) :
    (k : Language.arithmetic.Term (Empty ⊕ Fin n)).subst σ = k := by
  induction k with
  | zero =>
    rw [natCast_zero, natCast_zero, zero_def, zero_def, Constants.term, Constants.term]
    exact congrArg (Term.func _) (arity_el0 _ _)
  | succ k ih =>
    rw [natCast_succ, natCast_succ, add_def, add_def, Functions.apply₂, Functions.apply₂]
    refine congrArg (Term.func _) (funext fun i ↦ ?_); fin_cases i
    · exact ih
    · rw [one_def, Constants.term]; exact congrArg (Term.func _) (arity_el0 _ _)

private lemma substLast_substBound_num {m : ℕ}
    (ψ : Language.arithmetic.BoundedFormula Empty (m + 1)) (xs : Fin m → ℕ)
    (t : Language.arithmetic.Term Empty) :
    (ψ.substBound (Fin.snoc (fun i ↦ ((xs i : Language.arithmetic.Term (Empty ⊕ Fin 0)).relabel
        (Sum.map id Fin.castSucc))) (&(Fin.last 0)))).substLast (t.relabel Sum.inl) =
      ψ.substBound (Fin.snoc (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0)))
        (t.relabel Sum.inl)) := by
  rw [substLast_def, substBound_substBound]; congr 1
  exact funext (Fin.lastCases
    (by simp only [Fin.snoc_last, Function.comp_apply, Term.subst, Sum.elim_inr])
    fun i ↦ by simp [Fin.snoc_castSucc, natCast_relabel_castSucc, natCast_subst])

private lemma substBound_natCast_bdExLe {m : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin m))
    (ψ : Language.arithmetic.BoundedFormula Empty (m + 1)) (xs : Fin m → ℕ) :
    (bdExLe t ψ).substBound (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0))) =
      ∃' ((Term.var (.inr (Fin.last 0))).le
        ((t.subst (Sum.elim (Term.var ∘ Sum.inl)
          (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0))))).relabel
            (Sum.map id Fin.castSucc)) ⊓
        ψ.substBound (Fin.snoc (fun i ↦ ((xs i : Language.arithmetic.Term (Empty ⊕ Fin 0)).relabel
          (Sum.map id Fin.castSucc))) (&(Fin.last 0)))) := by
  rw [bdExLe_def]; change (∃' _) = ∃' _; congr 2
  rw [show (Term.var (.inr (Fin.last m)) : Language.arithmetic.Term _).le
      (t.relabel (Sum.map id Fin.castSucc)) =
      BoundedFormula.rel leSymb ![&(Fin.last m), t.relabel (Sum.map id Fin.castSucc)] from rfl]
  change (BoundedFormula.rel leSymb _ ⊓ _) = (BoundedFormula.rel leSymb _ ⊓ _); congr 2
  funext i; fin_cases i
  · simp [Term.subst]
  · dsimp; rw [term_subst_relabel, term_relabel_subst]; congr 1; ext (e | j)
    · exact e.elim
    · simp [Fin.snoc_castSucc, natCast_relabel_castSucc]

private lemma substBound_natCast_bdAllLe {m : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin m))
    (ψ : Language.arithmetic.BoundedFormula Empty (m + 1)) (xs : Fin m → ℕ) :
    (bdAllLe t ψ).substBound (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0))) =
      ∀' ((Term.var (.inr (Fin.last 0))).le
        ((t.subst (Sum.elim (Term.var ∘ Sum.inl)
          (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0))))).relabel
            (Sum.map id Fin.castSucc)) ⟹
        ψ.substBound (Fin.snoc (fun i ↦ ((xs i : Language.arithmetic.Term (Empty ⊕ Fin 0)).relabel
          (Sum.map id Fin.castSucc))) (&(Fin.last 0)))) := by
  rw [bdAllLe_def]; change (∀' _) = ∀' _; congr 2
  rw [show (Term.var (.inr (Fin.last m)) : Language.arithmetic.Term _).le
      (t.relabel (Sum.map id Fin.castSucc)) =
      BoundedFormula.rel leSymb ![&(Fin.last m), t.relabel (Sum.map id Fin.castSucc)] from rfl]
  change (BoundedFormula.rel leSymb _ ⟹ _) = (BoundedFormula.rel leSymb _ ⟹ _); congr 2
  funext i; fin_cases i
  · simp [Term.subst]
  · dsimp; rw [term_subst_relabel, term_relabel_subst]; congr 1; ext (e | j)
    · exact e.elim
    · simp [Fin.snoc_castSucc, natCast_relabel_castSucc]

/-! ### 1. Proposition 11 (`\label{prop:equationally-complete}`) and Soundness Helpers -/

/-- **Equational completeness**: if `A` is sufficiently strong and `B` is a consistent base
supporting `equalityTheory Language.arithmetic` and `A`, then any `IsOrderDelta0` sentence `δ`
supported by `B` is provable in `A`. -/
theorem hilbertProves_of_supports_isOrderDelta0 {A : Language.arithmetic.Theory}
    (hA : IsSufficientlyStrong A) {B : Base Language.arithmetic} (hBcons : IsBaseConsistent B)
    (hEq : ∀ ε ∈ equalityTheory Language.arithmetic, Supports B ε)
    (hBA : ∀ γ ∈ A, Supports B γ) {δ : Language.arithmetic.Sentence}
    (hδ : δ.IsOrderDelta0) (hBδ : Supports B δ) : A.HilbertProves δ := by
  by_contra hnot
  rcases (isSufficientlyStrong_iff.mp hA).2 δ hδ with hyes | hno
  · exact hnot hyes
  · exact (isBaseConsistent_iff.mp hBcons) ((local_soundness_hilbertProves hEq hBA hno).mp hBδ)

/-- Equational completeness derived directly from `∀ τ ∈ theoryR, A.HilbertProves τ` and
consistency of `B`, without an external `IsSufficientlyStrong` hypothesis. -/
theorem hilbertProves_of_supports_isOrderDelta0_theoryR {A : Language.arithmetic.Theory}
    (hR : ∀ τ ∈ theoryR, A.HilbertProves τ) {B : Base Language.arithmetic}
    (hBcons : IsBaseConsistent B)
    (hEq : ∀ ε ∈ equalityTheory Language.arithmetic, Supports B ε)
    (hBA : ∀ γ ∈ A, Supports B γ) {δ : Language.arithmetic.Sentence}
    (hδ : δ.IsOrderDelta0) (hBδ : Supports B δ) : A.HilbertProves δ :=
  hilbertProves_of_supports_isOrderDelta0
    (isSufficientlyStrong_of_proves_theoryR hR fun hbot ↦
      (isBaseConsistent_iff.mp hBcons) (local_soundness_hilbertProves hEq hBA hbot))
    hBcons hEq hBA hδ hBδ

private lemma supports_substClosed_congr {L : Language.{u, v}} {B : Base L}
    (hEq : ∀ ε ∈ equalityTheory L, Supports B ε)
    (ψ : L.BoundedFormula Empty 1) {t₁ t₂ : L.Term Empty}
    (heq : Supports B ((t₁.relabel Sum.inl) =' (t₂.relabel Sum.inl))) :
    Supports B (substClosed ψ t₁) → Supports B (substClosed ψ t₂) := by
  have _ : Nonempty (L.Term Empty) := ⟨t₁⟩
  have hfol : (∅ : L.Theory).HilbertProves
      (((t₁.relabel Sum.inl) =' (t₂.relabel Sum.inl)) ⟹
        (substClosed ψ t₁ ⟹ substClosed ψ t₂)) := by
    refine Theory.hilbertProves_iff_models.mpr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp,
      substClosed_def, substLast_def, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_substBound]
    intro ht h1
    refine (iff_of_eq (congrArg (BoundedFormula.Realize ψ (default : Empty → M)) ?_)).mp h1
    ext i; fin_cases i; dsimp
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, Fin.snoc_last,
      Term.realize_relabel, Term.realize_relabel]
    simpa [Function.comp_def, Subsingleton.elim (default : Empty → M) Empty.elim] using ht
  exact fun h1 ↦ ((local_soundness_hilbertProves hEq (fun _ h ↦ False.elim h) hfol).mp heq).mp h1

private lemma supports_substClosed_to_numeral {A : Language.arithmetic.Theory}
    (hR : ∀ τ ∈ theoryR, A.HilbertProves τ) {B : Base Language.arithmetic}
    (hEq : ∀ ε ∈ equalityTheory Language.arithmetic, Supports B ε)
    (hBA : ∀ γ ∈ A, Supports B γ) (ψ : Language.arithmetic.BoundedFormula Empty 1)
    (t : Language.arithmetic.Term Empty) (h : Supports B (substClosed ψ t)) :
    Supports B (substClosed ψ (t.realize Empty.elim : ℕ)) :=
  supports_substClosed_congr hEq ψ
    (local_soundness_hilbertProves hEq hBA (by
      simpa only [natCast_relabel_inl] using closedTerm_eq_numeral_of_theoryR hR t)) h

private lemma realize_nat_of_supports_isOrderSigma1 {A : Language.arithmetic.Theory}
    (hR : ∀ τ ∈ theoryR, A.HilbertProves τ) {B : Base Language.arithmetic}
    (hBmax : IsMaxiconsistent B)
    (hEq : ∀ ε ∈ equalityTheory Language.arithmetic, Supports B ε)
    (hBA : ∀ γ ∈ A, Supports B γ) {m : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty m} (hφ : φ.IsOrderSigma1) :
    ∀ {xs : Fin m → ℕ},
      Supports B (φ.substBound (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0)))) →
      φ.Realize Empty.elim xs := by
  have hBcons : IsBaseConsistent B := (isMaxiconsistent_iff.mp hBmax).1
  have hBcons' : ¬ Supports B (⊥ : Language.arithmetic.Sentence) := isBaseConsistent_iff.mp hBcons
  induction hφ with
  | @of_isOrderDelta0 m δ hδ =>
    intro xs hBφ
    have hprf : A.HilbertProves (δ.substBound (fun i ↦ (xs i : _))) :=
      hilbertProves_of_supports_isOrderDelta0_theoryR hR hBcons hEq hBA (hδ.substBound _) hBφ
    by_contra hnot
    have hcon := isSufficientlyStrong_of_proves_theoryR hR fun hb ↦
      hBcons' (local_soundness_hilbertProves hEq hBA hb)
    exact hcon.isSyntacticallyConsistent (.mp
      ((hilbertProves_isOrderDelta0_of_nat_of_theoryR hR (hδ.substBound _)).2 fun hsat ↦ hnot <| by
        simp only [Sentence.Realize, Formula.Realize, realize_substBound,
          realize_natCast, Nat.cast_id] at hsat
        exact congrArg (fun v ↦ δ.Realize v xs) (Subsingleton.elim _ _) ▸ hsat) hprf)
  | inf _ _ ih₁ ih₂ =>
    intro xs hBφ; rw [BoundedFormula.realize_inf]
    change Supports B (_ ⊓ _) at hBφ; rw [supports_inf_iff] at hBφ
    exact ⟨ih₁ hBφ.1, ih₂ hBφ.2⟩
  | sup _ _ ih₁ ih₂ =>
    intro xs hBφ; rw [BoundedFormula.realize_sup]
    change Supports B (_ ⊔ _) at hBφ; rw [hBmax.supports_sup_iff] at hBφ
    exact hBφ.elim (Or.inl ∘ ih₁) (Or.inr ∘ ih₂)
  | @bdAllLe m t ψ _ ih =>
    intro xs hBφ; rw [realize_bdAllLe]; intro a ha
    rw [substBound_natCast_bdAllLe] at hBφ
    have hinst := (supports_all_iff.mp hBφ) (a : Language.arithmetic.Term Empty)
    have hle_eq :
        substClosed ((Term.var (.inr (Fin.last 0))).le
          ((t.subst (Sum.elim (Term.var ∘ Sum.inl)
            (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0))))).relabel
              (Sum.map id Fin.castSucc))) (a : Language.arithmetic.Term Empty) =
        (((a : Language.arithmetic.Term (Empty ⊕ Fin 0))).le
          (t.subst (Sum.elim (Term.var ∘ Sum.inl)
            (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0)))))) := by
      rw [substClosed_def, substLast_def]
      change BoundedFormula.rel leSymb _ = BoundedFormula.rel leSymb _; congr 1
      funext i; fin_cases i
      · dsimp; rw [natCast_relabel_inl, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
      · dsimp; rw [term_subst_relabel, term_subst_subst]
        refine congrArg t.subst (funext fun x ↦ ?_)
        rcases x with e | j; · exact e.elim
        · simp [natCast_subst]
    change Supports B (substClosed (_ ⟹ _) _) at hinst
    rw [substClosed_imp, hle_eq, substClosed_def, substLast_substBound_num,
      natCast_relabel_inl] at hinst
    have hleA : A.HilbertProves (((a : Language.arithmetic.Term (Empty ⊕ Fin 0))).le
        (t.subst (Sum.elim (Term.var ∘ Sum.inl)
          (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0)))))) := by
      refine (hilbertProves_isOrderDelta0_of_nat_of_theoryR hR
        (BoundedFormula.IsAtomic.rel _ _).isOrderDelta0).1 ?_
      rw [sentence_realize_iff_rc ℕ _ finZeroElim]
      change (((a : Language.arithmetic.Term (Empty ⊕ Fin 0))).le
        (t.subst (Sum.elim (Term.var ∘ Sum.inl)
          (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0)))))).Realize
        Empty.elim finZeroElim
      rw [Term.realize_le, realize_natCast, Nat.cast_id, Term.realize_subst]
      have heq : (fun x : Empty ⊕ Fin m ↦ Term.realize (Sum.elim Empty.elim finZeroElim)
          (Sum.elim (Term.var ∘ Sum.inl)
            (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0))) x)) =
          Sum.elim Empty.elim xs := by
        ext (e | i); · exact e.elim
        · simp
      rw [heq]; exact ha
    have hBψ := hinst.mp (local_soundness_hilbertProves hEq hBA hleA)
    exact ih (xs := Fin.snoc xs a) (by
      convert hBψ using 2; funext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i)
  | @bdExLe m t ψ _ ih =>
    intro xs hBφ; rw [realize_bdExLe]; rw [substBound_natCast_bdExLe] at hBφ
    obtain ⟨u, hu⟩ := (hBmax.supports_ex_iff _).mp hBφ
    have hu' := supports_substClosed_to_numeral hR hEq hBA _ u hu
    let a : ℕ := u.realize Empty.elim
    change Supports B (substClosed (_ ⊓ _) (a : Language.arithmetic.Term Empty)) at hu'
    rw [substClosed_def] at hu'
    change Supports B (substLast _ _ ⊓ substLast _ _) at hu'
    rw [supports_inf_iff] at hu'
    have hle_a : a ≤ t.realize (Sum.elim Empty.elim xs) := by
      have hB_le : Supports B (((a : Language.arithmetic.Term (Empty ⊕ Fin 0))).le
          (t.subst (Sum.elim (Term.var ∘ Sum.inl)
            (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0)))))) := by
        convert hu'.1 using 2; rw [substLast_def]
        change BoundedFormula.rel leSymb _ = BoundedFormula.rel leSymb _; congr 1
        funext i; fin_cases i
        · dsimp; rw [natCast_relabel_inl, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
        · dsimp; rw [term_subst_relabel, term_subst_subst]
          refine congrArg t.subst (funext fun x ↦ ?_)
          rcases x with e | j; · exact e.elim
          · simp [natCast_subst]
      have hA_le := hilbertProves_of_supports_isOrderDelta0_theoryR hR hBcons hEq hBA
        (BoundedFormula.IsAtomic.rel _ _).isOrderDelta0 hB_le
      by_contra hnot
      have hcon := isSufficientlyStrong_of_proves_theoryR hR fun hb ↦
        hBcons' (local_soundness_hilbertProves hEq hBA hb)
      refine hcon.isSyntacticallyConsistent (.mp
        ((hilbertProves_isOrderDelta0_of_nat_of_theoryR hR
          (BoundedFormula.IsAtomic.rel _ _).isOrderDelta0).2 fun hsat ↦ hnot ?_) hA_le)
      rw [sentence_realize_iff_rc ℕ _ finZeroElim] at hsat
      change (((a : Language.arithmetic.Term (Empty ⊕ Fin 0))).le
        (t.subst (Sum.elim (Term.var ∘ Sum.inl)
          (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0)))))).Realize
        Empty.elim finZeroElim at hsat
      rw [Term.realize_le, realize_natCast, Nat.cast_id, Term.realize_subst] at hsat
      have heq : (fun x : Empty ⊕ Fin m ↦ Term.realize (Sum.elim Empty.elim finZeroElim)
          (Sum.elim (Term.var ∘ Sum.inl)
            (fun i ↦ (xs i : Language.arithmetic.Term (Empty ⊕ Fin 0))) x)) =
          Sum.elim Empty.elim xs := by
        ext (e | i); · exact e.elim
        · simp
      rw [heq] at hsat; exact hsat
    have hu2 := hu'.2
    rw [substLast_substBound_num, natCast_relabel_inl] at hu2
    exact ⟨a, hle_a, ih (xs := Fin.snoc xs a) (by
      convert hu2 using 2; funext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i)⟩
  | @ex m ψ _ ih =>
    intro xs hBφ; rw [BoundedFormula.realize_ex]
    change Supports B (∃' _) at hBφ
    obtain ⟨u, hu⟩ := (hBmax.supports_ex_iff _).mp hBφ
    have hu' := supports_substClosed_to_numeral hR hEq hBA _ u hu
    rw [substClosed_def] at hu'
    change Supports B ((ψ.substBound (Fin.snoc (fun i ↦ ((xs i : Language.arithmetic.Term
      (Empty ⊕ Fin 0)).relabel (Sum.map id Fin.castSucc))) (&(Fin.last 0)))).substLast
      (((u.realize Empty.elim : ℕ) : Language.arithmetic.Term Empty).relabel Sum.inl)) at hu'
    rw [substLast_substBound_num, natCast_relabel_inl] at hu'
    exact ⟨u.realize Empty.elim, ih (xs := Fin.snoc xs (u.realize Empty.elim)) (by
      convert hu' using 2; funext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i)⟩

/-! ### 2. Arity-Indexed Prefix Closure and Reflection Theorem (`\label{thm:reflection}`) -/

private lemma pref_hilbertProves_prfAritySec3_imp {P : ArithTheoryPresentation}
    {A : Language.arithmetic.Theory} (hR : ∀ τ ∈ theoryR, A.HilbertProves τ)
    (p m k₀ f₀ k₁ f₁ : ℕ) :
    A.HilbertProves
      ((((prfAritySec3Formula P).substBound
          ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), k₀, f₀]) ⊓
        (eltFormula.substBound
          ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), m, Nat.pair k₁ f₁])) ⟹
        ((prfAritySec3Formula P).substBound
          ![(prefCode p (m + 1) : Language.arithmetic.Term (Empty ⊕ Fin 0)), k₁, f₁])) := by
  have hR' : theoryR.HilbertProves
      (((((prfAritySec3Formula P).substBound
          ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), k₀, f₀]) ⊓
        (eltFormula.substBound
          ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), m, Nat.pair k₁ f₁])) ⟹
        ((prfAritySec3Formula P).substBound
          ![(prefCode p (m + 1) : Language.arithmetic.Term (Empty ⊕ Fin 0)), k₁, f₁])) :
        Language.arithmetic.Sentence) := by
    refine Theory.hilbertProves_iff_models.mpr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
    let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
    let _ := mulOfStructure M; let _ := leOfStructure M
    let _ := compatibleArithmeticOfStructure M
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_substBound,
      Subsingleton.elim (default : Empty → M) Empty.elim]
    have hvec3 (a b c : ℕ) : (fun i : Fin 3 ↦ ((![(a : Language.arithmetic.Term _), b, c] i).realize
        (Sum.elim Empty.elim (default : Fin 0 → M)))) =
        ![evalNumeral M a, evalNumeral M b, evalNumeral M c] := by
      ext i; fin_cases i <;> simp
    rw [hvec3 p k₀ f₀, hvec3 p m (Nat.pair k₁ f₁), hvec3 (prefCode p (m + 1)) k₁ f₁]
    have hpM (a b c : ℕ) : pairFormula.Realize Empty.elim
        ![evalNumeral M a, evalNumeral M b, evalNumeral M c] ↔ Nat.pair a b = c :=
      (iff_of_eq (congrArg (pairFormula.Realize Empty.elim) (by
        ext i; fin_cases i <;> rfl))).trans
        ((realize_isOrderDelta0_evalNumeral_iff (M := M) isOrderDelta0_pairFormula ![a, b, c]).trans
          (realize_pairFormula_iff a b c))
    rintro ⟨hprf, helt⟩
    rw [eltFormula_def] at helt
    simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M, Term.realize_le,
      realize_bvar_M, fin_snoc_3, fin_snoc_4, Matrix.cons_val] at helt
    obtain ⟨Lm, hLmp, cm, hcmp, ⟨hpm, hm_le⟩, hβm⟩ := helt
    have hm_le' : Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
        ![evalNumeral M m, Lm] := by rwa [← leOfStructure_le_iff]
    rw [leOfStructure_le_iff, relMap_le_evalNumeral_iff] at hLmp hcmp
    obtain ⟨L₁, _, rfl⟩ := hLmp; obtain ⟨c₁, _, rfl⟩ := hcmp
    have hp_unp : Nat.pair L₁ c₁ = p := (hpM L₁ c₁ p).mp hpm
    rw [evalNumeral_le_evalNumeral_iff] at hm_le'
    rw [prfAritySec3Formula_def] at hprf ⊢
    simp only [realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      realize_bdAllLe, realize_subst3_M, realize_subst4_M, realize_bvar_M, fin_snoc_3,
      fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7, fin_snoc_8, Matrix.cons_val] at hprf ⊢
    obtain ⟨Lp, hLpp, cp, hcpp, ⟨hp_pair, _⟩, hsteps⟩ := hprf
    rw [leOfStructure_le_iff, relMap_le_evalNumeral_iff] at hLpp hcpp
    obtain ⟨L₀, _, rfl⟩ := hLpp; obtain ⟨c₀, _, rfl⟩ := hcpp
    have hp0_unp : Nat.pair L₀ c₀ = p := (hpM L₀ c₀ p).mp hp_pair
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp (hp0_unp.trans hp_unp.symm)
    refine ⟨evalNumeral M m, ?_, evalNumeral M c₀, ?_, ⟨(hpM m c₀ _).mpr
      (by simp [prefCode_def, ← hp0_unp]), ⟨evalNumeral M (Nat.pair k₁ f₁),
      (hpM k₁ f₁ _).mpr rfl, hβm⟩⟩, fun i hi ↦ ?_⟩
    · rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]
      simpa [prefCode_def, ← hp0_unp] using Nat.left_le_pair m c₀
    · rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]
      simpa [prefCode_def, ← hp0_unp] using Nat.right_le_pair m c₀
    · rw [leOfStructure_le_iff, relMap_le_evalNumeral_iff] at hi; obtain ⟨i₀, hi₀, rfl⟩ := hi
      exact hsteps (evalNumeral M i₀) (by
        rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]; exact hi₀.trans hm_le')
  have mono : ∀ {k} {ψ : Language.arithmetic.BoundedFormula Empty k},
      theoryR.HilbertProves ψ → A.HilbertProves ψ := by
    intro k ψ h; induction h with
    | ax hτ => exact hR _ hτ | logicAx hlog => exact .logicAx hlog
    | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | gen _ ih => exact .gen ih
    | weaken _ ih => exact .weaken ih
  exact mono hR'

private lemma hilbertProves_provFormula_iff_prfArity (P : ArithTheoryPresentation)
    (φ : Language.arithmetic.Sentence) :
    (∅ : Language.arithmetic.Theory).HilbertProves
      (substNumeral P.provFormula (encodeSentence φ) ⟹
        ∃' ((prfAritySec3Formula P).substBound ![&0, 0, encodeSentence φ])) := by
  refine Theory.hilbertProves_iff_models.mpr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
  let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
  let _ := mulOfStructure M; let _ := leOfStructure M
  rw [substNumeral_def, P.provFormula_def, P.prfFormula_def,
    Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp,
    Subsingleton.elim (default : Empty → M) Empty.elim]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    realize_bvar_M, fin_snoc_default1, fin_snoc_1, realize_natCast_eq_evalNumeral,
    realize_subst3_M, Matrix.cons_val_zero]
  rintro ⟨x, rfl, p, hp⟩
  refine ⟨p, ?_⟩
  change (bdExLe (&1) _).Realize Empty.elim _ at hp
  rw [prfAritySec3Formula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_bdAllLe, realize_subst3_M, realize_subst4_M, realize_bvar_M, fin_snoc_2,
    fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7, fin_snoc_8,
    Matrix.cons_val] at hp ⊢
  change ∃ L ≤ p, ∃ c ≤ p, _ at hp ⊢
  have hz {m₁ m₂ : ℕ} (v₁ : Fin m₁ → M) (v₂ : Fin m₂ → M) :
      Term.realize (Sum.elim Empty.elim v₁) (0 : Language.arithmetic.Term (Empty ⊕ Fin m₁)) =
      Term.realize (Sum.elim Empty.elim v₂) (0 : Language.arithmetic.Term (Empty ⊕ Fin m₂)) := by
    change Structure.funMap zeroFunc _ = Structure.funMap zeroFunc _
    exact congrArg (Structure.funMap zeroFunc) (arity_el0 _ _)
  obtain ⟨L, hL, c, hc, ⟨hp_pair, eL, h0x, hβL⟩, hsteps⟩ := hp
  exact ⟨L, hL, c, hc, ⟨hp_pair, eL, hz _ _ ▸ h0x, hβL⟩, hsteps⟩

private lemma supports_substBound3_to_vec {B : Base Language.arithmetic}
    (φ : Language.arithmetic.BoundedFormula Empty 3) (a b c : ℕ)
    (h : Supports B (φ.substBound ![a, b, c])) :
    Supports B (φ.substBound (fun i ↦
      (![a, b, c] i : Language.arithmetic.Term (Empty ⊕ Fin 0)))) := by
  convert h using 2; ext i; fin_cases i <;> rfl

private lemma supports_substBound2_to_vec {B : Base Language.arithmetic}
    (φ : Language.arithmetic.BoundedFormula Empty 2) (a b : ℕ)
    (h : Supports B (φ.substBound ![a, b])) :
    Supports B (φ.substBound (fun i ↦
      (![a, b] i : Language.arithmetic.Term (Empty ⊕ Fin 0)))) := by
  convert h using 2; ext i; fin_cases i <;> rfl

private theorem maxiconsistent_reflection_ind {P : ArithTheoryPresentation}
    {A : Language.arithmetic.Theory}
    (hPA : ∀ τ ∈ P.theory, A.HilbertProves τ)
    (hR : ∀ τ ∈ theoryR, A.HilbertProves τ)
    {BStar : Base Language.arithmetic} (hBmax : IsMaxiconsistent BStar)
    (hEq : ∀ ε ∈ equalityTheory Language.arithmetic, Supports BStar ε)
    (hBA : ∀ γ ∈ A, Supports BStar γ) :
    ∀ n : ℕ, ∀ (p k f : ℕ),
      Supports BStar ((prfAritySec3Formula P).substBound
        ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), k, f]) →
      Supports BStar (seqFormula.substBound
        ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), n]) →
      ∀ σ : Fin k → Language.arithmetic.Term Empty,
        Supports BStar (substClosedVec (decodePseudo f k) σ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p k f hBprf hBseq σ
    have hnat_seq : seqFormula.Realize Empty.elim ![p, n] :=
      realize_nat_of_supports_isOrderSigma1 hR hBmax hEq hBA
        isOrderDelta0_seqFormula.isOrderSigma1 (supports_substBound2_to_vec seqFormula p n hBseq)
    obtain ⟨hn_pos, hp_len⟩ := (realize_seqFormula_nat_iff p n).mp hnat_seq
    let L := p.unpair.1
    let c := p.unpair.2
    have hL_eq : L + 1 = n := hp_len
    have hnat_prf : (prfAritySec3Formula P).Realize Empty.elim ![p, k, f] :=
      realize_nat_of_supports_isOrderSigma1 hR hBmax hEq hBA
        (isOrderSigma1_prfAritySec3Formula P)
        (supports_substBound3_to_vec (prfAritySec3Formula P) p k f hBprf)
    obtain ⟨hβL, hsteps⟩ := (realize_prfAritySec3Formula_nat_iff P p k f).mp hnat_prf
    obtain ⟨k', f', hβL', hstep⟩ := hsteps L le_rfl
    have hkf : k' = k ∧ f' = f := Nat.pair_eq_pair.mp (hβL'.symm.trans hβL)
    rcases hkf with ⟨rfl, rfl⟩
    have hstep_dec := rule_step_decode_nat hstep
    have hPrefSub (j k₁ f₁ : ℕ) (hj : j < L) (hβj : Nat.beta c j = Nat.pair k₁ f₁) :
        Supports BStar ((prfAritySec3Formula P).substBound
          ![(prefCode p (j + 1) : Language.arithmetic.Term (Empty ⊕ Fin 0)), k₁, f₁]) ∧
        Supports BStar (seqFormula.substBound
          ![(prefCode p (j + 1) : Language.arithmetic.Term (Empty ⊕ Fin 0)), j + 1]) := by
      have hA_eltj := seq_elt_exists_numeral hR (p := p) (i := j) hj.le
      change A.HilbertProves (eltFormula.substBound
        ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), j, Nat.beta c j]) at hA_eltj
      rw [hβj] at hA_eltj
      have hB_eltj := local_soundness_hilbertProves hEq hBA hA_eltj
      have hB_pref := (local_soundness_hilbertProves hEq hBA
        (pref_hilbertProves_prfAritySec3_imp hR p j k' f' k₁ f₁)).mp
        (supports_inf_iff.mpr ⟨hBprf, hB_eltj⟩)
      have hB_len := local_soundness_hilbertProves hEq hBA
        (len_seqFormula_prefCode hR (p := p) (k := j + 1) (Nat.succ_pos j)).2
      exact ⟨hB_pref, hB_len⟩
    rcases hstep_dec with ⟨rfl, τ, hτP, _, hdec⟩ | hlog |
        ⟨j₁, hj₁, j₂, hj₂, a, hβ1, hβ2, hdec⟩ | ⟨j, hj, a, hβj, _, hdec⟩ |
        ⟨j, hj, k₀, a, hβj, rfl, hdec⟩
    · rw [hdec, substClosedVec_zero]
      exact local_soundness_hilbertProves hEq hBA (hPA τ hτP)
    · exact local_soundness_hilbertProves_open hEq hBA (hlog.mono (Set.empty_subset A)) σ
    · obtain ⟨hB_p1, hB_l1⟩ := hPrefSub j₁ k' (impCode a f') hj₁ hβ1
      obtain ⟨hB_p2, hB_l2⟩ := hPrefSub j₂ k' a hj₂ hβ2
      have h1 := ih (j₁ + 1) (by omega) _ k' (impCode a f') hB_p1 hB_l1 σ
      have h2 := ih (j₂ + 1) (by omega) _ k' a hB_p2 hB_l2 σ
      rw [hdec, substClosedVec_imp] at h1
      exact h1.mp h2
    · obtain ⟨hB_pj, hB_lj⟩ := hPrefSub j (k' + 1) a hj hβj
      rw [hdec, substClosedVec_def]
      change Supports BStar (∀' ((decodePseudo a (k' + 1)).substBound
        (Fin.snoc (fun i ↦ ((σ i).relabel Sum.inl).relabel (Sum.map id Fin.castSucc))
          (&(Fin.last 0)))))
      rw [supports_all_iff]; intro t
      rw [substClosedVec_all]
      exact ih (j + 1) (by omega) _ (k' + 1) a hB_pj hB_lj (Fin.snoc σ t)
    · obtain ⟨hB_pj, hB_lj⟩ := hPrefSub j k₀ a hj hβj
      have h1 := ih (j + 1) (by omega) _ k₀ a hB_pj hB_lj (fun i ↦ σ i.castSucc)
      have hσ : σ = Fin.snoc (fun i ↦ σ i.castSucc) (σ (Fin.last k₀)) :=
        funext (Fin.lastCases (by simp) fun _ ↦ by simp)
      rw [hdec, hσ, substClosedVec_weakenLast]; exact h1

/-- **Reflection Principle**: for any arithmetical theory presentation `P` and theory `A` proving
every axiom of `P` and every axiom of `theoryR`, `A ∪ equalityTheory Language.arithmetic`
validates `substNumeral P.provFormula ⌈φ⌉ ⟹ φ` for every arithmetic sentence `φ`. -/
theorem valid_reflection_of_presentation {P : ArithTheoryPresentation}
    {A : Language.arithmetic.Theory} (hPA : ∀ τ ∈ P.theory, A.HilbertProves τ)
    (hR : ∀ τ ∈ theoryR, A.HilbertProves τ) (φ : Language.arithmetic.Sentence) :
    Valid (A ∪ equalityTheory Language.arithmetic)
      (substNumeral P.provFormula (encodeSentence φ) ⟹ φ) := by
  rw [valid_iff]; intro B hB
  by_contra hnot
  obtain ⟨BStar, hBBStar, hBmax, hnStar⟩ := exists_isMaxiconsistent_superset_not_supports hnot
  have hBA : ∀ γ ∈ A, Supports BStar γ := fun γ hγ ↦ (hB γ (Or.inl hγ)).mono hBBStar
  have hEq : ∀ ε ∈ equalityTheory Language.arithmetic, Supports BStar ε :=
    fun ε hε ↦ (hB ε (Or.inr hε)).mono hBBStar
  rw [hBmax.supports_imp_iff_imp] at hnStar; push Not at hnStar
  obtain ⟨hBprov, hnφ⟩ := hnStar
  have hBex : Supports BStar
      (∃' ((prfAritySec3Formula P).substBound ![&0, 0, encodeSentence φ])) :=
    (local_soundness_hilbertProves hEq hBA
      ((hilbertProves_provFormula_iff_prfArity P φ).mono (Set.empty_subset A))).mp hBprov
  obtain ⟨u, hu⟩ := (hBmax.supports_ex_iff _).mp hBex
  let p : ℕ := u.realize Empty.elim
  have hBp : Supports BStar ((prfAritySec3Formula P).substBound
      ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), 0, encodeSentence φ]) := by
    have hu' := supports_substClosed_to_numeral hR hEq hBA _ u hu
    rw [substClosed_def, substLast_def, substBound_substBound] at hu'
    convert hu' using 2; funext i; fin_cases i
    · dsimp; rw [natCast_relabel_inl, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    · dsimp; conv_rhs => rw [← natCast_zero, natCast_subst]; rw [natCast_zero]
    · dsimp; rw [natCast_subst]
  have hp_pref : prefCode p (p.unpair.1 + 1) = p := by
    rw [prefCode_def, Nat.add_sub_cancel, Nat.pair_unpair]
  have hBseq : Supports BStar (seqFormula.substBound
      ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), p.unpair.1 + 1]) := by
    have hseq := local_soundness_hilbertProves hEq hBA
      (len_seqFormula_prefCode hR (p := p) (k := p.unpair.1 + 1) (Nat.succ_pos _)).2
    rwa [hp_pref] at hseq
  have hBφ := maxiconsistent_reflection_ind hPA hR hBmax hEq hBA (p.unpair.1 + 1) p 0
    (encodeSentence φ) hBp hBseq finZeroElim
  rw [encodeSentence_def, decodePseudo_encodeBoundedFormula, substClosedVec_zero] at hBφ
  exact hnφ hBφ

/-- Reflection principle formulated using the Section 3 predicate `provSec3Formula P`. -/
theorem valid_reflection_provSec3_of_presentation {P : ArithTheoryPresentation}
    {A : Language.arithmetic.Theory} (hPA : ∀ τ ∈ P.theory, A.HilbertProves τ)
    (hR : ∀ τ ∈ theoryR, A.HilbertProves τ) (φ : Language.arithmetic.Sentence) :
    Valid (A ∪ equalityTheory Language.arithmetic)
      (substNumeral (provSec3Formula P) (encodeSentence φ) ⟹ φ) := by
  have heq : (∅ : Language.arithmetic.Theory).HilbertProves
      (substNumeral (provSec3Formula P) (encodeSentence φ) ⟹
        substNumeral P.provFormula (encodeSentence φ)) := by
    refine Theory.hilbertProves_iff_models.mpr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
    have hp := (realize_all1_M _).mp
      ((hilbertProves_provSec3Formula_iff P).models.realize_sentence M)
    rw [Sentence.realize_imp, substNumeral_def, substNumeral_def]
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual]
    rintro ⟨a, ha, hp3⟩
    refine ⟨a, ha, ?_⟩
    have hp' := (BoundedFormula.realize_iff.mp (hp a)).mp
    have hfa : Fin.snoc (default : Fin 0 → M) a = ![a] := by ext i; fin_cases i; rfl
    have he0 : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    rw [he0, hfa] at hp3 ⊢
    exact hp' hp3
  rw [valid_iff]; intro B hB
  have h1 := valid_iff.mp (valid_reflection_of_presentation hPA hR φ) B hB
  have hEq : ∀ ε ∈ equalityTheory Language.arithmetic, Supports B ε := fun ε hε ↦ hB ε (Or.inr hε)
  have hBA : ∀ γ ∈ A, Supports B γ := fun γ hγ ↦ hB γ (Or.inl hγ)
  have himp := local_soundness_hilbertProves hEq hBA (heq.mono (Set.empty_subset A))
  exact supports_imp_iff_forall.mpr fun C hBC hC3 ↦
    (h1.mono hBC).mp ((himp.mono hBC).mp hC3)

/-- Reflection specialization for Peano Arithmetic (`peanoWithEq`). -/
theorem valid_reflection_peano (φ : Language.arithmetic.Sentence) :
    Valid peanoWithEq (substNumeral peanoPresentation.provFormula (encodeSentence φ) ⟹ φ) := by
  rw [peanoWithEq_def]
  exact valid_reflection_of_presentation
    (fun τ hτ ↦ .ax (by rw [peanoPresentation_def] at hτ; exact hτ))
    hilbertProves_theoryR_of_peanoTheory φ

/-- Reflection specialization for Robinson's Arithmetic (`robinsonQWithEq`). -/
theorem valid_reflection_robinsonQ (φ : Language.arithmetic.Sentence) :
    Valid robinsonQWithEq
      (substNumeral robinsonQPresentation.provFormula (encodeSentence φ) ⟹ φ) := by
  rw [robinsonQWithEq_def]
  exact valid_reflection_of_presentation
    (fun τ hτ ↦ .ax (by rw [robinsonQPresentation_theory] at hτ; exact hτ))
    hilbertProves_theoryR_of_robinsonQ φ

/-! ### 3. Consistency Support and Main Separation Results -/

/-- Semantic support of `P.conSentence`: `A ∪ equalityTheory Language.arithmetic ⊩ Con(P)`. -/
theorem valid_conSentence_of_presentation {P : ArithTheoryPresentation}
    {A : Language.arithmetic.Theory} (hPA : ∀ τ ∈ P.theory, A.HilbertProves τ)
    (hR : ∀ τ ∈ theoryR, A.HilbertProves τ) :
    Valid (A ∪ equalityTheory Language.arithmetic) P.conSentence := by
  have href := valid_reflection_of_presentation hPA hR ⊥
  rw [P.conSentence_def, botCode_eq_encodeSentence_bot]
  exact href

/-- Semantic support of `conSec3Sentence P`:
`A ∪ equalityTheory Language.arithmetic ⊩ Con_3(P)`. -/
theorem valid_conSentence_provSec3_of_presentation {P : ArithTheoryPresentation}
    {A : Language.arithmetic.Theory} (hPA : ∀ τ ∈ P.theory, A.HilbertProves τ)
    (hR : ∀ τ ∈ theoryR, A.HilbertProves τ) :
    Valid (A ∪ equalityTheory Language.arithmetic) (conSec3Sentence P) := by
  rw [conSec3Sentence_def]
  exact valid_reflection_provSec3_of_presentation hPA hR ⊥

/-- Peano arithmetic `peanoWithEq` supports its formalized consistency
`peanoPresentation.conSentence`. -/
theorem valid_conSentence_peano : Valid peanoWithEq peanoPresentation.conSentence :=
  valid_reflection_peano ⊥

/-- Robinson arithmetic `robinsonQWithEq` supports `robinsonQPresentation.conSentence`. -/
theorem valid_conSentence_robinsonQ : Valid robinsonQWithEq robinsonQPresentation.conSentence :=
  valid_reflection_robinsonQ ⊥

/-- Equivalence (`L915` of `main.tex`): `Γ ⊩ Con(P)` iff `Γ, Prov_P(⌈⊥⌉) ⊩ ⊥`. -/
theorem valid_conSentence_iff_provBot_bot (P : ArithTheoryPresentation)
    (Γ : Language.arithmetic.Theory) :
    Valid Γ P.conSentence ↔ Valid (insert (substNumeral P.provFormula (encodeSentence ⊥)) Γ) ⊥ := by
  rw [P.conSentence_def, botCode_eq_encodeSentence_bot, valid_iff, valid_iff]
  change (∀ B : Base Language.arithmetic, (∀ ψ ∈ Γ, Supports B ψ) →
      Supports B (substNumeral P.provFormula (encodeSentence ⊥) ⟹ ⊥)) ↔
    (∀ B : Base Language.arithmetic,
      (∀ ψ ∈ insert (substNumeral P.provFormula (encodeSentence ⊥)) Γ, Supports B ψ) →
      Supports B (⊥ : Language.arithmetic.Sentence))
  constructor
  · intro h B hB
    exact (h B fun ψ hψ ↦ hB ψ (Set.mem_insert_of_mem _ hψ)).mp (hB _ (Set.mem_insert _ _))
  · intro h B hB
    exact supports_imp_iff_forall.mpr fun C hBC hC ↦
      h C fun ψ hψ ↦ hψ.elim (· ▸ hC) fun hΓ ↦ (hB ψ hΓ).mono hBC

private def bfSize {L : Language.{u, v}} : ∀ {k : ℕ}, L.BoundedFormula Empty k → ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 0
  | _, .imp φ ψ => bfSize φ + bfSize ψ + 1
  | _, .all φ => bfSize φ + 1

private lemma bfSize_substBound {L : Language.{u, v}} :
    ∀ {n m : ℕ} (φ : L.BoundedFormula Empty n) (σ : Fin n → L.Term (Empty ⊕ Fin m)),
      bfSize (φ.substBound σ) = bfSize φ
  | _, _, .falsum, _ | _, _, .equal _ _, _ | _, _, .rel _ _, _ => rfl
  | _, _, .imp φ ψ, σ => by
    change bfSize (φ.substBound σ) + bfSize (ψ.substBound σ) + 1 = _
    rw [bfSize_substBound φ σ, bfSize_substBound ψ σ]; rfl
  | _, _, .all φ, σ => by
    change bfSize (φ.substBound _) + 1 = bfSize φ + 1
    rw [bfSize_substBound φ _]

private lemma realize_alls_iff {L : Language.{u, v}} {M : Type*} [L.Structure M] :
    ∀ {k : ℕ} (ψ : L.BoundedFormula Empty k),
      M ⊨ ψ.alls ↔ ∀ xs : Fin k → M, ψ.Realize Empty.elim xs
  | 0, ψ => by
    refine ⟨fun h xs ↦ ?_, fun h ↦ ?_⟩
    · rw [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        arity_el0 default xs] at h; exact h
    · rw [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
        arity_el0 default finZeroElim]
      exact h finZeroElim
  | k + 1, ψ => by
    rw [BoundedFormula.alls, realize_alls_iff (∀' ψ)]
    refine ⟨fun h xs ↦ ?_, fun h xs ↦ ?_⟩
    · have h' := (BoundedFormula.realize_all.mp (h (Fin.init xs))) (xs (Fin.last k))
      rwa [Fin.snoc_init_self] at h'
    · rw [BoundedFormula.realize_all]; intro x; exact h (Fin.snoc xs x)

/-- Every model `M` satisfies `equalityTheory L`. -/
theorem models_equalityTheory {L : Language.{u, v}} (M : Type*) [L.Structure M] :
    M ⊨ equalityTheory L := by
  rw [equalityTheory_def, Theory.model_iff]; rintro _ ⟨k, ψ, heq, rfl⟩
  rw [realize_alls_iff]; intro xs; cases heq with
  | eqRefl _ => simp [realize_bdEqual]
  | eqSymm _ _ => simp [realize_bdEqual, eq_comm]
  | eqTrans _ _ _ => simp only [realize_imp, realize_bdEqual]; exact Eq.trans
  | eqFunc _ _ _ =>
    rw [realize_impOfFin]; intro h; simp only [realize_bdEqual, Term.realize_func]
    congr 1; funext i; exact h i
  | eqRel R ts₁ ts₂ =>
    rw [realize_impOfFin]; intro h hr
    have hfun : (fun i ↦ Term.realize (Sum.elim Empty.elim xs) (ts₁ i)) =
        (fun i ↦ Term.realize (Sum.elim Empty.elim xs) (ts₂ i)) := funext h
    change Structure.RelMap R _ at hr ⊢; rwa [← hfun]

/-- Valuation base induced by an `L`-structure `M` in which every element is denoted by a closed
term and at least one closed atom fails is maxiconsistent and agrees with `M ⊨ σ` on all
sentences. -/
theorem valuationBase_supports_iff_of_termSurj {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (hsurj : ∀ m : M, ∃ t : L.Term Empty, t.realize Empty.elim = m)
    (href : ∃ A₀ : ClosedAtom L, ¬ (M ⊨ A₀.1)) :
    IsMaxiconsistent (valuationBase fun A : ClosedAtom L ↦ M ⊨ A.1) ∧
    ∀ σ : L.Sentence,
      Supports (valuationBase fun A : ClosedAtom L ↦ M ⊨ A.1) σ ↔ (M ⊨ σ) := by
  let B : Base L := valuationBase fun A : ClosedAtom L ↦ M ⊨ A.1
  have hmax : IsMaxiconsistent B := isMaxiconsistent_valuationBase href
  have hgen : ∀ n : ℕ, ∀ σ : L.Sentence, bfSize σ = n → (Supports B σ ↔ (M ⊨ σ)) := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro σ hn; cases σ with
      | falsum => exact ⟨fun h ↦ False.elim ((isBaseConsistent_iff.mp (isMaxiconsistent_iff.mp
          hmax).1) h), fun h ↦ False.elim h⟩
      | equal t₁ t₂ =>
        change Supports B (t₁ =' t₂) ↔ _
        rw [supports_equal_iff, baseDerives_valuationBase_iff]; rfl
      | rel R ts => rw [supports_rel_iff, baseDerives_valuationBase_iff]
      | imp σ₁ σ₂ =>
        rw [hmax.supports_imp_iff_imp, ih (bfSize σ₁)
            (by rw [← hn]; simp only [bfSize]; omega) σ₁ rfl,
          ih (bfSize σ₂)
            (by rw [← hn]; simp only [bfSize]; omega) σ₂ rfl]; rfl
      | all σ₀ =>
        rw [supports_all_iff]
        have ih' (t : L.Term Empty) : Supports B (substClosed σ₀ t) ↔
            σ₀.Realize (default : Empty → M) (Fin.snoc default (t.realize Empty.elim)) := by
          refine (ih (bfSize (substClosed σ₀ t)) (by
            rw [← hn, substClosed_def, substLast_def, bfSize_substBound]
            simp only [bfSize]; omega) (substClosed σ₀ t) rfl).trans ?_
          simp only [substClosed_def, substLast_def, Sentence.Realize, Formula.Realize,
            BoundedFormula.realize_substBound]
          refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize σ₀) (Subsingleton.elim _ _) ?_)
          ext i; fin_cases i
          dsimp
          rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, Fin.snoc_last,
            Term.realize_relabel]
          simp [Subsingleton.elim (default : Empty → M) Empty.elim]
        simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
        refine ⟨fun h m ↦ ?_, fun h t ↦ (ih' t).mpr (h _)⟩
        obtain ⟨t, rfl⟩ := hsurj m
        exact (ih' t).mp (h t)
  exact ⟨hmax, fun σ ↦ hgen (bfSize σ) σ rfl⟩

/-- Refutation of the inline slip at `L510` of `main.tex`: adding `Con(PA)` to `peanoWithEq` does
not validate `⊥`, since `peanoWithEq` itself already supports `Con(PA)` and `ℕ` models
`peanoWithEq`. -/
theorem not_valid_insert_conSentence_peanoWithEq_bot :
    ¬ Valid (insert peanoPresentation.conSentence peanoWithEq)
      (⊥ : Language.arithmetic.Sentence) := by
  intro hval
  have hbot : Valid peanoWithEq (⊥ : Language.arithmetic.Sentence) :=
    valid_iff.mpr fun B hB ↦ valid_iff.mp hval B fun ψ hψ ↦
      hψ.elim (· ▸ valid_iff.mp valid_conSentence_peano B hB) (hB ψ)
  obtain ⟨hmax, hsat⟩ := valuationBase_supports_iff_of_termSurj (L := Language.arithmetic) ℕ
    (fun m ↦ ⟨(m : Language.arithmetic.Term Empty), by simp⟩)
    ⟨⟨(0 + 1 : Language.arithmetic.Term (Empty ⊕ Fin 0)) =' 0, .equal _ _⟩, by
      simp [Sentence.Realize, Formula.Realize]⟩
  have hΓ : ∀ γ ∈ peanoWithEq,
      Supports (valuationBase fun A : ClosedAtom Language.arithmetic ↦ ℕ ⊨ A.1) γ := by
    rw [peanoWithEq_def]; rintro γ (hPA | hEq)
    · exact (hsat γ).mpr (Theory.realize_sentence_of_mem peanoTheory hPA)
    · exact (hsat γ).mpr
        ((models_equalityTheory (L := Language.arithmetic) ℕ).realize_of_mem γ hEq)
  exact (isBaseConsistent_iff.mp (isMaxiconsistent_iff.mp hmax).1) (valid_iff.mp hbot _ hΓ)

/-- **Main Separation Theorem for Peano Arithmetic**: `peanoPresentation.conSentence` is neither
provable nor refutable in `peanoTheory`, yet is semantically supported by `peanoWithEq`, while
`peanoWithEq` does not validate `⊥`. -/
theorem peano_unprovable_yet_valid_conSentence :
    ¬ FirstOrder.Arithmetic.peanoTheory.HilbertProves peanoPresentation.conSentence ∧
    ¬ FirstOrder.Arithmetic.peanoTheory.HilbertProves (∼peanoPresentation.conSentence) ∧
    Valid peanoWithEq peanoPresentation.conSentence ∧
    ¬ Valid peanoWithEq (⊥ : Language.arithmetic.Sentence) := by
  refine ⟨fun h ↦ not_models_peano_conSentence (Theory.hilbertProves_iff_models.mp h),
    fun h ↦ not_models_peano_not_conSentence (Theory.hilbertProves_iff_models.mp h),
    valid_conSentence_peano, fun hbot ↦ ?_⟩
  have hbot' : Valid (insert peanoPresentation.conSentence peanoWithEq)
      (⊥ : Language.arithmetic.Sentence) :=
    valid_iff.mpr fun B hB ↦ valid_iff.mp hbot B fun ψ hψ ↦ hB ψ (Set.mem_insert_of_mem _ hψ)
  exact not_valid_insert_conSentence_peanoWithEq_bot hbot'

/-- **General Separation Theorem**: for any consistent arithmetically presented extension `P` of
`peanoTheory`, `P.conSentence` is unprovable in `P.theory` yet supported by
`P.theory ∪ equalityTheory Language.arithmetic`. -/
theorem unprovable_yet_valid_conSentence_of_consistent_ext {P : ArithTheoryPresentation}
    (hsub : FirstOrder.Arithmetic.peanoTheory ⊆ P.theory)
    (hPA : FirstOrder.Arithmetic.peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula))
    (hcons : P.theory.IsSyntacticallyConsistent) :
    ¬ P.theory.HilbertProves P.conSentence ∧
    Valid (P.theory ∪ equalityTheory Language.arithmetic) P.conSentence :=
  ⟨fun h ↦ P.not_models_conSentence_of_consistent hsub hPA hcons
      (Theory.hilbertProves_iff_models.mp h),
    valid_conSentence_of_presentation (fun _ hτ ↦ .ax hτ)
      fun τ hτ ↦ (hilbertProves_theoryR_of_peanoTheory τ hτ).mono hsub⟩

end Papers.arxiv_2603_09900
