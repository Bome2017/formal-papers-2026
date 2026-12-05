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

public import Papers.arxiv_2603_09900.ReflectionConsistency

/-!
# Infinitary-Signature Contrast (`Language.arithmetic[[ℕ]]` and `peanoStar`)

Formalization of the infinitary-signature discussion at the end of Section 4 of
`arXiv:2603.09900v1`:
1. Expanding `Language.arithmetic` by countably many constants `ℕ` (`Language.arithmetic[[ℕ]]`)
   causes equational completeness to fail (`zeroConstBase` is consistent and supports
   `peanoWithEq` plus `c_i = 0`, yet `c_i = 0` is unprovable) and destroys semantic validity of
   `Con(PA)` (by completeness over `Language.arithmetic[[ℕ]]` together with Gödel's Second
   Incompleteness Theorem).
2. Enriching `peanoWithEq` with axioms `c_i = 0` (`peanoStar`) restores equational completeness
   and semantic support for `Con(PA)` while remaining conservative over `peanoTheory` (so `Con(PA)`
   remains unprovable in `peanoStar`, illustrating why the constant-reserve hypothesis fails once
   all constants are constrained by the theory).

## Source correspondence

- `main.tex` (`arXiv:2603.09900v1`):
  - Section 4 (`L820–832`):
    `zeroConstBase`, `counterexample_prop11_withConstants`,
    `peano_not_valid_conSentence_withConstants`, `peanoStar`,
    `peanoStar_equational_completeness`, `not_peanoStar_hilbertProves_conSentence`,
    `valid_peanoStar_conSentence`.
-/

public section

namespace Papers.arxiv_2603_09900

open FirstOrder FirstOrder.Language FirstOrder.Arithmetic
open FirstOrder.Language.BoundedFormula FirstOrder.Arithmetic.ArithTheoryPresentation

private lemma arity_el0_sc {α : Sort*} (f g : Fin 0 → α) : f = g :=
  funext fun i ↦ i.elim0

private lemma term_relabel_subst_sc {L : Language} {α β γ : Type*} (f : α → L.Term β)
    (g : β → γ) (t : L.Term α) : (t.subst f).relabel g = t.subst (Term.relabel g ∘ f) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => exact congrArg (Term.func _) (funext fun i ↦ ih i)

private lemma onTerm_relabel_sc {L₁ L₂ : Language} (g : L₁ →ᴸ L₂) {α β : Type*} (f : α → β)
    (t : L₁.Term α) : g.onTerm (t.relabel f) = (g.onTerm t).relabel f := by
  induction t with
  | var _ => rfl
  | func _ _ ih =>
    simp only [LHom.onTerm, Term.relabel]
    exact congrArg (Term.func _) (funext fun i ↦ ih i)

private lemma onTerm_subst_sc {L₁ L₂ : Language} (g : L₁ →ᴸ L₂) {α β : Type*} (f : α → L₁.Term β)
    (t : L₁.Term α) : g.onTerm (t.subst f) = (g.onTerm t).subst (fun a ↦ g.onTerm (f a)) := by
  induction t with
  | var _ => rfl
  | func _ _ ih =>
    simp only [LHom.onTerm, Term.subst]
    exact congrArg (Term.func _) (funext fun i ↦ ih i)

private lemma onBF_substBound_sc {L₁ L₂ : Language} (g : L₁ →ᴸ L₂) {n m : ℕ}
    (φ : L₁.BoundedFormula Empty n) (σ : Fin n → L₁.Term (Empty ⊕ Fin m)) :
    g.onBoundedFormula (φ.substBound σ) =
      (g.onBoundedFormula φ).substBound (fun i ↦ g.onTerm (σ i)) := by
  have hc {l p : ℕ} (τ : Fin l → L₁.Term (Empty ⊕ Fin p)) :
      (fun x ↦ g.onTerm (Sum.elim (Term.var ∘ Sum.inl) τ x)) =
        Sum.elim (Term.var ∘ Sum.inl) (fun i ↦ g.onTerm (τ i)) := by
    ext (e | _) <;> [exact e.elim; rfl]
  induction φ generalizing m with
  | falsum => rfl
  | imp _ _ i₁ i₂ => change _ ⟹ _ = _; rw [i₁, i₂]; rfl
  | equal _ _ => change _ =' _ = _; simp only [onTerm_subst_sc, hc]; rfl
  | rel _ _ =>
    change BoundedFormula.rel (g.onRelation _) (fun _ ↦ g.onTerm _) = _
    simp only [onTerm_subst_sc, hc]; rfl
  | all _ ih =>
    change ∀' _ = ∀' _; rw [ih]; congr 2
    exact funext (Fin.lastCases (by simp [LHom.onTerm])
      fun _ ↦ by simp [Fin.snoc_castSucc, onTerm_relabel_sc])

private lemma onSentence_substClosed {L₁ L₂ : Language} (g : L₁ →ᴸ L₂)
    (φ : L₁.BoundedFormula Empty 1) (t : L₁.Term Empty) :
    g.onSentence (substClosed φ t) = substClosed (g.onBoundedFormula φ) (g.onTerm t) := by
  rw [substClosed_def, substLast_def, substClosed_def, substLast_def]
  change g.onBoundedFormula (φ.substBound _) = (g.onBoundedFormula φ).substBound _
  rw [onBF_substBound_sc]; congr 1
  exact funext (Fin.lastCases (by
    rw [Fin.snoc_last, Fin.snoc_last, onTerm_relabel_sc]) fun i ↦ i.elim0)

private lemma natCast_relabel_inl_sc {k : ℕ} (n : ℕ) :
    ((n : Language.arithmetic.Term Empty).relabel (Sum.inl : Empty → Empty ⊕ Fin k)) = n := by
  induction n with
  | zero =>
    rw [natCast_zero, natCast_zero, zero_def, zero_def, Constants.term, Constants.term]
    exact congrArg (Term.func _) (arity_el0_sc _ _)
  | succ n ih =>
    rw [natCast_succ, natCast_succ, add_def, add_def, Functions.apply₂, Functions.apply₂]
    refine congrArg (Term.func _) (funext fun i ↦ ?_); fin_cases i
    · exact ih
    · rw [one_def, Constants.term]; exact congrArg (Term.func _) (arity_el0_sc _ _)

private def cSize {L : Language} : ∀ {k : ℕ}, L.BoundedFormula Empty k → ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 0
  | _, .imp φ ψ => cSize φ + cSize ψ + 1
  | _, .all φ => cSize φ + 1

private lemma cSize_substBound {L : Language} :
    ∀ {n m : ℕ} (φ : L.BoundedFormula Empty n) (σ : Fin n → L.Term (Empty ⊕ Fin m)),
      cSize (φ.substBound σ) = cSize φ
  | _, _, .falsum, _ | _, _, .equal _ _, _ | _, _, .rel _ _, _ => rfl
  | _, _, .imp φ ψ, σ => by
    change cSize (φ.substBound σ) + cSize (ψ.substBound σ) + 1 = _
    rw [cSize_substBound φ σ, cSize_substBound ψ σ]; rfl
  | _, _, .all φ, σ => by
    change cSize (φ.substBound _) + 1 = cSize φ + 1
    rw [cSize_substBound φ _]

@[instance_reducible]
private def constMapStructure {M : Type*} [Language.arithmetic.Structure M]
    (val : ℕ → M) : (Language.arithmetic[[ℕ]]).Structure M where
  funMap {n} f := match n, f with
    | _, .inl f => Structure.funMap f
    | 0, .inr i => fun _ ↦ val i
    | _ + 1, .inr f => f.elim
  RelMap {_} R := match R with
    | .inl R => Structure.RelMap R
    | .inr R => R.elim

private lemma expansion_on_constMap {M : Type*} [Language.arithmetic.Structure M]
    (val : ℕ → M) : @LHom.IsExpansionOn Language.arithmetic (Language.arithmetic[[ℕ]])
      (Language.arithmetic.lhomWithConstants ℕ) M inferInstance (constMapStructure val) := by
  let _ : (Language.arithmetic[[ℕ]]).Structure M := constMapStructure val
  exact { map_onFunction := fun _ _ ↦ rfl, map_onRelation := fun _ _ ↦ rfl }

/-- Consistent base in `Language.arithmetic[[ℕ]]` supporting all axioms of `peanoWithEq` together
with the equational rules `c_i = 0` (`\infer{c_i = 0}{}`). -/
def zeroConstBase : Base (Language.arithmetic[[ℕ]]) :=
  let _ : (Language.arithmetic[[ℕ]]).Structure ℕ := constMapStructure (fun _ ↦ 0)
  valuationBase fun A : ClosedAtom (Language.arithmetic[[ℕ]]) ↦ ℕ ⊨ A.1

private lemma zeroConstBase_isMaxiconsistent_and_supports_peanoWithEq :
    IsMaxiconsistent zeroConstBase ∧
      (∀ γ ∈ (Language.arithmetic.lhomWithConstants ℕ).onTheory peanoWithEq,
        Supports zeroConstBase γ) := by
  let _ : (Language.arithmetic[[ℕ]]).Structure ℕ := constMapStructure (fun _ ↦ 0)
  have _ : (Language.arithmetic.lhomWithConstants ℕ).IsExpansionOn ℕ :=
    expansion_on_constMap (fun _ ↦ 0)
  obtain ⟨hmax, hsat⟩ := valuationBase_supports_iff_of_termSurj (L := Language.arithmetic[[ℕ]]) ℕ
    (fun m ↦ ⟨((Language.arithmetic.lhomWithConstants ℕ).onTerm
        (m : Language.arithmetic.Term Empty)), by
      simp [LHom.realize_onTerm]⟩)
    ⟨⟨((Language.arithmetic.lhomWithConstants ℕ).onTerm
        (0 + 1 : Language.arithmetic.Term (Empty ⊕ Fin 0))) ='
        ((Language.arithmetic.lhomWithConstants ℕ).onTerm 0), .equal _ _⟩, by
      change ¬ ℕ ⊨ (Language.arithmetic.lhomWithConstants ℕ).onSentence
        ((0 + 1 : Language.arithmetic.Term (Empty ⊕ Fin 0)) =' 0)
      rw [LHom.realize_onSentence]
      simp [Sentence.Realize, Formula.Realize]⟩
  refine ⟨hmax, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  refine (hsat _).mpr ?_
  rw [LHom.realize_onSentence]
  rw [peanoWithEq_def] at hγ
  rcases hγ with hPA | hEq
  · exact Theory.realize_sentence_of_mem peanoTheory hPA
  · exact (models_equalityTheory (L := Language.arithmetic) ℕ).realize_of_mem γ hEq

/-- Failure of equational completeness in the infinitary signature `Language.arithmetic[[ℕ]]`:
`zeroConstBase` is consistent and supports `(lhomWithConstants ℕ).onTheory peanoWithEq` as well
as `c_i = 0`, yet `c_i = 0` is not provable from `peanoWithEq` in `Language.arithmetic[[ℕ]]`. -/
theorem counterexample_prop11_withConstants (i : ℕ) :
    IsBaseConsistent zeroConstBase ∧
    (∀ γ ∈ (Language.arithmetic.lhomWithConstants ℕ).onTheory peanoWithEq,
      Supports zeroConstBase γ) ∧
    Supports zeroConstBase (((Language.arithmetic.con i).term ='
      ((Language.arithmetic.lhomWithConstants ℕ).onTerm
        (0 : Language.arithmetic.Term (Empty ⊕ Fin 0))))) ∧
    ¬ ((Language.arithmetic.lhomWithConstants ℕ).onTheory peanoWithEq).HilbertProves
      (((Language.arithmetic.con i).term ='
        ((Language.arithmetic.lhomWithConstants ℕ).onTerm
          (0 : Language.arithmetic.Term (Empty ⊕ Fin 0))))) := by
  have hzm := zeroConstBase_isMaxiconsistent_and_supports_peanoWithEq
  refine ⟨(isMaxiconsistent_iff.mp hzm.1).1, hzm.2, ?_, fun hprv ↦ ?_⟩
  · rw [supports_equal_iff, zeroConstBase, baseDerives_valuationBase_iff]
    let _ : (Language.arithmetic[[ℕ]]).Structure ℕ := constMapStructure (fun _ ↦ 0)
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
      Language.con, Constants.term, LHom.onTerm, Arithmetic.zero_def, Term.realize_func]
    rfl
  · let _ : (Language.arithmetic[[ℕ]]).Structure ℕ := constMapStructure (fun _ ↦ 1)
    have _ : (Language.arithmetic.lhomWithConstants ℕ).IsExpansionOn ℕ :=
      expansion_on_constMap (fun _ ↦ 1)
    have _ : ℕ ⊨ (Language.arithmetic.lhomWithConstants ℕ).onTheory peanoWithEq := by
      rw [Theory.model_iff]; rintro _ ⟨γ, hγ, rfl⟩
      rw [LHom.realize_onSentence, peanoWithEq_def] at *; rcases hγ with hPA | hEq
      · exact Theory.realize_sentence_of_mem peanoTheory hPA
      · exact (models_equalityTheory (L := Language.arithmetic) ℕ).realize_of_mem γ hEq
    have hsat := (Theory.models_sentence_iff.mp (Theory.hilbertProves_iff_models.mp hprv)) ⟨ℕ⟩
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual, Language.con,
      Constants.term, LHom.onTerm, Arithmetic.zero_def, Term.realize_func] at hsat
    have hne : (1 : ℕ) = 0 := hsat
    omega

/-- Over `Language.arithmetic[[ℕ]]`, `peanoWithEq` does NOT validate `peanoPresentation.conSentence`
(completeness holds in `Language.arithmetic[[ℕ]]`, blocking semantic truth of `Con(PA)`). -/
theorem peano_not_valid_conSentence_withConstants :
    ¬ Valid ((Language.arithmetic.lhomWithConstants ℕ).onTheory peanoWithEq)
      ((Language.arithmetic.lhomWithConstants ℕ).onSentence peanoPresentation.conSentence) := by
  rw [valid_peanoWithEq_withConstants_iff_hilbertProves]
  exact fun h ↦ not_models_peano_conSentence (Theory.hilbertProves_iff_models.mp h)

/-- Enriched theory `peanoStar` (`PA*`) over `Language.arithmetic[[ℕ]]` adjoining `c_i = 0` for
every constant `i : ℕ`. -/
def peanoStar : (Language.arithmetic[[ℕ]]).Theory :=
  (Language.arithmetic.lhomWithConstants ℕ).onTheory peanoWithEq ∪
    { σ | ∃ i : ℕ, σ = ((Language.arithmetic.con i).term ='
      ((Language.arithmetic.lhomWithConstants ℕ).onTerm
        (0 : Language.arithmetic.Term (Empty ⊕ Fin 0)))) }

/-- Unfolding equation for `peanoStar`. -/
theorem peanoStar_def : peanoStar =
    (Language.arithmetic.lhomWithConstants ℕ).onTheory peanoWithEq ∪
      { σ | ∃ i : ℕ, σ = ((Language.arithmetic.con i).term ='
        ((Language.arithmetic.lhomWithConstants ℕ).onTerm
          (0 : Language.arithmetic.Term (Empty ⊕ Fin 0)))) } := by rfl

private lemma onTheory_peanoTheory_subset_peanoStar :
    (Language.arithmetic.lhomWithConstants ℕ).onTheory peanoTheory ⊆ peanoStar := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [peanoStar_def]
  exact Or.inl ⟨γ, by rw [peanoWithEq_def]; exact Or.inl hγ, rfl⟩

private lemma supports_equalityTheory_withConstants {B : Base (Language.arithmetic[[ℕ]])}
    (hEq : ∀ ε ∈ (Language.arithmetic.lhomWithConstants ℕ).onTheory
      (equalityTheory Language.arithmetic), Supports B ε) :
    ∀ ε ∈ equalityTheory (Language.arithmetic[[ℕ]]), Supports B ε := by
  have hscv_all {k} (ψ : (Language.arithmetic[[ℕ]]).BoundedFormula Empty (k + 1))
      (σ : Fin k → (Language.arithmetic[[ℕ]]).Term Empty) :
      Supports B (substClosedVec (∀' ψ) σ) ↔
        ∀ t, Supports B (substClosedVec ψ (Fin.snoc σ t)) := by
    rw [substClosedVec_def]; change Supports B (∀' _) ↔ _; rw [supports_all_iff]
    exact forall_congr' fun t ↦ by rw [← substClosedVec_all]; rfl
  have hall_scv {k} (ψ : (Language.arithmetic[[ℕ]]).BoundedFormula Empty k) :
      Supports B ψ.alls ↔
        ∀ σ : Fin k → (Language.arithmetic[[ℕ]]).Term Empty, Supports B (substClosedVec ψ σ) := by
    induction k with
    | zero =>
      refine ⟨fun h _ ↦ ?_, fun h ↦ ?_⟩
      · change Supports B ψ at h; rwa [substClosedVec_zero]
      · have h0 := h finZeroElim; rw [substClosedVec_zero] at h0; exact h0
    | succ k ih =>
      rw [BoundedFormula.alls, ih (∀' ψ)]
      refine ⟨fun h σ ↦ ?_, fun h σ ↦ (hscv_all ψ σ).mpr fun t ↦ h (Fin.snoc σ t)⟩
      have h' := (hscv_all ψ (fun i ↦ σ i.castSucc)).mp (h (fun i ↦ σ i.castSucc)) (σ (Fin.last k))
      convert h' using 2; exact funext (Fin.lastCases (by simp) fun _ ↦ by simp)
  have hmem {k} {ψ : Language.arithmetic.BoundedFormula Empty k} (h : IsEqualityAxiom ψ) :
      Supports B ((Language.arithmetic.lhomWithConstants ℕ).onSentence ψ.alls) :=
    hEq _ ⟨ψ.alls, by rw [equalityTheory_def]; exact ⟨k, ψ, h, rfl⟩, rfl⟩
  have onSentence_alls : ∀ {k} (φ : Language.arithmetic.BoundedFormula Empty k),
      (Language.arithmetic.lhomWithConstants ℕ).onSentence φ.alls =
        ((Language.arithmetic.lhomWithConstants ℕ).onBoundedFormula φ).alls := by
    intro k φ
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [BoundedFormula.alls, ih (∀' φ), BoundedFormula.alls]; rfl
  have hmem_scv {k} {φ : Language.arithmetic.BoundedFormula Empty k} (h : IsEqualityAxiom φ)
      (τ : Fin k → (Language.arithmetic[[ℕ]]).Term Empty) :
      Supports B
        (substClosedVec ((Language.arithmetic.lhomWithConstants ℕ).onBoundedFormula φ) τ) :=
    (hall_scv _).mp (by rw [← onSentence_alls]; exact hmem h) τ
  have hrefl (t : (Language.arithmetic[[ℕ]]).Term Empty) :
      Supports B (t.relabel Sum.inl =' t.relabel Sum.inl) := by
    have h0 := supports_all_iff.mp
      (hmem (.eqRefl (&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)))) t
    rw [substClosed_def, substLast_def] at h0
    convert h0 using 2
    simp only [LHom.onBoundedFormula, Term.bdEqual, substBound,
      Function.comp_apply, LHom.onTerm, Term.subst, Sum.elim_inr]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  have hrefl0 (f : (Language.arithmetic[[ℕ]]).Functions 0)
      (u₁ u₂ : Fin 0 → (Language.arithmetic[[ℕ]]).Term (Empty ⊕ Fin 0)) :
      Supports B (Term.func f u₁ =' Term.func f u₂) := by
    convert hrefl (Term.func f default) using 2 <;>
      exact congrArg (Term.func f) (arity_el0_sc _ _)
  rw [equalityTheory_def]; rintro _ ⟨k, ψ, heq, rfl⟩; rw [hall_scv]; intro σ
  have hsub_t (t : (Language.arithmetic[[ℕ]]).Term (Empty ⊕ Fin k)) :
      (t.subst (Sum.elim (Term.var ∘ Sum.inl)
        (fun i ↦ (σ i).relabel (Sum.inl : Empty → Empty ⊕ Fin 0)))) =
        ((t.subst (Sum.elim Empty.elim σ)).relabel (Sum.inl : Empty → Empty ⊕ Fin 0)) := by
    rw [term_relabel_subst_sc]; congr 1; ext (e | i); · exact e.elim
    · rfl
  cases heq with
  | eqRefl t =>
    rw [substClosedVec_def]
    change Supports B (_ =' _); rw [hsub_t]; exact hrefl _
  | eqSymm t₁ t₂ =>
    rw [substClosedVec_def]
    change Supports B ((_ =' _) ⟹ (_ =' _)); rw [hsub_t, hsub_t]
    let s₁ := t₁.subst (Sum.elim Empty.elim σ)
    let s₂ := t₂.subst (Sum.elim Empty.elim σ)
    have h0 := hmem_scv (.eqSymm (&0 : Language.arithmetic.Term _) &1) ![s₁, s₂]
    convert h0 using 2
    simp [s₁, s₂, substClosedVec_def, LHom.onBoundedFormula, Term.bdEqual, substBound,
      Term.subst, LHom.onTerm]
  | eqTrans t₁ t₂ t₃ =>
    rw [substClosedVec_def]
    change Supports B ((_ =' _) ⟹ (_ =' _) ⟹ (_ =' _)); rw [hsub_t, hsub_t, hsub_t]
    let s₁ := t₁.subst (Sum.elim Empty.elim σ)
    let s₂ := t₂.subst (Sum.elim Empty.elim σ)
    let s₃ := t₃.subst (Sum.elim Empty.elim σ)
    have h0 := hmem_scv (.eqTrans (&0 : Language.arithmetic.Term _) &1 &2) ![s₁, s₂, s₃]
    convert h0 using 2
    simp [s₁, s₂, s₃, substClosedVec_def, LHom.onBoundedFormula, Term.bdEqual, substBound,
      Term.subst, LHom.onTerm]
  | @eqFunc n f ts₁ ts₂ =>
    rcases f with f | c
    · cases f with
      | inl f =>
        have hbin (g : semiringFunc 2)
            (us₁ us₂ : Fin 2 → (Language.arithmetic[[ℕ]]).Term (Empty ⊕ Fin k)) :
            Supports B (substClosedVec (impOfFin (fun i ↦ us₁ i =' us₂ i)
              (Term.func (L := Language.arithmetic[[ℕ]]) (.inl (.inl g)) us₁ ='
                Term.func (L := Language.arithmetic[[ℕ]]) (.inl (.inl g)) us₂)) σ) := by
          let a₀ := (us₁ 0).subst (Sum.elim Empty.elim σ)
          let a₁ := (us₁ 1).subst (Sum.elim Empty.elim σ)
          let b₀ := (us₂ 0).subst (Sum.elim Empty.elim σ)
          let b₁ := (us₂ 1).subst (Sum.elim Empty.elim σ)
          have h0 := hmem_scv (.eqFunc (Sum.inl g : Language.arithmetic.Functions 2)
            (![&0, &1] : Fin 2 → Language.arithmetic.Term _) (![&2, &3])) ![a₀, a₁, b₀, b₁]
          rw [substClosedVec_def, impOfFin_succ, impOfFin_succ, impOfFin_zero] at h0 ⊢
          refine (congr_arg (Supports B) ?_).mp h0
          change (((_ =' _) ⟹ (_ =' _) ⟹
              (Term.func (L := Language.arithmetic[[ℕ]]) (.inl (.inl g)) _ ='
                Term.func (L := Language.arithmetic[[ℕ]]) (.inl (.inl g)) _)) :
                (Language.arithmetic[[ℕ]]).Sentence) =
            ((_ =' _) ⟹ (_ =' _) ⟹
              (Term.func (L := Language.arithmetic[[ℕ]]) (.inl (.inl g)) _ ='
                Term.func (L := Language.arithmetic[[ℕ]]) (.inl (.inl g)) _))
          refine congr_arg₂ (· ⟹ ·) (congr_arg₂ (· =' ·) ?_ ?_)
            (congr_arg₂ (· ⟹ ·) (congr_arg₂ (· =' ·) ?_ ?_)
              (congr_arg₂ (· =' ·) (congrArg _ ?_) (congrArg _ ?_)))
          · exact (hsub_t _).symm
          · exact (hsub_t _).symm
          · exact (hsub_t _).symm
          · exact (hsub_t _).symm
          · funext i; fin_cases i <;> exact (hsub_t _).symm
          · funext i; fin_cases i <;> exact (hsub_t _).symm
        cases f with
        | zero | one =>
          rw [substClosedVec_def, impOfFin_zero]
          exact hrefl0 _ _ _
        | add => exact hbin .add ts₁ ts₂
        | mul => exact hbin .mul ts₁ ts₂
      | inr f => exact f.elim
    · cases n with
      | succ _ => exact c.elim
      | zero =>
        rw [substClosedVec_def, impOfFin_zero]
        exact hrefl0 _ _ _
  | @eqRel n R ts₁ ts₂ =>
    rcases R with R | c
    · rcases R with R | R; · exact R.elim
      · cases R
        let a₀ := (ts₁ 0).subst (Sum.elim Empty.elim σ)
        let a₁ := (ts₁ 1).subst (Sum.elim Empty.elim σ)
        let b₀ := (ts₂ 0).subst (Sum.elim Empty.elim σ)
        let b₁ := (ts₂ 1).subst (Sum.elim Empty.elim σ)
        have h0 := hmem_scv (.eqRel (Sum.inr .le : Language.arithmetic.Relations 2)
          (![&0, &1] : Fin 2 → Language.arithmetic.Term _) (![&2, &3])) ![a₀, a₁, b₀, b₁]
        rw [substClosedVec_def, impOfFin_succ, impOfFin_succ, impOfFin_zero] at h0 ⊢
        refine (congr_arg (Supports B) ?_).mp h0
        change (((_ =' _) ⟹ (_ =' _) ⟹
            (BoundedFormula.rel (L := Language.arithmetic[[ℕ]]) (.inl (.inr .le)) _ ⟹
              BoundedFormula.rel (L := Language.arithmetic[[ℕ]]) (.inl (.inr .le)) _)) :
              (Language.arithmetic[[ℕ]]).Sentence) =
          ((_ =' _) ⟹ (_ =' _) ⟹
            (BoundedFormula.rel (L := Language.arithmetic[[ℕ]]) (.inl (.inr .le)) _ ⟹
              BoundedFormula.rel (L := Language.arithmetic[[ℕ]]) (.inl (.inr .le)) _))
        refine congr_arg₂ (· ⟹ ·) (congr_arg₂ (· =' ·) ?_ ?_)
          (congr_arg₂ (· ⟹ ·) (congr_arg₂ (· =' ·) ?_ ?_)
            (congr_arg₂ (· ⟹ ·) (congrArg _ ?_) (congrArg _ ?_)))
        · exact (hsub_t _).symm
        · exact (hsub_t _).symm
        · exact (hsub_t _).symm
        · exact (hsub_t _).symm
        · funext i; fin_cases i <;> exact (hsub_t _).symm
        · funext i; fin_cases i <;> exact (hsub_t _).symm
    · exact c.elim

private noncomputable def collapseLHom : (Language.arithmetic[[ℕ]]) →ᴸ Language.arithmetic where
  onFunction {n} f := match n, f with
    | _, .inl f => f | 0, .inr _ => Arithmetic.zeroFunc | _ + 1, .inr f => f.elim
  onRelation {_} R := match R with | .inl R => R | .inr R => R.elim

private lemma peanoStar_closedTerm_eq_numeral
    (t : (Language.arithmetic[[ℕ]]).Term (Empty ⊕ Fin 0)) :
    peanoStar.HilbertProves (t =' (Language.arithmetic.lhomWithConstants ℕ).onTerm
      ((((collapseLHom.onTerm t).relabel (Sum.elim id Fin.elim0)).realize Empty.elim : ℕ) :
        Language.arithmetic.Term (Empty ⊕ Fin 0))) := by
  have h1 : peanoStar.HilbertProves
      (t =' (Language.arithmetic.lhomWithConstants ℕ).onTerm (collapseLHom.onTerm t)) := by
    induction t with
    | var x => cases x with | inl e => exact e.elim | inr i => exact i.elim0
    | @func n f ts ih =>
      rcases f with f | i
      · refine Theory.hilbertProves_iff_models.mpr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
        have hsub : ∀ i, M ⊨ (ts i ='
            (Language.arithmetic.lhomWithConstants ℕ).onTerm (collapseLHom.onTerm (ts i))) :=
          fun i ↦ (ih i).models.realize_sentence M
        simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
          Term.realize_func, LHom.onTerm] at hsub ⊢
        have hf : (Sum.inl f : (Language.arithmetic[[ℕ]]).Functions n) =
            (Language.arithmetic.lhomWithConstants ℕ).onFunction
              (collapseLHom.onFunction (.inl f)) := rfl
        rw [hf]; exact congrArg _ (funext hsub)
      · cases n with
        | succ _ => exact i.elim
        | zero =>
          change ℕ at i
          rw [peanoStar_def]
          have hax : ((Language.arithmetic.lhomWithConstants ℕ).onTheory peanoWithEq ∪
              { σ | ∃ i : ℕ, σ = ((Language.arithmetic.con i).term ='
                ((Language.arithmetic.lhomWithConstants ℕ).onTerm
                  (0 : Language.arithmetic.Term (Empty ⊕ Fin 0)))) }).HilbertProves
              ((Language.arithmetic.con i).term ='
                ((Language.arithmetic.lhomWithConstants ℕ).onTerm
                  (0 : Language.arithmetic.Term (Empty ⊕ Fin 0)))) :=
            .ax (Or.inr ⟨i, rfl⟩)
          convert hax using 2
          · exact congrArg (Term.func (L := Language.arithmetic[[ℕ]]) (l := 0) (Sum.inr i))
              (arity_el0_sc _ _)
          · simp only [LHom.onTerm, lhomWithConstants_onFunction]
            exact congrArg (Term.func (L := Language.arithmetic[[ℕ]]) (Sum.inl Arithmetic.zeroFunc))
              (arity_el0_sc _ _)
  have h2 := Theory.HilbertProves.onLHom (Language.arithmetic.lhomWithConstants ℕ)
    (closedTerm_eq_numeral_of_theoryR hilbertProves_theoryR_of_peanoTheory
      ((collapseLHom.onTerm t).relabel (Sum.elim id Fin.elim0)))
  have h2' : peanoStar.HilbertProves ((Language.arithmetic.lhomWithConstants ℕ).onSentence
      (((collapseLHom.onTerm t).relabel (Sum.elim id Fin.elim0)).relabel Sum.inl ='
        ((((collapseLHom.onTerm t).relabel (Sum.elim id Fin.elim0)).realize Empty.elim : ℕ) :
          Language.arithmetic.Term (Empty ⊕ Fin 0)))) :=
    h2.mono onTheory_peanoTheory_subset_peanoStar
  have hre : ((collapseLHom.onTerm t).relabel (Sum.elim id Fin.elim0)).relabel Sum.inl =
      collapseLHom.onTerm t := by
    rw [Term.relabel_relabel]; refine (congrArg (fun f ↦ Term.relabel f _) ?_).trans
      (Term.relabel_id _)
    ext (e | i); · rfl
    · exact i.elim0
  rw [hre] at h2'
  exact .mp (.mp (.logicAx (.eqTrans _ _ _)) h1) h2'

/-- `peanoStar` recovers equational completeness for closed equations in
`Language.arithmetic[[ℕ]]`. -/
theorem peanoStar_equational_completeness {B : Base (Language.arithmetic[[ℕ]])}
    (hBcons : IsBaseConsistent B) (hBstar : ∀ γ ∈ peanoStar, Supports B γ)
    {t₁ t₂ : (Language.arithmetic[[ℕ]]).Term (Empty ⊕ Fin 0)}
    (hBt : Supports B (t₁ =' t₂)) : peanoStar.HilbertProves (t₁ =' t₂) := by
  have _ : Nonempty ((Language.arithmetic[[ℕ]]).Term Empty) :=
    ⟨(Language.arithmetic.con 0).term⟩
  have hEqB : ∀ ε ∈ equalityTheory (Language.arithmetic[[ℕ]]), Supports B ε :=
    supports_equalityTheory_withConstants fun _ ⟨γ, hγ, h⟩ ↦
      hBstar _ (Or.inl ⟨γ, by rw [peanoWithEq_def]; exact Or.inr hγ, h⟩)
  let n₁ : ℕ := ((collapseLHom.onTerm t₁).relabel (Sum.elim id Fin.elim0)).realize Empty.elim
  let n₂ : ℕ := ((collapseLHom.onTerm t₂).relabel (Sum.elim id Fin.elim0)).realize Empty.elim
  have ht₁ := peanoStar_closedTerm_eq_numeral t₁
  have ht₂ := peanoStar_closedTerm_eq_numeral t₂
  let u₁ : (Language.arithmetic[[ℕ]]).Term (Empty ⊕ Fin 0) :=
    (Language.arithmetic.lhomWithConstants ℕ).onTerm
      (n₁ : Language.arithmetic.Term (Empty ⊕ Fin 0))
  let u₂ : (Language.arithmetic[[ℕ]]).Term (Empty ⊕ Fin 0) :=
    (Language.arithmetic.lhomWithConstants ℕ).onTerm
      (n₂ : Language.arithmetic.Term (Empty ⊕ Fin 0))
  have hBn : Supports B ((Language.arithmetic.lhomWithConstants ℕ).onSentence
      ((n₁ : Language.arithmetic.Term (Empty ⊕ Fin 0)) =' n₂)) := by
    have h1 : Supports B (t₁ =' u₁) := local_soundness_hilbertProves hEqB hBstar ht₁
    have h2 : Supports B (t₂ =' u₂) := local_soundness_hilbertProves hEqB hBstar ht₂
    have hsy : Supports B ((t₁ =' u₁) ⟹ (u₁ =' t₁)) :=
      local_soundness_hilbertProves hEqB (fun _ h ↦ False.elim h)
        (.logicAx (.eqSymm t₁ u₁) : (∅ : (Language.arithmetic[[ℕ]]).Theory).HilbertProves _)
    have htr₁ : Supports B ((u₁ =' t₁) ⟹ (t₁ =' t₂) ⟹ (u₁ =' t₂)) :=
      local_soundness_hilbertProves hEqB (fun _ h ↦ False.elim h)
        (.logicAx (.eqTrans u₁ t₁ t₂) : (∅ : (Language.arithmetic[[ℕ]]).Theory).HilbertProves _)
    have htr₂ : Supports B ((u₁ =' t₂) ⟹ (t₂ =' u₂) ⟹ (u₁ =' u₂)) :=
      local_soundness_hilbertProves hEqB (fun _ h ↦ False.elim h)
        (.logicAx (.eqTrans u₁ t₂ u₂) : (∅ : (Language.arithmetic[[ℕ]]).Theory).HilbertProves _)
    exact (htr₂.mp ((htr₁.mp (hsy.mp h1)).mp hBt)).mp h2
  have hn_eq : n₁ = n₂ := by
    by_contra hne
    have hPA := (hilbertProves_isOrderDelta0_of_nat_of_theoryR hilbertProves_theoryR_of_peanoTheory
      (BoundedFormula.IsAtomic.equal (n₁ : Language.arithmetic.Term (Empty ⊕ Fin 0))
        n₂).isOrderDelta0).2 fun hsat ↦ hne <| by
      simpa [Sentence.Realize, Formula.Realize, realize_natCast] using hsat
    have hbot := local_soundness_hilbertProves hEqB hBstar
      ((Theory.HilbertProves.onLHom (Language.arithmetic.lhomWithConstants ℕ) hPA).mono
        onTheory_peanoTheory_subset_peanoStar)
    exact (isBaseConsistent_iff.mp hBcons) (hbot.mp hBn)
  change peanoStar.HilbertProves (t₂ =' u₂) at ht₂
  have ht₂' : peanoStar.HilbertProves (t₂ =' u₁) := by simpa [u₁, u₂, ← hn_eq] using ht₂
  exact .mp (.mp (.logicAx (.eqTrans t₁ u₁ t₂)) ht₁) (.mp (.logicAx (.eqSymm t₂ u₁)) ht₂')

/-- `peanoStar` does NOT prove `Con(PA)` in `Language.arithmetic[[ℕ]]` (conservativity). -/
theorem not_peanoStar_hilbertProves_conSentence :
    ¬ peanoStar.HilbertProves
      ((Language.arithmetic.lhomWithConstants ℕ).onSentence peanoPresentation.conSentence) := by
  intro hprv
  obtain ⟨M⟩ := isSatisfiable_insert_not_conSentence_peanoTheory
  have hPA : ↑M ⊨ peanoTheory := (Theory.model_iff _).mpr fun τ hτ ↦
    Theory.realize_sentence_of_mem (insert (∼peanoPresentation.conSentence) peanoTheory)
      (Set.mem_insert_of_mem _ hτ)
  let _ : (Language.arithmetic[[ℕ]]).Structure ↑M :=
    constMapStructure (fun _ ↦ Structure.funMap Arithmetic.zeroFunc ![])
  have _ : (Language.arithmetic.lhomWithConstants ℕ).IsExpansionOn ↑M :=
    expansion_on_constMap (fun _ ↦ Structure.funMap Arithmetic.zeroFunc ![])
  have _ : ↑M ⊨ peanoStar := by
    rw [peanoStar_def, Theory.model_iff]; rintro _ (⟨γ, hγ, rfl⟩ | ⟨i, rfl⟩)
    · rw [LHom.realize_onSentence, peanoWithEq_def] at *; rcases hγ with hτ | hEq
      · exact Theory.realize_sentence_of_mem peanoTheory hτ
      · exact (models_equalityTheory (L := Language.arithmetic) ↑M).realize_of_mem γ hEq
    · simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual, Language.con,
        Constants.term, LHom.onTerm, Arithmetic.zero_def, Term.realize_func]
      exact congrArg (Structure.funMap Arithmetic.zeroFunc) (arity_el0_sc _ _)
  have hcon := (Theory.models_sentence_iff.mp (Theory.hilbertProves_iff_models.mp hprv)) ⟨↑M⟩
  rw [LHom.realize_onSentence] at hcon
  have hncon := Theory.realize_sentence_of_mem (insert (∼peanoPresentation.conSentence) peanoTheory)
    (Set.mem_insert _ _) (M := ↑M)
  exact hncon hcon

private lemma supports_substClosed_congr_sc {L : Language} {B : Base L}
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

/-- `peanoStar` validates `Con(PA)` in `Language.arithmetic[[ℕ]]` (so completeness fails for
`peanoStar` in `Language.arithmetic[[ℕ]]` despite the countable reserve of constants). -/
theorem valid_peanoStar_conSentence :
    Valid peanoStar
      ((Language.arithmetic.lhomWithConstants ℕ).onSentence peanoPresentation.conSentence) := by
  rw [valid_iff]; intro B hB; by_contra hnot
  obtain ⟨BStar, hBBStar, hBmax, hnStar⟩ := exists_isMaxiconsistent_superset_not_supports hnot
  have hBstar : ∀ γ ∈ peanoStar, Supports BStar γ := fun γ hγ ↦ (hB γ hγ).mono hBBStar
  have hEqB : ∀ ε ∈ equalityTheory (Language.arithmetic[[ℕ]]), Supports BStar ε :=
    supports_equalityTheory_withConstants fun _ ⟨γ, hγ, h⟩ ↦
      hBstar _ (Or.inl ⟨γ, by rw [peanoWithEq_def]; exact Or.inr hγ, h⟩)
  let _ : Nonempty ((Language.arithmetic[[ℕ]]).Term Empty) :=
    ⟨(Language.arithmetic.con 0).term⟩
  let B0 : Base Language.arithmetic :=
    valuationBase fun A : ClosedAtom Language.arithmetic ↦
      Supports BStar ((Language.arithmetic.lhomWithConstants ℕ).onSentence A.1)
  have hB0max : IsMaxiconsistent B0 := by
    refine isMaxiconsistent_valuationBase
      ⟨⟨((0 + 1 : Language.arithmetic.Term (Empty ⊕ Fin 0)) =' 0), .equal _ _⟩, fun hs ↦ ?_⟩
    have h10 : peanoTheory.HilbertProves
        (∼(((0 + 1 : Language.arithmetic.Term (Empty ⊕ Fin 0)) =' 0))) := by
      refine Theory.hilbertProves_iff_models.mpr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
      have h0 := (hilbertProves_theoryR_of_peanoTheory _ (by
        rw [theoryR_def]; exact Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inr
          ⟨1, 0, by decide, rfl⟩))))).models.realize_sentence M
      simpa [Sentence.Realize, Formula.Realize, realize_not, realize_bdEqual,
        realize_natCast, Nat.cast_zero, Nat.cast_one] using h0
    have hbot := local_soundness_hilbertProves hEqB hBstar
      ((Theory.HilbertProves.onLHom (Language.arithmetic.lhomWithConstants ℕ) h10).mono
        onTheory_peanoTheory_subset_peanoStar)
    exact (isBaseConsistent_iff.mp (isMaxiconsistent_iff.mp hBmax).1) (hbot.mp hs)
  have hequiv : ∀ n : ℕ, ∀ σ : Language.arithmetic.Sentence, cSize σ = n →
      (Supports B0 σ ↔
        Supports BStar ((Language.arithmetic.lhomWithConstants ℕ).onSentence σ)) := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro σ hn; cases σ with
      | falsum => exact ⟨fun h ↦ False.elim ((isBaseConsistent_iff.mp
          (isMaxiconsistent_iff.mp hB0max).1) h),
          fun h ↦ False.elim ((isBaseConsistent_iff.mp (isMaxiconsistent_iff.mp hBmax).1) h)⟩
      | equal t₁ t₂ =>
        change Supports B0 (t₁ =' t₂) ↔ _
        rw [supports_equal_iff, baseDerives_valuationBase_iff]; rfl
      | rel R ts => rw [supports_rel_iff, baseDerives_valuationBase_iff]
      | imp σ₁ σ₂ =>
        change Supports B0 (σ₁ ⟹ σ₂) ↔
          Supports BStar ((Language.arithmetic.lhomWithConstants ℕ).onSentence σ₁ ⟹
            (Language.arithmetic.lhomWithConstants ℕ).onSentence σ₂)
        rw [hB0max.supports_imp_iff_imp, hBmax.supports_imp_iff_imp,
          ih _ (by rw [← hn]; simp only [cSize]; omega) σ₁ rfl,
          ih _ (by rw [← hn]; simp only [cSize]; omega) σ₂ rfl]
      | all σ₀ =>
        change Supports B0 (∀' σ₀) ↔ Supports BStar (∀' _)
        rw [supports_all_iff, supports_all_iff]; constructor
        · intro hall t
          have heq_t := local_soundness_hilbertProves hEqB hBstar
            (peanoStar_closedTerm_eq_numeral (t.relabel Sum.inl))
          let m : ℕ := ((collapseLHom.onTerm (t.relabel Sum.inl)).relabel
            (Sum.elim id Fin.elim0)).realize Empty.elim
          let t' : Language.arithmetic.Term Empty := m
          have hsub : Supports B0 (substClosed σ₀ t') := hall t'
          have hsub' := (ih _ (by
            rw [← hn, substClosed_def, substLast_def, cSize_substBound]
            simp only [cSize]; omega) (substClosed σ₀ t') rfl).mp hsub
          rw [onSentence_substClosed] at hsub'
          let u : (Language.arithmetic[[ℕ]]).Term (Empty ⊕ Fin 0) :=
            ((Language.arithmetic.lhomWithConstants ℕ).onTerm t').relabel Sum.inl
          have hsym : Supports BStar (u =' t.relabel Sum.inl) := by
            have he := local_soundness_hilbertProves hEqB (fun _ h ↦ False.elim h)
              (.logicAx (.eqSymm (t.relabel Sum.inl) u) :
                (∅ : (Language.arithmetic[[ℕ]]).Theory).HilbertProves _)
            refine he.mp ?_
            convert heq_t using 2
            dsimp only [u, t', m]
            rw [← onTerm_relabel_sc, natCast_relabel_inl_sc, onTerm_relabel_sc collapseLHom]
          exact supports_substClosed_congr_sc hEqB _ hsym hsub'
        · intro hall t
          have ih' := (ih _ (by
            rw [← hn, substClosed_def, substLast_def, cSize_substBound]
            simp only [cSize]; omega) (substClosed σ₀ t) rfl).mpr
          rw [onSentence_substClosed] at ih'
          exact ih' (hall _)
  have hB0pw : ∀ γ ∈ peanoWithEq, Supports B0 γ := fun γ hγ ↦
    (hequiv _ _ rfl).mpr (hBstar _ (Or.inl ⟨γ, hγ, rfl⟩))
  exact hnStar ((hequiv _ _ rfl).mp (valid_iff.mp valid_conSentence_peano B0 hB0pw))

end Papers.arxiv_2603_09900
