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

public import PaperLib.ModelTheory.Arithmetic.Provability
public import PaperLib.ModelTheory.Arithmetic.SyntaxDecoding
public import PaperLib.ModelTheory.SequentialTheory.TheoryR

/-!
# Arithmetized Proof Coding, Sufficiently Strong Theories, and Prefix Closure

Arithmetical background and proof-coding infrastructure of `arXiv:2603.09900v1`:
`robinsonQPresentation`, `IsSufficientlyStrong`, closed-term numeral evaluation over `theoryR`,
and the Section 3 coding conditions (`Comp`, `Seq`, `Rule`, `Len`, `Pref`).

## Source correspondence
- `main.tex` (`arXiv:2603.09900v1`):
  - Section 3 (`L301–438`, `\label{sec:theories}`): `robinsonQPresentation`,
    `comp_encodeBoundedFormula_iff`, `comp_encodeSentence_iff`, `seqFormula`, `eltFormula`,
    `mpEntryFormula`, `genEntryFormula`, `lineSec3Formula`, `prfAritySec3Formula`,
    `prfSec3Formula`, `provSec3Formula`, `conSec3Sentence`, `seq_elt_unique_numeral`,
    `seq_elt_exists_numeral`, `rule_step_decode_nat`, `rule_mpEntryFormula_nat`,
    `rule_genEntryFormula_nat`, `prefCode`, `len_seqFormula_prefCode`,
    `pref_prfAritySec3Formula_nat`, `pref_hilbertProves_prfAritySec3Formula`,
    `pref_hilbertProves_prfFormula_imp`, `pref_hilbertProves_prfSec3Formula_imp`.
  - Section 4 (`L545–562`): `IsSufficientlyStrong`, `closedTerm_eq_numeral_of_theoryR`,
    `isSufficientlyStrong_robinsonQ`, `isSufficientlyStrong_peanoTheory`,
    `isSufficientlyStrong_of_robinsonQ_subset`.
-/
public section
namespace Papers.arxiv_2603_09900
open FirstOrder FirstOrder.Language FirstOrder.Arithmetic
open FirstOrder.Language.BoundedFormula FirstOrder.Arithmetic.ArithTheoryPresentation

private lemma sentence_realize_iff (M : Type*) [Language.arithmetic.Structure M]
    (σ : Language.arithmetic.Sentence) (xs : Fin 0 → M) :
    (M ⊨ σ) ↔ BoundedFormula.Realize σ Empty.elim xs := by
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) xs]
private lemma nat_models_subst2 (φ : Language.arithmetic.BoundedFormula Empty 2) (a b : ℕ) :
    (ℕ ⊨ φ.substBound ![(a : Language.arithmetic.Term (Empty ⊕ Fin 0)), b]) ↔
      φ.Realize Empty.elim ![a, b] := by
  rw [sentence_realize_iff ℕ _ finZeroElim, realize_subst2_M]
  simp only [realize_natCast, Nat.cast_id]
private lemma nat_models_subst3 (φ : Language.arithmetic.BoundedFormula Empty 3) (a b c : ℕ) :
    (ℕ ⊨ φ.substBound ![(a : Language.arithmetic.Term (Empty ⊕ Fin 0)), b, c]) ↔
      φ.Realize Empty.elim ![a, b, c] := by
  rw [sentence_realize_iff ℕ _ finZeroElim, realize_subst3_M]
  simp only [realize_natCast, Nat.cast_id]
private lemma evalNumeral_vec3 {M : Type*} [Language.arithmetic.Structure M] (a b c : ℕ) :
    (fun i : Fin 3 ↦ evalNumeral M (![a, b, c] i)) =
      ![evalNumeral M a, evalNumeral M b, evalNumeral M c] := by ext i; fin_cases i <;> rfl

/-! ### 1. Canonical Presentation of Robinson's `Q` -/
/-- Explicit list of the 8 axiom sentences of Robinson's arithmetic `robinsonQ`. -/
def robinsonQList : List Language.arithmetic.Sentence :=
  [∀' ∼((&0 + 1) =' 0), ∀' ∀' (((&0 + 1) =' (&1 + 1)) ⟹ (&0 =' &1)),
   ∀' ((&0 =' 0) ⊔ ∃' (&0 =' (&1 + 1))), ∀' ((&0 + 0) =' &0),
   ∀' ∀' ((&0 + (&1 + 1)) =' ((&0 + &1) + 1)), ∀' ((&0 * 0) =' 0),
   ∀' ∀' ((&0 * (&1 + 1)) =' ((&0 * &1) + &0)),
   ∀' ∀' (Term.le (L := Language.arithmetic) (&0) (&1) ⇔ ∃' ((&2 + &0) =' &1))]
/-- Definitional equation unfolding `robinsonQList`. -/
theorem robinsonQList_def : robinsonQList =
    [∀' ∼((&0 + 1) =' 0), ∀' ∀' (((&0 + 1) =' (&1 + 1)) ⟹ (&0 =' &1)),
     ∀' ((&0 =' 0) ⊔ ∃' (&0 =' (&1 + 1))), ∀' ((&0 + 0) =' &0),
     ∀' ∀' ((&0 + (&1 + 1)) =' ((&0 + &1) + 1)), ∀' ((&0 * 0) =' 0),
     ∀' ∀' ((&0 * (&1 + 1)) =' ((&0 * &1) + &0)),
     ∀' ∀' (Term.le (L := Language.arithmetic) (&0) (&1) ⇔ ∃' ((&2 + &0) =' &1))] := by rfl
/-- Membership in `robinsonQList` coincides with membership in `robinsonQ`. -/
@[simp, grind =] theorem mem_robinsonQList_iff {σ : Language.arithmetic.Sentence} :
    σ ∈ robinsonQList ↔ σ ∈ robinsonQ := by
  rw [robinsonQList_def, robinsonQ_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
/-- Ordered $\Delta_0$ unary axiom recognizer (`&0 = c`) for `robinsonQ`. -/
def robinsonQAxiomFormula : Language.arithmetic.BoundedFormula Empty 1 :=
  listSup (robinsonQList.map fun σ ↦
    (&0 =' (encodeSentence σ : Language.arithmetic.Term (Empty ⊕ Fin 1))))
/-- Definitional equation unfolding `robinsonQAxiomFormula`. -/
theorem robinsonQAxiomFormula_def : robinsonQAxiomFormula =
    listSup (robinsonQList.map fun σ ↦
      (&0 =' (encodeSentence σ : Language.arithmetic.Term (Empty ⊕ Fin 1)))) := by rfl
private lemma isOrderDelta0_listSup {n : ℕ} (l : List (Language.arithmetic.BoundedFormula Empty n))
    (hl : ∀ φ ∈ l, φ.IsOrderDelta0) : (listSup l).IsOrderDelta0 := by
  induction l with
  | nil => exact isOrderDelta0_bot
  | cons a tl ih => exact (hl a (by simp)).sup (ih fun φ hφ ↦ hl φ (by simp [hφ]))
/-- `robinsonQAxiomFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_robinsonQAxiomFormula : robinsonQAxiomFormula.IsOrderDelta0 :=
  isOrderDelta0_listSup _ fun _ hφ ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
    exact (BoundedFormula.IsAtomic.equal _ _).isOrderDelta0
/-- `robinsonQAxiomFormula` is an ordered $\Sigma_1$-formula. -/
theorem isOrderSigma1_robinsonQAxiomFormula : robinsonQAxiomFormula.IsOrderSigma1 :=
  isOrderDelta0_robinsonQAxiomFormula.isOrderSigma1
/-- Over `ℕ`, `robinsonQAxiomFormula` defines `{encodeSentence σ | σ ∈ robinsonQ}`. -/
@[simp, grind =] theorem realize_robinsonQAxiomFormula_iff (c : ℕ) :
    robinsonQAxiomFormula.Realize Empty.elim ![c] ↔ ∃ σ ∈ robinsonQ, encodeSentence σ = c := by
  simp only [robinsonQAxiomFormula, BoundedFormula.realize_listSup, List.mem_map,
    mem_robinsonQList_iff]; constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hc⟩
    rw [BoundedFormula.realize_bdEqual, realize_bvar_M, Matrix.cons_val_zero, realize_natCast,
      Nat.cast_id] at hc; exact ⟨σ, hσ, hc.symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, by rw [BoundedFormula.realize_bdEqual, realize_bvar_M,
      Matrix.cons_val_zero, realize_natCast, Nat.cast_id]⟩
/-- Canonical `ArithTheoryPresentation` for Robinson's arithmetic `robinsonQ`. -/
noncomputable def robinsonQPresentation : ArithTheoryPresentation :=
  ⟨robinsonQ, robinsonQAxiomFormula, isOrderSigma1_robinsonQAxiomFormula,
    realize_robinsonQAxiomFormula_iff⟩
/-- Underlying theory of `robinsonQPresentation` is `robinsonQ`. -/
@[simp] theorem robinsonQPresentation_theory : robinsonQPresentation.theory = robinsonQ := by rfl
/-- Axiom formula of `robinsonQPresentation` is `robinsonQAxiomFormula`. -/
@[simp] theorem robinsonQPresentation_axiomFormula :
    robinsonQPresentation.axiomFormula = robinsonQAxiomFormula := by rfl

/-! ### 2. Sufficiently Strong Theories and Closed-Term Numeral Evaluation -/
/-- Sufficiently strong theories decide numeral equality and ordered $\Delta_0$-sentences. -/
def IsSufficientlyStrong (A : Language.arithmetic.Theory) : Prop :=
  (∀ m n : ℕ, A.HilbertProves ((m : Language.arithmetic.Term (Empty ⊕ Fin 0)) ='
      (n : Language.arithmetic.Term (Empty ⊕ Fin 0))) ↔ m = n) ∧
  (∀ δ : Language.arithmetic.Sentence, δ.IsOrderDelta0 → A.HilbertProves δ ∨ A.HilbertProves (∼δ))
/-- Definitional equation unfolding `IsSufficientlyStrong`. -/
theorem isSufficientlyStrong_def (A : Language.arithmetic.Theory) : IsSufficientlyStrong A =
    ((∀ m n : ℕ, A.HilbertProves ((m : Language.arithmetic.Term (Empty ⊕ Fin 0)) ='
        (n : Language.arithmetic.Term (Empty ⊕ Fin 0))) ↔ m = n) ∧
     (∀ δ : Language.arithmetic.Sentence, δ.IsOrderDelta0 →
       A.HilbertProves δ ∨ A.HilbertProves (∼δ))) := by rfl
/-- Characterization of `IsSufficientlyStrong`. -/
@[simp, grind =] theorem isSufficientlyStrong_iff {A : Language.arithmetic.Theory} :
    IsSufficientlyStrong A ↔
      (∀ m n : ℕ, A.HilbertProves ((m : Language.arithmetic.Term (Empty ⊕ Fin 0)) ='
          (n : Language.arithmetic.Term (Empty ⊕ Fin 0))) ↔ m = n) ∧
      (∀ δ : Language.arithmetic.Sentence, δ.IsOrderDelta0 →
        A.HilbertProves δ ∨ A.HilbertProves (∼δ)) := by rfl
/-- Every sufficiently strong arithmetic theory is syntactically consistent. -/
theorem IsSufficientlyStrong.isSyntacticallyConsistent {A : Language.arithmetic.Theory}
    (hA : IsSufficientlyStrong A) : A.IsSyntacticallyConsistent := fun hbot ↦
  absurd ((hA.1 0 1).mp (.mp (Theory.HilbertProves.efq _) hbot)) (by decide)
private lemma theoryR_hilbertProves_of_models {σ : Language.arithmetic.Sentence}
    (h : ∀ (M : Type) [Language.arithmetic.Structure M] [M ⊨ theoryR], M ⊨ σ) :
    theoryR.HilbertProves σ :=
  Theory.hilbertProves_iff_models.mpr <| Theory.models_sentence_iff.mpr fun M ↦
    have _ : M ⊨ theoryR := M.is_model; h M
private lemma hilbertProves_mono_of_proves {T A : Language.arithmetic.Theory}
    (hTA : ∀ τ ∈ T, A.HilbertProves τ) {k : ℕ} {φ : Language.arithmetic.BoundedFormula Empty k}
    (h : T.HilbertProves φ) : A.HilbertProves φ := by
  induction h with
  | ax hτ => exact hTA _ hτ | logicAx hlog => exact .logicAx hlog
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂ | gen _ ih => exact .gen ih
  | weaken _ ih => exact .weaken ih
/-- If `A` proves `theoryR`, then `A` decides every `IsOrderDelta0` sentence by its `ℕ`-truth. -/
theorem hilbertProves_isOrderDelta0_of_nat_of_theoryR {A : Language.arithmetic.Theory}
    (hA : ∀ τ ∈ theoryR, A.HilbertProves τ) {δ : Language.arithmetic.Sentence}
    (hδ : δ.IsOrderDelta0) :
    ((ℕ ⊨ δ) → A.HilbertProves δ) ∧ (¬ (ℕ ⊨ δ) → A.HilbertProves (∼δ)) := by
  let z0 : Fin 0 → ℕ := finZeroElim
  refine ⟨fun h ↦ hilbertProves_mono_of_proves hA (theoryR_hilbertProves_of_models fun M _ _ ↦
      (sentence_realize_iff M δ (evalNumeral M ∘ z0)).mpr
        ((realize_isOrderDelta0_evalNumeral_iff (M := M) hδ z0).mpr
          ((sentence_realize_iff ℕ δ z0).mp h))),
    fun h ↦ hilbertProves_mono_of_proves hA (theoryR_hilbertProves_of_models fun M _ _ ↦
      (sentence_realize_iff M (∼δ) (evalNumeral M ∘ z0)).mpr
        ((realize_isOrderDelta0_evalNumeral_iff (M := M) hδ.not z0).mpr
          (BoundedFormula.realize_not.mpr (mt (sentence_realize_iff ℕ δ z0).mpr h))))⟩
/-- Every closed term is provably equal in any `A` proving `theoryR` to its standard numeral. -/
theorem closedTerm_eq_numeral_of_theoryR {A : Language.arithmetic.Theory}
    (hA : ∀ τ ∈ theoryR, A.HilbertProves τ) (t : Language.arithmetic.Term Empty) :
    A.HilbertProves ((t.relabel Sum.inl) ='
      ((t.realize Empty.elim : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin 0))) :=
  (hilbertProves_isOrderDelta0_of_nat_of_theoryR hA
    (BoundedFormula.IsAtomic.equal _ _).isOrderDelta0).1 <| by
    rw [sentence_realize_iff ℕ _ finZeroElim, BoundedFormula.realize_bdEqual,
      Term.realize_relabel, realize_natCast, Nat.cast_id]
    exact congrArg (fun v ↦ t.realize v) (Subsingleton.elim _ _)
/-- If `A` proves `theoryR`, then `A` proves every `IsOrderSigma1` sentence true in `ℕ`. -/
theorem hilbertProves_isOrderSigma1_of_nat_of_theoryR {A : Language.arithmetic.Theory}
    (hA : ∀ τ ∈ theoryR, A.HilbertProves τ) {σ : Language.arithmetic.Sentence}
    (hσ : σ.IsOrderSigma1) (hnat : ℕ ⊨ σ) : A.HilbertProves σ := by
  let z0 : Fin 0 → ℕ := finZeroElim
  exact hilbertProves_mono_of_proves hA <| theoryR_hilbertProves_of_models fun M _ _ ↦
    (sentence_realize_iff M σ (evalNumeral M ∘ z0)).mpr
      (realize_isOrderSigma1_evalNumeral (M := M) hσ ((sentence_realize_iff ℕ σ z0).mp hnat))
/-- Any syntactically consistent theory `A` proving `theoryR` is sufficiently strong. -/
theorem isSufficientlyStrong_of_proves_theoryR {A : Language.arithmetic.Theory}
    (hA : ∀ τ ∈ theoryR, A.HilbertProves τ) (hcons : A.IsSyntacticallyConsistent) :
    IsSufficientlyStrong A := by
  refine ⟨fun m n ↦ ⟨fun hmn ↦ by_contra fun hne ↦ hcons (.mp
      ((hilbertProves_isOrderDelta0_of_nat_of_theoryR hA
        (BoundedFormula.IsAtomic.equal _ _).isOrderDelta0).2 fun hm ↦ hne <| by
        rwa [sentence_realize_iff ℕ _ finZeroElim, BoundedFormula.realize_bdEqual,
          realize_natCast, realize_natCast, Nat.cast_id, Nat.cast_id] at hm) hmn),
      fun h ↦ h ▸ .logicAx (.eqRefl _)⟩, fun δ hδ ↦ ?_⟩
  by_cases hnat : ℕ ⊨ δ
  · exact Or.inl ((hilbertProves_isOrderDelta0_of_nat_of_theoryR hA hδ).1 hnat)
  · exact Or.inr ((hilbertProves_isOrderDelta0_of_nat_of_theoryR hA hδ).2 hnat)
/-- Robinson's arithmetic `robinsonQ` proves every axiom of `theoryR`. -/
theorem hilbertProves_theoryR_of_robinsonQ : ∀ τ ∈ theoryR, robinsonQ.HilbertProves τ :=
  fun τ hτ ↦ Theory.hilbertProves_iff_models.mpr <| Theory.models_sentence_iff.mpr fun M ↦
    have _ : M ⊨ robinsonQ := M.is_model; (models_theoryR_of_models_robinsonQ M).realize_of_mem τ hτ
/-- Peano arithmetic `peanoTheory` proves every axiom of `theoryR`. -/
theorem hilbertProves_theoryR_of_peanoTheory : ∀ τ ∈ theoryR, peanoTheory.HilbertProves τ :=
  fun τ hτ ↦ Theory.hilbertProves_iff_models.mpr <| Theory.models_sentence_iff.mpr fun M ↦
    have _ : M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
    (models_theoryR_of_models_robinsonQ M).realize_of_mem τ hτ
/-- Robinson's arithmetic `robinsonQ` is sufficiently strong. -/
theorem isSufficientlyStrong_robinsonQ : IsSufficientlyStrong robinsonQ :=
  isSufficientlyStrong_of_proves_theoryR hilbertProves_theoryR_of_robinsonQ
    (Theory.Model.isSatisfiable (T := robinsonQ) ℕ).isSyntacticallyConsistent
/-- Peano arithmetic `peanoTheory` is sufficiently strong. -/
theorem isSufficientlyStrong_peanoTheory : IsSufficientlyStrong peanoTheory :=
  isSufficientlyStrong_of_proves_theoryR hilbertProves_theoryR_of_peanoTheory
    peanoTheory_isSyntacticallyConsistent
/-- Any syntactically consistent theory extending `robinsonQ` is sufficiently strong. -/
theorem isSufficientlyStrong_of_robinsonQ_subset {A : Language.arithmetic.Theory}
    (hsub : robinsonQ ⊆ A) (hcons : A.IsSyntacticallyConsistent) : IsSufficientlyStrong A :=
  isSufficientlyStrong_of_proves_theoryR
    (fun τ hτ ↦ (hilbertProves_theoryR_of_robinsonQ τ hτ).mono hsub) hcons

/-! ### 3. Section 3 Coding Predicates (`Comp`, `Seq`, `Rule`, `Len`, `Pref`) -/
/-- Completeness of Gödel numbering: in sufficiently strong `A`, `A ⊢ ⌈φ⌉ =' ⌈ψ⌉` iff `φ = ψ`. -/
theorem comp_encodeBoundedFormula_iff {A : Language.arithmetic.Theory}
    (hA : IsSufficientlyStrong A) {k : ℕ} (φ ψ : Language.arithmetic.BoundedFormula Empty k) :
    A.HilbertProves ((encodeBoundedFormula φ : Language.arithmetic.Term (Empty ⊕ Fin 0)) ='
      (encodeBoundedFormula ψ : Language.arithmetic.Term (Empty ⊕ Fin 0))) ↔ φ = ψ :=
  (hA.1 _ _).trans encodeBoundedFormula_injective.eq_iff
/-- Sentence specialization of completeness of Gödel numbering: `A ⊢ ⌈σ⌉ =' ⌈τ⌉` iff `σ = τ`. -/
theorem comp_encodeSentence_iff {A : Language.arithmetic.Theory}
    (hA : IsSufficientlyStrong A) (σ τ : Language.arithmetic.Sentence) :
    A.HilbertProves ((encodeSentence σ : Language.arithmetic.Term (Empty ⊕ Fin 0)) ='
      (encodeSentence τ : Language.arithmetic.Term (Empty ⊕ Fin 0))) ↔ σ = τ :=
  (hA.1 _ _).trans encodeSentence_injective.eq_iff
/-- Bounded $\Delta_0$-formula `seqFormula` (`&0 = p, &1 = n`): `p = pair(L, c)` and `n = L + 1`. -/
def seqFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  bdExLe (&0) (bdExLe (&0) ((&1 =' (&2 + 1)) ⊓ pairFormula.substBound ![&2, &3, &0]))
/-- Definitional equation unfolding `seqFormula`. -/
theorem seqFormula_def : seqFormula =
    bdExLe (&0) (bdExLe (&0) ((&1 =' (&2 + 1)) ⊓ pairFormula.substBound ![&2, &3, &0])) := by rfl
/-- `seqFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_seqFormula : seqFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ ((BoundedFormula.IsAtomic.equal _ _).isOrderDelta0.inf
    (isOrderDelta0_pairFormula.substBound _)))
/-- Over `ℕ`, `seqFormula` holds at `![p, n]` iff `0 < n ∧ p.unpair.1 + 1 = n`. -/
@[simp, grind =] theorem realize_seqFormula_nat_iff (p n : ℕ) :
    seqFormula.Realize Empty.elim ![p, n] ↔ 0 < n ∧ p.unpair.1 + 1 = n := by
  simp only [seqFormula, realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    realize_subst3_M, realize_pairFormula_iff, realize_add, realize_one, realize_bvar_M,
    fin_snoc_2, fin_snoc_3, Matrix.cons_val]
  refine ⟨fun ⟨L, _, c, _, hn, hpair⟩ ↦ ?_, fun ⟨_, hL⟩ ↦ ⟨p.unpair.1, Nat.unpair_left_le p,
    p.unpair.2, Nat.unpair_right_le p, hL.symm, Nat.pair_unpair p⟩⟩
  rw [← hpair, Nat.unpair_pair]; exact ⟨by omega, hn.symm⟩
/-- Bounded $\Delta_0$-formula `eltFormula` (`&0 = p, &1 = i, &2 = y`): `y` is entry `i` of `p`. -/
def eltFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  bdExLe (&0) (bdExLe (&0) (pairFormula.substBound ![&3, &4, &0] ⊓
    Term.le (L := Language.arithmetic) (&1) (&3) ⊓ betaFormula.substBound ![&4, &1, &2]))
/-- Definitional equation unfolding `eltFormula`. -/
theorem eltFormula_def : eltFormula =
    bdExLe (&0) (bdExLe (&0) (pairFormula.substBound ![&3, &4, &0] ⊓
      Term.le (L := Language.arithmetic) (&1) (&3) ⊓
      betaFormula.substBound ![&4, &1, &2])) := by rfl
/-- `eltFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_eltFormula : eltFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (((isOrderDelta0_pairFormula.substBound _).inf
    (BoundedFormula.IsAtomic.rel _ _).isOrderDelta0).inf (isOrderDelta0_betaFormula.substBound _)))
/-- Over `ℕ`, `eltFormula` holds at `![p, i, y]` iff `y` is the `i`-th entry of `p`. -/
@[simp, grind =] theorem realize_eltFormula_nat_iff (p i y : ℕ) :
    eltFormula.Realize Empty.elim ![p, i, y] ↔ i ≤ p.unpair.1 ∧ Nat.beta p.unpair.2 i = y := by
  simp only [eltFormula, realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
    realize_pairFormula_iff, realize_betaFormula_iff, Term.realize_le, realize_bvar_M,
    fin_snoc_3, fin_snoc_4, Matrix.cons_val]
  refine ⟨fun ⟨L, _, c, _, ⟨hpair, hiL⟩, hβ⟩ ↦ ?_, fun ⟨hiL, hβ⟩ ↦
    ⟨p.unpair.1, Nat.unpair_left_le p, p.unpair.2, Nat.unpair_right_le p,
      ⟨Nat.pair_unpair p, hiL⟩, hβ⟩⟩
  rw [← hpair, Nat.unpair_pair]; exact ⟨hiL, hβ⟩
/-- Bounded $\Delta_0$-formula `mpEntryFormula` (`&0 = e₁, &1 = e₂, &2 = e`) for coded MP. -/
def mpEntryFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  bdExLe (&0) (bdExLe (&0) (bdExLe (&1) (bdExLe (&2)
    (pairFormula.substBound ![&3, &4, &0] ⊓ pairFormula.substBound ![&3, &5, &1] ⊓
     pairFormula.substBound ![&3, &6, &2] ⊓ impCodeFormula.substBound ![&4, &6, &5]))))
/-- Definitional equation unfolding `mpEntryFormula`. -/
theorem mpEntryFormula_def : mpEntryFormula =
    bdExLe (&0) (bdExLe (&0) (bdExLe (&1) (bdExLe (&2)
      (pairFormula.substBound ![&3, &4, &0] ⊓ pairFormula.substBound ![&3, &5, &1] ⊓
       pairFormula.substBound ![&3, &6, &2] ⊓
       impCodeFormula.substBound ![&4, &6, &5])))) := by rfl
/-- `mpEntryFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_mpEntryFormula : mpEntryFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (.bdExLe _ (.bdExLe _
    ((((isOrderDelta0_pairFormula.substBound _).inf (isOrderDelta0_pairFormula.substBound _)).inf
      (isOrderDelta0_pairFormula.substBound _)).inf (isOrderDelta0_impCodeFormula.substBound _)))))
/-- Over `ℕ`, `mpEntryFormula` holds at `![e₁, e₂, e]` iff `e₁, e₂, e` encode MP entries. -/
@[simp, grind =] theorem realize_mpEntryFormula_nat_iff (e₁ e₂ e : ℕ) :
    mpEntryFormula.Realize Empty.elim ![e₁, e₂, e] ↔
      ∃ k a f : ℕ, e₁ = Nat.pair k a ∧ e₂ = Nat.pair k (impCode a f) ∧ e = Nat.pair k f := by
  simp only [mpEntryFormula, realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
    realize_pairFormula_iff, realize_impCodeFormula_iff, realize_bvar_M, fin_snoc_3, fin_snoc_4,
    fin_snoc_5, fin_snoc_6, Matrix.cons_val]
  refine ⟨fun ⟨k, _, a, _, b, _, f, _, ⟨⟨h1, h2⟩, h3⟩, himp⟩ ↦
    ⟨k, a, f, h1.symm, by rw [← h2, ← himp]; rfl, h3.symm⟩, ?_⟩
  rintro ⟨k, a, f, rfl, rfl, rfl⟩
  exact ⟨k, Nat.left_le_pair k a, a, Nat.right_le_pair k a, impCode a f,
    Nat.right_le_pair k (impCode a f), f, Nat.right_le_pair k f, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
/-- Bounded $\Delta_0$-formula `genEntryFormula` (`&0 = e₁, &1 = e`) for coded generalization. -/
def genEntryFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  bdExLe (&1) (bdExLe (&0) (bdExLe (&1)
    (pairFormula.substBound ![&2 + 1, &3, &0] ⊓ pairFormula.substBound ![&2, &4, &1] ⊓
     pairFormula.substBound ![1 + 1 + 1 + 1, &3, &4])))
/-- Definitional equation unfolding `genEntryFormula`. -/
theorem genEntryFormula_def : genEntryFormula =
    bdExLe (&1) (bdExLe (&0) (bdExLe (&1)
      (pairFormula.substBound ![&2 + 1, &3, &0] ⊓ pairFormula.substBound ![&2, &4, &1] ⊓
       pairFormula.substBound ![1 + 1 + 1 + 1, &3, &4]))) := by rfl
/-- `genEntryFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_genEntryFormula : genEntryFormula.IsOrderDelta0 :=
  .bdExLe _ (.bdExLe _ (.bdExLe _
    (((isOrderDelta0_pairFormula.substBound _).inf (isOrderDelta0_pairFormula.substBound _)).inf
      (isOrderDelta0_pairFormula.substBound _))))
/-- Over `ℕ`, `genEntryFormula` holds at `![e₁, e]` iff `e₁, e` encode generalization entries. -/
@[simp, grind =] theorem realize_genEntryFormula_nat_iff (e₁ e : ℕ) :
    genEntryFormula.Realize Empty.elim ![e₁, e] ↔
      ∃ k a : ℕ, e₁ = Nat.pair (k + 1) a ∧ e = Nat.pair k (allCode a) := by
  simp only [genEntryFormula, realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
    realize_pairFormula_iff, realize_add, realize_one, realize_bvar_M, fin_snoc_2, fin_snoc_3,
    fin_snoc_4, Matrix.cons_val]
  refine ⟨fun ⟨k, _, a, _, f, _, ⟨h1, h2⟩, hall⟩ ↦ ⟨k, a, h1.symm, by rw [← h2, ← hall]; rfl⟩, ?_⟩
  rintro ⟨k, a, rfl, rfl⟩
  exact ⟨k, Nat.left_le_pair k (allCode a), a, Nat.right_le_pair (k + 1) a,
    allCode a, Nat.right_le_pair k (allCode a), ⟨rfl, rfl⟩, rfl⟩
/-- Line-justification formula `lineSec3Formula P` (`&0 = p, &1 = i`). -/
noncomputable def lineSec3Formula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  bdExLe (&0) (bdExLe (&0) (pairFormula.substBound ![&2, &3, &0] ⊓
    Term.le (L := Language.arithmetic) (&1) (&2) ⊓
    ∃' ∃' ∃' (pairFormula.substBound ![&5, &6, &4] ⊓ betaFormula.substBound ![&3, &1, &4] ⊓
      (prfStepWith P.axiomFormula).substBound ![&3, &1, &5, &6])))
/-- Definitional equation unfolding `lineSec3Formula`. -/
theorem lineSec3Formula_def (P : ArithTheoryPresentation) : lineSec3Formula P =
    bdExLe (&0) (bdExLe (&0) (pairFormula.substBound ![&2, &3, &0] ⊓
      Term.le (L := Language.arithmetic) (&1) (&2) ⊓
      ∃' ∃' ∃' (pairFormula.substBound ![&5, &6, &4] ⊓ betaFormula.substBound ![&3, &1, &4] ⊓
        (prfStepWith P.axiomFormula).substBound ![&3, &1, &5, &6]))) := by rfl
/-- `lineSec3Formula P` is an ordered $\Sigma_1$-formula. -/
theorem isOrderSigma1_lineSec3Formula (P : ArithTheoryPresentation) :
    (lineSec3Formula P).IsOrderSigma1 :=
  .bdExLe _ (.bdExLe _ (((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
    (BoundedFormula.IsAtomic.rel _ _).isOrderDelta0.isOrderSigma1).inf
    ((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
      ((isOrderSigma1_prfStepWith P.isOrderSigma1_axiomFormula).substBound _)).ex.ex.ex)))
/-- Over `ℕ`, `lineSec3Formula P` holds at `![p, i]` iff entry `i` satisfies `prfStepWith`. -/
theorem realize_lineSec3Formula_nat_iff (P : ArithTheoryPresentation) (p i : ℕ) :
    (lineSec3Formula P).Realize Empty.elim ![p, i] ↔
      i ≤ p.unpair.1 ∧ ∃ k f : ℕ, Nat.beta p.unpair.2 i = Nat.pair k f ∧
        (prfStepWith P.axiomFormula).Realize Empty.elim ![p.unpair.2, i, k, f] := by
  simp only [lineSec3Formula, realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_subst3_M, realize_subst4_M, realize_pairFormula_iff, realize_betaFormula_iff,
    Term.realize_le, realize_bvar_M, fin_snoc_2, fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6,
    Matrix.cons_val]
  refine ⟨fun ⟨L, _, c, _, ⟨hpair, hiL⟩, e, k, f, ⟨hpkf, hβ⟩, hst⟩ ↦ ?_, fun ⟨hiL, k, f, hβ, hst⟩ ↦
    ⟨p.unpair.1, Nat.unpair_left_le p, p.unpair.2, Nat.unpair_right_le p,
      ⟨Nat.pair_unpair p, hiL⟩, Nat.pair k f, k, f, ⟨rfl, hβ⟩, hst⟩⟩
  rw [← hpair, Nat.unpair_pair]; exact ⟨hiL, k, f, hβ.trans hpkf.symm, hst⟩
/-- Arity-indexed proof predicate `prfAritySec3Formula P` (`&0 = p, &1 = k, &2 = x`). -/
noncomputable def prfAritySec3Formula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 3 :=
  bdExLe (&0) (bdExLe (&0) (pairFormula.substBound ![&3, &4, &0] ⊓
    ∃' (pairFormula.substBound ![&1, &2, &5] ⊓ betaFormula.substBound ![&4, &3, &5]) ⊓
    bdAllLe (&3) (∃' ∃' ∃' (pairFormula.substBound ![&7, &8, &6] ⊓
      betaFormula.substBound ![&4, &5, &6] ⊓
      (prfStepWith P.axiomFormula).substBound ![&4, &5, &7, &8]))))
/-- Definitional equation unfolding `prfAritySec3Formula`. -/
theorem prfAritySec3Formula_def (P : ArithTheoryPresentation) : prfAritySec3Formula P =
    bdExLe (&0) (bdExLe (&0) (pairFormula.substBound ![&3, &4, &0] ⊓
      ∃' (pairFormula.substBound ![&1, &2, &5] ⊓ betaFormula.substBound ![&4, &3, &5]) ⊓
      bdAllLe (&3) (∃' ∃' ∃' (pairFormula.substBound ![&7, &8, &6] ⊓
        betaFormula.substBound ![&4, &5, &6] ⊓
        (prfStepWith P.axiomFormula).substBound ![&4, &5, &7, &8])))) := by rfl
/-- `prfAritySec3Formula P` is an ordered $\Sigma_1$-formula. -/
theorem isOrderSigma1_prfAritySec3Formula (P : ArithTheoryPresentation) :
    (prfAritySec3Formula P).IsOrderSigma1 :=
  .bdExLe _ (.bdExLe _ (((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
    ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex).inf
    (.bdAllLe _ ((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
      ((isOrderSigma1_prfStepWith P.isOrderSigma1_axiomFormula).substBound _)).ex.ex.ex))))
/-- Over `ℕ`, `prfAritySec3Formula P` holds iff `p` codes a valid proof ending at `(k, x)`. -/
theorem realize_prfAritySec3Formula_nat_iff (P : ArithTheoryPresentation) (p k x : ℕ) :
    (prfAritySec3Formula P).Realize Empty.elim ![p, k, x] ↔
      Nat.beta p.unpair.2 p.unpair.1 = Nat.pair k x ∧
      ∀ i ≤ p.unpair.1, ∃ k' f' : ℕ, Nat.beta p.unpair.2 i = Nat.pair k' f' ∧
        (prfStepWith P.axiomFormula).Realize Empty.elim ![p.unpair.2, i, k', f'] := by
  simp only [prfAritySec3Formula, realize_bdExLe, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, realize_bdAllLe, realize_subst3_M, realize_subst4_M,
    realize_pairFormula_iff, realize_betaFormula_iff, realize_bvar_M, fin_snoc_3, fin_snoc_4,
    fin_snoc_5, fin_snoc_6, fin_snoc_7, fin_snoc_8, Matrix.cons_val]; constructor
  · rintro ⟨L, _, c, _, ⟨hpair, eL, hpkx, hβL⟩, hsteps⟩
    have hunp : p.unpair = (L, c) := by rw [← hpair, Nat.unpair_pair]
    rw [hunp]; refine ⟨hβL.trans hpkx.symm, fun i hi ↦ ?_⟩
    obtain ⟨e, k', f', ⟨hpkf, hβi⟩, hst⟩ := hsteps i hi; exact ⟨k', f', hβi.trans hpkf.symm, hst⟩
  · rintro ⟨hβL, hsteps⟩
    refine ⟨p.unpair.1, Nat.unpair_left_le p, p.unpair.2, Nat.unpair_right_le p,
      ⟨Nat.pair_unpair p, Nat.pair k x, rfl, hβL⟩, fun i hi ↦ ?_⟩
    obtain ⟨k', f', hβi, hst⟩ := hsteps i hi; exact ⟨Nat.pair k' f', k', f', ⟨rfl, hβi⟩, hst⟩
/-- Proof predicate `prfSec3Formula P` (`&0 = p, &1 = x`), matching `P.prfFormula` swapped. -/
noncomputable def prfSec3Formula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 2 := P.prfFormula.substBound ![&1, &0]
/-- Definitional equation unfolding `prfSec3Formula`. -/
theorem prfSec3Formula_def (P : ArithTheoryPresentation) :
    prfSec3Formula P = P.prfFormula.substBound ![&1, &0] := by rfl
/-- `prfSec3Formula P` is an ordered $\Sigma_1$-formula. -/
theorem isOrderSigma1_prfSec3Formula (P : ArithTheoryPresentation) :
    (prfSec3Formula P).IsOrderSigma1 := P.isOrderSigma1_prfFormula.substBound _
/-- Provability predicate `provSec3Formula P` (`&0 = x`): `∃ p, prfSec3Formula P p x`. -/
noncomputable def provSec3Formula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 1 := ∃' ((prfSec3Formula P).substBound ![&1, &0])
/-- Definitional equation unfolding `provSec3Formula`. -/
theorem provSec3Formula_def (P : ArithTheoryPresentation) :
    provSec3Formula P = ∃' ((prfSec3Formula P).substBound ![&1, &0]) := by rfl
/-- `provSec3Formula P` is an ordered $\Sigma_1$-formula. -/
theorem isOrderSigma1_provSec3Formula (P : ArithTheoryPresentation) :
    (provSec3Formula P).IsOrderSigma1 := ((isOrderSigma1_prfSec3Formula P).substBound _).ex
/-- Consistency sentence `conSec3Sentence P`: `∼(substNumeral (provSec3Formula P) ⌈⊥⌉)`. -/
noncomputable def conSec3Sentence (P : ArithTheoryPresentation) : Language.arithmetic.Sentence :=
  ∼(substNumeral (provSec3Formula P) (encodeSentence ⊥))
/-- Definitional equation unfolding `conSec3Sentence`. -/
theorem conSec3Sentence_def (P : ArithTheoryPresentation) :
    conSec3Sentence P = ∼(substNumeral (provSec3Formula P) (encodeSentence ⊥)) := by rfl
/-- In pure first-order logic, `provSec3Formula P` is equivalent to `P.provFormula`. -/
theorem hilbertProves_provSec3Formula_iff (P : ArithTheoryPresentation) :
    (∅ : Language.arithmetic.Theory).HilbertProves (∀' (provSec3Formula P ⇔ P.provFormula)) :=
  Theory.hilbertProves_iff_models.mpr <| Theory.models_sentence_iff.mpr fun M ↦ by
    rw [realize_all1_M]; intro x
    simp only [BoundedFormula.realize_iff, provSec3Formula, P.provFormula_def, prfSec3Formula,
      BoundedFormula.realize_ex, realize_subst2_M, realize_bvar_M, fin_snoc_1,
      Matrix.cons_val_zero, Matrix.cons_val_one]
/-- In pure first-order logic, `conSec3Sentence P` is equivalent to `P.conSentence`. -/
theorem hilbertProves_conSec3Sentence_iff (P : ArithTheoryPresentation) :
    (∅ : Language.arithmetic.Theory).HilbertProves (conSec3Sentence P ⇔ P.conSentence) :=
  Theory.hilbertProves_iff_models.mpr <| Theory.models_sentence_iff.mpr fun M ↦ by
    have hprov := (realize_all1_M _).mp
      ((hilbertProves_provSec3Formula_iff P).models.realize_sentence M)
    simp only [BoundedFormula.realize_iff] at hprov; rw [sentence_realize_iff M _ finZeroElim]
    simp only [conSec3Sentence, P.conSentence_def, substNumeral_def, BoundedFormula.realize_iff,
      BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, botCode_eq_encodeSentence_bot]
    refine not_congr (exists_congr fun a ↦ and_congr Iff.rfl ?_)
    rw [show Fin.snoc (finZeroElim : Fin 0 → M) a = ![a] by ext i; fin_cases i; rfl]; exact hprov a
/-- Over `ℕ`, `prfSec3Formula P` at `![p, x]` is equivalent to `prfAritySec3Formula P` at `0`. -/
theorem realize_prfSec3Formula_nat_iff_prfAritySec3Formula (P : ArithTheoryPresentation)
    (p x : ℕ) : (prfSec3Formula P).Realize Empty.elim ![p, x] ↔
      (prfAritySec3Formula P).Realize Empty.elim ![p, 0, x] := by
  simp only [prfSec3Formula, P.prfFormula_def, realize_subst2_M, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_prfFormulaOf_M,
    realize_prfAritySec3Formula_nat_iff, realize_pairFormula_iff, realize_betaFormula_iff]
  constructor
  · rintro ⟨L, _, c, _, hpair, ⟨eL, h0x, hβL⟩, hsteps⟩
    have hunp : p.unpair = (L, c) := by rw [← hpair, Nat.unpair_pair]
    rw [hunp]; refine ⟨hβL.trans h0x.symm, fun i hi ↦ ?_⟩
    obtain ⟨e, k', f', hpkf, hβi, hst⟩ := hsteps i hi; exact ⟨k', f', hβi.trans hpkf.symm, hst⟩
  · rintro ⟨hβL, hsteps⟩
    refine ⟨p.unpair.1, Nat.unpair_left_le p, p.unpair.2, Nat.unpair_right_le p,
      Nat.pair_unpair p, ⟨Nat.pair 0 x, rfl, hβL⟩, fun i hi ↦ ?_⟩
    obtain ⟨k', f', hβi, hst⟩ := hsteps i hi; exact ⟨Nat.pair k' f', k', f', rfl, hβi, hst⟩
/-- Sequence functionality on numerals in any consistent theory `A` proving `theoryR`. -/
theorem seq_elt_unique_numeral {A : Language.arithmetic.Theory}
    (hA : ∀ τ ∈ theoryR, A.HilbertProves τ) (hcons : A.IsSyntacticallyConsistent) {p i y₁ y₂ : ℕ}
    (h1 : A.HilbertProves (eltFormula.substBound
      ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), i, y₁]))
    (h2 : A.HilbertProves (eltFormula.substBound
      ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), i, y₂])) : y₁ = y₂ := by
  have hnat : ∀ y : ℕ, A.HilbertProves (eltFormula.substBound
      ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), i, y]) →
      eltFormula.Realize Empty.elim ![p, i, y] := fun y hy ↦ by_contra fun hne ↦
    hcons (.mp ((hilbertProves_isOrderDelta0_of_nat_of_theoryR hA
      (isOrderDelta0_eltFormula.substBound _)).2 (mt (nat_models_subst3 eltFormula p i y).mp hne))
      hy)
  exact ((realize_eltFormula_nat_iff p i y₁).mp (hnat y₁ h1)).2.symm.trans
    ((realize_eltFormula_nat_iff p i y₂).mp (hnat y₂ h2)).2
/-- Sequence element existence on numerals in any theory `A` proving `theoryR`. -/
theorem seq_elt_exists_numeral {A : Language.arithmetic.Theory}
    (hA : ∀ τ ∈ theoryR, A.HilbertProves τ) {p i : ℕ} (hi : i ≤ p.unpair.1) :
    A.HilbertProves (eltFormula.substBound
      ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), i, Nat.beta p.unpair.2 i]) :=
  (hilbertProves_isOrderDelta0_of_nat_of_theoryR hA (isOrderDelta0_eltFormula.substBound _)).1
    ((nat_models_subst3 eltFormula p i _).mpr ((realize_eltFormula_nat_iff p i _).mpr ⟨hi, rfl⟩))
/-- Universal functionality of `eltFormula` in every compatible model `M ⊨ peanoTheory`. -/
theorem eltFormula_unique_of_models_peanoTheory {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {p i y₁ y₂ : M}
    (h1 : eltFormula.Realize Empty.elim ![p, i, y₁])
    (h2 : eltFormula.Realize Empty.elim ![p, i, y₂]) : y₁ = y₂ := by
  simp only [eltFormula, realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
    Term.realize_le, realize_bvar_M, fin_snoc_3, fin_snoc_4, Matrix.cons_val] at h1 h2
  obtain ⟨L₁, _, c₁, _, ⟨hp₁, _⟩, hβ₁⟩ := h1; obtain ⟨L₂, _, c₂, _, ⟨hp₂, _⟩, hβ₂⟩ := h2
  cases (existsUnique_unpair_of_models_peanoTheory p).unique (y₁ := (L₁, c₁)) (y₂ := (L₂, c₂))
    ⟨hp₁, pairFormula_le_of_models_peanoTheory hp₁⟩ ⟨hp₂, pairFormula_le_of_models_peanoTheory hp₂⟩
  exact (existsUnique_betaFormula_of_models_peanoTheory c₁ i).unique hβ₁ hβ₂
/-- Bounded existence and uniqueness of `eltFormula` from `seqFormula` in `M ⊨ peanoTheory`. -/
theorem existsUnique_eltFormula_of_seqFormula_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] {p n i : M}
    (hseq : seqFormula.Realize Empty.elim ![p, n]) (hi : i < n) :
    ∃! y : M, eltFormula.Realize Empty.elim ![p, i, y] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simp only [seqFormula, realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    realize_subst3_M, realize_add, realize_one, realize_bvar_M, fin_snoc_2, fin_snoc_3,
    Matrix.cons_val] at hseq
  obtain ⟨L, _, c, _, rfl, hpair⟩ := hseq
  obtain ⟨y, hy, _⟩ := existsUnique_betaFormula_of_models_peanoTheory c i
  have hle := pairFormula_le_of_models_peanoTheory hpair
  have helt : eltFormula.Realize Empty.elim ![p, i, y] := by
    simp only [eltFormula, realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
      Term.realize_le, realize_bvar_M, fin_snoc_3, fin_snoc_4, Matrix.cons_val]
    exact ⟨L, hle.1, c, hle.2, ⟨hpair, Order.lt_add_one_iff.mp hi⟩, hy⟩
  exact ⟨y, helt, fun _ hy' ↦ eltFormula_unique_of_models_peanoTheory hy' helt⟩
private lemma decodePseudo_of_impShift_nat {k' a f : ℕ}
    (h : impShiftFormula.Realize Empty.elim ![k', a, f]) :
    decodePseudo f (k' + 1) = (decodePseudo a k').weakenLast := by
  rw [realize_impShiftFormula_M] at h
  simp only [realize_pairFormula_iff, realize_betaFormula_iff,
    realize_shiftFormulaCodeFormula_iff, realize_impCodeFormula_iff] at h
  obtain ⟨L, c, ⟨eL, hpairL, hβL⟩, hsteps⟩ := h
  have hall : ∀ i ≤ L, ∀ x y : ℕ, Nat.beta c i = Nat.pair x y →
      decodePseudo y (k' + 1) = (decodePseudo x k').weakenLast := fun i ↦ by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi x y hβi; obtain ⟨e, x', y', hpxy, hβi', hst⟩ := hsteps i hi
      rw [hβi', ← hpxy, Nat.pair_eq_pair] at hβi; rcases hβi with ⟨rfl, rfl⟩
      rcases hst with hsh | ⟨j₁, hj₁, j₂, hj₂, x₁, y₁, x₂, y₂, _, _, hp1, hβ1, hp2, hβ2, hx, hy⟩
      · rw [← hsh, decodePseudo_shiftFormulaCode_weakenLast]
      · rw [← hx, ← hy]
        change decodePseudo (impCode y₁ y₂) (k' + 1) = (decodePseudo (impCode x₁ x₂) k').weakenLast
        rw [decodePseudo_impCode, decodePseudo_impCode,
          ih j₁ hj₁ (hj₁.le.trans hi) x₁ y₁ (by rw [hβ1, ← hp1]),
          ih j₂ hj₂ (hj₂.le.trans hi) x₂ y₂ (by rw [hβ2, ← hp2])]; rfl
  exact hall L le_rfl a f (by rw [hβL, ← hpairL])
private lemma hilbertProves_of_prfCoreLogic_nat {k f : ℕ}
    (hcore : prfCoreLogicFormula.Realize Empty.elim ![k, f]) :
    (∅ : Language.arithmetic.Theory).HilbertProves (decodePseudo f k) := by
  rw [realize_prfCoreLogicFormula_M] at hcore
  simp only [realize_impCodeFormula_iff, realize_pairFormula_iff,
    realize_shiftFormulaCodeFormula_iff, realize_substNumVarFormula_iff,
    realize_isTermCodeFormula_iff, realize_substVarFormulaCodeFormula_iff,
    realize_negCodeFormula_iff] at hcore
  rcases hcore with ⟨a, b, _, rfl, rfl⟩ | ⟨a, b, d, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨a, b, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨a, _, _, rfl, rfl, rfl⟩ |
    ⟨a, n, _, _, rfl, rfl, rfl⟩ | ⟨a, _, _, _, ⟨t₀, rfl⟩, rfl, rfl, rfl⟩ | ⟨a, _, _, rfl, rfl, rfl⟩
  · change (∅ : Language.arithmetic.Theory).HilbertProves (decodePseudo (impCode a (impCode b a)) k)
    simp only [decodePseudo_impCode]; exact .logicAx (.propK _ _)
  · change (∅ : Language.arithmetic.Theory).HilbertProves
      (decodePseudo (impCode (impCode a (impCode b d)) (impCode (impCode a b) (impCode a d))) k)
    simp only [decodePseudo_impCode]; exact .logicAx (.propS _ _ _)
  · change (∅ : Language.arithmetic.Theory).HilbertProves
      (decodePseudo (impCode (allCode (impCode a b)) (impCode (allCode a) (allCode b))) k)
    simp only [decodePseudo_impCode, decodePseudo_allCode]; exact .logicAx (.allDist _ _)
  · change (∅ : Language.arithmetic.Theory).HilbertProves
      (decodePseudo (impCode a (allCode (shiftFormulaCode k a))) k)
    rw [decodePseudo_impCode, decodePseudo_allCode, decodePseudo_shiftFormulaCode_weakenLast]
    exact .logicAx (.allVac _)
  · change (∅ : Language.arithmetic.Theory).HilbertProves
      (decodePseudo (impCode (allCode a) (substVarFormulaCode k (encodeNumeral n) a)) k)
    rw [decodePseudo_impCode, decodePseudo_allCode,
      decodePseudo_substVarFormulaCode_numeral_substLast]; exact .logicAx (.allInst _ _)
  · change (∅ : Language.arithmetic.Theory).HilbertProves
      (decodePseudo (impCode (allCode a) (substVarFormulaCode k (encodeTerm t₀) a)) k)
    rw [decodePseudo_impCode, decodePseudo_allCode,
      decodePseudo_substVarFormulaCode_encodeTerm_substLast]; exact .logicAx (.allInst _ _)
  · have hbot : decodePseudo (Nat.pair 0 0) k = ⊥ := decodePseudo_zero_tag (by simp)
    change (∅ : Language.arithmetic.Theory).HilbertProves
      (decodePseudo (impCode (impCode (impCode a (Nat.pair 0 0)) (Nat.pair 0 0)) a) k)
    rw [decodePseudo_impCode, decodePseudo_impCode, decodePseudo_impCode, hbot]
    exact .logicAx (.propDN _)
/-- Syntactic step decoding over `ℕ` for `prfStepWith P.axiomFormula`. -/
theorem rule_step_decode_nat {P : ArithTheoryPresentation} {c i k f : ℕ}
    (hst : (prfStepWith P.axiomFormula).Realize Empty.elim ![c, i, k, f]) :
    (k = 0 ∧ ∃ σ ∈ P.theory, encodeSentence σ = f ∧ decodePseudo f 0 = σ) ∨
    (∅ : Language.arithmetic.Theory).HilbertProves (decodePseudo f k) ∨
    (∃ j₁ < i, ∃ j₂ < i, ∃ a : ℕ,
      Nat.beta c j₁ = Nat.pair k (impCode a f) ∧ Nat.beta c j₂ = Nat.pair k a ∧
      decodePseudo (impCode a f) k = (decodePseudo a k ⟹ decodePseudo f k)) ∨
    (∃ j < i, ∃ a : ℕ, Nat.beta c j = Nat.pair (k + 1) a ∧ f = allCode a ∧
      decodePseudo f k = ∀' (decodePseudo a (k + 1))) ∨
    (∃ j < i, ∃ k' a : ℕ, Nat.beta c j = Nat.pair k' a ∧ k = k' + 1 ∧
      decodePseudo f (k' + 1) = (decodePseudo a k').weakenLast) := by
  rw [realize_prfStepWith_M] at hst
  rcases hst with ⟨rfl, hax⟩ | hlog | hcore | hmp | hgen | hwk
  · obtain ⟨σ, hσ, rfl⟩ := (P.realize_axiomFormula_iff f).mp hax
    exact Or.inl ⟨rfl, σ, hσ, rfl, by rw [encodeSentence_def, decodePseudo_encodeBoundedFormula]⟩
  · obtain ⟨φ, hax, rfl⟩ := (realize_logicalAxiomFormula_iff k f).mp hlog
    exact Or.inr (Or.inl (by rw [decodePseudo_encodeBoundedFormula]; exact .logicAx hax))
  · exact Or.inr (Or.inl (hilbertProves_of_prfCoreLogic_nat hcore))
  · rw [realize_prfMPStepFormula_M] at hmp
    simp only [realize_pairFormula_iff, realize_betaFormula_iff, realize_impCodeFormula_iff] at hmp
    obtain ⟨j₁, hj₁, j₂, hj₂, _, _, a, _, hp1, hp2, hβ1, hβ2, rfl⟩ := hmp
    exact Or.inr (Or.inr (Or.inl ⟨j₁, hj₁, j₂, hj₂, a,
      by rw [hβ1, ← hp1]; rfl, by rw [hβ2, ← hp2], decodePseudo_impCode k a f⟩))
  · rw [realize_prfGenStepFormula_M] at hgen
    simp only [realize_pairFormula_iff, realize_betaFormula_iff] at hgen
    obtain ⟨j, hj, a, _, hp, hβ, rfl⟩ := hgen
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, a, by rw [hβ, ← hp], rfl,
      decodePseudo_allCode k a⟩)))
  · rw [realize_prfWeakenStepFormula_M] at hwk
    simp only [realize_pairFormula_iff, realize_betaFormula_iff] at hwk
    obtain ⟨j, hj, k', a, _, hp, hβ, rfl, hsh⟩ := hwk
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, k', a, by rw [hβ, ← hp], rfl,
      decodePseudo_of_impShift_nat hsh⟩)))
/-- Coded MP correctness: `mpEntryFormula(e₁, e₂, e)` holds iff `e₁, e₂, e` encode MP entries. -/
theorem rule_mpEntryFormula_nat {e₁ e₂ e : ℕ} : mpEntryFormula.Realize Empty.elim ![e₁, e₂, e] ↔
    ∃ k a f : ℕ, e₁ = Nat.pair k a ∧ e₂ = Nat.pair k (impCode a f) ∧ e = Nat.pair k f ∧
      decodePseudo (impCode a f) k = (decodePseudo a k ⟹ decodePseudo f k) :=
  (realize_mpEntryFormula_nat_iff _ _ _).trans <| exists₃_congr fun k a f ↦
    ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2, decodePseudo_impCode k a f⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩⟩
/-- Coded generalization correctness for `genEntryFormula(e₁, e)`. -/
theorem rule_genEntryFormula_nat {e₁ e : ℕ} : genEntryFormula.Realize Empty.elim ![e₁, e] ↔
    ∃ k a : ℕ, e₁ = Nat.pair (k + 1) a ∧ e = Nat.pair k (allCode a) ∧
      decodePseudo (allCode a) k = ∀' (decodePseudo a (k + 1)) :=
  (realize_genEntryFormula_nat_iff _ _).trans <| exists₂_congr fun k a ↦
    ⟨fun h ↦ ⟨h.1, h.2, decodePseudo_allCode k a⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
/-- Prefix operation `prefCode p k = Nat.pair (k - 1) p.unpair.2` coding length-`k` prefixes. -/
def prefCode (p k : ℕ) : ℕ := Nat.pair (k - 1) p.unpair.2
/-- Definitional equation unfolding `prefCode`. -/
theorem prefCode_def (p k : ℕ) : prefCode p k = Nat.pair (k - 1) p.unpair.2 := by rfl
/-- `prefCode` is binary primitive recursive. -/
theorem primrec₂_prefCode : Primrec₂ prefCode :=
  (Primrec₂.natPair.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))).to₂
/-- Length of prefixes: for `0 < k`, `prefCode p k` codes length `k` in `ℕ` and provably in `A`. -/
theorem len_seqFormula_prefCode {A : Language.arithmetic.Theory}
    (hA : ∀ τ ∈ theoryR, A.HilbertProves τ) {p k : ℕ} (hk : 0 < k) :
    seqFormula.Realize Empty.elim ![prefCode p k, k] ∧
      A.HilbertProves (seqFormula.substBound
        ![(prefCode p k : Language.arithmetic.Term (Empty ⊕ Fin 0)), k]) :=
  have hnat : seqFormula.Realize Empty.elim ![prefCode p k, k] :=
    (realize_seqFormula_nat_iff _ _).mpr ⟨hk, by simp [prefCode, Nat.sub_add_cancel hk]⟩
  ⟨hnat, (hilbertProves_isOrderDelta0_of_nat_of_theoryR hA
    (isOrderDelta0_seqFormula.substBound _)).1 ((nat_models_subst2 seqFormula _ _).mpr hnat)⟩
/-- Prefix closure of `prfAritySec3Formula` over `ℕ`. -/
theorem pref_prfAritySec3Formula_nat {P : ArithTheoryPresentation} {p k₀ x₀ m k₁ x₁ : ℕ}
    (hp : (prfAritySec3Formula P).Realize Empty.elim ![p, k₀, x₀])
    (helt : eltFormula.Realize Empty.elim ![p, m, Nat.pair k₁ x₁]) :
    (prfAritySec3Formula P).Realize Empty.elim ![prefCode p (m + 1), k₁, x₁] := by
  rw [realize_prfAritySec3Formula_nat_iff] at hp ⊢; rw [realize_eltFormula_nat_iff] at helt
  simp only [prefCode, Nat.add_sub_cancel, Nat.unpair_pair]
  exact ⟨helt.2, fun i hi ↦ hp.2 i (hi.trans helt.1)⟩
/-- Provable numeral prefix closure of `prfAritySec3Formula` in any theory `A` proving `theoryR`. -/
theorem pref_hilbertProves_prfAritySec3Formula {P : ArithTheoryPresentation}
    {A : Language.arithmetic.Theory} (hA : ∀ τ ∈ theoryR, A.HilbertProves τ)
    {p k₀ x₀ m k₁ x₁ : ℕ} (hp : (prfAritySec3Formula P).Realize Empty.elim ![p, k₀, x₀])
    (helt : eltFormula.Realize Empty.elim ![p, m, Nat.pair k₁ x₁]) :
    A.HilbertProves ((prfAritySec3Formula P).substBound
      ![(prefCode p (m + 1) : Language.arithmetic.Term (Empty ⊕ Fin 0)), k₁, x₁]) :=
  hilbertProves_isOrderSigma1_of_nat_of_theoryR hA
    ((isOrderSigma1_prfAritySec3Formula P).substBound _)
    ((nat_models_subst3 (prfAritySec3Formula P) _ _ _).mpr (pref_prfAritySec3Formula_nat hp helt))
/-- Formalized prefix-closure implication for `P.prfFormula` in any theory `A` proving `theoryR`. -/
theorem pref_hilbertProves_prfFormula_imp {P : ArithTheoryPresentation}
    {A : Language.arithmetic.Theory} (hA : ∀ τ ∈ theoryR, A.HilbertProves τ)
    (p m : ℕ) (φ ψ : Language.arithmetic.Sentence) :
    A.HilbertProves (((P.prfFormula.substBound
        ![(encodeSentence φ : Language.arithmetic.Term (Empty ⊕ Fin 0)), p]) ⊓
      (eltFormula.substBound
        ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), m, Nat.pair 0 (encodeSentence ψ)])) ⟹
      (P.prfFormula.substBound
        ![(encodeSentence ψ : Language.arithmetic.Term (Empty ⊕ Fin 0)), prefCode p (m + 1)])) := by
  refine hilbertProves_mono_of_proves hA (theoryR_hilbertProves_of_models fun M _ _ ↦ ?_)
  let _ := zeroOfStructure M; let _ := oneOfStructure M; let _ := addOfStructure M
  let _ := mulOfStructure M; let _ := leOfStructure M; let _ := compatibleArithmeticOfStructure M
  rw [sentence_realize_iff M _ finZeroElim]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_subst2_M,
    realize_subst3_M, realize_natCast_eq_evalNumeral]; rintro ⟨hprf, helt⟩
  simp only [eltFormula, realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
    Term.realize_le, realize_bvar_M, fin_snoc_3, fin_snoc_4, Matrix.cons_val] at helt
  have hpM (a b k : ℕ) : pairFormula.Realize Empty.elim
      ![evalNumeral M a, evalNumeral M b, evalNumeral M k] ↔ Nat.pair a b = k :=
    (iff_of_eq (congrArg (pairFormula.Realize Empty.elim) (evalNumeral_vec3 a b k).symm)).trans
      ((realize_isOrderDelta0_evalNumeral_iff (M := M) isOrderDelta0_pairFormula ![a, b, k]).trans
        (realize_pairFormula_iff a b k))
  obtain ⟨Lm, hLmp, cm, hcmp, ⟨hpm_pair, hm_le⟩, hβm⟩ := helt
  rw [leOfStructure_le_iff, relMap_le_evalNumeral_iff] at hLmp hcmp
  obtain ⟨L₁, _, rfl⟩ := hLmp; obtain ⟨c₁, _, rfl⟩ := hcmp
  have hp_unp : Nat.pair L₁ c₁ = p := (hpM L₁ c₁ p).mp hpm_pair
  rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff] at hm_le
  rw [P.prfFormula_def] at hprf ⊢
  change (bdExLe (&1) _).Realize Empty.elim _ at hprf
  change (bdExLe (&1) _).Realize Empty.elim _
  simp only [realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_bdAllLe, realize_subst3_M, realize_subst4_M, realize_zero, realize_bvar_M,
    fin_snoc_2, fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7, Matrix.cons_val,
    and_assoc] at hprf ⊢
  obtain ⟨Lp, hLpp, cp, hcpp, hpp_pair, ⟨_, _, _⟩, hsteps⟩ := hprf
  rw [leOfStructure_le_iff, relMap_le_evalNumeral_iff] at hLpp hcpp
  obtain ⟨L₀, _, rfl⟩ := hLpp; obtain ⟨c₀, _, rfl⟩ := hcpp
  have hp0_unp : Nat.pair L₀ c₀ = p := (hpM L₀ c₀ p).mp hpp_pair
  obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp (hp0_unp.trans hp_unp.symm)
  have h0_eq : (0 : M) = evalNumeral M 0 := (evalNumeral_zero M).symm
  refine ⟨evalNumeral M m, ?_, evalNumeral M c₀, ?_,
    (hpM m c₀ _).mpr (by simp [prefCode, ← hp0_unp]),
    ⟨evalNumeral M (Nat.pair 0 (encodeSentence ψ)),
      h0_eq.symm ▸ (hpM 0 (encodeSentence ψ) _).mpr rfl, hβm⟩, fun i hi ↦ ?_⟩
  · rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]
    simpa [prefCode, ← hp0_unp] using Nat.left_le_pair m c₀
  · rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]
    simpa [prefCode, ← hp0_unp] using Nat.right_le_pair m c₀
  · rw [leOfStructure_le_iff, relMap_le_evalNumeral_iff] at hi; obtain ⟨i₀, hi₀, rfl⟩ := hi
    exact hsteps (evalNumeral M i₀)
      (by rw [leOfStructure_le_iff, evalNumeral_le_evalNumeral_iff]; exact hi₀.trans hm_le)
/-- Formalized prefix-closure implication in Section 3 argument order `prfSec3Formula P`. -/
theorem pref_hilbertProves_prfSec3Formula_imp {P : ArithTheoryPresentation}
    {A : Language.arithmetic.Theory} (hA : ∀ τ ∈ theoryR, A.HilbertProves τ)
    (p m : ℕ) (φ ψ : Language.arithmetic.Sentence) :
    A.HilbertProves ((((prfSec3Formula P).substBound
        ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), encodeSentence φ]) ⊓
      (eltFormula.substBound
        ![(p : Language.arithmetic.Term (Empty ⊕ Fin 0)), m, Nat.pair 0 (encodeSentence ψ)])) ⟹
      ((prfSec3Formula P).substBound
        ![(prefCode p (m + 1) : Language.arithmetic.Term (Empty ⊕ Fin 0)), encodeSentence ψ])) := by
  have h1 := pref_hilbertProves_prfFormula_imp (P := P) hA p m φ ψ
  refine Theory.hilbertProves_iff_models.mpr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
  have hM := h1.models.realize_sentence M; rw [sentence_realize_iff M _ finZeroElim] at hM ⊢
  simpa only [prfSec3Formula, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_subst2_M, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one] using hM

end Papers.arxiv_2603_09900
