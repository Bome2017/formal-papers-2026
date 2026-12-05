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
public import PaperLib.ModelTheory.SequentialTheory.TheoryR
public import Papers.arxiv_2603_09900.BaseSupport
import Mathlib.ModelTheory.Encoding
import Mathlib.Order.Zorn
import TauCeti.ModelTheory.Semantics
import TauCeti.ModelTheory.Term.Substitution
/-! # Pure vs. Equality Calculi, Local Soundness, and Repaired Completeness
## Source correspondence (`main.tex`, `arXiv:2603.09900v1`)
- Sec 2.2 `\label{prop:local-soundness}` (`L284–286`): `local_soundness_pure`,
  `local_soundness_hilbertProves`.
- Sec 2.2 `\label{thm:snc}` (`L275–280`, `L288–291`) and errata:
  `counterexample_thm_snc_arithmetic_ambient`, `counterexample_pure_constant_free`,
  `valid_withConstantsAndAtom_iff_pureHilbertProves`,
  `valid_withConstantsAndAtom_iff_hilbertProves`,
  `valid_withConstants_iff_pureHilbertProves_of_refutes_atom`,
  `valid_withConstants_iff_hilbertProves_of_refutes_atom`.
- Sec 2.2 Peano specialization (`L294`): `valid_peanoWithEq_withConstants_iff_hilbertProves`,
  `valid_robinsonQWithEq_withConstants_iff_hilbertProves`.
## Formalization notes
Theorem `\label{thm:snc}` omits both the equality-free/atomic-reserve requirement (refuted on
`Language.arithmetic[[ℕ]]` by `counterexample_thm_snc_arithmetic_ambient`) and closed-term
nonemptiness for the pure calculus (refuted by `counterexample_pure_constant_free`). -/
public section
namespace Papers.arxiv_2603_09900
open FirstOrder FirstOrder.Language Cardinal BoundedFormula
universe u v
private abbrev BF (L : Language.{u, v}) (k : ℕ) := L.BoundedFormula Empty k
private abbrev Tm (L : Language.{u, v}) (k : ℕ) := L.Term (Empty ⊕ Fin k)
private abbrev Arith := Language.arithmetic
private abbrev LWC (L : Language.{u, v}) (α : Type*) := L.lhomWithConstants α
private lemma el0 {α : Sort*} (f g : Fin 0 → α) : f = g := funext fun i ↦ i.elim0
/-! ### 1. Multi-Variable Closed-Term Substitution and Pure vs. Equality Calculi -/
variable {L : Language.{u, v}}
/-- Closed-term vector substitution into `ψ : L.BoundedFormula Empty k`. -/
def substClosedVec {k : ℕ} (ψ : L.BoundedFormula Empty k) (σ : Fin k → L.Term Empty) :
    L.Sentence := ψ.substBound (fun i ↦ (σ i).relabel Sum.inl)
/-- Unfolding equation for `substClosedVec`. -/
theorem substClosedVec_def {k : ℕ} (ψ : L.BoundedFormula Empty k) (σ : Fin k → L.Term Empty) :
    substClosedVec ψ σ = ψ.substBound (fun i ↦ (σ i).relabel Sum.inl) := by rfl
/-- `substClosedVec` on `⊥`. -/
@[simp, grind =] theorem substClosedVec_falsum {k : ℕ} (σ : Fin k → L.Term Empty) :
    substClosedVec (⊥ : L.BoundedFormula Empty k) σ = ⊥ := by rfl
/-- `substClosedVec` distributes over `⟹`. -/
@[simp, grind =] theorem substClosedVec_imp {k : ℕ} (φ ψ : L.BoundedFormula Empty k)
    (σ : Fin k → L.Term Empty) :
    substClosedVec (φ ⟹ ψ) σ = (substClosedVec φ σ ⟹ substClosedVec ψ σ) := by rfl
/-- `substClosedVec` commutes with `∼`. -/
@[simp, grind =] theorem substClosedVec_not {k : ℕ} (φ : L.BoundedFormula Empty k)
    (σ : Fin k → L.Term Empty) : substClosedVec (∼φ) σ = ∼(substClosedVec φ σ) := by rfl
/-- `substClosedVec` on a sentence (`k = 0`) is the identity. -/
@[simp, grind =] theorem substClosedVec_zero (φ : L.Sentence) (σ : Fin 0 → L.Term Empty) :
    substClosedVec φ σ = φ := by
  rw [substClosedVec_def, el0 (fun i ↦ (σ i).relabel Sum.inl) _, substBound_id]
/-- `substClosedVec` cancels `BoundedFormula.weakenLast` on `Fin.snoc`. -/
@[simp, grind =] theorem substClosedVec_weakenLast {k : ℕ} (ψ : L.BoundedFormula Empty k)
    (σ : Fin k → L.Term Empty) (t : L.Term Empty) :
    substClosedVec ψ.weakenLast (Fin.snoc σ t) = substClosedVec ψ σ := by
  rw [substClosedVec_def, substClosedVec_def, weakenLast_def, substBound_substBound]; congr 1
  funext i; simp [Term.subst]
/-- `substClosedVec` commutes with `BoundedFormula.substLast`. -/
@[simp, grind =] theorem substClosedVec_substLast {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1))
    (t : L.Term (Empty ⊕ Fin k)) (σ : Fin k → L.Term Empty) :
    substClosedVec (ψ.substLast t) σ = substClosedVec ψ (Fin.snoc σ ((closedTermEquiv L).symm
      (t.subst (Sum.elim (Term.var ∘ Sum.inl) (fun i ↦ (σ i).relabel Sum.inl))))) := by
  rw [substClosedVec_def, substClosedVec_def, substLast_def, substBound_substBound]; congr 1
  exact funext (Fin.lastCases (by simp only [Fin.snoc_last, Function.comp_apply,
    ← closedTermEquiv_apply, Equiv.apply_symm_apply]) fun _ ↦ by simp [Term.subst])
/-- Instantiating `substClosedVec (∀' ψ) σ` at `t` extends `σ`. -/
theorem substClosedVec_all {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1))
    (σ : Fin k → L.Term Empty) (t : L.Term Empty) :
    substClosed (ψ.substBound (Fin.snoc (fun i ↦ ((σ i).relabel Sum.inl).relabel
      (Sum.map id Fin.castSucc)) (&(Fin.last 0)))) t = substClosedVec ψ (Fin.snoc σ t) := by
  rw [substClosed_def, substLast_def, substClosedVec_def, substBound_substBound]; congr 1
  exact funext (Fin.lastCases (by simp only [Fin.snoc_last, Term.subst, Function.comp_apply,
    Sum.elim_inr]) fun _ ↦ by
    simp only [Fin.snoc_castSucc, Term.relabel_eq_subst, Term.subst_subst]; rfl)
private lemma sup_scv_all {B : Base L} {k : ℕ} (ψ : BF L (k + 1)) (σ : Fin k → L.Term Empty) :
    Supports B (substClosedVec (∀' ψ) σ) ↔ ∀ t, Supports B (substClosedVec ψ (Fin.snoc σ t)) :=
  (supports_all_iff (φ := _)).trans (forall_congr' fun _ ↦ by rw [← substClosedVec_all]; rfl)
/-- Pure first-order logical axiom schemas, without equality axioms or `allNonempty`. -/
inductive IsPureLogicalAxiom {L : Language.{u, v}} : ∀ {k : ℕ}, L.BoundedFormula Empty k → Prop
  | propK {k : ℕ} (φ ψ : L.BoundedFormula Empty k) : IsPureLogicalAxiom (φ ⟹ ψ ⟹ φ)
  | propS {k : ℕ} (φ ψ χ : L.BoundedFormula Empty k) :
      IsPureLogicalAxiom ((φ ⟹ ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ φ ⟹ χ)
  | propDN {k : ℕ} (φ : L.BoundedFormula Empty k) : IsPureLogicalAxiom (∼∼φ ⟹ φ)
  | allDist {k : ℕ} (φ ψ : L.BoundedFormula Empty (k + 1)) :
      IsPureLogicalAxiom ((∀' (φ ⟹ ψ)) ⟹ (∀' φ) ⟹ ∀' ψ)
  | allVac {k : ℕ} (φ : L.BoundedFormula Empty k) : IsPureLogicalAxiom (φ ⟹ ∀' φ.weakenLast)
  | allInst {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) (t : L.Term (Empty ⊕ Fin k)) :
      IsPureLogicalAxiom ((∀' φ) ⟹ φ.substLast t)
/-- Pure first-order Hilbert provability over `Γ : L.Theory`. -/
inductive PureHilbertProves {L : Language.{u, v}} (Γ : L.Theory) :
    ∀ {k : ℕ}, L.BoundedFormula Empty k → Prop
  | ax {σ : L.Sentence} (h : σ ∈ Γ) : PureHilbertProves Γ σ
  | logicAx {k : ℕ} {φ : L.BoundedFormula Empty k} (h : IsPureLogicalAxiom φ) :
      PureHilbertProves Γ φ
  | mp {k : ℕ} {φ ψ : L.BoundedFormula Empty k} :
      PureHilbertProves Γ (φ ⟹ ψ) → PureHilbertProves Γ φ → PureHilbertProves Γ ψ
  | gen {k : ℕ} {φ : L.BoundedFormula Empty (k + 1)} :
      PureHilbertProves Γ φ → PureHilbertProves Γ (∀' φ)
  | weaken {k : ℕ} {φ : L.BoundedFormula Empty k} :
      PureHilbertProves Γ φ → PureHilbertProves Γ φ.weakenLast
/-- Pure syntactic consistency: `Γ` does not prove `⊥` in `PureHilbertProves`. -/
def IsPureConsistent {L : Language.{u, v}} (Γ : L.Theory) : Prop :=
  ¬ PureHilbertProves Γ (⊥ : L.Sentence)
/-- Unfolding equation for `IsPureConsistent`. -/
theorem isPureConsistent_def {L : Language.{u, v}} (Γ : L.Theory) :
    IsPureConsistent Γ = ¬ PureHilbertProves Γ (⊥ : L.Sentence) := by rfl
/-- Characterization of `IsPureConsistent`. -/
@[simp, grind =] theorem isPureConsistent_iff {L : Language.{u, v}} {Γ : L.Theory} :
    IsPureConsistent Γ ↔ ¬ PureHilbertProves Γ (⊥ : L.Sentence) := by rfl
private abbrev PHP := @PureHilbertProves
private abbrev IPC := @IsPureConsistent
private lemma onBF_sb {L₁ L₂ : Language} (g : L₁ →ᴸ L₂) {α n m} (φ : L₁.BoundedFormula α n)
    (σ : Fin n → L₁.Term (α ⊕ Fin m)) : g.onBoundedFormula (φ.substBound σ) =
      (g.onBoundedFormula φ).substBound (fun i ↦ g.onTerm (σ i)) := by
  have hc {l p} (τ : Fin l → L₁.Term (α ⊕ Fin p)) :
      (fun x ↦ g.onTerm (Sum.elim (Term.var ∘ Sum.inl) τ x)) =
        Sum.elim (Term.var ∘ Sum.inl) (fun i ↦ g.onTerm (τ i)) := by ext (_ | _) <;> rfl
  induction φ generalizing m with
  | falsum => rfl | imp _ _ i₁ i₂ => change _ ⟹ _ = _; rw [i₁, i₂]; rfl
  | equal _ _ => change _ =' _ = _; simp only [LHom.onTerm_subst, hc]; rfl
  | rel _ _ =>
    change BoundedFormula.rel (g.onRelation _) (fun _ ↦ g.onTerm _) = _
    simp only [LHom.onTerm_subst, hc]; rfl
  | all _ ih => change ∀' _ = ∀' _; rw [ih]; congr 2; exact funext (Fin.lastCases
      (by simp [LHom.onTerm]) fun _ ↦ by simp [Fin.snoc_castSucc, LHom.onTerm_relabel])
private lemma onBF_sl {L₁ L₂ : Language} (g : L₁ →ᴸ L₂) {m} (φ : BF L₁ (m + 1)) (t : Tm L₁ m) :
    g.onBoundedFormula (φ.substLast t) = (g.onBoundedFormula φ).substLast (g.onTerm t) := by
  rw [substLast_def, substLast_def, onBF_sb]; congr 1
  exact funext (Fin.lastCases (by simp) fun _ ↦ by simp [LHom.onTerm])
namespace PureHilbertProves
variable {Γ Γ' : L.Theory} {k : ℕ}
/-- Monotonicity of `PureHilbertProves` under theory inclusion. -/
theorem mono (hsub : Γ ⊆ Γ') {φ : L.BoundedFormula Empty k} (h : PureHilbertProves Γ φ) :
    PureHilbertProves Γ' φ := by
  induction h with
  | ax hσ => exact .ax (hsub hσ) | logicAx h => exact .logicAx h
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | gen _ ih => exact .gen ih | weaken _ ih => exact .weaken ih
/-- Language-homomorphism functoriality for `PureHilbertProves`. -/
theorem onLHom {L' : Language} (g : L →ᴸ L') {φ : L.BoundedFormula Empty k}
    (h : PureHilbertProves Γ φ) : PureHilbertProves (g.onTheory Γ) (g.onBoundedFormula φ) := by
  have hw {m} (ψ : BF L m) : g.onBoundedFormula ψ.weakenLast = (g.onBoundedFormula ψ).weakenLast
    := by simpa [weakenLast_def, LHom.onTerm] using onBF_sb g ψ fun i ↦ &(Fin.castSucc i)
  induction h with
  | ax hσ => exact .ax ⟨_, hσ, rfl⟩ | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | gen _ ih => exact .gen ih
  | weaken _ ih => rw [hw]; exact .weaken ih
  | logicAx hl => refine .logicAx ?_; cases hl with
    | allVac _ => simpa [LHom.onBoundedFormula, hw] using .allVac _
    | allInst _ _ => simpa [LHom.onBoundedFormula, onBF_sl] using .allInst _ _ | _ => constructor
/-- Identity tautology `φ ⟹ φ` in `PureHilbertProves`. -/
theorem id (φ : L.BoundedFormula Empty k) : PureHilbertProves Γ (φ ⟹ φ) :=
  .mp (.mp (.logicAx (.propS φ _ φ)) (.logicAx (.propK φ (φ ⟹ φ)))) (.logicAx (.propK φ φ))
/-- Implication transitivity in `PureHilbertProves`. -/
theorem imp_trans {φ ψ χ : L.BoundedFormula Empty k} (h₁ : PureHilbertProves Γ (φ ⟹ ψ))
    (h₂ : PureHilbertProves Γ (ψ ⟹ χ)) : PureHilbertProves Γ (φ ⟹ χ) :=
  .mp (.mp (.logicAx (.propS φ ψ χ)) (.mp (.logicAx (.propK (ψ ⟹ χ) φ)) h₂)) h₁
private theorem imp_swap (φ ψ χ : BF L k) : PHP Γ ((φ ⟹ ψ ⟹ χ) ⟹ ψ ⟹ φ ⟹ χ) :=
  .mp (.mp (.logicAx (.propS _ _ _)) (imp_trans (.logicAx (.propS φ ψ χ)) (imp_trans
    (.logicAx (.propK _ _)) (.logicAx (.propS ψ (φ ⟹ ψ) (φ ⟹ χ))))))
    (.mp (.logicAx (.propK _ _)) (.logicAx (.propK ψ φ)))
/-- Ex falso quodlibet `⊥ ⟹ φ` in `PureHilbertProves`. -/
theorem efq (φ : L.BoundedFormula Empty k) : PureHilbertProves Γ (⊥ ⟹ φ) :=
  imp_trans (.logicAx (.propK ⊥ (∼φ))) (.logicAx (.propDN φ))
/-- Contraposition in `PureHilbertProves`. -/
theorem contrapose {φ ψ : L.BoundedFormula Empty k} (h : PureHilbertProves Γ (φ ⟹ ψ)) :
    PureHilbertProves Γ (∼ψ ⟹ ∼φ) :=
  .mp (.mp (imp_swap _ _ _) (imp_trans (.logicAx (.propK _ φ)) (.logicAx (.propS φ ψ ⊥)))) h
/-- Existential introduction in `PureHilbertProves`. -/
theorem ex_intro {φ : L.BoundedFormula Empty (k + 1)} (t : L.Term (Empty ⊕ Fin k))
    (h : PureHilbertProves Γ (φ.substLast t)) : PureHilbertProves Γ (∃' φ) :=
  .mp (.mp (imp_swap (∀' ∼φ) (φ.substLast t) ⊥) (.logicAx (.allInst (∼φ) t))) h
private def wkIt (σ : L.Sentence) : ∀ m : ℕ, BF L m | 0 => σ | m + 1 => (wkIt σ m).weakenLast
/-- Deduction theorem for `PureHilbertProves`. -/
theorem deduction {σ τ : L.Sentence} (h : PureHilbertProves (insert σ Γ) τ) :
    PureHilbertProves Γ (σ ⟹ τ) := by
  have aux {k} {φ : BF L k} (hp : PHP (insert σ Γ) φ) : PHP Γ (wkIt σ k ⟹ φ) := by
    induction hp with
    | @ax τ hτ => exact hτ.elim (· ▸ id τ) (.mp (.logicAx (.propK _ _)) ∘ .ax)
    | logicAx h => exact .mp (.logicAx (.propK _ _)) (.logicAx h) | weaken _ ih => exact .weaken ih
    | mp _ _ i₁ i₂ => exact .mp (.mp (.logicAx (.propS _ _ _)) i₁) i₂
    | gen _ ih => exact imp_trans (.logicAx (.allVac _)) (.mp (.logicAx (.allDist _ _)) (.gen ih))
  exact aux h
/-- Biconditional form of the deduction theorem for `PureHilbertProves`. -/
theorem deduction_iff {σ τ : L.Sentence} :
    PureHilbertProves (insert σ Γ) τ ↔ PureHilbertProves Γ (σ ⟹ τ) :=
  ⟨deduction, fun h ↦ .mp (h.mono (Set.subset_insert σ Γ)) (.ax (Set.mem_insert σ Γ))⟩
end PureHilbertProves
/-- Syntactic compactness for `PureHilbertProves`. -/
theorem pureHilbertProves_iff_exists_finset_subset {L : Language.{u, v}} {Γ : L.Theory} {k : ℕ}
    {φ : L.BoundedFormula Empty k} : PureHilbertProves Γ φ ↔
      ∃ Δ : Finset L.Sentence, (Δ : L.Theory) ⊆ Γ ∧ PureHilbertProves (Δ : L.Theory) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hΔ, hp⟩ ↦ hp.mono hΔ⟩; induction h with
  | ax hσ => exact ⟨{_}, by simpa using hσ, .ax (by simp)⟩
  | logicAx h => exact ⟨∅, by simp, .logicAx h⟩
  | gen _ ih => exact ⟨_, ih.choose_spec.1, .gen ih.choose_spec.2⟩
  | weaken _ ih => exact ⟨_, ih.choose_spec.1, .weaken ih.choose_spec.2⟩
  | mp _ _ i₁ i₂ => exact ⟨i₁.choose ∪ i₂.choose, by simp [i₁.choose_spec.1, i₂.choose_spec.1],
      .mp (i₁.choose_spec.2.mono (by simp)) (i₂.choose_spec.2.mono (by simp))⟩
/-- First-order equality axiom schemas matching `FirstOrder.Language.IsLogicalAxiom`. -/
inductive IsEqualityAxiom {L : Language.{u, v}} : ∀ {k : ℕ}, L.BoundedFormula Empty k → Prop
  | eqRefl {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) : IsEqualityAxiom (t =' t)
  | eqSymm {k : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin k)) : IsEqualityAxiom ((t₁ =' t₂) ⟹ t₂ =' t₁)
  | eqTrans {k : ℕ} (t₁ t₂ t₃ : L.Term (Empty ⊕ Fin k)) :
      IsEqualityAxiom ((t₁ =' t₂) ⟹ (t₂ =' t₃) ⟹ t₁ =' t₃)
  | eqFunc {k n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term (Empty ⊕ Fin k)) :
      IsEqualityAxiom (impOfFin (fun i ↦ ts₁ i =' ts₂ i) (Term.func f ts₁ =' Term.func f ts₂))
  | eqRel {k n : ℕ} (R : L.Relations n) (ts₁ ts₂ : Fin n → L.Term (Empty ⊕ Fin k)) :
      IsEqualityAxiom (impOfFin (fun i ↦ ts₁ i =' ts₂ i)
        (BoundedFormula.rel R ts₁ ⟹ BoundedFormula.rel R ts₂))
/-- Theory of the universal closures of all equality axiom schemas over `L`. -/
def equalityTheory (L : Language.{u, v}) : L.Theory :=
  { σ : L.Sentence | ∃ (k : ℕ) (φ : L.BoundedFormula Empty k), IsEqualityAxiom φ ∧ σ = φ.alls }
/-- Unfolding equation for `equalityTheory`. -/
theorem equalityTheory_def (L : Language.{u, v}) : equalityTheory L = { σ : L.Sentence |
    ∃ (k : ℕ) (φ : L.BoundedFormula Empty k), IsEqualityAxiom φ ∧ σ = φ.alls } := by rfl
private abbrev EqTh := @equalityTheory
/-- Equivalence between `PureHilbertProves (Γ ∪ equalityTheory L)` and `Theory.HilbertProves`. -/
theorem pureHilbertProves_union_equalityTheory_iff {L : Language.{u, v}}
    [Nonempty (L.Term Empty)] {Γ : L.Theory} {k : ℕ} {φ : L.BoundedFormula Empty k} :
    PureHilbertProves (Γ ∪ equalityTheory L) φ ↔ Γ.HilbertProves φ := by
  have alls {m} {ψ : BF L m} (h : Γ.HilbertProves ψ) : Γ.HilbertProves ψ.alls := by
    induction m with | zero => exact h | succ _ ih => exact ih (.gen h)
  have ofAlls {m} {ψ : BF L m} (h : PHP (Γ ∪ EqTh L) ψ.alls) : PHP (Γ ∪ EqTh L) ψ := by
    induction m with | zero => exact h | succ m ih =>
      have hs : (ψ.substBound (Fin.snoc (fun i : Fin m ↦ &(Fin.castSucc i).castSucc)
          (&(Fin.last (m + 1))))).substLast (&(Fin.last m)) = ψ := by
        rw [substLast_def, substBound_substBound]; convert substBound_id ψ using 2
        exact funext (Fin.lastCases (by simp [Term.subst]) fun _ ↦ by simp)
      exact hs ▸ .mp (.logicAx (.allInst _ _)) (.weaken (ih h))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | logicAx hl => exact .logicAx (by cases hl <;> constructor)
    | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | gen _ ih => exact .gen ih | weaken _ ih => exact .weaken ih
    | ax hσ => exact hσ.elim .ax fun ⟨_, _, heq, h⟩ ↦
        h ▸ alls (.logicAx (by cases heq <;> constructor))
  · induction h with
    | ax hσ => exact .ax (Or.inl hσ) | mp _ _ i₁ i₂ => exact .mp i₁ i₂
    | gen _ ih => exact .gen ih | weaken _ ih => exact .weaken ih
    | logicAx hl => cases hl with
      | allNonempty ψ =>
        obtain ⟨t₀⟩ := ‹Nonempty (L.Term Empty)›
        simpa [substLast_weakenLast] using PureHilbertProves.logicAx (Γ := Γ ∪ EqTh L)
          (.allInst ψ.weakenLast (t₀.relabel Sum.inl))
      | _ => first
        | exact .logicAx (by constructor) | exact ofAlls (.ax (Or.inr ⟨_, _, by constructor, rfl⟩))
/-- Peano arithmetic `peanoTheory` augmented with `equalityTheory Language.arithmetic`. -/
def peanoWithEq : Language.arithmetic.Theory :=
  FirstOrder.Arithmetic.peanoTheory ∪ equalityTheory Language.arithmetic
/-- Unfolding equation for `peanoWithEq`. -/
theorem peanoWithEq_def : peanoWithEq =
    FirstOrder.Arithmetic.peanoTheory ∪ equalityTheory Language.arithmetic := by rfl
/-- Robinson arithmetic `robinsonQ` augmented with `equalityTheory Language.arithmetic`. -/
def robinsonQWithEq : Language.arithmetic.Theory :=
  FirstOrder.Arithmetic.robinsonQ ∪ equalityTheory Language.arithmetic
/-- Unfolding equation for `robinsonQWithEq`. -/
theorem robinsonQWithEq_def : robinsonQWithEq =
    FirstOrder.Arithmetic.robinsonQ ∪ equalityTheory Language.arithmetic := by rfl
/-! ### 2. Local Soundness for Pure and Equality Hilbert Calculi -/
/-- Open-formula local soundness for `PureHilbertProves`. -/
theorem local_soundness_pure_open {B : Base L} {Γ : L.Theory} (hΓ : ∀ γ ∈ Γ, Supports B γ)
    {k : ℕ} {ψ : L.BoundedFormula Empty k} (hψ : PureHilbertProves Γ ψ) :
    ∀ σ : Fin k → L.Term Empty, Supports B (substClosedVec ψ σ) := by
  induction hψ generalizing B with
  | ax hσ => intro _; rw [substClosedVec_zero]; exact hΓ _ hσ
  | gen _ ih => intro σ; rw [sup_scv_all]; exact fun t ↦ ih hΓ (Fin.snoc σ t)
  | mp _ _ i₁ i₂ => intro σ; exact (substClosedVec_imp _ _ _ ▸ i₁ hΓ σ).mp (i₂ hΓ σ)
  | @weaken m _ _ ih => intro σ; rw [show σ = Fin.snoc (fun i ↦ σ i.castSucc) (σ (Fin.last m)) from
      funext (Fin.lastCases (by simp) fun _ ↦ by simp), substClosedVec_weakenLast]; exact ih hΓ _
  | logicAx hl => intro σ; cases hl with
    | propK _ _ =>
      simpa [substClosedVec_imp, supports_imp_iff_forall] using fun _ _ h _ hCD _ ↦ h.mono hCD
    | propS _ _ _ => simpa [substClosedVec_imp, supports_imp_iff_forall] using
        fun _ _ h₁ _ hCD h₂ _ hDE hφ ↦ h₁ (hCD.trans hDE) hφ Set.Subset.rfl (h₂ hDE hφ)
    | propDN _ => simpa only [substClosedVec_imp, substClosedVec_not, supports_imp_iff_forall]
        using fun _ _ h ↦ .of_not_not h
    | allDist _ _ => simpa [substClosedVec_imp, supports_imp_iff_forall, sup_scv_all] using
        fun _ _ h₁ _ hCD h₂ t ↦ h₁ t hCD (h₂ t)
    | allVac _ => simpa [substClosedVec_imp, supports_imp_iff_forall, sup_scv_all,
        substClosedVec_weakenLast] using fun _ _ h _ ↦ h
    | allInst _ _ => simpa [substClosedVec_imp, supports_imp_iff_forall, sup_scv_all,
        substClosedVec_substLast] using fun _ _ h ↦ h _
/-- Closed-sentence local soundness for `PureHilbertProves`. -/
theorem local_soundness_pure {B : Base L} {Γ : L.Theory} {φ : L.Sentence}
    (hΓ : ∀ γ ∈ Γ, Supports B γ) (hφ : PureHilbertProves Γ φ) : Supports B φ := by
  simpa only [substClosedVec_zero] using local_soundness_pure_open hΓ hφ finZeroElim
/-- Open-formula local soundness for `Theory.HilbertProves` when `equalityTheory L` holds. -/
theorem local_soundness_hilbertProves_open [Nonempty (L.Term Empty)] {B : Base L} {Γ : L.Theory}
    {k : ℕ} {ψ : L.BoundedFormula Empty k} (hEq : ∀ ε ∈ equalityTheory L, Supports B ε)
    (hΓ : ∀ γ ∈ Γ, Supports B γ) (hψ : Γ.HilbertProves ψ) (σ : Fin k → L.Term Empty) :
    Supports B (substClosedVec ψ σ) :=
  local_soundness_pure_open (Γ := Γ ∪ equalityTheory L) (fun γ h ↦ h.elim (hΓ γ) (hEq γ))
    (pureHilbertProves_union_equalityTheory_iff.mpr hψ) σ
/-- Closed-sentence local soundness for `Theory.HilbertProves` when `equalityTheory L` holds. -/
theorem local_soundness_hilbertProves [Nonempty (L.Term Empty)] {B : Base L} {Γ : L.Theory}
    {φ : L.Sentence} (hEq : ∀ ε ∈ equalityTheory L, Supports B ε)
    (hΓ : ∀ γ ∈ Γ, Supports B γ) (hφ : Γ.HilbertProves φ) : Supports B φ := by
  simpa only [substClosedVec_zero] using local_soundness_hilbertProves_open hEq hΓ hφ finZeroElim
/-! ### 3. Counterexamples to Unconditional Ambient Completeness -/
/-- Consistent arithmetic theory asserting equality axioms and `∀ x y, x = y ∧ x ≤ y`. -/
def trivialCollapseTheory : Language.arithmetic.Theory := equalityTheory Language.arithmetic ∪
  { ∀' ∀' ((&0 =' &1) ⊓ Term.le (L := Language.arithmetic) (&0) (&1)) }
/-- Unfolding equation for `trivialCollapseTheory`. -/
theorem trivialCollapseTheory_def : trivialCollapseTheory = equalityTheory Language.arithmetic ∪
    { ∀' ∀' ((&0 =' &1) ⊓ Term.le (L := Language.arithmetic) (&0) (&1)) } := by rfl
/-- `trivialCollapseTheory` is consistent, leaves closed atoms outside, yet validates `⊥`. -/
theorem counterexample_thm_snc_arithmetic_ambient :
    IsPureConsistent trivialCollapseTheory ∧ trivialCollapseTheory.IsSyntacticallyConsistent ∧
    (∀ i : ℕ, ((Language.arithmetic.con i).term =' (Language.arithmetic.con i).term) ∉
      (Language.arithmetic.lhomWithConstants ℕ).onTheory trivialCollapseTheory) ∧
    Valid ((Language.arithmetic.lhomWithConstants ℕ).onTheory trivialCollapseTheory)
      (⊥ : Language.arithmetic[[ℕ]].Sentence) ∧
    ¬ (Valid ((Language.arithmetic.lhomWithConstants ℕ).onTheory trivialCollapseTheory)
        (⊥ : Language.arithmetic[[ℕ]].Sentence) ↔
      PureHilbertProves trivialCollapseTheory (⊥ : Language.arithmetic.Sentence)) ∧
    ¬ (Valid ((Language.arithmetic.lhomWithConstants ℕ).onTheory trivialCollapseTheory)
        (⊥ : Language.arithmetic[[ℕ]].Sentence) ↔
      trivialCollapseTheory.HilbertProves (⊥ : Language.arithmetic.Sentence)) := by
  let ι := LWC Arith ℕ
  let : Arith.Structure PUnit.{1} := { funMap := fun _ _ ↦ .unit, RelMap := fun _ _ ↦ True }
  have : PUnit.{1} ⊨ trivialCollapseTheory := by
    rw [trivialCollapseTheory_def, Theory.model_iff]; rintro σ (⟨_, _, heq, rfl⟩ | rfl)
    · rw [Sentence.realize_alls]; intro _; cases heq with
      | eqRel _ _ _ => rw [realize_impOfFin]; intro _ _; trivial
      | _ => simp [realize_bdEqual, realize_imp, realize_impOfFin]
    · simp [Sentence.Realize, Formula.Realize]
  have hconsH : trivialCollapseTheory.IsSyntacticallyConsistent :=
    (Theory.Model.isSatisfiable (T := trivialCollapseTheory) PUnit.{1}).isSyntacticallyConsistent
  have hconsP : IPC trivialCollapseTheory := fun hb ↦ have : Nonempty (Arith.Term Empty) := ⟨0⟩
    hconsH (pureHilbertProves_union_equalityTheory_iff.mp (hb.mono Set.subset_union_left))
  have hunused i : ((Arith.con i).term =' (Arith.con i).term) ∉
      ι.onTheory trivialCollapseTheory := by
    rintro ⟨σ, _, heq⟩; cases σ with
    | equal t₁ _ => cases t₁ with
      | var _ => simp [ι, LHom.onSentence, LHom.onFormula, Term.bdEqual, Constants.term] at heq
      | func _ _ =>
        simp only [ι, LHom.onSentence, LHom.onFormula, LHom.onBoundedFormula, Term.bdEqual,
          LHom.onTerm, Language.con, Constants.term, BoundedFormula.equal.injEq] at heq
        nomatch heq.1
    | _ => nomatch heq
  have hvalid : Valid (ι.onTheory trivialCollapseTheory) (⊥ : Arith[[ℕ]].Sentence) := by
    rw [valid_iff]; intro B hB; let Rle : Arith[[ℕ]].Relations 2 := .inl (.inr .le)
    let ψ₂ : BF Arith[[ℕ]] 2 := ((&0 : Arith[[ℕ]].Term _) =' &1) ⊓ .rel Rle ![&0, &1]
    have hcoll : Supports B (substClosedVec (∀' ∀' ψ₂) finZeroElim) := by
      have h0 := hB _ ⟨_, Or.inr rfl, rfl⟩; rw [substClosedVec_zero]
      rwa [show ι.onSentence (∀' ∀' ((&0 =' &1) ⊓ Term.le (L := Arith) (&0) (&1))) = ∀' ∀' ψ₂ by
        change ∀' ∀' (∼(ι.onBoundedFormula (&0 =' &1) ⟹
          ∼(ι.onBoundedFormula (Term.le (&0) (&1))))) = _
        congr 5; change BoundedFormula.rel Rle _ = _; congr 1; funext j; fin_cases j <;> rfl] at h0
    have hinst (s₁ s₂ : Arith[[ℕ]].Term Empty) :
        Supports B (s₁.relabel Sum.inl =' s₂.relabel Sum.inl) ∧
          Supports B (BoundedFormula.rel Rle ![s₁.relabel Sum.inl, s₂.relabel Sum.inl]) := by
      have h2 := (sup_scv_all ψ₂ (Fin.snoc finZeroElim s₁)).mp
        ((sup_scv_all (∀' ψ₂) finZeroElim).mp hcoll s₁) s₂
      rwa [show substClosedVec ψ₂ (Fin.snoc (Fin.snoc finZeroElim s₁) s₂) =
          ((s₁.relabel Sum.inl =' s₂.relabel Sum.inl) ⊓
            BoundedFormula.rel Rle ![s₁.relabel Sum.inl, s₂.relabel Sum.inl]) by
        rw [substClosedVec_def]; change (_ ⊓ BoundedFormula.rel Rle (fun j ↦ (![&0, &1] j).subst _))
          = _; congr 2; funext j; fin_cases j <;> rfl, supports_inf_iff] at h2
    have hre (t : Tm Arith[[ℕ]] 0) : ((closedTermEquiv _).symm t).relabel Sum.inl = t :=
      (closedTermEquiv_apply _).symm.trans (Equiv.apply_symm_apply _ t)
    rw [supports_bot_iff_forall_atom]; rintro ⟨φ, hφ⟩; cases hφ with
    | equal t₁ t₂ =>
      simpa only [hre] using (hinst ((closedTermEquiv _).symm t₁) ((closedTermEquiv _).symm t₂)).1
    | rel R ts =>
      rcases R with (e | R) | e; · exact e.elim
      · cases R; rw [show ts = ![ts 0, ts 1] from funext fun i ↦ by fin_cases i <;> rfl]
        have h2 := (hinst ((closedTermEquiv _).symm (ts 0)) ((closedTermEquiv _).symm (ts 1))).2
        rwa [hre, hre] at h2
      · exact e.elim
  exact ⟨hconsP, hconsH, hunused, hvalid, (hconsP <| ·.mp hvalid), (hconsH <| ·.mp hvalid)⟩
/-- Polymorphic relation family containing a single `0`-ary symbol `atom`. -/
inductive FreshPropRel (w : Type*) : ℕ → Type _ | atom : FreshPropRel w 0
/-- Purely relational constant-free language containing a single `0`-ary relation symbol. -/
def freshPropLang (w : Type*) : Language :=
  { Functions := fun _ ↦ PEmpty, Relations := FreshPropRel w }
/-- Ambient expansion of `L` adjoining constants `α` and one fresh `0`-ary relation symbol. -/
abbrev withConstantsAndAtom (L : Language.{u, v}) (α : Type (max u v)) : Language.{max u v, v} :=
  Language.sum (L.withConstants α)
    { Functions := fun _ ↦ PEmpty.{max u v + 1}, Relations := FreshPropRel (ULift.{v} Unit) }
/-- Canonical symbol-injective language homomorphism `L →ᴸ withConstantsAndAtom L α`. -/
def lhomWithConstantsAndAtom (L : Language.{u, v}) (α : Type (max u v)) :
    L →ᴸ withConstantsAndAtom L α :=
  (LHom.sumInl : L[[α]] →ᴸ withConstantsAndAtom L α).comp (L.lhomWithConstants α)
/-- `lhomWithConstantsAndAtom` is injective on function and relation symbols. -/
theorem lhomWithConstantsAndAtom_injective (L : Language.{u, v}) (α : Type (max u v)) :
    (lhomWithConstantsAndAtom L α).Injective where
  onFunction hf :=
    (lhomWithConstants_injective L α).onFunction (LHom.sumInl_injective.onFunction hf)
  onRelation hr :=
    (lhomWithConstants_injective L α).onRelation (LHom.sumInl_injective.onRelation hr)
/-- The fresh closed `0`-ary atomic sentence in `withConstantsAndAtom L α`. -/
def freshPropAtom (L : Language.{u, v}) (α : Type (max u v)) :
    (withConstantsAndAtom L α).Sentence := BoundedFormula.rel (L := withConstantsAndAtom L α)
  (Sum.inr (FreshPropRel.atom (w := ULift.{v} Unit))) finZeroElim
/-- Over `freshPropLang Unit`, `{∀' ⊥}` is consistent yet validates `⊥` with constants. -/
theorem counterexample_pure_constant_free :
    IsPureConsistent
      ({(∀' (⊥ : (freshPropLang Unit).BoundedFormula Empty 1))} : (freshPropLang Unit).Theory) ∧
    Valid ((lhomWithConstantsAndAtom (freshPropLang Unit) ℕ).onTheory
      {(∀' (⊥ : (freshPropLang Unit).BoundedFormula Empty 1))})
      ((lhomWithConstantsAndAtom (freshPropLang Unit) ℕ).onSentence
        (⊥ : (freshPropLang Unit).Sentence)) := by
  have hnbot : ¬ Supports (∅ : Base (freshPropLang Unit)) (⊥ : (freshPropLang Unit).Sentence) :=
    fun h ↦ not_baseDerives_empty ⟨BoundedFormula.rel FreshPropRel.atom finZeroElim, .rel _ _⟩
      (supports_bot_iff.mp h _)
  refine ⟨fun hp ↦ hnbot (local_soundness_pure (fun γ hγ ↦ by
    rw [Set.mem_singleton_iff.mp hγ]; exact supports_all_iff.mpr fun t ↦ by
      induction t with | var e => exact e.elim | func f _ => exact f.elim) hp), ?_⟩
  rw [valid_iff]; intro B hB; have hinst := (supports_all_iff.mp (hB _ ⟨_, rfl, rfl⟩))
    (Term.func (Sum.inl (Sum.inr (0 : ℕ)) :
      (withConstantsAndAtom (freshPropLang Unit) ℕ).Functions 0) Fin.elim0)
  rwa [substClosed_def, show (lhomWithConstantsAndAtom (freshPropLang Unit) ℕ).onBoundedFormula
    (⊥ : (freshPropLang Unit).BoundedFormula Empty 1) = ⊥ from rfl, substLast_falsum] at hinst
/-! ### 4. Ambient Constants-and-Atom Expansion and Repaired Completeness -/
section HenkinPriv
open PureHilbertProves (imp_trans efq contrapose deduction)
variable {L : Language.{u, v}}
private def cNotInT {α : Type (max u v)} (c₀ : α) {k : ℕ} : Tm L[[α]] k → Prop
  | .var _ => True | .func (.inl _) ts => ∀ j, cNotInT c₀ (ts j)
  | @Term.func _ _ 0 (.inr c) _ => c ≠ c₀ | @Term.func _ _ (_ + 1) (.inr f) _ => f.elim
private def cNotIn {α : Type (max u v)} (c₀ : α) : ∀ {k : ℕ}, BF L[[α]] k → Prop
  | _, .falsum => True | _, .equal t₁ t₂ => cNotInT c₀ t₁ ∧ cNotInT c₀ t₂
  | _, .rel _ ts => ∀ j, cNotInT c₀ (ts j)
  | _, .imp φ ψ => cNotIn c₀ φ ∧ cNotIn c₀ ψ | _, .all φ => cNotIn c₀ φ
private def rT {α : Type (max u v)} [DecidableEq α] (c₀ : α) {k : ℕ} :
    Tm L[[α]] k → Tm L[[α]] (k + 1)
  | .var (.inl e) => e.elim | .var (.inr i) => &(Fin.succ i)
  | .func (.inl f) ts => .func (.inl f) fun j ↦ rT c₀ (ts j)
  | @Term.func _ _ n (.inr f) _ => match n, f with
    | 0, (c : α) => if c = c₀ then &0 else (L.con c).term | _ + 1, f => f.elim
private def rF {α : Type (max u v)} [DecidableEq α] (c₀ : α) :
    ∀ {k : ℕ}, BF L[[α]] k → BF L[[α]] (k + 1)
  | _, .falsum => .falsum | _, .equal t₁ t₂ => .equal (rT c₀ t₁) (rT c₀ t₂)
  | _, .rel (.inl R) ts => .rel (.inl R) fun j ↦ rT c₀ (ts j) | _, .rel (.inr R) _ => R.elim
  | _, .imp φ ψ => rF c₀ φ ⟹ rF c₀ ψ | _, .all φ => ∀' rF c₀ φ
private lemma rT_sub {α : Type (max u v)} [DecidableEq α] (c₀ : α) {n m} (t : Tm L[[α]] n)
    (σ : Fin n → Tm L[[α]] m) : rT c₀ (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) =
    (rT c₀ t).subst (Sum.elim (Term.var ∘ Sum.inl) (Fin.cons (&0) fun i ↦ rT c₀ (σ i))) := by
  induction t with
  | var x => cases x with | inl e => exact e.elim | inr _ => rfl
  | @func l fn ts ih => cases fn with | inl _ => simp only [Term.subst, rT, ih] | inr c =>
    cases l with | succ _ => exact c.elim | zero =>
      change α at c; obtain rfl : ts = Fin.elim0 := el0 _ _
      have hc {p q} (τ : Empty ⊕ Fin p → Tm L[[α]] q) :
          ((L.con c).term : Tm L[[α]] p).subst τ = (L.con c).term := by
        simp only [Language.con, Constants.term, Term.subst]; congr 1; exact el0 _ _
      change rT c₀ (((L.con c).term : Tm L[[α]] n).subst _) =
        (rT c₀ ((L.con c).term : Tm L[[α]] n)).subst _
      rw [hc, show rT c₀ ((L.con c).term : Tm L[[α]] n) = if c = c₀ then &0 else (L.con c).term
        from rfl, show rT c₀ ((L.con c).term : Tm L[[α]] m) = if c = c₀ then &0 else
        (L.con c).term from rfl]; split_ifs <;> [rfl; exact (hc _).symm]
private lemma rF_sb {α : Type (max u v)} [DecidableEq α] (c₀ : α) {n m} (φ : BF L[[α]] n)
    (σ : Fin n → Tm L[[α]] m) : rF c₀ (φ.substBound σ) =
    (rF c₀ φ).substBound (Fin.cons (&0) fun i ↦ rT c₀ (σ i)) := by
  have hr {k} (t : Tm L[[α]] k) : rT c₀ (t.relabel (Sum.map id Fin.castSucc)) =
      (rT c₀ t).relabel (Sum.map id Fin.castSucc) := by
    rw [Term.relabel_eq_subst, Term.relabel_eq_subst, show (Term.var ∘ Sum.map id Fin.castSucc :
        Empty ⊕ Fin k → _) = Sum.elim (Term.var ∘ Sum.inl) fun i ↦ &(Fin.castSucc i) from by
      ext (_ | _) <;> rfl, rT_sub]; congr 1
    ext (_ | i) <;> [rfl; exact Fin.cases rfl (fun _ ↦ rfl) i]
  induction φ generalizing m with
  | falsum => rfl | imp _ _ i₁ i₂ => change rF c₀ _ ⟹ _ = _; rw [i₁, i₂]; rfl
  | equal _ _ => change _ =' _ = _; simp only [rT_sub]; rfl
  | rel R _ => cases R with | inr R => exact R.elim | inl _ =>
    change BoundedFormula.rel (L := L[[α]]) (.inl _) _ = _; simp only [rT_sub]; rfl
  | all _ ih => change ∀' _ = ∀' _; rw [ih]; congr 2; exact funext (Fin.cases rfl
      (Fin.lastCases (by simp [rT]) fun r ↦ by rw [Fin.cons_succ, Fin.snoc_castSucc,
        show (Fin.castSucc r).succ = Fin.castSucc r.succ from rfl, Fin.snoc_castSucc,
        Fin.cons_succ, hr]))
private lemma rF_nmem {α : Type (max u v)} [DecidableEq α] {c₀ : α} {k} {φ : BF L[[α]] k}
    (h : cNotIn c₀ φ) : rF c₀ φ = φ.substBound (fun i : Fin k ↦ &(Fin.succ i)) := by
  have ht {l} (t : Tm L[[α]] l) (ht : cNotInT c₀ t) :
      rT c₀ t = t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i : Fin l ↦ &(Fin.succ i)) := by
    induction t with
    | var x => cases x with | inl e => exact e.elim | inr _ => rfl
    | @func n fn ts ih => cases fn with
      | inl _ => simp only [Term.subst, rT]; congr 1; exact funext fun i ↦ ih i (ht i)
      | inr c => cases n with | succ _ => exact c.elim | zero =>
        change α at c; obtain rfl : ts = Fin.elim0 := el0 _ _
        change (if c = c₀ then &0 else (L.con c).term) = _; split_ifs with he
        · exact (ht he).elim
        · simp only [Language.con, Constants.term, Term.subst]; congr 1; exact el0 _ _
  induction φ with
  | falsum => rfl | equal _ _ => change _ =' _ = _; rw [ht _ h.1, ht _ h.2]; rfl
  | imp _ _ i₁ i₂ => change rF c₀ _ ⟹ _ = _; rw [i₁ h.1, i₂ h.2]; rfl
  | rel R _ => cases R with | inr R => exact R.elim | inl _ =>
    change BoundedFormula.rel (L := L[[α]]) (.inl _) _ = _; exact congrArg _ <| funext (ht _ <| h ·)
  | all _ ih => change ∀' _ = ∀' _; rw [ih h]; congr 2
                exact funext (Fin.lastCases (by simp) fun _ ↦ by simp [Term.relabel])
private lemma ipc_henk {α : Type (max u v)} [Nonempty α] {T : L[[α]].Theory}
    {c₀ : α} {φ : BF L[[α]] 1} (hc : IPC T) (hT : ∀ σ ∈ T, cNotIn c₀ σ) (hφ : cNotIn c₀ φ) :
    IPC (insert ((∃' φ) ⟹ φ.substLast (L.con c₀).term) T) := by
  classical
  intro hbot
  have sl {m} (ψ : BF L[[α]] (m + 1)) (t : Tm L[[α]] m) :
      rF c₀ (ψ.substLast t) = (rF c₀ ψ).substLast (rT c₀ t) := by
    rw [substLast_def, substLast_def, rF_sb]; congr 1; exact funext (Fin.cases rfl (Fin.lastCases
      (by simp) fun r ↦ by rw [Fin.cons_succ, Fin.snoc_castSucc, show (Fin.castSucc r).succ =
        Fin.castSucc r.succ from rfl, Fin.snoc_castSucc]; rfl))
  have wk {m} (ψ : BF L[[α]] m) : rF c₀ ψ.weakenLast = (rF c₀ ψ).weakenLast := by
    rw [weakenLast_def, weakenLast_def, rF_sb]; congr 1; exact funext (Fin.cases rfl fun _ ↦ rfl)
  have hp {k} {ψ : BF L[[α]] k} (h : PHP T ψ) : PHP T (rF c₀ ψ) := by
    induction h with
    | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | gen _ ih => exact .gen ih
    | weaken _ ih => rw [wk]; exact .weaken ih
    | @ax σ hσ => rw [show rF c₀ σ = σ.weakenLast from by
        rw [rF_nmem (hT _ hσ), weakenLast_def]; congr 1; exact el0 _ _]; exact .weaken (.ax hσ)
    | logicAx hl => refine .logicAx ?_; cases hl with
      | allVac _ => rw [rF, rF, wk]; exact .allVac _
      | allInst _ _ => rw [rF, rF, sl]; exact .allInst _ _ | _ => constructor
  have hs : PHP T (((∃' φ).weakenLast ⟹ φ) ⟹ ⊥) := by
    have helim := hp (deduction hbot)
    have hsub : rF c₀ (φ.substLast (L.con c₀).term) = φ := by
      rw [sl, rF_nmem hφ, substLast_def, substBound_substBound, show rT c₀ ((L.con c₀).term :
        Tm L[[α]] 0) = &0 from ite_eq_left_iff.mpr (absurd rfl)]
      convert substBound_id φ using 2; funext i; fin_cases i; rfl
    have hex : rF c₀ (∃' φ) = (∃' φ).weakenLast := by
      change ∼(∀' ∼(rF c₀ φ)) = _; rw [rF_nmem hφ, weakenLast_def]
      congr 4; funext i; fin_cases i; rfl
    change PHP T ((rF c₀ (∃' φ) ⟹ rF c₀ (φ.substLast (L.con c₀).term)) ⟹ ⊥) at helim
    rwa [hex, hsub] at helim
  have ha0 : PHP T ((∀' (⊥ : BF L[[α]] 1)) ⟹ ⊥) := by
    simpa [substLast_falsum] using PureHilbertProves.logicAx
      (.allInst (⊥ : BF L[[α]] 1) (L.con (Classical.arbitrary α)).term)
  exact hc (.mp ha0 (.gen (.mp (.mp (.logicAx (.propDN _)) (imp_trans (.mp (.logicAx (.propS _ ⊥ φ))
    (.mp (.logicAx (.propK _ _)) (efq φ))) hs))
    (.weaken (.gen (imp_trans (.logicAx (.propK φ _)) hs))))))
private lemma cNotIn_sb {α : Type (max u v)} {c₀ : α} {n m} {χ : BF L[[α]] n}
    {σ : Fin n → Tm L[[α]] m} (hχ : cNotIn c₀ χ) (hσ : ∀ i, cNotInT c₀ (σ i)) :
    cNotIn c₀ (χ.substBound σ) := by
  have hts {n m} {t : Tm L[[α]] n} {τ : Fin n → Tm L[[α]] m} (ht : cNotInT c₀ t)
      (hτ : ∀ i, cNotInT c₀ (τ i)) : cNotInT c₀ (t.subst (Sum.elim (Term.var ∘ Sum.inl) τ)) := by
    induction t with
    | var x => cases x with | inl e => exact e.elim | inr i => exact hτ i
    | @func l fn _ ih => cases fn with | inl _ => exact fun r ↦ ih r (ht r) | inr c =>
        cases l with | zero => exact ht | succ => exact c.elim
  induction χ generalizing m with
  | falsum => trivial | equal _ _ => exact ⟨hts hχ.1 hσ, hts hχ.2 hσ⟩
  | rel _ _ => exact fun r ↦ hts (hχ r) hσ | imp _ _ i₁ i₂ => exact ⟨i₁ hχ.1 hσ, i₂ hχ.2 hσ⟩
  | all _ ih => refine ih hχ (Fin.lastCases (by simp [cNotInT]) fun j ↦ ?_)
                simpa [Fin.snoc_castSucc, Term.relabel_eq_subst, show (Term.var ∘ Sum.map id
                  Fin.castSucc : Empty ⊕ Fin m → _) = Sum.elim (Term.var ∘ Sum.inl)
                  fun r ↦ &(Fin.castSucc r) from by ext (_ | _) <;> rfl] using
                  hts (hσ j) fun _ ↦ by simp [cNotInT]
private lemma henk_compl_of_cons {Γ : L.Theory} {φ : L.Sentence} (α : Type (max u v))
    (hcard : max ℵ₀ L.card ≤ #α) (hT₀ : IPC ((LWC L α).onTheory (insert (∼φ) Γ))) :
    ∃ M : L[[α]].Theory, (LWC L α).onTheory Γ ⊆ M ∧ ((LWC L α).onSentence (∼φ)) ∈ M ∧ IPC M ∧
      (∀ σ : L[[α]].Sentence, σ ∈ M ∨ ∼σ ∈ M) ∧ ∃ w : BF L[[α]] 1 → α,
        ∀ ψ : BF L[[α]] 1, ((∃' ψ) ⟹ ψ.substLast (L.con (w ψ)).term) ∈ M := by
  classical
  have hα0 : ℵ₀ ≤ #α := (le_max_left _ _).trans hcard
  have : Nonempty α := by_contra fun h ↦ by
    have := not_nonempty_iff.mp h; rw [Cardinal.mk_eq_zero] at hα0
    exact absurd hα0 (not_le_of_gt Cardinal.aleph0_pos)
  obtain ⟨eF⟩ : #(BF L[[α]] 1) ≤ #α := by
    refine (mk_le_of_injective (f := fun ψ ↦ ⟨1, ψ⟩) fun _ _ h ↦ by cases h; rfl).trans
      ((BoundedFormula.card_le (L := L[[α]]) (α := Empty)).trans ?_)
    rw [mk_empty, lift_zero, zero_add, lift_uzero, card_withConstants, lift_id, lift_id]
    exact max_le hα0 (add_le_of_le hα0 ((le_max_right _ _).trans hcard) le_rfl)
  let T₀ : L[[α]].Theory := (LWC L α).onTheory (insert (∼φ) Γ)
  obtain ⟨_lo, _wf, hord⟩ := Cardinal.exists_ord_eq_type_lt α; let := _lo; let := _wf
  let used (x : α) (f : ∀ y < x, α) : Set α :=
    ⋃ (p : {y : Set.Iio x // ∃ a, eF a = y.1}), insert (f p.1.1 p.1.2) {c | ¬ cNotIn c p.2.choose}
  have hfinC : ∀ {k} (ψ : BF L[[α]] k), {c : α | ¬ cNotIn c ψ}.Finite := by
    have finT {l} (t : Tm L[[α]] l) : {c : α | ¬ cNotInT c t}.Finite := by
      induction t with
      | var _ => simp [cNotInT]
      | @func n fn _ ih =>
        rcases fn with _ | c
        · exact (Set.finite_iUnion ih).subset fun _ hc ↦ by simpa [cNotInT] using hc
        · cases n with | succ => exact c.elim | zero =>
            exact (Set.finite_singleton (c : α)).subset fun x hx ↦
              (by_contra fun hn ↦ hx (Ne.symm hn) : x = c)
    intro k ψ; induction ψ with
    | falsum => simp [cNotIn] | all _ ih => exact ih
    | equal _ _ => exact ((finT _).union (finT _)).subset fun _ h ↦ not_and_or.mp h
    | imp _ _ i₁ i₂ => exact (i₁.union i₂).subset fun _ h ↦ not_and_or.mp h
    | rel _ _ =>
      exact (Set.finite_iUnion fun _ ↦ finT _).subset fun _ hc ↦ by simpa [cNotIn] using hc
  have hpick (x : α) (f : ∀ y < x, α) :
      ∃ c : α, c ∉ used x f ∧ (∀ (hx : ∃ a, eF a = x), cNotIn c hx.choose) := by
    have hiio := Cardinal.mk_Iio_lt x hord
    have hsublt : #{y : Set.Iio x // ∃ a, eF a = y.1} ≤ #(Set.Iio x) :=
      mk_le_of_injective Subtype.val_injective
    let U : Set α := used x f ∪ ⋃ (hx : ∃ a, eF a = x), {c | ¬ cNotIn c hx.choose}
    have hU : #U < #α := by
      refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hα0 ?_
        ((Set.finite_iUnion fun _ ↦ hfinC _).lt_aleph0.trans_le hα0))
      by_cases hax : #α = ℵ₀
      · have : Finite {y : Set.Iio x // ∃ a, eF a = y.1} :=
          Cardinal.lt_aleph0_iff_finite.mp (hsublt.trans_lt (hax ▸ hiio))
        exact hax ▸ (Set.finite_iUnion fun _ ↦ (hfinC _).insert _).lt_aleph0
      · exact (Cardinal.mk_iUnion_le _).trans_lt ((mul_le_mul' hsublt (ciSup_le' fun _ ↦
          ((hfinC _).insert _).lt_aleph0.le)).trans_lt
            (Cardinal.mul_lt_of_lt hα0 hiio (lt_of_le_of_ne hα0 (Ne.symm hax))))
    by_contra hall; push Not at hall
    exact hU.not_ge ((mk_univ (α := α)).symm ▸ Cardinal.mk_le_mk_of_subset fun c _ ↦
      if h1 : c ∈ used x f then Or.inl h1 else Or.inr (Set.mem_iUnion.mpr (hall c h1)))
  let cAt : α → α := WellFounded.fix wellFounded_lt fun x f ↦ (hpick x f).choose
  have hcAt (x : α) : cAt x ∉ used x (fun y _ ↦ cAt y) ∧
      (∀ (hx : ∃ a, eF a = x), cNotIn (cAt x) hx.choose) := by
    dsimp only [cAt]; rw [WellFounded.fix_eq]; exact (hpick x (fun y _ ↦ cAt y)).choose_spec
  have hcFree {c₀ : α} : ∀ {k} (γ : BF L k), cNotIn c₀ ((LWC L α).onBoundedFormula γ) := by
    have ht {l} (t : Tm L l) : cNotInT c₀ ((LWC L α).onTerm t) := by
      induction t with | var _ => trivial | func _ _ ih => exact fun j ↦ ih j
    intro k γ; induction γ with
    | falsum => trivial | imp _ _ i₁ i₂ => exact ⟨i₁, i₂⟩
    | equal _ _ => exact ⟨ht _, ht _⟩ | rel _ _ => exact fun _ ↦ ht _ | all _ ih => exact ih
  let w (ψ : BF L[[α]] 1) : α := cAt (eF ψ)
  let hAx (ψ : BF L[[α]] 1) : L[[α]].Sentence := (∃' ψ) ⟹ ψ.substLast (L.con (w ψ)).term
  have hfin : ∀ S : Finset (BF L[[α]] 1), IPC (T₀ ∪ hAx '' (S : Set _)) := fun S ↦ by
    induction hS : S.card using Nat.strong_induction_on generalizing S with | ind _ ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne
      · rw [Finset.coe_empty, Set.image_empty, Set.union_empty]; exact hT₀
      · obtain ⟨ψ₀, hψ₀, hmax⟩ := Finset.exists_max_image S eF hne
        have hm0 : ∃ a, eF a = eF ψ₀ := ⟨ψ₀, rfl⟩
        rw [← Finset.insert_erase hψ₀, Finset.coe_insert, Set.image_insert_eq, Set.union_insert]
        refine ipc_henk (ih (S.erase ψ₀).card (hS ▸ Finset.card_erase_lt_of_mem hψ₀) _ rfl)
          (fun σ hσ ↦ ?_) (by simpa [eF.injective hm0.choose_spec] using (hcAt (eF ψ₀)).2 hm0)
        rcases hσ with ⟨τ, _, rfl⟩ | ⟨ψ, hψ, rfl⟩; · exact hcFree τ
        · have hlt : eF ψ < eF ψ₀ := lt_of_le_of_ne (hmax ψ (Finset.mem_erase.mp hψ).2)
            fun he ↦ (Finset.mem_erase.mp hψ).1 (eF.injective he)
          have hm : ∃ a, eF a = eF ψ := ⟨ψ, rfl⟩
          have hf : w ψ₀ ∉ insert (cAt (eF ψ)) {c | ¬ cNotIn c hm.choose} := fun h ↦
            (hcAt (eF ψ₀)).1 (Set.mem_iUnion.mpr ⟨⟨⟨eF ψ, hlt⟩, hm⟩, h⟩)
          rw [show hm.choose = ψ from eF.injective hm.choose_spec] at hf
          exact ⟨⟨⟨by_contra fun hn ↦ hf (Or.inr hn), trivial⟩, trivial⟩,
            cNotIn_sb (by_contra fun hn ↦ hf (Or.inr hn))
              (Fin.lastCases (Ne.symm fun he ↦ hf (Or.inl he)) fun j ↦ j.elim0)⟩
  have hconsH : IPC (T₀ ∪ Set.range hAx) := fun hb ↦ by
    obtain ⟨Δ', hΔ', hΔbot⟩ := pureHilbertProves_iff_exists_finset_subset.mp hb
    exact hfin (Δ'.biUnion fun σ ↦ if h : ∃ ψ, hAx ψ = σ then {h.choose} else ∅)
      (hΔbot.mono fun σ hσ ↦ (hΔ' hσ).elim Or.inl fun ⟨ψ, hψ⟩ ↦
        have hx : ∃ χ, hAx χ = σ := ⟨ψ, hψ⟩
        Or.inr ⟨hx.choose, Finset.mem_biUnion.mpr ⟨_, hσ, by simp [hx]⟩, hx.choose_spec⟩)
  obtain ⟨M, _, hMmax⟩ := zorn_subset_nonempty { U | (T₀ ∪ Set.range hAx) ⊆ U ∧ IPC U }
    (fun c hcS hch hne ↦ ⟨⋃₀ c, ⟨(hcS hne.some_mem).1.trans (Set.subset_sUnion_of_mem hne.some_mem),
      fun hbot ↦ by
        obtain ⟨Δ, hΔsub, hΔbot⟩ := pureHilbertProves_iff_exists_finset_subset.mp hbot
        obtain ⟨U, hUc, hΔU⟩ :=
          hch.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne Δ.finite_toSet hΔsub
        exact (hcS hUc).2 (hΔbot.mono hΔU)⟩, fun _ hU ↦ Set.subset_sUnion_of_mem hU⟩)
    _ ⟨Set.Subset.rfl, hconsH⟩
  exact ⟨M, fun _ ⟨γ, hγ, he⟩ ↦ hMmax.prop.1 (Or.inl ⟨γ, Or.inr hγ, he⟩),
    hMmax.prop.1 (Or.inl ⟨∼φ, Or.inl rfl, rfl⟩), hMmax.prop.2, fun σ ↦ by
      by_cases hσ : IPC (insert σ M)
      · exact Or.inl ((hMmax.le_of_ge ⟨hMmax.prop.1.trans (Set.subset_insert _ _), hσ⟩
          (Set.subset_insert _ _)) (Set.mem_insert _ _))
      · exact Or.inr ((hMmax.le_of_ge ⟨hMmax.prop.1.trans (Set.subset_insert _ _), fun hbot ↦
          hMmax.prop.2 (.mp (deduction hbot) (deduction (not_not.mp hσ)))⟩
          (Set.subset_insert _ _)) (Set.mem_insert _ _)),
    w, fun ψ ↦ hMmax.prop.1 (Or.inr ⟨ψ, rfl⟩)⟩
private def fComp : ∀ {k : ℕ}, BF L k → ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 0
  | _, .imp φ ψ => fComp φ + fComp ψ + 1 | _, .all φ => fComp φ + 1
private lemma valid_emb_complete {Γ : L.Theory} {φ : L.Sentence}
    {α : Type (max u v)} (hcard : max ℵ₀ L.card ≤ #α) (L_amb : Language.{max u v, v})
    (emb : L[[α]] →ᴸ L_amb) (hemb_inj : emb.Injective)
    (hemb_surj : ∀ t : L_amb.Term Empty, ∃ t₀ : L[[α]].Term Empty, emb.onTerm t₀ = t)
    (href : ∀ M : L[[α]].Theory, (LWC L α).onTheory Γ ⊆ M → IPC M →
      ∃ A₀ : ClosedAtom L_amb, ∀ σ ∈ M, emb.onSentence σ ≠ A₀.1)
    (hT₀ : IPC ((LWC L α).onTheory (insert (∼φ) Γ))) :
    ¬ Valid ((emb.comp (LWC L α)).onTheory Γ) ((emb.comp (LWC L α)).onSentence φ) := by
  intro hval
  obtain ⟨M, hΓM, hnφM, hMcons, hMcomp, w, hw⟩ := henk_compl_of_cons α hcard hT₀
  have hMc {σ : L[[α]].Sentence} (h : PHP M σ) : σ ∈ M :=
    (hMcomp _).resolve_right fun hnσ ↦ hMcons (.mp (.ax hnσ) h)
  let B : Base L_amb := valuationBase fun A ↦ ∃ σ ∈ M, emb.onSentence σ = A.1
  have hBmax : IsMaxiconsistent B := isMaxiconsistent_valuationBase
    (by obtain ⟨A₀, hA₀⟩ := href M hΓM hMcons; exact ⟨A₀, fun ⟨σ, hσ, heq⟩ ↦ hA₀ σ hσ heq⟩)
  have oTinj : Function.Injective (emb.onTerm : Tm L[[α]] 0 → _) := by
    intro t₁ t₂ h; induction t₁ generalizing t₂ with
    | var _ => cases t₂ with
      | var _ => simp only [LHom.onTerm, Term.var.injEq] at h; exact h ▸ rfl | func _ _ => cases h
    | @func _ f₁ _ ih => cases t₂ with | var _ => cases h | @func _ f₂ _ =>
      simp only [LHom.onTerm, Term.func.injEq] at h; rcases h with ⟨rfl, hf, hts⟩
      obtain rfl := hemb_inj.onFunction (eq_of_heq hf); congr; funext i
      exact ih i (by simpa using congrFun (eq_of_heq hts) i)
  have hfc {n m} (ψ : BF L[[α]] n) (σ : Fin n → Tm L[[α]] m) :
      fComp (ψ.substBound σ) = fComp ψ := by
    induction ψ generalizing m with
    | falsum | equal _ _ | rel _ _ => rfl
    | imp _ _ i₁ i₂ => change fComp _ + fComp _ + 1 = _ + _ + 1; rw [i₁, i₂]
    | all _ i => change fComp _ + 1 = fComp _ + 1; rw [i]
  have htruth (n : ℕ) : ∀ ψ : L[[α]].Sentence, fComp ψ = n →
      (Supports B (emb.onSentence ψ) ↔ ψ ∈ M) := by
    induction n using Nat.strong_induction_on with | ind n ih => intro ψ hn; cases ψ with
      | falsum => exact ⟨fun h ↦ False.elim ((isBaseConsistent_iff.mp (isMaxiconsistent_iff.mp
          hBmax).1) h), fun h ↦ False.elim (hMcons (.ax h))⟩
      | equal t₁ t₂ =>
        change Supports B (emb.onTerm t₁ =' emb.onTerm t₂) ↔ _; rw [supports_equal_iff,
          baseDerives_valuationBase_iff]; refine ⟨fun ⟨σ, hσ, heq⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
        cases σ with | falsum | rel _ _ | imp _ _ | all _ => cases heq | equal _ _ =>
          simp only [LHom.onSentence, LHom.onFormula, LHom.onBoundedFormula, Term.bdEqual,
            BoundedFormula.equal.injEq] at heq; rwa [oTinj heq.1, oTinj heq.2] at hσ
      | rel R ts =>
        change Supports B (BoundedFormula.rel (emb.onRelation R) _) ↔ _; rw [supports_rel_iff,
          baseDerives_valuationBase_iff]; refine ⟨fun ⟨σ, hσ, heq⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
        cases σ with | falsum | equal _ _ | imp _ _ | all _ => cases heq | rel _ _ =>
          simp only [LHom.onSentence, LHom.onFormula, LHom.onBoundedFormula,
            Relations.boundedFormula, BoundedFormula.rel.injEq] at heq
          rcases heq with ⟨rfl, hR, hts⟩; obtain rfl := hemb_inj.onRelation (eq_of_heq hR)
          convert hσ using 2; funext i; exact oTinj (congrFun (eq_of_heq hts) i).symm
      | imp ψ₁ ψ₂ =>
        change Supports B (emb.onSentence ψ₁ ⟹ emb.onSentence ψ₂) ↔ _
        rw [hBmax.supports_imp_iff_imp, ih _ (by rw [← hn]; simp only [fComp]; omega) ψ₁ rfl,
          ih _ (by rw [← hn]; simp only [fComp]; omega) ψ₂ rfl]
        refine ⟨fun h ↦ (hMcomp ψ₁).elim (fun h₁ ↦ hMc (.mp (.logicAx (.propK _ _)) (.ax (h h₁))))
          fun hn₁ ↦ hMc (imp_trans (.ax hn₁) (efq ψ₂)), fun h h₁ ↦ hMc (.mp (.ax h) (.ax h₁))⟩
      | all ψ₀ =>
        change Supports B (∀' emb.onBoundedFormula ψ₀) ↔ _
        have hsub (s : L[[α]].Term Empty) : substClosed (emb.onBoundedFormula ψ₀) (emb.onTerm s) =
            emb.onSentence (ψ₀.substLast (s.relabel Sum.inl)) := by
          rw [substClosed_def, ← LHom.onTerm_relabel, ← onBF_sl]; rfl
        have hlt (s : Tm L[[α]] 0) : fComp (ψ₀.substLast s) < n := by
          rw [← hn, substLast_def, hfc]; simp only [fComp]; omega
        rw [supports_all_iff]; refine ⟨fun hall ↦ (hMcomp (∀' ψ₀)).resolve_right fun hnot' ↦ ?_,
          fun hall t ↦ ?_⟩
        · have hex : (∃' ∼ψ₀) ∈ M := hMc (.mp (contrapose
            (.mp (.logicAx (.allDist (∼∼ψ₀) ψ₀)) (.gen (.logicAx (.propDN ψ₀))))) (.ax hnot'))
          have hcw := hall (emb.onTerm (L.con (w (∼ψ₀))).term)
          rw [hsub, show ((L.con (w (∼ψ₀))).term : L[[α]].Term Empty).relabel (Sum.inl :
              Empty → Empty ⊕ Fin 0) = (L.con (w (∼ψ₀))).term by
            simp only [Language.con, Constants.term, Term.relabel]; congr 1
            exact Subsingleton.elim _ _, ih _ (hlt _) _ rfl] at hcw
          exact hMcons (.mp (.ax (hMc (.mp (.ax (hw (∼ψ₀))) (.ax hex)))) (.ax hcw))
        · obtain ⟨t₀, rfl⟩ := hemb_surj t; rw [hsub, ih _ (hlt _) _ rfl]
          exact hMc (.mp (.logicAx (.allInst ψ₀ _)) (.ax hall))
  have hcomp (γ : L.Sentence) : emb.onSentence ((LWC L α).onSentence γ) =
      (emb.comp (LWC L α)).onSentence γ :=
    (congrFun (LHom.comp_onBoundedFormula emb (LWC L α)) γ).symm
  have hBφ : Supports B (emb.onSentence ((LWC L α).onSentence φ)) :=
    hcomp φ ▸ valid_iff.mp hval B fun _ ⟨γ, hγ, h⟩ ↦
      h ▸ hcomp γ ▸ (htruth _ _ rfl).mpr (hΓM ⟨γ, hγ, rfl⟩)
  exact hMcons (.mp (.ax hnφM) (.ax ((htruth _ _ rfl).mp hBφ)))
private lemma valid_emb [Nonempty (L.Term Empty)] {Γ : L.Theory} {φ : L.Sentence}
    {α : Type (max u v)} (hcard : max ℵ₀ L.card ≤ #α) (L_amb : Language.{max u v, v})
    (emb : L[[α]] →ᴸ L_amb) (hemb_inj : emb.Injective)
    (hemb_surj : ∀ t : L_amb.Term Empty, ∃ t₀ : L[[α]].Term Empty, emb.onTerm t₀ = t)
    (href : ∀ M : L[[α]].Theory, (LWC L α).onTheory Γ ⊆ M → IPC M →
      ∃ A₀ : ClosedAtom L_amb, ∀ σ ∈ M, emb.onSentence σ ≠ A₀.1) :
    Valid ((emb.comp (LWC L α)).onTheory Γ) ((emb.comp (LWC L α)).onSentence φ) ↔ PHP Γ φ := by
  refine ⟨fun hval ↦ by_contra fun hnot ↦ ?_, fun hp ↦ valid_iff.mpr fun B hB ↦
    local_soundness_pure (B := B) (Γ := (emb.comp (LWC L α)).onTheory Γ)
      (fun _ h ↦ hB _ h) (hp.onLHom (emb.comp (LWC L α)))⟩
  refine valid_emb_complete hcard L_amb emb hemb_inj hemb_surj href ?_ hval
  obtain ⟨t₀⟩ := ‹Nonempty (L.Term Empty)›
  have hc₀ : Nonempty L.Constants := by
    induction t₀ with | var e => exact e.elim | @func n f _ ih =>
      cases n with | zero => exact ⟨f⟩ | succ => exact ih 0
  let col : L[[α]] →ᴸ L :=
    { onFunction := fun {n} fn ↦ match n, fn with
        | _, .inl fn => fn | 0, .inr _ => hc₀.some | _ + 1, .inr fn => fn.elim
      onRelation := fun {_} R ↦ match R with | .inl R => R | .inr R => R.elim }
  exact fun hb ↦ hnot (.mp (.logicAx (.propDN φ)) (deduction ((hb.onLHom col).mono fun _ hσ ↦ by
    rcases hσ with ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    rwa [show col.onSentence ((LWC L α).onSentence τ) = τ from
      (congrFun (LHom.comp_onBoundedFormula col (LWC L α)) τ).symm.trans <| by
        rw [show col.comp (LWC L α) = LHom.id L from by apply LHom.funext <;> rfl,
          LHom.id_onBoundedFormula, id_eq] ])))
private lemma php_to_hp {L' : Language.{u, v}} {Γ : L'.Theory} {k : ℕ} {φ : BF L' k}
    (h : PHP Γ φ) : Γ.HilbertProves φ := by
  induction h with
  | ax hσ => exact .ax hσ | logicAx hl => exact .logicAx (by cases hl <;> constructor)
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | gen _ ih => exact .gen ih | weaken _ ih => exact .weaken ih
private lemma ipc_onTheory_of_not_hilbertProves {Γ : L.Theory} {φ : L.Sentence}
    (α : Type (max u v)) (hnot : ¬ Γ.HilbertProves φ) :
    IPC ((LWC L α).onTheory (insert (∼φ) Γ)) := by
  have hnsat : ¬ (Γ ⊨ᵇ φ) := mt Theory.hilbertProves_iff_models.mpr hnot
  rw [Theory.models_iff_not_satisfiable, Set.union_singleton, not_not] at hnsat
  have hsat : ((LWC L α).onTheory (insert (∼φ) Γ)).IsSatisfiable :=
    (Theory.isSatisfiable_onTheory_iff (lhomWithConstants_injective L α)).mpr hnsat
  exact fun hb ↦ hsat.isSyntacticallyConsistent (php_to_hp hb)
private lemma php_of_alls_subst {L' : Language.{max u v, v}} {Δ : L'.Theory} :
    ∀ {k m : ℕ} {ψ : BF L' k} (σ : Fin k → Tm L' m), PHP Δ ψ.alls → PHP Δ (ψ.substBound σ)
  | 0, m, ψ, σ, h => by
    let rec hwk : ∀ p, PHP Δ (PureHilbertProves.wkIt ψ p)
      | 0 => h | p + 1 => .weaken (hwk p)
    let rec hsb : ∀ p, PureHilbertProves.wkIt ψ p = ψ.substBound (finZeroElim : Fin 0 → Tm L' p)
      | 0 => (congrArg ψ.substBound (el0 _ _) |>.trans (substBound_id ψ)).symm
      | p + 1 => by
          rw [PureHilbertProves.wkIt, hsb p, weakenLast_def, substBound_substBound]
          exact congrArg ψ.substBound (el0 _ _)
    simpa [hsb m, el0 σ finZeroElim] using hwk m
  | k + 1, m, ψ, σ, h => by
    have ih := php_of_alls_subst (fun i : Fin k ↦ σ i.castSucc) h
    have hs : ((ψ.substBound (Fin.snoc (fun i : Fin k ↦ (σ i.castSucc).relabel
        (Sum.map id Fin.castSucc)) (&(Fin.last m)))).substLast (σ (Fin.last k))) =
        ψ.substBound σ := by
      rw [substLast_def, substBound_substBound]; congr 1
      refine funext (Fin.lastCases (by simp [Term.subst]) fun i ↦ ?_)
      simp only [Fin.snoc_castSucc, Term.relabel_eq_subst, Term.subst_subst]
      conv_rhs => rw [← Term.subst_var (σ i.castSucc)]
      congr 1; ext (_ | j) <;> simp [Fin.snoc_castSucc]
    exact hs ▸ .mp (.logicAx (.allInst _ (σ (Fin.last k)))) ih
private lemma php_equalityTheory_amb {L_amb : Language.{max u v, v}} {Δ : L_amb.Theory}
    (g : L →ᴸ L_amb)
    (hf : ∀ {n : ℕ} (f : L_amb.Functions (n + 1)), ∃ f₀ : L.Functions (n + 1), g.onFunction f₀ = f)
    (hR : ∀ {n : ℕ} (R : L_amb.Relations (n + 1)), ∃ R₀ : L.Relations (n + 1), g.onRelation R₀ = R)
    (hEq : g.onTheory (equalityTheory L) ⊆ Δ) {ε : L_amb.Sentence}
    (hε : ε ∈ equalityTheory L_amb) : PHP Δ ε := by
  have genN {k} : ∀ {ψ : BF L_amb k}, PHP Δ ψ → PHP Δ ψ.alls := by
    induction k with | zero => exact fun h ↦ h | succ _ ih => exact fun h ↦ ih (.gen h)
  have onAlls {k} : ∀ (ψ : BF L k), g.onSentence ψ.alls = (g.onBoundedFormula ψ).alls := by
    induction k with | zero => exact fun _ ↦ rfl | succ _ ih => exact fun ψ ↦ ih (∀' ψ)
  have hmem {k} {ψ : BF L k} (hψ : IsEqualityAxiom ψ) :
      PHP Δ (g.onBoundedFormula ψ).alls := by
    rw [← onAlls]; exact .ax (hEq ⟨ψ.alls, ⟨k, ψ, hψ, rfl⟩, rfl⟩)
  have sb_eq {k m} (t₁ t₂ : Tm L_amb k) (σ : Fin k → Tm L_amb m) :
      (BoundedFormula.equal t₁ t₂).substBound σ =
        BoundedFormula.equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
          (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := rfl
  have sb_rel {k m l} (R : L_amb.Relations l) (ts : Fin l → Tm L_amb k) (σ : Fin k → Tm L_amb m) :
      (BoundedFormula.rel R ts).substBound σ =
        BoundedFormula.rel R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := rfl
  have sb_imp {k m} (φ₁ φ₂ : BF L_amb k) (σ : Fin k → Tm L_amb m) :
      (φ₁ ⟹ φ₂).substBound σ = (φ₁.substBound σ ⟹ φ₂.substBound σ) := rfl
  have hrefl {k} (t : Tm L_amb k) : PHP Δ (t =' t) := by
    have h := php_of_alls_subst ![t] (hmem (.eqRefl (&0 : Tm L 1)))
    change PHP Δ (![t] 0 =' ![t] 0) at h; simpa using h
  have sbImp {k n} (φs : Fin n → BF L_amb k) (ψ : BF L_amb k) {m} (σ : Fin k → Tm L_amb m) :
      (impOfFin φs ψ).substBound σ = impOfFin (fun i ↦ (φs i).substBound σ) (ψ.substBound σ) := by
    induction n with | zero => rfl | succ _ ih =>
      change (φs 0).substBound σ ⟹ _ = _; rw [ih (fun i ↦ φs i.succ), impOfFin_succ]
  obtain ⟨k, φ, heq, rfl⟩ := hε; refine genN ?_; cases heq with
  | eqRefl t => exact hrefl t
  | eqSymm t₁ t₂ =>
    have h := php_of_alls_subst ![t₁, t₂] (hmem (.eqSymm (&0 : Tm L 2) &1))
    change PHP Δ ((![t₁, t₂] 0 =' ![t₁, t₂] 1) ⟹ (![t₁, t₂] 1 =' ![t₁, t₂] 0)) at h
    simpa using h
  | eqTrans t₁ t₂ t₃ =>
    have h := php_of_alls_subst ![t₁, t₂, t₃] (hmem (.eqTrans (&0 : Tm L 3) &1 &2))
    change PHP Δ ((![t₁, t₂, t₃] 0 =' ![t₁, t₂, t₃] 1) ⟹
      (![t₁, t₂, t₃] 1 =' ![t₁, t₂, t₃] 2) ⟹ (![t₁, t₂, t₃] 0 =' ![t₁, t₂, t₃] 2)) at h
    simpa using h
  | @eqFunc n f ts₁ ts₂ => cases n with
    | zero => rw [impOfFin_zero, el0 ts₁ ts₂]; exact hrefl _
    | succ n =>
      obtain ⟨f₀, rfl⟩ := hf f
      let m := n + 1
      let ψ₀ : BF L (m + m) := impOfFin (fun i : Fin m ↦ &(Fin.castAdd m i) =' &(Fin.natAdd m i))
        (Term.func f₀ (fun i ↦ &(Fin.castAdd m i)) =' Term.func f₀ (fun i ↦ &(Fin.natAdd m i)))
      have h0 := php_of_alls_subst (Fin.append ts₁ ts₂) (hmem (.eqFunc f₀
        (fun i : Fin m ↦ &(Fin.castAdd m i)) (fun i : Fin m ↦ &(Fin.natAdd m i))))
      have har (i : Fin m) : Fin.append ts₁ ts₂ (i.addNat m) = ts₂ i :=
        (congrArg (Fin.append ts₁ ts₂) (Fin.ext (Nat.add_comm _ _))).trans
          (Fin.append_right ts₁ ts₂ i)
      have heq0 : (g.onBoundedFormula ψ₀).substBound (Fin.append ts₁ ts₂) =
          impOfFin (fun i ↦ ts₁ i =' ts₂ i)
            (Term.func (g.onFunction f₀) ts₁ =' Term.func (g.onFunction f₀) ts₂) := by
        dsimp only [ψ₀]; rw [onBF_impOfFin, sbImp]
        congr 1; · funext i; simp [LHom.onBoundedFormula, Term.bdEqual, sb_eq, LHom.onTerm,
            Term.subst, Fin.append_left, har]
        · simp [LHom.onBoundedFormula, Term.bdEqual, sb_eq, LHom.onTerm, Term.subst,
            Fin.append_left, har]
      exact heq0 ▸ h0
  | @eqRel n R ts₁ ts₂ => cases n with
    | zero => rw [impOfFin_zero, el0 ts₁ ts₂]; exact PureHilbertProves.id _
    | succ n =>
      obtain ⟨R₀, rfl⟩ := hR R
      let m := n + 1
      let ψ₀ : BF L (m + m) := impOfFin (fun i : Fin m ↦ &(Fin.castAdd m i) =' &(Fin.natAdd m i))
        (BoundedFormula.rel R₀ (fun i ↦ &(Fin.castAdd m i)) ⟹
          BoundedFormula.rel R₀ (fun i ↦ &(Fin.natAdd m i)))
      have h0 := php_of_alls_subst (Fin.append ts₁ ts₂) (hmem (.eqRel R₀
        (fun i : Fin m ↦ &(Fin.castAdd m i)) (fun i : Fin m ↦ &(Fin.natAdd m i))))
      have har (i : Fin m) : Fin.append ts₁ ts₂ (i.addNat m) = ts₂ i :=
        (congrArg (Fin.append ts₁ ts₂) (Fin.ext (Nat.add_comm _ _))).trans
          (Fin.append_right ts₁ ts₂ i)
      have heq0 : (g.onBoundedFormula ψ₀).substBound (Fin.append ts₁ ts₂) =
          impOfFin (fun i ↦ ts₁ i =' ts₂ i)
            (BoundedFormula.rel (g.onRelation R₀) ts₁ ⟹
              BoundedFormula.rel (g.onRelation R₀) ts₂) := by
        dsimp only [ψ₀]; rw [onBF_impOfFin, sbImp]
        congr 1; · funext i; simp [LHom.onBoundedFormula, Term.bdEqual, sb_eq, LHom.onTerm,
            Term.subst, Fin.append_left, har]
        · simp [LHom.onBoundedFormula, Relations.boundedFormula, sb_imp, sb_rel, LHom.onTerm,
            Term.subst, Fin.append_left, har]
      exact heq0 ▸ h0
  where
    onBF_impOfFin {L₁ : Language.{u, v}} {L₂ : Language.{max u v, v}} (g : L₁ →ᴸ L₂) {k n : ℕ}
        (φs : Fin n → BF L₁ k) (ψ : BF L₁ k) :
        g.onBoundedFormula (impOfFin φs ψ) = impOfFin (fun i ↦ g.onBoundedFormula (φs i))
          (g.onBoundedFormula ψ) := by
      induction n with
      | zero => rfl
      | succ _ ih => change _ ⟹ _ = _; rw [impOfFin_succ, ih (fun i ↦ φs i.succ)]
end HenkinPriv
/-- Repaired Soundness & Completeness for `PureHilbertProves` in `withConstantsAndAtom L α`. -/
theorem valid_withConstantsAndAtom_iff_pureHilbertProves {L : Language.{u, v}}
    [Nonempty (L.Term Empty)] {Γ : L.Theory} {φ : L.Sentence} {α : Type (max u v)}
    (hcard : max ℵ₀ L.card ≤ #α) :
    Valid ((lhomWithConstantsAndAtom L α).onTheory Γ)
      ((lhomWithConstantsAndAtom L α).onSentence φ) ↔ PureHilbertProves Γ φ :=
  valid_emb hcard (withConstantsAndAtom L α) LHom.sumInl LHom.sumInl_injective (fun t ↦ by
    induction t with | var e => exact e.elim | @func _ fn _ ih =>
      rcases fn with fn | fn
      · choose ts₀ hts using ih; exact ⟨.func fn ts₀, by simp [LHom.onTerm, hts]⟩
      · exact fn.elim) fun _ _ _ ↦ ⟨⟨freshPropAtom L α, .rel _ _⟩, fun σ _ heq ↦ by
    cases σ with | falsum | equal _ _ | rel _ _ | imp _ _ | all _ => cases heq⟩
/-- Repaired Soundness & Completeness for `Theory.HilbertProves` in `withConstantsAndAtom L α`. -/
theorem valid_withConstantsAndAtom_iff_hilbertProves {L : Language.{u, v}}
    {Γ : L.Theory} (hEq : equalityTheory L ⊆ Γ) {φ : L.Sentence}
    {α : Type (max u v)} (hcard : max ℵ₀ L.card ≤ #α) :
    Valid ((lhomWithConstantsAndAtom L α).onTheory Γ)
      ((lhomWithConstantsAndAtom L α).onSentence φ) ↔ Γ.HilbertProves φ := by
  have hα0 : ℵ₀ ≤ #α := (le_max_left _ _).trans hcard
  have hneα : Nonempty α := by_contra fun h ↦ by
    have := not_nonempty_iff.mp h; rw [Cardinal.mk_eq_zero] at hα0
    exact absurd hα0 (not_le_of_gt Cardinal.aleph0_pos)
  refine ⟨fun hval ↦ by_contra fun hnot ↦ ?_, fun hφ ↦ valid_iff.mpr fun B hB ↦ ?_⟩
  · refine valid_emb_complete hcard (withConstantsAndAtom L α) LHom.sumInl LHom.sumInl_injective
      (fun t ↦ by
        induction t with | var e => exact e.elim | @func _ fn _ ih =>
          rcases fn with fn | fn
          · choose ts₀ hts using ih; exact ⟨.func fn ts₀, by simp [LHom.onTerm, hts]⟩
          · exact fn.elim)
      (fun _ _ _ ↦ ⟨⟨freshPropAtom L α, .rel _ _⟩, fun σ _ heq ↦ by
        cases σ with | falsum | equal _ _ | rel _ _ | imp _ _ | all _ => cases heq⟩)
      (ipc_onTheory_of_not_hilbertProves α hnot) hval
  · have _ : Nonempty ((withConstantsAndAtom L α).Term Empty) :=
      ⟨(LHom.sumInl : L[[α]] →ᴸ withConstantsAndAtom L α).onTerm
        (L.con hneα.some).term⟩
    refine local_soundness_hilbertProves (fun ε hε ↦ local_soundness_pure
      (Γ := (lhomWithConstantsAndAtom L α).onTheory Γ) (fun _ h ↦ hB _ h) ?_) hB
      (hφ.onLHom (lhomWithConstantsAndAtom L α))
    exact php_equalityTheory_amb (Δ := (lhomWithConstantsAndAtom L α).onTheory Γ)
      (lhomWithConstantsAndAtom L α)
      (fun f ↦ by rcases f with (f | c) | f; exacts [⟨f, rfl⟩, c.elim, f.elim])
      (fun R ↦ by rcases R with (R | e) | R; exacts [⟨R, rfl⟩, e.elim, by cases R])
      (fun _ ⟨σ, hσ, h⟩ ↦ ⟨σ, hEq hσ, h⟩) hε
/-- Constants-only Soundness & Completeness for `PureHilbertProves` when `Γ` refutes an atom. -/
theorem valid_withConstants_iff_pureHilbertProves_of_refutes_atom {L : Language.{u, v}}
    [Nonempty (L.Term Empty)] {Γ : L.Theory} {φ : L.Sentence}
    (hrefute : ∃ A₀ : ClosedAtom L, PureHilbertProves Γ (∼A₀.1))
    {α : Type (max u v)} (hcard : max ℵ₀ L.card ≤ #α) :
    Valid ((L.lhomWithConstants α).onTheory Γ) ((L.lhomWithConstants α).onSentence φ) ↔
      PureHilbertProves Γ φ := by
  obtain ⟨A₀, hA₀⟩ := hrefute; simpa only [LHom.id_comp] using
    valid_emb hcard L[[α]] (LHom.id L[[α]]) ⟨fun {_ _ _} h ↦ h, fun {_ _ _} h ↦ h⟩
      (fun t ↦ ⟨t, by simp⟩) fun M hΓM hMcons ↦ by
        refine ⟨⟨(LWC L α).onSentence A₀.1, by rcases A₀ with ⟨_, ha⟩; cases ha <;> constructor⟩,
          fun σ hσ heq ↦ ?_⟩
        change (LHom.id L[[α]]).onBoundedFormula σ = _ at heq
        rw [LHom.id_onBoundedFormula] at heq; subst heq
        exact hMcons (.mp ((hA₀.onLHom (LWC L α)).mono hΓM) (.ax hσ))
/-- Constants-only Soundness & Completeness for `Theory.HilbertProves` given `equalityTheory` and
a refuted atom. -/
theorem valid_withConstants_iff_hilbertProves_of_refutes_atom {L : Language.{u, v}}
    {Γ : L.Theory} (hEq : equalityTheory L ⊆ Γ) {φ : L.Sentence}
    (hrefute : ∃ A₀ : ClosedAtom L, Γ.HilbertProves (∼A₀.1))
    {α : Type (max u v)} (hcard : max ℵ₀ L.card ≤ #α) :
    Valid ((L.lhomWithConstants α).onTheory Γ) ((L.lhomWithConstants α).onSentence φ) ↔
      Γ.HilbertProves φ := by
  have hα0 : ℵ₀ ≤ #α := (le_max_left _ _).trans hcard
  have hneα : Nonempty α := by_contra fun h ↦ by
    have := not_nonempty_iff.mp h; rw [Cardinal.mk_eq_zero] at hα0
    exact absurd hα0 (not_le_of_gt Cardinal.aleph0_pos)
  have _ : Nonempty (L[[α]].Term Empty) := ⟨(L.con hneα.some).term⟩
  have hEqSub : ∀ ε ∈ equalityTheory L[[α]],
      PureHilbertProves ((LWC L α).onTheory Γ) ε := fun ε hε ↦
    php_equalityTheory_amb (Δ := (LWC L α).onTheory Γ) (LWC L α)
      (fun f ↦ by rcases f with f | c; exacts [⟨f, rfl⟩, c.elim])
      (fun R ↦ by rcases R with R | e; exacts [⟨R, rfl⟩, e.elim])
      (fun _ ⟨σ, hσ, h⟩ ↦ ⟨σ, hEq hσ, h⟩) hε
  obtain ⟨A₀, hA₀⟩ := hrefute
  refine ⟨fun hval ↦ by_contra fun hnot ↦ ?_, fun hφ ↦ valid_iff.mpr fun B hB ↦
    local_soundness_hilbertProves (fun ε hε ↦ local_soundness_pure (Γ := (LWC L α).onTheory Γ)
      (fun _ h ↦ hB _ h) (hEqSub ε hε)) hB (hφ.onLHom (LWC L α))⟩
  have hcut {k} {ψ : BF L[[α]] k}
      (h : PureHilbertProves ((LWC L α).onTheory Γ ∪ equalityTheory L[[α]]) ψ) :
      PureHilbertProves ((LWC L α).onTheory Γ) ψ := by
    induction h with
    | ax h => exact h.elim .ax (fun hε ↦ hEqSub _ hε)
    | logicAx hl => exact .logicAx hl
    | mp _ _ i₁ i₂ => exact .mp i₁ i₂ | gen _ ih => exact .gen ih | weaken _ ih => exact .weaken ih
  have hA₀' := hcut (pureHilbertProves_union_equalityTheory_iff.mpr (hA₀.onLHom (LWC L α)))
  simpa only [LHom.id_comp] using valid_emb_complete hcard L[[α]] (LHom.id L[[α]])
    ⟨fun {_ _ _} h ↦ h, fun {_ _ _} h ↦ h⟩ (fun t ↦ ⟨t, by simp⟩) (fun M hΓM hMcons ↦ by
      refine ⟨⟨(LWC L α).onSentence A₀.1, by rcases A₀ with ⟨_, ha⟩; cases ha <;> constructor⟩,
        fun σ hσ heq ↦ ?_⟩
      change (LHom.id L[[α]]).onBoundedFormula σ = _ at heq
      rw [LHom.id_onBoundedFormula] at heq; subst heq
      exact hMcons (.mp (hA₀'.mono hΓM) (.ax hσ)))
    (ipc_onTheory_of_not_hilbertProves α hnot) (by simpa only [LHom.id_comp] using hval)
private lemma valid_withEq_arith (T : Arith.Theory)
    (h10 : T.HilbertProves (∼(((0 + 1 : Arith.Term (Empty ⊕ Fin 0)) =' 0)))) (φ : Arith.Sentence) :
    Valid ((Arith.lhomWithConstants ℕ).onTheory (T ∪ equalityTheory Arith))
      ((Arith.lhomWithConstants ℕ).onSentence φ) ↔ T.HilbertProves φ := by
  have hcard : max ℵ₀ Arith.card ≤ #(ℕ) := by
    rw [mk_nat, card_arithmetic]; exact max_le le_rfl (natCast_lt_aleph0 (n := 5)).le
  rw [valid_withConstants_iff_hilbertProves_of_refutes_atom Set.subset_union_right
      ⟨⟨_, .equal _ _⟩, h10.mono Set.subset_union_left⟩ hcard,
    ← pureHilbertProves_union_equalityTheory_iff, Set.union_assoc, Set.union_self,
    pureHilbertProves_union_equalityTheory_iff]
private lemma robinsonQ_ref10 : FirstOrder.Arithmetic.robinsonQ.HilbertProves
    (∼(((0 + 1 : Arith.Term (Empty ⊕ Fin 0)) =' 0))) := by
  refine Theory.hilbertProves_iff_models.mpr (Theory.models_sentence_iff.mpr fun M ↦ ?_)
  have h0 := Theory.realize_sentence_of_mem FirstOrder.Arithmetic.robinsonQ
    (by rw [FirstOrder.Arithmetic.robinsonQ_def]; exact Set.mem_insert _ _) (M := M)
  simp only [Sentence.Realize, Formula.Realize, realize_all, realize_not, realize_bdEqual] at h0 ⊢
  simpa only [Arithmetic.add_def, Arithmetic.one_def, Arithmetic.zero_def, Function.comp_apply,
    Term.realize_functions_apply₂, Term.realize_var, Sum.elim_inr,
    show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, Term.realize_constants] using
    h0 (Arithmetic.zeroFunc : Arith.Constants)
/-- Peano arithmetic `peanoWithEq` specialization over `Language.arithmetic[[ℕ]]`. -/
theorem valid_peanoWithEq_withConstants_iff_hilbertProves (φ : Language.arithmetic.Sentence) :
    Valid ((Language.arithmetic.lhomWithConstants ℕ).onTheory peanoWithEq)
      ((Language.arithmetic.lhomWithConstants ℕ).onSentence φ) ↔
      FirstOrder.Arithmetic.peanoTheory.HilbertProves φ :=
  valid_withEq_arith _ (Theory.hilbertProves_iff_models.mpr (Theory.models_sentence_iff.mpr fun M ↦
    have : M ⊨ FirstOrder.Arithmetic.peanoTheory := M.is_model
    have : M ⊨ FirstOrder.Arithmetic.robinsonQ :=
      FirstOrder.Arithmetic.models_robinsonQ_of_models_paMinusTheory M
    (Theory.models_sentence_iff.mp (Theory.hilbertProves_iff_models.mp robinsonQ_ref10)) ⟨M⟩)) φ
/-- Robinson arithmetic `robinsonQWithEq` specialization over `Language.arithmetic[[ℕ]]`. -/
theorem valid_robinsonQWithEq_withConstants_iff_hilbertProves (φ : Language.arithmetic.Sentence) :
    Valid ((Language.arithmetic.lhomWithConstants ℕ).onTheory robinsonQWithEq)
      ((Language.arithmetic.lhomWithConstants ℕ).onSentence φ) ↔
      FirstOrder.Arithmetic.robinsonQ.HilbertProves φ :=
  valid_withEq_arith _ robinsonQ_ref10 φ
end Papers.arxiv_2603_09900
