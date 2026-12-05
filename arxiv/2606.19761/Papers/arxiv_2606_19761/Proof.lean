module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Warren Ericson, "Finishing Oltean's
   Completeness Proof in Lean 4 for Hybrid Logic $L(\forall)$", arXiv:2606.19761 (v1),
   https://arxiv.org/abs/2606.19761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19761.Form
public import Papers.arxiv_2606_19761.Tautology

/-!
# Hilbert Proof Calculus, Syntactic Consequence, and Witnessed Maximal Consistent Sets

Defines the Hilbert-style derivation type `Proof : Form N → Type` for hybrid logic $L(\forall)$
with generalization, necessitation, modus ponens, propositional tautologies, axiom `K`, binder
axioms `Q1`/`Q2` (for both state variables and nominals), `Name`, `Nom`, and the Barcan formula,
along with derivation size/nominal inventories, syntactic consequence `Γ ⊢ φ`, consistency,
maximal consistent sets `MCS`, and `witnessed`.

## Main declarations

- `Papers.arxiv_2606_19761.Proof`: Hilbert derivation tree type.
- `Papers.arxiv_2606_19761.Proof.size`, `Proof.contains`, `Proof.fresh_var`,
  `Proof.formulasIn`, `Proof.proof_noms`: structural induction measures and nominal inventories.
- `Papers.arxiv_2606_19761.SyntacticConsequence`, `consistent`, `MCS`, `witnessed`:
  consequence relation, consistency, maximality, and Henkin witnessing.

## Source correspondence

- `arxiv_with_code.tex` (§2 Background: proof system; §3
  Witnessed MCSs).
- `lean-listings/Hybrid-Proof.lean`: complete module translation.

## Formalization notes

- In `lean-listings/Hybrid-Proof.lean` (lines 65–71, compiled in
  `arxiv_with_code.tex` Appendix A, `arXiv:2606.19761v1`), `Proof.contains` passes the root
  formula `φ` instead of the query formula `ψ` on recursive calls. `Proof.contains` in this
  module passes `ψ`, and `SourceErrata` below provides compiling counterexamples
  (`pfOne_fresh_var_divergence` and `pfTwo_fresh_var_vacuous`) distinguishing the two
  definitions; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

/-- Hilbert-style proof tree for `Form N`. -/
inductive Proof {N : Set ℕ} : Form N → Type where
  /-- Universal generalization rule: from `⊢ φ`, deduce `⊢ ∀ v, φ`. -/
  | general {φ : Form N} (v : SVAR) : Proof φ → Proof (all v, φ)
  /-- Modal necessitation rule: from `⊢ φ`, deduce `⊢ □ φ`. -/
  | necess {φ : Form N} : Proof φ → Proof (□ φ)
  /-- Modus ponens rule: from `⊢ φ ⟶ ψ` and `⊢ φ`, deduce `⊢ ψ`. -/
  | mp {φ ψ : Form N} : Proof (φ ⟶ ψ) → Proof φ → Proof ψ
  /-- All propositional tautologies are axioms. -/
  | tautology {φ : Form N} : Tautology φ → Proof φ
  /-- Distribution axiom K: `□(φ ⟶ ψ) ⟶ (□ φ ⟶ □ ψ)`. -/
  | ax_k {φ ψ : Form N} : Proof (□ (φ ⟶ ψ) ⟶ (□ φ ⟶ □ ψ))
  /-- Quantifier vacuity axiom Q1 when `v` is not free in `φ`. -/
  | ax_q1 (φ ψ : Form N) {v : SVAR} (p : is_free v φ = false) :
      Proof ((all v, φ ⟶ ψ) ⟶ (φ ⟶ all v, ψ))
  /-- Quantifier instantiation axiom Q2 for a capture-free state variable `s`. -/
  | ax_q2_svar (φ : Form N) (v s : SVAR) (p : is_substable φ s v = true) :
      Proof ((all v, φ) ⟶ φ[s // v])
  /-- Quantifier instantiation axiom Q2 for a nominal `s`. -/
  | ax_q2_nom (φ : Form N) (v : SVAR) (s : NOM N) :
      Proof ((all v, φ) ⟶ φ[s // v])
  /-- Hybrid Name axiom: `∃ v, v`. -/
  | ax_name (v : SVAR) : Proof (ex v, v)
  /-- Hybrid Nom axiom linking iterated diamonds and boxes through a state variable `v`. -/
  | ax_nom {φ : Form N} {v : SVAR} (m n : Nat) :
      Proof (all v, (iterate_pos m (v ⋀ φ) ⟶ iterate_nec n (v ⟶ φ)))
  /-- Barcan axiom: `(∀ v, □ φ) ⟶ □ (∀ v, φ)`. -/
  | ax_brcn {φ : Form N} {v : SVAR} : Proof ((all v, □ φ) ⟶ (□ all v, φ))

/-- Number of rule applications in a derivation. -/
def Proof.size {N : Set ℕ} {φ : Form N} : Proof φ → ℕ
  | .general _ pf => pf.size + 1
  | .necess pf => pf.size + 1
  | .mp pf1 pf2 => pf1.size + pf2.size + 1
  | _ => 1

/-- Left premise of modus ponens has strictly smaller derivation size. -/
lemma Proof.size_lt_mp {N : Set ℕ} {α β : Form N} (pf1 : Proof (α ⟶ β)) (pf2 : Proof α) :
    pf1.size < (mp pf1 pf2).size := by
  simp [Proof.size]; omega

/-- Right premise of modus ponens has strictly smaller derivation size. -/
lemma Proof.size_lt_mp₂ {N : Set ℕ} {α β : Form N} (pf1 : Proof (α ⟶ β)) (pf2 : Proof α) :
    pf2.size < (mp pf1 pf2).size := by
  simp [Proof.size]; omega

/-- Premise of generalization has strictly smaller derivation size. -/
lemma Proof.size_lt_general {N : Set ℕ} {φ : Form N} (v : SVAR) (pf : Proof φ) :
    pf.size < (general v pf).size := by
  simp [Proof.size]

/-- Premise of necessitation has strictly smaller derivation size. -/
lemma Proof.size_lt_necess {N : Set ℕ} {φ : Form N} (pf : Proof φ) :
    pf.size < (necess pf).size := by
  simp [Proof.size]

/-- Boolean membership of a formula node anywhere in a derivation tree. -/
def Proof.contains {N : Set ℕ} {φ : Form N} : Proof φ → Form N → Bool :=
  fun pf ψ ↦ φ == ψ ||
    match pf with
    | .general _ pf' => pf'.contains ψ
    | .necess pf' => pf'.contains ψ
    | .mp pf1 pf2 => pf1.contains ψ || pf2.contains ψ
    | _ => false

/-- Every derivation contains its own root formula. -/
@[simp] theorem Proof.contains_self {N : Set ℕ} {φ : Form N} (pf : Proof φ) :
    pf.contains φ = true := by
  unfold Proof.contains
  simp only [beq_self_eq_true, Bool.true_or]

/-- Constructor equation for `Proof.contains` on `general`. -/
@[simp] theorem Proof.contains_general {N : Set ℕ} {φ : Form N} (v : SVAR) (pf : Proof φ)
    (ψ : Form N) :
    (Proof.general v pf).contains ψ = ((all v, φ) == ψ || pf.contains ψ) := rfl

/-- Constructor equation for `Proof.contains` on `necess`. -/
@[simp] theorem Proof.contains_necess {N : Set ℕ} {φ : Form N} (pf : Proof φ) (ψ : Form N) :
    (Proof.necess pf).contains ψ = ((□ φ) == ψ || pf.contains ψ) := rfl

/-- Constructor equation for `Proof.contains` on `mp`. -/
@[simp] theorem Proof.contains_mp {N : Set ℕ} {φ χ : Form N} (pf1 : Proof (φ ⟶ χ))
    (pf2 : Proof φ) (ψ : Form N) :
    (Proof.mp pf1 pf2).contains ψ = (χ == ψ || (pf1.contains ψ || pf2.contains ψ)) := rfl

/-- Freshness of state variable `x` with respect to every formula appearing in `pf`. -/
def Proof.fresh_var {N : Set ℕ} {φ : Form N} : Proof φ → SVAR → Prop :=
  fun pf x ↦ ∀ ψ, pf.contains ψ = true → x ≥ ψ.new_var

/-- Definitional expansion of `Proof.fresh_var`. -/
lemma Proof.fresh_var_def {N : Set ℕ} {φ : Form N} (pf : Proof φ) (x : SVAR) :
    pf.fresh_var x = ∀ ψ, pf.contains ψ = true → x ≥ ψ.new_var := rfl

/-- List of all formula conclusions appearing in a derivation tree. -/
def Proof.formulasIn {N : Set ℕ} {φ : Form N} : Proof φ → List (Form N)
  | .tautology _ => [φ]
  | .ax_k => [φ]
  | .ax_q1 _ _ _ => [φ]
  | .ax_q2_svar _ _ _ _ => [φ]
  | .ax_q2_nom _ _ _ => [φ]
  | .ax_name _ => [φ]
  | .ax_nom _ _ => [φ]
  | .ax_brcn => [φ]
  | .general _ pf => φ :: pf.formulasIn
  | .necess pf => φ :: pf.formulasIn
  | .mp pf1 pf2 => φ :: pf1.formulasIn ++ pf2.formulasIn

@[simp] theorem Proof.formulasIn_tautology {N : Set ℕ} {φ : Form N} (h : Tautology φ) :
    (Proof.tautology h).formulasIn = [φ] := rfl
@[simp] theorem Proof.formulasIn_ax_k {N : Set ℕ} {φ ψ : Form N} :
    (Proof.ax_k (φ := φ) (ψ := ψ)).formulasIn = [□ (φ ⟶ ψ) ⟶ (□ φ ⟶ □ ψ)] := rfl
@[simp] theorem Proof.formulasIn_ax_q1 {N : Set ℕ} (φ ψ : Form N) {v : SVAR}
    (p : is_free v φ = false) :
    (Proof.ax_q1 φ ψ p).formulasIn = [(all v, φ ⟶ ψ) ⟶ (φ ⟶ all v, ψ)] := rfl
@[simp] theorem Proof.formulasIn_ax_q2_svar {N : Set ℕ} (φ : Form N) (v s : SVAR)
    (p : is_substable φ s v = true) :
    (Proof.ax_q2_svar φ v s p).formulasIn = [(all v, φ) ⟶ φ[s // v]] := rfl
@[simp] theorem Proof.formulasIn_ax_q2_nom {N : Set ℕ} (φ : Form N) (v : SVAR) (s : NOM N) :
    (Proof.ax_q2_nom φ v s).formulasIn = [(all v, φ) ⟶ φ[s // v]] := rfl
@[simp] theorem Proof.formulasIn_ax_name {N : Set ℕ} (v : SVAR) :
    (Proof.ax_name (N := N) v).formulasIn = [ex v, v] := rfl
@[simp] theorem Proof.formulasIn_ax_nom {N : Set ℕ} {φ : Form N} {v : SVAR} (m n : Nat) :
    (Proof.ax_nom (φ := φ) (v := v) m n).formulasIn =
      [all v, (iterate_pos m (v ⋀ φ) ⟶ iterate_nec n (v ⟶ φ))] := rfl
@[simp] theorem Proof.formulasIn_ax_brcn {N : Set ℕ} {φ : Form N} {v : SVAR} :
    (Proof.ax_brcn (φ := φ) (v := v)).formulasIn = [(all v, □ φ) ⟶ (□ all v, φ)] := rfl
@[simp] theorem Proof.formulasIn_general {N : Set ℕ} {φ : Form N} (v : SVAR) (pf : Proof φ) :
    (Proof.general v pf).formulasIn = (all v, φ) :: pf.formulasIn := rfl
@[simp] theorem Proof.formulasIn_necess {N : Set ℕ} {φ : Form N} (pf : Proof φ) :
    (Proof.necess pf).formulasIn = (□ φ) :: pf.formulasIn := rfl
@[simp] theorem Proof.formulasIn_mp {N : Set ℕ} {φ ψ : Form N} (pf1 : Proof (φ ⟶ ψ))
    (pf2 : Proof φ) :
    (Proof.mp pf1 pf2).formulasIn = ψ :: pf1.formulasIn ++ pf2.formulasIn := rfl

/-- Every derivation's root formula belongs to `pf.formulasIn`. -/
@[simp] theorem Proof.mem_formulasIn_self {N : Set ℕ} {φ : Form N} (pf : Proof φ) :
    φ ∈ pf.formulasIn := by
  cases pf <;> simp

/-- Deduplicated list of all nominals occurring in any formula of a derivation. -/
def Proof.proof_noms {N : Set ℕ} {φ : Form N} (pf : Proof φ) : List (NOM N) :=
  (pf.formulasIn.flatMap Form.list_noms).dedup

/-- Definitional expansion of `Proof.proof_noms`. -/
lemma Proof.proof_noms_def {N : Set ℕ} {φ : Form N} (pf : Proof φ) :
    pf.proof_noms = (pf.formulasIn.flatMap Form.list_noms).dedup := rfl

/-- Finite syntactic consequence `Γ ⊢ φ`: there exists a finite list `L` of elements of `Γ`
such that `conjunction Γ L ⟶ φ` is a Hilbert theorem. -/
def SyntacticConsequence {N : Set ℕ} (Γ : Set (Form N)) (φ : Form N) : Type :=
  Σ L : List Γ, Proof ((conjunction Γ L) ⟶ φ)

/-- Definitional expansion of `SyntacticConsequence`. -/
lemma syntacticConsequence_def {N : Set ℕ} (Γ : Set (Form N)) (φ : Form N) :
    SyntacticConsequence Γ φ = (Σ L : List Γ, Proof ((conjunction Γ L) ⟶ φ)) := rfl

/-- Scoped prefix notation `⊢ φ` for theoremhood (`Proof φ`). -/
scoped prefix:500 "⊢" => Proof
/-- Scoped infix notation `Γ ⊢ φ` for syntactic consequence (`SyntacticConsequence Γ φ`). -/
scoped infix:500 "⊢" => SyntacticConsequence

/-- Scoped notation `⊬ φ` for unprovability (`Proof φ → False`). -/
scoped notation "⊬" φ => (Proof φ) → False
/-- Scoped notation `Γ ⊬ φ` for non-consequence (`SyntacticConsequence Γ φ → False`). -/
scoped notation Γ "⊬" φ => (SyntacticConsequence Γ φ) → False

/-- A set of formulas `Γ` is consistent iff falsum is not syntactically derivable from `Γ`. -/
def consistent {N : Set ℕ} (Γ : Set (Form N)) : Prop := SyntacticConsequence Γ ⊥ → False

/-- Definitional expansion of `consistent`. -/
lemma consistent_def {N : Set ℕ} (Γ : Set (Form N)) :
    consistent Γ = (SyntacticConsequence Γ ⊥ → False) := rfl

/-- Unfolding lemma for `consistent`. -/
lemma consistent_iff {N : Set ℕ} {Γ : Set (Form N)} :
    consistent Γ ↔ (SyntacticConsequence Γ ⊥ → False) := Iff.rfl

/-- A set of formulas `Γ` is a maximal consistent set (`MCS`) iff it is consistent and no proper
superset obtained by adjoining a formula outside `Γ` remains consistent. -/
def MCS {N : Set ℕ} (Γ : Set (Form N)) : Prop :=
  consistent Γ ∧ (∀ {φ : Form N}, (φ ∉ Γ) → ¬consistent (Γ ∪ {φ}))

/-- Definitional expansion of `MCS`. -/
lemma MCS_def {N : Set ℕ} (Γ : Set (Form N)) :
    MCS Γ = (consistent Γ ∧ (∀ {φ : Form N}, (φ ∉ Γ) → ¬consistent (Γ ∪ {φ}))) := rfl

/-- Unfolding lemma for `MCS`. -/
lemma MCS_iff {N : Set ℕ} {Γ : Set (Form N)} :
    MCS Γ ↔ (consistent Γ ∧ (∀ {φ : Form N}, (φ ∉ Γ) → ¬consistent (Γ ∪ {φ}))) := Iff.rfl

/-- A set of formulas `Γ` is witnessed iff every existential `ex x, ψ ∈ Γ` has a nominal witness
`ψ[i // x] ∈ Γ`. -/
def witnessed {N : Set ℕ} (Γ : Set (Form N)) : Prop :=
  ∀ {φ : Form N}, φ ∈ Γ →
    match φ with
    | ex x, ψ => ∃ i : NOM N, ψ[i // x] ∈ Γ
    | _ => φ ∈ Γ

/-- Definitional expansion of `witnessed`. -/
lemma witnessed_def {N : Set ℕ} (Γ : Set (Form N)) :
    witnessed Γ =
      (∀ {φ : Form N}, φ ∈ Γ →
        match φ with
        | ex x, ψ => ∃ i : NOM N, ψ[i // x] ∈ Γ
        | _ => φ ∈ Γ) := rfl

namespace SourceErrata

/-- Literal recursive body of `Proof.contains` from `Hybrid-Proof.lean` (lines 65–71),
passing the root formula `φ` instead of the query formula `ψ` in recursive branches. -/
def containsSrc {N : Set ℕ} {φ : Form N} : Proof φ → Form N → Bool :=
  fun pf ψ ↦ φ == ψ ||
    match pf with
    | .general _ pf' => containsSrc pf' φ
    | .necess pf' => containsSrc pf' φ
    | .mp pf1 pf2 => containsSrc pf1 φ || containsSrc pf2 φ
    | _ => false

/-- Literal transcription of `Proof.fresh_var` using `containsSrc`. -/
def freshVarSrc {N : Set ℕ} {φ : Form N} : Proof φ → SVAR → Prop :=
  fun pf x ↦ ∀ ψ, containsSrc pf ψ = true → x ≥ ψ.new_var

/-- Sample tautological implication `⊥ ⟶ ⊥` over `{0}`. -/
def errataBotImpBot : Form ({0} : Set ℕ) := ⊥ ⟶ ⊥

/-- Sample tautological implication `x₁₀₀ ⟶ x₁₀₀` over `{0}`. -/
def errataVarImpVar : Form ({0} : Set ℕ) := Form.svar ⟨100⟩ ⟶ Form.svar ⟨100⟩

/-- Derivation witnessing that `containsSrc` overlooks subproof formulas with high variables. -/
def pfOne : Proof errataBotImpBot :=
  Proof.mp
    (Proof.tautology (φ := errataVarImpVar ⟶ errataBotImpBot) fun e ↦ by
      simp only [errataVarImpVar, errataBotImpBot, e_impl]
      exact fun _ h ↦ h)
    (Proof.tautology (φ := errataVarImpVar) fun e ↦ by
      simp only [errataVarImpVar, e_impl]
      exact id)

/-- Derivation witnessing that `containsSrc` becomes universally `true` when an immediate
subproof shares the root formula `errataBotImpBot`. -/
def pfTwo : Proof errataBotImpBot :=
  Proof.mp
    (Proof.tautology (φ := errataBotImpBot ⟶ errataBotImpBot) fun e ↦ by
      simp only [errataBotImpBot, e_impl]
      exact id)
    (Proof.tautology (φ := errataBotImpBot) fun e ↦ by
      simp only [errataBotImpBot, e_impl]
      exact id)

/-- `containsSrc` misses the premise formula `errataVarImpVar` in `pfOne`. -/
theorem pfOne_containsSrc_premise : containsSrc pfOne errataVarImpVar = false := by
  simp [pfOne, containsSrc, errataBotImpBot, errataVarImpVar]

/-- Repaired `Proof.contains` detects the premise formula `errataVarImpVar` in `pfOne`. -/
theorem pfOne_contains_premise : Proof.contains pfOne errataVarImpVar = true := by
  simp [pfOne, Proof.contains, errataBotImpBot, errataVarImpVar]

/-- On `pfOne`, `freshVarSrc pfOne ⟨0⟩` holds while repaired `Proof.fresh_var pfOne ⟨0⟩` fails. -/
theorem pfOne_fresh_var_divergence :
    freshVarSrc pfOne ⟨0⟩ ∧ ¬ Proof.fresh_var pfOne ⟨0⟩ := by
  constructor
  · intro ψ hψ
    have hbeq : (errataBotImpBot == ψ) = true := by
      simpa [pfOne, containsSrc, errataBotImpBot, errataVarImpVar] using hψ
    have heq : errataBotImpBot = ψ := beq_iff_eq.mp hbeq
    subst heq
    exact Nat.le_refl 0
  · intro h
    have hle : (⟨0⟩ : SVAR) ≥ errataVarImpVar.new_var := h errataVarImpVar pfOne_contains_premise
    have hnum : (101 : ℕ) ≤ 0 := hle
    omega

/-- On `pfTwo`, `containsSrc` returns `true` for every formula `ψ`. -/
theorem pfTwo_containsSrc_all (ψ : Form ({0} : Set ℕ)) : containsSrc pfTwo ψ = true := by
  simp [pfTwo, containsSrc, errataBotImpBot]

/-- On `pfTwo`, `freshVarSrc pfTwo x` is false for every variable `x`, whereas repaired
`Proof.fresh_var pfTwo ⟨0⟩` holds. -/
theorem pfTwo_fresh_var_vacuous :
    (∀ x : SVAR, ¬ freshVarSrc pfTwo x) ∧ Proof.fresh_var pfTwo ⟨0⟩ := by
  constructor
  · intro x hx
    have hle : x ≥ (Form.svar x : Form ({0} : Set ℕ)).new_var :=
      hx (Form.svar x) (pfTwo_containsSrc_all (Form.svar x))
    have hlt : x.letter + 1 ≤ x.letter := hle
    omega
  · intro ψ hψ
    simp only [pfTwo, Proof.contains_mp, Proof.contains, Bool.or_eq_true, beq_iff_eq,
      Bool.false_eq_true, or_false] at hψ
    rcases hψ with rfl | rfl | rfl <;> exact Nat.le_refl 0

end SourceErrata

end Papers.arxiv_2606_19761
