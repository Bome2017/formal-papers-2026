module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Isabel, Enric Rodríguez-Carbonell,
   Clara Rodríguez-Núñez, Albert Rubio, "An Effective Orchestral Approach to Satisfiability
   Modulo Prime Fields", arXiv:2604.26709, https://arxiv.org/abs/2604.26709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2604_26709.Defs

import Mathlib.Tactic.FinCases

/-!
# Equivalence Inference Module (`arXiv:2604.26709`, §3.3)

Formalization of the arithmetic-circuit safety problem, its reduction to polynomial CNF
satisfiability over `ZMod p`, the polynomial Equivalence Detection inference rule,
proof-carrying equivalence closure with propagation and conflict explanations, and
Example 4 from Section 3.3 (`main.tex:484-535`).

## Main definitions

- `CircuitConstraints`, `CircuitSol`, `IsCircuitSafe`: arithmetic circuit polynomial
  constraint systems and determinism / safety (`main.tex:486-487`).
- `safetyFormula`: doubled polynomial CNF testing whether two executions with identical
  inputs can produce distinct outputs (`main.tex:488-489`).
- `EquivDeriv`: inductive proof-carrying congruence closure over asserted variable equalities
  and polynomial definitions (`main.tex:515-534`).
- `example4Circuit`: the 2-input, 2-intermediate, 2-output circuit from Example 4
  (`main.tex:491-513`).

## Main results

- `circuit_unsafe_iff_safetyFormula_sat`: `safetyFormula C` is satisfiable over `ZMod p`
  if and only if the circuit `C` is unsafe (`main.tex:488-489`).
- `equivalence_detection_rule`, `equivalence_detection_entails`: soundness of the polynomial
  Equivalence Detection inference rule (`main.tex:522-533`).
- `equivDeriv_sound`, `equivConflict_sound`: propagation and conflict-explanation soundness
  of equivalence closure (`main.tex:515-534, 974`).
- `example4_equiv_o1`, `example4_equiv_o2`, `example4_safetyFormula_unsat`,
  `example4_circuit_safe`: complete verification of Example 4 (`main.tex:491-513`).
-/

public section

namespace Papers.arxiv_2604_26709

open MvPolynomial

section CircuitSafety

variable {I T O : Type*} {p : ℕ}

/-- A set (list) of polynomial equations defining an arithmetic circuit over `ZMod p`
with input signals `I`, intermediate signals `T`, and output signals `O` (`main.tex:486-487`). -/
public abbrev CircuitConstraints (I T O : Type*) (p : ℕ) : Type _ :=
  List (MvPolynomial (I ⊕ T ⊕ O) (ZMod p))

/-- An assignment `(i, t, o)` satisfies the circuit constraint system `C`. -/
public def CircuitSol (C : CircuitConstraints I T O p)
    (i : I → ZMod p) (t : T → ZMod p) (o : O → ZMod p) : Prop :=
  ∀ f ∈ C, MvPolynomial.eval (Sum.elim i (Sum.elim t o)) f = 0

/-- An arithmetic circuit `C` is *safe* (deterministic) if the output signals are uniquely
determined by the input signals (`main.tex:486-487`). -/
public def IsCircuitSafe (C : CircuitConstraints I T O p) : Prop :=
  ∀ (i : I → ZMod p) (t t' : T → ZMod p) (o o' : O → ZMod p),
    CircuitSol C i t o → CircuitSol C i t' o' → o = o'

/-- Variables of the doubled safety formula: two copies of `(I ⊕ T ⊕ O)`. -/
public abbrev DoubledCircuitVar (I T O : Type*) : Type _ :=
  (I ⊕ T ⊕ O) ⊕ (I ⊕ T ⊕ O)

/-- The doubled safety CNF formula
`C(i,t,o) ∧ C(i',t',o') ∧ (⋀ⱼ iⱼ = i'ⱼ) ∧ (⋁ₖ oₖ ≠ o'ₖ)` (`main.tex:488`). -/
public noncomputable def safetyFormula
    (inputs : List I) (outputs : List O) (C : CircuitConstraints I T O p) :
    PolyCNF (DoubledCircuitVar I T O) p :=
  C.map (fun f ↦ [eqZeroLit (MvPolynomial.rename Sum.inl f)]) ++
  C.map (fun f ↦ [eqZeroLit (MvPolynomial.rename Sum.inr f)]) ++
  inputs.map (fun j ↦ [varEqLit (Sum.inl (Sum.inl j)) (Sum.inr (Sum.inl j))]) ++
  [outputs.map (fun k ↦ varNeLit (Sum.inl (Sum.inr (Sum.inr k)))
    (Sum.inr (Sum.inr (Sum.inr k))))]

/-- Circuit safety characterization (`main.tex:488-489`): when `inputs` lists all input
signals and `outputs` lists all output signals, `safetyFormula inputs outputs C` is
satisfiable over `ZMod p` if and only if the circuit `C` is unsafe. -/
public theorem circuit_unsafe_iff_safetyFormula_sat
    (inputs : List I) (outputs : List O)
    (hI : ∀ j : I, j ∈ inputs) (hO : ∀ k : O, k ∈ outputs)
    (C : CircuitConstraints I T O p) :
    CNFSat (safetyFormula inputs outputs C) ↔ ¬ IsCircuitSafe C := by
  rw [cnfSat_iff]
  constructor
  · rintro ⟨α, hα⟩ hsafe
    rw [satCNF_iff] at hα
    let i : I → ZMod p := fun j ↦ α (Sum.inl (Sum.inl j))
    let t : T → ZMod p := fun j ↦ α (Sum.inl (Sum.inr (Sum.inl j)))
    let o : O → ZMod p := fun j ↦ α (Sum.inl (Sum.inr (Sum.inr j)))
    let i' : I → ZMod p := fun j ↦ α (Sum.inr (Sum.inl j))
    let t' : T → ZMod p := fun j ↦ α (Sum.inr (Sum.inr (Sum.inl j)))
    let o' : O → ZMod p := fun j ↦ α (Sum.inr (Sum.inr (Sum.inr j)))
    have hcompL : α ∘ Sum.inl = Sum.elim i (Sum.elim t o) := by
      funext v; rcases v with j | (j | j) <;> rfl
    have hcompR : α ∘ Sum.inr = Sum.elim i' (Sum.elim t' o') := by
      funext v; rcases v with j | (j | j) <;> rfl
    have hsol1 : CircuitSol C i t o := by
      intro f hf
      have hc : [eqZeroLit (MvPolynomial.rename Sum.inl f)] ∈ safetyFormula inputs outputs C := by
        simp only [safetyFormula, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inl ⟨f, hf, rfl⟩))
      rcases (satClause_iff _ _).mp (hα _ hc) with ⟨ℓ, hℓ, hsat⟩
      simp only [List.mem_singleton] at hℓ
      subst hℓ
      rw [satLit_eqZeroLit, MvPolynomial.eval_rename, hcompL] at hsat
      exact hsat
    have hi_eq : i = i' := by
      funext j
      have hc : [varEqLit (p := p) (Sum.inl (Sum.inl j)) (Sum.inr (Sum.inl j))] ∈
          safetyFormula inputs outputs C := by
        simp only [safetyFormula, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨j, hI j, rfl⟩)
      rcases (satClause_iff _ _).mp (hα _ hc) with ⟨ℓ, hℓ, hsat⟩
      simp only [List.mem_singleton] at hℓ
      subst hℓ
      exact (satLit_varEqLit α _ _).mp hsat
    have hsol2 : CircuitSol C i t' o' := by
      rw [hi_eq]
      intro f hf
      have hc : [eqZeroLit (MvPolynomial.rename Sum.inr f)] ∈ safetyFormula inputs outputs C := by
        simp only [safetyFormula, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨f, hf, rfl⟩))
      rcases (satClause_iff _ _).mp (hα _ hc) with ⟨ℓ, hℓ, hsat⟩
      simp only [List.mem_singleton] at hℓ
      subst hℓ
      rw [satLit_eqZeroLit, MvPolynomial.eval_rename, hcompR] at hsat
      exact hsat
    have ho_eq : o = o' := hsafe i t t' o o' hsol1 hsol2
    have hdisj : outputs.map (fun k ↦ varNeLit (p := p) (Sum.inl (Sum.inr (Sum.inr k)))
        (Sum.inr (Sum.inr (Sum.inr k)))) ∈ safetyFormula inputs outputs C := by
      simp [safetyFormula]
    rcases (satClause_iff _ _).mp (hα _ hdisj) with ⟨ℓ, hℓ, hsat⟩
    rw [List.mem_map] at hℓ
    rcases hℓ with ⟨k, _, rfl⟩
    have hne : o k ≠ o' k := (satLit_varNeLit α _ _).mp hsat
    exact hne (congrFun ho_eq k)
  · intro hunsafe
    simp only [IsCircuitSafe, not_forall] at hunsafe
    rcases hunsafe with ⟨i, t, t', o, o', hsol1, hsol2, hne⟩
    have hex_k : ∃ k : O, o k ≠ o' k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex_k with ⟨k₀, hk₀⟩
    let α : DoubledCircuitVar I T O → ZMod p :=
      Sum.elim (Sum.elim i (Sum.elim t o)) (Sum.elim i (Sum.elim t' o'))
    refine ⟨α, (satCNF_iff _ _).mpr fun c hc ↦ (satClause_iff _ _).mpr ?_⟩
    simp only [safetyFormula, List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with (((⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨j, _, rfl⟩) | rfl)
    · refine ⟨eqZeroLit (MvPolynomial.rename Sum.inl f), List.mem_singleton_self _, ?_⟩
      rw [satLit_eqZeroLit, MvPolynomial.eval_rename]
      exact hsol1 f hf
    · refine ⟨eqZeroLit (MvPolynomial.rename Sum.inr f), List.mem_singleton_self _, ?_⟩
      rw [satLit_eqZeroLit, MvPolynomial.eval_rename]
      exact hsol2 f hf
    · refine ⟨varEqLit (Sum.inl (Sum.inl j)) (Sum.inr (Sum.inl j)),
        List.mem_singleton_self _, ?_⟩
      rw [satLit_varEqLit]
      rfl
    · refine ⟨varNeLit (Sum.inl (Sum.inr (Sum.inr k₀))) (Sum.inr (Sum.inr (Sum.inr k₀))),
        List.mem_map_of_mem (hO k₀), ?_⟩
      rw [satLit_varNeLit]
      exact hk₀

end CircuitSafety

section EquivalenceRule

variable {σ : Type*} {p : ℕ}

/-- Polynomial Equivalence Detection inference rule (`main.tex:522-533`):
from `x₁ = x'₁ ∧ … ∧ xₙ = x'ₙ ∧ y = f(x₁,…,xₙ) ∧ y' = f(x'₁,…,x'ₙ)` for an arbitrary
polynomial `f`, conclude `y = y'`. -/
public theorem equivalence_detection_rule {n : ℕ}
    (f : MvPolynomial (Fin n) (ZMod p))
    (x x' : Fin n → σ) (y y' : σ) (α : σ → ZMod p)
    (hx : ∀ k : Fin n, α (x k) = α (x' k))
    (hy : α y = MvPolynomial.eval (α ∘ x) f)
    (hy' : α y' = MvPolynomial.eval (α ∘ x') f) :
    α y = α y' := by
  have hfun : α ∘ x = α ∘ x' := funext hx
  rw [hy, hy', hfun]

/-- Literal-level formulation of the Equivalence Detection inference rule (`main.tex:522-533`). -/
public theorem equivalence_detection_entails {n : ℕ}
    (f : MvPolynomial (Fin n) (ZMod p))
    (x x' : Fin n → σ) (y y' : σ) :
    ConjEntailsLit
      (eqZeroLit (MvPolynomial.X y - MvPolynomial.rename x f) ::
       eqZeroLit (MvPolynomial.X y' - MvPolynomial.rename x' f) ::
       (List.finRange n).map fun k ↦ varEqLit (x k) (x' k))
      (varEqLit y y') := by
  rw [conjEntailsLit_iff]
  intro α hα
  rw [satConj_iff] at hα
  have hy : α y = MvPolynomial.eval (α ∘ x) f := by
    have h0 := hα _ (List.mem_cons_self ..)
    rw [satLit_eqZeroLit, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_rename, sub_eq_zero] at h0
    exact h0
  have hy' : α y' = MvPolynomial.eval (α ∘ x') f := by
    have h0 := hα _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [satLit_eqZeroLit, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_rename, sub_eq_zero] at h0
    exact h0
  have hx : ∀ k : Fin n, α (x k) = α (x' k) := by
    intro k
    have hmem : varEqLit (p := p) (x k) (x' k) ∈
        (List.finRange n).map fun j ↦ varEqLit (x j) (x' j) :=
      List.mem_map_of_mem (List.mem_finRange k)
    have h0 := hα _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
    exact (satLit_varEqLit α _ _).mp h0
  exact (satLit_varEqLit α y y').mpr (equivalence_detection_rule f x x' y y' α hx hy hy')

/-- Proof-carrying equivalence closure derivation from asserted literals `A`
(`main.tex:515-534, 974`), recording an explanation subset `E ⊆ A` justifying `u = v`. -/
public inductive EquivDeriv (A : List (PolyLit σ p)) :
    σ → σ → List (PolyLit σ p) → Prop
  | refl (x : σ) : EquivDeriv A x x []
  | symm {x y : σ} {E : List (PolyLit σ p)} :
      EquivDeriv A x y E → EquivDeriv A y x E
  | trans {x y z : σ} {E₁ E₂ : List (PolyLit σ p)} :
      EquivDeriv A x y E₁ → EquivDeriv A y z E₂ → EquivDeriv A x z (E₁ ++ E₂)
  | asserted {x y : σ} (hmem : varEqLit x y ∈ A) :
      EquivDeriv A x y [varEqLit x y]
  | congr {n : ℕ} (f : MvPolynomial (Fin n) (ZMod p))
      (x x' : Fin n → σ) (y y' : σ) (Es : Fin n → List (PolyLit σ p))
      (hargs : ∀ k : Fin n, EquivDeriv A (x k) (x' k) (Es k))
      (hy : eqZeroLit (MvPolynomial.X y - MvPolynomial.rename x f) ∈ A)
      (hy' : eqZeroLit (MvPolynomial.X y' - MvPolynomial.rename x' f) ∈ A) :
      EquivDeriv A y y'
        (eqZeroLit (MvPolynomial.X y - MvPolynomial.rename x f) ::
         eqZeroLit (MvPolynomial.X y' - MvPolynomial.rename x' f) ::
         (List.finRange n).flatMap Es)

/-- Propagation soundness of proof-carrying equivalence closure (`main.tex:515-534, 974`):
every derived equality `y = y'` with explanation `E` satisfies `E ⊆ A` and `E ⊨ (y = y')`. -/
public theorem equivDeriv_sound {A E : List (PolyLit σ p)} {y y' : σ}
    (h : EquivDeriv A y y' E) :
    IsPropagationExplanation A E (varEqLit y y') := by
  induction h with
  | refl x =>
    rw [isPropagationExplanation_iff, conjEntailsLit_iff]
    refine ⟨fun _ hmem ↦ (nomatch hmem), fun α _ ↦ ?_⟩
    exact (satLit_varEqLit α x x).mpr rfl
  | symm _ ih =>
    rw [isPropagationExplanation_iff, conjEntailsLit_iff] at ih ⊢
    refine ⟨ih.1, fun α hα ↦ ?_⟩
    exact (satLit_varEqLit α _ _).mpr ((satLit_varEqLit α _ _).mp (ih.2 α hα)).symm
  | trans _ _ ih₁ ih₂ =>
    rw [isPropagationExplanation_iff, conjEntailsLit_iff] at ih₁ ih₂ ⊢
    refine ⟨fun e he ↦ ?_, fun α hα ↦ ?_⟩
    · rcases List.mem_append.mp he with he | he
      · exact ih₁.1 e he
      · exact ih₂.1 e he
    · rw [satConj_iff] at hα
      have h1 : SatConj α _ := (satConj_iff _ _).mpr fun e he ↦ hα e (List.mem_append_left _ he)
      have h2 : SatConj α _ := (satConj_iff _ _).mpr fun e he ↦ hα e (List.mem_append_right _ he)
      exact (satLit_varEqLit α _ _).mpr
        (((satLit_varEqLit α _ _).mp (ih₁.2 α h1)).trans
          ((satLit_varEqLit α _ _).mp (ih₂.2 α h2)))
  | asserted hmem =>
    rw [isPropagationExplanation_iff, conjEntailsLit_iff]
    refine ⟨fun e he ↦ ?_, fun α hα ↦ ?_⟩
    · rw [List.mem_singleton] at he; subst he; exact hmem
    · exact (satConj_iff _ _).mp hα _ (List.mem_singleton_self _)
  | congr f x x' y y' Es _ hy hy' ih =>
    rw [isPropagationExplanation_iff, conjEntailsLit_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at he
      rcases he with rfl | rfl | ⟨k, hk⟩
      · exact hy
      · exact hy'
      · exact ((isPropagationExplanation_iff _ _ _).mp (ih k)).1 e hk
    · intro α hα
      rw [satConj_iff] at hα
      have hsat_y : α y = MvPolynomial.eval (α ∘ x) f := by
        have h0 := hα _ (List.mem_cons_self ..)
        rw [satLit_eqZeroLit, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_rename,
          sub_eq_zero] at h0
        exact h0
      have hsat_y' : α y' = MvPolynomial.eval (α ∘ x') f := by
        have h0 := hα _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [satLit_eqZeroLit, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_rename,
          sub_eq_zero] at h0
        exact h0
      have hx : ∀ k : Fin _, α (x k) = α (x' k) := by
        intro k
        have hsub : SatConj α (Es k) := (satConj_iff _ _).mpr fun e he ↦ by
          apply hα e
          apply List.mem_cons_of_mem
          apply List.mem_cons_of_mem
          exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, he⟩
        have hpk := (isPropagationExplanation_iff _ _ _).mp (ih k)
        exact (satLit_varEqLit α _ _).mp ((conjEntailsLit_iff _ _).mp hpk.2 α hsub)
      exact (satLit_varEqLit α y y').mpr
        (equivalence_detection_rule f x x' y y' α hx hsat_y hsat_y')

/-- Conflict-explanation soundness of the equivalence inference module (`main.tex:974`):
if `y = y'` is derived with explanation `E` and `y ≠ y'` is asserted in `A`, then
`(y ≠ y') :: E` is a sound conflict explanation for `A`. -/
public theorem equivConflict_sound {A E : List (PolyLit σ p)} {y y' : σ}
    (h : EquivDeriv A y y' E) (hne : varNeLit y y' ∈ A) :
    IsConflictExplanation A (varNeLit y y' :: E) := by
  have hprop := (isPropagationExplanation_iff _ _ _).mp (equivDeriv_sound h)
  rw [isConflictExplanation_iff, conjSat_iff]
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact hne
    · exact hprop.1 e he
  · rintro ⟨α, hα⟩
    rw [satConj_iff] at hα
    have h1 : α y ≠ α y' := (satLit_varNeLit α y y').mp (hα _ (List.mem_cons_self ..))
    have h2 : α y = α y' := (satLit_varEqLit α y y').mp
      ((conjEntailsLit_iff _ _).mp hprop.2 α
        ((satConj_iff _ _).mpr fun e he ↦ hα e (List.mem_cons_of_mem _ he)))
    exact h1 h2

end EquivalenceRule

section Example4

variable (p : ℕ)

/-- Signal indices for Example 4 (`main.tex:491-513`): inputs `i₁, i₂`, intermediates
`t₁, t₂`, outputs `o₁, o₂`. -/
public abbrev ex4In (k : Fin 2) : Fin 2 ⊕ Fin 2 ⊕ Fin 2 := Sum.inl k

/-- Intermediate signal index `t_k` for Example 4 (`main.tex:491-513`). -/
public abbrev ex4Mid (k : Fin 2) : Fin 2 ⊕ Fin 2 ⊕ Fin 2 := Sum.inr (Sum.inl k)

/-- Output signal index `o_k` for Example 4 (`main.tex:491-513`). -/
public abbrev ex4Out (k : Fin 2) : Fin 2 ⊕ Fin 2 ⊕ Fin 2 := Sum.inr (Sum.inr k)

/-- The circuit `{t₁ = i₁², t₂ = i₂², o₁ = t₁ + t₂, o₂ = t₁ - t₂}` from Example 4
(`main.tex:491-513`). -/
public noncomputable def example4Circuit : CircuitConstraints (Fin 2) (Fin 2) (Fin 2) p :=
  [ MvPolynomial.X (ex4Mid 0) - MvPolynomial.X (ex4In 0) ^ 2,
    MvPolynomial.X (ex4Mid 1) - MvPolynomial.X (ex4In 1) ^ 2,
    MvPolynomial.X (ex4Out 0) - (MvPolynomial.X (ex4Mid 0) + MvPolynomial.X (ex4Mid 1)),
    MvPolynomial.X (ex4Out 1) - (MvPolynomial.X (ex4Mid 0) - MvPolynomial.X (ex4Mid 1)) ]

/-- The asserted unit literals from the doubled safety formula of Example 4
(`main.tex:496-501`). -/
public noncomputable def example4UnitLiterals :
    List (PolyLit (DoubledCircuitVar (Fin 2) (Fin 2) (Fin 2)) p) :=
  (example4Circuit p).map (fun f ↦ eqZeroLit (MvPolynomial.rename Sum.inl f)) ++
  (example4Circuit p).map (fun f ↦ eqZeroLit (MvPolynomial.rename Sum.inr f)) ++
  [varEqLit (Sum.inl (ex4In 0)) (Sum.inr (ex4In 0)),
   varEqLit (Sum.inl (ex4In 1)) (Sum.inr (ex4In 1))]

/-- Example 4, steps 1–3 (`main.tex:505-508`): `EquivDeriv` derives `o₁ = o₁'` from the
asserted circuit equations and input equalities. -/
public theorem example4_equiv_o1 :
    ∃ E, EquivDeriv (example4UnitLiterals p)
      (Sum.inl (ex4Out 0)) (Sum.inr (ex4Out 0)) E := by
  let A := example4UnitLiterals p
  let fSq : MvPolynomial (Fin 1) (ZMod p) := MvPolynomial.X 0 ^ 2
  let fAdd : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.X 0 + MvPolynomial.X 1
  have hi0 : EquivDeriv A (Sum.inl (ex4In 0)) (Sum.inr (ex4In 0))
      [varEqLit (Sum.inl (ex4In 0)) (Sum.inr (ex4In 0))] :=
    EquivDeriv.asserted (by simp [A, example4UnitLiterals])
  have hi1 : EquivDeriv A (Sum.inl (ex4In 1)) (Sum.inr (ex4In 1))
      [varEqLit (Sum.inl (ex4In 1)) (Sum.inr (ex4In 1))] :=
    EquivDeriv.asserted (by simp [A, example4UnitLiterals])
  have ht1_memL : eqZeroLit (MvPolynomial.X (Sum.inl (ex4Mid 0)) -
      MvPolynomial.rename (fun _ : Fin 1 ↦ Sum.inl (ex4In 0)) fSq) ∈ A := by
    simp [A, example4UnitLiterals, example4Circuit, fSq]
  have ht1_memR : eqZeroLit (MvPolynomial.X (Sum.inr (ex4Mid 0)) -
      MvPolynomial.rename (fun _ : Fin 1 ↦ Sum.inr (ex4In 0)) fSq) ∈ A := by
    simp [A, example4UnitLiterals, example4Circuit, fSq]
  have ht1 : ∃ E, EquivDeriv A (Sum.inl (ex4Mid 0)) (Sum.inr (ex4Mid 0)) E :=
    ⟨_, EquivDeriv.congr fSq (fun _ ↦ Sum.inl (ex4In 0)) (fun _ ↦ Sum.inr (ex4In 0))
      (Sum.inl (ex4Mid 0)) (Sum.inr (ex4Mid 0))
      (fun _ ↦ [varEqLit (Sum.inl (ex4In 0)) (Sum.inr (ex4In 0))])
      (fun k ↦ by fin_cases k; exact hi0) ht1_memL ht1_memR⟩
  have ht2_memL : eqZeroLit (MvPolynomial.X (Sum.inl (ex4Mid 1)) -
      MvPolynomial.rename (fun _ : Fin 1 ↦ Sum.inl (ex4In 1)) fSq) ∈ A := by
    simp [A, example4UnitLiterals, example4Circuit, fSq]
  have ht2_memR : eqZeroLit (MvPolynomial.X (Sum.inr (ex4Mid 1)) -
      MvPolynomial.rename (fun _ : Fin 1 ↦ Sum.inr (ex4In 1)) fSq) ∈ A := by
    simp [A, example4UnitLiterals, example4Circuit, fSq]
  have ht2 : ∃ E, EquivDeriv A (Sum.inl (ex4Mid 1)) (Sum.inr (ex4Mid 1)) E :=
    ⟨_, EquivDeriv.congr fSq (fun _ ↦ Sum.inl (ex4In 1)) (fun _ ↦ Sum.inr (ex4In 1))
      (Sum.inl (ex4Mid 1)) (Sum.inr (ex4Mid 1))
      (fun _ ↦ [varEqLit (Sum.inl (ex4In 1)) (Sum.inr (ex4In 1))])
      (fun k ↦ by fin_cases k; exact hi1) ht2_memL ht2_memR⟩
  rcases ht1 with ⟨Et1, hEt1⟩
  rcases ht2 with ⟨Et2, hEt2⟩
  have ho1_memL : eqZeroLit (MvPolynomial.X (Sum.inl (ex4Out 0)) -
      MvPolynomial.rename (fun k : Fin 2 ↦ Sum.inl (ex4Mid k)) fAdd) ∈ A := by
    simp [A, example4UnitLiterals, example4Circuit, fAdd]
  have ho1_memR : eqZeroLit (MvPolynomial.X (Sum.inr (ex4Out 0)) -
      MvPolynomial.rename (fun k : Fin 2 ↦ Sum.inr (ex4Mid k)) fAdd) ∈ A := by
    simp [A, example4UnitLiterals, example4Circuit, fAdd]
  refine ⟨_, EquivDeriv.congr fAdd (fun k ↦ Sum.inl (ex4Mid k)) (fun k ↦ Sum.inr (ex4Mid k))
    (Sum.inl (ex4Out 0)) (Sum.inr (ex4Out 0))
    (fun k ↦ if k = 0 then Et1 else Et2) (fun k ↦ ?_) ho1_memL ho1_memR⟩
  fin_cases k
  · simpa using hEt1
  · simpa using hEt2

/-- Example 4, steps 1, 2, 4 (`main.tex:505-509`): `EquivDeriv` derives `o₂ = o₂'` from the
asserted circuit equations and input equalities. -/
public theorem example4_equiv_o2 :
    ∃ E, EquivDeriv (example4UnitLiterals p)
      (Sum.inl (ex4Out 1)) (Sum.inr (ex4Out 1)) E := by
  let A := example4UnitLiterals p
  let fSq : MvPolynomial (Fin 1) (ZMod p) := MvPolynomial.X 0 ^ 2
  let fSub : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.X 0 - MvPolynomial.X 1
  have hi0 : EquivDeriv A (Sum.inl (ex4In 0)) (Sum.inr (ex4In 0))
      [varEqLit (Sum.inl (ex4In 0)) (Sum.inr (ex4In 0))] :=
    EquivDeriv.asserted (by simp [A, example4UnitLiterals])
  have hi1 : EquivDeriv A (Sum.inl (ex4In 1)) (Sum.inr (ex4In 1))
      [varEqLit (Sum.inl (ex4In 1)) (Sum.inr (ex4In 1))] :=
    EquivDeriv.asserted (by simp [A, example4UnitLiterals])
  have ht1_memL : eqZeroLit (MvPolynomial.X (Sum.inl (ex4Mid 0)) -
      MvPolynomial.rename (fun _ : Fin 1 ↦ Sum.inl (ex4In 0)) fSq) ∈ A := by
    simp [A, example4UnitLiterals, example4Circuit, fSq]
  have ht1_memR : eqZeroLit (MvPolynomial.X (Sum.inr (ex4Mid 0)) -
      MvPolynomial.rename (fun _ : Fin 1 ↦ Sum.inr (ex4In 0)) fSq) ∈ A := by
    simp [A, example4UnitLiterals, example4Circuit, fSq]
  have ht1 : ∃ E, EquivDeriv A (Sum.inl (ex4Mid 0)) (Sum.inr (ex4Mid 0)) E :=
    ⟨_, EquivDeriv.congr fSq (fun _ ↦ Sum.inl (ex4In 0)) (fun _ ↦ Sum.inr (ex4In 0))
      (Sum.inl (ex4Mid 0)) (Sum.inr (ex4Mid 0))
      (fun _ ↦ [varEqLit (Sum.inl (ex4In 0)) (Sum.inr (ex4In 0))])
      (fun k ↦ by fin_cases k; exact hi0) ht1_memL ht1_memR⟩
  have ht2_memL : eqZeroLit (MvPolynomial.X (Sum.inl (ex4Mid 1)) -
      MvPolynomial.rename (fun _ : Fin 1 ↦ Sum.inl (ex4In 1)) fSq) ∈ A := by
    simp [A, example4UnitLiterals, example4Circuit, fSq]
  have ht2_memR : eqZeroLit (MvPolynomial.X (Sum.inr (ex4Mid 1)) -
      MvPolynomial.rename (fun _ : Fin 1 ↦ Sum.inr (ex4In 1)) fSq) ∈ A := by
    simp [A, example4UnitLiterals, example4Circuit, fSq]
  have ht2 : ∃ E, EquivDeriv A (Sum.inl (ex4Mid 1)) (Sum.inr (ex4Mid 1)) E :=
    ⟨_, EquivDeriv.congr fSq (fun _ ↦ Sum.inl (ex4In 1)) (fun _ ↦ Sum.inr (ex4In 1))
      (Sum.inl (ex4Mid 1)) (Sum.inr (ex4Mid 1))
      (fun _ ↦ [varEqLit (Sum.inl (ex4In 1)) (Sum.inr (ex4In 1))])
      (fun k ↦ by fin_cases k; exact hi1) ht2_memL ht2_memR⟩
  rcases ht1 with ⟨Et1, hEt1⟩
  rcases ht2 with ⟨Et2, hEt2⟩
  have ho2_memL : eqZeroLit (MvPolynomial.X (Sum.inl (ex4Out 1)) -
      MvPolynomial.rename (fun k : Fin 2 ↦ Sum.inl (ex4Mid k)) fSub) ∈ A := by
    simp [A, example4UnitLiterals, example4Circuit, fSub]
  have ho2_memR : eqZeroLit (MvPolynomial.X (Sum.inr (ex4Out 1)) -
      MvPolynomial.rename (fun k : Fin 2 ↦ Sum.inr (ex4Mid k)) fSub) ∈ A := by
    simp [A, example4UnitLiterals, example4Circuit, fSub]
  refine ⟨_, EquivDeriv.congr fSub (fun k ↦ Sum.inl (ex4Mid k)) (fun k ↦ Sum.inr (ex4Mid k))
    (Sum.inl (ex4Out 1)) (Sum.inr (ex4Out 1))
    (fun k ↦ if k = 0 then Et1 else Et2) (fun k ↦ ?_) ho2_memL ho2_memR⟩
  fin_cases k
  · simpa using hEt1
  · simpa using hEt2

/-- Example 4 (`main.tex:491-513`): the doubled safety formula is unsatisfiable over
every `ZMod p`. -/
public theorem example4_safetyFormula_unsat :
    ¬ CNFSat (safetyFormula (List.finRange 2) (List.finRange 2) (example4Circuit p)) := by
  rw [cnfSat_iff]
  rintro ⟨α, hα⟩
  rw [satCNF_iff] at hα
  have hunit : SatConj α (example4UnitLiterals p) := (satConj_iff _ _).mpr fun ℓ hℓ ↦ by
    have hc : [ℓ] ∈ safetyFormula (List.finRange 2) (List.finRange 2) (example4Circuit p) := by
      simp only [example4UnitLiterals, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hℓ
      simp only [safetyFormula, List.mem_append, List.mem_map, List.mem_finRange, true_and]
      rcases hℓ with (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | (rfl | rfl)
      · exact Or.inl (Or.inl (Or.inl ⟨f, hf, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨f, hf, rfl⟩))
      · exact Or.inl (Or.inr ⟨0, rfl⟩)
      · exact Or.inl (Or.inr ⟨1, rfl⟩)
    rcases (satClause_iff _ _).mp (hα [ℓ] hc) with ⟨ℓ', hℓ', hsat⟩
    rw [List.mem_singleton] at hℓ'
    rwa [← hℓ']
  rcases example4_equiv_o1 p with ⟨E1, hE1⟩
  rcases example4_equiv_o2 p with ⟨E2, hE2⟩
  have ho1 : α (Sum.inl (ex4Out 0)) = α (Sum.inr (ex4Out 0)) := by
    have hp := (isPropagationExplanation_iff _ _ _).mp (equivDeriv_sound hE1)
    exact (satLit_varEqLit α _ _).mp ((conjEntailsLit_iff _ _).mp hp.2 α
      ((satConj_iff _ _).mpr fun e he ↦ (satConj_iff _ _).mp hunit e (hp.1 e he)))
  have ho2 : α (Sum.inl (ex4Out 1)) = α (Sum.inr (ex4Out 1)) := by
    have hp := (isPropagationExplanation_iff _ _ _).mp (equivDeriv_sound hE2)
    exact (satLit_varEqLit α _ _).mp ((conjEntailsLit_iff _ _).mp hp.2 α
      ((satConj_iff _ _).mpr fun e he ↦ (satConj_iff _ _).mp hunit e (hp.1 e he)))
  have hdisj : (List.finRange 2).map (fun k ↦ varNeLit (p := p)
      (Sum.inl (ex4Out k)) (Sum.inr (ex4Out k))) ∈
      safetyFormula (List.finRange 2) (List.finRange 2) (example4Circuit p) := by
    simp [safetyFormula, ex4Out]
  rcases (satClause_iff _ _).mp (hα _ hdisj) with ⟨ℓ, hℓ, hsat⟩
  rw [List.mem_map] at hℓ
  rcases hℓ with ⟨k, _, rfl⟩
  rw [satLit_varNeLit] at hsat
  fin_cases k
  · exact hsat ho1
  · exact hsat ho2

/-- Example 4 (`main.tex:491-513`): the circuit `{t₁ = i₁², t₂ = i₂², o₁ = t₁ + t₂,
o₂ = t₁ - t₂}` is safe over every `ZMod p`. -/
public theorem example4_circuit_safe : IsCircuitSafe (example4Circuit p) := by
  by_contra hunsafe
  exact example4_safetyFormula_unsat p
    ((circuit_unsafe_iff_safetyFormula_sat (List.finRange 2) (List.finRange 2)
      List.mem_finRange List.mem_finRange (example4Circuit p)).mpr hunsafe)

end Example4

end Papers.arxiv_2604_26709

end
