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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2604_26709.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Prime Field Linear Module (`arXiv:2604.26709`, §3.2)

Formalization of the prime field linear module from Section 3.2 (`main.tex:354-482`):
preprocessing decomposition into `F ∧ G ∧ H` (domain constraints, slack linear definitions,
and monomial definitions), linear abstraction soundness, solved-form simplex-style tableau
with pivot equivalence, Algorithm 1 (`alg:solver`, Heavy Consistency Check, `main.tex:420-453`)
with invariant preservation, termination progress on fixed variables, conflict explanation
soundness, compatible value existence under `|D(y)| + |D(x)| < p` (plus small-prime sharpness),
the four theory propagation rules (`main.tex:476`), and Examples 2 and 3 (`main.tex:359-393`).

## Main definitions

- `LinVar`, `FullVar`, `abstractLinForm`, `preprocessCNF`, `preprocessG`, `preprocessH`:
  formal `F ∧ G ∧ H` preprocessing decomposition (`main.tex:364-367`).
- `Tableau`, `Tableau.Sat`, `Tableau.evalFromNonBasic`, `Tableau.pivot`: solved-form linear
  tableau over `ZMod p` and basis-swap pivot operation (`main.tex:409-413, 436`).
- `DomainConstraints`, `LinearInvariant`: domain constraint store and solver invariant
  (`main.tex:397-416`).
- `heavyCheck`: Algorithm 1 (Heavy Consistency Check, `main.tex:420-453`).

## Main results

- `preprocess_equisatisfiable`: equisatisfiability of `φ` with `F ∧ G ∧ H` (`main.tex:364-367`).
- `linear_abstraction_unsat_sound`, `linear_abstraction_leaf_sat_sound`: soundness of the
  linear abstraction for conflicts and `H`-verified leaf models (`main.tex:126, 463-473`).
- `Tableau.pivot_sat_iff`: pivoting preserves the exact solution set of the tableau.
- `pivotUpdate_preserves_invariant`, `pivotUpdate_fixedNonBasic_card_lt`: Line 8 preserves
  `LinearInvariant` and strictly increases the number of fixed non-basic variables.
- `exists_compatible_value`, `diseqUpdate_preserves_invariant`,
  `alg1_line13_small_prime_sharpness`: Line 13 compatible-value existence when
  `|D(y)| + |D(x)| < p`, invariant preservation, and sharpness at `p = 2`.
- `alg1_line9_unsat_sound`, `alg1_line14_unsat_sound`, `alg1_line15_sat_sound`,
  `heavyCheck_sound`: full soundness of Algorithm 1 and its conflict explanations
  (`main.tex:455-473`).
- `prop_diseq_of_eq`, `prop_monomial_zero`, `prop_monomial_all_fixed`, `prop_unit_linear`:
  soundness of all four theory propagation rules (`main.tex:476`).
- `example2_unsat`, `example2_linear_abstraction_unsat`, `example3_decomposition_equisat`:
  verification of Examples 2 and 3 (`main.tex:359-393`).
-/

public section

namespace Papers.arxiv_2604_26709

open MvPolynomial

section Preprocessing

variable {σ : Type*} {p : ℕ}

/-- Linearized variable space: original variables `Sum.inl x` together with auxiliary
monomial variables `Sum.inr m` for non-linear monomials `m` (`main.tex:366`). -/
public abbrev LinVar (σ : Type*) : Type _ := σ ⊕ (σ →₀ ℕ)

/-- Full preprocessed variable space: linear variables `Sum.inl v` plus auxiliary slack
variables `Sum.inr g` for linear forms `g` (`main.tex:366`). -/
public abbrev FullVar (σ : Type*) (p : ℕ) : Type _ := LinVar σ ⊕ (LinVar σ →₀ ZMod p)

/-- Map a monomial `m : σ →₀ ℕ` to its variable in `LinVar σ`:
`none` for the constant monomial `0`, `some (Sum.inl x)` for a single variable `x`,
and `some (Sum.inr m)` for a non-linear monomial (`main.tex:366`). -/
public noncomputable def monomialToLinVar (m : σ →₀ ℕ) : Option (LinVar σ) := by
  classical
  exact if m = 0 then none
  else if h : ∃ x : σ, m = Finsupp.single x 1 then some (Sum.inl h.choose)
  else some (Sum.inr m)

/-- Linear abstraction `g` of the non-constant part of a polynomial `f` (`main.tex:366`). -/
public noncomputable def abstractLinForm (f : MvPolynomial σ (ZMod p)) :
    LinVar σ →₀ ZMod p := by
  classical
  exact ∑ m ∈ f.support,
    match monomialToLinVar m with
    | none => 0
    | some v => Finsupp.single v (f.coeff m)

/-- Non-linear monomials occurring in a polynomial `f`. -/
public noncomputable def nonlinearMonomials (f : MvPolynomial σ (ZMod p)) : List (σ →₀ ℕ) := by
  classical
  exact f.support.toList.filterMap fun m ↦
    match monomialToLinVar m with
    | some (Sum.inr m') => some m'
    | _ => none

/-- Linear equation `s_g - ∑ c_v * v = 0` belonging to `G` (`main.tex:366`). -/
public noncomputable def slackEqLit (g : LinVar σ →₀ ZMod p) : PolyLit (FullVar σ p) p :=
  eqZeroLit (MvPolynomial.X (Sum.inr g) -
    g.sum fun v c ↦ MvPolynomial.C c * MvPolynomial.X (Sum.inl v))

/-- Monomial equation `v_m - ∏ x^{m(x)} = 0` belonging to `H` (`main.tex:366`). -/
public noncomputable def monomialEqLit (m : σ →₀ ℕ) : PolyLit (FullVar σ p) p :=
  eqZeroLit (MvPolynomial.X (Sum.inl (Sum.inr m)) -
    MvPolynomial.rename (fun x ↦ Sum.inl (Sum.inl x)) (MvPolynomial.monomial m 1))

/-- Preprocessed domain constraint for a polynomial literal `ℓ` (`main.tex:366`):
`s_g = -(f.coeff 0)` or `s_g ≠ -(f.coeff 0)` where `g = abstractLinForm f`. -/
public noncomputable def preprocessLit (ℓ : PolyLit σ p) : PolyLit (FullVar σ p) p :=
  let g := abstractLinForm ℓ.1
  let k : ZMod p := -(ℓ.1.coeff 0)
  if ℓ.2 then domEqLit (Sum.inr g) k else domNeLit (Sum.inr g) k

/-- Preprocessed domain-constraint CNF `F` (`main.tex:366`). -/
public noncomputable def preprocessCNF (φ : PolyCNF σ p) : PolyCNF (FullVar σ p) p :=
  φ.map (fun c ↦ c.map preprocessLit)

/-- Linear slack definitions `G` collected from all atoms in `φ` (`main.tex:366`). -/
public noncomputable def preprocessG (φ : PolyCNF σ p) : List (PolyLit (FullVar σ p) p) :=
  (φ.flatMap (fun c ↦ c.map fun ℓ ↦ abstractLinForm ℓ.1)).map slackEqLit

/-- Monomial definitions `H` collected from all atoms in `φ` (`main.tex:366`). -/
public noncomputable def preprocessH (φ : PolyCNF σ p) : List (PolyLit (FullVar σ p) p) :=
  (φ.flatMap (fun c ↦ c.flatMap fun ℓ ↦ nonlinearMonomials ℓ.1)).map monomialEqLit

/-- Canonical extension of an original assignment `α : σ → ZMod p` to all auxiliary
monomial and slack variables in `FullVar σ p`. -/
public noncomputable def extendAssign (α : σ → ZMod p) : FullVar σ p → ZMod p
  | Sum.inl (Sum.inl x) => α x
  | Sum.inl (Sum.inr m) => MvPolynomial.eval α (MvPolynomial.monomial m 1)
  | Sum.inr g => g.sum fun v c ↦ c *
      match v with
      | Sum.inl x => α x
      | Sum.inr m => MvPolynomial.eval α (MvPolynomial.monomial m 1)

/-- Restrict a `FullVar σ p` assignment back to the original variables `σ`. -/
public def restrictAssign (β : FullVar σ p → ZMod p) : σ → ZMod p :=
  fun x ↦ β (Sum.inl (Sum.inl x))

private lemma eval_abstractLinForm_eq (f : MvPolynomial σ (ZMod p))
    (β : FullVar σ p → ZMod p)
    (hG : SatLit β (slackEqLit (abstractLinForm f)))
    (hH : ∀ m ∈ nonlinearMonomials f, SatLit β (monomialEqLit m)) :
    β (Sum.inr (abstractLinForm f)) - (-(f.coeff 0)) =
      MvPolynomial.eval (restrictAssign β) f := by
  classical
  have hs : β (Sum.inr (abstractLinForm f)) =
      (abstractLinForm f).sum fun v c ↦ c * β (Sum.inl v) := by
    rw [slackEqLit, satLit_eqZeroLit, map_sub, MvPolynomial.eval_X, sub_eq_zero] at hG
    rw [hG, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [hs, sub_neg_eq_add]
  have hlin : (abstractLinForm f).sum (fun v c ↦ c * β (Sum.inl v)) =
      ∑ m ∈ f.support,
        match monomialToLinVar m with
        | none => 0
        | some v => f.coeff m * β (Sum.inl v) := by
    unfold abstractLinForm
    let evalLin : (LinVar σ →₀ ZMod p) →+ ZMod p :=
      (Finsupp.linearCombination (ZMod p) (fun v ↦ β (Sum.inl v))).toAddMonoidHom
    have hev_eq : ∀ g : LinVar σ →₀ ZMod p,
        g.sum (fun v c ↦ c * β (Sum.inl v)) = evalLin g := by
      intro g
      simp [evalLin, Finsupp.linearCombination_apply]
    rw [hev_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    cases monomialToLinVar m with
    | none => simp
    | some v => simp [← hev_eq, Finsupp.sum_single_index]
  rw [hlin]
  have hf_eval : MvPolynomial.eval (restrictAssign β) f =
      ∑ m ∈ f.support,
        f.coeff m * MvPolynomial.eval (restrictAssign β) (MvPolynomial.monomial m 1) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [MvPolynomial.eval_monomial]
  rw [hf_eval]
  have hterm : ∀ m ∈ f.support,
      (match monomialToLinVar m with
        | none => 0
        | some v => f.coeff m * β (Sum.inl v)) =
      if m = 0 then 0
      else f.coeff m * MvPolynomial.eval (restrictAssign β) (MvPolynomial.monomial m 1) := by
    intro m hm
    unfold monomialToLinVar
    split_ifs with hm0 hsingle
    · rfl
    · dsimp only
      congr 1
      have hx : m = Finsupp.single hsingle.choose 1 := hsingle.choose_spec
      conv_rhs => rw [hx]
      simp [MvPolynomial.eval_monomial, restrictAssign, Finsupp.prod_single_index]
    · dsimp only
      have hmem : m ∈ nonlinearMonomials f := by
        unfold nonlinearMonomials
        rw [List.mem_filterMap]
        refine ⟨m, Finset.mem_toList.mpr hm, ?_⟩
        unfold monomialToLinVar
        simp [hm0, hsingle]
      have hm_sat := hH m hmem
      rw [monomialEqLit, satLit_eqZeroLit, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_rename,
        sub_eq_zero] at hm_sat
      rw [hm_sat]
      rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases h0 : (0 : σ →₀ ℕ) ∈ f.support
  · rw [← Finset.add_sum_erase _ _ h0]
    simp only [↓reduceIte, zero_add]
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one, one_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_ne : m ≠ 0 := (Finset.mem_erase.mp hm).1
    simp [hm_ne]
  · have hc0 : f.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
    rw [hc0, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_ne : m ≠ 0 := fun h ↦ h0 (h ▸ hm)
    simp [hm_ne]

private lemma satLit_extendAssign_slack (α : σ → ZMod p) (g : LinVar σ →₀ ZMod p) :
    SatLit (extendAssign α) (slackEqLit g) := by
  rw [slackEqLit, satLit_eqZeroLit, map_sub, MvPolynomial.eval_X, sub_eq_zero]
  simp only [extendAssign, Finsupp.sum, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases v with x | m <;> rfl

private lemma satLit_extendAssign_monomial (α : σ → ZMod p) (m : σ →₀ ℕ) :
    SatLit (extendAssign α) (monomialEqLit m) := by
  rw [monomialEqLit, satLit_eqZeroLit, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_rename,
    sub_eq_zero]
  rfl

private lemma satLit_extendAssign_preprocessLit {α : σ → ZMod p} {ℓ : PolyLit σ p}
    (hsat : SatLit α ℓ) :
    SatLit (extendAssign α) (preprocessLit ℓ) := by
  have hev := eval_abstractLinForm_eq ℓ.1 (extendAssign α)
    (satLit_extendAssign_slack α _) (fun m _ ↦ satLit_extendAssign_monomial α m)
  have hres : restrictAssign (extendAssign α) = α := rfl
  rw [hres] at hev
  rcases ℓ with ⟨f, b⟩
  cases b
  · simp only [preprocessLit, Bool.false_eq_true, ↓reduceIte, satLit_domNeLit]
    rw [satLit_iff] at hsat
    simp only [Bool.false_eq_true, ↓reduceIte] at hsat
    intro heq
    exact hsat (by rw [← hev, heq, sub_self])
  · simp only [preprocessLit, ↓reduceIte, satLit_domEqLit]
    rw [satLit_iff] at hsat
    simp only [↓reduceIte] at hsat
    exact sub_eq_zero.mp (hev.trans hsat)

/-- Equisatisfiability of the `F ∧ G ∧ H` preprocessing decomposition (`main.tex:364-367`):
a polynomial CNF `φ` is satisfiable over `ZMod p` if and only if there exists an assignment
`β : FullVar σ p → ZMod p` satisfying `F ∧ G ∧ H`. -/
public theorem preprocess_equisatisfiable (φ : PolyCNF σ p) :
    CNFSat φ ↔
      ∃ β : FullVar σ p → ZMod p,
        SatCNF β (preprocessCNF φ) ∧ SatConj β (preprocessG φ) ∧ SatConj β (preprocessH φ) := by
  rw [cnfSat_iff]
  constructor
  · rintro ⟨α, hα⟩
    rw [satCNF_iff] at hα
    refine ⟨extendAssign α, ?_, ?_, ?_⟩
    · rw [satCNF_iff]
      intro c' hc'
      rw [preprocessCNF, List.mem_map] at hc'
      rcases hc' with ⟨c, hc, rfl⟩
      rcases (satClause_iff _ _).mp (hα c hc) with ⟨ℓ, hℓ, hsat⟩
      rw [satClause_iff]
      exact ⟨preprocessLit ℓ, List.mem_map_of_mem hℓ, satLit_extendAssign_preprocessLit hsat⟩
    · rw [satConj_iff]
      intro ℓ hℓ
      rw [preprocessG, List.mem_map] at hℓ
      rcases hℓ with ⟨g, _, rfl⟩
      exact satLit_extendAssign_slack α g
    · rw [satConj_iff]
      intro ℓ hℓ
      rw [preprocessH, List.mem_map] at hℓ
      rcases hℓ with ⟨m, _, rfl⟩
      exact satLit_extendAssign_monomial α m
  · rintro ⟨β, hF, hG, hH⟩
    rw [satCNF_iff] at hF
    rw [satConj_iff] at hG hH
    refine ⟨restrictAssign β, (satCNF_iff _ _).mpr fun c hc ↦ ?_⟩
    have hc' : c.map preprocessLit ∈ preprocessCNF φ := List.mem_map_of_mem hc
    rcases (satClause_iff _ _).mp (hF _ hc') with ⟨ℓ', hℓ', hsat'⟩
    rw [List.mem_map] at hℓ'
    rcases hℓ' with ⟨ℓ, hℓ, rfl⟩
    rw [satClause_iff]
    refine ⟨ℓ, hℓ, ?_⟩
    have hGℓ : SatLit β (slackEqLit (abstractLinForm ℓ.1)) := by
      apply hG
      rw [preprocessG, List.mem_map]
      refine ⟨abstractLinForm ℓ.1, ?_, rfl⟩
      rw [List.mem_flatMap]
      exact ⟨c, hc, List.mem_map_of_mem hℓ⟩
    have hHℓ : ∀ m ∈ nonlinearMonomials ℓ.1, SatLit β (monomialEqLit m) := by
      intro m hm
      apply hH
      rw [preprocessH, List.mem_map]
      refine ⟨m, ?_, rfl⟩
      rw [List.mem_flatMap]
      exact ⟨c, hc, List.mem_flatMap.mpr ⟨ℓ, hℓ, hm⟩⟩
    have hev := eval_abstractLinForm_eq ℓ.1 β hGℓ hHℓ
    rcases ℓ with ⟨f, b⟩
    cases b
    · simp only [preprocessLit, Bool.false_eq_true, ↓reduceIte, satLit_domNeLit] at hsat'
      rw [satLit_iff]
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro h0
      exact hsat' (sub_eq_zero.mp (hev.trans h0))
    · simp only [preprocessLit, ↓reduceIte, satLit_domEqLit] at hsat'
      rw [satLit_iff]
      simp only [↓reduceIte]
      rw [← hev, hsat', sub_self]

/-- Soundness of conflicts in the linear abstraction (`main.tex:126, 463-467`):
if the abstracted literals `A.map preprocessLit` together with the slack definitions `G`
are unsatisfiable, then the original polynomial literal conjunction `A` is unsatisfiable. -/
public theorem linear_abstraction_unsat_sound (A : List (PolyLit σ p))
    (hunsat : ¬ ConjSat
      (A.map preprocessLit ++ A.map (fun ℓ ↦ slackEqLit (abstractLinForm ℓ.1)))) :
    ¬ ConjSat A := by
  rw [conjSat_iff] at hunsat ⊢
  rintro ⟨α, hα⟩
  rw [satConj_iff] at hα
  apply hunsat
  refine ⟨extendAssign α, (satConj_iff _ _).mpr fun ℓ' hℓ' ↦ ?_⟩
  rcases List.mem_append.mp hℓ' with h1 | h2
  · rw [List.mem_map] at h1
    rcases h1 with ⟨ℓ, hℓ, rfl⟩
    exact satLit_extendAssign_preprocessLit (hα ℓ hℓ)
  · rw [List.mem_map] at h2
    rcases h2 with ⟨ℓ, _, rfl⟩
    exact satLit_extendAssign_slack α _

/-- Soundness of leaf models verified against `H` (`main.tex:469-473`):
if `β` satisfies `M ++ preprocessG φ ++ preprocessH φ` where `M` covers every clause of
`preprocessCNF φ`, then `restrictAssign β` satisfies the original CNF `φ`. -/
public theorem linear_abstraction_leaf_sat_sound {φ : PolyCNF σ p}
    {M : List (PolyLit (FullVar σ p) p)}
    (hleaf : ∀ c ∈ preprocessCNF φ, ∃ ℓ ∈ c, ℓ ∈ M)
    {β : FullVar σ p → ZMod p}
    (hM : SatConj β M) (hG : SatConj β (preprocessG φ)) (hH : SatConj β (preprocessH φ)) :
    SatCNF (restrictAssign β) φ := by
  have hF : SatCNF β (preprocessCNF φ) := satCNF_of_leaf_assignment hleaf hM
  rw [satCNF_iff] at hF ⊢
  rw [satConj_iff] at hG hH
  intro c hc
  have hc' : c.map preprocessLit ∈ preprocessCNF φ := List.mem_map_of_mem hc
  rcases (satClause_iff _ _).mp (hF _ hc') with ⟨ℓ', hℓ', hsat'⟩
  rw [List.mem_map] at hℓ'
  rcases hℓ' with ⟨ℓ, hℓ, rfl⟩
  rw [satClause_iff]
  refine ⟨ℓ, hℓ, ?_⟩
  have hGℓ : SatLit β (slackEqLit (abstractLinForm ℓ.1)) := by
    apply hG; rw [preprocessG, List.mem_map]
    exact ⟨abstractLinForm ℓ.1, List.mem_flatMap.mpr ⟨c, hc, List.mem_map_of_mem hℓ⟩, rfl⟩
  have hHℓ : ∀ m ∈ nonlinearMonomials ℓ.1, SatLit β (monomialEqLit m) := by
    intro m hm; apply hH; rw [preprocessH, List.mem_map]
    exact ⟨m, List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨ℓ, hℓ, hm⟩⟩, rfl⟩
  have hev := eval_abstractLinForm_eq ℓ.1 β hGℓ hHℓ
  rcases ℓ with ⟨f, b⟩
  cases b
  · simp only [preprocessLit, Bool.false_eq_true, ↓reduceIte, satLit_domNeLit] at hsat'
    rw [satLit_iff]; simp only [Bool.false_eq_true, ↓reduceIte]
    intro h0; exact hsat' (sub_eq_zero.mp (hev.trans h0))
  · simp only [preprocessLit, ↓reduceIte, satLit_domEqLit] at hsat'
    rw [satLit_iff]; simp only [↓reduceIte]
    rw [← hev, hsat', sub_self]

/-- Soundness of a model `β` of the linearized literal conjunction `A.map preprocessLit`,
its slack equations `G`, and its monomial equations `H` (`main.tex:469-473`):
`restrictAssign β` satisfies the original polynomial literal conjunction `A`. -/
public theorem linear_abstraction_conj_sat_sound {A : List (PolyLit σ p)}
    {β : FullVar σ p → ZMod p}
    (hM : SatConj β (A.map preprocessLit))
    (hG : SatConj β (A.map fun ℓ ↦ slackEqLit (abstractLinForm ℓ.1)))
    (hH : SatConj β ((A.flatMap fun ℓ ↦ nonlinearMonomials ℓ.1).map monomialEqLit)) :
    SatConj (restrictAssign β) A := by
  rw [satConj_iff] at hM hG hH ⊢
  intro ℓ hℓ
  have hsat' := hM _ (List.mem_map_of_mem hℓ)
  have hGℓ := hG _ (List.mem_map_of_mem hℓ)
  have hHℓ : ∀ m ∈ nonlinearMonomials ℓ.1, SatLit β (monomialEqLit m) :=
    fun m hm ↦ hH _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨ℓ, hℓ, hm⟩))
  have hev := eval_abstractLinForm_eq ℓ.1 β hGℓ hHℓ
  rcases ℓ with ⟨f, b⟩
  cases b
  · simp only [preprocessLit, Bool.false_eq_true, ↓reduceIte, satLit_domNeLit] at hsat'
    rw [satLit_iff]; simp only [Bool.false_eq_true, ↓reduceIte]
    intro h0; exact hsat' (sub_eq_zero.mp (hev.trans h0))
  · simp only [preprocessLit, ↓reduceIte, satLit_domEqLit] at hsat'
    rw [satLit_iff]; simp only [↓reduceIte]
    rw [← hev, hsat', sub_self]

/-- Forward direction for the linearized conjunction abstraction (`main.tex:364-367`):
any model `α` of `A` extends via `extendAssign α` to a model of `A.map preprocessLit`,
its slack equations `G`, and its monomial equations `H`. -/
public theorem extendAssign_sat_abstraction {A : List (PolyLit σ p)} {α : σ → ZMod p}
    (hα : SatConj α A) :
    SatConj (extendAssign α) (A.map preprocessLit) ∧
    SatConj (extendAssign α) (A.map fun ℓ ↦ slackEqLit (abstractLinForm ℓ.1)) ∧
    SatConj (extendAssign α)
      ((A.flatMap fun ℓ ↦ nonlinearMonomials ℓ.1).map monomialEqLit) := by
  rw [satConj_iff] at hα
  refine ⟨(satConj_iff _ _).mpr ?_, (satConj_iff _ _).mpr ?_, (satConj_iff _ _).mpr ?_⟩
  · intro ℓ' hℓ'
    rw [List.mem_map] at hℓ'
    rcases hℓ' with ⟨ℓ, hℓ, rfl⟩
    exact satLit_extendAssign_preprocessLit (hα ℓ hℓ)
  · intro ℓ' hℓ'
    rw [List.mem_map] at hℓ'
    rcases hℓ' with ⟨ℓ, _, rfl⟩
    exact satLit_extendAssign_slack α _
  · intro ℓ' hℓ'
    rw [List.mem_map] at hℓ'
    rcases hℓ' with ⟨m, _, rfl⟩
    exact satLit_extendAssign_monomial α m

end Preprocessing

section TableauAndAlgorithm1

variable {V : Type*} {p : ℕ}

/-- A simplex-style solved-form linear tableau over `ZMod p` (`main.tex:409-413`):
each basic variable `x ∈ basic` is expressed as `x = ∑ y, row x y * y` with every
variable in `(row x).support` being non-basic. -/
@[ext]
public structure Tableau (V : Type*) (p : ℕ) where
  /-- Finite set of basic (solved) variables. -/
  basic : Finset V
  /-- Linear combination defining each basic variable in terms of non-basic variables. -/
  row : V → V →₀ ZMod p
  /-- Solved-form invariant: RHS variables of every basic row are non-basic. -/
  row_support_nonBasic : ∀ x ∈ basic, ∀ y ∈ (row x).support, y ∉ basic

/-- An assignment `σ : V → ZMod p` satisfies the tableau `T` if every basic variable equals
its defining linear combination of non-basic variables (`main.tex:412, 416`). -/
public def Tableau.Sat (T : Tableau V p) (σ : V → ZMod p) : Prop :=
  ∀ x ∈ T.basic, σ x = (T.row x).sum fun y c ↦ c * σ y

/-- Recompute basic variable values from the non-basic values of `σ` (`main.tex:412`). -/
public noncomputable def Tableau.evalFromNonBasic [DecidableEq V] (T : Tableau V p)
    (σ : V → ZMod p) : V → ZMod p :=
  fun v ↦ if v ∈ T.basic then (T.row v).sum fun y c ↦ c * σ y else σ v

/-- On non-basic variables, `evalFromNonBasic` leaves `σ` unchanged. -/
public theorem Tableau.evalFromNonBasic_of_notMem [DecidableEq V] (T : Tableau V p)
    (σ : V → ZMod p) {v : V} (hv : v ∉ T.basic) :
    T.evalFromNonBasic σ v = σ v := by
  simp [Tableau.evalFromNonBasic, hv]

/-- `evalFromNonBasic T σ` always satisfies the tableau `T` (`main.tex:412`). -/
public theorem Tableau.evalFromNonBasic_sat [DecidableEq V] (T : Tableau V p)
    (σ : V → ZMod p) : T.Sat (T.evalFromNonBasic σ) := by
  intro x hx
  simp only [Tableau.evalFromNonBasic, hx, ↓reduceIte, Finsupp.sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy_nb : y ∉ T.basic := T.row_support_nonBasic x hx y hy
  simp [hy_nb]

/-- Pivot (swap) basic variable `x ∈ T.basic` with non-basic variable `y ∉ T.basic`
having nonzero coefficient `T.row x y ≠ 0` (`main.tex:436`). -/
public noncomputable def Tableau.pivot [DecidableEq V] [Fact p.Prime]
    (T : Tableau V p) (x y : V) (hx : x ∈ T.basic) (hy : y ∉ T.basic)
    (hcoeff : T.row x y ≠ 0) : Tableau V p where
  basic := insert y (T.basic.erase x)
  row :=
    let cInv : ZMod p := (T.row x y)⁻¹
    let newRowY : V →₀ ZMod p := cInv • (Finsupp.single x 1 - (T.row x).erase y)
    fun w ↦
      if w = y then newRowY
      else (T.row w).erase y + (T.row w y) • newRowY
  row_support_nonBasic := by
    intro w hw z hz
    set cInv : ZMod p := (T.row x y)⁻¹
    set newRowY : V →₀ ZMod p := cInv • (Finsupp.single x 1 - (T.row x).erase y)
    have hnewRowY_nb : ∀ u ∈ newRowY.support, u ∉ insert y (T.basic.erase x) := by
      intro u hu
      have hu' : u ∈ (Finsupp.single x (1 : ZMod p) - (T.row x).erase y).support :=
        Finsupp.support_smul hu
      rw [Finset.mem_insert, Finset.mem_erase]
      rintro (huy | ⟨hux, huB⟩)
      · subst huy
        have hux : u ≠ x := fun h ↦ hy (h ▸ hx)
        rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply,
          Finsupp.erase_same] at hu'
        simp [hux.symm] at hu'
      · rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply,
          Finsupp.erase_apply] at hu'
        have hzero : T.row x u = 0 := by
          by_contra hne
          exact T.row_support_nonBasic x hx u (Finsupp.mem_support_iff.mpr hne) huB
        simp [Ne.symm hux, hzero] at hu'
    by_cases hwy : w = y
    · simp only [hwy, ↓reduceIte] at hz
      exact hnewRowY_nb z hz
    · simp only [hwy, ↓reduceIte] at hz
      have hwB : w ∈ T.basic := by
        rw [Finset.mem_insert, Finset.mem_erase] at hw
        rcases hw with rfl | ⟨_, hwB⟩
        · exact absurd rfl hwy
        · exact hwB
      have hz_or := Finsupp.support_add hz
      rw [Finset.mem_union] at hz_or
      rcases hz_or with hz1 | hz2
      · rw [Finsupp.support_erase, Finset.mem_erase] at hz1
        have hz_nb : z ∉ T.basic := T.row_support_nonBasic w hwB z hz1.2
        rw [Finset.mem_insert, Finset.mem_erase]
        rintro (rfl | ⟨_, hzB⟩)
        · exact hz1.1 rfl
        · exact hz_nb hzB
      · exact hnewRowY_nb z (Finsupp.support_smul hz2)

private lemma sum_lin_erase {V : Type*} {p : ℕ}
    (r : V →₀ ZMod p) (y : V) (σ : V → ZMod p) :
    (r.erase y).sum (fun z c ↦ c * σ z) + r y * σ y = r.sum (fun z c ↦ c * σ z) := by
  classical
  have hdecomp : r.erase y + Finsupp.single y (r y) = r := Finsupp.erase_add_single y r
  conv_rhs => rw [← hdecomp]
  rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _)]

/-- Solution-set equivalence of tableau pivoting (`main.tex:409, 436`):
swapping basic `x` and non-basic `y` preserves the exact set of assignments satisfying `T`. -/
public theorem Tableau.pivot_sat_iff [DecidableEq V] [Fact p.Prime]
    (T : Tableau V p) (x y : V) (hx : x ∈ T.basic) (hy : y ∉ T.basic)
    (hcoeff : T.row x y ≠ 0) (σ : V → ZMod p) :
    (T.pivot x y hx hy hcoeff).Sat σ ↔ T.Sat σ := by
  classical
  set c := T.row x y
  set newRowY : V →₀ ZMod p := c⁻¹ • (Finsupp.single x 1 - (T.row x).erase y)
  have hsumY : newRowY.sum (fun z a ↦ a * σ z) =
      c⁻¹ * (σ x - ((T.row x).erase y).sum (fun z a ↦ a * σ z)) := by
    simp only [newRowY]
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
    congr 1
    rw [sub_eq_add_neg,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_neg_index (fun _ ↦ zero_mul _),
      Finsupp.sum_single_index (zero_mul _), one_mul]
    simp only [neg_mul, Finsupp.sum_neg, sub_eq_add_neg]
  have hxy_equiv : σ y = newRowY.sum (fun z a ↦ a * σ z) ↔
      σ x = (T.row x).sum (fun z a ↦ a * σ z) := by
    rw [hsumY, ← sum_lin_erase (T.row x) y σ]
    constructor
    · intro h
      have hmul := congrArg (c * ·) h
      rw [← mul_assoc, mul_inv_cancel₀ hcoeff, one_mul] at hmul
      linear_combination -hmul
    · intro h
      have hsub : σ x - ((T.row x).erase y).sum (fun z a ↦ a * σ z) = c * σ y := by
        linear_combination h
      rw [hsub, ← mul_assoc, inv_mul_cancel₀ hcoeff, one_mul]
  have hsumW : ∀ w : V,
      ((T.row w).erase y + (T.row w y) • newRowY).sum (fun z a ↦ a * σ z) =
      ((T.row w).erase y).sum (fun z a ↦ a * σ z) +
        T.row w y * newRowY.sum (fun z a ↦ a * σ z) := by
    intro w
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
  constructor
  · intro hP w hw
    have hy_sat : σ y = newRowY.sum (fun z a ↦ a * σ z) := by
      have h := hP y (Finset.mem_insert_self y _)
      simpa [Tableau.pivot, newRowY, c] using h
    by_cases hwx : w = x
    · subst hwx
      exact hxy_equiv.mp hy_sat
    · have hw_mem : w ∈ (T.pivot x y hx hy hcoeff).basic :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwx, hw⟩)
      have hwy : w ≠ y := fun h ↦ hy (h ▸ hw)
      have h := hP w hw_mem
      simp only [Tableau.pivot, hwy, ↓reduceIte] at h
      rw [hsumW w, ← hy_sat, sum_lin_erase] at h
      exact h
  · intro hT w hw
    have hx_sat : σ x = (T.row x).sum (fun z a ↦ a * σ z) := hT x hx
    have hy_sat : σ y = newRowY.sum (fun z a ↦ a * σ z) := hxy_equiv.mpr hx_sat
    rw [Tableau.pivot] at hw ⊢
    dsimp only at hw ⊢
    rw [Finset.mem_insert, Finset.mem_erase] at hw
    rcases hw with rfl | ⟨_, hwB⟩
    · simp only [↓reduceIte]
      exact hy_sat
    · have hwy : w ≠ y := fun h ↦ hy (h ▸ hwB)
      simp only [hwy, ↓reduceIte]
      rw [hsumW w, ← hy_sat, sum_lin_erase]
      exact hT w hwB

/-- Domain constraints (`x = k` and `x ≠ k`) asserted in the trail (`main.tex:403-408`). -/
@[ext]
public structure DomainConstraints (V : Type*) (p : ℕ) where
  /-- Fixed value `some k` if `x = k` is asserted on the trail. -/
  fixed : V → Option (ZMod p)
  /-- Finite set of forbidden values `k` for which `x ≠ k` is asserted on the trail. -/
  diseqs : V → Finset (ZMod p)

/-- Satisfaction of all asserted domain constraints for a single variable `v`. -/
public def DomainConstraints.SatVar (D : DomainConstraints V p)
    (σ : V → ZMod p) (v : V) : Prop :=
  (∀ k, D.fixed v = some k → σ v = k) ∧ (∀ k ∈ D.diseqs v, σ v ≠ k)

/-- Trivial consistency of `D` established by the lightweight check (`main.tex:418`):
no variable is simultaneously fixed to `k` and constrained by `x ≠ k`. -/
public def DomainConstraints.Consistent (D : DomainConstraints V p) : Prop :=
  ∀ v k, D.fixed v = some k → k ∉ D.diseqs v

/-- Satisfaction of all asserted domain constraints across all variables. -/
public def DomainConstraints.SatAll (D : DomainConstraints V p) (σ : V → ZMod p) : Prop :=
  ∀ v : V, D.SatVar σ v

/-- Solver state invariant (`main.tex:416`): `σ` satisfies the tableau `T`, `D` has no
trivial conflict, and `σ` satisfies all domain constraints of every non-basic variable. -/
public def LinearInvariant (T : Tableau V p) (D : DomainConstraints V p)
    (σ : V → ZMod p) : Prop :=
  T.Sat σ ∧ D.Consistent ∧ ∀ v : V, v ∉ T.basic → D.SatVar σ v

/-- Updated solution after pivoting `x` out and setting `σ'(x) = k` (Line 8 of
Algorithm 1, `main.tex:436`). -/
public noncomputable def pivotUpdateSol [DecidableEq V] [Fact p.Prime]
    (T : Tableau V p) (σ : V → ZMod p) (x y : V) (k : ZMod p)
    (hx : x ∈ T.basic) (hy : y ∉ T.basic) (hcoeff : T.row x y ≠ 0) : V → ZMod p :=
  (T.pivot x y hx hy hcoeff).evalFromNonBasic (Function.update σ x k)

/-- Line 8 of Algorithm 1 (`main.tex:436`) preserves `LinearInvariant` and makes `x`
satisfy its fixed constraint `x = k`. -/
public theorem pivotUpdate_preserves_invariant [DecidableEq V] [Fact p.Prime]
    {T : Tableau V p} {D : DomainConstraints V p} {σ : V → ZMod p}
    (hinv : LinearInvariant T D σ)
    {x y : V} {k : ZMod p} (hx : x ∈ T.basic) (hy : y ∉ T.basic)
    (hcoeff : T.row x y ≠ 0) (hfix : D.fixed x = some k) :
    let T' := T.pivot x y hx hy hcoeff
    let σ' := pivotUpdateSol T σ x y k hx hy hcoeff
    LinearInvariant T' D σ' ∧ σ' x = k := by
  intro T' σ'
  have hx_nb' : x ∉ T'.basic := by
    simp only [T', Tableau.pivot, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨fun h ↦ hy (h ▸ hx), fun h _ ↦ h rfl⟩
  have hσ'x : σ' x = k := by
    simp only [σ', pivotUpdateSol]
    rw [T'.evalFromNonBasic_of_notMem _ hx_nb', Function.update_self]
  refine ⟨⟨T'.evalFromNonBasic_sat _, hinv.2.1, ?_⟩, hσ'x⟩
  intro v hv
  have hval : (T.pivot x y hx hy hcoeff).evalFromNonBasic (Function.update σ x k) v =
      Function.update σ x k v :=
    T'.evalFromNonBasic_of_notMem (Function.update σ x k) hv
  simp only [σ', pivotUpdateSol, DomainConstraints.SatVar, hval]
  by_cases hvx : v = x
  · subst hvx
    rw [Function.update_self]
    refine ⟨fun l hl ↦ ?_, fun l hl hkl ↦ ?_⟩
    · rw [hfix] at hl; injection hl
    · subst hkl; exact hinv.2.1 v k hfix hl
  · rw [Function.update_of_ne hvx]
    have hv_nb : v ∉ T.basic := by
      intro hvB
      apply hv
      simp only [T', Tableau.pivot, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨hvx, hvB⟩
    exact hinv.2.2 v hv_nb

/-- Progress measure for Line 8 of Algorithm 1: pivoting a fixed basic variable `x` with a
non-fixed non-basic variable `y` strictly increases the count of fixed non-basic variables
in any finite variable universe `U` containing `x` and `y`. -/
public theorem pivotUpdate_fixedNonBasic_card_lt [DecidableEq V] [Fact p.Prime]
    (U : Finset V) {T : Tableau V p} {D : DomainConstraints V p}
    {x y : V} (hxU : x ∈ U) (hx : x ∈ T.basic) (hy : y ∉ T.basic)
    (hcoeff : T.row x y ≠ 0) (hfixX : (D.fixed x).isSome) (hnfixY : D.fixed y = none) :
    ((U \ T.basic).filter fun v ↦ (D.fixed v).isSome).card <
      ((U \ (T.pivot x y hx hy hcoeff).basic).filter fun v ↦ (D.fixed v).isSome).card := by
  let S := (U \ T.basic).filter fun v ↦ (D.fixed v).isSome
  let S' := (U \ (T.pivot x y hx hy hcoeff).basic).filter fun v ↦ (D.fixed v).isSome
  have hsub : S ⊂ S' := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [S, S', Finset.mem_filter, Finset.mem_sdiff] at hv ⊢
      refine ⟨⟨hv.1.1, ?_⟩, hv.2⟩
      simp only [Tableau.pivot, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      refine ⟨?_, fun _ hvB ↦ hv.1.2 hvB⟩
      rintro rfl
      rw [hnfixY] at hv
      simp at hv
    · intro hEq
      have hxS' : x ∈ S' := by
        simp only [S', Finset.mem_filter, Finset.mem_sdiff, Tableau.pivot, Finset.mem_insert,
          Finset.mem_erase, not_or, not_and]
        exact ⟨⟨hxU, ⟨fun h ↦ hy (h ▸ hx), fun h _ ↦ h rfl⟩⟩, hfixX⟩
      rw [← hEq] at hxS'
      simp only [S, Finset.mem_filter, Finset.mem_sdiff] at hxS'
      exact hxS'.1.2 hx
  exact Finset.card_lt_card hsub

/-- Conflict explanation literals produced at Line 9 of Algorithm 1 (`main.tex:437-438, 457-459`):
the violated constraint `x = k` together with the fixing literals of all non-basic variables
occurring in the tableau row of `x`. -/
public noncomputable def rowConflictEqLits (T : Tableau V p) (D : DomainConstraints V p)
    (x : V) (k : ZMod p) : List (PolyLit V p) :=
  domEqLit x k ::
    (T.row x).support.toList.filterMap fun y ↦ (D.fixed y).map (domEqLit y)

/-- Conflict explanation literals produced at Line 14 of Algorithm 1 (`main.tex:444-445, 459-462`):
the violated constraint `x ≠ k` together with the fixing literals of all non-basic variables
occurring in the tableau row of `x`. -/
public noncomputable def rowConflictNeLits (T : Tableau V p) (D : DomainConstraints V p)
    (x : V) (k : ZMod p) : List (PolyLit V p) :=
  domNeLit x k ::
    (T.row x).support.toList.filterMap fun y ↦ (D.fixed y).map (domEqLit y)

/-- Line 9 conflict explanation soundness (`main.tex:437-438, 457-459`):
if `x ∈ T.basic` has `σ x ≠ k` while every non-basic variable in `x`'s row is fixed, then
no assignment `τ` can simultaneously satisfy `T` and `rowConflictEqLits T D x k`. -/
public theorem alg1_line9_unsat_sound {T : Tableau V p} {D : DomainConstraints V p}
    {σ : V → ZMod p} (hinv : LinearInvariant T D σ)
    {x : V} {k : ZMod p} (hx : x ∈ T.basic) (hviol : σ x ≠ k)
    (hallFixed : ∀ y ∈ (T.row x).support, (D.fixed y).isSome) :
    ¬ ∃ τ : V → ZMod p, T.Sat τ ∧ SatConj τ (rowConflictEqLits T D x k) := by
  rintro ⟨τ, hTτ, hEτ⟩
  unfold rowConflictEqLits at hEτ
  rw [satConj_cons] at hEτ
  have hτx : τ x = k := (satLit_domEqLit τ x k).mp hEτ.1
  have hrow_eq : τ x = σ x := by
    rw [hTτ x hx, hinv.1 x hx]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rcases Option.isSome_iff_exists.mp (hallFixed y hy) with ⟨ky, hky⟩
    have hy_nb : y ∉ T.basic := T.row_support_nonBasic x hx y hy
    have hσy : σ y = ky := (hinv.2.2 y hy_nb).1 ky hky
    have hmem : domEqLit y ky ∈
        (T.row x).support.toList.filterMap fun z ↦ (D.fixed z).map (domEqLit z) := by
      rw [List.mem_filterMap]
      exact ⟨y, Finset.mem_toList.mpr hy, by simp [hky]⟩
    have hτy : τ y = ky := (satLit_domEqLit τ y ky).mp ((satConj_iff _ _).mp hEτ.2 _ hmem)
    rw [hτy, hσy]
  exact hviol (hrow_eq.symm.trans hτx)

/-- Line 14 conflict explanation soundness (`main.tex:444-445, 459-462`):
if `x ∈ T.basic` has `σ x = k` (violating `x ≠ k`) while every non-basic variable in `x`'s
row is fixed, then no assignment `τ` satisfies both `T` and `rowConflictNeLits T D x k`. -/
public theorem alg1_line14_unsat_sound {T : Tableau V p} {D : DomainConstraints V p}
    {σ : V → ZMod p} (hinv : LinearInvariant T D σ)
    {x : V} {k : ZMod p} (hx : x ∈ T.basic) (hviol : σ x = k)
    (hallFixed : ∀ y ∈ (T.row x).support, (D.fixed y).isSome) :
    ¬ ∃ τ : V → ZMod p, T.Sat τ ∧ SatConj τ (rowConflictNeLits T D x k) := by
  rintro ⟨τ, hTτ, hEτ⟩
  unfold rowConflictNeLits at hEτ
  rw [satConj_cons] at hEτ
  have hτx : τ x ≠ k := (satLit_domNeLit τ x k).mp hEτ.1
  have hrow_eq : τ x = σ x := by
    rw [hTτ x hx, hinv.1 x hx]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rcases Option.isSome_iff_exists.mp (hallFixed y hy) with ⟨ky, hky⟩
    have hy_nb : y ∉ T.basic := T.row_support_nonBasic x hx y hy
    have hσy : σ y = ky := (hinv.2.2 y hy_nb).1 ky hky
    have hmem : domEqLit y ky ∈
        (T.row x).support.toList.filterMap fun z ↦ (D.fixed z).map (domEqLit z) := by
      rw [List.mem_filterMap]
      exact ⟨y, Finset.mem_toList.mpr hy, by simp [hky]⟩
    have hτy : τ y = ky := (satLit_domEqLit τ y ky).mp ((satConj_iff _ _).mp hEτ.2 _ hmem)
    rw [hτy, hσy]
  exact hτx (hrow_eq.trans hviol)

/-- Existence of a compatible value `l` for Line 13 of Algorithm 1 (`main.tex:443`):
if `c = T.row x y ≠ 0` and `(D.diseqs y).card + (D.diseqs x).card < p`, then there exists
`l : ZMod p` avoiding `D.diseqs y` whose induced value for `x` avoids `D.diseqs x`. -/
public theorem exists_compatible_value [Fact p.Prime]
    {T : Tableau V p} {D : DomainConstraints V p} {σ : V → ZMod p}
    {x y : V} (hcoeff : T.row x y ≠ 0)
    (hcard : (D.diseqs y).card + (D.diseqs x).card < p) :
    ∃ l : ZMod p, l ∉ D.diseqs y ∧ σ x + T.row x y * (l - σ y) ∉ D.diseqs x := by
  let c := T.row x y
  let forbiddenX : Finset (ZMod p) :=
    (D.diseqs x).image fun k ↦ σ y + c⁻¹ * (k - σ x)
  let forbidden : Finset (ZMod p) := D.diseqs y ∪ forbiddenX
  have hcard_forb : forbidden.card < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    calc forbidden.card ≤ (D.diseqs y).card + forbiddenX.card := Finset.card_union_le _ _
      _ ≤ (D.diseqs y).card + (D.diseqs x).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ < p := hcard
  have hne : forbidden ≠ Finset.univ := by
    intro hEq
    rw [hEq, Finset.card_univ] at hcard_forb
    exact lt_irrefl _ hcard_forb
  have hex : ∃ l : ZMod p, l ∉ forbidden := by
    by_contra hall
    push Not at hall
    apply hne
    ext l
    simp [hall l]
  rcases hex with ⟨l, hl⟩
  rw [Finset.mem_union, not_or] at hl
  refine ⟨l, hl.1, ?_⟩
  intro hmem
  apply hl.2
  rw [Finset.mem_image]
  refine ⟨σ x + c * (l - σ y), hmem, ?_⟩
  have : σ y + c⁻¹ * (σ x + c * (l - σ y) - σ x) = l := by
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hcoeff, one_mul, add_sub_cancel]
  exact this

/-- Sharpness of the cardinality guard `|D(y)| + |D(x)| < p` for Line 13 (`main.tex:443`):
in `ZMod 2`, with `x = y`, `y ≠ 0`, and `x ≠ 1` (`|D(y)| + |D(x)| = 2 = p`), no value `l`
for `y` is compatible with both `D(y)` and `D(x)`. -/
public theorem alg1_line13_small_prime_sharpness :
    let Dy : Finset (ZMod 2) := {0}
    let Dx : Finset (ZMod 2) := {1}
    Dy.card + Dx.card = 2 ∧
    ¬ ∃ l : ZMod 2, l ∉ Dy ∧ (1 : ZMod 2) + 1 * (l - 1) ∉ Dx := by
  decide

/-- Line 13 value update (`main.tex:443`) preserves `LinearInvariant` and ensures `σ'`
satisfies all disequalities of `x`. -/
public theorem diseqUpdate_preserves_invariant [DecidableEq V]
    {T : Tableau V p} {D : DomainConstraints V p} {σ : V → ZMod p}
    (hinv : LinearInvariant T D σ)
    {x y : V} {l : ZMod p} (hx : x ∈ T.basic) (hy : y ∉ T.basic)
    (hnfixY : D.fixed y = none) (hlY : l ∉ D.diseqs y)
    (hlX : σ x + T.row x y * (l - σ y) ∉ D.diseqs x) :
    let σ' := T.evalFromNonBasic (Function.update σ y l)
    LinearInvariant T D σ' ∧ σ' x = σ x + T.row x y * (l - σ y) ∧
      σ' x ∉ D.diseqs x := by
  intro σ'
  have hσ'x : σ' x = σ x + T.row x y * (l - σ y) := by
    simp only [σ', Tableau.evalFromNonBasic, hx, ↓reduceIte]
    rw [hinv.1 x hx]
    have h1 := sum_lin_erase (T.row x) y (Function.update σ y l)
    have h2 := sum_lin_erase (T.row x) y σ
    have herase_eq : ((T.row x).erase y).sum (fun z c ↦ c * Function.update σ y l z) =
        ((T.row x).erase y).sum (fun z c ↦ c * σ z) := by
      simp only [Finsupp.sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzy : z ≠ y := by
        rw [Finsupp.support_erase] at hz
        exact (Finset.mem_erase.mp hz).1
      rw [Function.update_of_ne hzy]
    rw [← h1, ← h2, herase_eq, Function.update_self]
    ring
  refine ⟨⟨T.evalFromNonBasic_sat _, hinv.2.1, ?_⟩, hσ'x, hσ'x ▸ hlX⟩
  intro v hv
  simp only [σ', DomainConstraints.SatVar, T.evalFromNonBasic_of_notMem _ hv]
  by_cases hvy : v = y
  · subst hvy
    rw [Function.update_self]
    refine ⟨fun k hk ↦ by rw [hnfixY] at hk; exact (nomatch hk),
      fun k hk hlk ↦ hlY (hlk ▸ hk)⟩
  · rw [Function.update_of_ne hvy]
    exact hinv.2.2 v hv

/-- Line 15 soundness (`main.tex:448-449, 463-466`):
if `LinearInvariant T D σ` holds and no basic variable violates its domain constraints,
then `σ` satisfies the tableau `T` and all domain constraints `D`. -/
public theorem alg1_line15_sat_sound {T : Tableau V p} {D : DomainConstraints V p}
    {σ : V → ZMod p} (hinv : LinearInvariant T D σ)
    (hnoViol : ∀ x ∈ T.basic, D.SatVar σ x) :
    T.Sat σ ∧ D.SatAll σ := by
  refine ⟨hinv.1, fun v ↦ ?_⟩
  by_cases hv : v ∈ T.basic
  · exact hnoViol v hv
  · exact hinv.2.2 v hv

/-- Result of Algorithm 1 (Heavy Consistency Check, `main.tex:420-453`). -/
public inductive HeavyCheckResult (V : Type*) (p : ℕ) : Type _
  | sat (σ : V → ZMod p)
  | unsat (explanation : List (PolyLit V p))
  | unknown

/-- Algorithm 1 (`alg:solver`, Heavy Consistency Check, `main.tex:420-453`):
bounded-step execution implementing Lines 1–16 verbatim, returning `unknown` only if
fuel is exhausted or no compatible `l` exists in Line 13 (small prime). -/
public noncomputable def heavyCheck [DecidableEq V] [Fact p.Prime] :
    ℕ → Tableau V p → DomainConstraints V p → (V → ZMod p) → HeavyCheckResult V p
  | 0, _, _, _ => .unknown
  | fuel + 1, T, D, σ => by
    classical
    exact if hviol : ∃ x ∈ T.basic, ¬ D.SatVar σ x then
      if hfix : ∃ k, D.fixed hviol.choose = some k ∧ σ hviol.choose ≠ k then
        if hy : ∃ y ∈ (T.row hviol.choose).support, D.fixed y = none then
          heavyCheck fuel
            (T.pivot hviol.choose hy.choose hviol.choose_spec.1
              (T.row_support_nonBasic _ hviol.choose_spec.1 _ hy.choose_spec.1)
              (Finsupp.mem_support_iff.mp hy.choose_spec.1))
            D
            (pivotUpdateSol T σ hviol.choose hy.choose hfix.choose hviol.choose_spec.1
              (T.row_support_nonBasic _ hviol.choose_spec.1 _ hy.choose_spec.1)
              (Finsupp.mem_support_iff.mp hy.choose_spec.1))
        else
          .unsat (rowConflictEqLits T D hviol.choose hfix.choose)
      else if hdiseq : ∃ k ∈ D.diseqs hviol.choose, σ hviol.choose = k then
        if hy : ∃ y ∈ (T.row hviol.choose).support, D.fixed y = none then
          if hl : ∃ l : ZMod p, l ∉ D.diseqs hy.choose ∧
              σ hviol.choose + T.row hviol.choose hy.choose * (l - σ hy.choose) ∉
                D.diseqs hviol.choose then
            heavyCheck fuel T D (T.evalFromNonBasic (Function.update σ hy.choose hl.choose))
          else
            .unknown
        else
          .unsat (rowConflictNeLits T D hviol.choose hdiseq.choose)
      else
        .unknown
    else
      .sat σ

/-- Soundness of Algorithm 1 (`alg:solver`, `main.tex:420-473`):
under `LinearInvariant T D σ`, if `heavyCheck fuel T D σ` returns `sat σ'`, then `σ'`
satisfies `T` and all domain constraints `D`; if it returns `unsat E`, then every literal
in `E` is asserted in `D` and no assignment satisfies both `T` and `E`. -/
public theorem heavyCheck_sound [DecidableEq V] [Fact p.Prime] :
    ∀ (fuel : ℕ) (T : Tableau V p) (D : DomainConstraints V p) (σ : V → ZMod p),
      LinearInvariant T D σ →
      (∀ σ', heavyCheck fuel T D σ = .sat σ' → T.Sat σ' ∧ D.SatAll σ') ∧
      (∀ E, heavyCheck fuel T D σ = .unsat E →
        (∀ ℓ ∈ E, (∃ v k, D.fixed v = some k ∧ ℓ = domEqLit v k) ∨
          (∃ v k, k ∈ D.diseqs v ∧ ℓ = domNeLit v k)) ∧
        ¬ ∃ τ : V → ZMod p, T.Sat τ ∧ SatConj τ E)
  | 0, _, _, _, _ => ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩
  | fuel + 1, T, D, σ, hinv => by
    classical
    unfold heavyCheck
    split_ifs with hviol hfix hy hdiseq hy2 hl
    · set x := hviol.choose
      have hx : x ∈ T.basic := hviol.choose_spec.1
      set k := hfix.choose
      have hfix_k : D.fixed x = some k := hfix.choose_spec.1
      set y := hy.choose
      have hy_nb : y ∉ T.basic := T.row_support_nonBasic x hx y hy.choose_spec.1
      have hcoeff : T.row x y ≠ 0 := Finsupp.mem_support_iff.mp hy.choose_spec.1
      have hinv' := (pivotUpdate_preserves_invariant hinv hx hy_nb hcoeff hfix_k).1
      have ih := heavyCheck_sound fuel (T.pivot x y hx hy_nb hcoeff) D
        (pivotUpdateSol T σ x y k hx hy_nb hcoeff) hinv'
      refine ⟨fun σ' hsat ↦ ?_, fun E hunsat ↦ ?_⟩
      · have ⟨hT', hD'⟩ := ih.1 σ' hsat
        exact ⟨(T.pivot_sat_iff x y hx hy_nb hcoeff σ').mp hT', hD'⟩
      · have ⟨hmem, hno⟩ := ih.2 E hunsat
        refine ⟨hmem, fun ⟨τ, hTτ, hEτ⟩ ↦ hno ⟨τ, ?_, hEτ⟩⟩
        exact (T.pivot_sat_iff x y hx hy_nb hcoeff τ).mpr hTτ
    · refine ⟨fun _ h ↦ (nomatch h), fun E hE ↦ ?_⟩
      injection hE with hEq
      subst hEq
      set x := hviol.choose
      have hx : x ∈ T.basic := hviol.choose_spec.1
      set k := hfix.choose
      have hfix_k : D.fixed x = some k := hfix.choose_spec.1
      have hviol_k : σ x ≠ k := hfix.choose_spec.2
      have hallFixed : ∀ y ∈ (T.row x).support, (D.fixed y).isSome := by
        intro y hy_mem
        cases hfy : D.fixed y with
        | none => exact absurd ⟨y, hy_mem, hfy⟩ hy
        | some _ => rfl
      refine ⟨?_, alg1_line9_unsat_sound hinv hx hviol_k hallFixed⟩
      intro ℓ hℓ
      rcases List.mem_cons.mp hℓ with rfl | hℓ
      · exact Or.inl ⟨x, k, hfix_k, rfl⟩
      · rw [List.mem_filterMap] at hℓ
        rcases hℓ with ⟨y, _, hy_map⟩
        cases hfy : D.fixed y with
        | none => rw [hfy] at hy_map; exact nomatch hy_map
        | some ky =>
          rw [hfy] at hy_map
          simp only [Option.map_some, Option.some.injEq] at hy_map
          exact Or.inl ⟨y, ky, hfy, hy_map.symm⟩
    · set x := hviol.choose
      have hx : x ∈ T.basic := hviol.choose_spec.1
      set y := hy2.choose
      have hy_nb : y ∉ T.basic := T.row_support_nonBasic x hx y hy2.choose_spec.1
      have hy_nfix : D.fixed y = none := hy2.choose_spec.2
      have hinv' := (diseqUpdate_preserves_invariant hinv hx hy_nb hy_nfix
        hl.choose_spec.1 hl.choose_spec.2).1
      exact heavyCheck_sound fuel T D
        (T.evalFromNonBasic (Function.update σ y hl.choose)) hinv'
    · exact ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩
    · refine ⟨fun _ h ↦ (nomatch h), fun E hE ↦ ?_⟩
      injection hE with hEq
      subst hEq
      set x := hviol.choose
      have hx : x ∈ T.basic := hviol.choose_spec.1
      set k := hdiseq.choose
      have hk_mem : k ∈ D.diseqs x := hdiseq.choose_spec.1
      have hk_eq : σ x = k := hdiseq.choose_spec.2
      have hallFixed : ∀ y ∈ (T.row x).support, (D.fixed y).isSome := by
        intro y hy_mem
        cases hfy : D.fixed y with
        | none => exact absurd ⟨y, hy_mem, hfy⟩ hy2
        | some _ => rfl
      refine ⟨?_, alg1_line14_unsat_sound hinv hx hk_eq hallFixed⟩
      intro ℓ hℓ
      rcases List.mem_cons.mp hℓ with rfl | hℓ
      · exact Or.inr ⟨x, k, hk_mem, rfl⟩
      · rw [List.mem_filterMap] at hℓ
        rcases hℓ with ⟨y, _, hy_map⟩
        cases hfy : D.fixed y with
        | none => rw [hfy] at hy_map; exact nomatch hy_map
        | some ky =>
          rw [hfy] at hy_map
          simp only [Option.map_some, Option.some.injEq] at hy_map
          exact Or.inl ⟨y, ky, hfy, hy_map.symm⟩
    · exact ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩
    · push Not at hviol
      refine ⟨fun σ' hsat ↦ ?_, fun _ h ↦ (nomatch h)⟩
      injection hsat with hEq
      subst hEq
      exact alg1_line15_sat_sound hinv hviol

end TableauAndAlgorithm1

section TheoryPropagationAndExamples

variable {σ : Type*} {p : ℕ}

/-- Theory Propagation Rule (P1) (`main.tex:476`):
`x = k` implies `x ≠ l` for all `l ≠ k`. -/
public theorem prop_diseq_of_eq (x : σ) {k l : ZMod p} (hkl : k ≠ l) :
    ConjEntailsLit [domEqLit x k] (domNeLit x l) := by
  rw [conjEntailsLit_iff]
  intro α hα
  have hx : α x = k :=
    (satLit_domEqLit α x k).mp ((satConj_iff _ _).mp hα _ (List.mem_cons_self ..))
  exact (satLit_domNeLit α x l).mpr (hx.symm ▸ hkl)

/-- Theory Propagation Rule (P2) (`main.tex:476`):
if `v_m = ∏ z^{m(z)}` and `x` occurs in monomial `m` (`0 < m x`), then `x = 0` implies
`v_m = 0`. -/
public theorem prop_monomial_zero (vm : σ) (m : σ →₀ ℕ) (x : σ) (hx : 0 < m x) :
    ConjEntailsLit
      [eqZeroLit (MvPolynomial.X vm - MvPolynomial.monomial m (1 : ZMod p)), domEqLit x 0]
      (domEqLit vm 0) := by
  rw [conjEntailsLit_iff]
  intro α hα
  rw [satConj_iff] at hα
  have hvm := (satLit_eqZeroLit α _).mp
    (hα (eqZeroLit (MvPolynomial.X vm - MvPolynomial.monomial m (1 : ZMod p))) (by simp))
  have hx0 : α x = 0 := (satLit_domEqLit α x 0).mp (hα (domEqLit x 0) (by simp))
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_monomial, one_mul, sub_eq_zero] at hvm
  rw [satLit_domEqLit, hvm]
  have hx_mem : x ∈ m.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hx)
  rw [Finsupp.prod]
  exact Finset.prod_eq_zero hx_mem (by rw [hx0, zero_pow (Nat.ne_of_gt hx)])

/-- Theory Propagation Rule (P3) (`main.tex:476`):
if `v_m = ∏ z^{m(z)}` and every variable `z ∈ m.support` is fixed to `k z`, then
`v_m = m.prod (fun z e ↦ (k z) ^ e)`. -/
public theorem prop_monomial_all_fixed (vm : σ) (m : σ →₀ ℕ) (k : σ → ZMod p) :
    ConjEntailsLit
      (eqZeroLit (MvPolynomial.X vm - MvPolynomial.monomial m (1 : ZMod p)) ::
        m.support.toList.map fun z ↦ domEqLit z (k z))
      (domEqLit vm (m.prod fun z e ↦ (k z) ^ e)) := by
  rw [conjEntailsLit_iff]
  intro α hα
  rw [satConj_cons] at hα
  have hvm := (satLit_eqZeroLit α _).mp hα.1
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_monomial, one_mul, sub_eq_zero] at hvm
  rw [satLit_domEqLit, hvm, Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun z hz ↦ ?_
  have hmem : domEqLit z (k z) ∈ m.support.toList.map fun w ↦ domEqLit w (k w) :=
    List.mem_map_of_mem (Finset.mem_toList.mpr hz)
  have hαz : α z = k z := (satLit_domEqLit α z (k z)).mp ((satConj_iff _ _).mp hα.2 _ hmem)
  rw [hαz]

/-- Theory Propagation Rule (P4) (`main.tex:476`):
if in a linear equation `∑ z, a z * z = c` over `ZMod p`, every variable except `y`
is fixed to `k z` and `a y ≠ 0`, then `y` is forced to `(a y)⁻¹ * (c - ∑_{z ≠ y} a z * k z)`. -/
public theorem prop_unit_linear [Fact p.Prime]
    (a : σ →₀ ZMod p) (c : ZMod p) (y : σ) (ha : a y ≠ 0) (k : σ → ZMod p) :
    ConjEntailsLit
      (eqZeroLit ((a.sum fun z r ↦ MvPolynomial.C r * MvPolynomial.X z) - MvPolynomial.C c) ::
        ((a.erase y).support.toList.map fun z ↦ domEqLit z (k z)))
      (domEqLit y ((a y)⁻¹ * (c - (a.erase y).sum fun z r ↦ r * k z))) := by
  classical
  rw [conjEntailsLit_iff]
  intro α hα
  rw [satConj_cons] at hα
  have heq := (satLit_eqZeroLit α _).mp hα.1
  rw [map_sub, MvPolynomial.eval_C, Finsupp.sum, map_sum, sub_eq_zero] at heq
  have hsum_eval : a.sum (fun z r ↦ r * α z) = c := by
    simpa [Finsupp.sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] using heq
  rw [← sum_lin_erase a y α] at hsum_eval
  have herase : (a.erase y).sum (fun z r ↦ r * α z) = (a.erase y).sum (fun z r ↦ r * k z) := by
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hmem : domEqLit z (k z) ∈ (a.erase y).support.toList.map fun w ↦ domEqLit w (k w) :=
      List.mem_map_of_mem (Finset.mem_toList.mpr hz)
    have hαz : α z = k z := (satLit_domEqLit α z (k z)).mp ((satConj_iff _ _).mp hα.2 _ hmem)
    rw [hαz]
  rw [herase] at hsum_eval
  rw [satLit_domEqLit]
  have hmul : a y * α y = c - (a.erase y).sum (fun z r ↦ r * k z) := by
    linear_combination hsum_eval
  rw [← hmul, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- Example 2 (`main.tex:359-361`): the linearized abstraction
`S' = {x - u ≠ 0, u - w = 0, w - x = 0}` is unsatisfiable over every `ZMod p`. -/
public theorem example2_linear_abstraction_unsat (p : ℕ) :
    ¬ ConjSat (σ := Fin 3) (p := p)
      [neZeroLit (MvPolynomial.X 0 - MvPolynomial.X 1),
       eqZeroLit (MvPolynomial.X 1 - MvPolynomial.X 2),
       eqZeroLit (MvPolynomial.X 2 - MvPolynomial.X 0)] := by
  rw [conjSat_iff]
  rintro ⟨α, hα⟩
  rw [satConj_iff] at hα
  have h1 : α 0 - α 1 ≠ 0 := by
    have h := (satLit_neZeroLit α _).mp
      (hα (neZeroLit (MvPolynomial.X 0 - MvPolynomial.X 1)) (by simp))
    simpa [map_sub, MvPolynomial.eval_X] using h
  have h2 : α 1 - α 2 = 0 := by
    have h := (satLit_eqZeroLit α _).mp
      (hα (eqZeroLit (MvPolynomial.X 1 - MvPolynomial.X 2)) (by simp))
    simpa [map_sub, MvPolynomial.eval_X] using h
  have h3 : α 2 - α 0 = 0 := by
    have h := (satLit_eqZeroLit α _).mp
      (hα (eqZeroLit (MvPolynomial.X 2 - MvPolynomial.X 0)) (by simp))
    simpa [map_sub, MvPolynomial.eval_X] using h
  apply h1
  linear_combination -(h2 + h3)

/-- Example 2 (`main.tex:359-361`): the original non-linear system
`S = {x - y^2 ≠ 0, y^2 - y*z = 0, y*z - x = 0}` is unsatisfiable over every `ZMod p`. -/
public theorem example2_unsat (p : ℕ) :
    ¬ ConjSat (σ := Fin 3) (p := p)
      [neZeroLit (MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2),
       eqZeroLit (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2),
       eqZeroLit (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0)] := by
  rw [conjSat_iff]
  rintro ⟨α, hα⟩
  rw [satConj_iff] at hα
  have h1 : α 0 - α 1 ^ 2 ≠ 0 := by
    have h := (satLit_neZeroLit α _).mp
      (hα (neZeroLit (MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2)) (by simp))
    simpa [map_sub, map_pow, MvPolynomial.eval_X] using h
  have h2 : α 1 ^ 2 - α 1 * α 2 = 0 := by
    have h := (satLit_eqZeroLit α _).mp
      (hα (eqZeroLit (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2)) (by simp))
    simpa [map_sub, map_pow, map_mul, MvPolynomial.eval_X] using h
  have h3 : α 1 * α 2 - α 0 = 0 := by
    have h := (satLit_eqZeroLit α _).mp
      (hα (eqZeroLit (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0)) (by simp))
    simpa [map_sub, map_mul, MvPolynomial.eval_X] using h
  apply h1
  linear_combination -(h2 + h3)

/-- Example 3 (`main.tex:368-393`): equisatisfiability of
`F₀ = (x - y² ≠ 0) ∧ (y² - yz = 0) ∧ (yz - x = 0 ∨ x + y = 0 ∨ z² = 1)`
with its explicit `F ∧ G ∧ H` decomposition using monomial variables `v₁ = y²`, `v₂ = yz`,
`v₃ = z²` and slack variables `s₁ = x - v₁`, `s₂ = v₁ - v₂`, `s₃ = v₂ - x`, `s₄ = x + y`. -/
public theorem example3_decomposition_equisat (p : ℕ) :
    (∃ x y z : ZMod p,
      x - y ^ 2 ≠ 0 ∧ y ^ 2 - y * z = 0 ∧
      (y * z - x = 0 ∨ x + y = 0 ∨ z ^ 2 = 1)) ↔
    (∃ x y z v₁ v₂ v₃ s₁ s₂ s₃ s₄ : ZMod p,
      (s₁ ≠ 0 ∧ s₂ = 0 ∧ (s₃ = 0 ∨ s₄ = 0 ∨ v₃ = 1)) ∧
      (s₁ = x - v₁ ∧ s₂ = v₁ - v₂ ∧ s₃ = v₂ - x ∧ s₄ = x + y) ∧
      (v₁ = y ^ 2 ∧ v₂ = y * z ∧ v₃ = z ^ 2)) := by
  constructor
  · rintro ⟨x, y, z, h1, h2, h3⟩
    exact ⟨x, y, z, y ^ 2, y * z, z ^ 2, x - y ^ 2, y ^ 2 - y * z, y * z - x, x + y,
      ⟨h1, h2, h3⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  · rintro ⟨x, y, z, v₁, v₂, v₃, s₁, s₂, s₃, s₄, ⟨hF1, hF2, hF3⟩,
      ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
    exact ⟨x, y, z, hF1, hF2, hF3⟩

section WitnessZMod7

local instance instFactPrime7PF : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Non-degenerate joint witness over `ZMod 7` inhabiting `LinearInvariant` on a 4-variable
2-basic-variable tableau (`x₀ = x₂ + 2 x₃`, `x₁ = x₂ - x₃`, with `x₀ = 5`, `x₂ = 1`, `x₁ ≠ 3`,
`x₃ ≠ 0`), performing an Algorithm 1 Line 8 pivot update, and obtaining a full model. -/
public theorem witness_zmod7_linearInvariant_pivot :
    ∃ (T : Tableau (Fin 4) 7) (D : DomainConstraints (Fin 4) 7) (σ : Fin 4 → ZMod 7),
      T.basic = {0, 1} ∧ LinearInvariant T D σ ∧ ¬ D.SatVar σ 0 ∧
      ∃ σ' : Fin 4 → ZMod 7, T.Sat σ' ∧ D.SatAll σ' := by
  let r0 : Fin 4 →₀ ZMod 7 := Finsupp.single 2 1 + Finsupp.single 3 2
  let r1 : Fin 4 →₀ ZMod 7 := Finsupp.single 2 1 - Finsupp.single 3 1
  let T : Tableau (Fin 4) 7 :=
    { basic := {0, 1}
      row := fun x ↦ if x = 0 then r0 else if x = 1 then r1 else 0
      row_support_nonBasic := by
        intro x hx y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · simp only [↓reduceIte] at hy
          have hsub : r0.support ⊆ {2, 3} :=
            (Finsupp.support_add).trans (Finset.union_subset
              (Finsupp.support_single_subset.trans (by decide))
              (Finsupp.support_single_subset.trans (by decide)))
          have hy' := hsub hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl <;> decide
        · simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte] at hy
          have hsub : r1.support ⊆ {2, 3} :=
            (Finsupp.support_sub).trans (Finset.union_subset
              (Finsupp.support_single_subset.trans (by decide))
              (Finsupp.support_single_subset.trans (by decide)))
          have hy' := hsub hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl <;> decide }
  let D : DomainConstraints (Fin 4) 7 :=
    { fixed := fun v ↦ if v = 0 then some 5 else if v = 2 then some 1 else none
      diseqs := fun v ↦ if v = 3 then {0} else if v = 1 then {3} else ∅ }
  let σ : Fin 4 → ZMod 7 := ![3, 0, 1, 1]
  have hr0_eval : ∀ τ : Fin 4 → ZMod 7, (r0.sum fun y c ↦ c * τ y) = τ 2 + 2 * τ 3 := by
    intro τ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Fin.sum_univ_four]
    simp [r0]
  have hr1_eval : ∀ τ : Fin 4 → ZMod 7, (r1.sum fun y c ↦ c * τ y) = τ 2 - τ 3 := by
    intro τ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Fin.sum_univ_four]
    simp [r1, sub_eq_add_neg]
  have hTsat : T.Sat σ := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · simp only [↓reduceIte, hr0_eval, σ]; decide
    · simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, hr1_eval, σ]; decide
  have hCons : D.Consistent := by
    intro v k hfix
    match v with
    | 0 => simp [D] at hfix ⊢
    | 1 => simp [D] at hfix
    | 2 => simp [D] at hfix ⊢
    | 3 => simp [D] at hfix
  have hnb : ∀ v : Fin 4, v ∉ T.basic → D.SatVar σ v := by
    intro v hv
    match v with
    | 0 => exact absurd (by simp [T]) hv
    | 1 => exact absurd (by simp [T]) hv
    | 2 =>
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ by simp [D] at hk⟩
      simp only [D, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, Option.some.injEq] at hk
      subst hk; decide
    | 3 =>
      refine ⟨fun k hk ↦ by simp [D] at hk, fun k hk ↦ ?_⟩
      simp only [D, ↓reduceIte, Finset.mem_singleton] at hk
      subst hk; decide
  have hviol : ¬ D.SatVar σ 0 := by
    intro h0
    have hEq := h0.1 5 (by simp [D])
    exact absurd hEq (by decide)
  have hinv : LinearInvariant T D σ := ⟨hTsat, hCons, hnb⟩
  have h0_mem : (0 : Fin 4) ∈ T.basic := by simp [T]
  have h3_notMem : (3 : Fin 4) ∉ T.basic := by simp [T]
  have hcoeff : T.row 0 3 ≠ 0 := by
    simp only [T, r0, ↓reduceIte, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    decide
  let σ' := pivotUpdateSol T σ 0 3 5 h0_mem h3_notMem hcoeff
  have hstep := pivotUpdate_preserves_invariant hinv h0_mem h3_notMem hcoeff
    (k := 5) (by simp [D])
  have hTsat' : T.Sat σ' :=
    (Tableau.pivot_sat_iff T 0 3 h0_mem h3_notMem hcoeff σ').mp hstep.1.1
  have hσ'0 : σ' 0 = 5 := hstep.2
  have hσ'2 : σ' 2 = 1 := by
    have h2nb : (2 : Fin 4) ∉ (T.pivot 0 3 h0_mem h3_notMem hcoeff).basic := by
      simp [Tableau.pivot, T]
    exact (hstep.1.2.2 2 h2nb).1 1 (by simp [D])
  have hσ'3 : σ' 3 = 2 := by
    have heq := hTsat' 0 h0_mem
    simp only [T, ↓reduceIte, hr0_eval] at heq
    rw [hσ'0, hσ'2] at heq
    have h2 : (2 : ZMod 7) * σ' 3 = 4 := by linear_combination -heq
    have hmul := congrArg (fun z : ZMod 7 ↦ 4 * z) h2
    have h42 : (4 : ZMod 7) * 2 = 1 := by decide
    have h44 : (4 : ZMod 7) * 4 = 2 := by decide
    calc σ' 3 = 1 * σ' 3 := (one_mul _).symm
      _ = (4 * 2) * σ' 3 := by rw [h42]
      _ = 4 * (2 * σ' 3) := by ring
      _ = 4 * 4 := hmul
      _ = 2 := h44
  have hσ'1 : σ' 1 = 6 := by
    have heq := hTsat' 1 (by simp [T])
    simp only [T, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, hr1_eval] at heq
    rw [hσ'2, hσ'3] at heq
    exact heq.trans (by decide)
  have hSatAll' : D.SatAll σ' := by
    intro v
    match v with
    | 0 =>
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ by simp [D] at hk⟩
      simp only [D, ↓reduceIte, Option.some.injEq] at hk
      subst hk; exact hσ'0
    | 1 =>
      refine ⟨fun k hk ↦ by simp [D] at hk, fun k hk ↦ ?_⟩
      simp only [D, show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte, Finset.mem_singleton] at hk
      subst hk; rw [hσ'1]; decide
    | 2 =>
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ by simp [D] at hk⟩
      simp only [D, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, Option.some.injEq] at hk
      subst hk; exact hσ'2
    | 3 =>
      refine ⟨fun k hk ↦ by simp [D] at hk, fun k hk ↦ ?_⟩
      simp only [D, ↓reduceIte, Finset.mem_singleton] at hk
      subst hk; rw [hσ'3]; decide
  exact ⟨T, D, σ, rfl, hinv, hviol, σ', hTsat', hSatAll'⟩

end WitnessZMod7

end TheoryPropagationAndExamples

end Papers.arxiv_2604_26709

end
