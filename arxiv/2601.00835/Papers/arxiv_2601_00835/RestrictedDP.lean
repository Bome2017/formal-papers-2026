module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rybalov, "On the Diophantine
   problem related to power circuits", arXiv:2601.00835, https://arxiv.org/abs/2601.00835, DOI:
   https://doi.org/10.46298/jgcc.2026.18.1.17270. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.QFArith
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.RE
public import Mathlib.Data.Fin.VecNotation

import PaperLib.NumberTheory.Diophantine.DPRM

/-!
# Restricted Diophantine Problems over $\mathbb{N}_{>k}$ and Skolem Form over $\mathbb{N}_{>1}$

This module formalizes the restricted Diophantine problem $\mathcal{DP}(\mathbb{N}_{>k})$ over
natural numbers strictly greater than $k$ together with its undecidability for every $k \in
\mathbb{N}$, and the primitive-recursive reduction of Diophantine systems over $\mathbb{N}_{>1}$
to elementary Skolem-form systems (`x_i = x_j * x_k`, `x_i = x_j + x_k`, `x_i = x_j + 1`) over
$\mathbb{N}_{>1}$, from Alexander Rybalov, *On the Diophantine problem related to power circuits*
(`arXiv:2601.00835`, DOI `10.46298/jgcc.2026.18.1.17270`, Section 2), under standard Lean axioms.

## Main declarations

- **Restricted Diophantine solvability over `{m : ℕ // k < m}`**:
  - `Papers.arxiv_2601_00835.IsRestrictedEqSolvable`,
    `Papers.arxiv_2601_00835.IsRestrictedSystemSolvable`,
    `Papers.arxiv_2601_00835.IsMvPolyRestrictedSystemSolvable`: solvability of single arithmetic
    equations, finite systems of arithmetic equations, and finite systems of integer polynomials in
    variables ranging over `{m : ℕ // k < m}`.
  - `Papers.arxiv_2601_00835.systemVarBound`,
    `Papers.arxiv_2601_00835.restrictedQuerySystems`,
    `Papers.arxiv_2601_00835.primrec₂_restrictedQuerySystems`,
    `Papers.arxiv_2601_00835.primrec_restrictedQuerySystems`,
    `Papers.arxiv_2601_00835.computable_restrictedQuerySystems`,
    `Papers.arxiv_2601_00835.exists_eval_eq_iff_exists_mem_restrictedQuerySystems`: Rybalov's
    finite subset-assignment query family `A(S)` reducing $\mathcal{DP}(\mathbb{N})$ to finitely
    many instances of $\mathcal{DP}(\mathbb{N}_{>k})$.
  - `Papers.arxiv_2601_00835.not_computablePred_isRestrictedSystemSolvable`,
    `Papers.arxiv_2601_00835.not_computablePred_isRestrictedEqSolvable`,
    `Papers.arxiv_2601_00835.exists_not_computablePred_exists_eval_gt_eq_zero`: undecidability
    of the restricted Diophantine problem $\mathcal{DP}(\mathbb{N}_{>k})$ for every `k : ℕ`.
- **Skolem-form Diophantine systems over `{m : ℕ // 1 < m}`**:
  - `Papers.arxiv_2601_00835.SkolemEq`, `Papers.arxiv_2601_00835.SkolemEq.instDenumerable`,
    `Papers.arxiv_2601_00835.SkolemEq.instPrimcodable`,
    `Papers.arxiv_2601_00835.SkolemEq.primrec_mul`,
    `Papers.arxiv_2601_00835.SkolemEq.primrec_add`,
    `Papers.arxiv_2601_00835.SkolemEq.primrec₂_succ`,
    `Papers.arxiv_2601_00835.SkolemEq.primrec_casesOn`: elementary three-constructor Skolem
    equations (`x_i = x_j * x_k`, `x_i = x_j + x_k`, `x_i = x_j + 1`) with explicit Gödel coding
    and primitive-recursive constructors/case analysis.
  - `Papers.arxiv_2601_00835.SkolemEq.Eval`,
    `Papers.arxiv_2601_00835.SkolemEq.IsSystemGtOneSolvable`: evaluation and solvability over
    `{m : ℕ // 1 < m}`.
  - `Papers.arxiv_2601_00835.SkolemEq.varBound`,
    `Papers.arxiv_2601_00835.SkolemEq.primrec_varBound`,
    `Papers.arxiv_2601_00835.SkolemEq.lt_varBound`,
    `Papers.arxiv_2601_00835.SkolemEq.lt_varBound_of_mul`,
    `Papers.arxiv_2601_00835.SkolemEq.lt_varBound_of_add`,
    `Papers.arxiv_2601_00835.SkolemEq.lt_varBound_of_succ`,
    `Papers.arxiv_2601_00835.SkolemEq.allVars`,
    `Papers.arxiv_2601_00835.SkolemEq.primrec_allVars`,
    `Papers.arxiv_2601_00835.SkolemEq.mem_allVars_iff`,
    `Papers.arxiv_2601_00835.SkolemEq.eval_congr_of_mem_allVars`,
    `Papers.arxiv_2601_00835.SkolemEq.mulVars`,
    `Papers.arxiv_2601_00835.SkolemEq.primrec_mulVars`,
    `Papers.arxiv_2601_00835.SkolemEq.mem_mulVars_iff`: primitive-recursive variable bounds and
    variable occurrence lists for Skolem systems and their multiplication equations.
  - `Papers.arxiv_2601_00835.toSkolemSystem`,
    `Papers.arxiv_2601_00835.primrec_toSkolemSystem`,
    `Papers.arxiv_2601_00835.computable_toSkolemSystem`,
    `Papers.arxiv_2601_00835.isSystemGtOneSolvable_toSkolemSystem_iff`,
    `Papers.arxiv_2601_00835.SkolemEq.not_computablePred_isSystemGtOneSolvable`:
    primitive-recursive equivalence between Diophantine systems over `{m : ℕ // 1 < m}` and
    Skolem-form systems over `{m : ℕ // 1 < m}`, and undecidability of
    `SkolemEq.IsSystemGtOneSolvable`.

## Source correspondence

- `Rybalov2.tex` (`arXiv:2601.00835`, Section 2):
  - Lines 92–99: restricted Diophantine problem $\mathcal{DP}(\mathbb{N}_{>k})$
    (`Papers.arxiv_2601_00835.IsRestrictedEqSolvable`,
    `Papers.arxiv_2601_00835.IsRestrictedSystemSolvable`,
    `Papers.arxiv_2601_00835.IsMvPolyRestrictedSystemSolvable`).
  - Lemma 2.1 (`\label{rest_dp}`, lines 100–113): finite subset-assignment query family `A(S)`
    and undecidability of $\mathcal{DP}(\mathbb{N}_{>k})$ for all `k : ℕ`
    (`Papers.arxiv_2601_00835.restrictedQuerySystems`,
    `Papers.arxiv_2601_00835.exists_eval_eq_iff_exists_mem_restrictedQuerySystems`,
    `Papers.arxiv_2601_00835.not_computablePred_isRestrictedSystemSolvable`,
    `Papers.arxiv_2601_00835.not_computablePred_isRestrictedEqSolvable`,
    `Papers.arxiv_2601_00835.exists_not_computablePred_exists_eval_gt_eq_zero`).
  - Proof of Theorem 2.8 (`\label{main}`, lines 244–255): transformation of Diophantine systems
    over $\mathbb{N}_{>1}$ into equivalent Skolem-form systems of equations `x_i = x_j x_k`,
    `x_i = x_j + x_k`, `x_i = x_j + 1`, together with variable occurrence tracking for
    multiplication vs. additive/successor equations (`Papers.arxiv_2601_00835.SkolemEq`,
    `Papers.arxiv_2601_00835.SkolemEq.IsSystemGtOneSolvable`,
    `Papers.arxiv_2601_00835.toSkolemSystem`,
    `Papers.arxiv_2601_00835.isSystemGtOneSolvable_toSkolemSystem_iff`,
    `Papers.arxiv_2601_00835.SkolemEq.not_computablePred_isSystemGtOneSolvable`,
    `Papers.arxiv_2601_00835.SkolemEq.varBound`,
    `Papers.arxiv_2601_00835.SkolemEq.allVars`,
    `Papers.arxiv_2601_00835.SkolemEq.mulVars`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00835

/-! ### 1. Restricted Diophantine Problem over `{m : ℕ // k < m}` -/

/-- Solvability of a finite system of integer multivariate polynomials over natural numbers
strictly greater than `k`: `S.2` is a finite list of polynomials in `S.1` variables admitting a
common zero with all coordinates in `{m : ℕ // k < m}`. -/
def IsMvPolyRestrictedSystemSolvable (k : ℕ) (S : Σ n : ℕ, List (MvPolynomial (Fin n) ℤ)) : Prop :=
  ∃ x : Fin S.1 → {m : ℕ // k < m}, ∀ P ∈ S.2,
    MvPolynomial.eval (fun i ↦ ((x i).1 : ℤ)) P = 0

/-- Definitional unfolding of `IsMvPolyRestrictedSystemSolvable`. -/
theorem isMvPolyRestrictedSystemSolvable_def (k : ℕ)
    (S : Σ n : ℕ, List (MvPolynomial (Fin n) ℤ)) :
    IsMvPolyRestrictedSystemSolvable k S =
      ∃ x : Fin S.1 → {m : ℕ // k < m}, ∀ P ∈ S.2,
        MvPolynomial.eval (fun i ↦ ((x i).1 : ℤ)) P = 0 := by rfl

@[simp, grind =] theorem isMvPolyRestrictedSystemSolvable_iff {k : ℕ}
    {S : Σ n : ℕ, List (MvPolynomial (Fin n) ℤ)} :
    IsMvPolyRestrictedSystemSolvable k S ↔
      ∃ x : Fin S.1 → {m : ℕ // k < m}, ∀ P ∈ S.2,
        MvPolynomial.eval (fun i ↦ ((x i).1 : ℤ)) P = 0 := by rfl

private lemma eval_eval₂_C {σ τ : Type*} (f : σ → MvPolynomial τ ℤ) (v : τ → ℤ)
    (P : MvPolynomial σ ℤ) :
    MvPolynomial.eval v (MvPolynomial.eval₂ MvPolynomial.C f P) =
      MvPolynomial.eval (fun s ↦ MvPolynomial.eval v (f s)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
  | add _ _ ihp ihq => simp [MvPolynomial.eval₂_add, ihp, ihq]
  | mul_X _ _ ih => simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ih]

/-- **Undecidability of parameterized polynomial solvability over `{n : ℕ // k < n}`**: for every
`k : ℕ`, there exist a witness arity `m : ℕ` and an integer polynomial
`P ∈ MvPolynomial (Fin 1 ⊕ Fin m) ℤ` such that deciding whether `P(e, w) = 0` admits a solution
`w : Fin m → {n : ℕ // k < n}` is undecidable (`¬ ComputablePred`). -/
theorem exists_not_computablePred_exists_eval_gt_eq_zero (k : ℕ) :
    ∃ (m : ℕ) (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ),
      ¬ ComputablePred fun e : ℕ ↦ ∃ w : Fin m → {n : ℕ // k < n},
        MvPolynomial.eval (Sum.elim ![(e : ℤ)] (fun j ↦ ((w j).1 : ℤ))) P = 0 := by
  obtain ⟨m, P, hP⟩ := MvPolynomial.not_computablePred_exists_eval_nat_eq_zero
  let shiftSubst : Fin 1 ⊕ Fin m → MvPolynomial (Fin 1 ⊕ Fin m) ℤ :=
    Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl i))
      (fun j ↦ MvPolynomial.X (Sum.inr j) - MvPolynomial.C ((k + 1 : ℕ) : ℤ))
  refine ⟨m, MvPolynomial.eval₂ MvPolynomial.C shiftSubst P, fun hcomp ↦ hP ?_⟩
  refine hcomp.of_eq fun e ↦ ⟨fun ⟨w, hw⟩ ↦ ⟨fun j ↦ (w j).1 - (k + 1), ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨fun j ↦ ⟨u j + (k + 1), by omega⟩, ?_⟩⟩
  · rw [eval_eval₂_C] at hw
    have hσ : (fun s ↦ MvPolynomial.eval (Sum.elim ![(e : ℤ)] (fun j ↦ ((w j).1 : ℤ)))
        (shiftSubst s)) = Sum.elim ![(e : ℤ)] (fun j ↦ (((w j).1 - (k + 1) : ℕ) : ℤ)) := by
      ext s; rcases s with i | j <;> [fin_cases i; skip] <;>
        simp [shiftSubst, Int.ofNat_sub (w _).2]
    rwa [hσ] at hw
  · rw [eval_eval₂_C]
    have hσ : (fun s ↦ MvPolynomial.eval (Sum.elim ![(e : ℤ)]
        (fun j : Fin m ↦ ((u j + (k + 1) : ℕ) : ℤ))) (shiftSubst s)) =
        Sum.elim ![(e : ℤ)] (fun j ↦ (u j : ℤ)) := by
      ext s; rcases s with i | j <;> [fin_cases i; skip] <;> simp [shiftSubst]
    rwa [hσ]

/-- Solvability of a syntactic arithmetic equation `p.1 = p.2` over natural numbers strictly
greater than `k`. -/
def IsRestrictedEqSolvable (k : ℕ) (p : QFArithTerm × QFArithTerm) : Prop :=
  ∃ x : ℕ → {m : ℕ // k < m}, p.1.eval (fun i ↦ (x i).1) = p.2.eval (fun i ↦ (x i).1)

/-- Definitional unfolding of `IsRestrictedEqSolvable`. -/
theorem isRestrictedEqSolvable_def (k : ℕ) (p : QFArithTerm × QFArithTerm) :
    IsRestrictedEqSolvable k p =
      ∃ x : ℕ → {m : ℕ // k < m}, p.1.eval (fun i ↦ (x i).1) = p.2.eval (fun i ↦ (x i).1) := by rfl

@[simp, grind =] theorem isRestrictedEqSolvable_iff {k : ℕ} {p : QFArithTerm × QFArithTerm} :
    IsRestrictedEqSolvable k p ↔
      ∃ x : ℕ → {m : ℕ // k < m}, p.1.eval (fun i ↦ (x i).1) = p.2.eval (fun i ↦ (x i).1) := by rfl

/-- Solvability of a finite system of syntactic arithmetic equations over natural numbers strictly
greater than `k`. -/
def IsRestrictedSystemSolvable (k : ℕ) (S : List (QFArithTerm × QFArithTerm)) : Prop :=
  ∃ x : ℕ → {m : ℕ // k < m}, ∀ eq ∈ S,
    eq.1.eval (fun i ↦ (x i).1) = eq.2.eval (fun i ↦ (x i).1)

/-- Definitional unfolding of `IsRestrictedSystemSolvable`. -/
theorem isRestrictedSystemSolvable_def (k : ℕ) (S : List (QFArithTerm × QFArithTerm)) :
    IsRestrictedSystemSolvable k S = ∃ x : ℕ → {m : ℕ // k < m}, ∀ eq ∈ S,
      eq.1.eval (fun i ↦ (x i).1) = eq.2.eval (fun i ↦ (x i).1) := by rfl

@[simp, grind =] theorem isRestrictedSystemSolvable_iff {k : ℕ}
    {S : List (QFArithTerm × QFArithTerm)} :
    IsRestrictedSystemSolvable k S ↔ ∃ x : ℕ → {m : ℕ // k < m}, ∀ eq ∈ S,
      eq.1.eval (fun i ↦ (x i).1) = eq.2.eval (fun i ↦ (x i).1) := by rfl

/-- Strict upper bound on all variable indices occurring in a finite list of syntactic equations. -/
def systemVarBound (S : List (QFArithTerm × QFArithTerm)) : ℕ :=
  S.foldr (fun eq b ↦ max (max eq.1.varBound eq.2.varBound) b) 0

/-- Definitional unfolding of `systemVarBound`. -/
theorem systemVarBound_def (S : List (QFArithTerm × QFArithTerm)) :
    systemVarBound S = S.foldr (fun eq b ↦ max (max eq.1.varBound eq.2.varBound) b) 0 := by rfl

@[simp, grind =] theorem systemVarBound_nil : systemVarBound [] = 0 := by rfl
@[simp, grind =] theorem systemVarBound_cons (eq : QFArithTerm × QFArithTerm)
    (S : List (QFArithTerm × QFArithTerm)) :
    systemVarBound (eq :: S) = max (max eq.1.varBound eq.2.varBound) (systemVarBound S) := by rfl

/-- `systemVarBound` is primitive recursive. -/
theorem primrec_systemVarBound : Primrec systemVarBound :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp
      (Primrec.nat_max.comp
        (QFArithTerm.primrec_varBound.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (QFArithTerm.primrec_varBound.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂

private lemma boundedVars_of_mem_system {S : List (QFArithTerm × QFArithTerm)}
    {eq : QFArithTerm × QFArithTerm} (heq : eq ∈ S) :
    eq.1.BoundedVars (systemVarBound S) ∧ eq.2.BoundedVars (systemVarBound S) := by
  induction S with
  | nil => cases heq
  | cons hd tl ih =>
    rcases List.mem_cons.mp heq with rfl | hmem
    · exact ⟨(QFArithTerm.boundedVars_varBound eq.1).mono ((le_max_left _ _).trans
          (le_max_left _ _)),
        (QFArithTerm.boundedVars_varBound eq.2).mono ((le_max_right _ _).trans
          (le_max_left _ _))⟩
    · exact ⟨(ih hmem).1.mono (le_max_right _ _), (ih hmem).2.mono (le_max_right _ _)⟩

private lemma eval_congr_of_boundedVars {n : ℕ} {t : QFArithTerm} (ht : t.BoundedVars n)
    {x y : ℕ → ℕ} (hxy : ∀ i < n, x i = y i) : t.eval x = t.eval y := by
  induction t with
  | var i => exact hxy i ht
  | zero | one => simp
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [ih₁ ht.1, ih₂ ht.2]

private def numeralConst : ℕ → QFArithTerm
  | 0 => .zero
  | n + 1 => .add (numeralConst n) .one

private lemma eval_numeralConst (x : ℕ → ℕ) (n : ℕ) : (numeralConst n).eval x = n := by
  induction n <;> simp [numeralConst, *]

private lemma primrec_numeralConst : Primrec numeralConst :=
  (Primrec.nat_rec₁ QFArithTerm.zero
    (QFArithTerm.primrec₂_add.comp Primrec.snd (Primrec.const QFArithTerm.one)).to₂).of_eq
    fun n ↦ by induction n <;> simp [numeralConst, *]

private def substTermVar (m c : ℕ) : QFArithTerm → QFArithTerm
  | .var i => if i = m then numeralConst c else .var i
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (substTermVar m c t₁) (substTermVar m c t₂)
  | .mul t₁ t₂ => .mul (substTermVar m c t₁) (substTermVar m c t₂)

private lemma eval_substTermVar (m c : ℕ) (t : QFArithTerm) (x : ℕ → ℕ) :
    (substTermVar m c t).eval x = t.eval (Function.update x m c) := by
  induction t with
  | var i => dsimp [substTermVar]; split_ifs with h <;> simp [h, Function.update, eval_numeralConst]
  | zero | one => simp [substTermVar]
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [substTermVar, ih₁, ih₂]

private lemma primrec_substTermVar :
    Primrec fun p : (ℕ × ℕ) × QFArithTerm ↦ substTermVar p.1.1 p.1.2 p.2 := by
  let r1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd
    (α := (ℕ × ℕ) × QFArithTerm) (β := (QFArithTerm × QFArithTerm) × (QFArithTerm × QFArithTerm))))
  let r2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd
    (α := (ℕ × ℕ) × QFArithTerm) (β := (QFArithTerm × QFArithTerm) × (QFArithTerm × QFArithTerm))))
  have hfv : Primrec₂ fun (p : (ℕ × ℕ) × QFArithTerm) (i : ℕ) ↦
      if i = p.1.1 then numeralConst p.1.2 else QFArithTerm.var i :=
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (primrec_numeralConst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (QFArithTerm.primrec_var.comp Primrec.snd)).to₂
  exact (QFArithTerm.primrec_recOn Primrec.snd hfv (Primrec.const QFArithTerm.zero)
    (Primrec.const QFArithTerm.one) (QFArithTerm.primrec₂_add.comp r1 r2).to₂
    (QFArithTerm.primrec₂_mul.comp r1 r2).to₂).of_eq fun ⟨⟨_, _⟩, t⟩ ↦ by
      dsimp only [QFArithTerm.recOn]; induction t <;> simp [substTermVar, *]

private def substSystemVar (m c : ℕ) (S : List (QFArithTerm × QFArithTerm)) :
    List (QFArithTerm × QFArithTerm) :=
  S.map fun eq ↦ (substTermVar m c eq.1, substTermVar m c eq.2)

private lemma primrec_substSystemVar :
    Primrec fun p : (ℕ × ℕ) × List (QFArithTerm × QFArithTerm) ↦ substSystemVar p.1.1 p.1.2 p.2 :=
  Primrec.list_map Primrec.snd (Primrec.pair
    (primrec_substTermVar.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
    (primrec_substTermVar.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))).to₂

private def restrictedQueryStep (k m : ℕ)
    (acc : List (List (QFArithTerm × QFArithTerm))) :
    List (List (QFArithTerm × QFArithTerm)) :=
  acc.flatMap fun S' ↦ S' :: (List.range (k + 1)).map fun c ↦ substSystemVar m c S'

private lemma primrec_restrictedQueryStep :
    Primrec fun p : (ℕ × ℕ) × List (List (QFArithTerm × QFArithTerm)) ↦
      restrictedQueryStep p.1.1 p.1.2 p.2 := by
  have hmap := Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp
      (Primrec.fst (α := (ℕ × ℕ) × List (List (QFArithTerm × QFArithTerm)))
        (β := List (QFArithTerm × QFArithTerm)))))))
    (primrec_substSystemVar.comp (Primrec.pair
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd) (Primrec.snd.comp Primrec.fst))).to₂
  exact Primrec.list_flatMap Primrec.snd (Primrec.list_cons.comp Primrec.snd hmap).to₂

/-- Rybalov's finite subset-assignment query family `A(S)` for threshold `k`: branches over every
variable index `m < systemVarBound S`, either leaving `x_m` unassigned (to range over
`{n : ℕ // k < n}`) or substituting `x_m := c` for each `c ∈ {0, …, k}`. -/
def restrictedQuerySystems (k : ℕ) (S : List (QFArithTerm × QFArithTerm)) :
    List (List (QFArithTerm × QFArithTerm)) :=
  Nat.rec [S] (restrictedQueryStep k) (systemVarBound S)

/-- `restrictedQuerySystems` is primitive recursive in `(k, S)`. -/
theorem primrec₂_restrictedQuerySystems : Primrec₂ restrictedQuerySystems :=
  (Primrec.nat_rec' (primrec_systemVarBound.comp Primrec.snd)
    (Primrec.list_cons.comp Primrec.snd
      (Primrec.const ([] : List (List (QFArithTerm × QFArithTerm)))))
    (primrec_restrictedQueryStep.comp
      (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))).to₂).to₂

/-- For every `k : ℕ`, `restrictedQuerySystems k` is primitive recursive. -/
theorem primrec_restrictedQuerySystems (k : ℕ) : Primrec (restrictedQuerySystems k) :=
  primrec₂_restrictedQuerySystems.comp (Primrec.const k) Primrec.id

/-- For every `k : ℕ`, `restrictedQuerySystems k` is computable. -/
theorem computable_restrictedQuerySystems (k : ℕ) : Computable (restrictedQuerySystems k) :=
  (primrec_restrictedQuerySystems k).to_comp

private def PartialRestrictedSol (k n m : ℕ) (S' : List (QFArithTerm × QFArithTerm)) : Prop :=
  ∃ x : ℕ → ℕ, (∀ i < m, k < x i) ∧ (∀ i, n ≤ i → k < x i) ∧
    ∀ eq ∈ S', eq.1.eval x = eq.2.eval x

private lemma partialRestrictedSol_step_iff {k n m : ℕ} (hm : m < n)
    (S' : List (QFArithTerm × QFArithTerm)) :
    PartialRestrictedSol k n m S' ↔
      PartialRestrictedSol k n (m + 1) S' ∨
        ∃ c ∈ List.range (k + 1), PartialRestrictedSol k n (m + 1) (substSystemVar m c S') := by
  constructor
  · rintro ⟨x, hlt, hge, hsol⟩
    by_cases hxm : k < x m
    · refine Or.inl ⟨x, fun i hi ↦ ?_, hge, hsol⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;> [exact hlt i hi'; exact hxm]
    · refine Or.inr ⟨x m, List.mem_range.mpr (by omega),
        Function.update x m (k + 1), fun i hi ↦ ?_, fun i hi ↦ ?_, fun eq heq ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · simpa [Function.update, Nat.ne_of_lt hi'] using hlt i hi'
        · simp
      · simpa [Function.update, show i ≠ m by omega] using hge i hi
      · obtain ⟨eq₀, heq₀, rfl⟩ := List.mem_map.mp heq
        rw [eval_substTermVar, eval_substTermVar]
        have hupd : Function.update (Function.update x m (k + 1)) m (x m) = x := by
          ext j; by_cases hj : j = m <;> simp [Function.update, hj]
        rw [hupd]; exact hsol eq₀ heq₀
  · rintro (⟨x, hlt, hge, hsol⟩ | ⟨c, _, x, hlt, hge, hsol⟩)
    · exact ⟨x, fun i hi ↦ hlt i (Nat.lt_succ_of_lt hi), hge, hsol⟩
    · refine ⟨Function.update x m c, fun i hi ↦ ?_, fun i hi ↦ ?_, fun eq heq ↦ ?_⟩
      · simpa [Function.update, Nat.ne_of_lt hi] using hlt i (Nat.lt_succ_of_lt hi)
      · simpa [Function.update, show i ≠ m by omega] using hge i hi
      · simpa only [eval_substTermVar] using hsol _ (List.mem_map_of_mem heq)

/-- **Correctness of the finite subset-assignment query family `A(S)`**: a finite system `S` of
syntactic arithmetic equations has a solution over `ℕ` if and only if at least one specialized
query system `S' ∈ restrictedQuerySystems k S` has a solution over `{m : ℕ // k < m}`. -/
theorem exists_eval_eq_iff_exists_mem_restrictedQuerySystems (k : ℕ)
    (S : List (QFArithTerm × QFArithTerm)) :
    (∃ x : ℕ → ℕ, ∀ eq ∈ S, eq.1.eval x = eq.2.eval x) ↔
      ∃ S' ∈ restrictedQuerySystems k S, IsRestrictedSystemSolvable k S' := by
  let n := systemVarBound S
  have hzero : (∃ x : ℕ → ℕ, ∀ eq ∈ S, eq.1.eval x = eq.2.eval x) ↔
      PartialRestrictedSol k n 0 S := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, _, _, hx⟩ ↦ ⟨x, hx⟩⟩
    let x' : ℕ → ℕ := fun i ↦ if i < n then x i else k + 1
    refine ⟨x', fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
      fun i hi ↦ by simp [x', Nat.not_lt.mpr hi], fun eq heq ↦ ?_⟩
    obtain ⟨hb₁, hb₂⟩ := boundedVars_of_mem_system heq
    have hcongr : ∀ i < systemVarBound S, x' i = x i := fun i hi ↦ by simp [x', n, hi]
    rw [eval_congr_of_boundedVars hb₁ hcongr, eval_congr_of_boundedVars hb₂ hcongr]
    exact hx eq heq
  have hind : ∀ m ≤ n,
      (∃ S' ∈ (Nat.rec [S] (restrictedQueryStep k) m :
          List (List (QFArithTerm × QFArithTerm))), PartialRestrictedSol k n m S') ↔
        PartialRestrictedSol k n 0 S := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← ih (Nat.le_of_succ_le hm)]
      change (∃ S'', S'' ∈ restrictedQueryStep k m (Nat.rec [S] (restrictedQueryStep k) m) ∧
          PartialRestrictedSol k n (m + 1) S'') ↔ _
      simp only [restrictedQueryStep, List.mem_flatMap, List.mem_cons, List.mem_map]
      constructor
      · rintro ⟨S'', ⟨S', hS', hEq | ⟨c, hc, hEq⟩⟩, hsol⟩
        · subst hEq; exact ⟨S'', hS', (partialRestrictedSol_step_iff hm S'').mpr (Or.inl hsol)⟩
        · subst hEq
          exact ⟨S', hS', (partialRestrictedSol_step_iff hm S').mpr (Or.inr ⟨c, hc, hsol⟩)⟩
      · rintro ⟨S', hS', hsol⟩
        rcases (partialRestrictedSol_step_iff hm S').mp hsol with h₁ | ⟨c, hc, h₂⟩
        · exact ⟨S', ⟨S', hS', Or.inl rfl⟩, h₁⟩
        · exact ⟨substSystemVar m c S', ⟨S', hS', Or.inr ⟨c, hc, rfl⟩⟩, h₂⟩
  have htop : ∀ S', PartialRestrictedSol k n n S' ↔ IsRestrictedSystemSolvable k S' := fun S' ↦
    ⟨fun ⟨x, hlt, hge, hsol⟩ ↦
      ⟨fun i ↦ ⟨x i, if hi : i < n then hlt i hi else hge i (Nat.le_of_not_lt hi)⟩, hsol⟩,
     fun ⟨x, hsol⟩ ↦ ⟨fun i ↦ (x i).1, fun i _ ↦ (x i).2, fun i _ ↦ (x i).2, hsol⟩⟩
  rw [restrictedQuerySystems, hzero, ← hind n (le_refl n)]
  exact exists_congr fun S' ↦ and_congr_right fun _ ↦ htop S'

private lemma computablePred_exists_mem {α : Type*} [Primcodable α] {P : α → Prop}
    (hP : ComputablePred P) : ComputablePred fun L : List α ↦ ∃ a ∈ L, P a := by
  have hget : ComputablePred fun x : List α × ℕ ↦ ∃ a, x.1[x.2]? = some a ∧ P a :=
    ComputablePred.exists_eq_some_and Primrec.list_getElem?.to_comp
      (ComputablePred.computable_of_manyOneReducible ⟨Prod.snd, Computable.snd, fun _ ↦ Iff.rfl⟩ hP)
  have hlt := ComputablePred.exists_lt
    (p := fun (L : List α) (idx : ℕ) ↦ ∃ a, L[idx]? = some a ∧ P a) hget
  refine ComputablePred.computable_of_manyOneReducible
    ⟨fun L ↦ (L, L.length), (Primrec.pair Primrec.id Primrec.list_length).to_comp, fun L ↦ ?_⟩ hlt
  refine ⟨fun ⟨a, ha, hPa⟩ ↦ ?_,
    fun ⟨_, _, a, hget_eq, hPa⟩ ↦ ⟨a, List.mem_of_getElem? hget_eq, hPa⟩⟩
  obtain ⟨idx, hidx, hget_eq⟩ := List.mem_iff_getElem.mp ha
  exact ⟨idx, hidx, a, by simp [hidx, hget_eq], hPa⟩

/-- **Undecidability of the restricted Diophantine problem for systems**: for every natural number
`k`, `IsRestrictedSystemSolvable k` is not a computable predicate. -/
theorem not_computablePred_isRestrictedSystemSolvable (k : ℕ) :
    ¬ ComputablePred (IsRestrictedSystemSolvable k) := by
  intro hcomp
  refine QFArithTerm.not_computablePred_exists_eval_eq ?_
  have hred : Computable fun p : QFArithTerm × QFArithTerm ↦ restrictedQuerySystems k [p] :=
    (primrec_restrictedQuerySystems k).to_comp.comp
      (Primrec.list_cons.comp Primrec.id (Primrec.const [])).to_comp
  refine ComputablePred.computable_of_manyOneReducible
    ⟨fun p ↦ restrictedQuerySystems k [p], hred, fun p ↦ ?_⟩ (computablePred_exists_mem hcomp)
  simpa using exists_eval_eq_iff_exists_mem_restrictedQuerySystems k [p]

private def systemToSingleEq : List (QFArithTerm × QFArithTerm) → QFArithTerm × QFArithTerm
  | [] => (.zero, .zero)
  | eq :: tl =>
    let acc := systemToSingleEq tl
    (.add (.add (.mul eq.1 eq.1) (.mul eq.2 eq.2)) acc.1,
      .add (.add (.mul eq.1 eq.2) (.mul eq.1 eq.2)) acc.2)

private lemma primrec_systemToSingleEq : Primrec systemToSingleEq := by
  let Q := List (QFArithTerm × QFArithTerm) ×
    ((QFArithTerm × QFArithTerm) × (QFArithTerm × QFArithTerm))
  have heq1 : Primrec fun p : Q ↦ p.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have heq2 : Primrec fun p : Q ↦ p.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hacc1 : Primrec fun p : Q ↦ p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hacc2 : Primrec fun p : Q ↦ p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr Primrec.id (Primrec.const (QFArithTerm.zero, QFArithTerm.zero))
    (Primrec.pair
      (QFArithTerm.primrec₂_add.comp
        (QFArithTerm.primrec₂_add.comp (QFArithTerm.primrec₂_mul.comp heq1 heq1)
          (QFArithTerm.primrec₂_mul.comp heq2 heq2)) hacc1)
      (QFArithTerm.primrec₂_add.comp
        (QFArithTerm.primrec₂_add.comp (QFArithTerm.primrec₂_mul.comp heq1 heq2)
          (QFArithTerm.primrec₂_mul.comp heq1 heq2))
        hacc2)).to₂).of_eq fun S ↦ ?_
  induction S with
  | nil => rfl
  | cons _ _ ih => simp [systemToSingleEq, ← ih]

private lemma systemToSingleEq_spec (S : List (QFArithTerm × QFArithTerm)) (x : ℕ → ℕ) :
    (systemToSingleEq S).2.eval x ≤ (systemToSingleEq S).1.eval x ∧
      ((systemToSingleEq S).1.eval x = (systemToSingleEq S).2.eval x ↔
        ∀ eq ∈ S, eq.1.eval x = eq.2.eval x) := by
  have hsq (u v : ℕ) : u * v + u * v ≤ u * u + v * v ∧
      (u * u + v * v = u * v + u * v → u = v) := by
    rcases le_total u v with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h <;>
      exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩
  induction S with
  | nil => simp [systemToSingleEq]
  | cons eq tl ih =>
    obtain ⟨huv, huv_eq⟩ := hsq (eq.1.eval x) (eq.2.eval x)
    simp only [systemToSingleEq, QFArithTerm.eval_add, QFArithTerm.eval_mul, List.mem_cons,
      forall_eq_or_imp]
    exact ⟨Nat.add_le_add huv ih.1,
      fun heq ↦ ⟨huv_eq (by omega), ih.2.mp (by omega)⟩,
      fun ⟨h₀, htl⟩ ↦ by rw [h₀, ih.2.mpr htl]⟩

/-- **Undecidability of the restricted Diophantine problem for single equations**: for every
natural number `k`, `IsRestrictedEqSolvable k` is not a computable predicate. -/
theorem not_computablePred_isRestrictedEqSolvable (k : ℕ) :
    ¬ ComputablePred (IsRestrictedEqSolvable k) := by
  intro hcomp
  refine not_computablePred_isRestrictedSystemSolvable k
    (ComputablePred.computable_of_manyOneReducible
      ⟨systemToSingleEq, primrec_systemToSingleEq.to_comp, fun S ↦ ?_⟩ hcomp)
  simp only [isRestrictedSystemSolvable_iff, isRestrictedEqSolvable_iff]
  exact exists_congr fun x ↦ (systemToSingleEq_spec S (fun i ↦ (x i).1)).2.symm

/-- Non-vacuity witness: for every `k : ℕ`, there exists a solvable restricted system over
`{m : ℕ // k < m}`. -/
theorem exists_isRestrictedSystemSolvable (k : ℕ) :
    ∃ S : List (QFArithTerm × QFArithTerm), IsRestrictedSystemSolvable k S :=
  ⟨[(.var 0, .var 0)], ⟨fun _ ↦ ⟨k + 1, Nat.lt_succ_self k⟩, by simp⟩⟩

/-- Non-tautology witness: for every `k : ℕ`, there exists an unsolvable restricted system over
`{m : ℕ // k < m}`. -/
theorem exists_not_isRestrictedSystemSolvable (k : ℕ) :
    ∃ S : List (QFArithTerm × QFArithTerm), ¬ IsRestrictedSystemSolvable k S :=
  ⟨[(.zero, .one)], by rintro ⟨_, h⟩; simpa using h (.zero, .one) (by simp)⟩

/-! ### 2. Skolem-Form Diophantine Systems over `{m : ℕ // 1 < m}` -/

/-- Elementary three-constructor Skolem equations:
- `mul i j k` represents `x_i = x_j * x_k`,
- `add i j k` represents `x_i = x_j + x_k`,
- `succ i j` represents `x_i = x_j + 1`. -/
inductive SkolemEq : Type
  /-- Multiplication equation `x_i = x_j * x_k`. -/
  | mul (i j k : ℕ)
  /-- Addition equation `x_i = x_j + x_k`. -/
  | add (i j k : ℕ)
  /-- Successor equation `x_i = x_j + 1`. -/
  | succ (i j : ℕ)
  deriving DecidableEq, Repr

namespace SkolemEq

/-- Explicit bijection `SkolemEq → ℕ` via base-3 tag coding and Cantor pairing. -/
def encodeSkolemEq : SkolemEq → ℕ
  | .mul i j k => 3 * Nat.pair i (Nat.pair j k)
  | .add i j k => 3 * Nat.pair i (Nat.pair j k) + 1
  | .succ i j => 3 * Nat.pair i j + 2

/-- Inverse decoder `ℕ → SkolemEq` for `encodeSkolemEq`. -/
def ofNatSkolemEq (n : ℕ) : SkolemEq :=
  let q := n / 3
  match n % 3 with
  | 0 => .mul q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2
  | 1 => .add q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2
  | _ => .succ q.unpair.1 q.unpair.2

@[simp] theorem encodeSkolemEq_ofNatSkolemEq (n : ℕ) : encodeSkolemEq (ofNatSkolemEq n) = n := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [ofNatSkolemEq]
  rcases hmod with h0 | h1 | h2
  · simp only [h0, encodeSkolemEq, Nat.pair_unpair]; omega
  · simp only [h1, encodeSkolemEq, Nat.pair_unpair]; omega
  · simp only [h2, encodeSkolemEq, Nat.pair_unpair]; omega

@[simp] theorem ofNatSkolemEq_encodeSkolemEq (eq : SkolemEq) :
    ofNatSkolemEq (encodeSkolemEq eq) = eq := by
  cases eq with
  | mul i j k =>
    simp [encodeSkolemEq, ofNatSkolemEq, show (3 * Nat.pair i (Nat.pair j k)) / 3 =
      Nat.pair i (Nat.pair j k) by omega, show (3 * Nat.pair i (Nat.pair j k)) % 3 = 0 by omega]
  | add i j k =>
    simp [encodeSkolemEq, ofNatSkolemEq, show (3 * Nat.pair i (Nat.pair j k) + 1) / 3 =
      Nat.pair i (Nat.pair j k) by omega, show (3 * Nat.pair i (Nat.pair j k) + 1) % 3 = 1 by omega]
  | succ i j =>
    simp [encodeSkolemEq, ofNatSkolemEq, show (3 * Nat.pair i j + 2) / 3 = Nat.pair i j by omega,
      show (3 * Nat.pair i j + 2) % 3 = 2 by omega]

/-- `Denumerable` instance on `SkolemEq` via `encodeSkolemEq` and `ofNatSkolemEq`. -/
instance instDenumerable : Denumerable SkolemEq where
  encode := encodeSkolemEq
  decode n := some (ofNatSkolemEq n)
  encodek eq := congrArg some (ofNatSkolemEq_encodeSkolemEq eq)
  decode_inv n := ⟨ofNatSkolemEq n, rfl, encodeSkolemEq_ofNatSkolemEq n⟩

/-- `Primcodable` instance on `SkolemEq`. -/
instance instPrimcodable : Primcodable SkolemEq := Primcodable.ofDenumerable SkolemEq

@[simp] theorem encode_eq_encodeSkolemEq (eq : SkolemEq) :
    Encodable.encode eq = encodeSkolemEq eq := by rfl
@[simp] theorem ofNat_eq_ofNatSkolemEq (n : ℕ) :
    Denumerable.ofNat SkolemEq n = ofNatSkolemEq n := by rfl

private lemma primrec_pair3 : Primrec fun p : ℕ × ℕ × ℕ ↦ Nat.pair p.1 (Nat.pair p.2.1 p.2.2) :=
  Primrec₂.natPair.comp Primrec.fst
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

/-- Constructor `SkolemEq.mul` (uncurried on `ℕ × ℕ × ℕ`) is primitive recursive. -/
theorem primrec_mul : Primrec fun p : ℕ × ℕ × ℕ ↦ SkolemEq.mul p.1 p.2.1 p.2.2 :=
  Primrec.encode_iff.mp <| (Primrec.nat_mul.comp (Primrec.const 3) primrec_pair3).of_eq fun _ ↦ rfl

/-- Constructor `SkolemEq.add` (uncurried on `ℕ × ℕ × ℕ`) is primitive recursive. -/
theorem primrec_add : Primrec fun p : ℕ × ℕ × ℕ ↦ SkolemEq.add p.1 p.2.1 p.2.2 :=
  Primrec.encode_iff.mp <|
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) primrec_pair3)
      (Primrec.const 1)).of_eq fun _ ↦ rfl

/-- Constructor `SkolemEq.succ` is primitive recursive. -/
theorem primrec₂_succ : Primrec₂ SkolemEq.succ :=
  Primrec.encode_iff.mp <|
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 3) (Primrec₂.natPair.comp Primrec.fst Primrec.snd))
      (Primrec.const 2)).of_eq fun _ ↦ rfl

/-- Primitive-recursive case analysis principle on `SkolemEq`. -/
theorem primrec_casesOn {α σ : Type*} [Primcodable α] [Primcodable σ]
    {e : α → SkolemEq} (he : Primrec e)
    {fm : α → ℕ × ℕ × ℕ → σ} (hfm : Primrec₂ fm)
    {fa : α → ℕ × ℕ × ℕ → σ} (hfa : Primrec₂ fa)
    {fs : α → ℕ × ℕ → σ} (hfs : Primrec₂ fs) :
    Primrec fun a ↦ match e a with
      | .mul i j k => fm a (i, j, k)
      | .add i j k => fa a (i, j, k)
      | .succ i j => fs a (i, j) := by
  have hn := Primrec.encode.comp he
  have hq := Primrec.nat_div.comp hn (Primrec.const 3)
  have hr := Primrec.nat_mod.comp hn (Primrec.const 3)
  have hup := Primrec.unpair.comp hq
  have hup2 := Primrec.unpair.comp (Primrec.snd.comp hup)
  have h3 := Primrec.pair (Primrec.fst.comp hup)
    (Primrec.pair (Primrec.fst.comp hup2) (Primrec.snd.comp hup2))
  refine (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (hfm.comp Primrec.id h3)
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (hfa.comp Primrec.id h3)
      (hfs.comp Primrec.id hup))).of_eq fun a ↦ ?_
  cases h : e a with
  | mul i j k =>
    simp [encodeSkolemEq, show (3 * Nat.pair i (Nat.pair j k)) / 3 = Nat.pair i (Nat.pair j k) by
      omega, show (3 * Nat.pair i (Nat.pair j k)) % 3 = 0 by omega]
  | add i j k =>
    simp [encodeSkolemEq, show (3 * Nat.pair i (Nat.pair j k) + 1) / 3 =
      Nat.pair i (Nat.pair j k) by omega, show (3 * Nat.pair i (Nat.pair j k) + 1) % 3 = 1 by omega]
  | succ i j =>
    simp [encodeSkolemEq, show (3 * Nat.pair i j + 2) / 3 = Nat.pair i j by omega,
      show (3 * Nat.pair i j + 2) % 3 = 2 by omega]

/-- Semantics of an elementary Skolem equation under an assignment `x : ℕ → ℕ`. -/
def Eval (x : ℕ → ℕ) : SkolemEq → Prop
  | .mul i j k => x i = x j * x k
  | .add i j k => x i = x j + x k
  | .succ i j => x i = x j + 1

/-- Definitional unfolding of `SkolemEq.Eval`. -/
theorem eval_def (x : ℕ → ℕ) (eq : SkolemEq) :
    eq.Eval x ↔ match eq with
      | .mul i j k => x i = x j * x k
      | .add i j k => x i = x j + x k
      | .succ i j => x i = x j + 1 := by cases eq <;> rfl

@[simp, grind =] theorem eval_mul (x : ℕ → ℕ) (i j k : ℕ) :
    (mul i j k).Eval x ↔ x i = x j * x k := by rfl
@[simp, grind =] theorem eval_add (x : ℕ → ℕ) (i j k : ℕ) :
    (add i j k).Eval x ↔ x i = x j + x k := by rfl
@[simp, grind =] theorem eval_succ (x : ℕ → ℕ) (i j : ℕ) :
    (succ i j).Eval x ↔ x i = x j + 1 := by rfl

/-- Solvability of a finite Skolem-form system over natural numbers strictly greater than `1`. -/
def IsSystemGtOneSolvable (S : List SkolemEq) : Prop :=
  ∃ x : ℕ → {m : ℕ // 1 < m}, ∀ eq ∈ S, eq.Eval (fun i ↦ (x i).1)

/-- Definitional unfolding of `SkolemEq.IsSystemGtOneSolvable`. -/
theorem isSystemGtOneSolvable_def (S : List SkolemEq) :
    IsSystemGtOneSolvable S =
      ∃ x : ℕ → {m : ℕ // 1 < m}, ∀ eq ∈ S, eq.Eval (fun i ↦ (x i).1) := by rfl

@[simp, grind =] theorem isSystemGtOneSolvable_iff {S : List SkolemEq} :
    IsSystemGtOneSolvable S ↔
      ∃ x : ℕ → {m : ℕ // 1 < m}, ∀ eq ∈ S, eq.Eval (fun i ↦ (x i).1) := by rfl

private def eqVars : SkolemEq → List ℕ
  | .mul i j k | .add i j k => [i, j, k]
  | .succ i j => [i, j]

private def eqMulVars : SkolemEq → List ℕ
  | .mul i j k => [i, j, k]
  | .add _ _ _ | .succ _ _ => []

private lemma primrec₂_tripleList : Primrec₂ fun (_ : SkolemEq) (p : ℕ × ℕ × ℕ) ↦
    [p.1, p.2.1, p.2.2] :=
  (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const ([] : List ℕ))))).to₂

private lemma primrec_eqVars : Primrec eqVars :=
  (primrec_casesOn Primrec.id primrec₂_tripleList primrec₂_tripleList
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.const ([] : List ℕ)))).to₂).of_eq fun eq ↦ by cases eq <;> rfl

private lemma primrec_eqMulVars : Primrec eqMulVars :=
  (primrec_casesOn Primrec.id primrec₂_tripleList (Primrec.const ([] : List ℕ)).to₂
    (Primrec.const ([] : List ℕ)).to₂).of_eq fun eq ↦ by cases eq <;> rfl

/-- List of all variable indices occurring in a Skolem-form system `S`. -/
def allVars (S : List SkolemEq) : List ℕ := S.flatMap eqVars

@[simp, grind =] theorem allVars_nil : allVars [] = [] := by rfl
@[simp, grind =] theorem allVars_cons_mul (i j k : ℕ) (S : List SkolemEq) :
    allVars (.mul i j k :: S) = i :: j :: k :: allVars S := by rfl
@[simp, grind =] theorem allVars_cons_add (i j k : ℕ) (S : List SkolemEq) :
    allVars (.add i j k :: S) = i :: j :: k :: allVars S := by rfl
@[simp, grind =] theorem allVars_cons_succ (i j : ℕ) (S : List SkolemEq) :
    allVars (.succ i j :: S) = i :: j :: allVars S := by rfl

/-- `SkolemEq.allVars` is primitive recursive. -/
theorem primrec_allVars : Primrec allVars :=
  Primrec.list_flatMap Primrec.id (primrec_eqVars.comp Primrec.snd).to₂

/-- Characterization of variable indices occurring in `SkolemEq.allVars S`. -/
theorem mem_allVars_iff {v : ℕ} {S : List SkolemEq} :
    v ∈ allVars S ↔
      (∃ i j k : ℕ, SkolemEq.mul i j k ∈ S ∧ (v = i ∨ v = j ∨ v = k)) ∨
        (∃ i j k : ℕ, SkolemEq.add i j k ∈ S ∧ (v = i ∨ v = j ∨ v = k)) ∨
        (∃ i j : ℕ, SkolemEq.succ i j ∈ S ∧ (v = i ∨ v = j)) := by
  rw [allVars, List.mem_flatMap]
  constructor
  · rintro ⟨eq, heq, hv⟩
    cases eq with
    | mul i j k => exact Or.inl ⟨i, j, k, heq, by simpa [eqVars] using hv⟩
    | add i j k => exact Or.inr (Or.inl ⟨i, j, k, heq, by simpa [eqVars] using hv⟩)
    | succ i j => exact Or.inr (Or.inr ⟨i, j, heq, by simpa [eqVars] using hv⟩)
  · rintro (⟨i, j, k, heq, hv⟩ | ⟨i, j, k, heq, hv⟩ | ⟨i, j, heq, hv⟩)
    · exact ⟨.mul i j k, heq, by simpa [eqVars] using hv⟩
    · exact ⟨.add i j k, heq, by simpa [eqVars] using hv⟩
    · exact ⟨.succ i j, heq, by simpa [eqVars] using hv⟩

/-- List of all variable indices occurring in multiplication equations (`.mul`) of `S`. -/
def mulVars (S : List SkolemEq) : List ℕ := S.flatMap eqMulVars

@[simp, grind =] theorem mulVars_nil : mulVars [] = [] := by rfl
@[simp, grind =] theorem mulVars_cons_mul (i j k : ℕ) (S : List SkolemEq) :
    mulVars (.mul i j k :: S) = i :: j :: k :: mulVars S := by rfl
@[simp, grind =] theorem mulVars_cons_add (i j k : ℕ) (S : List SkolemEq) :
    mulVars (.add i j k :: S) = mulVars S := by rfl
@[simp, grind =] theorem mulVars_cons_succ (i j : ℕ) (S : List SkolemEq) :
    mulVars (.succ i j :: S) = mulVars S := by rfl

/-- `SkolemEq.mulVars` is primitive recursive. -/
theorem primrec_mulVars : Primrec mulVars :=
  Primrec.list_flatMap Primrec.id (primrec_eqMulVars.comp Primrec.snd).to₂

/-- Characterization of variable indices occurring in `SkolemEq.mulVars S`: `v ∈ mulVars S` if and
only if `v` appears in some `.mul i j k` equation of `S`. -/
theorem mem_mulVars_iff {v : ℕ} {S : List SkolemEq} :
    v ∈ mulVars S ↔ ∃ i j k : ℕ, SkolemEq.mul i j k ∈ S ∧ (v = i ∨ v = j ∨ v = k) := by
  rw [mulVars, List.mem_flatMap]
  constructor
  · rintro ⟨eq, heq, hv⟩
    cases eq with
    | mul i j k => exact ⟨i, j, k, heq, by simpa [eqMulVars] using hv⟩
    | add _ _ _ | succ _ _ => cases hv
  · rintro ⟨i, j, k, heq, hv⟩
    exact ⟨.mul i j k, heq, by simpa [eqMulVars] using hv⟩

/-- Every variable occurring in a `.mul` equation of `S` occurs in `allVars S`. -/
theorem mem_allVars_of_mem_mulVars {v : ℕ} {S : List SkolemEq} (hv : v ∈ mulVars S) :
    v ∈ allVars S :=
  mem_allVars_iff.mpr (Or.inl (mem_mulVars_iff.mp hv))

/-- Strict upper bound on all variable indices occurring in a Skolem-form system `S`. -/
def varBound (S : List SkolemEq) : ℕ :=
  (allVars S).foldr (fun v b ↦ max (v + 1) b) 0

/-- Definitional unfolding of `SkolemEq.varBound`. -/
theorem varBound_def (S : List SkolemEq) :
    varBound S = (allVars S).foldr (fun v b ↦ max (v + 1) b) 0 := by rfl

@[simp, grind =] theorem varBound_nil : varBound [] = 0 := by rfl

/-- `SkolemEq.varBound` is primitive recursive. -/
theorem primrec_varBound : Primrec varBound :=
  Primrec.list_foldr primrec_allVars (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- Every variable index occurring in `S` is strictly bounded by `SkolemEq.varBound S`. -/
theorem lt_varBound {v : ℕ} {S : List SkolemEq} (hv : v ∈ allVars S) : v < varBound S := by
  suffices ∀ L : List ℕ, v ∈ L → v < L.foldr (fun u b ↦ max (u + 1) b) 0 from this (allVars S) hv
  intro L hL; induction L with
  | nil => cases hL
  | cons u tl ih =>
    rcases List.mem_cons.mp hL with rfl | htl
    · exact (Nat.lt_succ_self v).trans_le (le_max_left _ _)
    · exact (ih htl).trans_le (le_max_right _ _)

/-- Variable indices of any `.mul i j k` equation in `S` are strictly bounded by `varBound S`. -/
theorem lt_varBound_of_mul {i j k : ℕ} {S : List SkolemEq} (h : SkolemEq.mul i j k ∈ S) :
    i < varBound S ∧ j < varBound S ∧ k < varBound S :=
  ⟨lt_varBound (mem_allVars_iff.mpr (Or.inl ⟨i, j, k, h, Or.inl rfl⟩)),
   lt_varBound (mem_allVars_iff.mpr (Or.inl ⟨i, j, k, h, Or.inr (Or.inl rfl)⟩)),
   lt_varBound (mem_allVars_iff.mpr (Or.inl ⟨i, j, k, h, Or.inr (Or.inr rfl)⟩))⟩

/-- Variable indices of any `.add i j k` equation in `S` are strictly bounded by `varBound S`. -/
theorem lt_varBound_of_add {i j k : ℕ} {S : List SkolemEq} (h : SkolemEq.add i j k ∈ S) :
    i < varBound S ∧ j < varBound S ∧ k < varBound S :=
  ⟨lt_varBound (mem_allVars_iff.mpr (Or.inr (Or.inl ⟨i, j, k, h, Or.inl rfl⟩))),
   lt_varBound (mem_allVars_iff.mpr (Or.inr (Or.inl ⟨i, j, k, h, Or.inr (Or.inl rfl)⟩))),
   lt_varBound (mem_allVars_iff.mpr (Or.inr (Or.inl ⟨i, j, k, h, Or.inr (Or.inr rfl)⟩)))⟩

/-- Variable indices of any `.succ i j` equation in `S` are strictly bounded by `varBound S`. -/
theorem lt_varBound_of_succ {i j : ℕ} {S : List SkolemEq} (h : SkolemEq.succ i j ∈ S) :
    i < varBound S ∧ j < varBound S :=
  ⟨lt_varBound (mem_allVars_iff.mpr (Or.inr (Or.inr ⟨i, j, h, Or.inl rfl⟩))),
   lt_varBound (mem_allVars_iff.mpr (Or.inr (Or.inr ⟨i, j, h, Or.inr rfl⟩)))⟩

/-- Evaluation of a Skolem-form system depends only on variable indices in `allVars S`. -/
theorem eval_congr_of_mem_allVars {S : List SkolemEq} {x y : ℕ → ℕ}
    (hxy : ∀ v ∈ allVars S, x v = y v) :
    (∀ eq ∈ S, eq.Eval x) ↔ (∀ eq ∈ S, eq.Eval y) := by
  refine forall₂_congr fun eq heq ↦ ?_
  have hv : ∀ v ∈ eqVars eq, x v = y v := fun v hv ↦ hxy v (List.mem_flatMap.mpr ⟨eq, heq, hv⟩)
  cases eq with
  | mul i j k | add i j k =>
    simp [hv i (by simp [eqVars]), hv j (by simp [eqVars]), hv k (by simp [eqVars])]
  | succ i j => simp [hv i (by simp [eqVars]), hv j (by simp [eqVars])]

end SkolemEq

/-! ### 3. Reduction of Restricted Diophantine Systems over `{m : ℕ // 1 < m}` to Skolem Form -/

private def termSlot (c₂ : ℕ) (t : QFArithTerm) (k : Fin 7) : ℕ :=
  (c₂ + 2) + 2 * (7 * Encodable.encode t + k.1)

private def eqSlot (c₂ : ℕ) (eq : QFArithTerm × QFArithTerm) : ℕ :=
  (c₂ + 2) + 2 * Encodable.encode eq + 1

private lemma primrec₂_termSlot (k : Fin 7) : Primrec₂ fun c₂ t ↦ termSlot c₂ t k :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 7) (Primrec.encode.comp Primrec.snd))
        (Primrec.const k.1)))).to₂

private lemma primrec₂_eqSlot : Primrec₂ eqSlot :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 1)).to₂

private def addTermSkolemEqs (c₂ : ℕ) (t₁ t₂ : QFArithTerm) : List SkolemEq :=
  let t := QFArithTerm.add t₁ t₂
  [.add (termSlot c₂ t 1) (termSlot c₂ t₁ 0) (termSlot c₂ t₂ 0),
   .add (termSlot c₂ t 1) (termSlot c₂ t 0) c₂]

private def mulTermSkolemEqs (c₂ : ℕ) (t₁ t₂ : QFArithTerm) : List SkolemEq :=
  let t := QFArithTerm.mul t₁ t₂
  let v₁ := termSlot c₂ t₁ 0
  let v₂ := termSlot c₂ t₂ 0
  [.mul (termSlot c₂ t 1) v₁ v₂,
   .add (termSlot c₂ t 2) (termSlot c₂ t 1) (c₂ + 1),
   .add (termSlot c₂ t 3) (termSlot c₂ t 2) c₂,
   .mul (termSlot c₂ t 4) c₂ v₁,
   .mul (termSlot c₂ t 5) c₂ v₂,
   .add (termSlot c₂ t 6) (termSlot c₂ t 4) (termSlot c₂ t 5),
   .add (termSlot c₂ t 3) (termSlot c₂ t 0) (termSlot c₂ t 6)]

private def compileTermSkolem (c₂ : ℕ) : QFArithTerm → List SkolemEq
  | .var i => [.add (termSlot c₂ (.var i) 0) i c₂]
  | .zero => [.succ (termSlot c₂ .zero 1) (termSlot c₂ .zero 0), .succ (termSlot c₂ .zero 1) c₂]
  | .one => [.succ (termSlot c₂ .one 0) c₂]
  | .add t₁ t₂ => compileTermSkolem c₂ t₁ ++ compileTermSkolem c₂ t₂ ++ addTermSkolemEqs c₂ t₁ t₂
  | .mul t₁ t₂ => compileTermSkolem c₂ t₁ ++ compileTermSkolem c₂ t₂ ++ mulTermSkolemEqs c₂ t₁ t₂

private lemma primrec₂_compileTermSkolem : Primrec₂ compileTermSkolem := by
  let P := ℕ × QFArithTerm
  let B := P × ((QFArithTerm × QFArithTerm) × (List SkolemEq × List SkolemEq))
  have hc2 : Primrec fun p : P ↦ p.1 := Primrec.fst
  have nilB : Primrec fun _ : B ↦ ([] : List SkolemEq) := Primrec.const []
  have bc2 : Primrec fun q : B ↦ q.1.1 := Primrec.fst.comp Primrec.fst
  have bc4 : Primrec fun q : B ↦ q.1.1 + 1 := Primrec.nat_add.comp bc2 (Primrec.const 1)
  have bt1 : Primrec fun q : B ↦ q.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have bt2 : Primrec fun q : B ↦ q.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have br12 : Primrec fun q : B ↦ q.2.2.1 ++ q.2.2.2 :=
    Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have bv1 := (primrec₂_termSlot 0).comp bc2 bt1
  have bv2 := (primrec₂_termSlot 0).comp bc2 bt2
  let addSlot (k : Fin 7) :=
    (primrec₂_termSlot k).comp bc2 (QFArithTerm.primrec₂_add.comp bt1 bt2)
  let mulSlot (k : Fin 7) :=
    (primrec₂_termSlot k).comp bc2 (QFArithTerm.primrec₂_mul.comp bt1 bt2)
  let mkMul (a b c : B → ℕ) (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :=
    SkolemEq.primrec_mul.comp (Primrec.pair ha (Primrec.pair hb hc))
  let mkAdd (a b c : B → ℕ) (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :=
    SkolemEq.primrec_add.comp (Primrec.pair ha (Primrec.pair hb hc))
  have hfv : Primrec₂ fun (p : P) (i : ℕ) ↦
      [SkolemEq.add (termSlot p.1 (.var i) 0) i p.1] :=
    (Primrec.list_cons.comp
      (SkolemEq.primrec_add.comp
        (Primrec.pair
          ((primrec₂_termSlot 0).comp (hc2.comp Primrec.fst)
            (QFArithTerm.primrec_var.comp Primrec.snd))
          (Primrec.pair Primrec.snd (hc2.comp Primrec.fst))))
      (Primrec.const ([] : List SkolemEq))).to₂
  have hfz : Primrec fun p : P ↦
      [SkolemEq.succ (termSlot p.1 .zero 1) (termSlot p.1 .zero 0),
       SkolemEq.succ (termSlot p.1 .zero 1) p.1] :=
    Primrec.list_cons.comp
      (SkolemEq.primrec₂_succ.comp
        ((primrec₂_termSlot 1).comp hc2 (Primrec.const QFArithTerm.zero))
        ((primrec₂_termSlot 0).comp hc2 (Primrec.const QFArithTerm.zero)))
      (Primrec.list_cons.comp
        (SkolemEq.primrec₂_succ.comp
          ((primrec₂_termSlot 1).comp hc2 (Primrec.const QFArithTerm.zero)) hc2)
        (Primrec.const ([] : List SkolemEq)))
  have hfo : Primrec fun p : P ↦ [SkolemEq.succ (termSlot p.1 .one 0) p.1] :=
    Primrec.list_cons.comp
      (SkolemEq.primrec₂_succ.comp
        ((primrec₂_termSlot 0).comp hc2 (Primrec.const QFArithTerm.one)) hc2)
      (Primrec.const ([] : List SkolemEq))
  have hfa : Primrec₂ fun (p : P) (q : (QFArithTerm × QFArithTerm) ×
      (List SkolemEq × List SkolemEq)) ↦
      q.2.1 ++ q.2.2 ++ addTermSkolemEqs p.1 q.1.1 q.1.2 :=
    (Primrec.list_append.comp br12
      (Primrec.list_cons.comp (mkAdd _ _ _ (addSlot 1) bv1 bv2)
        (Primrec.list_cons.comp (mkAdd _ _ _ (addSlot 1) (addSlot 0) bc2) nilB))).to₂
  have hfm : Primrec₂ fun (p : P) (q : (QFArithTerm × QFArithTerm) ×
      (List SkolemEq × List SkolemEq)) ↦
      q.2.1 ++ q.2.2 ++ mulTermSkolemEqs p.1 q.1.1 q.1.2 :=
    (Primrec.list_append.comp br12
      (Primrec.list_cons.comp (mkMul _ _ _ (mulSlot 1) bv1 bv2)
        (Primrec.list_cons.comp (mkAdd _ _ _ (mulSlot 2) (mulSlot 1) bc4)
          (Primrec.list_cons.comp (mkAdd _ _ _ (mulSlot 3) (mulSlot 2) bc2)
            (Primrec.list_cons.comp (mkMul _ _ _ (mulSlot 4) bc2 bv1)
              (Primrec.list_cons.comp (mkMul _ _ _ (mulSlot 5) bc2 bv2)
                (Primrec.list_cons.comp (mkAdd _ _ _ (mulSlot 6) (mulSlot 4) (mulSlot 5))
                  (Primrec.list_cons.comp (mkAdd _ _ _ (mulSlot 3) (mulSlot 0) (mulSlot 6))
                    nilB)))))))).to₂
  refine Primrec₂.of_eq
    (QFArithTerm.primrec_recOn Primrec.snd hfv hfz hfo hfa hfm).to₂ fun _ t ↦ ?_
  dsimp only [QFArithTerm.recOn]
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => dsimp only; rw [compileTermSkolem, ih₁, ih₂]

private def compileEqSkolem (c₂ : ℕ) (eq : QFArithTerm × QFArithTerm) : List SkolemEq :=
  compileTermSkolem c₂ eq.1 ++ compileTermSkolem c₂ eq.2 ++
    [.succ (eqSlot c₂ eq) (termSlot c₂ eq.1 0), .succ (eqSlot c₂ eq) (termSlot c₂ eq.2 0)]

/-- Primitive-recursive reduction of a finite system of syntactic arithmetic equations over
`{m : ℕ // 1 < m}` to an equivalent Skolem-form system over `{m : ℕ // 1 < m}`. -/
def toSkolemSystem (S : List (QFArithTerm × QFArithTerm)) : List SkolemEq :=
  let c₂ := systemVarBound S
  .add (c₂ + 1) c₂ c₂ :: .mul (c₂ + 1) c₂ c₂ :: S.flatMap (compileEqSkolem c₂)

/-- `toSkolemSystem` is primitive recursive. -/
theorem primrec_toSkolemSystem : Primrec toSkolemSystem := by
  let Q := List (QFArithTerm × QFArithTerm) × (QFArithTerm × QFArithTerm)
  have hc2 := primrec_systemVarBound
  have hc4 := Primrec.succ.comp hc2
  have qc2 : Primrec fun q : Q ↦ systemVarBound q.1 := primrec_systemVarBound.comp Primrec.fst
  have qt1 : Primrec fun q : Q ↦ q.2.1 := Primrec.fst.comp Primrec.snd
  have qt2 : Primrec fun q : Q ↦ q.2.2 := Primrec.snd.comp Primrec.snd
  have qw := primrec₂_eqSlot.comp qc2 Primrec.snd
  have heq : Primrec₂ fun (S : List (QFArithTerm × QFArithTerm)) (eq : QFArithTerm × QFArithTerm) ↦
      compileEqSkolem (systemVarBound S) eq :=
    (Primrec.list_append.comp
      (Primrec.list_append.comp (primrec₂_compileTermSkolem.comp qc2 qt1)
        (primrec₂_compileTermSkolem.comp qc2 qt2))
      (Primrec.list_cons.comp
        (SkolemEq.primrec₂_succ.comp qw ((primrec₂_termSlot 0).comp qc2 qt1))
        (Primrec.list_cons.comp
          (SkolemEq.primrec₂_succ.comp qw ((primrec₂_termSlot 0).comp qc2 qt2))
          (Primrec.const ([] : List SkolemEq))))).to₂
  exact Primrec.list_cons.comp
    (SkolemEq.primrec_add.comp (Primrec.pair hc4 (Primrec.pair hc2 hc2)))
    (Primrec.list_cons.comp
      (SkolemEq.primrec_mul.comp (Primrec.pair hc4 (Primrec.pair hc2 hc2)))
      (Primrec.list_flatMap Primrec.id heq))

/-- `toSkolemSystem` is computable. -/
theorem computable_toSkolemSystem : Computable toSkolemSystem :=
  primrec_toSkolemSystem.to_comp

private def termSlotVal (x : ℕ → ℕ) (t : QFArithTerm) : ℕ → ℕ
  | 0 => t.eval x + 2
  | 1 => match t with
    | .zero => 3
    | .add t₁ t₂ => t₁.eval x + t₂.eval x + 4
    | .mul t₁ t₂ => (t₁.eval x + 2) * (t₂.eval x + 2)
    | _ => 2
  | 2 => match t with | .mul t₁ t₂ => (t₁.eval x + 2) * (t₂.eval x + 2) + 4 | _ => 2
  | 3 => match t with | .mul t₁ t₂ => (t₁.eval x + 2) * (t₂.eval x + 2) + 6 | _ => 2
  | 4 => match t with | .mul t₁ _ => 2 * (t₁.eval x + 2) | _ => 2
  | 5 => match t with | .mul _ t₂ => 2 * (t₂.eval x + 2) | _ => 2
  | _ => match t with | .mul t₁ t₂ => 2 * (t₁.eval x + 2) + 2 * (t₂.eval x + 2) | _ => 2

private lemma gt_one_termSlotVal (x : ℕ → ℕ) (t : QFArithTerm) (k : ℕ) :
    1 < termSlotVal x t k := by
  match k with
  | 0 => simp [termSlotVal]
  | 1 | 2 | 3 | 4 | 5 | _ + 6 => cases t <;> simp only [termSlotVal] <;> nlinarith

private def skolemWitness (c₂ : ℕ) (x : ℕ → ℕ) (w : ℕ) : ℕ :=
  if w < c₂ then x w
  else if w = c₂ then 2
  else if w = c₂ + 1 then 4
  else
    let m := w - (c₂ + 2)
    if m % 2 = 0 then
      let q := m / 2
      termSlotVal x (Denumerable.ofNat QFArithTerm (q / 7)) (q % 7)
    else
      (Denumerable.ofNat (QFArithTerm × QFArithTerm) (m / 2)).1.eval x + 3

private lemma gt_one_skolemWitness {c₂ : ℕ} {x : ℕ → ℕ} (hx : ∀ i < c₂, 1 < x i) (w : ℕ) :
    1 < skolemWitness c₂ x w := by
  dsimp only [skolemWitness]
  split_ifs with h₁ <;> [exact hx w h₁; omega; omega; exact gt_one_termSlotVal x _ _; omega]

@[simp] private lemma skolemWitness_c₂ (c₂ : ℕ) (x : ℕ → ℕ) :
    skolemWitness c₂ x c₂ = 2 := by simp [skolemWitness]

@[simp] private lemma skolemWitness_c₄ (c₂ : ℕ) (x : ℕ → ℕ) :
    skolemWitness c₂ x (c₂ + 1) = 4 := by simp [skolemWitness]

private lemma skolemWitness_var {c₂ : ℕ} (x : ℕ → ℕ) {i : ℕ} (hi : i < c₂) :
    skolemWitness c₂ x i = x i := by simp [skolemWitness, hi]

@[simp] private lemma skolemWitness_termSlot (c₂ : ℕ) (x : ℕ → ℕ) (t : QFArithTerm) (k : Fin 7) :
    skolemWitness c₂ x (termSlot c₂ t k) = termSlotVal x t k.1 := by
  have hk : k.1 < 7 := k.2
  dsimp only [skolemWitness, termSlot]
  split_ifs with h₁ h₂ h₃ h₄ <;> try omega
  have hq : (c₂ + 2 + 2 * (7 * Encodable.encode t + k.1) - (c₂ + 2)) / 2 / 7 =
      Encodable.encode t := by omega
  have hr : (c₂ + 2 + 2 * (7 * Encodable.encode t + k.1) - (c₂ + 2)) / 2 % 7 = k.1 := by omega
  rw [hq, hr, Denumerable.ofNat_encode]

@[simp] private lemma skolemWitness_eqSlot (c₂ : ℕ) (x : ℕ → ℕ) (eq : QFArithTerm × QFArithTerm) :
    skolemWitness c₂ x (eqSlot c₂ eq) = eq.1.eval x + 3 := by
  dsimp only [skolemWitness, eqSlot]
  split_ifs with h₁ h₂ h₃ h₄ <;> try omega
  have hq : (c₂ + 2 + 2 * Encodable.encode eq + 1 - (c₂ + 2)) / 2 = Encodable.encode eq := by omega
  rw [hq, Denumerable.ofNat_encode]

private lemma compileTermSkolem_sound (c₂ : ℕ) (t : QFArithTerm) {y : ℕ → ℕ}
    (hc₂ : y c₂ = 2) (hc₄ : y (c₂ + 1) = 4)
    (heval : ∀ e ∈ compileTermSkolem c₂ t, e.Eval y) :
    y (termSlot c₂ t 0) = t.eval y + 2 := by
  induction t with
  | var i =>
    have h := heval (.add (termSlot c₂ (.var i) 0) i c₂) (by simp [compileTermSkolem])
    simp only [SkolemEq.eval_add] at h; simp [h, hc₂]
  | zero =>
    simp only [compileTermSkolem, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, SkolemEq.eval_succ] at heval
    simp; omega
  | one =>
    have h := heval (.succ (termSlot c₂ .one 0) c₂) (by simp [compileTermSkolem])
    simp only [SkolemEq.eval_succ] at h; simp [h, hc₂]
  | add t₁ t₂ ih₁ ih₂ =>
    have hy₁ := ih₁ fun e he ↦ heval e (List.mem_append_left _ (List.mem_append_left _ he))
    have hy₂ := ih₂ fun e he ↦ heval e (List.mem_append_left _ (List.mem_append_right _ he))
    have htl : ∀ e ∈ addTermSkolemEqs c₂ t₁ t₂, e.Eval y :=
      fun e he ↦ heval e (List.mem_append_right _ he)
    simp only [addTermSkolemEqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, SkolemEq.eval_add] at htl
    rcases htl with ⟨ha₁, ha₂⟩
    rw [hy₁, hy₂] at ha₁; rw [hc₂] at ha₂; simp only [QFArithTerm.eval_add]; omega
  | mul t₁ t₂ ih₁ ih₂ =>
    have hy₁ := ih₁ fun e he ↦ heval e (List.mem_append_left _ (List.mem_append_left _ he))
    have hy₂ := ih₂ fun e he ↦ heval e (List.mem_append_left _ (List.mem_append_right _ he))
    have htl : ∀ e ∈ mulTermSkolemEqs c₂ t₁ t₂, e.Eval y :=
      fun e he ↦ heval e (List.mem_append_right _ he)
    simp only [mulTermSkolemEqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, SkolemEq.eval_mul, SkolemEq.eval_add] at htl
    rcases htl with ⟨hm₁, hm₂, hm₃, hm₄, hm₅, hm₆, hm₇⟩
    rw [hy₁, hy₂] at hm₁; rw [hc₄] at hm₂; rw [hc₂] at hm₃
    rw [hc₂, hy₁] at hm₄; rw [hc₂, hy₂] at hm₅
    have hid : (t₁.eval y + 2) * (t₂.eval y + 2) + 4 + 2 =
        (t₁.eval y * t₂.eval y + 2) + (2 * (t₁.eval y + 2) + 2 * (t₂.eval y + 2)) := by ring
    simp only [QFArithTerm.eval_mul]; omega

private lemma compileTermSkolem_complete {c₂ : ℕ} {t : QFArithTerm} (ht : t.BoundedVars c₂)
    (x : ℕ → ℕ) : ∀ e ∈ compileTermSkolem c₂ t, e.Eval (skolemWitness c₂ x) := by
  induction t with
  | var i => simp [compileTermSkolem, skolemWitness_var x (ht : i < c₂), termSlotVal]
  | zero => simp [compileTermSkolem, termSlotVal]
  | one => simp [compileTermSkolem, termSlotVal]
  | add t₁ t₂ ih₁ ih₂ =>
    intro e he; simp only [compileTermSkolem, List.mem_append] at he
    rcases he with (h₁ | h₂) | htl
    · exact ih₁ ht.1 e h₁
    · exact ih₂ ht.2 e h₂
    · simp only [addTermSkolemEqs, List.mem_cons, List.not_mem_nil, or_false] at htl
      rcases htl with rfl | rfl
      · simp only [SkolemEq.eval_add, skolemWitness_termSlot, Fin.val_one, Fin.val_zero,
          termSlotVal]
        omega
      · simp [termSlotVal]
  | mul t₁ t₂ ih₁ ih₂ =>
    intro e he; simp only [compileTermSkolem, List.mem_append] at he
    rcases he with (h₁ | h₂) | htl
    · exact ih₁ ht.1 e h₁
    · exact ih₂ ht.2 e h₂
    · simp only [mulTermSkolemEqs, List.mem_cons, List.not_mem_nil, or_false] at htl
      have h3 : (3 : Fin 7).1 = 3 := rfl
      have h6 : (6 : Fin 7).1 = 6 := rfl
      rcases htl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (simp [termSlotVal]; done) |
          (simp only [SkolemEq.eval_add, skolemWitness_termSlot, Fin.val_zero, h3, h6,
            termSlotVal, QFArithTerm.eval_mul]; ring)

/-- **Equivalence between Skolem-form systems and restricted Diophantine systems over
`{m : ℕ // 1 < m}`**: `toSkolemSystem S` is solvable over `{m : ℕ // 1 < m}` if and only if
`S` is solvable over `{m : ℕ // 1 < m}`. -/
theorem isSystemGtOneSolvable_toSkolemSystem_iff (S : List (QFArithTerm × QFArithTerm)) :
    SkolemEq.IsSystemGtOneSolvable (toSkolemSystem S) ↔ IsRestrictedSystemSolvable 1 S := by
  constructor
  · rintro ⟨y, hy⟩
    set c₂ := systemVarBound S
    simp only [toSkolemSystem, List.mem_cons, List.mem_flatMap, forall_eq_or_imp] at hy
    obtain ⟨hadd, hmul, hrest⟩ := hy
    simp only [SkolemEq.eval_add, SkolemEq.eval_mul] at hadd hmul
    have hy_gt : 1 < (y c₂).1 := (y c₂).2
    have hy_c₂ : (y c₂).1 = 2 := by nlinarith
    have hy_c₄ : (y (c₂ + 1)).1 = 4 := by rw [hadd, hy_c₂]
    refine ⟨y, fun eq heq ↦ ?_⟩
    have heq_eval : ∀ e ∈ compileEqSkolem c₂ eq, e.Eval (fun i ↦ (y i).1) :=
      fun e he ↦ hrest e ⟨eq, heq, he⟩
    have hv₁ := compileTermSkolem_sound c₂ eq.1 hy_c₂ hy_c₄ fun e he ↦
      heq_eval e (List.mem_append_left _ (List.mem_append_left _ he))
    have hv₂ := compileTermSkolem_sound c₂ eq.2 hy_c₂ hy_c₄ fun e he ↦
      heq_eval e (List.mem_append_left _ (List.mem_append_right _ he))
    have hs₁ := heq_eval (.succ (eqSlot c₂ eq) (termSlot c₂ eq.1 0))
      (List.mem_append_right _ (by simp))
    have hs₂ := heq_eval (.succ (eqSlot c₂ eq) (termSlot c₂ eq.2 0))
      (List.mem_append_right _ (by simp))
    simp only [SkolemEq.eval_succ] at hs₁ hs₂; omega
  · rintro ⟨x, hx⟩
    let x₀ : ℕ → ℕ := fun i ↦ (x i).1
    refine ⟨fun w ↦
      ⟨skolemWitness (systemVarBound S) x₀ w, gt_one_skolemWitness (fun i _ ↦ (x i).2) w⟩, ?_⟩
    simp only [toSkolemSystem, List.mem_cons, List.mem_flatMap, forall_eq_or_imp,
      SkolemEq.eval_add, SkolemEq.eval_mul, skolemWitness_c₂, skolemWitness_c₄]
    refine ⟨trivial, trivial, fun e ⟨eq, heq, he⟩ ↦ ?_⟩
    obtain ⟨hb₁, hb₂⟩ := boundedVars_of_mem_system heq
    rcases List.mem_append.mp he with h₁₂ | htl
    · rcases List.mem_append.mp h₁₂ with h₁ | h₂
      · exact compileTermSkolem_complete hb₁ x₀ e h₁
      · exact compileTermSkolem_complete hb₂ x₀ e h₂
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htl
      have heq_x : eq.1.eval x₀ = eq.2.eval x₀ := hx eq heq
      rcases htl with rfl | rfl
      · simp [termSlotVal]
      · simp [termSlotVal, heq_x]

namespace SkolemEq

/-- **Undecidability of Skolem-form Diophantine solvability over `{m : ℕ // 1 < m}`**:
`SkolemEq.IsSystemGtOneSolvable` is not a computable predicate. -/
theorem not_computablePred_isSystemGtOneSolvable :
    ¬ ComputablePred IsSystemGtOneSolvable := by
  intro hcomp
  exact not_computablePred_isRestrictedSystemSolvable 1
    (ComputablePred.computable_of_manyOneReducible
      ⟨toSkolemSystem, computable_toSkolemSystem, fun S ↦
        (isSystemGtOneSolvable_toSkolemSystem_iff S).symm⟩ hcomp)

/-- Non-vacuity witness: there exists a finite Skolem-form system solvable over
`{m : ℕ // 1 < m}`. -/
theorem exists_isSystemGtOneSolvable : ∃ S : List SkolemEq, IsSystemGtOneSolvable S :=
  ⟨[.add 1 0 0, .mul 1 0 0],
    ⟨fun i ↦ if i = 0 then ⟨2, by omega⟩ else ⟨4, by omega⟩, by simp⟩⟩

/-- Non-tautology witness: there exists a finite Skolem-form system with no solution over
`{m : ℕ // 1 < m}`. -/
theorem exists_not_isSystemGtOneSolvable : ∃ S : List SkolemEq, ¬ IsSystemGtOneSolvable S :=
  ⟨[.succ 0 0], by rintro ⟨x, hx⟩; have h := hx (.succ 0 0) (by simp); simp at h⟩

end SkolemEq

end Papers.arxiv_2601_00835

end
