module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Constrained Nonnegative
   Gram Feasibility is $\exists\mathbb{R}$-Complete", arXiv:2603.19976,
   https://arxiv.org/abs/2603.19976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations, Carriers, Encodings, and Complexity Classes for Nonnegative Gram Feasibility

Canonical definitions, semantics, prefix-free binary numeric bit-string encodings, decision
languages, and non-vacuity witnesses for *Constrained Nonnegative Gram Feasibility is
$\exists\mathbb{R}$-Complete* (`arXiv:2603.19976`):

1. **Existential theory of the reals ($\exists\mathbb{R}$)**: multivariate integer polynomial
   systems (`ETRInstance`, `etrLanguage`), canonical bridge to `MvPolynomial (Fin m) ℤ`
   (`PolyExpr.toMvPolynomial`, `exists_polyExpr_toMvPolynomial`), and the complexity classes
   `InER`, `IsERHard`, and `IsERComplete` built on `Computability.PolyTimeManyOneReducible`.
2. **Arithmetic normal form ($\textsc{ETR-AMI}$)**: nonnegative real variables with constraints
   `x_i = 1`, `x_i = x_j + x_k`, and `x_i = x_j * x_k` (`ETRAMIConstraint`, `ETRAMIInstance`,
   `etramiLanguage`).
3. **Constrained nonnegative Gram feasibility**: nonnegative matrices (`IsNonnegMatrix`), Gram
   products `W = H * Hᵀ` (`gramMatrix`), specified entry constraints (`SpecifiedGramEntry`),
   affine side constraints (`AffineGramConstraint`), feasibility in fixed rank `r` or general rank
   (`ConstrainedGramInstance`, `constrainedGramFeasLanguage`,
   `constrainedGramFeasAnyRankLanguage`), and open-problem carriers
   (`UnconstrainedSymNMFInstance`,
   `ApproxSymNMFInstance`).
4. **Compact binary numeric encodings and concrete witnesses**: injective bit-string encodings
   (`encodeUnaryNat`, `encodeBinaryNatToken`, `encodeSignedInt`, `encodeETR`, `encodeETRAMI`,
   `encodeRatTokens`, `encodeConstrainedGram`, `encodeRankedConstrainedGram`) with logarithmic
   `O(log(|n| + 1))` numeric bit-lengths (`length_encodeSignedInt_le`, `length_encodeRatTokens_le`)
   and injectivity theorems (`encodeETR_injective`, `encodeETRAMI_injective`,
   `encodeConstrainedGram_injective`, `encodeRankedConstrainedGram_injective`), together with
   positive/negative witnesses (`satETRWitness`, `unsatETRWitness`, `satETRAMIWitness`,
   `unsatETRAMIWitness`, `feasibleGram2Witness`, `infeasibleGram2Witness`).

## Main declarations

- `PolyMonomial`, `PolyExpr`, `PolyExpr.eval`, `PolyExpr.toMvPolynomial`,
  `exists_polyExpr_toMvPolynomial`, `ETRInstance`, `etrLanguage`, `InER`, `IsERHard`,
  `IsERComplete`.
- `ETRAMIConstraint`, `ETRAMIInstance`, `etramiLanguage`.
- `IsNonnegMatrix`, `gramMatrix`, `SpecifiedGramEntry`, `AffineGramTerm`,
  `AffineGramConstraint`, `ConstrainedGramInstance`, `constrainedGramFeasLanguage`,
  `RankedConstrainedGramInstance`, `constrainedGramFeasAnyRankLanguage`.
- `UnconstrainedSymNMFInstance`, `ApproxSymNMFInstance`.
- `encodeUnaryNat`, `encodeBinaryNatToken`, `encodeSignedInt`, `encodeETR`,
  `encodeETR_injective`, `encodeETRAMI`, `encodeETRAMI_injective`, `encodeRatTokens`,
  `encodeConstrainedGram`, `encodeConstrainedGram_injective`, `encodeRankedConstrainedGram`,
  `encodeRankedConstrainedGram_injective`, `satETRWitness`, `unsatETRWitness`,
  `satETRAMIWitness`, `unsatETRAMIWitness`, `feasibleGram2Witness`, `infeasibleGram2Witness`.

## Source correspondence

- `02_background.tex`.
- `06_open_problems.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

open Computability

/-- Prefix-free unary encoding of `k : ℕ` as `k` `true` bits followed by `false` (`1^k 0`). -/
def encodeUnaryNat (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

lemma encodeUnaryNat_def (k : ℕ) :
    encodeUnaryNat k = List.replicate k true ++ [false] := rfl

@[simp, grind =] lemma length_encodeUnaryNat (k : ℕ) :
    (encodeUnaryNat k).length = k + 1 := by
  simp [encodeUnaryNat]

/-- Prefix-freeness of `encodeUnaryNat`. -/
theorem encodeUnaryNat_append_inj {a₁ a₂ : ℕ} {r₁ r₂ : List Bool}
    (h : encodeUnaryNat a₁ ++ r₁ = encodeUnaryNat a₂ ++ r₂) : a₁ = a₂ ∧ r₁ = r₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero => simpa [encodeUnaryNat] using h
    | succ _ => simp [encodeUnaryNat, List.replicate_succ] at h
  | succ a₁ ih =>
    cases a₂ with
    | zero => simp [encodeUnaryNat, List.replicate_succ] at h
    | succ a₂ =>
      simp only [encodeUnaryNat, List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, hr⟩ := ih h
      exact ⟨rfl, hr⟩

/-- Prefix-free 2-bit-delimited LSB-first binary token encoding of `k : ℕ` built on
`Computability.encodeBinaryNat`: each bit `b` is encoded as `[true, b]`, terminated by
`[false, false]`, with bit-length `2 * (encodeBinaryNat k).length + 2 ≤ 2 * Nat.log 2 k + 4`. -/
def encodeBinaryNatToken (k : ℕ) : List Bool :=
  (encodeBinaryNat k).flatMap (fun b ↦ [true, b]) ++ [false, false]

lemma encodeBinaryNatToken_def (k : ℕ) :
    encodeBinaryNatToken k =
      (encodeBinaryNat k).flatMap (fun b ↦ [true, b]) ++ [false, false] := rfl

@[simp, grind =] lemma length_encodeBinaryNatToken (k : ℕ) :
    (encodeBinaryNatToken k).length = 2 * (encodeBinaryNat k).length + 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp [ih]; omega
  rw [encodeBinaryNatToken_def, List.length_append, hfm]
  rfl

/-- Logarithmic bit-length bound for `encodeBinaryNatToken k`. -/
theorem length_encodeBinaryNatToken_le (k : ℕ) :
    (encodeBinaryNatToken k).length ≤ 2 * Nat.log 2 k + 4 := by
  have h := length_encodeBinaryNat_le k
  rw [length_encodeBinaryNatToken]
  omega

/-- Prefix-freeness of `encodeBinaryNatToken`. -/
theorem encodeBinaryNatToken_append_inj {k₁ k₂ : ℕ} {r₁ r₂ : List Bool}
    (h : encodeBinaryNatToken k₁ ++ r₁ = encodeBinaryNatToken k₂ ++ r₂) :
    k₁ = k₂ ∧ r₁ = r₂ := by
  have htok : ∀ {bs₁ bs₂ : List Bool},
      bs₁.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ r₁ =
        bs₂.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ r₂ →
      bs₁ = bs₂ ∧ r₁ = r₂ := by
    intro bs₁
    induction bs₁ with
    | nil =>
      intro bs₂ h'
      cases bs₂ with
      | nil => simpa using h'
      | cons _ _ => simp at h'
    | cons b₁ bs₁ ih =>
      intro bs₂ h'
      cases bs₂ with
      | nil => simp at h'
      | cons b₂ bs₂ =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
          true_and] at h'
        obtain ⟨rfl, ht⟩ := h'
        obtain ⟨hbs, hr⟩ := ih ht
        exact ⟨congrArg (b₁ :: ·) hbs, hr⟩
  rw [encodeBinaryNatToken_def, encodeBinaryNatToken_def] at h
  simp only [List.append_assoc] at htok h
  obtain ⟨hbs, hr⟩ := htok h
  exact ⟨encodeBinaryNat_injective hbs, hr⟩

private lemma flatMap_append_inj_of_length {α : Type*} {enc : α → List Bool}
    (hinj : ∀ {x₁ x₂ : α} {s₁ s₂ : List Bool}, enc x₁ ++ s₁ = enc x₂ ++ s₂ → x₁ = x₂ ∧ s₁ = s₂)
    {l₁ l₂ : List α} (hlen : l₁.length = l₂.length) {r₁ r₂ : List Bool}
    (h : l₁.flatMap enc ++ r₁ = l₂.flatMap enc ++ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact ⟨rfl, by simpa using h⟩
    | cons _ _ => simp at hlen
  | cons x₁ xs₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons x₂ xs₂ =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, hrest⟩ := hinj h
      obtain ⟨rfl, hr⟩ := ih (Nat.succ.inj hlen) hrest
      exact ⟨rfl, hr⟩

private lemma flatMap_inj_of_pos {α : Type*} {enc : α → List Bool}
    (hpos : ∀ x : α, 0 < (enc x).length)
    (hinj : ∀ {x₁ x₂ : α} {s₁ s₂ : List Bool}, enc x₁ ++ s₁ = enc x₂ ++ s₂ → x₁ = x₂ ∧ s₁ = s₂)
    {l₁ l₂ : List α} (h : l₁.flatMap enc = l₂.flatMap enc) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons x₂ xs₂ =>
      have hlen := congrArg List.length h
      have := hpos x₂
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append] at hlen
      omega
  | cons x₁ xs₁ ih =>
    cases l₂ with
    | nil =>
      have hlen := congrArg List.length h
      have := hpos x₁
      simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil] at hlen
      omega
    | cons x₂ xs₂ =>
      simp only [List.flatMap_cons] at h
      obtain ⟨rfl, hrest⟩ := hinj h
      exact congrArg (x₁ :: ·) (ih hrest)

/-! ### Section 1: Existential Theory of the Reals ($\exists\mathbb{R}$) -/

/-- A monomial term `coeff * ∏_{v ∈ vars} X_v` over `m` real variables with integer coefficient. -/
structure PolyMonomial (m : ℕ) where
  /-- Integer coefficient of the monomial. -/
  coeff : ℤ
  /-- List of variable indices appearing in the monomial product (with multiplicity). -/
  vars : List (Fin m)
  deriving DecidableEq

/-- Extensionality for `PolyMonomial`. -/
@[ext] theorem PolyMonomial.ext {m : ℕ} {t₁ t₂ : PolyMonomial m}
    (hc : t₁.coeff = t₂.coeff) (hv : t₁.vars = t₂.vars) : t₁ = t₂ := by
  cases t₁; cases t₂; simp only at hc hv; subst hc; subst hv; rfl

namespace PolyMonomial

/-- Real evaluation of a monomial term at `x : Fin m → ℝ`. -/
def eval {m : ℕ} (x : Fin m → ℝ) (t : PolyMonomial m) : ℝ :=
  (t.coeff : ℝ) * (t.vars.map x).prod

lemma eval_def {m : ℕ} (x : Fin m → ℝ) (t : PolyMonomial m) :
    t.eval x = (t.coeff : ℝ) * (t.vars.map x).prod := rfl

/-- Canonical multivariate integer polynomial in `MvPolynomial (Fin m) ℤ` represented by `t`. -/
noncomputable def toMvPolynomial {m : ℕ} (t : PolyMonomial m) : MvPolynomial (Fin m) ℤ :=
  MvPolynomial.C t.coeff * (t.vars.map MvPolynomial.X).prod

/-- Evaluating `t.toMvPolynomial` at `x : Fin m → ℝ` agrees with `t.eval x`. -/
@[simp, grind =] theorem eval_toMvPolynomial {m : ℕ} (x : Fin m → ℝ) (t : PolyMonomial m) :
    MvPolynomial.aeval x t.toMvPolynomial = t.eval x := by
  rw [toMvPolynomial, map_mul, MvPolynomial.aeval_C, eq_intCast, eval]
  congr 1
  induction t.vars with
  | nil => simp
  | cons v vs ih => simp [ih]

end PolyMonomial

/-- A syntactic multivariate integer polynomial represented as a sum of `PolyMonomial m` terms. -/
abbrev PolyExpr (m : ℕ) : Type := List (PolyMonomial m)

namespace PolyExpr

/-- Real evaluation of a polynomial expression `p : PolyExpr m` at `x : Fin m → ℝ`. -/
def eval {m : ℕ} (x : Fin m → ℝ) (p : PolyExpr m) : ℝ :=
  (p.map (PolyMonomial.eval x)).sum

lemma eval_def {m : ℕ} (x : Fin m → ℝ) (p : PolyExpr m) :
    eval x p = (p.map (PolyMonomial.eval x)).sum := rfl

@[simp, grind =] lemma eval_nil {m : ℕ} (x : Fin m → ℝ) : eval x ([] : PolyExpr m) = 0 := rfl

@[simp, grind =] lemma eval_cons {m : ℕ} (x : Fin m → ℝ) (t : PolyMonomial m) (p : PolyExpr m) :
    eval x (t :: p) = t.eval x + eval x p := rfl

@[simp, grind =] lemma eval_append {m : ℕ} (x : Fin m → ℝ) (p q : PolyExpr m) :
    eval x (p ++ q) = eval x p + eval x q := by
  simp [eval, List.map_append, List.sum_append]

/-- Canonical element of `MvPolynomial (Fin m) ℤ` represented by `p : PolyExpr m`. -/
noncomputable def toMvPolynomial {m : ℕ} (p : PolyExpr m) : MvPolynomial (Fin m) ℤ :=
  (p.map PolyMonomial.toMvPolynomial).sum

/-- Evaluating `toMvPolynomial p` at `x : Fin m → ℝ` agrees with `PolyExpr.eval x p`. -/
@[simp, grind =] theorem eval_toMvPolynomial {m : ℕ} (x : Fin m → ℝ) (p : PolyExpr m) :
    MvPolynomial.aeval x (toMvPolynomial p) = eval x p := by
  induction p with
  | nil => simp [toMvPolynomial]
  | cons t p ih =>
    rw [toMvPolynomial, List.map_cons, List.sum_cons, map_add, PolyMonomial.eval_toMvPolynomial,
      ← toMvPolynomial, ih, eval_cons]

/-- Every multivariate polynomial `P : MvPolynomial (Fin m) ℤ` is represented by some
`p : PolyExpr m`. -/
theorem exists_toMvPolynomial {m : ℕ} (P : MvPolynomial (Fin m) ℤ) :
    ∃ p : PolyExpr m, toMvPolynomial p = P := by
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rcases h₁ with ⟨p₁, rfl⟩
    rcases h₂ with ⟨p₂, rfl⟩
    refine ⟨p₁ ++ p₂, ?_⟩
    simp [toMvPolynomial, List.map_append, List.sum_append]
  | monomial d c =>
    have hmon : ∃ vs : List (Fin m),
        (vs.map MvPolynomial.X).prod = MvPolynomial.monomial d (1 : ℤ) := by
      induction d using Finsupp.induction with
      | zero => exact ⟨[], by simp⟩
      | single_add v k d _ _ ih =>
        rcases ih with ⟨vs, hvs⟩
        refine ⟨List.replicate k v ++ vs, ?_⟩
        rw [List.map_append, List.prod_append, hvs, List.map_replicate, List.prod_replicate,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
    rcases hmon with ⟨vs, hvs⟩
    refine ⟨[⟨c, vs⟩], ?_⟩
    simp only [toMvPolynomial, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      PolyMonomial.toMvPolynomial, hvs, MvPolynomial.C_mul_monomial, mul_one]

end PolyExpr

/-- An instance of the existential theory of the reals ($\exists\mathbb{R}$): a system of
integer-coefficient multivariate polynomial equations `p_i(x) = 0` and weak inequalities
`q_j(x) ≥ 0` over `numVars` real variables. -/
structure ETRInstance where
  /-- Number of existentially quantified real variables. -/
  numVars : ℕ
  /-- Polynomials constrained to vanish (`p(x) = 0`). -/
  eqPolys : List (PolyExpr numVars)
  /-- Polynomials constrained to be nonnegative (`q(x) ≥ 0`). -/
  gePolys : List (PolyExpr numVars)
  deriving DecidableEq

/-- Extensionality for `ETRInstance`. -/
@[ext] theorem ETRInstance.ext {E₁ E₂ : ETRInstance}
    (hn : E₁.numVars = E₂.numVars) (he : HEq E₁.eqPolys E₂.eqPolys)
    (hg : HEq E₁.gePolys E₂.gePolys) : E₁ = E₂ := by
  cases E₁; cases E₂; simp only at hn he hg; subst hn; cases he; cases hg; rfl

namespace ETRInstance

/-- Real satisfiability of an `ETRInstance`. -/
def IsSatisfiable (E : ETRInstance) : Prop :=
  ∃ x : Fin E.numVars → ℝ,
    (∀ p ∈ E.eqPolys, PolyExpr.eval x p = 0) ∧
    (∀ q ∈ E.gePolys, 0 ≤ PolyExpr.eval x q)

lemma isSatisfiable_def (E : ETRInstance) :
    E.IsSatisfiable =
      (∃ x : Fin E.numVars → ℝ,
        (∀ p ∈ E.eqPolys, PolyExpr.eval x p = 0) ∧
        (∀ q ∈ E.gePolys, 0 ≤ PolyExpr.eval x q)) := rfl

@[simp, grind =] lemma isSatisfiable_iff {E : ETRInstance} :
    E.IsSatisfiable ↔
      ∃ x : Fin E.numVars → ℝ,
        (∀ p ∈ E.eqPolys, PolyExpr.eval x p = 0) ∧
        (∀ q ∈ E.gePolys, 0 ≤ PolyExpr.eval x q) := Iff.rfl

end ETRInstance

/-- The canonical $\exists\mathbb{R}$-complete decision language of satisfiable integer
polynomial systems. -/
def etrLanguage : Set ETRInstance := {E | E.IsSatisfiable}

lemma etrLanguage_def : etrLanguage = {E : ETRInstance | E.IsSatisfiable} := rfl

@[simp, grind =] lemma mem_etrLanguage_iff {E : ETRInstance} :
    E ∈ etrLanguage ↔ E.IsSatisfiable := Iff.rfl

/-- Prefix-free compact binary token encoding of an integer `c : ℤ`:
unary sign bit (`1` if `c < 0` else `0`) followed by `encodeBinaryNatToken c.natAbs`
of length `O(log(|c| + 1))`. -/
def encodeSignedInt (c : ℤ) : List Bool :=
  encodeUnaryNat (if c < 0 then 1 else 0) ++ encodeBinaryNatToken c.natAbs

/-- Logarithmic bit-length bound for `encodeSignedInt c`. -/
theorem length_encodeSignedInt_le (c : ℤ) :
    (encodeSignedInt c).length ≤ 2 * Nat.log 2 c.natAbs + 6 := by
  have h := length_encodeBinaryNatToken_le c.natAbs
  dsimp only [encodeSignedInt]
  rw [List.length_append, length_encodeUnaryNat]
  split_ifs <;> omega

theorem encodeSignedInt_append_inj {c₁ c₂ : ℤ} {r₁ r₂ : List Bool}
    (h : encodeSignedInt c₁ ++ r₁ = encodeSignedInt c₂ ++ r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  dsimp only [encodeSignedInt] at h
  simp only [List.append_assoc] at h
  obtain ⟨hs, h1⟩ := encodeUnaryNat_append_inj h
  obtain ⟨hm, hr⟩ := encodeBinaryNatToken_append_inj h1
  refine ⟨?_, hr⟩
  by_cases hc₁ : c₁ < 0 <;> by_cases hc₂ : c₂ < 0
  · have h1' := Int.ofNat_natAbs_of_nonpos (le_of_lt hc₁)
    have h2' := Int.ofNat_natAbs_of_nonpos (le_of_lt hc₂)
    omega
  · simp [hc₁, hc₂] at hs
  · simp [hc₁, hc₂] at hs
  · have h1' := Int.natAbs_of_nonneg (not_lt.mp hc₁)
    have h2' := Int.natAbs_of_nonneg (not_lt.mp hc₂)
    omega

/-- `encodeSignedInt` is injective on `ℤ`. -/
theorem encodeSignedInt_injective : Function.Injective encodeSignedInt := fun _ _ h ↦
  (encodeSignedInt_append_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Prefix-free token encoding of a monomial `t : PolyMonomial m` with binary integer
coefficient. -/
def encodePolyMonomial {m : ℕ} (t : PolyMonomial m) : List Bool :=
  encodeSignedInt t.coeff ++ encodeUnaryNat t.vars.length ++
    t.vars.flatMap fun v ↦ encodeUnaryNat v.val

/-- Prefix-free token encoding of a polynomial expression `p : PolyExpr m`. -/
def encodePolyExpr {m : ℕ} (p : PolyExpr m) : List Bool :=
  encodeUnaryNat p.length ++ p.flatMap encodePolyMonomial

/-- Canonical prefix-free bit-string encoding of `E : ETRInstance` with binary integer
polynomial coefficients. -/
def encodeETR (E : ETRInstance) : List Bool :=
  encodeUnaryNat E.numVars ++
    encodeUnaryNat E.eqPolys.length ++ E.eqPolys.flatMap encodePolyExpr ++
    encodeUnaryNat E.gePolys.length ++ E.gePolys.flatMap encodePolyExpr

private lemma encodePolyMonomial_append_inj {m : ℕ} {t₁ t₂ : PolyMonomial m} {r₁ r₂ : List Bool}
    (h : encodePolyMonomial t₁ ++ r₁ = encodePolyMonomial t₂ ++ r₂) : t₁ = t₂ ∧ r₁ = r₂ := by
  dsimp only [encodePolyMonomial] at h
  simp only [List.append_assoc] at h
  obtain ⟨hc, h1⟩ := encodeSignedInt_append_inj h
  obtain ⟨hlen, h2⟩ := encodeUnaryNat_append_inj h1
  have hvInj : ∀ {v₁ v₂ : Fin m} {s₁ s₂ : List Bool},
      encodeUnaryNat v₁.val ++ s₁ = encodeUnaryNat v₂.val ++ s₂ → v₁ = v₂ ∧ s₁ = s₂ := by
    intro v₁ v₂ s₁ s₂ hv
    obtain ⟨hval, hs⟩ := encodeUnaryNat_append_inj hv
    exact ⟨Fin.ext hval, hs⟩
  obtain ⟨hvs, hr⟩ := flatMap_append_inj_of_length hvInj hlen h2
  exact ⟨PolyMonomial.ext hc hvs, hr⟩

private lemma encodePolyExpr_append_inj {m : ℕ} {p₁ p₂ : PolyExpr m} {r₁ r₂ : List Bool}
    (h : encodePolyExpr p₁ ++ r₁ = encodePolyExpr p₂ ++ r₂) : p₁ = p₂ ∧ r₁ = r₂ := by
  dsimp only [encodePolyExpr] at h
  simp only [List.append_assoc] at h
  obtain ⟨hlen, h1⟩ := encodeUnaryNat_append_inj h
  exact flatMap_append_inj_of_length encodePolyMonomial_append_inj hlen h1

/-- `encodeETR` is injective on `ETRInstance`. -/
theorem encodeETR_injective : Function.Injective encodeETR := by
  intro ⟨m₁, eq₁, ge₁⟩ ⟨m₂, eq₂, ge₂⟩ h
  dsimp only [encodeETR] at h
  simp only [List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encodeUnaryNat_append_inj h
  obtain ⟨heqLen, h2⟩ := encodeUnaryNat_append_inj h1
  obtain ⟨rfl, h3⟩ := flatMap_append_inj_of_length encodePolyExpr_append_inj heqLen h2
  obtain ⟨hgeLen, h4⟩ := encodeUnaryNat_append_inj h3
  have h4' : ge₁.flatMap encodePolyExpr ++ [] = ge₂.flatMap encodePolyExpr ++ [] := by
    simpa using h4
  obtain ⟨rfl, _⟩ := flatMap_append_inj_of_length encodePolyExpr_append_inj hgeLen h4'
  rfl

/-- The complexity class $\exists\mathbb{R}$ (`InER`): decision problems polynomial-time
many-one reducible to `etrLanguage`. -/
def InER {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  PolyTimeManyOneReducible ea encodeETR L etrLanguage

lemma inER_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    InER ea L = PolyTimeManyOneReducible ea encodeETR L etrLanguage := rfl

@[simp, grind =] lemma inER_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InER ea L ↔ PolyTimeManyOneReducible ea encodeETR L etrLanguage := Iff.rfl

/-- Downward closure of `InER` under polynomial-time many-one reductions. -/
theorem InER.of_manyOneReducible {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} (hRed : PolyTimeManyOneReducible ea eb L₁ L₂)
    (hER : InER eb L₂) : InER ea L₁ :=
  hRed.trans hER

/-- $\exists\mathbb{R}$-hardness (`IsERHard`): every problem in $\exists\mathbb{R}$ reduces in
polynomial time to `L`. -/
def IsERHard {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ {β βΓ : Type} (eb : β → List βΓ) (L' : Set β),
    InER eb L' → PolyTimeManyOneReducible eb ea L' L

lemma isERHard_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsERHard ea L =
      (∀ {β βΓ : Type} (eb : β → List βΓ) (L' : Set β),
        InER eb L' → PolyTimeManyOneReducible eb ea L' L) := rfl

/-- Any problem to which `etrLanguage` reduces in polynomial time is $\exists\mathbb{R}$-hard. -/
theorem IsERHard.of_etr_reducible {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (hRed : PolyTimeManyOneReducible encodeETR ea etrLanguage L) : IsERHard ea L :=
  fun _ _ hL' ↦ hL'.trans hRed

/-- Upward transfer of $\exists\mathbb{R}$-hardness along a polynomial-time many-one reduction. -/
theorem IsERHard.of_manyOneReducible {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} (hHard : IsERHard ea L₁)
    (hRed : PolyTimeManyOneReducible ea eb L₁ L₂) : IsERHard eb L₂ :=
  fun eb' L' hL' ↦ (hHard eb' L' hL').trans hRed

/-- $\exists\mathbb{R}$-completeness (`IsERComplete`): membership in $\exists\mathbb{R}$ together
with $\exists\mathbb{R}$-hardness. -/
def IsERComplete {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  InER ea L ∧ IsERHard ea L

lemma isERComplete_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsERComplete ea L = (InER ea L ∧ IsERHard ea L) := rfl

@[simp, grind =] lemma isERComplete_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsERComplete ea L ↔ InER ea L ∧ IsERHard ea L := Iff.rfl

/-! ### Section 2: Arithmetic Normal Form ($\textsc{ETR-AMI}$) -/

/-- An arithmetic normal-form constraint over `n` nonnegative real variables:
`x_i = 1`, `x_i = x_j + x_k`, or `x_i = x_j * x_k`. -/
inductive ETRAMIConstraint (n : ℕ) where
  /-- Constant unit constraint `x_i = 1`. -/
  | one (i : Fin n)
  /-- Addition constraint `x_i = x_j + x_k`. -/
  | add (i j k : Fin n)
  /-- Multiplication constraint `x_i = x_j * x_k`. -/
  | mul (i j k : Fin n)
  deriving DecidableEq

namespace ETRAMIConstraint

/-- Satisfaction of an $\textsc{ETR-AMI}$ constraint under assignment `x : Fin n → ℝ`. -/
def Satisfies {n : ℕ} (c : ETRAMIConstraint n) (x : Fin n → ℝ) : Prop :=
  match c with
  | .one i => x i = 1
  | .add i j k => x i = x j + x k
  | .mul i j k => x i = x j * x k

lemma satisfies_def {n : ℕ} (c : ETRAMIConstraint n) (x : Fin n → ℝ) :
    c.Satisfies x =
      match c with
      | .one i => x i = 1
      | .add i j k => x i = x j + x k
      | .mul i j k => x i = x j * x k := rfl

@[simp, grind =] lemma satisfies_one {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    (ETRAMIConstraint.one i).Satisfies x ↔ x i = 1 := Iff.rfl

@[simp, grind =] lemma satisfies_add {n : ℕ} (i j k : Fin n) (x : Fin n → ℝ) :
    (ETRAMIConstraint.add i j k).Satisfies x ↔ x i = x j + x k := Iff.rfl

@[simp, grind =] lemma satisfies_mul {n : ℕ} (i j k : Fin n) (x : Fin n → ℝ) :
    (ETRAMIConstraint.mul i j k).Satisfies x ↔ x i = x j * x k := Iff.rfl

/-- Decidability of `ETRAMIConstraint.Satisfies`. -/
noncomputable instance instDecidableSatisfies {n : ℕ} (c : ETRAMIConstraint n) (x : Fin n → ℝ) :
    Decidable (c.Satisfies x) := by
  classical
  cases c <;> simp only [satisfies_one, satisfies_add, satisfies_mul] <;> infer_instance

end ETRAMIConstraint

/-- An instance of $\textsc{ETR-AMI}$: `numVars` nonnegative real variables
and a finite list of `ETRAMIConstraint numVars` constraints. -/
structure ETRAMIInstance where
  /-- Number of nonnegative real variables. -/
  numVars : ℕ
  /-- Finite list of arithmetic normal-form constraints. -/
  constraints : List (ETRAMIConstraint numVars)
  deriving DecidableEq

/-- Extensionality for `ETRAMIInstance`. -/
@[ext] theorem ETRAMIInstance.ext {I₁ I₂ : ETRAMIInstance}
    (hn : I₁.numVars = I₂.numVars) (hc : HEq I₁.constraints I₂.constraints) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hc; subst hn; cases hc; rfl

namespace ETRAMIInstance

/-- Nonnegative real satisfiability of an `ETRAMIInstance`. -/
def IsSatisfiable (I : ETRAMIInstance) : Prop :=
  ∃ x : Fin I.numVars → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ c ∈ I.constraints, c.Satisfies x

lemma isSatisfiable_def (I : ETRAMIInstance) :
    I.IsSatisfiable =
      (∃ x : Fin I.numVars → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ c ∈ I.constraints, c.Satisfies x) := rfl

@[simp, grind =] lemma isSatisfiable_iff {I : ETRAMIInstance} :
    I.IsSatisfiable ↔
      ∃ x : Fin I.numVars → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ c ∈ I.constraints, c.Satisfies x := Iff.rfl

end ETRAMIInstance

/-- The $\textsc{ETR-AMI}$ decision language. -/
def etramiLanguage : Set ETRAMIInstance := {I | I.IsSatisfiable}

lemma etramiLanguage_def : etramiLanguage = {I : ETRAMIInstance | I.IsSatisfiable} := rfl

@[simp, grind =] lemma mem_etramiLanguage_iff {I : ETRAMIInstance} :
    I ∈ etramiLanguage ↔ I.IsSatisfiable := Iff.rfl

/-- Fixed-width 4-token unary encoding of an `ETRAMIConstraint n`:
`[0, i, 0, 0]` for `one i`, `[1, i, j, k]` for `add i j k`, `[2, i, j, k]` for `mul i j k`. -/
def encodeETRAMIConstraint {n : ℕ} (c : ETRAMIConstraint n) : List Bool :=
  match c with
  | .one i => encodeUnaryNat 0 ++ encodeUnaryNat i.val ++ encodeUnaryNat 0 ++ encodeUnaryNat 0
  | .add i j k =>
      encodeUnaryNat 1 ++ encodeUnaryNat i.val ++ encodeUnaryNat j.val ++ encodeUnaryNat k.val
  | .mul i j k =>
      encodeUnaryNat 2 ++ encodeUnaryNat i.val ++ encodeUnaryNat j.val ++ encodeUnaryNat k.val

lemma encodeETRAMIConstraint_def {n : ℕ} (c : ETRAMIConstraint n) :
    encodeETRAMIConstraint c =
      match c with
      | .one i => encodeUnaryNat 0 ++ encodeUnaryNat i.val ++ encodeUnaryNat 0 ++ encodeUnaryNat 0
      | .add i j k =>
          encodeUnaryNat 1 ++ encodeUnaryNat i.val ++ encodeUnaryNat j.val ++ encodeUnaryNat k.val
      | .mul i j k =>
          encodeUnaryNat 2 ++ encodeUnaryNat i.val ++
            encodeUnaryNat j.val ++ encodeUnaryNat k.val := rfl

/-- Canonical prefix-free unary bit-string encoding of `I : ETRAMIInstance`. -/
def encodeETRAMI (I : ETRAMIInstance) : List Bool :=
  encodeUnaryNat I.numVars ++ I.constraints.flatMap encodeETRAMIConstraint

lemma encodeETRAMI_def (I : ETRAMIInstance) :
    encodeETRAMI I = encodeUnaryNat I.numVars ++ I.constraints.flatMap encodeETRAMIConstraint := rfl

private lemma encodeETRAMIConstraint_append_inj {n : ℕ} {c₁ c₂ : ETRAMIConstraint n}
    {r₁ r₂ : List Bool}
    (h : encodeETRAMIConstraint c₁ ++ r₁ = encodeETRAMIConstraint c₂ ++ r₂) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  cases c₁ <;> cases c₂ <;>
    simp only [encodeETRAMIConstraint_def, List.append_assoc] at h <;>
    obtain ⟨ht, h1⟩ := encodeUnaryNat_append_inj h <;>
    (try omega) <;>
    obtain ⟨hi, h2⟩ := encodeUnaryNat_append_inj h1 <;>
    obtain ⟨hj, h3⟩ := encodeUnaryNat_append_inj h2 <;>
    obtain ⟨hk, hr⟩ := encodeUnaryNat_append_inj h3
  · exact ⟨congrArg ETRAMIConstraint.one (Fin.ext hi), hr⟩
  · exact ⟨by cases Fin.ext hi; cases Fin.ext hj; cases Fin.ext hk; rfl, hr⟩
  · exact ⟨by cases Fin.ext hi; cases Fin.ext hj; cases Fin.ext hk; rfl, hr⟩

/-- `encodeETRAMI` is injective on `ETRAMIInstance`. -/
theorem encodeETRAMI_injective : Function.Injective encodeETRAMI := by
  intro ⟨n₁, cs₁⟩ ⟨n₂, cs₂⟩ h
  simp only [encodeETRAMI_def] at h
  obtain ⟨rfl, hcs⟩ := encodeUnaryNat_append_inj h
  have hpos : ∀ c : ETRAMIConstraint n₁, 0 < (encodeETRAMIConstraint c).length := fun c ↦ by
    cases c <;> simp [encodeETRAMIConstraint_def]
  have hcs_eq := flatMap_inj_of_pos hpos encodeETRAMIConstraint_append_inj hcs
  subst hcs_eq
  rfl

/-! ### Section 3: Constrained Nonnegative Gram Feasibility -/

/-- Entrywise nonnegativity predicate for a real matrix `H : Matrix m n ℝ`. -/
def IsNonnegMatrix {m n : Type*} (H : Matrix m n ℝ) : Prop :=
  ∀ i k, 0 ≤ H i k

lemma isNonnegMatrix_def {m n : Type*} (H : Matrix m n ℝ) :
    IsNonnegMatrix H = (∀ i k, 0 ≤ H i k) := rfl

@[simp, grind =] lemma isNonnegMatrix_iff {m n : Type*} {H : Matrix m n ℝ} :
    IsNonnegMatrix H ↔ ∀ i k, 0 ≤ H i k := Iff.rfl

/-- Gram matrix `W = H * Hᵀ` of a factor matrix `H : Matrix m n ℝ`. -/
noncomputable def gramMatrix {m n : Type*} [Fintype n] (H : Matrix m n ℝ) : Matrix m m ℝ :=
  H * H.transpose

lemma gramMatrix_def {m n : Type*} [Fintype n] (H : Matrix m n ℝ) :
    gramMatrix H = H * H.transpose := rfl

@[simp, grind =] lemma gramMatrix_apply {m n : Type*} [Fintype n] (H : Matrix m n ℝ) (i j : m) :
    gramMatrix H i j = ∑ k : n, H i k * H j k := by
  simp [gramMatrix, Matrix.mul_apply]

/-- Symmetry of `gramMatrix H`. -/
theorem gramMatrix_transpose {m n : Type*} [Fintype n] (H : Matrix m n ℝ) :
    (gramMatrix H).transpose = gramMatrix H := by
  ext i j
  simp only [Matrix.transpose_apply, gramMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- A specified Gram entry constraint `(H * Hᵀ)_{row, col} = val` with rational value `val`. -/
structure SpecifiedGramEntry (n : ℕ) where
  /-- Row index of the specified Gram entry. -/
  row : Fin n
  /-- Column index of the specified Gram entry. -/
  col : Fin n
  /-- Prescribed rational value `W_{row, col}`. -/
  val : ℚ
  deriving DecidableEq

/-- Extensionality for `SpecifiedGramEntry`. -/
@[ext] theorem SpecifiedGramEntry.ext {n : ℕ} {e₁ e₂ : SpecifiedGramEntry n}
    (hr : e₁.row = e₂.row) (hc : e₁.col = e₂.col) (hv : e₁.val = e₂.val) : e₁ = e₂ := by
  cases e₁; cases e₂; simp only at hr hc hv; subst hr; subst hc; subst hv; rfl

/-- One weighted term `coeff * W_{row, col}` in an affine Gram constraint. -/
structure AffineGramTerm (n : ℕ) where
  /-- Rational coefficient `a_ℓ`. -/
  coeff : ℚ
  /-- Row index `i_ℓ`. -/
  row : Fin n
  /-- Column index `j_ℓ`. -/
  col : Fin n
  deriving DecidableEq

/-- Extensionality for `AffineGramTerm`. -/
@[ext] theorem AffineGramTerm.ext {n : ℕ} {t₁ t₂ : AffineGramTerm n}
    (ha : t₁.coeff = t₂.coeff) (hr : t₁.row = t₂.row) (hc : t₁.col = t₂.col) : t₁ = t₂ := by
  cases t₁; cases t₂; simp only at ha hr hc; subst ha; subst hr; subst hc; rfl

/-- An affine side constraint `∑_ℓ a_ℓ W_{i_ℓ, j_ℓ} = rhs` over Gram entries. -/
structure AffineGramConstraint (n : ℕ) where
  /-- Linear combination terms `a_ℓ W_{i_ℓ, j_ℓ}`. -/
  terms : List (AffineGramTerm n)
  /-- Rational right-hand side `b`. -/
  rhs : ℚ
  deriving DecidableEq

/-- Extensionality for `AffineGramConstraint`. -/
@[ext] theorem AffineGramConstraint.ext {n : ℕ} {c₁ c₂ : AffineGramConstraint n}
    (ht : c₁.terms = c₂.terms) (hr : c₁.rhs = c₂.rhs) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only at ht hr; subst ht; subst hr; rfl

/-- An instance of constrained nonnegative Gram feasibility: matrix
dimension `numRows`, specified rational Gram entries, and affine side constraints. -/
structure ConstrainedGramInstance where
  /-- Number of rows `n` of the nonnegative factor matrix `H ∈ ℝ_+^{n × r}`. -/
  numRows : ℕ
  /-- Finite family of specified Gram entries `W_{ij} = \widehat{W}_{ij}`. -/
  specifiedEntries : List (SpecifiedGramEntry numRows)
  /-- Finite family of affine side constraints on entries of `W = H * Hᵀ`. -/
  affineConstraints : List (AffineGramConstraint numRows)
  deriving DecidableEq

/-- Extensionality for `ConstrainedGramInstance`. -/
@[ext] theorem ConstrainedGramInstance.ext {G₁ G₂ : ConstrainedGramInstance}
    (hn : G₁.numRows = G₂.numRows) (hs : HEq G₁.specifiedEntries G₂.specifiedEntries)
    (ha : HEq G₁.affineConstraints G₂.affineConstraints) : G₁ = G₂ := by
  cases G₁; cases G₂; simp only at hn hs ha; subst hn; cases hs; cases ha; rfl

namespace ConstrainedGramInstance

/-- Realization predicate: `H : Matrix (Fin G.numRows) (Fin r) ℝ` is entrywise nonnegative and its
Gram matrix `W = H * Hᵀ` satisfies all specified entries and affine constraints of `G`. -/
def IsRealizedBy (G : ConstrainedGramInstance) {r : ℕ}
    (H : Matrix (Fin G.numRows) (Fin r) ℝ) : Prop :=
  IsNonnegMatrix H ∧
    (∀ e ∈ G.specifiedEntries, gramMatrix H e.row e.col = (e.val : ℝ)) ∧
    (∀ ac ∈ G.affineConstraints,
      (ac.terms.map fun t ↦ (t.coeff : ℝ) * gramMatrix H t.row t.col).sum = (ac.rhs : ℝ))

lemma isRealizedBy_def (G : ConstrainedGramInstance) {r : ℕ}
    (H : Matrix (Fin G.numRows) (Fin r) ℝ) :
    G.IsRealizedBy H =
      (IsNonnegMatrix H ∧
        (∀ e ∈ G.specifiedEntries, gramMatrix H e.row e.col = (e.val : ℝ)) ∧
        (∀ ac ∈ G.affineConstraints,
          (ac.terms.map fun t ↦ (t.coeff : ℝ) * gramMatrix H t.row t.col).sum = (ac.rhs : ℝ))) :=
  rfl

@[simp, grind =] lemma isRealizedBy_iff {G : ConstrainedGramInstance} {r : ℕ}
    {H : Matrix (Fin G.numRows) (Fin r) ℝ} :
    G.IsRealizedBy H ↔
      IsNonnegMatrix H ∧
        (∀ e ∈ G.specifiedEntries, gramMatrix H e.row e.col = (e.val : ℝ)) ∧
        (∀ ac ∈ G.affineConstraints,
          (ac.terms.map fun t ↦ (t.coeff : ℝ) * gramMatrix H t.row t.col).sum = (ac.rhs : ℝ)) :=
  Iff.rfl

/-- Feasibility of `G` in rank `r`: existence of `H ∈ ℝ_+^{n × r}` realizing `G`. -/
def IsFeasibleInRank (G : ConstrainedGramInstance) (r : ℕ) : Prop :=
  ∃ H : Matrix (Fin G.numRows) (Fin r) ℝ, G.IsRealizedBy H

lemma isFeasibleInRank_def (G : ConstrainedGramInstance) (r : ℕ) :
    G.IsFeasibleInRank r = (∃ H : Matrix (Fin G.numRows) (Fin r) ℝ, G.IsRealizedBy H) := rfl

@[simp, grind =] lemma isFeasibleInRank_iff {G : ConstrainedGramInstance} {r : ℕ} :
    G.IsFeasibleInRank r ↔ ∃ H : Matrix (Fin G.numRows) (Fin r) ℝ, G.IsRealizedBy H := Iff.rfl

end ConstrainedGramInstance

/-- The fixed-rank decision language of constrained rank-`r` nonnegative Gram feasibility. -/
def constrainedGramFeasLanguage (r : ℕ) : Set ConstrainedGramInstance :=
  {G | G.IsFeasibleInRank r}

lemma constrainedGramFeasLanguage_def (r : ℕ) :
    constrainedGramFeasLanguage r = {G : ConstrainedGramInstance | G.IsFeasibleInRank r} := rfl

@[simp, grind =] lemma mem_constrainedGramFeasLanguage_iff {r : ℕ} {G : ConstrainedGramInstance} :
    G ∈ constrainedGramFeasLanguage r ↔ G.IsFeasibleInRank r := Iff.rfl

/-- A general-rank instance pairing a target rank parameter `r` with a `ConstrainedGramInstance`. -/
structure RankedConstrainedGramInstance where
  /-- Target rank parameter `r`. -/
  rank : ℕ
  /-- Constrained Gram feasibility data. -/
  inst : ConstrainedGramInstance
  deriving DecidableEq

/-- The variable-rank constrained nonnegative Gram feasibility language. -/
def constrainedGramFeasAnyRankLanguage : Set RankedConstrainedGramInstance :=
  {P | P.inst.IsFeasibleInRank P.rank}

lemma constrainedGramFeasAnyRankLanguage_def :
    constrainedGramFeasAnyRankLanguage =
      {P : RankedConstrainedGramInstance | P.inst.IsFeasibleInRank P.rank} := rfl

@[simp, grind =] lemma mem_constrainedGramFeasAnyRankLanguage_iff
    {P : RankedConstrainedGramInstance} :
    P ∈ constrainedGramFeasAnyRankLanguage ↔ P.inst.IsFeasibleInRank P.rank := Iff.rfl

/-- Prefix-free compact binary token encoding of a rational number `q : ℚ`:
`[sign, binary(q.num.natAbs), binary(q.den)]`, where `sign = 1` iff `q < 0`,
with total bit-length `O(log(|q.num| + 1) + log(q.den + 1))`. -/
def encodeRatTokens (q : ℚ) : List Bool :=
  encodeUnaryNat (if q < 0 then 1 else 0) ++
    encodeBinaryNatToken q.num.natAbs ++
    encodeBinaryNatToken q.den

lemma encodeRatTokens_def (q : ℚ) :
    encodeRatTokens q =
      encodeUnaryNat (if q < 0 then 1 else 0) ++
        encodeBinaryNatToken q.num.natAbs ++
        encodeBinaryNatToken q.den := rfl

/-- Logarithmic bit-length bound for `encodeRatTokens q`. -/
theorem length_encodeRatTokens_le (q : ℚ) :
    (encodeRatTokens q).length ≤
      2 * Nat.log 2 q.num.natAbs + 2 * Nat.log 2 q.den + 10 := by
  have h1 := length_encodeBinaryNatToken_le q.num.natAbs
  have h2 := length_encodeBinaryNatToken_le q.den
  rw [encodeRatTokens_def, List.length_append, List.length_append, length_encodeUnaryNat]
  split_ifs <;> omega

theorem encodeRatTokens_append_inj {q₁ q₂ : ℚ} {r₁ r₂ : List Bool}
    (h : encodeRatTokens q₁ ++ r₁ = encodeRatTokens q₂ ++ r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  rw [encodeRatTokens_def, encodeRatTokens_def] at h
  simp only [List.append_assoc] at h
  obtain ⟨hs, h1⟩ := encodeUnaryNat_append_inj h
  obtain ⟨hnum, h2⟩ := encodeBinaryNatToken_append_inj h1
  obtain ⟨hden, hr⟩ := encodeBinaryNatToken_append_inj h2
  refine ⟨?_, hr⟩
  have hlt_iff : ∀ q : ℚ, q < 0 ↔ q.num < 0 := fun _ ↦ Rat.num_neg.symm
  have hnum_eq : q₁.num = q₂.num := by
    by_cases hq₁ : q₁ < 0 <;> by_cases hq₂ : q₂ < 0
    · have hn₁ := Int.ofNat_natAbs_of_nonpos (le_of_lt ((hlt_iff q₁).mp hq₁))
      have hn₂ := Int.ofNat_natAbs_of_nonpos (le_of_lt ((hlt_iff q₂).mp hq₂))
      omega
    · simp [hq₁, hq₂] at hs
    · simp [hq₁, hq₂] at hs
    · have hn₁ := Int.natAbs_of_nonneg (not_lt.mp ((hlt_iff q₁).not.mp hq₁))
      have hn₂ := Int.natAbs_of_nonneg (not_lt.mp ((hlt_iff q₂).not.mp hq₂))
      omega
  exact Rat.ext hnum_eq hden

/-- `encodeRatTokens` is injective on `ℚ`. -/
theorem encodeRatTokens_injective : Function.Injective encodeRatTokens := fun _ _ h ↦
  (encodeRatTokens_append_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Prefix-free encoding of a specified Gram entry `e : SpecifiedGramEntry n` with binary
rational value. -/
def encodeSpecifiedGramEntry {n : ℕ} (e : SpecifiedGramEntry n) : List Bool :=
  encodeUnaryNat e.row.val ++ encodeUnaryNat e.col.val ++ encodeRatTokens e.val

lemma encodeSpecifiedGramEntry_def {n : ℕ} (e : SpecifiedGramEntry n) :
    encodeSpecifiedGramEntry e =
      encodeUnaryNat e.row.val ++ encodeUnaryNat e.col.val ++ encodeRatTokens e.val := rfl

/-- Prefix-free encoding of an affine Gram term `t : AffineGramTerm n` with binary rational
coefficient. -/
def encodeAffineGramTerm {n : ℕ} (t : AffineGramTerm n) : List Bool :=
  encodeUnaryNat t.row.val ++ encodeUnaryNat t.col.val ++ encodeRatTokens t.coeff

lemma encodeAffineGramTerm_def {n : ℕ} (t : AffineGramTerm n) :
    encodeAffineGramTerm t =
      encodeUnaryNat t.row.val ++ encodeUnaryNat t.col.val ++ encodeRatTokens t.coeff := rfl

/-- Prefix-free encoding of an affine Gram constraint `ac : AffineGramConstraint n` with binary
rational coefficients and right-hand side. -/
def encodeAffineGramConstraint {n : ℕ} (ac : AffineGramConstraint n) : List Bool :=
  encodeUnaryNat ac.terms.length ++
    ac.terms.flatMap encodeAffineGramTerm ++
    encodeRatTokens ac.rhs

lemma encodeAffineGramConstraint_def {n : ℕ} (ac : AffineGramConstraint n) :
    encodeAffineGramConstraint ac =
      encodeUnaryNat ac.terms.length ++
        ac.terms.flatMap encodeAffineGramTerm ++
        encodeRatTokens ac.rhs := rfl

/-- Canonical prefix-free bit-string encoding of `G : ConstrainedGramInstance` with binary
rational entries and affine coefficients. -/
def encodeConstrainedGram (G : ConstrainedGramInstance) : List Bool :=
  encodeUnaryNat G.numRows ++
    encodeUnaryNat G.specifiedEntries.length ++
    G.specifiedEntries.flatMap encodeSpecifiedGramEntry ++
    encodeUnaryNat G.affineConstraints.length ++
    G.affineConstraints.flatMap encodeAffineGramConstraint

lemma encodeConstrainedGram_def (G : ConstrainedGramInstance) :
    encodeConstrainedGram G =
      encodeUnaryNat G.numRows ++
        encodeUnaryNat G.specifiedEntries.length ++
        G.specifiedEntries.flatMap encodeSpecifiedGramEntry ++
        encodeUnaryNat G.affineConstraints.length ++
        G.affineConstraints.flatMap encodeAffineGramConstraint := rfl

private lemma encodeSpecifiedGramEntry_append_inj {n : ℕ} {e₁ e₂ : SpecifiedGramEntry n}
    {r₁ r₂ : List Bool}
    (h : encodeSpecifiedGramEntry e₁ ++ r₁ = encodeSpecifiedGramEntry e₂ ++ r₂) :
    e₁ = e₂ ∧ r₁ = r₂ := by
  simp only [encodeSpecifiedGramEntry_def, List.append_assoc] at h
  obtain ⟨hrow, h1⟩ := encodeUnaryNat_append_inj h
  obtain ⟨hcol, h2⟩ := encodeUnaryNat_append_inj h1
  obtain ⟨hval, hr⟩ := encodeRatTokens_append_inj h2
  exact ⟨SpecifiedGramEntry.ext (Fin.ext hrow) (Fin.ext hcol) hval, hr⟩

private lemma encodeAffineGramTerm_append_inj {n : ℕ} {t₁ t₂ : AffineGramTerm n}
    {r₁ r₂ : List Bool}
    (h : encodeAffineGramTerm t₁ ++ r₁ = encodeAffineGramTerm t₂ ++ r₂) :
    t₁ = t₂ ∧ r₁ = r₂ := by
  simp only [encodeAffineGramTerm_def, List.append_assoc] at h
  obtain ⟨hrow, h1⟩ := encodeUnaryNat_append_inj h
  obtain ⟨hcol, h2⟩ := encodeUnaryNat_append_inj h1
  obtain ⟨hc, hr⟩ := encodeRatTokens_append_inj h2
  exact ⟨AffineGramTerm.ext hc (Fin.ext hrow) (Fin.ext hcol), hr⟩

private lemma encodeAffineGramConstraint_append_inj {n : ℕ} {c₁ c₂ : AffineGramConstraint n}
    {r₁ r₂ : List Bool}
    (h : encodeAffineGramConstraint c₁ ++ r₁ = encodeAffineGramConstraint c₂ ++ r₂) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  simp only [encodeAffineGramConstraint_def, List.append_assoc] at h
  obtain ⟨hlen, h1⟩ := encodeUnaryNat_append_inj h
  obtain ⟨hts, h2⟩ := flatMap_append_inj_of_length encodeAffineGramTerm_append_inj hlen h1
  obtain ⟨hrhs, hr⟩ := encodeRatTokens_append_inj h2
  exact ⟨AffineGramConstraint.ext hts hrhs, hr⟩

/-- `encodeConstrainedGram` is injective on `ConstrainedGramInstance`. -/
theorem encodeConstrainedGram_injective : Function.Injective encodeConstrainedGram := by
  intro ⟨n₁, es₁, acs₁⟩ ⟨n₂, es₂, acs₂⟩ h
  simp only [encodeConstrainedGram_def, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encodeUnaryNat_append_inj h
  obtain ⟨hesLen, h2⟩ := encodeUnaryNat_append_inj h1
  obtain ⟨rfl, h3⟩ := flatMap_append_inj_of_length encodeSpecifiedGramEntry_append_inj hesLen h2
  obtain ⟨hacsLen, h4⟩ := encodeUnaryNat_append_inj h3
  have h4' : acs₁.flatMap encodeAffineGramConstraint ++ [] =
      acs₂.flatMap encodeAffineGramConstraint ++ [] := by simpa using h4
  obtain ⟨rfl, _⟩ := flatMap_append_inj_of_length encodeAffineGramConstraint_append_inj hacsLen h4'
  rfl

/-- Canonical prefix-free bit-string encoding of `P : RankedConstrainedGramInstance` with binary
rational entries and affine coefficients. -/
def encodeRankedConstrainedGram (P : RankedConstrainedGramInstance) : List Bool :=
  encodeUnaryNat P.rank ++ encodeConstrainedGram P.inst

lemma encodeRankedConstrainedGram_def (P : RankedConstrainedGramInstance) :
    encodeRankedConstrainedGram P = encodeUnaryNat P.rank ++ encodeConstrainedGram P.inst := rfl

/-- `encodeRankedConstrainedGram` is injective on `RankedConstrainedGramInstance`. -/
theorem encodeRankedConstrainedGram_injective :
    Function.Injective encodeRankedConstrainedGram := by
  intro ⟨r₁, G₁⟩ ⟨r₂, G₂⟩ h
  simp only [encodeRankedConstrainedGram_def] at h
  obtain ⟨rfl, hG⟩ := encodeUnaryNat_append_inj h
  rw [encodeConstrainedGram_injective hG]

/-! ### Section 4: Open Problem Definitions -/

/-- Instance of the unconstrained symmetric nonnegative factorization feasibility problem: given
symmetric `W ∈ ℚ^{N × N}` and rank `r`, does there exist
`H ∈ ℝ_+^{N × r}` such that `W = H * Hᵀ`? -/
structure UnconstrainedSymNMFInstance where
  /-- Matrix dimension `N`. -/
  numRows : ℕ
  /-- Target factorization rank `r`. -/
  rank : ℕ
  /-- Target symmetric rational matrix `W ∈ ℚ^{N × N}`. -/
  target : Matrix (Fin numRows) (Fin numRows) ℚ

/-- Feasibility of an `UnconstrainedSymNMFInstance`. -/
def UnconstrainedSymNMFInstance.IsFeasible (U : UnconstrainedSymNMFInstance) : Prop :=
  ∃ H : Matrix (Fin U.numRows) (Fin U.rank) ℝ,
    IsNonnegMatrix H ∧ gramMatrix H = U.target.map (Rat.cast : ℚ → ℝ)

/-- Instance of approximate symmetric nonnegative factorization feasibility:
given `W ∈ ℚ^{N × N}`, rank `r`, and rational threshold `τ ≥ 0`, does there exist
`H ∈ ℝ_+^{N × r}` with `‖W - H * Hᵀ‖_F^2 ≤ τ`? -/
structure ApproxSymNMFInstance where
  /-- Matrix dimension `N`. -/
  numRows : ℕ
  /-- Target factorization rank `r`. -/
  rank : ℕ
  /-- Target rational matrix `W ∈ ℚ^{N × N}`. -/
  target : Matrix (Fin numRows) (Fin numRows) ℚ
  /-- Rational squared-Frobenius tolerance `τ`. -/
  tol : ℚ

/-- Feasibility of an `ApproxSymNMFInstance`. -/
def ApproxSymNMFInstance.IsFeasible (A : ApproxSymNMFInstance) : Prop :=
  ∃ H : Matrix (Fin A.numRows) (Fin A.rank) ℝ,
    IsNonnegMatrix H ∧
      ∑ i : Fin A.numRows, ∑ j : Fin A.numRows,
        ((A.target i j : ℝ) - gramMatrix H i j) ^ 2 ≤ (A.tol : ℝ)

/-! ### Section 5: Concrete Positive and Negative Non-Vacuity Witnesses -/

/-- Concrete satisfiable $\exists\mathbb{R}$ witness: `x_0 - 1 = 0`, `x_0 ≥ 0`. -/
def satETRWitness : ETRInstance where
  numVars := 1
  eqPolys := [[⟨1, [(0 : Fin 1)]⟩, ⟨-1, []⟩]]
  gePolys := [[⟨1, [(0 : Fin 1)]⟩]]

/-- Concrete unsatisfiable $\exists\mathbb{R}$ witness: `x_0^2 + 1 = 0`. -/
def unsatETRWitness : ETRInstance where
  numVars := 1
  eqPolys := [[⟨1, [(0 : Fin 1), (0 : Fin 1)]⟩, ⟨1, []⟩]]
  gePolys := []

/-- `satETRWitness` belongs to `etrLanguage`. -/
theorem satETRWitness_mem : satETRWitness ∈ etrLanguage := by
  dsimp only [etrLanguage, ETRInstance.IsSatisfiable, satETRWitness]
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · intro p hp
    cases hp with
    | head =>
      simp only [PolyExpr.eval, PolyMonomial.eval, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil]
      norm_num
    | tail _ h => cases h
  · intro q hq
    cases hq with
    | head =>
      simp only [PolyExpr.eval, PolyMonomial.eval, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.sum_cons, List.sum_nil]
      norm_num
    | tail _ h => cases h

/-- `unsatETRWitness` does not belong to `etrLanguage`. -/
theorem unsatETRWitness_not_mem : unsatETRWitness ∉ etrLanguage := by
  dsimp only [etrLanguage, ETRInstance.IsSatisfiable, unsatETRWitness]
  rintro ⟨x, heq, _⟩
  have h := heq [⟨1, [(0 : Fin 1), (0 : Fin 1)]⟩, ⟨1, []⟩] (List.Mem.head _)
  simp only [PolyExpr.eval, PolyMonomial.eval, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil] at h
  norm_num at h
  have hsq : 0 ≤ x (0 : Fin 1) * x (0 : Fin 1) := mul_self_nonneg _
  linarith

/-- Concrete satisfiable $\textsc{ETR-AMI}$ witness: `x_0 = 1`, `x_1 = x_0 + x_0`,
`x_2 = x_1 * x_1` (satisfied by `(1, 2, 4)`). -/
def satETRAMIWitness : ETRAMIInstance where
  numVars := 3
  constraints :=
    [ .one (0 : Fin 3),
      .add (1 : Fin 3) (0 : Fin 3) (0 : Fin 3),
      .mul (2 : Fin 3) (1 : Fin 3) (1 : Fin 3) ]

/-- Concrete unsatisfiable $\textsc{ETR-AMI}$ witness: `x_0 = 1`, `x_1 = x_0 + x_0`, `x_1 = 1`. -/
def unsatETRAMIWitness : ETRAMIInstance where
  numVars := 2
  constraints :=
    [ .one (0 : Fin 2),
      .add (1 : Fin 2) (0 : Fin 2) (0 : Fin 2),
      .one (1 : Fin 2) ]

/-- `satETRAMIWitness` belongs to `etramiLanguage`. -/
theorem satETRAMIWitness_mem : satETRAMIWitness ∈ etramiLanguage := by
  dsimp only [etramiLanguage, ETRAMIInstance.IsSatisfiable, satETRAMIWitness]
  let x : Fin 3 → ℝ := fun i ↦ if i.val = 0 then 1 else if i.val = 1 then 2 else 4
  refine ⟨x, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [x] <;> norm_num
  · intro c hc
    cases hc with
    | head => simp only [ETRAMIConstraint.satisfies_one]; dsimp [x]
    | tail _ h =>
      cases h with
      | head => simp only [ETRAMIConstraint.satisfies_add]; dsimp [x]; norm_num
      | tail _ h =>
        cases h with
        | head => simp only [ETRAMIConstraint.satisfies_mul]; dsimp [x]; norm_num
        | tail _ h => cases h

/-- `unsatETRAMIWitness` does not belong to `etramiLanguage`. -/
theorem unsatETRAMIWitness_not_mem : unsatETRAMIWitness ∉ etramiLanguage := by
  rintro ⟨x, _, hc⟩
  have h0 : x (0 : Fin 2) = 1 := hc (.one (0 : Fin 2)) (List.Mem.head _)
  have h1 : x (1 : Fin 2) = x (0 : Fin 2) + x (0 : Fin 2) :=
    hc (.add (1 : Fin 2) (0 : Fin 2) (0 : Fin 2)) (List.Mem.tail _ (List.Mem.head _))
  have h2 : x (1 : Fin 2) = 1 :=
    hc (.one (1 : Fin 2)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  linarith

/-- Concrete rank-2 feasible constrained Gram witness: anchor rows `0, 1` and variable row `2`
encoding `x_0 = 1` via `W_{0,0} = 1, W_{1,1} = 1, W_{0,1} = 0, W_{1,2} = 1, W_{0,2} = 1`. -/
def feasibleGram2Witness : ConstrainedGramInstance where
  numRows := 3
  specifiedEntries :=
    [ ⟨(0 : Fin 3), (0 : Fin 3), 1⟩,
      ⟨(1 : Fin 3), (1 : Fin 3), 1⟩,
      ⟨(0 : Fin 3), (1 : Fin 3), 0⟩,
      ⟨(1 : Fin 3), (2 : Fin 3), 1⟩ ]
  affineConstraints :=
    [ ⟨[⟨1, (0 : Fin 3), (2 : Fin 3)⟩], 1⟩ ]

/-- Concrete rank-2 infeasible constrained Gram witness: `W_{0,0} = 1`, `W_{0,0} = 2`. -/
def infeasibleGram2Witness : ConstrainedGramInstance where
  numRows := 1
  specifiedEntries :=
    [ ⟨(0 : Fin 1), (0 : Fin 1), 1⟩,
      ⟨(0 : Fin 1), (0 : Fin 1), 2⟩ ]
  affineConstraints := []

/-- `feasibleGram2Witness` belongs to `constrainedGramFeasLanguage 2`. -/
theorem feasibleGram2Witness_mem : feasibleGram2Witness ∈ constrainedGramFeasLanguage 2 := by
  dsimp only [constrainedGramFeasLanguage, ConstrainedGramInstance.IsFeasibleInRank,
    ConstrainedGramInstance.IsRealizedBy, feasibleGram2Witness]
  let H : Matrix (Fin 3) (Fin 2) ℝ := fun i k ↦
    if i.val = 0 then (if k.val = 0 then 1 else 0)
    else if i.val = 1 then (if k.val = 0 then 0 else 1)
    else 1
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i k
    fin_cases i <;> fin_cases k <;> dsimp [H] <;> norm_num
  · intro e he
    cases he with
    | head => simp only [gramMatrix_apply, Fin.sum_univ_two]; dsimp [H]; norm_num
    | tail _ h =>
      cases h with
      | head => simp only [gramMatrix_apply, Fin.sum_univ_two]; dsimp [H]; norm_num
      | tail _ h =>
        cases h with
        | head => simp only [gramMatrix_apply, Fin.sum_univ_two]; dsimp [H]; norm_num
        | tail _ h =>
          cases h with
          | head => simp only [gramMatrix_apply, Fin.sum_univ_two]; dsimp [H]; norm_num
          | tail _ h => cases h
  · intro ac hac
    cases hac with
    | head =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gramMatrix_apply,
        Fin.sum_univ_two]
      dsimp [H]
      norm_num
    | tail _ h => cases h

/-- `infeasibleGram2Witness` does not belong to `constrainedGramFeasLanguage 2`. -/
theorem infeasibleGram2Witness_not_mem :
    infeasibleGram2Witness ∉ constrainedGramFeasLanguage 2 := by
  rintro ⟨H, _, hspec, _⟩
  have h1 := hspec ⟨(0 : Fin 1), (0 : Fin 1), 1⟩ (List.Mem.head _)
  have h2 := hspec ⟨(0 : Fin 1), (0 : Fin 1), 2⟩ (List.Mem.tail _ (List.Mem.head _))
  norm_num at h1 h2
  linarith

end Papers.arxiv_2603_19976
