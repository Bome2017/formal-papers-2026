module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Robbins, Connor Lawless, Madeleine
   Udell, Ellen Vitercik, "FLARE: Verifying MILP Reformulations with LLM-Based Theorem Proving",
   arXiv:2608.25220 (v1), https://arxiv.org/abs/2608.25220. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Data.Rat.Init

/-!
# Mixed-Integer Linear Programming Formulations and Encodings

This module formalizes parametric mixed-integer linear programming (MILP) formulations, their
concrete matrix-and-lattice representation in finite-dimensional coordinate spaces, injective
finite-alphabet binary encodings of rational/discrete assignments, optimality predicates, attained
objective-value sets, and cutting-plane extensions.

## Main declarations

- `Papers.«arxiv-2608.25220».MILPFormulation`: general parametric optimization formulation
  consisting of a parameter space `ParamSpace`, dependent variable space `VarSpace`, feasibility
  predicate `feasible`, and real-valued minimization objective `obj`.
- `Papers.«arxiv-2608.25220».LinearMILP`: concrete parametric MILP in `Fin (numVars p) → ℝ`
  with affine constraint functionals `constraintFun`, matrix half-space polyhedron
  `Matrix.halfspacePolyhedron`, leading integer coordinates `mixedIntPoints`, and linear objective
  `objCoeff p ⬝ᵥ x`, together with `LinearMILP.toMILPFormulation`.
- `Papers.«arxiv-2608.25220».FormulationEncoding`: finite-alphabet encoding of parameter
  instances and injective rational/discrete variable assignments, instantiated on any `LinearMILP`
  via `LinearMILP.encoding`.
- `Papers.«arxiv-2608.25220».MILPFormulation.IsOptimal`,
  `Papers.«arxiv-2608.25220».MILPFormulation.HasOptimal`,
  `Papers.«arxiv-2608.25220».MILPFormulation.attainedValues`,
  `Papers.«arxiv-2608.25220».MILPFormulation.AdmitsCut`,
  `Papers.«arxiv-2608.25220».MILPFormulation.addCut`: optimal solutions, attained objective sets,
  valid cutting planes, and cut-augmented formulations.

## Source correspondence

- `definitions/formulation.tex` (`\label{def:formulation}`): `LinearMILP`,
  `LinearMILP.constraintFun`, `LinearMILP.feasibleSet`, `LinearMILP.toMILPFormulation`.
- `appendix/2_lean_formalization.tex` (`\label{lst:lean-formalizations}`): `MILPFormulation`.
- `definitions/constructive.tex` (Footnote 2): `FormulationEncoding`, `LinearMILP.encoding`.
- `lemmas/c_objective_level_bijection.tex` (`\label{lem:c-objective-level-bijection}`):
  `MILPFormulation.attainedValues`.
- `appendix/6_invalid_reformulations.tex` (`\label{sec:evocut}`):
  `MILPFormulation.AdmitsCut`, `MILPFormulation.addCut`.
-/

@[expose] public section

namespace Papers.arxiv_2608_25220

open Matrix

universe u v

/-- A parametric mixed-integer optimization formulation `M = (P, F, f₀)`, pairing a parameter
space `ParamSpace` with dependent decision-variable spaces `VarSpace p`, feasibility predicates
`feasible p`, and minimization objectives `obj p`. -/
structure MILPFormulation where
  /-- Parameter space indexing problem instances. -/
  ParamSpace : Type u
  /-- Decision-variable space for each instance `p`. -/
  VarSpace : ParamSpace → Type v
  /-- Feasibility predicate defining the feasible region for instance `p`. -/
  feasible : (p : ParamSpace) → VarSpace p → Prop
  /-- Objective function to minimize for instance `p`. -/
  obj : (p : ParamSpace) → VarSpace p → ℝ

/-- A concrete parametric MILP `M = (P, F, f₀)` in `Fin (numVars p) → ℝ` defined by `m(p)`
linear inequalities `A(p) *ᵥ x ≤ b(p)` (equivalently `fᵢ(x; p) ≤ 0`), integrality on the first
`k(p) ≤ n(p)` coordinates, and linear objective `c(p) ⬝ᵥ x`. -/
structure LinearMILP where
  /-- Parameter space indexing problem instances. -/
  ParamSpace : Type u
  /-- Number of decision variables `n(p)` for instance `p`. -/
  numVars : ParamSpace → ℕ
  /-- Number of integer-constrained leading variables `k(p) ≤ n(p)`. -/
  numInt : ParamSpace → ℕ
  /-- Integrality index bound `k(p) ≤ n(p)`. -/
  numInt_le : ∀ p, numInt p ≤ numVars p
  /-- Number of linear inequality constraints `m(p)`. -/
  numConstraints : ParamSpace → ℕ
  /-- Constraint matrix `A(p)` of size `m(p) × n(p)`. -/
  constraintMatrix :
    (p : ParamSpace) → Matrix (Fin (numConstraints p)) (Fin (numVars p)) ℝ
  /-- Right-hand side vector `b(p)` of length `m(p)` for `A(p) *ᵥ x ≤ b(p)`. -/
  constraintRhs : (p : ParamSpace) → Fin (numConstraints p) → ℝ
  /-- Linear objective coefficient vector `c(p)` of length `n(p)`. -/
  objCoeff : (p : ParamSpace) → Fin (numVars p) → ℝ

end Papers.arxiv_2608_25220

end

public section

namespace Papers.arxiv_2608_25220

open Matrix

universe u v

namespace LinearMILP

/-- The `i`-th constraint functional `fᵢ(x; p) = (A(p) *ᵥ x) i - b(p) i`, whose nonpositivity
`fᵢ(x; p) ≤ 0` encodes the `i`-th linear constraint of `M(p)`. -/
def constraintFun (M : LinearMILP.{u}) (p : M.ParamSpace) (i : Fin (M.numConstraints p))
    (x : Fin (M.numVars p) → ℝ) : ℝ :=
  (M.constraintMatrix p *ᵥ x) i - M.constraintRhs p i

/-- Definitional unfolding of `LinearMILP.constraintFun`. -/
lemma constraintFun_def (M : LinearMILP.{u}) (p : M.ParamSpace) (i : Fin (M.numConstraints p))
    (x : Fin (M.numVars p) → ℝ) :
    M.constraintFun p i x = (M.constraintMatrix p *ᵥ x) i - M.constraintRhs p i := by
  rfl

/-- Evaluation of `LinearMILP.constraintFun`. -/
@[simp, grind =]
lemma constraintFun_apply (M : LinearMILP.{u}) (p : M.ParamSpace) (i : Fin (M.numConstraints p))
    (x : Fin (M.numVars p) → ℝ) :
    M.constraintFun p i x = (M.constraintMatrix p *ᵥ x) i - M.constraintRhs p i := by
  rfl

/-- Feasible region `F(p) ⊆ ℝ^{n(p)}` of a concrete `LinearMILP`, intersecting the matrix
half-space polyhedron `{x | A(p) *ᵥ x ≤ b(p)}` with `mixedIntPoints` on indices `< k(p)`. -/
def feasibleSet (M : LinearMILP.{u}) (p : M.ParamSpace) : Set (Fin (M.numVars p) → ℝ) :=
  (M.constraintMatrix p).halfspacePolyhedron (M.constraintRhs p) ∩
    mixedIntPoints {j : Fin (M.numVars p) | j.val < M.numInt p}

/-- Definitional unfolding of `LinearMILP.feasibleSet`. -/
lemma feasibleSet_def (M : LinearMILP.{u}) (p : M.ParamSpace) :
    M.feasibleSet p =
      (M.constraintMatrix p).halfspacePolyhedron (M.constraintRhs p) ∩
        mixedIntPoints {j : Fin (M.numVars p) | j.val < M.numInt p} := by
  rfl

/-- Membership characterization for `LinearMILP.feasibleSet`. -/
@[simp, grind =]
lemma mem_feasibleSet_iff {M : LinearMILP.{u}} {p : M.ParamSpace}
    {x : Fin (M.numVars p) → ℝ} :
    x ∈ M.feasibleSet p ↔
      M.constraintMatrix p *ᵥ x ≤ M.constraintRhs p ∧
        ∀ j : Fin (M.numVars p), j.val < M.numInt p → ∃ z : ℤ, (z : ℝ) = x j := by
  simp [feasibleSet, Matrix.mem_halfspacePolyhedron_iff, mem_mixedIntPoints_iff]

/-- Characterization of `LinearMILP.feasibleSet` via `fᵢ(x; p) ≤ 0` for all `i ∈ [m(p)]` and
integrality on the first `k(p)` coordinates. -/
theorem mem_feasibleSet_iff_constraintFun {M : LinearMILP.{u}} {p : M.ParamSpace}
    {x : Fin (M.numVars p) → ℝ} :
    x ∈ M.feasibleSet p ↔
      (∀ i : Fin (M.numConstraints p), M.constraintFun p i x ≤ 0) ∧
        ∀ j : Fin (M.numVars p), j.val < M.numInt p → ∃ z : ℤ, (z : ℝ) = x j := by
  rw [mem_feasibleSet_iff]
  refine and_congr ?_ Iff.rfl
  simp [Pi.le_def]

/-- Embeds a concrete `LinearMILP` into `MILPFormulation`. -/
@[expose]
def toMILPFormulation (M : LinearMILP.{u}) : MILPFormulation.{u, 0} where
  ParamSpace := M.ParamSpace
  VarSpace := fun p ↦ Fin (M.numVars p) → ℝ
  feasible := fun p x ↦ x ∈ M.feasibleSet p
  obj := fun p x ↦ M.objCoeff p ⬝ᵥ x

/-- Parameter space of `M.toMILPFormulation`. -/
@[simp]
lemma toMILPFormulation_paramSpace (M : LinearMILP.{u}) :
    M.toMILPFormulation.ParamSpace = M.ParamSpace := by
  rfl

/-- Variable space of `M.toMILPFormulation` at instance `p`. -/
@[simp]
lemma toMILPFormulation_varSpace (M : LinearMILP.{u}) (p : M.ParamSpace) :
    M.toMILPFormulation.VarSpace p = (Fin (M.numVars p) → ℝ) := by
  rfl

/-- Feasibility predicate of `M.toMILPFormulation`. -/
@[simp]
lemma toMILPFormulation_feasible (M : LinearMILP.{u}) (p : M.ParamSpace)
    (x : Fin (M.numVars p) → ℝ) :
    M.toMILPFormulation.feasible p x ↔ x ∈ M.feasibleSet p :=
  Iff.rfl

/-- Objective function of `M.toMILPFormulation`. -/
@[simp]
lemma toMILPFormulation_obj (M : LinearMILP.{u}) (p : M.ParamSpace)
    (x : Fin (M.numVars p) → ℝ) :
    M.toMILPFormulation.obj p x = M.objCoeff p ⬝ᵥ x := by
  rfl

end LinearMILP

end Papers.arxiv_2608_25220

end

@[expose] public section

namespace Papers.arxiv_2608_25220

universe v

/-- Finite-alphabet encoding of parameter instances and injective rational/discrete variable
assignments for a formulation `F`, used to measure polynomial-time computability in input word
length. -/
structure FormulationEncoding (F : MILPFormulation.{0, v}) where
  /-- Finite alphabet for parameter encodings. -/
  ParamAlph : Type
  /-- Fintype instance for `ParamAlph`. -/
  [fintypeParamAlph : Fintype ParamAlph]
  /-- Word encoding of parameter instances. -/
  encodeParam : F.ParamSpace → List ParamAlph
  /-- Discrete/rational assignment carrier for each parameter instance `p`. -/
  CodeVars : F.ParamSpace → Type
  /-- Finite alphabet for variable assignment encodings. -/
  VarAlph : Type
  /-- Fintype instance for `VarAlph`. -/
  [fintypeVarAlph : Fintype VarAlph]
  /-- Word encoding of discrete/rational variable assignments. -/
  encodeVars : (p : F.ParamSpace) → CodeVars p → List VarAlph
  /-- Injectivity of `encodeVars p`, preventing degenerate constant encodings. -/
  encodeVars_injective : ∀ p : F.ParamSpace, Function.Injective (encodeVars p)
  /-- Canonical embedding of discrete/rational assignments into `F.VarSpace p`. -/
  decodeVars : {p : F.ParamSpace} → CodeVars p → F.VarSpace p
  /-- Injectivity of `decodeVars` into the ambient variable space `F.VarSpace p`. -/
  decodeVars_injective : ∀ p : F.ParamSpace, Function.Injective (@decodeVars p)

namespace FormulationEncoding

/-- `Fintype` instance for the parameter alphabet of a `FormulationEncoding`. -/
instance instFintypeParamAlph {F : MILPFormulation.{0, v}}
    (eF : FormulationEncoding F) : Fintype eF.ParamAlph :=
  eF.fintypeParamAlph

/-- `Fintype` instance for the variable alphabet of a `FormulationEncoding`. -/
instance instFintypeVarAlph {F : MILPFormulation.{0, v}}
    (eF : FormulationEncoding F) : Fintype eF.VarAlph :=
  eF.fintypeVarAlph

end FormulationEncoding

end Papers.arxiv_2608_25220

end

public section

namespace Papers.arxiv_2608_25220

open Matrix

universe u v

namespace FormulationEncoding

/-- Disjoint-sum list encoding of a dependent pair `(p, x) : Σ p : F.ParamSpace, eF.CodeVars p`. -/
def encodePair {F : MILPFormulation.{0, v}} (eF : FormulationEncoding F) :
    (Σ p : F.ParamSpace, eF.CodeVars p) → List (eF.ParamAlph ⊕ eF.VarAlph)
  | ⟨p, x⟩ => (eF.encodeParam p).map Sum.inl ++ (eF.encodeVars p x).map Sum.inr

/-- Definitional unfolding of `FormulationEncoding.encodePair`. -/
lemma encodePair_def {F : MILPFormulation.{0, v}} (eF : FormulationEncoding F)
    (s : Σ p : F.ParamSpace, eF.CodeVars p) :
    eF.encodePair s = (eF.encodeParam s.1).map Sum.inl ++ (eF.encodeVars s.1 s.2).map Sum.inr := by
  cases s; rfl

/-- Evaluation of `FormulationEncoding.encodePair` on `⟨p, x⟩`. -/
@[simp, grind =]
lemma encodePair_apply {F : MILPFormulation.{0, v}} (eF : FormulationEncoding F)
    (p : F.ParamSpace) (x : eF.CodeVars p) :
    eF.encodePair ⟨p, x⟩ =
      (eF.encodeParam p).map Sum.inl ++ (eF.encodeVars p x).map Sum.inr := by
  rfl

/-- Total word length of `FormulationEncoding.encodePair ⟨p, x⟩`. -/
@[simp, grind =]
lemma length_encodePair {F : MILPFormulation.{0, v}} (eF : FormulationEncoding F)
    (s : Σ p : F.ParamSpace, eF.CodeVars p) :
    (eF.encodePair s).length = (eF.encodeParam s.1).length + (eF.encodeVars s.1 s.2).length := by
  cases s; simp [encodePair]

end FormulationEncoding

private def encodeNatBinary : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
    decide ((n + 1) % 2 = 1) :: encodeNatBinary ((n + 1) / 2)

private def decodeNatBinary : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNatBinary bs

private lemma decodeNatBinary_encodeNatBinary (n : ℕ) :
    decodeNatBinary (encodeNatBinary n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => unfold encodeNatBinary decodeNatBinary; rfl
    | succ m =>
      unfold encodeNatBinary decodeNatBinary
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [ih _ hdiv]
      by_cases hmod : (m + 1) % 2 = 1
      · simp [hmod]; omega
      · simp [hmod]; omega

private def encodeIntBinary : ℤ → List Bool
  | Int.ofNat n => false :: encodeNatBinary n
  | Int.negSucc n => true :: encodeNatBinary (n + 1)

private def decodeIntBinary : List Bool → ℤ
  | false :: bs => Int.ofNat (decodeNatBinary bs)
  | true :: bs => Int.negSucc (decodeNatBinary bs - 1)
  | [] => 0

private lemma decodeIntBinary_encodeIntBinary (z : ℤ) :
    decodeIntBinary (encodeIntBinary z) = z := by
  cases z with
  | ofNat n =>
    simp [encodeIntBinary, decodeIntBinary, decodeNatBinary_encodeNatBinary]
  | negSucc n =>
    simp [encodeIntBinary, decodeIntBinary, decodeNatBinary_encodeNatBinary]

private def boolToFin3 (b : Bool) : Fin 3 :=
  if b then 1 else 0

private def encodeRatWord (q : ℚ) : List (Fin 3) :=
  (encodeIntBinary q.num).map boolToFin3 ++ [2] ++ (encodeNatBinary q.den).map boolToFin3

private lemma boolToFin3_ne_two (b : Bool) : boolToFin3 b ≠ (2 : Fin 3) := by
  cases b <;> decide

private lemma boolToFin3_injective : Function.Injective boolToFin3 := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> simp [boolToFin3] at h <;> rfl

private lemma split_at_sep {α : Type*} {sep : α}
    {u₁ v₁ u₂ v₂ : List α}
    (hu₁ : ∀ a ∈ u₁, a ≠ sep) (hu₂ : ∀ a ∈ u₂, a ≠ sep)
    (heq : u₁ ++ sep :: v₁ = u₂ ++ sep :: v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
    | cons b u₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (hu₂ b List.mem_cons_self heq.1.symm)
  | cons a u₁ ih =>
    cases u₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact False.elim (hu₁ a List.mem_cons_self heq.1)
    | cons b u₂ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨hab, hrest⟩ := heq
      subst hab
      obtain ⟨hu, hv⟩ := ih (fun x hx ↦ hu₁ x (List.mem_cons_of_mem a hx))
        (fun x hx ↦ hu₂ x (List.mem_cons_of_mem a hx)) hrest
      exact ⟨congrArg (a :: ·) hu, hv⟩

private lemma encodeRatWord_injective : Function.Injective encodeRatWord := by
  intro q₁ q₂ h
  unfold encodeRatWord at h
  simp only [List.append_assoc, List.singleton_append] at h
  obtain ⟨hnum, hden⟩ := split_at_sep
    (fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
      exact boolToFin3_ne_two b)
    (fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
      exact boolToFin3_ne_two b)
    h
  have hnumBits : encodeIntBinary q₁.num = encodeIntBinary q₂.num :=
    List.map_injective_iff.mpr boolToFin3_injective hnum
  have hdenBits : encodeNatBinary q₁.den = encodeNatBinary q₂.den :=
    List.map_injective_iff.mpr boolToFin3_injective hden
  have hqnum : q₁.num = q₂.num := by
    rw [← decodeIntBinary_encodeIntBinary q₁.num, ← decodeIntBinary_encodeIntBinary q₂.num,
      hnumBits]
  have hqden : q₁.den = q₂.den := by
    rw [← decodeNatBinary_encodeNatBinary q₁.den, ← decodeNatBinary_encodeNatBinary q₂.den,
      hdenBits]
  exact Rat.ext hqnum hqden

private def encodeRatListWord : List ℚ → List (Fin 4)
  | [] => []
  | q :: qs => (encodeRatWord q).map Fin.castSucc ++ (3 : Fin 4) :: encodeRatListWord qs

private lemma castSucc_ne_three (a : Fin 3) : Fin.castSucc a ≠ (3 : Fin 4) := by
  intro h
  have hval : (Fin.castSucc a).val = (3 : Fin 4).val := congrArg Fin.val h
  simp only [Fin.val_castSucc] at hval
  omega

private lemma encodeRatListWord_injective : Function.Injective encodeRatListWord := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons q₂ qs₂ =>
      unfold encodeRatListWord at h
      cases hq : (encodeRatWord q₂).map Fin.castSucc <;> simp [hq] at h
  | cons q₁ qs₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      unfold encodeRatListWord at h
      cases hq : (encodeRatWord q₁).map Fin.castSucc <;> simp [hq] at h
    | cons q₂ qs₂ =>
      unfold encodeRatListWord at h
      obtain ⟨hw, hrest⟩ := split_at_sep
        (fun a ha ↦ by
          rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
          exact castSucc_ne_three b)
        (fun a ha ↦ by
          rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
          exact castSucc_ne_three b)
        h
      have hword : encodeRatWord q₁ = encodeRatWord q₂ :=
        List.map_injective_iff.mpr (Fin.castSucc_injective 3) hw
      rw [encodeRatWord_injective hword, ih hrest]

/-- Delimited binary finite-alphabet encoding of a rational vector `Fin n → ℚ` over `Fin 4`. -/
def encodeRatVec {n : ℕ} (x : Fin n → ℚ) : List (Fin 4) :=
  encodeRatListWord (List.ofFn x)

/-- `encodeRatVec` is injective for every dimension `n`. -/
theorem encodeRatVec_injective {n : ℕ} :
    Function.Injective (@encodeRatVec n) := fun _ _ h ↦
  List.ofFn_injective (encodeRatListWord_injective h)

/-- Canonical finite-alphabet binary encoding of rational assignments `Fin (M.numVars p) → ℚ` for
any concrete `LinearMILP` equipped with a finite-alphabet parameter encoding. -/
@[expose]
def LinearMILP.encoding (M : LinearMILP.{0}) (ParamAlph : Type) [Fintype ParamAlph]
    (encodeParam : M.ParamSpace → List ParamAlph) :
    FormulationEncoding M.toMILPFormulation where
  ParamAlph := ParamAlph
  encodeParam := encodeParam
  CodeVars := fun p ↦ Fin (M.numVars p) → ℚ
  VarAlph := Fin 4
  encodeVars := fun _ x ↦ encodeRatVec x
  encodeVars_injective := fun _ ↦ encodeRatVec_injective
  decodeVars := fun x i ↦ ((x i : ℚ) : ℝ)
  decodeVars_injective := fun _ _ _ h ↦ funext fun i ↦
    Rat.cast_injective (congrFun h i)

/-- Evaluation of `decodeVars` for `LinearMILP.encoding`. -/
@[simp]
lemma LinearMILP.encoding_decodeVars (M : LinearMILP.{0}) (ParamAlph : Type) [Fintype ParamAlph]
    (encodeParam : M.ParamSpace → List ParamAlph) {p : M.ParamSpace}
    (x : (M.encoding ParamAlph encodeParam).CodeVars p) (i : Fin (M.numVars p)) :
    (M.encoding ParamAlph encodeParam).decodeVars x i = ((x i : ℚ) : ℝ) := by
  rfl

namespace MILPFormulation

/-- An assignment `x : F.VarSpace p` is optimal for the instantiated formulation `F(p)` if it is
feasible and achieves objective value at most that of every feasible assignment `y`. -/
def IsOptimal (F : MILPFormulation.{u, v}) (p : F.ParamSpace) (x : F.VarSpace p) : Prop :=
  F.feasible p x ∧ ∀ y : F.VarSpace p, F.feasible p y → F.obj p x ≤ F.obj p y

/-- Definitional unfolding of `MILPFormulation.IsOptimal`. -/
lemma isOptimal_def (F : MILPFormulation.{u, v}) (p : F.ParamSpace) (x : F.VarSpace p) :
    F.IsOptimal p x =
      (F.feasible p x ∧ ∀ y : F.VarSpace p, F.feasible p y → F.obj p x ≤ F.obj p y) := by
  rfl

/-- Equivalence characterization of `MILPFormulation.IsOptimal`. -/
@[simp, grind =]
lemma isOptimal_iff {F : MILPFormulation.{u, v}} {p : F.ParamSpace} {x : F.VarSpace p} :
    F.IsOptimal p x ↔
      F.feasible p x ∧ ∀ y : F.VarSpace p, F.feasible p y → F.obj p x ≤ F.obj p y :=
  Iff.rfl

/-- An instantiated formulation `F(p)` admits an optimal solution. -/
def HasOptimal (F : MILPFormulation.{u, v}) (p : F.ParamSpace) : Prop :=
  ∃ x : F.VarSpace p, F.IsOptimal p x

/-- Definitional unfolding of `MILPFormulation.HasOptimal`. -/
lemma hasOptimal_def (F : MILPFormulation.{u, v}) (p : F.ParamSpace) :
    F.HasOptimal p = (∃ x : F.VarSpace p, F.IsOptimal p x) := by
  rfl

/-- Equivalence characterization of `MILPFormulation.HasOptimal`. -/
@[simp, grind =]
lemma hasOptimal_iff {F : MILPFormulation.{u, v}} {p : F.ParamSpace} :
    F.HasOptimal p ↔ ∃ x : F.VarSpace p, F.IsOptimal p x :=
  Iff.rfl

/-- Set of objective values `V(p) = {f₀(x; p) | x ∈ F(p)}` attained by feasible assignments of
the instantiated formulation `F(p)`. -/
def attainedValues (F : MILPFormulation.{u, v}) (p : F.ParamSpace) : Set ℝ :=
  {val | ∃ x : F.VarSpace p, F.feasible p x ∧ F.obj p x = val}

/-- Definitional unfolding of `MILPFormulation.attainedValues`. -/
lemma attainedValues_def (F : MILPFormulation.{u, v}) (p : F.ParamSpace) :
    F.attainedValues p = {val | ∃ x : F.VarSpace p, F.feasible p x ∧ F.obj p x = val} := by
  rfl

/-- Membership characterization for `MILPFormulation.attainedValues`. -/
@[simp, grind =]
lemma mem_attainedValues_iff {F : MILPFormulation.{u, v}} {p : F.ParamSpace} {val : ℝ} :
    val ∈ F.attainedValues p ↔ ∃ x : F.VarSpace p, F.feasible p x ∧ F.obj p x = val :=
  Iff.rfl

/-- A predicate `cut` on `(p, x)` is a valid cutting plane for `F` if every feasible assignment
satisfies `cut p x`. -/
def AdmitsCut (F : MILPFormulation.{u, v})
    (cut : (p : F.ParamSpace) → F.VarSpace p → Prop) : Prop :=
  ∀ (p : F.ParamSpace) (x : F.VarSpace p), F.feasible p x → cut p x

/-- Definitional unfolding of `MILPFormulation.AdmitsCut`. -/
lemma admitsCut_def (F : MILPFormulation.{u, v})
    (cut : (p : F.ParamSpace) → F.VarSpace p → Prop) :
    F.AdmitsCut cut =
      (∀ (p : F.ParamSpace) (x : F.VarSpace p), F.feasible p x → cut p x) := by
  rfl

/-- Equivalence characterization of `MILPFormulation.AdmitsCut`. -/
@[simp, grind =]
lemma admitsCut_iff {F : MILPFormulation.{u, v}}
    {cut : (p : F.ParamSpace) → F.VarSpace p → Prop} :
    F.AdmitsCut cut ↔ ∀ (p : F.ParamSpace) (x : F.VarSpace p), F.feasible p x → cut p x :=
  Iff.rfl

/-- Augments a formulation `F` with an additional constraint `cut`. -/
@[expose]
def addCut (F : MILPFormulation.{u, v})
    (cut : (p : F.ParamSpace) → F.VarSpace p → Prop) : MILPFormulation.{u, v} where
  ParamSpace := F.ParamSpace
  VarSpace := F.VarSpace
  feasible := fun p x ↦ F.feasible p x ∧ cut p x
  obj := F.obj

/-- Parameter space of `F.addCut cut`. -/
@[simp]
lemma addCut_paramSpace (F : MILPFormulation.{u, v})
    (cut : (p : F.ParamSpace) → F.VarSpace p → Prop) :
    (F.addCut cut).ParamSpace = F.ParamSpace := by
  rfl

/-- Variable space of `F.addCut cut`. -/
@[simp]
lemma addCut_varSpace (F : MILPFormulation.{u, v})
    (cut : (p : F.ParamSpace) → F.VarSpace p → Prop) (p : F.ParamSpace) :
    (F.addCut cut).VarSpace p = F.VarSpace p := by
  rfl

/-- Feasibility predicate of `F.addCut cut`. -/
@[simp]
lemma addCut_feasible (F : MILPFormulation.{u, v})
    (cut : (p : F.ParamSpace) → F.VarSpace p → Prop) (p : F.ParamSpace) (x : F.VarSpace p) :
    (F.addCut cut).feasible p x ↔ F.feasible p x ∧ cut p x :=
  Iff.rfl

/-- Objective function of `F.addCut cut`. -/
@[simp]
lemma addCut_obj (F : MILPFormulation.{u, v})
    (cut : (p : F.ParamSpace) → F.VarSpace p → Prop) (p : F.ParamSpace) (x : F.VarSpace p) :
    (F.addCut cut).obj p x = F.obj p x := by
  rfl

end MILPFormulation

end Papers.arxiv_2608_25220
