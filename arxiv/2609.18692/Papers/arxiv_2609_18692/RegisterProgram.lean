module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Register Programs and Passive Composition

This module formalizes the register program model of Coppersmith–Grossman, Ben-Or–Cleve,
Buhrman et al., and Alekseev et al. as used in Section 2 of Antoine Vinciguerra,
*An Operator Approach to Register Programs for Catalytic Computing* (`arXiv:2609.18692`).

## Main definitions

* `Papers.arxiv_2609_18692.RegInstr`: a single-input register program instruction (either a
  call-free basic instruction `Rᵢ ← Rᵢ + p(R₁, …, Rᵢ₋₁, Rᵢ₊₁, …, Rᵣ)` or an input access
  `Rᵢ ← Rᵢ + λ x`).
* `Papers.arxiv_2609_18692.RegProg`: a sequence of register instructions.
* `Papers.arxiv_2609_18692.RegProg.evalA`, `Papers.arxiv_2609_18692.RegProg.eval`,
  `Papers.arxiv_2609_18692.RegProg.evalPoly`: algebraic, pointwise, and symbolic semantics.
* `Papers.arxiv_2609_18692.RegProg.IsPassive`: passiveness of the output register.
* `Papers.arxiv_2609_18692.RegProg.CleanlyComputes`,
  `Papers.arxiv_2609_18692.RegProg.CleanlyComputesPoly`: pointwise and algebraic cleanliness.
* `Papers.arxiv_2609_18692.InRP`, `Papers.arxiv_2609_18692.InRPPass`,
  `Papers.arxiv_2609_18692.DPass`: register-program complexity classes `RP_K(r, t)`,
  `RP_K^pass(r, t)`, and optimal degree `D_{r,K}^pass(t) : ℕ∞`.

## Main results

* `Papers.arxiv_2609_18692.recycled_passive_composition` (`recycled-passive-composition`):
  composition of passive clean register programs with recycled work registers and exact
  basic-instruction count `b_f + t * b_g`.
* `Papers.arxiv_2609_18692.finiteDiff_power_inRPPassPoly`: the finite-difference two-register
  passive program computing `x^d` with `d + 1` input accesses over any field of characteristic
  `0` or `> d` (giving the Cook–Mertz upper bounds in `thm:one-two-calls`, `thm:three-calls`,
  `thm:width-two-frontier`, and the `r = 2` base case of `thm:uniform-four-call-power`).
-/

public section

namespace Papers.arxiv_2609_18692

open Polynomial MvPolynomial

/-- A single-input register instruction over a commutative ring `R` with `r` registers
(Definition 2.2 of `arXiv:2609.18692`). -/
inductive RegInstr (R : Type*) [CommRing R] (r : ℕ) where
  /-- A call-free basic instruction `R_target ← R_target + poly(R)` where `poly` does not
  involve register `target`. -/
  | basic (target : Fin r) (poly : MvPolynomial (Fin r) R) (hvar : target ∉ poly.vars)
  /-- An input access `R_target ← R_target + coeff * x`. -/
  | input (target : Fin r) (coeff : R)

/-- A single-input register program over a commutative ring `R` with `r` registers. -/
abbrev RegProg (R : Type*) [CommRing R] (r : ℕ) := List (RegInstr R r)

namespace RegInstr

variable {R : Type*} [CommRing R] {r : ℕ}

/-- Target register modified by an instruction. -/
def target : RegInstr R r → Fin r
  | .basic i _ _ => i
  | .input i _ => i

@[simp] theorem target_basic (i : Fin r) (p : MvPolynomial (Fin r) R) (h : i ∉ p.vars) :
    (RegInstr.basic i p h).target = i := by simp [target]

@[simp] theorem target_input (i : Fin r) (c : R) :
    (RegInstr.input i c).target = i := by simp [target]

/-- Whether an instruction is an input access. -/
def isInput : RegInstr R r → Bool
  | .basic _ _ _ => false
  | .input _ _ => true

@[simp] theorem isInput_basic (i : Fin r) (p : MvPolynomial (Fin r) R) (h : i ∉ p.vars) :
    (RegInstr.basic i p h).isInput = false := by simp [isInput]

@[simp] theorem isInput_input (i : Fin r) (c : R) :
    (RegInstr.input i c).isInput = true := by simp [isInput]

/-- Whether an instruction is passive with respect to output register `o` (i.e., `o` does not
occur on the right-hand side of the instruction). -/
def IsPassive (o : Fin r) : RegInstr R r → Prop
  | .basic _ p _ => o ∉ p.vars
  | .input _ _ => True

@[simp] theorem isPassive_basic (o i : Fin r) (p : MvPolynomial (Fin r) R) (h : i ∉ p.vars) :
    (RegInstr.basic i p h).IsPassive o ↔ o ∉ p.vars := by simp [IsPassive]

@[simp] theorem isPassive_input (o i : Fin r) (c : R) :
    (RegInstr.input i c).IsPassive o := by simp [IsPassive]

/-- Execute a single register instruction over any commutative `R`-algebra `A`. -/
noncomputable def evalA {A : Type*} [CommRing A] [Algebra R A]
    (instr : RegInstr R r) (x : A) (s : Fin r → A) : Fin r → A :=
  match instr with
  | .basic i p _ => Function.update s i (s i + MvPolynomial.aeval s p)
  | .input i c => Function.update s i (s i + algebraMap R A c * x)

@[simp] theorem evalA_basic {A : Type*} [CommRing A] [Algebra R A]
    (i : Fin r) (p : MvPolynomial (Fin r) R) (h : i ∉ p.vars) (x : A) (s : Fin r → A) :
    (RegInstr.basic i p h).evalA x s = Function.update s i (s i + MvPolynomial.aeval s p) := by
  simp [evalA]

@[simp] theorem evalA_input {A : Type*} [CommRing A] [Algebra R A]
    (i : Fin r) (c : R) (x : A) (s : Fin r → A) :
    (RegInstr.input i c).evalA x s = Function.update s i (s i + algebraMap R A c * x) := by
  simp [evalA]

theorem aeval_eq_of_eq_on_vars_aux {A σ : Type*} [CommRing A] [Algebra R A]
    (p : MvPolynomial σ R) {f g : σ → A} (h : ∀ i ∈ p.vars, f i = g i) :
    MvPolynomial.aeval f p = MvPolynomial.aeval g p := by
  classical
  rw [MvPolynomial.as_sum p, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
  congr 1
  simp only [Finsupp.prod, map_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  have hiv : i ∈ p.vars := (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩
  rw [h i hiv]

/-- Map an instruction along a ring homomorphism `φ : R →+* S`. -/
noncomputable def map {S : Type*} [CommRing S] (φ : R →+* S) :
    RegInstr R r → RegInstr S r
  | .basic i p h =>
    .basic i (MvPolynomial.map φ p) (fun hm => h (MvPolynomial.vars_map p φ hm))
  | .input i c => .input i (φ c)

@[simp] theorem map_basic {S : Type*} [CommRing S] (φ : R →+* S) (i : Fin r)
    (p : MvPolynomial (Fin r) R) (h : i ∉ p.vars) :
    (RegInstr.basic i p h).map φ =
      .basic i (MvPolynomial.map φ p) (fun hm => h (MvPolynomial.vars_map p φ hm)) := by rfl

@[simp] theorem map_input {S : Type*} [CommRing S] (φ : R →+* S) (i : Fin r) (c : R) :
    (RegInstr.input i c).map φ = .input i (φ c) := by rfl

/-- Reindex registers of an instruction along an injection `e : Fin r → Fin r'`. -/
noncomputable def reindex {r' : ℕ} (e : Fin r → Fin r') (he : Function.Injective e) :
    RegInstr R r → RegInstr R r'
  | .basic i p h =>
    .basic (e i) (MvPolynomial.rename e p) (by
      intro hm
      have hsub := MvPolynomial.vars_rename e p hm
      rcases Finset.mem_image.mp hsub with ⟨j, hj, hje⟩
      exact h (he hje ▸ hj))
  | .input i c => .input (e i) c

/-- Scale the update to output register `o` by `c : R`, leaving all other instructions
unchanged. -/
noncomputable def scaleOutput (o : Fin r) (c : R) : RegInstr R r → RegInstr R r
  | .basic i p h =>
    if i = o then
      .basic i (MvPolynomial.C c * p) (by
        intro hm
        have hsub := MvPolynomial.vars_mul (MvPolynomial.C c) p hm
        simp only [MvPolynomial.vars_C, Finset.empty_union] at hsub
        exact h hsub)
    else .basic i p h
  | .input i lam =>
    if i = o then .input i (c * lam) else .input i lam

theorem evalA_algHom {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (instr : RegInstr R r) (x : A) (s : Fin r → A) :
    φ ∘ instr.evalA x s = instr.evalA (φ x) (φ ∘ s) := by
  ext j
  cases instr with
  | basic i p h =>
    simp only [evalA, Function.comp_apply]
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, map_add]
      congr 1
      have hcomp : φ.comp (MvPolynomial.aeval s) = MvPolynomial.aeval (φ ∘ s) := by
        ext k
        simp
      exact AlgHom.congr_fun hcomp p
    · simp [Function.update_of_ne hji]
  | input i c =>
    simp only [evalA, Function.comp_apply]
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, map_add, map_mul, AlgHom.commutes]
    · simp [Function.update_of_ne hji]

theorem evalA_map {S A : Type*} [CommRing S] [CommRing A] [Algebra R S] [Algebra S A]
    [Algebra R A] [IsScalarTower R S A] (instr : RegInstr R r) (x : A) (s : Fin r → A) :
    (instr.map (algebraMap R S)).evalA x s = instr.evalA x s := by
  cases instr with
  | basic i p h =>
    simp only [map, evalA]
    clear h
    congr 2
    induction p using MvPolynomial.induction_on with
    | C c => simp [← IsScalarTower.algebraMap_apply R S A]
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | mul_X p₁ j ih => rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, ih, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X]
  | input i c =>
    simp only [map, evalA]
    rw [← IsScalarTower.algebraMap_apply R S A]

theorem evalA_passive_of_ne {A : Type*} [CommRing A] [Algebra R A]
    {o : Fin r} {instr : RegInstr R r} (hp : instr.IsPassive o) (x : A)
    (s : Fin r → A) (δ : A) :
    instr.evalA x (Function.update s o (s o + δ)) =
      Function.update (instr.evalA x s) o (instr.evalA x s o + δ) := by
  ext j
  cases instr with
  | basic i p h =>
    simp only [evalA]
    have hpv : o ∉ p.vars := hp
    have heval : MvPolynomial.aeval (Function.update s o (s o + δ)) p = MvPolynomial.aeval s p :=
      aeval_eq_of_eq_on_vars_aux p fun k hk =>
        Function.update_of_ne (by intro hko; subst hko; exact hpv hk) (s o + δ) s
    rw [heval]
    by_cases hjo : j = o
    · subst hjo
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        ring
      · simp [Function.update_of_ne hji]
    · simp only [Function.update_of_ne hjo]
      by_cases hji : j = i
      · subst hji
        simp [Function.update_of_ne hjo]
      · simp [Function.update_of_ne hji, Function.update_of_ne hjo]
  | input i c =>
    simp only [evalA]
    by_cases hjo : j = o
    · subst hjo
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        ring
      · simp [Function.update_of_ne hji]
    · simp only [Function.update_of_ne hjo]
      by_cases hji : j = i
      · subst hji
        simp [Function.update_of_ne hjo]
      · simp [Function.update_of_ne hji, Function.update_of_ne hjo]

theorem evalA_scaleOutput_of_ne {A : Type*} [CommRing A] [Algebra R A]
    {o : Fin r} {instr : RegInstr R r} (_hp : instr.IsPassive o) (c : R)
    (x : A) (s : Fin r → A) (j : Fin r) (hjo : j ≠ o) :
    (instr.scaleOutput o c).evalA x s j = instr.evalA x s j := by
  cases instr with
  | basic i p h =>
    by_cases hio : i = o
    · subst hio
      simp [scaleOutput, evalA, Function.update_of_ne hjo]
    · simp [scaleOutput, hio, evalA]
  | input i lam =>
    by_cases hio : i = o
    · subst hio
      simp [scaleOutput, evalA, Function.update_of_ne hjo]
    · simp [scaleOutput, hio, evalA]

theorem evalA_scaleOutput_self {A : Type*} [CommRing A] [Algebra R A]
    {o : Fin r} {instr : RegInstr R r} (c : R) (x : A) (s : Fin r → A) :
    (instr.scaleOutput o c).evalA x s o - s o =
      algebraMap R A c * (instr.evalA x s o - s o) := by
  cases instr with
  | basic i p h =>
    by_cases hio : i = o
    · subst hio
      simp only [scaleOutput, ↓reduceIte, evalA, Function.update_self, add_sub_cancel_left,
        map_mul, MvPolynomial.aeval_C]
    · simp [scaleOutput, hio, evalA, Function.update_of_ne (Ne.symm hio)]
  | input i lam =>
    by_cases hio : i = o
    · subst hio
      simp only [scaleOutput, ↓reduceIte, evalA, Function.update_self, add_sub_cancel_left,
        map_mul, mul_assoc]
    · simp [scaleOutput, hio, evalA, Function.update_of_ne (Ne.symm hio)]

theorem isPassive_map {S : Type*} [CommRing S] (φ : R →+* S) {o : Fin r}
    {instr : RegInstr R r} (hp : instr.IsPassive o) : (instr.map φ).IsPassive o := by
  cases instr with
  | basic i p h => exact fun hm => hp (MvPolynomial.vars_map p φ hm)
  | input i c => trivial

theorem isPassive_scaleOutput {o : Fin r} (c : R) {instr : RegInstr R r}
    (hp : instr.IsPassive o) : (instr.scaleOutput o c).IsPassive o := by
  cases instr with
  | basic i p h =>
    by_cases hio : i = o
    · simp only [scaleOutput, hio, ↓reduceIte, IsPassive]
      intro hm
      have hsub := MvPolynomial.vars_mul (MvPolynomial.C c) p hm
      simp only [MvPolynomial.vars_C, Finset.empty_union] at hsub
      exact hp hsub
    · simpa [scaleOutput, hio] using hp
  | input i lam =>
    by_cases hio : i = o <;> simp [scaleOutput, hio, IsPassive]

theorem isPassive_reindex {r' : ℕ} (e : Fin r → Fin r') (he : Function.Injective e)
    {o : Fin r} {o' : Fin r'} {instr : RegInstr R r}
    (h : ∀ j, e j = o' → j = o) (hp : instr.IsPassive o) :
    (instr.reindex e he).IsPassive o' := by
  cases instr with
  | basic i p hv =>
    simp only [reindex, IsPassive]
    intro hm
    rcases Finset.mem_image.mp (MvPolynomial.vars_rename e p hm) with ⟨j, hj, hje⟩
    exact hp (h j hje ▸ hj)
  | input i c => trivial

theorem isPassive_reindex_disjoint {r' : ℕ} (e : Fin r → Fin r') (he : Function.Injective e)
    {o' : Fin r'} {instr : RegInstr R r} (h : ∀ j, e j ≠ o') :
    (instr.reindex e he).IsPassive o' := by
  cases instr with
  | basic i p hv =>
    simp only [reindex, IsPassive]
    intro hm
    rcases Finset.mem_image.mp (MvPolynomial.vars_rename e p hm) with ⟨j, _, hje⟩
    exact h j hje
  | input i c => trivial

theorem evalA_reindex {r' : ℕ} {A : Type*} [CommRing A] [Algebra R A]
    (e : Fin r → Fin r') (he : Function.Injective e)
    (instr : RegInstr R r) (x : A) (s : Fin r' → A) :
    (instr.reindex e he).evalA x s ∘ e = instr.evalA x (s ∘ e) ∧
      ∀ k, (∀ j, e j ≠ k) → (instr.reindex e he).evalA x s k = s k := by
  constructor
  · ext j
    cases instr with
    | basic i p h =>
      simp only [reindex, evalA, Function.comp_apply]
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, MvPolynomial.aeval_rename]
      · simp [Function.update_of_ne hji, Function.update_of_ne (he.ne hji)]
    | input i c =>
      simp only [reindex, evalA, Function.comp_apply]
      by_cases hji : j = i
      · subst hji
        simp
      · simp [Function.update_of_ne hji, Function.update_of_ne (he.ne hji)]
  · intro k hk
    cases instr with
    | basic i p h =>
      simp [reindex, evalA, Function.update_of_ne (Ne.symm (hk i))]
    | input i c =>
      simp [reindex, evalA, Function.update_of_ne (Ne.symm (hk i))]

end RegInstr

namespace RegProg

variable {R : Type*} [CommRing R] {r : ℕ}

/-- Execute a register program over any commutative `R`-algebra `A`. -/
noncomputable def evalA {A : Type*} [CommRing A] [Algebra R A]
    (P : RegProg R r) (x : A) (s : Fin r → A) : Fin r → A :=
  P.foldl (fun st instr => instr.evalA x st) s

/-- Execute a register program over the base ring `R`. -/
noncomputable def eval (P : RegProg R r) (x : R) (s : Fin r → R) : Fin r → R :=
  P.evalA x s

/-- Symbolic polynomial execution of a register program in `MvPolynomial (Fin r) R[X]`. -/
noncomputable def evalPoly (P : RegProg R r) : Fin r → MvPolynomial (Fin r) R[X] :=
  P.evalA (MvPolynomial.C Polynomial.X) (fun i => MvPolynomial.X i)

/-- Number of input accesses in a register program. -/
def inputCount (P : RegProg R r) : ℕ :=
  (P.filter RegInstr.isInput).length

/-- Number of call-free basic instructions in a register program. -/
def basicCount (P : RegProg R r) : ℕ :=
  (P.filter (fun instr => !instr.isInput)).length

/-- Whether a register program is passive with respect to output register `o`. -/
abbrev IsPassive (o : Fin r) (P : RegProg R r) : Prop :=
  ∀ instr ∈ P, instr.IsPassive o

/-- Pointwise clean computation of a univariate polynomial `f ∈ R[X]` in output register `o`. -/
abbrev CleanlyComputes (P : RegProg R r) (o : Fin r) (f : R[X]) : Prop :=
  ∀ (x : R) (s : Fin r → R), P.eval x s = Function.update s o (s o + f.eval x)

/-- Symbolic (algebraic) clean computation of a univariate polynomial `f ∈ R[X]` in output
register `o`, valid simultaneously over all commutative `R`-algebras. -/
abbrev CleanlyComputesPoly (P : RegProg R r) (o : Fin r) (f : R[X]) : Prop :=
  P.evalPoly = Function.update (fun i => MvPolynomial.X i) o (MvPolynomial.X o + MvPolynomial.C f)

/-- Characterization of symbolic clean computation via `evalPoly`. -/
theorem cleanlyComputesPoly_iff (P : RegProg R r) (o : Fin r) (f : R[X]) :
    P.CleanlyComputesPoly o f ↔
      P.evalPoly =
        Function.update (fun i => MvPolynomial.X i) o (MvPolynomial.X o + MvPolynomial.C f) :=
  Iff.rfl

/-- Map a register program along a ring homomorphism `φ : R →+* S`. -/
noncomputable def map {S : Type*} [CommRing S] (φ : R →+* S) (P : RegProg R r) : RegProg S r :=
  List.map (RegInstr.map φ) P

@[simp] theorem map_nil {S : Type*} [CommRing S] (φ : R →+* S) :
    RegProg.map φ ([] : RegProg R r) = [] := by rfl
@[simp] theorem map_cons {S : Type*} [CommRing S] (φ : R →+* S) (i : RegInstr R r)
    (P : RegProg R r) : RegProg.map φ (i :: P) = i.map φ :: P.map φ := by rfl

/-- Reindex registers of a register program along an injection `e : Fin r → Fin r'`. -/
noncomputable def reindex {r' : ℕ} (e : Fin r → Fin r') (he : Function.Injective e)
    (P : RegProg R r) : RegProg R r' :=
  List.map (RegInstr.reindex e he) P

theorem mem_reindex {r' : ℕ} {e : Fin r → Fin r'} {he : Function.Injective e}
    {P : RegProg R r} {i : RegInstr R r'} :
    i ∈ P.reindex e he ↔ ∃ i₀ ∈ P, i₀.reindex e he = i := by exact List.mem_map

/-- Scale all updates to output register `o` by `c : R`. -/
noncomputable def scaleOutput (o : Fin r) (c : R) (P : RegProg R r) : RegProg R r :=
  List.map (RegInstr.scaleOutput o c) P

@[simp] theorem evalA_nil {A : Type*} [CommRing A] [Algebra R A] (x : A) (s : Fin r → A) :
    evalA ([] : RegProg R r) x s = s := by simp [evalA]
@[simp] theorem evalA_cons {A : Type*} [CommRing A] [Algebra R A] (instr : RegInstr R r)
    (P : RegProg R r) (x : A) (s : Fin r → A) :
    evalA (instr :: P) x s = evalA P x (instr.evalA x s) := by simp [evalA]
@[simp] theorem evalA_append {A : Type*} [CommRing A] [Algebra R A] (P Q : RegProg R r)
    (x : A) (s : Fin r → A) :
    evalA (P ++ Q) x s = evalA Q x (evalA P x s) := by simp [evalA]
@[simp] theorem eval_def (P : RegProg R r) (x : R) (s : Fin r → R) :
    P.eval x s = P.evalA x s := by simp [eval]
theorem evalPoly_def (P : RegProg R r) :
    P.evalPoly = P.evalA (MvPolynomial.C Polynomial.X) (fun i => MvPolynomial.X i) := by rfl
theorem evalPoly_append (P Q : RegProg R r) :
    (P ++ Q).evalPoly = Q.evalA (MvPolynomial.C Polynomial.X) P.evalPoly := by simp [evalPoly]
@[simp] theorem inputCount_nil : inputCount ([] : RegProg R r) = 0 := by simp [inputCount]
@[simp] theorem inputCount_cons (instr : RegInstr R r) (P : RegProg R r) :
    inputCount (instr :: P) = (if instr.isInput then 1 else 0) + inputCount P := by
  simp only [inputCount, List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]
@[simp] theorem inputCount_append (P Q : RegProg R r) :
    inputCount (P ++ Q) = inputCount P + inputCount Q := by simp [inputCount]
@[simp] theorem basicCount_nil : basicCount ([] : RegProg R r) = 0 := by simp [basicCount]

@[simp] theorem basicCount_cons (instr : RegInstr R r) (P : RegProg R r) :
    basicCount (instr :: P) = (if instr.isInput then 0 else 1) + basicCount P := by
  simp only [basicCount, List.filter_cons]
  cases instr.isInput <;> simp [Nat.add_comm]

@[simp] theorem basicCount_append (P Q : RegProg R r) :
    basicCount (P ++ Q) = basicCount P + basicCount Q := by simp [basicCount]

theorem inputCount_add_basicCount (P : RegProg R r) :
    inputCount P + basicCount P = P.length := by
  induction P with
  | nil => simp
  | cons instr P ih =>
    cases instr <;> simp at ih ⊢ <;> omega

@[simp] theorem inputCount_map {S : Type*} [CommRing S] (φ : R →+* S) (P : RegProg R r) :
    inputCount (P.map φ) = inputCount P := by
  induction P with
  | nil => simp [map]
  | cons instr P ih =>
    cases instr <;> simp [map, RegInstr.map] at ih ⊢ <;> omega

@[simp] theorem basicCount_map {S : Type*} [CommRing S] (φ : R →+* S) (P : RegProg R r) :
    basicCount (P.map φ) = basicCount P := by
  induction P with
  | nil => simp [map]
  | cons instr P ih =>
    cases instr <;> simp [map, RegInstr.map] at ih ⊢ <;> omega

@[simp] theorem inputCount_reindex {r' : ℕ} (e : Fin r → Fin r') (he : Function.Injective e)
    (P : RegProg R r) : inputCount (P.reindex e he) = inputCount P := by
  induction P with
  | nil => simp [reindex]
  | cons instr P ih =>
    cases instr <;> simp [reindex, RegInstr.reindex] at ih ⊢ <;> omega

@[simp] theorem basicCount_reindex {r' : ℕ} (e : Fin r → Fin r') (he : Function.Injective e)
    (P : RegProg R r) : basicCount (P.reindex e he) = basicCount P := by
  induction P with
  | nil => simp [reindex]
  | cons instr P ih =>
    cases instr <;> simp [reindex, RegInstr.reindex] at ih ⊢ <;> omega

@[simp] theorem inputCount_scaleOutput (o : Fin r) (c : R) (P : RegProg R r) :
    inputCount (P.scaleOutput o c) = inputCount P := by
  induction P with
  | nil => simp [scaleOutput]
  | cons instr P ih =>
    rw [scaleOutput, List.map_cons, inputCount_cons, inputCount_cons]
    change (if (instr.scaleOutput o c).isInput then 1 else 0) +
      inputCount (RegProg.scaleOutput o c P) = _
    rw [ih]
    cases instr with
    | basic i p h => by_cases hio : i = o <;> simp [RegInstr.scaleOutput, hio]
    | input i lam => by_cases hio : i = o <;> simp [RegInstr.scaleOutput, hio]

@[simp] theorem basicCount_scaleOutput (o : Fin r) (c : R) (P : RegProg R r) :
    basicCount (P.scaleOutput o c) = basicCount P := by
  induction P with
  | nil => simp [scaleOutput]
  | cons instr P ih =>
    rw [scaleOutput, List.map_cons, basicCount_cons, basicCount_cons]
    change (if (instr.scaleOutput o c).isInput then 0 else 1) +
      basicCount (RegProg.scaleOutput o c P) = _
    rw [ih]
    cases instr with
    | basic i p h => by_cases hio : i = o <;> simp [RegInstr.scaleOutput, hio]
    | input i lam => by_cases hio : i = o <;> simp [RegInstr.scaleOutput, hio]

theorem evalA_algHom {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (P : RegProg R r) (x : A) (s : Fin r → A) :
    φ ∘ evalA P x s = evalA P (φ x) (φ ∘ s) := by
  induction P generalizing s with
  | nil => rfl
  | cons instr P ih =>
    simp only [evalA_cons]
    rw [ih, RegInstr.evalA_algHom]

/-- Evaluating a program over any commutative `R`-algebra `A` is obtained by specializing its
symbolic polynomial output `P.evalPoly`. -/
theorem evalA_eq_evalPoly {A : Type*} [CommRing A] [Algebra R A]
    (P : RegProg R r) (x : A) (s : Fin r → A) :
    P.evalA x s = fun i =>
      MvPolynomial.eval₂Hom (Polynomial.aeval x).toRingHom s (P.evalPoly i) := by
  let ψ : MvPolynomial (Fin r) R[X] →ₐ[R] A :=
    { MvPolynomial.eval₂Hom (Polynomial.aeval x).toRingHom s with
      commutes' := fun c => by simp }
  have h := evalA_algHom ψ P (MvPolynomial.C Polynomial.X) (fun i => MvPolynomial.X i)
  have h1 : ψ (MvPolynomial.C Polynomial.X) = x := by simp [ψ]
  have h2 : ψ ∘ (fun i => MvPolynomial.X i) = s := by ext i; simp [ψ]
  rw [h1, h2] at h
  exact h.symm

/-- Symbolic clean computation implies clean computation over every commutative `R`-algebra. -/
theorem CleanlyComputesPoly.evalA_eq {P : RegProg R r} {o : Fin r} {f : R[X]}
    (h : P.CleanlyComputesPoly o f) {A : Type*} [CommRing A] [Algebra R A]
    (x : A) (s : Fin r → A) :
    P.evalA x s = Function.update s o (s o + Polynomial.aeval x f) := by
  rw [evalA_eq_evalPoly, h]
  ext j
  by_cases hjo : j = o
  · subst hjo
    simp
  · simp [Function.update_of_ne hjo]

/-- Symbolic clean computation implies pointwise clean computation over `R`. -/
theorem CleanlyComputesPoly.cleanlyComputes {P : RegProg R r} {o : Fin r} {f : R[X]}
    (h : P.CleanlyComputesPoly o f) : P.CleanlyComputes o f := by
  intro x s
  have hA := h.evalA_eq (A := R) x s
  simpa [eval, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hA

/-- Over an infinite integral domain `K` (in particular, any field of characteristic `0`),
pointwise clean computation is equivalent to symbolic clean computation. -/
theorem cleanlyComputes_iff_cleanlyComputesPoly {K : Type*} [Field K] [Infinite K]
    {P : RegProg K r} {o : Fin r} {f : K[X]} :
    P.CleanlyComputes o f ↔ P.CleanlyComputesPoly o f := by
  refine ⟨fun h => ?_, CleanlyComputesPoly.cleanlyComputes⟩
  ext i : 1
  -- Transport `MvPolynomial (Fin r) K[X]` to `MvPolynomial (Option (Fin r)) K`
  let φ : MvPolynomial (Fin r) K[X] →ₐ[K] MvPolynomial (Option (Fin r)) K :=
    { MvPolynomial.eval₂Hom (Polynomial.aeval (MvPolynomial.X none)).toRingHom
        (fun j => MvPolynomial.X (some j)) with
      commutes' := fun c => by simp }
  have hφC : ∀ q : K[X], φ (MvPolynomial.C q) = Polynomial.aeval (MvPolynomial.X none) q := by
    intro q
    simp [φ]
  have hφX : ∀ j : Fin r, φ (MvPolynomial.X j) = MvPolynomial.X (some j) := by
    intro j
    simp [φ]
  have hφ_inj : Function.Injective φ := by
    let ψ : MvPolynomial (Option (Fin r)) K →ₐ[K] MvPolynomial (Fin r) K[X] :=
      MvPolynomial.aeval (Option.elim' (MvPolynomial.C Polynomial.X) MvPolynomial.X)
    have hleft : ∀ p, ψ (φ p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C q =>
        rw [hφC]
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | monomial n a =>
          simp [ψ, ← Polynomial.C_mul_X_pow_eq_monomial]
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p j ih =>
        rw [map_mul, map_mul, ih, hφX]
        simp [ψ]
    exact Function.LeftInverse.injective hleft
  apply hφ_inj
  apply MvPolynomial.funext
  intro v
  have hv := congr_fun (h (v none) (v ∘ some)) i
  rw [eval, evalA_eq_evalPoly] at hv
  have hbridge : ∀ p : MvPolynomial (Fin r) K[X],
      MvPolynomial.eval v (φ p) =
        MvPolynomial.eval₂Hom (Polynomial.aeval (v none)).toRingHom (v ∘ some) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C q =>
      rw [hφC, MvPolynomial.eval₂Hom_C]
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | monomial n a => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X p j ih =>
      rw [map_mul, map_mul, map_mul, ih, hφX]
      simp
  dsimp only at hv
  rw [hbridge, hbridge, hv]
  by_cases hio : i = o
  · subst hio
    simp
  · simp [Function.update_of_ne hio]

theorem evalA_map {S A : Type*} [CommRing S] [CommRing A] [Algebra R S] [Algebra S A]
    [Algebra R A] [IsScalarTower R S A] (P : RegProg R r) (x : A) (s : Fin r → A) :
    evalA (P.map (algebraMap R S)) x s = evalA P x s := by
  induction P generalizing s with
  | nil => simp [map]
  | cons instr P ih =>
    simp only [map, List.map_cons, evalA_cons]
    change evalA (RegProg.map (algebraMap R S) P) _ _ = _
    rw [RegInstr.evalA_map, ih]

theorem evalA_map_poly {S : Type*} [CommRing S] (φ : R →+* S) (P : RegProg R r)
    (x : MvPolynomial (Fin r) R[X]) (s : Fin r → MvPolynomial (Fin r) R[X]) :
    let ψ : MvPolynomial (Fin r) R[X] →+* MvPolynomial (Fin r) S[X] :=
      MvPolynomial.map (Polynomial.mapRingHom φ)
    evalA (P.map φ) (ψ x) (ψ ∘ s) = ψ ∘ evalA P x s := by
  intro ψ
  induction P generalizing s with
  | nil => simp [map]
  | cons instr P ih =>
    simp only [map, List.map_cons, evalA_cons]
    have hstep : (RegInstr.map φ instr).evalA (ψ x) (ψ ∘ s) = ψ ∘ instr.evalA x s := by
      funext j
      cases instr with
      | basic i p h =>
        simp only [RegInstr.map, RegInstr.evalA, Function.comp_apply]
        clear h
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, map_add]
          congr 1
          induction p using MvPolynomial.induction_on with
          | C c =>
            simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
            have h1 : algebraMap S (MvPolynomial (Fin r) S[X]) (φ c) =
                MvPolynomial.C (Polynomial.C (φ c)) := rfl
            have h2 : algebraMap R (MvPolynomial (Fin r) R[X]) c =
                MvPolynomial.C (Polynomial.C c) := rfl
            rw [h1, h2]
            simp [ψ]
          | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
          | mul_X p₁ k ihk =>
            rw [map_mul, map_mul, map_mul, map_mul, MvPolynomial.map_X, ihk, MvPolynomial.aeval_X,
              MvPolynomial.aeval_X]
            rfl
        · simp [Function.update_of_ne hji]
      | input i c =>
        simp only [RegInstr.map, RegInstr.evalA, Function.comp_apply]
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, map_add, map_mul]
          congr 2
          have h1 : algebraMap S (MvPolynomial (Fin r) S[X]) (φ c) =
              MvPolynomial.C (Polynomial.C (φ c)) := rfl
          have h2 : algebraMap R (MvPolynomial (Fin r) R[X]) c =
              MvPolynomial.C (Polynomial.C c) := rfl
          rw [h1, h2]
          simp [ψ]
        · simp [Function.update_of_ne hji]
    rw [hstep]
    change evalA (RegProg.map φ P) _ _ = _
    exact ih (instr.evalA x s)

/-- Mapping a symbolically clean register program along a ring homomorphism `φ : R →+* S`
yields a symbolically clean register program computing `f.map φ`. -/
theorem CleanlyComputesPoly.map {S : Type*} [CommRing S] (φ : R →+* S)
    {P : RegProg R r} {o : Fin r} {f : R[X]} (h : P.CleanlyComputesPoly o f) :
    (P.map φ).CleanlyComputesPoly o (f.map φ) := by
  rw [CleanlyComputesPoly, evalPoly]
  have h1 := evalA_map_poly φ P (MvPolynomial.C Polynomial.X) (fun i => MvPolynomial.X i)
  have hx : MvPolynomial.map (Polynomial.mapRingHom φ) (MvPolynomial.C Polynomial.X) =
      (MvPolynomial.C Polynomial.X : MvPolynomial (Fin r) S[X]) := by simp
  have hs : MvPolynomial.map (Polynomial.mapRingHom φ) ∘ (fun i : Fin r => MvPolynomial.X i) =
      (fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) S[X])) := by
    ext i; simp
  change evalA (P.map φ) (MvPolynomial.C Polynomial.X) (fun i => MvPolynomial.X i) = _
  rw [← hx, ← hs, h1]
  change MvPolynomial.map (Polynomial.mapRingHom φ) ∘ P.evalPoly = _
  rw [h]
  ext j
  by_cases hjo : j = o
  · subst hjo
    simp
  · simp [Function.update_of_ne hjo]

theorem isPassive_map {S : Type*} [CommRing S] (φ : R →+* S) {o : Fin r}
    {P : RegProg R r} (hp : P.IsPassive o) : (P.map φ).IsPassive o := by
  intro instr hmem
  rcases List.mem_map.mp hmem with ⟨instr₀, hmem₀, rfl⟩
  exact RegInstr.isPassive_map φ (hp instr₀ hmem₀)

theorem isPassive_scaleOutput {o : Fin r} (c : R) {P : RegProg R r} (hp : P.IsPassive o) :
    (P.scaleOutput o c).IsPassive o := by
  intro instr hmem
  rcases List.mem_map.mp hmem with ⟨instr₀, hmem₀, rfl⟩
  exact RegInstr.isPassive_scaleOutput c (hp instr₀ hmem₀)

theorem evalA_passive_add {A : Type*} [CommRing A] [Algebra R A]
    {o : Fin r} {P : RegProg R r} (hp : P.IsPassive o) (x : A) (s : Fin r → A) (δ : A) :
    evalA P x (Function.update s o (s o + δ)) =
      Function.update (evalA P x s) o (evalA P x s o + δ) := by
  induction P generalizing s with
  | nil =>
    ext j
    by_cases hjo : j = o <;> simp [hjo]
  | cons instr P ih =>
    have h1 : instr.IsPassive o := hp instr (List.mem_cons_self ..)
    have hP : RegProg.IsPassive o P := fun i hi => hp i (List.mem_cons_of_mem _ hi)
    simp only [evalA_cons]
    rw [RegInstr.evalA_passive_of_ne h1, ih hP]

theorem evalA_scaleOutput {A : Type*} [CommRing A] [Algebra R A]
    {o : Fin r} {P : RegProg R r} (hp : P.IsPassive o) (c : R) (x : A) (s : Fin r → A) :
    evalA (P.scaleOutput o c) x s =
      Function.update (evalA P x s) o (s o + algebraMap R A c * (evalA P x s o - s o)) := by
  induction P generalizing s with
  | nil =>
    ext j
    by_cases hjo : j = o <;> simp [scaleOutput, hjo]
  | cons instr P ih =>
    have h1 : instr.IsPassive o := hp instr (List.mem_cons_self ..)
    have hP : RegProg.IsPassive o P := fun i hi => hp i (List.mem_cons_of_mem _ hi)
    simp only [scaleOutput, List.map_cons, evalA_cons]
    have hstep : (instr.scaleOutput o c).evalA x s =
        Function.update (instr.evalA x s) o
          (instr.evalA x s o + (algebraMap R A c * (instr.evalA x s o - s o) -
            (instr.evalA x s o - s o))) := by
      ext j
      by_cases hjo : j = o
      · subst hjo
        rw [Function.update_self]
        have hself := RegInstr.evalA_scaleOutput_self (instr := instr) c x s (o := j)
        have hself' : (instr.scaleOutput j c).evalA x s j =
            s j + algebraMap R A c * (instr.evalA x s j - s j) := eq_add_of_sub_eq' hself
        rw [hself']
        ring
      · rw [Function.update_of_ne hjo]
        exact RegInstr.evalA_scaleOutput_of_ne h1 c x s j hjo
    rw [hstep]
    change evalA (RegProg.scaleOutput o c P) x _ = _
    rw [ih hP, evalA_passive_add hP]
    ext j
    by_cases hjo : j = o
    · subst hjo
      simp only [Function.update_self]
      ring
    · simp [Function.update_of_ne hjo]

/-- Scaling the passive output register of a clean program computing `f` by `c` yields a clean
passive program computing `C c * f`. -/
theorem CleanlyComputesPoly.scaleOutput {o : Fin r} {P : RegProg R r} {f : R[X]}
    (hp : P.IsPassive o) (hc : P.CleanlyComputesPoly o f) (c : R) :
    (P.scaleOutput o c).CleanlyComputesPoly o (Polynomial.C c * f) := by
  rw [CleanlyComputesPoly, evalPoly, evalA_scaleOutput hp]
  change Function.update P.evalPoly o
      (MvPolynomial.X o + algebraMap R (MvPolynomial (Fin r) R[X]) c *
        (P.evalPoly o - MvPolynomial.X o)) = _
  rw [hc]
  ext j
  by_cases hjo : j = o
  · subst hjo
    simp only [Function.update_self, add_sub_cancel_left]
    rw [show algebraMap R (MvPolynomial (Fin r) R[X]) c = MvPolynomial.C (Polynomial.C c) from rfl]
    rw [← map_mul]
  · simp [Function.update_of_ne hjo]

theorem evalA_reindex {r' : ℕ} {A : Type*} [CommRing A] [Algebra R A]
    (e : Fin r → Fin r') (he : Function.Injective e)
    (P : RegProg R r) (x : A) (s : Fin r' → A) :
    evalA (P.reindex e he) x s ∘ e = evalA P x (s ∘ e) ∧
      ∀ k, (∀ j, e j ≠ k) → evalA (P.reindex e he) x s k = s k := by
  induction P generalizing s with
  | nil => exact ⟨by simp [reindex], fun _ _ => by simp [reindex]⟩
  | cons instr P ih =>
    simp only [reindex, List.map_cons, evalA_cons]
    obtain ⟨hcomp, hdisj⟩ := RegInstr.evalA_reindex e he instr x s
    obtain ⟨ih1, ih2⟩ := ih (s := (instr.reindex e he).evalA x s)
    refine ⟨?_, fun k hk => ?_⟩
    · change evalA (RegProg.reindex e he P) x _ ∘ e = _
      rw [ih1, hcomp]
    · change evalA (RegProg.reindex e he P) x _ k = s k
      rw [ih2 k hk, hdisj k hk]

theorem evalA_reindex_clean {r' : ℕ} {A : Type*} [CommRing A] [Algebra R A]
    (e : Fin r → Fin r') (he : Function.Injective e)
    {P : RegProg R r} {o : Fin r} {f : R[X]} (hc : P.CleanlyComputesPoly o f)
    (x : A) (s : Fin r' → A) :
    evalA (P.reindex e he) x s = Function.update s (e o) (s (e o) + Polynomial.aeval x f) := by
  obtain ⟨hcomp, hdisj⟩ := evalA_reindex e he P x s
  ext k
  by_cases hk : ∃ j, e j = k
  · rcases hk with ⟨j, rfl⟩
    have hj := congr_fun hcomp j
    simp only [Function.comp_apply] at hj
    rw [hj, hc.evalA_eq]
    by_cases hjo : j = o
    · subst hjo
      simp
    · simp [Function.update_of_ne hjo, Function.update_of_ne (he.ne hjo)]
  · push Not at hk
    rw [hdisj k hk, Function.update_of_ne (Ne.symm (hk o))]

end RegProg

/-! ### Register-program complexity classes -/

/-- `InRP K r t f` means `f ∈ RP_K(r, t)`: `f` has a clean register program over `K` using `r`
registers and at most `t` input accesses. -/
abbrev InRP (K : Type*) [CommRing K] (r t : ℕ) (f : K[X]) : Prop :=
  ∃ (o : Fin r) (P : RegProg K r), P.inputCount ≤ t ∧ P.CleanlyComputes o f

/-- `InRPPass K r t f` means `f ∈ RP_K^pass(r, t)`: `f` has a passive clean register program over
`K` using `r` registers and at most `t` input accesses. -/
abbrev InRPPass (K : Type*) [CommRing K] (r t : ℕ) (f : K[X]) : Prop :=
  ∃ (o : Fin r) (P : RegProg K r), P.IsPassive o ∧ P.inputCount ≤ t ∧ P.CleanlyComputes o f

/-- Symbolic/algebraic variant of `InRPPass` (clean over all commutative `K`-algebras). -/
abbrev InRPPassPoly (K : Type*) [CommRing K] (r t : ℕ) (f : K[X]) : Prop :=
  ∃ (o : Fin r) (P : RegProg K r), P.IsPassive o ∧ P.inputCount ≤ t ∧ P.CleanlyComputesPoly o f

theorem InRPPassPoly.inRPPass {K : Type*} [CommRing K] {r t : ℕ} {f : K[X]}
    (h : InRPPassPoly K r t f) : InRPPass K r t f := by
  rcases h with ⟨o, P, hp, ht, hc⟩
  exact ⟨o, P, hp, ht, hc.cleanlyComputes⟩

theorem InRPPass.inRP {K : Type*} [CommRing K] {r t : ℕ} {f : K[X]}
    (h : InRPPass K r t f) : InRP K r t f := by
  rcases h with ⟨o, P, _, ht, hc⟩
  exact ⟨o, P, ht, hc⟩

theorem inRPPass_iff_inRPPassPoly {K : Type*} [Field K] [Infinite K] {r t : ℕ} {f : K[X]} :
    InRPPass K r t f ↔ InRPPassPoly K r t f := by
  constructor <;> rintro ⟨o, P, hp, ht, hc⟩
  · exact ⟨o, P, hp, ht, RegProg.cleanlyComputes_iff_cleanlyComputesPoly.mp hc⟩
  · exact ⟨o, P, hp, ht, hc.cleanlyComputes⟩

/-- `DPass K r t = D_{r,K}^pass(t) : ℕ∞`: supremum of `deg f` over nonzero `f ∈ RP_K^pass(r, t)`,
valued in `ℕ∞` to faithfully distinguish unbounded degree (`⊤`) from bounded degree. -/
noncomputable def DPass (K : Type*) [CommRing K] (r t : ℕ) : ℕ∞ :=
  sSup { d : ℕ∞ | ∃ f : K[X], f ≠ 0 ∧ InRPPass K r t f ∧ d = f.natDegree }

theorem le_DPass_of_inRPPass {K : Type*} [CommRing K] {r t : ℕ} {f : K[X]}
    (hf : f ≠ 0) (h : InRPPass K r t f) : (f.natDegree : ℕ∞) ≤ DPass K r t :=
  le_sSup ⟨f, hf, h, rfl⟩

theorem DPass_le_iff {K : Type*} [CommRing K] {r t : ℕ} {d : ℕ∞} :
    DPass K r t ≤ d ↔ ∀ f : K[X], f ≠ 0 → InRPPass K r t f → (f.natDegree : ℕ∞) ≤ d := by
  simp only [DPass, sSup_le_iff, Set.mem_ofPred_eq]
  constructor
  · intro h f hf hin
    exact h _ ⟨f, hf, hin, rfl⟩
  · rintro h _ ⟨f, hf, hin, rfl⟩
    exact h f hf hin

/-! ### Helper: embedding a register program into more registers -/

/-- Embed a register program with `r` registers into `r'` registers (`r ≤ r'`). -/
noncomputable def embedProg {R : Type*} [CommRing R] {r r' : ℕ} (h : r ≤ r')
    (P : RegProg R r) : RegProg R r' :=
  P.reindex (Fin.castLE h) (Fin.castLE_injective h)

private theorem aeval_C_eq_C_comp {R : Type*} [CommRing R] {σ : Type*} (g f : R[X]) :
    Polynomial.aeval (MvPolynomial.C g : MvPolynomial σ R[X]) f = MvPolynomial.C (f.comp g) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, Polynomial.add_comp, map_add, ihp, ihq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, map_mul, map_pow]
    rfl

theorem embedProg_inRPPassPoly {R : Type*} [CommRing R] {r r' t : ℕ} (h : r ≤ r')
    {f : R[X]} (hin : InRPPassPoly R r t f) : InRPPassPoly R r' t f := by
  rcases hin with ⟨o, P, hp, ht, hc⟩
  refine ⟨Fin.castLE h o, embedProg h P, ?_, ?_, ?_⟩
  · intro instr hmem
    rcases List.mem_map.mp hmem with ⟨instr₀, hmem₀, rfl⟩
    exact RegInstr.isPassive_reindex (Fin.castLE h) (Fin.castLE_injective h)
      (fun j hj => Fin.castLE_injective h hj) (hp instr₀ hmem₀)
  · simpa [embedProg] using ht
  · rw [RegProg.CleanlyComputesPoly, RegProg.evalPoly, embedProg,
      RegProg.evalA_reindex_clean _ _ hc, aeval_C_eq_C_comp, Polynomial.comp_X]

/-! ### Lemma 2.2 (`recycled-passive-composition`): Recycled passive composition -/

/-- Construct an injection `Fin s → Fin m` sending `o_g` to `target` and mapping all other
registers into `Fin m \ {o_f, target}`, given `s + 1 ≤ m`. -/
private noncomputable def recycleMap {s m : ℕ} (o_g : Fin s) (o_f target : Fin m)
    (hsm : s + 1 ≤ m) : Fin s → Fin m :=
  let rest : Finset (Fin m) := (Finset.univ.erase o_f).erase target
  have hcard : Fintype.card {j : Fin s // j ≠ o_g} ≤ rest.card := by
    have h1 : Fintype.card {j : Fin s // j ≠ o_g} = s - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have h2 : m - 1 ≤ (Finset.univ.erase o_f).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ o_f), Finset.card_univ, Fintype.card_fin]
    have h3 : (Finset.univ.erase o_f).card - 1 ≤ rest.card := by
      dsimp only [rest]
      exact Finset.pred_card_le_card_erase
    omega
  fun j =>
    if hj : j = o_g then target
    else
      (rest.equivFin.symm (Fin.castLE hcard (Fintype.equivFin {j : Fin s // j ≠ o_g} ⟨j, hj⟩))).1

private theorem recycleMap_self {s m : ℕ} (o_g : Fin s) (o_f target : Fin m) (hsm : s + 1 ≤ m) :
    recycleMap o_g o_f target hsm o_g = target := by
  simp [recycleMap]

private theorem recycleMap_mem_rest {s m : ℕ} (o_g : Fin s) (o_f target : Fin m) (hsm : s + 1 ≤ m)
    {j : Fin s} (hj : j ≠ o_g) :
    recycleMap o_g o_f target hsm j ∈ (Finset.univ.erase o_f).erase target := by
  simp only [recycleMap, dite_eq_right hj]
  exact ((Finset.univ.erase o_f).erase target |>.equivFin.symm _).2

private theorem recycleMap_injective {s m : ℕ} (o_g : Fin s) (o_f target : Fin m)
    (hsm : s + 1 ≤ m) : Function.Injective (recycleMap o_g o_f target hsm) := by
  intro a b hab
  by_cases ha : a = o_g
  · by_cases hb : b = o_g
    · exact ha.trans hb.symm
    · rw [ha, recycleMap_self] at hab
      exact absurd hab.symm (Finset.mem_erase.mp (recycleMap_mem_rest o_g o_f target hsm hb)).1
  · by_cases hb : b = o_g
    · rw [hb, recycleMap_self] at hab
      exact absurd hab (Finset.mem_erase.mp (recycleMap_mem_rest o_g o_f target hsm ha)).1
    · simp only [recycleMap, dite_eq_right ha, dite_eq_right hb] at hab
      have hsub := Subtype.ext hab
      have h1 := ((Finset.univ.erase o_f).erase target).equivFin.symm.injective hsub
      have h2 := Fin.castLE_injective _ h1
      have h3 := (Fintype.equivFin {j : Fin s // j ≠ o_g}).injective h2
      exact congrArg Subtype.val h3

private theorem recycleMap_eq_of_eq {s m : ℕ} (o_g : Fin s) (o_f target : Fin m)
    (hsm : s + 1 ≤ m) (j : Fin s) (hj : recycleMap o_g o_f target hsm j = o_f) :
    j = o_g := by
  by_contra hne
  have hmem := recycleMap_mem_rest o_g o_f target hsm hne
  exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 hj

/-- Explicit recycled passive composition of register programs `P_f` and `P_g`
(Lemma 2.2 / `recycled-passive-composition` of `arXiv:2609.18692`). -/
noncomputable def composePassive {R : Type*} [CommRing R] {r s : ℕ}
    (o_f : Fin r) (o_g : Fin s) (P_f : RegProg R r) (P_g : RegProg R s) :
    RegProg R (max r (s + 1)) :=
  let m := max r (s + 1)
  let e_f : Fin r → Fin m := Fin.castLE (le_max_left r (s + 1))
  let o_m : Fin m := e_f o_f
  let hsm : s + 1 ≤ m := le_max_right r (s + 1)
  (List.map (fun instr =>
    match instr with
    | .basic i p h => [RegInstr.reindex e_f (Fin.castLE_injective _) (.basic i p h)]
    | .input i lam =>
      let e_g := recycleMap o_g o_m (e_f i) hsm
      (P_g.scaleOutput o_g lam).reindex e_g (recycleMap_injective o_g o_m (e_f i) hsm)) P_f).flatten

theorem composePassive_isPassive {R : Type*} [CommRing R] {r s : ℕ}
    {o_f : Fin r} {o_g : Fin s} {P_f : RegProg R r} {P_g : RegProg R s}
    (hpf : P_f.IsPassive o_f) (hpg : P_g.IsPassive o_g) :
    (composePassive o_f o_g P_f P_g).IsPassive (Fin.castLE (le_max_left r (s + 1)) o_f) := by
  intro instr hmem
  unfold composePassive at hmem
  rw [List.mem_flatten] at hmem
  rcases hmem with ⟨L, hL, hmemL⟩
  rcases List.mem_map.mp hL with ⟨instr_f, hmem_f, rfl⟩
  cases instr_f with
  | basic i p h =>
    simp only [List.mem_singleton] at hmemL
    subst hmemL
    exact RegInstr.isPassive_reindex _ (Fin.castLE_injective _)
      (fun j hj => Fin.castLE_injective _ hj) (hpf _ hmem_f)
  | input i lam =>
    rcases List.mem_map.mp hmemL with ⟨instr_g, hmem_g, rfl⟩
    exact RegInstr.isPassive_reindex _ (recycleMap_injective _ _ _ _)
      (fun j hj => recycleMap_eq_of_eq _ _ _ _ j hj)
      (RegProg.isPassive_scaleOutput lam hpg _ hmem_g)

theorem composePassive_inputCount {R : Type*} [CommRing R] {r s : ℕ}
    (o_f : Fin r) (o_g : Fin s) (P_f : RegProg R r) (P_g : RegProg R s) :
    RegProg.inputCount (composePassive o_f o_g P_f P_g) =
      RegProg.inputCount P_f * RegProg.inputCount P_g := by
  induction P_f with
  | nil => simp [composePassive]
  | cons instr P_f ih =>
    cases instr with
    | basic i p h =>
      unfold composePassive
      simp only [List.map_cons, List.flatten_cons, List.singleton_append, RegProg.inputCount_cons,
        RegInstr.isInput_basic, Bool.false_eq_true, ↓reduceIte, zero_add]
      change (if (RegInstr.reindex _ _ (.basic i p h)).isInput then 1 else 0) +
        RegProg.inputCount (composePassive o_f o_g P_f P_g) = _
      simp [RegInstr.reindex, ih]
    | input i lam =>
      unfold composePassive
      simp only [List.map_cons, List.flatten_cons, RegProg.inputCount_cons,
        RegInstr.isInput_input, ↓reduceIte]
      rw [RegProg.inputCount_append, RegProg.inputCount_reindex, RegProg.inputCount_scaleOutput]
      change RegProg.inputCount P_g + RegProg.inputCount (composePassive o_f o_g P_f P_g) = _
      rw [ih]
      ring

theorem composePassive_basicCount {R : Type*} [CommRing R] {r s : ℕ}
    (o_f : Fin r) (o_g : Fin s) (P_f : RegProg R r) (P_g : RegProg R s) :
    RegProg.basicCount (composePassive o_f o_g P_f P_g) =
      RegProg.basicCount P_f + RegProg.inputCount P_f * RegProg.basicCount P_g := by
  induction P_f with
  | nil => simp [composePassive]
  | cons instr P_f ih =>
    cases instr with
    | basic i p h =>
      unfold composePassive
      simp only [List.map_cons, List.flatten_cons, List.singleton_append, RegProg.basicCount_cons,
        RegProg.inputCount_cons, RegInstr.isInput_basic, Bool.false_eq_true, ↓reduceIte, zero_add]
      change (if (RegInstr.reindex _ _ (.basic i p h)).isInput then 0 else 1) +
        RegProg.basicCount (composePassive o_f o_g P_f P_g) = _
      simp [RegInstr.reindex, ih]
      ring
    | input i lam =>
      unfold composePassive
      simp only [List.map_cons, List.flatten_cons, RegProg.basicCount_cons,
        RegProg.inputCount_cons, RegInstr.isInput_input, ↓reduceIte, zero_add]
      rw [RegProg.basicCount_append, RegProg.basicCount_reindex, RegProg.basicCount_scaleOutput]
      change RegProg.basicCount P_g + RegProg.basicCount (composePassive o_f o_g P_f P_g) = _
      rw [ih]
      ring

theorem composePassive_evalA {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {r s : ℕ} (o_f : Fin r) (o_g : Fin s) (P_f : RegProg R r) (P_g : RegProg R s)
    {g : R[X]} (hpg : P_g.IsPassive o_g) (hcg : P_g.CleanlyComputesPoly o_g g)
    (x : A) (st : Fin (max r (s + 1)) → A) :
    let e_f := Fin.castLE (le_max_left r (s + 1))
    RegProg.evalA (composePassive o_f o_g P_f P_g) x st ∘ e_f =
        RegProg.evalA P_f (Polynomial.aeval x g) (st ∘ e_f) ∧
      ∀ k, (∀ j, e_f j ≠ k) → RegProg.evalA (composePassive o_f o_g P_f P_g) x st k = st k := by
  induction P_f generalizing st with
  | nil => exact ⟨by simp [composePassive], fun _ _ => by simp [composePassive]⟩
  | cons instr P_f ih =>
    cases instr with
    | basic i p h =>
      simp only [composePassive, List.map_cons, List.flatten_cons, List.singleton_append,
        RegProg.evalA_cons] at ih ⊢
      obtain ⟨h1, h2⟩ := RegInstr.evalA_reindex (Fin.castLE (le_max_left r (s + 1)))
        (Fin.castLE_injective _) (.basic i p h) x st
      obtain ⟨ih1, ih2⟩ := ih ((RegInstr.reindex (Fin.castLE (le_max_left r (s + 1)))
        (Fin.castLE_injective _) (.basic i p h)).evalA x st)
      refine ⟨?_, fun k hk => ?_⟩
      · rw [ih1, h1]
        rfl
      · rw [ih2 k hk, h2 k hk]
    | input i lam =>
      simp only [composePassive, List.map_cons, List.flatten_cons] at ih ⊢
      rw [RegProg.evalA_append]
      have hsc := hcg.scaleOutput hpg lam
      have hstep := RegProg.evalA_reindex_clean
        (recycleMap o_g (Fin.castLE (le_max_left r (s + 1)) o_f)
          (Fin.castLE (le_max_left r (s + 1)) i) (le_max_right r (s + 1)))
        (recycleMap_injective _ _ _ _) hsc x st
      rw [recycleMap_self] at hstep
      rw [hstep]
      obtain ⟨ih1, ih2⟩ := ih (Function.update st (Fin.castLE (le_max_left r (s + 1)) i)
        (st (Fin.castLE (le_max_left r (s + 1)) i) + Polynomial.aeval x (Polynomial.C lam * g)))
      refine ⟨?_, fun k hk => ?_⟩
      · rw [ih1]
        simp only [RegProg.evalA_cons, RegInstr.evalA]
        congr 1
        ext j
        simp only [Function.comp_apply]
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, map_mul, Polynomial.aeval_C]
        · simp [Function.update_of_ne hji,
            Function.update_of_ne ((Fin.castLE_injective _).ne hji)]
      · rw [ih2 k hk, Function.update_of_ne (Ne.symm (hk i))]

/-- **Lemma 2.2** (`recycled-passive-composition` of `arXiv:2609.18692`):
If `f ∈ RP_K^pass(r, t)` and `g ∈ RP_K^pass(s, u)` with `b_f` and `b_g` basic instructions,
then `f.comp g ∈ RP_K^pass(max r (s + 1), t * u)` using `b_f + t * b_g` basic instructions. -/
theorem recycled_passive_composition_poly {R : Type*} [CommRing R] {r s t u : ℕ}
    {f g : R[X]} {o_f : Fin r} {o_g : Fin s} {P_f : RegProg R r} {P_g : RegProg R s}
    (hpf : P_f.IsPassive o_f) (hpg : P_g.IsPassive o_g)
    (ht : P_f.inputCount ≤ t) (hu : P_g.inputCount ≤ u)
    (hcf : P_f.CleanlyComputesPoly o_f f) (hcg : P_g.CleanlyComputesPoly o_g g) :
    ∃ (o : Fin (max r (s + 1))) (P : RegProg R (max r (s + 1))),
      P.IsPassive o ∧
      P.inputCount ≤ t * u ∧
      P.basicCount = P_f.basicCount + P_f.inputCount * P_g.basicCount ∧
      P.CleanlyComputesPoly o (f.comp g) := by
  refine ⟨Fin.castLE (le_max_left r (s + 1)) o_f, composePassive o_f o_g P_f P_g,
    composePassive_isPassive hpf hpg, ?_, composePassive_basicCount o_f o_g P_f P_g, ?_⟩
  · rw [composePassive_inputCount]
    exact Nat.mul_le_mul ht hu
  · rw [RegProg.CleanlyComputesPoly, RegProg.evalPoly]
    obtain ⟨h1, h2⟩ := composePassive_evalA o_f o_g P_f P_g hpg hcg
      (MvPolynomial.C Polynomial.X : MvPolynomial (Fin (max r (s + 1))) R[X])
      (fun i => MvPolynomial.X i)
    funext k
    by_cases hk : ∃ j, Fin.castLE (le_max_left r (s + 1)) j = k
    · rcases hk with ⟨j, rfl⟩
      have hj := congr_fun h1 j
      simp only [Function.comp_apply] at hj
      rw [hj, hcf.evalA_eq]
      by_cases hjo : j = o_f
      · subst hjo
        simp only [Function.update_self]
        rw [aeval_C_eq_C_comp, Polynomial.comp_X, aeval_C_eq_C_comp]
        rfl
      · simp [Function.update_of_ne hjo, Function.update_of_ne ((Fin.castLE_injective _).ne hjo)]
    · push Not at hk
      rw [h2 k hk, Function.update_of_ne (Ne.symm (hk o_f))]

/-- Complexity-class form of **Lemma 2.2** (`recycled-passive-composition`):
`f ∈ RP_K^pass(r, t)` and `g ∈ RP_K^pass(s, u)` imply
`f.comp g ∈ RP_K^pass(max r (s + 1), t * u)` over any infinite field `K`. -/
theorem recycled_passive_composition {K : Type*} [Field K] [Infinite K] {r s t u : ℕ}
    {f g : K[X]} (hf : InRPPass K r t f) (hg : InRPPass K s u g) :
    InRPPass K (max r (s + 1)) (t * u) (f.comp g) := by
  rcases inRPPass_iff_inRPPassPoly.mp hf with ⟨o_f, P_f, hpf, ht, hcf⟩
  rcases inRPPass_iff_inRPPassPoly.mp hg with ⟨o_g, P_g, hpg, hu, hcg⟩
  obtain ⟨o, P, hp, hcnt, _, hc⟩ := recycled_passive_composition_poly hpf hpg ht hu hcf hcg
  exact ⟨o, P, hp, hcnt, hc.cleanlyComputes⟩

/-! ### Finite-difference two-register powering program (Cook–Mertz interpolation) -/

private theorem finite_diff_step (n : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (n + 2), (-1 : ℤ) ^ (n + 1 - k) * ((n + 1).choose k : ℤ) * f k =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (f (k + 1) - f k) := by
  have hsplit : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (f (k + 1) - f k) =
    (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * f (k + 1)) -
    (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * f k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_range_succ (f := fun k => (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * f (k + 1)),
    Finset.sum_range_succ' (f := fun k => (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * f k)]
  simp only [tsub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.choose_zero_right]
  have hmid :
      ∑ x ∈ Finset.range n,
        (-1 : ℤ) ^ (n + 1 - (x + 1)) * ((n + 1).choose (x + 1) : ℤ) * f (x + 1) =
      (∑ x ∈ Finset.range n, (-1 : ℤ) ^ (n - x) * (n.choose x : ℤ) * f (x + 1)) -
      (∑ x ∈ Finset.range n, (-1 : ℤ) ^ (n - (x + 1)) * (n.choose (x + 1) : ℤ) * f (x + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxn : x < n := Finset.mem_range.mp hx
    have hsub1 : n + 1 - (x + 1) = n - x := by omega
    have hsub2 : n - x = (n - (x + 1)) + 1 := by omega
    rw [hsub1, Nat.choose_succ_succ, Nat.cast_add, hsub2, pow_succ]
    ring
  rw [hmid]
  ring

private theorem finite_diff_int_pow :
    ∀ (n m : ℕ) (a : ℤ), m ≤ n →
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (a + k : ℤ) ^ m =
        if m = n then (n.factorial : ℤ) else 0 := by
  intro n
  induction n with
  | zero =>
    intro m a hm
    obtain rfl : m = 0 := by omega
    simp
  | succ n ih =>
    intro m a hm
    rw [finite_diff_step n (fun k => (a + k : ℤ) ^ m)]
    have hexp1 : ∀ k : ℕ,
        (a + ↑(k + 1) : ℤ) ^ m - (a + k : ℤ) ^ m =
          ∑ j ∈ Finset.range m, (m.choose j : ℤ) * (a + k : ℤ) ^ j := by
      intro k
      have h1 : (a + ↑(k + 1) : ℤ) = (a + k : ℤ) + 1 := by push_cast; ring
      rw [h1, add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hswap :
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((a + ↑(k + 1) : ℤ) ^ m - (a + k : ℤ) ^ m) =
        ∑ j ∈ Finset.range m, (m.choose j : ℤ) *
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (a + k : ℤ) ^ j) := by
      conv_lhs => arg 2; ext k; rw [hexp1 k, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hswap]
    split_ifs with hmn
    · subst hmn
      rw [Finset.sum_range_succ]
      have hzero : ∑ j ∈ Finset.range n, ((n + 1).choose j : ℤ) *
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (a + k : ℤ) ^ j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjn : j < n := Finset.mem_range.mp hj
        rw [ih j a hjn.le, ite_eq_right (ne_of_lt hjn), mul_zero]
      rw [hzero, zero_add, ih n a le_rfl, ite_eq_left rfl, Nat.choose_succ_self_right,
        Nat.factorial_succ]
      push_cast; ring
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hjn : j < n := by omega
      rw [ih j a hjn.le, ite_eq_right (ne_of_lt hjn), mul_zero]

/-- Helper lemma: over any commutative ring `R`, the `d`-th forward difference of `(u + k * x)^d`
equals `d! * x^d`. -/
theorem finite_diff_pow {R : Type*} [CommRing R] (d : ℕ) (u x : R) :
    ∑ k ∈ Finset.range (d + 1), (-1 : R) ^ (d - k) * (d.choose k : R) * (u + (k : R) * x) ^ d =
      (d.factorial : R) * x ^ d := by
  have hexp : ∀ k ∈ Finset.range (d + 1),
      (u + (k : R) * x) ^ d =
        ∑ j ∈ Finset.range (d + 1), (d.choose j : R) * ((k : R) * x) ^ j * u ^ (d - j) := by
    intro k _
    rw [add_comm u, add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc
    ∑ k ∈ Finset.range (d + 1), (-1 : R) ^ (d - k) * (d.choose k : R) * (u + (k : R) * x) ^ d
      = ∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
          (-1 : R) ^ (d - k) * (d.choose k : R) *
            ((d.choose j : R) * ((k : R) * x) ^ j * u ^ (d - j)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hexp k hk, Finset.mul_sum]
    _ = ∑ j ∈ Finset.range (d + 1),
          (d.choose j : R) * x ^ j * u ^ (d - j) *
            (∑ k ∈ Finset.range (d + 1), (-1 : R) ^ (d - k) * (d.choose k : R) * (k : R) ^ j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
    _ = (d.factorial : R) * x ^ d := by
          have hR : ∀ j ≤ d,
              ∑ k ∈ Finset.range (d + 1),
                (-1 : R) ^ (d - k) * (d.choose k : R) * (k : R) ^ j =
              if j = d then (d.factorial : R) else 0 := by
            intro j hj
            have h := congrArg (Int.cast (R := R)) (finite_diff_int_pow d j 0 hj)
            simp only [zero_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
              Int.cast_one, Int.cast_natCast] at h
            rw [h]
            split_ifs <;> simp
          rw [Finset.sum_range_succ]
          have hzero : ∑ j ∈ Finset.range d,
              (d.choose j : R) * x ^ j * u ^ (d - j) *
                (∑ k ∈ Finset.range (d + 1),
                  (-1 : R) ^ (d - k) * (d.choose k : R) * (k : R) ^ j) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjd : j < d := Finset.mem_range.mp hj
            rw [hR j hjd.le, ite_eq_right (ne_of_lt hjd), mul_zero]
          rw [hzero, zero_add, hR d le_rfl, ite_eq_left rfl]
          simp [mul_comm]

/-- Helper step loop for the two-register finite-difference program (`U = 0`, `O = 1`):
performs `O ← O + c_k * U^d; U ← U + x` for `k = 0, …, m - 1`. -/
private noncomputable def fdLoop (K : Type*) [Field K] (d : ℕ) : ℕ → RegProg K 2
  | 0 => []
  | m + 1 =>
    fdLoop K d m ++
    [ .basic 1 (MvPolynomial.C (((-1 : K) ^ (d - m) * (d.choose m : K)) / (d.factorial : K)) *
        (MvPolynomial.X 0) ^ d) (by
          intro hm
          have h1 := MvPolynomial.vars_mul _ _ hm
          simp only [MvPolynomial.vars_C, Finset.empty_union] at h1
          have h2 := MvPolynomial.vars_pow _ _ h1
          simp at h2),
      .input 0 1 ]

private theorem fdLoop_isPassive (K : Type*) [Field K] (d m : ℕ) :
    (fdLoop K d m).IsPassive 1 := by
  induction m with
  | zero => intro _ h; cases h
  | succ m ih =>
    intro instr hmem
    simp only [fdLoop, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | rfl | rfl
    · exact ih instr h1
    · simp only [RegInstr.IsPassive]
      intro hm
      have h1 := MvPolynomial.vars_mul _ _ hm
      simp only [MvPolynomial.vars_C, Finset.empty_union] at h1
      have h2 := MvPolynomial.vars_pow _ _ h1
      simp at h2
    · trivial

private theorem fdLoop_inputCount (K : Type*) [Field K] (d m : ℕ) :
    RegProg.inputCount (fdLoop K d m) = m := by
  induction m with
  | zero => simp [fdLoop]
  | succ m ih => simp [fdLoop, ih]

private theorem fdLoop_evalA {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (d m : ℕ) (x : A) (s : Fin 2 → A) :
    RegProg.evalA (fdLoop K d m) x s =
      ![s 0 + (m : A) * x,
        s 1 + ∑ k ∈ Finset.range m,
          algebraMap K A (((-1 : K) ^ (d - k) * (d.choose k : K)) / (d.factorial : K)) *
            (s 0 + (k : A) * x) ^ d] := by
  induction m with
  | zero =>
    ext j
    fin_cases j <;> simp [fdLoop]
  | succ m ih =>
    simp only [fdLoop, RegProg.evalA_append, ih, RegProg.evalA_cons, RegProg.evalA_nil,
      RegInstr.evalA]
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Function.update_self, Function.update_of_ne
        (show (0 : Fin 2) ≠ 1 by decide), Matrix.cons_val_zero, map_one, one_mul, Nat.cast_add,
        Nat.cast_one]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
        Function.update_self, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
        MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X, Finset.sum_range_succ]
      ring

/-- Two-register passive program computing `x^d` with `d + 1` input accesses (for `d ≥ 1`)
over any field `K` where `(d! : K) ≠ 0`. -/
noncomputable def twoRegPowerProg (K : Type*) [Field K] (d : ℕ) : RegProg K 2 :=
  if d = 0 then
    [.basic 1 1 (by simp)]
  else
    fdLoop K d d ++
    [ .basic 1 (MvPolynomial.C ((d.factorial : K)⁻¹) * (MvPolynomial.X 0) ^ d) (by
        intro hm
        have h1 := MvPolynomial.vars_mul _ _ hm
        simp only [MvPolynomial.vars_C, Finset.empty_union] at h1
        have h2 := MvPolynomial.vars_pow _ _ h1
        simp at h2),
      .input 0 (-(d : K)) ]

theorem twoRegPowerProg_isPassive (K : Type*) [Field K] (d : ℕ) :
    (twoRegPowerProg K d).IsPassive 1 := by
  unfold twoRegPowerProg
  split_ifs with hd
  · intro instr hmem
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp [RegInstr.IsPassive]
  · intro instr hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | rfl | rfl
    · exact fdLoop_isPassive K d d instr h1
    · simp only [RegInstr.IsPassive]
      intro hm
      have h1 := MvPolynomial.vars_mul _ _ hm
      simp only [MvPolynomial.vars_C, Finset.empty_union] at h1
      have h2 := MvPolynomial.vars_pow _ _ h1
      simp at h2
    · trivial

theorem twoRegPowerProg_inputCount (K : Type*) [Field K] (d : ℕ) :
    RegProg.inputCount (twoRegPowerProg K d) = if d = 0 then 0 else d + 1 := by
  unfold twoRegPowerProg
  split_ifs with hd
  · simp
  · rw [RegProg.inputCount_append, fdLoop_inputCount]
    simp

theorem twoRegPowerProg_clean {K : Type*} [Field K] {d : ℕ}
    (hfac : (d.factorial : K) ≠ 0) :
    (twoRegPowerProg K d).CleanlyComputesPoly 1 (Polynomial.X ^ d) := by
  unfold twoRegPowerProg
  split_ifs with hd
  · subst hd
    rw [RegProg.CleanlyComputesPoly, RegProg.evalPoly]
    ext j
    fin_cases j
    · simp [RegInstr.evalA]
    · simp [RegInstr.evalA]
  · rw [RegProg.CleanlyComputesPoly, RegProg.evalPoly, RegProg.evalA_append, fdLoop_evalA]
    simp only [RegProg.evalA_cons, RegProg.evalA_nil, RegInstr.evalA]
    funext j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Function.update_self,
        Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.cons_val_zero, map_neg,
        map_natCast]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
        Function.update_self, Matrix.cons_val_one, map_mul, MvPolynomial.aeval_C]
      rw [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      have hsum :
          (∑ k ∈ Finset.range d,
            algebraMap K (MvPolynomial (Fin 2) K[X])
              ((-1 : K) ^ (d - k) * (d.choose k : K) / (d.factorial : K)) *
              (MvPolynomial.X 0 + (k : MvPolynomial (Fin 2) K[X]) * MvPolynomial.C Polynomial.X)
                ^ d) +
          algebraMap K (MvPolynomial (Fin 2) K[X]) (d.factorial : K)⁻¹ *
            (MvPolynomial.X 0 + (d : MvPolynomial (Fin 2) K[X]) * MvPolynomial.C Polynomial.X)
              ^ d =
          MvPolynomial.C (Polynomial.X ^ d) := by
        have hcomb :
            (∑ k ∈ Finset.range d,
              algebraMap K (MvPolynomial (Fin 2) K[X])
                ((-1 : K) ^ (d - k) * (d.choose k : K) / (d.factorial : K)) *
                (MvPolynomial.X 0 + (k : MvPolynomial (Fin 2) K[X]) * MvPolynomial.C Polynomial.X)
                  ^ d) +
            algebraMap K (MvPolynomial (Fin 2) K[X]) (d.factorial : K)⁻¹ *
              (MvPolynomial.X 0 + (d : MvPolynomial (Fin 2) K[X]) * MvPolynomial.C Polynomial.X)
                ^ d =
            algebraMap K (MvPolynomial (Fin 2) K[X]) (d.factorial : K)⁻¹ *
              (∑ k ∈ Finset.range (d + 1),
                (-1 : MvPolynomial (Fin 2) K[X]) ^ (d - k) * (d.choose k : MvPolynomial (Fin 2)
                  K[X]) *
                  (MvPolynomial.X 0 + (k : MvPolynomial (Fin 2) K[X]) *
                    MvPolynomial.C Polynomial.X) ^ d) := by
          rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [div_eq_inv_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast]
            ring
          · simp
        rw [hcomb, finite_diff_pow]
        have hinv : algebraMap K (MvPolynomial (Fin 2) K[X]) (d.factorial : K)⁻¹ *
            (d.factorial : MvPolynomial (Fin 2) K[X]) = 1 := by
          rw [← map_natCast (algebraMap K (MvPolynomial (Fin 2) K[X])), ← map_mul,
            inv_mul_cancel₀ hfac, map_one]
        rw [← mul_assoc, hinv, one_mul, map_pow]
      dsimp only [Matrix.cons_val_zero]
      rw [add_assoc, hsum]

/-- Helper: in a field `K` of characteristic `0` or `> N`, `(N! : K) ≠ 0`. -/
theorem factorial_ne_zero_of_char {K : Type*} [Field K] {N : ℕ}
    (hchar : ringChar K = 0 ∨ N < ringChar K) : (N.factorial : K) ≠ 0 := by
  intro hzero
  have hdvd : ringChar K ∣ N.factorial := (ringChar.spec K N.factorial).mp hzero
  rcases hchar with h0 | hgt
  · rw [h0, zero_dvd_iff] at hdvd
    exact Nat.factorial_ne_zero N hdvd
  · have hp : Nat.Prime (ringChar K) := by
      rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0'
      · exact hp
      · omega
    have hle : ∀ n : ℕ, ringChar K ∣ n.factorial → ringChar K ≤ n := by
      intro n
      induction n with
      | zero => intro h; exact absurd (Nat.dvd_one.mp h) hp.ne_one
      | succ n ih =>
        intro h
        rw [Nat.factorial_succ] at h
        rcases hp.dvd_mul.mp h with h1 | h2
        · exact Nat.le_of_dvd (Nat.succ_pos n) h1
        · exact (ih h2).trans (Nat.le_succ n)
    have := hle N hdvd
    omega

/-- The finite-difference two-register program places `X^d` in `RP_K^pass(2, d + 1)` over any
field `K` of characteristic `0` or `> d`. -/
theorem finiteDiff_power_inRPPassPoly {K : Type*} [Field K] {d : ℕ}
    (hchar : ringChar K = 0 ∨ d < ringChar K) :
    InRPPassPoly K 2 (d + 1) (Polynomial.X ^ d) := by
  refine ⟨1, twoRegPowerProg K d, twoRegPowerProg_isPassive K d, ?_,
    twoRegPowerProg_clean (factorial_ne_zero_of_char hchar)⟩
  rw [twoRegPowerProg_inputCount]
  split_ifs <;> omega

/-- A single-register 1-call program computing `X` (for any `r ≥ 1`). -/
theorem X_inRPPassPoly {K : Type*} [CommRing K] {r : ℕ} (hr : 1 ≤ r) :
    InRPPassPoly K r 1 Polynomial.X := by
  refine ⟨⟨0, hr⟩, [.input ⟨0, hr⟩ 1], fun instr hm => ?_, by simp, ?_⟩
  · simp only [List.mem_singleton] at hm; subst hm; trivial
  · rw [RegProg.CleanlyComputesPoly, RegProg.evalPoly]
    ext j
    simp only [RegProg.evalA_cons, RegProg.evalA_nil, RegInstr.evalA, map_one, one_mul]

end Papers.arxiv_2609_18692
