module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.GCD

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Presburger Arithmetic and Constructive Cooper Quantifier Elimination

Formalization of first-order Presburger arithmetic over $\mathbb Z$, constructive Cooper
quantifier elimination (`cooperQE`), and effective eventual periodicity of one-variable Presburger
formulas (`exists_eventually_periodic_of_qf_oneVar`), supporting both Section 4.4 and Section
5.3 (`\eqref{rec:presburger}`) of
`chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`).

## Main declarations

- `Papers.arxiv_2610_13556.PresburgerFormula`: inductive syntax for Presburger formulas with `n`
  free integer variables, linear inequality atoms (`leAtom`), congruence/divisibility atoms
  (`dvdAtom`), Boolean connectives (`top`, `bot`, `not`, `and`, `or`), and quantifiers
  (`existsVar`, `forallVar`).
- `Papers.arxiv_2610_13556.PresburgerFormula.eval`,
  `Papers.arxiv_2610_13556.PresburgerFormula.IsQuantifierFree`: standard semantics over
  `Fin n → ℤ` and quantifier-free predicate.
- `Papers.arxiv_2610_13556.PresburgerFormula.cooperElimOne`,
  `Papers.arxiv_2610_13556.PresburgerFormula.cooperQE`,
  `Papers.arxiv_2610_13556.PresburgerFormula.cooperQE_isQuantifierFree`,
  `Papers.arxiv_2610_13556.PresburgerFormula.eval_cooperQE`: constructive Cooper quantifier
  elimination, quantifier-freeness of its output, and semantic equivalence.
- `Papers.arxiv_2610_13556.PresburgerFormula.exists_eventually_periodic_of_qf_oneVar`,
  `Papers.arxiv_2610_13556.PresburgerFormula.exists_eventually_periodic_of_oneVar`: effective
  eventual periodicity for one-variable Presburger formulas.

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`):
  - Section 4.4 (, lines 1232–1256): Presburger definability,
    constructive quantifier elimination, and eventual periodicity of 1-variable Presburger sets.
  - Section 5.3 (`\eqref{rec:presburger}`, lines 1525–1558): parameterized Presburger quantifier
    elimination leaving parameter variables free.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open Finset

/-! ### Syntax and semantics of Presburger arithmetic -/

/-- First-order Presburger formulas with `n` free integer variables. -/
inductive PresburgerFormula : ℕ → Type where
  | leAtom {n : ℕ} (c : Fin n → ℤ) (b : ℤ) : PresburgerFormula n
  | dvdAtom {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (c : Fin n → ℤ) (b : ℤ) : PresburgerFormula n
  | top {n : ℕ} : PresburgerFormula n
  | bot {n : ℕ} : PresburgerFormula n
  | not {n : ℕ} : PresburgerFormula n → PresburgerFormula n
  | and {n : ℕ} : PresburgerFormula n → PresburgerFormula n → PresburgerFormula n
  | or {n : ℕ} : PresburgerFormula n → PresburgerFormula n → PresburgerFormula n
  | existsVar {n : ℕ} : PresburgerFormula (n + 1) → PresburgerFormula n
  | forallVar {n : ℕ} : PresburgerFormula (n + 1) → PresburgerFormula n

namespace PresburgerFormula

/-- Semantics of a Presburger formula at an assignment `env : Fin n → ℤ`. -/
def eval {n : ℕ} : PresburgerFormula n → (Fin n → ℤ) → Prop
  | leAtom c b, env => ∑ i : Fin n, c i * env i ≤ b
  | dvdAtom m _ c b, env => (m : ℤ) ∣ ∑ i : Fin n, c i * env i - b
  | top, _ => True
  | bot, _ => False
  | not φ, env => ¬ eval φ env
  | and φ ψ, env => eval φ env ∧ eval ψ env
  | or φ ψ, env => eval φ env ∨ eval ψ env
  | existsVar φ, env => ∃ x : ℤ, eval φ (Fin.cons x env)
  | forallVar φ, env => ∀ x : ℤ, eval φ (Fin.cons x env)

@[simp]
lemma eval_leAtom {n : ℕ} (c : Fin n → ℤ) (b : ℤ) (env : Fin n → ℤ) :
    eval (leAtom c b) env ↔ ∑ i : Fin n, c i * env i ≤ b := Iff.rfl

@[simp]
lemma eval_dvdAtom {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (c : Fin n → ℤ) (b : ℤ) (env : Fin n → ℤ) :
    eval (dvdAtom m hm c b) env ↔ (m : ℤ) ∣ ∑ i : Fin n, c i * env i - b := Iff.rfl

@[simp]
lemma eval_top {n : ℕ} (env : Fin n → ℤ) : eval (@top n) env ↔ True := Iff.rfl

@[simp]
lemma eval_bot {n : ℕ} (env : Fin n → ℤ) : eval (@bot n) env ↔ False := Iff.rfl

@[simp]
lemma eval_not {n : ℕ} (φ : PresburgerFormula n) (env : Fin n → ℤ) :
    eval (not φ) env ↔ ¬ eval φ env := Iff.rfl

@[simp]
lemma eval_and {n : ℕ} (φ ψ : PresburgerFormula n) (env : Fin n → ℤ) :
    eval (and φ ψ) env ↔ eval φ env ∧ eval ψ env := Iff.rfl

@[simp]
lemma eval_or {n : ℕ} (φ ψ : PresburgerFormula n) (env : Fin n → ℤ) :
    eval (or φ ψ) env ↔ eval φ env ∨ eval ψ env := Iff.rfl

@[simp]
lemma eval_existsVar {n : ℕ} (φ : PresburgerFormula (n + 1)) (env : Fin n → ℤ) :
    eval (existsVar φ) env ↔ ∃ x : ℤ, eval φ (Fin.cons x env) := Iff.rfl

@[simp]
lemma eval_forallVar {n : ℕ} (φ : PresburgerFormula (n + 1)) (env : Fin n → ℤ) :
    eval (forallVar φ) env ↔ ∀ x : ℤ, eval φ (Fin.cons x env) := Iff.rfl

/-- Predicate holding when a formula contains no quantifiers. -/
def IsQuantifierFree {n : ℕ} : PresburgerFormula n → Prop
  | leAtom _ _ => True
  | dvdAtom _ _ _ _ => True
  | top => True
  | bot => True
  | not φ => IsQuantifierFree φ
  | and φ ψ => IsQuantifierFree φ ∧ IsQuantifierFree ψ
  | or φ ψ => IsQuantifierFree φ ∧ IsQuantifierFree ψ
  | existsVar _ => False
  | forallVar _ => False

/-- Derived implication `φ → ψ`. -/
def imp {n : ℕ} (φ ψ : PresburgerFormula n) : PresburgerFormula n := or (not φ) ψ

@[simp]
lemma eval_imp {n : ℕ} (φ ψ : PresburgerFormula n) (env : Fin n → ℤ) :
    eval (imp φ ψ) env ↔ (eval φ env → eval ψ env) := by simp [imp, imp_iff_not_or]

lemma isQuantifierFree_imp {n : ℕ} {φ ψ : PresburgerFormula n}
    (hφ : IsQuantifierFree φ) (hψ : IsQuantifierFree ψ) :
    IsQuantifierFree (imp φ ψ) := ⟨hφ, hψ⟩

/-- Derived biconditional `φ ↔ ψ`. -/
def iff {n : ℕ} (φ ψ : PresburgerFormula n) : PresburgerFormula n :=
  and (imp φ ψ) (imp ψ φ)

@[simp]
lemma eval_iff {n : ℕ} (φ ψ : PresburgerFormula n) (env : Fin n → ℤ) :
    eval (iff φ ψ) env ↔ (eval φ env ↔ eval ψ env) := by
  simp [iff, iff_iff_implies_and_implies]

/-- Linear equality atom `∑ i, c i * x i = b`. -/
def eqAtom {n : ℕ} (c : Fin n → ℤ) (b : ℤ) : PresburgerFormula n :=
  and (leAtom c b) (leAtom (-c) (-b))

@[simp]
lemma eval_eqAtom {n : ℕ} (c : Fin n → ℤ) (b : ℤ) (env : Fin n → ℤ) :
    eval (eqAtom c b) env ↔ ∑ i : Fin n, c i * env i = b := by
  simp only [eqAtom, eval_and, eval_leAtom, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  omega

lemma isQuantifierFree_eqAtom {n : ℕ} (c : Fin n → ℤ) (b : ℤ) :
    IsQuantifierFree (eqAtom c b) := ⟨trivial, trivial⟩

/-- Strict linear inequality atom `∑ i, c i * x i < b`. -/
def ltAtom {n : ℕ} (c : Fin n → ℤ) (b : ℤ) : PresburgerFormula n := leAtom c (b - 1)

@[simp]
lemma eval_ltAtom {n : ℕ} (c : Fin n → ℤ) (b : ℤ) (env : Fin n → ℤ) :
    eval (ltAtom c b) env ↔ ∑ i : Fin n, c i * env i < b := by
  simp only [ltAtom, eval_leAtom]; omega

/-- Lower linear inequality atom `b ≤ ∑ i, c i * x i`. -/
def geAtom {n : ℕ} (c : Fin n → ℤ) (b : ℤ) : PresburgerFormula n := leAtom (-c) (-b)

@[simp]
lemma eval_geAtom {n : ℕ} (c : Fin n → ℤ) (b : ℤ) (env : Fin n → ℤ) :
    eval (geAtom c b) env ↔ b ≤ ∑ i : Fin n, c i * env i := by
  simp only [geAtom, eval_leAtom, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; omega

lemma isQuantifierFree_geAtom {n : ℕ} (c : Fin n → ℤ) (b : ℤ) :
    IsQuantifierFree (geAtom c b) := trivial

/-- Finite conjunction over a list of Presburger formulas. -/
def conjList {n : ℕ} : List (PresburgerFormula n) → PresburgerFormula n
  | [] => top
  | φ :: fs => and φ (conjList fs)

@[simp]
lemma eval_conjList {n : ℕ} (fs : List (PresburgerFormula n)) (env : Fin n → ℤ) :
    eval (conjList fs) env ↔ ∀ φ ∈ fs, eval φ env := by
  induction fs with
  | nil => simp [conjList]
  | cons φ fs ih => simp [conjList, ih]

lemma isQuantifierFree_conjList {n : ℕ} {fs : List (PresburgerFormula n)}
    (hfs : ∀ φ ∈ fs, IsQuantifierFree φ) : IsQuantifierFree (conjList fs) := by
  induction fs with
  | nil => trivial
  | cons φ fs ih =>
    exact ⟨hfs φ List.mem_cons_self, ih fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem _ hψ)⟩

/-- Finite disjunction over a list of Presburger formulas. -/
def disjList {n : ℕ} : List (PresburgerFormula n) → PresburgerFormula n
  | [] => bot
  | φ :: fs => or φ (disjList fs)

@[simp]
lemma eval_disjList {n : ℕ} (fs : List (PresburgerFormula n)) (env : Fin n → ℤ) :
    eval (disjList fs) env ↔ ∃ φ ∈ fs, eval φ env := by
  induction fs with
  | nil => simp [disjList]
  | cons φ fs ih => simp [disjList, ih]

lemma isQuantifierFree_disjList {n : ℕ} {fs : List (PresburgerFormula n)}
    (hfs : ∀ φ ∈ fs, IsQuantifierFree φ) : IsQuantifierFree (disjList fs) := by
  induction fs with
  | nil => trivial
  | cons φ fs ih =>
    exact ⟨hfs φ List.mem_cons_self, ih fun ψ hψ ↦ hfs ψ (List.mem_cons_of_mem _ hψ)⟩

/-- Reindex free variables along `f : Fin n → Fin m`. -/
def reindex {n m : ℕ} (f : Fin n → Fin m) : PresburgerFormula n → PresburgerFormula m
  | leAtom c b => leAtom (fun j ↦ ∑ i ∈ univ.filter (fun i ↦ f i = j), c i) b
  | dvdAtom d hd c b => dvdAtom d hd (fun j ↦ ∑ i ∈ univ.filter (fun i ↦ f i = j), c i) b
  | top => top
  | bot => bot
  | not φ => not (reindex f φ)
  | and φ ψ => and (reindex f φ) (reindex f ψ)
  | or φ ψ => or (reindex f φ) (reindex f ψ)
  | existsVar φ => existsVar (reindex (Fin.cons 0 fun i ↦ (f i).succ) φ)
  | forallVar φ => forallVar (reindex (Fin.cons 0 fun i ↦ (f i).succ) φ)

private lemma sum_reindex_linear {n m : ℕ} (f : Fin n → Fin m) (c : Fin n → ℤ) (env : Fin m → ℤ) :
    (∑ j : Fin m, (∑ i ∈ univ.filter (fun i ↦ f i = j), c i) * env j) =
      ∑ i : Fin n, c i * env (f i) := by
  have h1 : ∀ j : Fin m, (∑ i ∈ univ.filter (fun i ↦ f i = j), c i) * env j =
      ∑ i ∈ univ.filter (fun i ↦ f i = j), c i * env (f i) := by
    intro j; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
  simp_rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) (fun i ↦ c i * env (f i))

@[simp]
lemma eval_reindex {n m : ℕ} (f : Fin n → Fin m) (φ : PresburgerFormula n) (env : Fin m → ℤ) :
    eval (reindex f φ) env ↔ eval φ (fun i ↦ env (f i)) := by
  induction φ generalizing m with
  | leAtom c b => simp [reindex, sum_reindex_linear]
  | dvdAtom d hd c b => simp [reindex, sum_reindex_linear]
  | top => simp [reindex]
  | bot => simp [reindex]
  | not φ ih => simp [reindex, ih]
  | and φ ψ ih₁ ih₂ => simp [reindex, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [reindex, ih₁, ih₂]
  | @existsVar n' φ ih =>
    simp only [reindex, eval_existsVar]
    refine exists_congr fun x ↦ ?_
    rw [ih]
    have hcons : (fun i : Fin (n' + 1) ↦
        (Fin.cons (α := fun _ ↦ ℤ) x env)
          ((Fin.cons (α := fun _ ↦ Fin (m + 1)) 0 fun j ↦ (f j).succ) i)) =
        Fin.cons (α := fun _ ↦ ℤ) x (fun j ↦ env (f j)) := by
      ext i; cases i using Fin.cases <;> simp
    rw [hcons]
  | @forallVar n' φ ih =>
    simp only [reindex, eval_forallVar]
    refine forall_congr' fun x ↦ ?_
    rw [ih]
    have hcons : (fun i : Fin (n' + 1) ↦
        (Fin.cons (α := fun _ ↦ ℤ) x env)
          ((Fin.cons (α := fun _ ↦ Fin (m + 1)) 0 fun j ↦ (f j).succ) i)) =
        Fin.cons (α := fun _ ↦ ℤ) x (fun j ↦ env (f j)) := by
      ext i; cases i using Fin.cases <;> simp
    rw [hcons]

lemma isQuantifierFree_reindex {n m : ℕ} (f : Fin n → Fin m) {φ : PresburgerFormula n}
    (hφ : IsQuantifierFree φ) : IsQuantifierFree (reindex f φ) := by
  induction φ generalizing m with
  | leAtom _ _ | dvdAtom _ _ _ _ | top | bot => trivial
  | not _ ih => exact ih f hφ
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ f hφ.1, ih₂ f hφ.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ f hφ.1, ih₂ f hφ.2⟩
  | existsVar _ | forallVar _ => exact False.elim hφ

/-! ### Positive negation normal form and Cooper transformation helpers -/

/-- List of nonzero residues `1, 2, ..., m - 1`. -/
def posRems (m : ℕ) : List ℕ :=
  (List.range (m - 1)).map fun k : ℕ ↦ k + 1

/-- Disjunction over nonzero residues `1 ≤ r < m` representing `m ∤ ∑ c_i x_i - b`. -/
def negDvdDisj {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (c : Fin n → ℤ) (b : ℤ) :
    PresburgerFormula n :=
  disjList ((posRems m).map fun r : ℕ ↦ dvdAtom m hm c (b + (r : ℤ)))

/-- Convert a quantifier-free formula into positive negation normal form (no `not`). -/
def toPosNNFAux {n : ℕ} : Bool → PresburgerFormula n → PresburgerFormula n
  | false, leAtom c b => leAtom c b
  | true, leAtom c b => leAtom (-c) (-b - 1)
  | false, dvdAtom m hm c b => dvdAtom m hm c b
  | true, dvdAtom m hm c b => negDvdDisj m hm c b
  | false, top => top
  | true, top => bot
  | false, bot => bot
  | true, bot => top
  | neg, not φ => toPosNNFAux (!neg) φ
  | false, and φ ψ => and (toPosNNFAux false φ) (toPosNNFAux false ψ)
  | true, and φ ψ => or (toPosNNFAux true φ) (toPosNNFAux true ψ)
  | false, or φ ψ => or (toPosNNFAux false φ) (toPosNNFAux false ψ)
  | true, or φ ψ => and (toPosNNFAux true φ) (toPosNNFAux true ψ)
  | _, existsVar _ => bot
  | _, forallVar _ => bot

/-- Positive negation normal form of `φ`. -/
def toPosNNF {n : ℕ} (φ : PresburgerFormula n) : PresburgerFormula n := toPosNNFAux false φ

/-- Least common multiple of all nonzero coefficients of variable `0`. -/
def headLcm : {m : ℕ} → PresburgerFormula m → ℕ
  | 0, _ => 1
  | _ + 1, leAtom c _ => if c 0 = 0 then 1 else (c 0).natAbs
  | _ + 1, dvdAtom _ _ c _ => if c 0 = 0 then 1 else (c 0).natAbs
  | _ + 1, top | _ + 1, bot | _ + 1, existsVar _ | _ + 1, forallVar _ => 1
  | _ + 1, not φ => headLcm φ
  | _ + 1, and φ ψ | _ + 1, or φ ψ => Nat.lcm (headLcm φ) (headLcm ψ)

/-- Normalize all nonzero coefficients of variable `0` to `±1` by substituting `y = L * x`. -/
def normUnitHead (L : ℕ) : {m : ℕ} → PresburgerFormula m → PresburgerFormula m
  | 0, φ => φ
  | _ + 1, leAtom c b =>
    if c 0 = 0 then leAtom c b
    else
      let q : ℤ := ((max 1 (L / (c 0).natAbs) : ℕ) : ℤ)
      let s : ℤ := if 0 < c 0 then 1 else -1
      leAtom (Fin.cons s fun i ↦ q * c i.succ) (q * b)
  | _ + 1, dvdAtom m hm c b =>
    if c 0 = 0 then dvdAtom m hm c b
    else
      let q : ℕ := max 1 (L / (c 0).natAbs)
      let s : ℤ := if 0 < c 0 then 1 else -1
      dvdAtom (q * m) (Nat.mul_pos (le_max_left 1 _) hm)
        (Fin.cons 1 fun i ↦ s * (q : ℤ) * c i.succ) (s * (q : ℤ) * b)
  | _ + 1, top => top
  | _ + 1, bot => bot
  | _ + 1, not _ => bot
  | _ + 1, and φ ψ => and (normUnitHead L φ) (normUnitHead L ψ)
  | _ + 1, or φ ψ => or (normUnitHead L φ) (normUnitHead L ψ)
  | _ + 1, existsVar _ => bot
  | _ + 1, forallVar _ => bot

/-- Least common multiple of all divisibility moduli in a formula. -/
def dvdLcm {n : ℕ} : PresburgerFormula n → ℕ
  | leAtom _ _ | top | bot | existsVar _ | forallVar _ => 1
  | dvdAtom m _ _ _ => m
  | not φ => dvdLcm φ
  | and φ ψ | or φ ψ => Nat.lcm (dvdLcm φ) (dvdLcm ψ)

/-- Minus-infinity projection: replaces `y ≤ u` with `⊤` and `ℓ ≤ y` with `⊥`. -/
def minusInf : {m : ℕ} → PresburgerFormula m → PresburgerFormula m
  | 0, φ => φ
  | _ + 1, leAtom c b =>
    if c 0 = 0 then leAtom c b
    else if 0 < c 0 then top else bot
  | _ + 1, dvdAtom m hm c b => dvdAtom m hm c b
  | _ + 1, top => top
  | _ + 1, bot => bot
  | _ + 1, not _ => bot
  | _ + 1, and φ ψ => and (minusInf φ) (minusInf ψ)
  | _ + 1, or φ ψ => or (minusInf φ) (minusInf ψ)
  | _ + 1, existsVar _ => bot
  | _ + 1, forallVar _ => bot

/-- Collect all lower-bound expressions `(t, b)` representing `∑ i, t i * env i + b ≤ y`. -/
def lowerBounds {n : ℕ} : PresburgerFormula (n + 1) → List ((Fin n → ℤ) × ℤ)
  | leAtom c b => if c 0 = -1 then [(fun i ↦ c i.succ, -b)] else []
  | and φ ψ | or φ ψ => lowerBounds φ ++ lowerBounds ψ
  | _ => []

/-- Collect all upper-bound expressions `(t, b)` representing `y ≤ ∑ i, t i * env i + b`. -/
def upperBounds {n : ℕ} : PresburgerFormula (n + 1) → List ((Fin n → ℤ) × ℤ)
  | leAtom c b => if c 0 = 1 then [(fun i ↦ -c i.succ, b)] else []
  | and φ ψ | or φ ψ => upperBounds φ ++ upperBounds ψ
  | _ => []

/-- Substitute `x_0 := ∑ i, t i * env i + b₀` into a quantifier-free formula over `Fin (n + 1)`. -/
def substZero : {n : ℕ} → (Fin n → ℤ) → ℤ → PresburgerFormula (n + 1) → PresburgerFormula n
  | _, t, b₀, leAtom c b => leAtom (fun i ↦ c 0 * t i + c i.succ) (b - c 0 * b₀)
  | _, t, b₀, dvdAtom m hm c b => dvdAtom m hm (fun i ↦ c 0 * t i + c i.succ) (b - c 0 * b₀)
  | _, _, _, top => top
  | _, _, _, bot => bot
  | _, t, b₀, not φ => not (substZero t b₀ φ)
  | _, t, b₀, and φ ψ => and (substZero t b₀ φ) (substZero t b₀ ψ)
  | _, t, b₀, or φ ψ => or (substZero t b₀ φ) (substZero t b₀ ψ)
  | _, _, _, existsVar _ | _, _, _, forallVar _ => bot

/-- Threshold above which all one-variable inequality atoms in `φ` stabilize. -/
def oneVarThreshold {n : ℕ} : PresburgerFormula n → ℕ
  | leAtom _ b => b.natAbs + 1
  | dvdAtom _ _ _ _ | top | bot | existsVar _ | forallVar _ => 1
  | not φ => oneVarThreshold φ
  | and φ ψ | or φ ψ => max (oneVarThreshold φ) (oneVarThreshold ψ)

private theorem succRec (P : ∀ {n : ℕ}, PresburgerFormula (n + 1) → Prop)
    (hle : ∀ {n} (c : Fin (n + 1) → ℤ) (b : ℤ), P (leAtom c b))
    (hdvd : ∀ {n} (m : ℕ) (hm : 1 ≤ m) (c : Fin (n + 1) → ℤ) (b : ℤ), P (dvdAtom m hm c b))
    (htop : ∀ {n}, P (@top (n + 1))) (hbot : ∀ {n}, P (@bot (n + 1)))
    (hnot : ∀ {n} (φ : PresburgerFormula (n + 1)), P φ → P (not φ))
    (hand : ∀ {n} (φ ψ : PresburgerFormula (n + 1)), P φ → P ψ → P (and φ ψ))
    (hor : ∀ {n} (φ ψ : PresburgerFormula (n + 1)), P φ → P ψ → P (or φ ψ))
    (hex : ∀ {n} (φ : PresburgerFormula (n + 2)), P (existsVar φ))
    (hall : ∀ {n} (φ : PresburgerFormula (n + 2)), P (forallVar φ))
    {n : ℕ} (φ : PresburgerFormula (n + 1)) : P φ := by
  have h : ∀ {m : ℕ} (ψ : PresburgerFormula m),
      match m with | 0 => True | _ + 1 => P ψ := by
    intro m ψ
    induction ψ with
    | @leAtom k c b => cases k with | zero => trivial | succ _ => exact hle c b
    | @dvdAtom k m' hm c b => cases k with | zero => trivial | succ _ => exact hdvd m' hm c b
    | @top k => cases k with | zero => trivial | succ _ => exact htop
    | @bot k => cases k with | zero => trivial | succ _ => exact hbot
    | @not k φ ih => cases k with | zero => trivial | succ _ => exact hnot φ ih
    | @and k φ ψ ih₁ ih₂ => cases k with | zero => trivial | succ _ => exact hand φ ψ ih₁ ih₂
    | @or k φ ψ ih₁ ih₂ => cases k with | zero => trivial | succ _ => exact hor φ ψ ih₁ ih₂
    | @existsVar k φ _ => cases k with | zero => trivial | succ _ => exact hex φ
    | @forallVar k φ _ => cases k with | zero => trivial | succ _ => exact hall φ
  exact h φ

lemma headLcm_pos {n : ℕ} (φ : PresburgerFormula (n + 1)) : 1 ≤ headLcm φ := by
  refine succRec (fun {k} ψ ↦ 1 ≤ headLcm ψ)
    (fun c _ ↦ ?_) (fun _ _ c _ ↦ ?_) le_rfl le_rfl (fun _ ih ↦ ih)
    (fun _ _ ih₁ ih₂ ↦ Nat.succ_le_of_lt (Nat.lcm_pos ih₁ ih₂))
    (fun _ _ ih₁ ih₂ ↦ Nat.succ_le_of_lt (Nat.lcm_pos ih₁ ih₂))
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) φ
  · dsimp [headLcm]; split_ifs with h0
    · exact le_rfl
    · exact Int.natAbs_pos.mpr h0
  · dsimp [headLcm]; split_ifs with h0
    · exact le_rfl
    · exact Int.natAbs_pos.mpr h0

section CooperProofs

private def IsPosNNF {n : ℕ} : PresburgerFormula n → Prop
  | leAtom _ _ | dvdAtom _ _ _ _ | top | bot => True
  | not _ | existsVar _ | forallVar _ => False
  | and φ ψ | or φ ψ => IsPosNNF φ ∧ IsPosNNF ψ

private lemma mem_posRems_iff (r m : ℕ) : r ∈ posRems m ↔ 1 ≤ r ∧ r < m := by
  simp only [posRems, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨r - 1, by omega, by omega⟩

private lemma isPosNNF_negDvdDisj {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (c : Fin n → ℤ) (b : ℤ) :
    IsPosNNF (negDvdDisj m hm c b) := by
  unfold negDvdDisj
  generalize posRems m = rs
  induction rs with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

private lemma not_dvd_iff_exists_pos_rem {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    ¬ ((m : ℤ) ∣ z) ↔ ∃ r ∈ posRems m, (m : ℤ) ∣ z - (r : ℤ) := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  constructor
  · intro hndvd
    have hrem_ne : z % (m : ℤ) ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
    have hrem_nonneg : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z hm_pos.ne'
    have hrem_lt : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z hm_pos
    let r : ℕ := (z % (m : ℤ)).toNat
    have hr_cast : (r : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hrem_nonneg
    refine ⟨r, (mem_posRems_iff r m).mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hr_cast]
    exact ⟨z / (m : ℤ), by linarith [Int.mul_ediv_add_emod z (m : ℤ)]⟩
  · rintro ⟨r, hr, hdvd⟩ hdvd0
    obtain ⟨hr1, hr2⟩ := (mem_posRems_iff r m).mp hr
    have hdvd_r : (m : ℤ) ∣ (r : ℤ) := by
      have hsub := dvd_sub hdvd0 hdvd; simpa using hsub
    have hle : (m : ℤ) ≤ (r : ℤ) := Int.le_of_dvd (by omega) hdvd_r
    omega

private lemma eval_negDvdDisj {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (c : Fin n → ℤ) (b : ℤ)
    (env : Fin n → ℤ) :
    eval (negDvdDisj m hm c b) env ↔ ¬ eval (dvdAtom m hm c b) env := by
  simp only [negDvdDisj, eval_disjList, List.mem_map, eval_dvdAtom]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hdvd⟩
    rw [not_dvd_iff_exists_pos_rem hm]
    exact ⟨r, hr, by simpa [sub_sub] using hdvd⟩
  · intro hndvd
    obtain ⟨r, hr, hdvd⟩ := (not_dvd_iff_exists_pos_rem hm _).mp hndvd
    exact ⟨dvdAtom m hm c (b + (r : ℤ)), ⟨r, hr, rfl⟩, by simpa [sub_sub] using hdvd⟩

private lemma isPosNNF_toPosNNFAux {n : ℕ} (neg : Bool) (φ : PresburgerFormula n) :
    IsPosNNF (toPosNNFAux neg φ) := by
  have h : ∀ (b : Bool), IsPosNNF (toPosNNFAux b φ) := by
    induction φ with
    | leAtom _ _ => intro b; cases b <;> trivial
    | dvdAtom m hm c b =>
      intro b'
      cases b' with
      | false => trivial
      | true => exact isPosNNF_negDvdDisj m hm c b
    | top | bot | existsVar _ | forallVar _ => intro b; cases b <;> trivial
    | not _ ih => intro b; cases b <;> exact ih _
    | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => intro b; cases b <;> exact ⟨ih₁ _, ih₂ _⟩
  exact h neg

private lemma eval_toPosNNFAux {n : ℕ} (neg : Bool) {φ : PresburgerFormula n}
    (hφ : IsQuantifierFree φ) (env : Fin n → ℤ) :
    eval (toPosNNFAux neg φ) env ↔ (if neg then ¬ eval φ env else eval φ env) := by
  induction φ generalizing neg with
  | leAtom c b =>
    cases neg
    · simp [toPosNNFAux]
    · simp only [toPosNNFAux, eval_leAtom, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
        ↓reduceIte]
      omega
  | dvdAtom m hm c b =>
    cases neg
    · simp [toPosNNFAux]
    · simpa [toPosNNFAux] using eval_negDvdDisj m hm c b env
  | top => cases neg <;> simp [toPosNNFAux]
  | bot => cases neg <;> simp [toPosNNFAux]
  | not _ ih => cases neg <;> simp [toPosNNFAux, ih false hφ, ih true hφ]
  | and _ _ ih₁ ih₂ =>
    cases neg
    · simp [toPosNNFAux, ih₁ false hφ.1, ih₂ false hφ.2]
    · simp only [toPosNNFAux, eval_or, ih₁ true hφ.1, ih₂ true hφ.2, ↓reduceIte, eval_and,
        not_and_or]
  | or _ _ ih₁ ih₂ =>
    cases neg
    · simp [toPosNNFAux, ih₁ false hφ.1, ih₂ false hφ.2]
    · simp [toPosNNFAux, ih₁ true hφ.1, ih₂ true hφ.2, not_or]
  | existsVar _ | forallVar _ => exact False.elim hφ

private def HasDvdHead (L : ℕ) : {m : ℕ} → PresburgerFormula m → Prop
  | 0, _ => True
  | _ + 1, leAtom c _ | _ + 1, dvdAtom _ _ c _ => c 0 ≠ 0 → (c 0).natAbs ∣ L
  | _ + 1, top | _ + 1, bot | _ + 1, existsVar _ | _ + 1, forallVar _ => True
  | _ + 1, not φ => HasDvdHead L φ
  | _ + 1, and φ ψ | _ + 1, or φ ψ => HasDvdHead L φ ∧ HasDvdHead L ψ

private lemma hasDvdHead_mono {n L₁ L₂ : ℕ} (hdvd : L₁ ∣ L₂)
    {φ : PresburgerFormula (n + 1)} (h : HasDvdHead L₁ φ) : HasDvdHead L₂ φ :=
  succRec (fun ψ ↦ HasDvdHead L₁ ψ → HasDvdHead L₂ ψ)
    (fun _ _ h hc0 ↦ dvd_trans (h hc0) hdvd) (fun _ _ _ _ h hc0 ↦ dvd_trans (h hc0) hdvd)
    (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ih h ↦ ih h)
    (fun _ _ ih₁ ih₂ h ↦ ⟨ih₁ h.1, ih₂ h.2⟩) (fun _ _ ih₁ ih₂ h ↦ ⟨ih₁ h.1, ih₂ h.2⟩)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) φ h

private lemma hasDvdHead_headLcm {n : ℕ} (φ : PresburgerFormula (n + 1)) :
    HasDvdHead (headLcm φ) φ :=
  succRec (fun ψ ↦ HasDvdHead (headLcm ψ) ψ)
    (fun c _ hc0 ↦ by simp [headLcm, hc0]) (fun _ _ c _ hc0 ↦ by simp [headLcm, hc0])
    trivial trivial (fun _ ih ↦ ih)
    (fun _ _ ih₁ ih₂ ↦ ⟨hasDvdHead_mono (Nat.dvd_lcm_left _ _) ih₁,
      hasDvdHead_mono (Nat.dvd_lcm_right _ _) ih₂⟩)
    (fun _ _ ih₁ ih₂ ↦ ⟨hasDvdHead_mono (Nat.dvd_lcm_left _ _) ih₁,
      hasDvdHead_mono (Nat.dvd_lcm_right _ _) ih₂⟩)
    (fun _ ↦ trivial) (fun _ ↦ trivial) φ

private def IsUnitHead : {m : ℕ} → PresburgerFormula m → Prop
  | 0, _ => True
  | _ + 1, leAtom c _ => c 0 = 0 ∨ c 0 = 1 ∨ c 0 = -1
  | _ + 1, dvdAtom _ _ c _ => c 0 = 0 ∨ c 0 = 1
  | _ + 1, top | _ + 1, bot => True
  | _ + 1, not _ | _ + 1, existsVar _ | _ + 1, forallVar _ => False
  | _ + 1, and φ ψ | _ + 1, or φ ψ => IsUnitHead φ ∧ IsUnitHead ψ

private lemma isUnitHead_normUnitHead {n : ℕ} (L : ℕ) (φ : PresburgerFormula (n + 1)) :
    IsUnitHead (normUnitHead L φ) := by
  refine succRec (fun ψ ↦ IsUnitHead (normUnitHead L ψ))
    (fun c _ ↦ ?_) (fun _ _ c _ ↦ ?_) trivial trivial (fun _ _ ↦ trivial)
    (fun _ _ ih₁ ih₂ ↦ ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ ↦ ⟨ih₁, ih₂⟩)
    (fun _ ↦ trivial) (fun _ ↦ trivial) φ
  · dsimp only [normUnitHead]
    by_cases h0 : c 0 = 0
    · simp [IsUnitHead, h0]
    · simp only [h0, ↓reduceIte, IsUnitHead, Fin.cons_zero]; split_ifs <;> simp
  · dsimp only [normUnitHead]
    by_cases h0 : c 0 = 0
    · simp [IsUnitHead, h0]
    · simp [IsUnitHead, h0]

private lemma mul_natAbs_sign_eq {a : ℤ} (ha : a ≠ 0) :
    (a.natAbs : ℤ) * (if 0 < a then (1 : ℤ) else -1) = a := by
  split_ifs with hpos
  · rw [Int.ofNat_natAbs_of_nonneg hpos.le, mul_one]
  · have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
    rw [Int.ofNat_natAbs_of_nonpos hneg.le]; ring

private lemma eval_normUnitHead {n L : ℕ} (hL : 1 ≤ L) {φ : PresburgerFormula (n + 1)}
    (hpos : IsPosNNF φ) (hdvd : HasDvdHead L φ) (x : ℤ) (env : Fin n → ℤ) :
    eval (normUnitHead L φ) (Fin.cons ((L : ℤ) * x) env) ↔ eval φ (Fin.cons x env) := by
  refine succRec (fun {k} ψ ↦ ∀ (env' : Fin k → ℤ), IsPosNNF ψ → HasDvdHead L ψ →
      (eval (normUnitHead L ψ) (Fin.cons ((L : ℤ) * x) env') ↔ eval ψ (Fin.cons x env')))
    (fun {k} c b env' _ hdvd' ↦ ?_) (fun {k} m' hm' c b env' _ hdvd' ↦ ?_)
    (fun _ _ _ ↦ by simp [normUnitHead]) (fun _ _ _ ↦ by simp [normUnitHead])
    (fun _ _ _ hp _ ↦ False.elim hp)
    (fun _ _ ih₁ ih₂ env' hp hd ↦ by simp [normUnitHead, ih₁ env' hp.1 hd.1, ih₂ env' hp.2 hd.2])
    (fun _ _ ih₁ ih₂ env' hp hd ↦ by simp [normUnitHead, ih₁ env' hp.1 hd.1, ih₂ env' hp.2 hd.2])
    (fun _ _ hp _ ↦ False.elim hp) (fun _ _ hp _ ↦ False.elim hp) φ env hpos hdvd
  · dsimp only [normUnitHead]
    by_cases h0 : c 0 = 0
    · simp [h0, eval_leAtom, Fin.sum_univ_succ]
    · simp only [h0, ↓reduceIte]
      have hdiv : (c 0).natAbs ∣ L := hdvd' h0
      have hq_pos : 1 ≤ L / (c 0).natAbs :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (Int.natAbs_pos.mpr h0)
      have hq_eq : max 1 (L / (c 0).natAbs) = L / (c 0).natAbs := max_eq_right hq_pos
      have hq_mul : ((L / (c 0).natAbs : ℕ) : ℤ) * ((c 0).natAbs : ℤ) = (L : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hdiv
      have hcoeff : (if 0 < c 0 then (1 : ℤ) else -1) * ((L : ℤ) * x) =
          ((L / (c 0).natAbs : ℕ) : ℤ) * (c 0 * x) := by
        calc (if 0 < c 0 then (1 : ℤ) else -1) * ((L : ℤ) * x)
            = (((L / (c 0).natAbs : ℕ) : ℤ) * ((c 0).natAbs : ℤ) *
                (if 0 < c 0 then (1 : ℤ) else -1)) * x := by rw [hq_mul]; ring
          _ = ((L / (c 0).natAbs : ℕ) : ℤ) *
                (((c 0).natAbs : ℤ) * (if 0 < c 0 then (1 : ℤ) else -1)) * x := by ring
          _ = ((L / (c 0).natAbs : ℕ) : ℤ) * (c 0 * x) := by rw [mul_natAbs_sign_eq h0]; ring
      simp only [eval_leAtom, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hq_eq, mul_assoc]
      rw [hcoeff, ← Finset.mul_sum, ← mul_add]
      exact mul_le_mul_iff_of_pos_left (Int.natCast_pos.mpr hq_pos)
  · dsimp only [normUnitHead]
    by_cases h0 : c 0 = 0
    · simp [h0, eval_dvdAtom, Fin.sum_univ_succ]
    · simp only [h0, ↓reduceIte]
      have hdiv : (c 0).natAbs ∣ L := hdvd' h0
      have hq_pos : 1 ≤ L / (c 0).natAbs :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (Int.natAbs_pos.mpr h0)
      have hq_eq : max 1 (L / (c 0).natAbs) = L / (c 0).natAbs := max_eq_right hq_pos
      have hq_mul : ((L / (c 0).natAbs : ℕ) : ℤ) * ((c 0).natAbs : ℤ) = (L : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hdiv
      have hq_zpos : (0 : ℤ) < ((L / (c 0).natAbs : ℕ) : ℤ) := Int.natCast_pos.mpr hq_pos
      let s : ℤ := if 0 < c 0 then 1 else -1
      have hs_sq : s * s = 1 := by dsimp [s]; split_ifs <;> rfl
      have hcoeff : 1 * ((L : ℤ) * x) = s * ((L / (c 0).natAbs : ℕ) : ℤ) * (c 0 * x) := by
        calc 1 * ((L : ℤ) * x)
            = (s * s) * (((L / (c 0).natAbs : ℕ) : ℤ) * ((c 0).natAbs : ℤ) * x) := by
                rw [hs_sq, hq_mul, one_mul]
          _ = s * ((L / (c 0).natAbs : ℕ) : ℤ) * (((c 0).natAbs : ℤ) * s * x) := by ring
          _ = s * ((L / (c 0).natAbs : ℕ) : ℤ) * (c 0 * x) := by rw [mul_natAbs_sign_eq h0]
      simp only [eval_dvdAtom, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hq_eq, Nat.cast_mul]
      change (((L / (c 0).natAbs : ℕ) : ℤ) * (m' : ℤ) ∣
          1 * ((L : ℤ) * x) + ∑ i : Fin k, s * ((L / (c 0).natAbs : ℕ) : ℤ) * c i.succ * env' i -
            s * ((L / (c 0).natAbs : ℕ) : ℤ) * b) ↔ _
      rw [hcoeff]
      have hfactor : s * ((L / (c 0).natAbs : ℕ) : ℤ) * (c 0 * x) +
          (∑ i : Fin k, s * ((L / (c 0).natAbs : ℕ) : ℤ) * c i.succ * env' i) -
          s * ((L / (c 0).natAbs : ℕ) : ℤ) * b =
          s * (((L / (c 0).natAbs : ℕ) : ℤ) *
            (c 0 * x + ∑ i : Fin k, c i.succ * env' i - b)) := by
        have hsum : (∑ i : Fin k, s * ((L / (c 0).natAbs : ℕ) : ℤ) * c i.succ * env' i) =
            s * ((L / (c 0).natAbs : ℕ) : ℤ) * ∑ i : Fin k, c i.succ * env' i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum]; ring
      rw [hfactor]
      have hdvd_s : ∀ z : ℤ,
          (((L / (c 0).natAbs : ℕ) : ℤ) * (m' : ℤ) ∣ s * z) ↔
          (((L / (c 0).natAbs : ℕ) : ℤ) * (m' : ℤ) ∣ z) := by
        intro z; dsimp [s]; split_ifs
        · simp
        · simp only [neg_one_mul]; exact dvd_neg
      rw [hdvd_s, mul_dvd_mul_iff_left hq_zpos.ne']

private lemma dvdLcm_pos {n : ℕ} (φ : PresburgerFormula n) : 1 ≤ dvdLcm φ := by
  induction φ with
  | leAtom _ _ | top | bot | existsVar _ | forallVar _ => exact le_rfl
  | dvdAtom _ hm _ _ => exact hm
  | not _ ih => exact ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact Nat.succ_le_of_lt (Nat.lcm_pos ih₁ ih₂)

private def HasDvdMod {n : ℕ} (D : ℕ) : PresburgerFormula n → Prop
  | leAtom _ _ | top | bot | existsVar _ | forallVar _ => True
  | dvdAtom m _ _ _ => m ∣ D
  | not φ => HasDvdMod D φ
  | and φ ψ | or φ ψ => HasDvdMod D φ ∧ HasDvdMod D ψ

private lemma hasDvdMod_mono {n D₁ D₂ : ℕ} (hdvd : D₁ ∣ D₂)
    {φ : PresburgerFormula n} (h : HasDvdMod D₁ φ) : HasDvdMod D₂ φ := by
  induction φ with
  | leAtom _ _ | top | bot | existsVar _ | forallVar _ => trivial
  | dvdAtom _ _ _ _ => exact dvd_trans h hdvd
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

private lemma hasDvdMod_dvdLcm {n : ℕ} (φ : PresburgerFormula n) : HasDvdMod (dvdLcm φ) φ := by
  induction φ with
  | leAtom _ _ | top | bot | existsVar _ | forallVar _ => trivial
  | dvdAtom _ _ _ _ => exact dvd_refl _
  | not _ ih => exact ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    exact ⟨hasDvdMod_mono (Nat.dvd_lcm_left _ _) ih₁,
      hasDvdMod_mono (Nat.dvd_lcm_right _ _) ih₂⟩

private def evalAffine {n : ℕ} (tb : (Fin n → ℤ) × ℤ) (env : Fin n → ℤ) : ℤ :=
  (∑ i : Fin n, tb.1 i * env i) + tb.2

private lemma minusInf_periodic {n D : ℕ} {φ : PresburgerFormula (n + 1)}
    (hu : IsUnitHead φ) (hmod : HasDvdMod D φ) (y q : ℤ) (env : Fin n → ℤ) :
    eval (minusInf φ) (Fin.cons (y + q * (D : ℤ)) env) ↔
      eval (minusInf φ) (Fin.cons y env) := by
  refine succRec (fun {k} ψ ↦ ∀ (env' : Fin k → ℤ), IsUnitHead ψ → HasDvdMod D ψ →
      (eval (minusInf ψ) (Fin.cons (y + q * (D : ℤ)) env') ↔
        eval (minusInf ψ) (Fin.cons y env')))
    (fun c _ env' _ _ ↦ by
      dsimp only [minusInf]
      by_cases h0 : c 0 = 0
      · simp [h0, eval_leAtom, Fin.sum_univ_succ]
      · simp only [h0, ↓reduceIte]; split_ifs <;> simp)
    (fun {k} m' _ c b env' _ hmod' ↦ by
      have hm_dvd : (m' : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.mpr hmod'
      simp only [minusInf, eval_dvdAtom, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hrew : c 0 * (y + q * (D : ℤ)) + (∑ i : Fin k, c i.succ * env' i) - b =
          (c 0 * y + (∑ i : Fin k, c i.succ * env' i) - b) + (D : ℤ) * (c 0 * q) := by ring
      rw [hrew]; exact dvd_add_left (dvd_mul_of_dvd_left hm_dvd _))
    (fun _ _ _ ↦ by simp [minusInf]) (fun _ _ _ ↦ by simp [minusInf])
    (fun _ _ _ _ _ ↦ by simp [minusInf])
    (fun _ _ ih₁ ih₂ env' hu' hm' ↦ by simp [minusInf, ih₁ env' hu'.1 hm'.1, ih₂ env' hu'.2 hm'.2])
    (fun _ _ ih₁ ih₂ env' hu' hm' ↦ by simp [minusInf, ih₁ env' hu'.1 hm'.1, ih₂ env' hu'.2 hm'.2])
    (fun _ _ _ _ ↦ by simp [minusInf]) (fun _ _ _ _ ↦ by simp [minusInf]) φ env hu hmod

private lemma eval_iff_minusInf_of_lt_bounds {n : ℕ} {φ : PresburgerFormula (n + 1)}
    (hu : IsUnitHead φ) (y : ℤ) (env : Fin n → ℤ)
    (hlo : ∀ tb ∈ lowerBounds φ, y < evalAffine tb env)
    (hup : ∀ tb ∈ upperBounds φ, y < evalAffine tb env) :
    eval φ (Fin.cons y env) ↔ eval (minusInf φ) (Fin.cons y env) := by
  refine succRec (fun {k} ψ ↦ ∀ (env' : Fin k → ℤ), IsUnitHead ψ →
      (∀ tb ∈ lowerBounds ψ, y < evalAffine tb env') →
      (∀ tb ∈ upperBounds ψ, y < evalAffine tb env') →
      (eval ψ (Fin.cons y env') ↔ eval (minusInf ψ) (Fin.cons y env')))
    (fun {k} c b env' hu' hlo' hup' ↦ ?_)
    (fun _ _ _ _ _ _ _ _ ↦ by simp [minusInf])
    (fun _ _ _ _ ↦ by simp [minusInf]) (fun _ _ _ _ ↦ by simp [minusInf])
    (fun _ _ _ hu' _ _ ↦ False.elim hu')
    (fun _ _ ih₁ ih₂ env' hu' hlo' hup' ↦ by
      simp only [lowerBounds, upperBounds, List.mem_append] at hlo' hup'
      simp [minusInf, ih₁ env' hu'.1 (fun t h ↦ hlo' t (.inl h)) (fun t h ↦ hup' t (.inl h)),
        ih₂ env' hu'.2 (fun t h ↦ hlo' t (.inr h)) (fun t h ↦ hup' t (.inr h))])
    (fun _ _ ih₁ ih₂ env' hu' hlo' hup' ↦ by
      simp only [lowerBounds, upperBounds, List.mem_append] at hlo' hup'
      simp [minusInf, ih₁ env' hu'.1 (fun t h ↦ hlo' t (.inl h)) (fun t h ↦ hup' t (.inl h)),
        ih₂ env' hu'.2 (fun t h ↦ hlo' t (.inr h)) (fun t h ↦ hup' t (.inr h))])
    (fun _ _ hu' _ _ ↦ False.elim hu') (fun _ _ hu' _ _ ↦ False.elim hu') φ env hu hlo hup
  rcases hu' with h0 | h1 | hm1
  · simp [minusInf, h0]
  · have hy := hup' (fun i : Fin k ↦ -c i.succ, b) (by simp [upperBounds, h1])
    simp only [evalAffine, neg_mul, Finset.sum_neg_distrib] at hy
    simp only [minusInf, h1, one_ne_zero, ↓reduceIte, zero_lt_one, eval_leAtom,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, eval_top, iff_true]
    omega
  · have hy := hlo' (fun i : Fin k ↦ c i.succ, -b) (by simp [lowerBounds, hm1])
    simp only [evalAffine] at hy
    simp only [minusInf, hm1, reduceCtorEq, ↓reduceIte, Left.neg_pos_iff,
      not_lt.mpr zero_le_one, eval_leAtom, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      neg_mul, one_mul, eval_bot, iff_false]
    omega

private lemma eval_sub_step_of_no_lowerBound {n D : ℕ} (hD : 1 ≤ D)
    {φ : PresburgerFormula (n + 1)} (hu : IsUnitHead φ) (hmod : HasDvdMod D φ)
    (y : ℤ) (env : Fin n → ℤ)
    (hno : ∀ tb ∈ lowerBounds φ, y - (D : ℤ) < evalAffine tb env → y < evalAffine tb env)
    (hy : eval φ (Fin.cons y env)) :
    eval φ (Fin.cons (y - (D : ℤ)) env) := by
  refine succRec (fun {k} ψ ↦ ∀ (env' : Fin k → ℤ), IsUnitHead ψ → HasDvdMod D ψ →
      (∀ tb ∈ lowerBounds ψ, y - (D : ℤ) < evalAffine tb env' → y < evalAffine tb env') →
      eval ψ (Fin.cons y env') → eval ψ (Fin.cons (y - (D : ℤ)) env'))
    (fun {k} c b env' hu' _ hno' hy' ↦ ?_)
    (fun {k} m' _ c b env' _ hmod' _ hy' ↦ by
      have hm_dvd : (m' : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.mpr hmod'
      simp only [eval_dvdAtom, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hy' ⊢
      have hrew : c 0 * (y - (D : ℤ)) + (∑ i : Fin k, c i.succ * env' i) - b =
          (c 0 * y + (∑ i : Fin k, c i.succ * env' i) - b) - (D : ℤ) * c 0 := by ring
      rw [hrew]; exact dvd_sub hy' (dvd_mul_of_dvd_left hm_dvd _))
    (fun _ _ _ _ hy' ↦ hy') (fun _ _ _ _ hy' ↦ hy') (fun _ _ _ hu' ↦ False.elim hu')
    (fun _ _ ih₁ ih₂ env' hu' hm' hno' hy' ↦ by
      simp only [lowerBounds, List.mem_append] at hno'
      exact ⟨ih₁ env' hu'.1 hm'.1 (fun t h ↦ hno' t (.inl h)) hy'.1,
        ih₂ env' hu'.2 hm'.2 (fun t h ↦ hno' t (.inr h)) hy'.2⟩)
    (fun _ _ ih₁ ih₂ env' hu' hm' hno' hy' ↦ by
      simp only [lowerBounds, List.mem_append] at hno'
      rcases hy' with hy₁ | hy₂
      · exact .inl (ih₁ env' hu'.1 hm'.1 (fun t h ↦ hno' t (.inl h)) hy₁)
      · exact .inr (ih₂ env' hu'.2 hm'.2 (fun t h ↦ hno' t (.inr h)) hy₂))
    (fun _ _ hu' ↦ False.elim hu') (fun _ _ hu' ↦ False.elim hu') φ env hu hmod hno hy
  rcases hu' with h0 | h1 | hm1
  · simp only [eval_leAtom, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h0, zero_mul,
      zero_add] at hy' ⊢; exact hy'
  · simp only [eval_leAtom, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h1, one_mul] at hy' ⊢
    have hD_pos : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD; omega
  · have hmem : (fun i : Fin k ↦ c i.succ, -b) ∈ lowerBounds (leAtom c b) := by
      simp [lowerBounds, hm1]
    simp only [eval_leAtom, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hm1, neg_mul,
      one_mul] at hy' ⊢
    by_contra hnot
    have h2' := hno' _ hmem (by dsimp [evalAffine]; omega)
    dsimp [evalAffine] at h2'; omega

private lemma exists_lt_all_list (xs : List ℤ) : ∃ B : ℤ, ∀ x ∈ xs, B < x := by
  induction xs with
  | nil => exact ⟨0, fun _ h ↦ by cases h⟩
  | cons a xs ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨min (a - 1) B, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with hxa | hx
    · rw [hxa]; have : min (a - 1) B ≤ a - 1 := min_le_left _ _; omega
    · exact lt_of_le_of_lt (min_le_right _ _) (hB x hx)

private lemma exists_max_le_list (xs : List ℤ) (y : ℤ) (hex : ∃ x ∈ xs, x ≤ y) :
    ∃ x₀ ∈ xs, x₀ ≤ y ∧ ∀ x ∈ xs, x ≤ y → x ≤ x₀ := by
  induction xs with
  | nil => obtain ⟨_, h, _⟩ := hex; cases h
  | cons a xs ih =>
    by_cases hxs : ∃ x ∈ xs, x ≤ y
    · obtain ⟨x₀, hx₀_mem, hx₀_le, hx₀_max⟩ := ih hxs
      by_cases ha : a ≤ y
      · by_cases hax₀ : a ≤ x₀
        · refine ⟨x₀, List.mem_cons_of_mem _ hx₀_mem, hx₀_le, fun x hx hxy ↦ ?_⟩
          rcases List.mem_cons.mp hx with hxa | hx
          · rw [hxa]; exact hax₀
          · exact hx₀_max x hx hxy
        · refine ⟨a, List.mem_cons_self, ha, fun x hx hxy ↦ ?_⟩
          rcases List.mem_cons.mp hx with hxa | hx
          · rw [hxa]
          · exact le_trans (hx₀_max x hx hxy) (le_of_not_ge hax₀)
      · refine ⟨x₀, List.mem_cons_of_mem _ hx₀_mem, hx₀_le, fun x hx hxy ↦ ?_⟩
        rcases List.mem_cons.mp hx with hxa | hx
        · rw [hxa] at hxy; exact False.elim (ha hxy)
        · exact hx₀_max x hx hxy
    · obtain ⟨x, hx, hxy⟩ := hex
      rcases List.mem_cons.mp hx with hxa | hx
      · rw [hxa] at hxy
        refine ⟨a, List.mem_cons_self, hxy, fun z hz hzy ↦ ?_⟩
        rcases List.mem_cons.mp hz with hza | hz
        · rw [hza]
        · exact False.elim (hxs ⟨z, hz, hzy⟩)
      · exact False.elim (hxs ⟨x, hx, hxy⟩)

private lemma cooper_test_set_iff {n D : ℕ} (hD : 1 ≤ D)
    {φ : PresburgerFormula (n + 1)} (hu : IsUnitHead φ) (hmod : HasDvdMod D φ)
    (env : Fin n → ℤ) :
    (∃ y : ℤ, eval φ (Fin.cons y env)) ↔
      (∃ r ∈ List.range D, eval (minusInf φ) (Fin.cons (r : ℤ) env)) ∨
      (∃ tb ∈ lowerBounds φ, ∃ r ∈ List.range D,
        eval φ (Fin.cons (evalAffine tb env + (r : ℤ)) env)) := by
  have hD_pos : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD
  let vals : List ℤ := (lowerBounds φ ++ upperBounds φ).map (fun tb ↦ evalAffine tb env)
  obtain ⟨B, hB⟩ := exists_lt_all_list vals
  have hB_lo : ∀ tb ∈ lowerBounds φ, B < evalAffine tb env := fun tb h ↦
    hB _ (List.mem_map.mpr ⟨tb, List.mem_append_left _ h, rfl⟩)
  have hB_up : ∀ tb ∈ upperBounds φ, B < evalAffine tb env := fun tb h ↦
    hB _ (List.mem_map.mpr ⟨tb, List.mem_append_right _ h, rfl⟩)
  constructor
  · rintro ⟨y, hy⟩
    by_cases hex_lo : ∃ tb ∈ lowerBounds φ, evalAffine tb env ≤ y
    · right
      let loVals : List ℤ := (lowerBounds φ).map (fun tb ↦ evalAffine tb env)
      have hex_val : ∃ v ∈ loVals, v ≤ y := by
        obtain ⟨tb, htb, hle⟩ := hex_lo
        exact ⟨evalAffine tb env, List.mem_map.mpr ⟨tb, htb, rfl⟩, hle⟩
      obtain ⟨v₀, hv₀_mem, hv₀_le, hv₀_max⟩ := exists_max_le_list loVals y hex_val
      obtain ⟨tb₀, htb₀, hv₀_eq⟩ := List.mem_map.mp hv₀_mem
      let q : ℕ := ((y - v₀) / (D : ℤ)).toNat
      let r : ℕ := ((y - v₀) % (D : ℤ)).toNat
      have hr_cast : (r : ℤ) = (y - v₀) % (D : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hD_pos.ne')
      have hq_cast : (q : ℤ) = (y - v₀) / (D : ℤ) :=
        Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr hv₀_le) hD_pos.le)
      have hr_mem : r ∈ List.range D := by
        rw [List.mem_range]; have hlt := Int.emod_lt_of_pos (y - v₀) hD_pos; omega
      have hy_decomp : y = v₀ + (r : ℤ) + (q : ℤ) * (D : ℤ) := by
        have hdm := Int.mul_ediv_add_emod (y - v₀) (D : ℤ)
        rw [mul_comm, ← hq_cast, ← hr_cast] at hdm; linarith
      have hstep_down : ∀ s : ℕ, s ≤ q →
          eval φ (Fin.cons (v₀ + (r : ℤ) + ((q - s : ℕ) : ℤ) * (D : ℤ)) env) := by
        intro s
        induction s with
        | zero => intro _; rw [Nat.sub_zero, ← hy_decomp]; exact hy
        | succ s ih =>
          intro hs
          have hsub_eq : (v₀ + (r : ℤ) + ((q - s : ℕ) : ℤ) * (D : ℤ)) - (D : ℤ) =
              v₀ + (r : ℤ) + ((q - (s + 1) : ℕ) : ℤ) * (D : ℤ) := by
            have hcast : ((q - s : ℕ) : ℤ) = ((q - (s + 1) : ℕ) : ℤ) + 1 := by omega
            rw [hcast]; ring
          rw [← hsub_eq]
          refine eval_sub_step_of_no_lowerBound hD hu hmod _ env
            (fun tb htb hgt ↦ ?_) (ih (by omega))
          by_contra hnot
          have hle_step : evalAffine tb env ≤
              v₀ + (r : ℤ) + ((q - s : ℕ) : ℤ) * (D : ℤ) := not_lt.mp hnot
          have hstep_le_y : v₀ + (r : ℤ) + ((q - s : ℕ) : ℤ) * (D : ℤ) ≤ y := by
            have hle_q : ((q - s : ℕ) : ℤ) * (D : ℤ) ≤ (q : ℤ) * (D : ℤ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le q s) hD_pos.le
            linarith [hy_decomp]
          have hle_v₀ := hv₀_max _ (List.mem_map.mpr ⟨tb, htb, rfl⟩) (hle_step.trans hstep_le_y)
          have hge_v₀ : v₀ ≤ (v₀ + (r : ℤ) + ((q - s : ℕ) : ℤ) * (D : ℤ)) - (D : ℤ) := by
            have h1 : (1 : ℤ) ≤ ((q - s : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ q - s by omega)
            have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
            nlinarith
          exact not_lt_of_ge (hle_v₀.trans hge_v₀) hgt
      have h0 := hstep_down q le_rfl
      rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, ← hv₀_eq] at h0
      exact ⟨tb₀, htb₀, r, hr_mem, h0⟩
    · left
      push Not at hex_lo
      have hdown : ∀ q : ℕ, eval φ (Fin.cons (y - (q : ℤ) * (D : ℤ)) env) := by
        intro q
        induction q with
        | zero => simpa using hy
        | succ q ih =>
          have hsub_eq : (y - (q : ℤ) * (D : ℤ)) - (D : ℤ) = y - ((q + 1 : ℕ) : ℤ) * (D : ℤ) := by
            push_cast; ring
          rw [← hsub_eq]
          refine eval_sub_step_of_no_lowerBound hD hu hmod _ env (fun tb htb _ ↦ ?_) ih
          have h1 := hex_lo tb htb
          have h2 : (0 : ℤ) ≤ (q : ℤ) * (D : ℤ) := mul_nonneg (Int.natCast_nonneg _) hD_pos.le
          linarith
      let q : ℕ := (max 0 (y - B) + 1).toNat
      let y' : ℤ := y - (q : ℤ) * (D : ℤ)
      have hy'_lt_B : y' < B := by
        have h1 : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
        have hq_ge : y - B < (q : ℤ) := by omega
        dsimp [y']; nlinarith
      have hy'_minf : eval (minusInf φ) (Fin.cons y' env) :=
        (eval_iff_minusInf_of_lt_bounds hu y' env
          (fun tb h ↦ lt_trans hy'_lt_B (hB_lo tb h))
          (fun tb h ↦ lt_trans hy'_lt_B (hB_up tb h))).mp (hdown q)
      let r : ℕ := (y' % (D : ℤ)).toNat
      have hr_cast : (r : ℤ) = y' % (D : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hD_pos.ne')
      have hr_mem : r ∈ List.range D := by
        rw [List.mem_range]; have hlt := Int.emod_lt_of_pos y' hD_pos; omega
      have hy'_decomp : y' = (r : ℤ) + (y' / (D : ℤ)) * (D : ℤ) := by
        have hdm := Int.mul_ediv_add_emod y' (D : ℤ)
        rw [mul_comm, ← hr_cast] at hdm; linarith
      rw [hy'_decomp] at hy'_minf
      exact ⟨r, hr_mem, (minusInf_periodic hu hmod (r : ℤ) (y' / (D : ℤ)) env).mp hy'_minf⟩
  · rintro (⟨r, _, hr⟩ | ⟨tb, _, r, _, htb⟩)
    · let q : ℕ := (max 0 ((r : ℤ) - B) + 1).toNat
      let y' : ℤ := (r : ℤ) + (-(q : ℤ)) * (D : ℤ)
      have hy'_lt_B : y' < B := by
        have h1 : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
        have hq_ge : (r : ℤ) - B < (q : ℤ) := by omega
        dsimp [y']; nlinarith
      have hy'_minf : eval (minusInf φ) (Fin.cons y' env) :=
        (minusInf_periodic hu hmod (r : ℤ) (-(q : ℤ)) env).mpr hr
      refine ⟨y', (eval_iff_minusInf_of_lt_bounds hu y' env
        (fun tb h ↦ lt_trans hy'_lt_B (hB_lo tb h))
        (fun tb h ↦ lt_trans hy'_lt_B (hB_up tb h))).mpr hy'_minf⟩
    · exact ⟨evalAffine tb env + (r : ℤ), htb⟩

private lemma isQuantifierFree_substZero {n : ℕ} (t : Fin n → ℤ) (b₀ : ℤ)
    {φ : PresburgerFormula (n + 1)} (hφ : IsQuantifierFree φ) :
    IsQuantifierFree (substZero t b₀ φ) :=
  succRec (fun {k} ψ ↦ ∀ (t' : Fin k → ℤ), IsQuantifierFree ψ →
      IsQuantifierFree (substZero t' b₀ ψ))
    (fun _ _ _ _ ↦ by simp [substZero, IsQuantifierFree])
    (fun _ _ _ _ _ _ ↦ by simp [substZero, IsQuantifierFree])
    (fun _ _ ↦ by simp [substZero, IsQuantifierFree])
    (fun _ _ ↦ by simp [substZero, IsQuantifierFree])
    (fun _ ih t' h ↦ by simp only [substZero, IsQuantifierFree]; exact ih t' h)
    (fun _ _ ih₁ ih₂ t' h ↦ by
      simp only [substZero, IsQuantifierFree]; exact ⟨ih₁ t' h.1, ih₂ t' h.2⟩)
    (fun _ _ ih₁ ih₂ t' h ↦ by
      simp only [substZero, IsQuantifierFree]; exact ⟨ih₁ t' h.1, ih₂ t' h.2⟩)
    (fun _ _ h ↦ False.elim h) (fun _ _ h ↦ False.elim h) φ t hφ

private lemma eval_substZero {n : ℕ} (t : Fin n → ℤ) (b₀ : ℤ)
    {φ : PresburgerFormula (n + 1)} (hφ : IsQuantifierFree φ) (env : Fin n → ℤ) :
    eval (substZero t b₀ φ) env ↔
      eval φ (Fin.cons ((∑ i : Fin n, t i * env i) + b₀) env) := by
  refine succRec (fun {k} ψ ↦ ∀ (t' env' : Fin k → ℤ), IsQuantifierFree ψ →
      (eval (substZero t' b₀ ψ) env' ↔ eval ψ (Fin.cons ((∑ i : Fin k, t' i * env' i) + b₀) env')))
    (fun {k} c b t' env' _ ↦ by
      simp only [substZero, eval_leAtom, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hsum : (∑ i : Fin k, (c 0 * t' i + c i.succ) * env' i) =
          c 0 * (∑ i : Fin k, t' i * env' i) + ∑ i : Fin k, c i.succ * env' i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hdist : c 0 * ((∑ i : Fin k, t' i * env' i) + b₀) =
          c 0 * (∑ i : Fin k, t' i * env' i) + c 0 * b₀ := by ring
      rw [hsum, hdist]; omega)
    (fun {k} _ _ c b t' env' _ ↦ by
      simp only [substZero, eval_dvdAtom, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hsum : (∑ i : Fin k, (c 0 * t' i + c i.succ) * env' i) =
          c 0 * (∑ i : Fin k, t' i * env' i) + ∑ i : Fin k, c i.succ * env' i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      have hrew : c 0 * ∑ i : Fin k, t' i * env' i + ∑ i : Fin k, c i.succ * env' i -
          (b - c 0 * b₀) =
          c 0 * ((∑ i : Fin k, t' i * env' i) + b₀) + ∑ i : Fin k, c i.succ * env' i - b := by ring
      rw [hrew])
    (fun _ _ _ ↦ by simp [substZero]) (fun _ _ _ ↦ by simp [substZero])
    (fun _ ih t' env' h ↦ by simp [substZero, ih t' env' h])
    (fun _ _ ih₁ ih₂ t' env' h ↦ by simp [substZero, ih₁ t' env' h.1, ih₂ t' env' h.2])
    (fun _ _ ih₁ ih₂ t' env' h ↦ by simp [substZero, ih₁ t' env' h.1, ih₂ t' env' h.2])
    (fun _ _ _ h ↦ False.elim h) (fun _ _ _ h ↦ False.elim h) φ t env hφ

private lemma isQuantifierFree_minusInf {n : ℕ} (g : PresburgerFormula (n + 1)) :
    IsQuantifierFree (minusInf g) :=
  succRec (fun ψ ↦ IsQuantifierFree (minusInf ψ))
    (fun c _ ↦ by dsimp only [minusInf]; split_ifs <;> trivial)
    (fun _ _ _ _ ↦ trivial) trivial trivial (fun _ _ ↦ trivial)
    (fun _ _ ih₁ ih₂ ↦ ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ ↦ ⟨ih₁, ih₂⟩)
    (fun _ ↦ trivial) (fun _ ↦ trivial) g

private lemma isQuantifierFree_normUnitHead {n L : ℕ} (g : PresburgerFormula (n + 1)) :
    IsQuantifierFree (normUnitHead L g) :=
  succRec (fun ψ ↦ IsQuantifierFree (normUnitHead L ψ))
    (fun c _ ↦ by dsimp only [normUnitHead]; split_ifs <;> trivial)
    (fun _ _ c _ ↦ by dsimp only [normUnitHead]; split_ifs <;> trivial)
    trivial trivial (fun _ _ ↦ trivial)
    (fun _ _ ih₁ ih₂ ↦ ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ ↦ ⟨ih₁, ih₂⟩)
    (fun _ ↦ trivial) (fun _ ↦ trivial) g

private lemma oneVarThreshold_pos {n : ℕ} (φ : PresburgerFormula n) : 1 ≤ oneVarThreshold φ := by
  induction φ with
  | leAtom _ _ => exact Nat.le_add_left 1 _
  | dvdAtom _ _ _ _ | top | bot | existsVar _ | forallVar _ => exact le_rfl
  | not _ ih => exact ih
  | and _ _ ih₁ _ | or _ _ ih₁ _ => exact le_trans ih₁ (le_max_left _ _)

private theorem oneRec (P : PresburgerFormula 1 → Prop)
    (hle : ∀ (c : Fin 1 → ℤ) (b : ℤ), P (leAtom c b))
    (hdvd : ∀ (m : ℕ) (hm : 1 ≤ m) (c : Fin 1 → ℤ) (b : ℤ), P (dvdAtom m hm c b))
    (htop : P (@top 1)) (hbot : P (@bot 1))
    (hnot : ∀ (φ : PresburgerFormula 1), P φ → P (not φ))
    (hand : ∀ (φ ψ : PresburgerFormula 1), P φ → P ψ → P (and φ ψ))
    (hor : ∀ (φ ψ : PresburgerFormula 1), P φ → P ψ → P (or φ ψ))
    (hex : ∀ (φ : PresburgerFormula 2), P (existsVar φ))
    (hall : ∀ (φ : PresburgerFormula 2), P (forallVar φ))
    (φ : PresburgerFormula 1) : P φ := by
  have h : ∀ {k : ℕ} (ψ : PresburgerFormula k),
      match k with | 1 => P ψ | _ => True := by
    intro k ψ
    induction ψ with
    | @leAtom k c b => rcases k with _ | _ | k <;> [trivial; exact hle c b; trivial]
    | @dvdAtom k m' hm c b => rcases k with _ | _ | k <;> [trivial; exact hdvd m' hm c b; trivial]
    | @top k => rcases k with _ | _ | k <;> [trivial; exact htop; trivial]
    | @bot k => rcases k with _ | _ | k <;> [trivial; exact hbot; trivial]
    | @not k φ ih => rcases k with _ | _ | k <;> [trivial; exact hnot φ ih; trivial]
    | @and k φ ψ ih₁ ih₂ => rcases k with _ | _ | k <;> [trivial; exact hand φ ψ ih₁ ih₂; trivial]
    | @or k φ ψ ih₁ ih₂ => rcases k with _ | _ | k <;> [trivial; exact hor φ ψ ih₁ ih₂; trivial]
    | @existsVar k φ _ => rcases k with _ | _ | k <;> [trivial; exact hex φ; trivial]
    | @forallVar k φ _ => rcases k with _ | _ | k <;> [trivial; exact hall φ; trivial]
  exact h φ

end CooperProofs

/-! ### Cooper quantifier elimination -/

/-- Eliminate a single existential quantifier (`existsVar φ`) from a quantifier-free formula
`φ : PresburgerFormula (n + 1)` using Cooper's algorithm. -/
def cooperElimOne {n : ℕ} (φ : PresburgerFormula (n + 1)) : PresburgerFormula n :=
  let φ_nnf := toPosNNF φ
  let L := headLcm φ_nnf
  let hL : 1 ≤ L := headLcm_pos φ_nnf
  let ψ := and (dvdAtom L hL (Pi.single 0 1) 0) (normUnitHead L φ_nnf)
  let D := dvdLcm ψ
  let minfPart := disjList ((List.range D).map fun r : ℕ ↦ substZero 0 (r : ℤ) (minusInf ψ))
  let lbPart := disjList ((lowerBounds ψ).flatMap fun tb ↦
    (List.range D).map fun r : ℕ ↦ substZero tb.1 (tb.2 + (r : ℤ)) ψ)
  or minfPart lbPart

/-- `cooperElimOne` always outputs a quantifier-free formula. -/
lemma cooperElimOne_isQuantifierFree {n : ℕ} (φ : PresburgerFormula (n + 1)) :
    IsQuantifierFree (cooperElimOne φ) := by
  dsimp only [cooperElimOne]
  refine ⟨isQuantifierFree_disjList ?_, isQuantifierFree_disjList ?_⟩
  · intro f hf; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
    exact isQuantifierFree_substZero _ _ (isQuantifierFree_minusInf _)
  · intro f hf; obtain ⟨tb, _, hmem⟩ := List.mem_flatMap.mp hf
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
    exact isQuantifierFree_substZero _ _ ⟨trivial, isQuantifierFree_normUnitHead _⟩

/-- Correctness of single-variable Cooper elimination on quantifier-free formulas. -/
theorem eval_cooperElimOne {n : ℕ} {φ : PresburgerFormula (n + 1)} (hφ : IsQuantifierFree φ)
    (env : Fin n → ℤ) :
    eval (cooperElimOne φ) env ↔ eval (existsVar φ) env := by
  let φ_nnf := toPosNNF φ
  let L := headLcm φ_nnf
  have hL : 1 ≤ L := headLcm_pos φ_nnf
  let ψ := and (dvdAtom L hL (Pi.single 0 1) 0) (normUnitHead L φ_nnf)
  let D := dvdLcm ψ
  have hD : 1 ≤ D := dvdLcm_pos ψ
  have hψ_unit : IsUnitHead ψ := And.intro (Or.inr (by simp)) (isUnitHead_normUnitHead L φ_nnf)
  have hψ_qf : IsQuantifierFree ψ := ⟨trivial, isQuantifierFree_normUnitHead φ_nnf⟩
  have hminf_qf : IsQuantifierFree (minusInf ψ) := isQuantifierFree_minusInf ψ
  have hψ_mod : HasDvdMod D ψ := hasDvdMod_dvdLcm ψ
  have hsub_equiv : (∃ y : ℤ, eval ψ (Fin.cons y env)) ↔ eval (existsVar φ) env := by
    rw [eval_existsVar]
    constructor
    · rintro ⟨y, hy_dvd, hy_norm⟩
      simp only [eval_dvdAtom, Fin.sum_univ_succ, Pi.single_eq_same, one_mul, Fin.cons_zero,
        Pi.single_eq_of_ne (Fin.succ_ne_zero _), zero_mul, Finset.sum_const_zero, add_zero,
        sub_zero] at hy_dvd
      obtain ⟨x, rfl⟩ := hy_dvd
      have hnnf : eval φ_nnf (Fin.cons x env) :=
        (eval_normUnitHead hL (isPosNNF_toPosNNFAux false φ)
          (hasDvdHead_headLcm φ_nnf) x env).mp hy_norm
      exact ⟨x, (eval_toPosNNFAux false hφ (Fin.cons x env)).mp hnnf⟩
    · rintro ⟨x, hx⟩
      refine ⟨(L : ℤ) * x, ?_, ?_⟩
      · simp only [eval_dvdAtom, Fin.sum_univ_succ, Pi.single_eq_same, one_mul, Fin.cons_zero,
          Pi.single_eq_of_ne (Fin.succ_ne_zero _), zero_mul, Finset.sum_const_zero, add_zero,
          sub_zero]
        exact dvd_mul_right _ _
      · have hnnf : eval φ_nnf (Fin.cons x env) :=
          (eval_toPosNNFAux false hφ (Fin.cons x env)).mpr hx
        exact (eval_normUnitHead hL (isPosNNF_toPosNNFAux false φ)
          (hasDvdHead_headLcm φ_nnf) x env).mpr hnnf
  rw [← hsub_equiv, cooper_test_set_iff hD hψ_unit hψ_mod env]
  dsimp only [cooperElimOne]
  simp only [eval_or, eval_disjList, List.mem_map, List.mem_flatMap]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, hev⟩
      rw [eval_substZero _ _ hminf_qf] at hev
      have h0 : ((∑ i : Fin n, (0 : Fin n → ℤ) i * env i) + (r : ℤ)) = (r : ℤ) := by simp
      rw [h0] at hev; exact ⟨r, hr, hev⟩
    · rintro ⟨r, hr, hev⟩
      refine ⟨substZero 0 (r : ℤ) (minusInf ψ), ⟨r, hr, rfl⟩, ?_⟩
      rw [eval_substZero _ _ hminf_qf]
      have h0 : ((∑ i : Fin n, (0 : Fin n → ℤ) i * env i) + (r : ℤ)) = (r : ℤ) := by simp
      rwa [h0]
  · constructor
    · rintro ⟨_, ⟨tb, htb, r, hr, rfl⟩, hev⟩
      rw [eval_substZero _ _ hψ_qf] at hev
      have haff : ((∑ i : Fin n, tb.1 i * env i) + (tb.2 + (r : ℤ))) =
          evalAffine tb env + (r : ℤ) := by dsimp [evalAffine]; ring
      rw [haff] at hev; exact ⟨tb, htb, r, hr, hev⟩
    · rintro ⟨tb, htb, r, hr, hev⟩
      refine ⟨substZero tb.1 (tb.2 + (r : ℤ)) ψ, ⟨tb, htb, r, hr, rfl⟩, ?_⟩
      rw [eval_substZero _ _ hψ_qf]
      have haff : ((∑ i : Fin n, tb.1 i * env i) + (tb.2 + (r : ℤ))) =
          evalAffine tb env + (r : ℤ) := by dsimp [evalAffine]; ring
      rwa [haff]

/-- Full bottom-up Cooper quantifier elimination for arbitrary Presburger formulas. -/
def cooperQE {n : ℕ} : PresburgerFormula n → PresburgerFormula n
  | leAtom c b => leAtom c b
  | dvdAtom m hm c b => dvdAtom m hm c b
  | top => top
  | bot => bot
  | not φ => not (cooperQE φ)
  | and φ ψ => and (cooperQE φ) (cooperQE ψ)
  | or φ ψ => or (cooperQE φ) (cooperQE ψ)
  | existsVar φ => cooperElimOne (cooperQE φ)
  | forallVar φ => not (cooperElimOne (not (cooperQE φ)))

/-- `cooperQE φ` is always quantifier-free. -/
theorem cooperQE_isQuantifierFree {n : ℕ} (φ : PresburgerFormula n) :
    IsQuantifierFree (cooperQE φ) := by
  induction φ with
  | leAtom _ _ | dvdAtom _ _ _ _ | top | bot => trivial
  | not _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | existsVar φ _ => exact cooperElimOne_isQuantifierFree (cooperQE φ)
  | forallVar φ _ => exact cooperElimOne_isQuantifierFree (not (cooperQE φ))

/-- `cooperQE φ` is semantically equivalent to `φ` on every variable assignment. -/
theorem eval_cooperQE {n : ℕ} (φ : PresburgerFormula n) (env : Fin n → ℤ) :
    eval (cooperQE φ) env ↔ eval φ env := by
  induction φ with
  | leAtom _ _ | dvdAtom _ _ _ _ | top | bot => exact Iff.rfl
  | not _ ih => simp [cooperQE, ih]
  | and _ _ ih₁ ih₂ => simp [cooperQE, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [cooperQE, ih₁, ih₂]
  | existsVar φ ih =>
    simp only [cooperQE]
    rw [eval_cooperElimOne (cooperQE_isQuantifierFree φ) env, eval_existsVar, eval_existsVar]
    exact exists_congr fun x ↦ ih (Fin.cons x env)
  | forallVar φ ih =>
    have hqf : IsQuantifierFree (not (cooperQE φ)) := cooperQE_isQuantifierFree φ
    change ¬ eval (cooperElimOne (not (cooperQE φ))) env ↔ ∀ x : ℤ, eval φ (Fin.cons x env)
    rw [eval_cooperElimOne hqf env, eval_existsVar]
    simp only [eval_not, not_exists, not_not]
    exact forall_congr' fun x ↦ ih (Fin.cons x env)

/-! ### Effective eventual periodicity of one-variable Presburger formulas -/

/-- **Effective eventual periodicity** for a quantifier-free one-variable Presburger formula:
every `leAtom` is eventually constant above a computable threshold `M ≥ 1`, and every `dvdAtom`
is periodic with period `h = dvdLcm φ ≥ 1`. -/
theorem exists_eventually_periodic_of_qf_oneVar (φ : PresburgerFormula 1)
    (hφ : IsQuantifierFree φ) :
    ∃ (h M : ℕ), 1 ≤ h ∧ 1 ≤ M ∧
      ∀ m : ℕ, M ≤ m → (eval φ (fun _ ↦ (m + h : ℤ)) ↔ eval φ (fun _ ↦ (m : ℤ))) := by
  refine ⟨dvdLcm φ, oneVarThreshold φ, dvdLcm_pos φ, oneVarThreshold_pos φ, ?_⟩
  have hstep : ∀ (ψ : PresburgerFormula 1), IsQuantifierFree ψ →
      ∀ (h m : ℕ), dvdLcm ψ ∣ h → oneVarThreshold ψ ≤ m →
      (eval ψ (fun _ ↦ (m + h : ℤ)) ↔ eval ψ (fun _ ↦ (m : ℤ))) := by
    refine oneRec (fun ψ ↦ IsQuantifierFree ψ →
        ∀ (h m : ℕ), dvdLcm ψ ∣ h → oneVarThreshold ψ ≤ m →
        (eval ψ (fun _ ↦ (m + h : ℤ)) ↔ eval ψ (fun _ ↦ (m : ℤ))))
      (fun c b _ h m _ hm ↦ ?_) (fun d _ c b _ h m hdvd _ ↦ ?_)
      (fun _ _ _ _ _ ↦ Iff.rfl) (fun _ _ _ _ _ ↦ Iff.rfl)
      (fun _ ih hψ h m hdvd hm ↦ not_congr (ih hψ h m hdvd hm))
      (fun _ _ ih₁ ih₂ hψ h m hdvd hm ↦ ?_) (fun _ _ ih₁ ih₂ hψ h m hdvd hm ↦ ?_)
      (fun _ hψ ↦ False.elim hψ) (fun _ hψ ↦ False.elim hψ)
    · simp only [eval_leAtom, Fin.sum_univ_one]
      have hm_gt : (b.natAbs : ℤ) < (m : ℤ) := by dsimp [oneVarThreshold] at hm; omega
      have habs : -((b.natAbs : ℤ)) ≤ b ∧ b ≤ (b.natAbs : ℤ) :=
        abs_le.mp (le_of_eq (Int.natCast_natAbs b).symm)
      rcases lt_trichotomy (c 0) 0 with hneg | hzero | hpos
      · exact iff_of_true (by nlinarith) (by nlinarith)
      · simp [hzero]
      · exact iff_of_false (by nlinarith) (by nlinarith)
    · have hd_dvd : (d : ℤ) ∣ (h : ℤ) := Int.ofNat_dvd.mpr hdvd
      simp only [eval_dvdAtom, Fin.sum_univ_one]
      have hrew : c 0 * ((m + h : ℤ)) - b = (c 0 * (m : ℤ) - b) + (h : ℤ) * c 0 := by ring
      rw [hrew]; exact dvd_add_left (dvd_mul_of_dvd_left hd_dvd _)
    · dsimp [dvdLcm, oneVarThreshold] at hdvd hm
      exact and_congr
        (ih₁ hψ.1 h m (dvd_trans (Nat.dvd_lcm_left _ _) hdvd) (le_trans (le_max_left _ _) hm))
        (ih₂ hψ.2 h m (dvd_trans (Nat.dvd_lcm_right _ _) hdvd) (le_trans (le_max_right _ _) hm))
    · dsimp [dvdLcm, oneVarThreshold] at hdvd hm
      exact or_congr
        (ih₁ hψ.1 h m (dvd_trans (Nat.dvd_lcm_left _ _) hdvd) (le_trans (le_max_left _ _) hm))
        (ih₂ hψ.2 h m (dvd_trans (Nat.dvd_lcm_right _ _) hdvd) (le_trans (le_max_right _ _) hm))
  exact fun m hm ↦ hstep φ hφ (dvdLcm φ) m (dvd_refl _) hm

/-- Every one-variable Presburger formula (even with quantifiers) is effectively eventually
periodic, obtained by applying `cooperQE` followed by `exists_eventually_periodic_of_qf_oneVar`. -/
theorem exists_eventually_periodic_of_oneVar (φ : PresburgerFormula 1) :
    ∃ (h M : ℕ), 1 ≤ h ∧ 1 ≤ M ∧
      ∀ m : ℕ, M ≤ m → (eval φ (fun _ ↦ (m + h : ℤ)) ↔ eval φ (fun _ ↦ (m : ℤ))) := by
  obtain ⟨h, M, hh, hM, hper⟩ :=
    exists_eventually_periodic_of_qf_oneVar (cooperQE φ) (cooperQE_isQuantifierFree φ)
  refine ⟨h, M, hh, hM, fun m hm ↦ ?_⟩
  rw [← eval_cooperQE φ, ← eval_cooperQE φ]
  exact hper m hm

end PresburgerFormula
end Papers.arxiv_2610_13556
