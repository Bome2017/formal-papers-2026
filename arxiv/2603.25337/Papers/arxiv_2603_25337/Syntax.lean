module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Matsuoka, "On Representability of
   Multiple-Valued Functions by Linear Lambda Terms Typed with Second-order Polymorphic Type
   System", arXiv:2603.25337, https://arxiv.org/abs/2603.25337. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union

/-!
# Syntax of the Second-Order Polymorphic Linear Lambda Calculus (Section 2)

This module formalizes the type syntax, typing environments, and untyped term syntax of
Section 2 (`main.tex:84-120`) of Satoshi Matsuoka's *On Representability of Multiple-Valued
Functions by Linear Lambda Terms Typed with Second-order Polymorphic Type System*
(`arXiv:2603.25337`), using a locally nameless representation.

## Main definitions

- `Ty`: second-order polymorphic linear types (`'a`, `A * B`, `A -> B`, `∀ 'a. A`), with
  `Ty.ftv`, `Ty.openTy`, `Ty.substTy`, `Ty.LC`, `Ty.baseType` (`T_r`), `Ty.arrowType`
  (`U_{n, r}`), `Ty.genArrowType`, and `Ty.dupType`.
- `Ctx`, `ctxDom`, `ctxFtv`: linear typing environments and their free type variables.
- `Term`: untyped terms (`x`, `t s`, `fn x => t`, `(s, t)`, `let val (x, y) = s in t end`),
  with `Term.fv`, `Term.openTm`, `Term.openPair`, `Term.closeTm`, `Term.closePair`,
  `Term.substTm`, `Term.LC`, `Term.IsPureLambda`, `Term.absN`, `Term.appList`, `Term.dupTerm`.
-/

public section

namespace Papers.arxiv_2603_25337

/-! ### Helper for fresh natural-number variable selection -/

/-- Returns a natural number strictly greater than every element of `L`, hence not in `L`. -/
public def freshNat (L : Finset ℕ) : ℕ :=
  (L.sup id) + 1

/-- `freshNat L` does not belong to `L`. -/
public theorem freshNat_not_mem (L : Finset ℕ) : freshNat L ∉ L := by
  intro h
  have hle : freshNat L ≤ L.sup id := Finset.le_sup (f := id) h
  unfold freshNat at hle
  omega

/-! ### Types (Section 2, `main.tex:97-120`) -/

/-- Second-order polymorphic linear types in locally nameless representation:
bound type variables (`bvar`), free atomic type variables (`fvar`), tensor product (`prod`),
linear arrow (`arr`), and universal quantification (`all`). -/
public inductive Ty : Type where
  /-- Bound type variable (de Bruijn index). -/
  | bvar (k : ℕ) : Ty
  /-- Free atomic type variable. -/
  | fvar (a : ℕ) : Ty
  /-- Tensor / pair product type `A * B`. -/
  | prod (A B : Ty) : Ty
  /-- Linear arrow type `A -> B`. -/
  | arr (A B : Ty) : Ty
  /-- Second-order universal type `∀ 'a. A`. -/
  | all (A : Ty) : Ty
  deriving DecidableEq, Repr

namespace Ty

/-- Free type variables `FTV(A)` of a type (`main.tex:110-115`). -/
@[expose] public def ftv : Ty → Finset ℕ
  | .bvar _ => ∅
  | .fvar a => {a}
  | .prod A B => A.ftv ∪ B.ftv
  | .arr A B => A.ftv ∪ B.ftv
  | .all A => A.ftv

/-- Open bound type variable at index `k` with type `u`. -/
@[expose] public def openTyRec : Ty → ℕ → Ty → Ty
  | .bvar i, k, u => if i = k then u else .bvar i
  | .fvar a, _, _ => .fvar a
  | .prod A B, k, u => .prod (A.openTyRec k u) (B.openTyRec k u)
  | .arr A B, k, u => .arr (A.openTyRec k u) (B.openTyRec k u)
  | .all A, k, u => .all (A.openTyRec (k + 1) u)

/-- Open the outermost bound type variable (`k = 0`) with `u`. -/
@[expose] public def openTy (A u : Ty) : Ty :=
  A.openTyRec 0 u

/-- Close free type variable `a` into bound index `k`. -/
@[expose] public def closeTyRec : Ty → ℕ → ℕ → Ty
  | .bvar i, _, _ => .bvar i
  | .fvar b, k, a => if b = a then .bvar k else .fvar b
  | .prod A B, k, a => .prod (A.closeTyRec k a) (B.closeTyRec k a)
  | .arr A B, k, a => .arr (A.closeTyRec k a) (B.closeTyRec k a)
  | .all A, k, a => .all (A.closeTyRec (k + 1) a)

/-- Close free type variable `a` into bound index `0`. -/
@[expose] public def closeTy (A : Ty) (a : ℕ) : Ty :=
  A.closeTyRec 0 a

/-- Substitute type `u` for free type variable `a`. -/
@[expose] public def substTy : Ty → ℕ → Ty → Ty
  | .bvar i, _, _ => .bvar i
  | .fvar b, a, u => if b = a then u else .fvar b
  | .prod A B, a, u => .prod (A.substTy a u) (B.substTy a u)
  | .arr A B, a, u => .arr (A.substTy a u) (B.substTy a u)
  | .all A, a, u => .all (A.substTy a u)

/-- Local closure of a type at binder depth `n`: every `bvar k` satisfies `k < n`. -/
@[expose] public def LCAt : Ty → ℕ → Prop
  | .bvar k, n => k < n
  | .fvar _, _ => True
  | .prod A B, n => A.LCAt n ∧ B.LCAt n
  | .arr A B, n => A.LCAt n ∧ B.LCAt n
  | .all A, n => A.LCAt (n + 1)

/-- Local closure of a type (no dangling bound type variables). -/
@[expose] public def LC (A : Ty) : Prop :=
  A.LCAt 0

/-- Right-associated `n`-fold arrow `A -> ... -> A -> B`. -/
@[expose] public def iterArr : ℕ → Ty → Ty → Ty
  | 0, _, B => B
  | n + 1, A, B => .arr A (iterArr n A B)

/-- The polymorphic base type `T_r = ∀ 'a. ('a -> 'a)^r -> ('a -> 'a)`
(`main.tex:56, 207`). -/
@[expose] public def baseType (r : ℕ) : Ty :=
  .all (iterArr r (.arr (.bvar 0) (.bvar 0)) (.arr (.bvar 0) (.bvar 0)))

/-- The `n`-argument arrow type `U_{n, r} = T_r -> ... -> T_r -> T_r`
(`main.tex:180, 378, 428`). -/
@[expose] public def arrowType (n r : ℕ) : Ty :=
  iterArr n (baseType r) (baseType r)

/-- Generalized arrow type `T_{r_1} -> ... -> T_{r_k} -> T_{r'}` (`main.tex:409`). -/
@[expose] public def genArrowType : List ℕ → ℕ → Ty
  | [], r' => baseType r'
  | r :: rs, r' => .arr (baseType r) (genArrowType rs r')

/-- Right-nested `n`-fold product type `A * ... * A` for duplication combinators
(`main.tex:181, 356`). -/
@[expose] public def dupType : ℕ → Ty → Ty
  | 0, A => A
  | 1, A => A
  | n + 2, A => .prod A (dupType (n + 1) A)

/-- Local closure is monotone in the binder depth. -/
public theorem lcAt_mono {A : Ty} {n m : ℕ} (h : A.LCAt n) (hnm : n ≤ m) : A.LCAt m := by
  induction A generalizing n m with
  | bvar k => exact lt_of_lt_of_le h hnm
  | fvar _ => trivial
  | prod A B ihA ihB => exact ⟨ihA h.1 hnm, ihB h.2 hnm⟩
  | arr A B ihA ihB => exact ⟨ihA h.1 hnm, ihB h.2 hnm⟩
  | all A ih => exact ih h (Nat.add_le_add_right hnm 1)

/-- Opening at depth `k` has no effect on types locally closed at depth `k`. -/
public theorem openTyRec_of_lcAt {A u : Ty} {k : ℕ} (h : A.LCAt k) :
    A.openTyRec k u = A := by
  induction A generalizing k with
  | bvar i =>
    simp only [openTyRec, LCAt] at h ⊢
    exact ite_eq_right_iff.mpr fun hik ↦ False.elim ((Nat.ne_of_lt h) hik)
  | fvar _ => rfl
  | prod A B ihA ihB => simp [openTyRec, ihA h.1, ihB h.2]
  | arr A B ihA ihB => simp [openTyRec, ihA h.1, ihB h.2]
  | all A ih => simp [openTyRec, ih h]

/-- Opening a depth-`(k + 1)` locally closed type with a locally closed type lowers depth to `k`. -/
public theorem lcAt_openTyRec {A u : Ty} {k : ℕ} (hA : A.LCAt (k + 1)) (hu : u.LC) :
    (A.openTyRec k u).LCAt k := by
  induction A generalizing k with
  | bvar i =>
    simp only [openTyRec, LCAt] at hA ⊢
    split
    · exact lcAt_mono hu (Nat.zero_le k)
    · rename_i hne
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hA) hne
  | fvar _ => trivial
  | prod A B ihA ihB => exact ⟨ihA hA.1, ihB hA.2⟩
  | arr A B ihA ihB => exact ⟨ihA hA.1, ihB hA.2⟩
  | all A ih => exact ih hA

/-- Opening a depth-`1` type at `0` with a locally closed type yields a locally closed type. -/
public theorem lc_openTy {A u : Ty} (hA : A.LCAt 1) (hu : u.LC) : (A.openTy u).LC :=
  lcAt_openTyRec hA hu

/-- Recovering `LCAt (k + 1)` from `openTyRec k (.fvar a)`. -/
public theorem lcAt_of_openTyRec_fvar {A : Ty} {k a : ℕ}
    (h : (A.openTyRec k (.fvar a)).LCAt k) : A.LCAt (k + 1) := by
  induction A generalizing k with
  | bvar i =>
    simp only [openTyRec, LCAt] at h ⊢
    by_cases hik : i = k
    · omega
    · simp only [hik, ↓reduceIte, LCAt] at h
      exact Nat.lt_succ_of_lt h
  | fvar _ => trivial
  | prod A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | arr A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | all A ih => exact ih h

/-- Substitution preserves `LCAt`. -/
public theorem lcAt_substTy {A u : Ty} {a n : ℕ} (hA : A.LCAt n) (hu : u.LC) :
    (A.substTy a u).LCAt n := by
  induction A generalizing n with
  | bvar _ => exact hA
  | fvar b =>
    simp only [substTy]
    split
    · exact lcAt_mono hu (Nat.zero_le n)
    · trivial
  | prod A B ihA ihB => exact ⟨ihA hA.1, ihB hA.2⟩
  | arr A B ihA ihB => exact ⟨ihA hA.1, ihB hA.2⟩
  | all A ih => exact ih hA

/-- Substitution on a type with `a ∉ A.ftv` is the identity. -/
public theorem substTy_of_not_mem_ftv {A u : Ty} {a : ℕ} (ha : a ∉ A.ftv) :
    A.substTy a u = A := by
  induction A with
  | bvar _ => rfl
  | fvar b =>
    simp only [ftv, Finset.mem_singleton] at ha
    simp [substTy, Ne.symm ha]
  | prod A B ihA ihB =>
    simp only [ftv, Finset.mem_union, not_or] at ha
    simp [substTy, ihA ha.1, ihB ha.2]
  | arr A B ihA ihB =>
    simp only [ftv, Finset.mem_union, not_or] at ha
    simp [substTy, ihA ha.1, ihB ha.2]
  | all A ih =>
    simp [substTy, ih ha]

/-- Substitution distributes over `openTyRec` when `u` is locally closed. -/
public theorem substTy_openTyRec {A B u : Ty} {k a : ℕ} (hu : u.LC) :
    (A.openTyRec k B).substTy a u = (A.substTy a u).openTyRec k (B.substTy a u) := by
  induction A generalizing k with
  | bvar i =>
    simp only [openTyRec, substTy]
    split <;> rfl
  | fvar b =>
    simp only [openTyRec, substTy]
    split
    · exact (openTyRec_of_lcAt (lcAt_mono hu (Nat.zero_le k))).symm
    · rfl
  | prod A C ihA ihC => simp [openTyRec, substTy, ihA, ihC]
  | arr A C ihA ihC => simp [openTyRec, substTy, ihA, ihC]
  | all A ih => simp [openTyRec, substTy, ih]

/-- Opening with `u` equals opening with a fresh `fvar a` followed by substituting `a := u`. -/
public theorem openTyRec_eq_substTy {A u : Ty} {k a : ℕ} (ha : a ∉ A.ftv) (hu : u.LC) :
    A.openTyRec k u = (A.openTyRec k (.fvar a)).substTy a u := by
  rw [substTy_openTyRec hu, substTy_of_not_mem_ftv ha]
  simp [substTy]

/-- Free type variables of `iterArr`. -/
public theorem ftv_iterArr (n : ℕ) (A B : Ty) :
    (iterArr n A B).ftv ⊆ A.ftv ∪ B.ftv := by
  induction n with
  | zero =>
    simp only [iterArr]
    exact Finset.subset_union_right
  | succ n ih =>
    simp only [iterArr, ftv]
    exact Finset.union_subset Finset.subset_union_left ih

/-- Opening `iterArr` distributes over its argument and return types. -/
@[simp] public theorem openTyRec_iterArr (k : ℕ) (u : Ty) (n : ℕ) (A B : Ty) :
    (iterArr n A B).openTyRec k u = iterArr n (A.openTyRec k u) (B.openTyRec k u) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterArr, openTyRec, ih]

/-- Local closure of `iterArr`. -/
public theorem lcAt_iterArr {n m : ℕ} {A B : Ty} (hA : A.LCAt m) (hB : B.LCAt m) :
    (iterArr n A B).LCAt m := by
  induction n with
  | zero => exact hB
  | succ n ih => exact ⟨hA, ih⟩

/-- `T_r` has no free type variables. -/
@[simp] public theorem ftv_baseType (r : ℕ) : (baseType r).ftv = ∅ := by
  simp only [baseType, ftv]
  have h := ftv_iterArr r (.arr (.bvar 0) (.bvar 0)) (.arr (.bvar 0) (.bvar 0))
  simp only [ftv, Finset.union_empty, Finset.subset_empty] at h
  exact h

/-- `T_r` is locally closed. -/
public theorem lc_baseType (r : ℕ) : (baseType r).LC := by
  unfold LC baseType LCAt
  exact lcAt_iterArr ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩ ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩

/-- `U_{n, r}` has no free type variables. -/
@[simp] public theorem ftv_arrowType (n r : ℕ) : (arrowType n r).ftv = ∅ := by
  have h := ftv_iterArr n (baseType r) (baseType r)
  simp only [ftv_baseType, Finset.union_empty, Finset.subset_empty] at h
  exact h

/-- `U_{n, r}` is locally closed. -/
public theorem lc_arrowType (n r : ℕ) : (arrowType n r).LC :=
  lcAt_iterArr (lc_baseType r) (lc_baseType r)

/-- `genArrowType rs r'` is locally closed. -/
public theorem lc_genArrowType (rs : List ℕ) (r' : ℕ) : (genArrowType rs r').LC := by
  induction rs with
  | nil => exact lc_baseType r'
  | cons r rs ih => exact ⟨lc_baseType r, ih⟩

/-- `genArrowType rs r'` has no free type variables. -/
@[simp] public theorem ftv_genArrowType (rs : List ℕ) (r' : ℕ) :
    (genArrowType rs r').ftv = ∅ := by
  induction rs with
  | nil => exact ftv_baseType r'
  | cons r rs ih => simp [genArrowType, ftv, ih]

/-- `dupType n A` is locally closed whenever `A` is. -/
public theorem lc_dupType {A : Ty} (n : ℕ) (hA : A.LC) : (dupType n A).LC := by
  match n with
  | 0 => exact hA
  | 1 => exact hA
  | n + 2 => exact ⟨hA, lc_dupType (n + 1) hA⟩

/-- `dupType n A` has no free type variables when `A` has none. -/
public theorem ftv_dupType_empty {A : Ty} (n : ℕ) (hA : A.ftv = ∅) :
    (dupType n A).ftv = ∅ := by
  match n with
  | 0 => exact hA
  | 1 => exact hA
  | n + 2 => simp [dupType, ftv, hA, ftv_dupType_empty (n + 1) hA]

/-- Instantiating the body of `T_r` with `B` yields `(B -> B)^r -> (B -> B)`. -/
@[simp] public theorem openTy_baseType_body (r : ℕ) (B : Ty) :
    (iterArr r (.arr (.bvar 0) (.bvar 0)) (.arr (.bvar 0) (.bvar 0))).openTy B =
      iterArr r (.arr B B) (.arr B B) := by
  simp [openTy, openTyRec]

/-- Constructor simp equations for `Ty.ftv`. -/
@[simp] public theorem ftv_bvar (k : ℕ) : (Ty.bvar k).ftv = ∅ := rfl
/-- `ftv` of a free type variable. -/
@[simp] public theorem ftv_fvar (a : ℕ) : (Ty.fvar a).ftv = {a} := rfl
/-- `ftv` of a product type. -/
@[simp] public theorem ftv_prod (A B : Ty) : (Ty.prod A B).ftv = A.ftv ∪ B.ftv := rfl
/-- `ftv` of a function type. -/
@[simp] public theorem ftv_arr (A B : Ty) : (Ty.arr A B).ftv = A.ftv ∪ B.ftv := rfl
/-- `ftv` of a universally quantified type. -/
@[simp] public theorem ftv_all (A : Ty) : (Ty.all A).ftv = A.ftv := rfl

/-- `openTyRec` on a bound type variable. -/
@[simp] public theorem openTyRec_bvar (k : ℕ) (u : Ty) (i : ℕ) :
    (Ty.bvar i).openTyRec k u = if i = k then u else .bvar i := rfl
/-- `openTyRec` on a free type variable. -/
@[simp] public theorem openTyRec_fvar (k : ℕ) (u : Ty) (a : ℕ) :
    (Ty.fvar a).openTyRec k u = .fvar a := rfl
/-- `openTyRec` on a product type. -/
@[simp] public theorem openTyRec_prod (k : ℕ) (u A B : Ty) :
    (Ty.prod A B).openTyRec k u = .prod (A.openTyRec k u) (B.openTyRec k u) := rfl
/-- `openTyRec` on a function type. -/
@[simp] public theorem openTyRec_arr (k : ℕ) (u A B : Ty) :
    (Ty.arr A B).openTyRec k u = .arr (A.openTyRec k u) (B.openTyRec k u) := rfl
/-- `openTyRec` on a universally quantified type. -/
@[simp] public theorem openTyRec_all (k : ℕ) (u A : Ty) :
    (Ty.all A).openTyRec k u = .all (A.openTyRec (k + 1) u) := rfl

/-- `openTy` on a bound type variable. -/
@[simp] public theorem openTy_bvar (u : Ty) (i : ℕ) :
    (Ty.bvar i).openTy u = if i = 0 then u else .bvar i := rfl
/-- `openTy` on a free type variable. -/
@[simp] public theorem openTy_fvar (u : Ty) (a : ℕ) : (Ty.fvar a).openTy u = .fvar a := rfl
/-- `openTy` on a product type. -/
@[simp] public theorem openTy_prod (u A B : Ty) :
    (Ty.prod A B).openTy u = .prod (A.openTy u) (B.openTy u) := rfl
/-- `openTy` on a function type. -/
@[simp] public theorem openTy_arr (u A B : Ty) :
    (Ty.arr A B).openTy u = .arr (A.openTy u) (B.openTy u) := rfl
/-- `openTy` on a universally quantified type. -/
@[simp] public theorem openTy_all (u A : Ty) :
    (Ty.all A).openTy u = .all (A.openTyRec 1 u) := rfl
/-- Opening a locally closed type has no effect. -/
public theorem openTy_of_lc {A u : Ty} (h : A.LC) : A.openTy u = A :=
  openTyRec_of_lcAt h
/-- Opening at `0` equals `openTyRec 0`. -/
public theorem openTy_eq_openTyRec (A u : Ty) : A.openTy u = A.openTyRec 0 u := rfl
/-- Substitution distributes over `openTy` when `u` is locally closed. -/
public theorem substTy_openTy {A B u : Ty} {a : ℕ} (hu : u.LC) :
    (A.openTy B).substTy a u = (A.substTy a u).openTy (B.substTy a u) :=
  substTy_openTyRec hu
/-- Opening a type at `0` equals opening with a fresh variable followed by substitution. -/
public theorem openTy_eq_substTy {A u : Ty} {a : ℕ} (ha : a ∉ A.ftv) (hu : u.LC) :
    A.openTy u = (A.openTy (.fvar a)).substTy a u :=
  openTyRec_eq_substTy ha hu

/-- `substTy` on a bound type variable. -/
@[simp] public theorem substTy_bvar (a : ℕ) (u : Ty) (k : ℕ) :
    (Ty.bvar k).substTy a u = .bvar k := rfl
/-- `substTy` on a free type variable. -/
@[simp] public theorem substTy_fvar (a : ℕ) (u : Ty) (b : ℕ) :
    (Ty.fvar b).substTy a u = if b = a then u else .fvar b := rfl
/-- `substTy` on a product type. -/
@[simp] public theorem substTy_prod (a : ℕ) (u A B : Ty) :
    (Ty.prod A B).substTy a u = .prod (A.substTy a u) (B.substTy a u) := rfl
/-- `substTy` on a function type. -/
@[simp] public theorem substTy_arr (a : ℕ) (u A B : Ty) :
    (Ty.arr A B).substTy a u = .arr (A.substTy a u) (B.substTy a u) := rfl
/-- `substTy` on a universally quantified type. -/
@[simp] public theorem substTy_all (a : ℕ) (u A : Ty) :
    (Ty.all A).substTy a u = .all (A.substTy a u) := rfl

/-- `LCAt` for a bound type variable. -/
@[simp] public theorem lcAt_bvar_iff (k n : ℕ) : (Ty.bvar k).LCAt n ↔ k < n := Iff.rfl
/-- `LCAt` for a free type variable. -/
@[simp] public theorem lcAt_fvar (a n : ℕ) : (Ty.fvar a).LCAt n := trivial
/-- `LCAt` for a universally quantified type. -/
@[simp] public theorem lcAt_all_iff (A : Ty) (n : ℕ) : (Ty.all A).LCAt n ↔ A.LCAt (n + 1) := Iff.rfl
/-- `LCAt` characterization for a product type. -/
public theorem lcAt_prod_iff (A B : Ty) (n : ℕ) :
    (Ty.prod A B).LCAt n ↔ A.LCAt n ∧ B.LCAt n := Iff.rfl
/-- `LCAt` characterization for a function type. -/
public theorem lcAt_arr_iff (A B : Ty) (n : ℕ) :
    (Ty.arr A B).LCAt n ↔ A.LCAt n ∧ B.LCAt n := Iff.rfl

/-- `iterArr` at `0`. -/
@[simp] public theorem iterArr_zero (A B : Ty) : iterArr 0 A B = B := rfl
/-- `iterArr` at `n + 1`. -/
@[simp] public theorem iterArr_succ (n : ℕ) (A B : Ty) :
    iterArr (n + 1) A B = .arr A (iterArr n A B) := rfl
/-- `arrowType` at `0`. -/
@[simp] public theorem arrowType_zero (r : ℕ) : arrowType 0 r = baseType r := rfl
/-- `arrowType` at `n + 1`. -/
@[simp] public theorem arrowType_succ (n r : ℕ) :
    arrowType (n + 1) r = .arr (baseType r) (arrowType n r) := rfl
/-- `genArrowType` on the empty list. -/
@[simp] public theorem genArrowType_nil (r' : ℕ) : genArrowType [] r' = baseType r' := rfl
/-- `genArrowType` on a cons list. -/
@[simp] public theorem genArrowType_cons (r : ℕ) (rs : List ℕ) (r' : ℕ) :
    genArrowType (r :: rs) r' = .arr (baseType r) (genArrowType rs r') := rfl
/-- `dupType` at `0`. -/
@[simp] public theorem dupType_zero (A : Ty) : dupType 0 A = A := rfl
/-- `dupType` at `1`. -/
@[simp] public theorem dupType_one (A : Ty) : dupType 1 A = A := rfl
/-- `dupType` at `n + 2`. -/
@[simp] public theorem dupType_add_two (n : ℕ) (A : Ty) :
    dupType (n + 2) A = .prod A (dupType (n + 1) A) := rfl
/-- Characterization of `baseType r` as a universal type. -/
public theorem baseType_eq_all (r : ℕ) :
    baseType r = .all (iterArr r (.arr (.bvar 0) (.bvar 0)) (.arr (.bvar 0) (.bvar 0))) := rfl

end Ty

/-! ### Typing environments (Section 2, `main.tex:105-120`) -/

/-- A linear typing environment `Γ` is a list of `(variable, type)` pairs (`main.tex:105`). -/
public abbrev Ctx : Type := List (ℕ × Ty)

/-- Domain of term variables bound in `Γ`. -/
@[expose] public def ctxDom (Γ : Ctx) : Finset ℕ :=
  (Γ.map Prod.fst).toFinset

/-- Free type variables `FTV(Γ)` of a typing environment (`main.tex:116-120`). -/
@[expose] public def ctxFtv : Ctx → Finset ℕ
  | [] => ∅
  | (_, A) :: Γ => A.ftv ∪ ctxFtv Γ

/-- `ctxDom` of the empty context is empty. -/
@[simp] public theorem ctxDom_nil : ctxDom [] = ∅ := rfl

/-- `ctxDom` of a cons context. -/
@[simp] public theorem ctxDom_cons (x : ℕ) (A : Ty) (Γ : Ctx) :
    ctxDom ((x, A) :: Γ) = insert x (ctxDom Γ) := by
  simp [ctxDom]

/-- `ctxDom` of a concatenated context. -/
@[simp] public theorem ctxDom_append (Γ Δ : Ctx) :
    ctxDom (Γ ++ Δ) = ctxDom Γ ∪ ctxDom Δ := by
  simp [ctxDom]

/-- `ctxFtv` of a concatenated context. -/
@[simp] public theorem ctxFtv_append (Γ Δ : Ctx) :
    ctxFtv (Γ ++ Δ) = ctxFtv Γ ∪ ctxFtv Δ := by
  induction Γ with
  | nil => simp [ctxFtv]
  | cons p Γ ih =>
    rcases p with ⟨x, A⟩
    simp [ctxFtv, ih, Finset.union_assoc]

/-- `ctxDom` is invariant under list permutation. -/
public theorem ctxDom_perm {Γ Δ : Ctx} (h : Γ.Perm Δ) : ctxDom Γ = ctxDom Δ := by
  ext x
  simp only [ctxDom, List.mem_toFinset]
  exact (h.map Prod.fst).mem_iff

/-- `ctxFtv` is invariant under list permutation. -/
public theorem ctxFtv_perm {Γ Δ : Ctx} (h : Γ.Perm Δ) : ctxFtv Γ = ctxFtv Δ := by
  induction h with
  | nil => rfl
  | cons p _ ih =>
    rcases p with ⟨x, A⟩
    simp [ctxFtv, ih]
  | swap p q l =>
    rcases p with ⟨x, A⟩
    rcases q with ⟨y, B⟩
    simp [ctxFtv, Finset.union_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Apply type substitution to every type in a context `Γ`. -/
@[expose] public def ctxSubstTy (a : ℕ) (u : Ty) (Γ : Ctx) : Ctx :=
  Γ.map (fun p ↦ (p.1, p.2.substTy a u))

/-- `ctxSubstTy` leaves `ctxDom` unchanged. -/
@[simp] public theorem ctxDom_ctxSubstTy (a : ℕ) (u : Ty) (Γ : Ctx) :
    ctxDom (ctxSubstTy a u Γ) = ctxDom Γ := by
  simp [ctxDom, ctxSubstTy, List.map_map, Function.comp_def]

/-- `ctxSubstTy` on a context with `a ∉ ctxFtv Γ` is the identity. -/
public theorem ctxSubstTy_of_not_mem_ftv {a : ℕ} {u : Ty} {Γ : Ctx} (ha : a ∉ ctxFtv Γ) :
    ctxSubstTy a u Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih =>
    rcases p with ⟨x, A⟩
    simp only [ctxFtv, Finset.mem_union, not_or] at ha
    change (x, A.substTy a u) :: ctxSubstTy a u Γ = (x, A) :: Γ
    rw [Ty.substTy_of_not_mem_ftv ha.1, ih ha.2]

/-- Membership characterization for `ctxDom`. -/
public theorem mem_ctxDom_iff {x : ℕ} {Γ : Ctx} : x ∈ ctxDom Γ ↔ ∃ A, (x, A) ∈ Γ := by
  simp only [ctxDom, List.mem_toFinset, List.mem_map, Prod.exists]
  exact ⟨fun ⟨a, b, hmem, hfst⟩ ↦ ⟨b, hfst ▸ hmem⟩, fun ⟨A, hmem⟩ ↦ ⟨x, A, hmem, rfl⟩⟩

/-- `ctxDom` of a mapped variable-type list `xs.map (fun x ↦ (x, A))`. -/
@[simp] public theorem ctxDom_map_pair (xs : List ℕ) (f : ℕ → Ty) :
    ctxDom (xs.map fun x ↦ (x, f x)) = xs.toFinset := by
  simp [ctxDom, List.map_map, Function.comp_def]

/-- `ctxFtv` of the empty context. -/
@[simp] public theorem ctxFtv_nil : ctxFtv [] = ∅ := rfl
/-- `ctxFtv` of a cons context. -/
@[simp] public theorem ctxFtv_cons (x : ℕ) (A : Ty) (Γ : Ctx) :
    ctxFtv ((x, A) :: Γ) = A.ftv ∪ ctxFtv Γ := rfl

/-- `ctxSubstTy` on the empty context. -/
@[simp] public theorem ctxSubstTy_nil (a : ℕ) (u : Ty) : ctxSubstTy a u [] = [] := rfl
/-- `ctxSubstTy` on a cons context. -/
@[simp] public theorem ctxSubstTy_cons (a : ℕ) (u : Ty) (x : ℕ) (A : Ty) (Γ : Ctx) :
    ctxSubstTy a u ((x, A) :: Γ) = (x, A.substTy a u) :: ctxSubstTy a u Γ := rfl
/-- `ctxSubstTy` distributes over context concatenation. -/
@[simp] public theorem ctxSubstTy_append (a : ℕ) (u : Ty) (Γ Δ : Ctx) :
    ctxSubstTy a u (Γ ++ Δ) = ctxSubstTy a u Γ ++ ctxSubstTy a u Δ := by
  simp [ctxSubstTy]

/-! ### Untyped terms (Section 2, `main.tex:90-95`) -/

/-- Untyped terms of the linear lambda calculus with pairs and `let val (x, y) = s in t end`
in locally nameless representation (`main.tex:90-93`).
In `letPair s t`, `bvar 1` denotes `x` and `bvar 0` denotes `y` inside `t`. -/
public inductive Term : Type where
  /-- Bound term variable (de Bruijn index). -/
  | bvar (k : ℕ) : Term
  /-- Free term variable. -/
  | fvar (x : ℕ) : Term
  /-- Function application `t s`. -/
  | app (t s : Term) : Term
  /-- Lambda abstraction `fn x => t`. -/
  | abs (t : Term) : Term
  /-- Pair construction `(s, t)`. -/
  | pair (s t : Term) : Term
  /-- Pair elimination `let val (x, y) = s in t end`. -/
  | letPair (s t : Term) : Term
  deriving DecidableEq, Repr

namespace Term

/-- Set of free term variables occurring in `t`. -/
@[expose] public def fv : Term → Finset ℕ
  | .bvar _ => ∅
  | .fvar x => {x}
  | .app t s => t.fv ∪ s.fv
  | .abs t => t.fv
  | .pair s t => s.fv ∪ t.fv
  | .letPair s t => s.fv ∪ t.fv

/-- Open bound term variable at index `k` with term `u`. -/
@[expose] public def openTmRec : Term → ℕ → Term → Term
  | .bvar i, k, u => if i = k then u else .bvar i
  | .fvar x, _, _ => .fvar x
  | .app t s, k, u => .app (t.openTmRec k u) (s.openTmRec k u)
  | .abs t, k, u => .abs (t.openTmRec (k + 1) u)
  | .pair s t, k, u => .pair (s.openTmRec k u) (t.openTmRec k u)
  | .letPair s t, k, u => .letPair (s.openTmRec k u) (t.openTmRec (k + 2) u)

/-- Open the outermost bound term variable (`k = 0`) with `u`. -/
@[expose] public def openTm (t u : Term) : Term :=
  t.openTmRec 0 u

/-- Open the two bound variables of `letPair` (`bvar 1 := u`, `bvar 0 := v`). -/
@[expose] public def openPair (t u v : Term) : Term :=
  (t.openTmRec 1 u).openTmRec 0 v

/-- Close free term variable `x` into bound index `k`. -/
@[expose] public def closeTmRec : Term → ℕ → ℕ → Term
  | .bvar i, _, _ => .bvar i
  | .fvar y, k, x => if y = x then .bvar k else .fvar y
  | .app t s, k, x => .app (t.closeTmRec k x) (s.closeTmRec k x)
  | .abs t, k, x => .abs (t.closeTmRec (k + 1) x)
  | .pair s t, k, x => .pair (s.closeTmRec k x) (t.closeTmRec k x)
  | .letPair s t, k, x => .letPair (s.closeTmRec k x) (t.closeTmRec (k + 2) x)

/-- Close free term variable `x` into bound index `0`. -/
@[expose] public def closeTm (t : Term) (x : ℕ) : Term :=
  t.closeTmRec 0 x

/-- Close free term variables `x` (to `bvar 1`) and `y` (to `bvar 0`) for `letPair`. -/
@[expose] public def closePair (t : Term) (x y : ℕ) : Term :=
  (t.closeTmRec 0 y).closeTmRec 1 x

/-- Capture-avoiding substitution of a locally closed term `u` for free variable `x`. -/
@[expose] public def substTm : Term → ℕ → Term → Term
  | .bvar i, _, _ => .bvar i
  | .fvar y, x, u => if y = x then u else .fvar y
  | .app t s, x, u => .app (t.substTm x u) (s.substTm x u)
  | .abs t, x, u => .abs (t.substTm x u)
  | .pair s t, x, u => .pair (s.substTm x u) (t.substTm x u)
  | .letPair s t, x, u => .letPair (s.substTm x u) (t.substTm x u)

/-- Local closure at binder depth `n`: every `bvar k` satisfies `k < n`. -/
@[expose] public def LCAt : Term → ℕ → Prop
  | .bvar k, n => k < n
  | .fvar _, _ => True
  | .app t s, n => t.LCAt n ∧ s.LCAt n
  | .abs t, n => t.LCAt (n + 1)
  | .pair s t, n => s.LCAt n ∧ t.LCAt n
  | .letPair s t, n => s.LCAt n ∧ t.LCAt (n + 2)

/-- Local closure of a term (no dangling bound variables). -/
@[expose] public def LC (t : Term) : Prop :=
  t.LCAt 0

/-- Pure lambda fragment: contains no pairs or `let val` expressions (Section 3.4). -/
@[expose] public def IsPureLambda : Term → Prop
  | .bvar _ => True
  | .fvar _ => True
  | .app t s => t.IsPureLambda ∧ s.IsPureLambda
  | .abs t => t.IsPureLambda
  | .pair _ _ => False
  | .letPair _ _ => False

/-- Wrap a term in `n` lambda abstractions. -/
@[expose] public def absN : ℕ → Term → Term
  | 0, t => t
  | n + 1, t => .abs (absN n t)

/-- Left-associated application of `t` to a list of arguments `[s₁, ..., sₖ]`. -/
@[expose] public def appList : Term → List Term → Term
  | t, [] => t
  | t, s :: ss => appList (.app t s) ss

/-- Right-nested `n`-fold tuple `(t, (t, ..., t))` for `n ≥ 1`. -/
@[expose] public def dupTerm : ℕ → Term → Term
  | 0, t => t
  | 1, t => t
  | n + 2, t => .pair t (dupTerm (n + 1) t)

/-- `appList` distributes over list append. -/
@[simp] public theorem appList_append (t : Term) (xs ys : List Term) :
    appList t (xs ++ ys) = appList (appList t xs) ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih (.app t x)

/-- `appList` on a singleton list is `.app`. -/
@[simp] public theorem appList_singleton (t s : Term) : appList t [s] = .app t s := rfl

/-- `LCAt` is monotone in the binder depth. -/
public theorem lcAt_mono {t : Term} {n m : ℕ} (h : t.LCAt n) (hnm : n ≤ m) : t.LCAt m := by
  induction t generalizing n m with
  | bvar k => exact lt_of_lt_of_le h hnm
  | fvar _ => trivial
  | app t s iht ihs => exact ⟨iht h.1 hnm, ihs h.2 hnm⟩
  | abs t ih => exact ih h (Nat.add_le_add_right hnm 1)
  | pair s t ihs iht => exact ⟨ihs h.1 hnm, iht h.2 hnm⟩
  | letPair s t ihs iht => exact ⟨ihs h.1 hnm, iht h.2 (Nat.add_le_add_right hnm 2)⟩

/-- Opening at depth `k` is a no-op on terms locally closed at depth `k`. -/
public theorem openTmRec_of_lcAt {t u : Term} {k : ℕ} (h : t.LCAt k) :
    t.openTmRec k u = t := by
  induction t generalizing k with
  | bvar i =>
    simp only [openTmRec, LCAt] at h ⊢
    exact ite_eq_right_iff.mpr fun hik ↦ False.elim ((Nat.ne_of_lt h) hik)
  | fvar _ => rfl
  | app t s iht ihs => simp [openTmRec, iht h.1, ihs h.2]
  | abs t ih => simp [openTmRec, ih h]
  | pair s t ihs iht => simp [openTmRec, ihs h.1, iht h.2]
  | letPair s t ihs iht => simp [openTmRec, ihs h.1, iht h.2]

/-- Opening a locally closed term does nothing. -/
public theorem openTmRec_of_lc {t u : Term} (h : t.LC) (k : ℕ) :
    t.openTmRec k u = t :=
  openTmRec_of_lcAt (lcAt_mono h (Nat.zero_le k))

/-- Opening lowers `LCAt (k + 1)` to `LCAt k` when the argument is locally closed. -/
public theorem lcAt_openTmRec {t u : Term} {k : ℕ} (ht : t.LCAt (k + 1)) (hu : u.LC) :
    (t.openTmRec k u).LCAt k := by
  induction t generalizing k with
  | bvar i =>
    simp only [openTmRec, LCAt] at ht ⊢
    split
    · exact lcAt_mono hu (Nat.zero_le k)
    · rename_i hne
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) hne
  | fvar _ => trivial
  | app t s iht ihs => exact ⟨iht ht.1, ihs ht.2⟩
  | abs t ih => exact ih ht
  | pair s t ihs iht => exact ⟨ihs ht.1, iht ht.2⟩
  | letPair s t ihs iht => exact ⟨ihs ht.1, iht ht.2⟩

/-- Opening a depth-`1` body with a locally closed term is locally closed. -/
public theorem lc_openTm {t u : Term} (ht : t.LCAt 1) (hu : u.LC) : (t.openTm u).LC :=
  lcAt_openTmRec ht hu

/-- Opening a depth-`2` `letPair` body with two locally closed terms is locally closed. -/
public theorem lc_openPair {t u v : Term} (ht : t.LCAt 2) (hu : u.LC) (hv : v.LC) :
    (t.openPair u v).LC :=
  lcAt_openTmRec (lcAt_openTmRec ht hu) hv

/-- Recovering `LCAt (k + 1)` from opening with a free variable. -/
public theorem lcAt_of_openTmRec_fvar {t : Term} {k x : ℕ}
    (h : (t.openTmRec k (.fvar x)).LCAt k) : t.LCAt (k + 1) := by
  induction t generalizing k with
  | bvar i =>
    simp only [openTmRec, LCAt] at h ⊢
    by_cases hik : i = k
    · omega
    · simp only [hik, ↓reduceIte, LCAt] at h
      exact Nat.lt_succ_of_lt h
  | fvar _ => trivial
  | app t s iht ihs => exact ⟨iht h.1, ihs h.2⟩
  | abs t ih => exact ih h
  | pair s t ihs iht => exact ⟨ihs h.1, iht h.2⟩
  | letPair s t ihs iht => exact ⟨ihs h.1, iht h.2⟩

/-- Closing raises `LCAt k` to `LCAt (k + 1)`. -/
public theorem lcAt_closeTmRec {t : Term} {k x : ℕ} (ht : t.LCAt k) :
    (t.closeTmRec k x).LCAt (k + 1) := by
  induction t generalizing k with
  | bvar i => exact Nat.lt_succ_of_lt ht
  | fvar y =>
    simp only [closeTmRec]
    split
    · exact Nat.lt_succ_self k
    · trivial
  | app t s iht ihs => exact ⟨iht ht.1, ihs ht.2⟩
  | abs t ih => exact ih ht
  | pair s t ihs iht => exact ⟨ihs ht.1, iht ht.2⟩
  | letPair s t ihs iht => exact ⟨ihs ht.1, iht ht.2⟩

/-- Substitution preserves `LCAt`. -/
public theorem lcAt_substTm {t u : Term} {x n : ℕ} (ht : t.LCAt n) (hu : u.LC) :
    (t.substTm x u).LCAt n := by
  induction t generalizing n with
  | bvar _ => exact ht
  | fvar y =>
    simp only [substTm]
    split
    · exact lcAt_mono hu (Nat.zero_le n)
    · trivial
  | app t s iht ihs => exact ⟨iht ht.1, ihs ht.2⟩
  | abs t ih => exact ih ht
  | pair s t ihs iht => exact ⟨ihs ht.1, iht ht.2⟩
  | letPair s t ihs iht => exact ⟨ihs ht.1, iht ht.2⟩

/-- Closing a non-free variable is the identity. -/
public theorem closeTmRec_of_not_mem_fv {t : Term} {k x : ℕ} (hx : x ∉ t.fv) :
    t.closeTmRec k x = t := by
  induction t generalizing k with
  | bvar _ => rfl
  | fvar y =>
    simp only [fv, Finset.mem_singleton] at hx
    simp [closeTmRec, Ne.symm hx]
  | app t s iht ihs =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [closeTmRec, iht hx.1, ihs hx.2]
  | abs t ih => simp [closeTmRec, ih hx]
  | pair s t ihs iht =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [closeTmRec, ihs hx.1, iht hx.2]
  | letPair s t ihs iht =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [closeTmRec, ihs hx.1, iht hx.2]

/-- Substitution for a non-free variable is the identity. -/
public theorem substTm_of_not_mem_fv {t u : Term} {x : ℕ} (hx : x ∉ t.fv) :
    t.substTm x u = t := by
  induction t with
  | bvar _ => rfl
  | fvar y =>
    simp only [fv, Finset.mem_singleton] at hx
    simp [substTm, Ne.symm hx]
  | app t s iht ihs =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [substTm, iht hx.1, ihs hx.2]
  | abs t ih => simp [substTm, ih hx]
  | pair s t ihs iht =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [substTm, ihs hx.1, iht hx.2]
  | letPair s t ihs iht =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [substTm, ihs hx.1, iht hx.2]

/-- Substitution distributes over `openTmRec` when the substituted term is locally closed. -/
public theorem substTm_openTmRec {t s u : Term} {k x : ℕ} (hu : u.LC) :
    (t.openTmRec k s).substTm x u = (t.substTm x u).openTmRec k (s.substTm x u) := by
  induction t generalizing k with
  | bvar i =>
    simp only [openTmRec, substTm]
    split <;> rfl
  | fvar y =>
    simp only [openTmRec, substTm]
    split
    · exact (openTmRec_of_lc hu k).symm
    · rfl
  | app t r iht ihr => simp [openTmRec, substTm, iht, ihr]
  | abs t ih => simp [openTmRec, substTm, ih]
  | pair s' t' ihs iht => simp [openTmRec, substTm, ihs, iht]
  | letPair s' t' ihs iht => simp [openTmRec, substTm, ihs, iht]

/-- Substitution distributes over `openPair` when the substituted term is locally closed. -/
public theorem substTm_openPair {t u v w : Term} {x : ℕ} (hw : w.LC) :
    (t.openPair u v).substTm x w =
      (t.substTm x w).openPair (u.substTm x w) (v.substTm x w) := by
  unfold openPair
  rw [substTm_openTmRec hw, substTm_openTmRec hw]

/-- Substitution commutes with closing a different variable not free in the substitute. -/
public theorem substTm_closeTmRec {t u : Term} {k x y : ℕ}
    (hxy : x ≠ y) (hyu : y ∉ u.fv) :
    (t.closeTmRec k y).substTm x u = (t.substTm x u).closeTmRec k y := by
  induction t generalizing k with
  | bvar _ => rfl
  | fvar z =>
    simp only [closeTmRec, substTm]
    by_cases hzy : z = y
    · subst hzy
      simp [Ne.symm hxy, closeTmRec, substTm]
    · simp only [hzy, ↓reduceIte, substTm]
      by_cases hzx : z = x
      · subst hzx
        simp [closeTmRec_of_not_mem_fv hyu]
      · simp [closeTmRec, hzy, hzx]
  | app t s iht ihs => simp [closeTmRec, substTm, iht, ihs]
  | abs t ih => simp [closeTmRec, substTm, ih]
  | pair s t ihs iht => simp [closeTmRec, substTm, ihs, iht]
  | letPair s t ihs iht => simp [closeTmRec, substTm, ihs, iht]

/-- Opening with `u` equals opening with a fresh `fvar x` followed by substituting `x := u`. -/
public theorem openTmRec_eq_substTm {t u : Term} {k x : ℕ} (hx : x ∉ t.fv) (hu : u.LC) :
    t.openTmRec k u = (t.openTmRec k (.fvar x)).substTm x u := by
  rw [substTm_openTmRec hu, substTm_of_not_mem_fv hx]
  simp [substTm]

/-- Closing immediately after opening with a fresh variable recovers the original term. -/
public theorem closeTmRec_openTmRec {t : Term} {k x : ℕ} (hx : x ∉ t.fv) :
    (t.openTmRec k (.fvar x)).closeTmRec k x = t := by
  induction t generalizing k with
  | bvar i =>
    simp only [openTmRec]
    split
    · rename_i h
      simp [closeTmRec, h]
    · rfl
  | fvar y =>
    simp only [fv, Finset.mem_singleton] at hx
    simp [openTmRec, closeTmRec, Ne.symm hx]
  | app t s iht ihs =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [openTmRec, closeTmRec, iht hx.1, ihs hx.2]
  | abs t ih => simp [openTmRec, closeTmRec, ih hx]
  | pair s t ihs iht =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [openTmRec, closeTmRec, ihs hx.1, iht hx.2]
  | letPair s t ihs iht =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [openTmRec, closeTmRec, ihs hx.1, iht hx.2]

/-- Opening a closed term with `u` equals substituting `x := u` when `t` is locally closed at
depth `k`. -/
public theorem openTmRec_closeTmRec {t u : Term} {k x : ℕ} (ht : t.LCAt k) :
    (t.closeTmRec k x).openTmRec k u = t.substTm x u := by
  induction t generalizing k with
  | bvar i =>
    simp only [LCAt] at ht
    simp [closeTmRec, openTmRec, substTm, Nat.ne_of_lt ht]
  | fvar y =>
    simp only [closeTmRec, substTm]
    split <;> simp [openTmRec]
  | app t s iht ihs => simp [closeTmRec, openTmRec, substTm, iht ht.1, ihs ht.2]
  | abs t ih => simp [closeTmRec, openTmRec, substTm, ih ht]
  | pair s t ihs iht => simp [closeTmRec, openTmRec, substTm, ihs ht.1, iht ht.2]
  | letPair s t ihs iht => simp [closeTmRec, openTmRec, substTm, ihs ht.1, iht ht.2]

/-- Opening with a fresh variable `fvar x` is injective. -/
public theorem openTmRec_fvar_inj {t₁ t₂ : Term} {k x : ℕ}
    (h₁ : x ∉ t₁.fv) (h₂ : x ∉ t₂.fv)
    (heq : t₁.openTmRec k (.fvar x) = t₂.openTmRec k (.fvar x)) : t₁ = t₂ := by
  have h := congrArg (fun t ↦ t.closeTmRec k x) heq
  rw [closeTmRec_openTmRec h₁, closeTmRec_openTmRec h₂] at h
  exact h

/-- Free variables of `t.openTmRec k u` are contained in `t.fv ∪ u.fv`. -/
public theorem fv_openTmRec_subset (t u : Term) (k : ℕ) :
    (t.openTmRec k u).fv ⊆ t.fv ∪ u.fv := by
  induction t generalizing k with
  | bvar i =>
    simp only [openTmRec, fv, Finset.empty_union]
    split
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
  | fvar y =>
    simp only [openTmRec, fv]
    exact Finset.subset_union_left
  | app t s iht ihs =>
    simp only [openTmRec, fv]
    exact Finset.union_subset
      (Finset.Subset.trans (iht k) (Finset.union_subset_union_left Finset.subset_union_left))
      (Finset.Subset.trans (ihs k) (Finset.union_subset_union_left Finset.subset_union_right))
  | abs t ih => exact ih (k + 1)
  | pair s t ihs iht =>
    simp only [openTmRec, fv]
    exact Finset.union_subset
      (Finset.Subset.trans (ihs k) (Finset.union_subset_union_left Finset.subset_union_left))
      (Finset.Subset.trans (iht k) (Finset.union_subset_union_left Finset.subset_union_right))
  | letPair s t ihs iht =>
    simp only [openTmRec, fv]
    exact Finset.union_subset
      (Finset.Subset.trans (ihs k) (Finset.union_subset_union_left Finset.subset_union_left))
      (Finset.Subset.trans (iht (k + 2)) (Finset.union_subset_union_left Finset.subset_union_right))

/-- `t.fv ⊆ (t.openTmRec k u).fv` for any `u`. -/
public theorem fv_subset_openTmRec (t u : Term) (k : ℕ) :
    t.fv ⊆ (t.openTmRec k u).fv := by
  induction t generalizing k with
  | bvar _ => exact Finset.empty_subset _
  | fvar _ => exact Finset.Subset.refl _
  | app t s iht ihs =>
    simp only [openTmRec, fv]
    exact Finset.union_subset_union (iht k) (ihs k)
  | abs t ih => exact ih (k + 1)
  | pair s t ihs iht =>
    simp only [openTmRec, fv]
    exact Finset.union_subset_union (ihs k) (iht k)
  | letPair s t ihs iht =>
    simp only [openTmRec, fv]
    exact Finset.union_subset_union (ihs k) (iht (k + 2))

/-- Free variables of `t.closeTmRec k x` equal `t.fv.erase x`. -/
public theorem fv_closeTmRec (t : Term) (k x : ℕ) :
    (t.closeTmRec k x).fv = t.fv.erase x := by
  induction t generalizing k with
  | bvar _ => simp [closeTmRec, fv]
  | fvar y =>
    simp only [closeTmRec, fv]
    by_cases hyx : y = x
    · subst hyx; simp [fv]
    · simp [hyx, fv, Finset.erase_eq_of_notMem, Ne.symm hyx]
  | app t s iht ihs =>
    simp [closeTmRec, fv, iht, ihs, Finset.erase_union_distrib]
  | abs t ih => exact ih (k + 1)
  | pair s t ihs iht =>
    simp [closeTmRec, fv, ihs, iht, Finset.erase_union_distrib]
  | letPair s t ihs iht =>
    simp [closeTmRec, fv, ihs, iht, Finset.erase_union_distrib]

/-- Closing a pair immediately after opening with distinct fresh variables recovers `t`. -/
public theorem closePair_openPair {t : Term} {x y : ℕ}
    (hx : x ∉ t.fv) (hy : y ∉ t.fv) (hxy : x ≠ y) :
    (t.openPair (.fvar x) (.fvar y)).closePair x y = t := by
  have hy' : y ∉ (t.openTmRec 1 (.fvar x)).fv := by
    intro hm
    have hsub := fv_openTmRec_subset t (.fvar x) 1 hm
    simp only [fv, Finset.mem_union, Finset.mem_singleton] at hsub
    exact hsub.elim hy hxy.symm
  unfold openPair closePair
  rw [closeTmRec_openTmRec hy', closeTmRec_openTmRec hx]

/-- Opening `closePair x y t` with `u` and `v` equals sequential substitution when `y ∉ u.fv`. -/
public theorem openPair_closePair {t u v : Term} {x y : ℕ}
    (ht : t.LC) (hu : u.LC) (hxy : x ≠ y) (hyu : y ∉ u.fv) :
    (t.closePair x y).openPair u v = (t.substTm x u).substTm y v := by
  have h1 : (t.closeTmRec 0 y).LCAt 1 := lcAt_closeTmRec ht
  unfold closePair openPair
  rw [openTmRec_closeTmRec h1, substTm_closeTmRec hxy hyu]
  exact openTmRec_closeTmRec (lcAt_substTm ht hu)

/-- Opening a pair with fresh distinct variables is injective. -/
public theorem openPair_fvar_inj {t₁ t₂ : Term} {x y : ℕ}
    (hx₁ : x ∉ t₁.fv) (hy₁ : y ∉ t₁.fv)
    (hx₂ : x ∉ t₂.fv) (hy₂ : y ∉ t₂.fv) (hxy : x ≠ y)
    (heq : t₁.openPair (.fvar x) (.fvar y) = t₂.openPair (.fvar x) (.fvar y)) :
    t₁ = t₂ := by
  have h := congrArg (fun t ↦ t.closePair x y) heq
  rw [closePair_openPair hx₁ hy₁ hxy, closePair_openPair hx₂ hy₂ hxy] at h
  exact h

/-- `IsPureLambda` is preserved by `openTmRec`. -/
public theorem isPureLambda_openTmRec {t u : Term} {k : ℕ}
    (ht : t.IsPureLambda) (hu : u.IsPureLambda) : (t.openTmRec k u).IsPureLambda := by
  induction t generalizing k with
  | bvar i =>
    simp only [openTmRec]
    split
    · exact hu
    · trivial
  | fvar _ => trivial
  | app t s iht ihs => exact ⟨iht ht.1, ihs ht.2⟩
  | abs t ih => exact ih ht
  | pair _ _ => exact ht
  | letPair _ _ => exact ht

/-- `IsPureLambda` is preserved by `closeTmRec`. -/
public theorem isPureLambda_closeTmRec {t : Term} {k x : ℕ}
    (ht : t.IsPureLambda) : (t.closeTmRec k x).IsPureLambda := by
  induction t generalizing k with
  | bvar _ => trivial
  | fvar y =>
    simp only [closeTmRec]
    split <;> trivial
  | app t s iht ihs => exact ⟨iht ht.1, ihs ht.2⟩
  | abs t ih => exact ih ht
  | pair _ _ => exact ht
  | letPair _ _ => exact ht

/-- `IsPureLambda` for `absN`. -/
public theorem isPureLambda_absN {n : ℕ} {t : Term} (ht : t.IsPureLambda) :
    (absN n t).IsPureLambda := by
  induction n with
  | zero => exact ht
  | succ n ih => exact ih

/-- `IsPureLambda` for `appList`. -/
public theorem isPureLambda_appList {t : Term} {ss : List Term}
    (ht : t.IsPureLambda) (hss : ∀ s ∈ ss, s.IsPureLambda) :
    (appList t ss).IsPureLambda := by
  induction ss generalizing t with
  | nil => exact ht
  | cons s ss ih =>
    exact ih ⟨ht, hss s List.mem_cons_self⟩ (fun r hr ↦ hss r (List.mem_cons_of_mem _ hr))

/-- `LC` for `appList`. -/
public theorem lc_appList {t : Term} {ss : List Term}
    (ht : t.LC) (hss : ∀ s ∈ ss, s.LC) : (appList t ss).LC := by
  induction ss generalizing t with
  | nil => exact ht
  | cons s ss ih =>
    exact ih ⟨ht, hss s List.mem_cons_self⟩ (fun r hr ↦ hss r (List.mem_cons_of_mem _ hr))

/-- `LC` for `dupTerm`. -/
public theorem lc_dupTerm {t : Term} (n : ℕ) (ht : t.LC) : (dupTerm n t).LC := by
  match n with
  | 0 => exact ht
  | 1 => exact ht
  | n + 2 => exact ⟨ht, lc_dupTerm (n + 1) ht⟩

/-- `openTmRec` distributes over `appList`. -/
public theorem openTmRec_appList (k : ℕ) (u t : Term) (ss : List Term) :
    (appList t ss).openTmRec k u =
      appList (t.openTmRec k u) (ss.map (fun s ↦ s.openTmRec k u)) := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih => exact ih (.app t s)

/-- `closeTmRec` distributes over `appList`. -/
public theorem closeTmRec_appList (k x : ℕ) (t : Term) (ss : List Term) :
    (appList t ss).closeTmRec k x =
      appList (t.closeTmRec k x) (ss.map (fun s ↦ s.closeTmRec k x)) := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih => exact ih (.app t s)

/-- `fv` of a bound variable. -/
@[simp] public theorem fv_bvar (k : ℕ) : (Term.bvar k).fv = ∅ := rfl
/-- `fv` of a free variable. -/
@[simp] public theorem fv_fvar (x : ℕ) : (Term.fvar x).fv = {x} := rfl
/-- `fv` of an application. -/
@[simp] public theorem fv_app (t s : Term) : (Term.app t s).fv = t.fv ∪ s.fv := rfl
/-- `fv` of an abstraction. -/
@[simp] public theorem fv_abs (t : Term) : (Term.abs t).fv = t.fv := rfl
/-- `fv` of a pair. -/
@[simp] public theorem fv_pair (s t : Term) : (Term.pair s t).fv = s.fv ∪ t.fv := rfl
/-- `fv` of a `letPair`. -/
@[simp] public theorem fv_letPair (s t : Term) : (Term.letPair s t).fv = s.fv ∪ t.fv := rfl

/-- `openTmRec` on a bound variable. -/
@[simp] public theorem openTmRec_bvar (k : ℕ) (u : Term) (i : ℕ) :
    (Term.bvar i).openTmRec k u = if i = k then u else .bvar i := rfl
/-- `openTmRec` on a free variable. -/
@[simp] public theorem openTmRec_fvar (k : ℕ) (u : Term) (x : ℕ) :
    (Term.fvar x).openTmRec k u = .fvar x := rfl
/-- `openTmRec` on an application. -/
@[simp] public theorem openTmRec_app (k : ℕ) (u t s : Term) :
    (Term.app t s).openTmRec k u = .app (t.openTmRec k u) (s.openTmRec k u) := rfl
/-- `openTmRec` on an abstraction. -/
@[simp] public theorem openTmRec_abs (k : ℕ) (u t : Term) :
    (Term.abs t).openTmRec k u = .abs (t.openTmRec (k + 1) u) := rfl
/-- `openTmRec` on a pair. -/
@[simp] public theorem openTmRec_pair (k : ℕ) (u s t : Term) :
    (Term.pair s t).openTmRec k u = .pair (s.openTmRec k u) (t.openTmRec k u) := rfl
/-- `openTmRec` on a `letPair`. -/
@[simp] public theorem openTmRec_letPair (k : ℕ) (u s t : Term) :
    (Term.letPair s t).openTmRec k u = .letPair (s.openTmRec k u) (t.openTmRec (k + 2) u) := rfl

/-- `openTm` on a bound variable. -/
@[simp] public theorem openTm_bvar (u : Term) (i : ℕ) :
    (Term.bvar i).openTm u = if i = 0 then u else .bvar i := rfl
/-- `openTm` on a free variable. -/
@[simp] public theorem openTm_fvar (u : Term) (x : ℕ) : (Term.fvar x).openTm u = .fvar x := rfl
/-- `openTm` on an application. -/
@[simp] public theorem openTm_app (u t s : Term) :
    (Term.app t s).openTm u = .app (t.openTm u) (s.openTm u) := rfl
/-- `openTm` on an abstraction. -/
@[simp] public theorem openTm_abs (u t : Term) :
    (Term.abs t).openTm u = .abs (t.openTmRec 1 u) := rfl
/-- `openTm` on a pair. -/
@[simp] public theorem openTm_pair (u s t : Term) :
    (Term.pair s t).openTm u = .pair (s.openTm u) (t.openTm u) := rfl
/-- `openTm` on a `letPair`. -/
@[simp] public theorem openTm_letPair (u s t : Term) :
    (Term.letPair s t).openTm u = .letPair (s.openTm u) (t.openTmRec 2 u) := rfl
/-- `openTm` on a locally closed term is the identity. -/
public theorem openTm_of_lc {t u : Term} (h : t.LC) : t.openTm u = t :=
  openTmRec_of_lc h 0
/-- `openTm` distributes over `appList`. -/
public theorem openTm_appList (u t : Term) (ss : List Term) :
    (appList t ss).openTm u = appList (t.openTm u) (ss.map fun s ↦ s.openTm u) :=
  openTmRec_appList 0 u t ss
/-- Characterization of `openTm` as `openTmRec 0`. -/
public theorem openTm_eq_openTmRec (t u : Term) : t.openTm u = t.openTmRec 0 u := rfl
/-- Substitution distributes over `openTm` when `u` is locally closed. -/
public theorem substTm_openTm {t s u : Term} {x : ℕ} (hu : u.LC) :
    (t.openTm s).substTm x u = (t.substTm x u).openTm (s.substTm x u) :=
  substTm_openTmRec hu

/-- `openPair` on a bound variable. -/
@[simp] public theorem openPair_bvar (u v : Term) (i : ℕ) :
    (Term.bvar i).openPair u v = if i = 1 then u.openTm v else if i = 0 then v else .bvar i := by
  simp only [openPair, openTmRec, openTm]
  split <;> simp [openTmRec]
/-- `openPair` on a free variable. -/
@[simp] public theorem openPair_fvar (u v : Term) (x : ℕ) :
    (Term.fvar x).openPair u v = .fvar x := rfl
/-- `openPair` on an application. -/
@[simp] public theorem openPair_app (u v t s : Term) :
    (Term.app t s).openPair u v = .app (t.openPair u v) (s.openPair u v) := rfl
/-- `openPair` on an abstraction. -/
@[simp] public theorem openPair_abs (u v t : Term) :
    (Term.abs t).openPair u v = .abs ((t.openTmRec 2 u).openTmRec 1 v) := rfl
/-- `openPair` on a pair. -/
@[simp] public theorem openPair_pair (u v s t : Term) :
    (Term.pair s t).openPair u v = .pair (s.openPair u v) (t.openPair u v) := rfl
/-- `openPair` on a `letPair`. -/
@[simp] public theorem openPair_letPair (u v s t : Term) :
    (Term.letPair s t).openPair u v =
      .letPair (s.openPair u v) ((t.openTmRec 3 u).openTmRec 2 v) := rfl
/-- `openPair` on a locally closed term is the identity. -/
public theorem openPair_of_lc {t u v : Term} (h : t.LC) : t.openPair u v = t := by
  simp only [openPair, openTmRec_of_lc h]
/-- Characterization of `openPair` as two nested `openTmRec` calls. -/
public theorem openPair_eq_openTmRec (t u v : Term) :
    t.openPair u v = (t.openTmRec 1 u).openTmRec 0 v := rfl

/-- `closeTmRec` on a bound variable. -/
@[simp] public theorem closeTmRec_bvar (k x i : ℕ) : (Term.bvar i).closeTmRec k x = .bvar i := rfl
/-- `closeTmRec` on a free variable. -/
@[simp] public theorem closeTmRec_fvar (k x y : ℕ) :
    (Term.fvar y).closeTmRec k x = if y = x then .bvar k else .fvar y := rfl
/-- `closeTmRec` on an application. -/
@[simp] public theorem closeTmRec_app (k x : ℕ) (t s : Term) :
    (Term.app t s).closeTmRec k x = .app (t.closeTmRec k x) (s.closeTmRec k x) := rfl
/-- `closeTmRec` on an abstraction. -/
@[simp] public theorem closeTmRec_abs (k x : ℕ) (t : Term) :
    (Term.abs t).closeTmRec k x = .abs (t.closeTmRec (k + 1) x) := rfl
/-- `closeTmRec` on a pair. -/
@[simp] public theorem closeTmRec_pair (k x : ℕ) (s t : Term) :
    (Term.pair s t).closeTmRec k x = .pair (s.closeTmRec k x) (t.closeTmRec k x) := rfl
/-- `closeTmRec` on a `letPair`. -/
@[simp] public theorem closeTmRec_letPair (k x : ℕ) (s t : Term) :
    (Term.letPair s t).closeTmRec k x = .letPair (s.closeTmRec k x) (t.closeTmRec (k + 2) x) := rfl

/-- `closeTm` on a bound variable. -/
@[simp] public theorem closeTm_bvar (x i : ℕ) : (Term.bvar i).closeTm x = .bvar i := rfl
/-- `closeTm` on a free variable. -/
@[simp] public theorem closeTm_fvar (x y : ℕ) :
    (Term.fvar y).closeTm x = if y = x then .bvar 0 else .fvar y := rfl
/-- `closeTm` on an application. -/
@[simp] public theorem closeTm_app (x : ℕ) (t s : Term) :
    (Term.app t s).closeTm x = .app (t.closeTm x) (s.closeTm x) := rfl
/-- `closeTm` on an abstraction. -/
@[simp] public theorem closeTm_abs (x : ℕ) (t : Term) :
    (Term.abs t).closeTm x = .abs (t.closeTmRec 1 x) := rfl
/-- `closeTm` on a pair. -/
@[simp] public theorem closeTm_pair (x : ℕ) (s t : Term) :
    (Term.pair s t).closeTm x = .pair (s.closeTm x) (t.closeTm x) := rfl
/-- `closeTm` on a `letPair`. -/
@[simp] public theorem closeTm_letPair (x : ℕ) (s t : Term) :
    (Term.letPair s t).closeTm x = .letPair (s.closeTm x) (t.closeTmRec 2 x) := rfl
/-- Closing after opening at `0` with a fresh variable recovers the original term. -/
public theorem closeTm_openTm {t : Term} {x : ℕ} (hx : x ∉ t.fv) :
    (t.openTm (.fvar x)).closeTm x = t :=
  closeTmRec_openTmRec hx
/-- Opening after closing at `0` equals free-variable substitution on a locally closed term. -/
public theorem openTm_closeTm {t u : Term} {x : ℕ} (ht : t.LC) :
    (t.closeTm x).openTm u = t.substTm x u :=
  openTmRec_closeTmRec ht
/-- Characterization of `closeTm` as `closeTmRec 0`. -/
public theorem closeTm_eq_closeTmRec (t : Term) (x : ℕ) : t.closeTm x = t.closeTmRec 0 x := rfl

/-- `substTm` on a bound variable. -/
@[simp] public theorem substTm_bvar (x : ℕ) (u : Term) (i : ℕ) :
    (Term.bvar i).substTm x u = .bvar i := rfl
/-- `substTm` on a free variable. -/
@[simp] public theorem substTm_fvar (x : ℕ) (u : Term) (y : ℕ) :
    (Term.fvar y).substTm x u = if y = x then u else .fvar y := rfl
/-- `substTm` on an application. -/
@[simp] public theorem substTm_app (x : ℕ) (u t s : Term) :
    (Term.app t s).substTm x u = .app (t.substTm x u) (s.substTm x u) := rfl
/-- `substTm` on an abstraction. -/
@[simp] public theorem substTm_abs (x : ℕ) (u t : Term) :
    (Term.abs t).substTm x u = .abs (t.substTm x u) := rfl
/-- `substTm` on a pair. -/
@[simp] public theorem substTm_pair (x : ℕ) (u s t : Term) :
    (Term.pair s t).substTm x u = .pair (s.substTm x u) (t.substTm x u) := rfl
/-- `substTm` on a `letPair`. -/
@[simp] public theorem substTm_letPair (x : ℕ) (u s t : Term) :
    (Term.letPair s t).substTm x u = .letPair (s.substTm x u) (t.substTm x u) := rfl

/-- `LCAt` for a bound variable. -/
@[simp] public theorem lcAt_bvar_iff (k n : ℕ) : (Term.bvar k).LCAt n ↔ k < n := Iff.rfl
/-- Bound variable `k < n` is locally closed at depth `n`. -/
public theorem lcAt_bvar_of_lt {k n : ℕ} (h : k < n) : (Term.bvar k).LCAt n := h
/-- `LCAt` for a free variable. -/
@[simp] public theorem lcAt_fvar (x n : ℕ) : (Term.fvar x).LCAt n := trivial
/-- `LCAt` for an abstraction. -/
@[simp] public theorem lcAt_abs_iff (t : Term) (n : ℕ) : (Term.abs t).LCAt n ↔ t.LCAt (n + 1) :=
  Iff.rfl
/-- `LC` for a bound variable is false. -/
@[simp] public theorem lc_bvar_iff (k : ℕ) : (Term.bvar k).LC ↔ False := by
  simp [LC, LCAt]
/-- `LC` for a free variable always holds. -/
@[simp] public theorem lc_fvar (x : ℕ) : (Term.fvar x).LC := trivial
/-- `LC` for an abstraction reduces to `LCAt 1` of the body. -/
@[simp] public theorem lc_abs_iff (t : Term) : (Term.abs t).LC ↔ t.LCAt 1 := Iff.rfl
/-- `LCAt` characterization for an application. -/
public theorem lcAt_app_iff (t s : Term) (n : ℕ) :
    (Term.app t s).LCAt n ↔ t.LCAt n ∧ s.LCAt n := Iff.rfl
/-- `LCAt` characterization for a pair. -/
public theorem lcAt_pair_iff (s t : Term) (n : ℕ) :
    (Term.pair s t).LCAt n ↔ s.LCAt n ∧ t.LCAt n := Iff.rfl
/-- `LCAt` characterization for a `letPair`. -/
public theorem lcAt_letPair_iff (s t : Term) (n : ℕ) :
    (Term.letPair s t).LCAt n ↔ s.LCAt n ∧ t.LCAt (n + 2) := Iff.rfl

/-- `absN` at `0`. -/
@[simp] public theorem absN_zero (t : Term) : absN 0 t = t := rfl
/-- `absN` at `n + 1`. -/
@[simp] public theorem absN_succ (n : ℕ) (t : Term) : absN (n + 1) t = .abs (absN n t) := rfl
/-- `appList` on the empty list. -/
@[simp] public theorem appList_nil (t : Term) : appList t [] = t := rfl
/-- `appList` on a cons list. -/
@[simp] public theorem appList_cons (t s : Term) (ss : List Term) :
    appList t (s :: ss) = appList (.app t s) ss := rfl

end Term

end Papers.arxiv_2603_25337
