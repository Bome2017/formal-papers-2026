/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sathasivam Kalithasan, Viji Z. Thomas, "On
   the decidability of the integrability of finite groups", arXiv:2602.18829 (v1),
   https://arxiv.org/abs/2602.18829v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2602_18829.Basic

import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Data.Fintype.EquivFin
import TauCeti.Computability.Primrec.Bitwise

/-!
# Finite Group Cayley Tables, Sequence Coding, and Effective Invariants (`arXiv:2602.18829`)

Primitive-recursive representation infrastructure for finite groups via flat Cayley tables
`Papers.arxiv_2602_18829.IsGroupTableList`, base-$n$ encodings
`Papers.arxiv_2602_18829.isGroupCode`, bitmask subgroup closures
`Papers.arxiv_2602_18829.codeClosure`, and the Kalithasan–Thomas cardinality bound
`Papers.arxiv_2602_18829.codeBound` supporting `Papers.arxiv_2602_18829.Decidability`.

## Main declarations

- **Flat Cayley tables and realization**: `Papers.arxiv_2602_18829.IsGroupTableList`,
  `Papers.arxiv_2602_18829.isGroupTableList_def`,
  `Papers.arxiv_2602_18829.isGroupTableList_iff`, `Papers.arxiv_2602_18829.CayleyElem`,
  `Papers.arxiv_2602_18829.cayleyElemEquiv`, `Papers.arxiv_2602_18829.groupOfTableList`,
  `Papers.arxiv_2602_18829.tableListOfEquiv`, `Papers.arxiv_2602_18829.mulEquivOfTableRel`.
- **Base-`b` coding and bitmask subsets**: `Papers.arxiv_2602_18829.seqGet`,
  `Papers.arxiv_2602_18829.seqGet_lt`, `Papers.arxiv_2602_18829.primrec_seqGet_of`,
  `Papers.arxiv_2602_18829.baseCode_lt`, `Papers.arxiv_2602_18829.seqGet_baseCode`,
  `Papers.arxiv_2602_18829.maskOfFun`, `Papers.arxiv_2602_18829.maskToFinset`.
- **Group code arithmetic, closure, and effective bound**:
  `Papers.arxiv_2602_18829.tableListToCode`, `Papers.arxiv_2602_18829.codeMul`,
  `Papers.arxiv_2602_18829.codeInv`, `Papers.arxiv_2602_18829.isGroupCode`,
  `Papers.arxiv_2602_18829.groupOfCode`,
  `Papers.arxiv_2602_18829.isGroupCode_tableListToCode`,
  `Papers.arxiv_2602_18829.isIntegrable_tableList_iff_code`,
  `Papers.arxiv_2602_18829.codeClosure`,
  `Papers.arxiv_2602_18829.coe_maskToFinset_codeClosure`,
  `Papers.arxiv_2602_18829.codeBound`, `Papers.arxiv_2602_18829.primrec_codeBound`,
  `Papers.arxiv_2602_18829.codeBound_eq`.

## Source correspondence

- `02.tex`: Introduction quote (`02.tex:108–112`) and Main Corollary
  (`02.tex:113–115`), consumed by `Papers.arxiv_2602_18829.Decidability`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_18829

private lemma mul_add_lt_mul_self {n i j : ℕ} (hi : i < n) (hj : j < n) :
    i * n + j < n * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (i * n)) <| by
    calc i * n + n = (i + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hi

/-! ### 1. Flat Group Cayley Tables and Canonical Group Realization -/

/-- A pair `(n, L) : ℕ × List ℕ` is a valid group Cayley table if `0 < n`, `L.length = n * n`,
all entries `L.getD (i * n + j) 0` lie below `n`, `0` acts as a two-sided identity, multiplication
is associative, and every element below `n` admits a two-sided inverse below `n`. -/
@[expose] def IsGroupTableList (n : ℕ) (L : List ℕ) : Prop :=
  0 < n ∧ L.length = n * n ∧
  (∀ i < n, ∀ j < n, L.getD (i * n + j) 0 < n) ∧
  (∀ i < n, L.getD (0 * n + i) 0 = i ∧ L.getD (i * n + 0) 0 = i) ∧
  (∀ i < n, ∀ j < n, ∀ k < n,
    L.getD ((L.getD (i * n + j) 0) * n + k) 0 =
      L.getD (i * n + L.getD (j * n + k) 0) 0) ∧
  (∀ i < n, ∃ j < n, L.getD (j * n + i) 0 = 0 ∧ L.getD (i * n + j) 0 = 0)

/-- Definitional unfolding of `Papers.arxiv_2602_18829.IsGroupTableList`. -/
theorem isGroupTableList_def (n : ℕ) (L : List ℕ) :
    IsGroupTableList n L =
      (0 < n ∧ L.length = n * n ∧
      (∀ i < n, ∀ j < n, L.getD (i * n + j) 0 < n) ∧
      (∀ i < n, L.getD (0 * n + i) 0 = i ∧ L.getD (i * n + 0) 0 = i) ∧
      (∀ i < n, ∀ j < n, ∀ k < n,
        L.getD ((L.getD (i * n + j) 0) * n + k) 0 =
          L.getD (i * n + L.getD (j * n + k) 0) 0) ∧
      (∀ i < n, ∃ j < n, L.getD (j * n + i) 0 = 0 ∧ L.getD (i * n + j) 0 = 0)) :=
  rfl

/-- Characterization of `Papers.arxiv_2602_18829.IsGroupTableList`. -/
@[simp, grind =]
theorem isGroupTableList_iff (n : ℕ) (L : List ℕ) :
    IsGroupTableList n L ↔
      0 < n ∧ L.length = n * n ∧
      (∀ i < n, ∀ j < n, L.getD (i * n + j) 0 < n) ∧
      (∀ i < n, L.getD (0 * n + i) 0 = i ∧ L.getD (i * n + 0) 0 = i) ∧
      (∀ i < n, ∀ j < n, ∀ k < n,
        L.getD ((L.getD (i * n + j) 0) * n + k) 0 =
          L.getD (i * n + L.getD (j * n + k) 0) 0) ∧
      (∀ i < n, ∃ j < n, L.getD (j * n + i) 0 = 0 ∧ L.getD (i * n + j) 0 = 0) :=
  Iff.rfl

/-- Decidability instance for `Papers.arxiv_2602_18829.IsGroupTableList`. -/
instance instDecidableIsGroupTableList (n : ℕ) (L : List ℕ) :
    Decidable (IsGroupTableList n L) :=
  inferInstanceAs (Decidable
    (0 < n ∧ L.length = n * n ∧
    (∀ i < n, ∀ j < n, L.getD (i * n + j) 0 < n) ∧
    (∀ i < n, L.getD (0 * n + i) 0 = i ∧ L.getD (i * n + 0) 0 = i) ∧
    (∀ i < n, ∀ j < n, ∀ k < n,
      L.getD ((L.getD (i * n + j) 0) * n + k) 0 =
        L.getD (i * n + L.getD (j * n + k) 0) 0) ∧
    (∀ i < n, ∃ j < n, L.getD (j * n + i) 0 = 0 ∧ L.getD (i * n + j) 0 = 0)))

/-- Canonical wrapper around `Fin n` used as the carrier for Cayley-table group structures
without colliding with global `Fin` arithmetic instances. -/
@[ext]
structure CayleyElem (n : ℕ) where
  /-- Underlying `Fin n` index of the Cayley-table element. -/
  toFin : Fin n

/-- Equality on `Papers.arxiv_2602_18829.CayleyElem n` reduces to equality of underlying
natural-number values. -/
theorem CayleyElem.val_ext {n : ℕ} {a b : CayleyElem n} (h : a.toFin.1 = b.toFin.1) :
    a = b :=
  CayleyElem.ext (Fin.ext h)

/-- Canonical equivalence between `Papers.arxiv_2602_18829.CayleyElem n` and `Fin n`. -/
@[expose] def cayleyElemEquiv (n : ℕ) : CayleyElem n ≃ Fin n where
  toFun := CayleyElem.toFin
  invFun := CayleyElem.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem cayleyElemEquiv_apply (n : ℕ) (x : CayleyElem n) :
    cayleyElemEquiv n x = x.toFin :=
  rfl

@[simp]
theorem cayleyElemEquiv_symm_apply (n : ℕ) (i : Fin n) :
    (cayleyElemEquiv n).symm i = ⟨i⟩ :=
  rfl

/-- Decidable equality on `Papers.arxiv_2602_18829.CayleyElem n`. -/
instance instDecidableEqCayleyElem (n : ℕ) : DecidableEq (CayleyElem n) :=
  fun a b ↦ decidable_of_iff (a.toFin = b.toFin)
    ⟨fun h ↦ CayleyElem.ext h, fun h ↦ congrArg CayleyElem.toFin h⟩

/-- `Fintype` instance on `Papers.arxiv_2602_18829.CayleyElem n` transported from `Fin n`. -/
instance instFintypeCayleyElem (n : ℕ) : Fintype (CayleyElem n) :=
  Fintype.ofEquiv (Fin n) (cayleyElemEquiv n).symm

/-- The cardinality of `Papers.arxiv_2602_18829.CayleyElem n` equals `n`. -/
@[simp]
theorem card_cayleyElem (n : ℕ) : Fintype.card (CayleyElem n) = n := by
  rw [Fintype.card_congr (cayleyElemEquiv n), Fintype.card_fin]

private def tableListInvRel (p : (ℕ × List ℕ) × ℕ) (j : ℕ) : Prop :=
  p.1.2.getD (j * p.1.1 + p.2) 0 = 0 ∧ p.1.2.getD (p.2 * p.1.1 + j) 0 = 0

private instance (p : (ℕ × List ℕ) × ℕ) : DecidablePred (tableListInvRel p) :=
  fun j ↦ inferInstanceAs (Decidable
    (p.1.2.getD (j * p.1.1 + p.2) 0 = 0 ∧ p.1.2.getD (p.2 * p.1.1 + j) 0 = 0))

private def tableListInv (n : ℕ) (L : List ℕ) (i : ℕ) : ℕ :=
  Nat.boundedMin (fun q ↦ q.1.1) tableListInvRel ((n, L), i)

private lemma tableListInv_spec {n : ℕ} {L : List ℕ} (h : IsGroupTableList n L) {i : ℕ}
    (hi : i < n) :
    tableListInv n L i < n ∧
      L.getD (tableListInv n L i * n + i) 0 = 0 ∧
      L.getD (i * n + tableListInv n L i) 0 = 0 := by
  have hex : ∃ j < n, tableListInvRel ((n, L), i) j := h.2.2.2.2.2 i hi
  have hlt : tableListInv n L i < n :=
    (Nat.boundedMin_lt_iff (fun q ↦ q.1.1) tableListInvRel ((n, L), i)).mpr hex
  have hrel := Nat.boundedMin_spec (b := fun q ↦ q.1.1) (R := tableListInvRel)
    (a := ((n, L), i)) hex
  exact ⟨hlt, hrel.1, hrel.2⟩

/-- Realizes a valid Cayley table `(n, L)` as a `Group` structure on
`Papers.arxiv_2602_18829.CayleyElem n`. -/
@[instance_reducible]
def groupOfTableList {n : ℕ} {L : List ℕ} (h : IsGroupTableList n L) : Group (CayleyElem n) where
  one := ⟨⟨0, h.1⟩⟩
  mul a b := ⟨⟨L.getD (a.toFin.1 * n + b.toFin.1) 0, h.2.2.1 a.toFin.1 a.toFin.2 b.toFin.1
    b.toFin.2⟩⟩
  inv a := ⟨⟨tableListInv n L a.toFin.1, (tableListInv_spec h a.toFin.2).1⟩⟩
  mul_assoc a b c :=
    CayleyElem.val_ext (h.2.2.2.2.1 a.toFin.1 a.toFin.2 b.toFin.1 b.toFin.2 c.toFin.1 c.toFin.2)
  one_mul a := CayleyElem.val_ext (h.2.2.2.1 a.toFin.1 a.toFin.2).1
  mul_one a := CayleyElem.val_ext (h.2.2.2.1 a.toFin.1 a.toFin.2).2
  inv_mul_cancel a := CayleyElem.val_ext (tableListInv_spec h a.toFin.2).2.1

/-- Multiplication equation for `Papers.arxiv_2602_18829.groupOfTableList`. -/
theorem groupOfTableList_mul_val {n : ℕ} {L : List ℕ} (h : IsGroupTableList n L)
    (a b : CayleyElem n) :
    let _ := groupOfTableList h
    (a * b).toFin.1 = L.getD (a.toFin.1 * n + b.toFin.1) 0 := by
  rfl

/-- Composes a bijection `e : G ≃ Fin n` with a transposition so `1 : G` maps to `0 : Fin n`. -/
def normEquiv {G : Type*} [Group G] (n : ℕ) (hn : 0 < n) (e : G ≃ Fin n) : G ≃ Fin n :=
  e.trans (Equiv.swap ⟨0, hn⟩ (e 1))

/-- Definitional unfolding of `Papers.arxiv_2602_18829.normEquiv`. -/
theorem normEquiv_def {G : Type*} [Group G] (n : ℕ) (hn : 0 < n) (e : G ≃ Fin n) :
    normEquiv n hn e = e.trans (Equiv.swap ⟨0, hn⟩ (e 1)) := by
  unfold normEquiv
  rfl

/-- `Papers.arxiv_2602_18829.normEquiv` sends the identity element `1 : G` to `0 : Fin n`. -/
@[simp]
theorem normEquiv_one {G : Type*} [Group G] (n : ℕ) (hn : 0 < n) (e : G ≃ Fin n) :
    normEquiv n hn e 1 = ⟨0, hn⟩ := by
  simp [normEquiv]

/-- The inverse of `Papers.arxiv_2602_18829.normEquiv` sends `0 : Fin n` to `1 : G`. -/
@[simp]
theorem normEquiv_symm_zero {G : Type*} [Group G] (n : ℕ) (hn : 0 < n) (e : G ≃ Fin n) :
    (normEquiv n hn e).symm ⟨0, hn⟩ = 1 :=
  (normEquiv n hn e).symm_apply_eq.mpr (normEquiv_one n hn e).symm

/-- Builds the flat `n * n` Cayley-table list of a group `G` along a normalized bijection
`Papers.arxiv_2602_18829.normEquiv n hn e : G ≃ Fin n`. -/
def tableListOfEquiv {G : Type*} [Group G] (n : ℕ) (hn : 0 < n) (e : G ≃ Fin n) : List ℕ :=
  let e₀ := normEquiv n hn e
  (List.finRange (n * n)).map fun k ↦
    (e₀ (e₀.symm ⟨k.1 / n, Nat.div_lt_of_lt_mul k.2⟩ *
      e₀.symm ⟨k.1 % n, Nat.mod_lt k.1 hn⟩)).1

/-- Length of `Papers.arxiv_2602_18829.tableListOfEquiv`. -/
@[simp]
theorem length_tableListOfEquiv {G : Type*} [Group G] (n : ℕ) (hn : 0 < n) (e : G ≃ Fin n) :
    (tableListOfEquiv n hn e).length = n * n := by
  simp [tableListOfEquiv]

/-- Entry `(i, j)` of `Papers.arxiv_2602_18829.tableListOfEquiv n hn e` equals the index of the
product of elements indexed by `i` and `j`. -/
theorem getD_tableListOfEquiv {G : Type*} [Group G] (n : ℕ) (hn : 0 < n) (e : G ≃ Fin n)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    (tableListOfEquiv n hn e).getD (i * n + j) 0 =
      (normEquiv n hn e ((normEquiv n hn e).symm ⟨i, hi⟩ *
        (normEquiv n hn e).symm ⟨j, hj⟩)).1 := by
  have hij : i * n + j < n * n := mul_add_lt_mul_self hi hj
  have hlen : i * n + j < (tableListOfEquiv n hn e).length := by
    simpa [tableListOfEquiv] using hij
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp only [tableListOfEquiv, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  have hdiv_nat : (i * n + j) / n = i := by
    rw [Nat.mul_comm i n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero]
  have hmod_nat : (i * n + j) % n = j := by
    rw [Nat.mul_comm i n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  exact congrArg (fun x ↦ (normEquiv n hn e x).1)
    (congrArg₂ (· * ·) (congrArg (normEquiv n hn e).symm (Fin.ext hdiv_nat))
      (congrArg (normEquiv n hn e).symm (Fin.ext hmod_nat)))

/-- The Cayley-table list produced by `Papers.arxiv_2602_18829.tableListOfEquiv` satisfies
`Papers.arxiv_2602_18829.IsGroupTableList`. -/
theorem isGroupTableList_tableListOfEquiv {G : Type*} [Group G] (n : ℕ) (hn : 0 < n)
    (e : G ≃ Fin n) : IsGroupTableList n (tableListOfEquiv n hn e) := by
  let e₀ := normEquiv n hn e
  refine ⟨hn, length_tableListOfEquiv n hn e, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    rw [getD_tableListOfEquiv n hn e hi hj]
    exact (e₀ _).2
  · intro i hi
    rw [getD_tableListOfEquiv n hn e hn hi, getD_tableListOfEquiv n hn e hi hn,
      normEquiv_symm_zero, one_mul, mul_one, Equiv.apply_symm_apply]
    exact ⟨rfl, rfl⟩
  · intro i hi j hj k hk
    have hij_lt : (tableListOfEquiv n hn e).getD (i * n + j) 0 < n := by
      rw [getD_tableListOfEquiv n hn e hi hj]; exact (e₀ _).2
    have hjk_lt : (tableListOfEquiv n hn e).getD (j * n + k) 0 < n := by
      rw [getD_tableListOfEquiv n hn e hj hk]; exact (e₀ _).2
    rw [getD_tableListOfEquiv n hn e hij_lt hk, getD_tableListOfEquiv n hn e hi hjk_lt]
    have hl : (⟨(tableListOfEquiv n hn e).getD (i * n + j) 0, hij_lt⟩ : Fin n) =
        e₀ (e₀.symm ⟨i, hi⟩ * e₀.symm ⟨j, hj⟩) :=
      Fin.ext (getD_tableListOfEquiv n hn e hi hj)
    have hr : (⟨(tableListOfEquiv n hn e).getD (j * n + k) 0, hjk_lt⟩ : Fin n) =
        e₀ (e₀.symm ⟨j, hj⟩ * e₀.symm ⟨k, hk⟩) :=
      Fin.ext (getD_tableListOfEquiv n hn e hj hk)
    rw [hl, hr]
    change (e₀ (e₀.symm (e₀ (e₀.symm ⟨i, hi⟩ * e₀.symm ⟨j, hj⟩)) * e₀.symm ⟨k, hk⟩)).1 =
      (e₀ (e₀.symm ⟨i, hi⟩ * e₀.symm (e₀ (e₀.symm ⟨j, hj⟩ * e₀.symm ⟨k, hk⟩)))).1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_assoc]
  · intro i hi
    refine ⟨(e₀ (e₀.symm ⟨i, hi⟩)⁻¹).1, (e₀ _).2, ?_, ?_⟩
    · rw [getD_tableListOfEquiv n hn e (e₀ _).2 hi]
      change (e₀ (e₀.symm (e₀ (e₀.symm ⟨i, hi⟩)⁻¹) * e₀.symm ⟨i, hi⟩)).1 = 0
      rw [Equiv.symm_apply_apply, inv_mul_cancel, normEquiv_one]
    · rw [getD_tableListOfEquiv n hn e hi (e₀ _).2]
      change (e₀ (e₀.symm ⟨i, hi⟩ * e₀.symm (e₀ (e₀.symm ⟨i, hi⟩)⁻¹))).1 = 0
      rw [Equiv.symm_apply_apply, mul_inv_cancel, normEquiv_one]

/-- Upgrades a table-compatibility bijection `G ≃ Fin n` into a multiplicative isomorphism
`G ≃* CayleyElem n` against `Papers.arxiv_2602_18829.groupOfTableList`. -/
def mulEquivOfTableRel {n : ℕ} {L : List ℕ} (hL : IsGroupTableList n L)
    {G : Type*} [instG : Group G] (e : G ≃ Fin n)
    (hmul : ∀ x y : G, (e (x * y)).1 = L.getD ((e x).1 * n + (e y).1) 0) :
    @MulEquiv G (CayleyElem n) instG.toDivInvMonoid.toMonoid.toMul
      (groupOfTableList hL).toDivInvMonoid.toMonoid.toMul :=
  @MulEquiv.mk G (CayleyElem n) instG.toDivInvMonoid.toMonoid.toMul
    (groupOfTableList hL).toDivInvMonoid.toMonoid.toMul
    (e.trans (cayleyElemEquiv n).symm)
    (fun a b ↦ CayleyElem.val_ext (hmul a b))

/-- Integrability is preserved across a Cayley-table realization `G ≃ Fin n`. -/
theorem isIntegrable_iff_tableFin_of_rel {n : ℕ} {L : List ℕ} (hL : IsGroupTableList n L)
    {G : Type*} [instG : Group G] (e : G ≃ Fin n)
    (hmul : ∀ x y : G, (e (x * y)).1 = L.getD ((e x).1 * n + (e y).1) 0) :
    IsIntegrable G ↔ @IsIntegrable (CayleyElem n) (groupOfTableList hL) :=
  @isIntegrable_congr G (CayleyElem n) instG (groupOfTableList hL) (mulEquivOfTableRel hL e hmul)

/-! ### 2. Primitive-Recursive Combinators, Base-`b` Sequence Coding, and Bitmasks -/

private lemma primrecPred_imp {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a ↦ p a → q a :=
  (hp.not.or hq).of_eq fun _ ↦ imp_iff_not_or.symm

private lemma primrecPred_eq_of {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a ↦ f a = g a :=
  Primrec.eq.comp hf hg

private lemma primrecPred_lt_of {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a ↦ f a < g a :=
  Primrec.nat_lt.comp hf hg

private lemma primrecPred_testBit_of {α : Type*} [Primcodable α] {m k : α → ℕ}
    (hm : Primrec m) (hk : Primrec k) :
    PrimrecPred fun a ↦ (m a).testBit (k a) = true :=
  primrecPred_eq_of (Primrec.nat_testBit.comp hm hk) (Primrec.const true)

/-- Extracts the `i`-th base-`b` digit `(code / b ^ i) % b` of a packed natural number. -/
def seqGet (b code i : ℕ) : ℕ :=
  (code / b ^ i) % b

/-- Every extracted base-`b` digit lies strictly below `b` when `0 < b`. -/
theorem seqGet_lt {b code i : ℕ} (hb : 0 < b) : seqGet b code i < b :=
  Nat.mod_lt _ hb

/-- Composition rule showing `Papers.arxiv_2602_18829.seqGet` is primitive recursive. -/
theorem primrec_seqGet_of {α : Type*} [Primcodable α] {b code i : α → ℕ}
    (hb : Primrec b) (hc : Primrec code) (hi : Primrec i) :
    Primrec fun a ↦ seqGet (b a) (code a) (i a) :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp hc (Primrec.nat_pow.comp hb hi)) hb

/-- Upper bound `b ^ m` on a length-`m` base-`b` sum whose digits lie below `b`. -/
theorem baseCode_lt (b m : ℕ) (a : ℕ → ℕ) (ha : ∀ i < m, a i < b) :
    (∑ i ∈ Finset.range m, a i * b ^ i) < b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hlt := ih fun i hi ↦ ha i (Nat.lt_succ_of_lt hi)
    have ham : a m + 1 ≤ b := ha m (Nat.lt_succ_self m)
    calc
      (∑ i ∈ Finset.range m, a i * b ^ i) + a m * b ^ m
          < b ^ m + a m * b ^ m := Nat.add_lt_add_right hlt _
      _ = (a m + 1) * b ^ m := by ring
      _ ≤ b * b ^ m := Nat.mul_le_mul_right _ ham
      _ = b ^ m * b := mul_comm _ _

/-- Digit extraction `Papers.arxiv_2602_18829.seqGet` recovers `a i` from a length-`m` base-`b`
encoding when `i < m` and all digits satisfy `a j < b`. -/
theorem seqGet_baseCode {b m : ℕ} (hb : 0 < b) (a : ℕ → ℕ) (ha : ∀ i < m, a i < b)
    {i : ℕ} (hi : i < m) :
    seqGet b (∑ j ∈ Finset.range m, a j * b ^ j) i = a i := by
  let L : ℕ := ∑ j ∈ Finset.range i, a j * b ^ j
  let U : ℕ := ∑ j ∈ Finset.Ico (i + 1) m, a j * b ^ (j - (i + 1))
  have hsplit : Finset.range m =
      Finset.range i ∪ insert i (Finset.Ico (i + 1) m) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.range i) (insert i (Finset.Ico (i + 1) m)) := by
    rw [Finset.disjoint_left]
    intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hdisj2 : i ∉ Finset.Ico (i + 1) m := by simp
  have hsum : (∑ j ∈ Finset.range m, a j * b ^ j) = L + (a i + b * U) * b ^ i := by
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hdisj2]
    have hU : ∑ j ∈ Finset.Ico (i + 1) m, a j * b ^ j = (b * U) * b ^ i := by
      rw [mul_comm b U, mul_assoc U b _]
      clear hsplit hdisj1 hdisj2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [← pow_succ' b i, mul_assoc (a j), ← pow_add, Nat.sub_add_cancel hij]
    rw [hU]
    ring
  have hL_lt : L < b ^ i := baseCode_lt b i a fun j hj ↦ ha j (hj.trans hi)
  have hdiv : (L + (a i + b * U) * b ^ i) / b ^ i = a i + b * U := by
    rw [Nat.add_mul_div_right _ _ (pow_pos hb i), Nat.div_eq_of_lt hL_lt, zero_add]
  dsimp only [seqGet]
  rw [hsum, hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha i hi)]

private lemma seqGet_succ {b c i : ℕ} : seqGet b c (i + 1) = seqGet b (c / b) i := by
  simp only [seqGet, pow_succ', ← Nat.div_div_eq_div_mul]

private lemma sum_range_seqGet_mul_pow {b m c : ℕ} (hc : c < b ^ m) :
    ∑ i ∈ Finset.range m, seqGet b c i * b ^ i = c := by
  induction m generalizing c with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hc
    simp [hc]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hlt : c / b < b ^ m := by
      rw [pow_succ'] at hc
      exact Nat.div_lt_of_lt_mul hc
    have hsum : ∑ i ∈ Finset.range m, seqGet b c (i + 1) * b ^ (i + 1) = (c / b) * b := by
      calc
        ∑ i ∈ Finset.range m, seqGet b c (i + 1) * b ^ (i + 1)
            = ∑ i ∈ Finset.range m, (seqGet b (c / b) i * b ^ i) * b := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [seqGet_succ, pow_succ, mul_assoc]
        _ = (∑ i ∈ Finset.range m, seqGet b (c / b) i * b ^ i) * b := by
              rw [← Finset.sum_mul]
        _ = (c / b) * b := by rw [ih hlt]
    rw [hsum]
    simp only [seqGet, pow_zero, Nat.div_one, mul_one]
    rw [mul_comm (c / b) b]
    exact Nat.div_add_mod c b

private lemma baseCode_inj {b m c₁ c₂ : ℕ} (h₁ : c₁ < b ^ m) (h₂ : c₂ < b ^ m)
    (hseq : ∀ i < m, seqGet b c₁ i = seqGet b c₂ i) : c₁ = c₂ := by
  rw [← sum_range_seqGet_mul_pow h₁, ← sum_range_seqGet_mul_pow h₂]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hseq i (Finset.mem_range.mp hi)]

private lemma sum_range_two_pow_lt (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega

/-- Encodes the decidable subset `{i < n | p i}` as a binary natural-number bitmask. -/
def maskOfFun (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : ℕ :=
  ∑ i ∈ Finset.range n, if p i then 2 ^ i else 0

/-- Every bitmask produced by `Papers.arxiv_2602_18829.maskOfFun n p` is strictly below
`2 ^ n`. -/
theorem maskOfFun_lt (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    maskOfFun n p < 2 ^ n := by
  have heq : maskOfFun n p = ∑ i ∈ (Finset.range n).filter p, 2 ^ i := by
    rw [maskOfFun, Finset.sum_filter]
  rw [heq]
  have hle : ∑ i ∈ (Finset.range n).filter p, 2 ^ i ≤ ∑ i ∈ Finset.range n, 2 ^ i :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact hle.trans_lt (sum_range_two_pow_lt n)

/-- Bit `k` of `Papers.arxiv_2602_18829.maskOfFun n p` is set iff `k < n ∧ p k`. -/
@[simp]
theorem testBit_maskOfFun {n k : ℕ} (p : ℕ → Prop) [DecidablePred p] :
    (maskOfFun n p).testBit k = decide (k < n ∧ p k) := by
  have heq : maskOfFun n p = ∑ i ∈ (Finset.range n).filter p, 2 ^ i := by
    rw [maskOfFun, Finset.sum_filter]
  rw [heq, Nat.testBit_sum_two_pow]
  simp only [Finset.mem_filter, Finset.mem_range]

/-- Composition rule showing `Papers.arxiv_2602_18829.maskOfFun` is primitive recursive. -/
theorem primrec_maskOfFun {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Prop}
    [∀ a, DecidablePred (p a)] (hn : Primrec n) (hp : PrimrecRel p) :
    Primrec fun a ↦ maskOfFun (n a) (p a) :=
  Primrec.finset_sum_range hn
    (Primrec.ite hp (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd) (Primrec.const 0)).to₂

/-- Decodes a natural-number bitmask `m` to a subset of
`Papers.arxiv_2602_18829.CayleyElem n`. -/
def maskToFinset (n m : ℕ) : Finset (CayleyElem n) :=
  Finset.univ.filter fun i : CayleyElem n ↦ m.testBit i.toFin.1 = true

/-- Membership characterization for `Papers.arxiv_2602_18829.maskToFinset`. -/
@[simp]
theorem mem_maskToFinset {n m : ℕ} {i : CayleyElem n} :
    i ∈ maskToFinset n m ↔ m.testBit i.toFin.1 = true := by
  simp [maskToFinset]

private def finsetToMask {n : ℕ} (S : Finset (CayleyElem n)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.toFin.1

private lemma testBit_finsetToMask {n : ℕ} (S : Finset (CayleyElem n)) (k : ℕ) :
    (finsetToMask S).testBit k = decide (∃ h : k < n, (⟨⟨k, h⟩⟩ : CayleyElem n) ∈ S) := by
  have heq : finsetToMask S = ∑ i ∈ S.image (fun x : CayleyElem n ↦ x.toFin.1), 2 ^ i := by
    rw [finsetToMask, Finset.sum_image]
    intro x _ y _ hxy
    exact CayleyElem.val_ext hxy
  rw [heq, Nat.testBit_sum_two_pow]
  congr 1
  simp only [Finset.mem_image]
  exact propext ⟨fun ⟨i, hiS, hik⟩ ↦ hik ▸ ⟨i.toFin.2, hiS⟩,
    fun ⟨hk, hkS⟩ ↦ ⟨⟨⟨k, hk⟩⟩, hkS, rfl⟩⟩

private lemma finsetToMask_lt {n : ℕ} (S : Finset (CayleyElem n)) : finsetToMask S < 2 ^ n := by
  have heq : finsetToMask S = maskOfFun n fun k ↦ ∃ h : k < n, (⟨⟨k, h⟩⟩ : CayleyElem n) ∈ S := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_finsetToMask, testBit_maskOfFun]
    congr 1
    exact propext ⟨fun ⟨h, hm⟩ ↦ ⟨h, h, hm⟩, fun ⟨_, h, hm⟩ ↦ ⟨h, hm⟩⟩
  rw [heq]
  exact maskOfFun_lt n _

private lemma maskToFinset_finsetToMask {n : ℕ} (S : Finset (CayleyElem n)) :
    maskToFinset n (finsetToMask S) = S := by
  ext i; rw [mem_maskToFinset, testBit_finsetToMask]; simp [i.toFin.2]

private lemma finsetToMask_maskToFinset {n m : ℕ} (hm : m < 2 ^ n) :
    finsetToMask (maskToFinset n m) = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_finsetToMask]
  by_cases hk : k < n
  · simp [hk, mem_maskToFinset]
  · have hlt : m < 2 ^ k :=
      hm.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk))
    rw [Nat.testBit_eq_false_of_lt hlt]
    simp [hk]

private lemma testBit_ldiff_two_pow (m i x : ℕ) :
    (m.ldiff (2 ^ i)).testBit x = true ↔ m.testBit x = true ∧ x ≠ i := by
  rw [Nat.testBit_ldiff, Nat.testBit_two_pow]
  cases m.testBit x <;> cases h : decide (i = x) <;> simp_all [ne_comm]

private lemma maskToFinset_ldiff {n m i : ℕ} (hi : i < n) :
    maskToFinset n (Nat.ldiff m (2 ^ i)) = (maskToFinset n m).erase ⟨⟨i, hi⟩⟩ := by
  ext ⟨⟨x, hx⟩⟩
  rw [Finset.mem_erase, mem_maskToFinset, mem_maskToFinset, testBit_ldiff_two_pow]
  constructor
  · rintro ⟨hm, hne⟩
    exact ⟨fun h ↦ hne (congrArg (fun z : CayleyElem n ↦ z.toFin.1) h), hm⟩
  · rintro ⟨hne, hm⟩
    exact ⟨hm, fun h ↦ hne (CayleyElem.val_ext h)⟩

private def maskCard (n m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if m.testBit i = true then 1 else 0

private lemma maskCard_eq (n m : ℕ) : maskCard n m = (maskToFinset n m).card := by
  have heq : maskCard n m = ((Finset.range n).filter fun i ↦ m.testBit i = true).card := by
    rw [maskCard, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [heq, maskToFinset]
  refine Finset.card_bij (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩⟩)
    ?_ ?_ ?_
  · intro i hi; simp [(Finset.mem_filter.mp hi).2]
  · intro i₁ _ i₂ _ h; exact congrArg (fun z : CayleyElem n ↦ z.toFin.1) h
  · rintro ⟨⟨i, hi⟩⟩ hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, mem_maskToFinset.mp hx⟩, rfl⟩

private lemma primrec_maskCard_of {α : Type*} [Primcodable α] {n m : α → ℕ}
    (hn : Primrec n) (hm : Primrec m) :
    Primrec fun a ↦ maskCard (n a) (m a) :=
  Primrec.finset_sum_range hn
    (Primrec.ite (primrecPred_testBit_of (hm.comp Primrec.fst) Primrec.snd).primrecRel
      (Primrec.const 1) (Primrec.const 0)).to₂

private lemma testBit_two_pow_sub_one {n k : ℕ} :
    (2 ^ n - 1).testBit k = decide (k < n) := by
  have heq : maskOfFun n (fun _ ↦ True) = 2 ^ n - 1 := by
    dsimp only [maskOfFun]
    simp only [↓reduceIte]
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
  rw [← heq, testBit_maskOfFun]; simp

private lemma finsetToMask_univ (n : ℕ) :
    finsetToMask (Finset.univ : Finset (CayleyElem n)) = 2 ^ n - 1 := by
  apply Nat.eq_of_testBit_eq; intro k; rw [testBit_finsetToMask, testBit_two_pow_sub_one]; simp

/-! ### 3. Base-`n` Table Arithmetic, Closure Engine, and Group Invariants -/

/-- Packs a flat `n * n` Cayley-table list `L` into a single base-`n` natural number. -/
def tableListToCode (n : ℕ) (L : List ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n * n), L.getD k 0 * n ^ k

/-- Binary primitive recursiveness of `Papers.arxiv_2602_18829.tableListToCode`. -/
theorem primrec_tableListToCode : Primrec₂ tableListToCode :=
  Primrec.finset_sum_range (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
    (Primrec.nat_mul.comp ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.nat_pow.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂

/-- Reads entry `(i, j)` of the `n × n` Cayley table encoded in `c`. -/
def codeMul (n c i j : ℕ) : ℕ :=
  seqGet n c (i * n + j)

/-- Definitional unfolding of `Papers.arxiv_2602_18829.codeMul`. -/
theorem codeMul_def (n c i j : ℕ) :
    codeMul n c i j = seqGet n c (i * n + j) := by
  unfold codeMul
  rfl

/-- Composition rule showing `Papers.arxiv_2602_18829.codeMul` is primitive recursive. -/
theorem primrec_codeMul_of {α : Type*} [Primcodable α] {n c i j : α → ℕ}
    (hn : Primrec n) (hc : Primrec c) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a ↦ codeMul (n a) (c a) (i a) (j a) :=
  primrec_seqGet_of hn hc (Primrec.nat_add.comp (Primrec.nat_mul.comp hi hn) hj)

/-- Reading `Papers.arxiv_2602_18829.codeMul` on `Papers.arxiv_2602_18829.tableListToCode n L`
recovers `L.getD (i * n + j) 0` when entries lie below `n`. -/
theorem codeMul_tableListToCode {n : ℕ} {L : List ℕ} (hn : 0 < n)
    (hbdd : ∀ i < n, ∀ j < n, L.getD (i * n + j) 0 < n)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    codeMul n (tableListToCode n L) i j = L.getD (i * n + j) 0 := by
  have hij : i * n + j < n * n := mul_add_lt_mul_self hi hj
  have ha : ∀ k < n * n, L.getD k 0 < n := by
    intro k hk
    have hkm : (k / n) * n + k % n = k := by rw [mul_comm, Nat.div_add_mod]
    rw [← hkm]
    exact hbdd (k / n) (Nat.div_lt_of_lt_mul hk) (k % n) (Nat.mod_lt k hn)
  exact seqGet_baseCode hn (fun k ↦ L.getD k 0) ha hij

/-- Upper bound `n ^ (n * n)` on `Papers.arxiv_2602_18829.tableListToCode n L` when entries lie
below `n`. -/
theorem tableListToCode_lt {n : ℕ} {L : List ℕ} (hn : 0 < n)
    (hbdd : ∀ i < n, ∀ j < n, L.getD (i * n + j) 0 < n) :
    tableListToCode n L < n ^ (n * n) := by
  refine baseCode_lt n (n * n) (fun k ↦ L.getD k 0) fun k hk ↦ ?_
  have hkm : (k / n) * n + k % n = k := by rw [mul_comm, Nat.div_add_mod]
  rw [← hkm]
  exact hbdd (k / n) (Nat.div_lt_of_lt_mul hk) (k % n) (Nat.mod_lt k hn)

/-- Validity predicate on packed base-`n` Cayley-table codes `(n, c)`. -/
@[expose] def isGroupCode (n c : ℕ) : Prop :=
  0 < n ∧ c < n ^ (n * n) ∧
  (∀ i < n, codeMul n c 0 i = i ∧ codeMul n c i 0 = i) ∧
  (∀ i < n, ∀ j < n, ∀ k < n,
    codeMul n c (codeMul n c i j) k = codeMul n c i (codeMul n c j k)) ∧
  (∀ i < n, ∃ j < n, codeMul n c j i = 0 ∧ codeMul n c i j = 0)

/-- Characterization of `Papers.arxiv_2602_18829.isGroupCode`. -/
@[simp]
theorem isGroupCode_iff (n c : ℕ) :
    isGroupCode n c ↔
      0 < n ∧ c < n ^ (n * n) ∧
      (∀ i < n, codeMul n c 0 i = i ∧ codeMul n c i 0 = i) ∧
      (∀ i < n, ∀ j < n, ∀ k < n,
        codeMul n c (codeMul n c i j) k = codeMul n c i (codeMul n c j k)) ∧
      (∀ i < n, ∃ j < n, codeMul n c j i = 0 ∧ codeMul n c i j = 0) :=
  Iff.rfl

/-- Decidable validity of packed base-`n` group codes `Papers.arxiv_2602_18829.isGroupCode`. -/
instance instDecidableIsGroupCode (n c : ℕ) : Decidable (isGroupCode n c) :=
  inferInstanceAs (Decidable
    (0 < n ∧ c < n ^ (n * n) ∧
    (∀ i < n, codeMul n c 0 i = i ∧ codeMul n c i 0 = i) ∧
    (∀ i < n, ∀ j < n, ∀ k < n,
      codeMul n c (codeMul n c i j) k = codeMul n c i (codeMul n c j k)) ∧
    (∀ i < n, ∃ j < n, codeMul n c j i = 0 ∧ codeMul n c i j = 0)))

/-- `Papers.arxiv_2602_18829.isGroupCode` is a primitive recursive binary relation on
`ℕ × ℕ`. -/
theorem primrecRel_isGroupCode : PrimrecRel isGroupCode := by
  have hmul3 : PrimrecRel fun (q : ((ℕ × ℕ) × ℕ) × ℕ) (k : ℕ) ↦
      codeMul q.1.1.1 q.1.1.2 (codeMul q.1.1.1 q.1.1.2 q.1.2 q.2) k =
        codeMul q.1.1.1 q.1.1.2 q.1.2 (codeMul q.1.1.1 q.1.1.2 q.2 k) := by
    let hn : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    let hc : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    let hi : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    let hj : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.2 :=
      Primrec.snd.comp Primrec.fst
    exact (primrecPred_eq_of
      (primrec_codeMul_of hn hc (primrec_codeMul_of hn hc hi hj) Primrec.snd)
      (primrec_codeMul_of hn hc hi (primrec_codeMul_of hn hc hj Primrec.snd))).primrecRel
  have hassoc2 : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (j : ℕ) ↦
      ∀ k < q.1.1, codeMul q.1.1 q.1.2 (codeMul q.1.1 q.1.2 q.2 j) k =
        codeMul q.1.1 q.1.2 q.2 (codeMul q.1.1 q.1.2 j k) :=
    (hmul3.forall_lt_bound (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).primrecRel
  have hassoc1 : PrimrecRel fun (p : ℕ × ℕ) (i : ℕ) ↦
      ∀ j < p.1, ∀ k < p.1, codeMul p.1 p.2 (codeMul p.1 p.2 i j) k =
        codeMul p.1 p.2 i (codeMul p.1 p.2 j k) :=
    (hassoc2.forall_lt_bound (Primrec.fst.comp Primrec.fst)).primrecRel
  have hid : PrimrecRel fun (p : ℕ × ℕ) (i : ℕ) ↦
      codeMul p.1 p.2 0 i = i ∧ codeMul p.1 p.2 i 0 = i := by
    let hn : Primrec fun q : (ℕ × ℕ) × ℕ ↦ q.1.1 := Primrec.fst.comp Primrec.fst
    let hc : Primrec fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 := Primrec.snd.comp Primrec.fst
    exact ((primrecPred_eq_of (primrec_codeMul_of hn hc (Primrec.const 0) Primrec.snd)
      Primrec.snd).and
      (primrecPred_eq_of (primrec_codeMul_of hn hc Primrec.snd (Primrec.const 0))
        Primrec.snd)).primrecRel
  have hinv_body : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (j : ℕ) ↦
      codeMul q.1.1 q.1.2 j q.2 = 0 ∧ codeMul q.1.1 q.1.2 q.2 j = 0 := by
    let hn : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    let hc : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    let hi : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.2 := Primrec.snd.comp Primrec.fst
    exact ((primrecPred_eq_of (primrec_codeMul_of hn hc Primrec.snd hi) (Primrec.const 0)).and
      (primrecPred_eq_of (primrec_codeMul_of hn hc hi Primrec.snd) (Primrec.const 0))).primrecRel
  have hinv : PrimrecRel fun (p : ℕ × ℕ) (i : ℕ) ↦
      ∃ j < p.1, codeMul p.1 p.2 j i = 0 ∧ codeMul p.1 p.2 i j = 0 :=
    (hinv_body.exists_lt_bound (Primrec.fst.comp Primrec.fst)).primrecRel
  exact ((primrecPred_lt_of (Primrec.const 0) Primrec.fst).and
    ((primrecPred_lt_of Primrec.snd
      (Primrec.nat_pow.comp Primrec.fst (Primrec.nat_mul.comp Primrec.fst Primrec.fst))).and
    ((hid.forall_lt_bound Primrec.fst).and
    ((hassoc1.forall_lt_bound Primrec.fst).and (hinv.forall_lt_bound Primrec.fst))))).primrecRel

private def codeInvRel (q : (ℕ × ℕ) × ℕ) (j : ℕ) : Prop :=
  codeMul q.1.1 q.1.2 j q.2 = 0 ∧ codeMul q.1.1 q.1.2 q.2 j = 0

private instance (q : (ℕ × ℕ) × ℕ) : DecidablePred (codeInvRel q) :=
  fun j ↦ inferInstanceAs (Decidable
    (codeMul q.1.1 q.1.2 j q.2 = 0 ∧ codeMul q.1.1 q.1.2 q.2 j = 0))

/-- Computes the two-sided inverse of element `i < n` in a valid group code `(n, c)`. -/
def codeInv (n c i : ℕ) : ℕ :=
  Nat.boundedMin (fun q ↦ q.1.1) codeInvRel ((n, c), i)

/-- Composition rule showing `Papers.arxiv_2602_18829.codeInv` is primitive recursive. -/
theorem primrec_codeInv_of {α : Type*} [Primcodable α] {n c i : α → ℕ}
    (hn : Primrec n) (hc : Primrec c) (hi : Primrec i) :
    Primrec fun a ↦ codeInv (n a) (c a) (i a) := by
  have hrel : PrimrecRel codeInvRel := by
    let hn' : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    let hc' : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    let hi' : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.2 := Primrec.snd.comp Primrec.fst
    exact ((primrecPred_eq_of (primrec_codeMul_of hn' hc' Primrec.snd hi') (Primrec.const 0)).and
      (primrecPred_eq_of (primrec_codeMul_of hn' hc' hi' Primrec.snd) (Primrec.const 0))).primrecRel
  exact (Primrec.nat_boundedMin (Primrec.fst.comp Primrec.fst) hrel).comp
    ((hn.pair hc).pair hi)

private lemma codeInv_spec {n c : ℕ} (h : isGroupCode n c) {i : ℕ} (hi : i < n) :
    codeInv n c i < n ∧ codeMul n c (codeInv n c i) i = 0 ∧
      codeMul n c i (codeInv n c i) = 0 := by
  have hex : ∃ j < n, codeInvRel ((n, c), i) j := h.2.2.2.2 i hi
  have hlt : codeInv n c i < n :=
    (Nat.boundedMin_lt_iff (fun q ↦ q.1.1) codeInvRel ((n, c), i)).mpr hex
  have hspec := Nat.boundedMin_spec (b := fun q ↦ q.1.1) (R := codeInvRel) (a := ((n, c), i)) hex
  exact ⟨hlt, hspec.1, hspec.2⟩

/-- Realizes a valid group code `(n, c)` as a `Group` structure on
`Papers.arxiv_2602_18829.CayleyElem n`. -/
@[instance_reducible]
def groupOfCode {n c : ℕ} (h : isGroupCode n c) : Group (CayleyElem n) where
  one := ⟨⟨0, h.1⟩⟩
  mul a b := ⟨⟨codeMul n c a.toFin.1 b.toFin.1, seqGet_lt h.1⟩⟩
  inv a := ⟨⟨codeInv n c a.toFin.1, (codeInv_spec h a.toFin.2).1⟩⟩
  mul_assoc a b c :=
    CayleyElem.val_ext (h.2.2.2.1 a.toFin.1 a.toFin.2 b.toFin.1 b.toFin.2 c.toFin.1 c.toFin.2)
  one_mul a := CayleyElem.val_ext (h.2.2.1 a.toFin.1 a.toFin.2).1
  mul_one a := CayleyElem.val_ext (h.2.2.1 a.toFin.1 a.toFin.2).2
  inv_mul_cancel a := CayleyElem.val_ext (codeInv_spec h a.toFin.2).2.1

/-- Multiplication value equation for `Papers.arxiv_2602_18829.groupOfCode`. -/
theorem groupOfCode_mul_val {n c : ℕ} (h : isGroupCode n c) (a b : CayleyElem n) :
    let _ := groupOfCode h
    (a * b).toFin.1 = codeMul n c a.toFin.1 b.toFin.1 := by
  rfl

/-- Inverse value equation for `Papers.arxiv_2602_18829.groupOfCode`. -/
theorem groupOfCode_inv_val {n c : ℕ} (h : isGroupCode n c) (a : CayleyElem n) :
    let _ := groupOfCode h
    (a⁻¹).toFin.1 = codeInv n c a.toFin.1 := by
  rfl

/-- One value equation for `Papers.arxiv_2602_18829.groupOfCode`. -/
theorem groupOfCode_one_val {n c : ℕ} (h : isGroupCode n c) :
    let _ := groupOfCode h
    (1 : CayleyElem n).toFin.1 = 0 := by
  rfl

/-- Packed base-`n` coding of a valid `Papers.arxiv_2602_18829.IsGroupTableList` yields a valid
`Papers.arxiv_2602_18829.isGroupCode`. -/
theorem isGroupCode_tableListToCode {n : ℕ} {L : List ℕ} (h : IsGroupTableList n L) :
    isGroupCode n (tableListToCode n L) := by
  refine ⟨h.1, tableListToCode_lt h.1 h.2.2.1, ?_, ?_, ?_⟩
  · intro i hi
    rw [codeMul_tableListToCode h.1 h.2.2.1 h.1 hi, codeMul_tableListToCode h.1 h.2.2.1 hi h.1]
    exact h.2.2.2.1 i hi
  · intro i hi j hj k hk
    have hij_lt : L.getD (i * n + j) 0 < n := h.2.2.1 i hi j hj
    have hjk_lt : L.getD (j * n + k) 0 < n := h.2.2.1 j hj k hk
    rw [codeMul_tableListToCode h.1 h.2.2.1 hi hj,
      codeMul_tableListToCode h.1 h.2.2.1 hij_lt hk,
      codeMul_tableListToCode h.1 h.2.2.1 hj hk,
      codeMul_tableListToCode h.1 h.2.2.1 hi hjk_lt]
    exact h.2.2.2.2.1 i hi j hj k hk
  · intro i hi
    obtain ⟨j, hj, h1, h2⟩ := h.2.2.2.2.2 i hi
    refine ⟨j, hj, ?_, ?_⟩
    · rw [codeMul_tableListToCode h.1 h.2.2.1 hj hi]; exact h1
    · rw [codeMul_tableListToCode h.1 h.2.2.1 hi hj]; exact h2

/-- A valid group table list `(n, L)` and its packed base-`n` code define isomorphic groups on
`Papers.arxiv_2602_18829.CayleyElem n`, hence preserve
`Papers.arxiv_2602_18829.IsIntegrable`. -/
theorem isIntegrable_tableList_iff_code {n : ℕ} {L : List ℕ} (h : IsGroupTableList n L) :
    @IsIntegrable (CayleyElem n) (groupOfTableList h) ↔
      @IsIntegrable (CayleyElem n) (groupOfCode (isGroupCode_tableListToCode h)) := by
  let e := @MulEquiv.mk (CayleyElem n) (CayleyElem n)
    (groupOfTableList h).toDivInvMonoid.toMonoid.toMul
    (groupOfCode (isGroupCode_tableListToCode h)).toDivInvMonoid.toMonoid.toMul
    (Equiv.refl (CayleyElem n))
    (fun a b ↦ CayleyElem.val_ext <| by
      change L.getD (a.toFin.1 * n + b.toFin.1) 0 =
        codeMul n (tableListToCode n L) a.toFin.1 b.toFin.1
      exact (codeMul_tableListToCode h.1 h.2.2.1 a.toFin.2 b.toFin.2).symm)
  exact @isIntegrable_congr (CayleyElem n) (CayleyElem n)
    (groupOfTableList h) (groupOfCode (isGroupCode_tableListToCode h)) e

private def seedMask (n m : ℕ) : ℕ :=
  maskOfFun n fun k ↦ m.testBit k = true ∨ k = 0

private def codeClosureStepPred (q : (ℕ × ℕ) × ℕ) (k : ℕ) : Prop :=
  q.2.testBit k = true ∨ k = 0 ∨
    (∃ i < q.1.1, q.2.testBit i = true ∧ codeInv q.1.1 q.1.2 i = k) ∨
    (∃ i < q.1.1, ∃ j < q.1.1,
      q.2.testBit i = true ∧ q.2.testBit j = true ∧ codeMul q.1.1 q.1.2 i j = k)

private instance (q : (ℕ × ℕ) × ℕ) : DecidablePred (codeClosureStepPred q) :=
  fun k ↦ inferInstanceAs (Decidable
    (q.2.testBit k = true ∨ k = 0 ∨
      (∃ i < q.1.1, q.2.testBit i = true ∧ codeInv q.1.1 q.1.2 i = k) ∨
      (∃ i < q.1.1, ∃ j < q.1.1,
        q.2.testBit i = true ∧ q.2.testBit j = true ∧ codeMul q.1.1 q.1.2 i j = k)))

private def codeClosureStep (n c m : ℕ) : ℕ :=
  maskOfFun n (codeClosureStepPred ((n, c), m))

/-- Computes the bitmask of the subgroup generated by bitmask `m` inside group code `(n, c)`. -/
def codeClosure (n c m : ℕ) : ℕ :=
  (codeClosureStep n c)^[n] (seedMask n m)

/-- Composition rule showing `Papers.arxiv_2602_18829.codeClosure` is primitive recursive. -/
theorem primrec_codeClosure_of {α : Type*} [Primcodable α] {n c m : α → ℕ}
    (hn : Primrec n) (hc : Primrec c) (hm : Primrec m) :
    Primrec fun a ↦ codeClosure (n a) (c a) (m a) := by
  have hseed : Primrec₂ seedMask :=
    (primrec_maskOfFun Primrec.fst
      ((primrecPred_testBit_of (Primrec.snd.comp Primrec.fst) Primrec.snd).or
        (primrecPred_eq_of Primrec.snd (Primrec.const 0))).primrecRel).to₂
  have hstep : Primrec fun q : (ℕ × ℕ) × ℕ ↦ codeClosureStep q.1.1 q.1.2 q.2 := by
    let hn1 : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    let hm1 : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.2 := Primrec.snd.comp Primrec.fst
    have hbit : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (k : ℕ) ↦ q.2.testBit k = true :=
      (primrecPred_testBit_of hm1 Primrec.snd).primrecRel
    have hk0 : PrimrecRel fun (_ : (ℕ × ℕ) × ℕ) (k : ℕ) ↦ k = 0 :=
      (primrecPred_eq_of Primrec.snd (Primrec.const 0)).primrecRel
    have hinv_body : PrimrecRel fun (r : ((ℕ × ℕ) × ℕ) × ℕ) (i : ℕ) ↦
        r.1.2.testBit i = true ∧ codeInv r.1.1.1 r.1.1.2 i = r.2 := by
      let hn2 : Primrec fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.1 :=
        Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      let hc2 : Primrec fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.2 :=
        Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      let hm2 : Primrec fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.2 :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      let hk2 : Primrec fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.2 := Primrec.snd.comp Primrec.fst
      exact ((primrecPred_testBit_of hm2 Primrec.snd).and
        (primrecPred_eq_of (primrec_codeInv_of hn2 hc2 Primrec.snd) hk2)).primrecRel
    have hinv : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (k : ℕ) ↦
        ∃ i < q.1.1, q.2.testBit i = true ∧ codeInv q.1.1 q.1.2 i = k :=
      (hinv_body.exists_lt_bound hn1).primrecRel
    have hmul_j : PrimrecRel fun (s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (j : ℕ) ↦
        s.1.1.2.testBit s.2 = true ∧ s.1.1.2.testBit j = true ∧
          codeMul s.1.1.1.1 s.1.1.1.2 s.2 j = s.1.2 := by
      let hn3 : Primrec fun t : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ t.1.1.1.1.1 :=
        Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      let hc3 : Primrec fun t : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ t.1.1.1.1.2 :=
        Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      let hm3 : Primrec fun t : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ t.1.1.1.2 :=
        Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      let hk3 : Primrec fun t : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ t.1.1.2 :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      let hi3 : Primrec fun t : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ t.1.2 :=
        Primrec.snd.comp Primrec.fst
      exact ((primrecPred_testBit_of hm3 hi3).and
        ((primrecPred_testBit_of hm3 Primrec.snd).and
          (primrecPred_eq_of (primrec_codeMul_of hn3 hc3 hi3 Primrec.snd) hk3))).primrecRel
    have hmul_i : PrimrecRel fun (r : ((ℕ × ℕ) × ℕ) × ℕ) (i : ℕ) ↦
        ∃ j < r.1.1.1, r.1.2.testBit i = true ∧ r.1.2.testBit j = true ∧
          codeMul r.1.1.1 r.1.1.2 i j = r.2 :=
      (hmul_j.exists_lt_bound
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).primrecRel
    have hmul : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (k : ℕ) ↦
        ∃ i < q.1.1, ∃ j < q.1.1,
          q.2.testBit i = true ∧ q.2.testBit j = true ∧ codeMul q.1.1 q.1.2 i j = k :=
      (hmul_i.exists_lt_bound hn1).primrecRel
    have hpred : PrimrecRel codeClosureStepPred :=
      (hbit.or (hk0.or (hinv.or hmul))).primrecRel
    exact (primrec_maskOfFun (Primrec.fst.comp Primrec.fst) hpred).of_eq fun _ ↦ rfl
  have hbase : Primrec fun q : (ℕ × ℕ) × ℕ ↦ codeClosure q.1.1 q.1.2 q.2 :=
    (Primrec.nat_iterate (Primrec.fst.comp Primrec.fst)
      (hseed.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (hstep.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).of_eq
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  exact hbase.comp ((hn.pair hc).pair hm)

private lemma codeClosure_lt {n c m : ℕ} (hn : 0 < n) : codeClosure n c m < 2 ^ n := by
  dsimp only [codeClosure]
  rcases n with _ | k
  · omega
  · rw [Function.iterate_succ_apply']
    exact maskOfFun_lt _ _

private lemma finsetStep_stabilize {α : Type*} [Fintype α]
    (f : Finset α → Finset α) (hf : ∀ A, A ⊆ f A) (A₀ : Finset α) (hA₀ : A₀.Nonempty) :
    f (f^[Fintype.card α] A₀) = f^[Fintype.card α] A₀ := by
  classical
  by_contra hne
  have hstep : ∀ k ≤ Fintype.card α, f^[k] A₀ ≠ f^[k + 1] A₀ := by
    intro k hk heq
    have hfix : ∀ t, f^[k + t] A₀ = f^[k] A₀ := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
        have hsucc : f^[k + (t + 1)] A₀ = f (f^[k + t] A₀) :=
          Function.iterate_succ_apply' f (k + t) A₀
        rw [hsucc, ih, ← Function.iterate_succ_apply' f k A₀, heq]
    have h1 := hfix (Fintype.card α - k)
    have h2 := hfix (Fintype.card α + 1 - k)
    rw [Nat.add_sub_cancel' hk] at h1
    rw [Nat.add_sub_cancel' (hk.trans (Nat.le_succ _))] at h2
    exact hne ((Function.iterate_succ_apply' f _ A₀).symm.trans (h2.trans h1.symm))
  have hcard : ∀ k ≤ Fintype.card α, A₀.card + k ≤ (f^[k] A₀).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ Fintype.card α := Nat.le_of_succ_le hk
      have hsub : f^[k] A₀ ⊂ f^[k + 1] A₀ :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨by rw [Function.iterate_succ_apply']; exact hf _, hstep k hk_le⟩
      have hlt := Finset.card_lt_card hsub
      have hih := ih hk_le
      omega
  have hbound := hcard (Fintype.card α) le_rfl
  have hpos : 0 < A₀.card := Finset.card_pos.mpr hA₀
  have huniv : (f^[Fintype.card α] A₀).card ≤ Fintype.card α := Finset.card_le_univ _
  omega

private lemma mem_maskToFinset_codeClosureStep {n c : ℕ} (hc : isGroupCode n c)
    (B : ℕ) (x : CayleyElem n) :
    let _ : Group (CayleyElem n) := groupOfCode hc
    x ∈ maskToFinset n (codeClosureStep n c B) ↔
      x ∈ maskToFinset n B ∨ x = 1 ∨
        (∃ a ∈ maskToFinset n B, a⁻¹ = x) ∨
        (∃ a ∈ maskToFinset n B, ∃ b ∈ maskToFinset n B, a * b = x) := by
  intro _
  rcases x with ⟨⟨k, hk⟩⟩
  rw [mem_maskToFinset, codeClosureStep, testBit_maskOfFun]
  simp only [hk, true_and, decide_eq_true_eq, codeClosureStepPred, mem_maskToFinset]
  have hone : (⟨⟨k, hk⟩⟩ : CayleyElem n) = 1 ↔ k = 0 :=
    ⟨fun h ↦ congrArg (fun z : CayleyElem n ↦ z.toFin.1) h, fun h ↦ CayleyElem.val_ext h⟩
  have hinv : (∃ a : CayleyElem n, B.testBit a.toFin.1 = true ∧ a⁻¹ = ⟨⟨k, hk⟩⟩) ↔
      ∃ i < n, B.testBit i = true ∧ codeInv n c i = k :=
    ⟨fun ⟨⟨⟨i, hi⟩⟩, hB, heq⟩ ↦ ⟨i, hi, hB, congrArg (fun z : CayleyElem n ↦ z.toFin.1) heq⟩,
     fun ⟨i, hi, hB, heq⟩ ↦ ⟨⟨⟨i, hi⟩⟩, hB, CayleyElem.val_ext heq⟩⟩
  have hmul : (∃ a : CayleyElem n, B.testBit a.toFin.1 = true ∧
        ∃ b : CayleyElem n, B.testBit b.toFin.1 = true ∧ a * b = ⟨⟨k, hk⟩⟩) ↔
      ∃ i < n, ∃ j < n, B.testBit i = true ∧ B.testBit j = true ∧ codeMul n c i j = k :=
    ⟨fun ⟨⟨⟨i, hi⟩⟩, hBi, ⟨⟨j, hj⟩⟩, hBj, heq⟩ ↦
      ⟨i, hi, j, hj, hBi, hBj, congrArg (fun z : CayleyElem n ↦ z.toFin.1) heq⟩,
     fun ⟨i, hi, j, hj, hBi, hBj, heq⟩ ↦
      ⟨⟨⟨i, hi⟩⟩, hBi, ⟨⟨j, hj⟩⟩, hBj, CayleyElem.val_ext heq⟩⟩
  rw [← hone, ← hinv, ← hmul]

/-- `Papers.arxiv_2602_18829.codeClosure n c m` computes the exact bitmask of the subgroup
generated by `Papers.arxiv_2602_18829.maskToFinset n m` inside
`Papers.arxiv_2602_18829.groupOfCode hc`. -/
theorem coe_maskToFinset_codeClosure {n c : ℕ} (hc : isGroupCode n c) (m : ℕ) :
    let _ : Group (CayleyElem n) := groupOfCode hc
    (maskToFinset n (codeClosure n c m) : Set (CayleyElem n)) =
      (Subgroup.closure (maskToFinset n m : Set (CayleyElem n)) : Set (CayleyElem n)) := by
  intro _
  classical
  let f : Finset (CayleyElem n) → Finset (CayleyElem n) := fun A ↦
    insert 1 (A ∪ A.image (·⁻¹) ∪ A.biUnion fun a ↦ A.image (a * ·))
  have hm0 : maskToFinset n (seedMask n m) = insert 1 (maskToFinset n m) := by
    ext ⟨⟨k, hk⟩⟩
    rw [mem_maskToFinset, seedMask, testBit_maskOfFun, Finset.mem_insert, mem_maskToFinset]
    simp only [hk, true_and, decide_eq_true_eq]
    have hone : (⟨⟨k, hk⟩⟩ : CayleyElem n) = 1 ↔ k = 0 :=
      ⟨fun h ↦ congrArg (fun z : CayleyElem n ↦ z.toFin.1) h, fun h ↦ CayleyElem.val_ext h⟩
    rw [hone]
    exact or_comm
  have hf_step : ∀ B : ℕ, maskToFinset n (codeClosureStep n c B) = f (maskToFinset n B) := by
    intro B
    ext x
    have hmem := mem_maskToFinset_codeClosureStep hc B x
    dsimp only at hmem
    rw [hmem]
    simp only [f, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      or_assoc]
    exact or_left_comm
  have hiter : ∀ t : ℕ, maskToFinset n ((codeClosureStep n c)^[t] (seedMask n m)) =
      f^[t] (insert 1 (maskToFinset n m)) := fun t ↦ by
    induction t with
    | zero => simpa using hm0
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, hf_step]
  have hfin : maskToFinset n (codeClosure n c m) = f^[n] (insert 1 (maskToFinset n m)) := by
    dsimp only [codeClosure]
    exact hiter n
  rw [hfin]
  have hf_sub : ∀ A : Finset (CayleyElem n), A ⊆ f A := fun A x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hstab : f (f^[n] (insert 1 (maskToFinset n m))) = f^[n] (insert 1 (maskToFinset n m)) := by
    simpa only [card_cayleyElem] using
      finsetStep_stabilize f hf_sub (insert 1 (maskToFinset n m)) (Finset.insert_nonempty _ _)
  let K : Subgroup (CayleyElem n) :=
    { carrier := (f^[n] (insert 1 (maskToFinset n m)) : Set (CayleyElem n))
      one_mem' := by
        rcases n with _ | k
        · exact absurd hc.1 (lt_irrefl 0)
        · rw [Function.iterate_succ_apply']
          exact Finset.mem_insert_self 1 _
      mul_mem' := fun {a b} ha hb ↦ by
        rw [← hstab]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ hb⟩))
      inv_mem' := fun {a} ha ↦ by
        rw [← hstab]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))) }
  have hle_K : Subgroup.closure (maskToFinset n m : Set (CayleyElem n)) ≤ K := by
    rw [Subgroup.closure_le]
    intro x hx
    have h0 : x ∈ insert 1 (maskToFinset n m) := Finset.mem_insert_of_mem hx
    have hmono : ∀ t : ℕ,
        insert 1 (maskToFinset n m) ⊆ f^[t] (insert 1 (maskToFinset n m)) := fun t ↦ by
      induction t with
      | zero => exact Finset.Subset.refl _
      | succ t ih => rw [Function.iterate_succ_apply']; exact ih.trans (hf_sub _)
    exact hmono n h0
  have hK_le : K ≤ Subgroup.closure (maskToFinset n m : Set (CayleyElem n)) := by
    intro x hx
    have hall : ∀ t : ℕ, (f^[t] (insert 1 (maskToFinset n m)) : Set (CayleyElem n)) ⊆
        Subgroup.closure (maskToFinset n m : Set (CayleyElem n)) := fun t ↦ by
      induction t with
      | zero =>
        intro y hy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
        · exact Subgroup.one_mem _
        · exact Subgroup.subset_closure hy'
      | succ t ih =>
        intro y hy
        rw [Function.iterate_succ_apply'] at hy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
        · exact Subgroup.one_mem _
        · rcases Finset.mem_union.mp hy' with hy1 | hy2
          · rcases Finset.mem_union.mp hy1 with ha | hinv
            · exact ih ha
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hinv
              exact Subgroup.inv_mem _ (ih ha)
          · obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.mp hy2
            obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
            exact Subgroup.mul_mem _ (ih ha) (ih hb')
    exact hall n hx
  exact congrArg (fun S : Subgroup (CayleyElem n) ↦ (S : Set (CayleyElem n)))
    (le_antisymm hK_le hle_K)

private def codeCenterPred (p : ℕ × ℕ) (k : ℕ) : Prop :=
  ∀ g < p.1, codeMul p.1 p.2 k g = codeMul p.1 p.2 g k

private instance (p : ℕ × ℕ) : DecidablePred (codeCenterPred p) :=
  fun k ↦ inferInstanceAs (Decidable (∀ g < p.1, codeMul p.1 p.2 k g = codeMul p.1 p.2 g k))

private def codeCenterMask (n c : ℕ) : ℕ :=
  maskOfFun n (codeCenterPred (n, c))

private lemma codeCenterMask_lt {n c : ℕ} : codeCenterMask n c < 2 ^ n :=
  maskOfFun_lt n _

private lemma primrec_codeCenterMask_of {α : Type*} [Primcodable α] {n c : α → ℕ}
    (hn : Primrec n) (hc : Primrec c) :
    Primrec fun a ↦ codeCenterMask (n a) (c a) := by
  have hbody : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (g : ℕ) ↦
      codeMul q.1.1 q.1.2 q.2 g = codeMul q.1.1 q.1.2 g q.2 := by
    let hn1 : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    let hc1 : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    let hk1 : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.2 := Primrec.snd.comp Primrec.fst
    exact (primrecPred_eq_of (primrec_codeMul_of hn1 hc1 hk1 Primrec.snd)
      (primrec_codeMul_of hn1 hc1 Primrec.snd hk1)).primrecRel
  have hbase : Primrec₂ codeCenterMask :=
    (primrec_maskOfFun Primrec.fst
      (hbody.forall_lt_bound (Primrec.fst.comp Primrec.fst)).primrecRel).to₂
  exact hbase.comp hn hc

private def codeCenterCard (n c : ℕ) : ℕ :=
  maskCard n (codeCenterMask n c)

private lemma primrec_codeCenterCard : Primrec₂ codeCenterCard :=
  (primrec_maskCard_of Primrec.fst (primrec_codeCenterMask_of Primrec.fst Primrec.snd)).to₂

private lemma coe_maskToFinset_codeCenterMask {n c : ℕ} (hc : isGroupCode n c) :
    let _ : Group (CayleyElem n) := groupOfCode hc
    (maskToFinset n (codeCenterMask n c) : Set (CayleyElem n)) =
      (Subgroup.center (CayleyElem n) : Set (CayleyElem n)) := by
  intro _
  ext ⟨⟨k, hk⟩⟩
  rw [Finset.mem_coe, mem_maskToFinset, codeCenterMask, testBit_maskOfFun, SetLike.mem_coe,
    Subgroup.mem_center_iff]
  simp only [hk, true_and, decide_eq_true_eq, codeCenterPred]
  constructor
  · intro h ⟨⟨g, hg⟩⟩
    exact CayleyElem.val_ext (h g hg).symm
  · intro h g hg
    exact (congrArg (fun z : CayleyElem n ↦ z.toFin.1) (h ⟨⟨g, hg⟩⟩)).symm

private lemma codeCenterCard_eq {n c : ℕ} (hc : isGroupCode n c) :
    let _ : Group (CayleyElem n) := groupOfCode hc
    codeCenterCard n c = Nat.card (Subgroup.center (CayleyElem n)) := by
  intro _
  rw [codeCenterCard, maskCard_eq, ← Set.ncard_coe_finset, coe_maskToFinset_codeCenterMask hc,
    ← Nat.card_coe_set_eq]
  rfl

private def isMinGenMask (n c m : ℕ) : Prop :=
  codeClosure n c m = 2 ^ n - 1 ∧
    ∀ i < n, m.testBit i = true → codeClosure n c (Nat.ldiff m (2 ^ i)) ≠ 2 ^ n - 1

private instance (n c : ℕ) : DecidablePred (isMinGenMask n c) :=
  fun m ↦ inferInstanceAs (Decidable
    (codeClosure n c m = 2 ^ n - 1 ∧
      ∀ i < n, m.testBit i = true → codeClosure n c (Nat.ldiff m (2 ^ i)) ≠ 2 ^ n - 1))

private lemma primrecRel_isMinGenMask :
    PrimrecRel fun (p : ℕ × ℕ) (m : ℕ) ↦ isMinGenMask p.1 p.2 m := by
  let hn1 : Primrec fun q : (ℕ × ℕ) × ℕ ↦ q.1.1 := Primrec.fst.comp Primrec.fst
  let hc1 : Primrec fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 := Primrec.snd.comp Primrec.fst
  let huniv1 : Primrec fun q : (ℕ × ℕ) × ℕ ↦ 2 ^ q.1.1 - 1 :=
    Primrec.pred.comp (Primrec.nat_pow.comp (Primrec.const 2) hn1)
  have hfull : PrimrecRel fun (p : ℕ × ℕ) (m : ℕ) ↦ codeClosure p.1 p.2 m = 2 ^ p.1 - 1 :=
    (primrecPred_eq_of (primrec_codeClosure_of hn1 hc1 Primrec.snd) huniv1).primrecRel
  let hn2 : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let hc2 : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hm2 : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2 := Primrec.snd.comp Primrec.fst
  have herase_bit : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (i : ℕ) ↦ q.2.testBit i = true :=
    (primrecPred_testBit_of hm2 Primrec.snd).primrecRel
  have herase_ne : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (i : ℕ) ↦
      codeClosure q.1.1 q.1.2 (Nat.ldiff q.2 (2 ^ i)) ≠ 2 ^ q.1.1 - 1 :=
    (primrecPred_eq_of
      (primrec_codeClosure_of hn2 hc2
        (Primrec.nat_ldiff.comp hm2 (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd)))
      (Primrec.pred.comp (Primrec.nat_pow.comp (Primrec.const 2) hn2))).not.primrecRel
  have herase : PrimrecRel fun (p : ℕ × ℕ) (m : ℕ) ↦
      ∀ i < p.1, m.testBit i = true → codeClosure p.1 p.2 (Nat.ldiff m (2 ^ i)) ≠ 2 ^ p.1 - 1 :=
    ((primrecPred_imp herase_bit herase_ne).primrecRel.forall_lt_bound hn1).primrecRel
  exact (hfull.and herase).primrecRel

private lemma isMinGenMask_iff {n c : ℕ} (hc : isGroupCode n c) {m : ℕ} (hm : m < 2 ^ n) :
    let _ : Group (CayleyElem n) := groupOfCode hc
    isMinGenMask n c m ↔ IsMinimalGeneratingSet (maskToFinset n m) := by
  intro _
  have hcl_iff : ∀ k : ℕ, k < 2 ^ n →
      (codeClosure n c k = 2 ^ n - 1 ↔
        Subgroup.closure (maskToFinset n k : Set (CayleyElem n)) = ⊤) := fun k hk ↦ by
    constructor
    · intro h
      rw [← SetLike.coe_set_eq, Subgroup.coe_top, ← coe_maskToFinset_codeClosure hc k, h,
        ← finsetToMask_univ n, maskToFinset_finsetToMask, Finset.coe_univ]
    · intro h
      rw [← finsetToMask_univ n, ← finsetToMask_maskToFinset (codeClosure_lt hc.1)]
      congr 1
      apply Finset.coe_injective
      rw [coe_maskToFinset_codeClosure hc k, h, Subgroup.coe_top, Finset.coe_univ]
  rw [isMinimalGeneratingSet_iff_erase, isMinGenMask, hcl_iff m hm]
  refine and_congr_right' ?_
  constructor
  · intro h ⟨⟨i, hi⟩⟩ hmem
    have hlt : Nat.ldiff m (2 ^ i) < 2 ^ n :=
      Nat.bitwise_lt_two_pow hm (Nat.pow_lt_pow_right (by decide) hi)
    have hne := h i hi (mem_maskToFinset.mp hmem)
    rw [← maskToFinset_ldiff hi]
    exact (hcl_iff _ hlt).not.mp hne
  · intro h i hi hbit
    have hlt : Nat.ldiff m (2 ^ i) < 2 ^ n :=
      Nat.bitwise_lt_two_pow hm (Nat.pow_lt_pow_right (by decide) hi)
    have hne := h ⟨⟨i, hi⟩⟩ (mem_maskToFinset.mpr hbit)
    rw [← maskToFinset_ldiff hi] at hne
    exact (hcl_iff _ hlt).not.mpr hne

private def maxIrredGenRel (p : ℕ × ℕ) (bound : ℕ) : Prop :=
  ∀ m < 2 ^ p.1, isMinGenMask p.1 p.2 m → maskCard p.1 m ≤ bound

private instance (p : ℕ × ℕ) : DecidablePred (maxIrredGenRel p) :=
  fun bound ↦ inferInstanceAs (Decidable
    (∀ m < 2 ^ p.1, isMinGenMask p.1 p.2 m → maskCard p.1 m ≤ bound))

private def codeMaxIrredGen (n c : ℕ) : ℕ :=
  Nat.boundedMin (fun p ↦ p.1 + 1) maxIrredGenRel (n, c)

private lemma primrec_codeMaxIrredGen : Primrec₂ codeMaxIrredGen := by
  let hn2 : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hbody : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (m : ℕ) ↦
      isMinGenMask q.1.1 q.1.2 m → maskCard q.1.1 m ≤ q.2 :=
    (primrecPred_imp (primrecRel_isMinGenMask.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.nat_le.comp (primrec_maskCard_of hn2 Primrec.snd)
        (Primrec.snd.comp Primrec.fst))).primrecRel
  have hrel : PrimrecRel maxIrredGenRel :=
    (hbody.forall_lt_bound (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.fst.comp Primrec.fst))).primrecRel
  exact (Primrec.nat_boundedMin (Primrec.succ.comp Primrec.fst) hrel).to₂

private lemma codeMaxIrredGen_eq {n c : ℕ} (hc : isGroupCode n c) :
    let _ : Group (CayleyElem n) := groupOfCode hc
    codeMaxIrredGen n c = maxIrredGenCard (CayleyElem n) := by
  intro _
  have htop_all :
      Subgroup.closure ((Finset.univ : Finset (CayleyElem n)) : Set (CayleyElem n)) = ⊤ := by
    rw [Finset.coe_univ, Subgroup.closure_univ]
  obtain ⟨S₀, -, hS₀_min⟩ := exists_subset_isMinimalGeneratingSet htop_all
  have hn_ok : maxIrredGenRel (n, c) n := by
    dsimp only [maxIrredGenRel]
    intro m _ _
    calc
      maskCard n m = (maskToFinset n m).card := maskCard_eq n m
      _ ≤ Fintype.card (CayleyElem n) := Finset.card_le_univ (maskToFinset n m)
      _ = n := card_cayleyElem n
  have hex : ∃ b < n + 1, maxIrredGenRel (n, c) b := ⟨n, Nat.lt_succ_self n, hn_ok⟩
  have hspec : maxIrredGenRel (n, c) (codeMaxIrredGen n c) :=
    show maxIrredGenRel (n, c) (codeMaxIrredGen n c) from
      Nat.boundedMin_spec (b := fun p : ℕ × ℕ ↦ p.1 + 1) (R := maxIrredGenRel) (a := (n, c)) hex
  have hnonempty : {k : ℕ | ∃ S : Finset (CayleyElem n),
      IsMinimalGeneratingSet S ∧ S.card = k}.Nonempty :=
    ⟨S₀.card, S₀, hS₀_min, rfl⟩
  apply le_antisymm
  · refine Nat.boundedMin_le_of_lt (Nat.lt_succ_of_le ?_) ?_
    · calc
        maxIrredGenCard (CayleyElem n) ≤ Fintype.card (CayleyElem n) :=
          csSup_le hnonempty
            (by rintro k ⟨(S : Finset (CayleyElem n)), -, rfl⟩; exact S.card_le_univ)
        _ = n := card_cayleyElem n
    · dsimp only [maxIrredGenRel]
      intro m hm hmin
      rw [maskCard_eq]
      exact ((isMinGenMask_iff hc hm).mp hmin).card_le_maxIrredGenCard
  · rw [maxIrredGenCard_def]
    refine csSup_le hnonempty ?_
    rintro k ⟨S, hS, rfl⟩
    have hm_lt : finsetToMask S < 2 ^ n := finsetToMask_lt S
    have hmin : isMinGenMask n c (finsetToMask S) :=
      (isMinGenMask_iff hc hm_lt).mpr (by rwa [maskToFinset_finsetToMask])
    have hle := hspec (finsetToMask S) hm_lt hmin
    rwa [maskCard_eq, maskToFinset_finsetToMask] at hle

private def centerRankRel (p : ℕ × ℕ) (r : ℕ) : Prop :=
  ∃ m < 2 ^ p.1, codeClosure p.1 p.2 m = codeCenterMask p.1 p.2 ∧ maskCard p.1 m = r

private instance (p : ℕ × ℕ) : DecidablePred (centerRankRel p) :=
  fun r ↦ inferInstanceAs (Decidable
    (∃ m < 2 ^ p.1, codeClosure p.1 p.2 m = codeCenterMask p.1 p.2 ∧ maskCard p.1 m = r))

private def codeCenterRank (n c : ℕ) : ℕ :=
  Nat.boundedMin (fun p ↦ p.1 + 1) centerRankRel (n, c)

private lemma primrec_codeCenterRank : Primrec₂ codeCenterRank := by
  let hn2 : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let hc2 : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hr2 : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2 := Primrec.snd.comp Primrec.fst
  have hbody : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (m : ℕ) ↦
      codeClosure q.1.1 q.1.2 m = codeCenterMask q.1.1 q.1.2 ∧ maskCard q.1.1 m = q.2 :=
    ((primrecPred_eq_of (primrec_codeClosure_of hn2 hc2 Primrec.snd)
      (primrec_codeCenterMask_of hn2 hc2)).and
      (primrecPred_eq_of (primrec_maskCard_of hn2 Primrec.snd) hr2)).primrecRel
  have hrel : PrimrecRel centerRankRel :=
    (hbody.exists_lt_bound (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.fst.comp Primrec.fst))).primrecRel
  exact (Primrec.nat_boundedMin (Primrec.succ.comp Primrec.fst) hrel).to₂

private lemma codeCenterRank_eq {n c : ℕ} (hc : isGroupCode n c) :
    let _ : Group (CayleyElem n) := groupOfCode hc
    codeCenterRank n c = Group.rank (Subgroup.center (CayleyElem n)) := by
  intro _
  let Z := Subgroup.center (CayleyElem n)
  have hfg : Group.FG Z := Monoid.fg_of_finite
  obtain ⟨S, hScard, hScl⟩ := Group.rank_spec Z
  let T : Finset (CayleyElem n) := S.map (Function.Embedding.subtype _)
  have hT_cl : Subgroup.closure (T : Set (CayleyElem n)) = Z := by
    have hcoe : (T : Set (CayleyElem n)) = Z.subtype '' (S : Set Z) := by
      ext x; simp [T]
    rw [hcoe, ← MonoidHom.map_closure, hScl, Subgroup.map_top, Subgroup.range_subtype]
  have hT_mask : centerRankRel (n, c) T.card := by
    dsimp only [centerRankRel]
    refine ⟨finsetToMask T, finsetToMask_lt T, ?_, ?_⟩
    · rw [← finsetToMask_maskToFinset (codeClosure_lt hc.1),
        ← finsetToMask_maskToFinset (codeCenterMask_lt (n := n) (c := c))]
      congr 1
      apply Finset.coe_injective
      rw [coe_maskToFinset_codeClosure hc _, coe_maskToFinset_codeCenterMask hc,
        maskToFinset_finsetToMask, hT_cl]
    · rw [maskCard_eq, maskToFinset_finsetToMask]
  have hrank_le : Group.rank Z ≤ n := by
    calc
      Group.rank Z = S.card := hScard.symm
      _ ≤ Fintype.card Z := Finset.card_le_univ S
      _ ≤ Fintype.card (CayleyElem n) := Fintype.card_subtype_le _
      _ = n := card_cayleyElem n
  have hex : ∃ r < n + 1, centerRankRel (n, c) r :=
    ⟨T.card, Nat.lt_succ_of_le (by rw [Finset.card_map, hScard]; exact hrank_le), hT_mask⟩
  have hspec := Nat.boundedMin_spec (b := fun p : ℕ × ℕ ↦ p.1 + 1) (R := centerRankRel)
    (a := (n, c)) hex
  dsimp only [centerRankRel] at hspec
  apply le_antisymm
  · exact Nat.boundedMin_le_of_lt (Nat.lt_succ_of_le hrank_le)
      (by rwa [Finset.card_map, hScard] at hT_mask)
  · obtain ⟨m, -, hm_eq, hm_card⟩ := hspec
    have hcl_Z : Subgroup.closure (maskToFinset n m : Set (CayleyElem n)) = Z := by
      apply SetLike.coe_injective
      rw [← coe_maskToFinset_codeClosure hc m, hm_eq, coe_maskToFinset_codeCenterMask hc]
    let S' : Finset Z := (maskToFinset n m).subtype (· ∈ Z)
    have hS'_cl : Subgroup.closure (S' : Set Z) = ⊤ := by
      have himg : Z.subtype '' (S' : Set Z) = (maskToFinset n m : Set (CayleyElem n)) := by
        ext x
        simp only [S', Set.mem_image, Finset.mem_coe, Finset.mem_subtype, Subgroup.coe_subtype,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hxmem⟩ ↦ hxmem, fun hxmem ↦
          ⟨hcl_Z ▸ Subgroup.subset_closure hxmem, hxmem⟩⟩
      apply Subgroup.map_injective Z.subtype_injective
      rw [MonoidHom.map_closure, himg, hcl_Z, Subgroup.map_top, Subgroup.range_subtype]
    have hS'_card : S'.card ≤ (maskToFinset n m).card := by
      rw [Finset.card_subtype]
      exact Finset.card_filter_le _ _
    change Group.rank Z ≤ codeCenterRank n c
    rw [codeCenterRank, ← hm_card, maskCard_eq]
    exact (Group.rank_le hS'_cl).trans hS'_card

private def isAutCode (n c fc : ℕ) : Prop :=
  fc < n ^ n ∧
    (∀ i < n, ∀ j < n,
      seqGet n fc (codeMul n c i j) = codeMul n c (seqGet n fc i) (seqGet n fc j)) ∧
    (∀ i < n, ∀ j < n, seqGet n fc i = seqGet n fc j → i = j)

private instance (n c : ℕ) : DecidablePred (isAutCode n c) :=
  fun fc ↦ inferInstanceAs (Decidable
    (fc < n ^ n ∧
      (∀ i < n, ∀ j < n,
        seqGet n fc (codeMul n c i j) = codeMul n c (seqGet n fc i) (seqGet n fc j)) ∧
      (∀ i < n, ∀ j < n, seqGet n fc i = seqGet n fc j → i = j)))

private def codeAutCount (n c : ℕ) : ℕ :=
  ∑ fc ∈ Finset.range (n ^ n), if isAutCode n c fc then 1 else 0

private lemma primrec_codeAutCount : Primrec₂ codeAutCount := by
  let hn4 : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  let hc4 : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  let hfc4 : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hi4 : Primrec fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.2 := Primrec.snd.comp Primrec.fst
  have hmul_j : PrimrecRel fun (r : ((ℕ × ℕ) × ℕ) × ℕ) (j : ℕ) ↦
      seqGet r.1.1.1 r.1.2 (codeMul r.1.1.1 r.1.1.2 r.2 j) =
        codeMul r.1.1.1 r.1.1.2 (seqGet r.1.1.1 r.1.2 r.2) (seqGet r.1.1.1 r.1.2 j) :=
    (primrecPred_eq_of
      (primrec_seqGet_of hn4 hfc4 (primrec_codeMul_of hn4 hc4 hi4 Primrec.snd))
      (primrec_codeMul_of hn4 hc4 (primrec_seqGet_of hn4 hfc4 hi4)
        (primrec_seqGet_of hn4 hfc4 Primrec.snd))).primrecRel
  have hmul_i : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (i : ℕ) ↦
      ∀ j < q.1.1, seqGet q.1.1 q.2 (codeMul q.1.1 q.1.2 i j) =
        codeMul q.1.1 q.1.2 (seqGet q.1.1 q.2 i) (seqGet q.1.1 q.2 j) :=
    (hmul_j.forall_lt_bound (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).primrecRel
  have hinj_j : PrimrecRel fun (r : ((ℕ × ℕ) × ℕ) × ℕ) (j : ℕ) ↦
      seqGet r.1.1.1 r.1.2 r.2 = seqGet r.1.1.1 r.1.2 j → r.2 = j :=
    (primrecPred_imp
      (primrecPred_eq_of (primrec_seqGet_of hn4 hfc4 hi4) (primrec_seqGet_of hn4 hfc4 Primrec.snd))
      (primrecPred_eq_of hi4 Primrec.snd)).primrecRel
  have hinj_i : PrimrecRel fun (q : (ℕ × ℕ) × ℕ) (i : ℕ) ↦
      ∀ j < q.1.1, seqGet q.1.1 q.2 i = seqGet q.1.1 q.2 j → i = j :=
    (hinj_j.forall_lt_bound (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).primrecRel
  let hn2 : Primrec fun q : (ℕ × ℕ) × ℕ ↦ q.1.1 := Primrec.fst.comp Primrec.fst
  have hrel : PrimrecRel fun (p : ℕ × ℕ) (fc : ℕ) ↦ isAutCode p.1 p.2 fc :=
    ((primrecPred_lt_of Primrec.snd (Primrec.nat_pow.comp hn2 hn2)).and
      ((hmul_i.forall_lt_bound hn2).and (hinj_i.forall_lt_bound hn2))).primrecRel
  exact Primrec.finset_sum_range (Primrec.nat_pow.comp Primrec.fst Primrec.fst)
    (Primrec.ite hrel (Primrec.const 1) (Primrec.const 0)).to₂

private lemma codeAutCount_eq {n c : ℕ} (hc : isGroupCode n c) :
    let _ : Group (CayleyElem n) := groupOfCode hc
    codeAutCount n c = Nat.card (MulAut (CayleyElem n)) := by
  intro _
  classical
  have instFinAut : Finite (MulAut (CayleyElem n)) :=
    Finite.of_injective (fun φ : MulAut (CayleyElem n) ↦ (φ : CayleyElem n → CayleyElem n))
      DFunLike.coe_injective
  have instFintypeAut : Fintype (MulAut (CayleyElem n)) := Fintype.ofFinite _
  rw [codeAutCount, Nat.card_eq_fintype_card, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  refine Finset.card_bij (fun fc hfc ↦ ?_) ?_ ?_ ?_
  · have ha := (Finset.mem_filter.mp hfc).2
    let f : CayleyElem n →* CayleyElem n :=
      { toFun := fun i ↦ ⟨⟨seqGet n fc i.toFin.1, seqGet_lt hc.1⟩⟩
        map_one' := by
          have hmul : ∀ x y : CayleyElem n,
              (⟨⟨seqGet n fc (x * y).toFin.1, seqGet_lt hc.1⟩⟩ : CayleyElem n) =
                ⟨⟨seqGet n fc x.toFin.1, seqGet_lt hc.1⟩⟩ *
                  ⟨⟨seqGet n fc y.toFin.1, seqGet_lt hc.1⟩⟩ :=
            fun x y ↦ CayleyElem.val_ext (ha.2.1 x.toFin.1 x.toFin.2 y.toFin.1 y.toFin.2)
          let m : CayleyElem n → CayleyElem n := fun i ↦ ⟨⟨seqGet n fc i.toFin.1, seqGet_lt hc.1⟩⟩
          have h11 : m 1 * m 1 = m 1 := by rw [← hmul 1 1, mul_one]
          exact mul_right_cancel (b := m 1) (h11.trans (one_mul _).symm)
        map_mul' := fun i j ↦ CayleyElem.val_ext (ha.2.1 i.toFin.1 i.toFin.2 j.toFin.1 j.toFin.2) }
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun i j hij ↦
        CayleyElem.val_ext (ha.2.2 i.toFin.1 i.toFin.2 j.toFin.1 j.toFin.2
          (congrArg (fun z : CayleyElem n ↦ z.toFin.1) hij)), rfl⟩
    exact MulEquiv.ofBijective f hbij
  · intro _ _; exact Finset.mem_univ _
  · intro fc₁ hfc₁ fc₂ hfc₂ heq
    have ha₁ := (Finset.mem_filter.mp hfc₁).2.1
    have ha₂ := (Finset.mem_filter.mp hfc₂).2.1
    have hseq : ∀ i < n, seqGet n fc₁ i = seqGet n fc₂ i := fun i hi ↦
      congrArg (fun z : CayleyElem n ↦ z.toFin.1)
        (MulEquiv.ext_iff.mp heq (⟨⟨i, hi⟩⟩ : CayleyElem n))
    exact baseCode_inj ha₁ ha₂ hseq
  · intro φ _
    let a : ℕ → ℕ := fun i ↦ if hi : i < n then (φ ⟨⟨i, hi⟩⟩).toFin.1 else 0
    have ha_lt : ∀ i < n, a i < n := fun i hi ↦ by
      simp only [a, hi, ↓reduceDIte]
      exact (φ ⟨⟨i, hi⟩⟩).toFin.2
    let fc : ℕ := ∑ i ∈ Finset.range n, a i * n ^ i
    have hfc_lt : fc < n ^ n := baseCode_lt n n a ha_lt
    have hfc_get : ∀ {i : ℕ} (hi : i < n), seqGet n fc i = (φ ⟨⟨i, hi⟩⟩).toFin.1 := fun hi ↦ by
      rw [seqGet_baseCode hc.1 a ha_lt hi]
      simp only [a, hi, ↓reduceDIte]
    have hisAut : isAutCode n c fc := by
      refine ⟨hfc_lt, ?_, ?_⟩
      · intro i hi j hj
        have hmul_lt : codeMul n c i j < n := seqGet_lt hc.1
        have hmul_eq : (⟨⟨codeMul n c i j, hmul_lt⟩⟩ : CayleyElem n) =
            ⟨⟨i, hi⟩⟩ * ⟨⟨j, hj⟩⟩ := rfl
        rw [hfc_get hmul_lt, hfc_get hi, hfc_get hj, hmul_eq, map_mul]
        rfl
      · intro i hi j hj hseq
        rw [hfc_get hi, hfc_get hj] at hseq
        have hφ : φ ⟨⟨i, hi⟩⟩ = φ ⟨⟨j, hj⟩⟩ := CayleyElem.val_ext hseq
        exact congrArg (fun z : CayleyElem n ↦ z.toFin.1) (φ.injective hφ)
    refine ⟨fc, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfc_lt, hisAut⟩, ?_⟩
    ext ⟨⟨i, hi⟩⟩
    exact hfc_get hi

/-- Computes the Kalithasan–Thomas cardinality search bound
$(|\mathrm{Aut}(G)|\,|Z(G)|^{2\mu(G)})^{d(Z(G)) + 1}$ from a group code `(n, c)`. -/
def codeBound (n c : ℕ) : ℕ :=
  (codeAutCount n c * codeCenterCard n c ^ (2 * codeMaxIrredGen n c)) ^ (codeCenterRank n c + 1)

/-- Binary primitive recursiveness of `Papers.arxiv_2602_18829.codeBound`. -/
theorem primrec_codeBound : Primrec₂ codeBound :=
  (Primrec.nat_pow.comp
    (Primrec.nat_mul.comp primrec_codeAutCount
      (Primrec.nat_pow.comp primrec_codeCenterCard
        (Primrec.nat_mul.comp (Primrec.const 2) primrec_codeMaxIrredGen)))
    (Primrec.succ.comp primrec_codeCenterRank)).to₂

/-- On any valid group code `(n, c)`, `Papers.arxiv_2602_18829.codeBound n c` equals
$(|\mathrm{Aut}(G)|\,|Z(G)|^{2\mu(G)})^{d(Z(G)) + 1}$ for `G = CayleyElem n` equipped with
`Papers.arxiv_2602_18829.groupOfCode hc`. -/
theorem codeBound_eq {n c : ℕ} (hc : isGroupCode n c) :
    let _ : Group (CayleyElem n) := groupOfCode hc
    codeBound n c =
      (Nat.card (MulAut (CayleyElem n)) *
        Nat.card (Subgroup.center (CayleyElem n)) ^ (2 * maxIrredGenCard (CayleyElem n))) ^
          (Group.rank (Subgroup.center (CayleyElem n)) + 1) := by
  intro _
  rw [codeBound, codeAutCount_eq hc, codeCenterCard_eq hc, codeMaxIrredGen_eq hc,
    codeCenterRank_eq hc]

end Papers.arxiv_2602_18829
