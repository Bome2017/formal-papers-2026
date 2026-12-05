module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric polynomials on set-theoretic quiver representations", arXiv:2606.16956,
   https://arxiv.org/abs/2606.16956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16956.Graphs
public import Papers.arxiv_2606_16956.QuiverReps
public import Papers.arxiv_2606_16956.GraphEncoding
public import Papers.arxiv_2606_16956.CardVectors
public import Papers.arxiv_2606_16956.RepresentableDAGs
public import Papers.arxiv_2606_16956.GeneratingFunctions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Eventually Constant Representations Over Cyclic Quivers

Formalizes Section 5.2 and the 3-cycle representation-graph stabilization bridge from
Section 2.5 of Radford Green, Cornell Holmes, and Mee Seong Im, "Multisymmetric polynomials on
set-theoretic quiver representations" (`arXiv:2606.16956`), under standard Lean axioms.

## Main declarations

- `CyclicQuiver.instQuiverZMod`, `CyclicQuiver.cyclic_quiverNonterminal`,
  `CyclicQuiver.cyclicRepEquiv`, `CyclicQuiver.cyclicRepOnEquiv`, `CyclicQuiver.cyclicComp`,
  `CyclicQuiver.returnMap`, `CyclicQuiver.IsEventuallyConstantEndo`,
  `CyclicQuiver.isEventuallyConstant_cyclic_iff`,
  `CyclicQuiver.isEventuallyConstant_cyclic_of_card_eq_one`
- `CyclicQuiver.isEventuallyConstant_threeCycle_iff`, `CyclicQuiver.stabilizesIn_threeCycle_iff`
- `CyclicQuiver.cyclicAdjMatrix_apply`, `CyclicQuiver.shiftVec`,
  `CyclicQuiver.targetGenFunOn_cyclic_of_mem_transversals`,
  `CyclicQuiver.targetGenFunOn_cyclic_rec`
- `CyclicQuiver.e2Int`, `CyclicQuiver.e2`, `CyclicQuiver.e2_eq_half_sum`, `CyclicQuiver.vecZPow`,
  `CyclicQuiver.targetGenFunOn_cyclic_eq_poly`, `CyclicQuiver.targetGenFun_cyclic_eq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16956

open Finset
open scoped Matrix Nat Papers.arxiv_2606_16956

namespace CyclicQuiver

/-! ### Cyclic Quiver Structure, Compositions, and Eventual Constancy -/

/-- Scoped quiver structure on `ZMod k` representing the cyclic quiver
$0 \to 1 \to \cdots \to k - 1 \to 0$. -/
scoped instance instQuiverZMod (k : ℕ) : Quiver (ZMod k) where
  Hom a b := { _u : Unit // b = a + 1 }

open scoped CyclicQuiver

/-- Scoped `Fintype` instance for arrows in the cyclic quiver on `ZMod k`. -/
scoped instance instFintypeZModHom (k : ℕ) (a b : ZMod k) : Fintype (a ⟶ b) :=
  Subtype.fintype fun _ : Unit ↦ b = a + 1

/-- Scoped `DecidableEq` instance for arrows in the cyclic quiver on `ZMod k`. -/
scoped instance instDecidableEqZModHom (k : ℕ) (a b : ZMod k) : DecidableEq (a ⟶ b) :=
  Subtype.instDecidableEq

theorem card_zmodHom (k : ℕ) (a b : ZMod k) :
    Fintype.card (a ⟶ b) = if b = a + 1 then 1 else 0 := by
  split_ifs with h
  · exact Fintype.card_eq_one_iff.2 ⟨⟨(), h⟩, fun ⟨⟨⟩, _⟩ ↦ rfl⟩
  · exact @Fintype.card_eq_zero _ _ ⟨fun e ↦ h e.2⟩

private lemma length_pathMp {Q₀ : Type*} [Quiver Q₀] {a b b' : Q₀} (h : b = b')
    (p : Quiver.Path a b) : (Eq.mp (congrArg (Quiver.Path a) h) p).length = p.length := by
  subst h; rfl

/-- Canonical path of length `m` in `ZMod k` starting at `a`. -/
def walkFrom {k : ℕ} (a : ZMod k) : ∀ m : ℕ, Quiver.Path a (a + (m : ZMod k))
  | 0 => Eq.mp (congrArg (Quiver.Path a) (by simp : a = a + ((0 : ℕ) : ZMod k))) Quiver.Path.nil
  | m + 1 => (walkFrom a m).cons ⟨(), by push_cast; ring⟩

@[simp]
theorem length_walkFrom {k : ℕ} (a : ZMod k) (m : ℕ) : (walkFrom a m).length = m := by
  induction m with
  | zero =>
    rw [walkFrom, length_pathMp (by simp : a = a + ((0 : ℕ) : ZMod k)), Quiver.Path.length_nil]
  | succ m ih => simp [walkFrom, ih]

theorem cyclic_isSinkless (k : ℕ) : IsSinkless (ZMod k) := fun a ↦ ⟨a + 1, ⟨⟨(), rfl⟩⟩⟩

/-- For `k ≠ 0`, the cyclic quiver on `ZMod k` is nonterminal. -/
theorem cyclic_quiverNonterminal (k : ℕ) [NeZero k] : QuiverNonterminal (ZMod k) where
  no_sink := cyclic_isSinkless k
  long_path b := by
    have hcast : b + (k : ZMod k) = b := by simp
    refine ⟨b, Eq.mp (congrArg (Quiver.Path b) hcast) (walkFrom b k), ?_⟩
    rw [length_pathMp hcast, length_walkFrom, ZMod.card]

/-- Equivalence between set-valued representations of the cyclic quiver on `ZMod k` and tuples of
maps $(W_i : V_i \to V_{i+1})_{i \in \mathbb Z/k\mathbb Z}$. -/
def cyclicRepEquiv {k : ℕ} (V : ZMod k → Type*) :
    SetRep (ZMod k) V ≃ ∀ i : ZMod k, V i → V (i + 1) where
  toFun W i u := W.map ⟨(), rfl⟩ u
  invFun W := ⟨fun {_ _} α u ↦ α.2 ▸ W _ u⟩
  left_inv W := by ext a b α u; rcases α with ⟨⟨⟩, rfl⟩; rfl
  right_inv _ := rfl

@[simp]
theorem cyclicRepEquiv_apply {k : ℕ} {V : ZMod k → Type*} (W : SetRep (ZMod k) V)
    (i : ZMod k) (u : V i) :
    cyclicRepEquiv V W i u = W.map (⟨(), rfl⟩ : i ⟶ i + 1) u := rfl

@[simp]
theorem cyclicRepEquiv_symm_map {k : ℕ} {V : ZMod k → Type*}
    (W : ∀ i : ZMod k, V i → V (i + 1)) {a b : ZMod k} (α : a ⟶ b) (u : V a) :
    ((cyclicRepEquiv V).symm W).map α u = α.2 ▸ W a u := rfl

/-- Equivalence between `RepOn V Finset.univ` on `ZMod k` and tuples of maps
$(W_i : V_i \to V_{i+1})_{i \in \mathbb Z/k\mathbb Z}$. -/
def cyclicRepOnEquiv {k : ℕ} [NeZero k] (V : ZMod k → Type*) [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] :
    RepOn V Finset.univ ≃ ∀ i : ZMod k, V i → V (i + 1) where
  toFun W i u := (W.map (⟨(), rfl⟩ : i ⟶ i + 1) ⟨u, mem_fiber.2 (Finset.mem_univ _)⟩).1
  invFun W := ⟨fun {_ _} α u ↦ ⟨α.2 ▸ W _ u.1, mem_fiber.2 (Finset.mem_univ _)⟩⟩
  left_inv W := by
    ext a b α u; rcases α with ⟨⟨⟩, rfl⟩
    exact congrArg (fun x ↦ (W.map ⟨(), rfl⟩ x).1) (Subtype.ext rfl)
  right_inv _ := rfl

@[simp]
theorem cyclicRepOnEquiv_apply {k : ℕ} [NeZero k] {V : ZMod k → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (W : RepOn V Finset.univ) (i : ZMod k) (u : V i) :
    cyclicRepOnEquiv V W i u =
      (W.map (⟨(), rfl⟩ : i ⟶ i + 1) ⟨u, mem_fiber.2 (Finset.mem_univ _)⟩).1 := rfl

@[simp]
theorem cyclicRepOnEquiv_symm_map {k : ℕ} [NeZero k] {V : ZMod k → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (W : ∀ i : ZMod k, V i → V (i + 1)) {a b : ZMod k} (α : a ⟶ b)
    (u : ↥(fiber (Finset.univ : Finset (RepVertex V)) a)) :
    (((cyclicRepOnEquiv V).symm W).map α u).1 = α.2 ▸ W a u.1 := rfl

/-- Cyclic composition $W_{a+m-1} \circ \cdots \circ W_a : V_a \to V_{a+m}$ of length `m`. -/
def cyclicComp {k : ℕ} {V : ZMod k → Type*} (W : ∀ i : ZMod k, V i → V (i + 1))
    (a : ZMod k) : ∀ m : ℕ, V a → V (a + (m : ZMod k))
  | 0, x => (by simp : a = a + ((0 : ℕ) : ZMod k)) ▸ x
  | m + 1, x =>
    (by push_cast; ring : (a + (m : ZMod k)) + 1 = a + ((m + 1 : ℕ) : ZMod k)) ▸
      W (a + (m : ZMod k)) (cyclicComp W a m x)

private lemma eq_rec_heq' {α : Sort*} {P : α → Sort*} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by subst h; rfl

private lemma eq_rec_eq_of_heq {α : Sort*} {P : α → Sort*} {a b : α} (h : a = b)
    {x : P a} {y : P b} (hxy : HEq x y) : (h ▸ x) = y := by subst h; exact eq_of_heq hxy

private lemma apply_heq {k : ℕ} {V : ZMod k → Type*} (W : ∀ i : ZMod k, V i → V (i + 1))
    {a b : ZMod k} (hab : a = b) {x : V a} {y : V b} (hxy : HEq x y) :
    HEq (W a x) (W b y) := by subst hab; rw [eq_of_heq hxy]

private lemma cyclicComp_heq_of_eq {k : ℕ} {V : ZMod k → Type*}
    (W : ∀ i : ZMod k, V i → V (i + 1)) {a b : ZMod k} (hab : a = b)
    {m n : ℕ} (hmn : m = n) {x : V a} {y : V b} (hxy : HEq x y) :
    HEq (cyclicComp W a m x) (cyclicComp W b n y) := by
  subst hab; subst hmn; rw [eq_of_heq hxy]

theorem path_target_eq {k : ℕ} {a b : ZMod k} (p : Quiver.Path a b) :
    b = a + (p.length : ZMod k) := by
  induction p with | nil => simp | cons _ α ih => simp [ih, α.2]; ring

theorem evalPath_heq_cyclicComp {k : ℕ} {V : ZMod k → Type*} (W : SetRep (ZMod k) V)
    {a b : ZMod k} (p : Quiver.Path a b) (x : V a) :
    HEq (W.evalPath p x) (cyclicComp (cyclicRepEquiv V W) a p.length x) := by
  induction p with
  | nil =>
    rw [SetRep.evalPath_nil, Quiver.Path.length_nil, cyclicComp]; exact (eq_rec_heq' _ x).symm
  | @cons c d p α ih =>
    have hmap : HEq (W.map α (W.evalPath p x)) (cyclicRepEquiv V W c (W.evalPath p x)) := by
      rcases α with ⟨⟨⟩, rfl⟩; rfl
    have hsucc : HEq (cyclicComp (cyclicRepEquiv V W) a (p.length + 1) x)
        (cyclicRepEquiv V W (a + (p.length : ZMod k))
          (cyclicComp (cyclicRepEquiv V W) a p.length x)) := by
      rw [cyclicComp]; exact eq_rec_heq' _ _
    rw [SetRep.evalPath_cons, Quiver.Path.length_cons]
    exact hmap.trans ((apply_heq (cyclicRepEquiv V W) (path_target_eq p) ih).trans hsucc.symm)

theorem evalPath_eq_cyclicComp {k : ℕ} {V : ZMod k → Type*} (W : SetRep (ZMod k) V)
    {a b : ZMod k} (p : Quiver.Path a b) (x : V a) :
    (path_target_eq p ▸ W.evalPath p x) = cyclicComp (cyclicRepEquiv V W) a p.length x :=
  eq_rec_eq_of_heq (path_target_eq p) (evalPath_heq_cyclicComp W p x)

private lemma cyclicComp_add_heq {k : ℕ} {V : ZMod k → Type*}
    (W : ∀ i : ZMod k, V i → V (i + 1)) (a : ZMod k) (m n : ℕ) (x : V a) :
    HEq (cyclicComp W a (m + n) x)
      (cyclicComp W (a + (m : ZMod k)) n (cyclicComp W a m x)) := by
  induction n with
  | zero => rw [Nat.add_zero, cyclicComp]; exact (eq_rec_heq' _ _).symm
  | succ n ih =>
    rw [← Nat.add_assoc, cyclicComp, cyclicComp]
    exact (eq_rec_heq' _ _).trans
      ((apply_heq W (by push_cast; ring) ih).trans (eq_rec_heq' _ _).symm)

/-- Return endomorphism $W_{i+k-1} \circ \cdots \circ W_i : V_i \to V_i$ around the `k`-cycle. -/
def returnMap {k : ℕ} {V : ZMod k → Type*}
    (W : ∀ i : ZMod k, V i → V (i + 1)) (i : ZMod k) : V i → V i :=
  fun x ↦ (by simp : i + (k : ZMod k) = i) ▸ cyclicComp W i k x

theorem returnMap_def {k : ℕ} {V : ZMod k → Type*}
    (W : ∀ i : ZMod k, V i → V (i + 1)) (i : ZMod k) (x : V i) :
    returnMap W i x = ((by simp : i + (k : ZMod k) = i) ▸ cyclicComp W i k x) := rfl

private lemma returnMap_heq_cyclicComp {k : ℕ} {V : ZMod k → Type*}
    (W : ∀ i : ZMod k, V i → V (i + 1)) (i : ZMod k) (x : V i) :
    HEq (returnMap W i x) (cyclicComp W i k x) := eq_rec_heq' _ _

private lemma cyclicComp_mul_heq {k : ℕ} {V : ZMod k → Type*}
    (W : ∀ i : ZMod k, V i → V (i + 1)) (i : ZMod k) (m : ℕ) (x : V i) :
    HEq (cyclicComp W i (m * k) x) ((returnMap W i)^[m] x) := by
  induction m with
  | zero => rw [Nat.zero_mul, cyclicComp, Function.iterate_zero, id_eq]; exact eq_rec_heq' _ x
  | succ m ih =>
    rw [Nat.succ_mul, Function.iterate_succ_apply']
    have hcomp := cyclicComp_heq_of_eq W
      (by simp [Nat.cast_mul] : i + ((m * k : ℕ) : ZMod k) = i) (rfl : k = k) ih
    exact (cyclicComp_add_heq W i (m * k) k x).trans
      (hcomp.trans (returnMap_heq_cyclicComp W i _).symm)

private lemma cyclicComp_succ_heq {k : ℕ} {V : ZMod k → Type*}
    (W : ∀ i : ZMod k, V i → V (i + 1)) (i : ZMod k) (n : ℕ) (x : V i) :
    HEq (cyclicComp W i (n + 1) x) (W (i + (n : ZMod k)) (cyclicComp W i n x)) := by
  rw [cyclicComp]; exact eq_rec_heq' _ _

private lemma cyclicComp_one_heq {k : ℕ} {V : ZMod k → Type*}
    (W : ∀ i : ZMod k, V i → V (i + 1)) (i : ZMod k) (x : V i) :
    HEq (cyclicComp W i 1 x) (W i x) :=
  (cyclicComp_succ_heq W i 0 x).trans
    (apply_heq W (by simp) (by rw [cyclicComp]; exact eq_rec_heq' _ _))

/-- Classical eventual constancy of an endomorphism `f : α → α`: there exist `c` and `l₀` such
that `f^[m] x = c` for all `m > l₀` and `x : α`. -/
def IsEventuallyConstantEndo {α : Type*} (f : α → α) : Prop :=
  ∃ (c : α) (l₀ : ℕ), ∀ m : ℕ, l₀ < m → ∀ x : α, f^[m] x = c

theorem isEventuallyConstantEndo_def {α : Type*} (f : α → α) :
    IsEventuallyConstantEndo f =
      (∃ (c : α) (l₀ : ℕ), ∀ m : ℕ, l₀ < m → ∀ x : α, f^[m] x = c) := rfl

theorem isEventuallyConstantEndo_iff {α : Type*} {f : α → α} :
    IsEventuallyConstantEndo f ↔ ∃ (c : α) (l₀ : ℕ), ∀ m : ℕ, l₀ < m → ∀ x : α, f^[m] x = c :=
  Iff.rfl

private lemma iterate_comp_shift {α β : Type*} (f : α → β) (g : β → α) :
    ∀ m : ℕ, ∀ y : β, (f ∘ g)^[m + 1] y = f ((g ∘ f)^[m] (g y))
  | 0, _ => rfl
  | m + 1, y => by
    rw [Function.iterate_succ_apply', iterate_comp_shift f g m y,
      Function.iterate_succ_apply']; rfl

private lemma isEventuallyConstantEndo_returnMap_succ {k : ℕ} [NeZero k] {V : ZMod k → Type*}
    (W : ∀ i : ZMod k, V i → V (i + 1)) (i : ZMod k)
    (h : IsEventuallyConstantEndo (returnMap W i)) :
    IsEventuallyConstantEndo (returnMap W (i + 1)) := by
  obtain ⟨c, l₀, hc⟩ := h
  have hkpos : 0 < k := NeZero.pos k
  have hcast : (i + 1) + ((k - 1 : ℕ) : ZMod k) = i := by
    rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_comm 1 (k - 1),
      Nat.sub_add_cancel hkpos, ZMod.natCast_self, add_zero]
  let g : V (i + 1) → V i := fun y ↦ hcast ▸ cyclicComp W (i + 1) (k - 1) y
  have hfg : W i ∘ g = returnMap W (i + 1) := funext fun y ↦ eq_of_heq
    ((((apply_heq W hcast.symm (eq_rec_heq' hcast _)).trans
      (cyclicComp_succ_heq W (i + 1) (k - 1) y).symm).trans
      (cyclicComp_heq_of_eq W rfl (Nat.sub_add_cancel hkpos) (HEq.refl y))).trans
      (returnMap_heq_cyclicComp W (i + 1) y).symm)
  have hgf : g ∘ W i = returnMap W i := funext fun x ↦ eq_of_heq
    (((eq_rec_heq' hcast _).trans
      ((cyclicComp_heq_of_eq W (by rw [Nat.cast_one]) (rfl : k - 1 = k - 1)
        (cyclicComp_one_heq W i x).symm).trans
        ((cyclicComp_add_heq W i 1 (k - 1) x).symm.trans
          (cyclicComp_heq_of_eq W rfl (by omega : 1 + (k - 1) = k) (HEq.refl x))))).trans
      (returnMap_heq_cyclicComp W i x).symm)
  refine ⟨W i c, l₀ + 1, fun m hm y ↦ ?_⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [← hfg, iterate_comp_shift, hgf, hc m' (by omega) (g y)]

private lemma isEventuallyConstantEndo_returnMap_forall {k : ℕ} [NeZero k] {V : ZMod k → Type*}
    (W : ∀ i : ZMod k, V i → V (i + 1))
    (h : ∃ i : ZMod k, IsEventuallyConstantEndo (returnMap W i)) :
    ∀ j : ZMod k, IsEventuallyConstantEndo (returnMap W j) := by
  obtain ⟨i, hi⟩ := h
  have hstep : ∀ n : ℕ, IsEventuallyConstantEndo (returnMap W (i + (n : ZMod k))) := fun n ↦ by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]; exact hi
    | succ n ih =>
      rw [show i + ((n + 1 : ℕ) : ZMod k) = (i + (n : ZMod k)) + 1 by push_cast; ring]
      exact isEventuallyConstantEndo_returnMap_succ W (i + (n : ZMod k)) ih
  intro j; have hj := hstep (j - i).val; rwa [ZMod.natCast_zmod_val, add_sub_cancel] at hj

private lemma coe_eq_rec {k : ℕ} {V : ZMod k → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] {U : Finset (RepVertex V)} {a b : ZMod k} (h : a = b)
    (z : ↥(fiber U a)) : (h ▸ z).1 = h ▸ z.1 := by subst h; rfl

section CyclicVars

variable {k : ℕ} [NeZero k] {V : ZMod k → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private lemma cyclicComp_repOnUniv_val (W : RepOn V Finset.univ)
    (a : ZMod k) (m : ℕ) (u : ↥(fiber (Finset.univ : Finset (RepVertex V)) a)) :
    (cyclicComp (cyclicRepEquiv (fun i ↦ ↥(fiber (Finset.univ : Finset (RepVertex V)) i)) W)
      a m u).1 = cyclicComp (cyclicRepOnEquiv V W) a m u.1 := by
  induction m with
  | zero => rw [cyclicComp, cyclicComp, coe_eq_rec]
  | succ m ih =>
    rw [cyclicComp, cyclicComp, coe_eq_rec]
    exact congrArg (fun z ↦ (by push_cast; ring : (a + (m : ZMod k)) + 1 =
      a + ((m + 1 : ℕ) : ZMod k)) ▸ (W.map ⟨(), rfl⟩ z).1)
      (Subtype.ext ih : _ =
        ⟨cyclicComp (cyclicRepOnEquiv V W) a m u.1, mem_fiber.2 (Finset.mem_univ _)⟩)

private lemma returnMap_repOnUniv_val (W : RepOn V Finset.univ)
    (i : ZMod k) (u : ↥(fiber (Finset.univ : Finset (RepVertex V)) i)) :
    (returnMap (cyclicRepEquiv (fun j ↦ ↥(fiber (Finset.univ : Finset (RepVertex V)) j)) W)
      i u).1 = returnMap (cyclicRepOnEquiv V W) i u.1 := by
  rw [returnMap_def, returnMap_def, coe_eq_rec, cyclicComp_repOnUniv_val]

private lemma isEventuallyConstantEndo_iff_of_equiv {α β : Type*} (e : α ≃ β)
    {f : α → α} {g : β → β} (hfg : ∀ x : α, e (f x) = g (e x)) :
    IsEventuallyConstantEndo f ↔ IsEventuallyConstantEndo g := by
  have hiter : ∀ m : ℕ, ∀ x : α, e (f^[m] x) = g^[m] (e x) := fun m x ↦ by
    induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', hfg, ih]
  exact ⟨fun ⟨c, l₀, hc⟩ ↦ ⟨e c, l₀, fun m hm y ↦ by
      rw [← e.apply_symm_apply y, ← hiter m (e.symm y), hc m hm (e.symm y)]⟩,
    fun ⟨c, l₀, hc⟩ ↦ ⟨e.symm c, l₀, fun m hm x ↦ e.injective (by
      rw [hiter m x, hc m hm (e x), e.apply_symm_apply])⟩⟩

private lemma cyclicComp_decompose_path {V' : ZMod k → Type*}
    (W : ∀ i : ZMod k, V' i → V' (i + 1)) (i : ZMod k) {a b : ZMod k}
    (p : Quiver.Path a b) (l₀ : ℕ) (hp : (l₀ + 2) * k < p.length) (x : V' a) :
    ∃ m : ℕ, l₀ < m ∧ ∃ y : V' i,
      HEq (cyclicComp W a p.length x) (cyclicComp W i (b - i).val ((returnMap W i)^[m] y)) := by
  let ra : ℕ := (i - a).val; let rb : ℕ := (b - i).val
  have hra : ra < k := ZMod.val_lt _; have hrb : rb < k := ZMod.val_lt _
  have hle_p : ra + rb ≤ p.length := by
    have : 2 * k ≤ (l₀ + 2) * k := Nat.mul_le_mul_right k (by omega); omega
  have hdiv : k ∣ p.length - (ra + rb) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle_p, Nat.cast_add,
      eq_sub_of_add_eq' (path_target_eq p).symm, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  obtain ⟨m, hm⟩ := exists_eq_mul_right_of_dvd hdiv
  rw [mul_comm] at hm
  have hplen : p.length = (ra + m * k) + rb := by omega
  have hmul : (l₀ + 2) * k = l₀ * k + 2 * k := by ring
  have hml : l₀ < m := Nat.lt_of_mul_lt_mul_right (by omega : l₀ * k < m * k)
  have hcast_a : a + (ra : ZMod k) = i := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
  let y : V' i := hcast_a ▸ cyclicComp W a ra x
  refine ⟨m, hml, y, ?_⟩
  have hmid := (cyclicComp_add_heq W a ra (m * k) x).trans
    ((cyclicComp_heq_of_eq W hcast_a (rfl : m * k = m * k)
      (eq_rec_heq' hcast_a (cyclicComp W a ra x)).symm).trans (cyclicComp_mul_heq W i m y))
  have hcast_ir : a + ((ra + m * k : ℕ) : ZMod k) = i := by
    rw [Nat.cast_add, ← add_assoc, hcast_a]; simp [Nat.cast_mul]
  exact (cyclicComp_heq_of_eq W rfl hplen (HEq.refl x)).trans
    ((cyclicComp_add_heq W a (ra + m * k) rb x).trans
      (cyclicComp_heq_of_eq W hcast_ir (rfl : rb = rb) hmid))

private lemma returnMap_iterate_eq_of_long_paths {U C : Finset (RepVertex V)}
    (hC : C ∈ transversals V) {W : RepOn V U} {l₀ : ℕ}
    (hl₀ : ∀ {a b : ZMod k} (p : Quiver.Path a b),
      l₀ < p.length → ∀ u : ↥(fiber U a), (W.evalPath p u).1 ∈ fiber C b)
    (i₀ : ZMod k) {m : ℕ} (hm : l₀ < m) (x : ↥(fiber U i₀)) :
    ((returnMap (cyclicRepEquiv (fun a ↦ ↥(fiber U a)) W) i₀)^[m] x).1 =
      transversalElem hC i₀ := by
  have hkpos : 0 < k := NeZero.pos k
  have hcast : i₀ + ((m * k : ℕ) : ZMod k) = i₀ := by simp [Nat.cast_mul]
  let p : Quiver.Path i₀ i₀ := Eq.mp (congrArg (Quiver.Path i₀) hcast) (walkFrom i₀ (m * k))
  have hlen : p.length = m * k := by rw [length_pathMp hcast, length_walkFrom]
  have hmem := hl₀ p (by have := Nat.le_mul_of_pos_right m hkpos; omega) x
  rw [fiber_transversal_eq_singleton hC i₀, Finset.mem_singleton] at hmem
  let W0 := cyclicRepEquiv (fun a ↦ ↥(fiber U a)) W
  have hev := congrArg Subtype.val (eq_of_heq ((evalPath_heq_cyclicComp W p x).trans
    ((cyclicComp_heq_of_eq W0 rfl hlen (HEq.refl x)).trans (cyclicComp_mul_heq W0 i₀ m x))))
  exact hev.symm.trans hmem

private lemma evalPath_eq_cyclicComp_of_returnMap {U : Finset (RepVertex V)} (W : RepOn V U)
    (i : ZMod k) {l₀ : ℕ} {c₀ : ↥(fiber U i)}
    (hc₀ : ∀ m, l₀ < m → ∀ y : ↥(fiber U i),
      (returnMap (cyclicRepEquiv (fun a ↦ ↥(fiber U a)) W) i)^[m] y = c₀)
    {a b : ZMod k} (p : Quiver.Path a b) (hp : (l₀ + 2) * k < p.length) (u : ↥(fiber U a)) :
    (W.evalPath p u).1 = ((by rw [ZMod.natCast_zmod_val, add_sub_cancel] :
      i + ((b - i).val : ZMod k) = b) ▸
        cyclicComp (cyclicRepEquiv (fun a ↦ ↥(fiber U a)) W) i (b - i).val c₀).1 := by
  obtain ⟨m, hml, y, hdecomp⟩ :=
    cyclicComp_decompose_path (cyclicRepEquiv (fun a ↦ ↥(fiber U a)) W) i p l₀ hp u
  rw [hc₀ m hml y] at hdecomp
  exact congrArg Subtype.val (eq_of_heq ((evalPath_heq_cyclicComp W p u).trans
    (hdecomp.trans (eq_rec_heq' (P := fun t ↦ ↥(fiber U t)) _ _).symm)))

/-- Eventual constancy characterization on any vertex subset `U ⊆ V`: `W : RepOn V U` is
eventually constant iff at least one return map around the `k`-cycle is eventually constant in the
classical sense. -/
theorem isEventuallyConstant_cyclicOn_iff {U : Finset (RepVertex V)} (W : RepOn V U) :
    IsEventuallyConstant W ↔
      ∃ i : ZMod k,
        IsEventuallyConstantEndo
          (returnMap (cyclicRepEquiv (fun a ↦ ↥(fiber U a)) W) i) := by
  let W' := cyclicRepEquiv (fun a ↦ ↥(fiber U a)) W
  constructor
  · intro hW; rw [isEventuallyConstant_def] at hW
    obtain ⟨C, hC, hCU, _, l₀, hl₀⟩ := hW
    refine ⟨0, ⟨transversalElem hC 0, mem_fiber.2 (hCU (transversalElem_mem hC 0))⟩, l₀,
      fun m hm x ↦ Subtype.ext (returnMap_iterate_eq_of_long_paths hC hl₀ 0 hm x)⟩
  · rintro ⟨i, c₀, l₀, hc₀⟩
    have hc : ∀ j : ZMod k, i + ((j - i).val : ZMod k) = j := fun j ↦ by
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    let fC : ∀ j : ZMod k, V j := fun j ↦ (hc j ▸ cyclicComp W' i (j - i).val c₀).1
    let C := mkTransversal fC; have hC := mkTransversal_mem_transversals fC
    have hCU : C ⊆ U := fun ⟨j, v⟩ hv ↦ by
      rw [← mem_fiber, fiber_mkTransversal, Finset.mem_singleton] at hv
      subst hv; exact mem_fiber.1 (hc j ▸ cyclicComp W' i (j - i).val c₀).2
    have hl : ∀ {a b : ZMod k} (p : Quiver.Path a b),
        (l₀ + 2) * k < p.length → ∀ u : ↥(fiber U a), (W.evalPath p u).1 ∈ fiber C b :=
      fun {a b} p hp u ↦ by
        rw [fiber_mkTransversal, Finset.mem_singleton]
        exact evalPath_eq_cyclicComp_of_returnMap W i hc₀ p hp u
    exact ⟨C, hC, hCU,
      isClosedUnder_of_long_paths_mem_transversal (cyclic_quiverNonterminal k) hC hCU hl,
      (l₀ + 2) * k, hl⟩

/-- Equivalence of eventual constancy for `W : RepOn V Finset.univ` on the cyclic quiver with
existence of an eventually constant return map `returnMap (cyclicRepOnEquiv V W) i`. -/
theorem isEventuallyConstant_cyclic_iff (W : RepOn V Finset.univ) :
    IsEventuallyConstant W ↔
      ∃ i : ZMod k, IsEventuallyConstantEndo (returnMap (cyclicRepOnEquiv V W) i) := by
  rw [isEventuallyConstant_cyclicOn_iff]
  exact exists_congr fun i ↦ isEventuallyConstantEndo_iff_of_equiv
    ⟨fun x ↦ x.1, fun v ↦ ⟨v, mem_fiber.2 (Finset.mem_univ _)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    fun x ↦ returnMap_repOnUniv_val W i x

/-- Equivalence of eventual constancy for `W : RepOn V Finset.univ` on the cyclic quiver with
all return maps `returnMap (cyclicRepOnEquiv V W) i` being eventually constant. -/
theorem isEventuallyConstant_cyclic_iff_forall (W : RepOn V Finset.univ) :
    IsEventuallyConstant W ↔
      ∀ i : ZMod k, IsEventuallyConstantEndo (returnMap (cyclicRepOnEquiv V W) i) :=
  (isEventuallyConstant_cyclic_iff W).trans
    ⟨isEventuallyConstantEndo_returnMap_forall _, fun h ↦ ⟨0, h 0⟩⟩

/-- Singleton-fiber corollary (Section 5.2): if some fiber `U_i` has cardinality `1`, then every
representation on `U` is eventually constant. -/
theorem isEventuallyConstant_cyclic_of_card_eq_one {U : Finset (RepVertex V)}
    (h1 : ∃ i : ZMod k, #(fiber U i) = 1) (W : RepOn V U) :
    IsEventuallyConstant W := by
  rw [isEventuallyConstant_cyclicOn_iff]
  obtain ⟨i, hi⟩ := h1
  have : Subsingleton ↥(fiber U i) :=
    Fintype.card_le_one_iff_subsingleton.1 (by rw [Fintype.card_coe, hi])
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega : 0 < #(fiber U i))
  exact ⟨i, ⟨u, hu⟩, 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- When some fiber `U_i` has cardinality `1`, `eventuallyConstantRepsOn V U = Finset.univ`. -/
theorem eventuallyConstantRepsOn_cyclic_eq_univ {U : Finset (RepVertex V)}
    (h1 : ∃ i : ZMod k, #(fiber U i) = 1) :
    eventuallyConstantRepsOn V U = Finset.univ := by
  ext W; simp [mem_eventuallyConstantRepsOn, isEventuallyConstant_cyclic_of_card_eq_one h1 W]

end CyclicVars

/-! ### 3-Cycle Quiver Specialization (`Ex:3-cycle_quiver_graph`) -/

theorem returnMap_threeCycle_zero {V : ZMod 3 → Type*}
    (W : ∀ i : ZMod 3, V i → V (i + 1)) (x : V 0) :
    returnMap W (0 : ZMod 3) x = W 2 (W 1 (W 0 x)) := by
  have h0 := returnMap_heq_cyclicComp W (0 : ZMod 3) x
  have h1 := cyclicComp_succ_heq W (0 : ZMod 3) 2 x
  have h2 := apply_heq W (by decide : (0 : ZMod 3) + (2 : ℕ) = 2)
    (cyclicComp_succ_heq W (0 : ZMod 3) 1 x)
  have h3 := apply_heq W (rfl : (2 : ZMod 3) = 2)
    (apply_heq W (by decide : (0 : ZMod 3) + (1 : ℕ) = 1) (cyclicComp_one_heq W 0 x))
  exact eq_of_heq (h0.trans (h1.trans (h2.trans h3)))

/-- Bridge to Example `\label{Ex:3-cycle_quiver_graph}`: a 3-cycle representation is eventually
constant iff the 3-step composition $W_2 \circ W_1 \circ W_0$ is eventually constant on $V_0$. -/
theorem isEventuallyConstant_threeCycle_iff {V : ZMod 3 → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (W : RepOn V Finset.univ) :
    IsEventuallyConstant W ↔
      IsEventuallyConstantEndo
        (cyclicRepOnEquiv V W 2 ∘ cyclicRepOnEquiv V W 1 ∘ cyclicRepOnEquiv V W 0) := by
  rw [isEventuallyConstant_cyclic_iff_forall]
  have heq : returnMap (cyclicRepOnEquiv V W) 0 =
      cyclicRepOnEquiv V W 2 ∘ cyclicRepOnEquiv V W 1 ∘ cyclicRepOnEquiv V W 0 :=
    funext (returnMap_threeCycle_zero _)
  exact ⟨fun h ↦ heq ▸ h 0, fun h ↦ isEventuallyConstantEndo_returnMap_forall _ ⟨0, heq ▸ h⟩⟩

private lemma stabilizesIn_cyclic_iff {k : ℕ} [NeZero k] {V : ZMod k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {C : Finset (RepVertex V)}
    (hC : C ∈ transversals V) (W : RepOn V Finset.univ) (i₀ : ZMod k) :
    StabilizesIn C W ↔
      IsClosedUnder C W ∧
        ∃ l₀ : ℕ, ∀ m : ℕ, l₀ < m → ∀ x : V i₀,
          (returnMap (cyclicRepOnEquiv V W) i₀)^[m] x = transversalElem hC i₀ := by
  let W' := cyclicRepOnEquiv V W
  let W0 := cyclicRepEquiv (fun i ↦ ↥(fiber (Finset.univ : Finset (RepVertex V)) i)) W
  have hiter : ∀ (n : ℕ) (z : ↥(fiber (Finset.univ : Finset (RepVertex V)) i₀)),
      ((returnMap W0 i₀)^[n] z).1 = (returnMap W' i₀)^[n] z.1 := fun n z ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        returnMap_repOnUniv_val W i₀, ih]
  constructor
  · rintro ⟨hclosed, l₀, hl₀⟩
    refine ⟨hclosed, l₀, fun m hm x ↦ ?_⟩
    let x0 : ↥(fiber (Finset.univ : Finset (RepVertex V)) i₀) :=
      ⟨x, mem_fiber.2 (Finset.mem_univ _)⟩
    rw [← hiter m x0]
    exact returnMap_iterate_eq_of_long_paths hC hl₀ i₀ hm x0
  · rintro ⟨hclosed, l₀, hl₀⟩
    refine ⟨hclosed, (l₀ + 2) * k, fun {a b} p hp u ↦ ?_⟩
    let c₀ : ↥(fiber (Finset.univ : Finset (RepVertex V)) i₀) :=
      ⟨transversalElem hC i₀, mem_fiber.2 (Finset.mem_univ _)⟩
    have hc : ∀ m, l₀ < m → ∀ y, (returnMap W0 i₀)^[m] y = c₀ := fun m hml y ↦
      Subtype.ext (by rw [hiter m y]; exact hl₀ m hml y.1)
    have hrec_mem : ∀ {x z : ZMod k} (h : x = z)
        (w : ↥(fiber (Finset.univ : Finset (RepVertex V)) x)),
        w.1 ∈ fiber C x → (h ▸ w).1 ∈ fiber C z := by intro _ _ h _ hw; subst h; exact hw
    have hq : ∀ n : ℕ, (cyclicComp W0 i₀ n c₀).1 ∈ fiber C (i₀ + (n : ZMod k)) := fun n ↦ by
      induction n with
      | zero =>
        rw [cyclicComp]
        exact hrec_mem _ _ (by
          rw [fiber_transversal_eq_singleton hC i₀]; exact mem_singleton_self _)
      | succ n ih =>
        rw [cyclicComp]
        exact hrec_mem _ _ (hclosed (⟨(), rfl⟩ : i₀ + (n : ZMod k) ⟶ _) _ ih)
    rw [evalPath_eq_cyclicComp_of_returnMap W i₀ hc p hp u]
    exact hrec_mem _ _ (hq (b - i₀).val)

/-- Bridge to Example `\label{Ex:3-cycle_quiver_graph}`: stabilization of `W` in a transversal
$C = \{c_0, c_1, c_2\}$ holds iff $C$ is closed under $W$ and $(W_2 \circ W_1 \circ W_0)^m$
stabilizes to $c_0$ on $V_0$. -/
theorem stabilizesIn_threeCycle_iff {V : ZMod 3 → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] {C : Finset (RepVertex V)} (hC : C ∈ transversals V)
    (W : RepOn V Finset.univ) :
    StabilizesIn C W ↔
      IsClosedUnder C W ∧
        ∃ l₀ : ℕ, ∀ m : ℕ, l₀ < m → ∀ x : V 0,
          ((cyclicRepOnEquiv V W 2 ∘ cyclicRepOnEquiv V W 1 ∘
            cyclicRepOnEquiv V W 0)^[m] x) = transversalElem hC 0 := by
  have hret0 : returnMap (cyclicRepOnEquiv V W) 0 =
      cyclicRepOnEquiv V W 2 ∘ cyclicRepOnEquiv V W 1 ∘ cyclicRepOnEquiv V W 0 :=
    funext (returnMap_threeCycle_zero _)
  rw [stabilizesIn_cyclic_iff hC W 0, hret0]

/-- Walk formulation of Example `\label{Ex:3-cycle_quiver_graph}`: sufficiently long walks in the
representation graph $G(W)$ end in $C$ and $C$ is closed under successors in $G(W)$ iff `W`
stabilizes in `C` (and hence iff $W_2 \circ W_1 \circ W_0$ is eventually constant to $c_0$). -/
theorem stabilizesIn_threeCycle_walk_iff {V : ZMod 3 → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] {C : Finset (RepVertex V)} (hC : C ∈ transversals V)
    (W : RepOn V Finset.univ) :
    ((repGraph W).IsSuccessorClosed C ∧
        ∃ B : ℕ, ∀ (u v : RepVertex V) (q : (repGraph W).Walk u v), B < q.length → v ∈ C) ↔
      IsClosedUnder C W ∧
        ∃ l₀ : ℕ, ∀ m : ℕ, l₀ < m → ∀ x : V 0,
          ((cyclicRepOnEquiv V W 2 ∘ cyclicRepOnEquiv V W 1 ∘
            cyclicRepOnEquiv V W 0)^[m] x) = transversalElem hC 0 := by
  rw [← mem_stabilizingReps_iff_repGraph, mem_stabilizingReps, stabilizesIn_threeCycle_iff hC W]

/-! ### Adjacency Matrix and Target-Variable Recursion -/

theorem cyclicAdjMatrix_apply {k : ℕ} (i j : ZMod k) :
    quiverAdjMatrix (ZMod k) i j = if j = i - 1 then 1 else 0 := by
  rw [quiverAdjMatrix_apply, card_zmodHom]
  have heq : (i = j + 1) ↔ (j = i - 1) :=
    ⟨fun h ↦ eq_sub_iff_add_eq.2 h.symm, fun h ↦ (eq_sub_iff_add_eq.1 h).symm⟩
  simp [heq]

theorem cyclic_quiverInDeg {k : ℕ} [NeZero k] (b : ZMod k) : quiverInDeg (ZMod k) b = 1 := by
  rw [quiverInDeg_def, Fintype.sum_eq_single (b - 1)]
  · rw [card_zmodHom, ite_eq_left_iff.mpr fun h ↦ absurd (sub_add_cancel b 1).symm h]
  · intro a ha
    rw [card_zmodHom, ite_eq_right_iff.mpr fun h ↦ absurd (eq_sub_iff_add_eq.2 h.symm) ha]

/-- Cyclic shift $\mathbf{c}^- = (c_{i-1})_{i \in \mathbb Z/k\mathbb Z}$ of a cardinality
vector $\mathbf{c}$. -/
def shiftVec {k : ℕ} (c : ZMod k → ℕ) : ZMod k → ℕ := fun i ↦ c (i - 1)

theorem shiftVec_def {k : ℕ} (c : ZMod k → ℕ) : shiftVec c = fun i ↦ c (i - 1) := rfl

@[simp]
theorem shiftVec_apply {k : ℕ} (c : ZMod k → ℕ) (i : ZMod k) : shiftVec c i = c (i - 1) := rfl

theorem toNat_mulVec_cyclicAdjMatrix {k : ℕ} [NeZero k] (c : ZMod k → ℕ) (b : ZMod k) :
    ((quiverAdjMatrix (ZMod k) *ᵥ fun a ↦ (c a : ℤ)) b).toNat = shiftVec c b := by
  rw [toNat_mulVec_quiverAdjMatrix, Fintype.sum_eq_single (b - 1)]
  · rw [card_zmodHom, ite_eq_left_iff.mpr fun h ↦ absurd (sub_add_cancel b 1).symm h, one_mul,
      shiftVec_apply]
  · intro a ha
    rw [card_zmodHom, ite_eq_right_iff.mpr fun h ↦ absurd (eq_sub_iff_add_eq.2 h.symm) ha,
      zero_mul]

section TargetRecursion

variable {k : ℕ} [NeZero k] {V : ZMod k → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem toNat_mulVec_cyclicAdjMatrix_sub {T U : Finset (RepVertex V)}
    (hTU : T ⊆ U) (b : ZMod k) :
    ((quiverAdjMatrix (ZMod k) *ᵥ
        fun a ↦ (#(fiber U a) : ℤ) - (#(fiber T a) : ℤ)) b).toNat =
      shiftVec (cardVec U) b - shiftVec (cardVec T) b := by
  have hfun : (fun a : ZMod k ↦ (#(fiber U a) : ℤ) - (#(fiber T a) : ℤ)) =
      fun a ↦ ((#(fiber U a) - #(fiber T a) : ℕ) : ℤ) := by
    ext a; rw [Int.ofNat_sub (Finset.card_le_card (subset_iff_fiber_subset.1 hTU a))]
  rw [hfun, toNat_mulVec_cyclicAdjMatrix]
  simp only [shiftVec_apply, cardVec_apply]

/-- Base case of `\eqref{eq:recursive_formula_cyclic_quiver}`: when $U$ is a transversal,
$P_U(\mathbf x) = \mathbf e_1(U)^{\mathbf 1}$. -/
theorem targetGenFunOn_cyclic_of_mem_transversals {U : Finset (RepVertex V)}
    (hU : U ∈ transversals V) :
    targetGenFunOn V U = vecPow (e1Vec U) (fun _ ↦ 1) := by
  rw [targetGenFunOn_of_mem_transversals (cyclic_quiverNonterminal k) hU, vecPow_one]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [cyclic_quiverInDeg, pow_one, e1Vec_apply, fiber_transversal_eq_singleton hU b, e1_singleton]

/-- Equation `\eqref{eq:recursive_formula_cyclic_quiver}`: target-variable recurrence for
$P_U(\mathbf x)$ over the cyclic quiver when $U$ is not a transversal. -/
theorem targetGenFunOn_cyclic_rec {U : Finset (RepVertex V)} (hU : U ∉ transversals V) :
    targetGenFunOn V U =
      ∑ T ∈ U.ssubsets.filter (fun T ↦ ∀ a : ZMod k, 1 ≤ #(fiber T a)),
        (-1 : VertexPoly (RepVertex V)) ^ (#(U \ T) - 1) * targetGenFunOn V T *
          vecPow (e1Vec T) (fun b ↦ shiftVec (cardVec U) b - shiftVec (cardVec T) b) := by
  rw [targetGenFunOn_rec (cyclic_quiverNonterminal k) hU]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTU : T ⊆ U := (Finset.mem_ssubsets.1 (Finset.mem_filter.1 hT).1).subset
  congr 2; ext b; exact toNat_mulVec_cyclicAdjMatrix_sub hTU b

end TargetRecursion

/-! ### Second Elementary Symmetric Polynomial, Fraction Ring, and Closed Form -/

/-- Integer polynomial second elementary symmetric polynomial
$e_2^{\mathrm{int}}(S) = \sum_{\{u,w\} \subseteq S} x_u x_w \in R_{\overline V}$. -/
noncomputable def e2Int {k : ℕ} {V : ZMod k → Type*} {a : ZMod k} (S : Finset (V a)) :
    VertexPoly (RepVertex V) :=
  ∑ t ∈ S.powersetCard 2, ∏ u ∈ t, MvPolynomial.X (⟨a, u⟩ : RepVertex V)

theorem e2Int_def {k : ℕ} {V : ZMod k → Type*} {a : ZMod k} (S : Finset (V a)) :
    e2Int S = ∑ t ∈ S.powersetCard 2, ∏ u ∈ t, MvPolynomial.X (⟨a, u⟩ : RepVertex V) := rfl

theorem e2Int_eq_zero_of_card_le_one {k : ℕ} {V : ZMod k → Type*} {a : ZMod k}
    {S : Finset (V a)} (hS : #S ≤ 1) : e2Int S = 0 := by
  rw [e2Int_def, Finset.powersetCard_eq_empty.2 (by omega), Finset.sum_empty]

@[simp]
theorem e2Int_empty {k : ℕ} {V : ZMod k → Type*} {a : ZMod k} :
    e2Int (∅ : Finset (V a)) = 0 := e2Int_eq_zero_of_card_le_one (by simp)

@[simp]
theorem e2Int_singleton {k : ℕ} {V : ZMod k → Type*} {a : ZMod k} (u : V a) :
    e2Int ({u} : Finset (V a)) = 0 := e2Int_eq_zero_of_card_le_one (by simp)

theorem two_mul_e2Int {k : ℕ} {V : ZMod k → Type*} {a : ZMod k} [DecidableEq (V a)]
    (S : Finset (V a)) :
    2 * e2Int S =
      ∑ u ∈ S, ∑ w ∈ S.erase u,
        MvPolynomial.X (⟨a, u⟩ : RepVertex V) * MvPolynomial.X (⟨a, w⟩ : RepVertex V) := by
  let f : V a → VertexPoly (RepVertex V) := fun u ↦ MvPolynomial.X ⟨a, u⟩
  induction S using Finset.induction_on with
  | empty => rw [e2Int_empty, mul_zero, Finset.sum_empty]
  | @insert x S hx ih =>
    rw [e2Int_def, Finset.powersetCard_succ_insert hx, Finset.sum_union, _root_.mul_add,
      ← e2Int_def, ih]
    · have himg : (∑ t ∈ (S.powersetCard 1).image (insert x), ∏ u ∈ t, f u) =
          ∑ u ∈ S, f x * f u := by
        rw [Finset.sum_image, Finset.powersetCard_one, Finset.sum_map]
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hxu : x ∉ ({u} : Finset (V a)) := by
            simp only [Finset.mem_singleton]; rintro rfl; exact hx hu
          simp [Finset.prod_insert hxu]
        · intro t₁ ht₁ t₂ ht₂ heq
          have hx₁ : x ∉ t₁ := fun h ↦ hx ((Finset.mem_powersetCard.1 ht₁).1 h)
          have hx₂ : x ∉ t₂ := fun h ↦ hx ((Finset.mem_powersetCard.1 ht₂).1 h)
          simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using congrArg (·.erase x) heq
      have hrest : (∑ u ∈ S, ∑ w ∈ (insert x S).erase u, f u * f w) =
          (∑ u ∈ S, f u * f x) + ∑ u ∈ S, ∑ w ∈ S.erase u, f u * f w := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u hu ↦ by
          rw [Finset.erase_insert_of_ne (fun h : x = u ↦ hx (h ▸ hu)),
            Finset.sum_insert (fun h ↦ hx (Finset.erase_subset _ _ h))]
      rw [show (∑ t ∈ (S.powersetCard 1).image (insert x),
          ∏ u ∈ t, MvPolynomial.X (⟨a, u⟩ : RepVertex V)) =
          ∑ t ∈ (S.powersetCard 1).image (insert x), ∏ u ∈ t, f u from rfl,
        himg, Finset.sum_insert hx, Finset.erase_insert hx, hrest,
        Finset.sum_congr rfl fun u _ ↦ mul_comm (f u) (f x)]
      change (∑ u ∈ S, ∑ w ∈ S.erase u, f u * f w) + 2 * ∑ u ∈ S, f x * f u = _
      ring
    · rw [Finset.disjoint_left]; intro t ht1 ht2
      obtain ⟨t', _, rfl⟩ := Finset.mem_image.1 ht2
      exact hx ((Finset.mem_powersetCard.1 ht1).1 (Finset.mem_insert_self x t'))

/-- Second elementary symmetric polynomial $e_2(S) \in \mathrm{Frac}(R_{\overline V})$. -/
noncomputable def e2 {k : ℕ} {V : ZMod k → Type*} {a : ZMod k} (S : Finset (V a)) :
    FractionRing (VertexPoly (RepVertex V)) :=
  algebraMap (VertexPoly (RepVertex V)) (FractionRing (VertexPoly (RepVertex V))) (e2Int S)

theorem e2_def {k : ℕ} {V : ZMod k → Type*} {a : ZMod k} (S : Finset (V a)) :
    e2 S = algebraMap (VertexPoly (RepVertex V))
      (FractionRing (VertexPoly (RepVertex V))) (e2Int S) := rfl

private lemma two_ne_zero_fractionRing {k : ℕ} {V : ZMod k → Type*} :
    (2 : FractionRing (VertexPoly (RepVertex V))) ≠ 0 := by
  intro h
  have h0 : (2 : VertexPoly (RepVertex V)) = 0 :=
    IsFractionRing.injective (VertexPoly (RepVertex V))
      (FractionRing (VertexPoly (RepVertex V))) (by rw [map_ofNat, map_zero]; exact h)
  have hev := congrArg (MvPolynomial.eval (fun _ : RepVertex V ↦ (1 : ℤ))) h0
  simp at hev

theorem e2_eq_half_sum {k : ℕ} {V : ZMod k → Type*} {a : ZMod k} [DecidableEq (V a)]
    (S : Finset (V a)) :
    e2 S = (1 / 2 : FractionRing (VertexPoly (RepVertex V))) *
      ∑ u ∈ S, ∑ w ∈ S.erase u,
        algebraMap (VertexPoly (RepVertex V)) (FractionRing (VertexPoly (RepVertex V)))
          (MvPolynomial.X (⟨a, u⟩ : RepVertex V)) *
        algebraMap (VertexPoly (RepVertex V)) (FractionRing (VertexPoly (RepVertex V)))
          (MvPolynomial.X (⟨a, w⟩ : RepVertex V)) := by
  let φ := algebraMap (VertexPoly (RepVertex V)) (FractionRing (VertexPoly (RepVertex V)))
  have hmul : (2 : FractionRing (VertexPoly (RepVertex V))) * e2 S =
      ∑ u ∈ S, ∑ w ∈ S.erase u, φ (MvPolynomial.X ⟨a, u⟩) * φ (MvPolynomial.X ⟨a, w⟩) := by
    rw [e2_def, ← map_ofNat φ 2, ← map_mul, two_mul_e2Int]; simp [φ, map_sum, map_mul]
  have h2 : (2 : FractionRing (VertexPoly (RepVertex V))) ≠ 0 := two_ne_zero_fractionRing
  calc e2 S = (1 / 2) * (2 * e2 S) := by field_simp
    _ = _ := by rw [hmul]

/-- Integer-exponent vector power
$\mathbf q^{\mathbf c} = \prod_{a \in \mathbb Z/k\mathbb Z} q_a^{c_a} \in
\mathrm{Frac}(R_{\overline V})$. -/
noncomputable def vecZPow {k : ℕ} [NeZero k] {V : ZMod k → Type*}
    (q : ZMod k → VertexPoly (RepVertex V)) (c : ZMod k → ℤ) :
    FractionRing (VertexPoly (RepVertex V)) :=
  ∏ a : ZMod k,
    (algebraMap (VertexPoly (RepVertex V)) (FractionRing (VertexPoly (RepVertex V))) (q a)) ^
      (c a)

theorem vecZPow_def {k : ℕ} [NeZero k] {V : ZMod k → Type*}
    (q : ZMod k → VertexPoly (RepVertex V)) (c : ZMod k → ℤ) :
    vecZPow q c = ∏ a : ZMod k,
      (algebraMap (VertexPoly (RepVertex V)) (FractionRing (VertexPoly (RepVertex V))) (q a)) ^
        (c a) := rfl

theorem vecZPow_natCast {k : ℕ} [NeZero k] {V : ZMod k → Type*}
    (q : ZMod k → VertexPoly (RepVertex V)) (c : ZMod k → ℕ) :
    vecZPow q (fun a ↦ (c a : ℤ)) =
      algebraMap (VertexPoly (RepVertex V)) (FractionRing (VertexPoly (RepVertex V)))
        (vecPow q c) := by
  simp [vecZPow, vecPow_def, map_prod]

theorem e1_ne_zero {k : ℕ} {V : ZMod k → Type*} {a : ZMod k} {S : Finset (V a)}
    (hS : S.Nonempty) : e1 S ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun _ : RepVertex V ↦ (1 : ℤ))) h0
  rw [eval_one_e1, map_zero] at hev
  have hpos : 0 < #S := Finset.card_pos.2 hS; omega

theorem algebraMap_e1_ne_zero {k : ℕ} {V : ZMod k → Type*} {a : ZMod k} {S : Finset (V a)}
    (hS : S.Nonempty) :
    algebraMap (VertexPoly (RepVertex V)) (FractionRing (VertexPoly (RepVertex V))) (e1 S) ≠ 0 :=
  fun h ↦ e1_ne_zero hS (IsFractionRing.injective (VertexPoly (RepVertex V))
    (FractionRing (VertexPoly (RepVertex V))) (h.trans (map_zero _).symm))

private lemma sum_powerset_neg_one_pow {α R : Type*} [DecidableEq α] [Ring R] (A : Finset α) :
    (∑ T ∈ A.powerset, (-1 : R) ^ #T) = if A = ∅ then 1 else 0 := by
  have h := congrArg (Int.castRingHom R) (Finset.sum_powerset_neg_one_pow_card (x := A))
  simp only [map_sum, map_pow, map_neg, map_one] at h
  split_ifs at h with hA <;> simp [h, hA]

private lemma sum_powerset_filter_neg_one_pow {α R : Type*} [DecidableEq α] [Ring R]
    {U K : Finset α} (hKU : K ⊆ U) :
    (∑ S ∈ U.powerset.filter (K ⊆ ·), (-1 : R) ^ (#U - #S)) = if K = U then 1 else 0 := by
  have hbij : (∑ S ∈ U.powerset.filter (K ⊆ ·), (-1 : R) ^ (#U - #S)) =
      ∑ T ∈ (U \ K).powerset, (-1 : R) ^ #T := by
    refine Finset.sum_bij (fun S _ ↦ U \ S)
      (fun S hS ↦ mem_powerset.2 (sdiff_subset_sdiff Subset.rfl (mem_filter.1 hS).2))
      (fun S₁ h₁ S₂ h₂ heq ↦ by
        rw [← Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 h₁).1), heq,
          Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 h₂).1)])
      (fun T hT ↦ let hTU := mem_powerset.1 hT
        ⟨U \ T, mem_filter.2 ⟨mem_powerset.2 sdiff_subset, fun x hx ↦
          mem_sdiff.2 ⟨hKU hx, fun hxT ↦ (mem_sdiff.1 (hTU hxT)).2 hx⟩⟩,
          Finset.sdiff_sdiff_eq_self (hTU.trans sdiff_subset)⟩)
      fun S hS ↦ by rw [card_sdiff_of_subset (mem_powerset.1 (mem_filter.1 hS).1)]
  have hiff : U \ K = ∅ ↔ K = U :=
    ⟨fun h ↦ Subset.antisymm hKU (sdiff_eq_empty_iff_subset.1 h),
      fun h ↦ sdiff_eq_empty_iff_subset.2 h.symm.subset⟩
  rw [hbij, sum_powerset_neg_one_pow]; simp only [hiff]

private lemma e1_sq_eq_sum_sq_add_two_mul_e2Int {k : ℕ} {V : ZMod k → Type*} {a : ZMod k}
    (S : Finset (V a)) :
    e1 S ^ 2 = (∑ u ∈ S, MvPolynomial.X (⟨a, u⟩ : RepVertex V) ^ 2) + 2 * e2Int S := by
  classical
  rw [sq, e1_def, Finset.sum_mul, two_mul_e2Int, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hu, sq]

private def powersetFiberEquiv {k : ℕ} [NeZero k] {V : ZMod k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (U : Finset (RepVertex V)) :
    ↥U.powerset ≃ ∀ i : ZMod k, ↥(fiber U i).powerset where
  toFun T i := ⟨fiber T.1 i, mem_powerset.2 (subset_iff_fiber_subset.1 (mem_powerset.1 T.2) i)⟩
  invFun S :=
    ⟨(Finset.univ : Finset (ZMod k)).biUnion fun i ↦
        (S i).1.map ⟨fun u ↦ ⟨i, u⟩, fun _ _ h ↦ by cases h; rfl⟩,
      mem_powerset.2 (biUnion_subset.2 fun i _ x hv ↦ by
        rcases x with ⟨j, v⟩; rcases mem_map.1 hv with ⟨w, hw, h⟩; cases h
        exact mem_fiber.1 (mem_powerset.1 (S i).2 hw))⟩
  left_inv T := Subtype.ext (fiber_ext fun i ↦ by
    ext v; simp only [mem_fiber, mem_biUnion, mem_univ, mem_map, true_and]
    exact ⟨fun ⟨_, _, hw, h⟩ ↦ by cases h; exact hw, fun hv ↦ ⟨i, v, hv, rfl⟩⟩)
  right_inv S := funext fun i ↦ Subtype.ext (by
    ext v; simp only [mem_fiber, mem_biUnion, mem_univ, mem_map, true_and]
    exact ⟨fun ⟨_, _, hw, h⟩ ↦ by cases h; exact hw, fun hv ↦ ⟨i, v, hv, rfl⟩⟩)

private lemma sum_prod_powerset_fiber {k : ℕ} [NeZero k] {V : ZMod k → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (U : Finset (RepVertex V))
    (f : ∀ i : ZMod k, Finset (V i) → VertexPoly (RepVertex V)) :
    (∑ T ∈ U.powerset, ∏ i : ZMod k, f i (fiber T i)) =
      ∏ i : ZMod k, ∑ S ∈ (fiber U i).powerset, f i S := by
  rw [← Finset.sum_coe_sort U.powerset,
    Fintype.sum_equiv (powersetFiberEquiv U)
      (fun T ↦ ∏ i : ZMod k, f i (fiber T.1 i))
      (fun S ↦ ∏ i : ZMod k, f i (S i).1) (fun _ ↦ by dsimp [powersetFiberEquiv]),
    ← Fintype.prod_sum (fun i (s : ↥(fiber U i).powerset) ↦ f i s.1)]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.sum_coe_sort ((fiber U i).powerset) (fun S ↦ f i S)

private noncomputable def cyclicA {k : ℕ} {V : ZMod k → Type*}
    (U : Finset (RepVertex V)) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (i : ZMod k) (S : Finset (V i)) : VertexPoly (RepVertex V) :=
  (-1 : VertexPoly (RepVertex V)) ^ (#(fiber U i) - #S) * e1 S ^ #(fiber U (i - 1))

private noncomputable def cyclicB {k : ℕ} {V : ZMod k → Type*}
    (U : Finset (RepVertex V)) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (i : ZMod k) (S : Finset (V i)) : VertexPoly (RepVertex V) :=
  (-1 : VertexPoly (RepVertex V)) ^ (#(fiber U i) - #S) *
    e1 S ^ (#(fiber U (i - 1)) - 2) * (2 * e2Int S)

private lemma e1_pow_expand {k : ℕ} {V : ZMod k → Type*} {i : ZMod k} [DecidableEq (V i)]
    {Uᵢ S : Finset (V i)} (hSU : S ⊆ Uᵢ) (m : ℕ) :
    e1 S ^ m =
      ∑ φ : Fin m → ↥Uᵢ,
        if Finset.univ.image (fun j ↦ (φ j).1) ⊆ S then
          ∏ j : Fin m, MvPolynomial.X (⟨i, (φ j).1⟩ : RepVertex V)
        else 0 := by
  have he1 : e1 S =
      ∑ u : ↥Uᵢ, if u.1 ∈ S then MvPolynomial.X (⟨i, u.1⟩ : RepVertex V) else 0 := by
    have hs : e1 S = ∑ u ∈ Uᵢ, if u ∈ S then MvPolynomial.X (⟨i, u⟩ : RepVertex V) else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSU, ← e1_def]
    rw [hs, ← Finset.sum_coe_sort Uᵢ]
  rw [he1, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  by_cases him : Finset.univ.image (fun j ↦ (φ j).1) ⊆ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd him h]
    exact Finset.prod_congr rfl fun j _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (him (mem_image_of_mem _ (mem_univ j))) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h him]
    rw [Finset.subset_iff] at him; push Not at him
    rcases him with ⟨u, hu, huS⟩; rcases mem_image.1 hu with ⟨j, _, rfl⟩
    exact Finset.prod_eq_zero (mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h huS)

private lemma sum_powerset_e1_pow {k : ℕ} {V : ZMod k → Type*} {i : ZMod k} [DecidableEq (V i)]
    (Uᵢ : Finset (V i)) (m : ℕ) :
    (∑ S ∈ Uᵢ.powerset, (-1 : VertexPoly (RepVertex V)) ^ (#Uᵢ - #S) * e1 S ^ m) =
      ∑ φ : Fin m → ↥Uᵢ,
        if Finset.univ.image (fun j ↦ (φ j).1) = Uᵢ then
          ∏ j : Fin m, MvPolynomial.X (⟨i, (φ j).1⟩ : RepVertex V) else 0 := by
  calc _ = ∑ S ∈ Uᵢ.powerset, ∑ φ : Fin m → ↥Uᵢ,
          if Finset.univ.image (fun j ↦ (φ j).1) ⊆ S then
            (-1 : VertexPoly (RepVertex V)) ^ (#Uᵢ - #S) *
              ∏ j : Fin m, MvPolynomial.X (⟨i, (φ j).1⟩ : RepVertex V) else 0 :=
        Finset.sum_congr rfl fun S hS ↦ by
          rw [e1_pow_expand (mem_powerset.1 hS) m, Finset.mul_sum]
          exact Finset.sum_congr rfl fun φ _ ↦ by split_ifs <;> simp
    _ = ∑ φ : Fin m → ↥Uᵢ,
          (∑ S ∈ Uᵢ.powerset.filter (Finset.univ.image (fun j ↦ (φ j).1) ⊆ ·),
            (-1 : VertexPoly (RepVertex V)) ^ (#Uᵢ - #S)) *
            ∏ j : Fin m, MvPolynomial.X (⟨i, (φ j).1⟩ : RepVertex V) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun φ _ ↦ by rw [← Finset.sum_filter, Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun φ _ ↦ by
        rw [sum_powerset_filter_neg_one_pow (image_subset_iff.2 fun j _ ↦ (φ j).2)]
        split_ifs <;> simp

private lemma sum_powerset_e1_pow_eq_zero {k : ℕ} {V : ZMod k → Type*} {i : ZMod k}
    (Uᵢ : Finset (V i)) {m : ℕ} (hm : m < #Uᵢ) :
    (∑ S ∈ Uᵢ.powerset, (-1 : VertexPoly (RepVertex V)) ^ (#Uᵢ - #S) * e1 S ^ m) = 0 := by
  classical
  rw [sum_powerset_e1_pow]
  refine Finset.sum_eq_zero fun φ _ ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
  have hle := card_image_le (s := (Finset.univ : Finset (Fin m))) (f := fun j ↦ (φ j).1)
  rw [heq, card_univ, Fintype.card_fin] at hle; omega

private lemma sum_powerset_e1_pow_sum_sq_eq_zero {k : ℕ} {V : ZMod k → Type*} {i : ZMod k}
    (Uᵢ : Finset (V i)) {m : ℕ} (hm : m + 2 ≤ #Uᵢ) :
    (∑ S ∈ Uᵢ.powerset, (-1 : VertexPoly (RepVertex V)) ^ (#Uᵢ - #S) * e1 S ^ m *
      ∑ u ∈ S, MvPolynomial.X (⟨i, u⟩ : RepVertex V) ^ 2) = 0 := by
  classical
  let x : V i → VertexPoly (RepVertex V) := fun u ↦ MvPolynomial.X ⟨i, u⟩
  have hswap : (∑ S ∈ Uᵢ.powerset, (-1 : VertexPoly (RepVertex V)) ^ (#Uᵢ - #S) * e1 S ^ m *
        ∑ u ∈ S, x u ^ 2) =
      ∑ u ∈ Uᵢ, x u ^ 2 * ∑ S ∈ Uᵢ.powerset,
        if u ∈ S then (-1 : VertexPoly (RepVertex V)) ^ (#Uᵢ - #S) * e1 S ^ m else 0 := by
    calc _ = ∑ S ∈ Uᵢ.powerset, ∑ u ∈ Uᵢ,
            if u ∈ S then (-1 : VertexPoly (RepVertex V)) ^ (#Uᵢ - #S) * e1 S ^ m * x u ^ 2
            else 0 := Finset.sum_congr rfl fun S hS ↦ by
          have hs : (∑ u ∈ S, x u ^ 2) = ∑ u ∈ Uᵢ, if u ∈ S then x u ^ 2 else 0 := by
            rw [Finset.sum_ite_mem, inter_eq_right.mpr (mem_powerset.1 hS)]
          rw [hs, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp [mul_comm]
  rw [hswap]
  refine Finset.sum_eq_zero fun u hu ↦ mul_eq_zero_of_right _ ?_
  let U' := Uᵢ.erase u
  have hu' : u ∉ U' := notMem_erase u Uᵢ
  have hU' : insert u U' = Uᵢ := insert_erase hu
  have hcard : #(insert u U') = #U' + 1 := card_insert_of_notMem hu'
  have hU'_lt : m < #U' := by rw [← hU', hcard] at hm; omega
  rw [← hU', powerset_insert, Finset.sum_union]
  · have h1 : (∑ S ∈ U'.powerset, if u ∈ S then
        (-1 : VertexPoly (RepVertex V)) ^ (#(insert u U') - #S) * e1 S ^ m else 0) = 0 :=
      Finset.sum_eq_zero fun S hS ↦ ite_eq_right_iff.mpr fun h ↦ absurd (mem_powerset.1 hS h) hu'
    have hinj : Set.InjOn (insert u) (U'.powerset : Set (Finset (V i))) :=
      fun T₁ h₁ T₂ h₂ he ↦ by
        have hu1 : u ∉ T₁ := fun h ↦ hu' (mem_powerset.1 h₁ h)
        have hu2 : u ∉ T₂ := fun h ↦ hu' (mem_powerset.1 h₂ h)
        simpa [erase_insert hu1, erase_insert hu2] using congrArg (·.erase u) he
    rw [h1, zero_add, Finset.sum_image hinj]
    have hbin : (∑ T ∈ U'.powerset, if u ∈ insert u T then
          (-1 : VertexPoly (RepVertex V)) ^ (#(insert u U') - #(insert u T)) *
            e1 (insert u T) ^ m else 0) =
        ∑ r ∈ Finset.range (m + 1), (x u ^ (m - r) * (m.choose r : _)) *
          ∑ T ∈ U'.powerset, (-1 : VertexPoly (RepVertex V)) ^ (#U' - #T) * e1 T ^ r := by
      calc _ = ∑ T ∈ U'.powerset, ∑ r ∈ Finset.range (m + 1),
              (-1 : VertexPoly (RepVertex V)) ^ (#U' - #T) *
                (x u ^ (m - r) * (m.choose r : _) * e1 T ^ r) := by
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            have huT : u ∉ T := fun h ↦ hu' (mem_powerset.1 hT h)
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_insert_self u T) h,
              card_insert_of_notMem huT, hcard, Nat.add_sub_add_right,
              show e1 (insert u T) = e1 T + x u by simp [x, e1_def, Finset.sum_insert huT,
                add_comm],
              add_pow, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun T _ ↦ by ring
    rw [hbin]
    exact Finset.sum_eq_zero fun r hr ↦ by
      rw [sum_powerset_e1_pow_eq_zero U' (by rw [mem_range] at hr; omega), mul_zero]
  · rw [Finset.disjoint_left]; intro S hS1 hS2
    obtain ⟨T, _, rfl⟩ := mem_image.1 hS2
    exact hu' (mem_powerset.1 hS1 (mem_insert_self u T))

section PolyProof

variable {k : ℕ} {V : ZMod k → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private lemma sum_cyclicA_eq_zero_of_lt (U : Finset (RepVertex V)) (i : ZMod k)
    (hlt : #(fiber U (i - 1)) < #(fiber U i)) :
    (∑ S ∈ (fiber U i).powerset, cyclicA U i S) = 0 :=
  sum_powerset_e1_pow_eq_zero (fiber U i) hlt

private lemma sum_cyclicA_eq_of_eq (U : Finset (RepVertex V)) (i : ZMod k)
    (heq : #(fiber U (i - 1)) = #(fiber U i)) :
    (∑ S ∈ (fiber U i).powerset, cyclicA U i S) =
      ((#(fiber U i))! : VertexPoly (RepVertex V)) *
        ∏ v ∈ fiber U i, MvPolynomial.X (⟨i, v⟩ : RepVertex V) := by
  let Uᵢ := fiber U i
  simp only [cyclicA, sum_powerset_e1_pow, heq]
  have him_iff : ∀ φ : Fin #Uᵢ → ↥Uᵢ,
      (Finset.univ.image (fun j ↦ (φ j).1) = Uᵢ) ↔ Function.Bijective φ := fun φ ↦ by
    rw [Fintype.bijective_iff_surjective_and_card,
      and_iff_left (by simp only [Fintype.card_fin, Fintype.card_coe])]
    refine ⟨fun him ⟨u, hu⟩ ↦ ?_, fun hsurj ↦ by
      ext u; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (φ j).2,
        fun hu ↦ let ⟨j, hj⟩ := hsurj ⟨u, hu⟩; ⟨j, congrArg Subtype.val hj⟩⟩⟩
    obtain ⟨j, _, hj⟩ := mem_image.1 (him.symm ▸ hu); exact ⟨j, Subtype.ext hj⟩
  let e0 : Fin #Uᵢ ≃ ↥Uᵢ := (Fintype.equivFinOfCardEq (Fintype.card_coe Uᵢ)).symm
  have hperm : (∑ φ ∈ (Finset.univ : Finset (Fin #Uᵢ → ↥Uᵢ)).filter
        (fun φ ↦ Finset.univ.image (fun j ↦ (φ j).1) = Uᵢ),
      (∏ j : Fin #Uᵢ, MvPolynomial.X (⟨i, (φ j).1⟩ : RepVertex V) : VertexPoly (RepVertex V))) =
      ∑ _τ : Equiv.Perm (Fin #Uᵢ), ∏ v ∈ Uᵢ, MvPolynomial.X (⟨i, v⟩ : RepVertex V) := by
    symm
    refine Finset.sum_bij (fun (τ : Equiv.Perm (Fin #Uᵢ)) _ ↦ fun j ↦ e0 (τ j))
      (fun τ _ ↦ mem_filter.2 ⟨mem_univ _, (him_iff _).2 (e0.bijective.comp τ.bijective)⟩)
      (fun _ _ _ _ h ↦ Equiv.ext fun j ↦ e0.injective (congrFun h j))
      (fun φ hφ ↦ let σ := Equiv.ofBijective φ ((him_iff φ).1 (mem_filter.1 hφ).2)
        ⟨σ.trans e0.symm, mem_univ _, funext fun j ↦ e0.apply_symm_apply (φ j)⟩)
      (fun τ _ ↦ by
        rw [← Finset.prod_coe_sort Uᵢ]
        exact (Fintype.prod_bijective (fun j ↦ e0 (τ j)) (e0.bijective.comp τ.bijective)
          _ _ fun _ ↦ rfl).symm)
  rw [← Finset.sum_filter, hperm, Finset.sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

private lemma sum_cyclicB_eq_sum_cyclicA_of_le (U : Finset (RepVertex V)) (i : ZMod k)
    (hm2 : 2 ≤ #(fiber U (i - 1))) (hle : #(fiber U (i - 1)) ≤ #(fiber U i)) :
    (∑ S ∈ (fiber U i).powerset, cyclicB U i S) =
      ∑ S ∈ (fiber U i).powerset, cyclicA U i S := by
  let m := #(fiber U (i - 1)) - 2
  have hm : m + 2 = #(fiber U (i - 1)) := Nat.sub_add_cancel hm2
  have hsub : ∀ S : Finset (V i), cyclicB U i S = cyclicA U i S -
      (-1 : VertexPoly (RepVertex V)) ^ (#(fiber U i) - #S) * e1 S ^ m *
        ∑ u ∈ S, MvPolynomial.X (⟨i, u⟩ : RepVertex V) ^ 2 := fun S ↦ by
    have he2 : 2 * e2Int S =
        e1 S ^ 2 - ∑ u ∈ S, MvPolynomial.X (⟨i, u⟩ : RepVertex V) ^ 2 :=
      eq_sub_of_add_eq' (e1_sq_eq_sum_sq_add_two_mul_e2Int S).symm
    rw [cyclicB, cyclicA, ← hm, Nat.add_sub_cancel, pow_add, he2]; ring
  simp_rw [hsub, Finset.sum_sub_distrib,
    sum_powerset_e1_pow_sum_sq_eq_zero (fiber U i) (hm ▸ hle), sub_zero]

variable [NeZero k]

private lemma prod_sum_cyclicA_eq_prod_sum_cyclicB {U : Finset (RepVertex V)}
    (hU : ∀ i : ZMod k, 2 ≤ #(fiber U i)) :
    (∏ i : ZMod k, ∑ S ∈ (fiber U i).powerset, cyclicA U i S) =
      ∏ i : ZMod k, ∑ S ∈ (fiber U i).powerset, cyclicB U i S := by
  by_cases hlt : ∃ j : ZMod k, #(fiber U (j - 1)) < #(fiber U j)
  · obtain ⟨j, hj⟩ := hlt
    rw [Finset.prod_eq_zero (mem_univ j) (sum_cyclicA_eq_zero_of_lt U j hj),
      Finset.prod_eq_zero (mem_univ j)
        ((sum_cyclicB_eq_sum_cyclicA_of_le U j (hU (j - 1)) hj.le).trans
          (sum_cyclicA_eq_zero_of_lt U j hj))]
  · push Not at hlt
    have hstep : ∀ (a : ZMod k) (m : ℕ), #(fiber U (a + (m : ZMod k))) ≤ #(fiber U a) :=
      fun a m ↦ by
        induction m with
        | zero => rw [Nat.cast_zero, add_zero]
        | succ m ih =>
          have := hlt (a + ((m + 1 : ℕ) : ZMod k))
          rw [show a + ((m + 1 : ℕ) : ZMod k) - 1 = a + (m : ZMod k) by push_cast; ring] at this
          exact this.trans ih
    have heq : ∀ i : ZMod k, #(fiber U (i - 1)) = #(fiber U i) := fun i ↦ by
      refine le_antisymm ?_ (hlt i)
      have h2 := hstep i (((i - 1) - i).val); rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h2
    exact Finset.prod_congr rfl fun i _ ↦
      (sum_cyclicB_eq_sum_cyclicA_of_le U i (hU (i - 1)) (heq i).le).symm

private lemma targetGenFunOn_of_univ_eq {U : Finset (RepVertex V)}
    (h1 : ∃ i : ZMod k, #(fiber U i) = 1) :
    targetGenFunOn V U = vecPow (e1Vec U) (shiftVec (cardVec U)) := by
  have hsum : edgeGenFunOn V U = setWeight (repGraphs U) := by
    rw [edgeGenFunOn_def, eventuallyConstantRepsOn_cyclic_eq_univ h1, setWeight_def,
      ← Finset.sum_coe_sort (repGraphs U), ← Fintype.sum_equiv (repOnEquivRepGraphs U)
        (fun W ↦ graphWeight (repGraph W)) (fun H ↦ graphWeight H.1) (fun _ ↦ rfl)]
  rw [targetGenFunOn_def, hsum, targetSpec_setWeight_repGraphs]
  congr 1; ext b; exact toNat_mulVec_cyclicAdjMatrix (cardVec U) b

/-- Polynomial closed form for $P_U(\mathbf x)$ over the cyclic quiver on `ZMod k` (both when
some fiber has cardinality `1` and when all fibers have cardinality `≥ 2`). -/
theorem targetGenFunOn_cyclic_eq_poly :
    ∀ U : Finset (RepVertex V), (∀ i : ZMod k, 1 ≤ #(fiber U i)) →
      ((∃ i : ZMod k, #(fiber U i) = 1) →
        targetGenFunOn V U = vecPow (e1Vec U) (shiftVec (cardVec U)) ∧
          ∏ i : ZMod k, e2Int (fiber U i) = 0) ∧
      ((∀ i : ZMod k, 2 ≤ #(fiber U i)) →
        targetGenFunOn V U =
          vecPow (e1Vec U) (shiftVec (cardVec U)) -
            (2 : VertexPoly (RepVertex V)) ^ k *
              vecPow (e1Vec U) (fun i ↦ shiftVec (cardVec U) i - 2) *
              ∏ i : ZMod k, e2Int (fiber U i)) := by
  intro U
  induction hcard : #U using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    intro hU
    refine ⟨fun h1 ↦ ⟨targetGenFunOn_of_univ_eq h1, ?_⟩, fun hU2 ↦ ?_⟩
    · obtain ⟨i, hi⟩ := h1
      exact Finset.prod_eq_zero (mem_univ i) (e2Int_eq_zero_of_card_le_one (by omega))
    let F : Finset (RepVertex V) → VertexPoly (RepVertex V) := fun T ↦
      vecPow (e1Vec T) (shiftVec (cardVec U)) -
        (2 : VertexPoly (RepVertex V)) ^ k *
          vecPow (e1Vec T) (fun i ↦ shiftVec (cardVec U) i - 2) *
          ∏ i : ZMod k, e2Int (fiber T i)
    have hU_not_trans : U ∉ transversals V := fun htr ↦ by
      have := mem_transversals.1 htr 0; have := hU2 0; omega
    have hstep : ∀ T ∈ U.ssubsets.filter (fun T ↦ ∀ a : ZMod k, 1 ≤ #(fiber T a)),
        (-1 : VertexPoly (RepVertex V)) ^ (#(U \ T) - 1) * targetGenFunOn V T *
          vecPow (e1Vec T) (fun b ↦ shiftVec (cardVec U) b - shiftVec (cardVec T) b) =
        (-1 : VertexPoly (RepVertex V)) ^ (#(U \ T) - 1) * F T := fun T hT ↦ by
      have hTU_ss := mem_ssubsets.1 (mem_filter.1 hT).1
      have hT1 := (mem_filter.1 hT).2
      have hIH := ih #T (hcard ▸ card_lt_card hTU_ss) T rfl hT1
      have hle_vec : shiftVec (cardVec T) ≤ shiftVec (cardVec U) := fun i ↦
        card_le_card (subset_iff_fiber_subset.1 hTU_ss.subset (i - 1))
      have hadd1 : shiftVec (cardVec T) + (fun b ↦ shiftVec (cardVec U) b -
          shiftVec (cardVec T) b) = shiftVec (cardVec U) :=
        funext fun b ↦ Nat.add_sub_cancel' (hle_vec b)
      by_cases hT2 : ∀ i : ZMod k, 2 ≤ #(fiber T i)
      · have hadd2 : (fun i ↦ shiftVec (cardVec T) i - 2) +
            (fun b ↦ shiftVec (cardVec U) b - shiftVec (cardVec T) b) =
            fun i ↦ shiftVec (cardVec U) i - 2 := funext fun b ↦ by
          have h1 := hT2 (b - 1); have h2 := hle_vec b
          simp only [Pi.add_apply, shiftVec_apply, cardVec_apply] at h2 ⊢; omega
        rw [hIH.2 hT2, mul_assoc _ (vecPow (e1Vec T) _ - _), sub_mul,
          mul_right_comm _ _ (vecPow _ _), mul_assoc ((2 : _) ^ k),
          ← vecPow_add, ← vecPow_add, hadd1, hadd2]
      · push Not at hT2; obtain ⟨i₀, hi₀⟩ := hT2
        have hT_one := hIH.1 ⟨i₀, by have := hT1 i₀; omega⟩
        rw [hT_one.1, mul_assoc _ (vecPow (e1Vec T) _), ← vecPow_add, hadd1]
        simp [F, hT_one.2]
    have hzero : ∀ T ∈ U.ssubsets, ¬ (∀ a : ZMod k, 1 ≤ #(fiber T a)) → F T = 0 :=
      fun T _ hnot ↦ by
        push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
        have ha₀0 : fiber T a₀ = ∅ := card_eq_zero.1 (by omega)
        have hpow_0 : vecPow (e1Vec T) (shiftVec (cardVec U)) = 0 := by
          rw [vecPow_def]; refine Finset.prod_eq_zero (mem_univ a₀) ?_
          have hne0 : shiftVec (cardVec U) a₀ ≠ 0 := by
            have := hU2 (a₀ - 1); simp only [shiftVec_apply, cardVec_apply]; omega
          rw [e1Vec_apply, ha₀0, e1_empty, zero_pow hne0]
        have he2_0 : (∏ i : ZMod k, e2Int (fiber T i)) = 0 :=
          Finset.prod_eq_zero (mem_univ a₀) (by rw [ha₀0, e2Int_empty])
        dsimp [F]; rw [hpow_0, he2_0]; ring
    have hpass : (∑ T ∈ U.ssubsets.filter (fun T ↦ ∀ a : ZMod k, 1 ≤ #(fiber T a)),
          (-1 : VertexPoly (RepVertex V)) ^ (#(U \ T) - 1) * F T) =
        ∑ T ∈ U.ssubsets, (-1 : VertexPoly (RepVertex V)) ^ (#(U \ T) - 1) * F T := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      split_ifs with h <;> [rfl; rw [hzero T hT h, mul_zero]]
    have hsub_eq : targetGenFunOn V U - F U =
        - ∑ T ∈ U.powerset, (-1 : VertexPoly (RepVertex V)) ^ #(U \ T) * F T := by
      have hss_sum : (∑ T ∈ U.ssubsets, (-1 : VertexPoly (RepVertex V)) ^ (#(U \ T) - 1) * F T) =
          - ∑ T ∈ U.ssubsets, (-1 : VertexPoly (RepVertex V)) ^ #(U \ T) * F T := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hpos : 0 < #(U \ T) :=
          card_pos.2 (sdiff_nonempty.2 (mem_ssubsets.1 hT).not_subset)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hm, Nat.succ_sub_one, pow_succ]; ring
      have hpow_eq : U.powerset = insert U U.ssubsets := by
        ext T; simp only [mem_powerset, mem_insert, mem_ssubsets]
        exact ⟨fun h ↦ eq_or_ssubset_of_subset h, fun h ↦ h.elim (· ▸ Subset.rfl) (·.subset)⟩
      rw [targetGenFunOn_cyclic_rec hU_not_trans, Finset.sum_congr rfl hstep, hpass, hss_sum,
        hpow_eq, Finset.sum_insert (fun h ↦ (mem_ssubsets.1 h).ne rfl), Finset.sdiff_self,
        Finset.card_empty, pow_zero, one_mul]
      ring
    have hpow_split : (∑ T ∈ U.powerset, (-1 : VertexPoly (RepVertex V)) ^ #(U \ T) * F T) =
        (∑ T ∈ U.powerset, ∏ i : ZMod k, cyclicA U i (fiber T i)) -
          ∑ T ∈ U.powerset, ∏ i : ZMod k, cyclicB U i (fiber T i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hsign : (-1 : VertexPoly (RepVertex V)) ^ #(U \ T) =
          ∏ i : ZMod k, (-1 : VertexPoly (RepVertex V)) ^ (#(fiber U i) - #(fiber T i)) := by
        rw [card_eq_sum_card_fiber, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [fiber_sdiff, card_sdiff_of_subset (subset_iff_fiber_subset.1 (mem_powerset.1 hT) i)]
      have hA : (∏ i : ZMod k, cyclicA U i (fiber T i)) = (-1 : VertexPoly (RepVertex V)) ^
          #(U \ T) * vecPow (e1Vec T) (shiftVec (cardVec U)) := by
        simp only [cyclicA, Finset.prod_mul_distrib, ← hsign, vecPow_def, e1Vec_apply,
          shiftVec_apply, cardVec_apply]
      have hB : (∏ i : ZMod k, cyclicB U i (fiber T i)) =
          (-1 : VertexPoly (RepVertex V)) ^ #(U \ T) * ((2 : VertexPoly (RepVertex V)) ^ k *
            vecPow (e1Vec T) (fun i ↦ shiftVec (cardVec U) i - 2) *
            ∏ i : ZMod k, e2Int (fiber T i)) := by
        simp only [cyclicB, Finset.prod_mul_distrib, ← hsign, Finset.prod_const, card_univ,
          ZMod.card, vecPow_def, e1Vec_apply, shiftVec_apply, cardVec_apply]; ring
      dsimp [F]; rw [mul_sub, hA, hB]; rfl
    exact sub_eq_zero.1 (by
      rw [hsub_eq, hpow_split, sum_prod_powerset_fiber U (cyclicA U),
        sum_prod_powerset_fiber U (cyclicB U), prod_sum_cyclicA_eq_prod_sum_cyclicB hU2,
        sub_self, neg_zero])

/-- Closed-form generating function in $\mathrm{Frac}(R_{\overline V})$ on any subset
$U \subseteq \overline V$ containing a transversal (`∀ i, 1 ≤ #(fiber U i)`). -/
theorem targetGenFunOn_cyclic_eq_frac {U : Finset (RepVertex V)}
    (hU : ∀ i : ZMod k, 1 ≤ #(fiber U i)) :
    algebraMap (VertexPoly (RepVertex V)) (FractionRing (VertexPoly (RepVertex V)))
        (targetGenFunOn V U) =
      vecZPow (e1Vec U) (fun i ↦ (shiftVec (cardVec U) i : ℤ)) -
        (2 : FractionRing (VertexPoly (RepVertex V))) ^ k *
          vecZPow (e1Vec U) (fun i ↦ (shiftVec (cardVec U) i : ℤ) - 2) *
          ∏ i : ZMod k, e2 (fiber U i) := by
  have hpoly := targetGenFunOn_cyclic_eq_poly U hU
  by_cases h2 : ∀ i : ZMod k, 2 ≤ #(fiber U i)
  · rw [hpoly.2 h2, map_sub, map_mul, map_mul, map_pow, map_ofNat, ← vecZPow_natCast,
      ← vecZPow_natCast, map_prod]
    rw [show (fun i : ZMod k ↦ ((shiftVec (cardVec U) i - 2 : ℕ) : ℤ)) =
        fun i : ZMod k ↦ (shiftVec (cardVec U) i : ℤ) - 2 from
      funext fun i ↦ Int.ofNat_sub (h2 (i - 1))]
    rfl
  · push Not at h2; obtain ⟨i₀, hi₀⟩ := h2
    obtain ⟨htgt, he2⟩ := hpoly.1 ⟨i₀, by have := hU i₀; omega⟩
    have hprod_e2 : (∏ i : ZMod k, e2 (fiber U i)) = 0 := by
      rw [← map_zero (algebraMap (VertexPoly (RepVertex V))
          (FractionRing (VertexPoly (RepVertex V)))), ← he2, map_prod]; rfl
    rw [htgt, vecZPow_natCast, hprod_e2, mul_zero, sub_zero]

end PolyProof

/-- Proposition (Section 5.2): closed-form generating function $P(\mathbf x)$ over the cyclic
quiver on `ZMod k` in $\mathrm{Frac}(R_{\overline V})$. -/
theorem targetGenFun_cyclic_eq {k : ℕ} [NeZero k] (V : ZMod k → Type*)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)] :
    algebraMap (VertexPoly (RepVertex V)) (FractionRing (VertexPoly (RepVertex V)))
        (targetGenFun V) =
      vecZPow (e1Vec Finset.univ)
          (fun i ↦ (shiftVec (fun a ↦ Fintype.card (V a)) i : ℤ)) -
        (2 : FractionRing (VertexPoly (RepVertex V))) ^ k *
          vecZPow (e1Vec Finset.univ)
            (fun i ↦ (shiftVec (fun a ↦ Fintype.card (V a)) i : ℤ) - 2) *
          ∏ i : ZMod k, e2 (Finset.univ : Finset (V i)) := by
  have htgt : targetGenFun V = targetGenFunOn V Finset.univ := by
    rw [targetGenFun_def, edgeGenFun_def, targetGenFunOn_def]
  rw [htgt, targetGenFunOn_cyclic_eq_frac
      (fun i ↦ by simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := V i))),
    cardVec_univ]
  simp only [fiber_univ]

end CyclicQuiver

end Papers.arxiv_2606_16956
