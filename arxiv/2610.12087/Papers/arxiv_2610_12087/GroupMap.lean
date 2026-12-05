module

/- Source paper attribution (adapted work):
   Adapted from: John M. Campbell, "Group maps on initial intervals",
   arXiv:2610.12087 (arXiv:2610.12087v1), https://arxiv.org/abs/2610.12087v1.
   Copyright (c) 2026 John M. Campbell. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode);
   provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum.Prime

/-!
# Group Maps on Initial Intervals, Step Parameters, and Small Orders

This file formalizes the foundational definitions, initial-interval group map lemmas, step
parameter bounds, abelian generated subgroup, and small-order commutativity theorem ($1 \le k < 20$)
for John M. Campbell's proof of the Forcade--Pollington conjecture (`arXiv:2610.12087v1`).

Given a finite subset $S \subseteq \mathbb{Z}$ of cardinality $k$ and a group $G$ of order $k$, a
*group map* $\varphi : S \to G$ is an injective map satisfying $\varphi(z) = \varphi(x)\varphi(y)$
whenever $x, y, z \in S$ satisfy $z = xy$. When $S = \{1, 2, \dots, k\}$, partial multiplicativity
forces $\varphi(1) = 1$, commutativity of $\varphi(a)$ and $\varphi(b)$ whenever $ab \le k$, and
commutativity of the subgroup $\langle \varphi(1), \dots, \varphi(t) \rangle$ where $t$ is the
unique positive integer satisfying $t(t - 1) \le k < t(t + 1)$.

In addition to the paper's preparatory lemmas for $k \ge 20$, we establish directly in Lean with
standard axioms that every group of order $1 \le k < 20$ admitting a group map on
$\{1, \dots, k\}$ is commutative, by showing that $\varphi(2)$ (and hence every power
$\varphi(2^j)$ with $2^j \le k$) lies in the center of $G$ for all $k \ge 2$, which forces the
quotient $G / Z(G)$ to have order dividing $2$ or $3$ whenever $k < 20$.

## Main declarations

* `initialInterval`: the finite integer interval $\{1, 2, \dots, k\}$ as a `Finset ℤ`.
* `IsPartialMul`: partial multiplicativity $\varphi(z) = \varphi(x)\varphi(y)$ for triples
  $x, y, z \in S$ with $z = xy$.
* `Papers.arxiv_2610_12087.IsGroupMap`: injective partially multiplicative maps $\varphi : S \to G$.
* `IsLogarithmic`: finite integer sets $S$ admitting a group map into a finite group of
  order $|S|$, together with universe-polymorphic characterization and positive/negative benchmarks
  on $\{1, 2, 3\}$ and $\{2, 4, 16\}$.
* `Papers.arxiv_2610_12087.ForcadeLamoreauxPollingtonStatement` and
  `Papers.arxiv_2610_12087.surjective_and_isPartialMul_iff_isGroupMap`: formalization of the 1986
  Forcade--Lamoreaux--Pollington existence conjecture and equivalence between surjective partially
  multiplicative maps and group maps on $\{1, \dots, k\}$ when $|G| = k$.
* `IsGroupMap.map_one_and_mul_comm_of_le` and `IsGroupMap.bijective_of_natCard_eq`:
  $\varphi(1) = 1$, local commutativity $\varphi(a)\varphi(b) = \varphi(b)\varphi(a) = \varphi(ab)$
  for $ab \le k$, and bijectivity when $|G| = k$.
* `stepParam`: the step parameter $t = \lfloor (1 + \sqrt{1 + 4k}) / 2 \rfloor$, with unique
  characterization by $1 \le t$ and $t(t - 1) \le k < t(t + 1)$.
* `initialSubgroup` and `IsGroupMap.isMulCommutative_initialSubgroup`: the subgroup
  $\langle \varphi(1), \dots, \varphi(t) \rangle \le G$ and its commutativity.
* `IsGroupMap.two_mem_center`, `IsGroupMap.two_pow_mem_center`, and
  `isMulCommutative_of_isGroupMap_of_lt_twenty`: centrality of $\varphi(2^j)$ for $k \ge 2$
  and commutativity of $G$ for $1 \le k < 20$ under standard Lean axioms.

## Source correspondence

Source preprint: John M. Campbell, *Group maps on initial intervals*, `arXiv:2610.12087v1`.

* Equation `\label{varphicolon}` (logarithmic sets and group maps on $S \subseteq \mathbb{Z}$):
  `IsPartialMul`, `IsGroupMap`, `IsLogarithmic`.
* Remark 1 (`\label{remarkChandler}`): `ForcadeLamoreauxPollingtonStatement`,
  `Papers.arxiv_2610_12087.surjective_and_isPartialMul_iff_isGroupMap`.
* Equations `\label{assumedmap}` and `\label{preserves}`: `Papers.arxiv_2610_12087.initialInterval`,
  `Papers.arxiv_2610_12087.IsGroupMap`.
* Lemma 1 (`\label{lemlocal}`) and the bijectivity observation on lines 159--160:
  `IsPartialMul.map_one`, `IsPartialMul.map_mul_of_le`,
  `IsPartialMul.commute_of_mul_le`, `IsGroupMap.map_one_and_mul_comm_of_le`,
  `Papers.arxiv_2610_12087.IsGroupMap.bijective_of_natCard_eq`.
* Equations `\label{uniquepositive}` and `\label{floorsqrt}`: `Papers.arxiv_2610_12087.stepParam`,
  `existsUnique_stepParam`, `existsUnique_int_stepParam`,
  `stepParam_eq_floor_sqrt`, `stepParam_eq_natFloor_sqrt`.
* Lemma 2 (`\label{lemsubabelian}`): `Papers.arxiv_2610_12087.initialSubgroup`,
  `Papers.arxiv_2610_12087.IsPartialMul.isMulCommutative_initialSubgroup`,
  `Papers.arxiv_2610_12087.IsGroupMap.isMulCommutative_initialSubgroup`.
* Small-order complement ($1 \le k < 20$, replacing the external citation to Hickerson's bound for
  orders below $20$): `IsGroupMap.two_mem_center`, `IsGroupMap.two_pow_mem_center`,
  `Papers.arxiv_2610_12087.isMulCommutative_of_isGroupMap_of_lt_twenty`.
-/

@[expose] public section

namespace Papers.arxiv_2610_12087

/-! ### Initial intervals -/

/-- The initial integer interval $\{1, 2, \dots, k\}$ represented as a finite subset of
$\mathbb{Z}$. For $k = 0$, this is the empty set. -/
def initialInterval (k : ℕ) : Finset ℤ :=
  Finset.Icc 1 (k : ℤ)

/-- Unfolding equation for `Papers.arxiv_2610_12087.initialInterval`. -/
theorem initialInterval_def (k : ℕ) : initialInterval k = Finset.Icc 1 (k : ℤ) :=
  rfl

@[simp, grind =]
theorem mem_initialInterval {k : ℕ} {x : ℤ} :
    x ∈ initialInterval k ↔ 1 ≤ x ∧ x ≤ k := by
  rw [initialInterval_def, Finset.mem_Icc]

@[simp, grind =]
theorem card_initialInterval (k : ℕ) : (initialInterval k).card = k := by
  have hmap : (Finset.Icc 1 k).map ⟨Nat.cast, Nat.cast_injective⟩ = initialInterval k := by
    ext x
    simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, mem_initialInterval]
    constructor
    · rintro ⟨n, ⟨hn₁, hn₂⟩, rfl⟩
      exact ⟨by exact_mod_cast hn₁, by exact_mod_cast hn₂⟩
    · rintro ⟨hx₁, hx₂⟩
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ x)
      exact ⟨n, ⟨by omega, by omega⟩, rfl⟩
  rw [← hmap, Finset.card_map, Nat.card_Icc]
  omega

/-- The `Nat.card` of the coercion subtype of `initialInterval k` equals `k`. -/
theorem natCard_initialInterval (k : ℕ) : Nat.card (initialInterval k) = k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_initialInterval]

@[simp]
theorem initialInterval_zero : initialInterval 0 = ∅ := by
  ext x
  simp only [mem_initialInterval, Nat.cast_zero, Finset.notMem_empty, iff_false]
  omega

/-- For $k \ge 1$, the integer $1$ belongs to `Papers.arxiv_2610_12087.initialInterval k`. -/
theorem one_mem_initialInterval {k : ℕ} (hk : 1 ≤ k) : (1 : ℤ) ∈ initialInterval k := by
  rw [mem_initialInterval]
  exact ⟨le_rfl, by exact_mod_cast hk⟩

/-- For $k \ge 2$, the integer $2$ belongs to `Papers.arxiv_2610_12087.initialInterval k`. -/
theorem two_mem_initialInterval {k : ℕ} (hk : 2 ≤ k) : (2 : ℤ) ∈ initialInterval k := by
  rw [mem_initialInterval]
  exact ⟨by omega, by exact_mod_cast hk⟩

/-- Whenever $2^j \le k$, the integer $2^j$ belongs to `initialInterval k`. -/
theorem two_pow_mem_initialInterval {k j : ℕ} (hj : 2 ^ j ≤ k) :
    ((2 ^ j : ℕ) : ℤ) ∈ initialInterval k := by
  rw [mem_initialInterval]
  have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
  exact ⟨by exact_mod_cast hpos, by exact_mod_cast hj⟩

/-- If $a, b \in \{1, \dots, k\}$ satisfy $ab \le k$, then $ab \in \{1, \dots, k\}$. -/
theorem mul_mem_initialInterval {k : ℕ} (a b : initialInterval k)
    (hab : (a : ℤ) * (b : ℤ) ≤ k) : (a : ℤ) * (b : ℤ) ∈ initialInterval k := by
  have ha := (mem_initialInterval.mp a.2).1
  have hb := (mem_initialInterval.mp b.2).1
  rw [mem_initialInterval]
  exact ⟨by nlinarith, hab⟩

/-! ### Partial multiplicativity, group maps, and logarithmic sets -/

/-- A function $\varphi : S \to G$ on a finite set of integers $S$ is *partially multiplicative*
if $\varphi(z) = \varphi(x)\varphi(y)$ whenever $x, y, z \in S$ satisfy $z = xy$. -/
def IsPartialMul {G : Type*} [Mul G] {S : Finset ℤ} (φ : S → G) : Prop :=
  ∀ x y z : S, (z : ℤ) = (x : ℤ) * (y : ℤ) → φ z = φ x * φ y

/-- Unfolding equation for `Papers.arxiv_2610_12087.IsPartialMul`. -/
theorem isPartialMul_def {G : Type*} [Mul G] {S : Finset ℤ} (φ : S → G) :
    IsPartialMul φ = ∀ x y z : S, (z : ℤ) = (x : ℤ) * (y : ℤ) → φ z = φ x * φ y :=
  rfl

@[simp, grind =]
theorem isPartialMul_iff {G : Type*} [Mul G] {S : Finset ℤ} {φ : S → G} :
    IsPartialMul φ ↔ ∀ x y z : S, (z : ℤ) = (x : ℤ) * (y : ℤ) → φ z = φ x * φ y :=
  Iff.rfl

/-- A *group map* on a finite subset $S \subseteq \mathbb{Z}$ into a magma $G$ is an injective
partially multiplicative function $\varphi : S \to G$. -/
def IsGroupMap {G : Type*} [Mul G] {S : Finset ℤ} (φ : S → G) : Prop :=
  Function.Injective φ ∧ IsPartialMul φ

/-- Unfolding equation for `Papers.arxiv_2610_12087.IsGroupMap`. -/
theorem isGroupMap_def {G : Type*} [Mul G] {S : Finset ℤ} (φ : S → G) :
    IsGroupMap φ = (Function.Injective φ ∧ IsPartialMul φ) :=
  rfl

@[simp, grind =]
theorem isGroupMap_iff {G : Type*} [Mul G] {S : Finset ℤ} {φ : S → G} :
    IsGroupMap φ ↔ Function.Injective φ ∧ IsPartialMul φ :=
  Iff.rfl

/-- A group map $\varphi : S \to G$ is injective. -/
theorem IsGroupMap.injective {G : Type*} [Mul G] {S : Finset ℤ} {φ : S → G}
    (hφ : IsGroupMap φ) : Function.Injective φ :=
  hφ.1

/-- A group map $\varphi : S \to G$ is partially multiplicative. -/
theorem IsGroupMap.isPartialMul {G : Type*} [Mul G] {S : Finset ℤ} {φ : S → G}
    (hφ : IsGroupMap φ) : IsPartialMul φ :=
  hφ.2

/-- A group map preserves products of triples $x, y, z \in S$ satisfying $z = xy$. -/
theorem IsGroupMap.map_eq_mul {G : Type*} [Mul G] {S : Finset ℤ} {φ : S → G}
    (hφ : IsGroupMap φ) (x y z : S) (hxyz : (z : ℤ) = (x : ℤ) * (y : ℤ)) :
    φ z = φ x * φ y :=
  hφ.2 x y z hxyz

/-- Post-composing $\varphi : S \to G$ with a multiplicative equivalence $e : G \simeq^* G'$
preserves and reflects `Papers.arxiv_2610_12087.IsGroupMap`. -/
theorem isGroupMap_comp_iff {G G' : Type*} [Mul G] [Mul G'] {S : Finset ℤ}
    (e : G ≃* G') {φ : S → G} :
    IsGroupMap (e ∘ φ) ↔ IsGroupMap φ := by
  simp only [isGroupMap_iff, e.injective.of_comp_iff, isPartialMul_iff, Function.comp_apply,
    ← map_mul, EmbeddingLike.apply_eq_iff_eq]

/-- A finite subset $S \subseteq \mathbb{Z}$ is *logarithmic* if there exists a finite group $G$
of order $|S|$ and a group map $\varphi : S \to G$. -/
def IsLogarithmic (S : Finset ℤ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G), Nat.card G = S.card ∧ ∃ φ : S → G, IsGroupMap φ

/-- Unfolding equation for `Papers.arxiv_2610_12087.IsLogarithmic`. -/
theorem isLogarithmic_def (S : Finset ℤ) :
    IsLogarithmic S =
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        Nat.card G = S.card ∧ ∃ φ : S → G, IsGroupMap φ :=
  rfl

private theorem exists_group_map_univ.{u, v} {S : Finset ℤ}
    {G : Type u} [Group G] [Finite G] (hcard : Nat.card G = S.card)
    {φ : S → G} (hφ : IsGroupMap φ) :
    ∃ (G' : Type v) (_ : Group G') (_ : Finite G'),
      Nat.card G' = S.card ∧ ∃ φ' : S → G', IsGroupMap φ' := by
  obtain ⟨G', hgrp', hfin', ⟨emul⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{u, v} G
  refine ⟨G', hgrp', hfin'.finite, ?_, emul ∘ φ, (isGroupMap_comp_iff emul).mpr hφ⟩
  exact (Nat.card_congr emul.symm.toEquiv).trans hcard

/-- Universe-polymorphic characterization of `Papers.arxiv_2610_12087.IsLogarithmic`: a finite
integer set $S$ is logarithmic if and only if it admits a group map into a finite group of order
$|S|$ in universe `u`. -/
theorem isLogarithmic_iff_exists.{u} {S : Finset ℤ} :
    IsLogarithmic S ↔
      ∃ (G : Type u) (_ : Group G) (_ : Finite G),
        Nat.card G = S.card ∧ ∃ φ : S → G, IsGroupMap φ := by
  rw [isLogarithmic_def]
  constructor
  · rintro ⟨G, _, _, hcard, φ, hφ⟩
    exact exists_group_map_univ.{0, u} hcard hφ
  · rintro ⟨G, _, _, hcard, φ, hφ⟩
    exact exists_group_map_univ.{u, 0} hcard hφ

@[simp]
theorem not_isLogarithmic_empty : ¬ IsLogarithmic ∅ := by
  rintro ⟨G, _, _, hcard, -⟩
  have hpos : 0 < Nat.card G := Nat.card_pos
  simp only [Finset.card_empty] at hcard
  omega

/-- The set $\{1, 2, 3\}$ is logarithmic, witnessed by a group map into the cyclic group of order
$3$. -/
theorem isLogarithmic_one_two_three : IsLogarithmic ({1, 2, 3} : Finset ℤ) := by
  have hfin : Finite (Multiplicative (ZMod 3)) :=
    Finite.of_equiv (ZMod 3) Multiplicative.ofAdd
  refine ⟨Multiplicative (ZMod 3), inferInstance, hfin, ?_, ?_⟩
  · have hcardS : ({1, 2, 3} : Finset ℤ).card = 3 := by decide
    rw [hcardS, Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_eq_fintype_card, ZMod.card]
  · let φ : ({1, 2, 3} : Finset ℤ) → Multiplicative (ZMod 3) :=
      fun x ↦ Multiplicative.ofAdd (((x : ℤ) - 1 : ℤ) : ZMod 3)
    refine ⟨φ, ?_, ?_⟩
    · intro x y hxy
      dsimp only [φ] at hxy
      have hmod : (((x : ℤ) - 1 : ℤ) : ZMod 3) = (((y : ℤ) - 1 : ℤ) : ZMod 3) :=
        Multiplicative.ofAdd.injective hxy
      have hx : (x : ℤ) = 1 ∨ (x : ℤ) = 2 ∨ (x : ℤ) = 3 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using x.2
      have hy : (y : ℤ) = 1 ∨ (y : ℤ) = 2 ∨ (y : ℤ) = 3 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using y.2
      apply Subtype.ext
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
      all_goals
        rw [hx, hy] at hmod ⊢
      all_goals
        exfalso
        revert hmod
        decide
    · intro x y z hxyz
      have hx : 1 ≤ (x : ℤ) ∧ (x : ℤ) ≤ 3 := by
        rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using x.2 :
          (x : ℤ) = 1 ∨ (x : ℤ) = 2 ∨ (x : ℤ) = 3) with h | h | h <;> omega
      have hy : 1 ≤ (y : ℤ) ∧ (y : ℤ) ≤ 3 := by
        rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using y.2 :
          (y : ℤ) = 1 ∨ (y : ℤ) = 2 ∨ (y : ℤ) = 3) with h | h | h <;> omega
      have hz : 1 ≤ (z : ℤ) ∧ (z : ℤ) ≤ 3 := by
        rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using z.2 :
          (z : ℤ) = 1 ∨ (z : ℤ) = 2 ∨ (z : ℤ) = 3) with h | h | h <;> omega
      have hor : (x : ℤ) = 1 ∨ (y : ℤ) = 1 := by
        by_contra h
        have hx2 : 2 ≤ (x : ℤ) := by omega
        have hy2 : 2 ≤ (y : ℤ) := by omega
        nlinarith
      rcases hor with hx1 | hy1
      · have hzy : z = y := Subtype.ext (by rw [hxyz, hx1, one_mul])
        have hφx : φ x = 1 := by
          dsimp only [φ]
          rw [hx1, sub_self, Int.cast_zero, ofAdd_zero]
        rw [hzy, hφx, one_mul]
      · have hzx : z = x := Subtype.ext (by rw [hxyz, hy1, mul_one])
        have hφy : φ y = 1 := by
          dsimp only [φ]
          rw [hy1, sub_self, Int.cast_zero, ofAdd_zero]
        rw [hzx, hφy, mul_one]

/-- The set $\{2, 4, 16\}$ is not logarithmic: in any group $G$ of order $3$, partial
multiplicativity forces $\varphi(4) = \varphi(2)^2$ and $\varphi(16) = \varphi(4)^2 = \varphi(2)^4
= \varphi(2)$, contradicting injectivity. -/
theorem not_isLogarithmic_two_four_sixteen : ¬ IsLogarithmic ({2, 4, 16} : Finset ℤ) := by
  rintro ⟨G, _, _, hcard, φ, hφ⟩
  have hcardS : ({2, 4, 16} : Finset ℤ).card = 3 := by decide
  rw [hcardS] at hcard
  let x2 : ({2, 4, 16} : Finset ℤ) := ⟨2, by simp⟩
  let x4 : ({2, 4, 16} : Finset ℤ) := ⟨4, by simp⟩
  let x16 : ({2, 4, 16} : Finset ℤ) := ⟨16, by simp⟩
  have h4 : φ x4 = φ x2 * φ x2 := hφ.map_eq_mul x2 x2 x4 rfl
  have h16 : φ x16 = φ x4 * φ x4 := hφ.map_eq_mul x4 x4 x16 rfl
  have hpow3 : (φ x2) ^ 3 = 1 := by
    rw [← hcard]
    exact pow_card_eq_one'
  have hpow3_expand : (φ x2) ^ 3 = φ x2 * φ x2 * φ x2 := by
    simp only [pow_succ, pow_zero, one_mul]
  have heq : φ x16 = φ x2 := by
    calc
      φ x16 = (φ x2 * φ x2) * (φ x2 * φ x2) := by rw [h16, h4]
      _ = (φ x2 * φ x2 * φ x2) * φ x2 := by simp only [mul_assoc]
      _ = (φ x2) ^ 3 * φ x2 := by rw [← hpow3_expand]
      _ = φ x2 := by rw [hpow3, one_mul]
  have hinj : (x16 : ℤ) = (x2 : ℤ) := congrArg Subtype.val (hφ.injective heq)
  norm_num [x16, x2] at hinj

/-- The 1986 conjecture of Forcade, Lamoreaux, and Pollington asserting that for every integer
$k \ge 1$, there exists a finite commutative group $G$ of order $k$ and a surjective partially
multiplicative map $f : \{1, 2, \dots, k\} \to G$. -/
def ForcadeLamoreauxPollingtonStatement : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G),
      Nat.card G = k ∧ ∃ f : initialInterval k → G, Function.Surjective f ∧ IsPartialMul f

/-- Unfolding equation for `Papers.arxiv_2610_12087.ForcadeLamoreauxPollingtonStatement`. -/
theorem forcadeLamoreauxPollingtonStatement_def :
    ForcadeLamoreauxPollingtonStatement =
      ∀ k : ℕ, 1 ≤ k →
        ∃ (G : Type) (_ : CommGroup G) (_ : Finite G),
          Nat.card G = k ∧
            ∃ f : initialInterval k → G, Function.Surjective f ∧ IsPartialMul f :=
  rfl

/-- For a magma $G$ with `Nat.card G = k` and $k \ge 1$, a map $f : \{1, \dots, k\} \to G$ is
surjective and partially multiplicative if and only if it is a group map. -/
theorem surjective_and_isPartialMul_iff_isGroupMap {G : Type*} [Mul G] {k : ℕ}
    (hk : 1 ≤ k) (hG : Nat.card G = k) {f : initialInterval k → G} :
    Function.Surjective f ∧ IsPartialMul f ↔ IsGroupMap f := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hcard : Nat.card (initialInterval k) = Nat.card G :=
    (natCard_initialInterval k).trans hG.symm
  rw [isGroupMap_iff, and_congr_left_iff]
  intro _
  constructor
  · intro hsurj
    exact ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩).1
  · intro hinj
    exact ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2

/-! ### Local consequences of partial multiplicativity and bijectivity -/

/-- Any partially multiplicative map $\varphi : \{1, \dots, k\} \to G$ into a group sends $1$ to
the identity element of $G$. -/
theorem IsPartialMul.map_one {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    {φ : initialInterval k → G} (hφ : IsPartialMul φ) :
    φ ⟨1, one_mem_initialInterval hk⟩ = 1 := by
  let u : initialInterval k := ⟨1, one_mem_initialInterval hk⟩
  have hu : φ u * φ u = φ u * 1 := (hφ u u u (by simp [u])).symm.trans (mul_one (φ u)).symm
  exact mul_left_cancel hu

/-- If $\varphi : \{1, \dots, k\} \to G$ is partially multiplicative and $a, b \in \{1, \dots, k\}$
satisfy $ab \le k$, then $\varphi(ab) = \varphi(a)\varphi(b)$. -/
theorem IsPartialMul.map_mul_of_le {G : Type*} [Mul G] {k : ℕ}
    {φ : initialInterval k → G} (hφ : IsPartialMul φ)
    (a b : initialInterval k) (hab : (a : ℤ) * (b : ℤ) ≤ k) :
    φ ⟨(a : ℤ) * (b : ℤ), mul_mem_initialInterval a b hab⟩ = φ a * φ b :=
  hφ a b ⟨(a : ℤ) * (b : ℤ), mul_mem_initialInterval a b hab⟩ rfl

/-- If $\varphi : \{1, \dots, k\} \to G$ is partially multiplicative and $a, b \in \{1, \dots, k\}$
satisfy $ab \le k$, then $\varphi(a)$ and $\varphi(b)$ commute in $G$. -/
theorem IsPartialMul.commute_of_mul_le {G : Type*} [Mul G] {k : ℕ}
    {φ : initialInterval k → G} (hφ : IsPartialMul φ)
    (a b : initialInterval k) (hab : (a : ℤ) * (b : ℤ) ≤ k) :
    Commute (φ a) (φ b) := by
  have hba : (b : ℤ) * (a : ℤ) ≤ k := by
    rw [mul_comm]
    exact hab
  rw [commute_iff_eq, ← hφ.map_mul_of_le a b hab, ← hφ.map_mul_of_le b a hba]
  exact congrArg φ (Subtype.ext (mul_comm _ _))

/-- Any group map $\varphi : \{1, \dots, k\} \to G$ into a group sends $1$ to the identity element
of $G$. -/
theorem IsGroupMap.map_one {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    {φ : initialInterval k → G} (hφ : IsGroupMap φ) :
    φ ⟨1, one_mem_initialInterval hk⟩ = 1 :=
  hφ.isPartialMul.map_one hk

/-- If $\varphi : \{1, \dots, k\} \to G$ is a group map and $a, b \in \{1, \dots, k\}$ satisfy
$ab \le k$, then $\varphi(ab) = \varphi(a)\varphi(b)$. -/
theorem IsGroupMap.map_mul_of_le {G : Type*} [Mul G] {k : ℕ}
    {φ : initialInterval k → G} (hφ : IsGroupMap φ)
    (a b : initialInterval k) (hab : (a : ℤ) * (b : ℤ) ≤ k) :
    φ ⟨(a : ℤ) * (b : ℤ), mul_mem_initialInterval a b hab⟩ = φ a * φ b :=
  hφ.isPartialMul.map_mul_of_le a b hab

/-- If $\varphi : \{1, \dots, k\} \to G$ is a group map and $a, b \in \{1, \dots, k\}$ satisfy
$ab \le k$, then $\varphi(a)$ and $\varphi(b)$ commute in $G$. -/
theorem IsGroupMap.commute_of_mul_le {G : Type*} [Mul G] {k : ℕ}
    {φ : initialInterval k → G} (hφ : IsGroupMap φ)
    (a b : initialInterval k) (hab : (a : ℤ) * (b : ℤ) ≤ k) :
    Commute (φ a) (φ b) :=
  hφ.isPartialMul.commute_of_mul_le a b hab

/-- Combined local properties of a group map $\varphi : \{1, \dots, k\} \to G$ into a group:
$\varphi(1) = 1$, and whenever $a, b \in \{1, \dots, k\}$ satisfy $ab \le k$, one has
$\varphi(a)\varphi(b) = \varphi(b)\varphi(a) = \varphi(ab)$. -/
theorem IsGroupMap.map_one_and_mul_comm_of_le {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    {φ : initialInterval k → G} (hφ : IsGroupMap φ) :
    φ ⟨1, one_mem_initialInterval hk⟩ = 1 ∧
      ∀ (a b : initialInterval k) (hab : (a : ℤ) * (b : ℤ) ≤ k),
        φ a * φ b = φ b * φ a ∧
          φ b * φ a = φ ⟨(a : ℤ) * (b : ℤ), mul_mem_initialInterval a b hab⟩ :=
  ⟨hφ.map_one hk, fun a b hab ↦
    ⟨(hφ.commute_of_mul_le a b hab).eq,
      (hφ.commute_of_mul_le a b hab).eq.symm.trans (hφ.map_mul_of_le a b hab).symm⟩⟩

/-- Any group map $\varphi : \{1, \dots, k\} \to G$ into a magma with `Nat.card G = k` and
$k \ge 1$ is bijective. -/
theorem IsGroupMap.bijective_of_natCard_eq {G : Type*} [Mul G] {k : ℕ}
    (hk : 1 ≤ k) (hG : Nat.card G = k) {φ : initialInterval k → G} (hφ : IsGroupMap φ) :
    Function.Bijective φ := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  exact (Nat.bijective_iff_injective_and_card φ).mpr
    ⟨hφ.injective, (natCard_initialInterval k).trans hG.symm⟩

/-! ### The step parameter $t$ -/

/-- The step parameter $t = \lfloor (1 + \sqrt{1 + 4k}) / 2 \rfloor$, defined arithmetically on
`ℕ` via integer square root as `(1 + Nat.sqrt (1 + 4 * k)) / 2`. -/
def stepParam (k : ℕ) : ℕ :=
  (1 + Nat.sqrt (1 + 4 * k)) / 2

/-- Unfolding equation for `Papers.arxiv_2610_12087.stepParam`. -/
theorem stepParam_def (k : ℕ) : stepParam k = (1 + Nat.sqrt (1 + 4 * k)) / 2 :=
  rfl

/-- For every natural number $k$, `Papers.arxiv_2610_12087.stepParam k` is at least $1$. -/
theorem stepParam_pos (k : ℕ) : 1 ≤ stepParam k := by
  rw [stepParam_def]
  have hs : 1 ≤ Nat.sqrt (1 + 4 * k) := Nat.sqrt_pos.mpr (by omega)
  omega

/-- Lower quadratic bound $t(t - 1) \le k$ for $t = \mathrm{stepParam}(k)$. -/
theorem stepParam_mul_pred_le (k : ℕ) : stepParam k * (stepParam k - 1) ≤ k := by
  set s := Nat.sqrt (1 + 4 * k)
  have hs_sq : s * s ≤ 1 + 4 * k := Nat.sqrt_le (1 + 4 * k)
  have ht_pos : 1 ≤ stepParam k := stepParam_pos k
  obtain ⟨m, hm⟩ : ∃ m, stepParam k = m + 1 := Nat.exists_eq_add_of_le' ht_pos
  have htdef : stepParam k = (1 + s) / 2 := rfl
  have hle : 2 * m + 1 ≤ s := by omega
  have hmul : (2 * m + 1) * (2 * m + 1) ≤ s * s := Nat.mul_le_mul hle hle
  rw [hm, Nat.add_sub_cancel]
  nlinarith

/-- Strict upper quadratic bound $k < t(t + 1)$ for $t = \mathrm{stepParam}(k)$. -/
theorem lt_stepParam_mul_succ (k : ℕ) : k < stepParam k * (stepParam k + 1) := by
  set s := Nat.sqrt (1 + 4 * k)
  set t := stepParam k
  have htdef : t = (1 + s) / 2 := rfl
  have hs_lt : 1 + 4 * k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (1 + 4 * k)
  have hle : s + 1 ≤ 2 * t + 1 := by omega
  have hmul : (s + 1) * (s + 1) ≤ (2 * t + 1) * (2 * t + 1) := Nat.mul_le_mul hle hle
  nlinarith

/-- Integer-cast quadratic bounds $1 \le t$ and $t(t - 1) \le k < t(t + 1)$ for
$t = \mathrm{stepParam}(k)$. -/
theorem stepParam_int_bounds (k : ℕ) :
    1 ≤ (stepParam k : ℤ) ∧
      (stepParam k : ℤ) * ((stepParam k : ℤ) - 1) ≤ k ∧
        (k : ℤ) < (stepParam k : ℤ) * ((stepParam k : ℤ) + 1) := by
  have hpos : 1 ≤ stepParam k := stepParam_pos k
  have hlo : stepParam k * (stepParam k - 1) ≤ k := stepParam_mul_pred_le k
  have hhi : k < stepParam k * (stepParam k + 1) := lt_stepParam_mul_succ k
  refine ⟨by exact_mod_cast hpos, ?_, ?_⟩
  · have hcast : ((stepParam k * (stepParam k - 1) : ℕ) : ℤ) ≤ (k : ℤ) := by
      exact_mod_cast hlo
    rwa [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at hcast
  · have hcast : (k : ℤ) < ((stepParam k * (stepParam k + 1) : ℕ) : ℤ) := by
      exact_mod_cast hhi
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast

/-- Any positive natural number $t$ satisfying $t(t - 1) \le k < t(t + 1)$ equals
`Papers.arxiv_2610_12087.stepParam k`. -/
theorem eq_stepParam_of_bounds {k t : ℕ} (ht : 1 ≤ t) (hlo : t * (t - 1) ≤ k)
    (hhi : k < t * (t + 1)) : t = stepParam k := by
  have ht' : 1 ≤ stepParam k := stepParam_pos k
  have hlo' : stepParam k * (stepParam k - 1) ≤ k := stepParam_mul_pred_le k
  have hhi' : k < stepParam k * (stepParam k + 1) := lt_stepParam_mul_succ k
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := Nat.exists_eq_add_of_le' ht
  obtain ⟨m', hm'⟩ : ∃ m', stepParam k = m' + 1 := Nat.exists_eq_add_of_le' ht'
  rw [hm'] at hlo' hhi' ⊢
  simp only [Nat.add_sub_cancel] at hlo hlo'
  rcases lt_trichotomy m m' with hlt | rfl | hgt
  · exfalso
    have hmle : m + 1 ≤ m' := by omega
    nlinarith
  · rfl
  · exfalso
    have hmle : m' + 1 ≤ m := by omega
    nlinarith

/-- For every natural number $k$, there exists a unique $t \in \mathbb{N}$ satisfying $1 \le t$ and
$t(t - 1) \le k < t(t + 1)$. -/
theorem existsUnique_stepParam (k : ℕ) :
    ∃! t : ℕ, 1 ≤ t ∧ t * (t - 1) ≤ k ∧ k < t * (t + 1) :=
  ⟨stepParam k, ⟨stepParam_pos k, stepParam_mul_pred_le k, lt_stepParam_mul_succ k⟩,
    fun _ ⟨ht, hlo, hhi⟩ ↦ eq_stepParam_of_bounds ht hlo hhi⟩

/-- For every natural number $k$, there exists a unique integer $t \in \mathbb{Z}$ satisfying
$1 \le t$ and $t(t - 1) \le k < t(t + 1)$. -/
theorem existsUnique_int_stepParam (k : ℕ) :
    ∃! t : ℤ, 1 ≤ t ∧ t * (t - 1) ≤ k ∧ (k : ℤ) < t * (t + 1) := by
  refine ⟨(stepParam k : ℤ), stepParam_int_bounds k, ?_⟩
  rintro t ⟨ht, hlo, hhi⟩
  obtain ⟨ht', hlo', hhi'⟩ := stepParam_int_bounds k
  rcases lt_trichotomy t (stepParam k : ℤ) with hlt | rfl | hgt
  · exfalso
    have hle : t + 1 ≤ (stepParam k : ℤ) := by omega
    nlinarith
  · rfl
  · exfalso
    have hle : (stepParam k : ℤ) + 1 ≤ t := by omega
    nlinarith

/-- Real floor formula $(t : \mathbb{Z}) = \lfloor (1 + \sqrt{1 + 4k}) / 2 \rfloor$ for
$t = \mathrm{stepParam}(k)$. -/
theorem stepParam_eq_floor_sqrt (k : ℕ) :
    (stepParam k : ℤ) = ⌊(1 + Real.sqrt (1 + 4 * (k : ℝ))) / 2⌋ := by
  symm
  rw [Int.floor_eq_iff]
  obtain ⟨ht, hlo, hhi⟩ := stepParam_int_bounds k
  have htR : (1 : ℝ) ≤ (stepParam k : ℤ) := by exact_mod_cast ht
  have hloR : ((stepParam k : ℤ) : ℝ) * (((stepParam k : ℤ) : ℝ) - 1) ≤ (k : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (k : ℝ) < ((stepParam k : ℤ) : ℝ) * (((stepParam k : ℤ) : ℝ) + 1) := by
    exact_mod_cast hhi
  constructor
  · have hsq : (2 * ((stepParam k : ℤ) : ℝ) - 1) ^ 2 ≤ 1 + 4 * (k : ℝ) := by nlinarith
    have hsqrt : 2 * ((stepParam k : ℤ) : ℝ) - 1 ≤ Real.sqrt (1 + 4 * (k : ℝ)) :=
      Real.le_sqrt_of_sq_le hsq
    linarith
  · have hpos : (0 : ℝ) < 2 * ((stepParam k : ℤ) : ℝ) + 1 := by linarith
    have hsq : 1 + 4 * (k : ℝ) < (2 * ((stepParam k : ℤ) : ℝ) + 1) ^ 2 := by nlinarith
    have hsqrt : Real.sqrt (1 + 4 * (k : ℝ)) < 2 * ((stepParam k : ℤ) : ℝ) + 1 :=
      (Real.sqrt_lt' hpos).mpr hsq
    linarith

/-- Natural floor formula $t = \lfloor (1 + \sqrt{1 + 4k}) / 2 \rfloor_+$ for
$t = \mathrm{stepParam}(k)$. -/
theorem stepParam_eq_natFloor_sqrt (k : ℕ) :
    stepParam k = ⌊(1 + Real.sqrt (1 + 4 * (k : ℝ))) / 2⌋₊ := by
  have hnn : 0 ≤ (1 + Real.sqrt (1 + 4 * (k : ℝ))) / 2 := by positivity
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_floor_eq_floor hnn, stepParam_eq_floor_sqrt]

/-- For every $k \ge 1$, the step parameter satisfies $\mathrm{stepParam}(k) \le k$. -/
theorem stepParam_le_of_pos {k : ℕ} (hk : 1 ≤ k) : stepParam k ≤ k := by
  have hlo : stepParam k * (stepParam k - 1) ≤ k := stepParam_mul_pred_le k
  rcases le_or_gt (stepParam k) 1 with h1 | h2
  · omega
  · have hpred : 1 ≤ stepParam k - 1 := by omega
    calc
      stepParam k = stepParam k * 1 := (Nat.mul_one _).symm
      _ ≤ stepParam k * (stepParam k - 1) := Nat.mul_le_mul_left _ hpred
      _ ≤ k := hlo

/-- The step parameter satisfies $2 \le \mathrm{stepParam}(k)$ if and only if $2 \le k$. -/
theorem two_le_stepParam_iff {k : ℕ} : 2 ≤ stepParam k ↔ 2 ≤ k := by
  constructor
  · intro ht
    have hlo : stepParam k * (stepParam k - 1) ≤ k := stepParam_mul_pred_le k
    obtain ⟨m, hm⟩ : ∃ m, stepParam k = m + 2 := Nat.exists_eq_add_of_le' ht
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hm, hsub] at hlo
    nlinarith
  · intro hk
    by_contra hlt
    have hle : stepParam k ≤ 1 := by omega
    have hhi : k < stepParam k * (stepParam k + 1) := lt_stepParam_mul_succ k
    nlinarith

/-- The step parameter satisfies $5 \le \mathrm{stepParam}(k)$ if and only if $20 \le k$. -/
theorem five_le_stepParam_iff {k : ℕ} : 5 ≤ stepParam k ↔ 20 ≤ k := by
  constructor
  · intro ht
    have hlo : stepParam k * (stepParam k - 1) ≤ k := stepParam_mul_pred_le k
    obtain ⟨m, hm⟩ : ∃ m, stepParam k = m + 5 := Nat.exists_eq_add_of_le' ht
    have hsub : m + 5 - 1 = m + 4 := by omega
    rw [hm, hsub] at hlo
    nlinarith
  · intro hk
    by_contra hlt
    have hle : stepParam k ≤ 4 := by omega
    have hhi : k < stepParam k * (stepParam k + 1) := lt_stepParam_mul_succ k
    nlinarith

/-! ### The initial subgroup and its commutativity -/

/-- The subgroup
$\langle \varphi(i) : i \in \{1, \dots, k\},\; i \le \mathrm{stepParam}(k) \rangle$ of $G$
generated by images of elements up to the step parameter. -/
def initialSubgroup {G : Type*} [Group G] {k : ℕ} (φ : initialInterval k → G) : Subgroup G :=
  Subgroup.closure {g : G | ∃ i : initialInterval k, (i : ℤ) ≤ stepParam k ∧ φ i = g}

/-- Unfolding equation for `Papers.arxiv_2610_12087.initialSubgroup`. -/
theorem initialSubgroup_def {G : Type*} [Group G] {k : ℕ} (φ : initialInterval k → G) :
    initialSubgroup φ =
      Subgroup.closure {g : G | ∃ i : initialInterval k, (i : ℤ) ≤ stepParam k ∧ φ i = g} :=
  rfl

/-- Every generator $\varphi(i)$ with $i \le \mathrm{stepParam}(k)$ belongs to
`Papers.arxiv_2610_12087.initialSubgroup φ`. -/
theorem apply_mem_initialSubgroup {G : Type*} [Group G] {k : ℕ} {φ : initialInterval k → G}
    (i : initialInterval k) (hi : (i : ℤ) ≤ stepParam k) :
    φ i ∈ initialSubgroup φ :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

/-- If $\varphi : \{1, \dots, k\} \to G$ is partially multiplicative, then
`Papers.arxiv_2610_12087.initialSubgroup φ` is commutative. -/
theorem IsPartialMul.isMulCommutative_initialSubgroup {G : Type*} [Group G] {k : ℕ}
    {φ : initialInterval k → G} (hφ : IsPartialMul φ) :
    IsMulCommutative (initialSubgroup φ) := by
  rw [initialSubgroup_def]
  apply Subgroup.isMulCommutative_closure
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
  have hij_ne : (i : ℤ) ≠ (j : ℤ) := by
    intro heq
    exact hne (congrArg φ (Subtype.ext heq))
  have hi_pos : 1 ≤ (i : ℤ) := (mem_initialInterval.mp i.2).1
  have hj_pos : 1 ≤ (j : ℤ) := (mem_initialInterval.mp j.2).1
  obtain ⟨ht_pos, ht_lo, -⟩ := stepParam_int_bounds k
  have hprod : (i : ℤ) * (j : ℤ) ≤ k := by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · have hi' : (i : ℤ) ≤ (stepParam k : ℤ) - 1 := by omega
      nlinarith
    · have hj' : (j : ℤ) ≤ (stepParam k : ℤ) - 1 := by omega
      nlinarith
  exact hφ.commute_of_mul_le i j hprod

/-- If $\varphi : \{1, \dots, k\} \to G$ is a group map, then
`Papers.arxiv_2610_12087.initialSubgroup φ` is commutative. -/
theorem IsGroupMap.isMulCommutative_initialSubgroup {G : Type*} [Group G] {k : ℕ}
    {φ : initialInterval k → G} (hφ : IsGroupMap φ) :
    IsMulCommutative (initialSubgroup φ) :=
  hφ.isPartialMul.isMulCommutative_initialSubgroup

/-! ### Centrality of $\varphi(2^j)$ and commutativity for $1 \le k < 20$ -/

/-- For every group $G$ of order $k \ge 2$ and every group map $\varphi : \{1, \dots, k\} \to G$,
the element $\varphi(2)$ lies in the center of $G$. -/
theorem IsGroupMap.two_mem_center {G : Type*} [Group G] {k : ℕ}
    (hk : 2 ≤ k) (hG : Nat.card G = k) {φ : initialInterval k → G} (hφ : IsGroupMap φ) :
    φ ⟨2, two_mem_initialInterval hk⟩ ∈ Subgroup.center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let x2 : initialInterval k := ⟨2, two_mem_initialInterval hk⟩
  let C : Subgroup G := Subgroup.centralizer {φ x2}
  let m : ℕ := k / 2
  have hm_pos : 1 ≤ m := by omega
  have hm_lo : 2 * m ≤ k := by omega
  have hm_hi : k < 2 * (m + 1) := by omega
  have hmem_le : ∀ (b : ℕ) (hb1 : 1 ≤ b) (hbm : b ≤ m),
      φ ⟨(b : ℤ), mem_initialInterval.mpr ⟨by exact_mod_cast hb1, by omega⟩⟩ ∈ C := by
    intro b hb1 hbm
    let xb : initialInterval k :=
      ⟨(b : ℤ), mem_initialInterval.mpr ⟨by exact_mod_cast hb1, by omega⟩⟩
    have h2b : (x2 : ℤ) * (xb : ℤ) ≤ k := by
      change (2 : ℤ) * (b : ℤ) ≤ (k : ℤ)
      omega
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hφ.commute_of_mul_le x2 xb h2b).symm.eq
  have hmem_2m :
      φ ⟨((2 * m : ℕ) : ℤ), mem_initialInterval.mpr ⟨by omega, by exact_mod_cast hm_lo⟩⟩ ∈ C := by
    let xm : initialInterval k :=
      ⟨(m : ℤ), mem_initialInterval.mpr ⟨by exact_mod_cast hm_pos, by omega⟩⟩
    let x2m : initialInterval k :=
      ⟨((2 * m : ℕ) : ℤ), mem_initialInterval.mpr ⟨by omega, by exact_mod_cast hm_lo⟩⟩
    have hmul : φ x2m = φ x2 * φ xm := by
      apply hφ.map_eq_mul x2 xm x2m
      change ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ)
      push_cast
      rfl
    have hx2C : φ x2 ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
    have hxmC : φ xm ∈ C := hmem_le m hm_pos le_rfl
    rw [hmul]
    exact C.mul_mem hx2C hxmC
  let idx : Fin (m + 1) → initialInterval k := fun i ↦
    if hi : i.1 < m then
      ⟨((i.1 + 1 : ℕ) : ℤ), mem_initialInterval.mpr ⟨by omega, by omega⟩⟩
    else
      ⟨((2 * m : ℕ) : ℤ), mem_initialInterval.mpr ⟨by omega, by exact_mod_cast hm_lo⟩⟩
  have hidx_mem : ∀ i : Fin (m + 1), φ (idx i) ∈ C := by
    intro i
    dsimp only [idx]
    split_ifs with hi
    · exact hmem_le (i.1 + 1) (by omega) (by omega)
    · exact hmem_2m
  let ψ : Fin (m + 1) → C := fun i ↦ ⟨φ (idx i), hidx_mem i⟩
  have hψ_inj : Function.Injective ψ := by
    intro i j hij
    have hi_lt : i.1 < m + 1 := i.2
    have hj_lt : j.1 < m + 1 := j.2
    have hφeq : idx i = idx j := hφ.injective (congrArg Subtype.val hij)
    have hval : (idx i : ℤ) = (idx j : ℤ) := congrArg Subtype.val hφeq
    dsimp only [idx] at hval
    ext
    split_ifs at hval with hi hj hj <;> simp only at hval <;> omega
  have hcardC : m + 1 ≤ Nat.card C := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective ψ hψ_inj
  have hprod : Nat.card C * C.index = k := C.card_mul_index.trans hG
  have hind : C.index = 1 := by
    rcases eq_or_ne C.index 0 with h0 | hne0
    · rw [h0, Nat.mul_zero] at hprod
      omega
    · by_contra hne1
      have h2le : 2 ≤ C.index := by omega
      nlinarith
  have htop : C = ⊤ := Subgroup.index_eq_one.mp hind
  exact Set.singleton_subset_iff.mp (Subgroup.centralizer_eq_top_iff_subset.mp htop)

/-- For every group $G$ of order $k \ge 2$, every group map $\varphi : \{1, \dots, k\} \to G$, and
every $j \in \mathbb{N}$ with $2^j \le k$, the element $\varphi(2^j)$ lies in the center of $G$. -/
theorem IsGroupMap.two_pow_mem_center {G : Type*} [Group G] {k : ℕ}
    (hk : 2 ≤ k) (hG : Nat.card G = k) {φ : initialInterval k → G} (hφ : IsGroupMap φ)
    (j : ℕ) (hj : 2 ^ j ≤ k) :
    φ ⟨(2 ^ j : ℕ), two_pow_mem_initialInterval hj⟩ ∈ Subgroup.center G := by
  induction j with
  | zero =>
    have heq : (⟨(2 ^ 0 : ℕ), two_pow_mem_initialInterval hj⟩ : initialInterval k) =
        ⟨1, one_mem_initialInterval (by omega)⟩ := rfl
    rw [heq, hφ.map_one (by omega)]
    exact (Subgroup.center G).one_mem
  | succ j ih =>
    have hj' : 2 ^ j ≤ k := le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ j)) hj
    have hmul :
        φ ⟨(2 ^ (j + 1) : ℕ), two_pow_mem_initialInterval hj⟩ =
          φ ⟨(2 ^ j : ℕ), two_pow_mem_initialInterval hj'⟩ *
            φ ⟨2, two_mem_initialInterval hk⟩ := by
      apply hφ.map_eq_mul
        ⟨(2 ^ j : ℕ), two_pow_mem_initialInterval hj'⟩
        ⟨2, two_mem_initialInterval hk⟩
        ⟨(2 ^ (j + 1) : ℕ), two_pow_mem_initialInterval hj⟩
      change ((2 ^ (j + 1) : ℕ) : ℤ) = ((2 ^ j : ℕ) : ℤ) * 2
      rw [pow_succ, Nat.cast_mul]
      rfl
    rw [hmul]
    exact (Subgroup.center G).mul_mem (ih hj') (hφ.two_mem_center hk hG)

/-- Every group $G$ of order $1 \le k < 20$ admitting a group map $\varphi : \{1, \dots, k\} \to G$
is commutative. -/
theorem isMulCommutative_of_isGroupMap_of_lt_twenty {G : Type*} [Group G] {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k < 20) (hG : Nat.card G = k)
    {φ : initialInterval k → G} (hφ : IsGroupMap φ) :
    IsMulCommutative G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  rcases eq_or_lt_of_le hk₁ with rfl | hk2
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG).1
    exact ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
  · have hk : 2 ≤ k := hk2
    obtain ⟨r, hr_lo, hr_hi⟩ : ∃ r : ℕ, 2 ^ r ≤ k ∧ k < 4 * (r + 1) := by
      if h3 : k ≤ 3 then
        exact ⟨1, by omega, by omega⟩
      else if h7 : k ≤ 7 then
        exact ⟨2, by omega, by omega⟩
      else if h15 : k ≤ 15 then
        exact ⟨3, by omega, by omega⟩
      else
        exact ⟨4, by omega, by omega⟩
    let Z : Subgroup G := Subgroup.center G
    have hpow_le : ∀ i : Fin (r + 1), 2 ^ i.1 ≤ k := fun i ↦
      le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ i.2)) hr_lo
    let ψ : Fin (r + 1) → Z := fun i ↦
      ⟨φ ⟨(2 ^ i.1 : ℕ), two_pow_mem_initialInterval (hpow_le i)⟩,
        hφ.two_pow_mem_center hk hG i.1 (hpow_le i)⟩
    have hψ_inj : Function.Injective ψ := by
      intro i j hij
      have hφeq := hφ.injective (congrArg Subtype.val hij)
      have hval : ((2 ^ i.1 : ℕ) : ℤ) = ((2 ^ j.1 : ℕ) : ℤ) := congrArg Subtype.val hφeq
      have hnat : 2 ^ i.1 = 2 ^ j.1 := Nat.cast_injective hval
      exact Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ 2) hnat)
    have hcardZ : r + 1 ≤ Nat.card Z := by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective ψ hψ_inj
    have hprod : Nat.card Z * Z.index = k := Z.card_mul_index.trans hG
    have hind_pos : 1 ≤ Z.index := by
      rcases eq_or_ne Z.index 0 with h0 | hne0
      · rw [h0, Nat.mul_zero] at hprod
        omega
      · omega
    have hind_lt : Z.index < 4 := by
      by_contra h4
      have h4le : 4 ≤ Z.index := by omega
      nlinarith
    have hqcard : Nat.card (G ⧸ Subgroup.center G) = Z.index := Z.index_eq_card.symm
    have : IsCyclic (G ⧸ Subgroup.center G) := by
      rcases (by omega : Z.index = 1 ∨ Z.index = 2 ∨ Z.index = 3) with h1 | h2 | h3
      · apply isCyclic_of_card_dvd_prime (p := 2)
        rw [hqcard, h1]
        decide
      · apply isCyclic_of_card_dvd_prime (p := 2)
        rw [hqcard, h2]
      · apply isCyclic_of_card_dvd_prime (p := 3)
        rw [hqcard, h3]
    exact isMulCommutative_of_isCyclic_quotient_center_self G

end Papers.arxiv_2610_12087
