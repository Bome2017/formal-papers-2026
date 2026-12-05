module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Ballal, Tushar Halder, "On Posets of
   Classes of Subgroups with Same Set of Orders of Elements", arXiv:2603.06179,
   https://arxiv.org/abs/2603.06179v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Hom.Basic
public import PaperLib.Order.Lattice.DivisorLattice
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

/-!
# Posets of Subgroup Order Classes, Divisor Lattices, and Heisenberg Bridge

This module establishes the foundational definitions and structural lemmas from Sections 1–2 of
Sachin Ballal and Tushar Halder, *On Posets of Classes of Subgroups with Same Set of Orders of
Elements* (`arXiv:2603.06179v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_06179.elemOrderSet`: the set `\pi_e(H)` of element orders of a subgroup
  `H ≤ G`, with API lemmas `elemOrderSet_def`, `mem_elemOrderSet_iff`, `one_mem_elemOrderSet`,
  `orderOf_mem_elemOrderSet`, `elemOrderSet_bot`, `elemOrderSet_mono`, `elemOrderSet_map_mulEquiv`,
  `elemOrderSet_map_coe_mulEquiv`, `elemOrderSet_zpowers_eq_divisors`,
  `exists_orderOf_eq_exponent_of_isPGroup`, and `elemOrderSet_eq_divisors_exponent_of_isPGroup`.
* `Papers.arxiv_2603_06179.orderClassSetoid` and `Papers.arxiv_2603_06179.OrderClassPoset`:
  the poset `\widetilde{\Pi}(G)` of subgroups modulo equality of `\pi_e`, ordered by inclusion of
  element-order sets, together with `BoundedOrder`, `Finite` (for finite `G`), `orderIsoOfMulEquiv`,
  and `orderIsoElemOrderSetRange`.
* `Papers.arxiv_2603_06179.DivisorLattice`: transparent alias of `Order.DivisorLattice`
  (`PaperLib.Order.Lattice.DivisorLattice`), the divisor lattice `T(n)` of positive divisors of
  `n : ℕ` ordered by divisibility, with `DistribLattice` and `BoundedOrder` (for `NeZero n`).
* `Papers.arxiv_2603_06179.heisenbergMulEquivUpperUnitriangular`: multiplicative isomorphism
  between `TauCeti.HeisenbergGroup R` and `TauCeti.upperUnitriangularGroup (Fin 3) R`.
* `Papers.arxiv_2603_06179.OrderClassPoset.lubTarget`,
  `Papers.arxiv_2603_06179.OrderClassPoset.glbTarget`,
  `Papers.arxiv_2603_06179.OrderClassPoset.isLUB_pair_iff_exists_elemOrderSet`,
  `Papers.arxiv_2603_06179.OrderClassPoset.exists_isLUB_pair_iff`,
  `Papers.arxiv_2603_06179.OrderClassPoset.isGLB_pair_iff_exists_elemOrderSet`, and
  `Papers.arxiv_2603_06179.OrderClassPoset.exists_isGLB_pair_iff`: characterization of binary
  joins and meets in `\widetilde{\Pi}(G)`.

## Source correspondence

* Section 1 (`\pi_e(H)`, `T(n)`, `\mathrm{Heis}(\mathbb{Z}_p)`): `elemOrderSet`,
  `DivisorLattice`, `heisenbergMulEquivUpperUnitriangular`.
* Section 2 (`\widetilde{\Pi}(G)` and Lemma 2.4): `orderClassSetoid`, `OrderClassPoset`,
  `OrderClassPoset.exists_isLUB_pair_iff`, `OrderClassPoset.exists_isGLB_pair_iff`.

## Formalization notes

* None in the definitions and Lemma 2.4 covered by this module (Lemma 2.4 holds for arbitrary
  groups without finiteness).
-/

public section

namespace Papers.arxiv_2603_06179

/-! ### 1. Element-order sets `elemOrderSet` -/

/-- The set `\pi_e(H)` of orders of elements of a subgroup `H ≤ G`. -/
@[expose]
def elemOrderSet {G : Type*} [Group G] (H : Subgroup G) : Set ℕ :=
  {m : ℕ | ∃ x ∈ H, orderOf x = m}

/-- Definitional unfolding of `elemOrderSet`. -/
theorem elemOrderSet_def {G : Type*} [Group G] (H : Subgroup G) :
    elemOrderSet H = {m : ℕ | ∃ x ∈ H, orderOf x = m} :=
  rfl

/-- Membership in `elemOrderSet H` means being the order of some element of `H`. -/
@[simp]
theorem mem_elemOrderSet_iff {G : Type*} [Group G] {H : Subgroup G} {m : ℕ} :
    m ∈ elemOrderSet H ↔ ∃ x ∈ H, orderOf x = m :=
  Iff.rfl

/-- Every subgroup contains an element of order `1`, so `1 ∈ elemOrderSet H`. -/
theorem one_mem_elemOrderSet {G : Type*} [Group G] (H : Subgroup G) :
    1 ∈ elemOrderSet H :=
  ⟨1, H.one_mem, orderOf_one⟩

/-- The order of any element `x ∈ H` belongs to `elemOrderSet H`. -/
theorem orderOf_mem_elemOrderSet {G : Type*} [Group G] {H : Subgroup G} {x : G} (hx : x ∈ H) :
    orderOf x ∈ elemOrderSet H :=
  ⟨x, hx, rfl⟩

/-- The trivial subgroup has element-order set `{1}`. -/
@[simp, grind =]
theorem elemOrderSet_bot {G : Type*} [Group G] :
    elemOrderSet (⊥ : Subgroup G) = {1} := by
  ext m
  simp only [mem_elemOrderSet_iff, Subgroup.mem_bot, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl, rfl⟩
    exact orderOf_one
  · rintro rfl
    exact ⟨1, rfl, orderOf_one⟩

/-- Element-order sets are monotone under subgroup inclusion. -/
@[gcongr]
theorem elemOrderSet_mono {G : Type*} [Group G] {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    elemOrderSet H₁ ⊆ elemOrderSet H₂ := by
  rintro m ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

/-- A group isomorphism preserves element-order sets of subgroups. -/
theorem elemOrderSet_map_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) :
    elemOrderSet (H.map e.toMonoidHom) = elemOrderSet H := by
  ext m
  simp only [mem_elemOrderSet_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (e.orderOf_eq x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, e.orderOf_eq x⟩

/-- Variant of `elemOrderSet_map_mulEquiv` using the coercion `(e : G₁ →* G₂)`. -/
@[simp]
theorem elemOrderSet_map_coe_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) :
    elemOrderSet (H.map (e : G₁ →* G₂)) = elemOrderSet H :=
  elemOrderSet_map_mulEquiv e H

/-- For an element `g` of finite order, the element-order set of `Subgroup.zpowers g` is the set
of positive divisors of `orderOf g`. -/
theorem elemOrderSet_zpowers_eq_divisors {G : Type*} [Group G] {g : G} (hg : IsOfFinOrder g) :
    elemOrderSet (Subgroup.zpowers g) = {d : ℕ | d ∈ (orderOf g).divisors} := by
  ext d
  simp only [mem_elemOrderSet_iff, Set.mem_ofPred_eq, Nat.mem_divisors]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨orderOf_dvd_of_mem_zpowers hx, hg.orderOf_pos.ne'⟩
  · rintro ⟨hd, _⟩
    refine ⟨g ^ (orderOf g / d), ?_, orderOf_pow_orderOf_div hg.orderOf_pos.ne' hd⟩
    exact Subgroup.npow_mem_zpowers g (orderOf g / d)

/-- Variant of `elemOrderSet_zpowers_eq_divisors` taking `0 < orderOf g` as hypothesis. -/
theorem elemOrderSet_zpowers_eq_divisors_of_pos {G : Type*} [Group G] {g : G}
    (hg : 0 < orderOf g) :
    elemOrderSet (Subgroup.zpowers g) = {d : ℕ | d ∈ (orderOf g).divisors} :=
  elemOrderSet_zpowers_eq_divisors (orderOf_pos_iff.mp hg)

/-- A finite `p`-group contains an element whose order equals the exponent of the group. -/
theorem exists_orderOf_eq_exponent_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) : ∃ g : G, orderOf g = Monoid.exponent G := by
  have hPrime : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hG.exists_exponent_eq_pow
  obtain ⟨g, hg⟩ := hp.exists_orderOf_eq_pow_factorization_exponent G
  refine ⟨g, ?_⟩
  rw [hg, hk, hp.factorization_pow, Finsupp.single_eq_same]

/-- The element-order set of a finite `p`-subgroup `H ≤ G` equals the set of positive divisors
of `Monoid.exponent H`. -/
theorem elemOrderSet_eq_divisors_exponent_of_isPGroup {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) {H : Subgroup G} [Finite H] (hH : IsPGroup p H) :
    elemOrderSet H = {d : ℕ | d ∈ (Monoid.exponent H).divisors} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro m ⟨x, hx, rfl⟩
    refine Set.mem_ofPred_eq.mpr (Nat.mem_divisors.mpr ⟨?_, Monoid.exponent_ne_zero_of_finite⟩)
    rw [← Subgroup.orderOf_mk x hx]
    exact Monoid.order_dvd_exponent (⟨x, hx⟩ : H)
  · obtain ⟨g, hg⟩ := exists_orderOf_eq_exponent_of_isPGroup hp hH
    have hle : Subgroup.zpowers (g : G) ≤ H := Subgroup.zpowers_le.mpr g.2
    have hfin : IsOfFinOrder (g : G) := by
      rw [← orderOf_pos_iff, Subgroup.orderOf_coe, hg]
      exact Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
    intro d hd
    apply elemOrderSet_mono hle
    rw [elemOrderSet_zpowers_eq_divisors hfin, Subgroup.orderOf_coe, hg]
    exact hd

/-! ### 2. The Poset `OrderClassPoset` of Subgroup Order Classes -/

/-- Equivalence relation on subgroups of `G` given by equality of element-order sets. -/
@[expose]
def orderClassSetoid (G : Type*) [Group G] : Setoid (Subgroup G) where
  r H₁ H₂ := elemOrderSet H₁ = elemOrderSet H₂
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Definitional characterization of equivalence in `orderClassSetoid G`. -/
theorem orderClassSetoid_r {G : Type*} [Group G] (H₁ H₂ : Subgroup G) :
    (orderClassSetoid G).r H₁ H₂ ↔ elemOrderSet H₁ = elemOrderSet H₂ :=
  Iff.rfl

/-- The poset `\widetilde{\Pi}(G)` of equivalence classes of subgroups of `G` having the same
set of element orders. -/
@[expose]
def OrderClassPoset (G : Type*) [Group G] : Type _ :=
  Quotient (orderClassSetoid G)

namespace OrderClassPoset

/-- The order class `[H]` of a subgroup `H ≤ G` in `OrderClassPoset G`. -/
@[expose]
def mk {G : Type*} [Group G] (H : Subgroup G) : OrderClassPoset G :=
  Quotient.mk (orderClassSetoid G) H

/-- Definitional unfolding of `OrderClassPoset.mk`. -/
theorem mk_def {G : Type*} [Group G] (H : Subgroup G) :
    mk H = Quotient.mk (orderClassSetoid G) H :=
  rfl

/-- Eliminator for `OrderClassPoset G` reducing goals to representative subgroups `mk H`. -/
theorem ind {G : Type*} [Group G] {motive : OrderClassPoset G → Prop}
    (mk : ∀ H : Subgroup G, motive (OrderClassPoset.mk H)) : ∀ c, motive c :=
  Quotient.ind mk

/-- Two order classes are equal if and only if their representative subgroups have the same
element-order set. -/
@[simp, grind =]
theorem mk_eq_mk_iff {G : Type*} [Group G] {H₁ H₂ : Subgroup G} :
    mk H₁ = mk H₂ ↔ elemOrderSet H₁ = elemOrderSet H₂ :=
  Quotient.eq (r := orderClassSetoid G)

instance instPartialOrder (G : Type*) [Group G] : PartialOrder (OrderClassPoset G) where
  le := Quotient.lift₂ (fun H₁ H₂ => elemOrderSet H₁ ⊆ elemOrderSet H₂) fun _ _ _ _ h₁ h₂ =>
    propext (by rw [h₁, h₂])
  le_refl c := by
    induction c using OrderClassPoset.ind with
    | mk H => exact Set.Subset.rfl
  le_trans a b c := by
    induction a using OrderClassPoset.ind with
    | mk H₁ =>
      induction b using OrderClassPoset.ind with
      | mk H₂ =>
        induction c using OrderClassPoset.ind with
        | mk H₃ => exact Set.Subset.trans
  le_antisymm a b hab hba := by
    induction a using OrderClassPoset.ind with
    | mk H₁ =>
      induction b using OrderClassPoset.ind with
      | mk H₂ => exact Quotient.sound (Set.Subset.antisymm hab hba)

/-- Ordering in `OrderClassPoset G` is inclusion of element-order sets. -/
@[simp, grind =]
theorem mk_le_mk_iff {G : Type*} [Group G] {H₁ H₂ : Subgroup G} :
    mk H₁ ≤ mk H₂ ↔ elemOrderSet H₁ ⊆ elemOrderSet H₂ :=
  Iff.rfl

/-- Strict ordering in `OrderClassPoset G` is strict inclusion of element-order sets. -/
theorem mk_lt_mk_iff {G : Type*} [Group G] {H₁ H₂ : Subgroup G} :
    mk H₁ < mk H₂ ↔ elemOrderSet H₁ ⊂ elemOrderSet H₂ :=
  Iff.rfl

instance instBoundedOrder (G : Type*) [Group G] : BoundedOrder (OrderClassPoset G) where
  top := mk ⊤
  le_top c := by
    induction c using OrderClassPoset.ind with
    | mk H => exact elemOrderSet_mono le_top
  bot := mk ⊥
  bot_le c := by
    induction c using OrderClassPoset.ind with
    | mk H =>
      rw [mk_le_mk_iff, elemOrderSet_bot]
      exact Set.singleton_subset_iff.mpr (one_mem_elemOrderSet H)

/-- The bottom element of `OrderClassPoset G` is the class of `⊥`. -/
@[simp]
theorem bot_eq {G : Type*} [Group G] : (⊥ : OrderClassPoset G) = mk ⊥ :=
  rfl

/-- The top element of `OrderClassPoset G` is the class of `⊤`. -/
@[simp]
theorem top_eq {G : Type*} [Group G] : (⊤ : OrderClassPoset G) = mk ⊤ :=
  rfl

instance instFinite (G : Type*) [Group G] [Finite G] : Finite (OrderClassPoset G) := by
  have hSub : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  exact Finite.of_surjective (mk (G := G)) Quotient.exists_rep

/-- A group isomorphism `G₁ ≃* G₂` induces an order isomorphism
`OrderClassPoset G₁ ≃o OrderClassPoset G₂`. -/
@[expose]
def orderIsoOfMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    OrderClassPoset G₁ ≃o OrderClassPoset G₂ where
  toFun := Quotient.lift (fun H => mk (H.map e.toMonoidHom)) fun H₁ H₂ h => by
    apply Quotient.sound
    change elemOrderSet (H₁.map e.toMonoidHom) = elemOrderSet (H₂.map e.toMonoidHom)
    rw [elemOrderSet_map_mulEquiv, elemOrderSet_map_mulEquiv]
    exact h
  invFun := Quotient.lift (fun K => mk (K.map e.symm.toMonoidHom)) fun K₁ K₂ h => by
    apply Quotient.sound
    change elemOrderSet (K₁.map e.symm.toMonoidHom) = elemOrderSet (K₂.map e.symm.toMonoidHom)
    rw [elemOrderSet_map_mulEquiv, elemOrderSet_map_mulEquiv]
    exact h
  left_inv c := by
    induction c using OrderClassPoset.ind with
    | mk H =>
      change mk ((H.map e.toMonoidHom).map e.symm.toMonoidHom) = mk H
      rw [mk_eq_mk_iff, elemOrderSet_map_mulEquiv, elemOrderSet_map_mulEquiv]
  right_inv c := by
    induction c using OrderClassPoset.ind with
    | mk K =>
      change mk ((K.map e.symm.toMonoidHom).map e.toMonoidHom) = mk K
      rw [mk_eq_mk_iff, elemOrderSet_map_mulEquiv, elemOrderSet_map_mulEquiv]
  map_rel_iff' {a b} := by
    induction a using OrderClassPoset.ind with
    | mk H₁ =>
      induction b using OrderClassPoset.ind with
      | mk H₂ =>
        change mk (H₁.map e.toMonoidHom) ≤ mk (H₂.map e.toMonoidHom) ↔ mk H₁ ≤ mk H₂
        rw [mk_le_mk_iff, mk_le_mk_iff, elemOrderSet_map_mulEquiv, elemOrderSet_map_mulEquiv]

/-- Forward action of `orderIsoOfMulEquiv` on classes `mk H`. -/
@[simp, grind =]
theorem orderIsoOfMulEquiv_mk {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : Subgroup G₁) :
    orderIsoOfMulEquiv e (mk H) = mk (H.map e.toMonoidHom) :=
  rfl

/-- Inverse action of `orderIsoOfMulEquiv` on classes `mk K`. -/
@[simp, grind =]
theorem orderIsoOfMulEquiv_symm_mk {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (K : Subgroup G₂) :
    (orderIsoOfMulEquiv e).symm (mk K) = mk (K.map e.symm.toMonoidHom) :=
  rfl

/-- `OrderClassPoset G` is order-isomorphic to the range of `elemOrderSet` ordered by `⊆`. -/
@[expose]
noncomputable def orderIsoElemOrderSetRange (G : Type*) [Group G] :
    OrderClassPoset G ≃o Set.range (elemOrderSet (G := G)) where
  toFun := Quotient.lift (fun H => ⟨elemOrderSet H, H, rfl⟩) fun _ _ h => Subtype.ext h
  invFun s := mk s.2.choose
  left_inv c := by
    induction c using OrderClassPoset.ind with
    | mk H =>
      change mk (⟨H, rfl⟩ : ∃ K : Subgroup G, elemOrderSet K = elemOrderSet H).choose = mk H
      rw [mk_eq_mk_iff]
      exact (⟨H, rfl⟩ : ∃ K : Subgroup G, elemOrderSet K = elemOrderSet H).choose_spec
  right_inv s := by
    refine Subtype.ext ?_
    exact s.2.choose_spec
  map_rel_iff' {a b} := by
    induction a using OrderClassPoset.ind with
    | mk H₁ =>
      induction b using OrderClassPoset.ind with
      | mk H₂ => exact Iff.rfl

/-- Evaluation of `orderIsoElemOrderSetRange` on `mk H` gives `elemOrderSet H`. -/
@[simp, grind =]
theorem coe_orderIsoElemOrderSetRange_mk {G : Type*} [Group G] (H : Subgroup G) :
    (orderIsoElemOrderSetRange G (mk H) : Set ℕ) = elemOrderSet H :=
  rfl

end OrderClassPoset

/-! ### 3. The Divisor Lattice `DivisorLattice` -/

/-- The lattice `T(n)` of positive divisors of `n : ℕ` ordered by divisibility, recalled from
`Order.DivisorLattice`. -/
abbrev DivisorLattice : ℕ → Type :=
  PaperLib.Order.DivisorLattice

namespace DivisorLattice

/-- Extensionality for elements of `DivisorLattice n`. -/
theorem ext {n : ℕ} {a b : DivisorLattice n} (h : a.1 = b.1) : a = b :=
  PaperLib.Order.DivisorLattice.ext h

/-- The cardinality of `DivisorLattice n` is `(n.divisors).card`. -/
theorem card_eq (n : ℕ) : Fintype.card (DivisorLattice n) = n.divisors.card :=
  PaperLib.Order.DivisorLattice.card_eq n

/-- Ordering in `DivisorLattice n` is divisibility in `ℕ`. -/
theorem le_def {n : ℕ} {a b : DivisorLattice n} : a ≤ b ↔ a.1 ∣ b.1 :=
  PaperLib.Order.DivisorLattice.le_def

/-- Join in `DivisorLattice n` computes `Nat.lcm`. -/
theorem sup_val {n : ℕ} (a b : DivisorLattice n) : (a ⊔ b).1 = Nat.lcm a.1 b.1 :=
  PaperLib.Order.DivisorLattice.sup_val a b

/-- Meet in `DivisorLattice n` computes `Nat.gcd`. -/
theorem inf_val {n : ℕ} (a b : DivisorLattice n) : (a ⊓ b).1 = Nat.gcd a.1 b.1 :=
  PaperLib.Order.DivisorLattice.inf_val a b

/-- The bottom element of `DivisorLattice n` is `1` when `NeZero n`. -/
theorem bot_val (n : ℕ) [NeZero n] : (⊥ : DivisorLattice n).1 = 1 :=
  PaperLib.Order.DivisorLattice.bot_val n

/-- The top element of `DivisorLattice n` is `n` when `NeZero n`. -/
theorem top_val (n : ℕ) [NeZero n] : (⊤ : DivisorLattice n).1 = n :=
  PaperLib.Order.DivisorLattice.top_val n

end DivisorLattice

/-! ### 4. Heisenberg Group and Upper-Unitriangular `3 × 3` Matrices -/

/-- The canonical group isomorphism between `TauCeti.HeisenbergGroup R` and the group
`TauCeti.upperUnitriangularGroup (Fin 3) R` of upper-unitriangular `3 × 3` matrices over `R`,
induced by `TauCeti.HeisenbergGroup.toMatrix`. -/
@[expose]
def heisenbergMulEquivUpperUnitriangular (R : Type*) [Ring R] :
    TauCeti.HeisenbergGroup R ≃* TauCeti.upperUnitriangularGroup (Fin 3) R where
  toFun a :=
    ⟨⟨a.toMatrix, a⁻¹.toMatrix,
      by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩,
      by
        rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · fin_cases i <;> fin_cases j <;> simp_all [TauCeti.HeisenbergGroup.toMatrix_apply]
        · fin_cases i <;> simp [TauCeti.HeisenbergGroup.toMatrix_apply]⟩
  invFun g :=
    let M : Matrix (Fin 3) (Fin 3) R := (g : GL (Fin 3) R)
    ⟨M 0 1, M 1 2, M 0 2⟩
  left_inv a := by
    ext <;> simp [TauCeti.HeisenbergGroup.toMatrix_apply]
  right_inv g := by
    apply TauCeti.UpperUnitriangularGroup.ext
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [TauCeti.HeisenbergGroup.toMatrix_apply]
  map_mul' a b := by
    apply Subtype.ext
    apply Units.ext
    exact TauCeti.HeisenbergGroup.toMatrix.map_mul a b

/-- The underlying `3 × 3` matrix of `heisenbergMulEquivUpperUnitriangular R a` is
`a.toMatrix`. -/
@[simp, grind =]
theorem heisenbergMulEquivUpperUnitriangular_coe_matrix (R : Type*) [Ring R]
    (a : TauCeti.HeisenbergGroup R) :
    ((heisenbergMulEquivUpperUnitriangular R a : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      a.toMatrix :=
  rfl

/-- Inverse evaluation of `heisenbergMulEquivUpperUnitriangular R` extracts the superdiagonal
coordinates `(M 0 1, M 1 2, M 0 2)`. -/
@[simp, grind =]
theorem heisenbergMulEquivUpperUnitriangular_symm_apply (R : Type*) [Ring R]
    (g : TauCeti.upperUnitriangularGroup (Fin 3) R) :
    (heisenbergMulEquivUpperUnitriangular R).symm g =
      ⟨((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 1,
       ((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 1 2,
       ((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 2⟩ :=
  rfl

/-! ### 5. Characterization of Binary Joins and Meets in `OrderClassPoset` -/

namespace OrderClassPoset

/-- The intersection `X` of `elemOrderSet L` over all subgroups `L ≤ G` whose element-order set
contains both `elemOrderSet H` and `elemOrderSet K`. -/
@[expose]
def lubTarget {G : Type*} [Group G] (H K : Subgroup G) : Set ℕ :=
  ⋂ L ∈ {L : Subgroup G | elemOrderSet H ⊆ elemOrderSet L ∧ elemOrderSet K ⊆ elemOrderSet L},
    elemOrderSet L

/-- Definitional unfolding of `OrderClassPoset.lubTarget`. -/
theorem lubTarget_def {G : Type*} [Group G] (H K : Subgroup G) :
    lubTarget H K =
      ⋂ L ∈ {L : Subgroup G | elemOrderSet H ⊆ elemOrderSet L ∧ elemOrderSet K ⊆ elemOrderSet L},
        elemOrderSet L :=
  rfl

/-- Membership characterization for `OrderClassPoset.lubTarget`. -/
@[simp]
theorem mem_lubTarget_iff {G : Type*} [Group G] {H K : Subgroup G} {m : ℕ} :
    m ∈ lubTarget H K ↔
      ∀ L : Subgroup G, elemOrderSet H ⊆ elemOrderSet L → elemOrderSet K ⊆ elemOrderSet L →
        m ∈ elemOrderSet L := by
  simp [lubTarget_def]

/-- The union `Y` of `elemOrderSet L` over all subgroups `L ≤ G` whose element-order set is
contained in both `elemOrderSet H` and `elemOrderSet K`. -/
@[expose]
def glbTarget {G : Type*} [Group G] (H K : Subgroup G) : Set ℕ :=
  ⋃ L ∈ {L : Subgroup G | elemOrderSet L ⊆ elemOrderSet H ∧ elemOrderSet L ⊆ elemOrderSet K},
    elemOrderSet L

/-- Definitional unfolding of `OrderClassPoset.glbTarget`. -/
theorem glbTarget_def {G : Type*} [Group G] (H K : Subgroup G) :
    glbTarget H K =
      ⋃ L ∈ {L : Subgroup G | elemOrderSet L ⊆ elemOrderSet H ∧ elemOrderSet L ⊆ elemOrderSet K},
        elemOrderSet L :=
  rfl

/-- Membership characterization for `OrderClassPoset.glbTarget`. -/
@[simp]
theorem mem_glbTarget_iff {G : Type*} [Group G] {H K : Subgroup G} {m : ℕ} :
    m ∈ glbTarget H K ↔
      ∃ L : Subgroup G, elemOrderSet L ⊆ elemOrderSet H ∧ elemOrderSet L ⊆ elemOrderSet K ∧
        m ∈ elemOrderSet L := by
  simp [glbTarget_def, and_assoc]

/-- A subgroup class `mk L'` is a least upper bound of `{mk H, mk K}` in `OrderClassPoset G`
if and only if `elemOrderSet L' = lubTarget H K`. -/
theorem isLUB_pair_mk_iff {G : Type*} [Group G] (H K L' : Subgroup G) :
    IsLUB ({mk H, mk K} : Set (OrderClassPoset G)) (mk L') ↔
      elemOrderSet L' = lubTarget H K := by
  constructor
  · rintro ⟨hup, hleast⟩
    have hH : elemOrderSet H ⊆ elemOrderSet L' := hup (Set.mem_insert _ _)
    have hK : elemOrderSet K ⊆ elemOrderSet L' :=
      hup (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine Set.Subset.antisymm (fun m hm => mem_lubTarget_iff.mpr fun L hHL hKL => ?_) ?_
    · have hLu : mk L ∈ upperBounds ({mk H, mk K} : Set (OrderClassPoset G)) := by
        intro x hx
        rcases hx with rfl | rfl <;> exact mk_le_mk_iff.mpr (by assumption)
      exact (mk_le_mk_iff.mp (hleast hLu)) hm
    · intro m hm
      exact mem_lubTarget_iff.mp hm L' hH hK
  · intro hL'
    refine ⟨fun x hx => ?_, fun u hu => ?_⟩
    · rcases hx with rfl | rfl
      · rw [mk_le_mk_iff, hL']
        exact fun m hm => mem_lubTarget_iff.mpr fun L hHL _ => hHL hm
      · rw [mk_le_mk_iff, hL']
        exact fun m hm => mem_lubTarget_iff.mpr fun L _ hKL => hKL hm
    · induction u using OrderClassPoset.ind with
      | mk L =>
        have hH : elemOrderSet H ⊆ elemOrderSet L := hu (Set.mem_insert _ _)
        have hK : elemOrderSet K ⊆ elemOrderSet L :=
          hu (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rw [mk_le_mk_iff, hL']
        exact fun m hm => mem_lubTarget_iff.mp hm L hH hK

/-- An element `c : OrderClassPoset G` is a least upper bound of `{mk H, mk K}` if and only if
`c = mk L'` for some subgroup `L' ≤ G` satisfying `elemOrderSet L' = lubTarget H K`. -/
theorem isLUB_pair_iff_exists_elemOrderSet {G : Type*} [Group G]
    (H K : Subgroup G) (c : OrderClassPoset G) :
    IsLUB ({mk H, mk K} : Set (OrderClassPoset G)) c ↔
      ∃ L' : Subgroup G, c = mk L' ∧ elemOrderSet L' = lubTarget H K := by
  induction c using OrderClassPoset.ind with
  | mk L =>
    constructor
    · intro hc
      exact ⟨L, rfl, (isLUB_pair_mk_iff H K L).mp hc⟩
    · rintro ⟨L', hEq, hL'⟩
      rw [hEq]
      exact (isLUB_pair_mk_iff H K L').mpr hL'

/-- The pair `{mk H, mk K}` has a least upper bound in `OrderClassPoset G` if and only if
there exists a subgroup `L' ≤ G` with `elemOrderSet L' = lubTarget H K`. -/
theorem exists_isLUB_pair_iff {G : Type*} [Group G] (H K : Subgroup G) :
    (∃ c : OrderClassPoset G, IsLUB ({mk H, mk K} : Set (OrderClassPoset G)) c) ↔
      ∃ L' : Subgroup G, elemOrderSet L' = lubTarget H K := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨L', _, hL'⟩ := (isLUB_pair_iff_exists_elemOrderSet H K c).mp hc
    exact ⟨L', hL'⟩
  · rintro ⟨L', hL'⟩
    exact ⟨mk L', (isLUB_pair_mk_iff H K L').mpr hL'⟩

/-- A subgroup class `mk L''` is a greatest lower bound of `{mk H, mk K}` in `OrderClassPoset G`
if and only if `elemOrderSet L'' = glbTarget H K`. -/
theorem isGLB_pair_mk_iff {G : Type*} [Group G] (H K L'' : Subgroup G) :
    IsGLB ({mk H, mk K} : Set (OrderClassPoset G)) (mk L'') ↔
      elemOrderSet L'' = glbTarget H K := by
  constructor
  · rintro ⟨hlow, hgreat⟩
    have hH : elemOrderSet L'' ⊆ elemOrderSet H := hlow (Set.mem_insert _ _)
    have hK : elemOrderSet L'' ⊆ elemOrderSet K :=
      hlow (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine Set.Subset.antisymm (fun m hm => mem_glbTarget_iff.mpr ⟨L'', hH, hK, hm⟩) ?_
    · intro m hm
      obtain ⟨L, hLH, hLK, hmL⟩ := mem_glbTarget_iff.mp hm
      have hLl : mk L ∈ lowerBounds ({mk H, mk K} : Set (OrderClassPoset G)) := by
        intro x hx
        rcases hx with rfl | rfl <;> exact mk_le_mk_iff.mpr (by assumption)
      exact (mk_le_mk_iff.mp (hgreat hLl)) hmL
  · intro hL''
    refine ⟨fun x hx => ?_, fun l hl => ?_⟩
    · rcases hx with rfl | rfl
      · rw [mk_le_mk_iff, hL'']
        intro m hm
        obtain ⟨L, hLH, _, hmL⟩ := mem_glbTarget_iff.mp hm
        exact hLH hmL
      · rw [mk_le_mk_iff, hL'']
        intro m hm
        obtain ⟨L, _, hLK, hmL⟩ := mem_glbTarget_iff.mp hm
        exact hLK hmL
    · induction l using OrderClassPoset.ind with
      | mk L =>
        have hH : elemOrderSet L ⊆ elemOrderSet H := hl (Set.mem_insert _ _)
        have hK : elemOrderSet L ⊆ elemOrderSet K :=
          hl (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rw [mk_le_mk_iff, hL'']
        exact fun m hm => mem_glbTarget_iff.mpr ⟨L, hH, hK, hm⟩

/-- An element `c : OrderClassPoset G` is a greatest lower bound of `{mk H, mk K}` if and only
if `c = mk L''` for some subgroup `L'' ≤ G` satisfying `elemOrderSet L'' = glbTarget H K`. -/
theorem isGLB_pair_iff_exists_elemOrderSet {G : Type*} [Group G]
    (H K : Subgroup G) (c : OrderClassPoset G) :
    IsGLB ({mk H, mk K} : Set (OrderClassPoset G)) c ↔
      ∃ L'' : Subgroup G, c = mk L'' ∧ elemOrderSet L'' = glbTarget H K := by
  induction c using OrderClassPoset.ind with
  | mk L =>
    constructor
    · intro hc
      exact ⟨L, rfl, (isGLB_pair_mk_iff H K L).mp hc⟩
    · rintro ⟨L'', hEq, hL''⟩
      rw [hEq]
      exact (isGLB_pair_mk_iff H K L'').mpr hL''

/-- The pair `{mk H, mk K}` has a greatest lower bound in `OrderClassPoset G` if and only if
there exists a subgroup `L'' ≤ G` with `elemOrderSet L'' = glbTarget H K`. -/
theorem exists_isGLB_pair_iff {G : Type*} [Group G] (H K : Subgroup G) :
    (∃ c : OrderClassPoset G, IsGLB ({mk H, mk K} : Set (OrderClassPoset G)) c) ↔
      ∃ L'' : Subgroup G, elemOrderSet L'' = glbTarget H K := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨L'', _, hL''⟩ := (isGLB_pair_iff_exists_elemOrderSet H K c).mp hc
    exact ⟨L'', hL''⟩
  · rintro ⟨L'', hL''⟩
    exact ⟨mk L'', (isGLB_pair_mk_iff H K L'').mpr hL''⟩

end OrderClassPoset

end Papers.arxiv_2603_06179
