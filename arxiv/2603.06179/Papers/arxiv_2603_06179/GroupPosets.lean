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

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Order.Preorder.Chain
public import Papers.arxiv_2603_06179.Defs

import PaperLib.GroupTheory.SpecificGroups.PrimeCube
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.ExponentPrime
import TauCeti.GroupTheory.PGroup

/-!
# Order-Class Posets of $p$-Groups, Exponent-$p$ Groups, and Cyclic Groups

Formalization of the general group-theoretic results in Section 2 of Sachin Ballal and Tushar
Halder, *On Posets of Classes of Subgroups with Same Set of Orders of Elements*
(`arXiv:2603.06179v1`), under standard Lean axioms.

## Main declarations

* Theorem 2.1 (`isTotal_orderClassPoset_iff_exists_prime_isPGroup`,
  `isChain_univ_orderClassPoset_iff_exists_prime_isPGroup`, `orderIsoFinOfIsPGroupExponentPow`,
  `nonempty_orderIsoFin_of_isPGroup_exponent_pow`,
  `natCard_orderClassPoset_of_isPGroup_exponent_pow`): finite `p`-group chain characterization and
  explicit isomorphism `OrderClassPoset G ≃o Fin (n + 1)` when `Monoid.exponent G = p ^ n`.
* Corollary 2.1.1 (`isPGroup_of_orderIso_orderClassPoset`, `corollary_isPGroup_orderIso`,
  `exponent_eq_of_orderIso_isPGroup_same_prime`): invariance of prime-power structure and exponent
  degree `n` under `OrderClassPoset G₁ ≃o OrderClassPoset G₂`.
* Theorem 2.2 (`orderClassPoset_orderIso_fin_two_iff`,
  `nontrivial_elementaryAbelian_iff_exists_mulEquiv_zmod_pi`,
  `exists_subgroup_mulEquiv_heisenberg_of_exponent_eq_prime`,
  `orderClassPoset_orderIso_fin_two_iff_classification`,
  `orderClassPoset_orderIso_fin_two_iff_classification_mulEquiv`,
  `orderClassPoset_orderIso_fin_two_iff_classification_upperUnitriangular`): classification of
  finite groups with `OrderClassPoset G ≃o Fin 2`.
* Theorem 2.3 (`subgroupOrderIsoOrderClassPosetOfIsCyclic`,
  `orderClassPosetOrderIsoDivisorLatticeOfIsCyclic`, `orderClassPosetDistribLatticeOfIsCyclic`,
  `orderClassPosetLatticeOfIsCyclic`, `subgroupOrderIsoOrderClassPosetZMod`,
  `orderClassPosetOrderIsoSubgroupZMod`, `addSubgroupOrderIsoOrderClassPosetZMod`,
  `orderClassPosetOrderIsoDivisorLatticeZMod`, `orderClassPosetDistribLatticeZMod`,
  `orderClassPosetLatticeZMod`, `nonempty_lattice_orderClassPoset_zmod`): order isomorphisms and
  distributive lattice structures for finite cyclic groups and `Multiplicative (ZMod n)`.

## Formalization notes

* Corollary 2.1.1 (`paper2.tex`, line 101): `OrderClassPoset G₁ ≃o OrderClassPoset G₂` for a
  `p`-group `G₁` implies `G₂` is a `q`-group with `\exp(G_1) = p^n` and `\exp(G_2) = q^n`
  (`corollary_isPGroup_orderIso`), not necessarily `q = p`; counterexamples live in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2603_06179

open scoped commutatorElement

/-! ### 1. Chains, Finite `p`-Groups, and Poset Isomorphisms -/

private lemma exists_distinct_prime_orderOf_of_not_isPGroup {G : Type*} [Group G] [Finite G]
    (h : ¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p G) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      (∃ a : G, orderOf a = p) ∧ (∃ b : G, orderOf b = q) := by
  have hne_one : Nat.card G ≠ 1 := by
    intro hcard
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
    exact h ⟨2, Nat.prime_two, IsPGroup.of_subsingleton 2 G⟩
  have hlt : 1 < Nat.card G := Nat.lt_of_le_of_ne Nat.card_pos hne_one.symm
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hlt.ne'
  have hnotp : ¬ IsPGroup p G := fun hG ↦ h ⟨p, hp, hG⟩
  rw [isPGroup_iff_primeFactors_card_subset hp.ne_zero, hp.primeFactors,
    Finset.not_subset] at hnotp
  obtain ⟨q, hqmem, hqne⟩ := hnotp
  obtain ⟨hq, hqdvd, -⟩ := Nat.mem_primeFactors.mp hqmem
  rw [Finset.mem_singleton] at hqne
  refine ⟨p, q, hp, hq, fun hpq ↦ hqne hpq.symm, ?_, ?_⟩
  · have _ : Fact p.Prime := ⟨hp⟩
    exact exists_prime_orderOf_dvd_card' p hpdvd
  · have _ : Fact q.Prime := ⟨hq⟩
    exact exists_prime_orderOf_dvd_card' q hqdvd

private lemma not_le_zpowers_of_distinct_prime_orderOf {G : Type*} [Group G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {a b : G} (ha : orderOf a = p) (hb : orderOf b = q) :
    ¬ (OrderClassPoset.mk (Subgroup.zpowers a) ≤ OrderClassPoset.mk (Subgroup.zpowers b)) := by
  intro hle
  rw [OrderClassPoset.mk_le_mk_iff] at hle
  have hmem : p ∈ elemOrderSet (Subgroup.zpowers b) :=
    hle (ha ▸ orderOf_mem_elemOrderSet (Subgroup.mem_zpowers a))
  obtain ⟨x, hx, hxp⟩ := mem_elemOrderSet_iff.mp hmem
  have hdvd : p ∣ q := hxp ▸ hb ▸ orderOf_dvd_of_mem_zpowers hx
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd)

private lemma sSup_elemOrderSet_eq_exponent_of_isPGroup {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (H : Subgroup G) :
    sSup (elemOrderSet H) = Monoid.exponent H := by
  have hH : IsPGroup p H := hG.to_subgroup H
  obtain ⟨g, hg⟩ := exists_orderOf_eq_exponent_of_isPGroup hp hH
  have hmem : Monoid.exponent H ∈ elemOrderSet H :=
    mem_elemOrderSet_iff.mpr ⟨g.1, g.2, by rw [Subgroup.orderOf_coe g, hg]⟩
  have hle : ∀ d ∈ elemOrderSet H, d ≤ Monoid.exponent H := by
    intro d hd
    rw [elemOrderSet_eq_divisors_exponent_of_isPGroup hp hH, Set.mem_ofPred_eq,
      Nat.mem_divisors] at hd
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1
  exact le_antisymm (csSup_le ⟨Monoid.exponent H, hmem⟩ hle) (le_csSup ⟨Monoid.exponent H,
    hle⟩ hmem)

private lemma elemOrderSet_zpowers_pow_of_orderOf_eq_pow {G : Type*} [Group G]
    {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) {g : G} (hg : orderOf g = p ^ n) :
    orderOf (g ^ (p ^ (n - k))) = p ^ k ∧
      elemOrderSet (Subgroup.zpowers (g ^ (p ^ (n - k)))) =
        {d : ℕ | d ∈ (p ^ k).divisors} := by
  have hord_ne : orderOf g ≠ 0 := hg ▸ (pow_pos hp.pos n).ne'
  have hdvd : p ^ k ∣ orderOf g := hg ▸ pow_dvd_pow p hkn
  have hdiv : orderOf g / (p ^ k) = p ^ (n - k) := by rw [hg, Nat.pow_div hkn hp.pos]
  have hord : orderOf (g ^ (p ^ (n - k))) = p ^ k := by
    rw [← hdiv]
    exact orderOf_pow_orderOf_div hord_ne hdvd
  refine ⟨hord, ?_⟩
  rw [elemOrderSet_zpowers_eq_divisors_of_pos (hord ▸ pow_pos hp.pos k), hord]

private lemma exponent_subgroup_eq_pow_of_isPGroup {G : Type*} [Group G]
    {p n : ℕ} (hp : p.Prime) (hexp : Monoid.exponent G = p ^ n) (H : Subgroup G) :
    ∃ k ≤ n, Monoid.exponent H = p ^ k := by
  have hdvd : Monoid.exponent H ∣ p ^ n := by
    rw [← hexp, ← Subgroup.exponent_toSubmonoid H]
    exact Monoid.exponent_submonoid_dvd H.toSubmonoid
  exact (Nat.dvd_prime_pow hp).mp hdvd

private lemma factorization_sSup_orderIsoElemOrderSetRange_mk {G : Type*} [Group G] [Finite G]
    {p k : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {H : Subgroup G}
    (hk : Monoid.exponent H = p ^ k) :
    (sSup (OrderClassPoset.orderIsoElemOrderSetRange G
      (OrderClassPoset.mk H) : Set ℕ)).factorization p = k := by
  rw [OrderClassPoset.coe_orderIsoElemOrderSetRange_mk,
    sSup_elemOrderSet_eq_exponent_of_isPGroup hp hG H, hk,
    hp.factorization_pow, Finsupp.single_eq_same]

/-- A finite group `G` has a totally ordered `OrderClassPoset G` if and only if `G` is a
`p`-group for some prime `p`. -/
theorem isTotal_orderClassPoset_iff_exists_prime_isPGroup (G : Type*) [Group G] [Finite G] :
    Std.Total (α := OrderClassPoset G) (· ≤ ·) ↔ ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  constructor
  · intro htot
    by_contra hnot
    obtain ⟨p, q, hp, hq, hpq, ⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      exists_distinct_prime_orderOf_of_not_isPGroup hnot
    exact (htot.total (OrderClassPoset.mk (Subgroup.zpowers a))
      (OrderClassPoset.mk (Subgroup.zpowers b))).elim
      (not_le_zpowers_of_distinct_prime_orderOf hp hq hpq ha hb)
      (not_le_zpowers_of_distinct_prime_orderOf hq hp hpq.symm hb ha)
  · rintro ⟨p, hp, hG⟩
    refine ⟨fun c₁ c₂ ↦ ?_⟩
    induction c₁ using OrderClassPoset.ind with
    | mk H₁ =>
      induction c₂ using OrderClassPoset.ind with
      | mk H₂ =>
        have hPrime : Fact p.Prime := ⟨hp⟩
        have hH₁ : IsPGroup p H₁ := hG.to_subgroup H₁
        have hH₂ : IsPGroup p H₂ := hG.to_subgroup H₂
        obtain ⟨m₁, hm₁⟩ := hH₁.exists_exponent_eq_pow
        obtain ⟨m₂, hm₂⟩ := hH₂.exists_exponent_eq_pow
        rw [OrderClassPoset.mk_le_mk_iff, OrderClassPoset.mk_le_mk_iff,
          elemOrderSet_eq_divisors_exponent_of_isPGroup hp hH₁,
          elemOrderSet_eq_divisors_exponent_of_isPGroup hp hH₂, hm₁, hm₂]
        rcases le_total m₁ m₂ with hm | hm
        · exact Or.inl fun d hd ↦
            Nat.divisors_subset_of_dvd (pow_ne_zero m₂ hp.ne_zero) (pow_dvd_pow p hm) hd
        · exact Or.inr fun d hd ↦
            Nat.divisors_subset_of_dvd (pow_ne_zero m₁ hp.ne_zero) (pow_dvd_pow p hm) hd

/-- `Set.univ` in `OrderClassPoset G` is a chain if and only if `G` is a finite `p`-group for some
prime `p`. -/
theorem isChain_univ_orderClassPoset_iff_exists_prime_isPGroup (G : Type*) [Group G] [Finite G] :
    IsChain (· ≤ ·) (Set.univ : Set (OrderClassPoset G)) ↔ ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  rw [isChain_univ_iff, ← isTotal_orderClassPoset_iff_exists_prime_isPGroup]
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩,
    fun h ↦ ⟨fun a b hab hba ↦ (h.total a b).elim (absurd · hab) (absurd · hba)⟩⟩
  by_cases hab : a ≤ b
  · exact Or.inl hab
  · by_cases hba : b ≤ a
    · exact Or.inr hba
    · exact Or.inl (le_of_eq (h.trichotomous a b hab hba))

/-- Explicit order isomorphism `OrderClassPoset G ≃o Fin (n + 1)` for a finite `p`-group `G` of
exponent `p ^ n`. -/
noncomputable def orderIsoFinOfIsPGroupExponentPow {G : Type*} [Group G] [Finite G]
    {p n : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (hexp : Monoid.exponent G = p ^ n) :
    OrderClassPoset G ≃o Fin (n + 1) :=
  let g : G := (exists_orderOf_eq_exponent_of_isPGroup hp hG).choose
  { toFun := fun c ↦
      ⟨(sSup (OrderClassPoset.orderIsoElemOrderSetRange G c : Set ℕ)).factorization p, by
        induction c using OrderClassPoset.ind with
        | mk H =>
          obtain ⟨k, hkn, hk⟩ := exponent_subgroup_eq_pow_of_isPGroup hp hexp H
          rw [factorization_sSup_orderIsoElemOrderSetRange_mk hp hG hk]
          exact Nat.lt_succ_of_le hkn⟩
    invFun := fun k ↦ OrderClassPoset.mk (Subgroup.zpowers (g ^ (p ^ (n - k.1))))
    left_inv := fun c ↦ by
      have hg : orderOf g = p ^ n :=
        (exists_orderOf_eq_exponent_of_isPGroup hp hG).choose_spec.trans hexp
      induction c using OrderClassPoset.ind with
      | mk H =>
        obtain ⟨k, hkn, hk⟩ := exponent_subgroup_eq_pow_of_isPGroup hp hexp H
        simp only [factorization_sSup_orderIsoElemOrderSetRange_mk hp hG hk]
        rw [OrderClassPoset.mk_eq_mk_iff,
          (elemOrderSet_zpowers_pow_of_orderOf_eq_pow hp hkn hg).2,
          elemOrderSet_eq_divisors_exponent_of_isPGroup hp (hG.to_subgroup H), hk]
    right_inv := fun k ↦ by
      have hg : orderOf g = p ^ n :=
        (exists_orderOf_eq_exponent_of_isPGroup hp hG).choose_spec.trans hexp
      have hkn : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
      have hcyc : Monoid.exponent (Subgroup.zpowers (g ^ (p ^ (n - k.1)))) = p ^ k.1 := by
        rw [IsCyclic.exponent_eq_card, Nat.card_zpowers,
          (elemOrderSet_zpowers_pow_of_orderOf_eq_pow hp hkn hg).1]
      ext
      exact factorization_sSup_orderIsoElemOrderSetRange_mk hp hG hcyc
    map_rel_iff' := fun {a b} ↦ by
      induction a using OrderClassPoset.ind with
      | mk H₁ =>
        induction b using OrderClassPoset.ind with
        | mk H₂ =>
          obtain ⟨k₁, _, hk₁⟩ := exponent_subgroup_eq_pow_of_isPGroup hp hexp H₁
          obtain ⟨k₂, _, hk₂⟩ := exponent_subgroup_eq_pow_of_isPGroup hp hexp H₂
          change (sSup (OrderClassPoset.orderIsoElemOrderSetRange G
              (OrderClassPoset.mk H₁) : Set ℕ)).factorization p ≤
            (sSup (OrderClassPoset.orderIsoElemOrderSetRange G
              (OrderClassPoset.mk H₂) : Set ℕ)).factorization p ↔
            OrderClassPoset.mk H₁ ≤ OrderClassPoset.mk H₂
          rw [factorization_sSup_orderIsoElemOrderSetRange_mk hp hG hk₁,
            factorization_sSup_orderIsoElemOrderSetRange_mk hp hG hk₂,
            OrderClassPoset.mk_le_mk_iff,
            elemOrderSet_eq_divisors_exponent_of_isPGroup hp (hG.to_subgroup H₁),
            elemOrderSet_eq_divisors_exponent_of_isPGroup hp (hG.to_subgroup H₂), hk₁, hk₂]
          refine ⟨fun hle d hd ↦
              Nat.divisors_subset_of_dvd (pow_ne_zero k₂ hp.ne_zero) (pow_dvd_pow p hle) hd,
            fun hsub ↦ (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (Nat.dvd_of_mem_divisors
              (hsub (Nat.mem_divisors_self (p ^ k₁) (pow_ne_zero k₁ hp.ne_zero))))⟩ }

/-- Evaluation of `orderIsoFinOfIsPGroupExponentPow` on a subgroup class `mk H` extracts the
`p`-adic exponent of `Monoid.exponent H`. -/
@[simp, grind =]
theorem val_orderIsoFinOfIsPGroupExponentPow_mk {G : Type*} [Group G] [Finite G]
    {p n : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (hexp : Monoid.exponent G = p ^ n)
    (H : Subgroup G) :
    (orderIsoFinOfIsPGroupExponentPow hp hG hexp (OrderClassPoset.mk H) : ℕ) =
      (Monoid.exponent H).factorization p := by
  change (sSup (OrderClassPoset.orderIsoElemOrderSetRange G
    (OrderClassPoset.mk H) : Set ℕ)).factorization p = (Monoid.exponent H).factorization p
  rw [OrderClassPoset.coe_orderIsoElemOrderSetRange_mk,
    sSup_elemOrderSet_eq_exponent_of_isPGroup hp hG H]

/-- For a subgroup `H` of a finite `p`-group `G` of exponent `p ^ n`, `Monoid.exponent H` equals
`p` raised to the `Fin (n + 1)` index of `OrderClassPoset.mk H`. -/
theorem exponent_eq_pow_val_orderIsoFinOfIsPGroupExponentPow_mk {G : Type*} [Group G] [Finite G]
    {p n : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (hexp : Monoid.exponent G = p ^ n)
    (H : Subgroup G) :
    Monoid.exponent H =
      p ^ (orderIsoFinOfIsPGroupExponentPow hp hG hexp (OrderClassPoset.mk H) : ℕ) := by
  obtain ⟨k, _, hk⟩ := exponent_subgroup_eq_pow_of_isPGroup hp hexp H
  rw [val_orderIsoFinOfIsPGroupExponentPow_mk, hk, hp.factorization_pow, Finsupp.single_eq_same]

/-- For a finite `p`-group `G` of exponent `p ^ n`, `OrderClassPoset G` is order-isomorphic to
`Fin (n + 1)`. -/
theorem nonempty_orderIsoFin_of_isPGroup_exponent_pow {G : Type*} [Group G] [Finite G]
    {p n : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (hexp : Monoid.exponent G = p ^ n) :
    Nonempty (OrderClassPoset G ≃o Fin (n + 1)) :=
  ⟨orderIsoFinOfIsPGroupExponentPow hp hG hexp⟩

/-- For a finite `p`-group `G` of exponent `p ^ n`, `OrderClassPoset G` has `n + 1` elements. -/
theorem natCard_orderClassPoset_of_isPGroup_exponent_pow {G : Type*} [Group G] [Finite G]
    {p n : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (hexp : Monoid.exponent G = p ^ n) :
    Nat.card (OrderClassPoset G) = n + 1 := by
  rw [Nat.card_congr (orderIsoFinOfIsPGroupExponentPow hp hG hexp).toEquiv, Nat.card_fin]

/-- If `OrderClassPoset G₁ ≃o OrderClassPoset G₂` and `G₁` is a finite `p`-group, then `G₂` is
a `q`-group for some prime `q`. -/
theorem isPGroup_of_orderIso_orderClassPoset {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (e : OrderClassPoset G₁ ≃o OrderClassPoset G₂)
    {p : ℕ} (hp : p.Prime) (hG₁ : IsPGroup p G₁) :
    ∃ q : ℕ, q.Prime ∧ IsPGroup q G₂ := by
  have htot₁ : Std.Total (α := OrderClassPoset G₁) (· ≤ ·) :=
    (isTotal_orderClassPoset_iff_exists_prime_isPGroup G₁).mpr ⟨p, hp, hG₁⟩
  have htot₂ : Std.Total (α := OrderClassPoset G₂) (· ≤ ·) := ⟨fun a b ↦ by
    rcases htot₁.total (e.symm a) (e.symm b) with h | h
    · left; simpa using (e.le_iff_le).mpr h
    · right; simpa using (e.le_iff_le).mpr h⟩
  exact (isTotal_orderClassPoset_iff_exists_prime_isPGroup G₂).mp htot₂

/-- Sharp repaired form of the `p`-group isomorphism corollary: if `OrderClassPoset G₁ ≃o`
`OrderClassPoset G₂` and `G₁` is a finite `p`-group of exponent `p ^ n`, then `G₂` is a `q`-group
of exponent `q ^ n` for some prime `q`, and both order-class posets are isomorphic to
`Fin (n + 1)`. -/
theorem corollary_isPGroup_orderIso {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (e : OrderClassPoset G₁ ≃o OrderClassPoset G₂)
    {p n : ℕ} (hp₁ : p.Prime) (hG₁ : IsPGroup p G₁) (hexp₁ : Monoid.exponent G₁ = p ^ n) :
    ∃ q : ℕ, q.Prime ∧ IsPGroup q G₂ ∧ Monoid.exponent G₂ = q ^ n ∧
      Nonempty (OrderClassPoset G₁ ≃o Fin (n + 1)) ∧
      Nonempty (OrderClassPoset G₂ ≃o Fin (n + 1)) := by
  obtain ⟨q, hq, hG₂⟩ := isPGroup_of_orderIso_orderClassPoset e hp₁ hG₁
  have hFact : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, hexp₂⟩ := hG₂.exists_exponent_eq_pow
  have hm1 : m + 1 = n + 1 := by
    rw [← natCard_orderClassPoset_of_isPGroup_exponent_pow hp₁ hG₁ hexp₁,
      ← natCard_orderClassPoset_of_isPGroup_exponent_pow hq hG₂ hexp₂]
    exact (Nat.card_congr e.toEquiv).symm
  have hm : m = n := Nat.succ_inj.mp hm1
  subst hm
  exact ⟨q, hq, hG₂, hexp₂,
    nonempty_orderIsoFin_of_isPGroup_exponent_pow hp₁ hG₁ hexp₁,
    nonempty_orderIsoFin_of_isPGroup_exponent_pow hq hG₂ hexp₂⟩

/-- When `OrderClassPoset G₁ ≃o OrderClassPoset G₂` and both `G₁`, `G₂` are finite `p`-groups for
the same prime `p`, their exponents agree. -/
theorem exponent_eq_of_orderIso_isPGroup_same_prime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (e : OrderClassPoset G₁ ≃o OrderClassPoset G₂)
    {p : ℕ} (hp : p.Prime) (hG₁ : IsPGroup p G₁) (hG₂ : IsPGroup p G₂) :
    Monoid.exponent G₁ = Monoid.exponent G₂ := by
  have hFact : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hexp₁⟩ := hG₁.exists_exponent_eq_pow
  obtain ⟨q, hq, hG₂q, hexp₂, -, -⟩ := corollary_isPGroup_orderIso e hp hG₁ hexp₁
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hexp₁, hexp₂]
  · have hFactq : Fact q.Prime := ⟨hq⟩
    have hnt : Nontrivial G₂ := not_subsingleton_iff_nontrivial.mp fun _ ↦
      (one_lt_pow₀ hq.one_lt hn0).ne' (hexp₂.symm.trans Monoid.exp_eq_one_of_subsingleton)
    have hpq : p = q := by
      by_contra hne
      exact not_subsingleton G₂ (hG₂.subsingleton_of_ne hG₂q hne)
    rw [hexp₁, hexp₂, hpq]

/-! ### 2. Finite Groups Whose Order-Class Poset Is `C₂` -/

/-- For a finite group `G`, `OrderClassPoset G ≃o Fin 2` if and only if `Monoid.exponent G` is a
prime `p`. -/
theorem orderClassPoset_orderIso_fin_two_iff (G : Type*) [Group G] [Finite G] :
    Nonempty (OrderClassPoset G ≃o Fin 2) ↔ ∃ p : ℕ, p.Prime ∧ Monoid.exponent G = p := by
  constructor
  · rintro ⟨e⟩
    have htot : Std.Total (α := OrderClassPoset G) (· ≤ ·) := ⟨fun a b ↦ by
      rcases le_total (e a) (e b) with h | h
      · exact Or.inl ((e.le_iff_le).mp h)
      · exact Or.inr ((e.le_iff_le).mp h)⟩
    obtain ⟨p, hp, hG⟩ := (isTotal_orderClassPoset_iff_exists_prime_isPGroup G).mp htot
    have hFact : Fact p.Prime := ⟨hp⟩
    obtain ⟨n, hexp⟩ := hG.exists_exponent_eq_pow
    have hn1 : n + 1 = 2 := by
      rw [← natCard_orderClassPoset_of_isPGroup_exponent_pow hp hG hexp,
        Nat.card_congr e.toEquiv, Nat.card_fin]
    exact ⟨p, hp, by rw [hexp, show n = 1 by omega, pow_one]⟩
  · rintro ⟨p, hp, hexp⟩
    have hG : IsPGroup p G := IsPGroup.of_exponent_dvd_pow (n := 1) (by rw [hexp, pow_one])
    exact nonempty_orderIsoFin_of_isPGroup_exponent_pow hp hG (by rw [hexp, pow_one])

/-- A finite group `G` is a nontrivial elementary abelian `p`-group if and only if it is
isomorphic to `Multiplicative (Fin r → ZMod p)` for some `r > 0`. -/
theorem nontrivial_elementaryAbelian_iff_exists_mulEquiv_zmod_pi (G : Type*) [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    (Nontrivial G ∧ Group.IsElementaryAbelianPGroup p G) ↔
      ∃ r : ℕ, 0 < r ∧ Nonempty (G ≃* Multiplicative (Fin r → ZMod p)) := by
  rw [Group.isElementaryAbelianPGroup_iff]
  constructor
  · rintro ⟨hnt, _, hpow⟩
    have hFact : Fact p.Prime := ⟨hp⟩
    have hG : IsPGroup p G := fun g ↦ ⟨1, by simpa using hpow g⟩
    obtain ⟨r, hrpos, hcard⟩ := hG.nontrivial_iff_card.mp hnt
    have hexp_dvd : Monoid.exponent G ∣ p := Monoid.exponent_dvd_of_forall_pow_eq_one hpow
    exact ⟨r, hrpos, TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow hp hexp_dvd hcard⟩
  · rintro ⟨r, hrpos, ⟨e⟩⟩
    have hcard : Nat.card G = p ^ r := by
      rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
        Nat.card_zmod, Nat.card_fin]
    have hnt : Nontrivial G := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard]
      exact one_lt_pow₀ hp.one_lt hrpos.ne'
    have hcomm : IsMulCommutative G := ⟨⟨fun a b ↦ e.injective (by
      rw [map_mul, map_mul, mul_comm])⟩⟩
    have hpow : ∀ g : G, g ^ p = 1 := fun g ↦ e.injective (by
      rw [map_pow, map_one]
      apply Multiplicative.toAdd.injective
      ext i
      simp [nsmul_eq_mul])
    exact ⟨hnt, hcomm, hpow⟩

/-- Every finite non-abelian group `G` of prime exponent `p` contains a subgroup isomorphic to
`TauCeti.HeisenbergGroup (ZMod p)`. -/
theorem exists_subgroup_mulEquiv_heisenberg_of_exponent_eq_prime (G : Type*) [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hexp : Monoid.exponent G = p) (hnc : ¬ IsMulCommutative G) :
    ∃ H : Subgroup G, Nonempty (H ≃* TauCeti.HeisenbergGroup (ZMod p)) := by
  have hFact : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hnc ⟨⟨mul_comm_of_exponent_two hexp⟩⟩
  have hpow : ∀ g : G, g ^ p = 1 := fun g ↦ by rw [← hexp]; exact Monoid.pow_exponent_eq_one g
  have hG : IsPGroup p G := fun g ↦ ⟨1, by simpa using hpow g⟩
  let Z : Subgroup G := Subgroup.center G
  have hZ_ne_top : Z ≠ ⊤ := fun htop ↦ hnc (Subgroup.center_eq_top_iff.mp htop)
  have hQ_nt : Nontrivial (G ⧸ Z) := by
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ Z := by
      by_contra h; push Not at h; exact hZ_ne_top (eq_top_iff.mpr fun g _ ↦ h g)
    exact ⟨⟨1, QuotientGroup.mk' Z g, fun h ↦ hg ((QuotientGroup.eq_one_iff g).mp h.symm)⟩⟩
  have hQ_P : IsPGroup p (G ⧸ Z) := hG.to_quotient Z
  have hZQ_nt : Nontrivial (Subgroup.center (G ⧸ Z)) := hQ_P.center_nontrivial
  obtain ⟨zbar, hzbar1⟩ := exists_ne (1 : Subgroup.center (G ⧸ Z))
  obtain ⟨u, hu_mk⟩ := QuotientGroup.mk'_surjective Z (zbar : G ⧸ Z)
  have hu_nZ : u ∉ Z := fun huZ ↦
    hzbar1 (Subtype.ext (hu_mk ▸ (QuotientGroup.eq_one_iff u).mpr huZ))
  obtain ⟨v, hvu_ne⟩ : ∃ v : G, v * u ≠ u * v := by
    by_contra hcomm; push Not at hcomm; exact hu_nZ (Subgroup.mem_center_iff.mpr hcomm)
  let w : G := ⁅v, u⁆
  have hw_Z : w ∈ Z := by
    change ⁅v, u⁆ ∈ Z
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply Z, map_commutatorElement, hu_mk]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp zbar.2 (QuotientGroup.mk' Z v))
  have hwu : w * u = u * w := (Subgroup.mem_center_iff.mp hw_Z u).symm
  have hwv : w * v = v * w := (Subgroup.mem_center_iff.mp hw_Z v).symm
  have hvu : v * u = u * v * w := by
    calc v * u = (v * u * v⁻¹ * u⁻¹) * (u * v) := by group
      _ = w * (u * v) := by rw [← commutatorElement_def]
      _ = u * v * w := (Subgroup.mem_center_iff.mp hw_Z (u * v)).symm
  have hw1 : w ≠ 1 := fun h1 ↦ hvu_ne (by simpa [h1] using hvu)
  let φ : TauCeti.HeisenbergGroup (ZMod p) →* G :=
    TauCeti.HeisenbergGroup.liftHomZMod p u v w (hpow u) (hpow v) (hpow w) hwu hwv hvu
  have hφ_inj : Function.Injective φ :=
    TauCeti.HeisenbergGroup.liftHomZMod_injective
      p u v w (hpow u) (hpow v) (hpow w) hwu hwv hvu hw1
  exact ⟨φ.range, ⟨(MonoidHom.ofInjective hφ_inj).symm⟩⟩

/-- Classification of finite groups `G` whose order-class poset is isomorphic to `Fin 2`: `G` is
either cyclic of prime order `p`, a nontrivial elementary abelian `p`-group, or a group of
prime exponent `p` containing a subgroup isomorphic to `TauCeti.HeisenbergGroup (ZMod p)`. -/
theorem orderClassPoset_orderIso_fin_two_iff_classification (G : Type*) [Group G] [Finite G] :
    Nonempty (OrderClassPoset G ≃o Fin 2) ↔
      ∃ p : ℕ, p.Prime ∧
        ((IsCyclic G ∧ Nat.card G = p) ∨
          (Nontrivial G ∧ Group.IsElementaryAbelianPGroup p G) ∨
          ((∃ H : Subgroup G, Nonempty (H ≃* TauCeti.HeisenbergGroup (ZMod p))) ∧
            Monoid.exponent G = p)) := by
  rw [orderClassPoset_orderIso_fin_two_iff]
  simp only [Group.isElementaryAbelianPGroup_iff]
  constructor
  · rintro ⟨p, hp, hexp⟩
    have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun _ ↦
      hp.ne_one (hexp.symm.trans Monoid.exp_eq_one_of_subsingleton)
    refine ⟨p, hp, ?_⟩
    by_cases hcomm : IsMulCommutative G
    · by_cases hcyc : IsCyclic G
      · exact Or.inl ⟨hcyc, by rw [← IsCyclic.exponent_eq_card, hexp]⟩
      · exact Or.inr (Or.inl ⟨hnt, hcomm,
          fun g ↦ by rw [← hexp]; exact Monoid.pow_exponent_eq_one g⟩)
    · exact Or.inr (Or.inr
        ⟨exists_subgroup_mulEquiv_heisenberg_of_exponent_eq_prime G hp hexp hcomm, hexp⟩)
  · rintro ⟨p, hp, ⟨hcyc, hcard⟩ | ⟨_, _, hpow⟩ | ⟨_, hexp⟩⟩
    · exact ⟨p, hp, by rw [IsCyclic.exponent_eq_card, hcard]⟩
    · exact ⟨p, hp, (hp.eq_one_or_self_of_dvd _
        (Monoid.exponent_dvd_of_forall_pow_eq_one hpow)).resolve_left
        fun h1 ↦ not_subsingleton G (Monoid.exp_eq_one_iff.mp h1)⟩
    · exact ⟨p, hp, hexp⟩

/-- Variant of `orderClassPoset_orderIso_fin_two_iff_classification` expressing the cyclic and
elementary abelian branches explicitly via multiplicative isomorphisms with
`Multiplicative (ZMod p)` and `Multiplicative (Fin r → ZMod p)`. -/
theorem orderClassPoset_orderIso_fin_two_iff_classification_mulEquiv (G : Type*) [Group G]
    [Finite G] :
    Nonempty (OrderClassPoset G ≃o Fin 2) ↔
      ∃ p : ℕ, p.Prime ∧
        (Nonempty (G ≃* Multiplicative (ZMod p)) ∨
          (∃ r : ℕ, 0 < r ∧ Nonempty (G ≃* Multiplicative (Fin r → ZMod p))) ∨
          ((∃ H : Subgroup G, Nonempty (H ≃* TauCeti.HeisenbergGroup (ZMod p))) ∧
            Monoid.exponent G = p)) := by
  rw [orderClassPoset_orderIso_fin_two_iff_classification]
  refine exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
  have hFact : Fact p.Prime := ⟨hp⟩
  refine or_congr ?_ (or_congr (nontrivial_elementaryAbelian_iff_exists_mulEquiv_zmod_pi G hp)
    Iff.rfl)
  constructor
  · rintro ⟨hcyc, hcard⟩
    exact ⟨(hcard ▸ zmodCyclicMulEquiv hcyc).symm⟩
  · rintro ⟨e⟩
    exact ⟨(e.isCyclic).mpr inferInstance, by
      rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]⟩

/-- Variant of `orderClassPoset_orderIso_fin_two_iff_classification` expressing the non-abelian
branch via `TauCeti.upperUnitriangularGroup (Fin 3) (ZMod p)`. -/
theorem orderClassPoset_orderIso_fin_two_iff_classification_upperUnitriangular
    (G : Type*) [Group G] [Finite G] :
    Nonempty (OrderClassPoset G ≃o Fin 2) ↔
      ∃ p : ℕ, p.Prime ∧
        ((IsCyclic G ∧ Nat.card G = p) ∨
          (Nontrivial G ∧ Group.IsElementaryAbelianPGroup p G) ∨
          ((∃ H : Subgroup G,
              Nonempty (H ≃* TauCeti.upperUnitriangularGroup (Fin 3) (ZMod p))) ∧
            Monoid.exponent G = p)) := by
  rw [orderClassPoset_orderIso_fin_two_iff_classification]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦
    or_congr Iff.rfl (or_congr Iff.rfl (and_congr_left fun _ ↦
      exists_congr fun _ ↦
        ⟨fun ⟨e⟩ ↦ ⟨e.trans (heisenbergMulEquivUpperUnitriangular (ZMod p))⟩,
          fun ⟨e⟩ ↦ ⟨e.trans (heisenbergMulEquivUpperUnitriangular (ZMod p)).symm⟩⟩))

/-! ### 3. Finite Cyclic Groups and `Multiplicative (ZMod n)` -/

/-- In a finite cyclic group, `OrderClassPoset.mk H₁ ≤ OrderClassPoset.mk H₂` if and only if
`H₁ ≤ H₂`. -/
theorem mk_le_mk_iff_of_isCyclic {G : Type*} [Group G] [IsCyclic G] [Finite G]
    (H₁ H₂ : Subgroup G) :
    OrderClassPoset.mk H₁ ≤ OrderClassPoset.mk H₂ ↔ H₁ ≤ H₂ := by
  constructor
  · intro hle x hx
    rw [OrderClassPoset.mk_le_mk_iff] at hle
    have hmem : orderOf x ∈ elemOrderSet H₂ := hle (orderOf_mem_elemOrderSet hx)
    obtain ⟨y, hy, hyord⟩ := mem_elemOrderSet_iff.mp hmem
    have heq : Subgroup.zpowers x = Subgroup.zpowers y := by
      rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers, hyord]
    exact Subgroup.zpowers_le.mpr hy (heq ▸ Subgroup.mem_zpowers x)
  · intro hle
    rw [OrderClassPoset.mk_le_mk_iff]
    exact elemOrderSet_mono hle

/-- In a finite cyclic group, `OrderClassPoset.mk H₁ = OrderClassPoset.mk H₂` if and only if
`H₁ = H₂`. -/
theorem mk_eq_mk_iff_of_isCyclic {G : Type*} [Group G] [IsCyclic G] [Finite G]
    (H₁ H₂ : Subgroup G) :
    OrderClassPoset.mk H₁ = OrderClassPoset.mk H₂ ↔ H₁ = H₂ := by
  rw [le_antisymm_iff, le_antisymm_iff, mk_le_mk_iff_of_isCyclic, mk_le_mk_iff_of_isCyclic]

/-- For a finite cyclic group `G`, the subgroup lattice `Subgroup G` is order-isomorphic to
`OrderClassPoset G` via `OrderClassPoset.mk`. -/
@[expose]
noncomputable def subgroupOrderIsoOrderClassPosetOfIsCyclic (G : Type*) [Group G] [IsCyclic G]
    [Finite G] :
    Subgroup G ≃o OrderClassPoset G :=
  let hinj : Function.Injective (OrderClassPoset.mk (G := G)) := fun _ _ h ↦
    (mk_eq_mk_iff_of_isCyclic _ _).mp h
  let hsurj : Function.Surjective (OrderClassPoset.mk (G := G)) := fun c ↦ by
    induction c using OrderClassPoset.ind with
    | mk H => exact ⟨H, rfl⟩
  { toEquiv := Equiv.ofBijective OrderClassPoset.mk ⟨hinj, hsurj⟩
    map_rel_iff' := fun {H₁ H₂} ↦ mk_le_mk_iff_of_isCyclic H₁ H₂ }

/-- Forward evaluation of `subgroupOrderIsoOrderClassPosetOfIsCyclic`. -/
@[simp, grind =]
theorem subgroupOrderIsoOrderClassPosetOfIsCyclic_apply {G : Type*} [Group G] [IsCyclic G]
    [Finite G] (H : Subgroup G) :
    subgroupOrderIsoOrderClassPosetOfIsCyclic G H = OrderClassPoset.mk H :=
  rfl

/-- Inverse evaluation of `subgroupOrderIsoOrderClassPosetOfIsCyclic` on `mk H`. -/
@[simp, grind =]
theorem subgroupOrderIsoOrderClassPosetOfIsCyclic_symm_mk {G : Type*} [Group G] [IsCyclic G]
    [Finite G] (H : Subgroup G) :
    (subgroupOrderIsoOrderClassPosetOfIsCyclic G).symm (OrderClassPoset.mk H) = H :=
  (subgroupOrderIsoOrderClassPosetOfIsCyclic G).symm_apply_apply H

/-- For a finite cyclic group `G`, `Subgroup G` is order-isomorphic to
`DivisorLattice (Nat.card G)` via `H ↦ Nat.card H`. -/
@[expose]
noncomputable def subgroupOrderIsoDivisorLatticeOfIsCyclic (G : Type*) [Group G] [IsCyclic G]
    [Finite G] :
    Subgroup G ≃o DivisorLattice (Nat.card G) :=
  let g : G := IsCyclic.exists_ofOrder_eq_natCard.choose
  { toFun := fun H ↦
      ⟨Nat.card H, Nat.mem_divisors.mpr ⟨Subgroup.card_subgroup_dvd_card H, Nat.card_pos.ne'⟩⟩
    invFun := fun d ↦ Subgroup.zpowers (g ^ (Nat.card G / d.1))
    left_inv := fun H ↦ by
      have hg : orderOf g = Nat.card G := IsCyclic.exists_ofOrder_eq_natCard.choose_spec
      have hpos : orderOf g ≠ 0 := hg ▸ Nat.card_pos.ne'
      have hdvd : Nat.card H ∣ orderOf g := hg ▸ Subgroup.card_subgroup_dvd_card H
      dsimp only
      rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, ← hg,
        orderOf_pow_orderOf_div hpos hdvd]
    right_inv := fun d ↦ by
      have hg : orderOf g = Nat.card G := IsCyclic.exists_ofOrder_eq_natCard.choose_spec
      have hpos : orderOf g ≠ 0 := hg ▸ Nat.card_pos.ne'
      have hdvd : d.1 ∣ orderOf g := by
        rw [hg]
        exact Nat.dvd_of_mem_divisors d.2
      have hdiv : Nat.card G / d.1 = orderOf g / d.1 := by rw [hg]
      ext
      dsimp only
      rw [Nat.card_zpowers, hdiv, orderOf_pow_orderOf_div hpos hdvd]
    map_rel_iff' := fun {H₁ H₂} ↦ by
      change Nat.card H₁ ∣ Nat.card H₂ ↔ H₁ ≤ H₂
      exact IsCyclic.subgroup_le_iff_card_dvd.symm }

/-- Forward evaluation of `subgroupOrderIsoDivisorLatticeOfIsCyclic` computes `Nat.card H`. -/
@[simp, grind =]
theorem val_subgroupOrderIsoDivisorLatticeOfIsCyclic_apply {G : Type*} [Group G] [IsCyclic G]
    [Finite G] (H : Subgroup G) :
    (subgroupOrderIsoDivisorLatticeOfIsCyclic G H).1 = Nat.card H :=
  rfl

/-- For a finite cyclic group `G`, `OrderClassPoset G` is order-isomorphic to
`DivisorLattice (Nat.card G)`. -/
noncomputable def orderClassPosetOrderIsoDivisorLatticeOfIsCyclic (G : Type*) [Group G] [IsCyclic G]
    [Finite G] :
    OrderClassPoset G ≃o DivisorLattice (Nat.card G) :=
  (subgroupOrderIsoOrderClassPosetOfIsCyclic G).symm.trans
    (subgroupOrderIsoDivisorLatticeOfIsCyclic G)

/-- Forward evaluation of `orderClassPosetOrderIsoDivisorLatticeOfIsCyclic` on `mk H`. -/
@[simp, grind =]
theorem val_orderClassPosetOrderIsoDivisorLatticeOfIsCyclic_mk {G : Type*} [Group G] [IsCyclic G]
    [Finite G] (H : Subgroup G) :
    (orderClassPosetOrderIsoDivisorLatticeOfIsCyclic G (OrderClassPoset.mk H)).1 = Nat.card H := by
  simp [orderClassPosetOrderIsoDivisorLatticeOfIsCyclic]

/-- For a finite cyclic group `G`, `OrderClassPoset G` carries a `DistribLattice` structure
extending `OrderClassPoset.instPartialOrder G`. -/
@[expose, instance_reducible]
noncomputable def orderClassPosetDistribLatticeOfIsCyclic (G : Type*) [Group G] [IsCyclic G]
    [Finite G] :
    DistribLattice (OrderClassPoset G) :=
  let e := orderClassPosetOrderIsoDivisorLatticeOfIsCyclic G
  { __ := OrderClassPoset.instPartialOrder G
    sup := fun a b ↦ e.symm (e a ⊔ e b)
    le_sup_left := fun a b ↦ (e.le_iff_le).mp (by rw [e.apply_symm_apply]; exact le_sup_left)
    le_sup_right := fun a b ↦ (e.le_iff_le).mp (by rw [e.apply_symm_apply]; exact le_sup_right)
    sup_le := fun _ _ _ hac hbc ↦ (e.le_iff_le).mp
      (by rw [e.apply_symm_apply]; exact sup_le ((e.le_iff_le).mpr hac) ((e.le_iff_le).mpr hbc))
    inf := fun a b ↦ e.symm (e a ⊓ e b)
    inf_le_left := fun a b ↦ (e.le_iff_le).mp (by rw [e.apply_symm_apply]; exact inf_le_left)
    inf_le_right := fun a b ↦ (e.le_iff_le).mp (by rw [e.apply_symm_apply]; exact inf_le_right)
    le_inf := fun _ _ _ hca hcb ↦ (e.le_iff_le).mp
      (by rw [e.apply_symm_apply]; exact le_inf ((e.le_iff_le).mpr hca) ((e.le_iff_le).mpr hcb))
    le_sup_inf := fun a b c ↦ (e.le_iff_le).mp (by
      change e (e.symm (e (e.symm (e a ⊔ e b)) ⊓ e (e.symm (e a ⊔ e c)))) ≤
        e (e.symm (e a ⊔ e (e.symm (e b ⊓ e c))))
      simp only [e.apply_symm_apply]
      exact le_sup_inf) }

/-- For a finite cyclic group `G`, `OrderClassPoset G` is a lattice. -/
@[expose, instance_reducible]
noncomputable def orderClassPosetLatticeOfIsCyclic (G : Type*) [Group G] [IsCyclic G] [Finite G] :
    Lattice (OrderClassPoset G) :=
  (orderClassPosetDistribLatticeOfIsCyclic G).toLattice

/-- The `PartialOrder` underlying `orderClassPosetDistribLatticeOfIsCyclic` is definitionally equal
to `OrderClassPoset.instPartialOrder G`. -/
theorem orderClassPosetDistribLatticeOfIsCyclic_toPartialOrder (G : Type*) [Group G] [IsCyclic G]
    [Finite G] :
    (orderClassPosetDistribLatticeOfIsCyclic G).toPartialOrder =
      OrderClassPoset.instPartialOrder G :=
  rfl

/-- The `PartialOrder` underlying `orderClassPosetDistribLatticeOfIsCyclic` agrees with the
canonical `OrderClassPoset.instPartialOrder G`. -/
theorem orderClassPosetDistribLatticeOfIsCyclic_le_iff (G : Type*) [Group G] [IsCyclic G]
    [Finite G] (a b : OrderClassPoset G) :
    @LE.le (OrderClassPoset G) (orderClassPosetDistribLatticeOfIsCyclic G).toLE a b ↔ a ≤ b :=
  Iff.rfl

/-- For every `n > 0` (`NeZero n`), `Subgroup (Multiplicative (ZMod n))` is order-isomorphic to
`OrderClassPoset (Multiplicative (ZMod n))`. -/
@[expose]
noncomputable def subgroupOrderIsoOrderClassPosetZMod (n : ℕ) [NeZero n] :
    Subgroup (Multiplicative (ZMod n)) ≃o OrderClassPoset (Multiplicative (ZMod n)) :=
  subgroupOrderIsoOrderClassPosetOfIsCyclic (Multiplicative (ZMod n))

/-- For every `n > 0` (`NeZero n`), `OrderClassPoset (Multiplicative (ZMod n))` is
order-isomorphic to `Subgroup (Multiplicative (ZMod n))`. -/
noncomputable def orderClassPosetOrderIsoSubgroupZMod (n : ℕ) [NeZero n] :
    OrderClassPoset (Multiplicative (ZMod n)) ≃o Subgroup (Multiplicative (ZMod n)) :=
  (subgroupOrderIsoOrderClassPosetZMod n).symm

/-- For every `n > 0` (`NeZero n`), `AddSubgroup (ZMod n)` is order-isomorphic to
`OrderClassPoset (Multiplicative (ZMod n))`. -/
@[expose]
noncomputable def addSubgroupOrderIsoOrderClassPosetZMod (n : ℕ) [NeZero n] :
    AddSubgroup (ZMod n) ≃o OrderClassPoset (Multiplicative (ZMod n)) :=
  AddSubgroup.toSubgroup.trans (subgroupOrderIsoOrderClassPosetZMod n)

/-- Forward evaluation of `addSubgroupOrderIsoOrderClassPosetZMod`. -/
@[simp, grind =]
theorem addSubgroupOrderIsoOrderClassPosetZMod_apply (n : ℕ) [NeZero n]
    (H : AddSubgroup (ZMod n)) :
    addSubgroupOrderIsoOrderClassPosetZMod n H = OrderClassPoset.mk H.toSubgroup :=
  rfl

/-- For every `n > 0` (`NeZero n`), `OrderClassPoset (Multiplicative (ZMod n))` is
order-isomorphic to `DivisorLattice n`. -/
noncomputable def orderClassPosetOrderIsoDivisorLatticeZMod (n : ℕ) [NeZero n] :
    OrderClassPoset (Multiplicative (ZMod n)) ≃o DivisorLattice n :=
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  (orderClassPosetOrderIsoDivisorLatticeOfIsCyclic (Multiplicative (ZMod n))).trans
    (PaperLib.Order.DivisorLattice.orderIsoOfEq hcard)

/-- Forward evaluation of `orderClassPosetOrderIsoDivisorLatticeZMod` on `mk H`. -/
@[simp, grind =]
theorem val_orderClassPosetOrderIsoDivisorLatticeZMod_mk (n : ℕ) [NeZero n]
    (H : Subgroup (Multiplicative (ZMod n))) :
    (orderClassPosetOrderIsoDivisorLatticeZMod n (OrderClassPoset.mk H)).1 = Nat.card H := by
  dsimp only [orderClassPosetOrderIsoDivisorLatticeZMod, OrderIso.trans_apply]
  rw [PaperLib.Order.DivisorLattice.val_orderIsoOfEq,
    val_orderClassPosetOrderIsoDivisorLatticeOfIsCyclic_mk]

/-- For every `n > 0` (`NeZero n`), `OrderClassPoset (Multiplicative (ZMod n))` is a distributive
lattice extending its canonical partial order. -/
@[expose, instance_reducible]
noncomputable def orderClassPosetDistribLatticeZMod (n : ℕ) [NeZero n] :
    DistribLattice (OrderClassPoset (Multiplicative (ZMod n))) :=
  orderClassPosetDistribLatticeOfIsCyclic (Multiplicative (ZMod n))

/-- For every `n > 0` (`NeZero n`), `OrderClassPoset (Multiplicative (ZMod n))` is a lattice
extending its canonical partial order. -/
@[expose, instance_reducible]
noncomputable def orderClassPosetLatticeZMod (n : ℕ) [NeZero n] :
    Lattice (OrderClassPoset (Multiplicative (ZMod n))) :=
  (orderClassPosetDistribLatticeZMod n).toLattice

/-- The `PartialOrder` underlying `orderClassPosetLatticeZMod` is definitionally equal to
`OrderClassPoset.instPartialOrder (Multiplicative (ZMod n))`. -/
theorem orderClassPosetLatticeZMod_toPartialOrder (n : ℕ) [NeZero n] :
    (orderClassPosetLatticeZMod n).toPartialOrder =
      OrderClassPoset.instPartialOrder (Multiplicative (ZMod n)) :=
  rfl

/-- For every `n > 0` (`NeZero n`), `OrderClassPoset (Multiplicative (ZMod n))` admits a
`Lattice` structure. -/
theorem nonempty_lattice_orderClassPoset_zmod (n : ℕ) [NeZero n] :
    Nonempty (Lattice (OrderClassPoset (Multiplicative (ZMod n)))) :=
  ⟨orderClassPosetLatticeZMod n⟩

/-! ### 4. Concrete Benchmark Witnesses -/

/-- Edge-case witness (`n = 0`): the trivial group `Multiplicative (ZMod 1)` has a total
order-class poset isomorphic to `Fin 1`. -/
theorem orderClassPoset_zmod_one_orderIso_fin_one :
    Nonempty (OrderClassPoset (Multiplicative (ZMod 1)) ≃o Fin 1) := by
  refine nonempty_orderIsoFin_of_isPGroup_exponent_pow Nat.prime_two
    (IsPGroup.of_subsingleton 2 _) ?_
  rw [Monoid.exp_eq_one_of_subsingleton, pow_zero]

/-- Edge-case witness (`n = 0`): `OrderClassPoset (Multiplicative (ZMod 1))` is total. -/
theorem isTotal_orderClassPoset_zmod_one :
    Std.Total (α := OrderClassPoset (Multiplicative (ZMod 1))) (· ≤ ·) :=
  (isTotal_orderClassPoset_iff_exists_prime_isPGroup _).mpr
    ⟨2, Nat.prime_two, IsPGroup.of_subsingleton 2 _⟩

/-- Edge-case witness (`n = 0`): `OrderClassPoset (Multiplicative (ZMod 1))` cannot be
order-isomorphic to `Fin 2`. -/
theorem isEmpty_orderClassPoset_zmod_one_orderIso_fin_two :
    IsEmpty (OrderClassPoset (Multiplicative (ZMod 1)) ≃o Fin 2) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨e₁⟩ := orderClassPoset_zmod_one_orderIso_fin_one
  have hcard : Nat.card (Fin 1) = Nat.card (Fin 2) := Nat.card_congr (e₁.symm.trans e).toEquiv
  simp at hcard

/-- Benchmark witness: `OrderClassPoset (Multiplicative (ZMod 2))` is isomorphic to `Fin 2`. -/
theorem orderClassPoset_zmod_two_orderIso_fin_two :
    Nonempty (OrderClassPoset (Multiplicative (ZMod 2)) ≃o Fin 2) := by
  refine (orderClassPoset_orderIso_fin_two_iff _).mpr ⟨2, Nat.prime_two, ?_⟩
  rw [IsCyclic.exponent_eq_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Benchmark witness: `OrderClassPoset (Multiplicative (ZMod 3))` is isomorphic to `Fin 2`. -/
theorem orderClassPoset_zmod_three_orderIso_fin_two :
    Nonempty (OrderClassPoset (Multiplicative (ZMod 3)) ≃o Fin 2) := by
  refine (orderClassPoset_orderIso_fin_two_iff _).mpr ⟨3, by decide, ?_⟩
  rw [IsCyclic.exponent_eq_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Benchmark witness (non-cyclic elementary abelian branch):
`OrderClassPoset (Multiplicative (Fin 2 → ZMod 2))` is isomorphic to `Fin 2`. -/
theorem orderClassPoset_fin_two_zmod_two_orderIso_fin_two :
    Nonempty (OrderClassPoset (Multiplicative (Fin 2 → ZMod 2)) ≃o Fin 2) := by
  refine (orderClassPoset_orderIso_fin_two_iff_classification_mulEquiv _).mpr ?_
  exact ⟨2, Nat.prime_two, Or.inr (Or.inl ⟨2, Nat.two_pos, ⟨MulEquiv.refl _⟩⟩)⟩

/-- Benchmark witness (non-abelian branch): `OrderClassPoset (TauCeti.HeisenbergGroup (ZMod 3))`
is isomorphic to `Fin 2`. -/
theorem orderClassPoset_heisenberg_zmod_three_orderIso_fin_two :
    Nonempty (OrderClassPoset (TauCeti.HeisenbergGroup (ZMod 3)) ≃o Fin 2) := by
  have hFact : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (orderClassPoset_orderIso_fin_two_iff _).mpr
    ⟨3, by decide, TauCeti.HeisenbergGroup.exponent_zmod (p := 3) (by decide)⟩

/-- Benchmark witness (composite cyclic group): `OrderClassPoset (Multiplicative (ZMod 6))` has
`4` elements, matching the `4` divisors of `6`. -/
theorem natCard_orderClassPoset_zmod_six :
    Nat.card (OrderClassPoset (Multiplicative (ZMod 6))) = 4 := by
  rw [Nat.card_congr (orderClassPosetOrderIsoDivisorLatticeZMod 6).toEquiv,
    Nat.card_eq_fintype_card, DivisorLattice.card_eq]
  decide

end Papers.arxiv_2603_06179
