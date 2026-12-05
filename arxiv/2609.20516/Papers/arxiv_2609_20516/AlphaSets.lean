module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Fernandes, Claudio Qureshi, Lucas
   Reis, Sávio Ribas, "On a class of combinatorial group invariants", arXiv:2609.20516,
   https://arxiv.org/abs/2609.20516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2609_20516.Defs
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# $\alpha$-Sets and $\alpha$-Groups

Formalization of $\alpha$-sets, $\alpha$-groups, and their cyclic subgroup semi-lattice digraphs
from Fernandes, Qureshi, Reis, and Ribas, *On a class of combinatorial group invariants*
(`arXiv:2609.20516v1`), using standard Lean axioms:

* Groups of prime exponent are $\alpha$-groups (`isAlphaGroup_of_pow_prime_eq_one`).
* Sufficient condition for $\alpha$-groups via $p^i$-th power differences
  (`isAlphaGroup_of_pow_eq_iff_div_pow_eq_one`).
* Dihedral groups $D_{2n}$ for odd $n$ are $\alpha$-groups (`isAlphaGroup_dihedral_of_odd`), with
  `DihedralGroup 3` witnessing a non-nilpotent $\alpha$-group (`not_isNilpotent_dihedral_three`).
* Closure of $\alpha$-groups under direct products (`isAlphaGroup_prod`).
* Stability of $\alpha$-sets under removal of maximal subgroups
  (`isAlphaSetFor_sdiff_maxSubgroups`, `solCount_mul_sdiff_maxSubgroups`,
  `solCount_sdiff_maxSubgroups`).
* Counting $p$-covers of non-maximal subgroups (`card_pCovers_of_ne_bot`,
  `card_pCovers_of_ne_bot_eq_div`, `card_pCovers_of_eq_bot`, `card_pCovers_of_eq_bot_eq_div`).
* Literal-statement counterexample (`remark_rmk1_literal_false`) and sharp repair for order
  multiplicities in $\alpha$-sets (`inducedOrderMultiset_count_prime_pow_of_isAlphaSetFor`,
  `inducedOrderMultiset_count_one_of_isAlphaSetFor`,
  `inducedOrderMultiset_count_eq_zero_of_not_prime_pow`).
* Equality of order multisets implies isomorphism of cyclic subgroup digraphs for $\alpha$-sets
  (`alphaSet_orderMultiset_eq_imp_cyclicDigraph_iso`).
-/

public section

namespace Papers.arxiv_2609_20516

open Subgroup

/-! ### 1. Private Helpers for Prime-Power Cyclic Subgroups and $\alpha$-Sets -/

private theorem isHereditary_pCyclicSubgroups {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) :
    IsHereditary (pCyclicSubgroups G p) := by
  rw [isHereditary_iff]
  refine ⟨⟨⊥, bot_mem_pCyclicSubgroups G p⟩, pCyclicSubgroups_subset_cyclicSubgroups G p, ?_⟩
  intro C hC C₀ hle
  rw [mem_pCyclicSubgroups_iff] at hC ⊢
  have : IsCyclic C := hC.1
  rcases hC.2 with ⟨i, hi⟩
  rcases (Nat.dvd_prime_pow hp).mp (hi ▸ Subgroup.card_dvd_of_le hle) with ⟨j, _, hj⟩
  exact ⟨isCyclic_of_le hle, j, hj⟩

private theorem mem_sUnion_pCyclicSubgroups_iff_orderOf {G : Type*} [Group G]
    {p : ℕ} (hp : p.Prime) {g : G} :
    g ∈ sUnionSubgroups (pCyclicSubgroups G p) ↔ ∃ k : ℕ, orderOf g = p ^ k := by
  rw [mem_sUnionSubgroups_iff]
  constructor
  · rintro ⟨C, hC, hgC⟩
    rcases (mem_pCyclicSubgroups_iff.mp hC).2 with ⟨i, hi⟩
    have hdvd : orderOf g ∣ p ^ i := by
      rw [← Nat.card_zpowers, ← hi]; exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hgC)
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, _, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨Subgroup.zpowers g, mem_pCyclicSubgroups_iff.mpr
      ⟨isCyclic_zpowers g, k, by rw [Nat.card_zpowers, hk]⟩, Subgroup.mem_zpowers g⟩

private theorem mem_sUnion_pCyclicSubgroups_iff_pow {G : Type*} [Group G]
    {p : ℕ} (hp : p.Prime) {g : G} :
    g ∈ sUnionSubgroups (pCyclicSubgroups G p) ↔ ∃ k : ℕ, g ^ (p ^ k) = 1 := by
  rw [mem_sUnion_pCyclicSubgroups_iff_orderOf hp]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, pow_orderOf_eq_one]⟩, fun ⟨k, hk⟩ ↦
    let ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hk); ⟨m, hm⟩⟩

private theorem zpowers_mem_of_mem_sUnion {G : Type*} [Group G] {S : Set (Subgroup G)}
    (hH : IsHereditary S) {g : G} (hg : g ∈ sUnionSubgroups S) : Subgroup.zpowers g ∈ S := by
  rcases mem_sUnionSubgroups_iff.mp hg with ⟨C, hC, hgC⟩
  exact (isHereditary_iff.mp hH).2.2 C hC (Subgroup.zpowers g) (Subgroup.zpowers_le.mpr hgC)

private theorem one_mem_sUnion_of_isHereditary {G : Type*} [Group G] {S : Set (Subgroup G)}
    (hH : IsHereditary S) : (1 : G) ∈ sUnionSubgroups S :=
  mem_sUnionSubgroups_iff.mpr ⟨⊥, bot_mem_of_isHereditary hH, Subgroup.one_mem ⊥⟩

private theorem solCount_pos_of_isHereditary {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (i : ℕ) {S : Set (Subgroup G)} (hH : IsHereditary S) : 0 < solCount p i S := by
  classical
  rw [solCount_eq_card_filter, Finset.card_pos]
  exact ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ 1, one_mem_sUnion_of_isHereditary hH, one_pow _⟩⟩

private theorem orderOf_mem_sUnion_prime_pow {G : Type*} [Group G]
    {p : ℕ} {S : Set (Subgroup G)} (hp : p.Prime) (hSub : S ⊆ pCyclicSubgroups G p)
    {g : G} (hg : g ∈ sUnionSubgroups S) : ∃ k : ℕ, orderOf g = p ^ k := by
  rcases mem_sUnionSubgroups_iff.mp hg with ⟨C, hC, hgC⟩
  exact (mem_sUnion_pCyclicSubgroups_iff_orderOf hp).mp
    (mem_sUnionSubgroups_iff.mpr ⟨C, hSub hC, hgC⟩)

private theorem exists_gen_of_isCyclic {G : Type*} [Group G] {C : Subgroup G}
    (hC : IsCyclic C) : ∃ g : G, C = Subgroup.zpowers g := by
  rcases hC.exists_generator with ⟨⟨g, hgC⟩, hgen⟩
  refine ⟨g, le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr hgC)⟩
  rcases hgen ⟨x, hx⟩ with ⟨k, hk⟩
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

private theorem exists_gen_prime_pow_of_ne_bot {G : Type*} [Group G]
    {p : ℕ} {C : Subgroup G} (hC : C ∈ pCyclicSubgroups G p) (hne : C ≠ ⊥) :
    ∃ g : G, ∃ k : ℕ, 1 ≤ k ∧ C = Subgroup.zpowers g ∧ orderOf g = p ^ k := by
  have hCp := mem_pCyclicSubgroups_iff.mp hC
  rcases exists_gen_of_isCyclic hCp.1 with ⟨g, rfl⟩
  rcases hCp.2 with ⟨k, hk⟩; rw [Nat.card_zpowers] at hk
  refine ⟨g, k, Nat.pos_of_ne_zero fun h0 ↦ hne ?_, rfl, hk⟩
  rw [h0, pow_zero] at hk; rw [orderOf_eq_one_iff.mp hk, Subgroup.zpowers_one_eq_bot]

private theorem subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {C₁ C₂ : Subgroup G} (hle : C₁ ≤ C₂) (hcard : Nat.card C₁ = Nat.card C₂) : C₁ = C₂ := by
  have : Fintype G := Fintype.ofFinite G; classical
  have hsub : Finset.univ.filter (· ∈ C₁) ⊆ Finset.univ.filter (· ∈ C₂) :=
    fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle (Finset.mem_filter.mp hx).2⟩
  have hle' : (Finset.univ.filter (· ∈ C₂)).card ≤ (Finset.univ.filter (· ∈ C₁)).card := by
    simp only [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; omega
  ext x; simpa using Finset.ext_iff.mp (Finset.eq_of_subset_of_card_le hsub hle') x

private theorem exists_pow_lt_orderOf {G : Type*} [Group G] [Finite G] {g x : G}
    (hx : x ∈ Subgroup.zpowers g) : ∃ r < orderOf g, g ^ r = x := by
  rcases Subgroup.mem_zpowers_iff.mp hx with ⟨m, rfl⟩
  have hpos : (0 : ℤ) < orderOf g := Nat.cast_pos.mpr (orderOf_pos g)
  have hnn : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m hpos.ne'
  refine ⟨(m % (orderOf g : ℤ)).toNat, (Int.toNat_lt hnn).mpr (Int.emod_lt_of_pos m hpos), ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf]

private theorem orderOf_pow_prime_of_eq_pow {G : Type*} [Group G] [Finite G] {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) {g : G} (hg : orderOf g = p ^ k) :
    orderOf (g ^ p) = p ^ (k - 1) := by
  rw [orderOf_pow, hg, Nat.gcd_eq_right (dvd_pow_self p (by omega))]
  have hmul : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hmul, Nat.mul_div_cancel _ hp.pos]

private theorem not_lt_of_mem_maxSubgroups {G : Type*} [Group G] {S : Set (Subgroup G)}
    {C D : Subgroup G} (hC : C ∈ maxSubgroups S) (hDS : D ∈ S) : ¬ C < D :=
  fun hlt ↦ hlt.not_ge ((mem_maxSubgroups_iff.mp hC).2 D hDS hlt.le)

private theorem exists_gt_of_not_mem_maxSubgroups {G : Type*} [Group G] {S : Set (Subgroup G)}
    {C : Subgroup G} (hC : C ∈ S \ maxSubgroups S) : ∃ D ∈ S, C < D := by
  by_contra hno; push Not at hno; apply hC.2; rw [mem_maxSubgroups_iff]
  refine ⟨hC.1, fun D hDS hCD ↦ ?_⟩
  by_contra hnotle; exact hno D hDS (lt_of_le_of_ne hCD fun heq ↦ hnotle (heq ▸ le_rfl))

private theorem lt_zpowers_iff_le_zpowers_pow_prime {G : Type*} [Group G] [Finite G]
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {g : G} (hg : orderOf g = p ^ k) {C₀ : Subgroup G} :
    C₀ < Subgroup.zpowers g ↔ C₀ ≤ Subgroup.zpowers (g ^ p) := by
  have hord_gp : orderOf (g ^ p) = p ^ (k - 1) := orderOf_pow_prime_of_eq_pow hp hk hg
  have hlt_gp : Subgroup.zpowers (g ^ p) < Subgroup.zpowers g := by
    refine lt_of_le_of_ne
      (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) p)) fun heq ↦ ?_
    have hcard := congrArg (fun H : Subgroup G ↦ Nat.card H) heq
    rw [Nat.card_zpowers, Nat.card_zpowers, hord_gp, hg] at hcard
    exact (Nat.pow_lt_pow_right hp.one_lt (show k - 1 < k by omega)).ne hcard
  constructor
  · intro hlt x hxC₀
    rcases exists_pow_lt_orderOf (hlt.le hxC₀) with ⟨r, _, rfl⟩
    by_cases hpr : p ∣ r
    · rcases hpr with ⟨s, hs⟩
      rw [hs, pow_mul]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers (g ^ p)) s
    · exfalso
      have hcop : Nat.Coprime r (orderOf g) := by
        rw [hg]; exact (hp.coprime_iff_not_dvd.mpr hpr).symm.pow_right k
      have hbez := Nat.gcd_eq_gcd_ab r (orderOf g); rw [hcop.gcd_eq_one] at hbez
      have hg_eq : g = (g ^ r) ^ (Nat.gcdA r (orderOf g)) := by
        calc g = g ^ (1 : ℤ) := (zpow_one g).symm
          _ = g ^ ((r : ℤ) * Nat.gcdA r (orderOf g) +
                (orderOf g : ℤ) * Nat.gcdB r (orderOf g)) := by rw [← hbez]; simp
          _ = (g ^ r) ^ (Nat.gcdA r (orderOf g)) *
                (g ^ (orderOf g : ℤ)) ^ (Nat.gcdB r (orderOf g)) := by
                  rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast]
          _ = (g ^ r) ^ (Nat.gcdA r (orderOf g)) := by
                  rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
      exact hlt.not_ge (Subgroup.zpowers_le.mpr (hg_eq ▸ C₀.zpow_mem hxC₀ _))
  · exact fun hle ↦ lt_of_le_of_lt hle hlt_gp

private theorem isAlphaSetFor_pCyclicSubgroups_of_pow_eq_iff {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hpG : p ∣ Fintype.card G)
    (h : ∀ x ∈ sUnionSubgroups (pCyclicSubgroups G p),
      ∀ y ∈ sUnionSubgroups (pCyclicSubgroups G p), ∀ i : ℕ, 1 ≤ i →
        (x ^ (p ^ i) = y ^ (p ^ i) ↔ (x * y⁻¹) ^ (p ^ i) = 1)) :
    IsAlphaSetFor p (pCyclicSubgroups G p) := by
  rw [isAlphaSetFor_iff]
  refine ⟨hp, hpG, isHereditary_pCyclicSubgroups hp, Set.Subset.rfl, ?_⟩
  set S := pCyclicSubgroups G p
  have hdiv_mem : ∀ x ∈ sUnionSubgroups S, ∀ y ∈ sUnionSubgroups S,
      x * y⁻¹ ∈ sUnionSubgroups S := by
    intro x hx y hy
    rcases (mem_sUnion_pCyclicSubgroups_iff_pow hp).mp hx with ⟨a, ha⟩
    rcases (mem_sUnion_pCyclicSubgroups_iff_pow hp).mp hy with ⟨b, hb⟩
    let m := max a b + 1
    have hxm : x ^ (p ^ m) = 1 := by
      rcases Nat.pow_dvd_pow p (show a ≤ m by omega) with ⟨c, hc⟩; rw [hc, pow_mul, ha, one_pow]
    have hym : y ^ (p ^ m) = 1 := by
      rcases Nat.pow_dvd_pow p (show b ≤ m by omega) with ⟨c, hc⟩; rw [hc, pow_mul, hb, one_pow]
    exact (mem_sUnion_pCyclicSubgroups_iff_pow hp).mpr
      ⟨m, (h x hx y hy m (by omega)).mp (hxm.trans hym.symm)⟩
  have hmul_mem : ∀ x ∈ sUnionSubgroups S, ∀ y ∈ sUnionSubgroups S,
      x * y ∈ sUnionSubgroups S := by
    intro x hx y hy
    have h1 := one_mem_sUnion_of_isHereditary (isHereditary_pCyclicSubgroups (G := G) hp)
    have hyinv : y⁻¹ ∈ sUnionSubgroups S := by simpa using hdiv_mem 1 h1 y hy
    simpa using hdiv_mem x hx y⁻¹ hyinv
  intro i hi g _
  classical
  by_cases h0 : rootCount p i S g = 0
  · exact Or.inl h0
  · right
    rw [rootCount_eq_card_filter, ← ne_eq, Finset.card_ne_zero] at h0
    rcases h0 with ⟨x₀, hx₀⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
    rw [rootCount_eq_card_filter, solCount_eq_card_filter]
    refine Finset.card_bij (fun x _ ↦ x * x₀⁻¹) ?_ (fun _ _ _ _ ↦ mul_right_cancel) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hdiv_mem x hx.1 x₀ hx₀.1, (h x hx.1 x₀ hx₀.1 i hi).mp (hx.2.trans hx₀.2.symm)⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hzx₀ : z * x₀ ∈ sUnionSubgroups S := hmul_mem z hz.1 x₀ hx₀.1
      refine ⟨z * x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx₀, ?_⟩, by simp⟩
      exact ((h (z * x₀) hzx₀ x₀ hx₀.1 i hi).mpr (by simpa using hz.2)).trans hx₀.2

/-! ### 2. Examples and Closure Properties of $\alpha$-Groups -/

/-- Every finite group of prime exponent is an $\alpha$-group. -/
theorem isAlphaGroup_of_pow_prime_eq_one {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1) : IsAlphaGroup G := by
  rw [isAlphaGroup_iff]
  intro q hq hqG
  have hqp : q = p := by
    have : Fact q.Prime := ⟨hq⟩
    rcases exists_prime_orderOf_dvd_card q hqG with ⟨g, hg⟩
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hg ▸ orderOf_dvd_of_pow_eq_one (hexp g))
  rw [hqp, isAlphaSetFor_iff]
  refine ⟨hp, hqp ▸ hqG, isHereditary_pCyclicSubgroups hp, Set.Subset.rfl, ?_⟩
  intro i hi g _
  by_cases hg1 : g = 1
  · right; rw [hg1, rootCount_one]
  · left; classical
    rw [rootCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hmem
    have hmul : p ^ i = p * p ^ (i - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hi]
    exact hg1 (hmem.2.symm.trans (by rw [hmul, pow_mul, hexp x, one_pow]))

/-- A finite group `G` is an $\alpha$-group if for every prime divisor `p` of `#G`, every
$i \ge 1$, and all $x, y \in \cup \mathcal{C}_G^{(p)}$, we have
$x^{p^i} = y^{p^i} \iff (x y^{-1})^{p^i} = 1$. -/
theorem isAlphaGroup_of_pow_eq_iff_div_pow_eq_one {G : Type*} [Group G] [Fintype G]
    (h : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G →
      ∀ x ∈ sUnionSubgroups (pCyclicSubgroups G p),
      ∀ y ∈ sUnionSubgroups (pCyclicSubgroups G p),
      ∀ i : ℕ, 1 ≤ i → (x ^ (p ^ i) = y ^ (p ^ i) ↔ (x * y⁻¹) ^ (p ^ i) = 1)) :
    IsAlphaGroup G :=
  isAlphaGroup_iff.mpr fun p hp hpG ↦
    isAlphaSetFor_pCyclicSubgroups_of_pow_eq_iff hp hpG (h p hp hpG)

/-- For every odd positive integer `n`, the dihedral group `DihedralGroup n` of order `2 * n`
is an $\alpha$-group. -/
theorem isAlphaGroup_dihedral_of_odd {n : ℕ} [NeZero n] (hn : Odd n) :
    IsAlphaGroup (DihedralGroup n) := by
  rw [isAlphaGroup_iff]
  intro p hp hpG
  by_cases hp2 : p = 2
  · subst hp2; rw [isAlphaSetFor_iff]
    refine ⟨hp, hpG, isHereditary_pCyclicSubgroups hp, Set.Subset.rfl, ?_⟩
    have hsq : ∀ x ∈ sUnionSubgroups (pCyclicSubgroups (DihedralGroup n) 2), x ^ 2 = 1 := by
      intro x hx
      cases x with
      | sr j => rw [sq, DihedralGroup.sr_mul_self]
      | r j =>
        rcases (mem_sUnion_pCyclicSubgroups_iff_orderOf hp).mp hx with ⟨k, hk⟩
        have hdvd_n : orderOf (DihedralGroup.r j) ∣ n := orderOf_dvd_of_pow_eq_one
          (by rw [DihedralGroup.r_pow, ZMod.natCast_self, mul_zero, DihedralGroup.r_zero])
        have hk0 : k = 0 := by
          by_contra hk0
          have h2dvd : 2 ∣ n := (dvd_pow_self 2 hk0).trans (hk ▸ hdvd_n)
          rcases hn with ⟨m, hm⟩; omega
        rw [hk0, pow_zero] at hk; rw [orderOf_eq_one_iff.mp hk, one_pow]
    intro i hi g _
    by_cases hg1 : g = 1
    · right; rw [hg1, rootCount_one]
    · left; classical
      rw [rootCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      have hmul : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hi]
      exact hg1 (hx.2.symm.trans (by rw [hmul, pow_mul, hsq x hx.1, one_pow]))
  · refine isAlphaSetFor_pCyclicSubgroups_of_pow_eq_iff hp hpG ?_
    have hrot : ∀ x ∈ sUnionSubgroups (pCyclicSubgroups (DihedralGroup n) p),
        ∃ j : ZMod n, x = DihedralGroup.r j := by
      intro x hx
      cases x with
      | r j => exact ⟨j, rfl⟩
      | sr j =>
        exfalso
        rcases (mem_sUnion_pCyclicSubgroups_iff_orderOf hp).mp hx with ⟨k, hk⟩
        rw [DihedralGroup.orderOf_sr] at hk
        have hkpos : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hk; omega
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          ((dvd_pow_self p hkpos).trans (hk ▸ dvd_refl 2)))
    intro x hx y hy i _
    rcases hrot x hx with ⟨a, rfl⟩; rcases hrot y hy with ⟨b, rfl⟩
    have hcomm : Commute (DihedralGroup.r a) (DihedralGroup.r b)⁻¹ := by
      rw [DihedralGroup.inv_r, Commute, SemiconjBy, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r,
        add_comm]
    rw [hcomm.mul_pow, inv_pow, mul_inv_eq_one]

/-- The dihedral group `DihedralGroup 3` is not nilpotent (providing a concrete non-nilpotent
$\alpha$-group together with `isAlphaGroup_dihedral_of_odd`). -/
theorem not_isNilpotent_dihedral_three : ¬ Group.IsNilpotent (DihedralGroup 3) := fun hnil ↦
  @Group.IsNilpotent.center_ne_bot (DihedralGroup 3) _ _ hnil
    (DihedralGroup.center_eq_bot_of_odd_ne_one (by decide : Odd 3) (by decide : (3 : ℕ) ≠ 1))

private theorem rootCount_pCyclicSubgroups_eq_zero_or_solCount {A : Type*} [Group A] [Fintype A]
    (hA : IsAlphaGroup A) {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : 1 ≤ i) {a : A}
    (ha : a ∈ sUnionSubgroups (pCyclicSubgroups A p)) :
    rootCount p i (pCyclicSubgroups A p) a = 0 ∨
      rootCount p i (pCyclicSubgroups A p) a = solCount p i (pCyclicSubgroups A p) := by
  by_cases hdvd : p ∣ Fintype.card A
  · exact (isAlphaSetFor_iff.mp ((isAlphaGroup_iff.mp hA) p hp hdvd)).2.2.2.2 i hi a ha
  · right
    rcases (mem_sUnion_pCyclicSubgroups_iff_orderOf hp).mp ha with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hk0; exact hdvd ((dvd_pow_self p hk0).trans (hk ▸ orderOf_dvd_card))
    rw [hk0, pow_zero] at hk; rw [orderOf_eq_one_iff.mp hk, rootCount_one]

/-- The direct product of two $\alpha$-groups is an $\alpha$-group. -/
theorem isAlphaGroup_prod {G₁ G₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    (h₁ : IsAlphaGroup G₁) (h₂ : IsAlphaGroup G₂) : IsAlphaGroup (G₁ × G₂) := by
  rw [isAlphaGroup_iff]; intro p hp hpG; rw [isAlphaSetFor_iff]
  refine ⟨hp, hpG, isHereditary_pCyclicSubgroups hp, Set.Subset.rfl, ?_⟩
  have hmem_prod : ∀ x : G₁ × G₂,
      x ∈ sUnionSubgroups (pCyclicSubgroups (G₁ × G₂) p) ↔
        x.1 ∈ sUnionSubgroups (pCyclicSubgroups G₁ p) ∧
          x.2 ∈ sUnionSubgroups (pCyclicSubgroups G₂ p) := by
    intro x
    rw [mem_sUnion_pCyclicSubgroups_iff_pow hp, mem_sUnion_pCyclicSubgroups_iff_pow hp,
      mem_sUnion_pCyclicSubgroups_iff_pow hp]
    refine ⟨fun ⟨k, hk⟩ ↦ by rw [Prod.ext_iff] at hk; exact ⟨⟨k, hk.1⟩, ⟨k, hk.2⟩⟩,
      fun ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ ↦ ⟨max k₁ k₂, Prod.ext ?_ ?_⟩⟩
    · rcases Nat.pow_dvd_pow p (le_max_left k₁ k₂) with ⟨c, hc⟩; simp [hc, pow_mul, hk₁]
    · rcases Nat.pow_dvd_pow p (le_max_right k₁ k₂) with ⟨c, hc⟩; simp [hc, pow_mul, hk₂]
  have hroot_prod : ∀ (i : ℕ) (g : G₁ × G₂),
      rootCount p i (pCyclicSubgroups (G₁ × G₂) p) g =
        rootCount p i (pCyclicSubgroups G₁ p) g.1 *
          rootCount p i (pCyclicSubgroups G₂ p) g.2 := by
    intro i g; classical
    rw [rootCount_eq_card_filter, rootCount_eq_card_filter, rootCount_eq_card_filter,
      ← Finset.card_product]
    congr 1; ext ⟨x₁, x₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, hmem_prod,
      Prod.pow_def, Prod.ext_iff]; tauto
  intro i hi g hg
  rw [hroot_prod, ← rootCount_one, hroot_prod, Prod.fst_one, Prod.snd_one,
    rootCount_one, rootCount_one]
  have hg' := (hmem_prod g).mp hg
  rcases rootCount_pCyclicSubgroups_eq_zero_or_solCount h₁ hp hi hg'.1 with h10 | h1s <;>
    rcases rootCount_pCyclicSubgroups_eq_zero_or_solCount h₂ hp hi hg'.2 with h20 | h2s
  · left; simp [h10]
  · left; simp [h10]
  · left; simp [h20]
  · right; simp [h1s, h2s]

/-! ### 3. Removing Maximal Subgroups (Proposition `betas`) -/

private theorem isHereditary_sdiff_maxSubgroups {G : Type*} [Group G] {S : Set (Subgroup G)}
    (hH : IsHereditary S) (hne : (S \ maxSubgroups S).Nonempty) :
    IsHereditary (S \ maxSubgroups S) := by
  rw [isHereditary_iff] at hH ⊢
  refine ⟨hne, Set.sdiff_subset.trans hH.2.1, fun C hC C₀ hle ↦ ⟨hH.2.2 C hC.1 C₀ hle, ?_⟩⟩
  intro hmax; apply hC.2; rw [mem_maxSubgroups_iff] at hmax ⊢
  exact ⟨hC.1, fun D hD hCD ↦ (hmax.2 D hD (hle.trans hCD)).trans hle⟩

private theorem mem_sUnion_sdiff_maxSubgroups_iff {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    (hne : (S \ maxSubgroups S).Nonempty) {h : G} :
    h ∈ sUnionSubgroups (S \ maxSubgroups S) ↔ ∃ y ∈ sUnionSubgroups S, y ^ p = h := by
  rcases isAlphaSetFor_iff.mp hS with ⟨hp, _, hH, hSub, _⟩
  constructor
  · intro hh
    rcases mem_sUnionSubgroups_iff.mp hh with ⟨C, hC, hhC⟩
    rcases exists_gt_of_not_mem_maxSubgroups hC with ⟨D, hDS, hCD⟩
    have hDne : D ≠ ⊥ := fun h0 ↦ not_lt_bot (h0 ▸ hCD)
    rcases exists_gen_prime_pow_of_ne_bot (hSub hDS) hDne with ⟨g, k, hk1, rfl, hk⟩
    have hCle := (lt_zpowers_iff_le_zpowers_pow_prime hp hk1 hk).mp hCD
    rcases Subgroup.mem_zpowers_iff.mp (hCle hhC) with ⟨m, hm⟩
    refine ⟨g ^ m, mem_sUnionSubgroups_iff.mpr ⟨Subgroup.zpowers g, hDS,
      Subgroup.zpow_mem _ (Subgroup.mem_zpowers g) m⟩, ?_⟩
    calc (g ^ m) ^ p = g ^ (m * (p : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
      _ = (g ^ p) ^ m := by rw [mul_comm, zpow_mul, zpow_natCast]
      _ = h := hm
  · rintro ⟨y, hy, rfl⟩
    by_cases hy1 : y = 1
    · rw [hy1, one_pow]
      exact one_mem_sUnion_of_isHereditary (isHereditary_sdiff_maxSubgroups hH hne)
    · have hDy : Subgroup.zpowers y ∈ S := zpowers_mem_of_mem_sUnion hH hy
      rcases orderOf_mem_sUnion_prime_pow hp hSub hy with ⟨k, hk⟩
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦
        hy1 (orderOf_eq_one_iff.mp (by rwa [h0, pow_zero] at hk))
      have hlt : Subgroup.zpowers (y ^ p) < Subgroup.zpowers y :=
        (lt_zpowers_iff_le_zpowers_pow_prime hp hk1 hk).mpr le_rfl
      exact mem_sUnionSubgroups_iff.mpr
        ⟨Subgroup.zpowers (y ^ p), ⟨(isHereditary_iff.mp hH).2.2 _ hDy _ hlt.le,
          fun hmax ↦ not_lt_of_mem_maxSubgroups hmax hDy hlt⟩, Subgroup.mem_zpowers (y ^ p)⟩

private theorem rootCount_sdiff_maxSubgroups_mul {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    (hne : (S \ maxSubgroups S).Nonempty) (i : ℕ) (g : G) :
    rootCount p i (S \ maxSubgroups S) g * solCount p 1 S = rootCount p (i + 1) S g := by
  classical
  set S' := S \ maxSubgroups S
  set A := Finset.univ.filter (fun y : G ↦ y ∈ sUnionSubgroups S ∧ y ^ (p ^ (i + 1)) = g)
  set B := Finset.univ.filter (fun x : G ↦ x ∈ sUnionSubgroups S' ∧ x ^ (p ^ i) = g)
  rw [rootCount_eq_card_filter, rootCount_eq_card_filter]
  change B.card * solCount p 1 S = A.card
  have hmaps : ∀ y ∈ A, y ^ p ∈ B := by
    intro y hy; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨(mem_sUnion_sdiff_maxSubgroups_iff hS hne).mpr ⟨y, hy.1, rfl⟩,
      by rw [← pow_mul, mul_comm p, ← pow_succ, hy.2]⟩
  have hfiber : ∀ x ∈ B, (A.filter (fun y ↦ y ^ p = x)).card = solCount p 1 S := by
    intro x hx; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have heq : A.filter (fun y ↦ y ^ p = x) =
        Finset.univ.filter (fun y : G ↦ y ∈ sUnionSubgroups S ∧ y ^ (p ^ 1) = x) := by
      ext y; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, pow_one]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
        fun h ↦ ⟨⟨h.1, by rw [pow_succ, mul_comm, pow_mul, h.2, hx.2]⟩, h.2⟩⟩
    rw [heq, ← rootCount_eq_card_filter]
    have hxS : x ∈ sUnionSubgroups S := by
      rcases mem_sUnionSubgroups_iff.mp hx.1 with ⟨C, hC, hxC⟩
      exact mem_sUnionSubgroups_iff.mpr ⟨C, hC.1, hxC⟩
    have hne0 : rootCount p 1 S x ≠ 0 := by
      rw [rootCount_eq_card_filter, Finset.card_ne_zero]
      rcases (mem_sUnion_sdiff_maxSubgroups_iff hS hne).mp hx.1 with ⟨y, hyS, hyx⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyS, by simpa using hyx⟩⟩
    exact ((isAlphaSetFor_iff.mp hS).2.2.2.2 1 le_rfl x hxS).resolve_left hne0
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
    smul_eq_mul]

/-- Removing the maximal subgroups from an $\alpha$-set leaves an $\alpha$-set whenever the
difference is nonempty. -/
theorem isAlphaSetFor_sdiff_maxSubgroups {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    (hne : (S \ maxSubgroups S).Nonempty) : IsAlphaSetFor p (S \ maxSubgroups S) := by
  rcases isAlphaSetFor_iff.mp hS with ⟨hp, hpG, hH, hSub, hroot⟩
  rw [isAlphaSetFor_iff]
  refine ⟨hp, hpG, isHereditary_sdiff_maxSubgroups hH hne, Set.sdiff_subset.trans hSub, ?_⟩
  intro i hi g hg
  have hpos : 0 < solCount p 1 S := solCount_pos_of_isHereditary 1 hH
  have hmul := rootCount_sdiff_maxSubgroups_mul hS hne i g
  have hmul1 := rootCount_sdiff_maxSubgroups_mul hS hne i 1
  rw [rootCount_one, rootCount_one] at hmul1
  have hgS : g ∈ sUnionSubgroups S := by
    rcases mem_sUnionSubgroups_iff.mp hg with ⟨C, hC, hgC⟩
    exact mem_sUnionSubgroups_iff.mpr ⟨C, hC.1, hgC⟩
  rcases hroot (i + 1) (by omega) g hgS with h0 | hs
  · left; rw [h0] at hmul; exact (Nat.mul_eq_zero.mp hmul).resolve_right hpos.ne'
  · right; rw [hs, ← hmul1] at hmul; exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Multiplicative form of the solution-count recurrence for `S \ maxSubgroups S`. -/
theorem solCount_mul_sdiff_maxSubgroups {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    (hne : (S \ maxSubgroups S).Nonempty) (i : ℕ) (_ : 1 ≤ i) :
    solCount p i (S \ maxSubgroups S) * solCount p 1 S = solCount p (i + 1) S := by
  have h := rootCount_sdiff_maxSubgroups_mul hS hne i 1
  rwa [rootCount_one, rootCount_one] at h

/-- Division form of the solution-count recurrence for `S \ maxSubgroups S`. -/
theorem solCount_sdiff_maxSubgroups {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    (hne : (S \ maxSubgroups S).Nonempty) (i : ℕ) (hi : 1 ≤ i) :
    solCount p i (S \ maxSubgroups S) = solCount p (i + 1) S / solCount p 1 S :=
  Nat.eq_div_of_mul_eq_left
    (solCount_pos_of_isHereditary 1 (isAlphaSetFor_iff.mp hS).2.2.1).ne'
    (solCount_mul_sdiff_maxSubgroups hS hne i hi)

/-! ### 4. Counting $p$-Covers of Non-Maximal Subgroups (Lemma `lm3`) -/

/-- For a nontrivial non-maximal subgroup `C` in an $\alpha$-set `S`, the number of subgroups in
`S` containing `C` with index `p`, multiplied by `p`, equals `solCount p 1 S`. -/
theorem card_pCovers_of_ne_bot {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    {C : Subgroup G} (hC : C ∈ S \ maxSubgroups S) (hCne : C ≠ ⊥) :
    Nat.card {C₀ : Subgroup G // C₀ ∈ S ∧ Nat.card C₀ = p * Nat.card C ∧ C ≤ C₀} * p =
      solCount p 1 S := by
  classical
  rcases isAlphaSetFor_iff.mp hS with ⟨hp, _, hH, hSub, hroot⟩
  rcases exists_gen_prime_pow_of_ne_bot (hSub hC.1) hCne with ⟨θ, k, hk1, hCeq, hk_ord⟩
  have hk : Nat.card C = p ^ k := by rw [hCeq, Nat.card_zpowers, hk_ord]
  have hθ_in_S' : θ ∈ sUnionSubgroups (S \ maxSubgroups S) :=
    mem_sUnionSubgroups_iff.mpr ⟨C, hC, hCeq ▸ Subgroup.mem_zpowers θ⟩
  have hθ_in_S : θ ∈ sUnionSubgroups S :=
    mem_sUnionSubgroups_iff.mpr ⟨C, hC.1, hCeq ▸ Subgroup.mem_zpowers θ⟩
  have hroot_θ : rootCount p 1 S θ = solCount p 1 S := by
    have hne0 : rootCount p 1 S θ ≠ 0 := by
      rw [rootCount_eq_card_filter, Finset.card_ne_zero]
      rcases (mem_sUnion_sdiff_maxSubgroups_iff hS ⟨C, hC⟩).mp hθ_in_S' with ⟨y, hyS, hyθ⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyS, by simpa using hyθ⟩⟩
    exact (hroot 1 le_rfl θ hθ_in_S).resolve_left hne0
  set K := {C₀ : Subgroup G // C₀ ∈ S ∧ Nat.card C₀ = p * Nat.card C ∧ C ≤ C₀}
  set X := Finset.univ.filter (fun g : G ↦ g ∈ sUnionSubgroups S ∧ g ^ p = θ)
  have hXcard : X.card = solCount p 1 S := by
    rw [← hroot_θ, rootCount_eq_card_filter]; congr 1; ext g; simp [X]
  have hord_of_X : ∀ g ∈ X, orderOf g = p ^ (k + 1) := by
    intro g hg; simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rcases orderOf_mem_sUnion_prime_pow hp hSub hg.1 with ⟨m, hm⟩
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, pow_zero] at hm
      have hθ1 : θ = 1 := by rw [← hg.2, orderOf_eq_one_iff.mp hm, one_pow]
      rw [hθ1, orderOf_one] at hk_ord
      exact (one_lt_pow₀ hp.one_lt (by omega)).ne hk_ord
    have hord_gp : orderOf (g ^ p) = p ^ (m - 1) := orderOf_pow_prime_of_eq_pow hp hm1 hm
    rw [hg.2, hk_ord] at hord_gp
    have hmeq : m - 1 = k := (Nat.pow_right_injective hp.two_le hord_gp).symm
    rw [hm, show m = k + 1 by omega]
  let Kfin : Finset (Subgroup G) :=
    Finset.univ.filter (fun C₀ : Subgroup G ↦ C₀ ∈ S ∧ Nat.card C₀ = p * Nat.card C ∧ C ≤ C₀)
  have hmaps : ∀ g ∈ X, Subgroup.zpowers g ∈ Kfin := by
    intro g hg; have hg' := Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, zpowers_mem_of_mem_sUnion hH hg'.2.1,
      by rw [Nat.card_zpowers, hord_of_X g hg, hk, pow_succ'], ?_⟩
    rw [hCeq, Subgroup.zpowers_le, ← hg'.2.2]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g) p
  have hfiber : ∀ C₀ ∈ Kfin, (X.filter (fun g ↦ Subgroup.zpowers g = C₀)).card = p := by
    intro C₀ hC₀; rcases (Finset.mem_filter.mp hC₀).2 with ⟨hC₀S, hC₀card, hCC₀⟩
    rcases exists_gen_of_isCyclic (mem_pCyclicSubgroups_iff.mp (hSub hC₀S)).1 with ⟨a, rfl⟩
    have ha_ord : orderOf a = p ^ (k + 1) := by rw [← Nat.card_zpowers, hC₀card, hk, pow_succ']
    have hClt : C < Subgroup.zpowers a := lt_of_le_of_ne hCC₀ fun heq ↦
      (lt_mul_of_one_lt_left (pow_pos hp.pos k) hp.one_lt).ne (by rwa [← heq, hk] at hC₀card)
    have hCle := (lt_zpowers_iff_le_zpowers_pow_prime hp (by omega) ha_ord).mp hClt
    rcases Subgroup.mem_zpowers_iff.mp (hCle (hCeq ▸ Subgroup.mem_zpowers θ)) with ⟨m, hm⟩
    set g₀ : G := a ^ m
    have hg₀_pow : g₀ ^ p = θ := by
      calc (a ^ m) ^ p = a ^ (m * (p : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
        _ = (a ^ p) ^ m := by rw [mul_comm, zpow_mul, zpow_natCast]
        _ = θ := hm
    have hg₀_mem : g₀ ∈ Subgroup.zpowers a := Subgroup.zpow_mem _ (Subgroup.mem_zpowers a) m
    have hg₀X : g₀ ∈ X := Finset.mem_filter.mpr
      ⟨Finset.mem_univ g₀, mem_sUnionSubgroups_iff.mpr ⟨_, hC₀S, hg₀_mem⟩, hg₀_pow⟩
    have hg₀_ord : orderOf g₀ = p ^ (k + 1) := hord_of_X g₀ hg₀X
    have hg₀_gen : Subgroup.zpowers g₀ = Subgroup.zpowers a :=
      subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr hg₀_mem)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hg₀_ord, ha_ord])
    rw [← Fintype.card_fin p]
    refine (Finset.card_bij (fun (s : Fin p) _ ↦ g₀ ^ (s.1 * p ^ k + 1)) ?_ ?_ ?_).symm
    · intro s _
      set r := s.1 * p ^ k + 1
      have hgr_pow : (g₀ ^ r) ^ p = θ := by
        rw [← pow_mul, show r * p = p ^ (k + 1) * s.1 + p by ring, pow_add, pow_mul,
          ← hg₀_ord, pow_orderOf_eq_one, one_pow, one_mul, hg₀_pow]
      have hgr_mem : g₀ ^ r ∈ Subgroup.zpowers a := Subgroup.pow_mem _ hg₀_mem r
      have hgrX : g₀ ^ r ∈ X := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mem_sUnionSubgroups_iff.mpr ⟨_, hC₀S, hgr_mem⟩, hgr_pow⟩
      exact Finset.mem_filter.mpr ⟨hgrX, subgroup_eq_of_le_of_card_eq
        (Subgroup.zpowers_le.mpr hgr_mem)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_of_X _ hgrX, ha_ord])⟩
    · intro s₁ _ s₂ _ heq
      have hmod : s₁.1 * p ^ k + 1 ≡ s₂.1 * p ^ k + 1 [MOD p * p ^ k] := by
        rw [← pow_succ', ← hg₀_ord]; exact pow_eq_pow_iff_modEq.mp heq
      have hmodp := Nat.ModEq.mul_right_cancel' (pow_pos hp.pos k).ne'
        (Nat.ModEq.add_right_cancel' 1 hmod)
      exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt s₁.2, Nat.mod_eq_of_lt s₂.2] at hmodp)
    · intro g hg; simp only [Finset.mem_filter] at hg
      rcases exists_pow_lt_orderOf (by rw [hg₀_gen, ← hg.2]; exact Subgroup.mem_zpowers g) with
        ⟨r, hr_lt, hgr⟩
      rw [hg₀_ord] at hr_lt
      have hθr : θ ^ r = θ ^ 1 := calc
        θ ^ r = (g₀ ^ p) ^ r := by rw [hg₀_pow]
        _ = (g₀ ^ r) ^ p := by rw [← pow_mul, mul_comm, pow_mul]
        _ = g ^ p := by rw [hgr]
        _ = θ ^ 1 := by rw [(Finset.mem_filter.mp hg.1).2.2, pow_one]
      have hmod : r ≡ 1 [MOD p ^ k] := by rw [← hk_ord]; exact pow_eq_pow_iff_modEq.mp hθr
      have hr_mod : r % p ^ k = 1 := by
        rwa [Nat.ModEq, Nat.mod_eq_of_lt (one_lt_pow₀ hp.one_lt (by omega))] at hmod
      have hs_lt : r / p ^ k < p := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos k)]; rwa [← pow_succ']
      refine ⟨⟨r / p ^ k, hs_lt⟩, Finset.mem_univ _, ?_⟩
      have hreq : r / p ^ k * p ^ k + 1 = r := by
        have := Nat.div_add_mod r (p ^ k); rwa [hr_mod, mul_comm] at this
      dsimp only; rw [hreq, hgr]
  have hKcard : Nat.card K = Kfin.card := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hKcard, ← hXcard, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
    Finset.sum_const, smul_eq_mul]

/-- Division form of `card_pCovers_of_ne_bot`. -/
theorem card_pCovers_of_ne_bot_eq_div {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    {C : Subgroup G} (hC : C ∈ S \ maxSubgroups S) (hCne : C ≠ ⊥) :
    Nat.card {C₀ : Subgroup G // C₀ ∈ S ∧ Nat.card C₀ = p * Nat.card C ∧ C ≤ C₀} =
      solCount p 1 S / p :=
  Nat.eq_div_of_mul_eq_left (isAlphaSetFor_iff.mp hS).1.ne_zero
    (card_pCovers_of_ne_bot hS hC hCne)

/-- For the trivial subgroup in an $\alpha$-set `S`, the number of subgroups of order `p` in `S`
multiplied by `p - 1` equals `solCount p 1 S - 1`. -/
theorem card_pCovers_of_eq_bot {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    (_ : (⊥ : Subgroup G) ∈ S \ maxSubgroups S) :
    Nat.card {C₀ : Subgroup G //
      C₀ ∈ S ∧ Nat.card C₀ = p * Nat.card (⊥ : Subgroup G) ∧ (⊥ : Subgroup G) ≤ C₀} * (p - 1) =
      solCount p 1 S - 1 := by
  classical
  rcases isAlphaSetFor_iff.mp hS with ⟨hp, _, hH, _, _⟩
  set K := {C₀ : Subgroup G //
    C₀ ∈ S ∧ Nat.card C₀ = p * Nat.card (⊥ : Subgroup G) ∧ (⊥ : Subgroup G) ≤ C₀}
  set Kfin : Finset (Subgroup G) := Finset.univ.filter (fun C₀ : Subgroup G ↦
    C₀ ∈ S ∧ Nat.card C₀ = p * Nat.card (⊥ : Subgroup G) ∧ (⊥ : Subgroup G) ≤ C₀)
  set X := Finset.univ.filter (fun g : G ↦ g ∈ sUnionSubgroups S ∧ g ^ p = 1 ∧ g ≠ 1)
  have hXcard : X.card = solCount p 1 S - 1 := by
    rw [solCount_eq_card_filter]
    set A := Finset.univ.filter (fun g : G ↦ g ∈ sUnionSubgroups S ∧ g ^ (p ^ 1) = 1)
    have h1A : (1 : G) ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 1, one_mem_sUnion_of_isHereditary hH, one_pow _⟩
    have hXeq : X = A.erase 1 := by
      ext g
      simp only [X, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, pow_one]
      tauto
    rw [hXeq, Finset.card_erase_of_mem h1A]
  have hmaps : ∀ g ∈ X, Subgroup.zpowers g ∈ Kfin := by
    intro g hg; rcases (Finset.mem_filter.mp hg).2 with ⟨hgS, hgpow, hne1⟩
    have hord : orderOf g = p := ((Nat.dvd_prime hp).mp
      (orderOf_dvd_of_pow_eq_one hgpow)).resolve_left (fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, zpowers_mem_of_mem_sUnion hH hgS, ?_, bot_le⟩
    rw [Nat.card_zpowers, hord, Subgroup.card_bot, mul_one]
  have hfiber : ∀ C₀ ∈ Kfin, (X.filter (fun g ↦ Subgroup.zpowers g = C₀)).card = p - 1 := by
    intro C₀ hC₀; rcases (Finset.mem_filter.mp hC₀).2 with ⟨hC₀S, hC₀card', _⟩
    have hC₀card : Nat.card C₀ = p := by simpa [Subgroup.card_bot] using hC₀card'
    have hset : X.filter (fun g ↦ Subgroup.zpowers g = C₀) =
        (Finset.univ.filter (fun g : G ↦ g ∈ C₀)).erase 1 := by
      ext g; simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, _, hne1⟩, h⟩ ↦ ⟨hne1, h ▸ Subgroup.mem_zpowers g⟩, fun ⟨hne1, hgC₀⟩ ↦ ?_⟩
      have hord_dvd : orderOf g ∣ p := by
        rw [← hC₀card, ← Nat.card_zpowers]
        exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hgC₀)
      have hord : orderOf g = p :=
        ((Nat.dvd_prime hp).mp hord_dvd).resolve_left (fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1))
      exact ⟨⟨mem_sUnionSubgroups_iff.mpr ⟨C₀, hC₀S, hgC₀⟩, hord ▸ pow_orderOf_eq_one g, hne1⟩,
        subgroup_eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr hgC₀)
          (by rw [Nat.card_zpowers, hord, hC₀card])⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, C₀.one_mem⟩),
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hC₀card]
  have hKcard : Nat.card K = Kfin.card := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hKcard, ← hXcard, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
    Finset.sum_const, smul_eq_mul]

/-- Division form of `card_pCovers_of_eq_bot`. -/
theorem card_pCovers_of_eq_bot_eq_div {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    (hC : (⊥ : Subgroup G) ∈ S \ maxSubgroups S) :
    Nat.card {C₀ : Subgroup G //
      C₀ ∈ S ∧ Nat.card C₀ = p * Nat.card (⊥ : Subgroup G) ∧ (⊥ : Subgroup G) ≤ C₀} =
      (solCount p 1 S - 1) / (p - 1) :=
  Nat.eq_div_of_mul_eq_left (Nat.sub_ne_zero_of_lt (isAlphaSetFor_iff.mp hS).1.one_lt)
    (card_pCovers_of_eq_bot hS hC)

/-! ### 5. Order Multiplicities in $\alpha$-Sets and Remark `rmk1` -/

private theorem inducedOrderMultiset_count_eq_card_filter {G : Type*} [Group G] [Fintype G]
    (S : Set (Subgroup G)) (d : ℕ) [DecidablePred (· ∈ sUnionSubgroups S)] :
    (inducedOrderMultiset S).count d =
      (Finset.univ.filter (fun g : G ↦ g ∈ sUnionSubgroups S ∧ orderOf g = d)).card := by
  rw [inducedOrderMultiset_eq_map, Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  congr 1; rw [Multiset.filter_filter]; congr 1; ext g
  exact and_comm.trans (and_congr_right fun _ ↦ eq_comm)

/-- The multiplicity of `1` in the induced order multiset of an $\alpha$-set is `1`. -/
theorem inducedOrderMultiset_count_one_of_isAlphaSetFor {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S) :
    (inducedOrderMultiset S).count 1 = 1 := by
  classical
  rw [inducedOrderMultiset_count_eq_card_filter]
  have heq : Finset.univ.filter (fun g : G ↦ g ∈ sUnionSubgroups S ∧ orderOf g = 1) = {1} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      orderOf_eq_one_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ by
      subst h; exact ⟨one_mem_sUnion_of_isHereditary (isAlphaSetFor_iff.mp hS).2.2.1, rfl⟩⟩
  rw [heq, Finset.card_singleton]

/-- Non-prime-power orders have multiplicity `0` in the induced order multiset of an
$\alpha$-set. -/
theorem inducedOrderMultiset_count_eq_zero_of_not_prime_pow {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    {d : ℕ} (hd : ∀ k : ℕ, d ≠ p ^ k) :
    (inducedOrderMultiset S).count d = 0 := by
  classical
  rcases isAlphaSetFor_iff.mp hS with ⟨hp, _, _, hSub, _⟩
  rw [inducedOrderMultiset_count_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g _ ⟨hgS, hord⟩
  rcases orderOf_mem_sUnion_prime_pow hp hSub hgS with ⟨k, hk⟩
  exact hd k (hord.symm.trans hk)

/-- Repaired multiplicity formula for prime-power orders in an $\alpha$-set (correcting the
$i = 1$ off-by-one in Remark `rmk1`): the count of elements of order `p ^ i` is
`solCount p 1 S - 1` for `i = 1` and `solCount p i S - solCount p (i - 1) S` for `i > 1`. -/
theorem inducedOrderMultiset_count_prime_pow_of_isAlphaSetFor {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S) {i : ℕ} (hi : 1 ≤ i) :
    (inducedOrderMultiset S).count (p ^ i) =
      if i = 1 then solCount p 1 S - 1 else solCount p i S - solCount p (i - 1) S := by
  classical
  rcases isAlphaSetFor_iff.mp hS with ⟨hp, _, hH, _, _⟩
  set A := Finset.univ.filter (fun g : G ↦ g ∈ sUnionSubgroups S ∧ g ^ (p ^ i) = 1)
  set B := Finset.univ.filter (fun g : G ↦ g ∈ sUnionSubgroups S ∧ g ^ (p ^ (i - 1)) = 1)
  set C := Finset.univ.filter (fun g : G ↦ g ∈ sUnionSubgroups S ∧ orderOf g = p ^ i)
  have hBA : B ⊆ A := by
    intro g hg; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rcases Nat.pow_dvd_pow p (Nat.sub_le i 1) with ⟨c, hc⟩
    exact ⟨hg.1, by rw [hc, pow_mul, hg.2, one_pow]⟩
  have hCeq : C = A \ B := by
    ext g
    simp only [A, B, C, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hgS, hord⟩
      refine ⟨⟨hgS, hord ▸ pow_orderOf_eq_one g⟩, fun ⟨_, hpow⟩ ↦ ?_⟩
      have hle := Nat.le_of_dvd (pow_pos hp.pos _) (hord ▸ orderOf_dvd_of_pow_eq_one hpow)
      exact (Nat.pow_lt_pow_right hp.one_lt (show i - 1 < i by omega)).not_ge hle
    · rintro ⟨⟨hgS, hpowi⟩, hnotB⟩
      rcases (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpowi) with ⟨m, hmle, hm⟩
      refine ⟨hgS, ?_⟩
      by_cases hmi : m = i
      · exact hmi ▸ hm
      · exfalso; apply hnotB
        rcases Nat.pow_dvd_pow p (show m ≤ i - 1 by omega) with ⟨c, hc⟩
        exact ⟨hgS, by rw [hc, pow_mul, ← hm, pow_orderOf_eq_one, one_pow]⟩
  have hcount :
      (inducedOrderMultiset S).count (p ^ i) = solCount p i S - solCount p (i - 1) S := by
    rw [inducedOrderMultiset_count_eq_card_filter, solCount_eq_card_filter,
      solCount_eq_card_filter]
    change C.card = A.card - B.card
    rw [hCeq, Finset.card_sdiff_of_subset hBA]
  rw [hcount]
  split_ifs with hi1
  · subst hi1; congr 1
    rw [solCount_eq_card_filter]
    have h0 : Finset.univ.filter (fun x : G ↦ x ∈ sUnionSubgroups S ∧ x ^ (p ^ 0) = 1) = {1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, pow_zero,
        pow_one]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨one_mem_sUnion_of_isHereditary hH, rfl⟩⟩
    rw [h0, Finset.card_singleton]
  · rfl

/-- Disproof of the literal $i = 1$ statement of Remark `rmk1` (which omits subtracting `1` for
the identity element): for `G = Multiplicative (ZMod 2)` and `p = 2`, the cyclic subgroup family
`pCyclicSubgroups G 2` is an $\alpha$-set with `(inducedOrderMultiset S).count 2 = 1 ≠ 2`. -/
theorem remark_rmk1_literal_false :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (p : ℕ) (S : Set (Subgroup G)),
      IsAlphaSetFor p S ∧ (inducedOrderMultiset S).count (p ^ 1) ≠ solCount p 1 S := by
  let G := Multiplicative (ZMod 2)
  have hexp : ∀ g : G, g ^ 2 = 1 := by
    intro g; change Multiplicative.toAdd (g ^ 2) = 0; rw [toAdd_pow]; revert g; decide
  have hαG : IsAlphaGroup G := isAlphaGroup_of_pow_prime_eq_one Nat.prime_two hexp
  have hcard : Fintype.card G = 2 := by change Fintype.card (ZMod 2) = 2; exact ZMod.card 2
  have hS : IsAlphaSetFor 2 (pCyclicSubgroups G 2) :=
    (isAlphaGroup_iff.mp hαG) 2 Nat.prime_two (by rw [hcard])
  refine ⟨G, inferInstance, inferInstance, 2, pCyclicSubgroups G 2, hS, ?_⟩
  rw [inducedOrderMultiset_count_prime_pow_of_isAlphaSetFor hS le_rfl]
  simp only [ite_true]
  have hpos := solCount_pos_of_isHereditary (p := 2) 1 (isAlphaSetFor_iff.mp hS).2.2.1
  omega

/-! ### 6. Isomorphism of Cyclic Subgroup Digraphs for $\alpha$-Sets (Lemma `lemabetas`) -/

private theorem solCount_eq_sum_count {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S) (i : ℕ) :
    solCount p i S = ∑ k ∈ Finset.range (i + 1), (inducedOrderMultiset S).count (p ^ k) := by
  classical
  have hp : p.Prime := (isAlphaSetFor_iff.mp hS).1
  rw [solCount_eq_card_filter]
  set A := Finset.univ.filter (fun x : G ↦ x ∈ sUnionSubgroups S ∧ x ^ (p ^ i) = 1)
  have hcard : A.card = ∑ k ∈ Finset.range (i + 1),
      (Finset.univ.filter (fun x : G ↦ x ∈ sUnionSubgroups S ∧ orderOf x = p ^ k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      refine ⟨fun ⟨hxS, hpow⟩ ↦ ?_, fun ⟨k, hk, hxS, hord⟩ ↦ ?_⟩
      · rcases (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow) with ⟨k, hk, hord⟩
        exact ⟨k, Nat.lt_succ_of_le hk, hxS, hord⟩
      · rcases Nat.pow_dvd_pow p (Nat.lt_succ_iff.mp hk) with ⟨c, hc⟩
        exact ⟨hxS, by rw [hc, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]⟩
    · intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hne (Nat.pow_right_injective hp.two_le (hx₁.2.symm.trans hx₂.2))
  rw [hcard]
  exact Finset.sum_congr rfl fun k _ ↦ (inducedOrderMultiset_count_eq_card_filter S (p ^ k)).symm

private theorem inducedOrderMultiset_eq_of_solCount_eq {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] {p : ℕ} {S : Set (Subgroup G)} {T : Set (Subgroup H)}
    (hS : IsAlphaSetFor p S) (hT : IsAlphaSetFor p T)
    (hsol : ∀ i : ℕ, 1 ≤ i → solCount p i S = solCount p i T) :
    inducedOrderMultiset S = inducedOrderMultiset T := by
  ext d
  by_cases hpow : ∃ k : ℕ, d = p ^ k
  · rcases hpow with ⟨k, rfl⟩
    cases k with
    | zero =>
      rw [pow_zero, inducedOrderMultiset_count_one_of_isAlphaSetFor hS,
        inducedOrderMultiset_count_one_of_isAlphaSetFor hT]
    | succ m =>
      rw [inducedOrderMultiset_count_prime_pow_of_isAlphaSetFor hS (Nat.succ_pos m),
        inducedOrderMultiset_count_prime_pow_of_isAlphaSetFor hT (Nat.succ_pos m)]
      split_ifs with hm
      · rw [hsol 1 le_rfl]
      · simp only [Nat.succ_sub_one]; rw [hsol (m + 1) (Nat.succ_pos m), hsol m (by omega)]
  · push Not at hpow
    rw [inducedOrderMultiset_count_eq_zero_of_not_prime_pow hS hpow,
      inducedOrderMultiset_count_eq_zero_of_not_prime_pow hT hpow]

private theorem sdiff_maxSubgroups_nonempty_iff_exists_gt_one {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S) :
    (S \ maxSubgroups S).Nonempty ↔ ∃ d ∈ inducedOrderMultiset S, 1 < d := by
  classical
  rcases isAlphaSetFor_iff.mp hS with ⟨hp, _, hH, hSub, _⟩
  constructor
  · rintro ⟨C, hC⟩
    rcases exists_gt_of_not_mem_maxSubgroups hC with ⟨D, hDS, hCD⟩
    rcases exists_gen_prime_pow_of_ne_bot (hSub hDS) (fun h0 ↦ not_lt_bot (h0 ▸ hCD)) with
      ⟨g, k, hk1, rfl, hk⟩
    refine ⟨orderOf g, ?_, hk ▸ one_lt_pow₀ hp.one_lt (by omega)⟩
    rw [inducedOrderMultiset_eq_map, Multiset.mem_map]
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g,
      mem_sUnionSubgroups_iff.mpr ⟨_, hDS, Subgroup.mem_zpowers g⟩⟩, rfl⟩
  · rintro ⟨d, hd, hgt⟩
    rw [inducedOrderMultiset_eq_map, Multiset.mem_map] at hd
    rcases hd with ⟨g, hg, rfl⟩
    have hD : Subgroup.zpowers g ∈ S := zpowers_mem_of_mem_sUnion hH (Finset.mem_filter.mp hg).2
    have hlt : (⊥ : Subgroup G) < Subgroup.zpowers g := lt_of_le_of_ne bot_le fun heq ↦ by
      have hcard := congrArg (fun H : Subgroup G ↦ Nat.card H) heq
      rw [Subgroup.card_bot, Nat.card_zpowers] at hcard; omega
    exact ⟨⊥, bot_mem_of_isHereditary hH, fun hmax ↦ not_lt_of_mem_maxSubgroups hmax hD hlt⟩

private theorem card_maxCovers_add_inner {G : Type*} [Group G] [Finite G]
    {p : ℕ} {S : Set (Subgroup G)} {C : Subgroup G} :
    Nat.card {D : Subgroup G // D ∈ maxSubgroups S ∧ Nat.card D = p * Nat.card C ∧ C ≤ D} +
      Nat.card {D : Subgroup G //
        D ∈ S \ maxSubgroups S ∧ Nat.card D = p * Nat.card C ∧ C ≤ D} =
      Nat.card {D : Subgroup G // D ∈ S ∧ Nat.card D = p * Nat.card C ∧ C ≤ D} := by
  have : Fintype G := Fintype.ofFinite G; classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext D
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff]
    refine ⟨?_, fun ⟨h1, h2, h3⟩ ↦ by by_cases hm : D ∈ maxSubgroups S <;> tauto⟩
    rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, _⟩, h2, h3⟩)
    exacts [⟨maxSubgroups_subset S h1, h2, h3⟩, ⟨h1, h2, h3⟩]
  · rw [Finset.disjoint_left]
    exact fun D h1 h2 ↦ (Finset.mem_filter.mp h2).2.1.2 (Finset.mem_filter.mp h1).2.1

private theorem card_maxCovers_bot {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    (hne : (S \ maxSubgroups S).Nonempty) (hC : (⊥ : Subgroup G) ∈ S \ maxSubgroups S) :
    Nat.card {D : Subgroup G // D ∈ maxSubgroups S ∧ Nat.card D = p * Nat.card (⊥ : Subgroup G) ∧
      (⊥ : Subgroup G) ≤ D} =
      (solCount p 1 S - solCount p 1 (S \ maxSubgroups S)) / (p - 1) := by
  classical
  set S' := S \ maxSubgroups S
  have hS' := isAlphaSetFor_sdiff_maxSubgroups hS hne
  have hp := (isAlphaSetFor_iff.mp hS).1
  have hsum := card_maxCovers_add_inner (p := p) (S := S) (C := ⊥)
  have hall := card_pCovers_of_eq_bot hS hC
  by_cases hbm : (⊥ : Subgroup G) ∈ maxSubgroups S'
  · have hinner0 : Nat.card {D : Subgroup G //
        D ∈ S' ∧ Nat.card D = p * Nat.card (⊥ : Subgroup G) ∧ (⊥ : Subgroup G) ≤ D} = 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro D _ ⟨hDS', hDcard, _⟩
      have hDeq : D = ⊥ := le_bot_iff.mp ((mem_maxSubgroups_iff.mp hbm).2 D hDS' bot_le)
      rw [hDeq, Subgroup.card_bot, mul_one] at hDcard; exact hp.one_lt.ne hDcard
    have hsol1 : solCount p 1 S' = 1 := by
      rw [solCount_eq_card_filter]
      have heq : Finset.univ.filter (fun x : G ↦ x ∈ sUnionSubgroups S' ∧ x ^ (p ^ 1) = 1) =
          {1} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hx, _⟩ ↦ ?_, fun h ↦ by
          subst h; exact ⟨one_mem_sUnion_of_isHereditary (isAlphaSetFor_iff.mp hS').2.2.1,
            one_pow _⟩⟩
        rcases mem_sUnionSubgroups_iff.mp hx with ⟨D, hDS', hxD⟩
        exact Subgroup.mem_bot.mp (((mem_maxSubgroups_iff.mp hbm).2 D hDS' bot_le) hxD)
      rw [heq, Finset.card_singleton]
    rw [hinner0, add_zero] at hsum; rw [hsum, hsol1]
    exact Nat.eq_div_of_mul_eq_left (Nat.sub_ne_zero_of_lt hp.one_lt) hall
  · have hinner := card_pCovers_of_eq_bot (S := S \ maxSubgroups S) hS' ⟨hC, hbm⟩
    have hpos' : 1 ≤ solCount p 1 (S \ maxSubgroups S) :=
      solCount_pos_of_isHereditary 1 (isAlphaSetFor_iff.mp hS').2.2.1
    have hSe : solCount p 1 S' = solCount p 1 (S \ maxSubgroups S) := rfl
    rw [← hsum, Nat.add_mul, hinner] at hall
    exact Nat.eq_div_of_mul_eq_left (Nat.sub_ne_zero_of_lt hp.one_lt) (by omega)

private theorem card_maxCovers_ne_bot_max {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S) {C : Subgroup G}
    (hC : C ∈ S \ maxSubgroups S) (hbot : C ≠ ⊥)
    (hCmax : C ∈ maxSubgroups (S \ maxSubgroups S)) :
    Nat.card {D : Subgroup G // D ∈ maxSubgroups S ∧ Nat.card D = p * Nat.card C ∧ C ≤ D} =
      solCount p 1 S / p := by
  classical
  have hp := (isAlphaSetFor_iff.mp hS).1
  have hsum := card_maxCovers_add_inner (p := p) (S := S) (C := C)
  have hinner0 : Nat.card {D : Subgroup G //
      D ∈ S \ maxSubgroups S ∧ Nat.card D = p * Nat.card C ∧ C ≤ D} = 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro D _ ⟨hDS', hDcard, hCD⟩
    have hDeq : D = C := le_antisymm ((mem_maxSubgroups_iff.mp hCmax).2 D hDS' hCD) hCD
    exact (lt_mul_of_one_lt_left (Nat.card_pos (α := C)) hp.one_lt).ne (hDeq ▸ hDcard)
  rw [hinner0, add_zero] at hsum; rw [hsum]; exact card_pCovers_of_ne_bot_eq_div hS hC hbot

private theorem card_maxCovers_ne_bot_not_max {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    (hne : (S \ maxSubgroups S).Nonempty) {C : Subgroup G}
    (hC : C ∈ S \ maxSubgroups S) (hbot : C ≠ ⊥)
    (hCmax : C ∉ maxSubgroups (S \ maxSubgroups S)) :
    Nat.card {D : Subgroup G // D ∈ maxSubgroups S ∧ Nat.card D = p * Nat.card C ∧ C ≤ D} =
      (solCount p 1 S - solCount p 1 (S \ maxSubgroups S)) / p := by
  have hp := (isAlphaSetFor_iff.mp hS).1
  have hsum := card_maxCovers_add_inner (p := p) (S := S) (C := C)
  have hall := card_pCovers_of_ne_bot hS hC hbot
  have hinner := card_pCovers_of_ne_bot (isAlphaSetFor_sdiff_maxSubgroups hS hne) ⟨hC, hCmax⟩ hbot
  rw [← hsum, Nat.add_mul, hinner] at hall
  exact Nat.eq_div_of_mul_eq_left hp.ne_zero (by omega)

private theorem exists_unique_parent_of_mem_maxSubgroups {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    (hne : (S \ maxSubgroups S).Nonempty) {D : Subgroup G} (hD : D ∈ maxSubgroups S) :
    ∃! C : Subgroup G, C ∈ S \ maxSubgroups S ∧ Nat.card D = p * Nat.card C ∧ C ≤ D := by
  rcases isAlphaSetFor_iff.mp hS with ⟨hp, _, hH, hSub, _⟩
  have hDS := maxSubgroups_subset S hD
  have hDne : D ≠ ⊥ := fun h ↦
    (bot_mem_of_isHereditary (isHereditary_sdiff_maxSubgroups hH hne)).2 (h ▸ hD)
  rcases exists_gen_prime_pow_of_ne_bot (hSub hDS) hDne with ⟨g, k, hk1, rfl, hk⟩
  have hlt := (lt_zpowers_iff_le_zpowers_pow_prime hp hk1 hk).mpr le_rfl
  have hcard_eq : Nat.card (Subgroup.zpowers g) = p * Nat.card (Subgroup.zpowers (g ^ p)) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, hk, orderOf_pow_prime_of_eq_pow hp hk1 hk,
      ← pow_succ', Nat.sub_add_cancel hk1]
  refine ⟨Subgroup.zpowers (g ^ p), ⟨⟨(isHereditary_iff.mp hH).2.2 _ hDS _ hlt.le,
    fun hmax ↦ not_lt_of_mem_maxSubgroups hmax hDS hlt⟩, hcard_eq, hlt.le⟩, ?_⟩
  intro C ⟨_, hCcard, hCle⟩
  have hClt : C < Subgroup.zpowers g := lt_of_le_of_ne hCle fun heq ↦
    (lt_mul_of_one_lt_left (Nat.card_pos (α := Subgroup.zpowers g)) hp.one_lt).ne (heq ▸ hCcard)
  exact subgroup_eq_of_le_of_card_eq ((lt_zpowers_iff_le_zpowers_pow_prime hp hk1 hk).mp hClt)
    (Nat.eq_of_mul_eq_mul_left hp.pos (hCcard.symm.trans hcard_eq))

private theorem lt_of_mem_maxCovers_iff {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    {C D E : Subgroup G} (hDS : D ∈ S) (hcard : Nat.card D = p * Nat.card C) (hCD : C ≤ D) :
    E < D ↔ E ≤ C := by
  rcases isAlphaSetFor_iff.mp hS with ⟨hp, _, _, hSub, _⟩
  have hClt : C < D := lt_of_le_of_ne hCD fun heq ↦
    (lt_mul_of_one_lt_left (Nat.card_pos (α := D)) hp.one_lt).ne (heq ▸ hcard)
  rcases exists_gen_prime_pow_of_ne_bot (hSub hDS) (fun h0 ↦ not_lt_bot (h0 ▸ hClt)) with
    ⟨g, k, hk1, rfl, hk⟩
  have hCeq : C = Subgroup.zpowers (g ^ p) :=
    subgroup_eq_of_le_of_card_eq ((lt_zpowers_iff_le_zpowers_pow_prime hp hk1 hk).mp hClt)
      (Nat.eq_of_mul_eq_mul_left hp.pos (by
        rw [← hcard, Nat.card_zpowers, Nat.card_zpowers, hk,
          orderOf_pow_prime_of_eq_pow hp hk1 hk, ← pow_succ', Nat.sub_add_cancel hk1]))
  rw [hCeq]; exact lt_zpowers_iff_le_zpowers_pow_prime hp hk1 hk

private noncomputable def splitAlphaSetEquiv {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    (hne : (S \ maxSubgroups S).Nonempty) :
    S ≃ (S \ maxSubgroups S : Set (Subgroup G)) ⊕
      (Σ C : (S \ maxSubgroups S : Set (Subgroup G)),
        {D : Subgroup G // D ∈ maxSubgroups S ∧ Nat.card D = p * Nat.card C.1 ∧ C.1 ≤ D}) := by
  classical
  exact
    { toFun := fun X ↦
        if hm : X.1 ∈ maxSubgroups S then
          let huniq := exists_unique_parent_of_mem_maxSubgroups hS hne hm
          Sum.inr ⟨⟨huniq.choose, huniq.choose_spec.1.1⟩,
            ⟨X.1, hm, huniq.choose_spec.1.2.1, huniq.choose_spec.1.2.2⟩⟩
        else Sum.inl ⟨X.1, X.2, hm⟩
      invFun := fun
        | Sum.inl C => ⟨C.1, C.2.1⟩
        | Sum.inr ⟨_, D⟩ => ⟨D.1, maxSubgroups_subset S D.2.1⟩
      left_inv := fun X ↦ by by_cases hm : X.1 ∈ maxSubgroups S <;> simp [hm]
      right_inv := fun y ↦ by
        cases y with
        | inl C => simp [C.2.2]
        | inr q =>
          rcases q with ⟨C, D⟩; simp only [D.2.1, dite_true]
          have huniq := exists_unique_parent_of_mem_maxSubgroups hS hne D.2.1
          have hCeq : (⟨huniq.choose, huniq.choose_spec.1.1⟩ :
              (S \ maxSubgroups S : Set (Subgroup G))) = C :=
            Subtype.ext (huniq.choose_spec.2 C.1 ⟨C.2, D.2.2.1, D.2.2.2⟩).symm
          have hsig : ∀ (C' : (S \ maxSubgroups S : Set (Subgroup G)))
              (D' : {D : Subgroup G // D ∈ maxSubgroups S ∧ Nat.card D = p * Nat.card C'.1 ∧
                C'.1 ≤ D}), C' = C → D'.1 = D.1 →
              (⟨C', D'⟩ : Σ C₀ : (S \ maxSubgroups S : Set (Subgroup G)),
                {D : Subgroup G // D ∈ maxSubgroups S ∧ Nat.card D = p * Nat.card C₀.1 ∧
                  C₀.1 ≤ D}) = ⟨C, D⟩ := by rintro _ ⟨_, _⟩ rfl rfl; rfl
          exact congrArg Sum.inr (hsig _ _ hCeq rfl) }

private theorem eq_bot_of_orderMultiset_le_one {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {S : Set (Subgroup G)} (hS : IsAlphaSetFor p S)
    (hbound : ∀ d ∈ inducedOrderMultiset S, d ≤ 1) {C : Subgroup G} (hCS : C ∈ S) : C = ⊥ := by
  classical
  rcases exists_gen_of_isCyclic
    (mem_pCyclicSubgroups_iff.mp ((isAlphaSetFor_iff.mp hS).2.2.2.1 hCS)).1 with ⟨g, rfl⟩
  have hg_mem : orderOf g ∈ inducedOrderMultiset S := by
    rw [inducedOrderMultiset_eq_map, Multiset.mem_map]
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g,
      mem_sUnionSubgroups_iff.mpr ⟨_, hCS, Subgroup.mem_zpowers g⟩⟩, rfl⟩
  have hle := hbound (orderOf g) hg_mem; have hpos := orderOf_pos g
  rw [orderOf_eq_one_iff.mp (show orderOf g = 1 by omega), Subgroup.zpowers_one_eq_bot]

private theorem alphaSet_orderMultiset_eq_imp_cyclicDigraph_iso_aux {G H : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H] {p : ℕ} :
    ∀ (n : ℕ) {S : Set (Subgroup G)} {T : Set (Subgroup H)},
      IsAlphaSetFor p S → IsAlphaSetFor p T →
      inducedOrderMultiset S = inducedOrderMultiset T →
      (∀ d ∈ inducedOrderMultiset S, d ≤ p ^ n) →
      Nonempty ((inducedCyclicDigraph S).Iso (inducedCyclicDigraph T)) := by
  intro n; induction n with
  | zero =>
    intro S T hS hT hO hbound
    have hb1 : ∀ d ∈ inducedOrderMultiset S, d ≤ 1 := fun d hd ↦ by simpa using hbound d hd
    have hSbot : ∀ C ∈ S, C = ⊥ := fun C hCS ↦ eq_bot_of_orderMultiset_le_one hS hb1 hCS
    have hTbot : ∀ C ∈ T, C = ⊥ := fun C hCT ↦ eq_bot_of_orderMultiset_le_one hT (hO ▸ hb1) hCT
    have hbotS := bot_mem_of_isHereditary (isAlphaSetFor_iff.mp hS).2.2.1
    have hbotT := bot_mem_of_isHereditary (isAlphaSetFor_iff.mp hT).2.2.1
    refine ⟨⟨⟨{
      toFun := fun _ ↦ ⟨⊥, hbotT⟩, invFun := fun _ ↦ ⟨⊥, hbotS⟩
      left_inv := fun C ↦ Subtype.ext (hSbot C.1 C.2).symm
      right_inv := fun D ↦ Subtype.ext (hTbot D.1 D.2).symm }, ?_⟩, ?_⟩⟩
    · intro C₁ C₂; simp only [inducedCyclicDigraph_adj, Equiv.coe_fn_mk, lt_irrefl, false_iff]
      rw [hSbot C₁.1 C₁.2, hSbot C₂.1 C₂.2]; exact lt_irrefl _
    · intro C; simp only [inducedCyclicDigraph_weight, Equiv.coe_fn_mk, hSbot C.1 C.2,
        Subgroup.card_bot]
  | succ n ih =>
    intro S T hS hT hO hbound; classical
    have hp : p.Prime := (isAlphaSetFor_iff.mp hS).1
    by_cases hneS : (S \ maxSubgroups S).Nonempty
    · have hneT : (T \ maxSubgroups T).Nonempty := by
        rw [sdiff_maxSubgroups_nonempty_iff_exists_gt_one hT, ← hO]
        exact (sdiff_maxSubgroups_nonempty_iff_exists_gt_one hS).mp hneS
      set S' := S \ maxSubgroups S; set T' := T \ maxSubgroups T
      have hS' := isAlphaSetFor_sdiff_maxSubgroups hS hneS
      have hT' := isAlphaSetFor_sdiff_maxSubgroups hT hneT
      have hsol_eq : ∀ i, solCount p i S = solCount p i T := fun i ↦ by
        rw [solCount_eq_sum_count hS i, solCount_eq_sum_count hT i, hO]
      have hsol'_eq : ∀ i, 1 ≤ i → solCount p i S' = solCount p i T' := fun i hi ↦ by
        rw [solCount_sdiff_maxSubgroups hS hneS i hi, solCount_sdiff_maxSubgroups hT hneT i hi,
          hsol_eq (i + 1), hsol_eq 1]
      have hbound' : ∀ d ∈ inducedOrderMultiset S', d ≤ p ^ n := by
        intro d hd; rw [inducedOrderMultiset_eq_map, Multiset.mem_map] at hd
        rcases hd with ⟨h, hh, rfl⟩
        rcases (mem_sUnion_sdiff_maxSubgroups_iff hS hneS).mp (Finset.mem_filter.mp hh).2 with
          ⟨y, hyS, rfl⟩
        rcases orderOf_mem_sUnion_prime_pow hp (isAlphaSetFor_iff.mp hS).2.2.2.1 hyS with ⟨k, hk⟩
        by_cases hk0 : k = 0
        · rw [hk0, pow_zero] at hk
          rw [orderOf_eq_one_iff.mp hk, one_pow, orderOf_one]; exact Nat.one_le_pow n p hp.pos
        · have hy_mem : orderOf y ∈ inducedOrderMultiset S := by
            rw [inducedOrderMultiset_eq_map, Multiset.mem_map]
            exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyS⟩, rfl⟩
          have hk_le : k ≤ n + 1 :=
            (Nat.pow_le_pow_iff_right hp.one_lt).mp (hk ▸ hbound (orderOf y) hy_mem)
          rw [orderOf_pow_prime_of_eq_pow hp (Nat.pos_of_ne_zero hk0) hk]
          exact Nat.pow_le_pow_right hp.pos (by omega)
      rcases ih hS' hT' (inducedOrderMultiset_eq_of_solCount_eq hS' hT' hsol'_eq) hbound' with ⟨f⟩
      have hf_wt : ∀ C : S', Nat.card (f C).1 = Nat.card C.1 := fun C ↦ by
        simpa only [inducedCyclicDigraph_weight] using f.map_weight C
      have hf_lt : ∀ C₁ C₂ : S', (f C₁).1 < (f C₂).1 ↔ C₁.1 < C₂.1 := fun C₁ C₂ ↦ by
        simpa only [inducedCyclicDigraph_adj] using f.map_rel_iff (u := C₂) (v := C₁)
      let MS (C : S') :=
        {D : Subgroup G // D ∈ maxSubgroups S ∧ Nat.card D = p * Nat.card C.1 ∧ C.1 ≤ D}
      let MT (C : T') :=
        {D : Subgroup H // D ∈ maxSubgroups T ∧ Nat.card D = p * Nat.card C.1 ∧ C.1 ≤ D}
      have hcard_M : ∀ C : S', Nat.card (MS C) = Nat.card (MT (f C)) := by
        intro C; dsimp only [MS, MT]
        have hf_bot : (f C).1 = ⊥ ↔ C.1 = ⊥ :=
          ⟨fun h ↦ Subgroup.eq_bot_of_card_eq _ (by rw [← hf_wt C, h, Subgroup.card_bot]),
           fun h ↦ Subgroup.eq_bot_of_card_eq _ (by rw [hf_wt C, h, Subgroup.card_bot])⟩
        have hf_max : (f C).1 ∈ maxSubgroups T' ↔ C.1 ∈ maxSubgroups S' := by
          rw [mem_maxSubgroups_iff, mem_maxSubgroups_iff]
          refine ⟨fun h ↦ ⟨C.2, fun D hD hCD ↦ ?_⟩, fun h ↦ ⟨(f C).2, fun D hD hCD ↦ ?_⟩⟩
          · by_contra hnotle
            have hlt : C.1 < D := lt_of_le_of_ne hCD fun heq ↦ hnotle (heq ▸ le_rfl)
            have hlt' := (hf_lt C ⟨D, hD⟩).mpr hlt
            exact hlt'.not_ge (h.2 _ (f ⟨D, hD⟩).2 hlt'.le)
          · by_contra hnotle
            have hlt : (f C).1 < D := lt_of_le_of_ne hCD fun heq ↦ hnotle (heq ▸ le_rfl)
            have hlt' := (hf_lt C (f.symm ⟨D, hD⟩)).mp
              (by simpa [VertexWeightedDigraph.Iso.apply_symm_apply] using hlt)
            exact hlt'.not_ge (h.2 _ (f.symm ⟨D, hD⟩).2 hlt'.le)
        by_cases hCbot : C.1 = ⊥
        · have hfCbot : (f C).1 = ⊥ := hf_bot.mpr hCbot
          rw [hCbot, hfCbot, card_maxCovers_bot hS hneS (hCbot ▸ C.2),
            card_maxCovers_bot hT hneT (hfCbot ▸ (f C).2), hsol_eq 1, hsol'_eq 1 le_rfl]
        · have hfCbot : (f C).1 ≠ ⊥ := fun h ↦ hCbot (hf_bot.mp h)
          by_cases hCmax : C.1 ∈ maxSubgroups S'
          · rw [card_maxCovers_ne_bot_max hS C.2 hCbot hCmax,
              card_maxCovers_ne_bot_max hT (f C).2 hfCbot (hf_max.mpr hCmax), hsol_eq 1]
          · rw [card_maxCovers_ne_bot_not_max hS hneS C.2 hCbot hCmax,
              card_maxCovers_ne_bot_not_max hT hneT (f C).2 hfCbot (fun h ↦ hCmax (hf_max.mp h)),
              hsol_eq 1, hsol'_eq 1 le_rfl]
      let e : ∀ C : S', MS C ≃ MT (f C) := fun C ↦ Classical.choice
        ⟨Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcard_M C)⟩
      let splitS := splitAlphaSetEquiv hS hneS; let splitT := splitAlphaSetEquiv hT hneT
      let midEquiv : (S' ⊕ Σ C : S', MS C) ≃ (T' ⊕ Σ C : T', MT C) :=
        Equiv.sumCongr f.toEquiv (Equiv.sigmaCongr f.toEquiv e)
      let F : S ≃ T := (splitS.trans midEquiv).trans splitT.symm
      have hF_inl : ∀ C : S', F ⟨C.1, C.2.1⟩ = ⟨(f C).1, (f C).2.1⟩ := fun C ↦ by
        have hsp : splitS ⟨C.1, C.2.1⟩ = Sum.inl C :=
          splitS.symm.injective (by rw [splitS.symm_apply_apply]; rfl)
        change splitT.symm (midEquiv (splitS ⟨C.1, C.2.1⟩)) = _; rw [hsp]; rfl
      have hF_inr : ∀ (C : S') (D : MS C),
          F ⟨D.1, maxSubgroups_subset S D.2.1⟩ =
            ⟨(e C D).1, maxSubgroups_subset T (e C D).2.1⟩ := fun C D ↦ by
        have hsp : splitS ⟨D.1, maxSubgroups_subset S D.2.1⟩ = Sum.inr ⟨C, D⟩ :=
          splitS.symm.injective (by rw [splitS.symm_apply_apply]; rfl)
        change splitT.symm (midEquiv (splitS ⟨D.1, maxSubgroups_subset S D.2.1⟩)) = _
        rw [hsp]; rfl
      have hle_iff : ∀ C₁ C₂ : S', (f C₁).1 ≤ (f C₂).1 ↔ C₁.1 ≤ C₂.1 := fun C₁ C₂ ↦ by
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
        refine or_congr (hf_lt C₁ C₂) ?_
        rw [← Subtype.ext_iff, ← Subtype.ext_iff, ← VertexWeightedDigraph.Iso.coe_toEquiv,
          ← VertexWeightedDigraph.Iso.coe_toEquiv, f.toEquiv.apply_eq_iff_eq]
      refine ⟨⟨⟨F, ?_⟩, ?_⟩⟩
      · intro X Y; simp only [inducedCyclicDigraph_adj]
        obtain ⟨x, rfl⟩ := splitS.symm.surjective X; obtain ⟨y, rfl⟩ := splitS.symm.surjective Y
        cases x with
        | inl C₁ =>
          cases y with
          | inl C₂ =>
            change (F ⟨C₂.1, C₂.2.1⟩).1 < (F ⟨C₁.1, C₁.2.1⟩).1 ↔ C₂.1 < C₁.1
            rw [hF_inl, hF_inl]; exact hf_lt C₂ C₁
          | inr q₂ =>
            rcases q₂ with ⟨C₂, D₂⟩
            change (F ⟨D₂.1, maxSubgroups_subset S D₂.2.1⟩).1 < (F ⟨C₁.1, C₁.2.1⟩).1 ↔
              D₂.1 < C₁.1
            rw [hF_inl, hF_inr]
            simp [not_lt_of_mem_maxSubgroups D₂.2.1 C₁.2.1,
              not_lt_of_mem_maxSubgroups (e C₂ D₂).2.1 (f C₁).2.1]
        | inr q₁ =>
          rcases q₁ with ⟨C₁, D₁⟩
          cases y with
          | inl C₂ =>
            change (F ⟨C₂.1, C₂.2.1⟩).1 < (F ⟨D₁.1, maxSubgroups_subset S D₁.2.1⟩).1 ↔
              C₂.1 < D₁.1
            rw [hF_inl, hF_inr,
              lt_of_mem_maxCovers_iff hS (maxSubgroups_subset S D₁.2.1) D₁.2.2.1 D₁.2.2.2,
              lt_of_mem_maxCovers_iff hT (maxSubgroups_subset T (e C₁ D₁).2.1) (e C₁ D₁).2.2.1
                (e C₁ D₁).2.2.2]
            exact hle_iff C₂ C₁
          | inr q₂ =>
            rcases q₂ with ⟨C₂, D₂⟩
            change (F ⟨D₂.1, maxSubgroups_subset S D₂.2.1⟩).1 <
                (F ⟨D₁.1, maxSubgroups_subset S D₁.2.1⟩).1 ↔ D₂.1 < D₁.1
            rw [hF_inr, hF_inr]
            simp [not_lt_of_mem_maxSubgroups D₂.2.1 (maxSubgroups_subset S D₁.2.1),
              not_lt_of_mem_maxSubgroups (e C₂ D₂).2.1 (maxSubgroups_subset T (e C₁ D₁).2.1)]
      · intro X; simp only [inducedCyclicDigraph_weight]
        obtain ⟨x, rfl⟩ := splitS.symm.surjective X
        cases x with
        | inl C =>
          change Nat.card (F ⟨C.1, C.2.1⟩).1 = Nat.card C.1; rw [hF_inl]; exact hf_wt C
        | inr q =>
          rcases q with ⟨C, D⟩
          change Nat.card (F ⟨D.1, maxSubgroups_subset S D.2.1⟩).1 = Nat.card D.1
          rw [hF_inr, (e C D).2.2.1, D.2.2.1, hf_wt C]
    · exact ih hS hT hO fun d hd ↦
        (show d ≤ 1 by
          have hnotgt : ¬ 1 < d := fun hgt ↦
            hneS ((sdiff_maxSubgroups_nonempty_iff_exists_gt_one hS).mpr ⟨d, hd, hgt⟩)
          omega).trans (Nat.one_le_pow n p hp.pos)

/-- If two $\alpha$-sets for the same prime `p` have the same induced order multiset, then their
induced cyclic subgroup semi-lattice digraphs are isomorphic. -/
theorem alphaSet_orderMultiset_eq_imp_cyclicDigraph_iso {G H : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H] {p : ℕ}
    {S : Set (Subgroup G)} {T : Set (Subgroup H)}
    (hS : IsAlphaSetFor p S) (hT : IsAlphaSetFor p T)
    (hO : inducedOrderMultiset S = inducedOrderMultiset T) :
    Nonempty ((inducedCyclicDigraph S).Iso (inducedCyclicDigraph T)) := by
  classical
  have hp : p.Prime := (isAlphaSetFor_iff.mp hS).1
  refine alphaSet_orderMultiset_eq_imp_cyclicDigraph_iso_aux (Fintype.card G) hS hT hO ?_
  intro d hd; rw [inducedOrderMultiset_eq_map, Multiset.mem_map] at hd
  rcases hd with ⟨g, _, rfl⟩
  exact (Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card).trans
    (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt))

end Papers.arxiv_2609_20516
