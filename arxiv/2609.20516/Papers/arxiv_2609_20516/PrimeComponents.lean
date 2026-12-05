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

public import Papers.arxiv_2609_20516.Defs
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor Products, Nilpotent $p$-Primary Decomposition, and $p$-Power Digraphs

This module proves:

1. **Remark `rem:tensor`** (`paper-FQRR-final.tex:331-333`):
   `powerMapDigraph_prod_iso`: $\Gamma_t(K \times L) \cong \Gamma_t(K) \otimes \Gamma_t(L)$.
2. **Fernandes–Reis Theorem 1.3** (`paper-FQRR-final.tex:470`):
   `rel₅_imp_rel₆`: $G \sim_5 H \implies G \sim_6 H$.
3. **Proposition `prop:prime`** (`paper-FQRR-final.tex:416-449`):
   `nilpotent_addLoops_cyclicSubgroupDigraph_iso` and `rel₃_of_nilpotent_pCyclicSubgroups_iso`:
   for any finite nilpotent group $G$, $\overline{\Lambda(G)} \cong \bigotimes_{p \mid \#G}
   \overline{\Lambda(\mathcal{C}_G^{(p)})}$ as vertex-weighted digraphs, so the isomorphism
   class of $\Lambda(G)$ is completely determined by the isomorphism classes of
   $\Lambda(\mathcal{C}_G^{(p)})$.
4. **Lemma & Claim (`paper-FQRR-final.tex:595-615`)**:
   `rel₅_imp_pPowerMapDigraph_iso`: if $G \sim_5 H$ and $p$ is prime, then
   $\Gamma_p(\mathcal{C}_G^{(p)}) \cong \Gamma_p(\mathcal{C}_H^{(p)})$.
-/

public section

namespace Papers.arxiv_2609_20516

open Subgroup

/-! ### 1. Remark `rem:tensor` (Tensor Product of Power-Map Digraphs) -/

/-- Remark `rem:tensor` (`paper-FQRR-final.tex:331-333`): for groups `K, L` and `t : ℤ`,
$\Gamma_t(K \times L) \cong \Gamma_t(K) \otimes \Gamma_t(L)$. -/
def powerMapDigraph_prod_iso (K L : Type*) [Group K] [Group L] (t : ℤ) :
    (powerMapDigraph (K × L) t).Iso
      ((powerMapDigraph K t).tensorProd (powerMapDigraph L t)) where
  toEquiv := Equiv.refl (K × L)
  map_rel_iff' := by
    intro a b
    simp [Prod.ext_iff]

/-! ### 2. `Rel₅ → Rel₆` (Fernandes–Reis Theorem 1.3) -/

private theorem zpow_add_one_eq_self_iff {K : Type*} [Group K] (x : K) (m : ℕ) :
    x ^ ((m : ℤ) + 1) = x ↔ x ^ m = 1 := by
  rw [zpow_add, zpow_natCast, zpow_one]
  exact mul_eq_right

private theorem card_pow_eq_one_eq_of_rel₅ {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Group H] [Fintype H] [DecidableEq H] (h : Rel₅ G H) (m : ℕ) :
    (Finset.univ.filter (fun g : G ↦ g ^ m = 1)).card =
      (Finset.univ.filter (fun x : H ↦ x ^ m = 1)).card := by
  obtain ⟨f, hf⟩ := (rel₅_iff_forall_equiv_zpow.mp h) ((m : ℤ) + 1)
  refine Finset.card_bij (fun g _ ↦ f g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [← zpow_add_one_eq_self_iff, ← hf g, (zpow_add_one_eq_self_iff g m).mpr hg]
  · intro g₁ _ g₂ _ heq; exact f.injective heq
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← zpow_add_one_eq_self_iff]
    apply f.injective
    rw [hf, f.apply_symm_apply, (zpow_add_one_eq_self_iff y m).mpr hy]

private theorem sum_divisors_orderCount_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, orderCount G d =
      (Finset.univ.filter (fun g : G ↦ g ^ m = 1)).card := by
  have h1 : ∀ d : ℕ, orderCount G d = (Finset.univ.filter (fun g : G ↦ orderOf g = d)).card :=
    fun d ↦ orderCount_eq_card_filter G d
  simp_rw [h1]
  rw [← Finset.card_biUnion]
  · congr 1
    ext g
    simp only [Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, ⟨hdm, _⟩, hord⟩
      exact orderOf_dvd_iff_pow_eq_one.mp (hord ▸ hdm)
    · intro hgm
      exact ⟨orderOf g, ⟨orderOf_dvd_iff_pow_eq_one.mpr hgm, hm.ne'⟩, rfl⟩
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
    exact hne (hg₁.symm.trans hg₂)

/-- `P₅ ≤ P₆` (Fernandes–Reis Theorem 1.3, cited in Lemma `lem:examp` (ii),
`paper-FQRR-final.tex:470`): if $G \sim_5 H$ for finite groups $G, H$, then $\mathcal{O}(G) =
\mathcal{O}(H)$. -/
theorem rel₅_imp_rel₆ {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (h : Rel₅ G H) : Rel₆ G H := by
  classical
  rw [rel₆_iff, orderMultiset_eq_iff_orderCount_eq]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [orderCount_eq_card_filter, orderCount_eq_card_filter]
      have h0G : (Finset.univ.filter (fun g : G ↦ orderOf g = 0)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ ↦ (orderOf_pos g).ne')
      have h0H : (Finset.univ.filter (fun h : H ↦ orderOf h = 0)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun h _ ↦ (orderOf_pos h).ne')
      rw [h0G, h0H]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hsumG := sum_divisors_orderCount_eq (G := G) hpos
      have hsumH := sum_divisors_orderCount_eq (G := H) hpos
      have htot : ∑ d ∈ n.divisors, orderCount G d = ∑ d ∈ n.divisors, orderCount H d := by
        rw [hsumG, hsumH]
        exact card_pow_eq_one_eq_of_rel₅ h n
      have hmem : n ∈ n.divisors := Nat.mem_divisors_self n hn
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at htot
      have herase : ∑ d ∈ n.divisors.erase n, orderCount G d =
          ∑ d ∈ n.divisors.erase n, orderCount H d := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdne : d ≠ n := (Finset.mem_erase.mp hd).1
        have hddvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
        have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hpos hddvd) hdne
        exact ih d hdlt
      omega

/-! ### 3. Proposition `prop:prime` ($p$-Primary Decomposition of $\Lambda(G)$ for Nilpotent $G$) -/

/-- For a cyclic subgroup `C` of a finite group `G` and a prime `p`, `pPartSubgroup C p` is the
largest cyclic subgroup of `C` of `p`-power order ($C^{(p)}$ in Proposition `prop:prime`). -/
def pPartSubgroup {G : Type*} [Group G] (C : Subgroup G) (hC : IsCyclic C) (p : ℕ) :
    Subgroup G where
  carrier := {x : G | x ∈ C ∧ ∃ k : ℕ, x ^ (p ^ k) = 1}
  mul_mem' := by
    intro a b ⟨haC, ka, hka⟩ ⟨hbC, kb, hkb⟩
    have hcomm : Commute a b := by
      obtain ⟨⟨g, hgC⟩, hgen⟩ := hC.exists_generator
      obtain ⟨ma, hma⟩ := hgen ⟨a, haC⟩
      obtain ⟨mb, hmb⟩ := hgen ⟨b, hbC⟩
      have ha_eq : g ^ ma = a := by simpa using congrArg Subtype.val hma
      have hb_eq : g ^ mb = b := by simpa using congrArg Subtype.val hmb
      rw [← ha_eq, ← hb_eq]
      exact (Commute.refl g).zpow_zpow ma mb
    refine ⟨C.mul_mem haC hbC, max ka kb, ?_⟩
    rw [hcomm.mul_pow]
    have ha' : a ^ (p ^ max ka kb) = 1 := by
      rw [← Nat.add_sub_of_le (le_max_left ka kb), pow_add, pow_mul, hka, one_pow]
    have hb' : b ^ (p ^ max ka kb) = 1 := by
      rw [← Nat.add_sub_of_le (le_max_right ka kb), pow_add, pow_mul, hkb, one_pow]
    rw [ha', hb', mul_one]
  one_mem' := ⟨C.one_mem, 0, by simp⟩
  inv_mem' := by
    intro a ⟨haC, k, hk⟩
    exact ⟨C.inv_mem haC, k, by rw [inv_pow, hk, inv_one]⟩

private theorem pPartSubgroup_le {G : Type*} [Group G] (C : Subgroup G) (hC : IsCyclic C) (p : ℕ) :
    pPartSubgroup C hC p ≤ C :=
  fun _ h ↦ h.1

private theorem mem_pPartSubgroup_iff {G : Type*} [Group G] (C : Subgroup G) (hC : IsCyclic C)
    (p : ℕ) {x : G} :
    x ∈ pPartSubgroup C hC p ↔ x ∈ C ∧ ∃ k : ℕ, x ^ (p ^ k) = 1 := Iff.rfl

private theorem pPartSubgroup_isCyclic {G : Type*} [Group G] (C : Subgroup G) (hC : IsCyclic C)
    (p : ℕ) : IsCyclic (pPartSubgroup C hC p) := by
  have : IsCyclic C := hC
  exact isCyclic_of_le (pPartSubgroup_le C hC p)

private theorem natCard_pPartSubgroup {G : Type*} [Group G] [Finite G]
    (C : Subgroup G) (hC : IsCyclic C) {p : ℕ} (hp : p.Prime) :
    Nat.card (pPartSubgroup C hC p) = p ^ ((Nat.card C).factorization p) := by
  have : IsCyclic C := hC
  obtain ⟨⟨g, hgC⟩, hgen⟩ := hC.exists_generator
  have hCz : C = Subgroup.zpowers g := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := hgen ⟨x, hx⟩
      refine ⟨k, ?_⟩
      simpa using congrArg Subtype.val hk
    · rintro ⟨k, rfl⟩
      exact C.zpow_mem hgC k
  have hord : orderOf g = Nat.card C := by
    rw [hCz, Nat.card_zpowers]
  set n := Nat.card C
  set e := n.factorization p
  set q := p ^ e
  set m := n / q
  have hq_dvd : q ∣ n := Nat.ordProj_dvd n p
  have hqm : q * m = n := Nat.mul_div_cancel' hq_dvd
  have hpart_eq : pPartSubgroup C hC p = Subgroup.zpowers (g ^ m) := by
    ext x
    rw [mem_pPartSubgroup_iff, hCz]
    constructor
    · rintro ⟨hx, k, hxk⟩
      obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hdvd_ord : orderOf (g ^ a) ∣ p ^ k := orderOf_dvd_iff_pow_eq_one.mpr hxk
      have hdvd_n : orderOf (g ^ a) ∣ n := by
        rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
          zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]
      have hdvd_q : orderOf (g ^ a) ∣ q := by
        rcases (Nat.dvd_prime_pow hp).mp hdvd_ord with ⟨j, _, hj⟩
        rw [hj]
        exact pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (hj ▸ hdvd_n))
      have hpow_q : (g ^ a) ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_q
      have hpow_qz : g ^ (a * (q : ℤ)) = 1 := by
        simpa [zpow_mul, zpow_natCast] using hpow_q
      have hndvd : (n : ℤ) ∣ a * (q : ℤ) := by
        rw [← hord]
        exact orderOf_dvd_iff_zpow_eq_one.mpr hpow_qz
      have hmdvd : (m : ℤ) ∣ a := by
        rw [← hqm, Nat.cast_mul, mul_comm (q : ℤ) (m : ℤ)] at hndvd
        have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos e).ne'
        exact (mul_dvd_mul_iff_right hq0).mp hndvd
      rcases hmdvd with ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      change (g ^ m) ^ r = g ^ ((m : ℤ) * r)
      rw [← zpow_natCast, ← zpow_mul]
    · rintro ⟨r, rfl⟩
      have hgm_mem : (g ^ m) ^ r ∈ Subgroup.zpowers g :=
        Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) m) r
      refine ⟨hgm_mem, e, ?_⟩
      change ((g ^ m) ^ r) ^ q = 1
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
      have hmul_eq : (m : ℤ) * (r * (q : ℤ)) = (n : ℤ) * r := by
        rw [← hqm, Nat.cast_mul]; ring
      rw [hmul_eq, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]
  rw [hpart_eq, Nat.card_zpowers, orderOf_pow, hord]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 ↦ by
    rw [h0, mul_zero] at hqm; exact Nat.card_pos.ne' hqm.symm)
  have hgcd : Nat.gcd n m = m := Nat.gcd_eq_right (by rw [← hqm]; exact dvd_mul_left m q)
  rw [hgcd, ← hqm, Nat.mul_div_cancel q hm_pos]

private theorem pPartSubgroup_mem_pCyclicSubgroups {G : Type*} [Group G] [Finite G]
    (C : Subgroup G) (hC : IsCyclic C) {p : ℕ} (hp : p.Prime) :
    pPartSubgroup C hC p ∈ pCyclicSubgroups G p :=
  mem_pCyclicSubgroups_iff.mpr
    ⟨pPartSubgroup_isCyclic C hC p, (Nat.card C).factorization p, natCard_pPartSubgroup C hC hp⟩

private theorem prod_natCard_pPartSubgroup {G : Type*} [Group G] [Fintype G]
    (C : Subgroup G) (hC : IsCyclic C) :
    ∏ p ∈ (Fintype.card G).primeFactors, Nat.card (pPartSubgroup C hC p) = Nat.card C := by
  have hC_dvd : Nat.card C ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card C
  have hsub : (Nat.card C).primeFactors ⊆ (Fintype.card G).primeFactors :=
    Nat.primeFactors_mono hC_dvd Fintype.card_pos.ne'
  have hprod : ∏ p ∈ (Fintype.card G).primeFactors, Nat.card (pPartSubgroup C hC p) =
      ∏ p ∈ (Fintype.card G).primeFactors, p ^ ((Nat.card C).factorization p) :=
    Finset.prod_congr rfl fun p hp ↦ natCard_pPartSubgroup C hC (Nat.prime_of_mem_primeFactors hp)
  rw [hprod, ← Finset.prod_subset hsub]
  · rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
  · intro p _ hpnot
    have : (Nat.card C).factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [this, pow_zero]

private theorem prod_dvd_of_pairwise_natCoprime {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) :
    (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun i hi j hj ↦ hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi)))

private theorem mem_of_pPartSubgroup_le {G : Type*} [Group G] [Fintype G]
    {C₁ C₂ : Subgroup G} (hC₁ : IsCyclic C₁) (hC₂ : IsCyclic C₂)
    (hle : ∀ p ∈ (Fintype.card G).primeFactors,
      pPartSubgroup C₁ hC₁ p ≤ pPartSubgroup C₂ hC₂ p) :
    C₁ ≤ C₂ := by
  intro x hx
  set H : Subgroup G := ⨆ p ∈ (Fintype.card G).primeFactors, pPartSubgroup C₁ hC₁ p
  have hH_le_C₁ : H ≤ C₁ :=
    iSup₂_le fun p _ ↦ pPartSubgroup_le C₁ hC₁ p
  have hH_le_C₂ : H ≤ C₂ :=
    iSup₂_le fun p hp ↦ (hle p hp).trans (pPartSubgroup_le C₂ hC₂ p)
  have hdvd_H : ∀ p ∈ (Fintype.card G).primeFactors,
      p ^ ((Nat.card C₁).factorization p) ∣ Nat.card H := by
    intro p hp
    rw [← natCard_pPartSubgroup C₁ hC₁ (Nat.prime_of_mem_primeFactors hp)]
    exact Subgroup.card_dvd_of_le (le_iSup₂_of_le p hp le_rfl)
  have hC₁_dvd_H : Nat.card C₁ ∣ Nat.card H := by
    rw [← prod_natCard_pPartSubgroup C₁ hC₁]
    refine prod_dvd_of_pairwise_natCoprime _ _ _ ?_ ?_
    · intro p hp q hq hpq
      rw [natCard_pPartSubgroup C₁ hC₁ (Nat.prime_of_mem_primeFactors hp),
        natCard_pPartSubgroup C₁ hC₁ (Nat.prime_of_mem_primeFactors hq)]
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    · intro p hp
      rw [natCard_pPartSubgroup C₁ hC₁ (Nat.prime_of_mem_primeFactors hp)]
      exact hdvd_H p hp
  have hcard_eq : Nat.card H = Nat.card C₁ :=
    Nat.dvd_antisymm (Subgroup.card_dvd_of_le hH_le_C₁) hC₁_dvd_H
  have hH_eq_C₁ : H = C₁ := Subgroup.eq_of_le_of_card_ge hH_le_C₁ (le_of_eq hcard_eq.symm)
  exact hH_le_C₂ (hH_eq_C₁ ▸ hx)

private theorem le_iff_pPartSubgroup_le {G : Type*} [Group G] [Fintype G]
    {C₁ C₂ : Subgroup G} (hC₁ : IsCyclic C₁) (hC₂ : IsCyclic C₂) :
    C₁ ≤ C₂ ↔ ∀ p ∈ (Fintype.card G).primeFactors,
      pPartSubgroup C₁ hC₁ p ≤ pPartSubgroup C₂ hC₂ p := by
  constructor
  · intro hle p _ x ⟨hxC₁, k, hxk⟩
    exact ⟨hle hxC₁, k, hxk⟩
  · exact mem_of_pPartSubgroup_le hC₁ hC₂

private theorem exists_cyclic_with_pParts {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    (f : ∀ p : {p : ℕ // p ∈ (Fintype.card G).primeFactors}, pCyclicSubgroups G p.1) :
    ∃ (C : Group.cyclicSubgroups G),
      ∀ p : {p : ℕ // p ∈ (Fintype.card G).primeFactors},
        pPartSubgroup C.1 C.2 p.1 = (f p).1 := by
  classical
  have hgen : ∀ p : {p : ℕ // p ∈ (Fintype.card G).primeFactors},
      ∃ g : G, Subgroup.zpowers g = (f p).1 := by
    intro p
    have : IsCyclic (f p).1 := (mem_pCyclicSubgroups_iff.mp (f p).2).1
    obtain ⟨⟨g, hg⟩, h⟩ := IsCyclic.exists_generator (α := (f p).1)
    refine ⟨g, ?_⟩
    ext x
    constructor
    · rintro ⟨k, rfl⟩; exact (f p).1.zpow_mem hg k
    · intro hx
      obtain ⟨k, hk⟩ := h ⟨x, hx⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  choose g hg using hgen
  have hord : ∀ p, ∃ k : ℕ, orderOf (g p) = p.1 ^ k := by
    intro p
    rcases (mem_pCyclicSubgroups_iff.mp (f p).2).2 with ⟨k, hk⟩
    exact ⟨k, by rw [← Nat.card_zpowers, hg p, hk]⟩
  have hcomm : ∀ p q, p ≠ q → Commute (g p) (g q) := by
    intro p q hpq
    apply Group.IsNilpotent.commute_of_orderOf_coprime
    rcases hord p with ⟨kp, hkp⟩
    rcases hord q with ⟨kq, hkq⟩
    rw [hkp, hkq]
    have hp' := Nat.prime_of_mem_primeFactors p.2
    have hq' := Nat.prime_of_mem_primeFactors q.2
    exact ((Nat.coprime_primes hp' hq').mpr (Subtype.coe_ne_coe.mpr hpq)).pow kp kq
  set L := (Finset.univ : Finset {p : ℕ // p ∈ (Fintype.card G).primeFactors}).toList
  have hL_nd : L.Nodup := Finset.nodup_toList _
  have hL_mem : ∀ p, p ∈ L := fun p ↦ Finset.mem_toList.mpr (Finset.mem_univ p)
  set x : G := (L.map g).prod
  have hcomm_prod : ∀ (M : List {p : ℕ // p ∈ (Fintype.card G).primeFactors})
      (q : {p : ℕ // p ∈ (Fintype.card G).primeFactors}),
      (∀ p ∈ M, p ≠ q) → Commute (M.map g).prod (g q) := by
    intro M q hM
    induction M with
    | nil => simp [Commute.one_left]
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (hcomm a q (hM a List.mem_cons_self)).mul_left
        (ih fun p hp ↦ hM p (List.mem_cons_of_mem a hp))
  have hord_prod_cop : ∀ (M : List {p : ℕ // p ∈ (Fintype.card G).primeFactors}),
      M.Nodup → ∀ (q : {p : ℕ // p ∈ (Fintype.card G).primeFactors}),
      (∀ p ∈ M, p ≠ q) → Nat.Coprime (orderOf (M.map g).prod) (orderOf (g q)) := by
    intro M hM
    induction M with
    | nil => intro _ _; simp
    | cons a t ih =>
      intro q hMq
      rw [List.nodup_cons] at hM
      simp only [List.map_cons, List.prod_cons]
      have hc : Commute (g a) (t.map g).prod :=
        (hcomm_prod t a fun p hp hpa ↦ hM.1 (hpa ▸ hp)).symm
      have hcop_at : Nat.Coprime (orderOf (g a)) (orderOf (t.map g).prod) :=
        (ih hM.2 a fun p hp hpa ↦ hM.1 (hpa ▸ hp)).symm
      rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime hcop_at]
      have hcop_aq : Nat.Coprime (orderOf (g a)) (orderOf (g q)) := by
        rcases hord a with ⟨ka, hka⟩
        rcases hord q with ⟨kq, hkq⟩
        rw [hka, hkq]
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors a.2)
          (Nat.prime_of_mem_primeFactors q.2)).mpr
          (Subtype.coe_ne_coe.mpr (hMq a List.mem_cons_self))).pow ka kq
      exact hcop_aq.mul_left (ih hM.2 q fun p hp ↦ hMq p (List.mem_cons_of_mem a hp))
  have hgp_mem : ∀ p, g p ∈ Subgroup.zpowers x := by
    intro p
    set M := L.erase p
    have hM_nd : M.Nodup := hL_nd.erase p
    have hM_ne : ∀ q ∈ M, q ≠ p := fun q hq hqp ↦
      (List.Nodup.not_mem_erase hL_nd) (hqp ▸ hq)
    have hperm : L.Perm (p :: M) := List.perm_cons_erase (hL_mem p)
    have hprod_perm : ∀ {A B : List {q : ℕ // q ∈ (Fintype.card G).primeFactors}},
        A.Perm B → A.Nodup → (A.map g).prod = (B.map g).prod := by
      intro A B hAB hAnd
      induction hAB with
      | nil => rfl
      | cons a _ ih =>
        rw [List.nodup_cons] at hAnd
        simp only [List.map_cons, List.prod_cons, ih hAnd.2]
      | swap a b l =>
        rw [List.nodup_cons, List.nodup_cons] at hAnd
        have hba : b ≠ a := fun h ↦ hAnd.1 (h ▸ List.mem_cons_self)
        simp only [List.map_cons, List.prod_cons, ← mul_assoc]
        rw [(hcomm b a hba).eq]
      | trans h1 _ ih1 ih2 =>
        exact (ih1 hAnd).trans (ih2 (h1.nodup_iff.mp hAnd))
    have hx_eq : x = g p * (M.map g).prod := by
      have := hprod_perm hperm hL_nd
      simpa [x] using this
    set y := (M.map g).prod
    have hxy_comm : Commute (g p) y := (hcomm_prod M p hM_ne).symm
    have hcop_xy : Nat.Coprime (orderOf (g p)) (orderOf y) :=
      (hord_prod_cop M hM_nd p hM_ne).symm
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * (orderOf (g p) : ℤ) + v * (orderOf y : ℤ) = 1 := by
      refine ⟨Nat.gcdA (orderOf (g p)) (orderOf y), Nat.gcdB (orderOf (g p)) (orderOf y), ?_⟩
      have hg' := Nat.gcd_eq_gcd_ab (orderOf (g p)) (orderOf y)
      rw [hcop_xy.gcd_eq_one, Nat.cast_one] at hg'
      linarith
    refine ⟨v * (orderOf y : ℤ), ?_⟩
    change x ^ (v * (orderOf y : ℤ)) = g p
    rw [hx_eq, hxy_comm.mul_zpow]
    have hy_one : y ^ (v * (orderOf y : ℤ)) = 1 := by
      rw [mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hgp_eq : g p ^ (v * (orderOf y : ℤ)) = g p := by
      have hv : v * (orderOf y : ℤ) = 1 - u * (orderOf (g p) : ℤ) := by linarith
      rw [hv, zpow_sub, zpow_one, mul_comm u, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
        one_zpow, inv_one, mul_one]
    rw [hy_one, hgp_eq, mul_one]
  have hord_x : orderOf x = ∏ p : {p : ℕ // p ∈ (Fintype.card G).primeFactors}, orderOf (g p) := by
    have hprod_ord : ∀ (M : List {p : ℕ // p ∈ (Fintype.card G).primeFactors}),
        M.Nodup → orderOf (M.map g).prod = (M.map (fun p ↦ orderOf (g p))).prod := by
      intro M hM
      induction M with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hM
        simp only [List.map_cons, List.prod_cons]
        have hc : Commute (g a) (t.map g).prod :=
          (hcomm_prod t a fun p hp hpa ↦ hM.1 (hpa ▸ hp)).symm
        have hcop_at : Nat.Coprime (orderOf (g a)) (orderOf (t.map g).prod) :=
          (hord_prod_cop t hM.2 a fun p hp hpa ↦ hM.1 (hpa ▸ hp)).symm
        rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime hcop_at, ih hM.2]
    rw [hprod_ord L hL_nd]
    simp [L, Finset.prod_eq_multiset_prod]
  refine ⟨⟨Subgroup.zpowers x, Group.zpowers_mem_cyclicSubgroups x⟩, fun p ↦ ?_⟩
  have hle :
      (f p).1 ≤ pPartSubgroup (Subgroup.zpowers x)
        (Group.mem_cyclicSubgroups_iff.mp (Group.zpowers_mem_cyclicSubgroups x)) p.1 := by
    rw [← hg p, Subgroup.zpowers_le]
    rcases hord p with ⟨kp, hkp⟩
    exact ⟨hgp_mem p, kp, hkp ▸ pow_orderOf_eq_one (g p)⟩
  have hcard_part :
      Nat.card (pPartSubgroup (Subgroup.zpowers x)
          (Group.mem_cyclicSubgroups_iff.mp (Group.zpowers_mem_cyclicSubgroups x)) p.1) =
        Nat.card (f p).1 := by
    rw [natCard_pPartSubgroup _ _ (Nat.prime_of_mem_primeFactors p.2), Nat.card_zpowers, hord_x]
    rw [Nat.factorization_prod (fun q _ ↦ (orderOf_pos (g q)).ne')]
    change p.1 ^ ((Finsupp.applyAddHom p.1)
      (∑ q : {q : ℕ // q ∈ (Fintype.card G).primeFactors}, (orderOf (g q)).factorization)) = _
    rw [map_sum]
    change p.1 ^ (∑ q : {q : ℕ // q ∈ (Fintype.card G).primeFactors},
      (orderOf (g q)).factorization p.1) = _
    have hsum : (∑ q : {q : ℕ // q ∈ (Fintype.card G).primeFactors},
        (orderOf (g q)).factorization p.1) = (orderOf (g p)).factorization p.1 := by
      refine Finset.sum_eq_single p ?_ (fun h ↦ (h (Finset.mem_univ p)).elim)
      intro q _ hqp
      rcases hord q with ⟨kq, hkq⟩
      rw [hkq, Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors q.2)]
      simp [Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hqp).symm]
    rw [hsum, ← hg p, Nat.card_zpowers]
    rcases hord p with ⟨kp, hkp⟩
    rw [hkp, (Nat.prime_of_mem_primeFactors p.2).factorization_pow, Finsupp.single_eq_same]
  exact (Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard_part)).symm

/-- Proposition `prop:prime`, Eq. (430) (`paper-FQRR-final.tex:416-432`): for a finite nilpotent
group $G$, the looped cyclic-subgroup semi-lattice digraph $\overline{\Lambda(G)}$ is isomorphic
as a vertex-weighted digraph to the indexed tensor product
$\bigotimes_{p \mid \#G} \overline{\Lambda(\mathcal{C}_G^{(p)})}$. -/
noncomputable def nilpotent_addLoops_cyclicSubgroupDigraph_iso (G : Type*) [Group G] [Fintype G]
    [Group.IsNilpotent G] :
    ((cyclicSubgroupDigraph G).addLoops).Iso
      (VertexWeightedDigraph.piTensorProd
        (fun p : {p : ℕ // p ∈ (Fintype.card G).primeFactors} ↦
          (inducedCyclicDigraph (pCyclicSubgroups G p.1)).addLoops)) := by
  classical
  let toFun : Group.cyclicSubgroups G →
      (∀ p : {p : ℕ // p ∈ (Fintype.card G).primeFactors}, pCyclicSubgroups G p.1) :=
    fun C p ↦ ⟨pPartSubgroup C.1 C.2 p.1,
      pPartSubgroup_mem_pCyclicSubgroups C.1 C.2 (Nat.prime_of_mem_primeFactors p.2)⟩
  have hinj : Function.Injective toFun := by
    intro C₁ C₂ h
    apply Subtype.ext
    apply le_antisymm
    · exact (le_iff_pPartSubgroup_le C₁.2 C₂.2).mpr fun p hp ↦ by
        have hp' := congrArg (fun f ↦ (f ⟨p, hp⟩).1) h
        exact le_of_eq hp'
    · exact (le_iff_pPartSubgroup_le C₂.2 C₁.2).mpr fun p hp ↦ by
        have hp' := congrArg (fun f ↦ (f ⟨p, hp⟩).1) h
        exact le_of_eq hp'.symm
  have hsurj : Function.Surjective toFun := by
    intro f
    obtain ⟨C, hC⟩ := exists_cyclic_with_pParts f
    exact ⟨C, funext fun p ↦ Subtype.ext (hC p)⟩
  let e : Group.cyclicSubgroups G ≃
      (∀ p : {p : ℕ // p ∈ (Fintype.card G).primeFactors}, pCyclicSubgroups G p.1) :=
    Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  refine ⟨⟨e, fun {C₁ C₂} ↦ ?_⟩, fun C ↦ ?_⟩
  · simp only [VertexWeightedDigraph.piTensorProd_adj, VertexWeightedDigraph.addLoops_adj,
      inducedCyclicDigraph_adj, cyclicSubgroupDigraph_adj, e, toFun]
    have h1 : C₂.1 < C₁.1 ∨ C₁ = C₂ ↔ C₂.1 ≤ C₁.1 := by
      constructor
      · rintro (hlt | rfl)
        · exact hlt.le
        · exact le_rfl
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inr (Subtype.ext heq.symm)
        · exact Or.inl hlt
    rw [h1, le_iff_pPartSubgroup_le C₂.2 C₁.2]
    constructor
    · intro hall p hp
      rcases hall ⟨p, hp⟩ with hlt | heq
      · exact hlt.le
      · exact le_of_eq (congrArg Subtype.val heq).symm
    · intro hall ⟨p, hp⟩
      rcases eq_or_lt_of_le (hall p hp) with heq | hlt
      · exact Or.inr (Subtype.ext heq.symm)
      · exact Or.inl hlt
  · simp only [VertexWeightedDigraph.piTensorProd_weight, VertexWeightedDigraph.addLoops_weight,
      inducedCyclicDigraph_weight, cyclicSubgroupDigraph_weight, e, toFun]
    rw [← prod_natCard_pPartSubgroup C.1 C.2]
    exact Finset.prod_coe_sort (Fintype.card G).primeFactors
      (fun p ↦ Nat.card (pPartSubgroup C.1 C.2 p))

/-- Proposition `prop:prime` (`paper-FQRR-final.tex:416-420`): for finite nilpotent groups `G, H`
having the same prime divisors of their orders, if $\Lambda(\mathcal{C}_G^{(p)}) \cong
\Lambda(\mathcal{C}_H^{(p)})$ for every prime $p \mid \#G$, then $\Lambda(G) \cong \Lambda(H)$. -/
theorem rel₃_of_nilpotent_pCyclicSubgroups_iso {G H : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] [Group H] [Fintype H] [Group.IsNilpotent H]
    (hpf : (Fintype.card G).primeFactors = (Fintype.card H).primeFactors)
    (hiso : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G →
      Nonempty ((inducedCyclicDigraph (pCyclicSubgroups G p)).Iso
        (inducedCyclicDigraph (pCyclicSubgroups H p)))) :
    Rel₃ G H := by
  rw [rel₃_iff, VertexWeightedDigraph.nonempty_iso_iff_addLoops
    (cyclicSubgroupDigraph_isLoopless G) (cyclicSubgroupDigraph_isLoopless H)]
  have hcomp : ∀ p : {p : ℕ // p ∈ (Fintype.card G).primeFactors},
      Nonempty (((inducedCyclicDigraph (pCyclicSubgroups G p.1)).addLoops).Iso
        ((inducedCyclicDigraph (pCyclicSubgroups H p.1)).addLoops)) := by
    intro p
    rw [← VertexWeightedDigraph.nonempty_iso_iff_addLoops
      (inducedCyclicDigraph_isLoopless _) (inducedCyclicDigraph_isLoopless _)]
    exact hiso p.1 (Nat.prime_of_mem_primeFactors p.2) (Nat.dvd_of_mem_primeFactors p.2)
  let f := fun p ↦ Classical.choice (hcomp p)
  let isoProd := VertexWeightedDigraph.Iso.piTensorProdMap f
  let reidx : (∀ p : {p : ℕ // p ∈ (Fintype.card G).primeFactors}, pCyclicSubgroups H p.1) ≃
      (∀ p : {p : ℕ // p ∈ (Fintype.card H).primeFactors}, pCyclicSubgroups H p.1) :=
    { toFun := fun x p ↦ x ⟨p.1, hpf.symm ▸ p.2⟩
      invFun := fun y p ↦ y ⟨p.1, hpf ▸ p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let isoReidx :
      (VertexWeightedDigraph.piTensorProd
        (fun p : {p : ℕ // p ∈ (Fintype.card G).primeFactors} ↦
          (inducedCyclicDigraph (pCyclicSubgroups H p.1)).addLoops)).Iso
      (VertexWeightedDigraph.piTensorProd
        (fun p : {p : ℕ // p ∈ (Fintype.card H).primeFactors} ↦
          (inducedCyclicDigraph (pCyclicSubgroups H p.1)).addLoops)) :=
    { toRelIso :=
        { toEquiv := reidx
          map_rel_iff' := by
            intro a b
            simp only [VertexWeightedDigraph.piTensorProd_adj, reidx]
            constructor
            · intro h p
              simpa using h ⟨p.1, hpf ▸ p.2⟩
            · intro h p
              simpa using h ⟨p.1, hpf.symm ▸ p.2⟩ }
      map_weight' := by
        intro a
        simp only [VertexWeightedDigraph.piTensorProd_weight, reidx]
        refine Finset.prod_bij (fun p _ ↦ ⟨p.1, hpf.symm ▸ p.2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun q _ ↦ ⟨⟨q.1, hpf ▸ q.2⟩, Finset.mem_univ _, rfl⟩)
          (fun p _ ↦ by simp) }
  exact ⟨(nilpotent_addLoops_cyclicSubgroupDigraph_iso G).trans
    (isoProd.trans (isoReidx.trans (nilpotent_addLoops_cyclicSubgroupDigraph_iso H).symm))⟩

/-! ### 4. Lemma & Claim (`paper-FQRR-final.tex:595-615`): `G ~₅ H → Γ_p(C_G^(p)) ≅ Γ_p(C_H^(p))` -/

/-- Membership in $\cup \mathcal{C}_G^{(p)}$ is equivalent to having $p$-power order (i.e.,
reaching $1_G$ under iterated $p$-th powers). -/
theorem mem_sUnion_pCyclicSubgroups_iff {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {g : G} :
    g ∈ sUnionSubgroups (pCyclicSubgroups G p) ↔ ∃ k : ℕ, g ^ (p ^ k) = 1 := by
  constructor
  · intro hg
    rcases mem_sUnionSubgroups_iff.mp hg with ⟨C, hCp, hgC⟩
    rcases (mem_pCyclicSubgroups_iff.mp hCp).2 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hdvd : orderOf g ∣ p ^ k := by
      rw [← hk]
      have h1 : orderOf (⟨g, hgC⟩ : C) ∣ Nat.card C := orderOf_dvd_natCard _
      simpa [Subgroup.orderOf_mk] using h1
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  · rintro ⟨k, hk⟩
    have hdvd : orderOf g ∣ p ^ k := orderOf_dvd_iff_pow_eq_one.mpr hk
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨j, _, hj⟩
    refine mem_sUnionSubgroups_iff.mpr ⟨Subgroup.zpowers g,
      mem_pCyclicSubgroups_iff.mpr ⟨inferInstance, j, ?_⟩, Subgroup.mem_zpowers g⟩
    rw [Nat.card_zpowers, hj]

/-- Claim (`paper-FQRR-final.tex:606`): if $h \in H$ satisfies $h^p = h$ (i.e., $h^{p-1} = 1$),
then $z \mapsto z^{p-1}$ restricts to an injective homomorphism from the component $H_h$
(elements reaching $h$ under iterated $p$-th powers) into $H_{1_H} = \cup \mathcal{C}_H^{(p)}$. -/
theorem claim_pow_pred_injective_on_component {H : Type*} [Group H] {p : ℕ} (hp : p.Prime)
    {h : H} (hh : h ^ p = h) :
    Set.InjOn (fun z : H ↦ z ^ (p - 1)) {z : H | ∃ i : ℕ, z ^ (p ^ i) = h} := by
  have hp1 : 1 ≤ p := hp.one_le
  have hh1 : h ^ (p - 1) = 1 := by
    have hsplit : h ^ p = h ^ (p - 1) * h := by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ]
    rw [hsplit] at hh
    exact mul_eq_right.mp hh
  suffices key : ∀ (i : ℕ) (z₁ z₂ : H),
      z₁ ^ (p ^ i) = h → (∃ j : ℕ, z₂ ^ (p ^ j) = h) → z₁ ^ (p - 1) = z₂ ^ (p - 1) → z₁ = z₂ by
    rintro z₁ ⟨i, hi⟩ z₂ hz₂ heq
    exact key i z₁ z₂ hi hz₂ heq
  intro i
  induction i with
  | zero =>
    intro z₁ z₂ hz₁ ⟨j, hz₂⟩ heq
    simp only [pow_zero, pow_one] at hz₁
    subst hz₁
    have hz₂_pred : z₂ ^ (p - 1) = 1 := heq.symm.trans hh1
    have hz₂_p : z₂ ^ p = z₂ := by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, hz₂_pred, one_mul]
    have hz₂_pk : ∀ k : ℕ, z₂ ^ (p ^ k) = z₂ := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk => rw [pow_succ, pow_mul, ihk, hz₂_p]
    exact (hz₂_pk j).symm.trans hz₂ |>.symm
  | succ i ih =>
    intro z₁ z₂ hz₁ ⟨j, hz₂⟩ heq
    have hz₁p : (z₁ ^ p) ^ (p ^ i) = h := by
      rw [← pow_mul, ← pow_succ', hz₁]
    have hz₂p_mem : ∃ j' : ℕ, (z₂ ^ p) ^ (p ^ j') = h := by
      cases j with
      | zero =>
        simp only [pow_zero, pow_one] at hz₂
        exact ⟨0, by simp [hz₂, hh]⟩
      | succ j' =>
        exact ⟨j', by rw [← pow_mul, ← pow_succ', hz₂]⟩
    have heq_p : (z₁ ^ p) ^ (p - 1) = (z₂ ^ p) ^ (p - 1) := by
      rw [← pow_mul, mul_comm, pow_mul, heq, ← pow_mul, mul_comm, pow_mul]
    have hp_eq : z₁ ^ p = z₂ ^ p := ih (z₁ ^ p) (z₂ ^ p) hz₁p hz₂p_mem heq_p
    have hsplit : ∀ z : H, z ^ p = z ^ (p - 1) * z := fun z ↦ by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ]
    rw [hsplit z₁, hsplit z₂, heq] at hp_eq
    exact mul_left_cancel hp_eq

private theorem pPowerMap_embedding_of_rel₅ {G H : Type*} [Group G]
    [Group H] {p : ℕ} (hp : p.Prime)
    (hiso : (powerMapDigraph G (p : ℤ)).Iso (powerMapDigraph H (p : ℤ))) :
    ∃ α : sUnionSubgroups (pCyclicSubgroups G p) → sUnionSubgroups (pCyclicSubgroups H p),
      Function.Injective α ∧
      ∀ x y : sUnionSubgroups (pCyclicSubgroups G p), y.1 = x.1 ^ p → (α y).1 = (α x).1 ^ p := by
  have hf : ∀ g : G, hiso (g ^ p) = (hiso g) ^ p := fun g ↦ by
    have hadj : (powerMapDigraph G (p : ℤ)).Adj g (g ^ (p : ℤ)) :=
      (powerMapDigraph_adj (p : ℤ) g (g ^ (p : ℤ))).mpr rfl
    have h1 := (hiso.map_rel_iff (a := g) (b := g ^ (p : ℤ))).mpr hadj
    simpa [powerMapDigraph_adj, zpow_natCast] using h1
  have hfpk : ∀ (k : ℕ) (g : G), hiso (g ^ (p ^ k)) = (hiso g) ^ (p ^ k) := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [pow_succ, pow_mul, hf, ih, ← pow_mul, ← pow_succ]
  set h := hiso 1
  have hh : h ^ p = h := by
    have := hf 1
    simpa [h] using this.symm
  have hh1 : h ^ (p - 1) = 1 := by
    have hsplit : h ^ p = h ^ (p - 1) * h := by
      conv_lhs => rw [← Nat.sub_add_cancel hp.one_le, pow_succ]
    rw [hsplit] at hh
    exact mul_eq_right.mp hh
  have hmemH : ∀ x : sUnionSubgroups (pCyclicSubgroups G p),
      (hiso x.1) ^ (p - 1) ∈ sUnionSubgroups (pCyclicSubgroups H p) := by
    intro x
    rw [mem_sUnion_pCyclicSubgroups_iff hp]
    obtain ⟨k, hk⟩ := (mem_sUnion_pCyclicSubgroups_iff hp).mp x.2
    refine ⟨k, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, ← hfpk k x.1, hk, hh1]
  refine ⟨fun x ↦ ⟨(hiso x.1) ^ (p - 1), hmemH x⟩, ?_, ?_⟩
  · intro x₁ x₂ heq
    have hval : (hiso x₁.1) ^ (p - 1) = (hiso x₂.1) ^ (p - 1) := congrArg Subtype.val heq
    have hx₁ : ∃ i : ℕ, (hiso x₁.1) ^ (p ^ i) = h := by
      obtain ⟨i, hi⟩ := (mem_sUnion_pCyclicSubgroups_iff hp).mp x₁.2
      exact ⟨i, by rw [← hfpk i x₁.1, hi]⟩
    have hx₂ : ∃ i : ℕ, (hiso x₂.1) ^ (p ^ i) = h := by
      obtain ⟨i, hi⟩ := (mem_sUnion_pCyclicSubgroups_iff hp).mp x₂.2
      exact ⟨i, by rw [← hfpk i x₂.1, hi]⟩
    have hEq := claim_pow_pred_injective_on_component hp hh hx₁ hx₂ hval
    exact Subtype.ext (hiso.injective hEq)
  · intro x y hy
    change (hiso y.1) ^ (p - 1) = ((hiso x.1) ^ (p - 1)) ^ p
    rw [hy, hf x.1, ← pow_mul, mul_comm, pow_mul]

/-- Lemma (`paper-FQRR-final.tex:595-615`): if $G, H$ are finite groups with $G \sim_5 H$ and
$p$ is prime, then $\Gamma_p(\mathcal{C}_G^{(p)}) \cong \Gamma_p(\mathcal{C}_H^{(p)})$. -/
theorem rel₅_imp_pPowerMapDigraph_iso {G H : Type*} [Group G] [Finite G]
    [Group H] [Finite H] (h : Rel₅ G H) {p : ℕ} (hp : p.Prime) :
    Nonempty ((inducedPowerMapDigraph (pCyclicSubgroups G p) (p : ℤ)).Iso
      (inducedPowerMapDigraph (pCyclicSubgroups H p) (p : ℤ))) := by
  obtain ⟨isoGH⟩ := (rel₅_iff.mp h) (p : ℤ)
  obtain ⟨α, hα_inj, hα_hom⟩ := pPowerMap_embedding_of_rel₅ hp isoGH
  obtain ⟨β, hβ_inj, _⟩ := pPowerMap_embedding_of_rel₅ hp isoGH.symm
  let _ := Fintype.ofFinite (sUnionSubgroups (pCyclicSubgroups G p))
  let _ := Fintype.ofFinite (sUnionSubgroups (pCyclicSubgroups H p))
  have hcard : Fintype.card (sUnionSubgroups (pCyclicSubgroups G p)) =
      Fintype.card (sUnionSubgroups (pCyclicSubgroups H p)) :=
    le_antisymm (Fintype.card_le_of_injective α hα_inj) (Fintype.card_le_of_injective β hβ_inj)
  have hbij : Function.Bijective α :=
    (Fintype.bijective_iff_injective_and_card α).mpr ⟨hα_inj, hcard⟩
  refine ⟨⟨Equiv.ofBijective α hbij, fun {x y} ↦ ?_⟩⟩
  simp only [inducedPowerMapDigraph_adj, Equiv.ofBijective_apply, zpow_natCast]
  constructor
  · intro hxy
    have hxp_mem : x.1 ^ p ∈ sUnionSubgroups (pCyclicSubgroups G p) :=
      pow_mem_sUnionSubgroups x.2 p
    have h1 := hα_hom x ⟨x.1 ^ p, hxp_mem⟩ rfl
    have h2 : α y = α ⟨x.1 ^ p, hxp_mem⟩ := Subtype.ext (hxy.trans h1.symm)
    exact congrArg Subtype.val (hα_inj h2)
  · intro hxy
    exact hα_hom x y hxy

end Papers.arxiv_2609_20516
