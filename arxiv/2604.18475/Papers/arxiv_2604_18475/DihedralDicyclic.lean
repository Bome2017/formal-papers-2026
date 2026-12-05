module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Ranjan, Shubh Narayan Singh, Surbhi
   Kumari, Shidra Jamil, "On the Independence Number of the Prime-Coprime Graph of a Finite
   Group", arXiv:2604.18475, https://arxiv.org/abs/2604.18475. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.OrderOfElement.PrimeCoprimeGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2604_18475.GeneralBound

import PaperLib.Combinatorics.ErdosHajnal.Basic
import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2604_18475.SplitGraph
import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount

/-!
# Prime-Coprime Graph Independence Numbers for Dihedral and Dicyclic Groups

This module formalizes the prime-coprime graph structural decompositions and exact independence
numbers for finite dihedral groups `DihedralGroup n` ($D_{2n}$) and dicyclic / generalized
quaternion groups `QuaternionGroup n` ($Q_{4n}$), proved unconditionally under standard Lean
axioms.

## Main declarations

- **Dihedral groups ($D_{2n}$, `n ≥ 3`)**:
  - `Papers.arxiv_2604_18475.primeCoprimeGraph_dihedral_isoJoin`: explicit graph isomorphism
    `Θ(D_{2n}) ≃g Θ(ℤ_n) ∨ K_n` proved directly from element orders and universal domination of
    reflections.
  - `Papers.arxiv_2604_18475.indepNum_primeCoprimeGraph_dihedral`: exact equality
    `α(Θ(D_{2n})) = α(Θ(ℤ_n))` for all `n ≥ 3`.
- **Dicyclic groups ($Q_{4n}$, odd `n`)**:
  - `Papers.arxiv_2604_18475.primeCoprimeGraph_quaternion_odd_isoJoin`: explicit graph
    isomorphism `Θ(Q_{4n}) ≃g Θ(ℤ_{2n}) ∨ E_{2n}` for odd `n`.
  - `Papers.arxiv_2604_18475.indepNum_primeCoprimeGraph_quaternion_odd`: exact formula
    `α(Θ(Q_{4n})) = 2n` for odd `n`.
- **Dicyclic groups ($Q_{4n}$, even `n = 2 ^ k * m`, `k ≥ 1`, `m` odd)**:
  - `Papers.arxiv_2604_18475.natCard_semiprimeOrderSet_quaternion_four`: exact cardinality
    `|I_4(Q_{4n})| = 4n - 2m`.
  - `Papers.arxiv_2604_18475.indepNum_primeCoprimeGraph_quaternion_even`: exact formula
    `α(Θ(Q_{4n})) = 4n - 2m`.
- **Non-degenerate witnesses**: exact evaluations for `DihedralGroup 3`, `DihedralGroup 4`,
  `DihedralGroup 6`, `QuaternionGroup 3`, `QuaternionGroup 4`, and `QuaternionGroup 6`.

## Source correspondence

`p2-rr-sns-arxiv-version.tex` (Section 3, lines 566–629):
- Lines 574–581 (`D_{2n}`): `primeCoprimeGraph_dihedral_isoJoin`,
  `indepNum_primeCoprimeGraph_dihedral`.
- Lines 598–609 (`Q_{4n}`, odd `n`): `primeCoprimeGraph_quaternion_odd_isoJoin`,
  `indepNum_primeCoprimeGraph_quaternion_odd`.
- Lines 616–628 (`Q_{4n}`, even `n`): `natCard_semiprimeOrderSet_quaternion_four`,
  `indepNum_primeCoprimeGraph_quaternion_even`.

## Formalization Notes

None for lines 566–629.
-/

@[expose] public section

namespace Papers.arxiv_2604_18475

open PaperLib

/-! ### Dihedral Groups `D_{2n}` -/

section Dihedral

private lemma orderOf_dihedral_r_eq_orderOf_zmod {n : ℕ} [NeZero n] (i : ZMod n) :
    orderOf (DihedralGroup.r i) = orderOf (Multiplicative.ofAdd i) := by
  rw [DihedralGroup.orderOf_r]
  change n / Nat.gcd n i.val = addOrderOf i
  conv_rhs => rw [← ZMod.natCast_zmod_val i, ZMod.addOrderOf_coe i.val (NeZero.ne n)]

private lemma sr_mem_primeIdentitySet {n : ℕ} (j : ZMod n) :
    DihedralGroup.sr j ∈ Group.primeIdentitySet (DihedralGroup n) :=
  Group.mem_primeIdentitySet_iff.mpr
    (Or.inr (by rw [DihedralGroup.orderOf_sr]; exact Nat.prime_two))

/-- For every integer `n ≥ 3`, the prime-coprime graph
`Group.primeCoprimeGraph (DihedralGroup n)` is isomorphic to the complete join of
`Group.primeCoprimeGraph (Multiplicative (ZMod n))` with the complete graph `⊤` on `ZMod n`. -/
def primeCoprimeGraph_dihedral_isoJoin {n : ℕ} (hn : 3 ≤ n) :
    Group.primeCoprimeGraph (DihedralGroup n) ≃g
      (Group.primeCoprimeGraph (Multiplicative (ZMod n))).join (⊤ : SimpleGraph (ZMod n)) where
  toFun
    | .r i => .inl (Multiplicative.ofAdd i)
    | .sr i => .inr i
  invFun
    | .inl g => .r (Multiplicative.toAdd g)
    | .inr i => .sr i
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro (g | i) <;> rfl
  map_rel_iff' := by
    have : NeZero n := ⟨by omega⟩
    rintro (i | i) (j | j)
    · change ((Group.primeCoprimeGraph (Multiplicative (ZMod n))).join ⊤).Adj
          (Sum.inl (Multiplicative.ofAdd i)) (Sum.inl (Multiplicative.ofAdd j)) ↔ _
      simp only [SimpleGraph.join_adj_inl, Group.primeCoprimeGraph_adj,
        orderOf_dihedral_r_eq_orderOf_zmod, ne_eq, Multiplicative.ofAdd.injective.eq_iff,
        DihedralGroup.r.injEq]
    · change ((Group.primeCoprimeGraph (Multiplicative (ZMod n))).join ⊤).Adj
          (Sum.inl (Multiplicative.ofAdd i)) (Sum.inr j) ↔ _
      simp only [SimpleGraph.join_adj_inl_inr, true_iff]
      exact (Group.isUniversal_of_mem_primeIdentitySet (sr_mem_primeIdentitySet j) (by simp)).symm
    · change ((Group.primeCoprimeGraph (Multiplicative (ZMod n))).join ⊤).Adj
          (Sum.inr i) (Sum.inl (Multiplicative.ofAdd j)) ↔ _
      simp only [SimpleGraph.join_adj_inr_inl, true_iff]
      exact Group.isUniversal_of_mem_primeIdentitySet (sr_mem_primeIdentitySet i) (by simp)
    · change ((Group.primeCoprimeGraph (Multiplicative (ZMod n))).join ⊤).Adj
          (Sum.inr i) (Sum.inr j) ↔ _
      simp only [SimpleGraph.join_adj_inr, SimpleGraph.top_adj]
      exact ⟨fun hij ↦ Group.isUniversal_of_mem_primeIdentitySet (sr_mem_primeIdentitySet i)
          (by simpa),
        fun hadj hij ↦ hadj.ne (by simp [hij])⟩

@[simp]
theorem primeCoprimeGraph_dihedral_isoJoin_r {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    primeCoprimeGraph_dihedral_isoJoin hn (DihedralGroup.r i) =
      Sum.inl (Multiplicative.ofAdd i) := rfl

@[simp]
theorem primeCoprimeGraph_dihedral_isoJoin_sr {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    primeCoprimeGraph_dihedral_isoJoin hn (DihedralGroup.sr i) = Sum.inr i := rfl

@[simp]
theorem primeCoprimeGraph_dihedral_isoJoin_symm_inl {n : ℕ} (hn : 3 ≤ n)
    (g : Multiplicative (ZMod n)) :
    (primeCoprimeGraph_dihedral_isoJoin hn).symm (Sum.inl g) =
      DihedralGroup.r (Multiplicative.toAdd g) := rfl

@[simp]
theorem primeCoprimeGraph_dihedral_isoJoin_symm_inr {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    (primeCoprimeGraph_dihedral_isoJoin hn).symm (Sum.inr i) = DihedralGroup.sr i := rfl

/-- For every integer `n ≥ 3`, the independence number of the prime-coprime graph of
`DihedralGroup n` equals that of `Multiplicative (ZMod n)`. -/
theorem indepNum_primeCoprimeGraph_dihedral {n : ℕ} (hn : 3 ≤ n) :
    (Group.primeCoprimeGraph (DihedralGroup n)).indepNum =
      (Group.primeCoprimeGraph (Multiplicative (ZMod n))).indepNum := by
  have : NeZero n := ⟨by omega⟩
  rw [SimpleGraph.indepNum_congr (primeCoprimeGraph_dihedral_isoJoin hn), indepNum_join,
    SimpleGraph.indepNum_top_of_nonempty]
  have hpos : 1 ≤ (Group.primeCoprimeGraph (Multiplicative (ZMod n))).indepNum := by
    rw [← SimpleGraph.cliqueNum_compl]
    exact Nat.pos_of_ne_zero (SimpleGraph.cliqueNum_ne_zero_of_finite _)
  exact Nat.max_eq_left hpos

end Dihedral

/-! ### Dicyclic Groups `Q_{4n}` — Odd Case -/

section DicyclicOdd

private lemma orderOf_quaternion_a_eq_orderOf_zmod {n : ℕ} [NeZero n] (i : ZMod (2 * n)) :
    orderOf (QuaternionGroup.a i) = orderOf (Multiplicative.ofAdd i) := by
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  rw [QuaternionGroup.orderOf_a]
  change 2 * n / Nat.gcd (2 * n) i.val = addOrderOf i
  conv_rhs => rw [← ZMod.natCast_zmod_val i, ZMod.addOrderOf_coe i.val (NeZero.ne (2 * n))]

private lemma not_four_dvd_orderOf_quaternion_a {n : ℕ} (hodd : Odd n) (i : ZMod (2 * n)) :
    ¬ 4 ∣ orderOf (QuaternionGroup.a i) := by
  have : NeZero n := ⟨hodd.pos.ne'⟩
  intro hdvd
  have hord : orderOf (QuaternionGroup.a i) ∣ 2 * n := by
    rw [QuaternionGroup.orderOf_a]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (2 * n) i.val)
  obtain ⟨t, ht⟩ := hdvd.trans hord
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma gcd_orderOf_a_four_eq_one_or_prime {n : ℕ} (hodd : Odd n) (i j : ZMod (2 * n)) :
    Nat.gcd (orderOf (QuaternionGroup.a i)) (orderOf (QuaternionGroup.xa j)) = 1 ∨
      Nat.Prime (Nat.gcd (orderOf (QuaternionGroup.a i)) (orderOf (QuaternionGroup.xa j))) := by
  have : NeZero n := ⟨hodd.pos.ne'⟩
  rw [QuaternionGroup.orderOf_xa]
  set d := Nat.gcd (orderOf (QuaternionGroup.a i)) 4
  have hd4 : d ∣ 4 := Nat.gcd_dvd_right _ _
  have hdle : d ≤ 4 := Nat.le_of_dvd (by decide) hd4
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ (by decide)
  have hdne4 : d ≠ 4 := fun h ↦ not_four_dvd_orderOf_quaternion_a hodd i (h ▸ Nat.gcd_dvd_left _ _)
  have hdne3 : d ≠ 3 := fun h ↦ by rw [h] at hd4; exact (by decide : ¬ 3 ∣ 4) hd4
  rcases (by omega : d = 1 ∨ d = 2) with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (h2 ▸ Nat.prime_two)

/-- For every odd positive integer `n`, `Group.primeCoprimeGraph (QuaternionGroup n)` is
isomorphic to the complete join of `Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))` with
the edgeless graph `⊥` on `ZMod (2 * n)`. -/
def primeCoprimeGraph_quaternion_odd_isoJoin {n : ℕ} (hodd : Odd n) :
    Group.primeCoprimeGraph (QuaternionGroup n) ≃g
      (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).join
        (⊥ : SimpleGraph (ZMod (2 * n))) where
  toFun
    | .a i => .inl (Multiplicative.ofAdd i)
    | .xa i => .inr i
  invFun
    | .inl g => .a (Multiplicative.toAdd g)
    | .inr i => .xa i
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro (g | i) <;> rfl
  map_rel_iff' := by
    have : NeZero n := ⟨hodd.pos.ne'⟩
    rintro (i | i) (j | j)
    · change ((Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).join ⊥).Adj
          (Sum.inl (Multiplicative.ofAdd i)) (Sum.inl (Multiplicative.ofAdd j)) ↔ _
      simp only [SimpleGraph.join_adj_inl, Group.primeCoprimeGraph_adj,
        orderOf_quaternion_a_eq_orderOf_zmod, ne_eq, Multiplicative.ofAdd.injective.eq_iff,
        QuaternionGroup.a.injEq]
    · change ((Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).join ⊥).Adj
          (Sum.inl (Multiplicative.ofAdd i)) (Sum.inr j) ↔ _
      simp only [SimpleGraph.join_adj_inl_inr, Group.primeCoprimeGraph_adj, true_iff]
      exact ⟨by simp, gcd_orderOf_a_four_eq_one_or_prime hodd i j⟩
    · change ((Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).join ⊥).Adj
          (Sum.inr i) (Sum.inl (Multiplicative.ofAdd j)) ↔ _
      simp only [SimpleGraph.join_adj_inr_inl, Group.primeCoprimeGraph_adj, true_iff]
      refine ⟨by simp, ?_⟩
      rw [Nat.gcd_comm]
      exact gcd_orderOf_a_four_eq_one_or_prime hodd j i
    · change ((Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).join ⊥).Adj
          (Sum.inr i) (Sum.inr j) ↔ _
      simp only [SimpleGraph.join_adj_inr, SimpleGraph.bot_adj, false_iff,
        Group.primeCoprimeGraph_adj, QuaternionGroup.orderOf_xa, Nat.gcd_self]
      intro ⟨_, h⟩
      rcases h with h1 | hp
      · exact (by decide : (4 : ℕ) ≠ 1) h1
      · exact (by decide : ¬ Nat.Prime 4) hp

@[simp]
theorem primeCoprimeGraph_quaternion_odd_isoJoin_a {n : ℕ} (hodd : Odd n) (i : ZMod (2 * n)) :
    primeCoprimeGraph_quaternion_odd_isoJoin hodd (QuaternionGroup.a i) =
      Sum.inl (Multiplicative.ofAdd i) := rfl

@[simp]
theorem primeCoprimeGraph_quaternion_odd_isoJoin_xa {n : ℕ} (hodd : Odd n) (i : ZMod (2 * n)) :
    primeCoprimeGraph_quaternion_odd_isoJoin hodd (QuaternionGroup.xa i) = Sum.inr i := rfl

@[simp]
theorem primeCoprimeGraph_quaternion_odd_isoJoin_symm_inl {n : ℕ} (hodd : Odd n)
    (g : Multiplicative (ZMod (2 * n))) :
    (primeCoprimeGraph_quaternion_odd_isoJoin hodd).symm (Sum.inl g) =
      QuaternionGroup.a (Multiplicative.toAdd g) := rfl

@[simp]
theorem primeCoprimeGraph_quaternion_odd_isoJoin_symm_inr {n : ℕ} (hodd : Odd n)
    (i : ZMod (2 * n)) :
    (primeCoprimeGraph_quaternion_odd_isoJoin hodd).symm (Sum.inr i) =
      QuaternionGroup.xa i := rfl

/-- For every odd positive integer `n`, the independence number of
`Group.primeCoprimeGraph (QuaternionGroup n)` equals `2 * n`. -/
theorem indepNum_primeCoprimeGraph_quaternion_odd {n : ℕ} (hodd : Odd n) :
    (Group.primeCoprimeGraph (QuaternionGroup n)).indepNum = 2 * n := by
  have : NeZero n := ⟨hodd.pos.ne'⟩
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  rw [SimpleGraph.indepNum_congr (primeCoprimeGraph_quaternion_odd_isoJoin hodd), indepNum_join,
    SimpleGraph.indepNum_bot, Nat.card_zmod]
  have hle : (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).indepNum ≤ 2 * n := by
    rw [← SimpleGraph.cliqueNum_compl]
    calc (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n))))ᶜ.cliqueNum
        ≤ Nat.card (Multiplicative (ZMod (2 * n))) := SimpleGraph.cliqueNum_le_natCard _
      _ = 2 * n := by
        rw [Nat.card_congr ⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ ↦ rfl,
          fun _ ↦ rfl⟩, Nat.card_zmod]
  exact max_eq_right hle

end DicyclicOdd

/-! ### Dicyclic Groups `Q_{4n}` — Even Case -/

section DicyclicEven

private def semiprimeOrderSetQuaternionEquiv {n : ℕ} [NeZero n] :
    semiprimeOrderSet (QuaternionGroup n) 4 ≃
      semiprimeOrderSet (Multiplicative (ZMod (2 * n))) 4 ⊕ ZMod (2 * n) where
  toFun
    | ⟨.a i, hi⟩ => .inl ⟨Multiplicative.ofAdd i, by
        rwa [mem_semiprimeOrderSet_iff, ← orderOf_quaternion_a_eq_orderOf_zmod]⟩
    | ⟨.xa i, _⟩ => .inr i
  invFun
    | .inl ⟨g, hg⟩ => ⟨.a (Multiplicative.toAdd g), by
        rw [mem_semiprimeOrderSet_iff, orderOf_quaternion_a_eq_orderOf_zmod]
        exact hg⟩
    | .inr i => ⟨.xa i, by rw [mem_semiprimeOrderSet_iff, QuaternionGroup.orderOf_xa]⟩
  left_inv := by rintro ⟨i | i, hi⟩ <;> rfl
  right_inv := by rintro (⟨g, hg⟩ | i) <;> rfl

private lemma natCard_semiprimeOrderSet_zmod_two_mul_four {n k m : ℕ} (hk : 1 ≤ k) (hm : Odd m)
    (heq : n = 2 ^ k * m) :
    Nat.card (semiprimeOrderSet (Multiplicative (ZMod (2 * n))) 4) = 2 * n - 2 * m := by
  have hn_pos : 0 < n := heq ▸ mul_pos (pow_pos (by decide) k) hm.pos
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) hn_pos.ne'⟩
  have hcard : Fintype.card (Multiplicative (ZMod (2 * n))) = 2 * n := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have h2n_eq : 2 * n = 2 ^ (k + 1) * m := by rw [heq, pow_succ']; ring
  have h4_dvd_pow : 4 ∣ 2 ^ (k + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hdvd4 : 4 ∣ Fintype.card (Multiplicative (ZMod (2 * n))) := by
    rw [hcard, h2n_eq]
    exact dvd_mul_of_dvd_left h4_dvd_pow m
  have key := IsCyclic.card_filter_dvd_orderOf_mul_prod_primeFactors
    (α := Multiplicative (ZMod (2 * n))) hdvd4
  have hpf : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl]
    exact Nat.primeFactors_prime_pow (by decide) Nat.prime_two
  have hfac4 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.prime_two.factorization_pow]
    simp
  have hfac2n : (2 * n).factorization 2 = k + 1 := by
    rw [h2n_eq, Nat.factorization_mul (pow_ne_zero _ (by decide)) hm.pos.ne',
      Finsupp.coe_add, Pi.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
  rw [hpf, Finset.prod_singleton, Finset.prod_singleton, hcard, hfac2n, hfac4,
    show k + 1 - 2 + 1 = k by omega] at key
  have h2k_sub : 2 * n * (2 ^ k - 1) = (2 * n - 2 * m) * 2 ^ k := by
    calc 2 * n * (2 ^ k - 1)
        = (2 * m * (2 ^ k - 1)) * 2 ^ k := by rw [heq]; ring
      _ = (2 * n - 2 * m) * 2 ^ k := by
        congr 1
        rw [Nat.mul_sub, mul_one, heq]
        ring_nf
  rw [h2k_sub] at key
  have hfin : (Finset.univ.filter fun τ : Multiplicative (ZMod (2 * n)) ↦ 4 ∣ orderOf τ).card =
      2 * n - 2 * m :=
    Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) k) key
  rw [natCard_semiprimeOrderSet_eq]
  exact hfin

/-- For every even positive integer `n = 2 ^ k * m` with `k ≥ 1` and `m` odd, the set
`I_4(Q_{4n})` of elements of `QuaternionGroup n` whose order is divisible by `4` has cardinality
`4 * n - 2 * m`. -/
theorem natCard_semiprimeOrderSet_quaternion_four {n k m : ℕ} (hk : 1 ≤ k) (hm : Odd m)
    (heq : n = 2 ^ k * m) :
    Nat.card (semiprimeOrderSet (QuaternionGroup n) 4) = 4 * n - 2 * m := by
  have hn_pos : 0 < n := heq ▸ mul_pos (pow_pos (by decide) k) hm.pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) hn_pos.ne'⟩
  rw [Nat.card_congr semiprimeOrderSetQuaternionEquiv, Nat.card_sum, Nat.card_zmod,
    natCard_semiprimeOrderSet_zmod_two_mul_four hk hm heq]
  have h2m_le : 2 * m ≤ n := by
    rw [heq]
    exact Nat.mul_le_mul_right m (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)
  omega

/-- For every even positive integer `n = 2 ^ k * m` with `k ≥ 1` and `m` odd, the independence
number of `Group.primeCoprimeGraph (QuaternionGroup n)` equals `4 * n - 2 * m`. -/
theorem indepNum_primeCoprimeGraph_quaternion_even {n k m : ℕ} (hk : 1 ≤ k) (hm : Odd m)
    (heq : n = 2 ^ k * m) :
    (Group.primeCoprimeGraph (QuaternionGroup n)).indepNum = 4 * n - 2 * m := by
  have hm_pos : 0 < m := hm.pos
  have h2k_ge : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  have h2m_le : 2 * m ≤ n := by rw [heq]; exact Nat.mul_le_mul_right m h2k_ge
  have hn_ge2 : 2 ≤ n := le_trans (by omega) h2m_le
  have : NeZero n := ⟨by omega⟩
  have h4_mem : 4 ∈ semiprimeDivisors (4 * n) :=
    mem_semiprimeDivisors_iff.mpr
      ⟨Nat.prime_two.mul_isAlmostPrime_two Nat.prime_two, dvd_mul_right 4 n, by omega⟩
  have hlower : 4 * n - 2 * m ≤ (Group.primeCoprimeGraph (QuaternionGroup n)).indepNum := by
    rw [← natCard_semiprimeOrderSet_quaternion_four hk hm heq]
    exact card_semiprimeOrderSet_le_indepNum h4_mem
  refine le_antisymm ?_ hlower
  obtain ⟨I, hI⟩ := (Group.primeCoprimeGraph (QuaternionGroup n)).exists_isNIndepSet_indepNum
  have hlt : 2 * n < I.card := by rw [hI.card_eq]; omega
  have hex_xa : ∃ i : ZMod (2 * n), QuaternionGroup.xa i ∈ I := by
    by_contra hno
    push Not at hno
    have hsub : I ⊆ Finset.univ.image QuaternionGroup.a := fun x hx ↦ by
      rcases x with i | i
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · exact absurd hx (hno i)
    have hle_card : I.card ≤ 2 * n := by
      have : NeZero (2 * n) := ⟨by omega⟩
      calc I.card ≤ (Finset.univ.image QuaternionGroup.a).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (ZMod (2 * n))).card := Finset.card_image_le
        _ = 2 * n := ZMod.card (2 * n)
    omega
  obtain ⟨i₀, hi₀⟩ := hex_xa
  have hsub_four : I ⊆ semiprimeOrderFinset (QuaternionGroup n) 4 := fun x hx ↦ by
    rw [mem_semiprimeOrderFinset_iff]
    by_cases hxeq : x = QuaternionGroup.xa i₀
    · rw [hxeq, QuaternionGroup.orderOf_xa]
    · have hnadj := hI.isIndepSet hx hi₀ hxeq
      dsimp only at hnadj
      rw [Group.primeCoprimeGraph_adj, QuaternionGroup.orderOf_xa] at hnadj
      push Not at hnadj
      have hgcd := hnadj hxeq
      set d := Nat.gcd (orderOf x) 4
      have hd4 : d ∣ 4 := Nat.gcd_dvd_right _ _
      have hdle : d ≤ 4 := Nat.le_of_dvd (by decide) hd4
      have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ (by decide)
      have hd1 : d ≠ 1 := hgcd.1
      have hd2 : d ≠ 2 := fun h ↦ hgcd.2 (h ▸ Nat.prime_two)
      have hd3 : d ≠ 3 := fun h ↦ by rw [h] at hd4; exact (by decide : ¬ 3 ∣ 4) hd4
      have hd4_eq : d = 4 := by omega
      exact hd4_eq ▸ Nat.gcd_dvd_left (orderOf x) 4
  calc (Group.primeCoprimeGraph (QuaternionGroup n)).indepNum
      = I.card := hI.card_eq.symm
    _ ≤ (semiprimeOrderFinset (QuaternionGroup n) 4).card := Finset.card_le_card hsub_four
    _ = Nat.card (semiprimeOrderSet (QuaternionGroup n) 4) :=
        (natCard_semiprimeOrderSet_eq (QuaternionGroup n) 4).symm
    _ = 4 * n - 2 * m := natCard_semiprimeOrderSet_quaternion_four hk hm heq

end DicyclicEven

/-! ### Non-Degenerate Witnesses -/

section Witnesses

private lemma orderOf_multiplicative_ofAdd_zmod {n : ℕ} [NeZero n] (k : ZMod n) :
    orderOf (Multiplicative.ofAdd k) = n / Nat.gcd n k.val := by
  change addOrderOf k = n / Nat.gcd n k.val
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  exact ZMod.addOrderOf_coe k.val (NeZero.ne n)

/-- Witness for `DihedralGroup 3`: `α(Θ(D_6)) = α(Θ(ℤ_3)) = 1`. -/
theorem indepNum_primeCoprimeGraph_dihedral_three :
    (Group.primeCoprimeGraph (DihedralGroup 3)).indepNum = 1 := by
  rw [indepNum_primeCoprimeGraph_dihedral (by decide), Group.primeCoprimeGraph_zmod_three_eq_top,
    SimpleGraph.indepNum_top_of_nonempty]

/-- Witness for `DihedralGroup 4`: `α(Θ(D_8)) = α(Θ(ℤ_4)) = 2`. -/
theorem indepNum_primeCoprimeGraph_dihedral_four :
    (Group.primeCoprimeGraph (DihedralGroup 4)).indepNum = 2 := by
  rw [indepNum_primeCoprimeGraph_dihedral (by decide)]
  let K : Set (Multiplicative (ZMod 4)) := {1, Multiplicative.ofAdd (2 : ZMod 4)}
  let I : Set (Multiplicative (ZMod 4)) :=
    {Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (3 : ZMod 4)}
  have hpart :
      IsCompleteSplitPartition (Group.primeCoprimeGraph (Multiplicative (ZMod 4))) K I := by
    refine ⟨⟨⟨1, by simp [K]⟩, ⟨Multiplicative.ofAdd 1, by simp [I]⟩, ?_⟩, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Set.disjoint_iff, K, I]
        rintro g ⟨(hK | hK), (hI | hI)⟩ <;> subst hK <;> revert hI <;> decide
      · ext g
        rcases Multiplicative.ofAdd.surjective g with ⟨k, rfl⟩
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
          iff_true, K, I]
        fin_cases k <;> decide
      · intro u hu v hv huv
        have hu_mem : u ∈ Group.primeIdentitySet (Multiplicative (ZMod 4)) := by
          rcases hu with rfl | rfl
          · exact Group.one_mem_primeIdentitySet
          · rw [Group.mem_primeIdentitySet_iff, orderOf_multiplicative_ofAdd_zmod]
            exact Or.inr (by decide)
        exact Group.isUniversal_of_mem_primeIdentitySet hu_mem huv
      · intro u hu v hv huv hadj
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv rfl
        · rw [Group.primeCoprimeGraph_adj, orderOf_multiplicative_ofAdd_zmod,
            orderOf_multiplicative_ofAdd_zmod] at hadj
          revert hadj; decide
        · rw [Group.primeCoprimeGraph_adj, orderOf_multiplicative_ofAdd_zmod,
            orderOf_multiplicative_ofAdd_zmod] at hadj
          revert hadj; decide
        · exact huv rfl
    · intro k hk i hi
      have hne : k ≠ i := by
        rcases hk with rfl | rfl <;> rcases hi with rfl | rfl <;> decide
      have hk_mem : k ∈ Group.primeIdentitySet (Multiplicative (ZMod 4)) := by
        rcases hk with rfl | rfl
        · exact Group.one_mem_primeIdentitySet
        · rw [Group.mem_primeIdentitySet_iff, orderOf_multiplicative_ofAdd_zmod]
          exact Or.inr (by decide)
      exact Group.isUniversal_of_mem_primeIdentitySet hk_mem hne
  rw [hpart.indepNum_eq]
  have hI : Nat.card I = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  exact hI

/-- Witness for `DihedralGroup 6`: `α(Θ(D_{12})) = α(Θ(ℤ_6)) = 2`. -/
theorem indepNum_primeCoprimeGraph_dihedral_six :
    (Group.primeCoprimeGraph (DihedralGroup 6)).indepNum = 2 := by
  rw [indepNum_primeCoprimeGraph_dihedral (by decide), indepNum_primeCoprimeGraph_zmod_six]

/-- Witness for odd dicyclic group `QuaternionGroup 3`: `α(Θ(Q_{12})) = 6`. -/
theorem indepNum_primeCoprimeGraph_quaternion_three :
    (Group.primeCoprimeGraph (QuaternionGroup 3)).indepNum = 6 :=
  indepNum_primeCoprimeGraph_quaternion_odd (by decide : Odd 3)

/-- Witness for generalized quaternion group `QuaternionGroup 4` (`k = 2`, `m = 1`):
`|I_4(Q_{16})| = 14` and `α(Θ(Q_{16})) = 14`. -/
theorem indepNum_primeCoprimeGraph_quaternion_four :
    Nat.card (semiprimeOrderSet (QuaternionGroup 4) 4) = 14 ∧
      (Group.primeCoprimeGraph (QuaternionGroup 4)).indepNum = 14 :=
  ⟨natCard_semiprimeOrderSet_quaternion_four (by decide : 1 ≤ 2) (by decide : Odd 1)
      (by decide : 4 = 2 ^ 2 * 1),
    indepNum_primeCoprimeGraph_quaternion_even (by decide : 1 ≤ 2) (by decide : Odd 1)
      (by decide : 4 = 2 ^ 2 * 1)⟩

/-- Witness for even dicyclic group `QuaternionGroup 6` (`k = 1`, `m = 3`):
`|I_4(Q_{24})| = 18` and `α(Θ(Q_{24})) = 18`. -/
theorem indepNum_primeCoprimeGraph_quaternion_six :
    Nat.card (semiprimeOrderSet (QuaternionGroup 6) 4) = 18 ∧
      (Group.primeCoprimeGraph (QuaternionGroup 6)).indepNum = 18 :=
  ⟨natCard_semiprimeOrderSet_quaternion_four (by decide : 1 ≤ 1) (by decide : Odd 3)
      (by decide : 6 = 2 ^ 1 * 3),
    indepNum_primeCoprimeGraph_quaternion_even (by decide : 1 ≤ 1) (by decide : Odd 3)
      (by decide : 6 = 2 ^ 1 * 3)⟩

end Witnesses

end Papers.arxiv_2604_18475
