module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkata Subbaiah Yerrapati, Rahul Dixit,
   Ajay Kumar Shukla, "Twisted Frobenius-Schur Indicators and Character Degree Sums in Dihedral
   Groups", arXiv:2605.22127, https://arxiv.org/abs/2605.22127. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22127.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Classification of Groups of Order 2p

This module formalizes the classification of finite groups of order `2 * p` for a prime `p`,
proving that every such group is isomorphic either to `Multiplicative (ZMod (2 * p))` or to
`DihedralGroup p`, and deducing the abelian-versus-dihedral dichotomy.

## Main declarations

* `mulEquiv_zmod_or_dihedralGroup_of_card_eq_two_mul_prime`: every group of order `2 * p` with `p`
  prime is isomorphic either to `Multiplicative (ZMod (2 * p))` or to `DihedralGroup p`.
* `isMulCommutative_or_nonempty_mulEquiv_dihedralGroup_of_card_eq_two_mul_prime`: every group of
  order `2 * p` with `p` prime is either abelian or isomorphic to `DihedralGroup p`.

## Source correspondence

* `main.tex` (Section 1):
  - Proposition `\label{group_of_order_2p}` (lines 121-123):
    `mulEquiv_zmod_or_dihedralGroup_of_card_eq_two_mul_prime`,
    `isMulCommutative_or_nonempty_mulEquiv_dihedralGroup_of_card_eq_two_mul_prime`.
-/

public section

namespace Papers.arxiv_2605_22127

/-- Every finite group of order `2 * p` (where `p` is prime) is isomorphic either to the cyclic
group of order `2 * p` or to the dihedral group `DihedralGroup p`. -/
theorem mulEquiv_zmod_or_dihedralGroup_of_card_eq_two_mul_prime
    {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hG : Nat.card G = 2 * p) :
    Nonempty (G ≃* Multiplicative (ZMod (2 * p))) ∨ Nonempty (G ≃* DihedralGroup p) := by
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact mul_ne_zero two_ne_zero hp.ne_zero)
  rcases eq_or_ne p 2 with rfl | hp2
  · have hG4 : Nat.card G = 4 := by simpa using hG
    by_cases hcyc : IsCyclic G
    · exact Or.inl ⟨hG ▸ (zmodCyclicMulEquiv hcyc).symm⟩
    · have hexp : Monoid.exponent G = 2 :=
        (not_isCyclic_iff_exponent_eq_prime Nat.prime_two (by simpa using hG4)).mp hcyc
      have : IsKleinFour G := ⟨hG4, hexp⟩
      exact Or.inr (IsKleinFour.nonempty_mulEquiv (G₁ := G) (G₂ := DihedralGroup 2))
  · have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := default
    have hfac : (Nat.card G).factorization p = 1 := by
      rw [hG, Nat.factorization_mul (by norm_num) hp.ne_zero, Finsupp.coe_add, Pi.add_apply,
        Nat.prime_two.factorization, hp.factorization, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hp2 h.symm).elim), Finsupp.single_eq_same, zero_add]
    have hP_card : Nat.card P = p := by
      simpa [hfac] using P.card_eq_multiplicity
    have hP_idx : (P : Subgroup G).index = 2 := by
      have hmul := Subgroup.card_mul_index (P : Subgroup G)
      rw [hP_card, hG, mul_comm 2 p] at hmul
      exact Nat.mul_left_cancel hp.pos hmul
    have hP_norm : (P : Subgroup G).Normal := Subgroup.normal_of_index_eq_two hP_idx
    have hP_cyc : IsCyclic P := isCyclic_of_prime_card hP_card
    obtain ⟨r₀, hr₀⟩ := IsCyclic.exists_generator (α := P)
    let r : G := r₀.1
    have hr_mem : r ∈ (P : Subgroup G) := r₀.2
    have hP_eq : Subgroup.zpowers r = (P : Subgroup G) := by
      refine le_antisymm (Subgroup.zpowers_le.mpr hr_mem) fun x hx ↦ ?_
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hr₀ ⟨x, hx⟩)
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
    have hr_ord : orderOf r = p := by
      rw [← Nat.card_zpowers, hP_eq, hP_card]
    have hdvd2 : 2 ∣ Nat.card G := by
      rw [hG]
      exact dvd_mul_right 2 p
    obtain ⟨s, hs_ord⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 hdvd2
    have hs_sq : s * s = 1 := by
      simpa [pow_two, hs_ord] using pow_orderOf_eq_one s
    have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs_sq
    have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs_ord
    have hs_notMem : s ∉ (P : Subgroup G) := by
      intro hsP
      have hsP_ord : orderOf (⟨s, hsP⟩ : P) = 2 := by
        rw [← hs_ord]
        exact (orderOf_injective (P : Subgroup G).subtype
          (P : Subgroup G).subtype_injective ⟨s, hsP⟩).symm
      have h2dvd : 2 ∣ p := by
        have hd : orderOf (⟨s, hsP⟩ : P) ∣ Nat.card P := orderOf_dvd_natCard (⟨s, hsP⟩ : P)
        rwa [hsP_ord, hP_card] at hd
      rcases (Nat.dvd_prime hp).mp h2dvd with h21 | h2p
      · norm_num at h21
      · exact hp2 h2p.symm
    have hconj : s * r * s⁻¹ ∈ Subgroup.zpowers r := by
      rw [hP_eq]
      exact hP_norm.conj_mem r hr_mem s
    have hr_fin : IsOfFinOrder r := isOfFinOrder_of_finite r
    have hpow : s * r * s⁻¹ ∈ Submonoid.powers r :=
      (mem_powers_iff_mem_zpowers (x := r)).mpr hconj
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp hpow
    have hr_pow_sq : r ^ (k ^ 2) = r ^ 1 := by
      have h1 : s * (s * r * s⁻¹) * s⁻¹ = r := by
        rw [hs_inv]
        calc
          s * (s * r * s) * s = (s * s) * r * (s * s) := by group
          _ = r := by rw [hs_sq, one_mul, mul_one]
      have h2 : s * (r ^ k) * s⁻¹ = r ^ (k ^ 2) := by
        calc
          s * (r ^ k) * s⁻¹ = (s * r * s⁻¹) ^ k := by rw [conj_pow]
          _ = (r ^ k) ^ k := by rw [hk]
          _ = r ^ (k * k) := (pow_mul r k k).symm
          _ = r ^ (k ^ 2) := by rw [sq]
      rw [← h2, hk, h1, pow_one]
    have hk_mod : k ^ 2 ≡ 1 [MOD p] := by
      rw [← hr_ord]
      exact pow_eq_pow_iff_modEq.mp hr_pow_sq
    have hk_zmod : (k : ZMod p) ^ 2 = 1 := by
      simpa [Nat.cast_pow, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff (k ^ 2) 1 p).mpr hk_mod
    rcases sq_eq_one_iff.mp hk_zmod with hk1 | hkneg1
    · have hk_mod1 : k ≡ 1 [MOD p] :=
        (ZMod.natCast_eq_natCast_iff k 1 p).mp (by simpa using hk1)
      have hrk1 : r ^ k = r ^ 1 := pow_eq_pow_iff_modEq.mpr (hr_ord ▸ hk_mod1)
      have hrk : r ^ k = r := by simpa only [pow_one] using hrk1
      have hsr : s * r * s⁻¹ = r := hk.symm.trans hrk
      have hcomm : Commute r s := (mul_inv_eq_iff_eq_mul.mp (by simpa [mul_assoc] using hsr)).symm
      have hcop : (orderOf r).Coprime (orderOf s) := by
        rw [hr_ord, hs_ord]
        exact hp.coprime_iff_not_dvd.mpr fun hdvd ↦
          hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
      have hord_rs : orderOf (r * s) = Nat.card G := by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hr_ord, hs_ord, hG, mul_comm]
      have hcyc : IsCyclic G := isCyclic_of_orderOf_eq_card (r * s) hord_rs
      exact Or.inl ⟨hG ▸ (zmodCyclicMulEquiv hcyc).symm⟩
    · have hk_add : ((k + 1 : ℕ) : ZMod p) = 0 := by
        simp [hkneg1]
      have hdvd_k1 : p ∣ k + 1 := (ZMod.natCast_eq_zero_iff (k + 1) p).mp hk_add
      have hrk1 : r ^ (k + 1) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hr_ord ▸ hdvd_k1)
      have hrk : r ^ k = r⁻¹ :=
        eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using hrk1)
      have hsr : s * r * s⁻¹ = r⁻¹ := hk.symm.trans hrk
      let t : G := s * r
      have ht : t * t = 1 := by
        dsimp [t]
        calc
          s * r * (s * r) = (s * r * s) * r := by group
          _ = (s * r * s⁻¹) * r := by rw [hs_inv]
          _ = r⁻¹ * r := by rw [hsr]
          _ = 1 := inv_mul_cancel r
      have ht1 : t ≠ 1 := by
        intro ht_eq
        have hs_eq : s = r⁻¹ := eq_inv_of_mul_eq_one_left ht_eq
        exact hs_notMem (hs_eq ▸ inv_mem hr_mem)
      have hst : s * t = r := by
        dsimp [t]
        rw [← mul_assoc, hs_sq, one_mul]
      have hst_ord : orderOf (s * t) = p := by
        rw [hst, hr_ord]
      have hgen : Subgroup.closure ({s, t} : Set G) = ⊤ := by
        let K : Subgroup G := Subgroup.closure ({s, t} : Set G)
        have hsmem : s ∈ K := Subgroup.subset_closure (by simp)
        have htmem : t ∈ K := Subgroup.subset_closure (by simp)
        have hrmem : r ∈ K := hst ▸ mul_mem hsmem htmem
        have hPK : (P : Subgroup G) ≤ K := by
          rw [← hP_eq]
          exact Subgroup.zpowers_le.mpr hrmem
        have hlt : (P : Subgroup G) < K :=
          lt_of_le_of_ne hPK fun h ↦ hs_notMem (h ▸ hsmem)
        have hcoatom : IsCoatom (P : Subgroup G) :=
          Subgroup.isCoatom_of_index_prime (hP_idx ▸ Nat.prime_two)
        exact hcoatom.2 K hlt
      exact Or.inr ⟨(TauCeti.dihedralGroupMulEquiv hs_sq ht hs_ne1 ht1 hst_ord hgen).symm⟩

/-- Every finite group of order `2 * p` (where `p` is prime) is either abelian or isomorphic to
the dihedral group `DihedralGroup p`. -/
theorem isMulCommutative_or_nonempty_mulEquiv_dihedralGroup_of_card_eq_two_mul_prime
    {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hG : Nat.card G = 2 * p) :
    IsMulCommutative G ∨ Nonempty (G ≃* DihedralGroup p) := by
  rcases mulEquiv_zmod_or_dihedralGroup_of_card_eq_two_mul_prime hp hG with h | h
  · obtain ⟨e⟩ := h
    exact Or.inl ⟨⟨fun a b ↦ e.injective (by simp only [map_mul]; exact mul_comm (e a) (e b))⟩⟩
  · exact Or.inr h

end Papers.arxiv_2605_22127
