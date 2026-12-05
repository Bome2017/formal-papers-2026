module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "A set theoretic
   version of equations on groups", arXiv:2603.27026 (v1), https://arxiv.org/abs/2603.27026v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.ExtraspecialOrderCounts
public import Papers.arxiv_2603_27026.Defs

import PaperLib.GroupTheory.Order.FrobeniusCount
import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.CentralPower
import PaperLib.GroupTheory.PGroup.Extraspecial
import PaperLib.GroupTheory.PGroup.ExtraspecialClassification
import PaperLib.GroupTheory.PGroup.ExtraspecialStructure
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_27026.GeneralEquations

/-!
# Set-Theoretic Equations on Extraspecial $p$-Groups (Section 2, Lemma 2.7 and Theorem 2.8)

This module formalizes the classification preliminaries, element-order counts (Lemma 2.7), and
main classification of solution-set cardinalities $|N_{n, L}|$ and $\mathcal{D}$-membership
(Theorem 2.8) for finite extraspecial $p$-groups from Section 2 (lines 181--226) of
Mihai-Silviu Lazorec, *A set theoretic version of equations on groups*, `arXiv:2603.27026v1`.

All results are proved under standard Lean axioms.

## Main declarations

- **Extraspecial classification and element orders**: `extraspecial_natCard_eq_pow`,
  `extraspecial_classify_odd`, `extraspecial_classify_two`,
  `extraspecial_classify_two_centralProduct`, `extraspecial_orderOf_eq_prime_or_sq`.
- **Lemma 2.7 (element-order counts)**:
  `lemma2_7_i`, `lemma2_7_i_of_exponent_sq`, `lemma2_7_i_extraspecialMinus`,
  `lemma2_7_ii`, `lemma2_7_ii_of_exponent_prime`, `lemma2_7_ii_extraspecialPlus`,
  `lemma2_7_iii`, `lemma2_7_iii_extraspecialPlus`,
  `lemma2_7_iv`, `lemma2_7_iv_quaternion`, `lemma2_7_iv_centralProduct`.
- **Theorem 2.8 (a) (odd prime $p$)**:
  `theorem2_8_a_ii`, `theorem2_8_a_ii_heisenberg`,
  `theorem2_8_a_i`, `theorem2_8_a_i_mem_set`, `theorem2_8_a_i_modular`,
  `theorem2_8_a_isDivisiblePowerGroup`, `theorem2_8_a`.
- **Theorem 2.8 (b) ($p = 2$)**:
  `center_le_zpowers_of_orderOf_eq_four`,
  `theorem2_8_b_card`, `theorem2_8_b_not_isDivisiblePowerGroup`, `theorem2_8_b`.

## Source correspondence

- `A_set_theoretic_version_of_equations_on_groups-REVISED2.tex`:
  - Section 2 (lines 181--187): order, classification into central powers, and element-order
    dichotomy -> `extraspecial_natCard_eq_pow`, `extraspecial_classify_odd`,
    `extraspecial_classify_two`, `extraspecial_classify_two_centralProduct`,
    `extraspecial_orderOf_eq_prime_or_sq`.
  - Section 2 (lines 189--195): Lemma 2.7 (i)--(iv) -> `lemma2_7_i`, `lemma2_7_ii`,
    `lemma2_7_iii`, `lemma2_7_iv` (with canonical central-power and exponent variants).
  - Section 2 (lines 199--215): Theorem 2.8 (a) -> `theorem2_8_a_ii`, `theorem2_8_a_i`,
    `theorem2_8_a_isDivisiblePowerGroup`, `theorem2_8_a`.
  - Section 2 (lines 207, 217--226): Theorem 2.8 (b) -> `center_le_zpowers_of_orderOf_eq_four`,
    `theorem2_8_b_card`, `theorem2_8_b_not_isDivisiblePowerGroup`, `theorem2_8_b`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27026

/-! ### 1. Private Arithmetic and Structural Helpers -/

section Helpers

private lemma dvd_of_two_pow_sub_one_dvd {a b : ℕ} (h : 2 ^ a - 1 ∣ 2 ^ b - 1) : a ∣ b := by
  by_cases ha : a = 0
  · subst ha
    simp only [pow_zero, tsub_self, zero_dvd_iff] at h
    have hb0 : b = 0 := by
      by_contra hne
      have hle : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hne)
      omega
    subst hb0
    exact dvd_zero 0
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    let q := b / a
    let r := b % a
    have hr_lt : r < a := Nat.mod_lt b ha_pos
    have hbq : b = a * q + r := (Nat.div_add_mod b a).symm
    have hx : 1 ≤ 2 ^ (a * q) := Nat.one_le_pow _ 2 (by decide)
    have hy : 1 ≤ 2 ^ r := Nat.one_le_pow _ 2 (by decide)
    have hmul : (2 ^ (a * q) - 1) * 2 ^ r + 2 ^ r = 2 ^ (a * q) * 2 ^ r := by
      calc (2 ^ (a * q) - 1) * 2 ^ r + 2 ^ r
          = (2 ^ (a * q) - 1) * 2 ^ r + 1 * 2 ^ r := by rw [one_mul]
        _ = (2 ^ (a * q) - 1 + 1) * 2 ^ r := by rw [← add_mul]
        _ = 2 ^ (a * q) * 2 ^ r := by rw [Nat.sub_add_cancel hx]
    have hpow : 2 ^ b = 2 ^ (a * q) * 2 ^ r := by rw [hbq, pow_add]
    have hsplit : 2 ^ b - 1 = (2 ^ (a * q) - 1) * 2 ^ r + (2 ^ r - 1) := by omega
    have hd1 : 2 ^ a - 1 ∣ (2 ^ (a * q) - 1) * 2 ^ r :=
      dvd_mul_of_dvd_left (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right a q)) _
    have hdr : 2 ^ a - 1 ∣ 2 ^ r - 1 := by
      rw [hsplit] at h
      exact (Nat.dvd_add_right hd1).mp h
    have hlt : 2 ^ r - 1 < 2 ^ a - 1 := by
      have hpow_lt : 2 ^ r < 2 ^ a := Nat.pow_lt_pow_right (by decide) hr_lt
      omega
    have hrz : 2 ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdr hlt
    have hr0 : r = 0 := by
      by_contra hne
      have hle : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hne)
      omega
    exact Nat.dvd_of_mod_eq_zero hr0

private lemma exists_unique_center_nontrivial_two {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup 2 G) :
    ∃ z : G, z ∈ Subgroup.center G ∧ z ≠ 1 ∧ orderOf z = 2 ∧ z ^ 2 = 1 ∧
      ∀ w ∈ Subgroup.center G, w = 1 ∨ w = z := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hP, hΦ, hZ_eq, hZ_card⟩ := isExtraspecialPGroup_iff.mp hG
  have _ : Finite ↥(Subgroup.center G) := hG.finite_center
  have _ : Fintype ↥(Subgroup.center G) := Fintype.ofFinite _
  have _ : Nontrivial ↥(Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hZ_card]; decide)
  obtain ⟨z₀, hz₀⟩ := exists_ne (1 : Subgroup.center G)
  have hz1 : z₀.1 ≠ 1 := fun h ↦ hz₀ (Subtype.ext h)
  have hz_sq : z₀.1 ^ 2 = 1 := hP.pow_prime_eq_one_of_mem_center hΦ hZ_eq z₀.2
  have hz_ord : orderOf z₀.1 = 2 := by
    have hdvd : orderOf z₀.1 ∣ 2 := orderOf_dvd_of_pow_eq_one hz_sq
    have hne1 : orderOf z₀.1 ≠ 1 := fun h ↦ hz1 (orderOf_eq_one_iff.mp h)
    exact (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  have hpair : ({1, z₀} : Finset (Subgroup.center G)).card = 2 := Finset.card_pair hz₀.symm
  have huniv : ({1, z₀} : Finset (Subgroup.center G)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hpair, ← Nat.card_eq_fintype_card, hZ_card])
  refine ⟨z₀.1, z₀.2, hz1, hz_ord, hz_sq, fun w hw ↦ ?_⟩
  have hmem : (⟨w, hw⟩ : Subgroup.center G) ∈ ({1, z₀} : Finset (Subgroup.center G)) :=
    huniv ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · left; exact congrArg Subtype.val h1
  · right; exact congrArg Subtype.val (Finset.mem_singleton.mp h2)

private lemma powEqSet_two_eq_empty_of_not_mem_center {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup 2 G) {l : G} (hl : l ∉ Subgroup.center G) :
    Monoid.powEqSet 2 l = ∅ := by
  obtain ⟨hP, hΦ, hZ_eq, _⟩ := isExtraspecialPGroup_iff.mp hG
  ext x
  simp only [Monoid.mem_powEqSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro rfl
  exact hl (hP.pow_prime_mem_center hΦ hZ_eq x)

private lemma powEqSet_two_center_eq_orderSlice_four {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup 2 G) {z : G} (hz1 : z ≠ 1)
    (hz_all : ∀ w ∈ Subgroup.center G, w = 1 ∨ w = z) :
    Monoid.powEqSet 2 z = Monoid.orderSlice 4 G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hP, hΦ, hZ_eq, _⟩ := isExtraspecialPGroup_iff.mp hG
  ext x
  rw [Monoid.mem_powEqSet_iff, Monoid.mem_orderSlice_iff]
  constructor
  · intro hx2
    have hx1 : x ≠ 1 := by
      rintro rfl
      rw [one_pow] at hx2
      exact hz1 hx2.symm
    rcases hG.orderOf_eq_prime_or_sq hx1 with hord2 | hord4
    · exfalso
      have hsq : x ^ 2 = 1 := hord2 ▸ pow_orderOf_eq_one x
      exact hz1 (hx2.symm.trans hsq)
    · exact hord4
  · intro hx4
    have hx2_ne : x ^ 2 ≠ 1 := by
      intro hsq
      have hd : 4 ∣ 2 := hx4 ▸ orderOf_dvd_of_pow_eq_one hsq
      omega
    have hx2_mem : x ^ 2 ∈ Subgroup.center G := hP.pow_prime_mem_center hΦ hZ_eq x
    exact (hz_all (x ^ 2) hx2_mem).resolve_left hx2_ne

private lemma natCard_powEqSet_two_one {G : Type*} [Group G] [Finite G] :
    Nat.card (Monoid.powEqSet 2 (1 : G)) = 1 + Nat.card (Monoid.orderSlice 2 G) := by
  have hsol : Monoid.powEqSet 2 (1 : G) = Monoid.powSolSet 2 G := by
    ext x
    rw [Monoid.mem_powEqSet_iff, Monoid.mem_powSolSet_iff]
  rw [hsol, Monoid.natCard_powSolSet_eq_sum_divisors (M := G) (by decide)]
  have hdiv : (2 : ℕ).divisors = {1, 2} := Nat.Prime.divisors Nat.prime_two
  rw [hdiv, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Monoid.orderSlice_one, Nat.card_unique]

private lemma odd_hom_case_card {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    [Finite G] (hG : IsExtraspecialPGroup p G) {k : ℕ} (hcard : Nat.card G = p ^ (2 * k + 1))
    (hexp : Monoid.exponent G = p ^ 2) {n : ℕ} (hndvd : ¬ p ^ 2 ∣ n)
    (hncop : ¬ Nat.Coprime n (p ^ 2)) {L : Set G} (hL : L.Nonempty) :
    Nat.card (setPowSol n L) = 0 ∨
      (1 ≤ Nat.card L ∧ Nat.card L ≤ p ∧
        Nat.card (setPowSol n L) = (2 ^ (p ^ (2 * k)) - 1) ^ Nat.card L) := by
  have hp : p.Prime := Fact.out
  have hpdvd : p ∣ n := by
    by_contra hnp
    have hcop1 : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hnp).symm
    exact hncop (hcop1.pow_right 2)
  obtain ⟨m, rfl⟩ := hpdvd
  have hnm : ¬ p ∣ m := fun hm ↦ hndvd (by rw [sq]; exact mul_dvd_mul_left p hm)
  have hxpZ : ∀ x : G, x ^ p ∈ Subgroup.center G := fun x ↦ by
    rw [← hG.coe_powPrimeCenterHom_apply hp2 x]
    exact (hG.powPrimeCenterHom hp2 x).2
  let f : G →* G :=
    { toFun := fun x ↦ x ^ (p * m)
      map_one' := one_pow (p * m)
      map_mul' := fun x y ↦ by
        have hcomm : Commute (x ^ p) (y ^ p) :=
          (Subgroup.mem_center_iff.mp (hxpZ x) (y ^ p)).symm
        rw [pow_mul, hG.mul_pow_prime_of_odd hp2, hcomm.mul_pow, ← pow_mul, ← pow_mul] }
  have hf : ∀ x : G, f x = x ^ (p * m) := fun _ ↦ rfl
  have hrange_le : f.range ≤ Subgroup.center G := by
    rintro _ ⟨x, rfl⟩
    rw [hf, pow_mul]
    exact (Subgroup.center G).pow_mem (hxpZ x) m
  have hrange_ne : f.range ≠ ⊥ := by
    intro hbot
    have hall : ∀ x : G, x ^ p = 1 := fun x ↦ by
      have hxpm : x ^ (p * m) = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨x, rfl⟩)
      have h1 : (x ^ p) ^ m = 1 := by rwa [← pow_mul]
      have h2 : (x ^ p) ^ p = 1 := by
        rw [← pow_mul, ← sq]
        exact hG.pow_prime_sq_eq_one x
      have hdvd_m : orderOf (x ^ p) ∣ m := orderOf_dvd_of_pow_eq_one h1
      have hdvd_p : orderOf (x ^ p) ∣ p := orderOf_dvd_of_pow_eq_one h2
      have hcop_mp : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hnm).symm
      have hord1 : orderOf (x ^ p) = 1 :=
        Nat.dvd_one.mp (hcop_mp.gcd_eq_one ▸ Nat.dvd_gcd hdvd_m hdvd_p)
      exact orderOf_eq_one_iff.mp hord1
    have hdvd_exp : p ^ 2 ∣ p :=
      hexp ▸ Monoid.exponent_dvd_of_forall_pow_eq_one hall
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd_exp
    nlinarith [hp.two_le]
  have _ : Finite ↥(Subgroup.center G) := hG.finite_center
  have hdvd_card : Nat.card ↥f.range ∣ p := by
    rw [← (isExtraspecialPGroup_iff.mp hG).2.2.2]
    exact Subgroup.card_dvd_of_le hrange_le
  have hne1 : Nat.card ↥f.range ≠ 1 := fun h1 ↦ hrange_ne (Subgroup.eq_bot_of_card_eq _ h1)
  have hcard_range : Nat.card ↥f.range = p :=
    (hp.eq_one_or_self_of_dvd _ hdvd_card).resolve_left hne1
  have hidx : f.ker.index = p := by
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,
      hcard_range]
  have hker_card : Nat.card f.ker = p ^ (2 * k) := by
    have hmul := f.ker.card_mul_index
    rw [hidx, hcard, pow_succ] at hmul
    exact Nat.mul_right_cancel hp.pos hmul
  by_cases hsub : L ⊆ Set.range f
  · right
    have _ : Nonempty L := hL.to_subtype
    have hL_pos : 1 ≤ Nat.card L := Nat.card_pos
    have hL_le : Nat.card L ≤ p := by
      have hsubZ : L ⊆ (Subgroup.center G : Set G) := fun x hx ↦ hrange_le (hsub hx)
      have hle :=
        Nat.card_le_card_of_injective (Set.inclusion hsubZ) (Set.inclusion_injective hsubZ)
      have hZ_eq : Nat.card ↥(Subgroup.center G : Set G) = p :=
        (isExtraspecialPGroup_iff.mp hG).2.2.2
      exact hle.trans_eq hZ_eq
    have hsol := lemma2_1_iv_subset f hf hL hsub
    rw [hker_card] at hsol
    exact ⟨hL_pos, hL_le, hsol⟩
  · left
    exact (lemma2_1_iv_not_subset f hf hsub).2

end Helpers

/-! ### 2. Classification and Lemma 2.7 (Element-Order Counts) -/

section ClassificationAndLemma2_7

/-- Every finite extraspecial $p$-group ($p$ prime) has order $p^{2k+1}$ for some $k \ge 1$. -/
theorem extraspecial_natCard_eq_pow {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup p G) :
    ∃ k ≥ 1, Nat.card G = p ^ (2 * k + 1) := by
  obtain ⟨k, hk, _, _, hcard⟩ := hG.exists_rank_and_natCard
  exact ⟨k, hk, hcard⟩

/-- Classification of finite odd extraspecial $p$-groups: every extraspecial $p$-group of order
$p^{2k+1}$ ($p$ odd, $k \ge 1$) is isomorphic either to $M_{p^3}^{\circ k}$ or to
$He_p^{\circ k}$. -/
theorem extraspecial_classify_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] [Finite G] (hG : IsExtraspecialPGroup p G)
    {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card G = p ^ (2 * k + 1))
    (hZM : Nat.card ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) = p)
    (hZH : Nat.card ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) = p) :
    Nonempty (G ≃* Group.centralPow (ModularMaximalCyclicGroup p 0) p hZM k) ∨
      Nonempty (G ≃* Group.centralPow (TauCeti.HeisenbergGroup (ZMod p)) p hZH k) := by
  rcases hG.nonempty_mulEquiv_odd hp2 hk hcard with h | h
  · right
    obtain ⟨e⟩ := h
    obtain ⟨eH⟩ := Group.centralPow.heisenberg_mulEquiv_extraspecialPlus hp2 hZH hk
    exact ⟨e.trans eH.symm⟩
  · left
    obtain ⟨e⟩ := h
    obtain ⟨eM⟩ := Group.centralPow.modular_mulEquiv_extraspecialMinus hp2 hZM hk
    exact ⟨e.trans eM.symm⟩

/-- Classification of finite extraspecial $2$-groups: every extraspecial $2$-group of order
$2^{2k+1}$ ($k \ge 1$) is isomorphic either to $D_8^{\circ k}$ or to `ExtraspecialMinusTwo k`. -/
theorem extraspecial_classify_two {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup 2 G) {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card G = 2 ^ (2 * k + 1))
    (hD : Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2) :
    Nonempty (G ≃* Group.centralPow (DihedralGroup 4) 2 hD k) ∨
      Nonempty (G ≃* ExtraspecialMinusTwo k) := by
  rcases hG.nonempty_mulEquiv_two hk hcard with h | h
  · left
    obtain ⟨e⟩ := h
    obtain ⟨eD⟩ := Group.centralPow.dihedralFour_mulEquiv_extraspecialPlus hD hk
    exact ⟨e.trans eD.symm⟩
  · right
    exact h

/-- For $k = m + 1$ ($m \ge 1$), every extraspecial $2$-group of order $2^{2k+1}$ is isomorphic
either to $D_8^{\circ (m+1)}$ or to the central product $Q_8 \circ_\theta D_8^{\circ m}$. -/
theorem extraspecial_classify_two_centralProduct {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup 2 G) {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card G = 2 ^ (2 * (m + 1) + 1))
    (hD : Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2) :
    Nonempty (G ≃* Group.centralPow (DihedralGroup 4) 2 hD (m + 1)) ∨
      ∃ θ : ↥(Subgroup.center (QuaternionGroup 2)) ≃*
          ↥(Subgroup.center (Group.centralPow (DihedralGroup 4) 2 hD m)),
        Nonempty (G ≃* Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
          (le_refl (Subgroup.center (Group.centralPow (DihedralGroup 4) 2 hD m))) θ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases extraspecial_classify_two hG (by omega) hcard hD with h | h
  · exact Or.inl h
  · right
    obtain ⟨e⟩ := h
    have hQ : Nat.card ↥(Subgroup.center (QuaternionGroup 2)) = 2 :=
      (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_quaternionGroup_two).2.2.2
    have hDm : Nat.card ↥(Subgroup.center (Group.centralPow (DihedralGroup 4) 2 hD m)) = 2 :=
      Group.centralPow.natCard_center (DihedralGroup 4) 2 hD hm
    let θ := Group.centerMulEquivOfCardEqPrime hQ hDm
    obtain ⟨eQD⟩ :=
      Group.centralPow.quaternionTwo_centralProduct_dihedralFour_mulEquiv_extraspecialMinusTwo
        hD hm θ
    exact ⟨θ, ⟨e.trans eQD.symm⟩⟩

/-- Every nontrivial element of an extraspecial $p$-group ($p$ prime) has order $p$ or $p^2$. -/
theorem extraspecial_orderOf_eq_prime_or_sq {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {x : G} (hx : x ≠ 1) :
    orderOf x = p ∨ orderOf x = p ^ 2 :=
  hG.orderOf_eq_prime_or_sq hx

/-- **Lemma 2.7 (i)**: if $p$ is an odd prime and $G \cong M_{p^3}^{\circ k}$ ($k \ge 1$), then
$n_p(G) = p^{2k} - 1$ and $n_{p^2}(G) = (p - 1)p^{2k}$. -/
theorem lemma2_7_i {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    {k : ℕ} (hk : 1 ≤ k) (hZ : Nat.card ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) = p)
    (hiso : Nonempty (G ≃* Group.centralPow (ModularMaximalCyclicGroup p 0) p hZ k)) :
    Nat.card (Monoid.orderSlice p G) = p ^ (2 * k) - 1 ∧
      Nat.card (Monoid.orderSlice (p ^ 2) G) = (p - 1) * p ^ (2 * k) := by
  obtain ⟨e⟩ := hiso
  rw [e.natCard_orderSlice_eq p, e.natCard_orderSlice_eq (p ^ 2)]
  exact Group.centralPow.modular_natCard_orderSlice hp2 hZ hk

/-- **Lemma 2.7 (i), exponent form**: for an odd extraspecial $p$-group $G$ of order $p^{2k+1}$
and exponent $p^2$, $n_p(G) = p^{2k} - 1$ and $n_{p^2}(G) = (p - 1)p^{2k}$. -/
theorem lemma2_7_i_of_exponent_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {k : ℕ} (hcard : Nat.card G = p ^ (2 * k + 1))
    (hexp : Monoid.exponent G = p ^ 2) :
    Nat.card (Monoid.orderSlice p G) = p ^ (2 * k) - 1 ∧
      Nat.card (Monoid.orderSlice (p ^ 2) G) = (p - 1) * p ^ (2 * k) :=
  hG.natCard_orderSlice_of_exponent_sq hp2 hcard hexp

/-- **Lemma 2.7 (i), model form**: if $G \cong \mathrm{ExtraspecialMinus}(p, k - 1)$ ($p$ odd,
$k \ge 1$), then $n_p(G) = p^{2k} - 1$ and $n_{p^2}(G) = (p - 1)p^{2k}$. -/
theorem lemma2_7_i_extraspecialMinus {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    {k : ℕ} (hk : 1 ≤ k) (hiso : Nonempty (G ≃* Group.ExtraspecialMinus p (k - 1))) :
    Nat.card (Monoid.orderSlice p G) = p ^ (2 * k) - 1 ∧
      Nat.card (Monoid.orderSlice (p ^ 2) G) = (p - 1) * p ^ (2 * k) := by
  obtain ⟨e⟩ := hiso
  rw [e.natCard_orderSlice_eq p, e.natCard_orderSlice_eq (p ^ 2)]
  have h := Group.ExtraspecialMinus.natCard_orderSlice hp2 (k - 1)
  simpa only [show 2 * (k - 1) + 2 = 2 * k from by omega] using h

/-- **Lemma 2.7 (ii)**: if $p$ is an odd prime and $G \cong He_p^{\circ k}$ ($k \ge 1$), then
$n_p(G) = p^{2k+1} - 1$. -/
theorem lemma2_7_ii {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    {k : ℕ} (hk : 1 ≤ k) (hZ : Nat.card ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) = p)
    (hiso : Nonempty (G ≃* Group.centralPow (TauCeti.HeisenbergGroup (ZMod p)) p hZ k)) :
    Nat.card (Monoid.orderSlice p G) = p ^ (2 * k + 1) - 1 := by
  obtain ⟨e⟩ := hiso
  rw [e.natCard_orderSlice_eq p]
  exact (Group.centralPow.heisenberg_natCard_orderSlice hp2 hZ hk).1

/-- **Lemma 2.7 (ii), exponent form**: for an odd extraspecial $p$-group $G$ of order $p^{2k+1}$
and exponent $p$, $n_p(G) = p^{2k+1} - 1$. -/
theorem lemma2_7_ii_of_exponent_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {k : ℕ} (hcard : Nat.card G = p ^ (2 * k + 1))
    (hexp : Monoid.exponent G = p) :
    Nat.card (Monoid.orderSlice p G) = p ^ (2 * k + 1) - 1 :=
  (hG.natCard_orderSlice_of_exponent_prime hp2 hcard hexp).1

/-- **Lemma 2.7 (ii), model form**: if $G \cong \mathrm{ExtraspecialPlus}(p, k - 1)$ ($p$ odd,
$k \ge 1$), then $n_p(G) = p^{2k+1} - 1$. -/
theorem lemma2_7_ii_extraspecialPlus {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    {k : ℕ} (hk : 1 ≤ k) (hiso : Nonempty (G ≃* Group.ExtraspecialPlus p (k - 1))) :
    Nat.card (Monoid.orderSlice p G) = p ^ (2 * k + 1) - 1 := by
  obtain ⟨e⟩ := hiso
  rw [e.natCard_orderSlice_eq p]
  have h := (Group.ExtraspecialPlus.natCard_orderSlice hp2 (k - 1)).1
  simpa only [show 2 * (k - 1) + 3 = 2 * k + 1 from by omega] using h

/-- **Lemma 2.7 (iii)**: if $G \cong D_8^{\circ k}$ ($k \ge 1$), then $n_2(G) = 4^k + 2^k - 1$
and $n_4(G) = 4^k - 2^k$. -/
theorem lemma2_7_iii {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    (hD : Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2)
    (hiso : Nonempty (G ≃* Group.centralPow (DihedralGroup 4) 2 hD k)) :
    Nat.card (Monoid.orderSlice 2 G) = 4 ^ k + 2 ^ k - 1 ∧
      Nat.card (Monoid.orderSlice 4 G) = 4 ^ k - 2 ^ k := by
  obtain ⟨e⟩ := hiso
  rw [e.natCard_orderSlice_eq 2, e.natCard_orderSlice_eq 4]
  exact Group.centralPow.dihedralFour_natCard_orderSlice hD hk

/-- **Lemma 2.7 (iii), model form**: if $G \cong \mathrm{ExtraspecialPlus}(2, k)$, then
$n_2(G) = 4^k + 2^k - 1$ and $n_4(G) = 4^k - 2^k$. -/
theorem lemma2_7_iii_extraspecialPlus {G : Type*} [Group G] (k : ℕ)
    (hiso : Nonempty (G ≃* ExtraspecialPlus 2 k)) :
    Nat.card (Monoid.orderSlice 2 G) = 4 ^ k + 2 ^ k - 1 ∧
      Nat.card (Monoid.orderSlice 4 G) = 4 ^ k - 2 ^ k := by
  obtain ⟨e⟩ := hiso
  rw [e.natCard_orderSlice_eq 2, e.natCard_orderSlice_eq 4]
  exact ExtraspecialPlus.natCard_orderSlice_two k

/-- **Lemma 2.7 (iv)**: if $G \cong \mathrm{ExtraspecialMinusTwo}(k)$ ($k \ge 1$, modeling
$Q_8 \circ D_8^{\circ (k-1)}$), then $n_2(G) = 4^k - 2^k - 1$ and $n_4(G) = 4^k + 2^k$. -/
theorem lemma2_7_iv {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    (hiso : Nonempty (G ≃* ExtraspecialMinusTwo k)) :
    Nat.card (Monoid.orderSlice 2 G) = 4 ^ k - 2 ^ k - 1 ∧
      Nat.card (Monoid.orderSlice 4 G) = 4 ^ k + 2 ^ k := by
  obtain ⟨e⟩ := hiso
  rw [e.natCard_orderSlice_eq 2, e.natCard_orderSlice_eq 4]
  exact ExtraspecialMinusTwo.natCard_orderSlice_two hk

/-- **Lemma 2.7 (iv), $k = 1$ ($Q_8$)**: if $G \cong Q_8$, then $n_2(G) = 4^1 - 2^1 - 1 = 1$ and
$n_4(G) = 4^1 + 2^1 = 6$. -/
theorem lemma2_7_iv_quaternion {G : Type*} [Group G]
    (hiso : Nonempty (G ≃* QuaternionGroup 2)) :
    Nat.card (Monoid.orderSlice 2 G) = 4 ^ 1 - 2 ^ 1 - 1 ∧
      Nat.card (Monoid.orderSlice 4 G) = 4 ^ 1 + 2 ^ 1 := by
  obtain ⟨e⟩ := hiso
  rw [e.natCard_orderSlice_eq 2, e.natCard_orderSlice_eq 4]
  exact QuaternionGroup.natCard_orderSlice_two

/-- **Lemma 2.7 (iv), central-product form ($k = m + 1$, $m \ge 1$)**: if
$G \cong Q_8 \circ_\theta D_8^{\circ m}$, then $n_2(G) = 4^{m+1} - 2^{m+1} - 1$ and
$n_4(G) = 4^{m+1} + 2^{m+1}$. -/
theorem lemma2_7_iv_centralProduct {G : Type*} [Group G]
    (hD : Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2) {m : ℕ} (hm : 1 ≤ m)
    (θ : ↥(Subgroup.center (QuaternionGroup 2)) ≃*
      ↥(Subgroup.center (Group.centralPow (DihedralGroup 4) 2 hD m)))
    (hiso : Nonempty (G ≃* Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
      (le_refl (Subgroup.center (Group.centralPow (DihedralGroup 4) 2 hD m))) θ)) :
    Nat.card (Monoid.orderSlice 2 G) = 4 ^ (m + 1) - 2 ^ (m + 1) - 1 ∧
      Nat.card (Monoid.orderSlice 4 G) = 4 ^ (m + 1) + 2 ^ (m + 1) := by
  obtain ⟨e⟩ := hiso
  rw [e.natCard_orderSlice_eq 2, e.natCard_orderSlice_eq 4]
  exact Group.centralPow.quaternionTwo_centralProduct_dihedralFour_natCard_orderSlice hD hm θ

end ClassificationAndLemma2_7

/-! ### 3. Theorem 2.8 (a): Odd Extraspecial $p$-Groups -/

section Theorem2_8_Odd

/-- **Theorem 2.8 (a) (ii)**: for an odd extraspecial $p$-group $G$ of order $p^{2k+1}$ and
exponent $p$ (i.e., $G \cong He_p^{\circ k}$), positive integer $n$, and $L \in \mathcal{P}^*(G)$,
$|N_{n, L}| \in \{0, 1, 2^{p^{2k+1}} - 1\}$. -/
theorem theorem2_8_a_ii {p : ℕ} [Fact p.Prime] (_hp2 : p ≠ 2) {G : Type*} [Group G] [Finite G]
    (_hG : IsExtraspecialPGroup p G) {k : ℕ} (_hk : 1 ≤ k) (hcard : Nat.card G = p ^ (2 * k + 1))
    (hexp : Monoid.exponent G = p) {n : ℕ} (_hn : 0 < n) {L : Set G} (hL : L.Nonempty) :
    Nat.card (setPowSol n L) ∈ ({0, 1, 2 ^ (p ^ (2 * k + 1)) - 1} : Set ℕ) := by
  have hp : p.Prime := Fact.out
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hdvd : p ∣ n
  · have hexp_dvd : Monoid.exponent G ∣ n := hexp ▸ hdvd
    by_cases hL1 : L = {1}
    · right; right
      rw [(lemma2_1_i hL hexp_dvd).2 hL1, hcard]
    · left
      exact (lemma2_1_i hL hexp_dvd).1 hL1
  · right; left
    have hcop : Nat.Coprime n (Monoid.exponent G) := by
      rw [hexp]
      exact (hp.coprime_iff_not_dvd.mpr hdvd).symm
    exact lemma2_1_ii hL hcop

/-- **Theorem 2.8 (a) (ii), Heisenberg central-power form**: if
$G \cong He_p^{\circ k}$ ($p$ odd, $k \ge 1$), $n > 0$, and $L \in \mathcal{P}^*(G)$, then
$|N_{n, L}| \in \{0, 1, 2^{p^{2k+1}} - 1\}$. -/
theorem theorem2_8_a_ii_heisenberg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    (hZ : Nat.card ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) = p)
    (hiso : Nonempty (G ≃* Group.centralPow (TauCeti.HeisenbergGroup (ZMod p)) p hZ k))
    {n : ℕ} (hn : 0 < n) {L : Set G} (hL : L.Nonempty) :
    Nat.card (setPowSol n L) ∈ ({0, 1, 2 ^ (p ^ (2 * k + 1)) - 1} : Set ℕ) := by
  obtain ⟨eG⟩ := hiso
  obtain ⟨eH⟩ := Group.centralPow.heisenberg_mulEquiv_extraspecialPlus hp2 hZ hk
  let e := eG.trans eH
  have _ : Finite G := Finite.of_equiv _ e.symm.toEquiv
  have hG : IsExtraspecialPGroup p G :=
    (Group.ExtraspecialPlus.isExtraspecialPGroup (p := p) (k - 1)).of_mulEquiv e.symm
  have hcard : Nat.card G = p ^ (2 * k + 1) := by
    rw [Nat.card_congr e.toEquiv, Group.ExtraspecialPlus.natCard]
    congr 1; omega
  have hexp : Monoid.exponent G = p := by
    rw [Monoid.exponent_eq_of_mulEquiv e, Group.ExtraspecialPlus.exponent hp2]
  exact theorem2_8_a_ii hp2 hG hk hcard hexp hn hL

/-- **Theorem 2.8 (a) (i)**: for an odd extraspecial $p$-group $G$ of order $p^{2k+1}$ and
exponent $p^2$ (i.e., $G \cong M_{p^3}^{\circ k}$), positive integer $n$, and
$L \in \mathcal{P}^*(G)$, either $|N_{n, L}| \in \{0, 1, 2^{p^{2k+1}} - 1\}$ or
$|N_{n, L}| = (2^{p^{2k}} - 1)^m$ for some $1 \le m \le p$. -/
theorem theorem2_8_a_i {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup p G) {k : ℕ} (_hk : 1 ≤ k) (hcard : Nat.card G = p ^ (2 * k + 1))
    (hexp : Monoid.exponent G = p ^ 2) {n : ℕ} (_hn : 0 < n) {L : Set G} (hL : L.Nonempty) :
    Nat.card (setPowSol n L) = 0 ∨
      Nat.card (setPowSol n L) = 1 ∨
      Nat.card (setPowSol n L) = 2 ^ (p ^ (2 * k + 1)) - 1 ∨
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ p ∧
        Nat.card (setPowSol n L) = (2 ^ (p ^ (2 * k)) - 1) ^ m) := by
  by_cases hdvd : p ^ 2 ∣ n
  · have hexp_dvd : Monoid.exponent G ∣ n := hexp ▸ hdvd
    by_cases hL1 : L = {1}
    · right; right; left
      rw [(lemma2_1_i hL hexp_dvd).2 hL1, hcard]
    · left
      exact (lemma2_1_i hL hexp_dvd).1 hL1
  · by_cases hcop : Nat.Coprime n (p ^ 2)
    · right; left
      exact lemma2_1_ii hL (hexp ▸ hcop)
    · rcases odd_hom_case_card hp2 hG hcard hexp hdvd hcop hL with h0 | ⟨h1, h2, hval⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inr (Or.inr ⟨Nat.card L, h1, h2, hval⟩))

/-- **Theorem 2.8 (a) (i), set-membership form**: $|N_{n, L}|$ lies in
$\{0, 1, 2^{p^{2k+1}} - 1\} \cup \{(2^{p^{2k}} - 1)^m \mid 1 \le m \le p\}$. -/
theorem theorem2_8_a_i_mem_set {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    [Finite G] (hG : IsExtraspecialPGroup p G) {k : ℕ} (hk : 1 ≤ k)
    (hcard : Nat.card G = p ^ (2 * k + 1)) (hexp : Monoid.exponent G = p ^ 2)
    {n : ℕ} (hn : 0 < n) {L : Set G} (hL : L.Nonempty) :
    Nat.card (setPowSol n L) ∈
      (({0, 1, 2 ^ (p ^ (2 * k + 1)) - 1} : Set ℕ) ∪
        (fun m : ℕ ↦ (2 ^ (p ^ (2 * k)) - 1) ^ m) '' Set.Icc 1 p) := by
  rcases theorem2_8_a_i hp2 hG hk hcard hexp hn hL with h0 | h1 | htop | ⟨m, hm1, hmp, hval⟩
  · left; simp [h0]
  · left; simp [h1]
  · left; simp [htop]
  · right; exact ⟨m, ⟨hm1, hmp⟩, hval.symm⟩

/-- **Theorem 2.8 (a) (i), modular central-power form**: if
$G \cong M_{p^3}^{\circ k}$ ($p$ odd, $k \ge 1$), $n > 0$, and $L \in \mathcal{P}^*(G)$, then
$|N_{n, L}| \in \{0, 1, 2^{p^{2k+1}} - 1\} \cup \{(2^{p^{2k}} - 1)^m \mid 1 \le m \le p\}$. -/
theorem theorem2_8_a_i_modular {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    (hZ : Nat.card ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) = p)
    (hiso : Nonempty (G ≃* Group.centralPow (ModularMaximalCyclicGroup p 0) p hZ k))
    {n : ℕ} (hn : 0 < n) {L : Set G} (hL : L.Nonempty) :
    Nat.card (setPowSol n L) = 0 ∨
      Nat.card (setPowSol n L) = 1 ∨
      Nat.card (setPowSol n L) = 2 ^ (p ^ (2 * k + 1)) - 1 ∨
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ p ∧
        Nat.card (setPowSol n L) = (2 ^ (p ^ (2 * k)) - 1) ^ m) := by
  obtain ⟨eG⟩ := hiso
  obtain ⟨eM⟩ := Group.centralPow.modular_mulEquiv_extraspecialMinus hp2 hZ hk
  let e := eG.trans eM
  have _ : Finite G := Finite.of_equiv _ e.symm.toEquiv
  have hG : IsExtraspecialPGroup p G :=
    (Group.ExtraspecialMinus.isExtraspecialPGroup (p := p) (k - 1)).of_mulEquiv e.symm
  have hcard : Nat.card G = p ^ (2 * k + 1) := by
    rw [Nat.card_congr e.toEquiv, Group.ExtraspecialMinus.natCard]
    congr 1; omega
  have hexp : Monoid.exponent G = p ^ 2 := by
    rw [Monoid.exponent_eq_of_mulEquiv e, Group.ExtraspecialMinus.exponent hp2]
  exact theorem2_8_a_i hp2 hG hk hcard hexp hn hL

/-- **Theorem 2.8 (a), class $\mathcal{D}$ membership**: every finite extraspecial $p$-group for
an odd prime $p$ belongs to $\mathcal{D}$. -/
theorem theorem2_8_a_isDivisiblePowerGroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] [Finite G] (hG : IsExtraspecialPGroup p G) :
    IsDivisiblePowerGroup G := by
  rw [isDivisiblePowerGroup_iff]
  intro n L hn hL hne
  obtain ⟨k, hk, hcard⟩ := extraspecial_natCard_eq_pow hG
  have hL_ne0 : Nat.card L ≠ 0 := by
    have _ : Nonempty L := hL.to_subtype
    exact Nat.card_pos.ne'
  have hsol_ne0 : Nat.card (setPowSol n L) ≠ 0 := by
    have _ : Nonempty (setPowSol n L) := hne.to_subtype
    exact Nat.card_pos.ne'
  rw [natCard_nonemptySubsets, hcard]
  rcases hG.exponent_eq_prime_or_sq_of_odd hp2 with ⟨hexp, _⟩ | ⟨hexp, _⟩
  · have hmem := theorem2_8_a_ii hp2 hG hk hcard hexp hn hL
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | h1 | htop
    · exact absurd h0 hsol_ne0
    · rw [h1]; exact one_dvd _
    · rw [htop]; exact dvd_pow_self _ hL_ne0
  · by_cases hdvd : p ^ 2 ∣ n
    · have hexp_dvd : Monoid.exponent G ∣ n := hexp ▸ hdvd
      by_cases hL1 : L = {1}
      · rw [(lemma2_1_i hL hexp_dvd).2 hL1, hcard]
        exact dvd_pow_self _ hL_ne0
      · exact absurd ((lemma2_1_i hL hexp_dvd).1 hL1) hsol_ne0
    · by_cases hcop : Nat.Coprime n (p ^ 2)
      · rw [lemma2_1_ii hL (hexp ▸ hcop)]
        exact one_dvd _
      · rcases odd_hom_case_card hp2 hG hcard hexp hdvd hcop hL with h0 | ⟨_, _, hval⟩
        · exact absurd h0 hsol_ne0
        · rw [hval]
          have hdvd_pow : p ^ (2 * k) ∣ p ^ (2 * k + 1) := by
            rw [pow_succ]
            exact dvd_mul_right _ _
          exact pow_dvd_pow_of_dvd (Nat.pow_sub_one_dvd_pow_sub_one 2 hdvd_pow) (Nat.card L)

/-- **Theorem 2.8 (a), combined statement**: for any finite odd extraspecial $p$-group $G$ of
order $p^{2k+1}$, positive integer $n$, and $L \in \mathcal{P}^*(G)$, either $G$ has exponent
$p^2$ with $|N_{n, L}|$ satisfying the $M_{p^3}^{\circ k}$ spectrum or exponent $p$ with
$|N_{n, L}|$ satisfying the $He_p^{\circ k}$ spectrum, and in both cases $G \in \mathcal{D}$. -/
theorem theorem2_8_a {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup p G) {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card G = p ^ (2 * k + 1))
    {n : ℕ} (hn : 0 < n) {L : Set G} (hL : L.Nonempty) :
    ((Monoid.exponent G = p ^ 2 ∧
        (Nat.card (setPowSol n L) = 0 ∨ Nat.card (setPowSol n L) = 1 ∨
          Nat.card (setPowSol n L) = 2 ^ (p ^ (2 * k + 1)) - 1 ∨
          ∃ m : ℕ, 1 ≤ m ∧ m ≤ p ∧
            Nat.card (setPowSol n L) = (2 ^ (p ^ (2 * k)) - 1) ^ m)) ∨
      (Monoid.exponent G = p ∧
        Nat.card (setPowSol n L) ∈ ({0, 1, 2 ^ (p ^ (2 * k + 1)) - 1} : Set ℕ))) ∧
      IsDivisiblePowerGroup G := by
  refine ⟨?_, theorem2_8_a_isDivisiblePowerGroup hp2 hG⟩
  rcases hG.exponent_eq_prime_or_sq_of_odd hp2 with ⟨hexp, _⟩ | ⟨hexp, _⟩
  · exact Or.inr ⟨hexp, theorem2_8_a_ii hp2 hG hk hcard hexp hn hL⟩
  · exact Or.inl ⟨hexp, theorem2_8_a_i hp2 hG hk hcard hexp hn hL⟩

end Theorem2_8_Odd

/-! ### 4. Theorem 2.8 (b): Extraspecial $2$-Groups -/

section Theorem2_8_Two

/-- In an extraspecial $2$-group $G$, the center $Z(G)$ is contained in every cyclic subgroup
$\langle x \rangle \cong C_4$ generated by an element of order $4$. -/
theorem center_le_zpowers_of_orderOf_eq_four {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup 2 G) {x : G} (hx : orderOf x = 4) :
    Subgroup.center G ≤ Subgroup.zpowers x := by
  obtain ⟨z, _, _, _, _, hz_all⟩ := exists_unique_center_nontrivial_two hG
  obtain ⟨hP, hΦ, hZ_eq, _⟩ := isExtraspecialPGroup_iff.mp hG
  have hx2_ne : x ^ 2 ≠ 1 := by
    intro hsq
    have hd : 4 ∣ 2 := hx ▸ orderOf_dvd_of_pow_eq_one hsq
    omega
  have hx2_mem : x ^ 2 ∈ Subgroup.center G := hP.pow_prime_mem_center hΦ hZ_eq x
  have hx2_eq : x ^ 2 = z := (hz_all (x ^ 2) hx2_mem).resolve_left hx2_ne
  intro w hw
  rcases hz_all w hw with rfl | rfl
  · exact (Subgroup.zpowers x).one_mem
  · rw [← hx2_eq]
    exact (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) 2

/-- **Theorem 2.8 (b), cardinality classification**: for a finite extraspecial $2$-group $G$ of
order $2^{2k+1}$ ($k \ge 1$), positive integer $n$, and $L \in \mathcal{P}^*(G)$,
$|N_{n, L}| \in \{0, 1, 2^{4^k - 2^k} - 1, 2^{4^k + 2^k} - 1,
(2^{4^k - 2^k} - 1)(2^{4^k + 2^k} - 1), 2^{2^{2k+1}} - 1\}$. -/
theorem theorem2_8_b_card {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup 2 G) {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card G = 2 ^ (2 * k + 1))
    {n : ℕ} (_hn : 0 < n) {L : Set G} (hL : L.Nonempty) :
    Nat.card (setPowSol n L) ∈
      ({0, 1, 2 ^ (4 ^ k - 2 ^ k) - 1, 2 ^ (4 ^ k + 2 ^ k) - 1,
        (2 ^ (4 ^ k - 2 ^ k) - 1) * (2 ^ (4 ^ k + 2 ^ k) - 1),
        2 ^ (2 ^ (2 * k + 1)) - 1} : Set ℕ) := by
  have hexp : Monoid.exponent G = 4 := hG.exponent_two
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hdvd4 : 4 ∣ n
  · have hexp_dvd : Monoid.exponent G ∣ n := hexp ▸ hdvd4
    by_cases hL1 : L = {1}
    · right; right; right; right; right
      rw [(lemma2_1_i hL hexp_dvd).2 hL1, hcard]
    · left
      exact (lemma2_1_i hL hexp_dvd).1 hL1
  · by_cases hcop4 : Nat.Coprime n 4
    · right; left
      exact lemma2_1_ii hL (hexp ▸ hcop4)
    · have h2dvd : 2 ∣ n := by
        by_contra hn2
        have hcop2 : Nat.Coprime n 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hn2).symm
        exact hcop4 (hcop2.pow_right 2)
      have hn_mod4 : n % 4 = 2 := by omega
      have hx4 : ∀ x : G, x ^ 4 = 1 := fun x ↦ by
        rw [← hexp]
        exact Monoid.pow_exponent_eq_one x
      have hpow_eq : ∀ x : G, x ^ n = x ^ 2 := fun x ↦ by
        have hdiv : n = 4 * (n / 4) + 2 := by omega
        conv_lhs => rw [hdiv, pow_add, pow_mul, hx4 x, one_pow, one_mul]
      have hsol_eq : setPowSol n L = setPowSol 2 L := by
        ext S
        have hmap : nonemptyPowerMap n S = nonemptyPowerMap 2 S := by
          ext y
          simp only [mem_nonemptyPowerMap_iff, hpow_eq]
        simp only [mem_setPowSol_iff, hmap]
      rw [hsol_eq]
      by_cases hsubZ : L ⊆ (Subgroup.center G : Set G)
      · obtain ⟨z, _, hz1, _, _, hz_all⟩ := exists_unique_center_nontrivial_two hG
        have hpow_z : Monoid.powEqSet 2 z = Monoid.orderSlice 4 G :=
          powEqSet_two_center_eq_orderSlice_four hG hz1 hz_all
        have hpow_one :
            Nat.card (Monoid.powEqSet 2 (1 : G)) = 1 + Nat.card (Monoid.orderSlice 2 G) :=
          natCard_powEqSet_two_one
        have h4k_pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
        have hsub_pos : 1 ≤ 4 ^ k - 2 ^ k :=
          Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide) (by omega))
        have hcard_cases :
            (Nat.card (Monoid.powEqSet 2 (1 : G)) = 4 ^ k + 2 ^ k ∧
                Nat.card (Monoid.powEqSet 2 z) = 4 ^ k - 2 ^ k) ∨
              (Nat.card (Monoid.powEqSet 2 (1 : G)) = 4 ^ k - 2 ^ k ∧
                Nat.card (Monoid.powEqSet 2 z) = 4 ^ k + 2 ^ k) := by
          rcases hG.natCard_orderSlice_two hk hcard with ⟨h2, h4⟩ | ⟨h2, h4⟩
          · left
            rw [hpow_one, h2, hpow_z, h4, add_comm,
              Nat.sub_add_cancel (Nat.le_add_right_of_le h4k_pos)]
            exact ⟨rfl, rfl⟩
          · right
            rw [hpow_one, h2, hpow_z, h4, add_comm, Nat.sub_add_cancel hsub_pos]
            exact ⟨rfl, rfl⟩
        by_cases h1 : (1 : G) ∈ L <;> by_cases hz : z ∈ L
        · have hL_pair : L = ({1, z} : Set G) := by
            ext x
            exact ⟨fun hx ↦ hz_all x (hsubZ hx), by rintro (rfl | rfl) <;> assumption⟩
          classical
          let _ := Fintype.ofFinite L
          have hprod := natCard_setPowSol_eq_prod (n := 2) hL
          have hfin : L.toFinset = {1, z} := by
            ext x
            simp [hL_pair]
          rw [hfin, Finset.prod_pair hz1.symm] at hprod
          rw [hprod]
          rcases hcard_cases with ⟨hc1, hcz⟩ | ⟨hc1, hcz⟩
          · right; right; right; right; left
            rw [hc1, hcz, mul_comm]
          · right; right; right; right; left
            rw [hc1, hcz]
        · have hL_one : L = ({1} : Set G) := by
            ext x
            refine ⟨fun hx ↦ ?_, by rintro rfl; exact h1⟩
            rcases hz_all x (hsubZ hx) with rfl | rfl
            · rfl
            · exact absurd hx hz
          rw [hL_one, natCard_setPowSol_singleton]
          rcases hcard_cases with ⟨hc1, _⟩ | ⟨hc1, _⟩
          · right; right; right; left; rw [hc1]
          · right; right; left; rw [hc1]
        · have hL_z : L = ({z} : Set G) := by
            ext x
            refine ⟨fun hx ↦ ?_, by rintro rfl; exact hz⟩
            rcases hz_all x (hsubZ hx) with rfl | rfl
            · exact absurd hx h1
            · rfl
          rw [hL_z, natCard_setPowSol_singleton]
          rcases hcard_cases with ⟨_, hcz⟩ | ⟨_, hcz⟩
          · right; right; left; rw [hcz]
          · right; right; right; left; rw [hcz]
        · exfalso
          obtain ⟨l, hl⟩ := hL
          rcases hz_all l (hsubZ hl) with rfl | rfl
          · exact h1 hl
          · exact hz hl
      · left
        have hex : ∃ l ∈ L, Monoid.powEqSet 2 l = ∅ := by
          obtain ⟨l, hlL, hlZ⟩ := Set.not_subset.mp hsubZ
          exact ⟨l, hlL, powEqSet_two_eq_empty_of_not_mem_center hG hlZ⟩
        exact natCard_setPowSol_eq_zero_of_exists_empty hex

/-- **Theorem 2.8 (b), non-membership in $\mathcal{D}$**: no finite extraspecial $2$-group belongs
to $\mathcal{D}$. -/
theorem theorem2_8_b_not_isDivisiblePowerGroup {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup 2 G) : ¬ IsDivisiblePowerGroup G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk, hcard⟩ := extraspecial_natCard_eq_pow hG
  obtain ⟨z, hz_mem, hz1, _, _, hz_all⟩ := exists_unique_center_nontrivial_two hG
  have h4k_pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  have hex_witness :
      ∃ L : Set G, L.Nonempty ∧ Nat.card L = 1 ∧
        Nat.card (setPowSol 2 L) = 2 ^ (4 ^ k + 2 ^ k) - 1 := by
    rcases hG.nonempty_mulEquiv_two hk hcard with h | h
    · obtain ⟨e⟩ := h
      refine ⟨{1}, ⟨1, rfl⟩, by rw [Nat.card_coe_set_eq, Set.ncard_singleton], ?_⟩
      rw [natCard_setPowSol_singleton, natCard_powEqSet_two_one, e.natCard_orderSlice_eq 2,
        (ExtraspecialPlus.natCard_orderSlice_two k).1, add_comm,
        Nat.sub_add_cancel (Nat.le_add_right_of_le h4k_pos)]
    · obtain ⟨e⟩ := h
      let L : Set G := (Subgroup.center G : Set G) \ {1}
      have hL_eq : L = {z} := by
        ext x
        simp only [L, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
        exact ⟨fun ⟨hxZ, hx1⟩ ↦ (hz_all x hxZ).resolve_left hx1,
          by rintro rfl; exact ⟨hz_mem, hz1⟩⟩
      have hpow_z : Nat.card (Monoid.powEqSet 2 z) = 4 ^ k + 2 ^ k := by
        rw [powEqSet_two_center_eq_orderSlice_four hG hz1 hz_all, e.natCard_orderSlice_eq 4,
          (ExtraspecialMinusTwo.natCard_orderSlice_two hk).2]
      refine ⟨L, ⟨z, hL_eq ▸ rfl⟩, ?_, ?_⟩
      · rw [hL_eq, Nat.card_coe_set_eq, Set.ncard_singleton]
      · rw [hL_eq, natCard_setPowSol_singleton, hpow_z]
  obtain ⟨L, hL_ne, hL_card, hsol_card⟩ := hex_witness
  intro hD
  have hsol_pos : 0 < Nat.card (setPowSol 2 L) := by
    have hpow_le : 2 ≤ 2 ^ (4 ^ k + 2 ^ k) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (4 ^ k + 2 ^ k) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_add_right_of_le h4k_pos)
    omega
  have hne : (setPowSol 2 L).Nonempty :=
    Set.nonempty_coe_sort.mp (Nat.card_ne_zero.mp hsol_pos.ne').1
  have hdvd_pow := (isDivisiblePowerGroup_iff G).mp hD 2 L (by decide) hL_ne hne
  rw [hsol_card, hL_card, pow_one, natCard_nonemptySubsets, hcard] at hdvd_pow
  have hdvd_exp : 4 ^ k + 2 ^ k ∣ 2 ^ (2 * k + 1) := dvd_of_two_pow_sub_one_dvd hdvd_pow
  have h2k1 : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    calc 2 ^ (2 * k + 1) = 2 ^ (2 * k) * 2 := pow_succ 2 (2 * k)
      _ = (2 ^ 2) ^ k * 2 := by rw [pow_mul]
      _ = 2 * 4 ^ k := by ring
  rw [h2k1] at hdvd_exp
  have h2k_pos : 0 < 2 ^ k := by positivity
  have h2k_lt : 2 ^ k < 4 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  obtain ⟨q, hq⟩ := hdvd_exp
  rcases eq_or_ne q 0 with rfl | hq0
  · omega
  rcases eq_or_ne q 1 with rfl | hq1
  · omega
  have hq2 : 2 ≤ q := by omega
  nlinarith

/-- **Theorem 2.8 (b), combined statement**: for any finite extraspecial $2$-group $G$ of order
$2^{2k+1}$ ($k \ge 1$), positive integer $n$, and $L \in \mathcal{P}^*(G)$, $|N_{n, L}|$ lies in the
six-element spectrum and $G \notin \mathcal{D}$. -/
theorem theorem2_8_b {G : Type*} [Group G] [Finite G] (hG : IsExtraspecialPGroup 2 G)
    {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card G = 2 ^ (2 * k + 1)) {n : ℕ} (hn : 0 < n)
    {L : Set G} (hL : L.Nonempty) :
    Nat.card (setPowSol n L) ∈
        ({0, 1, 2 ^ (4 ^ k - 2 ^ k) - 1, 2 ^ (4 ^ k + 2 ^ k) - 1,
          (2 ^ (4 ^ k - 2 ^ k) - 1) * (2 ^ (4 ^ k + 2 ^ k) - 1),
          2 ^ (2 ^ (2 * k + 1)) - 1} : Set ℕ) ∧
      ¬ IsDivisiblePowerGroup G :=
  ⟨theorem2_8_b_card hG hk hcard hn hL, theorem2_8_b_not_isDivisiblePowerGroup hG⟩

end Theorem2_8_Two

end Papers.arxiv_2603_27026
