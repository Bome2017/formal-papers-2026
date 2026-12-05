module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter P. Pálfy, Alex D. Simonyi, "Finite
   groups with large sum of element orders compared to cyclic groups", arXiv:2610.27846,
   https://arxiv.org/abs/2610.27846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27846.Defs

import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.Tactic.Positivity
import Papers.arxiv_2610_27846.Preliminaries

/-!
# Structural and Order-Sum Evaluations for Row 1 and Row 5 (`arXiv:2610.27846`)

Computes `Nat.card`, `NoCyclicSylowInCenter`, and exact `Group.normalizedElementOrderSum` ($\psi'$)
for non-cyclic finite $p$-groups and the non-index-$2$-cyclic families of Table 1 in
Pálfy--Simonyi (`arXiv:2610.27846`): the two-parameter family $C_{3^{b-1}} \times (C_3 \rtimes
C_{2^a})$ (Row 1) and the Klein-four semidirect series $(C_2 \times C_2) \rtimes C_{3^b}$ (Row 5).

## Main declarations

* `Papers.arxiv_2610_27846.noCyclicSylowInCenter_of_isPGroup`: every non-cyclic finite
  $p$-group satisfies `NoCyclicSylowInCenter`.
* `Papers.arxiv_2610_27846.row1_noCyclicSylowInCenter`,
  `Papers.arxiv_2610_27846.row1_psiPrime_eq`: `NoCyclicSylowInCenter` and $\psi'$ for
  $C_{3^{b-1}} \times (C_3 \rtimes C_{2^a})$ ($a \ge 1$, $b \ge 1$).
* `Papers.arxiv_2610_27846.v4Semidirect_nat_card`,
  `Papers.arxiv_2610_27846.v4Semidirect_noCyclicSylowInCenter`,
  `Papers.arxiv_2610_27846.v4Semidirect_psiPrime_eq`: cardinality, `NoCyclicSylowInCenter`, and
  $\psi'$ for $(C_2 \times C_2) \rtimes C_{3^b}$ ($b \ge 1$).

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Lines 148, 491--520: `row1_noCyclicSylowInCenter`, `row1_psiPrime_eq`.
* Lines 157, 546--578: `v4Semidirect_noCyclicSylowInCenter`,
  `v4Semidirect_psiPrime_eq`.

## Formalization Notes

None in this module (the Table 1 Row 12 range bound erratum is documented in `Preliminaries.lean`,
`Tables.lean`, and `MainTheorem.lean`).
-/

public section

namespace Papers.arxiv_2610_27846

open Multiplicative (toAdd ofAdd)
open SemidirectProduct (rightHom)

/-! ### `NoCyclicSylowInCenter` and Subgroup Helpers -/

section NoCyclicSylowHelpers

/-- Every non-cyclic finite $p$-group satisfies `NoCyclicSylowInCenter`. -/
theorem noCyclicSylowInCenter_of_isPGroup {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] (hpg : IsPGroup p G) (hnc : ¬ IsCyclic G) :
    NoCyclicSylowInCenter G := by
  rw [noCyclicSylowInCenter_iff]
  intro q hq hdvd P hPcyc _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hpg
  have hqp : q = p := by
    have hd : q ∣ p := hq.dvd_of_dvd_pow (hk ▸ hdvd)
    exact ((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one
  subst hqp
  have hPcard : Nat.card (P : Subgroup G) = Nat.card G := by
    rw [P.card_eq_multiplicity, hk, hp.factorization_pow, Finsupp.single_eq_same]
  have htop : (P : Subgroup G) = ⊤ := Subgroup.eq_top_of_card_eq _ hPcard
  have : IsCyclic (⊤ : Subgroup G) := htop ▸ hPcyc
  exact hnc (isCyclic_of_surjective (Subgroup.topEquiv (G := G)).toMonoidHom
    (Subgroup.topEquiv (G := G)).surjective)

private lemma not_sylow_le_center_of_not_isCyclic {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (H : Subgroup G) (hH : IsPGroup p H) (hHnc : ¬ IsCyclic H)
    (P : Sylow p G) (hPcyc : IsCyclic P) : ¬ (P : Subgroup G) ≤ Subgroup.center G := by
  intro hPZ
  have : Fact p.Prime := ⟨hp⟩
  have hPN : (P : Subgroup G).Normal := Subgroup.normal_of_le_center hPZ
  have : Unique (Sylow p G) := Sylow.unique_of_normal P hPN
  obtain ⟨Q, hHQ⟩ := hH.exists_le_sylow
  rw [Subsingleton.elim Q P] at hHQ
  exact hHnc (Subgroup.isCyclic_of_le hHQ)

private lemma not_sylow_le_center_of_noncomm_elem {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (x y : G) {k : ℕ} (hord : orderOf x = p ^ k) (hxy : x * y ≠ y * x)
    (P : Sylow p G) : ¬ (P : Subgroup G) ≤ Subgroup.center G := by
  intro hPZ
  have : Fact p.Prime := ⟨hp⟩
  have hPN : (P : Subgroup G).Normal := Subgroup.normal_of_le_center hPZ
  have : Unique (Sylow p G) := Sylow.unique_of_normal P hPN
  have hz : IsPGroup p (Subgroup.zpowers x) :=
    IsPGroup.iff_card.mpr ⟨k, by rw [Nat.card_zpowers, hord]⟩
  obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
  rw [Subsingleton.elim Q P] at hQ
  have hxZ : x ∈ Subgroup.center G := hPZ (hQ (Subgroup.mem_zpowers x))
  exact hxy ((Subgroup.mem_center_iff.mp hxZ y).symm)

private lemma zmod_card_eq (n : ℕ) : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma lcm_mul_right_of_coprime {a b c : ℕ} (hac : a.Coprime c) (hbc : b.Coprime c) :
    Nat.lcm a (b * c) = Nat.lcm a b * c := by
  have hcop : (Nat.lcm a b).Coprime c :=
    (hac.mul_left hbc).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
  exact Nat.dvd_antisymm
    (Nat.lcm_dvd (dvd_mul_of_dvd_left (Nat.dvd_lcm_left a b) c)
      (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right a b) c))
    (hcop.mul_dvd_of_dvd_of_dvd
      (Nat.lcm_dvd (Nat.dvd_lcm_left a (b * c))
        ((Nat.dvd_mul_right b c).trans (Nat.dvd_lcm_right a (b * c))))
      ((Nat.dvd_mul_left c b).trans (Nat.dvd_lcm_right a (b * c))))

private lemma sum_mul_filter_zmod_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) [NeZero (p ^ k)] :
    ∑ z ∈ Finset.univ.filter (fun z : Multiplicative (ZMod (p ^ k)) ↦ p ∣ (toAdd z).val),
      orderOf z = Nat.cyclicElementOrderSum (p ^ (k - 1)) := by
  have hpk0 : NeZero (p ^ k) := inferInstance
  have hpk10 : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
  have hpk_eq : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  let S := Finset.univ.filter (fun z : Multiplicative (ZMod (p ^ k)) ↦ p ∣ (toAdd z).val)
  let f : Multiplicative (ZMod (p ^ (k - 1))) → Multiplicative (ZMod (p ^ k)) := fun j ↦
    ofAdd ((p * (toAdd j).val : ℕ) : ZMod (p ^ k))
  have hf_mem : ∀ j ∈ Finset.univ, f j ∈ S := fun j _ ↦ by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlt : p * (toAdd j).val < p ^ k := by
      rw [hpk_eq]
      exact Nat.mul_lt_mul_of_pos_left (toAdd j).val_lt hp.pos
    rw [toAdd_ofAdd, ZMod.val_natCast_of_lt hlt]
    exact dvd_mul_right p _
  have hf_inj : ∀ j₁ ∈ Finset.univ, ∀ j₂ ∈ Finset.univ, f j₁ = f j₂ → j₁ = j₂ :=
      fun j₁ _ j₂ _ h ↦ by
    have h1 : ((p * (toAdd j₁).val : ℕ) : ZMod (p ^ k)) = (p * (toAdd j₂).val : ℕ) :=
      Multiplicative.ofAdd.injective h
    have hv1 : p * (toAdd j₁).val < p ^ k := by
      rw [hpk_eq]; exact Nat.mul_lt_mul_of_pos_left (toAdd j₁).val_lt hp.pos
    have hv2 : p * (toAdd j₂).val < p ^ k := by
      rw [hpk_eq]; exact Nat.mul_lt_mul_of_pos_left (toAdd j₂).val_lt hp.pos
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt hv1, ZMod.val_natCast_of_lt hv2] at hval
    exact Multiplicative.toAdd.injective
      (ZMod.val_injective _ (Nat.mul_left_cancel hp.pos hval))
  have hf_surj : ∀ z ∈ S, ∃ j, ∃ (_ : j ∈ Finset.univ), f j = z := fun z hz ↦ by
    rcases (Finset.mem_filter.mp hz).2 with ⟨q, hq⟩
    have hqlt : q < p ^ (k - 1) := by
      have h1 : p * q < p * p ^ (k - 1) := hpk_eq ▸ hq ▸ (toAdd z).val_lt
      exact Nat.lt_of_mul_lt_mul_left h1
    refine ⟨ofAdd (q : ZMod (p ^ (k - 1))), Finset.mem_univ _, ?_⟩
    apply Multiplicative.toAdd.injective
    dsimp only [f]
    rw [toAdd_ofAdd, toAdd_ofAdd, ZMod.val_natCast_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]
  have hf_ord : ∀ j ∈ Finset.univ, orderOf j = orderOf (f j) := fun j _ ↦ by
    change addOrderOf (toAdd j) = addOrderOf ((p * (toAdd j).val : ℕ) : ZMod (p ^ k))
    have hleft : addOrderOf (toAdd j) = p ^ (k - 1) / Nat.gcd (p ^ (k - 1)) (toAdd j).val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (toAdd j)]
      exact ZMod.addOrderOf_coe (toAdd j).val hpk10.ne
    have hright : addOrderOf ((p * (toAdd j).val : ℕ) : ZMod (p ^ k)) =
        p ^ k / Nat.gcd (p ^ k) (p * (toAdd j).val) :=
      ZMod.addOrderOf_coe (p * (toAdd j).val) hpk0.ne
    rw [hleft, hright, hpk_eq, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hp.pos]
  rw [Nat.cyclicElementOrderSum_def, Monoid.elementOrderSum_eq_sum]
  exact (Finset.sum_bij (fun j _ ↦ f j) hf_mem hf_inj hf_surj hf_ord).symm

private lemma card_mul_filter_zmod_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) [NeZero (p ^ k)] :
    (Finset.univ.filter (fun z : Multiplicative (ZMod (p ^ k)) ↦ p ∣ (toAdd z).val)).card =
      p ^ (k - 1) := by
  have hpk10 : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
  have hpk_eq : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  let f : Multiplicative (ZMod (p ^ (k - 1))) → Multiplicative (ZMod (p ^ k)) := fun j ↦
    ofAdd ((p * (toAdd j).val : ℕ) : ZMod (p ^ k))
  have hcard : (Finset.univ : Finset (Multiplicative (ZMod (p ^ (k - 1))))).card = p ^ (k - 1) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, zmod_card_eq]
  rw [← hcard]
  refine (Finset.card_bij (fun j _ ↦ f j) (fun j _ ↦ by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlt : p * (toAdd j).val < p ^ k := by
      rw [hpk_eq]; exact Nat.mul_lt_mul_of_pos_left (toAdd j).val_lt hp.pos
    rw [toAdd_ofAdd, ZMod.val_natCast_of_lt hlt]
    exact dvd_mul_right p _) (fun j₁ _ j₂ _ h ↦ by
    have h1 : ((p * (toAdd j₁).val : ℕ) : ZMod (p ^ k)) = (p * (toAdd j₂).val : ℕ) :=
      Multiplicative.ofAdd.injective h
    have hv1 : p * (toAdd j₁).val < p ^ k := by
      rw [hpk_eq]; exact Nat.mul_lt_mul_of_pos_left (toAdd j₁).val_lt hp.pos
    have hv2 : p * (toAdd j₂).val < p ^ k := by
      rw [hpk_eq]; exact Nat.mul_lt_mul_of_pos_left (toAdd j₂).val_lt hp.pos
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt hv1, ZMod.val_natCast_of_lt hv2] at hval
    exact Multiplicative.toAdd.injective
      (ZMod.val_injective _ (Nat.mul_left_cancel hp.pos hval))) (fun z hz ↦ by
    rcases (Finset.mem_filter.mp hz).2 with ⟨q, hq⟩
    have hqlt : q < p ^ (k - 1) := by
      have h1 : p * q < p * p ^ (k - 1) := hpk_eq ▸ hq ▸ (toAdd z).val_lt
      exact Nat.lt_of_mul_lt_mul_left h1
    refine ⟨ofAdd (q : ZMod (p ^ (k - 1))), Finset.mem_univ _, ?_⟩
    apply Multiplicative.toAdd.injective
    dsimp only [f]
    rw [toAdd_ofAdd, toAdd_ofAdd, ZMod.val_natCast_of_lt hqlt, ← hq, ZMod.natCast_zmod_val])).symm

end NoCyclicSylowHelpers

/-! ### Table 1 Row 1 and Row 5 Families -/

section TwoParamAndKleinFour

/-- `NoCyclicSylowInCenter` for Table 1 Row 1: $C_{3^{b-1}} \times (C_3 \rtimes C_{2^a})$. -/
theorem row1_noCyclicSylowInCenter {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    NoCyclicSylowInCenter
      (Multiplicative (ZMod (3 ^ (b - 1))) ×
        SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)) := by
  let S := SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)
  let G := Multiplicative (ZMod (3 ^ (b - 1))) × S
  have : Finite S := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have : NeZero (3 ^ (b - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a two_ne_zero⟩
  let aS : S := SplitMetacyclicGroup.a 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)
  let sS : S := SplitMetacyclicGroup.s 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)
  have hconj_s : sS * aS * sS⁻¹ = aS⁻¹ := by
    have h := SplitMetacyclicGroup.conj_s_inl 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha) 1
    change sS * SemidirectProduct.inl (ofAdd (1 : ZMod 3)) * sS⁻¹ =
      SemidirectProduct.inl (ofAdd (-1 : ZMod 3)) at h
    rw [ofAdd_neg, SemidirectProduct.inl.map_inv] at h
    exact h
  have hne_sa : sS * aS ≠ aS * sS := by
    intro hcomm
    have h1 : sS * aS * sS⁻¹ = aS := by rw [hcomm, mul_inv_cancel_right]
    rw [hconj_s] at h1
    change (SemidirectProduct.inl (ofAdd (1 : ZMod 3)) : S)⁻¹ =
      SemidirectProduct.inl (ofAdd (1 : ZMod 3)) at h1
    rw [← SemidirectProduct.inl.map_inv, ← ofAdd_neg] at h1
    exact absurd (Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h1)) (by decide)
  have hord_aS : orderOf aS = 3 ^ 1 := by
    rw [pow_one, show aS = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3)) from rfl,
      orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    change addOrderOf (1 : ZMod 3) = 3
    rw [ZMod.addOrderOf_one]
  have hord_sS : orderOf sS = 2 ^ a := by
    rw [show sS = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (2 ^ a))) from rfl,
      orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    change addOrderOf (1 : ZMod (2 ^ a)) = 2 ^ a
    rw [ZMod.addOrderOf_one]
  have hGcard : Nat.card G = 2 ^ a * 3 ^ b := by
    rw [Nat.card_prod, zmod_card_eq,
      SplitMetacyclicGroup.nat_card 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha),
      show 3 ^ b = 3 ^ (b - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel hb]]
    ring
  rw [noCyclicSylowInCenter_iff]
  intro p hp hdvd P _
  rw [hGcard] at hdvd
  rcases hp.dvd_mul.mp hdvd with hp2a | hp3b
  · have hp2 : p = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2a)).resolve_left hp.ne_one
    subst hp2
    exact not_sylow_le_center_of_noncomm_elem Nat.prime_two ((1 : Multiplicative (ZMod _)), sS)
      (1, aS) (by rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_left, hord_sS])
      (fun h ↦ hne_sa (congrArg Prod.snd h)) P
  · have hp3 : p = 3 :=
      ((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow hp3b)).resolve_left hp.ne_one
    subst hp3
    exact not_sylow_le_center_of_noncomm_elem Nat.prime_three ((1 : Multiplicative (ZMod _)), aS)
      (1, sS) (by rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_left, hord_aS])
      (fun h ↦ hne_sa (congrArg Prod.snd h).symm) P

private lemma invUnit_three_zpow_even {z : ℕ} (hz : Even z) :
    (((invUnit 3 ^ (z : ℤ) : (ZMod 3)ˣ) : ZMod 3)) = 1 := by
  rcases hz with ⟨k, rfl⟩
  rw [zpow_natCast, ← two_mul, pow_mul, invUnit_sq, one_pow, Units.val_one]

private lemma invUnit_three_zpow_odd {z : ℕ} (hz : Odd z) :
    (((invUnit 3 ^ (z : ℤ) : (ZMod 3)ˣ) : ZMod 3)) = -1 := by
  rcases hz with ⟨k, rfl⟩
  rw [zpow_natCast, pow_add, pow_mul, invUnit_sq, one_pow, one_mul, pow_one, invUnit_def]
  simp

private lemma split_three_orderOf_even {a : ℕ} (ha : 1 ≤ a) (u : Multiplicative (ZMod 3))
    (v : Multiplicative (ZMod (2 ^ a))) (hv : Even (toAdd v).val) :
    orderOf (⟨u, v⟩ : SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)) =
      orderOf u * orderOf v := by
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a two_ne_zero⟩
  let φ := SplitMetacyclicGroup.action 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)
  have hact : φ v = 1 := MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective (by
    dsimp only [φ]
    rw [SplitMetacyclicGroup.action_apply_toAdd, ZMod.cast_eq_val, invUnit_three_zpow_even hv,
      one_mul, MulAut.one_apply])
  have hsplit : (⟨u, v⟩ : SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3)
      (invUnit_pow_two_pow 3 ha)) = SemidirectProduct.inl u * SemidirectProduct.inr v := by
    ext <;> simp
  have hcomm : Commute (SemidirectProduct.inl (φ := φ) u) (SemidirectProduct.inr (φ := φ) v) := by
    rw [Commute, SemiconjBy]
    apply SemidirectProduct.ext
    · simp [φ, hact]
    · simp
  have hcop : Nat.Coprime (orderOf (SemidirectProduct.inl (φ := φ) u))
      (orderOf (SemidirectProduct.inr (φ := φ) v)) := by
    rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
      orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    have hu : orderOf u ∣ 3 := by simpa [zmod_card_eq 3] using orderOf_dvd_natCard u
    have hv' : orderOf v ∣ 2 ^ a := by simpa [zmod_card_eq (2 ^ a)] using orderOf_dvd_natCard v
    exact ((by decide : Nat.Coprime 3 2).pow_right a).coprime_dvd_left hu |>.coprime_dvd_right hv'
  rw [hsplit, hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop,
    orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
    orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]

private lemma split_three_orderOf_odd {a : ℕ} (ha : 1 ≤ a) (u : Multiplicative (ZMod 3))
    (v : Multiplicative (ZMod (2 ^ a))) (hv : Odd (toAdd v).val) :
    orderOf (⟨u, v⟩ : SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)) =
      orderOf v := by
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a two_ne_zero⟩
  let S := SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)
  let g : S := ⟨u, v⟩
  have hact_u : SplitMetacyclicGroup.action 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha) v u =
      u⁻¹ := by
    apply Multiplicative.toAdd.injective
    rw [SplitMetacyclicGroup.action_apply_toAdd, ZMod.cast_eq_val, invUnit_three_zpow_odd hv,
      neg_one_mul, toAdd_inv]
  have hgsq : g ^ 2 = SemidirectProduct.inr (v ^ 2) := by
    rw [sq]
    apply SemidirectProduct.ext
    · change u * SplitMetacyclicGroup.action 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha) v u =
        1
      rw [hact_u, mul_inv_cancel]
    · rw [SemidirectProduct.mul_right, SemidirectProduct.right_inr, sq]
  have hv_ne1 : v ≠ 1 := fun h1 ↦ by
    rw [h1, toAdd_one, ZMod.val_zero] at hv
    exact Nat.not_even_iff_odd.mpr hv Even.zero
  have hv_even : 2 ∣ orderOf v := by
    have hd : orderOf v ∣ 2 ^ a := by
      simpa [zmod_card_eq (2 ^ a)] using orderOf_dvd_natCard v
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hk0 : k ≠ 0 := fun h0 ↦ hv_ne1 (orderOf_eq_one_iff.mp (by rw [hk, h0, pow_zero]))
    rw [hk]
    exact dvd_pow_self 2 hk0
  rw [orderOf_eq_orderOf_iff]
  intro k
  constructor
  · intro hk
    have h1 := congrArg SemidirectProduct.rightHom hk
    simpa [g, map_pow] using h1
  · intro hvk
    have h2k : 2 ∣ k := hv_even.trans (orderOf_dvd_of_pow_eq_one hvk)
    rcases h2k with ⟨r, rfl⟩
    rw [pow_mul, hgsq, ← map_pow, ← pow_mul, hvk, map_one]

/-- Exact $\psi'$ formula for Table 1 Row 1: $C_{3^{b-1}} \times (C_3 \rtimes C_{2^a})$. -/
theorem row1_psiPrime_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Group.normalizedElementOrderSum
        (Multiplicative (ZMod (3 ^ (b - 1))) ×
          SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)) =
      1 / 3 + (5 / 3 + 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) *
        (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
  let S := SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)
  let G := Multiplicative (ZMod (3 ^ (b - 1))) × S
  have : NeZero (3 ^ (b - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have : NeZero 3 := ⟨by decide⟩
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a two_ne_zero⟩
  have hGcard : Nat.card G = 2 ^ a * 3 ^ b := by
    rw [Nat.card_prod, zmod_card_eq,
      SplitMetacyclicGroup.nat_card 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha),
      show 3 ^ b = 3 ^ (b - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel hb]]
    ring
  let _ : Finite S := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let _ := Fintype.ofFinite S
  have hord_elem : ∀ (w : Multiplicative (ZMod (3 ^ (b - 1)))) (u : Multiplicative (ZMod 3))
      (v : Multiplicative (ZMod (2 ^ a))),
      orderOf (w, (⟨u, v⟩ : S)) =
        (if Even (toAdd v).val then orderOf (w, u) else orderOf w) * orderOf v := by
    intro w u v
    have hw : orderOf w ∣ 3 ^ (b - 1) := by simpa [zmod_card_eq _] using orderOf_dvd_natCard w
    have hu : orderOf u ∣ 3 := by simpa [zmod_card_eq 3] using orderOf_dvd_natCard u
    have hv : orderOf v ∣ 2 ^ a := by simpa [zmod_card_eq (2 ^ a)] using orderOf_dvd_natCard v
    have hwv : Nat.Coprime (orderOf w) (orderOf v) :=
      ((by decide : Nat.Coprime 3 2).pow (b - 1) a).coprime_dvd_left hw |>.coprime_dvd_right hv
    have huv : Nat.Coprime (orderOf u) (orderOf v) :=
      ((by decide : Nat.Coprime 3 2).pow_right a).coprime_dvd_left hu |>.coprime_dvd_right hv
    rcases Nat.even_or_odd (toAdd v).val with hev | hodd
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hev), Prod.orderOf_mk,
        split_three_orderOf_even ha u v hev, lcm_mul_right_of_coprime hwv huv,
        ← @Prod.orderOf_mk _ _ _ _ w u]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_even_iff_odd.mpr hodd)), Prod.orderOf_mk,
        split_three_orderOf_odd ha u v hodd, hwv.lcm_eq_mul]
  have hsum_even_v :
      ∑ v ∈ Finset.univ.filter (fun v : Multiplicative (ZMod (2 ^ a)) ↦ Even (toAdd v).val),
        orderOf v = Nat.cyclicElementOrderSum (2 ^ (a - 1)) := by
    simpa [even_iff_two_dvd] using sum_mul_filter_zmod_pow Nat.prime_two ha
  have hsum_odd_v :
      ∑ v ∈ Finset.univ.filter (fun v : Multiplicative (ZMod (2 ^ a)) ↦ ¬ Even (toAdd v).val),
        orderOf v =
        Nat.cyclicElementOrderSum (2 ^ a) - Nat.cyclicElementOrderSum (2 ^ (a - 1)) := by
    have hs := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Multiplicative (ZMod (2 ^ a))))
      (fun v ↦ Even (toAdd v).val) (fun v ↦ orderOf v)
    rw [hsum_even_v, ← Monoid.elementOrderSum_eq_sum,
      IsCyclic.elementOrderSum_eq (Multiplicative (ZMod (2 ^ a))), zmod_card_eq (2 ^ a)] at hs
    omega
  let eS : S ≃ Multiplicative (ZMod 3) × Multiplicative (ZMod (2 ^ a)) :=
    ⟨fun g ↦ (g.left, g.right), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hsumG : Monoid.elementOrderSum G =
      Monoid.elementOrderSum (Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3)) *
        Nat.cyclicElementOrderSum (2 ^ (a - 1)) +
      3 * Nat.cyclicElementOrderSum (3 ^ (b - 1)) *
        (Nat.cyclicElementOrderSum (2 ^ a) - Nat.cyclicElementOrderSum (2 ^ (a - 1))) := by
    rw [Monoid.elementOrderSum_eq_sum, Fintype.sum_prod_type]
    have h1 : ∀ w : Multiplicative (ZMod (3 ^ (b - 1))),
        ∑ g : S, orderOf (w, g) =
          (∑ u : Multiplicative (ZMod 3),
            ∑ v ∈ Finset.univ.filter (fun v : Multiplicative (ZMod (2 ^ a)) ↦
              Even (toAdd v).val), orderOf (w, u) * orderOf v) +
          ∑ u : Multiplicative (ZMod 3),
            ∑ v ∈ Finset.univ.filter (fun v : Multiplicative (ZMod (2 ^ a)) ↦
              ¬ Even (toAdd v).val), orderOf w * orderOf v := fun w ↦ by
      rw [Fintype.sum_equiv eS (fun g : S ↦ orderOf (w, g))
        (fun p : Multiplicative (ZMod 3) × Multiplicative (ZMod (2 ^ a)) ↦
          orderOf (w, (⟨p.1, p.2⟩ : S))) (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp_rw [hord_elem, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Multiplicative (ZMod (2 ^ a))))
        (fun v ↦ Even (toAdd v).val)
        (fun v ↦ (if Even (toAdd v).val then orderOf (w, u) else orderOf w) * orderOf v)]
      congr 1
      · refine Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      · refine Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl fun w _ ↦ h1 w, Finset.sum_add_distrib]
    have hA : (∑ w : Multiplicative (ZMod (3 ^ (b - 1))), ∑ _u : Multiplicative (ZMod 3),
        ∑ v ∈ Finset.univ.filter (fun v : Multiplicative (ZMod (2 ^ a)) ↦ Even (toAdd v).val),
          orderOf (w, _u) * orderOf v) =
        Monoid.elementOrderSum (Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3)) *
          Nat.cyclicElementOrderSum (2 ^ (a - 1)) := by
      simp_rw [← Finset.mul_sum, hsum_even_v, ← Finset.sum_mul, ← Fintype.sum_prod_type,
        ← Monoid.elementOrderSum_eq_sum]
    have hB : (∑ w : Multiplicative (ZMod (3 ^ (b - 1))), ∑ _u : Multiplicative (ZMod 3),
        ∑ v ∈ Finset.univ.filter (fun v : Multiplicative (ZMod (2 ^ a)) ↦ ¬ Even (toAdd v).val),
          orderOf w * orderOf v) =
        3 * Nat.cyclicElementOrderSum (3 ^ (b - 1)) *
          (Nat.cyclicElementOrderSum (2 ^ a) - Nat.cyclicElementOrderSum (2 ^ (a - 1))) := by
      have hcard3 : (Finset.univ : Finset (Multiplicative (ZMod 3))).card = 3 := by
        rw [Finset.card_univ, Fintype.card_multiplicative, ZMod.card]
      have hsum_w : (∑ w : Multiplicative (ZMod (3 ^ (b - 1))), orderOf w) =
          Nat.cyclicElementOrderSum (3 ^ (b - 1)) := by
        rw [← Monoid.elementOrderSum_eq_sum,
          IsCyclic.elementOrderSum_eq (Multiplicative (ZMod (3 ^ (b - 1)))), zmod_card_eq _]
      calc (∑ w : Multiplicative (ZMod (3 ^ (b - 1))), ∑ _u : Multiplicative (ZMod 3),
              ∑ v ∈ Finset.univ.filter (fun v : Multiplicative (ZMod (2 ^ a)) ↦
                ¬ Even (toAdd v).val), orderOf w * orderOf v)
          = ∑ w : Multiplicative (ZMod (3 ^ (b - 1))),
              3 * (orderOf w *
                (Nat.cyclicElementOrderSum (2 ^ a) - Nat.cyclicElementOrderSum (2 ^ (a - 1)))) := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            simp_rw [← Finset.mul_sum, hsum_odd_v, Finset.sum_const, hcard3, smul_eq_mul]
            ring
        _ = 3 * (Nat.cyclicElementOrderSum (2 ^ a) - Nat.cyclicElementOrderSum (2 ^ (a - 1))) *
              ∑ w : Multiplicative (ZMod (3 ^ (b - 1))), orderOf w := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ by ring
        _ = 3 * Nat.cyclicElementOrderSum (3 ^ (b - 1)) *
              (Nat.cyclicElementOrderSum (2 ^ a) - Nat.cyclicElementOrderSum (2 ^ (a - 1))) := by
            rw [hsum_w]; ring
    rw [hA, hB]
  have hP_rat : (Monoid.elementOrderSum
        (Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3)) : ℚ) =
      (1 / 3 + (14 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ))) *
        (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) := by
    have hpos3 : (0 : ℚ) < Nat.cyclicElementOrderSum (3 ^ b) :=
      Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos (by decide) b))
    rcases eq_or_lt_of_le hb with rfl | hb2
    · have hsub1 : ∀ x : Multiplicative (ZMod (3 ^ (1 - 1))), x = 1 := fun x ↦ by
        have hlt : (toAdd x).val < 3 ^ (1 - 1) := (toAdd x).val_lt
        have hlt1 : (toAdd x).val < 1 := by simpa using hlt
        exact Multiplicative.toAdd.injective (ZMod.val_injective _ (Nat.lt_one_iff.mp hlt1))
      have e1 : (Multiplicative (ZMod (3 ^ (1 - 1))) × Multiplicative (ZMod 3)) ≃*
          Multiplicative (ZMod 3) :=
        ⟨⟨Prod.snd, fun x ↦ (1, x), fun p ↦ Prod.ext (hsub1 p.1).symm rfl,
          fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      rw [Monoid.elementOrderSum_congr e1, IsCyclic.elementOrderSum_eq (Multiplicative (ZMod 3)),
        zmod_card_eq 3]
      norm_num [show Nat.cyclicElementOrderSum (3 ^ 1) = 7 by simp]
    · have hcP : Nat.card (Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3)) =
          3 ^ b := by
        rw [Nat.card_prod, zmod_card_eq, zmod_card_eq 3, ← pow_succ, Nat.sub_add_cancel hb]
      have hlem2 := lemma2_normalized_zmod_prime_pow_prod_prime Nat.prime_three hb2
      norm_num at hlem2
      rw [Group.normalizedElementOrderSum_def, hcP] at hlem2
      have h1 : (Monoid.elementOrderSum
          (Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3)) : ℚ) /
          (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) =
          1 / 3 + (14 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
        simpa only [one_div] using hlem2
      rw [← h1]
      field_simp [hpos3.ne']
  have hle2 : Nat.cyclicElementOrderSum (2 ^ (a - 1)) ≤ Nat.cyclicElementOrderSum (2 ^ a) :=
    Nat.cyclicElementOrderSum_mono_dvd (Nat.pow_dvd_pow 2 (Nat.sub_le a 1)) (pow_pos two_pos a)
  have hsumQ : (Monoid.elementOrderSum G : ℚ) =
      ((1 / 3 + (14 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ))) *
          (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) *
        (Nat.cyclicElementOrderSum (2 ^ (a - 1)) : ℚ) +
      3 * (Nat.cyclicElementOrderSum (3 ^ (b - 1)) : ℚ) *
        ((Nat.cyclicElementOrderSum (2 ^ a) : ℚ) -
          (Nat.cyclicElementOrderSum (2 ^ (a - 1)) : ℚ)) := by
    have hcast : (Monoid.elementOrderSum G : ℚ) =
        (Monoid.elementOrderSum (Multiplicative (ZMod (3 ^ (b - 1))) ×
            Multiplicative (ZMod 3)) : ℚ) *
          (Nat.cyclicElementOrderSum (2 ^ (a - 1)) : ℚ) +
        3 * (Nat.cyclicElementOrderSum (3 ^ (b - 1)) : ℚ) *
          ((Nat.cyclicElementOrderSum (2 ^ a) : ℚ) -
            (Nat.cyclicElementOrderSum (2 ^ (a - 1)) : ℚ)) := by
      have h' := congrArg (Nat.cast (R := ℚ)) hsumG
      push_cast [Nat.cast_sub hle2] at h'
      exact h'
    rw [hcast, hP_rat]
  have hGcyc : (Nat.cyclicElementOrderSum (Nat.card G) : ℚ) =
      (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) * (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) := by
    rw [hGcard, ((by decide : Nat.Coprime 2 3).pow a b).cyclicElementOrderSum_mul]
    push_cast; rfl
  have hpos2 : (0 : ℚ) < Nat.cyclicElementOrderSum (2 ^ a) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos two_pos a))
  have hpos3 : (0 : ℚ) < Nat.cyclicElementOrderSum (3 ^ b) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos (by decide) b))
  have hA := lemma1_pred Nat.prime_two ha; norm_num at hA
  have hB := lemma1_pred Nat.prime_three hb; norm_num at hB
  rw [Group.normalizedElementOrderSum_def, hGcyc, hsumQ]
  calc ((1 / 3 + 14 / 3 * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ))) *
          (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) *
          (Nat.cyclicElementOrderSum (2 ^ (a - 1)) : ℚ) +
        3 * (Nat.cyclicElementOrderSum (3 ^ (b - 1)) : ℚ) *
          ((Nat.cyclicElementOrderSum (2 ^ a) : ℚ) -
            (Nat.cyclicElementOrderSum (2 ^ (a - 1)) : ℚ))) /
        ((Nat.cyclicElementOrderSum (2 ^ a) : ℚ) * (Nat.cyclicElementOrderSum (3 ^ b) : ℚ))
      = (1 / 3 + 14 / 3 * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ))) *
          ((Nat.cyclicElementOrderSum (2 ^ (a - 1)) : ℚ) /
            (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) +
        3 * ((Nat.cyclicElementOrderSum (3 ^ (b - 1)) : ℚ) /
            (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) *
          (1 - (Nat.cyclicElementOrderSum (2 ^ (a - 1)) : ℚ) /
            (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) := by
          field_simp [hpos2.ne', hpos3.ne']
    _ = _ := by rw [hA, hB]; ring

/-- Order of $(C_2 \times C_2) \rtimes C_{3^b}$: $4 \cdot 3^b$. -/
theorem v4Semidirect_nat_card {b : ℕ} (hb : 1 ≤ b) :
    Nat.card (V4SemidirectCyclic b hb) = 4 * 3 ^ b := by
  have : NeZero (3 ^ b) := ⟨pow_ne_zero b (by decide)⟩
  rw [SemidirectProduct.card, Nat.card_prod, zmod_card_eq 2, zmod_card_eq (3 ^ b)]

/-- `NoCyclicSylowInCenter` for $(C_2 \times C_2) \rtimes C_{3^b}$ ($b \ge 1$). -/
theorem v4Semidirect_noCyclicSylowInCenter {b : ℕ} (hb : 1 ≤ b) :
    NoCyclicSylowInCenter (V4SemidirectCyclic b hb) := by
  have : NeZero (3 ^ b) := ⟨pow_ne_zero b (by decide)⟩
  let G := V4SemidirectCyclic b hb
  let _ : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let H₀ : Subgroup G := SemidirectProduct.inl.range
  let eH₀ : H₀ ≃* V4 :=
    (MulEquiv.ofBijective SemidirectProduct.inl.rangeRestrict
      ⟨fun _ _ h ↦ SemidirectProduct.inl_injective (congrArg Subtype.val h),
        SemidirectProduct.inl.rangeRestrict_surjective⟩).symm
  have hH₀_card : Nat.card H₀ = 2 ^ 2 := by
    rw [Nat.card_congr eH₀.toEquiv, Nat.card_prod, zmod_card_eq 2]; norm_num
  have hH₀_pg : IsPGroup 2 H₀ := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact IsPGroup.iff_card.mpr ⟨2, hH₀_card⟩
  have hH₀_nc : ¬ IsCyclic H₀ := fun hcyc ↦ by
    have : IsCyclic V4 := isCyclic_of_surjective eH₀.toMonoidHom eH₀.surjective
    obtain ⟨v, hv⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp this
    have hv4 : orderOf v = 4 := by rwa [Nat.card_prod, zmod_card_eq 2] at hv
    have h2z : ∀ z : ZMod 2, (2 : ℕ) • z = 0 := by decide
    have hvsq : v ^ 2 = 1 := Prod.ext (Multiplicative.toAdd.injective (h2z (toAdd v.1)))
      (Multiplicative.toAdd.injective (h2z (toAdd v.2)))
    have hd : orderOf v ∣ 2 := orderOf_dvd_of_pow_eq_one hvsq
    exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)
  let x : G := SemidirectProduct.inr (ofAdd (1 : ZMod (3 ^ b)))
  let y : G := SemidirectProduct.inl (ofAdd (1 : ZMod 2), 1)
  have hord_x : orderOf x = 3 ^ b := by
    rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    change addOrderOf (1 : ZMod (3 ^ b)) = 3 ^ b
    rw [ZMod.addOrderOf_one]
  have hne_xy : x * y ≠ y * x := fun hcomm ↦ by
    have h1 : x * y * x⁻¹ = y := by rw [hcomm, mul_inv_cancel_right]
    have hconj : x * y * x⁻¹ = SemidirectProduct.inl (v4CycleAut (ofAdd (1 : ZMod 2), 1)) := by
      dsimp only [x, y]
      rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut, v4CycleAction_ofAdd_one]
    rw [hconj, v4CycleAut_apply] at h1
    have hf := congrArg (fun g : G ↦ toAdd g.left.1) h1
    simp only [SemidirectProduct.left_inl, toAdd_one, toAdd_ofAdd, y] at hf
    exact absurd hf (by decide)
  rw [noCyclicSylowInCenter_iff]
  intro p hp hdvd P hPcyc
  rw [v4Semidirect_nat_card hb] at hdvd
  rcases hp.dvd_mul.mp hdvd with hp4 | hp3b
  · have hp2 : p = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4))).resolve_left hp.ne_one
    subst hp2
    exact not_sylow_le_center_of_not_isCyclic Nat.prime_two H₀ hH₀_pg hH₀_nc P hPcyc
  · have hp3 : p = 3 :=
      ((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow hp3b)).resolve_left hp.ne_one
    subst hp3
    exact not_sylow_le_center_of_noncomm_elem Nat.prime_three x y hord_x hne_xy P

private lemma v4CycleAction_of_nat (b : ℕ) (hb : 1 ≤ b) (n : ℕ) :
    v4CycleAction b hb (ofAdd (n : ZMod (3 ^ b))) = v4CycleAut ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ofAdd_add, map_mul, ih, v4CycleAction_ofAdd_one, pow_succ]

private lemma v4_sum_eq_seven :
    Monoid.elementOrderSum (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 7 := by
  have h : 3 * Monoid.elementOrderSum (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 21 := by
    simpa using Monoid.three_mul_elementOrderSum_zmod_two_prod_two_pow (n := 2) (by decide)
  omega

private lemma v4_cyc1_fst (x y : ZMod 2) : x + y + (x + y) = 0 := by
  revert x y; decide
private lemma v4_cyc1_snd (x y : ZMod 2) : y + (x + y) + x = 0 := by
  revert x y; decide
private lemma v4_cyc2_fst (x y : ZMod 2) : x + (x + y) + y = 0 := by
  revert x y; decide
private lemma v4_cyc2_snd (x y : ZMod 2) : y + x + (x + y) = 0 := by
  revert x y; decide

private lemma v4_prod_cycle_one (v : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    v * v4CycleAut v * (v4CycleAut ^ 2) v = 1 := by
  rcases v with ⟨x, y⟩
  have h2 : (v4CycleAut ^ 2) (x, y) = v4CycleAut (v4CycleAut (x, y)) := by rw [sq]; rfl
  rw [h2, v4CycleAut_apply, v4CycleAut_apply]
  refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_)
  · simp only [Prod.fst_mul, toAdd_mul, toAdd_ofAdd]
    exact v4_cyc1_fst (toAdd x) (toAdd y)
  · simp only [Prod.snd_mul, toAdd_mul, toAdd_ofAdd]
    have hc : ∀ a b : ZMod 2, b + (a + b) + (b + (a + b)) = 0 := by decide
    exact hc (toAdd x) (toAdd y)

private lemma v4_prod_cycle_two (v : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    v * (v4CycleAut ^ 2) v * ((v4CycleAut ^ 2) ^ 2) v = 1 := by
  rcases v with ⟨x, y⟩
  have h2 : (v4CycleAut ^ 2) (x, y) = v4CycleAut (v4CycleAut (x, y)) := by rw [sq]; rfl
  have h4 : ((v4CycleAut ^ 2) ^ 2) (x, y) = v4CycleAut (x, y) := by
    have hpow : (v4CycleAut ^ 2) ^ 2 = v4CycleAut ^ 3 * v4CycleAut := by
      rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by decide, pow_succ]
    rw [hpow, v4CycleAut_cube, one_mul]
  rw [h2, h4, v4CycleAut_apply, v4CycleAut_apply]
  refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_)
  · simp only [Prod.fst_mul, toAdd_mul, toAdd_ofAdd]
    exact v4_cyc2_fst (toAdd x) (toAdd y)
  · simp only [Prod.snd_mul, toAdd_mul, toAdd_ofAdd]
    have hc : ∀ a b : ZMod 2, b + (b + (a + b)) + (a + b) = 0 := by decide
    exact hc (toAdd x) (toAdd y)

/-- Exact $\psi'$ formula for Table 1 Row 5: $(C_2 \times C_2) \rtimes C_{3^b}$ ($b \ge 1$). -/
theorem v4Semidirect_psiPrime_eq {b : ℕ} (hb : 1 ≤ b) :
    Group.normalizedElementOrderSum (V4SemidirectCyclic b hb) =
      13 / 33 + (2 / 33) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
  have h3b0 : NeZero (3 ^ b) := ⟨pow_ne_zero b (by decide)⟩
  let V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let G := V4SemidirectCyclic b hb
  let _ : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let _ := Fintype.ofFinite G
  have hord_elem : ∀ (v : V4) (z : Multiplicative (ZMod (3 ^ b))),
      orderOf (⟨v, z⟩ : G) = if 3 ∣ (toAdd z).val then orderOf v * orderOf z else 3 ^ b := by
    intro v z
    have hact_z : v4CycleAction b hb z = v4CycleAut ^ (toAdd z).val := by
      conv_lhs => rw [← ofAdd_toAdd z, ← ZMod.natCast_zmod_val (toAdd z)]
      exact v4CycleAction_of_nat b hb (toAdd z).val
    split_ifs with h3
    · rcases h3 with ⟨q, hq⟩
      have hact1 : v4CycleAction b hb z = 1 := by
        rw [hact_z, hq, pow_mul, v4CycleAut_cube, one_pow]
      have hsplit : (⟨v, z⟩ : G) = SemidirectProduct.inl v * SemidirectProduct.inr z := by
        ext <;> simp
      have hcomm : Commute (SemidirectProduct.inl (φ := v4CycleAction b hb) v)
          (SemidirectProduct.inr (φ := v4CycleAction b hb) z) := by
        rw [Commute, SemiconjBy]
        apply SemidirectProduct.ext
        · simp [hact1]
        · simp
      have hcop : Nat.Coprime (orderOf (SemidirectProduct.inl (φ := v4CycleAction b hb) v))
          (orderOf (SemidirectProduct.inr (φ := v4CycleAction b hb) z)) := by
        rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
          orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
        have hv : orderOf v ∣ 4 := by
          have h4 : Nat.card V4 = 4 := by
            dsimp only [V4]; rw [Nat.card_prod, zmod_card_eq 2]
          exact h4 ▸ orderOf_dvd_natCard v
        have hz : orderOf z ∣ 3 ^ b := by
          simpa only [zmod_card_eq (3 ^ b)] using orderOf_dvd_natCard z
        exact ((by decide : Nat.Coprime 4 3).pow_right b).coprime_dvd_left hv |>.coprime_dvd_right
          hz
      rw [hsplit, hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop,
        orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
        orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    · have hcop3 : Nat.Coprime (toAdd z).val (3 ^ b) :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right b
      have hord_z : orderOf z = 3 ^ b := by
        change addOrderOf (toAdd z) = 3 ^ b
        conv_lhs => rw [← ZMod.natCast_zmod_val (toAdd z)]
        rw [ZMod.addOrderOf_coe _ h3b0.ne, Nat.gcd_comm, hcop3.gcd_eq_one, Nat.div_one]
      have hmod : (toAdd z).val % 3 = 1 ∨ (toAdd z).val % 3 = 2 := by omega
      have hact_mod :
          v4CycleAction b hb z = v4CycleAut ∨ v4CycleAction b hb z = v4CycleAut ^ 2 := by
        rw [hact_z, ← Nat.div_add_mod (toAdd z).val 3, pow_add, pow_mul, v4CycleAut_cube,
          one_pow, one_mul]
        rcases hmod with h1 | h2
        · left; rw [h1, pow_one]
        · right; rw [h2]
      have hcube : (⟨v, z⟩ : G) ^ 3 = SemidirectProduct.inr (z ^ 3) := by
        have hsq : (⟨v, z⟩ : G) ^ 2 = ⟨v * v4CycleAction b hb z v, z ^ 2⟩ := by
          rw [sq]
          apply SemidirectProduct.ext
          · simp
          · simp [sq]
        have h3eq : (⟨v, z⟩ : G) ^ 3 =
            ⟨v * v4CycleAction b hb z v * (v4CycleAction b hb z ^ 2) v, z ^ 3⟩ := by
          rw [pow_succ, hsq]
          apply SemidirectProduct.ext
          · simp [pow_succ, mul_assoc]
          · simp [pow_succ]
        have hv1 : v * v4CycleAction b hb z v * (v4CycleAction b hb z ^ 2) v = 1 := by
          rcases hact_mod with h1 | h2
          · rw [h1]; exact v4_prod_cycle_one v
          · rw [h2]; exact v4_prod_cycle_two v
        rw [h3eq, hv1]
        rfl
      have h3dvd : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
      refine orderOf_eq_iff (pow_pos (by decide) b) |>.mpr ⟨?_, fun m hmlt hm0 ↦ ?_⟩
      · have hzpow : z ^ (3 ^ b) = 1 :=
          (congrArg (z ^ ·) hord_z).symm.trans (pow_orderOf_eq_one z)
        rcases h3dvd with ⟨k, hk⟩
        calc (⟨v, z⟩ : G) ^ (3 ^ b) = (⟨v, z⟩ : G) ^ (3 * k) :=
              congrArg ((⟨v, z⟩ : G) ^ ·) hk
          _ = ((⟨v, z⟩ : G) ^ 3) ^ k := pow_mul _ 3 k
          _ = (SemidirectProduct.inr (φ := v4CycleAction b hb) (z ^ 3)) ^ k := by rw [hcube]
          _ = SemidirectProduct.inr (φ := v4CycleAction b hb) ((z ^ 3) ^ k) :=
              (map_pow SemidirectProduct.inr (z ^ 3) k).symm
          _ = SemidirectProduct.inr (φ := v4CycleAction b hb) (z ^ (3 ^ b)) := by
              rw [← pow_mul]
              exact congrArg (fun n ↦ SemidirectProduct.inr (φ := v4CycleAction b hb) (z ^ n))
                hk.symm
          _ = 1 := by rw [hzpow, map_one]
      · intro hpow
        have hzpow : z ^ m = 1 := by
          have := congrArg SemidirectProduct.rightHom hpow
          simpa [map_pow] using this
        have hdvd := orderOf_dvd_of_pow_eq_one hzpow
        rw [hord_z] at hdvd
        exact absurd (Nat.le_of_dvd hm0 hdvd) (not_le_of_gt hmlt)
  let eG : G ≃ V4 × Multiplicative (ZMod (3 ^ b)) :=
    ⟨fun g ↦ (g.left, g.right), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hsum_div :
      ∑ z ∈ Finset.univ.filter (fun z : Multiplicative (ZMod (3 ^ b)) ↦ 3 ∣ (toAdd z).val),
        orderOf z = Nat.cyclicElementOrderSum (3 ^ (b - 1)) :=
    sum_mul_filter_zmod_pow Nat.prime_three hb
  have hcard_not :
      (Finset.univ.filter (fun z : Multiplicative (ZMod (3 ^ b)) ↦ ¬ 3 ∣ (toAdd z).val)).card =
        2 * 3 ^ (b - 1) := by
    have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun z : Multiplicative (ZMod (3 ^ b)) ↦ 3 ∣ (toAdd z).val)
    have h3b_eq : 3 ^ b = 3 ^ (b - 1) + 2 * 3 ^ (b - 1) := by
      rw [show 3 ^ b = 3 * 3 ^ (b - 1) by rw [← pow_succ', Nat.sub_add_cancel hb]]; ring
    rw [card_mul_filter_zmod_pow Nat.prime_three hb, Finset.card_univ,
      Fintype.card_multiplicative, ZMod.card] at hs
    have hs' := hs.trans h3b_eq
    omega
  have hsumG : Monoid.elementOrderSum G =
      7 * Nat.cyclicElementOrderSum (3 ^ (b - 1)) + 8 * 3 ^ (2 * b - 1) := by
    rw [Monoid.elementOrderSum_eq_sum,
      Fintype.sum_equiv eG (fun g : G ↦ orderOf g)
        (fun p : V4 × Multiplicative (ZMod (3 ^ b)) ↦ orderOf (⟨p.1, p.2⟩ : G)) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp_rw [hord_elem]
    have hsplit : ∀ v : V4,
        (∑ z : Multiplicative (ZMod (3 ^ b)),
          if 3 ∣ (toAdd z).val then orderOf v * orderOf z else 3 ^ b) =
        (∑ z ∈ Finset.univ.filter (fun z : Multiplicative (ZMod (3 ^ b)) ↦ 3 ∣ (toAdd z).val),
          orderOf v * orderOf z) +
        (∑ _z ∈ Finset.univ.filter (fun z : Multiplicative (ZMod (3 ^ b)) ↦ ¬ 3 ∣ (toAdd z).val),
          3 ^ b) := fun v ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z : Multiplicative (ZMod (3 ^ b)) ↦ 3 ∣ (toAdd z).val)
        (fun z ↦ if 3 ∣ (toAdd z).val then orderOf v * orderOf z else 3 ^ b)]
      congr 1
      · refine Finset.sum_congr rfl fun z hz ↦ by simp [(Finset.mem_filter.mp hz).2]
      · refine Finset.sum_congr rfl fun z hz ↦ by simp [(Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl fun v _ ↦ hsplit v, Finset.sum_add_distrib]
    have h1 : (∑ v : V4, ∑ z ∈ Finset.univ.filter (fun z : Multiplicative (ZMod (3 ^ b)) ↦
          3 ∣ (toAdd z).val), orderOf v * orderOf z) =
        7 * Nat.cyclicElementOrderSum (3 ^ (b - 1)) := by
      have hv4 : Monoid.elementOrderSum V4 = 7 := v4_sum_eq_seven
      simp_rw [← Finset.mul_sum, hsum_div, ← Finset.sum_mul, ← Monoid.elementOrderSum_eq_sum, hv4]
    have h2 : (∑ _v : V4, ∑ _z ∈ Finset.univ.filter (fun z : Multiplicative (ZMod (3 ^ b)) ↦
          ¬ 3 ∣ (toAdd z).val), 3 ^ b) = 8 * 3 ^ (2 * b - 1) := by
      rw [Finset.sum_const, Finset.card_univ,
        show Fintype.card V4 = 4 by rw [← Nat.card_eq_fintype_card, Nat.card_prod, zmod_card_eq 2],
        Finset.sum_const, hcard_not, smul_eq_mul, smul_eq_mul,
        show 4 * (2 * 3 ^ (b - 1) * 3 ^ b) = 8 * (3 ^ (b - 1) * 3 ^ b) by ring, ← pow_add,
        show b - 1 + b = 2 * b - 1 by omega]
    rw [h1, h2]
  have hrel : 4 * Nat.cyclicElementOrderSum (3 ^ b) =
      4 * Nat.cyclicElementOrderSum (3 ^ (b - 1)) + 8 * 3 ^ (2 * b - 1) := by
    have hb0 := Nat.prime_three.add_one_mul_cyclicElementOrderSum_pow b
    have hb1 := Nat.prime_three.add_one_mul_cyclicElementOrderSum_pow (b - 1)
    norm_num at hb0 hb1
    rw [hb0, hb1,
      show 2 * (b - 1) + 1 = 2 * b - 1 by omega,
      show 2 * b + 1 = (2 * b - 1) + 2 by omega, pow_add]
    omega
  have hsumG' : Monoid.elementOrderSum G =
      4 * Nat.cyclicElementOrderSum (3 ^ b) + 3 * Nat.cyclicElementOrderSum (3 ^ (b - 1)) := by
    omega
  have hGcyc : (Nat.cyclicElementOrderSum (Nat.card G) : ℚ) =
      11 * (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) := by
    have h4 : Nat.cyclicElementOrderSum 4 = 11 := by
      simpa using Nat.prime_two.cyclicElementOrderSum_pow 2
    rw [v4Semidirect_nat_card hb,
      ((by decide : Nat.Coprime 4 3).pow_right b).cyclicElementOrderSum_mul, h4]
    push_cast; rfl
  have hpos3 : (0 : ℚ) < Nat.cyclicElementOrderSum (3 ^ b) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos (by decide) b))
  have hB := lemma1_pred Nat.prime_three hb; norm_num at hB
  rw [Group.normalizedElementOrderSum_def, hGcyc, hsumG']
  push_cast
  calc (4 * (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) +
          3 * (Nat.cyclicElementOrderSum (3 ^ (b - 1)) : ℚ)) /
        (11 * (Nat.cyclicElementOrderSum (3 ^ b) : ℚ))
      = 4 / 11 + (3 / 11) * ((Nat.cyclicElementOrderSum (3 ^ (b - 1)) : ℚ) /
          (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by field_simp [hpos3.ne']
    _ = _ := by rw [hB]; ring

end TwoParamAndKleinFour

end Papers.arxiv_2610_27846
