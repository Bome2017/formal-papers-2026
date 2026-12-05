module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
public import PaperLib.NumberTheory.LSeries.Classical

import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-!
# Local Sylow Structure of `(ZMod n)ˣ`

Formalizes the local Sylow classification (`eq:rankidentity`) and prime-divisibility
characterizations for `φ(n) / λ(n)` and `gcd(φ(n), ψ(n))` at odd primes `q ≥ 3` from
`arXiv:2611.13753v1`, under standard Lean axioms.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace ArithmeticFunction

private lemma mem_sylow_of_comm {G : Type*} [CommGroup G] [Finite G] {q : ℕ}
    (hq : q.Prime) (S : Sylow q G) (H : Subgroup G) (hH : IsPGroup q H) : H ≤ S := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨S', hS'⟩ := hH.exists_le_sylow
  have : Unique (Sylow q G) := Sylow.unique_of_normal S' inferInstance
  rwa [Subsingleton.elim S S']

private lemma sylow_exponent_eq {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime) (S : Sylow q (ZMod n)ˣ) :
    Monoid.exponent ↥S = q ^ (carmichael n).factorization q := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcard_S : Nat.card S = q ^ n.totient.factorization q := by
    rw [S.card_eq_multiplicity, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hdvd_card : Monoid.exponent ↥S ∣ q ^ n.totient.factorization q :=
    hcard_S ▸ Group.exponent_dvd_nat_card
  obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hq).mp hdvd_card
  have hdvd_car : Monoid.exponent ↥S ∣ carmichael n := by
    have h1 := Monoid.exponent_dvd_of_monoidHom S.1.subtype S.1.subtype_injective
    rwa [← carmichael_eq_exponent hn0] at h1
  have hcar_ne : carmichael n ≠ 0 := by
    have := Nat.totient_pos.mpr hn
    exact ne_zero_of_dvd_ne_zero this.ne' (carmichael_dvd_totient n)
  have hk_le : k ≤ (carmichael n).factorization q :=
    (hq.pow_dvd_iff_le_factorization hcar_ne).mp (hk_eq ▸ hdvd_car)
  have hle_exp : Monoid.exponent ↥S ∣ q ^ (carmichael n).factorization q :=
    hk_eq ▸ Nat.pow_dvd_pow q hk_le
  obtain ⟨u, hu⟩ := exists_unit_orderOf_eq_carmichael hn0
  let e := (carmichael n).factorization q
  let m := carmichael n / q ^ e
  have hqe_dvd : q ^ e ∣ carmichael n := Nat.ordProj_dvd (carmichael n) q
  have hmqe : m * q ^ e = carmichael n := Nat.div_mul_cancel hqe_dvd
  have hm_dvd : m ∣ carmichael n := ⟨q ^ e, hmqe.symm⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hcar_ne (by rw [← hmqe, hm0, zero_mul])
  have hord_um : orderOf (u ^ m) = q ^ e := by
    rw [orderOf_pow, hu, Nat.gcd_eq_right hm_dvd, ← hmqe, Nat.mul_div_cancel_left _ hm_pos]
  have hz_card : Nat.card (Subgroup.zpowers (u ^ m)) = q ^ e := by
    rw [Nat.card_zpowers, hord_um]
  have hz_le : Subgroup.zpowers (u ^ m) ≤ S :=
    mem_sylow_of_comm hq S _ (IsPGroup.of_card hz_card)
  let u' : ↥S := ⟨u ^ m, hz_le (Subgroup.mem_zpowers (u ^ m))⟩
  have hord_u' : orderOf u' = q ^ e := by
    rw [← Subgroup.orderOf_coe u', hord_um]
  have hqe_dvd_exp : q ^ e ∣ Monoid.exponent ↥S :=
    hord_u' ▸ Monoid.order_dvd_exponent u'
  exact Nat.dvd_antisymm hle_exp hqe_dvd_exp

private lemma commGroup_iso_elemAbelian_iff {P : Type*} [CommGroup P] [Finite P]
    {q r : ℕ} (hq : q.Prime) :
    Nonempty (P ≃* (Fin r → Multiplicative (ZMod q))) ↔
      Nat.card P = q ^ r ∧ ∀ x : P, x ^ q = 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, fun x ↦ ?_⟩
    · calc Nat.card P = Nat.card (Fin r → Multiplicative (ZMod q)) := Nat.card_congr e.toEquiv
        _ = q ^ r := by simp
    · apply e.injective
      rw [map_pow, map_one]
      ext i
      have h0 : (q : ZMod q) = 0 := ZMod.natCast_self q
      change (e x i) ^ q = 1
      rw [← ofAdd_toAdd (e x i), ← ofAdd_nsmul, nsmul_eq_mul, h0, zero_mul, ofAdd_zero]
  · rintro ⟨hcard, hpow⟩
    classical
    obtain ⟨ι, hι, n, hn_gt, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite P
    have hni : ∀ i : ι, n i = q := fun i ↦ by
      let y : (j : ι) → Multiplicative (ZMod (n j)) :=
        Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i)))
      have hyq : y ^ q = 1 := by
        have := congrArg e (hpow (e.symm y))
        rwa [map_pow, map_one, e.apply_symm_apply] at this
      have hyi : (y i) ^ q = 1 := congrFun hyq i
      have hadd : (q : ZMod (n i)) = 0 := by
        simp only [y, Pi.mulSingle_eq_same] at hyi
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one] at hyi
        change Multiplicative.ofAdd (q : ZMod (n i)) = Multiplicative.ofAdd 0 at hyi
        exact Multiplicative.ofAdd.injective hyi
      have hdvd : n i ∣ q := (ZMod.natCast_eq_zero_iff q (n i)).mp hadd
      exact (hq.eq_one_or_self_of_dvd (n i) hdvd).resolve_left (hn_gt i).ne'
    let _ : Fintype ι := hι
    let eq_factor : ∀ i : ι, Multiplicative (ZMod (n i)) ≃* Multiplicative (ZMod q) :=
      fun i ↦ AddEquiv.toMultiplicative (ZMod.ringEquivCongr (hni i)).toAddEquiv
    let e₁ : P ≃* (ι → Multiplicative (ZMod q)) :=
      e.trans (MulEquiv.piCongrRight eq_factor)
    have hcard_ι : q ^ Fintype.card ι = q ^ r := by
      calc q ^ Fintype.card ι
          = Nat.card (ι → Multiplicative (ZMod q)) := by simp
        _ = Nat.card P := (Nat.card_congr e₁.toEquiv).symm
        _ = q ^ r := hcard
    have hfin_eq : Fintype.card ι = r := Nat.pow_right_injective hq.two_le hcard_ι
    let e_fin : ι ≃ Fin r := Fintype.equivFinOfCardEq hfin_eq
    let e₂ : (ι → Multiplicative (ZMod q)) ≃* (Fin r → Multiplicative (ZMod q)) :=
      { toFun := fun f i ↦ f (e_fin.symm i)
        invFun := fun g j ↦ g (e_fin j)
        left_inv := fun f ↦ by ext j; simp
        right_inv := fun g ↦ by ext i; simp
        map_mul' := fun f g ↦ by ext i; rfl }
    exact ⟨e₁.trans e₂⟩

/-- Local Sylow classification (`eq:rankidentity`): for an odd prime `q` (`q ≠ 2`), `n ≥ 1`, and
any Sylow `q`-subgroup `S` of `(ZMod n)ˣ`, `S` is isomorphic to `(ZMod q)^r` iff `q^3 ∤ n`,
`q^2 ∤ p - 1` for all `p ∣ n`, and `N_{q,+}(n) + 1_{q^2 ∣ n} = r`. -/
theorem sylow_zmod_units_iso_elemAbelian_iff {n q r : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (hq2 : q ≠ 2) (S : Sylow q (ZMod n)ˣ) :
    Nonempty (↥S ≃* (Fin r → Multiplicative (ZMod q))) ↔
      posClassWitnessCount q n + (if q ^ 2 ∣ n then 1 else 0) = r ∧
        ¬ q ^ 3 ∣ n ∧ ∀ p ∈ n.primeFactors, ¬ q ^ 2 ∣ p - 1 := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcard_S : Nat.card ↥S = q ^ n.totient.factorization q := by
    change Nat.card S = _
    rw [S.card_eq_multiplicity, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hpow_iff : (∀ x : ↥S, x ^ q = 1) ↔ (carmichael n).factorization q ≤ 1 := by
    rw [← Monoid.exponent_dvd_iff_forall_pow_eq_one, sylow_exponent_eq hn hq S]
    nth_rw 3 [← pow_one q]
    exact Nat.pow_dvd_pow_iff_le_right hq.one_lt
  have hcard_iff : Nat.card ↥S = q ^ r ↔ n.totient.factorization q = r := by
    rw [hcard_S, Nat.pow_right_inj hq.two_le]
  rw [commGroup_iso_elemAbelian_iff hq, hcard_iff, hpow_iff]
  have hcar_eq := factorization_carmichael_eq_max_of_ne_two hn0 hq hq2
  have htot_eq := Nat.factorization_totient hn0 q
  have hq3_iff : ¬ q ^ 3 ∣ n ↔ n.factorization q - 1 ≤ 1 := by
    rw [hq.pow_dvd_iff_le_factorization hn0]; omega
  have hq2_iff : q ^ 2 ∣ n ↔ 2 ≤ n.factorization q := hq.pow_dvd_iff_le_factorization hn0
  have hp_iff : ∀ p ∈ n.primeFactors, (¬ q ^ 2 ∣ p - 1 ↔ (p - 1).factorization q ≤ 1) := by
    intro p hp
    have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [hq.pow_dvd_iff_le_factorization hp1]; omega
  have hsup_le_iff : (n.primeFactors.sup fun p ↦ (p - 1).factorization q) ≤ 1 ↔
      ∀ p ∈ n.primeFactors, (p - 1).factorization q ≤ 1 :=
    Finset.sup_le_iff
  have hcar_le_iff : (carmichael n).factorization q ≤ 1 ↔
      ¬ q ^ 3 ∣ n ∧ ∀ p ∈ n.primeFactors, ¬ q ^ 2 ∣ p - 1 := by
    rw [hcar_eq, max_le_iff, hq3_iff, hsup_le_iff]
    refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ (hp_iff p hp).mpr (h p hp),
      fun h p hp ↦ (hp_iff p hp).mp (h p hp)⟩
  have hsum_eq : (∀ p ∈ n.primeFactors, ¬ q ^ 2 ∣ p - 1) →
      (∑ p ∈ n.primeFactors, (p - 1).factorization q) = posClassWitnessCount q n := by
    intro hp_all
    rw [posClassWitnessCount_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp_pr.one_lt
    have hle1 : (p - 1).factorization q ≤ 1 := (hp_iff p hp).mp (hp_all p hp)
    have hmod_iff : p ≡ 1 [MOD q] ↔ 1 ≤ (p - 1).factorization q := by
      rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hp_pr.one_le, hq.dvd_iff_one_le_factorization hp1]
    by_cases hmod : p ≡ 1 [MOD q]
    · have h1 := hmod_iff.mp hmod
      have heq1 : (p - 1).factorization q = 1 := by omega
      simp [hmod, heq1]
    · have h0 : ¬ 1 ≤ (p - 1).factorization q := mt hmod_iff.mpr hmod
      have heq0 : (p - 1).factorization q = 0 := by omega
      simp [hmod, heq0]
  have hnf_eq : ¬ q ^ 3 ∣ n →
      n.factorization q - 1 = (if q ^ 2 ∣ n then 1 else 0) := by
    intro hq3
    have hle : n.factorization q - 1 ≤ 1 := hq3_iff.mp hq3
    split_ifs with hq2d
    · have hge := hq2_iff.mp hq2d; omega
    · have hlt : n.factorization q < 2 := by
        by_contra hge; push Not at hge; exact hq2d (hq2_iff.mpr hge)
      omega
  constructor
  · rintro ⟨htot, hcar⟩
    obtain ⟨hq3, hp_all⟩ := hcar_le_iff.mp hcar
    refine ⟨?_, hq3, hp_all⟩
    rw [← hnf_eq hq3, ← hsum_eq hp_all, add_comm, ← htot_eq, htot]
  · rintro ⟨hcnt, hq3, hp_all⟩
    refine ⟨?_, hcar_le_iff.mpr ⟨hq3, hp_all⟩⟩
    rw [htot_eq, add_comm, hnf_eq hq3, hsum_eq hp_all, hcnt]

/-- Existential form of `sylow_zmod_units_iso_elemAbelian_iff` matching the predicate in
`elemAbelianSylowCount`. -/
theorem exists_sylow_zmod_units_iso_elemAbelian_iff {n q r : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (hq2 : q ≠ 2) :
    (∃ S : Sylow q (ZMod n)ˣ, Nonempty (↥S ≃* (Fin r → Multiplicative (ZMod q)))) ↔
      posClassWitnessCount q n + (if q ^ 2 ∣ n then 1 else 0) = r ∧
        ¬ q ^ 3 ∣ n ∧ ∀ p ∈ n.primeFactors, ¬ q ^ 2 ∣ p - 1 := by
  constructor
  · rintro ⟨S, hS⟩; exact (sylow_zmod_units_iso_elemAbelian_iff hn hq hq2 S).mp hS
  · intro h
    let S : Sylow q (ZMod n)ˣ := Sylow.nonempty.some
    exact ⟨S, (sylow_zmod_units_iso_elemAbelian_iff hn hq hq2 S).mpr h⟩

/-- Odd-prime divisibility criterion for `φ(n) / λ(n)`:
`q ∣ φ(n) / λ(n) ↔ 2 ≤ N_{q,+}(n) + 1_{q^2 ∣ n}`. -/
theorem prime_dvd_totient_div_carmichael_iff {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (hq2 : q ≠ 2) :
    q ∣ n.totient / carmichael n ↔
      2 ≤ posClassWitnessCount q n + (if q ^ 2 ∣ n then 1 else 0) := by
  have hn0 : n ≠ 0 := by omega
  have hdiv_ne : n.totient / carmichael n ≠ 0 := by
    have hpos : 0 < n.totient := Nat.totient_pos.mpr hn
    have hdvd := carmichael_dvd_totient n
    exact (Nat.div_pos (Nat.le_of_dvd hpos hdvd)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hpos.ne' hdvd))).ne'
  have hpow1 : q ∣ n.totient / carmichael n ↔
      1 ≤ (n.totient / carmichael n).factorization q :=
    hq.dvd_iff_one_le_factorization hdiv_ne
  rw [hpow1, factorization_totient_div_carmichael, Nat.factorization_totient hn0 q,
    factorization_carmichael_eq_max_of_ne_two hn0 hq hq2]
  set a := n.factorization q - 1
  set M := n.primeFactors.sup fun p ↦ (p - 1).factorization q
  set S := ∑ p ∈ n.primeFactors, (p - 1).factorization q
  have hM_le_S : M ≤ S :=
    Finset.sup_le fun p hp ↦ Finset.single_le_sum (f := fun p ↦ (p - 1).factorization q)
      (fun _ _ ↦ Nat.zero_le _) hp
  have hS_pos_iff : 1 ≤ S ↔ 1 ≤ posClassWitnessCount q n := by
    rw [posClassWitnessCount_def]
    constructor
    · intro hS
      by_contra hnone
      have hemp : n.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q]) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp; exact hnone (Finset.card_pos.mpr ⟨p, hp⟩)
      have h0 : S = 0 := Finset.sum_eq_zero fun p hp ↦ by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hnot : ¬ p ≡ 1 [MOD q] := fun hm ↦ by
          have : p ∈ n.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q]) := mem_filter.mpr ⟨hp, hm⟩
          rw [hemp] at this; exact Finset.notMem_empty p this
        have hndvd : ¬ q ∣ p - 1 := fun hd ↦ hnot ((Nat.modEq_iff_dvd' hp_pr.one_le).mpr hd).symm
        exact Nat.factorization_eq_zero_of_not_dvd hndvd
      omega
    · intro hcard
      obtain ⟨p, hp⟩ := Finset.card_pos.mp
        (by omega : 0 < (n.primeFactors.filter (· ≡ 1 [MOD q])).card)
      rcases mem_filter.mp hp with ⟨hp_pf, hmod⟩
      have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
      have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp_pr.one_lt
      have hdvd : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp_pr.one_le).mp hmod.symm
      have h1 : 1 ≤ (p - 1).factorization q := (hq.dvd_iff_one_le_factorization hp1).mp hdvd
      exact h1.trans (Finset.single_le_sum (f := fun r ↦ (r - 1).factorization q)
        (fun _ _ ↦ Nat.zero_le _) hp_pf)
  have hM_lt_S_iff : M < S ↔ 2 ≤ posClassWitnessCount q n := by
    rw [posClassWitnessCount_def]
    constructor
    · intro hlt
      by_contra hnot
      have hle1 : (n.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q])).card ≤ 1 := by omega
      rcases (by omega : (n.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q])).card = 0 ∨
          (n.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q])).card = 1) with hc0 | hc1
      · have h0 : posClassWitnessCount q n = 0 := hc0
        have hS0 : S = 0 := by
          by_contra hne0
          have : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr hne0
          have := hS_pos_iff.mp this
          omega
        omega
      · obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hc1
        have hp₀_mem : p₀ ∈ n.primeFactors := by
          have : p₀ ∈ n.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q]) := by rw [hp₀]; simp
          exact (mem_filter.mp this).1
        have hother : ∀ p ∈ n.primeFactors, p ≠ p₀ → (p - 1).factorization q = 0 := by
          intro p hp hne
          have hnot : ¬ p ≡ 1 [MOD q] := fun hm ↦ by
            have : p ∈ ({p₀} : Finset ℕ) := by rw [← hp₀]; exact mem_filter.mpr ⟨hp, hm⟩
            exact hne (mem_singleton.mp this)
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hndvd : ¬ q ∣ p - 1 := fun hd ↦ hnot ((Nat.modEq_iff_dvd' hp_pr.one_le).mpr hd).symm
          exact Nat.factorization_eq_zero_of_not_dvd hndvd
        have hSeq : S = (p₀ - 1).factorization q := by
          dsimp [S]
          rw [Finset.sum_eq_single p₀]
          · intro p hp hne; exact hother p hp hne
          · intro h; exact absurd hp₀_mem h
        have hleM : (p₀ - 1).factorization q ≤ M := Finset.le_sup (f := fun p ↦
          (p - 1).factorization q) hp₀_mem
        omega
    · intro h2
      rcases Finset.one_lt_card.mp (by omega :
        1 < (n.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q])).card) with ⟨p₁, hp₁, p₂, hp₂, hne⟩
      rcases mem_filter.mp hp₁ with ⟨hp₁_pf, hmod₁⟩
      rcases mem_filter.mp hp₂ with ⟨hp₂_pf, hmod₂⟩
      have hv1 : 1 ≤ (p₁ - 1).factorization q := by
        have hpr := Nat.prime_of_mem_primeFactors hp₁_pf
        exact (hq.dvd_iff_one_le_factorization (Nat.sub_ne_zero_of_lt hpr.one_lt)).mp
          ((Nat.modEq_iff_dvd' hpr.one_le).mp hmod₁.symm)
      have hv2 : 1 ≤ (p₂ - 1).factorization q := by
        have hpr := Nat.prime_of_mem_primeFactors hp₂_pf
        exact (hq.dvd_iff_one_le_factorization (Nat.sub_ne_zero_of_lt hpr.one_lt)).mp
          ((Nat.modEq_iff_dvd' hpr.one_le).mp hmod₂.symm)
      have hsum_ge : (p₁ - 1).factorization q + (p₂ - 1).factorization q ≤ S := by
        have hsub : {p₁, p₂} ⊆ n.primeFactors := by
          intro p hp; rcases mem_insert.mp hp with rfl | hmem
          · exact hp₁_pf
          · rwa [mem_singleton.mp hmem]
        have := Finset.sum_le_sum_of_subset (f := fun p ↦ (p - 1).factorization q) hsub
        rwa [Finset.sum_pair hne] at this
      by_cases hM0 : M = 0
      · omega
      · obtain ⟨p₀, hp₀_pf, hM_val⟩ : ∃ p₀ ∈ n.primeFactors,
            M = (p₀ - 1).factorization q := by
          by_cases hemp : n.primeFactors = ∅
          · simp [M, hemp] at hM0
          · obtain ⟨p₀, hp₀, hp₀_max⟩ := Finset.exists_mem_eq_sup n.primeFactors
              (Finset.nonempty_iff_ne_empty.mpr hemp) fun p ↦ (p - 1).factorization q
            exact ⟨p₀, hp₀, hp₀_max⟩
        have hother_pos : ∃ p' ∈ n.primeFactors, p' ≠ p₀ ∧ 1 ≤ (p' - 1).factorization q := by
          by_cases h10 : p₁ = p₀
          · exact ⟨p₂, hp₂_pf, h10 ▸ hne.symm, hv2⟩
          · exact ⟨p₁, hp₁_pf, h10, hv1⟩
        obtain ⟨p', hp'_pf, hp'_ne, hp'_pos⟩ := hother_pos
        have hsum2 : (p₀ - 1).factorization q + (p' - 1).factorization q ≤ S := by
          have hsub : {p₀, p'} ⊆ n.primeFactors := by
            intro p hp; rcases mem_insert.mp hp with rfl | hmem
            · exact hp₀_pf
            · rwa [mem_singleton.mp hmem]
          have := Finset.sum_le_sum_of_subset (f := fun p ↦ (p - 1).factorization q) hsub
          rwa [Finset.sum_pair hp'_ne.symm] at this
        omega
  by_cases hq2d : q ^ 2 ∣ n
  · have ha_ge : 1 ≤ a := by
      have := (hq.pow_dvd_iff_le_factorization hn0).mp hq2d
      omega
    simp only [hq2d, ↓reduceIte]
    have hlhs : 1 ≤ a + S - max a M ↔ 1 ≤ S := by
      rcases le_or_gt M a with hMa | haM
      · rw [max_eq_left hMa]; omega
      · rw [max_eq_right haM.le]; omega
    rw [hlhs, hS_pos_iff]; omega
  · have ha0 : a = 0 := by
      have hlt : n.factorization q < 2 := by
        by_contra hge; push Not at hge
        exact hq2d ((hq.pow_dvd_iff_le_factorization hn0).mpr hge)
      omega
    simp only [hq2d, ↓reduceIte, add_zero, ha0, zero_add, Nat.zero_max]
    rw [← hM_lt_S_iff]; omega

/-- Odd-prime divisibility criterion for `gcd(φ(n), ψ(n))`:
for `q` prime and `n ≥ 1`, `q ∣ gcd(φ(n), ψ(n)) ↔ q^2 ∣ n ∨ (1 ≤ N_{q,+}(n) ∧ 1 ≤ N_{q,-}(n))`. -/
theorem prime_dvd_gcd_totient_dedekindPsi_iff {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime) :
    q ∣ Nat.gcd n.totient (dedekindPsi n) ↔
      q ^ 2 ∣ n ∨ (1 ≤ posClassWitnessCount q n ∧ 1 ≤ negClassWitnessCount q n) := by
  have hn0 : n ≠ 0 := by omega
  have hpsi_eq : dedekindPsi n =
      ∏ p ∈ n.primeFactors, (p ^ (n.factorization p - 1) * (p + 1)) := by
    rw [isMultiplicative_dedekindPsi.multiplicative_factorization dedekindPsi hn0,
      Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he : 1 ≤ n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    rw [dedekindPsi_apply_prime_pow hpp he]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n.factorization p ≠ 0)
    rw [hm, Nat.add_sub_cancel, pow_succ']; ring
  have hpsi_dvd : q ∣ dedekindPsi n ↔ q ^ 2 ∣ n ∨ ∃ p ∈ n.primeFactors, q ∣ p + 1 := by
    rw [hpsi_eq, hq.prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨p, hp, hdvd⟩
      rw [Nat.mul_comm] at hdvd
      rcases hq.dvd_mul.mp hdvd with hq_p1 | hq_pow
      · exact Or.inr ⟨p, hp, hq_p1⟩
      · have hpeq : p = q := ((Nat.prime_dvd_prime_iff_eq hq
          (Nat.prime_of_mem_primeFactors hp)).mp (hq.dvd_of_dvd_pow hq_pow)).symm
        rw [hpeq] at hq_pow
        have hle_exp : 2 ≤ n.factorization q := by
          by_contra hlt; push Not at hlt
          have h0 : n.factorization q - 1 = 0 := by omega
          rw [h0, pow_zero] at hq_pow
          exact hq.not_dvd_one hq_pow
        exact Or.inl ((hq.pow_dvd_iff_le_factorization hn0).mpr hle_exp)
    · rintro (hq2 | ⟨p, hp, hqp1⟩)
      · have hq_mem : q ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq, (dvd_pow_self q (by decide)).trans hq2, hn0⟩
        have hle_exp : 2 ≤ n.factorization q := (hq.pow_dvd_iff_le_factorization hn0).mp hq2
        refine ⟨q, hq_mem, ?_⟩
        exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) (q + 1)
      · exact ⟨p, hp, dvd_mul_of_dvd_right hqp1 _⟩
  have htot_dvd : q ∣ n.totient ↔ q ^ 2 ∣ n ∨ ∃ p ∈ n.primeFactors, q ∣ p - 1 :=
    Nat.prime_dvd_totient_iff hn0 hq
  have hpos_iff : (∃ p ∈ n.primeFactors, q ∣ p - 1) ↔ 1 ≤ posClassWitnessCount q n := by
    rw [posClassWitnessCount_def]
    constructor
    · rintro ⟨p, hp, hd⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact Finset.card_pos.mpr
        ⟨p, mem_filter.mpr ⟨hp, ((Nat.modEq_iff_dvd' hpp.one_le).mpr hd).symm⟩⟩
    · intro hc
      obtain ⟨p, hp⟩ := Finset.card_pos.mp
        (by omega : 0 < (n.primeFactors.filter (· ≡ 1 [MOD q])).card)
      rcases mem_filter.mp hp with ⟨hp_pf, hmod⟩
      have hpp := Nat.prime_of_mem_primeFactors hp_pf
      exact ⟨p, hp_pf, (Nat.modEq_iff_dvd' hpp.one_le).mp hmod.symm⟩
  have hneg_iff : (∃ p ∈ n.primeFactors, q ∣ p + 1) ↔ 1 ≤ negClassWitnessCount q n := by
    rw [negClassWitnessCount_def]
    constructor
    · rintro ⟨p, hp, hd⟩
      have hdz : (q : ℤ) ∣ (p : ℤ) - (-1 : ℤ) := by
        simpa [sub_neg_eq_add] using Int.natCast_dvd_natCast.mpr hd
      exact Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, (Int.modEq_iff_dvd.mpr hdz).symm⟩⟩
    · intro hc
      obtain ⟨p, hp⟩ := Finset.card_pos.mp
        (by omega : 0 < (n.primeFactors.filter (fun p : ℕ ↦ (p : ℤ) ≡ -1 [ZMOD q])).card)
      rcases mem_filter.mp hp with ⟨hp_pf, hmod⟩
      have hdz : (q : ℤ) ∣ (p : ℤ) + 1 := by
        simpa [sub_neg_eq_add] using Int.modEq_iff_dvd.mp hmod.symm
      exact ⟨p, hp_pf, Int.natCast_dvd_natCast.mp hdz⟩
  rw [Nat.dvd_gcd_iff, htot_dvd, hpsi_dvd, hpos_iff, hneg_iff]
  tauto

end ArithmeticFunction

end
