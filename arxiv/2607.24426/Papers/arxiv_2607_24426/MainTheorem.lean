module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Chunming Tang, Cuiling Fan,
   Zhengchun Zhou, "When Do Subset Sums in Finite Abelian Groups Support $2$-Designs?",
   arXiv:2607.24426, https://arxiv.org/abs/2607.24426. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24426.SylowObstruction

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.NormNum.Prime

/-!
# Main Theorem: Subset-Sum $2$-Designs Force Elementary Abelian $p$-Groups

This module formalizes Lemma 4.8 and Theorem 1.1 (proved at the end of Section 4) of Liu, Tang,
Fan, and Zhou (`arXiv:2607.24426`), proving that for any finite additive abelian group `G`, any
target `x : G`, and any block size `2 ≤ k ≤ |G| - 1`, if `(G, ℬ_k^x)` is a `2`-`( |G|, k, l )`
block design, then `G` is an elementary abelian `p`-group (i.e., `AddMonoid.exponent G = p` for
some prime `p`, equivalently `∀ g : G, p • g = 0`).

## Main declarations

- `primeOrderSubgroups`: the finite set `ℒ_p` of order-`p` subgroups of `charSylowSubgroup G p`.
- `card_primeOrderSubgroups_mul_pred`: double-counting identity `|ℒ_p| * (p - 1) = |Ĝ_p| - 1` when
  `Monoid.exponent (charSylowSubgroup G p) = p`.
- `mixed_maximal_products`: constancy of `R_L(x_p)` across `L ∈ ℒ_p` when `exp(G) ∣ k` and
  `GlobalEnergyConst G k x κ` holds.
- `exists_prime_addExponent_eq_of_isBlockDesign_two`: main theorem (`thm:main`) showing that if
  `IsBlockDesign 2 (Fintype.card G) k l (subsetSumBlocks G k x)` with `2 ≤ k ≤ |G| - 1`, then
  there exists a prime `p` with `AddMonoid.exponent G = p` and `∀ g : G, p • g = 0`.
- `exists_prime_addExponent_eq_of_isBIBD`, `exists_prime_addExponent_eq_of_isTDesign`: direct
  corollaries for `Finset.IsBIBD` and higher-strength `Finset.IsTDesign` (`2 ≤ t ≤ k ≤ |G| - 1`).
- Positive intended-domain witness on `Fin 3 → ZMod 2` (`k = 4, x = 0, l = 3`) and negative
  obstruction witness on `ZMod 6` (`k = 2, x = 0`).

## Source correspondence

- `2-design_final.tex` (`arXiv:2607.24426`):
  - Section 4, Equation `\eqref{eq:order-p-ramanujan}` and
    Lemma `\label{lem:mixed-maximal-products}` (Equation `\eqref{eq:max-product-constant}`):
    `primeOrderSubgroups`, `mixed_maximal_products`.
  - Section 1 / Section 4, Theorem `\label{thm:main}` (Equations
    `\eqref{eq:one-prime-comparison}` and `\eqref{eq:final-one-prime-contradiction}`):
    `exists_prime_addExponent_eq_of_isBlockDesign_two`, `exists_prime_addExponent_eq_of_isBIBD`.
  - Section 1, higher-`t` remark (`t ≥ 2` corollary): `exists_prime_addExponent_eq_of_isTDesign`.
-/

@[expose] public section

namespace Papers.arxiv_2607_24426

/-! ### 1. Order-`p` Subgroups of Elementary Abelian Sylow Components -/

section PrimeOrderSubgroups

/-- The finite set `ℒ_p` of subgroups `L ≤ charSylowSubgroup G p` of cardinality `p`. -/
noncomputable def primeOrderSubgroups (G : Type*) [AddCommGroup G] [Finite G] (p : ℕ) :
    Finset (Subgroup (CharGroup G)) :=
  by
    classical
    exact Finset.univ.filter
      (fun L : Subgroup (CharGroup G) ↦ L ≤ charSylowSubgroup G p ∧ Nat.card L = p)

/-- Membership characterization for `primeOrderSubgroups G p`. -/
lemma mem_primeOrderSubgroups_iff {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ}
    {L : Subgroup (CharGroup G)} :
    L ∈ primeOrderSubgroups G p ↔ L ≤ charSylowSubgroup G p ∧ Nat.card L = p := by
  classical
  rw [primeOrderSubgroups, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

private lemma orderOf_subgroup_elem {H : Type*} [Group H] {K : Subgroup H} {x : H} (hx : x ∈ K) :
    orderOf (⟨x, hx⟩ : K) = orderOf x :=
  (orderOf_injective K.subtype Subtype.coe_injective (⟨x, hx⟩ : K)).symm

private lemma isCyclic_of_prime_natCard {H : Type*} [Group H] {L : Subgroup H}
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card L = p) : IsCyclic L := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard_ne0 : Nat.card L ≠ 0 := by rw [hcard]; exact hp.ne_zero
  have hfin : Finite L := Nat.finite_of_card_ne_zero hcard_ne0
  obtain ⟨γ, hγ⟩ := exists_prime_orderOf_dvd_card' p (hcard ▸ dvd_rfl : p ∣ Nat.card L)
  refine ⟨⟨γ, fun y ↦ ?_⟩⟩
  have hcard_zp : Nat.card (Subgroup.zpowers γ) = Nat.card L := by
    rw [Nat.card_zpowers, hγ, hcard]
  have heq : Subgroup.zpowers γ = ⊤ := Subgroup.eq_top_of_card_eq _ hcard_zp
  have hy : y ∈ Subgroup.zpowers γ := by rw [heq]; trivial
  exact Subgroup.mem_zpowers_iff.mp hy

private lemma ne_bot_of_prime_natCard {H : Type*} [Group H] {L : Subgroup H}
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card L = p) : L ≠ ⊥ := by
  intro hbot
  rw [hbot, Subgroup.card_bot] at hcard
  exact hp.ne_one hcard.symm

/-- When `Monoid.exponent (charSylowSubgroup G p) = p`, double counting non-identity elements of
`charSylowSubgroup G p` yields `|ℒ_p| * (p - 1) = |charSylowSubgroup G p| - 1`. -/
theorem card_primeOrderSubgroups_mul_pred {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hS_exp : Monoid.exponent (charSylowSubgroup G p) = p) :
    (primeOrderSubgroups G p).card * (p - 1) = Nat.card (charSylowSubgroup G p) - 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  set S := charSylowSubgroup G p
  have hS_fin : Finite S := Subtype.finite
  let _ : Fintype S := Fintype.ofFinite S
  let U : Finset S := Finset.univ.filter (fun η : S ↦ η ≠ 1)
  have hU_card : U.card = Nat.card S - 1 := by
    have hfilt : U = Finset.univ.erase (1 : S) := by
      ext η
      simp [U]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.card_eq_fintype_card]
  have hmaps : ∀ η ∈ U, Subgroup.zpowers η.1 ∈ primeOrderSubgroups G p := by
    intro η hη
    have hne : η ≠ 1 := (Finset.mem_filter.mp hη).2
    have hord_dvd : orderOf η ∣ p := by
      rw [← hS_exp]
      exact Monoid.order_dvd_exponent η
    have hord_ne1 : orderOf η ≠ 1 := fun h1 ↦ hne (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf η = p := (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
    refine mem_primeOrderSubgroups_iff.mpr ⟨Subgroup.zpowers_le.mpr η.2, ?_⟩
    rw [Nat.card_zpowers, ← orderOf_subgroup_elem η.2, hord_eq]
  have hfib : ∀ L ∈ primeOrderSubgroups G p,
      (U.filter (fun η : S ↦ Subgroup.zpowers η.1 = L)).card = p - 1 := by
    intro L hL
    obtain ⟨hLS, hL_card⟩ := mem_primeOrderSubgroups_iff.mp hL
    have hcard_gen : (cyclicGenerators L).card = p - 1 := by
      rw [card_cyclicGenerators (isCyclic_of_prime_natCard hp hL_card), hL_card,
        Nat.totient_prime hp]
    rw [← hcard_gen]
    refine Finset.card_bij (fun η _ ↦ η.1) (fun η hη ↦ ?_)
      (fun a _ b _ h ↦ Subtype.ext h) (fun χ hχ ↦ ?_)
    · rw [Finset.mem_filter] at hη
      exact mem_cyclicGenerators_iff.mpr hη.2
    · have hχL : χ ∈ L := mem_of_mem_cyclicGenerators hχ
      have hzp : Subgroup.zpowers χ = L := mem_cyclicGenerators_iff.mp hχ
      have hχ_ne : χ ≠ 1 := by
        intro h1
        rw [h1, Subgroup.zpowers_one_eq_bot] at hzp
        exact ne_bot_of_prime_natCard hp hL_card hzp.symm
      refine ⟨⟨χ, hLS hχL⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h1 ↦ hχ_ne (congrArg Subtype.val h1)⟩, hzp⟩, rfl⟩
  have hpart := Finset.card_eq_sum_card_fiberwise (f := fun η : S ↦ Subgroup.zpowers η.1)
    (s := U) (t := primeOrderSubgroups G p) hmaps
  rw [hU_card, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hpart
  exact hpart.symm

end PrimeOrderSubgroups

/-! ### 2. Mixed Maximal Cyclic Products (`lem:mixed-maximal-products`) -/

section MixedMaximalProducts

private lemma hasEnoughRootsOfUnity_complex (n : ℕ) (hn : n ≠ 0) :
    HasEnoughRootsOfUnity ℂ n where
  prim := ⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n hn⟩
  cyc := by
    have : NeZero n := ⟨hn⟩
    refine isCyclic_of_injective_ringHom
      ((Units.coeHom ℂ).comp (rootsOfUnity n ℂ).subtype)
      (fun a b h ↦ Subtype.ext (Units.ext h))

private lemma exponent_charGroup_eq (G : Type*) [AddCommGroup G] [Finite G] :
    Monoid.exponent (CharGroup G) = Monoid.exponent (Multiplicative G) := by
  have he_ne : Monoid.exponent (Multiplicative G) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have := hasEnoughRootsOfUnity_complex _ he_ne
  obtain ⟨eqv⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative G) ℂ
  exact Monoid.exponent_eq_of_mulEquiv eqv

private lemma primeOrderSubgroups_nonempty_of_dvd_exponent {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hpe : p ∣ Monoid.exponent (Multiplicative G)) :
    (primeOrderSubgroups G p).Nonempty := by
  have he_pos : 0 < Monoid.exponent (Multiplicative G) :=
    Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hexp := exponent_charGroup_eq G
  obtain ⟨η, hη⟩ := Monoid.exists_orderOf_eq_exponent
    (Monoid.ExponentExists.of_finite : Monoid.ExponentExists (CharGroup G))
  rw [hexp] at hη
  let e := Monoid.exponent (Multiplicative G)
  let ψ : CharGroup G := η ^ (e / p)
  have hψ_ord : orderOf ψ = p := by
    have hdiv_ne : e / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd he_pos hpe) hp.pos).ne'
    rw [orderOf_pow' η hdiv_ne, hη, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hpe),
      Nat.div_div_self hpe he_pos.ne']
  have hψ_mem : ψ ∈ charSylowSubgroup G p :=
    CommGroup.mem_primaryComponent.mpr ⟨1, by rw [pow_one, ← hψ_ord, pow_orderOf_eq_one]⟩
  refine ⟨Subgroup.zpowers ψ, mem_primeOrderSubgroups_iff.mpr
    ⟨Subgroup.zpowers_le.mpr hψ_mem, ?_⟩⟩
  rw [Nat.card_zpowers, hψ_ord]

private lemma factorization_finset_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p ≠ 0) :
    (∏ p ∈ s, p).factorization = ∑ p ∈ s, p.factorization := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha0 : a ≠ 0 := hs a (Finset.mem_insert_self a t)
    have ht0 : ∀ p ∈ t, p ≠ 0 := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    have hprod0 : (∏ p ∈ t, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr ht0
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.factorization_mul ha0 hprod0, ih ht0]

private lemma exponent_eq_prod_primeFactors_of_sylow_exp {G : Type*} [AddCommGroup G] [Finite G]
    (hsylow : ∀ p ∈ (Monoid.exponent (Multiplicative G)).primeFactors,
      Monoid.exponent (charSylowSubgroup G p) = p) :
    Monoid.exponent (Multiplicative G) =
      ∏ p ∈ (Monoid.exponent (Multiplicative G)).primeFactors, p := by
  set e := Monoid.exponent (Multiplicative G)
  have he_pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hexp := exponent_charGroup_eq G
  obtain ⟨η, hη⟩ := Monoid.exists_orderOf_eq_exponent
    (Monoid.ExponentExists.of_finite : Monoid.ExponentExists (CharGroup G))
  rw [hexp] at hη
  have hfact_one : ∀ p ∈ e.primeFactors, e.factorization p = 1 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ e := Nat.dvd_of_mem_primeFactors hp_mem
    have hpos_f : 1 ≤ e.factorization p := (hp.dvd_iff_one_le_factorization he_pos.ne').mp hp_dvd
    let ψ : CharGroup G := η ^ (e / p ^ (e.factorization p))
    have hψ_ord : orderOf ψ = p ^ (e.factorization p) := by
      have hdiv_ne : e / p ^ (e.factorization p) ≠ 0 := (Nat.ordCompl_pos p he_pos.ne').ne'
      rw [orderOf_pow' η hdiv_ne, hη, Nat.gcd_eq_right (Nat.ordCompl_dvd e p)]
      exact Nat.div_div_self (Nat.ordProj_dvd e p) he_pos.ne'
    have hψ_mem : ψ ∈ charSylowSubgroup G p :=
      CommGroup.mem_primaryComponent.mpr ⟨e.factorization p, by rw [← hψ_ord, pow_orderOf_eq_one]⟩
    have hdvd_p : orderOf (⟨ψ, hψ_mem⟩ : charSylowSubgroup G p) ∣ p := by
      calc orderOf (⟨ψ, hψ_mem⟩ : charSylowSubgroup G p)
          ∣ Monoid.exponent (charSylowSubgroup G p) := Monoid.order_dvd_exponent _
        _ = p := hsylow p hp_mem
    rw [orderOf_subgroup_elem hψ_mem, hψ_ord] at hdvd_p
    have hle_p : p ^ (e.factorization p) ≤ p ^ 1 := by
      rw [pow_one]
      exact Nat.le_of_dvd hp.pos hdvd_p
    have hle1 : e.factorization p ≤ 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_p
    omega
  have hne0 : ∀ p ∈ e.primeFactors, p ≠ 0 := fun p hp_mem ↦
    (Nat.prime_of_mem_primeFactors hp_mem).ne_zero
  have hprod_ne : (∏ p ∈ e.primeFactors, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne0
  refine Nat.eq_of_factorization_eq he_pos.ne' hprod_ne fun r ↦ ?_
  have hsum_eval : ∀ s : Finset ℕ,
      (∑ p ∈ s, p.factorization) r = ∑ p ∈ s, p.factorization r := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha]
  rw [factorization_finset_prod e.primeFactors hne0, hsum_eval]
  have hterm : ∀ p ∈ e.primeFactors, p.factorization r = if p = r then 1 else 0 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    rw [hp.factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hr_mem : r ∈ e.primeFactors
  · simp [hr_mem, hfact_one r hr_mem]
  · simp [hr_mem, Finsupp.notMem_support_iff.mp (Nat.support_factorization (n := e) ▸ hr_mem)]

private lemma sup_primeOrder_props {G : Type*} [AddCommGroup G] [Fintype G]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (L : ℕ → Subgroup (CharGroup G)) (hL : ∀ p ∈ P, L p ∈ primeOrderSubgroups G p) :
    IsCyclic ↥(P.sup L) ∧
      Nat.card ↥(P.sup L) = ∏ p ∈ P, p ∧
      (∀ {q : ℕ}, q.Prime → (∀ p ∈ P, p ≠ q) → Nat.Coprime (Nat.card ↥(P.sup L)) q) ∧
      (∀ {q : ℕ}, q.Prime → (∀ p ∈ P, p ≠ q) → P.sup L ≤ charPrimeComplSubgroup G q) ∧
      (∀ x : G, ramanujanSum (P.sup L) x = ∏ p ∈ P, ramanujanSum (L p) (primaryPart G p x)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sup_empty]
      exact isCyclic_of_subsingleton
    · rw [Finset.sup_empty, Subgroup.card_bot, Finset.prod_empty]
    · intro q _ _
      rw [Finset.sup_empty, Subgroup.card_bot]
      exact Nat.coprime_one_left q
    · intro q _ _
      rw [Finset.sup_empty]
      exact bot_le
    · intro x
      rw [Finset.sup_empty, Finset.prod_empty, ramanujanSum_def]
      have hgen_bot : cyclicGenerators (⊥ : Subgroup (CharGroup G)) = {1} := by
        ext η
        rw [mem_cyclicGenerators_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ Subgroup.mem_bot.mp (h ▸ Subgroup.mem_zpowers η),
          fun h ↦ h ▸ Subgroup.zpowers_one_eq_bot⟩
      rw [hgen_bot, Finset.sum_singleton]
      simp [charVal_def]
  | insert a s ha ih =>
    have hP_s : ∀ p ∈ s, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have hL_s : ∀ p ∈ s, L p ∈ primeOrderSubgroups G p :=
      fun p hp ↦ hL p (Finset.mem_insert_of_mem hp)
    obtain ⟨hcyc_s, hcard_s, hcop_s, hcompl_s, hram_s⟩ := ih hP_s hL_s
    have ha_prime : a.Prime := hP a (Finset.mem_insert_self a s)
    obtain ⟨hLa_le, hLa_card⟩ := mem_primeOrderSubgroups_iff.mp (hL a (Finset.mem_insert_self a s))
    have hLa_cyc : IsCyclic ↥(L a) := isCyclic_of_prime_natCard ha_prime hLa_card
    have hcop_as : Nat.Coprime (Nat.card ↥(L a)) (Nat.card ↥(s.sup L)) := by
      rw [hLa_card]
      exact (hcop_s ha_prime (fun p hp hpa ↦ ha (hpa ▸ hp))).symm
    rw [Finset.sup_insert, Finset.prod_insert ha]
    refine ⟨isCyclic_sup_of_coprime hLa_cyc hcyc_s hcop_as, ?_, ?_, ?_, ?_⟩
    · rw [natCard_sup_of_coprime hLa_cyc hcyc_s hcop_as, hLa_card, hcard_s]
    · intro q hq hneq
      rw [natCard_sup_of_coprime hLa_cyc hcyc_s hcop_as, hLa_card]
      have haq : Nat.Coprime a q := (ha_prime.coprime_iff_not_dvd).mpr fun hdvd ↦
        hneq a (Finset.mem_insert_self a s)
          ((hq.eq_one_or_self_of_dvd a hdvd).resolve_left ha_prime.ne_one)
      exact haq.mul_left (hcop_s hq (fun p hp ↦ hneq p (Finset.mem_insert_of_mem hp)))
    · intro q hq hneq
      refine sup_le ?_ (hcompl_s hq (fun p hp ↦ hneq p (Finset.mem_insert_of_mem hp)))
      intro η hη
      rw [mem_charPrimeComplSubgroup_iff]
      have hfin_La : Finite ↥(L a) :=
        Nat.finite_of_card_ne_zero (by rw [hLa_card]; exact ha_prime.ne_zero)
      have hord_dvd : orderOf η ∣ a := by
        rw [← hLa_card, ← orderOf_subgroup_elem hη]
        exact orderOf_dvd_natCard (x := (⟨η, hη⟩ : L a))
      rcases ha_prime.eq_one_or_self_of_dvd _ hord_dvd with h1 | ha_ord
      · rw [h1]; exact Nat.coprime_one_left q
      · rw [ha_ord, Nat.Prime.coprime_iff_not_dvd ha_prime]
        intro hdvd
        have haq_eq := (hq.eq_one_or_self_of_dvd a hdvd).resolve_left ha_prime.ne_one
        exact hneq a (Finset.mem_insert_self a s) haq_eq
    · intro x
      rw [Finset.prod_insert ha, ramanujanSum_sup_of_coprime hLa_cyc hcyc_s hcop_as x,
        ← ramanujanSum_primaryPart_of_le ha_prime hLa_le x, hram_s x]

private lemma sup_ne_bot_of_nonempty {G : Type*} [AddCommGroup G] [Finite G]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (L : ℕ → Subgroup (CharGroup G)) (hL : ∀ p ∈ P, L p ∈ primeOrderSubgroups G p)
    (hne : P.Nonempty) : P.sup L ≠ ⊥ := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨_, hLp₀_card⟩ := mem_primeOrderSubgroups_iff.mp (hL p₀ hp₀)
  intro hbot
  have hle : L p₀ ≤ ⊥ := hbot ▸ Finset.le_sup hp₀
  have hLp₀_bot : L p₀ = ⊥ := le_bot_iff.mp hle
  exact ne_bot_of_prime_natCard (hP p₀ hp₀) hLp₀_card hLp₀_bot

/-- Lemma 4.8 (`lem:mixed-maximal-products`): if `2 ≤ k ≤ |G| - 1`, `exp(G) ∣ k`, and
`GlobalEnergyConst G k x κ` holds, then for every prime `p ∣ exp(G)`, the Ramanujan sum
`R_L(x_p)` is independent of `L ∈ primeOrderSubgroups G p`. -/
theorem mixed_maximal_products {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1) {x : G} {κ : ℂ}
    (he_dvd : Monoid.exponent (Multiplicative G) ∣ k)
    (hκ : GlobalEnergyConst G k x κ)
    {q : ℕ} (hq : q.Prime) (hqe : q ∣ Monoid.exponent (Multiplicative G))
    {L₁ L₂ : Subgroup (CharGroup G)}
    (hL₁ : L₁ ∈ primeOrderSubgroups G q) (hL₂ : L₂ ∈ primeOrderSubgroups G q) :
    ramanujanSum L₁ (primaryPart G q x) = ramanujanSum L₂ (primaryPart G q x) := by
  classical
  set e := Monoid.exponent (Multiplicative G)
  have he_pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hq_mem : q ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqe, he_pos.ne'⟩
  have hsylow : ∀ p ∈ e.primeFactors, Monoid.exponent (charSylowSubgroup G p) = p := fun p hp ↦
    sylow_exponent_eq_prime hk2 hkn he_dvd hκ (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have he_prod : e = ∏ p ∈ e.primeFactors, p := exponent_eq_prod_primeFactors_of_sylow_exp hsylow
  have hexp_char : Monoid.exponent (CharGroup G) = e := exponent_charGroup_eq G
  have hchoice : ∀ p ∈ e.primeFactors, ∃ L, L ∈ primeOrderSubgroups G p := fun p hp ↦
    primeOrderSubgroups_nonempty_of_dvd_exponent (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  choose L₀ hL₀ using hchoice
  let f₁ : ℕ → Subgroup (CharGroup G) := fun p ↦
    if p = q then L₁ else if hp : p ∈ e.primeFactors then L₀ p hp else ⊥
  let f₂ : ℕ → Subgroup (CharGroup G) := fun p ↦
    if p = q then L₂ else if hp : p ∈ e.primeFactors then L₀ p hp else ⊥
  have hf₁ : ∀ p ∈ e.primeFactors, f₁ p ∈ primeOrderSubgroups G p := by
    intro p hp
    dsimp only [f₁]
    split_ifs with hpq
    · subst hpq; exact hL₁
    · exact hL₀ p hp
  have hf₂ : ∀ p ∈ e.primeFactors, f₂ p ∈ primeOrderSubgroups G p := by
    intro p hp
    dsimp only [f₂]
    split_ifs with hpq
    · subst hpq; exact hL₂
    · exact hL₀ p hp
  have heval : ∀ (f : ℕ → Subgroup (CharGroup G)),
      (∀ p ∈ e.primeFactors, f p ∈ primeOrderSubgroups G p) →
      designCoeffA (Fintype.card G) k e *
        (∏ p ∈ e.primeFactors, ramanujanSum (f p) (primaryPart G p x)) = κ := by
    intro f hf
    obtain ⟨hC_cyc, hC_card, _, _, hC_ram⟩ :=
      sup_primeOrder_props e.primeFactors (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) f hf
    rw [← he_prod] at hC_card
    have hC_ne : e.primeFactors.sup f ≠ ⊥ :=
      sup_ne_bot_of_nonempty e.primeFactors (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) f hf
        ⟨q, hq_mem⟩
    have hfilt : cyclicSubgroupsContaining (e.primeFactors.sup f) = {e.primeFactors.sup f} := by
      ext E
      rw [mem_cyclicSubgroupsContaining_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hE_cyc, hCE⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hC_cyc, le_rfl⟩⟩
      have hE_fin : Finite E := Subtype.finite
      refine (Subgroup.eq_of_le_of_card_ge hCE ?_).symm
      rw [hC_card]
      obtain ⟨γ, hγ⟩ := E.isCyclic_iff_exists_zpowers_eq.mp hE_cyc
      rw [← hγ, Nat.card_zpowers, ← hexp_char]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
        (Monoid.order_dvd_exponent γ)
    have hκC := hκ (e.primeFactors.sup f) hC_ne hC_cyc
    rw [hfilt, Finset.sum_singleton, hC_card, hC_ram x] at hκC
    exact hκC
  have h1 := heval f₁ hf₁
  have h2 := heval f₂ hf₂
  rw [← Finset.mul_prod_erase e.primeFactors _ hq_mem] at h1 h2
  have hf₁_q : f₁ q = L₁ := by simp [f₁]
  have hf₂_q : f₂ q = L₂ := by simp [f₂]
  have hf_erase :
      (∏ p ∈ e.primeFactors.erase q, ramanujanSum (f₁ p) (primaryPart G p x)) =
        ∏ p ∈ e.primeFactors.erase q, ramanujanSum (f₂ p) (primaryPart G p x) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpq : p ≠ q := (Finset.mem_erase.mp hp).1
    simp [f₁, f₂, hpq]
  rw [hf₁_q] at h1
  rw [hf₂_q, ← hf_erase] at h2
  have hAe_ne : designCoeffA (Fintype.card G) k e ≠ 0 := by
    have he_gt1 : 1 < e := lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd he_pos hqe)
    have he_n : e ∣ Fintype.card G := by
      rw [← Fintype.card_multiplicative]
      exact Group.exponent_dvd_card
    exact designCoeffA_ne_zero he_gt1 he_dvd he_n hk2 hkn
  have hprod_ne :
      (∏ p ∈ e.primeFactors.erase q, ramanujanSum (f₁ p) (primaryPart G p x)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp_mem : p ∈ e.primeFactors := Finset.mem_of_mem_erase hp
    obtain ⟨_, hfp_card⟩ := mem_primeOrderSubgroups_iff.mp (hf₁ p hp_mem)
    exact ramanujanSum_ne_zero_of_prime_card (Nat.prime_of_mem_primeFactors hp_mem) hfp_card _
  have heq_mul :
      designCoeffA (Fintype.card G) k e * ramanujanSum L₁ (primaryPart G q x) *
          (∏ p ∈ e.primeFactors.erase q, ramanujanSum (f₁ p) (primaryPart G p x)) =
        designCoeffA (Fintype.card G) k e * ramanujanSum L₂ (primaryPart G q x) *
          (∏ p ∈ e.primeFactors.erase q, ramanujanSum (f₁ p) (primaryPart G p x)) := by
    calc designCoeffA (Fintype.card G) k e * ramanujanSum L₁ (primaryPart G q x) *
            (∏ p ∈ e.primeFactors.erase q, ramanujanSum (f₁ p) (primaryPart G p x))
        = designCoeffA (Fintype.card G) k e * (ramanujanSum L₁ (primaryPart G q x) *
            ∏ p ∈ e.primeFactors.erase q, ramanujanSum (f₁ p) (primaryPart G p x)) := by ring
      _ = κ := h1
      _ = designCoeffA (Fintype.card G) k e * (ramanujanSum L₂ (primaryPart G q x) *
            ∏ p ∈ e.primeFactors.erase q, ramanujanSum (f₁ p) (primaryPart G p x)) := h2.symm
      _ = designCoeffA (Fintype.card G) k e * ramanujanSum L₂ (primaryPart G q x) *
            (∏ p ∈ e.primeFactors.erase q, ramanujanSum (f₁ p) (primaryPart G p x)) := by ring
  exact mul_left_cancel₀ hAe_ne (mul_right_cancel₀ hprod_ne heq_mul)

end MixedMaximalProducts

/-! ### 3. Main Theorem (`thm:main`) and Higher-`t` Corollaries -/

section MainTheorem

private lemma mem_cyclicSubgroupsContaining_sup_erase_iff {G : Type*} [AddCommGroup G] [Fintype G]
    (hsylow : ∀ p ∈ (Monoid.exponent (Multiplicative G)).primeFactors,
      Monoid.exponent (charSylowSubgroup G p) = p)
    {q : ℕ} (hq_mem : q ∈ (Monoid.exponent (Multiplicative G)).primeFactors)
    (L : ℕ → Subgroup (CharGroup G))
    (hL : ∀ p ∈ (Monoid.exponent (Multiplicative G)).primeFactors, L p ∈ primeOrderSubgroups G p)
    (E : Subgroup (CharGroup G)) :
    E ∈ cyclicSubgroupsContaining
        ((Monoid.exponent (Multiplicative G)).primeFactors.erase q |>.sup L) ↔
      E = ((Monoid.exponent (Multiplicative G)).primeFactors.erase q |>.sup L) ∨
        ∃ Lq ∈ primeOrderSubgroups G q,
          ((Monoid.exponent (Multiplicative G)).primeFactors.erase q |>.sup L) ⊔ Lq = E := by
  classical
  set e := Monoid.exponent (Multiplicative G)
  have he_pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have he_prod : e = ∏ p ∈ e.primeFactors, p := exponent_eq_prod_primeFactors_of_sylow_exp hsylow
  set P' := e.primeFactors.erase q
  set D := P'.sup L
  have hP'_prime : ∀ p ∈ P', p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hP'_L : ∀ p ∈ P', L p ∈ primeOrderSubgroups G p := fun p hp ↦
    hL p (Finset.mem_of_mem_erase hp)
  obtain ⟨hD_cyc, hD_card_prod, hD_cop, hD_compl, _⟩ := sup_primeOrder_props P' hP'_prime L hP'_L
  have he_split : (∏ p ∈ P', p) * q = e := by
    rw [he_prod, ← Finset.mul_prod_erase e.primeFactors _ hq_mem, mul_comm]
  have hexp_char : Monoid.exponent (CharGroup G) = e := exponent_charGroup_eq G
  rw [mem_cyclicSubgroupsContaining_iff]
  refine ⟨fun ⟨hE_cyc, hDE⟩ ↦ ?_, ?_⟩
  · have hE_fin : Finite E := Subtype.finite
    have hD_dvd_E : Nat.card D ∣ Nat.card E := Subgroup.card_dvd_of_le hDE
    obtain ⟨γ, hγ⟩ := E.isCyclic_iff_exists_zpowers_eq.mp hE_cyc
    have hE_dvd_e : Nat.card E ∣ e := by
      rw [← hγ, Nat.card_zpowers, ← hexp_char]
      exact Monoid.order_dvd_exponent γ
    obtain ⟨m, hm⟩ := hD_dvd_E
    have hm_dvd_q : m ∣ q := by
      have hmul : Nat.card D * m ∣ Nat.card D * q := by
        rw [← hm, hD_card_prod, he_split]
        exact hE_dvd_e
      exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp hmul
    rcases hq.eq_one_or_self_of_dvd m hm_dvd_q with hm1 | hmq
    · rw [hm1, mul_one] at hm
      left
      exact (Subgroup.eq_of_le_of_card_ge hDE (le_of_eq hm)).symm
    · right
      have hE_card : Nat.card E = e := by
        rw [hm, hmq, hD_card_prod, he_split]
      have hγ_ord : orderOf γ = e := by
        rw [← Nat.card_zpowers, hγ, hE_card]
      let Lq : Subgroup (CharGroup G) := Subgroup.zpowers (γ ^ (e / q))
      have hLq_ord : orderOf (γ ^ (e / q)) = q := by
        have hq_dvd_e : q ∣ e := Nat.dvd_of_mem_primeFactors hq_mem
        have hdiv_ne : e / q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd he_pos hq_dvd_e) hq.pos).ne'
        rw [orderOf_pow' γ hdiv_ne, hγ_ord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq_dvd_e),
          Nat.div_div_self hq_dvd_e he_pos.ne']
      have hLq_mem : Lq ∈ primeOrderSubgroups G q := by
        refine mem_primeOrderSubgroups_iff.mpr ⟨Subgroup.zpowers_le.mpr ?_, ?_⟩
        · refine CommGroup.mem_primaryComponent.mpr ⟨1, ?_⟩
          rw [pow_one]
          nth_rw 2 [← hLq_ord]
          exact pow_orderOf_eq_one (γ ^ (e / q))
        · rw [Nat.card_zpowers, hLq_ord]
      have hLq_cyc : IsCyclic Lq := Subgroup.isCyclic_zpowers _
      have hLq_card : Nat.card Lq = q := by rw [Nat.card_zpowers, hLq_ord]
      have hcop_DLq : Nat.Coprime (Nat.card D) (Nat.card Lq) := by
        rw [hLq_card]
        exact hD_cop hq (fun p hp hne ↦ (Finset.mem_erase.mp hp).1 hne)
      have hLq_le_E : Lq ≤ E := by
        rw [← hγ, Subgroup.zpowers_le]
        exact Subgroup.npow_mem_zpowers γ (e / q)
      refine ⟨Lq, hLq_mem, Subgroup.eq_of_le_of_card_ge (sup_le hDE hLq_le_E) ?_⟩
      rw [natCard_sup_of_coprime hD_cyc hLq_cyc hcop_DLq, hD_card_prod, hLq_card, he_split, hE_card]
  · rintro (rfl | ⟨Lq, hLq, rfl⟩)
    · exact ⟨hD_cyc, le_rfl⟩
    · obtain ⟨_, hLq_card⟩ := mem_primeOrderSubgroups_iff.mp hLq
      have hLq_cyc : IsCyclic Lq := isCyclic_of_prime_natCard hq hLq_card
      have hcop_DLq : Nat.Coprime (Nat.card D) (Nat.card Lq) := by
        rw [hLq_card]
        exact hD_cop hq (fun p hp hne ↦ (Finset.mem_erase.mp hp).1 hne)
      exact ⟨isCyclic_sup_of_coprime hD_cyc hLq_cyc hcop_DLq, le_sup_left⟩

private lemma exists_odd_mem_of_card_ge_two {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hcard : 2 ≤ P.card) : ∃ q ∈ P, Odd q := by
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  have herase_pos : 0 < (P.erase p₁).card := by
    rw [Finset.card_erase_of_mem hp₁]
    omega
  obtain ⟨p₂, hp₂_er⟩ := Finset.card_pos.mp herase_pos
  have hp₂ : p₂ ∈ P := Finset.mem_of_mem_erase hp₂_er
  have hne : p₂ ≠ p₁ := (Finset.mem_erase.mp hp₂_er).1
  by_cases hp₁2 : p₁ = 2
  · have hp₂_ne2 : p₂ ≠ 2 := hp₁2 ▸ hne
    exact ⟨p₂, hp₂, (hP p₂ hp₂).odd_of_ne_two hp₂_ne2⟩
  · exact ⟨p₁, hp₁, (hP p₁ hp₁).odd_of_ne_two hp₁2⟩

private lemma exists_primeOrder_nonannihilating_of_primaryPart_ne_zero
    {G : Type*} [AddCommGroup G] [Fintype G] {q : ℕ} (hq : q.Prime)
    (hSq_exp : Monoid.exponent (charSylowSubgroup G q) = q)
    {x : G} (hxq : primaryPart G q x ≠ 0) :
    ∃ L ∈ primeOrderSubgroups G q, ramanujanSum L (primaryPart G q x) = -1 := by
  classical
  have hex : ∃ χ : CharGroup G, charVal χ (primaryPart G q x) ≠ 1 := by
    by_contra! hall
    have hsum := sum_charVal_charGroup (primaryPart G q x)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxq)] at hsum
    have hsum_card : ∑ χ : CharGroup G, charVal χ (primaryPart G q x) = (Fintype.card G : ℂ) := by
      simp [hall, card_charGroup]
    rw [hsum_card] at hsum
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hsum
  obtain ⟨χ, hχ⟩ := hex
  have hord_pos : 0 < orderOf χ := orderOf_pos χ
  set a := (orderOf χ).factorization q
  set m := orderOf χ / q ^ a
  have hcop : Nat.Coprime (q ^ a) m := (Nat.coprime_ordCompl hq hord_pos.ne').pow_left a
  have hbez := Nat.gcd_eq_gcd_ab (q ^ a) m
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hlin : (m : ℤ) * Nat.gcdB (q ^ a) m + ((q ^ a : ℕ) : ℤ) * Nat.gcdA (q ^ a) m = 1 := by
    linear_combination -hbez
  let χ₁ : CharGroup G := χ ^ ((m : ℤ) * Nat.gcdB (q ^ a) m)
  let χ₂ : CharGroup G := χ ^ (((q ^ a : ℕ) : ℤ) * Nat.gcdA (q ^ a) m)
  have hprod : χ₁ * χ₂ = χ := by
    dsimp only [χ₁, χ₂]
    rw [← zpow_add, hlin, zpow_one]
  have hχ₁_mem : χ₁ ∈ charSylowSubgroup G q := by
    refine CommGroup.mem_primaryComponent.mpr ⟨a, ?_⟩
    dsimp only [χ₁]
    have hexp1 : ((m : ℤ) * Nat.gcdB (q ^ a) m) * ((q ^ a : ℕ) : ℤ) =
        ((q ^ a * m : ℕ) : ℤ) * Nat.gcdB (q ^ a) m := by
      rw [Int.natCast_mul]
      ring
    rw [← zpow_natCast, ← zpow_mul, hexp1, Nat.ordProj_mul_ordCompl_eq_self, zpow_mul,
      zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hχ₂_mem : χ₂ ∈ charPrimeComplSubgroup G q := by
    rw [mem_charPrimeComplSubgroup_iff]
    have hpow_m : χ₂ ^ m = 1 := by
      dsimp only [χ₂]
      have hexp2 : (((q ^ a : ℕ) : ℤ) * Nat.gcdA (q ^ a) m) * (m : ℤ) =
          ((q ^ a * m : ℕ) : ℤ) * Nat.gcdA (q ^ a) m := by
        rw [Int.natCast_mul]
        ring
      rw [← zpow_natCast, ← zpow_mul, hexp2, Nat.ordProj_mul_ordCompl_eq_self, zpow_mul,
        zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hcop_mq : Nat.Coprime m q := by
      by_cases ha0 : a = 0
      · have hnot_q : ¬ q ∣ orderOf χ :=
          (hq.dvd_iff_one_le_factorization hord_pos.ne').not.mpr (by omega)
        have hm_eq : m = orderOf χ := by simp [m, ha0]
        rw [hm_eq]
        exact (hq.coprime_iff_not_dvd.mpr hnot_q).symm
      · exact Nat.Coprime.coprime_dvd_right (dvd_pow_self q ha0) hcop.symm
    exact Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one (n := m) hpow_m) hcop_mq
  have hχ₂_kill : charVal χ₂ (primaryPart G q x) = 1 := by
    have h1 := charVal_primeComplPart_of_mem_charPrimeCompl hq hχ₂_mem (primaryPart G q x)
    rw [primeComplPart_eq_zero_of_mem_primaryComponent hq (primaryPart_mem q x), charVal_zero] at h1
    exact h1.symm
  have hχ₁_ne1 : charVal χ₁ (primaryPart G q x) ≠ 1 := by
    intro h1
    apply hχ
    rw [← hprod, mul_charVal, h1, hχ₂_kill, mul_one]
  have hχ₁_ord : orderOf χ₁ = q := by
    have hdvd : orderOf χ₁ ∣ q := by
      calc orderOf χ₁ = orderOf (⟨χ₁, hχ₁_mem⟩ : charSylowSubgroup G q) :=
            (orderOf_subgroup_elem hχ₁_mem).symm
        _ ∣ Monoid.exponent (charSylowSubgroup G q) := Monoid.order_dvd_exponent _
        _ = q := hSq_exp
    refine (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left fun ho1 ↦ hχ₁_ne1 ?_
    rw [orderOf_eq_one_iff.mp ho1]
    simp [charVal_def]
  let L := Subgroup.zpowers χ₁
  have hL_card : Nat.card L = q := by rw [Nat.card_zpowers, hχ₁_ord]
  refine ⟨L, mem_primeOrderSubgroups_iff.mpr ⟨Subgroup.zpowers_le.mpr hχ₁_mem, hL_card⟩, ?_⟩
  rw [ramanujanSum_of_prime_card hq hL_card (primaryPart G q x), ite_eq_right_iff]
  intro hall
  exact absurd (hall χ₁ (Subgroup.mem_zpowers χ₁)) hχ₁_ne1

private lemma exists_primeOrder_annihilating_of_card_ge_sq
    {G : Type*} [AddCommGroup G] [Fintype G] {q a : ℕ} (hq : q.Prime) (ha2 : 2 ≤ a)
    (hSq_card : Nat.card (charSylowSubgroup G q) = q ^ a)
    (hSq_exp : Monoid.exponent (charSylowSubgroup G q) = q)
    {x : G} (hxq_nsmul : q • primaryPart G q x = 0) :
    ∃ L ∈ primeOrderSubgroups G q, ramanujanSum L (primaryPart G q x) = (q : ℂ) - 1 := by
  classical
  set Sq := charSylowSubgroup G q
  have hSq_fin : Finite Sq := Subtype.finite
  let _ : Fintype Sq := Fintype.ofFinite Sq
  let φ : Sq →* ℂˣ :=
    { toFun := fun η ↦ η.1 (Multiplicative.ofAdd (primaryPart G q x))
      map_one' := by simp
      map_mul' := fun η₁ η₂ ↦ by simp }
  have hrange_le : φ.range ≤ rootsOfUnity q ℂ := by
    rintro _ ⟨η, rfl⟩
    rw [mem_rootsOfUnity]
    change (η.1 (Multiplicative.ofAdd (primaryPart G q x))) ^ q = 1
    rw [← map_pow, ← ofAdd_nsmul, hxq_nsmul, ofAdd_zero, map_one]
  have hiso := QuotientGroup.quotientKerEquivRange φ
  have hquot_fin : Finite (Sq ⧸ φ.ker) := Quotient.finite _
  have hrange_fin : Finite φ.range := Finite.of_equiv (Sq ⧸ φ.ker) hiso.toEquiv
  let _ : Fintype φ.range := Fintype.ofFinite φ.range
  have hrange_card : Nat.card φ.range ≤ q := by
    let poly : Polynomial ℂ := Polynomial.X ^ q - 1
    have hpoly_ne : poly ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hq.pos 1
    have hinj : Function.Injective (fun z : φ.range ↦ ((z.1 : ℂˣ) : ℂ)) :=
      fun a b h ↦ Subtype.ext (Units.ext h)
    have hmaps : ∀ z : φ.range, ((z.1 : ℂˣ) : ℂ) ∈ poly.roots.toFinset := by
      intro z
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        sub_eq_zero]
      exact (mem_rootsOfUnity' q z.1).mp (hrange_le z.2)
    let g : φ.range → poly.roots.toFinset :=
      fun z ↦ ⟨((z.1 : ℂˣ) : ℂ), hmaps z⟩
    have hg_inj : Function.Injective g := fun a b h ↦ hinj (Subtype.mk.inj h)
    have hcard_le : Fintype.card φ.range ≤ poly.roots.toFinset.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective g hg_inj
    have hdeg : poly.natDegree = q := by
      dsimp only [poly]
      rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
    rw [Nat.card_eq_fintype_card, ← hdeg]
    exact le_trans hcard_le (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' poly))
  have hlag := Subgroup.card_mul_index φ.ker
  rw [Subgroup.index_eq_card, Nat.card_congr hiso.toEquiv, hSq_card] at hlag
  have hker_fin : Finite φ.ker := Subtype.finite
  have hker_p : IsPGroup q φ.ker := fun ⟨η, _⟩ ↦ by
    refine ⟨1, Subtype.ext ?_⟩
    rw [pow_one, ← hSq_exp]
    exact Monoid.pow_exponent_eq_one η
  obtain ⟨r_ex, hr_ex⟩ := isPGroup_iff_card_dvd_pow.mp hker_p
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hq).mp hr_ex
  have hq_le_ker : q ≤ Nat.card φ.ker := by
    have hmul : q ^ (a - 1) * q ≤ Nat.card φ.ker * q := by
      calc q ^ (a - 1) * q = q ^ a := by rw [← pow_succ, show a - 1 + 1 = a by omega]
        _ = Nat.card φ.ker * Nat.card φ.range := hlag.symm
        _ ≤ Nat.card φ.ker * q := Nat.mul_le_mul_left _ hrange_card
    exact le_trans (le_self_pow₀ hq.one_lt.le (by omega : a - 1 ≠ 0))
      (Nat.le_of_mul_le_mul_right hmul hq.pos)
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hr
    have hq2 := hq.two_le
    omega
  have hq_dvd_ker : q ∣ Nat.card φ.ker := by
    rw [hr]
    exact dvd_pow_self q (by omega : r ≠ 0)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨⟨η₁, hη₁_ker⟩, hη₁_ord⟩ := exists_prime_orderOf_dvd_card' q hq_dvd_ker
  rw [orderOf_subgroup_elem hη₁_ker] at hη₁_ord
  let L := Subgroup.zpowers η₁.1
  have hL_card : Nat.card L = q := by
    rw [Nat.card_zpowers, ← orderOf_subgroup_elem η₁.2, hη₁_ord]
  refine ⟨L, mem_primeOrderSubgroups_iff.mpr ⟨Subgroup.zpowers_le.mpr η₁.2, hL_card⟩, ?_⟩
  rw [ramanujanSum_of_prime_card hq hL_card (primaryPart G q x), ite_eq_left_iff]
  intro hnot
  exfalso
  apply hnot
  intro η hη
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hη
  have hker_val : charVal η₁.1 (primaryPart G q x) = 1 :=
    congrArg Units.val (hη₁_ker : φ η₁ = 1)
  rw [charVal_def, MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, ← charVal_def,
    hker_val, one_zpow]

/-- Main theorem (`thm:main` of `arXiv:2607.24426`): for any finite additive abelian group `G`,
any `x : G`, and any block size `2 ≤ k ≤ |G| - 1`, if `(G, ℬ_k^x)` is a `2`-`( |G|, k, l )`
block design, then `G` is an elementary abelian `p`-group (`AddMonoid.exponent G = p` for a
prime `p`, so `∀ g : G, p • g = 0`). -/
theorem exists_prime_addExponent_eq_of_isBlockDesign_two {G : Type*} [AddCommGroup G] [Fintype G]
    {k l : ℕ} {x : G} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1)
    (hB2 : IsBlockDesign 2 (Fintype.card G) k l (subsetSumBlocks G k x)) :
    ∃ p : ℕ, p.Prime ∧ AddMonoid.exponent G = p ∧ ∀ g : G, p • g = 0 := by
  classical
  set n := Fintype.card G
  set e := Monoid.exponent (Multiplicative G)
  have he_pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have he_dvd_k : e ∣ k := exponent_dvd_of_isBlockDesign_two hk2 hkn hB2
  have he_dvd_n : e ∣ n := by
    dsimp only [n, e]
    rw [← Fintype.card_multiplicative]
    exact Group.exponent_dvd_card
  obtain ⟨κ, hκ⟩ := globalEnergyConst_of_isBlockDesign_two hk2 hkn hB2
  have hsylow : ∀ p ∈ e.primeFactors, Monoid.exponent (charSylowSubgroup G p) = p := fun p hp ↦
    sylow_exponent_eq_prime hk2 hkn he_dvd_k hκ (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have he_prod : e = ∏ p ∈ e.primeFactors, p := exponent_eq_prod_primeFactors_of_sylow_exp hsylow
  obtain ⟨r, hB1, _⟩ := hB2.isBlockDesign_one_of_two hk2 (by omega)
  have hgcd_gt1 : 1 < Nat.gcd k e := one_lt_gcd_exponent_of_isBlockDesign_one hk2 hkn hB1
  have he_gt1 : 1 < e := lt_of_lt_of_le hgcd_gt1 (Nat.le_of_dvd he_pos (Nat.gcd_dvd_right k e))
  have hpf_ne : e.primeFactors.Nonempty := by
    obtain ⟨p₀, hp₀, hp₀_dvd⟩ := Nat.exists_prime_and_dvd he_gt1.ne'
    exact ⟨p₀, Nat.mem_primeFactors.mpr ⟨hp₀, hp₀_dvd, he_pos.ne'⟩⟩
  by_cases hpf_card : e.primeFactors.card ≤ 1
  · have hcard1 : e.primeFactors.card = 1 := le_antisymm hpf_card (Finset.card_pos.mpr hpf_ne)
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ e.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have he_eq_p : e = p := by rw [he_prod, hp_eq, Finset.prod_singleton]
    have hadd_exp : AddMonoid.exponent G = p := he_eq_p
    refine ⟨p, hp_prime, hadd_exp, fun g ↦ ?_⟩
    rw [← hadd_exp]
    exact AddMonoid.exponent_nsmul_eq_zero g
  · exfalso
    have hcard2 : 2 ≤ e.primeFactors.card := by omega
    obtain ⟨q, hq_mem, hq_odd⟩ := exists_odd_mem_of_card_ge_two
      (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) hcard2
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_e : q ∣ e := Nat.dvd_of_mem_primeFactors hq_mem
    have hchoice : ∀ p ∈ e.primeFactors, ∃ L, L ∈ primeOrderSubgroups G p := fun p hp ↦
      primeOrderSubgroups_nonempty_of_dvd_exponent (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
    choose L₀ hL₀ using hchoice
    let L : ℕ → Subgroup (CharGroup G) := fun p ↦
      if hp : p ∈ e.primeFactors then L₀ p hp else ⊥
    have hL : ∀ p ∈ e.primeFactors, L p ∈ primeOrderSubgroups G p := fun p hp ↦ by
      simp only [L, hp, ↓reduceDIte]
      exact hL₀ p hp
    set P' := e.primeFactors.erase q
    set D := P'.sup L
    have hP'_ne : P'.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hq_mem]
      omega
    have hP'_prime : ∀ p ∈ P', p.Prime := fun p hp ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hP'_L : ∀ p ∈ P', L p ∈ primeOrderSubgroups G p := fun p hp ↦
      hL p (Finset.mem_of_mem_erase hp)
    obtain ⟨hD_cyc, hD_card_prod, hD_cop, hD_compl, hD_ram⟩ :=
      sup_primeOrder_props P' hP'_prime L hP'_L
    have he_split : (∏ p ∈ P', p) * q = e := by
      rw [he_prod, ← Finset.mul_prod_erase e.primeFactors _ hq_mem, mul_comm]
    have hD_card : Nat.card D = e / q := by
      rw [hD_card_prod, ← he_split, Nat.mul_div_cancel _ hq.pos]
    have hD_ne : D ≠ ⊥ := sup_ne_bot_of_nonempty P' hP'_prime L hP'_L hP'_ne
    have hD_ram_ne : ramanujanSum D x ≠ 0 := by
      rw [hD_ram x]
      refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
      obtain ⟨_, hLp_card⟩ := mem_primeOrderSubgroups_iff.mp (hP'_L p hp)
      exact ramanujanSum_ne_zero_of_prime_card (hP'_prime p hp) hLp_card _
    have hL_q : L q ∈ primeOrderSubgroups G q := hL q hq_mem
    obtain ⟨hLq_le, hLq_card⟩ := mem_primeOrderSubgroups_iff.mp hL_q
    have hLq_cyc : IsCyclic (L q) := isCyclic_of_prime_natCard hq hLq_card
    have hcop_DLq : Nat.Coprime (Nat.card D) (Nat.card (L q)) := by
      rw [hLq_card]
      exact hD_cop hq (fun p hp hne ↦ (Finset.mem_erase.mp hp).1 hne)
    have hκ_max :
        designCoeffA n k e * ramanujanSum D x * ramanujanSum (L q) (primaryPart G q x) = κ := by
      have hC_cyc : IsCyclic ↥(D ⊔ L q) := isCyclic_sup_of_coprime hD_cyc hLq_cyc hcop_DLq
      have hC_card : Nat.card ↥(D ⊔ L q) = e := by
        rw [natCard_sup_of_coprime hD_cyc hLq_cyc hcop_DLq, hD_card_prod, hLq_card, he_split]
      have hC_ne : D ⊔ L q ≠ ⊥ := fun hbot ↦ hD_ne (le_bot_iff.mp (hbot ▸ le_sup_left))
      have hfilt : cyclicSubgroupsContaining (D ⊔ L q) = {D ⊔ L q} := by
        ext E
        rw [mem_cyclicSubgroupsContaining_iff, Finset.mem_singleton]
        refine ⟨fun ⟨hE_cyc, hCE⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hC_cyc, le_rfl⟩⟩
        have hE_fin : Finite E := Subtype.finite
        refine (Subgroup.eq_of_le_of_card_ge hCE ?_).symm
        rw [hC_card]
        obtain ⟨γ, hγ⟩ := E.isCyclic_iff_exists_zpowers_eq.mp hE_cyc
        rw [← hγ, Nat.card_zpowers]
        have hdvd_e : orderOf γ ∣ e := by
          calc orderOf γ ∣ Monoid.exponent (CharGroup G) := Monoid.order_dvd_exponent γ
            _ = e := exponent_charGroup_eq G
        exact Nat.le_of_dvd he_pos hdvd_e
      have hκC := hκ (D ⊔ L q) hC_ne hC_cyc
      rw [hfilt, Finset.sum_singleton, hC_card,
        ramanujanSum_sup_of_coprime hD_cyc hLq_cyc hcop_DLq x,
        ← ramanujanSum_primaryPart_of_le hq hLq_le x, ← mul_assoc] at hκC
      exact hκC
    have hD_not_mem : D ∉ (primeOrderSubgroups G q).image (fun L' ↦ D ⊔ L') := by
      rw [Finset.mem_image]
      rintro ⟨L', hL', heq⟩
      obtain ⟨_, hL'_card⟩ := mem_primeOrderSubgroups_iff.mp hL'
      have hL'_cyc : IsCyclic L' := isCyclic_of_prime_natCard hq hL'_card
      have hcop' : Nat.Coprime (Nat.card D) (Nat.card L') := by
        rw [hL'_card]
        exact hD_cop hq (fun p hp hne ↦ (Finset.mem_erase.mp hp).1 hne)
      have hcard_eq := congrArg (fun K : Subgroup (CharGroup G) ↦ Nat.card K) heq
      rw [natCard_sup_of_coprime hD_cyc hL'_cyc hcop', hD_card_prod, hL'_card, he_split, ← he_split]
        at hcard_eq
      have hq_gt1 := hq.one_lt
      have hprod_pos : 0 < ∏ p ∈ P', p := Finset.prod_pos (fun p hp ↦ (hP'_prime p hp).pos)
      nlinarith
    have hinj_sup :
        Set.InjOn (fun L' ↦ D ⊔ L') (primeOrderSubgroups G q : Set (Subgroup (CharGroup G))) := by
      intro L₁ hL₁ L₂ hL₂ heq
      have hD_compl_q : D ≤ charPrimeComplSubgroup G q :=
        hD_compl hq (fun p hp hne ↦ (Finset.mem_erase.mp hp).1 hne)
      have hsub : ∀ A B : Subgroup (CharGroup G),
          A ∈ primeOrderSubgroups G q → B ∈ primeOrderSubgroups G q → D ⊔ A = D ⊔ B → A ≤ B := by
        intro A B hA hB hAB η hηA
        have hη_sup : η ∈ D ⊔ B := hAB ▸ Subgroup.mem_sup_right hηA
        obtain ⟨d, hdD, b, hbB, rfl⟩ := Subgroup.mem_sup.mp hη_sup
        have hd_sylow : d ∈ charSylowSubgroup G q := by
          have h1 : d * b ∈ charSylowSubgroup G q := (mem_primeOrderSubgroups_iff.mp hA).1 hηA
          have h2 : b ∈ charSylowSubgroup G q := (mem_primeOrderSubgroups_iff.mp hB).1 hbB
          simpa using (charSylowSubgroup G q).mul_mem h1 ((charSylowSubgroup G q).inv_mem h2)
        have hd_compl : d ∈ charPrimeComplSubgroup G q := hD_compl_q hdD
        obtain ⟨c, hc⟩ := CommGroup.mem_primaryComponent.mp hd_sylow
        have hd_ord1 : orderOf d = 1 := Nat.eq_one_of_dvd_coprimes
          ((mem_charPrimeComplSubgroup_iff.mp hd_compl).pow_right c)
          dvd_rfl (orderOf_dvd_of_pow_eq_one (n := q ^ c) hc)
        rw [orderOf_eq_one_iff.mp hd_ord1, one_mul]
        exact hbB
      exact le_antisymm (hsub L₁ L₂ hL₁ hL₂ heq) (hsub L₂ L₁ hL₂ hL₁ heq.symm)
    have hκD := hκ D hD_ne hD_cyc
    have hcyc_eq : cyclicSubgroupsContaining D =
        insert D ((primeOrderSubgroups G q).image (fun L' ↦ D ⊔ L')) := by
      ext E
      rw [Finset.mem_insert, Finset.mem_image]
      exact mem_cyclicSubgroupsContaining_sup_erase_iff hsylow hq_mem L hL E
    rw [hcyc_eq, Finset.sum_insert hD_not_mem, Finset.sum_image hinj_sup, hD_card] at hκD
    have hsum_img :
        (∑ L' ∈ primeOrderSubgroups G q,
          designCoeffA n k (Nat.card ↥(D ⊔ L')) * ramanujanSum (D ⊔ L') x) =
        ((primeOrderSubgroups G q).card : ℂ) *
          (designCoeffA n k e * ramanujanSum D x * ramanujanSum (L q) (primaryPart G q x)) := by
      have hterm : ∀ L' ∈ primeOrderSubgroups G q,
          designCoeffA n k (Nat.card ↥(D ⊔ L')) * ramanujanSum (D ⊔ L') x =
            designCoeffA n k e * ramanujanSum D x * ramanujanSum (L q) (primaryPart G q x) := by
        intro L' hL'
        obtain ⟨hL'_sylow, hL'_card⟩ := mem_primeOrderSubgroups_iff.mp hL'
        have hL'_cyc : IsCyclic L' := isCyclic_of_prime_natCard hq hL'_card
        have hcop' : Nat.Coprime (Nat.card D) (Nat.card L') := by
          rw [hL'_card]
          exact hD_cop hq (fun p hp hne ↦ (Finset.mem_erase.mp hp).1 hne)
        have hL'_prim := ramanujanSum_primaryPart_of_le hq hL'_sylow x
        have hL'_same := mixed_maximal_products hk2 hkn he_dvd_k hκ hq hq_dvd_e hL' hL_q
        rw [natCard_sup_of_coprime hD_cyc hL'_cyc hcop', hD_card_prod, hL'_card, he_split,
          ramanujanSum_sup_of_coprime hD_cyc hL'_cyc hcop' x, ← hL'_prim, hL'_same, mul_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_img, hκ_max, ← hκ_max] at hκD
    have hcomp :
        ramanujanSum D x *
          (designCoeffA n k (e / q) +
            designCoeffA n k e * (((primeOrderSubgroups G q).card : ℂ) - 1) *
              ramanujanSum (L q) (primaryPart G q x)) = 0 := by
      linear_combination hκD
    have hcomp0 :
        designCoeffA n k (e / q) +
          designCoeffA n k e * (((primeOrderSubgroups G q).card : ℂ) - 1) *
            ramanujanSum (L q) (primaryPart G q x) = 0 :=
      (mul_eq_zero.mp hcomp).resolve_left hD_ram_ne
    set Sq := charSylowSubgroup G q
    have hSq_fin : Finite Sq := Subtype.finite
    let _ : Fintype Sq := Fintype.ofFinite Sq
    have hSq_exp : Monoid.exponent Sq = q := hsylow q hq_mem
    have hSq_p : IsPGroup q Sq := CommGroup.primaryComponent.isPGroup
    obtain ⟨aq_ex, haq_ex⟩ := isPGroup_iff_card_dvd_pow.mp hSq_p
    obtain ⟨aq, -, haq_card⟩ := (Nat.dvd_prime_pow hq).mp haq_ex
    have hcount := card_primeOrderSubgroups_mul_pred hq hSq_exp
    rw [haq_card] at hcount
    have haq_pos : 1 ≤ aq := by
      by_contra h0
      have haq0 : aq = 0 := by omega
      rw [haq0, pow_zero] at haq_card
      obtain ⟨L', hL'⟩ := primeOrderSubgroups_nonempty_of_dvd_exponent hq hq_dvd_e
      obtain ⟨hL'_le, hL'_card⟩ := mem_primeOrderSubgroups_iff.mp hL'
      have hdvd_1 : Nat.card L' ∣ 1 := haq_card ▸ Subgroup.card_dvd_of_le hL'_le
      rw [hL'_card] at hdvd_1
      exact hq.ne_one (Nat.dvd_one.mp hdvd_1)
    have haq2 : 2 ≤ aq := by
      by_contra hlt2
      have haq1 : aq = 1 := by omega
      rw [haq1, pow_one] at hcount
      have hq2 := hq.two_le
      have hcard_L1 : (primeOrderSubgroups G q).card = 1 :=
        Nat.mul_right_cancel (by omega : 0 < q - 1) (hcount.trans (one_mul _).symm)
      rw [hcard_L1, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero] at hcomp0
      have hdiv_gt1 : 1 < e / q := by
        rw [← hD_card, hD_card_prod]
        obtain ⟨p₀, hp₀⟩ := hP'_ne
        exact lt_of_lt_of_le (hP'_prime p₀ hp₀).one_lt
          (Finset.single_le_prod (f := fun p ↦ p) (fun p hp ↦ (hP'_prime p hp).one_lt.le) hp₀)
      have hdiv_dvd_k : e / q ∣ k := dvd_trans (Nat.div_dvd_of_dvd hq_dvd_e) he_dvd_k
      have hdiv_dvd_n : e / q ∣ n := dvd_trans (Nat.div_dvd_of_dvd hq_dvd_e) he_dvd_n
      exact designCoeffA_ne_zero hdiv_gt1 hdiv_dvd_k hdiv_dvd_n hk2 hkn hcomp0
    have hxq0 : primaryPart G q x = 0 := by
      by_contra hxq_ne
      obtain ⟨L_non, hL_non, hR_non⟩ :=
        exists_primeOrder_nonannihilating_of_primaryPart_ne_zero hq hSq_exp hxq_ne
      have hxq_nsmul : q • primaryPart G q x = 0 := by
        have hmem_p : primaryPart G q x ∈ AddCommGroup.primaryComponent G q := primaryPart_mem q x
        rw [AddCommGroup.primaryComponent_eq_torsionBy_pow_factorization hq,
          AddSubgroup.torsionBy.nsmul_iff] at hmem_p
        have hmem_exp : e • primaryPart G q x = 0 := AddMonoid.exponent_nsmul_eq_zero _
        have hnot_q2 : ¬ q ^ 2 ∣ e := by
          rw [he_prod]
          intro hq2
          have hp_dvd : q ∣ ∏ p ∈ e.primeFactors.erase q, p := by
            rw [← Finset.mul_prod_erase e.primeFactors _ hq_mem, sq] at hq2
            exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2
          have hex_dvd : ∃ p ∈ e.primeFactors.erase q, q ∣ p := by
            revert hp_dvd
            induction (e.primeFactors.erase q) using Finset.induction_on with
            | empty =>
              intro hp_dvd
              rw [Finset.prod_empty] at hp_dvd
              exact absurd (Nat.dvd_one.mp hp_dvd) hq.ne_one
            | insert a s ha ih =>
              intro hp_dvd
              rw [Finset.prod_insert ha] at hp_dvd
              rcases hq.dvd_mul.mp hp_dvd with hqa | hqs
              · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
              · obtain ⟨p, hps, hqp⟩ := ih hqs
                exact ⟨p, Finset.mem_insert_of_mem hps, hqp⟩
          obtain ⟨p, hp_er, hqp⟩ := hex_dvd
          exact (Finset.mem_erase.mp hp_er).1
            (Nat.dvd_antisymm (hq.dvd_symm (hP'_prime p hp_er) hqp) hqp)
        have hcop_eq : Nat.Coprime (q ^ (Nat.card G).factorization q) (e / q) := by
          refine Nat.Coprime.pow_left _ ?_
          rw [Nat.Prime.coprime_iff_not_dvd hq]
          intro hdvd
          apply hnot_q2
          rw [sq, ← Nat.mul_div_cancel' hq_dvd_e]
          exact mul_dvd_mul_left q hdvd
        have hbez' := Nat.gcd_eq_gcd_ab (q ^ (Nat.card G).factorization q) (e / q)
        rw [hcop_eq.gcd_eq_one, Nat.cast_one] at hbez'
        have hlin' :
            ((e / q : ℕ) : ℤ) * Nat.gcdB (q ^ (Nat.card G).factorization q) (e / q) +
              ((q ^ (Nat.card G).factorization q : ℕ) : ℤ) *
                Nat.gcdA (q ^ (Nat.card G).factorization q) (e / q) = 1 := by
          linear_combination -hbez'
        have h1 := congrArg (fun z : ℤ ↦ z • (q • primaryPart G q x)) hlin'
        rw [add_zsmul, one_zsmul] at h1
        have ht1 :
            (((e / q : ℕ) : ℤ) * Nat.gcdB (q ^ (Nat.card G).factorization q) (e / q)) •
              (q • primaryPart G q x) = 0 := by
          rw [mul_comm, mul_zsmul, natCast_zsmul, ← mul_nsmul,
            Nat.mul_div_cancel' hq_dvd_e, hmem_exp, zsmul_zero]
        have ht2 :
            (((q ^ (Nat.card G).factorization q : ℕ) : ℤ) *
              Nat.gcdA (q ^ (Nat.card G).factorization q) (e / q)) •
              (q • primaryPart G q x) = 0 := by
          rw [mul_comm, mul_zsmul, natCast_zsmul, nsmul_left_comm, hmem_p, smul_zero, zsmul_zero]
        rw [ht1, ht2, add_zero] at h1
        exact h1.symm
      obtain ⟨L_ann, hL_ann, hR_ann⟩ :=
        exists_primeOrder_annihilating_of_card_ge_sq hq haq2 haq_card hSq_exp hxq_nsmul
      have hsame := mixed_maximal_products hk2 hkn he_dvd_k hκ hq hq_dvd_e hL_ann hL_non
      rw [hR_ann, hR_non] at hsame
      have hre := congrArg Complex.re hsame
      simp at hre
      have hq2 := hq.two_le
      linarith
    have hRq_val : ramanujanSum (L q) (primaryPart G q x) = (q : ℂ) - 1 := by
      rw [hxq0, ramanujanSum_of_prime_card hq hLq_card 0, ite_eq_left_iff]
      intro hnot
      exfalso
      apply hnot
      intro _ _
      simp [charVal_def]
    have hcount_sub : ((primeOrderSubgroups G q).card - 1) * (q - 1) = q ^ aq - q := by
      have hge1 : 1 ≤ (primeOrderSubgroups G q).card :=
        Finset.card_pos.mpr ⟨L q, hL_q⟩
      have hq_le_qa : q ≤ q ^ aq := le_self_pow₀ hq.one_lt.le (by omega)
      have hq1 : 1 ≤ q := hq.pos
      have hqa1 : 1 ≤ q ^ aq := Nat.one_le_pow aq q hq.pos
      zify [hge1, hq_le_qa, hq1, hqa1] at hcount ⊢
      linarith
    have hcount_cast :
        (((primeOrderSubgroups G q).card : ℂ) - 1) * ((q : ℂ) - 1) =
          ((q ^ aq - q : ℕ) : ℂ) := by
      have hge1 : 1 ≤ (primeOrderSubgroups G q).card := Finset.card_pos.mpr ⟨L q, hL_q⟩
      have hq1 : 1 ≤ q := hq.pos
      rw [← Nat.cast_one, ← Nat.cast_sub hge1, ← Nat.cast_sub hq1,
        ← Nat.cast_mul, hcount_sub]
    rw [hRq_val, mul_assoc, hcount_cast] at hcomp0
    set m := k / e
    set N := n / e
    have hdiv_dvd_k : e / q ∣ k := dvd_trans (Nat.div_dvd_of_dvd hq_dvd_e) he_dvd_k
    have hdiv_dvd_n : e / q ∣ n := dvd_trans (Nat.div_dvd_of_dvd hq_dvd_e) he_dvd_n
    have hk_div_eq : k / (e / q) = m * q := by
      have hk_eq : k = (e / q) * (m * q) := by
        calc k = e * m := (Nat.mul_div_cancel' he_dvd_k).symm
          _ = (e / q * q) * m := by rw [Nat.div_mul_cancel hq_dvd_e]
          _ = (e / q) * (m * q) := by ring
      rw [hk_eq, Nat.mul_div_cancel_left _ (Nat.div_pos (Nat.le_of_dvd he_pos hq_dvd_e) hq.pos)]
    rw [designCoeffA_of_dvd hdiv_dvd_k, designCoeffA_of_dvd he_dvd_k, hk_div_eq] at hcomp0
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd_k) he_pos
    have hsign_eq : (-1 : ℂ) ^ (k + m * q - 3) = (-1 : ℂ) ^ (k + m - 3) := by
      obtain ⟨t, ht⟩ := hq_odd
      have hsum_eq : k + m * q = (k + m) + 2 * (m * t) := by
        rw [ht]
        ring
      have hge3 : 3 ≤ k + m := by omega
      have hexp_diff : k + m * q - 3 = (k + m - 3) + 2 * (m * t) := by omega
      rw [hexp_diff, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hsign_eq] at hcomp0
    have hmul_sign := congrArg (fun z : ℂ ↦ (-1 : ℂ) ^ (k + m - 3) * z) hcomp0
    simp only [mul_zero] at hmul_sign
    have hneg_sq : ((-1 : ℂ) ^ (k + m - 3)) * ((-1 : ℂ) ^ (k + m - 3)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsimp_c :
        ((n : ℂ) * (((n / (e / q) - 2).choose (m * q - 1) : ℕ) : ℂ) +
          (n : ℂ) * (((N - 2).choose (m - 1) : ℕ) : ℂ) * ((q ^ aq - q : ℕ) : ℂ)) = 0 := by
      calc ((n : ℂ) * (((n / (e / q) - 2).choose (m * q - 1) : ℕ) : ℂ) +
              (n : ℂ) * (((N - 2).choose (m - 1) : ℕ) : ℂ) * ((q ^ aq - q : ℕ) : ℂ))
          = (((-1 : ℂ) ^ (k + m - 3)) * ((-1 : ℂ) ^ (k + m - 3))) *
              ((n : ℂ) * (((n / (e / q) - 2).choose (m * q - 1) : ℕ) : ℂ) +
                (n : ℂ) * (((N - 2).choose (m - 1) : ℕ) : ℂ) * ((q ^ aq - q : ℕ) : ℂ)) := by
              rw [hneg_sq, one_mul]
        _ = (-1 : ℂ) ^ (k + m - 3) *
              ((n : ℂ) * (-1 : ℂ) ^ (k + m - 3) *
                (((n / (e / q) - 2).choose (m * q - 1) : ℕ) : ℂ) +
              (n : ℂ) * (-1 : ℂ) ^ (k + m - 3) *
                (((N - 2).choose (m - 1) : ℕ) : ℂ) * ((q ^ aq - q : ℕ) : ℂ)) := by ring
        _ = 0 := hmul_sign
    have hre_pos := congrArg Complex.re hsimp_c
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero, Complex.zero_re] at hre_pos
    have hmq_le : m * q - 1 ≤ n / (e / q) - 2 := by
      have hk_lt_n : k < n := by omega
      have hquot_lt : m * q < n / (e / q) := by
        rw [← hk_div_eq]
        exact Nat.div_lt_div_of_lt_of_dvd hdiv_dvd_n hk_lt_n
      omega
    have hchoose_pos : (0 : ℝ) < (((n / (e / q) - 2).choose (m * q - 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hmq_le)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht1_pos : (0 : ℝ) < (n : ℝ) * (((n / (e / q) - 2).choose (m * q - 1) : ℕ) : ℝ) :=
      mul_pos hn_pos hchoose_pos
    have ht2_nonneg :
        (0 : ℝ) ≤ (n : ℝ) * (((N - 2).choose (m - 1) : ℕ) : ℝ) * ((q ^ aq - q : ℕ) : ℝ) := by
      positivity
    linarith

/-- Corollary of Theorem 1.1 (`thm:main`) for balanced incomplete block designs
`Finset.IsBIBD (Fintype.card G) k l (subsetSumBlocks G k x)`. -/
theorem exists_prime_addExponent_eq_of_isBIBD {G : Type*} [AddCommGroup G] [Fintype G]
    {k l : ℕ} {x : G} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1)
    (hBIBD : (subsetSumBlocks G k x).IsBIBD (Fintype.card G) k l) :
    ∃ p : ℕ, p.Prime ∧ AddMonoid.exponent G = p ∧ ∀ g : G, p • g = 0 :=
  exists_prime_addExponent_eq_of_isBlockDesign_two hk2 hkn
    (isBIBD_iff_isBlockDesign_and_pos.mp hBIBD).1

/-- Higher-strength corollary (`t ≥ 2` remark in Section 1 of `arXiv:2607.24426`): if
`(G, ℬ_k^x)` is a `t`-`( |G|, k, l )` design with `2 ≤ t ≤ k ≤ |G| - 1`, then `G` is an
elementary abelian `p`-group. -/
theorem exists_prime_addExponent_eq_of_isTDesign {G : Type*} [AddCommGroup G] [Fintype G]
    {t k l : ℕ} {x : G} (ht2 : 2 ≤ t) (htk : t ≤ k) (hkn : k ≤ Fintype.card G - 1)
    (hT : (subsetSumBlocks G k x).IsTDesign t (Fintype.card G) k l) :
    ∃ p : ℕ, p.Prime ∧ AddMonoid.exponent G = p ∧ ∀ g : G, p • g = 0 :=
  exists_prime_addExponent_eq_of_isBIBD (le_trans ht2 htk) hkn
    (hT.of_le ht2 htk (by omega))

end MainTheorem

/-! ### 4. Concrete Intended-Domain Verification Witnesses -/

section ConcreteWitnesses

/-- Positive intended-domain witness: in the elementary abelian `2`-group `G = (ℤ/2ℤ)^3`, the
zero-sum `4`-subsets `ℬ_4^0` form a `2`-`(8, 4, 3)` balanced incomplete block design. -/
theorem isBIBD_subsetSumBlocks_fin3_zmod2 :
    (subsetSumBlocks (Fin 3 → ZMod 2) 4 0).IsBIBD 8 4 3 := by
  rw [Finset.isBIBD_iff]
  refine ⟨by decide, by decide, fun β hβ ↦ (mem_subsetSumBlocks.mp hβ).1, fun T hT ↦ ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT
  have htwo : ∀ u : Fin 3 → ZMod 2, u + u = 0 := by decide
  have heq_iff : ∀ u v : Fin 3 → ZMod 2, u + v = 0 ↔ u = v := fun u v ↦
    ⟨fun h ↦ by
      calc u = u + (v + v) := by rw [htwo v, add_zero]
        _ = (u + v) + v := (add_assoc u v v).symm
        _ = v := by rw [h, zero_add],
     fun h ↦ h ▸ htwo u⟩
  let S_rem : Finset (Fin 3 → ZMod 2) := (Finset.univ.erase a).erase b
  have hS_rem_card : S_rem.card = 6 := by
    have hb_mem : b ∈ Finset.univ.erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ]
    decide
  let B_ab := (subsetSumBlocks (Fin 3 → ZMod 2) 4 0).filter ({a, b} ⊆ ·)
  let f : (Fin 3 → ZMod 2) → Finset (Fin 3 → ZMod 2) := fun c ↦ {a, b, c, a + b + c}
  have hf_maps : ∀ c ∈ S_rem, f c ∈ B_ab := by
    intro c hc
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have h1 : a + b + c ≠ a := by
      intro h
      have hbc : b + c = 0 := by
        calc b + c = (a + a) + (b + c) := by rw [htwo a, zero_add]
          _ = a + (a + b + c) := by abel
          _ = a + a := by rw [h]
          _ = 0 := htwo a
      exact hcb ((heq_iff b c).mp hbc).symm
    have h2 : a + b + c ≠ b := by
      intro h
      have hac : a + c = 0 := by
        calc a + c = (b + b) + (a + c) := by rw [htwo b, zero_add]
          _ = b + (a + b + c) := by abel
          _ = b + b := by rw [h]
          _ = 0 := htwo b
      exact hca ((heq_iff a c).mp hac).symm
    have h3 : a + b + c ≠ c := by
      intro h
      have hab0 : a + b = 0 := by
        calc a + b = (a + b + c) + c := by rw [add_assoc, htwo c, add_zero]
          _ = c + c := by rw [h]
          _ = 0 := htwo c
      exact hab ((heq_iff a b).mp hab0)
    have h13 : c ∉ ({a + b + c} : Finset _) := by simp [h3.symm]
    have h14 : b ∉ ({c, a + b + c} : Finset _) := by simp [hcb.symm, h2.symm]
    have h15 : a ∉ ({b, c, a + b + c} : Finset _) := by simp [hab, hca.symm, h1.symm]
    have hcard_fc : (f c).card = 4 := by
      dsimp only [f]
      rw [Finset.card_insert_of_notMem h15, Finset.card_insert_of_notMem h14,
        Finset.card_insert_of_notMem h13, Finset.card_singleton]
    have hsum_fc : ∑ g ∈ f c, g = 0 := by
      dsimp only [f]
      rw [Finset.sum_insert h15, Finset.sum_insert h14, Finset.sum_insert h13,
        Finset.sum_singleton]
      calc a + (b + (c + (a + b + c))) = (a + b + c) + (a + b + c) := by abel
        _ = 0 := htwo _
    rw [Finset.mem_filter, mem_subsetSumBlocks]
    refine ⟨⟨hcard_fc, hsum_fc⟩, ?_⟩
    simp [f, Finset.insert_subset_iff]
  have hfib : ∀ β ∈ B_ab, (S_rem.filter (fun c ↦ f c = β)).card = 2 := by
    intro β hβ
    obtain ⟨hβ_mem, hβ_sub⟩ := Finset.mem_filter.mp hβ
    obtain ⟨hβ_card, hβ_sum⟩ := mem_subsetSumBlocks.mp hβ_mem
    have haβ : a ∈ β := hβ_sub (by simp)
    have hbβ : b ∈ β := hβ_sub (by simp)
    let β' := (β.erase a).erase b
    have hβ'_card : β'.card = 2 := by
      have hb_er : b ∈ β.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbβ⟩
      rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haβ, hβ_card]
    obtain ⟨c₁, c₂, hc₁₂, hβ'_eq⟩ := Finset.card_eq_two.mp hβ'_card
    have hc₁_mem : c₁ ∈ β' := hβ'_eq ▸ Finset.mem_insert_self c₁ {c₂}
    have hc₂_mem : c₂ ∈ β' := hβ'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
    have hc₁_rem : c₁ ∈ S_rem := by
      rw [Finset.mem_erase, Finset.mem_erase] at hc₁_mem ⊢
      exact ⟨hc₁_mem.1, hc₁_mem.2.1, Finset.mem_univ _⟩
    have hc₂_rem : c₂ ∈ S_rem := by
      rw [Finset.mem_erase, Finset.mem_erase] at hc₂_mem ⊢
      exact ⟨hc₂_mem.1, hc₂_mem.2.1, Finset.mem_univ _⟩
    have hβ_decomp : β = {a, b, c₁, c₂} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · by_cases hxb : x = b
          · exact Or.inr (Or.inl hxb)
          · have hxβ' : x ∈ β' :=
              Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
            rw [hβ'_eq, Finset.mem_insert, Finset.mem_singleton] at hxβ'
            exact Or.inr (Or.inr hxβ')
      · rintro (rfl | rfl | rfl | rfl)
        · exact haβ
        · exact hbβ
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₁_mem)
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₂_mem)
    have hc₂_eq : c₂ = a + b + c₁ := by
      have hsum4 : a + b + c₁ + c₂ = 0 := by
        have h1 : b ∉ ({c₁, c₂} : Finset _) := by
          simp [(Finset.mem_erase.mp hc₁_mem).1.symm, (Finset.mem_erase.mp hc₂_mem).1.symm]
        have h2 : a ∉ ({b, c₁, c₂} : Finset _) := by
          simp [hab, (Finset.mem_erase.mp (Finset.mem_erase.mp hc₁_mem).2).1.symm,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hc₂_mem).2).1.symm]
        rw [hβ_decomp, Finset.sum_insert h2, Finset.sum_insert h1,
          Finset.sum_pair hc₁₂] at hβ_sum
        calc a + b + c₁ + c₂ = a + (b + (c₁ + c₂)) := by abel
          _ = 0 := hβ_sum
      have hsum_eq : (a + b + c₁) + c₂ = 0 := hsum4
      exact ((heq_iff (a + b + c₁) c₂).mp hsum_eq).symm
    have hfilt_eq : S_rem.filter (fun c ↦ f c = β) = {c₁, c₂} := by
      ext c
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hcS, hfc⟩ ↦ ?_, ?_⟩
      · have hc_in : c ∈ β := hfc ▸ (by simp [f])
        rw [hβ_decomp, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_singleton] at hc_in
        rcases hc_in with rfl | rfl | rfl | rfl
        · exact absurd rfl (Finset.mem_erase.mp (Finset.mem_erase.mp hcS).2).1
        · exact absurd rfl (Finset.mem_erase.mp hcS).1
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (hc_eq | hc_eq)
        · subst c
          refine ⟨hc₁_rem, ?_⟩
          dsimp only [f]
          rw [← hc₂_eq, hβ_decomp]
        · subst c
          refine ⟨hc₂_rem, ?_⟩
          have habc₂ : a + b + c₂ = c₁ := by
            rw [hc₂_eq]
            calc a + b + (a + b + c₁) = (a + b + (a + b)) + c₁ := by abel
              _ = c₁ := by rw [htwo (a + b), zero_add]
          dsimp only [f]
          rw [habc₂, hβ_decomp]
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
    rw [hfilt_eq, Finset.card_pair hc₁₂]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := f) (s := S_rem) (t := B_ab) hf_maps
  rw [hS_rem_card, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hpart
  change B_ab.card = 3
  omega

/-- Negative obstruction witness: in the non-elementary cyclic group `G = ℤ/6ℤ`, `ℬ_2^0` cannot
form a `2`-`(6, 2, l)` block design for any `l`. -/
theorem not_isBlockDesign_two_subsetSumBlocks_zmod6 :
    ¬ ∃ l : ℕ, IsBlockDesign 2 6 2 l (subsetSumBlocks (ZMod 6) 2 0) := by
  rintro ⟨l, hB2⟩
  obtain ⟨p, hp, _, hkill⟩ := exists_prime_addExponent_eq_of_isBlockDesign_two
    (by decide : 2 ≤ 2) (by decide : 2 ≤ Fintype.card (ZMod 6) - 1) hB2
  have h1 := hkill (1 : ZMod 6)
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
  have hp2 : p = 2 :=
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (dvd_trans (by decide : 2 ∣ 6) h1)).symm
  subst hp2
  norm_num at h1

end ConcreteWitnesses

end Papers.arxiv_2607_24426
