module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Cao Minh, Nguyen Vu Hoang Minh, Dung
   Nguyen, Tung T. Nguyen, Nguyen Duy Tan, Duong Tran, "Cyclotomic factors of rational necklace
   functions", arXiv:2606.02324 (v1), https://arxiv.org/abs/2606.02324. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import Papers.arxiv_2606_02324.CongruenceCriteria

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Combinatorial Divisor-Pairing Characterizations and Totient Corollaries

This module formalizes the combinatorial divisor-pairing characterizations of modular Mahler
congruences, their Euler and Jordan totient divisibility corollaries, prime-modulus criteria, and
concrete examples from Section 2 of `arXiv:2606.02324v1`:

1. **Divisor-pairing predicate**: `HasDivisorPairing` partitioning `n.divisors` into disjoint
   2-element subsets `{a, b}` (`a ≠ b`), its fixed-point-free involution equivalence
   `hasDivisorPairing_iff_exists_involution`, and the pair-sum identity
   `sum_divisors_of_hasDivisorPairing`.
2. **Modular vanishing pairing**: equivalence of `mahlerModHom d (mahlerPsi n) = 0` with
   divisor pairings satisfying $\mu(a) + \mu(b) = 0$ and $a \equiv b \pmod d$ (on $n$ or on a
   divisor $N \mid n$, $N > 1$).
3. **Anti-inversion pairing and Euler's totient**: equivalence of
   `mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryPlus}` with divisor
   pairings satisfying $d \mid \mu(a)a + \mu(b)b$, the divisibility $d \mid \varphi(n) =
   \prod_{p \mid n}(p - 1)$, the prime-modulus criterion, and the examples for $n = 15, 35, 105$
   and $M_{105}((1 - X) / (X + 1))$.
4. **Inversion pairing and Jordan's totient $J_2$**: equivalence of
   `mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryMinus}` with divisor
   pairings satisfying $\mu(a) + \mu(b) = 0$ and $a \equiv \pm b \pmod d$, the divisibility
   $d \mid J_2(n) = \prod_{p \mid n}(p^2 - 1)$, and the prime-modulus criterion.

## Main declarations

- `Papers.«arxiv-2606.02324».HasDivisorPairing`,
  `Papers.«arxiv-2606.02324».hasDivisorPairing_iff_exists_involution`,
  `Papers.«arxiv-2606.02324».sum_divisors_of_hasDivisorPairing`
- `Papers.«arxiv-2606.02324».mahlerModHom_mahlerPsi_eq_zero_tfae`
- `Papers.«arxiv-2606.02324».mahlerModHom_mahlerPsi_mem_invSymmetryPlus_tfae`,
  `Papers.«arxiv-2606.02324».dvd_totient_of_mem_invSymmetryPlus`,
  `Papers.«arxiv-2606.02324».mem_invSymmetryPlus_iff_exists_prime_dvd_sub_one`
- `Papers.«arxiv-2606.02324».mahlerModHom_mahlerPsi_mem_invSymmetryMinus_tfae`,
  `Papers.«arxiv-2606.02324».dvd_jordanTotient_two_of_mem_invSymmetryMinus`,
  `Papers.«arxiv-2606.02324».mem_invSymmetryMinus_iff_exists_prime_dvd_sub_or_add_one`

## Source correspondence

- `REU2025_arxiv.tex` (`arXiv:2606.02324v1`):
  - Proposition (`\label{prop:paired-1}`, lines 462–502):
    `mahlerModHom_mahlerPsi_eq_zero_tfae`, `hasDivisorPairing_iff_mahlerModHom_mahlerPsi_eq_zero`,
    `exists_dvd_hasDivisorPairing_iff_mahlerModHom_mahlerPsi_eq_zero`.
  - Proposition (`\label{pro:equivalence}`, lines 673–754):
    `mahlerModHom_mahlerPsi_mem_invSymmetryPlus_tfae`,
    `hasDivisorPairing_iff_mem_invSymmetryPlus`,
    `exists_dvd_hasDivisorPairing_iff_mem_invSymmetryPlus`.
  - Corollaries (`\label{cor:d-prime}`, lines 755–785):
    `dvd_totient_of_mem_invSymmetryPlus`, `mem_invSymmetryPlus_iff_exists_prime_dvd_sub_one`.
  - Examples (`\label{ex:3x5x7}`, lines 788–805):
    `example_divisorPairing_15_mod_8`, `example_divisorPairing_35_mod_12`,
    `example_divisorPairing_105_mod_16`, `not_mem_invSymmetryPlus_16_proper_dvd_105`,
    `isCyclotomicFactor_16_necklaceRatFunc_105_cayley`.
  - Proposition (`\label{pro:equivalence_02}`, lines 809–884):
    `mahlerModHom_mahlerPsi_mem_invSymmetryMinus_tfae`,
    `hasDivisorPairing_iff_mem_invSymmetryMinus`,
    `exists_dvd_hasDivisorPairing_iff_mem_invSymmetryMinus`.
  - Corollaries (lines 886–928):
    `dvd_jordanTotient_two_of_mem_invSymmetryMinus`,
    `mem_invSymmetryMinus_iff_exists_prime_dvd_sub_or_add_one`.
-/

public section

namespace Papers.arxiv_2606_02324

open Polynomial
open scoped ArithmeticFunction.Moebius nonZeroDivisors


/-! ### Canonical Divisor-Pairing Predicate and Involution Equivalence -/

/-- A divisor pairing of $n$ with respect to a binary relation $P$ is a partition of `n.divisors`
into pairwise disjoint $2$-element subsets $\{a, b\}$ ($a \neq b$) satisfying $P(a, b)$. -/
def HasDivisorPairing (n : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∃ S : Finset (Finset ℕ),
    (S : Set (Finset ℕ)).PairwiseDisjoint id ∧
      S.biUnion id = n.divisors ∧
      ∀ s ∈ S, ∃ a b : ℕ, a ≠ b ∧ s = {a, b} ∧ P a b

/-- Definitional unfolding of `HasDivisorPairing`. -/
theorem HasDivisorPairing_def (n : ℕ) (P : ℕ → ℕ → Prop) :
    HasDivisorPairing n P =
      (∃ S : Finset (Finset ℕ),
        (S : Set (Finset ℕ)).PairwiseDisjoint id ∧
          S.biUnion id = n.divisors ∧
          ∀ s ∈ S, ∃ a b : ℕ, a ≠ b ∧ s = {a, b} ∧ P a b) := by rfl

/-- For any symmetric relation $P$, `HasDivisorPairing n P` holds if and only if there is a
fixed-point-free involution $\tau$ on `n.divisors` such that $P(a, \tau(a))$ for every
$a \in n.\mathrm{divisors}$. -/
theorem hasDivisorPairing_iff_exists_involution {n : ℕ} {P : ℕ → ℕ → Prop}
    (hPsym : ∀ a b, P a b → P b a) :
    HasDivisorPairing n P ↔
      ∃ τ : ℕ → ℕ, ∀ a ∈ n.divisors,
        τ a ∈ n.divisors ∧ τ (τ a) = a ∧ τ a ≠ a ∧ P a (τ a) := by
  classical
  constructor
  · rintro ⟨S, hdisj, hunion, hpairs⟩
    have huniq : ∀ a ∈ n.divisors, ∃! s, s ∈ S ∧ a ∈ s := by
      intro a ha
      rw [← hunion, Finset.mem_biUnion] at ha
      obtain ⟨s, hs, has⟩ := ha
      refine ⟨s, ⟨hs, has⟩, fun t ⟨ht, hat⟩ ↦ ?_⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj ht hs hne) hat has
    let pairOf : ℕ → Finset ℕ := fun a ↦
      if ha : a ∈ n.divisors then Classical.choose (huniq a ha) else ∅
    have hpairOf_eq : ∀ s ∈ S, ∀ c ∈ s, pairOf c = s := by
      intro s hs c hc
      have hc_div : c ∈ n.divisors := hunion ▸ Finset.mem_biUnion.mpr ⟨s, hs, hc⟩
      dsimp only [pairOf]
      rw [dite_eq_left hc_div]
      exact ((Classical.choose_spec (huniq c hc_div)).2 s ⟨hs, hc⟩).symm
    let swap : Finset ℕ → ℕ → ℕ := fun s a ↦
      if hs : s ∈ S then
        let x := Classical.choose (hpairs s hs)
        let y := Classical.choose (Classical.choose_spec (hpairs s hs))
        if a = x then y else x
      else a
    refine ⟨fun a ↦ swap (pairOf a) a, fun a ha ↦ ?_⟩
    have ha_ex := Classical.choose_spec (huniq a ha)
    let s := Classical.choose (huniq a ha)
    have hsS : s ∈ S := ha_ex.1.1
    have has : a ∈ s := ha_ex.1.2
    let x := Classical.choose (hpairs s hsS)
    have hxs := Classical.choose_spec (hpairs s hsS)
    let y := Classical.choose hxs
    have hys : x ≠ y ∧ s = {x, y} ∧ P x y := Classical.choose_spec hxs
    have hswap : ∀ c, swap s c = if c = x then y else x := fun c ↦ by
      dsimp only [swap]; rw [dite_eq_left hsS]
    have hdiv : ∀ c ∈ s, c ∈ n.divisors := fun c hc ↦
      hunion ▸ Finset.mem_biUnion.mpr ⟨s, hsS, hc⟩
    have hx_s : x ∈ s := by rw [hys.2.1]; simp
    have hy_s : y ∈ s := by rw [hys.2.1]; simp
    have has_xy : a = x ∨ a = y := by
      rw [hys.2.1, Finset.mem_insert, Finset.mem_singleton] at has; exact has
    dsimp only
    rcases has_xy with hax | hay
    · have h1 : swap (pairOf a) a = y := by
        rw [hax, hpairOf_eq s hsS x hx_s, hswap, ite_eq_left rfl]
      have h2 : swap (pairOf y) y = a := by
        rw [hax, hpairOf_eq s hsS y hy_s, hswap, ite_eq_right hys.1.symm]
      exact ⟨h1 ▸ hdiv y hy_s, by rw [h1, h2], h1 ▸ hax ▸ hys.1.symm, h1 ▸ hax ▸ hys.2.2⟩
    · have h1 : swap (pairOf a) a = x := by
        rw [hay, hpairOf_eq s hsS y hy_s, hswap, ite_eq_right hys.1.symm]
      have h2 : swap (pairOf x) x = a := by
        rw [hay, hpairOf_eq s hsS x hx_s, hswap, ite_eq_left rfl]
      exact ⟨h1 ▸ hdiv x hx_s, by rw [h1, h2], h1 ▸ hay ▸ hys.1, h1 ▸ hay ▸ hPsym x y hys.2.2⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨n.divisors.image (fun a ↦ ({a, τ a} : Finset ℕ)), ?_, ?_, ?_⟩
    · intro s hs t ht hne
      rw [Finset.mem_coe, Finset.mem_image] at hs ht
      obtain ⟨a, ha, rfl⟩ := hs
      obtain ⟨b, hb, rfl⟩ := ht
      refine Finset.disjoint_left.mpr fun c hca hcb ↦ hne ?_
      have hpair_eq : ∀ u ∈ n.divisors, c ∈ ({u, τ u} : Finset ℕ) →
          ({u, τ u} : Finset ℕ) = {c, τ c} := fun u hu hcu ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton] at hcu
        rcases hcu with rfl | rfl
        · rfl
        · rw [(hτ u hu).2.1, Finset.pair_comm]
      rw [hpair_eq a ha hca, hpair_eq b hb hcb]
    · ext c
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨s, hs, hcs⟩
        rw [Finset.mem_image] at hs
        obtain ⟨a, ha, rfl⟩ := hs
        change c ∈ ({a, τ a} : Finset ℕ) at hcs
        rw [Finset.mem_insert, Finset.mem_singleton] at hcs
        rcases hcs with rfl | rfl
        · exact ha
        · exact (hτ a ha).1
      · intro hc
        exact ⟨{c, τ c}, Finset.mem_image.mpr ⟨c, hc, rfl⟩, Finset.mem_insert_self c _⟩
    · intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨a, ha, rfl⟩ := hs
      exact ⟨a, τ a, (hτ a ha).2.2.1.symm, rfl, (hτ a ha).2.2.2⟩

/-- Partition-sum evaluation: given a family `S` of pairwise disjoint subsets whose union is
`n.divisors`, the divisor sum $\sum_{e \mid n} f(e)$ equals $\sum_{s \in S} \sum_{e \in s} f(e)$. -/
theorem sum_divisors_of_hasDivisorPairing {M : Type*} [AddCommMonoid M] {n : ℕ}
    {S : Finset (Finset ℕ)}
    (hdisj : (S : Set (Finset ℕ)).PairwiseDisjoint id)
    (hunion : S.biUnion id = n.divisors)
    (f : ℕ → M) :
    ∑ e ∈ n.divisors, f e = ∑ s ∈ S, ∑ e ∈ s, f e := by
  rw [← hunion, Finset.sum_biUnion hdisj]
  rfl

private lemma sum_pair_eq_add {M : Type*} [AddCommMonoid M] {a b : ℕ} (hne : a ≠ b) (f : ℕ → M) :
    ∑ e ∈ ({a, b} : Finset ℕ), f e = f a + f b :=
  Finset.sum_pair hne


/-! ### Involution Combinatorics on Disjoint Finsets -/

private lemma exists_involution_between_eq_card {A B : Finset ℕ} (hdisj : Disjoint A B)
    (hcard : A.card = B.card) :
    ∃ τ : ℕ → ℕ,
      (∀ a ∈ A, τ a ∈ B ∧ τ (τ a) = a) ∧ (∀ b ∈ B, τ b ∈ A ∧ τ (τ b) = b) := by
  classical
  let e : A ≃ B := Finset.equivOfCardEq hcard
  let τ : ℕ → ℕ := fun x ↦
    if hx : x ∈ A then (e ⟨x, hx⟩ : ℕ)
    else if hy : x ∈ B then (e.symm ⟨x, hy⟩ : ℕ)
    else x
  refine ⟨τ, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hτa : τ a = (e ⟨a, ha⟩ : ℕ) := by dsimp only [τ]; rw [dite_eq_left ha]
    have hmemB : (e ⟨a, ha⟩ : ℕ) ∈ B := (e ⟨a, ha⟩).2
    have hnotA : (e ⟨a, ha⟩ : ℕ) ∉ A := Finset.disjoint_right.mp hdisj hmemB
    refine ⟨hτa ▸ hmemB, ?_⟩
    rw [hτa]
    dsimp only [τ]
    rw [dite_eq_right hnotA, dite_eq_left hmemB]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨a, ha⟩)
  · have hnotA : b ∉ A := Finset.disjoint_right.mp hdisj hb
    have hτb : τ b = (e.symm ⟨b, hb⟩ : ℕ) := by
      dsimp only [τ]; rw [dite_eq_right hnotA, dite_eq_left hb]
    have hmemA : (e.symm ⟨b, hb⟩ : ℕ) ∈ A := (e.symm ⟨b, hb⟩).2
    refine ⟨hτb ▸ hmemA, ?_⟩
    rw [hτb]
    dsimp only [τ]
    rw [dite_eq_left hmemA]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)

private lemma exists_involution_of_even_card {S : Finset ℕ} (heven : Even S.card) :
    ∃ τ : ℕ → ℕ, ∀ a ∈ S, τ a ∈ S ∧ τ (τ a) = a ∧ τ a ≠ a := by
  classical
  obtain ⟨k, hk⟩ := heven
  obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (by omega : k ≤ S.card)
  have hBcard : (S \ A).card = k := by
    have := Finset.card_sdiff_add_card_eq_card hAS; omega
  obtain ⟨τ, hτA, hτB⟩ :=
    exists_involution_between_eq_card Finset.disjoint_sdiff (hAcard.trans hBcard.symm)
  refine ⟨τ, fun a ha ↦ ?_⟩
  by_cases haA : a ∈ A
  · obtain ⟨hb, hinv⟩ := hτA a haA
    exact ⟨Finset.sdiff_subset hb, hinv,
      fun heq ↦ Finset.disjoint_left.mp Finset.disjoint_sdiff haA (heq ▸ hb)⟩
  · have haB : a ∈ S \ A := Finset.mem_sdiff.mpr ⟨ha, haA⟩
    obtain ⟨hb, hinv⟩ := hτB a haB
    exact ⟨hAS hb, hinv, fun heq ↦ Finset.disjoint_right.mp Finset.disjoint_sdiff haB (heq ▸ hb)⟩

private lemma exists_involution_four_sets {A₁ B₁ A₂ B₂ : Finset ℕ}
    (h12 : Disjoint (A₁ ∪ B₁) (A₂ ∪ B₂))
    (hA₁B₁ : Disjoint A₁ B₁) (hA₂B₂ : Disjoint A₂ B₂)
    (hbal : (A₁.card : ℤ) - (B₁.card : ℤ) = (A₂.card : ℤ) - (B₂.card : ℤ)) :
    ∃ τ : ℕ → ℕ,
      (∀ x ∈ A₁ ∪ B₁ ∪ (A₂ ∪ B₂), τ x ∈ A₁ ∪ B₁ ∪ (A₂ ∪ B₂) ∧ τ (τ x) = x ∧ τ x ≠ x) ∧
      (∀ x ∈ A₁, τ x ∈ B₁ ∨ τ x ∈ A₂) ∧ (∀ x ∈ B₁, τ x ∈ A₁ ∨ τ x ∈ B₂) ∧
      (∀ x ∈ A₂, τ x ∈ B₂ ∨ τ x ∈ A₁) ∧ (∀ x ∈ B₂, τ x ∈ A₂ ∨ τ x ∈ B₁) := by
  classical
  have hbal_le : ∀ {X₁ Y₁ X₂ Y₂ : Finset ℕ},
      Disjoint (X₁ ∪ Y₁) (X₂ ∪ Y₂) → Disjoint X₁ Y₁ → Disjoint X₂ Y₂ →
      X₂.card ≤ X₁.card → (X₁.card : ℤ) - (Y₁.card : ℤ) = (X₂.card : ℤ) - (Y₂.card : ℤ) →
      ∃ τ : ℕ → ℕ,
        (∀ x ∈ X₁ ∪ Y₁ ∪ (X₂ ∪ Y₂), τ x ∈ X₁ ∪ Y₁ ∪ (X₂ ∪ Y₂) ∧ τ (τ x) = x ∧ τ x ≠ x) ∧
        (∀ x ∈ X₁, τ x ∈ Y₁ ∨ τ x ∈ X₂) ∧ (∀ x ∈ Y₁, τ x ∈ X₁ ∨ τ x ∈ Y₂) ∧
        (∀ x ∈ X₂, τ x ∈ Y₂ ∨ τ x ∈ X₁) ∧ (∀ x ∈ Y₂, τ x ∈ X₂ ∨ τ x ∈ Y₁) := by
    intro X₁ Y₁ X₂ Y₂ hd12 hd1 hd2 hXle hEq
    have hYle : Y₂.card ≤ Y₁.card := by omega
    obtain ⟨X₁', hX₁'sub, hX₁'card⟩ := Finset.exists_subset_card_eq hXle
    obtain ⟨Y₁', hY₁'sub, hY₁'card⟩ := Finset.exists_subset_card_eq hYle
    have hrem_eq : (X₁ \ X₁').card = (Y₁ \ Y₁').card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hX₁'sub
      have h2 := Finset.card_sdiff_add_card_eq_card hY₁'sub
      omega
    have hd_X₁'X₂ : Disjoint X₁' X₂ :=
      (hd12.mono_left (hX₁'sub.trans Finset.subset_union_left)).mono_right Finset.subset_union_left
    have hd_Y₁'Y₂ : Disjoint Y₁' Y₂ :=
      (hd12.mono_left (hY₁'sub.trans Finset.subset_union_right)).mono_right
        Finset.subset_union_right
    have hd_rem : Disjoint (X₁ \ X₁') (Y₁ \ Y₁') :=
      (hd1.mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset
    obtain ⟨τ₁, hτ₁a, hτ₁b⟩ := exists_involution_between_eq_card hd_X₁'X₂ hX₁'card
    obtain ⟨τ₂, hτ₂a, hτ₂b⟩ := exists_involution_between_eq_card hd_Y₁'Y₂ hY₁'card
    obtain ⟨τ₃, hτ₃a, hτ₃b⟩ := exists_involution_between_eq_card hd_rem hrem_eq
    let τ : ℕ → ℕ := fun x ↦
      if x ∈ X₁' ∪ X₂ then τ₁ x else if x ∈ Y₁' ∪ Y₂ then τ₂ x else τ₃ x
    have h1_act : ∀ x ∈ X₁' ∪ X₂, τ x = τ₁ x := fun x hx ↦ by dsimp only [τ]; rw [ite_eq_left hx]
    have h2_act : ∀ x ∈ Y₁' ∪ Y₂, τ x = τ₂ x := fun x hx ↦ by
      have hnot : x ∉ X₁' ∪ X₂ := fun h1 ↦ by
        rcases Finset.mem_union.mp h1 with h | h <;> rcases Finset.mem_union.mp hx with g | g
        · exact Finset.disjoint_left.mp hd1 (hX₁'sub h) (hY₁'sub g)
        · exact Finset.disjoint_left.mp hd12 (Finset.mem_union_left _ (hX₁'sub h))
            (Finset.mem_union_right _ g)
        · exact Finset.disjoint_left.mp hd12 (Finset.mem_union_right _ (hY₁'sub g))
            (Finset.mem_union_left _ h)
        · exact Finset.disjoint_left.mp hd2 h g
      dsimp only [τ]; rw [ite_eq_right hnot, ite_eq_left hx]
    have h3_act : ∀ x ∈ (X₁ \ X₁') ∪ (Y₁ \ Y₁'), τ x = τ₃ x := fun x hx ↦ by
      have hnot1 : x ∉ X₁' ∪ X₂ := fun h1 ↦ by
        rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_union.mp h1 with g | g
        · exact (Finset.mem_sdiff.mp h).2 g
        · exact Finset.disjoint_left.mp hd12 (Finset.mem_union_left _ (Finset.sdiff_subset h))
            (Finset.mem_union_left _ g)
        · exact Finset.disjoint_left.mp hd1 (hX₁'sub g) (Finset.sdiff_subset h)
        · exact Finset.disjoint_left.mp hd12 (Finset.mem_union_right _ (Finset.sdiff_subset h))
            (Finset.mem_union_left _ g)
      have hnot2 : x ∉ Y₁' ∪ Y₂ := fun h2 ↦ by
        rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_union.mp h2 with g | g
        · exact Finset.disjoint_left.mp hd1 (Finset.sdiff_subset h) (hY₁'sub g)
        · exact Finset.disjoint_left.mp hd12 (Finset.mem_union_left _ (Finset.sdiff_subset h))
            (Finset.mem_union_right _ g)
        · exact (Finset.mem_sdiff.mp h).2 g
        · exact Finset.disjoint_left.mp hd12 (Finset.mem_union_right _ (Finset.sdiff_subset h))
            (Finset.mem_union_right _ g)
      dsimp only [τ]; rw [ite_eq_right hnot1, ite_eq_right hnot2]
    refine ⟨τ, fun x hx ↦ ?_, ?_, ?_, ?_, ?_⟩
    · have hmem : x ∈ X₁' ∨ x ∈ X₂ ∨ x ∈ Y₁' ∨ x ∈ Y₂ ∨ x ∈ X₁ \ X₁' ∨ x ∈ Y₁ \ Y₁' := by
        simp only [Finset.mem_union] at hx
        rcases hx with (hx1 | hy1) | (hx2 | hy2)
        · by_cases h' : x ∈ X₁'
          · exact Or.inl h'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hx1, h'⟩)))))
        · by_cases h' : x ∈ Y₁'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hy1, h'⟩)))))
        · exact Or.inr (Or.inl hx2)
        · exact Or.inr (Or.inr (Or.inr (Or.inl hy2)))
      rcases hmem with h | h | h | h | h | h
      · have hτx := h1_act x (Finset.mem_union_left _ h)
        obtain ⟨hb, hinv⟩ := hτ₁a x h
        exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (hτx ▸ hb)),
          by rw [hτx, h1_act _ (Finset.mem_union_right _ hb), hinv],
          fun heq ↦ Finset.disjoint_left.mp hd_X₁'X₂ h (heq ▸ hτx ▸ hb)⟩
      · have hτx := h1_act x (Finset.mem_union_right _ h)
        obtain ⟨hb, hinv⟩ := hτ₁b x h
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (hX₁'sub (hτx ▸ hb))),
          by rw [hτx, h1_act _ (Finset.mem_union_left _ hb), hinv],
          fun heq ↦ Finset.disjoint_right.mp hd_X₁'X₂ h (heq ▸ hτx ▸ hb)⟩
      · have hτx := h2_act x (Finset.mem_union_left _ h)
        obtain ⟨hb, hinv⟩ := hτ₂a x h
        exact ⟨Finset.mem_union_right _ (Finset.mem_union_right _ (hτx ▸ hb)),
          by rw [hτx, h2_act _ (Finset.mem_union_right _ hb), hinv],
          fun heq ↦ Finset.disjoint_left.mp hd_Y₁'Y₂ h (heq ▸ hτx ▸ hb)⟩
      · have hτx := h2_act x (Finset.mem_union_right _ h)
        obtain ⟨hb, hinv⟩ := hτ₂b x h
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (hY₁'sub (hτx ▸ hb))),
          by rw [hτx, h2_act _ (Finset.mem_union_left _ hb), hinv],
          fun heq ↦ Finset.disjoint_right.mp hd_Y₁'Y₂ h (heq ▸ hτx ▸ hb)⟩
      · have hτx := h3_act x (Finset.mem_union_left _ h)
        obtain ⟨hb, hinv⟩ := hτ₃a x h
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.sdiff_subset (hτx ▸ hb))),
          by rw [hτx, h3_act _ (Finset.mem_union_right _ hb), hinv],
          fun heq ↦ Finset.disjoint_left.mp hd_rem h (heq ▸ hτx ▸ hb)⟩
      · have hτx := h3_act x (Finset.mem_union_right _ h)
        obtain ⟨hb, hinv⟩ := hτ₃b x h
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.sdiff_subset (hτx ▸ hb))),
          by rw [hτx, h3_act _ (Finset.mem_union_left _ hb), hinv],
          fun heq ↦ Finset.disjoint_right.mp hd_rem h (heq ▸ hτx ▸ hb)⟩
    · intro x hx
      by_cases h' : x ∈ X₁'
      · exact Or.inr (h1_act x (Finset.mem_union_left _ h') ▸ (hτ₁a x h').1)
      · exact Or.inl (Finset.sdiff_subset
          (h3_act x (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h'⟩)) ▸
            (hτ₃a x (Finset.mem_sdiff.mpr ⟨hx, h'⟩)).1))
    · intro x hx
      by_cases h' : x ∈ Y₁'
      · exact Or.inr (h2_act x (Finset.mem_union_left _ h') ▸ (hτ₂a x h').1)
      · exact Or.inl (Finset.sdiff_subset
          (h3_act x (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h'⟩)) ▸
            (hτ₃b x (Finset.mem_sdiff.mpr ⟨hx, h'⟩)).1))
    · exact fun x hx ↦ Or.inr (hX₁'sub (h1_act x (Finset.mem_union_right _ hx) ▸ (hτ₁b x hx).1))
    · exact fun x hx ↦ Or.inr (hY₁'sub (h2_act x (Finset.mem_union_right _ hx) ▸ (hτ₂b x hx).1))
  rcases le_total A₂.card A₁.card with hle | hle
  · exact hbal_le h12 hA₁B₁ hA₂B₂ hle hbal
  · obtain ⟨τ, hall, hA₂, hB₂, hA₁, hB₁⟩ := hbal_le h12.symm hA₂B₂ hA₁B₁ hle hbal.symm
    exact ⟨τ, fun x hx ↦ by
      simpa [Finset.union_comm] using hall x (by simpa [Finset.union_comm] using hx),
      hA₁, hB₁, hA₂, hB₂⟩

private lemma exists_divisors_involution_by_zmod_orbit {n d : ℕ} [NeZero d]
    (P : ℕ → ℕ → Prop)
    (hself : ∀ r : ZMod d, r = -r →
      ∃ τ : ℕ → ℕ, ∀ a ∈ n.divisors, (a : ZMod d) = r →
        τ a ∈ n.divisors ∧ (τ a : ZMod d) = r ∧ τ (τ a) = a ∧ τ a ≠ a ∧ P a (τ a))
    (hpair : ∀ r : ZMod d, r ≠ -r →
      ∃ τ : ℕ → ℕ, ∀ a ∈ n.divisors, ((a : ZMod d) = r ∨ (a : ZMod d) = -r) →
        τ a ∈ n.divisors ∧ ((τ a : ZMod d) = r ∨ (τ a : ZMod d) = -r) ∧
          τ (τ a) = a ∧ τ a ≠ a ∧ P a (τ a)) :
    ∃ τ : ℕ → ℕ, ∀ a ∈ n.divisors, τ a ∈ n.divisors ∧ τ (τ a) = a ∧ τ a ≠ a ∧ P a (τ a) := by
  classical
  let canon : ZMod d → ZMod d := fun r ↦ if r.val ≤ (-r).val then r else -r
  have hcanon_eq : ∀ r : ZMod d, canon r = r ∨ canon r = -r := fun r ↦ by
    dsimp only [canon]; split_ifs <;> simp
  have hcanon_neg : ∀ r : ZMod d, canon (-r) = canon r := fun r ↦ by
    dsimp only [canon]
    rw [neg_neg]
    by_cases h1 : (-r).val ≤ r.val
    · by_cases h2 : r.val ≤ (-r).val
      · have heq : r = -r := ZMod.val_injective d (le_antisymm h2 h1)
        rw [ite_eq_left h1, ite_eq_left h2, ← heq]
      · rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1, ite_eq_left (by omega : r.val ≤ (-r).val)]
  have hcanon_idem : ∀ r : ZMod d, canon (canon r) = canon r := fun r ↦ by
    rcases hcanon_eq r with h | h
    · rw [h]; exact h
    · rw [h, hcanon_neg, h]
  let selfMap : ZMod d → ℕ → ℕ := fun r ↦
    if hr : r = -r then Classical.choose (hself r hr) else id
  let pairMap : ZMod d → ℕ → ℕ := fun c ↦
    if hc : c ≠ -c then Classical.choose (hpair c hc) else id
  let τ : ℕ → ℕ := fun a ↦
    let r : ZMod d := (a : ZMod d)
    if r = -r then selfMap r a else pairMap (canon r) a
  refine ⟨τ, fun a ha ↦ ?_⟩
  set r : ZMod d := (a : ZMod d)
  by_cases hr : r = -r
  · have hτ_on : ∀ x : ℕ, ((x : ℕ) : ZMod d) = r → τ x = Classical.choose (hself r hr) x := by
      intro x hx
      dsimp only [τ, selfMap]
      rw [hx, ite_eq_left hr, dite_eq_left hr]
    obtain ⟨hb_div, hbr, hinv, hne, hP⟩ := Classical.choose_spec (hself r hr) a ha rfl
    have hτa : τ a = Classical.choose (hself r hr) a := hτ_on a rfl
    exact ⟨hτa ▸ hb_div, by rw [hτa, hτ_on _ hbr, hinv], hτa ▸ hne, hτa ▸ hP⟩
  · have hc : canon r ≠ -canon r := by
      rcases hcanon_eq r with h | h
      · rw [h]; exact hr
      · rw [h, neg_neg]; exact Ne.symm hr
    have hτ_on : ∀ x : ℕ, ((x : ℕ) : ZMod d) = canon r ∨ ((x : ℕ) : ZMod d) = -canon r →
        τ x = Classical.choose (hpair (canon r) hc) x := by
      intro x hx
      have hxr : ((x : ℕ) : ZMod d) ≠ -((x : ℕ) : ZMod d) := by
        rcases hx with h | h
        · rw [h]; exact hc
        · rw [h, neg_neg]; exact Ne.symm hc
      have hcx : canon ((x : ℕ) : ZMod d) = canon r := by
        rcases hx with h | h
        · rw [h, hcanon_idem]
        · rw [h, hcanon_neg, hcanon_idem]
      dsimp only [τ, pairMap]
      rw [ite_eq_right hxr, hcx, dite_eq_left hc]
    have hr_or : r = canon r ∨ r = -canon r := by
      rcases hcanon_eq r with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    have hτa : τ a = Classical.choose (hpair (canon r) hc) a := hτ_on a hr_or
    obtain ⟨hb_div, hbr, hinv, hne, hP⟩ := Classical.choose_spec (hpair (canon r) hc) a ha hr_or
    exact ⟨hτa ▸ hb_div, by rw [hτa, hτ_on _ hbr, hinv], hτa ▸ hne, hτa ▸ hP⟩


/-! ### Squarefree Divisor Helpers and Modular Fiber Coefficients -/

private lemma moebius_eq_one_or_neg_one_of_mem_divisors {n a : ℕ} (hsq : Squarefree n)
    (ha : a ∈ n.divisors) : μ a = 1 ∨ μ a = -1 :=
  ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr
      (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)))

private lemma mahlerPsi_eq_mul_div_of_dvd {n N : ℕ} (hsq : Squarefree n) (hN : N ∣ n) :
    mahlerPsi n = mahlerPsi N * mahlerPsi (n / N) := by
  have hcop : Nat.Coprime N (n / N) := by
    refine Nat.coprime_of_dvd' fun p hp hpN hpdiv ↦ ?_
    exact (hp.not_isUnit (hsq p (by
      calc p * p ∣ N * (n / N) := mul_dvd_mul hpN hpdiv
        _ = n := Nat.mul_div_cancel' hN))).elim
  conv_lhs => rw [← Nat.mul_div_cancel' hN]
  exact mahlerPsi_mul_of_coprime hcop

private lemma mahlerModHom_mahlerPsi_eq_sum_divisors (d n : ℕ) :
    mahlerModHom d (mahlerPsi n) =
      ∑ a ∈ n.divisors, MonoidAlgebra.single ((a : ℤ) : ZMod d) (μ a) := by
  rw [mahlerPsi_eq_sum_divisors, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [dite_eq_left (Nat.pos_of_mem_divisors ha), mahlerModHom_single]

private lemma coeff_mahlerModHom_mahlerPsi_eq_card_sub {d n : ℕ} (hsq : Squarefree n)
    (r : ZMod d) :
    (mahlerModHom d (mahlerPsi n)).coeff r =
      ((n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = 1).card : ℤ) -
        ((n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = -1).card : ℤ) := by
  classical
  rw [mahlerModHom_mahlerPsi_eq_sum_divisors, coeff_finset_sum]
  have hterm : ∑ a ∈ n.divisors, (MonoidAlgebra.single ((a : ℤ) : ZMod d) (μ a)).coeff r =
      ∑ a ∈ n.divisors.filter (fun a : ℕ ↦ (a : ZMod d) = r), μ a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Int.cast_natCast]
    change (Finsupp.single ((a : ℕ) : ZMod d) (μ a)) r = _
    by_cases h : ((a : ℕ) : ZMod d) = r <;> simp [h]
  rw [hterm]
  have hpart : n.divisors.filter (fun a : ℕ ↦ (a : ZMod d) = r) =
      (n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = 1) ∪
        (n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = -1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨ha, hr⟩
      rcases moebius_eq_one_or_neg_one_of_mem_divisors hsq ha with h1 | h1
      · exact Or.inl ⟨ha, hr, h1⟩
      · exact Or.inr ⟨ha, hr, h1⟩
    · rintro (⟨ha, hr, _⟩ | ⟨ha, hr, _⟩) <;> exact ⟨ha, hr⟩
  have hdisj : Disjoint (n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = 1)
      (n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = -1) :=
    Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      have hm1 := (Finset.mem_filter.mp h1).2.2
      have hm2 := (Finset.mem_filter.mp h2).2.2
      omega
  rw [hpart, Finset.sum_union hdisj]
  have h1 : ∑ a ∈ n.divisors.filter (fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = 1), μ a =
      ((n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = 1).card : ℤ) := by
    calc ∑ a ∈ n.divisors.filter (fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = 1), μ a
        = ∑ _a ∈ n.divisors.filter (fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = 1), (1 : ℤ) :=
          Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2.2
      _ = _ := by simp
  have h2 : ∑ a ∈ n.divisors.filter (fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = -1), μ a =
      -((n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = -1).card : ℤ) := by
    calc ∑ a ∈ n.divisors.filter (fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = -1), μ a
        = ∑ _a ∈ n.divisors.filter (fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = -1), (-1 : ℤ) :=
          Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2.2
      _ = _ := by simp
  rw [h1, h2, sub_eq_add_neg]

private lemma squarefree_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : Nat.Coprime a b) : Squarefree (a * b) :=
  (Nat.squarefree_mul hcop).mpr ⟨ha, hb⟩

private lemma coeff_one_zmod {d : ℕ} (r : ZMod d) :
    (1 : MonoidAlgebra ℤ (ZMod d)).coeff r = if (1 : ZMod d) = r then 1 else 0 := by
  rw [MonoidAlgebra.one_def]
  change (Finsupp.single (1 : ZMod d) (1 : ℤ)) r = _
  by_cases h : (1 : ZMod d) = r <;> simp [h]


/-! ### Divisor-Pairing Characterization of $\phi_d(\psi_n) = 0$ -/

/-- For squarefree $n > 1$ and $d > 1$, the following are equivalent:
1. the divisors of $n$ can be paired with $\mu(a) + \mu(b) = 0$ and $a \equiv b \pmod d$;
2. the divisors of some divisor $N \mid n$ ($N > 1$) admit such a pairing;
3. $\phi_d(\psi_n) = 0$ in $\mathbb{Z}[(\mathbb{Z}/d\mathbb{Z})^\circ]$. -/
theorem mahlerModHom_mahlerPsi_eq_zero_tfae {n d : ℕ} (hsq : Squarefree n)
    (hn : 1 < n) (hd : 1 < d) :
    List.TFAE [
      HasDivisorPairing n (fun a b ↦ μ a + μ b = 0 ∧ a ≡ b [MOD d]),
      ∃ N : ℕ, N ∣ n ∧ 1 < N ∧ HasDivisorPairing N (fun a b ↦ μ a + μ b = 0 ∧ a ≡ b [MOD d]),
      mahlerModHom d (mahlerPsi n) = 0
    ] := by
  have : NeZero d := ⟨(lt_trans zero_lt_one hd).ne'⟩
  tfae_have 1 → 2 := fun h ↦ ⟨n, dvd_rfl, hn, h⟩
  tfae_have 2 → 3 := by
    rintro ⟨N, hNdvd, _, S, hdisj, hunion, hpairs⟩
    have hN0 : mahlerModHom d (mahlerPsi N) = 0 := by
      rw [mahlerModHom_mahlerPsi_eq_sum_divisors,
        sum_divisors_of_hasDivisorPairing hdisj hunion]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      obtain ⟨a, b, hne, rfl, hmu, hmod⟩ := hpairs s hs
      rw [sum_pair_eq_add hne]
      have hcast : ((a : ℤ) : ZMod d) = ((b : ℤ) : ZMod d) := by
        rw [Int.cast_natCast, Int.cast_natCast]
        exact (ZMod.natCast_eq_natCast_iff a b d).mpr hmod
      rw [hcast, ← MonoidAlgebra.single_add, hmu, MonoidAlgebra.single_zero]
    rw [mahlerPsi_eq_mul_div_of_dvd hsq hNdvd, map_mul, hN0, zero_mul]
  tfae_have 3 → 1 := by
    intro h0
    classical
    rw [hasDivisorPairing_iff_exists_involution (fun a b ⟨h1, h2⟩ ↦ ⟨by omega, h2.symm⟩)]
    let Sp : ZMod d → Finset ℕ := fun r ↦ n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = 1
    let Sm : ZMod d → Finset ℕ := fun r ↦ n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = -1
    have hcard_eq : ∀ r : ZMod d, (Sp r).card = (Sm r).card := fun r ↦ by
      have hc := congrArg (fun x : MonoidAlgebra ℤ (ZMod d) ↦ x.coeff r) h0
      rw [coeff_mahlerModHom_mahlerPsi_eq_card_sub hsq r] at hc
      change ((Sp r).card : ℤ) - ((Sm r).card : ℤ) = 0 at hc
      omega
    have hdisj_pm : ∀ r : ZMod d, Disjoint (Sp r) (Sm r) := fun r ↦
      Finset.disjoint_left.mpr fun a h1 h2 ↦ by
        have hm1 := (Finset.mem_filter.mp h1).2.2
        have hm2 := (Finset.mem_filter.mp h2).2.2
        omega
    let τr : ZMod d → ℕ → ℕ := fun r ↦
      Classical.choose (exists_involution_between_eq_card (hdisj_pm r) (hcard_eq r))
    have hτr_spec : ∀ r, (∀ a ∈ Sp r, τr r a ∈ Sm r ∧ τr r (τr r a) = a) ∧
        (∀ b ∈ Sm r, τr r b ∈ Sp r ∧ τr r (τr r b) = b) := fun r ↦
      Classical.choose_spec (exists_involution_between_eq_card (hdisj_pm r) (hcard_eq r))
    refine ⟨fun a ↦ τr (a : ZMod d) a, fun a ha ↦ ?_⟩
    set r : ZMod d := (a : ZMod d)
    rcases moebius_eq_one_or_neg_one_of_mem_divisors hsq ha with hmu | hmu
    · obtain ⟨hb, hinv⟩ := (hτr_spec r).1 a (Finset.mem_filter.mpr ⟨ha, rfl, hmu⟩)
      obtain ⟨hb_div, hbr, hbmu⟩ := Finset.mem_filter.mp hb
      refine ⟨hb_div, by dsimp only; rw [hbr, hinv],
        fun heq ↦ by dsimp only at heq; rw [heq] at hbmu; omega,
        by dsimp only; rw [hmu, hbmu]; ring, (ZMod.natCast_eq_natCast_iff a (τr r a) d).mp hbr.symm⟩
    · obtain ⟨hb, hinv⟩ := (hτr_spec r).2 a (Finset.mem_filter.mpr ⟨ha, rfl, hmu⟩)
      obtain ⟨hb_div, hbr, hbmu⟩ := Finset.mem_filter.mp hb
      refine ⟨hb_div, by dsimp only; rw [hbr, hinv],
        fun heq ↦ by dsimp only at heq; rw [heq] at hbmu; omega,
        by dsimp only; rw [hmu, hbmu]; ring, (ZMod.natCast_eq_natCast_iff a (τr r a) d).mp hbr.symm⟩
  tfae_finish

/-- Equivalence between modular vanishing $\phi_d(\psi_n) = 0$ and pairing divisors of $n$ with
opposite Möbius signs and equal residues modulo $d$. -/
theorem hasDivisorPairing_iff_mahlerModHom_mahlerPsi_eq_zero {n d : ℕ} (hsq : Squarefree n)
    (hn : 1 < n) (hd : 1 < d) :
    HasDivisorPairing n (fun a b ↦ μ a + μ b = 0 ∧ a ≡ b [MOD d]) ↔
      mahlerModHom d (mahlerPsi n) = 0 :=
  (mahlerModHom_mahlerPsi_eq_zero_tfae hsq hn hd).out 1 3

/-- Equivalence between modular vanishing $\phi_d(\psi_n) = 0$ and pairing divisors of some
$N \mid n$ ($N > 1$) with opposite Möbius signs and equal residues modulo $d$. -/
theorem exists_dvd_hasDivisorPairing_iff_mahlerModHom_mahlerPsi_eq_zero {n d : ℕ}
    (hsq : Squarefree n) (hn : 1 < n) (hd : 1 < d) :
    (∃ N : ℕ, N ∣ n ∧ 1 < N ∧ HasDivisorPairing N (fun a b ↦ μ a + μ b = 0 ∧ a ≡ b [MOD d])) ↔
      mahlerModHom d (mahlerPsi n) = 0 :=
  (mahlerModHom_mahlerPsi_eq_zero_tfae hsq hn hd).out 2 3


/-! ### Divisor-Pairing Characterization for $\langle [1] + [-1] \rangle$ and Euler's Totient -/

private lemma exists_involution_invSymmetryPlus {n d : ℕ} (hsq : Squarefree n)
    (hd_pos : 0 < d)
    (hmem : mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryPlus}) :
    HasDivisorPairing n (fun a b ↦ ((d : ℤ) ∣ μ a * (a : ℤ) + μ b * (b : ℤ))) := by
  have : NeZero d := ⟨hd_pos.ne'⟩
  classical
  obtain ⟨hpair, heven⟩ := (mahlerModHom_mem_span_invSymmetryPlus_iff hd_pos (mahlerPsi n)).mp hmem
  rw [hasDivisorPairing_iff_exists_involution (fun a b h ↦ by rwa [add_comm])]
  let Sr : ZMod d → Finset ℕ := fun r ↦ n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r
  let Sp : ZMod d → Finset ℕ := fun r ↦ n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = 1
  let Sm : ZMod d → Finset ℕ := fun r ↦ n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = -1
  have hSr_union : ∀ r, Sr r = Sp r ∪ Sm r := fun r ↦ by
    ext a; simp only [Sr, Sp, Sm, Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨ha, hr⟩ ↦ (moebius_eq_one_or_neg_one_of_mem_divisors hsq ha).imp
      (fun h ↦ ⟨ha, hr, h⟩) (fun h ↦ ⟨ha, hr, h⟩),
      fun h ↦ by rcases h with ⟨ha, hr, _⟩ | ⟨ha, hr, _⟩ <;> exact ⟨ha, hr⟩⟩
  have hdisj_pm : ∀ r, Disjoint (Sp r) (Sm r) := fun r ↦
    Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      have hm1 := (Finset.mem_filter.mp h1).2.2
      have hm2 := (Finset.mem_filter.mp h2).2.2
      omega
  refine exists_divisors_involution_by_zmod_orbit (n := n) (d := d)
    (fun a b ↦ ((d : ℤ) ∣ μ a * (a : ℤ) + μ b * (b : ℤ))) ?_ ?_
  · intro r hr
    have hev : Even (Sr r).card := by
      obtain ⟨k, hk⟩ := heven r hr
      rw [coeff_mahlerModHom_mahlerPsi_eq_card_sub hsq r] at hk
      have hcard : (Sr r).card = (Sp r).card + (Sm r).card := by
        rw [hSr_union r, Finset.card_union_of_disjoint (hdisj_pm r)]
      change ((Sp r).card : ℤ) - ((Sm r).card : ℤ) = k + k at hk
      exact ⟨((Sm r).card + k).toNat, by omega⟩
    obtain ⟨τ, hτ⟩ := exists_involution_of_even_card hev
    refine ⟨τ, fun a ha har ↦ ?_⟩
    obtain ⟨hbSr, hinv, hne⟩ := hτ a (Finset.mem_filter.mpr ⟨ha, har⟩)
    obtain ⟨hb_div, hbr⟩ := Finset.mem_filter.mp hbSr
    refine ⟨hb_div, hbr, hinv, hne, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hrneg : r + r = 0 := by calc r + r = r + -r := by nth_rw 2 [hr]
      _ = 0 := add_neg_cancel r
    have hnrneg : -r + -r = 0 := by rw [← hr]; exact hrneg
    rcases moebius_eq_one_or_neg_one_of_mem_divisors hsq ha with hma | hma <;>
      rcases moebius_eq_one_or_neg_one_of_mem_divisors hsq hb_div with hmb | hmb <;>
      simp [hma, hmb, har, hbr, hrneg, hnrneg]
  · intro r hr
    have hdisj12 : Disjoint (Sp r ∪ Sm r) (Sp (-r) ∪ Sm (-r)) := by
      rw [← hSr_union r, ← hSr_union (-r)]
      exact Finset.disjoint_left.mpr fun a h1 h2 ↦
        hr ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hbal : ((Sp r).card : ℤ) - ((Sm r).card : ℤ) =
        ((Sp (-r)).card : ℤ) - ((Sm (-r)).card : ℤ) := by
      have h := hpair r hr
      rw [coeff_mahlerModHom_mahlerPsi_eq_card_sub hsq r,
        coeff_mahlerModHom_mahlerPsi_eq_card_sub hsq (-r)] at h
      exact h
    obtain ⟨τ, hall, h1, h2, h3, h4⟩ :=
      exists_involution_four_sets hdisj12 (hdisj_pm r) (hdisj_pm (-r)) hbal
    refine ⟨τ, fun a ha har ↦ ?_⟩
    have ha_mem : a ∈ Sp r ∪ Sm r ∪ (Sp (-r) ∪ Sm (-r)) := by
      rw [← hSr_union r, ← hSr_union (-r), Finset.mem_union]
      exact har.imp (fun h ↦ Finset.mem_filter.mpr ⟨ha, h⟩) (fun h ↦ Finset.mem_filter.mpr ⟨ha, h⟩)
    obtain ⟨hb_mem, hinv, hne⟩ := hall a ha_mem
    have hb_sr : τ a ∈ Sr r ∪ Sr (-r) := by rwa [hSr_union r, hSr_union (-r)]
    obtain ⟨hb_div, hbr⟩ : τ a ∈ n.divisors ∧ ((τ a : ZMod d) = r ∨ (τ a : ZMod d) = -r) := by
      rcases Finset.mem_union.mp hb_sr with h | h
      · exact ⟨(Finset.mem_filter.mp h).1, Or.inl (Finset.mem_filter.mp h).2⟩
      · exact ⟨(Finset.mem_filter.mp h).1, Or.inr (Finset.mem_filter.mp h).2⟩
    refine ⟨hb_div, hbr, hinv, hne, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases har with hr1 | hr2 <;>
      rcases moebius_eq_one_or_neg_one_of_mem_divisors hsq ha with hmu | hmu
    · rcases h1 a (Finset.mem_filter.mpr ⟨ha, hr1, hmu⟩) with hb | hb <;>
        obtain ⟨_, hbr', hbmu⟩ := Finset.mem_filter.mp hb <;> simp [hr1, hmu, hbr', hbmu]
    · rcases h2 a (Finset.mem_filter.mpr ⟨ha, hr1, hmu⟩) with hb | hb <;>
        obtain ⟨_, hbr', hbmu⟩ := Finset.mem_filter.mp hb <;> simp [hr1, hmu, hbr', hbmu]
    · rcases h3 a (Finset.mem_filter.mpr ⟨ha, hr2, hmu⟩) with hb | hb <;>
        obtain ⟨_, hbr', hbmu⟩ := Finset.mem_filter.mp hb <;> simp [hr2, hmu, hbr', hbmu]
    · rcases h4 a (Finset.mem_filter.mpr ⟨ha, hr2, hmu⟩) with hb | hb <;>
        obtain ⟨_, hbr', hbmu⟩ := Finset.mem_filter.mp hb <;> simp [hr2, hmu, hbr', hbmu]

/-- For squarefree $n > 1$ and $d > 1$, the following are equivalent:
1. the divisors of $n$ can be paired so that $d \mid \mu(a) a + \mu(b) b$;
2. the divisors of some divisor $N \mid n$ ($N > 1$) admit such a pairing;
3. $\phi_d(\psi_n) \in \langle \phi_d([1] + [-1]) \rangle$. -/
theorem mahlerModHom_mahlerPsi_mem_invSymmetryPlus_tfae {n d : ℕ} (hsq : Squarefree n)
    (hn : 1 < n) (hd : 1 < d) :
    List.TFAE [
      HasDivisorPairing n (fun a b ↦ ((d : ℤ) ∣ μ a * (a : ℤ) + μ b * (b : ℤ))),
      ∃ N : ℕ, N ∣ n ∧ 1 < N ∧
        HasDivisorPairing N (fun a b ↦ ((d : ℤ) ∣ μ a * (a : ℤ) + μ b * (b : ℤ))),
      mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryPlus}
    ] := by
  tfae_have 1 → 2 := fun h ↦ ⟨n, dvd_rfl, hn, h⟩
  tfae_have 2 → 3 := by
    rintro ⟨N, hNdvd, _, S, hdisj, hunion, hpairs⟩
    have hNsq : Squarefree N := hsq.squarefree_of_dvd hNdvd
    have hNmem : mahlerModHom d (mahlerPsi N) ∈ Ideal.span {mahlerModHom d invSymmetryPlus} := by
      rw [mahlerModHom_mahlerPsi_eq_sum_divisors,
        sum_divisors_of_hasDivisorPairing hdisj hunion]
      refine Ideal.sum_mem _ fun s hs ↦ ?_
      obtain ⟨a, b, hne, rfl, hdvd⟩ := hpairs s hs
      have haN : a ∈ N.divisors := hunion ▸ Finset.mem_biUnion.mpr ⟨{a, b}, hs, by simp⟩
      have hbN : b ∈ N.divisors := hunion ▸ Finset.mem_biUnion.mpr ⟨{a, b}, hs, by simp⟩
      rw [sum_pair_eq_add hne]
      have hzmod : ((μ a * (a : ℤ) + μ b * (b : ℤ) : ℤ) : ZMod d) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdvd
      rcases moebius_eq_one_or_neg_one_of_mem_divisors hNsq haN with hma | hma <;>
        rcases moebius_eq_one_or_neg_one_of_mem_divisors hNsq hbN with hmb | hmb
      · have hab : ((b : ℤ) : ZMod d) = -((a : ℤ) : ZMod d) := by
          rw [hma, hmb, one_mul, one_mul, Int.cast_add] at hzmod
          exact eq_neg_of_add_eq_zero_right hzmod
        rw [hma, hmb, hab]
        refine Ideal.mem_span_singleton.mpr ⟨MonoidAlgebra.single ((a : ℤ) : ZMod d) 1, ?_⟩
        rw [invSymmetryPlus_def, map_add, mahlerModHom_single, mahlerModHom_single, add_mul,
          MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
        simp
      · have hab : ((a : ℤ) : ZMod d) = ((b : ℤ) : ZMod d) := by
          rw [hma, hmb, one_mul, neg_one_mul, ← sub_eq_add_neg, Int.cast_sub] at hzmod
          exact sub_eq_zero.mp hzmod
        rw [hma, hmb, hab, ← MonoidAlgebra.single_add, add_neg_cancel, MonoidAlgebra.single_zero]
        exact Ideal.zero_mem _
      · have hab : ((a : ℤ) : ZMod d) = ((b : ℤ) : ZMod d) := by
          rw [hma, hmb, neg_one_mul, one_mul, Int.cast_add, Int.cast_neg] at hzmod
          exact eq_of_neg_add_eq_zero hzmod
        rw [hma, hmb, hab, ← MonoidAlgebra.single_add, neg_add_cancel, MonoidAlgebra.single_zero]
        exact Ideal.zero_mem _
      · have hab : ((b : ℤ) : ZMod d) = -((a : ℤ) : ZMod d) := by
          rw [hma, hmb, neg_one_mul, neg_one_mul, Int.cast_add, Int.cast_neg, Int.cast_neg] at hzmod
          exact eq_neg_of_add_eq_zero_right (by linear_combination -hzmod)
        rw [hma, hmb, hab]
        refine Ideal.mem_span_singleton.mpr ⟨MonoidAlgebra.single ((a : ℤ) : ZMod d) (-1), ?_⟩
        rw [invSymmetryPlus_def, map_add, mahlerModHom_single, mahlerModHom_single, add_mul,
          MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
        simp
    rw [mahlerPsi_eq_mul_div_of_dvd hsq hNdvd, map_mul]
    exact Ideal.mul_mem_right _ _ hNmem
  tfae_have 3 → 1 := exists_involution_invSymmetryPlus hsq (lt_trans zero_lt_one hd)
  tfae_finish

/-- Equivalence between $\phi_d(\psi_n) \in \langle \phi_d([1] + [-1]) \rangle$ and pairing
divisors of $n$ with $d \mid \mu(a) a + \mu(b) b$. -/
theorem hasDivisorPairing_iff_mem_invSymmetryPlus {n d : ℕ} (hsq : Squarefree n)
    (hn : 1 < n) (hd : 1 < d) :
    HasDivisorPairing n (fun a b ↦ ((d : ℤ) ∣ μ a * (a : ℤ) + μ b * (b : ℤ))) ↔
      mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryPlus} :=
  (mahlerModHom_mahlerPsi_mem_invSymmetryPlus_tfae hsq hn hd).out 1 3

/-- Equivalence between $\phi_d(\psi_n) \in \langle \phi_d([1] + [-1]) \rangle$ and pairing
divisors of some $N \mid n$ ($N > 1$) with $d \mid \mu(a) a + \mu(b) b$. -/
theorem exists_dvd_hasDivisorPairing_iff_mem_invSymmetryPlus {n d : ℕ} (hsq : Squarefree n)
    (hn : 1 < n) (hd : 1 < d) :
    (∃ N : ℕ, N ∣ n ∧ 1 < N ∧
        HasDivisorPairing N (fun a b ↦ ((d : ℤ) ∣ μ a * (a : ℤ) + μ b * (b : ℤ)))) ↔
      mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryPlus} :=
  (mahlerModHom_mahlerPsi_mem_invSymmetryPlus_tfae hsq hn hd).out 2 3

private lemma sum_divisors_moebius_mul_pow_of_squarefree {n k : ℕ} (hsq : Squarefree n) :
    ∑ e ∈ n.divisors, μ e * (e : ℤ) ^ k =
      μ n * (ArithmeticFunction.jordanTotient k n : ℤ) := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hj := congrFun (congrArg DFunLike.coe
    (ArithmeticFunction.coe_jordanTotient_int_eq_pow_mul_moebius k)) n
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun x y ↦
      (ArithmeticFunction.pow k : ArithmeticFunction ℤ) x * μ y)] at hj
  have hpow : ∑ e ∈ n.divisors,
      (ArithmeticFunction.pow k : ArithmeticFunction ℤ) (n / e) * μ e =
      ∑ e ∈ n.divisors, (n / e : ℕ) ^ k * μ e := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hne : n / e ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors he))
        (Nat.pos_of_mem_divisors he)).ne'
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply,
      ite_eq_right (fun h ↦ hne h.2), Nat.cast_pow]
  rw [hpow] at hj
  have hswap : ∑ e ∈ n.divisors, μ e * (e : ℤ) ^ k =
      μ n * ∑ e ∈ n.divisors, ((n / e : ℕ) : ℤ) ^ k * μ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun e _ ↦ n / e) ?_ ?_ ?_ ?_
    · exact fun e he ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hn0⟩
    · intro a ha b hb hEq
      rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors ha) hn0, hEq,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hn0]
    · exact fun b hb ↦ ⟨n / b, Nat.mem_divisors.mpr
        ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb), hn0⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hn0⟩
    · intro e he
      have hdvd : e ∣ n := Nat.dvd_of_mem_divisors he
      have hcop : Nat.Coprime e (n / e) := by
        refine Nat.coprime_of_dvd' fun p hp hpe hpne ↦ ?_
        exact (hp.not_isUnit (hsq p (by
          calc p * p ∣ e * (n / e) := mul_dvd_mul hpe hpne
            _ = n := Nat.mul_div_cancel' hdvd))).elim
      have hmu : μ n = μ e * μ (n / e) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
        exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      have hmu_sq : μ e * μ e = 1 := by
        rcases moebius_eq_one_or_neg_one_of_mem_divisors hsq he with h | h <;> simp [h]
      have hmu_sq2 : μ (n / e) * μ (n / e) = 1 := by
        have hne_mem : n / e ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn0⟩
        rcases moebius_eq_one_or_neg_one_of_mem_divisors hsq hne_mem with h | h <;> simp [h]
      rw [Nat.div_div_self hdvd hn0, hmu]
      calc μ e * (e : ℤ) ^ k
          = (μ e * μ e) * (μ e * (e : ℤ) ^ k) * (μ (n / e) * μ (n / e)) := by
            rw [hmu_sq, hmu_sq2, one_mul, mul_one]
        _ = μ e * μ (n / e) * ((e : ℤ) ^ k * μ (n / e)) := by
            rw [hmu_sq, one_mul]; ring
  rw [hswap, ← hj]

private lemma jordanTotient_eq_prod_primeFactors_of_squarefree {n k : ℕ} (hsq : Squarefree n) :
    ArithmeticFunction.jordanTotient k n = ∏ p ∈ n.primeFactors, (p ^ k - 1) := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  rw [(ArithmeticFunction.isMultiplicative_jordanTotient k).multiplicative_factorization _ hn0,
    Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hle : n.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hn0).mp hsq p
  have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp)
  have hEq1 : n.factorization p = 1 := by omega
  rw [hEq1, pow_one, ArithmeticFunction.jordanTotient_apply_prime hp_prime]

private lemma totient_eq_prod_primeFactors_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  simpa [ArithmeticFunction.jordanTotient_one_left] using
    jordanTotient_eq_prod_primeFactors_of_squarefree (k := 1) hsq

/-- For squarefree $n > 1$ and $d > 1$, if $\phi_d(\psi_n) \in \langle \phi_d([1] + [-1]) \rangle$,
then $d \mid \varphi(n)$ and $\varphi(n) = \prod_{p \mid n}(p - 1)$. -/
theorem dvd_totient_of_mem_invSymmetryPlus {n d : ℕ} (hsq : Squarefree n)
    (hn : 1 < n) (hd : 1 < d)
    (hmem : mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryPlus}) :
    d ∣ n.totient ∧ n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  refine ⟨?_, totient_eq_prod_primeFactors_of_squarefree hsq⟩
  obtain ⟨S, hdisj, hunion, hpairs⟩ :=
    (hasDivisorPairing_iff_mem_invSymmetryPlus hsq hn hd).mpr hmem
  have hdvd_sum : (d : ℤ) ∣ ∑ e ∈ n.divisors, μ e * (e : ℤ) := by
    rw [sum_divisors_of_hasDivisorPairing hdisj hunion]
    refine Finset.dvd_sum fun s hs ↦ ?_
    obtain ⟨a, b, hne, rfl, hdvd⟩ := hpairs s hs
    rw [sum_pair_eq_add hne]
    exact hdvd
  have hsum := sum_divisors_moebius_mul_pow_of_squarefree (k := 1) hsq
  simp only [pow_one, ArithmeticFunction.jordanTotient_one_left,
    ArithmeticFunction.totient_apply] at hsum
  rw [hsum] at hdvd_sum
  have hdvd_int : (d : ℤ) ∣ (n.totient : ℤ) := by
    rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq) with h1 | h1
    · simpa [h1] using hdvd_sum
    · simpa [h1] using dvd_neg.mp (by simpa [h1] using hdvd_sum)
  exact Int.ofNat_dvd.mp hdvd_int

private lemma prime_dvd_finset_prod {ι : Type*} {d : ℕ} (hd : d.Prime) (s : Finset ι)
    (f : ι → ℕ) (h : d ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, d ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; exact (hd.not_dvd_one h).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hd.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hdi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

/-- For squarefree $n$ and prime $d$, $\phi_d(\psi_n) \in \langle \phi_d([1] + [-1]) \rangle$ if
and only if there exists a prime divisor $p \mid n$ such that $d \mid p - 1$. -/
theorem mem_invSymmetryPlus_iff_exists_prime_dvd_sub_one {n d : ℕ} (hsq : Squarefree n)
    (hd : d.Prime) :
    mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryPlus} ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ d ∣ p - 1 := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  constructor
  · intro hmem
    by_cases hn1 : n = 1
    · subst hn1
      exfalso
      have hpair := (mahlerModHom_mem_span_invSymmetryPlus_iff hd.pos (mahlerPsi 1)).mp hmem
      have hone : mahlerModHom d (mahlerPsi 1) = 1 := by rw [mahlerPsi_one, map_one]
      have hcoeff1 : (mahlerModHom d (mahlerPsi 1)).coeff (1 : ZMod d) = 1 := by
        rw [hone, coeff_one_zmod, ite_eq_left rfl]
      by_cases h1 : (1 : ZMod d) = -(1 : ZMod d)
      · exact Int.not_even_one (hcoeff1 ▸ hpair.2 (1 : ZMod d) h1)
      · have heq := hpair.1 (1 : ZMod d) h1
        rw [hcoeff1, hone, coeff_one_zmod, ite_eq_right h1] at heq
        omega
    · have hn : 1 < n := by omega
      obtain ⟨hdvd, hprod⟩ := dvd_totient_of_mem_invSymmetryPlus hsq hn hd.one_lt hmem
      rw [hprod] at hdvd
      obtain ⟨p, hp_mem, hdp⟩ := prime_dvd_finset_prod hd _ _ hdvd
      exact ⟨p, Nat.prime_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hp_mem, hdp⟩
  · rintro ⟨p, hp, hpn, hdp⟩
    have hn : 1 < n := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn)
    rw [← exists_dvd_hasDivisorPairing_iff_mem_invSymmetryPlus hsq hn hd.one_lt]
    refine ⟨p, hpn, hp.one_lt, {{1, p}}, by simp, ?_, ?_⟩
    · rw [Finset.singleton_biUnion, id_eq, hp.divisors]
    · intro s hs
      rw [Finset.mem_singleton] at hs
      refine ⟨1, p, hp.ne_one.symm, hs, ?_⟩
      dsimp only
      rw [ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
        Nat.cast_one]
      have hcast : (1 : ℤ) * 1 + (-1 : ℤ) * (p : ℤ) = -((p - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hp.one_le, Nat.cast_one]; ring
      rw [hcast]
      exact dvd_neg.mpr (Int.ofNat_dvd.mpr hdp)


/-! ### Concrete Divisor-Pairing Examples ($n = 15, 35, 105$) -/

/-- Explicit divisor pairing $\{1, 15\}, \{3, 5\}$ for $n = 15$ and $d = 8$, yielding
$\phi_8(\psi_{15}) \in \langle \phi_8([1] + [-1]) \rangle$. -/
theorem example_divisorPairing_15_mod_8 :
    HasDivisorPairing 15 (fun a b ↦ ((8 : ℤ) ∣ μ a * (a : ℤ) + μ b * (b : ℤ))) ∧
      mahlerModHom 8 (mahlerPsi 15) ∈ Ideal.span {mahlerModHom 8 invSymmetryPlus} := by
  have hsq15 : Squarefree 15 :=
    squarefree_mul_of_coprime Nat.prime_three.squarefree (by decide : Nat.Prime 5).squarefree
      (by decide)
  have hmu1 : μ 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hmu3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have hmu5 : μ 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)
  have hmu15 : μ 15 = 1 := by
    simpa [hmu3, hmu5] using
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 3 5)
  have hpair : HasDivisorPairing 15 (fun a b ↦ ((8 : ℤ) ∣ μ a * (a : ℤ) + μ b * (b : ℤ))) := by
    refine ⟨{{1, 15}, {3, 5}}, ?_, by decide, ?_⟩
    · intro s hs t ht hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
        first | exact (hne rfl).elim | decide
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact ⟨1, 15, by decide, rfl, by dsimp only; rw [hmu1, hmu15]; decide⟩
      · exact ⟨3, 5, by decide, rfl, by dsimp only; rw [hmu3, hmu5]; decide⟩
  exact ⟨hpair,
    (hasDivisorPairing_iff_mem_invSymmetryPlus hsq15 (by decide) (by decide)).mp hpair⟩

/-- Explicit divisor pairing $\{1, 35\}, \{5, 7\}$ for $n = 35$ and $d = 12$, yielding
$\phi_{12}(\psi_{35}) \in \langle \phi_{12}([1] + [-1]) \rangle$. -/
theorem example_divisorPairing_35_mod_12 :
    HasDivisorPairing 35 (fun a b ↦ ((12 : ℤ) ∣ μ a * (a : ℤ) + μ b * (b : ℤ))) ∧
      mahlerModHom 12 (mahlerPsi 35) ∈ Ideal.span {mahlerModHom 12 invSymmetryPlus} := by
  have hsq35 : Squarefree 35 :=
    squarefree_mul_of_coprime (by decide : Nat.Prime 5).squarefree
      (by decide : Nat.Prime 7).squarefree (by decide)
  have hmu1 : μ 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hmu5 : μ 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)
  have hmu7 : μ 7 = -1 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 7)
  have hmu35 : μ 35 = 1 := by
    simpa [hmu5, hmu7] using
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 5 7)
  have hpair : HasDivisorPairing 35 (fun a b ↦ ((12 : ℤ) ∣ μ a * (a : ℤ) + μ b * (b : ℤ))) := by
    refine ⟨{{1, 35}, {5, 7}}, ?_, by decide, ?_⟩
    · intro s hs t ht hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
        first | exact (hne rfl).elim | decide
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact ⟨1, 35, by decide, rfl, by dsimp only; rw [hmu1, hmu35]; decide⟩
      · exact ⟨5, 7, by decide, rfl, by dsimp only; rw [hmu5, hmu7]; decide⟩
  exact ⟨hpair,
    (hasDivisorPairing_iff_mem_invSymmetryPlus hsq35 (by decide) (by decide)).mp hpair⟩

/-- Explicit divisor pairing $\{1, 15\}, \{3, 35\}, \{5, 21\}, \{7, 105\}$ for $n = 105$ and
$d = 16$, yielding $\phi_{16}(\psi_{105}) \in \langle \phi_{16}([1] + [-1]) \rangle$. -/
theorem example_divisorPairing_105_mod_16 :
    HasDivisorPairing 105 (fun a b ↦ ((16 : ℤ) ∣ μ a * (a : ℤ) + μ b * (b : ℤ))) ∧
      mahlerModHom 16 (mahlerPsi 105) ∈ Ideal.span {mahlerModHom 16 invSymmetryPlus} := by
  have hsq15 : Squarefree 15 :=
    squarefree_mul_of_coprime Nat.prime_three.squarefree (by decide : Nat.Prime 5).squarefree
      (by decide)
  have hsq105 : Squarefree 105 :=
    squarefree_mul_of_coprime hsq15 (by decide : Nat.Prime 7).squarefree (by decide)
  have hmu1 : μ 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hmu3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have hmu5 : μ 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)
  have hmu7 : μ 7 = -1 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 7)
  have hmu15 : μ 15 = 1 := by
    simpa [hmu3, hmu5] using
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 3 5)
  have hmu21 : μ 21 = 1 := by
    simpa [hmu3, hmu7] using
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 3 7)
  have hmu35 : μ 35 = 1 := by
    simpa [hmu5, hmu7] using
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 5 7)
  have hmu105 : μ 105 = -1 := by
    simpa [hmu15, hmu7] using
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 15 7)
  have hpair : HasDivisorPairing 105 (fun a b ↦ ((16 : ℤ) ∣ μ a * (a : ℤ) + μ b * (b : ℤ))) := by
    refine ⟨{{1, 15}, {3, 35}, {5, 21}, {7, 105}}, ?_, by decide, ?_⟩
    · intro s hs t ht hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨1, 15, by decide, rfl, by dsimp only; rw [hmu1, hmu15]; decide⟩
      · exact ⟨3, 35, by decide, rfl, by dsimp only; rw [hmu3, hmu35]; decide⟩
      · exact ⟨5, 21, by decide, rfl, by dsimp only; rw [hmu5, hmu21]; decide⟩
      · exact ⟨7, 105, by decide, rfl, by dsimp only; rw [hmu7, hmu105]; decide⟩
  exact ⟨hpair,
    (hasDivisorPairing_iff_mem_invSymmetryPlus hsq105 (by decide) (by decide)).mp hpair⟩

/-- No proper divisor $N \mid 105$ satisfies
$\phi_{16}(\psi_N) \in \langle \phi_{16}([1] + [-1]) \rangle$. -/
theorem not_mem_invSymmetryPlus_16_proper_dvd_105 :
    ∀ N : ℕ, N ∣ 105 → N ≠ 105 →
      mahlerModHom 16 (mahlerPsi N) ∉ Ideal.span {mahlerModHom 16 invSymmetryPlus} := by
  have hsq15 : Squarefree 15 :=
    squarefree_mul_of_coprime Nat.prime_three.squarefree (by decide : Nat.Prime 5).squarefree
      (by decide)
  have hsq105 : Squarefree 105 :=
    squarefree_mul_of_coprime hsq15 (by decide : Nat.Prime 7).squarefree (by decide)
  intro N hNdvd hNne hmem
  have hNsq : Squarefree N := hsq105.squarefree_of_dvd hNdvd
  have hNmem : N ∈ (105 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hNdvd, by decide⟩
  have hdivs : (105 : ℕ).divisors = {1, 3, 5, 7, 15, 21, 35, 105} := by decide
  rw [hdivs] at hNmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hNmem
  rcases hNmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hpair := (mahlerModHom_mem_span_invSymmetryPlus_iff (by decide) (mahlerPsi 1)).mp hmem
    have heq := hpair.1 (1 : ZMod 16) (by decide)
    have hone : mahlerModHom 16 (mahlerPsi 1) = 1 := by rw [mahlerPsi_one, map_one]
    rw [hone, coeff_one_zmod, coeff_one_zmod,
      ite_eq_left rfl, ite_eq_right (by decide : (1 : ZMod 16) ≠ -1)] at heq
    omega
  · have h16 := (dvd_totient_of_mem_invSymmetryPlus hNsq (by decide) (by decide) hmem).1
    have hphi : (3 : ℕ).totient = 2 := by decide
    rw [hphi] at h16; omega
  · have h16 := (dvd_totient_of_mem_invSymmetryPlus hNsq (by decide) (by decide) hmem).1
    have hphi : (5 : ℕ).totient = 4 := by decide
    rw [hphi] at h16; omega
  · have h16 := (dvd_totient_of_mem_invSymmetryPlus hNsq (by decide) (by decide) hmem).1
    have hphi : (7 : ℕ).totient = 6 := by decide
    rw [hphi] at h16; omega
  · have h16 := (dvd_totient_of_mem_invSymmetryPlus hNsq (by decide) (by decide) hmem).1
    have hphi : (15 : ℕ).totient = 8 := by decide
    rw [hphi] at h16; omega
  · have h16 := (dvd_totient_of_mem_invSymmetryPlus hNsq (by decide) (by decide) hmem).1
    have hphi : (21 : ℕ).totient = 12 := by decide
    rw [hphi] at h16; omega
  · have hpair := (mahlerModHom_mem_span_invSymmetryPlus_iff (by decide) (mahlerPsi 35)).mp hmem
    have heq := hpair.1 (1 : ZMod 16) (by decide)
    have hmod35 : mahlerModHom 16 (mahlerPsi 35) =
        MonoidAlgebra.single (1 : ZMod 16) (1 : ℤ) - MonoidAlgebra.single 5 1 -
          MonoidAlgebra.single 7 1 + MonoidAlgebra.single 3 1 := by
      rw [mahlerPsi_mul_of_coprime (by decide : Nat.Coprime 5 7), map_mul,
        mahlerPsi_prime (by decide : Nat.Prime 5), mahlerPsi_prime (by decide : Nat.Prime 7),
        map_sub, map_sub, map_one, mahlerModHom_single, mahlerModHom_single]
      simp only [Nat.cast_ofNat, Int.cast_ofNat]
      have h1 : (1 : MonoidAlgebra ℤ (ZMod 16)) = MonoidAlgebra.single 1 1 := MonoidAlgebra.one_def
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, MonoidAlgebra.single_mul_single,
        one_mul, ← h1]
      have h35mod : (5 : ZMod 16) * (7 : ZMod 16) = 3 := by decide
      rw [h35mod]
      abel
    rw [hmod35] at heq
    have hL : (MonoidAlgebra.single (1 : ZMod 16) (1 : ℤ) - MonoidAlgebra.single 5 1 -
        MonoidAlgebra.single 7 1 + MonoidAlgebra.single 3 1).coeff (1 : ZMod 16) = 1 := by
      change (Finsupp.single (1 : ZMod 16) (1 : ℤ)) 1 - (Finsupp.single 5 1) 1 -
        (Finsupp.single 7 1) 1 + (Finsupp.single 3 1) 1 = 1
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide),
        Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide)]
      ring
    have hR : (MonoidAlgebra.single (1 : ZMod 16) (1 : ℤ) - MonoidAlgebra.single 5 1 -
        MonoidAlgebra.single 7 1 + MonoidAlgebra.single 3 1).coeff (-1 : ZMod 16) = 0 := by
      change (Finsupp.single (1 : ZMod 16) (1 : ℤ)) (-1) - (Finsupp.single 5 1) (-1) -
        (Finsupp.single 7 1) (-1) + (Finsupp.single 3 1) (-1) = 0
      rw [Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide),
        Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide)]
      ring
    rw [hL, hR] at heq
    omega
  · exact hNne rfl

/-- For $f(X) = (1 - X) / (X + 1)$, $\Phi_{16}$ is a factor of $M_{105}(f)$. -/
theorem isCyclotomicFactor_16_necklaceRatFunc_105_cayley :
    isCyclotomicFactor 16 (necklaceRatFunc 105 ((1 - RatFunc.X) / (RatFunc.X + 1))) := by
  have hsym : invSymmetryPlus ∈ mahlerAnnihilator ((1 - RatFunc.X) / (RatFunc.X + 1)) := by
    rw [mem_mahlerAnnihilator_iff, mahlerAction_invSymmetryPlus, map_div₀, map_sub, map_add,
      map_one, substZPow_X, coe_negOneNonZeroInt, zpow_neg_one]
    have hX0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have hsub : (1 - (RatFunc.X : RatFunc ℚ)⁻¹) / ((RatFunc.X : RatFunc ℚ)⁻¹ + 1) =
        -((1 - RatFunc.X) / (RatFunc.X + 1)) := by
      rw [← mul_div_mul_left _ _ hX0, mul_sub, mul_one, mul_inv_cancel₀ hX0, mul_add, mul_one,
        mul_inv_cancel₀ hX0, add_comm (1 : RatFunc ℚ) RatFunc.X,
        show (RatFunc.X : RatFunc ℚ) - 1 = -(1 - RatFunc.X) by ring, neg_div]
    rw [hsub, add_neg_cancel]
  rw [necklaceRatFunc_def]
  refine isCyclotomicFactor_mahlerAction_of_invSymmetryPlus (by decide : 0 < 16)
    example_divisorPairing_105_mod_16.2 hsym fun a ha ↦ ?_
  obtain ⟨e, he_div, _, hae⟩ := mem_support_mahlerPsi_iff.mp ha
  have he_odd : Odd e := (by decide : Odd (105 : ℕ)).of_dvd_nat (Nat.dvd_of_mem_divisors he_div)
  rw [isDefinedAt_iff_exists_div]
  refine ⟨1 - X, X + 1, by simp, ?_⟩
  simp only [map_add, map_one, Polynomial.aeval_X]
  intro h0
  have hneg : zetaComplex 16 ^ (a : ℤ) = -1 := eq_neg_of_add_eq_zero_left h0
  have hζ16 : IsPrimitiveRoot (zetaComplex 16) 16 := isPrimitiveRoot_zetaComplex (by decide)
  have h2e : zetaComplex 16 ^ (2 * e) = 1 := by
    have hpow : zetaComplex 16 ^ e = -1 := by simpa [hae, zpow_natCast] using hneg
    calc zetaComplex 16 ^ (2 * e) = (zetaComplex 16 ^ e) ^ 2 := by rw [mul_comm, pow_mul]
      _ = (-1) ^ 2 := by rw [hpow]
      _ = 1 := by norm_num
  have h16dvd : 16 ∣ 2 * e := hζ16.dvd_of_pow_eq_one (2 * e) h2e
  obtain ⟨m, hm⟩ := he_odd
  omega


/-! ### Divisor-Pairing Characterization for $\langle [1] - [-1] \rangle$ and Jordan's $J_2$ -/

private lemma exists_involution_invSymmetryMinus {n d : ℕ} (hsq : Squarefree n)
    (hd_pos : 0 < d)
    (hmem : mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryMinus}) :
    HasDivisorPairing n
      (fun a b ↦ μ a + μ b = 0 ∧
        (((d : ℤ) ∣ (a : ℤ) - (b : ℤ)) ∨ ((d : ℤ) ∣ (a : ℤ) + (b : ℤ)))) := by
  have : NeZero d := ⟨hd_pos.ne'⟩
  classical
  obtain ⟨hpair, hself⟩ :=
    (mahlerModHom_mem_span_invSymmetryMinus_iff hd_pos (mahlerPsi n)).mp hmem
  rw [hasDivisorPairing_iff_exists_involution fun a b ⟨hmu, hdiv⟩ ↦ ⟨by omega, by
    rcases hdiv with h | h
    · exact Or.inl (by simpa [neg_sub] using dvd_neg.mpr h)
    · exact Or.inr (by rwa [add_comm])⟩]
  let Sr : ZMod d → Finset ℕ := fun r ↦ n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r
  let Sp : ZMod d → Finset ℕ := fun r ↦ n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = 1
  let Sm : ZMod d → Finset ℕ := fun r ↦ n.divisors.filter fun a : ℕ ↦ (a : ZMod d) = r ∧ μ a = -1
  have hSr_union : ∀ r, Sr r = Sp r ∪ Sm r := fun r ↦ by
    ext a; simp only [Sr, Sp, Sm, Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨ha, hr⟩ ↦ (moebius_eq_one_or_neg_one_of_mem_divisors hsq ha).imp
      (fun h ↦ ⟨ha, hr, h⟩) (fun h ↦ ⟨ha, hr, h⟩),
      fun h ↦ by rcases h with ⟨ha, hr, _⟩ | ⟨ha, hr, _⟩ <;> exact ⟨ha, hr⟩⟩
  have hdisj_pm : ∀ r, Disjoint (Sp r) (Sm r) := fun r ↦
    Finset.disjoint_left.mpr fun a h1 h2 ↦ by
      have hm1 := (Finset.mem_filter.mp h1).2.2
      have hm2 := (Finset.mem_filter.mp h2).2.2
      omega
  refine exists_divisors_involution_by_zmod_orbit (n := n) (d := d)
    (fun a b ↦ μ a + μ b = 0 ∧
      (((d : ℤ) ∣ (a : ℤ) - (b : ℤ)) ∨ ((d : ℤ) ∣ (a : ℤ) + (b : ℤ)))) ?_ ?_
  · intro r hr
    have hcard : (Sp r).card = (Sm r).card := by
      have hz := hself r hr
      rw [coeff_mahlerModHom_mahlerPsi_eq_card_sub hsq r] at hz
      change ((Sp r).card : ℤ) - ((Sm r).card : ℤ) = 0 at hz
      omega
    obtain ⟨τ, hτ1, hτ2⟩ := exists_involution_between_eq_card (hdisj_pm r) hcard
    refine ⟨τ, fun a ha har ↦ ?_⟩
    rcases moebius_eq_one_or_neg_one_of_mem_divisors hsq ha with hmu | hmu
    · obtain ⟨hb, hinv⟩ := hτ1 a (Finset.mem_filter.mpr ⟨ha, har, hmu⟩)
      obtain ⟨hb_div, hbr, hbmu⟩ := Finset.mem_filter.mp hb
      refine ⟨hb_div, hbr, hinv, fun heq ↦ by rw [heq] at hbmu; omega, by omega, Or.inl ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [har, hbr]
    · obtain ⟨hb, hinv⟩ := hτ2 a (Finset.mem_filter.mpr ⟨ha, har, hmu⟩)
      obtain ⟨hb_div, hbr, hbmu⟩ := Finset.mem_filter.mp hb
      refine ⟨hb_div, hbr, hinv, fun heq ↦ by rw [heq] at hbmu; omega, by omega, Or.inl ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [har, hbr]
  · intro r hr
    have hdisj12 : Disjoint (Sp r ∪ Sm r) (Sm (-r) ∪ Sp (-r)) := by
      rw [Finset.union_comm (Sm (-r)), ← hSr_union r, ← hSr_union (-r)]
      exact Finset.disjoint_left.mpr fun a h1 h2 ↦
        hr ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hbal : ((Sp r).card : ℤ) - ((Sm r).card : ℤ) =
        ((Sm (-r)).card : ℤ) - ((Sp (-r)).card : ℤ) := by
      have h := hpair r hr
      rw [coeff_mahlerModHom_mahlerPsi_eq_card_sub hsq r,
        coeff_mahlerModHom_mahlerPsi_eq_card_sub hsq (-r)] at h
      change ((Sp r).card : ℤ) - ((Sm r).card : ℤ) =
        -(((Sp (-r)).card : ℤ) - ((Sm (-r)).card : ℤ)) at h
      omega
    obtain ⟨τ, hall, h1, h2, h3, h4⟩ :=
      exists_involution_four_sets hdisj12 (hdisj_pm r) (hdisj_pm (-r)).symm hbal
    refine ⟨τ, fun a ha har ↦ ?_⟩
    have ha_mem : a ∈ Sp r ∪ Sm r ∪ (Sm (-r) ∪ Sp (-r)) := by
      rw [Finset.union_comm (Sm (-r)), ← hSr_union r, ← hSr_union (-r), Finset.mem_union]
      exact har.imp (fun h ↦ Finset.mem_filter.mpr ⟨ha, h⟩) (fun h ↦ Finset.mem_filter.mpr ⟨ha, h⟩)
    obtain ⟨hb_mem, hinv, hne⟩ := hall a ha_mem
    have hb_sr : τ a ∈ Sr r ∪ Sr (-r) := by
      rwa [hSr_union r, hSr_union (-r), Finset.union_comm (Sp (-r))]
    obtain ⟨hb_div, hbr⟩ : τ a ∈ n.divisors ∧ ((τ a : ZMod d) = r ∨ (τ a : ZMod d) = -r) := by
      rcases Finset.mem_union.mp hb_sr with h | h
      · exact ⟨(Finset.mem_filter.mp h).1, Or.inl (Finset.mem_filter.mp h).2⟩
      · exact ⟨(Finset.mem_filter.mp h).1, Or.inr (Finset.mem_filter.mp h).2⟩
    refine ⟨hb_div, hbr, hinv, hne, ?_⟩
    rcases har with hr1 | hr2 <;>
      rcases moebius_eq_one_or_neg_one_of_mem_divisors hsq ha with hmu | hmu
    · rcases h1 a (Finset.mem_filter.mpr ⟨ha, hr1, hmu⟩) with hb | hb <;>
        obtain ⟨_, hbr', hbmu⟩ := Finset.mem_filter.mp hb
      · exact ⟨by omega, Or.inl (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hr1, hbr'])⟩
      · exact ⟨by omega, Or.inr (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hr1, hbr'])⟩
    · rcases h2 a (Finset.mem_filter.mpr ⟨ha, hr1, hmu⟩) with hb | hb <;>
        obtain ⟨_, hbr', hbmu⟩ := Finset.mem_filter.mp hb
      · exact ⟨by omega, Or.inl (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hr1, hbr'])⟩
      · exact ⟨by omega, Or.inr (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hr1, hbr'])⟩
    · rcases h4 a (Finset.mem_filter.mpr ⟨ha, hr2, hmu⟩) with hb | hb <;>
        obtain ⟨_, hbr', hbmu⟩ := Finset.mem_filter.mp hb
      · exact ⟨by omega, Or.inl (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hr2, hbr'])⟩
      · exact ⟨by omega, Or.inr (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hr2, hbr'])⟩
    · rcases h3 a (Finset.mem_filter.mpr ⟨ha, hr2, hmu⟩) with hb | hb <;>
        obtain ⟨_, hbr', hbmu⟩ := Finset.mem_filter.mp hb
      · exact ⟨by omega, Or.inl (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hr2, hbr'])⟩
      · exact ⟨by omega, Or.inr (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hr2, hbr'])⟩

/-- For squarefree $n > 1$ and $d > 1$, the following are equivalent:
1. the divisors of $n$ can be paired with $\mu(a) + \mu(b) = 0$ and $a \equiv \pm b \pmod d$;
2. the divisors of some divisor $N \mid n$ ($N > 1$) admit such a pairing;
3. $\phi_d(\psi_n) \in \langle \phi_d([1] - [-1]) \rangle$. -/
theorem mahlerModHom_mahlerPsi_mem_invSymmetryMinus_tfae {n d : ℕ} (hsq : Squarefree n)
    (hn : 1 < n) (hd : 1 < d) :
    List.TFAE [
      HasDivisorPairing n
        (fun a b ↦ μ a + μ b = 0 ∧ (((d : ℤ) ∣ (a : ℤ) - (b : ℤ)) ∨ ((d : ℤ) ∣ (a : ℤ) + (b : ℤ)))),
      ∃ N : ℕ, N ∣ n ∧ 1 < N ∧
        HasDivisorPairing N
          (fun a b ↦ μ a + μ b = 0 ∧
            (((d : ℤ) ∣ (a : ℤ) - (b : ℤ)) ∨ ((d : ℤ) ∣ (a : ℤ) + (b : ℤ)))),
      mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryMinus}
    ] := by
  tfae_have 1 → 2 := fun h ↦ ⟨n, dvd_rfl, hn, h⟩
  tfae_have 2 → 3 := by
    rintro ⟨N, hNdvd, _, S, hdisj, hunion, hpairs⟩
    have hNmem : mahlerModHom d (mahlerPsi N) ∈ Ideal.span {mahlerModHom d invSymmetryMinus} := by
      rw [mahlerModHom_mahlerPsi_eq_sum_divisors,
        sum_divisors_of_hasDivisorPairing hdisj hunion]
      refine Ideal.sum_mem _ fun s hs ↦ ?_
      obtain ⟨a, b, hne, rfl, hmu, hdiv⟩ := hpairs s hs
      rw [sum_pair_eq_add hne]
      have hmb : μ b = -μ a := eq_neg_of_add_eq_zero_right hmu
      rcases hdiv with hsub | hadd
      · have hab : ((a : ℤ) : ZMod d) = ((b : ℤ) : ZMod d) :=
          sub_eq_zero.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hsub)
        rw [hab, ← MonoidAlgebra.single_add, hmu, MonoidAlgebra.single_zero]
        exact Ideal.zero_mem _
      · have hab : ((b : ℤ) : ZMod d) = -((a : ℤ) : ZMod d) :=
          eq_neg_of_add_eq_zero_right
            (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hadd)
        rw [hab, hmb]
        refine Ideal.mem_span_singleton.mpr ⟨MonoidAlgebra.single ((a : ℤ) : ZMod d) (μ a), ?_⟩
        rw [invSymmetryMinus_def, map_sub, mahlerModHom_single, mahlerModHom_single, sub_mul,
          MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
        simp [sub_eq_add_neg]
    rw [mahlerPsi_eq_mul_div_of_dvd hsq hNdvd, map_mul]
    exact Ideal.mul_mem_right _ _ hNmem
  tfae_have 3 → 1 := exists_involution_invSymmetryMinus hsq (lt_trans zero_lt_one hd)
  tfae_finish

/-- Equivalence between $\phi_d(\psi_n) \in \langle \phi_d([1] - [-1]) \rangle$ and pairing
divisors of $n$ with opposite Möbius signs and $a \equiv \pm b \pmod d$. -/
theorem hasDivisorPairing_iff_mem_invSymmetryMinus {n d : ℕ} (hsq : Squarefree n)
    (hn : 1 < n) (hd : 1 < d) :
    HasDivisorPairing n
      (fun a b ↦ μ a + μ b = 0 ∧ (((d : ℤ) ∣ (a : ℤ) - (b : ℤ)) ∨ ((d : ℤ) ∣ (a : ℤ) + (b : ℤ)))) ↔
      mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryMinus} :=
  (mahlerModHom_mahlerPsi_mem_invSymmetryMinus_tfae hsq hn hd).out 1 3

/-- Equivalence between $\phi_d(\psi_n) \in \langle \phi_d([1] - [-1]) \rangle$ and pairing
divisors of some $N \mid n$ ($N > 1$) with opposite Möbius signs and $a \equiv \pm b \pmod d$. -/
theorem exists_dvd_hasDivisorPairing_iff_mem_invSymmetryMinus {n d : ℕ} (hsq : Squarefree n)
    (hn : 1 < n) (hd : 1 < d) :
    (∃ N : ℕ, N ∣ n ∧ 1 < N ∧
      HasDivisorPairing N
        (fun a b ↦ μ a + μ b = 0 ∧
          (((d : ℤ) ∣ (a : ℤ) - (b : ℤ)) ∨ ((d : ℤ) ∣ (a : ℤ) + (b : ℤ))))) ↔
      mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryMinus} :=
  (mahlerModHom_mahlerPsi_mem_invSymmetryMinus_tfae hsq hn hd).out 2 3

/-- For squarefree $n > 1$ and $d > 1$, if $\phi_d(\psi_n) \in \langle \phi_d([1] - [-1]) \rangle$,
then $d \mid J_2(n)$ and $J_2(n) = \prod_{p \mid n}(p^2 - 1)$. -/
theorem dvd_jordanTotient_two_of_mem_invSymmetryMinus {n d : ℕ} (hsq : Squarefree n)
    (hn : 1 < n) (hd : 1 < d)
    (hmem : mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryMinus}) :
    d ∣ ArithmeticFunction.jordanTotient 2 n ∧
      ArithmeticFunction.jordanTotient 2 n = ∏ p ∈ n.primeFactors, (p ^ 2 - 1) := by
  refine ⟨?_, jordanTotient_eq_prod_primeFactors_of_squarefree (k := 2) hsq⟩
  obtain ⟨S, hdisj, hunion, hpairs⟩ :=
    (hasDivisorPairing_iff_mem_invSymmetryMinus hsq hn hd).mpr hmem
  have hdvd_sum : (d : ℤ) ∣ ∑ e ∈ n.divisors, μ e * (e : ℤ) ^ 2 := by
    rw [sum_divisors_of_hasDivisorPairing hdisj hunion]
    refine Finset.dvd_sum fun s hs ↦ ?_
    obtain ⟨a, b, hne, rfl, hmu, hdiv⟩ := hpairs s hs
    rw [sum_pair_eq_add hne]
    have hmb : μ b = -μ a := eq_neg_of_add_eq_zero_right hmu
    have hfac : μ a * (a : ℤ) ^ 2 + μ b * (b : ℤ) ^ 2 =
        μ a * (((a : ℤ) - (b : ℤ)) * ((a : ℤ) + (b : ℤ))) := by rw [hmb]; ring
    rw [hfac]
    rcases hdiv with hsub | hadd
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hsub _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hadd _) _
  rw [sum_divisors_moebius_mul_pow_of_squarefree (k := 2) hsq] at hdvd_sum
  have hdvd_int : (d : ℤ) ∣ (ArithmeticFunction.jordanTotient 2 n : ℤ) := by
    rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq) with h1 | h1
    · simpa [h1] using hdvd_sum
    · simpa [h1] using dvd_neg.mp (by simpa [h1] using hdvd_sum)
  exact Int.ofNat_dvd.mp hdvd_int

/-- For squarefree $n$ and prime $d$, $\phi_d(\psi_n) \in \langle \phi_d([1] - [-1]) \rangle$ if
and only if there exists a prime divisor $p \mid n$ such that $d \mid p - 1$ or $d \mid p + 1$. -/
theorem mem_invSymmetryMinus_iff_exists_prime_dvd_sub_or_add_one {n d : ℕ} (hsq : Squarefree n)
    (hd : d.Prime) :
    mahlerModHom d (mahlerPsi n) ∈ Ideal.span {mahlerModHom d invSymmetryMinus} ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (d ∣ p - 1 ∨ d ∣ p + 1) := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  constructor
  · intro hmem
    by_cases hn1 : n = 1
    · subst hn1
      exfalso
      have hpair := (mahlerModHom_mem_span_invSymmetryMinus_iff hd.pos (mahlerPsi 1)).mp hmem
      have hone : mahlerModHom d (mahlerPsi 1) = 1 := by rw [mahlerPsi_one, map_one]
      have hcoeff1 : (mahlerModHom d (mahlerPsi 1)).coeff (1 : ZMod d) = 1 := by
        rw [hone, coeff_one_zmod, ite_eq_left rfl]
      by_cases h1 : (1 : ZMod d) = -(1 : ZMod d)
      · have hz := hpair.2 (1 : ZMod d) h1; rw [hcoeff1] at hz; omega
      · have heq := hpair.1 (1 : ZMod d) h1
        rw [hcoeff1, hone, coeff_one_zmod, ite_eq_right h1] at heq
        omega
    · have hn : 1 < n := by omega
      obtain ⟨hdvd, hprod⟩ := dvd_jordanTotient_two_of_mem_invSymmetryMinus hsq hn hd.one_lt hmem
      rw [hprod] at hdvd
      obtain ⟨p, hp_mem, hdp⟩ := prime_dvd_finset_prod hd _ _ hdvd
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
        zify [hp.one_le, Nat.one_le_pow 2 p hp.pos]
        ring
      rw [hfac] at hdp
      exact ⟨p, hp, Nat.dvd_of_mem_primeFactors hp_mem, hd.dvd_mul.mp hdp⟩
  · rintro ⟨p, hp, hpn, hdp⟩
    have hn : 1 < n := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn)
    rw [← exists_dvd_hasDivisorPairing_iff_mem_invSymmetryMinus hsq hn hd.one_lt]
    refine ⟨p, hpn, hp.one_lt, {{1, p}}, by simp, ?_, ?_⟩
    · rw [Finset.singleton_biUnion, id_eq, hp.divisors]
    · intro s hs
      rw [Finset.mem_singleton] at hs
      refine ⟨1, p, hp.ne_one.symm, hs, ?_, ?_⟩
      · rw [ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp]; ring
      · rcases hdp with hsub | hadd
        · refine Or.inl ?_
          have hcast : ((1 : ℕ) : ℤ) - (p : ℤ) = -((p - 1 : ℕ) : ℤ) := by
            rw [Nat.cast_sub hp.one_le, Nat.cast_one]; ring
          rw [hcast]
          exact dvd_neg.mpr (Int.ofNat_dvd.mpr hsub)
        · refine Or.inr ?_
          have hcast : ((1 : ℕ) : ℤ) + (p : ℤ) = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hcast]
          exact Int.ofNat_dvd.mpr hadd


end Papers.arxiv_2606_02324
