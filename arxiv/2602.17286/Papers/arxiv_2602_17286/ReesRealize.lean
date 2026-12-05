module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum Barber, Nik Ruškuc, "Comparing
   Numbers of Diagonal Subsemigroups and Congruences for Semigroups", arXiv:2602.17286,
   https://arxiv.org/abs/2602.17286. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17286.ReesCoeff

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Realizability of DSC Coefficients via Rees Matrix Semigroups

Cyclic prime-power Rees matrix construction and rational realizability for the DSC coefficient
$\chi(S)$, proving that every rational number in
$[B(|I|) B(|\Lambda|) / (2^{|I|^2 - |I|} 2^{|\Lambda|^2 - |\Lambda|}), 1)$ is realized by a finite
Rees matrix semigroup $\mathcal{M}[G; I, \Lambda; P]$, and hence that every rational number in
$(0, 1]$ is the DSC coefficient of a finite nonempty semigroup, following Section 3 and the Main
Theorem of Barber and Ruškuc (`arXiv:2602.17286`).

The DSC coefficient sum formula, full-linking counts, and sharp bounds are imported from
`Papers.arxiv_2602_17286.ReesCoeff`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_17286.exists_reesMatrix_dscCoeff_eq_ratio`: explicit cyclic prime-power
  Rees matrix construction realizing
  $(c \cdot B(|I|) B(|\Lambda|) + d) / (c \cdot 2^{|I|^2 - |I|} 2^{|\Lambda|^2 - |\Lambda|} + d)$
  for every $c \ge 1$ and $d \ge 0$.
- `Papers.arxiv_2602_17286.exists_reesMatrix_dscCoeff_eq`: every rational number in the
  half-open interval $[B(|I|) B(|\Lambda|) / (2^{|I|^2 - |I|} 2^{|\Lambda|^2 - |\Lambda|}), 1)$
  is realized as $\chi(\mathcal{M}[G; I, \Lambda; P])$ for a finite group $G$ and sandwich matrix
  $P$.
- `Papers.arxiv_2602_17286.exists_finite_semigroup_dscCoeff_eq`: every rational number
  $\alpha \in (0, 1]$ is realized as $\chi(S)$ for a finite nonempty semigroup $S$.

## Source correspondence

- `Ratio.tex` (`arXiv:2602.17286`):
  - Equation `\label{rees matrix construction}`: `exists_reesMatrix_dscCoeff_eq_ratio`.
  - Theorem `\label{main theorem section 3}` (Part 2, realizability):
    `exists_reesMatrix_dscCoeff_eq`.
  - Theorem `\label{Main Theorem}`: `exists_finite_semigroup_dscCoeff_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17286

open Semigroup

/-! ### 1. Cyclic Prime-Power Construction and Rational Realizability -/

private theorem two_pow_add_lt_of_lt_ne {a b c : ℕ} (ha : a < c) (hb : b < c) (hab : a ≠ b) :
    2 ^ a + 2 ^ b < 2 ^ c := by
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have h1 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hlt
    have h2 : 2 ^ (b + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hb
    rw [pow_succ] at h2; omega
  · have h1 : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by omega) hlt
    have h2 : 2 ^ (a + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) ha
    rw [pow_succ] at h2; omega

private theorem pow_two_alt_sum_ne_zero {s t u v : ℕ}
    (hst : s ≠ t) (hsu : s ≠ u) (hsv : s ≠ v)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) :
    (2 : ℤ) ^ s - 2 ^ t + 2 ^ u - 2 ^ v ≠ 0 := by
  intro h
  have heq : (2 : ℕ) ^ s + 2 ^ u = 2 ^ t + 2 ^ v := by
    have h' : ((2 ^ s + 2 ^ u : ℕ) : ℤ) = ((2 ^ t + 2 ^ v : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast h'
  by_cases h1 : max t v < max s u
  · rcases max_choice s u with hmax | hmax <;> rw [hmax] at h1
    · exact absurd heq (ne_of_gt (lt_of_lt_of_le (two_pow_add_lt_of_lt_ne
        (lt_of_le_of_lt (le_max_left t v) h1) (lt_of_le_of_lt (le_max_right t v) h1) htv)
        (Nat.le_add_right _ _)))
    · exact absurd heq (ne_of_gt (lt_of_lt_of_le (two_pow_add_lt_of_lt_ne
        (lt_of_le_of_lt (le_max_left t v) h1) (lt_of_le_of_lt (le_max_right t v) h1) htv)
        (Nat.le_add_left _ _)))
  · have hne : max s u ≠ max t v := fun hm ↦ by
      rcases max_choice s u with _ | _ <;> rcases max_choice t v with _ | _ <;> omega
    have h2 : max s u < max t v := lt_of_le_of_ne (not_lt.mp h1) hne
    rcases max_choice t v with hmax | hmax <;> rw [hmax] at h2
    · exact absurd heq (ne_of_lt (lt_of_lt_of_le (two_pow_add_lt_of_lt_ne
        (lt_of_le_of_lt (le_max_left s u) h2) (lt_of_le_of_lt (le_max_right s u) h2) hsu)
        (Nat.le_add_right _ _)))
    · exact absurd heq (ne_of_lt (lt_of_lt_of_le (two_pow_add_lt_of_lt_ne
        (lt_of_le_of_lt (le_max_left s u) h2) (lt_of_le_of_lt (le_max_right s u) h2) hsu)
        (Nat.le_add_left _ _)))

private theorem pow_two_alt_sum_natAbs_le {s t u v N : ℕ}
    (hs : s < N) (ht : t < N) (hu : u < N) (hv : v < N) :
    ((2 : ℤ) ^ s - 2 ^ t + 2 ^ u - 2 ^ v).natAbs ≤ 2 ^ (N + 1) := by
  have hle : ∀ x : ℕ, x < N → 2 * (2 : ℤ) ^ x ≤ (2 : ℤ) ^ N := fun x hx ↦ by
    have h1 : ((2 ^ (x + 1) : ℕ) : ℤ) ≤ ((2 ^ N : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) hx
    rw [pow_succ'] at h1; simpa using h1
  have hs' := hle s hs; have ht' := hle t ht; have hu' := hle u hu; have hv' := hle v hv
  have hpos_s : (0 : ℤ) ≤ 2 ^ s := by positivity
  have hpos_t : (0 : ℤ) ≤ 2 ^ t := by positivity
  have hpos_u : (0 : ℤ) ≤ 2 ^ u := by positivity
  have hpos_v : (0 : ℤ) ≤ 2 ^ v := by positivity
  have habs : |((2 : ℤ) ^ s - 2 ^ t + 2 ^ u - 2 ^ v)| ≤ (2 : ℤ) ^ (N + 1) := by
    rw [pow_succ', abs_le]; constructor <;> linarith
  have habs' : (((((2 : ℤ) ^ s - 2 ^ t + 2 ^ u - 2 ^ v).natAbs : ℕ) : ℤ)) ≤
      ((2 ^ (N + 1) : ℕ) : ℤ) := by simpa [Int.natCast_natAbs] using habs
  exact_mod_cast habs'

private def primePowSubgroup (p k : ℕ) (j : Fin (k + 1)) :
    Subgroup (Multiplicative (ZMod (p ^ k))) :=
  Subgroup.zpowers (Multiplicative.ofAdd ((p ^ j.val : ℕ) : ZMod (p ^ k)))

private theorem natCard_primePowSubgroup {p k : ℕ} (hp : p.Prime) (j : Fin (k + 1)) :
    Nat.card (primePowSubgroup p k j) = p ^ (k - j.val) := by
  have hjk : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  rw [primePowSubgroup, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf,
    ZMod.addOrderOf_coe _ (pow_ne_zero k hp.ne_zero),
    Nat.gcd_eq_right (Nat.pow_dvd_pow p hjk), Nat.pow_div hjk hp.pos]

private theorem primePowSubgroup_bijective {p k : ℕ} (hp : p.Prime) :
    Function.Bijective (primePowSubgroup p k) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let _ : Fintype (Multiplicative (ZMod (p ^ k))) :=
    Fintype.ofEquiv (ZMod (p ^ k)) Multiplicative.ofAdd
  constructor
  · intro j₁ j₂ h
    have hcard : p ^ (k - j₁.val) = p ^ (k - j₂.val) := by
      rw [← natCard_primePowSubgroup hp j₁, ← natCard_primePowSubgroup hp j₂, h]
    have hsub : k - j₁.val = k - j₂.val := Nat.pow_right_injective hp.two_le hcard
    exact Fin.ext (by omega)
  · intro H
    have hcardG : Nat.card (Multiplicative (ZMod (p ^ k))) = p ^ k := by
      rw [Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_eq_fintype_card, ZMod.card]
    have hdvd : Nat.card H ∣ p ^ k := by
      have h := Subgroup.card_subgroup_dvd_card H
      rwa [hcardG] at h
    obtain ⟨m, hmk, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    let j : Fin (k + 1) := ⟨k - m, by omega⟩
    refine ⟨j, ?_⟩
    rw [IsCyclic.subgroup_eq_iff_card_eq, natCard_primePowSubgroup hp j, hm]
    congr 1; dsimp [j]; omega

private theorem primePowSubgroup_le_iff {p k : ℕ} (hp : p.Prime) (j₁ j₂ : Fin (k + 1)) :
    primePowSubgroup p k j₁ ≤ primePowSubgroup p k j₂ ↔ j₂.val ≤ j₁.val := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : Finite (Multiplicative (ZMod (p ^ k))) :=
    Finite.of_equiv (ZMod (p ^ k)) Multiplicative.ofAdd
  rw [IsCyclic.subgroup_le_iff_card_dvd, natCard_primePowSubgroup hp j₁,
    natCard_primePowSubgroup hp j₂, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  omega

private theorem zpowers_mul_eq_primePowSubgroup {p k r : ℕ} (hp : p.Prime)
    (hr : r ≤ k) {δ : ℤ} (hpos : 0 < δ.natAbs) (hlt : δ.natAbs < p) :
    Subgroup.zpowers
      (Multiplicative.ofAdd (((p ^ r : ℤ) * δ : ℤ) : ZMod (p ^ k))) =
      primePowSubgroup p k ⟨r, Nat.lt_succ_of_le hr⟩ := by
  set g : Multiplicative (ZMod (p ^ k)) :=
    Multiplicative.ofAdd ((p ^ r : ℕ) : ZMod (p ^ k))
  set q : Multiplicative (ZMod (p ^ k)) :=
    Multiplicative.ofAdd (((p ^ r : ℤ) * δ : ℤ) : ZMod (p ^ k))
  have hq_eq : q = g ^ δ := by
    change Multiplicative.ofAdd (((p ^ r : ℤ) * δ : ℤ) : ZMod (p ^ k)) =
      Multiplicative.ofAdd (δ • ((p ^ r : ℕ) : ZMod (p ^ k)))
    congr 1; rw [zsmul_eq_mul, mul_comm]; push_cast; rfl
  apply le_antisymm
  · rw [Subgroup.zpowers_le, hq_eq]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers g) δ
  · rw [primePowSubgroup, Subgroup.zpowers_le]
    have hcop : Nat.Coprime δ.natAbs (p ^ k) :=
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm).pow_right k
    have hgcd : Int.gcd δ (p ^ k : ℤ) = 1 := by simpa [Int.gcd] using hcop
    have hbez : (1 : ℤ) =
        δ * Int.gcdA δ (p ^ k : ℤ) + (p ^ k : ℤ) * Int.gcdB δ (p ^ k : ℤ) := by
      have h := Int.gcd_eq_gcd_ab δ (p ^ k : ℤ); rw [hgcd] at h; exact_mod_cast h
    set u : ℤ := Int.gcdA δ (p ^ k : ℤ)
    have hgu : q ^ u = g := by
      change Multiplicative.ofAdd (u • (((p ^ r : ℤ) * δ : ℤ) : ZMod (p ^ k))) =
        Multiplicative.ofAdd ((p ^ r : ℕ) : ZMod (p ^ k))
      congr 1
      rw [zsmul_eq_mul]
      have hmod : (p : ZMod (p ^ k)) ^ k = 0 := by exact_mod_cast ZMod.natCast_self (p ^ k)
      calc
        (u : ZMod (p ^ k)) * (((p ^ r : ℤ) * δ : ℤ) : ZMod (p ^ k))
          = ((p ^ r : ℤ) : ZMod (p ^ k)) * ((δ * u : ℤ) : ZMod (p ^ k)) := by push_cast; ring
        _ = ((p ^ r : ℤ) : ZMod (p ^ k)) *
              ((1 - (p ^ k : ℤ) * Int.gcdB δ (p ^ k : ℤ) : ℤ) : ZMod (p ^ k)) := by
              congr 2; linarith
        _ = ((p ^ r : ℕ) : ZMod (p ^ k)) := by push_cast; rw [hmod]; ring
    change g ∈ Subgroup.zpowers q
    rw [← hgu]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers q) u

private theorem natCard_linked_eq_one_of_extract_notMem {G I Λ : Type*} [Group G]
    [Nontrivial I] [Nontrivial Λ] {P : Λ → I → G} {N : Subgroup G}
    (h : ∀ l m i j, l ≠ m → i ≠ j → ReesMatrix.extract P l m i j ∉ N) :
    Nat.card (linkedEquivRow P N) = 1 ∧ Nat.card (linkedEquivCol P N) = 1 ∧
      Nat.card (linkedReflRow P N) = 1 ∧ Nat.card (linkedReflCol P N) = 1 := by
  have hrow : ∀ (S : I → I → Prop), ReesMatrix.IsLinked P N S (· = ·) →
      ∀ i j, S i j → i = j := fun S hS i j hij ↦ by
    by_contra hne
    obtain ⟨l, m, hlm⟩ := exists_pair_ne Λ
    exact h l m i j hlm hne (((ReesMatrix.isLinked_iff ..).mp hS).1 i j l m hij)
  have hcol : ∀ (T : Λ → Λ → Prop), ReesMatrix.IsLinked P N (· = ·) T →
      ∀ l m, T l m → l = m := fun T hT l m hlm ↦ by
    by_contra hne
    obtain ⟨i, j, hij⟩ := exists_pair_ne I
    exact h l m i j hne hij (((ReesMatrix.isLinked_iff ..).mp hT).2 i j l m hlm)
  have hsubER : Subsingleton (linkedEquivRow P N) := ⟨fun a b ↦ Subtype.ext <| Setoid.ext fun i j ↦
    ⟨fun hab ↦ (hrow a.1 a.2 i j hab) ▸ b.1.iseqv.refl i,
      fun hba ↦ (hrow b.1 b.2 i j hba) ▸ a.1.iseqv.refl i⟩⟩
  have hsubEC : Subsingleton (linkedEquivCol P N) := ⟨fun a b ↦ Subtype.ext <| Setoid.ext fun l m ↦
    ⟨fun hab ↦ (hcol a.1 a.2 l m hab) ▸ b.1.iseqv.refl l,
      fun hba ↦ (hcol b.1 b.2 l m hba) ▸ a.1.iseqv.refl l⟩⟩
  have hsubRR : Subsingleton (linkedReflRow P N) := ⟨fun a b ↦ Subtype.ext <| funext fun i ↦
    funext fun j ↦ propext
      ⟨fun hab ↦ (hrow a.1 a.2.2 i j hab) ▸ b.2.1.refl i,
        fun hba ↦ (hrow b.1 b.2.2 i j hba) ▸ a.2.1.refl i⟩⟩
  have hsubRC : Subsingleton (linkedReflCol P N) := ⟨fun a b ↦ Subtype.ext <| funext fun l ↦
    funext fun m ↦ propext
      ⟨fun hab ↦ (hcol a.1 a.2.2 l m hab) ▸ b.2.1.refl l,
        fun hba ↦ (hcol b.1 b.2.2 l m hba) ▸ a.2.1.refl l⟩⟩
  exact ⟨Nat.card_eq_one_iff_unique.mpr ⟨hsubER, nonempty_linkedEquivRow P N⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨hsubEC, nonempty_linkedEquivCol P N⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨hsubRR, nonempty_linkedReflRow P N⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨hsubRC, nonempty_linkedReflCol P N⟩⟩

/-- Explicit cyclic prime-power Rees matrix construction realizing the ratio
`(c * B(|I|) * B(|Λ|) + d) / (c * 2^(|I|² - |I|) * 2^(|Λ|² - |Λ|) + d)` for every `c ≥ 1`
and `d ≥ 0`. -/
theorem exists_reesMatrix_dscCoeff_eq_ratio {I Λ : Type*} [Finite I] [Finite Λ]
    (ha : 1 < Nat.card I) (hb : 1 < Nat.card Λ) {c : ℕ} (hc : 1 ≤ c) (d : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (P : Λ → I → G),
      dscCoeff (ReesMatrix G I Λ P) =
        ((c * Nat.bell (Nat.card I) * Nat.bell (Nat.card Λ) + d : ℕ) : ℚ) /
          ((c * 2 ^ (Nat.card I ^ 2 - Nat.card I) *
            2 ^ (Nat.card Λ ^ 2 - Nat.card Λ) + d : ℕ) : ℚ) := by
  have : Nonempty I := (Nat.card_pos_iff.mp (by omega)).1
  have : Nonempty Λ := (Nat.card_pos_iff.mp (by omega)).1
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.mp ha
  have : Nontrivial Λ := Finite.one_lt_card_iff_nontrivial.mp hb
  set a : ℕ := Nat.card I; set b : ℕ := Nat.card Λ
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (2 ^ (a * b + 1) + 1)
  have hp_gt : 2 ^ (a * b + 1) < p := by omega
  set k : ℕ := c + d - 1; set r : ℕ := c - 1
  have hrk : r ≤ k := by omega
  have hr1 : r + 1 = c := by omega
  have hkr : k - r = d := by omega
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let G : Type := Multiplicative (ZMod (p ^ k))
  have hFinG : Finite G := Finite.of_equiv (ZMod (p ^ k)) Multiplicative.ofAdd
  let _ : Fintype (Λ × I) := Fintype.ofFinite (Λ × I)
  have hcard_prod : Fintype.card (Λ × I) = a * b := by
    rw [← Nat.card_eq_fintype_card, Nat.card_prod, mul_comm]
  let e : Λ × I ≃ Fin (a * b) := Fintype.equivFinOfCardEq hcard_prod
  let P : Λ → I → G := fun l i ↦
    Multiplicative.ofAdd ((p ^ r * 2 ^ (e (l, i)).val : ℕ) : ZMod (p ^ k))
  refine ⟨G, inferInstance, hFinG, P, ?_⟩
  let Nr : Subgroup G := primePowSubgroup p k ⟨r, Nat.lt_succ_of_le hrk⟩
  have hextract_eq : ∀ l m i j,
      ReesMatrix.extract P l m i j =
        Multiplicative.ofAdd
          (((p ^ r : ℤ) * ((2 : ℤ) ^ (e (l, i)).val - 2 ^ (e (m, i)).val +
            2 ^ (e (m, j)).val - 2 ^ (e (l, j)).val) : ℤ) : ZMod (p ^ k)) := by
    intro l m i j
    rw [ReesMatrix.extract_def]
    apply Multiplicative.toAdd.injective
    simp only [P, G, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    push_cast; ring
  have hextract_zpowers : ∀ l m i j, l ≠ m → i ≠ j →
      Subgroup.zpowers (ReesMatrix.extract P l m i j) = Nr := by
    intro l m i j hlm hij
    rw [hextract_eq]
    have hst : (e (l, i)).val ≠ (e (m, i)).val :=
      fun h ↦ hlm (congrArg Prod.fst (e.injective (Fin.ext h)))
    have hsu : (e (l, i)).val ≠ (e (m, j)).val :=
      fun h ↦ hlm (congrArg Prod.fst (e.injective (Fin.ext h)))
    have hsv : (e (l, i)).val ≠ (e (l, j)).val :=
      fun h ↦ hij (congrArg Prod.snd (e.injective (Fin.ext h)))
    have htu : (e (m, i)).val ≠ (e (m, j)).val :=
      fun h ↦ hij (congrArg Prod.snd (e.injective (Fin.ext h)))
    have htv : (e (m, i)).val ≠ (e (l, j)).val :=
      fun h ↦ hlm.symm (congrArg Prod.fst (e.injective (Fin.ext h)))
    have huv : (e (m, j)).val ≠ (e (l, j)).val :=
      fun h ↦ hlm.symm (congrArg Prod.fst (e.injective (Fin.ext h)))
    have hpos : 0 < ((2 : ℤ) ^ (e (l, i)).val - 2 ^ (e (m, i)).val +
        2 ^ (e (m, j)).val - 2 ^ (e (l, j)).val).natAbs :=
      Int.natAbs_pos.mpr (pow_two_alt_sum_ne_zero hst hsu hsv htu htv huv)
    have hle := pow_two_alt_sum_natAbs_le (e (l, i)).isLt (e (m, i)).isLt
      (e (m, j)).isLt (e (l, j)).isLt
    exact zpowers_mul_eq_primePowSubgroup hp hrk hpos (lt_of_le_of_lt hle hp_gt)
  have hall : ∀ j : Fin (k + 1), j.val ≤ r →
      ∀ l m i j', ReesMatrix.extract P l m i j' ∈ primePowSubgroup p k j := by
    intro j hj l m i j'
    have hle : Nr ≤ primePowSubgroup p k j :=
      (primePowSubgroup_le_iff hp ⟨r, Nat.lt_succ_of_le hrk⟩ j).mpr hj
    by_cases hlm : l = m
    · rw [hlm, ReesMatrix.extract_self_col]; exact Subgroup.one_mem _
    · by_cases hij : i = j'
      · rw [hij, ReesMatrix.extract_self_row]; exact Subgroup.one_mem _
      · exact hle (hextract_zpowers l m i j' hlm hij ▸ Subgroup.mem_zpowers _)
  have hnone : ∀ j : Fin (k + 1), ¬ j.val ≤ r →
      ∀ l m i j', l ≠ m → i ≠ j' → ReesMatrix.extract P l m i j' ∉ primePowSubgroup p k j := by
    intro j hj l m i j' hlm hij hmem
    have hnotle : ¬ Nr ≤ primePowSubgroup p k j := by
      rw [primePowSubgroup_le_iff hp ⟨r, Nat.lt_succ_of_le hrk⟩ j]; exact hj
    apply hnotle
    rw [← hextract_zpowers l m i j' hlm hij, Subgroup.zpowers_le]
    exact hmem
  let eSub : Fin (k + 1) ≃ {N : Subgroup G // N.Normal} :=
    (Equiv.ofBijective (primePowSubgroup p k) (primePowSubgroup_bijective hp)).trans
      ⟨fun N ↦ ⟨N, inferInstance⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Fintype {N : Subgroup G // N.Normal} := Fintype.ofEquiv (Fin (k + 1)) eSub
  rw [dscCoeff_reesMatrix_eq_sum_ratio, ← Equiv.sum_comp eSub, ← Equiv.sum_comp eSub]
  have hterm_num : ∀ j : Fin (k + 1),
      (Nat.card (linkedEquivRow P (eSub j).1) * Nat.card (linkedEquivCol P (eSub j).1) : ℚ) =
        if j.val ≤ r then (Nat.bell a * Nat.bell b : ℚ) else 1 := fun j ↦ by
    change (Nat.card (linkedEquivRow P (primePowSubgroup p k j)) *
      Nat.card (linkedEquivCol P (primePowSubgroup p k j)) : ℚ) = _
    split_ifs with hj
    · rw [natCard_linkedEquivRow_of_forall_extract_mem (hall j hj),
        natCard_linkedEquivCol_of_forall_extract_mem (hall j hj)]
    · obtain ⟨h1, h2, -, -⟩ := natCard_linked_eq_one_of_extract_notMem (hnone j hj)
      rw [h1, h2]; norm_num
  have hterm_den : ∀ j : Fin (k + 1),
      (Nat.card (linkedReflRow P (eSub j).1) * Nat.card (linkedReflCol P (eSub j).1) : ℚ) =
        if j.val ≤ r then ((2 : ℚ) ^ (a ^ 2 - a) * (2 : ℚ) ^ (b ^ 2 - b)) else 1 := fun j ↦ by
    change (Nat.card (linkedReflRow P (primePowSubgroup p k j)) *
      Nat.card (linkedReflCol P (primePowSubgroup p k j)) : ℚ) = _
    split_ifs with hj
    · rw [natCard_linkedReflRow_of_forall_extract_mem (hall j hj),
        natCard_linkedReflCol_of_forall_extract_mem (hall j hj)]
      push_cast; rfl
    · obtain ⟨-, -, h3, h4⟩ := natCard_linked_eq_one_of_extract_notMem (hnone j hj)
      rw [h3, h4]; norm_num
  have hcard_le : (Finset.univ.filter fun j : Fin (k + 1) ↦ j.val ≤ r).card = r + 1 := by
    let eLe : Fin (r + 1) ≃ {j : Fin (k + 1) // j.val ≤ r} :=
      ⟨fun x ↦ ⟨⟨x.val, by omega⟩, Nat.lt_succ_iff.mp x.isLt⟩,
        fun y ↦ ⟨y.1.val, Nat.lt_succ_of_le y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_subtype, ← Fintype.card_congr eLe, Fintype.card_fin]
  have hcard_gt : (Finset.univ.filter fun j : Fin (k + 1) ↦ ¬ j.val ≤ r).card = k - r := by
    let eGt : Fin (k - r) ≃ {j : Fin (k + 1) // ¬ j.val ≤ r} :=
      ⟨fun x ↦ ⟨⟨r + 1 + x.val, by have := x.isLt; omega⟩, by dsimp; omega⟩,
        fun y ↦ ⟨y.1.val - (r + 1), by have := y.1.isLt; have := y.2; omega⟩,
        fun x ↦ Fin.ext (by dsimp; omega),
        fun y ↦ Subtype.ext (Fin.ext (by dsimp; have := y.2; omega))⟩
    rw [← Fintype.card_subtype, ← Fintype.card_congr eGt, Fintype.card_fin]
  simp_rw [hterm_num, hterm_den, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    hcard_le, hcard_gt, hr1, hkr]
  push_cast
  ring

private theorem nat_bell_pos (n : ℕ) : 0 < Nat.bell n := by
  have h : Nat.bell n = Nat.card (Setoid (Fin n)) := by
    rw [Setoid.card_eq_bell, Fintype.card_fin]
  rw [h]
  have : Finite (Setoid (Fin n)) :=
    Finite.of_injective (fun s : Setoid (Fin n) ↦ s.r)
      (fun _ _ h ↦ Setoid.ext fun a b ↦ iff_of_eq (congrFun (congrFun h a) b))
  have : Nonempty (Setoid (Fin n)) := ⟨⊥⟩
  exact Nat.card_pos

/-- Every rational number `α` in the half-open interval
`[B(|I|) B(|Λ|) / (2^(|I|² - |I|) 2^(|Λ|² - |Λ|)), 1)` is realized as the DSC coefficient of a
finite Rees matrix semigroup with index sets `I` and `Λ`. -/
theorem exists_reesMatrix_dscCoeff_eq {I Λ : Type*} [Finite I] [Finite Λ]
    (ha : 1 < Nat.card I) (hb : 1 < Nat.card Λ) {α : ℚ}
    (hlo : ((Nat.bell (Nat.card I) * Nat.bell (Nat.card Λ) : ℚ) /
      ((2 ^ (Nat.card I ^ 2 - Nat.card I) * 2 ^ (Nat.card Λ ^ 2 - Nat.card Λ) : ℕ) : ℚ)) ≤ α)
    (hhi : α < 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (P : Λ → I → G),
      dscCoeff (ReesMatrix G I Λ P) = α := by
  set a : ℕ := Nat.card I; set b : ℕ := Nat.card Λ
  set B : ℕ := Nat.bell a * Nat.bell b
  set R : ℕ := 2 ^ (a ^ 2 - a) * 2 ^ (b ^ 2 - b)
  have hB_pos : 0 < B := Nat.mul_pos (nat_bell_pos a) (nat_bell_pos b)
  have hB_lt_R : B < R :=
    Nat.mul_lt_mul'' (Nat.bell_lt_two_pow_sub (by omega))
      (Nat.bell_lt_two_pow_sub (by omega))
  have hR_pos : 0 < R := lt_trans hB_pos hB_lt_R
  have hlo' : (B : ℚ) / (R : ℚ) ≤ α := by simpa only [B, R, Nat.cast_mul] using hlo
  have hα_pos : 0 < α :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hB_pos) (Nat.cast_pos.mpr hR_pos)) hlo'
  set β : ℕ := α.num.toNat; set γ : ℕ := α.den
  have hβ_cast : (β : ℤ) = α.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hα_pos))
  have hγ_pos : 0 < γ := α.pos
  have hα_eq : α = (β : ℚ) / (γ : ℚ) := by
    rw [← Rat.num_div_den α, ← hβ_cast]; push_cast; rfl
  have hβ_lt_γ : β < γ := by
    rw [hα_eq, div_lt_one (Nat.cast_pos.mpr hγ_pos)] at hhi; exact_mod_cast hhi
  have hBγ_le_βR : γ * B ≤ β * R := by
    rw [hα_eq, div_le_div_iff₀ (Nat.cast_pos.mpr hR_pos) (Nat.cast_pos.mpr hγ_pos)] at hlo'
    have h' : ((γ * B : ℕ) : ℚ) ≤ ((β * R : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast h'
  set c : ℕ := γ - β; set d : ℕ := β * R - γ * B
  obtain ⟨G, hG, hFin, P, hP⟩ := exists_reesMatrix_dscCoeff_eq_ratio ha hb (by omega : 1 ≤ c) d
  refine ⟨G, hG, hFin, P, ?_⟩
  rw [hP, hα_eq]
  have hcQ : (c : ℚ) = (γ : ℚ) - (β : ℚ) := Nat.cast_sub (le_of_lt hβ_lt_γ)
  have hdQ : (d : ℚ) = (β : ℚ) * (R : ℚ) - (γ : ℚ) * (B : ℚ) := by
    rw [Nat.cast_sub hBγ_le_βR]; push_cast; rfl
  have hRB_ne : (R : ℚ) - (B : ℚ) ≠ 0 := by
    have : (B : ℚ) < (R : ℚ) := by exact_mod_cast hB_lt_R
    linarith
  have hnum_eq : ((c * Nat.bell a * Nat.bell b + d : ℕ) : ℚ) =
      (β : ℚ) * ((R : ℚ) - (B : ℚ)) := by
    have h1 : ((c * Nat.bell a * Nat.bell b + d : ℕ) : ℚ) = (c : ℚ) * (B : ℚ) + (d : ℚ) := by
      simp only [B]; push_cast; ring
    rw [h1, hcQ, hdQ]; ring
  have hden_eq : ((c * 2 ^ (a ^ 2 - a) * 2 ^ (b ^ 2 - b) + d : ℕ) : ℚ) =
      (γ : ℚ) * ((R : ℚ) - (B : ℚ)) := by
    have h1 : ((c * 2 ^ (a ^ 2 - a) * 2 ^ (b ^ 2 - b) + d : ℕ) : ℚ) =
        (c : ℚ) * (R : ℚ) + (d : ℚ) := by simp only [R]; push_cast; ring
    rw [h1, hcQ, hdQ]; ring
  rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hRB_ne]

/-! ### 2. Main Theorem: Spectrum of DSC Coefficients of Finite Semigroups -/

/-- Every rational number `α ∈ (0, 1]` is the DSC coefficient of some finite nonempty semigroup. -/
theorem exists_finite_semigroup_dscCoeff_eq {α : ℚ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (S : Type) (_ : Semigroup S) (_ : Finite S) (_ : Nonempty S), dscCoeff S = α := by
  by_cases h1 : α = 1
  · subst h1
    refine ⟨Unit, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [dscCoeff_eq_one_iff_isGroupSemigroup, isGroupSemigroup_iff_exists_group]
    exact ⟨inferInstance, rfl⟩
  · have hlt : α < 1 := lt_of_le_of_ne hα1 h1
    set n : ℕ := α.den + 2
    have hn3 : 3 ≤ n := by have := α.pos; omega
    have ha : 1 < Nat.card (Fin n) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
    have hb : 1 < Nat.card (Fin 2) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
    have hmul_sub : n ^ 2 - n = n * (n - 1) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [sq]
        simp only [Nat.add_sub_cancel]
        exact Nat.sub_eq_of_eq_add (by ring)
    have heven : 2 * ((n ^ 2 - n) / 2) = n ^ 2 - n := by
      rw [hmul_sub]; obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n; omega
    have hpow_ge : α.den ≤ 2 ^ ((n ^ 2 - n) / 2) := by
      have h2n : 2 * n ≤ n * (n - 1) := by
        calc 2 * n = n * 2 := mul_comm 2 n
          _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
      have hhalf : α.den ≤ (n ^ 2 - n) / 2 := by rw [hmul_sub]; omega
      exact le_trans hhalf (le_of_lt Nat.lt_two_pow_self)
    have hbell_n : (Nat.bell n : ℚ) / (2 ^ (n ^ 2 - n) : ℚ) ≤ 1 / (α.den : ℚ) := by
      have h1 : (Nat.bell n : ℚ) ≤ (2 : ℚ) ^ ((n ^ 2 - n) / 2) := by
        exact_mod_cast Nat.bell_le_two_pow_half n
      have h2 : (2 : ℚ) ^ (n ^ 2 - n) =
          (2 : ℚ) ^ ((n ^ 2 - n) / 2) * (2 : ℚ) ^ ((n ^ 2 - n) / 2) := by
        rw [← pow_add, ← two_mul, heven]
      have hpos : (0 : ℚ) < (2 : ℚ) ^ ((n ^ 2 - n) / 2) := by positivity
      calc
        (Nat.bell n : ℚ) / (2 : ℚ) ^ (n ^ 2 - n)
          = (Nat.bell n : ℚ) /
              ((2 : ℚ) ^ ((n ^ 2 - n) / 2) * (2 : ℚ) ^ ((n ^ 2 - n) / 2)) := by rw [h2]
        _ ≤ (2 : ℚ) ^ ((n ^ 2 - n) / 2) /
              ((2 : ℚ) ^ ((n ^ 2 - n) / 2) * (2 : ℚ) ^ ((n ^ 2 - n) / 2)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = 1 / (2 : ℚ) ^ ((n ^ 2 - n) / 2) := by field_simp
        _ ≤ 1 / (α.den : ℚ) :=
            one_div_le_one_div_of_le (Nat.cast_pos.mpr α.pos) (by exact_mod_cast hpow_ge)
    have hbell_2 : (Nat.bell 2 : ℚ) / (2 ^ (2 ^ 2 - 2) : ℚ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt (Nat.bell_lt_two_pow_sub (by omega : 2 ≤ 2))
    have hinv_le_α : 1 / (α.den : ℚ) ≤ α := by
      conv_rhs => rw [← Rat.num_div_den α]
      have hnum : (1 : ℚ) ≤ (α.num : ℚ) := by
        have hpos : (1 : ℤ) ≤ α.num := Rat.num_pos.mpr hα0
        exact_mod_cast hpos
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have hlo : ((Nat.bell (Nat.card (Fin n)) * Nat.bell (Nat.card (Fin 2)) : ℚ) /
        ((2 ^ (Nat.card (Fin n) ^ 2 - Nat.card (Fin n)) *
          2 ^ (Nat.card (Fin 2) ^ 2 - Nat.card (Fin 2)) : ℕ) : ℚ)) ≤ α := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      have hsplit : ((Nat.bell n * Nat.bell 2 : ℚ) /
          ((2 ^ (n ^ 2 - n) * 2 ^ (2 ^ 2 - 2) : ℕ) : ℚ)) =
          ((Nat.bell n : ℚ) / (2 ^ (n ^ 2 - n) : ℚ)) *
          ((Nat.bell 2 : ℚ) / (2 ^ (2 ^ 2 - 2) : ℚ)) := by push_cast; ring
      rw [hsplit]
      calc
        ((Nat.bell n : ℚ) / (2 ^ (n ^ 2 - n) : ℚ)) *
            ((Nat.bell 2 : ℚ) / (2 ^ (2 ^ 2 - 2) : ℚ))
          ≤ ((Nat.bell n : ℚ) / (2 ^ (n ^ 2 - n) : ℚ)) * 1 :=
            mul_le_mul_of_nonneg_left hbell_2 (by positivity)
        _ = (Nat.bell n : ℚ) / (2 ^ (n ^ 2 - n) : ℚ) := mul_one _
        _ ≤ 1 / (α.den : ℚ) := hbell_n
        _ ≤ α := hinv_le_α
    obtain ⟨G, _, _, P, hP⟩ := exists_reesMatrix_dscCoeff_eq ha hb hlo hlt
    exact ⟨ReesMatrix G (Fin n) (Fin 2) P, inferInstance, inferInstance, inferInstance, hP⟩

end Papers.arxiv_2602_17286
