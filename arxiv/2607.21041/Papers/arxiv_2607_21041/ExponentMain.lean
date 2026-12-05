module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Vaughan-Lee, "The exponents of
   $p$-groups of maximal class and their Schur multipliers", arXiv:2607.21041,
   https://arxiv.org/abs/2607.21041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21041.ExponentSmall

import PaperLib.GroupTheory.Commutator.HallPetrescu
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Main Exponent Theorem for Maximal-Class $p$-Groups (`arXiv:2607.21041`, Theorem 1)

This module completes the formalization of Section 3 and Theorem 1 of Michael Vaughan-Lee,
*"The exponents of $p$-groups of maximal class and their Schur multipliers"* (`arXiv:2607.21041`,
`maxclassexp.tex`, lines 40–44 and 92–98), proving the $n > p + 1$ regime (together with
Leedham-Green and McKay's Theorem 3.3.5 and Corollary 3.3.6 from scratch) and uniting all three
order regimes ($n > p + 1$, $n = p + 1$, and $3 \le n \le p$) into `theorem_one`, plus verifying
joint non-vacuity across all three regimes (including an explicit order-$3^5$ maximal-class
$3$-group `MaximalClassThreeFive` for $n > p + 1$).

## Main declarations

* `Papers.arxiv_2607_21041.twoStepCentralizer_eq_firstTwoStepCentralizer_of_prime_add_one_lt`:
  for $n > p + 1$ ($p > 2$ prime), all $2$-step centralizers $K_2, \dots, K_{n-2}$ coincide with
  $P_1(P)$ (Leedham-Green & McKay, Theorem 3.3.5; `maxclassexp.tex:92-94`).
* `Papers.arxiv_2607_21041.agemo_maximalClassSeries_eq_of_prime_add_one_lt`: for $n > p + 1$
  and $1 \le i \le n - p + 1$, $P_i^p = P_{i + p - 1}$ (Leedham-Green & McKay, Corollary 3.3.6;
  `maxclassexp.tex:95-96`).
* `Papers.arxiv_2607_21041.agemo_firstTwoStepCentralizer_pow_eq_bot_iff`: $P_1^{p^k} = \{1\}$ if
  and only if $1 + k(p - 1) \ge n$ (`maxclassexp.tex:96-97`).
* `Papers.arxiv_2607_21041.exponent_eq_prime_pow_ceil_of_prime_add_one_lt`: for $n > p + 1$,
  $\exp(P) = p^{\lceil (n - 1) / (p - 1) \rceil}$ (`maxclassexp.tex:41-42, 92-97`).
* `Papers.arxiv_2607_21041.theorem_one`: complete Theorem 1 covering $n > p + 1$, $n = p + 1$,
  and $3 \le n \le p$ (including both exponent-$p$ and exponent-$p^2$ witnesses).
* `Papers.arxiv_2607_21041.MaximalClassThreeFive`: explicit maximal-class $3$-group of order
  $3^5$ ($n = 5 > 3 + 1$) and exponent $3^2 = 9$ certifying joint non-vacuity of the $n > p + 1$
  regime.

## Source correspondence

* `maxclassexp.tex`, Theorem 1 (lines 40–44) and Section 3
  (lines 92–98).

## Formalization Notes

* None in this module.
-/

public section

namespace Papers.arxiv_2607_21041

open Subgroup
open scoped commutatorElement

/-! ### 1. Lower-Central Power Descent for $n > p + 1$ -/

private def leftCommSubgroup {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (g : G) :
    Subgroup G where
  carrier := { x : G | ⁅x, g⁆ ∈ N }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, commutatorElement_mul_left_eq_conj_mul]
    exact mul_mem ((inferInstance : N.Normal).conj_mem _ hb a) ha
  inv_mem' {a} ha := by
    have h1 : ⁅g, a⁆ * (a * ⁅g, a⁻¹⁆ * a⁻¹) = 1 := by simp [commutatorElement_def, mul_assoc]
    have hga : ⁅g, a⁆ ∈ N := by rw [← commutatorElement_inv]; exact inv_mem ha
    have hconj : a * ⁅g, a⁻¹⁆ * a⁻¹ ∈ N := eq_inv_of_mul_eq_one_right h1 ▸ inv_mem hga
    have hga_inv : ⁅g, a⁻¹⁆ ∈ N := by
      simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem _ hconj a⁻¹
    rw [Set.mem_ofPred_eq, ← commutatorElement_inv]
    exact inv_mem hga_inv

private lemma zpow_comm_mem_of_comm_mem {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {x g : G} (hx : ⁅x, g⁆ ∈ N) (c : ℤ) : ⁅x ^ c, g⁆ ∈ N := by
  have hle : Subgroup.zpowers x ≤ leftCommSubgroup N g := Subgroup.zpowers_le.mpr hx
  exact hle (Subgroup.mem_zpowers_iff.mpr ⟨c, rfl⟩)

private lemma mem_lowerCentralSeries_sup_ker_of_surjective {F P : Type*} [Group F] [Group P]
    {π : F →* P} (hπ : Function.Surjective π) {m : ℕ} {w : F}
    (hw : π w ∈ (⊤ : Subgroup P).lowerCentralSeries m) :
    w ∈ (⊤ : Subgroup F).lowerCentralSeries m ⊔ π.ker := by
  have hmap : ((⊤ : Subgroup F).lowerCentralSeries m).map π =
      (⊤ : Subgroup P).lowerCentralSeries m := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective π hπ]
  rw [← hmap] at hw; obtain ⟨u, hu, hu_eq⟩ := hw
  have hr : u⁻¹ * w ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hu_eq, inv_mul_cancel]
  rw [show w = u * (u⁻¹ * w) from (mul_inv_cancel_left u w).symm]
  exact Subgroup.mul_mem_sup hu hr

private lemma closure_pair_lowerCentralSeries_le {G : Type*} [Group G] {x y : G} {d : ℕ}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries d) :
    ∀ {m : ℕ}, 1 ≤ m → (Subgroup.closure ({x, y} : Set G)).lowerCentralSeries m ≤
      (⊤ : Subgroup G).lowerCentralSeries (d + m) := fun {m} hm ↦
  Nat.le_induction
    (by rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
        refine Subgroup.commutator_closure_pair_le_of_normal ?_
        rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y))
    (fun k _ ih ↦ by
      rw [Subgroup.lowerCentralSeries_succ, show d + (k + 1) = (d + k) + 1 by omega,
        Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mono ih le_top) m hm

private lemma hallPetrescu_prod_mem_of_lowerCentralSeries {G : Type*} [Group G] {p d : ℕ}
    (hp : p.Prime) (hp2 : 2 ≤ p) {M : Subgroup G}
    (hbot : (⊤ : Subgroup G).lowerCentralSeries (d + p - 1) ≤ M)
    (hih : ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries (d + 1), z ^ p ∈ M)
    {x y : G} (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries d) {c : ℕ → G}
    (hc : ∀ k, 2 ≤ k → k ≤ p →
      c k ∈ (Subgroup.closure ({x, y} : Set G)).lowerCentralSeries (k - 1)) :
    ((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod ∈ M := by
  refine list_prod_mem fun z hz ↦ ?_
  obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hz
  obtain ⟨i, hi_lt, rfl⟩ := List.mem_range'.mp hk_mem
  set k := 2 + 1 * i; have hkp : k ≤ p := by omega
  have hck := closure_pair_lowerCentralSeries_le hx (by omega : 1 ≤ k - 1) (hc k (by omega) hkp)
  rcases eq_or_lt_of_le hkp with hk_eq | hk_lt
  · exact pow_mem (hbot (by rwa [show d + p - 1 = d + (k - 1) by omega])) _
  · obtain ⟨q, hq⟩ := hp.dvd_choose_self (by omega) hk_lt
    rw [hq, pow_mul]
    exact pow_mem (hih (c k) ((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega) hck)) q

private lemma pow_prime_mem_lowerCentralSeries_pred_of_prime_add_one_lt
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n)
    (x : P) : x ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (p - 1) := by
  let Np := (⊤ : Subgroup P).lowerCentralSeries p
  let Qp := P ⧸ Np
  have hQp : IsMaximalClassPGroup p Qp := hP.quotient_lowerCentralSeries hcard (by omega) (by omega)
  have hcardQp : Nat.card Qp = p ^ (p + 1) :=
    hP.natCard_quotient_lowerCentralSeries hcard (by omega) (by omega)
  obtain ⟨hallQ, -⟩ := exponent_quotient_last_eq_prime_of_le_prime_add_one hp2 hQp hcardQp le_rfl
  let q := QuotientGroup.mk' Np
  have hqx : q (x ^ p) ∈ (⊤ : Subgroup Qp).lowerCentralSeries (p - 1) := by
    rw [map_pow]; simpa [show p + 1 - 2 = p - 1 by omega] using hallQ (q x)
  have hmem := mem_lowerCentralSeries_sup_ker_of_surjective (QuotientGroup.mk'_surjective Np) hqx
  rw [QuotientGroup.ker_mk',
    sup_eq_left.mpr ((⊤ : Subgroup P).lowerCentralSeries_antitone (by omega : p - 1 ≤ p))] at hmem
  exact hmem

private lemma lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n)
    {d : ℕ} (hd1 : 1 ≤ d) {y : P} (hy : y ∈ (⊤ : Subgroup P).lowerCentralSeries d) :
    y ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (d + p - 1) := by
  have hp : p.Prime := Fact.out
  have hcl : Group.nilpotencyClass P = n - 1 := hP.nilpotencyClass_eq_of_natCard_eq_pow hcard
  have : Group.IsNilpotent P := hP.isNilpotent
  have hbotP : (⊤ : Subgroup P).lowerCentralSeries (n - 1) = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcl.le
  have hpowP := pow_prime_mem_lowerCentralSeries_pred_of_prime_add_one_lt hp2 hP hcard hn_gt
  have hdesc : ∀ s : ℕ, s ≤ n - 2 →
      ∀ z ∈ (⊤ : Subgroup P).lowerCentralSeries (n - 1 - s),
        z ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (n - 1 - s + p - 1) := fun s ↦ by
    induction s with
    | zero => intro _ z hz; rw [Nat.sub_zero, hbotP, Subgroup.mem_bot] at hz; simp [hz]
    | succ s ih =>
      intro hs; let m := n - 1 - (s + 1); let M := (⊤ : Subgroup P).lowerCentralSeries (m + p - 1)
      have hih : ∀ z ∈ (⊤ : Subgroup P).lowerCentralSeries (m + 1), z ^ p ∈ M := fun z hz ↦ by
        rw [show m + 1 = n - 1 - s by omega] at hz
        exact (⊤ : Subgroup P).lowerCentralSeries_antitone (by omega) (ih (by omega) z hz)
      let K : Subgroup P :=
        { carrier := { z : P | z ∈ (⊤ : Subgroup P).lowerCentralSeries m ∧ z ^ p ∈ M }
          one_mem' := ⟨one_mem _, by rw [one_pow]; exact one_mem _⟩
          mul_mem' := fun {a b} ha hb ↦ by
            obtain ⟨c, hc, hhp⟩ := Group.exists_hallPetrescu a b p
            refine ⟨mul_mem ha.1 hb.1, ?_⟩; rw [eq_mul_inv_of_mul_eq hhp.symm]
            exact mul_mem (mul_mem ha.2 hb.2) (inv_mem
              (hallPetrescu_prod_mem_of_lowerCentralSeries hp (by omega) le_rfl hih ha.1 hc))
          inv_mem' := fun {a} ha ↦ ⟨inv_mem ha.1, by rw [inv_pow]; exact inv_mem ha.2⟩ }
      have hlcs_le : (⊤ : Subgroup P).lowerCentralSeries m ≤ K := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]; intro u hu a _
        have hua : ⁅u, a⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries m := by
          rw [show m = (m - 1) + 1 by omega, Subgroup.lowerCentralSeries_succ]
          exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top a)
        obtain ⟨c, hc, hhp⟩ := Group.exists_commutator_pow_hallPetrescu u a p
        have hcomm : ⁅u, a ^ p⁆ ∈ M := by
          have hcm := Subgroup.commutator_lowerCentralSeries_le (G := P) (m - 1) (p - 1)
          rw [show m - 1 + (p - 1) + 1 = m + p - 1 by omega] at hcm
          exact hcm (Subgroup.commutator_mem_commutator hu (hpowP a))
        refine ⟨hua, ?_⟩; rw [eq_mul_inv_of_mul_eq hhp.symm]
        exact mul_mem hcomm
          (inv_mem (hallPetrescu_prod_mem_of_lowerCentralSeries hp (by omega) le_rfl hih hua hc))
      exact fun z hz ↦ (hlcs_le hz).2
  by_cases hdn : n - 1 ≤ d
  · have hy1 := (⊤ : Subgroup P).lowerCentralSeries_antitone hdn hy
    rw [hbotP, Subgroup.mem_bot] at hy1; simp [hy1]
  · rw [show d = n - 1 - (n - 1 - d) by omega] at hy ⊢; exact hdesc (n - 1 - d) (by omega) y hy

/-! ### 2. Non-Triviality of $s_1^p$ Modulo $P_{p+1}$ and Equal $2$-Step Centralizers -/

private lemma pow_prime_mem_lowerCentralSeries_of_notMem_twoStepCentralizer
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n)
    {g : P} (hg : g ∉ Group.twoStepCentralizer P (p - 1)) :
    g ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries p := by
  have hp : p.Prime := Fact.out; have : Finite P := hP.finite
  have hgp := pow_prime_mem_lowerCentralSeries_pred_of_prime_add_one_lt hp2 hP hcard hn_gt g
  by_contra hnot
  have hgen := hP.lowerCentralSeries_eq_sup_zpowers hcard (by omega : 1 ≤ p - 1)
    (by omega : p - 1 ≤ n - 2) hgp (by rwa [show p - 1 + 1 = p by omega])
  have hcomm : ⁅g ^ p, g⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries ((p - 1) + 2) := by
    rw [commutatorElement_eq_one_iff_mul_comm.mpr ((Commute.refl g).pow_left p)]; exact one_mem _
  have hmem : g ∈ Group.twoStepCentralizer P (p - 1) := by
    rw [Group.mem_twoStepCentralizer_iff]; intro x hx
    let K := leftCommSubgroup ((⊤ : Subgroup P).lowerCentralSeries ((p - 1) + 2)) g
    have hle : (⊤ : Subgroup P).lowerCentralSeries p ⊔ Subgroup.zpowers (g ^ p) ≤ K := by
      rw [sup_le_iff, Subgroup.zpowers_le]; refine ⟨fun z hz ↦ ?_, hcomm⟩
      change ⁅z, g⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries ((p - 1) + 2)
      rw [show (p - 1) + 2 = p + 1 by omega, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)
    exact hle (by rwa [show (p - 1) + 1 = p by omega] at hgen ▸ hx)
  exact hg hmem

private lemma sq_notMem_firstTwoStepCentralizer {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {P : Type*} [Group P] (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n)
    (hn4 : 4 ≤ n) {s : P} (hs : s ∉ Group.firstTwoStepCentralizer P) :
    s ^ 2 ∉ Group.firstTwoStepCentralizer P := fun hsq ↦ by
  have hp : p.Prime := Fact.out; have : Finite P := hP.finite
  let H₁ := Group.firstTwoStepCentralizer P
  have hord1 : orderOf (QuotientGroup.mk (s := H₁) s) ∣ p := by
    have hcardQ1 : Nat.card (P ⧸ H₁) = p := by
      rw [← Subgroup.index_eq_card, hP.index_firstTwoStepCentralizer hcard hn4]
    exact hcardQ1 ▸ orderOf_dvd_natCard _
  have hord2 : orderOf (QuotientGroup.mk (s := H₁) s) ∣ 2 :=
    orderOf_dvd_iff_pow_eq_one.mpr
      (by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hsq)
  have hcop : p.Coprime 2 :=
    hp.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
  have hdvd1 : orderOf (QuotientGroup.mk (s := H₁) s) ∣ 1 :=
    hcop.gcd_eq_one ▸ Nat.dvd_gcd hord1 hord2
  rw [Nat.dvd_one, orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at hdvd1
  exact hs hdvd1

private lemma blackburnSeq_zero_pow_prime_notMem_lowerCentralSeries
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n)
    {s s₁ : P} (hs₁ : s₁ ∈ Group.firstTwoStepCentralizer P) (hs₁_not : s₁ ∉ commutator P)
    (hs1 : s ∉ Group.firstTwoStepCentralizer P) (hs2 : s ∉ Group.twoStepCentralizer P (n - 3)) :
    s₁ ^ p ∉ (⊤ : Subgroup P).lowerCentralSeries p := by
  classical
  have hp : p.Prime := Fact.out; have hp_odd := hp.odd_of_ne_two (by omega)
  have : Finite P := hP.finite
  let Np := (⊤ : Subgroup P).lowerCentralSeries p
  let Qp := P ⧸ Np
  let q := QuotientGroup.mk' Np
  have hQp : IsMaximalClassPGroup p Qp := hP.quotient_lowerCentralSeries hcard (by omega) (by omega)
  have hcardQp : Nat.card Qp = p ^ (p + 1) :=
    hP.natCard_quotient_lowerCentralSeries hcard (by omega) (by omega)
  have : Group.IsNilpotent Qp := hQp.isNilpotent
  have hclQp : (⊤ : Subgroup Qp).lowerCentralSeries p = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr
      (by simpa using (hQp.nilpotencyClass_eq_of_natCard_eq_pow hcardQp).le)
  have hpowQp : ∀ z ∈ (⊤ : Subgroup Qp).lowerCentralSeries 1, z ^ p = 1 := fun z hz ↦ by
    have hmap : ((⊤ : Subgroup P).lowerCentralSeries 1).map q =
        (⊤ : Subgroup Qp).lowerCentralSeries 1 := by
      rw [Subgroup.map_lowerCentralSeries,
        Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective Np)]
    rw [← hmap] at hz; obtain ⟨y, hy, rfl⟩ := hz
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    simpa [show 1 + p - 1 = p by omega] using
      lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt le_rfl hy
  have hK_Qp : ∀ k, 1 ≤ k → k ≤ p - 2 →
      Group.twoStepCentralizer Qp k = Group.firstTwoStepCentralizer Qp := fun k hk1 hk2 ↦ by
    have hNk : Np ≤ (⊤ : Subgroup P).lowerCentralSeries (k + 2) :=
      (⊤ : Subgroup P).lowerCentralSeries_antitone (by omega)
    have hN3 : Np ≤ (⊤ : Subgroup P).lowerCentralSeries 3 :=
      (⊤ : Subgroup P).lowerCentralSeries_antitone (by omega)
    have heq : Group.twoStepCentralizer P k = Group.firstTwoStepCentralizer P := by
      simpa [Nat.add_sub_cancel] using
        twoStepCentralizer_eq_firstTwoStepCentralizer_prelim hp2 hP hcard (by omega)
          (i := k + 1) (by omega) (by omega)
    rw [← Group.map_twoStepCentralizer_mk' hNk, ← Group.map_firstTwoStepCentralizer_mk' hN3, heq]
  let u : P := if s * s₁ ∈ Group.twoStepCentralizer P (n - 3) then s ^ 2 else s
  let t : P := u * s₁
  have hu_H1 : u ∉ Group.firstTwoStepCentralizer P := by
    dsimp only [u]; split_ifs
    · exact sq_notMem_firstTwoStepCentralizer hp2 hP hcard (by omega) hs1
    · exact hs1
  have hs_Kp : s ∉ Group.twoStepCentralizer P (p - 1) := by
    rcases eq_or_lt_of_le (by omega : p + 2 ≤ n) with hnp2 | hnp3
    · rwa [show p - 1 = n - 3 by omega]
    · have heq := twoStepCentralizer_eq_firstTwoStepCentralizer_prelim hp2 hP hcard (by omega)
        (i := p) (by omega) (by omega)
      rwa [heq]
  have hsp_Np : s ^ p ∈ Np :=
    pow_prime_mem_lowerCentralSeries_of_notMem_twoStepCentralizer hp2 hP hcard hn_gt hs_Kp
  have hup_Np : u ^ p ∈ Np := by
    dsimp only [u]; split_ifs
    · rw [← pow_mul, mul_comm 2 p, pow_mul]; exact pow_mem hsp_Np 2
    · exact hsp_Np
  have ht_Kp : t ∉ Group.twoStepCentralizer P (p - 1) := by
    rcases eq_or_lt_of_le (by omega : p + 2 ≤ n) with hnp2 | hnp3
    · rw [show p - 1 = n - 3 by omega]; dsimp only [t, u]; split_ifs with hss1
      · intro ht2
        have hmul : (s ^ 2 * s₁) * (s * s₁)⁻¹ ∈ Group.twoStepCentralizer P (n - 3) :=
          mul_mem ht2 (inv_mem hss1)
        have heq : (s ^ 2 * s₁) * (s * s₁)⁻¹ = s := by group
        rw [heq] at hmul; exact hs2 hmul
      · exact hss1
    · have heq := twoStepCentralizer_eq_firstTwoStepCentralizer_prelim hp2 hP hcard (by omega)
        (i := p) (by omega) (by omega)
      rw [heq]; intro ht1; have hmul : (u * s₁) * s₁⁻¹ ∈ Group.firstTwoStepCentralizer P :=
        mul_mem ht1 (inv_mem hs₁)
      rw [mul_inv_cancel_right] at hmul; exact hu_H1 hmul
  have htp_Np : t ^ p ∈ Np :=
    pow_prime_mem_lowerCentralSeries_of_notMem_twoStepCentralizer hp2 hP hcard hn_gt ht_Kp
  have hqu_p : (q u) ^ p = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hup_Np
  have hqt_p : (q u * q s₁) ^ p = 1 := by
    rw [← map_mul, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact htp_Np
  have hqs1_H1 : q s₁ ∈ Group.firstTwoStepCentralizer Qp := by
    rw [← Group.map_firstTwoStepCentralizer_mk'
      ((⊤ : Subgroup P).lowerCentralSeries_antitone (by omega : 3 ≤ p))]
    exact Subgroup.mem_map_of_mem q hs₁
  have hqs1_not_comm : q s₁ ∉ commutator Qp := fun hmem ↦ by
    have hmap : (commutator P).map q = commutator Qp := by
      rw [← Subgroup.top_lowerCentralSeries_one, ← Subgroup.top_lowerCentralSeries_one,
        Subgroup.map_lowerCentralSeries,
        Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective Np)]
    rw [← hmap, Subgroup.mem_map] at hmem; obtain ⟨z, hz, hzq⟩ := hmem
    have hker : z⁻¹ * s₁ ∈ Np := by
      rw [← QuotientGroup.ker_mk' Np, MonoidHom.mem_ker, map_mul, map_inv, hzq, inv_mul_cancel]
    have hNp_comm : Np ≤ commutator P := by
      rw [← Subgroup.top_lowerCentralSeries_one]
      exact (⊤ : Subgroup P).lowerCentralSeries_antitone (by omega)
    exact hs₁_not (by simpa using mul_mem hz (hNp_comm hker))
  have hqu_not_H1 : q u ∉ Group.firstTwoStepCentralizer Qp := fun hmem ↦ by
    have hcom := Group.comap_firstTwoStepCentralizer_mk'
      ((⊤ : Subgroup P).lowerCentralSeries_antitone (by omega : 3 ≤ p))
    exact hu_H1 (hcom ▸ Subgroup.mem_comap.mpr hmem)
  have hqu_not_Kp : q u ∉ Group.twoStepCentralizer Qp (p + 1 - 3) := by
    rw [show p + 1 - 3 = p - 2 by omega, hK_Qp (p - 2) (by omega) le_rfl]; exact hqu_not_H1
  have hb_ne1 : Group.blackburnSeq (q u) (q s₁) (p - 1) ≠ 1 := by
    have hb := hQp.blackburnSeq_mem_and_notMem_lowerCentralSeries hp_odd hcardQp (by omega)
      hqs1_H1 hqs1_not_comm hqu_not_H1 hqu_not_Kp (by omega : 1 ≤ p - 1)
      (by omega : p - 1 ≤ p + 1 - 2)
    intro h1; rw [h1] at hb; exact hb.2 (one_mem _)
  have hcomm_p2 : ⁅Group.blackburnSeq (q u) (q s₁) (p - 2), q s₁⁆ = 1 := by
    rw [← Subgroup.mem_bot, ← hclQp]
    have hmem2 : q s₁ ∈ Group.twoStepCentralizer Qp (p - 2) := by
      rw [hK_Qp (p - 2) (by omega) le_rfl]; exact hqs1_H1
    have h1 := Group.mem_twoStepCentralizer_iff.mp hmem2 _
      (Group.blackburnSeq_mem_lowerCentralSeries (q u) (q s₁) (p - 2))
    rwa [show p - 2 + 2 = p by omega] at h1
  have hcomm_j : ∀ j, 1 ≤ j → j ≤ p - 3 →
      ⁅Group.blackburnSeq (q u) (q s₁) j, q s₁⁆ ∈ (⊤ : Subgroup Qp).lowerCentralSeries (j + 2) :=
    fun j hj1 hj3 ↦ by
      have hmemj : q s₁ ∈ Group.twoStepCentralizer Qp j := by
        rw [hK_Qp j hj1 (by omega)]; exact hqs1_H1
      exact Group.mem_twoStepCentralizer_iff.mp hmemj _
        (Group.blackburnSeq_mem_lowerCentralSeries (q u) (q s₁) j)
  obtain ⟨E, K, hE_dvd, hHP⟩ := hallPetrescu_pow_prime_of_lowerCentralSeries_eq_bot hp2
  have heq := hHP hclQp hpowQp hcomm_j
  rw [hqu_p, hqt_p, hcomm_p2, one_zpow, mul_one, one_mul, one_mul] at heq
  intro hs1p_Np
  have hqs1_p : (q s₁) ^ p = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hs1p_Np
  rw [hqs1_p] at heq
  let b := Group.blackburnSeq (q u) (q s₁) (p - 1)
  have hb_cent : b ∈ Subgroup.center Qp := by
    have hZ : Subgroup.center Qp = (⊤ : Subgroup Qp).lowerCentralSeries (p - 1) := by
      simpa [Subgroup.upperCentralSeries_one, show p + 1 - 1 - 1 = p - 1 by omega] using
        hQp.upperCentralSeries_eq_lowerCentralSeries hcardQp (j := 1) (by omega)
    rw [hZ]; exact Group.blackburnSeq_mem_lowerCentralSeries (q u) (q s₁) (p - 1)
  have hbp : b ^ p = 1 := by
    let z : ↥(Subgroup.center Qp) := ⟨b, hb_cent⟩
    have hz : z ^ p = z ^ Nat.card ↥(Subgroup.center Qp) :=
      congrArg (z ^ ·) hQp.natCard_center.symm
    exact congrArg Subtype.val (hz.trans pow_card_eq_one')
  have hord_b : orderOf b = p :=
    (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hbp)).resolve_left
      (orderOf_eq_one_iff.not.mpr hb_ne1)
  have hdvd_E : (p : ℤ) ∣ E := hord_b ▸ orderOf_dvd_iff_zpow_eq_one.mpr heq.symm
  have hdvd_1 : (p : ℤ) ∣ 1 := by
    have h1 := dvd_sub hE_dvd hdvd_E; simpa using h1
  exact absurd (Int.le_of_dvd (by decide) hdvd_1) (by omega)

private lemma commutator_pow_prime_closure_le_zero {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {P : Type*} [Group P] (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n)
    (hn_gt : p + 1 < n) {s s₁ : P} (hs₁ : s₁ ∈ Group.firstTwoStepCentralizer P) :
    ∀ {r : ℕ}, 1 ≤ r →
      (Subgroup.closure ({⁅s, s₁⁆, s₁⁻¹} : Set P)).lowerCentralSeries r ≤
        (⊤ : Subgroup P).lowerCentralSeries (r + 2) := by
  have hp : p.Prime := Fact.out; have hp_odd := hp.odd_of_ne_two (by omega)
  have hcomm1 : ⁅⁅s, s₁⁆, s₁⁻¹⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries 3 := by
    have hle := hP.commutator_firstTwoStepCentralizer_lowerCentralSeries_le hp_odd hcard
      (by omega : 4 ≤ n) (by decide : 1 ≤ 1) (by omega : 1 ≤ n - 4)
    rw [Subgroup.commutator_comm] at hle
    have hmem1 : ⁅s, s₁⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries 1 := by
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top s) (Subgroup.mem_top s₁)
    exact hle (Subgroup.commutator_mem_commutator hmem1 (inv_mem hs₁))
  intro r hr
  refine Nat.le_induction ?_ (fun k _ ih ↦ ?_) r hr
  · rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
    exact Subgroup.commutator_closure_pair_le_of_normal hcomm1
  · rw [Subgroup.lowerCentralSeries_succ, show k + 1 + 2 = (k + 2) + 1 by omega,
      Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mono ih le_top

private lemma commutator_pow_prime_closure_le_succ {G : Type*} [Group G] {u v : G} {d₀ d₁ : ℕ}
    (hu : u ∈ (⊤ : Subgroup G).lowerCentralSeries d₀)
    (hv : v ∈ (⊤ : Subgroup G).lowerCentralSeries d₁) :
    ∀ {r : ℕ}, 1 ≤ r →
      (Subgroup.closure ({u, v} : Set G)).lowerCentralSeries r ≤
        (⊤ : Subgroup G).lowerCentralSeries (d₀ + d₁ + r) := fun {r} hr ↦
  Nat.le_induction
    (by rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
        refine Subgroup.commutator_closure_pair_le_of_normal ?_
        have hcm := Subgroup.commutator_lowerCentralSeries_le (G := G) d₀ d₁
        exact hcm (Subgroup.commutator_mem_commutator hu hv))
    (fun k _ ih ↦ by
      rw [Subgroup.lowerCentralSeries_succ, show d₀ + d₁ + (k + 1) = (d₀ + d₁ + k) + 1 by omega,
        Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mono ih le_top) r hr

private lemma blackburnSeq_pow_prime_mem_and_notMem
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n)
    {s s₁ : P} (hs₁ : s₁ ∈ Group.firstTwoStepCentralizer P) (hs₁_not : s₁ ∉ commutator P)
    (hs1 : s ∉ Group.firstTwoStepCentralizer P) (hs2 : s ∉ Group.twoStepCentralizer P (n - 3)) :
    ∀ j : ℕ, j ≤ n - p - 1 →
      Group.blackburnSeq s s₁ j ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (j + p - 1) ∧
        Group.blackburnSeq s s₁ j ^ p ∉ (⊤ : Subgroup P).lowerCentralSeries (j + p) := by
  have hp : p.Prime := Fact.out; have hp_odd := hp.odd_of_ne_two (by omega)
  have : Finite P := hP.finite
  intro j; induction j with
  | zero =>
    intro _
    refine ⟨by simpa using
        pow_prime_mem_lowerCentralSeries_pred_of_prime_add_one_lt hp2 hP hcard hn_gt s₁, ?_⟩
    simpa using blackburnSeq_zero_pow_prime_notMem_lowerCentralSeries hp2 hP hcard hn_gt hs₁
      hs₁_not hs1 hs2
  | succ j ih =>
    intro hj
    obtain ⟨ih_mem, ih_not⟩ := ih (by omega)
    let u := Group.blackburnSeq s s₁ j
    have hmem_succ : Group.blackburnSeq s s₁ (j + 1) ^ p ∈
        (⊤ : Subgroup P).lowerCentralSeries (j + 1 + p - 1) :=
      lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt (by omega : 1 ≤ j + 1)
        (Group.blackburnSeq_mem_lowerCentralSeries s s₁ (j + 1))
    refine ⟨hmem_succ, fun hsucc_not ↦ ?_⟩
    have hgen := hP.lowerCentralSeries_eq_sup_zpowers hcard (by omega : 1 ≤ j + p - 1)
      (by omega : j + p - 1 ≤ n - 2) ih_mem (by rwa [show j + p - 1 + 1 = j + p by omega])
    have hs_not_j : s ∉ Group.twoStepCentralizer P (j + p - 1) := by
      rcases eq_or_lt_of_le (by omega : j + p - 1 ≤ n - 3) with h_eq | h_lt
      · rwa [h_eq]
      · rw [twoStepCentralizer_eq_firstTwoStepCentralizer_prelim hp2 hP hcard (by omega) (by omega)
          (by omega)]; exact hs1
    have hcomm_not : ⁅u ^ p, s⁆ ∉ (⊤ : Subgroup P).lowerCentralSeries (j + p + 1) := by
      intro hc
      have hc' : ⁅u ^ p, s⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries ((j + p - 1) + 2) := by
        simpa [show (j + p - 1) + 2 = j + p + 1 by omega] using hc
      have hs_in : s ∈ Group.twoStepCentralizer P (j + p - 1) := by
        rw [Group.mem_twoStepCentralizer_iff]; intro y hy
        rw [hgen, show (j + p - 1) + 1 = j + p by omega, ← SetLike.mem_coe,
          Subgroup.normal_mul] at hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hy
        obtain ⟨c, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
        have hcomm_a : ⁅a, s⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries ((j + p - 1) + 2) := by
          rw [show (j + p - 1) + 2 = (j + p) + 1 by omega, Subgroup.lowerCentralSeries_succ]
          exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top s)
        let K := (⊤ : Subgroup P).lowerCentralSeries ((j + p - 1) + 2)
        have hcomm_z : ⁅(u ^ p) ^ c, s⁆ ∈ K := zpow_comm_mem_of_comm_mem K hc' c
        rw [commutatorElement_mul_left_eq_conj_mul]
        exact mul_mem ((inferInstance : K.Normal).conj_mem _ hcomm_z a) hcomm_a
      exact hs_not_j hs_in
    obtain ⟨c, hc_mem, hhp⟩ := Group.exists_commutator_pow_hallPetrescu s u p
    have hprod_mem : ((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod ∈
        (⊤ : Subgroup P).lowerCentralSeries (j + p + 1) := by
      refine list_prod_mem fun z hz ↦ ?_
      obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hz
      obtain ⟨i, hi_lt, rfl⟩ := List.mem_range'.mp hk_mem
      set k := 2 + 1 * i; have hkp : k ≤ p := by omega
      have hck_mem := hc_mem k (by omega) hkp
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
      · have hck0 : c k ∈
            (Subgroup.closure ({⁅s, s₁⁆, s₁⁻¹} : Set P)).lowerCentralSeries (k - 1) := by
          simpa [u, Group.blackburnSeq_zero] using hck_mem
        have hck_r : c k ∈ (⊤ : Subgroup P).lowerCentralSeries (k - 1 + 2) :=
          commutator_pow_prime_closure_le_zero hp2 hP hcard hn_gt hs₁
            (by omega : 1 ≤ k - 1) hck0
        rcases eq_or_lt_of_le hkp with hk_eq | hk_lt
        · rw [hk_eq] at hck_r ⊢
          exact pow_mem ((⊤ : Subgroup P).lowerCentralSeries_antitone (by omega) hck_r) _
        · obtain ⟨q, hq⟩ := hp.dvd_choose_self (by omega) hk_lt
          rw [hq, pow_mul]
          have hck2 : c k ∈ (⊤ : Subgroup P).lowerCentralSeries 2 :=
            (⊤ : Subgroup P).lowerCentralSeries_antitone (by omega) hck_r
          have hpow2 := lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt
            (by decide : 1 ≤ 2) hck2
          exact pow_mem ((⊤ : Subgroup P).lowerCentralSeries_antitone (by omega) hpow2) q
      · have hsu : ⁅s, u⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries (j + 1) := by
          rw [← commutatorElement_inv]; refine inv_mem ?_
          change ⁅Group.blackburnSeq s s₁ j, s⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries (j + 1)
          rw [← Group.blackburnSeq_succ s s₁ j]
          exact Group.blackburnSeq_mem_lowerCentralSeries s s₁ (j + 1)
        have hck_r : c k ∈ (⊤ : Subgroup P).lowerCentralSeries (j + 1 + j + (k - 1)) :=
          commutator_pow_prime_closure_le_succ hsu
            (inv_mem (Group.blackburnSeq_mem_lowerCentralSeries s s₁ j) :
              (Group.blackburnSeq s s₁ j)⁻¹ ∈ (⊤ : Subgroup P).lowerCentralSeries j)
            (by omega : 1 ≤ k - 1) hck_mem
        rcases eq_or_lt_of_le hkp with hk_eq | hk_lt
        · rw [hk_eq] at hck_r ⊢
          have hle_k : j + p + 1 ≤ j + 1 + j + (p - 1) := by omega
          exact pow_mem ((⊤ : Subgroup P).lowerCentralSeries_antitone hle_k hck_r) _
        · obtain ⟨q, hq⟩ := hp.dvd_choose_self (by omega) hk_lt
          rw [hq, pow_mul]
          have hpow_ck := lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt
            (by omega : 1 ≤ j + 1 + j + (k - 1)) hck_r
          have hle_k : j + p + 1 ≤ j + 1 + j + (k - 1) + p - 1 := by omega
          exact pow_mem ((⊤ : Subgroup P).lowerCentralSeries_antitone hle_k hpow_ck) q
    have hsu_pow : ⁅s, u⁆ ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (j + p + 1) := by
      rw [← commutatorElement_inv, inv_pow]
      refine inv_mem ?_
      change ⁅Group.blackburnSeq s s₁ j, s⁆ ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (j + p + 1)
      rw [← Group.blackburnSeq_succ s s₁ j]
      simpa only [show j + 1 + p = j + p + 1 by omega] using hsucc_not
    have hcomm_mem_hp : ⁅s, u ^ p⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries (j + p + 1) := by
      rw [hhp]; exact mul_mem hsu_pow hprod_mem
    apply hcomm_not
    rw [← commutatorElement_inv s (u ^ p)]
    exact inv_mem hcomm_mem_hp

/-- **Leedham-Green & McKay, Theorem 3.3.5** (`maxclassexp.tex:92-94`): if $P$ is a maximal-class
$p$-group of order $p^n$ with $p > 2$ prime and $n > p + 1$, then all $2$-step centralizers
$K_2, \dots, K_{n-2}$ coincide with $P_1(P)$. -/
theorem twoStepCentralizer_eq_firstTwoStepCentralizer_of_prime_add_one_lt
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 3) :
    Group.twoStepCentralizer P k = Group.firstTwoStepCentralizer P := by
  rcases lt_or_eq_of_le hkn with hk_lt | rfl
  · exact hP.twoStepCentralizer_eq_firstTwoStepCentralizer ((Fact.out : p.Prime).odd_of_ne_two
      (by omega)) hcard (by omega) hk1 (by omega)
  · have hp : p.Prime := Fact.out; have hp_odd := hp.odd_of_ne_two (by omega)
    have : Finite P := hP.finite
    obtain ⟨s, s₁, -, hs₁, hs₁_not, hs1, hs2, hP1, -, -⟩ :=
      exists_preliminary_generators hp2 hP hcard (by omega)
    let j := n - p - 2
    obtain ⟨hup_mem, hup_not⟩ := blackburnSeq_pow_prime_mem_and_notMem hp2 hP hcard hn_gt
      hs₁ hs₁_not hs1 hs2 j (by omega)
    let u := Group.blackburnSeq s s₁ j
    have hup_mem' : u ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (n - 3) := by
      simpa [j, show j + p - 1 = n - 3 by omega] using hup_mem
    have hup_not' : u ^ p ∉ (⊤ : Subgroup P).lowerCentralSeries (n - 2) := by
      simpa [j, show j + p = n - 2 by omega] using hup_not
    have hgen := hP.lowerCentralSeries_eq_sup_zpowers hcard (by omega : 1 ≤ n - 3)
      (by omega : n - 3 ≤ n - 2) hup_mem' (by rwa [show n - 3 + 1 = n - 2 by omega])
    have hcomm_up_s1 : ⁅u ^ p, s₁⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries (n - 1) := by
      rcases eq_or_lt_of_le (by omega : 0 ≤ j) with hj0 | hj1
      · have hj_eq : j = 0 := hj0.symm
        have hu_s1 : u = s₁ := by simp [u, hj_eq]
        rw [hu_s1, commutatorElement_eq_one_iff_mul_comm.mpr ((Commute.refl s₁).pow_left p)]
        exact one_mem _
      · have hs1_j : s₁ ∈ Group.twoStepCentralizer P j := by
          have heq := twoStepCentralizer_eq_firstTwoStepCentralizer_prelim hp2 hP hcard (by omega)
            (i := j + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at heq; rwa [heq]
        have hs1_u : ⁅s₁, u⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries (j + 2) := by
          rw [← commutatorElement_inv]; refine inv_mem ?_
          exact Group.mem_twoStepCentralizer_iff.mp hs1_j u
            (Group.blackburnSeq_mem_lowerCentralSeries s s₁ j)
        obtain ⟨c, hc_mem, hhp⟩ := Group.exists_commutator_pow_hallPetrescu s₁ u p
        have hs1u_pow : ⁅s₁, u⁆ ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (n - 1) := by
          simpa [j, show j + 2 + p - 1 = n - 1 by omega] using
            lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt
              (by omega : 1 ≤ j + 2) hs1_u
        have hprod : ((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod ∈
            (⊤ : Subgroup P).lowerCentralSeries (n - 1) := by
          refine list_prod_mem fun z hz ↦ ?_
          obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hz
          obtain ⟨i, hi_lt, rfl⟩ := List.mem_range'.mp hk_mem
          set k := 2 + 1 * i; have hkp : k ≤ p := by omega
          have hck_r : c k ∈ (⊤ : Subgroup P).lowerCentralSeries (j + 2 + j + (k - 1)) :=
            commutator_pow_prime_closure_le_succ hs1_u
              (inv_mem (Group.blackburnSeq_mem_lowerCentralSeries s s₁ j) :
                (Group.blackburnSeq s s₁ j)⁻¹ ∈ (⊤ : Subgroup P).lowerCentralSeries j)
              (by omega : 1 ≤ k - 1) (hc_mem k (by omega) hkp)
          have hn_sub : n - 1 = j + p + 1 := by omega
          rcases eq_or_lt_of_le hkp with hk_eq | hk_lt
          · rw [hk_eq] at hck_r ⊢
            have hle_k : n - 1 ≤ j + 2 + j + (p - 1) := by omega
            exact pow_mem ((⊤ : Subgroup P).lowerCentralSeries_antitone hle_k hck_r) _
          · obtain ⟨q, hq⟩ := hp.dvd_choose_self (by omega) hk_lt
            rw [hq, pow_mul]
            have hpow_ck := lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt
              (by omega : 1 ≤ j + 2 + j + (k - 1)) hck_r
            have hle_k : n - 1 ≤ j + 2 + j + (k - 1) + p - 1 := by omega
            exact pow_mem ((⊤ : Subgroup P).lowerCentralSeries_antitone hle_k hpow_ck) q
        rw [← commutatorElement_inv, hhp]; exact inv_mem (mul_mem hs1u_pow hprod)
    have hs1_n3 : s₁ ∈ Group.twoStepCentralizer P (n - 3) := by
      rw [Group.mem_twoStepCentralizer_iff]; intro y hy
      rw [hgen, show (n - 3) + 1 = n - 2 by omega, ← SetLike.mem_coe,
        Subgroup.normal_mul] at hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hy
      obtain ⟨c, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
      let K := (⊤ : Subgroup P).lowerCentralSeries (n - 1)
      have hcomm_a : ⁅a, s₁⁆ ∈ K := by
        dsimp only [K]; rw [show n - 1 = (n - 2) + 1 by omega, Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top s₁)
      have hcomm_z : ⁅(u ^ p) ^ c, s₁⁆ ∈ K := zpow_comm_mem_of_comm_mem K hcomm_up_s1 c
      rw [show (n - 3) + 2 = n - 1 by omega, commutatorElement_mul_left_eq_conj_mul]
      exact mul_mem ((inferInstance : K.Normal).conj_mem _ hcomm_z a) hcomm_a
    have hP1_le : Group.firstTwoStepCentralizer P ≤ Group.twoStepCentralizer P (n - 3) := by
      rw [← maximalClassSeries_one, hP1, sup_le_iff, Subgroup.zpowers_le]
      exact ⟨Group.commutator_le_twoStepCentralizer P (n - 3), hs1_n3⟩
    refine (Subgroup.eq_of_le_of_card_ge hP1_le ?_).symm
    rw [hP.natCard_firstTwoStepCentralizer hcard (by omega),
      hP.natCard_twoStepCentralizer hcard (by omega) (by omega) le_rfl]

/-! ### 3. Power Structure $P_i^p = P_{i + p - 1}$ and Theorem 1 -/

private lemma maximalClassSeries_one_agemo_le
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n) :
    (maximalClassSeries P 1).agemo p 1 ≤ maximalClassSeries P p := by
  have hp : p.Prime := Fact.out
  obtain ⟨s, s₁, -, hs₁, hs₁_not, hs1, hs2, hP1, -, -⟩ :=
    exists_preliminary_generators hp2 hP hcard (by omega)
  rw [Subgroup.agemo_le_iff]; intro x hx
  rw [pow_one]
  rw [hP1, ← SetLike.mem_coe, Subgroup.normal_mul] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
  obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  obtain ⟨c, hc_mem, hhp⟩ := Group.exists_hallPetrescu a (s₁ ^ r) p
  have ha_p : a ^ p ∈ maximalClassSeries P p := by
    rw [maximalClassSeries_of_two_le P (by omega : 2 ≤ p)]
    rw [← Subgroup.top_lowerCentralSeries_one] at ha
    have h1 := lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt le_rfl ha
    rw [show 1 + p - 1 = p by omega] at h1
    exact (⊤ : Subgroup P).lowerCentralSeries_antitone (by omega : p - 1 ≤ p) h1
  have hs1r_p : (s₁ ^ r) ^ p ∈ maximalClassSeries P p := by
    have hs1_p : s₁ ^ p ∈ maximalClassSeries P p := by
      rw [maximalClassSeries_of_two_le P (by omega : 2 ≤ p)]
      exact pow_prime_mem_lowerCentralSeries_pred_of_prime_add_one_lt hp2 hP hcard hn_gt s₁
    rw [← zpow_natCast, ← zpow_mul, mul_comm r (p : ℤ), zpow_mul, zpow_natCast]
    exact zpow_mem hs1_p r
  have hcl_le : ∀ {m : ℕ}, 1 ≤ m →
      (Subgroup.closure ({a, s₁ ^ r} : Set P)).lowerCentralSeries m ≤
        (⊤ : Subgroup P).lowerCentralSeries (m + 2) := by
    have hcomm : ⁅a, s₁ ^ r⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries 3 := by
      have ha1 : a ∈ (⊤ : Subgroup P).lowerCentralSeries 1 := by
        rwa [Subgroup.top_lowerCentralSeries_one]
      have hsr : s₁ ^ r ∈ Group.firstTwoStepCentralizer P := zpow_mem hs₁ r
      have hle := hP.commutator_firstTwoStepCentralizer_lowerCentralSeries_le
        (hp.odd_of_ne_two (by omega)) hcard (by omega : 4 ≤ n) (by decide : 1 ≤ 1)
        (by omega : 1 ≤ n - 4)
      rw [Subgroup.commutator_comm] at hle
      exact hle (Subgroup.commutator_mem_commutator ha1 hsr)
    intro m hm; refine Nat.le_induction ?_ (fun k _ ih ↦ ?_) m hm
    · rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
      exact Subgroup.commutator_closure_pair_le_of_normal hcomm
    · rw [Subgroup.lowerCentralSeries_succ, show k + 1 + 2 = (k + 2) + 1 by omega,
        Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mono ih le_top
  have hprod : ((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod ∈
      maximalClassSeries P p := by
    rw [maximalClassSeries_of_two_le P (by omega : 2 ≤ p)]
    refine list_prod_mem fun z hz ↦ ?_
    obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hz
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_range'.mp hk_mem
    set k := 2 + 1 * i; have hkp : k ≤ p := by omega
    have hck_r := hcl_le (by omega : 1 ≤ k - 1) (hc_mem k (by omega) hkp)
    rcases eq_or_lt_of_le hkp with hk_eq | hk_lt
    · rw [hk_eq] at hck_r ⊢
      exact pow_mem ((⊤ : Subgroup P).lowerCentralSeries_antitone (by omega : p - 1 ≤ p - 1 + 2)
        hck_r) _
    · obtain ⟨q, hq⟩ := hp.dvd_choose_self (by omega) hk_lt
      rw [hq, pow_mul]
      have hck2 : c k ∈ (⊤ : Subgroup P).lowerCentralSeries 2 :=
        (⊤ : Subgroup P).lowerCentralSeries_antitone (by omega : 2 ≤ k - 1 + 2) hck_r
      have hpow_ck := lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt
        (by decide : 1 ≤ 2) hck2
      exact pow_mem ((⊤ : Subgroup P).lowerCentralSeries_antitone (by omega : p - 1 ≤ 2 + p - 1)
        hpow_ck) q
  have hinv : (a * s₁ ^ r) ^ p = a ^ p * (s₁ ^ r) ^ p *
      (((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod)⁻¹ := by
    have h := congrArg (· * (((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod)⁻¹)
      hhp.symm
    simpa [mul_assoc] using h
  rw [hinv]
  exact mul_mem (mul_mem ha_p hs1r_p) (inv_mem hprod)

/-- **Leedham-Green & McKay, Corollary 3.3.6** (`maxclassexp.tex:95-96`): in a maximal-class
$p$-group $P$ of order $p^n$ with $p > 2$ prime and $n > p + 1$, every $1 \le i \le n - p + 1$
satisfies $P_i^p = P_{i + p - 1}$. -/
theorem agemo_maximalClassSeries_eq_of_prime_add_one_lt
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n)
    {i : ℕ} (hi1 : 1 ≤ i) (hi_le : i ≤ n - p + 1) :
    (maximalClassSeries P i).agemo p 1 = maximalClassSeries P (i + p - 1) := by
  have hp : p.Prime := Fact.out; have : Group.IsNilpotent P := hP.isNilpotent
  have hbotP : (⊤ : Subgroup P).lowerCentralSeries (n - 1) = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr
      (hP.nilpotencyClass_eq_of_natCard_eq_pow hcard).le
  have hle : ∀ {r : ℕ}, 1 ≤ r →
      (maximalClassSeries P r).agemo p 1 ≤ maximalClassSeries P (r + p - 1) := fun {r} hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · simpa [show 1 + p - 1 = p by omega] using
        maximalClassSeries_one_agemo_le hp2 hP hcard hn_gt
    · rw [maximalClassSeries_of_two_le P hr2, maximalClassSeries_of_two_le P (by omega),
        Subgroup.agemo_le_iff]
      intro y hy
      simpa [pow_one, show r - 1 + p - 1 = r + p - 1 - 1 by omega] using
        lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt (by omega) hy
  obtain ⟨s, s₁, -, hs₁, hs₁_not, hs1, hs2, -, -, -⟩ :=
    exists_preliminary_generators hp2 hP hcard (by omega)
  have hpow := blackburnSeq_pow_prime_mem_and_notMem hp2 hP hcard hn_gt hs₁ hs₁_not hs1 hs2
  have hdesc : ∀ t : ℕ, t ≤ n - p →
      maximalClassSeries P (n - p + 1 - t + p - 1) ≤
        (maximalClassSeries P (n - p + 1 - t)).agemo p 1 := fun t ↦ by
    induction t with
    | zero =>
      intro _; rw [Nat.sub_zero, show n - p + 1 + p - 1 = n by omega,
        maximalClassSeries_of_two_le P (by omega : 2 ≤ n), hbotP]
      exact bot_le
    | succ t ih =>
      intro ht; let m := n - p + 1 - (t + 1)
      have hih : maximalClassSeries P (m + p) ≤ (maximalClassSeries P m).agemo p 1 := by
        have hstep := ih (by omega)
        rw [show n - p + 1 - t = m + 1 by omega, show m + 1 + p - 1 = m + p by omega] at hstep
        exact hstep.trans (Subgroup.agemo_mono (maximalClassSeries_antitone P (by omega)))
      obtain ⟨hup_mem, hup_not⟩ := hpow (m - 1) (by omega)
      have hgen := hP.lowerCentralSeries_eq_sup_zpowers hcard (by omega : 1 ≤ m - 1 + p - 1)
        (by omega : m - 1 + p - 1 ≤ n - 2) hup_mem
        (by rwa [show m - 1 + p - 1 + 1 = m - 1 + p by omega])
      rw [maximalClassSeries_of_two_le P (by omega : 2 ≤ m + p - 1),
        show m + p - 1 - 1 = m - 1 + p - 1 by omega, hgen,
        show m - 1 + p - 1 + 1 = m + p - 1 by omega,
        ← maximalClassSeries_of_two_le P (by omega : 2 ≤ m + p)]
      refine sup_le hih ?_
      rw [Subgroup.zpowers_le]
      have hmem_m : Group.blackburnSeq s s₁ (m - 1) ∈ maximalClassSeries P m := by
        rcases eq_or_lt_of_le (by omega : 1 ≤ m) with hm1 | hm2
        · rw [← hm1, Nat.sub_self, Group.blackburnSeq_zero, maximalClassSeries_one]; exact hs₁
        · rw [maximalClassSeries_of_two_le P hm2]
          exact Group.blackburnSeq_mem_lowerCentralSeries s s₁ (m - 1)
      have hp1 : Group.blackburnSeq s s₁ (m - 1) ^ p =
          Group.blackburnSeq s s₁ (m - 1) ^ (p ^ 1) := by rw [pow_one]
      rw [hp1]
      exact Subgroup.pow_mem_agemo (p := p) (k := 1) hmem_m
  refine le_antisymm (hle hi1) ?_
  rw [show i = n - p + 1 - (n - p + 1 - i) by omega]
  exact hdesc (n - p + 1 - i) (by omega)

private lemma blackburnSeq_zero_pow_prime_pow_mem_and_notMem
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n)
    {s s₁ : P} (hs₁ : s₁ ∈ Group.firstTwoStepCentralizer P) (hs₁_not : s₁ ∉ commutator P)
    (hs1 : s ∉ Group.firstTwoStepCentralizer P) (hs2 : s ∉ Group.twoStepCentralizer P (n - 3)) :
    ∀ m : ℕ, 1 ≤ m → m * (p - 1) ≤ n - 2 →
      s₁ ^ (p ^ m) ∈ (⊤ : Subgroup P).lowerCentralSeries (m * (p - 1)) ∧
        s₁ ^ (p ^ m) ∉ (⊤ : Subgroup P).lowerCentralSeries (m * (p - 1) + 1) := by
  have hp : p.Prime := Fact.out; have : Finite P := hP.finite
  have hpow := blackburnSeq_pow_prime_mem_and_notMem hp2 hP hcard hn_gt hs₁ hs₁_not hs1 hs2
  intro m hm1
  refine Nat.le_induction
    (fun _ ↦ by
      have h0 := hpow 0 (by omega)
      rw [zero_add] at h0
      simpa [one_mul, show p - 1 + 1 = p by omega] using h0)
    (fun m hm1' ih hm_succ ↦ ?_) m hm1
  have hm_le : m * (p - 1) ≤ n - 2 := by
    have : m * (p - 1) ≤ (m + 1) * (p - 1) := Nat.mul_le_mul_right (p - 1) (Nat.le_succ m)
    omega
  obtain ⟨ih_mem, ih_not⟩ := ih hm_le
  let d := m * (p - 1)
  let u := Group.blackburnSeq s s₁ d
  have hd_ge1 : 1 ≤ d := Nat.le_mul_of_pos_left (p - 1) hm1' |>.trans' (by omega)
  have hd_eq : d + (p - 1) = (m + 1) * (p - 1) := by rw [Nat.add_mul, one_mul]
  have hd_le : d ≤ n - p - 1 := by omega
  have hd_le2 : d ≤ n - 2 := by omega
  obtain ⟨hu_mem, hu_not⟩ := hP.blackburnSeq_mem_and_notMem_lowerCentralSeries
    (hp.odd_of_ne_two (by omega)) hcard (by omega) hs₁ hs₁_not hs1 hs2 hd_ge1 hd_le2
  have hgen := hP.lowerCentralSeries_eq_sup_zpowers hcard hd_ge1 hd_le2 hu_mem hu_not
  have hmem_sup := ih_mem
  rw [hgen, sup_comm] at hmem_sup
  have hnorm : ((⊤ : Subgroup P).lowerCentralSeries (d + 1)).Normal := inferInstance
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at hmem_sup
  obtain ⟨b, hb, w, hw, heq⟩ := Set.mem_mul.mp hmem_sup
  obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  have hndvd : ¬ ((p : ℤ) ∣ r) := by
    intro ⟨q, hq⟩; subst hq
    obtain ⟨hup_mem, -⟩ := hpow d hd_le
    have hup_d1 : u ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (d + 1) :=
      (⊤ : Subgroup P).lowerCentralSeries_antitone (by omega : d + 1 ≤ d + p - 1) hup_mem
    have hur_d1 : u ^ ((p : ℤ) * q) ∈ (⊤ : Subgroup P).lowerCentralSeries (d + 1) := by
      rw [zpow_mul, zpow_natCast]; exact zpow_mem hup_d1 q
    rw [← heq] at ih_not; exact ih_not (mul_mem hur_d1 hw)
  obtain ⟨c, hc_mem, hhp⟩ := Group.exists_hallPetrescu (u ^ r) w p
  have htarget_eq : (m + 1) * (p - 1) = d + p - 1 := by rw [Nat.add_mul, one_mul]; omega
  have hw_p : w ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries (d + p) := by
    simpa [show d + 1 + p - 1 = d + p by omega] using
      lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt (by omega) hw
  have hprod : ((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod ∈
      (⊤ : Subgroup P).lowerCentralSeries (d + p) := by
    refine list_prod_mem fun z hz ↦ ?_
    obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hz
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_range'.mp hk_mem
    set k := 2 + 1 * i
    have hck := commutator_pow_prime_closure_le_succ (zpow_mem hu_mem r) hw
      (by omega : 1 ≤ k - 1) (hc_mem k (by omega) (by omega))
    have hd_ge : d + p ≤ d + (d + 1) + (k - 1) := by
      have : p - 1 ≤ d := Nat.le_mul_of_pos_left (p - 1) hm1'; omega
    exact pow_mem ((⊤ : Subgroup P).lowerCentralSeries_antitone hd_ge hck) _
  have hur_p : (u ^ r) ^ p = (u ^ p) ^ r := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm r (p : ℤ), zpow_mul, zpow_natCast]
  obtain ⟨hup_mem, hup_not⟩ := hpow d hd_le
  have hpow_succ_eq : s₁ ^ (p ^ (m + 1)) =
      (u ^ p) ^ r * w ^ p *
        (((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod)⁻¹ := by
    rw [pow_succ, pow_mul, ← heq, ← hur_p]
    have h := congrArg (· * (((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod)⁻¹)
      hhp.symm
    simpa [mul_assoc] using h
  refine ⟨?_, fun hnot ↦ ?_⟩
  · rw [htarget_eq, hpow_succ_eq]
    have hmem_dp : ∀ {x}, x ∈ (⊤ : Subgroup P).lowerCentralSeries (d + p) →
        x ∈ (⊤ : Subgroup P).lowerCentralSeries (d + p - 1) := fun hx ↦
      (⊤ : Subgroup P).lowerCentralSeries_antitone (by omega) hx
    exact mul_mem (mul_mem (zpow_mem hup_mem r) (hmem_dp hw_p)) (inv_mem (hmem_dp hprod))
  · rw [show (m + 1) * (p - 1) + 1 = d + p by omega, hpow_succ_eq] at hnot
    have hurp_mem : (u ^ p) ^ r ∈ (⊤ : Subgroup P).lowerCentralSeries (d + p) := by
      have h1 := mul_mem (mul_mem hnot hprod) (inv_mem hw_p)
      simpa [mul_assoc] using h1
    let k₀ := d + p - 1
    let K₁ := (⊤ : Subgroup P).lowerCentralSeries k₀
    let K₂ := (⊤ : Subgroup P).lowerCentralSeries (k₀ + 1)
    have hk₀_succ : k₀ + 1 = d + p := by omega
    have hup_mem' : u ^ p ∈ K₁ := hup_mem
    have hup_not' : u ^ p ∉ K₂ := by dsimp only [K₂]; rwa [hk₀_succ]
    have hurp_mem' : (u ^ p) ^ r ∈ K₂ := by dsimp only [K₂]; rwa [hk₀_succ]
    let g : ↥K₁ ⧸ K₂.subgroupOf K₁ := QuotientGroup.mk ⟨u ^ p, hup_mem'⟩
    have hg_ne : g ≠ 1 := fun hg1 ↦ hup_not' (by
      rwa [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hg1)
    have hcard_fac : Nat.card (↥K₁ ⧸ K₂.subgroupOf K₁) = p :=
      hP.natCard_lowerCentralSeries_factor hcard (by omega) (by omega)
    have hord_g : orderOf g = p := (hp.eq_one_or_self_of_dvd _
      (hcard_fac ▸ orderOf_dvd_natCard g)).resolve_left (orderOf_eq_one_iff.not.mpr hg_ne)
    have hgr : g ^ r = 1 := by
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
        Subgroup.coe_zpow]; exact hurp_mem'
    exact hndvd (hord_g ▸ orderOf_dvd_iff_zpow_eq_one.mpr hgr)

/-- Criterion for $P_1^{p^k} = \{1\}$ when $p > 2$ and $n > p + 1$ (`maxclassexp.tex:96-97`):
`(maximalClassSeries P 1).agemo p k = ⊥ ↔ n ≤ 1 + k * (p - 1)`. -/
theorem agemo_firstTwoStepCentralizer_pow_eq_bot_iff
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n)
    (k : ℕ) :
    (maximalClassSeries P 1).agemo p k = ⊥ ↔ n ≤ 1 + k * (p - 1) := by
  have hp : p.Prime := Fact.out; have : Group.IsNilpotent P := hP.isNilpotent
  have hbotP : (⊤ : Subgroup P).lowerCentralSeries (n - 1) = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr
      (hP.nilpotencyClass_eq_of_natCard_eq_pow hcard).le
  have hle_m : ∀ m : ℕ,
      (maximalClassSeries P 1).agemo p m ≤ maximalClassSeries P (1 + m * (p - 1)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsucc : (maximalClassSeries P 1).agemo p (m + 1) ≤
          ((maximalClassSeries P 1).agemo p m).agemo p 1 := by
        rw [Subgroup.agemo_le_iff]; intro x hx
        rw [pow_succ, pow_mul]
        simpa only [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1)
          (Subgroup.pow_mem_agemo (p := p) (k := m) hx)
      refine hsucc.trans ((Subgroup.agemo_mono ih).trans ?_)
      let i := 1 + m * (p - 1)
      have hle_i : (maximalClassSeries P i).agemo p 1 ≤ maximalClassSeries P (i + p - 1) := by
        rcases eq_or_lt_of_le (by omega : 1 ≤ i) with hi1 | hi2
        · rw [← hi1]; simpa [show 1 + p - 1 = p by omega] using
            maximalClassSeries_one_agemo_le hp2 hP hcard hn_gt
        · rw [maximalClassSeries_of_two_le P hi2, maximalClassSeries_of_two_le P (by omega),
            Subgroup.agemo_le_iff]
          intro y hy
          simpa [pow_one, show i - 1 + p - 1 = i + p - 1 - 1 by omega] using
            lowerCentralSeries_pow_prime_mem_of_prime_add_one_lt hp2 hP hcard hn_gt (by omega) hy
      have heq_idx : 1 + (m + 1) * (p - 1) = i + p - 1 := by
        dsimp only [i]; rw [Nat.add_mul, one_mul]; omega
      rwa [← heq_idx] at hle_i
  constructor
  · intro hbot; by_contra hlt; push Not at hlt
    obtain ⟨s, s₁, -, hs₁, hs₁_not, hs1, hs2, -, -, -⟩ :=
      exists_preliminary_generators hp2 hP hcard (by omega)
    have hs1_k : s₁ ^ (p ^ k) = 1 := by
      rw [← Subgroup.mem_bot, ← hbot]
      exact Subgroup.pow_mem_agemo (by rw [maximalClassSeries_one]; exact hs₁)
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
    · rw [pow_zero, pow_one] at hs1_k; exact hs₁_not (hs1_k ▸ one_mem _)
    · obtain ⟨-, hnot⟩ := blackburnSeq_zero_pow_prime_pow_mem_and_notMem hp2 hP hcard hn_gt
        hs₁ hs₁_not hs1 hs2 k hk1 (by omega)
      exact hnot (hs1_k ▸ one_mem _)
  · intro hle
    have hbot_ge : maximalClassSeries P (1 + k * (p - 1)) = ⊥ := by
      rw [maximalClassSeries_of_two_le P (by omega : 2 ≤ 1 + k * (p - 1)), ← le_bot_iff]
      exact ((⊤ : Subgroup P).lowerCentralSeries_antitone (by omega)).trans_eq hbotP
    exact le_bot_iff.mp ((hle_m k).trans_eq hbot_ge)

/-- **Theorem 1 ($n > p + 1$ case)** (`maxclassexp.tex:41-42, 92-97`): if $P$ is a maximal-class
$p$-group of order $p^n$ with $p > 2$ prime and $n > p + 1$, then
$\exp(P) = p^{\lceil (n - 1) / (p - 1) \rceil}$. -/
theorem exponent_eq_prime_pow_ceil_of_prime_add_one_lt
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {P : Type*} [Group P]
    (hP : IsMaximalClassPGroup p P) {n : ℕ} (hcard : Nat.card P = p ^ n) (hn_gt : p + 1 < n) :
    Monoid.exponent P = p ^ Nat.ceil ((n - 1 : ℚ) / (p - 1)) := by
  have hp : p.Prime := Fact.out
  set k := Nat.ceil ((n - 1 : ℚ) / (p - 1))
  have hp_pos : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk_le1 : k ≤ 1 := by omega
    have hq_le1 : ((n - 1 : ℚ) / (p - 1)) ≤ 1 :=
      (Nat.le_ceil _).trans (show (k : ℚ) ≤ 1 by exact_mod_cast hk_le1)
    have h1 : (n : ℚ) - 1 ≤ (p : ℚ) - 1 := (div_le_one hp_pos).mp hq_le1
    have h2 : (n : ℚ) ≤ (p : ℚ) := by linarith
    have hn_le : n ≤ p := Nat.cast_le.mp h2
    omega
  have hnk : n ≤ 1 + k * (p - 1) := by
    have hnat : ((n - 1 : ℕ) : ℚ) ≤ ((k * (p - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]
      exact (div_le_iff₀ hp_pos).mp (Nat.le_ceil _)
    have := Nat.cast_le.mp hnat; omega
  have hkn_lt : (k - 1) * (p - 1) ≤ n - 2 := by
    by_contra hge
    have h1 : n - 1 ≤ (k - 1) * (p - 1) := by omega
    have hq_le : (n - 1 : ℚ) / (p - 1) ≤ ((k - 1 : ℕ) : ℚ) := by
      refine (div_le_iff₀ hp_pos).mpr ?_
      have hcast : ((n - 1 : ℕ) : ℚ) ≤ (((k - 1) * (p - 1) : ℕ) : ℚ) := by exact_mod_cast h1
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)] at hcast
    have hceil_le := Nat.ceil_le.mpr hq_le
    omega
  have hdvd_exp : Monoid.exponent P ∣ p ^ k := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ ?_
    by_cases hg1 : g ∈ Group.firstTwoStepCentralizer P
    · have hbot := (agemo_firstTwoStepCentralizer_pow_eq_bot_iff hp2 hP hcard hn_gt k).mpr hnk
      rw [← Subgroup.mem_bot, ← hbot]
      exact Subgroup.pow_mem_agemo (by rw [maximalClassSeries_one]; exact hg1)
    · have hsq : g ^ (p ^ 2) = 1 :=
        pow_prime_sq_eq_one_of_forall_twoStepCentralizer_eq hP hcard (by omega)
          (fun j hj1 hjn3 ↦
            twoStepCentralizer_eq_firstTwoStepCentralizer_of_prime_add_one_lt hp2 hP hcard hn_gt
              hj1 hjn3)
          hg1
      rw [show k = 2 + (k - 2) by omega, pow_add, pow_mul, hsq, one_pow]
  obtain ⟨r, hr_le, hexp⟩ := (Nat.dvd_prime_pow hp).mp hdvd_exp
  have hr_eq : r = k := by
    by_contra hne
    have hr_le1 : r ≤ k - 1 := by omega
    obtain ⟨s, s₁, -, hs₁, hs₁_not, hs1, hs2, -, -, -⟩ :=
      exists_preliminary_generators hp2 hP hcard (by omega)
    obtain ⟨-, hnot⟩ := blackburnSeq_zero_pow_prime_pow_mem_and_notMem hp2 hP hcard hn_gt
      hs₁ hs₁_not hs1 hs2 (k - 1) (by omega) hkn_lt
    have hs1_pow : s₁ ^ (p ^ (k - 1)) = 1 := by
      rw [show k - 1 = r + (k - 1 - r) by omega, pow_add, pow_mul, ← hexp,
        Monoid.pow_exponent_eq_one, one_pow]
    exact hnot (hs1_pow ▸ one_mem _)
  rw [hexp, hr_eq]

/-- **Theorem 1** (`maxclassexp.tex:40-44`): let $P$ be a maximal-class $p$-group of order $p^n$
with $p, n > 2$.
1. If $n > p + 1$, then $\exp(P) = p^{\lceil (n - 1) / (p - 1) \rceil}$.
2. If $n = p + 1$, then $\exp(P) = p^2$.
3. If $3 \le n \le p$, then $\exp(P) \in \{p, p^2\}$, and concrete maximal-class $p$-groups of
   order $p^n$ exist with exponent $p$ and with exponent $p^2$. -/
theorem theorem_one
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {n : ℕ} (hn3 : 3 ≤ n) :
    (∀ {P : Type*} [Group P], IsMaximalClassPGroup p P → Nat.card P = p ^ n →
      if p + 1 < n then Monoid.exponent P = p ^ Nat.ceil ((n - 1 : ℚ) / (p - 1))
      else if n = p + 1 then Monoid.exponent P = p ^ 2
      else Monoid.exponent P = p ∨ Monoid.exponent P = p ^ 2) ∧
    (n ≤ p →
      (∃ P₁ : Type, ∃ _ : Group P₁,
        IsMaximalClassPGroup p P₁ ∧ Nat.card P₁ = p ^ n ∧ Monoid.exponent P₁ = p) ∧
      (∃ P₂ : Type, ∃ _ : Group P₂,
        IsMaximalClassPGroup p P₂ ∧ Nat.card P₂ = p ^ n ∧ Monoid.exponent P₂ = p ^ 2)) := by
  refine ⟨fun hP hcard ↦ ?_, fun hnp ↦ ⟨?_, ?_⟩⟩
  · split_ifs with hgt heq
    · exact exponent_eq_prime_pow_ceil_of_prime_add_one_lt hp2 hP hcard hgt
    · subst heq; exact exponent_eq_prime_sq_of_natCard_eq_prime_pow_succ hp2 hP hcard
    · exact (exponent_dvd_prime_sq_of_le_prime_add_one hp2 hP hcard (by omega)).2
  · exact ⟨MaximalClassExpPrime p n, instGroupMaximalClassExpPrime p n,
      isMaximalClassPGroup_maximalClassExpPrime hp2 hn3 hnp,
      natCard_maximalClassExpPrime p n hn3, exponent_maximalClassExpPrime hp2 hn3 hnp⟩
  · exact ⟨MaximalClassExpPrimeSq p n, instGroupMaximalClassExpPrimeSq p n,
      isMaximalClassPGroup_maximalClassExpPrimeSq hp2 hn3 hnp,
      natCard_maximalClassExpPrimeSq p n hn3, exponent_maximalClassExpPrimeSq hp2 hn3 hnp⟩

/-! ### 4. Intended-Domain Non-Vacuity Across All Three Order Regimes -/

private def eisensteinActVec (x : ZMod 9 × ZMod 9) : ZMod 9 × ZMod 9 := (x.2, -x.1 - x.2)

private lemma eisensteinActVec_cube (x : ZMod 9 × ZMod 9) :
    eisensteinActVec (eisensteinActVec (eisensteinActVec x)) = x := by
  rcases x with ⟨a, b⟩; exact Prod.ext (by simp [eisensteinActVec]; ring)
    (by simp [eisensteinActVec]; ring)

private def eisensteinAut : MulAut (Multiplicative (ZMod 9 × ZMod 9)) where
  toFun x := Multiplicative.ofAdd (eisensteinActVec (Multiplicative.toAdd x))
  invFun x := Multiplicative.ofAdd (eisensteinActVec (eisensteinActVec (Multiplicative.toAdd x)))
  left_inv x := Multiplicative.toAdd.injective (eisensteinActVec_cube (Multiplicative.toAdd x))
  right_inv x := Multiplicative.toAdd.injective (eisensteinActVec_cube (Multiplicative.toAdd x))
  map_mul' x y := Multiplicative.toAdd.injective <| by
    rcases hx : Multiplicative.toAdd x with ⟨a₁, b₁⟩
    rcases hy : Multiplicative.toAdd y with ⟨a₂, b₂⟩
    simp only [toAdd_mul, hx, hy, toAdd_ofAdd, eisensteinActVec]
    exact Prod.ext (by simp) (by simp; ring)

private lemma eisensteinAut_cube : eisensteinAut ^ 3 = 1 :=
  MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective <| by
    simpa [pow_succ, pow_zero, MulAut.mul_apply, eisensteinAut] using
      eisensteinActVec_cube (Multiplicative.toAdd x)

/-- Cyclic $\mathbb{Z}/3\mathbb{Z}$-action on $(\mathbb{Z}/9\mathbb{Z})^2$ induced by the
Eisenstein companion automorphism $(a, b) \mapsto (b, -a - b)$. -/
def eisensteinShiftHom :
    Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 9 × ZMod 9)) :=
  let fℤ : ℤ →+ Additive (MulAut (Multiplicative (ZMod 9 × ZMod 9))) :=
    { toFun := fun k ↦ Additive.ofMul (eisensteinAut ^ k), map_zero' := by simp,
      map_add' := fun a b ↦ by rw [zpow_add, ofMul_mul] }
  have hker : fℤ (3 : ℤ) = 0 := by
    change Additive.toMul.symm (eisensteinAut ^ ((3 : ℕ) : ℤ)) = 0
    rw [zpow_natCast, eisensteinAut_cube]; rfl
  let fZ3 : ZMod 3 →+ Additive (MulAut (Multiplicative (ZMod 9 × ZMod 9))) := ZMod.lift 3 ⟨fℤ, hker⟩
  { toFun := fun t ↦ Additive.toMul (fZ3 (Multiplicative.toAdd t)), map_one' := by simp,
    map_mul' := fun x y ↦ by rw [toAdd_mul, map_add, toMul_add] }

private lemma eisensteinShiftHom_one (v : ZMod 9 × ZMod 9) :
    eisensteinShiftHom (Multiplicative.ofAdd (1 : ZMod 3)) (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (eisensteinActVec v) := by
  simp only [eisensteinShiftHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [← Int.cast_one, ZMod.lift_coe]; simp [eisensteinAut]

/-- Concrete maximal-class $3$-group $(\mathbb{Z}/9\mathbb{Z})^2 \rtimes (\mathbb{Z}/3\mathbb{Z})$
of order $3^5 = 243$ ($n = 5 > 3 + 1$) and exponent $3^2 = 9$. -/
@[expose] def MaximalClassThreeFive : Type :=
  Multiplicative (ZMod 9 × ZMod 9) ⋊[eisensteinShiftHom] Multiplicative (ZMod 3)

/-- Group structure on `MaximalClassThreeFive`. -/
instance instGroupMaximalClassThreeFive : Group MaximalClassThreeFive :=
  inferInstanceAs (Group (Multiplicative (ZMod 9 × ZMod 9) ⋊[eisensteinShiftHom]
    Multiplicative (ZMod 3)))

private def eisensteinDelta : Module.End ℤ (ZMod 9 × ZMod 9) where
  toFun x := (x.1 - x.2, x.1 + 2 * x.2)
  map_add' x y := Prod.ext (by simp; ring) (by simp; ring)
  map_smul' c x := Prod.ext (by simp; ring) (by simp; ring)

private lemma eisensteinDelta_pow_four : eisensteinDelta ^ 4 = 0 := by
  refine LinearMap.ext fun ⟨a, b⟩ ↦ ?_
  have h2 : ∀ x : ZMod 9 × ZMod 9,
      eisensteinDelta (eisensteinDelta x) = (-3 * x.2, 3 * x.1 + 3 * x.2) := fun ⟨u, v⟩ ↦ by
    dsimp only [eisensteinDelta, LinearMap.coe_mk, AddHom.coe_mk]
    exact Prod.ext (by ring) (by ring)
  simp only [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, mul_apply_eq_comp]
  rw [h2, h2]
  have h9 : (9 : ZMod 9) = 0 := by decide
  refine Prod.ext ?_ ?_
  · dsimp only
    calc -3 * (3 * a + 3 * b) = -(9 : ZMod 9) * a - (9 : ZMod 9) * b := by ring
      _ = 0 := by rw [h9]; ring
  · dsimp only
    calc 3 * (-3 * b) + 3 * (3 * a + 3 * b) = (9 : ZMod 9) * a := by ring
      _ = 0 := by rw [h9]; ring

/-- `MaximalClassThreeFive` has order $3^5 = 243$, maximal class, and exact exponent
$3^{\lceil (5 - 1) / (3 - 1) \rceil} = 9$, certifying joint non-vacuity of the $n > p + 1$
regime of Theorem 1. -/
theorem maximalClassThreeFive_spec :
    IsMaximalClassPGroup 3 MaximalClassThreeFive ∧
      Nat.card MaximalClassThreeFive = 3 ^ 5 ∧
      Monoid.exponent MaximalClassThreeFive = 3 ^ Nat.ceil ((5 - 1 : ℚ) / (3 - 1)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Nat.card MaximalClassThreeFive = 3 ^ 5 := by
    rw [MaximalClassThreeFive, SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
      Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    decide
  let inl3 : Multiplicative (ZMod 9 × ZMod 9) →* MaximalClassThreeFive := SemidirectProduct.inl
  let inr3 : Multiplicative (ZMod 3) →* MaximalClassThreeFive := SemidirectProduct.inr
  let a : MaximalClassThreeFive := inr3 (Multiplicative.ofAdd (1 : ZMod 3))
  let b : MaximalClassThreeFive := inl3 (Multiplicative.ofAdd ((1, 0) : ZMod 9 × ZMod 9))
  have hcomm : ∀ v : ZMod 9 × ZMod 9,
      ⁅inl3 (Multiplicative.ofAdd v), a⁆ = inl3 (Multiplicative.ofAdd (eisensteinDelta v)) :=
    fun v ↦ by
      have hinr : a * inl3 (Multiplicative.ofAdd (-v)) =
          inl3 (Multiplicative.ofAdd (eisensteinActVec (-v))) * a := by
        change SemidirectProduct.inr (φ := eisensteinShiftHom) _ *
            SemidirectProduct.inl (φ := eisensteinShiftHom) _ =
          SemidirectProduct.inl (φ := eisensteinShiftHom) _ *
            SemidirectProduct.inr (φ := eisensteinShiftHom) _
        rw [sdp_inr_mul_inl, eisensteinShiftHom_one]
      calc ⁅inl3 (Multiplicative.ofAdd v), a⁆
          = inl3 (Multiplicative.ofAdd v) * (a * inl3 (Multiplicative.ofAdd (-v))) * a⁻¹ := by
            rw [commutatorElement_def, ← inl3.map_inv, ← ofAdd_neg]; group
        _ = inl3 (Multiplicative.ofAdd v) *
              (inl3 (Multiplicative.ofAdd (eisensteinActVec (-v))) * a) * a⁻¹ := by rw [hinr]
        _ = (inl3 (Multiplicative.ofAdd v) *
              inl3 (Multiplicative.ofAdd (eisensteinActVec (-v)))) * (a * a⁻¹) := by
            simp only [mul_assoc]
        _ = inl3 (Multiplicative.ofAdd (v + eisensteinActVec (-v))) := by
            rw [← inl3.map_mul, ← ofAdd_add, mul_inv_cancel, mul_one]
        _ = inl3 (Multiplicative.ofAdd (eisensteinDelta v)) := by
            congr 2; exact Prod.ext (by simp [eisensteinActVec, eisensteinDelta]; ring)
              (by simp [eisensteinActVec, eisensteinDelta]; ring)
  have hgen : Subgroup.closure ({a, b} : Set MaximalClassThreeFive) = ⊤ := by
    let H := Subgroup.closure ({a, b} : Set MaximalClassThreeFive)
    have ha : a ∈ H := Subgroup.subset_closure (by simp)
    have hb : b ∈ H := Subgroup.subset_closure (by simp)
    have hb1 : inl3 (Multiplicative.ofAdd ((0, 1) : ZMod 9 × ZMod 9)) ∈ H := by
      have hcomm_b : ⁅b, a⁆ = inl3 (Multiplicative.ofAdd ((1, 1) : ZMod 9 × ZMod 9)) := by
        simpa [eisensteinDelta] using hcomm (1, 0)
      have h11 : inl3 (Multiplicative.ofAdd ((1, 1) : ZMod 9 × ZMod 9)) ∈ H := by
        rw [← hcomm_b, commutatorElement_def]
        exact mul_mem (mul_mem (mul_mem hb ha) (inv_mem hb)) (inv_mem ha)
      have heq : inl3 (Multiplicative.ofAdd ((0, 1) : ZMod 9 × ZMod 9)) =
          inl3 (Multiplicative.ofAdd ((1, 1) : ZMod 9 × ZMod 9)) * b⁻¹ := by
        dsimp only [b]; rw [← inl3.map_inv, ← ofAdd_neg, ← inl3.map_mul, ← ofAdd_add]
        rw [show ((1, 1) : ZMod 9 × ZMod 9) + -(1, 0) = (0, 1) by decide]
      rw [heq]; exact mul_mem h11 (inv_mem hb)
    have hinl : ∀ v : ZMod 9 × ZMod 9, inl3 (Multiplicative.ofAdd v) ∈ H := fun v ↦ by
      have hv : Multiplicative.ofAdd v =
          Multiplicative.ofAdd ((1, 0) : ZMod 9 × ZMod 9) ^ v.1.val *
            Multiplicative.ofAdd ((0, 1) : ZMod 9 × ZMod 9) ^ v.2.val := by
        rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]; congr 1
        exact Prod.ext (by simp) (by simp)
      rw [hv, inl3.map_mul, inl3.map_pow, inl3.map_pow]
      exact mul_mem (pow_mem hb v.1.val) (pow_mem hb1 v.2.val)
    refine eq_top_iff.mpr fun g _ ↦ ?_
    let g' : Multiplicative (ZMod 9 × ZMod 9) ⋊[eisensteinShiftHom] Multiplicative (ZMod 3) := g
    have hdecomp : inl3 g'.left * inr3 g'.right = g :=
      SemidirectProduct.inl_left_mul_inr_right g'
    rw [← hdecomp]
    have hl : inl3 g'.left ∈ H := by
      rw [← ofAdd_toAdd g'.left]; exact hinl _
    have hr : inr3 g'.right ∈ H := by
      have h1 : g'.right =
          Multiplicative.ofAdd (1 : ZMod 3) ^ (Multiplicative.toAdd g'.right).val := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      rw [h1, inr3.map_pow]; exact pow_mem ha _
    exact mul_mem hl hr
  have hbot4 : (⊤ : Subgroup MaximalClassThreeFive).lowerCentralSeries 4 = ⊥ :=
    lowerCentralSeries_eq_bot_of_abelian_by_cyclic inl3 eisensteinDelta rfl hgen
      hcomm (by decide) eisensteinDelta_pow_four
  have : Group.IsNilpotent MaximalClassThreeFive :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨4, hbot4⟩
  have hle4 := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot4
  have hnle3 : ¬ Group.nilpotencyClass MaximalClassThreeFive ≤ 3 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]; intro hbot3
    have hb3 : Group.blackburnSeq a b 3 =
        inl3 (Multiplicative.ofAdd ((6, 6) : ZMod 9 × ZMod 9)) := by
      rw [Group.blackburnSeq_succ, Group.blackburnSeq_succ, Group.blackburnSeq_succ,
        Group.blackburnSeq_zero]
      dsimp only [b]; rw [hcomm, hcomm, hcomm]
      have he3 : eisensteinDelta (eisensteinDelta (eisensteinDelta (1, 0))) = (6, 6) := by
        dsimp only [eisensteinDelta, LinearMap.coe_mk, AddHom.coe_mk]; decide
      rw [he3]
    have hmem := hbot3 ▸ Group.blackburnSeq_mem_lowerCentralSeries a b 3
    rw [Subgroup.mem_bot, hb3] at hmem
    have hcoord := congrArg (fun x : MaximalClassThreeFive ↦
      (Multiplicative.toAdd (x : Multiplicative (ZMod 9 × ZMod 9) ⋊[eisensteinShiftHom]
        Multiplicative (ZMod 3)).left).1) hmem
    exact (by decide : (6 : ZMod 9) ≠ 0) hcoord
  have hMax : IsMaximalClassPGroup 3 MaximalClassThreeFive :=
    isMaximalClassPGroup_iff.mpr ⟨5, by decide, hcard, by omega⟩
  exact ⟨hMax, hcard,
    exponent_eq_prime_pow_ceil_of_prime_add_one_lt (by decide) hMax hcard (by decide)⟩

end Papers.arxiv_2607_21041

end
