module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Two new functions
   related to the sum of element orders of a finite group", arXiv:2608.10035,
   https://arxiv.org/abs/2608.10035, DOI: https://doi.org/10.1142/s0219498828500314. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10035.Defs
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Positivity

/-!
# Cyclic Breaking Points and Classification of Equal Order Pairs Satisfying Equation (4)

Formalization of the classification of finite groups admitting a proper non-trivial cyclic
breaking point, the characterization of finite groups with a unique minimal subgroup, and
Lemma 2.2 of Marius Tărnăuceanu, *"Two new functions related to the sum of element orders of
a finite group"* (`arXiv:2608.10035`, 2026), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10035.IsCyclicBreakingPoint.isCyclic_subgroup`: a proper cyclic
  breaking point is a cyclic subgroup.
* `Papers.arxiv_2608_10035.IsCyclicBreakingPoint.exists_isPGroup`: a finite group with a
  proper non-trivial cyclic breaking point is a $p$-group for some prime $p$.
* `Papers.arxiv_2608_10035.IsCyclicBreakingPoint.existsUnique_subgroup_card_eq_prime`: a
  finite $p$-group with a proper non-trivial cyclic breaking point has a unique subgroup of
  order $p$.
* `Papers.arxiv_2608_10035.isCyclicBreakingPoint_iff_cyclic_or_quaternion`: classification
  of proper non-trivial cyclic breaking points in finite groups into cyclic $p$-groups
  $C_{p^n}$ ($n \ge 2$) with $H = p^{n-i} G \cong C_{p^i}$ ($1 \le i < n$) and generalized
  quaternion $2$-groups $Q_{2^n}$ ($n \ge 3$) with $H = Z(G) \cong C_2$.
* `Papers.arxiv_2608_10035.satisfiesEqFour_imp_isEqualOrderPair` and
  `Papers.arxiv_2608_10035.satisfiesEqFour_iff_isCyclicBreakingPoint`: equivalence between
  equation (4) ($o(x) = o(xH)|H|$ for all $x \notin H$) and being a cyclic breaking point.
* `Papers.arxiv_2608_10035.lemma_2_2`: classification of proper non-trivial normal equal
  order pairs $(G, H)$ satisfying equation (4).
* `Papers.arxiv_2608_10035.existsUnique_isAtom_iff`: classification of finite groups having
  a unique minimal subgroup.
* `Papers.arxiv_2608_10035.not_cyclic_or_quaternion_of_not_isPGroup`: non-$p$-groups fail
  the classification on the right-hand side of Lemma 2.2.

## Source correspondence

* `paper.tex`, Section 2, Lemma 2.2 and its proof and footnote
  (lines 195–208).
-/

public section

namespace Papers.arxiv_2608_10035

/-! ### 1. Private Helpers for Cyclic Subgroups, `p`-Groups, and Quaternion Groups -/

section Helpers

private lemma eq_of_le_of_natCard_eq {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hle : A ≤ B) (hcard : Nat.card A = Nat.card B) : A = B := by
  classical
  let _ := Fintype.ofFinite G
  have hfin : (B : Set G).Finite := Set.toFinite _
  exact SetLike.coe_injective
    (hfin.eq_of_subset_of_card_le hle (by simpa [Nat.card_eq_fintype_card] using hcard.ge))

private lemma mulEquiv_multiplicative_zmod {G : Type*} [Group G]
    (hcyc : IsCyclic G) {m : ℕ} (hcard : Nat.card G = m) :
    Nonempty (G ≃* Multiplicative (ZMod m)) := by
  refine ⟨(zmodCyclicMulEquiv hcyc).symm.trans ?_⟩
  subst hcard
  exact MulEquiv.refl _

private lemma cyclic_subgroup_eq_zpowers_pow {G : Type*} [Group G] [Finite G]
    {g : G} (hgen : Subgroup.zpowers g = ⊤) (H : Subgroup G) :
    H = Subgroup.zpowers (g ^ (Nat.card G / Nat.card H)) := by
  have hordg : orderOf g = Nat.card G := by
    rw [← Nat.card_zpowers, hgen]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have hdvd : Nat.card H ∣ Nat.card G := by
    have hmul := H.card_mul_index
    exact ⟨H.index, hmul.symm⟩
  set d := Nat.card H
  set m := Nat.card G / d
  have hmd : m * d = Nat.card G := Nat.div_mul_cancel hdvd
  have hle : H ≤ Subgroup.zpowers (g ^ m) := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen.symm ▸ Subgroup.mem_top x)
    let _ := Fintype.ofFinite H
    have hpow : (⟨g ^ k, hx⟩ : H) ^ d = 1 := by
      simp [d, Nat.card_eq_fintype_card]
    have hpowG : (g ^ k) ^ d = 1 := congrArg Subtype.val hpow
    have hzpow : g ^ (k * (d : ℤ)) = 1 := by
      rw [zpow_mul, zpow_natCast]
      exact hpowG
    have hdvd1 : (orderOf g : ℤ) ∣ k * (d : ℤ) := orderOf_dvd_iff_zpow_eq_one.mpr hzpow
    rw [hordg, ← hmd, Nat.cast_mul] at hdvd1
    have hdpos : (d : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := H)).ne'
    have hmk : (m : ℤ) ∣ k := by
      obtain ⟨t, ht⟩ := hdvd1
      refine ⟨t, ?_⟩
      have : k * (d : ℤ) = (m : ℤ) * t * (d : ℤ) := by linarith
      exact mul_right_cancel₀ hdpos this
    obtain ⟨t, rfl⟩ := hmk
    refine Subgroup.mem_zpowers_iff.mpr ⟨t, ?_⟩
    rw [← zpow_natCast, ← zpow_mul]
  have hordm : orderOf (g ^ m) = d := by
    rw [orderOf_pow, hordg, ← hmd]
    have hmpos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, zero_mul] at hmd
      exact (Nat.card_pos (α := G)).ne' hmd.symm
    have hgcd : Nat.gcd (m * d) m = m := Nat.gcd_eq_right (dvd_mul_right m d)
    rw [hgcd, Nat.mul_div_cancel_left d hmpos]
  have hcard_eq : Nat.card H = Nat.card (Subgroup.zpowers (g ^ m)) := by
    rw [Nat.card_zpowers, hordm]
  exact eq_of_le_of_natCard_eq hle hcard_eq

private lemma coe_zpowers_pow_eq_range {G : Type*} [Group G]
    {g : G} (hgen : Subgroup.zpowers g = ⊤) (m : ℕ) :
    (Subgroup.zpowers (g ^ m) : Set G) = Set.range (fun x : G ↦ x ^ m) := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨g ^ k, ?_⟩
    dsimp only
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  · rintro ⟨x, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen.symm ▸ Subgroup.mem_top x)
    refine ⟨k, ?_⟩
    dsimp only
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

private lemma cyclic_subgroup_eq_of_natCard_eq {G : Type*} [Group G] [Finite G]
    (hcyc : IsCyclic G) {A B : Subgroup G} (hcard : Nat.card A = Nat.card B) : A = B := by
  obtain ⟨g, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  rw [cyclic_subgroup_eq_zpowers_pow hgen A, cyclic_subgroup_eq_zpowers_pow hgen B, hcard]

private lemma isCyclic_subgroup_of_le_zpowers {G : Type*} [Group G] {H : Subgroup G} {x : G}
    (hle : H ≤ Subgroup.zpowers x) : IsCyclic H := by
  let f : H →* Subgroup.zpowers x := Subgroup.inclusion hle
  have hf : Function.Injective f := Subgroup.inclusion_injective hle
  have _ : IsCyclic (Subgroup.zpowers x) := inferInstance
  exact isCyclic_of_injective f hf

private lemma map_center_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    (Subgroup.center G).map (e : G →* G') = Subgroup.center G' := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ z
    obtain ⟨w, rfl⟩ := e.surjective z
    exact by simpa [map_mul] using congrArg e (hx w)
  · intro hy
    refine ⟨e.symm y, fun w ↦ e.injective ?_, e.apply_symm_apply y⟩
    simpa [map_mul] using hy (e w)

private lemma quaternion_xa_zero_one_not_comm {k : ℕ} (hk : 1 ≤ k) :
    (QuaternionGroup.xa (0 : ZMod (2 * 2 ^ k))) * QuaternionGroup.xa 1 ≠
      QuaternionGroup.xa 1 * QuaternionGroup.xa 0 := by
  simp only [QuaternionGroup.xa_mul_xa]
  intro h
  have ha := QuaternionGroup.a.inj h
  have h2 : (2 : ZMod (2 * 2 ^ k)) = 0 := by
    have hsub : ((2 ^ k : ℕ) + 1 - 0 : ZMod (2 * 2 ^ k)) -
        ((2 ^ k : ℕ) + 0 - 1 : ZMod (2 * 2 ^ k)) = 0 := by
      rw [ha, sub_self]
    ring_nf at hsub
    exact hsub
  have h4 : 4 ≤ 2 * 2 ^ k := by
    have h2k : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
    omega
  have hdvd : 2 * 2 ^ k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * 2 ^ k)).mp (by simpa using h2)
  have hle : 2 * 2 ^ k ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

private lemma exists_pow_of_prime_dvd_eq {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 → (∀ q : ℕ, q.Prime → q ∣ n → q = p) → ∃ k : ℕ, n = p ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hall
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd h1
      have hqp : q = p := hall q hq hqn
      rw [hqp] at hqn
      obtain ⟨m, rfl⟩ := hqn
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
      have hmlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      obtain ⟨k, rfl⟩ := ih m hmlt hm0 fun r hr hrm ↦ hall r hr (dvd_mul_of_dvd_right hrm p)
      exact ⟨k + 1, by rw [pow_succ']⟩

private lemma isPGroup_of_prime_dvd_eq {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hall : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = p) : IsPGroup p G := by
  have : Fact p.Prime := ⟨hp⟩
  rw [IsPGroup.iff_card]
  exact exists_pow_of_prime_dvd_eq hp (Nat.card G) Nat.card_pos.ne' hall

private lemma exists_orderOf_eq_prime_of_dvd_natCard {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) : ∃ g : G, orderOf g = p := by
  have : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hdvd
  exact exists_prime_orderOf_dvd_card p hdvd

private lemma isAtom_iff_natCard_prime {G : Type*} [Group G] [Finite G] {M : Subgroup G} :
    IsAtom M ↔ (Nat.card M).Prime := by
  constructor
  · intro hA
    have hgt : 1 < Nat.card M := by
      have hpos : 0 < Nat.card M := Nat.card_pos
      have hne1 : Nat.card M ≠ 1 := fun h1 ↦ hA.1 ((Subgroup.card_eq_one).mp h1)
      omega
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgt.ne'
    obtain ⟨a, ha⟩ := exists_orderOf_eq_prime_of_dvd_natCard hp hpdvd
    let K : Subgroup G := Subgroup.zpowers (a : G)
    have hKM : K ≤ M := Subgroup.zpowers_le.mpr a.2
    have hordG : orderOf (a : G) = p := by
      rwa [Subgroup.orderOf_coe]
    have hKcard : Nat.card K = p := by
      rw [Nat.card_zpowers, hordG]
    have hKbot : K ≠ ⊥ := by
      intro hb
      rw [hb, Subgroup.card_bot] at hKcard
      exact hp.ne_one hKcard.symm
    have hKM_eq : K = M := by
      rcases hKM.lt_or_eq with hlt | heq
      · exact absurd (hA.2 K hlt) hKbot
      · exact heq
    rwa [← hKM_eq, hKcard]
  · intro hp
    refine ⟨fun hb ↦ hp.ne_one (by rw [hb, Subgroup.card_bot]), fun K hKM ↦ ?_⟩
    have hdvd : Nat.card K ∣ Nat.card M := Subgroup.card_dvd_of_le hKM.le
    rcases hp.eq_one_or_self_of_dvd (Nat.card K) hdvd with h1 | heq
    · exact (Subgroup.card_eq_one).mp h1
    · exact absurd (eq_of_le_of_natCard_eq hKM.le heq) hKM.ne

end Helpers

/-! ### 2. Classification of Finite Groups with a Cyclic Breaking Point -/

section BreakingPointClassification

variable {G : Type*} [Group G]

/-- Group isomorphism invariance for `IsCyclicBreakingPoint`. -/
@[simp, grind =]
theorem isCyclicBreakingPoint_map_mulEquiv_iff {G' : Type*} [Group G'] (e : G ≃* G')
    {H : Subgroup G} :
    IsCyclicBreakingPoint (H.map (e : G →* G')) ↔ IsCyclicBreakingPoint H := by
  rw [isCyclicBreakingPoint_iff_notMem_imp, isCyclicBreakingPoint_iff_notMem_imp]
  constructor
  · intro h x hx
    have hex : e x ∉ H.map (e : G →* G') := by
      rintro ⟨z, hz, hzx⟩
      exact hx (e.injective hzx ▸ hz)
    intro y hy
    have hmem : e y ∈ Subgroup.zpowers (e x) := h (e x) hex (Subgroup.mem_map_of_mem _ hy)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, e.injective (by simpa [map_zpow] using hk)⟩
  · intro h y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∉ H := fun hxH ↦ hy (Subgroup.mem_map_of_mem _ hxH)
    rintro z ⟨w, hw, rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (h x hx hw)
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [← map_zpow, hk]; rfl⟩

/-- Any proper cyclic breaking point of a group is a cyclic subgroup. -/
theorem IsCyclicBreakingPoint.isCyclic_subgroup {H : Subgroup G}
    (hH : IsCyclicBreakingPoint H) (htop : H < ⊤) : IsCyclic H := by
  obtain ⟨x, hx⟩ : ∃ x : G, x ∉ H := by
    by_contra hall
    push Not at hall
    exact htop.ne (eq_top_iff.mpr fun y _ ↦ hall y)
  exact isCyclic_subgroup_of_le_zpowers (isCyclicBreakingPoint_iff_notMem_imp.mp hH x hx)

/-- Any finite group possessing a proper non-trivial cyclic breaking point is a $p$-group for
some prime $p$. -/
theorem IsCyclicBreakingPoint.exists_isPGroup [Finite G] {H : Subgroup G}
    (hH : IsCyclicBreakingPoint H) (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  have hexP : ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p G, ¬ (P : Subgroup G) ≤ H := by
    by_contra hall
    push Not at hall
    have hdvdG : Nat.card G ∣ Nat.card H := by
      have hneG : Nat.card G ≠ 0 := Nat.card_pos.ne'
      have hneH : Nat.card H ≠ 0 := Nat.card_pos.ne'
      refine (Nat.factorization_le_iff_dvd hneG hneH).mp fun p ↦ ?_
      by_cases hp : p ∈ (Nat.card G).primeFactors
      · have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have : Fact p.Prime := ⟨hprime⟩
        obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
        have hPle : (P : Subgroup G) ≤ H := hall p hprime P
        have hcardP : Nat.card (P : Subgroup G) = p ^ (Nat.card G).factorization p :=
          P.card_eq_multiplicity
        have hPdvdH : p ^ (Nat.card G).factorization p ∣ Nat.card H := by
          rw [← hcardP]
          exact Subgroup.card_dvd_of_le hPle
        exact (hprime.pow_dvd_iff_le_factorization hneH).mp hPdvdH
      · have h0 : (Nat.card G).factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa using hp)
        omega
    have hcard_eq : Nat.card H = Nat.card G :=
      Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card H) hdvdG
    exact htop (Subgroup.eq_top_of_card_eq H hcard_eq)
  obtain ⟨p, hp, P, hPnle⟩ := hexP
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hxP, hxH⟩ : ∃ x : G, x ∈ P ∧ x ∉ H := by
    by_contra hall
    push Not at hall
    exact hPnle fun x hx ↦ hall x hx
  have hHle : H ≤ Subgroup.zpowers x := isCyclicBreakingPoint_iff_notMem_imp.mp hH x hxH
  have hHP : H ≤ (P : Subgroup G) := hHle.trans (Subgroup.zpowers_le.mpr hxP)
  have hHp : IsPGroup p H := by
    intro ⟨a, ha⟩
    obtain ⟨k, hk⟩ := P.isPGroup ⟨a, hHP ha⟩
    have hpow : a ^ p ^ k = 1 := congrArg Subtype.val hk
    exact ⟨k, Subtype.ext hpow⟩
  refine ⟨p, hp, isPGroup_of_prime_dvd_eq hp fun q hq hqdvd ↦ ?_⟩
  by_contra hqp
  obtain ⟨y, hyord⟩ := exists_orderOf_eq_prime_of_dvd_natCard hq hqdvd
  have hyH : y ∉ H := by
    intro hy
    obtain ⟨k, hk⟩ := hHp ⟨y, hy⟩
    have hpow : y ^ p ^ k = 1 := congrArg Subtype.val hk
    have hqd : q ∣ p ^ k := by
      rw [← hyord]
      exact orderOf_dvd_of_pow_eq_one hpow
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd))
  have hHy : H ≤ Subgroup.zpowers y := isCyclicBreakingPoint_iff_notMem_imp.mp hH y hyH
  have hHdvd : Nat.card H ∣ q := by
    have h1 : Nat.card H ∣ Nat.card (Subgroup.zpowers y) := Subgroup.card_dvd_of_le hHy
    rwa [Nat.card_zpowers, hyord] at h1
  have hHne1 : Nat.card H ≠ 1 := fun h1 ↦ hbot ((Subgroup.card_eq_one).mp h1)
  have hHcard : Nat.card H = q := (hq.eq_one_or_self_of_dvd _ hHdvd).resolve_left hHne1
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hHp
  rw [hHcard] at hm
  have hqpm : q ∣ p ^ m := by rw [← hm]
  exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpm))

/-- A finite $p$-group with a proper non-trivial cyclic breaking point has a unique subgroup of
order $p$. -/
theorem IsCyclicBreakingPoint.existsUnique_subgroup_card_eq_prime [Finite G] {H : Subgroup G}
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (hH : IsCyclicBreakingPoint H)
    (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    ∃! K : Subgroup G, Nat.card K = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hHcyc : IsCyclic H := hH.isCyclic_subgroup (lt_top_iff_ne_top.mpr htop)
  have hHp : IsPGroup p H := hG.to_subgroup H
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hHp
  have hmpos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, pow_zero] at hm
    exact hbot ((Subgroup.card_eq_one).mp hm)
  have hpdvdH : p ∣ Nat.card H := by
    rw [hm]
    exact dvd_pow_self p hmpos.ne'
  obtain ⟨a, haord⟩ := exists_orderOf_eq_prime_of_dvd_natCard hp hpdvdH
  let K₀ : Subgroup G := Subgroup.zpowers (a : G)
  have hK₀le : K₀ ≤ H := Subgroup.zpowers_le.mpr a.2
  have hK₀card : Nat.card K₀ = p := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, haord]
  refine ⟨K₀, hK₀card, fun K hKcard ↦ ?_⟩
  have hKne : K ≠ ⊥ := fun hb ↦
    hp.ne_one (by rw [hb, Subgroup.card_bot] at hKcard; exact hKcard.symm)
  obtain ⟨y, hyK, hy1⟩ : ∃ y ∈ K, y ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hKne (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx))
  have hyord : orderOf y = p := by
    have hdvd : orderOf y ∣ p := by
      rw [← hKcard]
      simpa [Subgroup.orderOf_coe] using orderOf_dvd_natCard (⟨y, hyK⟩ : K)
    have hne1 : orderOf y ≠ 1 := fun h1 ↦ hy1 (orderOf_eq_one_iff.mp h1)
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  have hKeq : Subgroup.zpowers y = K := by
    refine eq_of_le_of_natCard_eq (Subgroup.zpowers_le.mpr hyK) ?_
    rw [Nat.card_zpowers, hyord, hKcard]
  have hyH : y ∈ H := by
    by_contra hyH
    have hHle : H ≤ K := hKeq ▸ isCyclicBreakingPoint_iff_notMem_imp.mp hH y hyH
    have hHdvd : Nat.card H ∣ p := hKcard ▸ Subgroup.card_dvd_of_le hHle
    have hHne1 : Nat.card H ≠ 1 := fun h1 ↦ hbot ((Subgroup.card_eq_one).mp h1)
    have hHcard : Nat.card H = p := (hp.eq_one_or_self_of_dvd _ hHdvd).resolve_left hHne1
    have hHK : H = K := eq_of_le_of_natCard_eq hHle (hHcard.trans hKcard.symm)
    exact hyH (hHK ▸ hyK)
  have hKleH : K ≤ H := hKeq ▸ Subgroup.zpowers_le.mpr hyH
  have hcardSub : Nat.card (K.subgroupOf H) = Nat.card (K₀.subgroupOf H) := by
    have h1 : Nat.card (K.subgroupOf H) = Nat.card K :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKleH).toEquiv
    have h2 : Nat.card (K₀.subgroupOf H) = Nat.card K₀ :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK₀le).toEquiv
    rw [h1, h2, hKcard, hK₀card]
  have hsubEq : K.subgroupOf H = K₀.subgroupOf H :=
    cyclic_subgroup_eq_of_natCard_eq hHcyc hcardSub
  ext x
  constructor
  · intro hx
    have hx' : (⟨x, hKleH hx⟩ : H) ∈ K.subgroupOf H := hx
    rw [hsubEq] at hx'
    exact hx'
  · intro hx
    have hx' : (⟨x, hK₀le hx⟩ : H) ∈ K₀.subgroupOf H := hx
    rw [← hsubEq] at hx'
    exact hx'

/-- **Classification of proper non-trivial cyclic breaking points** in a finite group:
$H$ is a proper non-trivial cyclic breaking point of $G$ if and only if either
$G \cong C_{p^n}$ ($p$ prime, $n \ge 2$) and $H = p^{n-i} G \cong C_{p^i}$ ($1 \le i < n$),
or $G \cong Q_{2^n}$ ($n \ge 3$) and $H = Z(G) \cong C_2$. -/
theorem isCyclicBreakingPoint_iff_cyclic_or_quaternion [Finite G] {H : Subgroup G}
    (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    IsCyclicBreakingPoint H ↔
      (∃ p n i : ℕ, p.Prime ∧ 2 ≤ n ∧ 1 ≤ i ∧ i < n ∧
        Nonempty (G ≃* Multiplicative (ZMod (p ^ n))) ∧
        (H : Set G) = Set.range (fun g : G ↦ g ^ (p ^ (n - i))) ∧
        Nonempty (H ≃* Multiplicative (ZMod (p ^ i)))) ∨
      (∃ n : ℕ, 3 ≤ n ∧
        Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))) ∧
        H = Subgroup.center G ∧
        Nonempty (H ≃* Multiplicative (ZMod 2))) := by
  constructor
  · intro hBP
    obtain ⟨p, hp, hP⟩ := hBP.exists_isPGroup hbot htop
    have : Fact p.Prime := ⟨hp⟩
    have hnt : Nontrivial G := by
      have hgt : 1 < Nat.card G := lt_of_le_of_lt (Nat.succ_le_of_lt Nat.card_pos)
        (card_subgroup_lt_card (lt_top_iff_ne_top.mpr htop))
      exact Finite.one_lt_card_iff_nontrivial.mp hgt
    have huniq := hBP.existsUnique_subgroup_card_eq_prime hp hP hbot htop
    rcases (IsPGroup.existsUnique_subgroup_card_eq_prime_iff hP).mp huniq with
      hcyc | ⟨rfl, k, hk, ⟨e⟩⟩
    · left
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
      have hHp : IsPGroup p H := hP.to_subgroup H
      obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp hHp
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        rw [hi0, pow_zero] at hi
        exact hbot ((Subgroup.card_eq_one).mp hi)
      have hin : i < n := by
        have hlt : p ^ i < p ^ n := by
          rw [← hi, ← hn]
          exact card_subgroup_lt_card (lt_top_iff_ne_top.mpr htop)
        exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
      have hn2 : 2 ≤ n := by omega
      have hHcyc : IsCyclic H := hBP.isCyclic_subgroup (lt_top_iff_ne_top.mpr htop)
      obtain ⟨g, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
      have hHset : (H : Set G) = Set.range (fun x : G ↦ x ^ (p ^ (n - i))) := by
        have hsub := cyclic_subgroup_eq_zpowers_pow hgen H
        rw [hn, hi, Nat.pow_div hin.le hp.pos] at hsub
        rw [hsub, coe_zpowers_pow_eq_range hgen]
      exact ⟨p, n, i, hp, hn2, hi1, hin, mulEquiv_multiplicative_zmod hcyc hn, hHset,
        mulEquiv_multiplicative_zmod hHcyc hi⟩
    · right
      have hHcyc : IsCyclic H := hBP.isCyclic_subgroup (lt_top_iff_ne_top.mpr htop)
      have : NeZero (2 ^ k) := ⟨by positivity⟩
      have hnotboth : ¬ (e.symm (QuaternionGroup.xa 0) ∈ H ∧
          e.symm (QuaternionGroup.xa 1) ∈ H) := by
        rintro ⟨h0, h1⟩
        have hcomm : e.symm (QuaternionGroup.xa 0) * e.symm (QuaternionGroup.xa 1) =
            e.symm (QuaternionGroup.xa 1) * e.symm (QuaternionGroup.xa 0) := by
          have hmul := (IsCyclic.commGroup (α := H)).mul_comm ⟨_, h0⟩ ⟨_, h1⟩
          exact congrArg Subtype.val hmul
        have hcomm' := congrArg e hcomm
        simp only [map_mul, MulEquiv.apply_symm_apply] at hcomm'
        exact quaternion_xa_zero_one_not_comm hk hcomm'
      have hex4 : ∃ y : G, y ∉ H ∧ orderOf y = 4 := by
        by_cases h0 : e.symm (QuaternionGroup.xa 0) ∈ H
        · refine ⟨e.symm (QuaternionGroup.xa 1), fun h1 ↦ hnotboth ⟨h0, h1⟩, ?_⟩
          rw [e.symm.orderOf_eq]
          exact QuaternionGroup.orderOf_xa 1
        · refine ⟨e.symm (QuaternionGroup.xa 0), h0, ?_⟩
          rw [e.symm.orderOf_eq]
          exact QuaternionGroup.orderOf_xa 0
      obtain ⟨y, hyH, hyord⟩ := hex4
      have hHy : H ≤ Subgroup.zpowers y := isCyclicBreakingPoint_iff_notMem_imp.mp hBP y hyH
      have hHdvd4 : Nat.card H ∣ 4 := by
        have h1 := Subgroup.card_dvd_of_le hHy
        rwa [Nat.card_zpowers, hyord] at h1
      have hHne4 : Nat.card H ≠ 4 := by
        intro h4
        have heq : H = Subgroup.zpowers y := by
          refine eq_of_le_of_natCard_eq hHy ?_
          rw [Nat.card_zpowers, hyord, h4]
        exact hyH (heq ▸ Subgroup.mem_zpowers y)
      have hHne1 : Nat.card H ≠ 1 := fun h1 ↦ hbot ((Subgroup.card_eq_one).mp h1)
      have hHcard2 : Nat.card H = 2 := by
        have hle4 : Nat.card H ≤ 4 := Nat.le_of_dvd (by norm_num) hHdvd4
        have hpos : 0 < Nat.card H := Nat.card_pos
        rcases hHdvd4 with ⟨t, ht⟩
        have ht_le : t ≤ 4 := by nlinarith
        interval_cases t <;> omega
      have hmapCard : Nat.card (H.map e.toMonoidHom) = 2 := by
        rw [← Nat.card_congr (Subgroup.equivMapOfInjective H e.toMonoidHom e.injective).toEquiv]
        exact hHcard2
      have h2k : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
      have hmapEq : H.map e.toMonoidHom = Subgroup.center (QuaternionGroup (2 ^ k)) := by
        rw [QuaternionGroup.center_eq_zpowers_a h2k]
        exact (QuaternionGroup.natCard_subgroup_eq_two_iff (by positivity)).mp hmapCard
      have hHcent : H = Subgroup.center G := by
        rw [← map_center_mulEquiv e] at hmapEq
        exact Subgroup.map_injective (f := e.toMonoidHom) e.injective hmapEq
      refine ⟨k + 2, by omega, ?_, hHcent, mulEquiv_multiplicative_zmod hHcyc hHcard2⟩
      rw [Nat.add_sub_cancel]
      exact ⟨e⟩
  · rintro (⟨p, n, i, hp, hn2, hi1, hin, ⟨e⟩, -, -⟩ | ⟨n, hn3, ⟨e⟩, hHcent, -⟩)
    · have : Fact p.Prime := ⟨hp⟩
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
      have hcyc : IsCyclic G := isCyclic_of_surjective e.symm e.symm.surjective
      have hcardG : Nat.card G = p ^ n := by
        rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
          ZMod.card]
      have hPG : IsPGroup p G := IsPGroup.iff_card.mpr ⟨n, hcardG⟩
      obtain ⟨g, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
      rw [isCyclicBreakingPoint_def]
      intro x
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hPG.to_subgroup (Subgroup.zpowers x))
      obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (hPG.to_subgroup H)
      have han : a ≤ n := by
        have hle : p ^ a ≤ p ^ n := by
          rw [← ha, ← hcardG]
          exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
        exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
      have hbn : b ≤ n := by
        have hle : p ^ b ≤ p ^ n := by
          rw [← hb, ← hcardG]
          exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
        exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
      have hXeq := cyclic_subgroup_eq_zpowers_pow hgen (Subgroup.zpowers x)
      have hHeq := cyclic_subgroup_eq_zpowers_pow hgen H
      rw [hcardG, ha, Nat.pow_div han hp.pos] at hXeq
      rw [hcardG, hb, Nat.pow_div hbn hp.pos] at hHeq
      rcases le_total a b with hab | hba
      · left
        rw [hXeq, hHeq, Subgroup.zpowers_le]
        have hdvd : p ^ (n - b) ∣ p ^ (n - a) := Nat.pow_dvd_pow p (by omega)
        obtain ⟨t, ht⟩ := hdvd
        exact Subgroup.mem_zpowers_iff.mpr ⟨(t : ℤ), by rw [zpow_natCast, ← pow_mul, ← ht]⟩
      · right
        rw [hXeq, hHeq, Subgroup.zpowers_le]
        have hdvd : p ^ (n - a) ∣ p ^ (n - b) := Nat.pow_dvd_pow p (by omega)
        obtain ⟨t, ht⟩ := hdvd
        exact Subgroup.mem_zpowers_iff.mpr ⟨(t : ℤ), by rw [zpow_natCast, ← pow_mul, ← ht]⟩
    · rw [isCyclicBreakingPoint_iff_notMem_imp]
      intro x hx
      set k := n - 2
      have hk1 : 1 ≤ k := by omega
      have h2k : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk1)
      have hHmap : H.map (e : G →* QuaternionGroup (2 ^ k)) =
          Subgroup.zpowers (QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k))) := by
        rw [hHcent, map_center_mulEquiv, QuaternionGroup.center_eq_zpowers_a h2k]
      have hy1 : e x ≠ 1 := by
        intro h1
        have hx1 : x = 1 := e.injective (by simpa using h1)
        exact hx (hx1 ▸ H.one_mem)
      have hcardQ : Nat.card (QuaternionGroup (2 ^ k)) = 2 ^ (k + 2) :=
        QuaternionGroup.nat_card_two_pow k
      have hdvd : orderOf (e x) ∣ 2 ^ (k + 2) := by
        rw [← hcardQ]
        exact orderOf_dvd_natCard (e x)
      obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, pow_zero] at hm
        exact hy1 (orderOf_eq_one_iff.mp hm)
      have hord2 : orderOf ((e x) ^ (2 ^ (m - 1))) = 2 := by
        rw [orderOf_pow, hm]
        have hdvd' : 2 ^ (m - 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.gcd_eq_right hdvd', Nat.pow_div (by omega) (by norm_num)]
        have : m - (m - 1) = 1 := by omega
        rw [this, pow_one]
      have ha_eq : (e x) ^ (2 ^ (m - 1)) =
          QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) :=
        (QuaternionGroup.orderOf_eq_two_iff (by positivity)).mp hord2
      have hmem : e.symm (QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k))) ∈
          Subgroup.zpowers x := by
        refine Subgroup.mem_zpowers_iff.mpr ⟨((2 ^ (m - 1) : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast]
        apply e.injective
        rw [map_pow, MulEquiv.apply_symm_apply, ha_eq]
      have hHz : H = Subgroup.zpowers
          (e.symm (QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)))) := by
        apply Subgroup.map_injective (f := (e : G →* QuaternionGroup (2 ^ k))) e.injective
        rw [hHmap, MonoidHom.map_zpowers]
        simp
      rw [hHz, Subgroup.zpowers_le]
      exact hmem

end BreakingPointClassification

/-! ### 3. Equation (4), Lemma 2.2, and Groups with a Unique Minimal Subgroup -/

section Lemma22

variable {G : Type*} [Group G]

/-- Equation (4) ($o(x) = o(xH)|H|$ for all $x \notin H$) automatically implies that $(G, H)$ is
an equal order pair. -/
theorem satisfiesEqFour_imp_isEqualOrderPair {H : Subgroup G} [H.Normal]
    (h4 : ∀ x : G, x ∉ H → orderOf x = orderOf (x : G ⧸ H) * Nat.card H) :
    IsEqualOrderPair H := by
  rw [isEqualOrderPair_iff]
  intro x hx h hh
  have hxh : x * h ∉ H := fun hmem ↦ hx (by
    have := H.mul_mem hmem (H.inv_mem hh)
    simpa using this)
  have hq : ((x * h : G) : G ⧸ H) = (x : G ⧸ H) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h).mpr hh, mul_one]
  rw [h4 (x * h) hxh, hq, ← h4 x hx]

/-- On a finite group $G$ with $H \unlhd G$, equation (4) ($o(x) = o(xH)|H|$ for all
$x \notin H$) holds if and only if $H$ is a cyclic breaking point of $G$. -/
theorem satisfiesEqFour_iff_isCyclicBreakingPoint [Finite G] {H : Subgroup G} [H.Normal] :
    (∀ x : G, x ∉ H → orderOf x = orderOf (x : G ⧸ H) * Nat.card H) ↔
      IsCyclicBreakingPoint H := by
  rw [isCyclicBreakingPoint_iff_notMem_imp]
  refine forall₂_congr fun x _ ↦ ?_
  have hrel := Subgroup.relOrder_mul_natCard_zpowers_inf H x
  rw [Subgroup.relOrder_eq_orderOf_quotientMk H x] at hrel
  have hpos : 0 < orderOf (x : G ⧸ H) := orderOf_pos (x : G ⧸ H)
  constructor
  · intro heq
    have hmul : orderOf (x : G ⧸ H) * Nat.card ↥(Subgroup.zpowers x ⊓ H) =
        orderOf (x : G ⧸ H) * Nat.card H := hrel.trans heq
    have hcard : Nat.card ↥(Subgroup.zpowers x ⊓ H) = Nat.card H :=
      Nat.mul_left_cancel hpos hmul
    have hinf : Subgroup.zpowers x ⊓ H = H := eq_of_le_of_natCard_eq inf_le_right hcard
    exact inf_eq_right.mp hinf
  · intro hle
    have hinf : Subgroup.zpowers x ⊓ H = H := inf_eq_right.mpr hle
    rw [← hrel, hinf]

/-- **Lemma 2.2** of `arXiv:2608.10035`: a proper non-trivial normal equal order pair $(G, H)$
satisfies equation (4) ($o(x) = o(xH)|H|$ for all $x \notin H$) if and only if either
$G \cong C_{p^n}$ ($p$ prime, $n \ge 2$) and $H = p^{n-i} G \cong C_{p^i}$ ($1 \le i < n$),
or $G \cong Q_{2^n}$ ($n \ge 3$) and $H = Z(G) \cong C_2$. -/
theorem lemma_2_2 [Finite G] {H : Subgroup G} [H.Normal]
    (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    (IsEqualOrderPair H ∧
      ∀ x : G, x ∉ H → orderOf x = orderOf (x : G ⧸ H) * Nat.card H) ↔
      (∃ p n i : ℕ, p.Prime ∧ 2 ≤ n ∧ 1 ≤ i ∧ i < n ∧
        Nonempty (G ≃* Multiplicative (ZMod (p ^ n))) ∧
        (H : Set G) = Set.range (fun g : G ↦ g ^ (p ^ (n - i))) ∧
        Nonempty (H ≃* Multiplicative (ZMod (p ^ i)))) ∨
      (∃ n : ℕ, 3 ≤ n ∧
        Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))) ∧
        H = Subgroup.center G ∧
        Nonempty (H ≃* Multiplicative (ZMod 2))) := by
  have hiff : (IsEqualOrderPair H ∧
      ∀ x : G, x ∉ H → orderOf x = orderOf (x : G ⧸ H) * Nat.card H) ↔
      (∀ x : G, x ∉ H → orderOf x = orderOf (x : G ⧸ H) * Nat.card H) :=
    ⟨fun h ↦ h.2, fun h ↦ ⟨satisfiesEqFour_imp_isEqualOrderPair h, h⟩⟩
  rw [hiff, satisfiesEqFour_iff_isCyclicBreakingPoint,
    isCyclicBreakingPoint_iff_cyclic_or_quaternion hbot htop]

/-- **Classification of finite groups with a unique minimal subgroup** (footnote 2 of
`arXiv:2608.10035`): a finite group $G$ has a unique minimal subgroup (atom in the subgroup
lattice) if and only if $G$ is a non-trivial cyclic $p$-group $C_{p^n}$ ($n \ge 1$) or a
generalized quaternion $2$-group $Q_{2^n}$ ($n \ge 3$). -/
theorem existsUnique_isAtom_iff [Finite G] :
    (∃! M : Subgroup G, IsAtom M) ↔
      (∃ p n : ℕ, p.Prime ∧ 1 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod (p ^ n)))) ∨
      (∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) := by
  constructor
  · rintro ⟨M₀, hM₀, huniq⟩
    have hp : (Nat.card M₀).Prime := isAtom_iff_natCard_prime.mp hM₀
    set p := Nat.card M₀
    have : Fact p.Prime := ⟨hp⟩
    have hP : IsPGroup p G := isPGroup_of_prime_dvd_eq hp fun q hq hqdvd ↦ by
      obtain ⟨y, hyord⟩ := exists_orderOf_eq_prime_of_dvd_natCard hq hqdvd
      have hA : IsAtom (Subgroup.zpowers y) := by
        rw [isAtom_iff_natCard_prime, Nat.card_zpowers, hyord]
        exact hq
      have heq : Subgroup.zpowers y = M₀ := huniq _ hA
      rw [← hyord, ← Nat.card_zpowers, heq]
    have hnt : Nontrivial G := by
      have hgt : 1 < Nat.card G := lt_of_lt_of_le hp.one_lt
        (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card M₀))
      exact Finite.one_lt_card_iff_nontrivial.mp hgt
    have huniq_p : ∃! K : Subgroup G, Nat.card K = p := by
      refine ⟨M₀, rfl, fun K hK ↦ huniq K (isAtom_iff_natCard_prime.mpr (hK ▸ hp))⟩
    rcases (IsPGroup.existsUnique_subgroup_card_eq_prime_iff hP).mp huniq_p with
      hcyc | ⟨hp2, k, hk, ⟨e⟩⟩
    · left
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
      have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        rw [hn0, pow_zero] at hn
        exact (Finite.one_lt_card_iff_nontrivial.mpr hnt).ne' hn
      exact ⟨p, n, hp, hn1, mulEquiv_multiplicative_zmod hcyc hn⟩
    · right
      refine ⟨k + 2, by omega, ?_⟩
      rw [Nat.add_sub_cancel]
      exact ⟨e⟩
  · rintro (⟨p, n, hp, hn1, ⟨e⟩⟩ | ⟨n, hn3, ⟨e⟩⟩)
    · have : Fact p.Prime := ⟨hp⟩
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
      have hcyc : IsCyclic G := isCyclic_of_surjective e.symm e.symm.surjective
      have hcardG : Nat.card G = p ^ n := by
        rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
          ZMod.card]
      have hP : IsPGroup p G := IsPGroup.iff_card.mpr ⟨n, hcardG⟩
      have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
        rw [hcardG]
        exact one_lt_pow₀ hp.one_lt (by omega))
      have huniq_p : ∃! K : Subgroup G, Nat.card K = p :=
        (IsPGroup.existsUnique_subgroup_card_eq_prime_iff hP).mpr (Or.inl hcyc)
      have hatom_eq : ∀ M : Subgroup G, IsAtom M ↔ Nat.card M = p := fun M ↦ by
        rw [isAtom_iff_natCard_prime]
        refine ⟨fun hM ↦ ?_, fun hM ↦ hM ▸ hp⟩
        have hdvd : Nat.card M ∣ p ^ n := hcardG ▸ Subgroup.card_subgroup_dvd_card M
        exact (Nat.prime_dvd_prime_iff_eq hM hp).mp (hM.dvd_of_dvd_pow hdvd)
      simpa only [hatom_eq] using huniq_p
    · set k := n - 2
      have hk1 : 1 ≤ k := by omega
      have hcardG : Nat.card G = 2 ^ (k + 2) := by
        rw [Nat.card_congr e.toEquiv, QuaternionGroup.nat_card_two_pow]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hP : IsPGroup 2 G := IsPGroup.iff_card.mpr ⟨k + 2, hcardG⟩
      have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
        rw [hcardG]
        exact one_lt_pow₀ (by norm_num) (by omega))
      have huniq_2 : ∃! K : Subgroup G, Nat.card K = 2 :=
        (IsPGroup.existsUnique_subgroup_card_eq_prime_iff hP).mpr
          (Or.inr ⟨rfl, k, hk1, ⟨e⟩⟩)
      have hatom_eq : ∀ M : Subgroup G, IsAtom M ↔ Nat.card M = 2 := fun M ↦ by
        rw [isAtom_iff_natCard_prime]
        refine ⟨fun hM ↦ ?_, fun hM ↦ hM ▸ Nat.prime_two⟩
        have hdvd : Nat.card M ∣ 2 ^ (k + 2) := hcardG ▸ Subgroup.card_subgroup_dvd_card M
        exact (Nat.prime_dvd_prime_iff_eq hM Nat.prime_two).mp (hM.dvd_of_dvd_pow hdvd)
      simpa only [hatom_eq] using huniq_2

/-- A finite group that is not a $p$-group for any prime $p$ cannot satisfy the cyclic-$p$-group
or generalized-quaternion classification on the right-hand side of Lemma 2.2. -/
theorem not_cyclic_or_quaternion_of_not_isPGroup [Finite G]
    (hnotP : ∀ p : ℕ, p.Prime → ¬ IsPGroup p G) (H : Subgroup G) :
    ¬ ((∃ p n i : ℕ, p.Prime ∧ 2 ≤ n ∧ 1 ≤ i ∧ i < n ∧
        Nonempty (G ≃* Multiplicative (ZMod (p ^ n))) ∧
        (H : Set G) = Set.range (fun g : G ↦ g ^ (p ^ (n - i))) ∧
        Nonempty (H ≃* Multiplicative (ZMod (p ^ i)))) ∨
      (∃ n : ℕ, 3 ≤ n ∧
        Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))) ∧
        H = Subgroup.center G ∧
        Nonempty (H ≃* Multiplicative (ZMod 2)))) := by
  rintro (⟨p, n, _, hp, _, _, _, ⟨e⟩, -, -⟩ | ⟨n, _, ⟨e⟩, -, -⟩)
  · have : Fact p.Prime := ⟨hp⟩
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    have hcardG : Nat.card G = p ^ n := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
        ZMod.card]
    exact hnotP p hp (IsPGroup.iff_card.mpr ⟨n, hcardG⟩)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcardG : Nat.card G = 2 ^ (n - 2 + 2) := by
      rw [Nat.card_congr e.toEquiv, QuaternionGroup.nat_card_two_pow]
    exact hnotP 2 Nat.prime_two (IsPGroup.iff_card.mpr ⟨n - 2 + 2, hcardG⟩)

end Lemma22

end Papers.arxiv_2608_10035
end
