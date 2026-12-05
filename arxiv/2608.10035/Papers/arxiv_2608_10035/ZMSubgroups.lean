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
public import Papers.arxiv_2608_10035.BreakingPoint
public import Papers.arxiv_2608_10035.MainInequalities
public import Papers.arxiv_2608_10035.ZMGroups

import Mathlib.Data.List.TFAE
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ZM-Subgroups, Lemma 2.1, Corollary 1.3, and Footnote 1 Analysis

Formalization of Lemma 2.1, Corollary 1.3, and the analysis of Footnote 1 (including both the
sharp positive cases and the concrete counterexample $\mathrm{ZM}(3, 4, 2)$) from Marius
Tărnăuceanu, *"Two new functions related to the sum of element orders of a finite group"*
(`arXiv:2608.10035`, 2026), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10035.zmOneLeR`: derives $1 \le r$ from $1 < m$, $0 < n$, and
  $r^n \equiv 1 \pmod m$.
* `Papers.arxiv_2608_10035.lemma_2_1`: **Lemma 2.1**, proving the 5-way equivalence
  (`List.TFAE`) for $G = \mathrm{ZM}(m, n, r)$ and $H = \langle a \rangle$ between:
  (a) $(G, H)$ is an equal order pair,
  (b) $(G, H)$ is a Camina pair,
  (c) $G$ is a Frobenius group with kernel $H$,
  (d) $H$ is an isolated subgroup of $G$, and
  (e) $d = n$ and $m_1 \nmid r^{n_1} - 1$ for all proper divisors $1 < m_1 < m$ and
      $1 < n_1 < n$.
* `Papers.arxiv_2608_10035.lemma_2_1_arith_iff`: equivalence between condition (e) and the
  compact divisibility condition from the proof of Lemma 2.1.
* `Papers.arxiv_2608_10035.corollary_1_3_bounds`,
  `Papers.arxiv_2608_10035.corollary_1_3_lower_eq_iff`,
  `Papers.arxiv_2608_10035.corollary_1_3`,
  `Papers.arxiv_2608_10035.corollary_1_3_cyclicElementOrderSum`: **Corollary 1.3**, proving
  $\psi(C_m) + m(\psi(C_n) - 1) \le \psi(\mathrm{ZM}(m, n, r)) < \psi(C_m) + m^2(\psi(C_n) - 1)$
  together with the exact lower-bound equality characterization.
* `Papers.arxiv_2608_10035.corollary_1_3_eq_of_prime_n`,
  `Papers.arxiv_2608_10035.corollary_1_3_eq_of_prime_m_of_d_eq_n`,
  `Papers.arxiv_2608_10035.footnote_1_counterexample_prime_m`,
  `Papers.arxiv_2608_10035.corollary_1_3_equality_witness_zm322`: Footnote 1 analysis showing
  that $n$ prime always gives lower-bound equality, $m$ prime with $d = n$ gives equality, the
  concrete counterexample $\mathrm{ZM}(3, 4, 2)$ ($m = 3$ prime, $d = 2 \ne 4$) breaks equality,
  and $\mathrm{ZM}(3, 2, 2)$ witnesses equality.

## Source correspondence

* `paper.tex`, Section 1 (Corollary 1.3 and Footnote 1,
  lines 129–134) and Section 2 (Lemma 2.1, lines 162–191; proof of Corollary 1.3,
  lines 269–271).

## Formalization Notes

* Footnote 1 (`paper.tex`, line 133) states that the lower-bound equality condition of
  Corollary 1.3 holds "for example, when $m$ or $n$ are primes". When $n$ is prime this is
  unconditionally true (`corollary_1_3_eq_of_prime_n`); when $m$ is prime the proper-divisor
  condition holds vacuously, but $d = n$ is still required
  (`corollary_1_3_eq_of_prime_m_of_d_eq_n`), as refuted by $\mathrm{ZM}(3, 4, 2)$
  (`footnote_1_counterexample_prime_m`).
-/

public section

namespace Papers.arxiv_2608_10035

open scoped Pointwise

/-! ### 1. Basic Structural Helpers for `ZMGroup` -/

/-- If $1 < m$, $0 < n$, and $r^n \equiv 1 \pmod m$, then $1 \le r$. -/
theorem zmOneLeR {m n r : ℕ} (hm : 1 < m) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    1 ≤ r := by
  by_contra hr0
  have hr : r = 0 := by omega
  subst hr
  have h0 : (0 : ℕ) ^ n = 0 := zero_pow hn.ne'
  rw [h0, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hm] at hpow
  omega

section ZMHelpers

private theorem isMulCommutative_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    IsMulCommutative G :=
  ⟨⟨fun x y ↦ (IsCyclic.commGroup (α := G)).mul_comm x y⟩⟩

private theorem baseH_ne_bot {m n r : ℕ} (hm : 1 < m) {hn : 0 < n} {hpow : r ^ n ≡ 1 [MOD m]} :
    (ZMGroup.baseH (hn := hn) (hpow := hpow)) ≠ ⊥ := by
  intro hb
  have hcard : Nat.card (ZMGroup.baseH (hn := hn) (hpow := hpow)) = 1 := by
    rw [hb, Subgroup.card_bot]
  rw [ZMGroup.natCard_baseH] at hcard
  omega

private theorem baseH_ne_top {m n r : ℕ} (hm : 0 < m) (hn : 1 < n)
    {hpow : r ^ n ≡ 1 [MOD m]} :
    (ZMGroup.baseH (hn := by omega) (hpow := hpow)) ≠ ⊤ := by
  intro ht
  have hcard : Nat.card (ZMGroup.baseH (hn := by omega) (hpow := hpow)) = m * n := by
    rw [ht, Nat.card_congr Subgroup.topEquiv.toEquiv, ZMGroup.nat_card]
  rw [ZMGroup.natCard_baseH] at hcard
  nlinarith

private theorem genB_zpow_eq_pow_mod {m n r : ℕ} {hn : 0 < n} {hpow : r ^ n ≡ 1 [MOD m]}
    (z : ℤ) :
    (ZMGroup.genB (hn := hn) (hpow := hpow)) ^ z =
      (ZMGroup.genB (hn := hn) (hpow := hpow)) ^ (z % (n : ℤ)).toNat := by
  let rem : ℤ := z % (n : ℤ)
  let quo : ℤ := z / (n : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hn.ne')
  have hz : z = (rem.toNat : ℤ) + (n : ℤ) * quo := by
    have hdiv := Int.emod_add_mul_ediv z (n : ℤ)
    have hk_cast : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
    linarith
  calc (ZMGroup.genB (hn := hn) (hpow := hpow)) ^ z
      = ZMGroup.genB ^ ((rem.toNat : ℤ) + (n : ℤ) * quo) := by rw [hz]
    _ = ZMGroup.genB ^ (rem.toNat : ℤ) * (ZMGroup.genB ^ (n : ℤ)) ^ quo := by
        rw [zpow_add, zpow_mul]
    _ = ZMGroup.genB ^ rem.toNat := by
        rw [zpow_natCast, zpow_natCast, ZMGroup.genB_pow_n, one_zpow, mul_one]

private theorem disjoint_baseH_zpowers_genB {m n r : ℕ} {hn : 0 < n}
    {hpow : r ^ n ≡ 1 [MOD m]} :
    Disjoint (ZMGroup.baseH (hn := hn) (hpow := hpow))
      (Subgroup.zpowers (ZMGroup.genB (hn := hn) (hpow := hpow))) := by
  rw [Subgroup.disjoint_def]
  intro g hgH hgK
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgK
  rw [genB_zpow_eq_pow_mod z] at hgH ⊢
  set k : ℕ := (z % (n : ℤ)).toNat
  have hk_lt : k < n := by
    have hlt : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hn)
    have hnn : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hn.ne')
    omega
  rw [← ZMGroup.alpha_zero_right, ZMGroup.mem_baseH_alpha_iff] at hgH
  have hk0 : k = 0 := Nat.eq_zero_of_dvd_of_lt hgH hk_lt
  rw [hk0, pow_zero]

private theorem isComplement'_baseH_zpowers_genB {m n r : ℕ} (hm : 0 < m) {hn : 0 < n}
    {hpow : r ^ n ≡ 1 [MOD m]} :
    (ZMGroup.baseH (hn := hn) (hpow := hpow)).IsComplement'
      (Subgroup.zpowers (ZMGroup.genB (hn := hn) (hpow := hpow))) := by
  let G := ZMGroup m n r hn hpow
  let H : Subgroup G := ZMGroup.baseH
  let K : Subgroup G := Subgroup.zpowers (ZMGroup.genB (hn := hn) (hpow := hpow))
  constructor
  · rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
    dsimp only at heq
    have hmem : (h₂ : G)⁻¹ * (h₁ : G) = (k₂ : G) * (k₁ : G)⁻¹ := by
      calc (h₂ : G)⁻¹ * (h₁ : G)
          = (h₂ : G)⁻¹ * ((h₁ : G) * (k₁ : G)) * (k₁ : G)⁻¹ := by group
        _ = (h₂ : G)⁻¹ * ((h₂ : G) * (k₂ : G)) * (k₁ : G)⁻¹ := by rw [heq]
        _ = (k₂ : G) * (k₁ : G)⁻¹ := by group
    have h1 : (h₂ : G)⁻¹ * (h₁ : G) = 1 := by
      have hH : (h₂ : G)⁻¹ * (h₁ : G) ∈ H := H.mul_mem (H.inv_mem h₂.2) h₁.2
      have hK : (h₂ : G)⁻¹ * (h₁ : G) ∈ K := by
        rw [hmem]
        exact K.mul_mem k₂.2 (K.inv_mem k₁.2)
      exact (Subgroup.disjoint_def.mp disjoint_baseH_zpowers_genB) hH hK
    have hh : h₁ = h₂ := Subtype.ext (eq_of_inv_mul_eq_one h1).symm
    have hk : k₁ = k₂ := by
      rw [h1] at hmem
      exact Subtype.ext (eq_of_mul_inv_eq_one hmem.symm).symm
    exact Prod.ext hh hk
  · intro g
    obtain ⟨⟨x, y⟩, rfl, -⟩ := ZMGroup.existsUnique_alpha (hn := hn) (hpow := hpow) hm g
    have haH : (ZMGroup.genA (hn := hn) (hpow := hpow)) ^ (y : ℕ) ∈ H := by
      dsimp only [H]
      rw [ZMGroup.baseH_eq_zpowers_genA]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    have hconjH : (ZMGroup.genB (hn := hn) (hpow := hpow)) ^ (x : ℕ) *
        ZMGroup.genA ^ (y : ℕ) * (ZMGroup.genB ^ (x : ℕ))⁻¹ ∈ H :=
      (ZMGroup.instNormalBaseH (hn := hn) (hpow := hpow)).conj_mem _ haH _
    have hbK : (ZMGroup.genB (hn := hn) (hpow := hpow)) ^ (x : ℕ) ∈ K :=
      Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    refine ⟨(⟨_, hconjH⟩, ⟨_, hbK⟩), ?_⟩
    dsimp only
    rw [ZMGroup.alpha_def]
    group

private theorem zmGroup_not_isPGroup {m n r : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hpow : r ^ n ≡ 1 [MOD m]) (hcop_mn : m.Coprime n) :
    ∀ p : ℕ, p.Prime → ¬ IsPGroup p (ZMGroup m n r (by omega) hpow) := by
  intro p hp hP
  have : Finite (ZMGroup m n r (by omega) hpow) := ZMGroup.finite (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  rw [ZMGroup.nat_card] at hk
  obtain ⟨q₁, hq₁, hq₁m⟩ := Nat.exists_prime_and_dvd hm.ne'
  obtain ⟨q₂, hq₂, hq₂n⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hq₁p : q₁ = p :=
    (Nat.prime_dvd_prime_iff_eq hq₁ hp).mp
      (hq₁.dvd_of_dvd_pow (hk ▸ dvd_mul_of_dvd_left hq₁m n))
  have hq₂p : q₂ = p :=
    (Nat.prime_dvd_prime_iff_eq hq₂ hp).mp
      (hq₂.dvd_of_dvd_pow (hk ▸ dvd_mul_of_dvd_right hq₂n m))
  have hpm : p ∣ m := hq₁p ▸ hq₁m
  have hpn : p ∣ n := hq₂p ▸ hq₂n
  have hp1 : p ∣ 1 := hcop_mn.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn
  exact hp.not_dvd_one hp1

private theorem zmGroup_isMetabelian {m n r : ℕ} {hn : 0 < n} {hpow : r ^ n ≡ 1 [MOD m]} :
    Group.IsMetabelian (ZMGroup m n r hn hpow) := by
  let G := ZMGroup m n r hn hpow
  let H : Subgroup G := ZMGroup.baseH
  have hQcomm : IsMulCommutative (G ⧸ H) := by
    let e := ZMGroup.quotient_baseH_mulEquiv (hn := hn) (hpow := hpow)
    refine ⟨⟨fun x y ↦ e.injective ?_⟩⟩
    rw [map_mul, map_mul, mul_comm]
  have hderQ : Subgroup.derivedSeries (G ⧸ H) 1 = ⊥ :=
    Group.derivedLength_le_iff.mp (Group.derivedLength_le_one_iff_isMulCommutative.mpr hQcomm)
  have hcomm_le : _root_.commutator G ≤ H := by
    rw [← Subgroup.derivedSeries_one]
    exact (Subgroup.derivedSeries_quotient_eq_bot_iff H 1).mp hderQ
  have hHcomm : IsMulCommutative H := isMulCommutative_of_isCyclic
  rw [Group.isMetabelian_iff_isMulCommutative_commutator]
  refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
  have hmul : (⟨x.1, hcomm_le x.2⟩ : H) * ⟨y.1, hcomm_le y.2⟩ =
      ⟨y.1, hcomm_le y.2⟩ * ⟨x.1, hcomm_le x.2⟩ :=
    hHcomm.is_comm.comm ⟨x.1, hcomm_le x.2⟩ ⟨y.1, hcomm_le y.2⟩
  exact congrArg (Subtype.val : H → G) hmul

private theorem dvd_pow_sub_one_iff_d_dvd {m n r : ℕ} (hm : 1 < m) (hn : 0 < n)
    (hpow : r ^ n ≡ 1 [MOD m]) (k : ℕ) :
    m ∣ r ^ k - 1 ↔ ZMGroup.d m n r hn hpow ∣ k := by
  have hr1 : 1 ≤ r := zmOneLeR hm hn hpow
  have hrk : 1 ≤ r ^ k := Nat.one_le_pow k r hr1
  rw [ZMGroup.d_def, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro hdvd
    have hcast : ((r ^ k - 1 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hrk, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hcast
    ext
    rw [Units.val_pow_eq_pow_val, zmUnit_val, Units.val_one, hcast]
  · intro hunit
    have hcast : ((r : ZMod m) ^ k) = 1 := by
      have h := congrArg Units.val hunit
      rwa [Units.val_pow_eq_pow_val, zmUnit_val, Units.val_one] at h
    refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
    rw [Nat.cast_sub hrk, Nat.cast_pow, Nat.cast_one, hcast, sub_self]

end ZMHelpers

/-! ### 2. Lemma 2.1: Five-Way Characterization of Isolated/Frobenius ZM-Pairs -/

section Lemma21

/-- Equivalence between condition (e) of Lemma 2.1 and the compact divisibility formulation
(matching the proof of Lemma 2.1 in Section 2). -/
theorem lemma_2_1_arith_iff {m n r : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hpow : r ^ n ≡ 1 [MOD m]) (hcop_mr : m.Coprime (r - 1)) :
    (ZMGroup.d m n r (by omega) hpow = n ∧
      ∀ m₁ n₁ : ℕ, m₁ ∣ m → 1 < m₁ → m₁ < m → n₁ ∣ n → 1 < n₁ → n₁ < n →
        ¬ (m₁ ∣ r ^ n₁ - 1)) ↔
    (∀ m₁ n₁ : ℕ, m₁ ∣ m → 1 < m₁ → n₁ ∣ n → n₁ < n → ¬ (m₁ ∣ r ^ n₁ - 1)) := by
  constructor
  · rintro ⟨hd, hprop⟩ m₁ n₁ hm₁ hm₁_gt hn₁ hn₁_lt hdvd
    have hn₁_pos : 0 < n₁ := Nat.pos_of_dvd_of_pos hn₁ (by omega)
    have hm₁_le : m₁ ≤ m := Nat.le_of_dvd (by omega) hm₁
    rcases lt_or_eq_of_le hm₁_le with hm₁_lt | hm₁_eq
    · by_cases hn₁_eq : n₁ = 1
      · subst hn₁_eq
        rw [pow_one] at hdvd
        have h1 : m₁ ∣ 1 := hcop_mr.gcd_eq_one ▸ Nat.dvd_gcd hm₁ hdvd
        have hle : m₁ ≤ 1 := Nat.le_of_dvd (by norm_num) h1
        omega
      · exact hprop m₁ n₁ hm₁ hm₁_gt hm₁_lt hn₁ (by omega) hn₁_lt hdvd
    · rw [hm₁_eq] at hdvd
      have hdn₁ : ZMGroup.d m n r (by omega) hpow ∣ n₁ :=
        (dvd_pow_sub_one_iff_d_dvd hm (by omega) hpow n₁).mp hdvd
      rw [hd] at hdn₁
      have hle : n ≤ n₁ := Nat.le_of_dvd hn₁_pos hdn₁
      omega
  · intro hall
    refine ⟨?_, fun m₁ n₁ hm₁ hm₁_gt _ hn₁ _ hn₁_lt ↦ hall m₁ n₁ hm₁ hm₁_gt hn₁ hn₁_lt⟩
    have hd_dvd : ZMGroup.d m n r (by omega) hpow ∣ n := ZMGroup.d_dvd_n
    have hd_le : ZMGroup.d m n r (by omega) hpow ≤ n := Nat.le_of_dvd (by omega) hd_dvd
    by_contra hne
    have hd_lt : ZMGroup.d m n r (by omega) hpow < n := lt_of_le_of_ne hd_le hne
    have hmdvd : m ∣ r ^ (ZMGroup.d m n r (by omega) hpow) - 1 :=
      (dvd_pow_sub_one_iff_d_dvd hm (by omega) hpow _).mpr dvd_rfl
    exact hall m (ZMGroup.d m n r (by omega) hpow) dvd_rfl hm hd_dvd hd_lt hmdvd

private theorem lemma_2_1_a_imp_b {m n r : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hpow : r ^ n ≡ 1 [MOD m]) (hcop_mn : m.Coprime n)
    (hEO : IsEqualOrderPair (ZMGroup.baseH (hn := by omega) (hpow := hpow))) :
    IsCaminaPair (ZMGroup.baseH (hn := by omega) (hpow := hpow)) := by
  have hn0 : 0 < n := by omega
  let G := ZMGroup m n r hn0 hpow
  let H : Subgroup G := ZMGroup.baseH
  have : Finite G := ZMGroup.finite (by omega)
  have hEO' := isEqualOrderPair_iff.mp hEO
  have hconj_alpha : ∀ x : Fin n, 1 ≤ (x : ℕ) → ∀ y : Fin m,
      IsConj ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (x : ℕ))
        (ZMGroup.alpha (x : ℕ) (y : ℕ)) := by
    intro x hx1 y
    have hbx_notH : (ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (x : ℕ) ∉ H := by
      dsimp only [H]
      rw [← ZMGroup.alpha_zero_right, ZMGroup.mem_baseH_alpha_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) x.2
    have hay_memH : (ZMGroup.genA (hn := hn0) (hpow := hpow)) ^ (y : ℕ) ∈ H := by
      dsimp only [H]
      rw [ZMGroup.baseH_eq_zpowers_genA]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    have hord : orderOf (ZMGroup.alpha (hn := hn0) (hpow := hpow) (x : ℕ) (y : ℕ)) =
        orderOf ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (x : ℕ)) := by
      rw [ZMGroup.alpha_def]
      exact hEO' _ hbx_notH _ hay_memH
    have hcard : Nat.card (Subgroup.zpowers
          ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (x : ℕ))) =
        Nat.card (Subgroup.zpowers
          (ZMGroup.alpha (hn := hn0) (hpow := hpow) (x : ℕ) (y : ℕ))) := by
      rw [Nat.card_zpowers, Nat.card_zpowers, hord]
    obtain ⟨g, hg⟩ :=
      (ZMGroup.isConj_subgroups_iff_natCard_eq (hn := hn0) (hpow := hpow)
        (by omega) hcop_mn _ _).mpr hcard
    obtain ⟨⟨u, v⟩, hginv, -⟩ := ZMGroup.existsUnique_alpha (hn := hn0) (hpow := hpow)
      (by omega) g⁻¹
    have hg_eq : g = (ZMGroup.alpha (hn := hn0) (hpow := hpow) (u : ℕ) (v : ℕ))⁻¹ := by
      simpa using congrArg Inv.inv hginv
    have hmem_map : ZMGroup.alpha (hn := hn0) (hpow := hpow) (x : ℕ) (y : ℕ) ∈
        (Subgroup.zpowers ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (x : ℕ))).map
          (MulAut.conj g).toMonoidHom := by
      have h1 : ZMGroup.alpha (hn := hn0) (hpow := hpow) (x : ℕ) (y : ℕ) ∈
          MulAut.conj g •
            Subgroup.zpowers ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (x : ℕ)) := by
        rw [hg]
        exact Subgroup.mem_zpowers _
      exact h1
    obtain ⟨w, hw, hgw⟩ := Subgroup.mem_map.mp hmem_map
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    set k : ℕ := (z % (n : ℤ)).toNat
    have hw_pow : ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (x : ℕ)) ^ z =
        ZMGroup.genB ^ ((x : ℕ) * k) := by
      calc ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (x : ℕ)) ^ z
          = (ZMGroup.genB ^ z) ^ (x : ℕ) := by
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        _ = (ZMGroup.genB ^ k) ^ (x : ℕ) := by rw [genB_zpow_eq_pow_mod z]
        _ = ZMGroup.genB ^ ((x : ℕ) * k) := by rw [← pow_mul, mul_comm]
    have hconj_eq : ZMGroup.alpha (hn := hn0) (hpow := hpow) (x : ℕ) (y : ℕ) =
        (ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ ((x : ℕ) * k) *
          ZMGroup.genA ^ (((v : ℕ) : ℤ) * (1 - (r : ℤ) ^ ((x : ℕ) * k))) := by
      have hgw' : g * (((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (x : ℕ)) ^ z) * g⁻¹ =
          ZMGroup.alpha (x : ℕ) (y : ℕ) := hgw
      rw [hg_eq, inv_inv, hw_pow, ZMGroup.conj_alpha_genB_pow] at hgw'
      exact hgw'.symm
    have hB_eq : (ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ ((x : ℕ) * k) =
        ZMGroup.genB ^ (x : ℕ) := by
      have hdiff : ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ ((x : ℕ) * k))⁻¹ *
          ZMGroup.genB ^ (x : ℕ) =
          ZMGroup.genA ^ (((v : ℕ) : ℤ) * (1 - (r : ℤ) ^ ((x : ℕ) * k))) *
            (ZMGroup.genA ^ (y : ℕ))⁻¹ := by
        have h1 : (ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (x : ℕ) *
            ZMGroup.genA ^ (y : ℕ) =
            ZMGroup.genB ^ ((x : ℕ) * k) *
              ZMGroup.genA ^ (((v : ℕ) : ℤ) * (1 - (r : ℤ) ^ ((x : ℕ) * k))) := by
          simpa [ZMGroup.alpha_def] using hconj_eq
        calc ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ ((x : ℕ) * k))⁻¹ *
              ZMGroup.genB ^ (x : ℕ)
            = (ZMGroup.genB ^ ((x : ℕ) * k))⁻¹ *
                (ZMGroup.genB ^ (x : ℕ) * ZMGroup.genA ^ (y : ℕ)) *
                (ZMGroup.genA ^ (y : ℕ))⁻¹ := by group
          _ = (ZMGroup.genB ^ ((x : ℕ) * k))⁻¹ *
                (ZMGroup.genB ^ ((x : ℕ) * k) *
                  ZMGroup.genA ^ (((v : ℕ) : ℤ) * (1 - (r : ℤ) ^ ((x : ℕ) * k)))) *
                (ZMGroup.genA ^ (y : ℕ))⁻¹ := by rw [h1]
          _ = ZMGroup.genA ^ (((v : ℕ) : ℤ) * (1 - (r : ℤ) ^ ((x : ℕ) * k))) *
                (ZMGroup.genA ^ (y : ℕ))⁻¹ := by group
      have hH_mem : ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ ((x : ℕ) * k))⁻¹ *
          ZMGroup.genB ^ (x : ℕ) ∈ H := by
        dsimp only [H]
        rw [hdiff, ZMGroup.baseH_eq_zpowers_genA]
        exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)
          (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
      have hK_mem : ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ ((x : ℕ) * k))⁻¹ *
          ZMGroup.genB ^ (x : ℕ) ∈
          Subgroup.zpowers (ZMGroup.genB (hn := hn0) (hpow := hpow)) :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
          (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
      have h1 := (Subgroup.disjoint_def.mp disjoint_baseH_zpowers_genB) hH_mem hK_mem
      exact eq_of_inv_mul_eq_one h1
    refine isConj_iff.mpr ⟨g, ?_⟩
    have hgw' : g * (((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (x : ℕ)) ^ z) * g⁻¹ =
        ZMGroup.alpha (x : ℕ) (y : ℕ) := hgw
    rwa [hw_pow, hB_eq] at hgw'
  rw [isCaminaPair_iff]
  refine ⟨ZMGroup.instNormalBaseH, baseH_ne_bot hm, baseH_ne_top (by omega) hn, fun x hx h hh ↦ ?_⟩
  obtain ⟨⟨u, y₁⟩, rfl, -⟩ := ZMGroup.existsUnique_alpha (hn := hn0) (hpow := hpow)
    (by omega) x
  have hu1 : 1 ≤ (u : ℕ) := by
    by_contra hu0
    have h0 : (u : ℕ) = 0 := by omega
    apply hx
    rw [ZMGroup.mem_baseH_alpha_iff, h0]
    exact dvd_zero n
  obtain ⟨⟨u', y₂⟩, hmul, -⟩ := ZMGroup.existsUnique_alpha (hn := hn0) (hpow := hpow)
    (by omega) (ZMGroup.alpha (u : ℕ) (y₁ : ℕ) * h)
  have hu_eq : u' = u := by
    have hdiff : ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (u : ℕ))⁻¹ *
        ZMGroup.genB ^ (u' : ℕ) ∈ H := by
      have h1 : (ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (u' : ℕ) *
          ZMGroup.genA ^ (y₂ : ℕ) =
          ZMGroup.genB ^ (u : ℕ) * (ZMGroup.genA ^ (y₁ : ℕ) * h) := by
        have := hmul.symm
        rw [ZMGroup.alpha_def, ZMGroup.alpha_def, mul_assoc] at this
        exact this
      have heq : ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (u : ℕ))⁻¹ *
          ZMGroup.genB ^ (u' : ℕ) =
          ZMGroup.genA ^ (y₁ : ℕ) * h * (ZMGroup.genA ^ (y₂ : ℕ))⁻¹ := by
        calc ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (u : ℕ))⁻¹ *
              ZMGroup.genB ^ (u' : ℕ)
            = (ZMGroup.genB ^ (u : ℕ))⁻¹ *
                (ZMGroup.genB ^ (u' : ℕ) * ZMGroup.genA ^ (y₂ : ℕ)) *
                (ZMGroup.genA ^ (y₂ : ℕ))⁻¹ := by group
          _ = (ZMGroup.genB ^ (u : ℕ))⁻¹ *
                (ZMGroup.genB ^ (u : ℕ) * (ZMGroup.genA ^ (y₁ : ℕ) * h)) *
                (ZMGroup.genA ^ (y₂ : ℕ))⁻¹ := by rw [h1]
          _ = ZMGroup.genA ^ (y₁ : ℕ) * h * (ZMGroup.genA ^ (y₂ : ℕ))⁻¹ := by group
      rw [heq]
      have ha1 : (ZMGroup.genA (hn := hn0) (hpow := hpow)) ^ (y₁ : ℕ) ∈ H := by
        dsimp only [H]
        rw [ZMGroup.baseH_eq_zpowers_genA]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
      have ha2 : (ZMGroup.genA (hn := hn0) (hpow := hpow)) ^ (y₂ : ℕ) ∈ H := by
        dsimp only [H]
        rw [ZMGroup.baseH_eq_zpowers_genA]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
      exact H.mul_mem (H.mul_mem ha1 hh) (H.inv_mem ha2)
    have hK : ((ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (u : ℕ))⁻¹ *
        ZMGroup.genB ^ (u' : ℕ) ∈
        Subgroup.zpowers (ZMGroup.genB (hn := hn0) (hpow := hpow)) :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
    have h1 := (Subgroup.disjoint_def.mp disjoint_baseH_zpowers_genB) hdiff hK
    have hBeq : (ZMGroup.genB (hn := hn0) (hpow := hpow)) ^ (u' : ℕ) =
        ZMGroup.genB ^ (u : ℕ) := (eq_of_inv_mul_eq_one h1).symm
    have hα : ZMGroup.alpha (hn := hn0) (hpow := hpow) (u' : ℕ) 0 =
        ZMGroup.alpha (u : ℕ) 0 := by
      rw [ZMGroup.alpha_zero_right, ZMGroup.alpha_zero_right, hBeq]
    exact Fin.ext ((ZMGroup.alpha_eq_iff u'.2 (by omega) u.2 (by omega)).mp hα).1
  subst hu_eq
  rw [hmul]
  exact (hconj_alpha u' hu1 y₁).symm.trans (hconj_alpha u' hu1 y₂)

private theorem lemma_2_1_b_imp_c {m n r : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hpow : r ^ n ≡ 1 [MOD m])
    (hC : IsCaminaPair (ZMGroup.baseH (hn := by omega) (hpow := hpow))) :
    IsFrobeniusKernel (ZMGroup.baseH (hn := by omega) (hpow := hpow)) := by
  have hn0 : 0 < n := by omega
  let G := ZMGroup m n r hn0 hpow
  let H : Subgroup G := ZMGroup.baseH
  let K : Subgroup G := Subgroup.zpowers (ZMGroup.genB (hn := hn0) (hpow := hpow))
  have : Finite G := ZMGroup.finite (by omega)
  obtain ⟨hN, hbot, htop, hconj⟩ := isCaminaPair_iff.mp hC
  rw [isFrobeniusKernel_iff_exists_isComplement'_fixedPointFree]
  refine ⟨hN, hbot, htop, K, isComplement'_baseH_zpowers_genB (by omega),
    fun k hk hk1 h hh hh1 hfix ↦ ?_⟩
  have hk_notH : k ∉ H := fun hkH ↦
    hk1 ((Subgroup.disjoint_def.mp disjoint_baseH_zpowers_genB) hkH hk)
  let C : Subgroup G := Subgroup.centralizer {k}
  have hex_g : ∀ y : H, ∃ g : G, g * k * g⁻¹ = k * (y : G) := fun y ↦
    isConj_iff.mp (hconj k hk_notH y.1 y.2)
  choose g hg using hex_g
  let Φ : H × C → G := fun p ↦ g p.1 * (p.2 : G)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨y₁, c₁⟩ ⟨y₂, c₂⟩ heq
    dsimp only [Φ] at heq
    have hc1 : (c₁ : G) * k * (c₁ : G)⁻¹ = k := by
      have hcomm := Subgroup.mem_centralizer_iff.mp c₁.2 k (Set.mem_singleton k)
      calc (c₁ : G) * k * (c₁ : G)⁻¹ = (k * (c₁ : G)) * (c₁ : G)⁻¹ := by rw [← hcomm]
        _ = k := by group
    have hc2 : (c₂ : G) * k * (c₂ : G)⁻¹ = k := by
      have hcomm := Subgroup.mem_centralizer_iff.mp c₂.2 k (Set.mem_singleton k)
      calc (c₂ : G) * k * (c₂ : G)⁻¹ = (k * (c₂ : G)) * (c₂ : G)⁻¹ := by rw [← hcomm]
        _ = k := by group
    have hconj1 : (g y₁ * (c₁ : G)) * k * (g y₁ * (c₁ : G))⁻¹ = k * (y₁ : G) := by
      calc (g y₁ * (c₁ : G)) * k * (g y₁ * (c₁ : G))⁻¹
          = g y₁ * ((c₁ : G) * k * (c₁ : G)⁻¹) * (g y₁)⁻¹ := by group
        _ = g y₁ * k * (g y₁)⁻¹ := by rw [hc1]
        _ = k * (y₁ : G) := hg y₁
    have hconj2 : (g y₂ * (c₂ : G)) * k * (g y₂ * (c₂ : G))⁻¹ = k * (y₂ : G) := by
      calc (g y₂ * (c₂ : G)) * k * (g y₂ * (c₂ : G))⁻¹
          = g y₂ * ((c₂ : G) * k * (c₂ : G)⁻¹) * (g y₂)⁻¹ := by group
        _ = g y₂ * k * (g y₂)⁻¹ := by rw [hc2]
        _ = k * (y₂ : G) := hg y₂
    have hy_eq : y₁ = y₂ := by
      have hky : k * (y₁ : G) = k * (y₂ : G) := by rw [← hconj1, heq, hconj2]
      exact Subtype.ext (mul_left_cancel hky)
    subst hy_eq
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
  have hcard_le : Nat.card H * Nat.card C ≤ Nat.card G := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective Φ hΦ_inj
  rw [ZMGroup.natCard_baseH, ZMGroup.nat_card] at hcard_le
  have hC_le : Nat.card C ≤ n := Nat.le_of_mul_le_mul_left hcard_le (by omega)
  have hK_le_C : K ≤ C := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    have hKcomm : IsMulCommutative K := isMulCommutative_of_isCyclic
    exact congrArg (Subtype.val : K → G) (hKcomm.is_comm.comm ⟨k, hk⟩ ⟨x, hx⟩)
  have hK_card : Nat.card K = n := by
    rw [Nat.card_zpowers, ZMGroup.orderOf_genB]
  have hKC : K = C := Subgroup.eq_of_le_of_card_ge hK_le_C (by rw [hK_card]; exact hC_le)
  have hhC : h ∈ C := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    calc k * h = (k * h * k⁻¹) * k := by group
      _ = h * k := by rw [hfix]
  have hhK : h ∈ K := hKC ▸ hhC
  exact hh1 ((Subgroup.disjoint_def.mp disjoint_baseH_zpowers_genB) hh hhK)

private theorem lemma_2_1_c_imp_d {m n r : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hpow : r ^ n ≡ 1 [MOD m])
    (hF : IsFrobeniusKernel (ZMGroup.baseH (hn := by omega) (hpow := hpow))) :
    (ZMGroup.baseH (hn := by omega) (hpow := hpow)).IsIsolated := by
  let G := ZMGroup m n r (by omega) hpow
  let H : Subgroup G := ZMGroup.baseH
  have : Finite G := ZMGroup.finite (by omega)
  obtain ⟨_, _, _, K', hcompl, hfpf⟩ :=
    isFrobeniusKernel_iff_exists_isComplement'_fixedPointFree.mp hF
  have hcent_le : ∀ h ∈ H, h ≠ 1 → Subgroup.centralizer {h} ≤ H := by
    intro h hh hh1 g hg
    obtain ⟨⟨h₁, k⟩, hg_eq⟩ := hcompl.2 g
    dsimp only at hg_eq
    have hHcomm : IsMulCommutative H := isMulCommutative_of_isCyclic
    have hh1h : (h₁ : G) * h = h * (h₁ : G) :=
      congrArg (Subtype.val : H → G) (hHcomm.is_comm.comm h₁ ⟨h, hh⟩)
    have hgh : h * g = g * h := Subgroup.mem_centralizer_iff.mp hg h (Set.mem_singleton h)
    have hk_fix : (k : G) * h * (k : G)⁻¹ = h := by
      have hkh : (k : G) * h = h * (k : G) := by
        calc (k : G) * h = (h₁ : G)⁻¹ * (g * h) := by rw [← hg_eq]; group
          _ = (h₁ : G)⁻¹ * (h * g) := by rw [← hgh]
          _ = (h₁ : G)⁻¹ * (h * (h₁ : G)) * (k : G) := by rw [← hg_eq]; group
          _ = (h₁ : G)⁻¹ * ((h₁ : G) * h) * (k : G) := by rw [hh1h]
          _ = h * (k : G) := by group
      rw [hkh]
      group
    have hk1 : (k : G) = 1 := by
      by_contra hne
      exact hfpf k.1 k.2 hne h hh hh1 hk_fix
    rw [← hg_eq, hk1, mul_one]
    exact h₁.2
  rw [Subgroup.isIsolated_iff_inf_eq_bot_of_notMem]
  intro x hx
  rw [eq_bot_iff]
  intro y ⟨hyx, hyH⟩
  rw [Subgroup.mem_bot]
  by_contra hy1
  have hcomm : y * x = x * y := by
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyx
    exact (Commute.zpow_left (Commute.refl x) z).eq
  have hxC : x ∈ Subgroup.centralizer {y} := by
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact hcomm
  exact hx (hcent_le y hyH hy1 hxC)

private theorem lemma_2_1_d_imp_a {m n r : ℕ} (hn : 1 < n) (hpow : r ^ n ≡ 1 [MOD m])
    (hiso : (ZMGroup.baseH (hn := by omega) (hpow := hpow)).IsIsolated) :
    IsEqualOrderPair (ZMGroup.baseH (hn := by omega) (hpow := hpow)) := by
  let G := ZMGroup m n r (by omega) hpow
  let H : Subgroup G := ZMGroup.baseH
  have h3 := (satisfiesQuotientOrderEq_iff_isIsolated H).mpr hiso
  rw [isEqualOrderPair_iff]
  intro x hx h hh
  have hxh : x * h ∉ H := fun hmem ↦ hx (by
    have := H.mul_mem hmem (H.inv_mem hh)
    simpa using this)
  have hq : ((x * h : G) : G ⧸ H) = (x : G ⧸ H) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h).mpr hh, mul_one]
  rw [h3 (x * h) hxh, hq, ← h3 x hx]

private theorem lemma_2_1_d_iff_e {m n r : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hpow : r ^ n ≡ 1 [MOD m]) (hcop_mn : m.Coprime n) (hcop_mr : m.Coprime (r - 1)) :
    (ZMGroup.baseH (hn := by omega) (hpow := hpow)).IsIsolated ↔
      (ZMGroup.d m n r (by omega) hpow = n ∧
        ∀ m₁ n₁ : ℕ, m₁ ∣ m → 1 < m₁ → m₁ < m → n₁ ∣ n → 1 < n₁ → n₁ < n →
          ¬ (m₁ ∣ r ^ n₁ - 1)) := by
  have hn0 : 0 < n := by omega
  let G := ZMGroup m n r hn0 hpow
  let H : Subgroup G := ZMGroup.baseH
  have hr1 : 1 ≤ r := zmOneLeR hm hn0 hpow
  rw [lemma_2_1_arith_iff hm hn hpow hcop_mr]
  have heq188 : H.IsIsolated ↔
      ∀ m₁ n₁ : ℕ, m₁ ∣ m → n₁ ∣ n → n₁ ≠ n → (m / m₁) ∣ (r ^ n₁ - 1) → m₁ = m := by
    rw [Subgroup.isIsolated_iff_inf_eq_bot_of_notMem]
    constructor
    · intro hiso m₁ n₁ hm₁ hn₁ hn₁_ne hcyc_dvd
      have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁ (by omega)
      have hn₁_pos : 0 < n₁ := Nat.pos_of_dvd_of_pos hn₁ hn0
      have hn₁_lt : n₁ < n := lt_of_le_of_ne (Nat.le_of_dvd hn0 hn₁) hn₁_ne
      have ht : (m₁, n₁, 0) ∈ ZMGroup.subgroupParamSet m n r :=
        ZMGroup.mem_subgroupParamSet_iff.mpr ⟨hm₁, hn₁, hm₁_pos, by simp⟩
      have hcyc : IsCyclic
          (ZMGroup.paramSubgroup (hn := hn0) (hpow := hpow) m₁ n₁ 0) :=
        (ZMGroup.paramSubgroup_isCyclic_iff (by omega) hr1 hcop_mn ht).mpr hcyc_dvd
      obtain ⟨⟨x, hxK⟩, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
      have hK_eq : ZMGroup.paramSubgroup (hn := hn0) (hpow := hpow) m₁ n₁ 0 =
          Subgroup.zpowers x := by
        ext y
        refine ⟨fun hy ↦ ?_, fun hy ↦ Subgroup.zpowers_le.mpr hxK hy⟩
        have hy_top : (⟨y, hy⟩ : ZMGroup.paramSubgroup (hn := hn0) (hpow := hpow) m₁ n₁ 0) ∈
            Subgroup.zpowers (⟨x, hxK⟩ :
              ZMGroup.paramSubgroup (hn := hn0) (hpow := hpow) m₁ n₁ 0) := by
          rw [hgen]
          exact Subgroup.mem_top _
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy_top
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
      have hx_notH : x ∉ H := by
        intro hxH
        have hKleH : ZMGroup.paramSubgroup (hn := hn0) (hpow := hpow) m₁ n₁ 0 ≤ H := by
          rw [hK_eq]
          exact Subgroup.zpowers_le.mpr hxH
        have halp_mem : ZMGroup.alpha (hn := hn0) (hpow := hpow) n₁ 0 ∈ H := by
          refine hKleH ?_
          rw [ZMGroup.paramSubgroup_def]
          exact Subgroup.subset_closure (by simp)
        dsimp only [H] at halp_mem
        rw [ZMGroup.mem_baseH_alpha_iff] at halp_mem
        exact Nat.not_dvd_of_pos_of_lt hn₁_pos hn₁_lt halp_mem
      have hinf_bot : Subgroup.zpowers x ⊓ H = ⊥ := hiso x hx_notH
      rw [← hK_eq, ZMGroup.paramSubgroup_inf_baseH ht] at hinf_bot
      have ha_one : (ZMGroup.genA (hn := hn0) (hpow := hpow)) ^ m₁ = 1 := by
        have hmem : (ZMGroup.genA (hn := hn0) (hpow := hpow)) ^ m₁ ∈
            (⊥ : Subgroup G) := by
          rw [← hinf_bot]
          exact Subgroup.mem_zpowers _
        exact Subgroup.mem_bot.mp hmem
      have hm_dvd : m ∣ m₁ := (ZMGroup.genA_pow_eq_one_iff m₁).mp ha_one
      exact Nat.dvd_antisymm hm₁ hm_dvd
    · intro h188 x hx
      obtain ⟨⟨⟨m₁, n₁, s⟩, ht⟩, hK⟩ :=
        (ZMGroup.subgroupLatticeEquiv (hn := hn0) (hpow := hpow) (by omega)).surjective
          (Subgroup.zpowers x)
      rw [ZMGroup.subgroupLatticeEquiv_apply] at hK
      have ht' := ZMGroup.mem_subgroupParamSet_iff.mp ht
      dsimp only at ht'
      have hcyc : IsCyclic (ZMGroup.paramSubgroup (hn := hn0) (hpow := hpow) m₁ n₁ s) := by
        rw [hK]
        infer_instance
      have hcyc_dvd : (m / m₁) ∣ (r ^ n₁ - 1) :=
        (ZMGroup.paramSubgroup_isCyclic_iff (by omega) hr1 hcop_mn ht).mp hcyc
      have hn₁_ne : n₁ ≠ n := by
        intro hne
        have hKleH : ZMGroup.paramSubgroup (hn := hn0) (hpow := hpow) m₁ n₁ s ≤ H := by
          rw [ZMGroup.paramSubgroup_def, Subgroup.closure_le]
          intro z hz
          rcases hz with rfl | rfl
          · change (ZMGroup.genA (hn := hn0) (hpow := hpow)) ^ m₁ ∈ ZMGroup.baseH
            rw [ZMGroup.baseH_eq_zpowers_genA]
            exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
          · change ZMGroup.alpha (hn := hn0) (hpow := hpow) n₁ s ∈ ZMGroup.baseH
            rw [ZMGroup.mem_baseH_alpha_iff, hne]
        have hxH : x ∈ H := hKleH (hK.symm ▸ Subgroup.mem_zpowers x)
        exact hx hxH
      have hm₁_eq : m₁ = m := h188 m₁ n₁ ht'.1 ht'.2.1 hn₁_ne hcyc_dvd
      rw [← hK, ZMGroup.paramSubgroup_inf_baseH ht, hm₁_eq, ZMGroup.genA_pow_m,
        Subgroup.zpowers_one_eq_bot]
  rw [heq188]
  constructor
  · intro h188 m₁ n₁ hm₁ hm₁_gt hn₁ hn₁_lt hdvd
    have hm₂_dvd : m / m₁ ∣ m := Nat.div_dvd_of_dvd hm₁
    have hdiv_eq : m / (m / m₁) = m₁ := Nat.div_div_self hm₁ (by omega)
    have h2 : m / m₁ = m := h188 (m / m₁) n₁ hm₂_dvd hn₁ hn₁_lt.ne (by rwa [hdiv_eq])
    have hm₁_1 : m₁ = 1 := by
      rw [← hdiv_eq, h2, Nat.div_self (by omega)]
    omega
  · intro hall m₁ n₁ hm₁ hn₁ hn₁_ne hdvd
    have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁ (by omega)
    have hn₁_lt : n₁ < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hn₁) hn₁_ne
    by_contra hm₁_ne
    have hm₁_lt : m₁ < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hm₁) hm₁_ne
    have hq_gt : 1 < m / m₁ := by
      have hmul : m / m₁ * m₁ = m := Nat.div_mul_cancel hm₁
      nlinarith
    exact hall (m / m₁) n₁ (Nat.div_dvd_of_dvd hm₁) hq_gt hn₁ hn₁_lt hdvd

/-- **Lemma 2.1** of `arXiv:2608.10035`: for $G = \mathrm{ZM}(m, n, r)$ with $m > 1$, $n > 1$,
$\gcd(m, n) = \gcd(m, r - 1) = 1$, $r^n \equiv 1 \pmod m$, $H = \langle a \rangle$, and
$d = \mathrm{ord}_m(r)$, the following five conditions are equivalent:
(a) $(G, H)$ is an equal order pair,
(b) $(G, H)$ is a Camina pair,
(c) $G$ is a Frobenius group with kernel $H$,
(d) $H$ is an isolated subgroup of $G$,
(e) $d = n$ and $m_1 \nmid r^{n_1} - 1$ for all proper divisors $1 < m_1 < m$ and
$1 < n_1 < n$. -/
theorem lemma_2_1 {m n r : ℕ} (hm : 1 < m) (hn : 1 < n) (hpow : r ^ n ≡ 1 [MOD m])
    (hcop_mn : m.Coprime n) (hcop_mr : m.Coprime (r - 1)) :
    [ IsEqualOrderPair (ZMGroup.baseH (hn := by omega) (hpow := hpow)),
      IsCaminaPair (ZMGroup.baseH (hn := by omega) (hpow := hpow)),
      IsFrobeniusKernel (ZMGroup.baseH (hn := by omega) (hpow := hpow)),
      (ZMGroup.baseH (hn := by omega) (hpow := hpow)).IsIsolated,
      ZMGroup.d m n r (by omega) hpow = n ∧
        ∀ m₁ n₁ : ℕ, m₁ ∣ m → 1 < m₁ → m₁ < m → n₁ ∣ n → 1 < n₁ → n₁ < n →
          ¬ (m₁ ∣ r ^ n₁ - 1) ].TFAE := by
  tfae_have 1 → 2 := lemma_2_1_a_imp_b hm hn hpow hcop_mn
  tfae_have 2 → 3 := lemma_2_1_b_imp_c hm hn hpow
  tfae_have 3 → 4 := lemma_2_1_c_imp_d hm hn hpow
  tfae_have 4 → 1 := lemma_2_1_d_imp_a hn hpow
  tfae_have 4 ↔ 5 := lemma_2_1_d_iff_e hm hn hpow hcop_mn hcop_mr
  tfae_finish

end Lemma21

/-! ### 3. Corollary 1.3: Bounds and Lower-Bound Equality for `ZM(m, n, r)` -/

section Corollary13

/-- **Corollary 1.3 (bounds)** of `arXiv:2608.10035`: for $G = \mathrm{ZM}(m, n, r)$ with
$m > 1$, $n > 1$, $\gcd(m, n) = \gcd(m, r - 1) = 1$, and $r^n \equiv 1 \pmod m$,
$\psi(C_m) + m(\psi(C_n) - 1) \le \psi(\mathrm{ZM}(m, n, r)) < \psi(C_m) + m^2(\psi(C_n) - 1)$.
-/
theorem corollary_1_3_bounds {m n r : ℕ} (hm : 1 < m) (hn : 1 < n) (hpow : r ^ n ≡ 1 [MOD m])
    (hcop_mn : m.Coprime n) :
    Monoid.elementOrderSum (Multiplicative (ZMod m)) +
        m * (Monoid.elementOrderSum (Multiplicative (ZMod n)) - 1) ≤
      Monoid.elementOrderSum (ZMGroup m n r (by omega) hpow) ∧
    Monoid.elementOrderSum (ZMGroup m n r (by omega) hpow) <
      Monoid.elementOrderSum (Multiplicative (ZMod m)) +
        m ^ 2 * (Monoid.elementOrderSum (Multiplicative (ZMod n)) - 1) := by
  let G := ZMGroup m n r (by omega) hpow
  let H : Subgroup G := ZMGroup.baseH
  have : Finite G := ZMGroup.finite (by omega)
  have : Group.IsMetabelian G := zmGroup_isMetabelian
  have : IsMulCommutative H := isMulCommutative_of_isCyclic
  have : IsMulCommutative (G ⧸ H) := by
    let e := ZMGroup.quotient_baseH_mulEquiv (hn := by omega) (hpow := hpow)
    refine ⟨⟨fun x y ↦ e.injective ?_⟩⟩
    rw [map_mul, map_mul, mul_comm]
  have hsumH : Monoid.elementOrderSum H = Monoid.elementOrderSum (Multiplicative (ZMod m)) :=
    Monoid.elementOrderSum_congr (ZMGroup.baseH_mulEquiv (hn := by omega) (hpow := hpow))
  have hsumQ : Monoid.elementOrderSum (G ⧸ H) =
      Monoid.elementOrderSum (Multiplicative (ZMod n)) :=
    Monoid.elementOrderSum_congr
      (ZMGroup.quotient_baseH_mulEquiv (hn := by omega) (hpow := hpow))
  have hcardH : Nat.card H = m := ZMGroup.natCard_baseH
  have hbounds := corollary_1_2 H
  rw [hsumH, hsumQ, hcardH] at hbounds
  refine ⟨hbounds.1, lt_of_le_of_ne hbounds.2 ?_⟩
  intro heq
  have heq' : Monoid.elementOrderSum G =
      Monoid.elementOrderSum H + (Nat.card H) ^ 2 * (Monoid.elementOrderSum (G ⧸ H) - 1) := by
    rwa [hsumH, hsumQ, hcardH]
  have hpair4 := (elementOrderSum_eq_upper_bound_iff H).mp heq'
  have hclass := (lemma_2_2 (baseH_ne_bot hm) (baseH_ne_top (by omega) hn)).mp hpair4
  exact not_cyclic_or_quaternion_of_not_isPGroup
    (zmGroup_not_isPGroup hm hn hpow hcop_mn) H hclass

/-- **Corollary 1.3 (lower-bound equality characterization)** of `arXiv:2608.10035`:
equality holds in the lower bound for $\psi(\mathrm{ZM}(m, n, r))$ if and only if $d = n$ and
$m_1 \nmid r^{n_1} - 1$ for all proper divisors $1 < m_1 < m$ and $1 < n_1 < n$. -/
theorem corollary_1_3_lower_eq_iff {m n r : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hpow : r ^ n ≡ 1 [MOD m]) (hcop_mn : m.Coprime n) (hcop_mr : m.Coprime (r - 1)) :
    Monoid.elementOrderSum (ZMGroup m n r (by omega) hpow) =
        Monoid.elementOrderSum (Multiplicative (ZMod m)) +
          m * (Monoid.elementOrderSum (Multiplicative (ZMod n)) - 1) ↔
      ZMGroup.d m n r (by omega) hpow = n ∧
        ∀ m₁ n₁ : ℕ, m₁ ∣ m → 1 < m₁ → m₁ < m → n₁ ∣ n → 1 < n₁ → n₁ < n →
          ¬ (m₁ ∣ r ^ n₁ - 1) := by
  let G := ZMGroup m n r (by omega) hpow
  let H : Subgroup G := ZMGroup.baseH
  have : Finite G := ZMGroup.finite (by omega)
  have hsumH : Monoid.elementOrderSum H = Monoid.elementOrderSum (Multiplicative (ZMod m)) :=
    Monoid.elementOrderSum_congr (ZMGroup.baseH_mulEquiv (hn := by omega) (hpow := hpow))
  have hsumQ : Monoid.elementOrderSum (G ⧸ H) =
      Monoid.elementOrderSum (Multiplicative (ZMod n)) :=
    Monoid.elementOrderSum_congr
      (ZMGroup.quotient_baseH_mulEquiv (hn := by omega) (hpow := hpow))
  have hcardH : Nat.card H = m := ZMGroup.natCard_baseH
  have hlow := elementOrderSum_eq_lower_bound_iff H
  rw [hsumH, hsumQ, hcardH] at hlow
  rw [hlow]
  have htfae := lemma_2_1 hm hn hpow hcop_mn hcop_mr
  have h14 : IsEqualOrderPair H ↔ H.IsIsolated := htfae.out 1 4
  have h45 : H.IsIsolated ↔
      (ZMGroup.d m n r (by omega) hpow = n ∧
        ∀ m₁ n₁ : ℕ, m₁ ∣ m → 1 < m₁ → m₁ < m → n₁ ∣ n → 1 < n₁ → n₁ < n →
          ¬ (m₁ ∣ r ^ n₁ - 1)) := htfae.out 4 5
  exact ⟨fun h ↦ h45.mp h.2, fun h ↦ ⟨h14.mpr (h45.mpr h), h45.mpr h⟩⟩

/-- **Corollary 1.3** of `arXiv:2608.10035`: combined bounds and lower-bound equality
characterization for $\psi(\mathrm{ZM}(m, n, r))$. -/
theorem corollary_1_3 {m n r : ℕ} (hm : 1 < m) (hn : 1 < n) (hpow : r ^ n ≡ 1 [MOD m])
    (hcop_mn : m.Coprime n) (hcop_mr : m.Coprime (r - 1)) :
    Monoid.elementOrderSum (Multiplicative (ZMod m)) +
        m * (Monoid.elementOrderSum (Multiplicative (ZMod n)) - 1) ≤
      Monoid.elementOrderSum (ZMGroup m n r (by omega) hpow) ∧
    Monoid.elementOrderSum (ZMGroup m n r (by omega) hpow) <
      Monoid.elementOrderSum (Multiplicative (ZMod m)) +
        m ^ 2 * (Monoid.elementOrderSum (Multiplicative (ZMod n)) - 1) ∧
    (Monoid.elementOrderSum (ZMGroup m n r (by omega) hpow) =
        Monoid.elementOrderSum (Multiplicative (ZMod m)) +
          m * (Monoid.elementOrderSum (Multiplicative (ZMod n)) - 1) ↔
      ZMGroup.d m n r (by omega) hpow = n ∧
        ∀ m₁ n₁ : ℕ, m₁ ∣ m → 1 < m₁ → m₁ < m → n₁ ∣ n → 1 < n₁ → n₁ < n →
          ¬ (m₁ ∣ r ^ n₁ - 1)) :=
  let hb := corollary_1_3_bounds hm hn hpow hcop_mn
  ⟨hb.1, hb.2, corollary_1_3_lower_eq_iff hm hn hpow hcop_mn hcop_mr⟩

/-- Equivalent formulation of **Corollary 1.3** expressed in terms of `Nat.cyclicElementOrderSum`.
-/
theorem corollary_1_3_cyclicElementOrderSum {m n r : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hpow : r ^ n ≡ 1 [MOD m]) (hcop_mn : m.Coprime n) (hcop_mr : m.Coprime (r - 1)) :
    Nat.cyclicElementOrderSum m + m * (Nat.cyclicElementOrderSum n - 1) ≤
      Monoid.elementOrderSum (ZMGroup m n r (by omega) hpow) ∧
    Monoid.elementOrderSum (ZMGroup m n r (by omega) hpow) <
      Nat.cyclicElementOrderSum m + m ^ 2 * (Nat.cyclicElementOrderSum n - 1) ∧
    (Monoid.elementOrderSum (ZMGroup m n r (by omega) hpow) =
        Nat.cyclicElementOrderSum m + m * (Nat.cyclicElementOrderSum n - 1) ↔
      ZMGroup.d m n r (by omega) hpow = n ∧
        ∀ m₁ n₁ : ℕ, m₁ ∣ m → 1 < m₁ → m₁ < m → n₁ ∣ n → 1 < n₁ → n₁ < n →
          ¬ (m₁ ∣ r ^ n₁ - 1)) := by
  rw [Nat.cyclicElementOrderSum_def m, Nat.cyclicElementOrderSum_def n]
  exact corollary_1_3 hm hn hpow hcop_mn hcop_mr

end Corollary13

/-! ### 4. Footnote 1 Analysis and Concrete Witnesses -/

section Footnote1

/-- **Footnote 1 (true case: $n$ prime)**: when $n$ is prime, equality always holds in the lower
bound of Corollary 1.3. -/
theorem corollary_1_3_eq_of_prime_n {m n r : ℕ} (hm : 1 < m) (hn : n.Prime)
    (hpow : r ^ n ≡ 1 [MOD m]) (hcop_mn : m.Coprime n) (hcop_mr : m.Coprime (r - 1)) :
    Monoid.elementOrderSum (ZMGroup m n r hn.pos hpow) =
      Monoid.elementOrderSum (Multiplicative (ZMod m)) +
        m * (Monoid.elementOrderSum (Multiplicative (ZMod n)) - 1) := by
  refine (corollary_1_3_lower_eq_iff hm hn.one_lt hpow hcop_mn hcop_mr).mpr ⟨?_, ?_⟩
  · have hd_dvd : ZMGroup.d m n r hn.pos hpow ∣ n := ZMGroup.d_dvd_n
    rcases hn.eq_one_or_self_of_dvd _ hd_dvd with h1 | hself
    · exfalso
      have hmdvd : m ∣ r ^ 1 - 1 :=
        (dvd_pow_sub_one_iff_d_dvd hm hn.pos hpow 1).mpr (by rw [h1])
      rw [pow_one] at hmdvd
      have hm1 : m ∣ 1 := hcop_mr.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hmdvd
      have hle : m ≤ 1 := Nat.le_of_dvd (by norm_num) hm1
      omega
    · exact hself
  · intro m₁ n₁ _ _ _ hn₁ hn₁_gt hn₁_lt _
    rcases hn.eq_one_or_self_of_dvd n₁ hn₁ with rfl | rfl <;> omega

/-- **Footnote 1 (repaired prime-$m$ case)**: when $m$ is prime and $d = n$, equality holds in
the lower bound of Corollary 1.3. -/
theorem corollary_1_3_eq_of_prime_m_of_d_eq_n {m n r : ℕ} (hm : m.Prime) (hn : 1 < n)
    (hpow : r ^ n ≡ 1 [MOD m]) (hcop_mn : m.Coprime n) (hcop_mr : m.Coprime (r - 1))
    (hd : ZMGroup.d m n r (by omega) hpow = n) :
    Monoid.elementOrderSum (ZMGroup m n r (by omega) hpow) =
      Monoid.elementOrderSum (Multiplicative (ZMod m)) +
        m * (Monoid.elementOrderSum (Multiplicative (ZMod n)) - 1) := by
  refine (corollary_1_3_lower_eq_iff hm.one_lt hn hpow hcop_mn hcop_mr).mpr ⟨hd, ?_⟩
  intro m₁ n₁ hm₁ hm₁_gt hm₁_lt _ _ _ _
  rcases hm.eq_one_or_self_of_dvd m₁ hm₁ with rfl | rfl <;> omega

/-- **Footnote 1 counterexample for prime $m$ without $d = n$**: for $(m, n, r) = (3, 4, 2)$,
$m = 3$ is prime and all standing ZM-group hypotheses hold, yet $d = 2 \ne 4$,
$H = \langle a \rangle$ is not isolated, and strict inequality holds in the lower bound of
Corollary 1.3. -/
theorem footnote_1_counterexample_prime_m :
    let hpow : 2 ^ 4 ≡ 1 [MOD 3] := by decide
    Nat.Prime 3 ∧
    1 < 3 ∧ 1 < 4 ∧
    Nat.Coprime 3 4 ∧ Nat.Coprime 3 (2 - 1) ∧
    ZMGroup.d 3 4 2 (by decide) hpow = 2 ∧
    ZMGroup.d 3 4 2 (by decide) hpow ≠ 4 ∧
    ¬ (ZMGroup.baseH (m := 3) (n := 4) (r := 2) (hn := by decide) (hpow := hpow)).IsIsolated ∧
    Monoid.elementOrderSum (Multiplicative (ZMod 3)) +
        3 * (Monoid.elementOrderSum (Multiplicative (ZMod 4)) - 1) <
      Monoid.elementOrderSum (ZMGroup 3 4 2 (by decide) hpow) := by
  intro hpow
  have hd_dvd2 : ZMGroup.d 3 4 2 (by decide) hpow ∣ 2 :=
    (dvd_pow_sub_one_iff_d_dvd (by norm_num) (by decide) hpow 2).mp (by decide)
  have hd_ne1 : ZMGroup.d 3 4 2 (by decide) hpow ≠ 1 := by
    intro h1
    have h3 : 3 ∣ 2 ^ 1 - 1 :=
      (dvd_pow_sub_one_iff_d_dvd (by norm_num) (by decide) hpow 1).mpr (by rw [h1])
    norm_num at h3
  have hd_eq2 : ZMGroup.d 3 4 2 (by decide) hpow = 2 := by
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd_dvd2 with h1 | h2
    · exact absurd h1 hd_ne1
    · exact h2
  have hd_ne4 : ZMGroup.d 3 4 2 (by decide) hpow ≠ 4 := by omega
  have hnot_iso :
      ¬ (ZMGroup.baseH (m := 3) (n := 4) (r := 2) (hn := by decide) (hpow := hpow)).IsIsolated := by
    intro hiso
    have h5 := ((lemma_2_1 (m := 3) (n := 4) (r := 2) (by norm_num) (by norm_num) hpow
      (by decide) (by decide)).out 4 5).mp hiso
    exact hd_ne4 h5.1
  have hbounds := corollary_1_3_bounds (m := 3) (n := 4) (r := 2) (by norm_num) (by norm_num)
    hpow (by decide)
  have hne : Monoid.elementOrderSum (ZMGroup 3 4 2 (by decide) hpow) ≠
      Monoid.elementOrderSum (Multiplicative (ZMod 3)) +
        3 * (Monoid.elementOrderSum (Multiplicative (ZMod 4)) - 1) := by
    intro heq
    have h5 := (corollary_1_3_lower_eq_iff (m := 3) (n := 4) (r := 2) (by norm_num) (by norm_num)
      hpow (by decide) (by decide)).mp heq
    exact hd_ne4 h5.1
  exact ⟨Nat.prime_three, by norm_num, by norm_num, by decide, by decide,
    hd_eq2, hd_ne4, hnot_iso, lt_of_le_of_ne hbounds.1 hne.symm⟩

/-- **Positive witness for Lemma 2.1 and Corollary 1.3**: for $(m, n, r) = (3, 2, 2)$
($\mathrm{ZM}(3, 2, 2) \cong S_3$), all five equivalent conditions of Lemma 2.1 hold, equality
holds in the lower bound of Corollary 1.3 with $\psi(\mathrm{ZM}(3, 2, 2)) = 13$, and strict
inequality holds in the upper bound ($13 < 25$). -/
theorem corollary_1_3_equality_witness_zm322 :
    let hpow : 2 ^ 2 ≡ 1 [MOD 3] := by decide
    let H := ZMGroup.baseH (m := 3) (n := 2) (r := 2) (hn := by decide) (hpow := hpow)
    1 < 3 ∧ 1 < 2 ∧
    Nat.Coprime 3 2 ∧ Nat.Coprime 3 (2 - 1) ∧
    ZMGroup.d 3 2 2 (by decide) hpow = 2 ∧
    IsEqualOrderPair H ∧
    IsCaminaPair H ∧
    IsFrobeniusKernel H ∧
    H.IsIsolated ∧
    Monoid.elementOrderSum (ZMGroup 3 2 2 (by decide) hpow) =
      Monoid.elementOrderSum (Multiplicative (ZMod 3)) +
        3 * (Monoid.elementOrderSum (Multiplicative (ZMod 2)) - 1) ∧
    Monoid.elementOrderSum (ZMGroup 3 2 2 (by decide) hpow) = 13 ∧
    Monoid.elementOrderSum (ZMGroup 3 2 2 (by decide) hpow) <
      Monoid.elementOrderSum (Multiplicative (ZMod 3)) +
        3 ^ 2 * (Monoid.elementOrderSum (Multiplicative (ZMod 2)) - 1) := by
  intro hpow H
  have heq : Monoid.elementOrderSum (ZMGroup 3 2 2 (by decide) hpow) =
      Monoid.elementOrderSum (Multiplicative (ZMod 3)) +
        3 * (Monoid.elementOrderSum (Multiplicative (ZMod 2)) - 1) :=
    corollary_1_3_eq_of_prime_n (by norm_num) Nat.prime_two hpow (by decide) (by decide)
  have h5 := (corollary_1_3_lower_eq_iff (m := 3) (n := 2) (r := 2) (by norm_num) (by norm_num)
    hpow (by decide) (by decide)).mp heq
  have htfae := lemma_2_1 (m := 3) (n := 2) (r := 2) (by norm_num) (by norm_num)
    hpow (by decide) (by decide)
  have h1 : IsEqualOrderPair H := (htfae.out 1 5).mpr h5
  have h2 : IsCaminaPair H := (htfae.out 2 5).mpr h5
  have h3 : IsFrobeniusKernel H := (htfae.out 3 5).mpr h5
  have h4 : H.IsIsolated := (htfae.out 4 5).mpr h5
  have hval : Monoid.elementOrderSum (ZMGroup 3 2 2 (by decide) hpow) = 13 := by
    rw [heq, ← Nat.cyclicElementOrderSum_def 3, ← Nat.cyclicElementOrderSum_def 2,
      Nat.cyclicElementOrderSum_three, Nat.cyclicElementOrderSum_two]
  have hbounds := corollary_1_3_bounds (m := 3) (n := 2) (r := 2) (by norm_num) (by norm_num)
    hpow (by decide)
  exact ⟨by norm_num, by norm_num, by decide, by decide, h5.1, h1, h2, h3, h4, heq, hval,
    hbounds.2⟩

end Footnote1

end Papers.arxiv_2608_10035
end
