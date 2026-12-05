module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hal Simpson, Paul J. Truman, "Bicyclic
   biskew braces", arXiv:2606.23004, https://arxiv.org/abs/2606.23004. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Papers.arxiv_2606_23004.Tools

import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.PrincipalUnits

/-!
# Bicyclic Braces of Odd Prime Power Order

This module formalizes Section 3 of Hal Simpson and Paul J. Truman, *Bicyclic biskew braces*
(`arXiv:2606.23004`), classifying bicyclic braces of odd prime power order $p^e$ ($p$ an odd prime,
$e \ge 1$) via cyclic regular subgroups of $\mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$ and explicit
circle operations $x \circ_w y = x + y + w x y$ on $\mathbb{Z}/p^e\mathbb{Z}$, proved in Lean with
standard axioms.

## Main declarations

- `geom_sum_modEq_odd_prime_pow`, `geom_sum_ne_zero_odd_prime`,
  `padicValInt_geom_sum_odd_prime`, `emultiplicity_geom_sum_odd_prime`: $p$-adic congruences and
  valuations for $\sum_{k=0}^{j - 1} t^k$ when $p$ is odd and $v_p(t - 1) \ge 1$.
- `exists_primitiveRoot_zmod_odd_prime_pow`, `orderOf_pow_pred_primitiveRoot`,
  `zpowers_pow_pred_primitiveRoot_eq_ker`, `padicValInt_pow_pred_primitiveRoot_pow_sub_one`:
  primitive root $d \in (\mathbb{Z}/p^e\mathbb{Z})^\times$, generator $q = d^{p - 1}$ of order
  $p^{e - 1}$ of the principal-unit kernel, and valuation $v_p(q^{p^k} - 1) = k + 1$.
- `orderOf_eq_odd_prime_pow_iff`, `isRegularSubgroup_zpowers_of_orderOf_eq_odd_prime_pow`:
  elements of order $p^e$ in $\mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$ and their generated regular
  subgroups.
- `isCyclic_and_isRegularSubgroup_odd_prime_pow_iff`,
  `natCard_cyclic_regularSubgroup_odd_prime_pow`: parametrization of the $p^{e - 1}$ cyclic
  regular subgroups $\langle (1, q^s) \rangle$ ($0 < s \le p^{e - 1}$).
- `exists_units_conj_zpowers_odd_prime_pow_iff_gcd`, `exists_units_conj_zpowers_odd_prime_pow_iff`,
  `finEquivBicyclicBraceIsoClassOddPrimePow`, `natCard_bicyclicBraceIsoClass_odd_prime_pow`:
  $(\mathbb{Z}/p^e\mathbb{Z})^\times$-conjugacy criterion $v_p(s) = v_p(s')$ and enumeration of the
  $e$ isomorphism classes of bicyclic braces of order $p^e$.
- `isRegularSubgroup_zpowers_pow_odd_prime_pow`, `regularSubgroupBraceOddPrimePowEquivCircle`,
  `isBicyclicBrace_zmodCircleBrace_sub_one_odd_prime_pow`, `isUnit_one_add_mul_odd_prime_pow`,
  `isBicyclicBrace_zmodCircleBrace_odd_prime_pow`,
  `nonempty_leftBraceEquiv_zmodCircleBrace_odd_prime_pow_iff`,
  `exists_zmodCircleBrace_odd_prime_pow_rep`, `finEquivBicyclicBraceIsoClassOddPrimePowPow`,
  `existsUnique_skewLeftBraceEquiv_zmodCircleBrace_odd_prime_pow`: explicit circle braces
  $i \circ_w j = i + j + w i j$ and valuation-parameterized classification bridge for Section 5.

## Source correspondence

- `main.tex`, Section 3:
  - `\label{lemma_geometric_congruences}` (lines 155--170): `geom_sum_modEq_odd_prime_pow`,
    `geom_sum_ne_zero_odd_prime`, `padicValInt_geom_sum_odd_prime`,
    `emultiplicity_geom_sum_odd_prime`.
  - Primitive root $d$ and $q = d^{p - 1}$ (lines 172--174, 242):
    `exists_primitiveRoot_zmod_odd_prime_pow`, `orderOf_pow_pred_primitiveRoot`,
    `zpowers_pow_pred_primitiveRoot_eq_ker`, `padicValInt_pow_pred_primitiveRoot_pow_sub_one`.
  - `\label{prop_p_e_order}`, and subgroup count (lines 176--201):
    `orderOf_eq_odd_prime_pow_iff`, `isRegularSubgroup_zpowers_of_orderOf_eq_odd_prime_pow`,
    `isCyclic_and_isRegularSubgroup_odd_prime_pow_iff`,
    `natCard_cyclic_regularSubgroup_odd_prime_pow`.
  - `\label{prop_iso_odd}` and $e$-class enumeration (lines 205--220):
    `exists_units_conj_zpowers_odd_prime_pow_iff_gcd`,
    `exists_units_conj_zpowers_odd_prime_pow_iff`,
    `finEquivBicyclicBraceIsoClassOddPrimePow`, `natCard_bicyclicBraceIsoClass_odd_prime_pow`.
  - `\label{prop_circle_p}`, `\label{cor_circle_p}` (lines 227--247), and Section 5 bridge:
    `isRegularSubgroup_zpowers_pow_odd_prime_pow`, `regularSubgroupBraceOddPrimePowEquivCircle`,
    `isBicyclicBrace_zmodCircleBrace_sub_one_odd_prime_pow`, `isUnit_one_add_mul_odd_prime_pow`,
    `isBicyclicBrace_zmodCircleBrace_odd_prime_pow`,
    `nonempty_leftBraceEquiv_zmodCircleBrace_odd_prime_pow_iff`,
    `exists_zmodCircleBrace_odd_prime_pow_rep`, `finEquivBicyclicBraceIsoClassOddPrimePowPow`,
    `existsUnique_skewLeftBraceEquiv_zmodCircleBrace_odd_prime_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2606_23004

open PaperLib (SkewLeftBraceEquiv)

/-! ### 1. Geometric Congruences and $p$-adic Valuations Modulo Odd Prime Powers -/

section GeometricCongruences

private lemma three_le_of_prime_of_odd {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) : 3 ≤ p := by
  obtain ⟨k, rfl⟩ := hp_odd
  have h2 := hp.two_le
  omega

private lemma sub_one_mul_geom_sum_int (t : ℤ) (c : ℕ) :
    (t - 1) * ∑ k ∈ Finset.range c, t ^ k = t ^ c - 1 := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma geom_sum_mul_factor (t : ℤ) (a b : ℕ) :
    ∑ k ∈ Finset.range (b * a), t ^ k =
      (∑ k ∈ Finset.range a, t ^ k) * ∑ r ∈ Finset.range b, (t ^ a) ^ r := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, add_comm, pow_add]
    ring

private lemma exists_pow_mul_not_dvd_of_padicValInt {p : ℕ} (hp : p.Prime) {z : ℤ} {m : ℕ}
    (hm : padicValInt p z = m) (hz : z ≠ 0) :
    ∃ a : ℤ, z = (p : ℤ) ^ m * a ∧ ¬ (p : ℤ) ∣ a := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ : (p : ℤ) ^ m ∣ z := hm ▸ padicValInt_dvd z
  refine ⟨a, ha, fun hpa ↦ ?_⟩
  rcases hpa with ⟨b, rfl⟩
  have hdvd : (p : ℤ) ^ (m + 1) ∣ z := ⟨b, by rw [ha, pow_succ]; ring⟩
  have hle : m + 1 ≤ padicValInt p z := (padicValInt_dvd_iff (m + 1) z).mp hdvd |>.resolve_left hz
  omega

/-- For an odd prime $p$ and an integer $t$ with $v_p(t - 1) = m \ge 1$, the geometric sum of
length $p^i$ satisfies $\sum_{k=0}^{p^i - 1} t^k \equiv p^i \pmod{p^{m + i}}$ for every
$i \in \mathbb{N}$. -/
theorem geom_sum_modEq_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {t : ℤ} {m : ℕ}
    (hm : padicValInt p (t - 1) = m) (hm1 : 1 ≤ m) (i : ℕ) :
    (∑ k ∈ Finset.range (p ^ i), t ^ k) ≡ (p ^ i : ℤ) [ZMOD (p ^ (m + i) : ℤ)] := by
  have hp3 : 3 ≤ p := three_le_of_prime_of_odd hp hp_odd
  have ht1 : t - 1 ≠ 0 := by
    intro h0
    rw [h0, padicValInt.zero] at hm
    omega
  obtain ⟨a, ha, hpa⟩ := exists_pow_mul_not_dvd_of_padicValInt hp hm ht1
  have ht : t = 1 + (p : ℤ) ^ m * a := by linarith
  have hpuv : (p : ℤ) * (p : ℤ) ^ m * (p : ℤ) ^ m ∣ ((p : ℤ) ^ m) ^ p := by
    rw [← pow_succ', ← pow_add, ← pow_mul]
    exact pow_dvd_pow (p : ℤ) (by nlinarith)
  obtain ⟨y, hy⟩ :=
    ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℤ) (u := (p : ℤ) ^ m) (v := (p : ℤ) ^ m)
      hp dvd_rfl hpuv a i
  have hgeom := sub_one_mul_geom_sum_int t (p ^ i)
  rw [ht] at hgeom
  have hsub : (1 + (p : ℤ) ^ m * a) ^ (p ^ i) - 1 =
      (p : ℤ) ^ m * ((p : ℤ) ^ i * a + (p : ℤ) ^ (m + i) * y) := by
    rw [hy, pow_add]
    ring
  have hmul : (p : ℤ) ^ m * (a * ∑ k ∈ Finset.range (p ^ i), t ^ k) =
      (p : ℤ) ^ m * ((p : ℤ) ^ i * a + (p : ℤ) ^ (m + i) * y) := by
    calc
      (p : ℤ) ^ m * (a * ∑ k ∈ Finset.range (p ^ i), t ^ k)
          = (t - 1) * ∑ k ∈ Finset.range (p ^ i), t ^ k := by rw [ha]; ring
      _ = (1 + (p : ℤ) ^ m * a) ^ (p ^ i) - 1 := by rw [← ht, sub_one_mul_geom_sum_int]
      _ = (p : ℤ) ^ m * ((p : ℤ) ^ i * a + (p : ℤ) ^ (m + i) * y) := hsub
  have hpm_ne : (p : ℤ) ^ m ≠ 0 := pow_ne_zero m (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hcancel := mul_left_cancel₀ hpm_ne hmul
  have hdvd_mul : ((p : ℤ) ^ (m + i)) ∣ a * ((p ^ i : ℤ) - ∑ k ∈ Finset.range (p ^ i), t ^ k) :=
    ⟨-y, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ (m + i)) a :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpa).pow_left
  exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left hdvd_mul)

/-- Helper computing `padicValInt` of an integer congruent to $p^i$ modulo $p^{m + i}$ ($m \ge 1$).
-/
private lemma ne_zero_and_padicValInt_of_modEq_pow {p : ℕ} (hp : p.Prime) {S : ℤ} {m i : ℕ}
    (hm1 : 1 ≤ m) (hmod : S ≡ (p ^ i : ℤ) [ZMOD (p ^ (m + i) : ℤ)]) :
    S ≠ 0 ∧ padicValInt p S = i := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ : ((p : ℤ) ^ (m + i)) ∣ (p ^ i : ℤ) - S := Int.modEq_iff_dvd.mp hmod
  have hS : S = (p : ℤ) ^ i * (1 - (p : ℤ) ^ m * u) := by
    have h1 : S = (p : ℤ) ^ i - (p : ℤ) ^ (m + i) * u := by linarith
    rw [h1, pow_add]
    ring
  have hnot_dvd : ¬ (p : ℤ) ∣ (1 - (p : ℤ) ^ m * u) := by
    intro hd
    have hpm : (p : ℤ) ∣ (p : ℤ) ^ m * u :=
      dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) u
    have hp1 : (p : ℤ) ∣ 1 := by
      have := dvd_add hd hpm
      rwa [sub_add_cancel] at this
    exact hp.ne_one (by simpa using Int.eq_one_of_dvd_one (Int.natCast_nonneg p) hp1)
  have hunit_ne : 1 - (p : ℤ) ^ m * u ≠ 0 := fun h0 ↦ hnot_dvd (h0 ▸ dvd_zero _)
  have hpi_ne : (p : ℤ) ^ i ≠ 0 := pow_ne_zero i (Int.natCast_ne_zero.mpr hp.ne_zero)
  refine ⟨hS ▸ mul_ne_zero hpi_ne hunit_ne, ?_⟩
  rw [hS, padicValInt.mul hpi_ne hunit_ne, padicValInt.eq_zero_of_not_dvd hnot_dvd, add_zero]
  have hcast : ((p : ℤ) ^ i) = ((p ^ i : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, padicValInt.of_nat, multiplicity_base_pow hp.one_lt i]

private lemma not_dvd_geom_sum_of_padicValInt {p : ℕ} (hp : p.Prime) {t : ℤ} {m : ℕ}
    (hm : padicValInt p (t - 1) = m) (hm1 : 1 ≤ m) (i j' : ℕ) (hj' : ¬ p ∣ j') :
    ¬ (p : ℤ) ∣ ∑ r ∈ Finset.range j', (t ^ (p ^ i)) ^ r := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have ht_zmod : (t : ZMod p) = 1 := by
    have hpm : (p : ℤ) ^ m ∣ t - 1 := hm ▸ padicValInt_dvd (t - 1)
    have hp1 : (p : ℤ) ∣ t - 1 := (dvd_pow_self (p : ℤ) (by omega)).trans hpm
    have hsub : ((t - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp1
    simpa [sub_eq_zero] using hsub
  intro hd
  have h0 : ((∑ r ∈ Finset.range j', (t ^ (p ^ i)) ^ r : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  rw [Int.cast_sum] at h0
  have hsum_zmod : (∑ _r ∈ Finset.range j', (1 : ZMod p)) = 0 := by
    simpa [ht_zmod] using h0
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ZMod.natCast_eq_zero_iff] at hsum_zmod
  exact hj' hsum_zmod

/-- For an odd prime $p$, an integer $t$ with $v_p(t - 1) = m \ge 1$, and $j > 0$, the geometric
sum $\sum_{k=0}^{j - 1} t^k$ is nonzero. -/
theorem geom_sum_ne_zero_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {t : ℤ} {m : ℕ}
    (hm : padicValInt p (t - 1) = m) (hm1 : 1 ≤ m) {j : ℕ} (hj : 0 < j) :
    ∑ k ∈ Finset.range j, t ^ k ≠ 0 := by
  set i := padicValNat p j
  set j' := j.divMaxPow p
  have hj_eq : j = j' * p ^ i := (Nat.divMaxPow_mul_pow_padicValNat p j).symm
  have hj'_not_dvd : ¬ p ∣ j' := Nat.not_dvd_divMaxPow hp.one_lt hj.ne'
  rw [hj_eq, geom_sum_mul_factor]
  have hS1 := (ne_zero_and_padicValInt_of_modEq_pow hp hm1
    (geom_sum_modEq_odd_prime_pow hp hp_odd hm hm1 i)).1
  have hS2_not_dvd := not_dvd_geom_sum_of_padicValInt hp hm hm1 i j' hj'_not_dvd
  exact mul_ne_zero hS1 (fun h0 ↦ hS2_not_dvd (h0 ▸ dvd_zero _))

/-- For an odd prime $p$, an integer $t$ with $v_p(t - 1) = m \ge 1$, and $j > 0$, the $p$-adic
valuation of $\sum_{k=0}^{j - 1} t^k$ equals $v_p(j)$. -/
theorem padicValInt_geom_sum_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {t : ℤ} {m : ℕ}
    (hm : padicValInt p (t - 1) = m) (hm1 : 1 ≤ m) {j : ℕ} (hj : 0 < j) :
    padicValInt p (∑ k ∈ Finset.range j, t ^ k) = padicValNat p j := by
  have : Fact p.Prime := ⟨hp⟩
  set i := padicValNat p j
  set j' := j.divMaxPow p
  have hj_eq : j = j' * p ^ i := (Nat.divMaxPow_mul_pow_padicValNat p j).symm
  have hj'_not_dvd : ¬ p ∣ j' := Nat.not_dvd_divMaxPow hp.one_lt hj.ne'
  rw [hj_eq, geom_sum_mul_factor]
  obtain ⟨hS1_ne, hS1_val⟩ := ne_zero_and_padicValInt_of_modEq_pow hp hm1
    (geom_sum_modEq_odd_prime_pow hp hp_odd hm hm1 i)
  have hS2_not_dvd := not_dvd_geom_sum_of_padicValInt hp hm hm1 i j' hj'_not_dvd
  have hS2_ne : ∑ r ∈ Finset.range j', (t ^ (p ^ i)) ^ r ≠ 0 :=
    fun h0 ↦ hS2_not_dvd (h0 ▸ dvd_zero _)
  rw [padicValInt.mul hS1_ne hS2_ne, hS1_val, padicValInt.eq_zero_of_not_dvd hS2_not_dvd, add_zero]

/-- Extended-multiplicity form of `padicValInt_geom_sum_odd_prime` for $j > 0$. -/
theorem emultiplicity_geom_sum_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {t : ℤ} {m : ℕ}
    (hm : padicValInt p (t - 1) = m) (hm1 : 1 ≤ m) {j : ℕ} (hj : 0 < j) :
    emultiplicity (p : ℤ) (∑ k ∈ Finset.range j, t ^ k) = emultiplicity p j := by
  have : Fact p.Prime := ⟨hp⟩
  have hne := geom_sum_ne_zero_odd_prime hp hp_odd hm hm1 hj
  have hval := padicValInt_geom_sum_odd_prime hp hp_odd hm hm1 hj
  have hf_int : FiniteMultiplicity (p : ℤ) (∑ k ∈ Finset.range j, t ^ k) :=
    padicValRat.finite_int_prime_iff.mpr hne
  rw [hf_int.emultiplicity_eq_multiplicity, ← padicValInt.of_ne_one_ne_zero, hval,
    Nat.padicValNat_def, multiplicity_eq_emultiplicity hj.ne']

end GeometricCongruences

/-! ### 2. Primitive Roots and the Principal-Unit Sylow $p$-Subgroup of
  $(\mathbb{Z}/p^e\mathbb{Z})^\times$ -/

section PrimitiveRootAndPrincipalUnits

/-- For every odd prime $p$ and exponent $e \in \mathbb{N}$, the unit group
$(\mathbb{Z}/p^e\mathbb{Z})^\times$ is cyclic and therefore admits a primitive root $d$ generating
the full group of units. -/
theorem exists_primitiveRoot_zmod_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (e : ℕ) :
    ∃ d : (ZMod (p ^ e))ˣ, Subgroup.zpowers d = ⊤ := by
  have hp2 : p ≠ 2 := hp_odd.ne_two_of_dvd_nat dvd_rfl
  have hcyc : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  obtain ⟨d, hd⟩ := hcyc.exists_generator
  exact ⟨d, eq_top_iff.mpr fun x _ ↦ hd x⟩

private lemma orderOf_primitiveRoot_prime_pow {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e)
    {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤) :
    orderOf d = p ^ (e - 1) * (p - 1) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hcard : Nat.card (ZMod (p ^ e))ˣ = p ^ (e - 1) * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    simpa using Nat.totient_prime_pow_succ hp k
  rw [← Nat.card_zpowers, hd, Subgroup.card_top, hcard]

/-- If $d$ generates $(\mathbb{Z}/p^e\mathbb{Z})^\times$ ($p$ prime, $e \ge 1$), then
$q = d^{p - 1}$ has multiplicative order $p^{e - 1}$. -/
theorem orderOf_pow_pred_primitiveRoot {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e)
    {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤) :
    orderOf (d ^ (p - 1)) = p ^ (e - 1) := by
  have hord := orderOf_primitiveRoot_prime_pow hp he hd
  rw [orderOf_pow, hord, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

/-- If $d$ generates $(\mathbb{Z}/p^e\mathbb{Z})^\times$ ($p$ prime, $e \ge 1$), then
$\langle d^{p - 1} \rangle$ coincides with the kernel of reduction
$(\mathbb{Z}/p^e\mathbb{Z})^\times \to (\mathbb{Z}/p\mathbb{Z})^\times$ (the subgroup of units
congruent to $1$ modulo $p$). -/
theorem zpowers_pow_pred_primitiveRoot_eq_ker {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e)
    {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤) :
    Subgroup.zpowers (d ^ (p - 1)) =
      (ZMod.unitsMap (dvd_pow_self p (by omega : e ≠ 0))).ker := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  set hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have hmem : d ^ (p - 1) ∈ (ZMod.unitsMap hdvd).ker := by
    rw [MonoidHom.mem_ker, map_pow]
    have hcard_p : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    rw [← hcard_p, pow_card_eq_one]
  have hle : Subgroup.zpowers (d ^ (p - 1)) ≤ (ZMod.unitsMap hdvd).ker :=
    Subgroup.zpowers_le.mpr hmem
  have hcard_ker : Nat.card (ZMod.unitsMap hdvd).ker = p ^ (e - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    simpa using ZMod.card_ker_unitsMap_prime_pow hp k hdvd
  have hcard_zp : Nat.card (Subgroup.zpowers (d ^ (p - 1))) = p ^ (e - 1) := by
    rw [Nat.card_zpowers, orderOf_pow_pred_primitiveRoot hp he hd]
  exact Subgroup.eq_of_le_of_card_ge hle (by omega)

/-- For $0 \le k < e - 1$ and a generator $d$ of $(\mathbb{Z}/p^e\mathbb{Z})^\times$, the canonical
integer representative of $(d^{p - 1})^{p^k}$ satisfies $v_p(((d^{p - 1})^{p^k}) - 1) = k + 1$. -/
theorem padicValInt_pow_pred_primitiveRoot_pow_sub_one {p : ℕ} (hp : p.Prime) {e : ℕ}
    {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤) {k : ℕ} (hk : k < e - 1) :
    padicValInt p
      (((((d ^ (p - 1)) ^ (p ^ k) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)).val : ℤ) - 1) = k + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have he2 : 2 ≤ e := by omega
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  set u : (ZMod (p ^ e))ˣ := (d ^ (p - 1)) ^ (p ^ k)
  set lift : ℤ := ((u : ZMod (p ^ e)).val : ℤ)
  have hk1 : k + 1 ≤ e := by omega
  have hk2 : k + 2 ≤ e := by omega
  have hdvd1 : p ^ (k + 1) ∣ p ^ e := pow_dvd_pow p hk1
  have hdvd2 : p ^ (k + 2) ∣ p ^ e := pow_dvd_pow p hk2
  have htop_map : ∀ {m : ℕ} (hm : p ^ m ∣ p ^ e), Subgroup.zpowers (ZMod.unitsMap hm d) = ⊤ :=
    fun hm ↦ by
      rw [← MonoidHom.map_zpowers, hd,
        Subgroup.map_top_of_surjective _ (ZMod.unitsMap_surjective hm)]
  have hu_k1 : ZMod.unitsMap hdvd1 u = 1 := by
    change ZMod.unitsMap hdvd1 ((d ^ (p - 1)) ^ (p ^ k)) = 1
    rw [map_pow, map_pow]
    have hord1 : orderOf ((ZMod.unitsMap hdvd1 d) ^ (p - 1)) = p ^ k := by
      simpa using orderOf_pow_pred_primitiveRoot hp (by omega : 1 ≤ k + 1) (htop_map hdvd1)
    rw [← hord1, pow_orderOf_eq_one]
  have hu_k2 : ZMod.unitsMap hdvd2 u ≠ 1 := by
    change ZMod.unitsMap hdvd2 ((d ^ (p - 1)) ^ (p ^ k)) ≠ 1
    rw [map_pow, map_pow]
    have hord2 := orderOf_pow_pred_primitiveRoot hp (by omega : 1 ≤ k + 2) (htop_map hdvd2)
    intro h1
    have hdvd_ord : orderOf ((ZMod.unitsMap hdvd2 d) ^ (p - 1)) ∣ p ^ k :=
      orderOf_dvd_iff_pow_eq_one.mpr h1
    rw [hord2] at hdvd_ord
    have hle_pow := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_ord
    omega
  have hcast_eq : ∀ {m : ℕ} (hm : p ^ m ∣ p ^ e),
      ((p : ℤ) ^ m ∣ lift - 1) ↔ ZMod.unitsMap hm u = 1 := fun {m} hm ↦ by
    have hval_cast : ((lift - 1 : ℤ) : ZMod (p ^ m)) =
        (((ZMod.unitsMap hm u : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1) := by
      rw [Int.cast_sub, Int.cast_one, Int.cast_natCast, ZMod.unitsMap_val]
      congr 1
      rw [← ZMod.castHom_apply (R := ZMod (p ^ m)) (h := hm) (u : ZMod (p ^ e)),
        ← ZMod.natCast_zmod_val (u : ZMod (p ^ e)), map_natCast, ZMod.natCast_zmod_val]
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hval_cast, sub_eq_zero,
      ← Units.val_one, Units.ext_iff]
  have hd1 : (p : ℤ) ^ (k + 1) ∣ lift - 1 := (hcast_eq hdvd1).mpr hu_k1
  have hnd2 : ¬ (p : ℤ) ^ (k + 2) ∣ lift - 1 := mt (hcast_eq hdvd2).mp hu_k2
  have hne0 : lift - 1 ≠ 0 := fun h0 ↦ hnd2 (h0 ▸ dvd_zero _)
  have hle1 : k + 1 ≤ padicValInt p (lift - 1) :=
    ((padicValInt_dvd_iff (k + 1) (lift - 1)).mp hd1).resolve_left hne0
  have hlt2 : ¬ (k + 2 ≤ padicValInt p (lift - 1)) := fun hle2 ↦
    hnd2 ((padicValInt_dvd_iff (k + 2) (lift - 1)).mpr (Or.inr hle2))
  omega

/-- Uniform integer lift $t_{\mathrm{int}} = u.\mathrm{val} + p^e$ of any principal unit
$u \equiv 1 \pmod p$ in $(\mathbb{Z}/p^e\mathbb{Z})^\times$, guaranteeing $t_{\mathrm{int}} - 1 > 0$
and $v_p(t_{\mathrm{int}} - 1) \ge 1$ even when $u = 1$. -/
private lemma principalUnit_shifted_lift_spec {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e)
    {u : (ZMod (p ^ e))ˣ} (hu : u ∈ (ZMod.unitsMap (dvd_pow_self p (by omega : e ≠ 0))).ker) :
    let t_int : ℤ := ((u : ZMod (p ^ e)).val : ℤ) + (p ^ e : ℤ)
    (t_int : ZMod (p ^ e)) = (u : ZMod (p ^ e)) ∧ 1 ≤ padicValInt p (t_int - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  dsimp only
  set t_int : ℤ := ((u : ZMod (p ^ e)).val : ℤ) + (p ^ e : ℤ)
  have hcast : (t_int : ZMod (p ^ e)) = (u : ZMod (p ^ e)) := by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_pow, Int.cast_natCast,
      ← Nat.cast_pow, ZMod.natCast_self, add_zero]
  refine ⟨hcast, ?_⟩
  have hpe_ge : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hpos : 0 < t_int - 1 := by
    have h0 : (0 : ℤ) ≤ ((u : ZMod (p ^ e)).val : ℤ) := Int.natCast_nonneg _
    have h2 : (2 : ℤ) ≤ (p ^ e : ℤ) := by exact_mod_cast hpe_ge
    linarith
  have hdvd_p : (p : ℤ) ∣ t_int - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    set hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
    have hu1 : ((ZMod.unitsMap hdvd u : (ZMod p)ˣ) : ZMod p) = 1 :=
      congrArg Units.val (MonoidHom.mem_ker.mp hu)
    have hval_p : (((u : ZMod (p ^ e)).val : ℤ) : ZMod p) = 1 := by
      rw [Int.cast_natCast, ← map_natCast (ZMod.castHom hdvd (ZMod p)), ZMod.natCast_zmod_val,
        ZMod.castHom_apply, ← ZMod.unitsMap_val hdvd u, hu1]
    have hpe_p : ((p ^ e : ℤ) : ZMod p) = 0 := by
      rw [← Nat.cast_pow, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
      exact hdvd
    rw [Int.cast_sub, Int.cast_one, Int.cast_add, hval_p, hpe_p, add_zero, sub_self]
  have hp1 : (p : ℤ) ^ 1 ∣ t_int - 1 := by simpa using hdvd_p
  exact ((padicValInt_dvd_iff 1 (t_int - 1)).mp hp1).resolve_left hpos.ne'

/-- For an odd prime $p$, $e \ge 1$, a principal unit $u \equiv 1 \pmod p$ in
$(\mathbb{Z}/p^e\mathbb{Z})^\times$, and $c > 0$:
(1) $\sum_{k=0}^{c - 1} u^k = 0$ in $\mathbb{Z}/p^e\mathbb{Z}$ iff $p^e \mid c$;
(2) if $\gcd(c, p) = 1$, then $\sum_{k=0}^{c - 1} u^k$ is a unit in $\mathbb{Z}/p^e\mathbb{Z}$. -/
private lemma geom_sum_principalUnit_eq_zero_iff {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) {u : (ZMod (p ^ e))ˣ}
    (hu : u ∈ (ZMod.unitsMap (dvd_pow_self p (by omega : e ≠ 0))).ker) {c : ℕ} (hc : 0 < c) :
    (∑ k ∈ Finset.range c, (u : ZMod (p ^ e)) ^ k = 0) ↔ p ^ e ∣ c := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hcast, hm1⟩ := principalUnit_shifted_lift_spec hp he hu
  set t_int : ℤ := ((u : ZMod (p ^ e)).val : ℤ) + (p ^ e : ℤ)
  set S_int : ℤ := ∑ k ∈ Finset.range c, t_int ^ k
  have hS_cast : (S_int : ZMod (p ^ e)) = ∑ k ∈ Finset.range c, (u : ZMod (p ^ e)) ^ k := by
    simp [S_int, hcast]
  have hS_ne : S_int ≠ 0 := geom_sum_ne_zero_odd_prime hp hp_odd rfl hm1 hc
  have hS_val : padicValInt p S_int = padicValNat p c :=
    padicValInt_geom_sum_odd_prime hp hp_odd rfl hm1 hc
  rw [← hS_cast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow,
    padicValInt_dvd_iff e S_int, or_iff_right hS_ne, hS_val, Nat.padicValNat_def,
    ← multiplicity_dvd_iff_le hc.ne']

private lemma isUnit_geom_sum_principalUnit {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) {u : (ZMod (p ^ e))ˣ}
    (hu : u ∈ (ZMod.unitsMap (dvd_pow_self p (by omega : e ≠ 0))).ker) {c : ℕ} (hc : 0 < c)
    (hcop : Nat.Coprime c p) :
    IsUnit (∑ k ∈ Finset.range c, (u : ZMod (p ^ e)) ^ k) := by
  obtain ⟨hcast, hm1⟩ := principalUnit_shifted_lift_spec hp he hu
  set t_int : ℤ := ((u : ZMod (p ^ e)).val : ℤ) + (p ^ e : ℤ)
  set S_int : ℤ := ∑ k ∈ Finset.range c, t_int ^ k
  have hS_cast : (S_int : ZMod (p ^ e)) = ∑ k ∈ Finset.range c, (u : ZMod (p ^ e)) ^ k := by
    simp [S_int, hcast]
  have hS_ne : S_int ≠ 0 := geom_sum_ne_zero_odd_prime hp hp_odd rfl hm1 hc
  have hS_val : padicValInt p S_int = 0 := by
    rw [padicValInt_geom_sum_odd_prime hp hp_odd rfl hm1 hc, Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop.symm)
  have hnot_dvd : ¬ (p : ℤ) ∣ S_int := by
    have h0 := (padicValInt.eq_zero_iff.mp hS_val).resolve_left hp.ne_one
    exact h0.resolve_left hS_ne
  have hcop_int : IsCoprime S_int ((p ^ e : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right
  rw [← hS_cast]
  exact (ZMod.unitOfIsCoprime S_int hcop_int).isUnit

end PrimitiveRootAndPrincipalUnits

/-! ### 3. Elements of Order $p^e$ and Cyclic Regular Subgroups of
  $\mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$ -/

section OrderAndRegularSubgroups

private lemma exists_exp_in_range_of_mem_zpowers_pow_pred {p : ℕ} (hp : p.Prime) {e : ℕ}
    (he : 1 ≤ e) {d t : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤)
    (ht : t ∈ Subgroup.zpowers (d ^ (p - 1))) :
    ∃ s : ℕ, 0 < s ∧ s ≤ p ^ (e - 1) ∧ t = (d ^ (p - 1)) ^ s := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  set q := d ^ (p - 1)
  have hord : orderOf q = p ^ (e - 1) := orderOf_pow_pred_primitiveRoot hp he hd
  have hpos : 0 < p ^ (e - 1) := pow_pos hp.pos _
  obtain ⟨m, hm_eq⟩ := mem_powers_iff_mem_zpowers.mpr ht
  dsimp only at hm_eq
  set m₀ := m % p ^ (e - 1)
  have hm₀ : q ^ m₀ = q ^ m := by
    simpa [m₀, hord] using pow_mod_orderOf q m
  by_cases h0 : m₀ = 0
  · refine ⟨p ^ (e - 1), hpos, le_rfl, ?_⟩
    rw [← hm_eq, ← hm₀, h0, pow_zero, ← hord, pow_orderOf_eq_one]
  · refine ⟨m₀, Nat.pos_of_ne_zero h0, le_of_lt (Nat.mod_lt m hpos), (hm₀.trans hm_eq).symm⟩

/-- For an odd prime $p$, $e \ge 1$, and a primitive root $d \in (\mathbb{Z}/p^e\mathbb{Z})^\times$,
an element $z \in \mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$ has multiplicative order $p^e$ if and only
if $z = (r, (d^{p - 1})^s)$ for some $r \in \mathbb{Z}/p^e\mathbb{Z}$ with $\gcd(r, p) = 1$ and
$0 < s \le p^{e - 1}$. -/
theorem orderOf_eq_odd_prime_pow_iff {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {e : ℕ} (he : 1 ≤ e)
    {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤)
    (z : Holomorph (Multiplicative (ZMod (p ^ e)))) :
    orderOf z = p ^ e ↔
      ∃ (r : ZMod (p ^ e)) (s : ℕ),
        0 < s ∧ s ≤ p ^ (e - 1) ∧ Nat.Coprime r.val p ∧ z = holMk r ((d ^ (p - 1)) ^ s) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  set hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  set q := d ^ (p - 1)
  have hord_q : orderOf q = p ^ (e - 1) := orderOf_pow_pred_primitiveRoot hp he hd
  have hker := zpowers_pow_pred_primitiveRoot_eq_ker hp he hd
  constructor
  · intro hz_ord
    obtain ⟨r, t, rfl⟩ := exists_holMk z
    have hpow_pe : (holMk r t) ^ (p ^ e) = 1 := by
      have hp1 := pow_orderOf_eq_one (holMk r t)
      rwa [hz_ord] at hp1
    rw [holMk_pow, ← holMk_one, holMk_inj] at hpow_pe
    have ht_ker : t ∈ (ZMod.unitsMap hdvd).ker := by
      rw [MonoidHom.mem_ker]
      have hmap_pow : (ZMod.unitsMap hdvd t) ^ (p ^ e) = 1 := by
        rw [← map_pow, hpow_pe.2, map_one]
      have hdvd1 : orderOf (ZMod.unitsMap hdvd t) ∣ p ^ e :=
        orderOf_dvd_iff_pow_eq_one.mpr hmap_pow
      have hdvd2 : orderOf (ZMod.unitsMap hdvd t) ∣ p - 1 := by
        have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
          have : NeZero p := ⟨hp.ne_zero⟩
          rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
        exact hcard ▸ orderOf_dvd_natCard (ZMod.unitsMap hdvd t)
      have hcop_pe : Nat.Coprime (p ^ e) (p - 1) :=
        ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)).pow_left e
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop_pe.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2))
    obtain ⟨s, hs0, hs_le, rfl⟩ :=
      exists_exp_in_range_of_mem_zpowers_pow_pred hp he hd (hker.symm ▸ ht_ker)
    refine ⟨r, s, hs0, hs_le, ?_, rfl⟩
    by_contra hncop
    have hp_dvd_r : p ∣ r.val := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd] at hncop
      exact not_not.mp hncop
    have hpow_sub : (holMk r (q ^ s)) ^ (p ^ (e - 1)) = 1 := by
      rw [holMk_pow, ← holMk_one, holMk_inj]
      refine ⟨?_, ?_⟩
      · obtain ⟨hcast, hm1⟩ := principalUnit_shifted_lift_spec hp he ht_ker
        set t_int : ℤ := (((q ^ s : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)).val : ℤ) + (p ^ e : ℤ)
        set S_int : ℤ := ∑ k ∈ Finset.range (p ^ (e - 1)), t_int ^ k
        have hS_val : padicValInt p S_int = e - 1 := by
          rw [padicValInt_geom_sum_odd_prime hp hp_odd rfl hm1 (pow_pos hp.pos _),
            Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]
        have hS_dvd : (p : ℤ) ^ (e - 1) ∣ S_int := hS_val ▸ padicValInt_dvd S_int
        have hr_dvd : (p : ℤ) ∣ (r.val : ℤ) := Int.ofNat_dvd.mpr hp_dvd_r
        have hmul_dvd : ((p ^ e : ℕ) : ℤ) ∣ (r.val : ℤ) * S_int := by
          have hpe : ((p ^ e : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) ^ (e - 1) := by
            obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
            push_cast
            ring
          rw [hpe]
          exact mul_dvd_mul hr_dvd hS_dvd
        have hcast_prod : (((r.val : ℤ) * S_int : ℤ) : ZMod (p ^ e)) =
            r * ∑ k ∈ Finset.range (p ^ (e - 1)),
              (((d ^ (p - 1)) ^ s : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ k := by
          rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
          congr 1
          simp only [S_int, Int.cast_sum, Int.cast_pow]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hcast]
        rw [← hcast_prod, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hmul_dvd
      · rw [← pow_mul, mul_comm, pow_mul, ← hord_q, pow_orderOf_eq_one, one_pow]
    have hle : orderOf (holMk r (q ^ s)) ≤ p ^ (e - 1) :=
      orderOf_le_of_pow_eq_one (pow_pos hp.pos _) hpow_sub
    rw [hz_ord] at hle
    have hlt : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  · rintro ⟨r, s, _, _, hcop, rfl⟩
    have hqs_ker : q ^ s ∈ (ZMod.unitsMap hdvd).ker :=
      hker ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers q) s
    have hr_unit : IsUnit r := by
      rw [← ZMod.natCast_zmod_val r, ZMod.isUnit_iff_coprime]
      exact hcop.pow_right e
    rw [orderOf_eq_iff (pow_pos hp.pos e)]
    refine ⟨?_, fun c hc_lt hc_pos hc_pow ↦ ?_⟩
    · rw [holMk_pow, ← holMk_one, holMk_inj]
      refine ⟨?_, ?_⟩
      · rw [(geom_sum_principalUnit_eq_zero_iff hp hp_odd he hqs_ker
            (pow_pos hp.pos e)).mpr dvd_rfl, mul_zero]
      · have hpe : p ^ e = p ^ (e - 1) * p := by
          obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
          simpa using pow_succ p k
        have hpow_split : (q ^ s) ^ (p ^ e) = ((q ^ (p ^ (e - 1))) ^ s) ^ p := by
          simp only [← pow_mul, hpe]; congr 1; ring
        rw [hpow_split, ← hord_q, pow_orderOf_eq_one, one_pow, one_pow]
    · rw [holMk_pow, ← holMk_one, holMk_inj] at hc_pow
      have hsum0 : ∑ k ∈ Finset.range c, ((q ^ s : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ k = 0 :=
        hr_unit.mul_right_eq_zero.mp hc_pow.1
      have hdvd_c : p ^ e ∣ c :=
        (geom_sum_principalUnit_eq_zero_iff hp hp_odd he hqs_ker hc_pos).mp hsum0
      exact absurd (Nat.le_of_dvd hc_pos hdvd_c) (not_le.mpr hc_lt)

/-- For an odd prime $p$ and $e \ge 1$, every element $z \in \mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$
of order $p^e$ generates a regular subgroup of $\mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$. -/
theorem isRegularSubgroup_zpowers_of_orderOf_eq_odd_prime_pow {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) {e : ℕ} (he : 1 ≤ e)
    {z : Holomorph (Multiplicative (ZMod (p ^ e)))} (hz : orderOf z = p ^ e) :
    Holomorph.IsRegularSubgroup (Subgroup.zpowers z) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  obtain ⟨d, hd⟩ := exists_primitiveRoot_zmod_odd_prime_pow hp hp_odd e
  obtain ⟨r, s, _, _, hcop, rfl⟩ := (orderOf_eq_odd_prime_pow_iff hp hp_odd he hd z).mp hz
  set hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have hker := zpowers_pow_pred_primitiveRoot_eq_ker hp he hd
  have hqs_ker : (d ^ (p - 1)) ^ s ∈ (ZMod.unitsMap hdvd).ker :=
    hker ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) s
  have hr_unit : IsUnit r := by
    rw [← ZMod.natCast_zmod_val r, ZMod.isUnit_iff_coprime]
    exact hcop.pow_right e
  apply Holomorph.isRegularSubgroup_of_natCard_eq_of_inf_autSubgroup_eq_bot
  · rw [Nat.card_zpowers, hz, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · rw [eq_bot_iff]
    intro w hw
    rw [Subgroup.mem_inf, Holomorph.mem_autSubgroup_iff] at hw
    obtain ⟨m, hm_eq⟩ := mem_powers_iff_mem_zpowers.mpr hw.1
    dsimp only at hm_eq
    set c := m % p ^ e
    have hpow_eq : (holMk r ((d ^ (p - 1)) ^ s)) ^ c = (holMk r ((d ^ (p - 1)) ^ s)) ^ m := by
      simpa [c, hz] using pow_mod_orderOf (holMk r ((d ^ (p - 1)) ^ s)) m
    have hwc : w = (holMk r ((d ^ (p - 1)) ^ s)) ^ c := hm_eq.symm.trans hpow_eq.symm
    rcases eq_or_ne c 0 with hc0 | hc0
    · simp [hwc, hc0]
    · exfalso
      have hc_lt : c < p ^ e := Nat.mod_lt m (pow_pos hp.pos e)
      have hleft0 : r * ∑ k ∈ Finset.range c,
          (((d ^ (p - 1)) ^ s : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ k = 0 := by
        have hl := hw.2
        rw [hwc, holMk_pow, holMk_left] at hl
        exact Multiplicative.ofAdd.injective hl
      have hsum0 := hr_unit.mul_right_eq_zero.mp hleft0
      have hdvd_c :=
        (geom_sum_principalUnit_eq_zero_iff hp hp_odd he hqs_ker (Nat.pos_of_ne_zero hc0)).mp hsum0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hdvd_c) (not_le.mpr hc_lt)

private lemma val_one_zmod_prime_pow {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) :
    (1 : ZMod (p ^ e)).val = 1 := by
  have : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  exact ZMod.val_one (p ^ e)

/-- For an odd prime $p$, $e \ge 1$, and a primitive root $d \in (\mathbb{Z}/p^e\mathbb{Z})^\times$,
a subgroup $H \le \mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$ is cyclic and regular if and only if
there exists a unique $s \in \mathbb{N}$ with $0 < s \le p^{e - 1}$ such that
$H = \langle (1, (d^{p - 1})^s) \rangle$. -/
theorem isCyclic_and_isRegularSubgroup_odd_prime_pow_iff {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤)
    (H : Subgroup (Holomorph (Multiplicative (ZMod (p ^ e))))) :
    IsCyclic H ∧ Holomorph.IsRegularSubgroup H ↔
      ∃! s : ℕ, 0 < s ∧ s ≤ p ^ (e - 1) ∧ H = Subgroup.zpowers (holMk 1 ((d ^ (p - 1)) ^ s)) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hcop1 : Nat.Coprime (1 : ZMod (p ^ e)).val p := by
    rw [val_one_zmod_prime_pow hp he]
    exact Nat.coprime_one_left p
  constructor
  · rintro ⟨hcyc, hreg⟩
    have hcard_H : Nat.card H = p ^ e := by
      rw [hreg.natCard_eq, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    obtain ⟨g₀, hg₀⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
    have hord_g₀ : orderOf g₀.1 = p ^ e := by
      rw [← Subgroup.orderOf_mk g₀.1 g₀.2, hg₀, hcard_H]
    obtain ⟨r₀, s₀, _, _, _, hg₀_eq⟩ :=
      (orderOf_eq_odd_prime_pow_iff hp hp_odd he hd g₀.1).mp hord_g₀
    have hH_eq_g₀ : Subgroup.zpowers g₀.1 = H := by
      refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g₀.2) ?_
      rw [Nat.card_zpowers, hord_g₀, hcard_H]
    set t : (ZMod (p ^ e))ˣ :=
      (unitsMulEquivMulAut (p ^ e)).symm (hreg.lambda (Multiplicative.ofAdd (1 : ZMod (p ^ e))))
    have hz1_mem : holMk (1 : ZMod (p ^ e)) t ∈ H := by
      have hm := hreg.mk_lambda_mem (Multiplicative.ofAdd (1 : ZMod (p ^ e)))
      rwa [holMk_def, (unitsMulEquivMulAut (p ^ e)).apply_symm_apply]
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (hH_eq_g₀.symm ▸ hz1_mem)
    dsimp only at hm
    have ht_mem : t ∈ Subgroup.zpowers (d ^ (p - 1)) := by
      have hright := congrArg SemidirectProduct.right hm
      rw [hg₀_eq, holMk_pow, holMk_right, holMk_right,
        (unitsMulEquivMulAut (p ^ e)).injective.eq_iff, ← pow_mul] at hright
      exact hright ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) (s₀ * m)
    obtain ⟨s, hs0, hs_le, hs_eq⟩ :=
      exists_exp_in_range_of_mem_zpowers_pow_pred hp he hd ht_mem
    have hz1_eq : holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s) ∈ H := by
      rw [← hs_eq]
      exact hz1_mem
    have hord_z1 : orderOf (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s)) = p ^ e :=
      (orderOf_eq_odd_prime_pow_iff hp hp_odd he hd _).mpr ⟨1, s, hs0, hs_le, hcop1, rfl⟩
    have hH_eq : H = Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s)) := by
      symm
      refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz1_eq) ?_
      rw [Nat.card_zpowers, hord_z1, hcard_H]
    refine ⟨s, ⟨hs0, hs_le, hH_eq⟩, fun s' ⟨hs'0, hs'_le, hH_s'⟩ ↦ ?_⟩
    have hmem_s' : holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s') ∈ H :=
      hH_s' ▸ Subgroup.mem_zpowers _
    have hlam_eq :
        (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s')).right =
          (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s)).right := by
      have h1 := hreg.lambda_eq_right_of_mem hmem_s'
      have h2 := hreg.lambda_eq_right_of_mem hz1_eq
      exact h1.symm.trans h2
    have hpow_eq : (d ^ (p - 1)) ^ s' = (d ^ (p - 1)) ^ s :=
      (unitsMulEquivMulAut (p ^ e)).injective hlam_eq
    have hord_q := orderOf_pow_pred_primitiveRoot hp he hd
    have hmod : s' ≡ s [MOD p ^ (e - 1)] := by
      rwa [← hord_q, ← pow_eq_pow_iff_modEq]
    rcases le_total s' s with hle | hle
    · have hdvd : p ^ (e - 1) ∣ s - s' := (Nat.modEq_iff_dvd' hle).mp hmod
      rcases eq_or_ne (s - s') 0 with h0 | hne
      · omega
      · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
        omega
    · have hdvd : p ^ (e - 1) ∣ s' - s := (Nat.modEq_iff_dvd' hle).mp hmod.symm
      rcases eq_or_ne (s' - s) 0 with h0 | hne
      · omega
      · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
        omega
  · rintro ⟨s, ⟨hs0, hs_le, rfl⟩, _⟩
    have hord : orderOf (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s)) = p ^ e :=
      (orderOf_eq_odd_prime_pow_iff hp hp_odd he hd _).mpr ⟨1, s, hs0, hs_le, hcop1, rfl⟩
    exact ⟨inferInstance, isRegularSubgroup_zpowers_of_orderOf_eq_odd_prime_pow hp hp_odd he hord⟩

/-- For an odd prime $p$ and $e \ge 1$, there are precisely $p^{e - 1}$ cyclic regular subgroups of
$\mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$. -/
theorem natCard_cyclic_regularSubgroup_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) :
    Nat.card { H : Subgroup (Holomorph (Multiplicative (ZMod (p ^ e)))) //
      IsCyclic H ∧ Holomorph.IsRegularSubgroup H } = p ^ (e - 1) := by
  obtain ⟨d, hd⟩ := exists_primitiveRoot_zmod_odd_prime_pow hp hp_odd e
  have hcop1 : Nat.Coprime (1 : ZMod (p ^ e)).val p := by
    rw [val_one_zmod_prime_pow hp he]
    exact Nat.coprime_one_left p
  let f : Fin (p ^ (e - 1)) →
      { H : Subgroup (Holomorph (Multiplicative (ZMod (p ^ e)))) //
        IsCyclic H ∧ Holomorph.IsRegularSubgroup H } := fun k ↦
    let s := k.1 + 1
    have hord : orderOf (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s)) = p ^ e :=
      (orderOf_eq_odd_prime_pow_iff hp hp_odd he hd _).mpr
        ⟨1, s, Nat.succ_pos k.1, by omega, hcop1, rfl⟩
    ⟨Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s)),
      inferInstance, isRegularSubgroup_zpowers_of_orderOf_eq_odd_prime_pow hp hp_odd he hord⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun k₁ k₂ hk ↦ ?_, fun ⟨H, hH⟩ ↦ ?_⟩
    · have heq : (f k₁).1 = (f k₂).1 := congrArg Subtype.val hk
      obtain ⟨s, hs, huniq⟩ :=
        (isCyclic_and_isRegularSubgroup_odd_prime_pow_iff hp hp_odd he hd (f k₁).1).mp (f k₁).2
      have h1 : k₁.1 + 1 = s := huniq (k₁.1 + 1) ⟨Nat.succ_pos _, by omega, rfl⟩
      have h2 : k₂.1 + 1 = s := huniq (k₂.1 + 1) ⟨Nat.succ_pos _, by omega, heq⟩
      exact Fin.ext (by omega)
    · obtain ⟨s, ⟨hs0, hs_le, hH_eq⟩, _⟩ :=
        (isCyclic_and_isRegularSubgroup_odd_prime_pow_iff hp hp_odd he hd H).mp hH
      refine ⟨⟨s - 1, by omega⟩, Subtype.ext ?_⟩
      change Subgroup.zpowers (holMk 1 ((d ^ (p - 1)) ^ (s - 1 + 1))) = H
      rw [Nat.sub_add_cancel hs0, hH_eq]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

end OrderAndRegularSubgroups

/-! ### 4. Conjugacy of Cyclic Regular Subgroups and Enumeration of Bicyclic Braces -/

section ConjugacyAndIsoClasses

private lemma exists_coprime_mul_modEq_prime_pow {p : ℕ} (hp : p.Prime) (n s s' : ℕ)
    (hgcd : Nat.gcd s (p ^ n) = Nat.gcd s' (p ^ n)) :
    ∃ c : ℕ, 0 < c ∧ Nat.Coprime c p ∧ c * s ≡ s' [MOD p ^ n] := by
  have hdvd_pn : Nat.gcd s (p ^ n) ∣ p ^ n := Nat.gcd_dvd_right s (p ^ n)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pn
  rcases eq_or_lt_of_le hk_le with rfl | hk_lt
  · refine ⟨1, zero_lt_one, Nat.coprime_one_left p, ?_⟩
    have hs : p ^ k ∣ s := hk_eq ▸ Nat.gcd_dvd_left s (p ^ k)
    have hs' : p ^ k ∣ s' := (hgcd ▸ hk_eq) ▸ Nat.gcd_dvd_left s' (p ^ k)
    rw [one_mul]
    exact (Nat.modEq_zero_iff_dvd.mpr hs).trans (Nat.modEq_zero_iff_dvd.mpr hs').symm
  · obtain ⟨a, ha_eq⟩ : p ^ k ∣ s := hk_eq ▸ Nat.gcd_dvd_left s (p ^ n)
    obtain ⟨b, hb_eq⟩ : p ^ k ∣ s' := (hgcd ▸ hk_eq) ▸ Nat.gcd_dvd_left s' (p ^ n)
    have ha_cop : Nat.Coprime a p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      rintro ⟨a₁, rfl⟩
      have hd1 : p ^ (k + 1) ∣ s := ⟨a₁, by rw [ha_eq, pow_succ]; ring⟩
      have hd2 : p ^ (k + 1) ∣ p ^ n := pow_dvd_pow p hk_lt
      have hd3 : p ^ (k + 1) ∣ p ^ k := hk_eq ▸ Nat.dvd_gcd hd1 hd2
      have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd3
      omega
    have hb_cop : Nat.Coprime b p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      rintro ⟨b₁, rfl⟩
      have hd1 : p ^ (k + 1) ∣ s' := ⟨b₁, by rw [hb_eq, pow_succ]; ring⟩
      have hd2 : p ^ (k + 1) ∣ p ^ n := pow_dvd_pow p hk_lt
      have hd3 : p ^ (k + 1) ∣ p ^ k := (hgcd ▸ hk_eq) ▸ Nat.dvd_gcd hd1 hd2
      have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd3
      omega
    set m := n - k
    have hm1 : 1 ≤ m := by omega
    have h1lt : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
    have : Fact (1 < p ^ m) := ⟨h1lt⟩
    have : NeZero (p ^ m) := ⟨by omega⟩
    let ua : (ZMod (p ^ m))ˣ := ZMod.unitOfCoprime a (ha_cop.pow_right m)
    let ub : (ZMod (p ^ m))ˣ := ZMod.unitOfCoprime b (hb_cop.pow_right m)
    let uc : (ZMod (p ^ m))ˣ := ub * ua⁻¹
    set c := (uc : ZMod (p ^ m)).val
    have hc_pos : 0 < c := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      have hval0 : (uc : ZMod (p ^ m)) = 0 := by
        rw [← ZMod.natCast_zmod_val (uc : ZMod (p ^ m))]
        change (c : ZMod (p ^ m)) = 0
        rw [h0, Nat.cast_zero]
      exact uc.ne_zero hval0
    have hc_cop_pm : Nat.Coprime c (p ^ m) := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact uc.isUnit
    have hc_cop : Nat.Coprime c p :=
      hc_cop_pm.coprime_dvd_right (dvd_pow_self p (by omega))
    have hca_eq : ((c * a : ℕ) : ZMod (p ^ m)) = (b : ZMod (p ^ m)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      change (ub * ua⁻¹ : (ZMod (p ^ m))ˣ).val * (ua : ZMod (p ^ m)) = (ub : ZMod (p ^ m))
      rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    have hmod_m : c * a ≡ b [MOD p ^ m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hca_eq
    refine ⟨c, hc_pos, hc_cop, ?_⟩
    have hmul_mod := hmod_m.mul_left' (p ^ k)
    have hpow_eq : p ^ k * p ^ m = p ^ n := by rw [← pow_add]; congr 1; omega
    have hcs : p ^ k * (c * a) = c * s := by rw [ha_eq]; ring
    rw [hpow_eq, hcs, ← hb_eq] at hmul_mod
    exact hmul_mod

private lemma gcd_prime_pow_eq_pow_padicValNat {p : ℕ} (hp : p.Prime) {n s : ℕ}
    (hs0 : 0 < s) (hs : s ≤ p ^ n) :
    Nat.gcd s (p ^ n) = p ^ padicValNat p s := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p s
  have hpv_dvd : p ^ v ∣ s := by
    simp [v, Nat.padicValNat_def, pow_multiplicity_dvd]
  have hv_le : v ≤ n :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp (le_trans (Nat.le_of_dvd hs0 hpv_dvd) hs)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right s (p ^ n))
  have h1 : p ^ v ∣ p ^ k := hk_eq ▸ Nat.dvd_gcd hpv_dvd (pow_dvd_pow p hv_le)
  have h2 : p ^ k ∣ s := hk_eq ▸ Nat.gcd_dvd_left s (p ^ n)
  have hv_le_k : v ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1
  have hk_le_v : k ≤ v := by
    simpa [v, Nat.padicValNat_def] using (multiplicity_dvd_iff_le hs0.ne').mp h2
  rw [hk_eq, le_antisymm hk_le_v hv_le_k]

/-- Unrestricted $\gcd$ form of $(\mathbb{Z}/p^e\mathbb{Z})^\times$-conjugacy: for an odd prime $p$,
$e \ge 1$, a primitive root $d \in (\mathbb{Z}/p^e\mathbb{Z})^\times$, and arbitrary
$s, s' \in \mathbb{N}$, the cyclic regular subgroups $\langle (1, (d^{p - 1})^s) \rangle$ and
$\langle (1, (d^{p - 1})^{s'}) \rangle$ are conjugate by $(0, h)$ for some
$h \in (\mathbb{Z}/p^e\mathbb{Z})^\times$ if and only if
$\gcd(s, p^{e - 1}) = \gcd(s', p^{e - 1})$. -/
theorem exists_units_conj_zpowers_odd_prime_pow_iff_gcd {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤) (s s' : ℕ) :
    (∃ h : (ZMod (p ^ e))ˣ,
      (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s))).map
        (MulAut.conj (holMk 0 h)).toMonoidHom =
      Subgroup.zpowers (holMk 1 ((d ^ (p - 1)) ^ s'))) ↔
      Nat.gcd s (p ^ (e - 1)) = Nat.gcd s' (p ^ (e - 1)) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  set q := d ^ (p - 1)
  have hord_q : orderOf q = p ^ (e - 1) := orderOf_pow_pred_primitiveRoot hp he hd
  constructor
  · rintro ⟨h, hh⟩
    let π : Holomorph (Multiplicative (ZMod (p ^ e))) →* (ZMod (p ^ e))ˣ :=
      (unitsMulEquivMulAut (p ^ e)).symm.toMonoidHom.comp SemidirectProduct.rightHom
    have hmap := congrArg (Subgroup.map π) hh
    rw [Subgroup.map_map, MonoidHom.map_zpowers, MonoidHom.map_zpowers] at hmap
    have hπ1 : π ((MulAut.conj (holMk 0 h)).toMonoidHom (holMk 1 (q ^ s))) = q ^ s := by
      change (unitsMulEquivMulAut (p ^ e)).symm
        (MulAut.conj (holMk 0 h) (holMk 1 (q ^ s))).right = q ^ s
      rw [conj_holMk_zero, holMk_right, (unitsMulEquivMulAut (p ^ e)).symm_apply_apply]
    have hπ2 : π (holMk 1 (q ^ s')) = q ^ s' := by
      change (unitsMulEquivMulAut (p ^ e)).symm (holMk 1 (q ^ s')).right = q ^ s'
      rw [holMk_right, (unitsMulEquivMulAut (p ^ e)).symm_apply_apply]
    rw [MonoidHom.comp_apply, hπ1, hπ2] at hmap
    have hcard_eq : orderOf (q ^ s) = orderOf (q ^ s') := by
      rw [← Nat.card_zpowers, ← Nat.card_zpowers, hmap]
    rw [orderOf_pow (n := s), orderOf_pow (n := s'), hord_q] at hcard_eq
    set g₁ := Nat.gcd (p ^ (e - 1)) s
    set g₂ := Nat.gcd (p ^ (e - 1)) s'
    have hd1 : g₁ ∣ p ^ (e - 1) := Nat.gcd_dvd_left _ _
    have hd2 : g₂ ∣ p ^ (e - 1) := Nat.gcd_dvd_left _ _
    have hmul1 : p ^ (e - 1) / g₁ * g₁ = p ^ (e - 1) := Nat.div_mul_cancel hd1
    have hmul2 : p ^ (e - 1) / g₂ * g₂ = p ^ (e - 1) := Nat.div_mul_cancel hd2
    have hq_pos : 0 < p ^ (e - 1) / g₁ := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      rw [h0, zero_mul] at hmul1
      exact (pow_ne_zero (e - 1) hp.ne_zero) hmul1.symm
    have hg_eq : g₁ = g₂ :=
      Nat.eq_of_mul_eq_mul_left hq_pos (hmul1.trans (hmul2.symm.trans (by rw [hcard_eq])))
    rwa [Nat.gcd_comm s, Nat.gcd_comm s']
  · intro hgcd
    obtain ⟨c, hc_pos, hc_cop, hc_mod⟩ :=
      exists_coprime_mul_modEq_prime_pow hp (e - 1) s s' hgcd
    set hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
    have hker := zpowers_pow_pred_primitiveRoot_eq_ker hp he hd
    have hqs_ker : q ^ s ∈ (ZMod.unitsMap hdvd).ker :=
      hker ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) s
    have hsum_unit :
        IsUnit (∑ k ∈ Finset.range c, ((q ^ s : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ k) :=
      isUnit_geom_sum_principalUnit hp hp_odd he hqs_ker hc_pos hc_cop
    set u_h : (ZMod (p ^ e))ˣ := hsum_unit.unit
    have hpow_q : (q ^ s) ^ c = q ^ s' := by
      rw [← pow_mul, mul_comm s c]
      exact (pow_eq_pow_iff_modEq.mpr (hord_q ▸ hc_mod))
    have hpow_hol :
        (holMk (1 : ZMod (p ^ e)) (q ^ s)) ^ c = holMk (u_h : ZMod (p ^ e)) (q ^ s') := by
      rw [holMk_pow, one_mul, hpow_q, hsum_unit.unit_spec]
    refine ⟨u_h⁻¹, ?_⟩
    have hconj_mem : holMk (1 : ZMod (p ^ e)) (q ^ s') ∈
        (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) (q ^ s))).map
          (MulAut.conj (holMk 0 u_h⁻¹)).toMonoidHom := by
      refine ⟨(holMk 1 (q ^ s)) ^ c, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) c, ?_⟩
      rw [hpow_hol, MulEquiv.coe_toMonoidHom, conj_holMk_zero, Units.inv_mul]
    have hcop1 : Nat.Coprime (1 : ZMod (p ^ e)).val p := by
      rw [val_one_zmod_prime_pow hp he]
      exact Nat.coprime_one_left p
    have hord_z : ∀ m : ℕ, orderOf (holMk (1 : ZMod (p ^ e)) (q ^ m)) = p ^ e := fun m ↦ by
      obtain ⟨m₁, hm₁0, hm₁_le, hm₁_eq⟩ :=
        exists_exp_in_range_of_mem_zpowers_pow_pred hp he hd
          (Subgroup.pow_mem _ (Subgroup.mem_zpowers q) m)
      rw [hm₁_eq]
      exact (orderOf_eq_odd_prime_pow_iff hp hp_odd he hd _).mpr ⟨1, m₁, hm₁0, hm₁_le, hcop1, rfl⟩
    symm
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hconj_mem) ?_
    have hcard_map :
        Nat.card ((Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) (q ^ s))).map
          (MulAut.conj (holMk 0 u_h⁻¹)).toMonoidHom) =
        Nat.card (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) (q ^ s))) :=
      Nat.card_congr
        ((MulAut.conj (holMk 0 u_h⁻¹)).subgroupMap
          (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) (q ^ s)))).symm.toEquiv
    rw [hcard_map, Nat.card_zpowers, Nat.card_zpowers, hord_z s, hord_z s']

/-- For an odd prime $p$, $e \ge 1$, a primitive root $d \in (\mathbb{Z}/p^e\mathbb{Z})^\times$,
and $0 < s, s' \le p^{e - 1}$, the cyclic regular subgroups $\langle (1, (d^{p - 1})^s) \rangle$
and $\langle (1, (d^{p - 1})^{s'}) \rangle$ are conjugate by an element of
$(\mathbb{Z}/p^e\mathbb{Z})^\times$ if and only if $v_p(s) = v_p(s')$. -/
theorem exists_units_conj_zpowers_odd_prime_pow_iff {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤) {s s' : ℕ}
    (hs0 : 0 < s) (hs : s ≤ p ^ (e - 1)) (hs'0 : 0 < s') (hs' : s' ≤ p ^ (e - 1)) :
    (∃ h : (ZMod (p ^ e))ˣ,
      (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s))).map
        (MulAut.conj (holMk 0 h)).toMonoidHom =
      Subgroup.zpowers (holMk 1 ((d ^ (p - 1)) ^ s'))) ↔
      padicValNat p s = padicValNat p s' := by
  rw [exists_units_conj_zpowers_odd_prime_pow_iff_gcd hp hp_odd he hd s s',
    gcd_prime_pow_eq_pow_padicValNat hp hs0 hs, gcd_prime_pow_eq_pow_padicValNat hp hs'0 hs',
    (Nat.pow_right_injective hp.one_lt).eq_iff]

/-- For an odd prime $p$, $e \ge 1$ (`k < e`), and primitive root $d$, the subgroup
$\langle (1, (d^{p - 1})^{p^k}) \rangle$ is a regular subgroup of
$\mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$. -/
theorem isRegularSubgroup_zpowers_pow_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e : ℕ} {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤) {k : ℕ} (hk : k < e) :
    Holomorph.IsRegularSubgroup
      (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ (p ^ k)))) := by
  have he : 1 ≤ e := by omega
  have hcop1 : Nat.Coprime (1 : ZMod (p ^ e)).val p := by
    rw [val_one_zmod_prime_pow hp he]
    exact Nat.coprime_one_left p
  have hord : orderOf (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ (p ^ k))) = p ^ e :=
    (orderOf_eq_odd_prime_pow_iff hp hp_odd he hd _).mpr
      ⟨1, p ^ k, pow_pos hp.pos k, Nat.pow_le_pow_right hp.pos (by omega), hcop1, rfl⟩
  exact isRegularSubgroup_zpowers_of_orderOf_eq_odd_prime_pow hp hp_odd he hord

/-- Helper bijection from `Fin e` to cyclic regular conjugacy classes in
`Holomorph (ZMod (p ^ e))`. -/
noncomputable def finToCyclicRegularConjClass {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤) :
    Fin e ≃
      { c : Holomorph.RegularSubgroupConjClass (ZMod (p ^ e)) // isCyclicRegularConjClass c } :=
  let toConj : Fin e →
      { c : Holomorph.RegularSubgroupConjClass (ZMod (p ^ e)) // isCyclicRegularConjClass c } :=
    fun k ↦
      ⟨Quotient.mk (Holomorph.regularSubgroupConjSetoid (ZMod (p ^ e)))
        ⟨Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ (p ^ k.1))),
          isRegularSubgroup_zpowers_pow_odd_prime_pow hp hp_odd hd k.2⟩,
        (isCyclicRegularConjClass_mk _).mpr inferInstance⟩
  have hbij : Function.Bijective toConj := by
    refine ⟨fun k₁ k₂ hk ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hrel := Quotient.exact (congrArg Subtype.val hk)
      have hreg₁ := isRegularSubgroup_zpowers_pow_odd_prime_pow hp hp_odd hd k₁.2
      have hconj_aut := hreg₁.exists_holomorph_conj_iff_exists_aut_conj.mp hrel
      have hconj_u := (exists_mulAut_conj_iff_exists_holMk_zero_conj _ _).mp hconj_aut
      have hval := (exists_units_conj_zpowers_odd_prime_pow_iff hp hp_odd he hd
        (pow_pos hp.pos k₁.1) (Nat.pow_le_pow_right hp.pos (by omega))
        (pow_pos hp.pos k₂.1) (Nat.pow_le_pow_right hp.pos (by omega))).mp hconj_u
      rw [Nat.padicValNat_def, Nat.padicValNat_def, multiplicity_base_pow hp.one_lt,
        multiplicity_base_pow hp.one_lt] at hval
      exact Fin.ext hval
    · induction q using Quotient.inductionOn with | h H =>
      have hcyc : IsCyclic H.1 := hq
      obtain ⟨s, ⟨hs0, hs_le, hH_eq⟩, _⟩ :=
        (isCyclic_and_isRegularSubgroup_odd_prime_pow_iff hp hp_odd he hd H.1).mp ⟨hcyc, H.2⟩
      set v := padicValNat p s
      have hpv_dvd : p ^ v ∣ s := by
        simp [v, Nat.padicValNat_def, pow_multiplicity_dvd]
      have hv_le : v ≤ e - 1 :=
        (Nat.pow_le_pow_iff_right hp.one_lt).mp (le_trans (Nat.le_of_dvd hs0 hpv_dvd) hs_le)
      refine ⟨⟨v, by omega⟩, Subtype.ext (Quotient.sound ?_)⟩
      have hval_eq : padicValNat p (p ^ v) = padicValNat p s := by
        rw [Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]
      obtain ⟨u, hu⟩ := (exists_units_conj_zpowers_odd_prime_pow_iff hp hp_odd he hd
        (pow_pos hp.pos v) (Nat.pow_le_pow_right hp.pos hv_le) hs0 hs_le).mpr hval_eq
      exact ⟨holMk 0 u, hu.trans hH_eq.symm⟩
  Equiv.ofBijective toConj hbij

/-- Canonical bijection `Fin e ≃ BicyclicBraceIsoClass (p ^ e)` for an odd prime $p$ and $e \ge 1$,
sending $k \in \{0, \dots, e - 1\}$ to the isomorphism class corresponding to the cyclic regular
subgroup $\langle (1, (d^{p - 1})^{p^k}) \rangle \le \mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$. -/
noncomputable def finEquivBicyclicBraceIsoClassOddPrimePow {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) {e : ℕ} (he : 1 ≤ e) {d : (ZMod (p ^ e))ˣ}
    (hd : Subgroup.zpowers d = ⊤) : Fin e ≃ BicyclicBraceIsoClass (p ^ e) :=
  (finToCyclicRegularConjClass hp hp_odd he hd).trans
    (bicyclicIsoClassEquivCyclicRegularConjClass (p ^ e)).symm

/-- Conjugacy-class evaluation of `finEquivBicyclicBraceIsoClassOddPrimePow`. -/
@[simp, grind =]
theorem bicyclicIsoClassEquivCyclicRegularConjClass_finEquivOddPrimePow {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) {e : ℕ} (he : 1 ≤ e) {d : (ZMod (p ^ e))ˣ}
    (hd : Subgroup.zpowers d = ⊤) (k : Fin e) :
    (bicyclicIsoClassEquivCyclicRegularConjClass (p ^ e)
      (finEquivBicyclicBraceIsoClassOddPrimePow hp hp_odd he hd k)).1 =
      Quotient.mk (Holomorph.regularSubgroupConjSetoid (ZMod (p ^ e)))
        ⟨Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ (p ^ k.1))),
          isRegularSubgroup_zpowers_pow_odd_prime_pow hp hp_odd hd k.2⟩ := by
  dsimp only [finEquivBicyclicBraceIsoClassOddPrimePow, Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]; rfl

/-- For an odd prime $p$ and $e \ge 1$, there are precisely $e$ isomorphism classes of bicyclic
braces of order $p^e$. -/
theorem natCard_bicyclicBraceIsoClass_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) :
    Nat.card (BicyclicBraceIsoClass (p ^ e)) = e := by
  obtain ⟨d, hd⟩ := exists_primitiveRoot_zmod_odd_prime_pow hp hp_odd e
  rw [← Nat.card_congr (finEquivBicyclicBraceIsoClassOddPrimePow hp hp_odd he hd), Nat.card_fin]

end ConjugacyAndIsoClasses

/-! ### 5. Explicit Circle Operations and Valuation-Parameterized Section 5 Bridge -/

section CircleRealization

/-- Explicit left brace isomorphism between the regular subgroup brace of
$\langle (1, (d^{p - 1})^{p^k}) \rangle \le \mathrm{Hol}(\mathbb{Z}/p^e\mathbb{Z})$ ($k < e$) and
the circle brace $(\mathbb{Z}/p^e\mathbb{Z}, +, \circ_w)$ with $w = (d^{p - 1})^{p^k} - 1$ and
$i \circ_w j = i + j + w i j$. -/
noncomputable def regularSubgroupBraceOddPrimePowEquivCircle {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) {e : ℕ} {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤)
    {k : ℕ} (hk : k < e)
    (hreg : Holomorph.IsRegularSubgroup
      (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ (p ^ k)))) :=
      isRegularSubgroup_zpowers_pow_odd_prime_pow hp hp_odd hd hk)
    (hw : ∀ x : ZMod (p ^ e),
      IsUnit (1 + ((((d ^ (p - 1)) ^ (p ^ k) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) - 1) * x) :=
      let _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
      isUnit_one_add_sub_one_mul_of_isRegularSubgroup_zpowers hreg) :
    LeftBraceEquiv
      (SkewLeftBrace.RegularSubgroupBrace
        (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ (p ^ k)))) hreg)
      (ZModCircleBrace (p ^ e)
        ((((d ^ (p - 1)) ^ (p ^ k) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) - 1) hw) :=
  let _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  regularSubgroupBraceZPowersEquivZModCircleBrace hreg hw

@[grind =]
theorem regularSubgroupBraceOddPrimePowEquivCircle_val {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e : ℕ} {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤) {k : ℕ} (hk : k < e)
    (hreg : Holomorph.IsRegularSubgroup
      (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ (p ^ k)))))
    (hw : ∀ x : ZMod (p ^ e),
      IsUnit (1 + ((((d ^ (p - 1)) ^ (p ^ k) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) - 1) * x))
    (x : SkewLeftBrace.RegularSubgroupBrace
      (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ (p ^ k)))) hreg) :
    (regularSubgroupBraceOddPrimePowEquivCircle hp hp_odd hd hk hreg hw x).val = x.toAdd := rfl

/-- The circle brace on $\mathbb{Z}/p^e\mathbb{Z}$ with parameter $w = (d^{p - 1})^{p^k} - 1$
($k < e$) is bicyclic. -/
theorem isBicyclicBrace_zmodCircleBrace_sub_one_odd_prime_pow {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) {e : ℕ} {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤)
    {k : ℕ} (hk : k < e)
    (hw : ∀ x : ZMod (p ^ e),
      IsUnit (1 + ((((d ^ (p - 1)) ^ (p ^ k) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) - 1) * x)) :
    IsBicyclicBrace
      (ZModCircleBrace (p ^ e)
        ((((d ^ (p - 1)) ^ (p ^ k) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) - 1) hw) := by
  have hreg := isRegularSubgroup_zpowers_pow_odd_prime_pow hp hp_odd hd hk
  have hbic_reg :
      IsBicyclicBrace
        (SkewLeftBrace.RegularSubgroupBrace
          (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ (p ^ k)))) hreg) :=
    (isBicyclicBrace_regularSubgroupBrace_iff hreg).mpr ⟨ZMod.instIsAddCyclic _, inferInstance⟩
  exact (isBicyclicBrace_iff_of_leftBraceEquiv
    (regularSubgroupBraceOddPrimePowEquivCircle hp hp_odd hd hk hreg hw)).mp hbic_reg

/-- Congruence isomorphism between circle braces on `ZMod n` when the circle parameters are equal in
`ZMod n`. -/
private def zmodCircleBraceCongr {n : ℕ} {w₁ w₂ : ZMod n} (heq : w₁ = w₂)
    (hw₁ : ∀ x : ZMod n, IsUnit (1 + w₁ * x))
    (hw₂ : ∀ x : ZMod n, IsUnit (1 + w₂ * x)) :
    LeftBraceEquiv (ZModCircleBrace n w₁ hw₁) (ZModCircleBrace n w₂ hw₂) where
  toFun x := ZModCircleBrace.mk x.val
  invFun y := ZModCircleBrace.mk y.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := ZModCircleBrace.ext (by simp [heq])

/-- Whenever $p$ is prime and $1 \le v_p(w)$, $1 + w x$ is a unit in $\mathbb{Z}/p^e\mathbb{Z}$ for
every $x \in \mathbb{Z}/p^e\mathbb{Z}$. -/
theorem isUnit_one_add_mul_odd_prime_pow {p : ℕ} (hp : p.Prime) {e w : ℕ}
    (hv_lb : 1 ≤ padicValNat p w) :
    ∀ x : ZMod (p ^ e), IsUnit (1 + (w : ZMod (p ^ e)) * x) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hpw : p ∣ w := by
    rw [Nat.padicValNat_def] at hv_lb
    exact dvd_of_one_le_multiplicity hv_lb
  refine for_all_isUnit_one_add_mul_of_prime_dvd fun q hq hq_pe ↦ ?_
  have hqp : q = p := ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hq_pe)).resolve_left hq.ne_one
  exact hqp ▸ hpw

/-- Valuation-matching exponent bridge: for an odd prime $p$, $e \ge 1$, primitive root $d$, and
$w > 0$ with $1 \le v_p(w) \le e$, there exists $0 < s \le p^{e - 1}$ such that
$v_p(s) = v_p(w) - 1$ and $(d^{p - 1})^s = 1 + w$ in $\mathbb{Z}/p^e\mathbb{Z}$. -/
theorem exists_pow_eq_one_add_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {e : ℕ}
    (he : 1 ≤ e) {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤) {w : ℕ}
    (hw_pos : 0 < w) (hv_lb : 1 ≤ padicValNat p w) (hv_ub : padicValNat p w ≤ e) :
    ∃ s : ℕ, 0 < s ∧ s ≤ p ^ (e - 1) ∧ padicValNat p s = padicValNat p w - 1 ∧
      (((d ^ (p - 1)) ^ s : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) = 1 + (w : ZMod (p ^ e)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hu_one := isUnit_one_add_mul_odd_prime_pow hp (e := e) hv_lb 1
  set u_w : (ZMod (p ^ e))ˣ := hu_one.unit
  have hu_w_val : (u_w : ZMod (p ^ e)) = 1 + (w : ZMod (p ^ e)) :=
    hu_one.unit_spec.trans (by rw [mul_one])
  set hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have hpw : p ∣ w := by
    rw [Nat.padicValNat_def] at hv_lb
    exact dvd_of_one_le_multiplicity hv_lb
  have hu_ker : u_w ∈ (ZMod.unitsMap hdvd).ker := by
    rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, Units.val_one,
      ← ZMod.castHom_apply (R := ZMod p) (h := hdvd) (u_w : ZMod (p ^ e)), hu_w_val, map_add,
      map_one, map_natCast, (ZMod.natCast_eq_zero_iff w p).mpr hpw, add_zero]
  have hker := zpowers_pow_pred_primitiveRoot_eq_ker hp he hd
  obtain ⟨s, hs0, hs_le, hs_eq⟩ :=
    exists_exp_in_range_of_mem_zpowers_pow_pred hp he hd (hker.symm ▸ hu_ker)
  have hval_eq : (((d ^ (p - 1)) ^ s : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) =
      1 + (w : ZMod (p ^ e)) := by
    rw [← hs_eq, hu_w_val]
  refine ⟨s, hs0, hs_le, ?_, hval_eq⟩
  set k := padicValNat p s
  have hpv_dvd : p ^ k ∣ s := by
    simp [k, Nat.padicValNat_def, pow_multiplicity_dvd]
  have hk_le : k ≤ e - 1 :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp (le_trans (Nat.le_of_dvd hs0 hpv_dvd) hs_le)
  rcases eq_or_lt_of_le hk_le with hke | hk_lt
  · have hs_pe : s = p ^ (e - 1) :=
      le_antisymm hs_le (hke ▸ Nat.le_of_dvd hs0 hpv_dvd)
    have hq_pow1 : (d ^ (p - 1)) ^ s = 1 := by
      rw [hs_pe, ← orderOf_pow_pred_primitiveRoot hp he hd, pow_orderOf_eq_one]
    have hw_zero : (w : ZMod (p ^ e)) = 0 := by
      have h1 : (1 : ZMod (p ^ e)) = 1 + (w : ZMod (p ^ e)) := by
        simpa [hq_pow1] using hval_eq
      exact add_left_cancel (h1.symm.trans (add_zero 1).symm)
    have hpe_dvd_w : p ^ e ∣ w := (ZMod.natCast_eq_zero_iff w (p ^ e)).mp hw_zero
    have he_le_vw : e ≤ padicValNat p w := by
      rwa [Nat.padicValNat_def, ← multiplicity_dvd_iff_le hw_pos.ne']
    have hvw_eq : padicValNat p w = e := le_antisymm hv_ub he_le_vw
    omega
  · set s' := s.divMaxPow p
    have hs_decomp : s = p ^ k * s' := by
      rw [mul_comm]; exact (Nat.divMaxPow_mul_pow_padicValNat p s).symm
    have hs'_pos : 0 < s' := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      rw [h0, mul_zero] at hs_decomp
      omega
    have hs'_not_dvd : ¬ p ∣ s' := Nat.not_dvd_divMaxPow hp.one_lt hs0.ne'
    set u_k : (ZMod (p ^ e))ˣ := (d ^ (p - 1)) ^ (p ^ k)
    set t_int : ℤ := ((u_k : ZMod (p ^ e)).val : ℤ)
    have hlift_val : padicValInt p (t_int - 1) = k + 1 :=
      padicValInt_pow_pred_primitiveRoot_pow_sub_one hp hd hk_lt
    have ht1_ne : t_int - 1 ≠ 0 := by
      intro h0; rw [h0, padicValInt.zero] at hlift_val; omega
    have hgeom_ne : ∑ r ∈ Finset.range s', t_int ^ r ≠ 0 :=
      geom_sum_ne_zero_odd_prime hp hp_odd hlift_val (by omega) hs'_pos
    have hgeom_val : padicValInt p (∑ r ∈ Finset.range s', t_int ^ r) = 0 := by
      rw [padicValInt_geom_sum_odd_prime hp hp_odd hlift_val (by omega) hs'_pos,
        Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hs'_not_dvd
    have hts'_ne : t_int ^ s' - 1 ≠ 0 := by
      rw [← sub_one_mul_geom_sum_int]
      exact mul_ne_zero ht1_ne hgeom_ne
    have hts'_val : padicValInt p (t_int ^ s' - 1) = k + 1 := by
      rw [← sub_one_mul_geom_sum_int, padicValInt.mul ht1_ne hgeom_ne, hlift_val, hgeom_val,
        add_zero]
    have hcast_diff : (((w : ℤ) - (t_int ^ s' - 1) : ℤ) : ZMod (p ^ e)) = 0 := by
      have hpow_uk : (u_k ^ s' : (ZMod (p ^ e))ˣ) = (d ^ (p - 1)) ^ s := by
        dsimp only [u_k]
        rw [← pow_mul, hs_decomp]
      have ht_cast : (t_int : ZMod (p ^ e)) = (u_k : ZMod (p ^ e)) := by
        simp [t_int]
      rw [Int.cast_sub, Int.cast_sub, Int.cast_pow, Int.cast_one, Int.cast_natCast, ht_cast,
        ← Units.val_pow_eq_pow_val, hpow_uk, hval_eq]
      ring
    have hpe_dvd_diff : (p : ℤ) ^ e ∣ (w : ℤ) - (t_int ^ s' - 1) := by
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hcast_diff
    have hk2_le : k + 2 ≤ e := by omega
    have hd1_ts' : (p : ℤ) ^ (k + 1) ∣ t_int ^ s' - 1 := hts'_val ▸ padicValInt_dvd _
    have hd1_w_int : (p : ℤ) ^ (k + 1) ∣ (w : ℤ) := by
      have hd_pe : (p : ℤ) ^ (k + 1) ∣ (w : ℤ) - (t_int ^ s' - 1) :=
        (pow_dvd_pow (p : ℤ) (by omega : k + 1 ≤ e)).trans hpe_dvd_diff
      have := dvd_add hd_pe hd1_ts'
      rwa [sub_add_cancel] at this
    have hnd2_ts' : ¬ (p : ℤ) ^ (k + 2) ∣ t_int ^ s' - 1 := by
      rw [padicValInt_dvd_iff (k + 2), or_iff_right hts'_ne, hts'_val]
      omega
    have hnd2_w_int : ¬ (p : ℤ) ^ (k + 2) ∣ (w : ℤ) := fun hdw ↦ by
      have hd_pe : (p : ℤ) ^ (k + 2) ∣ (w : ℤ) - (t_int ^ s' - 1) :=
        (pow_dvd_pow (p : ℤ) hk2_le).trans hpe_dvd_diff
      have := dvd_sub hdw hd_pe
      rw [sub_sub_cancel] at this
      exact hnd2_ts' this
    have hd1_w : p ^ (k + 1) ∣ w := Int.ofNat_dvd.mp (by simpa using hd1_w_int)
    have hnd2_w : ¬ p ^ (k + 2) ∣ w := fun hd ↦ hnd2_w_int (by exact_mod_cast hd)
    have hle1 : k + 1 ≤ padicValNat p w := by
      rwa [Nat.padicValNat_def, ← multiplicity_dvd_iff_le hw_pos.ne']
    have hlt2 : ¬ (k + 2 ≤ padicValNat p w) := fun hle2 ↦ hnd2_w <| by
      rwa [multiplicity_dvd_iff_le hw_pos.ne', ← Nat.padicValNat_def]
    omega

/-- For every odd prime $p$, exponent $e \in \mathbb{N}$, and natural number $w$ with
$1 \le v_p(w)$, the circle brace $(\mathbb{Z}/p^e\mathbb{Z}, +, \circ_w)$ is bicyclic. -/
theorem isBicyclicBrace_zmodCircleBrace_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e w : ℕ} (hv_lb : 1 ≤ padicValNat p w)
    (hw : ∀ x : ZMod (p ^ e), IsUnit (1 + (w : ZMod (p ^ e)) * x) :=
      isUnit_one_add_mul_odd_prime_pow hp hv_lb) :
    IsBicyclicBrace (ZModCircleBrace (p ^ e) (w : ZMod (p ^ e)) hw) := by
  rcases eq_or_ne e 0 with rfl | he0
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    have : Subsingleton (ZModCircleBrace (p ^ 0) (w : ZMod (p ^ 0)) hw) :=
      ZModCircleBrace.equiv.subsingleton
    exact ⟨inferInstance, isCyclic_of_subsingleton⟩
  · have he : 1 ≤ e := Nat.pos_of_ne_zero he0
    have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    obtain ⟨d, hd⟩ := exists_primitiveRoot_zmod_odd_prime_pow hp hp_odd e
    set u_w : (ZMod (p ^ e))ˣ := (hw 1).unit
    have hu_w_val : (u_w : ZMod (p ^ e)) = 1 + (w : ZMod (p ^ e)) :=
      (hw 1).unit_spec.trans (by rw [mul_one])
    set hdvd : p ∣ p ^ e := dvd_pow_self p he0
    have hpw : p ∣ w := by
      rw [Nat.padicValNat_def] at hv_lb
      exact dvd_of_one_le_multiplicity hv_lb
    have hu_ker : u_w ∈ (ZMod.unitsMap hdvd).ker := by
      rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, Units.val_one,
        ← ZMod.castHom_apply (R := ZMod p) (h := hdvd) (u_w : ZMod (p ^ e)), hu_w_val, map_add,
        map_one, map_natCast, (ZMod.natCast_eq_zero_iff w p).mpr hpw, add_zero]
    have hker := zpowers_pow_pred_primitiveRoot_eq_ker hp he hd
    obtain ⟨s, hs0, hs_le, hs_eq⟩ :=
      exists_exp_in_range_of_mem_zpowers_pow_pred hp he hd (hker.symm ▸ hu_ker)
    have hcop1 : Nat.Coprime (1 : ZMod (p ^ e)).val p := by
      rw [val_one_zmod_prime_pow hp he]; exact Nat.coprime_one_left p
    have hord : orderOf (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s)) = p ^ e :=
      (orderOf_eq_odd_prime_pow_iff hp hp_odd he hd _).mpr ⟨1, s, hs0, hs_le, hcop1, rfl⟩
    have hreg := isRegularSubgroup_zpowers_of_orderOf_eq_odd_prime_pow hp hp_odd he hord
    have hbic_reg :
        IsBicyclicBrace
          (SkewLeftBrace.RegularSubgroupBrace
            (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s))) hreg) :=
      (isBicyclicBrace_regularSubgroupBrace_iff hreg).mpr ⟨ZMod.instIsAddCyclic _, inferInstance⟩
    have hw_sub : (((d ^ (p - 1)) ^ s : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) - 1 =
        (w : ZMod (p ^ e)) := by
      rw [← hs_eq, hu_w_val]; ring
    let e_br := (regularSubgroupBraceZPowersEquivZModCircleBrace hreg).trans
      (zmodCircleBraceCongr hw_sub _ hw)
    exact (isBicyclicBrace_iff_of_leftBraceEquiv e_br).mp hbic_reg

/-- Valuation isomorphism criterion for circle braces of odd prime power order: for an odd prime
$p$ and positive natural numbers $w_1, w_2$ with $1 \le v_p(w_1), v_p(w_2) \le e$, the circle
braces $(\mathbb{Z}/p^e\mathbb{Z}, +, \circ_{w_1})$ and
$(\mathbb{Z}/p^e\mathbb{Z}, +, \circ_{w_2})$ are isomorphic if and only if
$v_p(w_1) = v_p(w_2)$. -/
theorem nonempty_leftBraceEquiv_zmodCircleBrace_odd_prime_pow_iff {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) {e w₁ w₂ : ℕ}
    (hw₁_pos : 0 < w₁) (hv₁_lb : 1 ≤ padicValNat p w₁) (hv₁_ub : padicValNat p w₁ ≤ e)
    (hw₂_pos : 0 < w₂) (hv₂_lb : 1 ≤ padicValNat p w₂) (hv₂_ub : padicValNat p w₂ ≤ e)
    (hw₁ : ∀ x : ZMod (p ^ e), IsUnit (1 + (w₁ : ZMod (p ^ e)) * x) :=
      isUnit_one_add_mul_odd_prime_pow hp hv₁_lb)
    (hw₂ : ∀ x : ZMod (p ^ e), IsUnit (1 + (w₂ : ZMod (p ^ e)) * x) :=
      isUnit_one_add_mul_odd_prime_pow hp hv₂_lb) :
    Nonempty (LeftBraceEquiv
      (ZModCircleBrace (p ^ e) (w₁ : ZMod (p ^ e)) hw₁)
      (ZModCircleBrace (p ^ e) (w₂ : ZMod (p ^ e)) hw₂)) ↔
      padicValNat p w₁ = padicValNat p w₂ := by
  have he : 1 ≤ e := le_trans hv₁_lb hv₁_ub
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  obtain ⟨d, hd⟩ := exists_primitiveRoot_zmod_odd_prime_pow hp hp_odd e
  obtain ⟨s₁, hs₁0, hs₁_le, hsv₁, hval₁⟩ :=
    exists_pow_eq_one_add_odd_prime_pow hp hp_odd he hd hw₁_pos hv₁_lb hv₁_ub
  obtain ⟨s₂, hs₂0, hs₂_le, hsv₂, hval₂⟩ :=
    exists_pow_eq_one_add_odd_prime_pow hp hp_odd he hd hw₂_pos hv₂_lb hv₂_ub
  have hcop1 : Nat.Coprime (1 : ZMod (p ^ e)).val p := by
    rw [val_one_zmod_prime_pow hp he]; exact Nat.coprime_one_left p
  have hreg₁ := isRegularSubgroup_zpowers_of_orderOf_eq_odd_prime_pow hp hp_odd he
    ((orderOf_eq_odd_prime_pow_iff hp hp_odd he hd _).mpr ⟨1, s₁, hs₁0, hs₁_le, hcop1, rfl⟩)
  have hreg₂ := isRegularSubgroup_zpowers_of_orderOf_eq_odd_prime_pow hp hp_odd he
    ((orderOf_eq_odd_prime_pow_iff hp hp_odd he hd _).mpr ⟨1, s₂, hs₂0, hs₂_le, hcop1, rfl⟩)
  let eqv₁ := (regularSubgroupBraceZPowersEquivZModCircleBrace hreg₁).trans
    (zmodCircleBraceCongr (by rw [hval₁]; ring) _ hw₁)
  let eqv₂ := (regularSubgroupBraceZPowersEquivZModCircleBrace hreg₂).trans
    (zmodCircleBraceCongr (by rw [hval₂]; ring) _ hw₂)
  have htr :
      Nonempty (LeftBraceEquiv
        (ZModCircleBrace (p ^ e) (w₁ : ZMod (p ^ e)) hw₁)
        (ZModCircleBrace (p ^ e) (w₂ : ZMod (p ^ e)) hw₂)) ↔
      Nonempty (LeftBraceEquiv
        (SkewLeftBrace.RegularSubgroupBrace
          (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s₁))) hreg₁)
        (SkewLeftBrace.RegularSubgroupBrace
          (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ s₂))) hreg₂)) :=
    ⟨fun ⟨e₁₂⟩ ↦ ⟨eqv₁.trans (e₁₂.trans eqv₂.symm)⟩,
      fun ⟨r₁₂⟩ ↦ ⟨eqv₁.symm.trans (r₁₂.trans eqv₂)⟩⟩
  rw [htr, LeftBrace.nonempty_leftBraceEquiv_iff_exists_aut_conj,
    exists_mulAut_conj_iff_exists_holMk_zero_conj,
    exists_units_conj_zpowers_odd_prime_pow_iff hp hp_odd he hd hs₁0 hs₁_le hs₂0 hs₂_le,
    hsv₁, hsv₂]
  omega

/-- Direct circle-parameter witness from $(d^{p - 1})^{p^k} - 1$: for each $0 \le k < e$, there
exists $w_k \in \mathbb{N}$ with $0 < w_k \le p^e$, $v_p(w_k) = k + 1$, and
$(w_k : \mathbb{Z}/p^e\mathbb{Z}) = (d^{p - 1})^{p^k} - 1$, realizing the $k$-th bicyclic brace
class as `ZModCircleBrace (p ^ e) (w_k : ZMod (p ^ e)) _`. -/
theorem exists_zmodCircleBrace_odd_prime_pow_rep {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) {d : (ZMod (p ^ e))ˣ} (hd : Subgroup.zpowers d = ⊤) (k : Fin e) :
    ∃ (w : ℕ) (_hw_pos : 0 < w) (hv_lb : 1 ≤ padicValNat p w) (_ : padicValNat p w ≤ e),
      w ≤ p ^ e ∧ padicValNat p w = k.1 + 1 ∧
      (w : ZMod (p ^ e)) =
        ((((d ^ (p - 1)) ^ (p ^ k.1) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) - 1) ∧
      Nonempty (LeftBraceEquiv
        (SkewLeftBrace.RegularSubgroupBrace
          (Subgroup.zpowers (holMk (1 : ZMod (p ^ e)) ((d ^ (p - 1)) ^ (p ^ k.1))))
          (isRegularSubgroup_zpowers_pow_odd_prime_pow hp hp_odd hd k.2))
        (ZModCircleBrace (p ^ e) (w : ZMod (p ^ e))
          (isUnit_one_add_mul_odd_prime_pow hp hv_lb))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  set z : ZMod (p ^ e) := (((d ^ (p - 1)) ^ (p ^ k.1) : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) - 1
  set w : ℕ := if z.val = 0 then p ^ e else z.val
  have hw_pos : 0 < w := by
    dsimp only [w]
    split_ifs with hz0
    · exact pow_pos hp.pos e
    · exact Nat.pos_of_ne_zero hz0
  have hw_le : w ≤ p ^ e := by
    dsimp only [w]
    split_ifs
    · exact le_rfl
    · exact le_of_lt (ZMod.val_lt z)
  have hw_cast : (w : ZMod (p ^ e)) = z := by
    dsimp only [w]
    split_ifs with hz0
    · rw [ZMod.natCast_self]
      exact ((ZMod.val_eq_zero z).mp hz0).symm
    · exact ZMod.natCast_zmod_val z
  have hvw : padicValNat p w = k.1 + 1 := by
    rcases eq_or_lt_of_le (by omega : k.1 ≤ e - 1) with hke | hk_lt
    · have hq1 : (d ^ (p - 1)) ^ (p ^ k.1) = 1 := by
        rw [hke, ← orderOf_pow_pred_primitiveRoot hp he hd, pow_orderOf_eq_one]
      have hz0 : z = 0 := by simp [z, hq1]
      have hw_pe : w = p ^ e := by simp [w, hz0]
      rw [hw_pe, Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]
      omega
    · have hu_ne1 : (d ^ (p - 1)) ^ (p ^ k.1) ≠ 1 := by
        intro h1
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
        rw [orderOf_pow_pred_primitiveRoot hp he hd] at hdvd
        have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
        omega
      have hz_ne0 : z ≠ 0 := sub_ne_zero.mpr (by simpa [Units.ext_iff] using hu_ne1)
      have hz_val_ne0 : z.val ≠ 0 := mt (ZMod.val_eq_zero z).mp hz_ne0
      have hw_eq : w = z.val := ite_eq_right_iff.mpr fun h ↦ absurd h hz_val_ne0
      set u_k : (ZMod (p ^ e))ˣ := (d ^ (p - 1)) ^ (p ^ k.1)
      have hu_val_pos : 0 < (u_k : ZMod (p ^ e)).val := by
        refine Nat.pos_of_ne_zero fun h0 ↦ ?_
        exact u_k.ne_zero ((ZMod.val_eq_zero _).mp h0)
      have hz_val_sub : z.val = (u_k : ZMod (p ^ e)).val - 1 := by
        have hcast_sub : (((u_k : ZMod (p ^ e)).val - 1 : ℕ) : ZMod (p ^ e)) = z := by
          rw [Nat.cast_sub hu_val_pos, ZMod.natCast_zmod_val, Nat.cast_one]
        have hlt : (u_k : ZMod (p ^ e)).val - 1 < p ^ e :=
          lt_of_le_of_lt (Nat.sub_le _ 1) (ZMod.val_lt _)
        rw [← hcast_sub, ZMod.val_natCast_of_lt hlt]
      have hint_eq : ((z.val : ℤ)) = (((u_k : ZMod (p ^ e)).val : ℤ) - 1) := by
        rw [hz_val_sub, Int.ofNat_sub hu_val_pos, Int.ofNat_one]
      have hpv := padicValInt_pow_pred_primitiveRoot_pow_sub_one hp hd hk_lt
      rw [← hint_eq, padicValInt.of_nat, ← Nat.padicValNat_def, ← hw_eq] at hpv
      exact hpv
  have hv_lb : 1 ≤ padicValNat p w := by omega
  have hv_ub : padicValNat p w ≤ e := by omega
  refine ⟨w, hw_pos, hv_lb, hv_ub, hw_le, hvw, hw_cast, ?_⟩
  let eqv := (regularSubgroupBraceOddPrimePowEquivCircle hp hp_odd hd k.2).trans
    (zmodCircleBraceCongr hw_cast.symm _ (isUnit_one_add_mul_odd_prime_pow hp hv_lb))
  exact ⟨eqv⟩

/-- Canonical primitive-root-independent bijection `Fin e ≃ BicyclicBraceIsoClass (p ^ e)` for an
odd prime $p$ and $e \ge 1$, sending $k \in \{0, \dots, e - 1\}$ to the isomorphism class of the
circle brace $(\mathbb{Z}/p^e\mathbb{Z}, +, \circ_{p^{k + 1}})$. -/
noncomputable def finEquivBicyclicBraceIsoClassOddPrimePowPow {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) {e : ℕ} (he : 1 ≤ e) :
    Fin e ≃ BicyclicBraceIsoClass (p ^ e) := by
  let toClass : Fin e → BicyclicBraceIsoClass (p ^ e) := fun k ↦
    have hv_k : padicValNat p (p ^ (k.1 + 1)) = k.1 + 1 := by
      rw [Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]
    have hv_lb : 1 ≤ padicValNat p (p ^ (k.1 + 1)) := by omega
    let hw_k := isUnit_one_add_mul_odd_prime_pow hp (e := e) hv_lb
    let _ : IsBicyclicBrace (ZModCircleBrace (p ^ e) ((p ^ (k.1 + 1) : ℕ) : ZMod (p ^ e)) hw_k) :=
      isBicyclicBrace_zmodCircleBrace_odd_prime_pow hp hp_odd hv_lb hw_k
    bicyclicIsoClassOfCard
      (ZModCircleBrace (p ^ e) ((p ^ (k.1 + 1) : ℕ) : ZMod (p ^ e)) hw_k)
      ZModCircleBrace.natCard_zmodCircleBrace
  have hinj : Function.Injective toClass := by
    intro k₁ k₂ hk
    have hv₁ : padicValNat p (p ^ (k₁.1 + 1)) = k₁.1 + 1 := by
      rw [Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]
    have hv₂ : padicValNat p (p ^ (k₂.1 + 1)) = k₂.1 + 1 := by
      rw [Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]
    have hv₁_lb : 1 ≤ padicValNat p (p ^ (k₁.1 + 1)) := by omega
    have hv₂_lb : 1 ≤ padicValNat p (p ^ (k₂.1 + 1)) := by omega
    let hw₁ := isUnit_one_add_mul_odd_prime_pow hp (e := e) hv₁_lb
    let hw₂ := isUnit_one_add_mul_odd_prime_pow hp (e := e) hv₂_lb
    let _ : IsBicyclicBrace (ZModCircleBrace (p ^ e) ((p ^ (k₁.1 + 1) : ℕ) : ZMod (p ^ e)) hw₁) :=
      isBicyclicBrace_zmodCircleBrace_odd_prime_pow hp hp_odd hv₁_lb hw₁
    let _ : IsBicyclicBrace (ZModCircleBrace (p ^ e) ((p ^ (k₂.1 + 1) : ℕ) : ZMod (p ^ e)) hw₂) :=
      isBicyclicBrace_zmodCircleBrace_odd_prime_pow hp hp_odd hv₂_lb hw₂
    obtain ⟨e_slb⟩ := (bicyclicIsoClassOfCard_eq_iff
      (B₁ := ZModCircleBrace (p ^ e) ((p ^ (k₁.1 + 1) : ℕ) : ZMod (p ^ e)) hw₁)
      (B₂ := ZModCircleBrace (p ^ e) ((p ^ (k₂.1 + 1) : ℕ) : ZMod (p ^ e)) hw₂)
      ZModCircleBrace.natCard_zmodCircleBrace ZModCircleBrace.natCard_zmodCircleBrace).mp hk
    have hval_eq := (nonempty_leftBraceEquiv_zmodCircleBrace_odd_prime_pow_iff hp hp_odd
      (pow_pos hp.pos _) hv₁_lb (by omega) (pow_pos hp.pos _) hv₂_lb (by omega) hw₁ hw₂).mp
      ⟨LeftBrace.leftBraceEquivOfSkewLeftBraceEquiv e_slb⟩
    rw [hv₁, hv₂] at hval_eq
    exact Fin.ext (by omega)
  have hbij : Function.Bijective toClass := by
    obtain ⟨d, hd⟩ := exists_primitiveRoot_zmod_odd_prime_pow hp hp_odd e
    have : Finite (BicyclicBraceIsoClass (p ^ e)) :=
      Finite.of_equiv (Fin e) (finEquivBicyclicBraceIsoClassOddPrimePow hp hp_odd he hd)
    have : Fintype (BicyclicBraceIsoClass (p ^ e)) := Fintype.ofFinite _
    exact (Fintype.bijective_iff_injective_and_card toClass).mpr
      ⟨hinj, by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
          natCard_bicyclicBraceIsoClass_odd_prime_pow hp hp_odd he]⟩
  exact Equiv.ofBijective toClass hbij

/-- Pointwise evaluation of `finEquivBicyclicBraceIsoClassOddPrimePowPow` at `k : Fin e`. -/
@[simp, grind =]
theorem finEquivBicyclicBraceIsoClassOddPrimePowPow_apply {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {e : ℕ} (he : 1 ≤ e) (k : Fin e) :
    finEquivBicyclicBraceIsoClassOddPrimePowPow hp hp_odd he k =
      let hv_lb : 1 ≤ padicValNat p (p ^ (k.1 + 1)) := by
        rw [Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]; omega
      let hw_k := isUnit_one_add_mul_odd_prime_pow hp (e := e) hv_lb
      let _ : IsBicyclicBrace
          (ZModCircleBrace (p ^ e) ((p ^ (k.1 + 1) : ℕ) : ZMod (p ^ e)) hw_k) :=
        isBicyclicBrace_zmodCircleBrace_odd_prime_pow hp hp_odd hv_lb hw_k
      bicyclicIsoClassOfCard
        (ZModCircleBrace (p ^ e) ((p ^ (k.1 + 1) : ℕ) : ZMod (p ^ e)) hw_k)
        ZModCircleBrace.natCard_zmodCircleBrace := rfl

/-- Every bicyclic skew left brace $B$ of odd prime power cardinality $p^e$ ($e \ge 1$) is
isomorphic as a skew left brace to $(\mathbb{Z}/p^e\mathbb{Z}, +, \circ_{p^{k + 1}})$ for a unique
$k \in \mathrm{Fin}\; e$. -/
theorem existsUnique_skewLeftBraceEquiv_zmodCircleBrace_odd_prime_pow {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) {e : ℕ} (he : 1 ≤ e) (B : Type*) [SkewLeftBrace B] [IsBicyclicBrace B]
    (hcard : Nat.card B = p ^ e) :
    ∃! k : Fin e,
      Nonempty (SkewLeftBraceEquiv B
        (ZModCircleBrace (p ^ e) ((p ^ (k.1 + 1) : ℕ) : ZMod (p ^ e))
          (isUnit_one_add_mul_odd_prime_pow hp
            (by rw [Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]; omega)))) := by
  let eqv := finEquivBicyclicBraceIsoClassOddPrimePowPow hp hp_odd he
  set clsB := bicyclicIsoClassOfCard B hcard
  refine ⟨eqv.symm clsB, ?_, fun k hk ↦ ?_⟩
  · have happ := eqv.apply_symm_apply clsB
    rw [finEquivBicyclicBraceIsoClassOddPrimePowPow_apply] at happ
    have hv_lb : 1 ≤ padicValNat p (p ^ ((eqv.symm clsB).1 + 1)) := by
      rw [Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]; omega
    let _ : IsBicyclicBrace
        (ZModCircleBrace (p ^ e) ((p ^ ((eqv.symm clsB).1 + 1) : ℕ) : ZMod (p ^ e))
          (isUnit_one_add_mul_odd_prime_pow hp hv_lb)) :=
      isBicyclicBrace_zmodCircleBrace_odd_prime_pow hp hp_odd hv_lb _
    exact (bicyclicIsoClassOfCard_eq_iff ZModCircleBrace.natCard_zmodCircleBrace hcard).mp happ
      |>.elim fun e_iso ↦ ⟨e_iso.symm⟩
  · apply eqv.injective
    rw [eqv.apply_symm_apply, finEquivBicyclicBraceIsoClassOddPrimePowPow_apply]
    have hv_lb : 1 ≤ padicValNat p (p ^ (k.1 + 1)) := by
      rw [Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]; omega
    let hw_k := isUnit_one_add_mul_odd_prime_pow hp (e := e) hv_lb
    let _ : IsBicyclicBrace (ZModCircleBrace (p ^ e) ((p ^ (k.1 + 1) : ℕ) : ZMod (p ^ e)) hw_k) :=
      isBicyclicBrace_zmodCircleBrace_odd_prime_pow hp hp_odd hv_lb hw_k
    exact (bicyclicIsoClassOfCard_eq_iff ZModCircleBrace.natCard_zmodCircleBrace hcard).mpr
      (hk.elim fun e_iso ↦ ⟨e_iso.symm⟩)

end CircleRealization

end Papers.arxiv_2606_23004
