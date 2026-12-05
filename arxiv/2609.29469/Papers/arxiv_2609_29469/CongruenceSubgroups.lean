module

/- Source paper attribution (adapted work):
   Title: A geometric proof of Peck's theorem
   Authors: Kavita Dhanda, Josh Flynn, Alan Haynes
   Source: https://arxiv.org/abs/2609.29469 (arXiv:2609.29469, 2026-09-24, math.NT)
   Copyright: Copyright (c) 2026 Kavita Dhanda, Josh Flynn, Alan Haynes
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Prepared without endorsement by the original authors or arXiv. -/

public import Mathlib.Algebra.Module.Lattice.Full
public import Papers.arxiv_2609_29469.Multiplier

import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Congruence Subgroups of Multiplier Units

This module formalizes the principal congruence subgroups `U_m = ker(Z_Λˣ → (Z_Λ / m Z_Λ)ˣ)` of a
full lattice's multiplier unit group, their finiteness and general index bound `I_m ≤ m ^ [K : ℚ]`,
and the prime-power index bound `I_{p^k} ≤ 2 * p ^ ((k + ([K : ℚ] - 1)) * rank K)` from Section 4
of Dhanda, Flynn, and Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.congQuotHom`, `Papers.arxiv_2609_29469.congSubgroup`: the congruence
  reduction map and congruence subgroup `U_m = ker(Z_Λˣ → (Z_Λ / m Z_Λ)ˣ)`.
* `Papers.arxiv_2609_29469.mem_congSubgroup`,
  `Papers.arxiv_2609_29469.finiteIndex_congSubgroup`,
  `Papers.arxiv_2609_29469.index_congSubgroup_le`: membership criterion, finiteness, and general
  index bound `[Z_Λˣ : U_m] ≤ m ^ [K : ℚ]`.
* `Papers.arxiv_2609_29469.pow_prime_mem_ideal_span_pow_succ`,
  `Papers.arxiv_2609_29469.congSubgroup_prime_pow_index_le`: binomial lifting lemma and the
  prime-power index bound `[Z_Λˣ : U_{p^k}] ≤ 2 * p ^ ((k + ([K : ℚ] - 1)) * rank K)`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 4 (lines 325–355):
  `congQuotHom`, `congSubgroup`, `mem_congSubgroup`, `finiteIndex_congSubgroup`,
  `index_congSubgroup_le`, `pow_prime_mem_ideal_span_pow_succ`,
  `congSubgroup_prime_pow_index_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Module NumberField NumberField.Units

namespace Papers.arxiv_2609_29469

section CongruenceSubgroups

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- The canonical congruence reduction homomorphism `Z_Λˣ →* (Z_Λ ⧸ m Z_Λ)ˣ`. -/
def congQuotHom (Λ : Submodule ℤ K) (m : ℕ) :
    (multiplierRing Λ)ˣ →* (multiplierRing Λ ⧸ Ideal.span {(m : multiplierRing Λ)})ˣ :=
  Units.map (Ideal.Quotient.mk (Ideal.span {(m : multiplierRing Λ)})).toMonoidHom

omit [NumberField K] in
theorem congQuotHom_def (Λ : Submodule ℤ K) (m : ℕ) :
    congQuotHom Λ m =
      Units.map (Ideal.Quotient.mk (Ideal.span {(m : multiplierRing Λ)})).toMonoidHom := rfl

omit [NumberField K] in
@[simp]
theorem coe_congQuotHom_apply (Λ : Submodule ℤ K) (m : ℕ) (u : (multiplierRing Λ)ˣ) :
    (congQuotHom Λ m u : multiplierRing Λ ⧸ Ideal.span {(m : multiplierRing Λ)}) =
      Ideal.Quotient.mk (Ideal.span {(m : multiplierRing Λ)}) (u : multiplierRing Λ) := rfl

omit [NumberField K] in
/-- The principal congruence subgroup `U_m = {u ∈ Z_Λˣ | u ≡ 1 mod m Z_Λ}`. -/
def congSubgroup (Λ : Submodule ℤ K) (m : ℕ) : Subgroup (multiplierRing Λ)ˣ :=
  (congQuotHom Λ m).ker

omit [NumberField K] in
theorem congSubgroup_def (Λ : Submodule ℤ K) (m : ℕ) :
    congSubgroup Λ m = (congQuotHom Λ m).ker := rfl

omit [NumberField K] in
/-- Membership criterion for `congSubgroup`: `u ∈ U_m` iff `u = 1 + m γ` for some `γ ∈ Z_Λ`. -/
theorem mem_congSubgroup {Λ : Submodule ℤ K} {m : ℕ} {u : (multiplierRing Λ)ˣ} :
    u ∈ congSubgroup Λ m ↔
      ∃ γ : multiplierRing Λ, (u : multiplierRing Λ) = 1 + (m : multiplierRing Λ) * γ := by
  rw [congSubgroup, MonoidHom.mem_ker, Units.ext_iff, coe_congQuotHom_apply, Units.val_one,
    ← map_one (Ideal.Quotient.mk (Ideal.span {(m : multiplierRing Λ)})),
    Ideal.Quotient.eq, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, eq_add_of_sub_eq' hγ⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, sub_eq_iff_eq_add'.mpr hγ⟩

/-- For `m ≥ 1`, `U_m` has finite index in `Z_Λˣ`. -/
theorem finiteIndex_congSubgroup (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    {m : ℕ} (hm : 1 ≤ m) : (congSubgroup Λ m).FiniteIndex := by
  have : Finite (multiplierRing Λ ⧸ Ideal.span {(m : multiplierRing Λ)}) :=
    finite_quotient_multiplierRing_span_nat Λ hm
  have : Finite (multiplierRing Λ ⧸ Ideal.span {(m : multiplierRing Λ)})ˣ :=
    Finite.of_injective Units.val Units.val_injective
  exact Subgroup.finiteIndex_ker (congQuotHom Λ m)

/-- For `m ≥ 1`, the index of `U_m` in `Z_Λˣ` satisfies `I_m ≤ m ^ [K : ℚ]`. -/
theorem index_congSubgroup_le (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    {m : ℕ} (hm : 1 ≤ m) :
    (congSubgroup Λ m).index ≤ m ^ Module.finrank ℚ K := by
  have : Finite (multiplierRing Λ ⧸ Ideal.span {(m : multiplierRing Λ)}) :=
    finite_quotient_multiplierRing_span_nat Λ hm
  have : Finite (multiplierRing Λ ⧸ Ideal.span {(m : multiplierRing Λ)})ˣ :=
    Finite.of_injective Units.val Units.val_injective
  rw [congSubgroup, Subgroup.index_ker]
  calc Nat.card (congQuotHom Λ m).range
      ≤ Nat.card (multiplierRing Λ ⧸ Ideal.span {(m : multiplierRing Λ)})ˣ :=
        Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
    _ ≤ Nat.card (multiplierRing Λ ⧸ Ideal.span {(m : multiplierRing Λ)}) :=
        Nat.card_le_card_of_injective Units.val Units.val_injective
    _ = m ^ Module.finrank ℚ K := natCard_quotient_multiplierRing_span_nat Λ m

omit [NumberField K] in
/-- Binomial lifting lemma: for prime `p` and `j ≥ 1`, `x ≡ 1 mod p^j Z_Λ` implies
`x^p ≡ 1 mod p^{j+1} Z_Λ`. -/
theorem pow_prime_mem_ideal_span_pow_succ (Λ : Submodule ℤ K) {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : 1 ≤ j) {x : multiplierRing Λ}
    (hx : x - 1 ∈ Ideal.span {(p ^ j : multiplierRing Λ)}) :
    x ^ p - 1 ∈ Ideal.span {(p ^ (j + 1) : multiplierRing Λ)} := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx
  have hx_eq : x = (p : multiplierRing Λ) ^ j * a + 1 := by
    have : x - 1 = (p : multiplierRing Λ) ^ j * a := by simpa [mul_comm] using ha
    exact eq_add_of_sub_eq this
  rw [hx_eq, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_pow, add_sub_cancel_right]
  refine Ideal.sum_mem _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [Ideal.mem_span_singleton]
  have hpow : (p : multiplierRing Λ) ^ (j * (k + 1)) * a ^ (k + 1) *
        (p.choose (k + 1) : multiplierRing Λ) =
      ((p : multiplierRing Λ) ^ j * a) ^ (k + 1) * (p.choose (k + 1) : multiplierRing Λ) := by
    rw [mul_pow, ← pow_mul]
  rw [← hpow]
  by_cases hk_eq : k + 1 = p
  · have hle : j + 1 ≤ j * (k + 1) := by
      rw [hk_eq]
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    obtain ⟨d, hd⟩ := pow_dvd_pow (p : multiplierRing Λ) hle
    refine ⟨d * a ^ (k + 1) * (p.choose (k + 1) : multiplierRing Λ), ?_⟩
    rw [hd]
    ring
  · have hk_lt : k + 1 < p := by omega
    obtain ⟨c, hc⟩ := hp.dvd_choose_self (Nat.succ_ne_zero k) hk_lt
    have hdvd_pow : (p : multiplierRing Λ) ^ j ∣ (p : multiplierRing Λ) ^ (j * (k + 1)) :=
      pow_dvd_pow _ (Nat.le_mul_of_pos_right j (Nat.succ_pos k))
    obtain ⟨d, hd⟩ := hdvd_pow
    refine ⟨d * a ^ (k + 1) * c, ?_⟩
    rw [hd, hc]
    push_cast
    rw [pow_succ]
    ring

omit [NumberField K] in
private theorem pow_prime_pow_sub_one_mem (Λ : Submodule ℤ K) {p : ℕ} (hp : p.Prime)
    (n : ℕ) {x : multiplierRing Λ} (hx : x - 1 ∈ Ideal.span {(p : multiplierRing Λ)}) :
    x ^ (p ^ n) - 1 ∈ Ideal.span {(p ^ (n + 1) : multiplierRing Λ)} := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have hpow : x ^ (p ^ (n + 1)) - 1 = (x ^ (p ^ n)) ^ p - 1 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    exact pow_prime_mem_ideal_span_pow_succ Λ hp (Nat.succ_pos n)
      (by simpa [Nat.cast_pow] using ih)

private theorem exists_generators_multiplierUnits (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    (htor : NumberField.Units.torsionOrder K = 2) :
    ∃ u : Fin (NumberField.Units.rank K) → (multiplierRing Λ)ˣ,
      ∀ v : (multiplierRing Λ)ˣ,
        ∃ (ε : Bool) (a : Fin (NumberField.Units.rank K) → ℤ),
          v = (if ε then (-1 : (multiplierRing Λ)ˣ) else 1) * ∏ i, u i ^ a i := by
  classical
  let b := Module.finBasis ℤ (multiplierUnitLattice Λ)
  let r := NumberField.Units.rank K
  have hfin : Module.finrank ℤ (multiplierUnitLattice Λ) = r :=
    finrank_multiplierUnitLattice Λ
  let b' : Basis (Fin r) ℤ (multiplierUnitLattice Λ) :=
    b.reindex (Fintype.equivOfCardEq (by simp [hfin, r]))
  have hu : ∀ i : Fin r, ∃ u : (multiplierRing Λ)ˣ,
      NumberField.Units.logEmbedding K (Additive.ofMul (multiplierUnitsEquiv Λ u : (𝓞 K)ˣ)) =
        (b' i : NumberField.Units.dirichletUnitTheorem.logSpace K) := by
    intro i
    obtain ⟨w, hw, hlog⟩ := mem_multiplierUnitLattice.mp (b' i).2
    refine ⟨(multiplierUnitsEquiv Λ).symm ⟨w, hw⟩, ?_⟩
    simpa using hlog
  choose u hu using hu
  refine ⟨u, fun v ↦ ?_⟩
  let y : multiplierUnitLattice Λ :=
    ⟨NumberField.Units.logEmbedding K (Additive.ofMul (multiplierUnitsEquiv Λ v : (𝓞 K)ˣ)),
      mem_multiplierUnitLattice.mpr ⟨_, (multiplierUnitsEquiv Λ v).2, rfl⟩⟩
  let a : Fin r → ℤ := fun i ↦ b'.repr y i
  have hlog_eq :
      NumberField.Units.logEmbedding K
          (Additive.ofMul
            ((multiplierUnitsEquiv Λ v : (𝓞 K)ˣ) *
              (∏ i, (multiplierUnitsEquiv Λ (u i) : (𝓞 K)ˣ) ^ a i)⁻¹)) = 0 := by
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_prod, map_sum]
    simp_rw [ofMul_zpow, map_zsmul, hu]
    have hsum : ∑ i, a i • (b' i : NumberField.Units.dirichletUnitTheorem.logSpace K) = y := by
      have hs := congrArg Subtype.val (b'.sum_repr y)
      simpa only [a, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hs
    rw [hsum, add_neg_cancel]
  have htor_mem :
      (multiplierUnitsEquiv Λ v : (𝓞 K)ˣ) *
        (∏ i, (multiplierUnitsEquiv Λ (u i) : (𝓞 K)ˣ) ^ a i)⁻¹ ∈
      NumberField.Units.torsion K :=
    NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mp hlog_eq
  rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two htor
      ⟨_, htor_mem⟩ with h1 | hm1
  · refine ⟨false, a, ?_⟩
    have hv_eq : (multiplierUnitsEquiv Λ v : (𝓞 K)ˣ) =
        ∏ i, (multiplierUnitsEquiv Λ (u i) : (𝓞 K)ˣ) ^ a i :=
      eq_of_mul_inv_eq_one h1
    apply (multiplierUnitsEquiv Λ).injective
    ext1
    simpa [map_prod, map_zpow] using hv_eq
  · refine ⟨true, a, ?_⟩
    have hv_eq : (multiplierUnitsEquiv Λ v : (𝓞 K)ˣ) =
        (-1 : (𝓞 K)ˣ) * ∏ i, (multiplierUnitsEquiv Λ (u i) : (𝓞 K)ˣ) ^ a i :=
      eq_mul_of_mul_inv_eq hm1
    apply (multiplierUnitsEquiv Λ).injective
    ext1
    simpa [map_mul, map_neg, map_one, map_prod, map_zpow] using hv_eq

private theorem card_units_quotient_span_prime_lt (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    {p : ℕ} (hp : p.Prime) :
    Nat.card (multiplierRing Λ ⧸ Ideal.span {(p : multiplierRing Λ)})ˣ <
      p ^ Module.finrank ℚ K := by
  have hfinQ₁ : Finite (multiplierRing Λ ⧸ Ideal.span {(p : multiplierRing Λ)}) :=
    finite_quotient_multiplierRing_span_nat Λ hp.one_le
  have hfinQ₁u : Finite (multiplierRing Λ ⧸ Ideal.span {(p : multiplierRing Λ)})ˣ :=
    Finite.of_injective Units.val Units.val_injective
  have hcardQ₁ : Nat.card (multiplierRing Λ ⧸ Ideal.span {(p : multiplierRing Λ)}) =
      p ^ Module.finrank ℚ K :=
    natCard_quotient_multiplierRing_span_nat Λ p
  have hntQ₁ : Nontrivial (multiplierRing Λ ⧸ Ideal.span {(p : multiplierRing Λ)}) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcardQ₁]
    exact one_lt_pow₀ hp.one_lt Module.finrank_pos.ne'
  rw [← hcardQ₁]
  have h0 : (0 : multiplierRing Λ ⧸ Ideal.span {(p : multiplierRing Λ)}) ∉
      Set.range (Units.val :
        (multiplierRing Λ ⧸ Ideal.span {(p : multiplierRing Λ)})ˣ →
          multiplierRing Λ ⧸ Ideal.span {(p : multiplierRing Λ)}) := by
    rintro ⟨u, hu⟩
    exact not_isUnit_zero (hu ▸ u.isUnit)
  let := Fintype.ofFinite (multiplierRing Λ ⧸ Ideal.span {(p : multiplierRing Λ)})
  let := Fintype.ofFinite (multiplierRing Λ ⧸ Ideal.span {(p : multiplierRing Λ)})ˣ
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem Units.val Units.val_injective h0

private theorem orderOf_quotient_prime_pow_le (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k)
    (y : (multiplierRing Λ ⧸ Ideal.span {((p ^ k : ℕ) : multiplierRing Λ)})ˣ) :
    orderOf y ≤ p ^ (k + (Module.finrank ℚ K - 1)) := by
  have hfinQ₁ : Finite (multiplierRing Λ ⧸ Ideal.span {(p : multiplierRing Λ)}) :=
    finite_quotient_multiplierRing_span_nat Λ hp.one_le
  have hfinQ₁u : Finite (multiplierRing Λ ⧸ Ideal.span {(p : multiplierRing Λ)})ˣ :=
    Finite.of_injective Units.val Units.val_injective
  have hleI : Ideal.span {((p ^ k : ℕ) : multiplierRing Λ)} ≤
      Ideal.span {(p : multiplierRing Λ)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    simpa [Nat.cast_pow] using dvd_pow_self (p : multiplierRing Λ) (by omega : k ≠ 0)
  let π := Ideal.Quotient.factor hleI
  let m₀ := orderOf (Units.map π.toMonoidHom y)
  have hm₀_lt : m₀ < p ^ Module.finrank ℚ K :=
    lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _))
      (card_units_quotient_span_prime_lt Λ hp)
  have hker : (Units.map π.toMonoidHom) (y ^ m₀) = 1 := by
    rw [map_pow]
    exact pow_orderOf_eq_one _
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (y ^ m₀ :
    multiplierRing Λ ⧸ Ideal.span {((p ^ k : ℕ) : multiplierRing Λ)})
  have hx1 : x - 1 ∈ Ideal.span {(p : multiplierRing Λ)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
    have hπx : Ideal.Quotient.mk (Ideal.span {(p : multiplierRing Λ)}) x =
        π (Ideal.Quotient.mk (Ideal.span {((p ^ k : ℕ) : multiplierRing Λ)}) x) := rfl
    rw [hπx, hx]
    have h1 : π ((y : multiplierRing Λ ⧸ Ideal.span {((p ^ k : ℕ) : multiplierRing Λ)}) ^ m₀) =
        1 := by
      have hc := congrArg Units.val hker
      rw [Units.coe_map, Units.val_pow_eq_pow_val, Units.val_one] at hc
      exact hc
    rw [h1, sub_self]
  have hpow_mem : x ^ (p ^ (k - 1)) - 1 ∈ Ideal.span {((p ^ k : ℕ) : multiplierRing Λ)} := by
    have hmem := pow_prime_pow_sub_one_mem Λ hp (k - 1) hx1
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    simpa only [hk1, Nat.cast_pow] using hmem
  have hy_pow : (y ^ m₀) ^ (p ^ (k - 1)) = 1 := by
    ext1
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one, ← hx, ← map_pow,
      ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hpow_mem
  have hdvd : orderOf y ∣ m₀ * p ^ (k - 1) := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_mul]
    exact hy_pow
  have hmul_pos : 0 < m₀ * p ^ (k - 1) :=
    Nat.mul_pos (orderOf_pos _) (pow_pos hp.pos _)
  calc orderOf y ≤ m₀ * p ^ (k - 1) := Nat.le_of_dvd hmul_pos hdvd
    _ ≤ p ^ Module.finrank ℚ K * p ^ (k - 1) := Nat.mul_le_mul_right _ hm₀_lt.le
    _ = p ^ (Module.finrank ℚ K + (k - 1)) := (pow_add _ _ _).symm
    _ = p ^ (k + (Module.finrank ℚ K - 1)) := by
      have hD : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
      rw [show Module.finrank ℚ K + (k - 1) = k + (Module.finrank ℚ K - 1) by omega]

private theorem exists_surjective_tuple_to_congQuotHom_range (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    (htor : NumberField.Units.torsionOrder K = 2) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ (x : Fin (NumberField.Units.rank K) →
        (multiplierRing Λ ⧸ Ideal.span {((p ^ k : ℕ) : multiplierRing Λ)})ˣ),
      ∀ g ∈ (congQuotHom Λ (p ^ k)).range,
        ∃ (ε : Fin 2) (b : ∀ i : Fin (NumberField.Units.rank K), Fin (orderOf (x i))),
          (if ε.val = 0 then (1 :
            (multiplierRing Λ ⧸ Ideal.span {((p ^ k : ℕ) : multiplierRing Λ)})ˣ) else -1) *
              ∏ i, x i ^ (b i).val = g := by
  have hfinQ : Finite (multiplierRing Λ ⧸ Ideal.span {((p ^ k : ℕ) : multiplierRing Λ)}) :=
    finite_quotient_multiplierRing_span_nat Λ (one_le_pow₀ hp.one_le)
  have hfinQu : Finite (multiplierRing Λ ⧸ Ideal.span {((p ^ k : ℕ) : multiplierRing Λ)})ˣ :=
    Finite.of_injective Units.val Units.val_injective
  obtain ⟨u, hu⟩ := exists_generators_multiplierUnits Λ htor
  refine ⟨fun i ↦ congQuotHom Λ (p ^ k) (u i), ?_⟩
  rintro g ⟨v, rfl⟩
  obtain ⟨ε, a, rfl⟩ := hu v
  have hord_pos : ∀ i, 0 < orderOf (congQuotHom Λ (p ^ k) (u i)) :=
    fun i ↦ orderOf_pos _
  have hnonneg : ∀ i, 0 ≤ a i % (orderOf (congQuotHom Λ (p ^ k) (u i)) : ℤ) :=
    fun i ↦ Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hord_pos i).ne')
  have hlt : ∀ i, (a i % (orderOf (congQuotHom Λ (p ^ k) (u i)) : ℤ)).toNat <
      orderOf (congQuotHom Λ (p ^ k) (u i)) := fun i ↦
    (Int.toNat_lt (hnonneg i)).mpr (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (hord_pos i)))
  refine ⟨if ε then 1 else 0, fun i ↦
    ⟨(a i % (orderOf (congQuotHom Λ (p ^ k) (u i)) : ℤ)).toNat, hlt i⟩, ?_⟩
  have hsign : (if (if ε then (1 : Fin 2) else 0).val = 0 then
        (1 : (multiplierRing Λ ⧸ Ideal.span {((p ^ k : ℕ) : multiplierRing Λ)})ˣ) else -1) =
      congQuotHom Λ (p ^ k) (if ε then (-1 : (multiplierRing Λ)ˣ) else 1) := by
    cases ε
    · simp
    · apply Units.ext
      simp
  rw [map_mul, ← hsign, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_zpow]
  change (congQuotHom Λ (p ^ k) (u i)) ^
      (((a i % (orderOf (congQuotHom Λ (p ^ k) (u i)) : ℤ)).toNat : ℕ) : ℤ) =
    (congQuotHom Λ (p ^ k) (u i)) ^ a i
  rw [Int.toNat_of_nonneg (hnonneg i)]
  have hdiv := Int.mul_ediv_add_emod (a i) (orderOf (congQuotHom Λ (p ^ k) (u i)) : ℤ)
  conv_rhs =>
    rw [← hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]

/-- Prime-power congruence index bound: assuming `torsionOrder K = 2`, for any prime `p` and
`k ≥ 1`, `I_{p^k} ≤ 2 * p ^ ((k + ([K : ℚ] - 1)) * rank K)`. -/
theorem congSubgroup_prime_pow_index_le (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    (htor : NumberField.Units.torsionOrder K = 2) {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : 1 ≤ k) :
    (congSubgroup Λ (p ^ k)).index ≤
      2 * p ^ ((k + (Module.finrank ℚ K - 1)) * NumberField.Units.rank K) := by
  obtain ⟨x, hx⟩ := exists_surjective_tuple_to_congQuotHom_range Λ htor hp k
  let T := Fin 2 × ∀ i : Fin (NumberField.Units.rank K), Fin (orderOf (x i))
  let Φ : T → (multiplierRing Λ ⧸ Ideal.span {((p ^ k : ℕ) : multiplierRing Λ)})ˣ :=
    fun ⟨ε, b⟩ ↦ (if ε.val = 0 then 1 else -1) * ∏ i, x i ^ (b i).val
  have hsurj : ∀ g : (congQuotHom Λ (p ^ k)).range, ∃ t : T, Φ t = g.1 := fun g ↦ by
    obtain ⟨ε, b, hεb⟩ := hx g.1 g.2
    exact ⟨⟨ε, b⟩, hεb⟩
  let f : (congQuotHom Λ (p ^ k)).range → T := fun g ↦ (hsurj g).choose
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ h
    have h₁ : Φ (f g₁) = g₁.1 := (hsurj g₁).choose_spec
    have h₂ : Φ (f g₂) = g₂.1 := (hsurj g₂).choose_spec
    exact Subtype.ext (h₁.symm.trans ((congrArg Φ h).trans h₂))
  rw [congSubgroup, Subgroup.index_ker]
  calc Nat.card (congQuotHom Λ (p ^ k)).range
      ≤ Nat.card T := Nat.card_le_card_of_injective f hf_inj
    _ = 2 * ∏ i : Fin (NumberField.Units.rank K), orderOf (x i) := by
        rw [Nat.card_prod, Nat.card_fin, Nat.card_pi]
        simp
    _ ≤ 2 * ∏ _i : Fin (NumberField.Units.rank K), p ^ (k + (Module.finrank ℚ K - 1)) := by
        gcongr with i
        exact orderOf_quotient_prime_pow_le Λ hp hk (x i)
    _ = 2 * p ^ ((k + (Module.finrank ℚ K - 1)) * NumberField.Units.rank K) := by
        rw [Finset.prod_const, Finset.card_fin, ← pow_mul]

end CongruenceSubgroups

end Papers.arxiv_2609_29469
