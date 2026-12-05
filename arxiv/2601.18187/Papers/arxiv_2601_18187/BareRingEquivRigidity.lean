module

/- Source paper attribution (adapted work):
Mabud Ali Sarkar, "On the Image of the p-adic Logarithm on Annuli of Principal Units",
arXiv:2601.18187v1 (2026-01-26), https://arxiv.org/abs/2601.18187.
Copyright (c) 2026 Mabud Ali Sarkar (retained under CC BY 4.0).
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Source material is provided without warranties (CC BY 4.0 Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint.
Distributed without endorsement by the original creator. -/

public import PaperLib.NumberTheory.LocalField.Classification
public import PaperLib.NumberTheory.LocalField.CyclotomicRamification
public import PaperLib.NumberTheory.LocalField.PrincipalLogarithm

import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Bare Ring-Isomorphism Valuative Rigidity for Mixed-Characteristic Local Fields

This module formalizes bare ring-isomorphism rigidity for mixed-characteristic local fields
(`arXiv:2601.18187v1`, Section 3.1 (`main.tex` line 217), where $F_v \cong \mathbb{Q}_p(\zeta_p)$)
using standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`): any bare ring
isomorphism `e : K ≃+* L` between mixed-characteristic local fields of the same residue
characteristic `p` preserves integer rings (`e x ∈ 𝒪[L] ↔ x ∈ 𝒪[K]`), preserves and reflects
`≤ᵥ`, is continuous (hence a homeomorphism), commutes everywhere with `NormedSpace.log`,
intertwines `padicToLocalField`, and transports `IsCyclotomicExtension {p} ℚ_[p]`.

## Main declarations

* `Papers.arxiv_2601_18187.ringEquiv_mem_integerRing_iff`: algebraic characterization of `𝒪[K]`
  via `y ^ q = 1 + p * x ^ q` for primes `q > max(p, e(K / ℚ_p), e(L / ℚ_p))`, yielding
  `e x ∈ 𝒪[L] ↔ x ∈ 𝒪[K]`.
* `Papers.arxiv_2601_18187.ringEquiv_vle_iff`: preservation and reflection of `≤ᵥ`.
* `Papers.arxiv_2601_18187.ringEquiv_continuous`: automatic continuity of `e : K ≃+* L`.
* `Papers.arxiv_2601_18187.ringEquiv_map_log`: `e (NormedSpace.log x) = NormedSpace.log (e x)`.
* `Papers.arxiv_2601_18187.ringEquiv_padicToLocalField`: intertwining of `padicToLocalField`.
* `Papers.arxiv_2601_18187.isCyclotomicExtension_of_ringEquiv`: transport of
  `IsCyclotomicExtension {p} ℚ_[p]` across `e : K ≃+* L`.
-/

public section

namespace Papers.arxiv_2601_18187

open Filter Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField NormedSpace TauCeti
open scoped WithZero

private lemma mem_integerRing_iff_exists_pow_eq_one_add_prime_mul_pow
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p] {q : ℕ} (hq : q.Prime) (hqp : p < q)
    (hqe : absoluteRamificationIndex K p < q) (x : K) :
    x ∈ 𝒪[K] ↔ ∃ y : K, y ^ q = 1 + (p : K) * x ^ q := by
  have := FinitePadicExtension.charZero K p
  let _ : CharP 𝓀[K] p := charP_residueField K p
  have hqu : IsUnit (q : 𝒪[K]) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, Ne,
      CharP.cast_eq_zero_iff 𝓀[K] p q]
    exact fun h ↦ absurd ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp h) hqp.ne
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · let x₀ : 𝒪[K] := ⟨x, hx⟩
    have h1px_res : residue 𝒪[K] (1 + (p : 𝒪[K]) * x₀ ^ q) = 1 := by
      have hp_res : residue 𝒪[K] (p : 𝒪[K]) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr (residuePrime_mem_maximalIdeal K p)
      rw [map_add, map_one, map_mul, hp_res, zero_mul, add_zero]
    have h1px_unit : IsUnit (1 + (p : 𝒪[K]) * x₀ ^ q) :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [h1px_res]; exact one_ne_zero)
    let u : Kˣ := Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) h1px_unit.unit
    have hu : u ∈ unitFiltration K 1 :=
      (mem_unitFiltration_one_iff_residue_eq_one _).mpr (by simp [IsUnit.unit_spec, h1px_res])
    obtain ⟨w, hw⟩ :=
      (powMonoidHom_unitFiltration_succ_bijective_of_isUnit (K := K) hqu 0).2 ⟨u, hu⟩
    refine ⟨((w : Kˣ) : K), ?_⟩
    have hwK : ((w : Kˣ) : K) ^ q = (u : K) :=
      congrArg (fun t : unitFiltration K 1 ↦ ((t : Kˣ) : K)) hw
    simpa [u, IsUnit.unit_spec, x₀] using hwK
  · by_contra hx
    have hx_ne : x ≠ 0 := by rintro rfl; exact hx (zero_mem 𝒪[K])
    have hx_val : 1 < valuation K x := by
      simpa only [Valuation.mem_integer_iff, not_le] using hx
    have hxinv_lt : valuation K x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hx_val
    let z₀ : 𝒪[K] := ⟨x⁻¹, (Valuation.mem_integer_iff _ _).mpr hxinv_lt.le⟩
    have hz₀_ne : z₀ ≠ 0 := fun h ↦ inv_ne_zero hx_ne (congrArg Subtype.val h)
    have hz₀_not_unit : ¬ IsUnit z₀ := by
      rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
      exact hxinv_lt
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    obtain ⟨k, u₁, hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz₀_ne hπ
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exfalso
        rw [pow_zero, mul_one] at hk
        exact hz₀_not_unit (hk ▸ u₁.isUnit)
      · exact hk_pos
    have hp₀_ne : (p : 𝒪[K]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    obtain ⟨mp, up, hmp⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp₀_ne hπ
    have hγ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
    have hγ0 : 0 < valuation K (π : K) := Valuation.integer.v_irreducible_pos hπ
    have hmp_eq : mp = absoluteRamificationIndex K p := by
      have h1 : valuation K (p : K) = valuation K (π : K) ^ mp := by
        have hup : valuation K ((up : 𝒪[K]) : K) = 1 :=
          (Valuation.integer.integers (valuation K)).valuation_unit up
        have hcoe : (p : K) = ((up : 𝒪[K]) : K) * (π : K) ^ mp := by
          simpa using congrArg (Subtype.val : 𝒪[K] → K) hmp
        rw [hcoe, map_mul, map_pow, hup, one_mul]
      have h2 : valuation K (p : K) = valuation K (π : K) ^ absoluteRamificationIndex K p := by
        simpa [Nat.padicValNat_def] using
          valuation_natCast_eq_pow_mul_padicValNat (p := p) hπ (Fact.out : p.Prime).ne_zero
      exact (pow_right_strictAnti₀ hγ0 hγ1).injective (h1.symm.trans h2)
    have hwq_eq : (y * x⁻¹) ^ q = ((z₀ ^ q + (p : 𝒪[K]) : 𝒪[K]) : K) := by
      rw [mul_pow, hy, add_mul, one_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx_ne, one_pow,
        mul_one]
      push_cast [z₀]
      ring
    have hw_int : y * x⁻¹ ∈ 𝒪[K] := by
      rw [Valuation.mem_integer_iff]
      by_contra hlt
      rw [not_le] at hlt
      have hq_gt : 1 < valuation K ((y * x⁻¹) ^ q) := by
        rw [map_pow]
        exact one_lt_pow₀ hlt hq.ne_zero
      rw [hwq_eq] at hq_gt
      exact hq_gt.not_ge ((Valuation.mem_integer_iff _ _).mp (z₀ ^ q + (p : 𝒪[K])).2)
    let w₀ : 𝒪[K] := ⟨y * x⁻¹, hw_int⟩
    have hw₀_eq : w₀ ^ q = z₀ ^ q + (p : 𝒪[K]) := Subtype.ext (by simpa [w₀] using hwq_eq)
    have hkq_gt : mp < k * q := by nlinarith
    let u_rhs : 𝒪[K] := (up : 𝒪[K]) + (u₁ : 𝒪[K]) ^ q * π ^ (k * q - mp)
    have hurhs_unit : IsUnit u_rhs := by
      have hpow_res : residue 𝒪[K] (π ^ (k * q - mp)) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr
          (Ideal.pow_le_self (by omega)
            (Ideal.pow_mem_pow ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit)
              (k * q - mp)))
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, map_mul, hpow_res, mul_zero,
        add_zero]
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr up.isUnit
    have hw₀_fac : w₀ ^ q = π ^ mp * u_rhs := by
      rw [hw₀_eq, hk, hmp, mul_pow, ← pow_mul,
        show π ^ (k * q) = π ^ mp * π ^ (k * q - mp) from by
          rw [← pow_add, Nat.add_sub_cancel' hkq_gt.le]]
      dsimp only [u_rhs]
      ring
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ by
      rw [h, zero_pow hq.ne_zero] at hw₀_fac
      have h0 : (π : 𝒪[K]) ^ mp = 0 := hurhs_unit.mul_left_eq_zero.mp hw₀_fac.symm
      exact pow_ne_zero mp hπ.ne_zero h0
    obtain ⟨m, uw, hm⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hw₀_ne hπ
    have hval_l : valuation K ((w₀ ^ q : 𝒪[K]) : K) = valuation K (π : K) ^ (q * m) := by
      have huw : valuation K ((uw : 𝒪[K]) : K) = 1 :=
        (Valuation.integer.integers (valuation K)).valuation_unit uw
      have hcoe : ((w₀ ^ q : 𝒪[K]) : K) = ((uw : 𝒪[K]) : K) ^ q * (π : K) ^ (q * m) := by
        rw [hm, mul_pow, ← pow_mul, mul_comm m q]
        push_cast
        rfl
      rw [hcoe, map_mul, map_pow, map_pow, huw, one_pow, one_mul]
    have hval_r : valuation K ((w₀ ^ q : 𝒪[K]) : K) = valuation K (π : K) ^ mp := by
      have hur : valuation K (u_rhs : K) = 1 :=
        (Valuation.integer.integers (valuation K)).valuation_unit hurhs_unit.unit
      have hcoe : ((w₀ ^ q : 𝒪[K]) : K) = (π : K) ^ mp * (u_rhs : K) := by
        simpa using congrArg (Subtype.val : 𝒪[K] → K) hw₀_fac
      rw [hcoe, map_mul, map_pow, hur, mul_one]
    have hqm : q * m = mp := (pow_right_strictAnti₀ hγ0 hγ1).injective (hval_l.symm.trans hval_r)
    have hmp_pos : 0 < mp := hmp_eq ▸ absoluteRamificationIndex_pos K p
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp at hqm; omega
      · exact hm_pos
    have : q ≤ mp := by rw [← hqm]; exact Nat.le_mul_of_pos_right q hm_pos
    omega

/-- **Valuative rigidity of bare ring isomorphisms:** any ring isomorphism `e : K ≃+* L`
between mixed-characteristic local fields of the same residue characteristic `p` sends `𝒪[K]`
onto `𝒪[L]`. -/
theorem ringEquiv_mem_integerRing_iff {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FinitePadicExtension K p] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [FinitePadicExtension L p] (e : K ≃+* L) (x : K) :
    e x ∈ 𝒪[L] ↔ x ∈ 𝒪[K] := by
  obtain ⟨q, hq_gt, hq⟩ :=
    Nat.exists_infinite_primes (max p (max (absoluteRamificationIndex K p)
      (absoluteRamificationIndex L p)) + 1)
  have hqp : p < q := by omega
  have hqK : absoluteRamificationIndex K p < q := by omega
  have hqL : absoluteRamificationIndex L p < q := by omega
  rw [mem_integerRing_iff_exists_pow_eq_one_add_prime_mul_pow hq hqp hqK,
    mem_integerRing_iff_exists_pow_eq_one_add_prime_mul_pow hq hqp hqL]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, e.injective ?_⟩
    simp [hy]
  · rintro ⟨y, hy⟩
    refine ⟨e y, ?_⟩
    have := congrArg e hy
    simpa using this

/-- Any bare ring isomorphism `e : K ≃+* L` between mixed-characteristic local fields of residue
characteristic `p` preserves and reflects the valuative relation `≤ᵥ`. -/
theorem ringEquiv_vle_iff {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FinitePadicExtension K p] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [FinitePadicExtension L p] (e : K ≃+* L) (x y : K) :
    e x ≤ᵥ e y ↔ x ≤ᵥ y := by
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, vle_zero_iff, vle_zero_iff]
    exact e.injective.eq_iff' (map_zero e)
  · have hey : e y ≠ 0 := fun h ↦ hy (e.injective (h.trans (map_zero e).symm))
    have hLy : 0 < valuation L (e y) := zero_lt_iff.mpr ((valuation L).ne_zero_iff.mpr hey)
    have hKy : 0 < valuation K y := zero_lt_iff.mpr ((valuation K).ne_zero_iff.mpr hy)
    rw [(valuation L).vle_iff_le, (valuation K).vle_iff_le, ← div_le_one₀ hLy,
      ← div_le_one₀ hKy, ← map_div₀, ← map_div₀, ← map_div₀,
      ← Valuation.mem_integer_iff, ← Valuation.mem_integer_iff]
    exact ringEquiv_mem_integerRing_iff (p := p) e (x / y)

/-- Any bare ring isomorphism `e : K ≃+* L` between mixed-characteristic local fields of residue
characteristic `p` is continuous (hence a homeomorphism). -/
theorem ringEquiv_continuous {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FinitePadicExtension K p] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [FinitePadicExtension L p] (e : K ≃+* L) :
    Continuous e := by
  refine continuous_of_continuousAt_zero e ?_
  rw [ContinuousAt, map_zero]
  refine ((IsValuativeTopology.hasBasis_nhds_zero K).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds_zero L)).mpr fun γ _ ↦ ?_
  obtain ⟨y, hy⟩ := valuation_surjective (K := L) γ.val
  have hy0 : y ≠ 0 := fun h0 ↦ γ.ne_zero (by simpa [h0] using hy.symm)
  obtain ⟨x, hx⟩ := e.surjective y
  have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by rw [← hx, h0, map_zero])
  refine ⟨Units.mk0 (valuation K x) (by simpa using hx0), trivial, fun z hz ↦ ?_⟩
  have hzv : valuation L (e z) < valuation L (e x) := by
    rw [← not_le, ← (valuation L).vle_iff_le, ringEquiv_vle_iff (p := p) e x z,
      (valuation K).vle_iff_le, not_le]
    exact hz
  rw [hx] at hzv
  exact hzv.trans_eq hy

/-- Any bare ring isomorphism `e : K ≃+* L` between mixed-characteristic local fields of residue
characteristic `p` commutes everywhere with `NormedSpace.log`. -/
theorem ringEquiv_map_log {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FinitePadicExtension K p] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [FinitePadicExtension L p] (e : K ≃+* L) (x : K) :
    e (NormedSpace.log x) = NormedSpace.log (e x) :=
  RingEquiv.map_log_of_continuous e (ringEquiv_continuous (p := p) e)
    (ringEquiv_continuous (p := p) e.symm) x

/-- Any bare ring isomorphism `e : K ≃+* L` between characteristic-zero local fields of residue
characteristic `p` intertwines the canonical embeddings `padicToLocalField`. -/
theorem ringEquiv_padicToLocalField {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharP 𝓀[K] p]
    [CharZero K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [CharP 𝓀[L] p] [CharZero L] (e : K ≃+* L) :
    e.toRingHom.comp (padicToLocalField K p) = padicToLocalField L p := by
  let _ : FinitePadicExtension K p := finitePadicExtensionOfCharZero K p
  let _ : FinitePadicExtension L p := finitePadicExtensionOfCharZero L p
  refine eq_padicToLocalField_of_mapsTo_integerRing L p _ fun z ↦ ?_
  rw [RingHom.comp_apply, padicToLocalField_coe]
  change e ((padicIntToIntegerRing K p z : 𝒪[K]) : K) ∈ 𝒪[L]
  rw [ringEquiv_mem_integerRing_iff (p := p)]
  exact (padicIntToIntegerRing K p z).2

/-- A bare ring isomorphism `e : K ≃+* L` from a characteristic-zero local field `K` of residue
characteristic `p` onto a local field `L` carrying `IsCyclotomicExtension {p} ℚ_[p] L` induces
`IsCyclotomicExtension {p} ℚ_[p] K` for the canonical `finitePadicExtensionOfCharZero K p`
algebra structure. -/
theorem isCyclotomicExtension_of_ringEquiv {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharP 𝓀[K] p]
    [CharZero K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] [IsCyclotomicExtension {p} ℚ_[p] L]
    (e : K ≃+* L) :
    let _ : FinitePadicExtension K p := finitePadicExtensionOfCharZero K p
    IsCyclotomicExtension {p} ℚ_[p] K := by
  let extK : FinitePadicExtension K p := finitePadicExtensionOfCharZero K p
  let _ : FinitePadicExtension K p := extK
  let _ : FinitePadicExtension L p := cyclotomicPrimeFinitePadicExtension p L
  let _ : CharP 𝓀[L] p := charP_residueField L p
  let _ : CharZero L := FinitePadicExtension.charZero L p
  have hcomp : e.toRingHom.comp (algebraMap ℚ_[p] K) = algebraMap ℚ_[p] L := by
    rw [algebraMap_eq_padicToLocalField K p, algebraMap_eq_padicToLocalField L p]
    exact ringEquiv_padicToLocalField e
  let eAlg : K ≃ₐ[ℚ_[p]] L :=
    { e with commutes' := fun q ↦ DFunLike.congr_fun hcomp q }
  exact IsCyclotomicExtension.equiv {p} ℚ_[p] L eAlg.symm

end Papers.arxiv_2601_18187
