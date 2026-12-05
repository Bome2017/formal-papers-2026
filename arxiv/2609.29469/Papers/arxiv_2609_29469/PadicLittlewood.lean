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

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2609_29469.ApproxBounds
public import Papers.arxiv_2609_29469.CongruenceSubgroups
public import Papers.arxiv_2609_29469.RealBasis

import Papers.arxiv_2609_29469.Balance

/-!
# Congruence Subgroup Divisibility and the p-adic Littlewood Theorem

Formalization of Section 4 and Theorem `thm.Padic` from Dhanda, Flynn, and Haynes,
*A geometric proof of Peck's theorem* (`arXiv:2609.29469`). Running the Minkowski balancing lemma
inside the principal congruence subgroup `U_m ≤ Z_Λˣ` forces the simultaneous approximation
denominator `q = Tr(α₁* u)` to be divisible by `m`, yielding infinitely many solutions in every
arithmetic progression and the quantitative `p`-adic Littlewood bound with logarithmic exponent
`1 / rank K`.

## Main declarations

* `Papers.arxiv_2609_29469.congSubgroup_dvd_approxDen`,
  `Papers.arxiv_2609_29469.congSubgroup_dvd_natAbs_approxDen`: divisibility of `approxDen` (and
  its absolute value) by `m` when `u ∈ U_m`.
* `Papers.arxiv_2609_29469.padic_littlewood_key`: uniform simultaneous Diophantine approximation
  in the arithmetic progression `m ∣ n` with logarithmic savings `(I_m / log T)^{1/(d - 1)}`.
* `Papers.arxiv_2609_29469.padic_littlewood_arithmetic_progression`: infinitude of positive
  integers `n` divisible by `m` satisfying `n^{1/d} max_i ‖n α_i‖ ≤ C`, uniformly in `m ≥ 1`.
* `Papers.arxiv_2609_29469.padic_littlewood_liminf`:
  `liminf_{n → ∞} n^{1/d} (log n)^{1 / rank K} |n|_p max_i ‖n α_i‖ < ∞` for every prime `p`.
* `Papers.arxiv_2609_29469.padic_littlewood_eq_zero`:
  `liminf_{n → ∞} n^{1/d} |n|_p max_i ‖n α_i‖ = 0` for every prime `p`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 4, `\eqref{eqn.Divisible}` (lines 331–334):
  `congSubgroup_dvd_approxDen`, `congSubgroup_dvd_natAbs_approxDen`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 4, `\eqref{eqn.PadicKey}` (lines 336–343):
  `padic_littlewood_key`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 1, `\eqref{eqn.Padic1}`
  and Section 4 (lines 91–94, 344): `padic_littlewood_arithmetic_progression`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 1, `\eqref{eqn.Padic2}`
  and Section 4 (lines 95–100, 346–354): `padic_littlewood_liminf`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 1 (line 101): `padic_littlewood_eq_zero`.

## Formalization Notes

None.
-/

public section

open Module NumberField

namespace Papers.arxiv_2609_29469

/-- **Equation `\eqref{eqn.Divisible}`**: if `u ∈ U_m = congSubgroup (basisLattice b) m` and
`b 0 = 1`, then `m` divides the approximation denominator `approxDen hdim b hd u` in `ℤ`. -/
theorem congSubgroup_dvd_approxDen {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    (b : Module.Basis (Fin (d + 1)) ℚ K) (hb0 : b 0 = 1)
    {m : ℕ} {u : (multiplierRing (basisLattice b))ˣ}
    (hu : u ∈ congSubgroup (basisLattice b) m) :
    (m : ℤ) ∣ approxDen hdim b hd u := by
  obtain ⟨γ, hγ⟩ := mem_congSubgroup.mp hu
  let α₁star : K := b.traceDual (⟨0, hd⟩ : Fin d).succ
  have hu_coe : (u : K) = 1 + (m : K) * ((γ : 𝓞 K) : K) := by
    rw [multiplierRing_unit_coe_def, hγ]
    simp only [Subring.coe_add, Subring.coe_one, Subring.coe_natCast, Subring.coe_mul,
      map_add, map_one, map_natCast, map_mul]
  have hα₁star_mem : α₁star ∈ Submodule.traceDual ℤ ℚ (basisLattice b) := by
    rw [traceDual_basisLattice]
    exact Submodule.subset_span ⟨(⟨0, hd⟩ : Fin d).succ, rfl⟩
  have hγα₁star_mem : ((γ : 𝓞 K) : K) * α₁star ∈ Submodule.traceDual ℤ ℚ (basisLattice b) :=
    mul_mem_traceDual_of_mem_multiplierRing γ.2 hα₁star_mem
  obtain ⟨q₀, p₀, hqp₀⟩ := (mem_traceDual_basisLattice_iff_exists_coords b _).mp hγα₁star_mem
  have htr_γ : Algebra.trace ℚ K (((γ : 𝓞 K) : K) * α₁star) = q₀ := by
    have h0 : Algebra.trace ℚ K (b 0 * (((γ : 𝓞 K) : K) * α₁star)) = q₀ := by
      rw [hqp₀, mul_add, Finset.mul_sum, map_add, map_sum, mul_smul_comm, map_zsmul,
        Module.Basis.trace_mul_traceDual]
      have hsum0 : ∑ i : Fin d, Algebra.trace ℚ K (b 0 * (p₀ i • b.traceDual i.succ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [mul_smul_comm, map_zsmul, Module.Basis.trace_mul_traceDual]
          simp [(Fin.succ_ne_zero i).symm]
      rw [hsum0, add_zero]
      simp
    simpa [hb0] using h0
  have htr_1 : Algebra.trace ℚ K α₁star = 0 := by
    have h0 : Algebra.trace ℚ K (b 0 * α₁star) = 0 := by
      dsimp [α₁star]
      rw [Module.Basis.trace_mul_traceDual]
      simp
    simpa [hb0] using h0
  have hq : (approxDen hdim b hd u : ℚ) = ((m : ℤ) * q₀ : ℤ) := by
    rw [approxDen_eq_trace hdim hb0 hd u, hu_coe, add_mul, one_mul, map_add, htr_1, zero_add,
      mul_assoc,
      show (m : K) * (((γ : 𝓞 K) : K) * α₁star) = (m : ℚ) • (((γ : 𝓞 K) : K) * α₁star) by
        rw [Algebra.smul_def, map_natCast],
      map_smul, htr_γ, smul_eq_mul]
    push_cast
    ring
  exact ⟨q₀, Int.cast_injective hq⟩

/-- **Equation `\eqref{eqn.Divisible}` (natural-number form)**: if `u ∈ U_m` and `b 0 = 1`, then
`m` divides `(approxDen hdim b hd u).natAbs` in `ℕ`. -/
theorem congSubgroup_dvd_natAbs_approxDen {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    (b : Module.Basis (Fin (d + 1)) ℚ K) (hb0 : b 0 = 1)
    {m : ℕ} {u : (multiplierRing (basisLattice b))ˣ}
    (hu : u ∈ congSubgroup (basisLattice b) m) :
    m ∣ (approxDen hdim b hd u).natAbs :=
  Int.natCast_dvd.mp (congSubgroup_dvd_approxDen hd hdim b hb0 hu)

private lemma distInt_of_balanced_cong_unit {d : ℕ} (hd : 2 ≤ d)
    {K : IntermediateField ℚ ℝ} [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    {b : Module.Basis (Fin (d + 1)) ℚ K} (hb0 : b 0 = 1) {α : Fin d → ℝ}
    (hsucc : ∀ i : Fin d, (b i.succ : ℝ) = α i) {C' M c₂ T ratio : ℝ}
    (hC' : 0 < C') (hM : 0 < M) (hc₂ : 0 < c₂) (hratio : 0 ≤ ratio) {m : ℕ}
    {u : (multiplierRing (basisLattice b))ˣ}
    (huU : u ∈ congSubgroup (basisLattice b) m) (hu_gt1 : (1 : ℝ) < (u : K))
    (hu_le_T' : ((u : K) : ℝ) ≤ T / C')
    (hε_bound :
      ‖(unitDeviation hdim u : Fin d → ℂ)‖ ≤
        c₂ * (2 * ratio) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
    (hMε : M * ‖(unitDeviation hdim u : Fin d → ℂ)‖ < 1)
    (hq_le : |(approxDen hdim b (by omega) u : ℝ)| ≤ C' * ((u : K) : ℝ))
    (herr0 :
      |(approxNum hdim b (by omega) u ⟨0, by omega⟩ : ℝ) -
          (approxDen hdim b (by omega) u : ℝ) * (b (⟨0, by omega⟩ : Fin d).succ : ℝ) -
          ((u : K) : ℝ) ^ (-(1 : ℝ) / d)| ≤
        M * ‖(unitDeviation hdim u : Fin d → ℂ)‖ *
          ((u : K) : ℝ) ^ (-(1 : ℝ) / d))
    (herr_tail :
      ∀ i : Fin d, i ≠ ⟨0, by omega⟩ →
        |(approxNum hdim b (by omega) u i : ℝ) -
            (approxDen hdim b (by omega) u : ℝ) * (b i.succ : ℝ)| ≤
          M * ‖(unitDeviation hdim u : Fin d → ℂ)‖ *
            ((u : K) : ℝ) ^ (-(1 : ℝ) / d)) :
    ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ (n : ℝ) ≤ T ∧
      Real.distInt ((n : ℝ) * α ⟨0, by omega⟩) ≤
        2 * C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d) ∧
      ∀ i : Fin d, i ≠ ⟨0, by omega⟩ →
        Real.distInt ((n : ℝ) * α i) ≤
          (M * c₂ * (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) * C' ^ ((1 : ℝ) / d)) *
            (n : ℝ) ^ (-(1 : ℝ) / d) * ratio ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
  have hd0 : 0 < d := by omega
  let εvec := unitDeviation hdim u
  have hq_ne : approxDen hdim b hd0 u ≠ 0 := by
    refine approx_den_ne_zero hdim hu_gt1 fun i hi ↦ ?_
    have hrpow_le : ((u : K) : ℝ) ^ (-(1 : ℝ) / d) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hu_gt1.le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))
    calc |(approxNum hdim b hd0 u i : ℝ) - (approxDen hdim b hd0 u : ℝ) * (b i.succ : ℝ)|
        ≤ M * ‖(εvec : Fin d → ℂ)‖ * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := herr_tail i hi
      _ ≤ M * ‖(εvec : Fin d → ℂ)‖ * 1 :=
          mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hM.le (norm_nonneg _))
      _ < 1 := by linarith
  obtain ⟨hn_pos, hn_abs, hdist⟩ :=
    distInt_mul_natAbs_le hq_ne (approxNum hdim b hd0 u) α
  let n : ℕ := (approxDen hdim b hd0 u).natAbs
  have hm_dvd_n : m ∣ n := congSubgroup_dvd_natAbs_approxDen hd0 hdim b hb0 huU
  have hn_le_T : (n : ℝ) ≤ T := by
    calc (n : ℝ)
        = |(approxDen hdim b hd0 u : ℝ)| := hn_abs
      _ ≤ C' * ((u : K) : ℝ) := hq_le
      _ ≤ C' * (T / C') := mul_le_mul_of_nonneg_left hu_le_T' hC'.le
      _ = T := mul_div_cancel₀ _ hC'.ne'
  have hu_rpow_le :
      ((u : K) : ℝ) ^ (-(1 : ℝ) / d) ≤ C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d) := by
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hdiv_le_u : (n : ℝ) / C' ≤ ((u : K) : ℝ) := by
      rw [div_le_iff₀ hC', mul_comm]
      exact hn_abs ▸ hq_le
    have hstep :
        ((u : K) : ℝ) ^ (-(1 : ℝ) / d) ≤ ((n : ℝ) / C') ^ (-(1 : ℝ) / d) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hn_posR hC') hdiv_le_u
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))
    have heq :
        ((n : ℝ) / C') ^ (-(1 : ℝ) / d) = C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d) := by
      rw [neg_div, Real.rpow_neg (div_pos hn_posR hC').le,
        Real.div_rpow hn_posR.le hC'.le, inv_div, div_eq_mul_inv,
        ← Real.rpow_neg hn_posR.le]
    exact hstep.trans_eq heq
  have hrpow_u_pos : 0 < ((u : K) : ℝ) ^ (-(1 : ℝ) / d) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hu_gt1) _
  refine ⟨n, hn_pos, hm_dvd_n, hn_le_T, ?_, fun i hi ↦ ?_⟩
  · have herr0' :
        |(approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
            (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩| ≤
          (1 + M * ‖(εvec : Fin d → ℂ)‖) * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by
      have hsplit :
          (approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
              (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩ =
            ((approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
                (approxDen hdim b hd0 u : ℝ) * (b (⟨0, hd0⟩ : Fin d).succ : ℝ) -
                ((u : K) : ℝ) ^ (-(1 : ℝ) / d)) +
              ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by
        rw [hsucc ⟨0, hd0⟩]; ring
      rw [hsplit]
      calc |((approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
              (approxDen hdim b hd0 u : ℝ) * (b (⟨0, hd0⟩ : Fin d).succ : ℝ) -
              ((u : K) : ℝ) ^ (-(1 : ℝ) / d)) + ((u : K) : ℝ) ^ (-(1 : ℝ) / d)|
          ≤ |(approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
              (approxDen hdim b hd0 u : ℝ) * (b (⟨0, hd0⟩ : Fin d).succ : ℝ) -
              ((u : K) : ℝ) ^ (-(1 : ℝ) / d)| + |((u : K) : ℝ) ^ (-(1 : ℝ) / d)| :=
            abs_add_le _ _
        _ ≤ M * ‖(εvec : Fin d → ℂ)‖ * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) +
              ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by
            rw [abs_of_pos hrpow_u_pos]
            exact add_le_add herr0 le_rfl
        _ = (1 + M * ‖(εvec : Fin d → ℂ)‖) * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by ring
    calc Real.distInt ((n : ℝ) * α ⟨0, by omega⟩)
        ≤ |(approxNum hdim b hd0 u ⟨0, hd0⟩ : ℝ) -
            (approxDen hdim b hd0 u : ℝ) * α ⟨0, hd0⟩| := hdist ⟨0, hd0⟩
      _ ≤ (1 + M * ‖(εvec : Fin d → ℂ)‖) * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := herr0'
      _ ≤ 2 * (C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d)) := by
          refine mul_le_mul (by linarith) hu_rpow_le hrpow_u_pos.le (by positivity)
      _ = 2 * C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d) := by ring
  · have htail_i :
        |(approxNum hdim b hd0 u i : ℝ) - (approxDen hdim b hd0 u : ℝ) * α i| ≤
          M * ‖(εvec : Fin d → ℂ)‖ * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := by
      simpa [hsucc i] using herr_tail i hi
    have h2ratio_split :
        (2 * ratio) ^ ((1 : ℝ) / ((d : ℝ) - 1)) =
          (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) * ratio ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
      Real.mul_rpow (by positivity) hratio
    calc Real.distInt ((n : ℝ) * α i)
        ≤ |(approxNum hdim b hd0 u i : ℝ) - (approxDen hdim b hd0 u : ℝ) * α i| := hdist i
      _ ≤ M * ‖(εvec : Fin d → ℂ)‖ * ((u : K) : ℝ) ^ (-(1 : ℝ) / d) := htail_i
      _ ≤ M * (c₂ * (2 * ratio) ^ ((1 : ℝ) / ((d : ℝ) - 1))) *
            (C' ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hε_bound hM.le) hu_rpow_le
            hrpow_u_pos.le (by positivity)
      _ = (M * c₂ * (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) * C' ^ ((1 : ℝ) / d)) *
            (n : ℝ) ^ (-(1 : ℝ) / d) * ratio ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
          rw [h2ratio_split]; ring

/-- **Equation `\eqref{eqn.PadicKey}`**: for a real number field basis `1, α₀, ..., α_{d-1}`
with `d ≥ 2`, there exist constants `c₁, C > 0` independent of `m` such that whenever `m ≥ 1`
and `c₁ * I_m ≤ log T`, there is a positive integer `n ≤ T` divisible by `m` satisfying
`‖n α₀‖ ≤ C n^{-1/d}` and `‖n α_i‖ ≤ C n^{-1/d} (I_m / log T)^{1/(d - 1)}` for `i ≠ 0`. -/
theorem padic_littlewood_key {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : IsRealNumberFieldBasis α) :
    ∃ c₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (m : ℕ), 0 < m → ∀ {T : ℝ}, 0 < T →
      c₁ * ((congSubgroup (basisLattice hα.basis) m).index : ℝ) ≤ Real.log T →
      ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ (n : ℝ) ≤ T ∧
        Real.distInt ((n : ℝ) * α ⟨0, by omega⟩) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) ∧
        ∀ i : Fin d, i ≠ ⟨0, by omega⟩ →
          Real.distInt ((n : ℝ) * α i) ≤
            C * (n : ℝ) ^ (-(1 : ℝ) / d) *
              (((congSubgroup (basisLattice hα.basis) m).index : ℝ) / Real.log T) ^
                ((1 : ℝ) / ((d : ℝ) - 1)) := by
  let K := IntermediateField.adjoin ℚ (Set.range α)
  have : NumberField K := hα.numberField
  let b := hα.basis
  have hb0 : b 0 = 1 := hα.basis_zero
  have hdim : Module.finrank ℚ K = d + 1 := hα.finrank_eq
  let Λ := basisLattice b
  have hd0 : 0 < d := by omega
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨c₀, hc₀, c₂, hc₂, hbal⟩ := exists_balanced_unit_subgroup hd hdim Λ
  obtain ⟨C', hC'2, M, hM, happ⟩ := approx_den_and_error_bounds hdim b hb0 hd0
  have hC'_pos : (0 : ℝ) < C' := by linarith
  have hlogC'_pos : (0 : ℝ) < Real.log C' := Real.log_pos (by linarith)
  let δ : ℝ := min 1 (1 / (2 * M))
  have hδ_pos : 0 < δ := by positivity
  let c₁ : ℝ := max (max (2 * c₀) (2 * Real.log C')) (2 * (c₂ / δ) ^ (d - 1))
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity)
    ((le_max_left _ _).trans (le_max_left _ _))
  let C : ℝ := max (2 * C' ^ ((1 : ℝ) / d))
    (M * c₂ * (2 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) * C' ^ ((1 : ℝ) / d))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c₁, hc₁_pos, C, hC_pos, fun m hm T hT hTlog ↦ ?_⟩
  let U := congSubgroup Λ m
  have hfinU : U.FiniteIndex := finiteIndex_congSubgroup Λ hm
  have hI_ge1 : (1 : ℝ) ≤ (U.index : ℝ) := by exact_mod_cast Subgroup.index_pos (H := U)
  have hI_pos : (0 : ℝ) < (U.index : ℝ) := by linarith
  have hlogT_ge_c1 : c₁ ≤ Real.log T := by
    calc c₁ = c₁ * 1 := (mul_one c₁).symm
      _ ≤ c₁ * (U.index : ℝ) := mul_le_mul_of_nonneg_left hI_ge1 hc₁_pos.le
      _ ≤ Real.log T := hTlog
  have h2logC' : 2 * Real.log C' ≤ Real.log T :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hlogT_ge_c1
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (by positivity) h2logC'
  have hT'_pos : 0 < T / C' := div_pos hT hC'_pos
  have hlogT'_ge_half : (1 / 2 : ℝ) * Real.log T ≤ Real.log (T / C') := by
    rw [Real.log_div hT.ne' hC'_pos.ne']
    linarith
  have hlogT'_pos : 0 < Real.log (T / C') := lt_of_lt_of_le (by positivity) hlogT'_ge_half
  have h2c0 : 2 * c₀ ≤ c₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hc0_T' : c₀ * (U.index : ℝ) ≤ Real.log (T / C') := by
    calc c₀ * (U.index : ℝ)
        = (1 / 2 : ℝ) * ((2 * c₀) * (U.index : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * (c₁ * (U.index : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2c0 hI_pos.le) (by positivity)
      _ ≤ (1 / 2 : ℝ) * Real.log T := mul_le_mul_of_nonneg_left hTlog (by positivity)
      _ ≤ Real.log (T / C') := hlogT'_ge_half
  obtain ⟨u, huU, hu_gt1, hu_le_T', hu_est⟩ := hbal U hT'_pos hc0_T'
  let εvec := unitDeviation hdim u
  let ratio : ℝ := (U.index : ℝ) / Real.log T
  have hratio_pos : 0 < ratio := div_pos hI_pos hlogT_pos
  have hdiv_T' : (U.index : ℝ) / Real.log (T / C') ≤ 2 * ratio := by
    rw [div_le_iff₀ hlogT'_pos]
    calc (U.index : ℝ)
        = (2 * ratio) * ((1 / 2 : ℝ) * Real.log T) := by
          dsimp [ratio]; field_simp [hlogT_pos.ne']
      _ ≤ (2 * ratio) * Real.log (T / C') :=
          mul_le_mul_of_nonneg_left hlogT'_ge_half (by positivity)
  have hratio_le : 2 * ratio ≤ 2 / c₁ := by
    dsimp [ratio]
    rw [mul_div_assoc', div_le_div_iff₀ hlogT_pos hc₁_pos]
    linarith [hTlog]
  have hε_bound :
      ‖(εvec : Fin d → ℂ)‖ ≤
        c₂ * (2 * ratio) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    calc ‖(εvec : Fin d → ℂ) k‖
        ≤ c₂ * ((U.index : ℝ) / Real.log (T / C')) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
          simpa [εvec, coe_unitDeviation_apply] using hu_est k
      _ ≤ c₂ * (2 * ratio) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
          gcongr
  have hc1_bound : 2 * (c₂ / δ) ^ (d - 1) ≤ c₁ := le_max_right _ _
  have hε_le_δ : ‖(εvec : Fin d → ℂ)‖ ≤ δ := by
    have h2_c1 : 2 / c₁ ≤ (δ / c₂) ^ (d - 1) := by
      rw [div_le_iff₀ hc₁_pos]
      have hinv_pow : (c₂ / δ) ^ (d - 1) = ((δ / c₂) ^ (d - 1))⁻¹ := by
        rw [← inv_pow, inv_div]
      calc (2 : ℝ)
          = 2 * (c₂ / δ) ^ (d - 1) * (δ / c₂) ^ (d - 1) := by
            rw [hinv_pow, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
        _ ≤ c₁ * (δ / c₂) ^ (d - 1) := mul_le_mul_of_nonneg_right hc1_bound (by positivity)
        _ = (δ / c₂) ^ (d - 1) * c₁ := mul_comm _ _
    have hpow_rpow :
        ((δ / c₂) ^ (d - 1) : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) = δ / c₂ := by
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hcast,
        mul_one_div_cancel hd1_pos.ne', Real.rpow_one]
    calc ‖(εvec : Fin d → ℂ)‖
        ≤ c₂ * (2 * ratio) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := hε_bound
      _ ≤ c₂ * (2 / c₁) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by gcongr
      _ ≤ c₂ * ((δ / c₂) ^ (d - 1)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by gcongr
      _ = c₂ * (δ / c₂) := by rw [hpow_rpow]
      _ = δ := mul_div_cancel₀ _ hc₂.ne'
  have hε_le_one : ‖(εvec : Fin d → ℂ)‖ ≤ 1 := hε_le_δ.trans (min_le_left _ _)
  have hMε_lt_one : M * ‖(εvec : Fin d → ℂ)‖ < 1 := by
    have hMε_le : M * ‖(εvec : Fin d → ℂ)‖ ≤ M * (1 / (2 * M)) :=
      mul_le_mul_of_nonneg_left (hε_le_δ.trans (min_le_right _ _)) hM.le
    have hhalf : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM.ne']
    linarith
  obtain ⟨_, hq_le, herr0, herr_tail⟩ := happ u hu_gt1 hε_le_one
  obtain ⟨n, hn_pos, hm_dvd_n, hn_le_T, hn0, hn_tail⟩ :=
    distInt_of_balanced_cong_unit hd hdim hb0 (fun i ↦ hα.basis_succ i) hC'_pos hM hc₂
      hratio_pos.le huU hu_gt1 hu_le_T' hε_bound hMε_lt_one hq_le herr0 herr_tail
  refine ⟨n, hn_pos, hm_dvd_n, hn_le_T, ?_, fun i hi ↦ ?_⟩
  · exact hn0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hn_tail i hi).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

private lemma sup'_distInt_mul_le {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) {α : Fin d → ℝ}
    {C : ℝ}
    (hcoord : ∀ i : Fin d, Real.distInt ((n : ℝ) * α i) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d)) :
    (n : ℝ) ^ ((1 : ℝ) / d) *
      Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i)) ≤ C := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i))
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [hi₀]
  calc (n : ℝ) ^ ((1 : ℝ) / d) * Real.distInt ((n : ℝ) * α i₀)
      ≤ (n : ℝ) ^ ((1 : ℝ) / d) * (C * (n : ℝ) ^ (-(1 : ℝ) / d)) :=
        mul_le_mul_of_nonneg_left (hcoord i₀) (by positivity)
    _ = C * ((n : ℝ) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d)) := by ring
    _ = C := by
        rw [← Real.rpow_add hn_posR, neg_div, add_neg_cancel, Real.rpow_zero, mul_one]

/-- **Theorem (`thm.Padic`, part 1 / `\eqref{eqn.Padic1}`)**: for a real number field basis
`1, α₀, ..., α_{d-1}` with `d ≥ 2`, there exists `C > 0` such that for every `m ≥ 1`, there are
infinitely many positive integers `n` divisible by `m` with `n^{1/d} max_i ‖n α_i‖ ≤ C`. -/
theorem padic_littlewood_arithmetic_progression {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : IsRealNumberFieldBasis α) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, 0 < m →
      Set.Infinite {n : ℕ | 0 < n ∧ m ∣ n ∧
        (n : ℝ) ^ ((1 : ℝ) / d) *
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i)) ≤ C} := by
  obtain ⟨c₁, hc₁, C, hC, hkey⟩ := padic_littlewood_key hd hα
  refine ⟨C, hC, fun m hm ↦ ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro N
  let Λ := basisLattice hα.basis
  let I_m : ℝ := ((congSubgroup Λ m).index : ℝ)
  have hK : NumberField (IntermediateField.adjoin ℚ (Set.range α)) := hα.numberField
  have hfinU : (congSubgroup Λ m).FiniteIndex := finiteIndex_congSubgroup Λ hm
  have hI_pos : 0 < I_m := by
    change (0 : ℝ) < ((congSubgroup Λ m).index : ℝ)
    exact_mod_cast Subgroup.index_pos (H := congSubgroup Λ m)
  let N₁ : ℕ := max N 1
  have hS_ne : (Finset.Icc 1 N₁).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₁_ne : i₁ ≠ ⟨0, by omega⟩ := by simp [i₁, Fin.ext_iff]
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ :=
    (Finset.Icc 1 N₁).exists_min_image (fun k : ℕ ↦ Real.distInt ((k : ℝ) * α i₁)) hS_ne
  let η : ℝ := Real.distInt ((k₀ : ℝ) * α i₁)
  have hη_pos : 0 < η := by
    refine lt_of_le_of_ne (Real.distInt_nonneg _) (fun h0 ↦ ?_)
    obtain ⟨z, hz⟩ := Real.distInt_eq_zero_iff.mp h0.symm
    have hk₀_pos : 0 < k₀ := (Finset.mem_Icc.mp hk₀_mem).1
    have hk₀_ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀_pos.ne'
    have hα_rat : α i₁ = ((z / (k₀ : ℤ) : ℚ) : ℝ) := by
      push_cast
      exact eq_div_of_mul_eq hk₀_ne (by linarith)
    exact hα.irrational i₁ ⟨z / (k₀ : ℤ), hα_rat.symm⟩
  let δ : ℝ := min 1 (η / (2 * C))
  have hδ_pos : 0 < δ := by positivity
  let T : ℝ := Real.exp (max c₁ (1 / δ ^ (d - 1)) * I_m)
  have hT_pos : 0 < T := Real.exp_pos _
  have hT_log : c₁ * I_m ≤ Real.log T := by
    rw [Real.log_exp]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hI_pos.le
  obtain ⟨n, hn_pos, hm_dvd, -, hn0, hn_tail⟩ := hkey m hm hT_pos hT_log
  have hlogT_ge : (1 / δ ^ (d - 1)) * I_m ≤ Real.log T := by
    rw [Real.log_exp]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hI_pos.le
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (by positivity) hlogT_ge
  have hratio_le : I_m / Real.log T ≤ δ ^ (d - 1) := by
    rw [div_le_iff₀ hlogT_pos]
    calc I_m = δ ^ (d - 1) * ((1 / δ ^ (d - 1)) * I_m) := by
          field_simp [hδ_pos.ne']
      _ ≤ δ ^ (d - 1) * Real.log T :=
          mul_le_mul_of_nonneg_left hlogT_ge (by positivity)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hrpow_le_δ : (I_m / Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ δ := by
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    calc (I_m / Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1))
        ≤ (δ ^ (d - 1)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by gcongr
      _ = δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le, hcast,
            mul_one_div_cancel hd1_pos.ne', Real.rpow_one]
  have hrpow_le_one : (I_m / Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ 1 :=
    hrpow_le_δ.trans (min_le_left _ _)
  have hn_gt_N1 : N₁ < n := by
    by_contra! hle
    have hn_mem : n ∈ Finset.Icc 1 N₁ := Finset.mem_Icc.mpr ⟨hn_pos, hle⟩
    have hη_le : η ≤ Real.distInt ((n : ℝ) * α i₁) := hk₀_min n hn_mem
    have hn_rpow_le : (n : ℝ) ^ (-(1 : ℝ) / d) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn_pos)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))
    have hbad : η ≤ η / 2 := by
      calc η ≤ Real.distInt ((n : ℝ) * α i₁) := hη_le
        _ ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) *
              (I_m / Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := hn_tail i₁ hi₁_ne
        _ ≤ C * 1 * (η / (2 * C)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hn_rpow_le hC.le)
              (hrpow_le_δ.trans (min_le_right _ _)) (by positivity) (by positivity)
        _ = η / 2 := by field_simp [hC.ne']
    linarith
  have hsup_le :
      (n : ℝ) ^ ((1 : ℝ) / d) *
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i)) ≤ C := by
    refine sup'_distInt_mul_le (by omega) hn_pos fun i ↦ ?_
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; exact hn0
    · calc Real.distInt ((n : ℝ) * α i)
          ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) *
              (I_m / Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := hn_tail i hi
        _ ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) * 1 :=
            mul_le_mul_of_nonneg_left hrpow_le_one (by positivity)
        _ = C * (n : ℝ) ^ (-(1 : ℝ) / d) := mul_one _
  exact ⟨n, ⟨hn_pos, hm_dvd, hsup_le⟩, lt_of_le_of_lt (le_max_left _ _) hn_gt_N1⟩

private lemma padicNorm_coe_le_inv_pow {p k n : ℕ} (hp : Nat.Prime p) (hdvd : p ^ k ∣ n) :
    (padicNorm p (n : ℚ) : ℝ) ≤ ((p : ℝ) ^ k)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvdZ : (↑(p ^ k) : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
  have hpadQ : padicNorm p (n : ℚ) ≤ (p : ℚ) ^ (-k : ℤ) := by
    simpa using (padicNorm.dvd_iff_norm_le (p := p) (n := k) (z := n)).mp hdvdZ
  have hpadR : (padicNorm p (n : ℚ) : ℝ) ≤ ((p : ℚ) ^ (-k : ℤ) : ℝ) := by
    exact_mod_cast hpadQ
  refine hpadR.trans_eq ?_
  push_cast
  rw [zpow_neg, zpow_natCast]

private lemma prime_pow_index_le_real {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    (htor : NumberField.Units.torsionOrder K = 2) {p : ℕ} (hp : Nat.Prime p)
    {k : ℕ} (hk : 1 ≤ k) :
    ((congSubgroup Λ (p ^ k)).index : ℝ) ≤
      2 * (p : ℝ) ^ (d * NumberField.Units.rank K) *
        ((p : ℝ) ^ k) ^ NumberField.Units.rank K := by
  let r := NumberField.Units.rank K
  have hidx := congSubgroup_prime_pow_index_le Λ htor hp hk
  have hpow_eq : (k + (Module.finrank ℚ K - 1)) * r = d * r + k * r := by
    rw [hdim, Nat.add_sub_cancel]; ring
  have hpow_nat : p ^ ((k + (Module.finrank ℚ K - 1)) * r) = p ^ (d * r) * (p ^ k) ^ r := by
    rw [hpow_eq, pow_add, pow_mul p k r]
  change (congSubgroup Λ (p ^ k)).index ≤ 2 * p ^ ((k + (Module.finrank ℚ K - 1)) * r) at hidx
  rw [hpow_nat, ← mul_assoc] at hidx
  exact_mod_cast hidx

/-- **Theorem (`thm.Padic`, part 2 / `\eqref{eqn.Padic2}`)**: for every real number field basis
`1, α₀, ..., α_{d-1}` (`d ≥ 2`) generating `K = ℚ(α)` and every prime `p`,
`liminf_{n → ∞} n^{1/d} (log n)^{1 / rank K} |n|_p max_i ‖n α_i‖ < ∞`. -/
theorem padic_littlewood_liminf {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : IsRealNumberFieldBasis α) {p : ℕ} (hp : Nat.Prime p) :
    let K := IntermediateField.adjoin ℚ (Set.range α)
    have : NumberField K := hα.numberField
    Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal
        ((n : ℝ) ^ ((1 : ℝ) / d) *
          (Real.log (n : ℝ)) ^ ((1 : ℝ) / (NumberField.Units.rank K : ℝ)) *
          (padicNorm p (n : ℚ) : ℝ) *
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i))))
      Filter.atTop < ⊤ := by
  let K := IntermediateField.adjoin ℚ (Set.range α)
  have : NumberField K := hα.numberField
  obtain ⟨c₁, hc₁, C, hC, hkey⟩ := padic_littlewood_key hd hα
  let b := hα.basis
  let Λ := basisLattice b
  have hdim : Module.finrank ℚ K = d + 1 := hα.finrank_eq
  have hr_pos : 0 < NumberField.Units.rank K := by
    rw [units_rank_eq K]
    exact one_le_rank_places (by omega) hdim
  have hr_posR : (0 : ℝ) < (NumberField.Units.rank K : ℝ) := by exact_mod_cast hr_pos
  let r : ℕ := NumberField.Units.rank K
  let C' : ℝ := C * max 1 ((1 / c₁) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
  have hC'_pos : 0 < C' := mul_pos hC (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  let A_p : ℝ := 2 * (p : ℝ) ^ (d * r)
  have hAp_pos : 0 < A_p := by positivity
  let B : ℝ := C' * (c₁ * A_p) ^ ((1 : ℝ) / (r : ℝ))
  have hfreq :
      ∃ᶠ n : ℕ in Filter.atTop,
        ENNReal.ofReal
          ((n : ℝ) ^ ((1 : ℝ) / d) *
            (Real.log (n : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
            (padicNorm p (n : ℚ) : ℝ) *
            Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i))) ≤ ENNReal.ofReal B := by
    rw [Filter.frequently_atTop]
    intro N
    let k : ℕ := max 1 N
    have hk1 : 1 ≤ k := le_max_left _ _
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    let I_pk : ℝ := ((congSubgroup Λ (p ^ k)).index : ℝ)
    let T_k : ℝ := Real.exp (c₁ * I_pk)
    have hT_pos : 0 < T_k := Real.exp_pos _
    have hT_log : c₁ * I_pk ≤ Real.log T_k := by rw [Real.log_exp]
    obtain ⟨n, hn_pos, hpk_dvd, hn_le_T, hn0, hn_tail⟩ := hkey (p ^ k) hpk_pos hT_pos hT_log
    have hpk_le_n : p ^ k ≤ n := Nat.le_of_dvd hn_pos hpk_dvd
    have hN_le_n : N ≤ n := by
      have hN_le_k : N ≤ k := le_max_right _ _
      have hk_le_2k : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      have h2k_le_pk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      omega
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
      have h2_le_pk : 2 ≤ p ^ k := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
          _ ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      exact_mod_cast h2_le_pk.trans hpk_le_n
    have hn_posR : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hI_le : I_pk ≤ A_p * ((p : ℝ) ^ k) ^ r :=
      prime_pow_index_le_real hdim Λ (torsionOrder_eq_two K) hp hk1
    have hlog_rpow_le :
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤
          (c₁ * A_p) ^ ((1 : ℝ) / (r : ℝ)) * (p : ℝ) ^ k := by
      have hlogn_le : Real.log (n : ℝ) ≤ c₁ * A_p * ((p : ℝ) ^ k) ^ r := by
        calc Real.log (n : ℝ)
            ≤ Real.log T_k := Real.log_le_log hn_posR hn_le_T
          _ = c₁ * I_pk := Real.log_exp _
          _ ≤ c₁ * (A_p * ((p : ℝ) ^ k) ^ r) := mul_le_mul_of_nonneg_left hI_le hc₁.le
          _ = c₁ * A_p * ((p : ℝ) ^ k) ^ r := by ring
      have hpk_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ k := by positivity
      calc (Real.log (n : ℝ)) ^ ((1 : ℝ) / (r : ℝ))
          ≤ (c₁ * A_p * ((p : ℝ) ^ k) ^ r) ^ ((1 : ℝ) / (r : ℝ)) := by gcongr
        _ = (c₁ * A_p) ^ ((1 : ℝ) / (r : ℝ)) * (((p : ℝ) ^ k) ^ r) ^ ((1 : ℝ) / (r : ℝ)) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (c₁ * A_p) ^ ((1 : ℝ) / (r : ℝ)) * (p : ℝ) ^ k := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ k) r, ← Real.rpow_mul hpk_nonneg,
              mul_one_div_cancel hr_posR.ne', Real.rpow_one]
    have hpadic_le : (padicNorm p (n : ℚ) : ℝ) ≤ ((p : ℝ) ^ k)⁻¹ :=
      padicNorm_coe_le_inv_pow hp hpk_dvd
    have hfinU : (congSubgroup Λ (p ^ k)).FiniteIndex := finiteIndex_congSubgroup Λ hpk_pos
    have hI_pos : 0 < I_pk := by
      change (0 : ℝ) < ((congSubgroup Λ (p ^ k)).index : ℝ)
      exact_mod_cast Subgroup.index_pos (H := congSubgroup Λ (p ^ k))
    have hratio_eq : I_pk / Real.log T_k = 1 / c₁ := by
      rw [Real.log_exp]
      field_simp [hc₁.ne', hI_pos.ne']
    have hsup_le :
        (n : ℝ) ^ ((1 : ℝ) / d) *
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i)) ≤ C' := by
      refine sup'_distInt_mul_le (by omega) hn_pos fun i ↦ ?_
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi
        calc Real.distInt ((n : ℝ) * α ⟨0, by omega⟩)
            ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) := hn0
          _ = C * 1 * (n : ℝ) ^ (-(1 : ℝ) / d) := by ring
          _ ≤ C * max 1 ((1 / c₁) ^ ((1 : ℝ) / ((d : ℝ) - 1))) *
                (n : ℝ) ^ (-(1 : ℝ) / d) := by
              gcongr
              exact le_max_left _ _
          _ = C' * (n : ℝ) ^ (-(1 : ℝ) / d) := rfl
      · calc Real.distInt ((n : ℝ) * α i)
            ≤ C * (n : ℝ) ^ (-(1 : ℝ) / d) *
                (I_pk / Real.log T_k) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := hn_tail i hi
          _ = C * ((1 / c₁) ^ ((1 : ℝ) / ((d : ℝ) - 1))) * (n : ℝ) ^ (-(1 : ℝ) / d) := by
              rw [hratio_eq]; ring
          _ ≤ C * max 1 ((1 / c₁) ^ ((1 : ℝ) / ((d : ℝ) - 1))) *
                (n : ℝ) ^ (-(1 : ℝ) / d) := by
              gcongr
              exact le_max_right _ _
          _ = C' * (n : ℝ) ^ (-(1 : ℝ) / d) := rfl
    have hpad_nonneg : 0 ≤ (padicNorm p (n : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg (n : ℚ)
    have hprod_le :
        (n : ℝ) ^ ((1 : ℝ) / d) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
            (padicNorm p (n : ℚ) : ℝ) *
            Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i)) ≤ B := by
      have hrearr :
          (n : ℝ) ^ ((1 : ℝ) / d) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) *
              (padicNorm p (n : ℚ) : ℝ) *
              Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i)) =
            ((n : ℝ) ^ ((1 : ℝ) / d) *
              Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i))) *
              ((Real.log (n : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) * (padicNorm p (n : ℚ) : ℝ)) := by
        ring
      have hlog_pad_le :
          (Real.log (n : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) * (padicNorm p (n : ℚ) : ℝ) ≤
            (c₁ * A_p) ^ ((1 : ℝ) / (r : ℝ)) := by
        calc (Real.log (n : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) * (padicNorm p (n : ℚ) : ℝ)
            ≤ ((c₁ * A_p) ^ ((1 : ℝ) / (r : ℝ)) * (p : ℝ) ^ k) * ((p : ℝ) ^ k)⁻¹ :=
              mul_le_mul hlog_rpow_le hpadic_le hpad_nonneg (by positivity)
          _ = (c₁ * A_p) ^ ((1 : ℝ) / (r : ℝ)) := by
              rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hp_posR.ne'), mul_one]
      rw [hrearr]
      calc ((n : ℝ) ^ ((1 : ℝ) / d) *
              Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i))) *
            ((Real.log (n : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) * (padicNorm p (n : ℚ) : ℝ))
          ≤ C' * (c₁ * A_p) ^ ((1 : ℝ) / (r : ℝ)) :=
            mul_le_mul hsup_le hlog_pad_le (mul_nonneg (by positivity) hpad_nonneg) hC'_pos.le
        _ = B := rfl
    exact ⟨n, hN_le_n, ENNReal.ofReal_le_ofReal hprod_le⟩
  exact (Filter.liminf_le_of_frequently_le' hfreq).trans_lt ENNReal.ofReal_lt_top

/-- **Theorem (`thm.Padic`, `p`-adic Littlewood consequence)**: for every real number field basis
`1, α₀, ..., α_{d-1}` (`d ≥ 2`) and every prime `p`,
`liminf_{n → ∞} n^{1/d} |n|_p max_i ‖n α_i‖ = 0`. -/
theorem padic_littlewood_eq_zero {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : IsRealNumberFieldBasis α) {p : ℕ} (hp : Nat.Prime p) :
    Filter.liminf
      (fun n : ℕ ↦ ENNReal.ofReal
        ((n : ℝ) ^ ((1 : ℝ) / d) * (padicNorm p (n : ℚ) : ℝ) *
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i))))
      Filter.atTop = 0 := by
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  obtain ⟨C, hC, hAP⟩ := padic_littlewood_arithmetic_progression hd hα
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add]
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / (δ : ℝ)) (one_lt_two : (1 : ℝ) < 2)
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hfreq :
      ∃ᶠ n : ℕ in Filter.atTop,
        ENNReal.ofReal
          ((n : ℝ) ^ ((1 : ℝ) / d) * (padicNorm p (n : ℚ) : ℝ) *
            Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i))) ≤ (δ : ENNReal) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, ⟨hn_pos, hpk_dvd, hsup_le⟩, hn_gt⟩ :=
      (Set.infinite_iff_exists_gt.mp (hAP (p ^ k) hpk_pos)) N
    have hpadic_le : (padicNorm p (n : ℚ) : ℝ) ≤ ((p : ℝ) ^ k)⁻¹ :=
      padicNorm_coe_le_inv_pow hp hpk_dvd
    have h2k_le_pk : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := by
      exact_mod_cast Nat.pow_le_pow_left hp.two_le k
    have hC_div_le : C * ((p : ℝ) ^ k)⁻¹ ≤ (δ : ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hp_posR k)]
      calc C = (C / (δ : ℝ)) * (δ : ℝ) := (div_mul_cancel₀ C hδ_pos.ne').symm
        _ ≤ (2 : ℝ) ^ k * (δ : ℝ) := mul_le_mul_of_nonneg_right hk.le hδ_pos.le
        _ ≤ (p : ℝ) ^ k * (δ : ℝ) := mul_le_mul_of_nonneg_right h2k_le_pk hδ_pos.le
        _ = (δ : ℝ) * (p : ℝ) ^ k := mul_comm _ _
    have hpad_nonneg : 0 ≤ (padicNorm p (n : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg (n : ℚ)
    have hprod_le :
        (n : ℝ) ^ ((1 : ℝ) / d) * (padicNorm p (n : ℚ) : ℝ) *
            Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i)) ≤ (δ : ℝ) := by
      calc (n : ℝ) ^ ((1 : ℝ) / d) * (padicNorm p (n : ℚ) : ℝ) *
              Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i))
          = ((n : ℝ) ^ ((1 : ℝ) / d) *
              Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                (fun i : Fin d ↦ Real.distInt ((n : ℝ) * α i))) *
              (padicNorm p (n : ℚ) : ℝ) := by ring
        _ ≤ C * ((p : ℝ) ^ k)⁻¹ := mul_le_mul hsup_le hpadic_le hpad_nonneg hC.le
        _ ≤ (δ : ℝ) := hC_div_le
    refine ⟨n, hn_gt.le, ?_⟩
    simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hprod_le
  exact Filter.liminf_le_of_frequently_le' hfreq

end Papers.arxiv_2609_29469
