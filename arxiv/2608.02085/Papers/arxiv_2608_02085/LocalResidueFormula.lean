module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Jinlong Tang, Guoce Xin, Chen
   Zhang, "Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions",
   arXiv:2608.02085, https://arxiv.org/abs/2608.02085. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02085.PhiFun

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Exact Local Residue Formula for Restricted Partition Coefficients

This module formalizes Section 3.1 (and Theorem 1.2) of Feihu Liu, Jinlong Tang, Guoce Xin, and
Chen Zhang, *Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions*
(`PeriodCollapseBeck5.tex`, `arXiv:2608.02085`):

1. **Local Fourier/Taylor coefficients (`localFourierCoeff`)**: the coefficient
   $\gamma_{\zeta, j} = \frac{1}{j!} [t^{s_\zeta - 1 - j}] \Phi_\zeta(t)$, together with
   nonvanishing criteria and the leading coefficient at $\zeta = 1$.
2. **Root-of-unity formula and exact period criterion (`thm:root-of-unity-formula`,
   `thm:exact-local-formula-intro`, `cor:exact-period-criterion`)**: residue theorem computation
   (using `TauCeti.Contour.residue_comp_mul_deriv` for Jacobi's change-of-variables lemma)
   yielding the complete quasi-polynomial expansion of `restrictedPartition a k`, exact degree
   `a.length - 1`, exact Fourier expansion of `restrictedPartitionCoeff a j`, and the exact period
   formula
   `minPeriodZ (restrictedPartitionCoeff a j) = lcm {ord(ζ) | s_ζ > j ∧ γ_{ζ,j} ≠ 0}`.

## Main declarations

* `Papers.arxiv_2608_02085.localFourierCoeff`, `localFourierCoeff_def`,
  `localFourierCoeff_eq_of_lt`, `localFourierCoeff_eq_zero_of_le`, `localFourierCoeff_ne_zero_iff`,
  `localFourierCoeff_one_top_ne_zero`: Fourier coefficients
  $\gamma_{\zeta, j} = \frac{1}{j!} [t^{s_\zeta - 1 - j}] \Phi_\zeta(t)$.
* `Papers.arxiv_2608_02085.restrictedPartition_eq_sum_localFourierCoeff`,
  `isQuasiPolynomialOfDegLe_restrictedPartition`,
  `restrictedPartitionCoeff_eq_sum_localFourierCoeff`,
  `restrictedPartition_eq_sum_restrictedPartitionCoeff`,
  `discreteFourierCoeff_restrictedPartitionCoeff`, `quasiPolyDegree_restrictedPartition`: exact
  root-of-unity expansions and exact quasi-polynomial degree $n - 1$.
* `Papers.arxiv_2608_02085.minPeriodZ_restrictedPartitionCoeff_eq_lcm`,
  `minPeriodZ_restrictedPartitionCoeff_eq_lcm_taylor`: exact minimum period formula in terms of
  nonzero Fourier/Taylor coefficients.

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex` (Section 1.4 and Section
3.1 ):
* : directly uses `TauCeti.Contour.residue_comp_mul_deriv` (generalized
  version for analytic local biholomorphisms).
* , ,
  , : `localFourierCoeff`,
  `restrictedPartition_eq_sum_localFourierCoeff`, `isQuasiPolynomialOfDegLe_restrictedPartition`,
  `restrictedPartitionCoeff_eq_sum_localFourierCoeff`,
  `restrictedPartition_eq_sum_restrictedPartitionCoeff`, `quasiPolyDegree_restrictedPartition`.
* , ,
  : `restrictedPartitionCoeff_eq_sum_localFourierCoeff`,
  `minPeriodZ_restrictedPartitionCoeff_eq_lcm`, `minPeriodZ_restrictedPartitionCoeff_eq_lcm_taylor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_02085

open scoped Finset Topology BigOperators Real
open Filter Metric Complex

/-! ### Local Fourier / Taylor coefficients `γ_{ζ, j}` -/

/-- The local Fourier coefficient `γ_{ζ, j} = (j!)⁻¹ * [t^{s_ζ - 1 - j}] Φ_ζ(t)` when
`j < divMultiplicity a (orderOf ζ)`, and `0` otherwise. -/
noncomputable def localFourierCoeff (a : List ℕ) (ζ : ℂ) (j : ℕ) : ℂ :=
  if j < divMultiplicity a (orderOf ζ) then
    (j.factorial : ℂ)⁻¹ *
      PowerSeries.coeff (divMultiplicity a (orderOf ζ) - 1 - j)
        (TauCeti.taylorSeries (phiFun a ζ) 0)
  else 0

/-- Definitional formula for `localFourierCoeff`. -/
theorem localFourierCoeff_def (a : List ℕ) (ζ : ℂ) (j : ℕ) :
    localFourierCoeff a ζ j =
      if j < divMultiplicity a (orderOf ζ) then
        (j.factorial : ℂ)⁻¹ *
          PowerSeries.coeff (divMultiplicity a (orderOf ζ) - 1 - j)
            (TauCeti.taylorSeries (phiFun a ζ) 0)
      else 0 :=
  rfl

/-- Evaluation of `localFourierCoeff a ζ j` when `j < divMultiplicity a (orderOf ζ)`. -/
@[simp, grind =]
theorem localFourierCoeff_eq_of_lt {a : List ℕ} {ζ : ℂ} {j : ℕ}
    (hj : j < divMultiplicity a (orderOf ζ)) :
    localFourierCoeff a ζ j =
      (j.factorial : ℂ)⁻¹ *
        PowerSeries.coeff (divMultiplicity a (orderOf ζ) - 1 - j)
          (TauCeti.taylorSeries (phiFun a ζ) 0) :=
  ite_eq_left hj

/-- Evaluation of `localFourierCoeff a ζ j` when `divMultiplicity a (orderOf ζ) ≤ j`. -/
@[simp, grind =]
theorem localFourierCoeff_eq_zero_of_le {a : List ℕ} {ζ : ℂ} {j : ℕ}
    (hj : divMultiplicity a (orderOf ζ) ≤ j) :
    localFourierCoeff a ζ j = 0 :=
  ite_eq_right (not_lt.mpr hj)

/-- Nonvanishing criterion for `localFourierCoeff a ζ j`. -/
theorem localFourierCoeff_ne_zero_iff (a : List ℕ) (ζ : ℂ) (j : ℕ) :
    localFourierCoeff a ζ j ≠ 0 ↔
      j < divMultiplicity a (orderOf ζ) ∧
        PowerSeries.coeff (divMultiplicity a (orderOf ζ) - 1 - j)
          (TauCeti.taylorSeries (phiFun a ζ) 0) ≠ 0 := by
  by_cases hj : j < divMultiplicity a (orderOf ζ)
  · rw [localFourierCoeff_eq_of_lt hj, mul_ne_zero_iff]
    have hjfac : (j.factorial : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hj, h⟩, fun ⟨_, h⟩ ↦ ⟨hjfac, h⟩⟩
  · rw [localFourierCoeff_eq_zero_of_le (not_lt.mp hj)]
    simp [hj]

/-- At `ζ = 1` and `j = a.length - 1` (for `a ≠ []` with positive entries), the leading local
Fourier coefficient `localFourierCoeff a 1 (a.length - 1)` is nonzero. -/
theorem localFourierCoeff_one_top_ne_zero {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (hne : a ≠ []) :
    localFourierCoeff a 1 (a.length - 1) ≠ 0 := by
  have hlen : 0 < a.length := List.length_pos_of_ne_nil hne
  have hs1 : divMultiplicity a (orderOf (1 : ℂ)) = a.length := by
    rw [orderOf_one, divMultiplicity_one]
  have hlt : a.length - 1 < divMultiplicity a (orderOf (1 : ℂ)) := by
    rw [hs1]
    omega
  rw [localFourierCoeff_eq_of_lt hlt, hs1, Nat.sub_self,
    coeff_taylorSeries_eq_inv_factorial_mul_iteratedDeriv (analyticAt_phiFun_zero ha 1) 0,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
  exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (phiFun_zero_ne_zero ha 1)

/-! ### Residue calculation and exact root-of-unity formula -/

private lemma residue_restrictedPartitionGenFun_mul_zpow_zero {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) (k : ℕ) :
    TauCeti.Contour.residue
        (fun x : ℂ ↦ restrictedPartitionGenFun a x * x ^ (-((k : ℤ) + 1))) 0 =
      (restrictedPartition a k : ℂ) := by
  have han : AnalyticAt ℂ (restrictedPartitionGenFun a) 0 :=
    analyticAt_restrictedPartitionGenFun_of_norm_lt_one ha (by norm_num)
  have hfg :
      (fun x : ℂ ↦ restrictedPartitionGenFun a x * x ^ (-((k : ℤ) + 1))) =ᶠ[𝓝[≠] 0]
        fun x : ℂ ↦ (x - 0) ^ (-((k : ℤ) + 1)) • restrictedPartitionGenFun a x :=
    Filter.Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm]
  rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (by omega : -((k : ℤ) + 1) ≤ -1) han hfg]
  have hidx : (-1 - -((k : ℤ) + 1)).toNat = k := by omega
  rw [hidx, smul_eq_mul]
  have hpow := hasFPowerSeriesOnBall_restrictedPartitionGenFun ha
  have hfac := hpow.factorial_smul (1 : ℂ) k
  have hiter : iteratedFDeriv ℂ k (restrictedPartitionGenFun a) 0 (fun _ ↦ (1 : ℂ)) =
      iteratedDeriv k (restrictedPartitionGenFun a) 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [hiter, nsmul_eq_mul, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul,
    mul_one] at hfac
  rw [← hfac]
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp

private lemma circleIntegral_restrictedPartitionGenFun_mul_zpow_eq_zero {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) (hne : a ≠ []) (k : ℕ) :
    TauCeti.Contour.residue
        (fun x : ℂ ↦ restrictedPartitionGenFun a x * x ^ (-((k : ℤ) + 1))) 0 +
      ∑ ζ ∈ muFinset (listLcm a),
        TauCeti.Contour.residue
          (fun x : ℂ ↦ restrictedPartitionGenFun a x * x ^ (-((k : ℤ) + 1))) ζ = 0 := by
  let f : ℂ → ℂ := fun x ↦ restrictedPartitionGenFun a x * x ^ (-((k : ℤ) + 1))
  let N : ℕ := listLcm a
  have hN : 0 < N := listLcm_pos ha
  let S : Finset ℂ := insert (0 : ℂ) (muFinset N)
  have h0not : (0 : ℂ) ∉ muFinset N := by
    intro hmem
    exact (ne_zero_of_mem_muFinset hN hmem) rfl
  have hf_mero : ∀ z : ℂ, MeromorphicAt f z := fun z ↦
    (meromorphicAt_restrictedPartitionGenFun a z).mul
      ((analyticAt_id.meromorphicAt).zpow (-((k : ℤ) + 1)))
  have hsupp : ∀ z : ℂ, meromorphicOrderAt f z < 0 → z ∈ S := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; exact Finset.mem_insert_self 0 _
    · have hzpow_an : AnalyticAt ℂ (fun x : ℂ ↦ x ^ (-((k : ℤ) + 1))) z :=
        analyticAt_id.zpow hz0
      have hzpow_ord : meromorphicOrderAt (fun x : ℂ ↦ x ^ (-((k : ℤ) + 1))) z = 0 := by
        rw [hzpow_an.meromorphicOrderAt_eq,
          hzpow_an.analyticOrderAt_eq_zero.mpr (zpow_ne_zero _ hz0)]
        rfl
      have hord_f :
          meromorphicOrderAt f z = meromorphicOrderAt (restrictedPartitionGenFun a) z := by
        change meromorphicOrderAt
          ((restrictedPartitionGenFun a) * (fun x : ℂ ↦ x ^ (-((k : ℤ) + 1)))) z = _
        rw [meromorphicOrderAt_mul (meromorphicAt_restrictedPartitionGenFun a z)
          hzpow_an.meromorphicAt, hzpow_ord, add_zero]
      rw [hord_f] at hz
      exact Finset.mem_insert_of_mem
        (mem_muFinset_of_meromorphicOrderAt_restrictedPartitionGenFun_lt_zero ha hz)
  let sumRes : ℂ := ∑ s ∈ S, TauCeti.Contour.residue f s
  have hcircle :
      ∀ R : ℝ, 1 < R → circleIntegral f 0 R = 2 * (Real.pi : ℂ) * Complex.I * sumRes := by
    intro R hR
    have hRpos : 0 < R := by linarith
    refine TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hRpos S
      (fun z _ ↦ hf_mero z) ?_ (fun z _ hz ↦ hsupp z hz)
    intro s hs
    simp only [Finset.mem_coe, S, Finset.mem_insert] at hs
    rcases hs with rfl | hs_mu
    · exact Metric.mem_ball_self hRpos
    · have hnorm : ‖s‖ = 1 := by
        have hpow : s ^ N = 1 := (mem_muFinset_iff hN).mp hs_mu
        have h1 : ‖s‖ ^ N = 1 := by rw [← norm_pow, hpow, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg s) hN.ne').mp h1
      simpa [Metric.mem_ball, dist_zero_right, hnorm] using hR
  have hbound : ∀ R : ℝ, 2 ≤ R →
      ‖2 * (Real.pi : ℂ) * Complex.I * sumRes‖ ≤ 2 * Real.pi * (R - 1)⁻¹ := by
    intro R hR
    have h1R : 1 < R := by linarith
    have h0R : 0 ≤ R := by linarith
    have hR1_pos : 0 < R - 1 := by linarith
    rw [← hcircle R h1R]
    have hnorm_le : ∀ x ∈ Metric.sphere (0 : ℂ) R, ‖f x‖ ≤ (R - 1)⁻¹ * R ^ (-((k : ℤ) + 1)) := by
      intro x hx
      have hx_norm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      have hfac_le : ∀ i : Fin a.length, ‖(1 - x ^ a[i])⁻¹‖ ≤ (R - 1)⁻¹ := fun i ↦ by
        have hai : 1 ≤ a[i] := ha a[i] (List.getElem_mem i.isLt)
        have hpow_ge : R ≤ R ^ a[i] := le_self_pow₀ (by linarith) (Nat.one_le_iff_ne_zero.mp hai)
        have hsub_ge : R - 1 ≤ ‖1 - x ^ a[i]‖ := by
          have htri := norm_sub_norm_le (x ^ a[i]) (1 : ℂ)
          rw [norm_sub_rev, norm_pow, hx_norm, norm_one] at htri
          linarith
        rw [norm_inv]
        exact inv_anti₀ hR1_pos hsub_ge
      have hgen_le : ‖restrictedPartitionGenFun a x‖ ≤ ((R - 1)⁻¹) ^ a.length := by
        rw [restrictedPartitionGenFun_def, norm_prod]
        calc ∏ i : Fin a.length, ‖(1 - x ^ a[i])⁻¹‖
            ≤ ∏ _ : Fin a.length, (R - 1)⁻¹ :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hfac_le i)
          _ = ((R - 1)⁻¹) ^ a.length := by simp
      have hlen1 : 1 ≤ a.length := List.length_pos_of_ne_nil hne
      have hinv_le1 : (R - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hpow_le : ((R - 1)⁻¹) ^ a.length ≤ (R - 1)⁻¹ :=
        pow_le_of_le_one (inv_nonneg.mpr hR1_pos.le) hinv_le1 (Nat.one_le_iff_ne_zero.mp hlen1)
      have hx_zpow : ‖x ^ (-((k : ℤ) + 1))‖ = R ^ (-((k : ℤ) + 1)) := by
        rw [norm_zpow, hx_norm]
      change ‖restrictedPartitionGenFun a x * x ^ (-((k : ℤ) + 1))‖ ≤ _
      rw [norm_mul, hx_zpow]
      exact mul_le_mul_of_nonneg_right (hgen_le.trans hpow_le) (by positivity)
    have hint_le := circleIntegral.norm_integral_le_of_norm_le_const h0R hnorm_le
    have hR_zpow : R * R ^ (-((k : ℤ) + 1)) ≤ 1 := by
      have hR_pos : 0 < R := by linarith
      have h1 : R * R ^ (-((k : ℤ) + 1)) = R ^ (-(k : ℤ)) := by
        conv_lhs => lhs; rw [← zpow_one R]
        rw [← zpow_add₀ hR_pos.ne']
        congr 1
        ring
      rw [h1, zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    calc ‖∮ z in C(0, R), f z‖
        ≤ 2 * Real.pi * R * ((R - 1)⁻¹ * R ^ (-((k : ℤ) + 1))) := hint_le
      _ = 2 * Real.pi * (R - 1)⁻¹ * (R * R ^ (-((k : ℤ) + 1))) := by ring
      _ ≤ 2 * Real.pi * (R - 1)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hR_zpow (by positivity)
      _ = 2 * Real.pi * (R - 1)⁻¹ := mul_one _
  have hmul_zero : 2 * (Real.pi : ℂ) * Complex.I * sumRes = 0 := by
    by_contra hne0
    have hnorm_pos : 0 < ‖2 * (Real.pi : ℂ) * Complex.I * sumRes‖ := norm_pos_iff.mpr hne0
    let R : ℝ := max 2 (1 + 4 * Real.pi / ‖2 * (Real.pi : ℂ) * Complex.I * sumRes‖)
    have hR2 : 2 ≤ R := le_max_left _ _
    have hR_gt : 1 + 4 * Real.pi / ‖2 * (Real.pi : ℂ) * Complex.I * sumRes‖ ≤ R := le_max_right _ _
    have hb := hbound R hR2
    have hR1_pos : 0 < R - 1 := by linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcontra : 2 * Real.pi * (R - 1)⁻¹ < ‖2 * (Real.pi : ℂ) * Complex.I * sumRes‖ := by
      rw [mul_inv_lt_iff₀ hR1_pos]
      have h4 : 4 * Real.pi ≤ ‖2 * (Real.pi : ℂ) * Complex.I * sumRes‖ * (R - 1) := by
        rw [← div_le_iff₀' hnorm_pos]
        linarith
      linarith
    linarith
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsum0 : sumRes = 0 := (mul_eq_zero.mp hmul_zero).resolve_left h2piI
  simpa only [sumRes, S, Finset.sum_insert h0not] using hsum0

private lemma residue_restrictedPartitionGenFun_mul_zpow_zeta {a : List ℕ}
    (ha : ∀ x ∈ a, 0 < x) {ζ : ℂ} (hζ_ne : ζ ≠ 0) (k : ℕ) :
    -TauCeti.Contour.residue
        (fun x : ℂ ↦ restrictedPartitionGenFun a x * x ^ (-((k : ℤ) + 1))) ζ =
      ζ ^ (-(k : ℤ)) *
        ∑ j ∈ Finset.range (divMultiplicity a (orderOf ζ)),
          localFourierCoeff a ζ j * (k : ℂ) ^ j := by
  let s : ℕ := divMultiplicity a (orderOf ζ)
  by_cases hs0 : s = 0
  · have hord_nonneg : 0 ≤ meromorphicOrderAt
        (fun x : ℂ ↦ restrictedPartitionGenFun a x * x ^ (-((k : ℤ) + 1))) ζ := by
      have hzpow_an : AnalyticAt ℂ (fun x : ℂ ↦ x ^ (-((k : ℤ) + 1))) ζ := analyticAt_id.zpow hζ_ne
      have hzpow_ord : meromorphicOrderAt (fun x : ℂ ↦ x ^ (-((k : ℤ) + 1))) ζ = 0 := by
        rw [hzpow_an.meromorphicOrderAt_eq,
          hzpow_an.analyticOrderAt_eq_zero.mpr (zpow_ne_zero _ hζ_ne)]
        rfl
      change 0 ≤ meromorphicOrderAt ((restrictedPartitionGenFun a) *
        (fun x : ℂ ↦ x ^ (-((k : ℤ) + 1)))) ζ
      rw [meromorphicOrderAt_mul (meromorphicAt_restrictedPartitionGenFun a ζ)
        hzpow_an.meromorphicAt, hzpow_ord, add_zero,
        meromorphicOrderAt_restrictedPartitionGenFun ha ζ]
      change 0 ≤ (-(s : ℤ) : WithTop ℤ)
      rw [hs0]
      simp
    rw [TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg hord_nonneg, neg_zero]
    change 0 = ζ ^ (-(k : ℤ)) * ∑ j ∈ Finset.range s, localFourierCoeff a ζ j * (k : ℂ) ^ j
    rw [hs0, Finset.range_zero, Finset.sum_empty, mul_zero]
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    let φ : ℂ → ℂ := fun t ↦ ζ * Complex.exp (-t)
    have hφ_an : AnalyticAt ℂ φ 0 := analyticAt_const.mul analyticAt_id.neg.cexp
    have hφ_deriv : ∀ t : ℂ, deriv φ t = -(ζ * Complex.exp (-t)) := fun t ↦ by
      have hd : HasDerivAt φ (-(ζ * Complex.exp (-t))) t := by
        have h0 : HasDerivAt (fun s : ℂ ↦ -s) (-1) t := (hasDerivAt_id t).neg
        simpa [φ] using (h0.cexp).const_mul ζ
      exact hd.deriv
    have hφ_deriv0 : deriv φ 0 ≠ 0 := by
      rw [hφ_deriv 0]
      simp [hζ_ne]
    let f : ℂ → ℂ := fun x ↦ restrictedPartitionGenFun a x * x ^ (-((k : ℤ) + 1))
    have hcov :
        TauCeti.Contour.residue f ζ =
          TauCeti.Contour.residue (fun t ↦ f (φ t) * deriv φ t) 0 := by
      simpa only [φ, neg_zero, Complex.exp_zero, mul_one] using
        (TauCeti.Contour.residue_comp_mul_deriv (f := f) (φ := φ) (p := 0) hφ_an hφ_deriv0).symm
    have hintegrand :
        (fun t : ℂ ↦ f (φ t) * deriv φ t) =
          fun t : ℂ ↦ (-(ζ ^ (-(k : ℤ)))) *
            (Complex.exp ((k : ℂ) * t) * restrictedPartitionGenFun a (ζ * Complex.exp (-t))) := by
      funext t
      have hexp_ne : Complex.exp (-t) ≠ 0 := Complex.exp_ne_zero _
      have hφt_ne : ζ * Complex.exp (-t) ≠ 0 := mul_ne_zero hζ_ne hexp_ne
      have hzpow :
          (ζ * Complex.exp (-t)) ^ (-((k : ℤ) + 1)) * (-(ζ * Complex.exp (-t))) =
            -(ζ ^ (-(k : ℤ)) * Complex.exp ((k : ℂ) * t)) := by
        have hadd : -((k : ℤ) + 1) + 1 = -(k : ℤ) := by ring
        have h1 : (ζ * Complex.exp (-t)) ^ (-((k : ℤ) + 1)) * (ζ * Complex.exp (-t)) =
            (ζ * Complex.exp (-t)) ^ (-(k : ℤ)) := by
          calc (ζ * Complex.exp (-t)) ^ (-((k : ℤ) + 1)) * (ζ * Complex.exp (-t))
              = (ζ * Complex.exp (-t)) ^ (-((k : ℤ) + 1)) *
                  (ζ * Complex.exp (-t)) ^ (1 : ℤ) := by rw [zpow_one]
            _ = (ζ * Complex.exp (-t)) ^ (-((k : ℤ) + 1) + 1) := (zpow_add₀ hφt_ne _ _).symm
            _ = (ζ * Complex.exp (-t)) ^ (-(k : ℤ)) := by rw [hadd]
        have h2 : (ζ * Complex.exp (-t)) ^ (-(k : ℤ)) =
            ζ ^ (-(k : ℤ)) * Complex.exp ((k : ℂ) * t) := by
          rw [mul_zpow, ← Complex.exp_int_mul]
          congr 1
          simp [mul_comm]
        rw [mul_neg, h1, h2]
      dsimp only [f]
      rw [hφ_deriv t]
      change restrictedPartitionGenFun a (ζ * Complex.exp (-t)) *
          (ζ * Complex.exp (-t)) ^ (-((k : ℤ) + 1)) * (-(ζ * Complex.exp (-t))) = _
      rw [mul_assoc, hzpow]
      ring
    rw [hcov, hintegrand, TauCeti.Contour.residue_const_mul, neg_mul_eq_neg_mul, neg_neg]
    congr 1
    let G : ℂ → ℂ := fun t ↦ Complex.exp ((k : ℂ) * t) * phiFun a ζ t
    have hG_an : AnalyticAt ℂ G 0 :=
      (analyticAt_const.mul analyticAt_id).cexp.mul (analyticAt_phiFun_zero ha ζ)
    have hcongr :
        (fun t : ℂ ↦ Complex.exp ((k : ℂ) * t) * restrictedPartitionGenFun a (ζ * Complex.exp (-t)))
          =ᶠ[𝓝[≠] 0] fun t : ℂ ↦ G t / (t - 0) ^ ((s - 1) + 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := ht
      have hphi := phiFun_eq_divMultiplicity_of_ne_zero a ζ ht_ne
      change _ = Complex.exp ((k : ℂ) * t) * phiFun a ζ t / (t - 0) ^ ((s - 1) + 1)
      rw [hphi, Nat.sub_add_cancel hs_pos, sub_zero]
      have htp_ne : t ^ s ≠ 0 := pow_ne_zero s ht_ne
      change _ = Complex.exp ((k : ℂ) * t) *
        (t ^ s * restrictedPartitionGenFun a (ζ * Complex.exp (-t))) / t ^ s
      field_simp [htp_ne]
    rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
      TauCeti.Contour.residue_div_sub_pow_of_analyticAt hG_an (s - 1)]
    have hexp_an : AnalyticAt ℂ (fun t : ℂ ↦ Complex.exp ((k : ℂ) * t)) 0 :=
      (analyticAt_const.mul analyticAt_id).cexp
    have hphi_an := analyticAt_phiFun_zero ha ζ
    have hmul := iteratedDeriv_fun_mul (n := s - 1) hexp_an.contDiffAt hphi_an.contDiffAt
    have hexp_deriv : ∀ j : ℕ, iteratedDeriv j (fun t : ℂ ↦ Complex.exp ((k : ℂ) * t)) 0 =
        (k : ℂ) ^ j := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [iteratedDeriv_succ']
        have hde : deriv (fun t : ℂ ↦ Complex.exp ((k : ℂ) * t)) =
            fun t : ℂ ↦ (k : ℂ) * Complex.exp ((k : ℂ) * t) := by
          funext t
          have hd : HasDerivAt (fun x : ℂ ↦ Complex.exp ((k : ℂ) * x))
              ((k : ℂ) * Complex.exp ((k : ℂ) * t)) t := by
            simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (k : ℂ)).cexp
          exact hd.deriv
        rw [hde, iteratedDeriv_const_mul_field, ih]
        ring
    change iteratedDeriv (s - 1) (fun t ↦ Complex.exp ((k : ℂ) * t) * phiFun a ζ t) 0 /
        ((s - 1).factorial : ℂ) = _
    rw [hmul, Nat.sub_add_cancel hs_pos, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjs : j < s := Finset.mem_range.mp hj
    have hjle : j ≤ s - 1 := by omega
    rw [hexp_deriv j,
      localFourierCoeff_eq_of_lt (by simpa [s] using hjs),
      coeff_taylorSeries_eq_inv_factorial_mul_iteratedDeriv hphi_an (s - 1 - j)]
    have hchoose : (s - 1).choose j * j.factorial * (s - 1 - j).factorial = (s - 1).factorial :=
      Nat.choose_mul_factorial_mul_factorial hjle
    have hchooseC : (((s - 1).choose j : ℂ) * (j.factorial : ℂ) * ((s - 1 - j).factorial : ℂ)) =
        ((s - 1).factorial : ℂ) := by exact_mod_cast hchoose
    have hs1_ne : ((s - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsj_ne : ((s - 1 - j).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_ne : (((s - 1).choose j : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hjle).ne'
    rw [← hchooseC]
    field_simp [hs1_ne, hj_ne, hsj_ne, hch_ne]

/-- Complete root-of-unity formula for the restricted partition function `restrictedPartition a k`
(for `a ≠ []` with all entries positive):
`q_a(k) = ∑_{ζ ∈ μ_N, s_ζ > 0} ζ^{-k} ∑_{j = 0}^{s_ζ - 1} γ_{ζ, j} k^j`. -/
theorem restrictedPartition_eq_sum_localFourierCoeff {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hne : a ≠ []) (k : ℕ) :
    (restrictedPartition a k : ℂ) =
      ∑ ζ ∈ (muFinset (listLcm a)).filter (fun ζ ↦ 0 < divMultiplicity a (orderOf ζ)),
        ζ ^ (-(k : ℤ)) *
          ∑ j ∈ Finset.range (divMultiplicity a (orderOf ζ)),
            localFourierCoeff a ζ j * (k : ℂ) ^ j := by
  have hN : 0 < listLcm a := listLcm_pos ha
  have hsum0 := circleIntegral_restrictedPartitionGenFun_mul_zpow_eq_zero ha hne k
  have hres0 := residue_restrictedPartitionGenFun_mul_zpow_zero ha k
  have hq : (restrictedPartition a k : ℂ) =
      ∑ ζ ∈ muFinset (listLcm a),
        -TauCeti.Contour.residue
          (fun x : ℂ ↦ restrictedPartitionGenFun a x * x ^ (-((k : ℤ) + 1))) ζ := by
    rw [← hres0, Finset.sum_neg_distrib]
    exact eq_neg_iff_add_eq_zero.mpr hsum0
  rw [hq]
  have hterm : ∀ ζ ∈ muFinset (listLcm a),
      -TauCeti.Contour.residue
          (fun x : ℂ ↦ restrictedPartitionGenFun a x * x ^ (-((k : ℤ) + 1))) ζ =
        ζ ^ (-(k : ℤ)) *
          ∑ j ∈ Finset.range (divMultiplicity a (orderOf ζ)),
            localFourierCoeff a ζ j * (k : ℂ) ^ j := fun ζ hζ ↦
    residue_restrictedPartitionGenFun_mul_zpow_zeta ha
      (ne_zero_of_mem_muFinset hN hζ) k
  rw [Finset.sum_congr rfl hterm]
  refine (Finset.sum_filter_of_ne (p := fun ζ ↦ 0 < divMultiplicity a (orderOf ζ))
    fun ζ _ hne_zero ↦ ?_).symm
  by_contra hle
  have h0 : divMultiplicity a (orderOf ζ) = 0 := Nat.eq_zero_of_not_pos hle
  simp [h0] at hne_zero

private lemma restrictedPartition_sum_exchange {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hne : a ≠ []) (k : ℕ) :
    (restrictedPartition a k : ℂ) =
      ∑ j ∈ Finset.range (a.length - 1 + 1),
        (∑ ζ ∈ (muFinset (listLcm a)).filter
            (fun ζ ↦ j < divMultiplicity a (orderOf ζ)),
          localFourierCoeff a ζ j * ζ ^ (-(k : ℤ))) * (k : ℂ) ^ j := by
  rw [restrictedPartition_eq_sum_localFourierCoeff ha hne k]
  have hlen : 1 ≤ a.length := List.length_pos_of_ne_nil hne
  have hs_le : ∀ ζ : ℂ, divMultiplicity a (orderOf ζ) ≤ a.length :=
    fun ζ ↦ divMultiplicity_le_length a (orderOf ζ)
  have hleft :
      ∑ ζ ∈ (muFinset (listLcm a)).filter (fun ζ ↦ 0 < divMultiplicity a (orderOf ζ)),
          ζ ^ (-(k : ℤ)) *
            ∑ j ∈ Finset.range (divMultiplicity a (orderOf ζ)),
              localFourierCoeff a ζ j * (k : ℂ) ^ j =
        ∑ ζ ∈ muFinset (listLcm a),
          ∑ j ∈ Finset.range (a.length - 1 + 1),
            if j < divMultiplicity a (orderOf ζ) then
              localFourierCoeff a ζ j * ζ ^ (-(k : ℤ)) * (k : ℂ) ^ j
            else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    by_cases hpos : 0 < divMultiplicity a (orderOf ζ)
    · rw [ite_eq_left hpos, Nat.sub_add_cancel hlen, Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Finset.range a.length).filter (fun j ↦ j < divMultiplicity a (orderOf ζ)) =
          Finset.range (divMultiplicity a (orderOf ζ)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        have hslen := hs_le ζ
        omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · rw [ite_eq_right hpos]
      have h0 : divMultiplicity a (orderOf ζ) = 0 := Nat.eq_zero_of_not_pos hpos
      symm
      exact Finset.sum_eq_zero fun j _ ↦ by simp [h0]
  rw [hleft, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_filter]

/-- `fun k ↦ (restrictedPartition a k : ℂ)` is a quasi-polynomial of degree at most `a.length - 1`
whenever `a ≠ []` has positive entries. -/
theorem isQuasiPolynomialOfDegLe_restrictedPartition {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hne : a ≠ []) :
    IsQuasiPolynomialOfDegLe (a.length - 1) (fun k ↦ (restrictedPartition a k : ℂ)) := by
  have hN : 0 < listLcm a := listLcm_pos ha
  let w : ℕ → ℤ → ℂ := fun j k ↦
    ∑ ζ ∈ (muFinset (listLcm a)).filter (fun ζ ↦ j < divMultiplicity a (orderOf ζ)),
      localFourierCoeff a ζ j * ζ ^ (-k)
  have hw_per : ∀ j ≤ a.length - 1, IsPeriodicZ (w j) := fun j _ ↦ by
    refine ⟨listLcm a, hN, fun k ↦ ?_⟩
    dsimp only [w]
    refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
    have hζ_mu : ζ ∈ muFinset (listLcm a) := (Finset.mem_filter.mp hζ).1
    have hζ_ne : ζ ≠ 0 := ne_zero_of_mem_muFinset hN hζ_mu
    have hζN : ζ ^ listLcm a = 1 := (mem_muFinset_iff hN).mp hζ_mu
    rw [neg_add, zpow_add₀ hζ_ne, zpow_neg ζ (listLcm a : ℤ), zpow_natCast, hζN, inv_one, mul_one]
  exact (isQuasiPolynomialOfDegLe_iff_exists_periodic (a.length - 1)
    (fun k ↦ (restrictedPartition a k : ℂ))).mpr
    ⟨w, hw_per, fun k ↦ restrictedPartition_sum_exchange ha hne k⟩

/-- Exact root-of-unity Fourier expansion of `restrictedPartitionCoeff a j` on `ℤ`:
`c_j(k) = ∑_{ζ ∈ μ_N, j < s_ζ} γ_{ζ, j} ζ^{-k}` for all `j < a.length` and `k : ℤ`. -/
theorem restrictedPartitionCoeff_eq_sum_localFourierCoeff {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hne : a ≠ []) {j : ℕ} (hj : j < a.length) (k : ℤ) :
    restrictedPartitionCoeff a j k =
      ∑ ζ ∈ (muFinset (listLcm a)).filter (fun ζ ↦ j < divMultiplicity a (orderOf ζ)),
        localFourierCoeff a ζ j * ζ ^ (-k) := by
  have hN : 0 < listLcm a := listLcm_pos ha
  let w : ℕ → ℤ → ℂ := fun i m ↦
    ∑ ζ ∈ (muFinset (listLcm a)).filter (fun ζ ↦ i < divMultiplicity a (orderOf ζ)),
      localFourierCoeff a ζ i * ζ ^ (-m)
  have hw_per : ∀ i ≤ a.length - 1, IsPeriodicZ (w i) := fun i _ ↦ by
    refine ⟨listLcm a, hN, fun m ↦ ?_⟩
    dsimp only [w]
    refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
    have hζ_mu : ζ ∈ muFinset (listLcm a) := (Finset.mem_filter.mp hζ).1
    have hζ_ne : ζ ≠ 0 := ne_zero_of_mem_muFinset hN hζ_mu
    have hζN : ζ ^ listLcm a = 1 := (mem_muFinset_iff hN).mp hζ_mu
    rw [neg_add, zpow_add₀ hζ_ne, zpow_neg ζ (listLcm a : ℤ), zpow_natCast, hζN, inv_one, mul_one]
  rw [restrictedPartitionCoeff_def]
  exact quasiPolyCoeff_eq_of_expansion w hw_per
    (fun m ↦ restrictedPartition_sum_exchange ha hne m) (by omega) k

/-- Quasi-polynomial coefficient expansion of `restrictedPartition a k` for `a ≠ []` with positive
entries: `(restrictedPartition a k : ℂ) = ∑ j ∈ Finset.range a.length, c_j(k) k^j`. -/
theorem restrictedPartition_eq_sum_restrictedPartitionCoeff {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hne : a ≠ []) (k : ℕ) :
    (restrictedPartition a k : ℂ) =
      ∑ j ∈ Finset.range a.length, restrictedPartitionCoeff a j (k : ℤ) * (k : ℂ) ^ j := by
  have hlen : 1 ≤ a.length := List.length_pos_of_ne_nil hne
  have hdeg := isQuasiPolynomialOfDegLe_restrictedPartition ha hne
  simpa only [restrictedPartitionCoeff_def, Nat.sub_add_cancel hlen] using
    sum_quasiPolyCoeff_mul_pow_eq hdeg k

private lemma sum_filter_localFourierCoeff_mul_zpow (a : List ℕ) (j : ℕ) (k : ℤ) :
    ∑ ζ ∈ (muFinset (listLcm a)).filter (fun ζ ↦ j < divMultiplicity a (orderOf ζ)),
        localFourierCoeff a ζ j * ζ ^ (-k) =
      ∑ ζ ∈ muFinset (listLcm a), localFourierCoeff a ζ j * ζ ^ (-k) := by
  refine Finset.sum_filter_of_ne (f := fun ζ : ℂ ↦ localFourierCoeff a ζ j * ζ ^ (-k))
    (p := fun ζ : ℂ ↦ j < divMultiplicity a (orderOf ζ)) fun ζ _ hne0 ↦ ?_
  by_contra hle
  rw [localFourierCoeff_eq_zero_of_le (not_lt.mp hle), zero_mul] at hne0
  exact hne0 rfl

/-- On `μ_N` (`N = listLcm a`), the discrete Fourier coefficient of
`restrictedPartitionCoeff a j` (`j < a.length`) equals `localFourierCoeff a ζ j`. -/
theorem discreteFourierCoeff_restrictedPartitionCoeff {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hne : a ≠ []) {j : ℕ} (hj : j < a.length) {ζ : ℂ} (hζ : ζ ∈ muFinset (listLcm a)) :
    discreteFourierCoeff (listLcm a) (restrictedPartitionCoeff a j) ζ =
      localFourierCoeff a ζ j := by
  have hN : 0 < listLcm a := listLcm_pos ha
  have hexp : ∀ k : ℤ, restrictedPartitionCoeff a j k =
      ∑ η ∈ muFinset (listLcm a), localFourierCoeff a η j * η ^ (-k) := fun k ↦ by
    rw [restrictedPartitionCoeff_eq_sum_localFourierCoeff ha hne hj k,
      sum_filter_localFourierCoeff_mul_zpow]
  exact ((discreteFourierCoeff_eq_of_expansion hN hexp).2 ζ hζ).symm

/-- For any nonempty list `a` of positive integers, `restrictedPartition a` is a quasi-polynomial
of exact degree `a.length - 1`. -/
theorem quasiPolyDegree_restrictedPartition {a : List ℕ} (ha : ∀ x ∈ a, 0 < x) (hne : a ≠ []) :
    quasiPolyDegree (fun k ↦ (restrictedPartition a k : ℂ)) =
      ((a.length - 1 : ℕ) : WithBot ℕ) := by
  have hdeg := isQuasiPolynomialOfDegLe_restrictedPartition ha hne
  have hN : 0 < listLcm a := listLcm_pos ha
  have h1mem : (1 : ℂ) ∈ muFinset (listLcm a) := by
    rw [mem_muFinset_iff hN, one_pow]
  have hlen : 1 ≤ a.length := List.length_pos_of_ne_nil hne
  have hfc := discreteFourierCoeff_restrictedPartitionCoeff ha hne
    (by omega : a.length - 1 < a.length) h1mem
  have hne0 : ∃ k : ℤ, restrictedPartitionCoeff a (a.length - 1) k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hc0 : discreteFourierCoeff (listLcm a)
        (restrictedPartitionCoeff a (a.length - 1)) 1 = 0 := by
      simp [discreteFourierCoeff_def, hall]
    rw [hfc] at hc0
    exact localFourierCoeff_one_top_ne_zero ha hne hc0
  refine quasiPolyDegree_eq_of_periodic (fun j ↦ restrictedPartitionCoeff a j)
    (fun j _ ↦ isPeriodicZ_restrictedPartitionCoeff a j) (fun k ↦ ?_) hne0
  simpa only [restrictedPartitionCoeff_def] using sum_quasiPolyCoeff_mul_pow_eq hdeg k

/-- Exact minimum period criterion for `restrictedPartitionCoeff a j`:
`per(c_j) = lcm {ord(ζ) : ζ ∈ μ_N, s_ζ > j ∧ γ_{ζ, j} ≠ 0}`. -/
theorem minPeriodZ_restrictedPartitionCoeff_eq_lcm {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hne : a ≠ []) {j : ℕ} (hj : j < a.length) :
    minPeriodZ (restrictedPartitionCoeff a j) =
      ((muFinset (listLcm a)).filter
        fun ζ ↦ j < divMultiplicity a (orderOf ζ) ∧ localFourierCoeff a ζ j ≠ 0).lcm orderOf := by
  have hN : 0 < listLcm a := listLcm_pos ha
  have hexp : ∀ k : ℤ, restrictedPartitionCoeff a j k =
      ∑ ζ ∈ muFinset (listLcm a), localFourierCoeff a ζ j * ζ ^ (-k) := fun k ↦ by
    rw [restrictedPartitionCoeff_eq_sum_localFourierCoeff ha hne hj k,
      sum_filter_localFourierCoeff_mul_zpow]
  rw [minPeriodZ_eq_lcm_orderOf_of_expansion hN hexp]
  have hset :
      (muFinset (listLcm a)).filter (fun ζ ↦ localFourierCoeff a ζ j ≠ 0) =
        (muFinset (listLcm a)).filter
          (fun ζ ↦ j < divMultiplicity a (orderOf ζ) ∧ localFourierCoeff a ζ j ≠ 0) := by
    ext ζ
    simp only [Finset.mem_filter, localFourierCoeff_ne_zero_iff]
    tauto
  rw [hset]

/-- Exact minimum period criterion in terms of Taylor coefficients of `Φ_ζ(t)`:
`per(c_j) = lcm {ord(ζ) : ζ ∈ μ_N, s_ζ > j ∧ [t^{s_ζ - 1 - j}] Φ_ζ(t) ≠ 0}`. -/
theorem minPeriodZ_restrictedPartitionCoeff_eq_lcm_taylor {a : List ℕ} (ha : ∀ x ∈ a, 0 < x)
    (hne : a ≠ []) {j : ℕ} (hj : j < a.length) :
    minPeriodZ (restrictedPartitionCoeff a j) =
      ((muFinset (listLcm a)).filter fun ζ ↦
        j < divMultiplicity a (orderOf ζ) ∧
          PowerSeries.coeff (divMultiplicity a (orderOf ζ) - 1 - j)
            (TauCeti.taylorSeries (phiFun a ζ) 0) ≠ 0).lcm orderOf := by
  rw [minPeriodZ_restrictedPartitionCoeff_eq_lcm ha hne hj]
  have hset :
      ((muFinset (listLcm a)).filter
          fun ζ ↦ j < divMultiplicity a (orderOf ζ) ∧ localFourierCoeff a ζ j ≠ 0) =
        (muFinset (listLcm a)).filter fun ζ ↦
          j < divMultiplicity a (orderOf ζ) ∧
            PowerSeries.coeff (divMultiplicity a (orderOf ζ) - 1 - j)
              (TauCeti.taylorSeries (phiFun a ζ) 0) ≠ 0 := by
    ext ζ
    simp only [Finset.mem_filter, localFourierCoeff_ne_zero_iff]
    tauto
  rw [hset]

end Papers.arxiv_2608_02085
