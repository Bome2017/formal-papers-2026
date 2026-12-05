module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "A full $p^{4r}$
   supercongruence tower for a level-three symmetric-cube hypergeometric sequence",
   arXiv:2606.15462, https://arxiv.org/abs/2606.15462. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15462.CuspLaurent
public import Papers.arxiv_2606_15462.Defs
public import Papers.arxiv_2606_15462.HypergeomGrowth
public import Papers.arxiv_2606_15462.ModularParamODE

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Modular Parametrization `∑ B_n t^n = Θ`

This module establishes the weight-six Sturm-bound Ramanujan relations, computes the differential
identities `D t = t u` and `D b = b w`, proves the formal power-series identity
`∑_{n ≥ 0} B_n t(q)^n = Θ(q)` via uniqueness of solutions to the hypergeometric ODE, and deduces
analytic convergence `∑_{n ≥ 0} B_n t(τ)^n = Θ(τ)` for `Im(τ)` sufficiently large.

## Main results

* `Papers.«arxiv-2606.15462».psD_tSeriesQ`: `D t(q) = t(q) u(q)`.
* `Papers.«arxiv-2606.15462».prop_modparam_powerSeries`: formal power-series identity
  `∑_{n ≥ 0} B_n t(q)^n = Θ(q)`.
* `Papers.«arxiv-2606.15462».prop_modparam_analytic`: analytic identity
  `∑_{n ≥ 0} B_n t(τ)^n = Θ(τ)` for `Im(τ)` sufficiently large.

## Source correspondence

* Section 2, Proposition 2.1 (`prop:modparam`)
  (`a395287_full_p4r_tower_arxiv_v1_3.tex`, `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane PowerSeries Filter
open scoped Manifold MatrixGroups ModularForm Topology ArithmeticFunction

namespace Papers.arxiv_2606_15462

/-- Logarithmic derivative identity `D t(q) = t(q) u(q)` in `ℚ⟦X⟧`. -/
theorem psD_tSeriesQ :
    psD (tSeries.map (Int.castRingHom ℚ)) = tSeries.map (Int.castRingHom ℚ) * uSeriesQ := by
  apply PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  have hid : Derivative.normalizedDerivOfComplex hauptmodulT = hauptmodulT * ⇑uMF := by
    ext τ
    rw [Pi.mul_apply, mul_comm]
    exact (div_eq_iff (hauptmodulT_ne_zero τ)).mp (normalizedDeriv_hauptmodulT_div τ)
  have h1 : (1 : ℝ) ∈ gamma0Three.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma0_map 3
  have hau : AnalyticAt ℂ (cuspFunction 1 ⇑uMF) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero uMF one_pos h1
  have hq := congrArg (qExpansion 1) hid
  rw [qExpansion_normalizedDeriv_hauptmodulT,
    UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_t hau,
    qExpansion_tSeries_eq, qExpansion_uMF_eq] at hq
  have htm : tSeries.map (Int.castRingHom ℂ) =
      (tSeries.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    ext n; simp
  have hpsD_t : psD ((tSeries.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) =
      (psD (tSeries.map (Int.castRingHom ℚ))).map (algebraMap ℚ ℂ) := by
    ext n; simp [coeff_psD]
  rw [htm, hpsD_t, ← map_mul] at hq
  exact hq

private lemma coeff_mul_le_three (A B : PowerSeries ℚ) :
    (A * B).coeff 0 = A.coeff 0 * B.coeff 0 ∧
      (A * B).coeff 1 = A.coeff 0 * B.coeff 1 + A.coeff 1 * B.coeff 0 ∧
      (A * B).coeff 2 =
        A.coeff 0 * B.coeff 2 + A.coeff 1 * B.coeff 1 + A.coeff 2 * B.coeff 0 ∧
      (A * B).coeff 3 =
        A.coeff 0 * B.coeff 3 + A.coeff 1 * B.coeff 2 +
          A.coeff 2 * B.coeff 1 + A.coeff 3 * B.coeff 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num

private theorem sturm_weight6_combo (c₁ c₂ c₃ c₄ : ℚ)
    (h0 : c₁ + c₂ + c₃ = 0)
    (h1 : 24 * c₁ + 240 * c₂ + 27 * (c₁ + c₂ + c₃) + c₄ = 0)
    (h2 : 216 * c₁ + 2160 * c₂ + 27 * (24 * c₁ + 240 * c₂) + 36 * c₄ = 0)
    (h3 : (888 * c₁ + 6720 * c₂ + 240 * c₃) +
      27 * ((216 * c₁ + 2160 * c₂) + 12 * (24 * c₁ + 240 * c₂)) + 594 * c₄ = 0) :
    let E := c₁ • uSeriesQ ^ 2 + c₂ • e4_1SeriesQ + c₃ • e4_3SeriesQ
    E + (27 : ℚ) • (tSeries.map (Int.castRingHom ℚ) * E) +
      c₄ • (tSeries.map (Int.castRingHom ℚ) * uSeriesQ ^ 2) = 0 := by
  intro E
  let uSq : ModularForm gamma0Three 4 := uMF.mul uMF
  let F4 : ModularForm gamma0Three 4 :=
    (c₁ : ℂ) • uSq + (c₂ : ℂ) • e4Level1MF + (c₃ : ℂ) • e4Level3MF
  let F6a : ModularForm gamma0Three (4 + 6) :=
    F4.mul (etaThetaSqMF + (27 : ℂ) • etaTThetaSqMF)
  let F6b : ModularForm gamma0Three 10 := etaTThetaSqMF.mul uSq
  let F6 : ModularForm gamma0Three (4 + 6) := F6a + (c₄ : ℂ) • F6b.mcast (by ring)
  have h1p : (1 : ℝ) ∈ gamma0Three.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma0_map 3
  have ha_mf : ∀ {k : ℤ} (g : ModularForm gamma0Three k),
      AnalyticAt ℂ (cuspFunction 1 ⇑g) 0 :=
    fun g ↦ ModularFormClass.analyticAt_cuspFunction_zero g one_pos h1p
  have hq_uSq : qExpansion 1 ⇑uSq = (uSeriesQ ^ 2).map (algebraMap ℚ ℂ) := by
    have hcoe : (⇑uSq : ℍ → ℂ) = ⇑uMF * ⇑uMF := ModularForm.coe_mul uMF uMF
    rw [hcoe, UpperHalfPlane.qExpansion_mul (ha_mf uMF) (ha_mf uMF),
      qExpansion_uMF_eq, sq, map_mul]
  have hqF4 : qExpansion 1 ⇑F4 = E.map (algebraMap ℚ ℂ) := by
    dsimp only [F4]
    rw [FunLike.coe_add, UpperHalfPlane.qExpansion_add (ha_mf _) (ha_mf _),
      FunLike.coe_add, UpperHalfPlane.qExpansion_add (ha_mf _) (ha_mf _),
      FunLike.coe_smul, UpperHalfPlane.qExpansion_smul (ha_mf _) _,
      FunLike.coe_smul, UpperHalfPlane.qExpansion_smul (ha_mf _) _,
      FunLike.coe_smul, UpperHalfPlane.qExpansion_smul (ha_mf _) _,
      hq_uSq, qExpansion_e4Level1MF_eq, qExpansion_e4Level3MF_eq]
    have hsm : ∀ (c : ℚ) (S : PowerSeries ℚ),
        (c : ℂ) • S.map (algebraMap ℚ ℂ) = (c • S).map (algebraMap ℚ ℂ) := fun c S ↦ by
      ext n
      simp only [PowerSeries.coeff_smul, PowerSeries.coeff_map, smul_eq_mul, map_mul, eq_ratCast]
    rw [hsm, hsm, hsm, ← map_add, ← map_add]
  have hqF6 : qExpansion 1 ⇑F6 =
      (E * ((thetaSeriesQ.map (Int.castRingHom ℚ)) ^ 2 +
        (27 : ℚ) • (tSeries.map (Int.castRingHom ℚ) *
          (thetaSeriesQ.map (Int.castRingHom ℚ)) ^ 2)) +
        c₄ • (tSeries.map (Int.castRingHom ℚ) *
          (thetaSeriesQ.map (Int.castRingHom ℚ)) ^ 2 * uSeriesQ ^ 2)).map (algebraMap ℚ ℂ) := by
    have hcoe_a : (⇑F6a : ℍ → ℂ) = ⇑F4 * ⇑(etaThetaSqMF + (27 : ℂ) • etaTThetaSqMF) :=
      ModularForm.coe_mul _ _
    have hcoe_m : (⇑(F6b.mcast (by ring) : ModularForm gamma0Three (4 + 6)) : ℍ → ℂ) =
        ⇑etaTThetaSqMF * ⇑uSq := by
      ext τ
      rw [ModularForm.mcast_apply (by ring) F6b rfl τ]
      exact congrFun (ModularForm.coe_mul etaTThetaSqMF uSq) τ
    dsimp only [F6]
    rw [FunLike.coe_add, UpperHalfPlane.qExpansion_add (ha_mf _) (ha_mf _),
      FunLike.coe_smul, UpperHalfPlane.qExpansion_smul (ha_mf _) _,
      hcoe_a, UpperHalfPlane.qExpansion_mul (ha_mf F4) (ha_mf _),
      hcoe_m, UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_etaTThetaSq (ha_mf uSq),
      hqF4, FunLike.coe_add, UpperHalfPlane.qExpansion_add (ha_mf _) (ha_mf _),
      FunLike.coe_smul, UpperHalfPlane.qExpansion_smul (ha_mf _) _,
      qExpansion_etaThetaSqMF_eq, qExpansion_etaTThetaSqMF_eq, hq_uSq]
    have htm : tSeries.map (Int.castRingHom ℂ) =
        (tSeries.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      ext n; simp
    have hθm : thetaSeriesQ.map (Int.castRingHom ℂ) =
        (thetaSeriesQ.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      ext n; simp
    have hsm : ∀ (c : ℚ) (S : PowerSeries ℚ),
        (c : ℂ) • S.map (algebraMap ℚ ℂ) = (c • S).map (algebraMap ℚ ℂ) := fun c S ↦ by
      ext n
      simp only [PowerSeries.coeff_smul, PowerSeries.coeff_map, smul_eq_mul, map_mul, eq_ratCast]
    have h27 : (27 : ℂ) = ((27 : ℚ) : ℂ) := by norm_num
    rw [htm, hθm, h27, ← map_pow, ← map_mul, hsm 27 _, ← map_add, ← map_mul,
      ← map_mul, hsm c₄ _, ← map_add]
  have hF6_zero : F6 = 0 := by
    refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
    have hcard : Nat.card (𝒮ℒ ⧸ gamma0Three.subgroupOf 𝒮ℒ) = 4 := by
      rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
        MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
        Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
        Subgroup.relIndex_top_right, CongruenceSubgroup.Gamma0_prime_index 3 (by decide)]
    have hw : gamma0Three.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 3
    rw [hcard] at hi
    rw [hw]
    have hi3 : i ≤ 3 := by omega
    rw [hqF6, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, PowerSeries.coeff_map, map_zero]
    suffices hsuff :
        (E * ((thetaSeriesQ.map (Int.castRingHom ℚ)) ^ 2 +
          (27 : ℚ) • (tSeries.map (Int.castRingHom ℚ) *
            (thetaSeriesQ.map (Int.castRingHom ℚ)) ^ 2)) +
          c₄ • (tSeries.map (Int.castRingHom ℚ) *
            (thetaSeriesQ.map (Int.castRingHom ℚ)) ^ 2 * uSeriesQ ^ 2)).coeff i = 0 by
      rw [hsuff, map_zero]
    set T : PowerSeries ℚ := tSeries.map (Int.castRingHom ℚ)
    set Θ : PowerSeries ℚ := thetaSeriesQ.map (Int.castRingHom ℚ)
    set F : PowerSeries ℚ := E + (27 : ℚ) • (T * E) + c₄ • (T * uSeriesQ ^ 2)
    have hfac : E * (Θ ^ 2 + (27 : ℚ) • (T * Θ ^ 2)) + c₄ • (T * Θ ^ 2 * uSeriesQ ^ 2) =
        F * Θ ^ 2 := by
      simp only [F, Algebra.smul_def]
      ring
    rw [hfac]
    have hu0 : uSeriesQ.coeff 0 = 1 := by
      rw [uSeriesQ_def, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
        smul_eq_mul, coeff_e2_1SeriesQ, e2_3SeriesQ_coeff]; norm_num
    have hu1 : uSeriesQ.coeff 1 = 12 := by
      rw [uSeriesQ_def, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
        smul_eq_mul, coeff_e2_1SeriesQ, e2_3SeriesQ_coeff]
      simp [ArithmeticFunction.sigma_apply]; norm_num
    have hu2 : uSeriesQ.coeff 2 = 36 := by
      rw [uSeriesQ_def, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
        smul_eq_mul, coeff_e2_1SeriesQ, e2_3SeriesQ_coeff]
      simp [ArithmeticFunction.sigma_apply, show (2 : ℕ).divisors = {1, 2} from by decide]
      norm_num
    have hu3 : uSeriesQ.coeff 3 = 12 := by
      rw [uSeriesQ_def, PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
        smul_eq_mul, coeff_e2_1SeriesQ, e2_3SeriesQ_coeff]
      simp [ArithmeticFunction.sigma_apply, show (3 : ℕ).divisors = {1, 3} from by decide]
      norm_num
    have ht0 : T.coeff 0 = 0 := by simp [T]
    have ht1 : T.coeff 1 = 1 := by simp [T]
    have hTu := coeff_mul_le_three T uSeriesQ
    have hDT2 := congrArg (PowerSeries.coeff 2) psD_tSeriesQ
    have hDT3 := congrArg (PowerSeries.coeff 3) psD_tSeriesQ
    change (psD T).coeff 2 = (T * uSeriesQ).coeff 2 at hDT2
    change (psD T).coeff 3 = (T * uSeriesQ).coeff 3 at hDT3
    rw [coeff_psD, hTu.2.2.1, ht0, ht1, hu0, hu1, hu2] at hDT2
    have ht2 : T.coeff 2 = 12 := by norm_num at hDT2; linarith
    rw [coeff_psD, hTu.2.2.2, ht0, ht1, ht2, hu0, hu1, hu2, hu3] at hDT3
    have ht3 : T.coeff 3 = 90 := by norm_num at hDT3; linarith
    have huu := coeff_mul_le_three uSeriesQ uSeriesQ
    rw [← sq] at huu
    have hu2_0 : (uSeriesQ ^ 2).coeff 0 = 1 := by rw [huu.1, hu0]; norm_num
    have hu2_1 : (uSeriesQ ^ 2).coeff 1 = 24 := by rw [huu.2.1, hu0, hu1]; norm_num
    have hu2_2 : (uSeriesQ ^ 2).coeff 2 = 216 := by rw [huu.2.2.1, hu0, hu1, hu2]; norm_num
    have hu2_3 : (uSeriesQ ^ 2).coeff 3 = 888 := by
      rw [huu.2.2.2, hu0, hu1, hu2, hu3]; norm_num
    have he41_0 : e4_1SeriesQ.coeff 0 = 1 := by simp
    have he41_1 : e4_1SeriesQ.coeff 1 = 240 := by
      simp [ArithmeticFunction.sigma_apply]
    have he41_2 : e4_1SeriesQ.coeff 2 = 2160 := by
      simp [ArithmeticFunction.sigma_apply, show (2 : ℕ).divisors = {1, 2} from by decide]
      norm_num
    have he41_3 : e4_1SeriesQ.coeff 3 = 6720 := by
      simp [ArithmeticFunction.sigma_apply, show (3 : ℕ).divisors = {1, 3} from by decide]
      norm_num
    have he43_0 : e4_3SeriesQ.coeff 0 = 1 := by simp [e4_3SeriesQ_coeff]
    have he43_1 : e4_3SeriesQ.coeff 1 = 0 := by simp [e4_3SeriesQ_coeff]
    have he43_2 : e4_3SeriesQ.coeff 2 = 0 := by simp [e4_3SeriesQ_coeff]
    have he43_3 : e4_3SeriesQ.coeff 3 = 240 := by
      simp [e4_3SeriesQ_coeff, ArithmeticFunction.sigma_apply]
    have hE0 : E.coeff 0 = c₁ + c₂ + c₃ := by
      dsimp only [E]
      simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, hu2_0, he41_0, he43_0]; ring
    have hE1 : E.coeff 1 = 24 * c₁ + 240 * c₂ := by
      dsimp only [E]
      simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, hu2_1, he41_1, he43_1]; ring
    have hE2 : E.coeff 2 = 216 * c₁ + 2160 * c₂ := by
      dsimp only [E]
      simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, hu2_2, he41_2, he43_2]; ring
    have hE3 : E.coeff 3 = 888 * c₁ + 6720 * c₂ + 240 * c₃ := by
      dsimp only [E]
      simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, hu2_3, he41_3, he43_3]; ring
    have hTE := coeff_mul_le_three T E
    have hTu2 := coeff_mul_le_three T (uSeriesQ ^ 2)
    have hF0 : F.coeff 0 = 0 := by
      simp only [F, map_add, PowerSeries.coeff_smul, smul_eq_mul, hTE.1, hTu2.1,
        ht0, hE0, zero_mul, mul_zero, add_zero]
      exact h0
    have hF1 : F.coeff 1 = 0 := by
      simp only [F, map_add, PowerSeries.coeff_smul, smul_eq_mul, hTE.2.1, hTu2.2.1,
        ht0, ht1, hE0, hE1, hu2_0]
      linear_combination h1
    have hF2 : F.coeff 2 = 0 := by
      simp only [F, map_add, PowerSeries.coeff_smul, smul_eq_mul, hTE.2.2.1, hTu2.2.2.1,
        ht0, ht1, ht2, hE0, hE1, hE2, hu2_0, hu2_1]
      linear_combination 324 * h0 + h2
    have hF3 : F.coeff 3 = 0 := by
      simp only [F, map_add, PowerSeries.coeff_smul, smul_eq_mul, hTE.2.2.2, hTu2.2.2.2,
        ht0, ht1, ht2, ht3, hE0, hE1, hE2, hE3, hu2_0, hu2_1, hu2_2]
      linear_combination 2430 * h0 + h3
    have hF_le : ∀ j ≤ 3, F.coeff j = 0 := fun j hj ↦ by
      interval_cases j <;> assumption
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk3 : k ≤ 3 := by
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    rw [hF_le k hk3, zero_mul]
  have hθ2_unit : IsUnit ((thetaSeriesQ.map (Int.castRingHom ℚ)) ^ 2) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        coeff_thetaSeriesQ_zero]
      norm_num)).pow 2
  refine hθ2_unit.mul_right_cancel ?_
  rw [zero_mul]
  apply PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  have hq0 : qExpansion 1 ⇑F6 = 0 := by
    rw [hF6_zero, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
  rw [hqF6] at hq0
  rw [map_zero, ← hq0]
  congr 1
  simp only [Algebra.smul_def, map_ofNat]
  ring

private theorem ramanujan_rel_one :
    ((1 / 3 : ℚ) • uSeriesQ ^ 2 + (1 / 24 : ℚ) • e4_1SeriesQ - (3 / 8 : ℚ) • e4_3SeriesQ) +
      (27 : ℚ) • (tSeries.map (Int.castRingHom ℚ) *
        ((1 / 3 : ℚ) • uSeriesQ ^ 2 + (1 / 24 : ℚ) • e4_1SeriesQ - (3 / 8 : ℚ) • e4_3SeriesQ)) -
      (18 : ℚ) • (tSeries.map (Int.castRingHom ℚ) * uSeriesQ ^ 2) = 0 := by
  have h := sturm_weight6_combo (1 / 3) (1 / 24) (-3 / 8) (-18) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  dsimp only at h
  rw [← h]
  simp only [Algebra.smul_def, neg_div, map_neg, map_ofNat]
  ring

private theorem ramanujan_rel_two :
    (-(1 / 48 : ℚ) • uSeriesQ ^ 2 - (1 / 96 : ℚ) • e4_1SeriesQ + (1 / 32 : ℚ) • e4_3SeriesQ) +
      (27 : ℚ) • (tSeries.map (Int.castRingHom ℚ) *
        (-(1 / 48 : ℚ) • uSeriesQ ^ 2 - (1 / 96 : ℚ) • e4_1SeriesQ + (1 / 32 : ℚ) • e4_3SeriesQ)) +
      (3 : ℚ) • (tSeries.map (Int.castRingHom ℚ) * uSeriesQ ^ 2) = 0 := by
  have h := sturm_weight6_combo (-1 / 48) (-1 / 96) (1 / 32) 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  dsimp only at h
  rw [← h]
  simp only [Algebra.smul_def, neg_div, map_neg, map_ofNat]
  ring

private theorem psD_uSeriesQ_and_wSeriesQ :
    (psD uSeriesQ - (2 : ℚ) • (uSeriesQ * wSeriesQ) =
      (1 / 3 : ℚ) • uSeriesQ ^ 2 + (1 / 24 : ℚ) • e4_1SeriesQ - (3 / 8 : ℚ) • e4_3SeriesQ) ∧
    (psD wSeriesQ - wSeriesQ ^ 2 =
      -(1 / 48 : ℚ) • uSeriesQ ^ 2 - (1 / 96 : ℚ) • e4_1SeriesQ + (1 / 32 : ℚ) • e4_3SeriesQ) := by
  have he1 : e2_1SeriesQ = uSeriesQ + (12 : ℚ) • wSeriesQ := by
    rw [uSeriesQ_def, wSeriesQ_def]; ext n; simp; ring
  have he3 : e2_3SeriesQ = uSeriesQ + (4 : ℚ) • wSeriesQ := by
    rw [uSeriesQ_def, wSeriesQ_def]; ext n; simp; ring
  have hd1 := psD_e2_1SeriesQ
  have hd3 := psD_e2_3SeriesQ
  rw [he1, psD_add, psD_smul] at hd1
  rw [he3, psD_add, psD_smul] at hd3
  have hsq1 : (uSeriesQ + (12 : ℚ) • wSeriesQ) ^ 2 =
      uSeriesQ ^ 2 + (24 : ℚ) • (uSeriesQ * wSeriesQ) + (144 : ℚ) • wSeriesQ ^ 2 := by
    rw [sq, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, smul_smul, mul_comm wSeriesQ uSeriesQ]
    ext k; simp only [sq, map_add, PowerSeries.coeff_smul, smul_eq_mul]; ring
  have hsq3 : (uSeriesQ + (4 : ℚ) • wSeriesQ) ^ 2 =
      uSeriesQ ^ 2 + (8 : ℚ) • (uSeriesQ * wSeriesQ) + (16 : ℚ) • wSeriesQ ^ 2 := by
    rw [sq, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, smul_smul, mul_comm wSeriesQ uSeriesQ]
    ext k; simp only [sq, map_add, PowerSeries.coeff_smul, smul_eq_mul]; ring
  rw [hsq1] at hd1
  rw [hsq3] at hd3
  constructor
  · ext n
    have h1 := congrArg (PowerSeries.coeff n) hd1
    have h3 := congrArg (PowerSeries.coeff n) hd3
    simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul] at h1 h3 ⊢
    linear_combination (3 : ℚ) / 2 * h3 - (1 / 2 : ℚ) * h1
  · ext n
    have h1 := congrArg (PowerSeries.coeff n) hd1
    have h3 := congrArg (PowerSeries.coeff n) hd3
    simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul] at h1 h3 ⊢
    linear_combination (1 / 8 : ℚ) * h1 - (1 / 8 : ℚ) * h3

private theorem psD_bSeriesQ :
    psD (bSeries.map (Int.castRingHom ℚ)) = bSeries.map (Int.castRingHom ℚ) * wSeriesQ := by
  apply PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  let wFun : ℍ → ℂ := fun τ ↦ (1 / 8 : ℂ) *
    (EisensteinSeries.E2 τ - EisensteinSeries.E2 (TauCeti.scaleGL 3 • τ))
  have hper : Function.Periodic (wFun ∘ ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      have him3 : 0 < (3 * z).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 3) hz
      have him31 : 0 < (3 * (z + 1)).im := by
        simpa using mul_pos (by norm_num : (0 : ℝ) < 3) hz1
      have h1p : EisensteinSeries.E2 (ofComplex (z + 1)) = EisensteinSeries.E2 (ofComplex z) :=
        EisensteinSeries.E2_periodic z
      have he3 : EisensteinSeries.E2 (ofComplex (3 * (z + 1))) =
          EisensteinSeries.E2 (ofComplex (3 * z)) := by
        calc EisensteinSeries.E2 (ofComplex (3 * (z + 1)))
          _ = EisensteinSeries.E2 (ofComplex ((3 * z + 2) + 1)) := by
              rw [show (3 * (z + 1) : ℂ) = (3 * z + 2) + 1 by ring]
          _ = EisensteinSeries.E2 (ofComplex (3 * z + 2)) := EisensteinSeries.E2_periodic _
          _ = EisensteinSeries.E2 (ofComplex ((3 * z + 1) + 1)) := by
              rw [show (3 * z + 2 : ℂ) = (3 * z + 1) + 1 by ring]
          _ = EisensteinSeries.E2 (ofComplex (3 * z + 1)) := EisensteinSeries.E2_periodic _
          _ = EisensteinSeries.E2 (ofComplex (3 * z)) := EisensteinSeries.E2_periodic (3 * z)
      have hsc : TauCeti.scaleGL 3 • ofComplex z = ofComplex (3 * z) := by
        apply UpperHalfPlane.ext
        rw [TauCeti.coe_scaleGL_smul, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
          UpperHalfPlane.ofComplex_apply_of_im_pos him3]
        push_cast; ring
      have hsc1 : TauCeti.scaleGL 3 • ofComplex (z + 1) = ofComplex (3 * (z + 1)) := by
        apply UpperHalfPlane.ext
        rw [TauCeti.coe_scaleGL_smul, UpperHalfPlane.ofComplex_apply_of_im_pos hz1,
          UpperHalfPlane.ofComplex_apply_of_im_pos him31]
        push_cast; ring
      dsimp only [wFun, Function.comp_apply]
      rw [h1p, hsc1, hsc, he3]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz1),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz)]
  have hdiff3 : MDiff (fun τ : ℍ ↦ EisensteinSeries.E2 (TauCeti.scaleGL 3 • τ)) :=
    _root_.E2_mdifferentiable.comp (UpperHalfPlane.mdifferentiable_smul TauCeti.val_det_scaleGL_pos)
  have hdiff : MDiff wFun :=
    (MDifferentiable.sub _root_.E2_mdifferentiable hdiff3).const_smul (1 / 8 : ℂ)
  have hbdd : UpperHalfPlane.IsBoundedAtImInfty wFun := by
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    obtain ⟨c1, A1, hA1⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp
      (by simpa using TauCeti.EisensteinSeries.isBoundedAtImInfty_E2_slash 1 :
        UpperHalfPlane.IsBoundedAtImInfty EisensteinSeries.E2)
    refine ⟨(1 / 8 : ℝ) * (c1 + c1), max A1 (A1 / 3), fun τ hτ ↦ ?_⟩
    have h1b := hA1 τ ((le_max_left _ _).trans hτ)
    have h3b := hA1 (TauCeti.scaleGL 3 • τ) (by
      have hle : A1 / 3 ≤ τ.im := (le_max_right _ _).trans hτ
      have him3 : (TauCeti.scaleGL 3 • τ : ℍ).im = 3 * τ.im := by
        change ((TauCeti.scaleGL 3 • τ : ℍ) : ℂ).im = 3 * τ.im
        rw [TauCeti.coe_scaleGL_smul]; simp
      linarith)
    calc
      ‖wFun τ‖ = (1 / 8 : ℝ) *
          ‖EisensteinSeries.E2 τ - EisensteinSeries.E2 (TauCeti.scaleGL 3 • τ)‖ := by
        simp [wFun]
      _ ≤ (1 / 8 : ℝ) *
            (‖EisensteinSeries.E2 τ‖ + ‖EisensteinSeries.E2 (TauCeti.scaleGL 3 • τ)‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (1 / 8 : ℝ) * (c1 + c1) := by gcongr
  have haw : AnalyticAt ℂ (cuspFunction 1 wFun) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hdiff hbdd
  have hw_qexp : qExpansion 1 wFun = wSeriesQ.map (algebraMap ℚ ℂ) := by
    have hsum : ∀ τ : ℍ, HasSum (fun k : ℕ ↦
        (algebraMap ℚ ℂ) (wSeriesQ.coeff k) * Function.Periodic.qParam 1 τ ^ k) (wFun τ) := by
      intro τ
      have h1s := EisensteinSeries.hasSum_qExpansion_E2 τ
      have h3s := EisensteinSeries.hasSum_qExpansion_E2 (TauCeti.scaleGL 3 • τ)
      have hq3 : Complex.exp (2 * Real.pi * Complex.I * ((TauCeti.scaleGL 3 • τ : ℍ) : ℂ)) =
          Function.Periodic.qParam 1 τ ^ 3 := by
        rw [TauCeti.coe_scaleGL_smul, Function.Periodic.qParam, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hq3] at h3s
      have hinj : Function.Injective (fun m : ℕ ↦ 3 * m) := fun m₁ m₂ h ↦ by dsimp at h; omega
      let g3 : ℕ → ℂ := fun k ↦
        (if 3 ∣ k then (if k / 3 = 0 then (1 : ℂ)
          else (-24 : ℂ) * ((ArithmeticFunction.sigma 1 (k / 3) : ℕ) : ℂ)) else 0) *
          Function.Periodic.qParam 1 τ ^ k
      have h3s' : HasSum g3 (EisensteinSeries.E2 (TauCeti.scaleGL 3 • τ)) := by
        rw [← hinj.hasSum_iff (f := g3)]
        · refine h3s.congr_fun fun m ↦ ?_
          have hmdiv : 3 * m / 3 = m := Nat.mul_div_right m (by decide : 0 < 3)
          have hpow : (Function.Periodic.qParam 1 τ ^ 3) ^ m =
              Function.Periodic.qParam 1 τ ^ (3 * m) := by rw [← pow_mul]
          dsimp only [g3, Function.comp_apply]
          simp only [dvd_mul_right, ite_true, hmdiv, hpow, smul_eq_mul]
        · intro k hk
          have hk3 : ¬ 3 ∣ k := fun ⟨m, hm⟩ ↦ hk ⟨m, hm.symm⟩
          simp [g3, hk3]
      have hsub := (h1s.sub h3s').mul_left (1 / 8 : ℂ)
      refine hsub.congr_fun fun k ↦ ?_
      dsimp only [g3]
      rw [wSeriesQ_def, PowerSeries.coeff_smul, map_sub, e2_1SeriesQ_def,
        PowerSeries.coeff_mk, e2_3SeriesQ_coeff, smul_eq_mul, map_mul, map_div₀, map_one,
        map_ofNat, Function.Periodic.qParam]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk3 : 3 ∣ k
        · obtain ⟨m, rfl⟩ := hk3
          have hm0 : m ≠ 0 := by omega
          have hdiv : 3 * m / 3 = m := Nat.mul_div_right m (by decide : 0 < 3)
          simp only [hk0, ↓reduceIte, dvd_mul_right, hdiv, hm0, smul_eq_mul]
          push_cast; norm_num; ring
        · simp only [hk0, ↓reduceIte, hk3, smul_eq_mul, zero_mul, sub_zero]
          push_cast; norm_num; ring
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_map]
    exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos haw hsum n).symm
  have hid : Derivative.normalizedDerivOfComplex etaQuotientB = etaQuotientB * wFun :=
    funext normalizedDeriv_etaQuotientB_eq
  have hq := congrArg (qExpansion 1) hid
  rw [qExpansion_normalizedDeriv_etaQuotientB,
    UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_b haw,
    qExpansion_bSeries_eq, hw_qexp] at hq
  have hbm : bSeries.map (Int.castRingHom ℂ) =
      (bSeries.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    ext n; simp
  have hpsD_map : psD ((bSeries.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) =
      (psD (bSeries.map (Int.castRingHom ℚ))).map (algebraMap ℚ ℂ) := by
    ext n; simp [coeff_psD]
  rw [hbm, hpsD_map, ← map_mul] at hq
  exact hq

private noncomputable def odeOp (f : PowerSeries ℚ) : PowerSeries ℚ :=
  let T := tSeries.map (Int.castRingHom ℚ)
  (1 + (27 : ℚ) • T) * (uSeriesQ ^ 2 * psD (psD f) - uSeriesQ * psD uSeriesQ * psD f) +
    (18 : ℚ) • (T * uSeriesQ ^ 3 * psD f) + (3 : ℚ) • (T * uSeriesQ ^ 4 * f)

private theorem odeOp_sub (f g : PowerSeries ℚ) :
    odeOp (f - g) = odeOp f - odeOp g := by
  simp only [odeOp, psD_sub, mul_sub, smul_sub]
  abel

private theorem odeOp_eq_zero_imp_eq_zero {f : PowerSeries ℚ} (h0 : f.coeff 0 = 0)
    (hode : odeOp f = 0) : f = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact h0
    | succ m =>
      have hn : (odeOp f).coeff (m + 1) = 0 := by rw [hode, map_zero]
      have hT0 : (tSeries.map (Int.castRingHom ℚ)).coeff 0 = 0 := by
        rw [PowerSeries.coeff_map, coeff_tSeries_zero, map_zero]
      have he1_0 : e2_1SeriesQ.coeff 0 = 1 := by simp [e2_1SeriesQ_def]
      have he3_0 : e2_3SeriesQ.coeff 0 = 1 := by simp [e2_3SeriesQ_coeff]
      have hu0 : uSeriesQ.coeff 0 = 1 := by
        rw [uSeriesQ_def, PowerSeries.coeff_smul, map_sub, smul_eq_mul,
          PowerSeries.coeff_smul, smul_eq_mul, he3_0, he1_0]
        norm_num
      have hDu0 : (psD uSeriesQ).coeff 0 = 0 := by simp [coeff_psD]
      have hsplit : (odeOp f).coeff (m + 1) = ((m + 1 : ℚ) ^ 2) * f.coeff (m + 1) := by
        dsimp only [odeOp]
        simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul]
        have hterm1 : ((1 + (27 : ℚ) • tSeries.map (Int.castRingHom ℚ)) *
            (uSeriesQ ^ 2 * psD (psD f) - uSeriesQ * psD uSeriesQ * psD f)).coeff (m + 1) =
            ((m + 1 : ℚ) ^ 2) * f.coeff (m + 1) := by
          rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, m + 1)]
          · have hc0 : (1 + (27 : ℚ) • tSeries.map (Int.castRingHom ℚ)).coeff 0 = 1 := by
              rw [map_add, PowerSeries.coeff_smul, smul_eq_mul, hT0, mul_zero, add_zero]
              simp
            rw [hc0, one_mul, map_sub]
            have hp1 : (uSeriesQ ^ 2 * psD (psD f)).coeff (m + 1) =
                ((m + 1 : ℚ) ^ 2) * f.coeff (m + 1) := by
              rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, m + 1)]
              · have hu2_0 : (uSeriesQ ^ 2).coeff 0 = 1 := by
                  rw [sq, PowerSeries.coeff_mul, Finset.sum_eq_single (0, 0)]
                  · rw [hu0, mul_one]
                  · intro p hp hpne
                    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
                    exfalso; exact hpne (Prod.ext (by omega) (by omega))
                  · intro hnot
                    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr
                      (zero_add (0 : ℕ))) hnot
                rw [hu2_0, one_mul, coeff_psD, coeff_psD]
                push_cast; ring
              · intro p hp hpne
                have hlt : p.2 < m + 1 := by
                  have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
                  by_contra hge
                  exact hpne (Prod.ext (by omega) (by omega))
                rw [coeff_psD, coeff_psD, ih p.2 hlt]; ring
              · intro hnot
                exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add (m + 1))) hnot
            have hp2 : (uSeriesQ * psD uSeriesQ * psD f).coeff (m + 1) = 0 := by
              rw [PowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun p hp ↦ ?_
              by_cases hp0 : p.1 = 0
              · have hudu0 : (uSeriesQ * psD uSeriesQ).coeff 0 = 0 := by
                  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, 0)]
                  · rw [hDu0, mul_zero]
                  · intro q hq hqne
                    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
                    exfalso; exact hqne (Prod.ext (by omega) (by omega))
                  · intro hnot
                    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr
                      (zero_add (0 : ℕ))) hnot
                rw [hp0, hudu0, zero_mul]
              · have hlt : p.2 < m + 1 := by
                  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
                rw [coeff_psD, ih p.2 hlt]; ring
            rw [hp1, hp2, sub_zero]
          · intro p hp hpne
            have hlt : p.2 < m + 1 := by
              have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
              by_contra hge
              exact hpne (Prod.ext (by omega) (by omega))
            have hsub0 : (uSeriesQ ^ 2 * psD (psD f) - uSeriesQ * psD uSeriesQ * psD f).coeff
                p.2 = 0 := by
              have s1 : (uSeriesQ ^ 2 * psD (psD f)).coeff p.2 = 0 := by
                rw [PowerSeries.coeff_mul]
                refine Finset.sum_eq_zero fun q hq ↦ ?_
                have hltq : q.2 < m + 1 := by
                  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq; omega
                rw [coeff_psD, coeff_psD, ih q.2 hltq]; ring
              have s2 : (uSeriesQ * psD uSeriesQ * psD f).coeff p.2 = 0 := by
                rw [PowerSeries.coeff_mul]
                refine Finset.sum_eq_zero fun q hq ↦ ?_
                have hltq : q.2 < m + 1 := by
                  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq; omega
                rw [coeff_psD, ih q.2 hltq]; ring
              rw [map_sub, s1, s2, sub_self]
            rw [hsub0, mul_zero]
          · intro hnot
            exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add (m + 1))) hnot
        have hterm2 :
            (tSeries.map (Int.castRingHom ℚ) * uSeriesQ ^ 3 * psD f).coeff (m + 1) = 0 := by
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          by_cases hp0 : p.1 = 0
          · have htu0 : (tSeries.map (Int.castRingHom ℚ) * uSeriesQ ^ 3).coeff 0 = 0 := by
              rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, 0)]
              · rw [hT0, zero_mul]
              · intro q hq hqne
                have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
                exfalso; exact hqne (Prod.ext (by omega) (by omega))
              · intro hnot
                exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr
                  (zero_add (0 : ℕ))) hnot
            rw [hp0, htu0, zero_mul]
          · have hlt : p.2 < m + 1 := by
              have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
            rw [coeff_psD, ih p.2 hlt]; ring
        have hterm3 : (tSeries.map (Int.castRingHom ℚ) * uSeriesQ ^ 4 * f).coeff (m + 1) = 0 := by
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          by_cases hp0 : p.1 = 0
          · have htu0 : (tSeries.map (Int.castRingHom ℚ) * uSeriesQ ^ 4).coeff 0 = 0 := by
              rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, 0)]
              · rw [hT0, zero_mul]
              · intro q hq hqne
                have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
                exfalso; exact hqne (Prod.ext (by omega) (by omega))
              · intro hnot
                exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr
                  (zero_add (0 : ℕ))) hnot
            rw [hp0, htu0, zero_mul]
          · have hlt : p.2 < m + 1 := by
              have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
            rw [ih p.2 hlt, mul_zero]
        rw [hterm1, hterm2, hterm3]; ring
      rw [hsplit] at hn
      have hm1 : ((m + 1 : ℚ) ^ 2) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hn).resolve_left hm1

private theorem odeOp_bSeriesQ : odeOp (bSeries.map (Int.castRingHom ℚ)) = 0 := by
  set T : PowerSeries ℚ := tSeries.map (Int.castRingHom ℚ)
  set b : PowerSeries ℚ := bSeries.map (Int.castRingHom ℚ)
  have hDb : psD b = b * wSeriesQ := psD_bSeriesQ
  have hDDb : psD (psD b) = b * (psD wSeriesQ + wSeriesQ ^ 2) := by
    rw [hDb, psD_mul, hDb]; ring
  have hode_eval : odeOp b =
      b * ((1 + (27 : ℚ) • T) *
        (uSeriesQ * (psD wSeriesQ - wSeriesQ ^ 2) -
          wSeriesQ * (psD uSeriesQ - (2 : ℚ) • (uSeriesQ * wSeriesQ))) +
        (18 : ℚ) • (T * uSeriesQ ^ 2 * wSeriesQ) + (3 : ℚ) • (T * uSeriesQ ^ 3)) * uSeriesQ := by
    dsimp only [odeOp]
    rw [hDDb, hDb, two_smul]
    simp only [Algebra.smul_def]
    ring
  rw [hode_eval, psD_uSeriesQ_and_wSeriesQ.1, psD_uSeriesQ_and_wSeriesQ.2]
  set E1 := (1 / 3 : ℚ) • uSeriesQ ^ 2 + (1 / 24 : ℚ) • e4_1SeriesQ - (3 / 8 : ℚ) • e4_3SeriesQ
  set E2 := -(1 / 48 : ℚ) • uSeriesQ ^ 2 - (1 / 96 : ℚ) • e4_1SeriesQ + (1 / 32 : ℚ) • e4_3SeriesQ
  have hr1 : E1 + (27 : ℚ) • (T * E1) - (18 : ℚ) • (T * uSeriesQ ^ 2) = 0 := ramanujan_rel_one
  have hr2 : E2 + (27 : ℚ) • (T * E2) + (3 : ℚ) • (T * uSeriesQ ^ 2) = 0 := ramanujan_rel_two
  have hinner :
      (1 + (27 : ℚ) • T) * (uSeriesQ * E2 - wSeriesQ * E1) +
        (18 : ℚ) • (T * uSeriesQ ^ 2 * wSeriesQ) + (3 : ℚ) • (T * uSeriesQ ^ 3) =
      uSeriesQ * (E2 + (27 : ℚ) • (T * E2) + (3 : ℚ) • (T * uSeriesQ ^ 2)) -
        wSeriesQ * (E1 + (27 : ℚ) • (T * E1) - (18 : ℚ) • (T * uSeriesQ ^ 2)) := by
    simp only [Algebra.smul_def]
    ring
  rw [hinner, hr1, hr2, mul_zero, mul_zero, sub_self, mul_zero, zero_mul]

private theorem odeOp_yHyperSeries_subst :
    odeOp (yHyperSeries.subst (tSeries.map (Int.castRingHom ℚ))) = 0 := by
  set T : PowerSeries ℚ := tSeries.map (Int.castRingHom ℚ)
  have hT_subst : HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      coeff_tSeries_zero, map_zero])
  have hT_ne : T ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff 1) h0
    simp [T] at h1
  have hDT : psD T = T * uSeriesQ := psD_tSeriesQ
  have hDy : psD (yHyperSeries.subst T) = (psD yHyperSeries).subst T * uSeriesQ := by
    apply mul_left_cancel₀ hT_ne
    rw [psD_subst_mul hT_subst, hDT]
    ring
  have hDDy : psD (psD (yHyperSeries.subst T)) =
      (psD (psD yHyperSeries)).subst T * uSeriesQ ^ 2 +
        (psD yHyperSeries).subst T * psD uSeriesQ := by
    apply mul_left_cancel₀ hT_ne
    rw [hDy, psD_mul, mul_add, ← mul_assoc _ _ uSeriesQ, psD_subst_mul hT_subst, hDT]
    ring
  have hsubst_ode := congrArg (PowerSeries.subst T) yHyperSeries_ode
  rw [PowerSeries.subst_add hT_subst, PowerSeries.subst_add hT_subst,
    PowerSeries.subst_mul hT_subst, PowerSeries.subst_add hT_subst,
    ← (PowerSeries.C : ℚ →+* PowerSeries ℚ).map_one, PowerSeries.subst_C, map_one,
    PowerSeries.subst_mul hT_subst, PowerSeries.subst_C,
    PowerSeries.subst_X hT_subst, PowerSeries.subst_mul hT_subst, PowerSeries.subst_C,
    PowerSeries.subst_mul hT_subst, PowerSeries.subst_X hT_subst,
    PowerSeries.subst_mul hT_subst, PowerSeries.subst_C,
    PowerSeries.subst_mul hT_subst, PowerSeries.subst_X hT_subst,
    ← (PowerSeries.C : ℚ →+* PowerSeries ℚ).map_zero, PowerSeries.subst_C, map_zero] at hsubst_ode
  have hfactor : odeOp (yHyperSeries.subst T) =
      uSeriesQ ^ 4 *
        ((1 + MvPowerSeries.C (27 : ℚ) * T) * (psD (psD yHyperSeries)).subst T +
          MvPowerSeries.C (18 : ℚ) * (T * (psD yHyperSeries).subst T) +
          MvPowerSeries.C (3 : ℚ) * (T * yHyperSeries.subst T)) := by
    dsimp only [odeOp]
    rw [hDDy, hDy]
    change _ = uSeriesQ ^ 4 *
      ((1 + (algebraMap ℚ ℚ⟦X⟧) (27 : ℚ) * T) * (psD (psD yHyperSeries)).subst T +
        (algebraMap ℚ ℚ⟦X⟧) (18 : ℚ) * (T * (psD yHyperSeries).subst T) +
        (algebraMap ℚ ℚ⟦X⟧) (3 : ℚ) * (T * yHyperSeries.subst T))
    simp only [Algebra.smul_def]
    ring
  rw [hfactor, hsubst_ode, mul_zero]

private theorem yHyperSeries_subst_eq_bSeriesQ :
    yHyperSeries.subst (tSeries.map (Int.castRingHom ℚ)) = bSeries.map (Int.castRingHom ℚ) := by
  rw [← sub_eq_zero]
  refine odeOp_eq_zero_imp_eq_zero ?_ ?_
  · set T : PowerSeries ℚ := tSeries.map (Int.castRingHom ℚ)
    have hT0 : T.coeff 0 = 0 := by simp [T]
    have hT_subst : HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hT0)
    rw [map_sub, PowerSeries.coeff_subst' hT_subst,
      finsum_eq_single _ 0 (fun d hd ↦ by
        have hd0 : (T ^ d).coeff 0 = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
            ← PowerSeries.coeff_zero_eq_constantCoeff, hT0, zero_pow hd]
        rw [hd0, smul_zero])]
    simp [yHyperSeries_def, hypAltScaledCoeff_zero]
  · rw [odeOp_sub, odeOp_yHyperSeries_subst, odeOp_bSeriesQ, sub_self]

/-- **Proposition 2.1 (Power-series modular parametrization)**:
`∑_{n ≥ 0} B_n t(q)^n = Θ(q)` in `ℚ⟦X⟧`. -/
theorem prop_modparam_powerSeries :
    altHypergeomCubeSeries.subst (tSeries.map (Int.castRingHom ℚ)) =
      thetaSeriesQ.map (Int.castRingHom ℚ) := by
  have halt : altHypergeomCubeSeries = yHyperSeries ^ 3 := by
    ext n
    rw [coeff_altHypergeomCubeSeries, altHypergeomCubeCoeff_def, hypergeomCubeCoeff_def,
      hypergeomCubeSeries_def, yHyperSeries_def]
    have hmap : (PowerSeries.mk fun k ↦
          ordinaryHypergeometricCoefficient (1 / 3 : ℚ) (1 / 3 : ℚ) 1 k * (27 : ℚ) ^ k) =
        (PowerSeries.mk hypAltScaledCoeff).rescale (-1 : ℚ) := by
      ext k
      simp only [hypAltScaledCoeff_def, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
      calc
        ordinaryHypergeometricCoefficient (1 / 3 : ℚ) (1 / 3 : ℚ) 1 k * (27 : ℚ) ^ k
          = ordinaryHypergeometricCoefficient (1 / 3 : ℚ) (1 / 3 : ℚ) 1 k *
              ((-27 : ℚ) ^ k * (-1 : ℚ) ^ k) := by rw [← mul_pow]; norm_num
        _ = (-1 : ℚ) ^ k *
              (ordinaryHypergeometricCoefficient (1 / 3 : ℚ) (1 / 3 : ℚ) 1 k * (-27 : ℚ) ^ k) := by
            ring
    rw [hmap, ← map_pow (PowerSeries.rescale (-1 : ℚ)) _ 3, PowerSeries.coeff_rescale]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hT_subst : HasSubst (tSeries.map (Int.castRingHom ℚ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        coeff_tSeries_zero, map_zero])
  rw [halt, PowerSeries.subst_pow hT_subst, yHyperSeries_subst_eq_bSeriesQ,
    ← map_pow, bSeries_pow_three]

/-- **Proposition 2.1 (Analytic modular parametrization)**:
for `Im(τ)` sufficiently large, `∑_{n ≥ 0} B_n t(τ)^n = Θ(τ)`. -/
theorem prop_modparam_analytic :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ τ : ℍ, Y < τ.im →
      HasSum (fun n : ℕ ↦ (altHypergeomCubeCoeff n : ℂ) * hauptmodulT τ ^ n)
        (weightThreeTheta τ) := by
  have hfps_t := TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction analyticAt_cuspFunction_t
  obtain ⟨r₀, _, hr₀_btwn⟩ := ENNReal.lt_iff_exists_real_btwn.mp hfps_t.radius_pos
  have hr₀_pos := hr₀_btwn.1
  have hr₀_lt := hr₀_btwn.2
  have hr₀_gt : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀_pos
  have hnorm_sum : ∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
      Summable (fun k : ℕ ↦ ‖(qExpansion 1 hauptmodulT).coeff k‖ * r ^ k) := by
    intro r hr0 hrr0
    let p := FormalMultilinearSeries.ofScalars ℂ
      fun m ↦ (qExpansion 1 hauptmodulT).coeff m
    have hlt : (r : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hr0]
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hrr0) hr₀_lt
    have hs := p.summable_norm_apply hlt
    refine hs.congr fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, mul_comm]
  let maj : ℝ → ℝ := fun r ↦ ∑' k : ℕ, ‖(qExpansion 1 hauptmodulT).coeff k‖ * r ^ k
  have hmaj_0 : maj 0 = 0 := by
    have hzero : ∀ k : ℕ, ‖(qExpansion 1 hauptmodulT).coeff k‖ * (0 : ℝ) ^ k = 0 := by
      intro k
      cases k with
      | zero => simp [qExpansion_tSeries_eq, coeff_tSeries_zero]
      | succ m => simp
    simp [maj, hzero]
  have hmaj_cont : ContinuousWithinAt maj (Set.Icc 0 r₀) 0 := by
    have hunif : TendstoUniformlyOn
        (fun N : ℕ ↦ fun r : ℝ ↦ ∑ k ∈ Finset.range N, ‖(qExpansion 1 hauptmodulT).coeff k‖ * r ^ k)
        maj atTop (Set.Icc 0 r₀) := by
      refine tendstoUniformlyOn_tsum_nat (hnorm_sum r₀ hr₀_gt.le le_rfl) fun k r hr ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 k))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 k) (norm_nonneg _)
    have hcontN : ∀ N : ℕ, ContinuousOn
        (fun r : ℝ ↦ ∑ k ∈ Finset.range N, ‖(qExpansion 1 hauptmodulT).coeff k‖ * r ^ k)
        (Set.Icc 0 r₀) := by
      intro N
      induction N with
      | zero => simpa using continuousOn_const
      | succ k ih =>
        have hstep : (fun r : ℝ ↦ ∑ i ∈ Finset.range (k + 1),
            ‖(qExpansion 1 hauptmodulT).coeff i‖ * r ^ i) =
            (fun r : ℝ ↦ ∑ i ∈ Finset.range k, ‖(qExpansion 1 hauptmodulT).coeff i‖ * r ^ i) +
            fun r : ℝ ↦ ‖(qExpansion 1 hauptmodulT).coeff k‖ * r ^ k := by
          ext r; rw [Pi.add_apply, Finset.sum_range_succ]
        rw [hstep]
        exact ih.add (continuousOn_const.mul (continuousOn_pow k))
    exact (hunif.continuousOn (Eventually.of_forall hcontN).frequently).continuousWithinAt
      ⟨le_rfl, hr₀_gt.le⟩
  have hev_lt : {r : ℝ | maj r < 1 / 27} ∈ 𝓝[Set.Icc 0 r₀] 0 :=
    hmaj_cont.eventually (gt_mem_nhds (by linarith [hmaj_0]))
  rw [Metric.mem_nhdsWithin_iff] at hev_lt
  obtain ⟨u, hu_pos, hu_ball⟩ := hev_lt
  set δ : ℝ := min (r₀ / 2) (u / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀_gt) (half_pos hu_pos)
  have hδ_mem : δ ∈ Set.Icc 0 r₀ := ⟨hδ_pos.le, (min_le_left _ _).trans (by linarith)⟩
  have hmaj_δ : maj δ < 1 / 27 :=
    hu_ball ⟨(by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt (by linarith)), hδ_mem⟩
  set Y : ℝ := max 1 (|Real.log (δ / 2)| / (2 * Real.pi) + 1)
  refine ⟨Y, by positivity, fun τ hτ ↦ ?_⟩
  have hq_norm : ‖Function.Periodic.qParam 1 τ‖ < δ := by
    have h1 : 1 ≤ Y := le_max_left _ _
    have h2 : |Real.log (δ / 2)| / (2 * Real.pi) + 1 ≤ Y := le_max_right _ _
    have him : 0 < τ.im := by linarith
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * (τ : ℂ)).re = -2 * Real.pi * τ.im := by
      simp [mul_assoc]
    rw [hre]
    have hlt : -2 * Real.pi * τ.im < Real.log (δ / 2) := by
      have hlog : -|Real.log (δ / 2)| ≤ Real.log (δ / 2) := neg_abs_le _
      have hmul : |Real.log (δ / 2)| < 2 * Real.pi * τ.im := by
        rw [div_add_one hpi.ne', div_le_iff₀ hpi] at h2
        have hYτ : Y * (2 * Real.pi) < τ.im * (2 * Real.pi) :=
          mul_lt_mul_of_pos_right hτ hpi
        linarith
      linarith
    calc Real.exp (-2 * Real.pi * τ.im) < Real.exp (Real.log (δ / 2)) := Real.exp_lt_exp.mpr hlt
      _ = δ / 2 := Real.exp_log (by positivity)
      _ < δ := by linarith
  set q : ℂ := Function.Periodic.qParam 1 τ
  set r : ℝ := ‖q‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  have hmaj_r : maj r ≤ maj δ := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (hnorm_sum r hr_nn (hq_norm.le.trans hδ_mem.2))
      (hnorm_sum δ hδ_pos.le hδ_mem.2)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn hq_norm.le k) (norm_nonneg _)
  have hmaj_r_lt : maj r < 1 / 27 := lt_of_le_of_lt hmaj_r hmaj_δ
  let T_C : PowerSeries ℂ := tSeries.map (Int.castRingHom ℂ)
  let Θ_C : PowerSeries ℂ := thetaSeriesQ.map (Int.castRingHom ℂ)
  let B_C : PowerSeries ℂ := altHypergeomCubeSeries.map (algebraMap ℚ ℂ)
  have hT_has : HasSum (fun k : ℕ ↦ T_C.coeff k * q ^ k) (hauptmodulT τ) := by
    have ht := UpperHalfPlane.hasSum_qExpansion one_pos hauptmodulT_periodic
      hauptmodulT_mdifferentiable hauptmodulT_isBoundedAtImInfty τ
    rw [qExpansion_tSeries_eq] at ht
    simpa [T_C, q, smul_eq_mul] using ht
  have hΘ_has : HasSum (fun m : ℕ ↦ Θ_C.coeff m * q ^ m) (weightThreeTheta τ) := by
    have hθ := UpperHalfPlane.hasSum_qExpansion one_pos weightThreeTheta_periodic
      weightThreeTheta_mdifferentiable weightThreeTheta_isBoundedAtImInfty τ
    rw [qExpansion_thetaSeriesQ_eq] at hθ
    simpa [Θ_C, q, smul_eq_mul] using hθ
  have hT_norm_sum : Summable (fun k : ℕ ↦ ‖T_C.coeff k‖ * r ^ k) := by
    simpa [qExpansion_tSeries_eq, T_C] using hnorm_sum r hr_nn (hq_norm.le.trans hδ_mem.2)
  have hconv : ‖(27 : ℂ) * hauptmodulT τ‖ < 1 := by
    have htn : ‖hauptmodulT τ‖ ≤ maj r := by
      rw [← hT_has.tsum_eq]
      calc ‖∑' k : ℕ, T_C.coeff k * q ^ k‖ ≤ ∑' k : ℕ, ‖T_C.coeff k * q ^ k‖ :=
            norm_tsum_le_tsum_norm (by simpa [norm_mul, norm_pow, r] using hT_norm_sum)
        _ = maj r := by simp [maj, qExpansion_tSeries_eq, T_C, r, norm_pow]
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hsum_τ := (prop_modparam_summable τ hconv).hasSum
  suffices htsum : (∑' n : ℕ, (altHypergeomCubeCoeff n : ℂ) * hauptmodulT τ ^ n) =
      weightThreeTheta τ by rwa [← htsum]
  have hTn_pow : ∀ n : ℕ,
      HasSum (fun m : ℕ ↦ (T_C ^ n).coeff m * q ^ m) (hauptmodulT τ ^ n) ∧
        Summable (fun m : ℕ ↦ ‖(T_C ^ n).coeff m‖ * r ^ m) ∧
        (∑' m : ℕ, ‖(T_C ^ n).coeff m‖ * r ^ m) ≤ maj r ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · have h0 : (fun m : ℕ ↦ (T_C ^ 0).coeff m * q ^ m) =
            fun m ↦ if m = 0 then (1 : ℂ) else 0 := by
          ext m; by_cases hm : m = 0 <;> simp [hm]
        rw [h0, pow_zero]
        exact hasSum_ite_eq 0 (1 : ℂ)
      · rw [pow_zero]
        exact (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun m ↦ by
          by_cases hm : m = 0 <;> simp [hm]
      · rw [pow_zero, tsum_eq_single 0 (fun m (hm : m ≠ 0) ↦ by simp [hm])]
        simp
    | succ n ih =>
      obtain ⟨hsum_n, hnorm_n, hle_n⟩ := ih
      let fC : ℕ → ℂ := fun m ↦ (T_C ^ n).coeff m * q ^ m
      let gC : ℕ → ℂ := fun k ↦ T_C.coeff k * q ^ k
      let fR : ℕ → ℝ := fun m ↦ ‖(T_C ^ n).coeff m‖ * r ^ m
      let gR : ℕ → ℝ := fun k ↦ ‖T_C.coeff k‖ * r ^ k
      have hnorm_n' : Summable (fun m : ℕ ↦ ‖fC m‖) :=
        hnorm_n.congr fun m ↦ by dsimp only [fC, r]; simp only [norm_mul, norm_pow]
      have hT_norm' : Summable (fun k : ℕ ↦ ‖gC k‖) :=
        hT_norm_sum.congr fun k ↦ by dsimp only [gC, r]; simp only [norm_mul, norm_pow]
      have hanti : ∀ m : ℕ, (T_C ^ (n + 1)).coeff m * q ^ m =
          ∑ k ∈ Finset.range (m + 1), fC k * gC (m - k) := by
        intro m
        rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hqpow : q ^ m = q ^ k * q ^ (m - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkm]
        dsimp only [fC, gC]
        rw [hqpow]
        ring
      have hnorm_anti : ∀ m : ℕ, ‖(T_C ^ (n + 1)).coeff m‖ * r ^ m ≤
          ∑ k ∈ Finset.range (m + 1), fR k * gR (m - k) := by
        intro m
        rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        calc
          ‖∑ k ∈ Finset.range (m + 1), (T_C ^ n).coeff k * T_C.coeff (m - k)‖ * r ^ m
            ≤ (∑ k ∈ Finset.range (m + 1),
                ‖(T_C ^ n).coeff k * T_C.coeff (m - k)‖) * r ^ m :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr_nn m)
          _ = ∑ k ∈ Finset.range (m + 1), fR k * gR (m - k) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hrpow : r ^ m = r ^ k * r ^ (m - k) := by
                rw [← pow_add, Nat.add_sub_of_le hkm]
              dsimp only [fR, gR]
              rw [norm_mul, hrpow]
              ring
      have hsum_anti : HasSum (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), fC k * gC (m - k))
          (hauptmodulT τ ^ (n + 1)) := by
        have hs := (summable_sum_mul_range_of_summable_norm' (f := fC) (g := gC)
          hnorm_n' hsum_n.summable hT_norm' hT_has.summable).hasSum
        have hts := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (f := fC) (g := gC)
          hnorm_n' hT_norm'
        rw [hsum_n.tsum_eq, hT_has.tsum_eq, ← pow_succ] at hts
        rw [hts]
        exact hs
      have hfR_nn : ∀ m : ℕ, 0 ≤ fR m := fun m ↦
        mul_nonneg (norm_nonneg _) (pow_nonneg hr_nn m)
      have hgR_nn : ∀ k : ℕ, 0 ≤ gR k := fun k ↦
        mul_nonneg (norm_nonneg _) (pow_nonneg hr_nn k)
      have hprodR : Summable (fun x : ℕ × ℕ ↦ fR x.1 * gR x.2) :=
        hnorm_n.mul_of_nonneg hT_norm_sum hfR_nn hgR_nn
      have hnorm_prod_range :
          Summable (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), fR k * gR (m - k)) :=
        summable_sum_mul_range_of_summable_mul hprodR
      have hnorm_succ : Summable (fun m : ℕ ↦ ‖(T_C ^ (n + 1)).coeff m‖ * r ^ m) :=
        Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr_nn m))
          hnorm_anti hnorm_prod_range
      refine ⟨hsum_anti.congr_fun hanti, hnorm_succ, ?_⟩
      calc
        ∑' m : ℕ, ‖(T_C ^ (n + 1)).coeff m‖ * r ^ m
          ≤ ∑' m : ℕ, ∑ k ∈ Finset.range (m + 1), fR k * gR (m - k) :=
            Summable.tsum_le_tsum hnorm_anti hnorm_succ hnorm_prod_range
        _ = (∑' m : ℕ, fR m) * (∑' k : ℕ, gR k) :=
            (hnorm_n.tsum_mul_tsum_eq_tsum_sum_range hT_norm_sum hprodR).symm
        _ ≤ maj r ^ n * maj r := by
            have hT_eq : (∑' k : ℕ, gR k) = maj r := by
              simp [gR, maj, qExpansion_tSeries_eq, T_C]
            rw [hT_eq]
            exact mul_le_mul_of_nonneg_right hle_n
              (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr_nn _))
        _ = maj r ^ (n + 1) := (pow_succ (maj r) n).symm
  let F : ℕ × ℕ → ℂ := fun nm ↦ B_C.coeff nm.1 * (T_C ^ nm.1).coeff nm.2 * q ^ nm.2
  have hF_summable : Summable F := by
    rw [← summable_norm_iff, summable_prod_of_nonneg (fun nm ↦ norm_nonneg (F nm))]
    refine ⟨fun n ↦ ?_, ?_⟩
    · simpa [F, norm_pow, r, mul_assoc] using (hTn_pow n).2.1.mul_left ‖B_C.coeff n‖
    · have hmaj_27 : 27 * maj r < 1 := by linarith
      have hmaj_nn : 0 ≤ maj r :=
        tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr_nn _)
      have hpoly : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * (27 * maj r) ^ n) := by
        have hnr : ‖27 * maj r‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact hmaj_27
        have h0 := summable_geometric_of_lt_one (by positivity) hmaj_27
        have h1 := summable_pow_mul_geometric_of_norm_lt_one (k := 1) hnr
        have h2 := summable_pow_mul_geometric_of_norm_lt_one (k := 2) hnr
        exact ((h2.add (h1.mul_left 2)).add h0).congr fun n ↦ by ring
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpoly
      have hrow : (∑' m : ℕ, ‖F (n, m)‖) =
          ‖B_C.coeff n‖ * ∑' m : ℕ, ‖(T_C ^ n).coeff m‖ * r ^ m := by
        have hsimp : (fun m : ℕ ↦ ‖F (n, m)‖) =
            fun m : ℕ ↦ ‖B_C.coeff n‖ * (‖(T_C ^ n).coeff m‖ * r ^ m) := by
          ext m; simp [F, norm_pow, r, mul_assoc]
        rw [hsimp, tsum_mul_left]
      rw [hrow]
      have hb : ‖B_C.coeff n‖ ≤ ((n + 1 : ℝ) ^ 2) * (27 : ℝ) ^ n := by
        simpa [B_C, Complex.norm_ratCast] using
          (by exact_mod_cast abs_altHypergeomCubeCoeff_le n :
            (|altHypergeomCubeCoeff n| : ℝ) ≤ ((n + 1 : ℝ) ^ 2) * (27 : ℝ) ^ n)
      calc
        ‖B_C.coeff n‖ * ∑' m : ℕ, ‖(T_C ^ n).coeff m‖ * r ^ m
          ≤ (((n + 1 : ℝ) ^ 2) * (27 : ℝ) ^ n) * maj r ^ n :=
            mul_le_mul hb (hTn_pow n).2.2
              (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr_nn _)) (by positivity)
        _ = ((n + 1 : ℝ) ^ 2) * (27 * maj r) ^ n := by rw [mul_pow]; ring
  have hord_T : ∀ n m : ℕ, m < n → (T_C ^ n).coeff m = 0 := by
    intro n m hmn
    have hord : (n : ℕ∞) ≤ (T_C ^ n).order :=
      PowerSeries.le_order_pow_of_constantCoeff_eq_zero n (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [T_C])
    exact PowerSeries.coeff_of_lt_order m (lt_of_lt_of_le (Nat.cast_lt.mpr hmn) hord)
  have hsub_C : B_C.subst T_C = Θ_C := by
    ext m
    have hT_subst : HasSubst (tSeries.map (Int.castRingHom ℚ)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
          coeff_tSeries_zero, map_zero])
    have hT_C_subst : HasSubst T_C := PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [T_C])
    have hord_Q : ∀ n k : ℕ, k < n →
        ((tSeries.map (Int.castRingHom ℚ)) ^ n).coeff k = 0 := by
      intro n k hkn
      have hord : (n : ℕ∞) ≤ ((tSeries.map (Int.castRingHom ℚ)) ^ n).order :=
        PowerSeries.le_order_pow_of_constantCoeff_eq_zero n (by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp)
      exact PowerSeries.coeff_of_lt_order k (lt_of_lt_of_le (Nat.cast_lt.mpr hkn) hord)
    have hT_map : (tSeries.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = T_C := by
      ext k; simp [T_C]
    have hΘ_map : (thetaSeriesQ.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = Θ_C := by
      ext k; simp [Θ_C]
    have hm := congrArg (fun S : PowerSeries ℚ ↦ algebraMap ℚ ℂ (S.coeff m))
      prop_modparam_powerSeries
    rw [PowerSeries.coeff_subst' hT_subst,
      finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1)) (fun n hn ↦ by
        simp only [Function.mem_support, ne_eq] at hn
        by_contra hlt
        rw [Finset.mem_coe, Finset.mem_range, not_lt] at hlt
        exact hn (by rw [hord_Q n m (by omega), smul_zero])),
      map_sum] at hm
    rw [PowerSeries.coeff_subst' hT_C_subst,
      finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1)) (fun n hn ↦ by
        simp only [Function.mem_support, ne_eq] at hn
        by_contra hlt
        rw [Finset.mem_coe, Finset.mem_range, not_lt] at hlt
        exact hn (by rw [hord_T n m (by omega), smul_zero])),
      ← hΘ_map, PowerSeries.coeff_map, ← hm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [B_C, ← hT_map, ← map_pow, smul_eq_mul]
  have hcol_eq : ∀ m : ℕ, (∑' n : ℕ, F (n, m)) = Θ_C.coeff m * q ^ m := by
    intro m
    rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun n hn ↦ by
      simp only [Finset.mem_range, not_lt] at hn
      simp [F, hord_T n m (by omega)])]
    have hT_C_subst : HasSubst T_C := PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [T_C])
    have hsub_m : Θ_C.coeff m = ∑ n ∈ Finset.range (m + 1), B_C.coeff n * (T_C ^ n).coeff m := by
      rw [← hsub_C, PowerSeries.coeff_subst' hT_C_subst,
        finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1)) (fun n hn ↦ by
          simp only [Function.mem_support, ne_eq] at hn
          by_contra hlt
          rw [Finset.mem_coe, Finset.mem_range, not_lt] at hlt
          exact hn (by simp [hord_T n m (by omega)]))]
      simp [smul_eq_mul]
    rw [hsub_m, Finset.sum_mul]
  have hF_row : ∀ n : ℕ, Summable (fun m : ℕ ↦ F (n, m)) := by
    intro n
    exact ((hTn_pow n).1.mul_left (B_C.coeff n)).summable.congr fun m ↦ by
      simp [F, mul_assoc]
  have hF_col : ∀ m : ℕ, Summable (fun n : ℕ ↦ F (n, m)) := by
    intro m
    exact summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn ↦ by
      simp only [Finset.mem_range, not_lt] at hn
      simp [F, hord_T n m (by omega)]
  have hF_swap : Summable (fun mn : ℕ × ℕ ↦ F (mn.2, mn.1)) :=
    hF_summable.comp_injective (Equiv.prodComm ℕ ℕ).injective
  calc
    (∑' n : ℕ, (altHypergeomCubeCoeff n : ℂ) * hauptmodulT τ ^ n)
      = ∑' n : ℕ, ∑' m : ℕ, F (n, m) := by
          refine tsum_congr fun n ↦ ?_
          simpa [B_C, F, mul_assoc] using ((hTn_pow n).1.mul_left (B_C.coeff n)).tsum_eq.symm
    _ = ∑' nm : ℕ × ℕ, F nm := (hF_summable.tsum_prod' hF_row).symm
    _ = ∑' mn : ℕ × ℕ, F (mn.2, mn.1) := (Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) F).symm
    _ = ∑' m : ℕ, ∑' n : ℕ, F (n, m) := hF_swap.tsum_prod' hF_col
    _ = ∑' m : ℕ, Θ_C.coeff m * q ^ m := tsum_congr hcol_eq
    _ = weightThreeTheta τ := hΘ_has.tsum_eq

end Papers.arxiv_2606_15462
