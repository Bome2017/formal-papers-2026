module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borsotti, "The entry-exit function
   and nilpotent corrections in multidimensional slow-fast systems", arXiv:2610.15670,
   https://arxiv.org/abs/2610.15670. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2610_15670.Asymptotics
public import Papers.arxiv_2610_15670.CompetingExit
public import Papers.arxiv_2610_15670.CompetingODE
public import Papers.arxiv_2610_15670.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2610_15670.UniformC1

/-!
# Competing Spectral Families: Norm Ratios, Crossing Points, and Switching Points

Exports the full Section 3 competing-branch theory (re-exporting `CompetingODE` and
`CompetingExit`), and formalizes pairwise norm-ratio asymptotics, lexicographic branch dominance,
the finite-`ε` spectral crossing point `y_c^ε = y_c + O(ε)`, and the finite-`ε` switching point
`y_{sw}^ε` with both forms of `\eqref{eq:sw_domination}`, under standard Lean axioms.

## Main declarations

* `CompetingNilpotentSystem.norm_ratio_asymptotic`: pairwise norm-ratio asymptotic formula
  `\eqref{eq:ratio}` for any active blocks `i, j`.
* Lexicographic dominance corollaries (`norm_ratio_tendsto_atTop_of_phiInt_lt`,
  `norm_ratio_tendsto_zero_of_phiInt_lt`, `norm_ratio_tendsto_atTop_of_phiInt_eq_of_order_lt`,
  `norm_ratio_tendsto_zero_of_phiInt_eq_of_order_lt`,
  `norm_ratio_tendsto_of_phiInt_eq_of_order_eq`,
  `norm_ratio_isBigO_one_of_phiInt_eq_of_order_eq`).
* `CompetingNilpotentSystem.realCrossingPoint`, `realCrossingPoint_sub_isBigO_id`:
  unique local crossing `y_c^ε` solving `Φ_i(y_c^ε, ε; y₀) = Φ_j(y_c^ε, ε; y₀)` with
  `y_c^ε = y_c + O(ε)`.
* `CompetingNilpotentSystem.switchingPoint`, `norm_lt_norm_of_lt_switchingPoint`,
  `norm_lt_norm_of_switchingPoint_lt`, `switchingPoint_asymptotic`,
  `switchingPoint_asymptotic_realCrossingPoint`, `switchingPoint_isBigO_id_of_orders_eq`,
  `switchingPoint_not_isBigO_id_of_orders_ne`: unique local switching point `y_{sw}^ε` where
  `‖x_i(y_{sw}^ε)‖ = ‖x_j(y_{sw}^ε)‖`, sharp dominance reversal across `y_{sw}^ε`, and both
  `O(ε)`-error switching expansions in `\eqref{eq:sw_domination}`.

## Source correspondence

Corresponds to the pairwise ratio, crossing-point, and switching-point analysis of Section 3 of
Jacopo Borsotti, *The entry-exit function and nilpotent corrections in multidimensional slow-fast
systems*, `arXiv:2610.15670`: `\eqref{eq:ratio}` and `\eqref{eq:sw_domination}`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2610_15670

namespace CompetingNilpotentSystem

/-! ## Pairwise norm-ratio asymptotics `\eqref{eq:ratio}` and lexicographic dominance -/

/-- Pairwise competing-block norm-ratio leading asymptotic (`\eqref{eq:ratio}`): for any active
blocks `i, j ∈ sys.activeBlocks` and `y ∈ (sys.y₀, sys.Y]`,
`‖x_i(y)‖ / ‖x_j(y)‖ ~ (C_i / C_j) * exp ((Φ_i - Φ_j) / ε) * ε ^ (-(d_i - d_j))`. -/
theorem norm_ratio_asymptotic {r : ℕ} {n : Fin r → ℕ} (sys : CompetingNilpotentSystem r n)
    {i j : Fin r} (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks)
    {y : ℝ} (hy : y ∈ Ioc sys.y₀ sys.Y) :
    Tendsto
      (fun ε ↦ (‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ /
          ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖) /
        ((asympNormCoeff (sys.lam i) sys.g (sys.N i) sys.y₀ y (sys.x₀ i) /
            asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j)) *
          Real.exp ((phiInt (sys.lam i) sys.g sys.y₀ y 0 -
            phiInt (sys.lam j) sys.g sys.y₀ y 0) / ε) *
          ε ^ (-((nilpotentOrder (sys.N i) (sys.x₀ i) : ℤ) -
            (nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ)))))
      (𝓝[>] 0) (𝓝 1) := by
  have hi_tend := sys.blockNorm_asymptotic hi hy
  have hj_tend := sys.blockNorm_asymptotic hj hy
  have hdiv : Tendsto
      (fun ε ↦ (‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ /
          (asympNormCoeff (sys.lam i) sys.g (sys.N i) sys.y₀ y (sys.x₀ i) *
            Real.exp (phiInt (sys.lam i) sys.g sys.y₀ y 0 / ε) *
            ε ^ (-(nilpotentOrder (sys.N i) (sys.x₀ i) : ℤ)))) /
        (‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ /
          (asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j) *
            Real.exp (phiInt (sys.lam j) sys.g sys.y₀ y 0 / ε) *
            ε ^ (-(nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ)))))
      (𝓝[>] 0) (𝓝 (1 / 1)) := hi_tend.div hj_tend one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hCi : asympNormCoeff (sys.lam i) sys.g (sys.N i) sys.y₀ y (sys.x₀ i) ≠ 0 :=
    (asympNormCoeff_pos (sys.lam i) (sys.N i) sys.continuousOn_g_zero sys.g_pos hy
      ((sys.mem_activeBlocks i).mp hi)).ne'
  have hCj : asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j) ≠ 0 :=
    (asympNormCoeff_pos (sys.lam j) (sys.N j) sys.continuousOn_g_zero sys.g_pos hy
      ((sys.mem_activeBlocks j).mp hj)).ne'
  have hxj : ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ ≠ 0 :=
    (norm_pos_iff.mpr (nilpotentFastProfile_ne_zero _ _ _ _ _ _
      ((sys.mem_activeBlocks j).mp hj))).ne'
  rw [sub_div, Real.exp_sub, show -((nilpotentOrder (sys.N i) (sys.x₀ i) : ℤ) -
      (nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ)) =
      -(nilpotentOrder (sys.N i) (sys.x₀ i) : ℤ) -
      (-(nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ)) by ring, zpow_sub₀ hε.ne']
  field_simp [hCi, hCj, hxj]

private theorem tendsto_exp_pos_div_eps_mul_zpow_atTop {a : ℝ} (ha : 0 < a) (k : ℤ) :
    Tendsto (fun ε : ℝ ↦ Real.exp (a / ε) * ε ^ k) (𝓝[>] 0) atTop := by
  have htend : Tendsto (fun ε : ℝ ↦ a - (k : ℝ) * (ε * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 a) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := a)).sub (tendsto_eps_mul_log_inv_nhdsGT_zero.const_mul (k : ℝ))
  have hlb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp ((a / 2) / ε) ≤ Real.exp (a / ε) * ε ^ k := by
    filter_upwards [htend (Ici_mem_nhds (half_lt_self ha)), self_mem_nhdsWithin]
      with ε hε (hεp : 0 < ε)
    have hlog : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    have hpow : ε ^ k = Real.exp ((k : ℝ) * Real.log ε) := by
      rw [← Real.rpow_intCast ε k, Real.rpow_def_of_pos hεp, mul_comm]
    rw [hpow, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hdiv := div_le_div_of_nonneg_right hε hεp.le
    dsimp only at hdiv; rw [hlog] at hdiv
    rwa [show (a - (k : ℝ) * (ε * -Real.log ε)) / ε = a / ε + (k : ℝ) * Real.log ε by
      field_simp [hεp.ne']; ring] at hdiv
  have hexp_top : Tendsto (fun ε : ℝ ↦ Real.exp ((a / 2) / ε)) (𝓝[>] 0) atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos ha))).congr
      fun ε ↦ by simp [div_eq_mul_inv]
  exact tendsto_atTop_mono' _ hlb hexp_top

private theorem norm_ratio_eventually_ge_half_target {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks)
    {y : ℝ} (hy : y ∈ Ioc sys.y₀ sys.Y) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 / 2 : ℝ) * ((asympNormCoeff (sys.lam i) sys.g (sys.N i) sys.y₀ y (sys.x₀ i) /
          asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j)) *
        Real.exp ((phiInt (sys.lam i) sys.g sys.y₀ y 0 -
          phiInt (sys.lam j) sys.g sys.y₀ y 0) / ε) *
        ε ^ (-((nilpotentOrder (sys.N i) (sys.x₀ i) : ℤ) -
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ)))) ≤
      ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ /
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ ∧
      ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ /
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ ≤
      2 * ((asympNormCoeff (sys.lam i) sys.g (sys.N i) sys.y₀ y (sys.x₀ i) /
          asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j)) *
        Real.exp ((phiInt (sys.lam i) sys.g sys.y₀ y 0 -
          phiInt (sys.lam j) sys.g sys.y₀ y 0) / ε) *
        ε ^ (-((nilpotentOrder (sys.N i) (sys.x₀ i) : ℤ) -
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ)))) := by
  have hCi := asympNormCoeff_pos (sys.lam i) (sys.N i) sys.continuousOn_g_zero sys.g_pos hy
    ((sys.mem_activeBlocks i).mp hi)
  have hCj := asympNormCoeff_pos (sys.lam j) (sys.N j) sys.continuousOn_g_zero sys.g_pos hy
    ((sys.mem_activeBlocks j).mp hj)
  have ht := sys.norm_ratio_asymptotic hi hj hy
  filter_upwards [ht (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
    self_mem_nhdsWithin] with ε hε (hεp : 0 < ε)
  have hden : 0 < (asympNormCoeff (sys.lam i) sys.g (sys.N i) sys.y₀ y (sys.x₀ i) /
      asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j)) *
    Real.exp ((phiInt (sys.lam i) sys.g sys.y₀ y 0 -
      phiInt (sys.lam j) sys.g sys.y₀ y 0) / ε) *
    ε ^ (-((nilpotentOrder (sys.N i) (sys.x₀ i) : ℤ) -
      (nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ))) :=
    mul_pos (mul_pos (div_pos hCi hCj) (Real.exp_pos _)) (zpow_pos hεp _)
  exact ⟨(le_div_iff₀ hden).mp hε.1, (div_le_iff₀ hden).mp hε.2⟩

/-- When `Φ_j(y, 0; y₀) < Φ_i(y, 0; y₀)`, block `i` exponentially dominates block `j` at `y`:
`‖x_i(y)‖ / ‖x_j(y)‖ → +∞` as `ε → 0⁺`. -/
theorem norm_ratio_tendsto_atTop_of_phiInt_lt {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks)
    {y : ℝ} (hy : y ∈ Ioc sys.y₀ sys.Y)
    (hlt : phiInt (sys.lam j) sys.g sys.y₀ y 0 < phiInt (sys.lam i) sys.g sys.y₀ y 0) :
    Tendsto
      (fun ε ↦ ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ /
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖)
      (𝓝[>] 0) atTop := by
  have hCi := asympNormCoeff_pos (sys.lam i) (sys.N i) sys.continuousOn_g_zero sys.g_pos hy
    ((sys.mem_activeBlocks i).mp hi)
  have hCj := asympNormCoeff_pos (sys.lam j) (sys.N j) sys.continuousOn_g_zero sys.g_pos hy
    ((sys.mem_activeBlocks j).mp hj)
  have htop := (tendsto_exp_pos_div_eps_mul_zpow_atTop (sub_pos.mpr hlt)
    (-((nilpotentOrder (sys.N i) (sys.x₀ i) : ℤ) -
      (nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ)))).const_mul_atTop
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hCi hCj))
  refine tendsto_atTop_mono' _ ((sys.norm_ratio_eventually_ge_half_target hi hj hy).mono
    fun _ h ↦ h.1.trans_eq' ?_) htop
  rw [mul_assoc, mul_assoc]

/-- When `Φ_i(y, 0; y₀) < Φ_j(y, 0; y₀)`, `‖x_i(y)‖ / ‖x_j(y)‖ → 0` as `ε → 0⁺`. -/
theorem norm_ratio_tendsto_zero_of_phiInt_lt {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks)
    {y : ℝ} (hy : y ∈ Ioc sys.y₀ sys.Y)
    (hlt : phiInt (sys.lam i) sys.g sys.y₀ y 0 < phiInt (sys.lam j) sys.g sys.y₀ y 0) :
    Tendsto
      (fun ε ↦ ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ /
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖)
      (𝓝[>] 0) (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp
    (sys.norm_ratio_tendsto_atTop_of_phiInt_lt hj hi hy hlt)).congr fun _ ↦ inv_div _ _

/-- At a spectral crossing `Φ_i(y, 0; y₀) = Φ_j(y, 0; y₀)`, if `d_j < d_i` then
`‖x_i(y)‖ / ‖x_j(y)‖ → +∞` as `ε → 0⁺`. -/
theorem norm_ratio_tendsto_atTop_of_phiInt_eq_of_order_lt {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks)
    {y : ℝ} (hy : y ∈ Ioc sys.y₀ sys.Y)
    (heq : phiInt (sys.lam i) sys.g sys.y₀ y 0 = phiInt (sys.lam j) sys.g sys.y₀ y 0)
    (hord : nilpotentOrder (sys.N j) (sys.x₀ j) < nilpotentOrder (sys.N i) (sys.x₀ i)) :
    Tendsto
      (fun ε ↦ ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ /
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖)
      (𝓝[>] 0) atTop := by
  have hCi := asympNormCoeff_pos (sys.lam i) (sys.N i) sys.continuousOn_g_zero sys.g_pos hy
    ((sys.mem_activeBlocks i).mp hi)
  have hCj := asympNormCoeff_pos (sys.lam j) (sys.N j) sys.continuousOn_g_zero sys.g_pos hy
    ((sys.mem_activeBlocks j).mp hj)
  have hk_pos : 0 < nilpotentOrder (sys.N i) (sys.x₀ i) - nilpotentOrder (sys.N j) (sys.x₀ j) :=
    Nat.sub_pos_of_lt hord
  have hpow_zero : Tendsto
      (fun ε : ℝ ↦ ε ^ (nilpotentOrder (sys.N i) (sys.x₀ i) -
        nilpotentOrder (sys.N j) (sys.x₀ j))) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [hk_pos.ne'] using
        (((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).pow
          (nilpotentOrder (sys.N i) (sys.x₀ i) - nilpotentOrder (sys.N j) (sys.x₀ j))))
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact pow_pos hε _)
  have hinv_top : Tendsto
      (fun ε : ℝ ↦ (1 / 2 : ℝ) * (asympNormCoeff (sys.lam i) sys.g (sys.N i) sys.y₀ y (sys.x₀ i) /
        asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j)) *
        (ε ^ (nilpotentOrder (sys.N i) (sys.x₀ i) -
          nilpotentOrder (sys.N j) (sys.x₀ j)))⁻¹)
      (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hpow_zero).const_mul_atTop
      (mul_pos (by norm_num) (div_pos hCi hCj))
  refine tendsto_atTop_mono' _ ?_ hinv_top
  filter_upwards [sys.norm_ratio_eventually_ge_half_target hi hj hy, self_mem_nhdsWithin]
    with ε hε _
  refine hε.1.trans_eq' ?_; rw [heq, sub_self, zero_div, Real.exp_zero, mul_one]
  have hsub_z : -((nilpotentOrder (sys.N i) (sys.x₀ i) : ℤ) -
      (nilpotentOrder (sys.N j) (sys.x₀ j) : ℤ)) =
      -((nilpotentOrder (sys.N i) (sys.x₀ i) - nilpotentOrder (sys.N j) (sys.x₀ j) : ℕ) : ℤ) := by
    omega
  rw [hsub_z, zpow_neg, zpow_natCast]; ring

/-- At a spectral crossing `Φ_i(y, 0; y₀) = Φ_j(y, 0; y₀)`, if `d_i < d_j` then
`‖x_i(y)‖ / ‖x_j(y)‖ → 0` as `ε → 0⁺`. -/
theorem norm_ratio_tendsto_zero_of_phiInt_eq_of_order_lt {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks)
    {y : ℝ} (hy : y ∈ Ioc sys.y₀ sys.Y)
    (heq : phiInt (sys.lam i) sys.g sys.y₀ y 0 = phiInt (sys.lam j) sys.g sys.y₀ y 0)
    (hord : nilpotentOrder (sys.N i) (sys.x₀ i) < nilpotentOrder (sys.N j) (sys.x₀ j)) :
    Tendsto
      (fun ε ↦ ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ /
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖)
      (𝓝[>] 0) (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp
    (sys.norm_ratio_tendsto_atTop_of_phiInt_eq_of_order_lt hj hi hy heq.symm hord)).congr
    fun _ ↦ inv_div _ _

/-- When both `Φ_i(y, 0; y₀) = Φ_j(y, 0; y₀)` and `d_i = d_j`, `‖x_i(y)‖ / ‖x_j(y)‖ → C_i / C_j`
as `ε → 0⁺`. -/
theorem norm_ratio_tendsto_of_phiInt_eq_of_order_eq {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks)
    {y : ℝ} (hy : y ∈ Ioc sys.y₀ sys.Y)
    (heq : phiInt (sys.lam i) sys.g sys.y₀ y 0 = phiInt (sys.lam j) sys.g sys.y₀ y 0)
    (hord : nilpotentOrder (sys.N i) (sys.x₀ i) = nilpotentOrder (sys.N j) (sys.x₀ j)) :
    Tendsto
      (fun ε ↦ ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ /
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖)
      (𝓝[>] 0)
      (𝓝 (asympNormCoeff (sys.lam i) sys.g (sys.N i) sys.y₀ y (sys.x₀ i) /
        asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j))) := by
  have ht := (sys.norm_ratio_asymptotic hi hj hy).const_mul
    (asympNormCoeff (sys.lam i) sys.g (sys.N i) sys.y₀ y (sys.x₀ i) /
      asympNormCoeff (sys.lam j) sys.g (sys.N j) sys.y₀ y (sys.x₀ j))
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
  rw [heq, sub_self, zero_div, Real.exp_zero, mul_one, hord, sub_self, neg_zero, zpow_zero,
    mul_one, mul_div_cancel₀]
  exact (div_pos
    (asympNormCoeff_pos (sys.lam i) (sys.N i) sys.continuousOn_g_zero sys.g_pos hy
      ((sys.mem_activeBlocks i).mp hi))
    (asympNormCoeff_pos (sys.lam j) (sys.N j) sys.continuousOn_g_zero sys.g_pos hy
      ((sys.mem_activeBlocks j).mp hj))).ne'

/-- When `Φ_i(y, 0; y₀) = Φ_j(y, 0; y₀)` and `d_i = d_j`, `‖x_i(y)‖ / ‖x_j(y)‖ = O(1)` as
`ε → 0⁺`. -/
theorem norm_ratio_isBigO_one_of_phiInt_eq_of_order_eq {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks)
    {y : ℝ} (hy : y ∈ Ioc sys.y₀ sys.Y)
    (heq : phiInt (sys.lam i) sys.g sys.y₀ y 0 = phiInt (sys.lam j) sys.g sys.y₀ y 0)
    (hord : nilpotentOrder (sys.N i) (sys.x₀ i) = nilpotentOrder (sys.N j) (sys.x₀ j)) :
    (fun ε ↦ ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ /
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖) =O[𝓝[>] 0]
      (fun _ ↦ (1 : ℝ)) :=
  (sys.norm_ratio_tendsto_of_phiInt_eq_of_order_eq hi hj hy heq hord).isBigO_one ℝ

/-! ## Spectral crossing window and real crossing point `y_c^ε = y_c + O(ε)` -/

private theorem exists_crossing_window {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) (i j : Fin r) {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y) (hlt : sys.lam j y_c 0 < sys.lam i y_c 0) :
    ∃ δ₀ > 0, ∃ c_diff > 0,
      Icc (y_c - δ₀) (y_c + δ₀) ⊆ Ioo ((sys.y₀ + y_c) / 2) sys.Y ∧
      ∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀), c_diff ≤ sys.lam i y 0 - sys.lam j y 0 := by
  have hy_c_mem : y_c ∈ Icc sys.y₀ sys.Y := Ioo_subset_Icc_self hy_c
  have hnhds : Icc sys.y₀ sys.Y ∈ 𝓝 y_c := Icc_mem_nhds hy_c.1 hy_c.2
  have hc : ContinuousAt (fun y ↦ sys.lam i y 0 - sys.lam j y 0) y_c :=
    (continuousWithinAt_iff_continuousAt hnhds).mp
      (((sys.continuousOn_lam_zero i).sub (sys.continuousOn_lam_zero j)).continuousWithinAt
        hy_c_mem)
  obtain ⟨δ_l, hδ_l, hball⟩ := Metric.mem_nhds_iff.mp
    (hc.eventually (Ici_mem_nhds (by linarith : (sys.lam i y_c 0 - sys.lam j y_c 0) / 2 <
      sys.lam i y_c 0 - sys.lam j y_c 0)))
  let δ₀ := min (min ((y_c - sys.y₀) / 4) ((sys.Y - y_c) / 2)) (δ_l / 2)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min (by linarith [hy_c.1]) (by linarith [hy_c.2]))
    (half_pos hδ_l)
  refine ⟨δ₀, hδ₀, (sys.lam i y_c 0 - sys.lam j y_c 0) / 2, half_pos (sub_pos.mpr hlt),
    fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 : δ₀ ≤ (y_c - sys.y₀) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ₀ ≤ (sys.Y - y_c) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hy.1, hy_c.1], by linarith [hy.2, hy_c.2]⟩
  · have hdl : δ₀ ≤ δ_l / 2 := min_le_right _ _
    exact hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]))

private theorem existsUnique_realCrossingPoint_near_of_lt {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r} {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (hlt : sys.lam j y_c 0 < sys.lam i y_c 0) :
    ∃ δ₀ > 0, Icc (y_c - δ₀) (y_c + δ₀) ⊆ Ioo sys.y₀ sys.Y ∧
      ∀ δ ∈ Ioc 0 δ₀, ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
        (∃! y_c_eps ∈ Icc (y_c - δ₀) (y_c + δ₀),
          phiInt (sys.lam i) sys.g sys.y₀ y_c_eps ε =
            phiInt (sys.lam j) sys.g sys.y₀ y_c_eps ε) ∧
        (∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀),
          phiInt (sys.lam i) sys.g sys.y₀ y ε = phiInt (sys.lam j) sys.g sys.y₀ y ε →
          y ∈ Ioo (y_c - δ) (y_c + δ)) := by
  obtain ⟨δ₀, hδ₀, c_diff, hc_diff, hwin_sub, hc_lb⟩ := sys.exists_crossing_window i j hy_c hlt
  have hsub_y0Y : Icc (y_c - δ₀) (y_c + δ₀) ⊆ Ioo sys.y₀ sys.Y :=
    fun y hy ↦ ⟨by linarith [(hwin_sub hy).1, hy_c.1], (hwin_sub hy).2⟩
  have hsub_δ₀ : Icc (y_c - δ₀) (y_c + δ₀) ⊆ Icc sys.y₀ sys.Y :=
    fun y hy ↦ Ioo_subset_Icc_self (hsub_y0Y hy)
  obtain ⟨ε_g, hε_g, m_g, hm_g, _, _, _, _, hrect_g, hg_bounds, hg_cont, _⟩ :=
    exists_psiInt_eps_bounds sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
      sys.contDiffOn_g sys.g_pos
  obtain ⟨ε_pi, hε_pi, _, _, _, _, C_pi, hC_pi, _, _, _, _, _, _, hphi_i, _⟩ :=
    exists_phiInt_psiInt_eps_bounds sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
      (sys.contDiffOn_lam i) sys.contDiffOn_g sys.g_pos
  obtain ⟨ε_pj, hε_pj, _, _, _, _, C_pj, hC_pj, _, _, _, _, _, _, hphi_j, _⟩ :=
    exists_phiInt_psiInt_eps_bounds sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
      (sys.contDiffOn_lam j) sys.contDiffOn_g sys.g_pos
  obtain ⟨_, _, _, _, L_li, hL_li, _, _, hLip_i⟩ :=
    exists_lipschitz_uncurry_on_Icc_prod sys.y₀_lt_Y.le hε_g hrect_g (sys.contDiffOn_lam i)
  obtain ⟨_, _, _, _, L_lj, hL_lj, _, _, hLip_j⟩ :=
    exists_lipschitz_uncurry_on_Icc_prod sys.y₀_lt_Y.le hε_g hrect_g (sys.contDiffOn_lam j)
  let Δ₀ : ℝ → ℝ := fun y ↦ phiInt (sys.lam i) sys.g sys.y₀ y 0 -
    phiInt (sys.lam j) sys.g sys.y₀ y 0
  have hΔ₀_deriv : ∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀),
      HasDerivWithinAt Δ₀ ((sys.lam i y 0 - sys.lam j y 0) / sys.g y 0)
        (Icc (y_c - δ₀) (y_c + δ₀)) y := fun y hy ↦ by
    have hi_d := hasDerivWithinAt_phiInt (left_mem_Icc.mpr sys.y₀_lt_Y.le) (hsub_δ₀ hy)
      (sys.continuousOn_lam_zero i) sys.continuousOn_g_zero fun s hs ↦ (sys.g_pos s hs).ne'
    have hj_d := hasDerivWithinAt_phiInt (left_mem_Icc.mpr sys.y₀_lt_Y.le) (hsub_δ₀ hy)
      (sys.continuousOn_lam_zero j) sys.continuousOn_g_zero fun s hs ↦ (sys.g_pos s hs).ne'
    exact ((hi_d.fun_sub hj_d).mono hsub_δ₀).congr_deriv (sub_div _ _ _).symm
  have hΔ₀_mono : StrictMonoOn Δ₀ (Icc (y_c - δ₀) (y_c + δ₀)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun y hy ↦ (hΔ₀_deriv y hy).continuousWithinAt)
      (fun y hy ↦ (hΔ₀_deriv y (interior_subset hy)).mono interior_subset)
      (fun y hy ↦ by
        rw [interior_Icc] at hy; have hy0 := Ioo_subset_Icc_self hy
        exact div_pos (hc_diff.trans_le (hc_lb y hy0)) (sys.g_pos y (hsub_δ₀ hy0)))
  have hΔ₀_yc : Δ₀ y_c = 0 := sub_eq_zero.mpr hcross
  let C_phi := C_pi + C_pj + 1
  have hC_phi_pos : 0 < C_phi := by linarith
  let L_lam := L_li + L_lj + 1
  have hL_lam_pos : 0 < L_lam := by linarith
  refine ⟨δ₀, hδ₀, hsub_y0Y, fun δ hδ ↦ ?_⟩
  have hleft_neg : Δ₀ (y_c - δ) < 0 := by
    rw [← hΔ₀_yc]
    exact hΔ₀_mono ⟨by linarith [hδ.2], by linarith [hδ.1, hδ.2]⟩
      ⟨by linarith [hδ₀], by linarith [hδ₀]⟩ (sub_lt_self y_c hδ.1)
  have hright_pos : 0 < Δ₀ (y_c + δ) := by
    rw [← hΔ₀_yc]
    exact hΔ₀_mono ⟨by linarith [hδ₀], by linarith [hδ₀]⟩
      ⟨by linarith [hδ.1, hδ.2], by linarith [hδ.2]⟩ (lt_add_of_pos_right y_c hδ.1)
  let η_end := min (-Δ₀ (y_c - δ)) (Δ₀ (y_c + δ))
  have hη_end : 0 < η_end := lt_min (neg_pos.mpr hleft_neg) hright_pos
  let ε₁ := min (min ε_g (min ε_pi ε_pj)) (min (η_end / (2 * C_phi)) (c_diff / (2 * L_lam)))
  have hε₁ : 0 < ε₁ := lt_min (lt_min hε_g (lt_min hε_pi hε_pj))
    (lt_min (div_pos hη_end (by linarith)) (div_pos hc_diff (by linarith)))
  refine ⟨ε₁, hε₁, fun ε hε ↦ ?_⟩
  have hε_g_mem : ε ∈ Icc (-ε_g) ε_g :=
    ⟨by linarith [hε.1, hε_g], hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε_pi_mem : ε ∈ Icc (-ε_pi) ε_pi :=
    ⟨by linarith [hε.1, hε_pi],
      hε.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hε_pj_mem : ε ∈ Icc (-ε_pj) ε_pj :=
    ⟨by linarith [hε.1, hε_pj],
      hε.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  let Δ_ε : ℝ → ℝ := fun y ↦ phiInt (sys.lam i) sys.g sys.y₀ y ε -
    phiInt (sys.lam j) sys.g sys.y₀ y ε
  have hΔ_deriv : ∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀),
      HasDerivWithinAt Δ_ε ((sys.lam i y ε - sys.lam j y ε) / sys.g y ε)
        (Icc (y_c - δ₀) (y_c + δ₀)) y := fun y hy ↦ by
    have hg0 : ∀ s ∈ Icc sys.y₀ sys.Y, sys.g s ε ≠ 0 :=
      fun s hs ↦ (hm_g.trans_le (hg_bounds s hs ε hε_g_mem).1).ne'
    have hlam_c : ∀ k : Fin r, ContinuousOn (fun s ↦ sys.lam k s ε) (Icc sys.y₀ sys.Y) :=
      fun k ↦ ((sys.contDiffOn_lam k).continuousOn.mono hrect_g).comp
        (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hε_g_mem⟩
    have hi_d := hasDerivWithinAt_phiInt (left_mem_Icc.mpr sys.y₀_lt_Y.le) (hsub_δ₀ hy)
      (hlam_c i) (hg_cont ε hε_g_mem) hg0
    have hj_d := hasDerivWithinAt_phiInt (left_mem_Icc.mpr sys.y₀_lt_Y.le) (hsub_δ₀ hy)
      (hlam_c j) (hg_cont ε hε_g_mem) hg0
    exact ((hi_d.fun_sub hj_d).mono hsub_δ₀).congr_deriv (sub_div _ _ _).symm
  have hΔ_mono : StrictMonoOn Δ_ε (Icc (y_c - δ₀) (y_c + δ₀)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun y hy ↦ (hΔ_deriv y hy).continuousWithinAt)
      (fun y hy ↦ (hΔ_deriv y (interior_subset hy)).mono interior_subset) fun y hy ↦ ?_
    rw [interior_Icc] at hy; have hy0 := Ioo_subset_Icc_self hy
    have hi_lip := (abs_le.mp (hLip_i y (hsub_δ₀ hy0) ε hε_g_mem 0
      ⟨by linarith [hε_g], hε_g.le⟩)).1
    have hj_lip := (abs_le.mp (hLip_j y (hsub_δ₀ hy0) ε hε_g_mem 0
      ⟨by linarith [hε_g], hε_g.le⟩)).2
    rw [sub_zero, abs_of_pos hε.1] at hi_lip hj_lip
    have hL_bd : L_lam * ε ≤ c_diff / 2 :=
      (mul_le_mul_of_nonneg_left (hε.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
        hL_lam_pos.le).trans_eq (by field_simp [hL_lam_pos.ne'])
    have hnum_pos : 0 < sys.lam i y ε - sys.lam j y ε := by
      have h0 := hc_lb y hy0
      linarith [mul_le_mul_of_nonneg_right (by linarith : L_li + L_lj ≤ L_lam) hε.1.le]
    exact div_pos hnum_pos (hm_g.trans_le (hg_bounds y (hsub_δ₀ hy0) ε hε_g_mem).1)
  have h_close : ∀ y ∈ Icc sys.y₀ sys.Y, |Δ_ε y - Δ₀ y| < η_end := fun y hy ↦ by
    have hi_b := hphi_i y hy ε hε_pi_mem
    have hj_b := hphi_j y hy ε hε_pj_mem
    rw [abs_of_pos hε.1] at hi_b hj_b
    have htri : |Δ_ε y - Δ₀ y| ≤ (C_pi + C_pj) * ε := calc
      |Δ_ε y - Δ₀ y| = |(phiInt (sys.lam i) sys.g sys.y₀ y ε -
          phiInt (sys.lam i) sys.g sys.y₀ y 0) -
          (phiInt (sys.lam j) sys.g sys.y₀ y ε - phiInt (sys.lam j) sys.g sys.y₀ y 0)| := by
        dsimp only [Δ_ε, Δ₀]; ring_nf
      _ ≤ |phiInt (sys.lam i) sys.g sys.y₀ y ε - phiInt (sys.lam i) sys.g sys.y₀ y 0| +
          |phiInt (sys.lam j) sys.g sys.y₀ y ε - phiInt (sys.lam j) sys.g sys.y₀ y 0| :=
        abs_sub _ _
      _ ≤ (C_pi + C_pj) * ε := by linarith
    have hlt_c : (C_pi + C_pj) * ε < (2 * C_phi) * (η_end / (2 * C_phi)) := by
      have h1 : (C_pi + C_pj) * ε ≤ C_phi * ε := mul_le_mul_of_nonneg_right
        (by dsimp [C_phi]; linarith) hε.1.le
      have h2 : C_phi * ε < (2 * C_phi) * ε := by
        have : 0 < C_phi := by positivity
        nlinarith [hε.1]
      exact (h1.trans_lt h2).trans_le (mul_le_mul_of_nonneg_left
        (hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))) (by positivity))
    exact htri.trans_lt (hlt_c.trans_eq (mul_div_cancel₀ η_end (by positivity)))
  have hΔ_left : Δ_ε (y_c - δ) < 0 := by
    have hbd := (abs_lt.mp (h_close (y_c - δ)
      (hsub_δ₀ ⟨by linarith [hδ.2], by linarith [hδ.1, hδ.2]⟩))).2
    linarith [min_le_left (-Δ₀ (y_c - δ)) (Δ₀ (y_c + δ))]
  have hΔ_right : 0 < Δ_ε (y_c + δ) := by
    have hbd := (abs_lt.mp (h_close (y_c + δ)
      (hsub_δ₀ ⟨by linarith [hδ.1, hδ.2], by linarith [hδ.2]⟩))).1
    linarith [min_le_right (-Δ₀ (y_c - δ)) (Δ₀ (y_c + δ))]
  have hsub_δ_δ₀ : Icc (y_c - δ) (y_c + δ) ⊆ Icc (y_c - δ₀) (y_c + δ₀) :=
    Icc_subset_Icc (by linarith [hδ.2]) (by linarith [hδ.2])
  obtain ⟨y_c_eps, ⟨hy_Ioo, hy_zero⟩, _⟩ :=
    existsUnique_zero_Ioo_of_continuousOn_strictMonoOn (by linarith [hδ.1])
      (fun y hy ↦ (hΔ_deriv y (hsub_δ_δ₀ hy)).continuousWithinAt.mono hsub_δ_δ₀)
      (hΔ_mono.mono hsub_δ_δ₀) hΔ_left hΔ_right
  have hy_Icc₀ : y_c_eps ∈ Icc (y_c - δ₀) (y_c + δ₀) := hsub_δ_δ₀ (Ioo_subset_Icc_self hy_Ioo)
  have huniq₀ : ∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀), Δ_ε y = 0 → y = y_c_eps := fun y hy hzy ↦ by
    rcases lt_trichotomy y y_c_eps with h1 | rfl | h2
    · linarith [hΔ_mono hy hy_Icc₀ h1]
    · rfl
    · linarith [hΔ_mono hy_Icc₀ hy h2]
  exact ⟨⟨y_c_eps, ⟨hy_Icc₀, sub_eq_zero.mp hy_zero⟩,
      fun y ⟨hy_Icc, hzeq⟩ ↦ huniq₀ y hy_Icc (sub_eq_zero.mpr hzeq)⟩,
    fun y hy_Icc hzeq ↦ (huniq₀ y hy_Icc (sub_eq_zero.mpr hzeq)).symm ▸ hy_Ioo⟩

/-- Unique local existence of the real crossing point `y_c^ε` solving
`Φ_i(y_c^ε, ε; y₀) = Φ_j(y_c^ε, ε; y₀)` near any transverse spectral crossing `y_c ∈ (y₀, Y)`
with `λ_i(y_c, 0) ≠ λ_j(y_c, 0)`. -/
theorem existsUnique_realCrossingPoint_near {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r} {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0) :
    ∃ δ₀ > 0, Icc (y_c - δ₀) (y_c + δ₀) ⊆ Ioo sys.y₀ sys.Y ∧
      ∀ δ ∈ Ioc 0 δ₀, ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
        (∃! y_c_eps ∈ Icc (y_c - δ₀) (y_c + δ₀),
          phiInt (sys.lam i) sys.g sys.y₀ y_c_eps ε =
            phiInt (sys.lam j) sys.g sys.y₀ y_c_eps ε) ∧
        (∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀),
          phiInt (sys.lam i) sys.g sys.y₀ y ε = phiInt (sys.lam j) sys.g sys.y₀ y ε →
          y ∈ Ioo (y_c - δ) (y_c + δ)) := by
  rcases lt_or_gt_of_ne htrans with hlt | hgt
  · obtain ⟨δ₀, hδ₀, hsub, h⟩ := sys.existsUnique_realCrossingPoint_near_of_lt hy_c hcross.symm hlt
    refine ⟨δ₀, hδ₀, hsub, fun δ hδ ↦ ?_⟩
    obtain ⟨ε₁, hε₁, hε⟩ := h δ hδ
    refine ⟨ε₁, hε₁, fun ε hε' ↦ ?_⟩
    obtain ⟨⟨y_c_eps, ⟨hy1, hy2⟩, hy3⟩, hy4⟩ := hε ε hε'
    exact ⟨⟨y_c_eps, ⟨hy1, hy2.symm⟩, fun y ⟨hy_Icc, hzeq⟩ ↦ hy3 y ⟨hy_Icc, hzeq.symm⟩⟩,
      fun y hy_Icc hzeq ↦ hy4 y hy_Icc hzeq.symm⟩
  · exact sys.existsUnique_realCrossingPoint_near_of_lt hy_c hcross hgt

/-- Canonical radius of the local uniqueness window around a transverse crossing `y_c`. -/
noncomputable def realCrossingRadius {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) (i j : Fin r) (y_c : ℝ) : ℝ :=
  Classical.epsilon fun δ₀ ↦ 0 < δ₀ ∧ Icc (y_c - δ₀) (y_c + δ₀) ⊆ Ioo sys.y₀ sys.Y ∧
    ∀ δ ∈ Ioc 0 δ₀, ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
      (∃! y_c_eps ∈ Icc (y_c - δ₀) (y_c + δ₀),
        phiInt (sys.lam i) sys.g sys.y₀ y_c_eps ε =
          phiInt (sys.lam j) sys.g sys.y₀ y_c_eps ε) ∧
      (∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀),
        phiInt (sys.lam i) sys.g sys.y₀ y ε = phiInt (sys.lam j) sys.g sys.y₀ y ε →
        y ∈ Ioo (y_c - δ) (y_c + δ))

/-- Specification of `realCrossingRadius`. -/
theorem realCrossingRadius_spec {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r} {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0) :
    0 < sys.realCrossingRadius i j y_c ∧
      Icc (y_c - sys.realCrossingRadius i j y_c) (y_c + sys.realCrossingRadius i j y_c) ⊆
        Ioo sys.y₀ sys.Y ∧
      ∀ δ ∈ Ioc 0 (sys.realCrossingRadius i j y_c), ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
        (∃! y_c_eps ∈ Icc (y_c - sys.realCrossingRadius i j y_c)
            (y_c + sys.realCrossingRadius i j y_c),
          phiInt (sys.lam i) sys.g sys.y₀ y_c_eps ε =
            phiInt (sys.lam j) sys.g sys.y₀ y_c_eps ε) ∧
        (∀ y ∈ Icc (y_c - sys.realCrossingRadius i j y_c)
            (y_c + sys.realCrossingRadius i j y_c),
          phiInt (sys.lam i) sys.g sys.y₀ y ε = phiInt (sys.lam j) sys.g sys.y₀ y ε →
          y ∈ Ioo (y_c - δ) (y_c + δ)) :=
  Classical.epsilon_spec (sys.existsUnique_realCrossingPoint_near hy_c hcross htrans)

/-- Canonical finite-`ε` spectral crossing point `y_c^ε` near `y_c`. -/
noncomputable def realCrossingPoint {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) (i j : Fin r) (y_c ε : ℝ) : ℝ :=
  Classical.epsilon fun y ↦
    y ∈ Ioo (y_c - sys.realCrossingRadius i j y_c) (y_c + sys.realCrossingRadius i j y_c) ∧
    phiInt (sys.lam i) sys.g sys.y₀ y ε = phiInt (sys.lam j) sys.g sys.y₀ y ε

/-- Definitional unfolding of `realCrossingPoint`. -/
theorem realCrossingPoint_def {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) (i j : Fin r) (y_c ε : ℝ) :
    sys.realCrossingPoint i j y_c ε = Classical.epsilon fun y ↦
      y ∈ Ioo (y_c - sys.realCrossingRadius i j y_c) (y_c + sys.realCrossingRadius i j y_c) ∧
      phiInt (sys.lam i) sys.g sys.y₀ y ε = phiInt (sys.lam j) sys.g sys.y₀ y ε := by rfl

/-- Eventually as `ε → 0⁺`, `sys.realCrossingPoint i j y_c ε` lies in
`(y_c - realCrossingRadius, y_c + realCrossingRadius)` and solves
`Φ_i(y_c^ε, ε; y₀) = Φ_j(y_c^ε, ε; y₀)`. -/
theorem eventually_realCrossingPoint_spec {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r} {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0) :
    ∀ᶠ ε in 𝓝[>] 0,
      sys.realCrossingPoint i j y_c ε ∈
        Ioo (y_c - sys.realCrossingRadius i j y_c) (y_c + sys.realCrossingRadius i j y_c) ∧
      phiInt (sys.lam i) sys.g sys.y₀ (sys.realCrossingPoint i j y_c ε) ε =
        phiInt (sys.lam j) sys.g sys.y₀ (sys.realCrossingPoint i j y_c ε) ε := by
  obtain ⟨hδ₀, _, hnear⟩ := sys.realCrossingRadius_spec hy_c hcross htrans
  obtain ⟨ε₁, hε₁, hex⟩ := hnear (sys.realCrossingRadius i j y_c) ⟨hδ₀, le_rfl⟩
  filter_upwards [Ioc_mem_nhdsGT hε₁] with ε hε
  obtain ⟨⟨y, ⟨hy_Icc, hy_eq⟩, _⟩, hIoo⟩ := hex ε hε
  exact Classical.epsilon_spec
    (p := fun y ↦ y ∈ Ioo (y_c - sys.realCrossingRadius i j y_c)
        (y_c + sys.realCrossingRadius i j y_c) ∧
      phiInt (sys.lam i) sys.g sys.y₀ y ε = phiInt (sys.lam j) sys.g sys.y₀ y ε)
    ⟨y, hIoo y hy_Icc hy_eq, hy_eq⟩

/-- Convergence `sys.realCrossingPoint i j y_c ε → y_c` as `ε → 0⁺`. -/
theorem tendsto_realCrossingPoint {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r} {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0) :
    Tendsto (sys.realCrossingPoint i j y_c) (𝓝[>] 0) (𝓝 y_c) := by
  rw [Metric.tendsto_nhds]; intro r_b hr_b
  obtain ⟨hδ₀, _, hnear⟩ := sys.realCrossingRadius_spec hy_c hcross htrans
  let δ := min (sys.realCrossingRadius i j y_c) (r_b / 2)
  obtain ⟨ε₁, hε₁, hex⟩ := hnear δ ⟨lt_min hδ₀ (half_pos hr_b), min_le_left _ _⟩
  filter_upwards [Ioc_mem_nhdsGT hε₁,
    sys.eventually_realCrossingPoint_spec hy_c hcross htrans] with ε hε hspec
  have hmem := (hex ε hε).2 (sys.realCrossingPoint i j y_c ε)
    (Ioo_subset_Icc_self hspec.1) hspec.2
  rw [Real.dist_eq, abs_lt]
  have h1 : δ ≤ r_b / 2 := min_le_right _ _
  constructor <;> linarith [hmem.1, hmem.2]

/-- First-order convergence rate `y_c^ε = y_c + O(ε)` of the real spectral crossing point. -/
theorem realCrossingPoint_sub_isBigO_id {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r} {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0) :
    (fun ε ↦ sys.realCrossingPoint i j y_c ε - y_c) =O[𝓝[>] 0] id := by
  obtain ⟨ε_g, hε_g, m_g, hm_g, M_g, _, _, _, hrect_g, hg_bounds, _, _⟩ :=
    exists_psiInt_eps_bounds sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
      sys.contDiffOn_g sys.g_pos
  obtain ⟨ε_pi, hε_pi, _, _, _, _, C_pi, hC_pi, _, _, _, _, _, _, hphi_i, _⟩ :=
    exists_phiInt_psiInt_eps_bounds sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
      (sys.contDiffOn_lam i) sys.contDiffOn_g sys.g_pos
  obtain ⟨ε_pj, hε_pj, _, _, _, _, C_pj, hC_pj, _, _, _, _, _, _, hphi_j, _⟩ :=
    exists_phiInt_psiInt_eps_bounds sys.y₀_lt_Y sys.isOpen_U sys.Icc_prod_zero_subset_U
      (sys.contDiffOn_lam j) sys.contDiffOn_g sys.g_pos
  have hy_c_mem : y_c ∈ Icc sys.y₀ sys.Y := Ioo_subset_Icc_self hy_c
  obtain ⟨L_i, hL_i, htay_i⟩ := sys.exists_phiInt_taylor_at hε_g hm_g hrect_g hg_bounds i hy_c_mem
  obtain ⟨L_j, hL_j, htay_j⟩ := sys.exists_phiInt_taylor_at hε_g hm_g hrect_g hg_bounds j hy_c_mem
  let a_diff := (sys.lam i y_c 0 - sys.lam j y_c 0) / sys.g y_c 0
  have ha_ne : a_diff ≠ 0 := div_ne_zero (sub_ne_zero.mpr htrans) (sys.g_pos y_c hy_c_mem).ne'
  have ha_pos : 0 < |a_diff| := abs_pos.mpr ha_ne
  let L_tot := (L_i + L_j) / 2
  have hL_tot : 0 ≤ L_tot := by positivity
  let C_phi := C_pi + C_pj
  have hC_phi : 0 ≤ C_phi := add_nonneg hC_pi hC_pj
  have hhalf_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      L_tot * |sys.realCrossingPoint i j y_c ε - y_c| ≤ |a_diff| / 2 := by
    have ht : Tendsto (fun ε ↦ L_tot * |sys.realCrossingPoint i j y_c ε - y_c|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_self, abs_zero, mul_zero] using
        (((sys.tendsto_realCrossingPoint hy_c hcross htrans).sub_const y_c).abs.const_mul L_tot)
    exact ht (Iic_mem_nhds (half_pos ha_pos))
  rw [Asymptotics.isBigO_iff]; refine ⟨2 * C_phi / |a_diff|, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min hε_pi hε_pj),
    sys.eventually_realCrossingPoint_spec hy_c hcross htrans, hhalf_ev,
    sys.tendsto_realCrossingPoint hy_c hcross htrans (Icc_mem_nhds hy_c.1 hy_c.2)] with
    ε hε hspec hhalf hy_mem
  set y := sys.realCrossingPoint i j y_c ε
  have hε_pi_mem : ε ∈ Icc (-ε_pi) ε_pi :=
    ⟨by linarith [hε.1, hε_pi], hε.2.trans (min_le_left _ _)⟩
  have hε_pj_mem : ε ∈ Icc (-ε_pj) ε_pj :=
    ⟨by linarith [hε.1, hε_pj], hε.2.trans (min_le_right _ _)⟩
  have hdiff_zero : |phiInt (sys.lam i) sys.g sys.y₀ y 0 -
      phiInt (sys.lam j) sys.g sys.y₀ y 0| ≤ C_phi * ε := by
    have h1 := hphi_i y hy_mem ε hε_pi_mem
    have h2 := hphi_j y hy_mem ε hε_pj_mem
    rw [abs_of_pos hε.1] at h1 h2
    calc |phiInt (sys.lam i) sys.g sys.y₀ y 0 - phiInt (sys.lam j) sys.g sys.y₀ y 0|
        = |(phiInt (sys.lam i) sys.g sys.y₀ y 0 - phiInt (sys.lam i) sys.g sys.y₀ y ε) +
            (phiInt (sys.lam j) sys.g sys.y₀ y ε - phiInt (sys.lam j) sys.g sys.y₀ y 0)| := by
          rw [hspec.2]; ring_nf
      _ ≤ |phiInt (sys.lam i) sys.g sys.y₀ y 0 - phiInt (sys.lam i) sys.g sys.y₀ y ε| +
            |phiInt (sys.lam j) sys.g sys.y₀ y ε - phiInt (sys.lam j) sys.g sys.y₀ y 0| :=
          abs_add_le _ _
      _ ≤ C_phi * ε := by rw [abs_sub_comm]; dsimp [C_phi]; linarith
  have htay_diff : |a_diff * (y - y_c)| ≤
      |phiInt (sys.lam i) sys.g sys.y₀ y 0 - phiInt (sys.lam j) sys.g sys.y₀ y 0| +
        L_tot * (y - y_c) ^ 2 := by
    have hti := htay_i y hy_mem; have htj := htay_j y hy_mem
    have hid : a_diff * (y - y_c) = (phiInt (sys.lam i) sys.g sys.y₀ y 0 -
        phiInt (sys.lam j) sys.g sys.y₀ y 0) -
        ((phiInt (sys.lam i) sys.g sys.y₀ y 0 - phiInt (sys.lam i) sys.g sys.y₀ y_c 0 -
          (sys.lam i y_c 0 / sys.g y_c 0) * (y - y_c)) -
         (phiInt (sys.lam j) sys.g sys.y₀ y 0 - phiInt (sys.lam j) sys.g sys.y₀ y_c 0 -
          (sys.lam j y_c 0 / sys.g y_c 0) * (y - y_c))) := by
      dsimp only [a_diff]; rw [hcross, sub_div]; ring
    rw [hid]
    calc |_| ≤ |phiInt (sys.lam i) sys.g sys.y₀ y 0 - phiInt (sys.lam j) sys.g sys.y₀ y 0| +
          |(phiInt (sys.lam i) sys.g sys.y₀ y 0 - phiInt (sys.lam i) sys.g sys.y₀ y_c 0 -
            (sys.lam i y_c 0 / sys.g y_c 0) * (y - y_c)) -
           (phiInt (sys.lam j) sys.g sys.y₀ y 0 - phiInt (sys.lam j) sys.g sys.y₀ y_c 0 -
            (sys.lam j y_c 0 / sys.g y_c 0) * (y - y_c))| := abs_sub _ _
      _ ≤ |phiInt (sys.lam i) sys.g sys.y₀ y 0 - phiInt (sys.lam j) sys.g sys.y₀ y 0| +
            ((L_i / 2) * (y - y_c) ^ 2 + (L_j / 2) * (y - y_c) ^ 2) := by
          gcongr; exact (abs_sub _ _).trans (add_le_add hti htj)
      _ = _ := by dsimp [L_tot]; ring
  have hsq : L_tot * (y - y_c) ^ 2 ≤ (|a_diff| / 2) * |y - y_c| := by
    rw [← sq_abs, sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)
  have hlin : (|a_diff| / 2) * |y - y_c| ≤ C_phi * ε := by
    rw [abs_mul] at htay_diff; linarith
  dsimp only [id]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε.1]
  have hdiv := (le_div_iff₀ (half_pos ha_pos)).mpr
    (by linarith : |y - y_c| * (|a_diff| / 2) ≤ C_phi * ε)
  refine hdiv.trans_eq ?_; field_simp [ha_pos.ne']

/-! ## Switching point `y_{sw}^ε`, dominance flip, and `\eqref{eq:sw_domination}` -/

private theorem logDiff_eq_log_div {a b x₀a x₀b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx₀a : 0 < x₀a) (hx₀b : 0 < x₀b) :
    Real.log (a / x₀a) - Real.log (b / x₀b) + Real.log (x₀a / x₀b) = Real.log (a / b) := by
  rw [Real.log_div ha.ne' hx₀a.ne', Real.log_div hb.ne' hx₀b.ne',
    Real.log_div hx₀a.ne' hx₀b.ne', Real.log_div ha.ne' hb.ne']
  ring

private theorem existsUnique_switchingPoint_near_of_lt {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks) {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (hlt : sys.lam j y_c 0 < sys.lam i y_c 0) :
    ∃ δ₀ > 0, Icc (y_c - δ₀) (y_c + δ₀) ⊆ Ioo sys.y₀ sys.Y ∧
      ∀ δ ∈ Ioc 0 δ₀, ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
        (∃! y_sw ∈ Icc (y_c - δ₀) (y_c + δ₀),
          ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y_sw ε (sys.x₀ i)‖ =
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y_sw ε (sys.x₀ j)‖) ∧
        (∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀),
          ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ =
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ →
          y ∈ Ioo (y_c - δ) (y_c + δ)) ∧
        (∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀), ∀ y_sw ∈ Icc (y_c - δ₀) (y_c + δ₀),
          ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y_sw ε (sys.x₀ i)‖ =
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y_sw ε (sys.x₀ j)‖ →
          (y < y_sw →
            ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ <
              ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖) ∧
          (y_sw < y →
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ <
              ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖)) := by
  have hi_ne := (sys.mem_activeBlocks i).mp hi
  have hj_ne := (sys.mem_activeBlocks j).mp hj
  have hxi_pos : 0 < ‖sys.x₀ i‖ := norm_pos_iff.mpr hi_ne
  have hxj_pos : 0 < ‖sys.x₀ j‖ := norm_pos_iff.mpr hj_ne
  obtain ⟨δ₀, hδ₀, c_diff, hc_diff, hwin_sub, hc_lb⟩ := sys.exists_crossing_window i j hy_c hlt
  have hsub_y0Y : Icc (y_c - δ₀) (y_c + δ₀) ⊆ Ioo sys.y₀ sys.Y :=
    fun y hy ↦ ⟨by linarith [(hwin_sub hy).1, hy_c.1], (hwin_sub hy).2⟩
  have hsub_δ₀ : Icc (y_c - δ₀) (y_c + δ₀) ⊆ Icc sys.y₀ sys.Y :=
    fun y hy ↦ Ioo_subset_Icc_self (hsub_y0Y hy)
  have hy_ref : (sys.y₀ + y_c) / 2 ∈ Ioc sys.y₀ sys.Y :=
    ⟨by linarith [hy_c.1], by linarith [hy_c.1, hy_c.2]⟩
  have hsub_refY : Icc (y_c - δ₀) (y_c + δ₀) ⊆ Icc ((sys.y₀ + y_c) / 2) sys.Y :=
    fun y hy ↦ Ioo_subset_Icc_self (hwin_sub hy)
  obtain ⟨ε_u, hε_u, m_g, hm_g, M_g, hM_g, C_u, hC_u, _, hg_bounds, hg_cont, hlam_cont,
      hlam_lip, hrem_der⟩ := sys.exists_unif_competing_bounds_on_Icc hy_ref
  let Δ₀ : ℝ → ℝ := fun y ↦ phiInt (sys.lam i) sys.g sys.y₀ y 0 -
    phiInt (sys.lam j) sys.g sys.y₀ y 0
  have hΔ₀_deriv : ∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀),
      HasDerivWithinAt Δ₀ ((sys.lam i y 0 - sys.lam j y 0) / sys.g y 0)
        (Icc (y_c - δ₀) (y_c + δ₀)) y := fun y hy ↦ by
    have hi_d := hasDerivWithinAt_phiInt (left_mem_Icc.mpr sys.y₀_lt_Y.le) (hsub_δ₀ hy)
      (sys.continuousOn_lam_zero i) sys.continuousOn_g_zero fun s hs ↦ (sys.g_pos s hs).ne'
    have hj_d := hasDerivWithinAt_phiInt (left_mem_Icc.mpr sys.y₀_lt_Y.le) (hsub_δ₀ hy)
      (sys.continuousOn_lam_zero j) sys.continuousOn_g_zero fun s hs ↦ (sys.g_pos s hs).ne'
    exact ((hi_d.fun_sub hj_d).mono hsub_δ₀).congr_deriv (sub_div _ _ _).symm
  have hΔ₀_mono : StrictMonoOn Δ₀ (Icc (y_c - δ₀) (y_c + δ₀)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun y hy ↦ (hΔ₀_deriv y hy).continuousWithinAt)
      (fun y hy ↦ (hΔ₀_deriv y (interior_subset hy)).mono interior_subset)
      (fun y hy ↦ by
        rw [interior_Icc] at hy; have hy0 := Ioo_subset_Icc_self hy
        exact div_pos (hc_diff.trans_le (hc_lb y hy0)) (sys.g_pos y (hsub_δ₀ hy0)))
  have hΔ₀_yc : Δ₀ y_c = 0 := sub_eq_zero.mpr hcross
  let d_diff : ℝ := |(nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
    (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)|
  let K_c : ℝ := 2 * C_u + |Real.log (‖sys.x₀ i‖ / ‖sys.x₀ j‖)|
  have hK_c : 0 ≤ K_c := by positivity
  have htend_log : Tendsto (fun ε : ℝ ↦ d_diff * (ε * Real.log (1 / ε)) + K_c * ε)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero, add_zero] using
      (tendsto_eps_mul_log_inv_nhdsGT_zero.const_mul d_diff).add
        (((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul K_c)
  refine ⟨δ₀, hδ₀, hsub_y0Y, fun δ hδ ↦ ?_⟩
  have hleft_neg : Δ₀ (y_c - δ) < 0 := by
    rw [← hΔ₀_yc]
    exact hΔ₀_mono ⟨by linarith [hδ.2], by linarith [hδ.1, hδ.2]⟩
      ⟨by linarith [hδ₀], by linarith [hδ₀]⟩ (sub_lt_self y_c hδ.1)
  have hright_pos : 0 < Δ₀ (y_c + δ) := by
    rw [← hΔ₀_yc]
    exact hΔ₀_mono ⟨by linarith [hδ₀], by linarith [hδ₀]⟩
      ⟨by linarith [hδ.1, hδ.2], by linarith [hδ.2]⟩ (lt_add_of_pos_right y_c hδ.1)
  let η_end := min (-Δ₀ (y_c - δ)) (Δ₀ (y_c + δ))
  have hη_end : 0 < η_end := lt_min (neg_pos.mpr hleft_neg) hright_pos
  have hε_all : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ∈ Ioc 0 (min ε_u 1) ∧ 2 * C_u * ε < c_diff / 2 ∧
      (c_diff / (2 * M_g) - ε * (2 * C_u)) > 0 ∧
      d_diff * (ε * Real.log (1 / ε)) + K_c * ε < η_end := by
    have h2_tend : Tendsto (fun ε : ℝ ↦ 2 * C_u * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul
          (2 * C_u)
    have h3_tend : Tendsto (fun ε : ℝ ↦ c_diff / (2 * M_g) - ε * (2 * C_u))
        (𝓝[>] 0) (𝓝 (c_diff / (2 * M_g))) := by
      simpa only [id_eq, zero_mul, sub_zero] using
        (tendsto_const_nhds (x := c_diff / (2 * M_g))).sub
          (((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).mul_const
            (2 * C_u))
    have h2_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * C_u * ε < c_diff / 2 :=
      h2_tend (Iio_mem_nhds (half_pos hc_diff))
    have h3_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < c_diff / (2 * M_g) - ε * (2 * C_u) :=
      h3_tend (Ioi_mem_nhds (div_pos hc_diff (mul_pos zero_lt_two hM_g)))
    exact Filter.Eventually.and (Ioc_mem_nhdsGT (lt_min hε_u zero_lt_one))
      (h2_ev.and (h3_ev.and (htend_log (Iio_mem_nhds hη_end))))
  obtain ⟨r_ev, hr_ev, h_ev⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hε_all
  refine ⟨r_ev / 2, half_pos hr_ev, fun ε hε ↦ ?_⟩
  rcases h_ev ⟨hε.1, hε.2.trans_lt (half_lt_self hr_ev)⟩ with
    ⟨hε_u1, h2Cu_eps, hpos_der, hlog_lt⟩
  have hε_u_mem : ε ∈ Ioc 0 ε_u := ⟨hε.1, hε_u1.2.trans (min_le_left _ _)⟩
  have hε_icc : ε ∈ Icc (-ε_u) ε_u := ⟨by linarith [hε.1, hε_u], hε_u_mem.2⟩
  have hlog_nn : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (one_le_one_div hε.1 (hε_u1.2.trans (min_le_right _ _)))
  let logDiff : ℝ → ℝ := fun y ↦
    logNormRatio (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i) -
    logNormRatio (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j) +
    Real.log (‖sys.x₀ i‖ / ‖sys.x₀ j‖)
  have hlogDiff_eq : ∀ y : ℝ, logDiff y =
      Real.log (‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ /
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖) := fun y ↦ by
    dsimp only [logDiff]; rw [logNormRatio_def, logNormRatio_def]
    exact logDiff_eq_log_div
      (norm_pos_iff.mpr (nilpotentFastProfile_ne_zero _ _ _ _ _ _ hi_ne))
      (norm_pos_iff.mpr (nilpotentFastProfile_ne_zero _ _ _ _ _ _ hj_ne)) hxi_pos hxj_pos
  have hlogDiff_deriv : ∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀),
      HasDerivWithinAt logDiff
        ((sys.lam i y ε - sys.lam j y ε) / (ε * sys.g y ε) +
          (nilpotentDerivRemainder sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i) -
            nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)))
        (Icc (y_c - δ₀) (y_c + δ₀)) y := fun y hy ↦ by
    have hg0 : ∀ s ∈ Icc sys.y₀ sys.Y, sys.g s ε ≠ 0 :=
      fun s hs ↦ (hm_g.trans_le (hg_bounds s hs ε hε_icc).1).ne'
    have hi_d := hasDerivWithinAt_logNormRatio_remainder (sys.lam i) sys.g (sys.N i) hi_ne
      (left_mem_Icc.mpr sys.y₀_lt_Y.le) (hsub_δ₀ hy) (hlam_cont i ε hε_icc)
      (hg_cont ε hε_icc) hg0
    have hj_d := hasDerivWithinAt_logNormRatio_remainder (sys.lam j) sys.g (sys.N j) hj_ne
      (left_mem_Icc.mpr sys.y₀_lt_Y.le) (hsub_δ₀ hy) (hlam_cont j ε hε_icc)
      (hg_cont ε hε_icc) hg0
    have hsub_d := ((hi_d.sub hj_d).add_const (Real.log (‖sys.x₀ i‖ / ‖sys.x₀ j‖))).mono hsub_δ₀
    refine hsub_d.congr_deriv ?_; rw [sub_div]; ring
  have hlogDiff_mono : StrictMonoOn logDiff (Icc (y_c - δ₀) (y_c + δ₀)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun y hy ↦ (hlogDiff_deriv y hy).continuousWithinAt)
      (fun y hy ↦ (hlogDiff_deriv y (interior_subset hy)).mono interior_subset) fun y hy ↦ ?_
    rw [interior_Icc] at hy; have hy0 := Ioo_subset_Icc_self hy
    have hgi := hg_bounds y (hsub_δ₀ hy0) ε hε_icc
    have hli := (abs_le.mp (hlam_lip i hi y (hsub_δ₀ hy0) ε hε_icc).2.1).1
    have hlj := (abs_le.mp (hlam_lip j hj y (hsub_δ₀ hy0) ε hε_icc).2.1).2
    rw [abs_of_pos hε.1] at hli hlj
    have hdiff_lb : c_diff / 2 ≤ sys.lam i y ε - sys.lam j y ε := by
      have h0 := hc_lb y hy0; linarith
    have hgs : 0 < sys.g y ε := hm_g.trans_le hgi.1
    have hdiv_lb : c_diff / (2 * M_g) ≤ (sys.lam i y ε - sys.lam j y ε) / sys.g y ε := calc
      c_diff / (2 * M_g) = (c_diff / 2) / M_g := by ring
      _ ≤ (c_diff / 2) / sys.g y ε := div_le_div_of_nonneg_left (half_pos hc_diff).le hgs hgi.2
      _ ≤ (sys.lam i y ε - sys.lam j y ε) / sys.g y ε := div_le_div_of_nonneg_right hdiff_lb hgs.le
    have hri := (abs_le.mp (hrem_der i hi y (hsub_refY hy0) ε hε_u_mem).2).1
    have hrj := (abs_le.mp (hrem_der j hj y (hsub_refY hy0) ε hε_u_mem).2).2
    have hr_lb : -(2 * C_u) ≤ nilpotentDerivRemainder sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i) -
        nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j) := by linarith
    have hnum_pos : 0 < (sys.lam i y ε - sys.lam j y ε) / sys.g y ε +
        ε * (nilpotentDerivRemainder sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i) -
          nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)) := by
      have hmul := mul_le_mul_of_nonneg_left hr_lb hε.1.le
      linarith [show -(ε * (2 * C_u)) = ε * -(2 * C_u) by ring]
    rw [show (sys.lam i y ε - sys.lam j y ε) / (ε * sys.g y ε) +
        (nilpotentDerivRemainder sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i) -
          nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)) =
        ((sys.lam i y ε - sys.lam j y ε) / sys.g y ε +
          ε * (nilpotentDerivRemainder sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i) -
            nilpotentDerivRemainder sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j))) / ε by
        field_simp [hε.1.ne']]
    exact div_pos hnum_pos hε.1
  have h_logDiff_bound : ∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀),
      |ε * logDiff y - Δ₀ y| < η_end := fun y hy ↦ by
    have hri := (hrem_der i hi y (hsub_refY hy) ε hε_u_mem).1
    have hrj := (hrem_der j hj y (hsub_refY hy) ε hε_u_mem).1
    have htri : |logDiff y - (Δ₀ y / ε + ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
        (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * Real.log (1 / ε))| ≤ K_c := by
      rw [show logDiff y - (Δ₀ y / ε + ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * Real.log (1 / ε)) =
          (logNormRatio (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i) -
            (phiInt (sys.lam i) sys.g sys.y₀ y 0 / ε +
              (nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) * Real.log (1 / ε))) -
          (logNormRatio (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j) -
            (phiInt (sys.lam j) sys.g sys.y₀ y 0 / ε +
              (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * Real.log (1 / ε))) +
          Real.log (‖sys.x₀ i‖ / ‖sys.x₀ j‖) by dsimp only [logDiff, Δ₀]; ring]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hri hrj))
        le_rfl)).trans (by dsimp [K_c]; linarith)
    have hmul : |ε * logDiff y - (Δ₀ y + ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
        (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * (ε * Real.log (1 / ε)))| ≤ K_c * ε := by
      calc |ε * logDiff y - (Δ₀ y + ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
              (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * (ε * Real.log (1 / ε)))|
          = |ε * (logDiff y - (Δ₀ y / ε + ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
              (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * Real.log (1 / ε)))| := by
            congr 1; field_simp [hε.1.ne']
        _ = ε * |logDiff y - (Δ₀ y / ε + ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
              (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * Real.log (1 / ε))| := by
            rw [abs_mul, abs_of_pos hε.1]
        _ ≤ ε * K_c := mul_le_mul_of_nonneg_left htri hε.1.le
        _ = K_c * ε := mul_comm _ _
    have hsub : |ε * logDiff y - Δ₀ y| ≤
        d_diff * (ε * Real.log (1 / ε)) + K_c * ε := by
      have h0 : |((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * (ε * Real.log (1 / ε))| =
          d_diff * (ε * Real.log (1 / ε)) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hε.1.le hlog_nn)]
      have heq : ε * logDiff y - Δ₀ y = (ε * logDiff y - (Δ₀ y + ((nilpotentOrder (sys.N i)
          (sys.x₀ i) : ℝ) - (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) *
          (ε * Real.log (1 / ε)))) + ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * (ε * Real.log (1 / ε)) := by ring
      rw [heq]; linarith [abs_add_le (ε * logDiff y - (Δ₀ y + ((nilpotentOrder (sys.N i)
        (sys.x₀ i) : ℝ) - (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * (ε * Real.log (1 / ε))))
        (((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * (ε * Real.log (1 / ε)))]
    exact hsub.trans_lt hlog_lt
  have hlogDiff_left : logDiff (y_c - δ) < 0 := by
    have h1 := (abs_lt.mp (h_logDiff_bound (y_c - δ)
      ⟨by linarith [hδ.2], by linarith [hδ.1, hδ.2]⟩)).2
    have hmul_neg : ε * logDiff (y_c - δ) < 0 := by
      linarith [min_le_left (-Δ₀ (y_c - δ)) (Δ₀ (y_c + δ))]
    nlinarith [hε.1]
  have hlogDiff_right : 0 < logDiff (y_c + δ) := by
    have h1 := (abs_lt.mp (h_logDiff_bound (y_c + δ)
      ⟨by linarith [hδ.1, hδ.2], by linarith [hδ.2]⟩)).1
    have hmul_pos : 0 < ε * logDiff (y_c + δ) := by
      linarith [min_le_right (-Δ₀ (y_c - δ)) (Δ₀ (y_c + δ))]
    nlinarith [hε.1]
  have hsub_δ_δ₀ : Icc (y_c - δ) (y_c + δ) ⊆ Icc (y_c - δ₀) (y_c + δ₀) :=
    Icc_subset_Icc (by linarith [hδ.2]) (by linarith [hδ.2])
  obtain ⟨y_sw, ⟨hy_Ioo, hy_zero⟩, _⟩ :=
    existsUnique_zero_Ioo_of_continuousOn_strictMonoOn (by linarith [hδ.1])
      (fun y hy ↦ (hlogDiff_deriv y (hsub_δ_δ₀ hy)).continuousWithinAt.mono hsub_δ_δ₀)
      (hlogDiff_mono.mono hsub_δ_δ₀) hlogDiff_left hlogDiff_right
  have hy_Icc₀ : y_sw ∈ Icc (y_c - δ₀) (y_c + δ₀) := hsub_δ_δ₀ (Ioo_subset_Icc_self hy_Ioo)
  have heq_iff : ∀ y : ℝ, logDiff y = 0 ↔
      ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ =
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ := fun y ↦ by
    have hpi := norm_pos_iff.mpr (nilpotentFastProfile_ne_zero (sys.lam i) sys.g (sys.N i)
      sys.y₀ y ε hi_ne)
    have hpj := norm_pos_iff.mpr (nilpotentFastProfile_ne_zero (sys.lam j) sys.g (sys.N j)
      sys.y₀ y ε hj_ne)
    rw [hlogDiff_eq, Real.log_eq_zero]
    constructor
    · rintro (h | h | h)
      · exact absurd h (div_pos hpi hpj).ne'
      · exact (div_eq_one_iff_eq hpj.ne').mp h
      · exact absurd h (by linarith [div_pos hpi hpj])
    · intro heq; right; left; exact (div_eq_one_iff_eq hpj.ne').mpr heq
  have hlt_iff : ∀ y : ℝ, logDiff y < 0 ↔
      ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ <
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ := fun y ↦ by
    have hpi := norm_pos_iff.mpr (nilpotentFastProfile_ne_zero (sys.lam i) sys.g (sys.N i)
      sys.y₀ y ε hi_ne)
    have hpj := norm_pos_iff.mpr (nilpotentFastProfile_ne_zero (sys.lam j) sys.g (sys.N j)
      sys.y₀ y ε hj_ne)
    rw [hlogDiff_eq, Real.log_neg_iff (div_pos hpi hpj), div_lt_one hpj]
  have hgt_iff : ∀ y : ℝ, 0 < logDiff y ↔
      ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ <
        ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ := fun y ↦ by
    have hpi := norm_pos_iff.mpr (nilpotentFastProfile_ne_zero (sys.lam i) sys.g (sys.N i)
      sys.y₀ y ε hi_ne)
    have hpj := norm_pos_iff.mpr (nilpotentFastProfile_ne_zero (sys.lam j) sys.g (sys.N j)
      sys.y₀ y ε hj_ne)
    rw [hlogDiff_eq, Real.log_pos_iff (div_pos hpi hpj).le, one_lt_div hpj]
  have huniq₀ : ∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀),
      ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ =
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ →
      y = y_sw := fun y hy hzeq ↦ by
    have hz := (heq_iff y).mpr hzeq
    rcases lt_trichotomy y y_sw with h1 | rfl | h2
    · linarith [hlogDiff_mono hy hy_Icc₀ h1]
    · rfl
    · linarith [hlogDiff_mono hy_Icc₀ hy h2]
  refine ⟨⟨y_sw, ⟨hy_Icc₀, (heq_iff y_sw).mp hy_zero⟩, fun y ⟨hy_Icc, hzeq⟩ ↦ huniq₀ y hy_Icc hzeq⟩,
    fun y hy_Icc hzeq ↦ (huniq₀ y hy_Icc hzeq).symm ▸ hy_Ioo, fun y hy y_s hy_s hzeq ↦ ?_⟩
  have hzs : logDiff y_s = 0 := (heq_iff y_s).mpr hzeq
  exact ⟨fun h1 ↦ (hlt_iff y).mp (hzs ▸ hlogDiff_mono hy hy_s h1),
    fun h2 ↦ (hgt_iff y).mp (hzs ▸ hlogDiff_mono hy_s hy h2)⟩

/-- Unique local existence and sharp dominance reversal of the switching point `y_{sw}^ε`
solving `‖x_i(y_{sw}^ε)‖ = ‖x_j(y_{sw}^ε)‖` near any transverse spectral crossing `y_c ∈ (y₀, Y)`
with `λ_i(y_c, 0) ≠ λ_j(y_c, 0)`. -/
theorem existsUnique_switchingPoint_near {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks) {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0) :
    ∃ δ₀ > 0, Icc (y_c - δ₀) (y_c + δ₀) ⊆ Ioo sys.y₀ sys.Y ∧
      ∀ δ ∈ Ioc 0 δ₀, ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
        (∃! y_sw ∈ Icc (y_c - δ₀) (y_c + δ₀),
          ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y_sw ε (sys.x₀ i)‖ =
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y_sw ε (sys.x₀ j)‖) ∧
        (∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀),
          ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ =
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ →
          y ∈ Ioo (y_c - δ) (y_c + δ)) ∧
        (∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀), ∀ y_sw ∈ Icc (y_c - δ₀) (y_c + δ₀),
          ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y_sw ε (sys.x₀ i)‖ =
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y_sw ε (sys.x₀ j)‖ →
          (sys.lam j y_c 0 < sys.lam i y_c 0 →
            (y < y_sw →
              ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ <
                ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖) ∧
            (y_sw < y →
              ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ <
                ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖)) ∧
          (sys.lam i y_c 0 < sys.lam j y_c 0 →
            (y < y_sw →
              ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ <
                ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖) ∧
            (y_sw < y →
              ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ <
                ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖))) := by
  rcases lt_or_gt_of_ne htrans with hlt | hgt
  · obtain ⟨δ₀, hδ₀, hsub, h⟩ :=
      sys.existsUnique_switchingPoint_near_of_lt hj hi hy_c hcross.symm hlt
    refine ⟨δ₀, hδ₀, hsub, fun δ hδ ↦ ?_⟩
    obtain ⟨ε₁, hε₁, hε⟩ := h δ hδ
    refine ⟨ε₁, hε₁, fun ε hε' ↦ ?_⟩
    obtain ⟨⟨y_sw, ⟨hy1, hy2⟩, hy3⟩, hy4, hy5⟩ := hε ε hε'
    exact ⟨⟨y_sw, ⟨hy1, hy2.symm⟩, fun y ⟨hy_Icc, hzeq⟩ ↦ hy3 y ⟨hy_Icc, hzeq.symm⟩⟩,
      fun y hy_Icc hzeq ↦ hy4 y hy_Icc hzeq.symm, fun y hy y_s hy_s hzeq ↦
      ⟨fun hgt' ↦ absurd hlt hgt'.not_gt, fun _ ↦ hy5 y hy y_s hy_s hzeq.symm⟩⟩
  · obtain ⟨δ₀, hδ₀, hsub, h⟩ := sys.existsUnique_switchingPoint_near_of_lt hi hj hy_c hcross hgt
    refine ⟨δ₀, hδ₀, hsub, fun δ hδ ↦ ?_⟩
    obtain ⟨ε₁, hε₁, hε⟩ := h δ hδ
    refine ⟨ε₁, hε₁, fun ε hε' ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hε ε hε'
    exact ⟨h1, h2, fun y hy y_s hy_s hzeq ↦
      ⟨fun _ ↦ h3 y hy y_s hy_s hzeq, fun hlt' ↦ absurd hgt hlt'.not_gt⟩⟩

/-- Canonical radius of the local switching uniqueness window around `(i, j, y_c)`. -/
noncomputable def switchingRadius {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) (i j : Fin r) (y_c : ℝ) : ℝ :=
  Classical.epsilon fun δ₀ ↦ 0 < δ₀ ∧ Icc (y_c - δ₀) (y_c + δ₀) ⊆ Ioo sys.y₀ sys.Y ∧
    ∀ δ ∈ Ioc 0 δ₀, ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
      (∃! y_sw ∈ Icc (y_c - δ₀) (y_c + δ₀),
        ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y_sw ε (sys.x₀ i)‖ =
          ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y_sw ε (sys.x₀ j)‖) ∧
      (∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀),
        ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ =
          ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ →
        y ∈ Ioo (y_c - δ) (y_c + δ)) ∧
      (∀ y ∈ Icc (y_c - δ₀) (y_c + δ₀), ∀ y_sw ∈ Icc (y_c - δ₀) (y_c + δ₀),
        ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y_sw ε (sys.x₀ i)‖ =
          ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y_sw ε (sys.x₀ j)‖ →
        (sys.lam j y_c 0 < sys.lam i y_c 0 →
          (y < y_sw →
            ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ <
              ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖) ∧
          (y_sw < y →
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ <
              ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖)) ∧
        (sys.lam i y_c 0 < sys.lam j y_c 0 →
          (y < y_sw →
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ <
              ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖) ∧
          (y_sw < y →
            ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ <
              ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖)))

/-- Specification of `switchingRadius`. -/
theorem switchingRadius_spec {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks) {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0) :
    0 < sys.switchingRadius i j y_c ∧
      Icc (y_c - sys.switchingRadius i j y_c) (y_c + sys.switchingRadius i j y_c) ⊆
        Ioo sys.y₀ sys.Y ∧
      ∀ δ ∈ Ioc 0 (sys.switchingRadius i j y_c), ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁,
        (∃! y_sw ∈ Icc (y_c - sys.switchingRadius i j y_c) (y_c + sys.switchingRadius i j y_c),
          ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y_sw ε (sys.x₀ i)‖ =
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y_sw ε (sys.x₀ j)‖) ∧
        (∀ y ∈ Icc (y_c - sys.switchingRadius i j y_c) (y_c + sys.switchingRadius i j y_c),
          ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ =
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ →
          y ∈ Ioo (y_c - δ) (y_c + δ)) ∧
        (∀ y ∈ Icc (y_c - sys.switchingRadius i j y_c) (y_c + sys.switchingRadius i j y_c),
          ∀ y_sw ∈ Icc (y_c - sys.switchingRadius i j y_c) (y_c + sys.switchingRadius i j y_c),
          ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y_sw ε (sys.x₀ i)‖ =
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y_sw ε (sys.x₀ j)‖ →
          (sys.lam j y_c 0 < sys.lam i y_c 0 →
            (y < y_sw →
              ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ <
                ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖) ∧
            (y_sw < y →
              ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ <
                ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖)) ∧
          (sys.lam i y_c 0 < sys.lam j y_c 0 →
            (y < y_sw →
              ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ <
                ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖) ∧
            (y_sw < y →
              ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ <
                ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖))) :=
  Classical.epsilon_spec (sys.existsUnique_switchingPoint_near hi hj hy_c hcross htrans)

/-- Canonical finite-`ε` switching point `y_{sw}^ε` solving `‖x_i(y_{sw}^ε)‖ = ‖x_j(y_{sw}^ε)‖`
near `y_c`. -/
noncomputable def switchingPoint {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) (i j : Fin r) (y_c ε : ℝ) : ℝ :=
  Classical.epsilon fun y ↦
    y ∈ Ioo (y_c - sys.switchingRadius i j y_c) (y_c + sys.switchingRadius i j y_c) ∧
    ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ =
      ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖

/-- Definitional unfolding of `switchingPoint`. -/
theorem switchingPoint_def {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) (i j : Fin r) (y_c ε : ℝ) :
    sys.switchingPoint i j y_c ε = Classical.epsilon fun y ↦
      y ∈ Ioo (y_c - sys.switchingRadius i j y_c) (y_c + sys.switchingRadius i j y_c) ∧
      ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ =
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ := by rfl

/-- Eventually as `ε → 0⁺`, `sys.switchingPoint i j y_c ε` lies in
`(y_c - switchingRadius, y_c + switchingRadius)` and solves
`‖x_i(y_{sw}^ε)‖ = ‖x_j(y_{sw}^ε)‖`. -/
theorem eventually_switchingPoint_spec {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks) {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0) :
    ∀ᶠ ε in 𝓝[>] 0,
      sys.switchingPoint i j y_c ε ∈
        Ioo (y_c - sys.switchingRadius i j y_c) (y_c + sys.switchingRadius i j y_c) ∧
      ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀
          (sys.switchingPoint i j y_c ε) ε (sys.x₀ i)‖ =
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀
          (sys.switchingPoint i j y_c ε) ε (sys.x₀ j)‖ := by
  obtain ⟨hδ₀, _, hnear⟩ := sys.switchingRadius_spec hi hj hy_c hcross htrans
  obtain ⟨ε₁, hε₁, hex⟩ := hnear (sys.switchingRadius i j y_c) ⟨hδ₀, le_rfl⟩
  filter_upwards [Ioc_mem_nhdsGT hε₁] with ε hε
  obtain ⟨⟨y, ⟨hy_Icc, hy_eq⟩, _⟩, hIoo, _⟩ := hex ε hε
  exact Classical.epsilon_spec
    (p := fun y ↦ y ∈ Ioo (y_c - sys.switchingRadius i j y_c)
        (y_c + sys.switchingRadius i j y_c) ∧
      ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ =
        ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖)
    ⟨y, hIoo y hy_Icc hy_eq, hy_eq⟩

/-- Convergence `sys.switchingPoint i j y_c ε → y_c` as `ε → 0⁺`. -/
theorem tendsto_switchingPoint {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks) {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0) :
    Tendsto (sys.switchingPoint i j y_c) (𝓝[>] 0) (𝓝 y_c) := by
  rw [Metric.tendsto_nhds]; intro r_b hr_b
  obtain ⟨hδ₀, _, hnear⟩ := sys.switchingRadius_spec hi hj hy_c hcross htrans
  let δ := min (sys.switchingRadius i j y_c) (r_b / 2)
  obtain ⟨ε₁, hε₁, hex⟩ := hnear δ ⟨lt_min hδ₀ (half_pos hr_b), min_le_left _ _⟩
  filter_upwards [Ioc_mem_nhdsGT hε₁,
    sys.eventually_switchingPoint_spec hi hj hy_c hcross htrans] with ε hε hspec
  have hmem := (hex ε hε).2.1 (sys.switchingPoint i j y_c ε)
    (Ioo_subset_Icc_self hspec.1) hspec.2
  rw [Real.dist_eq, abs_lt]
  have h1 : δ ≤ r_b / 2 := min_le_right _ _
  constructor <;> linarith [hmem.1, hmem.2]

/-- Sharp dominance reversal across `y_{sw}^ε` in `[y_c - r, y_c + r]` when
`λ_j(y_c, 0) < λ_i(y_c, 0)`: `‖x_i(y)‖ < ‖x_j(y)‖` for `y < y_{sw}^ε` and `‖x_j(y)‖ < ‖x_i(y)‖`
for `y_{sw}^ε < y`. -/
theorem norm_lt_norm_across_switchingPoint_of_lt {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks) {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (hlt : sys.lam j y_c 0 < sys.lam i y_c 0) :
    ∀ᶠ ε in 𝓝[>] 0,
      ∀ y ∈ Icc (y_c - sys.switchingRadius i j y_c) (y_c + sys.switchingRadius i j y_c),
        (y < sys.switchingPoint i j y_c ε →
          ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ <
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖) ∧
        (sys.switchingPoint i j y_c ε < y →
          ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ <
            ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖) := by
  obtain ⟨hδ₀, _, hnear⟩ := sys.switchingRadius_spec hi hj hy_c hcross hlt.ne'
  obtain ⟨ε₁, hε₁, hex⟩ := hnear (sys.switchingRadius i j y_c) ⟨hδ₀, le_rfl⟩
  filter_upwards [Ioc_mem_nhdsGT hε₁,
    sys.eventually_switchingPoint_spec hi hj hy_c hcross hlt.ne'] with ε hε hspec y hy
  exact ((hex ε hε).2.2 y hy (sys.switchingPoint i j y_c ε)
    (Ioo_subset_Icc_self hspec.1) hspec.2).1 hlt

/-- Sharp dominance reversal across `y_{sw}^ε` in `[y_c - r, y_c + r]` when
`λ_i(y_c, 0) < λ_j(y_c, 0)`: `‖x_j(y)‖ < ‖x_i(y)‖` for `y < y_{sw}^ε` and `‖x_i(y)‖ < ‖x_j(y)‖`
for `y_{sw}^ε < y`. -/
theorem norm_lt_norm_across_switchingPoint_of_gt {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks) {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (hlt : sys.lam i y_c 0 < sys.lam j y_c 0) :
    ∀ᶠ ε in 𝓝[>] 0,
      ∀ y ∈ Icc (y_c - sys.switchingRadius i j y_c) (y_c + sys.switchingRadius i j y_c),
        (y < sys.switchingPoint i j y_c ε →
          ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖ <
            ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖) ∧
        (sys.switchingPoint i j y_c ε < y →
          ‖nilpotentFastProfile (sys.lam i) sys.g (sys.N i) sys.y₀ y ε (sys.x₀ i)‖ <
            ‖nilpotentFastProfile (sys.lam j) sys.g (sys.N j) sys.y₀ y ε (sys.x₀ j)‖) := by
  obtain ⟨hδ₀, _, hnear⟩ := sys.switchingRadius_spec hi hj hy_c hcross hlt.ne
  obtain ⟨ε₁, hε₁, hex⟩ := hnear (sys.switchingRadius i j y_c) ⟨hδ₀, le_rfl⟩
  filter_upwards [Ioc_mem_nhdsGT hε₁,
    sys.eventually_switchingPoint_spec hi hj hy_c hcross hlt.ne] with ε hε hspec y hy
  exact ((hex ε hε).2.2 y hy (sys.switchingPoint i j y_c ε)
    (Ioo_subset_Icc_self hspec.1) hspec.2).2 hlt

/-- Leading switching-point asymptotic expansion (`\eqref{eq:sw_domination}`, second line):
`y_{sw}^ε = y_c - (d_i - d_j) * g(y_c, 0) / (λ_i(y_c, 0) - λ_j(y_c, 0)) * ε * log (1 / ε)`
`+ O(ε)` as `ε → 0⁺`. -/
theorem switchingPoint_asymptotic {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks) {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0) :
    (fun ε ↦ sys.switchingPoint i j y_c ε - (y_c -
      ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) - (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) *
        sys.g y_c 0 / (sys.lam i y_c 0 - sys.lam j y_c 0) *
          ε * Real.log (1 / ε))) =O[𝓝[>] 0] id := by
  have hi_ne := (sys.mem_activeBlocks i).mp hi
  have hj_ne := (sys.mem_activeBlocks j).mp hj
  have hxi_pos : 0 < ‖sys.x₀ i‖ := norm_pos_iff.mpr hi_ne
  have hxj_pos : 0 < ‖sys.x₀ j‖ := norm_pos_iff.mpr hj_ne
  have hy_ref : (sys.y₀ + y_c) / 2 ∈ Ioc sys.y₀ sys.Y :=
    ⟨by linarith [hy_c.1], by linarith [hy_c.1, hy_c.2]⟩
  obtain ⟨ε_u, hε_u, m_g, hm_g, _, _, C_u, _, hrect, hg_bounds, _, _, _, hrem_der⟩ :=
    sys.exists_unif_competing_bounds_on_Icc hy_ref
  have hy_c_mem : y_c ∈ Icc sys.y₀ sys.Y := Ioo_subset_Icc_self hy_c
  obtain ⟨L_i, hL_i, htay_i⟩ := sys.exists_phiInt_taylor_at hε_u hm_g hrect hg_bounds i hy_c_mem
  obtain ⟨L_j, hL_j, htay_j⟩ := sys.exists_phiInt_taylor_at hε_u hm_g hrect hg_bounds j hy_c_mem
  let a_diff := (sys.lam i y_c 0 - sys.lam j y_c 0) / sys.g y_c 0
  have ha_ne : a_diff ≠ 0 := div_ne_zero (sub_ne_zero.mpr htrans) (sys.g_pos y_c hy_c_mem).ne'
  have ha_pos : 0 < |a_diff| := abs_pos.mpr ha_ne
  let K_0 := 2 * C_u + |Real.log (‖sys.x₀ j‖ / ‖sys.x₀ i‖)|
  let K₁ := K_0 / |a_diff|
  let K₂ := ((L_i + L_j) / 2) / |a_diff|
  have hK₂ : 0 ≤ K₂ := by positivity
  have hineq : ∀ᶠ ε in 𝓝[>] 0,
      |sys.switchingPoint i j y_c ε - (y_c - ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * sys.g y_c 0 /
            (sys.lam i y_c 0 - sys.lam j y_c 0) * ε * Real.log (1 / ε))| ≤
        K₁ * ε + K₂ * (sys.switchingPoint i j y_c ε - y_c) ^ 2 := by
    filter_upwards [Ioc_mem_nhdsGT hε_u,
      sys.eventually_switchingPoint_spec hi hj hy_c hcross htrans,
      sys.tendsto_switchingPoint hi hj hy_c hcross htrans (Icc_mem_nhds hy_c.1 hy_c.2),
      sys.tendsto_switchingPoint hi hj hy_c hcross htrans
        (Icc_mem_nhds (by linarith [hy_c.1] : (sys.y₀ + y_c) / 2 < y_c) hy_c.2)] with
      ε hε hspec hy_y0Y hy_refY
    set y_sw := sys.switchingPoint i j y_c ε
    have hlog_eq : logNormRatio (sys.lam i) sys.g (sys.N i) sys.y₀ y_sw ε (sys.x₀ i) -
        logNormRatio (sys.lam j) sys.g (sys.N j) sys.y₀ y_sw ε (sys.x₀ j) =
        Real.log (‖sys.x₀ j‖ / ‖sys.x₀ i‖) := by
      rw [logNormRatio_def, logNormRatio_def, hspec.2]
      have hpos_j := norm_pos_iff.mpr (nilpotentFastProfile_ne_zero (sys.lam j) sys.g (sys.N j)
        sys.y₀ y_sw ε hj_ne)
      rw [Real.log_div hpos_j.ne' hxi_pos.ne', Real.log_div hpos_j.ne' hxj_pos.ne',
        Real.log_div hxj_pos.ne' hxi_pos.ne']; ring
    have hri := (hrem_der i hi y_sw hy_refY ε hε).1
    have hrj := (hrem_der j hj y_sw hy_refY ε hε).1
    have hphi_bd : |(phiInt (sys.lam i) sys.g sys.y₀ y_sw 0 -
        phiInt (sys.lam j) sys.g sys.y₀ y_sw 0) / ε +
        ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * Real.log (1 / ε)| ≤ K_0 := by
      have hid : (phiInt (sys.lam i) sys.g sys.y₀ y_sw 0 -
          phiInt (sys.lam j) sys.g sys.y₀ y_sw 0) / ε +
          ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
            (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * Real.log (1 / ε) =
          -((logNormRatio (sys.lam i) sys.g (sys.N i) sys.y₀ y_sw ε (sys.x₀ i) -
              (phiInt (sys.lam i) sys.g sys.y₀ y_sw 0 / ε +
                (nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) * Real.log (1 / ε))) -
            (logNormRatio (sys.lam j) sys.g (sys.N j) sys.y₀ y_sw ε (sys.x₀ j) -
              (phiInt (sys.lam j) sys.g sys.y₀ y_sw 0 / ε +
                (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) * Real.log (1 / ε)))) +
          Real.log (‖sys.x₀ j‖ / ‖sys.x₀ i‖) := by
        rw [← hlog_eq]; ring
      rw [hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_neg]; exact ((abs_sub _ _).trans (add_le_add hri hrj)).trans_eq (two_mul C_u).symm
    have hmul_eps : |(phiInt (sys.lam i) sys.g sys.y₀ y_sw 0 -
        phiInt (sys.lam j) sys.g sys.y₀ y_sw 0) +
        ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * ε * Real.log (1 / ε)| ≤ K_0 * ε := by
      calc |(phiInt (sys.lam i) sys.g sys.y₀ y_sw 0 - phiInt (sys.lam j) sys.g sys.y₀ y_sw 0) +
              ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
                (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * ε * Real.log (1 / ε)|
          = |ε * ((phiInt (sys.lam i) sys.g sys.y₀ y_sw 0 -
                phiInt (sys.lam j) sys.g sys.y₀ y_sw 0) / ε +
              ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
                (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * Real.log (1 / ε))| := by
            congr 1; field_simp [hε.1.ne']
        _ = ε * |(phiInt (sys.lam i) sys.g sys.y₀ y_sw 0 -
                phiInt (sys.lam j) sys.g sys.y₀ y_sw 0) / ε +
              ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
                (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * Real.log (1 / ε)| := by
            rw [abs_mul, abs_of_pos hε.1]
        _ ≤ ε * K_0 := mul_le_mul_of_nonneg_left hphi_bd hε.1.le
        _ = K_0 * ε := mul_comm _ _
    have htay_diff : |(phiInt (sys.lam i) sys.g sys.y₀ y_sw 0 -
        phiInt (sys.lam j) sys.g sys.y₀ y_sw 0) - a_diff * (y_sw - y_c)| ≤
        ((L_i + L_j) / 2) * (y_sw - y_c) ^ 2 := by
      have hti := htay_i y_sw hy_y0Y; have htj := htay_j y_sw hy_y0Y
      have hid : (phiInt (sys.lam i) sys.g sys.y₀ y_sw 0 -
          phiInt (sys.lam j) sys.g sys.y₀ y_sw 0) - a_diff * (y_sw - y_c) =
          (phiInt (sys.lam i) sys.g sys.y₀ y_sw 0 - phiInt (sys.lam i) sys.g sys.y₀ y_c 0 -
            (sys.lam i y_c 0 / sys.g y_c 0) * (y_sw - y_c)) -
          (phiInt (sys.lam j) sys.g sys.y₀ y_sw 0 - phiInt (sys.lam j) sys.g sys.y₀ y_c 0 -
            (sys.lam j y_c 0 / sys.g y_c 0) * (y_sw - y_c)) := by
        dsimp only [a_diff]; rw [hcross, sub_div]; ring
      rw [hid]
      exact ((abs_sub _ _).trans (add_le_add hti htj)).trans_eq (by ring)
    have hcomb : |a_diff * (y_sw - y_c) + ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
        (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * ε * Real.log (1 / ε)| ≤
        K_0 * ε + ((L_i + L_j) / 2) * (y_sw - y_c) ^ 2 := by
      rw [show a_diff * (y_sw - y_c) + ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * ε * Real.log (1 / ε) =
          ((phiInt (sys.lam i) sys.g sys.y₀ y_sw 0 - phiInt (sys.lam j) sys.g sys.y₀ y_sw 0) +
            ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
              (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * ε * Real.log (1 / ε)) -
          ((phiInt (sys.lam i) sys.g sys.y₀ y_sw 0 - phiInt (sys.lam j) sys.g sys.y₀ y_sw 0) -
            a_diff * (y_sw - y_c)) by ring]
      exact (abs_sub _ _).trans (add_le_add hmul_eps htay_diff)
    have hshift_eq : (((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
        (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) / a_diff) =
        ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
          (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * sys.g y_c 0 /
          (sys.lam i y_c 0 - sys.lam j y_c 0) := by
      dsimp only [a_diff]; rw [div_div_eq_mul_div]
    calc |y_sw - (y_c - ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
            (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * sys.g y_c 0 /
              (sys.lam i y_c 0 - sys.lam j y_c 0) * ε * Real.log (1 / ε))|
        = |(a_diff * (y_sw - y_c) + ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
            (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * ε * Real.log (1 / ε)) / a_diff| := by
          rw [← hshift_eq]
          congr 1; field_simp [ha_ne]; ring
      _ ≤ (K_0 * ε + ((L_i + L_j) / 2) * (y_sw - y_c) ^ 2) / |a_diff| := by
          rw [abs_div]; exact div_le_div_of_nonneg_right hcomb ha_pos.le
      _ = K₁ * ε + K₂ * (y_sw - y_c) ^ 2 := by dsimp only [K₁, K₂]; ring
  exact isBigO_sub_shift_of_ineq hK₂ (sys.tendsto_switchingPoint hi hj hy_c hcross htrans) hineq

/-- Leading switching-point asymptotic expansion relative to the finite-`ε` spectral crossing
point `y_c^ε` (`\eqref{eq:sw_domination}`, first line):
`y_{sw}^ε = y_c^ε - (d_i - d_j) * g(y_c^ε, ε) / (λ_i(y_c^ε, ε) - λ_j(y_c^ε, ε)) *`
`ε * log (1 / ε) + O(ε)` as `ε → 0⁺`. -/
theorem switchingPoint_asymptotic_realCrossingPoint {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks) {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0) :
    let y_c_eps := sys.realCrossingPoint i j y_c
    (fun ε ↦ sys.switchingPoint i j y_c ε - (y_c_eps ε -
      ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) - (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) *
        sys.g (y_c_eps ε) ε / (sys.lam i (y_c_eps ε) ε - sys.lam j (y_c_eps ε) ε) *
          ε * Real.log (1 / ε))) =O[𝓝[>] 0] id := by
  intro y_c_eps
  have hy_c_mem : y_c ∈ Icc sys.y₀ sys.Y := Ioo_subset_Icc_self hy_c
  let lam_diff : ℝ → ℝ → ℝ := fun y ε ↦ sys.lam i y ε - sys.lam j y ε
  have hlam_diff_c1 : ContDiffOn ℝ 1 (Function.uncurry lam_diff) sys.U :=
    (sys.contDiffOn_lam i).sub (sys.contDiffOn_lam j)
  have hsq_cont : ContinuousOn (Function.uncurry fun y ε ↦ (lam_diff y ε) ^ 2) sys.U :=
    (hlam_diff_c1.continuousOn).pow 2
  have hsq_pos : ∀ y ∈ Icc y_c y_c, 0 < (lam_diff y 0) ^ 2 := by
    intro y hy; rw [le_antisymm hy.2 hy.1]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr htrans)
  obtain ⟨δ_v, hδ_v, ε_v, hε_v, m_v, hm_v, hrect_v, hsq_lb⟩ :=
    exists_pos_lower_bound_on_Icc_prod le_rfl sys.isOpen_U
      (fun p hp ↦ sys.Icc_prod_zero_subset_U ⟨by
        rcases hp with ⟨⟨h1, h2⟩, h3⟩; rw [le_antisymm h2 h1]; exact hy_c_mem, hp.2⟩)
      hsq_cont hsq_pos
  let f_quo : ℝ → ℝ → ℝ := fun y ε ↦ sys.g y ε / lam_diff y ε
  have hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f_quo)
      (Icc (y_c - δ_v) (y_c + δ_v) ×ˢ Icc (-ε_v) ε_v) := by
    have hV := contDiffOn_uncurry_div sys.contDiffOn_g hlam_diff_c1 hrect_v fun p hp ↦ by
      have hsq := hm_v.trans_le (hsq_lb p.1 hp.1 p.2 hp.2)
      intro h0; rw [h0] at hsq; norm_num at hsq
    exact hV
  obtain ⟨_, _, L_y, _, L_ε, _, _, hLip_y, hLip_ε⟩ :=
    exists_lipschitz_uncurry_on_Icc_prod (by linarith : y_c - δ_v ≤ y_c + δ_v) hε_v Subset.rfl hf_c1
  have hf_lip : (fun ε ↦ f_quo (y_c_eps ε) ε - f_quo y_c 0) =O[𝓝[>] 0] id := by
    obtain ⟨C_yc, hC_yc_ev⟩ := (Asymptotics.isBigO_iff.mp
      (sys.realCrossingPoint_sub_isBigO_id hy_c hcross htrans))
    rw [Asymptotics.isBigO_iff]; refine ⟨L_y * C_yc + L_ε, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hε_v, hC_yc_ev,
      sys.tendsto_realCrossingPoint hy_c hcross htrans
        (Icc_mem_nhds (sub_lt_self y_c hδ_v) (lt_add_of_pos_right y_c hδ_v))] with
      ε hε hyc_bd hyc_Icc
    have hε_icc : ε ∈ Icc (-ε_v) ε_v := ⟨by linarith [hε.1, hε_v], hε.2⟩
    have hyc_0 : y_c ∈ Icc (y_c - δ_v) (y_c + δ_v) := ⟨by linarith, by linarith⟩
    have h1 := hLip_y (y_c_eps ε) hyc_Icc y_c hyc_0 ε hε_icc
    have h2 := hLip_ε y_c hyc_0 ε hε_icc 0 ⟨by linarith, hε_v.le⟩
    rw [sub_zero] at h2
    dsimp only [id] at hyc_bd ⊢
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hyc_bd ⊢
    calc |f_quo (y_c_eps ε) ε - f_quo y_c 0|
        ≤ |f_quo (y_c_eps ε) ε - f_quo y_c ε| + |f_quo y_c ε - f_quo y_c 0| :=
          abs_sub_le _ _ _
      _ ≤ L_y * |y_c_eps ε - y_c| + L_ε * |ε| := add_le_add h1 h2
      _ ≤ L_y * (C_yc * |ε|) + L_ε * |ε| := by gcongr
      _ = (L_y * C_yc + L_ε) * |ε| := by ring
  let d_diff : ℝ := (nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
    (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)
  have hprod_o : (fun ε ↦ d_diff * (f_quo (y_c_eps ε) ε - f_quo y_c 0) * (ε * Real.log (1 / ε)))
      =O[𝓝[>] 0] id := by
    have hlog_bd : (fun ε : ℝ ↦ ε * Real.log (1 / ε)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
      tendsto_eps_mul_log_inv_nhdsGT_zero.isBigO_one ℝ
    simpa only [mul_one] using ((hf_lip.const_mul_left d_diff).mul hlog_bd).congr_left
      fun ε ↦ by ring
  have hmain := ((sys.switchingPoint_asymptotic hi hj hy_c hcross htrans).sub
    (sys.realCrossingPoint_sub_isBigO_id hy_c hcross htrans)).add hprod_o
  refine hmain.congr_left fun ε ↦ ?_
  dsimp only [f_quo, lam_diff, d_diff]; ring

/-- When `d_i = d_j`, the switching point satisfies `y_{sw}^ε = y_c + O(ε)` (and hence
`y_{sw}^ε = y_c^ε + O(ε)`). -/
theorem switchingPoint_isBigO_id_of_orders_eq {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks) {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0)
    (hord : nilpotentOrder (sys.N i) (sys.x₀ i) = nilpotentOrder (sys.N j) (sys.x₀ j)) :
    (fun ε ↦ sys.switchingPoint i j y_c ε - y_c) =O[𝓝[>] 0] id := by
  simpa only [hord, sub_self, zero_mul, zero_div, sub_zero] using
    sys.switchingPoint_asymptotic hi hj hy_c hcross htrans

/-- When `d_i ≠ d_j`, the switching point exhibits a genuine `ε log (1 / ε)` shift strictly
exceeding `O(ε)`. -/
theorem switchingPoint_not_isBigO_id_of_orders_ne {r : ℕ} {n : Fin r → ℕ}
    (sys : CompetingNilpotentSystem r n) {i j : Fin r}
    (hi : i ∈ sys.activeBlocks) (hj : j ∈ sys.activeBlocks) {y_c : ℝ}
    (hy_c : y_c ∈ Ioo sys.y₀ sys.Y)
    (hcross : phiInt (sys.lam i) sys.g sys.y₀ y_c 0 = phiInt (sys.lam j) sys.g sys.y₀ y_c 0)
    (htrans : sys.lam i y_c 0 ≠ sys.lam j y_c 0)
    (hord : nilpotentOrder (sys.N i) (sys.x₀ i) ≠ nilpotentOrder (sys.N j) (sys.x₀ j)) :
    ¬ ((fun ε ↦ sys.switchingPoint i j y_c ε - y_c) =O[𝓝[>] 0] id) := by
  intro hO
  let c : ℝ := ((nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
    (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ)) * sys.g y_c 0 /
    (sys.lam i y_c 0 - sys.lam j y_c 0)
  have hc_ne : c ≠ 0 := by
    have h1 : (nilpotentOrder (sys.N i) (sys.x₀ i) : ℝ) -
        (nilpotentOrder (sys.N j) (sys.x₀ j) : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne hord)
    exact div_ne_zero (mul_ne_zero h1
      (sys.g_pos y_c (Ioo_subset_Icc_self hy_c)).ne') (sub_ne_zero.mpr htrans)
  have hasymp : (fun ε ↦ (sys.switchingPoint i j y_c ε - y_c) +
      c * (ε * Real.log (1 / ε))) =O[𝓝[>] 0] id :=
    (sys.switchingPoint_asymptotic hi hj hy_c hcross htrans).congr_left fun ε ↦ by
      dsimp only [c]; ring
  have hc_prod : (fun ε ↦ c * (ε * Real.log (1 / ε))) =O[𝓝[>] 0] id := by
    simpa only [add_sub_cancel_left] using hasymp.sub hO
  have hprod : (fun ε ↦ ε * Real.log (1 / ε)) =O[𝓝[>] 0] id :=
    (hc_prod.const_mul_left c⁻¹).congr_left fun ε ↦ by simp [hc_ne]
  have hid_little : id =o[𝓝[>] (0 : ℝ)] id := isLittleO_id_eps_mul_log_inv.trans_isBigO hprod
  obtain ⟨ε, hε_pos, hε_le⟩ := (eventually_mem_nhdsWithin.and
    ((Asymptotics.isLittleO_iff.mp hid_little) (by norm_num : (0 : ℝ) < 1 / 2))).exists
  dsimp only [id] at hε_le; rw [Real.norm_eq_abs, abs_of_pos hε_pos] at hε_le
  linarith [show (0 : ℝ) < ε from hε_pos]

end CompetingNilpotentSystem

end Papers.arxiv_2610_15670
