module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loris Arnold, "Stability of Individually
   Eventually Positive Semigroups on $L^p$-Spaces", arXiv:2608.15038,
   https://arxiv.org/abs/2608.15038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Spectral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Analysis.Semigroups.Resolvent.PowerBounds
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Datko–Pazy Stability Criterion and Improper Laplace–Resolvent Integrals on Cones

This module establishes the two semigroup-analytic pillars used in the stability proof of
arXiv:2608.15038 under standard Lean axioms:

1. **Datko–Pazy theorem**: for any strongly continuous one-parameter semigroup `S` on a real
   Banach space `X` and any exponent `1 ≤ p < ∞`, pointwise `L^p(0, ∞)`-integrability of all
   orbit norms `t ↦ ‖S(t) x‖^p` is equivalent to negative growth bound `S.growthBound < 0`
   (uniform exponential stability).
2. **Improper Laplace–resolvent integral for eventually cone-positive orbits**: for any
   complex-linear strongly continuous semigroup `T` on a complex Banach space `E` with complex
   generator `A`, any closed convex normal cone `K ⊆ E`, any real spectral parameter `lam`
   strictly above `complexSpectralBound A`, and any vector `f ∈ E` whose orbit enters `K`
   eventually (`T(t) f ∈ K` for all `t ≥ t₀`), the improper Laplace integral
   `∫₀^R e^{-lam u} T(u) f du` converges in `E` as `R → ∞` to `R(lam, A) f`, and the tail
   `R(lam, A) f - ∫₀^{t₀} e^{-lam u} T(u) f du` lies in `K`.
3. **Complex `L^p` cone specialization**: under `ComplexOrder`, the nonnegative cone
   `{g : Lp ℂ p μ | 0 ≤ g}` (`1 ≤ p`) is closed, convex, stable under nonnegative real scalar
   multiplication, and normal with constant `κ = 1`, yielding ready-to-apply `L^p` improper
   resolvent and tail-integral corollaries.

## Main declarations

* `Papers.arxiv_2608_15038.datko_growthBound_lt_zero` — Datko–Pazy theorem: if `1 ≤ p` and
  `t ↦ ‖S(t) x‖^p` is integrable on `(0, ∞)` for every `x : X`, then `S.growthBound < 0`.
* `Papers.arxiv_2608_15038.datko_iff_growthBound_lt_zero` — full equivalence between pointwise
  `p`-integrability of orbits on `(0, ∞)` (`1 ≤ p`) and `S.growthBound < 0`.
* `Papers.arxiv_2608_15038.tendsto_improper_laplace_resolvent_of_eventually_mem_cone` — improper
  Laplace–resolvent integral representation for eventually cone-positive orbits whenever
  `complexSpectralBound (T.complexGenerator hT) < lam`.
* `Papers.arxiv_2608_15038.tendsto_tail_integral_of_eventually_mem_cone` — tail integral
  convergence `∫_τ^R T(u) F du → H₀ ∈ K` (`s(A) < 0`, `T(t) F ∈ K` for `t ≥ τ`) with monotone
  cone bounds `(∫_τ^R T(u) F du) ∈ K` and `H₀ - (∫_τ^R T(u) F du) ∈ K`.
* `Papers.arxiv_2608_15038.isClosed_nonneg_Lp_complex`,
  `Papers.arxiv_2608_15038.zero_mem_nonneg_Lp_complex`,
  `Papers.arxiv_2608_15038.add_mem_nonneg_Lp_complex`,
  `Papers.arxiv_2608_15038.smul_mem_nonneg_Lp_complex`,
  `Papers.arxiv_2608_15038.norm_le_of_mem_nonneg_Lp_complex`,
  `Papers.arxiv_2608_15038.tendsto_improper_laplace_resolvent_Lp_of_eventually_nonneg`,
  `Papers.arxiv_2608_15038.tendsto_tail_integral_Lp_of_eventually_nonneg` — complex `L^p`
  cone properties (`κ = 1`) and specialized improper resolvent / tail integral theorems.

## Source correspondence

* `Eventually_individually_positive_semigroups_Lp.tex`:
  - Section 3, line 413 (`\cite[Theorem V.1.8]{EngelNagel}`) — `datko_growthBound_lt_zero`,
    `datko_iff_growthBound_lt_zero`.
  - Section 3, lines 354–369 and line 431 (`\cite[Proposition 7.1]{DanersGlueckKennedy}`) —
    `tendsto_improper_laplace_resolvent_of_eventually_mem_cone`,
    `tendsto_tail_integral_of_eventually_mem_cone`,
    `tendsto_improper_laplace_resolvent_Lp_of_eventually_nonneg`,
    `tendsto_tail_integral_Lp_of_eventually_nonneg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2608_15038

open TauCeti.Semigroups

/-! ### Part 1: Datko–Pazy Theorem -/

section Datko

private lemma datko_memLp_orbit
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {p : ℝ} (hp : 1 ≤ p)
    (hInt : ∀ x : X, IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) (Set.Ioi 0))
    (x : X) :
    MemLp (fun t : ℝ ↦ S.realOperator t x) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  set q : ℝ≥0∞ := ENNReal.ofReal p
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hp_nn : 0 ≤ p := zero_le_one.trans hp
  have hq_one : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp
  have hq_zero : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hq_one)
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ S.realOperator t x) μ :=
    (S.continuous_realOperator_apply x).aestronglyMeasurable
  rw [← memLp_norm_rpow_iff (p := q) hmeas hq_zero hq_top,
    ENNReal.div_self hq_zero hq_top, ENNReal.toReal_ofReal hp_nn, memLp_one_iff_integrable]
  exact (hInt x).integrable

private noncomputable def datkoOrbitLinearMap
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {p : ℝ} (hp : 1 ≤ p)
    (hInt : ∀ x : X, IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) (Set.Ioi 0)) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    X →ₗ[ℝ] Lp X (ENNReal.ofReal p) (volume.restrict (Set.Ioi (0 : ℝ))) :=
  let hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  { toFun := fun x ↦ (datko_memLp_orbit S hp hInt x).toLp (fun t ↦ S.realOperator t x)
    map_add' := fun x y ↦ by
      have hx := datko_memLp_orbit S hp hInt x
      have hy := datko_memLp_orbit S hp hInt y
      have hxy := datko_memLp_orbit S hp hInt (x + y)
      rw [← MemLp.toLp_add hx hy]
      refine MemLp.toLp_congr hxy (hx.add hy) (ae_of_all _ fun t ↦ ?_)
      exact map_add (S.realOperator t) x y
    map_smul' := fun c x ↦ by
      have hx := datko_memLp_orbit S hp hInt x
      have hcx := datko_memLp_orbit S hp hInt (c • x)
      dsimp only [RingHom.id_apply]
      rw [← MemLp.toLp_const_smul c hx]
      refine MemLp.toLp_congr hcx (hx.const_smul c) (ae_of_all _ fun t ↦ ?_)
      exact map_smul (S.realOperator t) c x }

private lemma datko_exists_integral_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {p : ℝ} (hp : 1 ≤ p)
    (hInt : ∀ x : X, IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) (Set.Ioi 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X,
      ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ p ≤ (C * ‖x‖) ^ p := by
  set q : ℝ≥0∞ := ENNReal.ofReal p
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hfact : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hq_zero : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hfact.out)
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  set Ψ := datkoOrbitLinearMap S hp hInt
  have hclosed : ∀ (u : ℕ → X) (x : X) (g : Lp X q μ),
      Tendsto u atTop (𝓝 x) → Tendsto (Ψ ∘ u) atTop (𝓝 g) → g = Ψ x := by
    intro u x g hu hΨu
    obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hΨu).exists_seq_tendsto_ae
    have hcoe_all : ∀ᵐ t ∂μ, ∀ k : ℕ, (Ψ (u (φ k))) t = S.realOperator t (u (φ k)) :=
      ae_all_iff.mpr fun k ↦ (datko_memLp_orbit S hp hInt (u (φ k))).coeFn_toLp
    have hcoe_x : Ψ x =ᵐ[μ] fun t : ℝ ↦ S.realOperator t x :=
      (datko_memLp_orbit S hp hInt x).coeFn_toLp
    have huφ : Tendsto (u ∘ φ) atTop (𝓝 x) := hu.comp hφ_mono.tendsto_atTop
    refine Lp.ext ?_
    filter_upwards [hφ_ae, hcoe_all, hcoe_x] with t ht_lim ht_eq ht_x
    have ht_op : Tendsto (fun k : ℕ ↦ S.realOperator t (u (φ k))) atTop
        (𝓝 (S.realOperator t x)) :=
      ((S.realOperator t).continuous.tendsto x).comp huφ
    have ht_lim' : Tendsto (fun k : ℕ ↦ S.realOperator t (u (φ k))) atTop (𝓝 (g t)) :=
      ht_lim.congr fun k ↦ ht_eq k
    rw [ht_x]
    exact tendsto_nhds_unique ht_lim' ht_op
  set Ψ_CLM : X →L[ℝ] Lp X q μ := ContinuousLinearMap.ofSeqClosedGraph hclosed
  refine ⟨‖Ψ_CLM‖, norm_nonneg Ψ_CLM, fun x ↦ ?_⟩
  have hMem := datko_memLp_orbit S hp hInt x
  have hI_nn : 0 ≤ ∫ t, ‖S.realOperator t x‖ ^ p ∂μ :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hnorm_eq : ‖Ψ_CLM x‖ = (∫ t, ‖S.realOperator t x‖ ^ p ∂μ) ^ p⁻¹ := by
    change ‖hMem.toLp (fun t ↦ S.realOperator t x)‖ = _
    rw [Lp.norm_toLp, hMem.eLpNorm_eq_integral_rpow_norm hq_zero hq_top,
      ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hI_nn p⁻¹)]
  have hI_eq : ∫ t, ‖S.realOperator t x‖ ^ p ∂μ = ‖Ψ_CLM x‖ ^ p := by
    rw [hnorm_eq, ← Real.rpow_mul hI_nn, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  rw [hI_eq]
  exact Real.rpow_le_rpow (norm_nonneg _) (Ψ_CLM.le_opNorm x) hp_pos.le

private lemma datko_uniform_bound_of_integral_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hInt : ∀ x : X, IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) (Set.Ioi 0))
    (hBound : ∀ x : X, ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ p ≤ (C * ‖x‖) ^ p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (t : ℝ), 0 ≤ t → ∀ x : X, ‖S.realOperator t x‖ ≤ K * ‖x‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set K₁ : ℝ := M * Real.exp (max ω 0 * 1)
  have hK₁_one : 1 ≤ K₁ := by
    have hexp : 1 ≤ Real.exp (max ω 0 * 1) :=
      Real.one_le_exp (mul_nonneg (le_max_right ω 0) zero_le_one)
    nlinarith [hb.one_le]
  have hK₁_nn : 0 ≤ K₁ := zero_le_one.trans hK₁_one
  refine ⟨max K₁ (K₁ * C), hK₁_one.trans (le_max_left _ _), fun t ht x ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · calc ‖S.realOperator t x‖
        ≤ ‖S.realOperator t‖ * ‖x‖ := (S.realOperator t).le_opNorm x
      _ ≤ K₁ * ‖x‖ := mul_le_mul_of_nonneg_right
          (hb.norm_le_mul_exp_max_zero_mul_of_le ht ht1) (norm_nonneg x)
      _ ≤ max K₁ (K₁ * C) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
  · have hsub_Ioi : Set.Ioc (t - 1) t ⊆ Set.Ioi (0 : ℝ) := by
      intro u hu
      exact Set.mem_Ioi.mpr (by linarith [hu.1])
    have hint_sub : IntegrableOn (fun u : ℝ ↦ K₁ ^ p * ‖S.realOperator u x‖ ^ p)
        (Set.Ioc (t - 1) t) :=
      ((hInt x).mono_set hsub_Ioi).const_mul (K₁ ^ p)
    have hp_step : ∀ u ∈ Set.Ioc (t - 1) t,
        ‖S.realOperator t x‖ ^ p ≤ K₁ ^ p * ‖S.realOperator u x‖ ^ p := by
      intro u ⟨hu_gt, hu_le⟩
      have hu_nn : 0 ≤ u := by linarith
      have htu_nn : 0 ≤ t - u := sub_nonneg.mpr hu_le
      have htu_le1 : t - u ≤ 1 := by linarith
      have hdecomp : S.realOperator t x = S.realOperator (t - u) (S.realOperator u x) := by
        rw [← S.realOperator_add_apply (t - u) u htu_nn hu_nn x, sub_add_cancel]
      have hstep : ‖S.realOperator t x‖ ≤ K₁ * ‖S.realOperator u x‖ := by
        rw [hdecomp]
        exact ((S.realOperator (t - u)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right
            (hb.norm_le_mul_exp_max_zero_mul_of_le htu_nn htu_le1) (norm_nonneg _))
      rw [← Real.mul_rpow hK₁_nn (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hstep hp_pos.le
    have hconst_int : ∫ _u in Set.Ioc (t - 1) t, ‖S.realOperator t x‖ ^ p =
        ‖S.realOperator t x‖ ^ p := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), sub_sub_cancel, one_smul]
    have hpow_le : ‖S.realOperator t x‖ ^ p ≤ (K₁ * C * ‖x‖) ^ p := by
      calc ‖S.realOperator t x‖ ^ p
          = ∫ _u in Set.Ioc (t - 1) t, ‖S.realOperator t x‖ ^ p := hconst_int.symm
        _ ≤ ∫ u in Set.Ioc (t - 1) t, K₁ ^ p * ‖S.realOperator u x‖ ^ p :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint_sub
              measurableSet_Ioc hp_step
        _ = K₁ ^ p * ∫ u in Set.Ioc (t - 1) t, ‖S.realOperator u x‖ ^ p :=
            integral_const_mul _ _
        _ ≤ K₁ ^ p * ∫ u in Set.Ioi (0 : ℝ), ‖S.realOperator u x‖ ^ p := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK₁_nn p)
            exact setIntegral_mono_set (hInt x)
              (ae_of_all _ fun u ↦ Real.rpow_nonneg (norm_nonneg _) p)
              (Eventually.of_forall hsub_Ioi)
        _ ≤ K₁ ^ p * (C * ‖x‖) ^ p :=
            mul_le_mul_of_nonneg_left (hBound x) (Real.rpow_nonneg hK₁_nn p)
        _ = (K₁ * C * ‖x‖) ^ p := by
            rw [← Real.mul_rpow hK₁_nn (mul_nonneg hC (norm_nonneg x))]
            congr 1
            ring
    have hnorm_le : ‖S.realOperator t x‖ ≤ K₁ * C * ‖x‖ :=
      (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp_pos).mp hpow_le
    exact hnorm_le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))

/-- Datko–Pazy theorem: if `S` is a strongly continuous semigroup on a real Banach space `X`,
`1 ≤ p`, and every orbit norm `t ↦ ‖S.realOperator t x‖ ^ p` is integrable on `(0, ∞)`, then
`S.growthBound < 0`. -/
theorem datko_growthBound_lt_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {p : ℝ} (hp : 1 ≤ p)
    (hInt : ∀ x : X, MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) (Set.Ioi 0)) :
    S.growthBound < 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C, hC_nn, hBound⟩ := datko_exists_integral_bound S hp hInt
  obtain ⟨K, hK_one, hK_bound⟩ := datko_uniform_bound_of_integral_bound S hp hC_nn hInt hBound
  have hK_nn : 0 ≤ K := zero_le_one.trans hK_one
  set B : ℝ := K * C + 1
  have hB_pos : 0 < B := by positivity
  set t_val : ℝ := (2 * B) ^ p
  have ht_pos : 0 < t_val := Real.rpow_pos_of_pos (by positivity) p
  have ht_half : ∀ x : X, ‖S.realOperator t_val x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    intro x
    have hsub : Set.Ioc 0 t_val ⊆ Set.Ioi (0 : ℝ) := fun _ hu ↦ hu.1
    have hint_sub : IntegrableOn (fun u : ℝ ↦ K ^ p * ‖S.realOperator u x‖ ^ p)
        (Set.Ioc 0 t_val) :=
      ((hInt x).mono_set hsub).const_mul (K ^ p)
    have hstep : ∀ u ∈ Set.Ioc 0 t_val,
        ‖S.realOperator t_val x‖ ^ p ≤ K ^ p * ‖S.realOperator u x‖ ^ p := by
      intro u ⟨hu_pos, hu_le⟩
      have hdecomp : S.realOperator t_val x =
          S.realOperator (t_val - u) (S.realOperator u x) := by
        rw [← S.realOperator_add_apply (t_val - u) u (sub_nonneg.mpr hu_le) hu_pos.le x,
          sub_add_cancel]
      have hle : ‖S.realOperator t_val x‖ ≤ K * ‖S.realOperator u x‖ := by
        rw [hdecomp]
        exact hK_bound (t_val - u) (sub_nonneg.mpr hu_le) (S.realOperator u x)
      rw [← Real.mul_rpow hK_nn (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hle hp_pos.le
    have hconst_int : ∫ _u in Set.Ioc 0 t_val, ‖S.realOperator t_val x‖ ^ p =
        t_val * ‖S.realOperator t_val x‖ ^ p := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le ht_pos.le, sub_zero, smul_eq_mul]
    have hpow_le : (2 * B * ‖S.realOperator t_val x‖) ^ p ≤ (B * ‖x‖) ^ p := by
      calc (2 * B * ‖S.realOperator t_val x‖) ^ p
          = t_val * ‖S.realOperator t_val x‖ ^ p := by
            rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
        _ = ∫ _u in Set.Ioc 0 t_val, ‖S.realOperator t_val x‖ ^ p := hconst_int.symm
        _ ≤ ∫ u in Set.Ioc 0 t_val, K ^ p * ‖S.realOperator u x‖ ^ p :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint_sub
              measurableSet_Ioc hstep
        _ = K ^ p * ∫ u in Set.Ioc 0 t_val, ‖S.realOperator u x‖ ^ p :=
            integral_const_mul _ _
        _ ≤ K ^ p * ∫ u in Set.Ioi (0 : ℝ), ‖S.realOperator u x‖ ^ p := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK_nn p)
            exact setIntegral_mono_set (hInt x)
              (ae_of_all _ fun u ↦ Real.rpow_nonneg (norm_nonneg _) p)
              (Eventually.of_forall hsub)
        _ ≤ K ^ p * (C * ‖x‖) ^ p :=
            mul_le_mul_of_nonneg_left (hBound x) (Real.rpow_nonneg hK_nn p)
        _ = (K * C * ‖x‖) ^ p := by
            rw [← Real.mul_rpow hK_nn (mul_nonneg hC_nn (norm_nonneg x)), mul_assoc]
        _ ≤ (B * ‖x‖) ^ p := by
            refine Real.rpow_le_rpow (by positivity) ?_ hp_pos.le
            exact mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (norm_nonneg x)
    have hlin : 2 * B * ‖S.realOperator t_val x‖ ≤ B * ‖x‖ :=
      (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp_pos).mp hpow_le
    nlinarith
  set t₀ : ℝ≥0 := ⟨t_val, ht_pos.le⟩
  have ht₀_pos : 0 < t₀ := NNReal.coe_pos.mp ht_pos
  have ht₀_coe : (t₀ : ℝ) = t_val := rfl
  have hnorm_t₀ : ‖S t₀‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound (S t₀) (by norm_num) fun x ↦ ?_
    rw [← S.realOperator_coe t₀, ht₀_coe]
    exact ht_half x
  exact S.growthBound_lt_zero_iff_exists_norm_lt_one.mpr
    ⟨t₀, ht₀_pos, hnorm_t₀.trans_lt (by norm_num)⟩

/-- Datko–Pazy equivalence: for a strongly continuous semigroup `S` on a real Banach space `X`
and `1 ≤ p`, every orbit norm `t ↦ ‖S.realOperator t x‖ ^ p` is integrable on `(0, ∞)` if and
only if `S.growthBound < 0`. -/
theorem datko_iff_growthBound_lt_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {p : ℝ} (hp : 1 ≤ p) :
    (∀ x : X, MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) (Set.Ioi 0)) ↔ S.growthBound < 0 := by
  refine ⟨datko_growthBound_lt_zero S hp, fun hlt x ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨ε, hε, M, hb⟩ :=
    S.isUniformlyExponentiallyStable_iff.mp
      (S.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mpr hlt)
  have hM_nn : 0 ≤ M := zero_le_one.trans hb.one_le
  have hrate : 0 < p * ε := mul_pos hp_pos hε
  have hmaj : IntegrableOn
      (fun t : ℝ ↦ (M * ‖x‖) ^ p * Real.exp (-(p * ε) * t)) (Set.Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 hrate).integrable.const_mul ((M * ‖x‖) ^ p))
  have hcont : Continuous (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) :=
    (S.continuous_realOperator_apply x).norm.rpow_const fun _ ↦ Or.inr hp_pos.le
  refine hmaj.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  have hstep : ‖S.realOperator t x‖ ≤ (M * ‖x‖) * Real.exp (-ε * t) := by
    calc ‖S.realOperator t x‖
        ≤ ‖S.realOperator t‖ * ‖x‖ := (S.realOperator t).le_opNorm x
      _ ≤ (M * Real.exp (-ε * t)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hb.bound t ht.le) (norm_nonneg x)
      _ = (M * ‖x‖) * Real.exp (-ε * t) := by ring
  calc ‖S.realOperator t x‖ ^ p
      ≤ ((M * ‖x‖) * Real.exp (-ε * t)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hstep hp_pos.le
    _ = (M * ‖x‖) ^ p * (Real.exp (-ε * t)) ^ p :=
        Real.mul_rpow (mul_nonneg hM_nn (norm_nonneg x)) (Real.exp_nonneg _)
    _ = (M * ‖x‖) ^ p * Real.exp (-(p * ε) * t) := by
        rw [← Real.exp_mul]
        congr 2
        ring

end Datko

/-! ### Part 2: Improper Laplace–Resolvent Integral on Closed Normal Cones -/

section ImproperResolvent

private lemma intervalIntegral_mem_cone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK_closed : IsClosed K) (hK_zero : (0 : E) ∈ K)
    (hK_add : ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → x + y ∈ K)
    (hK_smul : ∀ ⦃r : ℝ⦄ ⦃x : E⦄, 0 ≤ r → x ∈ K → r • x ∈ K)
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → E}
    (hg_int : IntervalIntegrable g volume a b)
    (hg_mem : ∀ u ∈ Set.Icc a b, g u ∈ K) :
    (∫ u in a..b, g u) ∈ K := by
  have hK_conv : Convex ℝ K := fun x hx y hy r s hr hs _ ↦
    hK_add (hK_smul hr hx) (hK_smul hs hy)
  by_contra hz
  obtain ⟨φ, c, hφz, hφK⟩ :=
    geometric_hahn_banach_point_closed hK_conv hK_closed hz
  have hc_neg : c < 0 := by simpa only [map_zero] using hφK 0 hK_zero
  have hφ_nonneg : ∀ w ∈ K, 0 ≤ φ w := by
    intro w hw
    by_contra! hw_neg
    have hneg_pos : 0 < -φ w := neg_pos.mpr hw_neg
    set r : ℝ := (|c| + 1) / (-φ w)
    have hr_pos : 0 < r := div_pos (by positivity) hneg_pos
    have hrw : c < φ (r • w) := hφK (r • w) (hK_smul hr_pos.le hw)
    have hval : φ (r • w) = -(|c| + 1) := by
      have hw_ne : φ w ≠ 0 := hw_neg.ne
      rw [map_smul, smul_eq_mul]
      dsimp only [r]
      field_simp [hw_ne]
    rw [hval] at hrw
    linarith [neg_abs_le c]
  have hcomp : φ (∫ u in a..b, g u) = ∫ u in a..b, φ (g u) :=
    (φ.intervalIntegral_comp_comm hg_int).symm
  have hint_nn : 0 ≤ ∫ u in a..b, φ (g u) :=
    intervalIntegral.integral_nonneg hab fun u hu ↦ hφ_nonneg (g u) (hg_mem u hu)
  linarith

private lemma hasSum_resolvent_pow_succ_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →ₗ.[ℂ] E) {μ₁ δ : ℝ} (hμ₁ : (μ₁ : ℂ) ∈ A.resolventSet)
    (hδ_nn : 0 ≤ δ) (hnorm : δ * ‖A.resolvent (μ₁ : ℂ)‖ < 1) (k : ℕ) (f : E) :
    HasSum
      (fun m : ℕ ↦ (δ ^ m / (m.factorial : ℝ)) •
        (((m + k).factorial : ℝ) • ((A.resolvent (μ₁ : ℂ) ^ (m + k + 1)) f)))
      ((k.factorial : ℝ) • ((A.resolvent ((μ₁ - δ : ℝ) : ℂ) ^ (k + 1)) f)) := by
  set R₁ : E →L[ℂ] E := A.resolvent (μ₁ : ℂ)
  set μ₀ : ℂ := ((μ₁ - δ : ℝ) : ℂ)
  have hsub : (μ₁ : ℂ) - μ₀ = (δ : ℂ) := by
    dsimp only [μ₀]
    push_cast
    ring
  have hmu_norm : ‖μ₀ - (μ₁ : ℂ)‖ * ‖R₁‖ < 1 := by
    rw [norm_sub_rev, hsub, Complex.norm_of_nonneg hδ_nn]
    exact hnorm
  set r : E →L[ℂ] E := ((μ₁ : ℂ) - μ₀) • R₁
  have hr_norm : ‖r‖ < 1 := by
    simpa only [r, norm_smul, norm_sub_rev] using hmu_norm
  have hu : IsUnit (1 - r) := isUnit_one_sub_of_norm_lt_one hr_norm
  have hcomm_sub : Commute R₁ (1 - r) :=
    (Commute.one_right R₁).sub_right ((Commute.refl R₁).smul_right ((μ₁ : ℂ) - μ₀))
  have hcomm_inv : Commute R₁ (Ring.inverse (1 - r)) := by
    set u := hu.unit
    have hu_eq : (u : E →L[ℂ] E) = 1 - r := IsUnit.unit_spec hu
    have hunit : Commute R₁ (u : E →L[ℂ] E) := by rwa [hu_eq]
    rw [← hu_eq, Ring.inverse_unit]
    exact hunit.units_inv_right
  have hR₀_pow : A.resolvent μ₀ ^ (k + 1) = R₁ ^ (k + 1) * Ring.inverse (1 - r) ^ (k + 1) := by
    rw [TauCeti.LinearPMap.resolvent_eq_mul_inverse_one_sub hμ₁ hmu_norm, ← hcomm_inv.mul_pow]
  have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one' k hr_norm).mul_left (R₁ ^ (k + 1))
  rw [← hR₀_pow] at hgeom
  have heval := ((ContinuousLinearMap.apply ℂ E f).hasSum hgeom).const_smul (k.factorial : ℝ)
  refine heval.congr_fun fun m ↦ ?_
  have hterm_op :
      R₁ ^ (k + 1) * (((m + k).choose k : E →L[ℂ] E) * r ^ m) =
        (((m + k).choose k : ℝ) * δ ^ m : ℝ) • R₁ ^ (m + k + 1) := by
    have hcast : ((m + k).choose k : E →L[ℂ] E) * r ^ m =
        ((m + k).choose k : ℝ) • ((δ : ℂ) ^ m • R₁ ^ m) := by
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ]
      congr 1
      dsimp only [r]
      rw [hsub, smul_pow]
    rw [hcast, mul_smul_comm, mul_smul_comm, ← pow_add,
      show k + 1 + m = m + k + 1 by omega]
    ext y
    simp only [smul_apply]
    rw [← Complex.ofReal_pow, Complex.coe_smul, smul_smul]
  simp only [ContinuousLinearMap.apply_apply, hterm_op, smul_apply, smul_smul]
  congr 1
  have hfac : ((m + k).choose k * m.factorial * k.factorial : ℝ) = ((m + k).factorial : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m k
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← hfac]
  field_simp [hm_ne]

private lemma hasSum_intervalIntegral_exp_shift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : StronglyContinuousSemigroup E) (f : E) {a b μ₁ δ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hδ : 0 ≤ δ) (k : ℕ) :
    HasSum
      (fun m : ℕ ↦ (δ ^ m / (m.factorial : ℝ)) •
        ∫ u in a..b, (u ^ (m + k) * Real.exp (-(μ₁ * u))) • T.realOperator u f)
      (∫ u in a..b, (u ^ k * Real.exp (-((μ₁ - δ) * u))) • T.realOperator u f) := by
  have hb_nn : 0 ≤ b := ha.trans hab
  set hk : ℝ → E := fun u ↦ (u ^ k * Real.exp (-(μ₁ * u))) • T.realOperator u f
  have hcont_hk : Continuous hk :=
    (by fun_prop : Continuous (fun u : ℝ ↦ u ^ k * Real.exp (-(μ₁ * u)))).smul
      (T.continuous_realOperator_apply f)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := hk) (s := Set.Icc a b) hcont_hk.continuousOn
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  set F : ℕ → ℝ → E := fun m u ↦
    ((δ ^ m / (m.factorial : ℝ)) * (u ^ (m + k) * Real.exp (-(μ₁ * u)))) • T.realOperator u f
  set bound : ℕ → ℝ → ℝ := fun m _ ↦ ((δ * b) ^ m / (m.factorial : ℝ)) * C
  have hF_eq : ∀ (m : ℕ) (u : ℝ), F m u = ((δ * u) ^ m / (m.factorial : ℝ)) • hk u := by
    intro m u
    dsimp only [F, hk]
    rw [smul_smul]
    congr 1
    rw [mul_pow, pow_add]
    ring
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) (volume.restrict (Set.uIoc a b)) := by
    intro m
    have hcont : Continuous (F m) :=
      (by fun_prop : Continuous
        (fun u : ℝ ↦ (δ ^ m / (m.factorial : ℝ)) * (u ^ (m + k) * Real.exp (-(μ₁ * u))))).smul
        (T.continuous_realOperator_apply f)
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ m : ℕ, ∀ᵐ u ∂volume, u ∈ Set.uIoc a b → ‖F m u‖ ≤ bound m u := by
    intro m
    refine ae_of_all _ fun u hu ↦ ?_
    rw [Set.uIoc_of_le hab] at hu
    have hu_nn : 0 ≤ u := ha.trans hu.1.le
    have hu_Icc : u ∈ Set.Icc a b := ⟨hu.1.le, hu.2⟩
    rw [hF_eq m u, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul ?_ ((hC₀ u hu_Icc).trans (le_max_left C₀ 0)) (norm_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hδ hu_nn) (mul_le_mul_of_nonneg_left hu.2 hδ) m)
      (Nat.cast_nonneg m.factorial)
  have bound_summable : ∀ᵐ u ∂volume, u ∈ Set.uIoc a b → Summable fun m : ℕ ↦ bound m u :=
    ae_of_all _ fun _ _ ↦ (Real.summable_pow_div_factorial (δ * b)).mul_right C
  set c_bound : ℝ := ∑' m : ℕ, ((δ * b) ^ m / (m.factorial : ℝ)) * C
  have bound_integrable :
      IntervalIntegrable (fun u : ℝ ↦ ∑' m : ℕ, bound m u) volume a b := by
    change IntervalIntegrable (fun _ : ℝ ↦ c_bound) volume a b
    exact intervalIntegrable_const
  have h_lim : ∀ᵐ u ∂volume, u ∈ Set.uIoc a b →
      HasSum (fun m : ℕ ↦ F m u)
        ((u ^ k * Real.exp (-((μ₁ - δ) * u))) • T.realOperator u f) := by
    refine ae_of_all _ fun u _ ↦ ?_
    have hexp : HasSum (fun m : ℕ ↦ (δ * u) ^ m / (m.factorial : ℝ)) (Real.exp (δ * u)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (δ * u)
    have hsmul := hexp.smul_const (hk u)
    have hrhs : Real.exp (δ * u) • hk u =
        (u ^ k * Real.exp (-((μ₁ - δ) * u))) • T.realOperator u f := by
      dsimp only [hk]
      rw [smul_smul]
      congr 1
      have hexp_eq : -((μ₁ - δ) * u) = δ * u + -(μ₁ * u) := by ring
      rw [hexp_eq, Real.exp_add]
      ring
    rw [hrhs] at hsmul
    exact hsmul.congr_fun fun m ↦ hF_eq m u
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound bound_summable bound_integrable h_lim
  refine hsum.congr_fun fun m ↦ ?_
  have hF_pull : ∀ u : ℝ, F m u =
      (δ ^ m / (m.factorial : ℝ)) • ((u ^ (m + k) * Real.exp (-(μ₁ * u))) • T.realOperator u f) :=
    fun u ↦ (smul_smul _ _ _).symm
  simp_rw [hF_pull]
  rw [intervalIntegral.integral_smul]

private def laplaceMomentProp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : StronglyContinuousSemigroup E) (hT : T.IsComplexLinear)
    (f : E) (t₀ μ : ℝ) : Prop :=
  ∀ k : ℕ, Tendsto
    (fun R : ℝ ↦ ∫ u in t₀..R, (u ^ k * Real.exp (-(μ * u))) • T.realOperator u f)
    atTop
    (𝓝 ((k.factorial : ℝ) •
        ((LinearPMap.resolvent (T.complexGenerator hT) (μ : ℂ) ^ (k + 1)) f) -
      ∫ u in (0 : ℝ)..t₀, (u ^ k * Real.exp (-(μ * u))) • T.realOperator u f))

private lemma laplaceMomentProp_of_gt_growthBound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : StronglyContinuousSemigroup E) (hT : T.IsComplexLinear)
    {ω M : ℝ} (hb : T.HasGrowthBound ω M) (f : E) (t₀ : ℝ) {μ : ℝ} (hω : ω < μ) :
    laplaceMomentProp T hT f t₀ μ := by
  intro k
  set g : ℝ → E := fun u ↦ (u ^ k * Real.exp (-(μ * u))) • T.realOperator u f
  have hg_cont : Continuous g :=
    (by fun_prop : Continuous (fun u : ℝ ↦ u ^ k * Real.exp (-(μ * u)))).smul
      (T.continuous_realOperator_apply f)
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    T.integrableOn_pow_mul_resolvent_integrand hb k μ hω f
  have hre : ω < (μ : ℂ).re := by simpa using hω
  have hpow_res :
      ((LinearPMap.resolvent (T.complexGenerator hT) (μ : ℂ) ^ (k + 1)) f) =
        (((LinearPMap.resolvent (T.complexGenerator hT) (μ : ℂ)).restrictScalars ℝ ^
          (k + 1)) f) := by
    simp only [FunLike.coe_pow_eq_iterate, ContinuousLinearMap.coe_restrictScalars']
  have hres_eq :
      (k.factorial : ℝ) •
          ((LinearPMap.resolvent (T.complexGenerator hT) (μ : ℂ) ^ (k + 1)) f) =
        ∫ u in Set.Ioi (0 : ℝ), g u := by
    rw [hpow_res, T.restrictScalars_resolvent_complexGenerator hT hb hre]
    have hpow := (T.phaseShift hT (μ : ℂ).im).resolvent_pow_succ_apply
      (hb.phaseShift hT (μ : ℂ).im) k hre f
    rw [hpow, smul_smul]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmul : (k.factorial : ℝ) * (1 / (k.factorial : ℝ)) = 1 := by field_simp [hfac]
    rw [hmul, one_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp [g, Complex.ofReal_im, Complex.ofReal_re]
  have htend0 : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, g u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), g u)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_id
  rw [hres_eq]
  refine (htend0.sub_const (∫ u in (0 : ℝ)..t₀, g u)).congr fun R ↦ ?_
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 t₀)
    (hg_cont.intervalIntegrable (μ := volume) t₀ R)
  rw [← hsplit, add_sub_cancel_left]

private lemma laplaceMomentProp_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : StronglyContinuousSemigroup E) (hT : T.IsComplexLinear)
    {K : Set E} (hK_closed : IsClosed K) (hK_zero : (0 : E) ∈ K)
    (hK_add : ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → x + y ∈ K)
    (hK_smul : ∀ ⦃r : ℝ⦄ ⦃x : E⦄, 0 ≤ r → x ∈ K → r • x ∈ K)
    {κ : ℝ} (hK_norm : ∀ ⦃x y : E⦄, x ∈ K → y - x ∈ K → ‖x‖ ≤ κ * ‖y‖)
    {f : E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hf : ∀ t : ℝ, t₀ ≤ t → T.realOperator t f ∈ K)
    {μ₁ δ : ℝ} (hμ₁ : (μ₁ : ℂ) ∈ (T.complexGenerator hT).resolventSet)
    (hδ_nn : 0 ≤ δ)
    (hδ_norm : δ * ‖LinearPMap.resolvent (T.complexGenerator hT) (μ₁ : ℂ)‖ ≤ 1 / 2)
    (hP₁ : laplaceMomentProp T hT f t₀ μ₁) :
    laplaceMomentProp T hT f t₀ (μ₁ - δ) := by
  intro k
  set A := T.complexGenerator hT
  set R₁ : E →L[ℂ] E := A.resolvent (μ₁ : ℂ)
  set I_fn : ℕ → ℝ → E := fun n R ↦
    ∫ u in t₀..R, (u ^ n * Real.exp (-(μ₁ * u))) • T.realOperator u f
  set L_fn : ℕ → E := fun n ↦
    (n.factorial : ℝ) • ((R₁ ^ (n + 1)) f) -
      ∫ u in (0 : ℝ)..t₀, (u ^ n * Real.exp (-(μ₁ * u))) • T.realOperator u f
  set κ' : ℝ := max κ 0
  have hκ'_nn : 0 ≤ κ' := le_max_right κ 0
  have hI_dom : ∀ (n : ℕ) (R : ℝ), t₀ ≤ R → ‖I_fn n R‖ ≤ κ' * ‖L_fn n‖ := by
    intro n R hR
    set gn : ℝ → E := fun u ↦ (u ^ n * Real.exp (-(μ₁ * u))) • T.realOperator u f
    have hgn_cont : Continuous gn :=
      (by fun_prop : Continuous (fun u : ℝ ↦ u ^ n * Real.exp (-(μ₁ * u)))).smul
        (T.continuous_realOperator_apply f)
    have hIR_mem : I_fn n R ∈ K := by
      refine intervalIntegral_mem_cone hK_closed hK_zero hK_add hK_smul hR
        (hgn_cont.intervalIntegrable t₀ R) fun u hu ↦ ?_
      have hu_nn : 0 ≤ u := ht₀.trans hu.1
      exact hK_smul (mul_nonneg (pow_nonneg hu_nn n) (Real.exp_nonneg _)) (hf u hu.1)
    have hsub_mem : L_fn n - I_fn n R ∈ K := by
      have htend_sub : Tendsto (fun S : ℝ ↦ I_fn n S - I_fn n R) atTop
          (𝓝 (L_fn n - I_fn n R)) :=
        (hP₁ n).sub_const (I_fn n R)
      refine hK_closed.mem_of_tendsto htend_sub ?_
      filter_upwards [eventually_ge_atTop R] with S hRS
      have hsplit : I_fn n S - I_fn n R = ∫ u in R..S, gn u := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hgn_cont.intervalIntegrable (μ := volume) t₀ R)
          (hgn_cont.intervalIntegrable (μ := volume) R S)
        dsimp only [I_fn, gn]
        rw [← hadj, add_sub_cancel_left]
      rw [hsplit]
      refine intervalIntegral_mem_cone hK_closed hK_zero hK_add hK_smul hRS
        (hgn_cont.intervalIntegrable (μ := volume) R S) fun u hu ↦ ?_
      have hu_t₀ : t₀ ≤ u := hR.trans hu.1
      exact hK_smul (mul_nonneg (pow_nonneg (ht₀.trans hu_t₀) n) (Real.exp_nonneg _))
        (hf u hu_t₀)
    exact (hK_norm hIR_mem hsub_mem).trans
      (mul_le_mul_of_nonneg_right (le_max_left κ 0) (norm_nonneg _))
  set hk0 : ℝ → E := fun u ↦ (u ^ k * Real.exp (-(μ₁ * u))) • T.realOperator u f
  have hcont_hk0 : Continuous hk0 :=
    (by fun_prop : Continuous (fun u : ℝ ↦ u ^ k * Real.exp (-(μ₁ * u)))).smul
      (T.continuous_realOperator_apply f)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := hk0) (s := Set.Icc 0 t₀) hcont_hk0.continuousOn
  set Ck : ℝ := max C₀ 0
  have hCk_nn : 0 ≤ Ck := le_max_right C₀ 0
  set r₀ : ℝ := δ * ‖R₁‖
  have hr₀_nn : 0 ≤ r₀ := mul_nonneg hδ_nn (norm_nonneg R₁)
  have hr₀_lt : ‖r₀‖ < 1 := by
    rw [Real.norm_of_nonneg hr₀_nn]
    linarith
  set bound : ℕ → ℝ := fun m ↦
    κ' * (((k.factorial : ℝ) * ‖R₁‖ ^ (k + 1) * ‖f‖) *
        (((m + k).choose k : ℝ) * r₀ ^ m) +
      (t₀ * Ck) * ((δ * t₀) ^ m / (m.factorial : ℝ)))
  have hbound_sum : Summable bound := by
    have hs₁ : Summable (fun m : ℕ ↦
        ((k.factorial : ℝ) * ‖R₁‖ ^ (k + 1) * ‖f‖) *
          (((m + k).choose k : ℝ) * r₀ ^ m)) :=
      (summable_choose_mul_geometric_of_norm_lt_one k hr₀_lt).mul_left _
    have hs₂ : Summable (fun m : ℕ ↦ (t₀ * Ck) * ((δ * t₀) ^ m / (m.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (δ * t₀)).mul_left _
    exact (hs₁.add hs₂).mul_left κ'
  have hL_bound : ∀ m : ℕ,
      (δ ^ m / (m.factorial : ℝ)) * ‖L_fn (m + k)‖ ≤
        ((k.factorial : ℝ) * ‖R₁‖ ^ (k + 1) * ‖f‖) * (((m + k).choose k : ℝ) * r₀ ^ m) +
          (t₀ * Ck) * ((δ * t₀) ^ m / (m.factorial : ℝ)) := by
    intro m
    have hd_nn : 0 ≤ δ ^ m / (m.factorial : ℝ) := by positivity
    have hnorm_sub : ‖L_fn (m + k)‖ ≤
        ‖((m + k).factorial : ℝ) • ((R₁ ^ (m + k + 1)) f)‖ +
          ‖∫ u in (0 : ℝ)..t₀, (u ^ (m + k) * Real.exp (-(μ₁ * u))) • T.realOperator u f‖ :=
      norm_sub_le _ _
    have hpart1 :
        (δ ^ m / (m.factorial : ℝ)) * ‖((m + k).factorial : ℝ) • ((R₁ ^ (m + k + 1)) f)‖ ≤
          ((k.factorial : ℝ) * ‖R₁‖ ^ (k + 1) * ‖f‖) * (((m + k).choose k : ℝ) * r₀ ^ m) := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hpow_op : ‖(R₁ ^ (m + k + 1)) f‖ ≤ ‖R₁‖ ^ (m + k + 1) * ‖f‖ :=
        ((R₁ ^ (m + k + 1)).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right (norm_pow_le' R₁ (Nat.succ_pos _)) (norm_nonneg f))
      have hfac : ((m + k).choose k * m.factorial * k.factorial : ℝ) =
          ((m + k).factorial : ℝ) := by
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m k
      have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hcoef : (δ ^ m / (m.factorial : ℝ)) * ((m + k).factorial : ℝ) =
          (k.factorial : ℝ) * ((m + k).choose k : ℝ) * δ ^ m := by
        rw [← hfac]
        field_simp [hm_ne]
      have hpow_split : ‖R₁‖ ^ (m + k + 1) = ‖R₁‖ ^ m * ‖R₁‖ ^ (k + 1) := by
        rw [← pow_add, show m + (k + 1) = m + k + 1 by omega]
      calc (δ ^ m / (m.factorial : ℝ)) * (((m + k).factorial : ℝ) * ‖(R₁ ^ (m + k + 1)) f‖)
          ≤ (δ ^ m / (m.factorial : ℝ)) *
              (((m + k).factorial : ℝ) * (‖R₁‖ ^ (m + k + 1) * ‖f‖)) := by gcongr
        _ = ((δ ^ m / (m.factorial : ℝ)) * ((m + k).factorial : ℝ)) *
              (‖R₁‖ ^ m * ‖R₁‖ ^ (k + 1) * ‖f‖) := by
              rw [hpow_split]
              ring
        _ = ((k.factorial : ℝ) * ‖R₁‖ ^ (k + 1) * ‖f‖) *
              (((m + k).choose k : ℝ) * r₀ ^ m) := by
              rw [hcoef]
              dsimp only [r₀]
              rw [mul_pow]
              ring
    have hpart2 :
        (δ ^ m / (m.factorial : ℝ)) *
            ‖∫ u in (0 : ℝ)..t₀, (u ^ (m + k) * Real.exp (-(μ₁ * u))) • T.realOperator u f‖ ≤
          (t₀ * Ck) * ((δ * t₀) ^ m / (m.factorial : ℝ)) := by
      have hint_le :
          ‖∫ u in (0 : ℝ)..t₀, (u ^ (m + k) * Real.exp (-(μ₁ * u))) • T.realOperator u f‖ ≤
            (t₀ ^ m * Ck) * |t₀ - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
        rw [Set.uIoc_of_le ht₀] at hu
        have hu_Icc : u ∈ Set.Icc 0 t₀ := ⟨hu.1.le, hu.2⟩
        have hfactor : (u ^ (m + k) * Real.exp (-(μ₁ * u))) • T.realOperator u f =
            (u ^ m) • hk0 u := by
          dsimp only [hk0]
          rw [smul_smul, pow_add]
          ring_nf
        rw [hfactor, norm_smul, Real.norm_of_nonneg (pow_nonneg hu.1.le m)]
        exact mul_le_mul (pow_le_pow_left₀ hu.1.le hu.2 m)
          ((hC₀ u hu_Icc).trans (le_max_left C₀ 0)) (norm_nonneg _) (pow_nonneg ht₀ m)
      rw [sub_zero, abs_of_nonneg ht₀] at hint_le
      calc (δ ^ m / (m.factorial : ℝ)) *
              ‖∫ u in (0 : ℝ)..t₀, (u ^ (m + k) * Real.exp (-(μ₁ * u))) • T.realOperator u f‖
          ≤ (δ ^ m / (m.factorial : ℝ)) * ((t₀ ^ m * Ck) * t₀) :=
            mul_le_mul_of_nonneg_left hint_le hd_nn
        _ = (t₀ * Ck) * ((δ * t₀) ^ m / (m.factorial : ℝ)) := by
            rw [mul_pow]
            ring
    calc (δ ^ m / (m.factorial : ℝ)) * ‖L_fn (m + k)‖
        ≤ (δ ^ m / (m.factorial : ℝ)) *
            (‖((m + k).factorial : ℝ) • ((R₁ ^ (m + k + 1)) f)‖ +
              ‖∫ u in (0 : ℝ)..t₀, (u ^ (m + k) * Real.exp (-(μ₁ * u))) • T.realOperator u f‖) :=
          mul_le_mul_of_nonneg_left hnorm_sub hd_nn
      _ = (δ ^ m / (m.factorial : ℝ)) * ‖((m + k).factorial : ℝ) • ((R₁ ^ (m + k + 1)) f)‖ +
            (δ ^ m / (m.factorial : ℝ)) *
              ‖∫ u in (0 : ℝ)..t₀, (u ^ (m + k) * Real.exp (-(μ₁ * u))) • T.realOperator u f‖ :=
          mul_add _ _ _
      _ ≤ _ := add_le_add hpart1 hpart2
  set F_sum : ℝ → ℕ → E := fun R m ↦ (δ ^ m / (m.factorial : ℝ)) • I_fn (m + k) R
  set G_sum : ℕ → E := fun m ↦ (δ ^ m / (m.factorial : ℝ)) • L_fn (m + k)
  have htend_tsum : Tendsto (fun R : ℝ ↦ ∑' m : ℕ, F_sum R m) atTop (𝓝 (∑' m : ℕ, G_sum m)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum
      (fun m ↦ (hP₁ (m + k)).const_smul (δ ^ m / (m.factorial : ℝ))) ?_
    filter_upwards [eventually_ge_atTop t₀] with R hR m
    dsimp only [F_sum]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (δ ^ m / (m.factorial : ℝ)) * ‖I_fn (m + k) R‖
        ≤ (δ ^ m / (m.factorial : ℝ)) * (κ' * ‖L_fn (m + k)‖) :=
          mul_le_mul_of_nonneg_left (hI_dom (m + k) R hR) (by positivity)
      _ = κ' * ((δ ^ m / (m.factorial : ℝ)) * ‖L_fn (m + k)‖) := by ring
      _ ≤ bound m := mul_le_mul_of_nonneg_left (hL_bound m) hκ'_nn
  have hHasSum_A := hasSum_resolvent_pow_succ_apply A hμ₁ hδ_nn
    (hδ_norm.trans_lt (by norm_num)) k f
  have hHasSum_B := hasSum_intervalIntegral_exp_shift T f le_rfl ht₀ hδ_nn k (μ₁ := μ₁)
  have hHasSum_G : HasSum G_sum
      ((k.factorial : ℝ) • ((A.resolvent ((μ₁ - δ : ℝ) : ℂ) ^ (k + 1)) f) -
        ∫ u in (0 : ℝ)..t₀, (u ^ k * Real.exp (-((μ₁ - δ) * u))) • T.realOperator u f) := by
    refine (hHasSum_A.sub hHasSum_B).congr_fun fun m ↦ ?_
    dsimp only [G_sum, L_fn]
    rw [smul_sub]
  rw [← hHasSum_G.tsum_eq]
  refine htend_tsum.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with R hR
  exact (hasSum_intervalIntegral_exp_shift T f ht₀ hR hδ_nn k (μ₁ := μ₁)).tsum_eq

/-- Improper Laplace–resolvent integral representation for eventually cone-positive orbits:
if `T` is a complex-linear strongly continuous semigroup on a complex Banach space `E`, `K ⊆ E` is
a closed convex normal cone, `complexSpectralBound (T.complexGenerator hT) < lam`, and
`T.realOperator t f ∈ K` for all `t ≥ t₀` (`0 ≤ t₀`), then the improper Laplace integral
`∫₀^R e^{-lam u} T(u) f du` converges in `E` as `R → ∞` to `R(lam, A) f`, and
`R(lam, A) f - ∫₀^{t₀} e^{-lam u} T(u) f du ∈ K`. -/
theorem tendsto_improper_laplace_resolvent_of_eventually_mem_cone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : StronglyContinuousSemigroup E) (hT : T.IsComplexLinear)
    {K : Set E} (hK_closed : IsClosed K) (hK_zero : (0 : E) ∈ K)
    (hK_add : ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → x + y ∈ K)
    (hK_smul : ∀ ⦃r : ℝ⦄ ⦃x : E⦄, 0 ≤ r → x ∈ K → r • x ∈ K)
    {κ : ℝ} (hK_norm : ∀ ⦃x y : E⦄, x ∈ K → y - x ∈ K → ‖x‖ ≤ κ * ‖y‖)
    {lam : ℝ}
    (hspec : TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) < (lam : EReal))
    {f : E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : ∀ t : ℝ, t₀ ≤ t → T.realOperator t f ∈ K) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, Real.exp (-(lam * u)) • T.realOperator u f)
      Filter.atTop
      (𝓝 (LinearPMap.resolvent (T.complexGenerator hT) (lam : ℂ) f)) ∧
    (LinearPMap.resolvent (T.complexGenerator hT) (lam : ℂ) f -
      ∫ u in (0 : ℝ)..t₀, Real.exp (-(lam * u)) • T.realOperator u f) ∈ K := by
  set A := T.complexGenerator hT
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  set μ_init : ℝ := max lam (ω + 1)
  have hlam_le : lam ≤ μ_init := le_max_left _ _
  have hω_lt : ω < μ_init := lt_of_lt_of_le (lt_add_one ω) (le_max_right _ _)
  have hmem_res : ∀ μ ∈ Set.Icc lam μ_init, (μ : ℂ) ∈ A.resolventSet := by
    intro μ hμ
    refine mem_resolventSet_of_complexSpectralBound_lt ?_
    simpa only [Complex.ofReal_re] using hspec.trans_le (EReal.coe_le_coe_iff.mpr hμ.1)
  have hcont_res : ContinuousOn (fun μ : ℝ ↦ ‖A.resolvent (μ : ℂ)‖) (Set.Icc lam μ_init) := by
    have hcomp : ContinuousOn (fun μ : ℝ ↦ A.resolvent (μ : ℂ)) (Set.Icc lam μ_init) :=
      (LinearPMap.analyticOnNhd_resolvent A).continuousOn.comp
        Complex.continuous_ofReal.continuousOn (fun μ hμ ↦ hmem_res μ hμ)
    exact continuous_norm.comp_continuousOn hcomp
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_res
  set B : ℝ := max B₀ 1
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_right B₀ 1)
  set N : ℕ := Nat.ceil (2 * B * (μ_init - lam)) + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  set δ : ℝ := (μ_init - lam) / (N : ℝ)
  have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hlam_le) hN_pos.le
  have hδB : δ * B ≤ 1 / 2 := by
    have hceil : 2 * B * (μ_init - lam) ≤ (N : ℝ) := by
      calc 2 * B * (μ_init - lam)
          ≤ (Nat.ceil (2 * B * (μ_init - lam)) : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
    have h2 : 2 * B * δ ≤ 1 := by
      dsimp only [δ]
      rw [← mul_div_assoc]
      exact (div_le_one hN_pos).mpr hceil
    linarith
  have hwalk : ∀ j : ℕ, j ≤ N → laplaceMomentProp T hT f t₀ (μ_init - (j : ℝ) * δ) := by
    intro j hj
    induction j with
    | zero =>
        simpa only [Nat.cast_zero, zero_mul, sub_zero] using
          laplaceMomentProp_of_gt_growthBound T hT hb f t₀ hω_lt
    | succ j ih =>
        have hj_le : j ≤ N := Nat.le_of_succ_le hj
        set μ_j : ℝ := μ_init - (j : ℝ) * δ
        have hμj_mem : μ_j ∈ Set.Icc lam μ_init := by
          refine ⟨?_, sub_le_self μ_init (mul_nonneg (Nat.cast_nonneg j) hδ_nn)⟩
          have hjδ : (j : ℝ) * δ ≤ μ_init - lam := by
            calc (j : ℝ) * δ
                ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj_le) hδ_nn
              _ = μ_init - lam := mul_div_cancel₀ _ hN_pos.ne'
          dsimp only [μ_j]
          linarith
        have hnorm_j : δ * ‖A.resolvent (μ_j : ℂ)‖ ≤ 1 / 2 := by
          calc δ * ‖A.resolvent (μ_j : ℂ)‖
              ≤ δ * B := mul_le_mul_of_nonneg_left
                  ((Real.le_norm_self _).trans ((hB₀ μ_j hμj_mem).trans (le_max_left B₀ 1))) hδ_nn
            _ ≤ 1 / 2 := hδB
        have hstep := laplaceMomentProp_step T hT hK_closed hK_zero hK_add hK_smul hK_norm
          ht₀ hf (hmem_res μ_j hμj_mem) hδ_nn hnorm_j (ih hj_le)
        have hnext : μ_j - δ = μ_init - ((j + 1 : ℕ) : ℝ) * δ := by
          dsimp only [μ_j]
          push_cast
          ring
        rwa [← hnext]
  have hPlam : laplaceMomentProp T hT f t₀ lam := by
    have hN := hwalk N le_rfl
    have hend : μ_init - (N : ℝ) * δ = lam := by
      dsimp only [δ]
      rw [mul_div_cancel₀ _ hN_pos.ne']
      ring
    rwa [hend] at hN
  have h0 := hPlam 0
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, one_smul, pow_zero, one_mul] at h0
  set g₀ : ℝ → E := fun u ↦ Real.exp (-(lam * u)) • T.realOperator u f
  have hg₀_cont : Continuous g₀ :=
    (by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (-(lam * u)))).smul
      (T.continuous_realOperator_apply f)
  constructor
  · have hadd := h0.const_add (∫ u in (0 : ℝ)..t₀, g₀ u)
    rw [add_sub_cancel] at hadd
    refine hadd.congr fun R ↦ ?_
    exact intervalIntegral.integral_add_adjacent_intervals
      (hg₀_cont.intervalIntegrable (μ := volume) 0 t₀)
      (hg₀_cont.intervalIntegrable (μ := volume) t₀ R)
  · refine hK_closed.mem_of_tendsto h0 ?_
    filter_upwards [eventually_ge_atTop t₀] with R hR
    refine intervalIntegral_mem_cone hK_closed hK_zero hK_add hK_smul hR
      (hg₀_cont.intervalIntegrable (μ := volume) t₀ R) fun u hu ↦ ?_
    exact hK_smul (Real.exp_nonneg _) (hf u hu.1)

/-- Tail-integral corollary at spectral parameter `0`: if `T` is a complex-linear strongly
continuous semigroup on a complex Banach space `E` with
`complexSpectralBound (T.complexGenerator hT) < 0`, `K ⊆ E` is a closed convex normal cone, and
`T.realOperator t F ∈ K` for all `t ≥ τ` (`0 ≤ τ`), then there exists `H₀ ∈ K`
(`H₀ = R(0, A) F - ∫₀^τ T(u) F du`) such that `∫_τ^R T(u) F du → H₀` as `R → ∞` and for every
`R ≥ τ`, both `(∫_τ^R T(u) F du) ∈ K` and `H₀ - (∫_τ^R T(u) F du) ∈ K`. -/
theorem tendsto_tail_integral_of_eventually_mem_cone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : StronglyContinuousSemigroup E) (hT : T.IsComplexLinear)
    {K : Set E} (hK_closed : IsClosed K) (hK_zero : (0 : E) ∈ K)
    (hK_add : ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → x + y ∈ K)
    (hK_smul : ∀ ⦃r : ℝ⦄ ⦃x : E⦄, 0 ≤ r → x ∈ K → r • x ∈ K)
    {κ : ℝ} (hK_norm : ∀ ⦃x y : E⦄, x ∈ K → y - x ∈ K → ‖x‖ ≤ κ * ‖y‖)
    (hspec : TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) < 0)
    {F : E} {τ : ℝ} (hτ : 0 ≤ τ)
    (hF : ∀ t : ℝ, τ ≤ t → T.realOperator t F ∈ K) :
    ∃ H₀ ∈ K,
      H₀ = LinearPMap.resolvent (T.complexGenerator hT) 0 F -
        (∫ u in (0 : ℝ)..τ, T.realOperator u F) ∧
      Filter.Tendsto (fun R : ℝ ↦ ∫ u in τ..R, T.realOperator u F) Filter.atTop (𝓝 H₀) ∧
      ∀ R : ℝ, τ ≤ R →
        (∫ u in τ..R, T.realOperator u F) ∈ K ∧
        H₀ - (∫ u in τ..R, T.realOperator u F) ∈ K := by
  have hspec0 : TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) <
      ((0 : ℝ) : EReal) := by
    simpa only [EReal.coe_zero] using hspec
  obtain ⟨htend0, hmem0⟩ := tendsto_improper_laplace_resolvent_of_eventually_mem_cone
    T hT hK_closed hK_zero hK_add hK_smul hK_norm hspec0 hτ hF
  simp only [zero_mul, neg_zero, Real.exp_zero, one_smul, Complex.ofReal_zero] at htend0 hmem0
  set H₀ : E := LinearPMap.resolvent (T.complexGenerator hT) 0 F -
    ∫ u in (0 : ℝ)..τ, T.realOperator u F
  have hcont : Continuous (fun u : ℝ ↦ T.realOperator u F) :=
    T.continuous_realOperator_apply F
  have htend_tail : Tendsto (fun R : ℝ ↦ ∫ u in τ..R, T.realOperator u F) atTop (𝓝 H₀) := by
    refine (htend0.sub_const (∫ u in (0 : ℝ)..τ, T.realOperator u F)).congr fun R ↦ ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 τ)
      (hcont.intervalIntegrable (μ := volume) τ R)
    rw [← hadj, add_sub_cancel_left]
  refine ⟨H₀, hmem0, rfl, htend_tail, fun R hR ↦ ⟨?_, ?_⟩⟩
  · exact intervalIntegral_mem_cone hK_closed hK_zero hK_add hK_smul hR
      (hcont.intervalIntegrable (μ := volume) τ R) fun u hu ↦ hF u hu.1
  · refine hK_closed.mem_of_tendsto
      (htend_tail.sub_const (∫ u in τ..R, T.realOperator u F)) ?_
    filter_upwards [eventually_ge_atTop R] with S hRS
    have hsplit : (∫ u in τ..S, T.realOperator u F) - (∫ u in τ..R, T.realOperator u F) =
        ∫ u in R..S, T.realOperator u F := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) τ R)
        (hcont.intervalIntegrable (μ := volume) R S)
      rw [← hadj, add_sub_cancel_left]
    rw [hsplit]
    exact intervalIntegral_mem_cone hK_closed hK_zero hK_add hK_smul hRS
      (hcont.intervalIntegrable (μ := volume) R S) fun u hu ↦ hF u (hR.trans hu.1)

end ImproperResolvent

/-! ### Part 3: Complex `L^p` Nonnegative Cone Specialization -/

section LpComplexCone

open scoped ComplexOrder

/-- Under `ComplexOrder`, the nonnegative cone `{g : Lp ℂ p μ | 0 ≤ g}` (`1 ≤ p`) is closed. -/
theorem isClosed_nonneg_Lp_complex
    {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsClosed {g : Lp ℂ p μ | 0 ≤ g} :=
  isClosed_Ici

/-- The zero element belongs to `{g : Lp ℂ p μ | 0 ≤ g}`. -/
theorem zero_mem_nonneg_Lp_complex
    {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} :
    (0 : Lp ℂ p μ) ∈ {g : Lp ℂ p μ | 0 ≤ g} :=
  Set.mem_ofPred.mpr le_rfl

/-- `{g : Lp ℂ p μ | 0 ≤ g}` is closed under addition. -/
theorem add_mem_nonneg_Lp_complex
    {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    ⦃f g : Lp ℂ p μ⦄ (hf : f ∈ {h : Lp ℂ p μ | 0 ≤ h}) (hg : g ∈ {h : Lp ℂ p μ | 0 ≤ h}) :
    f + g ∈ {h : Lp ℂ p μ | 0 ≤ h} :=
  Set.mem_ofPred.mpr (add_nonneg (Set.mem_ofPred.mp hf) (Set.mem_ofPred.mp hg))

/-- `{g : Lp ℂ p μ | 0 ≤ g}` is closed under nonnegative real scalar multiplication. -/
theorem smul_mem_nonneg_Lp_complex
    {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    ⦃r : ℝ⦄ ⦃f : Lp ℂ p μ⦄ (hr : 0 ≤ r) (hf : f ∈ {h : Lp ℂ p μ | 0 ≤ h}) :
    r • f ∈ {h : Lp ℂ p μ | 0 ≤ h} := by
  rw [Set.mem_ofPred, ← Lp.coeFn_nonneg] at hf ⊢
  filter_upwards [Lp.coeFn_smul r f, hf] with x hx hfx
  rw [hx, Pi.smul_apply, ← Complex.coe_smul, smul_eq_mul]
  exact mul_nonneg (Complex.zero_le_real.mpr hr) hfx

/-- `{g : Lp ℂ p μ | 0 ≤ g}` is normal with constant `1`: if `0 ≤ f` and `0 ≤ g - f` in
`Lp ℂ p μ`, then `‖f‖ ≤ 1 * ‖g‖`. -/
theorem norm_le_of_mem_nonneg_Lp_complex
    {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    ⦃f g : Lp ℂ p μ⦄ (hf : f ∈ {h : Lp ℂ p μ | 0 ≤ h})
    (hgf : g - f ∈ {h : Lp ℂ p μ | 0 ≤ h}) :
    ‖f‖ ≤ 1 * ‖g‖ := by
  rw [one_mul, Lp.norm_def, Lp.norm_def,
    ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g)]
  rw [Set.mem_ofPred, ← Lp.coeFn_nonneg] at hf hgf
  refine eLpNorm_mono_ae (Lp.aestronglyMeasurable f) ?_
  filter_upwards [hf, hgf, Lp.coeFn_sub g f] with x hfx hgfx hsub
  rw [hsub, Pi.sub_apply] at hgfx
  obtain ⟨hf_re, hf_im⟩ := Complex.nonneg_iff.mp hfx
  obtain ⟨hsub_re, hsub_im⟩ := Complex.nonneg_iff.mp hgfx
  have hfx_eq : f x = (f x).re := Complex.ext rfl hf_im.symm
  have hgx_im : (g x).im = 0 := by
    simp only [Complex.sub_im] at hsub_im
    linarith
  have hgx_eq : g x = (g x).re := Complex.ext rfl hgx_im
  have hre_le : (f x).re ≤ (g x).re := by
    simp only [Complex.sub_re] at hsub_re
    linarith
  rw [hfx_eq, hgx_eq, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hf_re, Real.norm_of_nonneg (hf_re.trans hre_le)]
  exact hre_le

/-- Specialization of the improper Laplace–resolvent integral representation to complex `L^p`
spaces (`1 ≤ p`) under `ComplexOrder`. -/
theorem tendsto_improper_laplace_resolvent_Lp_of_eventually_nonneg
    {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : StronglyContinuousSemigroup (Lp ℂ p μ)) (hT : T.IsComplexLinear)
    {lam : ℝ}
    (hspec : TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) < (lam : EReal))
    {f : Lp ℂ p μ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : ∀ t : ℝ, t₀ ≤ t → 0 ≤ T.realOperator t f) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, Real.exp (-(lam * u)) • T.realOperator u f)
      Filter.atTop
      (𝓝 (LinearPMap.resolvent (T.complexGenerator hT) (lam : ℂ) f)) ∧
    0 ≤ LinearPMap.resolvent (T.complexGenerator hT) (lam : ℂ) f -
      ∫ u in (0 : ℝ)..t₀, Real.exp (-(lam * u)) • T.realOperator u f := by
  obtain ⟨htend, hmem⟩ := tendsto_improper_laplace_resolvent_of_eventually_mem_cone T hT
    isClosed_nonneg_Lp_complex zero_mem_nonneg_Lp_complex add_mem_nonneg_Lp_complex
    smul_mem_nonneg_Lp_complex norm_le_of_mem_nonneg_Lp_complex hspec ht₀
    (fun t ht ↦ Set.mem_ofPred.mpr (hf t ht))
  exact ⟨htend, Set.mem_ofPred.mp hmem⟩

/-- Specialization of the `lam = 0` tail-integral theorem to complex `L^p` spaces (`1 ≤ p`)
under `ComplexOrder`. -/
theorem tendsto_tail_integral_Lp_of_eventually_nonneg
    {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : StronglyContinuousSemigroup (Lp ℂ p μ)) (hT : T.IsComplexLinear)
    (hspec : TauCeti.Semigroups.complexSpectralBound (T.complexGenerator hT) < 0)
    {F : Lp ℂ p μ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hF : ∀ t : ℝ, τ ≤ t → 0 ≤ T.realOperator t F) :
    ∃ H₀ : Lp ℂ p μ, 0 ≤ H₀ ∧
      H₀ = LinearPMap.resolvent (T.complexGenerator hT) 0 F -
        (∫ u in (0 : ℝ)..τ, T.realOperator u F) ∧
      Filter.Tendsto (fun R : ℝ ↦ ∫ u in τ..R, T.realOperator u F) Filter.atTop (𝓝 H₀) ∧
      ∀ R : ℝ, τ ≤ R →
        0 ≤ (∫ u in τ..R, T.realOperator u F) ∧
        (∫ u in τ..R, T.realOperator u F) ≤ H₀ := by
  obtain ⟨H₀, hH₀_nn, hH₀_eq, htend, htail⟩ :=
    tendsto_tail_integral_of_eventually_mem_cone T hT
      isClosed_nonneg_Lp_complex zero_mem_nonneg_Lp_complex add_mem_nonneg_Lp_complex
      smul_mem_nonneg_Lp_complex norm_le_of_mem_nonneg_Lp_complex hspec hτ
      (fun t ht ↦ Set.mem_ofPred.mpr (hF t ht))
  exact ⟨H₀, Set.mem_ofPred.mp hH₀_nn, hH₀_eq, htend, fun R hR ↦
    ⟨Set.mem_ofPred.mp (htail R hR).1, sub_nonneg.mp (Set.mem_ofPred.mp (htail R hR).2)⟩⟩

end LpComplexCone

end Papers.arxiv_2608_15038

end
