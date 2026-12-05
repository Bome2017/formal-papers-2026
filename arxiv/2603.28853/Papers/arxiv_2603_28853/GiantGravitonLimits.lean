module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2603_28853.CoherentStates
public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.GiantGravitons
public import Papers.arxiv_2603_28853.GiantGravitonSaddles
public import Papers.arxiv_2603_28853.IsotropyTypes
public import Papers.arxiv_2603_28853.RateFunctions

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Maximal Giant Gravitons: $y \to \infty$ Limit, Heavying Sequence, and Rate Function

This module formalizes the finite-$N$ $y \to \infty$ limit
$\mathrm{GG}^{(0)}|_{y \to \infty}(\chi, \bar{\chi}) = \sum_{n=0}^N (\chi \bar{\chi})^{N-n}$,
its genuine `CrossingCorrelator (N : ℝ)` realization and heavying sequence, convergence on
$T^2_{\boldsymbol{\rho}_*}$ to $\phi^{(\mathrm{GG})}$, weak convergence of the rescaled OPE
measures to $\nu^{(\mathrm{GG})}$, and the sharp diagonal rate function $\max(0, x_0 + x_1)$ from
Section 4.3 of Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms.

## Main declarations

- `giantGravitonInfinity`, `giantGravitonInfinity_crossing`, `giantGravitonTree_tendsto_y_atTop`:
  exact finite-$N$ $y \to \infty$ limit and its $s$-$t$ crossing symmetry.
- `giantGravitonInfinityCrossingCorrelator`, `giantGravitonHeavying`: genuine positive radial
  monomial `CrossingCorrelator (N : ℝ)` witness for all $N \ge 1$ and heavying sequence.
- `giantGravitonInfinity_charFunRescaled`, `giantGraviton_charFun_tendsto`,
  `giantGraviton_rescaledMeasure_tendsto`, `support_nuGG_eq_fixedSetKleinFour`,
  `isPurelyClassicalMeasureOfType_nuGG`, `giantGraviton_coherentStateRateFn`,
  `giantGraviton_dynFreeEnergyRegX_tendsto`, `giantGraviton_dynFreeEnergy_tendsto`: torus
  characteristic-function convergence, weak convergence to $\nu^{(\mathrm{GG})}$ (Purely Type 1),
  and the sharp diagonal phase transition rate function $\max(0, x_0 + x_1)$.

## Source correspondence

- `\label{giant graviton example}`, `\label{GGclassicalmeasure}` (Sec. 4.3):
  `giantGravitonInfinity`, `giantGravitonTree_tendsto_y_atTop`,
  `giantGravitonInfinityCrossingCorrelator`, `giantGravitonHeavying`,
  `giantGraviton_charFun_tendsto`, `giantGraviton_rescaledMeasure_tendsto`,
  `support_nuGG_eq_fixedSetKleinFour`, `isPurelyClassicalMeasureOfType_nuGG`,
  `giantGraviton_coherentStateRateFn`, `giantGraviton_dynFreeEnergyRegX_tendsto`,
  `giantGraviton_dynFreeEnergy_tendsto`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_28853

open Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Finite-$N$ $y \to \infty$ limit and genuine `CrossingCorrelator` realization -/

/-- Exact finite-$N$ $y \to \infty$ limit of the tree-level giant graviton correlator:
$\mathrm{GG}^{(0)}|_{y \to \infty}(\chi, \bar{\chi}) = \sum_{n=0}^N (\chi \bar{\chi})^{N-n} =
\sum_{k=0}^N (\chi \bar{\chi})^k$. -/
noncomputable def giantGravitonInfinity (N : ℕ) (χ₁ χ₂ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (χ₁ * χ₂) ^ k

theorem giantGravitonInfinity_def (N : ℕ) (χ₁ χ₂ : ℝ) :
    giantGravitonInfinity N χ₁ χ₂ = ∑ k ∈ Finset.range (N + 1), (χ₁ * χ₂) ^ k := by rfl

theorem giantGravitonInfinity_eq_reversed (N : ℕ) (χ₁ χ₂ : ℝ) :
    giantGravitonInfinity N χ₁ χ₂ = ∑ n ∈ Finset.range (N + 1), (χ₁ * χ₂) ^ (N - n) := by
  rw [giantGravitonInfinity, ← Finset.sum_range_reflect (fun k ↦ (χ₁ * χ₂) ^ k) (N + 1)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1

theorem giantGravitonInfinity_eq_div {N : ℕ} {χ₁ χ₂ : ℝ} (hχ : χ₁ * χ₂ ≠ 1) :
    giantGravitonInfinity N χ₁ χ₂ = ((χ₁ * χ₂) ^ (N + 1) - 1) / (χ₁ * χ₂ - 1) := by
  rw [giantGravitonInfinity]
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hχ) (geom_sum_mul (χ₁ * χ₂) (N + 1))

theorem giantGravitonInfinity_selfDual (N : ℕ) :
    giantGravitonInfinity N 1 1 = (N + 1 : ℝ) := by
  simp [giantGravitonInfinity]

theorem giantGravitonInfinity_crossing (N : ℕ) {χ₁ χ₂ : ℝ} (hχ₁ : χ₁ ≠ 0) (hχ₂ : χ₂ ≠ 0) :
    giantGravitonInfinity N χ₁ χ₂ =
      (χ₁ * χ₂) ^ N * giantGravitonInfinity N χ₁⁻¹ χ₂⁻¹ := by
  rw [giantGravitonInfinity, giantGravitonInfinity_eq_reversed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← mul_inv, inv_pow, ← pow_sub₀ _ (mul_ne_zero hχ₁ hχ₂) (Nat.sub_le N k),
    Nat.sub_sub_self hk_le]

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun y : ℝ ↦ ∑ i ∈ s, f i y) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convergence of the finite-$N$ tree-level giant graviton correlator $\mathrm{GG}^{(0)}
(\sigma(y) u, \sigma(y) v)$ along the R-symmetry self-dual line $y \to \infty$ ($\sigma(y) \to 0$)
to $\mathrm{GG}^{(0)}|_{y \to \infty}(\chi_1, \chi_2) = \sum_{n=0}^N (\chi_1 \chi_2)^{N-n}$. -/
theorem giantGravitonTree_tendsto_y_atTop (N : ℕ) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    let u := (4 * r₁ / (1 + r₁) ^ 2) * (4 * r₂ / (1 + r₂) ^ 2)
    let v := ((1 - r₁) ^ 2 / (1 + r₁) ^ 2) * ((1 - r₂) ^ 2 / (1 + r₂) ^ 2)
    Tendsto (fun y : ℝ ↦ giantGravitonTree N (sigmaOfY y * u) (sigmaOfY y * v))
      atTop (𝓝 (giantGravitonInfinity N (chiOfRho r₁) (chiOfRho r₂))) := by
  intro u v
  have hσ_tend : Tendsto sigmaOfY atTop (𝓝 0) := by
    have hden : Tendsto (fun y : ℝ ↦ y ^ 2 + 1 / 4) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_add tendsto_const_nhds
    exact (tendsto_inv_atTop_zero.comp hden).congr fun y ↦ by dsimp; rw [sigmaOfY_def, add_comm]
  have h1r₁ : 1 + r₁ ≠ 0 := by linarith [hr₁.1]
  have h1r₂ : 1 + r₂ ≠ 0 := by linarith [hr₂.1]
  have hm₁ : 1 - r₁ ≠ 0 := by linarith [hr₁.2]
  have hm₂ : 1 - r₂ ≠ 0 := by linarith [hr₂.2]
  have hu_pos : 0 < u := mul_pos (div_pos (by linarith [hr₁.1]) (pow_pos (by linarith [hr₁.1]) 2))
    (div_pos (by linarith [hr₂.1]) (pow_pos (by linarith [hr₂.1]) 2))
  have hv_pos : 0 < v :=
    mul_pos (div_pos (pow_pos (by linarith [hr₁.2]) 2) (pow_pos (by linarith [hr₁.1]) 2))
      (div_pos (pow_pos (by linarith [hr₂.2]) 2) (pow_pos (by linarith [hr₂.1]) 2))
  have huv : u / v = chiOfRho r₁ * chiOfRho r₂ := by
    dsimp [u, v]; rw [chiOfRho_apply, chiOfRho_apply]; field_simp [h1r₁, h1r₂, hm₁, hm₂]
  have hsum_eq : ∀ᶠ y : ℝ in atTop,
      giantGravitonTree N (sigmaOfY y * u) (sigmaOfY y * v) =
        ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N - n + 1),
          giantGravitonCoeff N n m * sigmaOfY y ^ m * (chiOfRho r₁ * chiOfRho r₂) ^ (N - n) *
            v ^ m := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [giantGravitonTree_def]
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    have hnm : n + m ≤ N := by
      simp only [Finset.mem_range] at hn hm; omega
    have hσy := (sigmaOfY_pos y).ne'
    rw [← zpow_natCast (sigmaOfY y * u) (N - n),
      mul_zpow (sigmaOfY y) u ((N - n : ℕ) : ℤ),
      mul_zpow (sigmaOfY y) v ((n + m : ℤ) - N)]
    have hσ_mul : sigmaOfY y ^ ((N - n : ℕ) : ℤ) * sigmaOfY y ^ ((n + m : ℤ) - N) =
        sigmaOfY y ^ m := by
      rw [← zpow_add₀ hσy, show (((N - n : ℕ) : ℤ) + ((n + m : ℤ) - N)) = (m : ℤ) by omega,
        zpow_natCast]
    have hv_mul : u ^ ((N - n : ℕ) : ℤ) * v ^ ((n + m : ℤ) - N) =
        (u / v) ^ (N - n) * v ^ m := by
      have hexp : v ^ ((n + m : ℤ) - N) = (v ^ ((N - n : ℕ) : ℤ))⁻¹ * v ^ (m : ℤ) := by
        rw [← zpow_neg, ← zpow_add₀ hv_pos.ne']; congr 1; omega
      rw [hexp, ← mul_assoc, ← div_eq_mul_inv, ← div_zpow u v _, zpow_natCast, zpow_natCast]
    calc giantGravitonCoeff N n m *
          (sigmaOfY y ^ ((N - n : ℕ) : ℤ) * u ^ ((N - n : ℕ) : ℤ)) *
          (sigmaOfY y ^ ((n + m : ℤ) - N) * v ^ ((n + m : ℤ) - N))
        = giantGravitonCoeff N n m *
            (sigmaOfY y ^ ((N - n : ℕ) : ℤ) * sigmaOfY y ^ ((n + m : ℤ) - N)) *
            (u ^ ((N - n : ℕ) : ℤ) * v ^ ((n + m : ℤ) - N)) := by ring
      _ = giantGravitonCoeff N n m * sigmaOfY y ^ m * ((u / v) ^ (N - n) * v ^ m) := by
          rw [hσ_mul, hv_mul]
      _ = giantGravitonCoeff N n m * sigmaOfY y ^ m * (chiOfRho r₁ * chiOfRho r₂) ^ (N - n) *
            v ^ m := by
          rw [huv]; ring
  have ht_lim : Tendsto (fun y : ℝ ↦
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N - n + 1),
        giantGravitonCoeff N n m * sigmaOfY y ^ m * (chiOfRho r₁ * chiOfRho r₂) ^ (N - n) *
          v ^ m) atTop (𝓝 (giantGravitonInfinity N (chiOfRho r₁) (chiOfRho r₂))) := by
    rw [giantGravitonInfinity_eq_reversed]
    refine tendsto_finset_sum_atTop _ fun n hn ↦ ?_
    have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hinner : Tendsto (fun y : ℝ ↦ ∑ m ∈ Finset.range (N - n + 1),
        giantGravitonCoeff N n m * sigmaOfY y ^ m * (chiOfRho r₁ * chiOfRho r₂) ^ (N - n) * v ^ m)
        atTop (𝓝 (∑ m ∈ Finset.range (N - n + 1),
          if m = 0 then (chiOfRho r₁ * chiOfRho r₂) ^ (N - n) else 0)) := by
      refine tendsto_finset_sum_atTop _ fun m _ ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [giantGravitonCoeff_n_zero hn_le]
      · simp only [hm0, ↓reduceIte]
        have hp : Tendsto (fun y : ℝ ↦ sigmaOfY y ^ m) atTop (𝓝 0) := by
          simpa [zero_pow hm0] using hσ_tend.pow m
        simpa using ((tendsto_const_nhds.mul hp).mul tendsto_const_nhds).mul tendsto_const_nhds
    refine hinner.trans_eq ?_
    rw [Finset.sum_ite_eq']; simp
  exact ht_lim.congr' (hsum_eq.mono fun _ h ↦ h.symm)

private noncomputable def ggInfLayerWeight (k : ℕ) (q : ℕ × ℕ) : ℝ :=
  coherentSelfDualWeight (k : ℝ) q.1 * coherentSelfDualWeight (k : ℝ) q.2

private noncomputable def ggInfLayerPoint (k : ℕ) (q : ℕ × ℕ) : R2 :=
  vec2 ((k : ℝ) + q.1) ((k : ℝ) + q.2)

private lemma ggInfLayerWeight_nonneg (k : ℕ) (q : ℕ × ℕ) : 0 ≤ ggInfLayerWeight k q :=
  mul_nonneg (coherentSelfDualWeight_nonneg (Nat.cast_nonneg _) _)
    (coherentSelfDualWeight_nonneg (Nat.cast_nonneg _) _)

private noncomputable def ggInfLayerMeasure (k : ℕ) : Measure R2 :=
  Measure.sum fun q : ℕ × ℕ ↦
    ENNReal.ofReal (ggInfLayerWeight k q) • Measure.dirac (ggInfLayerPoint k q)

private noncomputable def ggInfBaseMeasure (N : ℕ) : Measure R2 :=
  Measure.sum fun k : Fin (N + 1) ↦ ENNReal.ofReal ((N + 1 : ℝ)⁻¹) • ggInfLayerMeasure k

private lemma isProbabilityMeasure_ggInfLayerMeasure (k : ℕ) :
    IsProbabilityMeasure (ggInfLayerMeasure k) := by
  constructor
  rw [ggInfLayerMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  have hprod : ∀ q : ℕ × ℕ,
      ENNReal.ofReal (ggInfLayerWeight k q) =
        ENNReal.ofReal (coherentSelfDualWeight (k : ℝ) q.1) *
          ENNReal.ofReal (coherentSelfDualWeight (k : ℝ) q.2) := fun q ↦ by
    dsimp [ggInfLayerWeight]
    exact ENNReal.ofReal_mul (coherentSelfDualWeight_nonneg (Nat.cast_nonneg _) _)
  simp_rw [hprod]
  rw [tsum_prod']
  have h1 : (∑' j : ℕ, ENNReal.ofReal (coherentSelfDualWeight (k : ℝ) j)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (coherentSelfDualWeight_nonneg (Nat.cast_nonneg _))
      (hasSum_coherentSelfDualWeight _).summable, (hasSum_coherentSelfDualWeight _).tsum_eq,
      ENNReal.ofReal_one]
  simp_rw [ENNReal.tsum_mul_left, h1, mul_one, h1]

private lemma isProbabilityMeasure_ggInfBaseMeasure (N : ℕ) :
    IsProbabilityMeasure (ggInfBaseMeasure N) := by
  have : ∀ k, IsProbabilityMeasure (ggInfLayerMeasure k) := isProbabilityMeasure_ggInfLayerMeasure
  constructor
  rw [ggInfBaseMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_succ,
    mul_inv_cancel₀ (by positivity : (N : ℝ) + 1 ≠ 0), ENNReal.ofReal_one]

private lemma coherentSelfDualWeight_zero_zero : coherentSelfDualWeight 0 0 = 1 := by
  rw [coherentSelfDualWeight_apply, coherentRadialCoeff_zero_right, zero_add, Nat.cast_zero,
    Real.rpow_zero, Real.rpow_zero, mul_one]

private lemma hasSum_prod_nonneg {f g : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hg_nn : ∀ n, 0 ≤ g n)
    {sf sg : ℝ} (hf : HasSum f sf) (hg : HasSum g sg) :
    HasSum (fun p : ℕ × ℕ ↦ f p.1 * g p.2) (sf * sg) := by
  refine hf.mul hg ((summable_prod_of_nonneg fun p ↦ mul_nonneg (hf_nn p.1) (hg_nn p.2)).mpr
    ⟨fun a ↦ hg.summable.mul_left (f a), ?_⟩)
  simp_rw [tsum_mul_left]
  exact hf.summable.mul_right _

private lemma ggInfLayer_summable_radial (k : ℕ) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    Summable fun q : ℕ × ℕ ↦
      (coherentRadialCoeff (k : ℝ) q.1 * r₁ ^ ((k : ℝ) + q.1)) *
        (coherentRadialCoeff (k : ℝ) q.2 * r₂ ^ ((k : ℝ) + q.2)) :=
  (hasSum_prod_nonneg
    (fun j ↦ mul_nonneg (coherentRadialCoeff_nonneg (Nat.cast_nonneg _) j)
      (Real.rpow_nonneg hr₁.1.le _))
    (fun j ↦ mul_nonneg (coherentRadialCoeff_nonneg (Nat.cast_nonneg _) j)
      (Real.rpow_nonneg hr₂.1.le _))
    (hasSum_coherentRadialCoeff (k : ℝ) hr₁) (hasSum_coherentRadialCoeff (k : ℝ) hr₂)).summable

private lemma ggInfLayer_integrable_radial (k : ℕ) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    Integrable (fun h : R2 ↦ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))
      (ggInfLayerMeasure k) := by
  rw [ggInfLayerMeasure]
  refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ?_
  have hterm_eq (q : ℕ × ℕ) :
      (ENNReal.ofReal (ggInfLayerWeight k q)).toReal *
        ‖(r₁ / rhoStar) ^ (ggInfLayerPoint k q 0) * (r₂ / rhoStar) ^ (ggInfLayerPoint k q 1)‖ =
      (coherentRadialCoeff (k : ℝ) q.1 * r₁ ^ ((k : ℝ) + q.1)) *
        (coherentRadialCoeff (k : ℝ) q.2 * r₂ ^ ((k : ℝ) + q.2)) := by
    rw [ENNReal.toReal_ofReal (ggInfLayerWeight_nonneg k q), Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (div_pos hr₁.1 rhoStar_pos).le _)
        (Real.rpow_nonneg (div_pos hr₂.1 rhoStar_pos).le _))]
    dsimp [ggInfLayerWeight, ggInfLayerPoint]; simp only [vec2_zero, vec2_one]
    have hcancel (j : ℕ) {r : ℝ} (hr : 0 < r) :
        coherentSelfDualWeight (k : ℝ) j * (r / rhoStar) ^ ((k : ℝ) + j) =
          coherentRadialCoeff (k : ℝ) j * r ^ ((k : ℝ) + j) := by
      rw [coherentSelfDualWeight_apply, mul_assoc,
        ← Real.mul_rpow rhoStar_pos.le (div_pos hr rhoStar_pos).le,
        mul_div_cancel₀ _ rhoStar_ne_zero]
    rw [mul_mul_mul_comm, hcancel q.1 hr₁.1, hcancel q.2 hr₂.1]
  simp_rw [hterm_eq]
  exact ggInfLayer_summable_radial k hr₁ hr₂

private lemma ggInfBaseMeasure_integrable_radial (N : ℕ) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    Integrable (fun h : R2 ↦ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))
      (ggInfBaseMeasure N) := by
  rw [ggInfBaseMeasure]
  exact MeasureTheory.integrable_sum_measure
    (fun k ↦ (ggInfLayer_integrable_radial k hr₁ hr₂).smul_measure ENNReal.ofReal_ne_top)
    (hasSum_fintype _).summable

private lemma ggInfLayerMeasure_integral_eq (k : ℕ) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    (∫ h : R2, (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) ∂(ggInfLayerMeasure k)) =
      (chiOfRho r₁ * chiOfRho r₂) ^ k := by
  rw [ggInfLayerMeasure, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  have hterm (q : ℕ × ℕ) :
      (ENNReal.ofReal (ggInfLayerWeight k q)).toReal •
        ((r₁ / rhoStar) ^ (ggInfLayerPoint k q 0) * (r₂ / rhoStar) ^ (ggInfLayerPoint k q 1)) =
      (coherentRadialCoeff (k : ℝ) q.1 * r₁ ^ ((k : ℝ) + q.1)) *
        (coherentRadialCoeff (k : ℝ) q.2 * r₂ ^ ((k : ℝ) + q.2)) := by
    rw [ENNReal.toReal_ofReal (ggInfLayerWeight_nonneg k q), smul_eq_mul]
    dsimp [ggInfLayerWeight, ggInfLayerPoint]; simp only [vec2_zero, vec2_one]
    have hcancel (j : ℕ) {r : ℝ} (hr : 0 < r) :
        coherentSelfDualWeight (k : ℝ) j * (r / rhoStar) ^ ((k : ℝ) + j) =
          coherentRadialCoeff (k : ℝ) j * r ^ ((k : ℝ) + j) := by
      rw [coherentSelfDualWeight_apply, mul_assoc,
        ← Real.mul_rpow rhoStar_pos.le (div_pos hr rhoStar_pos).le,
        mul_div_cancel₀ _ rhoStar_ne_zero]
    rw [mul_mul_mul_comm, hcancel q.1 hr₁.1, hcancel q.2 hr₂.1]
  simp_rw [hterm]
  have hm := hasSum_prod_nonneg
    (fun j ↦ mul_nonneg (coherentRadialCoeff_nonneg (Nat.cast_nonneg _) j)
      (Real.rpow_nonneg hr₁.1.le _))
    (fun j ↦ mul_nonneg (coherentRadialCoeff_nonneg (Nat.cast_nonneg _) j)
      (Real.rpow_nonneg hr₂.1.le _))
    (hasSum_coherentRadialCoeff (k : ℝ) hr₁) (hasSum_coherentRadialCoeff (k : ℝ) hr₂)
  rw [hm.tsum_eq, Real.rpow_natCast, Real.rpow_natCast, mul_pow]

private lemma ggInfBaseMeasure_integral_eq (N : ℕ) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    (∫ h : R2, (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) ∂(ggInfBaseMeasure N)) =
      (N + 1 : ℝ)⁻¹ * giantGravitonInfinity N (chiOfRho r₁) (chiOfRho r₂) := by
  have hint := ggInfBaseMeasure_integrable_radial N hr₁ hr₂
  rw [ggInfBaseMeasure] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  have hterm (k : Fin (N + 1)) :
      (∫ h : R2, (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1)
        ∂(ENNReal.ofReal ((N + 1 : ℝ)⁻¹) • ggInfLayerMeasure k)) =
      (N + 1 : ℝ)⁻¹ * (chiOfRho r₁ * chiOfRho r₂) ^ (k : ℕ) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      ggInfLayerMeasure_integral_eq k hr₁ hr₂]
  simp_rw [hterm, ← Finset.mul_sum, giantGravitonInfinity, ← Fin.sum_univ_eq_sum_range]

/-- Genuine `CrossingCorrelator (N : ℝ)` witness for the finite-$N$ $y \to \infty$ maximal giant
graviton correlator $\mathrm{GG}^{(0)}|_{y \to \infty}$ for all $N \ge 1$. -/
noncomputable def giantGravitonInfinityCrossingCorrelator (N : ℕ) (hN : 1 ≤ N) :
    CrossingCorrelator (N : ℝ) where
  dim_pos := Nat.cast_pos.mpr hN
  baseMeasure := ⟨ggInfBaseMeasure N, isProbabilityMeasure_ggInfBaseMeasure N⟩
  support_nonneg := by
    change ggInfBaseMeasure N NonnegQuadrantᶜ = 0
    rw [ggInfBaseMeasure, Measure.sum_apply _ measurableSet_nonnegQuadrant.compl]
    have h0 (k : Fin (N + 1)) :
        (ENNReal.ofReal ((N + 1 : ℝ)⁻¹) • ggInfLayerMeasure k) NonnegQuadrantᶜ = 0 := by
      rw [smul_apply, smul_eq_mul, ggInfLayerMeasure,
        Measure.sum_apply _ measurableSet_nonnegQuadrant.compl]
      have hq (q : ℕ × ℕ) :
          (ENNReal.ofReal (ggInfLayerWeight k q) • Measure.dirac (ggInfLayerPoint k q))
            NonnegQuadrantᶜ = 0 := by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_nonnegQuadrant.compl]
        have hmem : ggInfLayerPoint k q ∈ NonnegQuadrant := by
          rw [mem_nonnegQuadrant_iff]; dsimp [ggInfLayerPoint]
          simp only [Fin.isValue, vec2_zero, vec2_one]; constructor <;> positivity
        simp [hmem]
      simp [hq]
    simp [h0]
  unnormSelfDual := (N + 1 : ℝ)
  unnormSelfDual_pos := by positivity
  identity_lower := by
    have : IsProbabilityMeasure (ggInfBaseMeasure N) := isProbabilityMeasure_ggInfBaseMeasure N
    change 1 ≤ (N + 1 : ℝ) * (ggInfBaseMeasure N).real {0}
    rw [measureReal_def]
    have hge : ENNReal.ofReal ((N + 1 : ℝ)⁻¹) ≤ ggInfBaseMeasure N {0} := by
      rw [ggInfBaseMeasure, Measure.sum_apply _ (measurableSet_singleton 0)]
      refine le_trans ?_ (le_tsum _ (0 : Fin (N + 1)))
      rw [smul_apply, smul_eq_mul, ggInfLayerMeasure,
        Measure.sum_apply _ (measurableSet_singleton 0), Fin.coe_ofNat_eq_mod, Nat.zero_mod]
      have hp0 : ggInfLayerPoint 0 (0, 0) = 0 := by simp [ggInfLayerPoint]
      have hw0 : ggInfLayerWeight 0 (0, 0) = 1 := by
        simp [ggInfLayerWeight, coherentSelfDualWeight_zero_zero]
      have h00 : ENNReal.ofReal ((N + 1 : ℝ)⁻¹) = ENNReal.ofReal ((N + 1 : ℝ)⁻¹) *
          ((ENNReal.ofReal (ggInfLayerWeight 0 (0, 0)) •
            Measure.dirac (ggInfLayerPoint 0 (0, 0))) {0}) := by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 0),
          hp0, Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, mul_one, hw0,
          ENNReal.ofReal_one, mul_one]
      have hts := le_tsum (fun q : ℕ × ℕ ↦
        (ENNReal.ofReal (ggInfLayerWeight 0 q) • Measure.dirac (ggInfLayerPoint 0 q)) {0})
        ((0, 0) : ℕ × ℕ)
      exact h00.trans_le (mul_le_mul_right hts _)
    have htoReal : (N + 1 : ℝ)⁻¹ ≤ (ggInfBaseMeasure N {0}).toReal := by
      rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (N + 1 : ℝ)⁻¹)]
      exact ENNReal.toReal_mono (measure_ne_top (ggInfBaseMeasure N) {0}) hge
    calc 1 = (N + 1 : ℝ) * (N + 1 : ℝ)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ (N + 1 : ℝ) * (ggInfBaseMeasure N {0}).toReal :=
          mul_le_mul_of_nonneg_left htoReal (by positivity)
  chiral_symm := by
    classical
    change (ggInfBaseMeasure N).map chiralSwap = ggInfBaseMeasure N
    have hlayer (k : ℕ) : (ggInfLayerMeasure k).map chiralSwap = ggInfLayerMeasure k := by
      ext s hs
      rw [Measure.map_apply measurable_chiralSwap hs, ggInfLayerMeasure,
        Measure.sum_apply _ (hs.preimage measurable_chiralSwap), Measure.sum_apply _ hs,
        ← (Equiv.prodComm ℕ ℕ).tsum_eq]
      refine tsum_congr fun q ↦ ?_
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (hs.preimage measurable_chiralSwap),
        Measure.dirac_apply' _ hs]
      have hp : chiralSwap (ggInfLayerPoint k ((Equiv.prodComm ℕ ℕ) q)) = ggInfLayerPoint k q := by
        simp [ggInfLayerPoint, chiralSwap_vec2]
      have hw : ggInfLayerWeight k ((Equiv.prodComm ℕ ℕ) q) = ggInfLayerWeight k q := by
        dsimp [ggInfLayerWeight]; ring
      rw [hw]; congr 1
      simp only [Set.indicator_apply, Set.mem_preimage, hp, Pi.one_apply]
    ext s hs
    rw [Measure.map_apply measurable_chiralSwap hs, ggInfBaseMeasure,
      Measure.sum_apply _ (hs.preimage measurable_chiralSwap), Measure.sum_apply _ hs]
    refine tsum_congr fun k ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    rw [← Measure.map_apply measurable_chiralSwap hs, hlayer k]
  integrable_radial := fun r₁ hr₁ r₂ hr₂ ↦ ggInfBaseMeasure_integrable_radial N hr₁ hr₂
  crossing := fun r₁ hr₁ r₂ hr₂ ↦ by
    change (∫ h : R2, (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) ∂(ggInfBaseMeasure N)) =
      (chiOfRho r₁ * chiOfRho r₂) ^ (N : ℝ) *
        (∫ h : R2, (rhoHat r₁ / rhoStar) ^ (h 0) * (rhoHat r₂ / rhoStar) ^ (h 1)
          ∂(ggInfBaseMeasure N))
    rw [ggInfBaseMeasure_integral_eq N hr₁ hr₂,
      ggInfBaseMeasure_integral_eq N (rhoHat_mem_Ioo hr₁) (rhoHat_mem_Ioo hr₂),
      chiOfRho_rhoHat hr₁, chiOfRho_rhoHat hr₂, Real.rpow_natCast, mul_left_comm,
      ← giantGravitonInfinity_crossing N (chiOfRho_pos hr₁).ne' (chiOfRho_pos hr₂).ne']

theorem giantGravitonInfinityCrossingCorrelator_evalRho (N : ℕ) (hN : 1 ≤ N)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    (giantGravitonInfinityCrossingCorrelator N hN).evalRho r₁ r₂ =
      (N + 1 : ℝ)⁻¹ * giantGravitonInfinity N (chiOfRho r₁) (chiOfRho r₂) := by
  rw [CrossingCorrelator.evalRho_def]
  dsimp only [giantGravitonInfinityCrossingCorrelator]
  exact ggInfBaseMeasure_integral_eq N hr₁ hr₂

theorem giantGravitonInfinityCrossingCorrelator_evalX (N : ℕ) (hN : 1 ≤ N) (x : R2) :
    (giantGravitonInfinityCrossingCorrelator N hN).evalX x =
      (N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), Real.exp (k * (x 0 + x 1)) := by
  rw [CrossingCorrelator.evalX_def,
    giantGravitonInfinityCrossingCorrelator_evalRho N hN (rhoOfX_mem_Ioo _) (rhoOfX_mem_Ioo _),
    giantGravitonInfinity, chiOfRho_rhoOfX, chiOfRho_rhoOfX]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Real.exp_add, ← Real.exp_nat_mul]

/-- Heavying sequence $\{(\mathrm{GG}^{(0)}|_{y \to \infty}, N)\}_{N \ge 1}$ of maximal giant
graviton correlators indexed by $n \mapsto N = n + 1$. -/
@[expose] noncomputable def giantGravitonHeavying : HeavyingSequence where
  dim n := ((n + 1 : ℕ) : ℝ)
  dim_mono := fun _ _ h ↦ Nat.cast_le.mpr (Nat.succ_le_succ h)
  dim_tendsto := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  corr n := giantGravitonInfinityCrossingCorrelator (n + 1) (by omega)

theorem giantGravitonHeavying_dim (n : ℕ) :
    giantGravitonHeavying.dim n = ((n + 1 : ℕ) : ℝ) := rfl

theorem giantGravitonHeavying_corr (n : ℕ) :
    giantGravitonHeavying.corr n = giantGravitonInfinityCrossingCorrelator (n + 1) (by omega) := rfl

private lemma giantGravitonHeavying_corr_evalX (n : ℕ) (x : R2) :
    (giantGravitonHeavying.corr n).evalX x =
      ((n + 1 : ℕ) + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 2), Real.exp (k * (x 0 + x 1)) := by
  change (giantGravitonInfinityCrossingCorrelator (n + 1) (by omega)).evalX x = _
  rw [giantGravitonInfinityCrossingCorrelator_evalX]

private lemma giantGravitonHeavying_corr_dynFreeEnergy (n : ℕ) (x : R2) :
    (giantGravitonHeavying.corr n).dynFreeEnergy x =
      ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log ((giantGravitonHeavying.corr n).evalX x) := by
  rw [CrossingCorrelator.dynFreeEnergy_def]; congr 1

/-! ### 2. Torus convergence, weak convergence to $\nu^{(\mathrm{GG})}$, and rate function -/

private lemma hasSum_coherentRadialCoeff_complex (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ (coherentRadialCoeff (k : ℝ) j : ℂ) * z ^ (k + j))
      (chiOfRhoComplex z ^ k) := by
  set p : ℂ := ((2 * (k : ℝ) : ℝ) : ℂ)
  set f : ℂ → ℂ := fun w ↦ (1 - w) ^ (-p)
  have hmem : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ∈ Complex.slitPlane := fun w hw ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by
      have h1 : ‖w‖ < 1 := by simpa using hw
      have h2 : w.re ≤ ‖w‖ := (le_abs_self w.re).trans (Complex.abs_re_le_norm w)
      simp only [Complex.sub_re, Complex.one_re]; linarith))
  have hdiff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun w hw ↦
    (((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id' w)).cpow_const
      (hmem w hw)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ (j : ℕ) {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 →
      iteratedDeriv j f w = (ascPochhammer ℂ j).eval p * (1 - w) ^ (-(p + (j : ℂ))) := by
    intro j; induction j with
    | zero => intro w _; simp [f, ascPochhammer_zero]
    | succ j ih =>
      intro w hw; rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j f =ᶠ[𝓝 w] fun u ↦
          (ascPochhammer ℂ j).eval p * (1 - u) ^ (-(p + (j : ℂ))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu; exact ih hu
      have hd_sub : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1 : ℂ) w :=
        ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id' w)).congr_deriv (by ring)
      have hd_pow := (hd_sub.cpow_const (hmem w hw) (c := -(p + (j : ℂ)))).const_mul
        ((ascPochhammer ℂ j).eval p)
      rw [hev.deriv_eq, hd_pow.deriv, ascPochhammer_succ_eval, Nat.cast_succ,
        show -(p + (j : ℂ)) - 1 = -(p + ((j : ℂ) + 1)) by ring]
      ring
  have hpoch (x : ℝ) (j : ℕ) :
      (ascPochhammer ℂ j).eval (x : ℂ) = (((ascPochhammer ℝ j).eval x : ℝ) : ℂ) := by
    induction j with
    | zero => simp [ascPochhammer_zero]
    | succ j ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; rfl
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have htay := Complex.hasSum_taylorSeries_on_ball hdiff hz_ball
  have hterm : ∀ j : ℕ, ((j.factorial : ℂ)⁻¹ • (z - 0) ^ j • iteratedDeriv j f 0) =
      (((ascPochhammer ℝ j).eval (2 * (k : ℝ)) / (j.factorial : ℝ) : ℝ) : ℂ) * z ^ j := by
    intro j
    rw [hderiv j (Metric.mem_ball_self one_pos), sub_zero, sub_zero, Complex.one_cpow, mul_one,
      hpoch, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  have hsum1 : HasSum (fun j : ℕ ↦
      (((ascPochhammer ℝ j).eval (2 * (k : ℝ)) / (j.factorial : ℝ) : ℝ) : ℂ) * z ^ j)
      ((1 - z) ^ (-p)) := htay.congr_fun fun j ↦ (hterm j).symm
  have hpow : (1 - z) ^ (-p) = ((1 - z) ^ (2 * k))⁻¹ := by
    dsimp [p]; rw [Complex.cpow_neg, show ((2 * (k : ℝ) : ℝ) : ℂ) = ((2 * k : ℕ) : ℂ) by
      push_cast; rfl, Complex.cpow_natCast]
  have hmul := hsum1.mul_left ((4 : ℂ) ^ k * z ^ k)
  rw [hpow] at hmul
  have hchi : (4 : ℂ) ^ k * z ^ k * ((1 - z) ^ (2 * k))⁻¹ = chiOfRhoComplex z ^ k := by
    rw [chiOfRhoComplex_apply, div_pow, mul_pow, pow_mul, div_eq_mul_inv]
  rw [hchi] at hmul
  refine hmul.congr_fun fun j ↦ ?_
  rw [coherentRadialCoeff_apply, Real.rpow_natCast]; push_cast; rw [pow_add]; ring

private lemma ggInfLayerMeasure_charFun (N k : ℕ) (t : R2) :
    (∫ h : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪t, h⟫_ℝ / (N : ℝ)))
        ∂(ggInfLayerMeasure k)) =
      (chiOfRhoComplex (torusPt (t 0) N) * chiOfRhoComplex (torusPt (t 1) N)) ^ k := by
  set z₀ := torusPt (t 0) N
  set z₁ := torusPt (t 1) N
  have hz_norm (a : ℝ) : ‖torusPt a N‖ < 1 := by
    rw [torusPt_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg rhoStar_pos.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact rhoStar_lt_one
  have hsum_j (a : ℝ) : Summable (fun j : ℕ ↦
      ‖(coherentRadialCoeff (k : ℝ) j : ℂ) * (torusPt a N) ^ (k + j)‖) := by
    refine (hasSum_coherentRadialCoeff (k : ℝ) rhoStar_mem_Ioo).summable.congr fun j ↦ ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (coherentRadialCoeff_nonneg (Nat.cast_nonneg _) _),
      torusPt_def, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg rhoStar_pos.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, ← Nat.cast_add, Real.rpow_natCast]
  rw [ggInfLayerMeasure, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  have hterm (q : ℕ × ℕ) :
      (ENNReal.ofReal (ggInfLayerWeight k q)).toReal •
        Complex.exp (Complex.I * (2 * Real.pi * ⟪t, ggInfLayerPoint k q⟫_ℝ / (N : ℝ))) =
      ((coherentRadialCoeff (k : ℝ) q.1 : ℂ) * z₀ ^ (k + q.1)) *
        ((coherentRadialCoeff (k : ℝ) q.2 : ℂ) * z₁ ^ (k + q.2)) := by
    rw [ENNReal.toReal_ofReal (ggInfLayerWeight_nonneg k q), Algebra.smul_def,
      Complex.coe_algebraMap]
    dsimp [ggInfLayerWeight, ggInfLayerPoint]
    rw [r2_inner_eq]; simp only [vec2_zero, vec2_one]
    have hsplit (j : ℕ) (a : ℝ) :
        ((coherentSelfDualWeight (k : ℝ) j : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * (a * ((k : ℝ) + j)) / (N : ℝ) : ℝ) : ℂ)) =
        ((coherentRadialCoeff (k : ℝ) j : ℂ) * (torusPt a N) ^ (k + j)) := by
      rw [coherentSelfDualWeight_apply, torusPt_def, mul_pow, ← Complex.exp_nat_mul]
      have hr : ((rhoStar ^ ((k : ℝ) + (j : ℝ)) : ℝ) : ℂ) = (rhoStar : ℂ) ^ (k + j) := by
        rw [← Nat.cast_add, Real.rpow_natCast]; norm_cast
      have harg : ((k + j : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi * a / (N : ℝ) : ℝ) : ℂ)) =
          Complex.I * ((2 * Real.pi * (a * ((k : ℝ) + (j : ℝ))) / (N : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [← harg]; push_cast; rw [← hr]; ring
    push_cast
    rw [show Complex.I * (2 * (Real.pi : ℂ) *
        ((t 0 : ℂ) * ((k : ℂ) + (q.1 : ℂ)) + (t 1 : ℂ) * ((k : ℂ) + (q.2 : ℂ))) / (N : ℂ)) =
      Complex.I * ((2 * Real.pi * (t 0 * ((k : ℝ) + q.1)) / (N : ℝ) : ℝ) : ℂ) +
      Complex.I * ((2 * Real.pi * (t 1 * ((k : ℝ) + q.2)) / (N : ℝ) : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_add]
    rw [mul_mul_mul_comm, hsplit q.1 (t 0), hsplit q.2 (t 1)]
  simp_rw [hterm]
  have hsum_q : Summable (fun q : ℕ × ℕ ↦
      ((coherentRadialCoeff (k : ℝ) q.1 : ℂ) * z₀ ^ (k + q.1)) *
       ((coherentRadialCoeff (k : ℝ) q.2 : ℂ) * z₁ ^ (k + q.2))) :=
    summable_mul_of_summable_norm (hsum_j (t 0)) (hsum_j (t 1))
  have hm := (hasSum_coherentRadialCoeff_complex k (hz_norm (t 0))).mul
    (hasSum_coherentRadialCoeff_complex k (hz_norm (t 1))) hsum_q
  rw [hm.tsum_eq, mul_pow]

theorem giantGravitonInfinity_charFunRescaled (N : ℕ) (hN : 1 ≤ N) (t : R2) :
    (giantGravitonInfinityCrossingCorrelator N hN).charFunRescaled t =
      ((N + 1 : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        (chiOfRhoComplex
            ((rhoStar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t 0 / N : ℝ) : ℂ))) *
          chiOfRhoComplex
            ((rhoStar : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t 1 / N : ℝ) : ℂ)))) ^
          k := by
  have : IsProbabilityMeasure (ggInfBaseMeasure N) := isProbabilityMeasure_ggInfBaseMeasure N
  rw [CrossingCorrelator.charFunRescaled_eq_integral_baseMeasure]
  dsimp only [giantGravitonInfinityCrossingCorrelator]
  set f : R2 → ℂ := fun h ↦ Complex.exp (Complex.I * (2 * Real.pi * ⟪t, h⟫_ℝ / (N : ℝ)))
  have hf_int_base : Integrable f (ggInfBaseMeasure N) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous f).aestronglyMeasurable
      (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only [f]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, mul_comm, Complex.norm_exp_ofReal_mul_I]
  change ∫ h : R2, f h ∂(ggInfBaseMeasure N) = _
  rw [ggInfBaseMeasure] at hf_int_base ⊢
  rw [integral_sum_measure hf_int_base, tsum_fintype]
  have houter (k : Fin (N + 1)) :
      (∫ h : R2, f h ∂(ENNReal.ofReal ((N + 1 : ℝ)⁻¹) • ggInfLayerMeasure k)) =
      ((N + 1 : ℂ)⁻¹) *
        (chiOfRhoComplex (torusPt (t 0) N) * chiOfRhoComplex (torusPt (t 1) N)) ^ (k : ℕ) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Algebra.smul_def,
      Complex.coe_algebraMap]
    dsimp only [f]
    rw [ggInfLayerMeasure_charFun N (k : ℕ) t]
    push_cast; rfl
  simp_rw [houter, ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, torusPt_def]

/-- Pointwise characteristic-function convergence along `giantGravitonHeavying` to
$\phi^{(\mathrm{GG})}$. -/
theorem giantGraviton_charFun_tendsto (t : R2) :
    Tendsto (fun n ↦ (giantGravitonHeavying.corr n).charFunRescaled t) atTop (𝓝 (phiGG t)) := by
  have heq : (fun n ↦ (giantGravitonHeavying.corr n).charFunRescaled t) = fun n ↦
      ((((n + 1 : ℕ) + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range ((n + 1) + 1),
        (chiOfRhoComplex (torusPt (t 0) (n + 1)) *
         chiOfRhoComplex (torusPt (t 1) (n + 1))) ^ k := by
    ext n
    change (giantGravitonInfinityCrossingCorrelator (n + 1) (by omega)).charFunRescaled t = _
    rw [giantGravitonInfinity_charFunRescaled]
    simp only [torusPt_def]; push_cast; rfl
  rw [heq]
  exact ((chi_torus_sum_tendsto t).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
    dsimp [Function.comp_apply]; push_cast; rfl

/-- Weak convergence $\nu_N \Rightarrow \nu^{(\mathrm{GG})}$ of the rescaled giant graviton OPE
measures to the uniform diagonal classical measure via Lévy's continuity theorem. -/
theorem giantGraviton_rescaledMeasure_tendsto :
    Tendsto (fun n ↦ (giantGravitonHeavying.corr n).rescaledMeasure) atTop (𝓝 nuGG) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]; intro u
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have ht := giantGraviton_charFun_tendsto ((2 * Real.pi)⁻¹ • u)
  rw [← charFunClassical_nuGG ((2 * Real.pi)⁻¹ • u), charFunClassical_eq_charFun, smul_smul,
    mul_inv_cancel₀ hpi, one_smul] at ht
  refine ht.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [CrossingCorrelator.charFunRescaled_eq_charFun, smul_smul, mul_inv_cancel₀ hpi, one_smul]

/-- Exact identification $\mathrm{supp}(\nu^{(\mathrm{GG})}) = \mathcal{D}^{\langle \mathcal{C}
\rangle}$ (`main.tex:1631`). -/
theorem support_nuGG_eq_fixedSetKleinFour :
    (nuGG : Measure R2).support = fixedSetKleinFour (Subgroup.zpowers KleinFour.chiral) := by
  rw [support_nuGG, fixedSetKleinFour_zpowers_chiral]
  ext p; constructor
  · rintro ⟨η, hη, rfl⟩; exact ⟨mem_classicalSquare_iff.mpr (by simp [hη]), by simp⟩
  · rintro ⟨hp, heq⟩
    exact ⟨p 0, (mem_classicalSquare_iff.mp hp).1, r2_ext_iff.mpr (by simp [heq])⟩

/-- The giant graviton classical measure $\nu^{(\mathrm{GG})}$ is Purely Type 1
(`main.tex:1631`). -/
theorem isPurelyClassicalMeasureOfType_nuGG : IsPurelyClassicalMeasureOfType nuGG .type1 := by
  rw [isPurelyClassicalMeasureOfType_iff, isClassicalMeasureOfType_iff]
  refine ⟨⟨isClassicalMeasure_nuGG, ?_⟩, fun s hs hst ↦ ?_⟩
  · rw [ClassicalMeasureType.subgroup_type1, ← support_nuGG_eq_fixedSetKleinFour]
    exact Measure.measure_compl_support
  · rw [isClassicalMeasureOfType_iff] at hst
    cases s
    · have hsupp_zero : vec2 0 0 ∈ (nuGG : Measure R2).support := by
        rw [support_nuGG]; exact ⟨0, Set.left_mem_Icc.mpr (Real.sqrt_nonneg 2), rfl⟩
      have hnot : vec2 0 0 ∉ fixedSetKleinFour ⊤ := by
        rw [fixedSetKleinFour_top, Set.mem_singleton_iff]
        intro h; have h0 := congrArg (fun p : R2 ↦ p 0) h
        simp only [vec2_zero] at h0; linarith [Real.sqrt_pos.mpr two_pos]
      rw [ClassicalMeasureType.subgroup_type0] at hst
      exact hnot (Measure.support_subset_of_isClosed (isClosed_fixedSetKleinFour ⊤)
        hst.2 hsupp_zero)
    · exact absurd hs (lt_irrefl _)
    · rw [ClassicalMeasureType.subgroup_type1, ClassicalMeasureType.subgroup_type2] at hs
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hs.le (Subgroup.mem_zpowers _))
      have hsq : ∀ m : ℤ, KleinFour.refl ^ m = 1 ∨ KleinFour.refl ^ m = KleinFour.refl := fun m ↦ by
        rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          [left; right] <;> simp [← two_mul, zpow_add, zpow_mul, zpow_ofNat]
      rcases hsq n with h | h <;> rw [h] at hn <;> cases hn
    · rw [ClassicalMeasureType.subgroup_type3] at hs; exact absurd hs (not_lt_of_ge bot_le)

/-- Exact coherent-state rate function $\tilde{\lambda}_{\nu^{(\mathrm{GG})}}(\boldsymbol{x}) =
\max(0, x_0 + x_1)$ matching $\tilde{\lambda}_1^{(0)}$. -/
theorem giantGraviton_coherentStateRateFn (x : R2) :
    coherentStateRateFn nuGG x = max 0 (x 0 + x 1) := by
  rw [isClassicalMeasure_nuGG.coherentStateRateFn_eq_supportFunction,
    ProbabilityTheory.supportFunction_apply, support_nuGG]
  have himg : (fun η : R2 ↦ ⟪(Real.sqrt 2)⁻¹ • x, η⟫_ℝ) ''
      {p : R2 | ∃ η ∈ Set.Icc 0 (Real.sqrt 2), p = vec2 η η} =
      (fun u : ℝ ↦ u * (x 0 + x 1)) '' Set.Icc 0 1 := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    constructor
    · rintro ⟨_, ⟨η, ⟨h0, h2⟩, rfl⟩, rfl⟩
      refine ⟨η / Real.sqrt 2, ⟨div_nonneg h0 h2pos.le, (div_le_one h2pos).mpr h2⟩, ?_⟩
      rw [inner_smul_left, r2_inner_eq, vec2_zero, vec2_one]; simp [div_eq_inv_mul]; ring
    · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
      refine ⟨vec2 (u * Real.sqrt 2) (u * Real.sqrt 2),
        ⟨u * Real.sqrt 2, ⟨mul_nonneg h0 h2pos.le, by nlinarith⟩, rfl⟩, ?_⟩
      rw [inner_smul_left, r2_inner_eq, vec2_zero, vec2_one]; simp; field_simp [h2pos.ne']
  rw [himg]
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_) ?_
  · rintro _ ⟨u, ⟨h0, h1⟩, rfl⟩
    rcases le_total 0 (x 0 + x 1) with hx | hx
    · exact (mul_le_of_le_one_left hx h1).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos h0 hx).trans (le_max_left _ _)
  · exact max_le
      (le_csSup ((isCompact_Icc.image (continuous_id.mul continuous_const)).bddAbove)
        ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩)
      (le_csSup ((isCompact_Icc.image (continuous_id.mul continuous_const)).bddAbove)
        ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simp⟩)

/-- Global convergence in $C(\mathbb{R}^2, \mathbb{R})$ of the giant graviton dynamical free
energy density to the sharp diagonal phase transition rate function $\max(0, x_0 + x_1)$. -/
theorem giantGraviton_dynFreeEnergyRegX_tendsto :
    Tendsto ((dynFreeEnergyRegX giantGravitonHeavying.dim).regulatedSeq giantGravitonHeavying.corr)
      atTop (𝓝 ⟨fun x : R2 ↦ max 0 (x 0 + x 1), by fun_prop⟩) := by
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K _ ↦ ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlog : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) * Real.log (n + 2 : ℝ)) atTop (𝓝 0) := by
    have ho := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    have hc : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have ht : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹ * Real.log (n + 2 : ℝ)) atTop (𝓝 0) :=
      (ho.comp hc).congr fun n ↦ by simp [Real.rpow_one, div_eq_inv_mul]
    have hrat : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ) / (n + 1 : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 + (n + 1 : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h1
      exact h1.congr fun n ↦ by field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
    simpa using (hrat.mul ht).congr fun n ↦ by
      field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0)]
  filter_upwards [hlog.eventually (gt_mem_nhds hε)] with n hn x _
  rw [Real.dist_eq, Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map, ContinuousMap.coe_mk,
    ContinuousMap.coe_mk]
  set N := n + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hsum_ge : Real.exp (N * max 0 (x 0 + x 1)) ≤
      ∑ k ∈ Finset.range (N + 1), Real.exp (k * (x 0 + x 1)) := by
    rcases le_total 0 (x 0 + x 1) with hx | hx
    · rw [max_eq_right hx]
      exact Finset.single_le_sum (f := fun k : ℕ ↦ Real.exp ((k : ℝ) * (x 0 + x 1)))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_range.mpr (Nat.lt_succ_self N))
    · rw [max_eq_left hx, mul_zero, Real.exp_zero]
      exact (Finset.single_le_sum (f := fun k : ℕ ↦ Real.exp ((k : ℝ) * (x 0 + x 1)))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_range.mpr (Nat.succ_pos N))).trans_eq'
        (by simp)
  have hsum_le : ∑ k ∈ Finset.range (N + 1), Real.exp (k * (x 0 + x 1)) ≤
      (N + 1 : ℝ) * Real.exp (N * max 0 (x 0 + x 1)) := by
    calc ∑ k ∈ Finset.range (N + 1), Real.exp (k * (x 0 + x 1))
        ≤ ∑ _ ∈ Finset.range (N + 1), Real.exp (N * max 0 (x 0 + x 1)) :=
          Finset.sum_le_sum fun k hk ↦ Real.exp_le_exp.mpr <| by
            have hk_le : (k : ℝ) ≤ N :=
              Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
            rcases le_total 0 (x 0 + x 1) with hx | hx
            · rw [max_eq_right hx]; exact mul_le_mul_of_nonneg_right hk_le hx
            · rw [max_eq_left hx, mul_zero]
              exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx
      _ = (N + 1 : ℝ) * Real.exp (N * max 0 (x 0 + x 1)) := by simp
  have hlo : max 0 (x 0 + x 1) - (n + 1 : ℝ)⁻¹ * Real.log (n + 2 : ℝ) ≤
      (giantGravitonHeavying.corr n).dynFreeEnergy x := by
    have hval : (giantGravitonHeavying.corr n).evalX x ≥
        (N + 1 : ℝ)⁻¹ * Real.exp (N * max 0 (x 0 + x 1)) := by
      rw [giantGravitonHeavying_corr_evalX]
      simpa [N] using mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ (N + 1 : ℝ)⁻¹)
    have hlog_ge := Real.log_le_log (mul_pos (inv_pos.mpr hN1) (Real.exp_pos _)) hval
    rw [Real.log_mul (inv_pos.mpr hN1).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp] at hlog_ge
    rw [giantGravitonHeavying_corr_dynFreeEnergy, Nat.cast_succ]
    have hN1_eq : (N : ℝ) + 1 = (n + 2 : ℝ) := by dsimp [N]; push_cast; ring
    calc max 0 (x 0 + x 1) - (n + 1 : ℝ)⁻¹ * Real.log (n + 2 : ℝ)
        = (N : ℝ)⁻¹ * (-Real.log (N + 1 : ℝ) + N * max 0 (x 0 + x 1)) := by
          rw [hN1_eq]; dsimp [N]; push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
      _ ≤ (n + 1 : ℝ)⁻¹ * Real.log ((giantGravitonHeavying.corr n).evalX x) := by
          simpa [N] using mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hN_pos.le)
  have hhi : (giantGravitonHeavying.corr n).dynFreeEnergy x ≤ max 0 (x 0 + x 1) := by
    have hval : (giantGravitonHeavying.corr n).evalX x ≤ Real.exp (N * max 0 (x 0 + x 1)) := by
      rw [giantGravitonHeavying_corr_evalX]
      have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (N + 1 : ℝ)⁻¹)
      rw [← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul] at hm
      exact hm
    have hlog_le := Real.log_le_log ((giantGravitonHeavying.corr n).evalX_pos x) hval
    rw [Real.log_exp] at hlog_le
    rw [giantGravitonHeavying_corr_dynFreeEnergy, Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq
      (by dsimp [N]; push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)])
  rw [abs_lt]; constructor <;> linarith

/-- Pointwise convergence of the giant graviton dynamical free energy density to
$\max(0, x_0 + x_1)$. -/
theorem giantGraviton_dynFreeEnergy_tendsto (x : R2) :
    Tendsto (fun n ↦ (giantGravitonHeavying.corr n).dynFreeEnergy x)
      atTop (𝓝 (max 0 (x 0 + x 1))) := by
  simpa using giantGraviton_dynFreeEnergyRegX_tendsto.eval_const x

end Papers.arxiv_2603_28853
