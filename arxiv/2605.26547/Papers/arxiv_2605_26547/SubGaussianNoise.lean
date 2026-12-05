module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Papers.arxiv_2605_26547.BetaProjection
import Papers.arxiv_2605_26547.Concentration
import Papers.arxiv_2605_26547.Defs
import TauCeti.Probability.Independence.CondExp

/-!
# Conditional Sub-Gaussian Noise Consequences

Consequences of the conditional sub-Gaussian noise assumption:

1. Conditional sub-Gaussian projection MGF bound (`\label{lem:subg_projection}`,
   `\eqref{eq:subg_projection_mgf}`), proved both in unconditional supermartingale-ratio form
   (`condExp_exp_inner_sub_le_of_condSubGaussian`) and in conditional MGF form under integrable
   variance-envelope exponential (`condExp_exp_inner_le_of_condSubGaussian`) or bounded norm
   (`condExp_exp_inner_le_of_condSubGaussian_of_ae_norm_le`).
2. Random-direction quadratic sub-exponential conditional MGF bound and weighted sequential
   high-probability bound (`\label{lem:subg_random_direction_square}`,
   `\eqref{eq:subg_random_direction_square_mgf}`, `\eqref{eq:subg_weighted_quadratic}`).

## Main declarations

* `Papers.arxiv_2605_26547.zoSgConst`,
  `Papers.arxiv_2605_26547.zoSgConst_ge_one`.
* `Papers.arxiv_2605_26547.condExp_exp_inner_sub_le_of_condSubGaussian`,
  `Papers.arxiv_2605_26547.condExp_exp_inner_le_of_condSubGaussian`,
  `Papers.arxiv_2605_26547.condExp_exp_inner_le_of_condSubGaussian_of_ae_norm_le`.
* `Papers.arxiv_2605_26547.condExp_exp_sq_inner_div_norm_sq_le`,
  `Papers.arxiv_2605_26547.measureReal_sum_weighted_sq_inner_div_norm_sq_le`.

## Source correspondence

* `\label{lem:subg_projection}`, `\eqref{eq:subg_projection_mgf}`:
  `Papers.arxiv_2605_26547.zoSgConst`,
  `Papers.arxiv_2605_26547.zoSgConst_ge_one`,
  `Papers.arxiv_2605_26547.condExp_exp_inner_sub_le_of_condSubGaussian`,
  `Papers.arxiv_2605_26547.condExp_exp_inner_le_of_condSubGaussian`,
  `Papers.arxiv_2605_26547.condExp_exp_inner_le_of_condSubGaussian_of_ae_norm_le`.
* `\label{lem:subg_random_direction_square}`, `\eqref{eq:subg_random_direction_square_mgf}`,
  `\eqref{eq:subg_weighted_quadratic}`:
  `Papers.arxiv_2605_26547.condExp_exp_sq_inner_div_norm_sq_le`,
  `Papers.arxiv_2605_26547.measureReal_sum_weighted_sq_inner_div_norm_sq_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace

/-! ### 1. Conditional Sub-Gaussian Projection -/

section SubGaussianProjection

/-- Universal numerical constant `C_sg` for the conditional sub-Gaussian projection lemma. -/
def zoSgConst : ℝ := 8

/-- `zoSgConst ≥ 1`. -/
theorem zoSgConst_ge_one : 1 ≤ zoSgConst := by
  norm_num [zoSgConst]

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
    exact h1.le
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma exp_le_one_add_add_sq_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound (x := u) hu (n := 2) (by positivity)
  have hsum : ∑ m ∈ Finset.range 2, u ^ m / (Nat.factorial m : ℝ) = 1 + u := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have hrhs : |u| ^ 2 * ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℝ) * (2 : ℕ))) ≤ u ^ 2 := by
    rw [sq_abs]
    have hcoeff : ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℝ) * (2 : ℕ))) ≤ 1 := by norm_num
    exact mul_le_of_le_one_right (sq_nonneg u) hcoeff
  have hdiff : Real.exp u - (1 + u) ≤ u ^ 2 :=
    (le_abs_self _).trans (hb.trans hrhs)
  linarith

private lemma exp_mul_le_small {t y : ℝ} (ht : |t| ≤ 1 / 2) :
    Real.exp (t * y) ≤ 1 + t * y + 4 * t ^ 2 * Real.exp (y ^ 2 / 2) := by
  have hy2 : y ^ 2 ≤ 2 * Real.exp (y ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (y ^ 2 / 2)]
  by_cases hty : |t * y| ≤ 1
  · have h1 := exp_le_one_add_add_sq_of_abs_le_one hty
    have h2 : (t * y) ^ 2 ≤ 4 * t ^ 2 * Real.exp (y ^ 2 / 2) := by
      calc (t * y) ^ 2 = t ^ 2 * y ^ 2 := by ring
        _ ≤ t ^ 2 * (2 * Real.exp (y ^ 2 / 2)) := mul_le_mul_of_nonneg_left hy2 (sq_nonneg t)
        _ ≤ 4 * t ^ 2 * Real.exp (y ^ 2 / 2) := by
          nlinarith [sq_nonneg t, Real.exp_pos (y ^ 2 / 2)]
    linarith
  · have hgt : 1 < |t * y| := lt_of_not_ge hty
    have hty_sq : 1 < t ^ 2 * y ^ 2 := by
      have hsq : 1 ^ 2 < |t * y| ^ 2 := sq_lt_sq' (by linarith) hgt
      rw [one_pow, sq_abs, mul_pow] at hsq
      exact hsq
    rcases le_total 0 (t * y) with hpos | hneg
    · have hty_gt : 1 < t * y := by rwa [abs_of_nonneg hpos] at hgt
      have _ht_pos : 0 ≤ t ^ 2 := sq_nonneg t
      have htabs : |t| ≤ 1 / 2 := ht
      have _hy_abs : 2 < |y| := by
        have hmul : |t| * |y| ≤ (1 / 2) * |y| := mul_le_mul_of_nonneg_right htabs (abs_nonneg y)
        rw [← abs_mul] at hmul
        linarith
      have hty_le_y2 : t * y ≤ y ^ 2 / 4 := by
        have h1 : t * y ≤ |t| * |y| := by
          calc t * y ≤ |t * y| := le_abs_self _
            _ = |t| * |y| := abs_mul t y
        have h2 : |t| * |y| ≤ (1 / 2) * |y| := mul_le_mul_of_nonneg_right htabs (abs_nonneg y)
        have h3 : (1 / 2) * |y| ≤ y ^ 2 / 4 := by
          have : 0 ≤ |y| * (|y| - 2) := mul_nonneg (abs_nonneg y) (by linarith)
          rw [← sq_abs y]
          linarith
        linarith
      have hy4 : y ^ 2 ≤ 4 * Real.exp (y ^ 2 / 4) := by
        linarith [Real.add_one_le_exp (y ^ 2 / 4)]
      have hexp_le : Real.exp (t * y) ≤ 4 * t ^ 2 * Real.exp (y ^ 2 / 2) := by
        calc Real.exp (t * y) ≤ Real.exp (y ^ 2 / 4) := Real.exp_le_exp.mpr hty_le_y2
          _ = 1 * Real.exp (y ^ 2 / 4) := by ring
          _ ≤ (t ^ 2 * y ^ 2) * Real.exp (y ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right hty_sq.le (Real.exp_pos _).le
          _ ≤ (t ^ 2 * (4 * Real.exp (y ^ 2 / 4))) * Real.exp (y ^ 2 / 4) := by
            gcongr
          _ = 4 * t ^ 2 * (Real.exp (y ^ 2 / 4) * Real.exp (y ^ 2 / 4)) := by ring
          _ = 4 * t ^ 2 * Real.exp (y ^ 2 / 2) := by
            rw [← Real.exp_add]
            congr 2
            ring
      linarith
    · have hexp_le_one : Real.exp (t * y) ≤ 1 := Real.exp_le_one_iff.mpr hneg
      have hneg_ty : -(t * y) = |t * y| := by rw [abs_of_nonpos hneg]
      have hty_le_sq : -(t * y) ≤ t ^ 2 * y ^ 2 := by
        have : |t * y| ≤ |t * y| ^ 2 := by nlinarith
        rw [sq_abs, mul_pow] at this
        linarith
      have hsq_le : t ^ 2 * y ^ 2 ≤ 2 * t ^ 2 * Real.exp (y ^ 2 / 2) := by
        calc t ^ 2 * y ^ 2 ≤ t ^ 2 * (2 * Real.exp (y ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left hy2 (sq_nonneg t)
          _ = 2 * t ^ 2 * Real.exp (y ^ 2 / 2) := by ring
      nlinarith [Real.exp_pos (y ^ 2 / 2), sq_nonneg t]

private lemma integrable_mul_of_nonneg_condExp_le {Ω : Type*} {m₁ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm₁ : m₁ ≤ mΩ) {X Y : Ω → ℝ}
    (hX_sm : StronglyMeasurable[m₁] X) (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P)
    (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P)
    {K : ℝ} (hK_nn : 0 ≤ K) (hY_ce : P[Y | m₁] ≤ᵐ[P] fun _ ↦ K) :
    Integrable (fun ω ↦ X ω * Y ω) P := by
  have hXY_aesm : AEStronglyMeasurable[mΩ] (fun ω ↦ X ω * Y ω) P :=
    ((hX_sm.mono hm₁).aestronglyMeasurable.mul hY_int.aestronglyMeasurable).congr
      (ae_of_all _ (Pi.mul_apply X Y))
  let S : ℕ → Set Ω := fun N ↦ {ω | X ω ≤ (N : ℝ)}
  have hS_m : ∀ N : ℕ, MeasurableSet[m₁] (S N) := fun N ↦
    measurableSet_le hX_sm.measurable measurable_const
  let XN : ℕ → Ω → ℝ := fun N ↦ (S N).indicator X
  have hXN_sm : ∀ N : ℕ, StronglyMeasurable[m₁] (XN N) := fun N ↦
    hX_sm.indicator (hS_m N)
  have hXN_bounds : ∀ N ω, 0 ≤ XN N ω ∧ XN N ω ≤ (N : ℝ) ∧ XN N ω ≤ X ω := by
    intro N ω
    dsimp only [XN, S]
    by_cases hω : X ω ≤ (N : ℝ)
    · have hmem : ω ∈ {ω' | X ω' ≤ (N : ℝ)} := hω
      simp only [Set.indicator_of_mem hmem]
      exact ⟨hX_nn ω, hω, le_rfl⟩
    · have hnmem : ω ∉ {ω' | X ω' ≤ (N : ℝ)} := hω
      simp only [Set.indicator_of_notMem hnmem]
      exact ⟨le_rfl, Nat.cast_nonneg N, hX_nn ω⟩
  have hXY_N_int : ∀ N : ℕ, Integrable (fun ω ↦ XN N ω * Y ω) P := fun N ↦ by
    have hmul : Integrable (XN N * Y) P := by
      refine hY_int.bdd_mul (c := (N : ℝ)) ((hXN_sm N).mono hm₁).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have hb := hXN_bounds N ω
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2.1
    exact hmul.congr (ae_of_all _ (Pi.mul_apply (XN N) Y))
  have hlint_bound : ∀ N : ℕ,
      ∫⁻ ω, ENNReal.ofReal (XN N ω * Y ω) ∂P ≤ ENNReal.ofReal ((∫ ω, X ω ∂P) * K) := by
    intro N
    have hnn : 0 ≤ᵐ[P] fun ω ↦ XN N ω * Y ω :=
      ae_of_all _ fun ω ↦ mul_nonneg (hXN_bounds N ω).1 (hY_nn ω)
    rw [← ofReal_integral_eq_lintegral_ofReal (hXY_N_int N) hnn]
    apply ENNReal.ofReal_le_ofReal
    rw [← integral_condExp hm₁]
    have hpull : P[fun ω ↦ XN N ω * Y ω | m₁] =ᵐ[P] fun ω ↦ XN N ω * P[Y | m₁] ω :=
      condExp_mul_of_stronglyMeasurable_left (hXN_sm N) (hXY_N_int N) hY_int
    have hle_ae : P[fun ω ↦ XN N ω * Y ω | m₁] ≤ᵐ[P] fun ω ↦ X ω * K := by
      filter_upwards [hpull, hY_ce] with ω hp hce
      rw [hp]
      have hb := hXN_bounds N ω
      exact (mul_le_mul_of_nonneg_left hce hb.1).trans (mul_le_mul_of_nonneg_right hb.2.2 hK_nn)
    calc
      ∫ ω, P[fun ω' ↦ XN N ω' * Y ω' | m₁] ω ∂P
          ≤ ∫ ω, X ω * K ∂P := integral_mono_ae integrable_condExp (hX_int.mul_const K) hle_ae
      _ = (∫ ω, X ω ∂P) * K := integral_mul_const K X
  have hmono : ∀ᵐ ω ∂P, Monotone (fun N : ℕ ↦ ENNReal.ofReal (XN N ω * Y ω)) := by
    refine ae_of_all _ fun ω N M hNM ↦ ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_right ?_ (hY_nn ω)
    have hsub : S N ⊆ S M := fun ω' (hω' : X ω' ≤ (N : ℝ)) ↦
      hω'.trans (Nat.cast_le.mpr hNM)
    exact Set.indicator_le_indicator_of_subset hsub (fun ω' ↦ hX_nn ω') ω
  have htend : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ ENNReal.ofReal (XN N ω * Y ω))
      atTop (nhds (ENNReal.ofReal (X ω * Y ω))) := by
    refine ae_of_all _ fun ω ↦ ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (X ω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hmem : ω ∈ S N := hN₀.trans (Nat.cast_le.mpr hN)
    simp only [XN, Set.indicator_of_mem hmem]
  have hlint_lim := lintegral_tendsto_of_tendsto_of_monotone
    (fun N ↦ (hXY_N_int N).aemeasurable.ennreal_ofReal) hmono htend
  have hlint_top : ∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂P < ⊤ :=
    (le_of_tendsto' hlint_lim hlint_bound).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hXY_aesm, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have heq : (fun ω ↦ ENNReal.ofReal ‖X ω * Y ω‖) = fun ω ↦ ENNReal.ofReal (X ω * Y ω) := by
    ext ω
    rw [Real.norm_of_nonneg (mul_nonneg (hX_nn ω) (hY_nn ω))]
  rwa [heq]

private lemma condExp_inner_eq_zero_of_condExp_eq_zero {Ω : Type*} {d : ℕ}
    {m mΩ : MeasurableSpace Ω} {P : Measure Ω} (hm : m ≤ mΩ)
    {e : Ω → EuclideanSpace ℝ (Fin d)} (he_int : Integrable e P) (he_mean : P[e | m] =ᵐ[P] 0)
    {w : Ω → EuclideanSpace ℝ (Fin d)} (hw_sm : StronglyMeasurable[m] w) {C : ℝ}
    (hw_bd : ∀ ω, ‖w ω‖ ≤ C) :
    Integrable (fun ω ↦ ⟪w ω, e ω⟫_ℝ) P ∧ P[fun ω ↦ ⟪w ω, e ω⟫_ℝ | m] =ᵐ[P] 0 := by
  have hterm_int : ∀ i : Fin d, Integrable (fun ω ↦ w ω i * e ω i) P := by
    intro i
    have hei : Integrable (fun ω ↦ e ω i) P :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp he_int
    have hwi : StronglyMeasurable[mΩ] (fun ω ↦ w ω i) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable (hw_sm.mono hm))
    refine (hei.bdd_mul (c := C) hwi.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)).congr
      (ae_of_all _ (fun ω ↦ rfl))
    have hi_le : ‖w ω i‖ ≤ ‖w ω‖ := PiLp.norm_apply_le (w ω) i
    exact hi_le.trans (hw_bd ω)
  have hinner_eq : (fun ω ↦ ⟪w ω, e ω⟫_ℝ) = fun ω ↦ ∑ i : Fin d, w ω i * e ω i := by
    ext ω
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hint : Integrable (fun ω ↦ ⟪w ω, e ω⟫_ℝ) P := by
    rw [hinner_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i
  refine ⟨hint, ?_⟩
  rw [hinner_eq]
  have hterm_ce : ∀ i : Fin d, P[fun ω ↦ w ω i * e ω i | m] =ᵐ[P] 0 := by
    intro i
    have hwi_sm : StronglyMeasurable[m] (fun ω ↦ w ω i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hw_sm
    have hei_int : Integrable (fun ω ↦ e ω i) P :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp he_int
    have hpull := condExp_mul_of_stronglyMeasurable_left hwi_sm (hterm_int i) hei_int
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := m) he_int
    filter_upwards [hpull, hproj, he_mean] with ω hp hpr hm0
    have hce_i : P[fun ω' ↦ e ω' i | m] ω = 0 := by
      calc P[fun ω' ↦ e ω' i | m] ω
          = (EuclideanSpace.proj (𝕜 := ℝ) i) (P[e | m] ω) := hpr.symm
        _ = (EuclideanSpace.proj (𝕜 := ℝ) i) 0 := by rw [hm0]; rfl
        _ = 0 := map_zero _
    change P[fun ω' ↦ w ω' i * e ω' i | m] ω = w ω i * P[fun ω' ↦ e ω' i | m] ω at hp
    rw [hp, hce_i, mul_zero]
    rfl
  have h_ind : ∀ s : Finset (Fin d), P[fun ω ↦ ∑ i ∈ s, w ω i * e ω i | m] =ᵐ[P] 0 := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have h0 : (fun ω ↦ ∑ i ∈ (∅ : Finset (Fin d)), w ω i * e ω i) = 0 := by
        ext ω; simp
      rw [h0, condExp_zero]
    | cons i s hi ih =>
      have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.cons i s hi, w ω j * e ω j) =
          fun ω ↦ w ω i * e ω i + ∑ j ∈ s, w ω j * e ω j := by
        ext ω; exact Finset.sum_cons _
      rw [hsum_eq]
      have hs_int : Integrable (fun ω ↦ ∑ j ∈ s, w ω j * e ω j) P :=
        integrable_finsetSum s fun j _ ↦ hterm_int j
      filter_upwards [condExp_add (hterm_int i) hs_int m, hterm_ce i, ih]
        with ω ha h1 h2
      change P[fun ω' ↦ w ω' i * e ω' i + ∑ j ∈ s, w ω' j * e ω' j | m] ω =
        P[fun ω' ↦ w ω' i * e ω' i | m] ω + P[fun ω' ↦ ∑ j ∈ s, w ω' j * e ω' j | m] ω at ha
      simp only [Pi.zero_apply] at h1 h2 ⊢
      linarith
  exact h_ind Finset.univ

/-- **Conditional sub-Gaussian projection (supermartingale-ratio form)**:
for every `m`-strongly measurable `z : Ω → EuclideanSpace ℝ (Fin d)` (with no boundedness or
integrability assumption on `z`) and every `θ : ℝ`,
`Real.exp (θ * ⟪e ω, z ω⟫_ℝ - zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2)` is integrable and has
conditional expectation given `m` at most `1` almost surely. -/
theorem condExp_exp_inner_sub_le_of_condSubGaussian {Ω : Type*} {d : ℕ}
    {m mΩ : MeasurableSpace Ω} {P : Measure Ω} (hm : m ≤ mΩ) [IsProbabilityMeasure P]
    {e : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : 0 < σ)
    (he_int : Integrable e P) (he_mean : P[e | m] =ᵐ[P] 0)
    (he_subg : ∀ lam : ℝ, 0 < lam → lam < σ⁻¹ ^ 2 →
      Integrable (fun ω ↦ Real.exp (lam * ‖e ω‖ ^ 2)) P ∧
        P[fun ω ↦ Real.exp (lam * ‖e ω‖ ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp (lam * σ ^ 2))
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : StronglyMeasurable[m] z) (θ : ℝ) :
    Integrable
        (fun ω ↦ Real.exp (θ * ⟪e ω, z ω⟫_ℝ - zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2)) P ∧
      P[fun ω ↦ Real.exp (θ * ⟪e ω, z ω⟫_ℝ - zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2) | m]
        ≤ᵐ[P] fun _ ↦ 1 := by
  have hlam0 : (0 : ℝ) < 1 / (2 * σ ^ 2) := by positivity
  have hlam1 : 1 / (2 * σ ^ 2) < σ⁻¹ ^ 2 := by
    rw [inv_pow, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [sq_pos_of_pos hσ])
  obtain ⟨hE_int, hE_ce⟩ := he_subg (1 / (2 * σ ^ 2)) hlam0 hlam1
  have hE_ce_val : P[fun ω ↦ Real.exp (1 / (2 * σ ^ 2) * ‖e ω‖ ^ 2) | m] ≤ᵐ[P]
      fun _ ↦ Real.exp (1 / 2) := by
    refine hE_ce.trans (Eventually.of_forall fun _ ↦ Real.exp_le_exp.mpr ?_)
    have h_eq : 1 / (2 * σ ^ 2) * σ ^ 2 = 1 / 2 := by
      field_simp [hσ.ne']
    exact h_eq.le
  let E : Ω → ℝ := fun ω ↦ Real.exp (1 / (2 * σ ^ 2) * ‖e ω‖ ^ 2)
  let F : Ω → ℝ := fun ω ↦
    Real.exp (θ * ⟪e ω, z ω⟫_ℝ - zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2)
  have hF_meas : AEStronglyMeasurable F P := by
    have hzΩ : StronglyMeasurable[mΩ] z := hz.mono hm
    have heΩ : AEStronglyMeasurable e P := he_int.aestronglyMeasurable
    have hinner : AEStronglyMeasurable (fun ω ↦ ⟪e ω, z ω⟫_ℝ) P :=
      heΩ.inner hzΩ.aestronglyMeasurable
    have hnorm : AEStronglyMeasurable (fun ω ↦ ‖z ω‖ ^ 2) P :=
      (hzΩ.norm.pow 2).aestronglyMeasurable
    exact (Real.continuous_exp.comp_aestronglyMeasurable
      ((hinner.const_mul θ).sub (hnorm.const_mul (zoSgConst * θ ^ 2 * σ ^ 2))))
  have hF_dom : ∀ ω, F ω ≤ Real.exp (1 / 8) * E ω := by
    intro ω
    dsimp only [F, E]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    by_cases hz0 : z ω = 0
    · simp only [hz0, inner_zero_right, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero]
      have : 0 ≤ 1 / (2 * σ ^ 2) * ‖e ω‖ ^ 2 := by positivity
      linarith
    · have hcs : |⟪e ω, z ω⟫_ℝ| ≤ ‖e ω‖ * ‖z ω‖ := abs_real_inner_le_norm (e ω) (z ω)
      let t : ℝ := |θ| * ‖z ω‖ * σ
      let y : ℝ := ‖e ω‖ / σ
      have harg : θ * ⟪e ω, z ω⟫_ℝ ≤ t * y := by
        calc θ * ⟪e ω, z ω⟫_ℝ ≤ |θ * ⟪e ω, z ω⟫_ℝ| := le_abs_self _
          _ = |θ| * |⟪e ω, z ω⟫_ℝ| := abs_mul _ _
          _ ≤ |θ| * (‖e ω‖ * ‖z ω‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg θ)
          _ = t * y := by
            dsimp only [t, y]
            field_simp [hσ.ne']
      have ht_sq : t ^ 2 = θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2 := by
        dsimp only [t]
        rw [mul_pow, mul_pow, sq_abs]
        ring
      have hy_sq : y ^ 2 / 2 = 1 / (2 * σ ^ 2) * ‖e ω‖ ^ 2 := by
        dsimp only [y]
        rw [div_pow]
        ring
      have hty_young : t * y ≤ t ^ 2 / 2 + y ^ 2 / 2 := by
        nlinarith [sq_nonneg (t - y)]
      rcases le_total t (1 / 2) with ht_le | _ht_ge
      · have h1 : t * y ≤ 1 / 8 + y ^ 2 / 2 := by
          have : (1 / 2 - y) ^ 2 ≥ 0 := sq_nonneg _
          have : (1 / 2) * y ≤ 1 / 8 + y ^ 2 / 2 := by linarith
          have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
          have _hy_nn : 0 ≤ y := by dsimp only [y]; positivity
          nlinarith
        have h2 : 0 ≤ zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2 := by
          have : 0 ≤ zoSgConst := by norm_num [zoSgConst]
          positivity
        linarith
      · have h1 : t * y - zoSgConst * t ^ 2 ≤ y ^ 2 / 2 := by
          rw [zoSgConst]
          nlinarith [sq_nonneg t]
        have h_t : zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2 = zoSgConst * t ^ 2 := by
          rw [ht_sq]; ring
        calc θ * ⟪e ω, z ω⟫_ℝ - zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2
            ≤ t * y - zoSgConst * t ^ 2 := by rw [h_t]; linarith
          _ ≤ y ^ 2 / 2 := h1
          _ ≤ 1 / 8 + 1 / (2 * σ ^ 2) * ‖e ω‖ ^ 2 := by rw [← hy_sq]; linarith
  have hF_int : Integrable F P := by
    refine (hE_int.const_mul (Real.exp (1 / 8))).mono' hF_meas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hF_dom ω
  refine ⟨hF_int, ?_⟩
  let a : Ω → ℝ := fun ω ↦ σ * ‖z ω‖
  let t : Ω → ℝ := fun ω ↦ θ * a ω
  let S₁ : Set Ω := {ω | a ω = 0}
  let S₂ : Set Ω := {ω | a ω ≠ 0 ∧ 1 / 2 ≤ |t ω|}
  let S₃ : Set Ω := {ω | a ω ≠ 0 ∧ |t ω| < 1 / 2}
  have ha_sm : StronglyMeasurable[m] a := hz.norm.const_mul σ
  have ht_sm : StronglyMeasurable[m] t := ha_sm.const_mul θ
  have htabs_m : Measurable[m] (fun ω ↦ |t ω|) :=
    (continuous_abs.comp_stronglyMeasurable ht_sm).measurable
  have hS₁_m : MeasurableSet[m] S₁ := measurableSet_eq_fun ha_sm.measurable measurable_const
  have hS₂_m : MeasurableSet[m] S₂ :=
    (measurableSet_eq_fun ha_sm.measurable measurable_const).compl.inter
      (measurableSet_le measurable_const htabs_m)
  have hS₃_m : MeasurableSet[m] S₃ :=
    (measurableSet_eq_fun ha_sm.measurable measurable_const).compl.inter
      (measurableSet_lt htabs_m measurable_const)
  let g₁ : Ω → ℝ :=
    S₁.indicator (fun _ ↦ 1) + S₃.indicator (fun ω ↦ Real.exp (-zoSgConst * t ω ^ 2))
  let w₁ : Ω → EuclideanSpace ℝ (Fin d) :=
    S₃.indicator (fun ω ↦ (Real.exp (-zoSgConst * t ω ^ 2) * θ) • z ω)
  let g₂ : Ω → ℝ :=
    S₂.indicator (fun _ ↦ Real.exp (-15 / 8)) +
      S₃.indicator (fun ω ↦ 4 * t ω ^ 2 * Real.exp (-zoSgConst * t ω ^ 2))
  have hg₁_sm : StronglyMeasurable[m] g₁ :=
    (stronglyMeasurable_const.indicator hS₁_m).add
      ((Real.continuous_exp.comp_stronglyMeasurable
        ((ht_sm.pow 2).const_mul (-zoSgConst))).indicator hS₃_m)
  have hg₁_int : Integrable g₁ P := by
    refine Integrable.of_bound (hg₁_sm.mono hm).aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ ?_)
    dsimp only [g₁]
    have h1 : ‖S₁.indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 := by
      by_cases h : ω ∈ S₁ <;> simp [h]
    have h2 : ‖S₃.indicator (fun ω' ↦ Real.exp (-zoSgConst * t ω' ^ 2)) ω‖ ≤ 1 := by
      by_cases h : ω ∈ S₃
      · simp only [Set.indicator_of_mem h, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.exp_le_one_iff]
        have : 0 ≤ zoSgConst := by norm_num [zoSgConst]
        nlinarith [sq_nonneg (t ω)]
      · simp [h]
    exact (norm_add_le _ _).trans (by linarith)
  have hg₂_sm : StronglyMeasurable[m] g₂ :=
    (stronglyMeasurable_const.indicator hS₂_m).add
      ((((ht_sm.pow 2).const_mul 4).mul (Real.continuous_exp.comp_stronglyMeasurable
        ((ht_sm.pow 2).const_mul (-zoSgConst)))).indicator hS₃_m)
  have hg₂_int : Integrable (fun ω ↦ g₂ ω * E ω) P := by
    have hbd : ∀ ω, ‖g₂ ω‖ ≤ 2 := by
      intro ω
      dsimp only [g₂]
      have h1 : ‖S₂.indicator (fun _ ↦ Real.exp (-15 / 8 : ℝ)) ω‖ ≤ 1 := by
        by_cases h : ω ∈ S₂
        · simp only [Set.indicator_of_mem h, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.exp_le_one_iff]
          norm_num
        · simp [h]
      have h2 : ‖S₃.indicator (fun ω' ↦ 4 * t ω' ^ 2 * Real.exp (-zoSgConst * t ω' ^ 2)) ω‖ ≤
          1 := by
        by_cases h : ω ∈ S₃
        · simp only [Set.indicator_of_mem h]
          have hnn : 0 ≤ 4 * t ω ^ 2 * Real.exp (-zoSgConst * t ω ^ 2) := by positivity
          rw [Real.norm_of_nonneg hnn]
          have ht_le : t ω ^ 2 ≤ 1 / 4 := by
            have hlt : |t ω| < 1 / 2 := h.2
            nlinarith [sq_abs (t ω), abs_nonneg (t ω)]
          have hexp_le : Real.exp (-zoSgConst * t ω ^ 2) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ zoSgConst := by norm_num [zoSgConst]
            nlinarith [sq_nonneg (t ω)]
          nlinarith
        · simp [h]
      exact (norm_add_le _ _).trans (by linarith)
    exact (hE_int.bdd_mul (c := 2) (hg₂_sm.mono hm).aestronglyMeasurable
      (ae_of_all _ hbd)).congr (ae_of_all _ (Pi.mul_apply g₂ E))
  have hw₁_sm : StronglyMeasurable[m] w₁ :=
    (((Real.continuous_exp.comp_stronglyMeasurable
      ((ht_sm.pow 2).const_mul (-zoSgConst))).mul_const θ).smul hz).indicator hS₃_m
  have hw₁_bd : ∀ ω, ‖w₁ ω‖ ≤ 1 / (2 * σ) := by
    intro ω
    dsimp only [w₁]
    by_cases h : ω ∈ S₃
    · simp only [Set.indicator_of_mem h, norm_smul, Real.norm_eq_abs]
      have hexp_le : |Real.exp (-zoSgConst * t ω ^ 2)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have : 0 ≤ zoSgConst := by norm_num [zoSgConst]
        nlinarith [sq_nonneg (t ω)]
      have htz : |θ| * ‖z ω‖ < 1 / (2 * σ) := by
        have hlt : |t ω| < 1 / 2 := h.2
        have ht_eq : |t ω| = (|θ| * ‖z ω‖) * σ := by
          dsimp only [t, a]
          rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg (z ω)), abs_of_pos hσ]
          ring
        rw [ht_eq] at hlt
        have hlt' : |θ| * ‖z ω‖ < (1 / 2) / σ := (lt_div_iff₀ hσ).mpr hlt
        exact hlt'.trans_eq (by ring)
      calc |Real.exp (-zoSgConst * t ω ^ 2) * θ| * ‖z ω‖
          = |Real.exp (-zoSgConst * t ω ^ 2)| * (|θ| * ‖z ω‖) := by rw [abs_mul]; ring
        _ ≤ 1 * (1 / (2 * σ)) := mul_le_mul hexp_le htz.le (by positivity) zero_le_one
        _ = 1 / (2 * σ) := one_mul _
    · simp only [Set.indicator_of_notMem h, norm_zero]
      positivity
  obtain ⟨hw₁_int, hw₁_ce⟩ :=
    condExp_inner_eq_zero_of_condExp_eq_zero hm he_int he_mean hw₁_sm hw₁_bd
  have hrhs_int : Integrable (fun ω ↦ g₁ ω + ⟪w₁ ω, e ω⟫_ℝ + g₂ ω * E ω) P :=
    (hg₁_int.add hw₁_int).add hg₂_int
  have hpt : ∀ ω, F ω ≤ g₁ ω + ⟪w₁ ω, e ω⟫_ℝ + g₂ ω * E ω := by
    intro ω
    have _hE_pos : 0 < E ω := Real.exp_pos _
    have ht2_eq : zoSgConst * t ω ^ 2 = zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2 := by
      dsimp only [t, a]
      ring
    by_cases ha0 : a ω = 0
    · have hmem1 : ω ∈ S₁ := ha0
      have hn2 : ω ∉ S₂ := fun h ↦ h.1 ha0
      have hn3 : ω ∉ S₃ := fun h ↦ h.1 ha0
      have hz0 : z ω = 0 := by
        have hnz : ‖z ω‖ = 0 := by
          have : σ * ‖z ω‖ = 0 := ha0
          exact (mul_eq_zero.mp this).resolve_left hσ.ne'
        exact norm_eq_zero.mp hnz
      dsimp only [F, g₁, w₁, g₂]
      simp [hmem1, hn2, hn3, hz0]
    · have ha_pos : 0 < a ω := lt_of_le_of_ne (mul_nonneg hσ.le (norm_nonneg _)) (Ne.symm ha0)
      let y : ℝ := ⟪e ω, z ω⟫_ℝ / a ω
      have hy_eq : t ω * y = θ * ⟪e ω, z ω⟫_ℝ := by
        dsimp only [t, y]
        field_simp [ha_pos.ne']
      have hy2_le : y ^ 2 / 2 ≤ 1 / (2 * σ ^ 2) * ‖e ω‖ ^ 2 := by
        have hcs : |⟪e ω, z ω⟫_ℝ| ≤ ‖e ω‖ * ‖z ω‖ := abs_real_inner_le_norm (e ω) (z ω)
        have hyn : |y| ≤ ‖e ω‖ / σ := by
          dsimp only [y, a]
          rw [abs_div, abs_of_pos ha_pos]
          rw [div_le_div_iff₀ ha_pos hσ]
          nlinarith [norm_nonneg (z ω), norm_nonneg (e ω)]
        have hsq : y ^ 2 ≤ (‖e ω‖ / σ) ^ 2 := by
          rw [← sq_abs y]
          exact pow_le_pow_left₀ (abs_nonneg y) hyn 2
        have hrhs : (‖e ω‖ / σ) ^ 2 / 2 = 1 / (2 * σ ^ 2) * ‖e ω‖ ^ 2 := by ring
        linarith
      have hEy : Real.exp (y ^ 2 / 2) ≤ E ω := Real.exp_le_exp.mpr hy2_le
      rcases le_or_gt (1 / 2 : ℝ) |t ω| with ht_ge | ht_lt
      · have hmem2 : ω ∈ S₂ := ⟨ha0, ht_ge⟩
        have hn1 : ω ∉ S₁ := ha0
        have hn3 : ω ∉ S₃ := fun h ↦ not_lt_of_ge ht_ge h.2
        have hty_young : t ω * y ≤ t ω ^ 2 / 2 + y ^ 2 / 2 := by
          nlinarith [sq_nonneg (t ω - y)]
        have ht2_ge : 1 / 4 ≤ t ω ^ 2 := by
          rw [← sq_abs (t ω)]
          nlinarith
        have harg_le : θ * ⟪e ω, z ω⟫_ℝ - zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2 ≤
            -15 / 8 + 1 / (2 * σ ^ 2) * ‖e ω‖ ^ 2 := by
          rw [← hy_eq, ← ht2_eq, zoSgConst]
          linarith
        have hF_le : F ω ≤ Real.exp (-15 / 8) * E ω := by
          dsimp only [F, E]
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr harg_le
        dsimp only [g₁, w₁, g₂]
        simp [hn1, hn3, hmem2, hF_le]
      · have hmem3 : ω ∈ S₃ := ⟨ha0, ht_lt⟩
        have hn1 : ω ∉ S₁ := ha0
        have hn2 : ω ∉ S₂ := fun h ↦ not_le_of_gt ht_lt h.2
        have hsmall := exp_mul_le_small (y := y) ht_lt.le
        have hsmall' : Real.exp (t ω * y) ≤ 1 + t ω * y + 4 * t ω ^ 2 * E ω := by
          have : 4 * t ω ^ 2 * Real.exp (y ^ 2 / 2) ≤ 4 * t ω ^ 2 * E ω :=
            mul_le_mul_of_nonneg_left hEy (by positivity)
          linarith
        have hexp_pos : 0 < Real.exp (-zoSgConst * t ω ^ 2) := Real.exp_pos _
        have hmul_le : Real.exp (-zoSgConst * t ω ^ 2) * Real.exp (t ω * y) ≤
            Real.exp (-zoSgConst * t ω ^ 2) * (1 + t ω * y + 4 * t ω ^ 2 * E ω) :=
          mul_le_mul_of_nonneg_left hsmall' hexp_pos.le
        have hF_eq : F ω = Real.exp (-zoSgConst * t ω ^ 2) * Real.exp (t ω * y) := by
          dsimp only [F]
          rw [← Real.exp_add, hy_eq]
          congr 1
          rw [← ht2_eq]
          ring
        have hw_eq : ⟪(Real.exp (-zoSgConst * t ω ^ 2) * θ) • z ω, e ω⟫_ℝ =
            Real.exp (-zoSgConst * t ω ^ 2) * (t ω * y) := by
          rw [real_inner_smul_left, real_inner_comm, hy_eq]
          ring
        dsimp only [g₁, w₁, g₂]
        simp only [Set.indicator_of_notMem hn1, Set.indicator_of_mem hmem3,
          Set.indicator_of_notMem hn2, Pi.add_apply, zero_add]
        rw [hw_eq]
        linarith [hmul_le, hF_eq]
  have hmono := condExp_mono (m := m) hF_int hrhs_int (ae_of_all _ hpt)
  have hadd1 : P[fun ω ↦ g₁ ω + ⟪w₁ ω, e ω⟫_ℝ + g₂ ω * E ω | m] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ g₁ ω' + ⟪w₁ ω', e ω'⟫_ℝ | m] ω + P[fun ω' ↦ g₂ ω' * E ω' | m] ω :=
    condExp_add (hg₁_int.add hw₁_int) hg₂_int m
  have hadd0 : P[fun ω ↦ g₁ ω + ⟪w₁ ω, e ω⟫_ℝ | m] =ᵐ[P]
      fun ω ↦ P[g₁ | m] ω + P[fun ω' ↦ ⟪w₁ ω', e ω'⟫_ℝ | m] ω :=
    condExp_add hg₁_int hw₁_int m
  have hg₁_ce : P[g₁ | m] =ᵐ[P] g₁ :=
    (condExp_of_stronglyMeasurable hm hg₁_sm hg₁_int).eventuallyEq
  have hpull2 : P[fun ω ↦ g₂ ω * E ω | m] =ᵐ[P] fun ω ↦ g₂ ω * P[E | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hg₂_sm hg₂_int hE_int
  have h_half := exp_half_le_two
  filter_upwards [hmono, hadd1, hadd0, hg₁_ce, hw₁_ce, hpull2, hE_ce_val]
    with ω h1 h2 h3 h4 h5 h6 h7
  have hg₂_nn : 0 ≤ g₂ ω := by
    dsimp only [g₂]
    refine add_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω)
      (Set.indicator_nonneg (fun _ _ ↦ by positivity) ω)
  have hce_le : P[F | m] ω ≤ g₁ ω + g₂ ω * Real.exp (1 / 2) := by
    calc P[F | m] ω
        ≤ P[fun ω' ↦ g₁ ω' + ⟪w₁ ω', e ω'⟫_ℝ + g₂ ω' * E ω' | m] ω := h1
      _ = P[fun ω' ↦ g₁ ω' + ⟪w₁ ω', e ω'⟫_ℝ | m] ω + P[fun ω' ↦ g₂ ω' * E ω' | m] ω := h2
      _ = (P[g₁ | m] ω + P[fun ω' ↦ ⟪w₁ ω', e ω'⟫_ℝ | m] ω) + g₂ ω * P[E | m] ω := by rw [h3, h6]
      _ = g₁ ω + 0 + g₂ ω * P[E | m] ω := by rw [h4, h5]; rfl
      _ ≤ g₁ ω + g₂ ω * Real.exp (1 / 2) := by
        nlinarith [mul_le_mul_of_nonneg_left h7 hg₂_nn]
  refine hce_le.trans ?_
  by_cases ha0 : a ω = 0
  · have hmem1 : ω ∈ S₁ := ha0
    have hn2 : ω ∉ S₂ := fun h ↦ h.1 ha0
    have hn3 : ω ∉ S₃ := fun h ↦ h.1 ha0
    dsimp only [g₁, g₂]
    simp [hmem1, hn2, hn3]
  · rcases le_or_gt (1 / 2 : ℝ) |t ω| with ht_ge | ht_lt
    · have hmem2 : ω ∈ S₂ := ⟨ha0, ht_ge⟩
      have hn1 : ω ∉ S₁ := ha0
      have hn3 : ω ∉ S₃ := fun h ↦ not_lt_of_ge ht_ge h.2
      dsimp only [g₁, g₂]
      simp only [Pi.add_apply, Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn3,
        Set.indicator_of_mem hmem2, add_zero, zero_add]
      rw [← Real.exp_add]
      rw [Real.exp_le_one_iff]
      norm_num
    · have hmem3 : ω ∈ S₃ := ⟨ha0, ht_lt⟩
      have hn1 : ω ∉ S₁ := ha0
      have hn2 : ω ∉ S₂ := fun h ↦ not_le_of_gt ht_lt h.2
      dsimp only [g₁, g₂]
      simp only [Pi.add_apply, Set.indicator_of_notMem hn1, Set.indicator_of_mem hmem3,
        Set.indicator_of_notMem hn2, zero_add]
      calc Real.exp (-zoSgConst * t ω ^ 2) +
            4 * t ω ^ 2 * Real.exp (-zoSgConst * t ω ^ 2) * Real.exp (1 / 2)
          = Real.exp (-zoSgConst * t ω ^ 2) * (1 + 4 * Real.exp (1 / 2) * t ω ^ 2) := by ring
        _ ≤ Real.exp (-zoSgConst * t ω ^ 2) * (1 + zoSgConst * t ω ^ 2) := by
          rw [zoSgConst]
          gcongr
          nlinarith [sq_nonneg (t ω)]
        _ ≤ Real.exp (-zoSgConst * t ω ^ 2) * Real.exp (zoSgConst * t ω ^ 2) := by
          gcongr
          exact (add_comm 1 _).trans_le (Real.add_one_le_exp _)
        _ = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

/-- **Conditional sub-Gaussian projection (`\label{lem:subg_projection}`,
`\eqref{eq:subg_projection_mgf}`)**: for every `m`-strongly measurable
`z : Ω → EuclideanSpace ℝ (Fin d)` and `θ : ℝ` such that
`Real.exp (θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2 / 2)` is integrable, `Real.exp (θ * ⟪e ω, z ω⟫_ℝ)` is
integrable and `P[fun ω ↦ Real.exp (θ * ⟪e ω, z ω⟫_ℝ) | m] ≤ᵐ[P]
fun ω ↦ Real.exp (zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2)`. -/
theorem condExp_exp_inner_le_of_condSubGaussian {Ω : Type*} {d : ℕ}
    {m mΩ : MeasurableSpace Ω} {P : Measure Ω} (hm : m ≤ mΩ) [IsProbabilityMeasure P]
    {e : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : 0 < σ)
    (he_int : Integrable e P) (he_mean : P[e | m] =ᵐ[P] 0)
    (he_subg : ∀ lam : ℝ, 0 < lam → lam < σ⁻¹ ^ 2 →
      Integrable (fun ω ↦ Real.exp (lam * ‖e ω‖ ^ 2)) P ∧
        P[fun ω ↦ Real.exp (lam * ‖e ω‖ ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp (lam * σ ^ 2))
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : StronglyMeasurable[m] z) (θ : ℝ)
    (hz_int : Integrable (fun ω ↦ Real.exp (θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2 / 2)) P) :
    Integrable (fun ω ↦ Real.exp (θ * ⟪e ω, z ω⟫_ℝ)) P ∧
      P[fun ω ↦ Real.exp (θ * ⟪e ω, z ω⟫_ℝ) | m] ≤ᵐ[P]
        fun ω ↦ Real.exp (zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2) := by
  have hlam0 : (0 : ℝ) < 1 / (2 * σ ^ 2) := by positivity
  have hlam1 : 1 / (2 * σ ^ 2) < σ⁻¹ ^ 2 := by
    rw [inv_pow, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [sq_pos_of_pos hσ])
  obtain ⟨hE_int, hE_ce⟩ := he_subg (1 / (2 * σ ^ 2)) hlam0 hlam1
  let X : Ω → ℝ := fun ω ↦ Real.exp (θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2 / 2)
  let Y : Ω → ℝ := fun ω ↦ Real.exp (1 / (2 * σ ^ 2) * ‖e ω‖ ^ 2)
  have hX_sm : StronglyMeasurable[m] X := by
    have hX_eq : X = fun ω ↦ Real.exp ((θ ^ 2 * σ ^ 2 / 2) * ‖z ω‖ ^ 2) := by
      ext ω; dsimp only [X]; ring_nf
    rw [hX_eq]
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((hz.norm.pow 2).const_mul (θ ^ 2 * σ ^ 2 / 2))
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) P :=
    integrable_mul_of_nonneg_condExp_le hm hX_sm (fun _ ↦ (Real.exp_pos _).le) hz_int
      (fun _ ↦ (Real.exp_pos _).le) hE_int (Real.exp_pos _).le hE_ce
  have hF_aesm : AEStronglyMeasurable (fun ω ↦ Real.exp (θ * ⟪e ω, z ω⟫_ℝ)) P := by
    have hinner : AEStronglyMeasurable (fun ω ↦ ⟪e ω, z ω⟫_ℝ) P :=
      he_int.aestronglyMeasurable.inner (hz.mono hm).aestronglyMeasurable
    exact Real.continuous_exp.comp_aestronglyMeasurable (hinner.const_mul θ)
  have hF_int : Integrable (fun ω ↦ Real.exp (θ * ⟪e ω, z ω⟫_ℝ)) P := by
    refine hXY_int.mono' hF_aesm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [X, Y]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcs : |⟪e ω, z ω⟫_ℝ| ≤ ‖e ω‖ * ‖z ω‖ := abs_real_inner_le_norm (e ω) (z ω)
    have h1 : θ * ⟪e ω, z ω⟫_ℝ ≤ (|θ| * σ * ‖z ω‖) * (‖e ω‖ / σ) := by
      calc θ * ⟪e ω, z ω⟫_ℝ ≤ |θ * ⟪e ω, z ω⟫_ℝ| := le_abs_self _
        _ = |θ| * |⟪e ω, z ω⟫_ℝ| := abs_mul _ _
        _ ≤ |θ| * (‖e ω‖ * ‖z ω‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg θ)
        _ = (|θ| * σ * ‖z ω‖) * (‖e ω‖ / σ) := by
          field_simp [hσ.ne']
    have h2 : (|θ| * σ * ‖z ω‖) * (‖e ω‖ / σ) ≤
        (|θ| * σ * ‖z ω‖) ^ 2 / 2 + (‖e ω‖ / σ) ^ 2 / 2 := by
      nlinarith [sq_nonneg (|θ| * σ * ‖z ω‖ - ‖e ω‖ / σ)]
    have h3 : (|θ| * σ * ‖z ω‖) ^ 2 / 2 + (‖e ω‖ / σ) ^ 2 / 2 =
        θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2 / 2 + 1 / (2 * σ ^ 2) * ‖e ω‖ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, div_pow]
      ring
    linarith
  refine ⟨hF_int, ?_⟩
  obtain ⟨hsub_int, hsub_ce⟩ :=
    condExp_exp_inner_sub_le_of_condSubGaussian hm hσ he_int he_mean he_subg hz θ
  let W : Ω → ℝ := fun ω ↦ Real.exp (-zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2)
  have hW_sm : StronglyMeasurable[m] W :=
    Real.continuous_exp.comp_stronglyMeasurable
      ((hz.norm.pow 2).const_mul (-zoSgConst * θ ^ 2 * σ ^ 2))
  have hprod_eq : (fun ω ↦ W ω * Real.exp (θ * ⟪e ω, z ω⟫_ℝ)) =
      fun ω ↦ Real.exp (θ * ⟪e ω, z ω⟫_ℝ - zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2) := by
    ext ω
    dsimp only [W]
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod_int : Integrable (fun ω ↦ W ω * Real.exp (θ * ⟪e ω, z ω⟫_ℝ)) P := by
    rw [hprod_eq]
    exact hsub_int
  have hpull := condExp_mul_of_stronglyMeasurable_left hW_sm hprod_int hF_int
  change P[fun ω ↦ W ω * Real.exp (θ * ⟪e ω, z ω⟫_ℝ) | m] =ᵐ[P]
    fun ω ↦ W ω * P[fun ω' ↦ Real.exp (θ * ⟪e ω', z ω'⟫_ℝ) | m] ω at hpull
  rw [hprod_eq] at hpull
  filter_upwards [hpull, hsub_ce] with ω hp hle
  have hW_pos : 0 < W ω := Real.exp_pos _
  have hmul : W ω * P[fun ω' ↦ Real.exp (θ * ⟪e ω', z ω'⟫_ℝ) | m] ω ≤ 1 := by
    rw [← hp]
    exact hle
  have hdiv : P[fun ω' ↦ Real.exp (θ * ⟪e ω', z ω'⟫_ℝ) | m] ω ≤ (W ω)⁻¹ := by
    calc P[fun ω' ↦ Real.exp (θ * ⟪e ω', z ω'⟫_ℝ) | m] ω
        = (W ω)⁻¹ * (W ω * P[fun ω' ↦ Real.exp (θ * ⟪e ω', z ω'⟫_ℝ) | m] ω) := by
          field_simp [hW_pos.ne']
      _ ≤ (W ω)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hW_pos.le)
      _ = (W ω)⁻¹ := mul_one _
  refine hdiv.trans_eq ?_
  dsimp only [W]
  rw [← Real.exp_neg]
  congr 1
  ring

/-- **Conditional sub-Gaussian projection for bounded `z`**: corollary of
`condExp_exp_inner_le_of_condSubGaussian` when `‖z ω‖ ≤ B` almost surely. -/
theorem condExp_exp_inner_le_of_condSubGaussian_of_ae_norm_le {Ω : Type*} {d : ℕ}
    {m mΩ : MeasurableSpace Ω} {P : Measure Ω} (hm : m ≤ mΩ) [IsProbabilityMeasure P]
    {e : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hσ : 0 < σ)
    (he_int : Integrable e P) (he_mean : P[e | m] =ᵐ[P] 0)
    (he_subg : ∀ lam : ℝ, 0 < lam → lam < σ⁻¹ ^ 2 →
      Integrable (fun ω ↦ Real.exp (lam * ‖e ω‖ ^ 2)) P ∧
        P[fun ω ↦ Real.exp (lam * ‖e ω‖ ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp (lam * σ ^ 2))
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : StronglyMeasurable[m] z) {B : ℝ}
    (hz_bd : ∀ᵐ ω ∂P, ‖z ω‖ ≤ B) (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * ⟪e ω, z ω⟫_ℝ)) P ∧
      P[fun ω ↦ Real.exp (θ * ⟪e ω, z ω⟫_ℝ) | m] ≤ᵐ[P]
        fun ω ↦ Real.exp (zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2) := by
  have hz_int : Integrable (fun ω ↦ Real.exp (θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2 / 2)) P := by
    have haesm : AEStronglyMeasurable (fun ω ↦ Real.exp (θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2 / 2)) P := by
      have heq : (fun ω ↦ Real.exp (θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2 / 2)) =
          fun ω ↦ Real.exp ((θ ^ 2 * σ ^ 2 / 2) * ‖z ω‖ ^ 2) := by
        ext ω; ring_nf
      rw [heq]
      exact (Real.continuous_exp.comp_stronglyMeasurable
        (((hz.mono hm).norm.pow 2).const_mul (θ ^ 2 * σ ^ 2 / 2))).aestronglyMeasurable
    refine (integrable_const (Real.exp (θ ^ 2 * σ ^ 2 * B ^ 2 / 2))).mono' haesm ?_
    filter_upwards [hz_bd] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hsq : ‖z ω‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
    gcongr
  exact condExp_exp_inner_le_of_condSubGaussian hm hσ he_int he_mean he_subg hz θ hz_int

end SubGaussianProjection

/-! ### 2. Random-Direction Quadratic Sub-Exponential Bound -/

section RandomDirectionSquare

private lemma exp_sub_one_le_two_mul_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
    (sub_nonneg.mpr (by linarith : 2 * x ≤ 1)) (by positivity : 0 ≤ 2 * x) (by ring)
  have harg : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (1 / 2 : ℝ) = x := by
    simp only [smul_eq_mul]
    ring
  rw [harg, Real.exp_zero] at hconv
  simp only [smul_eq_mul] at hconv
  nlinarith [exp_half_le_two]

private lemma integral_exp_mul_sq_inner_div_norm_sq_stdGaussian_le {d : ℕ} (hd : 1 ≤ d)
    {lam : ℝ} (hlam : 0 ≤ lam) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (lam * ⟪y, v⟫_ℝ ^ 2 / ‖y‖ ^ 2)
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      1 + (Real.exp (lam * ‖v‖ ^ 2) - 1) / (d : ℝ) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  have _ : IsProbabilityMeasure μ := inferInstance
  by_cases hv : v = 0
  · subst hv
    simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, Real.exp_zero, norm_zero, sub_self, add_zero]
    rw [integral_const, probReal_univ, one_smul]
  · let a : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have ha : ‖a‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    let Θ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ⟪y, a⟫_ℝ ^ 2 / ‖y‖ ^ 2
    let s : ℝ := lam * ‖v‖ ^ 2
    have hs : 0 ≤ s := by dsimp only [s]; positivity
    have hfun_eq : (fun y ↦ Real.exp (lam * ⟪y, v⟫_ℝ ^ 2 / ‖y‖ ^ 2)) =
        fun y ↦ Real.exp (s * Θ y) := by
      ext y
      have hinv : v = ‖v‖ • a := by
        dsimp only [a]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
      conv_lhs => rw [hinv, real_inner_smul_right, mul_pow]
      dsimp only [s, Θ]
      congr 1
      ring
    have hae_ne : ∀ᵐ y ∂μ, y ≠ 0 := by
      have hid : ProbabilityTheory.HasLaw (id : EuclideanSpace ℝ (Fin d) → _) μ μ :=
        ⟨aemeasurable_id, Measure.map_id⟩
      exact ae_ne_zero_of_hasLaw_stdGaussian hd hid
    have hΘ_mem : ∀ᵐ y ∂μ, 0 ≤ Θ y ∧ Θ y ≤ 1 := by
      filter_upwards [hae_ne] with y hy
      refine ⟨by dsimp only [Θ]; positivity, ?_⟩
      dsimp only [Θ]
      have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
      rw [div_le_one hy2]
      have hcs : |⟪y, a⟫_ℝ| ≤ ‖y‖ * ‖a‖ := abs_real_inner_le_norm y a
      rw [ha, mul_one] at hcs
      rw [← sq_abs ⟪y, a⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hΘ_int : Integrable Θ μ := by
      have hΘ_meas : Measurable Θ := by
        dsimp only [Θ]
        exact ((continuous_id.inner continuous_const).measurable.pow_const 2).div
          (measurable_norm.pow_const 2)
      refine Integrable.of_bound hΘ_meas.aestronglyMeasurable 1 ?_
      filter_upwards [hΘ_mem] with y hy
      rw [Real.norm_of_nonneg hy.1]
      exact hy.2
    have hpt : (fun y ↦ Real.exp (s * Θ y)) ≤ᵐ[μ] fun y ↦ 1 + Θ y * (Real.exp s - 1) := by
      filter_upwards [hΘ_mem] with y hy
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
        (sub_nonneg.mpr hy.2) hy.1 (by ring)
      have harg : (1 - Θ y) • (0 : ℝ) + (Θ y) • s = s * Θ y := by
        simp only [smul_eq_mul]
        ring
      rw [harg, Real.exp_zero] at hconv
      simp only [smul_eq_mul] at hconv
      linarith
    have hexp_int : Integrable (fun y ↦ Real.exp (s * Θ y)) μ := by
      have hexp_meas : Measurable (fun y ↦ Real.exp (s * Θ y)) :=
        Real.continuous_exp.measurable.comp
          (measurable_const.mul
            (((continuous_id.inner continuous_const).measurable.pow_const 2).div
              (measurable_norm.pow_const 2)))
      refine Integrable.of_bound hexp_meas.aestronglyMeasurable (Real.exp s) ?_
      filter_upwards [hΘ_mem] with y hy
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_of_le_one_right hs hy.2
    have hrhs_int : Integrable (fun y ↦ 1 + Θ y * (Real.exp s - 1)) μ :=
      (integrable_const (1 : ℝ)).add (hΘ_int.mul_const _)
    have hmean_Θ : ∫ y, Θ y ∂μ = 1 / (d : ℝ) := by
      have hid : ProbabilityTheory.HasLaw (id : EuclideanSpace ℝ (Fin d) → _) μ μ :=
        ⟨aemeasurable_id, Measure.map_id⟩
      rcases Nat.eq_or_lt_of_le hd with rfl | hd2
      · have hae1 := sq_inner_div_norm_sq_ae_eq_one_of_dim_one rfl ha hid
        simp only [id_eq] at hae1
        dsimp only [Θ]
        rw [integral_congr_ae hae1, integral_const, probReal_univ, one_smul]
        norm_num
      · have hbeta := hasLaw_sq_inner_div_norm_sq_betaMeasure hd2 ha hid
        simp only [id_eq] at hbeta
        have hα : (0 : ℝ) < 1 / 2 := by norm_num
        have hd' : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd2
        have hβ : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
        dsimp only [Θ]
        rw [integral_eq_div_of_hasLaw_betaMeasure hα hβ hbeta]
        have hd_ne : (d : ℝ) ≠ 0 := by positivity
        field_simp [hd_ne]
        ring
    rw [hfun_eq]
    calc ∫ y, Real.exp (s * Θ y) ∂μ
        ≤ ∫ y, (1 + Θ y * (Real.exp s - 1)) ∂μ := integral_mono_ae hexp_int hrhs_int hpt
      _ = (∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂μ) +
            ∫ y, Θ y * (Real.exp s - 1) ∂μ :=
          integral_add (integrable_const (1 : ℝ)) (hΘ_int.mul_const _)
      _ = 1 + (∫ y, Θ y ∂μ) * (Real.exp s - 1) := by
          rw [integral_const, probReal_univ, one_smul, integral_mul_const]
      _ = 1 + (Real.exp (lam * ‖v‖ ^ 2) - 1) / (d : ℝ) := by
          rw [hmean_Θ]
          dsimp only [s]
          ring

/-- **Random-direction quadratic sub-exponential conditional MGF bound
(`\label{lem:subg_random_direction_square}`, `\eqref{eq:subg_random_direction_square_mgf}`)**:
for `1 ≤ d`, `0 < σ`, `0 < lam ≤ 1 / (2 * σ ^ 2)`, conditional sub-Gaussian noise `e`, and
`u ~ stdGaussian` independent of `m ⊔ σ(e)`,
`Real.exp (lam * ⟪u ω, e ω⟫_ℝ ^ 2 / ‖u ω‖ ^ 2)` is integrable and satisfies
`P[fun ω ↦ Real.exp (lam * ⟪u ω, e ω⟫_ℝ ^ 2 / ‖u ω‖ ^ 2) | m] ≤ᵐ[P]
fun _ ↦ Real.exp (2 * lam * σ ^ 2 / (d : ℝ))`. -/
theorem condExp_exp_sq_inner_div_norm_sq_le {Ω : Type*} {d : ℕ}
    {m mΩ : MeasurableSpace Ω} {P : Measure Ω} (hm : m ≤ mΩ) [IsProbabilityMeasure P]
    (hd : 1 ≤ d) {e u : Ω → EuclideanSpace ℝ (Fin d)} {σ lam : ℝ} (hσ : 0 < σ)
    (he_meas : Measurable e) (hu_meas : Measurable u)
    (he_subg : ∀ l : ℝ, 0 < l → l < σ⁻¹ ^ 2 →
      Integrable (fun ω ↦ Real.exp (l * ‖e ω‖ ^ 2)) P ∧
        P[fun ω ↦ Real.exp (l * ‖e ω‖ ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp (l * σ ^ 2))
    (hu : ProbabilityTheory.HasLaw u (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hind : ProbabilityTheory.Indep
      (m ⊔ MeasurableSpace.comap e inferInstance)
      (MeasurableSpace.comap u inferInstance) P)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / (2 * σ ^ 2)) :
    Integrable (fun ω ↦ Real.exp (lam * ⟪u ω, e ω⟫_ℝ ^ 2 / ‖u ω‖ ^ 2)) P ∧
      P[fun ω ↦ Real.exp (lam * ⟪u ω, e ω⟫_ℝ ^ 2 / ‖u ω‖ ^ 2) | m] ≤ᵐ[P]
        fun _ ↦ Real.exp (2 * lam * σ ^ 2 / (d : ℝ)) := by
  have hlam_lt : lam < σ⁻¹ ^ 2 := by
    calc lam ≤ 1 / (2 * σ ^ 2) := hlam1
      _ < 1 / σ ^ 2 := one_div_lt_one_div_of_lt (by positivity) (by nlinarith [sq_pos_of_pos hσ])
      _ = σ⁻¹ ^ 2 := by rw [inv_pow, one_div]
  obtain ⟨hE_int, hE_ce⟩ := he_subg lam hlam0 hlam_lt
  let f : Ω → ℝ := fun ω ↦ Real.exp (lam * ⟪u ω, e ω⟫_ℝ ^ 2 / ‖u ω‖ ^ 2)
  have hf_meas : Measurable f :=
    Real.continuous_exp.measurable.comp
      ((((continuous_inner.measurable.comp (hu_meas.prodMk he_meas)).pow_const 2).const_mul lam).div
        (hu_meas.norm.pow_const 2))
  have hf_dom : ∀ ω, f ω ≤ Real.exp (lam * ‖e ω‖ ^ 2) := by
    intro ω
    dsimp only [f]
    apply Real.exp_le_exp.mpr
    by_cases hu0 : u ω = 0
    · simp only [hu0, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, norm_zero, zero_div]
      positivity
    · have hu2 : 0 < ‖u ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      have hcs : |⟪u ω, e ω⟫_ℝ| ≤ ‖u ω‖ * ‖e ω‖ := abs_real_inner_le_norm (u ω) (e ω)
      have hsq : ⟪u ω, e ω⟫_ℝ ^ 2 ≤ ‖u ω‖ ^ 2 * ‖e ω‖ ^ 2 := by
        rw [← sq_abs ⟪u ω, e ω⟫_ℝ, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      have hdiv : ⟪u ω, e ω⟫_ℝ ^ 2 / ‖u ω‖ ^ 2 ≤ ‖e ω‖ ^ 2 := by
        rw [div_le_iff₀ hu2]
        nlinarith
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdiv hlam0.le
  have hf_int : Integrable f P := by
    refine hE_int.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hf_dom ω
  refine ⟨hf_int, ?_⟩
  let m' : MeasurableSpace Ω := m ⊔ MeasurableSpace.comap e inferInstance
  have hm' : m' ≤ mΩ := sup_le hm he_meas.comap_le
  have he_m' : Measurable[m'] e := measurable_iff_comap_le.mpr le_sup_right
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ Real.exp (lam * ⟪p.2, p.1⟫_ℝ ^ 2 / ‖p.2‖ ^ 2)
  have hg_sm : StronglyMeasurable g :=
    (Real.continuous_exp.measurable.comp
      ((((continuous_snd.inner continuous_fst).measurable.pow_const 2).const_mul lam).div
        (measurable_snd.norm.pow_const 2))).stronglyMeasurable
  have hce' := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (μ := P) hm' he_m' hu_meas hind.symm hg_sm hf_int
  have hce'_le : P[f | m'] ≤ᵐ[P]
      fun ω ↦ 1 + (Real.exp (lam * ‖e ω‖ ^ 2) - 1) / (d : ℝ) := by
    filter_upwards [hce'] with ω hω
    change P[fun ω' ↦ g (e ω', u ω') | m'] ω ≤ _
    rw [hω, hu.map_eq]
    exact integral_exp_mul_sq_inner_div_norm_sq_stdGaussian_le hd hlam0.le (e ω)
  have hH_int : Integrable (fun ω ↦ 1 + (Real.exp (lam * ‖e ω‖ ^ 2) - 1) / (d : ℝ)) P :=
    (integrable_const (1 : ℝ)).add (((hE_int.sub (integrable_const 1))).div_const (d : ℝ))
  have htower : P[f | m] =ᵐ[P] P[P[f | m'] | m] :=
    (condExp_condExp_of_le (le_sup_left : m ≤ m') hm').symm
  have hmono := condExp_mono (m := m) integrable_condExp hH_int hce'_le
  have hadd : P[fun ω ↦ 1 + (Real.exp (lam * ‖e ω‖ ^ 2) - 1) / (d : ℝ) | m] =ᵐ[P]
      fun ω ↦ P[fun _ ↦ (1 : ℝ) | m] ω +
        P[fun ω' ↦ (Real.exp (lam * ‖e ω'‖ ^ 2) - 1) / (d : ℝ) | m] ω :=
    condExp_add (integrable_const (1 : ℝ)) ((hE_int.sub (integrable_const 1)).div_const _) m
  have hdiv : P[fun ω ↦ (Real.exp (lam * ‖e ω‖ ^ 2) - 1) / (d : ℝ) | m] =ᵐ[P]
      fun ω ↦ (d : ℝ)⁻¹ * P[fun ω' ↦ Real.exp (lam * ‖e ω'‖ ^ 2) - 1 | m] ω := by
    have hsm : (fun ω ↦ (Real.exp (lam * ‖e ω‖ ^ 2) - 1) / (d : ℝ)) =
        fun ω ↦ (d : ℝ)⁻¹ • (Real.exp (lam * ‖e ω‖ ^ 2) - 1) := by
      ext ω; rw [smul_eq_mul]; ring
    rw [hsm]
    exact (condExp_smul (m := m) (μ := P) (d : ℝ)⁻¹
      (fun ω ↦ Real.exp (lam * ‖e ω‖ ^ 2) - 1)).mono fun ω hω ↦ hω
  have hsub : P[fun ω ↦ Real.exp (lam * ‖e ω‖ ^ 2) - 1 | m] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ Real.exp (lam * ‖e ω'‖ ^ 2) | m] ω - P[fun _ ↦ (1 : ℝ) | m] ω :=
    condExp_sub hE_int (integrable_const (1 : ℝ)) m
  have hconst : P[fun _ : Ω ↦ (1 : ℝ) | m] = fun _ ↦ (1 : ℝ) := condExp_const hm (1 : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbound : 1 + (Real.exp (lam * σ ^ 2) - 1) / (d : ℝ) ≤
      Real.exp (2 * lam * σ ^ 2 / (d : ℝ)) := by
    have h1 := Real.add_one_le_exp ((Real.exp (lam * σ ^ 2) - 1) / (d : ℝ))
    have hx0 : 0 ≤ lam * σ ^ 2 := by positivity
    have hx1 : lam * σ ^ 2 ≤ 1 / 2 := by
      have hmul : lam * σ ^ 2 ≤ (1 / (2 * σ ^ 2)) * σ ^ 2 :=
        mul_le_mul_of_nonneg_right hlam1 (sq_nonneg σ)
      have heq : (1 / (2 * σ ^ 2)) * σ ^ 2 = 1 / 2 := by field_simp [hσ.ne']
      linarith
    have hlin := exp_sub_one_le_two_mul_of_mem_Icc hx0 hx1
    have harg : (Real.exp (lam * σ ^ 2) - 1) / (d : ℝ) ≤ 2 * lam * σ ^ 2 / (d : ℝ) := by
      rw [div_le_div_iff_of_pos_right hd_pos]
      linarith
    exact (by linarith : 1 + (Real.exp (lam * σ ^ 2) - 1) / (d : ℝ) ≤ _).trans
      (h1.trans (Real.exp_le_exp.mpr harg))
  filter_upwards [htower, hmono, hadd, hdiv, hsub, hE_ce] with ω ht hm1 ha hdv hsb hce
  have h_eq1 : P[f | m] ω ≤
    1 + (d : ℝ)⁻¹ * (P[fun ω' ↦ Real.exp (lam * ‖e ω'‖ ^ 2) | m] ω - 1) := by
    calc P[f | m] ω
        = P[P[f | m'] | m] ω := ht
      _ ≤ P[fun ω' ↦ 1 + (Real.exp (lam * ‖e ω'‖ ^ 2) - 1) / (d : ℝ) | m] ω := hm1
      _ = P[fun _ ↦ (1 : ℝ) | m] ω +
            P[fun ω' ↦ (Real.exp (lam * ‖e ω'‖ ^ 2) - 1) / (d : ℝ) | m] ω := ha
      _ = 1 + (d : ℝ)⁻¹ * (P[fun ω' ↦ Real.exp (lam * ‖e ω'‖ ^ 2) | m] ω - 1) := by
          rw [hdv, hsb, hconst]
  have h_eq2 : 1 + (d : ℝ)⁻¹ * (P[fun ω' ↦ Real.exp (lam * ‖e ω'‖ ^ 2) | m] ω - 1) ≤
      1 + (Real.exp (lam * σ ^ 2) - 1) / (d : ℝ) := by
    have : (d : ℝ)⁻¹ * (P[fun ω' ↦ Real.exp (lam * ‖e ω'‖ ^ 2) | m] ω - 1) ≤
        (d : ℝ)⁻¹ * (Real.exp (lam * σ ^ 2) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hd_pos.le)
    linarith [show (d : ℝ)⁻¹ * (Real.exp (lam * σ ^ 2) - 1) =
      (Real.exp (lam * σ ^ 2) - 1) / (d : ℝ) by ring]
  exact h_eq1.trans (h_eq2.trans hbound)

private lemma integral_exp_sum_range_sq_inner_le {Ω : Type*} {d : ℕ}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (hd : 1 ≤ d) {K : ℕ} {w : ℕ → ℝ} (hw : ∀ k < K, 0 ≤ w k)
    {e u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ lam : ℝ} (hσ : 0 < σ)
    (he_meas : ∀ k < K, Measurable[ℱ (k + 1)] (e k))
    (hu_meas : ∀ k < K, Measurable[ℱ (k + 1)] (u k))
    (hu_law : ∀ k < K,
      ProbabilityTheory.HasLaw (u k) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ∀ k < K, ProbabilityTheory.Indep
      (ℱ k ⊔ MeasurableSpace.comap (e k) inferInstance)
      (MeasurableSpace.comap (u k) inferInstance) P)
    (he_subg : ∀ k < K, ∀ l : ℝ, 0 < l → l < σ⁻¹ ^ 2 →
      Integrable (fun ω ↦ Real.exp (l * ‖e k ω‖ ^ 2)) P ∧
        P[fun ω ↦ Real.exp (l * ‖e k ω‖ ^ 2) | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp (l * σ ^ 2))
    (hlam0 : 0 < lam) (hlam_bd : ∀ k < K, lam * w k ≤ 1 / (2 * σ ^ 2)) :
    ∀ n ≤ K,
      Integrable (fun ω ↦ Real.exp (∑ k ∈ Finset.range n,
        lam * w k * (⟪u k ω, e k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2))) P ∧
      ∫ ω, Real.exp (∑ k ∈ Finset.range n,
        lam * w k * (⟪u k ω, e k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2)) ∂P ≤
        Real.exp (∑ k ∈ Finset.range n, 2 * (lam * w k) * σ ^ 2 / (d : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty, Real.exp_zero]
    refine ⟨integrable_const (1 : ℝ), ?_⟩
    rw [integral_const, probReal_univ, one_smul]
  | succ n ih =>
    intro hn
    have hn_le : n ≤ K := Nat.le_of_succ_le hn
    have hn_lt : n < K := hn
    obtain ⟨hPn_int, hPn_bd⟩ := ih hn_le
    let Pn : Ω → ℝ := fun ω ↦ Real.exp (∑ k ∈ Finset.range n,
      lam * w k * (⟪u k ω, e k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2))
    let Qn : Ω → ℝ := fun ω ↦ Real.exp (lam * w n * (⟪u n ω, e n ω⟫_ℝ ^ 2 / ‖u n ω‖ ^ 2))
    have hPn_sm : StronglyMeasurable[ℱ n] Pn := by
      have hterm : ∀ k ∈ Finset.range n, Measurable[ℱ n]
          (fun ω ↦ lam * w k * (⟪u k ω, e k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2)) := by
        intro k hk
        have hk_lt : k < n := Finset.mem_range.mp hk
        have hkK : k < K := hk_lt.trans hn_lt
        have hle : ℱ (k + 1) ≤ ℱ n := ℱ.mono hk_lt
        have huk := (hu_meas k hkK).mono hle le_rfl
        have hek := (he_meas k hkK).mono hle le_rfl
        exact measurable_const.mul
          ((((continuous_pow 2).measurable.comp
            (continuous_inner.measurable.comp (huk.prodMk hek))).div
              ((continuous_pow 2).measurable.comp (continuous_norm.measurable.comp huk))))
      exact (Real.continuous_exp.measurable.comp
        (Finset.measurable_sum (Finset.range n) hterm)).stronglyMeasurable
    have hQn_pair : Integrable Qn P ∧
        P[Qn | ℱ n] ≤ᵐ[P] fun _ ↦ Real.exp (2 * (lam * w n) * σ ^ 2 / (d : ℝ)) := by
      rcases eq_or_lt_of_le (hw n hn_lt) with hwn0 | hwn_pos
      · have hQn_eq : Qn = fun _ ↦ (1 : ℝ) := by
          ext ω; dsimp only [Qn]; rw [← hwn0, mul_zero, zero_mul, Real.exp_zero]
        rw [hQn_eq]
        refine ⟨integrable_const (1 : ℝ), ?_⟩
        rw [condExp_const (ℱ.le n) (1 : ℝ), ← hwn0]
        refine ae_of_all _ fun _ ↦ ?_
        norm_num
      · have hln_pos : 0 < lam * w n := mul_pos hlam0 hwn_pos
        have hce := condExp_exp_sq_inner_div_norm_sq_le (ℱ.le n) hd hσ
          ((he_meas n hn_lt).mono (ℱ.le (n + 1)) le_rfl)
          ((hu_meas n hn_lt).mono (ℱ.le (n + 1)) le_rfl)
          (he_subg n hn_lt) (hu_law n hn_lt) (hindep n hn_lt) hln_pos (hlam_bd n hn_lt)
        have hQn_eq : Qn = fun ω ↦ Real.exp ((lam * w n) * ⟪u n ω, e n ω⟫_ℝ ^ 2 / ‖u n ω‖ ^ 2) := by
          ext ω; dsimp only [Qn]; congr 1; ring
        rwa [hQn_eq]
    obtain ⟨hQn_int, hQn_ce⟩ := hQn_pair
    have hprod_int : Integrable (fun ω ↦ Pn ω * Qn ω) P :=
      integrable_mul_of_nonneg_condExp_le (ℱ.le n) hPn_sm (fun _ ↦ (Real.exp_pos _).le) hPn_int
        (fun _ ↦ (Real.exp_pos _).le) hQn_int (Real.exp_pos _).le hQn_ce
    have hsplit : (fun ω ↦ Real.exp (∑ k ∈ Finset.range (n + 1),
        lam * w k * (⟪u k ω, e k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2))) = fun ω ↦ Pn ω * Qn ω := by
      ext ω
      dsimp only [Pn, Qn]
      rw [Finset.sum_range_succ, Real.exp_add]
    rw [hsplit]
    refine ⟨hprod_int, ?_⟩
    have hpull := condExp_mul_of_stronglyMeasurable_left hPn_sm hprod_int hQn_int
    change P[fun ω ↦ Pn ω * Qn ω | ℱ n] =ᵐ[P] fun ω ↦ Pn ω * P[Qn | ℱ n] ω at hpull
    let M : ℝ := Real.exp (2 * (lam * w n) * σ ^ 2 / (d : ℝ))
    have hle_ae : P[fun ω ↦ Pn ω * Qn ω | ℱ n] ≤ᵐ[P] fun ω ↦ Pn ω * M := by
      filter_upwards [hpull, hQn_ce] with ω hp hce
      rw [hp]
      exact mul_le_mul_of_nonneg_left hce (Real.exp_pos _).le
    calc ∫ ω, Pn ω * Qn ω ∂P
        = ∫ ω, P[fun ω' ↦ Pn ω' * Qn ω' | ℱ n] ω ∂P := (integral_condExp (ℱ.le n)).symm
      _ ≤ ∫ ω, Pn ω * M ∂P :=
          integral_mono_ae integrable_condExp (hPn_int.mul_const M) hle_ae
      _ = (∫ ω, Pn ω ∂P) * M := integral_mul_const M Pn
      _ ≤ Real.exp (∑ k ∈ Finset.range n, 2 * (lam * w k) * σ ^ 2 / (d : ℝ)) * M :=
          mul_le_mul_of_nonneg_right hPn_bd (Real.exp_pos _).le
      _ = Real.exp (∑ k ∈ Finset.range (n + 1), 2 * (lam * w k) * σ ^ 2 / (d : ℝ)) := by
          dsimp only [M]
          rw [← Real.exp_add, Finset.sum_range_succ]

/-- **Sequential weighted random-direction quadratic sub-exponential bound
(`\label{lem:subg_random_direction_square}`, `\eqref{eq:subg_weighted_quadratic}`)**:
for `1 ≤ d`, `1 ≤ K`, `δ ∈ (0, 1)`, `0 < σ`, nonnegative weights `w : ℕ → ℝ`, and adapted
processes `e, u` where at each step `k < K`, `u k ~ stdGaussian` is independent of `ℱ k ⊔ σ(e k)`
and `e k` satisfies the conditional sub-Gaussian bound given `ℱ k`, with probability at least
`1 - δ`,
`∑ k ∈ Finset.range K, w k * (⟪u k ω, e k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2) ≤
  2 * σ ^ 2 / d * (∑ k ∈ Finset.range K, w k) + 2 * σ ^ 2 * w_max * log (1 / δ)`. -/
theorem measureReal_sum_weighted_sq_inner_div_norm_sq_le {Ω : Type*} {d K : ℕ}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (hd : 1 ≤ d) (hK : 1 ≤ K) {δ σ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hσ : 0 < σ) {w : ℕ → ℝ} (hw : ∀ k < K, 0 ≤ w k)
    {e u : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (he_meas : ∀ k < K, Measurable[ℱ (k + 1)] (e k))
    (hu_meas : ∀ k < K, Measurable[ℱ (k + 1)] (u k))
    (hu_law : ∀ k < K,
      ProbabilityTheory.HasLaw (u k) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ∀ k < K, ProbabilityTheory.Indep
      (ℱ k ⊔ MeasurableSpace.comap (e k) inferInstance)
      (MeasurableSpace.comap (u k) inferInstance) P)
    (he_subg : ∀ k < K, ∀ l : ℝ, 0 < l → l < σ⁻¹ ^ 2 →
      Integrable (fun ω ↦ Real.exp (l * ‖e k ω‖ ^ 2)) P ∧
        P[fun ω ↦ Real.exp (l * ‖e k ω‖ ^ 2) | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp (l * σ ^ 2)) :
    1 - δ ≤ P.real {ω | ∑ k ∈ Finset.range K, w k * (⟪u k ω, e k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2) ≤
      2 * σ ^ 2 / (d : ℝ) * (∑ k ∈ Finset.range K, w k) +
        2 * σ ^ 2 * ((Finset.range K).sup' (Finset.nonempty_range_iff.mpr (by omega)) w) *
          Real.log (1 / δ)} := by
  have hK_ne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  let wmax : ℝ := (Finset.range K).sup' hK_ne w
  let W : ℝ := ∑ k ∈ Finset.range K, w k
  let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range K, w k * (⟪u k ω, e k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2)
  have hwmax_nn : 0 ≤ wmax := by
    have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr hK
    exact (hw 0 hK).trans (Finset.le_sup' w h0)
  have _hW_nn : 0 ≤ W := Finset.sum_nonneg fun k hk ↦ hw k (Finset.mem_range.mp hk)
  have hS_meas : Measurable S := by
    refine Finset.measurable_sum (Finset.range K) fun k hk ↦ ?_
    have hkK : k < K := Finset.mem_range.mp hk
    have huk := (hu_meas k hkK).mono (ℱ.le (k + 1)) le_rfl
    have hek := (he_meas k hkK).mono (ℱ.le (k + 1)) le_rfl
    exact measurable_const.mul
      (((continuous_inner.measurable.comp (huk.prodMk hek)).pow_const 2).div
        (huk.norm.pow_const 2))
  rcases eq_or_lt_of_le hwmax_nn with hwmax0 | hwmax_pos
  · have hwk0 : ∀ k ∈ Finset.range K, w k = 0 := fun k hk ↦
      le_antisymm ((Finset.le_sup' w hk).trans hwmax0.symm.le) (hw k (Finset.mem_range.mp hk))
    have hW0 : W = 0 := Finset.sum_eq_zero hwk0
    have hS0 : ∀ ω, S ω = 0 := fun ω ↦ Finset.sum_eq_zero fun k hk ↦ by rw [hwk0 k hk, zero_mul]
    have huniv : {ω | S ω ≤ 2 * σ ^ 2 / (d : ℝ) * W + 2 * σ ^ 2 * wmax * Real.log (1 / δ)} =
        Set.univ := by
      ext ω
      simp [hS0 ω, hW0, ← hwmax0]
    rw [huniv, probReal_univ]
    linarith
  · let lam : ℝ := 1 / (2 * σ ^ 2 * wmax)
    have hlam0 : 0 < lam := by dsimp only [lam]; positivity
    have hlam_bd : ∀ k < K, lam * w k ≤ 1 / (2 * σ ^ 2) := by
      intro k hk
      have hwk_le : w k ≤ wmax := Finset.le_sup' w (Finset.mem_range.mpr hk)
      calc lam * w k ≤ lam * wmax := mul_le_mul_of_nonneg_left hwk_le hlam0.le
        _ = 1 / (2 * σ ^ 2) := by
          dsimp only [lam]
          field_simp [hσ.ne', hwmax_pos.ne']
    obtain ⟨hE_int, hE_bd⟩ := integral_exp_sum_range_sq_inner_le hd hw hσ he_meas hu_meas
      hu_law hindep he_subg hlam0 hlam_bd K le_rfl
    have hexp_sum_eq : (fun ω ↦ Real.exp (∑ k ∈ Finset.range K,
        lam * w k * (⟪u k ω, e k ω⟫_ℝ ^ 2 / ‖u k ω‖ ^ 2))) = fun ω ↦ Real.exp (lam * S ω) := by
      ext ω
      congr 1
      dsimp only [S]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hrhs_eq : ∑ k ∈ Finset.range K, 2 * (lam * w k) * σ ^ 2 / (d : ℝ) =
        2 * lam * σ ^ 2 / (d : ℝ) * W := by
      dsimp only [W]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp_sum_eq] at hE_int hE_bd
    rw [hrhs_eq] at hE_bd
    let q : ℝ := 2 * σ ^ 2 / (d : ℝ) * W + 2 * σ ^ 2 * wmax * Real.log (1 / δ)
    have hsub : {ω | q < S ω} ⊆ {ω | Real.exp (lam * q) ≤ Real.exp (lam * S ω)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le hlam0.le)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ (Real.exp_pos _).le)
      hE_int (Real.exp (lam * q))
    have htail : P.real {ω | q < S ω} ≤ δ := by
      calc P.real {ω | q < S ω}
          ≤ P.real {ω | Real.exp (lam * q) ≤ Real.exp (lam * S ω)} :=
            measureReal_mono hsub
        _ ≤ (∫ ω, Real.exp (lam * S ω) ∂P) / Real.exp (lam * q) := by
            rw [measureReal_def, le_div_iff₀ (Real.exp_pos _), mul_comm]
            exact hmarkov
        _ ≤ Real.exp (2 * lam * σ ^ 2 / (d : ℝ) * W) / Real.exp (lam * q) :=
            div_le_div_of_nonneg_right hE_bd (Real.exp_pos _).le
        _ = Real.exp (2 * lam * σ ^ 2 / (d : ℝ) * W - lam * q) := by
            rw [Real.exp_sub]
        _ = δ := by
            have harg : 2 * lam * σ ^ 2 / (d : ℝ) * W - lam * q = -Real.log (1 / δ) := by
              dsimp only [q, lam]
              field_simp [hσ.ne', hwmax_pos.ne']
              ring
            rw [harg, one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
    have hnull : NullMeasurableSet {ω | q < S ω} P :=
      (hS_meas.aemeasurable.nullMeasurable measurableSet_Ioi)
    have hcompl : ({ω | S ω ≤ q} : Set Ω) = {ω | q < S ω}ᶜ := by
      ext ω; simp
    rw [show ({ω | S ω ≤ 2 * σ ^ 2 / (d : ℝ) * W + 2 * σ ^ 2 * wmax * Real.log (1 / δ)} : Set Ω) =
        {ω | S ω ≤ q} from rfl, hcompl, probReal_compl_eq_one_sub₀ hnull]
    linarith

end RandomDirectionSquare

end Papers.arxiv_2605_26547

end
