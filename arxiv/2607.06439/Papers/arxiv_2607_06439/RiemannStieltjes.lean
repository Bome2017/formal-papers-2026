module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, Â. Macedo, "On a
   measure-theoretic reading of $\beta$-Gr\"uss-type inequalities", arXiv:2607.06439,
   https://arxiv.org/abs/2607.06439, DOI: https://doi.org/10.1007/s40324-026-00441-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.06439/README.md.
-/

public import Papers.arxiv_2607_06439.BetaGruss
public import PaperLib.Probability.Moments.Gruss
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# The Riemann--Stieltjes $\beta$-Integral, Measure Domination, and Sharp Gr\"uss Bounds

This module formalizes Section 5 (results and proofs, lines 1445--1799) of
`beta_revised.tex` under standard Lean axioms:
- The purely atomic Riemann--Stieltjes $\beta$-measure $\nu_u$ decomposed via positive and negative
  orbit-increment measures `rsPosMeasure` and `rsNegMeasure`, the integral $\int_a^b f\,d_\beta u$,
  orbit limits $\ell_b = \lim_{k \to \infty} u(\beta^k(b))$ and
  $\ell_a = \lim_{k \to \infty} u(\beta^k(a))$, and the telescoping total mass identity
  $\nu_u([a, b]_\beta) = u(b) - u(a) - (\ell_b - \ell_a)$.
- Proposition `prop:RS-positive-case` and Corollary `cor:RS-positive-gruss`: when $\nu_u$ is a
  finite positive measure with $0 < \nu_u([a, b]_\beta) < \infty$, normalization to $P_u$
  identifies $T_u(f, g) = \mathrm{Cov}_{P_u}(f, g)$ and yields the $\kappa(P_u)$, $1/4$, and
  $L^1$/$L^2$ pre-Gr\"uss bounds.
- Lemma `lem:total-variation-domination` (`signedMeasure_abs_integral_le_totalVariation`) and
  Proposition `prop:lipschitz-RS`: equivalence between the $\beta$-$L$-Lipschitz condition on
  $[a, b]_\beta$ and total variation domination $|\nu_u| \le L \mu_\beta$.
- Theorem `thm:RS-beta-gruss-centred`: upper bounds
  $2 L \kappa_\beta (M - m)(b - a) \le \frac{1}{2} L (M - m)(b - a)$ and fixed-grid optimality of
  the coefficient $2\kappa_\beta$ via compact subset-sum realization of $\kappa_\beta$.

## Main declarations

- `Papers.«arxiv-2607.06439».signedMeasure_abs_integral_le_totalVariation`:
  Lemma `lem:total-variation-domination`.
- `Papers.«arxiv-2607.06439».BetaGrid.rsPosMeasure`,
  `Papers.«arxiv-2607.06439».BetaGrid.rsNegMeasure`,
  `Papers.«arxiv-2607.06439».BetaGrid.HasFiniteRSVariation`,
  `Papers.«arxiv-2607.06439».BetaGrid.rsBetaMeasure`,
  `Papers.«arxiv-2607.06439».BetaGrid.rsBetaIntegral`:
  Riemann--Stieltjes $\beta$-measure $\nu_u$ and integral $\int_a^b f(x)\,d_\beta u(x)$.
- `Papers.«arxiv-2607.06439».BetaGrid.exists_orbit_tendsto_and_rsBetaMeasure_gridSet`:
  existence of orbit limits $\ell_b, \ell_a$ and telescoping total mass formula.
- `Papers.«arxiv-2607.06439».BetaGrid.rsProbMeasure`,
  `Papers.«arxiv-2607.06439».BetaGrid.rsChebyshev`,
  `Papers.«arxiv-2607.06439».BetaGrid.rsChebyshev_eq_covariance`,
  `Papers.«arxiv-2607.06439».BetaGrid.rs_positive_gruss_inequality`,
  `Papers.«arxiv-2607.06439».BetaGrid.rs_positive_pre_gruss_L1`,
  `Papers.«arxiv-2607.06439».BetaGrid.rs_positive_pre_gruss_L2`:
  Proposition `prop:RS-positive-case` and Corollary `cor:RS-positive-gruss`.
- `Papers.«arxiv-2607.06439».BetaGrid.IsBetaLipschitzOnGrid`,
  `Papers.«arxiv-2607.06439».BetaGrid.rsBetaMeasure_totalVariation_le_of_isBetaLipschitzOnGrid`,
  `Papers.«arxiv-2607.06439».BetaGrid.abs_rsBetaIntegral_le_of_isBetaLipschitzOnGrid`,
  `Papers.«arxiv-2607.06439».BetaGrid.isBetaLipschitzOnGrid_of_totalVariation_le`:
  Proposition `prop:lipschitz-RS` (forward and converse).
- `Papers.«arxiv-2607.06439».BetaGrid.abs_rsBetaIntegral_sub_centred_le`,
  `Papers.«arxiv-2607.06439».BetaGrid.exists_gridSet_event_betaKappa`,
  `Papers.«arxiv-2607.06439».BetaGrid.exists_optimal_lipschitz_rs_witness`,
  `Papers.«arxiv-2607.06439».BetaGrid.isLeast_rs_beta_gruss_centred_coeff`:
  Theorem `thm:RS-beta-gruss-centred` (upper bounds and fixed-grid optimality).

## Source correspondence

Source file: `beta_revised.tex` (Section 5, lines 1445--1799).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2607_06439

/-! ### Lemma `lem:total-variation-domination`: Total-variation domination -/

/-- Lemma `lem:total-variation-domination`: for any signed measure $\nu$ on a measurable space
and any real-valued function $f$, $|\int f\,d\nu| \le \int |f|\,d|\nu|$. -/
theorem signedMeasure_abs_integral_le_totalVariation {α : Type*} [MeasurableSpace α]
    (ν : MeasureTheory.SignedMeasure α) (f : α → ℝ) :
    |∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; ν]| ≤
      ∫ x, |f x| ∂(MeasureTheory.SignedMeasure.totalVariation ν) := by
  have h := MeasureTheory.VectorMeasure.norm_integral_le_integral_norm
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := ν) (f := f)
  have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le _ _
  rw [Real.norm_eq_abs, ← MeasureTheory.SignedMeasure.totalVariation_eq_variation] at h
  simp_rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_left (integral_nonneg fun _ ↦ abs_nonneg _) hB)

private lemma hasSum_sum_elim {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f g : ℕ → M} {a b : M} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (Sum.elim f g) (a + b) := by
  have h1 : HasSum (Sum.elim f (fun _ : ℕ ↦ (0 : M))) a :=
    (Sum.inl_injective.hasSum_iff (by rintro (k | k) hk <;> simp at hk ⊢)).mp hf
  have h2 : HasSum (Sum.elim (fun _ : ℕ ↦ (0 : M)) g) b :=
    (Sum.inr_injective.hasSum_iff (by rintro (k | k) hk <;> simp at hk ⊢)).mp hg
  convert h1.add h2 using 1
  ext (k | k) <;> simp

private lemma ofReal_add_ofReal_neg (x : ℝ) :
    ENNReal.ofReal x + ENNReal.ofReal (-x) = ENNReal.ofReal |x| := by
  rcases le_total 0 x with hx | hx
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · rw [ENNReal.ofReal_of_nonpos hx, zero_add, abs_of_nonpos hx]

private lemma toReal_ofReal_sub_ofReal_neg (x : ℝ) :
    (ENNReal.ofReal x).toReal - (ENNReal.ofReal (-x)).toReal = x := by
  rcases le_total 0 x with hx | hx
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx), ENNReal.toReal_ofReal hx,
      ENNReal.toReal_zero, sub_zero]
  · rw [ENNReal.ofReal_of_nonpos hx, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (neg_nonneg.mpr hx), zero_sub, neg_neg]

private lemma summable_toReal_ofReal_of_summable_abs {f : ℕ → ℝ}
    (hf : Summable (fun k ↦ |f k|)) : Summable (fun k ↦ (ENNReal.ofReal (f k)).toReal) :=
  Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
    (fun k ↦ by
      rcases le_total 0 (f k) with h | h
      · rw [ENNReal.toReal_ofReal h]; exact le_abs_self _
      · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero]; exact abs_nonneg _) hf

private lemma tsum_ofReal_ne_top_of_summable_abs {f : ℕ → ℝ}
    (hf : Summable (fun k ↦ |f k|)) : (∑' k : ℕ, ENNReal.ofReal (f k)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_
    (tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (le_abs_self _))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hf]; exact ENNReal.ofReal_ne_top

private lemma tsum_toReal_ofReal_sub_neg {f : ℕ → ℝ} (hf : Summable (fun k ↦ |f k|)) :
    (∑' k, (ENNReal.ofReal (f k)).toReal) - (∑' k, (ENNReal.ofReal (-f k)).toReal) = ∑' k, f k := by
  have hf' : Summable (fun k ↦ |-f k|) := by simpa only [abs_neg] using hf
  rw [← (summable_toReal_ofReal_of_summable_abs hf).tsum_sub
    (summable_toReal_ofReal_of_summable_abs hf')]
  simp_rw [toReal_ofReal_sub_ofReal_neg]

namespace BetaGrid

variable (G : BetaGrid)

/-! ### Section 5.1: Riemann--Stieltjes $\beta$-measure $\nu_u$ and telescoping mass -/

/-- Positive-increment atomic measure $\nu_u^+$ along the right and left $\beta$-orbits. -/
noncomputable def rsPosMeasure (u : ℝ → ℝ) : Measure ℝ :=
  (Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (u (G.rightNode k) - u (G.rightNode (k + 1))) •
      Measure.dirac (G.rightNode k)) +
  (Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (u (G.leftNode (k + 1)) - u (G.leftNode k)) •
      Measure.dirac (G.leftNode k))

/-- Negative-increment atomic measure $\nu_u^-$ along the right and left $\beta$-orbits. -/
noncomputable def rsNegMeasure (u : ℝ → ℝ) : Measure ℝ :=
  (Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (-(u (G.rightNode k) - u (G.rightNode (k + 1)))) •
      Measure.dirac (G.rightNode k)) +
  (Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (-(u (G.leftNode (k + 1)) - u (G.leftNode k))) •
      Measure.dirac (G.leftNode k))

/-- Absolute summability of the orbit increments of $u$ along $[a, b]_\beta$. -/
def HasFiniteRSVariation (u : ℝ → ℝ) : Prop :=
  Summable (fun k : ℕ ↦ |u (G.rightNode k) - u (G.rightNode (k + 1))|) ∧
    Summable (fun k : ℕ ↦ |u (G.leftNode (k + 1)) - u (G.leftNode k)|)

theorem hasFiniteRSVariation_def (u : ℝ → ℝ) :
    G.HasFiniteRSVariation u ↔
      Summable (fun k : ℕ ↦ |u (G.rightNode k) - u (G.rightNode (k + 1))|) ∧
        Summable (fun k : ℕ ↦ |u (G.leftNode (k + 1)) - u (G.leftNode k)|) :=
  Iff.rfl

theorem rsPosMeasure_apply (u : ℝ → ℝ) (s : Set ℝ) :
    G.rsPosMeasure u s =
      (∑' k : ℕ, ENNReal.ofReal (u (G.rightNode k) - u (G.rightNode (k + 1))) *
        Measure.dirac (G.rightNode k) s) +
      (∑' k : ℕ, ENNReal.ofReal (u (G.leftNode (k + 1)) - u (G.leftNode k)) *
        Measure.dirac (G.leftNode k) s) := by
  simp [rsPosMeasure, Measure.sum_apply_of_countable]

theorem rsNegMeasure_apply (u : ℝ → ℝ) (s : Set ℝ) :
    G.rsNegMeasure u s =
      (∑' k : ℕ, ENNReal.ofReal (-(u (G.rightNode k) - u (G.rightNode (k + 1)))) *
        Measure.dirac (G.rightNode k) s) +
      (∑' k : ℕ, ENNReal.ofReal (-(u (G.leftNode (k + 1)) - u (G.leftNode k))) *
        Measure.dirac (G.leftNode k) s) := by
  simp [rsNegMeasure, Measure.sum_apply_of_countable]

theorem rsPosMeasure_add_rsNegMeasure_apply (u : ℝ → ℝ) (s : Set ℝ) :
    (G.rsPosMeasure u + G.rsNegMeasure u) s =
      (∑' k : ℕ, ENNReal.ofReal |u (G.rightNode k) - u (G.rightNode (k + 1))| *
        Measure.dirac (G.rightNode k) s) +
      (∑' k : ℕ, ENNReal.ofReal |u (G.leftNode (k + 1)) - u (G.leftNode k)| *
        Measure.dirac (G.leftNode k) s) := by
  rw [add_apply, G.rsPosMeasure_apply, G.rsNegMeasure_apply]
  have hr : ∀ (f : ℕ → ℝ) (x : ℕ → ℝ),
      (∑' k : ℕ, ENNReal.ofReal (f k) * Measure.dirac (x k) s) +
      (∑' k : ℕ, ENNReal.ofReal (-f k) * Measure.dirac (x k) s) =
      ∑' k : ℕ, ENNReal.ofReal |f k| * Measure.dirac (x k) s := fun f x ↦ by
    rw [← tsum_add]; exact tsum_congr fun k ↦ by rw [← add_mul, ofReal_add_ofReal_neg]
  calc _ = ((∑' k : ℕ, ENNReal.ofReal (u (G.rightNode k) - u (G.rightNode (k + 1))) *
            Measure.dirac (G.rightNode k) s) +
          (∑' k : ℕ, ENNReal.ofReal (-(u (G.rightNode k) - u (G.rightNode (k + 1)))) *
            Measure.dirac (G.rightNode k) s)) +
        ((∑' k : ℕ, ENNReal.ofReal (u (G.leftNode (k + 1)) - u (G.leftNode k)) *
            Measure.dirac (G.leftNode k) s) +
          (∑' k : ℕ, ENNReal.ofReal (-(u (G.leftNode (k + 1)) - u (G.leftNode k))) *
            Measure.dirac (G.leftNode k) s)) := by ac_rfl
    _ = _ := by rw [hr _ G.rightNode, hr _ G.leftNode]

@[simp]
theorem rsPosMeasure_compl_gridSet (u : ℝ → ℝ) : G.rsPosMeasure u G.gridSetᶜ = 0 := by
  rw [G.rsPosMeasure_apply]
  simp [Measure.dirac_apply' _ G.measurableSet_gridSet.compl,
    G.rightNode_mem_gridSet, G.leftNode_mem_gridSet]

@[simp]
theorem rsNegMeasure_compl_gridSet (u : ℝ → ℝ) : G.rsNegMeasure u G.gridSetᶜ = 0 := by
  rw [G.rsNegMeasure_apply]
  simp [Measure.dirac_apply' _ G.measurableSet_gridSet.compl,
    G.rightNode_mem_gridSet, G.leftNode_mem_gridSet]

private lemma rsPosMeasure_add_rsNegMeasure_univ_lt_top {u : ℝ → ℝ}
    (hu : G.HasFiniteRSVariation u) : (G.rsPosMeasure u + G.rsNegMeasure u) Set.univ < ⊤ := by
  rw [G.rsPosMeasure_add_rsNegMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hu.1,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hu.2]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- Under finite Riemann--Stieltjes variation, $\nu_u^+$ is a finite measure. -/
theorem isFiniteMeasure_rsPosMeasure {u : ℝ → ℝ} (hu : G.HasFiniteRSVariation u) :
    IsFiniteMeasure (G.rsPosMeasure u) where
  measure_univ_lt_top := by
    have hlt := G.rsPosMeasure_add_rsNegMeasure_univ_lt_top hu
    rw [add_apply] at hlt; exact lt_of_le_of_lt le_self_add hlt

/-- Under finite Riemann--Stieltjes variation, $\nu_u^-$ is a finite measure. -/
theorem isFiniteMeasure_rsNegMeasure {u : ℝ → ℝ} (hu : G.HasFiniteRSVariation u) :
    IsFiniteMeasure (G.rsNegMeasure u) where
  measure_univ_lt_top := by
    have hlt := G.rsPosMeasure_add_rsNegMeasure_univ_lt_top hu
    rw [add_apply] at hlt; exact lt_of_le_of_lt le_add_self hlt

/-- The Riemann--Stieltjes $\beta$-measure $\nu_u = \nu_u^+ - \nu_u^-$ on $\mathbb{R}$. -/
noncomputable def rsBetaMeasure (u : ℝ → ℝ) : MeasureTheory.SignedMeasure ℝ := by
  classical
  exact if hu : G.HasFiniteRSVariation u then
    have := G.isFiniteMeasure_rsPosMeasure hu
    have := G.isFiniteMeasure_rsNegMeasure hu
    (G.rsPosMeasure u).toSignedMeasure - (G.rsNegMeasure u).toSignedMeasure
  else 0

theorem rsBetaMeasure_eq_sub {u : ℝ → ℝ} (hu : G.HasFiniteRSVariation u) :
    let := G.isFiniteMeasure_rsPosMeasure hu
    let := G.isFiniteMeasure_rsNegMeasure hu
    G.rsBetaMeasure u =
      (G.rsPosMeasure u).toSignedMeasure - (G.rsNegMeasure u).toSignedMeasure := by
  classical
  simp only [rsBetaMeasure]; exact dite_eq_left hu

theorem rsBetaMeasure_apply_of_measurableSet {u : ℝ → ℝ} (hu : G.HasFiniteRSVariation u)
    {s : Set ℝ} (hs : MeasurableSet s) :
    G.rsBetaMeasure u s = (G.rsPosMeasure u).real s - (G.rsNegMeasure u).real s := by
  have := G.isFiniteMeasure_rsPosMeasure hu
  have := G.isFiniteMeasure_rsNegMeasure hu
  rw [G.rsBetaMeasure_eq_sub hu, Measure.toSignedMeasure_sub_apply hs]

/-- The Riemann--Stieltjes $\beta$-integral
$\int_a^b f\,d_\beta u = \int f\,d\nu_u^+ - \int f\,d\nu_u^-$. -/
noncomputable def rsBetaIntegral (u f : ℝ → ℝ) : ℝ :=
  ∫ x, f x ∂(G.rsPosMeasure u) - ∫ x, f x ∂(G.rsNegMeasure u)

theorem rsBetaIntegral_def (u f : ℝ → ℝ) :
    G.rsBetaIntegral u f = ∫ x, f x ∂(G.rsPosMeasure u) - ∫ x, f x ∂(G.rsNegMeasure u) := by
  rw [rsBetaIntegral]

private lemma dirac_leftNode_singleton_rightNode_eq_zero (hsb : G.s₀ < G.b) (k n : ℕ) :
    Measure.dirac (G.leftNode n) {G.rightNode k} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hne : G.rightNode k ≠ G.leftNode n := by
    linarith [G.s₀_lt_rightNode_of_lt hsb k, G.leftNode_le_s₀ n]
  simp [hne]

private lemma dirac_rightNode_singleton_leftNode_eq_zero (has : G.a < G.s₀) (k n : ℕ) :
    Measure.dirac (G.rightNode n) {G.leftNode k} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hne : G.leftNode k ≠ G.rightNode n := by
    linarith [G.leftNode_lt_s₀_of_lt has k, G.s₀_le_rightNode n]
  simp [hne]

private lemma dirac_rightNode_singleton_rightNode (hsb : G.s₀ < G.b) (k n : ℕ) :
    Measure.dirac (G.rightNode n) {G.rightNode k} = if n = k then 1 else 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases hnk : n = k
  · subst hnk; simp
  · simp [hnk, (G.strictAnti_rightNode_of_lt hsb).injective.ne (Ne.symm hnk)]

private lemma dirac_leftNode_singleton_leftNode (has : G.a < G.s₀) (k n : ℕ) :
    Measure.dirac (G.leftNode n) {G.leftNode k} = if n = k then 1 else 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases hnk : n = k
  · subst hnk; simp
  · simp [hnk, (G.strictMono_leftNode_of_lt has).injective.ne (Ne.symm hnk)]

private lemma rsPosMeasure_singleton_rightNode (hsb : G.s₀ < G.b) (u : ℝ → ℝ) (k : ℕ) :
    G.rsPosMeasure u {G.rightNode k} =
      ENNReal.ofReal (u (G.rightNode k) - u (G.rightNode (k + 1))) := by
  rw [G.rsPosMeasure_apply]
  simp_rw [G.dirac_rightNode_singleton_rightNode hsb k,
    G.dirac_leftNode_singleton_rightNode_eq_zero hsb k, mul_ite, mul_one, mul_zero,
    tsum_ite_eq, tsum_zero, add_zero]

private lemma rsNegMeasure_singleton_rightNode (hsb : G.s₀ < G.b) (u : ℝ → ℝ) (k : ℕ) :
    G.rsNegMeasure u {G.rightNode k} =
      ENNReal.ofReal (-(u (G.rightNode k) - u (G.rightNode (k + 1)))) := by
  rw [G.rsNegMeasure_apply]
  simp_rw [G.dirac_rightNode_singleton_rightNode hsb k,
    G.dirac_leftNode_singleton_rightNode_eq_zero hsb k, mul_ite, mul_one, mul_zero,
    tsum_ite_eq, tsum_zero, add_zero]

private lemma rsPosMeasure_singleton_leftNode (has : G.a < G.s₀) (u : ℝ → ℝ) (k : ℕ) :
    G.rsPosMeasure u {G.leftNode k} =
      ENNReal.ofReal (u (G.leftNode (k + 1)) - u (G.leftNode k)) := by
  rw [G.rsPosMeasure_apply]
  simp_rw [G.dirac_rightNode_singleton_leftNode_eq_zero has k,
    G.dirac_leftNode_singleton_leftNode has k, mul_ite, mul_one, mul_zero,
    tsum_zero, zero_add, tsum_ite_eq]

private lemma rsNegMeasure_singleton_leftNode (has : G.a < G.s₀) (u : ℝ → ℝ) (k : ℕ) :
    G.rsNegMeasure u {G.leftNode k} =
      ENNReal.ofReal (-(u (G.leftNode (k + 1)) - u (G.leftNode k))) := by
  rw [G.rsNegMeasure_apply]
  simp_rw [G.dirac_rightNode_singleton_leftNode_eq_zero has k,
    G.dirac_leftNode_singleton_leftNode has k, mul_ite, mul_one, mul_zero,
    tsum_zero, zero_add, tsum_ite_eq]

/-- Total variation decomposition $|\nu_u| = \nu_u^+ + \nu_u^-$. -/
theorem rsBetaMeasure_totalVariation {u : ℝ → ℝ} (hu : G.HasFiniteRSVariation u) :
    MeasureTheory.SignedMeasure.totalVariation (G.rsBetaMeasure u) =
      G.rsPosMeasure u + G.rsNegMeasure u := by
  classical
  have := G.isFiniteMeasure_rsPosMeasure hu
  have := G.isFiniteMeasure_rsNegMeasure hu
  refine le_antisymm ?_ ?_
  · rw [MeasureTheory.SignedMeasure.totalVariation_eq_variation, G.rsBetaMeasure_eq_sub hu,
      sub_eq_add_neg]
    exact (MeasureTheory.VectorMeasure.variation_add_le).trans
      (by rw [MeasureTheory.VectorMeasure.variation_neg,
        MeasureTheory.Measure.variation_toSignedMeasure,
        MeasureTheory.Measure.variation_toSignedMeasure])
  · intro s
    let y : ℕ ⊕ ℕ → ℝ := Sum.elim G.rightNode G.leftNode
    let w : ℕ ⊕ ℕ → ℝ≥0∞ := Sum.elim
      (fun k ↦ ENNReal.ofReal |u (G.rightNode k) - u (G.rightNode (k + 1))|)
      (fun k ↦ ENNReal.ofReal |u (G.leftNode (k + 1)) - u (G.leftNode k)|)
    let J : Set (ℕ ⊕ ℕ) := {i | w i ≠ 0 ∧ y i ∈ s}
    have hsum_eq : (G.rsPosMeasure u + G.rsNegMeasure u) s = ∑' i : J, w i.1 := by
      rw [G.rsPosMeasure_add_rsNegMeasure_apply,
        ← (hasSum_sum_elim CompleteLattice.summable.hasSum CompleteLattice.summable.hasSum).tsum_eq]
      have hterm : ∀ i : ℕ ⊕ ℕ,
          (Sum.elim
            (fun k ↦ ENNReal.ofReal |u (G.rightNode k) - u (G.rightNode (k + 1))| *
              Measure.dirac (G.rightNode k) s)
            (fun k ↦ ENNReal.ofReal |u (G.leftNode (k + 1)) - u (G.leftNode k)| *
              Measure.dirac (G.leftNode k) s)) i =
          if i ∈ J then w i else 0 := by
        rintro (k | k)
        · dsimp only [Sum.elim_inl, J, w, y, mem_ofPred_eq]
          by_cases hys : G.rightNode k ∈ s <;> simp [hys]
        · dsimp only [Sum.elim_inr, J, w, y, mem_ofPred_eq]
          by_cases hys : G.leftNode k ∈ s <;> simp [hys]
      simp_rw [hterm]
      have hsub : (∑' i : J, w i.1) = ∑' b : ℕ ⊕ ℕ, if b ∈ J then w b else 0 := by
        rw [tsum_congr fun i ↦ (ite_eq_left_iff.mpr fun h ↦ absurd i.2 h).symm]
        refine tsum_subtype_eq_of_support_subset (β := ℕ ⊕ ℕ)
          (f := fun b : ℕ ⊕ ℕ ↦ if b ∈ J then w b else 0) (s := J) fun b hb ↦ ?_
        rw [Function.mem_support] at hb
        by_contra hnot
        exact hb (ite_eq_right fun h ↦ absurd h hnot)
      exact hsub.symm
    have hright_sb : ∀ k, w (Sum.inl k) ≠ 0 → G.s₀ < G.b := fun k hw ↦ by
      by_contra hle
      have h1 : G.rightNode k = G.s₀ := by
        rw [rightNode_def, le_antisymm (not_lt.mp hle) G.s₀_le_b, G.iterate_s₀]
      simp [w, h1, G.fix_s₀] at hw
    have hleft_as : ∀ k, w (Sum.inr k) ≠ 0 → G.a < G.s₀ := fun k hw ↦ by
      by_contra hle
      have h1 : G.leftNode k = G.s₀ := by
        rw [leftNode_def, le_antisymm G.a_le_s₀ (not_lt.mp hle), G.iterate_s₀]
      simp [w, h1, G.fix_s₀] at hw
    have hy_inj : Function.Injective (fun i : J ↦ y i.1) := by
      rintro ⟨i₁, hw₁, _⟩ ⟨i₂, hw₂, _⟩ heq; ext
      rcases i₁ with k₁ | k₁ <;> rcases i₂ with k₂ | k₂
      · exact congrArg Sum.inl ((G.strictAnti_rightNode_of_lt (hright_sb k₁ hw₁)).injective heq)
      · exfalso; dsimp only [y, Sum.elim_inl, Sum.elim_inr] at heq
        linarith [G.s₀_lt_rightNode_of_lt (hright_sb k₁ hw₁) k₁,
          G.leftNode_lt_s₀_of_lt (hleft_as k₂ hw₂) k₂]
      · exfalso; dsimp only [y, Sum.elim_inl, Sum.elim_inr] at heq
        linarith [G.leftNode_lt_s₀_of_lt (hleft_as k₁ hw₁) k₁,
          G.s₀_lt_rightNode_of_lt (hright_sb k₂ hw₂) k₂]
      · exact congrArg Sum.inr ((G.strictMono_leftNode_of_lt (hleft_as k₁ hw₁)).injective heq)
    have hw_tv : ∀ i : J,
        w i.1 = MeasureTheory.SignedMeasure.totalVariation (G.rsBetaMeasure u) {y i.1} := by
      rintro ⟨k | k, hw, _⟩
      · dsimp only [y, w, Sum.elim_inl]
        rw [MeasureTheory.SignedMeasure.totalVariation_eq_variation,
          MeasureTheory.VectorMeasure.variation_apply_singleton,
          G.rsBetaMeasure_apply_of_measurableSet hu (measurableSet_singleton _),
          Real.eNorm_eq_ofReal_abs, Measure.real, Measure.real,
          G.rsPosMeasure_singleton_rightNode (hright_sb k hw),
          G.rsNegMeasure_singleton_rightNode (hright_sb k hw), toReal_ofReal_sub_ofReal_neg]
      · dsimp only [y, w, Sum.elim_inr]
        rw [MeasureTheory.SignedMeasure.totalVariation_eq_variation,
          MeasureTheory.VectorMeasure.variation_apply_singleton,
          G.rsBetaMeasure_apply_of_measurableSet hu (measurableSet_singleton _),
          Real.eNorm_eq_ofReal_abs, Measure.real, Measure.real,
          G.rsPosMeasure_singleton_leftNode (hleft_as k hw),
          G.rsNegMeasure_singleton_leftNode (hleft_as k hw), toReal_ofReal_sub_ofReal_neg]
    have hdisj : Pairwise fun i j : J ↦ Disjoint ({y i.1} : Set ℝ) {y j.1} :=
      fun _ _ hij ↦ disjoint_singleton.mpr (hy_inj.ne hij)
    rw [hsum_eq]
    calc (∑' i : J, w i.1)
        = ∑' i : J, MeasureTheory.SignedMeasure.totalVariation (G.rsBetaMeasure u) {y i.1} :=
          tsum_congr hw_tv
      _ = MeasureTheory.SignedMeasure.totalVariation (G.rsBetaMeasure u) (⋃ i : J, {y i.1}) :=
          (measure_iUnion hdisj fun _ ↦ measurableSet_singleton _).symm
      _ ≤ MeasureTheory.SignedMeasure.totalVariation (G.rsBetaMeasure u) s :=
          measure_mono (iUnion_subset fun i ↦ singleton_subset_iff.mpr i.2.2)

/-- Connection between `G.rsBetaIntegral u f` and Mathlib's vector-measure integral. -/
theorem rsBetaIntegral_eq_vectorMeasureIntegral {u f : ℝ → ℝ} (hu : G.HasFiniteRSVariation u)
    (hf : Integrable f (MeasureTheory.SignedMeasure.totalVariation (G.rsBetaMeasure u))) :
    G.rsBetaIntegral u f =
      ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; G.rsBetaMeasure u] := by
  have := G.isFiniteMeasure_rsPosMeasure hu
  have := G.isFiniteMeasure_rsNegMeasure hu
  rw [G.rsBetaMeasure_totalVariation hu] at hf
  rw [G.rsBetaIntegral_def, G.rsBetaMeasure_eq_sub hu,
    MeasureTheory.VectorMeasure.integral_mul_toSignedMeasure_sub
      (hf.mono_measure (Measure.le_add_right le_rfl))
      (hf.mono_measure (Measure.le_add_left le_rfl))]

/-- Constant evaluation $\int_a^b c\,d_\beta u(x) = c\,\nu_u([a, b]_\beta)$. -/
theorem rsBetaIntegral_const {u : ℝ → ℝ} (hu : G.HasFiniteRSVariation u) (c : ℝ) :
    G.rsBetaIntegral u (fun _ ↦ c) = c * (G.rsBetaMeasure u) G.gridSet := by
  have := G.isFiniteMeasure_rsPosMeasure hu
  have := G.isFiniteMeasure_rsNegMeasure hu
  have hp_grid : (G.rsPosMeasure u).real G.gridSet = (G.rsPosMeasure u).real Set.univ := by
    have h := congrArg ENNReal.toReal
      (measure_add_measure_compl (μ := G.rsPosMeasure u) G.measurableSet_gridSet)
    rw [G.rsPosMeasure_compl_gridSet, add_zero] at h; exact h
  have hn_grid : (G.rsNegMeasure u).real G.gridSet = (G.rsNegMeasure u).real Set.univ := by
    have h := congrArg ENNReal.toReal
      (measure_add_measure_compl (μ := G.rsNegMeasure u) G.measurableSet_gridSet)
    rw [G.rsNegMeasure_compl_gridSet, add_zero] at h; exact h
  rw [G.rsBetaIntegral_def, integral_const, integral_const, smul_eq_mul, smul_eq_mul,
    G.rsBetaMeasure_apply_of_measurableSet hu G.measurableSet_gridSet, hp_grid, hn_grid]
  ring

private lemma sum_rightIncrement_range (u : ℝ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (u (G.rightNode k) - u (G.rightNode (k + 1))) =
      u G.b - u (G.rightNode N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_leftIncrement_range (u : ℝ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (u (G.leftNode (k + 1)) - u (G.leftNode k)) =
      u (G.leftNode N) - u G.a := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- Orbit limits and telescoping total mass identity
$\nu_u([a, b]_\beta) = u(b) - u(a) - (\ell_b - \ell_a)$. -/
theorem exists_orbit_tendsto_and_rsBetaMeasure_gridSet {u : ℝ → ℝ}
    (hu : G.HasFiniteRSVariation u) :
    ∃ ℓb ℓa : ℝ,
      Tendsto (fun k ↦ u (G.rightNode k)) atTop (𝓝 ℓb) ∧
        Tendsto (fun k ↦ u (G.leftNode k)) atTop (𝓝 ℓa) ∧
        (G.rsBetaMeasure u) G.gridSet = u G.b - u G.a - (ℓb - ℓa) := by
  have hc_b : CauchySeq (fun k ↦ u (G.rightNode k)) :=
    cauchySeq_of_summable_dist (by simpa only [Real.dist_eq] using hu.1)
  have hc_a : CauchySeq (fun k ↦ u (G.leftNode k)) :=
    cauchySeq_of_summable_dist (by simpa only [Real.dist_eq, abs_sub_comm] using hu.2)
  obtain ⟨ℓb, hℓb⟩ := cauchySeq_tendsto_of_complete hc_b
  obtain ⟨ℓa, hℓa⟩ := cauchySeq_tendsto_of_complete hc_a
  refine ⟨ℓb, ℓa, hℓb, hℓa, ?_⟩
  have hsum_b : Summable (fun k ↦ u (G.rightNode k) - u (G.rightNode (k + 1))) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using hu.1)
  have hsum_a : Summable (fun k ↦ u (G.leftNode (k + 1)) - u (G.leftNode k)) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using hu.2)
  have htsum_b : (∑' k, (u (G.rightNode k) - u (G.rightNode (k + 1)))) = u G.b - ℓb := by
    have h1 := hsum_b.hasSum.tendsto_sum_nat
    simp_rw [G.sum_rightIncrement_range u] at h1
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.sub hℓb)
  have htsum_a : (∑' k, (u (G.leftNode (k + 1)) - u (G.leftNode k))) = ℓa - u G.a := by
    have h1 := hsum_a.hasSum.tendsto_sum_nat
    simp_rw [G.sum_leftIncrement_range u] at h1
    exact tendsto_nhds_unique h1 (hℓa.sub tendsto_const_nhds)
  have hu1_neg : Summable (fun k ↦ |-(u (G.rightNode k) - u (G.rightNode (k + 1)))|) := by
    simpa only [abs_neg] using hu.1
  have hu2_neg : Summable (fun k ↦ |-(u (G.leftNode (k + 1)) - u (G.leftNode k))|) := by
    simpa only [abs_neg] using hu.2
  have hdirac_r : ∀ k : ℕ, Measure.dirac (G.rightNode k) G.gridSet = 1 := fun k ↦ by
    rw [Measure.dirac_apply' _ G.measurableSet_gridSet]; simp [G.rightNode_mem_gridSet k]
  have hdirac_l : ∀ k : ℕ, Measure.dirac (G.leftNode k) G.gridSet = 1 := fun k ↦ by
    rw [Measure.dirac_apply' _ G.measurableSet_gridSet]; simp [G.leftNode_mem_gridSet k]
  rw [G.rsBetaMeasure_apply_of_measurableSet hu G.measurableSet_gridSet, Measure.real, Measure.real,
    G.rsPosMeasure_apply, G.rsNegMeasure_apply]
  simp_rw [hdirac_r, hdirac_l, mul_one]
  rw [ENNReal.toReal_add (tsum_ofReal_ne_top_of_summable_abs hu.1)
      (tsum_ofReal_ne_top_of_summable_abs hu.2),
    ENNReal.toReal_add (tsum_ofReal_ne_top_of_summable_abs hu1_neg)
      (tsum_ofReal_ne_top_of_summable_abs hu2_neg),
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  have hb := tsum_toReal_ofReal_sub_neg hu.1
  have ha := tsum_toReal_ofReal_sub_neg hu.2
  linarith

/-! ### Section 5.2: The positive Riemann--Stieltjes case (`prop:RS-positive-case`,
`cor:RS-positive-gruss`) -/

/-- Normalized Riemann--Stieltjes probability measure $P_u := \nu_u([a, b]_\beta)^{-1} \nu_u$
when $\nu_u$ is a nontrivial finite positive measure. -/
noncomputable def rsProbMeasure (u : ℝ → ℝ) : Measure ℝ :=
  ((G.rsPosMeasure u) Set.univ)⁻¹ • G.rsPosMeasure u

/-- Riemann--Stieltjes $\beta$-Chebyshev functional $T_u(f, g)$. -/
noncomputable def rsChebyshev (u f g : ℝ → ℝ) : ℝ :=
  (1 / ((G.rsBetaMeasure u) G.gridSet)) * G.rsBetaIntegral u (f * g) -
    ((1 / ((G.rsBetaMeasure u) G.gridSet)) * G.rsBetaIntegral u f) *
      ((1 / ((G.rsBetaMeasure u) G.gridSet)) * G.rsBetaIntegral u g)

theorem rsChebyshev_def (u f g : ℝ → ℝ) :
    G.rsChebyshev u f g =
      (1 / ((G.rsBetaMeasure u) G.gridSet)) * G.rsBetaIntegral u (f * g) -
        ((1 / ((G.rsBetaMeasure u) G.gridSet)) * G.rsBetaIntegral u f) *
          ((1 / ((G.rsBetaMeasure u) G.gridSet)) * G.rsBetaIntegral u g) := by
  rw [rsChebyshev]

theorem rsBetaMeasure_gridSet_of_rsNegMeasure_eq_zero {u : ℝ → ℝ}
    (hu : G.HasFiniteRSVariation u) (hneg : G.rsNegMeasure u = 0) :
    (G.rsBetaMeasure u) G.gridSet = (G.rsPosMeasure u).real Set.univ := by
  have := G.isFiniteMeasure_rsPosMeasure hu
  rw [G.rsBetaMeasure_apply_of_measurableSet hu G.measurableSet_gridSet, hneg]
  simp only [Measure.real, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero]
  have h := congrArg ENNReal.toReal
    (measure_add_measure_compl (μ := G.rsPosMeasure u) G.measurableSet_gridSet)
  rw [G.rsPosMeasure_compl_gridSet, add_zero] at h
  exact h

/-- When $\nu_u$ is a finite positive measure with $0 < \nu_u([a, b]_\beta)$, $P_u$ is a
probability measure. -/
theorem isProbabilityMeasure_rsProbMeasure {u : ℝ → ℝ}
    (hu : G.HasFiniteRSVariation u) (hpos : 0 < (G.rsPosMeasure u).real G.gridSet) :
    IsProbabilityMeasure (G.rsProbMeasure u) where
  measure_univ := by
    have := G.isFiniteMeasure_rsPosMeasure hu
    have hle : (G.rsPosMeasure u).real G.gridSet ≤ (G.rsPosMeasure u).real Set.univ :=
      measureReal_mono (subset_univ _)
    have hne0 : (G.rsPosMeasure u) Set.univ ≠ 0 := by
      intro h0; simp only [Measure.real, h0, ENNReal.toReal_zero] at hle hpos; linarith
    simp only [rsProbMeasure, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hne0 (measure_ne_top _ _)

theorem integral_rsProbMeasure_eq {u : ℝ → ℝ}
    (hu : G.HasFiniteRSVariation u) (hneg : G.rsNegMeasure u = 0) (h : ℝ → ℝ) :
    ∫ x, h x ∂(G.rsProbMeasure u) =
      (1 / ((G.rsBetaMeasure u) G.gridSet)) * G.rsBetaIntegral u h := by
  rw [rsProbMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, one_div,
    G.rsBetaMeasure_gridSet_of_rsNegMeasure_eq_zero hu hneg, G.rsBetaIntegral_def, hneg,
    integral_zero_measure, sub_zero, Measure.real]

/-- Proposition `prop:RS-positive-case`: when $\nu_u$ is a nontrivial finite positive measure,
$T_u(f, g) = \mathrm{Cov}_{P_u}(f, g)$. -/
theorem rsChebyshev_eq_covariance {u f g : ℝ → ℝ}
    (hu : G.HasFiniteRSVariation u) (hneg : G.rsNegMeasure u = 0)
    (hpos : 0 < (G.rsPosMeasure u).real G.gridSet)
    (hf : Integrable f (G.rsProbMeasure u)) (hg : Integrable g (G.rsProbMeasure u))
    (hfg : Integrable (f * g) (G.rsProbMeasure u)) :
    G.rsChebyshev u f g = cov[f, g; G.rsProbMeasure u] := by
  have := G.isProbabilityMeasure_rsProbMeasure hu hpos
  rw [ProbabilityTheory.covariance_eq_sub_of_integrable_mul hf hg hfg,
    G.rsChebyshev_def, ← G.integral_rsProbMeasure_eq hu hneg (f * g),
    ← G.integral_rsProbMeasure_eq hu hneg f, ← G.integral_rsProbMeasure_eq hu hneg g]

/-- Self-functional identity $T_u(f, f) = \mathrm{Var}_{P_u}(f)$ in the positive case. -/
theorem rsChebyshev_self_eq_variance {u f : ℝ → ℝ}
    (hu : G.HasFiniteRSVariation u) (hneg : G.rsNegMeasure u = 0)
    (hpos : 0 < (G.rsPosMeasure u).real G.gridSet)
    (hf : MemLp f 2 (G.rsProbMeasure u)) :
    G.rsChebyshev u f f = Var[f; G.rsProbMeasure u] := by
  have := G.isProbabilityMeasure_rsProbMeasure hu hpos
  have hf1 : Integrable f (G.rsProbMeasure u) := hf.integrable one_le_two
  have hff : Integrable (f * f) (G.rsProbMeasure u) :=
    hf.integrable_sq.congr (.of_forall fun x ↦ sq (f x))
  rw [G.rsChebyshev_eq_covariance hu hneg hpos hf1 hf1 hff,
    ProbabilityTheory.covariance_self hf.aemeasurable]

/-- Corollary `cor:RS-positive-gruss` (first part): two-sided $\kappa(P_u)$ and $1/4$ Gr\"uss
bounds for $T_u(f, g)$. -/
theorem rs_positive_gruss_inequality {u f g : ℝ → ℝ} {m M n N : ℝ}
    (hu : G.HasFiniteRSVariation u) (hneg : G.rsNegMeasure u = 0)
    (hpos : 0 < (G.rsPosMeasure u).real G.gridSet)
    (hf : MemLp f 2 (G.rsProbMeasure u)) (hg : MemLp g 2 (G.rsProbMeasure u))
    (hfbdd : ∀ᵐ x ∂G.rsProbMeasure u, f x ∈ Icc m M)
    (hgbdd : ∀ᵐ x ∂G.rsProbMeasure u, g x ∈ Icc n N) :
    |G.rsChebyshev u f g| ≤ ProbabilityTheory.grussKappa (G.rsProbMeasure u) * (M - m) * (N - n) ∧
      ProbabilityTheory.grussKappa (G.rsProbMeasure u) * (M - m) * (N - n) ≤
        (1 / 4 : ℝ) * (M - m) * (N - n) := by
  have := G.isProbabilityMeasure_rsProbMeasure hu hpos
  obtain ⟨_, hfm, hfM⟩ := hfbdd.exists
  obtain ⟨_, hgn, hgN⟩ := hgbdd.exists
  rw [G.rsChebyshev_eq_covariance hu hneg hpos
    (hf.integrable one_le_two) (hg.integrable one_le_two) (hf.integrable_mul hg)]
  exact ⟨ProbabilityTheory.abs_covariance_le_grussKappa_mul
      hf.aemeasurable hfbdd hg.aemeasurable hgbdd,
    ProbabilityTheory.grussKappa_mul_le_quarter_mul (G.rsProbMeasure u)
      (sub_nonneg.mpr (hfm.trans hfM)) (sub_nonneg.mpr (hgn.trans hgN))⟩

/-- Corollary `cor:RS-positive-gruss` (second part): $L^\infty$--$L^1$ pre-Gr\"uss estimate
for $T_u(f, g)$. -/
theorem rs_positive_pre_gruss_L1 {u f g : ℝ → ℝ} {m M : ℝ}
    (hu : G.HasFiniteRSVariation u) (hneg : G.rsNegMeasure u = 0)
    (hpos : 0 < (G.rsPosMeasure u).real G.gridSet)
    (hf : AEMeasurable f (G.rsProbMeasure u))
    (hfbdd : ∀ᵐ x ∂G.rsProbMeasure u, f x ∈ Icc m M)
    (hg : Integrable g (G.rsProbMeasure u)) :
    |G.rsChebyshev u f g| ≤
      ((M - m) / 2) * ∫ x, |g x - ∫ y, g y ∂G.rsProbMeasure u| ∂G.rsProbMeasure u := by
  have := G.isProbabilityMeasure_rsProbMeasure hu hpos
  have hfg : Integrable (f * g) (G.rsProbMeasure u) := by
    refine hg.bdd_mul (c := max |m| |M|) hf.aestronglyMeasurable ?_
    filter_upwards [hfbdd] with x hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1, neg_abs_le m, le_max_left |m| |M|],
      by linarith [hx.2, le_abs_self M, le_max_right |m| |M|]⟩
  rw [G.rsChebyshev_eq_covariance hu hneg hpos (Integrable.of_mem_Icc m M hf hfbdd) hg hfg]
  exact ProbabilityTheory.abs_covariance_le_half_mul_integral_abs_sub hf hfbdd hg

/-- Corollary `cor:RS-positive-gruss` (third part): $L^\infty$--$L^2$ pre-Gr\"uss estimates
for $T_u(f, g)$. -/
theorem rs_positive_pre_gruss_L2 {u f g : ℝ → ℝ} {m M : ℝ}
    (hu : G.HasFiniteRSVariation u) (hneg : G.rsNegMeasure u = 0)
    (hpos : 0 < (G.rsPosMeasure u).real G.gridSet)
    (hf : AEMeasurable f (G.rsProbMeasure u))
    (hfbdd : ∀ᵐ x ∂G.rsProbMeasure u, f x ∈ Icc m M)
    (hg : MemLp g 2 (G.rsProbMeasure u)) :
    |G.rsChebyshev u f g| ≤
      √(ProbabilityTheory.grussKappa (G.rsProbMeasure u)) * (M - m) * √(G.rsChebyshev u g g) ∧
      √(ProbabilityTheory.grussKappa (G.rsProbMeasure u)) * (M - m) * √(G.rsChebyshev u g g) ≤
        ((M - m) / 2) * √(G.rsChebyshev u g g) := by
  have := G.isProbabilityMeasure_rsProbMeasure hu hpos
  obtain ⟨_, hfm, hfM⟩ := hfbdd.exists
  have hmm : 0 ≤ M - m := sub_nonneg.mpr (hfm.trans hfM)
  have hf2 : MemLp f 2 (G.rsProbMeasure u) := memLp_of_bounded hfbdd hf.aestronglyMeasurable 2
  rw [G.rsChebyshev_eq_covariance hu hneg hpos
    (hf2.integrable one_le_two) (hg.integrable one_le_two) (hf2.integrable_mul hg),
    G.rsChebyshev_self_eq_variance hu hneg hpos hg]
  have hsqrt : √Var[f; G.rsProbMeasure u] ≤
      √(ProbabilityTheory.grussKappa (G.rsProbMeasure u)) * (M - m) := by
    calc √Var[f; G.rsProbMeasure u]
        ≤ √(ProbabilityTheory.grussKappa (G.rsProbMeasure u) * (M - m) ^ 2) :=
          Real.sqrt_le_sqrt (ProbabilityTheory.variance_le_grussKappa_mul_sq hf hfbdd)
      _ = √(ProbabilityTheory.grussKappa (G.rsProbMeasure u)) * √((M - m) ^ 2) :=
          Real.sqrt_mul (ProbabilityTheory.grussKappa_nonneg _) _
      _ = √(ProbabilityTheory.grussKappa (G.rsProbMeasure u)) * (M - m) := by rw [Real.sqrt_sq hmm]
  have hk_sqrt : √(ProbabilityTheory.grussKappa (G.rsProbMeasure u)) ≤ 1 / 2 := by
    calc √(ProbabilityTheory.grussKappa (G.rsProbMeasure u))
        ≤ √((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt
          (by linarith [ProbabilityTheory.grussKappa_le_quarter (G.rsProbMeasure u)])
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  refine ⟨(ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hf2 hg).trans
      (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)),
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)⟩

/-! ### Section 5.3: The $\beta$-Lipschitz condition as measure domination (`prop:lipschitz-RS`) -/

/-- The $\beta$-$L$-Lipschitz condition on the grid $[a, b]_\beta$: $L \ge 0$ and
$|u(x) - u(\beta(x))| \le L |x - \beta(x)|$ for every $x \in [a, b]_\beta$. -/
def IsBetaLipschitzOnGrid (u : ℝ → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x ∈ G.gridSet, |u x - u (G.β x)| ≤ L * |x - G.β x|

theorem isBetaLipschitzOnGrid_def (u : ℝ → ℝ) (L : ℝ) :
    G.IsBetaLipschitzOnGrid u L ↔
      0 ≤ L ∧ ∀ x ∈ G.gridSet, |u x - u (G.β x)| ≤ L * |x - G.β x| :=
  Iff.rfl

private lemma abs_rightIncrement_le_of_isBetaLipschitzOnGrid {u : ℝ → ℝ} {L : ℝ}
    (huL : G.IsBetaLipschitzOnGrid u L) (k : ℕ) :
    |u (G.rightNode k) - u (G.rightNode (k + 1))| ≤ L * G.rightWeight k := by
  have h := huL.2 (G.rightNode k) (G.rightNode_mem_gridSet k)
  rwa [← G.rightNode_succ, ← G.rightWeight_def, abs_of_nonneg (G.rightWeight_nonneg k)] at h

private lemma abs_leftIncrement_le_of_isBetaLipschitzOnGrid {u : ℝ → ℝ} {L : ℝ}
    (huL : G.IsBetaLipschitzOnGrid u L) (k : ℕ) :
    |u (G.leftNode (k + 1)) - u (G.leftNode k)| ≤ L * G.leftWeight k := by
  have h := huL.2 (G.leftNode k) (G.leftNode_mem_gridSet k)
  rwa [← G.leftNode_succ, abs_sub_comm, abs_sub_comm (G.leftNode k), ← G.leftWeight_def,
    abs_of_nonneg (G.leftWeight_nonneg k)] at h

/-- Proposition `prop:lipschitz-RS` (finiteness): every $\beta$-$L$-Lipschitz function on
$[a, b]_\beta$ has finite Riemann--Stieltjes variation. -/
theorem hasFiniteRSVariation_of_isBetaLipschitzOnGrid {u : ℝ → ℝ} {L : ℝ}
    (huL : G.IsBetaLipschitzOnGrid u L) : G.HasFiniteRSVariation u :=
  ⟨Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (G.abs_rightIncrement_le_of_isBetaLipschitzOnGrid huL)
      (G.summable_rightWeight.mul_left L),
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (G.abs_leftIncrement_le_of_isBetaLipschitzOnGrid huL)
      (G.summable_leftWeight.mul_left L)⟩

/-- Proposition `prop:lipschitz-RS` (forward domination): if $u$ is $\beta$-$L$-Lipschitz on
$[a, b]_\beta$, then $|\nu_u| \le L \mu_\beta$. -/
theorem rsBetaMeasure_totalVariation_le_of_isBetaLipschitzOnGrid {u : ℝ → ℝ} {L : ℝ}
    (huL : G.IsBetaLipschitzOnGrid u L) :
    MeasureTheory.SignedMeasure.totalVariation (G.rsBetaMeasure u) ≤
      ENNReal.ofReal L • G.betaMeasure := by
  rw [G.rsBetaMeasure_totalVariation (G.hasFiniteRSVariation_of_isBetaLipschitzOnGrid huL)]
  intro s
  rw [G.rsPosMeasure_add_rsNegMeasure_apply, smul_apply, smul_eq_mul,
    G.betaMeasure_apply, mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine add_le_add (tsum_le_tsum fun k ↦ ?_) (tsum_le_tsum fun k ↦ ?_)
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    exact (ENNReal.ofReal_le_ofReal
      (G.abs_rightIncrement_le_of_isBetaLipschitzOnGrid huL k)).trans_eq (ENNReal.ofReal_mul huL.1)
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    exact (ENNReal.ofReal_le_ofReal
      (G.abs_leftIncrement_le_of_isBetaLipschitzOnGrid huL k)).trans_eq (ENNReal.ofReal_mul huL.1)

/-- Proposition `prop:lipschitz-RS` (integral estimate): if $u$ is $\beta$-$L$-Lipschitz on
$[a, b]_\beta$ and $f \in L^1(\mu_\beta)$, then
$\bigl|\int_a^b f(x)\,d_\beta u(x)\bigr| \le L \int_a^b |f(x)|\,d_\beta x$. -/
theorem abs_rsBetaIntegral_le_of_isBetaLipschitzOnGrid {u f : ℝ → ℝ} {L : ℝ}
    (huL : G.IsBetaLipschitzOnGrid u L) (hf : Integrable f G.betaMeasure) :
    |G.rsBetaIntegral u f| ≤ L * G.betaIntegral (fun x ↦ |f x|) := by
  have hu := G.hasFiniteRSVariation_of_isBetaLipschitzOnGrid huL
  have hdom := G.rsBetaMeasure_totalVariation_le_of_isBetaLipschitzOnGrid huL
  have hf_smul : Integrable f (ENNReal.ofReal L • G.betaMeasure) :=
    hf.smul_measure ENNReal.ofReal_ne_top
  rw [G.rsBetaIntegral_eq_vectorMeasureIntegral hu (hf_smul.mono_measure hdom)]
  calc |∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; G.rsBetaMeasure u]|
      ≤ ∫ x, |f x| ∂(MeasureTheory.SignedMeasure.totalVariation (G.rsBetaMeasure u)) :=
        signedMeasure_abs_integral_le_totalVariation (G.rsBetaMeasure u) f
    _ ≤ ∫ x, |f x| ∂(ENNReal.ofReal L • G.betaMeasure) :=
        integral_mono_measure hdom (Eventually.of_forall fun _ ↦ abs_nonneg _) hf_smul.norm
    _ = L * G.betaIntegral (fun x ↦ |f x|) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal huL.1, smul_eq_mul, betaIntegral_def]

private lemma betaMeasure_singleton_rightNode (hsb : G.s₀ < G.b) (k : ℕ) :
    G.betaMeasure {G.rightNode k} = ENNReal.ofReal (G.rightWeight k) := by
  rw [betaMeasure_apply]
  simp_rw [G.dirac_rightNode_singleton_rightNode hsb k,
    G.dirac_leftNode_singleton_rightNode_eq_zero hsb k, mul_ite, mul_one, mul_zero,
    tsum_ite_eq, tsum_zero, add_zero]

private lemma betaMeasure_singleton_leftNode (has : G.a < G.s₀) (k : ℕ) :
    G.betaMeasure {G.leftNode k} = ENNReal.ofReal (G.leftWeight k) := by
  rw [betaMeasure_apply]
  simp_rw [G.dirac_rightNode_singleton_leftNode_eq_zero has k,
    G.dirac_leftNode_singleton_leftNode has k, mul_ite, mul_one, mul_zero,
    tsum_zero, zero_add, tsum_ite_eq]

/-- Proposition `prop:lipschitz-RS` (converse): whenever $\nu_u$ is defined and $L \ge 0$,
$|\nu_u| \le L \mu_\beta$ implies that $u$ is $\beta$-$L$-Lipschitz on $[a, b]_\beta$. -/
theorem isBetaLipschitzOnGrid_of_totalVariation_le {u : ℝ → ℝ} {L : ℝ}
    (hu : G.HasFiniteRSVariation u) (hL : 0 ≤ L)
    (hdom : MeasureTheory.SignedMeasure.totalVariation (G.rsBetaMeasure u) ≤
      ENNReal.ofReal L • G.betaMeasure) :
    G.IsBetaLipschitzOnGrid u L := by
  refine ⟨hL, ?_⟩
  rintro x ((⟨k, rfl⟩ | ⟨k, rfl⟩) | hx)
  · rcases eq_or_lt_of_le G.s₀_le_b with hsb_eq | hsb
    · have hnode : ∀ n, G.rightNode n = G.s₀ := fun n ↦ by
        rw [rightNode_def, ← hsb_eq, G.iterate_s₀]
      simp [hnode k, G.fix_s₀]
    · have hle := hdom {G.rightNode k}
      rw [MeasureTheory.SignedMeasure.totalVariation_eq_variation,
        MeasureTheory.VectorMeasure.variation_apply_singleton,
        G.rsBetaMeasure_apply_of_measurableSet hu (measurableSet_singleton _),
        Real.eNorm_eq_ofReal_abs, Measure.real, Measure.real,
        G.rsPosMeasure_singleton_rightNode hsb, G.rsNegMeasure_singleton_rightNode hsb,
        toReal_ofReal_sub_ofReal_neg, smul_apply, smul_eq_mul,
        G.betaMeasure_singleton_rightNode hsb k, ← ENNReal.ofReal_mul hL,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL (G.rightWeight_nonneg k))] at hle
      rwa [← G.rightNode_succ, ← G.rightWeight_def, abs_of_nonneg (G.rightWeight_nonneg k)]
  · rcases eq_or_lt_of_le G.a_le_s₀ with has_eq | has
    · have hnode : ∀ n, G.leftNode n = G.s₀ := fun n ↦ by
        rw [leftNode_def, has_eq, G.iterate_s₀]
      simp [hnode k, G.fix_s₀]
    · have hle := hdom {G.leftNode k}
      rw [MeasureTheory.SignedMeasure.totalVariation_eq_variation,
        MeasureTheory.VectorMeasure.variation_apply_singleton,
        G.rsBetaMeasure_apply_of_measurableSet hu (measurableSet_singleton _),
        Real.eNorm_eq_ofReal_abs, Measure.real, Measure.real,
        G.rsPosMeasure_singleton_leftNode has, G.rsNegMeasure_singleton_leftNode has,
        toReal_ofReal_sub_ofReal_neg, smul_apply, smul_eq_mul,
        G.betaMeasure_singleton_leftNode has k, ← ENNReal.ofReal_mul hL,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL (G.leftWeight_nonneg k))] at hle
      rwa [← G.leftNode_succ, abs_sub_comm, abs_sub_comm (G.leftNode k), ← G.leftWeight_def,
        abs_of_nonneg (G.leftWeight_nonneg k)]
  · simp [mem_singleton_iff.mp hx, G.fix_s₀]

/-! ### Section 5.4: Centred Riemann--Stieltjes reduction and fixed-grid optimality
(`thm:RS-beta-gruss-centred`) -/

/-- Theorem `thm:RS-beta-gruss-centred` (upper bounds): for a $\beta$-$L$-Lipschitz integrator $u$
and $f \in L^\infty(P_\beta)$ with $m \le f \le M$ $P_\beta$-almost everywhere,
$\bigl|\int_a^b f(x)\,d_\beta u(x) - \frac{\nu_u([a, b]_\beta)}{b - a}\int_a^b f(t)\,d_\beta t\bigr|
\le 2 L \kappa_\beta (M - m)(b - a) \le \frac{1}{2} L (M - m)(b - a)$. -/
theorem abs_rsBetaIntegral_sub_centred_le {u f : ℝ → ℝ} {L m M : ℝ}
    (huL : G.IsBetaLipschitzOnGrid u L)
    (hfbdd : ∀ᵐ x ∂G.betaProbMeasure, f x ∈ Icc m M) :
    |G.rsBetaIntegral u f -
        ((G.rsBetaMeasure u) G.gridSet / (G.b - G.a)) * G.betaIntegral f| ≤
      2 * L * G.betaKappa * (M - m) * (G.b - G.a) ∧
    2 * L * G.betaKappa * (M - m) * (G.b - G.a) ≤
      (1 / 2 : ℝ) * L * (M - m) * (G.b - G.a) := by
  have hu := G.hasFiniteRSVariation_of_isBetaLipschitzOnGrid huL
  have hdom := G.rsBetaMeasure_totalVariation_le_of_isBetaLipschitzOnGrid huL
  have := G.isFiniteMeasure_rsPosMeasure hu
  have := G.isFiniteMeasure_rsNegMeasure hu
  obtain ⟨_, hfm, hfM⟩ := hfbdd.exists
  have hmm : 0 ≤ M - m := sub_nonneg.mpr (hfm.trans hfM)
  have hba : 0 < G.b - G.a := sub_pos.mpr G.a_lt_b
  set fbar : ℝ := ∫ x, f x ∂G.betaProbMeasure
  have hf_meas : Integrable f G.betaMeasure := G.integrable_betaProbMeasure_iff.mp
    (Integrable.of_mem_Icc m M (G.aemeasurable_betaProbMeasure f) hfbdd)
  have hf_tv : Integrable f (G.rsPosMeasure u + G.rsNegMeasure u) := by
    rw [← G.rsBetaMeasure_totalVariation hu]
    exact (hf_meas.smul_measure ENNReal.ofReal_ne_top).mono_measure hdom
  have hfbar_int : fbar = (1 / (G.b - G.a)) * G.betaIntegral f := G.integral_betaProbMeasure_eq f
  have hshift :
      G.rsBetaIntegral u f - ((G.rsBetaMeasure u) G.gridSet / (G.b - G.a)) * G.betaIntegral f =
        G.rsBetaIntegral u (fun x ↦ f x - fbar) := by
    rw [G.rsBetaIntegral_def, G.rsBetaIntegral_def,
      integral_sub (hf_tv.mono_measure (Measure.le_add_right le_rfl)) (integrable_const fbar),
      integral_sub (hf_tv.mono_measure (Measure.le_add_left le_rfl)) (integrable_const fbar),
      sub_sub_sub_comm, ← G.rsBetaIntegral_def u (fun _ ↦ fbar),
      G.rsBetaIntegral_const hu fbar, hfbar_int]
    ring
  have hmad := ProbabilityTheory.integral_abs_sub_integral_le_two_mul_grussKappa_mul
    (G.aemeasurable_betaProbMeasure f) hfbdd
  rw [G.integral_betaProbMeasure_eq (fun x ↦ |f x - fbar|), one_div, inv_mul_eq_div,
    div_le_iff₀ hba] at hmad
  rw [hshift]
  refine ⟨?_, ?_⟩
  · calc |G.rsBetaIntegral u (fun x ↦ f x - fbar)|
        ≤ L * G.betaIntegral (fun x ↦ |f x - fbar|) :=
          G.abs_rsBetaIntegral_le_of_isBetaLipschitzOnGrid huL (hf_meas.sub (integrable_const fbar))
      _ ≤ L * (2 * G.betaKappa * (M - m) * (G.b - G.a)) := mul_le_mul_of_nonneg_left hmad huL.1
      _ = 2 * L * G.betaKappa * (M - m) * (G.b - G.a) := by ring
  · have hkappa := G.betaKappa_le_quarter
    have hL0 := huL.1
    have hba0 := hba.le
    have hnonneg : 0 ≤ L * (M - m) * (G.b - G.a) := by positivity
    calc 2 * L * G.betaKappa * (M - m) * (G.b - G.a)
        = (2 * G.betaKappa) * (L * (M - m) * (G.b - G.a)) := by ring
      _ ≤ (1 / 2 : ℝ) * (L * (M - m) * (G.b - G.a)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnonneg
      _ = (1 / 2 : ℝ) * L * (M - m) * (G.b - G.a) := by ring

/-- Compact subset-sum realization of $\kappa_\beta$: there exists an event
$A \subseteq [a, b]_\beta$ such that $P_\beta(A)(1 - P_\beta(A)) = \kappa_\beta$. -/
theorem exists_gridSet_event_betaKappa :
    ∃ A : Set ℝ, A ⊆ G.gridSet ∧
      G.betaProbMeasure.real A * (1 - G.betaProbMeasure.real A) = G.betaKappa := by
  classical
  let p : ℕ ⊕ ℕ → ℝ := Sum.elim
    (fun k ↦ G.rightWeight k / (G.b - G.a))
    (fun k ↦ G.leftWeight k / (G.b - G.a))
  have hp_nonneg : ∀ i, 0 ≤ p i := by
    rintro (k | k)
    · exact div_nonneg (G.rightWeight_nonneg k) (sub_nonneg.mpr G.a_lt_b.le)
    · exact div_nonneg (G.leftWeight_nonneg k) (sub_nonneg.mpr G.a_lt_b.le)
  have hp_sum_r := G.summable_rightWeight.div_const (G.b - G.a)
  have hp_sum_l := G.summable_leftWeight.div_const (G.b - G.a)
  have hp_sum : Summable p := (hasSum_sum_elim hp_sum_r.hasSum hp_sum_l.hasSum).summable
  let Φ : (ℕ ⊕ ℕ → Bool) → ℝ := fun ξ ↦ ∑' i : ℕ ⊕ ℕ, if ξ i then p i else 0
  have hΦ_cont : Continuous Φ := continuous_tsum
    (fun i ↦ (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then p i else 0)).comp
      (continuous_apply i))
    hp_sum (fun i ξ ↦ by by_cases hξ : ξ i <;> simp [hξ, abs_of_nonneg (hp_nonneg i), hp_nonneg i])
  obtain ⟨ξ₀, _, hξ₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hΦ_cont.mul (continuous_const.sub hΦ_cont)).continuousOn
  let A₀ : Set ℝ :=
    ({G.rightNode k | k ∈ G.rightActiveIdx} ∩
      {x | ∃ k, x = G.rightNode k ∧ ξ₀ (Sum.inl k) = true}) ∪
    ({G.leftNode k | k ∈ G.leftActiveIdx} ∩
      {x | ∃ k, x = G.leftNode k ∧ ξ₀ (Sum.inr k) = true})
  have hA₀_sub : A₀ ⊆ G.gridSet := by
    rintro x (⟨⟨k, _, rfl⟩, _⟩ | ⟨⟨k, _, rfl⟩, _⟩)
    · exact G.rightNode_mem_gridSet k
    · exact G.leftNode_mem_gridSet k
  have hprob_eq : ∀ A : Set ℝ, G.betaProbMeasure.real A =
      Φ (Sum.elim (fun k ↦ decide (G.rightNode k ∈ A))
        (fun k ↦ decide (G.leftNode k ∈ A))) := by
    intro A
    rw [G.betaProbMeasure_real_eq, Measure.real, betaMeasure_apply]
    have hne : ∀ (w : ℕ → ℝ) (x : ℕ → ℝ), (∀ k, 0 ≤ w k) → Summable w →
        (∑' k : ℕ, ENNReal.ofReal (w k) * Measure.dirac (x k) A) ≠ ⊤ := fun w x hw hsum ↦ by
      refine ne_top_of_le_ne_top ?_
        (tsum_le_tsum fun k ↦ mul_le_of_le_one_right bot_le prob_le_one)
      rw [← ENNReal.ofReal_tsum_of_nonneg hw hsum]; exact ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_add (hne _ _ G.rightWeight_nonneg G.summable_rightWeight)
        (hne _ _ G.leftWeight_nonneg G.summable_leftWeight),
      ENNReal.tsum_toReal_eq
        (fun _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.tsum_toReal_eq
        (fun _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      add_div, ← tsum_div_const, ← tsum_div_const]
    have hterm : ∀ (w : ℕ → ℝ) (x : ℕ → ℝ), (∀ k, 0 ≤ w k) → ∀ k : ℕ,
        (ENNReal.ofReal (w k) * Measure.dirac (x k) A).toReal / (G.b - G.a) =
        if decide (x k ∈ A) then w k / (G.b - G.a) else 0 := fun w x hw k ↦ by
      rw [Measure.dirac_apply]; by_cases hk : x k ∈ A <;> simp [hk, ENNReal.toReal_ofReal (hw k)]
    simp_rw [hterm _ _ G.rightWeight_nonneg, hterm _ _ G.leftWeight_nonneg]
    have hr_nonneg : ∀ k : ℕ, 0 ≤ G.rightWeight k / (G.b - G.a) :=
      fun k ↦ div_nonneg (G.rightWeight_nonneg k) (sub_nonneg.mpr G.a_lt_b.le)
    have hl_nonneg : ∀ k : ℕ, 0 ≤ G.leftWeight k / (G.b - G.a) :=
      fun k ↦ div_nonneg (G.leftWeight_nonneg k) (sub_nonneg.mpr G.a_lt_b.le)
    have hs1 : Summable (fun k : ℕ ↦
        if decide (G.rightNode k ∈ A) then G.rightWeight k / (G.b - G.a) else 0) :=
      Summable.of_nonneg_of_le
        (fun k ↦ by by_cases h : G.rightNode k ∈ A <;> simp [h, hr_nonneg k])
        (fun k ↦ by by_cases h : G.rightNode k ∈ A <;> simp [h, hr_nonneg k]) hp_sum_r
    have hs2 : Summable (fun k : ℕ ↦
        if decide (G.leftNode k ∈ A) then G.leftWeight k / (G.b - G.a) else 0) :=
      Summable.of_nonneg_of_le
        (fun k ↦ by by_cases h : G.leftNode k ∈ A <;> simp [h, hl_nonneg k])
        (fun k ↦ by by_cases h : G.leftNode k ∈ A <;> simp [h, hl_nonneg k]) hp_sum_l
    dsimp only [Φ, p]
    rw [← (hasSum_sum_elim hs1.hasSum hs2.hasSum).tsum_eq]
    exact tsum_congr fun i ↦ by rcases i with k | k <;> simp
  have hA₀_prob : G.betaProbMeasure.real A₀ = Φ ξ₀ := by
    rw [hprob_eq A₀]; dsimp only [Φ, p]; congr 1
    ext (k | k)
    · dsimp only [Sum.elim_inl]
      by_cases hk_act : k ∈ G.rightActiveIdx
      · have hmem : G.rightNode k ∈ A₀ ↔ ξ₀ (Sum.inl k) = true := by
          constructor
          · rintro (⟨_, ⟨j, hj, hξ⟩⟩ | ⟨⟨j, hj_act, hj_eq⟩, _⟩)
            · have hkj := ((G.strictAnti_rightNode_of_lt
                ((G.rightWeight_pos_iff k).mp hk_act)).injective hj); subst hkj; exact hξ
            · exact absurd hj_eq.symm (G.rightNode_ne_leftNode_of_active hk_act hj_act)
          · intro hξ; exact Or.inl ⟨⟨k, hk_act, rfl⟩, ⟨k, rfl, hξ⟩⟩
        by_cases hξ : ξ₀ (Sum.inl k) = true
        · simp [hmem.mpr hξ, hξ]
        · have hm : G.rightNode k ∉ A₀ := fun h ↦ hξ (hmem.mp h); simp [hm, hξ]
      · simp [le_antisymm (not_lt.mp hk_act) (G.rightWeight_nonneg k)]
    · dsimp only [Sum.elim_inr]
      by_cases hk_act : k ∈ G.leftActiveIdx
      · have hmem : G.leftNode k ∈ A₀ ↔ ξ₀ (Sum.inr k) = true := by
          constructor
          · rintro (⟨⟨j, hj_act, hj_eq⟩, _⟩ | ⟨_, ⟨j, hj, hξ⟩⟩)
            · exact absurd hj_eq (G.rightNode_ne_leftNode_of_active hj_act hk_act)
            · have hkj := ((G.strictMono_leftNode_of_lt
                ((G.leftWeight_pos_iff k).mp hk_act)).injective hj); subst hkj; exact hξ
          · intro hξ; exact Or.inr ⟨⟨k, hk_act, rfl⟩, ⟨k, rfl, hξ⟩⟩
        by_cases hξ : ξ₀ (Sum.inr k) = true
        · simp [hmem.mpr hξ, hξ]
        · have hm : G.leftNode k ∉ A₀ := fun h ↦ hξ (hmem.mp h); simp [hm, hξ]
      · simp [le_antisymm (not_lt.mp hk_act) (G.leftWeight_nonneg k)]
  refine ⟨A₀, hA₀_sub, le_antisymm
    (ProbabilityTheory.le_grussKappa_of_measurableSet
      (G.measurableSet_of_subset_gridSet hA₀_sub)) ?_⟩
  rw [betaKappa_def, ProbabilityTheory.grussKappa_le_iff]
  intro A _; rw [hprob_eq A, hA₀_prob]; exact hξ₀_max trivial

private def optimalRightSeq (L : ℝ) (σ : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => optimalRightSeq L σ k - L * σ (G.rightNode k) * G.rightWeight k

private def optimalLeftSeq (L : ℝ) (σ : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => optimalLeftSeq L σ k + L * σ (G.leftNode k) * G.leftWeight k

private noncomputable def optimalRSIntegrator (L : ℝ) (σ : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if hk : ∃ k : ℕ, G.s₀ < G.b ∧ x = G.rightNode k then G.optimalRightSeq L σ hk.choose
  else if hk' : ∃ k : ℕ, G.a < G.s₀ ∧ x = G.leftNode k then G.optimalLeftSeq L σ hk'.choose
  else 0

private lemma optimalRSIntegrator_rightNode (L : ℝ) (σ : ℝ → ℝ) (hsb : G.s₀ < G.b) (k : ℕ) :
    G.optimalRSIntegrator L σ (G.rightNode k) = G.optimalRightSeq L σ k := by
  classical
  simp only [optimalRSIntegrator]
  have hex : ∃ j : ℕ, G.s₀ < G.b ∧ G.rightNode k = G.rightNode j := ⟨k, hsb, rfl⟩
  rw [dite_eq_left hex]
  exact congrArg (G.optimalRightSeq L σ)
    ((G.strictAnti_rightNode_of_lt hsb).injective hex.choose_spec.2).symm

private lemma optimalRSIntegrator_leftNode (L : ℝ) (σ : ℝ → ℝ) (has : G.a < G.s₀) (k : ℕ) :
    G.optimalRSIntegrator L σ (G.leftNode k) = G.optimalLeftSeq L σ k := by
  classical
  simp only [optimalRSIntegrator]
  have hnot_r : ¬ ∃ j : ℕ, G.s₀ < G.b ∧ G.leftNode k = G.rightNode j := by
    rintro ⟨j, hsb, heq⟩; linarith [G.leftNode_lt_s₀_of_lt has k, G.s₀_lt_rightNode_of_lt hsb j]
  have hex : ∃ j : ℕ, G.a < G.s₀ ∧ G.leftNode k = G.leftNode j := ⟨k, has, rfl⟩
  rw [dite_eq_right hnot_r, dite_eq_left hex]
  exact congrArg (G.optimalLeftSeq L σ)
    ((G.strictMono_leftNode_of_lt has).injective hex.choose_spec.2).symm

private lemma optimalRSIntegrator_rightIncrement (L : ℝ) (σ : ℝ → ℝ) (k : ℕ) :
    G.optimalRSIntegrator L σ (G.rightNode k) - G.optimalRSIntegrator L σ (G.rightNode (k + 1)) =
      L * σ (G.rightNode k) * G.rightWeight k := by
  rcases eq_or_lt_of_le G.s₀_le_b with hsb_eq | hsb
  · have hnode : ∀ n, G.rightNode n = G.s₀ := fun n ↦ by
      rw [rightNode_def, ← hsb_eq, G.iterate_s₀]
    rw [hnode k, hnode (k + 1), rightWeight_def, hnode k, hnode (k + 1),
      sub_self, sub_self, mul_zero]
  · rw [G.optimalRSIntegrator_rightNode L σ hsb k,
      G.optimalRSIntegrator_rightNode L σ hsb (k + 1), optimalRightSeq]; ring

private lemma optimalRSIntegrator_leftIncrement (L : ℝ) (σ : ℝ → ℝ) (k : ℕ) :
    G.optimalRSIntegrator L σ (G.leftNode (k + 1)) - G.optimalRSIntegrator L σ (G.leftNode k) =
      L * σ (G.leftNode k) * G.leftWeight k := by
  rcases eq_or_lt_of_le G.a_le_s₀ with has_eq | has
  · have hnode : ∀ n, G.leftNode n = G.s₀ := fun n ↦ by
      rw [leftNode_def, has_eq, G.iterate_s₀]
    rw [hnode (k + 1), hnode k, leftWeight_def, hnode (k + 1), hnode k,
      sub_self, sub_self, mul_zero]
  · rw [G.optimalRSIntegrator_leftNode L σ has (k + 1),
      G.optimalRSIntegrator_leftNode L σ has k, optimalLeftSeq]; ring

private lemma ofReal_sign_mul_dirac {L w : ℝ} (hL : 0 ≤ L) (hw : 0 ≤ w)
    {A s : Set ℝ} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (hs : MeasurableSet s) (x : ℝ) :
    ENNReal.ofReal (L * (if x ∈ A then 1 else -1) * w) * Measure.dirac x s =
      ENNReal.ofReal L * (ENNReal.ofReal w * Measure.dirac x (s ∩ A)) := by
  by_cases hxA : x ∈ A
  · simp only [hxA, ↓reduceIte, mul_one, ENNReal.ofReal_mul hL, mul_assoc]
    by_cases hxs : x ∈ s <;>
      simp [hxA, hxs, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.inter hA)]
  · simp only [hxA, ↓reduceIte]
    rw [ENNReal.ofReal_of_nonpos (by nlinarith)]
    simp [hxA, Measure.dirac_apply' _ (hs.inter hA)]

private lemma ofReal_neg_sign_mul_dirac {L w : ℝ} (hL : 0 ≤ L) (hw : 0 ≤ w)
    {A s : Set ℝ} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (hs : MeasurableSet s) (x : ℝ) :
    ENNReal.ofReal (-(L * (if x ∈ A then 1 else -1) * w)) * Measure.dirac x s =
      ENNReal.ofReal L * (ENNReal.ofReal w * Measure.dirac x (s ∩ Aᶜ)) := by
  by_cases hxA : x ∈ A
  · simp only [hxA, ↓reduceIte, mul_one]
    rw [ENNReal.ofReal_of_nonpos (by nlinarith)]
    simp [hxA, Measure.dirac_apply' _ (hs.inter hA.compl)]
  · simp only [hxA, ↓reduceIte, mul_neg, mul_one]
    rw [neg_mul, neg_neg, ENNReal.ofReal_mul hL]
    by_cases hxs : x ∈ s <;>
      simp [hxA, hxs, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.inter hA.compl)]

/-- Theorem `thm:RS-beta-gruss-centred` (fixed-grid optimality witness): for every $L > 0$ and
$m < M$, there exist a $\beta$-$L$-Lipschitz function $u$ on $[a, b]_\beta$ and a bounded function
$f$ with values in $[m, M]$ attaining equality
$\bigl|\int_a^b f(x)\,d_\beta u(x) - \frac{\nu_u([a, b]_\beta)}{b - a}\int_a^b f(t)\,d_\beta t\bigr|
= 2 L \kappa_\beta (M - m)(b - a)$. -/
theorem exists_optimal_lipschitz_rs_witness {L m M : ℝ} (hL : 0 < L) (hmM : m < M) :
    ∃ (u f : ℝ → ℝ),
      G.IsBetaLipschitzOnGrid u L ∧
      (∀ x : ℝ, f x ∈ Icc m M) ∧
      |G.rsBetaIntegral u f -
        ((G.rsBetaMeasure u) G.gridSet / (G.b - G.a)) * G.betaIntegral f| =
        2 * L * G.betaKappa * (M - m) * (G.b - G.a) := by
  classical
  obtain ⟨A, hA_sub, hA_kappa⟩ := G.exists_gridSet_event_betaKappa
  have hA_meas : MeasurableSet A := G.measurableSet_of_subset_gridSet hA_sub
  set σ : ℝ → ℝ := fun x ↦ if x ∈ A then 1 else -1 with hσ_def
  let u : ℝ → ℝ := G.optimalRSIntegrator L σ
  let f : ℝ → ℝ := fun x ↦ m + (M - m) * A.indicator 1 x
  have hσ_abs : ∀ x, |σ x| = 1 := fun x ↦ by rw [hσ_def]; by_cases hx : x ∈ A <;> simp [hx]
  have huL : G.IsBetaLipschitzOnGrid u L := by
    refine ⟨hL.le, ?_⟩
    rintro x ((⟨k, rfl⟩ | ⟨k, rfl⟩) | hx)
    · rw [← G.rightNode_succ, G.optimalRSIntegrator_rightIncrement, abs_mul, abs_mul,
        abs_of_pos hL, hσ_abs, mul_one, ← G.rightWeight_def,
        abs_of_nonneg (G.rightWeight_nonneg k)]
    · rw [← G.leftNode_succ, abs_sub_comm, G.optimalRSIntegrator_leftIncrement, abs_mul, abs_mul,
        abs_of_pos hL, hσ_abs, mul_one, abs_sub_comm, ← G.leftWeight_def,
        abs_of_nonneg (G.leftWeight_nonneg k)]
    · simp [mem_singleton_iff.mp hx, G.fix_s₀]
  have hu := G.hasFiniteRSVariation_of_isBetaLipschitzOnGrid huL
  have hf_mem : ∀ x : ℝ, f x ∈ Icc m M := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [f, hx, hmM.le]
  have hpos_eq : G.rsPosMeasure u = (ENNReal.ofReal L • G.betaMeasure).restrict A := by
    ext s hs
    rw [G.rsPosMeasure_apply, Measure.restrict_apply hs, smul_apply, smul_eq_mul,
      G.betaMeasure_apply, mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    simp_rw [u, G.optimalRSIntegrator_rightIncrement, G.optimalRSIntegrator_leftIncrement, hσ_def]
    exact congrArg₂ (· + ·)
      (tsum_congr fun k ↦ ofReal_sign_mul_dirac hL.le (G.rightWeight_nonneg k) hA_meas hs _)
      (tsum_congr fun k ↦ ofReal_sign_mul_dirac hL.le (G.leftWeight_nonneg k) hA_meas hs _)
  have hneg_eq : G.rsNegMeasure u = (ENNReal.ofReal L • G.betaMeasure).restrict Aᶜ := by
    ext s hs
    rw [G.rsNegMeasure_apply, Measure.restrict_apply hs, smul_apply, smul_eq_mul,
      G.betaMeasure_apply, mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    simp_rw [u, G.optimalRSIntegrator_rightIncrement, G.optimalRSIntegrator_leftIncrement, hσ_def]
    exact congrArg₂ (· + ·)
      (tsum_congr fun k ↦ ofReal_neg_sign_mul_dirac hL.le (G.rightWeight_nonneg k) hA_meas hs _)
      (tsum_congr fun k ↦ ofReal_neg_sign_mul_dirac hL.le (G.leftWeight_nonneg k) hA_meas hs _)
  set p : ℝ := G.betaProbMeasure.real A
  have hba : 0 < G.b - G.a := sub_pos.mpr G.a_lt_b
  have hf_meas : Integrable f G.betaMeasure := G.integrable_betaProbMeasure_iff.mp
    (Integrable.of_mem_Icc m M (G.aemeasurable_betaProbMeasure f) (.of_forall hf_mem))
  have := G.isFiniteMeasure_rsPosMeasure hu
  have := G.isFiniteMeasure_rsNegMeasure hu
  set fbar : ℝ := ∫ x, f x ∂G.betaProbMeasure
  have hfbar_val : fbar = m + (M - m) * p := by
    have hind : Integrable (fun x ↦ (M - m) * A.indicator 1 x) G.betaProbMeasure :=
      ((integrable_const (M - m)).indicator hA_meas).congr
        (.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])
    rw [show fbar = ∫ x, m ∂G.betaProbMeasure +
          ∫ x, (M - m) * A.indicator 1 x ∂G.betaProbMeasure from
        integral_add (integrable_const m) hind,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator_one hA_meas]
  have hfbar_int : fbar = (1 / (G.b - G.a)) * G.betaIntegral f :=
    G.integral_betaProbMeasure_eq f
  have hshift :
      G.rsBetaIntegral u f - ((G.rsBetaMeasure u) G.gridSet / (G.b - G.a)) * G.betaIntegral f =
        G.rsBetaIntegral u (fun x ↦ f x - fbar) := by
    rw [G.rsBetaIntegral_def, G.rsBetaIntegral_def,
      integral_sub ((hf_meas.smul_measure ENNReal.ofReal_ne_top).mono_measure
        (hpos_eq ▸ Measure.restrict_le_self)) (integrable_const fbar),
      integral_sub ((hf_meas.smul_measure ENNReal.ofReal_ne_top).mono_measure
        (hneg_eq ▸ Measure.restrict_le_self)) (integrable_const fbar),
      sub_sub_sub_comm, ← G.rsBetaIntegral_def u (fun _ ↦ fbar),
      G.rsBetaIntegral_const hu fbar, hfbar_int]
    ring
  have hint_pos : ∫ x, (f x - fbar) ∂(G.rsPosMeasure u) =
      L * ((M - m) * (1 - p) * G.betaMeasure.real A) := by
    rw [hpos_eq, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hL.le,
      smul_eq_mul]
    congr 1
    have hcongr : ∀ᵐ x ∂G.betaMeasure.restrict A, f x - fbar = (M - m) * (1 - p) := by
      filter_upwards [ae_restrict_mem hA_meas] with x hx
      simp only [f, indicator_of_mem hx, Pi.one_apply, mul_one, hfbar_val]; ring
    rw [integral_congr_ae hcongr, integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
  have hint_neg : ∫ x, (f x - fbar) ∂(G.rsNegMeasure u) =
      L * (-(M - m) * p * G.betaMeasure.real Aᶜ) := by
    rw [hneg_eq, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hL.le,
      smul_eq_mul]
    congr 1
    have hcongr : ∀ᵐ x ∂G.betaMeasure.restrict Aᶜ, f x - fbar = -(M - m) * p := by
      filter_upwards [ae_restrict_mem hA_meas.compl] with x hx
      simp only [f, indicator_of_notMem hx, mul_zero, add_zero, hfbar_val]; ring
    rw [integral_congr_ae hcongr, integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
  have hmeas_A : G.betaMeasure.real A = p * (G.b - G.a) := by
    dsimp only [p]; rw [G.betaProbMeasure_real_eq, div_mul_cancel₀ _ hba.ne']
  have hmeas_Ac : G.betaMeasure.real Aᶜ = (1 - p) * (G.b - G.a) := by
    have hsum : G.betaMeasure.real A + G.betaMeasure.real Aᶜ = G.b - G.a := by
      have h := congrArg ENNReal.toReal (measure_add_measure_compl (μ := G.betaMeasure) hA_meas)
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), betaMeasure_univ,
        ENNReal.toReal_ofReal hba.le] at h
      exact h
    linarith
  have heval : G.rsBetaIntegral u (fun x ↦ f x - fbar) =
      2 * L * G.betaKappa * (M - m) * (G.b - G.a) := by
    rw [G.rsBetaIntegral_def, hint_pos, hint_neg, hmeas_A, hmeas_Ac, ← hA_kappa]; ring
  refine ⟨u, f, huL, hf_mem, ?_⟩
  rw [hshift, heval, abs_of_nonneg]
  have hmm : 0 ≤ M - m := sub_nonneg.mpr hmM.le
  have hk : 0 ≤ G.betaKappa := G.betaKappa_nonneg
  positivity

/-- Theorem `thm:RS-beta-gruss-centred` (`IsLeast` optimality): for fixed $L > 0$ and $m < M$,
$2\kappa_\beta$ is the least constant $C$ valid for all $\beta$-$L$-Lipschitz integrators $u$
and all bounded measurable functions $f$ with $m \le f \le M$ $P_\beta$-almost everywhere. -/
theorem isLeast_rs_beta_gruss_centred_coeff {L m M : ℝ} (hL : 0 < L) (hmM : m < M) :
    IsLeast
      {C : ℝ | ∀ (u f : ℝ → ℝ), G.IsBetaLipschitzOnGrid u L →
        (∀ᵐ x ∂G.betaProbMeasure, f x ∈ Icc m M) →
        |G.rsBetaIntegral u f -
          ((G.rsBetaMeasure u) G.gridSet / (G.b - G.a)) * G.betaIntegral f| ≤
          C * L * (M - m) * (G.b - G.a)}
      (2 * G.betaKappa) := by
  refine ⟨fun u f huL hfbdd ↦ ?_, fun C hC ↦ ?_⟩
  · linarith [(G.abs_rsBetaIntegral_sub_centred_le huL hfbdd).1,
      show 2 * L * G.betaKappa * (M - m) * (G.b - G.a) =
        2 * G.betaKappa * L * (M - m) * (G.b - G.a) by ring]
  · obtain ⟨u, f, huL, hf_mem, heq⟩ := G.exists_optimal_lipschitz_rs_witness hL hmM
    have hbound := hC u f huL (.of_forall hf_mem)
    rw [heq] at hbound
    have hmm : 0 < M - m := sub_pos.mpr hmM
    have hba : 0 < G.b - G.a := sub_pos.mpr G.a_lt_b
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < L * (M - m) * (G.b - G.a))
    calc 2 * G.betaKappa * (L * (M - m) * (G.b - G.a))
        = 2 * L * G.betaKappa * (M - m) * (G.b - G.a) := by ring
      _ ≤ C * L * (M - m) * (G.b - G.a) := hbound
      _ = C * (L * (M - m) * (G.b - G.a)) := by ring

end BetaGrid

end Papers.arxiv_2607_06439
