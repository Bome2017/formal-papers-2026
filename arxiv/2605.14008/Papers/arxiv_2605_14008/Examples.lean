module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.StudentT.Basic
public import Papers.arxiv_2605_14008.CompactSupport
public import Papers.arxiv_2605_14008.Posterior

import TauCeti.Probability.Distributions.StudentT.Moments

/-!
# Concrete Instantiations and Euclidean $\mathbb{R}^d$ Specializations

This module provides canonical concrete instantiations and $\mathbb{R}^d$ specializations
explicitly discussed in T. Hilbert, *Predictive Inference via Kernel Density Estimates*
(`arXiv:2605.14008v1`). All results are proved under standard Lean axioms.

## Main results

1. **Euclidean $\mathbb{R}^d$ specializations (`EuclideanSpace ℝ (Fin d)`, Section 2,
   lines 147, 151, 157)**:
   - `Papers.arxiv_2605_14008.thm_kde_conv_euclidean`: Theorem 1 on
     `EuclideanSpace ℝ (Fin d)`.
   - `Papers.arxiv_2605_14008.thm_kde_conv_euclidean_dim_plus_four`: the $d$-dimensional
     bandwidth rate $h_n \le C n^{-1/(d+4)}$ with finite $p$-th moment ($p > d + 4$) on
     `EuclideanSpace ℝ (Fin d)`.
   - `Papers.arxiv_2605_14008.thm_recursive_conv_euclidean`: Theorem 2 on
     `EuclideanSpace ℝ (Fin d)`.
   - `Papers.arxiv_2605_14008.kdePosteriorKernel_euclidean_comp_map`: Bayesian posterior
     marginalization identity for the limiting KDE measure on `EuclideanSpace ℝ (Fin d)`.
2. **Student-$t_7$ compact support (Section 4, line 311)**:
   - `Papers.arxiv_2605_14008.integrable_norm_rpow_six_studentT7`: finite sixth moment of
     `TauCeti.Probability.studentTMeasure 7`.
   - `Papers.arxiv_2605_14008.studentT7_kde_conv` and
     `Papers.arxiv_2605_14008.studentT7_kde_conv_canonical`: almost-sure weak convergence,
     almost-sure compact support of the limiting random measure $P$, and almost-sure boundedness
     of $(X_n)$ for $K = t_7$ and $h_n = O(n^{-1/5})$.
3. **Standard Gaussian $N(0, 1)$ KDE compact support (Section 2, lines 157, 166;
   Section 4, line 310)**:
   - `Papers.arxiv_2605_14008.integrable_exp_norm_gaussianReal_zero_one`: exponential-norm
     integrability $\int \exp(t \|y\|) \, dN(0, 1)(y) < \infty$ for every $t \in \mathbb{R}$.
   - `Papers.arxiv_2605_14008.gaussian_kde_conv` and
     `Papers.arxiv_2605_14008.gaussian_kde_conv_canonical`: almost-sure weak convergence,
     almost-sure compact support of $P$, and almost-sure boundedness of $(X_n)$ for
     $K = N(0, 1)$ and $h_n = n^{-\delta}$ for any $\delta > 0$, directly contrasting with the
     non-compact recursive limit for unbounded-tail kernels.

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 2, Theorem 1 (`\label{thm-kde-conv}`, line 147): `thm_kde_conv_euclidean`.
  - Section 2, Theorem 2 (`\label{thm-recursive-conv}`, line 151):
    `thm_recursive_conv_euclidean`.
  - Section 2 (line 157): `thm_kde_conv_euclidean_dim_plus_four`,
    `integrable_exp_norm_gaussianReal_zero_one`, `gaussian_kde_conv`,
    `gaussian_kde_conv_canonical`.
  - Section 2 (line 166) and Section 4 (line 310): `gaussian_kde_conv_canonical`.
  - Section 4 (`\label{sec-conc}`, line 311): `integrable_norm_rpow_six_studentT7`,
    `studentT7_kde_conv`, `studentT7_kde_conv_canonical`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2605_14008

/-! ## Section 1: Euclidean $\mathbb{R}^d$ Specializations -/

section EuclideanSpecializations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Theorem 1** specialized to Euclidean space $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), verifying that all inner-product, finite-dimensional, and Borel
hypotheses hold canonically for every $d \in \mathbb{N}$. -/
theorem thm_kde_conv_euclidean (d : ℕ)
    (K : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) K)
    {h : ℕ → ℝ} {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∃ P_lim : Ω → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      Measurable P_lim ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω)
          atTop (𝓝 (P_lim ω))) ∧
      P {ω : Ω |
        Tendsto (fun n : ℕ ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω)
          atTop (𝓝 (P_lim ω))} = 1 ∧
      (∀ {c : ℝ}, 0 < c → c < δ →
        Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (1 / c)) K →
        (∀ᵐ ω ∂P, ∃ V : Set (EuclideanSpace ℝ (Fin d)), IsCompact V ∧
          (P_lim ω : Measure (EuclideanSpace ℝ (Fin d))) Vᶜ = 0 ∧
          (P_lim ω : Measure (EuclideanSpace ℝ (Fin d))) V = 1) ∧
        P {ω : Ω |
          BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h Y M n ω‖))} = 1) :=
  thm_kde_conv K hK_int hC hδ hh_pos hh_le hY_meas hM_meas hY_indep hM_indep hYM_indep
    hY_law hM_law

/-- Multivariate bandwidth specialization on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):
for bandwidth decay $0 < h_n \le C n^{-1/(d+4)}$ and any kernel $K$ on $\mathbb{R}^d$ with finite
$p$-th moment for some $p > d + 4$, the KDE predictive measures converge weakly almost surely to
a measurable random probability measure $P_\infty$ that is almost surely compactly supported, and
$(X_n)$ is almost surely bounded. -/
theorem thm_kde_conv_euclidean_dim_plus_four (d : ℕ)
    (K : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure K]
    {h : ℕ → ℝ} {C p : ℝ} (hC : 0 < C)
    (hp : (d : ℝ) + 4 < p)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 4)))
    (hK_moment : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ p) K)
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∃ P_lim : Ω → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      Measurable P_lim ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω)
          atTop (𝓝 (P_lim ω))) ∧
      (∀ᵐ ω ∂P, ∃ V : Set (EuclideanSpace ℝ (Fin d)), IsCompact V ∧
        (P_lim ω : Measure (EuclideanSpace ℝ (Fin d))) Vᶜ = 0 ∧
        (P_lim ω : Measure (EuclideanSpace ℝ (Fin d))) V = 1) ∧
      P {ω : Ω | BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h Y M n ω‖))} = 1 := by
  have hh_le' : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-(1 / ((d : ℝ) + 4))) := fun n hn ↦ by
    simpa only [neg_div] using hh_le n hn
  exact thm_kde_conv_dim_plus_four_moment K d (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))
    hC hp hh_pos hh_le' hK_moment hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law

/-- **Theorem 2** specialized to Euclidean space $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`). -/
theorem thm_recursive_conv_euclidean (d : ℕ)
    (K : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure K]
    {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) K)
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∃ P_tilde : Ω → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      Measurable P_tilde ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n ↦ recursivePredProbMeasure K h (recursiveProcess h Y M) n ω)
          atTop (𝓝 (P_tilde ω))) ∧
      P {ω | Tendsto (fun n ↦ recursivePredProbMeasure K h (recursiveProcess h Y M) n ω)
        atTop (𝓝 (P_tilde ω))} = 1 :=
  thm_recursive_conv K hδ hh_pos hh_le hK_int hY_meas hM_meas hY_indep hM_indep hYM_indep
    hY_law hM_law

/-- Bayesian marginalization (disintegration) for the KDE posterior kernel on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), verifying that the Polish standard-Borel posterior construction
applies canonically in every dimension $d \in \mathbb{N}$. -/
theorem kdePosteriorKernel_euclidean_comp_map (d : ℕ)
    (K : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k)) (n : ℕ) :
    kdePosteriorKernel K h Y M P n ∘ₘ P.map (kdeObsPrefix h Y M n) =
      P.map (kdeLimitProbMeasure K h Y M) :=
  kdePosteriorKernel_comp_map K h hY_meas hM_meas n

end EuclideanSpecializations

/-! ## Section 2: Student-$t_7$ Compact Support -/

section StudentT7Example

local instance instIsProbabilityMeasureStudentT7 :
    IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 7) :=
  TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)

/-- The Student-$t_7$ distribution has finite sixth moment $\int \|y\|^6 \, dt_7(y) < \infty$. -/
theorem integrable_norm_rpow_six_studentT7 :
    Integrable (fun y : ℝ ↦ ‖y‖ ^ (6 : ℝ)) (TauCeti.Probability.studentTMeasure 7) := by
  have hpow : Integrable (fun y : ℝ ↦ y ^ (6 : ℕ)) (TauCeti.Probability.studentTMeasure 7) :=
    (TauCeti.Probability.integrable_pow_studentTMeasure_iff (by norm_num) 6).mpr (by norm_num)
  refine hpow.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]

/-- Student-$t_7$ compact-support theorem on a general probability space: for $K = t_7$ and any
bandwidth sequence satisfying $0 < h_n \le C n^{-1/5}$ ($C > 0$), the KDE predictive measures
converge weakly almost surely to a measurable random probability measure $P_\infty$ supported on
a random compact set, and $(X_n)$ is almost surely bounded. -/
theorem studentT7_kde_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {h : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / 5))
    {Y : ℕ → Ω → ℝ} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) (TauCeti.Probability.studentTMeasure 7) P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∃ P_lim : Ω → ProbabilityMeasure ℝ,
      Measurable P_lim ∧
      (∀ᵐ ω ∂P,
        Tendsto
          (fun n : ℕ ↦
            kdePredProbMeasure (TauCeti.Probability.studentTMeasure 7) h (kdeProcess h Y M) n ω)
          atTop (𝓝 (P_lim ω))) ∧
      (∀ᵐ ω ∂P, ∃ V : Set ℝ, IsCompact V ∧
        (P_lim ω : Measure ℝ) Vᶜ = 0 ∧ (P_lim ω : Measure ℝ) V = 1) ∧
      P {ω : Ω | BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h Y M n ω‖))} = 1 := by
  have hh_le' : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-(1 / 5 : ℝ)) := fun n hn ↦ by
    simpa only [neg_div] using hh_le n hn
  exact thm_kde_conv_sixth_moment (TauCeti.Probability.studentTMeasure 7) hC hh_pos hh_le'
    integrable_norm_rpow_six_studentT7 hY_meas hM_meas hY_indep hM_indep hYM_indep
    hY_law hM_law

/-- Canonical probability-space instantiation of Student-$t_7$ compact support: on
`(CanonicalSpace ℝ, canonicalMeasure (studentTMeasure 7))` with bandwidth $h_n = n^{-1/5}$, the
KDE predictive measures converge weakly almost surely to a measurable random probability measure
$P_\infty$ supported on a random compact set, and $(X_n)$ is almost surely bounded. -/
theorem studentT7_kde_conv_canonical :
    let K : Measure ℝ := TauCeti.Probability.studentTMeasure 7
    let h : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 : ℝ) / 5)
    ∃ P_lim : CanonicalSpace ℝ → ProbabilityMeasure ℝ,
      Measurable P_lim ∧
      (∀ᵐ ω ∂(canonicalMeasure K),
        Tendsto
          (fun n : ℕ ↦ kdePredProbMeasure K h (kdeProcess h canonicalY canonicalM) n ω)
          atTop (𝓝 (P_lim ω))) ∧
      (∀ᵐ ω ∂(canonicalMeasure K), ∃ V : Set ℝ, IsCompact V ∧
        (P_lim ω : Measure ℝ) Vᶜ = 0 ∧ (P_lim ω : Measure ℝ) V = 1) ∧
      canonicalMeasure K
        {ω : CanonicalSpace ℝ |
          BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h canonicalY canonicalM n ω‖))} = 1 := by
  intro K h
  have hh_pos : ∀ n, 1 ≤ n → 0 < h n := fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hh_le : ∀ n, 1 ≤ n → h n ≤ (1 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 5) := fun n _ ↦ by
    simp [h]
  exact studentT7_kde_conv zero_lt_one hh_pos hh_le
    measurable_canonicalY measurable_canonicalM
    (iIndepFun_canonicalY K) (iIndepFun_canonicalM K) (indepFun_canonicalY_canonicalM K)
    (fun k _ ↦ hasLaw_canonicalY K k)
    (fun _ hk ↦ hasLaw_canonicalM K hk)

end StudentT7Example

/-! ## Section 3: Standard Gaussian $N(0, 1)$ KDE Compact Support -/

section GaussianExample

/-- The standard Gaussian distribution $N(0, 1)$ has exponential tails:
$\int \exp(t \|y\|) \, dN(0, 1)(y) < \infty$ for every $t \in \mathbb{R}$. -/
theorem integrable_exp_norm_gaussianReal_zero_one (t : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (t * ‖y‖)) (ProbabilityTheory.gaussianReal 0 1) := by
  have hdom :
      Integrable (fun y : ℝ ↦ Real.exp (t * y) + Real.exp ((-t) * y))
        (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.integrable_exp_mul_gaussianReal t).add
      (ProbabilityTheory.integrable_exp_mul_gaussianReal (-t))
  refine Integrable.mono' hdom
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    linarith [Real.exp_pos ((-t) * y)]
  · rw [abs_of_nonpos hy, mul_neg, ← neg_mul]
    linarith [Real.exp_pos (t * y)]

/-- Standard Gaussian $N(0, 1)$ KDE compact-support theorem on a general probability space: for
any bandwidth sequence $0 < h_n \le C n^{-\delta}$ ($C, \delta > 0$), the KDE predictive measures
converge weakly almost surely to a measurable random probability measure $P_\infty$ that is almost
surely compactly supported, and $(X_n)$ is almost surely bounded. -/
theorem gaussian_kde_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {h : ℕ → ℝ} {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    {Y : ℕ → Ω → ℝ} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) (ProbabilityTheory.gaussianReal 0 1) P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∃ P_lim : Ω → ProbabilityMeasure ℝ,
      Measurable P_lim ∧
      (∀ᵐ ω ∂P,
        Tendsto
          (fun n : ℕ ↦
            kdePredProbMeasure (ProbabilityTheory.gaussianReal 0 1) h (kdeProcess h Y M) n ω)
          atTop (𝓝 (P_lim ω))) ∧
      (∀ᵐ ω ∂P, ∃ V : Set ℝ, IsCompact V ∧
        (P_lim ω : Measure ℝ) Vᶜ = 0 ∧ (P_lim ω : Measure ℝ) V = 1) ∧
      P {ω : Ω | BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h Y M n ω‖))} = 1 :=
  thm_kde_conv_exp_tails (ProbabilityTheory.gaussianReal 0 1) hC hδ zero_lt_one hh_pos hh_le
    (integrable_exp_norm_gaussianReal_zero_one 1) hY_meas hM_meas hY_indep hM_indep hYM_indep
    hY_law hM_law

/-- Canonical probability-space instantiation of standard Gaussian $N(0, 1)$ KDE compact support:
on `(CanonicalSpace ℝ, canonicalMeasure (gaussianReal 0 1))` with bandwidth $h_n = n^{-\delta}$
for any $\delta > 0$, the KDE predictive measures converge weakly almost surely to a measurable
random probability measure $P_\infty$ supported on a random compact set, and $(X_n)$ is almost
surely bounded (contrasting with the non-compact recursive limit for unbounded-tail kernels). -/
theorem gaussian_kde_conv_canonical {δ : ℝ} (hδ : 0 < δ) :
    let K : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let h : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-δ)
    ∃ P_lim : CanonicalSpace ℝ → ProbabilityMeasure ℝ,
      Measurable P_lim ∧
      (∀ᵐ ω ∂(canonicalMeasure K),
        Tendsto
          (fun n : ℕ ↦ kdePredProbMeasure K h (kdeProcess h canonicalY canonicalM) n ω)
          atTop (𝓝 (P_lim ω))) ∧
      (∀ᵐ ω ∂(canonicalMeasure K), ∃ V : Set ℝ, IsCompact V ∧
        (P_lim ω : Measure ℝ) Vᶜ = 0 ∧ (P_lim ω : Measure ℝ) V = 1) ∧
      canonicalMeasure K
        {ω : CanonicalSpace ℝ |
          BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h canonicalY canonicalM n ω‖))} = 1 := by
  intro K h
  have hh_pos : ∀ n, 1 ≤ n → 0 < h n := fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-δ)
  have hh_le : ∀ n, 1 ≤ n → h n ≤ (1 : ℝ) * (n : ℝ) ^ (-δ) := fun n _ ↦ by
    simp [h]
  exact gaussian_kde_conv zero_lt_one hδ hh_pos hh_le
    measurable_canonicalY measurable_canonicalM
    (iIndepFun_canonicalY K) (iIndepFun_canonicalM K) (indepFun_canonicalY_canonicalM K)
    (fun k _ ↦ hasLaw_canonicalY K k)
    (fun _ hk ↦ hasLaw_canonicalM K hk)

end GaussianExample

end Papers.arxiv_2605_14008
