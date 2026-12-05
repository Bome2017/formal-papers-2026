module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2609_28336.Basic
public import Papers.arxiv_2609_28336.ConfidenceIntervals
public import Papers.arxiv_2609_28336.GaussianLowerHelpers

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2609_28336.Auxiliary
import Papers.arxiv_2609_28336.ExtremeValues
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Minimax Point-Estimation and Confidence-Interval Lower Bounds

This module formalizes the minimax lower bounds for the realisable Gaussian missing-data model
$\mathcal{M}(N(\theta, \sigma^2), \epsilon_1, \epsilon_2)$ in `arXiv:2609.28336v1` (Appendices
C.1.2, C.3.2, and C.4.2, supplying the lower-bound halves of Section 2.1). All confidence-interval
lower bounds are established first for randomized intervals (`minimaxLengthGaussianRand` over
`ciClassGaussianRand`) via Fubini slice integration, and then transferred immediately to
deterministic intervals (`minimaxLengthGaussian` over `ciClassGaussian`).

## Main declarations

- `a_tau_relation`: threshold separation relation $a \le \tau / 8$.
- `prop_point_estimate_lb`: minimax $(1 - \alpha)$-quantile lower bound for point estimation of
  $\theta$ under known $(\sigma, \epsilon_1, \epsilon_2)$.
- `known_eps_ci_lb_rand`, `known_eps_ci_lb`: minimax confidence-interval length lower bounds for
  known $(\epsilon_1, \epsilon_2)$ (both known $\sigma$ and unknown $\sigma \in (0, \infty)$).
- `prop_unknown_eps_q_lb_rand`, `prop_unknown_eps_q_lb`: minimax length lower bounds for known
  $\sigma$ and unknown $(\epsilon_1, \epsilon_2) \in \mathcal{E}_n'$.
- `cAllUnknown`, `prop_all_unknown_lb_rand`, `prop_all_unknown_lb`,
  `prop_all_unknown_lb_interior_rand`, `prop_all_unknown_lb_interior`: minimax length lower bounds
  for unknown $\sigma \in (0, \sigma_{\max}]$ and unknown
  $(\epsilon_1, \epsilon_2) \in \mathcal{E}_n'$ when $\sigma < \sigma_{\max}$.

## Source correspondence

- `a_tau_relation`: `lemma:a-tau-relation` (`arXiv:2609.28336v1`, Appendix C.1.2).
- `prop_point_estimate_lb`: `prop:point-estimate-lb` (`arXiv:2609.28336v1`, Appendix C.1.2).
- `known_eps_ci_lb_rand`, `known_eps_ci_lb`: direct confidence-interval length counterparts for
  `thm:gaussian-minimax-rates`(a)–(b) (`arXiv:2609.28336v1`, Section 2.1 and Appendix C.1.2).
- `prop_unknown_eps_q_lb_rand`, `prop_unknown_eps_q_lb`: `prop:unknown-eps-q-lb`
  (`arXiv:2609.28336v1`, Appendix C.3.2).
- `prop_all_unknown_lb_rand`, `prop_all_unknown_lb`: `prop:all-unknown-lb`
  (`arXiv:2609.28336v1`, Appendix C.4.2).

## Formalization Notes

In `arXiv:2609.28336v1` Appendix C.1.2, the prose remark that midpoint conversion immediately gives
confidence-interval length lower bounds from `prop:point-estimate-lb` does not account for empty or
infinite-endpoint intervals; we prove the confidence-interval lower bounds directly via
two-hypothesis testing on `ciClassGaussianRand`. Also in Appendix C.1.2, the parenthetical remark
$\log((1 - \epsilon_1) / (1 - \epsilon_1 - \epsilon_2)) \le \epsilon_2 / (1 - \epsilon_1)$ is
replaced by the sharp inequality $(1 - x) \log^2(1 / (1 - x)) \le x^2$ on $[0, 1)$ that justifies
the displayed bound. In Appendix C.4.2 (`prop:all-unknown-lb`), the proof applied the length bound
at scale $\gamma < \sigma$ rather than $\sigma$, leaving $\sigma = \sigma_{\max}$ uncovered; we
swap $(\sigma, \gamma)$ to $(\tilde{\sigma}, \sigma)$ with $\tilde{\sigma} \in (\sigma,
\sigma_{\max}]$, establishing the bound for all $0 < \sigma < \sigma_{\max}$ with explicit scale
factor `cAllUnknown σ σ_max > 0` and universal constant $1 / 48$ for
$\sigma \le (9 / 11) \sigma_{\max}$.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Known $(\epsilon_1, \epsilon_2)$ Minimax Point-Estimation and CI Lower Bounds -/

section KnownParametersLowerBounds

private lemma four_le_n_mul_sq_div {n : ℕ} {ε₁ ε₂ : ℝ} (hn : 1 ≤ n) (hε₁_lt : ε₁ < 1)
    (hregime : 2 / Real.sqrt (n * (1 - ε₁)) ≤ ε₂ / (1 - ε₁)) :
    4 ≤ (n : ℝ) * ε₂ ^ 2 / (1 - ε₁) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hc_hi : 0 < 1 - ε₁ := sub_pos.mpr hε₁_lt
  have hsq := pow_le_pow_left₀ (by positivity) hregime 2
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity)] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (n : ℝ) * (1 - ε₁))
  have hl : (n : ℝ) * (1 - ε₁) * (2 ^ 2 / ((n : ℝ) * (1 - ε₁))) = 4 := by
    field_simp [hn_pos.ne', hc_hi.ne']; ring
  have hr : (n : ℝ) * (1 - ε₁) * (ε₂ ^ 2 / (1 - ε₁) ^ 2) = (n : ℝ) * ε₂ ^ 2 / (1 - ε₁) := by
    field_simp [hc_hi.ne']
  linarith

/-- Threshold separation relation (`lemma:a-tau-relation`, Appendix C.1.2): when
`2 / √(n (1 - ε₁)) ≤ ε₂ / (1 - ε₁)` and `ε₁ + ε₂ ≤ 1 - 2 / n`, the half-separation `a` and
crossing threshold `τ` satisfy `a ≤ τ / 8`. -/
lemma a_tau_relation {n : ℕ} {σ ε₁ ε₂ : ℝ} (hn : 1 ≤ n) (hσ : 0 < σ)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hregime : 2 / Real.sqrt (n * (1 - ε₁)) ≤ ε₂ / (1 - ε₁))
    (h12 : ε₁ + ε₂ ≤ 1 - 2 / (n : ℝ)) :
    let a := σ * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
      (4 * Real.sqrt (Real.log (n * ε₂ ^ 2 / (1 - ε₁))))
    let τ := σ ^ 2 * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / (2 * a)
    a ≤ τ / 8 := by
  intro a τ
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n : 0 < 2 / (n : ℝ) := by positivity
  have hc_lo : 0 < 1 - ε₁ - ε₂ := by linarith
  have hc_hi : 0 < 1 - ε₁ := by linarith
  have hε₂_pos : 0 < ε₂ := (div_pos_iff_of_pos_right hc_hi).mp
    ((by positivity : 0 < 2 / Real.sqrt (n * (1 - ε₁))).trans_le hregime)
  have hX_ge4 : 4 ≤ (n : ℝ) * ε₂ ^ 2 / (1 - ε₁) :=
    four_le_n_mul_sq_div hn (by linarith) hregime
  have hratio_le : (1 - ε₁) / (1 - ε₁ - ε₂) ≤ (n : ℝ) * ε₂ ^ 2 / (1 - ε₁) := by
    by_cases hle4 : (1 - ε₁) / (1 - ε₁ - ε₂) ≤ 4
    · exact hle4.trans hX_ge4
    · push Not at hle4
      have hgt : 3 / 4 * (1 - ε₁) < ε₂ := by
        rw [lt_div_iff₀ hc_lo] at hle4
        linarith
      have hε₂_sq : (1 - ε₁) ^ 2 / 2 < ε₂ ^ 2 := by
        have h9 : (3 / 4 * (1 - ε₁)) ^ 2 < ε₂ ^ 2 :=
          pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
        nlinarith [sq_pos_of_pos hc_hi]
      have hn_lo : 2 ≤ (n : ℝ) * (1 - ε₁ - ε₂) := by
        have := (div_le_iff₀ hn_pos).mp (by linarith : 2 / (n : ℝ) ≤ 1 - ε₁ - ε₂)
        linarith
      rw [div_le_div_iff₀ hc_lo hc_hi]
      calc
        (1 - ε₁) * (1 - ε₁) = 2 * ((1 - ε₁) ^ 2 / 2) := by ring
        _ ≤ ((n : ℝ) * (1 - ε₁ - ε₂)) * (ε₂ ^ 2) :=
            mul_le_mul hn_lo hε₂_sq.le (by positivity) (by positivity)
        _ = (n : ℝ) * ε₂ ^ 2 * (1 - ε₁ - ε₂) := by ring
  have hratio_gt1 : 1 < (1 - ε₁) / (1 - ε₁ - ε₂) := (one_lt_div hc_lo).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) := Real.log_pos hratio_gt1
  have hlogX_pos : 0 < Real.log ((n : ℝ) * ε₂ ^ 2 / (1 - ε₁)) :=
    Real.log_pos (by linarith)
  have hlog_le : Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) ≤
      Real.log ((n : ℝ) * ε₂ ^ 2 / (1 - ε₁)) :=
    Real.log_le_log (by positivity) hratio_le
  have hτ_eq : τ = 2 * σ * Real.sqrt (Real.log ((n : ℝ) * ε₂ ^ 2 / (1 - ε₁))) := by
    dsimp [τ, a]
    have hsq_ne : Real.sqrt (Real.log ((n : ℝ) * ε₂ ^ 2 / (1 - ε₁))) ≠ 0 := by positivity
    field_simp [hσ.ne', hlog_pos.ne', hsq_ne]
    ring
  rw [hτ_eq]
  dsimp [a]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : Real.sqrt (Real.log ((n : ℝ) * ε₂ ^ 2 / (1 - ε₁))) *
      Real.sqrt (Real.log ((n : ℝ) * ε₂ ^ 2 / (1 - ε₁))) =
      Real.log ((n : ℝ) * ε₂ ^ 2 / (1 - ε₁)) := Real.mul_self_sqrt hlogX_pos.le
  nlinarith

private lemma mnar_known_klDiv_le {a σ ε₁ ε₂ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 < ε₂) (h12 : ε₁ + ε₂ < 1) :
    let c_lo := 1 - ε₁ - ε₂
    let c_hi := 1 - ε₁
    let τ := σ ^ 2 * Real.log (c_hi / c_lo) / (2 * a)
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let f₁ : ℝ → ℝ := fun x ↦ min (c_hi * gaussianPDFReal (-a) v x)
      (max (c_lo * gaussianPDFReal (-a) v x) (c_lo * gaussianPDFReal a v x))
    let f₂ : ℝ → ℝ := fun x ↦ f₁ (-x)
    let c := 1 - ∫ x, f₁ x
    measureOfDensity volume f₁ c ∈ realisableModel (normalDist (-a) σ) ε₁ ε₂ ∧
      measureOfDensity volume f₂ c ∈ realisableModel (normalDist a σ) ε₁ ε₂ ∧
      klDiv (measureOfDensity volume f₁ c) (measureOfDensity volume f₂ c) ≤
        ENNReal.ofReal ((4 * a ^ 2 * c_lo / σ ^ 2) * gaussianQ ((τ - a) / σ)) := by
  intro c_lo c_hi τ v f₁ f₂ c
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  have hlo_pos : 0 < c_lo := by dsimp [c_lo]; linarith
  have hhi_pos : 0 < c_hi := by dsimp [c_hi]; linarith
  have hlo_le_hi : c_lo ≤ c_hi := by dsimp [c_lo, c_hi]; linarith
  have hτ_pos : 0 < τ := by
    have hgt1 : 1 < c_hi / c_lo := (one_lt_div hlo_pos).mpr (by dsimp [c_lo, c_hi]; linarith)
    have hlog : 0 < Real.log (c_hi / c_lo) := Real.log_pos hgt1
    dsimp [τ]; positivity
  have hf₂_alt : ∀ x, f₂ x = min (c_hi * gaussianPDFReal a v x)
      (max (c_lo * gaussianPDFReal (-a) v x) (c_lo * gaussianPDFReal a v x)) := fun x ↦ by
    dsimp [f₂, f₁]
    rw [TauCeti.Probability.gaussianPDFReal_neg (-a) v x, neg_neg,
      TauCeti.Probability.gaussianPDFReal_neg a v x, max_comm]
  have hf₁_bounds : ∀ x, c_lo * gaussianPDFReal (-a) v x ≤ f₁ x ∧
      f₁ x ≤ c_hi * gaussianPDFReal (-a) v x := fun x ↦
    ⟨le_min (mul_le_mul_of_nonneg_right hlo_le_hi (gaussianPDFReal_nonneg _ _ _))
      (le_max_left _ _), min_le_left _ _⟩
  have hf₂_bounds : ∀ x, c_lo * gaussianPDFReal a v x ≤ f₂ x ∧
      f₂ x ≤ c_hi * gaussianPDFReal a v x := fun x ↦ by
    rw [hf₂_alt x]
    exact ⟨le_min (mul_le_mul_of_nonneg_right hlo_le_hi (gaussianPDFReal_nonneg _ _ _))
      (le_max_right _ _), min_le_left _ _⟩
  have hf₁_meas : Measurable f₁ :=
    ((measurable_gaussianPDFReal (-a) v).const_mul _).min
      (((measurable_gaussianPDFReal (-a) v).const_mul _).max
        ((measurable_gaussianPDFReal a v).const_mul _))
  have hf₂_meas : Measurable f₂ := hf₁_meas.comp measurable_neg
  have hf₁_int : Integrable f₁ :=
    ((integrable_gaussianPDFReal (-a) v).const_mul c_hi).inf
      (((integrable_gaussianPDFReal (-a) v).const_mul c_lo).sup
        ((integrable_gaussianPDFReal a v).const_mul c_lo))
  have hf₂_int : Integrable f₂ := hf₁_int.comp_neg
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦
    (mul_nonneg hlo_pos.le (gaussianPDFReal_nonneg _ _ _)).trans (hf₁_bounds x).1
  have hf₂_pos : ∀ x, 0 < f₂ x := fun x ↦
    (mul_pos hlo_pos (gaussianPDFReal_pos a v x hv)).trans_le (hf₂_bounds x).1
  have hint_le : ∫ x, f₁ x ≤ c_hi := by
    calc
      ∫ x, f₁ x ≤ ∫ x, c_hi * gaussianPDFReal (-a) v x :=
        integral_mono hf₁_int ((integrable_gaussianPDFReal (-a) v).const_mul c_hi)
          (fun x ↦ (hf₁_bounds x).2)
      _ = c_hi := by rw [integral_const_mul, integral_gaussianPDFReal_eq_one (-a) hv, mul_one]
  have hc_nn : 0 ≤ c := by dsimp [c, c_hi] at *; linarith
  have htot₁ : (∫ x, f₁ x) + c = 1 := by dsimp [c]; ring
  have htot₂ : (∫ x, f₂ x) + c = 1 := by
    have heq : ∫ x, f₂ x = ∫ x, f₁ x := integral_neg_eq_self f₁ volume
    rw [heq]; exact htot₁
  have hM₁ : measureOfDensity volume f₁ c ∈ realisableModel (normalDist (-a) σ) ε₁ ε₂ :=
    mem_realisableModel_normalDist_of_density hσ hf₁_int hf₁_nn hc_nn htot₁ hε₁ hε₂.le h12.le
      hf₁_bounds
  have hM₂ : measureOfDensity volume f₂ c ∈ realisableModel (normalDist a σ) ε₁ ε₂ :=
    mem_realisableModel_normalDist_of_density hσ hf₂_int (fun x ↦ (hf₂_pos x).le) hc_nn htot₂
      hε₁ hε₂.le h12.le hf₂_bounds
  refine ⟨hM₁, hM₂, ?_⟩
  have hlog_ratio : Real.log (c_hi / c_lo) = 2 * a * τ / σ ^ 2 := by
    dsimp [τ]; field_simp [ha.ne', hσ.ne']
  have hexp_ratio : c_hi = c_lo * Real.exp (2 * a * τ / σ ^ 2) := by
    rw [← hlog_ratio, Real.exp_log (div_pos hhi_pos hlo_pos), mul_div_cancel₀ _ hlo_pos.ne']
  have hφ_rel : ∀ x, gaussianPDFReal a v x =
      gaussianPDFReal (-a) v x * Real.exp (2 * a * x / σ ^ 2) := fun x ↦ by
    change gaussianPDFReal a ⟨σ ^ 2, sq_nonneg σ⟩ x =
      gaussianPDFReal (-a) ⟨σ ^ 2, sq_nonneg σ⟩ x * _
    rw [gaussianPDFReal_div_eq_exp a (-a) hσ x]
    congr 2; ring
  have hf₁_piece : ∀ x,
      (x ≤ 0 → f₁ x = c_lo * gaussianPDFReal (-a) v x) ∧
      (0 ≤ x → x ≤ τ → f₁ x = c_lo * gaussianPDFReal a v x) ∧
      (τ ≤ x → f₁ x = c_hi * gaussianPDFReal (-a) v x) := fun x ↦ by
    have hpos_m : 0 < gaussianPDFReal (-a) v x := gaussianPDFReal_pos (-a) v x hv
    refine ⟨fun hx0 ↦ ?_, fun hx0 hxτ ↦ ?_, fun hxτ ↦ ?_⟩
    · have hexp_le : Real.exp (2 * a * x / σ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx0)
          (sq_nonneg σ))
      have hle1 : c_lo * gaussianPDFReal a v x ≤ c_lo * gaussianPDFReal (-a) v x := by
        rw [hφ_rel x, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hlo_pos.le hpos_m.le)).trans_eq
          (mul_one _)
      dsimp [f₁]; rw [max_eq_left hle1, min_eq_right
        (mul_le_mul_of_nonneg_right hlo_le_hi hpos_m.le)]
    · have hexp_ge : 1 ≤ Real.exp (2 * a * x / σ ^ 2) := Real.one_le_exp (by positivity)
      have hexp_le : Real.exp (2 * a * x / σ ^ 2) ≤ Real.exp (2 * a * τ / σ ^ 2) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxτ (by positivity)) (sq_nonneg σ))
      have hge1 : c_lo * gaussianPDFReal (-a) v x ≤ c_lo * gaussianPDFReal a v x := by
        rw [hφ_rel x, ← mul_assoc]
        exact (mul_one _).symm.trans_le
          (mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg hlo_pos.le hpos_m.le))
      have hle2 : c_lo * gaussianPDFReal a v x ≤ c_hi * gaussianPDFReal (-a) v x := by
        rw [hφ_rel x, hexp_ratio, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hlo_pos.le hpos_m.le)).trans_eq
          (by ring)
      dsimp [f₁]; rw [max_eq_right hge1, min_eq_right hle2]
    · have hexp_ge : Real.exp (2 * a * τ / σ ^ 2) ≤ Real.exp (2 * a * x / σ ^ 2) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxτ (by positivity)) (sq_nonneg σ))
      have hge2 : c_hi * gaussianPDFReal (-a) v x ≤ c_lo * gaussianPDFReal a v x := by
        rw [hφ_rel x, hexp_ratio]
        calc c_lo * Real.exp (2 * a * τ / σ ^ 2) * gaussianPDFReal (-a) v x
            = c_lo * gaussianPDFReal (-a) v x * Real.exp (2 * a * τ / σ ^ 2) := by ring
          _ ≤ c_lo * gaussianPDFReal (-a) v x * Real.exp (2 * a * x / σ ^ 2) :=
              mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg hlo_pos.le hpos_m.le)
          _ = c_lo * (gaussianPDFReal (-a) v x * Real.exp (2 * a * x / σ ^ 2)) := by ring
      have hge1 : c_lo * gaussianPDFReal (-a) v x ≤ c_lo * gaussianPDFReal a v x :=
        (mul_le_mul_of_nonneg_right hlo_le_hi hpos_m.le).trans hge2
      dsimp [f₁]; rw [max_eq_right hge1, min_eq_left hge2]
  have hllr_pt : ∀ x, f₁ x * Real.log (f₁ x / f₂ x) =
      c_lo * (2 * a / σ ^ 2) * (max (-x - τ) 0 * gaussianPDFReal a v (-x)) -
        c_hi * (2 * a / σ ^ 2) * (max (x - τ) 0 * gaussianPDFReal (-a) v x) := fun x ↦ by
    have hpos_m : 0 < gaussianPDFReal (-a) v x := gaussianPDFReal_pos (-a) v x hv
    by_cases hx_lt : x ≤ -τ
    · have hv1 := (hf₁_piece x).1 (hx_lt.trans (by linarith))
      have hv2 : f₂ x = c_hi * gaussianPDFReal a v x := by
        dsimp [f₂]
        rw [(hf₁_piece (-x)).2.2 (by linarith), TauCeti.Probability.gaussianPDFReal_neg, neg_neg]
      have hlog : Real.log (f₁ x / f₂ x) = (2 * a / σ ^ 2) * (-x - τ) := by
        rw [hv1, hv2, hexp_ratio, hφ_rel x]
        have hdiv : c_lo * gaussianPDFReal (-a) v x / (c_lo * Real.exp (2 * a * τ / σ ^ 2) *
            (gaussianPDFReal (-a) v x * Real.exp (2 * a * x / σ ^ 2))) =
            Real.exp ((2 * a / σ ^ 2) * (-x - τ)) := by
          rw [div_eq_iff (by positivity)]
          have hex : Real.exp ((2 * a / σ ^ 2) * (-x - τ)) *
              (Real.exp (2 * a * τ / σ ^ 2) * Real.exp (2 * a * x / σ ^ 2)) = 1 := by
            rw [← Real.exp_add, ← Real.exp_add, show (2 * a / σ ^ 2) * (-x - τ) +
              (2 * a * τ / σ ^ 2 + 2 * a * x / σ ^ 2) = 0 by ring, Real.exp_zero]
          calc c_lo * gaussianPDFReal (-a) v x =
              c_lo * gaussianPDFReal (-a) v x * 1 := (mul_one _).symm
            _ = _ := by rw [← hex]; ring
        rw [hdiv, Real.log_exp]
      rw [hlog, hv1, max_eq_left (by linarith : 0 ≤ -x - τ),
        max_eq_right (by linarith : x - τ ≤ 0), TauCeti.Probability.gaussianPDFReal_neg a v x]
      ring
    · push Not at hx_lt
      by_cases hx_gt : τ ≤ x
      · have hv1 := (hf₁_piece x).2.2 hx_gt
        have hv2 : f₂ x = c_lo * gaussianPDFReal a v x := by
          dsimp [f₂]
          rw [(hf₁_piece (-x)).1 (by linarith), TauCeti.Probability.gaussianPDFReal_neg, neg_neg]
        have hlog : Real.log (f₁ x / f₂ x) = -(2 * a / σ ^ 2) * (x - τ) := by
          rw [hv1, hv2, hexp_ratio, hφ_rel x]
          have hdiv : c_lo * Real.exp (2 * a * τ / σ ^ 2) * gaussianPDFReal (-a) v x /
              (c_lo * (gaussianPDFReal (-a) v x * Real.exp (2 * a * x / σ ^ 2))) =
              Real.exp (-(2 * a / σ ^ 2) * (x - τ)) := by
            rw [div_eq_iff (by positivity)]
            have hex : Real.exp (-(2 * a / σ ^ 2) * (x - τ)) * Real.exp (2 * a * x / σ ^ 2) =
                Real.exp (2 * a * τ / σ ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
            calc c_lo * Real.exp (2 * a * τ / σ ^ 2) * gaussianPDFReal (-a) v x
              _ = c_lo * (Real.exp (-(2 * a / σ ^ 2) * (x - τ)) * Real.exp (2 * a * x / σ ^ 2)) *
                  gaussianPDFReal (-a) v x := by rw [hex]
              _ = _ := by ring
          rw [hdiv, Real.log_exp]
        rw [hlog, hv1, max_eq_right (by linarith : -x - τ ≤ 0),
          max_eq_left (by linarith : 0 ≤ x - τ)]
        ring
      · push Not at hx_gt
        have heq12 : f₁ x = f₂ x := by
          by_cases hx0 : x ≤ 0
          · dsimp [f₂]; rw [(hf₁_piece x).1 hx0,
              (hf₁_piece (-x)).2.1 (by linarith) (by linarith),
              TauCeti.Probability.gaussianPDFReal_neg]
          · push Not at hx0
            dsimp [f₂]; rw [(hf₁_piece x).2.1 hx0.le hx_gt.le, (hf₁_piece (-x)).1 (by linarith),
              TauCeti.Probability.gaussianPDFReal_neg, neg_neg]
        rw [heq12, div_self (hf₂_pos x).ne', Real.log_one, mul_zero,
          max_eq_right (by linarith : -x - τ ≤ 0), max_eq_right (by linarith : x - τ ≤ 0)]
        ring
  let u₁ : ℝ := (τ - a) / σ
  let u₂ : ℝ := (τ + a) / σ
  let g₁ : ℝ → ℝ := fun z ↦ σ * (max (z - u₁) 0 * gaussianPDFReal 0 1 z)
  let g₂ : ℝ → ℝ := fun z ↦ σ * (max (z - u₂) 0 * gaussianPDFReal 0 1 z)
  have hramp₁_eq : (fun x ↦ max (x - τ) 0 * gaussianPDFReal a v x) =
      fun x ↦ g₁ ((x - a) / σ) / σ := by
    ext x
    change max (x - τ) 0 * gaussianPDFReal a ⟨σ ^ 2, sq_nonneg σ⟩ x = g₁ ((x - a) / σ) / σ
    rw [gaussianPDFReal_scale_eq a hσ x]
    have hxt : x - τ = σ * ((x - a) / σ - u₁) := by dsimp [u₁]; field_simp [hσ.ne']; ring
    have hmax : max (σ * ((x - a) / σ - u₁)) 0 = σ * max ((x - a) / σ - u₁) 0 := by
      rw [mul_max_of_nonneg _ 0 hσ.le, mul_zero]
    rw [hxt, hmax]; dsimp [g₁]; ring
  have hramp₂_eq : (fun x ↦ max (x - τ) 0 * gaussianPDFReal (-a) v x) =
      fun x ↦ g₂ ((x - (-a)) / σ) / σ := by
    ext x
    change max (x - τ) 0 * gaussianPDFReal (-a) ⟨σ ^ 2, sq_nonneg σ⟩ x = g₂ ((x - (-a)) / σ) / σ
    rw [gaussianPDFReal_scale_eq (-a) hσ x]
    have hxt : x - τ = σ * ((x - (-a)) / σ - u₂) := by dsimp [u₂]; field_simp [hσ.ne']; ring
    have hmax : max (σ * ((x - (-a)) / σ - u₂)) 0 = σ * max ((x - (-a)) / σ - u₂) 0 := by
      rw [mul_max_of_nonneg _ 0 hσ.le, mul_zero]
    rw [hxt, hmax]; dsimp [g₂]; ring
  have hint_r₁ : Integrable (fun x ↦ max (-x - τ) 0 * gaussianPDFReal a v (-x)) := by
    have h1 : Integrable (fun x ↦ max (x - τ) 0 * gaussianPDFReal a v x) := by
      rw [hramp₁_eq]
      exact integrable_scale_shift ((integrable_ramp_mul_gaussianPDFReal u₁).const_mul σ) a hσ
    exact h1.comp_neg
  have hint_r₂ : Integrable (fun x ↦ max (x - τ) 0 * gaussianPDFReal (-a) v x) := by
    rw [hramp₂_eq]
    exact integrable_scale_shift ((integrable_ramp_mul_gaussianPDFReal u₂).const_mul σ) (-a) hσ
  have hllr_int : Integrable (fun x ↦ f₁ x * Real.log (f₁ x / f₂ x)) := by
    rw [funext hllr_pt]; exact (hint_r₁.const_mul _).sub (hint_r₂.const_mul _)
  refine (klDiv_measureOfDensity_le hf₁_meas hf₂_meas hf₁_int hf₂_int hf₁_nn hf₂_pos
    hc_nn le_rfl htot₁ htot₂ hllr_int).trans (ENNReal.ofReal_le_ofReal ?_)
  have hint_eval₁ : ∫ x, max (-x - τ) 0 * gaussianPDFReal a v (-x) =
      σ * ∫ z, max (z - u₁) 0 * gaussianPDFReal 0 1 z := by
    rw [integral_neg_eq_self (fun y ↦ max (y - τ) 0 * gaussianPDFReal a v y) volume,
      hramp₁_eq, integral_scale_shift g₁ a hσ]
    exact integral_const_mul σ _
  have hint_eval₂ : ∫ x, max (x - τ) 0 * gaussianPDFReal (-a) v x =
      σ * ∫ z, max (z - u₂) 0 * gaussianPDFReal 0 1 z := by
    rw [hramp₂_eq, integral_scale_shift g₂ (-a) hσ]
    exact integral_const_mul σ _
  have hr₂_nn : 0 ≤ ∫ z, max (z - u₂) 0 * gaussianPDFReal 0 1 z :=
    integral_nonneg fun z ↦ mul_nonneg (le_max_right _ _) (gaussianPDFReal_nonneg 0 1 z)
  have hdiff := ramp_diff_gaussian_le u₁ (by positivity : 0 ≤ 2 * a / σ)
  rw [show u₁ + 2 * a / σ = u₂ by dsimp [u₁, u₂]; ring] at hdiff
  have hint_sub : (∫ z, max (z - u₁) 0 * gaussianPDFReal 0 1 z) -
      ∫ z, max (z - u₂) 0 * gaussianPDFReal 0 1 z ≤ (2 * a / σ) * gaussianQ u₁ := by
    rw [← integral_sub (integrable_ramp_mul_gaussianPDFReal u₁)
      (integrable_ramp_mul_gaussianPDFReal u₂)] at *
    simpa [sub_mul] using hdiff
  rw [funext hllr_pt, integral_sub (hint_r₁.const_mul _) (hint_r₂.const_mul _),
    integral_const_mul, integral_const_mul, hint_eval₁, hint_eval₂]
  have hdrop_hi : c_lo * (2 * a / σ ^ 2) * (σ * ∫ z, max (z - u₂) 0 * gaussianPDFReal 0 1 z) ≤
      c_hi * (2 * a / σ ^ 2) * (σ * ∫ z, max (z - u₂) 0 * gaussianPDFReal 0 1 z) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo_le_hi (by positivity))
      (mul_nonneg hσ.le hr₂_nn)
  calc
    c_lo * (2 * a / σ ^ 2) * (σ * ∫ z, max (z - u₁) 0 * gaussianPDFReal 0 1 z) -
        c_hi * (2 * a / σ ^ 2) * (σ * ∫ z, max (z - u₂) 0 * gaussianPDFReal 0 1 z)
      ≤ c_lo * (2 * a / σ ^ 2) * σ *
          ((∫ z, max (z - u₁) 0 * gaussianPDFReal 0 1 z) -
            ∫ z, max (z - u₂) 0 * gaussianPDFReal 0 1 z) := by linarith
    _ ≤ c_lo * (2 * a / σ ^ 2) * σ * ((2 * a / σ) * gaussianQ u₁) :=
        mul_le_mul_of_nonneg_left hint_sub (by positivity)
    _ = (4 * a ^ 2 * c_lo / σ ^ 2) * gaussianQ ((τ - a) / σ) := by
        dsimp [u₁]; field_simp [hσ.ne']; ring

private lemma mnar_known_n_kl_le_128 {n : ℕ} {σ ε₁ ε₂ : ℝ} (hn : 1 ≤ n) (hσ : 0 < σ)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hregime : 2 / Real.sqrt (n * (1 - ε₁)) ≤ ε₂ / (1 - ε₁))
    (h12 : ε₁ + ε₂ ≤ 1 - 2 / (n : ℝ)) :
    let X := (n : ℝ) * ε₂ ^ 2 / (1 - ε₁)
    let a' := σ * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / (8 * Real.sqrt (Real.log X))
    0 < a' ∧ ∃ M₁ ∈ realisableModel (normalDist (-a') σ) ε₁ ε₂,
      ∃ M₂ ∈ realisableModel (normalDist a' σ) ε₁ ε₂,
        klDiv M₁ M₂ ≤ ENNReal.ofReal (1 / (128 * (n : ℝ))) := by
  intro X a'
  have hn_pos : (0 : ℝ) < n := by positivity
  have hc_lo : 0 < 1 - ε₁ - ε₂ := by
    have : 0 < 2 / (n : ℝ) := by positivity
    linarith
  have hc_hi : 0 < 1 - ε₁ := by linarith
  have hε₂_pos : 0 < ε₂ := (div_pos_iff_of_pos_right hc_hi).mp
    ((by positivity : 0 < 2 / Real.sqrt (n * (1 - ε₁))).trans_le hregime)
  have hX_ge4 : 4 ≤ X := four_le_n_mul_sq_div hn (by linarith) hregime
  have hlogX_gt1 : 1 < Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4)).trans_le hX_ge4)
  have hlog_pos : 0 < Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) :=
    Real.log_pos ((one_lt_div hc_lo).mpr (by linarith))
  have ha'_pos : 0 < a' := by dsimp [a']; positivity
  refine ⟨ha'_pos, ?_⟩
  rcases mnar_known_klDiv_le (a := a') ha'_pos hσ hε₁ hε₂_pos (by linarith) with ⟨hM₁, hM₂, hkl⟩
  refine ⟨_, hM₁, _, hM₂, hkl.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  let a := σ * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / (4 * Real.sqrt (Real.log X))
  let τ := σ ^ 2 * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / (2 * a)
  let τ' := σ ^ 2 * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / (2 * a')
  have hrel : a ≤ τ / 8 := a_tau_relation hn hσ hε₁ hε₂ hregime h12
  have hsq_ne : Real.sqrt (Real.log X) ≠ 0 := by positivity
  have hτ'_eq : τ' = 4 * σ * Real.sqrt (Real.log X) := by
    dsimp [τ', a']; field_simp [hσ.ne', hlog_pos.ne', hsq_ne]; ring
  have hτ_eq : τ = 2 * σ * Real.sqrt (Real.log X) := by
    dsimp [τ, a]; field_simp [hσ.ne', hlog_pos.ne', hsq_ne]; ring
  have ha'_eq : a' = a / 2 := by dsimp [a', a]; ring
  have hu_ge : 3 * Real.sqrt (Real.log X) ≤ (τ' - a') / σ := by
    rw [le_div_iff₀ hσ]; nlinarith [Real.sqrt_pos.mpr (zero_lt_one.trans hlogX_gt1)]
  have hQ_le : gaussianQ ((τ' - a') / σ) ≤ 1 / (2 * X ^ 2) := by
    refine (gaussianQ_le_half_exp ((by positivity : 0 ≤ 3 * Real.sqrt (Real.log X)).trans
      hu_ge)).trans ?_
    have h9 : (3 * Real.sqrt (Real.log X)) ^ 2 ≤ ((τ' - a') / σ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hu_ge 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h9
    have hexp_le : Real.exp (-((τ' - a') / σ) ^ 2 / 2) ≤ X⁻¹ ^ 2 := by
      have harg : -((τ' - a') / σ) ^ 2 / 2 ≤ Real.log (X⁻¹ ^ 2) := by
        rw [Real.log_pow, Real.log_inv]; linarith
      exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (by positivity))
    calc 1 / 2 * Real.exp (-((τ' - a') / σ) ^ 2 / 2) ≤ 1 / 2 * (X⁻¹ ^ 2) := by gcongr
      _ = 1 / (2 * X ^ 2) := by ring
  have hlog_sq : (1 - ε₁ - ε₂) * (Real.log ((1 - ε₁) / (1 - ε₁ - ε₂))) ^ 2 ≤
      ε₂ ^ 2 / (1 - ε₁) := by
    let x := ε₂ / (1 - ε₁)
    have h1x : 1 - x = (1 - ε₁ - ε₂) / (1 - ε₁) := by dsimp [x]; field_simp [hc_hi.ne']
    have hbase := one_sub_mul_sq_log_inv_le_sq (by positivity : 0 ≤ x)
      ((div_lt_one hc_hi).mpr (by linarith))
    rw [h1x, one_div_div] at hbase
    have hmul := mul_le_mul_of_nonneg_left hbase hc_hi.le
    have hl : (1 - ε₁) * ((1 - ε₁ - ε₂) / (1 - ε₁) *
        (Real.log ((1 - ε₁) / (1 - ε₁ - ε₂))) ^ 2) =
        (1 - ε₁ - ε₂) * (Real.log ((1 - ε₁) / (1 - ε₁ - ε₂))) ^ 2 := by field_simp [hc_hi.ne']
    have hr : (1 - ε₁) * x ^ 2 = ε₂ ^ 2 / (1 - ε₁) := by dsimp [x]; field_simp [hc_hi.ne']
    linarith
  have ha'2 : 4 * a' ^ 2 * (1 - ε₁ - ε₂) / σ ^ 2 ≤ X / (16 * (n : ℝ) * Real.log X) := by
    have heq : 4 * a' ^ 2 * (1 - ε₁ - ε₂) / σ ^ 2 =
        ((1 - ε₁ - ε₂) * (Real.log ((1 - ε₁) / (1 - ε₁ - ε₂))) ^ 2) / (16 * Real.log X) := by
      dsimp [a']; field_simp [hσ.ne', hsq_ne]; rw [Real.sq_sqrt (by positivity)]; ring
    rw [heq, show ε₂ ^ 2 / (1 - ε₁) = X / (n : ℝ) by dsimp [X]; field_simp [hn_pos.ne']] at *
    calc _ ≤ (X / (n : ℝ)) / (16 * Real.log X) := by gcongr
      _ = X / (16 * (n : ℝ) * Real.log X) := by ring
  calc
    (4 * a' ^ 2 * (1 - ε₁ - ε₂) / σ ^ 2) * gaussianQ ((τ' - a') / σ)
      ≤ (X / (16 * (n : ℝ) * Real.log X)) * (1 / (2 * X ^ 2)) :=
        mul_le_mul ha'2 hQ_le (gaussianQ_pos _).le (by positivity)
    _ = 1 / (32 * (n : ℝ) * X * Real.log X) := by
        have hX_pos : 0 < X := by linarith
        field_simp [hX_pos.ne', hn_pos.ne', (zero_lt_one.trans hlogX_gt1).ne']; ring
    _ ≤ 1 / (128 * (n : ℝ)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hXl : 4 ≤ X * Real.log X := by nlinarith
        nlinarith

private lemma subregime_known_log_le {n : ℕ} {ε₁ ε₂ : ℝ} (hn : 1 ≤ n)
    (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1 - 2 / (n : ℝ))
    (hsmall : ε₂ / (1 - ε₁) < 2 / Real.sqrt (n * (1 - ε₁))) :
    Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
        Real.sqrt (max 1 (Real.log ((n : ℝ) * ε₂ ^ 2 / (1 - ε₁)))) ≤
      9 / Real.sqrt (n * (1 - ε₁)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hc_lo : 0 < 1 - ε₁ - ε₂ := by
    have : 0 < 2 / (n : ℝ) := by positivity
    linarith
  have hc_hi : 0 < 1 - ε₁ := by linarith
  let x := ε₂ / (1 - ε₁)
  have h1x_ge : 2 / 9 ≤ 1 - x := by
    by_cases hu : (n : ℝ) * (1 - ε₁) ≤ 9
    · have h2 : 2 ≤ (n : ℝ) * (1 - ε₁ - ε₂) := by
        have := (div_le_iff₀ hn_pos).mp (by linarith : 2 / (n : ℝ) ≤ 1 - ε₁ - ε₂); linarith
      have h1xeq : 1 - x = ((n : ℝ) * (1 - ε₁ - ε₂)) / ((n : ℝ) * (1 - ε₁)) := by
        dsimp [x]; field_simp [hc_hi.ne', hn_pos.ne']
      rw [h1xeq, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    · push Not at hu
      have hsq3 : 3 < Real.sqrt ((n : ℝ) * (1 - ε₁)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have hlt23 : 2 / Real.sqrt ((n : ℝ) * (1 - ε₁)) < 2 / 3 :=
        div_lt_div_of_pos_left two_pos (by norm_num) hsq3
      linarith
  have hratio_eq : (1 - ε₁) / (1 - ε₁ - ε₂) = 1 / (1 - x) := by
    dsimp [x]; field_simp [hc_hi.ne', hc_lo.ne']
  have hlog_le : Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) ≤ 9 / Real.sqrt (n * (1 - ε₁)) := by
    rw [hratio_eq]
    calc Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = x / (1 - x) := by field_simp [(by linarith : 1 - x ≠ 0)]; ring
      _ ≤ x / (2 / 9) := div_le_div_of_nonneg_left (div_nonneg hε₂ hc_hi.le) (by norm_num) h1x_ge
      _ ≤ 9 / 2 * (2 / Real.sqrt (n * (1 - ε₁))) := by linarith
      _ = 9 / Real.sqrt (n * (1 - ε₁)) := by ring
  exact (div_le_self (Real.log_nonneg ((one_le_div hc_lo).mpr (by linarith)))
    (Real.one_le_sqrt.mpr (le_max_left _ _))).trans hlog_le

private lemma mcar_known_pair_kl_le_128 {n : ℕ} (hn : 1 ≤ n) {σ ε₁ ε₂ : ℝ} (hσ : 0 < σ)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1 - 2 / (n : ℝ)) :
    let a_mcar := σ / (16 * Real.sqrt ((n : ℝ) * (1 - ε₁)))
    0 < a_mcar ∧
      ∃ M₁ ∈ realisableModel (normalDist (-a_mcar) σ) ε₁ ε₂,
      ∃ M₂ ∈ realisableModel (normalDist a_mcar σ) ε₁ ε₂,
        klDiv M₁ M₂ ≤ ENNReal.ofReal (1 / (128 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h12_lt1 : ε₁ + ε₂ < 1 := by
    have : 0 < 2 / (n : ℝ) := by positivity
    linarith
  have hc_hi : 0 < 1 - ε₁ := by linarith
  let a_mcar := σ / (16 * Real.sqrt ((n : ℝ) * (1 - ε₁)))
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  let M₁ := measureOfDensity volume (fun x ↦ (1 - ε₁) * gaussianPDFReal (-a_mcar) v x) ε₁
  let M₂ := measureOfDensity volume (fun x ↦ (1 - ε₁) * gaussianPDFReal a_mcar v x) ε₁
  have hM : ∀ θ, measureOfDensity volume (fun x ↦ (1 - ε₁) * gaussianPDFReal θ v x) ε₁ ∈
      realisableModel (normalDist θ σ) ε₁ ε₂ := fun θ ↦ by
    refine mem_realisableModel_normalDist_of_density hσ
      ((integrable_gaussianPDFReal θ v).const_mul _)
      (fun x ↦ mul_nonneg hc_hi.le (gaussianPDFReal_nonneg _ _ _)) hε₁ ?_ hε₁ hε₂ h12_lt1.le
      fun x ↦ ⟨mul_le_mul_of_nonneg_right (by linarith) (gaussianPDFReal_nonneg _ _ _), le_rfl⟩
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one θ hv, mul_one, sub_add_cancel]
  refine ⟨by positivity, M₁, hM (-a_mcar), M₂, hM a_mcar, ?_⟩
  refine (mcar_klDiv_le hσ hε₁ (by linarith)).trans_eq ?_
  congr 1; dsimp [a_mcar]
  have hsq_ne : Real.sqrt ((n : ℝ) * (1 - ε₁)) ≠ 0 := by positivity
  field_simp [hσ.ne', hsq_ne, hn_pos.ne', hc_hi.ne']; rw [Real.sq_sqrt (by positivity)]; ring

private lemma known_eps_combine_bounds {n : ℕ} {σ ε₁ ε₂ c k : ℝ} (hn : 1 ≤ n) (hσ : 0 < σ)
    (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1 - 2 / (n : ℝ)) (hk : 0 < k) (hck : 160 * c ≤ k)
    {target : ℝ≥0∞}
    (hmcar : ENNReal.ofReal (k * (σ / (16 * Real.sqrt ((n : ℝ) * (1 - ε₁))))) ≤ target)
    (hmnar : 2 / Real.sqrt ((n : ℝ) * (1 - ε₁)) ≤ ε₂ / (1 - ε₁) →
      ENNReal.ofReal (k * (σ * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
        (8 * Real.sqrt (Real.log ((n : ℝ) * ε₂ ^ 2 / (1 - ε₁)))))) ≤ target) :
    ENNReal.ofReal (c * σ * (1 / Real.sqrt (n * (1 - ε₁)) +
      Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
        Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁)))))) ≤ target := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hc_lo : 0 < 1 - ε₁ - ε₂ := by
    have : 0 < 2 / (n : ℝ) := by positivity
    linarith
  have hc_hi : 0 < 1 - ε₁ := by linarith
  let a_mcar := σ / (16 * Real.sqrt ((n : ℝ) * (1 - ε₁)))
  by_cases hregime : 2 / Real.sqrt ((n : ℝ) * (1 - ε₁)) ≤ ε₂ / (1 - ε₁)
  · let X := (n : ℝ) * ε₂ ^ 2 / (1 - ε₁)
    let a' := σ * Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / (8 * Real.sqrt (Real.log X))
    have hX_ge4 : 4 ≤ X := four_le_n_mul_sq_div hn (by linarith) hregime
    have hmax_eq : max 1 (Real.log X) = Real.log X := max_eq_right
      ((Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
        ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4)).le.trans hX_ge4)))
    have hlog_nn : 0 ≤ Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) :=
      Real.log_nonneg ((one_le_div hc_lo).mpr (by linarith))
    have ha'_nn : 0 ≤ k * a' := by dsimp [a']; positivity
    have hcomb : c * σ * (1 / Real.sqrt ((n : ℝ) * (1 - ε₁)) +
        Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / Real.sqrt (Real.log X)) ≤
        (1 / 10 : ℝ) * (k * a_mcar) + (1 / 20 : ℝ) * (k * a') := by
      have hterm : 0 ≤ σ * (1 / Real.sqrt ((n : ℝ) * (1 - ε₁)) +
          Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / Real.sqrt (Real.log X)) := by positivity
      have hid : k / 160 * σ * (1 / Real.sqrt ((n : ℝ) * (1 - ε₁)) +
          Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) / Real.sqrt (Real.log X)) =
          (1 / 10 : ℝ) * (k * a_mcar) + (1 / 20 : ℝ) * (k * a') := by
        dsimp [a_mcar, a', X]; ring
      nlinarith only [hck, hterm, hid]
    rw [hmax_eq]
    rcases le_total (k * a_mcar) (k * a') with hle | hle
    · exact (ENNReal.ofReal_le_ofReal (hcomb.trans (by linarith only [hle, ha'_nn]))).trans
        (hmnar hregime)
    · exact (ENNReal.ofReal_le_ofReal (hcomb.trans (by linarith only [hle, ha'_nn]))).trans hmcar
  · push Not at hregime
    have hsub := subregime_known_log_le hn hε₂ h12 hregime
    refine (ENNReal.ofReal_le_ofReal ?_).trans hmcar
    have hlog_nn : 0 ≤ Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) :=
      Real.log_nonneg ((one_le_div hc_lo).mpr (by linarith))
    have hterm : 0 ≤ σ * (1 / Real.sqrt ((n : ℝ) * (1 - ε₁)) +
        Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
          Real.sqrt (max 1 (Real.log ((n : ℝ) * ε₂ ^ 2 / (1 - ε₁))))) := by positivity
    have h1 : c * σ * (1 / Real.sqrt ((n : ℝ) * (1 - ε₁)) +
        Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
          Real.sqrt (max 1 (Real.log ((n : ℝ) * ε₂ ^ 2 / (1 - ε₁))))) ≤
        (k / 160) * σ * (1 / Real.sqrt ((n : ℝ) * (1 - ε₁)) +
          Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
            Real.sqrt (max 1 (Real.log ((n : ℝ) * ε₂ ^ 2 / (1 - ε₁))))) := by
      nlinarith only [hck, hterm]
    calc _ ≤ (k / 160) * σ *
          (1 / Real.sqrt ((n : ℝ) * (1 - ε₁)) + 9 / Real.sqrt ((n : ℝ) * (1 - ε₁))) :=
        h1.trans (mul_le_mul_of_nonneg_left (add_le_add_right hsub _) (by positivity))
      _ = k * (σ / (16 * Real.sqrt ((n : ℝ) * (1 - ε₁)))) := by ring

/-- Lower bound on the minimax $(1 - \alpha)$-quantile error for point estimation of the Gaussian
mean (`prop:point-estimate-lb`, Appendix C.1.2). -/
theorem prop_point_estimate_lb {n : ℕ} (hn : 1 ≤ n) {σ ε₁ ε₂ α : ℝ} (hσ : 0 < σ)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1 - 2 / (n : ℝ))
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 4) :
    ENNReal.ofReal ((1 / 160 : ℝ) * σ *
      (1 / Real.sqrt (n * (1 - ε₁)) +
        Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
          Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁)))))) ≤
      minimaxEstQuantile n α σ ε₁ ε₂ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h16 : ∀ (a : ℝ) (M₁ M₂ : Measure RStar), 0 < a →
      M₁ ∈ realisableModel (normalDist (-a) σ) ε₁ ε₂ →
      M₂ ∈ realisableModel (normalDist a σ) ε₁ ε₂ →
      klDiv M₁ M₂ ≤ ENNReal.ofReal (1 / (128 * (n : ℝ))) →
      ENNReal.ofReal a ≤ minimaxEstQuantile n α σ ε₁ ε₂ := fun a M₁ M₂ ha hM₁ hM₂ hkl ↦ by
    have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
    have : IsProbabilityMeasure M₂ := realisableModel.isProbabilityMeasure hM₂
    refine le_minimaxEstQuantile_of_two_hypotheses ha hα0 hM₁ hM₂ (δ := 1 / 16) (by linarith)
      fun B hB ↦ (abs_measureReal_pi_sub_le_of_klDiv_left n (by positivity) hkl hB).trans_eq ?_
    have heq : (n : ℝ) * (1 / (128 * (n : ℝ))) / 2 = (1 / 16 : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']; norm_num
    rw [heq, Real.sqrt_sq (by norm_num)]
  refine known_eps_combine_bounds hn hσ hε₂ h12 one_pos (by norm_num) ?_ fun hreg ↦ ?_
  · obtain ⟨ha, M₁, hM₁, M₂, hM₂, hkl⟩ := mcar_known_pair_kl_le_128 hn hσ hε₁ hε₂ h12
    simpa only [one_mul] using h16 _ M₁ M₂ ha hM₁ hM₂ hkl
  · obtain ⟨ha', M₁, hM₁, M₂, hM₂, hkl⟩ := mnar_known_n_kl_le_128 hn hσ hε₁ hε₂ hreg h12
    simpa only [one_mul] using h16 _ M₁ M₂ ha' hM₁ hM₂ hkl

/-- Direct randomized confidence-interval minimax length lower bound for known contamination
fractions $(\epsilon_1, \epsilon_2)$ and any scale set `S` containing `σ` (covering both
`S = {σ}` and `S = Set.Ioi 0`). -/
theorem known_eps_ci_lb_rand {n : ℕ} (hn : 1 ≤ n) {σ ε₁ ε₂ α : ℝ} {S : Set ℝ}
    (hσ : 0 < σ) (hσS : σ ∈ S)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1 - 2 / (n : ℝ))
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 4) :
    ENNReal.ofReal ((1 / 80 : ℝ) * σ *
      (1 / Real.sqrt (n * (1 - ε₁)) +
        Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
          Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁)))))) ≤
      minimaxLengthGaussianRand n α (ciClassGaussianRand n α S {(ε₁, ε₂)}) σ ε₁ ε₂ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h16 : ∀ (a : ℝ) (M₁ M₂ : Measure RStar), 0 < a →
      M₁ ∈ realisableModel (normalDist (-a) σ) ε₁ ε₂ →
      M₂ ∈ realisableModel (normalDist a σ) ε₁ ε₂ →
      klDiv M₁ M₂ ≤ ENNReal.ofReal (1 / (128 * (n : ℝ))) →
      ENNReal.ofReal (2 * a) ≤
        minimaxLengthGaussianRand n α (ciClassGaussianRand n α S {(ε₁, ε₂)}) σ ε₁ ε₂ :=
    fun a M₁ M₂ ha hM₁ hM₂ hkl ↦ by
      have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
      have : IsProbabilityMeasure M₂ := realisableModel.isProbabilityMeasure hM₂
      refine le_minimaxLengthGaussianRand_of_two_hypotheses (mul_pos zero_lt_two ha) hα0
        (by rw [sub_neg_eq_add, ← two_mul]; exact le_abs_self _) hσS hσS
        (Set.mem_singleton _) (Set.mem_singleton _) hM₁ hM₂ (δ := 1 / 16) (by linarith)
        fun B hB ↦ (abs_measureReal_pi_sub_le_of_klDiv_left n (by positivity) hkl hB).trans_eq ?_
      have heq : (n : ℝ) * (1 / (128 * (n : ℝ))) / 2 = (1 / 16 : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']; norm_num
      rw [heq, Real.sqrt_sq (by norm_num)]
  refine known_eps_combine_bounds hn hσ hε₂ h12 zero_lt_two (by norm_num) ?_ fun hreg ↦ ?_
  · obtain ⟨ha, M₁, hM₁, M₂, hM₂, hkl⟩ := mcar_known_pair_kl_le_128 hn hσ hε₁ hε₂ h12
    exact h16 _ M₁ M₂ ha hM₁ hM₂ hkl
  · obtain ⟨ha', M₁, hM₁, M₂, hM₂, hkl⟩ := mnar_known_n_kl_le_128 hn hσ hε₁ hε₂ hreg h12
    exact h16 _ M₁ M₂ ha' hM₁ hM₂ hkl

/-- Deterministic confidence-interval minimax length lower bound for known contamination fractions
$(\epsilon_1, \epsilon_2)$ and any scale set `S` containing `σ` (covering both `S = {σ}` and
`S = Set.Ioi 0`). -/
theorem known_eps_ci_lb {n : ℕ} (hn : 1 ≤ n) {σ ε₁ ε₂ α : ℝ} {S : Set ℝ}
    (hσ : 0 < σ) (hσS : σ ∈ S)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1 - 2 / (n : ℝ))
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 4) :
    ENNReal.ofReal ((1 / 80 : ℝ) * σ *
      (1 / Real.sqrt (n * (1 - ε₁)) +
        Real.log ((1 - ε₁) / (1 - ε₁ - ε₂)) /
          Real.sqrt (max 1 (Real.log (n * ε₂ ^ 2 / (1 - ε₁)))))) ≤
      minimaxLengthGaussian n α (ciClassGaussian n α S {(ε₁, ε₂)}) σ ε₁ ε₂ :=
  (known_eps_ci_lb_rand hn hσ hσS hε₁ hε₂ h12 hα0 hα1).trans
    (minimaxLengthGaussianRand_le σ ε₁ ε₂)

end KnownParametersLowerBounds

/-! ### Known $\sigma$, Unknown $(\epsilon_1, \epsilon_2)$ Lower Bound (Appendix C.3.2) -/

section UnknownEpsLowerBounds

private lemma case1_unit_tv_le {b c_min r₀ τ : ℝ} (hb_pos : 0 < b) (hc_pos : 0 < c_min)
    (hc_le1 : c_min ≤ 1) (hr₀_pos : 0 < r₀) (hτ_eq : τ = r₀ / 2 + Real.log (1 / b) / r₀)
    (hτr_nn : 0 ≤ τ - r₀) :
    let f₂_0 : ℝ → ℝ := fun y ↦ b * gaussianPDFReal 0 1 (y - r₀)
    let f₁_0 : ℝ → ℝ := fun y ↦
      max (c_min * gaussianPDFReal 0 1 y) (min (f₂_0 y) (gaussianPDFReal 0 1 y))
    (∫ y, f₁_0 y ≤ 1) ∧
      (∫ y, max (f₁_0 y - f₂_0 y) 0 ≤ c_min) ∧
      (∫ y, max (f₂_0 y - f₁_0 y) 0 ≤ b * ((1 / 2 : ℝ) * Real.exp (-(τ - r₀) ^ 2 / 2))) := by
  intro f₂_0 f₁_0
  have hf₂_int : Integrable f₂_0 :=
    ((integrable_gaussianPDFReal 0 1).comp_sub_right r₀).const_mul b
  have hf₁_int : Integrable f₁_0 :=
    ((integrable_gaussianPDFReal 0 1).const_mul c_min).sup
      (hf₂_int.inf (integrable_gaussianPDFReal 0 1))
  have hf₁_le_φ : ∀ y, f₁_0 y ≤ gaussianPDFReal 0 1 y := fun y ↦
    max_le (mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 y) hc_le1) (min_le_right _ _)
  have hint_le1 : ∫ y, f₁_0 y ≤ 1 :=
    (integral_mono hf₁_int (integrable_gaussianPDFReal 0 1) hf₁_le_φ).trans_eq
      (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
  have h12_pt : ∀ y, max (f₁_0 y - f₂_0 y) 0 ≤ c_min * gaussianPDFReal 0 1 y := fun y ↦ by
    have hnn2 : 0 ≤ f₂_0 y := mul_nonneg hb_pos.le (gaussianPDFReal_nonneg 0 1 (y - r₀))
    have hnn1 : 0 ≤ c_min * gaussianPDFReal 0 1 y :=
      mul_nonneg hc_pos.le (gaussianPDFReal_nonneg 0 1 y)
    refine max_le ?_ hnn1
    dsimp [f₁_0]
    exact sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_right hnn2)
      ((min_le_left _ _).trans (le_add_of_nonneg_left hnn1)))
  have hint_12 : ∫ y, max (f₁_0 y - f₂_0 y) 0 ≤ c_min := by
    refine (integral_mono ((hf₁_int.sub hf₂_int).sup (integrable_zero _ _ _))
      ((integrable_gaussianPDFReal 0 1).const_mul c_min) h12_pt).trans_eq ?_
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
  let g : ℝ → ℝ := (Set.Ioi τ).indicator f₂_0
  have hg_int : Integrable g := hf₂_int.integrableOn.integrable_indicator measurableSet_Ioi
  have h21_pt : ∀ y, max (f₂_0 y - f₁_0 y) 0 ≤ g y := fun y ↦ by
    dsimp only [g]
    by_cases hy : τ < y
    · rw [Set.indicator_of_mem hy]
      have hf₁_nn : 0 ≤ f₁_0 y :=
        (mul_nonneg hc_pos.le (gaussianPDFReal_nonneg 0 1 y)).trans (le_max_left _ _)
      have hf₂_nn : 0 ≤ f₂_0 y := mul_nonneg hb_pos.le (gaussianPDFReal_nonneg 0 1 (y - r₀))
      exact max_le (sub_le_self _ hf₁_nn) hf₂_nn
    · rw [Set.indicator_of_notMem hy]
      have hy_le : y ≤ τ := not_lt.mp hy
      have hf₂_le_φ : f₂_0 y ≤ gaussianPDFReal 0 1 y := by
        dsimp [f₂_0]
        rw [mul_gaussianPDFReal_sub_eq hb_pos r₀ y]
        have hexp_arg : r₀ * y - r₀ ^ 2 / 2 - Real.log (1 / b) = r₀ * (y - τ) := by
          rw [hτ_eq]; field_simp [hr₀_pos.ne']; ring
        have hexp_le1 : Real.exp (r₀ * y - r₀ ^ 2 / 2 - Real.log (1 / b)) ≤ 1 := by
          rw [hexp_arg, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos hr₀_pos.le (sub_nonpos.mpr hy_le)
        exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 y) hexp_le1
      have hf₂_le_f₁ : f₂_0 y ≤ f₁_0 y :=
        (le_min le_rfl hf₂_le_φ).trans (le_max_right _ _)
      exact max_le (sub_nonpos.mpr hf₂_le_f₁) le_rfl
  have hg_shift : g = fun y ↦
      (fun z ↦ (Set.Ioi (τ - r₀)).indicator (fun w ↦ b * gaussianPDFReal 0 1 w) z) (y - r₀) := by
    ext y
    by_cases hy : τ < y
    · simp [g, f₂_0, hy, sub_lt_sub_right hy r₀]
    · have hy' : ¬ (τ - r₀ < y - r₀) := fun h ↦ hy (by linarith)
      simp [g, hy, hy']
  have hint_g : ∫ y, g y = b * gaussianQ (τ - r₀) := by
    rw [hg_shift, integral_sub_right_eq_self
      (fun z ↦ (Set.Ioi (τ - r₀)).indicator (fun w ↦ b * gaussianPDFReal 0 1 w) z) r₀,
      integral_indicator measurableSet_Ioi, integral_const_mul,
      TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero (τ - r₀)]
    simp [gaussianQ_eq_cdf_neg]
  have hint_21 : ∫ y, max (f₂_0 y - f₁_0 y) 0 ≤ b * ((1 / 2 : ℝ) * Real.exp (-(τ - r₀) ^ 2 / 2)) :=
    (integral_mono ((hf₂_int.sub hf₁_int).sup (integrable_zero _ _ _)) hg_int h21_pt).trans
      (hint_g.le.trans (mul_le_mul_of_nonneg_left (gaussianQ_le_half_exp hτr_nn) hb_pos.le))
  exact ⟨hint_le1, hint_12, hint_21⟩

private lemma unknown_eps_case1_lb {n : ℕ} (hn_gt : 100 < n) {σ ε₁ ε₂ α : ℝ} (hσ : 0 < σ)
    (hε : (ε₁, ε₂) ∈ epsPrimeSet n) (h12_ge : 1 / 2 ≤ ε₁ + ε₂)
    (hα0 : 0 < α) (hα1 : α < 1 / 9) :
    ENNReal.ofReal
      (σ * (Real.log (1 / (1 - ε₁ - ε₂)) / (2 * Real.sqrt (Real.log (n : ℝ))))) ≤
      minimaxLengthGaussianRand n α (ciClassGaussianRand n α {σ} (epsPrimeSet n)) σ ε₁ ε₂ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn100 : (100 : ℝ) < n := by exact_mod_cast hn_gt
  have hε_iff := hε; rw [mem_epsPrimeSet_iff] at hε_iff
  rcases hε_iff with ⟨hε₁, hε₂, h12_le⟩
  let b := 1 - ε₁ - ε₂
  let c_min := 1 / (2 * (n : ℝ))
  have hc_min_pos : 0 < c_min := by dsimp [c_min]; positivity
  have hc_min_le_b : c_min ≤ b := by dsimp [b, c_min]; linarith
  have hb_pos : 0 < b := hc_min_pos.trans_le hc_min_le_b
  have hb_lt1 : b < 1 := by dsimp [b]; linarith
  have hc_min_le1 : c_min ≤ 1 := hc_min_le_b.trans hb_lt1.le
  have hε0_mem : (0, 1 - c_min) ∈ epsPrimeSet n := by
    rw [mem_epsPrimeSet_iff]
    exact ⟨le_rfl, sub_nonneg.mpr hc_min_le1, by dsimp [c_min]; linarith⟩
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4)).trans (by linarith))
  have hlogn_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlogn_gt1
  let s := Real.sqrt (Real.log (n : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hlogn_pos
  have hs_sq : s ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlogn_pos.le
  have hlogb_pos : 0 < Real.log (1 / b) := Real.log_pos ((one_lt_div hb_pos).mpr hb_lt1)
  have hlogb_le : Real.log (1 / b) ≤ 2 * s ^ 2 := by
    have h1 : 1 / b ≤ 2 * (n : ℝ) := by
      have := one_div_le_one_div_of_le hc_min_pos hc_min_le_b
      dsimp [c_min] at this; rwa [one_div_one_div] at this
    have hinv_le : 1 / b ≤ (n : ℝ) ^ 2 := h1.trans (by nlinarith)
    rw [hs_sq]
    exact (Real.log_le_log (one_div_pos.mpr hb_pos) hinv_le).trans_eq
      (by rw [Real.log_pow, Nat.cast_ofNat])
  let r₀ := Real.log (1 / b) / (2 * s)
  have hr₀_pos : 0 < r₀ := div_pos hlogb_pos (mul_pos zero_lt_two hs_pos)
  have hr₀_le_s : r₀ ≤ s := by
    dsimp [r₀]; rw [div_le_iff₀ (mul_pos zero_lt_two hs_pos)]; nlinarith only [hlogb_le]
  let τ := r₀ / 2 + Real.log (1 / b) / r₀
  have hτ_sub : τ - r₀ = 2 * s - r₀ / 2 := by
    dsimp [τ, r₀]; field_simp [hlogb_pos.ne', hs_pos.ne']; ring
  have hτr_nn : 0 ≤ τ - r₀ := by rw [hτ_sub]; linarith only [hr₀_le_s, hs_pos]
  obtain ⟨hint_le1, hint_12, hint_21_raw⟩ :=
    case1_unit_tv_le hb_pos hc_min_pos hc_min_le1 hr₀_pos rfl hτr_nn
  have htail_le_cmin : b * ((1 / 2 : ℝ) * Real.exp (-(τ - r₀) ^ 2 / 2)) ≤ c_min := by
    have hb_exp : b = Real.exp (-Real.log (1 / b)) := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hb_pos]
    have hlogb_eq : Real.log (1 / b) = 2 * r₀ * s := by dsimp [r₀]; field_simp [hs_pos.ne']
    have hexp_lb : 2 * Real.log (n : ℝ) ≤ (τ - r₀) ^ 2 / 2 + Real.log (1 / b) := by
      rw [hτ_sub, hlogb_eq, ← hs_sq]; nlinarith only [hr₀_pos, hs_pos]
    have hexp_ub : Real.exp (-((τ - r₀) ^ 2 / 2 + Real.log (1 / b))) ≤ ((n : ℝ) ^ 2)⁻¹ := by
      have harg : -((τ - r₀) ^ 2 / 2 + Real.log (1 / b)) ≤ Real.log (((n : ℝ) ^ 2)⁻¹) := by
        rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat]; linarith only [hexp_lb]
      exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (inv_pos.mpr (sq_pos_of_pos hn_pos)))
    calc b * ((1 / 2 : ℝ) * Real.exp (-(τ - r₀) ^ 2 / 2))
        = (1 / 2 : ℝ) * (Real.exp (-Real.log (1 / b)) * Real.exp (-(τ - r₀) ^ 2 / 2)) := by
          nth_rw 1 [hb_exp]; ring
      _ = (1 / 2 : ℝ) * Real.exp (-((τ - r₀) ^ 2 / 2 + Real.log (1 / b))) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp_ub (by norm_num)
      _ = 1 / (2 * (n : ℝ) ^ 2) := by ring
      _ ≤ c_min := by
          dsimp [c_min]
          exact one_div_le_one_div_of_le (mul_pos zero_lt_two hn_pos) (by nlinarith only [hn100])
  have hint_21 : ∫ y, max (b * gaussianPDFReal 0 1 (y - r₀) -
      max (c_min * gaussianPDFReal 0 1 y)
        (min (b * gaussianPDFReal 0 1 (y - r₀)) (gaussianPDFReal 0 1 y))) 0 ≤ c_min :=
    hint_21_raw.trans htail_le_cmin
  let f₂_0 : ℝ → ℝ := fun y ↦ b * gaussianPDFReal 0 1 (y - r₀)
  let f₁_0 : ℝ → ℝ := fun y ↦
    max (c_min * gaussianPDFReal 0 1 y) (min (f₂_0 y) (gaussianPDFReal 0 1 y))
  have hf₂_0_int : Integrable f₂_0 :=
    ((integrable_gaussianPDFReal 0 1).comp_sub_right r₀).const_mul b
  have hf₁_0_int : Integrable f₁_0 :=
    ((integrable_gaussianPDFReal 0 1).const_mul c_min).sup
      (hf₂_0_int.inf (integrable_gaussianPDFReal 0 1))
  let r := σ * r₀
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  let f₁ : ℝ → ℝ := fun x ↦ f₁_0 ((x - 0) / σ) / σ
  let f₂ : ℝ → ℝ := fun x ↦ b * gaussianPDFReal r v x
  have hf₂_eq_scale : f₂ = fun x ↦ f₂_0 ((x - 0) / σ) / σ := by
    ext x; change b * gaussianPDFReal r ⟨σ ^ 2, sq_nonneg σ⟩ x = f₂_0 ((x - 0) / σ) / σ
    rw [gaussianPDFReal_scale_eq r hσ x]; dsimp [f₂_0, r]
    rw [show (x - σ * r₀) / σ = (x - 0) / σ - r₀ by field_simp [hσ.ne']; ring]; ring
  have hf₁_int : Integrable f₁ := integrable_scale_shift hf₁_0_int 0 hσ
  have hf₂_int : Integrable f₂ := (integrable_gaussianPDFReal r v).const_mul b
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦
    div_nonneg ((mul_nonneg hc_min_pos.le (gaussianPDFReal_nonneg 0 1 _)).trans (le_max_left _ _))
      hσ.le
  have hf₂_nn : ∀ x, 0 ≤ f₂ x := fun x ↦ mul_nonneg hb_pos.le (gaussianPDFReal_nonneg r v x)
  have hf₁_bounds : ∀ x, (1 - 0 - (1 - c_min)) * gaussianPDFReal 0 v x ≤ f₁ x ∧
      f₁ x ≤ (1 - 0) * gaussianPDFReal 0 v x := fun x ↦ by
    have hscale := gaussianPDFReal_scale_eq 0 hσ x
    change (1 - 0 - (1 - c_min)) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x ≤ f₁ x ∧
      f₁ x ≤ (1 - 0) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x
    rw [hscale]; dsimp [f₁, f₁_0]
    have hnn : 0 ≤ gaussianPDFReal 0 1 ((x - 0) / σ) := gaussianPDFReal_nonneg 0 1 _
    constructor
    · simp only [sub_zero, sub_sub_cancel, ← mul_div_assoc] at hnn ⊢
      exact div_le_div_of_nonneg_right (le_max_left _ _) hσ.le
    · simp only [sub_zero, one_mul] at hnn ⊢
      exact div_le_div_of_nonneg_right
        (max_le (mul_le_of_le_one_left hnn hc_min_le1) (min_le_right _ _)) hσ.le
  let c₁ := 1 - ∫ x, f₁ x
  let c₂ := ε₁ + ε₂
  have hc₁_nn : 0 ≤ c₁ := by
    have heq : ∫ x, f₁ x = ∫ y, f₁_0 y := integral_scale_shift f₁_0 0 hσ
    dsimp [c₁]; rw [heq]; linarith only [hint_le1]
  have hc₂_nn : 0 ≤ c₂ := add_nonneg hε₁ hε₂
  have htot₁ : (∫ x, f₁ x) + c₁ = 1 := by dsimp [c₁]; ring
  have htot₂ : (∫ x, f₂ x) + c₂ = 1 := by
    dsimp [f₂, c₂, b]; rw [integral_const_mul, integral_gaussianPDFReal_eq_one r hv, mul_one]; ring
  let M₁ := measureOfDensity volume f₁ c₁
  let M₂ := measureOfDensity volume f₂ c₂
  have hM₁ : M₁ ∈ realisableModel (normalDist 0 σ) 0 (1 - c_min) :=
    mem_realisableModel_normalDist_of_density hσ hf₁_int hf₁_nn hc₁_nn htot₁
      le_rfl (sub_nonneg.mpr hc_min_le1) (by linarith only [hc_min_pos]) hf₁_bounds
  have hM₂ : M₂ ∈ realisableModel (normalDist r σ) ε₁ ε₂ :=
    mem_realisableModel_normalDist_of_density hσ hf₂_int hf₂_nn hc₂_nn htot₂ hε₁ hε₂
      (by linarith only [hb_pos]) fun x ↦
      ⟨le_rfl, mul_le_mul_of_nonneg_right (by dsimp [b]; linarith only [hε₂])
        (gaussianPDFReal_nonneg r v x)⟩
  have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
  have : IsProbabilityMeasure M₂ := realisableModel.isProbabilityMeasure hM₂
  have hev : ∀ B : Set RStar, MeasurableSet B → M₁.real B - M₂.real B ≤ c_min := fun B hB ↦ by
    refine (measureReal_measureOfDensity_sub_le hf₁_int hf₂_int hf₁_nn hf₂_nn hc₁_nn hc₂_nn
      htot₁ htot₂ hB).trans ?_
    have hsc12 : (fun x ↦ max (f₁ x - f₂ x) 0) =
        fun x ↦ (fun y ↦ max (f₁_0 y - f₂_0 y) 0) ((x - 0) / σ) / σ := by
      ext x; rw [hf₂_eq_scale]; dsimp [f₁]; rw [← sub_div, div_eq_mul_inv, div_eq_mul_inv]
      exact ((max_mul_of_nonneg _ 0 (inv_nonneg.mpr hσ.le)).trans (by rw [zero_mul])).symm
    have hsc21 : (fun x ↦ max (f₂ x - f₁ x) 0) =
        fun x ↦ (fun y ↦ max (f₂_0 y - f₁_0 y) 0) ((x - 0) / σ) / σ := by
      ext x; rw [hf₂_eq_scale]; dsimp [f₁]; rw [← sub_div, div_eq_mul_inv, div_eq_mul_inv]
      exact ((max_mul_of_nonneg _ 0 (inv_nonneg.mpr hσ.le)).trans (by rw [zero_mul])).symm
    rw [hsc12, hsc21, integral_scale_shift (fun y ↦ max (f₁_0 y - f₂_0 y) 0) 0 hσ,
      integral_scale_shift (fun y ↦ max (f₂_0 y - f₁_0 y) 0) 0 hσ]
    exact max_le hint_12 hint_21
  refine le_minimaxLengthGaussianRand_of_two_hypotheses (n := n) (mul_pos hσ hr₀_pos) hα0
    (by rw [sub_zero]; exact le_abs_self r) (Set.mem_singleton σ) (Set.mem_singleton σ)
    hε0_mem hε hM₁ hM₂ (δ := 1 / 2) (by linarith only [hα1]) fun S hS ↦ ?_
  refine (abs_measureReal_pi_sub_le_of_event_bound n hc_min_pos.le hev hS).trans_eq ?_
  dsimp [c_min]; field_simp [hn_pos.ne']

/-- Randomized confidence-interval minimax length lower bound for known scale `σ` and unknown
contamination fractions `(ε₁, ε₂) ∈ epsPrimeSet n` (`prop:unknown-eps-q-lb`, Appendix C.3.2). -/
theorem prop_unknown_eps_q_lb_rand {n : ℕ} (hn : 1 ≤ n) {σ ε₁ ε₂ α : ℝ} (hσ : 0 < σ)
    (hε : (ε₁, ε₂) ∈ epsPrimeSet n) (hα0 : 0 < α) (hα1 : α < 1 / 9) :
    ENNReal.ofReal ((1 / 500 : ℝ) * σ *
      (1 / Real.sqrt n +
        Real.log (1 / (1 - ε₁ - ε₂)) /
          Real.sqrt (max 1 (Real.log ((n : ℝ) * (ε₁ + ε₂) ^ 2))))) ≤
      minimaxLengthGaussianRand n α (ciClassGaussianRand n α {σ} (epsPrimeSet n)) σ ε₁ ε₂ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hε_iff := hε; rw [mem_epsPrimeSet_iff] at hε_iff
  rcases hε_iff with ⟨hε₁, hε₂, h12_le⟩
  let b := 1 - ε₁ - ε₂
  let εp := ε₁ + ε₂
  have hc_min_pos : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hb_ge : 1 / (2 * (n : ℝ)) ≤ b := by dsimp [b]; linarith
  have hb_pos : 0 < b := hc_min_pos.trans_le hb_ge
  have hb_le1 : b ≤ 1 := by dsimp [b]; linarith
  have hmcar := mcar_ci_lb_of_lt_one hn hσ (Set.mem_singleton σ) hε hε₁ hε₂ (by linarith) hα0
    (hα1.le.trans (by norm_num))
  have hlogb_nn : 0 ≤ Real.log (1 / b) := Real.log_nonneg ((one_le_div hb_pos).mpr hb_le1)
  let D := Real.sqrt (max 1 (Real.log ((n : ℝ) * εp ^ 2)))
  have hD_ge1 : 1 ≤ D := Real.one_le_sqrt.mpr (le_max_left _ _)
  have hterm2_le_log : Real.log (1 / b) / D ≤ Real.log (1 / b) := div_le_self hlogb_nn hD_ge1
  have hsq100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  by_cases hn100 : n ≤ 100
  · have hsq_le10 : Real.sqrt (n : ℝ) ≤ 10 :=
      (Real.sqrt_le_sqrt (by exact_mod_cast hn100)).trans_eq hsq100
    have h1_le : 1 ≤ 10 * (1 / Real.sqrt (n : ℝ)) := by
      have := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) hsq_le10; linarith
    have h1b_le200 : 1 / b ≤ 200 := by
      have h1 : 1 / b ≤ 2 * (n : ℝ) := by
        have := one_div_le_one_div_of_le hc_min_pos hb_ge; rwa [one_div_one_div] at this
      have hn_le : (n : ℝ) ≤ 100 := by exact_mod_cast hn100
      linarith
    have hlogb_le6 : Real.log (1 / b) ≤ 6 := by
      have hpow : (200 : ℝ) < Real.exp 6 := by
        have h6 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (5 / 2 : ℝ) < Real.exp 1)
          (by norm_num) (by simp : 6 ≠ 0)
        rw [← Real.exp_nat_mul] at h6; norm_num at h6
        linarith [show (200 : ℝ) < (5 / 2 : ℝ) ^ 6 by norm_num]
      rw [← Real.log_exp 6]
      exact Real.log_le_log (one_div_pos.mpr hb_pos) (h1b_le200.trans hpow.le)
    refine (ENNReal.ofReal_le_ofReal ?_).trans hmcar
    have hsum : 1 / Real.sqrt (n : ℝ) + Real.log (1 / b) / D ≤ 61 * (1 / Real.sqrt (n : ℝ)) := by
      linarith [hterm2_le_log, hlogb_le6, h1_le]
    calc (1 / 500 : ℝ) * σ * (1 / Real.sqrt (n : ℝ) + Real.log (1 / b) / D)
        ≤ (1 / 500 : ℝ) * σ * (61 * (1 / Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ σ / (8 * Real.sqrt (n : ℝ)) := by
          have : 0 ≤ σ / Real.sqrt (n : ℝ) := by positivity
          ring_nf at this ⊢; linarith
  · push Not at hn100
    have hn_gt_real : (100 : ℝ) < n := by exact_mod_cast hn100
    by_cases hsub : εp ≤ 2 / Real.sqrt (n : ℝ)
    · have hsq_gt10 : 10 < Real.sqrt (n : ℝ) :=
        hsq100.symm.trans_lt (Real.sqrt_lt_sqrt (by norm_num) hn_gt_real)
      have hεp_lt : εp < 1 / 2 := by
        have := div_lt_div_of_pos_left two_pos (by norm_num : (0 : ℝ) < 10) hsq_gt10; linarith
      have hb_gt_half : 1 / 2 < b := by dsimp [b, εp] at hεp_lt ⊢; linarith
      have hlog_le : Real.log (1 / b) ≤ 4 * (1 / Real.sqrt (n : ℝ)) := by
        calc Real.log (1 / b) ≤ 1 / b - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hb_pos)
          _ = εp / b := by rw [div_sub_one hb_pos.ne']; dsimp [b, εp]; ring
          _ ≤ εp / (1 / 2) :=
              div_le_div_of_nonneg_left (add_nonneg hε₁ hε₂) (by norm_num) hb_gt_half.le
          _ ≤ 2 * (2 / Real.sqrt (n : ℝ)) := by linarith
          _ = 4 * (1 / Real.sqrt (n : ℝ)) := by ring
      refine (ENNReal.ofReal_le_ofReal ?_).trans hmcar
      have hsum : 1 / Real.sqrt (n : ℝ) + Real.log (1 / b) / D ≤ 5 * (1 / Real.sqrt (n : ℝ)) := by
        linarith [hterm2_le_log, hlog_le]
      calc (1 / 500 : ℝ) * σ * (1 / Real.sqrt (n : ℝ) + Real.log (1 / b) / D)
          ≤ (1 / 500 : ℝ) * σ * (5 * (1 / Real.sqrt (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ σ / (8 * Real.sqrt (n : ℝ)) := by
            have : 0 ≤ σ / Real.sqrt (n : ℝ) := by positivity
            ring_nf at this ⊢; linarith
    · push Not at hsub
      by_cases hhalf : εp < 1 / 2
      · have hcase2 := unknown_eps_case2_lb hn100 hσ hε hsub hhalf hα0 hα1
        have hX_gt4 : 4 < (n : ℝ) * εp ^ 2 := by
          have hsq := pow_lt_pow_left₀ hsub (by positivity) two_ne_zero
          rw [div_pow, Real.sq_sqrt hn_pos.le] at hsq
          have hmul := mul_lt_mul_of_pos_left hsq hn_pos
          have hl : (n : ℝ) * (2 ^ 2 / (n : ℝ)) = 4 := by field_simp [hn_pos.ne']; ring
          linarith
        have hD_eq : D = Real.sqrt (Real.log ((n : ℝ) * εp ^ 2)) := by
          dsimp [D]; congr 1
          have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
          exact max_eq_right ((Real.log_exp 1).symm.trans_le
            (Real.log_le_log (Real.exp_pos 1) (he.le.trans hX_gt4.le)))
        let A₁ := σ / (8 * Real.sqrt (n : ℝ))
        let A₂ := σ * (Real.log (1 / b) / (4 * Real.sqrt (Real.log ((n : ℝ) * εp ^ 2))))
        have hA₁_nn : 0 ≤ A₁ := by dsimp [A₁]; positivity
        have hA₂_nn : 0 ≤ A₂ :=
          mul_nonneg hσ.le (div_nonneg hlogb_nn (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
        have hcomb : (1 / 500 : ℝ) * σ * (1 / Real.sqrt (n : ℝ) + Real.log (1 / b) / D) ≤
            (8 / 500 : ℝ) * A₁ + (4 / 500 : ℝ) * A₂ := by
          rw [hD_eq]; dsimp [A₁, A₂]; ring_nf; exact le_rfl
        rcases le_total A₁ A₂ with hle | hle
        · exact (ENNReal.ofReal_le_ofReal (hcomb.trans
            (by linarith only [hle, hA₁_nn, hA₂_nn]))).trans hcase2
        · exact (ENNReal.ofReal_le_ofReal (hcomb.trans
            (by linarith only [hle, hA₁_nn, hA₂_nn]))).trans hmcar
      · push Not at hhalf
        have hcase1 := unknown_eps_case1_lb hn100 hσ hε hhalf hα0 hα1
        have hsq_logn_le : Real.sqrt (Real.log (n : ℝ)) ≤ 2 * D := by
          have hn_le_sq : (n : ℝ) ≤ ((n : ℝ) * εp ^ 2) ^ 2 := by
            have hn4 : (n : ℝ) / 4 ≤ (n : ℝ) * εp ^ 2 := by
              have := mul_le_mul_of_nonneg_left (by nlinarith only [hhalf] : (1 / 4 : ℝ) ≤ εp ^ 2)
                hn_pos.le; linarith
            nlinarith only [hn_gt_real, pow_le_pow_left₀ (by positivity) hn4 2]
          have hlog_le : Real.log (n : ℝ) ≤ 4 * max 1 (Real.log ((n : ℝ) * εp ^ 2)) := by
            have h1 := (Real.log_le_log hn_pos hn_le_sq).trans_eq
              (by rw [Real.log_pow, Nat.cast_ofNat])
            have h2 := le_max_right (1 : ℝ) (Real.log ((n : ℝ) * εp ^ 2))
            have h3 : 1 ≤ max (1 : ℝ) (Real.log ((n : ℝ) * εp ^ 2)) := le_max_left _ _
            linarith
          have hsq4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
          calc Real.sqrt (Real.log (n : ℝ))
              ≤ Real.sqrt (4 * max 1 (Real.log ((n : ℝ) * εp ^ 2))) := Real.sqrt_le_sqrt hlog_le
            _ = 2 * D := by rw [Real.sqrt_mul (by norm_num), hsq4]
        have hcase1' : ENNReal.ofReal (σ * (Real.log (1 / b) / (4 * D))) ≤
            minimaxLengthGaussianRand n α
              (ciClassGaussianRand n α {σ} (epsPrimeSet n)) σ ε₁ ε₂ := by
          refine (ENNReal.ofReal_le_ofReal ?_).trans hcase1
          refine mul_le_mul_of_nonneg_left ?_ hσ.le
          have hlogn_pos : 0 < Real.sqrt (Real.log (n : ℝ)) :=
            Real.sqrt_pos.mpr (Real.log_pos (by linarith only [hn_gt_real]))
          refine div_le_div_of_nonneg_left hlogb_nn (mul_pos zero_lt_two hlogn_pos) ?_
          linarith only [hsq_logn_le]
        let A₁ := σ / (8 * Real.sqrt (n : ℝ))
        let A₂ := σ * (Real.log (1 / b) / (4 * D))
        have hA₁_nn : 0 ≤ A₁ := by dsimp [A₁]; positivity
        have hA₂_nn : 0 ≤ A₂ :=
          mul_nonneg hσ.le (div_nonneg hlogb_nn (mul_nonneg (by norm_num) (by linarith [hD_ge1])))
        have hcomb : (1 / 500 : ℝ) * σ * (1 / Real.sqrt (n : ℝ) + Real.log (1 / b) / D) ≤
            (8 / 500 : ℝ) * A₁ + (4 / 500 : ℝ) * A₂ := by dsimp [A₁, A₂]; ring_nf; exact le_rfl
        rcases le_total A₁ A₂ with hle | hle
        · exact (ENNReal.ofReal_le_ofReal (hcomb.trans
            (by linarith only [hle, hA₁_nn, hA₂_nn]))).trans hcase1'
        · exact (ENNReal.ofReal_le_ofReal (hcomb.trans
            (by linarith only [hle, hA₁_nn, hA₂_nn]))).trans hmcar

/-- Deterministic confidence-interval minimax length lower bound for known scale `σ` and unknown
contamination fractions `(ε₁, ε₂) ∈ epsPrimeSet n` (`prop:unknown-eps-q-lb`, Appendix C.3.2). -/
theorem prop_unknown_eps_q_lb {n : ℕ} (hn : 1 ≤ n) {σ ε₁ ε₂ α : ℝ} (hσ : 0 < σ)
    (hε : (ε₁, ε₂) ∈ epsPrimeSet n) (hα0 : 0 < α) (hα1 : α < 1 / 9) :
    ENNReal.ofReal ((1 / 500 : ℝ) * σ *
      (1 / Real.sqrt n +
        Real.log (1 / (1 - ε₁ - ε₂)) /
          Real.sqrt (max 1 (Real.log ((n : ℝ) * (ε₁ + ε₂) ^ 2))))) ≤
      minimaxLengthGaussian n α (ciClassGaussian n α {σ} (epsPrimeSet n)) σ ε₁ ε₂ :=
  (prop_unknown_eps_q_lb_rand hn hσ hε hα0 hα1).trans (minimaxLengthGaussianRand_le σ ε₁ ε₂)

end UnknownEpsLowerBounds

/-! ### Unknown Scale and Contamination Lower Bound (Appendix C.4.2) -/

section AllUnknownLowerBounds

/-- Scale-dependent constant `cAllUnknown σ σ_max` for the unknown-scale minimax lower bound when
`0 < σ < σ_max`. -/
@[expose] def cAllUnknown (σ σ_max : ℝ) : ℝ :=
  (1 / 16 : ℝ) * Real.sqrt (min (1 / 9) ((σ_max - σ) / (2 * σ)))

lemma cAllUnknown_def (σ σ_max : ℝ) :
    cAllUnknown σ σ_max = (1 / 16 : ℝ) * Real.sqrt (min (1 / 9) ((σ_max - σ) / (2 * σ))) :=
  rfl

lemma cAllUnknown_pos {σ σ_max : ℝ} (hσ : 0 < σ) (hσ_max : σ < σ_max) :
    0 < cAllUnknown σ σ_max := by
  rw [cAllUnknown_def]
  have hdiff : 0 < (σ_max - σ) / (2 * σ) := div_pos (sub_pos.mpr hσ_max) (mul_pos zero_lt_two hσ)
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (lt_min (by norm_num) hdiff))

private lemma prop_all_unknown_lb_eps_term {n : ℕ} (hn : 1 ≤ n) {σ σ_max ε₁ ε₂ α : ℝ}
    (hσ : 0 < σ) (hσ_max : σ < σ_max) (hε : (ε₁, ε₂) ∈ epsPrimeSet n)
    (hεp_pos : 0 < ε₁ + ε₂) (hα0 : 0 < α) (hα1 : α < 1 / 9) :
    let κ := min (1 / 9 : ℝ) ((σ_max - σ) / (2 * σ))
    ENNReal.ofReal (σ * Real.sqrt κ * (ε₁ + ε₂)) ≤
      minimaxLengthGaussianRand n α
        (ciClassGaussianRand n α (Set.Ioc 0 σ_max) (epsPrimeSet n)) σ ε₁ ε₂ := by
  intro κ
  have hσ_mem : σ ∈ Set.Ioc 0 σ_max := ⟨hσ, hσ_max.le⟩
  have hε_iff := hε; rw [mem_epsPrimeSet_iff] at hε_iff
  rcases hε_iff with ⟨hε₁, hε₂, h12_le⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  let b := 1 - ε₁ - ε₂
  let εp := ε₁ + ε₂
  have hb_ge : 1 / (2 * (n : ℝ)) ≤ b := by dsimp [b]; linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_ge
  have h12_lt1 : εp < 1 := by dsimp [εp]; linarith
  have hκ_pos : 0 < κ :=
    lt_min (by norm_num) (div_pos (sub_pos.mpr hσ_max) (mul_pos zero_lt_two hσ))
  have hκ_le_9 : κ ≤ 1 / 9 := min_le_left _ _
  have hsqκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hsqκ_le_1 : Real.sqrt κ ≤ 1 := Real.sqrt_le_one.mpr (hκ_le_9.trans (by norm_num))
  have hκ_max_bound : 2 * κ * σ ≤ σ_max - σ := by
    have h' :=
      (le_div_iff₀ (mul_pos zero_lt_two hσ)).mp (min_le_right (1 / 9) ((σ_max - σ) / (2 * σ)))
    linarith only [h']
  by_cases hle2k : εp ≤ 2 * κ
  · let t := εp / 2
    have ht_pos : 0 < t := by dsimp [t]; positivity
    let σ₁ := (1 + t) * σ
    have hσ₁_gt : σ < σ₁ := by dsimp [σ₁]; nlinarith only [ht_pos, hσ]
    have hσ₁_le : σ₁ ≤ σ_max := by
      have h1 : t * σ ≤ κ * σ := mul_le_mul_of_nonneg_right (by dsimp [t]; linarith) hσ.le
      have h2 : 0 ≤ κ * σ := mul_nonneg hκ_pos.le hσ.le
      dsimp [σ₁]; linarith only [h1, h2, hκ_max_bound]
    have hσ₁b_lt : σ₁ * b < σ := by
      have hprod : (1 + εp / 2) * (1 - εp) = 1 - εp / 2 - εp ^ 2 / 2 := by ring
      have hlt1 : (1 + εp / 2) * (1 - εp) < 1 := by
        linarith only [hprod, hεp_pos, show 0 < εp ^ 2 / 2 by positivity]
      simpa [σ₁, b, t, εp, mul_assoc, mul_comm, mul_left_comm, sub_sub] using
        mul_lt_mul_of_pos_right hlt1 hσ
    have hlog_lb : t ≤ Real.log (σ / (σ₁ * b)) := by
      have hz_pos : 0 < (σ₁ * b) / σ := by positivity
      have hid : 1 - (σ₁ * b) / σ = εp / 2 + εp ^ 2 / 2 := by
        dsimp [σ₁, b, t, εp]; field_simp [hσ.ne']; ring
      have h1z_ge : t ≤ 1 - (σ₁ * b) / σ := by
        rw [hid]; have hsq := div_nonneg (sq_nonneg εp) zero_le_two; dsimp [t]; linarith only [hsq]
      have heq : σ / (σ₁ * b) = ((σ₁ * b) / σ)⁻¹ := by field_simp [hσ.ne']
      exact h1z_ge.trans (by rw [heq, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos hz_pos])
    have hr_lb : σ * Real.sqrt κ * εp ≤
        Real.sqrt (2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * b))) := by
      have h1 : σ * Real.sqrt κ * εp ≤ σ * εp :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hsqκ_le_1 hσ.le).trans_eq (mul_one σ)) hεp_pos.le
      refine h1.trans (Real.le_sqrt_of_sq_le ?_)
      have hdiff_ge : 2 * t * σ ^ 2 ≤ σ₁ ^ 2 - σ ^ 2 := by
        have : σ₁ ^ 2 - σ ^ 2 = (2 * t + t ^ 2) * σ ^ 2 := by dsimp [σ₁]; ring
        nlinarith only [this, sq_nonneg t, sq_nonneg σ]
      have hprod : (σ * εp) ^ 2 ≤ 2 * (σ₁ ^ 2 - σ ^ 2) * t := by
        have h1' : (σ * εp) ^ 2 = 4 * t ^ 2 * σ ^ 2 := by dsimp [t]; ring
        linarith only [h1', mul_le_mul_of_nonneg_right hdiff_ge ht_pos.le]
      exact hprod.trans (mul_le_mul_of_nonneg_left hlog_lb
        (mul_nonneg zero_le_two (by nlinarith only [hσ, hσ₁_gt])))
    have hr_pos : 0 < Real.sqrt (2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * b))) :=
      (mul_pos (mul_pos hσ hsqκ_pos) hεp_pos).trans_le hr_lb
    exact (ENNReal.ofReal_le_ofReal hr_lb).trans
      (all_unknown_scale_shift_lb hn hσ hσ₁_gt hσ₁_le hσ_mem hε hσ₁b_lt.le hr_pos hα0 hα1)
  · push Not at hle2k
    let σ₁ := (1 + κ) * σ
    have hσ₁_gt : σ < σ₁ := by dsimp [σ₁]; nlinarith only [hκ_pos, hσ]
    have hσ₁_le : σ₁ ≤ σ_max := by dsimp [σ₁]; nlinarith only [hκ_max_bound, hκ_pos, hσ]
    have hσ₁b_lt : σ₁ * b < σ := by
      have hprod : (1 + κ) * (1 - εp) < 1 := by nlinarith only [hle2k, hκ_pos, hεp_pos]
      simpa [σ₁, b, εp, mul_assoc, mul_comm, mul_left_comm, sub_sub] using
        mul_lt_mul_of_pos_right hprod hσ
    have hlog_lb : εp / 2 ≤ Real.log (σ / (σ₁ * b)) := by
      have hz_pos : 0 < (σ₁ * b) / σ := by positivity
      have h1z_ge : εp / 2 ≤ 1 - (σ₁ * b) / σ := by
        have hdiv : 1 - (σ₁ * b) / σ = εp - κ + κ * εp := by
          dsimp [σ₁, b, εp]; field_simp [hσ.ne']; ring
        rw [hdiv]; have hkp := mul_nonneg hκ_pos.le hεp_pos.le; linarith only [hle2k, hkp]
      have heq : σ / (σ₁ * b) = ((σ₁ * b) / σ)⁻¹ := by field_simp [hσ.ne']
      exact h1z_ge.trans (by rw [heq, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos hz_pos])
    have hr_lb : σ * Real.sqrt κ * εp ≤
        Real.sqrt (2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * b))) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hdiff_ge : 2 * κ * σ ^ 2 ≤ σ₁ ^ 2 - σ ^ 2 := by
        have : σ₁ ^ 2 - σ ^ 2 = (2 * κ + κ ^ 2) * σ ^ 2 := by dsimp [σ₁]; ring
        nlinarith only [this, sq_nonneg κ, sq_nonneg σ]
      have h1 : (σ * Real.sqrt κ * εp) ^ 2 = σ ^ 2 * κ * εp ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hκ_pos.le]
      have h3 : σ ^ 2 * κ * εp ^ 2 ≤ σ ^ 2 * κ * εp :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hεp_pos, h12_lt1])
          (mul_nonneg (sq_nonneg σ) hκ_pos.le)
      have h4 : σ ^ 2 * κ * εp = (2 * κ * σ ^ 2) * (εp / 2) := by ring
      have h5 := mul_le_mul_of_nonneg_right hdiff_ge (by positivity : 0 ≤ εp / 2)
      have h6 : (σ₁ ^ 2 - σ ^ 2) * (εp / 2) ≤ 2 * (σ₁ ^ 2 - σ ^ 2) * (εp / 2) := by
        have hpos : 0 ≤ (σ₁ ^ 2 - σ ^ 2) * (εp / 2) :=
          mul_nonneg (by nlinarith only [hσ, hσ₁_gt]) (by positivity)
        linarith only [hpos]
      have h7 : 2 * (σ₁ ^ 2 - σ ^ 2) * (εp / 2) ≤
          2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * b)) :=
        mul_le_mul_of_nonneg_left hlog_lb (mul_nonneg zero_le_two (by nlinarith only [hσ, hσ₁_gt]))
      linarith only [h1, h3, h4, h5, h6, h7]
    have hr_pos : 0 < Real.sqrt (2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * b))) :=
      (mul_pos (mul_pos hσ hsqκ_pos) hεp_pos).trans_le hr_lb
    exact (ENNReal.ofReal_le_ofReal hr_lb).trans
      (all_unknown_scale_shift_lb hn hσ hσ₁_gt hσ₁_le hσ_mem hε hσ₁b_lt.le hr_pos hα0 hα1)

/-- Randomized confidence-interval minimax length lower bound for unknown scale
`σ ∈ Set.Ioc 0 σ_max` (`0 < σ < σ_max`) and unknown contamination fractions
`(ε₁, ε₂) ∈ epsPrimeSet n` (`prop:all-unknown-lb`, Appendix C.4.2). -/
theorem prop_all_unknown_lb_rand {n : ℕ} (hn : 1 ≤ n) {σ σ_max ε₁ ε₂ α : ℝ}
    (hσ : 0 < σ) (hσ_max : σ < σ_max) (hε : (ε₁, ε₂) ∈ epsPrimeSet n)
    (hα0 : 0 < α) (hα1 : α < 1 / 9) :
    ENNReal.ofReal (cAllUnknown σ σ_max * σ *
      max (1 / Real.sqrt n + ε₁ + ε₂) (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1)) ≤
      minimaxLengthGaussianRand n α
        (ciClassGaussianRand n α (Set.Ioc 0 σ_max) (epsPrimeSet n)) σ ε₁ ε₂ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hσ_mem : σ ∈ Set.Ioc 0 σ_max := ⟨hσ, hσ_max.le⟩
  have hε_iff := hε; rw [mem_epsPrimeSet_iff] at hε_iff
  rcases hε_iff with ⟨hε₁, hε₂, h12_le⟩
  let b := 1 - ε₁ - ε₂
  let εp := ε₁ + ε₂
  have hc_min_pos : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hb_ge : 1 / (2 * (n : ℝ)) ≤ b := by dsimp [b]; linarith
  have hb_pos : 0 < b := hc_min_pos.trans_le hb_ge
  have hb_le1 : b ≤ 1 := by dsimp [b]; linarith
  have hmcar := mcar_ci_lb_of_lt_one hn hσ hσ_mem hε hε₁ hε₂ (by linarith) hα0
    (hα1.le.trans (by norm_num))
  let κ := min (1 / 9 : ℝ) ((σ_max - σ) / (2 * σ))
  have hκ_pos : 0 < κ :=
    lt_min (by norm_num) (div_pos (sub_pos.mpr hσ_max) (mul_pos zero_lt_two hσ))
  have hκ_le_9 : κ ≤ 1 / 9 := min_le_left _ _
  have hc_eq : cAllUnknown σ σ_max = (1 / 16 : ℝ) * Real.sqrt κ := rfl
  have hsqκ_le_1 : Real.sqrt κ ≤ 1 := Real.sqrt_le_one.mpr (hκ_le_9.trans (by norm_num))
  have hc_le_16 : cAllUnknown σ σ_max ≤ 1 / 16 := by rw [hc_eq]; linarith only [hsqκ_le_1]
  have hc_le_8 : cAllUnknown σ σ_max ≤ 1 / 8 := hc_le_16.trans (by norm_num)
  have hc_nn : 0 ≤ cAllUnknown σ σ_max := by rw [hc_eq]; positivity
  have hlogb_nn : 0 ≤ Real.log (1 / b) := Real.log_nonneg ((one_le_div hb_pos).mpr hb_le1)
  have hεp_nn : 0 ≤ εp := add_nonneg hε₁ hε₂
  have hmcar_scaled : ENNReal.ofReal (cAllUnknown σ σ_max * σ * (1 / Real.sqrt (n : ℝ))) ≤
      minimaxLengthGaussianRand n α (ciClassGaussianRand n α (Set.Ioc 0 σ_max) (epsPrimeSet n))
        σ ε₁ ε₂ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hmcar
    calc cAllUnknown σ σ_max * σ * (1 / Real.sqrt (n : ℝ))
        ≤ (1 / 8 : ℝ) * σ * (1 / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_8 hσ.le) (by positivity)
      _ = σ / (8 * Real.sqrt (n : ℝ)) := by ring
  by_cases hεp0 : εp = 0
  · have hlogb0 : Real.log (1 / b) = 0 := by
      have hb1 : b = 1 := by dsimp [b, εp] at hεp0 ⊢; linarith
      rw [hb1, div_one, Real.log_one]
    have hmax_eq : max (1 / Real.sqrt (n : ℝ) + ε₁ + ε₂)
        (Real.sqrt (Real.log (1 / b)) - 1) = 1 / Real.sqrt (n : ℝ) := by
      have h1 : 1 / Real.sqrt (n : ℝ) + ε₁ + ε₂ = 1 / Real.sqrt (n : ℝ) := by
        dsimp [εp] at hεp0; linarith
      rw [h1, hlogb0, Real.sqrt_zero, zero_sub]
      exact max_eq_left (by linarith only [show 0 ≤ 1 / Real.sqrt (n : ℝ) by positivity])
    simpa only [b, hmax_eq] using hmcar_scaled
  · have hεp_pos : 0 < εp := lt_of_le_of_ne hεp_nn (Ne.symm hεp0)
    have h_sqrt_κ_eps := prop_all_unknown_lb_eps_term hn hσ hσ_max hε hεp_pos hα0 hα1
    have hterm1 : ENNReal.ofReal (cAllUnknown σ σ_max * σ * (1 / Real.sqrt (n : ℝ) + ε₁ + ε₂)) ≤
        minimaxLengthGaussianRand n α (ciClassGaussianRand n α (Set.Ioc 0 σ_max) (epsPrimeSet n))
          σ ε₁ ε₂ := by
      let A₁ := σ / (8 * Real.sqrt (n : ℝ))
      let A₂ := σ * Real.sqrt κ * εp
      have hA₁_nn : 0 ≤ A₁ := by dsimp [A₁]; positivity
      have hA₂_nn : 0 ≤ A₂ := by dsimp [A₂]; positivity
      have hcomb : cAllUnknown σ σ_max * σ * (1 / Real.sqrt (n : ℝ) + ε₁ + ε₂) ≤
          (1 / 2 : ℝ) * A₁ + (1 / 16 : ℝ) * A₂ := by
        have hc1 : cAllUnknown σ σ_max * σ * (1 / Real.sqrt (n : ℝ)) ≤ (1 / 2 : ℝ) * A₁ := by
          dsimp [A₁]
          calc cAllUnknown σ σ_max * σ * (1 / Real.sqrt (n : ℝ))
              ≤ (1 / 16 : ℝ) * σ * (1 / Real.sqrt (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_16 hσ.le)
                  (by positivity)
            _ = (1 / 2 : ℝ) * (σ / (8 * Real.sqrt (n : ℝ))) := by ring
        have hc2 : cAllUnknown σ σ_max * σ * εp = (1 / 16 : ℝ) * A₂ := by
          rw [hc_eq]; dsimp [A₂]; ring
        have heq : cAllUnknown σ σ_max * σ * (1 / Real.sqrt (n : ℝ) + ε₁ + ε₂) =
            cAllUnknown σ σ_max * σ * (1 / Real.sqrt (n : ℝ)) + cAllUnknown σ σ_max * σ * εp := by
          dsimp [εp]; ring
        linarith only [heq, hc1, hc2]
      rcases le_total A₁ A₂ with hle | hle
      · exact (ENNReal.ofReal_le_ofReal (hcomb.trans
          (by linarith only [hle, hA₁_nn, hA₂_nn]))).trans h_sqrt_κ_eps
      · exact (ENNReal.ofReal_le_ofReal (hcomb.trans
          (by linarith only [hle, hA₁_nn, hA₂_nn]))).trans hmcar
    have hterm2 :
        ENNReal.ofReal (cAllUnknown σ σ_max * σ * (Real.sqrt (Real.log (1 / b)) - 1)) ≤
          minimaxLengthGaussianRand n α
            (ciClassGaussianRand n α (Set.Ioc 0 σ_max) (epsPrimeSet n)) σ ε₁ ε₂ := by
      by_cases hlog_gt4 : Real.log (1 / b) ≤ 4
      · have hsq_le2 : Real.sqrt (Real.log (1 / b)) ≤ 2 := by
          have hsq4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
          exact (Real.sqrt_le_sqrt hlog_gt4).trans_eq hsq4
        by_cases hsq_ge1 : 1 ≤ Real.sqrt (Real.log (1 / b))
        · have hb_le_exp : b ≤ Real.exp (-1) := by
            have h1 : 1 ≤ Real.log (1 / b) := by
              have hsq := pow_le_pow_left₀ zero_le_one hsq_ge1 2
              rwa [one_pow, Real.sq_sqrt hlogb_nn] at hsq
            rw [one_div, Real.log_inv] at h1
            have := Real.exp_le_exp.mpr (by linarith only [h1] : Real.log b ≤ -1)
            rwa [Real.exp_log hb_pos] at this
          have hεp_gt_half : 1 / 2 < εp := by
            have hexp : Real.exp (-1) < 1 / 2 := by
              rw [Real.exp_neg, inv_eq_one_div]
              exact div_lt_div_of_pos_left zero_lt_one (by norm_num)
                (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
            dsimp [b] at hb_le_exp; linarith only [hb_le_exp, hexp]
          refine (ENNReal.ofReal_le_ofReal ?_).trans h_sqrt_κ_eps
          calc cAllUnknown σ σ_max * σ * (Real.sqrt (Real.log (1 / b)) - 1)
              ≤ cAllUnknown σ σ_max * σ * (2 * εp) :=
                mul_le_mul_of_nonneg_left (by linarith only [hsq_le2, hεp_gt_half])
                  (mul_nonneg hc_nn hσ.le)
            _ = (1 / 8 : ℝ) * (σ * Real.sqrt κ * εp) := by rw [hc_eq]; ring
            _ ≤ σ * Real.sqrt κ * εp := by
                linarith only [show 0 ≤ σ * Real.sqrt κ * εp by positivity]
        · push Not at hsq_ge1
          have hnonpos : cAllUnknown σ σ_max * σ * (Real.sqrt (Real.log (1 / b)) - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc_nn hσ.le) (by linarith only [hsq_ge1])
          rw [ENNReal.ofReal_eq_zero.mpr hnonpos]; exact bot_le
      · push Not at hlog_gt4
        let σ₁ := (1 + κ) * σ
        have hσ₁_gt : σ < σ₁ := by dsimp [σ₁]; nlinarith only [hκ_pos, hσ]
        have hσ₁_le : σ₁ ≤ σ_max := by
          have hκ_max := (le_div_iff₀ (mul_pos zero_lt_two hσ)).mp
            (min_le_right (1 / 9) ((σ_max - σ) / (2 * σ)))
          dsimp [σ₁]; nlinarith only [hκ_max, hκ_pos, hσ]
        have hσ₁b_lt : σ₁ * b < σ := by
          have h2le : 2 < 1 / b := by
            have hlog2 : Real.log 2 < 1 := by
              rw [← Real.log_exp 1]
              exact Real.log_lt_log two_pos (by linarith [Real.exp_one_gt_d9])
            by_contra hle; push Not at hle
            linarith only [hlog2, hlog_gt4, Real.log_le_log (one_div_pos.mpr hb_pos) hle]
          have hb_lt_half : b < 1 / 2 := by
            have h1 := (lt_div_iff₀ hb_pos).mp h2le; linarith only [h1]
          have hprod : (1 + κ) * b < 1 := by nlinarith only [hκ_le_9, hb_lt_half, hκ_pos]
          simpa [σ₁, mul_assoc, mul_comm, mul_left_comm] using mul_lt_mul_of_pos_right hprod hσ
        have hlog_lb : (3 / 4 : ℝ) * Real.log (1 / b) ≤ Real.log (σ / (σ₁ * b)) := by
          have hdiv_eq : σ / (σ₁ * b) = (1 / b) / (1 + κ) := by
            dsimp [σ₁]; field_simp [hσ.ne', hb_pos.ne']
          rw [hdiv_eq, Real.log_div (one_div_pos.mpr hb_pos).ne' (by positivity)]
          have hlog1k : Real.log (1 + κ) ≤ κ :=
            (Real.log_le_sub_one_of_pos (by linarith only [hκ_pos])).trans_eq (by ring)
          linarith only [hlog_gt4, hκ_le_9, hlog1k]
        have hr_lb : cAllUnknown σ σ_max * σ * (Real.sqrt (Real.log (1 / b)) - 1) ≤
            Real.sqrt (2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * b))) := by
          have hstep1 : cAllUnknown σ σ_max * σ * (Real.sqrt (Real.log (1 / b)) - 1) ≤
              σ * Real.sqrt κ * Real.sqrt (Real.log (1 / b)) := by
            have h2 := mul_le_mul_of_nonneg_left (by linarith : Real.sqrt (Real.log (1 / b)) - 1 ≤
              Real.sqrt (Real.log (1 / b))) (mul_nonneg hc_nn hσ.le)
            have h3 : cAllUnknown σ σ_max * σ * Real.sqrt (Real.log (1 / b)) =
                (1 / 16 : ℝ) * (σ * Real.sqrt κ * Real.sqrt (Real.log (1 / b))) := by
              rw [hc_eq]; ring
            linarith only [h2, h3, show 0 ≤ σ * Real.sqrt κ * Real.sqrt (Real.log (1 / b)) by
              positivity]
          refine hstep1.trans (Real.le_sqrt_of_sq_le ?_)
          have hdiff_ge : 2 * κ * σ ^ 2 ≤ σ₁ ^ 2 - σ ^ 2 := by
            have : σ₁ ^ 2 - σ ^ 2 = (2 * κ + κ ^ 2) * σ ^ 2 := by dsimp [σ₁]; ring
            nlinarith only [this, sq_nonneg κ, sq_nonneg σ]
          calc (σ * Real.sqrt κ * Real.sqrt (Real.log (1 / b))) ^ 2
              = σ ^ 2 * κ * Real.log (1 / b) := by
                rw [mul_pow, mul_pow, Real.sq_sqrt hκ_pos.le, Real.sq_sqrt hlogb_nn]
            _ ≤ (2 * (2 * κ * σ ^ 2)) * ((3 / 4 : ℝ) * Real.log (1 / b)) := by
                linarith only [mul_nonneg (mul_nonneg (sq_nonneg σ) hκ_pos.le) hlogb_nn]
            _ ≤ 2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * b)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hdiff_ge zero_le_two) hlog_lb
                  (mul_nonneg (by norm_num) hlogb_nn)
                  (mul_nonneg zero_le_two (by nlinarith only [hσ, hσ₁_gt]))
        have hr_pos : 0 < Real.sqrt (2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * b))) := by
          have hlog_pos : 0 < Real.log (σ / (σ₁ * b)) := by linarith only [hlog_gt4, hlog_lb]
          exact Real.sqrt_pos.mpr
            (mul_pos (mul_pos zero_lt_two (by nlinarith only [hσ, hσ₁_gt])) hlog_pos)
        exact (ENNReal.ofReal_le_ofReal hr_lb).trans
          (all_unknown_scale_shift_lb hn hσ hσ₁_gt hσ₁_le hσ_mem hε hσ₁b_lt.le hr_pos hα0 hα1)
    have hcoeff_nn : 0 ≤ cAllUnknown σ σ_max * σ := mul_nonneg hc_nn hσ.le
    rw [mul_max_of_nonneg _ _ hcoeff_nn]
    rcases le_total (1 / Real.sqrt (n : ℝ) + ε₁ + ε₂) (Real.sqrt (Real.log (1 / b)) - 1) with
      hmax | hmax
    · rw [max_eq_right (mul_le_mul_of_nonneg_left hmax hcoeff_nn)]; exact hterm2
    · rw [max_eq_left (mul_le_mul_of_nonneg_left hmax hcoeff_nn)]; exact hterm1

/-- Deterministic confidence-interval minimax length lower bound for unknown scale
`σ ∈ Set.Ioc 0 σ_max` (`0 < σ < σ_max`) and unknown contamination fractions
`(ε₁, ε₂) ∈ epsPrimeSet n` (`prop:all-unknown-lb`, Appendix C.4.2). -/
theorem prop_all_unknown_lb {n : ℕ} (hn : 1 ≤ n) {σ σ_max ε₁ ε₂ α : ℝ}
    (hσ : 0 < σ) (hσ_max : σ < σ_max) (hε : (ε₁, ε₂) ∈ epsPrimeSet n)
    (hα0 : 0 < α) (hα1 : α < 1 / 9) :
    ENNReal.ofReal (cAllUnknown σ σ_max * σ *
      max (1 / Real.sqrt n + ε₁ + ε₂) (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1)) ≤
      minimaxLengthGaussian n α
        (ciClassGaussian n α (Set.Ioc 0 σ_max) (epsPrimeSet n)) σ ε₁ ε₂ :=
  (prop_all_unknown_lb_rand hn hσ hσ_max hε hα0 hα1).trans (minimaxLengthGaussianRand_le σ ε₁ ε₂)

/-- Universal-constant randomized confidence-interval minimax length lower bound for unknown scale
`σ ∈ Set.Ioc 0 σ_max` on the interior `0 < σ ≤ (9 / 11) * σ_max`. -/
theorem prop_all_unknown_lb_interior_rand {n : ℕ} (hn : 1 ≤ n) {σ σ_max ε₁ ε₂ α : ℝ}
    (hσ : 0 < σ) (hσ_int : σ ≤ (9 / 11 : ℝ) * σ_max) (hε : (ε₁, ε₂) ∈ epsPrimeSet n)
    (hα0 : 0 < α) (hα1 : α < 1 / 9) :
    ENNReal.ofReal ((1 / 48 : ℝ) * σ *
      max (1 / Real.sqrt n + ε₁ + ε₂) (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1)) ≤
      minimaxLengthGaussianRand n α
        (ciClassGaussianRand n α (Set.Ioc 0 σ_max) (epsPrimeSet n)) σ ε₁ ε₂ := by
  have hσ_max : σ < σ_max := by linarith only [hσ, hσ_int]
  have hconst : cAllUnknown σ σ_max = (1 / 48 : ℝ) := by
    rw [cAllUnknown_def]
    have hge : (1 / 9 : ℝ) ≤ (σ_max - σ) / (2 * σ) := by
      rw [le_div_iff₀ (mul_pos zero_lt_two hσ)]; linarith only [hσ_int]
    rw [min_eq_left hge,
      show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  simpa only [hconst] using prop_all_unknown_lb_rand hn hσ hσ_max hε hα0 hα1

/-- Universal-constant deterministic confidence-interval minimax length lower bound for unknown
scale `σ ∈ Set.Ioc 0 σ_max` on the interior `0 < σ ≤ (9 / 11) * σ_max`. -/
theorem prop_all_unknown_lb_interior {n : ℕ} (hn : 1 ≤ n) {σ σ_max ε₁ ε₂ α : ℝ}
    (hσ : 0 < σ) (hσ_int : σ ≤ (9 / 11 : ℝ) * σ_max) (hε : (ε₁, ε₂) ∈ epsPrimeSet n)
    (hα0 : 0 < α) (hα1 : α < 1 / 9) :
    ENNReal.ofReal ((1 / 48 : ℝ) * σ *
      max (1 / Real.sqrt n + ε₁ + ε₂) (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))) - 1)) ≤
      minimaxLengthGaussian n α
        (ciClassGaussian n α (Set.Ioc 0 σ_max) (epsPrimeSet n)) σ ε₁ ε₂ :=
  (prop_all_unknown_lb_interior_rand hn hσ hσ_int hε hα0 hα1).trans
    (minimaxLengthGaussianRand_le σ ε₁ ε₂)

end AllUnknownLowerBounds

end Papers.arxiv_2609_28336
