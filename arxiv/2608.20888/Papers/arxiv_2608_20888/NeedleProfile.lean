module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhang Liu, "Almost Positive Sectional
   Curvature with Bounded Geometry on $S^2\times S^2$", arXiv:2608.20888,
   https://arxiv.org/abs/2608.20888. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Needle Profile (Section 4)

This module formalizes the one-variable smooth cutoff $\alpha$, normalized bump $\gamma$, and
radial profile functions $n, D, p, q_1, Q, F$ from Section 4 ("A bounded-curvature positive
needle") of Yuhang Liu, *Almost Positive Sectional Curvature with Bounded Geometry on
$S^2 \times S^2$* (`arXiv:2608.20888`), together with their smoothness, derivative, support,
and quantitative bounds (`eq:Q-properties`, `eq:q-properties`).

All proofs use standard Lean axioms only.

## Main definitions

* `Papers.«arxiv-2608.20888».needleAlpha`, `needleGamma`, `needleA`, `needleC`, `needleEll`:
  fixed 1D cutoff $\alpha : \mathbb{R} \to [0, 1]$, normalized bump
  $\gamma \in C_c^\infty((0, 1))$, $A = 4$, $c = 1/256$, and core radius $\ell = c\sigma R$.
* `Papers.«arxiv-2608.20888».needleNeg`, `needleMass`, `needlePos`, `needleQ1`, `needleQ`,
  `needleProfile`: the 1D functions $n, D, p, q_1, Q, F$.

## Main results

* `needleQ1_bounds`, `needleQ_nonpos`, `needleQ_eq_zero_of_sub_le`, `abs_needleQ_le`,
  `needleQ_div_ge`, `needleProfile_bounds`, `needleProfile_eq_quadratic`:
  1D profile estimates (`eq:Q-properties`, `eq:q-properties`).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff

namespace Papers.arxiv_2608_20888

/-! ### 1. Fixed 1D smooth cutoff $\alpha$, normalized bump $\gamma$, and profile $F$ -/

/-- Fixed smooth cutoff $\alpha : \mathbb{R} \to [0, 1]$ with $\alpha = 1$ on $[-1, 1]$ and
$\alpha = 0$ on $[2, \infty)$. -/
def needleAlpha (t : ℝ) : ℝ :=
  ({ rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
    ContDiffBump (0 : ℝ)) t

/-- Definitional unfolding of `needleAlpha`. -/
theorem needleAlpha_def :
    needleAlpha =
      (({ rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
        ContDiffBump (0 : ℝ)) : ℝ → ℝ) := by
  ext t
  rw [needleAlpha]

/-- `needleAlpha` is smooth on $\mathbb{R}$. -/
theorem contDiff_needleAlpha : ContDiff ℝ ∞ needleAlpha := by
  rw [needleAlpha_def]
  exact ContDiffBump.contDiff _

/-- `needleAlpha` is nonnegative. -/
theorem needleAlpha_nonneg (t : ℝ) : 0 ≤ needleAlpha t := by
  rw [needleAlpha_def]
  exact ContDiffBump.nonneg _

/-- `needleAlpha` is bounded above by `1`. -/
theorem needleAlpha_le_one (t : ℝ) : needleAlpha t ≤ 1 := by
  rw [needleAlpha_def]
  exact ContDiffBump.le_one _

/-- `needleAlpha t = 1` whenever `|t| ≤ 1` (in particular on `[0, 1]`). -/
theorem needleAlpha_eq_one_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : needleAlpha t = 1 := by
  rw [needleAlpha_def]
  exact ContDiffBump.one_of_mem_closedBall _ (by simpa [mem_closedBall_zero_iff] using ht)

/-- `needleAlpha t = 0` whenever `2 ≤ t`. -/
theorem needleAlpha_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : needleAlpha t = 0 := by
  rw [needleAlpha_def]
  refine ContDiffBump.zero_of_le_dist _ ?_
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact ht

/-- Fixed smooth nonnegative bump $\gamma \in C_c^\infty((0, 1))$ with $\int_0^1 \gamma = 1$,
supported inside $[1/4, 3/4] \subset (0, 1)$. -/
def needleGamma (t : ℝ) : ℝ :=
  ({ rIn := 1 / 8, rOut := 1 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
    ContDiffBump (1 / 2 : ℝ)).normed volume t

/-- Definitional unfolding of `needleGamma`. -/
theorem needleGamma_def :
    needleGamma =
      ({ rIn := 1 / 8, rOut := 1 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
        ContDiffBump (1 / 2 : ℝ)).normed volume := by
  ext t
  rw [needleGamma]

/-- `needleGamma` is smooth on $\mathbb{R}$. -/
theorem contDiff_needleGamma : ContDiff ℝ ∞ needleGamma := by
  rw [needleGamma_def]
  exact ContDiffBump.contDiff_normed _

/-- `needleGamma` is nonnegative. -/
theorem needleGamma_nonneg (t : ℝ) : 0 ≤ needleGamma t := by
  rw [needleGamma_def]
  exact ContDiffBump.nonneg_normed _ t

/-- Elementary pointwise upper bound `needleGamma t ≤ 4` for all `t : ℝ`. -/
theorem needleGamma_le_four (t : ℝ) : needleGamma t ≤ 4 := by
  let ψ : ContDiffBump (1 / 2 : ℝ) :=
    { rIn := 1 / 8, rOut := 1 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have hle : needleGamma t ≤ 1 / volume.real (closedBall (1 / 2 : ℝ) ψ.rIn) := by
    rw [needleGamma_def]
    exact ψ.normed_le_div_measure_closedBall_rIn volume t
  have hvol : volume.real (closedBall (1 / 2 : ℝ) ψ.rIn) = 1 / 4 := by
    rw [Real.closedBall_eq_Icc, Measure.real_def, Real.volume_Icc]
    norm_num [ψ]
  rw [hvol] at hle
  norm_num at hle
  exact hle

/-- `needleGamma` vanishes outside `(1/4, 3/4)`. -/
private theorem needleGamma_eq_zero_of_notMem_ball {t : ℝ}
    (ht : t ∉ Metric.ball (1 / 2 : ℝ) (1 / 4)) : needleGamma t = 0 := by
  by_contra hne
  have hmem : t ∈ Function.support needleGamma := hne
  rw [needleGamma_def, ContDiffBump.support_normed_eq] at hmem
  exact ht hmem

/-- `needleGamma t = 0` for all `t ≤ 0`. -/
theorem needleGamma_eq_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : needleGamma t = 0 := by
  refine needleGamma_eq_zero_of_notMem_ball ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
  linarith

/-- `needleGamma t = 0` for all `1 ≤ t`. -/
theorem needleGamma_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : needleGamma t = 0 := by
  refine needleGamma_eq_zero_of_notMem_ball ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
  linarith

/-- Total mass of `needleGamma` on `[0, 1]` equals `1`. -/
theorem intervalIntegral_needleGamma : ∫ t in (0 : ℝ)..1, needleGamma t = 1 := by
  have hint : ∫ t : ℝ, needleGamma t = 1 := by
    rw [needleGamma_def]
    exact ContDiffBump.integral_normed _
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    ∫ t in Ioc (0 : ℝ) 1, needleGamma t = ∫ t : ℝ, needleGamma t := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h
      · exact needleGamma_eq_zero_of_le_zero h
      · exact needleGamma_eq_zero_of_one_le h.le
    _ = 1 := hint

/-- Core negative Hessian amplitude $A = 4$. -/
def needleA : ℝ := 4

/-- Definitional unfolding of `needleA`. -/
theorem needleA_def : needleA = 4 := by
  rw [needleA]

/-- Fixed small constant $c = 1/256 > 0$ independent of $\sigma$ and $R$. -/
def needleC : ℝ := 1 / 256

/-- Definitional unfolding of `needleC`. -/
theorem needleC_def : needleC = 1 / 256 := by
  rw [needleC]

/-- Core radius $\ell = c\sigma R$. -/
def needleEll (σ R : ℝ) : ℝ := needleC * σ * R

/-- Definitional unfolding of `needleEll`. -/
theorem needleEll_def (σ R : ℝ) : needleEll σ R = needleC * σ * R := by
  rw [needleEll]

/-- Positivity of the core radius $\ell = c\sigma R$ for $\sigma, R > 0$. -/
theorem needleEll_pos {σ R : ℝ} (hσ0 : 0 < σ) (hR : 0 < R) : 0 < needleEll σ R := by
  rw [needleEll_def, needleC_def]
  positivity

/-- The core radius satisfies $4\ell < R$ for $\sigma \le 1$ and $R > 0$. -/
theorem four_mul_needleEll_lt {σ R : ℝ} (hσ1 : σ ≤ 1) (hR : 0 < R) :
    4 * needleEll σ R < R := by
  rw [needleEll_def, needleC_def]
  nlinarith

/-- Negative core profile $n(r) = -A\alpha(r / \ell)$. -/
def needleNeg (σ R r : ℝ) : ℝ := -needleA * needleAlpha (r / needleEll σ R)

/-- Definitional unfolding of `needleNeg`. -/
theorem needleNeg_def (σ R : ℝ) :
    needleNeg σ R = fun r : ℝ ↦ -needleA * needleAlpha (r / needleEll σ R) := by
  ext r
  rw [needleNeg]

/-- `needleNeg σ R` is smooth on $\mathbb{R}$. -/
theorem contDiff_needleNeg (σ R : ℝ) : ContDiff ℝ ∞ (needleNeg σ R) := by
  rw [needleNeg_def]
  exact contDiff_const.mul (contDiff_needleAlpha.comp (contDiff_id.div_const _))

/-- Pointwise bounds $-A \le n(r) \le 0$. -/
theorem needleNeg_bounds (σ R r : ℝ) : -needleA ≤ needleNeg σ R r ∧ needleNeg σ R r ≤ 0 := by
  rw [needleNeg_def, needleA_def]
  dsimp only
  constructor <;> linarith [needleAlpha_nonneg (r / needleEll σ R),
    needleAlpha_le_one (r / needleEll σ R)]

/-- On $0 \le r \le \ell$, $n(r) = -A$. -/
theorem needleNeg_eq_neg_A {σ R r : ℝ} (hσ0 : 0 < σ) (hR : 0 < R)
    (hr0 : 0 ≤ r) (hr : r ≤ needleEll σ R) : needleNeg σ R r = -needleA := by
  have hℓ := needleEll_pos hσ0 hR
  rw [needleNeg_def]
  dsimp only
  have h1 : |r / needleEll σ R| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hr0 hℓ.le)]
    exact (div_le_one hℓ).mpr hr
  rw [needleAlpha_eq_one_of_abs_le_one h1, mul_one]

/-- For $r \ge 2\ell$, $n(r) = 0$. -/
theorem needleNeg_eq_zero_of_two_mul_le {σ R r : ℝ} (hσ0 : 0 < σ) (hR : 0 < R)
    (hr : 2 * needleEll σ R ≤ r) : needleNeg σ R r = 0 := by
  have hℓ := needleEll_pos hσ0 hR
  rw [needleNeg_def]
  dsimp only
  have h2 : 2 ≤ r / needleEll σ R := (le_div_iff₀ hℓ).mpr hr
  rw [needleAlpha_eq_zero_of_two_le h2, mul_zero]

/-- Total negative mass $D = -\int_0^R n(s)\,ds$. -/
def needleMass (σ R : ℝ) : ℝ := -∫ s in (0 : ℝ)..R, needleNeg σ R s

/-- Definitional unfolding of `needleMass`. -/
theorem needleMass_def (σ R : ℝ) : needleMass σ R = -∫ s in (0 : ℝ)..R, needleNeg σ R s := by
  rw [needleMass]

/-- For any $r \ge 2\ell$, $\int_0^r n(s)\,ds = -D$. -/
private theorem intervalIntegral_needleNeg_eq_neg_mass {σ R r : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R) (hr : 2 * needleEll σ R ≤ r) :
    ∫ s in (0 : ℝ)..r, needleNeg σ R s = -needleMass σ R := by
  have hℓ := needleEll_pos hσ0 hR
  have h4 := four_mul_needleEll_lt hσ1 hR
  have hc : Continuous (needleNeg σ R) := (contDiff_needleNeg σ R).continuous
  have hzero : ∀ b : ℝ, 2 * needleEll σ R ≤ b →
      ∫ s in (2 * needleEll σ R)..b, needleNeg σ R s = 0 := fun b hb ↦ by
    have hcongr : Set.EqOn (needleNeg σ R) (fun _ ↦ (0 : ℝ)) (Set.uIcc (2 * needleEll σ R) b) := by
      intro s hs
      rw [Set.uIcc_of_le hb] at hs
      exact needleNeg_eq_zero_of_two_mul_le hσ0 hR hs.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hsplit_r := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (2 * needleEll σ R))
    (hc.intervalIntegrable (μ := volume) (2 * needleEll σ R) r)).symm
  have hsplit_R := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (2 * needleEll σ R))
    (hc.intervalIntegrable (μ := volume) (2 * needleEll σ R) R)).symm
  rw [needleMass_def, neg_neg, hsplit_r, hsplit_R, hzero r hr, hzero R (by linarith)]

/-- Bounds $0 \le D \le 8\ell$. -/
theorem needleMass_bounds {σ R : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R) :
    0 ≤ needleMass σ R ∧ needleMass σ R ≤ 8 * needleEll σ R := by
  have hℓ := needleEll_pos hσ0 hR
  have hc : Continuous (needleNeg σ R) := (contDiff_needleNeg σ R).continuous
  have hmass_eq : needleMass σ R = ∫ s in (0 : ℝ)..(2 * needleEll σ R), -needleNeg σ R s := by
    have h := intervalIntegral_needleNeg_eq_neg_mass hσ0 hσ1 hR le_rfl
    rw [intervalIntegral.integral_neg, h, neg_neg]
  rw [hmass_eq]
  refine ⟨intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ ?_, ?_⟩
  · linarith [(needleNeg_bounds σ R s).2]
  · calc
      ∫ s in (0 : ℝ)..(2 * needleEll σ R), -needleNeg σ R s
          ≤ ∫ _ in (0 : ℝ)..(2 * needleEll σ R), (4 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hc.neg.intervalIntegrable (μ := volume) 0 (2 * needleEll σ R))
          intervalIntegrable_const fun s _ ↦ ?_
        have hlo := (needleNeg_bounds σ R s).1
        rw [needleA_def] at hlo
        linarith
      _ = 8 * needleEll σ R := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- Positive compensating bump
$p(r) = \frac{D}{R - 4\ell}\gamma\bigl(\frac{r - 3\ell}{R - 4\ell}\bigr)$ supported in
$(3\ell, R - \ell)$. -/
def needlePos (σ R r : ℝ) : ℝ :=
  (needleMass σ R / (R - 4 * needleEll σ R)) *
    needleGamma ((r - 3 * needleEll σ R) / (R - 4 * needleEll σ R))

/-- Definitional unfolding of `needlePos`. -/
theorem needlePos_def (σ R : ℝ) :
    needlePos σ R = fun r : ℝ ↦
      (needleMass σ R / (R - 4 * needleEll σ R)) *
        needleGamma ((r - 3 * needleEll σ R) / (R - 4 * needleEll σ R)) := by
  ext r
  rw [needlePos]

/-- `needlePos σ R` is smooth on $\mathbb{R}$. -/
theorem contDiff_needlePos (σ R : ℝ) : ContDiff ℝ ∞ (needlePos σ R) := by
  rw [needlePos_def]
  exact contDiff_const.mul
    (contDiff_needleGamma.comp ((contDiff_id.sub contDiff_const).div_const _))

/-- Pointwise bounds $0 \le p(r) \le \sigma / 4$. -/
theorem needlePos_bounds {σ R : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R) (r : ℝ) :
    0 ≤ needlePos σ R r ∧ needlePos σ R r ≤ σ / 4 := by
  have hℓ := needleEll_pos hσ0 hR
  have h4 := four_mul_needleEll_lt hσ1 hR
  have hden : 0 < R - 4 * needleEll σ R := by linarith
  have hD := needleMass_bounds hσ0 hσ1 hR
  rw [needlePos_def]
  dsimp only
  refine ⟨mul_nonneg (div_nonneg hD.1 hden.le) (needleGamma_nonneg _), ?_⟩
  have h1 : (needleMass σ R / (R - 4 * needleEll σ R)) *
      needleGamma ((r - 3 * needleEll σ R) / (R - 4 * needleEll σ R)) ≤
      (8 * needleEll σ R / (R - 4 * needleEll σ R)) * 4 := by
    exact mul_le_mul (div_le_div_of_nonneg_right hD.2 hden.le)
      (needleGamma_le_four _) (needleGamma_nonneg _)
      (div_nonneg (by positivity) hden.le)
  have h2 : (8 * needleEll σ R / (R - 4 * needleEll σ R)) * 4 ≤ σ / 4 := by
    rw [show (8 * needleEll σ R / (R - 4 * needleEll σ R)) * 4 =
      32 * needleEll σ R / (R - 4 * needleEll σ R) by ring, div_le_iff₀ hden]
    rw [needleEll_def, needleC_def]
    nlinarith [mul_pos hσ0 hR]
  exact h1.trans h2

/-- `needlePos σ R r = 0` whenever `r ≤ 3 * needleEll σ R`. -/
theorem needlePos_eq_zero_of_le {σ R r : ℝ} (hσ1 : σ ≤ 1) (hR : 0 < R)
    (hr : r ≤ 3 * needleEll σ R) : needlePos σ R r = 0 := by
  have hden : 0 < R - 4 * needleEll σ R := by linarith [four_mul_needleEll_lt hσ1 hR]
  rw [needlePos_def]
  dsimp only
  have hle : (r - 3 * needleEll σ R) / (R - 4 * needleEll σ R) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  rw [needleGamma_eq_zero_of_le_zero hle, mul_zero]

/-- `needlePos σ R r = 0` whenever `R - needleEll σ R ≤ r`. -/
theorem needlePos_eq_zero_of_sub_le {σ R r : ℝ} (hσ1 : σ ≤ 1) (hR : 0 < R)
    (hr : R - needleEll σ R ≤ r) : needlePos σ R r = 0 := by
  have hden : 0 < R - 4 * needleEll σ R := by linarith [four_mul_needleEll_lt hσ1 hR]
  rw [needlePos_def]
  dsimp only
  have hge : 1 ≤ (r - 3 * needleEll σ R) / (R - 4 * needleEll σ R) :=
    (one_le_div hden).mpr (by linarith)
  rw [needleGamma_eq_zero_of_one_le hge, mul_zero]

/-- Total integral of `needlePos σ R` over `[0, r]` equals `needleMass σ R` for every
`r ≥ R - needleEll σ R`. -/
private theorem intervalIntegral_needlePos_eq_mass {σ R r : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R) (hr : R - needleEll σ R ≤ r) :
    ∫ s in (0 : ℝ)..r, needlePos σ R s = needleMass σ R := by
  have hℓ := needleEll_pos hσ0 hR
  have h4 := four_mul_needleEll_lt hσ1 hR
  have hden : 0 < R - 4 * needleEll σ R := by linarith
  have hc : Continuous (needlePos σ R) := (contDiff_needlePos σ R).continuous
  have hleft : ∫ s in (0 : ℝ)..(3 * needleEll σ R), needlePos σ R s = 0 := by
    have hcongr : Set.EqOn (needlePos σ R) (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 (3 * needleEll σ R)) := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact needlePos_eq_zero_of_le hσ1 hR hs.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hright : ∫ s in (R - needleEll σ R)..r, needlePos σ R s = 0 := by
    have hcongr : Set.EqOn (needlePos σ R) (fun _ ↦ (0 : ℝ)) (Set.uIcc (R - needleEll σ R) r) := by
      intro s hs
      rw [Set.uIcc_of_le hr] at hs
      exact needlePos_eq_zero_of_sub_le hσ1 hR hs.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hmid :
      ∫ s in (3 * needleEll σ R)..(R - needleEll σ R), needlePos σ R s = needleMass σ R := by
    rw [needlePos_def, intervalIntegral.integral_const_mul]
    set a := 3 * needleEll σ R
    set d := R - 4 * needleEll σ R
    have hd : d ≠ 0 := hden.ne'
    have hsub :
        (∫ s in a..(R - needleEll σ R), needleGamma ((s - a) / d)) =
          d * ∫ u in (0 : ℝ)..1, needleGamma u := by
      have h1 := intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ needleGamma (x / d)) a
        (a := a) (b := R - needleEll σ R)
      have h2 := intervalIntegral.integral_comp_div needleGamma (c := d)
        (a := a - a) (b := R - needleEll σ R - a)
      have ha0 : (a - a) / d = 0 := by simp [a]
      have hb1 : (R - needleEll σ R - a) / d = 1 := by
        have hnum : R - needleEll σ R - a = d := by ring
        rw [hnum, div_self hd]
      rw [h1, h2 hd, ha0, hb1, smul_eq_mul]
    rw [hsub, intervalIntegral_needleGamma, mul_one, div_mul_cancel₀ _ hd]
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (3 * needleEll σ R))
    (hc.intervalIntegrable (μ := volume) (3 * needleEll σ R) (R - needleEll σ R))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (R - needleEll σ R))
    (hc.intervalIntegrable (μ := volume) (R - needleEll σ R) r)).symm
  rw [hsplit2, hsplit1, hleft, hmid, hright, zero_add, add_zero]

/-- Combined second derivative $q_1 = n + p$. -/
def needleQ1 (σ R r : ℝ) : ℝ := needleNeg σ R r + needlePos σ R r

/-- Definitional unfolding of `needleQ1`. -/
theorem needleQ1_def (σ R : ℝ) :
    needleQ1 σ R = fun r : ℝ ↦ needleNeg σ R r + needlePos σ R r := by
  ext r
  rw [needleQ1]

/-- `needleQ1 σ R` is smooth on $\mathbb{R}$. -/
theorem contDiff_needleQ1 (σ R : ℝ) : ContDiff ℝ ∞ (needleQ1 σ R) := by
  rw [needleQ1_def]
  exact (contDiff_needleNeg σ R).add (contDiff_needlePos σ R)

/-- `eq:q-properties` (first part): $-A \le q_1(r) \le \sigma / 4$. -/
theorem needleQ1_bounds {σ R : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R) (r : ℝ) :
    -needleA ≤ needleQ1 σ R r ∧ needleQ1 σ R r ≤ σ / 4 := by
  rw [needleQ1_def]
  dsimp only
  have hn := needleNeg_bounds σ R r
  have hp := needlePos_bounds hσ0 hσ1 hR r
  exact ⟨by linarith, by linarith⟩

/-- On $0 \le r \le \ell$, $q_1(r) = -A$. -/
theorem needleQ1_eq_neg_A {σ R r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R)
    (hr0 : 0 ≤ r) (hr : r ≤ needleEll σ R) : needleQ1 σ R r = -needleA := by
  have hℓ := needleEll_pos hσ0 hR
  rw [needleQ1_def]
  dsimp only
  rw [needleNeg_eq_neg_A hσ0 hR hr0 hr, needlePos_eq_zero_of_le hσ1 hR (by linarith), add_zero]

/-- First derivative profile $Q(r) = \int_0^r q_1(s)\,ds$. -/
def needleQ (σ R r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, needleQ1 σ R s

/-- Definitional unfolding of `needleQ`. -/
theorem needleQ_def (σ R : ℝ) : needleQ σ R = fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, needleQ1 σ R s := by
  ext r
  rw [needleQ]

/-- Derivative of `needleQ σ R` equals `needleQ1 σ R`. -/
theorem hasDerivAt_needleQ (σ R r : ℝ) : HasDerivAt (needleQ σ R) (needleQ1 σ R r) r := by
  rw [needleQ_def]
  have hc : Continuous (needleQ1 σ R) := (contDiff_needleQ1 σ R).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- `deriv (needleQ σ R) r = needleQ1 σ R r`. -/
@[simp]
theorem deriv_needleQ (σ R r : ℝ) : deriv (needleQ σ R) r = needleQ1 σ R r :=
  (hasDerivAt_needleQ σ R r).deriv

/-- `needleQ σ R` is smooth on $\mathbb{R}$. -/
theorem contDiff_needleQ (σ R : ℝ) : ContDiff ℝ ∞ (needleQ σ R) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun r ↦ (hasDerivAt_needleQ σ R r).differentiableAt
  | succ k _ =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hasDerivAt_needleQ σ R r).differentiableAt, by simp, ?_⟩
    have hEq : deriv (needleQ σ R) = needleQ1 σ R := funext (deriv_needleQ σ R)
    rw [hEq]
    exact (contDiff_needleQ1 σ R).of_le (by simp)

/-- Split `needleQ σ R r` into the integrals of `needleNeg` and `needlePos`. -/
private theorem needleQ_eq_add_integrals (σ R r : ℝ) :
    needleQ σ R r =
      (∫ s in (0 : ℝ)..r, needleNeg σ R s) + (∫ s in (0 : ℝ)..r, needlePos σ R s) := by
  have hcn : Continuous (needleNeg σ R) := (contDiff_needleNeg σ R).continuous
  have hcp : Continuous (needlePos σ R) := (contDiff_needlePos σ R).continuous
  rw [needleQ_def]
  dsimp only
  rw [needleQ1_def]
  exact intervalIntegral.integral_add (hcn.intervalIntegrable 0 r) (hcp.intervalIntegrable 0 r)

/-- `eq:Q-properties` (first part): $Q(r) \le 0$ for all $r \ge 0$. -/
theorem needleQ_nonpos {σ R r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R) (hr : 0 ≤ r) :
    needleQ σ R r ≤ 0 := by
  have hℓ := needleEll_pos hσ0 hR
  have hcp : Continuous (needlePos σ R) := (contDiff_needlePos σ R).continuous
  rw [needleQ_eq_add_integrals]
  by_cases hr2 : r ≤ 2 * needleEll σ R
  · have hn0 : ∫ s in (0 : ℝ)..r, needleNeg σ R s ≤ 0 := by
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..r, -needleNeg σ R s :=
        intervalIntegral.integral_nonneg hr fun s _ ↦ neg_nonneg.mpr (needleNeg_bounds σ R s).2
      rw [intervalIntegral.integral_neg] at hnn
      linarith
    have hp0 : ∫ s in (0 : ℝ)..r, needlePos σ R s = 0 := by
      have hcongr : Set.EqOn (needlePos σ R) (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 r) := by
        intro s hs
        rw [Set.uIcc_of_le hr] at hs
        exact needlePos_eq_zero_of_le hσ1 hR (by linarith [hs.2])
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    linarith
  · push Not at hr2
    rw [intervalIntegral_needleNeg_eq_neg_mass hσ0 hσ1 hR hr2.le]
    by_cases hrR : R - needleEll σ R ≤ r
    · rw [intervalIntegral_needlePos_eq_mass hσ0 hσ1 hR hrR]
      linarith
    · push Not at hrR
      have htail : 0 ≤ ∫ s in r..(R - needleEll σ R), needlePos σ R s :=
        intervalIntegral.integral_nonneg hrR.le fun s _ ↦ (needlePos_bounds hσ0 hσ1 hR s).1
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcp.intervalIntegrable (μ := volume) 0 r)
        (hcp.intervalIntegrable (μ := volume) r (R - needleEll σ R))
      rw [intervalIntegral_needlePos_eq_mass hσ0 hσ1 hR le_rfl] at hsplit
      linarith

/-- `eq:Q-properties` (second part): $Q(r) = 0$ for all $r \ge R - \ell$. -/
theorem needleQ_eq_zero_of_sub_le {σ R r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R)
    (hr : R - needleEll σ R ≤ r) : needleQ σ R r = 0 := by
  have hℓ := needleEll_pos hσ0 hR
  have h4 := four_mul_needleEll_lt hσ1 hR
  rw [needleQ_eq_add_integrals, intervalIntegral_needleNeg_eq_neg_mass hσ0 hσ1 hR (by linarith),
    intervalIntegral_needlePos_eq_mass hσ0 hσ1 hR hr, neg_add_cancel]

/-- `eq:Q-properties` (third part): $|Q(r)| \le 8 c \sigma R$ for all $r \ge 0$. -/
theorem abs_needleQ_le {σ R r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R) (hr : 0 ≤ r) :
    |needleQ σ R r| ≤ 8 * needleC * σ * R := by
  have hD := needleMass_bounds hσ0 hσ1 hR
  have hcn : Continuous (needleNeg σ R) := (contDiff_needleNeg σ R).continuous
  have hle0 := needleQ_nonpos hσ0 hσ1 hR hr
  rw [abs_of_nonpos hle0]
  have hlow : -needleMass σ R ≤ needleQ σ R r := by
    rw [needleQ_eq_add_integrals]
    have hp0 : 0 ≤ ∫ s in (0 : ℝ)..r, needlePos σ R s :=
      intervalIntegral.integral_nonneg hr fun s _ ↦ (needlePos_bounds hσ0 hσ1 hR s).1
    have hn_low : -needleMass σ R ≤ ∫ s in (0 : ℝ)..r, needleNeg σ R s := by
      by_cases hr2 : 2 * needleEll σ R ≤ r
      · rw [intervalIntegral_needleNeg_eq_neg_mass hσ0 hσ1 hR hr2]
      · push Not at hr2
        have htail : ∫ s in r..(2 * needleEll σ R), needleNeg σ R s ≤ 0 := by
          have hnn : 0 ≤ ∫ s in r..(2 * needleEll σ R), -needleNeg σ R s :=
            intervalIntegral.integral_nonneg hr2.le fun s _ ↦
              neg_nonneg.mpr (needleNeg_bounds σ R s).2
          rw [intervalIntegral.integral_neg] at hnn
          linarith
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hcn.intervalIntegrable (μ := volume) 0 r)
          (hcn.intervalIntegrable (μ := volume) r (2 * needleEll σ R))
        rw [intervalIntegral_needleNeg_eq_neg_mass hσ0 hσ1 hR le_rfl] at hsplit
        linarith
    linarith
  have h8 : 8 * needleEll σ R = 8 * needleC * σ * R := by rw [needleEll_def]; ring
  linarith

/-- `eq:q-properties` (second part): $Q(r) / r \ge -A$ for all $r > 0$. -/
theorem needleQ_div_ge {σ R r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R) (hr : 0 < r) :
    -needleA ≤ needleQ σ R r / r := by
  rw [le_div_iff₀ hr, needleQ_def]
  dsimp only
  have hc : Continuous (needleQ1 σ R) := (contDiff_needleQ1 σ R).continuous
  calc
    -needleA * r = ∫ _ in (0 : ℝ)..r, (-needleA) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ ∫ s in (0 : ℝ)..r, needleQ1 σ R s :=
      intervalIntegral.integral_mono_on hr.le intervalIntegrable_const
        (hc.intervalIntegrable (μ := volume) 0 r)
        fun s _ ↦ (needleQ1_bounds hσ0 hσ1 hR s).1

/-- On $0 \le r \le \ell$, $Q(r) = -A r$. -/
private theorem needleQ_eq_neg_A_mul {σ R r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R)
    (hr0 : 0 ≤ r) (hr : r ≤ needleEll σ R) : needleQ σ R r = -needleA * r := by
  rw [needleQ_def]
  dsimp only
  have hcongr : Set.EqOn (needleQ1 σ R) (fun _ ↦ -needleA) (Set.uIcc 0 r) := by
    intro s hs
    rw [Set.uIcc_of_le hr0] at hs
    exact needleQ1_eq_neg_A hσ0 hσ1 hR hs.1 (hs.2.trans hr)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Radial profile function $F(r) = -\int_r^R Q(s)\,ds$. -/
def needleProfile (σ R r : ℝ) : ℝ := -∫ s in r..R, needleQ σ R s

/-- Definitional unfolding of `needleProfile`. -/
theorem needleProfile_def (σ R : ℝ) :
    needleProfile σ R = fun r : ℝ ↦ -∫ s in r..R, needleQ σ R s := by
  ext r
  rw [needleProfile]

/-- Derivative of `needleProfile σ R` equals `needleQ σ R`. -/
theorem hasDerivAt_needleProfile (σ R r : ℝ) :
    HasDerivAt (needleProfile σ R) (needleQ σ R r) r := by
  rw [needleProfile_def]
  have hc : Continuous (needleQ σ R) := (contDiff_needleQ σ R).continuous
  have hleft := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable (μ := volume) r R)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [neg_neg] using hleft.fun_neg

/-- `deriv (needleProfile σ R) r = needleQ σ R r`. -/
@[simp]
theorem deriv_needleProfile (σ R r : ℝ) : deriv (needleProfile σ R) r = needleQ σ R r :=
  (hasDerivAt_needleProfile σ R r).deriv

/-- `deriv (deriv (needleProfile σ R)) r = needleQ1 σ R r`. -/
@[simp]
theorem deriv_deriv_needleProfile (σ R r : ℝ) :
    deriv (deriv (needleProfile σ R)) r = needleQ1 σ R r := by
  have hEq : deriv (needleProfile σ R) = needleQ σ R := funext (deriv_needleProfile σ R)
  rw [hEq, deriv_needleQ]

/-- `needleProfile σ R` is smooth on $\mathbb{R}$. -/
theorem contDiff_needleProfile (σ R : ℝ) : ContDiff ℝ ∞ (needleProfile σ R) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun r ↦ (hasDerivAt_needleProfile σ R r).differentiableAt
  | succ k _ =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hasDerivAt_needleProfile σ R r).differentiableAt, by simp, ?_⟩
    have hEq : deriv (needleProfile σ R) = needleQ σ R := funext (deriv_needleProfile σ R)
    rw [hEq]
    exact (contDiff_needleQ σ R).of_le (by simp)

/-- `needleProfile σ R r = 0` for all `r ≥ R - needleEll σ R`. -/
theorem needleProfile_eq_zero_of_sub_le {σ R r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R)
    (hr : R - needleEll σ R ≤ r) : needleProfile σ R r = 0 := by
  have hℓ := needleEll_pos hσ0 hR
  rw [needleProfile_def]
  dsimp only
  have hcongr : Set.EqOn (needleQ σ R) (fun _ ↦ (0 : ℝ)) (Set.uIcc r R) := by
    intro s hs
    have hmin : min r R ≤ s := hs.1
    have hge : R - needleEll σ R ≤ min r R := le_min hr (by linarith)
    exact needleQ_eq_zero_of_sub_le hσ0 hσ1 hR (hge.trans hmin)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, neg_zero]

/-- Bounds $0 \le F(r) \le 8 c \sigma R^2$ for all $r \ge 0$. -/
theorem needleProfile_bounds {σ R r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R) (hr : 0 ≤ r) :
    0 ≤ needleProfile σ R r ∧ needleProfile σ R r ≤ 8 * needleC * σ * R ^ 2 := by
  have hℓ := needleEll_pos hσ0 hR
  by_cases hrR : R - needleEll σ R ≤ r
  · rw [needleProfile_eq_zero_of_sub_le hσ0 hσ1 hR hrR]
    refine ⟨le_rfl, ?_⟩
    rw [needleC_def]
    positivity
  · push Not at hrR
    have hr_le : r ≤ R := by linarith
    have hc : Continuous (needleQ σ R) := (contDiff_needleQ σ R).continuous
    rw [needleProfile_def]
    dsimp only
    rw [← intervalIntegral.integral_neg]
    refine ⟨intervalIntegral.integral_nonneg hr_le fun s hs ↦ ?_, ?_⟩
    · linarith [needleQ_nonpos hσ0 hσ1 hR (hr.trans hs.1)]
    · calc
        ∫ s in r..R, -needleQ σ R s
            ≤ ∫ _ in r..R, (8 * needleC * σ * R) := by
          refine intervalIntegral.integral_mono_on hr_le
            (hc.neg.intervalIntegrable (μ := volume) r R) intervalIntegrable_const fun s hs ↦ ?_
          have habs := abs_needleQ_le hσ0 hσ1 hR (hr.trans hs.1)
          rw [abs_of_nonpos (needleQ_nonpos hσ0 hσ1 hR (hr.trans hs.1))] at habs
          exact habs
        _ = (R - r) * (8 * needleC * σ * R) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ R * (8 * needleC * σ * R) := by
          have hnn : 0 ≤ 8 * needleC * σ * R := by rw [needleC_def]; positivity
          exact mul_le_mul_of_nonneg_right (by linarith) hnn
        _ = 8 * needleC * σ * R ^ 2 := by ring

/-- Exact quadratic formula on the core: for $0 \le r \le \ell$,
$F(r) = F(0) - A \cdot (r^2 / 2)$. -/
theorem needleProfile_eq_quadratic {σ R r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 0 < R)
    (hr0 : 0 ≤ r) (hr : r ≤ needleEll σ R) :
    needleProfile σ R r = needleProfile σ R 0 - needleA * (r ^ 2 / 2) := by
  have hc : Continuous (needleQ σ R) := (contDiff_needleQ σ R).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 r)
    (hc.intervalIntegrable (μ := volume) r R)
  have hcore : ∫ s in (0 : ℝ)..r, needleQ σ R s = -needleA * (r ^ 2 / 2) := by
    have hcongr : Set.EqOn (needleQ σ R) (fun s ↦ -needleA * s) (Set.uIcc 0 r) := by
      intro s hs
      rw [Set.uIcc_of_le hr0] at hs
      exact needleQ_eq_neg_A_mul hσ0 hσ1 hR hs.1 (hs.2.trans hr)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_id]
    ring
  rw [needleProfile_def]
  dsimp only
  linarith

end Papers.arxiv_2608_20888
