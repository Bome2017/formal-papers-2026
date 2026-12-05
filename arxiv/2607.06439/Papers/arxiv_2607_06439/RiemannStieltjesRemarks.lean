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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Sign

/-!
# Remarks on Riemann--Stieltjes $\beta$-Gr\"uss Reductions, Domain, and Sharpness

This module formalizes Section 5 Remarks (`rem:CHM-RS-reduction`, `rem:CHM-417`, and
`rem:RS-sharpness`) of `beta_revised.tex` (lines 1801--2020):
- Fixed-grid signed coefficient $2\kappa_\beta = 24/49 < 1/2$ on the interior Jackson grid
  $\beta(t) = t/3$ on $[-1/6, 1]$ (`rem:CHM-RS-reduction`).
- The $\beta$-derivative $D_\beta f(t) = (f(\beta(t)) - f(t)) / (\beta(t) - t)$, boundedness on
  $[a, b]_\beta \setminus \{s_0\}$ implying orbit convergence and $L^1(\mu_\beta)$ integrability
  of $(f + f \circ \beta) D_\beta f$, the telescoping product identity
  $\int_a^b (f(t) + f(\beta(t))) D_\beta f(t)\,d_\beta t = f(b)^2 - f(a)^2 - (\ell_b^2 - \ell_a^2)$,
  the two-orbit jump counterexample on $\beta(t) = t/2$ over $[-1, 3]$ (`LHS = 1/4 ≠ 0 = RHS`),
  and the covariance reduction when $\ell_a = \ell_b$ and $f(a) \ne f(b)$ (`rem:CHM-417`).
- The universal $1/2$ sharpness witness on $\beta(t) = t/2$ over $[-1, 1]$ ($u(t) = |t|$,
  $f(t) = \mathrm{sgn}(t)$, attaining $2$) and the discrepancy in the printed equality calculation
  for `[CHM, Thm. 4.5]` on $\beta(t) = t/2$ over $[-1, 3]$ ($c = 1$, centred value $7/2 \ne 4$)
  (`rem:RS-sharpness`).

## Main declarations

- `Papers.«arxiv-2607.06439».BetaGrid.jacksonThirdNegSixthOne_two_mul_betaKappa`,
  `Papers.«arxiv-2607.06439».BetaGrid.jacksonThirdNegSixthOne_two_mul_betaKappa_lt_half`:
  fixed-grid factor $2\kappa_\beta = 24/49 < 1/2$ from `rem:CHM-RS-reduction`.
- `Papers.«arxiv-2607.06439».BetaGrid.betaDeriv`,
  `Papers.«arxiv-2607.06439».BetaGrid.betaDeriv_telescoping`: $\beta$-derivative $D_\beta f$,
  orbit limits, integrability, and telescoping $\beta$-product identity from `rem:CHM-417`.
- `Papers.«arxiv-2607.06439».BetaGrid.chm_417_jump_counterexample`,
  `Papers.«arxiv-2607.06439».BetaGrid.chm_417_covariance_reduction`: two-orbit jump
  counterexample and covariance reduction when $\ell_a = \ell_b$ from `rem:CHM-417`.
- `Papers.«arxiv-2607.06439».BetaGrid.rs_universal_half_sharp_witness`,
  `Papers.«arxiv-2607.06439».BetaGrid.chm_45_equality_example_discrepancy`: universal $1/2$
  sharpness witness and `[CHM, Thm. 4.5]` equality-example discrepancy from `rem:RS-sharpness`.

## Source correspondence

Source file: `beta_revised.tex` (Section 5 Remarks:
`rem:CHM-RS-reduction` at lines 1801--1871, `rem:CHM-417` at lines 1873--1971, and
`rem:RS-sharpness` at lines 1973--2020).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_06439

namespace BetaGrid

variable (G : BetaGrid)

/-! ### Remark `rem:CHM-RS-reduction`: Fixed-grid signed factor -/

/-- Remark `rem:CHM-RS-reduction`: on the interior Jackson grid $\beta(t) = t/3$ on $[-1/6, 1]$,
the fixed-grid centred Riemann--Stieltjes coefficient $2\kappa_\beta$ equals $24/49$. -/
theorem jacksonThirdNegSixthOne_two_mul_betaKappa :
    2 * jacksonThirdNegSixthOne.betaKappa = 24 / 49 := by
  rw [jacksonThirdNegSixthOne_betaKappa]
  norm_num

/-- Remark `rem:CHM-RS-reduction`: strict separation $2\kappa_\beta < 1/2$ on the interior
Jackson grid $\beta(t) = t/3$ on $[-1/6, 1]$. -/
theorem jacksonThirdNegSixthOne_two_mul_betaKappa_lt_half :
    2 * jacksonThirdNegSixthOne.betaKappa < 1 / 2 := by
  rw [jacksonThirdNegSixthOne_two_mul_betaKappa]
  norm_num

/-! ### Remark `rem:CHM-417`: $\beta$-derivative, telescoping identity, jump counterexample,
and covariance reduction -/

/-- The $\beta$-derivative $D_\beta f(t) := \frac{f(\beta(t)) - f(t)}{\beta(t) - t}$,
taking value $0$ at the fixed point $t = s_0$. -/
noncomputable def betaDeriv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f (G.β t) - f t) / (G.β t - t)

theorem betaDeriv_def (f : ℝ → ℝ) (t : ℝ) :
    G.betaDeriv f t = (f (G.β t) - f t) / (G.β t - t) := rfl

@[simp]
theorem betaDeriv_s₀ (f : ℝ → ℝ) : G.betaDeriv f G.s₀ = 0 := by
  simp [betaDeriv_def, G.fix_s₀]

/-- Right-orbit weight times $\beta$-derivative:
$w_{b,k} D_\beta f(\beta^k(b)) = f(\beta^k(b)) - f(\beta^{k+1}(b))$. -/
theorem rightWeight_mul_betaDeriv (f : ℝ → ℝ) (k : ℕ) :
    G.rightWeight k * G.betaDeriv f (G.rightNode k) =
      f (G.rightNode k) - f (G.rightNode (k + 1)) := by
  rcases eq_or_lt_of_le G.s₀_le_b with hbeq | hsb
  · have hn : ∀ n, G.rightNode n = G.s₀ := fun n ↦ by
      rw [rightNode_def, ← hbeq, G.iterate_s₀]
    simp [rightWeight_def, hn, G.fix_s₀]
  · have hw : 0 < G.rightWeight k := (G.rightWeight_pos_iff k).mpr hsb
    have hsub : G.β (G.rightNode k) - G.rightNode k = -G.rightWeight k := by
      rw [← rightNode_succ, rightWeight_def]; ring
    rw [betaDeriv_def, hsub, ← rightNode_succ, div_neg, mul_neg, mul_div_cancel₀ _ hw.ne']
    ring

/-- Left-orbit weight times $\beta$-derivative:
$w_{a,k} D_\beta f(\beta^k(a)) = f(\beta^{k+1}(a)) - f(\beta^k(a))$. -/
theorem leftWeight_mul_betaDeriv (f : ℝ → ℝ) (k : ℕ) :
    G.leftWeight k * G.betaDeriv f (G.leftNode k) =
      f (G.leftNode (k + 1)) - f (G.leftNode k) := by
  rcases eq_or_lt_of_le G.a_le_s₀ with haeq | has
  · have hn : ∀ n, G.leftNode n = G.s₀ := fun n ↦ by
      rw [leftNode_def, haeq, G.iterate_s₀]
    simp [leftWeight_def, hn, G.fix_s₀]
  · have hw : 0 < G.leftWeight k := (G.leftWeight_pos_iff k).mpr has
    have hsub : G.β (G.leftNode k) - G.leftNode k = G.leftWeight k := by
      rw [← leftNode_succ, leftWeight_def]
    rw [betaDeriv_def, hsub, ← leftNode_succ, mul_div_cancel₀ _ hw.ne']

private lemma sum_rightWeight_mul_betaDeriv (f : ℝ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, G.rightWeight k * G.betaDeriv f (G.rightNode k) =
      f G.b - f (G.rightNode N) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, G.rightWeight_mul_betaDeriv]
      ring

private lemma sum_leftWeight_mul_betaDeriv (f : ℝ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, G.leftWeight k * G.betaDeriv f (G.leftNode k) =
      f (G.leftNode N) - f G.a := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, G.leftWeight_mul_betaDeriv]
      ring

private lemma sum_rightWeight_mul_prod_betaDeriv (f : ℝ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        G.rightWeight k *
          ((f (G.rightNode k) + f (G.β (G.rightNode k))) * G.betaDeriv f (G.rightNode k)) =
      f G.b ^ 2 - f (G.rightNode N) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hterm :
          G.rightWeight N *
              ((f (G.rightNode N) + f (G.β (G.rightNode N))) *
                G.betaDeriv f (G.rightNode N)) =
            f (G.rightNode N) ^ 2 - f (G.rightNode (N + 1)) ^ 2 := by
        calc G.rightWeight N *
                ((f (G.rightNode N) + f (G.β (G.rightNode N))) *
                  G.betaDeriv f (G.rightNode N))
            = (f (G.rightNode N) + f (G.rightNode (N + 1))) *
                (G.rightWeight N * G.betaDeriv f (G.rightNode N)) := by
                  rw [← rightNode_succ]; ring
          _ = (f (G.rightNode N) + f (G.rightNode (N + 1))) *
                (f (G.rightNode N) - f (G.rightNode (N + 1))) := by
                  rw [G.rightWeight_mul_betaDeriv]
          _ = f (G.rightNode N) ^ 2 - f (G.rightNode (N + 1)) ^ 2 := by ring
      rw [Finset.sum_range_succ, ih, hterm]
      ring

private lemma sum_leftWeight_mul_prod_betaDeriv (f : ℝ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        G.leftWeight k *
          ((f (G.leftNode k) + f (G.β (G.leftNode k))) * G.betaDeriv f (G.leftNode k)) =
      f (G.leftNode N) ^ 2 - f G.a ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hterm :
          G.leftWeight N *
              ((f (G.leftNode N) + f (G.β (G.leftNode N))) *
                G.betaDeriv f (G.leftNode N)) =
            f (G.leftNode (N + 1)) ^ 2 - f (G.leftNode N) ^ 2 := by
        calc G.leftWeight N *
                ((f (G.leftNode N) + f (G.β (G.leftNode N))) *
                  G.betaDeriv f (G.leftNode N))
            = (f (G.leftNode N) + f (G.leftNode (N + 1))) *
                (G.leftWeight N * G.betaDeriv f (G.leftNode N)) := by
                  rw [← leftNode_succ]; ring
          _ = (f (G.leftNode N) + f (G.leftNode (N + 1))) *
                (f (G.leftNode (N + 1)) - f (G.leftNode N)) := by
                  rw [G.leftWeight_mul_betaDeriv]
          _ = f (G.leftNode (N + 1)) ^ 2 - f (G.leftNode N) ^ 2 := by ring
      rw [Finset.sum_range_succ, ih, hterm]
      ring

private lemma integrable_betaMeasure_of_bddOn_gridSet {g : ℝ → ℝ} (C : ℝ)
    (hg : ∀ t ∈ G.gridSet, |g t| ≤ C) :
    Integrable g G.betaMeasure := by
  rw [G.integrable_betaMeasure_iff]
  exact ⟨Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (G.rightWeight_nonneg k) (abs_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hg _ (G.rightNode_mem_gridSet k))
        (G.rightWeight_nonneg k))
      (G.summable_rightWeight.mul_right C),
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (G.leftWeight_nonneg k) (abs_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hg _ (G.leftNode_mem_gridSet k))
        (G.leftWeight_nonneg k))
      (G.summable_leftWeight.mul_right C)⟩

/-- Remark `rem:CHM-417` (`L1893-1909`): boundedness of $D_\beta f$ on
$[a, b]_\beta \setminus \{s_0\}$ implies existence of the orbit limits
$\ell_b = \lim_{k \to \infty} f(\beta^k(b))$ and $\ell_a = \lim_{k \to \infty} f(\beta^k(a))$,
$L^1(\mu_\beta)$-integrability of $D_\beta f$ and $(f + f \circ \beta) D_\beta f$, and the
telescoping $\beta$-calculus identities
$\int_a^b D_\beta f(t)\,d_\beta t = f(b) - f(a) - (\ell_b - \ell_a)$ and
$\int_a^b (f(t) + f(\beta(t))) D_\beta f(t)\,d_\beta t =
f(b)^2 - f(a)^2 - (\ell_b^2 - \ell_a^2)$. -/
theorem betaDeriv_telescoping {f : ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ t ∈ G.gridSet \ {G.s₀}, |G.betaDeriv f t| ≤ B) :
    ∃ ℓb ℓa : ℝ,
      Tendsto (fun k ↦ f (G.rightNode k)) atTop (𝓝 ℓb) ∧
        Tendsto (fun k ↦ f (G.leftNode k)) atTop (𝓝 ℓa) ∧
        Integrable (G.betaDeriv f) G.betaMeasure ∧
        Integrable (fun t ↦ (f t + f (G.β t)) * G.betaDeriv f t) G.betaMeasure ∧
        G.betaIntegral (G.betaDeriv f) = f G.b - f G.a - (ℓb - ℓa) ∧
        G.betaIntegral (fun t ↦ (f t + f (G.β t)) * G.betaDeriv f t) =
          f G.b ^ 2 - f G.a ^ 2 - (ℓb ^ 2 - ℓa ^ 2) := by
  rcases hbdd with ⟨B, hB⟩
  set C : ℝ := max B 0
  have hC0 : 0 ≤ C := le_max_right B 0
  have hgrid_df : ∀ t ∈ G.gridSet, |G.betaDeriv f t| ≤ C := by
    intro t ht
    by_cases hts : t = G.s₀
    · subst hts; simp [hC0]
    · exact (hB t ⟨ht, hts⟩).trans (le_max_left B 0)
  have hint_df : Integrable (G.betaDeriv f) G.betaMeasure :=
    G.integrable_betaMeasure_of_bddOn_gridSet C hgrid_df
  have hsum_r_abs : Summable (fun k ↦ |G.rightWeight k * G.betaDeriv f (G.rightNode k)|) :=
    (G.integrable_betaMeasure_iff.mp hint_df).1.congr fun k ↦ by
      rw [abs_mul, abs_of_nonneg (G.rightWeight_nonneg k)]
  have hsum_l_abs : Summable (fun k ↦ |G.leftWeight k * G.betaDeriv f (G.leftNode k)|) :=
    (G.integrable_betaMeasure_iff.mp hint_df).2.congr fun k ↦ by
      rw [abs_mul, abs_of_nonneg (G.leftWeight_nonneg k)]
  have hsum_r_terms : Summable (fun k ↦ G.rightWeight k * G.betaDeriv f (G.rightNode k)) :=
    hsum_r_abs.of_abs
  have hsum_l_terms : Summable (fun k ↦ G.leftWeight k * G.betaDeriv f (G.leftNode k)) :=
    hsum_l_abs.of_abs
  set Sr : ℝ := ∑' k, G.rightWeight k * G.betaDeriv f (G.rightNode k)
  set Sl : ℝ := ∑' k, G.leftWeight k * G.betaDeriv f (G.leftNode k)
  have hlim_r : Tendsto (fun N ↦ f (G.rightNode N)) atTop (𝓝 (f G.b - Sr)) := by
    have hlim_sum : Tendsto (fun N ↦ f G.b - f (G.rightNode N)) atTop (𝓝 Sr) := by
      simpa only [G.sum_rightWeight_mul_betaDeriv f] using hsum_r_terms.hasSum.tendsto_sum_nat
    have heq : (fun N ↦ f (G.rightNode N)) = fun N ↦ f G.b - (f G.b - f (G.rightNode N)) := by
      ext N; ring
    rw [heq]
    exact tendsto_const_nhds.sub hlim_sum
  have hlim_l : Tendsto (fun N ↦ f (G.leftNode N)) atTop (𝓝 (f G.a + Sl)) := by
    have hlim_sum : Tendsto (fun N ↦ f (G.leftNode N) - f G.a) atTop (𝓝 Sl) := by
      simpa only [G.sum_leftWeight_mul_betaDeriv f] using hsum_l_terms.hasSum.tendsto_sum_nat
    have heq : (fun N ↦ f (G.leftNode N)) = fun N ↦ f G.a + (f (G.leftNode N) - f G.a) := by
      ext N; ring
    rw [heq]
    exact tendsto_const_nhds.add hlim_sum
  obtain ⟨Cr, hCr⟩ := (Metric.isBounded_range_of_tendsto _ hlim_r).subset_closedBall 0
  obtain ⟨Cl, hCl⟩ := (Metric.isBounded_range_of_tendsto _ hlim_l).subset_closedBall 0
  set Cf : ℝ := max (max Cr Cl) |f G.s₀|
  have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (le_max_right _ _)
  have hgrid_f : ∀ t ∈ G.gridSet, |f t| ≤ Cf := by
    rintro t ((⟨k, rfl⟩ | ⟨k, rfl⟩) | hts)
    · have hk : dist (f (G.rightNode k)) 0 ≤ Cr := hCr ⟨k, rfl⟩
      rw [Real.dist_eq, sub_zero] at hk
      exact hk.trans ((le_max_left Cr Cl).trans (le_max_left _ _))
    · have hk : dist (f (G.leftNode k)) 0 ≤ Cl := hCl ⟨k, rfl⟩
      rw [Real.dist_eq, sub_zero] at hk
      exact hk.trans ((le_max_right Cr Cl).trans (le_max_left _ _))
    · rw [mem_singleton_iff.mp hts]
      exact le_max_right _ _
  have hint_prod :
      Integrable (fun t ↦ (f t + f (G.β t)) * G.betaDeriv f t) G.betaMeasure := by
    refine G.integrable_betaMeasure_of_bddOn_gridSet (2 * Cf * C) ?_
    intro t ht
    rw [abs_mul]
    have hsum_bdd : |f t + f (G.β t)| ≤ 2 * Cf := by
      calc |f t + f (G.β t)| ≤ |f t| + |f (G.β t)| := abs_add_le _ _
        _ ≤ Cf + Cf := add_le_add (hgrid_f t ht) (hgrid_f (G.β t) (G.mapsTo_beta_gridSet ht))
        _ = 2 * Cf := by ring
    exact mul_le_mul hsum_bdd (hgrid_df t ht) (abs_nonneg _) (by positivity)
  refine ⟨f G.b - Sr, f G.a + Sl, hlim_r, hlim_l, hint_df, hint_prod, ?_, ?_⟩
  · rw [G.betaIntegral_eq_tsum hint_df]
    change Sr + Sl = f G.b - f G.a - (f G.b - Sr - (f G.a + Sl))
    ring
  · have hlim_r2 :
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
          G.rightWeight k *
            ((f (G.rightNode k) + f (G.β (G.rightNode k))) * G.betaDeriv f (G.rightNode k)))
          atTop (𝓝 (f G.b ^ 2 - (f G.b - Sr) ^ 2)) := by
      simp_rw [G.sum_rightWeight_mul_prod_betaDeriv f]
      exact tendsto_const_nhds.sub (hlim_r.pow 2)
    have hlim_l2 :
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
          G.leftWeight k *
            ((f (G.leftNode k) + f (G.β (G.leftNode k))) * G.betaDeriv f (G.leftNode k)))
          atTop (𝓝 ((f G.a + Sl) ^ 2 - f G.a ^ 2)) := by
      simp_rw [G.sum_leftWeight_mul_prod_betaDeriv f]
      exact (hlim_l.pow 2).sub tendsto_const_nhds
    have hsum_r2 :
        Summable (fun k ↦ G.rightWeight k *
          ((f (G.rightNode k) + f (G.β (G.rightNode k))) * G.betaDeriv f (G.rightNode k))) := by
      have habs :
          Summable (fun k ↦ |G.rightWeight k *
            ((f (G.rightNode k) + f (G.β (G.rightNode k))) * G.betaDeriv f (G.rightNode k))|) :=
        (G.integrable_betaMeasure_iff.mp hint_prod).1.congr fun k ↦ by
          simp only [abs_mul, abs_of_nonneg (G.rightWeight_nonneg k)]
      exact habs.of_abs
    have hsum_l2 :
        Summable (fun k ↦ G.leftWeight k *
          ((f (G.leftNode k) + f (G.β (G.leftNode k))) * G.betaDeriv f (G.leftNode k))) := by
      have habs :
          Summable (fun k ↦ |G.leftWeight k *
            ((f (G.leftNode k) + f (G.β (G.leftNode k))) * G.betaDeriv f (G.leftNode k))|) :=
        (G.integrable_betaMeasure_iff.mp hint_prod).2.congr fun k ↦ by
          simp only [abs_mul, abs_of_nonneg (G.leftWeight_nonneg k)]
      exact habs.of_abs
    rw [G.betaIntegral_eq_tsum hint_prod,
      tendsto_nhds_unique hsum_r2.hasSum.tendsto_sum_nat hlim_r2,
      tendsto_nhds_unique hsum_l2.hasSum.tendsto_sum_nat hlim_l2]
    ring

private lemma jacksonHalfUnit_a : jacksonHalfUnit.a = -1 := rfl
private lemma jacksonHalfUnit_b : jacksonHalfUnit.b = 1 := rfl
private lemma jacksonHalfNegOne_a (b : ℝ) (hb : 0 < b) : (jacksonHalfNegOne b hb).a = -1 := rfl
private lemma jacksonHalfNegOne_b (b : ℝ) (hb : 0 < b) : (jacksonHalfNegOne b hb).b = b := rfl
private lemma jacksonHalfNegOne_s₀ (b : ℝ) (hb : 0 < b) : (jacksonHalfNegOne b hb).s₀ = 0 := rfl

private lemma jacksonHalfUnit_rightNode (k : ℕ) :
    jacksonHalfUnit.rightNode k = (1 / 2 : ℝ) ^ k := by
  change (BetaGrid.jackson (1 / 2) (-1) 1 _ _ _ _ _).rightNode k = (1 / 2 : ℝ) ^ k
  simp

private lemma jacksonHalfUnit_leftNode (k : ℕ) :
    jacksonHalfUnit.leftNode k = -((1 / 2 : ℝ) ^ k) := by
  change (BetaGrid.jackson (1 / 2) (-1) 1 _ _ _ _ _).leftNode k = -((1 / 2 : ℝ) ^ k)
  simp

private lemma jacksonHalfNegOne_rightNode (b : ℝ) (hb : 0 < b) (k : ℕ) :
    (jacksonHalfNegOne b hb).rightNode k = b * (1 / 2 : ℝ) ^ k := by
  change (BetaGrid.jackson (1 / 2) (-1) b _ _ _ _ _).rightNode k = b * (1 / 2 : ℝ) ^ k
  simp

private lemma jacksonHalfNegOne_leftNode (b : ℝ) (hb : 0 < b) (k : ℕ) :
    (jacksonHalfNegOne b hb).leftNode k = -((1 / 2 : ℝ) ^ k) := by
  change (BetaGrid.jackson (1 / 2) (-1) b _ _ _ _ _).leftNode k = -((1 / 2 : ℝ) ^ k)
  simp

/-- Two-orbit jump function on $\beta(t) = t/2$ over $[-1, 3]$ (`rem:CHM-417`, `L1924-1926`):
$f(t) = 1$ for $t > 0$, $f(t) = 0$ for $t < 0$, and arbitrary $c_0 \in \mathbb{R}$ at $t = 0$. -/
noncomputable def jumpCounterexampleFun (c₀ t : ℝ) : ℝ :=
  if 0 < t then 1 else if t < 0 then 0 else c₀

/-- Remark `rem:CHM-417` (`L1918-1934`): on $\beta(t) = t/2$ over $[-1, 3]$, the two-orbit step
function $f$ equal to $0$ on the left orbit and $1$ on the right orbit (with arbitrary value
$c_0$ at $s_0 = 0$) satisfies $0 \le f \le 1$ on $[a, b]_\beta \setminus \{0\}$, $f(a) \ne f(b)$,
and $D_\beta f = 0$ on $[a, b]_\beta \setminus \{0\}$, yet the left-hand side of
`[CHM, eq. (4.18)]` equals $|1/2 - 3/4| = 1/4 \ne 0$. -/
theorem chm_417_jump_counterexample (c₀ : ℝ) :
    let G := jacksonHalfNegOne 3 (by norm_num)
    let f := jumpCounterexampleFun c₀
    (∀ t ∈ G.gridSet \ {G.s₀}, f t ∈ Icc (0 : ℝ) 1) ∧
      f G.a = 0 ∧
      f G.b = 1 ∧
      f G.a ≠ f G.b ∧
      (∀ t ∈ G.gridSet \ {G.s₀}, G.betaDeriv f t = 0) ∧
      (1 / (2 * (G.b - G.a))) * G.betaIntegral (fun t ↦ f t + f (G.β t)) = 3 / 4 ∧
      |(f G.a + f G.b) / 2 -
          (1 / (2 * (G.b - G.a))) * G.betaIntegral (fun t ↦ f t + f (G.β t))| = 1 / 4 ∧
      |(f G.a + f G.b) / 2 -
          (1 / (2 * (G.b - G.a))) * G.betaIntegral (fun t ↦ f t + f (G.β t))| ≠ 0 := by
  dsimp only
  set G := jacksonHalfNegOne 3 (by norm_num)
  set f := jumpCounterexampleFun c₀
  have ha : G.a = -1 := jacksonHalfNegOne_a 3 (by norm_num)
  have hb : G.b = 3 := jacksonHalfNegOne_b 3 (by norm_num)
  have hs₀ : G.s₀ = 0 := jacksonHalfNegOne_s₀ 3 (by norm_num)
  have hba : G.b - G.a = 4 := by rw [ha, hb]; norm_num
  have hr_pos : ∀ k : ℕ, 0 < G.rightNode k := fun k ↦ by
    rw [jacksonHalfNegOne_rightNode]
    positivity
  have hl_neg : ∀ k : ℕ, G.leftNode k < 0 := fun k ↦ by
    rw [jacksonHalfNegOne_leftNode]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  have hf_right : ∀ k : ℕ, f (G.rightNode k) = 1 := fun k ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (hr_pos k) h
  have hf_left : ∀ k : ℕ, f (G.leftNode k) = 0 := fun k ↦ by
    have hnot : ¬ (0 < G.leftNode k) := not_lt.mpr (hl_neg k).le
    simp [f, jumpCounterexampleFun, hnot, hl_neg k]
  have hf_grid_Icc : ∀ t ∈ G.gridSet \ {G.s₀}, f t ∈ Icc (0 : ℝ) 1 := by
    rintro t ⟨(⟨k, rfl⟩ | ⟨k, rfl⟩) | hts, hne⟩
    · rw [hf_right]; exact ⟨zero_le_one, le_rfl⟩
    · rw [hf_left]; exact ⟨le_rfl, zero_le_one⟩
    · exact absurd hts hne
  have hfa : f G.a = 0 := by simpa using hf_left 0
  have hfb : f G.b = 1 := by simpa using hf_right 0
  have hdf_zero : ∀ t ∈ G.gridSet \ {G.s₀}, G.betaDeriv f t = 0 := by
    rintro t ⟨(⟨k, rfl⟩ | ⟨k, rfl⟩) | hts, hne⟩
    · rw [betaDeriv_def, ← rightNode_succ, hf_right k, hf_right (k + 1), sub_self, zero_div]
    · rw [betaDeriv_def, ← leftNode_succ, hf_left k, hf_left (k + 1), sub_self, zero_div]
    · exact absurd hts hne
  have hint_sum :
      Integrable (fun t ↦ f t + f (G.β t)) G.betaMeasure := by
    refine G.integrable_betaMeasure_of_bddOn_gridSet (max (2 : ℝ) |c₀ + c₀|) ?_
    rintro t ((⟨k, rfl⟩ | ⟨k, rfl⟩) | hts)
    · rw [← rightNode_succ, hf_right k, hf_right (k + 1)]
      exact le_trans (by norm_num) (le_max_left (2 : ℝ) |c₀ + c₀|)
    · rw [← leftNode_succ, hf_left k, hf_left (k + 1)]
      exact le_trans (by norm_num) (le_max_left (2 : ℝ) |c₀ + c₀|)
    · rw [mem_singleton_iff.mp hts, G.fix_s₀, hs₀]
      simp only [f, jumpCounterexampleFun, lt_irrefl, ↓reduceIte]
      exact le_max_right (2 : ℝ) |c₀ + c₀|
  have hval : (1 / (2 * (G.b - G.a))) * G.betaIntegral (fun t ↦ f t + f (G.β t)) = 3 / 4 := by
    rw [G.betaIntegral_eq_tsum hint_sum]
    have hr :
        (∑' k : ℕ, G.rightWeight k * (f (G.rightNode k) + f (G.β (G.rightNode k)))) = 6 := by
      have heq :
          (fun k : ℕ ↦ G.rightWeight k * (f (G.rightNode k) + f (G.β (G.rightNode k)))) =
            fun k : ℕ ↦ 2 * G.rightWeight k := by
        ext k
        rw [← rightNode_succ, hf_right k, hf_right (k + 1)]
        ring
      rw [heq, tsum_mul_left, G.tsum_rightWeight, hb, hs₀]
      norm_num
    have hl :
        (∑' k : ℕ, G.leftWeight k * (f (G.leftNode k) + f (G.β (G.leftNode k)))) = 0 := by
      have heq :
          (fun k : ℕ ↦ G.leftWeight k * (f (G.leftNode k) + f (G.β (G.leftNode k)))) = 0 := by
        ext k
        rw [← leftNode_succ, hf_left k, hf_left (k + 1)]
        simp
      rw [heq]
      change (∑' _ : ℕ, (0 : ℝ)) = 0
      rw [tsum_zero]
    rw [hr, hl, hba]
    norm_num
  refine ⟨hf_grid_Icc, hfa, hfb, by rw [hfa, hfb]; norm_num, hdf_zero, hval, ?_, ?_⟩
  · rw [hfa, hfb, hval]
    norm_num
  · rw [hfa, hfb, hval]
    norm_num

/-- Remark `rem:CHM-417` (`L1940-1964`): when $m \le f \le M$ on $[a, b]_\beta$,
$|D_\beta f| \le D$ on $[a, b]_\beta \setminus \{s_0\}$, the two orbit limits coincide
($\ell_a = \ell_b = \ell$), and $\Delta := f(b) - f(a) \ne 0$, setting $H := f + f \circ \beta$
and $h := D_\beta f$ yields
$\mathbb{E}_{P_\beta} h = \frac{\Delta}{b - a}$,
$\mathbb{E}_{P_\beta}(H h) = \frac{\Delta(f(a) + f(b))}{b - a}$,
and the exact covariance reduction
$\bigl|\frac{f(a) + f(b)}{2} - \frac{1}{2(b - a)} \int_a^b (f(t) + f(\beta(t)))\,d_\beta t\bigr| =
\frac{b - a}{2|\Delta|} |\mathrm{Cov}_{P_\beta}(H, h)| \le
\frac{2\kappa_\beta(M - m) D (b - a)}{|\Delta|} \le
\frac{(M - m) D (b - a)}{2|\Delta|}$
(as well as the cleared-denominator form without $|\Delta|$). -/
theorem chm_417_covariance_reduction {m M D ℓ : ℝ} {f : ℝ → ℝ}
    (hbdd_f : ∀ t ∈ G.gridSet, f t ∈ Icc m M)
    (hD : 0 ≤ D)
    (hbdd_df : ∀ t ∈ G.gridSet \ {G.s₀}, |G.betaDeriv f t| ≤ D)
    (hlim_r : Tendsto (fun k ↦ f (G.rightNode k)) atTop (𝓝 ℓ))
    (hlim_l : Tendsto (fun k ↦ f (G.leftNode k)) atTop (𝓝 ℓ))
    (hf_ne : f G.a ≠ f G.b) :
    let H : ℝ → ℝ := fun t ↦ f t + f (G.β t)
    let h : ℝ → ℝ := G.betaDeriv f
    let Δ : ℝ := f G.b - f G.a
    (∫ t, h t ∂G.betaProbMeasure = Δ / (G.b - G.a)) ∧
      (∫ t, H t * h t ∂G.betaProbMeasure = Δ * (f G.a + f G.b) / (G.b - G.a)) ∧
      |(f G.a + f G.b) / 2 - (1 / (2 * (G.b - G.a))) * G.betaIntegral H| =
        ((G.b - G.a) / (2 * |Δ|)) * |cov[H, h; G.betaProbMeasure]| ∧
      ((G.b - G.a) / (2 * |Δ|)) * |cov[H, h; G.betaProbMeasure]| ≤
        2 * G.betaKappa * (M - m) * D * (G.b - G.a) / |Δ| ∧
      2 * G.betaKappa * (M - m) * D * (G.b - G.a) / |Δ| ≤
        (1 / 2 : ℝ) * (M - m) * D * (G.b - G.a) / |Δ| ∧
      ((G.b - G.a) / 2) * |cov[H, h; G.betaProbMeasure]| ≤
        2 * G.betaKappa * (M - m) * D * (G.b - G.a) ∧
      2 * G.betaKappa * (M - m) * D * (G.b - G.a) ≤
        (1 / 2 : ℝ) * (M - m) * D * (G.b - G.a) := by
  dsimp only
  set H : ℝ → ℝ := fun t ↦ f t + f (G.β t)
  set h : ℝ → ℝ := G.betaDeriv f
  set Δ : ℝ := f G.b - f G.a
  obtain ⟨ℓb, ℓa, hrb, hla, hint_h, hint_Hh, hInt_h, hInt_Hh⟩ :=
    G.betaDeriv_telescoping ⟨D, hbdd_df⟩
  have hℓb : ℓb = ℓ := tendsto_nhds_unique hrb hlim_r
  have hℓa : ℓa = ℓ := tendsto_nhds_unique hla hlim_l
  subst hℓb
  have hℓeq : ℓa = ℓb := hℓa
  rw [hℓeq] at hInt_h hInt_Hh
  have hInt_h' : G.betaIntegral h = Δ := by linarith
  have hInt_Hh' : G.betaIntegral (H * h) = Δ * (f G.a + f G.b) := by
    have hfun : H * h = fun t ↦ (f t + f (G.β t)) * G.betaDeriv f t := rfl
    rw [hfun, hInt_Hh]
    ring
  have hEh : ∫ t, h t ∂G.betaProbMeasure = Δ / (G.b - G.a) := by
    rw [G.integral_betaProbMeasure_eq, hInt_h']
    ring
  have hEHh : ∫ t, H t * h t ∂G.betaProbMeasure = Δ * (f G.a + f G.b) / (G.b - G.a) := by
    have hfun : (fun t ↦ H t * h t) = H * h := rfl
    rw [hfun, G.integral_betaProbMeasure_eq, hInt_Hh']
    ring
  have hHbdd : ∀ t ∈ G.gridSet, H t ∈ Icc (2 * m) (2 * M) := by
    intro t ht
    obtain ⟨hm1, hM1⟩ := hbdd_f t ht
    obtain ⟨hm2, hM2⟩ := hbdd_f (G.β t) (G.mapsTo_beta_gridSet ht)
    exact ⟨by dsimp [H]; linarith, by dsimp [H]; linarith⟩
  have hhbdd : ∀ t ∈ G.gridSet, h t ∈ Icc (-D) D := by
    intro t ht
    rw [mem_Icc, ← abs_le]
    by_cases hts : t = G.s₀
    · subst hts; simp [h, hD]
    · exact hbdd_df t ⟨ht, hts⟩
  have hint_H_prob : Integrable H G.betaProbMeasure := by
    rw [G.integrable_betaProbMeasure_iff]
    refine G.integrable_betaMeasure_of_bddOn_gridSet (max |2 * m| |2 * M|) ?_
    intro t ht
    obtain ⟨h1, h2⟩ := hHbdd t ht
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (2 * m), le_max_left |2 * m| |2 * M|]
    · linarith [le_abs_self (2 * M), le_max_right |2 * m| |2 * M|]
  have hint_h_prob : Integrable h G.betaProbMeasure :=
    G.integrable_betaProbMeasure_iff.mpr hint_h
  have hint_Hh_prob : Integrable (H * h) G.betaProbMeasure :=
    G.integrable_betaProbMeasure_iff.mpr hint_Hh
  have hba_pos : 0 < G.b - G.a := sub_pos.mpr G.a_lt_b
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hf_ne.symm
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ_ne
  have hcov :
      cov[H, h; G.betaProbMeasure] =
        (2 * Δ / (G.b - G.a)) *
          ((f G.a + f G.b) / 2 - (1 / (2 * (G.b - G.a))) * G.betaIntegral H) := by
    rw [ProbabilityTheory.covariance_eq_sub_of_integrable_mul hint_H_prob hint_h_prob hint_Hh_prob]
    change (∫ t, H t * h t ∂G.betaProbMeasure) -
        (∫ t, H t ∂G.betaProbMeasure) * (∫ t, h t ∂G.betaProbMeasure) = _
    rw [hEHh, hEh, G.integral_betaProbMeasure_eq H]
    field_simp [hba_pos.ne']
  have hcov_id :
      |(f G.a + f G.b) / 2 - (1 / (2 * (G.b - G.a))) * G.betaIntegral H| =
        ((G.b - G.a) / (2 * |Δ|)) * |cov[H, h; G.betaProbMeasure]| := by
    rw [hcov, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hba_pos]
    field_simp [hba_pos.ne', hΔ_pos.ne']
  obtain ⟨_, _, _, _, hgruss1, hgruss2⟩ :=
    measure_sensitive_gruss_bounds (G.aemeasurable_betaProbMeasure H)
      (G.ae_Icc_of_forall_gridSet hHbdd) (G.aemeasurable_betaProbMeasure h)
      (G.ae_Icc_of_forall_gridSet hhbdd)
  rw [← betaKappa_def] at hgruss1 hgruss2
  have hgruss1' : |cov[H, h; G.betaProbMeasure]| ≤ 4 * G.betaKappa * (M - m) * D := by
    linarith [show G.betaKappa * (2 * M - 2 * m) * (D - -D) = 4 * G.betaKappa * (M - m) * D by ring]
  have hgruss2' : 4 * G.betaKappa * (M - m) * D ≤ (M - m) * D := by
    have h4 := mul_le_mul_of_nonneg_left hgruss2 (by norm_num : (0 : ℝ) ≤ 4)
    linarith [show G.betaKappa * (2 * M - 2 * m) * (D - -D) = 4 * G.betaKappa * (M - m) * D by ring,
      show (1 / 4 : ℝ) * (2 * M - 2 * m) * (D - -D) = (M - m) * D by ring]
  have hscale_div :
      ((G.b - G.a) / (2 * |Δ|)) * |cov[H, h; G.betaProbMeasure]| ≤
        2 * G.betaKappa * (M - m) * D * (G.b - G.a) / |Δ| := by
    calc ((G.b - G.a) / (2 * |Δ|)) * |cov[H, h; G.betaProbMeasure]|
        ≤ ((G.b - G.a) / (2 * |Δ|)) * (4 * G.betaKappa * (M - m) * D) :=
          mul_le_mul_of_nonneg_left hgruss1' (div_nonneg hba_pos.le (by positivity))
      _ = 2 * G.betaKappa * (M - m) * D * (G.b - G.a) / |Δ| := by ring
  have hscale_div2 :
      2 * G.betaKappa * (M - m) * D * (G.b - G.a) / |Δ| ≤
        (1 / 2 : ℝ) * (M - m) * D * (G.b - G.a) / |Δ| := by
    calc 2 * G.betaKappa * (M - m) * D * (G.b - G.a) / |Δ|
        = ((G.b - G.a) / (2 * |Δ|)) * (4 * G.betaKappa * (M - m) * D) := by ring
      _ ≤ ((G.b - G.a) / (2 * |Δ|)) * ((M - m) * D) :=
          mul_le_mul_of_nonneg_left hgruss2' (div_nonneg hba_pos.le (by positivity))
      _ = (1 / 2 : ℝ) * (M - m) * D * (G.b - G.a) / |Δ| := by ring
  have hcleared1 :
      ((G.b - G.a) / 2) * |cov[H, h; G.betaProbMeasure]| ≤
        2 * G.betaKappa * (M - m) * D * (G.b - G.a) := by
    calc ((G.b - G.a) / 2) * |cov[H, h; G.betaProbMeasure]|
        ≤ ((G.b - G.a) / 2) * (4 * G.betaKappa * (M - m) * D) :=
          mul_le_mul_of_nonneg_left hgruss1' (by linarith)
      _ = 2 * G.betaKappa * (M - m) * D * (G.b - G.a) := by ring
  have hcleared2 :
      2 * G.betaKappa * (M - m) * D * (G.b - G.a) ≤
        (1 / 2 : ℝ) * (M - m) * D * (G.b - G.a) := by
    calc 2 * G.betaKappa * (M - m) * D * (G.b - G.a)
        = ((G.b - G.a) / 2) * (4 * G.betaKappa * (M - m) * D) := by ring
      _ ≤ ((G.b - G.a) / 2) * ((M - m) * D) :=
          mul_le_mul_of_nonneg_left hgruss2' (by linarith)
      _ = (1 / 2 : ℝ) * (M - m) * D * (G.b - G.a) := by ring
  exact ⟨hEh, hEHh, hcov_id, hscale_div, hscale_div2, hcleared1, hcleared2⟩

/-! ### Remark `rem:RS-sharpness`: Universal $1/2$ sharpness witness and `[CHM, Thm. 4.5]`
equality-example discrepancy -/

/-- Remark `rem:RS-sharpness` (`L1974-1992`): on $\beta(t) = t/2$ over $[-1, 1]$ with $u(t) = |t|$
($L = 1$) and $f(t) = \mathrm{sgn}(t)$ ($m = -1$, $M = 1$), the centred Riemann--Stieltjes
$\beta$-integral equals $2 = \frac{1}{2} L (M - m) (b - a)$, proving that the universal
constant $1/2$ in Theorem `thm:RS-beta-gruss-centred` cannot be improved over all admissible
grids. -/
theorem rs_universal_half_sharp_witness :
    let G := jacksonHalfUnit
    let u : ℝ → ℝ := fun t ↦ |t|
    let f : ℝ → ℝ := Real.sign
    (0 ≤ (1 : ℝ) ∧ ∀ x ∈ G.gridSet, |u x - u (G.β x)| ≤ 1 * |x - G.β x|) ∧
      (∀ x : ℝ, f x ∈ Icc (-1 : ℝ) 1) ∧
      ((∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1)))) +
        (∑' k : ℕ, (u (G.leftNode (k + 1)) - u (G.leftNode k)))) = 0 ∧
      ((∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1))) * f (G.rightNode k)) +
        (∑' k : ℕ, (u (G.leftNode (k + 1)) - u (G.leftNode k)) * f (G.leftNode k))) = 2 ∧
      |((∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1))) * f (G.rightNode k)) +
          (∑' k : ℕ, (u (G.leftNode (k + 1)) - u (G.leftNode k)) * f (G.leftNode k))) -
        (((∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1)))) +
            (∑' k : ℕ, (u (G.leftNode (k + 1)) - u (G.leftNode k)))) / (G.b - G.a)) *
          G.betaIntegral f| = 2 ∧
      (2 : ℝ) = (1 / 2 : ℝ) * 1 * (1 - (-1)) * (G.b - G.a) := by
  dsimp only
  set G := jacksonHalfUnit
  set u : ℝ → ℝ := fun t ↦ |t|
  set f : ℝ → ℝ := Real.sign
  have hba : G.b - G.a = 2 := by
    rw [jacksonHalfUnit_b, jacksonHalfUnit_a]; norm_num
  have hlip : 0 ≤ (1 : ℝ) ∧ ∀ x ∈ G.gridSet, |u x - u (G.β x)| ≤ 1 * |x - G.β x| :=
    ⟨zero_le_one, fun x _ ↦ by simpa [u] using abs_abs_sub_abs_le_abs_sub x (G.β x)⟩
  have hfbdd : ∀ x : ℝ, f x ∈ Icc (-1 : ℝ) 1 := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [f, Real.sign_of_neg hx]
    · simp [f]
    · simp [f, Real.sign_of_pos hx]
  have hr_node : ∀ k : ℕ, G.rightNode k = (1 / 2 : ℝ) ^ k := jacksonHalfUnit_rightNode
  have hl_node : ∀ k : ℕ, G.leftNode k = -((1 / 2 : ℝ) ^ k) := jacksonHalfUnit_leftNode
  have hr_inc : ∀ k : ℕ, u (G.rightNode k) - u (G.rightNode (k + 1)) = (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hnn : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ n := fun n ↦ pow_nonneg (by norm_num) n
    dsimp only [u]
    rw [hr_node, hr_node, abs_of_nonneg (hnn k), abs_of_nonneg (hnn (k + 1)), pow_succ]
    ring
  have hl_inc : ∀ k : ℕ, u (G.leftNode (k + 1)) - u (G.leftNode k) = -((1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    have hnn : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ n := fun n ↦ pow_nonneg (by norm_num) n
    dsimp only [u]
    rw [hl_node, hl_node, abs_neg, abs_neg, abs_of_nonneg (hnn (k + 1)),
      abs_of_nonneg (hnn k), pow_succ]
    ring
  have hgeom_half : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_succ]; ring
    rw [heq, tsum_mul_left, (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_eq]
    norm_num
  have hmass :
      ((∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1)))) +
        (∑' k : ℕ, (u (G.leftNode (k + 1)) - u (G.leftNode k)))) = 0 := by
    simp_rw [hr_inc, hl_inc, tsum_neg, hgeom_half]
    ring
  have hr_sign : ∀ k : ℕ, f (G.rightNode k) = 1 := fun k ↦ by
    rw [hr_node]
    exact Real.sign_of_pos (pow_pos (by norm_num) k)
  have hl_sign : ∀ k : ℕ, f (G.leftNode k) = -1 := fun k ↦ by
    rw [hl_node]
    exact Real.sign_of_neg (neg_lt_zero.mpr (pow_pos (by norm_num) k))
  have hint :
      ((∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1))) * f (G.rightNode k)) +
        (∑' k : ℕ, (u (G.leftNode (k + 1)) - u (G.leftNode k)) * f (G.leftNode k))) = 2 := by
    simp_rw [hr_inc, hl_inc, hr_sign, hl_sign, mul_one, mul_neg_one, neg_neg, hgeom_half]
    norm_num
  refine ⟨hlip, hfbdd, hmass, hint, ?_, ?_⟩
  · rw [hint, hmass]
    norm_num
  · rw [hba]
    norm_num

/-- Remark `rem:RS-sharpness` (`L1994-2013`): for $\beta(t) = t/2$ on $[-1, 3]$ with midpoint
$c = (a + b)/2 = 1$, $u(x) = |x - 1|$, and $f(x) = \mathrm{sgn}(x - 1)$, the right orbit crosses
$c = 1$ between $k = 1$ and $k = 2$, so the left-orbit contribution is $1$, the right-orbit
contribution is $\frac{3}{2} + \frac{1}{4} + \sum_{k=2}^{\infty} \frac{3}{2^{k+1}} = \frac{5}{2}$,
and the centred Riemann--Stieltjes expression equals $7/2 \ne 4 = b - a$, refuting the printed
equality calculation in `[CHM, Thm. 4.5]`. -/
theorem chm_45_equality_example_discrepancy :
    let G := jacksonHalfNegOne 3 (by norm_num)
    let c : ℝ := (G.a + G.b) / 2
    let u : ℝ → ℝ := fun x ↦ |x - c|
    let f : ℝ → ℝ := fun x ↦ Real.sign (x - c)
    c = 1 ∧
      ((∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1)))) +
        (∑' k : ℕ, (u (G.leftNode (k + 1)) - u (G.leftNode k)))) = 0 ∧
      (∑' k : ℕ, (u (G.leftNode (k + 1)) - u (G.leftNode k)) * f (G.leftNode k)) = 1 ∧
      (∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1))) * f (G.rightNode k)) = 5 / 2 ∧
      |((∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1))) * f (G.rightNode k)) +
          (∑' k : ℕ, (u (G.leftNode (k + 1)) - u (G.leftNode k)) * f (G.leftNode k))) -
        (((∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1)))) +
            (∑' k : ℕ, (u (G.leftNode (k + 1)) - u (G.leftNode k)))) / (G.b - G.a)) *
          G.betaIntegral f| = 7 / 2 ∧
      (7 / 2 : ℝ) ≠ G.b - G.a := by
  dsimp only
  set G := jacksonHalfNegOne 3 (by norm_num)
  have hc : (G.a + G.b) / 2 = 1 := by
    rw [jacksonHalfNegOne_a, jacksonHalfNegOne_b]; norm_num
  have hba : G.b - G.a = 4 := by
    rw [jacksonHalfNegOne_b, jacksonHalfNegOne_a]; norm_num
  set c : ℝ := (G.a + G.b) / 2
  set u : ℝ → ℝ := fun x ↦ |x - c|
  set f : ℝ → ℝ := fun x ↦ Real.sign (x - c)
  have hu_eq : ∀ x : ℝ, u x = |x - 1| := fun x ↦ by simp [u, c, hc]
  have hf_eq : ∀ x : ℝ, f x = Real.sign (x - 1) := fun x ↦ by simp [f, c, hc]
  have hr_node : ∀ k : ℕ, G.rightNode k = 3 * (1 / 2 : ℝ) ^ k :=
    jacksonHalfNegOne_rightNode 3 (by norm_num)
  have hl_node : ∀ k : ℕ, G.leftNode k = -((1 / 2 : ℝ) ^ k) :=
    jacksonHalfNegOne_leftNode 3 (by norm_num)
  have hgeom_half : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_succ]; ring
    rw [heq, tsum_mul_left, (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_eq]
    norm_num
  have hl_inc : ∀ k : ℕ, u (G.leftNode (k + 1)) - u (G.leftNode k) = -((1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    have hnn : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ n := fun n ↦ pow_nonneg (by norm_num) n
    rw [hu_eq, hu_eq, hl_node, hl_node]
    have h1 : |-((1 / 2 : ℝ) ^ (k + 1)) - 1| = 1 + (1 / 2 : ℝ) ^ (k + 1) := by
      rw [abs_of_neg (by linarith [hnn (k + 1)])]; ring
    have h2 : |-((1 / 2 : ℝ) ^ k) - 1| = 1 + (1 / 2 : ℝ) ^ k := by
      rw [abs_of_neg (by linarith [hnn k])]; ring
    rw [h1, h2, pow_succ]
    ring
  have hl_sign : ∀ k : ℕ, f (G.leftNode k) = -1 := fun k ↦ by
    rw [hf_eq, hl_node]
    exact Real.sign_of_neg (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k])
  have hl_contrib :
      (∑' k : ℕ, (u (G.leftNode (k + 1)) - u (G.leftNode k)) * f (G.leftNode k)) = 1 := by
    simp_rw [hl_inc, hl_sign, mul_neg_one, neg_neg, hgeom_half]
  have hr_ge2_le : ∀ k : ℕ, 3 * (1 / 2 : ℝ) ^ (k + 2) ≤ 3 / 4 := by
    intro k
    have hpow : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hr_inc_ge2 : ∀ k : ℕ,
      u (G.rightNode (k + 2)) - u (G.rightNode (k + 3)) = -3 * (1 / 2 : ℝ) ^ (k + 3) := by
    intro k
    rw [hu_eq, hu_eq, hr_node, hr_node]
    have h1 : |3 * (1 / 2 : ℝ) ^ (k + 2) - 1| = 1 - 3 * (1 / 2 : ℝ) ^ (k + 2) := by
      rw [abs_of_neg (by linarith [hr_ge2_le k])]; ring
    have h2 : |3 * (1 / 2 : ℝ) ^ (k + 3) - 1| = 1 - 3 * (1 / 2 : ℝ) ^ (k + 3) := by
      rw [abs_of_neg (by linarith [hr_ge2_le (k + 1)])]; ring
    rw [h1, h2, show k + 3 = (k + 2) + 1 by omega, pow_succ]
    ring
  have hr_sign_ge2 : ∀ k : ℕ, f (G.rightNode (k + 2)) = -1 := fun k ↦ by
    rw [hf_eq, hr_node]
    exact Real.sign_of_neg (by linarith [hr_ge2_le k])
  have hsum_r_inc :
      Summable (fun k : ℕ ↦ u (G.rightNode k) - u (G.rightNode (k + 1))) := by
    rw [← summable_nat_add_iff 2]
    have heq :
        (fun k : ℕ ↦ u (G.rightNode (k + 2)) - u (G.rightNode (k + 3))) =
          fun k : ℕ ↦ (-3 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k
      rw [hr_inc_ge2 k, show k + 3 = k + 2 + 1 by omega, pow_add]
      ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hr_mass : (∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1)))) = 1 := by
    rw [← hsum_r_inc.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    have ht0 : u (G.rightNode 0) - u (G.rightNode 1) = 3 / 2 := by
      rw [hu_eq, hu_eq, hr_node 0, hr_node 1]; norm_num
    have ht1 : u (G.rightNode 1) - u (G.rightNode 2) = 1 / 4 := by
      rw [hu_eq, hu_eq, hr_node 1, hr_node 2]; norm_num
    have htail :
        (∑' k : ℕ, (u (G.rightNode (k + 2)) - u (G.rightNode (k + 2 + 1)))) = -3 / 4 := by
      have heq :
          (fun k : ℕ ↦ u (G.rightNode (k + 2)) - u (G.rightNode (k + 2 + 1))) =
            fun k : ℕ ↦ (-3 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
        ext k
        rw [show k + 2 + 1 = k + 3 by omega, hr_inc_ge2 k, pow_add]
        ring
      rw [heq, tsum_mul_left, (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_eq]
      norm_num
    rw [ht0, ht1, htail]
    norm_num
  have hmass :
      ((∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1)))) +
        (∑' k : ℕ, (u (G.leftNode (k + 1)) - u (G.leftNode k)))) = 0 := by
    simp_rw [hl_inc, tsum_neg, hgeom_half]
    rw [hr_mass]
    norm_num
  have hsum_r_prod :
      Summable (fun k : ℕ ↦ (u (G.rightNode k) - u (G.rightNode (k + 1))) * f (G.rightNode k)) := by
    rw [← summable_nat_add_iff 2]
    have heq :
        (fun k : ℕ ↦ (u (G.rightNode (k + 2)) - u (G.rightNode (k + 2 + 1))) *
            f (G.rightNode (k + 2))) =
          fun k : ℕ ↦ (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k
      rw [show k + 2 + 1 = k + 3 by omega, hr_inc_ge2 k, hr_sign_ge2 k, pow_add]
      ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hr_contrib :
      (∑' k : ℕ, (u (G.rightNode k) - u (G.rightNode (k + 1))) * f (G.rightNode k)) = 5 / 2 := by
    rw [← hsum_r_prod.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    have ht0 : (u (G.rightNode 0) - u (G.rightNode 1)) * f (G.rightNode 0) = 3 / 2 := by
      rw [hu_eq, hu_eq, hf_eq, hr_node 0, hr_node 1]
      have hs : Real.sign (3 * (1 / 2 : ℝ) ^ 0 - 1) = 1 := Real.sign_of_pos (by norm_num)
      rw [hs]
      norm_num
    have ht1 : (u (G.rightNode 1) - u (G.rightNode 2)) * f (G.rightNode 1) = 1 / 4 := by
      rw [hu_eq, hu_eq, hf_eq, hr_node 1, hr_node 2]
      have hs : Real.sign (3 * (1 / 2 : ℝ) ^ 1 - 1) = 1 := Real.sign_of_pos (by norm_num)
      rw [hs]
      norm_num
    have htail :
        (∑' k : ℕ, (u (G.rightNode (k + 2)) - u (G.rightNode (k + 2 + 1))) *
            f (G.rightNode (k + 2))) = 3 / 4 := by
      have heq :
          (fun k : ℕ ↦ (u (G.rightNode (k + 2)) - u (G.rightNode (k + 2 + 1))) *
              f (G.rightNode (k + 2))) =
            fun k : ℕ ↦ (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
        ext k
        rw [show k + 2 + 1 = k + 3 by omega, hr_inc_ge2 k, hr_sign_ge2 k, pow_add]
        ring
      rw [heq, tsum_mul_left, (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_eq]
      norm_num
    rw [ht0, ht1, htail]
    norm_num
  refine ⟨hc, hmass, hl_contrib, hr_contrib, ?_, ?_⟩
  · rw [hr_contrib, hl_contrib, hmass]
    norm_num
  · rw [hba]
    norm_num

end BetaGrid

end Papers.arxiv_2607_06439
