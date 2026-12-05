module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Zabolotnii, "Parametrically Adaptive
   Transition Polynomial: a Signed-Parity Continuous-alpha Extension of Kunchenko Stochastic
   Polynomials", arXiv:2605.14610 (v5), https://arxiv.org/abs/2605.14610v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Kurtosis
public import Papers.arxiv_2605_14610.Efficiency

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital

/-!
# Second-Order Degeneracy Limit at $\alpha = 1/2$ and PATP-2 Newton Solver

Formalization of the second-order L'Hôpital limit of the closed-form variance reduction
coefficient $g_2(\alpha)$ as $\alpha \to 1/2$ (§4.3), the smoothed signed-parity fractional power
$\tilde g_p^-(x; \varepsilon)$, the normal-equation Newton step of Algorithm 1 (§5.1), and excess
kurtosis compatibility of `arXiv:2605.14610v5`.

## Main declarations

- `Papers.arxiv_2605_14610.g2Rational`,
  `Papers.arxiv_2605_14610.tendsto_g2Rational_nhdsWithin_one`,
  `Papers.arxiv_2605_14610.tendsto_g2ClosedForm_nhdsWithin_half`.
- `Papers.arxiv_2605_14610.smoothedFracPower`,
  `Papers.arxiv_2605_14610.smoothedFracPower_zero_eps`,
  `Papers.arxiv_2605_14610.hasDerivAt_smoothedFracPower`.
- `Papers.arxiv_2605_14610.patp2EmpiricalScore`,
  `Papers.arxiv_2605_14610.patp2EmpiricalScore_hasDerivAt`,
  `Papers.arxiv_2605_14610.patp2EmpiricalScoreDeriv`,
  `Papers.arxiv_2605_14610.patp2EmpiricalScoreDeriv_eq_neg_quadForm`,
  `Papers.arxiv_2605_14610.patp2EmpiricalScoreDeriv_neg`.
- `Papers.arxiv_2605_14610.excessKurtosis`,
  `Papers.arxiv_2605_14610.excessKurtosis_eq_probabilityTheory`.

## Source correspondence

- `sec2_background.tex`:
  - `\label{eq:g2-standardized}` (§2.3): `excessKurtosis`,
    `excessKurtosis_eq_probabilityTheory`.
- `sec4_efficiency.tex`:
  - `\label{eq:det-degenerate}` (§4.3): `g2Rational`, `tendsto_g2Rational_nhdsWithin_one`,
    `tendsto_g2ClosedForm_nhdsWithin_half`.
- `sec5_algorithms.tex`:
  - `\label{eq:patp-score}`, `\label{alg:patp-full}`:
    `smoothedFracPower`, `smoothedFracPower_zero_eps`, `hasDerivAt_smoothedFracPower`,
    `patp2EmpiricalScore`, `patp2EmpiricalScore_hasDerivAt`, `patp2EmpiricalScoreDeriv`,
    `patp2EmpiricalScoreDeriv_eq_neg_quadForm`, `patp2EmpiricalScoreDeriv_neg`.

## Formalization notes

- In `sec4_efficiency.tex` (§4.3, p. 11, lines 274 and 348), the manuscript states that
  $\lim_{\alpha \to 1/2} g_2(\alpha) = 1$ by L'Hôpital's rule. Because both the values and first
  derivatives of the numerator and denominator vanish at $\alpha = 1/2$ ($p = 1$), two applications
  of L'Hôpital's rule yield
  $\lim_{\alpha \to 1/2} g_2(\alpha) = N_2 / (N_2 + 2 R_1^2) \le 1$, which equals $1$ if and only
  if $R_1 = \nu_{p+1}'(1) - c_2 - c_2 \nu_{p-1}'(1) = 0$ (consistent with Figure 2 of the
  manuscript; see `TopographicAndExamples.lean` for an explicit counterexample on
  $\mathrm{Uniform}(-1, 1)$ and `Papers/arxiv_2605_14610/README.md` (## Formalization Notes)).
-/

@[expose] public section

namespace Papers.arxiv_2605_14610

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology

/-! ### Second-order L'Hôpital limit at $\alpha = 1/2$ ($p = 1$) -/

/-- Abstract rational expression for $g_2$ as a function of $p$ and the four moments
$(\nu_{p-1}, \nu_{p+1}, \nu_{2p}, \sigma_p)$. -/
noncomputable def g2Rational (c₂ νm νp ν2p σp p : ℝ) : ℝ :=
  (c₂ * (ν2p - σp ^ 2) - νp ^ 2) /
    (c₂ * ((ν2p - σp ^ 2) - 2 * p * νp * νm + p ^ 2 * c₂ * νm ^ 2))

/-- Definitional unfolding of `g2Rational`. -/
theorem g2Rational_def (c₂ νm νp ν2p σp p : ℝ) :
    g2Rational c₂ νm νp ν2p σp p =
      (c₂ * (ν2p - σp ^ 2) - νp ^ 2) /
        (c₂ * ((ν2p - σp ^ 2) - 2 * p * νp * νm + p ^ 2 * c₂ * νm ^ 2)) := rfl

private lemma hasDerivAt_g2Rational_num {c₂ : ℝ} {νp ν2p σp νp' ν2p' σp' : ℝ → ℝ} {p : ℝ}
    (hνp : HasDerivAt νp (νp' p) p)
    (hν2p : HasDerivAt ν2p (ν2p' p) p)
    (hσp : HasDerivAt σp (σp' p) p) :
    HasDerivAt (fun t ↦ c₂ * (ν2p t - (σp t) ^ 2) - (νp t) ^ 2)
      (c₂ * (ν2p' p - 2 * σp p * σp' p) - 2 * νp p * νp' p) p := by
  have hσ2 : HasDerivAt (fun t ↦ (σp t) ^ 2) (2 * σp p * σp' p) p := by
    have h := (hasDerivAt_pow 2 (σp p)).comp p hσp
    refine h.congr_deriv ?_
    ring
  have hνp2 : HasDerivAt (fun t ↦ (νp t) ^ 2) (2 * νp p * νp' p) p := by
    have h := (hasDerivAt_pow 2 (νp p)).comp p hνp
    refine h.congr_deriv ?_
    ring
  exact ((hν2p.sub hσ2).const_mul c₂).sub hνp2

private lemma hasDerivAt_g2Rational_num_deriv (c₂ : ℝ) {νp σp νp' ν2p' σp' : ℝ → ℝ}
    {νp'' ν2p'' σp'' : ℝ} {p : ℝ}
    (hνp : HasDerivAt νp (νp' p) p) (hνp' : HasDerivAt νp' νp'' p)
    (hν2p' : HasDerivAt ν2p' ν2p'' p)
    (hσp : HasDerivAt σp (σp' p) p) (hσp' : HasDerivAt σp' σp'' p) :
    HasDerivAt (fun t ↦ c₂ * (ν2p' t - 2 * σp t * σp' t) - 2 * νp t * νp' t)
      (c₂ * (ν2p'' - (2 * σp' p * σp' p + 2 * σp p * σp'')) -
        (2 * νp' p * νp' p + 2 * νp p * νp'')) p := by
  have h1 : HasDerivAt (fun t ↦ 2 * σp t * σp' t)
      (2 * σp' p * σp' p + 2 * σp p * σp'') p := by
    have h := (hσp.const_mul 2).mul hσp'
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun t ↦ 2 * νp t * νp' t)
      (2 * νp' p * νp' p + 2 * νp p * νp'') p := by
    have h := (hνp.const_mul 2).mul hνp'
    refine h.congr_deriv ?_
    ring
  exact ((hν2p'.sub h1).const_mul c₂).sub h2

private lemma hasDerivAt_g2Rational_gap (c₂ : ℝ) {νm νp νm' νp' : ℝ → ℝ} {p : ℝ}
    (hνm : HasDerivAt νm (νm' p) p) (hνp : HasDerivAt νp (νp' p) p) :
    HasDerivAt (fun t ↦ (νp t - t * c₂ * νm t) ^ 2)
      (2 * (νp p - p * c₂ * νm p) * (νp' p - (c₂ * νm p + p * c₂ * νm' p))) p := by
  have htc : HasDerivAt (fun t : ℝ ↦ t * c₂) c₂ p := by
    simpa using (hasDerivAt_id' p).mul_const c₂
  have hprod : HasDerivAt (fun t ↦ t * c₂ * νm t) (c₂ * νm p + p * c₂ * νm' p) p :=
    htc.mul hνm
  have hbase : HasDerivAt (fun t ↦ νp t - t * c₂ * νm t)
      (νp' p - (c₂ * νm p + p * c₂ * νm' p)) p := hνp.sub hprod
  have h : HasDerivAt (fun t ↦ (νp t - t * c₂ * νm t) * (νp t - t * c₂ * νm t))
      ((νp' p - (c₂ * νm p + p * c₂ * νm' p)) * (νp p - p * c₂ * νm p) +
        (νp p - p * c₂ * νm p) * (νp' p - (c₂ * νm p + p * c₂ * νm' p))) p :=
    hbase.mul hbase
  simpa only [sq] using h.congr_deriv (by ring)

private lemma hasDerivAt_g2Rational_gap_deriv (c₂ : ℝ) {νm νp νm' νp' : ℝ → ℝ}
    {νm'' νp'' : ℝ} {p : ℝ}
    (hνm : HasDerivAt νm (νm' p) p) (hνm' : HasDerivAt νm' νm'' p)
    (hνp : HasDerivAt νp (νp' p) p) (hνp' : HasDerivAt νp' νp'' p) :
    HasDerivAt
      (fun t ↦ 2 * (νp t - t * c₂ * νm t) * (νp' t - (c₂ * νm t + t * c₂ * νm' t)))
      (2 * (νp' p - (c₂ * νm p + p * c₂ * νm' p)) *
          (νp' p - (c₂ * νm p + p * c₂ * νm' p)) +
        2 * (νp p - p * c₂ * νm p) *
          (νp'' - (c₂ * νm' p + (c₂ * νm' p + p * c₂ * νm'')))) p := by
  have htc : HasDerivAt (fun t : ℝ ↦ t * c₂) c₂ p := by
    simpa using (hasDerivAt_id' p).mul_const c₂
  have h1 : HasDerivAt (fun t ↦ νp t - t * c₂ * νm t)
      (νp' p - (c₂ * νm p + p * c₂ * νm' p)) p := hνp.sub (htc.mul hνm)
  have h2 : HasDerivAt (fun t ↦ νp' t - (c₂ * νm t + t * c₂ * νm' t))
      (νp'' - (c₂ * νm' p + (c₂ * νm' p + p * c₂ * νm''))) p :=
    hνp'.sub ((hνm.const_mul c₂).add (htc.mul hνm'))
  have h := (h1.const_mul 2).mul h2
  refine h.congr_deriv ?_
  ring

private lemma second_order_lhopital_nhdsNE {N N' D D' : ℝ → ℝ} {L₁ L₂ : ℝ}
    (hN1 : N 1 = 0) (hD1 : D 1 = 0) (hN'1 : N' 1 = 0) (hD'1 : D' 1 = 0)
    (hN : ∀ᶠ t in 𝓝 1, HasDerivAt N (N' t) t) (hN' : HasDerivAt N' L₁ 1)
    (hD : ∀ᶠ t in 𝓝 1, HasDerivAt D (D' t) t) (hD' : HasDerivAt D' L₂ 1)
    (hL₂ : L₂ ≠ 0) :
    Tendsto (fun t ↦ N t / D t) (𝓝[≠] 1) (𝓝 (L₁ / L₂)) := by
  have hsl_N : Tendsto (fun c ↦ N' c / (c - 1)) (𝓝[≠] 1) (𝓝 L₁) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hN'
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c _
    simp [slope_def_field, hN'1]
  have hsl_D : Tendsto (fun c ↦ D' c / (c - 1)) (𝓝[≠] 1) (𝓝 L₂) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hD'
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c _
    simp [slope_def_field, hD'1]
  have hratio : Tendsto (fun c ↦ N' c / D' c) (𝓝[≠] 1) (𝓝 (L₁ / L₂)) := by
    have hdiv := hsl_N.div hsl_D hL₂
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc
    exact div_div_div_cancel_right₀ hc1 _ _
  have hD'_ne : ∀ᶠ c in 𝓝[≠] 1, D' c ≠ 0 := by
    have hne := hsl_D.eventually_ne hL₂
    filter_upwards [hne, self_mem_nhdsWithin] with c hc _
    exact left_ne_zero_of_mul hc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hN.and hD)
  obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhdsWithin_iff.mp hD'_ne
  set r : ℝ := min δ δ'
  have hr : 0 < r := lt_min hδ hδ'
  have hN_cont : ContinuousAt N 1 := (hN.self_of_nhds).continuousAt
  have hD_cont : ContinuousAt D 1 := (hD.self_of_nhds).continuousAt
  have h_left : Tendsto (fun t ↦ N t / D t) (𝓝[<] 1) (𝓝 (L₁ / L₂)) := by
    refine HasDerivAt.lhopital_zero_left_on_Ioo (sub_lt_self 1 hr)
      (fun x hx ↦ (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
        exact lt_of_lt_of_le (by linarith [hx.1]) (min_le_left _ _))).1)
      (fun x hx ↦ (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
        exact lt_of_lt_of_le (by linarith [hx.1]) (min_le_left _ _))).2)
      (fun x hx ↦ hball' ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
        exact lt_of_lt_of_le (by linarith [hx.1]) (min_le_right _ _), hx.2.ne⟩)
      (hN1 ▸ hN_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (hD1 ▸ hD_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (hratio.mono_left (nhdsWithin_mono _ fun x hx ↦ ne_of_lt hx))
  have h_right : Tendsto (fun t ↦ N t / D t) (𝓝[>] 1) (𝓝 (L₁ / L₂)) := by
    refine HasDerivAt.lhopital_zero_right_on_Ioo (lt_add_of_pos_right 1 hr)
      (fun x hx ↦ (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        exact lt_of_lt_of_le (by linarith [hx.2]) (min_le_left _ _))).1)
      (fun x hx ↦ (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        exact lt_of_lt_of_le (by linarith [hx.2]) (min_le_left _ _))).2)
      (fun x hx ↦ hball' ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        exact lt_of_lt_of_le (by linarith [hx.2]) (min_le_right _ _), hx.1.ne'⟩)
      (hN1 ▸ hN_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (hD1 ▸ hD_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (hratio.mono_left (nhdsWithin_mono _ fun x hx ↦ ne_of_gt hx))
  rw [← nhdsLT_sup_nhdsGT]
  exact h_left.sup h_right

/-- Second-order L'Hôpital limit at the degenerate point $p = 1$:
for twice-differentiable moment curves $\nu_{p-1}(p), \nu_{p+1}(p), \nu_{2p}(p), \sigma_p(p)$
satisfying the midpoint identities $\nu_{p-1}(1) = 1$, $\nu_{p+1}(1) = \nu_{2p}(1) = c_2$,
$\sigma_p(1) = 0$, and $\nu_{2p}'(1) = 2 \nu_{p+1}'(1)$, both the numerator and denominator of
$g_2$ have double roots at $p = 1$, and
$$\lim_{p \to 1,\, p \ne 1} g_2(p) = \frac{N_2}{N_2 + 2 R_1^2},$$
where $N_2 = c_2(\nu_{2p}''(1) - 2 \sigma_p'(1)^2) - 2 \nu_{p+1}'(1)^2 - 2 c_2 \nu_{p+1}''(1)$
and $R_1 = \nu_{p+1}'(1) - c_2 - c_2 \nu_{p-1}'(1)$. -/
theorem tendsto_g2Rational_nhdsWithin_one {c₂ : ℝ} {νm νp ν2p σp νm' νp' ν2p' σp' : ℝ → ℝ}
    {νm'' νp'' ν2p'' σp'' : ℝ}
    (hνm1 : νm 1 = 1) (hνp1 : νp 1 = c₂) (hν2p1 : ν2p 1 = c₂) (hσp1 : σp 1 = 0)
    (hderiv_rel : ν2p' 1 = 2 * νp' 1)
    (hνm : ∀ᶠ t in 𝓝 1, HasDerivAt νm (νm' t) t) (hνm' : HasDerivAt νm' νm'' 1)
    (hνp : ∀ᶠ t in 𝓝 1, HasDerivAt νp (νp' t) t) (hνp' : HasDerivAt νp' νp'' 1)
    (hν2p : ∀ᶠ t in 𝓝 1, HasDerivAt ν2p (ν2p' t) t) (hν2p' : HasDerivAt ν2p' ν2p'' 1)
    (hσp : ∀ᶠ t in 𝓝 1, HasDerivAt σp (σp' t) t) (hσp' : HasDerivAt σp' σp'' 1)
    (hN₂ : 0 < c₂ * (ν2p'' - 2 * (σp' 1) ^ 2) - (2 * (νp' 1) ^ 2 + 2 * c₂ * νp'')) :
    let N₂ := c₂ * (ν2p'' - 2 * (σp' 1) ^ 2) - (2 * (νp' 1) ^ 2 + 2 * c₂ * νp'')
    let R₁ := νp' 1 - c₂ - c₂ * νm' 1
    Tendsto (fun p ↦ g2Rational c₂ (νm p) (νp p) (ν2p p) (σp p) p) (𝓝[≠] 1)
      (𝓝 (N₂ / (N₂ + 2 * R₁ ^ 2))) := by
  intro N₂ R₁
  let N : ℝ → ℝ := fun t ↦ c₂ * (ν2p t - (σp t) ^ 2) - (νp t) ^ 2
  let N' : ℝ → ℝ := fun t ↦ c₂ * (ν2p' t - 2 * σp t * σp' t) - 2 * νp t * νp' t
  let G : ℝ → ℝ := fun t ↦ (νp t - t * c₂ * νm t) ^ 2
  let G' : ℝ → ℝ := fun t ↦
    2 * (νp t - t * c₂ * νm t) * (νp' t - (c₂ * νm t + t * c₂ * νm' t))
  let D : ℝ → ℝ := fun t ↦ N t + G t
  let D' : ℝ → ℝ := fun t ↦ N' t + G' t
  have hrat_eq : (fun t ↦ g2Rational c₂ (νm t) (νp t) (ν2p t) (σp t) t) = fun t ↦ N t / D t := by
    ext t
    rw [g2Rational_def]
    dsimp only [N, D, G]
    congr 1
    ring
  rw [hrat_eq]
  have hN1 : N 1 = 0 := by
    dsimp only [N]; rw [hν2p1, hσp1, hνp1]; ring
  have hG1 : G 1 = 0 := by
    dsimp only [G]; rw [hνp1, hνm1]; ring
  have hD1 : D 1 = 0 := by
    dsimp only [D]; rw [hN1, hG1, add_zero]
  have hN'1 : N' 1 = 0 := by
    dsimp only [N']; rw [hderiv_rel, hσp1, hνp1]; ring
  have hG'1 : G' 1 = 0 := by
    dsimp only [G']; rw [hνp1, hνm1]; ring
  have hD'1 : D' 1 = 0 := by
    dsimp only [D']; rw [hN'1, hG'1, add_zero]
  have hN_deriv : ∀ᶠ t in 𝓝 1, HasDerivAt N (N' t) t := by
    filter_upwards [hνp.and (hν2p.and hσp)] with t ⟨hp, h2p, hsp⟩
    exact hasDerivAt_g2Rational_num hp h2p hsp
  have hD_deriv : ∀ᶠ t in 𝓝 1, HasDerivAt D (D' t) t := by
    filter_upwards [hνm.and (hνp.and (hν2p.and hσp))] with t ⟨hm, hp, h2p, hsp⟩
    exact (hasDerivAt_g2Rational_num hp h2p hsp).add (hasDerivAt_g2Rational_gap c₂ hm hp)
  have hN'_deriv : HasDerivAt N' N₂ 1 := by
    have h1 := hasDerivAt_g2Rational_num_deriv c₂ hνp.self_of_nhds hνp' hν2p'
      hσp.self_of_nhds hσp'
    refine h1.congr_deriv ?_
    dsimp only [N₂]
    rw [hσp1, hνp1]
    ring
  have hD'_deriv : HasDerivAt D' (N₂ + 2 * R₁ ^ 2) 1 := by
    have h1 := hasDerivAt_g2Rational_num_deriv c₂ hνp.self_of_nhds hνp' hν2p'
      hσp.self_of_nhds hσp'
    have h2 := hasDerivAt_g2Rational_gap_deriv c₂ hνm.self_of_nhds hνm' hνp.self_of_nhds hνp'
    refine (h1.add h2).congr_deriv ?_
    dsimp only [N₂, R₁]
    rw [hσp1, hνp1, hνm1]
    ring
  have hden2_pos : 0 < N₂ + 2 * R₁ ^ 2 := by nlinarith [sq_nonneg R₁]
  exact second_order_lhopital_nhdsNE hN1 hD1 hN'1 hD'1 hN_deriv hN'_deriv hD_deriv hD'_deriv
    hden2_pos.ne'

/-- Limit of $g_2(\alpha)$ as $\alpha \to 1/2$: composing `tendsto_g2Rational_nhdsWithin_one` with
the quadratic PATP exponent $p_2(\alpha)$ (which satisfies $p_2(1/2) = 1$ and $p_2(\alpha) \ne 1$
for $\alpha \ne 1/2$ near $1/2$),
$$\lim_{\alpha \to 1/2,\, \alpha \ne 1/2} g_2(\alpha) = \frac{N_2}{N_2 + 2 R_1^2} \le 1,$$
which equals $1$ if and only if $R_1 = \nu_{p+1}'(1) - c_2 - c_2 \nu_{p-1}'(1) = 0$. -/
theorem tendsto_g2ClosedForm_nhdsWithin_half {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω)
    {νm' νp' ν2p' σp' : ℝ → ℝ} {νm'' νp'' ν2p'' σp'' : ℝ}
    (hνm1 : fracAbsMoment X (1 - 1) μ = 1)
    (hνp1 : fracAbsMoment X (1 + 1) μ = fracAbsMoment X 2 μ)
    (hν2p1 : fracAbsMoment X (2 * 1) μ = fracAbsMoment X 2 μ)
    (hσp1 : fracSignedMoment X 1 μ = 0)
    (hderiv_rel : ν2p' 1 = 2 * νp' 1)
    (hνm : ∀ᶠ t in 𝓝 1, HasDerivAt (fun q ↦ fracAbsMoment X (q - 1) μ) (νm' t) t)
    (hνm' : HasDerivAt νm' νm'' 1)
    (hνp : ∀ᶠ t in 𝓝 1, HasDerivAt (fun q ↦ fracAbsMoment X (q + 1) μ) (νp' t) t)
    (hνp' : HasDerivAt νp' νp'' 1)
    (hν2p : ∀ᶠ t in 𝓝 1, HasDerivAt (fun q ↦ fracAbsMoment X (2 * q) μ) (ν2p' t) t)
    (hν2p' : HasDerivAt ν2p' ν2p'' 1)
    (hσp : ∀ᶠ t in 𝓝 1, HasDerivAt (fun q ↦ fracSignedMoment X q μ) (σp' t) t)
    (hσp' : HasDerivAt σp' σp'' 1)
    (hN₂ : 0 < fracAbsMoment X 2 μ * (ν2p'' - 2 * (σp' 1) ^ 2) -
      (2 * (νp' 1) ^ 2 + 2 * fracAbsMoment X 2 μ * νp'')) :
    let c₂ := fracAbsMoment X 2 μ
    let N₂ := c₂ * (ν2p'' - 2 * (σp' 1) ^ 2) - (2 * (νp' 1) ^ 2 + 2 * c₂ * νp'')
    let R₁ := νp' 1 - c₂ - c₂ * νm' 1
    Tendsto (g2ClosedForm X μ) (𝓝[≠] (1 / 2)) (𝓝 (N₂ / (N₂ + 2 * R₁ ^ 2))) := by
  have hp_tendsto : Tendsto (patpExponent 2) (𝓝[≠] ((1 : ℝ) / 2)) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (patpExponent 2) := by
        have hcongr : patpExponent 2 = fun α ↦
            (1 : ℝ) / 2 + (4 - (2 : ℝ) - 3 / 2) * α + (2 * (2 : ℝ) - 4 + 2 / 2) * α ^ 2 :=
          funext fun α ↦ patpExponent_def 2 α
        rw [hcongr]
        fun_prop
      have hval : patpExponent 2 ((1 : ℝ) / 2) = 1 := patpExponent_half (by norm_num)
      have hlim := (hcont.continuousAt.tendsto (x := (1 : ℝ) / 2)).mono_left
        (nhdsWithin_le_nhds (s := {((1 : ℝ) / 2)}ᶜ))
      rwa [hval] at hlim
    · have hball : Metric.ball ((1 : ℝ) / 2) 1 ∈ 𝓝[≠] ((1 : ℝ) / 2) :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds _ one_pos)
      filter_upwards [self_mem_nhdsWithin, hball] with α hα hb
      simp only [mem_compl_iff, mem_singleton_iff] at hα ⊢
      intro hp1
      apply hα
      have heq : patpExponent 2 α = patpExponent 1 α :=
        hp1.trans (patpExponent_one_index α).symm
      rcases (patpExponent_eq_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
        (by norm_num : (2 : ℕ) ≠ 1) α).mp heq with h | h
      · exact h
      · exfalso
        rw [Metric.mem_ball, Real.dist_eq, h] at hb
        norm_num at hb
  have hcomp_eq : g2ClosedForm X μ =
      (fun p ↦ g2Rational (fracAbsMoment X 2 μ)
        (fracAbsMoment X (p - 1) μ) (fracAbsMoment X (p + 1) μ)
        (fracAbsMoment X (2 * p) μ) (fracSignedMoment X p μ) p) ∘ patpExponent 2 := by
    ext α
    rw [Function.comp_apply, g2ClosedForm_def, g2Rational_def]
  rw [hcomp_eq]
  exact (tendsto_g2Rational_nhdsWithin_one hνm1 hνp1 hν2p1 hσp1 hderiv_rel
    hνm hνm' hνp hνp' hν2p hν2p' hσp hσp' hN₂).comp hp_tendsto

/-! ### Smoothed fractional power and PATP-2 normal-equation Newton step -/

/-- Smoothed signed-parity fractional power
$\tilde g_p^-(x; \varepsilon) = \mathrm{sign}(x)\,(x^2 + \varepsilon^2)^{p/2}$
used near $x = 0$ in the numerical solver stack. -/
noncomputable def smoothedFracPower (p ε x : ℝ) : ℝ :=
  Real.sign x * (x ^ 2 + ε ^ 2) ^ (p / 2)

/-- Definitional unfolding of `smoothedFracPower`. -/
theorem smoothedFracPower_def (p ε x : ℝ) :
    smoothedFracPower p ε x = Real.sign x * (x ^ 2 + ε ^ 2) ^ (p / 2) := rfl

/-- At $\varepsilon = 0$, `smoothedFracPower p 0 x` recovers `fracPowerOdd p x`. -/
theorem smoothedFracPower_zero_eps (p x : ℝ) :
    smoothedFracPower p 0 x = fracPowerOdd p x := by
  rw [smoothedFracPower_def, fracPowerOdd_def]
  congr 1
  have hzero : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hzero, add_zero]
  calc
    (x ^ 2) ^ (p / 2) = (|x| ^ (2 : ℝ)) ^ (p / 2) := by rw [Real.rpow_two, sq_abs]
    _ = |x| ^ (2 * (p / 2)) := by rw [← Real.rpow_mul (abs_nonneg x)]
    _ = |x| ^ p := by ring_nf

/-- For $\varepsilon \ne 0$ and $x \ne 0$, `smoothedFracPower p ε` is differentiable with derivative
$p\,|x|\,(x^2 + \varepsilon^2)^{p/2 - 1}$. -/
theorem hasDerivAt_smoothedFracPower (p : ℝ) {ε : ℝ} (hε : ε ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (smoothedFracPower p ε)
      (p * |x| * (x ^ 2 + ε ^ 2) ^ (p / 2 - 1)) x := by
  have hbase_pos : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hbase_deriv : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + ε ^ 2) ^ (p / 2))
      ((p / 2) * (x ^ 2 + ε ^ 2) ^ (p / 2 - 1) * (2 * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (ε ^ 2))
    exact (Real.hasDerivAt_rpow_const (Or.inl hbase_pos.ne')).comp x h1
  rcases hx.lt_or_gt with hneg | hpos
  · have hev : smoothedFracPower p ε =ᶠ[𝓝 x] fun t ↦ -((t ^ 2 + ε ^ 2) ^ (p / 2)) := by
      filter_upwards [eventually_lt_nhds hneg] with t ht
      simp [smoothedFracPower, Real.sign_of_neg ht]
    refine (hbase_deriv.neg.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hneg]
    ring
  · have hev : smoothedFracPower p ε =ᶠ[𝓝 x] fun t ↦ (t ^ 2 + ε ^ 2) ^ (p / 2) := by
      filter_upwards [eventually_gt_nhds hpos] with t ht
      simp [smoothedFracPower, Real.sign_of_pos ht]
    refine (hbase_deriv.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hpos]
    ring

/-- Empirical PATP-2 score $Z = h_1^* \bar\xi + h_2^* \hat\sigma_p$ in the PATP-2 Newton step. -/
def patp2EmpiricalScore (h₁ h₂ xbar σhat : ℝ) : ℝ :=
  h₁ * xbar + h₂ * σhat

/-- Definitional unfolding of `patp2EmpiricalScore`. -/
theorem patp2EmpiricalScore_def (h₁ h₂ xbar σhat : ℝ) :
    patp2EmpiricalScore h₁ h₂ xbar σhat = h₁ * xbar + h₂ * σhat := rfl

/-- Empirical PATP-2 score derivative $Z' = -h_1^* - p\,h_2^*\,\hat\nu_{p-1}$ in the PATP-2
Newton step. -/
def patp2EmpiricalScoreDeriv (p h₁ h₂ νm_hat : ℝ) : ℝ :=
  -h₁ - p * h₂ * νm_hat

/-- Definitional unfolding of `patp2EmpiricalScoreDeriv`. -/
theorem patp2EmpiricalScoreDeriv_def (p h₁ h₂ νm_hat : ℝ) :
    patp2EmpiricalScoreDeriv p h₁ h₂ νm_hat = -h₁ - p * h₂ * νm_hat := rfl

/-- Score-derivative identity for the PATP-2 normal-equation solver: when
$\mathbf{h}^* = \mathbf{F}_2^{-1}\mathbf{b}$ solves the $2 \times 2$ PATP normal equations with
$\mathbf{b} = (1, p\,\hat\nu_{p-1})^\top$, the score derivative equals
$$Z' = -h_1^* - p\,h_2^*\,\hat\nu_{p-1} = -\mathbf{b}^\top \mathbf{F}_2^{-1} \mathbf{b}.$$ -/
theorem patp2EmpiricalScoreDeriv_eq_neg_quadForm {c₂ νm νp ν2p σp p : ℝ}
    (hΔ : c₂ * (ν2p - σp ^ 2) - νp ^ 2 ≠ 0) :
    let F : Matrix (Fin 2) (Fin 2) ℝ := mat2 c₂ νp νp (ν2p - σp ^ 2)
    let b : Fin 2 → ℝ := ![1, p * νm]
    let h := optimalWeights F b
    patp2EmpiricalScoreDeriv p (h 0) (h 1) νm = -(b ⬝ᵥ (F⁻¹ *ᵥ b)) := by
  intro F b h
  have hdet : c₂ * (ν2p - σp ^ 2) - νp * νp ≠ 0 := by
    rw [← sq]
    exact hΔ
  have hinv := inv_mat2 hdet
  rw [patp2EmpiricalScoreDeriv_def]
  dsimp only [h, F]
  rw [optimalWeights_def, hinv]
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, mat2_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
    Fin.isValue, one_ne_zero, ↓reduceIte, smul_eq_mul, b]
  ring

/-- Strict negativity $Z' < 0$ of the PATP-2 Newton denominator whenever $\mathbf{F}_2$ is
positive definite. -/
theorem patp2EmpiricalScoreDeriv_neg {c₂ νm νp ν2p σp p : ℝ}
    (hF : (mat2 c₂ νp νp (ν2p - σp ^ 2)).PosDef) :
    let F : Matrix (Fin 2) (Fin 2) ℝ := mat2 c₂ νp νp (ν2p - σp ^ 2)
    let b : Fin 2 → ℝ := ![1, p * νm]
    let h := optimalWeights F b
    patp2EmpiricalScoreDeriv p (h 0) (h 1) νm < 0 := by
  intro F b h
  have hdet_pos : 0 < F.det := hF.det_pos
  have hΔ : c₂ * (ν2p - σp ^ 2) - νp ^ 2 ≠ 0 := by
    have hd : F.det = c₂ * (ν2p - σp ^ 2) - νp ^ 2 := by
      simp [F, sq]
    rw [← hd]
    exact hdet_pos.ne'
  rw [patp2EmpiricalScoreDeriv_eq_neg_quadForm hΔ]
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 : b 0 = 0 := congrFun hb0 0
    simp [b] at h0
  have hpos := hF.inv.dotProduct_mulVec_pos hb_ne
  simp only [star_trivial] at hpos
  linarith

/-- Exact pointwise derivative of the empirical PATP-2 score function
$Z_N(\theta; \alpha) = h_1 \cdot \frac{1}{N}\sum_{n=1}^N (x_n - \theta) +
h_2 \cdot \frac{1}{N}\sum_{n=1}^N \varphi_2(x_n - \theta; \alpha)$ away from the sample points
(`x n ≠ μ` for all `n`), matching `\label{eq:patp-score}`, and
Algorithm 1. -/
theorem patp2EmpiricalScore_hasDerivAt {N : ℕ} [NeZero N] (x : Fin N → ℝ) (α h₁ h₂ μ : ℝ)
    (havoid : ∀ n : Fin N, x n ≠ μ) :
    HasDerivAt
      (fun θ : ℝ ↦
        h₁ * ((N : ℝ)⁻¹ * ∑ n : Fin N, (x n - θ)) +
          h₂ * ((N : ℝ)⁻¹ * ∑ n : Fin N, patpBasis 2 α (x n - θ)))
      (patp2EmpiricalScoreDeriv (patpExponent 2 α) h₁ h₂
        ((N : ℝ)⁻¹ * ∑ n : Fin N, |x n - μ| ^ (patpExponent 2 α - 1)))
      μ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hlin_terms : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun θ : ℝ ↦ x n - θ) (-1) μ :=
    fun n _ ↦ (hasDerivAt_id' μ).const_sub (x n)
  have hlin_sum : HasDerivAt (fun θ : ℝ ↦ ∑ n : Fin N, (x n - θ)) (∑ _n : Fin N, (-1 : ℝ)) μ :=
    HasDerivAt.fun_sum hlin_terms
  have hlin_avg : HasDerivAt (fun θ : ℝ ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, (x n - θ)) (-1) μ := by
    refine (hlin_sum.const_mul (N : ℝ)⁻¹).congr_deriv ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN]
  have hlin : HasDerivAt (fun θ : ℝ ↦ h₁ * ((N : ℝ)⁻¹ * ∑ n : Fin N, (x n - θ))) (-h₁) μ := by
    refine (hlin_avg.const_mul h₁).congr_deriv ?_
    ring
  have hnonlin_terms : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun θ : ℝ ↦ patpBasis 2 α (x n - θ))
        (-(patpExponent 2 α * |x n - μ| ^ (patpExponent 2 α - 1))) μ := by
    intro n _
    have hsub : HasDerivAt (fun θ : ℝ ↦ x n - θ) (-1) μ := (hasDerivAt_id' μ).const_sub (x n)
    have hcomp := (hasDerivAt_fracPowerOdd (patpExponent 2 α) (sub_ne_zero.mpr (havoid n))).comp
      μ hsub
    have hcongr : (fun θ : ℝ ↦ patpBasis 2 α (x n - θ)) =
        fun θ : ℝ ↦ fracPowerOdd (patpExponent 2 α) (x n - θ) := by
      ext θ
      exact patpBasis_of_two_le (le_refl 2) α (x n - θ)
    rw [hcongr]
    refine hcomp.congr_deriv ?_
    ring
  have hnonlin_sum : HasDerivAt (fun θ : ℝ ↦ ∑ n : Fin N, patpBasis 2 α (x n - θ))
      (∑ n : Fin N, -(patpExponent 2 α * |x n - μ| ^ (patpExponent 2 α - 1))) μ :=
    HasDerivAt.fun_sum hnonlin_terms
  have hnonlin : HasDerivAt
      (fun θ : ℝ ↦ h₂ * ((N : ℝ)⁻¹ * ∑ n : Fin N, patpBasis 2 α (x n - θ)))
      (-(patpExponent 2 α * h₂ *
        ((N : ℝ)⁻¹ * ∑ n : Fin N, |x n - μ| ^ (patpExponent 2 α - 1)))) μ := by
    refine ((hnonlin_sum.const_mul (N : ℝ)⁻¹).const_mul h₂).congr_deriv ?_
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  refine (hlin.add hnonlin).congr_deriv ?_
  rw [patp2EmpiricalScoreDeriv_def]
  ring

/-! ### Excess kurtosis -/

/-- Excess kurtosis $\gamma_4 = c_4 / c_2^2$. -/
noncomputable def excessKurtosis (c₂ c₄ : ℝ) : ℝ :=
  c₄ / c₂ ^ 2

/-- Definitional unfolding of `excessKurtosis`. -/
theorem excessKurtosis_def (c₂ c₄ : ℝ) :
    excessKurtosis c₂ c₄ = c₄ / c₂ ^ 2 := rfl

/-- Compatibility between the scalar excess kurtosis `c₄ / c₂ ^ 2` and PaperLib's
`ProbabilityTheory.excessKurtosis X μ` whenever `variance X μ ≠ 0`. -/
theorem excessKurtosis_eq_probabilityTheory {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : Measure Ω) (hvar : variance X μ ≠ 0) :
    ProbabilityTheory.excessKurtosis X μ =
      Papers.arxiv_2605_14610.excessKurtosis (variance X μ)
        (centralMoment X 4 μ - 3 * variance X μ ^ 2) := by
  rw [ProbabilityTheory.excessKurtosis_def, ProbabilityTheory.pearsonKurtosis_def,
    Papers.arxiv_2605_14610.excessKurtosis_def]
  field_simp [hvar]

end Papers.arxiv_2605_14610
