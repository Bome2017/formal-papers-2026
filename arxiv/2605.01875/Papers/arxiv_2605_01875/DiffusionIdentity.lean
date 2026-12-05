module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Hardy Criticality in
   Axisymmetric Swirl", arXiv:2605.01875, https://arxiv.org/abs/2605.01875. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01875.Defs
public import Papers.arxiv_2605_01875.WeightedCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Diffusion Integration by Parts for Radial Laplacians

Unified weighted integration by parts on the meridional half-plane $(0, \infty) \times \mathbb{R}$
with measure $d\mu_\alpha = r^\alpha\,dr\,dz$ for the family of radial Laplacians
$L_\kappa f = \partial_{rr} f + \frac{\kappa}{r} \partial_r f + \partial_{zz} f$, specializing to
the five-dimensional Bessel Laplacian $\Delta_5 = L_3$ and the Grad--Shafranov operator
$\Delta^* = L_{-1}$. Covers both direct $p \ge 2$ integration by parts and convex renormalization
$\Phi_\varepsilon$ for $1 < p < 2$, as well as the bilinear integration by parts underlying formal
self-adjointness of $\Delta_5$ in $L^2(d\mu_\alpha)$.

## Main declarations

* `Papers.arxiv_2605_01875.weightedRadialOp`,
  `Papers.arxiv_2605_01875.weightedRadialOp_three_eq_besselLaplacian5`,
  `Papers.arxiv_2605_01875.weightedRadialOp_neg_one_eq_gradShafranovOp`,
  `Papers.arxiv_2605_01875.halfPower_sq`:
  unified radial Laplacian $L_\kappa$ recovering $\Delta_5$ ($\kappa = 3$) and $\Delta^*$
  ($\kappa = -1$), and the identity $H^2 = |f|^p$.
* `Papers.arxiv_2605_01875.weightedRadialOp_ibp_of_hasDerivAt`:
  general $C^2$ test-function weighted integration by parts for $L_\kappa$.
* `Papers.arxiv_2605_01875.diffusion_renormalized_eq`,
  `Papers.arxiv_2605_01875.diffusion_renormalized_tendsto`:
  convex-renormalized diffusion identity for $\Phi_\varepsilon$ ($1 < p < 2$) and its
  $\varepsilon \downarrow 0$ limit via dominated convergence.
* `Papers.arxiv_2605_01875.weightedRadialOp_diffusion_identity_of_two_le`,
  `Papers.arxiv_2605_01875.weightedRadialOp_diffusion_identity_of_lt_two`,
  `Papers.arxiv_2605_01875.weightedRadialOp_diffusion_identity`:
  unified $L^p$ diffusion identity for $L_\kappa$ for all $p > 1$.
* `Papers.arxiv_2605_01875.diffusion_identity`,
  `Papers.arxiv_2605_01875.diffusion_identity_eq_neg_diffusionForm`,
  `Papers.arxiv_2605_01875.diffusion_identity_sq`,
  `Papers.arxiv_2605_01875.gradShafranov_diffusion_identity`:
  diffusion identities for $\Delta_5$ (all $p > 1$ and $p = 2$) and $\Delta^*$ (all $p > 1$).
* `Papers.arxiv_2605_01875.besselLaplacian5_bilinear_ibp`,
  `Papers.arxiv_2605_01875.besselLaplacian5_skew_pairing`:
  bilinear integration by parts and skew pairing for $\Delta_5$ on
  $C_c^\infty((0, \infty) \times \mathbb{R})$.

## Source correspondence

* `main.tex` (`arXiv:2605.01875`):
  * Section 2, Lemma 2.2:
    `diffusion_renormalized_eq`, `diffusion_renormalized_tendsto`,
    `weightedRadialOp_diffusion_identity`, `diffusion_identity`,
    `diffusion_identity_eq_neg_diffusionForm`.
  * Section 4, Theorem 4.1: `gradShafranov_diffusion_identity`.
  * Section 6, Theorem 6.1:
    `diffusion_identity_sq`.
  * Section 7, Theorem 7.1(ii): `besselLaplacian5_bilinear_ibp`,
    `besselLaplacian5_skew_pairing`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.PDE Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2605_01875

/-! ### 1. Unified radial Laplacian and half-power square identity -/

/-- Unified radial-Laplacian operator
$L_\kappa f = \partial_{rr} f + \frac{\kappa}{r} \partial_r f + \partial_{zz} f$ on the
meridional half-plane, unifying $\Delta_5 = L_3$ and $\Delta^* = L_{-1}$. -/
def weightedRadialOp (κ : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRho (partialRho f) p + (κ / p.1) * partialRho f p + partialZ (partialZ f) p

@[simp, grind =]
lemma weightedRadialOp_apply (κ : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    weightedRadialOp κ f p =
      partialRho (partialRho f) p + (κ / p.1) * partialRho f p + partialZ (partialZ f) p := by
  rfl

/-- At $\kappa = 3$, `weightedRadialOp` coincides with the five-dimensional Bessel Laplacian
$\Delta_5$. -/
lemma weightedRadialOp_three_eq_besselLaplacian5 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    weightedRadialOp 3 f p = besselLaplacian5 f p := by
  rw [weightedRadialOp_apply, besselLaplacian5_apply]

/-- At $\kappa = -1$, `weightedRadialOp` coincides with the canonical Grad--Shafranov operator
`TauCeti.PDE.gradShafranovOp`. -/
lemma weightedRadialOp_neg_one_eq_gradShafranovOp (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    weightedRadialOp (-1) f p = gradShafranovOp f p := by
  rw [weightedRadialOp_apply, gradShafranovOp_def]
  ring

/-- Algebraic identity $H(q)^2 = |f(q)|^p$ for the half-power amplitude $H = |f|^{p/2}$. -/
@[grind =]
lemma halfPower_sq {p : ℝ} (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    halfPower p f q ^ 2 = |f q| ^ p := by
  rw [halfPower_apply, ← Real.rpow_natCast (|f q| ^ (p / 2)) 2,
    ← Real.rpow_mul (abs_nonneg (f q))]
  congr 1
  push_cast
  ring

/-! ### 2. General $C^2$ test-function radial-Laplacian integration by parts -/

private lemma differentiableOn_partialRho_of_contDiffOn {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    DifferentiableOn ℝ (partialRho f) meridionalHalfPlane := fun q hq ↦
  ((contDiffAt_partialRho (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero).differentiableWithinAt

private lemma differentiableOn_partialZ_of_contDiffOn {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    DifferentiableOn ℝ (partialZ f) meridionalHalfPlane := fun q hq ↦
  ((contDiffAt_partialZ (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero).differentiableWithinAt

private lemma continuousOn_partialRho_partialRho {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    ContinuousOn (partialRho (partialRho f)) meridionalHalfPlane := fun q hq ↦
  (contDiffAt_partialRho
    (contDiffAt_partialRho (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
    (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.continuousWithinAt

private lemma continuousOn_partialZ_partialZ {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    ContinuousOn (partialZ (partialZ f)) meridionalHalfPlane := fun q hq ↦
  (contDiffAt_partialZ
    (contDiffAt_partialZ (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
    (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.continuousWithinAt

private lemma continuousOn_fst_rpow (β : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ β) meridionalHalfPlane := fun q hq ↦
  ContinuousAt.continuousWithinAt
    (continuousAt_fst.rpow_const (Or.inl ((mem_meridionalHalfPlane_iff q).mp hq).ne'))

private lemma continuousOn_weightedRadialOp (κ : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    ContinuousOn (weightedRadialOp κ f) meridionalHalfPlane := by
  have hinv : ContinuousOn (fun q : ℝ × ℝ ↦ κ / q.1) meridionalHalfPlane := fun q hq ↦
    (continuousAt_const.div continuousAt_fst
      ((mem_meridionalHalfPlane_iff q).mp hq).ne').continuousWithinAt
  have hsum : ContinuousOn (fun q ↦ partialRho (partialRho f) q + (κ / q.1) * partialRho f q +
      partialZ (partialZ f) q) meridionalHalfPlane :=
    ((continuousOn_partialRho_partialRho hf).add
      (hinv.mul (differentiableOn_partialRho_of_contDiffOn hf).continuousOn)).add
      (continuousOn_partialZ_partialZ hf)
  exact hsum.congr fun q _ ↦ weightedRadialOp_apply κ f q

private lemma continuousOn_gradSq2D {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    ContinuousOn (gradSq2D f) meridionalHalfPlane := by
  have hsum : ContinuousOn (fun q ↦ partialRho f q ^ 2 + partialZ f q ^ 2) meridionalHalfPlane :=
    ((differentiableOn_partialRho_of_contDiffOn hf).continuousOn.pow 2).add
      ((differentiableOn_partialZ_of_contDiffOn hf).continuousOn.pow 2)
  exact hsum.congr fun q _ ↦ gradSq2D_apply f q

private lemma partialRho_comp {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) :
    partialRho (fun p ↦ g (f p)) q = g' (f q) * partialRho f q := by
  rw [partialRho_def]
  exact ((hg (f q)).comp q.1 (hasDerivAt_partialRho_slice hf)).deriv

private lemma partialZ_comp {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) :
    partialZ (fun p ↦ g (f p)) q = g' (f q) * partialZ f q := by
  rw [partialZ_def]
  exact ((hg (f q)).comp q.2 (hasDerivAt_partialZ_slice hf)).deriv

private lemma integrableOn_of_ae_nonneg_le {g h : ℝ × ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict meridionalHalfPlane))
    (hh_int : IntegrableOn h meridionalHalfPlane)
    (hbound : ∀ᵐ q ∂(volume.restrict meridionalHalfPlane), 0 ≤ g q ∧ g q ≤ h q) :
    IntegrableOn g meridionalHalfPlane := by
  refine hh_int.mono' hg_meas ?_
  filter_upwards [hbound] with q ⟨h0, hle⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact hle

/-- General weighted integration by parts for the radial Laplacian $L_\kappa$ tested against
$\Phi'(f) / p$ on $(0, \infty) \times \mathbb{R}$ with measure $d\mu_\alpha = r^\alpha\,dr\,dz$:
$$\int \frac{\Phi'(f)}{p} L_\kappa f\,d\mu_\alpha
= -\frac{1}{p} \int \Phi''(f) |\nabla f|^2\,d\mu_\alpha
  - \frac{(\kappa - \alpha)(\alpha - 1)}{p} \int \Phi(f)\,d\mu_{\alpha - 2}.$$ -/
theorem weightedRadialOp_ibp_of_hasDerivAt {α κ p : ℝ} (hp_ne : p ≠ 0)
    {Φ Φ' Φ'' : ℝ → ℝ}
    (hΦ : ∀ s, HasDerivAt Φ (Φ' s) s)
    (hΦ' : ∀ s, HasDerivAt Φ' (Φ'' s) s)
    {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane)
    (hint_rr : IntegrableOn (fun q ↦ Φ' (f q) * partialRho (partialRho f) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ Φ' (f q) * partialRho f q * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ Φ' (f q) * partialZ (partialZ f) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ Φ' (f q) * partialZ f q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_gr : IntegrableOn (fun q ↦ Φ'' (f q) * partialRho f q ^ 2 * q.1 ^ α)
      meridionalHalfPlane)
    (hint_gz : IntegrableOn (fun q ↦ Φ'' (f q) * partialZ f q ^ 2 * q.1 ^ α)
      meridionalHalfPlane)
    (hint_Φ : IntegrableOn (fun q ↦ Φ (f q) * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ Φ' (f (r, z)) * partialRho f (r, z) * r ^ α)
      (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ Φ' (f (r, z)) * partialRho f (r, z) * r ^ α)
      atTop (𝓝 0))
    (h0_Φ : ∀ᵐ z : ℝ, Tendsto (fun r ↦ Φ (f (r, z)) * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_Φ : ∀ᵐ z : ℝ, Tendsto (fun r ↦ Φ (f (r, z)) * r ^ (α - 1)) atTop (𝓝 0)) :
    ∫ q, (Φ' (f q) / p) * weightedRadialOp κ f q ∂(meridionalMeasure α) =
      -(1 / p) * ∫ q, Φ'' (f q) * gradSq2D f q ∂(meridionalMeasure α) -
        ((κ - α) * (α - 1) / p) * ∫ q, Φ (f q) ∂(meridionalMeasure (α - 2)) := by
  have hf_diff : DifferentiableOn ℝ f meridionalHalfPlane := fun q hq ↦
    ((hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).differentiableAt
      (by norm_num)).differentiableWithinAt
  have hfr_diff : DifferentiableOn ℝ (partialRho f) meridionalHalfPlane :=
    differentiableOn_partialRho_of_contDiffOn hf
  have hfz_diff : DifferentiableOn ℝ (partialZ f) meridionalHalfPlane :=
    differentiableOn_partialZ_of_contDiffOn hf
  let u : ℝ × ℝ → ℝ := fun q ↦ Φ' (f q)
  let w : ℝ × ℝ → ℝ := fun q ↦ Φ (f q)
  have hu_diff : DifferentiableOn ℝ u meridionalHalfPlane := fun q hq ↦
    (hΦ' (f q)).differentiableAt.comp_differentiableWithinAt q (hf_diff q hq)
  have hw_diff : DifferentiableOn ℝ w meridionalHalfPlane := fun q hq ↦
    (hΦ (f q)).differentiableAt.comp_differentiableWithinAt q (hf_diff q hq)
  have hpr_u : EqOn (fun q ↦ partialRho u q * partialRho f q * q.1 ^ α)
      (fun q ↦ Φ'' (f q) * partialRho f q ^ 2 * q.1 ^ α) meridionalHalfPlane := fun q hq ↦ by
    have hfq := (hf_diff q hq).differentiableAt (isOpen_meridionalHalfPlane.mem_nhds hq)
    dsimp only [u]
    rw [partialRho_comp hΦ' hfq]; ring
  have hpz_u : EqOn (fun q ↦ partialZ u q * partialZ f q * q.1 ^ α)
      (fun q ↦ Φ'' (f q) * partialZ f q ^ 2 * q.1 ^ α) meridionalHalfPlane := fun q hq ↦ by
    have hfq := (hf_diff q hq).differentiableAt (isOpen_meridionalHalfPlane.mem_nhds hq)
    dsimp only [u]
    rw [partialZ_comp hΦ' hfq]; ring
  have hpr_w : EqOn (fun q ↦ (1 : ℝ) * partialRho w q * q.1 ^ (α - 1))
      (fun q ↦ Φ' (f q) * partialRho f q * q.1 ^ (α - 1)) meridionalHalfPlane := fun q hq ↦ by
    have hfq := (hf_diff q hq).differentiableAt (isOpen_meridionalHalfPlane.mem_nhds hq)
    dsimp only [w]
    rw [partialRho_comp hΦ hfq]; ring
  have hint_gr' : IntegrableOn (fun q ↦ partialRho u q * partialRho f q * q.1 ^ α)
      meridionalHalfPlane :=
    hint_gr.congr_fun hpr_u.symm measurableSet_meridionalHalfPlane
  have hint_gz' : IntegrableOn (fun q ↦ partialZ u q * partialZ f q * q.1 ^ α)
      meridionalHalfPlane :=
    hint_gz.congr_fun hpz_u.symm measurableSet_meridionalHalfPlane
  have hibp_rr := integral_meridional_partialRho_mul_eq (α := α) hu_diff hfr_diff
    hint_gr' hint_rr hint_r1 h0_r htop_r
  have hibp_zz := integral_meridional_partialZ_mul_eq (α := α) hu_diff hfz_diff
    hint_z0 hint_gz' hint_zz
  have hgr_eq : ∫ q, partialRho u q * partialRho f q ∂(meridionalMeasure α) =
      ∫ q, Φ'' (f q) * partialRho f q ^ 2 ∂(meridionalMeasure α) := by
    rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
    exact setIntegral_congr_fun measurableSet_meridionalHalfPlane hpr_u
  have hgz_eq : ∫ q, partialZ u q * partialZ f q ∂(meridionalMeasure α) =
      ∫ q, Φ'' (f q) * partialZ f q ^ 2 ∂(meridionalMeasure α) := by
    rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
    exact setIntegral_congr_fun measurableSet_meridionalHalfPlane hpz_u
  have hconst_pr0 : ∀ q : ℝ × ℝ, partialRho (fun _ : ℝ × ℝ ↦ (1 : ℝ)) q = 0 := fun q ↦ by
    rw [partialRho_def, deriv_const]
  have hint_w1 : IntegrableOn (fun q ↦ partialRho (fun _ : ℝ × ℝ ↦ (1 : ℝ)) q * w q *
      q.1 ^ (α - 1)) meridionalHalfPlane := by
    have hzero : (fun q : ℝ × ℝ ↦ partialRho (fun _ : ℝ × ℝ ↦ (1 : ℝ)) q * w q *
        q.1 ^ (α - 1)) = fun _ ↦ 0 := funext fun q ↦ by rw [hconst_pr0]; ring
    rw [hzero]
    exact integrableOn_zero
  have hint_w2 : IntegrableOn (fun q ↦ (1 : ℝ) * partialRho w q * q.1 ^ (α - 1))
      meridionalHalfPlane :=
    hint_r1.congr_fun hpr_w.symm measurableSet_meridionalHalfPlane
  have hint_w3 : IntegrableOn (fun q ↦ (1 : ℝ) * w q * q.1 ^ (α - 1 - 1))
      meridionalHalfPlane :=
    hint_Φ.congr (Eventually.of_forall fun q ↦ by
      dsimp only [w]; rw [one_mul]; congr 2; ring)
  have h0_w : ∀ᵐ z : ℝ, Tendsto (fun r ↦ (1 : ℝ) * w (r, z) * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [h0_Φ] with z hz
    simpa [w] using hz
  have htop_w : ∀ᵐ z : ℝ, Tendsto (fun r ↦ (1 : ℝ) * w (r, z) * r ^ (α - 1)) atTop (𝓝 0) := by
    filter_upwards [htop_Φ] with z hz
    simpa [w] using hz
  have hibp_w := integral_meridional_partialRho_mul_eq (α := α - 1)
    (differentiableOn_const (1 : ℝ)) hw_diff hint_w1 hint_w2 hint_w3 h0_w htop_w
  have hw_lhs : ∫ q, (1 : ℝ) * partialRho w q ∂(meridionalMeasure (α - 1)) =
      ∫ q, Φ' (f q) * partialRho f q ∂(meridionalMeasure (α - 1)) := by
    rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
    exact setIntegral_congr_fun measurableSet_meridionalHalfPlane hpr_w
  have hw_zero : ∫ q, partialRho (fun _ : ℝ × ℝ ↦ (1 : ℝ)) q * w q
      ∂(meridionalMeasure (α - 1)) = 0 := by
    have hfn : (fun q ↦ partialRho (fun _ : ℝ × ℝ ↦ (1 : ℝ)) q * w q) = fun _ ↦ 0 :=
      funext fun q ↦ by rw [hconst_pr0, zero_mul]
    rw [hfn, integral_zero]
  have hw_rhs : ∫ q, (1 : ℝ) * w q ∂(meridionalMeasure (α - 1 - 1)) =
      ∫ q, Φ (f q) ∂(meridionalMeasure (α - 2)) := by
    have hexp : α - 1 - 1 = α - 2 := by ring
    rw [hexp]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ by simp [w])
  have hr1_eval : ∫ q, Φ' (f q) * partialRho f q ∂(meridionalMeasure (α - 1)) =
      -(α - 1) * ∫ q, Φ (f q) ∂(meridionalMeasure (α - 2)) := by
    rw [← hw_lhs, hibp_w, hw_zero, hw_rhs]; ring
  have hκ_term : ∫ q, Φ' (f q) * ((κ / q.1) * partialRho f q) ∂(meridionalMeasure α) =
      κ * ∫ q, Φ' (f q) * partialRho f q ∂(meridionalMeasure (α - 1)) := by
    rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q hq ↦ ?_
    have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    rw [Real.rpow_sub hr, Real.rpow_one]
    ring
  have hint_κ : IntegrableOn (fun q ↦ Φ' (f q) * ((κ / q.1) * partialRho f q) * q.1 ^ α)
      meridionalHalfPlane := by
    refine (hint_r1.const_mul κ).congr
      (ae_restrict_of_forall_mem measurableSet_meridionalHalfPlane fun q hq ↦ ?_)
    have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    dsimp only
    rw [Real.rpow_sub hr, Real.rpow_one]
    ring
  have hlhs_split :
      ∫ q, (Φ' (f q) / p) * weightedRadialOp κ f q ∂(meridionalMeasure α) =
        (1 / p) * (∫ q, Φ' (f q) * partialRho (partialRho f) q ∂(meridionalMeasure α) +
          ∫ q, Φ' (f q) * ((κ / q.1) * partialRho f q) ∂(meridionalMeasure α) +
          ∫ q, Φ' (f q) * partialZ (partialZ f) q ∂(meridionalMeasure α)) := by
    have h1 := (integrable_meridionalMeasure_iff α _).mpr hint_rr
    have h2 := (integrable_meridionalMeasure_iff α _).mpr hint_κ
    have h3 := (integrable_meridionalMeasure_iff α _).mpr hint_zz
    have h12 : Integrable (fun q ↦ Φ' (f q) * partialRho (partialRho f) q +
        Φ' (f q) * ((κ / q.1) * partialRho f q)) (meridionalMeasure α) := h1.add h2
    rw [← integral_add h1 h2, ← integral_add h12 h3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [weightedRadialOp_apply]
    ring
  have hgrad_split :
      ∫ q, Φ'' (f q) * gradSq2D f q ∂(meridionalMeasure α) =
        ∫ q, Φ'' (f q) * partialRho f q ^ 2 ∂(meridionalMeasure α) +
          ∫ q, Φ'' (f q) * partialZ f q ^ 2 ∂(meridionalMeasure α) := by
    rw [← integral_add ((integrable_meridionalMeasure_iff α _).mpr hint_gr)
      ((integrable_meridionalMeasure_iff α _).mpr hint_gz)]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [gradSq2D_apply]; ring
  rw [hlhs_split, hκ_term]
  have hrr_rw : ∫ q, Φ' (f q) * partialRho (partialRho f) q ∂(meridionalMeasure α) =
      -∫ q, Φ'' (f q) * partialRho f q ^ 2 ∂(meridionalMeasure α) -
        α * ∫ q, Φ' (f q) * partialRho f q ∂(meridionalMeasure (α - 1)) := by
    simpa [u, hgr_eq] using hibp_rr
  have hzz_rw : ∫ q, Φ' (f q) * partialZ (partialZ f) q ∂(meridionalMeasure α) =
      -∫ q, Φ'' (f q) * partialZ f q ^ 2 ∂(meridionalMeasure α) := by
    simpa [u, hgz_eq] using hibp_zz
  rw [hrr_rw, hzz_rw, hr1_eval, hgrad_split]
  field_simp [hp_ne]
  ring

/-! ### 3. Convex renormalization for $1 < p < 2$ and $\varepsilon \downarrow 0$ limit -/

private lemma integrableOn_mul_of_abs_le {g h d : ℝ × ℝ → ℝ} {β c : ℝ}
    (hg_cont : ContinuousOn g meridionalHalfPlane)
    (hh_cont : ContinuousOn h meridionalHalfPlane)
    (hdom : IntegrableOn (fun q ↦ d q * |h q| * q.1 ^ β) meridionalHalfPlane)
    (hbound : ∀ q ∈ meridionalHalfPlane, |g q| ≤ c * d q) :
    IntegrableOn (fun q ↦ g q * h q * q.1 ^ β) meridionalHalfPlane := by
  refine (hdom.const_mul c).mono'
    (((hg_cont.mul hh_cont).mul (continuousOn_fst_rpow β)).aestronglyMeasurable
      measurableSet_meridionalHalfPlane) ?_
  filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
  have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le β)]
  have h1 := mul_le_mul_of_nonneg_right (hbound q hq)
    (mul_nonneg (abs_nonneg (h q)) (Real.rpow_nonneg hr.le β))
  linarith [h1]

private lemma integrableOn_grad_component_of_ae_le {w comp grad_tot dom : ℝ × ℝ → ℝ} {α C : ℝ}
    (hw_cont : ContinuousOn w meridionalHalfPlane)
    (hcomp_cont : ContinuousOn comp meridionalHalfPlane)
    (hdom : IntegrableOn (fun q ↦ dom q * q.1 ^ α) meridionalHalfPlane)
    (hw_nonneg : ∀ q ∈ meridionalHalfPlane, 0 ≤ w q)
    (hcomp_le : ∀ q, comp q ^ 2 ≤ grad_tot q)
    (hbound : ∀ᵐ q ∂(volume.restrict meridionalHalfPlane),
      w q * grad_tot q * q.1 ^ α ≤ C * (dom q * q.1 ^ α)) :
    IntegrableOn (fun q ↦ w q * comp q ^ 2 * q.1 ^ α) meridionalHalfPlane := by
  refine integrableOn_of_ae_nonneg_le
    (((hw_cont.mul (hcomp_cont.pow 2)).mul (continuousOn_fst_rpow α)).aestronglyMeasurable
      measurableSet_meridionalHalfPlane)
    (hdom.const_mul C) ?_
  filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane, hbound] with q hq hb
  have hr : 0 ≤ q.1 ^ α := Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le α
  have hw0 : 0 ≤ w q := hw_nonneg q hq
  refine ⟨mul_nonneg (mul_nonneg hw0 (sq_nonneg _)) hr, ?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcomp_le q) hw0) hr).trans hb

private lemma tendsto_rpow_mul_zero_of_abs_le {l : Filter ℝ} (hpos : ∀ᶠ r in l, (0 : ℝ) < r)
    {g h d : ℝ → ℝ} {β c : ℝ}
    (hbound : ∀ r, 0 < r → |g r| ≤ c * d r)
    (hlim : Tendsto (fun r ↦ d r * |h r| * r ^ β) l (𝓝 0)) :
    Tendsto (fun r ↦ g r * h r * r ^ β) l (𝓝 0) := by
  have hmul : Tendsto (fun r ↦ c * (d r * |h r| * r ^ β)) l (𝓝 0) := by
    simpa using hlim.const_mul c
  refine squeeze_zero_norm' ?_ hmul
  filter_upwards [hpos] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le β)]
  have h1 := mul_le_mul_of_nonneg_right (hbound r hr)
    (mul_nonneg (abs_nonneg (h r)) (Real.rpow_nonneg hr.le β))
  linarith [h1]

/-- Convex-renormalized diffusion integration by parts for $1 < p < 2$, $\varepsilon > 0$, and
arbitrary radial operator parameter $\kappa$ and weight exponent $\alpha$:
$$\int \frac{\Phi_\varepsilon'(f)}{p} L_\kappa f\,d\mu_\alpha
= -\frac{1}{p} \int \Phi_\varepsilon''(f) |\nabla f|^2\,d\mu_\alpha
  - \frac{(\kappa - \alpha)(\alpha - 1)}{p} \int \Phi_\varepsilon(f)\,d\mu_{\alpha - 2}.$$ -/
theorem diffusion_renormalized_eq {α κ p ε : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hε : 0 < ε)
    {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane)
    (hint_rr : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho (partialRho f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho f q| * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ (partialZ f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ f q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p f) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |f q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ (p - 1) * |partialRho f (r, z)| * r ^ α)
      (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ (p - 1) * |partialRho f (r, z)| * r ^ α)
      atTop (𝓝 0))
    (h0_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0)) :
    ∫ q, (convexRenormDeriv p ε (f q) / p) * weightedRadialOp κ f q ∂(meridionalMeasure α) =
      -(1 / p) * ∫ q, convexRenormDeriv2 p ε (f q) * gradSq2D f q ∂(meridionalMeasure α) -
        ((κ - α) * (α - 1) / p) * ∫ q, convexRenorm p ε (f q) ∂(meridionalMeasure (α - 2)) := by
  have hp0 : 0 < p := by linarith
  have hcont_f : ContinuousOn f meridionalHalfPlane := hf.continuousOn
  have hcont_r : ContinuousOn (partialRho f) meridionalHalfPlane :=
    (differentiableOn_partialRho_of_contDiffOn hf).continuousOn
  have hcont_z : ContinuousOn (partialZ f) meridionalHalfPlane :=
    (differentiableOn_partialZ_of_contDiffOn hf).continuousOn
  have hΦ'_cont : ContinuousOn (fun q ↦ convexRenormDeriv p ε (f q)) meridionalHalfPlane :=
    (continuous_convexRenormDeriv hε).comp_continuousOn hcont_f
  have hΦ''_cont : ContinuousOn (fun q ↦ convexRenormDeriv2 p ε (f q)) meridionalHalfPlane :=
    (continuous_convexRenormDeriv2 hε).comp_continuousOn hcont_f
  have hΦ_cont : ContinuousOn (fun q ↦ convexRenorm p ε (f q)) meridionalHalfPlane :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_convexRenorm hε s).continuousAt)
      |>.comp_continuousOn hcont_f
  have hbd : ∀ q ∈ meridionalHalfPlane, |convexRenormDeriv p ε (f q)| ≤ p * |f q| ^ (p - 1) :=
    fun q _ ↦ abs_convexRenormDeriv_le hp1 hp2 hε (f q)
  have hgrad_dom : ∀ᵐ q ∂(volume.restrict meridionalHalfPlane),
      convexRenormDeriv2 p ε (f q) * gradSq2D f q * q.1 ^ α ≤
        (4 * (p - 1) / p) * (gradSq2D (halfPower p f) q * q.1 ^ α) := by
    filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane,
      ae_ne_zero_or_gradSq2D_eq_zero hf, gradSq2D_halfPower_ae_eq hp1 hf] with q hq hcase hchain
    have hr : 0 ≤ q.1 ^ α := Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le α
    rcases hcase with hne | hgrad0
    · have hmul : convexRenormDeriv2 p ε (f q) ≤ p * ((p - 1) * |f q| ^ (p - 2)) := by
        have := mul_le_mul_of_nonneg_left (convexRenormDeriv2_le_abs_rpow hp1 hp2 hε hne) hp0.le
        rwa [mul_div_cancel₀ _ hp0.ne'] at this
      have h1 : convexRenormDeriv2 p ε (f q) * gradSq2D f q ≤
          p * ((p - 1) * |f q| ^ (p - 2) * gradSq2D f q) := by
        have := mul_le_mul_of_nonneg_right hmul (gradSq2D_nonneg f q); linarith
      have h2 : p * ((p - 1) * |f q| ^ (p - 2) * gradSq2D f q) =
          (4 * (p - 1) / p) * gradSq2D (halfPower p f) q := by
        rw [← hchain]; field_simp [hp0.ne']
      calc convexRenormDeriv2 p ε (f q) * gradSq2D f q * q.1 ^ α
          ≤ ((4 * (p - 1) / p) * gradSq2D (halfPower p f) q) * q.1 ^ α :=
            mul_le_mul_of_nonneg_right (h1.trans_eq h2) hr
        _ = (4 * (p - 1) / p) * (gradSq2D (halfPower p f) q * q.1 ^ α) := by ring
    · rw [hgrad0, mul_zero, zero_mul]
      exact mul_nonneg (div_nonneg (by linarith) hp0.le)
        (mul_nonneg (gradSq2D_nonneg (halfPower p f) q) hr)
  have hint_Φ' : IntegrableOn (fun q ↦ convexRenorm p ε (f q) * q.1 ^ (α - 2))
      meridionalHalfPlane := by
    refine integrableOn_of_ae_nonneg_le
      ((hΦ_cont.mul (continuousOn_fst_rpow (α - 2))).aestronglyMeasurable
        measurableSet_meridionalHalfPlane)
      hint_mass ?_
    filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
    have hr : 0 ≤ q.1 ^ (α - 2) :=
      Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le (α - 2)
    exact ⟨mul_nonneg (convexRenorm_nonneg hp1 hε (f q)) hr,
      mul_le_mul_of_nonneg_right (convexRenorm_le_abs_rpow hp1 hp2 hε (f q)) hr⟩
  refine weightedRadialOp_ibp_of_hasDerivAt hp0.ne'
    (hasDerivAt_convexRenorm hε) (hasDerivAt_convexRenormDeriv hε) hf
    (integrableOn_mul_of_abs_le hΦ'_cont (continuousOn_partialRho_partialRho hf) hint_rr hbd)
    (integrableOn_mul_of_abs_le hΦ'_cont hcont_r hint_r1 hbd)
    (integrableOn_mul_of_abs_le hΦ'_cont (continuousOn_partialZ_partialZ hf) hint_zz hbd)
    (integrableOn_mul_of_abs_le hΦ'_cont hcont_z hint_z0 hbd)
    (integrableOn_grad_component_of_ae_le hΦ''_cont hcont_r hint_grad
      (fun q _ ↦ (convexRenormDeriv2_pos hp1 hε (f q)).le)
      (fun q ↦ by rw [gradSq2D_apply]; linarith [sq_nonneg (partialZ f q)]) hgrad_dom)
    (integrableOn_grad_component_of_ae_le hΦ''_cont hcont_z hint_grad
      (fun q _ ↦ (convexRenormDeriv2_pos hp1 hε (f q)).le)
      (fun q ↦ by rw [gradSq2D_apply]; linarith [sq_nonneg (partialRho f q)]) hgrad_dom)
    hint_Φ' ?_ ?_ ?_ ?_
  · filter_upwards [h0_r] with z hz
    exact tendsto_rpow_mul_zero_of_abs_le self_mem_nhdsWithin
      (fun r _ ↦ abs_convexRenormDeriv_le hp1 hp2 hε (f (r, z))) hz
  · filter_upwards [htop_r] with z hz
    exact tendsto_rpow_mul_zero_of_abs_le (eventually_gt_atTop 0)
      (fun r _ ↦ abs_convexRenormDeriv_le hp1 hp2 hε (f (r, z))) hz
  · filter_upwards [h0_f] with z hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hr' : 0 ≤ r ^ (α - 1) := Real.rpow_nonneg hr.le (α - 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (convexRenorm_nonneg hp1 hε (f (r, z))) hr')]
    exact mul_le_mul_of_nonneg_right (convexRenorm_le_abs_rpow hp1 hp2 hε (f (r, z))) hr'
  · filter_upwards [htop_f] with z hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr' : 0 ≤ r ^ (α - 1) := Real.rpow_nonneg hr.le (α - 1)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (convexRenorm_nonneg hp1 hε (f (r, z))) hr')]
    exact mul_le_mul_of_nonneg_right (convexRenorm_le_abs_rpow hp1 hp2 hε (f (r, z))) hr'

/-- Limit as $\varepsilon \downarrow 0$ of both sides of the convex-renormalized diffusion identity
for $1 < p < 2$ via dominated convergence and the almost-everywhere half-power chain rule. -/
theorem diffusion_renormalized_tendsto {α κ p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane)
    (hint_L : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |weightedRadialOp κ f q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p f) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |f q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane) :
    Tendsto
      (fun ε ↦ ∫ q, (convexRenormDeriv p ε (f q) / p) * weightedRadialOp κ f q
        ∂(meridionalMeasure α))
      (𝓝[>] 0)
      (𝓝 (∫ q, |f q| ^ (p - 2) * f q * weightedRadialOp κ f q ∂(meridionalMeasure α))) ∧
    Tendsto
      (fun ε ↦ -(1 / p) * ∫ q, convexRenormDeriv2 p ε (f q) * gradSq2D f q
          ∂(meridionalMeasure α) -
        ((κ - α) * (α - 1) / p) * ∫ q, convexRenorm p ε (f q) ∂(meridionalMeasure (α - 2)))
      (𝓝[>] 0)
      (𝓝 (-(4 * (p - 1) / p ^ 2) * ∫ q, gradSq2D (halfPower p f) q ∂(meridionalMeasure α) -
        ((κ - α) * (α - 1) / p) * ∫ q, halfPower p f q ^ 2 ∂(meridionalMeasure (α - 2)))) := by
  have hp0 : 0 < p := by linarith
  have hcont_f : ContinuousOn f meridionalHalfPlane := hf.continuousOn
  have hcont_L : ContinuousOn (weightedRadialOp κ f) meridionalHalfPlane :=
    continuousOn_weightedRadialOp κ hf
  have hcont_grad : ContinuousOn (gradSq2D f) meridionalHalfPlane := continuousOn_gradSq2D hf
  constructor
  · have hdom : Tendsto
        (fun ε ↦ ∫ q in meridionalHalfPlane,
          (convexRenormDeriv p ε (f q) / p) * weightedRadialOp κ f q * q.1 ^ α)
        (𝓝[>] 0)
        (𝓝 (∫ q in meridionalHalfPlane,
          |f q| ^ (p - 2) * f q * weightedRadialOp κ f q * q.1 ^ α)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun q ↦ |f q| ^ (p - 1) * |weightedRadialOp κ f q| * q.1 ^ α) ?_ ?_ hint_L ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hΦ'_cont : ContinuousOn (fun q ↦ convexRenormDeriv p ε (f q) / p)
            meridionalHalfPlane :=
          ((continuous_convexRenormDeriv hε).div_const p).comp_continuousOn hcont_f
        exact ((hΦ'_cont.mul hcont_L).mul (continuousOn_fst_rpow α)).aestronglyMeasurable
          measurableSet_meridionalHalfPlane
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
        have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
        have hbd : |convexRenormDeriv p ε (f q) / p| ≤ |f q| ^ (p - 1) := by
          rw [abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
          linarith [abs_convexRenormDeriv_le hp1 hp2 hε (f q)]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le α)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbd (abs_nonneg _)) (Real.rpow_nonneg hr.le α)
      · filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q _
        have hlim := (tendsto_convexRenormDeriv_div hp1 hp2 (f q)).mul_const
          (weightedRadialOp κ f q * q.1 ^ α)
        have hcongr :
            (fun ε ↦ convexRenormDeriv p ε (f q) / p * (weightedRadialOp κ f q * q.1 ^ α)) =
            fun ε ↦ convexRenormDeriv p ε (f q) / p * weightedRadialOp κ f q * q.1 ^ α :=
          funext fun _ ↦ by ring
        rw [hcongr] at hlim
        simpa [mul_assoc] using hlim
    rw [integral_meridionalMeasure_eq]
    refine hdom.congr fun ε ↦ ?_
    rw [integral_meridionalMeasure_eq]
  · have hgrad_lim : Tendsto
        (fun ε ↦ ∫ q in meridionalHalfPlane,
          (convexRenormDeriv2 p ε (f q) / p) * gradSq2D f q * q.1 ^ α)
        (𝓝[>] 0)
        (𝓝 (∫ q in meridionalHalfPlane,
          (4 * (p - 1) / p ^ 2) * (gradSq2D (halfPower p f) q * q.1 ^ α))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun q ↦ (4 * (p - 1) / p ^ 2) * (gradSq2D (halfPower p f) q * q.1 ^ α)) ?_ ?_
        (hint_grad.const_mul (4 * (p - 1) / p ^ 2)) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hΦ''_cont : ContinuousOn (fun q ↦ convexRenormDeriv2 p ε (f q) / p)
            meridionalHalfPlane :=
          ((continuous_convexRenormDeriv2 hε).div_const p).comp_continuousOn hcont_f
        exact ((hΦ''_cont.mul hcont_grad).mul (continuousOn_fst_rpow α)).aestronglyMeasurable
          measurableSet_meridionalHalfPlane
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane,
          ae_ne_zero_or_gradSq2D_eq_zero hf, gradSq2D_halfPower_ae_eq hp1 hf] with q hq hcase hchain
        have hr : 0 ≤ q.1 ^ α := Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le α
        have hnonneg : 0 ≤ (convexRenormDeriv2 p ε (f q) / p) * gradSq2D f q * q.1 ^ α :=
          mul_nonneg (mul_nonneg (div_nonneg (convexRenormDeriv2_pos hp1 hε (f q)).le hp0.le)
            (gradSq2D_nonneg f q)) hr
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        rcases hcase with hne | hgrad0
        · calc (convexRenormDeriv2 p ε (f q) / p) * gradSq2D f q * q.1 ^ α
              ≤ ((p - 1) * |f q| ^ (p - 2)) * gradSq2D f q * q.1 ^ α :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (convexRenormDeriv2_le_abs_rpow hp1 hp2 hε hne)
                    (gradSq2D_nonneg f q)) hr
            _ = (4 * (p - 1) / p ^ 2) * (gradSq2D (halfPower p f) q * q.1 ^ α) := by
                rw [← hchain]; ring
        · rw [hgrad0, mul_zero, zero_mul]
          exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg p))
            (mul_nonneg (gradSq2D_nonneg (halfPower p f) q) hr)
      · filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane,
          ae_ne_zero_or_gradSq2D_eq_zero hf, gradSq2D_halfPower_ae_eq hp1 hf] with q _ hcase hchain
        rcases hcase with hne | hgrad0
        · have hlim := (tendsto_convexRenormDeriv2_div hp1 hne).mul_const
            (gradSq2D f q * q.1 ^ α)
          have hval : (p - 1) * |f q| ^ (p - 2) * (gradSq2D f q * q.1 ^ α) =
              (4 * (p - 1) / p ^ 2) * (gradSq2D (halfPower p f) q * q.1 ^ α) := by
            rw [← mul_assoc, ← hchain]; ring
          rw [hval] at hlim
          refine hlim.congr fun ε ↦ by ring
        · have hval : (4 * (p - 1) / p ^ 2) * (gradSq2D (halfPower p f) q * q.1 ^ α) = 0 := by
            rw [← mul_assoc, hchain, hgrad0]; ring
          have hfn : (fun ε ↦ convexRenormDeriv2 p ε (f q) / p * gradSq2D f q * q.1 ^ α) =
              fun _ ↦ (0 : ℝ) := funext fun _ ↦ by rw [hgrad0]; ring
          rw [hval, hfn]
          exact tendsto_const_nhds
    have hgrad_lim' : Tendsto
        (fun ε ↦ -(1 / p) * ∫ q, convexRenormDeriv2 p ε (f q) * gradSq2D f q
          ∂(meridionalMeasure α))
        (𝓝[>] 0)
        (𝓝 (-(4 * (p - 1) / p ^ 2) * ∫ q, gradSq2D (halfPower p f) q ∂(meridionalMeasure α))) := by
      have hneg := hgrad_lim.neg
      rw [integral_const_mul, ← integral_meridionalMeasure_eq] at hneg
      have htarget : -((4 * (p - 1) / p ^ 2) *
          ∫ q, gradSq2D (halfPower p f) q ∂(meridionalMeasure α)) =
          -(4 * (p - 1) / p ^ 2) * ∫ q, gradSq2D (halfPower p f) q ∂(meridionalMeasure α) := by
        ring
      rw [htarget] at hneg
      refine hneg.congr fun ε ↦ ?_
      rw [integral_meridionalMeasure_eq, ← integral_neg, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q _ ↦ ?_
      ring
    have hmass_lim : Tendsto
        (fun ε ↦ ∫ q in meridionalHalfPlane, convexRenorm p ε (f q) * q.1 ^ (α - 2))
        (𝓝[>] 0)
        (𝓝 (∫ q in meridionalHalfPlane, |f q| ^ p * q.1 ^ (α - 2))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun q ↦ |f q| ^ p * q.1 ^ (α - 2)) ?_ ?_ hint_mass ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hΦ_cont : ContinuousOn (fun q ↦ convexRenorm p ε (f q)) meridionalHalfPlane :=
          (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_convexRenorm hε s).continuousAt)
            |>.comp_continuousOn hcont_f
        exact (hΦ_cont.mul (continuousOn_fst_rpow (α - 2))).aestronglyMeasurable
          measurableSet_meridionalHalfPlane
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
        have hr : 0 ≤ q.1 ^ (α - 2) :=
          Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le (α - 2)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (convexRenorm_nonneg hp1 hε (f q)) hr)]
        exact mul_le_mul_of_nonneg_right (convexRenorm_le_abs_rpow hp1 hp2 hε (f q)) hr
      · filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q _
        exact (tendsto_convexRenorm hp1 hp2 (f q)).mul_const (q.1 ^ (α - 2))
    have hmass_lim' : Tendsto
        (fun ε ↦ ((κ - α) * (α - 1) / p) *
          ∫ q, convexRenorm p ε (f q) ∂(meridionalMeasure (α - 2)))
        (𝓝[>] 0)
        (𝓝 (((κ - α) * (α - 1) / p) *
          ∫ q, halfPower p f q ^ 2 ∂(meridionalMeasure (α - 2)))) := by
      have hmul := hmass_lim.const_mul ((κ - α) * (α - 1) / p)
      have heq_rhs : ∫ q in meridionalHalfPlane, |f q| ^ p * q.1 ^ (α - 2) =
          ∫ q, halfPower p f q ^ 2 ∂(meridionalMeasure (α - 2)) := by
        rw [integral_meridionalMeasure_eq]
        exact setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q _ ↦ by
          rw [halfPower_sq]
      rw [heq_rhs] at hmul
      refine hmul.congr fun ε ↦ ?_
      rw [integral_meridionalMeasure_eq]
    exact hgrad_lim'.sub hmass_lim'

/-! ### 4. Unified $L^p$ diffusion identity for $L_\kappa$, $\Delta_5$, and $\Delta^*$ -/

private lemma abs_rpow_sub_two_mul_eq {p : ℝ} (hp : 1 < p) (s : ℝ) :
    |(|s| ^ (p - 2) * s)| = |s| ^ (p - 1) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hpos : 0 < |s| := abs_pos.mpr hs
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le (p - 2))]
    conv_lhs => arg 2; rw [← Real.rpow_one |s|]
    rw [← Real.rpow_add hpos]
    congr 1; ring

private lemma hasDerivAt_abs_rpow_of_gt_one {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * (|s| ^ (p - 2) * s)) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hneg : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 s] fun x ↦ (-x) ^ p :=
      Filter.eventually_of_mem (Iio_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_neg hx]
    have hd := (Real.hasDerivAt_rpow_const (x := -s) (p := p)
      (Or.inl (neg_pos.mpr hs).ne')).comp s (hasDerivAt_id s).neg
    refine (hd.congr_of_eventuallyEq hneg).congr_deriv ?_
    rw [abs_of_neg hs]
    have hpow : (-s) ^ (p - 1) = (-s) ^ (p - 2) * (-s) := by
      have h1 : p - 1 = (p - 2) + 1 := by ring
      rw [h1, Real.rpow_add (neg_pos.mpr hs), Real.rpow_one]
    rw [hpow]; ring
  · rw [mul_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
        continuous_abs.continuousAt.rpow_const (Or.inr hp1.le)
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      rwa [abs_zero, Real.zero_rpow hp1.ne'] at ht
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    rw [zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg ht_pos.le p),
      ← Real.rpow_neg_one |t|, ← Real.rpow_add ht_pos]
    have hexp : -1 + p = p - 1 := by ring
    rw [hexp]
  · have hpos : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 s] fun x ↦ x ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_pos hx]
    have hd := Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inl hs.ne')
    refine (hd.congr_of_eventuallyEq hpos).congr_deriv ?_
    rw [abs_of_pos hs]
    have hpow : s ^ (p - 1) = s ^ (p - 2) * s := by
      have h1 : p - 1 = (p - 2) + 1 := by ring
      rw [h1, Real.rpow_add hs, Real.rpow_one]
    rw [hpow]

private lemma hasDerivAt_signed_rpow_of_two_le {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ p * (|x| ^ (p - 2) * x)) (p * (p - 1) * |s| ^ (p - 2)) s := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have hfn : (fun x : ℝ ↦ (2 : ℝ) * (|x| ^ ((2 : ℝ) - 2) * x)) = fun x ↦ 2 * x :=
      funext fun x ↦ by norm_num
    rw [hfn]
    have hval : (2 : ℝ) * ((2 : ℝ) - 1) * |s| ^ ((2 : ℝ) - 2) = 2 := by norm_num
    rw [hval]
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  · suffices hbase : HasDerivAt (fun x : ℝ ↦ |x| ^ (p - 2) * x) ((p - 1) * |s| ^ (p - 2)) s by
      simpa [mul_assoc] using hbase.const_mul p
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have hneg : (fun x : ℝ ↦ |x| ^ (p - 2) * x) =ᶠ[𝓝 s] fun x ↦ -((-x) ^ (p - 1)) := by
        refine Filter.eventually_of_mem (Iio_mem_nhds hs) fun x hx ↦ ?_
        dsimp only
        rw [abs_of_neg hx]
        have hpos : 0 < -x := neg_pos.mpr hx
        have hexp : p - 1 = (p - 2) + 1 := by ring
        rw [hexp, Real.rpow_add hpos, Real.rpow_one]; ring
      have hd : HasDerivAt (fun x : ℝ ↦ -((-x) ^ (p - 1)))
          (-((p - 1) * (-s) ^ (p - 2) * (-1))) s := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (-x) ^ (p - 1))
            ((p - 1) * (-s) ^ (p - 1 - 1) * (-1)) s := by
          have hcomp := (Real.hasDerivAt_rpow_const (x := -s) (p := p - 1)
            (Or.inl (neg_pos.mpr hs).ne')).comp s (hasDerivAt_id s).neg
          simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hcomp
        have hexp : p - 1 - 1 = p - 2 := by ring
        rw [hexp] at h1
        exact h1.fun_neg
      refine (hd.congr_of_eventuallyEq hneg).congr_deriv ?_
      rw [abs_of_neg hs]; ring
    · have hp2' : 0 < p - 2 := sub_pos.mpr hp2
      rw [abs_zero, Real.zero_rpow hp2'.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 2)) 0 :=
          continuous_abs.continuousAt.rpow_const (Or.inr hp2'.le)
        have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
        rwa [abs_zero, Real.zero_rpow hp2'.ne'] at ht
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [zero_add, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) (p - 2))]
      have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
      field_simp [habs]
      exact le_rfl
    · have hpos : (fun x : ℝ ↦ |x| ^ (p - 2) * x) =ᶠ[𝓝 s] fun x ↦ x ^ (p - 1) := by
        refine Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ ?_
        dsimp only
        rw [abs_of_pos hx]
        have hexp : p - 1 = (p - 2) + 1 := by ring
        rw [hexp, Real.rpow_add hx, Real.rpow_one]
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ (p - 1)) ((p - 1) * s ^ (p - 2)) s := by
        have h1 := Real.hasDerivAt_rpow_const (x := s) (p := p - 1) (Or.inl hs.ne')
        have hexp : p - 1 - 1 = p - 2 := by ring
        rwa [hexp] at h1
      refine (hd.congr_of_eventuallyEq hpos).congr_deriv ?_
      rw [abs_of_pos hs]

/-- Direct $L^p$ diffusion identity for the radial Laplacian $L_\kappa$ in the regime $p \ge 2$,
with $H = |f|^{p/2}$:
$$\int |f|^{p-2} f \, L_\kappa f \, d\mu_\alpha
= -\frac{4(p-1)}{p^2} \int |\nabla H|^2 \, d\mu_\alpha
  - \frac{(\kappa - \alpha)(\alpha - 1)}{p} \int H^2 \, d\mu_{\alpha - 2}.$$ -/
theorem weightedRadialOp_diffusion_identity_of_two_le {α κ p : ℝ} (hp : 2 ≤ p)
    {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane)
    (hint_rr : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho (partialRho f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho f q| * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ (partialZ f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ f q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p f) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |f q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ (p - 1) * |partialRho f (r, z)| * r ^ α)
      (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ (p - 1) * |partialRho f (r, z)| * r ^ α)
      atTop (𝓝 0))
    (h0_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0)) :
    ∫ q, |f q| ^ (p - 2) * f q * weightedRadialOp κ f q ∂(meridionalMeasure α) =
      -(4 * (p - 1) / p ^ 2) * ∫ q, gradSq2D (halfPower p f) q ∂(meridionalMeasure α) -
        ((κ - α) * (α - 1) / p) * ∫ q, halfPower p f q ^ 2 ∂(meridionalMeasure (α - 2)) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hΦ : ∀ s, HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * (|s| ^ (p - 2) * s)) s :=
    hasDerivAt_abs_rpow_of_gt_one hp1
  have hΦ' : ∀ s, HasDerivAt (fun x : ℝ ↦ p * (|x| ^ (p - 2) * x))
      (p * (p - 1) * |s| ^ (p - 2)) s :=
    hasDerivAt_signed_rpow_of_two_le hp
  have hcont_f : ContinuousOn f meridionalHalfPlane := hf.continuousOn
  have hcont_r : ContinuousOn (partialRho f) meridionalHalfPlane :=
    (differentiableOn_partialRho_of_contDiffOn hf).continuousOn
  have hcont_z : ContinuousOn (partialZ f) meridionalHalfPlane :=
    (differentiableOn_partialZ_of_contDiffOn hf).continuousOn
  have hcont_Φ' : ContinuousOn (fun q ↦ p * (|f q| ^ (p - 2) * f q)) meridionalHalfPlane :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hΦ' s).continuousAt).comp_continuousOn hcont_f
  have hcont_Φ'' : ContinuousOn (fun q ↦ p * (p - 1) * |f q| ^ (p - 2)) meridionalHalfPlane :=
    (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)))
      |>.comp_continuousOn hcont_f
  have hbd : ∀ q ∈ meridionalHalfPlane, |p * (|f q| ^ (p - 2) * f q)| ≤ p * |f q| ^ (p - 1) :=
    fun q _ ↦ by rw [abs_mul, abs_of_pos hp0, abs_rpow_sub_two_mul_eq hp1]
  have hgrad_ae : ∀ᵐ q ∂(volume.restrict meridionalHalfPlane),
      p * (p - 1) * |f q| ^ (p - 2) * gradSq2D f q * q.1 ^ α =
        (4 * (p - 1) / p) * (gradSq2D (halfPower p f) q * q.1 ^ α) := by
    filter_upwards [gradSq2D_halfPower_ae_eq hp1 hf] with q hchain
    have hmul : p * ((p - 1) * |f q| ^ (p - 2) * gradSq2D f q) =
        (4 * (p - 1) / p) * gradSq2D (halfPower p f) q := by
      rw [← hchain]; field_simp [hp0.ne']
    calc p * (p - 1) * |f q| ^ (p - 2) * gradSq2D f q * q.1 ^ α
        = (p * ((p - 1) * |f q| ^ (p - 2) * gradSq2D f q)) * q.1 ^ α := by ring
      _ = (4 * (p - 1) / p) * (gradSq2D (halfPower p f) q * q.1 ^ α) := by rw [hmul]; ring
  have h0_r' : ∀ᵐ z : ℝ,
      Tendsto (fun r ↦ p * (|f (r, z)| ^ (p - 2) * f (r, z)) * partialRho f (r, z) * r ^ α)
        (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [h0_r] with z hz
    exact tendsto_rpow_mul_zero_of_abs_le self_mem_nhdsWithin
      (fun r _ ↦ by rw [abs_mul, abs_of_pos hp0, abs_rpow_sub_two_mul_eq hp1]) hz
  have htop_r' : ∀ᵐ z : ℝ,
      Tendsto (fun r ↦ p * (|f (r, z)| ^ (p - 2) * f (r, z)) * partialRho f (r, z) * r ^ α)
        atTop (𝓝 0) := by
    filter_upwards [htop_r] with z hz
    exact tendsto_rpow_mul_zero_of_abs_le (eventually_gt_atTop 0)
      (fun r _ ↦ by rw [abs_mul, abs_of_pos hp0, abs_rpow_sub_two_mul_eq hp1]) hz
  have hibp := weightedRadialOp_ibp_of_hasDerivAt (α := α) (κ := κ) hp0.ne' hΦ hΦ' hf
    (integrableOn_mul_of_abs_le hcont_Φ' (continuousOn_partialRho_partialRho hf) hint_rr hbd)
    (integrableOn_mul_of_abs_le hcont_Φ' hcont_r hint_r1 hbd)
    (integrableOn_mul_of_abs_le hcont_Φ' (continuousOn_partialZ_partialZ hf) hint_zz hbd)
    (integrableOn_mul_of_abs_le hcont_Φ' hcont_z hint_z0 hbd)
    (integrableOn_grad_component_of_ae_le hcont_Φ'' hcont_r hint_grad
      (fun q _ ↦ mul_nonneg (by nlinarith) (Real.rpow_nonneg (abs_nonneg _) _))
      (fun q ↦ by rw [gradSq2D_apply]; linarith [sq_nonneg (partialZ f q)])
      (hgrad_ae.mono fun _ h ↦ h.le))
    (integrableOn_grad_component_of_ae_le hcont_Φ'' hcont_z hint_grad
      (fun q _ ↦ mul_nonneg (by nlinarith) (Real.rpow_nonneg (abs_nonneg _) _))
      (fun q ↦ by rw [gradSq2D_apply]; linarith [sq_nonneg (partialRho f q)])
      (hgrad_ae.mono fun _ h ↦ h.le))
    hint_mass h0_r' htop_r' h0_f htop_f
  have hlhs : ∫ q, (p * (|f q| ^ (p - 2) * f q) / p) * weightedRadialOp κ f q
        ∂(meridionalMeasure α) =
      ∫ q, |f q| ^ (p - 2) * f q * weightedRadialOp κ f q ∂(meridionalMeasure α) := by
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [mul_div_cancel_left₀ _ hp0.ne']
  have hgrad_int : ∫ q, p * (p - 1) * |f q| ^ (p - 2) * gradSq2D f q ∂(meridionalMeasure α) =
      (4 * (p - 1) / p) * ∫ q, gradSq2D (halfPower p f) q ∂(meridionalMeasure α) := by
    rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq, ← integral_const_mul]
    exact integral_congr_ae hgrad_ae
  have hmass_int : ∫ q, |f q| ^ p ∂(meridionalMeasure (α - 2)) =
      ∫ q, halfPower p f q ^ 2 ∂(meridionalMeasure (α - 2)) :=
    integral_congr_ae (Eventually.of_forall fun q ↦ (halfPower_sq f q).symm)
  rw [hlhs, hgrad_int, hmass_int] at hibp
  rw [hibp]
  field_simp [hp0.ne']

/-- Renormalized $L^p$ diffusion identity for the radial Laplacian $L_\kappa$ in the regime
$1 < p < 2$, obtained by passing to the limit $\varepsilon \downarrow 0$ in
`diffusion_renormalized_eq`. -/
theorem weightedRadialOp_diffusion_identity_of_lt_two {α κ p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane)
    (hint_rr : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho (partialRho f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho f q| * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ (partialZ f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ f q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p f) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |f q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ (p - 1) * |partialRho f (r, z)| * r ^ α)
      (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ (p - 1) * |partialRho f (r, z)| * r ^ α)
      atTop (𝓝 0))
    (h0_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0)) :
    ∫ q, |f q| ^ (p - 2) * f q * weightedRadialOp κ f q ∂(meridionalMeasure α) =
      -(4 * (p - 1) / p ^ 2) * ∫ q, gradSq2D (halfPower p f) q ∂(meridionalMeasure α) -
        ((κ - α) * (α - 1) / p) * ∫ q, halfPower p f q ^ 2 ∂(meridionalMeasure (α - 2)) := by
  have hint_L : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |weightedRadialOp κ f q| * q.1 ^ α)
      meridionalHalfPlane := by
    have hcont_abs_f : ContinuousOn (fun q ↦ |f q| ^ (p - 1)) meridionalHalfPlane :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).comp_continuousOn hf.continuousOn
    have hcont_abs_L : ContinuousOn (fun q ↦ |weightedRadialOp κ f q|) meridionalHalfPlane :=
      continuous_abs.comp_continuousOn (continuousOn_weightedRadialOp κ hf)
    have hdom_int : IntegrableOn
        (fun q ↦ |f q| ^ (p - 1) * |partialRho (partialRho f) q| * q.1 ^ α +
          |κ| * (|f q| ^ (p - 1) * |partialRho f q| * q.1 ^ (α - 1)) +
          |f q| ^ (p - 1) * |partialZ (partialZ f) q| * q.1 ^ α)
        meridionalHalfPlane :=
      (hint_rr.add (hint_r1.const_mul |κ|)).add hint_zz
    refine integrableOn_of_ae_nonneg_le
      (((hcont_abs_f.mul hcont_abs_L).mul (continuousOn_fst_rpow α)).aestronglyMeasurable
        measurableSet_meridionalHalfPlane)
      hdom_int ?_
    filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
    have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    have hfp : 0 ≤ |f q| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg _) _
    have hrα : 0 ≤ q.1 ^ α := Real.rpow_nonneg hr.le α
    refine ⟨mul_nonneg (mul_nonneg hfp (abs_nonneg _)) hrα, ?_⟩
    have htri : |weightedRadialOp κ f q| ≤
        |partialRho (partialRho f) q| + (|κ| / q.1) * |partialRho f q| +
          |partialZ (partialZ f) q| := by
      rw [weightedRadialOp_apply]
      calc |partialRho (partialRho f) q + (κ / q.1) * partialRho f q + partialZ (partialZ f) q|
          ≤ |partialRho (partialRho f) q + (κ / q.1) * partialRho f q| +
              |partialZ (partialZ f) q| := abs_add_le _ _
        _ ≤ |partialRho (partialRho f) q| + |(κ / q.1) * partialRho f q| +
              |partialZ (partialZ f) q| := add_le_add_left (abs_add_le _ _) _
        _ = |partialRho (partialRho f) q| + (|κ| / q.1) * |partialRho f q| +
              |partialZ (partialZ f) q| := by rw [abs_mul, abs_div, abs_of_pos hr]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hfp) hrα
    have hpow : q.1 ^ (α - 1) = q.1 ^ α / q.1 := by rw [Real.rpow_sub hr, Real.rpow_one]
    refine hmul.trans_eq ?_
    rw [hpow]
    ring
  obtain ⟨hlhs_lim, hrhs_lim⟩ :=
    diffusion_renormalized_tendsto (α := α) (κ := κ) hp1 hp2 hf hint_L hint_grad hint_mass
  have heq : (fun ε ↦ ∫ q, (convexRenormDeriv p ε (f q) / p) * weightedRadialOp κ f q
        ∂(meridionalMeasure α)) =ᶠ[𝓝[>] 0]
      fun ε ↦ -(1 / p) * ∫ q, convexRenormDeriv2 p ε (f q) * gradSq2D f q
          ∂(meridionalMeasure α) -
        ((κ - α) * (α - 1) / p) * ∫ q, convexRenorm p ε (f q) ∂(meridionalMeasure (α - 2)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact diffusion_renormalized_eq hp1 hp2 hε hf hint_rr hint_r1 hint_zz hint_z0 hint_grad
      hint_mass h0_r htop_r h0_f htop_f
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr' heq.symm)

/-- Unified $L^p$ diffusion identity for the radial Laplacian $L_\kappa$ for all $p > 1$ and
arbitrary $\alpha, \kappa \in \mathbb{R}$, uniting direct $p \ge 2$ integration by parts with
convex renormalization for $1 < p < 2$. -/
theorem weightedRadialOp_diffusion_identity {α κ p : ℝ} (hp : 1 < p)
    {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane)
    (hint_rr : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho (partialRho f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho f q| * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ (partialZ f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ f q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p f) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |f q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ (p - 1) * |partialRho f (r, z)| * r ^ α)
      (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ (p - 1) * |partialRho f (r, z)| * r ^ α)
      atTop (𝓝 0))
    (h0_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0)) :
    ∫ q, |f q| ^ (p - 2) * f q * weightedRadialOp κ f q ∂(meridionalMeasure α) =
      -(4 * (p - 1) / p ^ 2) * ∫ q, gradSq2D (halfPower p f) q ∂(meridionalMeasure α) -
        ((κ - α) * (α - 1) / p) * ∫ q, halfPower p f q ^ 2 ∂(meridionalMeasure (α - 2)) := by
  rcases lt_or_ge p 2 with hp2 | hp2
  · exact weightedRadialOp_diffusion_identity_of_lt_two hp hp2 hf hint_rr hint_r1 hint_zz hint_z0
      hint_grad hint_mass h0_r htop_r h0_f htop_f
  · exact weightedRadialOp_diffusion_identity_of_two_le hp2 hf hint_rr hint_r1 hint_zz hint_z0
      hint_grad hint_mass h0_r htop_r h0_f htop_f

/-- Weighted diffusion integration by parts for the five-dimensional Bessel Laplacian $\Delta_5$
for all $p > 1$:
$$\int |f|^{p-2} f \, \Delta_5 f \, d\mu_\alpha
= -\frac{4(p-1)}{p^2} \int |\nabla H|^2 \, d\mu_\alpha
  - \frac{(3-\alpha)(\alpha-1)}{p} \int H^2 \, d\mu_{\alpha - 2}, \qquad H = |f|^{p/2}.$$ -/
theorem diffusion_identity {α p : ℝ} (hp : 1 < p)
    {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane)
    (hint_rr : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho (partialRho f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho f q| * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ (partialZ f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ f q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p f) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |f q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ (p - 1) * |partialRho f (r, z)| * r ^ α)
      (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ (p - 1) * |partialRho f (r, z)| * r ^ α)
      atTop (𝓝 0))
    (h0_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0)) :
    ∫ q, |f q| ^ (p - 2) * f q * besselLaplacian5 f q ∂(meridionalMeasure α) =
      -(4 * (p - 1) / p ^ 2) * ∫ q, gradSq2D (halfPower p f) q ∂(meridionalMeasure α) -
        ((3 - α) * (α - 1) / p) * ∫ q, halfPower p f q ^ 2 ∂(meridionalMeasure (α - 2)) := by
  have h := weightedRadialOp_diffusion_identity (α := α) (κ := 3) hp hf
    hint_rr hint_r1 hint_zz hint_z0 hint_grad hint_mass h0_r htop_r h0_f htop_f
  have heq : (fun q ↦ |f q| ^ (p - 2) * f q * weightedRadialOp 3 f q) =
      fun q ↦ |f q| ^ (p - 2) * f q * besselLaplacian5 f q :=
    funext fun q ↦ by rw [weightedRadialOp_three_eq_besselLaplacian5]
  rwa [heq] at h

/-- Companion form of `diffusion_identity` expressing the weighted $\Delta_5$ pairing as the
negative of the diffusion quadratic form `diffusionForm α p (halfPower p f)`. -/
theorem diffusion_identity_eq_neg_diffusionForm {α p : ℝ} (hp : 1 < p)
    {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane)
    (hint_rr : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho (partialRho f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialRho f q| * q.1 ^ (α - 1))
      meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ (partialZ f) q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ |f q| ^ (p - 1) * |partialZ f q| * q.1 ^ α)
      meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p f) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |f q| ^ p * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ (p - 1) * |partialRho f (r, z)| * r ^ α)
      (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ (p - 1) * |partialRho f (r, z)| * r ^ α)
      atTop (𝓝 0))
    (h0_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ p * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_f : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |f (r, z)| ^ p * r ^ (α - 1)) atTop (𝓝 0)) :
    ∫ q, |f q| ^ (p - 2) * f q * besselLaplacian5 f q ∂(meridionalMeasure α) =
      -diffusionForm α p (halfPower p f) := by
  rw [diffusion_identity hp hf hint_rr hint_r1 hint_zz hint_z0 hint_grad hint_mass
    h0_r htop_r h0_f htop_f, diffusionForm_def]
  ring

/-- Quadratic ($p = 2$) specialization of `diffusion_identity` for the five-dimensional Bessel
Laplacian $\Delta_5$:
$$\int G \, \Delta_5 G \, d\mu_\alpha
= -\int |\nabla G|^2 \, d\mu_\alpha
  - \frac{(3 - \alpha)(\alpha - 1)}{2} \int G^2 \, d\mu_{\alpha - 2}.$$ -/
theorem diffusion_identity_sq {α : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ 2 G meridionalHalfPlane)
    (hint_rr : IntegrableOn (fun q ↦ G q * partialRho (partialRho G) q * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ G q * partialRho G q * q.1 ^ (α - 1)) meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ G q * partialZ (partialZ G) q * q.1 ^ α) meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ G q * partialZ G q * q.1 ^ α) meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D G q * q.1 ^ α) meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ G q ^ 2 * q.1 ^ (α - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ G (r, z) * partialRho G (r, z) * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ G (r, z) * partialRho G (r, z) * r ^ α) atTop (𝓝 0))
    (h0_G : ∀ᵐ z : ℝ, Tendsto (fun r ↦ G (r, z) ^ 2 * r ^ (α - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_G : ∀ᵐ z : ℝ, Tendsto (fun r ↦ G (r, z) ^ 2 * r ^ (α - 1)) atTop (𝓝 0)) :
    ∫ q, G q * besselLaplacian5 G q ∂(meridionalMeasure α) =
      -∫ q, gradSq2D G q ∂(meridionalMeasure α) -
        ((3 - α) * (α - 1) / 2) * ∫ q, G q ^ 2 ∂(meridionalMeasure (α - 2)) := by
  have hΦ : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := fun s ↦ by
    simpa [pow_one] using hasDerivAt_pow 2 s
  have hΦ' : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  have hcont_r := (differentiableOn_partialRho_of_contDiffOn hG).continuousOn
  have hcont_z := (differentiableOn_partialZ_of_contDiffOn hG).continuousOn
  have hint_rr' : IntegrableOn (fun q ↦ 2 * G q * partialRho (partialRho G) q * q.1 ^ α)
      meridionalHalfPlane :=
    (hint_rr.const_mul 2).congr (Eventually.of_forall fun _ ↦ by ring)
  have hint_r1' : IntegrableOn (fun q ↦ 2 * G q * partialRho G q * q.1 ^ (α - 1))
      meridionalHalfPlane :=
    (hint_r1.const_mul 2).congr (Eventually.of_forall fun _ ↦ by ring)
  have hint_zz' : IntegrableOn (fun q ↦ 2 * G q * partialZ (partialZ G) q * q.1 ^ α)
      meridionalHalfPlane :=
    (hint_zz.const_mul 2).congr (Eventually.of_forall fun _ ↦ by ring)
  have hint_z0' : IntegrableOn (fun q ↦ 2 * G q * partialZ G q * q.1 ^ α) meridionalHalfPlane :=
    (hint_z0.const_mul 2).congr (Eventually.of_forall fun _ ↦ by ring)
  have hint_gr' : IntegrableOn (fun q ↦ 2 * partialRho G q ^ 2 * q.1 ^ α)
      meridionalHalfPlane := by
    refine integrableOn_of_ae_nonneg_le
      (((continuousOn_const.mul (hcont_r.pow 2)).mul (continuousOn_fst_rpow α)).aestronglyMeasurable
        measurableSet_meridionalHalfPlane)
      (hint_grad.const_mul 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
    have hr : 0 ≤ q.1 ^ α := Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le α
    have hle : partialRho G q ^ 2 ≤ gradSq2D G q := by
      rw [gradSq2D_apply]; linarith [sq_nonneg (partialZ G q)]
    refine ⟨by positivity, ?_⟩
    have := mul_le_mul_of_nonneg_right hle hr
    nlinarith
  have hint_gz' : IntegrableOn (fun q ↦ 2 * partialZ G q ^ 2 * q.1 ^ α) meridionalHalfPlane := by
    refine integrableOn_of_ae_nonneg_le
      (((continuousOn_const.mul (hcont_z.pow 2)).mul (continuousOn_fst_rpow α)).aestronglyMeasurable
        measurableSet_meridionalHalfPlane)
      (hint_grad.const_mul 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane] with q hq
    have hr : 0 ≤ q.1 ^ α := Real.rpow_nonneg ((mem_meridionalHalfPlane_iff q).mp hq).le α
    have hle : partialZ G q ^ 2 ≤ gradSq2D G q := by
      rw [gradSq2D_apply]; linarith [sq_nonneg (partialRho G q)]
    refine ⟨by positivity, ?_⟩
    have := mul_le_mul_of_nonneg_right hle hr
    nlinarith
  have h0_r' : ∀ᵐ z : ℝ,
      Tendsto (fun r ↦ 2 * G (r, z) * partialRho G (r, z) * r ^ α) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [h0_r] with z hz
    simpa [mul_assoc] using hz.const_mul 2
  have htop_r' : ∀ᵐ z : ℝ,
      Tendsto (fun r ↦ 2 * G (r, z) * partialRho G (r, z) * r ^ α) atTop (𝓝 0) := by
    filter_upwards [htop_r] with z hz
    simpa [mul_assoc] using hz.const_mul 2
  have hibp := weightedRadialOp_ibp_of_hasDerivAt (α := α) (κ := 3) (p := 2) (by norm_num)
    hΦ hΦ' hG hint_rr' hint_r1' hint_zz' hint_z0' hint_gr' hint_gz' hint_mass
    h0_r' htop_r' h0_G htop_G
  have hlhs : ∫ q, (2 * G q / 2) * weightedRadialOp 3 G q ∂(meridionalMeasure α) =
      ∫ q, G q * besselLaplacian5 G q ∂(meridionalMeasure α) := by
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [weightedRadialOp_three_eq_besselLaplacian5]; ring
  have hgr : ∫ q, (2 : ℝ) * gradSq2D G q ∂(meridionalMeasure α) =
      2 * ∫ q, gradSq2D G q ∂(meridionalMeasure α) := integral_const_mul 2 _
  rw [hlhs, hgr] at hibp
  linarith

/-- Diffusion integration by parts for the canonical Grad--Shafranov operator
`TauCeti.PDE.gradShafranovOp` ($\Delta^* = L_{-1}$) for all $p > 1$ and $\beta \in \mathbb{R}$,
with $Q = |\Gamma|^{p/2}$:
$$\int |\Gamma|^{p-2} \Gamma \, \Delta^* \Gamma \, d\mu_\beta
= -\frac{4(p-1)}{p^2} \int |\nabla Q|^2 \, d\mu_\beta
  + \frac{(\beta - 1)(\beta + 1)}{p} \int Q^2 \, d\mu_{\beta - 2}.$$ -/
theorem gradShafranov_diffusion_identity {β p : ℝ} (hp : 1 < p)
    {Γ : ℝ × ℝ → ℝ}
    (hΓ : ContDiffOn ℝ 2 Γ meridionalHalfPlane)
    (hint_rr : IntegrableOn (fun q ↦ |Γ q| ^ (p - 1) * |partialRho (partialRho Γ) q| * q.1 ^ β)
      meridionalHalfPlane)
    (hint_r1 : IntegrableOn (fun q ↦ |Γ q| ^ (p - 1) * |partialRho Γ q| * q.1 ^ (β - 1))
      meridionalHalfPlane)
    (hint_zz : IntegrableOn (fun q ↦ |Γ q| ^ (p - 1) * |partialZ (partialZ Γ) q| * q.1 ^ β)
      meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ |Γ q| ^ (p - 1) * |partialZ Γ q| * q.1 ^ β)
      meridionalHalfPlane)
    (hint_grad : IntegrableOn (fun q ↦ gradSq2D (halfPower p Γ) q * q.1 ^ β)
      meridionalHalfPlane)
    (hint_mass : IntegrableOn (fun q ↦ |Γ q| ^ p * q.1 ^ (β - 2)) meridionalHalfPlane)
    (h0_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |Γ (r, z)| ^ (p - 1) * |partialRho Γ (r, z)| * r ^ β)
      (𝓝[>] 0) (𝓝 0))
    (htop_r : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |Γ (r, z)| ^ (p - 1) * |partialRho Γ (r, z)| * r ^ β)
      atTop (𝓝 0))
    (h0_Γ : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |Γ (r, z)| ^ p * r ^ (β - 1)) (𝓝[>] 0) (𝓝 0))
    (htop_Γ : ∀ᵐ z : ℝ, Tendsto (fun r ↦ |Γ (r, z)| ^ p * r ^ (β - 1)) atTop (𝓝 0)) :
    ∫ q, |Γ q| ^ (p - 2) * Γ q * gradShafranovOp Γ q ∂(meridionalMeasure β) =
      -(4 * (p - 1) / p ^ 2) * ∫ q, gradSq2D (halfPower p Γ) q ∂(meridionalMeasure β) +
        ((β - 1) * (β + 1) / p) * ∫ q, halfPower p Γ q ^ 2 ∂(meridionalMeasure (β - 2)) := by
  have h := weightedRadialOp_diffusion_identity (α := β) (κ := -1) hp hΓ
    hint_rr hint_r1 hint_zz hint_z0 hint_grad hint_mass h0_r htop_r h0_Γ htop_Γ
  have heq : (fun q ↦ |Γ q| ^ (p - 2) * Γ q * weightedRadialOp (-1) Γ q) =
      fun q ↦ |Γ q| ^ (p - 2) * Γ q * gradShafranovOp Γ q :=
    funext fun q ↦ by rw [weightedRadialOp_neg_one_eq_gradShafranovOp]
  rw [heq] at h
  rw [h]
  ring

/-! ### 5. Bilinear integration by parts for $\Delta_5$ on compactly supported tests -/

private lemma IsSmoothCompactMeridional.tendsto_mul_rpow_zero {h : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) (α z : ℝ) :
    Tendsto (fun r ↦ h (r, z) * r ^ α) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, _, hts⟩ := hh.slice_r z
  have hnot : (0 : ℝ) ∉ tsupport (fun r ↦ h (r, z)) := fun hmem ↦ absurd (hts hmem) (lt_irrefl 0)
  have hev : (fun r ↦ h (r, z)) =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hev' : (fun r ↦ h (r, z) * r ^ α) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) :=
    (hev.filter_mono nhdsWithin_le_nhds).mono fun r hr ↦ by dsimp only at hr ⊢; simp [hr]
  exact tendsto_const_nhds.congr' hev'.symm

private lemma IsSmoothCompactMeridional.tendsto_mul_rpow_atTop {h : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) (α z : ℝ) :
    Tendsto (fun r ↦ h (r, z) * r ^ α) atTop (𝓝 0) := by
  obtain ⟨_, hcs, _⟩ := hh.slice_r z
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hcs
  have hev' : (fun r ↦ h (r, z) * r ^ α) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
    (hcs.filter_mono _root_.atTop_le_cocompact).mono fun r hr ↦ by dsimp only at hr ⊢; simp [hr]
  exact tendsto_const_nhds.congr' hev'.symm

/-- Bilinear integration by parts for $\Delta_5$ on $C_c^\infty((0, \infty) \times \mathbb{R})$
against $d\mu_\alpha = r^\alpha\,dr\,dz$:
$$\int f \, \Delta_5 g \, d\mu_\alpha
= -\int (\partial_r f \, \partial_r g + \partial_z f \, \partial_z g) \, d\mu_\alpha
  + (3 - \alpha) \int f \, \partial_r g \, d\mu_{\alpha - 1}.$$ -/
theorem besselLaplacian5_bilinear_ibp {α : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : IsSmoothCompactMeridional f) (hg : IsSmoothCompactMeridional g) :
    ∫ q, f q * besselLaplacian5 g q ∂(meridionalMeasure α) =
      -∫ q, (partialRho f q * partialRho g q + partialZ f q * partialZ g q)
          ∂(meridionalMeasure α) +
        (3 - α) * ∫ q, f q * partialRho g q ∂(meridionalMeasure (α - 1)) := by
  have hfr : IsSmoothCompactMeridional (partialRho f) := hf.partialRho_mem
  have hfz : IsSmoothCompactMeridional (partialZ f) := hf.partialZ_mem
  have hgr : IsSmoothCompactMeridional (partialRho g) := hg.partialRho_mem
  have hgz : IsSmoothCompactMeridional (partialZ g) := hg.partialZ_mem
  have hgrr : IsSmoothCompactMeridional (partialRho (partialRho g)) := hgr.partialRho_mem
  have hgzz : IsSmoothCompactMeridional (partialZ (partialZ g)) := hgz.partialZ_mem
  have hf_diff : DifferentiableOn ℝ f meridionalHalfPlane :=
    (hf.contDiff.differentiable (by simp)).differentiableOn
  have hgr_diff : DifferentiableOn ℝ (partialRho g) meridionalHalfPlane :=
    (hgr.contDiff.differentiable (by simp)).differentiableOn
  have hgz_diff : DifferentiableOn ℝ (partialZ g) meridionalHalfPlane :=
    (hgz.contDiff.differentiable (by simp)).differentiableOn
  have hint_fr_gr : IntegrableOn (fun q ↦ partialRho f q * partialRho g q * q.1 ^ α)
      meridionalHalfPlane := (hfr.mul hgr).integrableOn_mul_rpow α
  have hint_f_grr : IntegrableOn (fun q ↦ f q * partialRho (partialRho g) q * q.1 ^ α)
      meridionalHalfPlane := (hf.mul hgrr).integrableOn_mul_rpow α
  have hint_f_gr1 : IntegrableOn (fun q ↦ f q * partialRho g q * q.1 ^ (α - 1))
      meridionalHalfPlane := (hf.mul hgr).integrableOn_mul_rpow (α - 1)
  have hint_f_gz : IntegrableOn (fun q ↦ f q * partialZ g q * q.1 ^ α) meridionalHalfPlane :=
    (hf.mul hgz).integrableOn_mul_rpow α
  have hint_fz_gz : IntegrableOn (fun q ↦ partialZ f q * partialZ g q * q.1 ^ α)
      meridionalHalfPlane := (hfz.mul hgz).integrableOn_mul_rpow α
  have hint_f_gzz : IntegrableOn (fun q ↦ f q * partialZ (partialZ g) q * q.1 ^ α)
      meridionalHalfPlane := (hf.mul hgzz).integrableOn_mul_rpow α
  have h0 : ∀ᵐ z : ℝ, Tendsto (fun r ↦ f (r, z) * partialRho g (r, z) * r ^ α) (𝓝[>] 0) (𝓝 0) :=
    Eventually.of_forall fun z ↦ (hf.mul hgr).tendsto_mul_rpow_zero α z
  have htop : ∀ᵐ z : ℝ, Tendsto (fun r ↦ f (r, z) * partialRho g (r, z) * r ^ α) atTop (𝓝 0) :=
    Eventually.of_forall fun z ↦ (hf.mul hgr).tendsto_mul_rpow_atTop α z
  have hibp_r := integral_meridional_partialRho_mul_eq (α := α) hf_diff hgr_diff
    hint_fr_gr hint_f_grr hint_f_gr1 h0 htop
  have hibp_z := integral_meridional_partialZ_mul_eq (α := α) hf_diff hgz_diff
    hint_f_gz hint_fz_gz hint_f_gzz
  have hint_3 : IntegrableOn (fun q ↦ f q * ((3 / q.1) * partialRho g q) * q.1 ^ α)
      meridionalHalfPlane := by
    refine (hint_f_gr1.const_mul (3 : ℝ)).congr
      (ae_restrict_of_forall_mem measurableSet_meridionalHalfPlane fun q hq ↦ ?_)
    have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    dsimp only
    rw [Real.rpow_sub hr, Real.rpow_one]
    ring
  have h3_eval : ∫ q, f q * ((3 / q.1) * partialRho g q) ∂(meridionalMeasure α) =
      3 * ∫ q, f q * partialRho g q ∂(meridionalMeasure (α - 1)) := by
    rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun q hq ↦ ?_
    have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    rw [Real.rpow_sub hr, Real.rpow_one]
    ring
  have hlhs_split : ∫ q, f q * besselLaplacian5 g q ∂(meridionalMeasure α) =
      ∫ q, f q * partialRho (partialRho g) q ∂(meridionalMeasure α) +
        ∫ q, f q * ((3 / q.1) * partialRho g q) ∂(meridionalMeasure α) +
        ∫ q, f q * partialZ (partialZ g) q ∂(meridionalMeasure α) := by
    have h1 := (integrable_meridionalMeasure_iff α _).mpr hint_f_grr
    have h2 := (integrable_meridionalMeasure_iff α _).mpr hint_3
    have h3 := (integrable_meridionalMeasure_iff α _).mpr hint_f_gzz
    have h12 : Integrable (fun q ↦ f q * partialRho (partialRho g) q +
        f q * ((3 / q.1) * partialRho g q)) (meridionalMeasure α) := h1.add h2
    rw [← integral_add h1 h2, ← integral_add h12 h3]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [besselLaplacian5_apply]; ring
  have hgrad_split :
      ∫ q, (partialRho f q * partialRho g q + partialZ f q * partialZ g q) ∂(meridionalMeasure α) =
        ∫ q, partialRho f q * partialRho g q ∂(meridionalMeasure α) +
          ∫ q, partialZ f q * partialZ g q ∂(meridionalMeasure α) :=
    integral_add ((integrable_meridionalMeasure_iff α _).mpr hint_fr_gr)
      ((integrable_meridionalMeasure_iff α _).mpr hint_fz_gz)
  rw [hlhs_split, hibp_r, h3_eval, hibp_z, hgrad_split]
  ring

/-- Skew-symmetric pairing identity for $\Delta_5$ in $L^2(d\mu_\alpha)$ on
$C_c^\infty((0, \infty) \times \mathbb{R})$, exhibiting formal self-adjointness precisely when
$\alpha = 3$:
$$\int f \, \Delta_5 g \, d\mu_\alpha - \int (\Delta_5 f) \, g \, d\mu_\alpha
= (3 - \alpha) \int (f \, \partial_r g - \partial_r f \, g) \, d\mu_{\alpha - 1}.$$ -/
theorem besselLaplacian5_skew_pairing {α : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : IsSmoothCompactMeridional f) (hg : IsSmoothCompactMeridional g) :
    ∫ q, f q * besselLaplacian5 g q ∂(meridionalMeasure α) -
        ∫ q, besselLaplacian5 f q * g q ∂(meridionalMeasure α) =
      (3 - α) * ∫ q, (f q * partialRho g q - partialRho f q * g q)
        ∂(meridionalMeasure (α - 1)) := by
  have hfg := besselLaplacian5_bilinear_ibp (α := α) hf hg
  have hgf := besselLaplacian5_bilinear_ibp (α := α) hg hf
  have hcomm_lhs : ∫ q, besselLaplacian5 f q * g q ∂(meridionalMeasure α) =
      ∫ q, g q * besselLaplacian5 f q ∂(meridionalMeasure α) :=
    integral_congr_ae (Eventually.of_forall fun q ↦ mul_comm _ _)
  have hcomm_grad :
      ∫ q, (partialRho g q * partialRho f q + partialZ g q * partialZ f q) ∂(meridionalMeasure α) =
        ∫ q, (partialRho f q * partialRho g q + partialZ f q * partialZ g q)
          ∂(meridionalMeasure α) :=
    integral_congr_ae (Eventually.of_forall fun q ↦ by ring)
  have hcomm_r : ∫ q, g q * partialRho f q ∂(meridionalMeasure (α - 1)) =
      ∫ q, partialRho f q * g q ∂(meridionalMeasure (α - 1)) :=
    integral_congr_ae (Eventually.of_forall fun q ↦ mul_comm _ _)
  have hsub : ∫ q, (f q * partialRho g q - partialRho f q * g q) ∂(meridionalMeasure (α - 1)) =
      ∫ q, f q * partialRho g q ∂(meridionalMeasure (α - 1)) -
        ∫ q, partialRho f q * g q ∂(meridionalMeasure (α - 1)) :=
    integral_sub
      ((integrable_meridionalMeasure_iff (α - 1) _).mpr
        ((hf.mul hg.partialRho_mem).integrableOn_mul_rpow (α - 1)))
      ((integrable_meridionalMeasure_iff (α - 1) _).mpr
        ((hf.partialRho_mem.mul hg).integrableOn_mul_rpow (α - 1)))
  rw [hcomm_lhs, hfg, hgf, hcomm_grad, hcomm_r, hsub]
  ring

end Papers.arxiv_2605_01875
