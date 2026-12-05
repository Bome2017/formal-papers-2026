module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurkirat Wadhwa, "When Protection Hurts: A
   Cytokine Storm Theory of Supply Chain Overreaction", arXiv:2610.33750,
   https://arxiv.org/abs/2610.33750. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gurkirat Wadhwa,
"When Protection Hurts: A Cytokine Storm Theory of Supply Chain Overreaction",
arXiv:2610.33750 (v1), https://arxiv.org/abs/2610.33750.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2610_33750/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2610_33750.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Single-Firm Optimization, Comparative Statics, and Storm Thresholds

This module establishes the analytical results for the single-firm supply-chain response model and
its single-firm numerical benchmarks:

1. **Derivatives and strict convexity**: first and second strict derivatives of `totalLoss`,
   positivity of the second derivative, strict monotonicity of the marginal loss, and strict
   convexity of `totalLoss` on $\mathbb{R}$ and $[0, \infty)$.
2. **Existence, uniqueness, and closed-form optimal response**: unique root of the first-order
   optimality equation $2 \theta R = \mu D e^{-\mu R}$, equivalence between constrained
   minimization on $[0, \infty)$ and the first-order condition, strict positivity and strict
   optimality of `optimalResponse`, and the principal-branch Lambert $W$ formula
   $R^\star = W_0(\mu^2 D / (2 \theta)) / \mu$.
3. **Comparative statics**: explicit implicit-function-theorem strict derivatives and signs
   $\partial R^\star / \partial D > 0$ and $\partial R^\star / \partial \theta < 0$, together with
   global strict monotonicity in $D$ and strict antitonicity in $\theta$ on $(0, \infty)$.
4. **Critical response threshold, storm-free optimum, and proportional heuristic**: characterization
   of `IsCytokineStorm` via $R > R_c = \sqrt{D / \theta}$, proof that $R^\star < R_c$,
   $\mathrm{CSI}(R^\star) \le (2 e)^{-1} < 1$, and `¬ IsCytokineStorm` at the optimal response, and
   characterization of storm onset under the proportional rule $R = \alpha D$ via
   $\alpha > \alpha_c = 1 / \sqrt{D \theta}$.
5. **Single-firm numerical benchmarks**: exact threshold evaluations $R_c = 10$ and $\alpha_c = 1$
   at $D = 10, \theta = 1 / 10$, tight enclosure $R^\star \in (4.22, 4.23)$ at
   $D = 10, \mu = 3 / 10, \theta = 1 / 10$, and exact Cytokine Storm Index values and storm
   classifications across the proportional-gain grid
   $\alpha \in \{0.1, 0.3, 0.5, 0.8, 1.1, 1.4, 1.6, 2.0\}$.

## Main declarations

* `SupplyChainStorm.hasStrictDerivAt_totalLoss`, `SupplyChainStorm.deriv_totalLoss`,
  `SupplyChainStorm.hasStrictDerivAt_deriv_totalLoss`, `SupplyChainStorm.deriv_deriv_totalLoss_pos`,
  `SupplyChainStorm.strictMono_deriv_totalLoss`, `SupplyChainStorm.strictConvexOn_univ_totalLoss`,
  `SupplyChainStorm.strictConvexOn_totalLoss`: calculus and strict convexity of `totalLoss`.
* `SupplyChainStorm.existsUnique_foc_root`, `SupplyChainStorm.isMinOn_totalLoss_iff_foc`,
  `SupplyChainStorm.existsUnique_minimizer_totalLoss`, `SupplyChainStorm.optimalResponse_foc`,
  `SupplyChainStorm.optimalResponse_pos`, `SupplyChainStorm.isMinOn_optimalResponse`,
  `SupplyChainStorm.totalLoss_optimalResponse_lt`, `SupplyChainStorm.eq_optimalResponse_iff_foc`,
  `SupplyChainStorm.strictConvexOn_and_existsUnique_optimalResponse`,
  `SupplyChainStorm.optimalResponse_eq_lambertW`: unique optimal response and Lambert $W$ formula.
* `SupplyChainStorm.hasStrictDerivAt_optimalResponse_D`,
  `SupplyChainStorm.deriv_optimalResponse_D_pos`,
  `SupplyChainStorm.strictMonoOn_optimalResponse_D`,
  `SupplyChainStorm.hasStrictDerivAt_optimalResponse_theta`,
  `SupplyChainStorm.deriv_optimalResponse_theta_neg`,
  `SupplyChainStorm.strictAntiOn_optimalResponse_theta`,
  `SupplyChainStorm.comparative_statics_optimalResponse`: comparative statics of $R^\star$.
* `SupplyChainStorm.isCytokineStorm_iff_gt_criticalResponse`,
  `SupplyChainStorm.cytokineStormIndex_gt_one_iff_gt_criticalResponse`,
  `SupplyChainStorm.optimalResponse_lt_criticalResponse`,
  `SupplyChainStorm.cytokineStormIndex_optimalResponse_le`,
  `SupplyChainStorm.cytokineStormIndex_optimalResponse_lt_one`,
  `SupplyChainStorm.not_isCytokineStorm_optimalResponse`,
  `SupplyChainStorm.isCytokineStorm_proportionalResponse_iff`: critical thresholds and storm-free
  optimum.
* `SupplyChainStorm.criticalResponse_ten_oneTenth`,
  `SupplyChainStorm.criticalProportionalGain_ten_oneTenth`,
  `SupplyChainStorm.optimalResponse_benchmark_bounds`,
  `SupplyChainStorm.proportional_heuristic_table_benchmark`: single-firm numerical benchmarks.

## Source correspondence

Source file: `ValueTools_2026_Final_Submission-2.tex`
(`arXiv:2610.33750v1`):

* Section 4:
  -  and : `hasStrictDerivAt_totalLoss`,
    `hasDerivAt_totalLoss`, `deriv_totalLoss`, `hasStrictDerivAt_deriv_totalLoss`,
    `deriv_deriv_totalLoss_pos`, `strictMono_deriv_totalLoss`, `strictConvexOn_univ_totalLoss`,
    `strictConvexOn_totalLoss`, `existsUnique_foc_root`, `isMinOn_totalLoss_iff_foc`,
    `existsUnique_minimizer_totalLoss`, `optimalResponse_foc`, `optimalResponse_pos`,
    `optimalResponse_nonneg`, `isMinOn_optimalResponse`, `totalLoss_optimalResponse_lt`,
    `eq_optimalResponse_iff_foc`, `strictConvexOn_and_existsUnique_optimalResponse`.
  - Line 287 Lambert $W$ representation $R^\star = \frac{1}{\mu} W(\frac{\mu^2 D}{2 \theta})$:
    `optimalResponse_eq_lambertW`.
  - : `hasStrictDerivAt_optimalResponse_D`,
    `hasDerivAt_optimalResponse_D`, `deriv_optimalResponse_D_eq`, `deriv_optimalResponse_D_pos`,
    `strictMonoOn_optimalResponse_D`, `hasStrictDerivAt_optimalResponse_theta`,
    `hasDerivAt_optimalResponse_theta`, `deriv_optimalResponse_theta_eq`,
    `deriv_optimalResponse_theta_neg`, `strictAntiOn_optimalResponse_theta`,
    `comparative_statics_optimalResponse`.
  - : `isCytokineStorm_iff_gt_criticalResponse`,
    `cytokineStormIndex_gt_one_iff_gt_criticalResponse`.
  - : `optimalResponse_lt_criticalResponse`,
    `cytokineStormIndex_optimalResponse_le`, `cytokineStormIndex_optimalResponse_lt_one`,
    `not_isCytokineStorm_optimalResponse`.
  -  and :
    `isCytokineStorm_proportionalResponse_iff`.
* Line 354 and Sections 6.1--6.2: `criticalResponse_ten_oneTenth`,
  `criticalProportionalGain_ten_oneTenth`, `optimalResponse_benchmark_bounds`,
  `proportional_heuristic_table_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SupplyChainStorm

open Filter Set
open scoped Topology

/-! ### 1. Calculus and strict convexity of `totalLoss` -/

/-- Strict derivative $L'(R) = -\mu D e^{-\mu R} + 2 \theta R$ of single-firm total loss with
respect to protective response intensity $R$. -/
theorem hasStrictDerivAt_totalLoss (D μ θ R : ℝ) :
    HasStrictDerivAt (totalLoss D μ θ) (-μ * D * Real.exp (-μ * R) + 2 * θ * R) R := by
  have hfun : totalLoss D μ θ = fun x ↦ D * Real.exp (-μ * x) + θ * x ^ 2 :=
    funext (totalLoss_eq D μ θ)
  rw [hfun]
  have hexp :
      HasStrictDerivAt (fun x : ℝ ↦ D * Real.exp (-μ * x))
        (D * (Real.exp (-μ * R) * (-μ * 1))) R :=
    (((hasStrictDerivAt_id R).const_mul (-μ)).exp).const_mul D
  have hsq : HasStrictDerivAt (fun x : ℝ ↦ θ * x ^ 2) (θ * (1 * R + R * 1)) R := by
    have hfun2 : (fun x : ℝ ↦ θ * x ^ 2) = fun x ↦ θ * (x * x) := by
      ext x
      ring
    rw [hfun2]
    exact ((hasStrictDerivAt_id R).mul (hasStrictDerivAt_id R)).const_mul θ
  convert hexp.add hsq using 1
  ring

/-- Derivative $L'(R) = -\mu D e^{-\mu R} + 2 \theta R$ of single-firm total loss at $R$. -/
theorem hasDerivAt_totalLoss (D μ θ R : ℝ) :
    HasDerivAt (totalLoss D μ θ) (-μ * D * Real.exp (-μ * R) + 2 * θ * R) R :=
  (hasStrictDerivAt_totalLoss D μ θ R).hasDerivAt

/-- Explicit formula $L'(R) = -\mu D e^{-\mu R} + 2 \theta R$ for the derivative of single-firm
total loss. -/
theorem deriv_totalLoss (D μ θ R : ℝ) :
    deriv (totalLoss D μ θ) R = -μ * D * Real.exp (-μ * R) + 2 * θ * R :=
  (hasDerivAt_totalLoss D μ θ R).deriv

/-- Strict second derivative $L''(R) = \mu^2 D e^{-\mu R} + 2 \theta$ of single-firm total loss at
response intensity $R$. -/
theorem hasStrictDerivAt_deriv_totalLoss (D μ θ R : ℝ) :
    HasStrictDerivAt (deriv (totalLoss D μ θ)) (μ ^ 2 * D * Real.exp (-μ * R) + 2 * θ) R := by
  have hfun : deriv (totalLoss D μ θ) = fun x ↦ -μ * D * Real.exp (-μ * x) + 2 * θ * x :=
    funext (deriv_totalLoss D μ θ)
  rw [hfun]
  have hexp :
      HasStrictDerivAt (fun x : ℝ ↦ -μ * D * Real.exp (-μ * x))
        ((-μ * D) * (Real.exp (-μ * R) * (-μ * 1))) R :=
    (((hasStrictDerivAt_id R).const_mul (-μ)).exp).const_mul (-μ * D)
  have hlin : HasStrictDerivAt (fun x : ℝ ↦ 2 * θ * x) (2 * θ * 1) R :=
    (hasStrictDerivAt_id R).const_mul (2 * θ)
  convert hexp.add hlin using 1
  ring

/-- For $D, \mu, \theta > 0$, the second derivative $L''(R)$ of `totalLoss D μ θ` is strictly
positive at every $R \in \mathbb{R}$. -/
theorem deriv_deriv_totalLoss_pos {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) (R : ℝ) :
    0 < deriv (deriv (totalLoss D μ θ)) R := by
  rw [(hasStrictDerivAt_deriv_totalLoss D μ θ R).hasDerivAt.deriv]
  positivity

/-- For $D, \mu, \theta > 0$, the marginal loss $L'(R)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_deriv_totalLoss {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    StrictMono (deriv (totalLoss D μ θ)) :=
  strictMono_of_deriv_pos (deriv_deriv_totalLoss_pos hD hμ hθ)

/-- For $D, \mu, \theta > 0$, single-firm total loss `totalLoss D μ θ` is strictly convex on all
of $\mathbb{R}$. -/
theorem strictConvexOn_univ_totalLoss {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    StrictConvexOn ℝ Set.univ (totalLoss D μ θ) :=
  (strictMono_deriv_totalLoss hD hμ hθ).strictConvexOn_univ_of_deriv
    (continuous_iff_continuousAt.mpr fun R ↦ (hasDerivAt_totalLoss D μ θ R).continuousAt)

/-- For $D, \mu, \theta > 0$, single-firm total loss `totalLoss D μ θ` is strictly convex on the
feasible response domain $[0, \infty)$. -/
theorem strictConvexOn_totalLoss {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    StrictConvexOn ℝ (Set.Ici 0) (totalLoss D μ θ) :=
  (strictConvexOn_univ_totalLoss hD hμ hθ).subset (Set.subset_univ _) (convex_Ici 0)

/-! ### 2. Unique optimal response and first-order characterization -/

private lemma foc_pos {D μ θ R : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ)
    (hfoc : 2 * θ * R = μ * D * Real.exp (-μ * R)) : 0 < R := by
  have hrhs : 0 < μ * D * Real.exp (-μ * R) := by positivity
  nlinarith

private lemma foc_iff_eq_lambertW {D μ θ R : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    2 * θ * R = μ * D * Real.exp (-μ * R) ↔ R = Real.lambertW (μ ^ 2 * D / (2 * θ)) / μ := by
  have hz_pos : 0 < μ ^ 2 * D / (2 * θ) := by positivity
  have hz_ge : -Real.exp (-1) ≤ μ ^ 2 * D / (2 * θ) := by
    linarith [Real.exp_pos (-1)]
  constructor
  · intro hfoc
    have hR : 0 < R := foc_pos hD hμ hθ hfoc
    have hw_ge : -1 ≤ μ * R := by nlinarith
    have hmul : (μ * R) * Real.exp (μ * R) = μ ^ 2 * D / (2 * θ) := by
      have hexp_cancel : Real.exp (-μ * R) * Real.exp (μ * R) = 1 := by
        rw [← Real.exp_add]
        simp
      have h1 : 2 * θ * ((μ * R) * Real.exp (μ * R)) = μ ^ 2 * D := by
        calc 2 * θ * ((μ * R) * Real.exp (μ * R))
            = μ * (2 * θ * R) * Real.exp (μ * R) := by ring
          _ = μ * (μ * D * Real.exp (-μ * R)) * Real.exp (μ * R) := by rw [hfoc]
          _ = μ ^ 2 * D * (Real.exp (-μ * R) * Real.exp (μ * R)) := by ring
          _ = μ ^ 2 * D := by rw [hexp_cancel, mul_one]
      exact eq_div_of_mul_eq (by positivity) (by linarith)
    have hW : Real.lambertW (μ ^ 2 * D / (2 * θ)) = μ * R :=
      (Real.lambertW_eq_iff hz_ge hw_ge).mpr hmul
    exact (eq_div_iff hμ.ne').mpr (by linarith)
  · rintro rfl
    have hμR : μ * (Real.lambertW (μ ^ 2 * D / (2 * θ)) / μ) =
        Real.lambertW (μ ^ 2 * D / (2 * θ)) := mul_div_cancel₀ _ hμ.ne'
    have hmul : Real.lambertW (μ ^ 2 * D / (2 * θ)) *
        Real.exp (Real.lambertW (μ ^ 2 * D / (2 * θ))) = μ ^ 2 * D / (2 * θ) :=
      Real.lambertW_mul_exp hz_ge
    have hexp_neg :
        Real.exp (-μ * (Real.lambertW (μ ^ 2 * D / (2 * θ)) / μ)) =
          (Real.exp (Real.lambertW (μ ^ 2 * D / (2 * θ))))⁻¹ := by
      have harg : -μ * (Real.lambertW (μ ^ 2 * D / (2 * θ)) / μ) =
          -Real.lambertW (μ ^ 2 * D / (2 * θ)) := by linarith
      rw [harg, Real.exp_neg]
    rw [hexp_neg]
    have hexp_ne : Real.exp (Real.lambertW (μ ^ 2 * D / (2 * θ))) ≠ 0 := Real.exp_ne_zero _
    field_simp [hμ.ne', hθ.ne', hexp_ne] at hmul ⊢
    linarith

private lemma totalLoss_lt_of_foc {D μ θ R y : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ)
    (hfoc : 2 * θ * R = μ * D * Real.exp (-μ * R)) (hne : y ≠ R) :
    totalLoss D μ θ R < totalLoss D μ θ y := by
  have hd0 : HasDerivAt (totalLoss D μ θ) 0 R := by
    convert hasDerivAt_totalLoss D μ θ R using 1
    linarith
  have hsc := strictConvexOn_univ_totalLoss hD hμ hθ
  rcases hne.lt_or_gt with hyR | hRy
  · have hsl : slope (totalLoss D μ θ) y R < 0 :=
      hsc.slope_lt_of_hasDerivAt (mem_univ y) (mem_univ R) hyR hd0
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hyR), zero_mul] at hsl
    linarith
  · have hsl : 0 < slope (totalLoss D μ θ) R y :=
      hsc.lt_slope_of_hasDerivAt (mem_univ R) (mem_univ y) hRy hd0
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hRy), zero_mul] at hsl
    linarith

/-- For $D, \mu, \theta > 0$, the first-order optimality equation
$2 \theta R = \mu D e^{-\mu R}$ has a unique real solution. -/
theorem existsUnique_foc_root {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    ∃! R : ℝ, 2 * θ * R = μ * D * Real.exp (-μ * R) := by
  refine ⟨Real.lambertW (μ ^ 2 * D / (2 * θ)) / μ, (foc_iff_eq_lambertW hD hμ hθ).mpr rfl, ?_⟩
  intro R hR
  exact (foc_iff_eq_lambertW hD hμ hθ).mp hR

/-- For $D, \mu, \theta > 0$ and $R \ge 0$, $R$ minimizes `totalLoss D μ θ` on $[0, \infty)$ if and
only if it satisfies the first-order condition $2 \theta R = \mu D e^{-\mu R}$. -/
theorem isMinOn_totalLoss_iff_foc {D μ θ R : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ)
    (hR : 0 ≤ R) :
    IsMinOn (totalLoss D μ θ) (Set.Ici 0) R ↔ 2 * θ * R = μ * D * Real.exp (-μ * R) := by
  constructor
  · intro hmin
    rcases hR.eq_or_lt with rfl | hRpos
    · obtain ⟨R₀, hR₀, -⟩ := existsUnique_foc_root hD hμ hθ
      have hpos : 0 < R₀ := foc_pos hD hμ hθ hR₀
      have hlt : totalLoss D μ θ R₀ < totalLoss D μ θ 0 :=
        totalLoss_lt_of_foc hD hμ hθ hR₀ hpos.ne
      exact absurd (hmin hpos.le) (not_le.mpr hlt)
    · have hloc : IsLocalMin (totalLoss D μ θ) R := hmin.isLocalMin (Ici_mem_nhds hRpos)
      have hd : -μ * D * Real.exp (-μ * R) + 2 * θ * R = 0 :=
        hloc.hasDerivAt_eq_zero (hasDerivAt_totalLoss D μ θ R)
      linarith
  · intro hfoc y _
    rcases eq_or_ne y R with rfl | hne
    · exact le_rfl
    · exact (totalLoss_lt_of_foc hD hμ hθ hfoc hne).le

/-- For $D, \mu, \theta > 0$, `totalLoss D μ θ` admits a unique nonnegative minimizer on
$[0, \infty)$. -/
theorem existsUnique_minimizer_totalLoss {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    ∃! R : ℝ, 0 ≤ R ∧ IsMinOn (totalLoss D μ θ) (Set.Ici 0) R := by
  obtain ⟨R₀, hR₀, huniq⟩ := existsUnique_foc_root hD hμ hθ
  have hpos : 0 < R₀ := foc_pos hD hμ hθ hR₀
  refine ⟨R₀, ⟨hpos.le, (isMinOn_totalLoss_iff_foc hD hμ hθ hpos.le).mpr hR₀⟩, ?_⟩
  rintro R ⟨hR, hmin⟩
  exact huniq R ((isMinOn_totalLoss_iff_foc hD hμ hθ hR).mp hmin)

/-- For $D, \mu, \theta > 0$, the optimal response $R^\star$ satisfies the first-order optimality
condition $2 \theta R^\star = \mu D e^{-\mu R^\star}$. -/
theorem optimalResponse_foc {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    2 * θ * optimalResponse D μ θ = μ * D * Real.exp (-μ * optimalResponse D μ θ) := by
  obtain ⟨R₀, ⟨hR₀, hmin⟩, huniq⟩ := existsUnique_minimizer_totalLoss hD hμ hθ
  have heq : optimalResponse D μ θ = R₀ :=
    optimalResponse_eq_of_unique_minimizer hR₀ hmin fun R h1 h2 ↦ huniq R ⟨h1, h2⟩
  rw [heq]
  exact (isMinOn_totalLoss_iff_foc hD hμ hθ hR₀).mp hmin

/-- For $D, \mu, \theta > 0$, the optimal single-firm protective response $R^\star$ is strictly
positive. -/
theorem optimalResponse_pos {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    0 < optimalResponse D μ θ :=
  foc_pos hD hμ hθ (optimalResponse_foc hD hμ hθ)

/-- For $D, \mu, \theta > 0$, the optimal single-firm protective response $R^\star$ is
nonnegative. -/
theorem optimalResponse_nonneg {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    0 ≤ optimalResponse D μ θ :=
  (optimalResponse_pos hD hμ hθ).le

/-- For $D, \mu, \theta > 0$, `optimalResponse D μ θ` minimizes `totalLoss D μ θ` over
$[0, \infty)$. -/
theorem isMinOn_optimalResponse {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    IsMinOn (totalLoss D μ θ) (Set.Ici 0) (optimalResponse D μ θ) :=
  (isMinOn_totalLoss_iff_foc hD hμ hθ (optimalResponse_nonneg hD hμ hθ)).mpr
    (optimalResponse_foc hD hμ hθ)

/-- Strict optimality of `optimalResponse D μ θ` on $[0, \infty)$: every distinct nonnegative
response $R \ne R^\star$ incurs strictly larger total loss. -/
theorem totalLoss_optimalResponse_lt {D μ θ R : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ)
    (hR : 0 ≤ R) (hne : R ≠ optimalResponse D μ θ) :
    totalLoss D μ θ (optimalResponse D μ θ) < totalLoss D μ θ R := by
  have hmid_mem : (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • optimalResponse D μ θ ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ (1 / 2 : ℝ) * R + (1 / 2 : ℝ) * optimalResponse D μ θ
    linarith [optimalResponse_nonneg hD hμ hθ]
  have hmin : totalLoss D μ θ (optimalResponse D μ θ) ≤
      totalLoss D μ θ ((1 / 2 : ℝ) • R + (1 / 2 : ℝ) • optimalResponse D μ θ) :=
    isMinOn_optimalResponse hD hμ hθ hmid_mem
  have hconv : totalLoss D μ θ ((1 / 2 : ℝ) • R + (1 / 2 : ℝ) • optimalResponse D μ θ) <
      (1 / 2 : ℝ) • totalLoss D μ θ R +
        (1 / 2 : ℝ) • totalLoss D μ θ (optimalResponse D μ θ) :=
    (strictConvexOn_totalLoss hD hμ hθ).2 hR (optimalResponse_nonneg hD hμ hθ) hne
      (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmin hconv
  linarith

/-- Characterization of `optimalResponse D μ θ` as the unique real solution of
$2 \theta R = \mu D e^{-\mu R}$ for $D, \mu, \theta > 0$. -/
theorem eq_optimalResponse_iff_foc {D μ θ R : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    R = optimalResponse D μ θ ↔ 2 * θ * R = μ * D * Real.exp (-μ * R) := by
  constructor
  · rintro rfl
    exact optimalResponse_foc hD hμ hθ
  · intro hfoc
    exact (existsUnique_foc_root hD hμ hθ).unique hfoc (optimalResponse_foc hD hμ hθ)

/-- Combined statement of strict convexity on $[0, \infty)$, existence and uniqueness of a
nonnegative minimizer, and the first-order optimality equation for $D, \mu, \theta > 0$. -/
theorem strictConvexOn_and_existsUnique_optimalResponse {D μ θ : ℝ}
    (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    StrictConvexOn ℝ (Set.Ici 0) (totalLoss D μ θ) ∧
      (∃! R : ℝ, 0 ≤ R ∧ IsMinOn (totalLoss D μ θ) (Set.Ici 0) R) ∧
      2 * θ * optimalResponse D μ θ = μ * D * Real.exp (-μ * optimalResponse D μ θ) :=
  ⟨strictConvexOn_totalLoss hD hμ hθ, existsUnique_minimizer_totalLoss hD hμ hθ,
    optimalResponse_foc hD hμ hθ⟩

/-- Closed-form expression $R^\star = W_0(\mu^2 D / (2 \theta)) / \mu$ for the optimal single-firm
response in terms of the principal branch of the Lambert $W$ function. -/
theorem optimalResponse_eq_lambertW {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    optimalResponse D μ θ = Real.lambertW (μ ^ 2 * D / (2 * θ)) / μ :=
  (foc_iff_eq_lambertW hD hμ hθ).mp (optimalResponse_foc hD hμ hθ)

/-! ### 3. Comparative statics of `optimalResponse` -/

/-- Strict derivative of the optimal response $R^\star(D, \mu, \theta)$ with respect to disruption
intensity $D > 0$:
$\partial R^\star / \partial D = \mu e^{-\mu R^\star} / (2 \theta + \mu^2 D e^{-\mu R^\star})$. -/
theorem hasStrictDerivAt_optimalResponse_D {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    HasStrictDerivAt (fun D' ↦ optimalResponse D' μ θ)
      (μ * Real.exp (-μ * optimalResponse D μ θ) /
        (2 * θ + μ ^ 2 * D * Real.exp (-μ * optimalResponse D μ θ))) D := by
  set z : ℝ := μ ^ 2 * D / (2 * θ)
  have hz_pos : 0 < z := by positivity
  have hz_gt : -Real.exp (-1) < z := lt_trans (neg_lt_zero.mpr (Real.exp_pos (-1))) hz_pos
  have hin : HasStrictDerivAt (fun D' : ℝ ↦ μ ^ 2 * D' / (2 * θ)) (μ ^ 2 / (2 * θ)) D := by
    convert (hasStrictDerivAt_id D).const_mul (μ ^ 2 / (2 * θ)) using 1
    · ext D'
      dsimp only [id]
      ring
    · ring
  have hcomp : HasStrictDerivAt (fun D' : ℝ ↦ Real.lambertW (μ ^ 2 * D' / (2 * θ)) / μ)
      (((Real.exp (-Real.lambertW z) / (1 + Real.lambertW z)) * (μ ^ 2 / (2 * θ))) / μ) D :=
    ((Real.hasStrictDerivAt_lambertW hz_gt).comp D hin).div_const μ
  have hev : (fun D' : ℝ ↦ Real.lambertW (μ ^ 2 * D' / (2 * θ)) / μ) =ᶠ[𝓝 D]
      (fun D' ↦ optimalResponse D' μ θ) := by
    filter_upwards [Ioi_mem_nhds hD] with D' hD'
    exact (optimalResponse_eq_lambertW hD' hμ hθ).symm
  convert hcomp.congr_of_eventuallyEq hev using 1
  set R : ℝ := optimalResponse D μ θ
  set E : ℝ := Real.exp (-μ * R)
  have hW : Real.lambertW z = μ * R := by
    linarith [(eq_div_iff hμ.ne').mp (optimalResponse_eq_lambertW hD hμ hθ)]
  have hexpW : Real.exp (-Real.lambertW z) = E := by
    change Real.exp (-Real.lambertW z) = Real.exp (-μ * R)
    congr 1
    linarith
  have hfoc : 2 * θ * R = μ * D * E := optimalResponse_foc hD hμ hθ
  have hden_eq : 2 * θ * (1 + μ * R) = 2 * θ + μ ^ 2 * D * E := by
    linear_combination μ * hfoc
  have h1pos : 0 < 1 + μ * R := by
    have hR : 0 < R := optimalResponse_pos hD hμ hθ
    positivity
  rw [hexpW, hW, ← hden_eq]
  field_simp

/-- Derivative of `optimalResponse` with respect to disruption intensity $D > 0$. -/
theorem hasDerivAt_optimalResponse_D {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    HasDerivAt (fun D' ↦ optimalResponse D' μ θ)
      (μ * Real.exp (-μ * optimalResponse D μ θ) /
        (2 * θ + μ ^ 2 * D * Real.exp (-μ * optimalResponse D μ θ))) D :=
  (hasStrictDerivAt_optimalResponse_D hD hμ hθ).hasDerivAt

/-- Explicit formula for $\partial R^\star / \partial D$ at $D, \mu, \theta > 0$. -/
theorem deriv_optimalResponse_D_eq {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    deriv (fun D' ↦ optimalResponse D' μ θ) D =
      μ * Real.exp (-μ * optimalResponse D μ θ) /
        (2 * θ + μ ^ 2 * D * Real.exp (-μ * optimalResponse D μ θ)) :=
  (hasDerivAt_optimalResponse_D hD hμ hθ).deriv

/-- Comparative statics in disruption severity: $\partial R^\star / \partial D > 0$ for all
$D, \mu, \theta > 0$. -/
theorem deriv_optimalResponse_D_pos {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    0 < deriv (fun D' ↦ optimalResponse D' μ θ) D := by
  rw [deriv_optimalResponse_D_eq hD hμ hθ]
  positivity

/-- For fixed $\mu, \theta > 0$, the optimal response $R^\star(D, \mu, \theta)$ is strictly
increasing in disruption intensity $D$ on $(0, \infty)$. -/
theorem strictMonoOn_optimalResponse_D {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) :
    StrictMonoOn (fun D' ↦ optimalResponse D' μ θ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [optimalResponse_eq_lambertW hx hμ hθ, optimalResponse_eq_lambertW hy hμ hθ]
  refine div_lt_div_of_pos_right ?_ hμ
  have hneg : -Real.exp (-1) < 0 := neg_lt_zero.mpr (Real.exp_pos (-1))
  have hx' : 0 < μ ^ 2 * x / (2 * θ) := by
    have : 0 < x := hx
    positivity
  have hy' : 0 < μ ^ 2 * y / (2 * θ) := by
    have : 0 < y := hy
    positivity
  refine Real.lambertW_strictMonoOn (hneg.trans hx').le (hneg.trans hy').le ?_
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy (sq_pos_of_pos hμ)) (by positivity)

/-- Strict derivative of the optimal response $R^\star(D, \mu, \theta)$ with respect to the
overreaction cost coefficient $\theta > 0$:
$\partial R^\star / \partial \theta = -2 R^\star / (2 \theta + \mu^2 D e^{-\mu R^\star})$. -/
theorem hasStrictDerivAt_optimalResponse_theta {D μ θ : ℝ}
    (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    HasStrictDerivAt (fun θ' ↦ optimalResponse D μ θ')
      (-2 * optimalResponse D μ θ /
        (2 * θ + μ ^ 2 * D * Real.exp (-μ * optimalResponse D μ θ))) θ := by
  set z : ℝ := μ ^ 2 * D / (2 * θ)
  have hz_pos : 0 < z := by positivity
  have hz_gt : -Real.exp (-1) < z := lt_trans (neg_lt_zero.mpr (Real.exp_pos (-1))) hz_pos
  have hin : HasStrictDerivAt (fun θ' : ℝ ↦ μ ^ 2 * D / (2 * θ'))
      (-(μ ^ 2 * D) / (2 * θ ^ 2)) θ := by
    have hfun : (fun θ' : ℝ ↦ μ ^ 2 * D / (2 * θ')) = fun θ' ↦ (μ ^ 2 * D / 2) * θ'⁻¹ := by
      ext θ'
      ring
    rw [hfun]
    convert (hasStrictDerivAt_inv hθ.ne').const_mul (μ ^ 2 * D / 2) using 1
    field_simp [hθ.ne']
  have hcomp : HasStrictDerivAt (fun θ' : ℝ ↦ Real.lambertW (μ ^ 2 * D / (2 * θ')) / μ)
      (((Real.exp (-Real.lambertW z) / (1 + Real.lambertW z)) *
        (-(μ ^ 2 * D) / (2 * θ ^ 2))) / μ) θ :=
    ((Real.hasStrictDerivAt_lambertW hz_gt).comp θ hin).div_const μ
  have hev : (fun θ' : ℝ ↦ Real.lambertW (μ ^ 2 * D / (2 * θ')) / μ) =ᶠ[𝓝 θ]
      (fun θ' ↦ optimalResponse D μ θ') := by
    filter_upwards [Ioi_mem_nhds hθ] with θ' hθ'
    exact (optimalResponse_eq_lambertW hD hμ hθ').symm
  convert hcomp.congr_of_eventuallyEq hev using 1
  set R : ℝ := optimalResponse D μ θ
  set E : ℝ := Real.exp (-μ * R)
  have hW : Real.lambertW z = μ * R := by
    linarith [(eq_div_iff hμ.ne').mp (optimalResponse_eq_lambertW hD hμ hθ)]
  have hexpW : Real.exp (-Real.lambertW z) = E := by
    change Real.exp (-Real.lambertW z) = Real.exp (-μ * R)
    congr 1
    linarith
  have hfoc : 2 * θ * R = μ * D * E := optimalResponse_foc hD hμ hθ
  have hden_eq : 2 * θ * (1 + μ * R) = 2 * θ + μ ^ 2 * D * E := by
    linear_combination μ * hfoc
  have h1pos : 0 < 1 + μ * R := by
    have hR : 0 < R := optimalResponse_pos hD hμ hθ
    positivity
  rw [hexpW, hW, ← hden_eq, div_mul_div_comm, div_div,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -2 * θ * μ * (1 + μ * R) * hfoc

/-- Derivative of `optimalResponse` with respect to the overreaction cost coefficient
$\theta > 0$. -/
theorem hasDerivAt_optimalResponse_theta {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    HasDerivAt (fun θ' ↦ optimalResponse D μ θ')
      (-2 * optimalResponse D μ θ /
        (2 * θ + μ ^ 2 * D * Real.exp (-μ * optimalResponse D μ θ))) θ :=
  (hasStrictDerivAt_optimalResponse_theta hD hμ hθ).hasDerivAt

/-- Explicit formula for $\partial R^\star / \partial \theta$ at $D, \mu, \theta > 0$. -/
theorem deriv_optimalResponse_theta_eq {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    deriv (fun θ' ↦ optimalResponse D μ θ') θ =
      -2 * optimalResponse D μ θ /
        (2 * θ + μ ^ 2 * D * Real.exp (-μ * optimalResponse D μ θ)) :=
  (hasDerivAt_optimalResponse_theta hD hμ hθ).deriv

/-- Comparative statics in overreaction cost: $\partial R^\star / \partial \theta < 0$ for all
$D, \mu, \theta > 0$. -/
theorem deriv_optimalResponse_theta_neg {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    deriv (fun θ' ↦ optimalResponse D μ θ') θ < 0 := by
  rw [deriv_optimalResponse_theta_eq hD hμ hθ]
  have hR : 0 < optimalResponse D μ θ := optimalResponse_pos hD hμ hθ
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- For fixed $D, \mu > 0$, the optimal response $R^\star(D, \mu, \theta)$ is strictly decreasing
in the overreaction cost coefficient $\theta$ on $(0, \infty)$. -/
theorem strictAntiOn_optimalResponse_theta {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) :
    StrictAntiOn (fun θ' ↦ optimalResponse D μ θ') (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [optimalResponse_eq_lambertW hD hμ hx, optimalResponse_eq_lambertW hD hμ hy]
  refine div_lt_div_of_pos_right ?_ hμ
  have hneg : -Real.exp (-1) < 0 := neg_lt_zero.mpr (Real.exp_pos (-1))
  have hx' : 0 < μ ^ 2 * D / (2 * x) := by
    have : 0 < x := hx
    positivity
  have hy' : 0 < μ ^ 2 * D / (2 * y) := by
    have : 0 < y := hy
    positivity
  refine Real.lambertW_strictMonoOn (hneg.trans hy').le (hneg.trans hx').le ?_
  exact div_lt_div_of_pos_left (by positivity) (by have : 0 < x := hx; positivity) (by linarith)

/-- Combined comparative statics of the optimal single-firm response: for $D, \mu, \theta > 0$,
$\partial R^\star / \partial D > 0$ and $\partial R^\star / \partial \theta < 0$. -/
theorem comparative_statics_optimalResponse {D μ θ : ℝ} (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    0 < deriv (fun D' ↦ optimalResponse D' μ θ) D ∧
      deriv (fun θ' ↦ optimalResponse D μ θ') θ < 0 :=
  ⟨deriv_optimalResponse_D_pos hD hμ hθ, deriv_optimalResponse_theta_neg hD hμ hθ⟩

/-! ### 4. Critical response threshold, storm-free optimum, and proportional heuristic -/

/-- For $D, \theta > 0$ and $R \ge 0$, a single-firm cytokine storm occurs if and only if the
protective response $R$ strictly exceeds the critical threshold $R_c = \sqrt{D / \theta}$. -/
theorem isCytokineStorm_iff_gt_criticalResponse {D θ R : ℝ} (hD : 0 < D) (hθ : 0 < θ)
    (hR : 0 ≤ R) : IsCytokineStorm D θ R ↔ criticalResponse D θ < R := by
  rw [isCytokineStorm_iff_lt_mul_sq hD]
  have hDc : θ * criticalResponse D θ ^ 2 = D := mul_sq_criticalResponse hD.le hθ
  calc D < θ * R ^ 2
      ↔ θ * criticalResponse D θ ^ 2 < θ * R ^ 2 := by rw [hDc]
    _ ↔ criticalResponse D θ ^ 2 < R ^ 2 := mul_lt_mul_iff_right₀ hθ
    _ ↔ criticalResponse D θ < R := sq_lt_sq₀ (criticalResponse_nonneg D θ) hR

/-- For $D, \theta > 0$ and $R \ge 0$, the Cytokine Storm Index strictly exceeds $1$ if and only
if $R$ strictly exceeds $R_c = \sqrt{D / \theta}$. -/
theorem cytokineStormIndex_gt_one_iff_gt_criticalResponse {D θ R : ℝ} (hD : 0 < D) (hθ : 0 < θ)
    (hR : 0 ≤ R) : 1 < cytokineStormIndex D θ R ↔ criticalResponse D θ < R := by
  rw [← isCytokineStorm_iff, isCytokineStorm_iff_gt_criticalResponse hD hθ hR]

/-- Universal upper bound $\mathrm{CSI}(R^\star) \le (2 e)^{-1}$ on the Cytokine Storm Index at
the optimal single-firm response for all $D, \mu, \theta > 0$. -/
theorem cytokineStormIndex_optimalResponse_le {D μ θ : ℝ}
    (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    cytokineStormIndex D θ (optimalResponse D μ θ) ≤ (2 * Real.exp 1)⁻¹ := by
  set R : ℝ := optimalResponse D μ θ
  have hfoc : 2 * θ * R = μ * D * Real.exp (-μ * R) := optimalResponse_foc hD hμ hθ
  have hcsi : cytokineStormIndex D θ R = (μ * R) * Real.exp (-μ * R) / 2 := by
    rw [cytokineStormIndex_eq, div_eq_iff hD.ne']
    linear_combination (1 / 2) * R * hfoc
  rw [hcsi]
  have hx_le : μ * R ≤ Real.exp (μ * R - 1) := by
    linarith [Real.add_one_le_exp (μ * R - 1)]
  have hexp_prod : Real.exp (μ * R - 1) * Real.exp (-μ * R) = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
    ring_nf
  have hprod_le : (μ * R) * Real.exp (-μ * R) ≤ (Real.exp 1)⁻¹ := by
    calc (μ * R) * Real.exp (-μ * R)
        ≤ Real.exp (μ * R - 1) * Real.exp (-μ * R) :=
          mul_le_mul_of_nonneg_right hx_le (Real.exp_nonneg _)
      _ = (Real.exp 1)⁻¹ := hexp_prod
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [mul_inv]
  linarith

/-- At the optimal response $R^\star$, the Cytokine Storm Index satisfies
$\mathrm{CSI}(R^\star) < 1$ for every $D, \mu, \theta > 0$. -/
theorem cytokineStormIndex_optimalResponse_lt_one {D μ θ : ℝ}
    (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    cytokineStormIndex D θ (optimalResponse D μ θ) < 1 := by
  refine (cytokineStormIndex_optimalResponse_le hD hμ hθ).trans_lt ?_
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- An optimally controlled single firm never enters a Supply Chain Cytokine Storm for any
$D, \mu, \theta > 0$. -/
theorem not_isCytokineStorm_optimalResponse {D μ θ : ℝ}
    (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    ¬ IsCytokineStorm D θ (optimalResponse D μ θ) := by
  rw [isCytokineStorm_iff]
  exact not_lt.mpr (cytokineStormIndex_optimalResponse_lt_one hD hμ hθ).le

/-- For all $D, \mu, \theta > 0$, the optimal response $R^\star$ lies strictly below the critical
storm threshold $R_c = \sqrt{D / \theta}$. -/
theorem optimalResponse_lt_criticalResponse {D μ θ : ℝ}
    (hD : 0 < D) (hμ : 0 < μ) (hθ : 0 < θ) :
    optimalResponse D μ θ < criticalResponse D θ := by
  have hcsi : θ * optimalResponse D μ θ ^ 2 < D := by
    have h := cytokineStormIndex_optimalResponse_lt_one hD hμ hθ
    rwa [cytokineStormIndex_eq, div_lt_one hD] at h
  have hsq : θ * optimalResponse D μ θ ^ 2 < θ * criticalResponse D θ ^ 2 := by
    rwa [mul_sq_criticalResponse hD.le hθ]
  exact (sq_lt_sq₀ (optimalResponse_nonneg hD hμ hθ) (criticalResponse_nonneg D θ)).mp
    ((mul_lt_mul_iff_right₀ hθ).mp hsq)

/-- Under the proportional response heuristic $R = \alpha D$ with $D, \theta, \alpha > 0$, a
cytokine storm occurs if and only if the gain $\alpha$ strictly exceeds the critical threshold
$\alpha_c = 1 / \sqrt{D \theta}$. -/
theorem isCytokineStorm_proportionalResponse_iff {D θ α : ℝ}
    (hD : 0 < D) (hθ : 0 < θ) (hα : 0 < α) :
    IsCytokineStorm D θ (proportionalResponse α D) ↔ criticalProportionalGain D θ < α := by
  rw [isCytokineStorm_iff_gt_criticalResponse hD hθ (proportionalResponse_pos hα hD).le,
    ← proportionalResponse_criticalProportionalGain hD hθ, proportionalResponse_def,
    proportionalResponse_def, mul_lt_mul_iff_left₀ hD]

/-! ### 5. Single-firm numerical benchmarks -/

/-- At benchmark parameters $D = 10$ and $\theta = 1 / 10$, the critical response threshold equals
$R_c = 10$. -/
theorem criticalResponse_ten_oneTenth : criticalResponse 10 (1 / 10) = 10 := by
  rw [criticalResponse_def]
  have h : (10 : ℝ) / (1 / 10) = 10 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- At benchmark parameters $D = 10$ and $\theta = 1 / 10$, the critical proportional gain equals
$\alpha_c = 1$. -/
theorem criticalProportionalGain_ten_oneTenth : criticalProportionalGain 10 (1 / 10) = 1 := by
  rw [criticalProportionalGain_def]
  have h : (10 : ℝ) * (1 / 10) = 1 := by norm_num
  rw [h, Real.sqrt_one, div_one]

/-- Tight two-sided numerical bounds $4.22 < R^\star < 4.23$ on the optimal response at benchmark
parameters $D = 10$, $\mu = 3 / 10$, and $\theta = 1 / 10$. -/
theorem optimalResponse_benchmark_bounds :
    422 / 100 < optimalResponse 10 (3 / 10) (1 / 10) ∧
      optimalResponse 10 (3 / 10) (1 / 10) < 423 / 100 := by
  have hD : (0 : ℝ) < 10 := by norm_num
  have hμ : (0 : ℝ) < 3 / 10 := by norm_num
  have hθ : (0 : ℝ) < 1 / 10 := by norm_num
  have hmono := strictMono_deriv_totalLoss hD hμ hθ
  have hd_opt : deriv (totalLoss 10 (3 / 10) (1 / 10)) (optimalResponse 10 (3 / 10) (1 / 10)) =
      0 := by
    rw [deriv_totalLoss]
    linarith [optimalResponse_foc hD hμ hθ]
  have hexp_sq : Real.exp (19 / 15) = Real.exp (19 / 30) ^ 2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hexp_up : Real.exp (633 / 500) < 750 / 211 := by
    have hlt1 : Real.exp (633 / 500) < Real.exp (19 / 15) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hb := Real.exp_bound' (x := 19 / 30) (n := 5) (by norm_num) (by norm_num) (by norm_num)
    have hval : (∑ m ∈ Finset.range 5, (19 / 30 : ℝ) ^ m / m.factorial) +
        (19 / 30 : ℝ) ^ 5 * (5 + 1) / ((5 : ℕ).factorial * 5) < 1885 / 1000 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hhalf_lt : Real.exp (19 / 30) < 1885 / 1000 := hb.trans_lt hval
    have hsq_lt : Real.exp (19 / 30) ^ 2 < (1885 / 1000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hhalf_lt (Real.exp_nonneg _) two_ne_zero
    linarith [show (1885 / 1000 : ℝ) ^ 2 < 750 / 211 by norm_num]
  have hexp_low : (500 / 141 : ℝ) < Real.exp (1269 / 1000) := by
    have hlt1 : Real.exp (19 / 15) < Real.exp (1269 / 1000) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hb := Real.sum_le_exp_of_nonneg (x := 19 / 30) (by norm_num) 6
    have hval : (18837 / 10000 : ℝ) < ∑ m ∈ Finset.range 6, (19 / 30 : ℝ) ^ m / m.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hhalf_gt : (18837 / 10000 : ℝ) < Real.exp (19 / 30) := hval.trans_le hb
    have hsq_gt : (18837 / 10000 : ℝ) ^ 2 < Real.exp (19 / 30) ^ 2 :=
      pow_lt_pow_left₀ hhalf_gt (by norm_num) two_ne_zero
    linarith [show (500 / 141 : ℝ) < (18837 / 10000) ^ 2 by norm_num]
  constructor
  · by_contra! hle
    have hd_le : deriv (totalLoss 10 (3 / 10) (1 / 10)) (optimalResponse 10 (3 / 10) (1 / 10)) ≤
        deriv (totalLoss 10 (3 / 10) (1 / 10)) (422 / 100) := hmono.monotone hle
    rw [hd_opt, deriv_totalLoss] at hd_le
    have harg : -(3 / 10 : ℝ) * (422 / 100) = -(633 / 500) := by norm_num
    rw [harg, Real.exp_neg] at hd_le
    have hexp_pos : 0 < Real.exp (633 / 500) := Real.exp_pos _
    have hmul : 3 ≤ (2 * (1 / 10 : ℝ) * (422 / 100)) * Real.exp (633 / 500) := by
      have h := mul_le_mul_of_nonneg_right hd_le hexp_pos.le
      rw [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hexp_pos.ne'] at h
      linarith
    linarith
  · by_contra! hge
    have hd_ge : deriv (totalLoss 10 (3 / 10) (1 / 10)) (423 / 100) ≤
        deriv (totalLoss 10 (3 / 10) (1 / 10)) (optimalResponse 10 (3 / 10) (1 / 10)) :=
      hmono.monotone hge
    rw [hd_opt, deriv_totalLoss] at hd_ge
    have harg : -(3 / 10 : ℝ) * (423 / 100) = -(1269 / 1000) := by norm_num
    rw [harg, Real.exp_neg] at hd_ge
    have hexp_pos : 0 < Real.exp (1269 / 1000) := Real.exp_pos _
    have hmul : (2 * (1 / 10 : ℝ) * (423 / 100)) * Real.exp (1269 / 1000) ≤ 3 := by
      have h := mul_le_mul_of_nonneg_right hd_ge hexp_pos.le
      rw [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hexp_pos.ne'] at h
      linarith
    linarith

private lemma csi_proportional_ten_oneTenth (α : ℝ) :
    cytokineStormIndex 10 (1 / 10) (proportionalResponse α 10) = α ^ 2 := by
  rw [cytokineStormIndex_eq, proportionalResponse_def]
  ring

private lemma storm_proportional_ten_oneTenth_iff {α : ℝ} (hα : 0 < α) :
    IsCytokineStorm 10 (1 / 10) (proportionalResponse α 10) ↔ 1 < α := by
  rw [isCytokineStorm_proportionalResponse_iff (by norm_num) (by norm_num) hα,
    criticalProportionalGain_ten_oneTenth]

/-- Exact Cytokine Storm Index values and cytokine storm classifications under the proportional
response heuristic $R = \alpha D$ at $D = 10$ and $\theta = 1 / 10$ across
$\alpha \in \{1/10, 3/10, 5/10, 8/10, 11/10, 14/10, 16/10, 2\}$. -/
theorem proportional_heuristic_table_benchmark :
    (cytokineStormIndex 10 (1 / 10) (proportionalResponse (1 / 10) 10) = 1 / 100 ∧
      ¬ IsCytokineStorm 10 (1 / 10) (proportionalResponse (1 / 10) 10)) ∧
    (cytokineStormIndex 10 (1 / 10) (proportionalResponse (3 / 10) 10) = 9 / 100 ∧
      ¬ IsCytokineStorm 10 (1 / 10) (proportionalResponse (3 / 10) 10)) ∧
    (cytokineStormIndex 10 (1 / 10) (proportionalResponse (5 / 10) 10) = 25 / 100 ∧
      ¬ IsCytokineStorm 10 (1 / 10) (proportionalResponse (5 / 10) 10)) ∧
    (cytokineStormIndex 10 (1 / 10) (proportionalResponse (8 / 10) 10) = 64 / 100 ∧
      ¬ IsCytokineStorm 10 (1 / 10) (proportionalResponse (8 / 10) 10)) ∧
    (cytokineStormIndex 10 (1 / 10) (proportionalResponse (11 / 10) 10) = 121 / 100 ∧
      IsCytokineStorm 10 (1 / 10) (proportionalResponse (11 / 10) 10)) ∧
    (cytokineStormIndex 10 (1 / 10) (proportionalResponse (14 / 10) 10) = 196 / 100 ∧
      IsCytokineStorm 10 (1 / 10) (proportionalResponse (14 / 10) 10)) ∧
    (cytokineStormIndex 10 (1 / 10) (proportionalResponse (16 / 10) 10) = 256 / 100 ∧
      IsCytokineStorm 10 (1 / 10) (proportionalResponse (16 / 10) 10)) ∧
    (cytokineStormIndex 10 (1 / 10) (proportionalResponse 2 10) = 4 ∧
      IsCytokineStorm 10 (1 / 10) (proportionalResponse 2 10)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [csi_proportional_ten_oneTenth]; norm_num
  · rw [storm_proportional_ten_oneTenth_iff (by norm_num)]; norm_num
  · rw [csi_proportional_ten_oneTenth]; norm_num
  · rw [storm_proportional_ten_oneTenth_iff (by norm_num)]; norm_num
  · rw [csi_proportional_ten_oneTenth]; norm_num
  · rw [storm_proportional_ten_oneTenth_iff (by norm_num)]; norm_num
  · rw [csi_proportional_ten_oneTenth]; norm_num
  · rw [storm_proportional_ten_oneTenth_iff (by norm_num)]; norm_num
  · rw [csi_proportional_ten_oneTenth]; norm_num
  · rw [storm_proportional_ten_oneTenth_iff (by norm_num)]; norm_num
  · rw [csi_proportional_ten_oneTenth]; norm_num
  · rw [storm_proportional_ten_oneTenth_iff (by norm_num)]; norm_num
  · rw [csi_proportional_ten_oneTenth]; norm_num
  · rw [storm_proportional_ten_oneTenth_iff (by norm_num)]; norm_num
  · rw [csi_proportional_ten_oneTenth]; norm_num
  · rw [storm_proportional_ten_oneTenth_iff (by norm_num)]; norm_num

end SupplyChainStorm
