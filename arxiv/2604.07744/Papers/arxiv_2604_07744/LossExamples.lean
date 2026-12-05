module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romano Li, Jianfei Cao, "The
   Condition-Number Principle for Prototype Clustering", arXiv:2604.07744 (v1),
   https://arxiv.org/abs/2604.07744v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2604_07744.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Loss Examples: Squared, Linear, and Huber Losses and Phase-Boundary Equivalences

Explicit loss instantiations, uniform loss increments, clustering condition numbers, and
two-cluster phase-boundary algebraic equivalences from Li and Cao (`arXiv:2604.07744v1`,
Sections 4.1–4.3), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_07744.monotoneOn_increment_of_convexOn`,
  `Papers.arxiv_2604_07744.uniformIncrement_eq_apply_of_convexOn`: for any convex admissible
  loss $g$ on $[0, \infty)$, the increment $r \mapsto g(r + \gamma) - g(r)$ is non-decreasing on
  $[0, \infty)$ and $\Delta_g(\gamma; D) = g(\gamma)$ for all $\gamma, D \ge 0$.
- `Papers.arxiv_2604_07744.isAdmissibleLoss_sq`, `Papers.arxiv_2604_07744.lipschitzOnWith_sq`,
  `Papers.arxiv_2604_07744.uniformIncrement_sq`, `Papers.arxiv_2604_07744.condNumber_sq`,
  `Papers.arxiv_2604_07744.condNumber_sq_eq_div_sq`: squared loss ($k$-means).
- `Papers.arxiv_2604_07744.isAdmissibleLoss_id`, `Papers.arxiv_2604_07744.lipschitzOnWith_id`,
  `Papers.arxiv_2604_07744.uniformIncrement_id`, `Papers.arxiv_2604_07744.condNumber_id`:
  linear loss (continuous $k$-median).
- `Papers.arxiv_2604_07744.huber_eq_piecewise_of_nonneg`,
  `Papers.arxiv_2604_07744.huber_eq_mul_variational`,
  `Papers.arxiv_2604_07744.isAdmissibleLoss_huber`,
  `Papers.arxiv_2604_07744.convexOn_huber_Ici`,
  `Papers.arxiv_2604_07744.lipschitzWith_huber`,
  `Papers.arxiv_2604_07744.lipschitzOnWith_huber`,
  `Papers.arxiv_2604_07744.uniformIncrement_huber`,
  `Papers.arxiv_2604_07744.condNumber_huber`: canonical Huber loss `Optimization.huber`
  (`PaperLib.Optimization.FirstOrder.SilverStepsize`), its bridge to
  `VariationalAnalysis.huberLoss`, admissibility, convexity on $[0, \infty)$, $\tau$-Lipschitzness,
  uniform increment, condition number, and quadratic / linear / mixed regime formulas.
- `Papers.arxiv_2604_07744.kmeans_threshold_iff_condNumber`,
  `Papers.arxiv_2604_07744.kmedian_threshold_iff_condNumber`,
  `Papers.arxiv_2604_07744.phase_boundaries_intersect_iff`,
  `Papers.arxiv_2604_07744.kmeans_threshold_lt_kmedian_of_lt_quarter`: condition-number
  recasts and intersection analysis of the two-cluster exact-recovery phase boundaries.

## Source correspondence (`arXiv:2604.07744v1`)

- `\label{eq:kappa-means}` (`04-examples.tex:19-29`): `isAdmissibleLoss_sq`, `lipschitzOnWith_sq`,
  `uniformIncrement_sq`, `condNumber_sq`, `condNumber_sq_eq_div_sq`.
- `\label{eq:kappa-medoids}` (`04-examples.tex:32-36`): `isAdmissibleLoss_id`,
  `lipschitzOnWith_id`, `uniformIncrement_id`, `condNumber_id`.
- `\label{eq:huber-def}` (`04-examples.tex:47-52`): `huber_eq_piecewise_of_nonneg`,
  `huber_eq_mul_variational`, `isAdmissibleLoss_huber`, `convexOn_huber_Ici`,
  `lipschitzWith_huber`, `lipschitzOnWith_huber`.
- `\label{eq:huber-increment}` (`04-examples.tex:53-60`): `monotoneOn_increment_of_convexOn`,
  `uniformIncrement_eq_apply_of_convexOn`, `uniformIncrement_huber`,
  `uniformIncrement_huber_piecewise`.
- `\label{eq:huber-kappa}` (`04-examples.tex:61-77`, `fig_kappa_margin_ratio.tex:23-59`):
  `condNumber_huber`, `condNumber_huber_quadratic`, `condNumber_huber_linear`,
  `condNumber_huber_linear_bounds`, `condNumber_huber_mixed`,
  `condNumber_huber_mixed_linear_margin`.
- Two-cluster phase boundaries (`04-examples.tex:132-159`): `kmeans_threshold_iff_condNumber`,
  `kmeans_threshold_iff_mul_sq`, `kmedian_threshold_iff_condNumber`,
  `kmedian_threshold_iff_mul`, `phase_boundaries_intersect_iff`,
  `phase_boundaries_at_quarter`, `kmeans_threshold_lt_kmedian_of_lt_quarter`.

## Formalization Notes
None in the loss computations and phase-boundary equivalences formalized in this module.
-/

public section

namespace Papers.arxiv_2604_07744

open scoped NNReal

/-! ### Section 1: Convex Admissible Losses and Section 4.1 (Squared and Linear Losses) -/

section ConvexIncrement

/-- For any function $g$ convex on $[0, \infty)$ and any margin $\gamma \ge 0$, the forward
increment $r \mapsto g(r + \gamma) - g(r)$ is non-decreasing on $[0, \infty)$. -/
theorem monotoneOn_increment_of_convexOn {g : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) g)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    MonotoneOn (fun r ↦ g (r + γ) - g r) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  by_cases hden : r₂ - r₁ + γ = 0
  · have hr : r₁ = r₂ := by linarith
    rw [hr]
  · have hpos : 0 < r₂ - r₁ + γ := lt_of_le_of_ne (by linarith) (Ne.symm hden)
    set a : ℝ := (r₂ - r₁) / (r₂ - r₁ + γ)
    set b : ℝ := γ / (r₂ - r₁ + γ)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hle) hpos.le
    have hb : 0 ≤ b := div_nonneg hγ hpos.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      rw [← add_div, div_self hpos.ne']
    have hba : b + a = 1 := by linarith
    have hr2γ : r₂ + γ ∈ Set.Ici (0 : ℝ) := by
      rw [Set.mem_Ici]
      linarith [Set.mem_Ici.mp hr₂]
    have h1 := hconv.2 hr2γ hr₁ ha hb hab
    have h2 := hconv.2 hr2γ hr₁ hb ha hba
    have hc1 : a • (r₂ + γ) + b • r₁ = r₂ := by
      dsimp only [a, b]
      simp only [smul_eq_mul]
      field_simp [hpos.ne']
      ring
    have hc2 : b • (r₂ + γ) + a • r₁ = r₁ + γ := by
      dsimp only [a, b]
      simp only [smul_eq_mul]
      field_simp [hpos.ne']
      ring
    rw [hc1, smul_eq_mul, smul_eq_mul] at h1
    rw [hc2, smul_eq_mul, smul_eq_mul] at h2
    have hadd : g r₂ + g (r₁ + γ) ≤ (a + b) * g (r₂ + γ) + (b + a) * g r₁ := by linarith
    rw [hab, hba, one_mul, one_mul] at hadd
    linarith

/-- For any convex admissible loss $g$ on $[0, \infty)$, the uniform loss increment is attained
at $r = 0$: $\Delta_g(\gamma; D) = g(\gamma)$ for all $\gamma \ge 0$ and $D \ge 0$. -/
theorem uniformIncrement_eq_apply_of_convexOn {g : ℝ → ℝ} (hg : IsAdmissibleLoss g)
    (hconv : ConvexOn ℝ (Set.Ici 0) g) {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    uniformIncrement g γ D = g γ := by
  refine le_antisymm (uniformIncrement_le_apply hg hγ hD) ?_
  refine le_uniformIncrement hD fun r hr ↦ ?_
  have hmono := monotoneOn_increment_of_convexOn hconv hγ Set.self_mem_Ici hr.1 hr.1
  simpa [hg.map_zero] using hmono

end ConvexIncrement

section SquaredAndLinearLoss

/-- The squared loss $g(r) = r^2$ is admissible. -/
theorem isAdmissibleLoss_sq : IsAdmissibleLoss (fun r : ℝ ↦ r ^ 2) := by
  rw [isAdmissibleLoss_iff]
  refine ⟨fun r _ ↦ sq_nonneg r, by norm_num, ?_, (continuous_pow 2).continuousOn⟩
  intro x hx y hy hxy
  dsimp only
  nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]

/-- On $[0, M]$ ($M \ge 0$), the squared loss $r \mapsto r^2$ is $(2 M)$-Lipschitz. -/
theorem lipschitzOnWith_sq {M : ℝ} (hM : 0 ≤ M) :
    LipschitzOnWith ⟨2 * M, by positivity⟩ (fun r : ℝ ↦ r ^ 2) (Set.Icc 0 M) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  change |x ^ 2 - y ^ 2| ≤ (2 * M) * |x - y|
  rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul,
    abs_of_nonneg (by linarith [hx.1, hy.1] : 0 ≤ x + y)]
  exact mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.2]) (abs_nonneg _)

/-- Uniform loss increment of the squared loss: $\Delta_{r^2}(\gamma; D) = \gamma^2$
for all $\gamma \ge 0$ and $D \ge 0$. -/
theorem uniformIncrement_sq {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    uniformIncrement (fun r : ℝ ↦ r ^ 2) γ D = γ ^ 2 := by
  refine le_antisymm (uniformIncrement_le_apply isAdmissibleLoss_sq hγ hD) ?_
  refine le_uniformIncrement hD fun r hr ↦ ?_
  nlinarith [hr.1]

/-- Condition number for squared loss ($k$-means):
$\kappa_{\mathrm{means}}(\gamma, D) = D^2 / \gamma^2$ for $\gamma \ge 0$ and $D \ge 0$. -/
theorem condNumber_sq {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    condNumber (fun r : ℝ ↦ r ^ 2) γ D = D ^ 2 / γ ^ 2 := by
  rw [condNumber_def, uniformIncrement_sq hγ hD]

/-- Squared-ratio form of the $k$-means condition number:
$\kappa_{\mathrm{means}}(\gamma, D) = (D / \gamma)^2$ for $\gamma \ge 0$ and $D \ge 0$. -/
theorem condNumber_sq_eq_div_sq {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    condNumber (fun r : ℝ ↦ r ^ 2) γ D = (D / γ) ^ 2 := by
  rw [condNumber_sq hγ hD, div_pow]

/-- The linear loss $g(r) = r$ is admissible. -/
theorem isAdmissibleLoss_id : IsAdmissibleLoss (fun r : ℝ ↦ r) := by
  rw [isAdmissibleLoss_iff]
  exact ⟨fun _ hr ↦ hr, rfl, fun _ _ _ _ hxy ↦ hxy, continuous_id.continuousOn⟩

/-- The linear loss $g(r) = r$ is $1$-Lipschitz on $[0, M]$ for every $M \in \mathbb{R}$. -/
theorem lipschitzOnWith_id (M : ℝ) :
    LipschitzOnWith 1 (fun r : ℝ ↦ r) (Set.Icc 0 M) :=
  (LipschitzWith.id (α := ℝ)).lipschitzOnWith

/-- Uniform loss increment of the linear loss: $\Delta_{\mathrm{id}}(\gamma; D) = \gamma$
for all $\gamma \ge 0$ and $D \ge 0$. -/
theorem uniformIncrement_id {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    uniformIncrement (fun r : ℝ ↦ r) γ D = γ := by
  refine le_antisymm (uniformIncrement_le_apply isAdmissibleLoss_id hγ hD) ?_
  refine le_uniformIncrement hD fun r _ ↦ ?_
  linarith

/-- Condition number for linear loss (continuous $k$-median):
$\kappa_{\mathrm{med}}(\gamma, D) = D / \gamma$ for $\gamma \ge 0$ and $D \ge 0$. -/
theorem condNumber_id {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    condNumber (fun r : ℝ ↦ r) γ D = D / γ := by
  rw [condNumber_def, uniformIncrement_id hγ hD]

end SquaredAndLinearLoss

/-! ### Section 2: Huber Loss (Section 4.2) -/

section HuberLoss

/-- Piecewise evaluation of `Optimization.huber` on $[0, \infty)$ (`eq:huber-def`):
for $r \ge 0$, $g_\tau(r) = \frac{1}{2} r^2$ for $r \le \tau$ and $\tau r - \frac{1}{2} \tau^2$
for $r > \tau$. -/
theorem huber_eq_piecewise_of_nonneg {τ r : ℝ} (hr : 0 ≤ r) :
    Optimization.huber τ r =
      if r ≤ τ then (1 / 2 : ℝ) * r ^ 2 else τ * r - (1 / 2 : ℝ) * τ ^ 2 := by
  rw [Optimization.huber_def, abs_of_nonneg hr]

/-- Quadratic-regime formula on $[0, \tau]$ (`eq:huber-def`): for $0 \le r \le \tau$,
$g_\tau(r) = \frac{1}{2} r^2$. -/
theorem huber_of_nonneg_le {τ r : ℝ} (hr : 0 ≤ r) (h : r ≤ τ) :
    Optimization.huber τ r = (1 / 2 : ℝ) * r ^ 2 :=
  Optimization.huber_of_abs_le (by rwa [abs_of_nonneg hr])

/-- Linear-regime formula for $r > \tau \ge 0$ (`eq:huber-def`):
$g_\tau(r) = \tau r - \frac{1}{2} \tau^2$. -/
theorem huber_of_lt {τ r : ℝ} (hτ : 0 ≤ τ) (h : τ < r) :
    Optimization.huber τ r = τ * r - (1 / 2 : ℝ) * τ ^ 2 := by
  have hr : 0 < r := hτ.trans_lt h
  rw [Optimization.huber_of_lt_abs (by rwa [abs_of_pos hr]), abs_of_pos hr]

/-- Canonical bridge between `Optimization.huber` and `VariationalAnalysis.huberLoss`:
for every $\tau > 0$ and $x \in \mathbb{R}$, $g_\tau(x) = \tau \cdot h_\tau(x)$. -/
theorem huber_eq_mul_variational {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    Optimization.huber τ x = τ * VariationalAnalysis.huberLoss τ x := by
  by_cases hle : |x| ≤ τ
  · rw [Optimization.huber_of_abs_le hle, VariationalAnalysis.huberLoss_of_abs_le hle]
    field_simp [hτ.ne']
  · have hgt : τ < |x| := lt_of_not_ge hle
    rw [Optimization.huber_of_lt_abs hgt, VariationalAnalysis.huberLoss_of_lt_abs hgt]
    ring

private lemma huber_sub_le_mul {τ x y : ℝ} (hτ : 0 ≤ τ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Optimization.huber τ y - Optimization.huber τ x ≤ τ * (y - x) := by
  have hy : 0 ≤ y := hx.trans hxy
  rcases le_or_gt y τ with hyτ | hyτ
  · rw [huber_of_nonneg_le hy hyτ, huber_of_nonneg_le hx (hxy.trans hyτ)]
    nlinarith
  · rcases le_or_gt x τ with hxτ | hxτ
    · rw [huber_of_lt hτ hyτ, huber_of_nonneg_le hx hxτ]
      nlinarith [sq_nonneg (x - τ)]
    · rw [huber_of_lt hτ hyτ, huber_of_lt hτ hxτ]
      linarith

private lemma huber_mono_of_nonneg {τ x y : ℝ} (hτ : 0 ≤ τ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Optimization.huber τ x ≤ Optimization.huber τ y := by
  have hy : 0 ≤ y := hx.trans hxy
  rcases le_or_gt y τ with hyτ | hyτ
  · rw [huber_of_nonneg_le hx (hxy.trans hyτ), huber_of_nonneg_le hy hyτ]
    nlinarith
  · rcases le_or_gt x τ with hxτ | hxτ
    · rw [huber_of_nonneg_le hx hxτ, huber_of_lt hτ hyτ]
      nlinarith [sq_nonneg (x - τ)]
    · rw [huber_of_lt hτ hxτ, huber_of_lt hτ hyτ]
      nlinarith

/-- For $\tau \ge 0$, the canonical Huber loss `Optimization.huber τ` is $\tau$-Lipschitz
on $\mathbb{R}$. -/
theorem lipschitzWith_huber {τ : ℝ} (hτ : 0 ≤ τ) :
    LipschitzWith ⟨τ, hτ⟩ (Optimization.huber τ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  change |Optimization.huber τ x - Optimization.huber τ y| ≤ τ * |x - y|
  set a : ℝ := |x|
  set b : ℝ := |y|
  have habs : ∀ z : ℝ, Optimization.huber τ |z| = Optimization.huber τ z := fun z ↦ by
    simp only [Optimization.huber_def, abs_abs, sq_abs]
  rw [← habs x, ← habs y]
  change |Optimization.huber τ a - Optimization.huber τ b| ≤ τ * |x - y|
  have hsub : |Optimization.huber τ a - Optimization.huber τ b| ≤ τ * |a - b| := by
    rcases le_total a b with hxy | hyx
    · rw [abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (huber_mono_of_nonneg hτ (abs_nonneg x) hxy)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact huber_sub_le_mul hτ (abs_nonneg x) hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (huber_mono_of_nonneg hτ (abs_nonneg y) hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact huber_sub_le_mul hτ (abs_nonneg y) hyx
  exact hsub.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) hτ)

/-- For $\tau > 0$, `Optimization.huber τ` is $\tau$-Lipschitz on $[0, \infty)$. -/
theorem lipschitzOnWith_huber {τ : ℝ} (hτ : 0 < τ) :
    LipschitzOnWith ⟨τ, hτ.le⟩ (Optimization.huber τ) (Set.Ici 0) :=
  (lipschitzWith_huber hτ.le).lipschitzOnWith

/-- For $\tau > 0$ and any $M \in \mathbb{R}$, `Optimization.huber τ` is $\tau$-Lipschitz
on $[0, M]$. -/
theorem lipschitzOnWith_huber_Icc {τ : ℝ} (hτ : 0 < τ) (M : ℝ) :
    LipschitzOnWith ⟨τ, hτ.le⟩ (Optimization.huber τ) (Set.Icc 0 M) :=
  (lipschitzWith_huber hτ.le).lipschitzOnWith

/-- For $\tau > 0$, the canonical Huber loss `Optimization.huber τ` is admissible. -/
theorem isAdmissibleLoss_huber {τ : ℝ} (hτ : 0 < τ) :
    IsAdmissibleLoss (Optimization.huber τ) := by
  rw [isAdmissibleLoss_iff]
  refine ⟨fun r _ ↦ Optimization.huber_nonneg hτ.le r, Optimization.huber_zero hτ.le,
    fun x hx _ _ hxy ↦ huber_mono_of_nonneg hτ.le hx hxy,
    (lipschitzOnWith_huber hτ).continuousOn⟩

/-- Convexity of `Optimization.huber τ` on $[0, \infty)$ for $\tau \ge 0$, restricted directly from
`Optimization.convexOn_huber`. -/
theorem convexOn_huber_Ici {τ : ℝ} (hτ : 0 ≤ τ) :
    ConvexOn ℝ (Set.Ici 0) (Optimization.huber τ) :=
  (Optimization.convexOn_huber hτ).subset (Set.subset_univ _) (convex_Ici 0)

/-- Uniform loss increment of the Huber loss (`eq:huber-increment`): for $\tau > 0$, $\gamma \ge 0$,
and $D \ge 0$, $\Delta_{g_\tau}(\gamma; D) = g_\tau(\gamma)$. -/
theorem uniformIncrement_huber {τ γ D : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    uniformIncrement (Optimization.huber τ) γ D = Optimization.huber τ γ :=
  uniformIncrement_eq_apply_of_convexOn (isAdmissibleLoss_huber hτ)
    (convexOn_huber_Ici hτ.le) hγ hD

/-- Explicit piecewise formula for the Huber uniform loss increment (`eq:huber-increment`). -/
theorem uniformIncrement_huber_piecewise {τ γ D : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    uniformIncrement (Optimization.huber τ) γ D =
      if γ ≤ τ then (1 / 2 : ℝ) * γ ^ 2 else τ * γ - (1 / 2 : ℝ) * τ ^ 2 := by
  rw [uniformIncrement_huber hτ hγ hD, huber_eq_piecewise_of_nonneg hγ]

/-- Clustering condition number for the Huber loss (`eq:huber-kappa`): for $\tau > 0$,
$\gamma \ge 0$, and $D \ge 0$, $\kappa_\tau(\gamma, D) = g_\tau(D) / g_\tau(\gamma)$. -/
theorem condNumber_huber {τ γ D : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    condNumber (Optimization.huber τ) γ D =
      Optimization.huber τ D / Optimization.huber τ γ := by
  rw [condNumber_def, uniformIncrement_huber hτ hγ hD]

/-- Quadratic ($k$-means) regime of the Huber condition number: when $0 \le D \le \tau$ and
$0 < \gamma \le \tau$, $\kappa_\tau(\gamma, D) = (D / \gamma)^2$. -/
theorem condNumber_huber_quadratic {τ γ D : ℝ} (hτ : 0 < τ) (hD0 : 0 ≤ D) (hDτ : D ≤ τ)
    (hγ0 : 0 < γ) (hγτ : γ ≤ τ) :
    condNumber (Optimization.huber τ) γ D = (D / γ) ^ 2 := by
  rw [condNumber_huber hτ hγ0.le hD0, huber_of_nonneg_le hD0 hDτ,
    huber_of_nonneg_le hγ0.le hγτ]
  field_simp [hγ0.ne']

/-- Linear ($k$-median) regime formula for the Huber condition number: when $\tau < D$ and
$\tau < \gamma$,
$\kappa_\tau(\gamma, D) = (\tau D - \frac{1}{2} \tau^2) / (\tau \gamma - \frac{1}{2} \tau^2)$. -/
theorem condNumber_huber_linear {τ γ D : ℝ} (hτ : 0 < τ) (hDτ : τ < D) (hγτ : τ < γ) :
    condNumber (Optimization.huber τ) γ D =
      (τ * D - (1 / 2 : ℝ) * τ ^ 2) / (τ * γ - (1 / 2 : ℝ) * τ ^ 2) := by
  rw [condNumber_huber hτ (hτ.trans hγτ).le (hτ.trans hDτ).le,
    huber_of_lt hτ.le hDτ, huber_of_lt hτ.le hγτ]

/-- Linear-regime constant-factor bounds for the Huber condition number: when $\tau < D$ and
$\tau < \gamma$, $\frac{1}{2} (D / \gamma) \le \kappa_\tau(\gamma, D) \le 2 (D / \gamma)$. -/
theorem condNumber_huber_linear_bounds {τ γ D : ℝ} (hτ : 0 < τ) (hDτ : τ < D) (hγτ : τ < γ) :
    (1 / 2 : ℝ) * (D / γ) ≤ condNumber (Optimization.huber τ) γ D ∧
      condNumber (Optimization.huber τ) γ D ≤ 2 * (D / γ) := by
  rw [condNumber_huber_linear hτ hDτ hγτ]
  have hγ : 0 < γ := hτ.trans hγτ
  have hD : 0 < D := hτ.trans hDτ
  have hnum_lo : (1 / 2 : ℝ) * (τ * D) ≤ τ * D - (1 / 2 : ℝ) * τ ^ 2 := by nlinarith
  have hnum_hi : τ * D - (1 / 2 : ℝ) * τ ^ 2 ≤ τ * D := by nlinarith
  have hden_lo : (1 / 2 : ℝ) * (τ * γ) ≤ τ * γ - (1 / 2 : ℝ) * τ ^ 2 := by nlinarith
  have hden_hi : τ * γ - (1 / 2 : ℝ) * τ ^ 2 ≤ τ * γ := by nlinarith
  have hden_pos : 0 < τ * γ - (1 / 2 : ℝ) * τ ^ 2 := by nlinarith
  constructor
  · rw [le_div_iff₀ hden_pos]
    have hmul : (1 / 2 : ℝ) * (D / γ) * (τ * γ - (1 / 2 : ℝ) * τ ^ 2) ≤
        (1 / 2 : ℝ) * (D / γ) * (τ * γ) :=
      mul_le_mul_of_nonneg_left hden_hi (by positivity)
    have hsimp : (1 / 2 : ℝ) * (D / γ) * (τ * γ) = (1 / 2 : ℝ) * (τ * D) := by
      field_simp [hγ.ne']
    linarith
  · rw [div_le_iff₀ hden_pos]
    have hmul : 2 * (D / γ) * ((1 / 2 : ℝ) * (τ * γ)) ≤
        2 * (D / γ) * (τ * γ - (1 / 2 : ℝ) * τ ^ 2) :=
      mul_le_mul_of_nonneg_left hden_lo (by positivity)
    have hsimp : 2 * (D / γ) * ((1 / 2 : ℝ) * (τ * γ)) = τ * D := by
      field_simp [hγ.ne']
    linarith

/-- Mixed regime (large radius, small margin) of the Huber condition number: when $\tau < D$ and
$0 < \gamma \le \tau$, $\kappa_\tau(\gamma, D) = (2 \tau D - \tau^2) / \gamma^2$. -/
theorem condNumber_huber_mixed {τ γ D : ℝ} (hτ : 0 < τ) (hDτ : τ < D) (hγ0 : 0 < γ)
    (hγτ : γ ≤ τ) :
    condNumber (Optimization.huber τ) γ D = (2 * τ * D - τ ^ 2) / γ ^ 2 := by
  rw [condNumber_huber hτ hγ0.le (hτ.trans hDτ).le,
    huber_of_lt hτ.le hDτ, huber_of_nonneg_le hγ0.le hγτ]
  field_simp [hγ0.ne']

/-- Mixed regime (small radius, large margin) of the Huber condition number: when
$0 \le D \le \tau < \gamma$, $\kappa_\tau(\gamma, D) = D^2 / (2 \tau \gamma - \tau^2)$. -/
theorem condNumber_huber_mixed_linear_margin {τ γ D : ℝ} (hτ : 0 < τ) (hD0 : 0 ≤ D) (hDτ : D ≤ τ)
    (hγτ : τ < γ) :
    condNumber (Optimization.huber τ) γ D = D ^ 2 / (2 * τ * γ - τ ^ 2) := by
  rw [condNumber_huber hτ (hτ.trans hγτ).le hD0,
    huber_of_nonneg_le hD0 hDτ, huber_of_lt hτ.le hγτ]
  have hden : 2 * τ * γ - τ ^ 2 ≠ 0 := by nlinarith
  field_simp [hden]

end HuberLoss

/-! ### Section 3: Two-Cluster Phase Boundaries and Condition-Number Equivalences -/

section PhaseBoundaries

/-- Condition-number equivalence for the two-cluster $k$-means exact-recovery threshold:
for $D > 0$, $c_b > 0$, and $\Delta > 2 D$ (so $\gamma = \Delta - 2 D > 0$),
$\Delta / D > 2 + 2 / \sqrt{c_b} \iff \kappa_{\mathrm{means}}(\Delta - 2 D, D) < c_b / 4$. -/
theorem kmeans_threshold_iff_condNumber {D cb Δ : ℝ} (hD : 0 < D) (hcb : 0 < cb)
    (hΔ : 2 * D < Δ) :
    Δ / D > 2 + 2 / Real.sqrt cb ↔
      condNumber (fun r : ℝ ↦ r ^ 2) (Δ - 2 * D) D < cb / 4 := by
  set γ : ℝ := Δ - 2 * D
  have hγ : 0 < γ := sub_pos.mpr hΔ
  have hsq : 0 < Real.sqrt cb := Real.sqrt_pos.mpr hcb
  rw [condNumber_sq hγ.le hD.le]
  have hratio : Δ / D - 2 = γ / D := by
    dsimp only [γ]
    field_simp [hD.ne']
  have h1 : Δ / D > 2 + 2 / Real.sqrt cb ↔ γ / D > 2 / Real.sqrt cb := by
    constructor <;> intro h <;> linarith
  have h2 : γ / D > 2 / Real.sqrt cb ↔ 2 * D < γ * Real.sqrt cb := by
    rw [gt_iff_lt, div_lt_div_iff₀ hsq hD]
  have h3 : 2 * D < γ * Real.sqrt cb ↔ (2 * D) ^ 2 < (γ * Real.sqrt cb) ^ 2 := by
    refine ⟨fun h ↦ pow_lt_pow_left₀ h (by positivity) (by norm_num), fun h ↦ ?_⟩
    by_contra hle
    push Not at hle
    linarith [pow_le_pow_left₀ (by positivity) hle 2]
  have h4 : (2 * D) ^ 2 < (γ * Real.sqrt cb) ^ 2 ↔ D ^ 2 / γ ^ 2 < cb / 4 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hcb.le,
      div_lt_div_iff₀ (sq_pos_of_pos hγ) (by norm_num : (0 : ℝ) < 4)]
    constructor <;> intro h <;> linarith
  exact h1.trans (h2.trans (h3.trans h4))

/-- Polynomial form of the $k$-means exact-recovery threshold:
$\Delta / D > 2 + 2 / \sqrt{c_b} \iff c_b (\Delta - 2 D)^2 > 4 D^2$. -/
theorem kmeans_threshold_iff_mul_sq {D cb Δ : ℝ} (hD : 0 < D) (hcb : 0 < cb)
    (hΔ : 2 * D < Δ) :
    Δ / D > 2 + 2 / Real.sqrt cb ↔ cb * (Δ - 2 * D) ^ 2 > 4 * D ^ 2 := by
  have hγ : 0 < Δ - 2 * D := sub_pos.mpr hΔ
  rw [kmeans_threshold_iff_condNumber hD hcb hΔ, condNumber_sq hγ.le hD.le,
    div_lt_div_iff₀ (sq_pos_of_pos hγ) (by norm_num : (0 : ℝ) < 4)]
  constructor <;> intro h <;> linarith

/-- Condition-number equivalence for the one-dimensional continuous $k$-median exact-recovery
threshold: for $D > 0$, $c_b > 0$, and $\Delta > 2 D$,
$\Delta / D > 2 + 1 / c_b \iff \kappa_{\mathrm{med}}(\Delta - 2 D, D) < c_b$. -/
theorem kmedian_threshold_iff_condNumber {D cb Δ : ℝ} (hD : 0 < D) (hcb : 0 < cb)
    (hΔ : 2 * D < Δ) :
    Δ / D > 2 + 1 / cb ↔ condNumber (fun r : ℝ ↦ r) (Δ - 2 * D) D < cb := by
  set γ : ℝ := Δ - 2 * D
  have hγ : 0 < γ := sub_pos.mpr hΔ
  rw [condNumber_id hγ.le hD.le]
  have hratio : Δ / D - 2 = γ / D := by
    dsimp only [γ]
    field_simp [hD.ne']
  have h1 : Δ / D > 2 + 1 / cb ↔ γ / D > 1 / cb := by
    constructor <;> intro h <;> linarith
  have h2 : γ / D > 1 / cb ↔ D < cb * γ := by
    rw [gt_iff_lt, div_lt_div_iff₀ hcb hD, one_mul, mul_comm]
  have h3 : D < cb * γ ↔ D / γ < cb := by
    rw [div_lt_iff₀ hγ]
  exact h1.trans (h2.trans h3)

/-- Multiplicative form of the continuous $k$-median exact-recovery threshold:
$\Delta / D > 2 + 1 / c_b \iff c_b (\Delta - 2 D) > D$. -/
theorem kmedian_threshold_iff_mul {D cb Δ : ℝ} (hD : 0 < D) (hcb : 0 < cb)
    (hΔ : 2 * D < Δ) :
    Δ / D > 2 + 1 / cb ↔ cb * (Δ - 2 * D) > D := by
  have hγ : 0 < Δ - 2 * D := sub_pos.mpr hΔ
  rw [kmedian_threshold_iff_condNumber hD hcb hΔ, condNumber_id hγ.le hD.le,
    div_lt_iff₀ hγ]

/-- The two sufficient phase boundaries $2 + 2 / \sqrt{c_b}$ and $2 + 1 / c_b$ intersect
precisely at $c_b = 1 / 4$. -/
theorem phase_boundaries_intersect_iff {cb : ℝ} (hcb : 0 < cb) :
    2 + 2 / Real.sqrt cb = 2 + 1 / cb ↔ cb = 1 / 4 := by
  have hsq : 0 < Real.sqrt cb := Real.sqrt_pos.mpr hcb
  constructor
  · intro h
    have hdiv : 2 / Real.sqrt cb = 1 / cb := by linarith
    have hmul : 2 * cb = Real.sqrt cb := by
      rw [div_eq_div_iff hsq.ne' hcb.ne', one_mul] at hdiv
      exact hdiv
    have hsq_eq : (2 * cb) ^ 2 = cb := by
      calc
        (2 * cb) ^ 2 = (Real.sqrt cb) ^ 2 := by rw [hmul]
        _ = cb := Real.sq_sqrt hcb.le
    have hfac : cb * (4 * cb - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1 <;> linarith
  · rintro rfl
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num

/-- Common boundary value at the intersection point $c_b = 1 / 4$: both boundaries equal $6$. -/
theorem phase_boundaries_at_quarter :
    2 + 2 / Real.sqrt (1 / 4 : ℝ) = 6 ∧ 2 + 1 / (1 / 4 : ℝ) = 6 := by
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- In the severe-imbalance regime $0 < c_b < 1 / 4$, the $k$-means sufficient separation
threshold $2 + 2 / \sqrt{c_b}$ is strictly smaller than the one-dimensional continuous $k$-median
threshold $2 + 1 / c_b$. -/
theorem kmeans_threshold_lt_kmedian_of_lt_quarter {cb : ℝ} (hcb : 0 < cb) (hlt : cb < 1 / 4) :
    2 + 2 / Real.sqrt cb < 2 + 1 / cb := by
  have hsq : 0 < Real.sqrt cb := Real.sqrt_pos.mpr hcb
  have hmul : 2 * cb < Real.sqrt cb := by
    have hsq_lt : (2 * cb) ^ 2 < (Real.sqrt cb) ^ 2 := by
      rw [Real.sq_sqrt hcb.le]
      nlinarith
    by_contra hge
    push Not at hge
    linarith [pow_le_pow_left₀ hsq.le hge 2]
  have hdiv : 2 / Real.sqrt cb < 1 / cb := by
    rw [div_lt_div_iff₀ hsq hcb, one_mul]
    exact hmul
  linarith

end PhaseBoundaries

end Papers.arxiv_2604_07744
