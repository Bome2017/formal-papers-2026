module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradovic, Nikola Tuneski,
   "First-order Schwartian derivative and some classes of univalent functions",
   arXiv:2606.03433, https://arxiv.org/abs/2606.03433. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import PaperLib.Analysis.UnivalentFunctions.StronglyStarlike
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Section 1: Definitions of Univalent Function Classes and First-Order Schwarzian Derivative

Formalizes Section 1 (Introduction) of Milutin Obradović and Nikola Tuneski,
*First-order Schwartian derivative and some classes of univalent functions* (`arXiv:2606.03433v1`):

- Connects the normalized analytic class $\mathcal{A}$ (`Complex.IsNormalizedAnalytic`), the
  univalent class $\mathcal{S}$ (`Complex.IsSchlicht`), starlike functions of order $\alpha$
  $\mathcal{S}^\star(\alpha)$ (`Complex.IsStarlikeOfOrder`), convex functions of order $\alpha$
  $\mathcal{C}(\alpha)$ (`Complex.IsConvexOfOrder`), strongly starlike functions of order $\beta$
  $\mathcal{SS}^\star_\beta$ (`Complex.IsStronglyStarlikeOfOrder`), and strongly convex functions
  of order $\beta$ $\mathcal{SC}_\beta$ (`Complex.IsStronglyConvexOfOrder`) on the open unit disc
  $\mathbb{D} = B(0, 1)$.
- Defines the bounded-turning class of order $\alpha$,
  $\mathcal{R}(\alpha) = \{f \in \mathcal{A} : \mathrm{Re} f'(z) > \alpha,\;
  z \in \mathbb{D}\}$ (`IsBoundedTurningOfOrder`), and proves its univalence
  $\mathcal{R}(\alpha) \subseteq \mathcal{S}$ for $0 \le \alpha < 1$ and its coincidence at
  $\alpha = 0$ with the Noshiro–Warschawski class $\mathcal{R}(0)$ (`Complex.IsNoshiroWarschawski`).
- Defines the Ozaki class of order $\alpha$,
  $\mathcal{G}(\alpha) = \{f \in \mathcal{A} :
  \mathrm{Re}(1 + z f''(z)/f'(z)) < 1 + \alpha/2,\; z \in \mathbb{D}\}$ (`IsOzakiClassG`).
- Defines the class
  $\mathcal{U}(\lambda) = \{f \in \mathcal{A} : |(z/f(z))^2 f'(z) - 1| < \lambda,\;
  z \in \mathbb{D}\}$ (`IsClassU`) and proves the equivalence between the divided-difference
  formulation on $\mathbb{D}$ and the punctured formulation on $\mathbb{D} \setminus \{0\}$ for
  $0 < \lambda \le 1$, together with non-vanishing of $f(z)/z$ on $\mathbb{D}$.
- Proves the Taylor coefficient formula (Equation (2), `\label{eq-2}`) for the first-order
  Schwarzian derivative at the origin of any $f \in \mathcal{A}$:
  $$S'_f(0) = 24(a_4 - 2 a_2 a_3 + a_2^3),$$
  where $S_f = \text{TauCeti.schwarzian } f$ and $a_n = \text{Complex.taylorCoeffZero } f\, n$.
-/

public section

namespace Papers.arxiv_2606_03433

open Complex Filter Metric Set Topology

/-! ### 1. The class $\mathcal{R}(\alpha)$ of functions of bounded turning of order $\alpha$ -/

/-- The class $\mathcal{R}(\alpha)$ of normalized analytic functions on the open unit disc
$\mathbb{D} = B(0, 1)$ whose derivative has real part strictly greater than $\alpha$:
$$\mathcal{R}(\alpha) = \{f \in \mathcal{A} : \mathrm{Re} f'(z) > \alpha,\;
z \in \mathbb{D}\}.$$
(`MONT-2026-3-v1.tex`, lines 144–148). -/
def IsBoundedTurningOfOrder (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (deriv f z).re

/-- Definitional unfolding of `IsBoundedTurningOfOrder`. -/
theorem isBoundedTurningOfOrder_def {α : ℝ} {f : ℂ → ℂ} :
    IsBoundedTurningOfOrder α f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (deriv f z).re :=
  Iff.rfl

/-- Characterization of membership in $\mathcal{R}(\alpha)$ (`IsBoundedTurningOfOrder`). -/
@[simp]
theorem isBoundedTurningOfOrder_iff {α : ℝ} {f : ℂ → ℂ} :
    IsBoundedTurningOfOrder α f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (deriv f z).re :=
  Iff.rfl

/-- Every $f \in \mathcal{R}(\alpha)$ belongs to the normalized analytic class $\mathcal{A}$. -/
theorem IsBoundedTurningOfOrder.isNormalizedAnalytic {α : ℝ} {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f) : IsNormalizedAnalytic f :=
  hf.1

/-- For $f \in \mathcal{R}(\alpha)$ and $z \in \mathbb{D}$, $\mathrm{Re} f'(z) > \alpha$. -/
theorem IsBoundedTurningOfOrder.re_deriv_gt {α : ℝ} {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    α < (deriv f z).re :=
  hf.2 z hz

/-- Every $f \in \mathcal{R}(\alpha)$ requires $\alpha < 1$, since $f'(0) = 1$. -/
theorem IsBoundedTurningOfOrder.lt_one {α : ℝ} {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f) : α < 1 := by
  have h0 := hf.re_deriv_gt (mem_ball_self one_pos)
  rwa [hf.isNormalizedAnalytic.deriv_zero, one_re] at h0

/-- Monotonicity of $\mathcal{R}(\alpha)$ in the order parameter $\alpha$. -/
theorem IsBoundedTurningOfOrder.mono {α β : ℝ} {f : ℂ → ℂ} (hle : α ≤ β)
    (hf : IsBoundedTurningOfOrder β f) : IsBoundedTurningOfOrder α f :=
  ⟨hf.1, fun z hz ↦ lt_of_le_of_lt hle (hf.2 z hz)⟩

/-- Congruence of `IsBoundedTurningOfOrder` for functions agreeing on $\mathbb{D}$. -/
theorem IsBoundedTurningOfOrder.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsBoundedTurningOfOrder α f₂ := by
  refine ⟨hf.1.congr heq, fun z hz ↦ ?_⟩
  have hderiv : deriv f₁ z = deriv f₂ z :=
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  rw [← hderiv]
  exact hf.2 z hz

/-- At $\alpha = 0$, $\mathcal{R}(0)$ coincides with the Noshiro–Warschawski bounded-turning class
`Complex.IsNoshiroWarschawski`. -/
theorem isBoundedTurningOfOrder_zero_iff {f : ℂ → ℂ} :
    IsBoundedTurningOfOrder 0 f ↔ IsNoshiroWarschawski f :=
  isNoshiroWarschawski_iff_deriv_re_pos.symm

/-- For $0 \le \alpha$, every $f \in \mathcal{R}(\alpha)$ belongs to the Noshiro–Warschawski class
$\mathcal{R}(0)$. -/
theorem IsBoundedTurningOfOrder.isNoshiroWarschawski {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f) : IsNoshiroWarschawski f :=
  isBoundedTurningOfOrder_zero_iff.mp (hf.mono hα)

/-- By the Noshiro–Warschawski theorem, every $f \in \mathcal{R}(\alpha)$ with $0 \le \alpha$ is
univalent in $\mathbb{D}$, i.e., belongs to $\mathcal{S}$ (`Complex.IsSchlicht`). -/
theorem IsBoundedTurningOfOrder.isSchlicht {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f) : IsSchlicht f :=
  (hf.isNoshiroWarschawski hα).isSchlicht

/-- The identity map belongs to $\mathcal{R}(\alpha)$ for every $\alpha < 1$. -/
theorem isBoundedTurningOfOrder_id {α : ℝ} (hα : α < 1) :
    IsBoundedTurningOfOrder α id := by
  refine ⟨isNormalizedAnalytic_id, fun z _ ↦ ?_⟩
  simpa using hα

/-- Constant maps never belong to $\mathcal{R}(\alpha)$. -/
theorem not_isBoundedTurningOfOrder_const (α : ℝ) (c : ℂ) :
    ¬ IsBoundedTurningOfOrder α (fun _ ↦ c) :=
  fun h ↦ not_isNormalizedAnalytic_const c h.1

/-! ### 2. The Ozaki class $\mathcal{G}(\alpha)$ -/

/-- The Ozaki class $\mathcal{G}(\alpha)$ of locally univalent normalized analytic functions
$f \in \mathcal{A}$ on the open unit disc $\mathbb{D} = B(0, 1)$ satisfying
$$\mathrm{Re}\left[1 + \frac{z f''(z)}{f'(z)}\right] < 1 + \frac{1}{2}\alpha
\quad (z \in \mathbb{D})$$
(`MONT-2026-3-v1.tex`, lines 128–131). -/
def IsOzakiClassG (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < 1 + α / 2

/-- Definitional unfolding of `IsOzakiClassG`. -/
theorem isOzakiClassG_def {α : ℝ} {f : ℂ → ℂ} :
    IsOzakiClassG α f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < 1 + α / 2 :=
  Iff.rfl

/-- Characterization of membership in $\mathcal{G}(\alpha)$ (`IsOzakiClassG`). -/
@[simp]
theorem isOzakiClassG_iff {α : ℝ} {f : ℂ → ℂ} :
    IsOzakiClassG α f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < 1 + α / 2 :=
  Iff.rfl

/-- Every $f \in \mathcal{G}(\alpha)$ belongs to $\mathcal{A}$. -/
theorem IsOzakiClassG.isNormalizedAnalytic {α : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClassG α f) : IsNormalizedAnalytic f :=
  hf.1

/-- Every $f \in \mathcal{G}(\alpha)$ has non-vanishing derivative on $\mathbb{D}$. -/
theorem IsOzakiClassG.deriv_ne_zero {α : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClassG α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv f z ≠ 0 :=
  hf.2.1 z hz

/-- Defining real-part inequality for $f \in \mathcal{G}(\alpha)$ on $\mathbb{D}$. -/
theorem IsOzakiClassG.re_one_add_mul_deriv_div_lt {α : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClassG α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + z * deriv (deriv f) z / deriv f z).re < 1 + α / 2 :=
  hf.2.2 z hz

/-- Every $f \in \mathcal{G}(\alpha)$ requires $0 < \alpha$, evaluated at $z = 0$. -/
theorem IsOzakiClassG.pos {α : ℝ} {f : ℂ → ℂ} (hf : IsOzakiClassG α f) : 0 < α := by
  have h0 := hf.re_one_add_mul_deriv_div_lt (mem_ball_self one_pos)
  simp only [zero_mul, zero_div, add_zero, one_re] at h0
  linarith

/-- Congruence of `IsOzakiClassG` for functions agreeing on $\mathbb{D}$. -/
theorem IsOzakiClassG.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsOzakiClassG α f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsOzakiClassG α f₂ := by
  refine ⟨hf.1.congr heq, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hd : deriv f₁ z = deriv f₂ z :=
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
    rw [← hd]
    exact hf.2.1 z hz
  · have hev : f₁ =ᶠ[𝓝 z] f₂ := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hd1 : deriv f₁ z = deriv f₂ z := hev.deriv_eq
    have hd2 : deriv (deriv f₁) z = deriv (deriv f₂) z := hev.deriv.deriv_eq
    rw [← hd1, ← hd2]
    exact hf.2.2 z hz

/-- The identity map belongs to $\mathcal{G}(\alpha)$ for every $0 < \alpha$. -/
theorem isOzakiClassG_id {α : ℝ} (hα : 0 < α) : IsOzakiClassG α id := by
  refine ⟨isNormalizedAnalytic_id, fun z _ ↦ ?_, fun z _ ↦ ?_⟩
  · rw [deriv_id]
    exact one_ne_zero
  · rw [show deriv id = fun _ : ℂ ↦ (1 : ℂ) from funext deriv_id]
    simp only [deriv_const, mul_zero, div_one, add_zero, one_re]
    linarith

/-- Constant maps never belong to $\mathcal{G}(\alpha)$. -/
theorem not_isOzakiClassG_const (α : ℝ) (c : ℂ) :
    ¬ IsOzakiClassG α (fun _ ↦ c) :=
  fun h ↦ not_isNormalizedAnalytic_const c h.1

/-! ### 3. The class $\mathcal{U}(\lambda)$ -/

/-- The class $\mathcal{U}(\lambda)$ of normalized analytic functions $f \in \mathcal{A}$ on the
open unit disc $\mathbb{D} = B(0, 1)$ satisfying
$$\left|\left(\frac{z}{f(z)}\right)^2 f'(z) - 1\right| < \lambda \quad (z \in \mathbb{D}),$$
where $z / f(z) = (\mathrm{dslope} f\, 0\, z)^{-1}$ extends analytically across $z = 0$ with
value $1$ (`MONT-2026-3-v1.tex`, lines 137–140). -/
def IsClassU (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < lam

/-- Definitional unfolding of `IsClassU`. -/
theorem isClassU_def {lam : ℝ} {f : ℂ → ℂ} :
    IsClassU lam f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < lam :=
  Iff.rfl

/-- Characterization of membership in $\mathcal{U}(\lambda)$ (`IsClassU`). -/
@[simp]
theorem isClassU_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsClassU lam f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < lam :=
  Iff.rfl

/-- Every $f \in \mathcal{U}(\lambda)$ belongs to $\mathcal{A}$. -/
theorem IsClassU.isNormalizedAnalytic {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsClassU lam f) : IsNormalizedAnalytic f :=
  hf.1

/-- Defining norm inequality for $f \in \mathcal{U}(\lambda)$ on $\mathbb{D}$. -/
theorem IsClassU.norm_deriv_div_dslope_sq_sub_one_lt {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsClassU lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv f z / (dslope f 0 z) ^ 2 - 1‖ < lam :=
  hf.2 z hz

/-- Every $f \in \mathcal{U}(\lambda)$ requires $0 < \lambda$. -/
theorem IsClassU.pos {lam : ℝ} {f : ℂ → ℂ} (hf : IsClassU lam f) : 0 < lam := by
  have h0 := hf.norm_deriv_div_dslope_sq_sub_one_lt (mem_ball_self one_pos)
  rwa [hf.1.deriv_zero, hf.1.dslope_zero, one_pow, div_one, sub_self, norm_zero] at h0

/-- For $f \in \mathcal{U}(\lambda)$ with $\lambda \le 1$, the divided difference
$\mathrm{dslope} f\, 0\, z = f(z)/z$ never vanishes on $\mathbb{D}$. -/
theorem IsClassU.dslope_ne_zero {lam : ℝ} (hlam : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassU lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z ≠ 0 := by
  intro h0
  have hlt := hf.norm_deriv_div_dslope_sq_sub_one_lt hz
  rw [h0, zero_pow two_ne_zero, div_zero, zero_sub, norm_neg, norm_one] at hlt
  linarith

/-- For $f \in \mathcal{U}(\lambda)$ with $\lambda \le 1$, $f(z) \ne 0$ for all
$z \in \mathbb{D} \setminus \{0\}$. -/
theorem IsClassU.ne_zero_of_ne_zero {lam : ℝ} (hlam : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassU lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    f z ≠ 0 := by
  rw [hf.1.eq_mul_dslope z]
  exact mul_ne_zero hz0 (hf.dslope_ne_zero hlam hz)

/-- For $f \in \mathcal{U}(\lambda)$ and $z \in \mathbb{D} \setminus \{0\}$,
$|(z / f(z))^2 f'(z) - 1| < \lambda$. -/
theorem IsClassU.norm_div_sq_mul_deriv_sub_one_lt {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsClassU lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖(z / f z) ^ 2 * deriv f z - 1‖ < lam := by
  have heq : (z / f z) ^ 2 * deriv f z = deriv f z / (dslope f 0 z) ^ 2 := by
    rw [hf.1.dslope_eq_div hz0, div_pow, div_pow, div_div_eq_mul_div]
    ring
  rw [heq]
  exact hf.norm_deriv_div_dslope_sq_sub_one_lt hz

/-- Punctured-disc characterization of $\mathcal{U}(\lambda)$ when $0 < \lambda$: a normalized
analytic function $f \in \mathcal{A}$ belongs to $\mathcal{U}(\lambda)$ if and only if
$|(z / f(z))^2 f'(z) - 1| < \lambda$ for all $z \in \mathbb{D} \setminus \{0\}$. -/
theorem isClassU_iff_punctured {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ} :
    IsClassU lam f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖(z / f z) ^ 2 * deriv f z - 1‖ < lam := by
  refine ⟨fun hf ↦ ⟨hf.1, fun z hz hz0 ↦ hf.norm_div_sq_mul_deriv_sub_one_lt hz hz0⟩, ?_⟩
  rintro ⟨hf, hp⟩
  refine ⟨hf, fun z hz ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa [hf.deriv_zero, hf.dslope_zero] using hlam
  · have heq : deriv f z / (dslope f 0 z) ^ 2 = (z / f z) ^ 2 * deriv f z := by
      rw [hf.dslope_eq_div hz0, div_pow, div_pow, div_div_eq_mul_div]
      ring
    rw [heq]
    exact hp z hz hz0

/-- Congruence of `IsClassU` for functions agreeing on $\mathbb{D}$. -/
theorem IsClassU.congr {lam : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsClassU lam f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsClassU lam f₂ := by
  have hf₂ : IsNormalizedAnalytic f₂ := hf.1.congr heq
  refine ⟨hf₂, fun z hz ↦ ?_⟩
  have hd : deriv f₁ z = deriv f₂ z :=
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hds : dslope f₁ 0 z = dslope f₂ 0 z := by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [IsNormalizedAnalytic.dslope_zero hf.1, IsNormalizedAnalytic.dslope_zero hf₂]
    · rw [IsNormalizedAnalytic.dslope_eq_div hf.1 hz0,
        IsNormalizedAnalytic.dslope_eq_div hf₂ hz0, heq hz]
  rw [← hd, ← hds]
  exact hf.2 z hz

/-- The identity map belongs to $\mathcal{U}(\lambda)$ for every $0 < \lambda$. -/
theorem isClassU_id {lam : ℝ} (hlam : 0 < lam) : IsClassU lam id := by
  refine (isClassU_iff_punctured hlam).mpr ⟨isNormalizedAnalytic_id, fun z _ hz0 ↦ ?_⟩
  simp [div_self hz0, hlam]

/-- Constant maps never belong to $\mathcal{U}(\lambda)$. -/
theorem not_isClassU_const (lam : ℝ) (c : ℂ) :
    ¬ IsClassU lam (fun _ ↦ c) :=
  fun h ↦ not_isNormalizedAnalytic_const c h.1

/-! ### 4. First-order Schwarzian derivative at the origin (Equation (2)) -/

/-- For any function $f$ analytic at $0$ with $f'(0) = 1$, the derivative of the Schwarzian
derivative $S_f(z) = \text{TauCeti.schwarzian } f\, z$ at $z = 0$ is given in terms of the
iterated derivatives of $f$ at $0$ by
$$S'_f(0) = f^{(4)}(0) - 4 f''(0) f'''(0) + 3 f''(0)^3.$$ -/
theorem deriv_schwarzian_zero_eq_iteratedDeriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf1 : deriv f 0 = 1) :
    deriv (TauCeti.schwarzian f) 0 =
      iteratedDeriv 4 f 0 - 4 * iteratedDeriv 2 f 0 * iteratedDeriv 3 f 0 +
        3 * (iteratedDeriv 2 f 0) ^ 3 := by
  have han : ∀ k : ℕ, AnalyticAt ℂ (iteratedDeriv k f) 0 := by
    intro k
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv
  have hd : ∀ k : ℕ, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f 0) 0 := by
    intro k
    rw [iteratedDeriv_succ]
    exact (han k).differentiableAt.hasDerivAt
  have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f 0) 0 := by
    simpa only [iteratedDeriv_one] using hd 1
  have hd2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f 0) 0 := hd 2
  have hd3 : HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f 0) 0 := hd 3
  let N : ℂ → ℂ := fun x ↦ 2 * iteratedDeriv 3 f x * deriv f x - 3 * (iteratedDeriv 2 f x) ^ 2
  let D : ℂ → ℂ := fun x ↦ 2 * (deriv f x) ^ 2
  have hN : HasDerivAt N
      ((2 * iteratedDeriv 4 f 0) * deriv f 0 + (2 * iteratedDeriv 3 f 0) * iteratedDeriv 2 f 0 -
        3 * ((2 : ℕ) * (iteratedDeriv 2 f 0) ^ (2 - 1) * iteratedDeriv 3 f 0)) 0 :=
    ((hd3.const_mul 2).mul hd1).sub ((hd2.pow 2).const_mul 3)
  have hD : HasDerivAt D (2 * ((2 : ℕ) * (deriv f 0) ^ (2 - 1) * iteratedDeriv 2 f 0)) 0 :=
    (hd1.pow 2).const_mul 2
  have hD0 : D 0 ≠ 0 := by
    dsimp [D]
    rw [hf1]
    norm_num
  have hS_deriv : HasDerivAt (TauCeti.schwarzian f)
      ((((2 * iteratedDeriv 4 f 0) * deriv f 0 +
          (2 * iteratedDeriv 3 f 0) * iteratedDeriv 2 f 0 -
          3 * ((2 : ℕ) * (iteratedDeriv 2 f 0) ^ (2 - 1) * iteratedDeriv 3 f 0)) * D 0 -
        N 0 * (2 * ((2 : ℕ) * (deriv f 0) ^ (2 - 1) * iteratedDeriv 2 f 0))) / (D 0) ^ 2) 0 := by
    have hEq : TauCeti.schwarzian f = fun x ↦ N x / D x :=
      funext fun x ↦ TauCeti.schwarzian_def f x
    rw [hEq]
    exact hN.div hD hD0
  rw [hS_deriv.deriv]
  dsimp [N, D]
  rw [hf1]
  ring

/-- **Equation (2)** (`\label{eq-2}`, `MONT-2026-3-v1.tex`, lines 156–159): for any normalized
analytic function $f \in \mathcal{A}$ (`Complex.IsNormalizedAnalytic f`) with Taylor expansion
$f(z) = z + a_2 z^2 + a_3 z^3 + a_4 z^4 + \cdots$ ($a_n = \text{Complex.taylorCoeffZero } f\, n$),
the first-order Schwarzian derivative at the origin satisfies
$$S'_f(0) = 24(a_4 - 2 a_2 a_3 + a_2^3).$$ -/
theorem deriv_schwarzian_zero_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    deriv (TauCeti.schwarzian f) 0 =
      24 * (taylorCoeffZero f 4 - 2 * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        (taylorCoeffZero f 2) ^ 3) := by
  have hf_an : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [deriv_schwarzian_zero_eq_iteratedDeriv hf_an hf.deriv_zero]
  simp only [taylorCoeffZero_def, Nat.factorial]
  push_cast
  ring

/-- Norm version of **Equation (2)** (`\label{eq-2}`): for any $f \in \mathcal{A}$,
$$|S'_f(0)| = 24 |a_4 - 2 a_2 a_3 + a_2^3|.$$ -/
theorem norm_deriv_schwarzian_zero_of_isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    ‖deriv (TauCeti.schwarzian f) 0‖ =
      24 * ‖taylorCoeffZero f 4 - 2 * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        (taylorCoeffZero f 2) ^ 3‖ := by
  rw [deriv_schwarzian_zero_of_isNormalizedAnalytic hf, norm_mul, Complex.norm_ofNat]

end Papers.arxiv_2606_03433
