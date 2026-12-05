module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven E. Landsburg, "Some Integer Sequences Arising From Game Theory", arXiv:2607.17102v1 (2026),
https://arxiv.org/abs/2607.17102. Original paper copyright (c) 2026 Steven E. Landsburg, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_17102/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Saddle-Point Rate Function and Uniform Stirling Bounds (`arXiv:2607.17102v1`)

This module formalizes the saddle-point implicit parameter $r(\alpha)$ and rate function
$f(\alpha)$ arising in asymptotic estimates for Stirling numbers of the second kind, the
polynomial-factor asymptotic equivalence relations $a(n) = b(n) n^{O(1)}$ and their uniform
counterparts, and unconditional proofs (under standard Lean axioms) of both the derivative formula
for $f$ and the
uniform two-sided saddle-point bounds for $i! \genfrac{\{}{\}}{0pt}{}{n}{i}$.

## Main declarations

- `Papers.«arxiv-2607.17102».saddlePhi`, `Papers.«arxiv-2607.17102».saddleR`,
  `Papers.«arxiv-2607.17102».saddleF`:
  the defining ratio $\phi(r) = (1 - e^{-r}) / r$, the implicit solution $r(\alpha) > 0$ of
  $\phi(r) = \alpha$ for $\alpha \in (0, 1)$, and the rate function
  $f(\alpha) = \alpha \log(e^{r(\alpha)} - 1) - \log r(\alpha)$ extended continuously by $f(1) = 0$.
- `Papers.«arxiv-2607.17102».hasDerivAt_saddleR`,
  `Papers.«arxiv-2607.17102».continuousOn_saddleF_Ioc`,
  `Papers.«arxiv-2607.17102».hasDerivAt_saddleF`,
  `Papers.«arxiv-2607.17102».strictConcaveOn_saddleF`:
  differentiability and strict antitonicity of $r$, continuity of $f$ on $(0, 1]$, the derivative
  identity $f'(\alpha) = \log(e^{r(\alpha)} - 1)$, and strict concavity of $f$ on $(0, 1)$.
- `Papers.«arxiv-2607.17102».IsPolyRatio`, `Papers.«arxiv-2607.17102».IsPolyRatioUniform`:
  polynomial-ratio
  equivalence relations $a(n) = b(n) n^{O(1)}$ and uniform doubly-indexed families.
- `Papers.«arxiv-2607.17102».stirlingSecond_logConcave_right`,
  `Papers.«arxiv-2607.17102».stirlingSecond_det`,
  `Papers.«arxiv-2607.17102».stirlingSecond_logConcave_left`: combinatorial log-concavity and $2
  \times 2$
  determinant monotonicity for Stirling numbers of the second kind.
- `Papers.«arxiv-2607.17102».stirlingSecond_saddle_bounds`,
  `Papers.«arxiv-2607.17102».stirlingSecond_saddle_poly_bounds_ge_two`,
  `Papers.«arxiv-2607.17102».stirlingSecond_isPolyRatioUniform`: unconditional explicit two-sided
  bounds
  and uniform polynomial-ratio estimate for $i! \genfrac{\{}{\}}{0pt}{}{n}{i}$ relative to
  $n! e^{n f(i / n)}$ for $1 \le i \le n$.

## Source correspondence

`vercounts-arxiv.tex` (Section 9, lines 649--686):

- Notation 9.2 (equations (9.1)--(9.2)): `Papers.«arxiv-2607.17102».saddlePhi`,
  `Papers.«arxiv-2607.17102».saddleR`, `Papers.«arxiv-2607.17102».saddleF`.
- Definition 9.3: `Papers.«arxiv-2607.17102».IsPolyRatio`,
  `Papers.«arxiv-2607.17102».IsPolyRatioUniform`.
- Fact 9.4(a): `Papers.«arxiv-2607.17102».hasDerivAt_saddleF`.
- Fact 9.4(b): `Papers.«arxiv-2607.17102».stirlingSecond_saddle_bounds`,
  `Papers.«arxiv-2607.17102».stirlingSecond_saddle_poly_bounds_ge_two`,
  `Papers.«arxiv-2607.17102».stirlingSecond_isPolyRatioUniform` (stated on $1 \le i \le n$; see
  `README.md#formalization-notes` and `not_stirlingSecond_zero_isPolyRatio` in
  `MainAsymptotics.lean`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2607_17102

/-! ### Implicit Saddle Parameter and Rate Function -/

section SaddleFunctions

/-- Defining ratio $\phi(r) = (1 - e^{-r}) / r$ for the saddle-point implicit equation. -/
noncomputable def saddlePhi (r : ℝ) : ℝ :=
  (1 - Real.exp (-r)) / r

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».saddlePhi`. -/
theorem saddlePhi_def (r : ℝ) : saddlePhi r = (1 - Real.exp (-r)) / r :=
  rfl

/-- Strict positivity of `saddlePhi r` for $r > 0$. -/
theorem saddlePhi_pos {r : ℝ} (hr : 0 < r) : 0 < saddlePhi r := by
  rw [saddlePhi_def]
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))) hr

/-- Upper bound `saddlePhi r < 1` for $r > 0$. -/
theorem saddlePhi_lt_one {r : ℝ} (hr : 0 < r) : saddlePhi r < 1 := by
  rw [saddlePhi_def, div_lt_one hr]
  linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hr.ne')]

/-- Derivative of `saddlePhi` at any $r \ne 0$. -/
theorem hasDerivAt_saddlePhi {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt saddlePhi (((1 + r) * Real.exp (-r) - 1) / r ^ 2) r := by
  have hexp : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-r)) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-r) * (-1)) r :=
      (hasDerivAt_neg r).exp
    exact ((hasDerivAt_const r (1 : ℝ)).fun_sub h1).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) / x)
      ((Real.exp (-r) * r - (1 - Real.exp (-r)) * 1) / r ^ 2) r :=
    hexp.fun_div (hasDerivAt_id r) hr
  exact hdiv.congr_deriv (by ring)

/-- The derivative of `saddlePhi` is strictly negative for every $r > 0$. -/
theorem deriv_saddlePhi_neg {r : ℝ} (hr : 0 < r) :
    ((1 + r) * Real.exp (-r) - 1) / r ^ 2 < 0 := by
  have hexp : r + 1 < Real.exp r := Real.add_one_lt_exp hr.ne'
  have hmul : (1 + r) * Real.exp (-r) < 1 := by
    calc (1 + r) * Real.exp (-r)
        = (r + 1) * Real.exp (-r) := by ring
      _ < Real.exp r * Real.exp (-r) := mul_lt_mul_of_pos_right hexp (Real.exp_pos (-r))
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hmul) (pow_pos hr 2)

/-- Continuity of `saddlePhi` on $(0, \infty)$. -/
theorem continuousOn_saddlePhi_Ioi : ContinuousOn saddlePhi (Set.Ioi (0 : ℝ)) := by
  intro r hr
  exact (hasDerivAt_saddlePhi hr.ne').continuousAt.continuousWithinAt

/-- Strict antitonicity of `saddlePhi` on $(0, \infty)$. -/
theorem strictAntiOn_saddlePhi : StrictAntiOn saddlePhi (Set.Ioi (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) continuousOn_saddlePhi_Ioi fun r hr ↦ ?_
  rw [interior_Ioi] at hr
  rw [(hasDerivAt_saddlePhi hr.ne').deriv]
  exact deriv_saddlePhi_neg hr

/-- Right-hand limit $\lim_{r \to 0^+} \phi(r) = 1$. -/
theorem tendsto_saddlePhi_zero_right : Tendsto saddlePhi (𝓝[>] 0) (𝓝 1) := by
  have hg : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-r)) 1 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (Real.exp (-0) * (-1)) 0 :=
      (hasDerivAt_neg (0 : ℝ)).exp
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1).congr_deriv (by simp)
  have hslope : Tendsto (slope (fun r : ℝ ↦ 1 - Real.exp (-r)) 0) (𝓝[≠] 0) (𝓝 1) :=
    hasDerivAt_iff_tendsto_slope.mp hg
  have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hr ↦ ne_of_gt hr
  refine (hslope.mono_left hle).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [slope_def_field, saddlePhi_def]

/-- Limit $\lim_{r \to +\infty} \phi(r) = 0$. -/
theorem tendsto_saddlePhi_atTop : Tendsto saddlePhi atTop (𝓝 0) := by
  have hnum : Tendsto (fun r : ℝ ↦ 1 - Real.exp (-r)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
  exact hnum.div_atTop tendsto_id

/-- Existence and uniqueness of a positive root of $\phi(r) = \alpha$ for $\alpha \in (0, 1)$. -/
theorem existsUnique_saddlePhi_eq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∃! r : ℝ, 0 < r ∧ saddlePhi r = α := by
  have hev_left : ∀ᶠ r in 𝓝[>] (0 : ℝ), α < saddlePhi r :=
    tendsto_saddlePhi_zero_right.eventually (Ioi_mem_nhds h1)
  have hboth : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ α < saddlePhi r :=
    Filter.Eventually.and self_mem_nhdsWithin hev_left
  obtain ⟨r₁, hr₁_pos, hr₁_gt⟩ := hboth.exists
  have hev_right : ∀ᶠ r in atTop, saddlePhi r < α :=
    tendsto_saddlePhi_atTop.eventually (Iio_mem_nhds h0)
  obtain ⟨r₂, hr₂_lt, hr₁₂⟩ := (Filter.Eventually.and hev_right (eventually_ge_atTop r₁)).exists
  have hcont : ContinuousOn saddlePhi (Set.Icc r₁ r₂) :=
    continuousOn_saddlePhi_Ioi.mono fun r hr ↦ lt_of_lt_of_le hr₁_pos hr.1
  have hmem : α ∈ Set.Icc (saddlePhi r₂) (saddlePhi r₁) := ⟨hr₂_lt.le, hr₁_gt.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hr₁₂ hcont hmem
  refine ⟨r, ⟨lt_of_lt_of_le hr₁_pos hr_mem.1, hr_eq⟩, fun r' ⟨hr'_pos, hr'_eq⟩ ↦ ?_⟩
  exact strictAntiOn_saddlePhi.injOn hr'_pos (lt_of_lt_of_le hr₁_pos hr_mem.1)
    (hr'_eq.trans hr_eq.symm)

/-- Implicit saddle-point parameter $r(\alpha) > 0$ solving $(1 - e^{-r}) / r = \alpha$ for
$\alpha \in (0, 1)$, extended by $0$ outside $(0, 1)$. -/
noncomputable def saddleR (α : ℝ) : ℝ :=
  if h : 0 < α ∧ α < 1 then Classical.choose (existsUnique_saddlePhi_eq h.1 h.2).exists else 0

/-- Positivity $0 < r(\alpha)$ for $\alpha \in (0, 1)$. -/
theorem saddleR_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < saddleR α := by
  simp only [saddleR, h0, h1, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_saddlePhi_eq h0 h1).exists).1

/-- Defining implicit equation $(1 - e^{-r(\alpha)}) / r(\alpha) = \alpha$ for
$\alpha \in (0, 1)$. -/
theorem saddleR_spec {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (1 - Real.exp (-saddleR α)) / saddleR α = α := by
  simp only [saddleR, h0, h1, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_saddlePhi_eq h0 h1).exists).2

/-- Uniqueness characterization of `saddleR`: for $\alpha \in (0, 1)$ and $r > 0$,
$r(\alpha) = r$ if and only if $(1 - e^{-r}) / r = \alpha$. -/
theorem saddleR_eq_iff {α r : ℝ} (h0 : 0 < α) (h1 : α < 1) (hr : 0 < r) :
    saddleR α = r ↔ (1 - Real.exp (-r)) / r = α := by
  constructor
  · rintro rfl
    exact saddleR_spec h0 h1
  · intro hspec
    exact (existsUnique_saddlePhi_eq h0 h1).unique
      ⟨saddleR_pos h0 h1, saddleR_spec h0 h1⟩ ⟨hr, hspec⟩

/-- Strict antitonicity of `saddleR` on $(0, 1)$. -/
theorem strictAntiOn_saddleR : StrictAntiOn saddleR (Set.Ioo (0 : ℝ) 1) := by
  intro α hα β hβ hlt
  by_contra hle
  push Not at hle
  have hphi : saddlePhi (saddleR β) ≤ saddlePhi (saddleR α) :=
    strictAntiOn_saddlePhi.antitoneOn (saddleR_pos hα.1 hα.2) (saddleR_pos hβ.1 hβ.2) hle
  rw [saddlePhi_def, saddleR_spec hβ.1 hβ.2, saddlePhi_def, saddleR_spec hα.1 hα.2] at hphi
  linarith

/-- Continuity of `saddleR` at every $\alpha \in (0, 1)$. -/
theorem continuousAt_saddleR {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : ContinuousAt saddleR α := by
  have himg : (fun x ↦ -saddleR x) '' Set.Ioo (0 : ℝ) 1 = Set.Iio (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Iio]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact neg_lt_zero.mpr (saddleR_pos hx0 hx1)
    · intro hy
      have hr : 0 < -y := neg_pos.mpr hy
      refine ⟨saddlePhi (-y), ⟨saddlePhi_pos hr, saddlePhi_lt_one hr⟩, ?_⟩
      rw [(saddleR_eq_iff (saddlePhi_pos hr) (saddlePhi_lt_one hr) hr).mpr rfl, neg_neg]
  have hmono : StrictMonoOn (fun x ↦ -saddleR x) (Set.Ioo (0 : ℝ) 1) :=
    strictAntiOn_saddleR.neg
  have hcont_neg : ContinuousAt (fun x ↦ -saddleR x) α := by
    refine hmono.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds ⟨h0, h1⟩) ?_
    rw [himg]
    exact isOpen_Iio.mem_nhds (neg_lt_zero.mpr (saddleR_pos h0 h1))
  simpa using hcont_neg.neg

/-- Differentiability of `saddleR` at any $\alpha \in (0, 1)$, computed by inverse differentiation
from `saddlePhi`. -/
theorem hasDerivAt_saddleR {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    HasDerivAt saddleR ((saddleR α) ^ 2 / ((1 + saddleR α) * Real.exp (-saddleR α) - 1)) α := by
  have hr_pos : 0 < saddleR α := saddleR_pos h0 h1
  have hphi := hasDerivAt_saddlePhi hr_pos.ne'
  have hne : ((1 + saddleR α) * Real.exp (-saddleR α) - 1) / (saddleR α) ^ 2 ≠ 0 :=
    (deriv_saddlePhi_neg hr_pos).ne
  have hinv : ∀ᶠ y in 𝓝 α, saddlePhi (saddleR y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with y hy
    exact saddleR_spec hy.1 hy.2
  have hres := hphi.of_local_left_inverse (continuousAt_saddleR h0 h1) hne hinv
  rwa [inv_div] at hres

private lemma mem_Ioo_nhdsLT_one {a : ℝ} (ha : a < 1) : Set.Ioo a 1 ∈ 𝓝[<] (1 : ℝ) :=
  mem_of_superset (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ha)) self_mem_nhdsWithin)
    fun _ hx ↦ ⟨hx.1, hx.2⟩

/-- Left-hand limit $\lim_{\alpha \to 1^-} r(\alpha) = 0$. -/
theorem tendsto_saddleR_one_left : Tendsto saddleR (𝓝[<] 1) (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [mem_Ioo_nhdsLT_one zero_lt_one] with α hα
    exact ha.trans (saddleR_pos hα.1 hα.2)
  · have hlt : saddlePhi b < 1 := saddlePhi_lt_one hb
    filter_upwards [mem_Ioo_nhdsLT_one hlt] with α hα
    have h0 : 0 < α := lt_trans (saddlePhi_pos hb) hα.1
    by_contra hle
    push Not at hle
    have hphi : saddlePhi (saddleR α) ≤ saddlePhi b :=
      strictAntiOn_saddlePhi.antitoneOn hb (saddleR_pos h0 hα.2) hle
    rw [saddlePhi_def, saddleR_spec h0 hα.2] at hphi
    linarith [hα.1]

/-- The saddle-point rate function $f(\alpha) = \alpha \log(e^{r(\alpha)} - 1) - \log r(\alpha)$
for $\alpha \in (0, 1)$, extended by $0$ elsewhere (in particular $f(1) = 0$). -/
noncomputable def saddleF (α : ℝ) : ℝ :=
  if 0 < α ∧ α < 1 then
    α * Real.log (Real.exp (saddleR α) - 1) - Real.log (saddleR α)
  else 0

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».saddleF`. -/
theorem saddleF_def (α : ℝ) :
    saddleF α =
      if 0 < α ∧ α < 1 then
        α * Real.log (Real.exp (saddleR α) - 1) - Real.log (saddleR α)
      else 0 :=
  rfl

/-- Evaluation of `saddleF` on $(0, 1)$. -/
theorem saddleF_eq_of_mem_Ioo {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    saddleF α = α * Real.log (Real.exp (saddleR α) - 1) - Real.log (saddleR α) := by
  simp only [saddleF, hα.1, hα.2, and_self, ↓reduceIte]

/-- Boundary value `saddleF 1 = 0`. -/
@[simp]
theorem saddleF_one : saddleF 1 = 0 := by
  simp [saddleF_def]

private lemma exp_neg_le_one_sub_add_sq_div_two {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-r) ≤ 1 - r + r ^ 2 / 2 := by
  let h : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt h (x - 1 + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2) (-1 + x) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact (hlin.fun_add hp).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hderiv x).deriv]
      linarith [Real.add_one_le_exp (-x)]
  have h0 : h 0 ≤ h r := hmono (Set.mem_Ici.mpr le_rfl) hr hr
  dsimp [h] at h0
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

/-- Left-hand limit $\lim_{\alpha \to 1^-} f(\alpha) = 0$. -/
theorem tendsto_saddleF_one_left : Tendsto saddleF (𝓝[<] 1) (𝓝 0) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := mem_Ioo_nhdsLT_one zero_lt_one
  have hrew :
      ∀ᶠ α in 𝓝[<] (1 : ℝ),
        saddleF α =
          α * saddleR α + α * Real.log α - (1 - α) * Real.log (saddleR α) := by
    filter_upwards [hIoo] with α hα
    have hr_pos : 0 < saddleR α := saddleR_pos hα.1 hα.2
    have hspec : (1 - Real.exp (-saddleR α)) / saddleR α = α := saddleR_spec hα.1 hα.2
    have hexp_sub : Real.exp (saddleR α) - 1 = Real.exp (saddleR α) * (saddleR α * α) := by
      have h1 : 1 - Real.exp (-saddleR α) = saddleR α * α :=
        ((div_eq_iff hr_pos.ne').mp hspec).trans (mul_comm _ _)
      calc Real.exp (saddleR α) - 1
          = Real.exp (saddleR α) * (1 - Real.exp (-saddleR α)) := by
              rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = Real.exp (saddleR α) * (saddleR α * α) := by rw [h1]
    have hlog : Real.log (Real.exp (saddleR α) - 1) =
        saddleR α + Real.log (saddleR α) + Real.log α := by
      rw [hexp_sub, Real.log_mul (Real.exp_pos _).ne' (mul_pos hr_pos hα.1).ne',
        Real.log_exp, Real.log_mul hr_pos.ne' hα.1.ne', add_assoc]
    rw [saddleF_eq_of_mem_Ioo hα, hlog]
    ring
  have ht1 : Tendsto (fun α : ℝ ↦ α * saddleR α) (𝓝[<] 1) (𝓝 (1 * 0)) :=
    (continuousWithinAt_id.tendsto).mul tendsto_saddleR_one_left
  have ht2 : Tendsto (fun α : ℝ ↦ α * Real.log α) (𝓝[<] 1) (𝓝 (1 * Real.log 1)) :=
    (continuousWithinAt_id.tendsto).mul
      ((Real.continuousAt_log one_ne_zero).continuousWithinAt.tendsto)
  have ht3 : Tendsto (fun α : ℝ ↦ (1 - α) * Real.log (saddleR α)) (𝓝[<] 1) (𝓝 0) := by
    have hmul_log : Tendsto (fun α : ℝ ↦ saddleR α * Real.log (saddleR α)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.continuous_mul_log.tendsto 0).comp tendsto_saddleR_one_left
    refine squeeze_zero_norm' ?_ (by simpa using hmul_log.norm)
    filter_upwards [hIoo] with α hα
    have hr_pos : 0 < saddleR α := saddleR_pos hα.1 hα.2
    have h1sub_pos : 0 < 1 - α := sub_pos.mpr hα.2
    have h1sub_le : 1 - α ≤ saddleR α := by
      have hspec : (1 - Real.exp (-saddleR α)) / saddleR α = α := saddleR_spec hα.1 hα.2
      have hexp := exp_neg_le_one_sub_add_sq_div_two hr_pos.le
      have hnum : saddleR α - 1 + Real.exp (-saddleR α) ≤ saddleR α ^ 2 / 2 := by linarith
      have hhalf : 1 - α ≤ saddleR α / 2 := by
        calc 1 - α
            = (saddleR α - (1 - Real.exp (-saddleR α))) / saddleR α := by
                rw [sub_div, div_self hr_pos.ne', hspec]
          _ = (saddleR α - 1 + Real.exp (-saddleR α)) / saddleR α := by ring
          _ ≤ (saddleR α ^ 2 / 2) / saddleR α := div_le_div_of_nonneg_right hnum hr_pos.le
          _ = saddleR α / 2 := by field_simp [hr_pos.ne']
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h1sub_pos, abs_of_pos hr_pos]
    exact mul_le_mul_of_nonneg_right h1sub_le (abs_nonneg _)
  have hsum : Tendsto (fun α : ℝ ↦ α * saddleR α + α * Real.log α -
      (1 - α) * Real.log (saddleR α)) (𝓝[<] 1) (𝓝 (1 * 0 + 1 * Real.log 1 - 0)) :=
    (ht1.add ht2).sub ht3
  simp only [mul_zero, Real.log_one, add_zero, sub_zero] at hsum
  exact hsum.congr' (hrew.mono fun _ h ↦ h.symm)

/-- Derivative formula $f'(\alpha) = \log(e^{r(\alpha)} - 1)$ on $(0, 1)$. -/
theorem hasDerivAt_saddleF {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    HasDerivAt saddleF (Real.log (Real.exp (saddleR α) - 1)) α := by
  have hr_pos : 0 < saddleR α := saddleR_pos h0 h1
  have hexp_sub_pos : 0 < Real.exp (saddleR α) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hr_pos)
  let r' : ℝ := (saddleR α) ^ 2 / ((1 + saddleR α) * Real.exp (-saddleR α) - 1)
  have hr_deriv : HasDerivAt saddleR r' α := hasDerivAt_saddleR h0 h1
  have hexp_deriv : HasDerivAt (fun x ↦ Real.exp (saddleR x) - 1)
      (Real.exp (saddleR α) * r') α := by
    simpa using (hr_deriv.exp).sub_const 1
  have hlog1 : HasDerivAt (fun x ↦ Real.log (Real.exp (saddleR x) - 1))
      ((Real.exp (saddleR α) * r') / (Real.exp (saddleR α) - 1)) α :=
    hexp_deriv.log hexp_sub_pos.ne'
  have hprod : HasDerivAt (fun x ↦ x * Real.log (Real.exp (saddleR x) - 1))
      (1 * Real.log (Real.exp (saddleR α) - 1) +
        α * ((Real.exp (saddleR α) * r') / (Real.exp (saddleR α) - 1))) α :=
    (hasDerivAt_id α).mul hlog1
  have hlog2 : HasDerivAt (fun x ↦ Real.log (saddleR x)) (r' / saddleR α) α :=
    hr_deriv.log hr_pos.ne'
  have hg : HasDerivAt
      (fun x ↦ x * Real.log (Real.exp (saddleR x) - 1) - Real.log (saddleR x))
      (1 * Real.log (Real.exp (saddleR α) - 1) +
        α * ((Real.exp (saddleR α) * r') / (Real.exp (saddleR α) - 1)) - r' / saddleR α) α :=
    hprod.fun_sub hlog2
  have hcancel :
      1 * Real.log (Real.exp (saddleR α) - 1) +
        α * ((Real.exp (saddleR α) * r') / (Real.exp (saddleR α) - 1)) - r' / saddleR α =
      Real.log (Real.exp (saddleR α) - 1) := by
    have hspec : (1 - Real.exp (-saddleR α)) / saddleR α = α := saddleR_spec h0 h1
    have hprod_eq : α * Real.exp (saddleR α) = (Real.exp (saddleR α) - 1) / saddleR α := by
      calc α * Real.exp (saddleR α)
          = ((1 - Real.exp (-saddleR α)) / saddleR α) * Real.exp (saddleR α) := by rw [hspec]
        _ = ((1 - Real.exp (-saddleR α)) * Real.exp (saddleR α)) / saddleR α :=
              div_mul_eq_mul_div _ _ _
        _ = (Real.exp (saddleR α) - 1) / saddleR α := by
              congr 1
              rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc 1 * Real.log (Real.exp (saddleR α) - 1) +
          α * ((Real.exp (saddleR α) * r') / (Real.exp (saddleR α) - 1)) - r' / saddleR α
        = Real.log (Real.exp (saddleR α) - 1) +
            ((α * Real.exp (saddleR α)) * r') / (Real.exp (saddleR α) - 1) - r' / saddleR α := by
              ring
      _ = Real.log (Real.exp (saddleR α) - 1) +
            (((Real.exp (saddleR α) - 1) / saddleR α) * r') / (Real.exp (saddleR α) - 1) -
            r' / saddleR α := by rw [hprod_eq]
      _ = Real.log (Real.exp (saddleR α) - 1) := by
            field_simp [hexp_sub_pos.ne', hr_pos.ne']
            ring
  rw [hcancel] at hg
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with x hx
  exact saddleF_eq_of_mem_Ioo hx

/-- Continuity of `saddleF` on $(0, 1]$. -/
theorem continuousOn_saddleF_Ioc : ContinuousOn saddleF (Set.Ioc (0 : ℝ) 1) := by
  intro α hα
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · have hleft : ContinuousWithinAt saddleF (Set.Iio (1 : ℝ)) 1 := by
      rw [ContinuousWithinAt, saddleF_one]
      exact tendsto_saddleF_one_left
    exact (continuousWithinAt_insert_self.mpr hleft).mono fun _ hx ↦
      (lt_or_eq_of_le hx.2).symm
  · exact (hasDerivAt_saddleF hα.1 hlt).continuousAt.continuousWithinAt

/-- Strict concavity of `saddleF` on $(0, 1)$. -/
theorem strictConcaveOn_saddleF : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) saddleF := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1)
    (continuousOn_saddleF_Ioc.mono Set.Ioo_subset_Ioc_self) ?_
  rw [interior_Ioo]
  intro α hα β hβ hlt
  rw [(hasDerivAt_saddleF hα.1 hα.2).deriv, (hasDerivAt_saddleF hβ.1 hβ.2).deriv]
  have hr : saddleR β < saddleR α := strictAntiOn_saddleR hα hβ hlt
  have hexp_pos : 0 < Real.exp (saddleR β) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (saddleR_pos hβ.1 hβ.2))
  exact Real.log_lt_log hexp_pos (sub_lt_sub_right (Real.exp_lt_exp.mpr hr) 1)

end SaddleFunctions

/-! ### Polynomial-Ratio Asymptotic Equivalence -/

section PolyRatio

/-- Two sequences satisfy $a(n) = b(n) n^{O(1)}$ if there exists $C > 0$ such that eventually
$n^{-C} \le a(n) / b(n) \le n^C$. -/
def IsPolyRatio (a b : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-C) ≤ a n / b n ∧ a n / b n ≤ (n : ℝ) ^ C

/-- Unfolding identity for `Papers.«arxiv-2607.17102».IsPolyRatio`. -/
theorem isPolyRatio_def (a b : ℕ → ℝ) :
    IsPolyRatio a b = (∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-C) ≤ a n / b n ∧ a n / b n ≤ (n : ℝ) ^ C) :=
  rfl

/-- Equivalence form of `Papers.«arxiv-2607.17102».IsPolyRatio`. -/
@[simp, grind =]
theorem isPolyRatio_iff (a b : ℕ → ℝ) :
    IsPolyRatio a b ↔ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-C) ≤ a n / b n ∧ a n / b n ≤ (n : ℝ) ^ C :=
  Iff.rfl

/-- Two doubly-indexed sequences satisfy $a(n, i) = b(n, i) n^{O(1)}$ uniformly over $P(n, i)$ if a
single constant $C > 0$ satisfies $n^{-C} \le a(n, i) / b(n, i) \le n^C$ for all $i$ with $P(n, i)$
and all sufficiently large $n$. -/
def IsPolyRatioUniform (a b : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, P n i →
      (n : ℝ) ^ (-C) ≤ a n i / b n i ∧ a n i / b n i ≤ (n : ℝ) ^ C

/-- Unfolding identity for `Papers.«arxiv-2607.17102».IsPolyRatioUniform`. -/
theorem isPolyRatioUniform_def (a b : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop) :
    IsPolyRatioUniform a b P = (∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, P n i →
        (n : ℝ) ^ (-C) ≤ a n i / b n i ∧ a n i / b n i ≤ (n : ℝ) ^ C) :=
  rfl

/-- Equivalence form of `Papers.«arxiv-2607.17102».IsPolyRatioUniform`. -/
@[simp, grind =]
theorem isPolyRatioUniform_iff (a b : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop) :
    IsPolyRatioUniform a b P ↔ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, P n i →
        (n : ℝ) ^ (-C) ≤ a n i / b n i ∧ a n i / b n i ≤ (n : ℝ) ^ C :=
  Iff.rfl

/-- Constructing `IsPolyRatio` from an explicit polynomial exponent $C > 0$. -/
theorem IsPolyRatio.of_bounds {a b : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-C) ≤ a n / b n ∧ a n / b n ≤ (n : ℝ) ^ C) :
    IsPolyRatio a b :=
  ⟨C, hC, h⟩

/-- Reflexivity of `IsPolyRatio` for eventually nonzero sequences. -/
theorem IsPolyRatio.refl (a : ℕ → ℝ) (ha : ∀ᶠ n in atTop, a n ≠ 0) : IsPolyRatio a a := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [ha, eventually_ge_atTop 1] with n hne hn1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_self hne, Real.rpow_neg (by positivity), Real.rpow_one]
  exact ⟨inv_le_one_of_one_le₀ hn, hn⟩

/-- Symmetry of `IsPolyRatio`. -/
theorem IsPolyRatio.symm {a b : ℕ → ℝ} (h : IsPolyRatio a b) : IsPolyRatio b a := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with n ⟨hlo, hhi⟩ hn1
  have hn : (0 : ℝ) < n := by positivity
  have hrpow_pos : 0 < (n : ℝ) ^ (-C) := Real.rpow_pos_of_pos hn (-C)
  have hdiv_pos : 0 < a n / b n := hrpow_pos.trans_le hlo
  rw [← inv_div]
  refine ⟨?_, ?_⟩
  · calc (n : ℝ) ^ (-C)
        = ((n : ℝ) ^ C)⁻¹ := Real.rpow_neg hn.le C
      _ ≤ (a n / b n)⁻¹ := inv_anti₀ hdiv_pos hhi
  · calc (a n / b n)⁻¹
        ≤ ((n : ℝ) ^ (-C))⁻¹ := inv_anti₀ hrpow_pos hlo
      _ = (n : ℝ) ^ C := by rw [Real.rpow_neg hn.le C, inv_inv]

/-- Transitivity of `IsPolyRatio`. -/
theorem IsPolyRatio.trans {a b c : ℕ → ℝ} (hab : IsPolyRatio a b) (hbc : IsPolyRatio b c) :
    IsPolyRatio a c := by
  obtain ⟨C₁, hC₁, h₁⟩ := hab
  obtain ⟨C₂, hC₂, h₂⟩ := hbc
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with n ⟨h1l, h1u⟩ ⟨h2l, h2u⟩ hn1
  have hn : (0 : ℝ) < n := by positivity
  have h1_pos : 0 < a n / b n := (Real.rpow_pos_of_pos hn (-C₁)).trans_le h1l
  have h2_pos : 0 < b n / c n := (Real.rpow_pos_of_pos hn (-C₂)).trans_le h2l
  have hb0 : b n ≠ 0 := by
    intro hb
    simp [hb] at h1_pos
  have hmul_eq : a n / c n = (a n / b n) * (b n / c n) := by field_simp [hb0]
  rw [hmul_eq, neg_add, Real.rpow_add hn, Real.rpow_add hn]
  exact ⟨mul_le_mul h1l h2l (Real.rpow_pos_of_pos hn _).le h1_pos.le,
    mul_le_mul h1u h2u h2_pos.le (Real.rpow_pos_of_pos hn _).le⟩

/-- Pointwise product closure of `IsPolyRatio`. -/
theorem IsPolyRatio.mul {a₁ b₁ a₂ b₂ : ℕ → ℝ}
    (h₁ : IsPolyRatio a₁ b₁) (h₂ : IsPolyRatio a₂ b₂) :
    IsPolyRatio (fun n ↦ a₁ n * a₂ n) (fun n ↦ b₁ n * b₂ n) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁
  obtain ⟨C₂, hC₂, hb₂⟩ := h₂
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  filter_upwards [hb₁, hb₂, eventually_ge_atTop 1] with n ⟨h1l, h1u⟩ ⟨h2l, h2u⟩ hn1
  have hn : (0 : ℝ) < n := by positivity
  have h1_pos : 0 < a₁ n / b₁ n := (Real.rpow_pos_of_pos hn (-C₁)).trans_le h1l
  have h2_pos : 0 < a₂ n / b₂ n := (Real.rpow_pos_of_pos hn (-C₂)).trans_le h2l
  rw [mul_div_mul_comm, neg_add, Real.rpow_add hn, Real.rpow_add hn]
  exact ⟨mul_le_mul h1l h2l (Real.rpow_pos_of_pos hn _).le h1_pos.le,
    mul_le_mul h1u h2u h2_pos.le (Real.rpow_pos_of_pos hn _).le⟩

/-- Any sequence ratio trapped between positive constants satisfies `IsPolyRatio`. -/
theorem IsPolyRatio.of_const_bounds {a b : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h : ∀ᶠ n in atTop, c₁ ≤ a n / b n ∧ a n / b n ≤ c₂) : IsPolyRatio a b := by
  refine ⟨1, one_pos, ?_⟩
  have h_inv : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ ≤ c₁ :=
    tendsto_inv_atTop_nhds_zero_nat.eventually (Iic_mem_nhds hc₁)
  have h_top : ∀ᶠ n : ℕ in atTop, c₂ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c₂)
  filter_upwards [h, h_inv, h_top, eventually_ge_atTop 1] with n ⟨hlo, hhi⟩ hinv htop hn1
  have hn : (0 : ℝ) ≤ n := by positivity
  rw [Real.rpow_neg hn, Real.rpow_one]
  exact ⟨hinv.trans hlo, hhi.trans htop⟩

/-- Constructing `IsPolyRatioUniform` from an explicit polynomial exponent $C > 0$. -/
theorem IsPolyRatioUniform.of_bounds {a b : ℕ → ℕ → ℝ} {P : ℕ → ℕ → Prop} {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, P n i →
      (n : ℝ) ^ (-C) ≤ a n i / b n i ∧ a n i / b n i ≤ (n : ℝ) ^ C) :
    IsPolyRatioUniform a b P :=
  ⟨C, hC, h⟩

/-- Monotonicity of `IsPolyRatioUniform` under strengthening the index predicate $P$. -/
theorem IsPolyRatioUniform.mono {a b : ℕ → ℕ → ℝ} {P Q : ℕ → ℕ → Prop}
    (h : IsPolyRatioUniform a b P) (hQP : ∀ n i, Q n i → P n i) :
    IsPolyRatioUniform a b Q := by
  obtain ⟨C, hC, hb⟩ := h
  exact ⟨C, hC, hb.mono fun n hn i hi ↦ hn i (hQP n i hi)⟩

/-- Specializing a uniform polynomial-ratio estimate along an eventually admissible sequence
$i(n)$. -/
theorem IsPolyRatioUniform.apply {a b : ℕ → ℕ → ℝ} {P : ℕ → ℕ → Prop}
    (h : IsPolyRatioUniform a b P) {i : ℕ → ℕ} (hi : ∀ᶠ n in atTop, P n (i n)) :
    IsPolyRatio (fun n ↦ a n (i n)) (fun n ↦ b n (i n)) := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, hi] with n hn hni
  exact hn (i n) hni

/-- Symmetry of `IsPolyRatioUniform`. -/
theorem IsPolyRatioUniform.symm {a b : ℕ → ℕ → ℝ} {P : ℕ → ℕ → Prop}
    (h : IsPolyRatioUniform a b P) : IsPolyRatioUniform b a P := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with n hn hn1 i hi
  obtain ⟨hlo, hhi⟩ := hn i hi
  have hns : (0 : ℝ) < n := by positivity
  have hrpow_pos : 0 < (n : ℝ) ^ (-C) := Real.rpow_pos_of_pos hns (-C)
  have hdiv_pos : 0 < a n i / b n i := hrpow_pos.trans_le hlo
  rw [← inv_div]
  exact ⟨(Real.rpow_neg hns.le C).symm ▸ inv_anti₀ hdiv_pos hhi,
    (by rw [Real.rpow_neg hns.le C, inv_inv] : ((n : ℝ) ^ (-C))⁻¹ = (n : ℝ) ^ C) ▸
      inv_anti₀ hrpow_pos hlo⟩

/-- Transitivity of `IsPolyRatioUniform`. -/
theorem IsPolyRatioUniform.trans {a b c : ℕ → ℕ → ℝ} {P : ℕ → ℕ → Prop}
    (hab : IsPolyRatioUniform a b P) (hbc : IsPolyRatioUniform b c P) :
    IsPolyRatioUniform a c P := by
  obtain ⟨C₁, hC₁, h₁⟩ := hab
  obtain ⟨C₂, hC₂, h₂⟩ := hbc
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with n hn1 hn2 hn_ge i hi
  obtain ⟨h1l, h1u⟩ := hn1 i hi
  obtain ⟨h2l, h2u⟩ := hn2 i hi
  have hn : (0 : ℝ) < n := by positivity
  have h1_pos : 0 < a n i / b n i := (Real.rpow_pos_of_pos hn (-C₁)).trans_le h1l
  have h2_pos : 0 < b n i / c n i := (Real.rpow_pos_of_pos hn (-C₂)).trans_le h2l
  have hb0 : b n i ≠ 0 := by
    intro hb
    simp [hb] at h1_pos
  have hmul_eq : a n i / c n i = (a n i / b n i) * (b n i / c n i) := by field_simp [hb0]
  rw [hmul_eq, neg_add, Real.rpow_add hn, Real.rpow_add hn]
  exact ⟨mul_le_mul h1l h2l (Real.rpow_pos_of_pos hn _).le h1_pos.le,
    mul_le_mul h1u h2u h2_pos.le (Real.rpow_pos_of_pos hn _).le⟩

/-- Congruence of `IsPolyRatio` under eventually equal sequences. -/
theorem IsPolyRatio.congr {a a' b b' : ℕ → ℝ} (ha : a =ᶠ[atTop] a') (hb : b =ᶠ[atTop] b')
    (h : IsPolyRatio a b) : IsPolyRatio a' b' := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, ha, hb] with n hn hna hnb
  rwa [← hna, ← hnb]

/-- Reflexivity of `IsPolyRatioUniform` for eventually nonzero families on $P$. -/
theorem IsPolyRatioUniform.refl (a : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop)
    (ha : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, P n i → a n i ≠ 0) : IsPolyRatioUniform a a P := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [ha, eventually_ge_atTop 1] with n hne hn1 i hi
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_self (hne i hi), Real.rpow_neg (by positivity), Real.rpow_one]
  exact ⟨inv_le_one_of_one_le₀ hn, hn⟩

/-- Pointwise product closure of `IsPolyRatioUniform`. -/
theorem IsPolyRatioUniform.mul {a₁ b₁ a₂ b₂ : ℕ → ℕ → ℝ} {P : ℕ → ℕ → Prop}
    (h₁ : IsPolyRatioUniform a₁ b₁ P) (h₂ : IsPolyRatioUniform a₂ b₂ P) :
    IsPolyRatioUniform (fun n i ↦ a₁ n i * a₂ n i) (fun n i ↦ b₁ n i * b₂ n i) P := by
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁
  obtain ⟨C₂, hC₂, hb₂⟩ := h₂
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  filter_upwards [hb₁, hb₂, eventually_ge_atTop 1] with n hn1 hn2 _ i hi
  obtain ⟨h1l, h1u⟩ := hn1 i hi
  obtain ⟨h2l, h2u⟩ := hn2 i hi
  have hn : (0 : ℝ) < n := by positivity
  have h1_pos : 0 < a₁ n i / b₁ n i := (Real.rpow_pos_of_pos hn (-C₁)).trans_le h1l
  have h2_pos : 0 < a₂ n i / b₂ n i := (Real.rpow_pos_of_pos hn (-C₂)).trans_le h2l
  rw [mul_div_mul_comm, neg_add, Real.rpow_add hn, Real.rpow_add hn]
  exact ⟨mul_le_mul h1l h2l (Real.rpow_pos_of_pos hn _).le h1_pos.le,
    mul_le_mul h1u h2u h2_pos.le (Real.rpow_pos_of_pos hn _).le⟩

end PolyRatio

/-! ### Log-Concavity of Stirling Numbers of the Second Kind -/

section StirlingLogConcavity

private lemma stirlingSecond_pos_of_le {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    0 < m.stirlingSecond k := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rw [Nat.stirlingSecond_self]
      exact zero_lt_one
    · rw [Nat.stirlingSecond_succ_left m k (by omega)]
      exact Nat.add_pos_left (Nat.mul_pos hk (ih hk (by omega))) _

/-- Row-wise log-concavity of Stirling numbers of the second kind:
$\genfrac{\{}{\}}{0pt}{}{m}{k} \genfrac{\{}{\}}{0pt}{}{m}{k + 2} \le
\genfrac{\{}{\}}{0pt}{}{m}{k + 1}^2$ for all $m, k \in \mathbb{N}$. -/
theorem stirlingSecond_logConcave_right (m k : ℕ) :
    m.stirlingSecond k * m.stirlingSecond (k + 2) ≤ (m.stirlingSecond (k + 1)) ^ 2 := by
  induction m generalizing k with
  | zero =>
    rw [Nat.stirlingSecond_zero_succ, mul_zero]
    exact Nat.zero_le _
  | succ m ih =>
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero, zero_mul]
      exact Nat.zero_le _
    | succ j =>
      let kz : ℤ := (j + 1 : ℕ)
      let z : ℤ := m.stirlingSecond j
      let a : ℤ := m.stirlingSecond (j + 1)
      let b : ℤ := m.stirlingSecond (j + 2)
      let c : ℤ := m.stirlingSecond (j + 3)
      have ha0 : 0 ≤ a := Int.natCast_nonneg _
      have hb0 : 0 ≤ b := Int.natCast_nonneg _
      have hc0 : 0 ≤ c := Int.natCast_nonneg _
      have hzb : z * b ≤ a ^ 2 := by dsimp [z, b, a]; exact_mod_cast ih j
      have hac : a * c ≤ b ^ 2 := by dsimp [a, c, b]; exact_mod_cast ih (j + 1)
      have hzc : z * c ≤ a * b := by
        by_cases ha : a = 0
        · have hm : m < j + 1 := by
            by_contra hge
            push Not at hge
            have hpos := stirlingSecond_pos_of_le (m := m) (k := j + 1) (by omega) hge
            have ha_pos : (0 : ℤ) < a := by dsimp [a]; exact_mod_cast hpos
            linarith
          have hc : c = 0 := by
            dsimp [c]; rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : m < j + 3)]; rfl
          rw [ha, hc, mul_zero, zero_mul]
        · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
          by_cases hb : b = 0
          · have hc_eq : c = 0 := by rw [hb] at hac; nlinarith
            rw [hb, hc_eq, mul_zero, mul_zero]
          · have hab_pos : 0 < a * b := mul_pos ha_pos (lt_of_le_of_ne hb0 (Ne.symm hb))
            have hsq : (z * c) * (a * b) ≤ (a * b) * (a * b) := by
              calc (z * c) * (a * b) = (z * b) * (a * c) := by ring
                _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hzb hac (mul_nonneg ha0 hc0) (sq_nonneg a)
                _ = (a * b) * (a * b) := by ring
            exact le_of_mul_le_mul_right hsq hab_pos
      have hid :
          ((kz + 1) * b + a) ^ 2 - (kz * a + z) * ((kz + 2) * c + b) =
            (kz ^ 2 + 2 * kz) * (b ^ 2 - a * c) + b ^ 2 + (kz + 2) * (a * b - z * c) +
              (a ^ 2 - z * b) := by ring
      have hdiff : 0 ≤ ((kz + 1) * b + a) ^ 2 - (kz * a + z) * ((kz + 2) * c + b) := by
        rw [hid]
        have h1 : 0 ≤ (kz ^ 2 + 2 * kz) * (b ^ 2 - a * c) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hac)
        have h2 : 0 ≤ (kz + 2) * (a * b - z * c) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hzc)
        linarith [sub_nonneg.mpr hzb, sq_nonneg b]
      have hrec1 : ((m + 1).stirlingSecond (j + 1) : ℤ) = kz * a + z := by
        rw [Nat.stirlingSecond_succ_succ]; push_cast [kz, a, z]; ring
      have hrec2 : ((m + 1).stirlingSecond (j + 2) : ℤ) = (kz + 1) * b + a := by
        rw [Nat.stirlingSecond_succ_succ]; push_cast [kz, b, a]; ring
      have hrec3 : ((m + 1).stirlingSecond (j + 3) : ℤ) = (kz + 2) * c + b := by
        rw [Nat.stirlingSecond_succ_succ]; push_cast [kz, c, b]; ring
      have hcast :
          (((m + 1).stirlingSecond (j + 1) * (m + 1).stirlingSecond (j + 3) : ℕ) : ℤ) ≤
            (((m + 1).stirlingSecond (j + 2) ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [hrec1, hrec2, hrec3]; exact sub_nonneg.mp hdiff
      exact_mod_cast hcast

/-- Two-by-two minor nonnegativity for Stirling numbers of the second kind:
$\genfrac{\{}{\}}{0pt}{}{m + 1}{i} \genfrac{\{}{\}}{0pt}{}{m}{i + 1} \le
\genfrac{\{}{\}}{0pt}{}{m}{i} \genfrac{\{}{\}}{0pt}{}{m + 1}{i + 1}$
for all $m, i \in \mathbb{N}$. -/
theorem stirlingSecond_det (m i : ℕ) :
    (m + 1).stirlingSecond i * m.stirlingSecond (i + 1) ≤
      m.stirlingSecond i * (m + 1).stirlingSecond (i + 1) := by
  cases m with
  | zero => simp [Nat.stirlingSecond_zero_succ]
  | succ m =>
    cases i with
    | zero => simp [Nat.stirlingSecond_succ_zero]
    | succ k =>
      have hlc := stirlingSecond_logConcave_right (m + 1) k
      rw [Nat.stirlingSecond_succ_succ (m + 1) k, Nat.stirlingSecond_succ_succ (m + 1) (k + 1)]
      calc ((k + 1) * (m + 1).stirlingSecond (k + 1) + (m + 1).stirlingSecond k) *
            (m + 1).stirlingSecond (k + 2)
          = (k + 1) * (m + 1).stirlingSecond (k + 1) * (m + 1).stirlingSecond (k + 2) +
              (m + 1).stirlingSecond k * (m + 1).stirlingSecond (k + 2) := by ring
        _ ≤ (k + 1) * (m + 1).stirlingSecond (k + 1) * (m + 1).stirlingSecond (k + 2) +
              ((m + 1).stirlingSecond (k + 1)) ^ 2 := Nat.add_le_add_left hlc _
        _ ≤ (m + 1).stirlingSecond (k + 1) *
              ((k + 2) * (m + 1).stirlingSecond (k + 2) + (m + 1).stirlingSecond (k + 1)) := by
              nlinarith

/-- Column-wise log-concavity of Stirling numbers of the second kind:
$\genfrac{\{}{\}}{0pt}{}{m}{i} \genfrac{\{}{\}}{0pt}{}{m + 2}{i} \le
\genfrac{\{}{\}}{0pt}{}{m + 1}{i}^2$ for all $m, i \in \mathbb{N}$. -/
theorem stirlingSecond_logConcave_left (m i : ℕ) :
    m.stirlingSecond i * (m + 2).stirlingSecond i ≤ ((m + 1).stirlingSecond i) ^ 2 := by
  cases i with
  | zero => simp [Nat.stirlingSecond_succ_zero]
  | succ k =>
    have hdet := stirlingSecond_det m k
    rw [Nat.stirlingSecond_succ_succ (m + 1) k]
    calc m.stirlingSecond (k + 1) *
          ((k + 1) * (m + 1).stirlingSecond (k + 1) + (m + 1).stirlingSecond k)
        = (k + 1) * m.stirlingSecond (k + 1) * (m + 1).stirlingSecond (k + 1) +
            (m + 1).stirlingSecond k * m.stirlingSecond (k + 1) := by ring
      _ ≤ (k + 1) * m.stirlingSecond (k + 1) * (m + 1).stirlingSecond (k + 1) +
            m.stirlingSecond k * (m + 1).stirlingSecond (k + 1) := Nat.add_le_add_left hdet _
      _ = ((k + 1) * m.stirlingSecond (k + 1) + m.stirlingSecond k) *
            (m + 1).stirlingSecond (k + 1) := by ring
      _ = ((m + 1).stirlingSecond (k + 1)) ^ 2 := by
            rw [← Nat.stirlingSecond_succ_succ m k, sq]

end StirlingLogConcavity

/-! ### Uniform Saddle-Point Bounds for Stirling Numbers of the Second Kind -/

section SaddleBounds

private noncomputable def saddleWeight (i : ℕ) (r : ℝ) (m : ℕ) : ℝ :=
  ((i.factorial * m.stirlingSecond i : ℕ) : ℝ) / (m.factorial : ℝ) *
    (r ^ m / (Real.exp r - 1) ^ i)

private lemma saddleWeight_nonneg {i : ℕ} {r : ℝ} (hr : 0 < r) (m : ℕ) :
    0 ≤ saddleWeight i r m := by
  have hexp : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  unfold saddleWeight
  positivity

private lemma saddleWeight_pos {i m : ℕ} {r : ℝ} (hi : 1 ≤ i) (him : i ≤ m) (hr : 0 < r) :
    0 < saddleWeight i r m := by
  have hst : 0 < m.stirlingSecond i := stirlingSecond_pos_of_le hi him
  have hexp : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  unfold saddleWeight
  positivity

private lemma saddleWeight_eq_zero_of_lt {i m : ℕ} {r : ℝ} (hm : m < i) :
    saddleWeight i r m = 0 := by
  simp [saddleWeight, Nat.stirlingSecond_eq_zero_of_lt hm]

private lemma exp_sub_one_eq_exp_mul (r : ℝ) :
    Real.exp r - 1 = Real.exp r * (1 - Real.exp (-r)) := by
  rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma hasSum_saddleWeight (i : ℕ) {r : ℝ} (hr : 0 < r) :
    HasSum (saddleWeight i r) 1 := by
  have hbase := Real.hasSum_stirlingSecond_div_factorial i r
  have hexp : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  have hmul := hbase.mul_right ((i.factorial : ℝ) / (Real.exp r - 1) ^ i)
  have hrhs : ((Real.exp r - 1) ^ i / (i.factorial : ℝ)) *
      ((i.factorial : ℝ) / (Real.exp r - 1) ^ i) = 1 := by
    field_simp [hexp.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)]
  rw [hrhs] at hmul
  refine hmul.congr_fun fun m ↦ ?_
  dsimp [saddleWeight]
  push_cast
  ring

private lemma saddleWeight_succ_mul_succ (i : ℕ) (r : ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * saddleWeight (i + 1) r (m + 1) =
      ((i + 1 : ℕ) : ℝ) * r * saddleWeight (i + 1) r m +
        ((i + 1 : ℕ) : ℝ) * r / (Real.exp r - 1) * saddleWeight i r m := by
  dsimp [saddleWeight]
  rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ i, Nat.factorial_succ m, pow_succ',
    pow_succ' (Real.exp r - 1)]
  have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  by_cases hexp : Real.exp r - 1 = 0
  · simp [hexp]
  · push_cast
    field_simp [hmfac, hm1, hexp]

private lemma hasSum_mul_saddleWeight (i : ℕ) {r : ℝ} (hr : 0 < r) :
    HasSum (fun m : ℕ ↦ (m : ℝ) * saddleWeight i r m) ((i : ℝ) * r / (1 - Real.exp (-r))) := by
  cases i with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div]
    refine (hasSum_zero (α := ℝ) (β := ℕ)).congr_fun fun m ↦ ?_
    cases m with
    | zero => simp
    | succ m => simp [saddleWeight, Nat.stirlingSecond_succ_zero]
  | succ i =>
    have h1 := (hasSum_saddleWeight (i + 1) hr).mul_left (((i + 1 : ℕ) : ℝ) * r)
    have h2 := (hasSum_saddleWeight i hr).mul_left
      (((i + 1 : ℕ) : ℝ) * r / (Real.exp r - 1))
    have hsum : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * saddleWeight (i + 1) r (m + 1))
        (((i + 1 : ℕ) : ℝ) * r * 1 + ((i + 1 : ℕ) : ℝ) * r / (Real.exp r - 1) * 1) :=
      (h1.add h2).congr_fun fun m ↦ saddleWeight_succ_mul_succ i r m
    have hlim : ((i + 1 : ℕ) : ℝ) * r * 1 + ((i + 1 : ℕ) : ℝ) * r / (Real.exp r - 1) * 1 =
        ((i + 1 : ℕ) : ℝ) * r / (1 - Real.exp (-r)) := by
      have h1exp_pos : 0 < 1 - Real.exp (-r) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
      rw [exp_sub_one_eq_exp_mul]
      field_simp [h1exp_pos.ne', (Real.exp_pos r).ne']
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      ring
    rw [hlim] at hsum
    rw [← hasSum_nat_add_iff' 1]
    simpa using hsum

private lemma hasSum_sq_sub_mul_saddleWeight {n i : ℕ} {r : ℝ} (hi : 1 ≤ i) (hr : 0 < r)
    (hmean : (i : ℝ) * r / (1 - Real.exp (-r)) = n) :
    HasSum (fun m : ℕ ↦ ((m : ℝ) - n) ^ 2 * saddleWeight i r m)
      ((n : ℝ) * (1 - r / (Real.exp r - 1))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hexp_pos : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  have h1exp_pos : 0 < 1 - Real.exp (-r) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have hm0 := hasSum_saddleWeight (j + 1) hr
  have hm1 := hasSum_mul_saddleWeight (j + 1) hr
  rw [hmean] at hm1
  have hm1_prev := hasSum_mul_saddleWeight j hr
  have hj_mean : (j : ℝ) * r / (1 - Real.exp (-r)) = (n : ℝ) - (n : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    have hi_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc (j : ℝ) * r / (1 - Real.exp (-r))
        = (((j + 1 : ℕ) : ℝ) - 1) * (r / (1 - Real.exp (-r))) := by push_cast; ring
      _ = (((j + 1 : ℕ) : ℝ) - 1) * ((n : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
            congr 1
            rw [← hmean]
            field_simp [hi_ne, h1exp_pos.ne']
      _ = (n : ℝ) - (n : ℝ) / ((j + 1 : ℕ) : ℝ) := by field_simp [hi_ne]
  have hm1_shift :
      HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * saddleWeight (j + 1) r (m + 1)) n := by
    simpa using
      (hasSum_nat_add_iff' 1 (f := fun m : ℕ ↦ (m : ℝ) * saddleWeight (j + 1) r m)).mpr hm1
  have hm1_prev_shift : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * saddleWeight j r (m + 1))
      ((n : ℝ) - (n : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
    rw [← hj_mean]
    simpa using
      (hasSum_nat_add_iff' 1 (f := fun m : ℕ ↦ (m : ℝ) * saddleWeight j r m)).mpr hm1_prev
  have hfac2_shift : HasSum (fun m : ℕ ↦
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * saddleWeight (j + 1) r (m + 2))
      ((n : ℝ) ^ 2 - (n : ℝ) * r / (Real.exp r - 1)) := by
    have hsum := (hm1_shift.mul_left (((j + 1 : ℕ) : ℝ) * r)).add
      (hm1_prev_shift.mul_left (((j + 1 : ℕ) : ℝ) * r / (Real.exp r - 1)))
    have hrhs : ((j + 1 : ℕ) : ℝ) * r * (n : ℝ) +
        ((j + 1 : ℕ) : ℝ) * r / (Real.exp r - 1) * ((n : ℝ) - (n : ℝ) / ((j + 1 : ℕ) : ℝ)) =
        (n : ℝ) ^ 2 - (n : ℝ) * r / (Real.exp r - 1) := by
      have hi_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hir : ((j + 1 : ℕ) : ℝ) * r = (n : ℝ) * (1 - Real.exp (-r)) :=
        (div_eq_iff h1exp_pos.ne').mp hmean
      have hratio : ((j + 1 : ℕ) : ℝ) * r * (1 + 1 / (Real.exp r - 1)) = (n : ℝ) := by
        rw [hir, exp_sub_one_eq_exp_mul]
        field_simp [h1exp_pos.ne', (Real.exp_pos r).ne']
        rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        ring
      calc ((j + 1 : ℕ) : ℝ) * r * (n : ℝ) +
            ((j + 1 : ℕ) : ℝ) * r / (Real.exp r - 1) *
              ((n : ℝ) - (n : ℝ) / ((j + 1 : ℕ) : ℝ))
          = ((j + 1 : ℕ) : ℝ) * r * (1 + 1 / (Real.exp r - 1)) * (n : ℝ) -
              (n : ℝ) * r / (Real.exp r - 1) := by field_simp [hi_ne, hexp_pos.ne']; ring
        _ = (n : ℝ) ^ 2 - (n : ℝ) * r / (Real.exp r - 1) := by rw [hratio]; ring
    rw [hrhs] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    calc ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * saddleWeight (j + 1) r (m + 2)
        = ((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) * saddleWeight (j + 1) r (m + 2)) := by ring
      _ = ((m + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * r * saddleWeight (j + 1) r (m + 1) +
            ((j + 1 : ℕ) : ℝ) * r / (Real.exp r - 1) * saddleWeight j r (m + 1)) := by
            rw [saddleWeight_succ_mul_succ j r (m + 1)]
      _ = ((j + 1 : ℕ) : ℝ) * r * (((m + 1 : ℕ) : ℝ) * saddleWeight (j + 1) r (m + 1)) +
            ((j + 1 : ℕ) : ℝ) * r / (Real.exp r - 1) *
              (((m + 1 : ℕ) : ℝ) * saddleWeight j r (m + 1)) := by ring
  have hfac2 : HasSum (fun m : ℕ ↦ (m : ℝ) * ((m : ℝ) - 1) * saddleWeight (j + 1) r m)
      ((n : ℝ) ^ 2 - (n : ℝ) * r / (Real.exp r - 1)) := by
    rw [← hasSum_nat_add_iff' 2]
    have hzero : (∑ m ∈ Finset.range 2,
        (m : ℝ) * ((m : ℝ) - 1) * saddleWeight (j + 1) r m) = 0 := by
      simp [Finset.sum_range_succ]
    rw [hzero, sub_zero]
    refine hfac2_shift.congr_fun fun m ↦ ?_
    push_cast
    ring
  have hcomb := (hfac2.sub (hm1.mul_left (2 * (n : ℝ) - 1))).add (hm0.mul_left ((n : ℝ) ^ 2))
  have hlim : (n : ℝ) ^ 2 - (n : ℝ) * r / (Real.exp r - 1) - (2 * (n : ℝ) - 1) * (n : ℝ) +
      (n : ℝ) ^ 2 * 1 = (n : ℝ) * (1 - r / (Real.exp r - 1)) := by
    ring
  rw [hlim] at hcomb
  refine hcomb.congr_fun fun m ↦ ?_
  ring

private lemma saddleWeight_logConcave (i : ℕ) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    saddleWeight i r m * saddleWeight i r (m + 2) ≤ saddleWeight i r (m + 1) ^ 2 := by
  have hexp : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  have hstir : (m.stirlingSecond i : ℝ) * ((m + 2).stirlingSecond i : ℝ) ≤
      ((m + 1).stirlingSecond i : ℝ) ^ 2 := by
    exact_mod_cast stirlingSecond_logConcave_left m i
  have hfac : (1 : ℝ) / (m.factorial : ℝ) * (1 / ((m + 2).factorial : ℝ)) ≤
      (1 / ((m + 1).factorial : ℝ)) ^ 2 := by
    have hm0 : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hle : ((m + 1).factorial : ℝ) ^ 2 ≤
        (m.factorial : ℝ) * ((m + 2).factorial : ℝ) := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      push_cast
      nlinarith [sq_nonneg (m.factorial : ℝ)]
    rw [one_div_mul_one_div, sq, one_div_mul_one_div, ← sq]
    exact one_div_le_one_div_of_le (by positivity) hle
  have hmain : ((i.factorial : ℝ) / (Real.exp r - 1) ^ i) ^ 2 *
      (((m.stirlingSecond i : ℝ) * ((m + 2).stirlingSecond i : ℝ)) *
        ((1 / (m.factorial : ℝ)) * (1 / ((m + 2).factorial : ℝ))) * r ^ (2 * m + 2)) ≤
      ((i.factorial : ℝ) / (Real.exp r - 1) ^ i) ^ 2 *
        (((m + 1).stirlingSecond i : ℝ) ^ 2 * (1 / ((m + 1).factorial : ℝ)) ^ 2 *
          r ^ (2 * m + 2)) := by
    gcongr
  have hpow : r ^ m * r ^ (m + 2) = r ^ (2 * m + 2) := by rw [← pow_add]; congr 1; omega
  have hpow_sq : (r ^ (m + 1)) ^ 2 = r ^ (2 * m + 2) := by rw [← pow_mul]; congr 1; omega
  calc saddleWeight i r m * saddleWeight i r (m + 2)
      = ((i.factorial : ℝ) / (Real.exp r - 1) ^ i) ^ 2 *
          (((m.stirlingSecond i : ℝ) * ((m + 2).stirlingSecond i : ℝ)) *
            ((1 / (m.factorial : ℝ)) * (1 / ((m + 2).factorial : ℝ))) * r ^ (2 * m + 2)) := by
          dsimp [saddleWeight]; rw [← hpow]; push_cast; ring
    _ ≤ ((i.factorial : ℝ) / (Real.exp r - 1) ^ i) ^ 2 *
          (((m + 1).stirlingSecond i : ℝ) ^ 2 * (1 / ((m + 1).factorial : ℝ)) ^ 2 *
            r ^ (2 * m + 2)) := hmain
    _ = saddleWeight i r (m + 1) ^ 2 := by
          dsimp [saddleWeight]; rw [← hpow_sq]; push_cast; ring

private lemma saddleWeight_antitone_from {i k : ℕ} {r : ℝ} (hi : 1 ≤ i) (hik : i ≤ k)
    (hr : 0 < r) (hstep : saddleWeight i r (k + 1) ≤ saddleWeight i r k) :
    ∀ d : ℕ, saddleWeight i r (k + d + 1) ≤ saddleWeight i r (k + d) := by
  intro d
  induction d with
  | zero => simpa using hstep
  | succ d ih =>
    have hk_pos : 0 < saddleWeight i r (k + d) := saddleWeight_pos hi (by omega) hr
    have hlc := saddleWeight_logConcave i hr (k + d)
    have hmul : saddleWeight i r (k + d) * saddleWeight i r (k + d + 2) ≤
        saddleWeight i r (k + d + 1) * saddleWeight i r (k + d) := by
      calc saddleWeight i r (k + d) * saddleWeight i r (k + d + 2)
          ≤ saddleWeight i r (k + d + 1) ^ 2 := hlc
        _ = saddleWeight i r (k + d + 1) * saddleWeight i r (k + d + 1) := sq _
        _ ≤ saddleWeight i r (k + d + 1) * saddleWeight i r (k + d) :=
            mul_le_mul_of_nonneg_left ih (saddleWeight_nonneg hr _)
    rw [show k + (d + 1) + 1 = k + d + 2 by omega, show k + (d + 1) = k + d + 1 by omega]
    rw [mul_comm] at hmul
    exact le_of_mul_le_mul_right hmul hk_pos

private lemma saddleWeight_unimodal {i : ℕ} {r : ℝ} (hi : 1 ≤ i) (hr : 0 < r) :
    ∃ M : ℕ,
      (∀ a b, a ≤ b → b ≤ M → saddleWeight i r a ≤ saddleWeight i r b) ∧
      (∀ a b, M ≤ a → a ≤ b → saddleWeight i r b ≤ saddleWeight i r a) := by
  have htend : Tendsto (saddleWeight i r) atTop (𝓝 0) :=
    (hasSum_saddleWeight i hr).summable.tendsto_atTop_zero
  have hpi : 0 < saddleWeight i r i := saddleWeight_pos hi le_rfl hr
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hpi))
  let N := max i N0
  have hiN : i ≤ N := le_max_left i N0
  obtain ⟨M, hM_mem, hM_max⟩ :=
    Finset.exists_max_image (Finset.Icc i N) (saddleWeight i r) ⟨i, Finset.left_mem_Icc.mpr hiN⟩
  have hM_ge : i ≤ M := (Finset.mem_Icc.mp hM_mem).1
  have hM_global : ∀ m : ℕ, saddleWeight i r m ≤ saddleWeight i r M := by
    intro m
    by_cases hmi : m < i
    · rw [saddleWeight_eq_zero_of_lt hmi]
      exact saddleWeight_nonneg hr M
    · by_cases hmN : m ≤ N
      · exact hM_max m (Finset.mem_Icc.mpr ⟨by omega, hmN⟩)
      · have hmN0 : N0 ≤ m := le_trans (le_max_right i N0) (by omega)
        exact (hN0 m hmN0).le.trans (hM_max i (Finset.left_mem_Icc.mpr hiN))
  have hanti : ∀ a b, M ≤ a → a ≤ b → saddleWeight i r b ≤ saddleWeight i r a := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le ha
      have ha1 := saddleWeight_antitone_from hi hM_ge hr (hM_global (M + 1)) (e + d)
      rw [show M + (e + d) = a + d by omega] at ha1
      exact ha1.trans ih
  have hmono : ∀ a b, a ≤ b → b ≤ M → saddleWeight i r a ≤ saddleWeight i r b := by
    intro a b hab hbM
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    have hstep : ∀ d : ℕ, a + d ≤ M → saddleWeight i r a ≤ saddleWeight i r (a + d) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hle
        refine (ih (by omega)).trans ?_
        by_cases hai : a + d < i
        · rw [saddleWeight_eq_zero_of_lt hai]; exact saddleWeight_nonneg hr _
        · by_contra hgt; push Not at hgt
          rw [← add_assoc] at hgt
          have hanti_a := saddleWeight_antitone_from hi (by omega) hr hgt.le
          have hdrop : ∀ e : ℕ,
              saddleWeight i r (a + d + e + 1) ≤ saddleWeight i r (a + d + 1) := by
            intro e
            induction e with
            | zero => exact le_rfl
            | succ e ihe => exact (hanti_a (e + 1)).trans ihe
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (by omega : a + d + 1 ≤ M)
          have hM_le : saddleWeight i r M ≤ saddleWeight i r (a + d + 1) := by
            rw [show M = a + d + e + 1 by omega]; exact hdrop e
          linarith [hM_global (a + d)]
    exact hstep d hbM
  exact ⟨M, hmono, hanti⟩

private lemma sq_tsum_sub_mul_le_tsum_sq_mul {p : ℕ → ℝ} {P : ℕ → Prop} [DecidablePred P]
    {n : ℕ} (hp : ∀ m, 0 ≤ p m)
    (hp_var : Summable (fun m : ℕ ↦ ((m : ℝ) - n) ^ 2 * p m))
    (hp_lin : Summable (fun m : ℕ ↦ if P m then ((m : ℝ) - n) * p m else 0))
    (hp_P : Summable (fun m : ℕ ↦ if P m then p m else 0)) :
    (∑' m : ℕ, if P m then ((m : ℝ) - n) * p m else 0) ^ 2 ≤
      (∑' m : ℕ, ((m : ℝ) - n) ^ 2 * p m) * (∑' m : ℕ, if P m then p m else 0) := by
  have hfin : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, if P m then ((m : ℝ) - n) * p m else 0) ^ 2 ≤
        (∑' m : ℕ, ((m : ℝ) - n) ^ 2 * p m) * (∑' m : ℕ, if P m then p m else 0) := by
    intro N
    let f : ℕ → ℝ := fun m ↦ if P m then ((m : ℝ) - n) * Real.sqrt (p m) else 0
    let g : ℕ → ℝ := fun m ↦ if P m then Real.sqrt (p m) else 0
    have hfg : ∀ m : ℕ, f m * g m = if P m then ((m : ℝ) - n) * p m else 0 := fun m ↦ by
      by_cases hm : P m <;> simp [f, g, hm, mul_assoc, Real.mul_self_sqrt (hp m)]
    have hf2 : ∀ m : ℕ, f m ^ 2 ≤ ((m : ℝ) - n) ^ 2 * p m := fun m ↦ by
      by_cases hm : P m
      · simp only [f, hm, ↓reduceIte, mul_pow, Real.sq_sqrt (hp m), le_refl]
      · simp only [f, hm, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (sq_nonneg _) (hp m)
    have hg2 : ∀ m : ℕ, g m ^ 2 = if P m then p m else 0 := fun m ↦ by
      by_cases hm : P m <;> simp [g, hm, Real.sq_sqrt (hp m)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g
    simp_rw [hfg, hg2] at hcs
    have hs1 : ∑ m ∈ Finset.range N, f m ^ 2 ≤ ∑' m : ℕ, ((m : ℝ) - n) ^ 2 * p m :=
      (Finset.sum_le_sum fun m _ ↦ hf2 m).trans
        (hp_var.sum_le_tsum (Finset.range N) fun m _ ↦ mul_nonneg (sq_nonneg _) (hp m))
    have hs2 : ∑ m ∈ Finset.range N, (if P m then p m else 0) ≤
        ∑' m : ℕ, (if P m then p m else 0) :=
      hp_P.sum_le_tsum (Finset.range N) fun m _ ↦ by split_ifs <;> [exact hp m; exact le_rfl]
    have hvar_nonneg : 0 ≤ ∑' m : ℕ, ((m : ℝ) - n) ^ 2 * p m :=
      tsum_nonneg fun m ↦ mul_nonneg (sq_nonneg _) (hp m)
    have hs2_nonneg : 0 ≤ ∑ m ∈ Finset.range N, (if P m then p m else 0) :=
      Finset.sum_nonneg fun m _ ↦ by split_ifs <;> [exact hp m; exact le_rfl]
    exact hcs.trans (mul_le_mul hs1 hs2 hs2_nonneg hvar_nonneg)
  exact le_of_tendsto ((hp_lin.hasSum.tendsto_sum_nat).pow 2) (Eventually.of_forall hfin)

private lemma one_div_add_two_le_of_sq_sub_le {n q : ℝ} (hn : 0 ≤ n)
    (hq : (1 - q) ^ 2 ≤ n * q) : 1 / (n + 2) ≤ q := by
  by_contra hlt; push Not at hlt
  have hy : (n + 2) * q < 1 := by rw [mul_comm]; exact (lt_div_iff₀ (by linarith)).mp hlt
  have hsq : (n + 1) ^ 2 < ((n + 2) - (n + 2) * q) ^ 2 := by nlinarith
  have hcomb : ((n + 2) - (n + 2) * q) ^ 2 ≤ n * (n + 2) * ((n + 2) * q) := by
    have h1 : (n + 2) ^ 2 * (1 - q) ^ 2 = ((n + 2) - (n + 2) * q) ^ 2 := by ring
    have h2 : (n + 2) ^ 2 * (n * q) = n * (n + 2) * ((n + 2) * q) := by ring
    rw [← h1, ← h2]
    exact mul_le_mul_of_nonneg_left hq (sq_nonneg (n + 2))
  nlinarith

private lemma tsum_half_ge_one_div_add_two {p : ℕ → ℝ} {n : ℕ}
    (hp : ∀ m, 0 ≤ p m) (hp_sum : HasSum p 1)
    (hp_mean : HasSum (fun m : ℕ ↦ (m : ℝ) * p m) (n : ℝ))
    (hp_var_sum : Summable (fun m : ℕ ↦ ((m : ℝ) - n) ^ 2 * p m))
    (hp_var_le : ∑' m : ℕ, ((m : ℝ) - n) ^ 2 * p m ≤ (n : ℝ))
    {P : ℕ → Prop} [DecidablePred P]
    (hQ_sign : (∀ m, ¬ P m → m ≤ n) ∨ (∀ m, ¬ P m → n ≤ m))
    (hQ_dist : ∀ m, ¬ P m → 1 ≤ |(m : ℝ) - n|) :
    1 / ((n : ℝ) + 2) ≤ ∑' m : ℕ, if P m then p m else 0 := by
  have hp_summable : Summable p := hp_sum.summable
  have hs_sub : ∀ (Q : ℕ → Prop) [DecidablePred Q],
      Summable (fun m : ℕ ↦ if Q m then p m else 0) := fun Q _ ↦
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact hp m; exact le_rfl])
      (fun m ↦ by split_ifs <;> [exact le_rfl; exact hp m]) hp_summable
  have hs_P := hs_sub P
  have hs_Q := hs_sub (fun m ↦ ¬ P m)
  have hlin_sub : ∀ (Q : ℕ → Prop) [DecidablePred Q],
      Summable (fun m : ℕ ↦ if Q m then ((m : ℝ) - n) * p m else 0) := by
    intro Q _
    refine Summable.of_norm_bounded (hp_mean.summable.add (hp_summable.mul_left (n : ℝ))) fun m ↦ ?_
    by_cases hm : Q m
    · simp only [hm, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp m)]
      have habs : |(m : ℝ) - n| ≤ (m : ℝ) + n := (abs_sub (m : ℝ) (n : ℝ)).trans (by
        rw [abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (Nat.cast_nonneg n)])
      calc |(m : ℝ) - n| * p m ≤ ((m : ℝ) + n) * p m := mul_le_mul_of_nonneg_right habs (hp m)
        _ = (m : ℝ) * p m + (n : ℝ) * p m := by ring
    · simp only [hm, ↓reduceIte, norm_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg m) (hp m))
        (mul_nonneg (Nat.cast_nonneg n) (hp m))
  have hlin_P := hlin_sub P
  have hlin_Q := hlin_sub (fun m ↦ ¬ P m)
  let q : ℝ := ∑' m : ℕ, if P m then p m else 0
  have h1q : 1 - q = ∑' m : ℕ, if ¬ P m then p m else 0 := by
    have hsp : p = fun m ↦ (if P m then p m else 0) + (if ¬ P m then p m else 0) := by
      ext m; by_cases hm : P m <;> simp [hm]
    have hsum1 : (1 : ℝ) = q + ∑' m : ℕ, if ¬ P m then p m else 0 := by
      rw [← hp_sum.tsum_eq]
      nth_rw 1 [hsp]
      exact hs_P.tsum_add hs_Q
    linarith
  have h1q_nonneg : 0 ≤ 1 - q := by
    rw [h1q]
    exact tsum_nonneg fun m ↦ by by_cases hm : P m <;> simp [hm, hp m]
  have hzero_sum : ∑' m : ℕ, ((m : ℝ) - n) * p m = 0 := by
    have hsub : (fun m : ℕ ↦ ((m : ℝ) - n) * p m) =
        fun m : ℕ ↦ (m : ℝ) * p m - (n : ℝ) * p m := by ext m; ring
    rw [hsub, hp_mean.summable.tsum_sub (hp_summable.mul_left (n : ℝ)), hp_mean.tsum_eq,
      tsum_mul_left, hp_sum.tsum_eq, mul_one, sub_self]
  have hbal :
      ∑' m : ℕ, (if P m then ((m : ℝ) - n) * p m else 0) +
        ∑' m : ℕ, (if ¬ P m then ((m : ℝ) - n) * p m else 0) = 0 := by
    have hsp : (fun m : ℕ ↦ ((m : ℝ) - n) * p m) =
        fun m : ℕ ↦ (if P m then ((m : ℝ) - n) * p m else 0) +
          (if ¬ P m then ((m : ℝ) - n) * p m else 0) := by
      ext m; by_cases hm : P m <;> simp [hm]
    rw [← hlin_P.tsum_add hlin_Q, ← hsp, hzero_sum]
  have h1q_abs : 1 - q ≤ |∑' m : ℕ, if P m then ((m : ℝ) - n) * p m else 0| := by
    have hneg_abs : |∑' m : ℕ, if P m then ((m : ℝ) - n) * p m else 0| =
        |∑' m : ℕ, if ¬ P m then ((m : ℝ) - n) * p m else 0| := by
      have heq : ∑' m : ℕ, (if P m then ((m : ℝ) - n) * p m else 0) =
          -(∑' m : ℕ, if ¬ P m then ((m : ℝ) - n) * p m else 0) := by linarith
      rw [heq, abs_neg]
    rw [hneg_abs, h1q]
    rcases hQ_sign with hle | hge
    · have hle_sum : ∑' m : ℕ, (if ¬ P m then p m else 0) ≤
          -(∑' m : ℕ, if ¬ P m then ((m : ℝ) - n) * p m else 0) := by
        rw [← tsum_neg]
        refine hs_Q.tsum_le_tsum (fun m ↦ ?_) hlin_Q.neg
        by_cases hm : P m
        · simp [hm]
        · have hmn : (m : ℝ) ≤ n := by exact_mod_cast hle m hm
          have hd : 1 ≤ |(m : ℝ) - n| := hQ_dist m hm
          have hd' : 1 ≤ (n : ℝ) - m := by
            rw [abs_of_nonpos (sub_nonpos.mpr hmn)] at hd
            linarith
          simp only [hm]
          calc p m = 1 * p m := (one_mul _).symm
            _ ≤ ((n : ℝ) - m) * p m := mul_le_mul_of_nonneg_right hd' (hp m)
            _ = -(((m : ℝ) - n) * p m) := by ring
      exact hle_sum.trans (neg_le_abs _)
    · have hle_sum : ∑' m : ℕ, (if ¬ P m then p m else 0) ≤
          ∑' m : ℕ, if ¬ P m then ((m : ℝ) - n) * p m else 0 := by
        refine hs_Q.tsum_le_tsum (fun m ↦ ?_) hlin_Q
        by_cases hm : P m
        · simp [hm]
        · have hnm : (n : ℝ) ≤ m := by exact_mod_cast hge m hm
          have hd : 1 ≤ |(m : ℝ) - n| := hQ_dist m hm
          rw [abs_of_nonneg (sub_nonneg.mpr hnm)] at hd
          simp only [hm]
          simpa using mul_le_mul_of_nonneg_right hd (hp m)
      exact hle_sum.trans (le_abs_self _)
  have hcs := sq_tsum_sub_mul_le_tsum_sq_mul hp hp_var_sum hlin_P hs_P
  have hsq : (1 - q) ^ 2 ≤ (n : ℝ) * q := by
    have h1 : (1 - q) ^ 2 ≤ |∑' m : ℕ, if P m then ((m : ℝ) - n) * p m else 0| ^ 2 :=
      pow_le_pow_left₀ h1q_nonneg h1q_abs 2
    rw [sq_abs] at h1
    have hq_nonneg : 0 ≤ q := tsum_nonneg fun m ↦ by split_ifs <;> [exact hp m; exact le_rfl]
    exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_right hp_var_le hq_nonneg))
  exact one_div_add_two_le_of_sq_sub_le (Nat.cast_nonneg n) hsq

private lemma tsum_tail_le_half {p : ℕ → ℝ} {P : ℕ → Prop} [DecidablePred P] {n : ℕ}
    (hp : ∀ m, 0 ≤ p m) (hp_sum : Summable p)
    (hp_var : Summable (fun m : ℕ ↦ ((m : ℝ) - n) ^ 2 * p m))
    (hp_var_le : ∑' m : ℕ, ((m : ℝ) - n) ^ 2 * p m ≤ (n : ℝ))
    (hdist : ∀ m, P m → (2 * ((n : ℝ) + 2)) ^ 2 ≤ ((m : ℝ) - n) ^ 2) :
    ∑' m : ℕ, (if P m then p m else 0) ≤ 1 / (2 * ((n : ℝ) + 2)) := by
  let K : ℝ := 2 * ((n : ℝ) + 2)
  have hK_pos : 0 < K := by positivity
  have hs_P : Summable (fun m : ℕ ↦ if P m then p m else 0) :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact hp m; exact le_rfl])
      (fun m ↦ by split_ifs <;> [exact le_rfl; exact hp m]) hp_sum
  have hle_div : ∑' m : ℕ, (if P m then p m else 0) ≤
      (∑' m : ℕ, ((m : ℝ) - n) ^ 2 * p m) / K ^ 2 := by
    rw [le_div_iff₀ (pow_pos hK_pos 2), mul_comm, ← tsum_mul_left]
    refine (hs_P.mul_left (K ^ 2)).tsum_le_tsum (fun m ↦ ?_) hp_var
    by_cases hm : P m
    · simp only [hm, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (hdist m hm) (hp m)
    · simp only [hm, ↓reduceIte, mul_zero]
      exact mul_nonneg (sq_nonneg _) (hp m)
  have hdiv_le : (n : ℝ) / K ^ 2 ≤ 1 / K := by
    have hden : 0 < K ^ 2 := pow_pos hK_pos 2
    rw [div_le_div_iff₀ hden hK_pos]
    dsimp [K]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact hle_div.trans ((div_le_div_of_nonneg_right hp_var_le (pow_pos hK_pos 2).le).trans hdiv_le)

private lemma window_sum_split {p : ℕ → ℝ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (s : Finset ℕ) (hp : ∀ m, 0 ≤ p m) (hp_sum : Summable p)
    (hpart : ∀ m, P m ↔ m ∈ s ∨ Q m) (hdisj : ∀ m, m ∈ s → ¬ Q m) :
    (∑' m : ℕ, if P m then p m else 0) =
      (∑ m ∈ s, p m) + ∑' m : ℕ, if Q m then p m else 0 := by
  have hs_Q : Summable (fun m : ℕ ↦ if Q m then p m else 0) :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact hp m; exact le_rfl])
      (fun m ↦ by split_ifs <;> [exact le_rfl; exact hp m]) hp_sum
  have hs_fin : Summable (fun m : ℕ ↦ if m ∈ s then p m else 0) :=
    summable_of_ne_finset_zero (s := s) fun _ hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm
  have hfin : ∑ m ∈ s, p m = ∑' m : ℕ, if m ∈ s then p m else 0 := by
    rw [tsum_eq_sum (s := s)]
    · exact Finset.sum_congr rfl fun m hm ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hm h).symm
    · exact fun _ hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm
  have heq : (fun m : ℕ ↦ if P m then p m else 0) =
      fun m ↦ (if m ∈ s then p m else 0) + (if Q m then p m else 0) := by
    ext m
    by_cases hms : m ∈ s
    · have hPm : P m := (hpart m).mpr (Or.inl hms)
      simp [hms, hPm, hdisj m hms]
    · by_cases hQm : Q m
      · have hPm : P m := (hpart m).mpr (Or.inr hQm)
        simp [hms, hQm, hPm]
      · have hPm : ¬ P m := by rw [hpart m]; tauto
        simp [hms, hQm, hPm]
  rw [hfin, heq]
  exact hs_fin.tsum_add hs_Q

/-- Unconditional explicit two-sided saddle-point bounds for Stirling numbers of the second kind:
for all $n \ge 1$ and $1 \le i \le n$,
$$
  \frac{1}{2(n + 2)(2n + 5)} \le
  \frac{i! \genfrac{\{}{\}}{0pt}{}{n}{i}}{n! e^{n f(i / n)}} \le 1.
$$ -/
theorem stirlingSecond_saddle_bounds {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (1 : ℝ) / (2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 5)) ≤
      ((i.factorial * n.stirlingSecond i : ℕ) : ℝ) /
        ((n.factorial : ℝ) * Real.exp ((n : ℝ) * saddleF ((i : ℝ) / n))) ∧
    ((i.factorial * n.stirlingSecond i : ℕ) : ℝ) /
        ((n.factorial : ℝ) * Real.exp ((n : ℝ) * saddleF ((i : ℝ) / n))) ≤ 1 := by
  classical
  rcases eq_or_lt_of_le hin with rfl | hin_lt
  · have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hratio : ((i.factorial * i.stirlingSecond i : ℕ) : ℝ) /
        ((i.factorial : ℝ) * Real.exp ((i : ℝ) * saddleF ((i : ℝ) / i))) = 1 := by
      rw [Nat.stirlingSecond_self, mul_one, div_self hi_ne, saddleF_one, mul_zero,
        Real.exp_zero, mul_one, div_self hfac_ne]
    rw [hratio]
    refine ⟨?_, le_rfl⟩
    rw [div_le_one (by positivity)]
    have hi_nonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hα0 : 0 < (i : ℝ) / n := div_pos (by positivity) hn_pos
    have hα1 : (i : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hin_lt)
    let r : ℝ := saddleR ((i : ℝ) / n)
    have hr_pos : 0 < r := saddleR_pos hα0 hα1
    have hr_spec : (1 - Real.exp (-r)) / r = (i : ℝ) / n := saddleR_spec hα0 hα1
    have hexp_sub : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr_pos)
    have hexp_f : Real.exp ((n : ℝ) * saddleF ((i : ℝ) / n)) =
        (Real.exp r - 1) ^ i / r ^ n := by
      rw [saddleF_eq_of_mem_Ioo ⟨hα0, hα1⟩, mul_sub, ← mul_assoc,
        mul_div_cancel₀ _ hn_pos.ne', Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log hexp_sub, Real.exp_log hr_pos]
    have hratio_eq : ((i.factorial * n.stirlingSecond i : ℕ) : ℝ) /
        ((n.factorial : ℝ) * Real.exp ((n : ℝ) * saddleF ((i : ℝ) / n))) =
        saddleWeight i r n := by
      rw [hexp_f, saddleWeight]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), hexp_sub.ne', hr_pos.ne']
    rw [hratio_eq]
    have hp_nonneg : ∀ m, 0 ≤ saddleWeight i r m := saddleWeight_nonneg hr_pos
    have hp_sum : HasSum (saddleWeight i r) 1 := hasSum_saddleWeight i hr_pos
    have hp_summable : Summable (saddleWeight i r) := hp_sum.summable
    have hmean_eq : (i : ℝ) * r / (1 - Real.exp (-r)) = n := by
      have h1exp : 0 < 1 - Real.exp (-r) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr_pos))
      have hir : (i : ℝ) * r = (n : ℝ) * (1 - Real.exp (-r)) := by
        have h1 : 1 - Real.exp (-r) = ((i : ℝ) / n) * r := (div_eq_iff hr_pos.ne').mp hr_spec
        rw [h1]
        field_simp [hn_pos.ne']
      rw [hir, mul_div_cancel_right₀ _ h1exp.ne']
    have hp_mean : HasSum (fun m : ℕ ↦ (m : ℝ) * saddleWeight i r m) (n : ℝ) := by
      simpa [hmean_eq] using hasSum_mul_saddleWeight i hr_pos
    have hp_var : HasSum (fun m : ℕ ↦ ((m : ℝ) - n) ^ 2 * saddleWeight i r m)
        ((n : ℝ) * (1 - r / (Real.exp r - 1))) :=
      hasSum_sq_sub_mul_saddleWeight hi1 hr_pos hmean_eq
    have hvar_le : ∑' m : ℕ, ((m : ℝ) - n) ^ 2 * saddleWeight i r m ≤ (n : ℝ) := by
      rw [hp_var.tsum_eq]
      exact mul_le_of_le_one_right hn_pos.le (by linarith [div_nonneg hr_pos.le hexp_sub.le])
    refine ⟨?_, ?_⟩
    swap
    · calc saddleWeight i r n
          ≤ ∑' m : ℕ, saddleWeight i r m := hp_summable.le_tsum n fun m _ ↦ hp_nonneg m
        _ = 1 := hp_sum.tsum_eq
    have hq_lb : 1 / ((n : ℝ) + 2) ≤ ∑' m : ℕ, if n ≤ m then saddleWeight i r m else 0 := by
      refine tsum_half_ge_one_div_add_two hp_nonneg hp_sum hp_mean hp_var.summable hvar_le
        (Or.inl fun m hm ↦ by omega) fun m hm ↦ ?_
      have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : m + 1 ≤ n)
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hq_le_lb :
        1 / ((n : ℝ) + 2) ≤ ∑' m : ℕ, if m ≤ n then saddleWeight i r m else 0 := by
      refine tsum_half_ge_one_div_add_two hp_nonneg hp_sum hp_mean hp_var.summable hvar_le
        (Or.inr fun m hm ↦ by omega) fun m hm ↦ ?_
      have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : n + 1 ≤ m)
      rw [abs_of_nonneg (by linarith)]
      linarith
    let K : ℕ := 2 * (n + 2)
    have hK_real : (K : ℝ) = 2 * ((n : ℝ) + 2) := by dsimp [K]; push_cast; ring
    have htail_upper :
        ∑' m : ℕ, (if n + K < m then saddleWeight i r m else 0) ≤ 1 / (2 * ((n : ℝ) + 2)) :=
      tsum_tail_le_half hp_nonneg hp_summable hp_var.summable hvar_le fun m hm ↦ by
        have : (n : ℝ) + K ≤ m := by exact_mod_cast (by omega : n + K ≤ m)
        rw [← hK_real]; nlinarith
    have htail_lower :
        ∑' m : ℕ, (if m + K < n then saddleWeight i r m else 0) ≤ 1 / (2 * ((n : ℝ) + 2)) :=
      tsum_tail_le_half hp_nonneg hp_summable hp_var.summable hvar_le fun m hm ↦ by
        have : (m : ℝ) + K ≤ n := by exact_mod_cast (by omega : m + K ≤ n)
        rw [← hK_real]; nlinarith
    obtain ⟨M, hmono, hanti⟩ := saddleWeight_unimodal hi1 hr_pos
    have hlen_real : (2 * (n : ℝ) + 5) = ((K + 1 : ℕ) : ℝ) := by dsimp [K]; push_cast; ring
    have hwin_pos : (0 : ℝ) < 2 * (n : ℝ) + 5 := by positivity
    have hhalf_eq : (1 : ℝ) / ((n : ℝ) + 2) - 1 / (2 * ((n : ℝ) + 2)) =
        1 / (2 * ((n : ℝ) + 2)) := by
      field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)]
      ring
    have hwin_mul : 1 / (2 * ((n : ℝ) + 2)) ≤ (2 * (n : ℝ) + 5) * saddleWeight i r n := by
      rcases le_or_gt M n with hMn | hnM
      · have hsplit := window_sum_split (p := saddleWeight i r)
            (P := fun m ↦ n ≤ m) (Q := fun m ↦ n + K < m) (Finset.Icc n (n + K))
            hp_nonneg hp_summable
            (fun m ↦ by simp only [Finset.mem_Icc]; omega)
            (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; omega)
        have hcard : ((Finset.Icc n (n + K)).card : ℝ) = 2 * (n : ℝ) + 5 := by
          rw [Nat.card_Icc, show n + K + 1 - n = K + 1 by omega, hlen_real]
        calc 1 / (2 * ((n : ℝ) + 2))
            ≤ ∑ m ∈ Finset.Icc n (n + K), saddleWeight i r m := by linarith
          _ ≤ ∑ _m ∈ Finset.Icc n (n + K), saddleWeight i r n :=
              Finset.sum_le_sum fun m hm ↦ hanti n m hMn (Finset.mem_Icc.mp hm).1
          _ = (2 * (n : ℝ) + 5) * saddleWeight i r n := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
      · have hsplit := window_sum_split (p := saddleWeight i r)
            (P := fun m ↦ m ≤ n) (Q := fun m ↦ m + K < n) (Finset.Icc (n - K) n)
            hp_nonneg hp_summable
            (fun m ↦ by simp only [Finset.mem_Icc]; omega)
            (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; omega)
        have hcard_le : ((Finset.Icc (n - K) n).card : ℝ) ≤ 2 * (n : ℝ) + 5 := by
          rw [hlen_real]
          exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (n - K) n).card ≤ K + 1)
        calc 1 / (2 * ((n : ℝ) + 2))
            ≤ ∑ m ∈ Finset.Icc (n - K) n, saddleWeight i r m := by linarith
          _ ≤ ∑ _m ∈ Finset.Icc (n - K) n, saddleWeight i r n :=
              Finset.sum_le_sum fun m hm ↦ hmono m n (Finset.mem_Icc.mp hm).2 hnM.le
          _ = ((Finset.Icc (n - K) n).card : ℝ) * saddleWeight i r n := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (n : ℝ) + 5) * saddleWeight i r n :=
              mul_le_mul_of_nonneg_right hcard_le (hp_nonneg n)
    rw [← div_div, div_le_iff₀ hwin_pos]
    linarith

/-- Explicit non-asymptotic polynomial-ratio bound for $n \ge 2$ and $1 \le i \le n$: there exists
$C > 0$ (specifically $C = 7$) such that
$$
  n^{-C} \le \frac{i! \genfrac{\{}{\}}{0pt}{}{n}{i}}{n! e^{n f(i / n)}} \le n^C.
$$ -/
theorem stirlingSecond_saddle_poly_bounds_ge_two :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, 1 ≤ i → i ≤ n →
      (n : ℝ) ^ (-C) ≤
        ((i.factorial * n.stirlingSecond i : ℕ) : ℝ) /
          ((n.factorial : ℝ) * Real.exp ((n : ℝ) * saddleF ((i : ℝ) / n))) ∧
      ((i.factorial * n.stirlingSecond i : ℕ) : ℝ) /
          ((n.factorial : ℝ) * Real.exp ((n : ℝ) * saddleF ((i : ℝ) / n))) ≤ (n : ℝ) ^ C := by
  refine ⟨7, by norm_num, fun n hn i hi1 hin ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := stirlingSecond_saddle_bounds hi1 hin
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hden_le : 2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 5) ≤ (n : ℝ) ^ (7 : ℕ) := by
    have h1 : (n : ℝ) + 2 ≤ 2 * n := by linarith
    have h2 : 2 * (n : ℝ) + 5 ≤ 5 * n := by linarith
    have hpow2 : (20 : ℝ) ≤ (n : ℝ) ^ (5 : ℕ) := by
      calc (20 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
        _ ≤ (n : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hn2 5
    calc 2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 5)
        ≤ 2 * (2 * n) * (5 * n) := by gcongr
      _ = 20 * (n : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 5 * (n : ℝ) ^ 2 := by gcongr
      _ = (n : ℝ) ^ 7 := by ring
  have hrpow7 : (n : ℝ) ^ (7 : ℝ) = (n : ℝ) ^ (7 : ℕ) := Real.rpow_natCast (n : ℝ) 7
  have hlow_pow : (n : ℝ) ^ (-(7 : ℝ)) ≤ 1 / (2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 5)) := by
    rw [Real.rpow_neg hn0.le, hrpow7, one_div]
    exact inv_anti₀ (by positivity) hden_le
  have hhigh_pow : (1 : ℝ) ≤ (n : ℝ) ^ (7 : ℝ) := by
    rw [hrpow7]
    exact one_le_pow₀ (by linarith)
  exact ⟨hlow_pow.trans hlo, hhi.trans hhigh_pow⟩

/-- Uniform polynomial-ratio estimate
$i! \genfrac{\{}{\}}{0pt}{}{n}{i} = n! e^{n f(i / n)} n^{O(1)}$ uniformly for $1 \le i \le n$. -/
theorem stirlingSecond_isPolyRatioUniform :
    IsPolyRatioUniform
      (fun n i ↦ ((i.factorial * n.stirlingSecond i : ℕ) : ℝ))
      (fun n i ↦ (n.factorial : ℝ) * Real.exp ((n : ℝ) * saddleF ((i : ℝ) / n)))
      (fun n i ↦ 1 ≤ i ∧ i ≤ n) := by
  obtain ⟨C, hC, hbound⟩ := stirlingSecond_saddle_poly_bounds_ge_two
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn i ⟨hi1, hin⟩
  exact hbound n hn i hi1 hin

end SaddleBounds

end Papers.arxiv_2607_17102
