module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilhan Kim, "Information-Geometric
   Decomposition of Generalization Error in Unsupervised Learning", arXiv:2604.12340 (v1),
   https://arxiv.org/abs/2604.12340. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Marchenko–Pastur Spectral Density, Upper-Tail Rank, and Tail Moments

This module formalizes the Marchenko–Pastur spectral law and asymptotic tail integrals from
Sections 4.2 and 4.4 of Gilhan Kim, *Information-Geometric Decomposition of Generalization Error in
Unsupervised Learning* (`arXiv:2604.12340v1`), building directly on the canonical carriers
`ProbabilityTheory.marchenkoPasturLowerEdge`, `ProbabilityTheory.marchenkoPasturUpperEdge`, and
`ProbabilityTheory.marchenkoPasturDensity` from
`PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur`:

1. **Marchenko–Pastur edges and density**: for aspect ratio $\alpha \in (0, 1)$, the support edges
   $\lambda_{\pm}(\alpha) = (1 \pm \sqrt{\alpha})^2$ satisfy $0 < \lambda_-(\alpha) < 1 <
   \lambda_+(\alpha)$, and `ProbabilityTheory.marchenkoPasturDensity α` is continuous on
   $\mathbb{R}$, strictly positive on $(\lambda_-(\alpha), \lambda_+(\alpha))$, and integrates to
   $1$ over $[\lambda_-(\alpha), \lambda_+(\alpha)]$.
2. **Upper-tail rank function and quantile cutoff**: the upper-tail cumulative mass
   $R(\lambda_{\mathrm{cut}}; \alpha) = \int_{\lambda_{\mathrm{cut}}}^{\lambda_+(\alpha)}
   p_{\mathrm{MP}}(\lambda; \alpha)\,d\lambda$ maps $[\lambda_-(\alpha), \lambda_+(\alpha)]$
   strictly antitonely onto $[0, 1]$ with derivative $-p_{\mathrm{MP}}(\lambda_{\mathrm{cut}};
   \alpha)$, admitting a continuous strictly antitone inverse $\Lambda_{\mathrm{cut}}(\cdot; \alpha)
   : [0, 1] \to [\lambda_-(\alpha), \lambda_+(\alpha)]$ with derivative
   $-1 / p_{\mathrm{MP}}(\Lambda_{\mathrm{cut}}(r; \alpha); \alpha)$ on $(0, 1)$.
3. **Tail moments**: the inverse-eigenvalue and log-eigenvalue upper-tail integrals
   $I_{-1}(\lambda_{\mathrm{cut}}; \alpha)$ and $I_{\log}(\lambda_{\mathrm{cut}}; \alpha)$
   and their fundamental-theorem-of-calculus derivatives.

## Main declarations

* `Papers.arxiv_2604_12340.integral_marchenkoPasturDensity_Icc`: unit-mass normalization of
  `ProbabilityTheory.marchenkoPasturDensity α` over $[\lambda_-(\alpha), \lambda_+(\alpha)]$ for
  $\alpha \in (0, 1)$.
* `Papers.arxiv_2604_12340.mpUpperTailRank`,
  `Papers.arxiv_2604_12340.strictAntiOn_mpUpperTailRank`,
  `Papers.arxiv_2604_12340.hasDerivAt_mpUpperTailRank`: upper-tail rank function and calculus.
* `Papers.arxiv_2604_12340.mpCutoff`,
  `Papers.arxiv_2604_12340.mpUpperTailRank_mpCutoff`,
  `Papers.arxiv_2604_12340.mpCutoff_mpUpperTailRank`,
  `Papers.arxiv_2604_12340.strictAntiOn_mpCutoff`,
  `Papers.arxiv_2604_12340.hasDerivAt_mpCutoff`: inverse quantile cutoff $\Lambda_{\mathrm{cut}}$.
* `Papers.arxiv_2604_12340.mpInvMoment`, `Papers.arxiv_2604_12340.mpLogMoment`,
  `Papers.arxiv_2604_12340.hasDerivAt_mpInvMoment`,
  `Papers.arxiv_2604_12340.hasDerivAt_mpLogMoment`: tail moments and derivatives.

## Source correspondence

* `\label{eq:MPdensity}` in `main_arxiv.tex`:
  `ProbabilityTheory.marchenkoPasturLowerEdge`, `ProbabilityTheory.marchenkoPasturUpperEdge`,
  `ProbabilityTheory.marchenkoPasturDensity`, `integral_marchenkoPasturDensity_Icc`.
* `\label{eq:cutoffdef}`: `mpUpperTailRank`, `mpCutoff`, `mpUpperTailRank_mpCutoff`,
  `mpCutoff_mpUpperTailRank`, `hasDerivAt_mpCutoff`.
* `\label{eq:integralsdef}`: `mpInvMoment`, `mpLogMoment`, `hasDerivAt_mpInvMoment`,
  `hasDerivAt_mpLogMoment`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped Interval

namespace Papers.arxiv_2604_12340

/-! ### 1. Marchenko–Pastur edges, bulk continuity, and unit-mass normalization -/

/-- For $\alpha < 1$, the lower Marchenko–Pastur edge $\lambda_-(\alpha)$ is strictly positive. -/
lemma marchenkoPasturLowerEdge_pos {α : ℝ} (hα1 : α < 1) : 0 < marchenkoPasturLowerEdge α := by
  have hs : Real.sqrt α < 1 := by
    by_cases hα0 : 0 ≤ α
    · rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hα0 hα1
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hα0)]
      exact zero_lt_one
  rw [marchenkoPasturLowerEdge_def]
  exact sq_pos_of_pos (sub_pos.mpr hs)

/-- For $\alpha \in (0, 1)$, the lower edge satisfies $\lambda_-(\alpha) < 1$. -/
lemma marchenkoPasturLowerEdge_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    marchenkoPasturLowerEdge α < 1 := by
  have hs0 : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hs1 : Real.sqrt α < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hα0.le hα1
  rw [marchenkoPasturLowerEdge_def]
  nlinarith

/-- For $\alpha > 0$, the upper edge satisfies $1 < \lambda_+(\alpha)$. -/
lemma one_lt_marchenkoPasturUpperEdge {α : ℝ} (hα0 : 0 < α) : 1 < marchenkoPasturUpperEdge α := by
  have hs0 : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  rw [marchenkoPasturUpperEdge_def]
  nlinarith

/-- Strict positivity of `marchenkoPasturDensity α` on $(\lambda_-(\alpha), \lambda_+(\alpha))$
for $\alpha \in (0, 1)$. -/
lemma marchenkoPasturDensity_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α)) :
    0 < marchenkoPasturDensity α x := by
  rw [marchenkoPasturDensity_of_mem_Ioo hα0 hx]
  have hx_pos : 0 < x := lt_trans (marchenkoPasturLowerEdge_pos hα1) hx.1
  have hprod : 0 < (x - marchenkoPasturLowerEdge α) * (marchenkoPasturUpperEdge α - x) :=
    mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  positivity

/-- At the lower edge $\lambda_-(\alpha)$, `marchenkoPasturDensity α` vanishes. -/
@[simp]
lemma marchenkoPasturDensity_lowerEdge (α : ℝ) :
    marchenkoPasturDensity α (marchenkoPasturLowerEdge α) = 0 :=
  marchenkoPasturDensity_of_notMem_Ioo fun h ↦ lt_irrefl _ h.1

/-- At the upper edge $\lambda_+(\alpha)$, `marchenkoPasturDensity α` vanishes. -/
@[simp]
lemma marchenkoPasturDensity_upperEdge (α : ℝ) :
    marchenkoPasturDensity α (marchenkoPasturUpperEdge α) = 0 :=
  marchenkoPasturDensity_of_notMem_Ioo fun h ↦ lt_irrefl _ h.2

/-- Continuity of `marchenkoPasturDensity α` on $\mathbb{R}$ for $\alpha \in (0, 1)$. -/
theorem continuous_marchenkoPasturDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Continuous (marchenkoPasturDensity α) := by
  have hle : marchenkoPasturLowerEdge α ≤ marchenkoPasturUpperEdge α :=
    marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge α
  let g : ℝ → ℝ := fun x ↦
    Real.sqrt ((x - marchenkoPasturLowerEdge α) * (marchenkoPasturUpperEdge α - x)) /
      (2 * Real.pi * α * max x (marchenkoPasturLowerEdge α))
  have hg_cont : Continuous g := by
    refine Continuous.div ?_ ?_ fun x ↦ ?_
    · exact Real.continuous_sqrt.comp
        ((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id))
    · exact continuous_const.mul (continuous_id.max continuous_const)
    · have hmax : 0 < max x (marchenkoPasturLowerEdge α) :=
        lt_of_lt_of_le (marchenkoPasturLowerEdge_pos hα1) (le_max_right x _)
      positivity
  have hif : Continuous
      (fun x ↦ if x ∈ Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α)
        then g x else 0) := by
    refine Continuous.if (fun x hx ↦ ?_) hg_cont continuous_const
    simp only [ofPred_mem_eq, frontier_Icc hle] at hx
    rcases hx with rfl | rfl <;> simp [g]
  convert hif using 1
  ext x
  by_cases hx_oo : x ∈ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α)
  · rw [marchenkoPasturDensity_of_mem_Ioo hα0 hx_oo]
    split_ifs with hx_cc
    · dsimp only [g]
      rw [max_eq_left hx_oo.1.le]
    · exact absurd ⟨hx_oo.1.le, hx_oo.2.le⟩ hx_cc
  · rw [marchenkoPasturDensity_of_notMem_Ioo hx_oo]
    split_ifs with hx_cc
    · rcases eq_or_lt_of_le hx_cc.1 with rfl | hgt
      · simp [g]
      · rcases eq_or_lt_of_le hx_cc.2 with rfl | hlt
        · simp [g]
        · exact absurd ⟨hgt, hlt⟩ hx_oo
    · rfl

/-- **Unit-mass normalization of the Marchenko–Pastur density**: for every aspect ratio
$\alpha \in (0, 1)$, $\int_{\lambda_-(\alpha)}^{\lambda_+(\alpha)}
p_{\mathrm{MP}}(\lambda; \alpha)\,d\lambda = 1$. -/
theorem integral_marchenkoPasturDensity_Icc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ x in marchenkoPasturLowerEdge α..marchenkoPasturUpperEdge α,
      marchenkoPasturDensity α x = 1 := by
  have hle : marchenkoPasturLowerEdge α ≤ marchenkoPasturUpperEdge α :=
    marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge α
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α)) (fun x hx ↦
        marchenkoPasturDensity_of_notMem_Ioo fun h_oo ↦ hx ⟨h_oo.1.le, h_oo.2.le⟩),
    integral_marchenkoPasturDensity hα0]
  exact min_eq_left ((one_le_inv₀ hα0).mpr hα1.le)

/-! ### 2. Upper-tail rank function and inverse quantile cutoff -/

/-- Upper-tail rank ratio $R(\lambda_{\mathrm{cut}}; \alpha) =
\int_{\lambda_{\mathrm{cut}}}^{\lambda_+(\alpha)} p_{\mathrm{MP}}(\lambda; \alpha)\,d\lambda$. -/
noncomputable def mpUpperTailRank (α x : ℝ) : ℝ :=
  ∫ t in x..marchenkoPasturUpperEdge α, marchenkoPasturDensity α t

/-- Definitional unfolding of `mpUpperTailRank`. -/
lemma mpUpperTailRank_def (α x : ℝ) :
    mpUpperTailRank α x = ∫ t in x..marchenkoPasturUpperEdge α, marchenkoPasturDensity α t := rfl

/-- At the upper edge $\lambda_+(\alpha)$, the upper-tail rank is $0$. -/
@[simp]
lemma mpUpperTailRank_marchenkoPasturUpperEdge (α : ℝ) :
    mpUpperTailRank α (marchenkoPasturUpperEdge α) = 0 :=
  intervalIntegral.integral_same

/-- At the lower edge $\lambda_-(\alpha)$, the upper-tail rank is $1$. -/
@[simp]
lemma mpUpperTailRank_marchenkoPasturLowerEdge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    mpUpperTailRank α (marchenkoPasturLowerEdge α) = 1 :=
  integral_marchenkoPasturDensity_Icc hα0 hα1

/-- Derivative of `mpUpperTailRank α` via the fundamental theorem of calculus:
$\frac{d}{d\lambda_{\mathrm{cut}}} R(\lambda_{\mathrm{cut}}; \alpha) =
-p_{\mathrm{MP}}(\lambda_{\mathrm{cut}}; \alpha)$. -/
theorem hasDerivAt_mpUpperTailRank {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasDerivAt (mpUpperTailRank α) (-marchenkoPasturDensity α x) x := by
  have heq : mpUpperTailRank α =
      fun y ↦ -(∫ t in marchenkoPasturUpperEdge α..y, marchenkoPasturDensity α t) := by
    ext y
    rw [mpUpperTailRank, intervalIntegral.integral_symm]
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right
    ((continuous_marchenkoPasturDensity hα0 hα1).intervalIntegrable _ _)
    ((continuous_marchenkoPasturDensity hα0 hα1).stronglyMeasurableAtFilter _ _)
    (continuous_marchenkoPasturDensity hα0 hα1).continuousAt).neg

/-- Continuity of `mpUpperTailRank α` on $\mathbb{R}$. -/
theorem continuous_mpUpperTailRank {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Continuous (mpUpperTailRank α) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_mpUpperTailRank hα0 hα1 (x := x)).continuousAt

/-- `mpUpperTailRank α` is strictly decreasing on $[\lambda_-(\alpha), \lambda_+(\alpha)]$. -/
theorem strictAntiOn_mpUpperTailRank {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (mpUpperTailRank α)
      (Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_mpUpperTailRank hα0 hα1).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_mpUpperTailRank hα0 hα1 (x := x)).deriv, neg_lt_zero]
  exact marchenkoPasturDensity_pos hα0 hα1 hx

/-- `mpUpperTailRank α` maps $[\lambda_-(\alpha), \lambda_+(\alpha)]$ onto $[0, 1]$. -/
theorem image_mpUpperTailRank_Icc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    mpUpperTailRank α '' Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) =
      Icc 0 1 := by
  have hle := marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge α
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hanti := strictAntiOn_mpUpperTailRank hα0 hα1
    refine ⟨?_, ?_⟩
    · rw [← mpUpperTailRank_marchenkoPasturUpperEdge α]
      exact hanti.antitoneOn hx ⟨hle, le_rfl⟩ hx.2
    · rw [← mpUpperTailRank_marchenkoPasturLowerEdge hα0 hα1]
      exact hanti.antitoneOn ⟨le_rfl, hle⟩ hx hx.1
  · intro r hr
    have hivt := intermediate_value_Icc' hle
      (continuous_mpUpperTailRank hα0 hα1).continuousOn
    rw [mpUpperTailRank_marchenkoPasturLowerEdge hα0 hα1,
      mpUpperTailRank_marchenkoPasturUpperEdge] at hivt
    exact hivt hr

/-- `mpUpperTailRank α` maps $(\lambda_-(\alpha), \lambda_+(\alpha))$ onto $(0, 1)$. -/
theorem image_mpUpperTailRank_Ioo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    mpUpperTailRank α '' Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) =
      Ioo 0 1 := by
  have hle := marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge α
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hanti := strictAntiOn_mpUpperTailRank hα0 hα1
    refine ⟨?_, ?_⟩
    · rw [← mpUpperTailRank_marchenkoPasturUpperEdge α]
      exact hanti ⟨hx.1.le, hx.2.le⟩ ⟨hle, le_rfl⟩ hx.2
    · rw [← mpUpperTailRank_marchenkoPasturLowerEdge hα0 hα1]
      exact hanti ⟨le_rfl, hle⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  · intro r hr
    obtain ⟨x, hx_mem, hx_eq⟩ := image_mpUpperTailRank_Icc hα0 hα1 ▸ Ioo_subset_Icc_self hr
    refine ⟨x, ⟨?_, ?_⟩, hx_eq⟩
    · refine lt_of_le_of_ne hx_mem.1 fun h ↦ ?_
      rw [← h, mpUpperTailRank_marchenkoPasturLowerEdge hα0 hα1] at hx_eq
      linarith [hr.2]
    · refine lt_of_le_of_ne hx_mem.2 fun h ↦ ?_
      rw [h, mpUpperTailRank_marchenkoPasturUpperEdge] at hx_eq
      linarith [hr.1]

/-- Inverse upper-tail Marchenko–Pastur quantile cutoff $\Lambda_{\mathrm{cut}}(r; \alpha) \in
[\lambda_-(\alpha), \lambda_+(\alpha)]$ satisfying
$\int_{\Lambda_{\mathrm{cut}}(r; \alpha)}^{\lambda_+(\alpha)}
p_{\mathrm{MP}}(\lambda; \alpha)\,d\lambda = r$ for $r \in [0, 1]$. -/
noncomputable def mpCutoff (α r : ℝ) : ℝ :=
  Function.invFunOn (mpUpperTailRank α)
    (Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α)) r

/-- For $r \in [0, 1]$, `mpCutoff α r` belongs to $[\lambda_-(\alpha), \lambda_+(\alpha)]$. -/
theorem mpCutoff_mem_Icc {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    mpCutoff α r ∈ Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) := by
  have hr_im : r ∈ mpUpperTailRank α ''
      Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) := by
    rw [image_mpUpperTailRank_Icc hα0 hα1]
    exact hr
  exact Function.invFunOn_mem hr_im

/-- Right-inverse identity: $R(\Lambda_{\mathrm{cut}}(r; \alpha); \alpha) = r$ for
$r \in [0, 1]$. -/
@[simp]
theorem mpUpperTailRank_mpCutoff {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    mpUpperTailRank α (mpCutoff α r) = r := by
  have hr_im : r ∈ mpUpperTailRank α ''
      Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) := by
    rw [image_mpUpperTailRank_Icc hα0 hα1]
    exact hr
  exact Function.invFunOn_eq hr_im

/-- Left-inverse identity: $\Lambda_{\mathrm{cut}}(R(x; \alpha); \alpha) = x$ for
$x \in [\lambda_-(\alpha), \lambda_+(\alpha)]$. -/
@[simp]
theorem mpCutoff_mpUpperTailRank {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α)) :
    mpCutoff α (mpUpperTailRank α x) = x :=
  (strictAntiOn_mpUpperTailRank hα0 hα1).injOn.leftInvOn_invFunOn hx

/-- At $r = 0$, the cutoff is the upper edge $\lambda_+(\alpha)$. -/
@[simp]
theorem mpCutoff_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    mpCutoff α 0 = marchenkoPasturUpperEdge α := by
  rw [← mpUpperTailRank_marchenkoPasturUpperEdge α]
  exact mpCutoff_mpUpperTailRank hα0 hα1
    ⟨marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge α, le_rfl⟩

/-- At $r = 1$, the cutoff is the lower edge $\lambda_-(\alpha)$. -/
@[simp]
theorem mpCutoff_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    mpCutoff α 1 = marchenkoPasturLowerEdge α := by
  rw [← mpUpperTailRank_marchenkoPasturLowerEdge hα0 hα1]
  exact mpCutoff_mpUpperTailRank hα0 hα1
    ⟨le_rfl, marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge α⟩

/-- For $r \in (0, 1)$, `mpCutoff α r` lies strictly inside
$(\lambda_-(\alpha), \lambda_+(\alpha))$. -/
theorem mpCutoff_mem_Ioo {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    mpCutoff α r ∈ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) := by
  obtain ⟨x, hx, rfl⟩ := image_mpUpperTailRank_Ioo hα0 hα1 ▸ hr
  rwa [mpCutoff_mpUpperTailRank hα0 hα1 ⟨hx.1.le, hx.2.le⟩]

/-- `mpCutoff α` is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_mpCutoff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (mpCutoff α) (Icc (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hanti := strictAntiOn_mpUpperTailRank hα0 hα1
  have hm₁ := mpCutoff_mem_Icc hα0 hα1 hr₁
  have hm₂ := mpCutoff_mem_Icc hα0 hα1 hr₂
  by_contra hle
  push Not at hle
  have hrank : mpUpperTailRank α (mpCutoff α r₂) ≤ mpUpperTailRank α (mpCutoff α r₁) :=
    hanti.antitoneOn hm₁ hm₂ hle
  rw [mpUpperTailRank_mpCutoff hα0 hα1 hr₁, mpUpperTailRank_mpCutoff hα0 hα1 hr₂] at hrank
  linarith

/-- Continuity of `mpCutoff α` on $[0, 1]$. -/
theorem continuousOn_mpCutoff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn (mpCutoff α) (Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun u r₀ hu ↦ ?_
  by_contra hnot
  obtain ⟨U, hU_nhds, hU_sub⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  choose φ hφ_ge hφ_not using Filter.frequently_atTop.mp hU_sub
  have hmem_sub : ∀ n, mpCutoff α (u (φ n)).1 ∈
      Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) := fun n ↦
    mpCutoff_mem_Icc hα0 hα1 (u (φ n)).2
  obtain ⟨x, hx_mem, ψ, hψ_mono, hx_tend⟩ := isCompact_Icc.tendsto_subseq hmem_sub
  have hrank_tend : Tendsto (fun n ↦ mpUpperTailRank α (mpCutoff α (u (φ (ψ n))).1))
      atTop (𝓝 (mpUpperTailRank α x)) :=
    ((continuous_mpUpperTailRank hα0 hα1).tendsto x).comp hx_tend
  have hu_tend : Tendsto (fun n ↦ (u (φ (ψ n))).1) atTop (𝓝 (mpUpperTailRank α x)) := by
    refine hrank_tend.congr fun n ↦ ?_
    exact mpUpperTailRank_mpCutoff hα0 hα1 (u (φ (ψ n))).2
  have hsub_tend_atTop : Tendsto (fun n ↦ φ (ψ n)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ hn.trans ((hψ_mono.id_le n).trans (hφ_ge _))⟩
  have hu_lim : Tendsto (fun n ↦ (u (φ (ψ n))).1) atTop (𝓝 r₀.1) :=
    ((continuous_subtype_val.tendsto r₀).comp hu).comp hsub_tend_atTop
  have hrank_eq : mpUpperTailRank α x = r₀.1 := tendsto_nhds_unique hu_tend hu_lim
  have hx_eq : x = mpCutoff α r₀.1 := by
    rw [← hrank_eq]
    exact (mpCutoff_mpUpperTailRank hα0 hα1 hx_mem).symm
  rw [hx_eq] at hx_tend
  have hev := hx_tend.eventually hU_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact hφ_not (ψ N) (hN N le_rfl)

/-- **Inverse-function derivative of the cutoff**: for $r \in (0, 1)$,
$\frac{d\Lambda_{\mathrm{cut}}}{dr}(r; \alpha) =
-\frac{1}{p_{\mathrm{MP}}(\Lambda_{\mathrm{cut}}(r; \alpha); \alpha)}$. -/
theorem hasDerivAt_mpCutoff {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (mpCutoff α) (-(marchenkoPasturDensity α (mpCutoff α r))⁻¹) r := by
  have hcut_mem := mpCutoff_mem_Ioo hα0 hα1 hr
  have hp_pos : 0 < marchenkoPasturDensity α (mpCutoff α r) :=
    marchenkoPasturDensity_pos hα0 hα1 hcut_mem
  have hd_rank : HasDerivAt (mpUpperTailRank α)
      (-marchenkoPasturDensity α (mpCutoff α r)) (mpCutoff α r) :=
    hasDerivAt_mpUpperTailRank hα0 hα1
  have hcont_at : ContinuousAt (mpCutoff α) r :=
    (continuousOn_mpCutoff hα0 hα1).continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hleft : ∀ᶠ y in 𝓝 r, mpUpperTailRank α (mpCutoff α y) = y := by
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with y hy
    exact mpUpperTailRank_mpCutoff hα0 hα1 hy
  have hinv := HasDerivAt.of_local_left_inverse hcont_at hd_rank (by linarith) hleft
  convert hinv using 1
  field_simp [hp_pos.ne']

/-! ### 3. Upper-tail moments $I_{-1}$ and $I_{\log}$ -/

/-- Inverse-eigenvalue upper-tail moment
$I_{-1}(\lambda_{\mathrm{cut}}; \alpha) = \int_{\lambda_{\mathrm{cut}}}^{\lambda_+(\alpha)}
\frac{p_{\mathrm{MP}}(\lambda; \alpha)}{\lambda}\,d\lambda$. -/
noncomputable def mpInvMoment (α x : ℝ) : ℝ :=
  ∫ t in x..marchenkoPasturUpperEdge α, marchenkoPasturDensity α t / t

/-- Definitional unfolding of `mpInvMoment`. -/
lemma mpInvMoment_def (α x : ℝ) :
    mpInvMoment α x = ∫ t in x..marchenkoPasturUpperEdge α, marchenkoPasturDensity α t / t := rfl

/-- Log-eigenvalue upper-tail moment
$I_{\log}(\lambda_{\mathrm{cut}}; \alpha) = \int_{\lambda_{\mathrm{cut}}}^{\lambda_+(\alpha)}
\log \lambda \; p_{\mathrm{MP}}(\lambda; \alpha)\,d\lambda$. -/
noncomputable def mpLogMoment (α x : ℝ) : ℝ :=
  ∫ t in x..marchenkoPasturUpperEdge α, Real.log t * marchenkoPasturDensity α t

/-- Definitional unfolding of `mpLogMoment`. -/
lemma mpLogMoment_def (α x : ℝ) :
    mpLogMoment α x =
      ∫ t in x..marchenkoPasturUpperEdge α, Real.log t * marchenkoPasturDensity α t := rfl

/-- At the upper edge $\lambda_+(\alpha)$, both tail moments vanish. -/
@[simp]
lemma mpInvMoment_marchenkoPasturUpperEdge (α : ℝ) :
    mpInvMoment α (marchenkoPasturUpperEdge α) = 0 :=
  intervalIntegral.integral_same

@[simp]
lemma mpLogMoment_marchenkoPasturUpperEdge (α : ℝ) :
    mpLogMoment α (marchenkoPasturUpperEdge α) = 0 :=
  intervalIntegral.integral_same

/-- Derivative of $I_{-1}$ on $(0, \lambda_+(\alpha)]$:
$\frac{d I_{-1}}{d\lambda_{\mathrm{cut}}} = -\frac{p_{\mathrm{MP}}(\lambda_{\mathrm{cut}};
\alpha)}{\lambda_{\mathrm{cut}}}$. -/
theorem hasDerivAt_mpInvMoment {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 < x) (hx_le : x ≤ marchenkoPasturUpperEdge α) :
    HasDerivAt (mpInvMoment α) (-(marchenkoPasturDensity α x / x)) x := by
  have heq : mpInvMoment α =
      fun y ↦ -(∫ t in marchenkoPasturUpperEdge α..y, marchenkoPasturDensity α t / t) := by
    ext y
    rw [mpInvMoment, intervalIntegral.integral_symm]
  have hcont_at : ContinuousAt (fun t ↦ marchenkoPasturDensity α t / t) x :=
    (continuous_marchenkoPasturDensity hα0 hα1).continuousAt.div continuousAt_id hx.ne'
  have hsm : StronglyMeasurableAtFilter
      (fun t ↦ marchenkoPasturDensity α t / t) (𝓝 x) volume := by
    refine ⟨Ioi (x / 2), Ioi_mem_nhds (half_lt_self hx), ?_⟩
    have hcont_g : Continuous (fun t : ℝ ↦ marchenkoPasturDensity α t / max t (x / 2)) := by
      refine (continuous_marchenkoPasturDensity hα0 hα1).div
        (continuous_id.max continuous_const) fun t ↦ ?_
      exact (lt_of_lt_of_le (half_pos hx) (le_max_right t _)).ne'
    refine hcont_g.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [max_eq_left (by linarith [mem_Ioi.mp ht])]
  have hint : IntervalIntegrable (fun t ↦ marchenkoPasturDensity α t / t) volume
      (marchenkoPasturUpperEdge α) x := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuous_marchenkoPasturDensity hα0 hα1).continuousOn.div
      continuousOn_id fun t ht ↦ ?_
    rw [uIcc_of_ge hx_le] at ht
    exact (lt_of_lt_of_le hx ht.1).ne'
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at).neg

/-- Derivative of $I_{\log}$ on $(0, \lambda_+(\alpha)]$:
$\frac{d I_{\log}}{d\lambda_{\mathrm{cut}}} = -(\log \lambda_{\mathrm{cut}}) \,
p_{\mathrm{MP}}(\lambda_{\mathrm{cut}}; \alpha)$. -/
theorem hasDerivAt_mpLogMoment {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 < x) (hx_le : x ≤ marchenkoPasturUpperEdge α) :
    HasDerivAt (mpLogMoment α) (-(Real.log x * marchenkoPasturDensity α x)) x := by
  have heq : mpLogMoment α = fun y ↦
      -(∫ t in marchenkoPasturUpperEdge α..y, Real.log t * marchenkoPasturDensity α t) := by
    ext y
    rw [mpLogMoment, intervalIntegral.integral_symm]
  have hcont_at : ContinuousAt (fun t ↦ Real.log t * marchenkoPasturDensity α t) x :=
    (Real.continuousAt_log hx.ne').mul (continuous_marchenkoPasturDensity hα0 hα1).continuousAt
  have hsm : StronglyMeasurableAtFilter
      (fun t ↦ Real.log t * marchenkoPasturDensity α t) (𝓝 x) volume := by
    refine ⟨Ioi (x / 2), Ioi_mem_nhds (half_lt_self hx), ?_⟩
    have hcont_g : Continuous
        (fun t : ℝ ↦ Real.log (max t (x / 2)) * marchenkoPasturDensity α t) := by
      refine Continuous.mul ?_ (continuous_marchenkoPasturDensity hα0 hα1)
      refine (continuous_id.max continuous_const).log fun t ↦ ?_
      exact (lt_of_lt_of_le (half_pos hx) (le_max_right t _)).ne'
    refine hcont_g.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [max_eq_left (by linarith [mem_Ioi.mp ht])]
  have hint : IntervalIntegrable (fun t ↦ Real.log t * marchenkoPasturDensity α t) volume
      (marchenkoPasturUpperEdge α) x := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ (continuous_marchenkoPasturDensity hα0 hα1).continuousOn
    refine Real.continuousOn_log.mono fun t ht ↦ ?_
    rw [uIcc_of_ge hx_le] at ht
    exact (lt_of_lt_of_le hx ht.1).ne'
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at).neg

end Papers.arxiv_2604_12340
