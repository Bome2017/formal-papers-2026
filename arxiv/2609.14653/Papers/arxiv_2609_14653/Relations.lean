module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "Singularities of the
   Wigner Caustic and the Centre Symmetry Set of Frontal Curves in the Euclidean Plane",
   arXiv:2609.14653, https://arxiv.org/abs/2609.14653. Original paper copyright (c) 2026
   Michał Zwierzyński, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.BorelLemma
public import PaperLib.Geometry.WaveFront.CuspFiveFour
public import PaperLib.Geometry.WaveFront.FiveFourC1
public import Papers.arxiv_2609_14653.CSSEnvelope
public import Papers.arxiv_2609_14653.Defs
public import Papers.arxiv_2609_14653.FrontalCuspCriteria
public import Papers.arxiv_2609_14653.LegendreCuspCriteria
public import Papers.arxiv_2609_14653.OvalCuspCount
public import Papers.arxiv_2609_14653.WignerAndCSS

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relations Between Wigner Caustic and CSS Singularities

Order-lowering relations between singularities of the Wigner caustic $E_{1/2}$, the source
branches $\gamma_\pm$, and the finite centre symmetry set $S$, together with local oval order
drops, the simple-zeros reduction of the global oval singularity count, and concrete intended-domain
non-vacuity witnesses, proved under standard Lean axioms.

## Main declarations
- `radiusWronskian_eq_neg_mul_deriv_radiusDiff`,
  `hasVanishingOrderAt_radiusWronskian_of_radiusDiff`, `wignerCaustic_eq_cssCurve_of_eq_radii`,
  `HasCommonAnglePairAt.order_lowering`, `HasCommonAnglePairAt.order_lowering_cusp32`,
  `HasCommonAnglePairAt.order_lowering_cusp43`, `HasCommonAnglePairAt.order_lowering_cusp54C1`,
  `HasCommonAnglePairAt.order_lowering_cusp54`,
  `HasCommonAnglePairAt.order_lowering_cusp54Plus`,
  `HasCommonAnglePairAt.order_lowering_cusp54Minus`: the local order-lowering theorem
  ($m \mapsto m - 1$) when $\rho_+(0) = \rho_-(0) \neq 0$.
- `hasVanishingOrderAt_radiusWronskian_of_left`, `HasCommonAnglePairAt.source_cusp_lowering`,
  `HasCommonAnglePairAt.source_cusp_lowering_cusp32`,
  `HasCommonAnglePairAt.source_cusp_lowering_cusp43`,
  `HasCommonAnglePairAt.source_cusp_lowering_cusp54C1`,
  `HasCommonAnglePairAt.source_cusp_lowering_cusp54`,
  `HasCommonAnglePairAt.source_cusp_lowering_cusp54Plus`,
  `HasCommonAnglePairAt.source_cusp_lowering_cusp54Minus`: order lowering at a singular source
  point $\rho_+(0) = 0$ with $\rho_-(0) \neq 0$.
- `IsSmoothStrictlyConvexOval.hasCommonAnglePairAt_shift`,
  `IsSmoothStrictlyConvexOval.wigner_eq_css_at_zero`,
  `IsSmoothStrictlyConvexOval.wigner_cusp43_implies_css_cusp32`,
  `IsSmoothStrictlyConvexOval.wigner_cusp54C1_implies_css_cusp43`,
  `IsSmoothStrictlyConvexOval.simple_zeros_cusp_count`: local order drop on ovals and the
  simple-zeros specialization of the global singularity count.
- `exists_order_lowering_witnesses`, `exists_source_cusp_lowering_witnesses`: concrete
  non-vacuity witnesses realizing all singularity pairs in Sections 2–4.

## Source correspondence
- `Z_WC_CSS_for_frontals.tex` (`arXiv:2609.14653`):
  `\label{thm:order-lowering}`, and Remark 4.5.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_14653

open Filter Topology MeasureTheory
open scoped ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Local Calculus and Wronskian Vanishing-Order Helpers -/

private lemma eventually_differentiableAt_of_infty {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ f u :=
  ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hu ↦
    hu.differentiableAt (by simp)

private lemma hasVanishingOrderAt_wronskian_aux {a b : ℝ → ℝ} {m : ℕ}
    (ha : ContDiffAt ℝ ∞ a 0) (hb : ContDiffAt ℝ ∞ b 0) (ha0 : a 0 ≠ 0) (hm : 1 ≤ m)
    (hord : ContDiff.HasVanishingOrderAt b 0 m) :
    ContDiff.HasVanishingOrderAt (fun u ↦ -a u * deriv b u + deriv a u * b u) 0 (m - 1) := by
  cases m with
  | zero => exact absurd hm (by decide)
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hdb_cd : ContDiffAt ℝ ∞ (deriv b) 0 := hb.derivWithin (by simp)
    have hda_cd : ContDiffAt ℝ ∞ (deriv a) 0 := ha.derivWithin (by simp)
    have h1 : ContDiff.HasVanishingOrderAt (fun u ↦ -a u * deriv b u) 0 n := by
      simpa only [smul_eq_mul] using
        (ContDiff.HasVanishingOrderAt.smul_left ha.neg hdb_cd (neg_ne_zero.mpr ha0)).mpr
          hord.deriv
    have h1_cd : ContDiffAt ℝ ∞ (fun u ↦ -a u * deriv b u) 0 := ha.neg.mul hdb_cd
    have h2_cd : ContDiffAt ℝ ∞ (fun u ↦ deriv a u * b u) 0 := hda_cd.mul hb
    have h2_van : ∀ k ≤ n, iteratedDeriv k (fun u ↦ deriv a u * b u) 0 = 0 := by
      intro k hk
      change iteratedDeriv k (deriv a * b) 0 = 0
      rw [iteratedDeriv_mul (hda_cd.of_le (by simp)) (hb.of_le (by simp))]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hki : k - i < n + 1 := by omega
      rw [hord.iteratedDeriv_eq_zero hki, mul_zero]
    rw [ContDiff.hasVanishingOrderAt_iff]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have hadd : iteratedDeriv k (fun u ↦ -a u * deriv b u + deriv a u * b u) 0 =
          iteratedDeriv k (fun u ↦ -a u * deriv b u) 0 +
            iteratedDeriv k (fun u ↦ deriv a u * b u) 0 := by
        change iteratedDeriv k ((fun u ↦ -a u * deriv b u) + (fun u ↦ deriv a u * b u)) 0 = _
        exact iteratedDeriv_add (h1_cd.of_le (by simp)) (h2_cd.of_le (by simp))
      rw [hadd, h1.iteratedDeriv_eq_zero hk, h2_van k (le_of_lt hk), add_zero]
    · have hadd : iteratedDeriv n (fun u ↦ -a u * deriv b u + deriv a u * b u) 0 =
          iteratedDeriv n (fun u ↦ -a u * deriv b u) 0 +
            iteratedDeriv n (fun u ↦ deriv a u * b u) 0 := by
        change iteratedDeriv n ((fun u ↦ -a u * deriv b u) + (fun u ↦ deriv a u * b u)) 0 = _
        exact iteratedDeriv_add (h1_cd.of_le (by simp)) (h2_cd.of_le (by simp))
      rw [hadd, h2_van n le_rfl, add_zero]
      exact h1.iteratedDeriv_ne_zero

private lemma HasCommonAnglePairAt.left_hasAngularParamAt
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    HasAngularParamAt γp ρp θ₀ 0 := by
  rw [hasCommonAnglePairAt_iff] at hpair
  exact hasAngularParamAt_iff.mpr ⟨hpair.1, hpair.2.2.1, hpair.2.2.2.2.1⟩

/-! ### Theorem 4.1: Order-Lowering Principle ($\rho_+(0) = \rho_-(0) \neq 0$) -/

/-- Algebraic identity relating the radius Wronskian to the radius difference:
$\mathcal{J}_\rho(u) = -\rho_+(u)\,\Delta_\rho'(u) + \rho_+'(u)\,\Delta_\rho(u)$. -/
theorem radiusWronskian_eq_neg_mul_deriv_radiusDiff {ρp ρm : ℝ → ℝ} {u : ℝ}
    (hp : DifferentiableAt ℝ ρp u) (hm : DifferentiableAt ℝ ρm u) :
    radiusWronskian ρp ρm u =
      -ρp u * deriv (radiusDiff ρp ρm) u + deriv ρp u * radiusDiff ρp ρm u := by
  rw [radiusWronskian_apply, radiusDiff_def]
  have hsub : deriv (fun x ↦ ρp x - ρm x) u = deriv ρp u - deriv ρm u :=
    (hp.hasDerivAt.sub hm.hasDerivAt).deriv
  rw [hsub]
  ring

/-- Analytic order-lowering lemma for the radius Wronskian: if $\rho_+(0) \neq 0$ and
$\Delta_\rho$ has finite vanishing order $m \ge 1$ at $0$, then $\mathcal{J}_\rho$ has exact
vanishing order $m - 1$ at $0$. -/
theorem hasVanishingOrderAt_radiusWronskian_of_radiusDiff {ρp ρm : ℝ → ℝ} {m : ℕ}
    (hp : ContDiffAt ℝ ∞ ρp 0) (hm_cd : ContDiffAt ℝ ∞ ρm 0) (hp0 : ρp 0 ≠ 0) (hm : 1 ≤ m)
    (hord : ContDiff.HasVanishingOrderAt (radiusDiff ρp ρm) 0 m) :
    ContDiff.HasVanishingOrderAt (radiusWronskian ρp ρm) 0 (m - 1) := by
  have hΔ_cd : ContDiffAt ℝ ∞ (radiusDiff ρp ρm) 0 := by
    rw [radiusDiff_def]; exact hp.sub hm_cd
  have haux := hasVanishingOrderAt_wronskian_aux hp hΔ_cd hp0 hm hord
  have hev : (fun u ↦ -ρp u * deriv (radiusDiff ρp ρm) u + deriv ρp u * radiusDiff ρp ρm u) =ᶠ[𝓝 0]
      radiusWronskian ρp ρm := by
    filter_upwards [eventually_differentiableAt_of_infty hp,
      eventually_differentiableAt_of_infty hm_cd] with u hpu hmu
    exact (radiusWronskian_eq_neg_mul_deriv_radiusDiff hpu hmu).symm
  exact haux.congr_eventuallyEq hev

/-- Point coincidence when $\rho_+(0) = \rho_-(0) \neq 0$: $\Sigma_\rho(0) \neq 0$ and
$E_{1/2}(0) = S(0) = \frac{1}{2}(\gamma_+(0) + \gamma_-(0))$. -/
theorem wignerCaustic_eq_cssCurve_of_eq_radii {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ}
    (heq : ρp 0 = ρm 0) (hne : ρp 0 ≠ 0) :
    radiusSum ρp ρm 0 ≠ 0 ∧
      wignerCaustic γp γm 0 = cssCurve γp γm ρp ρm 0 ∧
      cssCurve γp γm ρp ρm 0 = ((1 : ℝ) / 2) • (γp 0 + γm 0) := by
  have hsum : radiusSum ρp ρm 0 ≠ 0 := by
    rw [radiusSum_apply, ← heq, ← two_mul]
    exact mul_ne_zero two_ne_zero hne
  have hdiv : ρm 0 / radiusSum ρp ρm 0 = (1 : ℝ) / 2 := by
    rw [radiusSum_apply, ← heq]
    field_simp [hne]
    ring
  have hpt : cssCurve γp γm ρp ρm 0 = ((1 : ℝ) / 2) • (γp 0 + γm 0) := by
    rw [cssCurve_apply, chordVec_apply, hdiv]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact ⟨hsum, by rw [wignerCaustic_apply, hpt], hpt⟩

/-- **Theorem 4.1 (Order-lowering principle)**: under chord transversality and
$\rho_+(0) = \rho_-(0) \neq 0$, if $\Delta_\rho$ vanishes to order $m \ge 1$ at $0$, then
$\mathcal{J}_\rho$ (and hence the CSS signed speed $\sigma$) vanishes to order $m - 1$ at $0$ and
$E_{1/2}(0) = S(0)$. -/
theorem HasCommonAnglePairAt.order_lowering
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ} {m : ℕ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (heq : ρp 0 = ρm 0) (hne : ρp 0 ≠ 0)
    (hm : 1 ≤ m) (hord : ContDiff.HasVanishingOrderAt (radiusDiff ρp ρm) 0 m) :
    ContDiff.HasVanishingOrderAt (radiusWronskian ρp ρm) 0 (m - 1) ∧
      wignerCaustic γp γm 0 = cssCurve γp γm ρp ρm 0 ∧
      ContDiff.HasVanishingOrderAt (cssSignedSpeed γp γm ρp ρm θ₀) 0 (m - 1) := by
  have hp : ContDiffAt ℝ ∞ ρp 0 := (hasCommonAnglePairAt_iff.mp hpair).2.2.1
  have hm_cd : ContDiffAt ℝ ∞ ρm 0 := (hasCommonAnglePairAt_iff.mp hpair).2.2.2.1
  have hJ := hasVanishingOrderAt_radiusWronskian_of_radiusDiff hp hm_cd hne hm hord
  obtain ⟨hsum, hcoinc, _⟩ := wignerCaustic_eq_cssCurve_of_eq_radii (γp := γp) (γm := γm) heq hne
  have hσ := (hpair.hasVanishingOrderAt_cssSignedSpeed_iff htrans hsum).mpr hJ
  exact ⟨hJ, hcoinc, hσ⟩

/-- Theorem 4.1(i): a $3/2$-cusp of $E_{1/2}$ at $\rho_+(0) = \rho_-(0) \neq 0$ lies on a regular
part of $S$. -/
theorem HasCommonAnglePairAt.order_lowering_cusp32
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (heq : ρp 0 = ρm 0) (hne : ρp 0 ≠ 0)
    (hw : WaveFront.IsCusp32At (wignerCaustic γp γm) 0) :
    WaveFront.IsRegularCurveAt (cssCurve γp γm ρp ρm) 0 := by
  have hord := hpair.wignerCaustic_isCusp32At_iff_vanishingOrder.mp hw
  have hlow := hpair.order_lowering htrans heq hne (m := 1) le_rfl hord
  have hsum := (wignerCaustic_eq_cssCurve_of_eq_radii (γp := γp) (γm := γm) heq hne).1
  have hJ0 : radiusWronskian ρp ρm 0 ≠ 0 := by
    simpa [iteratedDeriv_zero] using hlow.1.iteratedDeriv_ne_zero
  exact (hpair.cssCurve_isRegularCurveAt_iff htrans hsum).mpr hJ0

/-- Theorem 4.1(ii): a $4/3$-cusp of $E_{1/2}$ at $\rho_+(0) = \rho_-(0) \neq 0$ is a $3/2$-cusp
of $S$. -/
theorem HasCommonAnglePairAt.order_lowering_cusp43
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (heq : ρp 0 = ρm 0) (hne : ρp 0 ≠ 0)
    (hw : WaveFront.IsCusp43At (wignerCaustic γp γm) 0) :
    WaveFront.IsCusp32At (cssCurve γp γm ρp ρm) 0 := by
  have hord := hpair.wignerCaustic_isCusp43At_iff_vanishingOrder.mp hw
  have hlow := hpair.order_lowering htrans heq hne (m := 2) (by decide) hord
  have hsum := (wignerCaustic_eq_cssCurve_of_eq_radii (γp := γp) (γm := γm) heq hne).1
  exact (hpair.cssCurve_isCusp32At_iff_vanishingOrder htrans hsum).mpr hlow.1

/-- Theorem 4.1(iii) ($C^1$ form): a $C^1$ $(4, 5)$-cusp of $E_{1/2}$ at
$\rho_+(0) = \rho_-(0) \neq 0$ is a $4/3$-cusp of $S$. -/
theorem HasCommonAnglePairAt.order_lowering_cusp54C1
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (heq : ρp 0 = ρm 0) (hne : ρp 0 ≠ 0)
    (hw : WaveFront.IsCusp54C1At (wignerCaustic γp γm) 0) :
    WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 := by
  have hord := hpair.wignerCaustic_isCusp54C1At_iff_vanishingOrder.mp hw
  have hlow := hpair.order_lowering htrans heq hne (m := 3) (by decide) hord
  have hsum := (wignerCaustic_eq_cssCurve_of_eq_radii (γp := γp) (γm := γm) heq hne).1
  exact (hpair.cssCurve_isCusp43At_iff_vanishingOrder htrans hsum).mpr hlow.1

/-- Theorem 4.1(iii): a smooth $5/4$-cusp of $E_{1/2}$ is a $4/3$-cusp of $S$. -/
theorem HasCommonAnglePairAt.order_lowering_cusp54
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (heq : ρp 0 = ρm 0) (hne : ρp 0 ≠ 0)
    (hw : WaveFront.IsCusp54At (wignerCaustic γp γm) 0) :
    WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 :=
  hpair.order_lowering_cusp54C1 htrans heq hne hw.isCusp54C1At

/-- Theorem 4.1(iii): a $(5/4; +7)$-cusp of $E_{1/2}$ is a $4/3$-cusp of $S$. -/
theorem HasCommonAnglePairAt.order_lowering_cusp54Plus
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (heq : ρp 0 = ρm 0) (hne : ρp 0 ≠ 0)
    (hw : WaveFront.IsCusp54PlusAt (wignerCaustic γp γm) 0) :
    WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 :=
  hpair.order_lowering_cusp54C1 htrans heq hne hw.isCusp54C1At

/-- Theorem 4.1(iii): a $(5/4; -7)$-cusp of $E_{1/2}$ is a $4/3$-cusp of $S$. -/
theorem HasCommonAnglePairAt.order_lowering_cusp54Minus
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (heq : ρp 0 = ρm 0) (hne : ρp 0 ≠ 0)
    (hw : WaveFront.IsCusp54MinusAt (wignerCaustic γp γm) 0) :
    WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 :=
  hpair.order_lowering_cusp54C1 htrans heq hne hw.isCusp54C1At

/-! ### Corollary 4.2: Source-Cusp Order Lowering ($\rho_+(0) = 0, \rho_-(0) \neq 0$) -/

/-- Analytic order-lowering lemma at a singular source branch: if $\rho_-(0) \neq 0$ and
$\rho_+$ has finite vanishing order $m \ge 1$ at $0$, then $\mathcal{J}_\rho$ has exact vanishing
order $m - 1$ at $0$. -/
theorem hasVanishingOrderAt_radiusWronskian_of_left {ρp ρm : ℝ → ℝ} {m : ℕ}
    (hp : ContDiffAt ℝ ∞ ρp 0) (hm_cd : ContDiffAt ℝ ∞ ρm 0) (hm0 : ρm 0 ≠ 0) (hm : 1 ≤ m)
    (hord : ContDiff.HasVanishingOrderAt ρp 0 m) :
    ContDiff.HasVanishingOrderAt (radiusWronskian ρp ρm) 0 (m - 1) := by
  have heq : radiusWronskian ρp ρm = fun u ↦ -ρm u * deriv ρp u + deriv ρm u * ρp u := by
    funext u
    rw [radiusWronskian_apply]
    ring
  rw [heq]
  exact hasVanishingOrderAt_wronskian_aux hm_cd hp hm0 hm hord

/-- **Corollary 4.2 (Source-cusp order lowering)**: under chord transversality,
$\rho_+(0) = 0$, and $\rho_-(0) \neq 0$, if $\rho_+$ vanishes to order $m \ge 1$ at $0$, then
$S(0) = \gamma_+(0)$ and both $\mathcal{J}_\rho$ and the CSS signed speed $\sigma$ vanish to
order $m - 1$ at $0$. -/
theorem HasCommonAnglePairAt.source_cusp_lowering
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ} {m : ℕ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hp0 : ρp 0 = 0) (hm0 : ρm 0 ≠ 0)
    (hm : 1 ≤ m) (hord : ContDiff.HasVanishingOrderAt ρp 0 m) :
    cssCurve γp γm ρp ρm 0 = γp 0 ∧
      ContDiff.HasVanishingOrderAt (radiusWronskian ρp ρm) 0 (m - 1) ∧
      ContDiff.HasVanishingOrderAt (cssSignedSpeed γp γm ρp ρm θ₀) 0 (m - 1) := by
  have hp : ContDiffAt ℝ ∞ ρp 0 := (hasCommonAnglePairAt_iff.mp hpair).2.2.1
  have hm_cd : ContDiffAt ℝ ∞ ρm 0 := (hasCommonAnglePairAt_iff.mp hpair).2.2.2.1
  have hsum : radiusSum ρp ρm 0 ≠ 0 := by rw [radiusSum_apply, hp0, zero_add]; exact hm0
  have hdiv : ρm 0 / radiusSum ρp ρm 0 = 1 := by
    rw [radiusSum_apply, hp0, zero_add, div_self hm0]
  have hpt : cssCurve γp γm ρp ρm 0 = γp 0 := by
    rw [cssCurve_apply, chordVec_apply, hdiv, one_smul]
    abel
  have hJ := hasVanishingOrderAt_radiusWronskian_of_left hp hm_cd hm0 hm hord
  have hσ := (hpair.hasVanishingOrderAt_cssSignedSpeed_iff htrans hsum).mpr hJ
  exact ⟨hpt, hJ, hσ⟩

/-- Corollary 4.2: a $3/2$-cusp of $\gamma_+$ with $\rho_-(0) \neq 0$ gives a regular point of
$S$. -/
theorem HasCommonAnglePairAt.source_cusp_lowering_cusp32
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hp0 : ρp 0 = 0) (hm0 : ρm 0 ≠ 0)
    (hγ : WaveFront.IsCusp32At γp 0) :
    WaveFront.IsRegularCurveAt (cssCurve γp γm ρp ρm) 0 := by
  have hord := hpair.left_hasAngularParamAt.isCusp32At_iff_vanishingOrder.mp hγ
  have hlow := hpair.source_cusp_lowering htrans hp0 hm0 (m := 1) le_rfl hord
  have hsum : radiusSum ρp ρm 0 ≠ 0 := by rw [radiusSum_apply, hp0, zero_add]; exact hm0
  have hJ0 : radiusWronskian ρp ρm 0 ≠ 0 := by
    simpa [iteratedDeriv_zero] using hlow.2.1.iteratedDeriv_ne_zero
  exact (hpair.cssCurve_isRegularCurveAt_iff htrans hsum).mpr hJ0

/-- Corollary 4.2: a $4/3$-cusp of $\gamma_+$ with $\rho_-(0) \neq 0$ gives a $3/2$-cusp of
$S$. -/
theorem HasCommonAnglePairAt.source_cusp_lowering_cusp43
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hp0 : ρp 0 = 0) (hm0 : ρm 0 ≠ 0)
    (hγ : WaveFront.IsCusp43At γp 0) :
    WaveFront.IsCusp32At (cssCurve γp γm ρp ρm) 0 := by
  have hord := hpair.left_hasAngularParamAt.isCusp43At_iff_vanishingOrder.mp hγ
  have hlow := hpair.source_cusp_lowering htrans hp0 hm0 (m := 2) (by decide) hord
  have hsum : radiusSum ρp ρm 0 ≠ 0 := by rw [radiusSum_apply, hp0, zero_add]; exact hm0
  exact (hpair.cssCurve_isCusp32At_iff_vanishingOrder htrans hsum).mpr hlow.2.1

/-- Corollary 4.2 ($C^1$ form): a front-type $C^1$ $(4, 5)$-cusp of $\gamma_+$ with
$\rho_-(0) \neq 0$ gives a $4/3$-cusp of $S$. -/
theorem HasCommonAnglePairAt.source_cusp_lowering_cusp54C1
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hp0 : ρp 0 = 0) (hm0 : ρm 0 ≠ 0)
    (hγ : WaveFront.IsCusp54C1At γp 0) :
    WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 := by
  have hord := hpair.left_hasAngularParamAt.isCusp54C1At_iff_vanishingOrder.mp hγ
  have hlow := hpair.source_cusp_lowering htrans hp0 hm0 (m := 3) (by decide) hord
  have hsum : radiusSum ρp ρm 0 ≠ 0 := by rw [radiusSum_apply, hp0, zero_add]; exact hm0
  exact (hpair.cssCurve_isCusp43At_iff_vanishingOrder htrans hsum).mpr hlow.2.1

/-- Corollary 4.2: a smooth $5/4$-cusp of $\gamma_+$ with $\rho_-(0) \neq 0$ gives a $4/3$-cusp
of $S$. -/
theorem HasCommonAnglePairAt.source_cusp_lowering_cusp54
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hp0 : ρp 0 = 0) (hm0 : ρm 0 ≠ 0)
    (hγ : WaveFront.IsCusp54At γp 0) :
    WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 :=
  hpair.source_cusp_lowering_cusp54C1 htrans hp0 hm0 hγ.isCusp54C1At

/-- Corollary 4.2: a $(5/4; +7)$-cusp of $\gamma_+$ with $\rho_-(0) \neq 0$ gives a $4/3$-cusp of
$S$. -/
theorem HasCommonAnglePairAt.source_cusp_lowering_cusp54Plus
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hp0 : ρp 0 = 0) (hm0 : ρm 0 ≠ 0)
    (hγ : WaveFront.IsCusp54PlusAt γp 0) :
    WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 :=
  hpair.source_cusp_lowering_cusp54C1 htrans hp0 hm0 hγ.isCusp54C1At

/-- Corollary 4.2: a $(5/4; -7)$-cusp of $\gamma_+$ with $\rho_-(0) \neq 0$ gives a $4/3$-cusp of
$S$. -/
theorem HasCommonAnglePairAt.source_cusp_lowering_cusp54Minus
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hp0 : ρp 0 = 0) (hm0 : ρm 0 ≠ 0)
    (hγ : WaveFront.IsCusp54MinusAt γp 0) :
    WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 :=
  hpair.source_cusp_lowering_cusp54C1 htrans hp0 hm0 hγ.isCusp54C1At

/-! ### Remark 4.5: Oval Order Drop and Simple-Zeros Reduction -/

/-- Translating an antipodal pair on a smooth strictly convex oval to `0` produces an angularly
regular parallel pair at base angle `u₀` with transverse chord. -/
theorem IsSmoothStrictlyConvexOval.hasCommonAnglePairAt_shift {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ) (u₀ : ℝ) :
    HasCommonAnglePairAt (fun u ↦ γ (u₀ + u)) (fun u ↦ γ (u₀ + u + Real.pi))
      (fun u ↦ ρ (u₀ + u)) (fun u ↦ ρ (u₀ + u + Real.pi)) u₀ ∧
      IsTransverseChordAt (fun u ↦ γ (u₀ + u)) (fun u ↦ γ (u₀ + u + Real.pi)) u₀ 0 := by
  have hOval' := isSmoothStrictlyConvexOval_iff.mp hOval
  have hshift : ContDiff ℝ ∞ (fun u : ℝ ↦ u₀ + u) := contDiff_const.add contDiff_id
  have hshift_pi : ContDiff ℝ ∞ (fun u : ℝ ↦ u₀ + u + Real.pi) := hshift.add contDiff_const
  refine ⟨hasCommonAnglePairAt_iff.mpr ⟨(hOval'.1.comp hshift).contDiffAt,
    (hOval'.1.comp hshift_pi).contDiffAt, (hOval'.2.1.comp hshift).contDiffAt,
    (hOval'.2.1.comp hshift_pi).contDiffAt, ?_, ?_⟩, ?_⟩
  · refine Eventually.of_forall fun u ↦ ?_
    have hd := (hOval.hasDerivAt (u₀ + u)).scomp u ((hasDerivAt_id u).const_add u₀)
    simpa [Function.comp_def, add_comm u₀ u] using hd.deriv
  · refine Eventually.of_forall fun u ↦ ?_
    have hd := (hOval.hasDerivAt (u₀ + u + Real.pi)).scomp u
      (((hasDerivAt_id u).const_add u₀).add_const Real.pi)
    have htang : unitTangent (u₀ + u + Real.pi) = -unitTangent (u + u₀) := by
      rw [add_comm u₀ u, unitTangent_add_pi]
    simpa [Function.comp_def, htang, smul_neg, neg_smul] using hd.deriv
  · rw [isTransverseChordAt_iff, zero_add]
    have htr := isTransverseChordAt_iff.mp (hOval.isTransverseChordAt u₀)
    simpa [chordVec_apply, add_zero] using htr

private lemma oval_shift_wigner_eq_comp (γ : ℝ → ℝ²) (u₀ : ℝ) :
    wignerCaustic (fun u ↦ γ (u₀ + u)) (fun u ↦ γ (u₀ + u + Real.pi)) =
      wignerCaustic γ (fun s ↦ γ (s + Real.pi)) ∘ (fun u ↦ u₀ + u) := by
  funext u
  simp [wignerCaustic_apply, add_assoc]

private lemma oval_shift_css_eq_comp (γ : ℝ → ℝ²) (ρ : ℝ → ℝ) (u₀ : ℝ) :
    cssCurve (fun u ↦ γ (u₀ + u)) (fun u ↦ γ (u₀ + u + Real.pi))
        (fun u ↦ ρ (u₀ + u)) (fun u ↦ ρ (u₀ + u + Real.pi)) =
      cssCurve γ (fun s ↦ γ (s + Real.pi)) ρ (fun s ↦ ρ (s + Real.pi)) ∘
        (fun u ↦ u₀ + u) := by
  funext u
  simp [cssCurve_apply, chordVec_apply, radiusSum_apply, add_assoc]

/-- Remark 4.5: at any zero `u₀` of `ovalLogRatio ρ` on a smooth strictly convex oval, the
Wigner caustic and centre symmetry set share the same midpoint `E_{1/2}(u₀) = S(u₀)`. -/
theorem IsSmoothStrictlyConvexOval.wigner_eq_css_at_zero {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ) {u₀ : ℝ} (hF : ovalLogRatio ρ u₀ = 0) :
    wignerCaustic γ (fun s ↦ γ (s + Real.pi)) u₀ =
      cssCurve γ (fun s ↦ γ (s + Real.pi)) ρ (fun s ↦ ρ (s + Real.pi)) u₀ := by
  have hOval' := isSmoothStrictlyConvexOval_iff.mp hOval
  have heq : ρ (u₀ + 0) = ρ (u₀ + 0 + Real.pi) := by
    simpa using (ovalLogRatio_eq_zero_iff hOval'.2.2.2.2 u₀).mp hF
  have hne : ρ (u₀ + 0) ≠ 0 := ne_of_gt (hOval'.2.2.2.2 (u₀ + 0))
  have hco := (wignerCaustic_eq_cssCurve_of_eq_radii
    (γp := fun u ↦ γ (u₀ + u)) (γm := fun u ↦ γ (u₀ + u + Real.pi))
    (ρp := fun u ↦ ρ (u₀ + u)) (ρm := fun u ↦ ρ (u₀ + u + Real.pi)) heq hne).2.1
  simpa [wignerCaustic_apply, cssCurve_apply, chordVec_apply, radiusSum_apply] using hco

/-- Remark 4.5: a $4/3$-cusp of the antipodal Wigner caustic on a smooth strictly convex oval
forces a $3/2$-cusp of the centre symmetry set at the same angle `u₀`. -/
theorem IsSmoothStrictlyConvexOval.wigner_cusp43_implies_css_cusp32
    {γ : ℝ → ℝ²} {ρ : ℝ → ℝ} (hOval : IsSmoothStrictlyConvexOval γ ρ) (u₀ : ℝ)
    (hw : WaveFront.IsCusp43At (wignerCaustic γ (fun s ↦ γ (s + Real.pi))) u₀) :
    WaveFront.IsCusp32At
      (cssCurve γ (fun s ↦ γ (s + Real.pi)) ρ (fun s ↦ ρ (s + Real.pi))) u₀ := by
  have hOval' := isSmoothStrictlyConvexOval_iff.mp hOval
  obtain ⟨hpair, htrans⟩ := hOval.hasCommonAnglePairAt_shift u₀
  let τ : ℝ → ℝ := fun u ↦ u₀ + u
  have hτ_cd : ContDiffAt ℝ ∞ τ 0 := contDiffAt_const.add contDiffAt_id
  have hτ' : deriv τ 0 ≠ 0 := by
    have hd : deriv τ 0 = 1 := ((hasDerivAt_id (0 : ℝ)).const_add u₀).deriv
    rw [hd]
    exact one_ne_zero
  have hw0 : WaveFront.IsCusp43At
      (wignerCaustic (fun u ↦ γ (u₀ + u)) (fun u ↦ γ (u₀ + u + Real.pi))) 0 := by
    rw [oval_shift_wigner_eq_comp]
    exact (WaveFront.IsCusp43At.comp_reparam hτ_cd hτ').mpr (by simpa [τ] using hw)
  have heq : ρ (u₀ + 0) = ρ (u₀ + 0 + Real.pi) := by
    have hΔ := (hpair.wignerCaustic_isCusp43At_iff.mp hw0).1
    rw [radiusDiff_apply] at hΔ
    linarith
  have hne : ρ (u₀ + 0) ≠ 0 := ne_of_gt (hOval'.2.2.2.2 (u₀ + 0))
  have hs0 := hpair.order_lowering_cusp43 htrans heq hne hw0
  rw [oval_shift_css_eq_comp] at hs0
  simpa [τ] using (WaveFront.IsCusp32At.comp_reparam hτ_cd hτ').mp hs0

/-- Remark 4.5: a $C^1$ $(4, 5)$-cusp of the antipodal Wigner caustic on a smooth strictly convex
oval forces a $4/3$-cusp of the centre symmetry set at the same angle `u₀`. -/
theorem IsSmoothStrictlyConvexOval.wigner_cusp54C1_implies_css_cusp43
    {γ : ℝ → ℝ²} {ρ : ℝ → ℝ} (hOval : IsSmoothStrictlyConvexOval γ ρ) (u₀ : ℝ)
    (hw : WaveFront.IsCusp54C1At (wignerCaustic γ (fun s ↦ γ (s + Real.pi))) u₀) :
    WaveFront.IsCusp43At
      (cssCurve γ (fun s ↦ γ (s + Real.pi)) ρ (fun s ↦ ρ (s + Real.pi))) u₀ := by
  have hOval' := isSmoothStrictlyConvexOval_iff.mp hOval
  obtain ⟨hpair, htrans⟩ := hOval.hasCommonAnglePairAt_shift u₀
  let τ : ℝ → ℝ := fun u ↦ u₀ + u
  have hτ_cd : ContDiffAt ℝ ∞ τ 0 := contDiffAt_const.add contDiffAt_id
  have hτ' : deriv τ 0 ≠ 0 := by
    have hd : deriv τ 0 = 1 := ((hasDerivAt_id (0 : ℝ)).const_add u₀).deriv
    rw [hd]
    exact one_ne_zero
  have hw0 : WaveFront.IsCusp54C1At
      (wignerCaustic (fun u ↦ γ (u₀ + u)) (fun u ↦ γ (u₀ + u + Real.pi))) 0 := by
    rw [oval_shift_wigner_eq_comp]
    exact (WaveFront.IsCusp54C1At.comp_reparam (hτ_cd.of_le (by simp)) hτ').mpr
      (by simpa [τ] using hw)
  have heq : ρ (u₀ + 0) = ρ (u₀ + 0 + Real.pi) := by
    have hΔ := (hpair.wignerCaustic_isCusp54C1At_iff.mp hw0).1
    rw [radiusDiff_apply] at hΔ
    linarith
  have hne : ρ (u₀ + 0) ≠ 0 := ne_of_gt (hOval'.2.2.2.2 (u₀ + 0))
  have hs0 := hpair.order_lowering_cusp54C1 htrans heq hne hw0
  rw [oval_shift_css_eq_comp] at hs0
  simpa [τ] using (WaveFront.IsCusp43At.comp_reparam hτ_cd hτ').mp hs0

/-- Remark 4.5 (simple-zeros reduction): if every zero of `ovalLogRatio ρ` and every zero of
`deriv (ovalLogRatio ρ)` has vanishing order `1`, then total multiplicities equal zero-set
cardinalities, `#Z_{E_{1/2}} ≤ #Z_{CSS}`, every zero of `F` yields an ordinary `3/2`-cusp of
`E_{1/2}`, and every zero of `F'` yields an ordinary `3/2`-cusp of `S`. -/
theorem IsSmoothStrictlyConvexOval.simple_zeros_cusp_count {γ : ℝ → ℝ²} {ρ : ℝ → ℝ}
    (hOval : IsSmoothStrictlyConvexOval γ ρ)
    (hSimpleW : ∀ u, ovalLogRatio ρ u = 0 → ContDiff.HasVanishingOrderAt (ovalLogRatio ρ) u 1)
    (hSimpleC : ∀ u, deriv (ovalLogRatio ρ) u = 0 →
      ContDiff.HasVanishingOrderAt (deriv (ovalLogRatio ρ)) u 1) :
    ovalWignerTotalOrder ρ = (ovalWignerZeroSet ρ).ncard ∧
      ovalCSSTotalOrder ρ = (ovalCSSZeroSet ρ).ncard ∧
      (ovalWignerZeroSet ρ).ncard ≤ (ovalCSSZeroSet ρ).ncard ∧
      (∀ u, ovalLogRatio ρ u = 0 →
        WaveFront.IsCusp32At (wignerCaustic γ (fun s ↦ γ (s + Real.pi))) u) ∧
      (∀ u, deriv (ovalLogRatio ρ) u = 0 → WaveFront.IsCusp32At
        (cssCurve γ (fun s ↦ γ (s + Real.pi)) ρ (fun s ↦ ρ (s + Real.pi))) u) := by
  have hOval' := isSmoothStrictlyConvexOval_iff.mp hOval
  have hcount := oval_cusp_count hOval (fun u hu ↦ ⟨1, hSimpleW u hu⟩)
    (fun u hu ↦ ⟨1, hSimpleC u hu⟩)
  have hF_cd : ContDiff ℝ ∞ (ovalLogRatio ρ) := contDiff_ovalLogRatio hOval'.2.1 hOval'.2.2.2.2
  have hF_anti : Function.Antiperiodic (ovalLogRatio ρ) Real.pi :=
    ovalLogRatio_antiperiodic hOval.periodic_radius hOval'.2.2.2.2
  have hF'_cd : ContDiff ℝ ∞ (deriv (ovalLogRatio ρ)) := hF_cd.deriv'
  have hF'_anti : Function.Antiperiodic (deriv (ovalLogRatio ρ)) Real.pi :=
    deriv_ovalLogRatio_antiperiodic hOval'.2.1 hOval.periodic_radius hOval'.2.2.2.2
  have hFinW := hcount.1
  have hFinC := hcount.2.1
  have hW_tot : ovalWignerTotalOrder ρ = (ovalWignerZeroSet ρ).ncard := by
    rw [ovalWignerTotalOrder_eq_sum hFinW, Set.ncard_eq_toFinset_card _ hFinW]
    calc (∑ q ∈ hFinW.toFinset, antiperiodicZeroOrder (ovalLogRatio ρ) q)
        = ∑ q ∈ hFinW.toFinset, 1 := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          obtain ⟨u, rfl, hu⟩ := mem_ovalWignerZeroSet_iff.mp (hFinW.mem_toFinset.mp hq)
          exact antiperiodicZeroOrder_eq_of_hasVanishingOrderAt hF_cd hF_anti (hSimpleW u hu)
      _ = hFinW.toFinset.card := by simp
  have hC_tot : ovalCSSTotalOrder ρ = (ovalCSSZeroSet ρ).ncard := by
    rw [ovalCSSTotalOrder_eq_sum hFinC, Set.ncard_eq_toFinset_card _ hFinC]
    calc (∑ q ∈ hFinC.toFinset, antiperiodicZeroOrder (deriv (ovalLogRatio ρ)) q)
        = ∑ q ∈ hFinC.toFinset, 1 := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          obtain ⟨u, rfl, hu⟩ := mem_ovalCSSZeroSet_iff.mp (hFinC.mem_toFinset.mp hq)
          exact antiperiodicZeroOrder_eq_of_hasVanishingOrderAt hF'_cd hF'_anti (hSimpleC u hu)
      _ = hFinC.toFinset.card := by simp
  refine ⟨hW_tot, hC_tot, hcount.2.2.1, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨hpair, _⟩ := hOval.hasCommonAnglePairAt_shift u
    let τ : ℝ → ℝ := fun s ↦ u + s
    have hτ_cd : ContDiffAt ℝ ∞ τ 0 := contDiffAt_const.add contDiffAt_id
    have hτ' : deriv τ 0 ≠ 0 := by
      have hd : deriv τ 0 = 1 := ((hasDerivAt_id (0 : ℝ)).const_add u).deriv
      rw [hd]
      exact one_ne_zero
    have hsp := (hasVanishingOrderAt_ovalLogRatio_iff_wignerSignedSpeed hOval u 1).mp
      (hSimpleW u hu)
    have hsp_cd : ContDiffAt ℝ ∞ (ovalWignerSignedSpeed ρ) (τ 0) := by
      rw [ovalWignerSignedSpeed_def, radiusDiff_def]
      exact (contDiff_const.mul (hOval'.2.1.sub
        (hOval'.2.1.comp (contDiff_id.add contDiff_const)))).contDiffAt
    have hsp0 : ContDiff.HasVanishingOrderAt (ovalWignerSignedSpeed ρ ∘ τ) 0 1 :=
      (ContDiff.HasVanishingOrderAt.comp_diffeo hsp_cd hτ_cd hτ').mpr (by simpa [τ] using hsp)
    have hΔ_eq : (fun s ↦ ((1 : ℝ) / 2) * radiusDiff (fun t ↦ ρ (u + t))
        (fun t ↦ ρ (u + t + Real.pi)) s) = ovalWignerSignedSpeed ρ ∘ τ := by
      funext s
      simp [ovalWignerSignedSpeed_apply, radiusDiff_apply, τ, add_assoc]
    have hΔ0 : ContDiff.HasVanishingOrderAt
        (radiusDiff (fun t ↦ ρ (u + t)) (fun t ↦ ρ (u + t + Real.pi))) 0 1 := by
      have hfac : radiusDiff (fun t ↦ ρ (u + t)) (fun t ↦ ρ (u + t + Real.pi)) =
          fun s ↦ (2 : ℝ) * (ovalWignerSignedSpeed ρ ∘ τ) s := by
        funext s
        rw [← hΔ_eq]
        ring
      rw [hfac]
      exact hsp0.const_mul (by norm_num)
    have hw0 := hpair.wignerCaustic_isCusp32At_iff_vanishingOrder.mpr hΔ0
    rw [oval_shift_wigner_eq_comp] at hw0
    simpa [τ] using (WaveFront.IsCusp32At.comp_reparam hτ_cd hτ').mp hw0
  · obtain ⟨hpair, htrans⟩ := hOval.hasCommonAnglePairAt_shift u
    let τ : ℝ → ℝ := fun s ↦ u + s
    have hτ_cd : ContDiffAt ℝ ∞ τ 0 := contDiffAt_const.add contDiffAt_id
    have hτ' : deriv τ 0 ≠ 0 := by
      have hd : deriv τ 0 = 1 := ((hasDerivAt_id (0 : ℝ)).const_add u).deriv
      rw [hd]
      exact one_ne_zero
    have hJu := (hasVanishingOrderAt_deriv_ovalLogRatio_iff_cssSignedSpeed hOval u 1).1.mp
      (hSimpleC u hu)
    have hρπ_cd : ContDiff ℝ ∞ (fun t ↦ ρ (t + Real.pi)) :=
      hOval'.2.1.comp (contDiff_id.add contDiff_const)
    have hJ_cd : ContDiffAt ℝ ∞ (radiusWronskian ρ (fun t ↦ ρ (t + Real.pi))) u := by
      rw [radiusWronskian_def]
      exact ((hOval'.2.1.mul hρπ_cd.deriv').sub (hρπ_cd.mul hOval'.2.1.deriv')).contDiffAt
    have hJ0_comp : ContDiff.HasVanishingOrderAt
        (radiusWronskian ρ (fun t ↦ ρ (t + Real.pi)) ∘ τ) 0 1 :=
      (ContDiff.HasVanishingOrderAt.comp_diffeo (by simpa [τ] using hJ_cd) hτ_cd hτ').mpr
        (by simpa [τ] using hJu)
    have hJ_eq : (radiusWronskian ρ (fun t ↦ ρ (t + Real.pi)) ∘ τ) =
        radiusWronskian (fun t ↦ ρ (u + t)) (fun t ↦ ρ (u + t + Real.pi)) := by
      funext s
      have hd1 : deriv (fun t ↦ ρ (u + t)) s = deriv ρ (u + s) := by
        have h := ((hOval'.2.1.differentiable (by simp) (u + s)).hasDerivAt.comp s
          ((hasDerivAt_id s).const_add u)).deriv
        simpa [Function.comp_def, mul_one] using h
      have hd2 : deriv (fun t ↦ ρ (u + t + Real.pi)) s =
          deriv (fun t ↦ ρ (t + Real.pi)) (u + s) := by
        have hcomp : (fun t ↦ ρ (u + t + Real.pi)) =
            (fun t ↦ ρ (t + Real.pi)) ∘ (fun t ↦ u + t) := by
          funext t
          simp [add_assoc]
        rw [hcomp]
        have h := ((hρπ_cd.differentiable (by simp) (u + s)).hasDerivAt.comp s
          ((hasDerivAt_id s).const_add u)).deriv
        simpa [Function.comp_def, mul_one] using h
      simp only [Function.comp_apply, τ, radiusWronskian_apply, hd1, hd2]
    have hJ0 : ContDiff.HasVanishingOrderAt
        (radiusWronskian (fun t ↦ ρ (u + t)) (fun t ↦ ρ (u + t + Real.pi))) 0 1 := by
      rwa [← hJ_eq]
    have hsum : radiusSum (fun t ↦ ρ (u + t)) (fun t ↦ ρ (u + t + Real.pi)) 0 ≠ 0 := by
      simpa [radiusSum_apply] using ne_of_gt (hOval.radiusSum_pos u)
    have hs0 := (hpair.cssCurve_isCusp32At_iff_vanishingOrder htrans hsum).mpr hJ0
    rw [oval_shift_css_eq_comp] at hs0
    simpa [τ] using (WaveFront.IsCusp32At.comp_reparam hτ_cd hτ').mp hs0

/-! ### Concrete Non-Vacuity Witnesses for Sections 2–4 -/

private lemma contDiff_integral_unitTangent {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (fun u ↦ ∫ t in (0 : ℝ)..u, ρ t • unitTangent t) ∧
      ∀ u, deriv (fun s ↦ ∫ t in (0 : ℝ)..s, ρ t • unitTangent t) u = ρ u • unitTangent u := by
  let f : ℝ → ℝ² := fun t ↦ ρ t • unitTangent t
  have hf : ContDiff ℝ ∞ f := hρ.smul contDiff_unitTangent
  have hd : ∀ u : ℝ, HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..s, f t) (f u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 u)
      (hf.continuous.stronglyMeasurableAtFilter volume (𝓝 u)) hf.continuous.continuousAt
  have hdiff : Differentiable ℝ (fun s ↦ ∫ t in (0 : ℝ)..s, f t) := fun u ↦
    (hd u).differentiableAt
  have hderiv_eq : deriv (fun s ↦ ∫ t in (0 : ℝ)..s, f t) = f := funext fun u ↦ (hd u).deriv
  exact ⟨contDiff_infty_iff_deriv.mpr ⟨hdiff, hderiv_eq.symm ▸ hf⟩, fun u ↦ (hd u).deriv⟩

private noncomputable def witnessCurvePlus (ρp : ℝ → ℝ) (u : ℝ) : ℝ² :=
  WithLp.toLp 2 ![(0 : ℝ), 1] + ∫ t in (0 : ℝ)..u, ρp t • unitTangent t

private noncomputable def witnessCurveMinus (ρm : ℝ → ℝ) (u : ℝ) : ℝ² :=
  -∫ t in (0 : ℝ)..u, ρm t • unitTangent t

private lemma witness_hasCommonAnglePairAt {ρp ρm : ℝ → ℝ} (hρp : ContDiff ℝ ∞ ρp)
    (hρm : ContDiff ℝ ∞ ρm) :
    HasCommonAnglePairAt (witnessCurvePlus ρp) (witnessCurveMinus ρm) ρp ρm 0 ∧
      IsTransverseChordAt (witnessCurvePlus ρp) (witnessCurveMinus ρm) 0 0 := by
  obtain ⟨hIp, hdIp⟩ := contDiff_integral_unitTangent hρp
  obtain ⟨hIm, hdIm⟩ := contDiff_integral_unitTangent hρm
  have hγp : ContDiff ℝ ∞ (witnessCurvePlus ρp) := contDiff_const.add hIp
  have hγm : ContDiff ℝ ∞ (witnessCurveMinus ρm) := hIm.neg
  refine ⟨hasCommonAnglePairAt_iff.mpr ⟨hγp.contDiffAt, hγm.contDiffAt,
    hρp.contDiffAt, hρm.contDiffAt, ?_, ?_⟩, ?_⟩
  · refine Eventually.of_forall fun u ↦ ?_
    have h1 : deriv (fun s ↦ WithLp.toLp 2 ![(0 : ℝ), 1] +
        ∫ t in (0 : ℝ)..s, ρp t • unitTangent t) u =
        deriv (fun s ↦ ∫ t in (0 : ℝ)..s, ρp t • unitTangent t) u :=
      ((hIp.differentiable (by simp) u).hasDerivAt.const_add
        (WithLp.toLp 2 ![(0 : ℝ), 1])).deriv
    change deriv (fun s ↦ WithLp.toLp 2 ![(0 : ℝ), 1] +
      ∫ t in (0 : ℝ)..s, ρp t • unitTangent t) u = _
    rw [h1, hdIp u, add_zero]
  · refine Eventually.of_forall fun u ↦ ?_
    have h1 : deriv (fun s ↦ -∫ t in (0 : ℝ)..s, ρm t • unitTangent t) u =
        -deriv (fun s ↦ ∫ t in (0 : ℝ)..s, ρm t • unitTangent t) u :=
      ((hIm.differentiable (by simp) u).hasDerivAt.neg).deriv
    change deriv (fun s ↦ -∫ t in (0 : ℝ)..s, ρm t • unitTangent t) u = _
    rw [h1, hdIm u, add_zero, neg_smul]
  · rw [isTransverseChordAt_iff, zero_add, chordVec_apply]
    have hp0 : witnessCurvePlus ρp 0 = WithLp.toLp 2 ![(0 : ℝ), 1] := by
      simp [witnessCurvePlus]
    have hm0 : witnessCurveMinus ρm 0 = 0 := by simp [witnessCurveMinus]
    have ht0 : unitTangent 0 = WithLp.toLp 2 ![(1 : ℝ), 0] := by
      ext i; fin_cases i <;> simp
    rw [hp0, hm0, sub_zero, ht0, det2_toLp]
    norm_num

private lemma cubicQuintic_iteratedDeriv_zero (c : ℝ) :
    (fun u : ℝ ↦ u ^ 3 + c * u ^ 5) 0 = 0 ∧
      deriv (fun u : ℝ ↦ u ^ 3 + c * u ^ 5) 0 = 0 ∧
      iteratedDeriv 2 (fun u : ℝ ↦ u ^ 3 + c * u ^ 5) 0 = 0 ∧
      iteratedDeriv 3 (fun u : ℝ ↦ u ^ 3 + c * u ^ 5) 0 = 6 ∧
      iteratedDeriv 4 (fun u : ℝ ↦ u ^ 3 + c * u ^ 5) 0 = 0 ∧
      iteratedDeriv 5 (fun u : ℝ ↦ u ^ 3 + c * u ^ 5) 0 = 120 * c := by
  have hterm : ∀ k : ℕ, iteratedDeriv k (fun u : ℝ ↦ u ^ 3 + c * u ^ 5) 0 =
      iteratedDeriv k (fun u : ℝ ↦ u ^ 3) 0 + c * iteratedDeriv k (fun u : ℝ ↦ u ^ 5) 0 := by
    intro k
    have h1 : ContDiffAt ℝ k (fun u : ℝ ↦ u ^ 3) 0 := (contDiff_id.pow 3).contDiffAt
    have h2 : ContDiffAt ℝ k (fun u : ℝ ↦ c * u ^ 5) 0 :=
      (contDiff_const.mul (contDiff_id.pow 5)).contDiffAt
    have hadd : iteratedDeriv k (fun u : ℝ ↦ u ^ 3 + c * u ^ 5) 0 =
        iteratedDeriv k (fun u : ℝ ↦ u ^ 3) 0 + iteratedDeriv k (fun u : ℝ ↦ c * u ^ 5) 0 := by
      change iteratedDeriv k ((fun u : ℝ ↦ u ^ 3) + (fun u : ℝ ↦ c * u ^ 5)) 0 = _
      exact iteratedDeriv_add h1 h2
    have hsm : iteratedDeriv k (fun u : ℝ ↦ c * u ^ 5) 0 =
        c * iteratedDeriv k (fun u : ℝ ↦ u ^ 5) 0 := by
      rw [show (fun u : ℝ ↦ c * u ^ 5) = fun u ↦ c • (u ^ 5) from rfl,
        iteratedDeriv_fun_const_smul_field, smul_eq_mul]
    rw [hadd, hsm]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← iteratedDeriv_one, hterm 1, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    norm_num
  · rw [hterm 2, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    norm_num
  · rw [hterm 3, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    norm_num [Nat.factorial]
  · rw [hterm 4, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    norm_num
  · rw [hterm 5, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    norm_num [Nat.factorial]
    ring

private lemma wigner_witness_54_data (c : ℝ) :
    let ρp : ℝ → ℝ := fun u ↦ 1 + u ^ 3 + c * u ^ 5
    let ρm : ℝ → ℝ := fun _ ↦ 1
    let γp := witnessCurvePlus ρp
    let γm := witnessCurveMinus ρm
    HasCommonAnglePairAt γp γm ρp ρm 0 ∧ IsTransverseChordAt γp γm 0 0 ∧
      ρp 0 = ρm 0 ∧ ρp 0 ≠ 0 ∧
      radiusDiff ρp ρm 0 = 0 ∧ deriv (radiusDiff ρp ρm) 0 = 0 ∧
      iteratedDeriv 2 (radiusDiff ρp ρm) 0 = 0 ∧
      iteratedDeriv 3 (radiusDiff ρp ρm) 0 ≠ 0 ∧
      wignerFiveFourInvariant ρp ρm = 86400 - 34560 * c ∧
      WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 := by
  intro ρp ρm γp γm
  have hρp : ContDiff ℝ ∞ ρp :=
    (contDiff_const.add (contDiff_id.pow 3)).add (contDiff_const.mul (contDiff_id.pow 5))
  have hρm : ContDiff ℝ ∞ ρm := contDiff_const
  obtain ⟨hpair, htrans⟩ := witness_hasCommonAnglePairAt hρp hρm
  have heq : ρp 0 = ρm 0 := by simp [ρp, ρm]
  have hne : ρp 0 ≠ 0 := by simp [ρp]
  have hΔ : radiusDiff ρp ρm = fun u : ℝ ↦ u ^ 3 + c * u ^ 5 := by
    funext u
    simp [radiusDiff_apply, ρp, ρm]
    ring
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := cubicQuintic_iteratedDeriv_zero c
  rw [← hΔ] at hd0 hd1 hd2 hd3 hd4 hd5
  have hwC1 : WaveFront.IsCusp54C1At (wignerCaustic γp γm) 0 :=
    hpair.wignerCaustic_isCusp54C1At_iff.mpr ⟨hd0, hd1, hd2, by rw [hd3]; norm_num⟩
  have hQ : wignerFiveFourInvariant ρp ρm = 86400 - 34560 * c := by
    rw [wignerFiveFourInvariant_apply, hd3, hd4, hd5]
    ring
  exact ⟨hpair, htrans, heq, hne, hd0, hd1, hd2, by rw [hd3]; norm_num, hQ,
    hpair.order_lowering_cusp54C1 htrans heq hne hwC1⟩

/-- Non-vacuity witnesses for Theorem 4.1 (and Sections 3–4): explicit angularly regular
parallel pairs with transverse chord and $\rho_+(0) = \rho_-(0) \neq 0$ realizing all five
singularity correspondences:
1. $3/2$-cusp of $E_{1/2}$ at a regular point of $S$;
2. $4/3$-cusp of $E_{1/2}$ at a $3/2$-cusp of $S$;
3. smooth $5/4$-cusp of $E_{1/2}$ at a $4/3$-cusp of $S$;
4. $(5/4; +7)$-cusp of $E_{1/2}$ at a $4/3$-cusp of $S$;
5. $(5/4; -7)$-cusp of $E_{1/2}$ at a $4/3$-cusp of $S$. -/
theorem exists_order_lowering_witnesses :
    (∃ γp γm ρp ρm,
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧ IsTransverseChordAt γp γm 0 0 ∧
        ρp 0 = ρm 0 ∧ ρp 0 ≠ 0 ∧
        WaveFront.IsCusp32At (wignerCaustic γp γm) 0 ∧
        WaveFront.IsRegularCurveAt (cssCurve γp γm ρp ρm) 0) ∧
    (∃ γp γm ρp ρm,
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧ IsTransverseChordAt γp γm 0 0 ∧
        ρp 0 = ρm 0 ∧ ρp 0 ≠ 0 ∧
        WaveFront.IsCusp43At (wignerCaustic γp γm) 0 ∧
        WaveFront.IsCusp32At (cssCurve γp γm ρp ρm) 0) ∧
    (∃ γp γm ρp ρm,
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧ IsTransverseChordAt γp γm 0 0 ∧
        ρp 0 = ρm 0 ∧ ρp 0 ≠ 0 ∧
        WaveFront.IsCusp54At (wignerCaustic γp γm) 0 ∧
        WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0) ∧
    (∃ γp γm ρp ρm,
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧ IsTransverseChordAt γp γm 0 0 ∧
        ρp 0 = ρm 0 ∧ ρp 0 ≠ 0 ∧
        WaveFront.IsCusp54PlusAt (wignerCaustic γp γm) 0 ∧
        WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0) ∧
    (∃ γp γm ρp ρm,
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧ IsTransverseChordAt γp γm 0 0 ∧
        ρp 0 = ρm 0 ∧ ρp 0 ≠ 0 ∧
        WaveFront.IsCusp54MinusAt (wignerCaustic γp γm) 0 ∧
        WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let ρp : ℝ → ℝ := fun u ↦ 1 + u
    let ρm : ℝ → ℝ := fun _ ↦ 1
    obtain ⟨hpair, htrans⟩ := witness_hasCommonAnglePairAt (ρp := ρp) (ρm := ρm)
      (contDiff_const.add contDiff_id) contDiff_const
    have heq : ρp 0 = ρm 0 := by simp [ρp, ρm]
    have hne : ρp 0 ≠ 0 := by simp [ρp]
    have hΔ : radiusDiff ρp ρm = fun u : ℝ ↦ u := by
      funext u; simp [radiusDiff_apply, ρp, ρm]
    have hw : WaveFront.IsCusp32At (wignerCaustic (witnessCurvePlus ρp) (witnessCurveMinus ρm))
        0 := by
      rw [hpair.wignerCaustic_isCusp32At_iff, hΔ]
      exact ⟨rfl, by simp⟩
    exact ⟨witnessCurvePlus ρp, witnessCurveMinus ρm, ρp, ρm, hpair, htrans, heq, hne, hw,
      hpair.order_lowering_cusp32 htrans heq hne hw⟩
  · let ρp : ℝ → ℝ := fun u ↦ 1 + u ^ 2
    let ρm : ℝ → ℝ := fun _ ↦ 1
    obtain ⟨hpair, htrans⟩ := witness_hasCommonAnglePairAt (ρp := ρp) (ρm := ρm)
      (contDiff_const.add (contDiff_id.pow 2)) contDiff_const
    have heq : ρp 0 = ρm 0 := by simp [ρp, ρm]
    have hne : ρp 0 ≠ 0 := by simp [ρp]
    have hΔ : radiusDiff ρp ρm = fun u : ℝ ↦ u ^ 2 := by
      funext u; simp [radiusDiff_apply, ρp, ρm]
    have hw : WaveFront.IsCusp43At (wignerCaustic (witnessCurvePlus ρp) (witnessCurveMinus ρm))
        0 := by
      rw [hpair.wignerCaustic_isCusp43At_iff_vanishingOrder, hΔ]
      exact ContDiff.hasVanishingOrderAt_pow_zero 2
    exact ⟨witnessCurvePlus ρp, witnessCurveMinus ρm, ρp, ρm, hpair, htrans, heq, hne, hw,
      hpair.order_lowering_cusp43 htrans heq hne hw⟩
  · obtain ⟨hpair, htrans, heq, hne, hd0, hd1, hd2, hd3, hQ, hS⟩ :=
      wigner_witness_54_data (5 / 2 : ℝ)
    have hw := (hpair.wignerCaustic_isCusp54_smooth_iff hd0 hd1 hd2 hd3).1.mpr (by linarith [hQ])
    exact ⟨_, _, _, _, hpair, htrans, heq, hne, hw, hS⟩
  · obtain ⟨hpair, htrans, heq, hne, hd0, hd1, hd2, hd3, hQ, hS⟩ :=
      wigner_witness_54_data (0 : ℝ)
    have hw := (hpair.wignerCaustic_isCusp54_smooth_iff hd0 hd1 hd2 hd3).2.1.mpr
      (by linarith [hQ])
    exact ⟨_, _, _, _, hpair, htrans, heq, hne, hw, hS⟩
  · obtain ⟨hpair, htrans, heq, hne, hd0, hd1, hd2, hd3, hQ, hS⟩ :=
      wigner_witness_54_data (3 : ℝ)
    have hw := (hpair.wignerCaustic_isCusp54_smooth_iff hd0 hd1 hd2 hd3).2.2.mpr
      (by linarith [hQ])
    exact ⟨_, _, _, _, hpair, htrans, heq, hne, hw, hS⟩

private lemma source_witness_54_data (c : ℝ) :
    let ρp : ℝ → ℝ := fun u ↦ u ^ 3 + c * u ^ 5
    let ρm : ℝ → ℝ := fun _ ↦ 1
    let γp := witnessCurvePlus ρp
    let γm := witnessCurveMinus ρm
    HasCommonAnglePairAt γp γm ρp ρm 0 ∧ IsTransverseChordAt γp γm 0 0 ∧
      ρp 0 = 0 ∧ ρm 0 ≠ 0 ∧
      ρp 0 = 0 ∧ deriv ρp 0 = 0 ∧ iteratedDeriv 2 ρp 0 = 0 ∧ iteratedDeriv 3 ρp 0 ≠ 0 ∧
      universalFiveFourInvariant ρp = 86400 - 34560 * c ∧
      WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 := by
  intro ρp ρm γp γm
  have hρp : ContDiff ℝ ∞ ρp :=
    (contDiff_id.pow 3).add (contDiff_const.mul (contDiff_id.pow 5))
  have hρm : ContDiff ℝ ∞ ρm := contDiff_const
  obtain ⟨hpair, htrans⟩ := witness_hasCommonAnglePairAt hρp hρm
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := cubicQuintic_iteratedDeriv_zero c
  have hp0 : ρp 0 = 0 := hd0
  have hm0 : ρm 0 ≠ 0 := by simp [ρm]
  have hγC1 : WaveFront.IsCusp54C1At γp 0 :=
    hpair.left_hasAngularParamAt.isCusp54C1At_iff.mpr ⟨hd0, hd1, hd2, by rw [hd3]; norm_num⟩
  have hQ : universalFiveFourInvariant ρp = 86400 - 34560 * c := by
    rw [universalFiveFourInvariant_apply, hd3, hd4, hd5]
    ring
  exact ⟨hpair, htrans, hp0, hm0, hd0, hd1, hd2, by rw [hd3]; norm_num, hQ,
    hpair.source_cusp_lowering_cusp54C1 htrans hp0 hm0 hγC1⟩

/-- Non-vacuity witnesses for Corollary 4.2 (and Sections 2 and 4): explicit angularly regular
parallel pairs with transverse chord, $\rho_+(0) = 0$, and $\rho_-(0) \neq 0$ realizing a
regular point, $3/2$-cusp, and $4/3$-cusp of $S$ from $3/2$-, $4/3$-, $5/4$-, $(5/4; +7)$-, and
$(5/4; -7)$-cusps of $\gamma_+$. -/
theorem exists_source_cusp_lowering_witnesses :
    (∃ γp γm ρp ρm,
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧ IsTransverseChordAt γp γm 0 0 ∧
        ρp 0 = 0 ∧ ρm 0 ≠ 0 ∧
        WaveFront.IsCusp32At γp 0 ∧ WaveFront.IsRegularCurveAt (cssCurve γp γm ρp ρm) 0) ∧
    (∃ γp γm ρp ρm,
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧ IsTransverseChordAt γp γm 0 0 ∧
        ρp 0 = 0 ∧ ρm 0 ≠ 0 ∧
        WaveFront.IsCusp43At γp 0 ∧ WaveFront.IsCusp32At (cssCurve γp γm ρp ρm) 0) ∧
    (∃ γp γm ρp ρm,
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧ IsTransverseChordAt γp γm 0 0 ∧
        ρp 0 = 0 ∧ ρm 0 ≠ 0 ∧
        WaveFront.IsCusp54At γp 0 ∧ WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0) ∧
    (∃ γp γm ρp ρm,
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧ IsTransverseChordAt γp γm 0 0 ∧
        ρp 0 = 0 ∧ ρm 0 ≠ 0 ∧
        WaveFront.IsCusp54PlusAt γp 0 ∧ WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0) ∧
    (∃ γp γm ρp ρm,
      HasCommonAnglePairAt γp γm ρp ρm 0 ∧ IsTransverseChordAt γp γm 0 0 ∧
        ρp 0 = 0 ∧ ρm 0 ≠ 0 ∧
        WaveFront.IsCusp54MinusAt γp 0 ∧ WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let ρp : ℝ → ℝ := fun u ↦ u
    let ρm : ℝ → ℝ := fun _ ↦ 1
    obtain ⟨hpair, htrans⟩ := witness_hasCommonAnglePairAt (ρp := ρp) (ρm := ρm)
      contDiff_id contDiff_const
    have hp0 : ρp 0 = 0 := rfl
    have hm0 : ρm 0 ≠ 0 := one_ne_zero
    have hγ : WaveFront.IsCusp32At (witnessCurvePlus ρp) 0 :=
      hpair.left_hasAngularParamAt.isCusp32At_iff.mpr ⟨rfl, by simp [ρp]⟩
    exact ⟨witnessCurvePlus ρp, witnessCurveMinus ρm, ρp, ρm, hpair, htrans, hp0, hm0, hγ,
      hpair.source_cusp_lowering_cusp32 htrans hp0 hm0 hγ⟩
  · let ρp : ℝ → ℝ := fun u ↦ u ^ 2
    let ρm : ℝ → ℝ := fun _ ↦ 1
    obtain ⟨hpair, htrans⟩ := witness_hasCommonAnglePairAt (ρp := ρp) (ρm := ρm)
      (contDiff_id.pow 2) contDiff_const
    have hp0 : ρp 0 = 0 := by simp [ρp]
    have hm0 : ρm 0 ≠ 0 := one_ne_zero
    have hγ : WaveFront.IsCusp43At (witnessCurvePlus ρp) 0 :=
      hpair.left_hasAngularParamAt.isCusp43At_iff_vanishingOrder.mpr
        (ContDiff.hasVanishingOrderAt_pow_zero 2)
    exact ⟨witnessCurvePlus ρp, witnessCurveMinus ρm, ρp, ρm, hpair, htrans, hp0, hm0, hγ,
      hpair.source_cusp_lowering_cusp43 htrans hp0 hm0 hγ⟩
  · obtain ⟨hpair, htrans, hp0, hm0, hd0, hd1, hd2, hd3, hQ, hS⟩ :=
      source_witness_54_data (5 / 2 : ℝ)
    have hγ := (hpair.left_hasAngularParamAt.isCusp54At_iff hd0 hd1 hd2 hd3).mpr
      (by linarith [hQ])
    exact ⟨_, _, _, _, hpair, htrans, hp0, hm0, hγ, hS⟩
  · obtain ⟨hpair, htrans, hp0, hm0, hd0, hd1, hd2, hd3, hQ, hS⟩ :=
      source_witness_54_data (0 : ℝ)
    have hγ := (hpair.left_hasAngularParamAt.isCusp54PlusAt_iff hd0 hd1 hd2 hd3).mpr
      (by linarith [hQ])
    exact ⟨_, _, _, _, hpair, htrans, hp0, hm0, hγ, hS⟩
  · obtain ⟨hpair, htrans, hp0, hm0, hd0, hd1, hd2, hd3, hQ, hS⟩ :=
      source_witness_54_data (3 : ℝ)
    have hγ := (hpair.left_hasAngularParamAt.isCusp54MinusAt_iff hd0 hd1 hd2 hd3).mpr
      (by linarith [hQ])
    exact ⟨_, _, _, _, hpair, htrans, hp0, hm0, hγ, hS⟩

end Papers.arxiv_2609_14653
