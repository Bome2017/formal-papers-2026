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

public import PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Axisymmetric Swirl Definitions, Weighted Measure, and Integration by Parts

Foundational definitions and meridional calculus for the power-weighted swirl energy analysis on
the open meridional half-plane $(0, \infty) \times \mathbb{R}$, built on the canonical cylindrical
operators `TauCeti.PDE.meridionalHalfPlane`, `TauCeti.PDE.partialRho`, `TauCeti.PDE.partialZ`,
`TauCeti.PDE.IsAxisymmetricDivergenceFreeAt`, and `TauCeti.PDE.gradShafranovOp`.

## Main declarations

* `Papers.arxiv_2605_01875.meridionalMeasure`: power-weighted measure
  $d\mu_\alpha = r^\alpha\,dr\,dz$ on `TauCeti.PDE.meridionalHalfPlane`.
* `Papers.arxiv_2605_01875.gradSq2D`, `Papers.arxiv_2605_01875.besselLaplacian5`,
  `Papers.arxiv_2605_01875.weightedDiv`: squared meridional gradient, five-dimensional Bessel
  Laplacian $\Delta_5$, and $\mu_\alpha$-weighted divergence.
* `Papers.arxiv_2605_01875.swirlCirculation`, `Papers.arxiv_2605_01875.radialStrain`,
  `Papers.arxiv_2605_01875.axialCircDeriv`, `Papers.arxiv_2605_01875.halfPower`,
  `Papers.arxiv_2605_01875.posPart`, `Papers.arxiv_2605_01875.negPart`: axisymmetric flow
  variables $\Gamma = r^2 F$, $U = u^r / r$, $W = \Gamma_z / r$, $H = |F|^{p/2}$, $U_\pm$.
* `Papers.arxiv_2605_01875.swirlEnergy`, `Papers.arxiv_2605_01875.diffusionForm`,
  `Papers.arxiv_2605_01875.coercivityGap`: weighted swirl energy $Z_{\alpha, p}$, full diffusion
  form $\mathcal{D}_{\alpha, p}$, and sharp coercive gap $c_{\alpha, p}$.
* `Papers.arxiv_2605_01875.IsSmoothCompactMeridional`: smooth functions compactly supported in
  $(0, \infty) \times \mathbb{R}$, with derivative closure and weighted integrability lemmas.
* `Papers.arxiv_2605_01875.SatisfiesSwirlEqAt`,
  `Papers.arxiv_2605_01875.SatisfiesVorticityRatioEqAt`,
  `Papers.arxiv_2605_01875.SatisfiesCirculationEqAt`, and
  `Papers.arxiv_2605_01875.satisfiesCirculationEqAt_iff_satisfiesSwirlEqAt`: pointwise
  axisymmetric Navier--Stokes equations for $F$, $G$, and $\Gamma$.
* `Papers.arxiv_2605_01875.integral_Ioi_hasDerivAt_eq_zero`,
  `Papers.arxiv_2605_01875.integral_meridional_partialRho_mul_eq`,
  `Papers.arxiv_2605_01875.integral_meridional_partialZ_mul_eq`: one- and two-dimensional
  integration by parts on $(0, \infty) \times \mathbb{R}$.

## Source correspondence

* `main.tex` (`arXiv:2605.01875`):
  * Section 1 (`d\mu_\alpha = r^\alpha dr dz`, variables $F, \Gamma, G, U$): `meridionalMeasure`,
    `swirlCirculation`, `radialStrain`.
  * Section 2, equations `\eqref{eq:div3}`, `\eqref{eq:F}`, `\eqref{eq:G}`, `\eqref{eq:Delta5}`,
    `\eqref{eq:Gamma}`: `TauCeti.PDE.IsAxisymmetricDivergenceFreeAt`, `besselLaplacian5`,
    `SatisfiesSwirlEqAt`, `SatisfiesVorticityRatioEqAt`, `SatisfiesCirculationEqAt`,
    `satisfiesCirculationEqAt_iff_satisfiesSwirlEqAt`.
  * Section 3 (`Z_{\alpha,p}`, `\mathcal{D}_{\alpha,p}`, `c_{\alpha,p}`): `swirlEnergy`,
    `diffusionForm`, `coercivityGap`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.PDE Topology
open scoped ContDiff ENNReal Interval

namespace Papers.arxiv_2605_01875

/-! ### Meridional half-plane and power-weighted measure -/

/-- Equivalence between `TauCeti.PDE.meridionalHalfPlane` and $(0, \infty) \times \mathbb{R}$. -/
theorem meridionalHalfPlane_eq_prod :
    meridionalHalfPlane = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
  ext ⟨r, z⟩
  simp [mem_meridionalHalfPlane_iff]

/-- `TauCeti.PDE.meridionalHalfPlane` is measurable. -/
@[measurability]
theorem measurableSet_meridionalHalfPlane : MeasurableSet meridionalHalfPlane :=
  isOpen_meridionalHalfPlane.measurableSet

/-- Power-weighted meridional measure $d\mu_\alpha = r^\alpha\,dr\,dz$ on
$(0, \infty) \times \mathbb{R}$. -/
def meridionalMeasure (α : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict meridionalHalfPlane).withDensity (fun p ↦ ENNReal.ofReal (p.1 ^ α))

lemma meridionalMeasure_def (α : ℝ) :
    meridionalMeasure α =
      (volume.restrict meridionalHalfPlane).withDensity (fun p ↦ ENNReal.ofReal (p.1 ^ α)) := by
  rfl

/-- Integral against `meridionalMeasure α` written as a set integral on
$(0, \infty) \times \mathbb{R}$. -/
theorem integral_meridionalMeasure_eq (α : ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂(meridionalMeasure α) = ∫ p in meridionalHalfPlane, f p * p.1 ^ α := by
  rw [meridionalMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_fst.pow_const α).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun p hp ↦ ?_
  have hp_pos : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hp_pos.le α), smul_eq_mul, mul_comm]

/-- Integrability against `meridionalMeasure α` characterized via `IntegrableOn` on
$(0, \infty) \times \mathbb{R}$. -/
theorem integrable_meridionalMeasure_iff (α : ℝ) (f : ℝ × ℝ → ℝ) :
    Integrable f (meridionalMeasure α) ↔
      IntegrableOn (fun p ↦ f p * p.1 ^ α) meridionalHalfPlane := by
  rw [meridionalMeasure_def, integrable_withDensity_iff
    (measurable_fst.pow_const α).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr
    (ae_restrict_of_forall_mem measurableSet_meridionalHalfPlane fun p hp ↦ ?_)
  have hp_pos : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hp_pos.le α)]

/-- Helper equivalence converting `IntegrableOn` on `meridionalHalfPlane` to product-measure
integrability on `Ioi 0 × ℝ`. -/
theorem integrableOn_meridionalHalfPlane_iff_prod {g : ℝ × ℝ → ℝ} :
    IntegrableOn g meridionalHalfPlane ↔
      Integrable g ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  rw [IntegrableOn, meridionalHalfPlane_eq_prod, Measure.volume_eq_prod ℝ ℝ,
    ← Measure.prod_restrict, Measure.restrict_univ]

/-- Fubini theorem for `meridionalMeasure α`, integrating first in $r \in (0, \infty)$ and then in
$z \in \mathbb{R}$. -/
theorem integral_meridionalMeasure_fubini_z (α : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn (fun p ↦ f p * p.1 ^ α) meridionalHalfPlane) :
    ∫ p, f p ∂(meridionalMeasure α) =
      ∫ z : ℝ, ∫ r in Ioi (0 : ℝ), f (r, z) * r ^ α := by
  rw [integral_meridionalMeasure_eq, meridionalHalfPlane_eq_prod, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod_symm _ (integrableOn_meridionalHalfPlane_iff_prod.mp hf)]

/-- Fubini theorem for `meridionalMeasure α`, integrating first in $z \in \mathbb{R}$ and then in
$r \in (0, \infty)$. -/
theorem integral_meridionalMeasure_fubini_r (α : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn (fun p ↦ f p * p.1 ^ α) meridionalHalfPlane) :
    ∫ p, f p ∂(meridionalMeasure α) =
      ∫ r in Ioi (0 : ℝ), ∫ z : ℝ, f (r, z) * r ^ α := by
  rw [integral_meridionalMeasure_eq, meridionalHalfPlane_eq_prod, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod _ (integrableOn_meridionalHalfPlane_iff_prod.mp hf)]

/-- Product factorization of `meridionalMeasure α` integrals on separated functions
$(r, z) \mapsto f(r) g(z)$. -/
theorem integral_meridionalMeasure_mul_prod (α : ℝ) (f g : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂(meridionalMeasure α) =
      (∫ r in Ioi (0 : ℝ), f r * r ^ α) * (∫ z : ℝ, g z) := by
  rw [integral_meridionalMeasure_eq, meridionalHalfPlane_eq_prod]
  have hcongr : ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ univ, (f p.1 * g p.2) * p.1 ^ α =
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ univ, (fun r ↦ f r * r ^ α) p.1 * g p.2 :=
    setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun p _ ↦ by dsimp; ring
  rw [hcongr, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r ↦ f r * r ^ α) g (Ioi (0 : ℝ)) univ, setIntegral_univ]

/-! ### Meridional differential operators and axisymmetric swirl quantities -/

/-- Squared meridional gradient $|\nabla f|^2 = (\partial_r f)^2 + (\partial_z f)^2$. -/
def gradSq2D (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRho f p ^ 2 + partialZ f p ^ 2

@[simp, grind =]
lemma gradSq2D_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gradSq2D f p = partialRho f p ^ 2 + partialZ f p ^ 2 := by
  rfl

lemma gradSq2D_nonneg (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ gradSq2D f p := by
  rw [gradSq2D_apply]
  positivity

/-- Five-dimensional Bessel Laplacian
$\Delta_5 f = \partial_{rr} f + \frac{3}{r} \partial_r f + \partial_{zz} f$. -/
def besselLaplacian5 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRho (partialRho f) p + (3 / p.1) * partialRho f p + partialZ (partialZ f) p

@[simp, grind =]
lemma besselLaplacian5_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    besselLaplacian5 f p =
      partialRho (partialRho f) p + (3 / p.1) * partialRho f p + partialZ (partialZ f) p := by
  rfl

/-- Weighted divergence
$\mathrm{div}_{\mu_\alpha}(b) = r^{-\alpha}[\partial_r(r^\alpha u^r) + \partial_z(r^\alpha u^z)]$
with respect to $d\mu_\alpha = r^\alpha\,dr\,dz$. -/
def weightedDiv (α : ℝ) (uR uZ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ (-α) * (partialRho (fun q ↦ q.1 ^ α * uR q) p + partialZ (fun q ↦ q.1 ^ α * uZ q) p)

@[simp, grind =]
lemma weightedDiv_apply (α : ℝ) (uR uZ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    weightedDiv α uR uZ p =
      p.1 ^ (-α) *
        (partialRho (fun q ↦ q.1 ^ α * uR q) p + partialZ (fun q ↦ q.1 ^ α * uZ q) p) := by
  rfl

/-- Circulation variable $\Gamma = r^2 F$ associated with swirl rate $F = u^\theta / r$. -/
def swirlCirculation (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 * F p

@[simp, grind =]
lemma swirlCirculation_apply (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    swirlCirculation F p = p.1 ^ 2 * F p := by
  rfl

/-- Radial strain rate $U = u^r / r$. -/
def radialStrain (uR : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  uR p / p.1

@[simp, grind =]
lemma radialStrain_apply (uR : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    radialStrain uR p = uR p / p.1 := by
  rfl

/-- Axial circulation gradient ratio $W = \Gamma_z / r$. -/
def axialCircDeriv (Γ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialZ Γ p / p.1

@[simp, grind =]
lemma axialCircDeriv_apply (Γ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    axialCircDeriv Γ p = partialZ Γ p / p.1 := by
  rfl

/-- Half-power amplitude $H = |f|^{p/2}$ (or $Q = |\Gamma|^{p/2}$). -/
def halfPower (p : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  |f q| ^ (p / 2)

@[simp, grind =]
lemma halfPower_apply (p : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    halfPower p f q = |f q| ^ (p / 2) := by
  rfl

/-- Positive part $g_+(q) = \max(g(q), 0)$. -/
def posPart (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  max (g q) 0

@[simp, grind =]
lemma posPart_apply (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : posPart g q = max (g q) 0 := by
  rfl

/-- Negative part $g_-(q) = \max(-g(q), 0)$. -/
def negPart (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  max (-g q) 0

@[simp, grind =]
lemma negPart_apply (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : negPart g q = max (-g q) 0 := by
  rfl

lemma posPart_nonneg (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : 0 ≤ posPart g q := le_max_right _ _

lemma negPart_nonneg (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : 0 ≤ negPart g q := le_max_right _ _

lemma posPart_sub_negPart (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    posPart g q - negPart g q = g q := by
  simp only [posPart_apply, negPart_apply]
  rcases le_total (g q) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

/-- Power-weighted swirl energy $Z_{\alpha, p}[F] = \int |F|^p\,d\mu_\alpha$. -/
def swirlEnergy (α p : ℝ) (F : ℝ × ℝ → ℝ) : ℝ :=
  ∫ q, |F q| ^ p ∂(meridionalMeasure α)

lemma swirlEnergy_def (α p : ℝ) (F : ℝ × ℝ → ℝ) :
    swirlEnergy α p F = ∫ q, |F q| ^ p ∂(meridionalMeasure α) := by
  rfl

/-- Full diffusion quadratic form
$\mathcal{D}_{\alpha, p}[H] = \frac{4(p-1)}{p^2} \int |\nabla H|^2\,d\mu_\alpha
  + \frac{(3-\alpha)(\alpha-1)}{p} \int H^2\,d\mu_{\alpha - 2}$. -/
def diffusionForm (α p : ℝ) (H : ℝ × ℝ → ℝ) : ℝ :=
  (4 * (p - 1) / p ^ 2) * ∫ q, gradSq2D H q ∂(meridionalMeasure α) +
    ((3 - α) * (α - 1) / p) * ∫ q, H q ^ 2 ∂(meridionalMeasure (α - 2))

lemma diffusionForm_def (α p : ℝ) (H : ℝ × ℝ → ℝ) :
    diffusionForm α p H =
      (4 * (p - 1) / p ^ 2) * ∫ q, gradSq2D H q ∂(meridionalMeasure α) +
        ((3 - α) * (α - 1) / p) * ∫ q, H q ^ 2 ∂(meridionalMeasure (α - 2)) := by
  rfl

/-- Sharp full-gradient coercive constant
$c_{\alpha, p} = \frac{4(2p + 1 - \alpha)}{p^2(\alpha - 1)}$ in the Hardy-coercive regime
$3 < \alpha < 2p + 1$. -/
def coercivityGap (α p : ℝ) : ℝ :=
  4 * (2 * p + 1 - α) / (p ^ 2 * (α - 1))

@[simp, grind =]
lemma coercivityGap_apply (α p : ℝ) :
    coercivityGap α p = 4 * (2 * p + 1 - α) / (p ^ 2 * (α - 1)) := by
  rfl

/-! ### Smooth compactly supported meridional test functions -/

/-- Smooth functions on $\mathbb{R} \times \mathbb{R}$ with compact support strictly inside the
open meridional half-plane $(0, \infty) \times \mathbb{R}$, modeling
$C_c^\infty((0, \infty) \times \mathbb{R})$. -/
def IsSmoothCompactMeridional (h : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ meridionalHalfPlane

lemma isSmoothCompactMeridional_iff (h : ℝ × ℝ → ℝ) :
    IsSmoothCompactMeridional h ↔
      ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ meridionalHalfPlane :=
  Iff.rfl

lemma IsSmoothCompactMeridional.contDiff {h : ℝ × ℝ → ℝ} (hh : IsSmoothCompactMeridional h) :
    ContDiff ℝ ∞ h := hh.1

lemma IsSmoothCompactMeridional.hasCompactSupport {h : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) : HasCompactSupport h := hh.2.1

lemma IsSmoothCompactMeridional.tsupport_subset {h : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) : tsupport h ⊆ meridionalHalfPlane := hh.2.2

/-- Every axial slice $r \mapsto h(r, z)$ of $h \in C_c^\infty((0, \infty) \times \mathbb{R})$ is
smooth and compactly supported in $(0, \infty)$. -/
theorem IsSmoothCompactMeridional.slice_r {h : ℝ × ℝ → ℝ} (hh : IsSmoothCompactMeridional h)
    (z : ℝ) :
    ContDiff ℝ ∞ (fun r ↦ h (r, z)) ∧
      HasCompactSupport (fun r ↦ h (r, z)) ∧
      tsupport (fun r ↦ h (r, z)) ⊆ Ioi (0 : ℝ) := by
  have hcd : ContDiff ℝ ∞ (fun r ↦ h (r, z)) :=
    hh.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hcs : HasCompactSupport (fun r ↦ h (r, z)) := by
    refine HasCompactSupport.intro (hh.hasCompactSupport.image continuous_fst) fun r hr ↦ ?_
    by_contra hzero
    exact hr ⟨(r, z), subset_tsupport h (Function.mem_support.mpr hzero), rfl⟩
  have hts : tsupport (fun r ↦ h (r, z)) ⊆ Ioi (0 : ℝ) := by
    intro r hr
    by_contra hr_nonpos
    have hnot : (r, z) ∉ tsupport h := fun hmem ↦
      hr_nonpos ((mem_meridionalHalfPlane_iff (r, z)).mp (hh.tsupport_subset hmem))
    obtain ⟨U, hU_zero, hU_open, hrz_mem⟩ :=
      eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hnot)
    obtain ⟨V, _, hV_open, _, hrV, hzW, hVW⟩ := isOpen_prod_iff.mp hU_open r z hrz_mem
    have hev : (fun r' ↦ h (r', z)) =ᶠ[𝓝 r] 0 :=
      Filter.eventually_of_mem (hV_open.mem_nhds hrV) fun r' hr' ↦ hU_zero _ (hVW ⟨hr', hzW⟩)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hr
  exact ⟨hcd, hcs, hts⟩

/-- Every radial slice $z \mapsto h(r, z)$ of $h \in C_c^\infty((0, \infty) \times \mathbb{R})$ is
smooth and compactly supported in $\mathbb{R}$. -/
theorem IsSmoothCompactMeridional.slice_z {h : ℝ × ℝ → ℝ} (hh : IsSmoothCompactMeridional h)
    (r : ℝ) :
    ContDiff ℝ ∞ (fun z ↦ h (r, z)) ∧ HasCompactSupport (fun z ↦ h (r, z)) := by
  have hcd : ContDiff ℝ ∞ (fun z ↦ h (r, z)) :=
    hh.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hcs : HasCompactSupport (fun z ↦ h (r, z)) := by
    refine HasCompactSupport.intro (hh.hasCompactSupport.image continuous_snd) fun z hz ↦ ?_
    by_contra hzero
    exact hz ⟨(r, z), subset_tsupport h (Function.mem_support.mpr hzero), rfl⟩
  exact ⟨hcd, hcs⟩

/-- Radial partial derivative preserves `IsSmoothCompactMeridional`. -/
theorem IsSmoothCompactMeridional.partialRho_mem {h : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) :
    IsSmoothCompactMeridional (partialRho h) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    exact contDiffAt_partialRho (hh.contDiff.contDiffAt) (by simp)
  · refine HasCompactSupport.intro hh.hasCompactSupport fun p hp ↦ ?_
    obtain ⟨U, hU0, hU_open, hpU⟩ := eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hp)
    obtain ⟨V, _, hV_open, _, hrV, hzW, hVW⟩ := isOpen_prod_iff.mp hU_open p.1 p.2 hpU
    have hev : (fun r ↦ h (r, p.2)) =ᶠ[𝓝 p.1] 0 :=
      Filter.eventually_of_mem (hV_open.mem_nhds hrV) fun r hr ↦ hU0 _ (hVW ⟨hr, hzW⟩)
    simpa [partialRho_def] using hev.deriv_eq
  · refine Subset.trans ?_ hh.tsupport_subset
    intro p hp
    by_contra hp_not
    obtain ⟨U, hU0, hU_open, hpU⟩ :=
      eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hp_not)
    have hvan : ∀ q ∈ U, partialRho h q = 0 := fun q hq ↦ by
      obtain ⟨V, _, hV_open, _, hrV, hzW, hVW⟩ := isOpen_prod_iff.mp hU_open q.1 q.2 hq
      have hev : (fun r ↦ h (r, q.2)) =ᶠ[𝓝 q.1] 0 :=
        Filter.eventually_of_mem (hV_open.mem_nhds hrV) fun r hr ↦ hU0 _ (hVW ⟨hr, hzW⟩)
      simpa [partialRho_def] using hev.deriv_eq
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (Filter.eventually_of_mem (hU_open.mem_nhds hpU) hvan)) hp

/-- Axial partial derivative preserves `IsSmoothCompactMeridional`. -/
theorem IsSmoothCompactMeridional.partialZ_mem {h : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) :
    IsSmoothCompactMeridional (partialZ h) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    exact contDiffAt_partialZ (hh.contDiff.contDiffAt) (by simp)
  · refine HasCompactSupport.intro hh.hasCompactSupport fun p hp ↦ ?_
    obtain ⟨U, hU0, hU_open, hpU⟩ := eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hp)
    obtain ⟨_, W, _, hW_open, hrV, hzW, hVW⟩ := isOpen_prod_iff.mp hU_open p.1 p.2 hpU
    have hev : (fun z ↦ h (p.1, z)) =ᶠ[𝓝 p.2] 0 :=
      Filter.eventually_of_mem (hW_open.mem_nhds hzW) fun z hz ↦ hU0 _ (hVW ⟨hrV, hz⟩)
    simpa [partialZ_def] using hev.deriv_eq
  · refine Subset.trans ?_ hh.tsupport_subset
    intro p hp
    by_contra hp_not
    obtain ⟨U, hU0, hU_open, hpU⟩ :=
      eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hp_not)
    have hvan : ∀ q ∈ U, partialZ h q = 0 := fun q hq ↦ by
      obtain ⟨_, W, _, hW_open, hrV, hzW, hVW⟩ := isOpen_prod_iff.mp hU_open q.1 q.2 hq
      have hev : (fun z ↦ h (q.1, z)) =ᶠ[𝓝 q.2] 0 :=
        Filter.eventually_of_mem (hW_open.mem_nhds hzW) fun z hz ↦ hU0 _ (hVW ⟨hrV, hz⟩)
      simpa [partialZ_def] using hev.deriv_eq
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (Filter.eventually_of_mem (hU_open.mem_nhds hpU) hvan)) hp

/-- Product of two smooth compactly supported meridional functions stays in
`IsSmoothCompactMeridional`. -/
theorem IsSmoothCompactMeridional.mul {f g : ℝ × ℝ → ℝ}
    (hf : IsSmoothCompactMeridional f) (hg : IsSmoothCompactMeridional g) :
    IsSmoothCompactMeridional (fun p ↦ f p * g p) := by
  refine ⟨hf.contDiff.mul hg.contDiff, hf.hasCompactSupport.mul_right, ?_⟩
  exact Subset.trans (tsupport_mul_subset_left (f := f) (g := g)) hf.tsupport_subset

/-- Any continuous function compactly supported inside `meridionalHalfPlane` multiplied by any
real power $r^\beta$ is integrable on `meridionalHalfPlane`. -/
theorem integrableOn_mul_rpow_of_tsupport_subset {g : ℝ × ℝ → ℝ}
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ meridionalHalfPlane) (β : ℝ) :
    IntegrableOn (fun p ↦ g p * p.1 ^ β) meridionalHalfPlane := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ g p * p.1 ^ β) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ meridionalHalfPlane
    · have hp_ne : p.1 ≠ 0 := ((mem_meridionalHalfPlane_iff p).mp hp).ne'
      exact hg_cont.continuousAt.mul (continuousAt_fst.rpow_const (Or.inl hp_ne))
    · have hnot : p ∉ tsupport g := fun hmem ↦ hp (hg_sub hmem)
      have hev : (fun q : ℝ × ℝ ↦ g q * q.1 ^ β) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
        (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun q hq ↦ by simp [hq]
      exact continuousAt_const.congr hev.symm
  have hcs : HasCompactSupport (fun p : ℝ × ℝ ↦ g p * p.1 ^ β) := hg_cs.mul_right
  exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn

/-- Any `IsSmoothCompactMeridional` function multiplied by $r^\beta$ is integrable on
`meridionalHalfPlane`. -/
theorem IsSmoothCompactMeridional.integrableOn_mul_rpow {h : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) (β : ℝ) :
    IntegrableOn (fun p ↦ h p * p.1 ^ β) meridionalHalfPlane :=
  integrableOn_mul_rpow_of_tsupport_subset hh.contDiff.continuous hh.hasCompactSupport
    hh.tsupport_subset β

/-- The square of any `IsSmoothCompactMeridional` function multiplied by $r^\beta$ is integrable on
`meridionalHalfPlane`. -/
theorem IsSmoothCompactMeridional.integrableOn_sq_mul_rpow {h : ℝ × ℝ → ℝ}
    (hh : IsSmoothCompactMeridional h) (β : ℝ) :
    IntegrableOn (fun p ↦ h p ^ 2 * p.1 ^ β) meridionalHalfPlane := by
  simpa [sq] using (hh.mul hh).integrableOn_mul_rpow β

/-! ### Axisymmetric Navier--Stokes PDE predicates and circulation equivalence -/

/-- Pointwise axisymmetric swirl-rate PDE:
$F_t + u^r F_r + u^z F_z = \nu \Delta_5 F - 2 U F$ at $(t_0, p)$. -/
def SatisfiesSwirlEqAt (ν : ℝ) (uR uZ : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
    (t₀ : ℝ) (p : ℝ × ℝ) : Prop :=
  deriv (fun t ↦ F t p) t₀ + uR p * partialRho (F t₀) p + uZ p * partialZ (F t₀) p =
    ν * besselLaplacian5 (F t₀) p - 2 * radialStrain uR p * F t₀ p

lemma satisfiesSwirlEqAt_iff (ν : ℝ) (uR uZ : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
    (t₀ : ℝ) (p : ℝ × ℝ) :
    SatisfiesSwirlEqAt ν uR uZ F t₀ p ↔
      deriv (fun t ↦ F t p) t₀ + uR p * partialRho (F t₀) p + uZ p * partialZ (F t₀) p =
        ν * besselLaplacian5 (F t₀) p - 2 * radialStrain uR p * F t₀ p :=
  Iff.rfl

/-- Pointwise axisymmetric vorticity-ratio PDE:
$G_t + u^r G_r + u^z G_z = \nu \Delta_5 G + \partial_z(F^2)$ at $(t_0, p)$. -/
def SatisfiesVorticityRatioEqAt (ν : ℝ) (uR uZ : ℝ × ℝ → ℝ) (F G : ℝ → ℝ × ℝ → ℝ)
    (t₀ : ℝ) (p : ℝ × ℝ) : Prop :=
  deriv (fun t ↦ G t p) t₀ + uR p * partialRho (G t₀) p + uZ p * partialZ (G t₀) p =
    ν * besselLaplacian5 (G t₀) p + partialZ (fun q ↦ F t₀ q ^ 2) p

lemma satisfiesVorticityRatioEqAt_iff (ν : ℝ) (uR uZ : ℝ × ℝ → ℝ) (F G : ℝ → ℝ × ℝ → ℝ)
    (t₀ : ℝ) (p : ℝ × ℝ) :
    SatisfiesVorticityRatioEqAt ν uR uZ F G t₀ p ↔
      deriv (fun t ↦ G t p) t₀ + uR p * partialRho (G t₀) p + uZ p * partialZ (G t₀) p =
        ν * besselLaplacian5 (G t₀) p + partialZ (fun q ↦ F t₀ q ^ 2) p :=
  Iff.rfl

/-- Pointwise axisymmetric circulation PDE, written with the canonical Grad--Shafranov
operator `TauCeti.PDE.gradShafranovOp`:
$\Gamma_t + u^r \Gamma_r + u^z \Gamma_z = \nu(\Gamma_{rr} - \frac{1}{r}\Gamma_r + \Gamma_{zz})$
at $(t_0, p)$. -/
def SatisfiesCirculationEqAt (ν : ℝ) (uR uZ : ℝ × ℝ → ℝ) (Γ : ℝ → ℝ × ℝ → ℝ)
    (t₀ : ℝ) (p : ℝ × ℝ) : Prop :=
  deriv (fun t ↦ Γ t p) t₀ + uR p * partialRho (Γ t₀) p + uZ p * partialZ (Γ t₀) p =
    ν * gradShafranovOp (Γ t₀) p

lemma satisfiesCirculationEqAt_iff (ν : ℝ) (uR uZ : ℝ × ℝ → ℝ) (Γ : ℝ → ℝ × ℝ → ℝ)
    (t₀ : ℝ) (p : ℝ × ℝ) :
    SatisfiesCirculationEqAt ν uR uZ Γ t₀ p ↔
      deriv (fun t ↦ Γ t p) t₀ + uR p * partialRho (Γ t₀) p + uZ p * partialZ (Γ t₀) p =
        ν * gradShafranovOp (Γ t₀) p :=
  Iff.rfl

/-- Radial partial derivative of $\Gamma = r^2 F$:
$\partial_r(r^2 F) = 2 r F + r^2 \partial_r F$. -/
theorem partialRho_swirlCirculation {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) :
    partialRho (swirlCirculation F) p = 2 * p.1 * F p + p.1 ^ 2 * partialRho F p := by
  have hd : HasDerivAt (fun r ↦ r ^ 2 * F (r, p.2))
      (2 * p.1 * F p + p.1 ^ 2 * partialRho F p) p.1 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * p.1) p.1 := by
      simpa [pow_one] using hasDerivAt_pow 2 p.1
    have h2 : HasDerivAt (fun r : ℝ ↦ F (r, p.2)) (partialRho F p) p.1 :=
      hasDerivAt_partialRho_slice hF
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.fun_mul h2
  rw [partialRho_def]
  exact hd.deriv

/-- Axial partial derivative of $\Gamma = r^2 F$:
$\partial_z(r^2 F) = r^2 \partial_z F$. -/
theorem partialZ_swirlCirculation {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) :
    partialZ (swirlCirculation F) p = p.1 ^ 2 * partialZ F p := by
  have hd : HasDerivAt (fun z ↦ p.1 ^ 2 * F (p.1, z)) (p.1 ^ 2 * partialZ F p) p.2 :=
    (hasDerivAt_partialZ_slice hF).const_mul (p.1 ^ 2)
  rw [partialZ_def]
  exact hd.deriv

/-- Operator conjugation between `TauCeti.PDE.gradShafranovOp` and `besselLaplacian5`:
for $C^2$ swirl rate $F$ at $p \in (0, \infty) \times \mathbb{R}$,
$(\partial_{rr} - \frac{1}{r}\partial_r + \partial_{zz})(r^2 F) = r^2 \Delta_5 F$. -/
theorem gradShafranovOp_swirlCirculation {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hF : ContDiffAt ℝ 2 F p) :
    gradShafranovOp (swirlCirculation F) p = p.1 ^ 2 * besselLaplacian5 F p := by
  have hr : p.1 ≠ 0 := ((mem_meridionalHalfPlane_iff p).mp hp).ne'
  have hF1 : DifferentiableAt ℝ F p := hF.differentiableAt (by norm_num)
  have hFr : DifferentiableAt ℝ (partialRho F) p :=
    (contDiffAt_partialRho hF (by norm_num)).differentiableAt one_ne_zero
  have hFz : DifferentiableAt ℝ (partialZ F) p :=
    (contDiffAt_partialZ hF (by norm_num)).differentiableAt one_ne_zero
  have hF_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
    (hF.eventually (by simp : (2 : ℕ∞ω) ≠ (∞ : ℕ∞ω))).mono fun q hq ↦
      hq.differentiableAt (by norm_num)
  have hev_r : (fun r ↦ partialRho (swirlCirculation F) (r, p.2)) =ᶠ[𝓝 p.1]
      (fun r ↦ 2 * r * F (r, p.2) + r ^ 2 * partialRho F (r, p.2)) :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hF_ev).mono fun _ hr_diff ↦
      partialRho_swirlCirculation hr_diff
  have hev_z : (fun z ↦ partialZ (swirlCirculation F) (p.1, z)) =ᶠ[𝓝 p.2]
      (fun z ↦ p.1 ^ 2 * partialZ F (p.1, z)) :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hF_ev).mono fun _ hz_diff ↦
      partialZ_swirlCirculation hz_diff
  have hrr : partialRho (partialRho (swirlCirculation F)) p =
      2 * F p + 4 * p.1 * partialRho F p + p.1 ^ 2 * partialRho (partialRho F) p := by
    rw [partialRho_def, hev_r.deriv_eq]
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r * F (r, p.2))
        (2 * F p + 2 * p.1 * partialRho F p) p.1 := by
      have ha : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 p.1 := by
        simpa using (hasDerivAt_id p.1).const_mul (2 : ℝ)
      simpa [mul_comm, mul_left_comm, mul_assoc] using ha.fun_mul (hasDerivAt_partialRho_slice hF1)
    have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 * partialRho F (r, p.2))
        (2 * p.1 * partialRho F p + p.1 ^ 2 * partialRho (partialRho F) p) p.1 := by
      have ha : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * p.1) p.1 := by
        simpa [pow_one] using hasDerivAt_pow 2 p.1
      simpa [mul_comm, mul_left_comm, mul_assoc] using ha.fun_mul (hasDerivAt_partialRho_slice hFr)
    have h12 : HasDerivAt (fun r : ℝ ↦ 2 * r * F (r, p.2) + r ^ 2 * partialRho F (r, p.2))
        (2 * F p + 4 * p.1 * partialRho F p + p.1 ^ 2 * partialRho (partialRho F) p) p.1 := by
      convert h1.fun_add h2 using 1
      ring
    exact h12.deriv
  have hzz : partialZ (partialZ (swirlCirculation F)) p =
      p.1 ^ 2 * partialZ (partialZ F) p := by
    rw [partialZ_def, hev_z.deriv_eq]
    exact ((hasDerivAt_partialZ_slice hFz).const_mul (p.1 ^ 2)).deriv
  rw [gradShafranovOp_def, hrr, hzz, partialRho_swirlCirculation hF1, besselLaplacian5_apply]
  field_simp [hr]
  ring

/-- Pointwise equivalence between the axisymmetric circulation PDE and the swirl-rate PDE under
$\Gamma = r^2 F$ on $(0, \infty) \times \mathbb{R}$. -/
theorem satisfiesCirculationEqAt_iff_satisfiesSwirlEqAt {ν : ℝ} {uR uZ : ℝ × ℝ → ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} {t₀ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane)
    (hFt : DifferentiableAt ℝ (fun t ↦ F t p) t₀)
    (hFx : ContDiffAt ℝ 2 (F t₀) p) :
    SatisfiesCirculationEqAt ν uR uZ (fun t ↦ swirlCirculation (F t)) t₀ p ↔
      SatisfiesSwirlEqAt ν uR uZ F t₀ p := by
  have hr : p.1 ≠ 0 := ((mem_meridionalHalfPlane_iff p).mp hp).ne'
  have hr2 : p.1 ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hF1 : DifferentiableAt ℝ (F t₀) p := hFx.differentiableAt (by norm_num)
  have hdt : deriv (fun t ↦ swirlCirculation (F t) p) t₀ =
      p.1 ^ 2 * deriv (fun t ↦ F t p) t₀ := by
    have hd : HasDerivAt (fun t ↦ p.1 ^ 2 * F t p) (p.1 ^ 2 * deriv (fun t ↦ F t p) t₀) t₀ :=
      hFt.hasDerivAt.const_mul (p.1 ^ 2)
    exact hd.deriv
  rw [satisfiesCirculationEqAt_iff, satisfiesSwirlEqAt_iff, hdt,
    partialRho_swirlCirculation hF1, partialZ_swirlCirculation hF1,
    gradShafranovOp_swirlCirculation hp hFx, radialStrain_apply]
  have hfact :
      p.1 ^ 2 * deriv (fun t ↦ F t p) t₀ +
          uR p * (2 * p.1 * F t₀ p + p.1 ^ 2 * partialRho (F t₀) p) +
          uZ p * (p.1 ^ 2 * partialZ (F t₀) p) -
        ν * (p.1 ^ 2 * besselLaplacian5 (F t₀) p) =
      p.1 ^ 2 *
        (deriv (fun t ↦ F t p) t₀ + uR p * partialRho (F t₀) p + uZ p * partialZ (F t₀) p -
          (ν * besselLaplacian5 (F t₀) p - 2 * (uR p / p.1) * F t₀ p)) := by
    field_simp [hr]
    ring
  constructor <;> intro h
  · have h0 : p.1 ^ 2 *
        (deriv (fun t ↦ F t p) t₀ + uR p * partialRho (F t₀) p + uZ p * partialZ (F t₀) p -
          (ν * besselLaplacian5 (F t₀) p - 2 * (uR p / p.1) * F t₀ p)) = 0 := by
      linarith [hfact]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hr2)
  · have h0 : deriv (fun t ↦ F t p) t₀ + uR p * partialRho (F t₀) p + uZ p * partialZ (F t₀) p -
        (ν * besselLaplacian5 (F t₀) p - 2 * (uR p / p.1) * F t₀ p) = 0 := sub_eq_zero.mpr h
    rw [h0, mul_zero] at hfact
    linarith

/-! ### One- and two-dimensional integration by parts -/

/-- Improper fundamental theorem of calculus on $(0, \infty)$: if $g$ has derivative $g'$ on
$(0, \infty)$, $g'$ is integrable on $(0, \infty)$, and $g$ vanishes at $0^+$ and $+\infty$, then
$\int_0^\infty g'(r)\,dr = 0$. -/
theorem integral_Ioi_hasDerivAt_eq_zero {g g' : ℝ → ℝ}
    (hg : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt g (g' r) r)
    (hg' : IntegrableOn g' (Ioi (0 : ℝ)))
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto g atTop (𝓝 0)) :
    ∫ r in Ioi (0 : ℝ), g' r = 0 := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hint1 : IntegrableOn g' (Ioc 0 1) := hg'.mono_set Ioc_subset_Ioi_self
  have hint2 : IntegrableOn g' (Ioi 1) := hg'.mono_set (Ioi_subset_Ioi zero_le_one)
  rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2]
  have hIoi1 : ∫ r in Ioi (1 : ℝ), g' r = -g 1 := by
    have hcont : ContinuousWithinAt g (Ici 1) 1 :=
      (hg 1 zero_lt_one).continuousAt.continuousWithinAt
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun r hr ↦ hg r (zero_lt_one.trans hr))
      hint2 htop, zero_sub]
  have hIoc1 : ∫ r in Ioc (0 : ℝ) 1, g' r = g 1 := by
    have hlim : Tendsto (fun a ↦ ∫ r in a..1, g' r) (𝓝[>] 0) (𝓝 (g 1 - 0)) := by
      have hsub : Tendsto (fun a ↦ g 1 - g a) (𝓝[>] 0) (𝓝 (g 1 - 0)) :=
        tendsto_const_nhds.sub h0
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le
        (fun r hr ↦ (hg r (lt_of_lt_of_le ha.1 hr.1)).continuousAt.continuousWithinAt)
        (fun r hr ↦ hg r (ha.1.trans hr.1)) ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le]
      exact hint1.mono_set (Ioc_subset_Ioc_left ha.1.le)
    have hint_tend : Tendsto (fun a ↦ ∫ r in a..1, g' r) (𝓝[>] 0)
        (𝓝 (∫ r in Ioc (0 : ℝ) 1, g' r)) := by
      have hdom : Tendsto (fun a ↦ ∫ r : ℝ, (Ioc a 1).indicator g' r) (𝓝[>] 0)
          (𝓝 (∫ r : ℝ, (Ioc 0 1).indicator g' r)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun r ↦ ‖(Ioc (0 : ℝ) 1).indicator g' r‖) ?_ ?_
          (hint1.integrable_indicator measurableSet_Ioc).norm ?_
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
          exact ((hint1.mono_set (Ioc_subset_Ioc_left ha.1.le)).integrable_indicator
            measurableSet_Ioc).aestronglyMeasurable
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
          filter_upwards with r
          by_cases hr : r ∈ Ioc a 1
          · have hr0 : r ∈ Ioc (0 : ℝ) 1 := ⟨ha.1.trans hr.1, hr.2⟩
            simp [hr, hr0]
          · simp [hr]
        · filter_upwards with r
          by_cases hr : r ∈ Ioc (0 : ℝ) 1
          · have hev : (fun a ↦ (Ioc a 1).indicator g' r) =ᶠ[𝓝[>] 0] fun _ ↦ g' r := by
              filter_upwards [Ioo_mem_nhdsGT hr.1] with a ha
              simp [ha.2, hr.2]
            simpa [hr] using hev.tendsto
          · have hev : (fun a ↦ (Ioc a 1).indicator g' r) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
              filter_upwards [self_mem_nhdsWithin] with a ha
              have hnot : r ∉ Ioc a 1 := fun hmem ↦ hr ⟨lt_trans ha hmem.1, hmem.2⟩
              simp [hnot]
            simpa [hr] using hev.tendsto
      rw [integral_indicator measurableSet_Ioc] at hdom
      refine hdom.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ha.2.le]
    simpa using tendsto_nhds_unique hint_tend hlim
  linarith

/-- Specialization of `integral_Ioi_hasDerivAt_eq_zero` to $C^1$ functions compactly supported in
$(0, \infty)$. -/
theorem integral_Ioi_deriv_eq_zero_of_compact {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (ht : tsupport g ⊆ Ioi (0 : ℝ)) :
    ∫ r in Ioi (0 : ℝ), deriv g r = 0 := by
  refine integral_Ioi_hasDerivAt_eq_zero
    (fun r _ ↦ (hg.differentiable one_ne_zero r).hasDerivAt)
    ((hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport (μ := volume)
      hsupp.deriv).integrableOn
    ?_ ?_
  · have hnot : (0 : ℝ) ∉ tsupport g := fun h ↦ absurd (ht h) (lt_irrefl 0)
    have hev : g =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact (hev.filter_mono nhdsWithin_le_nhds).tendsto
  · rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hsupp
    exact (hsupp.filter_mono _root_.atTop_le_cocompact).tendsto

/-- Integration by parts on $(0, \infty)$ for two functions with vanishing boundary product at
$0^+$ and $+\infty$. -/
theorem integral_Ioi_mul_deriv_eq_neg {u v u' v' : ℝ → ℝ}
    (hu : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt u (u' r) r)
    (hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt v (v' r) r)
    (h1 : IntegrableOn (fun r ↦ u' r * v r) (Ioi (0 : ℝ)))
    (h2 : IntegrableOn (fun r ↦ u r * v' r) (Ioi (0 : ℝ)))
    (h0 : Tendsto (fun r ↦ u r * v r) (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (fun r ↦ u r * v r) atTop (𝓝 0)) :
    ∫ r in Ioi (0 : ℝ), u r * v' r = -∫ r in Ioi (0 : ℝ), u' r * v r := by
  have hsum : ∫ r in Ioi (0 : ℝ), (u' r * v r + u r * v' r) = 0 :=
    integral_Ioi_hasDerivAt_eq_zero (fun r hr ↦ (hu r hr).mul (hv r hr)) (h1.add h2) h0 htop
  rw [integral_add h1 h2] at hsum
  linarith

/-- Integration by parts on $\mathbb{R}$ when $u v$, $u' v$, and $u v'$ are integrable on
$\mathbb{R}$. -/
theorem integral_univ_mul_deriv_eq_neg {u v u' v' : ℝ → ℝ}
    (hu : ∀ z, HasDerivAt u (u' z) z) (hv : ∀ z, HasDerivAt v (v' z) z)
    (huv : Integrable (fun z ↦ u z * v z))
    (h1 : Integrable (fun z ↦ u' z * v z))
    (h2 : Integrable (fun z ↦ u z * v' z)) :
    ∫ z : ℝ, u z * v' z = -∫ z : ℝ, u' z * v z := by
  have hsum : ∫ z : ℝ, (u' z * v z + u z * v' z) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable (fun z ↦ (hu z).mul (hv z)) (h1.add h2) huv
  rw [integral_add h1 h2] at hsum
  linarith

/-- Two-dimensional radial integration by parts on $(0, \infty) \times \mathbb{R}$ against
$d\mu_\alpha = r^\alpha\,dr\,dz$ when boundary terms vanish at $r \to 0^+$ and $r \to \infty$. -/
theorem integral_meridional_partialRho_mul_eq {α : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : DifferentiableOn ℝ u meridionalHalfPlane)
    (hv : DifferentiableOn ℝ v meridionalHalfPlane)
    (hint1 : IntegrableOn (fun p ↦ partialRho u p * v p * p.1 ^ α) meridionalHalfPlane)
    (hint2 : IntegrableOn (fun p ↦ u p * partialRho v p * p.1 ^ α) meridionalHalfPlane)
    (hint3 : IntegrableOn (fun p ↦ u p * v p * p.1 ^ (α - 1)) meridionalHalfPlane)
    (h0 : ∀ᵐ z : ℝ, Tendsto (fun r ↦ u (r, z) * v (r, z) * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop : ∀ᵐ z : ℝ, Tendsto (fun r ↦ u (r, z) * v (r, z) * r ^ α) atTop (𝓝 0)) :
    ∫ p, u p * partialRho v p ∂(meridionalMeasure α) =
      -∫ p, partialRho u p * v p ∂(meridionalMeasure α) -
        α * ∫ p, u p * v p ∂(meridionalMeasure (α - 1)) := by
  rw [integral_meridionalMeasure_fubini_z α hint2, integral_meridionalMeasure_fubini_z α hint1,
    integral_meridionalMeasure_fubini_z (α - 1) hint3]
  have hint1_prod := integrableOn_meridionalHalfPlane_iff_prod.mp hint1
  have hint2_prod := integrableOn_meridionalHalfPlane_iff_prod.mp hint2
  have hint3_prod := integrableOn_meridionalHalfPlane_iff_prod.mp hint3
  have hI1 : Integrable (fun z ↦ ∫ r in Ioi (0 : ℝ), partialRho u (r, z) * v (r, z) * r ^ α) :=
    hint1_prod.integral_prod_right
  have hI3 : Integrable (fun z ↦ ∫ r in Ioi (0 : ℝ), u (r, z) * v (r, z) * r ^ (α - 1)) :=
    hint3_prod.integral_prod_right
  have hae1 : ∀ᵐ z : ℝ, IntegrableOn (fun r ↦ partialRho u (r, z) * v (r, z) * r ^ α) (Ioi 0) :=
    hint1_prod.prod_left_ae
  have hae2 : ∀ᵐ z : ℝ, IntegrableOn (fun r ↦ u (r, z) * partialRho v (r, z) * r ^ α) (Ioi 0) :=
    hint2_prod.prod_left_ae
  have hae3 : ∀ᵐ z : ℝ, IntegrableOn (fun r ↦ u (r, z) * v (r, z) * r ^ (α - 1)) (Ioi 0) :=
    hint3_prod.prod_left_ae
  have hslice : ∀ᵐ z : ℝ,
      (∫ r in Ioi (0 : ℝ), u (r, z) * partialRho v (r, z) * r ^ α) =
        -(∫ r in Ioi (0 : ℝ), partialRho u (r, z) * v (r, z) * r ^ α) -
          α * ∫ r in Ioi (0 : ℝ), u (r, z) * v (r, z) * r ^ (α - 1) := by
    filter_upwards [hae1, hae2, hae3, h0, htop] with z hz1 hz2 hz3 hz0 hztop
    have hd_prod : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r' ↦ u (r', z) * v (r', z) * r' ^ α)
        (partialRho u (r, z) * v (r, z) * r ^ α + u (r, z) * partialRho v (r, z) * r ^ α +
          α * (u (r, z) * v (r, z) * r ^ (α - 1))) r := by
      intro r (hr : 0 < r)
      have hmem : (r, z) ∈ meridionalHalfPlane := (mem_meridionalHalfPlane_iff (r, z)).mpr hr
      have hdu := hasDerivAt_partialRho_slice
        ((hu (r, z) hmem).differentiableAt (isOpen_meridionalHalfPlane.mem_nhds hmem))
      have hdv := hasDerivAt_partialRho_slice
        ((hv (r, z) hmem).differentiableAt (isOpen_meridionalHalfPlane.mem_nhds hmem))
      have hdr := Real.hasDerivAt_rpow_const (x := r) (p := α) (Or.inl hr.ne')
      have huv : HasDerivAt (fun r' ↦ u (r', z) * v (r', z))
          (partialRho u (r, z) * v (r, z) + u (r, z) * partialRho v (r, z)) r := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hdu.fun_mul hdv
      convert huv.fun_mul hdr using 1
      ring
    have h12 : IntegrableOn
        (fun r ↦ partialRho u (r, z) * v (r, z) * r ^ α +
          u (r, z) * partialRho v (r, z) * r ^ α) (Ioi 0) := hz1.add hz2
    have h3 : IntegrableOn (fun r ↦ α * (u (r, z) * v (r, z) * r ^ (α - 1))) (Ioi 0) :=
      hz3.const_mul α
    have hzero := integral_Ioi_hasDerivAt_eq_zero hd_prod (h12.add h3) hz0 hztop
    rw [integral_add h12 h3, integral_add hz1 hz2, integral_const_mul] at hzero
    linarith
  have hI1_neg : Integrable (fun z ↦ -∫ r in Ioi (0 : ℝ), partialRho u (r, z) * v (r, z) * r ^ α) :=
    hI1.neg
  have hI3_mul : Integrable (fun z ↦ α * ∫ r in Ioi (0 : ℝ), u (r, z) * v (r, z) * r ^ (α - 1)) :=
    hI3.const_mul α
  rw [integral_congr_ae hslice, integral_sub hI1_neg hI3_mul, integral_neg, integral_const_mul]

/-- Two-dimensional axial integration by parts on $(0, \infty) \times \mathbb{R}$ against
$d\mu_\alpha = r^\alpha\,dr\,dz$. -/
theorem integral_meridional_partialZ_mul_eq {α : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : DifferentiableOn ℝ u meridionalHalfPlane)
    (hv : DifferentiableOn ℝ v meridionalHalfPlane)
    (hint0 : IntegrableOn (fun p ↦ u p * v p * p.1 ^ α) meridionalHalfPlane)
    (hint1 : IntegrableOn (fun p ↦ partialZ u p * v p * p.1 ^ α) meridionalHalfPlane)
    (hint2 : IntegrableOn (fun p ↦ u p * partialZ v p * p.1 ^ α) meridionalHalfPlane) :
    ∫ p, u p * partialZ v p ∂(meridionalMeasure α) =
      -∫ p, partialZ u p * v p ∂(meridionalMeasure α) := by
  rw [integral_meridionalMeasure_fubini_r α hint2, integral_meridionalMeasure_fubini_r α hint1]
  have hint0_prod := integrableOn_meridionalHalfPlane_iff_prod.mp hint0
  have hint1_prod := integrableOn_meridionalHalfPlane_iff_prod.mp hint1
  have hint2_prod := integrableOn_meridionalHalfPlane_iff_prod.mp hint2
  have hae0 : ∀ᵐ r : ℝ ∂(volume.restrict (Ioi 0)),
      Integrable (fun z ↦ u (r, z) * v (r, z) * r ^ α) :=
    hint0_prod.prod_right_ae
  have hae1 : ∀ᵐ r : ℝ ∂(volume.restrict (Ioi 0)),
      Integrable (fun z ↦ partialZ u (r, z) * v (r, z) * r ^ α) :=
    hint1_prod.prod_right_ae
  have hae2 : ∀ᵐ r : ℝ ∂(volume.restrict (Ioi 0)),
      Integrable (fun z ↦ u (r, z) * partialZ v (r, z) * r ^ α) :=
    hint2_prod.prod_right_ae
  have hslice : ∀ᵐ r : ℝ ∂(volume.restrict (Ioi 0)),
      (∫ z : ℝ, u (r, z) * partialZ v (r, z) * r ^ α) =
        -(∫ z : ℝ, partialZ u (r, z) * v (r, z) * r ^ α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae0, hae1, hae2] with r (hr : 0 < r)
      hr0 hr1 hr2
    have hd_prod : ∀ z : ℝ, HasDerivAt (fun z' ↦ u (r, z') * v (r, z') * r ^ α)
        (partialZ u (r, z) * v (r, z) * r ^ α + u (r, z) * partialZ v (r, z) * r ^ α) z := by
      intro z
      have hmem : (r, z) ∈ meridionalHalfPlane := (mem_meridionalHalfPlane_iff (r, z)).mpr hr
      have hdu := hasDerivAt_partialZ_slice
        ((hu (r, z) hmem).differentiableAt (isOpen_meridionalHalfPlane.mem_nhds hmem))
      have hdv := hasDerivAt_partialZ_slice
        ((hv (r, z) hmem).differentiableAt (isOpen_meridionalHalfPlane.mem_nhds hmem))
      have huv : HasDerivAt (fun z' ↦ u (r, z') * v (r, z'))
          (partialZ u (r, z) * v (r, z) + u (r, z) * partialZ v (r, z)) z := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hdu.fun_mul hdv
      convert huv.mul_const (r ^ α) using 1
      ring
    have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hd_prod (hr1.add hr2) hr0
    rw [integral_add hr1 hr2] at hzero
    linarith
  rw [setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp hslice),
    integral_neg]

end Papers.arxiv_2605_01875

