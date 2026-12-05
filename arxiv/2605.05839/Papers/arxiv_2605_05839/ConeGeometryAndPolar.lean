module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Cone Submanifold Geometry, Polar Integration, and Radial Dyadic Bounds

This module formalizes the characteristic cone submanifold inclusions, non-degeneracy of
$\Upsilon_0|_{\mathcal{C}}$, Lemma 1 (non-stationarity of $\Phi$), polar integration over
$\mathcal{C}$, the shifted ray integral representation, the Schwartz lift of $\widetilde{v}_0$,
and Lemma 2 (radial derivative bounds) from `arXiv:2605.05839`.

## Main declarations

- `Papers.arxiv_2605_05839.coneC0_eq_sep_coneC_diff_coneC1`,
  `Papers.arxiv_2605_05839.stationaryRays_subset_coneC_diff`,
  `Papers.arxiv_2605_05839.exists_tangent_coneC_upsilon0_ne_zero`: submanifold decompositions
  and non-degeneracy of $\Upsilon_0|_{\mathcal{C}}$ on $\mathcal{C}_0$.
- `Papers.arxiv_2605_05839.lemma1_dPhi_on_coneC0_ne_zero`,
  `Papers.arxiv_2605_05839.lemma1_dPhi_on_coneC_ne_zero`: Lemma 1 non-stationarity of $\Phi$.
- `Papers.arxiv_2605_05839.integral_coneMeasure_eq`,
  `Papers.arxiv_2605_05839.cutoffRayIntegral_eq_shifted`: polar surface integration formula on
  $\mathcal{C}$ and shifted amplitude representation of $I^\beta_{\varkappa, j}(\tau)$.
- `Papers.arxiv_2605_05839.initFourierSchwartz`,
  `Papers.arxiv_2605_05839.lemma2_iteratedDeriv_dyadicAmp_coneParam_le`: Schwartz lift of
  $\widetilde{v}_0$ and Lemma 2 radial derivative bounds on $a^\beta_j(r\zeta, r\sigma)$.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Cone submanifolds and polar volume form `\label{dS-coord}`, `\label{Ups0-nondeg}` (lines
    304–325, 471–518).
  - Lemma 1 `\label{ddPhi-ne0}`, `\label{dPhi-ne-0}` (lines 520–576).
  - Lemma 2 `\label{aj-r-est}`, `\label{ajbe-full}` (lines 582–627).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv RealInnerProductSpace
  SchwartzMap Topology

/-! ### 1. Cone Submanifold Inclusions, Continuous Linear Maps, and Non-Degeneracy -/

/-- Continuous linear projection `fstX : Spacetime d n →L[ℝ] SpaceX d`. -/
def fstXCLM (d n : ℕ) : Spacetime d n →L[ℝ] SpaceX d :=
  LinearMap.toContinuousLinearMap
    { toFun := fstX
      map_add' := fstX_add
      map_smul' := fstX_smul }

/-- Continuous linear projection `sndY : Spacetime d n →L[ℝ] SpaceY n`. -/
def sndYCLM (d n : ℕ) : Spacetime d n →L[ℝ] SpaceY n :=
  LinearMap.toContinuousLinearMap
    { toFun := sndY
      map_add' := sndY_add
      map_smul' := sndY_smul }

/-- Continuous linear coordinate `headCoord : ℝ^{m+1} →L[ℝ] ℝ`. -/
def headCoordCLM (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := headCoord
      map_add' := headCoord_add
      map_smul' := headCoord_smul }

/-- Continuous linear projection `tailCoords : ℝ^{m+1} →L[ℝ] ℝ^m`. -/
def tailCoordsCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := tailCoords
      map_add' := tailCoords_add
      map_smul' := tailCoords_smul }

@[simp]
theorem fstXCLM_apply {d n : ℕ} (z : Spacetime d n) : fstXCLM d n z = fstX z := by rfl

@[simp]
theorem sndYCLM_apply {d n : ℕ} (z : Spacetime d n) : sndYCLM d n z = sndY z := by rfl

@[simp]
theorem headCoordCLM_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    headCoordCLM m x = headCoord x := by rfl

@[simp]
theorem tailCoordsCLM_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    tailCoordsCLM m x = tailCoords x := by rfl

/-- Continuous linear map wrapper for `upsilon0`. -/
private def upsilon0CLM (d n : ℕ) : Spacetime d n →L[ℝ] ℝ :=
  (headCoordCLM d).comp (fstXCLM d n) + (headCoordCLM n).comp (sndYCLM d n)

/-- Continuous linear map wrapper for `phasePhi θ om`. -/
private def phasePhiCLM {d n : ℕ} (θ : SphereX d) (om : SphereY n) : Spacetime d n →L[ℝ] ℝ :=
  (innerSL ℝ θ.1).comp (fstXCLM d n) - (innerSL ℝ om.1).comp (sndYCLM d n)

private theorem upsilon0CLM_eq (d n : ℕ) :
    (upsilon0CLM d n : Spacetime d n → ℝ) = upsilon0 := by
  ext z; simp [upsilon0CLM, upsilon0_def]

private theorem phasePhiCLM_eq {d n : ℕ} (θ : SphereX d) (om : SphereY n) :
    (phasePhiCLM θ om : Spacetime d n → ℝ) = phasePhi θ om := by
  ext z; simp [phasePhiCLM, phasePhi_def]

/-- Inclusion $\mathcal{C}_0 \subseteq \mathcal{C}$. -/
theorem coneC0_subset_coneC {d n : ℕ} : coneC0 d n ⊆ coneC d n := by
  intro z hz
  rw [mem_coneC0_iff] at hz
  exact mem_coneC_iff.mpr ⟨hz.1, hz.2.1⟩

/-- Inclusion $\mathcal{C}_1 \subseteq \mathcal{C}$. -/
theorem coneC1_subset_coneC {d n : ℕ} : coneC1 d n ⊆ coneC d n := by
  intro z hz
  rw [mem_coneC1_iff] at hz
  exact mem_coneC_iff.mpr ⟨hz.1, hz.2.1⟩

/-- Disjointness of $\mathcal{C}_0$ and $\mathcal{C}_1$. -/
theorem disjoint_coneC0_coneC1 {d n : ℕ} : Disjoint (coneC0 d n) (coneC1 d n) := by
  rw [Set.disjoint_left]
  intro z hz0 hz1
  rw [mem_coneC0_iff] at hz0
  rw [mem_coneC1_iff] at hz1
  exact hz0.2.2.2.2 hz1.2.2.2.1

/-- Characterization of $\mathcal{C}_1 \subseteq \mathcal{C}$ by vanishing of
$|\Upsilon_0(\xi, \eta)| + |\overline{\xi}| + |\overline{\eta}|$. -/
theorem mem_coneC1_iff_coneC_and_sum_zero {d n : ℕ} {z : Spacetime d n} (hz : z ∈ coneC d n) :
    z ∈ coneC1 d n ↔
      |upsilon0 z| + ‖tailCoords (fstX z)‖ + ‖tailCoords (sndY z)‖ = 0 := by
  rw [mem_coneC_iff] at hz
  rw [mem_coneC1_iff]
  refine ⟨fun h ↦ by simp [h.2.2.1, h.2.2.2.1, h.2.2.2.2], fun hsum ↦ ?_⟩
  have h1 : |upsilon0 z| = 0 := by
    linarith [abs_nonneg (upsilon0 z), norm_nonneg (tailCoords (fstX z)),
      norm_nonneg (tailCoords (sndY z))]
  have h2 : ‖tailCoords (fstX z)‖ = 0 := by
    linarith [abs_nonneg (upsilon0 z), norm_nonneg (tailCoords (fstX z)),
      norm_nonneg (tailCoords (sndY z))]
  have h3 : ‖tailCoords (sndY z)‖ = 0 := by
    linarith [abs_nonneg (upsilon0 z), norm_nonneg (tailCoords (fstX z)),
      norm_nonneg (tailCoords (sndY z))]
  exact ⟨hz.1, hz.2, abs_eq_zero.mp h1, h2, h3⟩

/-- Level-set representation $\mathcal{C}_0 = \{(\xi, \eta) \in \mathcal{C} \setminus \mathcal{C}_1
\mid \Upsilon_0(\xi, \eta) = 0\}$. -/
theorem coneC0_eq_sep_coneC_diff_coneC1 {d n : ℕ} :
    coneC0 d n = {z ∈ coneC d n \ coneC1 d n | upsilon0 z = 0} := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hz' := mem_coneC0_iff.mp hz
    exact ⟨⟨coneC0_subset_coneC hz, fun hz1 ↦ disjoint_coneC0_coneC1.le_bot ⟨hz, hz1⟩⟩, hz'.2.2.1⟩
  · rintro ⟨⟨hzC, hz1⟩, hups0⟩
    rcases mem_coneC_iff.mp hzC with ⟨hz0, hups⟩
    have hhead : headCoord (sndY z) = -headCoord (fstX z) := by
      rw [upsilon0_def] at hups0; linarith
    have hsq : ‖tailCoords (fstX z)‖ ^ 2 = ‖tailCoords (sndY z)‖ ^ 2 := by
      have hx := norm_sq_eq_headCoord_add_tailCoords (fstX z)
      have hy := norm_sq_eq_headCoord_add_tailCoords (sndY z)
      rw [upsilon_def] at hups
      rw [hhead] at hy
      linarith
    have hnorm_eq : ‖tailCoords (fstX z)‖ = ‖tailCoords (sndY z)‖ := by
      nlinarith [norm_nonneg (tailCoords (fstX z)), norm_nonneg (tailCoords (sndY z))]
    have hne : ‖tailCoords (fstX z)‖ ≠ 0 := by
      intro h0
      exact hz1 (mem_coneC1_iff.mpr ⟨hz0, hups, hups0, h0, hnorm_eq.symm.trans h0⟩)
    exact mem_coneC0_iff.mpr ⟨hz0, hups, hups0, hnorm_eq, hne⟩

/-- Stationary-ray inclusion $\mathcal{C}_{\mathrm{st}} \subseteq
\mathcal{C} \setminus (\mathcal{C}_0 \cup \mathcal{C}_1)$ under $\theta_0 + \omega_0 \neq 0$. -/
theorem stationaryRays_subset_coneC_diff {d n : ℕ} {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) :
    stationaryRays θ om ⊆ coneC d n \ (coneC0 d n ∪ coneC1 d n) := by
  intro z hz
  rcases mem_stationaryRays_iff.mp hz with ⟨r, hr, hzr⟩
  have haux : ∀ s : ℝ, s ≠ 0 →
      mkXY (s • θ.1) (s • om.1) ∈ coneC d n \ (coneC0 d n ∪ coneC1 d n) := by
    intro s hs
    refine ⟨mem_coneC_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro h0
      have hnorm : ‖fstX (mkXY (s • θ.1) (s • om.1))‖ = 0 := by simp [h0]
      simp only [fstX_mkXY, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere θ, mul_one,
        abs_eq_zero] at hnorm
      exact hs hnorm
    · simp [norm_smul, norm_eq_of_mem_sphere]
    · rintro (h0 | h1)
      · have hu := (mem_coneC0_iff.mp h0).2.2.1
        simp only [upsilon0_mkXY, headCoord_smul, ← mul_add] at hu
        exact mul_ne_zero hs hnt hu
      · have hu := (mem_coneC1_iff.mp h1).2.2.1
        simp only [upsilon0_mkXY, headCoord_smul, ← mul_add] at hu
        exact mul_ne_zero hs hnt hu
  rcases hzr with rfl | rfl
  · exact haux r hr.ne'
  · exact haux (-r) (neg_ne_zero.mpr hr.ne')

/-- Fréchet differentiability of $\Upsilon(\xi, \eta) = |\xi|^2 - |\eta|^2$. -/
theorem hasFDerivAt_upsilon {d n : ℕ} (z : Spacetime d n) :
    HasFDerivAt (upsilon (d := d) (n := n))
      ((2 : ℝ) • ((innerSL ℝ (fstX z)).comp (fstXCLM d n)) -
        (2 : ℝ) • ((innerSL ℝ (sndY z)).comp (sndYCLM d n))) z := by
  have hx : HasFDerivAt (fun w : Spacetime d n ↦ ‖fstX w‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (fstX z)).comp (fstXCLM d n))) z := by
    have h1 := ((fstXCLM d n).hasFDerivAt (x := z)).norm_sq
    rw [two_nsmul, ← two_smul ℝ] at h1
    exact h1
  have hy : HasFDerivAt (fun w : Spacetime d n ↦ ‖sndY w‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (sndY z)).comp (sndYCLM d n))) z := by
    have h1 := ((sndYCLM d n).hasFDerivAt (x := z)).norm_sq
    rw [two_nsmul, ← two_smul ℝ] at h1
    exact h1
  have heq : (upsilon (d := d) (n := n)) = fun w ↦ ‖fstX w‖ ^ 2 - ‖sndY w‖ ^ 2 := by
    ext w; exact upsilon_def w
  rw [heq]
  exact hx.sub hy

/-- Explicit formula for $d\Upsilon(\xi, \eta)(v) = 2\xi \cdot v_x - 2\eta \cdot v_y$. -/
@[simp]
theorem fderiv_upsilon_apply {d n : ℕ} (z v : Spacetime d n) :
    fderiv ℝ upsilon z v = 2 * ⟪fstX z, fstX v⟫_ℝ - 2 * ⟪sndY z, sndY v⟫_ℝ := by
  rw [(hasFDerivAt_upsilon z).fderiv]
  simp

/-- Fréchet differentiability of $\Upsilon_0(\xi, \eta) = \xi_0 + \eta_0$. -/
theorem hasFDerivAt_upsilon0 {d n : ℕ} (z : Spacetime d n) :
    HasFDerivAt (upsilon0 (d := d) (n := n))
      ((headCoordCLM d).comp (fstXCLM d n) + (headCoordCLM n).comp (sndYCLM d n)) z := by
  rw [← upsilon0CLM_eq d n]
  exact (upsilon0CLM d n).hasFDerivAt

/-- Explicit formula for $d\Upsilon_0(\xi, \eta)(v) = v_{x,0} + v_{y,0}$. -/
@[simp]
theorem fderiv_upsilon0_apply {d n : ℕ} (z v : Spacetime d n) :
    fderiv ℝ upsilon0 z v = headCoord (fstX v) + headCoord (sndY v) := by
  rw [(hasFDerivAt_upsilon0 z).fderiv]
  simp

/-- Fréchet differentiability of $\Phi(\xi, \eta) = \theta \cdot \xi - \omega \cdot \eta$. -/
theorem hasFDerivAt_phasePhi {d n : ℕ} (θ : SphereX d) (om : SphereY n) (z : Spacetime d n) :
    HasFDerivAt (phasePhi θ om)
      ((innerSL ℝ θ.1).comp (fstXCLM d n) - (innerSL ℝ om.1).comp (sndYCLM d n)) z := by
  rw [← phasePhiCLM_eq θ om]
  exact (phasePhiCLM θ om).hasFDerivAt

/-- Explicit formula for $d\Phi(\xi, \eta)(v) = \theta \cdot v_x - \omega \cdot v_y$. -/
@[simp]
theorem fderiv_phasePhi_apply {d n : ℕ} (θ : SphereX d) (om : SphereY n) (z v : Spacetime d n) :
    fderiv ℝ (phasePhi θ om) z v = ⟪θ.1, fstX v⟫_ℝ - ⟪om.1, sndY v⟫_ℝ := by
  rw [(hasFDerivAt_phasePhi θ om z).fderiv]
  simp

/-- Smoothness of $\Upsilon$ on $\mathbb{R}^{N+2}$. -/
theorem contDiff_upsilon {d n : ℕ} : ContDiff ℝ ∞ (upsilon (d := d) (n := n)) := by
  have hx : ContDiff ℝ ∞ (fun z : Spacetime d n ↦ ⟪fstXCLM d n z, fstXCLM d n z⟫_ℝ) :=
    (fstXCLM d n).contDiff.inner ℝ (fstXCLM d n).contDiff
  have hy : ContDiff ℝ ∞ (fun z : Spacetime d n ↦ ⟪sndYCLM d n z, sndYCLM d n z⟫_ℝ) :=
    (sndYCLM d n).contDiff.inner ℝ (sndYCLM d n).contDiff
  have heq : (upsilon (d := d) (n := n)) =
      fun z ↦ ⟪fstXCLM d n z, fstXCLM d n z⟫_ℝ - ⟪sndYCLM d n z, sndYCLM d n z⟫_ℝ := by
    ext z; simp [upsilon_def]
  rw [heq]
  exact hx.sub hy

/-- Smoothness of $\Upsilon_0$ on $\mathbb{R}^{N+2}$. -/
theorem contDiff_upsilon0 {d n : ℕ} : ContDiff ℝ ∞ (upsilon0 (d := d) (n := n)) := by
  rw [← upsilon0CLM_eq d n]
  exact (upsilon0CLM d n).contDiff

/-- Smoothness of $\Phi(\theta, \omega, \cdot)$ on $\mathbb{R}^{N+2}$. -/
theorem contDiff_phasePhi {d n : ℕ} (θ : SphereX d) (om : SphereY n) :
    ContDiff ℝ ∞ (phasePhi θ om) := by
  rw [← phasePhiCLM_eq θ om]
  exact (phasePhiCLM θ om).contDiff

/-- Nonvanishing of $d(\Upsilon_0|_{\mathcal{C}})(\xi, \eta)$ at every $(\xi, \eta) \in
\mathcal{C}_0$. -/
theorem exists_tangent_coneC_upsilon0_ne_zero {d n : ℕ} {z : Spacetime d n}
    (hz : z ∈ coneC0 d n) :
    ∃ v : Spacetime d n, fderiv ℝ upsilon z v = 0 ∧ fderiv ℝ upsilon0 z v ≠ 0 := by
  have hz' := mem_coneC0_iff.mp hz
  set ξ₀ := headCoord (fstX z)
  set ξBar := tailCoords (fstX z)
  have hne : ‖ξBar‖ ^ 2 ≠ 0 := pow_ne_zero 2 hz'.2.2.2.2
  refine ⟨mkXY (consCoords 1 (-(ξ₀ / ‖ξBar‖ ^ 2) • ξBar)) 0, ?_, ?_⟩
  · rw [fderiv_upsilon_apply, fstX_mkXY, sndY_mkXY, inner_zero_right, mul_zero, sub_zero,
      inner_eq_headCoord_add_tailCoords, headCoord_consCoords, tailCoords_consCoords,
      inner_smul_right, real_inner_self_eq_norm_sq]
    have hdiv : -(ξ₀ / ‖ξBar‖ ^ 2) * ‖ξBar‖ ^ 2 = -ξ₀ := by
      rw [neg_mul, div_mul_cancel₀ ξ₀ hne]
    change 2 * (ξ₀ * 1 + -(ξ₀ / ‖ξBar‖ ^ 2) * ‖ξBar‖ ^ 2) = 0
    rw [hdiv]
    ring
  · rw [fderiv_upsilon0_apply, fstX_mkXY, sndY_mkXY, headCoord_consCoords, headCoord_zero, add_zero]
    exact one_ne_zero

/-! ### 2. Lemma 1: Non-Stationarity of the Phase $\Phi$ on $\mathcal{C}_0$ and $\mathcal{C}$ -/

/-- **Lemma 1, part 1**: under $\theta_0 + \omega_0 \neq 0$, at every
$(\xi, \eta) \in \mathcal{C}_0$ there exists $v \in T_{(\xi, \eta)} \mathcal{C}_0 =
\ker d\Upsilon(\xi, \eta) \cap \ker d\Upsilon_0(\xi, \eta)$ with $d\Phi(\xi, \eta)(v) \neq 0$. -/
theorem lemma1_dPhi_on_coneC0_ne_zero {d n : ℕ} {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {z : Spacetime d n} (hz : z ∈ coneC0 d n) :
    ∃ v : Spacetime d n,
      fderiv ℝ upsilon z v = 0 ∧ fderiv ℝ upsilon0 z v = 0 ∧ fderiv ℝ (phasePhi θ om) z v ≠ 0 := by
  have hz' := mem_coneC0_iff.mp hz
  set ξ₀ := headCoord (fstX z)
  set η₀ := headCoord (sndY z)
  set ξBar := tailCoords (fstX z)
  set ηBar := tailCoords (sndY z)
  have hsum0 : ξ₀ + η₀ = 0 := by
    have h0 := hz'.2.2.1; rw [upsilon0_def] at h0; exact h0
  have hnorm_eq : ‖ξBar‖ = ‖ηBar‖ := hz'.2.2.2.1
  have hne : ‖ξBar‖ ^ 2 ≠ 0 := pow_ne_zero 2 hz'.2.2.2.2
  let c := ξ₀ / ‖ξBar‖ ^ 2
  let v₁ : Spacetime d n := mkXY (consCoords 1 (-c • ξBar)) (consCoords (-1) (-c • ηBar))
  let v₂ : Spacetime d n := mkXY (consCoords 0 ξBar) (consCoords 0 ηBar)
  have hv₁_ups : fderiv ℝ upsilon z v₁ = 0 := by
    rw [fderiv_upsilon_apply, fstX_mkXY, sndY_mkXY,
      inner_eq_headCoord_add_tailCoords (fstX z), inner_eq_headCoord_add_tailCoords (sndY z),
      headCoord_consCoords, tailCoords_consCoords, headCoord_consCoords, tailCoords_consCoords,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    change 2 * (ξ₀ * 1 + -c * ‖ξBar‖ ^ 2) - 2 * (η₀ * -1 + -c * ‖ηBar‖ ^ 2) = 0
    rw [← hnorm_eq]
    have hc : c * ‖ξBar‖ ^ 2 = ξ₀ := div_mul_cancel₀ ξ₀ hne
    linarith
  have hv₁_ups0 : fderiv ℝ upsilon0 z v₁ = 0 := by
    simp [v₁]
  have hv₂_ups : fderiv ℝ upsilon z v₂ = 0 := by
    rw [fderiv_upsilon_apply, fstX_mkXY, sndY_mkXY,
      inner_eq_headCoord_add_tailCoords (fstX z), inner_eq_headCoord_add_tailCoords (sndY z),
      headCoord_consCoords, tailCoords_consCoords, headCoord_consCoords, tailCoords_consCoords,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    change 2 * (ξ₀ * 0 + ‖ξBar‖ ^ 2) - 2 * (η₀ * 0 + ‖ηBar‖ ^ 2) = 0
    rw [hnorm_eq]
    ring
  have hv₂_ups0 : fderiv ℝ upsilon0 z v₂ = 0 := by
    simp [v₂]
  by_cases h1 : fderiv ℝ (phasePhi θ om) z v₁ ≠ 0
  · exact ⟨v₁, hv₁_ups, hv₁_ups0, h1⟩
  · push Not at h1
    refine ⟨v₂, hv₂_ups, hv₂_ups0, fun h2 ↦ hnt ?_⟩
    have hcomb : fderiv ℝ (phasePhi θ om) z (v₁ + c • v₂) = 0 := by
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, h1, h2, smul_zero, add_zero]
    have hxcomb : consCoords 1 (-c • ξBar) + c • consCoords 0 ξBar = consCoords 1 0 := by
      rw [← consCoords_headCoord_tailCoords (consCoords 1 (-c • ξBar) + c • consCoords 0 ξBar)]
      simp
    have hycomb : consCoords (-1) (-c • ηBar) + c • consCoords 0 ηBar = consCoords (-1) 0 := by
      rw [← consCoords_headCoord_tailCoords
        (consCoords (-1) (-c • ηBar) + c • consCoords 0 ηBar)]
      simp
    have hvcomb : v₁ + c • v₂ = mkXY (consCoords 1 0) (consCoords (-1) 0) := by
      dsimp [v₁, v₂]
      rw [← mkXY_smul, ← mkXY_add, hxcomb, hycomb]
    rw [hvcomb, fderiv_phasePhi_apply, fstX_mkXY, sndY_mkXY,
      inner_eq_headCoord_add_tailCoords θ.1, inner_eq_headCoord_add_tailCoords om.1] at hcomb
    simp only [headCoord_consCoords, tailCoords_consCoords, inner_zero_right, add_zero, mul_one,
      mul_neg, sub_neg_eq_add] at hcomb
    exact hcomb

/-- **Lemma 1, part 2**: at every
$(\xi, \eta) \in \mathcal{C} \setminus \mathcal{C}_{\mathrm{st}}$ there exists
$v \in T_{(\xi, \eta)} \mathcal{C} = \ker d\Upsilon(\xi, \eta)$ with
$d\Phi(\xi, \eta)(v) \neq 0$. -/
theorem lemma1_dPhi_on_coneC_ne_zero {d n : ℕ} {θ : SphereX d} {om : SphereY n}
    {z : Spacetime d n} (hz : z ∈ coneC d n \ stationaryRays θ om) :
    ∃ v : Spacetime d n, fderiv ℝ upsilon z v = 0 ∧ fderiv ℝ (phasePhi θ om) z v ≠ 0 := by
  have hzC := mem_coneC_iff.mp hz.1
  let u : Spacetime d n := mkXY (fstX z) (-sndY z)
  let w : Spacetime d n := mkXY θ.1 (-om.1)
  have hu_norm_sq : ‖u‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_mkXY, norm_neg, ← norm_sq_spacetime_eq]
  have hu_ne : ‖u‖ ^ 2 ≠ 0 := by
    rw [hu_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hzC.1)
  let α : ℝ := ⟪u, w⟫_ℝ / ‖u‖ ^ 2
  let v : Spacetime d n := w - α • u
  have huv : ⟪u, v⟫_ℝ = 0 := by
    dsimp [v]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hmul : α * ‖u‖ ^ 2 = ⟪u, w⟫_ℝ := div_mul_cancel₀ ⟪u, w⟫_ℝ hu_ne
    linarith
  have hv_ups : fderiv ℝ upsilon z v = 0 := by
    have heq : fderiv ℝ upsilon z v = 2 * ⟪u, v⟫_ℝ := by
      rw [fderiv_upsilon_apply, inner_spacetime_eq]
      simp [u, inner_neg_left]
      ring
    rw [heq, huv, mul_zero]
  refine ⟨v, hv_ups, fun hv_phi ↦ hz.2 ?_⟩
  have hphi_eq : fderiv ℝ (phasePhi θ om) z v = ⟪w, v⟫_ℝ := by
    rw [fderiv_phasePhi_apply, inner_spacetime_eq]
    simp [w, inner_neg_left, sub_eq_add_neg]
  have hnorm_v : ‖v‖ ^ 2 = 0 := by
    have hwv : ⟪w, v⟫_ℝ = 0 := hphi_eq ▸ hv_phi
    have hvv : ⟪v, v⟫_ℝ = ⟪w, v⟫_ℝ - α * ⟪u, v⟫_ℝ := by
      dsimp [v]
      rw [inner_sub_left, inner_smul_left]
      simp
    rw [← real_inner_self_eq_norm_sq, hvv, hwv, huv]
    ring
  have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_v)
  have hw_eq : w = α • u := sub_eq_zero.mp hv0
  have hθ : θ.1 = α • fstX z := by
    have := congrArg fstX hw_eq
    simpa [w, u] using this
  have hom : om.1 = α • sndY z := by
    have := congrArg sndY hw_eq
    simp only [w, u, sndY_mkXY, sndY_smul, smul_neg, neg_inj] at this
    exact this
  have hα_ne : α ≠ 0 := by
    intro h0
    have hnorm : ‖θ.1‖ = 0 := by simp [hθ, h0]
    rw [norm_eq_of_mem_sphere θ] at hnorm
    exact one_ne_zero hnorm
  rw [mem_stationaryRays_iff]
  rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
  · refine ⟨(-α)⁻¹, inv_pos.mpr (neg_pos.mpr hα_neg), Or.inr ?_⟩
    have hmul : -(-α)⁻¹ * α = 1 := by
      rw [neg_inv, neg_neg, inv_mul_cancel₀ hα_ne]
    rw [← mkXY_fstX_sndY z, hθ, hom]
    congr 1 <;> rw [smul_smul, hmul, one_smul]
  · refine ⟨α⁻¹, inv_pos.mpr hα_pos, Or.inl ?_⟩
    rw [← mkXY_fstX_sndY z, hθ, hom]
    congr 1 <;> rw [smul_smul, inv_mul_cancel₀ hα_ne, one_smul]

/-! ### 3. Polar Cone Integral & Shifted Ray Integral Identities -/

/-- Continuity of the polar parameterization `(p, r) ↦ coneParam p.1.1 p.1.2 r`. -/
private theorem continuous_coneParam_uncurry {d n : ℕ} :
    Continuous (fun p : SigmaManifold d n × ℝ ↦ coneParam p.1.1 p.1.2 p.2) := by
  have hx : Continuous (fun p : SigmaManifold d n × ℝ ↦ p.2 • (p.1.1 : SpaceX d)) :=
    continuous_snd.smul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  have hy : Continuous (fun p : SigmaManifold d n × ℝ ↦ p.2 • (p.1.2 : SpaceY n)) :=
    continuous_snd.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  have hmk : Continuous (fun q : SpaceX d × SpaceY n ↦ mkXY q.1 q.2) := by
    let L : SpaceX d × SpaceY n →ₗ[ℝ] Spacetime d n :=
      { toFun := fun q ↦ mkXY q.1 q.2
        map_add' := fun q₁ q₂ ↦ mkXY_add q₁.1 q₂.1 q₁.2 q₂.2
        map_smul' := fun r q ↦ mkXY_smul r q.1 q.2 }
    exact L.continuous_of_finiteDimensional
  have heq : (fun p : SigmaManifold d n × ℝ ↦ coneParam p.1.1 p.1.2 p.2) =
      (fun q : SpaceX d × SpaceY n ↦ mkXY q.1 q.2) ∘
        (fun p : SigmaManifold d n × ℝ ↦ (p.2 • (p.1.1 : SpaceX d), p.2 • (p.1.2 : SpaceY n))) := by
    ext p; simp [coneParam_def]
  rw [heq]
  exact hmk.comp (hx.prodMk hy)

private theorem measurableSet_coneC (d n : ℕ) : MeasurableSet (coneC d n) := by
  have h1 : coneC d n = ({0} : Set (Spacetime d n))ᶜ ∩ {z | upsilon z = 0} := by
    ext z; simp [mem_coneC_iff]
  rw [h1]
  exact isClosed_singleton.isOpen_compl.measurableSet.inter
    (isClosed_eq contDiff_upsilon.continuous continuous_const).measurableSet

/-- The complement of $\mathcal{C}$ has zero surface measure under `coneMeasure`. -/
theorem coneMeasure_compl_coneC_eq_zero (d n : ℕ) :
    coneMeasure d n (coneC d n)ᶜ = 0 := by
  rw [coneMeasure_def,
    Measure.map_apply continuous_coneParam_uncurry.measurable (measurableSet_coneC d n).compl]
  have hsub : (fun p : SigmaManifold d n × ℝ ↦ coneParam p.1.1 p.1.2 p.2) ⁻¹' (coneC d n)ᶜ ⊆
      univ ×ˢ (Ioi (0 : ℝ))ᶜ := by
    rintro ⟨⟨ζ, σ⟩, r⟩ hr
    refine ⟨trivial, fun hrpos ↦ hr (coneParam_mem_coneC ζ σ hrpos)⟩
  refine measure_mono_null hsub ?_
  rw [Measure.prod_prod]
  have hzero : ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun r ↦ ENNReal.ofReal ((1 / 2 : ℝ) * r ^ (d + n - 1)))) (Ioi (0 : ℝ))ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_restrict measurableSet_Ioi.compl,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  rw [hzero, mul_zero]

/-- Polar surface integral identity: for any `coneMeasure`-integrable
function $F : \mathbb{R}^{N+2} \to \mathbb{C}$, integration over $\mathcal{C}$ decomposes into
iterated integration over $\mathbb{R}_+$ and $\Sigma = S^d \times S^n$. -/
theorem integral_coneMeasure_eq {d n : ℕ} {F : Spacetime d n → ℂ}
    (hF : Integrable F (coneMeasure d n)) :
    ∫ z, F z ∂(coneMeasure d n) =
      ∫ r in Ioi (0 : ℝ), (((1 / 2 : ℝ) * r ^ (d + n - 1) : ℝ) : ℂ) *
        ∫ p : SigmaManifold d n, F (coneParam p.1 p.2 r)
          ∂(((volume : Measure (SpaceX d)).toSphere).prod
            ((volume : Measure (SpaceY n)).toSphere)) := by
  let μSig := ((volume : Measure (SpaceX d)).toSphere).prod ((volume : Measure (SpaceY n)).toSphere)
  let w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((1 / 2 : ℝ) * r ^ (d + n - 1))
  let μR := (volume.restrict (Ioi (0 : ℝ))).withDensity w
  let Φ : SigmaManifold d n × ℝ → Spacetime d n := fun q ↦ coneParam q.1.1 q.1.2 q.2
  have hΦ : Measurable Φ := continuous_coneParam_uncurry.measurable
  have hF_map : AEStronglyMeasurable F (Measure.map Φ (μSig.prod μR)) := by
    rw [← coneMeasure_def]; exact hF.aestronglyMeasurable
  have hInt : Integrable (F ∘ Φ) (μSig.prod μR) := by
    have hF' : Integrable F (Measure.map Φ (μSig.prod μR)) := by
      rw [← coneMeasure_def]; exact hF
    exact (integrable_map_measure hF_map hΦ.aemeasurable).mp hF'
  have hw_meas : Measurable w := by fun_prop
  have hw_lt : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), w r < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [coneMeasure_def, MeasureTheory.integral_map hΦ.aemeasurable hF_map]
  change ∫ q, (F ∘ Φ) q ∂(μSig.prod μR) = _
  rw [MeasureTheory.integral_prod_symm _ hInt,
    integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pow : 0 ≤ r ^ (d + n - 1) := pow_nonneg hr.out.le _
  have hw_r : (w r).toReal = (1 / 2 : ℝ) * r ^ (d + n - 1) :=
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) hr_pow)
  dsimp only [Φ, μSig]
  rw [hw_r, Complex.real_smul]
  rfl

/-- Integrability criterion on `coneMeasure` for functions continuous on $\mathcal{C}$ with bounded
norm and bounded support radius. -/
theorem integrable_coneMeasure_of_continuousOn_bounded_support {d n : ℕ}
    {F : Spacetime d n → ℂ} (hcont : ContinuousOn F (coneC d n)) {B R : ℝ} (hB : 0 ≤ B)
    (hR : 0 ≤ R) (hbound : ∀ z ∈ coneC d n, ‖F z‖ ≤ B)
    (hsupp : ∀ z ∈ coneC d n, R < ‖z‖ → F z = 0) :
    Integrable F (coneMeasure d n) := by
  let μSig := ((volume : Measure (SpaceX d)).toSphere).prod ((volume : Measure (SpaceY n)).toSphere)
  let w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((1 / 2 : ℝ) * r ^ (d + n - 1))
  let μR := (volume.restrict (Ioi (0 : ℝ))).withDensity w
  let Φ : SigmaManifold d n × ℝ → Spacetime d n := fun q ↦ coneParam q.1.1 q.1.2 q.2
  have hmeas_cone : MeasurableSet (coneC d n) := measurableSet_coneC d n
  have haesm_ind : AEStronglyMeasurable ((coneC d n).indicator F) (coneMeasure d n) :=
    (aestronglyMeasurable_indicator_iff hmeas_cone).mpr (hcont.aestronglyMeasurable hmeas_cone)
  have hae_eq : F =ᵐ[coneMeasure d n] (coneC d n).indicator F := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) (coneMeasure_compl_coneC_eq_zero d n)
    by_contra hmem
    exact hz (Set.indicator_of_mem (not_not.mp hmem) F).symm
  have haesm : AEStronglyMeasurable F (Measure.map Φ (μSig.prod μR)) := by
    rw [← coneMeasure_def]; exact haesm_ind.congr hae_eq.symm
  rw [coneMeasure_def,
    integrable_map_measure haesm continuous_coneParam_uncurry.measurable.aemeasurable]
  let gR : ℝ → ℝ := Set.indicator (Ioc 0 R) (fun _ ↦ B)
  have hgR_int : Integrable gR μR := by
    have hw_meas : Measurable w := by fun_prop
    have hw_lt : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), w r < (⊤ : ℝ≥0∞) :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff hw_meas hw_lt]
    have hcont_on : ContinuousOn (fun r : ℝ ↦ B * ((1 / 2 : ℝ) * r ^ (d + n - 1))) (Icc 0 R) := by
      fun_prop
    have hint_ind : Integrable ((Ioc 0 R).indicator
        (fun r : ℝ ↦ B * ((1 / 2 : ℝ) * r ^ (d + n - 1)))) (volume.restrict (Ioi 0)) :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr
        ((hcont_on.integrableOn_Icc).mono_set Ioc_subset_Icc_self)).restrict
    refine hint_ind.mono' ?_ ?_
    · exact ((measurable_const.indicator measurableSet_Ioc).mul
        hw_meas.ennreal_toReal).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun r hr ↦ ?_
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * r ^ (d + n - 1) :=
        mul_nonneg (by positivity) (pow_nonneg hr.le _)
      have hw_r : (w r).toReal = (1 / 2 : ℝ) * r ^ (d + n - 1) := ENNReal.toReal_ofReal hnonneg
      by_cases hmem : r ∈ Ioc 0 R
      · simp only [gR, hmem, Set.indicator_of_mem, hw_r, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hB, abs_of_nonneg hnonneg, le_rfl]
      · simp [gR, hmem]
  have hdom : Integrable (fun q : SigmaManifold d n × ℝ ↦ (1 : ℝ) * gR q.2) (μSig.prod μR) :=
    (integrable_const (1 : ℝ)).mul_prod hgR_int
  have hnull_r : μR (Ioi (0 : ℝ))ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_restrict measurableSet_Ioi.compl,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have haesm_comp : AEStronglyMeasurable (F ∘ Φ) (μSig.prod μR) := by
    have hmeas_prod : MeasurableSet (univ ×ˢ Ioi (0 : ℝ) : Set (SigmaManifold d n × ℝ)) :=
      MeasurableSet.univ.prod measurableSet_Ioi
    have hcont_pos : ContinuousOn (F ∘ Φ) (univ ×ˢ Ioi (0 : ℝ)) :=
      hcont.comp continuous_coneParam_uncurry.continuousOn fun ⟨⟨ζ, σ⟩, r⟩ ⟨_, hr⟩ ↦
        coneParam_mem_coneC ζ σ hr
    have hnull : (μSig.prod μR) (univ ×ˢ Ioi (0 : ℝ))ᶜ = 0 := by
      have hsub :
          (univ ×ˢ Ioi (0 : ℝ) : Set (SigmaManifold d n × ℝ))ᶜ ⊆ univ ×ˢ (Ioi (0 : ℝ))ᶜ :=
        fun ⟨_, r⟩ h ↦ ⟨trivial, fun hr ↦ h ⟨trivial, hr⟩⟩
      refine measure_mono_null hsub ?_
      rw [Measure.prod_prod, hnull_r, mul_zero]
    have haesm_ind2 :
        AEStronglyMeasurable ((univ ×ˢ Ioi (0 : ℝ)).indicator (F ∘ Φ)) (μSig.prod μR) :=
      (aestronglyMeasurable_indicator_iff hmeas_prod).mpr
        (hcont_pos.aestronglyMeasurable hmeas_prod)
    refine haesm_ind2.congr ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun q hq ↦ ?_) hnull
    by_contra hmem
    exact hq (Set.indicator_of_mem (not_not.mp hmem) (F ∘ Φ))
  refine hdom.mono' haesm_comp ?_
  have hae_pos : ∀ᵐ q : SigmaManifold d n × ℝ ∂(μSig.prod μR), 0 < q.2 := by
    rw [ae_iff]
    have hsub : {q : SigmaManifold d n × ℝ | ¬ 0 < q.2} = univ ×ˢ (Ioi (0 : ℝ))ᶜ := by
      ext ⟨_, r⟩; simp
    rw [hsub, Measure.prod_prod, hnull_r, mul_zero]
  filter_upwards [hae_pos] with ⟨⟨ζ, σ⟩, r⟩ hr
  dsimp [Φ, gR] at hr ⊢
  have hzC : coneParam ζ σ r ∈ coneC d n := coneParam_mem_coneC ζ σ hr
  by_cases hrR : r ≤ R
  · have hmem : r ∈ Ioc 0 R := ⟨hr, hrR⟩
    simp only [hmem, Set.indicator_of_mem, one_mul]
    exact hbound _ hzC
  · push Not at hrR
    have hmem : r ∉ Ioc 0 R := fun h ↦ hrR.not_ge h.2
    have hnorm : R < ‖coneParam ζ σ r‖ := by
      have hsq : ‖coneParam ζ σ r‖ ^ 2 = 2 * r ^ 2 := by
        rw [coneParam_def, norm_sq_mkXY]
        simp only [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one, sq_abs]
        ring
      have hr2 : R ^ 2 < ‖coneParam ζ σ r‖ ^ 2 := by
        rw [hsq]; nlinarith
      nlinarith [norm_nonneg (coneParam ζ σ r)]
    simp [hmem, hsupp _ hzC hnorm]

/-- Polar surface integral identity for continuous functions on $\mathcal{C}$ with compact support
in the subspace $\mathcal{C}$. -/
theorem integral_coneMeasure_eq_of_continuousOn_hasCompactSupport {d n : ℕ}
    {F : Spacetime d n → ℂ} (hcont : ContinuousOn F (coneC d n))
    (hcpt : HasCompactSupport (fun z : coneC d n ↦ F z.1)) :
    ∫ z, F z ∂(coneMeasure d n) =
      ∫ r in Ioi (0 : ℝ), (((1 / 2 : ℝ) * r ^ (d + n - 1) : ℝ) : ℂ) *
        ∫ p : SigmaManifold d n, F (coneParam p.1 p.2 r)
          ∂(((volume : Measure (SpaceX d)).toSphere).prod
            ((volume : Measure (SpaceY n)).toSphere)) := by
  let K : Set (Spacetime d n) := Subtype.val '' tsupport (fun z : coneC d n ↦ F z.1)
  have hK : IsCompact K := hcpt.image continuous_subtype_val
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hcont_sub : Continuous (fun z : coneC d n ↦ F z.1) :=
    continuousOn_iff_continuous_domRestrict.mp hcont
  obtain ⟨B, hB⟩ := hcont_sub.bounded_above_of_compact_support hcpt
  refine integral_coneMeasure_eq (integrable_coneMeasure_of_continuousOn_bounded_support hcont
    (B := max B 0) (R := max R 0) (le_max_right B 0) (le_max_right R 0)
    (fun z hz ↦ (hB ⟨z, hz⟩).trans (le_max_left B 0)) fun z hz hnorm ↦ ?_)
  by_contra hne
  have hzK : z ∈ K := ⟨⟨z, hz⟩, subset_tsupport _ hne, rfl⟩
  have hzle : ‖z‖ ≤ max R 0 := by
    have := mem_closedBall_zero_iff.mp (hR hzK)
    exact this.trans (le_max_left R 0)
  exact hnorm.not_ge hzle

/-- Shifted amplitude representation of the localized ray integral $I^\beta_{\varkappa,
j}(\tau)$. -/
theorem cutoffRayIntegral_eq_shifted {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (X : SpaceX d) (Y : SpaceY n)
    (θ : SphereX d) (om : SphereY n) (κ : Spacetime d n → ℂ) (j : ℤ) (τ : ℝ) :
    cutoffRayIntegral v₀ χTil β X Y θ om κ j τ =
      ∫ z, κ z * shiftedDyadicAmp v₀ χTil β X Y j z *
        Complex.exp (Complex.I * ((τ * (2 : ℝ) ^ j * phasePhi θ om z : ℝ) : ℂ))
        ∂(coneMeasure d n) := by
  rw [cutoffRayIntegral_def, cutoffConeIntegral_def]
  congr 1 with z
  rw [shiftedDyadicAmp_def, fstX_charRay, sndY_charRay, inner_add_left, inner_add_left,
    inner_smul_left, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial, phasePhi_def]
  have hexp : Complex.I *
        (((2 : ℝ) ^ j * ((⟪X, fstX z⟫_ℝ + τ * ⟪θ.1, fstX z⟫_ℝ) -
          (⟪Y, sndY z⟫_ℝ + τ * ⟪om.1, sndY z⟫_ℝ)) : ℝ) : ℂ) =
      Complex.I * (((2 : ℝ) ^ j * (⟪X, fstX z⟫_ℝ - ⟪Y, sndY z⟫_ℝ) : ℝ) : ℂ) +
        Complex.I * ((τ * (2 : ℝ) ^ j * (⟪θ.1, fstX z⟫_ℝ - ⟪om.1, sndY z⟫_ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add]
  ring

/-! ### 4. Schwartz Lift of `initFourier` and Lemma 2 -/

private theorem initS_add {d n : ℕ} (u v : InitSpace d n) :
    initS (u + v) = initS u + initS v := by simp [initS_def]

private theorem initS_smul {d n : ℕ} (r : ℝ) (u : InitSpace d n) :
    initS (r • u) = r * initS u := by simp [initS_def]

private theorem initBarX_add {d n : ℕ} (u v : InitSpace d n) :
    initBarX (u + v) = initBarX u + initBarX v := by ext i; simp [initBarX_def]

private theorem initBarX_smul {d n : ℕ} (r : ℝ) (u : InitSpace d n) :
    initBarX (r • u) = r • initBarX u := by ext i; simp [initBarX_def]

private theorem initBarY_add {d n : ℕ} (u v : InitSpace d n) :
    initBarY (u + v) = initBarY u + initBarY v := by ext j; simp [initBarY_def]

private theorem initBarY_smul {d n : ℕ} (r : ℝ) (u : InitSpace d n) :
    initBarY (r • u) = r • initBarY u := by ext j; simp [initBarY_def]

/-- Additivity of `mkInit` across components. -/
theorem mkInit_add {d n : ℕ} (s₁ s₂ : ℝ) (x₁ x₂ : BarX d) (y₁ y₂ : BarY n) :
    mkInit (s₁ + s₂) (x₁ + x₂) (y₁ + y₂) = mkInit s₁ x₁ y₁ + mkInit s₂ x₂ y₂ := by
  rw [← mkInit_eta (mkInit s₁ x₁ y₁ + mkInit s₂ x₂ y₂), initS_add, initBarX_add, initBarY_add]
  simp

/-- Scalar homogeneity of `mkInit` across components. -/
theorem mkInit_smul {d n : ℕ} (r : ℝ) (s : ℝ) (xBar : BarX d) (yBar : BarY n) :
    mkInit (r * s) (r • xBar) (r • yBar) = r • mkInit s xBar yBar := by
  rw [← mkInit_eta (r • mkInit s xBar yBar), initS_smul, initBarX_smul, initBarY_smul]
  simp

/-- Frequency equivalence on $\mathbb{R}^{1+(d+n)}$ relating `initFourier` to Mathlib's `𝓕`. -/
private def initFreqEquiv (d n : ℕ) : InitSpace d n ≃L[ℝ] InitSpace d n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ ((2 * Real.pi)⁻¹ : ℝ) • mkInit (initS u) (initBarX u) (-initBarY u)
      invFun := fun u ↦ (2 * Real.pi : ℝ) • mkInit (initS u) (initBarX u) (-initBarY u)
      left_inv := fun u ↦ by
        simp only [← mkInit_smul, initS_mkInit, initBarX_mkInit, initBarY_mkInit, smul_neg,
          neg_neg, smul_smul, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, one_smul,
          mkInit_eta]
      right_inv := fun u ↦ by
        simp only [← mkInit_smul, initS_mkInit, initBarX_mkInit, initBarY_mkInit, smul_neg,
          neg_neg, smul_smul, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, one_smul,
          mkInit_eta]
      map_add' := fun u v ↦ by
        have hneg : -(initBarY u + initBarY v) = -initBarY u + -initBarY v :=
          neg_add (initBarY u) (initBarY v)
        rw [initS_add, initBarX_add, initBarY_add, hneg, mkInit_add, smul_add]
      map_smul' := fun r u ↦ by
        simp only [RingHom.id_apply, initS_smul, initBarX_smul, initBarY_smul, smul_neg,
          ← mkInit_smul, smul_comm r, mul_left_comm] }

/-- Schwartz-space lift $\widetilde{v}_0 \in \mathcal{S}(\mathbb{R}^{N+1}, \mathbb{C})$ of
`initFourier v₀` for $v_0 \in \mathcal{S}(\mathbb{R}^{N+1}, \mathbb{C})$. -/
def initFourierSchwartz {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) : 𝓢(InitSpace d n, ℂ) :=
  (2 : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (initFreqEquiv d n)
    (SchwartzMap.fourierTransformCLM ℂ v₀)

@[simp]
theorem initFourierSchwartz_apply {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) (w : InitSpace d n) :
    initFourierSchwartz v₀ w = initFourier v₀ (initS w) (initBarX w) (initBarY w) := by
  simp only [initFourierSchwartz, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, SchwartzMap.fourierTransformCLM_apply,
    SchwartzMap.fourier_coe, Function.comp_apply, smul_eq_mul, initFourier_def]
  rw [Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 1
  have hinner : ⟪u, initFreqEquiv d n w⟫_ℝ =
      (2 * Real.pi)⁻¹ * (initS u * initS w + ⟪initBarX u, initBarX w⟫_ℝ -
        ⟪initBarY u, initBarY w⟫_ℝ) := by
    have hS : initS (initFreqEquiv d n w) = (2 * Real.pi)⁻¹ * initS w := by
      simp [initFreqEquiv, initS_smul]
    have hX : initBarX (initFreqEquiv d n w) = ((2 * Real.pi)⁻¹ : ℝ) • initBarX w := by
      simp [initFreqEquiv, initBarX_smul]
    have hY : initBarY (initFreqEquiv d n w) = -(((2 * Real.pi)⁻¹ : ℝ) • initBarY w) := by
      simp [initFreqEquiv, initBarY_smul]
    rw [inner_initSpace_eq, hS, hX, hY, inner_neg_right, inner_smul_right, inner_smul_right]
    ring
  congr 1
  rw [hinner]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

theorem initFourier_eq_initFourierSchwartz {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (lam : ℝ) (ξBar : BarX d) (ηBar : BarY n) :
    initFourier v₀ lam ξBar ηBar = initFourierSchwartz v₀ (mkInit lam ξBar ηBar) := by
  simp

/-- Explicit polar representation of $a^\beta_j(r\zeta, r\sigma)$ for $r > 0$. -/
theorem dyadicAmp_coneParam {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) (ζ : SphereX d) (σ : SphereY n)
    {r : ℝ} (hr : 0 < r) :
    dyadicAmp v₀ χTil β j (coneParam ζ σ r) =
      ((2 * Real.pi : ℝ) : ℂ) * (((2 : ℝ) ^ j * r : ℝ) : ℂ) ^ (1 + β.degree) *
        symbolPoly β ζ.1 σ.1 * (χTil r : ℂ) * ((|headCoord ζ.1 + headCoord σ.1| : ℝ) : ℂ) *
        initFourierSchwartz v₀ (((2 : ℝ) ^ j * r) •
          mkInit (headCoord ζ.1 + headCoord σ.1) (tailCoords ζ.1) (tailCoords σ.1)) := by
  have hs_nonneg : 0 ≤ (2 : ℝ) ^ j * r := mul_nonneg (by positivity) hr.le
  rw [dyadicAmp_def, coneCutoff_coneParam χTil ζ σ hr.le, coneAmpDeriv_def, coneAmp_def]
  have hfst : fstX (((2 : ℝ) ^ j) • coneParam ζ σ r) = ((2 : ℝ) ^ j * r) • ζ.1 := by
    simp [smul_smul]
  have hsnd : sndY (((2 : ℝ) ^ j) • coneParam ζ σ r) = ((2 : ℝ) ^ j * r) • σ.1 := by
    simp [smul_smul]
  have hups0 : upsilon0 (((2 : ℝ) ^ j) • coneParam ζ σ r) =
      ((2 : ℝ) ^ j * r) * (headCoord ζ.1 + headCoord σ.1) := by
    rw [upsilon0_def, hfst, hsnd, headCoord_smul, headCoord_smul, mul_add]
  have habs : |upsilon0 (((2 : ℝ) ^ j) • coneParam ζ σ r)| =
      ((2 : ℝ) ^ j * r) * |headCoord ζ.1 + headCoord σ.1| := by
    rw [hups0, abs_mul, abs_of_nonneg hs_nonneg]
  rw [hfst, hsnd, symbolPoly_smul, habs, tailCoords_smul, tailCoords_smul,
    initFourier_eq_initFourierSchwartz, hups0, mkInit_smul, pow_add, pow_one]
  push_cast
  ring

/-- Lower-bound separation of `tsupport χTil` from $0$ when `IsDyadicCutoff χTil`. -/
theorem exists_pos_forall_lt_of_isDyadicCutoff {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ tsupport χTil, δ < r := by
  by_cases hne : (tsupport χTil).Nonempty
  · obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
      hχ.hasCompactSupport.exists_isMinOn hne continuous_id.continuousOn
    have hr₀_pos : 0 < r₀ := hχ.tsupport_subset_Ioi hr₀_mem
    refine ⟨r₀ / 2, half_pos hr₀_pos, fun r hr ↦ ?_⟩
    have hle : r₀ ≤ r := hr₀_min hr
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, one_pos, fun r hr ↦ False.elim (by simp [hne] at hr)⟩

/-- Smoothness of $r \mapsto a^\beta_j(r\zeta, r\sigma)$ on $\mathbb{R}$ when
$\tilde{\chi} \in C_0^\infty(\mathbb{R}_+)$ and $v_0 \in \mathcal{S}(\mathbb{R}^{N+1})$. -/
theorem contDiff_dyadicAmp_coneParam {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ)
    (ζ : SphereX d) (σ : SphereY n) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ dyadicAmp v₀ χTil β j (coneParam ζ σ r)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_lt_of_isDyadicCutoff hχ
  let w₀ := mkInit (headCoord ζ.1 + headCoord σ.1) (tailCoords ζ.1) (tailCoords σ.1)
  let gPos : ℝ → ℂ := fun r ↦
    ((2 * Real.pi : ℝ) : ℂ) * (((2 : ℝ) ^ j * r : ℝ) : ℂ) ^ (1 + β.degree) *
      symbolPoly β ζ.1 σ.1 * (χTil r : ℂ) * ((|headCoord ζ.1 + headCoord σ.1| : ℝ) : ℂ) *
      initFourierSchwartz v₀ (((2 : ℝ) ^ j * r) • w₀)
  let gNeg : ℝ → ℂ := fun r ↦
    ((2 * Real.pi : ℝ) : ℂ) * ((-(((2 : ℝ) ^ j * r : ℝ) : ℂ)) *
      (((2 : ℝ) ^ j * r : ℝ) : ℂ) ^ β.degree) *
      symbolPoly β ζ.1 σ.1 * (χTil (-r) : ℂ) * ((|headCoord ζ.1 + headCoord σ.1| : ℝ) : ℂ) *
      initFourierSchwartz v₀ (((2 : ℝ) ^ j * r) • w₀)
  have hsch : ContDiff ℝ ∞ (fun r : ℝ ↦ initFourierSchwartz v₀ (((2 : ℝ) ^ j * r) • w₀)) :=
    (initFourierSchwartz v₀).smooth'.comp
      (((contDiff_const.mul contDiff_id).smul contDiff_const))
  have hgPos : ContDiff ℝ ∞ gPos := by
    have h1 : ContDiff ℝ ∞ (fun r : ℝ ↦ (((2 : ℝ) ^ j * r : ℝ) : ℂ) ^ (1 + β.degree)) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).pow _
    have h2 : ContDiff ℝ ∞ (fun r : ℝ ↦ (χTil r : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hχ.contDiff
    exact (((((contDiff_const.mul h1).mul contDiff_const).mul h2).mul contDiff_const).mul hsch)
  have hgNeg : ContDiff ℝ ∞ gNeg := by
    have hlin : ContDiff ℝ ∞ (fun r : ℝ ↦ (((2 : ℝ) ^ j * r : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    have h1 : ContDiff ℝ ∞ (fun r : ℝ ↦ (-(((2 : ℝ) ^ j * r : ℝ) : ℂ)) *
        (((2 : ℝ) ^ j * r : ℝ) : ℂ) ^ β.degree) :=
      hlin.neg.mul (hlin.pow _)
    have h2 : ContDiff ℝ ∞ (fun r : ℝ ↦ (χTil (-r) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hχ.contDiff.comp contDiff_id.neg)
    exact (((((contDiff_const.mul h1).mul contDiff_const).mul h2).mul contDiff_const).mul hsch)
  rw [contDiff_iff_contDiffAt]
  intro r₀
  rcases lt_trichotomy r₀ 0 with hr_neg | rfl | hr_pos
  · refine hgNeg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hr_neg] with r hr
    have hsq : (‖fstX (coneParam ζ σ r)‖ ^ 2 + ‖sndY (coneParam ζ σ r)‖ ^ 2) / 2 = (-r) ^ 2 := by
      simp only [fstX_coneParam, sndY_coneParam, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere, mul_one, sq_abs]
      ring
    have hcut : coneCutoff χTil (coneParam ζ σ r) = χTil (-r) := by
      rw [coneCutoff_def, hsq, Real.sqrt_sq (by linarith)]
    have hs_neg : (2 : ℝ) ^ j * r < 0 := mul_neg_of_pos_of_neg (by positivity) hr
    have hfst : fstX (((2 : ℝ) ^ j) • coneParam ζ σ r) = ((2 : ℝ) ^ j * r) • ζ.1 := by
      simp [smul_smul]
    have hsnd : sndY (((2 : ℝ) ^ j) • coneParam ζ σ r) = ((2 : ℝ) ^ j * r) • σ.1 := by
      simp [smul_smul]
    have hups0 : upsilon0 (((2 : ℝ) ^ j) • coneParam ζ σ r) =
        ((2 : ℝ) ^ j * r) * (headCoord ζ.1 + headCoord σ.1) := by
      rw [upsilon0_def, hfst, hsnd, headCoord_smul, headCoord_smul, mul_add]
    have habs : |upsilon0 (((2 : ℝ) ^ j) • coneParam ζ σ r)| =
        -((2 : ℝ) ^ j * r) * |headCoord ζ.1 + headCoord σ.1| := by
      rw [hups0, abs_mul, abs_of_neg hs_neg]
    rw [dyadicAmp_def, hcut, coneAmpDeriv_def, coneAmp_def, hfst, hsnd, symbolPoly_smul, habs,
      tailCoords_smul, tailCoords_smul, initFourier_eq_initFourierSchwartz, hups0, mkInit_smul]
    dsimp [gNeg, w₀]
    push_cast
    ring
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ_pos] with r hr
    have habs_lt : |r| < δ := by simpa [Real.dist_eq] using hr
    have hsq : (‖fstX (coneParam ζ σ r)‖ ^ 2 + ‖sndY (coneParam ζ σ r)‖ ^ 2) / 2 = |r| ^ 2 := by
      simp only [fstX_coneParam, sndY_coneParam, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere, mul_one, sq_abs]
      ring
    have hχ0 : χTil |r| = 0 := by
      by_contra hne
      exact habs_lt.not_gt (hδ |r| (subset_tsupport χTil hne))
    have hcut0 : coneCutoff χTil (coneParam ζ σ r) = 0 := by
      rw [coneCutoff_def, hsq, Real.sqrt_sq (abs_nonneg r), hχ0]
    rw [dyadicAmp_def, hcut0, Complex.ofReal_zero, zero_mul]
  · refine hgPos.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr_pos] with r hr
    exact dyadicAmp_coneParam v₀ χTil β j ζ σ hr

private theorem norm_symbolPoly_sphere_le_one {d n : ℕ}
    (β : MultiIndex ((d + 1) + (n + 1))) (ζ : SphereX d) (σ : SphereY n) :
    ‖symbolPoly β ζ.1 σ.1‖ ≤ 1 := by
  suffices hnn : ‖symbolPoly β ζ.1 σ.1‖₊ ≤ 1 by exact_mod_cast hnn
  rw [symbolPoly_def, nnNorm_mul]
  have h1 : ‖∏ a : Fin (d + 1), (Complex.I * (ζ.1 a : ℂ)) ^ β (Fin.castAdd (n + 1) a)‖₊ ≤ 1 := by
    rw [nnNorm_prod]
    refine Finset.prod_le_one fun a _ ↦ ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha : |ζ.1 a| ≤ ‖ζ.1‖ := PiLp.norm_apply_le ζ.1 a
    rw [norm_eq_of_mem_sphere ζ] at ha
    exact pow_le_one₀ (abs_nonneg _) ha
  have h2 : ‖∏ b : Fin (n + 1), (-Complex.I * (σ.1 b : ℂ)) ^ β (Fin.natAdd (d + 1) b)‖₊ ≤ 1 := by
    rw [nnNorm_prod]
    refine Finset.prod_le_one fun b _ ↦ ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb : |σ.1 b| ≤ ‖σ.1‖ := PiLp.norm_apply_le σ.1 b
    rw [norm_eq_of_mem_sphere σ] at hb
    exact pow_le_one₀ (abs_nonneg _) hb
  exact Left.mul_le_one h1 h2

/-- **Lemma 2**: for $v_0 \in \mathcal{S}(\mathbb{R}^{N+1})$,
$\tilde{\chi} \in C_0^\infty(\mathbb{R}_+)$, multi-index $\beta$, and $k \in \mathbb{N}$, there
exists $C \ge 0$ such that $|\partial_r^k (a^\beta_j(r\zeta, r\sigma))| \le C 2^{j(1 + |\beta|)}$
for all $(\zeta, \sigma) \in \Sigma$, $r > 0$, and $j \in \mathbb{Z}$. -/
theorem lemma2_iteratedDeriv_dyadicAmp_coneParam_le {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1))) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : SphereX d) (σ : SphereY n) {r : ℝ}, 0 < r → ∀ j : ℤ,
      ‖iteratedDeriv k (fun s : ℝ ↦ dyadicAmp v₀ χTil β j (coneParam ζ σ s)) r‖ ≤
        C * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_lt_of_isDyadicCutoff hχ
  let φ : 𝓢(InitSpace d n, ℂ) := initFourierSchwartz v₀
  let hCut : ℝ → ℂ := fun s ↦ ((s ^ (1 + β.degree) * χTil s : ℝ) : ℂ)
  have hhCut_smooth : ContDiff ℝ ∞ hCut :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow _).mul hχ.contDiff)
  have hhCut_cpt : HasCompactSupport hCut := by
    refine HasCompactSupport.comp_left (g := Complex.ofReal) ?_ Complex.ofReal_zero
    exact hχ.hasCompactSupport.mul_left
  have hB_cut : ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ k, ∀ s : ℝ, ‖iteratedFDeriv ℝ i hCut s‖ ≤ B := by
    have hex : ∀ i : ℕ, ∃ B_i : ℝ, 0 ≤ B_i ∧ ∀ s : ℝ, ‖iteratedFDeriv ℝ i hCut s‖ ≤ B_i := by
      intro i
      have hcont : Continuous (fun s : ℝ ↦ iteratedFDeriv ℝ i hCut s) :=
        hhCut_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)
      have hcpt_i : HasCompactSupport (fun s : ℝ ↦ iteratedFDeriv ℝ i hCut s) :=
        hhCut_cpt.iteratedFDeriv (𝕜 := ℝ) i
      obtain ⟨B_i, hB_i⟩ := hcont.bounded_above_of_compact_support hcpt_i
      exact ⟨max B_i 0, le_max_right _ _, fun s ↦ (hB_i s).trans (le_max_left _ _)⟩
    choose B_fn hB_nonneg hB_le using hex
    refine ⟨(Finset.range (k + 1)).sup' Finset.nonempty_range_add_one B_fn,
      (hB_nonneg 0).trans (Finset.le_sup' B_fn (Finset.mem_range.mpr (Nat.zero_lt_succ k))),
      fun i hi s ↦ (hB_le i s).trans
        (Finset.le_sup' B_fn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))⟩
  obtain ⟨B_cut, hB_cut_nonneg, hB_cut_le⟩ := hB_cut
  have hD_sch : ∃ D : ℝ, 0 ≤ D ∧ ∀ m ≤ k, ∀ x : InitSpace d n,
      ‖x‖ ^ m * ‖iteratedFDeriv ℝ m φ x‖ ≤ D * δ ^ m := by
    have hex : ∀ m : ℕ, ∃ D_m : ℝ, 0 ≤ D_m ∧ ∀ x : InitSpace d n,
        ‖x‖ ^ m * ‖iteratedFDeriv ℝ m φ x‖ ≤ D_m * δ ^ m := by
      intro m
      obtain ⟨C_m, hC_m_pos, hC_m⟩ := φ.decay m m
      refine ⟨C_m / δ ^ m, div_nonneg hC_m_pos.le (pow_nonneg hδ_pos.le m), fun x ↦ ?_⟩
      rw [div_mul_cancel₀ _ (pow_ne_zero m hδ_pos.ne')]
      exact hC_m x
    choose D_fn hD_nonneg hD_le using hex
    refine ⟨(Finset.range (k + 1)).sup' Finset.nonempty_range_add_one D_fn,
      (hD_nonneg 0).trans (Finset.le_sup' D_fn (Finset.mem_range.mpr (Nat.zero_lt_succ k))),
      fun m hm x ↦ (hD_le m x).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' D_fn (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
        (pow_nonneg hδ_pos.le m))⟩
  obtain ⟨D_sch, hD_sch_nonneg, hD_sch_le⟩ := hD_sch
  let C : ℝ := 4 * Real.pi * (2 ^ k : ℝ) * B_cut * D_sch
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, fun ζ σ {r} hr j ↦ ?_⟩
  by_cases hrδ : r ≤ δ
  · have hzero : (fun s : ℝ ↦ dyadicAmp v₀ χTil β j (coneParam ζ σ s)) =ᶠ[𝓝 r]
        fun _ ↦ (0 : ℂ) := by
      have hopen : IsOpen (tsupport χTil)ᶜ := isClosed_tsupport χTil |>.isOpen_compl
      have hr_mem : r ∈ (tsupport χTil)ᶜ := fun hmem ↦ hrδ.not_gt (hδ r hmem)
      filter_upwards [hopen.mem_nhds hr_mem, lt_mem_nhds hr] with s hs_not hs_pos
      have hχs : χTil s = 0 := Function.notMem_support.mp fun hsup ↦
        hs_not (subset_tsupport χTil hsup)
      rw [dyadicAmp_coneParam v₀ χTil β j ζ σ hs_pos, hχs]
      simp
    rw [hzero.iteratedDeriv_eq, iteratedDeriv_const]
    have h0 : ‖(if k = 0 then (0 : ℂ) else 0)‖ = 0 := by split_ifs <;> simp
    rw [h0]
    positivity
  · push Not at hrδ
    let w₀ : InitSpace d n :=
      mkInit (headCoord ζ.1 + headCoord σ.1) (tailCoords ζ.1) (tailCoords σ.1)
    let u : InitSpace d n := ((2 : ℝ) ^ j) • w₀
    let cFactor : ℂ := ((2 * Real.pi : ℝ) : ℂ) * symbolPoly β ζ.1 σ.1 *
      ((|headCoord ζ.1 + headCoord σ.1| : ℝ) : ℂ) *
      (((2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) : ℝ) : ℂ)
    let ψ : ℝ → ℂ := fun s ↦ φ (s • u)
    have heq : (fun s : ℝ ↦ dyadicAmp v₀ χTil β j (coneParam ζ σ s)) =ᶠ[𝓝 r]
        fun s ↦ cFactor * (hCut s * ψ s) := by
      filter_upwards [lt_mem_nhds hr] with s hs
      rw [dyadicAmp_coneParam v₀ χTil β j ζ σ hs]
      have hzpow : (((2 : ℝ) ^ j * s : ℝ) : ℂ) ^ (1 + β.degree) =
          (((2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) : ℝ) : ℂ) *
            ((s ^ (1 + β.degree) : ℝ) : ℂ) := by
        rw [zpow_mul', zpow_natCast]
        push_cast
        rw [mul_pow]
      have hsmul : ((2 : ℝ) ^ j * s) • w₀ = s • u := by
        dsimp [u]; rw [mul_comm, smul_smul]
      rw [hzpow, hsmul]
      dsimp [cFactor, hCut, ψ, φ]
      push_cast
      ring
    have hψ_smooth : ContDiff ℝ ∞ ψ := by
      let L : ℝ →L[ℝ] InitSpace d n := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u
      exact φ.smooth'.comp L.contDiff
    have hψ_bound : ∀ m ≤ k, ‖iteratedFDeriv ℝ m ψ r‖ ≤ D_sch := by
      intro m hm
      let L : ℝ →L[ℝ] InitSpace d n := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u
      have hL_norm : ‖L‖ ≤ ‖u‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun s ↦ ?_
        simp [L, norm_smul, mul_comm]
      have hcomp := L.norm_iteratedFDeriv_comp_right_le φ.smooth' r
        (i := m) (by exact_mod_cast le_top)
      have h1 : ‖iteratedFDeriv ℝ m ψ r‖ ≤ ‖iteratedFDeriv ℝ m φ (r • u)‖ * ‖u‖ ^ m := by
        refine hcomp.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg L) hL_norm m) (norm_nonneg _))
      have hru_norm : ‖r • u‖ = r * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have hδ_pow : δ ^ m * (‖iteratedFDeriv ℝ m φ (r • u)‖ * ‖u‖ ^ m) ≤
          δ ^ m * D_sch := by
        calc δ ^ m * (‖iteratedFDeriv ℝ m φ (r • u)‖ * ‖u‖ ^ m)
            ≤ r ^ m * (‖iteratedFDeriv ℝ m φ (r • u)‖ * ‖u‖ ^ m) := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ_pos.le hrδ.le m) ?_
              positivity
          _ = ‖r • u‖ ^ m * ‖iteratedFDeriv ℝ m φ (r • u)‖ := by
              rw [hru_norm, mul_pow]; ring
          _ ≤ D_sch * δ ^ m := hD_sch_le m hm (r • u)
          _ = δ ^ m * D_sch := mul_comm _ _
      exact h1.trans (le_of_mul_le_mul_left hδ_pow (pow_pos hδ_pos m))
    rw [heq.iteratedDeriv_eq, iteratedDeriv_const_mul_field, norm_mul,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hprod_bound : ‖iteratedFDeriv ℝ k (fun s ↦ hCut s * ψ s) r‖ ≤
        (2 ^ k : ℝ) * B_cut * D_sch := by
      have hle := norm_iteratedFDeriv_mul_le hhCut_smooth hψ_smooth r
        (n := k) (by exact_mod_cast le_top)
      refine hle.trans ?_
      calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i hCut r‖ * ‖iteratedFDeriv ℝ (k - i) ψ r‖
          ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B_cut * D_sch := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hchoose : 0 ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
            have hcut_i := hB_cut_le i hik r
            have hψ_i := hψ_bound (k - i) (Nat.sub_le k i)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hcut_i hchoose) hψ_i
              (norm_nonneg _) (mul_nonneg hchoose hB_cut_nonneg)
        _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * B_cut * D_sch := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = (2 ^ k : ℝ) * B_cut * D_sch := by
            have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
              exact_mod_cast Nat.sum_range_choose k
            rw [hsum]
    have hc_bound : ‖cFactor‖ ≤ 4 * Real.pi * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
      change ‖((2 * Real.pi : ℝ) : ℂ) * symbolPoly β ζ.1 σ.1 *
        ((|headCoord ζ.1 + headCoord σ.1| : ℝ) : ℂ) *
        (((2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) : ℝ) : ℂ)‖ ≤ _
      rw [norm_mul, norm_mul, norm_mul]
      have hpi_norm : ‖((2 * Real.pi : ℝ) : ℂ)‖ = 2 * Real.pi := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
      have hsym_norm : ‖symbolPoly β ζ.1 σ.1‖ ≤ 1 := norm_symbolPoly_sphere_le_one β ζ σ
      have hhead_le : ‖((|headCoord ζ.1 + headCoord σ.1| : ℝ) : ℂ)‖ ≤ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]
        have hζ : |headCoord ζ.1| ≤ 1 := by
          rw [headCoord_def]
          exact (PiLp.norm_apply_le ζ.1 0).trans_eq (norm_eq_of_mem_sphere ζ)
        have hσ : |headCoord σ.1| ≤ 1 := by
          rw [headCoord_def]
          exact (PiLp.norm_apply_le σ.1 0).trans_eq (norm_eq_of_mem_sphere σ)
        exact (abs_add_le _ _).trans (by linarith)
      have hzpow_norm : ‖(((2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) : ℝ) : ℂ)‖ =
          (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [hpi_norm, hzpow_norm]
      have h12 : 2 * Real.pi * ‖symbolPoly β ζ.1 σ.1‖ *
          ‖((|headCoord ζ.1 + headCoord σ.1| : ℝ) : ℂ)‖ ≤ 4 * Real.pi := by
        calc 2 * Real.pi * ‖symbolPoly β ζ.1 σ.1‖ *
              ‖((|headCoord ζ.1 + headCoord σ.1| : ℝ) : ℂ)‖
            ≤ (2 * Real.pi * 1) * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsym_norm Real.two_pi_pos.le)
                hhead_le (norm_nonneg _) (by positivity)
          _ = 4 * Real.pi := by ring
      exact mul_le_mul_of_nonneg_right h12 (by positivity)
    calc ‖cFactor‖ * ‖iteratedFDeriv ℝ k (fun s ↦ hCut s * ψ s) r‖
        ≤ (4 * Real.pi * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j)) *
            ((2 ^ k : ℝ) * B_cut * D_sch) :=
          mul_le_mul hc_bound hprod_bound (norm_nonneg _) (by positivity)
      _ = C * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by dsimp [C]; ring


end Papers.arxiv_2605_05839

end
