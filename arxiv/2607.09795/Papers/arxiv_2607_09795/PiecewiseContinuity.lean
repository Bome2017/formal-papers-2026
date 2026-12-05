module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhyun Jeong, Sangmok Shin, Seungnyun
   Kim, Jiao Wu, Byonghyo Shim, "Large Multimodal Model-Based Environment-Aware Mobility
   Management", arXiv:2607.09795 (v1), https://arxiv.org/abs/2607.09795. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09795.CapacityMap
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Separation.Hausdorff

/-!
# Piecewise Continuity and Reflector-Transition Discontinuity of Channel Capacity

This module formalizes Remark 1 and Fig. 2 of the paper:
when the active planar reflectors and LoS blockage state remain fixed and neither the UE nor any
mirror image point coincides with the SBS, all geometric channel parameters (`reflectionDelay`,
`incidenceAngle`, `fresnelReflectance`, `geometricLSFC`), the channel capacity map `ccmMap`, and
the dynamic achievable capacity vary continuously with the UE position (and hence continuously in
time along any continuous UE trajectory on intervals of constant active reflectors and LoS state).
Conversely, switching between distinct planar reflectors along a smooth 3D UE trajectory produces a
genuine jump discontinuity in channel capacity. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_09795.nonCoincidentUEDomain`, `isOpen_nonCoincidentUEDomain`: open physical
  domain of UE positions avoiding SBS coincidence and image-point coincidence.
* `Papers.arxiv_2607_09795.continuous_reflectionDelay`, `continuousOn_reflectionDelay`,
  `continuousOn_incidenceAngle`, `continuousOn_fresnelReflectance_incidenceAngle`,
  `continuousOn_geometricLSFC`, `continuousOn_ccmMap`, `continuousOn_achievableCapacity_ccmMap`:
  continuity in `pUE` on `nonCoincidentUEDomain`.
* `Papers.arxiv_2607_09795.trajectoryCapacity`, `continuousOn_trajectoryCapacity`: piecewise
  continuity in time along any continuous UE trajectory on intervals with constant active
  reflectors and LoS indicator.
* `Papers.arxiv_2607_09795.reflectorSwitchCapacity`,
  `continuousOn_reflectorSwitchCapacity_Iio`, `continuousOn_reflectorSwitchCapacity_Ici`,
  `not_continuousAt_reflectorSwitchCapacity_zero`: concrete 3D trajectory and stepped-facade
  planar reflector transition exhibiting piecewise continuity on $(-\infty, 0)$ and $[0, \infty)$
  with a strict jump discontinuity at $t = 0$.

## Source correspondence

* `Technical-Inputs/Section-II.tex` (`\label{remark1}`, lines 118–135) and
  `Figures/discontinuity.pdf`: piecewise continuity of $R^{(t)}(m)$ over time and jump
  discontinuities induced by reflector transitions.
-/

public section

namespace Papers.arxiv_2607_09795

/-- Physical non-coincident UE domain where neither the UE position nor any planar-reflector mirror
image point coincides with the SBS position. -/
def nonCoincidentUEDomain {L : ℕ} (pSBS : EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin L → PlanarReflector) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {pUE | pUE ≠ pSBS ∧ ∀ l : Fin L, mirrorImagePoint (reflectors l) pUE ≠ pSBS}

theorem nonCoincidentUEDomain_def {L : ℕ} (pSBS : EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin L → PlanarReflector) :
    nonCoincidentUEDomain pSBS reflectors =
      {pUE | pUE ≠ pSBS ∧ ∀ l : Fin L, mirrorImagePoint (reflectors l) pUE ≠ pSBS} := by rfl

@[simp]
theorem mem_nonCoincidentUEDomain {L : ℕ} {pUE pSBS : EuclideanSpace ℝ (Fin 3)}
    {reflectors : Fin L → PlanarReflector} :
    pUE ∈ nonCoincidentUEDomain pSBS reflectors ↔
      pUE ≠ pSBS ∧ ∀ l : Fin L, mirrorImagePoint (reflectors l) pUE ≠ pSBS := by rfl

/-- The signed perpendicular UE-to-plane distance $\gamma(\mathbf{p}_{\mathrm{ue}})$ is globally
continuous in $\mathbf{p}_{\mathrm{ue}}$. -/
theorem continuous_ueSignedDist (ref : PlanarReflector) :
    Continuous (fun pUE ↦ ueSignedDist ref pUE) := by
  simp only [ueSignedDist_def]
  exact (continuous_const.inner continuous_id).sub continuous_const

/-- The mirror image map $\mathbf{p}_{\mathrm{ue}} \mapsto \mathbf{p}_{\mathrm{ue}}'$ across a
planar reflector is globally continuous. -/
theorem continuous_mirrorImagePoint (ref : PlanarReflector) :
    Continuous (fun pUE ↦ mirrorImagePoint ref pUE) := by
  simp only [mirrorImagePoint_def]
  exact continuous_id.sub ((continuous_const.mul (continuous_ueSignedDist ref)).smul
    continuous_const)

/-- The physical non-coincident UE domain is an open subset of $\mathbb{R}^3$. -/
theorem isOpen_nonCoincidentUEDomain {L : ℕ} (pSBS : EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin L → PlanarReflector) :
    IsOpen (nonCoincidentUEDomain pSBS reflectors) := by
  have heq : nonCoincidentUEDomain pSBS reflectors =
      {pUE | pUE ≠ pSBS} ∩ ⋂ l : Fin L, {pUE | mirrorImagePoint (reflectors l) pUE ≠ pSBS} := by
    ext pUE
    simp [mem_nonCoincidentUEDomain]
  rw [heq]
  exact (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_iInter_of_finite fun l ↦
      isOpen_ne_fun (continuous_mirrorImagePoint (reflectors l)) continuous_const)

/-- Specular reflection propagation delay `reflectionDelay` is globally continuous in `pUE`. -/
theorem continuous_reflectionDelay (c : ℝ) (ref : PlanarReflector)
    (pSBS : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun pUE ↦ reflectionDelay c ref pUE pSBS) := by
  simp only [reflectionDelay_def]
  exact (((continuous_mirrorImagePoint ref).sub continuous_const).norm).div_const c

/-- Specular reflection propagation delay is continuous on `nonCoincidentUEDomain`. -/
theorem continuousOn_reflectionDelay {L : ℕ} (c : ℝ) (pSBS : EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin L → PlanarReflector) (l : Fin L) :
    ContinuousOn (fun pUE ↦ reflectionDelay c (reflectors l) pUE pSBS)
      (nonCoincidentUEDomain pSBS reflectors) :=
  (continuous_reflectionDelay c (reflectors l) pSBS).continuousOn

/-- The cosine ratio inside `incidenceAngle` is continuous wherever the mirror image point does not
coincide with the SBS. -/
theorem continuousOn_incidenceCosRatio (ref : PlanarReflector)
    (pSBS : EuclideanSpace ℝ (Fin 3)) :
    ContinuousOn (fun pUE ↦ incidenceCosRatio ref pUE pSBS)
      {pUE | mirrorImagePoint ref pUE ≠ pSBS} := by
  have heq : ∀ pUE, incidenceCosRatio ref pUE pSBS =
      |ueSignedDist ref pUE + sbsSignedDist ref pSBS| /
        ‖mirrorImagePoint ref pUE - pSBS‖ := by
    intro pUE
    rw [incidenceCosRatio_def, ← mirrorImagePoint_dist_sq, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [heq]
  refine ContinuousOn.div
    (((continuous_ueSignedDist ref).add continuous_const).abs).continuousOn
    (((continuous_mirrorImagePoint ref).sub continuous_const).norm).continuousOn ?_
  intro pUE hpUE
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpUE)

/-- Incidence angle $\psi_{m,l}$ is continuous in `pUE` on `nonCoincidentUEDomain`. -/
theorem continuousOn_incidenceAngle {L : ℕ} (pSBS : EuclideanSpace ℝ (Fin 3))
    (reflectors : Fin L → PlanarReflector) (l : Fin L) :
    ContinuousOn (fun pUE ↦ incidenceAngle (reflectors l) pUE pSBS)
      (nonCoincidentUEDomain pSBS reflectors) := by
  simp only [incidenceAngle_def]
  exact Real.continuous_arccos.comp_continuousOn
    ((continuousOn_incidenceCosRatio (reflectors l) pSBS).mono fun _ h ↦ h.2 l)

/-- For a physical dielectric with permittivity $\varepsilon > 1$ and acute incidence angle
$\cos\psi \ge 0$, the TE Fresnel denominator $\cos\psi + \sqrt{\varepsilon - \sin^2\psi}$ is
strictly positive. -/
theorem fresnelDenom_pos_of_one_lt {ε ψ : ℝ} (hε : 1 < ε) (hcos : 0 ≤ Real.cos ψ) :
    0 < Real.cos ψ + Real.sqrt (ε - Real.sin ψ ^ 2) := by
  have hrad : 0 < ε - Real.sin ψ ^ 2 := by linarith [Real.sin_sq_le_one ψ]
  linarith [Real.sqrt_pos.mpr hrad]

/-- Fresnel reflectance composed with the incidence angle is continuous in `pUE` on
`nonCoincidentUEDomain` for any dielectric reflector with permittivity $\varepsilon > 1$. -/
theorem continuousOn_fresnelReflectance_incidenceAngle {L : ℕ}
    (pSBS : EuclideanSpace ℝ (Fin 3)) {reflectors : Fin L → PlanarReflector}
    {l : Fin L} (hε : 1 < (reflectors l).permittivity) :
    ContinuousOn
      (fun pUE ↦ fresnelReflectance (reflectors l).permittivity
        (incidenceAngle (reflectors l) pUE pSBS))
      (nonCoincidentUEDomain pSBS reflectors) := by
  simp only [fresnelReflectance_def, fresnelCoeff_def]
  have hψ := continuousOn_incidenceAngle pSBS reflectors l
  have hcos : ContinuousOn (fun pUE ↦ Real.cos (incidenceAngle (reflectors l) pUE pSBS))
      (nonCoincidentUEDomain pSBS reflectors) :=
    Real.continuous_cos.comp_continuousOn hψ
  have hsin : ContinuousOn (fun pUE ↦ Real.sin (incidenceAngle (reflectors l) pUE pSBS))
      (nonCoincidentUEDomain pSBS reflectors) :=
    Real.continuous_sin.comp_continuousOn hψ
  have hsqrt : ContinuousOn
      (fun pUE ↦ Real.sqrt ((reflectors l).permittivity -
        Real.sin (incidenceAngle (reflectors l) pUE pSBS) ^ 2))
      (nonCoincidentUEDomain pSBS reflectors) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (hsin.pow 2))
  refine continuous_abs.comp_continuousOn (ContinuousOn.div (hcos.sub hsqrt) (hcos.add hsqrt) ?_)
  intro pUE hpUE
  have hcos_nonneg : 0 ≤ Real.cos (incidenceAngle (reflectors l) pUE pSBS) := by
    rw [(cos_incidenceAngle (hpUE.2 l)).2.2]
    exact (incidenceCosRatio_mem_Icc (hpUE.2 l)).1
  exact (fresnelDenom_pos_of_one_lt hε hcos_nonneg).ne'

private theorem continuousOn_pathGain_aux {X : Type*} [TopologicalSpace X] {U : Set X}
    {c fs kAbs σ : ℝ} (hfs : 0 < fs) {Γ ψ τ : X → ℝ}
    (hΓ : ContinuousOn Γ U) (hψ : ContinuousOn ψ U) (hτ : ContinuousOn τ U)
    (hτ_pos : ∀ x ∈ U, 0 < τ x) :
    ContinuousOn (fun x ↦ pathGain c fs kAbs (Γ x) σ (ψ x) (τ x)) U := by
  simp only [pathGain_def]
  have hden : ContinuousOn (fun x ↦ 4 * Real.pi * fs * τ x) U := continuousOn_const.mul hτ
  have hdiv : ContinuousOn (fun x ↦ Γ x / (4 * Real.pi * fs * τ x)) U :=
    ContinuousOn.div hΓ hden fun x hx ↦
      (mul_pos (by positivity : 0 < 4 * Real.pi * fs) (hτ_pos x hx)).ne'
  have hcos : ContinuousOn (fun x ↦ Real.cos (ψ x)) U := Real.continuous_cos.comp_continuousOn hψ
  have hterm1 : ContinuousOn
      (fun x ↦ 8 * Real.pi ^ 2 * σ ^ 2 * fs ^ 2 * Real.cos (ψ x) ^ 2 / c ^ 2) U :=
    (continuousOn_const.mul (hcos.pow 2)).div_const (c ^ 2)
  have hterm2 : ContinuousOn (fun x ↦ c * τ x * kAbs / 2) U :=
    ((continuousOn_const.mul hτ).mul continuousOn_const).div_const 2
  exact hdiv.mul (Real.continuous_exp.comp_continuousOn (hterm1.add hterm2).neg)

/-- Every direct and planar-reflected large-scale fading coefficient in `geometricLSFC` is
continuous in `pUE` on `nonCoincidentUEDomain` when $c > 0$, $f_s > 0$, and all reflectors have
permittivity $\varepsilon > 1$. -/
theorem continuousOn_geometricLSFC {c fc B : ℝ} {S L : ℕ} (hc : 0 < c)
    {s : Fin S} (hfs : 0 < subcarrierFreq fc B S s) (kAbs : Fin S → ℝ)
    (pSBS : EuclideanSpace ℝ (Fin 3)) {reflectors : Fin L → PlanarReflector}
    (hε : ∀ l : Fin L, 1 < (reflectors l).permittivity) (j : Fin (L + 1)) :
    ContinuousOn (fun pUE ↦ geometricLSFC c fc B S L kAbs pUE pSBS reflectors j s)
      (nonCoincidentUEDomain pSBS reflectors) := by
  refine Fin.cases ?_ ?_ j
  · simp only [geometricLSFC_zero]
    exact continuousOn_pathGain_aux hfs continuousOn_const continuousOn_const
      (((continuous_id.sub continuous_const).norm).div_const c).continuousOn
      fun pUE hpUE ↦ div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpUE.1)) hc
  · intro l
    simp only [geometricLSFC_succ]
    exact continuousOn_pathGain_aux hfs
      (continuousOn_fresnelReflectance_incidenceAngle pSBS (hε l))
      (continuousOn_incidenceAngle pSBS reflectors l)
      (continuousOn_reflectionDelay c pSBS reflectors l)
      fun pUE hpUE ↦ reflectionDelay_pos hc (hpUE.2 l)

private theorem continuousOn_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {U : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The channel capacity map `ccmMap` is continuous in `pUE` on `nonCoincidentUEDomain` under
physical propagation parameters ($c > 0$, $f_s > 0$, $\sigma_{\mathrm{n}}^2 > 0$, $P_{\mathrm{t}}
\ge 0$, and reflector permittivities $\varepsilon > 1$). -/
theorem continuousOn_ccmMap {c fc B Pt σnSq : ℝ} {S L : ℕ}
    (hc : 0 < c) (hfs : ∀ s : Fin S, 0 < subcarrierFreq fc B S s)
    (hσ : 0 < σnSq) (hPt : 0 ≤ Pt) (kAbs : Fin S → ℝ)
    (pSBS : EuclideanSpace ℝ (Fin 3)) {reflectors : Fin L → PlanarReflector}
    (hε : ∀ l : Fin L, 1 < (reflectors l).permittivity) :
    ContinuousOn (fun pUE ↦ ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors)
      (nonCoincidentUEDomain pSBS reflectors) := by
  simp only [ccmMap_def, idealCapacity_def, nlosCapacity_def]
  have hideal : ContinuousOn
      (fun pUE ↦ B * ∑ s : Fin S, Real.logb 2 (1 + Pt / σnSq *
        ∑ j : Fin (L + 1), geometricLSFC c fc B S L kAbs pUE pSBS reflectors j s))
      (nonCoincidentUEDomain pSBS reflectors) := by
    refine continuousOn_const.mul (continuousOn_sum_finset _ fun s _ ↦ ?_)
    have hsum : ContinuousOn
        (fun pUE ↦ ∑ j : Fin (L + 1), geometricLSFC c fc B S L kAbs pUE pSBS reflectors j s)
        (nonCoincidentUEDomain pSBS reflectors) :=
      continuousOn_sum_finset _ fun j _ ↦
        continuousOn_geometricLSFC hc (hfs s) kAbs pSBS hε j
    refine ContinuousOn.logb (continuousOn_const.add (continuousOn_const.mul hsum))
      fun pUE hpUE ↦ ?_
    have hnonneg : 0 ≤ ∑ j : Fin (L + 1),
        geometricLSFC c fc B S L kAbs pUE pSBS reflectors j s :=
      Finset.sum_nonneg fun j _ ↦ geometricLSFC_nonneg hc (hfs s) kAbs hpUE.1 hpUE.2 j
    linarith [mul_nonneg (div_nonneg hPt hσ.le) hnonneg]
  have hnlos : ContinuousOn
      (fun pUE ↦ B * ∑ s : Fin S, Real.logb 2 (1 + Pt / σnSq *
        ∑ l : Fin L, geometricLSFC c fc B S L kAbs pUE pSBS reflectors l.succ s))
      (nonCoincidentUEDomain pSBS reflectors) := by
    refine continuousOn_const.mul (continuousOn_sum_finset _ fun s _ ↦ ?_)
    have hsum : ContinuousOn
        (fun pUE ↦ ∑ l : Fin L, geometricLSFC c fc B S L kAbs pUE pSBS reflectors l.succ s)
        (nonCoincidentUEDomain pSBS reflectors) :=
      continuousOn_sum_finset _ fun l _ ↦
        continuousOn_geometricLSFC hc (hfs s) kAbs pSBS hε l.succ
    refine ContinuousOn.logb (continuousOn_const.add (continuousOn_const.mul hsum))
      fun pUE hpUE ↦ ?_
    have hnonneg : 0 ≤ ∑ l : Fin L,
        geometricLSFC c fc B S L kAbs pUE pSBS reflectors l.succ s :=
      Finset.sum_nonneg fun l _ ↦ geometricLSFC_nonneg hc (hfs s) kAbs hpUE.1 hpUE.2 l.succ
    linarith [mul_nonneg (div_nonneg hPt hσ.le) hnonneg]
  exact hideal.prodMk hnlos

/-- Dynamic achievable channel capacity `achievableCapacity cLos (ccmMap ...).1 (ccmMap ...).2` is
continuous in `pUE` on `nonCoincidentUEDomain`. -/
theorem continuousOn_achievableCapacity_ccmMap (cLos : Bool) {c fc B Pt σnSq : ℝ} {S L : ℕ}
    (hc : 0 < c) (hfs : ∀ s : Fin S, 0 < subcarrierFreq fc B S s)
    (hσ : 0 < σnSq) (hPt : 0 ≤ Pt) (kAbs : Fin S → ℝ)
    (pSBS : EuclideanSpace ℝ (Fin 3)) {reflectors : Fin L → PlanarReflector}
    (hε : ∀ l : Fin L, 1 < (reflectors l).permittivity) :
    ContinuousOn
      (fun pUE ↦ achievableCapacity cLos
        (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors).1
        (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors).2)
      (nonCoincidentUEDomain pSBS reflectors) := by
  have hccm := continuousOn_ccmMap hc hfs hσ hPt kAbs pSBS hε
  simp only [achievableCapacity_def]
  exact (continuousOn_const.mul (continuous_fst.comp_continuousOn hccm)).add
    (continuousOn_const.mul (continuous_snd.comp_continuousOn hccm))

/-- Time-varying achievable channel capacity $R^{(t)}(m)$ along a UE trajectory $\gamma(t)$ with
time-dependent active reflector tuple `reflectors_t` and LoS indicator `cLos_t`. -/
noncomputable def trajectoryCapacity (c fc B Pt σnSq : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pSBS : EuclideanSpace ℝ (Fin 3)) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (reflectors_t : ℝ → Fin L → PlanarReflector) (cLos_t : ℝ → Bool) (t : ℝ) : ℝ :=
  achievableCapacity (cLos_t t)
    (ccmMap c fc B Pt σnSq S L kAbs (γ t) pSBS (reflectors_t t)).1
    (ccmMap c fc B Pt σnSq S L kAbs (γ t) pSBS (reflectors_t t)).2

theorem trajectoryCapacity_def (c fc B Pt σnSq : ℝ) (S L : ℕ) (kAbs : Fin S → ℝ)
    (pSBS : EuclideanSpace ℝ (Fin 3)) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (reflectors_t : ℝ → Fin L → PlanarReflector) (cLos_t : ℝ → Bool) (t : ℝ) :
    trajectoryCapacity c fc B Pt σnSq S L kAbs pSBS γ reflectors_t cLos_t t =
      achievableCapacity (cLos_t t)
        (ccmMap c fc B Pt σnSq S L kAbs (γ t) pSBS (reflectors_t t)).1
        (ccmMap c fc B Pt σnSq S L kAbs (γ t) pSBS (reflectors_t t)).2 := by rfl

/-- Piecewise continuity along any continuous UE trajectory: on any time set $I \subseteq
\mathbb{R}$ where the active reflector tuple and LoS indicator remain constant and $\gamma(t)$ stays
in `nonCoincidentUEDomain`, `trajectoryCapacity` is `ContinuousOn` on $I$. -/
theorem continuousOn_trajectoryCapacity {c fc B Pt σnSq : ℝ} {S L : ℕ}
    (hc : 0 < c) (hfs : ∀ s : Fin S, 0 < subcarrierFreq fc B S s)
    (hσ : 0 < σnSq) (hPt : 0 ≤ Pt) (kAbs : Fin S → ℝ)
    (pSBS : EuclideanSpace ℝ (Fin 3)) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ)
    {reflectors_t : ℝ → Fin L → PlanarReflector} {cLos_t : ℝ → Bool}
    {reflectors₀ : Fin L → PlanarReflector} {cLos₀ : Bool}
    (hε : ∀ l : Fin L, 1 < (reflectors₀ l).permittivity) {I : Set ℝ}
    (href_const : ∀ t ∈ I, reflectors_t t = reflectors₀)
    (hlos_const : ∀ t ∈ I, cLos_t t = cLos₀)
    (hdom : ∀ t ∈ I, γ t ∈ nonCoincidentUEDomain pSBS reflectors₀) :
    ContinuousOn (trajectoryCapacity c fc B Pt σnSq S L kAbs pSBS γ reflectors_t cLos_t) I := by
  have hcomp : ContinuousOn
      ((fun pUE ↦ achievableCapacity cLos₀
          (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors₀).1
          (ccmMap c fc B Pt σnSq S L kAbs pUE pSBS reflectors₀).2) ∘ γ) I :=
    (continuousOn_achievableCapacity_ccmMap cLos₀ hc hfs hσ hPt kAbs pSBS hε).comp
      hγ.continuousOn hdom
  refine hcomp.congr fun t ht ↦ ?_
  simp only [trajectoryCapacity_def, Function.comp_apply, href_const t ht, hlos_const t ht]

/-- SBS position $\mathbf{p}_{\mathrm{sbs}} = (0, 1, 0)$ for the stepped-facade reflector-transition
example. -/
noncomputable def reflectorSwitchSBS : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]

/-- Continuous 3D UE trajectory $\gamma(t) = (t, 2, 0)$ moving parallel to two stepped planar
building facades. -/
noncomputable def reflectorSwitchTraj (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![t, 2, 0]

/-- First planar dielectric facade $\{y = 0\}$ ($\mathbf{n} = (0, 1, 0)$, $b = 0$, $\sigma = 0$,
$\varepsilon = 4 > 1$) active for $t < 0$. -/
noncomputable def reflectorSwitchRef1 : PlanarReflector where
  normal := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]
  offset := 0
  roughness := 0
  permittivity := 4
  normal_norm := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- Second stepped-back planar dielectric facade $\{y = -1\}$ ($\mathbf{n} = (0, 1, 0)$, $b = -1$,
$\sigma = 0$, $\varepsilon = 4 > 1$) active for $t \ge 0$. -/
noncomputable def reflectorSwitchRef2 : PlanarReflector where
  normal := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]
  offset := -1
  roughness := 0
  permittivity := 4
  normal_norm := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- Active reflector schedule switching at $t = 0$ from `reflectorSwitchRef1` ($t < 0$) to
`reflectorSwitchRef2` ($t \ge 0$). -/
noncomputable def reflectorSwitchActive (t : ℝ) : Fin 1 → PlanarReflector :=
  fun _ ↦ if t < 0 then reflectorSwitchRef1 else reflectorSwitchRef2

/-- Channel capacity along `reflectorSwitchTraj` switching active planar reflectors at $t = 0$
($c = 1$, $f_c = 1/2$, $B = 1$, $P_{\mathrm{t}} = 1$, $\sigma_{\mathrm{n}}^2 = 1$, $S = 1$,
$L = 1$, $k_{\mathrm{abs}} = 0$, and $c_{\mathrm{los}} = \mathrm{true}$). -/
noncomputable def reflectorSwitchCapacity (t : ℝ) : ℝ :=
  trajectoryCapacity 1 (1 / 2) 1 1 1 1 1 (fun _ ↦ 0) reflectorSwitchSBS reflectorSwitchTraj
    reflectorSwitchActive (fun _ ↦ true) t

theorem reflectorSwitchCapacity_def (t : ℝ) :
    reflectorSwitchCapacity t =
      trajectoryCapacity 1 (1 / 2) 1 1 1 1 1 (fun _ ↦ 0) reflectorSwitchSBS reflectorSwitchTraj
        reflectorSwitchActive (fun _ ↦ true) t := by rfl

private theorem continuous_reflectorSwitchTraj : Continuous reflectorSwitchTraj := by
  have heq : reflectorSwitchTraj = fun t : ℝ ↦
      reflectorSwitchTraj 0 + t • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]) := by
    ext t i
    fin_cases i <;> simp [reflectorSwitchTraj]
  rw [heq]
  exact continuous_const.add (continuous_id.smul continuous_const)

private theorem reflectorSwitchTraj_ne_sbs (t : ℝ) :
    reflectorSwitchTraj t ≠ reflectorSwitchSBS := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  simp [reflectorSwitchTraj, reflectorSwitchSBS] at h1

private theorem mirrorImagePoint_ref1_ne_sbs (t : ℝ) :
    mirrorImagePoint reflectorSwitchRef1 (reflectorSwitchTraj t) ≠ reflectorSwitchSBS := by
  have hue : ueSignedDist reflectorSwitchRef1 (reflectorSwitchTraj t) = 2 := by
    rw [ueSignedDist_def]
    simp [reflectorSwitchRef1, reflectorSwitchTraj,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  rw [mirrorImagePoint_def, hue] at h1
  simp [reflectorSwitchRef1, reflectorSwitchTraj, reflectorSwitchSBS] at h1
  norm_num at h1

private theorem mirrorImagePoint_ref2_ne_sbs (t : ℝ) :
    mirrorImagePoint reflectorSwitchRef2 (reflectorSwitchTraj t) ≠ reflectorSwitchSBS := by
  have hue : ueSignedDist reflectorSwitchRef2 (reflectorSwitchTraj t) = 3 := by
    rw [ueSignedDist_def]
    simp [reflectorSwitchRef2, reflectorSwitchTraj,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    norm_num
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  rw [mirrorImagePoint_def, hue] at h1
  simp [reflectorSwitchRef2, reflectorSwitchTraj, reflectorSwitchSBS] at h1
  norm_num at h1

private theorem reflectorSwitch_subcarrierFreq_pos (s : Fin 1) :
    0 < subcarrierFreq (1 / 2) 1 1 s := by
  fin_cases s
  rw [subcarrierFreq_def]
  norm_num

/-- `reflectorSwitchCapacity` is continuous on $(-\infty, 0)$ before the reflector transition. -/
theorem continuousOn_reflectorSwitchCapacity_Iio :
    ContinuousOn reflectorSwitchCapacity (Set.Iio 0) := by
  refine continuousOn_trajectoryCapacity (by norm_num) reflectorSwitch_subcarrierFreq_pos
    (by norm_num) (by norm_num) (fun _ ↦ 0) reflectorSwitchSBS continuous_reflectorSwitchTraj
    (reflectors₀ := fun _ ↦ reflectorSwitchRef1) (cLos₀ := true)
    (fun _ ↦ by simp [reflectorSwitchRef1])
    (fun t ht ↦ funext fun _ ↦ by simp [reflectorSwitchActive, Set.mem_Iio.mp ht])
    (fun _ _ ↦ rfl)
    fun t _ ↦ ⟨reflectorSwitchTraj_ne_sbs t, fun _ ↦ mirrorImagePoint_ref1_ne_sbs t⟩

/-- `reflectorSwitchCapacity` is continuous on $[0, \infty)$ after the reflector transition. -/
theorem continuousOn_reflectorSwitchCapacity_Ici :
    ContinuousOn reflectorSwitchCapacity (Set.Ici 0) := by
  refine continuousOn_trajectoryCapacity (by norm_num) reflectorSwitch_subcarrierFreq_pos
    (by norm_num) (by norm_num) (fun _ ↦ 0) reflectorSwitchSBS continuous_reflectorSwitchTraj
    (reflectors₀ := fun _ ↦ reflectorSwitchRef2) (cLos₀ := true)
    (fun _ ↦ by simp [reflectorSwitchRef2])
    (fun t ht ↦ funext fun _ ↦ by simp [reflectorSwitchActive, not_lt.mpr (Set.mem_Ici.mp ht)])
    (fun _ _ ↦ rfl)
    fun t _ ↦ ⟨reflectorSwitchTraj_ne_sbs t, fun _ ↦ mirrorImagePoint_ref2_ne_sbs t⟩

private theorem fresnelReflectance_four_zero : fresnelReflectance 4 0 = 1 / 3 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [fresnelReflectance_def, fresnelCoeff_def, Real.cos_zero, Real.sin_zero]
  norm_num [hsqrt4]

private theorem ref1_nlos_gain_at_zero :
    geometricLSFC 1 (1 / 2) 1 1 1 (fun _ ↦ 0) (reflectorSwitchTraj 0) reflectorSwitchSBS
      (fun _ ↦ reflectorSwitchRef1) 1 0 = 1 / (36 * Real.pi) := by
  have hue : ueSignedDist reflectorSwitchRef1 (reflectorSwitchTraj 0) = 2 := by
    rw [ueSignedDist_def]
    simp [reflectorSwitchRef1, reflectorSwitchTraj,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hsbs : sbsSignedDist reflectorSwitchRef1 reflectorSwitchSBS = 1 := by
    rw [sbsSignedDist_def, show reflectorSwitchSBS = reflectorSwitchRef1.normal from rfl,
      real_inner_self_eq_norm_sq, reflectorSwitchRef1.normal_norm]
    simp [reflectorSwitchRef1]
  have hnorm : ‖mirrorImagePoint reflectorSwitchRef1 (reflectorSwitchTraj 0) -
      reflectorSwitchSBS‖ = 3 := by
    rw [mirrorImagePoint_def, hue, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [reflectorSwitchRef1, reflectorSwitchTraj, reflectorSwitchSBS, Fin.isValue,
      PiLp.sub_apply, PiLp.smul_apply, WithLp.equiv_symm_apply, smul_eq_mul, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hτ : reflectionDelay 1 reflectorSwitchRef1 (reflectorSwitchTraj 0) reflectorSwitchSBS =
      3 := by
    rw [reflectionDelay_def, hnorm, div_one]
  have hψ : incidenceAngle reflectorSwitchRef1 (reflectorSwitchTraj 0) reflectorSwitchSBS = 0 := by
    rw [incidenceAngle_def, incidenceCosRatio_def, ← mirrorImagePoint_dist_sq,
      Real.sqrt_sq (norm_nonneg _), hnorm, hue, hsbs]
    norm_num
  have hfs : subcarrierFreq (1 / 2) 1 1 0 = 1 := by rw [subcarrierFreq_def]; norm_num
  change geometricLSFC 1 (1 / 2) 1 1 1 (fun _ ↦ 0) (reflectorSwitchTraj 0) reflectorSwitchSBS
      (fun _ ↦ reflectorSwitchRef1) (0 : Fin 1).succ 0 = 1 / (36 * Real.pi)
  rw [geometricLSFC_succ, pathGain_def, hfs, hτ, hψ]
  simp only [reflectorSwitchRef1, fresnelReflectance_four_zero]
  norm_num
  ring

private theorem ref2_nlos_gain_at_zero :
    geometricLSFC 1 (1 / 2) 1 1 1 (fun _ ↦ 0) (reflectorSwitchTraj 0) reflectorSwitchSBS
      (fun _ ↦ reflectorSwitchRef2) 1 0 = 1 / (60 * Real.pi) := by
  have hue : ueSignedDist reflectorSwitchRef2 (reflectorSwitchTraj 0) = 3 := by
    rw [ueSignedDist_def]
    simp [reflectorSwitchRef2, reflectorSwitchTraj,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    norm_num
  have hsbs : sbsSignedDist reflectorSwitchRef2 reflectorSwitchSBS = 2 := by
    rw [sbsSignedDist_def, show reflectorSwitchSBS = reflectorSwitchRef2.normal from rfl,
      real_inner_self_eq_norm_sq, reflectorSwitchRef2.normal_norm]
    simp [reflectorSwitchRef2]; norm_num
  have hnorm : ‖mirrorImagePoint reflectorSwitchRef2 (reflectorSwitchTraj 0) -
      reflectorSwitchSBS‖ = 5 := by
    rw [mirrorImagePoint_def, hue, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [reflectorSwitchRef2, reflectorSwitchTraj, reflectorSwitchSBS, Fin.isValue,
      PiLp.sub_apply, PiLp.smul_apply, WithLp.equiv_symm_apply, smul_eq_mul, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hτ : reflectionDelay 1 reflectorSwitchRef2 (reflectorSwitchTraj 0) reflectorSwitchSBS =
      5 := by
    rw [reflectionDelay_def, hnorm, div_one]
  have hψ : incidenceAngle reflectorSwitchRef2 (reflectorSwitchTraj 0) reflectorSwitchSBS = 0 := by
    rw [incidenceAngle_def, incidenceCosRatio_def, ← mirrorImagePoint_dist_sq,
      Real.sqrt_sq (norm_nonneg _), hnorm, hue, hsbs]
    norm_num
  have hfs : subcarrierFreq (1 / 2) 1 1 0 = 1 := by rw [subcarrierFreq_def]; norm_num
  change geometricLSFC 1 (1 / 2) 1 1 1 (fun _ ↦ 0) (reflectorSwitchTraj 0) reflectorSwitchSBS
      (fun _ ↦ reflectorSwitchRef2) (0 : Fin 1).succ 0 = 1 / (60 * Real.pi)
  rw [geometricLSFC_succ, pathGain_def, hfs, hτ, hψ]
  simp only [reflectorSwitchRef2, fresnelReflectance_four_zero]
  norm_num
  ring

/-- Jump discontinuity at $t = 0$: switching between the two stepped planar reflectors causes an
abrupt drop in channel capacity at $t = 0$. -/
theorem not_continuousAt_reflectorSwitchCapacity_zero :
    ¬ ContinuousAt reflectorSwitchCapacity 0 := by
  intro hcont
  let cap1 : ℝ → ℝ := trajectoryCapacity 1 (1 / 2) 1 1 1 1 1 (fun _ ↦ 0) reflectorSwitchSBS
    reflectorSwitchTraj (fun _ _ ↦ reflectorSwitchRef1) (fun _ ↦ true)
  have hcap1_cont : Continuous cap1 := by
    rw [← continuousOn_univ]
    exact continuousOn_trajectoryCapacity (by norm_num) reflectorSwitch_subcarrierFreq_pos
      (by norm_num) (by norm_num) (fun _ ↦ 0) reflectorSwitchSBS continuous_reflectorSwitchTraj
      (reflectors₀ := fun _ ↦ reflectorSwitchRef1) (cLos₀ := true)
      (fun _ ↦ by simp [reflectorSwitchRef1]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      fun t _ ↦ ⟨reflectorSwitchTraj_ne_sbs t, fun _ ↦ mirrorImagePoint_ref1_ne_sbs t⟩
  let u : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    rw [neg_zero] at h
    exact h
  have hu_neg : ∀ n : ℕ, u n < 0 := fun n ↦ neg_neg_of_pos (by positivity)
  have heq_u : (reflectorSwitchCapacity ∘ u) = (cap1 ∘ u) := by
    ext n
    simp only [Function.comp_apply, reflectorSwitchCapacity_def, cap1, trajectoryCapacity_def]
    have hact : reflectorSwitchActive (u n) = fun _ ↦ reflectorSwitchRef1 :=
      funext fun _ ↦ by simp [reflectorSwitchActive, hu_neg n]
    rw [hact]
  have hlim1 : Filter.Tendsto (reflectorSwitchCapacity ∘ u) Filter.atTop (nhds (cap1 0)) := by
    rw [heq_u]
    exact (hcap1_cont.tendsto 0).comp hu_tendsto
  have hlim2 : Filter.Tendsto (reflectorSwitchCapacity ∘ u) Filter.atTop
      (nhds (reflectorSwitchCapacity 0)) :=
    hcont.tendsto.comp hu_tendsto
  have heq0 : cap1 0 = reflectorSwitchCapacity 0 := tendsto_nhds_unique hlim1 hlim2
  have hlt : reflectorSwitchCapacity 0 < cap1 0 := by
    have hact0 : reflectorSwitchActive 0 = fun _ ↦ reflectorSwitchRef2 :=
      funext fun _ ↦ by simp [reflectorSwitchActive]
    simp only [reflectorSwitchCapacity_def, cap1, trajectoryCapacity_def, hact0,
      achievableCapacity_true, ccmMap_fst, idealCapacity_succ, Fin.sum_univ_one, one_mul, div_one]
    have hlos_eq :
        geometricLSFC 1 (1 / 2) 1 1 1 (fun _ ↦ 0) (reflectorSwitchTraj 0) reflectorSwitchSBS
          (fun _ ↦ reflectorSwitchRef2) 0 0 =
        geometricLSFC 1 (1 / 2) 1 1 1 (fun _ ↦ 0) (reflectorSwitchTraj 0) reflectorSwitchSBS
          (fun _ ↦ reflectorSwitchRef1) 0 0 := by
      rw [geometricLSFC_zero, geometricLSFC_zero]
    have hlos_nonneg :
        0 ≤ geometricLSFC 1 (1 / 2) 1 1 1 (fun _ ↦ 0) (reflectorSwitchTraj 0) reflectorSwitchSBS
          (fun _ ↦ reflectorSwitchRef1) 0 0 :=
      geometricLSFC_nonneg (by norm_num) (reflectorSwitch_subcarrierFreq_pos 0) (fun _ ↦ 0)
        (reflectorSwitchTraj_ne_sbs 0) (fun _ ↦ mirrorImagePoint_ref1_ne_sbs 0) 0
    change Real.logb 2 (1 + (geometricLSFC 1 (1 / 2) 1 1 1 (fun _ ↦ 0) (reflectorSwitchTraj 0)
        reflectorSwitchSBS (fun _ ↦ reflectorSwitchRef2) 0 0 +
      geometricLSFC 1 (1 / 2) 1 1 1 (fun _ ↦ 0) (reflectorSwitchTraj 0)
        reflectorSwitchSBS (fun _ ↦ reflectorSwitchRef2) 1 0)) <
      Real.logb 2 (1 + (geometricLSFC 1 (1 / 2) 1 1 1 (fun _ ↦ 0) (reflectorSwitchTraj 0)
        reflectorSwitchSBS (fun _ ↦ reflectorSwitchRef1) 0 0 +
      geometricLSFC 1 (1 / 2) 1 1 1 (fun _ ↦ 0) (reflectorSwitchTraj 0)
        reflectorSwitchSBS (fun _ ↦ reflectorSwitchRef1) 1 0))
    rw [hlos_eq, ref1_nlos_gain_at_zero, ref2_nlos_gain_at_zero]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hgain_lt : 1 / (60 * Real.pi) < 1 / (36 * Real.pi) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hgain2_pos : 0 < 1 / (60 * Real.pi) := by positivity
    exact Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
  linarith

end Papers.arxiv_2607_09795
