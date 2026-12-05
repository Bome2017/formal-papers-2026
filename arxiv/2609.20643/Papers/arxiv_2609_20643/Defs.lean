module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.CurveDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Terminal Scales, Energies, Monomial Model, and Frostman Definitions

This module builds on `Papers.arxiv_2609_20643.CurveDefs` to define the structural radius
$r_*(\Gamma)$, local doubling (`IsLocallyDoubling`), global terminal scale $r_R(\xi)$, angular
cutoff $\rho_R(\xi)$, general normal-direction energy $\mathcal{E}_R^\Gamma(f)$, centered
linearization defect $\mathfrak{e}_\Gamma(\xi, r)$, and all monomial, multiscale, and angular
Frostman definitions used across Sections 2–5 of `arXiv:2609.20643`.

## Main declarations

- `ConvexPlanarCurve.structuralRadius`, `ConvexPlanarCurve.IsLocallyDoubling`,
  `ConvexPlanarCurve.terminalProd`, `ConvexPlanarCurve.terminalThreshold`,
  `ConvexPlanarCurve.terminalScale`, `ConvexPlanarCurve.terminalCutoff`,
  `ConvexPlanarCurve.generalEnergy`, `ConvexPlanarCurve.linearizationDefect`,
  `ConvexPlanarCurve.maxLinearizationScale`.
- `monomialPhi`, `monomialGamma`, `monomialSpeed`, `monomialNormal`, `monomialEll`,
  `monomialTau`, `monomialSigma`, `monomialExtensionOp`, `monomialEnergy`,
  `monomialPushforward`.
- `normalArc`, `normalCutoff`, `intrinsicDelta`, `intrinsicEnergy`, `sublevelArc`,
  `tildePairMass`, `pairMass`, `normPairMass`, `concentrationFn`, `criticalFrostmanExp`,
  `IsAngularFrostman`, `frostmanGrowth`.

## Source correspondence

- `20_terminal_geometry_RGM-EN.tex`, `30_direct_general_RGM-EN.tex`,
  `40_monomial_RGM-EN.tex`,
  `50_multiscale_frostman_RGM-EN.tex`.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

namespace ConvexPlanarCurve

variable (Γ : ConvexPlanarCurve)

/-! ### 1. Structural Radius, Local Doubling, and Terminal Scales -/

private lemma exists_structuralRadius_aux :
    ∃ r : ℝ, 0 < r ∧ 8 * r ≤ Γ.length ∧
      ∀ s ∈ Γ.paramDomain, ∀ t ∈ Γ.paramDomain, |s - t| ≤ 8 * r →
        |Γ.angle s - Γ.angle t| ≤ Real.pi / 4 := by
  by_cases hc : Γ.isClosed = true
  · have huc_closed : UniformContinuousOn Γ.angle (Set.Icc 0 (2 * Γ.length)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (Γ.continuousOn_angle.mono (by simp [paramDomain_def, hc]))
    rw [Metric.uniformContinuousOn_iff] at huc_closed
    obtain ⟨δ, hδpos, hδ⟩ := huc_closed (Real.pi / 4) (by positivity)
    have hrpos : 0 < min (Γ.length / 8) (δ / 16) :=
      lt_min (div_pos Γ.length_pos (by norm_num)) (div_pos hδpos (by norm_num))
    refine ⟨min (Γ.length / 8) (δ / 16), hrpos,
      by linarith [min_le_left (Γ.length / 8) (δ / 16)], ?_⟩
    intro s _ t _ hst
    have hst' : |s - t| ≤ Γ.length := by
      linarith [min_le_left (Γ.length / 8) (δ / 16)]
    have hst_δ : |s - t| < δ := by
      linarith [min_le_right (Γ.length / 8) (δ / 16)]
    let m : ℤ := ⌊min s t / Γ.length⌋
    have hm_le : (m : ℝ) * Γ.length ≤ min s t :=
      (le_div_iff₀ Γ.length_pos).mp (Int.floor_le (min s t / Γ.length))
    have hm_gt : min s t < ((m : ℝ) + 1) * Γ.length :=
      (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one (min s t / Γ.length))
    have hper : ∀ k : ℤ, ∀ u : ℝ, Γ.angle (u + (k : ℝ) * Γ.length) =
        Γ.angle u + (k : ℝ) * (2 * Real.pi) := by
      intro k
      induction k using Int.induction_on with
      | zero => intro u; simp
      | succ n ih =>
        intro u
        have hstep : u + (((n : ℤ) + 1 : ℤ) : ℝ) * Γ.length =
            (u + ((n : ℤ) : ℝ) * Γ.length) + Γ.length := by
          push_cast; ring
        rw [hstep, Γ.periodic_angle hc, ih u]
        push_cast; ring
      | pred n ih =>
        intro u
        have h1 := Γ.periodic_angle hc (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length)
        have h2 : u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length + Γ.length =
            u + ((-(n : ℤ) : ℤ) : ℝ) * Γ.length := by
          push_cast; ring
        rw [h2, ih u] at h1
        push_cast at h1 ⊢
        linarith
    have hshift : ∀ u : ℝ, Γ.angle (u - (m : ℝ) * Γ.length) =
        Γ.angle u - (m : ℝ) * (2 * Real.pi) := by
      intro u
      have h1 := hper (-m) u
      push_cast at h1
      have h2 : u - (m : ℝ) * Γ.length = u + -((m : ℝ) * Γ.length) := by ring
      rw [h2, show u + -((m : ℝ) * Γ.length) = u + -(m : ℝ) * Γ.length by ring, h1]
      ring
    have hs_mem : s - (m : ℝ) * Γ.length ∈ Set.Icc 0 (2 * Γ.length) := by
      constructor
      · linarith [min_le_left s t]
      · have : s - min s t ≤ |s - t| := by
          rcases le_total s t with h | h
          · rw [min_eq_left h]; linarith [abs_nonneg (s - t)]
          · rw [min_eq_right h]; exact le_abs_self _
        linarith
    have ht_mem : t - (m : ℝ) * Γ.length ∈ Set.Icc 0 (2 * Γ.length) := by
      constructor
      · linarith [min_le_right s t]
      · have : t - min s t ≤ |s - t| := by
          rcases le_total s t with h | h
          · rw [min_eq_left h]; rw [abs_sub_comm]; exact le_abs_self _
          · rw [min_eq_right h]; linarith [abs_nonneg (s - t)]
        linarith
    have hdiff_eq : Γ.angle s - Γ.angle t =
        Γ.angle (s - (m : ℝ) * Γ.length) - Γ.angle (t - (m : ℝ) * Γ.length) := by
      rw [hshift s, hshift t]; ring
    rw [hdiff_eq]
    have hd := hδ _ hs_mem _ ht_mem (by
      rw [Real.dist_eq]
      have : (s - (m : ℝ) * Γ.length) - (t - (m : ℝ) * Γ.length) = s - t := by ring
      rwa [this])
    rw [Real.dist_eq] at hd
    exact hd.le
  · have huc_arc : UniformContinuousOn Γ.angle (Set.Icc 0 Γ.length) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (Γ.continuousOn_angle.mono (by simp [paramDomain_def, hc]))
    rw [Metric.uniformContinuousOn_iff] at huc_arc
    obtain ⟨δ, hδpos, hδ⟩ := huc_arc (Real.pi / 4) (by positivity)
    have hrpos : 0 < min (Γ.length / 8) (δ / 16) :=
      lt_min (div_pos Γ.length_pos (by norm_num)) (div_pos hδpos (by norm_num))
    refine ⟨min (Γ.length / 8) (δ / 16), hrpos,
      by linarith [min_le_left (Γ.length / 8) (δ / 16)], ?_⟩
    intro s hs t ht hst
    simp only [paramDomain_def, hc, Bool.false_eq_true, ↓reduceIte] at hs ht
    have hd := hδ s hs t ht (by
      rw [Real.dist_eq]
      linarith [min_le_right (Γ.length / 8) (δ / 16)])
    rw [Real.dist_eq] at hd
    exact hd.le

/-- Canonical structural radius $r_*(\Gamma) > 0$. -/
noncomputable def structuralRadius : ℝ :=
  sSup {r : ℝ | 0 < r ∧ 8 * r ≤ Γ.length ∧
    ∀ s ∈ Γ.paramDomain, ∀ t ∈ Γ.paramDomain, |s - t| ≤ 8 * r →
      |Γ.angle s - Γ.angle t| ≤ Real.pi / 4}

/-- Definitional unfolding of `structuralRadius`. -/
lemma structuralRadius_def :
    Γ.structuralRadius =
      sSup {r : ℝ | 0 < r ∧ 8 * r ≤ Γ.length ∧
        ∀ s ∈ Γ.paramDomain, ∀ t ∈ Γ.paramDomain, |s - t| ≤ 8 * r →
          |Γ.angle s - Γ.angle t| ≤ Real.pi / 4} := by rfl

lemma structuralRadius_pos : 0 < Γ.structuralRadius := by
  obtain ⟨r, hrpos, hrlen, hrang⟩ := Γ.exists_structuralRadius_aux
  have hbdd : BddAbove {r : ℝ | 0 < r ∧ 8 * r ≤ Γ.length ∧
      ∀ s ∈ Γ.paramDomain, ∀ t ∈ Γ.paramDomain, |s - t| ≤ 8 * r →
        |Γ.angle s - Γ.angle t| ≤ Real.pi / 4} :=
    ⟨Γ.length / 8, fun _ hx ↦ by linarith [hx.2.1]⟩
  exact lt_of_lt_of_le hrpos (le_csSup hbdd ⟨hrpos, hrlen, hrang⟩)

lemma eight_mul_structuralRadius_le : 8 * Γ.structuralRadius ≤ Γ.length := by
  obtain ⟨r, hrpos, hrlen, hrang⟩ := Γ.exists_structuralRadius_aux
  have hne : ({r : ℝ | 0 < r ∧ 8 * r ≤ Γ.length ∧
      ∀ s ∈ Γ.paramDomain, ∀ t ∈ Γ.paramDomain, |s - t| ≤ 8 * r →
        |Γ.angle s - Γ.angle t| ≤ Real.pi / 4}).Nonempty :=
    ⟨r, hrpos, hrlen, hrang⟩
  have hle : Γ.structuralRadius ≤ Γ.length / 8 :=
    csSup_le hne (fun _ hx ↦ by linarith [hx.2.1])
  linarith

lemma abs_angle_sub_le_pi_div_four {s t : ℝ} (hs : s ∈ Γ.paramDomain) (ht : t ∈ Γ.paramDomain)
    (hst : |s - t| < 8 * Γ.structuralRadius) :
    |Γ.angle s - Γ.angle t| ≤ Real.pi / 4 := by
  obtain ⟨r₀, hr₀⟩ := Γ.exists_structuralRadius_aux
  have hne : ({r : ℝ | 0 < r ∧ 8 * r ≤ Γ.length ∧
      ∀ s ∈ Γ.paramDomain, ∀ t ∈ Γ.paramDomain, |s - t| ≤ 8 * r →
        |Γ.angle s - Γ.angle t| ≤ Real.pi / 4}).Nonempty := ⟨r₀, hr₀⟩
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup hne (by linarith : |s - t| / 8 < Γ.structuralRadius)
  exact hr.2.2 s hs t ht (by linarith)

/-- Local doubling of the turning measure $\mu_\kappa$ with constant $D \ge 1$ on the structural
range $2 r \le 4 r_*(\Gamma)$ (Equation `eq:doubling`). -/
def IsLocallyDoubling (D : ℝ) : Prop :=
  1 ≤ D ∧ ∀ ξ ∈ Γ.carrier, ∀ r : ℝ, 0 < r → 2 * r ≤ 4 * Γ.structuralRadius →
    Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r)) ≤
      ENNReal.ofReal D * Γ.turningMeasure (Γ.intrinsicBall ξ r)

/-- Definitional unfolding of `IsLocallyDoubling`. -/
lemma isLocallyDoubling_def (D : ℝ) :
    Γ.IsLocallyDoubling D =
      (1 ≤ D ∧ ∀ ξ ∈ Γ.carrier, ∀ r : ℝ, 0 < r → 2 * r ≤ 4 * Γ.structuralRadius →
        Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r)) ≤
          ENNReal.ofReal D * Γ.turningMeasure (Γ.intrinsicBall ξ r)) := by rfl

/-- Logical characterization of `IsLocallyDoubling`. -/
@[simp]
lemma isLocallyDoubling_iff (D : ℝ) :
    Γ.IsLocallyDoubling D ↔
      1 ≤ D ∧ ∀ ξ ∈ Γ.carrier, ∀ r : ℝ, 0 < r → 2 * r ≤ 4 * Γ.structuralRadius →
        Γ.turningMeasure (Γ.intrinsicBall ξ (2 * r)) ≤
          ENNReal.ofReal D * Γ.turningMeasure (Γ.intrinsicBall ξ r) := Iff.rfl

/-- Product function $r \mapsto r\,\mu_\kappa(B_\Gamma(\xi, r))$ defining the terminal scale. -/
noncomputable def terminalProd (ξ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  r * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal

/-- Definitional unfolding of `terminalProd`. -/
lemma terminalProd_def (ξ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Γ.terminalProd ξ r = r * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal := by rfl

/-- Minimum of $\xi \mapsto r_*(\Gamma)\,\mu_\kappa(B_\Gamma(\xi, r_*(\Gamma)))$ over $\Gamma$. -/
noncomputable def minTerminalProd : ℝ :=
  sInf ((fun ξ ↦ Γ.terminalProd ξ Γ.structuralRadius) '' Γ.carrier)

/-- Definitional unfolding of `minTerminalProd`. -/
lemma minTerminalProd_def :
    Γ.minTerminalProd =
      sInf ((fun ξ ↦ Γ.terminalProd ξ Γ.structuralRadius) '' Γ.carrier) := by rfl

/-- Threshold radius $R_*(\Gamma) \ge 1$ above which the terminal equation is solved exactly. -/
noncomputable def terminalThreshold : ℝ :=
  max 1 Γ.minTerminalProd⁻¹

/-- Definitional unfolding of `terminalThreshold`. -/
lemma terminalThreshold_def :
    Γ.terminalThreshold = max 1 Γ.minTerminalProd⁻¹ := by rfl

lemma one_le_terminalThreshold : 1 ≤ Γ.terminalThreshold := le_max_left _ _

/-- Global terminal tangential scale $r_R(\xi) \in (0, r_*(\Gamma)]$ for $R \ge 1$ and
$\xi \in \Gamma$ (Equation `eq:terminal-general`). For $1 \le R < R_*(\Gamma)$, $r_R$ is frozen
at $r_{R_*(\Gamma)}$. -/
noncomputable def terminalScale (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup {r ∈ Set.Icc 0 Γ.structuralRadius | Γ.terminalProd ξ r ≤ (max R Γ.terminalThreshold)⁻¹}

/-- Definitional unfolding of `terminalScale`. -/
lemma terminalScale_def (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Γ.terminalScale R ξ =
      sSup {r ∈ Set.Icc 0 Γ.structuralRadius |
        Γ.terminalProd ξ r ≤ (max R Γ.terminalThreshold)⁻¹} := by rfl

/-- Global terminal angular cutoff $\rho_R(\xi) = R^{-1} / r_R(\xi)$ (Equation
`eq:rho-general`). -/
noncomputable def terminalCutoff (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  R⁻¹ / Γ.terminalScale R ξ

/-- Definitional unfolding of `terminalCutoff`. -/
lemma terminalCutoff_def (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Γ.terminalCutoff R ξ = R⁻¹ / Γ.terminalScale R ξ := by rfl

/-- General normal-direction energy $\mathcal{E}_R^\Gamma(f)$ in $[0, \infty]$
(Equation `eq:energy-general`). -/
noncomputable def generalEnergy (R : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ, ∫⁻ η,
    ENNReal.ofReal (‖f ξ‖ ^ 2 * ‖f η‖ ^ 2 /
      (‖Γ.gaussMap ξ - Γ.gaussMap η‖ + max (Γ.terminalCutoff R ξ) (Γ.terminalCutoff R η)))
    ∂Γ.surfaceMeasure ∂Γ.surfaceMeasure

/-- Definitional unfolding of `generalEnergy`. -/
lemma generalEnergy_def (R : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    Γ.generalEnergy R f =
      ∫⁻ ξ, ∫⁻ η,
        ENNReal.ofReal (‖f ξ‖ ^ 2 * ‖f η‖ ^ 2 /
          (‖Γ.gaussMap ξ - Γ.gaussMap η‖ + max (Γ.terminalCutoff R ξ) (Γ.terminalCutoff R η)))
        ∂Γ.surfaceMeasure ∂Γ.surfaceMeasure := by rfl

/-- Centered linearization defect
$\mathfrak{e}_\Gamma(\xi, r) = \sup_{\eta \in B_\Gamma(\xi, r)}
\mathrm{dist}(\eta, \xi + \mathbb{R} T(\xi))$. -/
noncomputable def linearizationDefect (ξ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  sSup ((fun η ↦ Γ.tangentLineDist η ξ) '' Γ.intrinsicBall ξ r)

/-- Definitional unfolding of `linearizationDefect`. -/
lemma linearizationDefect_def (ξ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Γ.linearizationDefect ξ r =
      sSup ((fun η ↦ Γ.tangentLineDist η ξ) '' Γ.intrinsicBall ξ r) := by rfl

/-- Maximal centered linearization scale $r_{\mathrm{lin}, R}^{(A)}(\xi)$. -/
noncomputable def maxLinearizationScale (A R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ r ≤ Γ.structuralRadius ∧ Γ.linearizationDefect ξ r ≤ A * R⁻¹}

/-- Definitional unfolding of `maxLinearizationScale`. -/
lemma maxLinearizationScale_def (A R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Γ.maxLinearizationScale A R ξ =
      sSup {r : ℝ | 0 < r ∧ r ≤ Γ.structuralRadius ∧
        Γ.linearizationDefect ξ r ≤ A * R⁻¹} := by rfl

end ConvexPlanarCurve

/-! ### 2. Monomial Model, Multiscale Energy, and Angular Frostman Definitions -/

/-- Monomial graph function $\phi_k(t) = t^k$. -/
noncomputable def monomialPhi (k t : ℝ) : ℝ := t ^ k

/-- Definitional unfolding of `monomialPhi`. -/
lemma monomialPhi_def (k t : ℝ) : monomialPhi k t = t ^ k := by rfl

/-- Monomial curve parametrization $\gamma_k(t) = (t, t^k)$. -/
noncomputable def monomialGamma (k t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec t (t ^ k)

/-- Definitional unfolding of `monomialGamma`. -/
lemma monomialGamma_def (k t : ℝ) : monomialGamma k t = planeVec t (t ^ k) := by rfl

/-- Speed $|\gamma_k'(t)| = \sqrt{1 + k^2 t^{2k - 2}}$. -/
noncomputable def monomialSpeed (k t : ℝ) : ℝ :=
  Real.sqrt (1 + k ^ 2 * t ^ (2 * k - 2))

/-- Definitional unfolding of `monomialSpeed`. -/
lemma monomialSpeed_def (k t : ℝ) :
    monomialSpeed k t = Real.sqrt (1 + k ^ 2 * t ^ (2 * k - 2)) := by rfl

/-- Unit normal $\mathcal{N}_k(t) = \frac{(-k t^{k-1}, 1)}{\sqrt{1 + k^2 t^{2k-2}}}$
(Equation `eq:normal-monomial`). -/
noncomputable def monomialNormal (k t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (-k * t ^ (k - 1) / monomialSpeed k t) (1 / monomialSpeed k t)

/-- Definitional unfolding of `monomialNormal`. -/
lemma monomialNormal_def (k t : ℝ) :
    monomialNormal k t =
      planeVec (-k * t ^ (k - 1) / monomialSpeed k t) (1 / monomialSpeed k t) := by rfl

/-- Monomial tangential scale $\ell_R(t) = R^{-1/2} (t + R^{-1/k})^{-(k-2)/2}$
(Equation `eq:ell-monomial`). -/
noncomputable def monomialEll (k R t : ℝ) : ℝ :=
  R ^ (-(1 / 2 : ℝ)) * (t + R ^ (-(1 / k))) ^ (-(k - 2) / 2)

/-- Definitional unfolding of `monomialEll`. -/
lemma monomialEll_def (k R t : ℝ) :
    monomialEll k R t = R ^ (-(1 / 2 : ℝ)) * (t + R ^ (-(1 / k))) ^ (-(k - 2) / 2) := by rfl

/-- Monomial angular cutoff $\tau_R(t) = R^{-1/2} (t + R^{-1/k})^{(k-2)/2}$
(Equation `eq:tau-monomial`). -/
noncomputable def monomialTau (k R t : ℝ) : ℝ :=
  R ^ (-(1 / 2 : ℝ)) * (t + R ^ (-(1 / k))) ^ ((k - 2) / 2)

/-- Definitional unfolding of `monomialTau`. -/
lemma monomialTau_def (k R t : ℝ) :
    monomialTau k R t = R ^ (-(1 / 2 : ℝ)) * (t + R ^ (-(1 / k))) ^ ((k - 2) / 2) := by rfl

/-- Arc-length measure $\mathrm{d}\sigma(t) = |\gamma_k'(t)|\,\mathrm{d}t$ on $[0, 1]$. -/
noncomputable def monomialSigma (k : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 1)).withDensity (fun t ↦ ENNReal.ofReal (monomialSpeed k t))

/-- Definitional unfolding of `monomialSigma`. -/
lemma monomialSigma_def (k : ℝ) :
    monomialSigma k =
      (volume.restrict (Set.Icc 0 1)).withDensity
        (fun t ↦ ENNReal.ofReal (monomialSpeed k t)) := by rfl

/-- Extension operator $E_{\gamma_k} f(x) = \int_0^1 e^{2\pi i x \cdot \gamma_k(t)}
f(t)\,\mathrm{d}\sigma(t)$ for the monomial curve. -/
noncomputable def monomialExtensionOp (k : ℝ) (f : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ t, Complex.exp (((2 * Real.pi * ⟪x, monomialGamma k t⟫_ℝ : ℝ) : ℂ) * Complex.I) * f t
    ∂monomialSigma k

/-- Definitional unfolding of `monomialExtensionOp`. -/
lemma monomialExtensionOp_def (k : ℝ) (f : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    monomialExtensionOp k f x =
      ∫ t, Complex.exp (((2 * Real.pi * ⟪x, monomialGamma k t⟫_ℝ : ℝ) : ℂ) * Complex.I) * f t
        ∂monomialSigma k := by rfl

/-- Adapted monomial energy $\mathcal{E}_{R, k}(f)$ in $[0, \infty]$
(Equation `eq:energy-adapted-monomial`). -/
noncomputable def monomialEnergy (k R : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ u, ∫⁻ v,
    ENNReal.ofReal (‖f u‖ ^ 2 * ‖f v‖ ^ 2 /
      (‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R ((u + v) / 2)))
    ∂monomialSigma k ∂monomialSigma k

/-- Definitional unfolding of `monomialEnergy`. -/
lemma monomialEnergy_def (k R : ℝ) (f : ℝ → ℂ) :
    monomialEnergy k R f =
      ∫⁻ u, ∫⁻ v,
        ENNReal.ofReal (‖f u‖ ^ 2 * ‖f v‖ ^ 2 /
          (‖monomialNormal k u - monomialNormal k v‖ + monomialTau k R ((u + v) / 2)))
        ∂monomialSigma k ∂monomialSigma k := by rfl

/-- Pushforward measure $\nu_f = (\mathcal{N}_k)_\#(|f|^2\,\mathrm{d}\sigma)$ on the normal arc
$\Omega_k \subset \mathbb{S}^1$. -/
noncomputable def monomialPushforward (k : ℝ) (f : ℝ → ℂ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.map (monomialNormal k)
    ((monomialSigma k).withDensity (fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2)))

/-- Definitional unfolding of `monomialPushforward`. -/
lemma monomialPushforward_def (k : ℝ) (f : ℝ → ℂ) :
    monomialPushforward k f =
      Measure.map (monomialNormal k)
        ((monomialSigma k).withDensity (fun t ↦ ENNReal.ofReal (‖f t‖ ^ 2))) := by rfl

/-- Normal arc $\Omega_k = \mathcal{N}_k([0, 1]) \subset \mathbb{S}^1$. -/
noncomputable def normalArc (k : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  monomialNormal k '' Set.Icc 0 1

/-- Definitional unfolding of `normalArc`. -/
lemma normalArc_def (k : ℝ) : normalArc k = monomialNormal k '' Set.Icc 0 1 := by rfl

/-- Terminal angular cutoff $\rho_R$ transferred to the normal arc $\Omega_k$
(Equation `eq:rho-monomial-normal`), satisfying $\rho_R(\mathcal{N}_k(t)) = \tau_R(t)$. -/
noncomputable def normalCutoff (k R : ℝ) (ω : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  monomialTau k R (Function.invFunOn (monomialNormal k) (Set.Icc 0 1) ω)

/-- Definitional unfolding of `normalCutoff`. -/
lemma normalCutoff_def (k R : ℝ) (ω : EuclideanSpace ℝ (Fin 2)) :
    normalCutoff k R ω =
      monomialTau k R (Function.invFunOn (monomialNormal k) (Set.Icc 0 1) ω) := by rfl

/-- Effective angular distance $\Delta_R(\omega, \omega') =
|\omega - \omega'| + \max\{\rho_R(\omega), \rho_R(\omega')\}$. -/
noncomputable def intrinsicDelta (k R : ℝ) (ω ω' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖ω - ω'‖ + max (normalCutoff k R ω) (normalCutoff k R ω')

/-- Definitional unfolding of `intrinsicDelta`. -/
lemma intrinsicDelta_def (k R : ℝ) (ω ω' : EuclideanSpace ℝ (Fin 2)) :
    intrinsicDelta k R ω ω' =
      ‖ω - ω'‖ + max (normalCutoff k R ω) (normalCutoff k R ω') := by rfl

/-- Intrinsic normal-arc energy $\mathcal{I}_R(\nu)$ (Equation `eq:intrinsic-I`). -/
noncomputable def intrinsicEnergy (k R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
  ∫⁻ ω in normalArc k, ∫⁻ ω' in normalArc k,
    ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν ∂ν

/-- Definitional unfolding of `intrinsicEnergy`. -/
lemma intrinsicEnergy_def (k R : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    intrinsicEnergy k R ν =
      ∫⁻ ω in normalArc k, ∫⁻ ω' in normalArc k,
        ENNReal.ofReal ((intrinsicDelta k R ω ω')⁻¹) ∂ν ∂ν := by rfl

/-- Sublevel set $\Omega_R(r) = \{\omega \in \Omega_k : \rho_R(\omega) \le r\}$. -/
noncomputable def sublevelArc (k R r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ω ∈ normalArc k | normalCutoff k R ω ≤ r}

/-- Definitional unfolding of `sublevelArc`. -/
lemma sublevelArc_def (k R r : ℝ) :
    sublevelArc k R r = {ω ∈ normalArc k | normalCutoff k R ω ≤ r} := by rfl

/-- Combined pair mass $\widetilde{P}_R(r; \nu) =
(\nu \times \nu)\{(\omega, \omega') \in \Omega_k^2 : \Delta_R(\omega, \omega') \le r\}$. -/
noncomputable def tildePairMass (k R r : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
  ((ν.restrict (normalArc k)).prod (ν.restrict (normalArc k)))
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      intrinsicDelta k R p.1 p.2 ≤ r}

/-- Definitional unfolding of `tildePairMass`. -/
lemma tildePairMass_def (k R r : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    tildePairMass k R r ν =
      ((ν.restrict (normalArc k)).prod (ν.restrict (normalArc k)))
        {p | intrinsicDelta k R p.1 p.2 ≤ r} := by rfl

/-- Separated pair mass $P_R(r; \nu) = (\nu \times \nu)\{(\omega, \omega') \in \Omega_R(r)^2 :
|\omega - \omega'| \le r\}$. -/
noncomputable def pairMass (k R r : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
  ((ν.restrict (sublevelArc k R r)).prod (ν.restrict (sublevelArc k R r)))
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | ‖p.1 - p.2‖ ≤ r}

/-- Definitional unfolding of `pairMass`. -/
lemma pairMass_def (k R r : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    pairMass k R r ν =
      ((ν.restrict (sublevelArc k R r)).prod (ν.restrict (sublevelArc k R r)))
        {p | ‖p.1 - p.2‖ ≤ r} := by rfl

/-- Normalized pair-mass profile $\mathfrak{q}_R(r; \nu) = P_R(r; \nu) / (\nu(\Omega_k)^2 r)$. -/
noncomputable def normPairMass (k R r : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (pairMass k R r ν).toReal / ((ν (normalArc k)).toReal ^ 2 * r)

/-- Definitional unfolding of `normPairMass`. -/
lemma normPairMass_def (k R r : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    normPairMass k R r ν =
      (pairMass k R r ν).toReal / ((ν (normalArc k)).toReal ^ 2 * r) := by rfl

/-- Maximal angular concentration function
$\mathfrak{C}_R(r; \nu) = \sup_{\omega \in \Omega_k}
\frac{\nu(B(\omega, r) \cap \Omega_R(r))}{\nu(\Omega_k) r}$. -/
noncomputable def concentrationFn (k R r : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup ((fun ω ↦ (ν (Metric.closedBall ω r ∩ sublevelArc k R r)).toReal /
    ((ν (normalArc k)).toReal * r)) '' normalArc k)

/-- Definitional unfolding of `concentrationFn`. -/
lemma concentrationFn_def (k R r : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    concentrationFn k R r ν =
      sSup ((fun ω ↦ (ν (Metric.closedBall ω r ∩ sublevelArc k R r)).toReal /
        ((ν (normalArc k)).toReal * r)) '' normalArc k) := by rfl

/-- Critical Frostman exponent $s_c(k) = \frac{k - 2}{3 k - 4}$ (Equation `eq:critical-s`). -/
noncomputable def criticalFrostmanExp (k : ℝ) : ℝ :=
  (k - 2) / (3 * k - 4)

/-- Definitional unfolding of `criticalFrostmanExp`. -/
lemma criticalFrostmanExp_def (k : ℝ) :
    criticalFrostmanExp k = (k - 2) / (3 * k - 4) := by rfl

/-- Angular $s$-dimensional Frostman condition on a finite measure $\nu$ supported on $\Omega_k$
(Equation `eq:frostman-assumption`): $\nu(\Omega_k^c) = 0$, $0 < \nu(\Omega_k) < \infty$, and
$\nu(B(\omega, r)) \le F_s \nu(\Omega_k) r^s$ for all $\omega \in \Omega_k$ and
$0 < r \le 1$. -/
def IsAngularFrostman (k s Fs : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) : Prop :=
  0 < Fs ∧ ν (normalArc k)ᶜ = 0 ∧ 0 < ν (normalArc k) ∧ ν (normalArc k) ≠ ⊤ ∧
    ∀ ω ∈ normalArc k, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ν (Metric.ball ω r) ≤ ENNReal.ofReal (Fs * r ^ s) * ν (normalArc k)

/-- Definitional unfolding of `IsAngularFrostman`. -/
lemma isAngularFrostman_def (k s Fs : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    IsAngularFrostman k s Fs ν =
      (0 < Fs ∧ ν (normalArc k)ᶜ = 0 ∧ 0 < ν (normalArc k) ∧ ν (normalArc k) ≠ ⊤ ∧
        ∀ ω ∈ normalArc k, ∀ r : ℝ, 0 < r → r ≤ 1 →
          ν (Metric.ball ω r) ≤ ENNReal.ofReal (Fs * r ^ s) * ν (normalArc k)) := by rfl

/-- Logical characterization of `IsAngularFrostman`. -/
@[simp]
lemma isAngularFrostman_iff (k s Fs : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    IsAngularFrostman k s Fs ν ↔
      0 < Fs ∧ ν (normalArc k)ᶜ = 0 ∧ 0 < ν (normalArc k) ∧ ν (normalArc k) ≠ ⊤ ∧
        ∀ ω ∈ normalArc k, ∀ r : ℝ, 0 < r → r ≤ 1 →
          ν (Metric.ball ω r) ≤ ENNReal.ofReal (Fs * r ^ s) * ν (normalArc k) := Iff.rfl

/-- Growth factor $\Phi_{k, s}(R)$ in Theorem `thm:frostman-phase` and Corollary
`cor:frostman-restriction`. -/
noncomputable def frostmanGrowth (k s R : ℝ) : ℝ :=
  if s < criticalFrostmanExp k then R ^ ((k - 1) / k * (1 - 2 * s))
  else if s = criticalFrostmanExp k then R ^ ((k - 1) / (3 * k - 4)) * (1 + Real.log R)
  else if s < 1 then R ^ ((1 - s) / 2)
  else 1 + Real.log R

/-- Definitional unfolding of `frostmanGrowth`. -/
lemma frostmanGrowth_def (k s R : ℝ) :
    frostmanGrowth k s R =
      if s < criticalFrostmanExp k then R ^ ((k - 1) / k * (1 - 2 * s))
      else if s = criticalFrostmanExp k then R ^ ((k - 1) / (3 * k - 4)) * (1 + Real.log R)
      else if s < 1 then R ^ ((1 - s) / 2)
      else 1 + Real.log R := by rfl

end Papers.arxiv_2609_20643
