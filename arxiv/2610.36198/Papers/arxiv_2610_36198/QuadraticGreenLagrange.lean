module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. S. Hallyburton, I. Giorgio, C.
   Rodriguez, "One-dimensional second-gradient elasticity: pantograph-inspired energies and
   solitary waves", arXiv:2610.36198 (v1), https://arxiv.org/abs/2610.36198. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Filter
public import Papers.arxiv_2610_36198.Kinematics
public import Papers.arxiv_2610_36198.FirstIntegral
public import Papers.arxiv_2610_36198.ExistenceCriterion
public import Papers.arxiv_2610_36198.QuadraticEnergy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Solitary Waves for Quadratic Green–Lagrange Spring Energy

Formalizes Section 4.2.1 (solitary waves for quadratic spring energy in the Green–Lagrange
normalized finite-strain measure: factored effective potential, turning-point analysis on the
speed window `\frac{1}{2}\sqrt{\mu/\rho_0} < |c| < \sqrt{\mu/\rho_0}`, existence and
qualitative properties, nonexistence on tensile strains and below `\theta \le 1/2`, and full
exhaustion of nonconstant subsonic solitary waves) of R. S. Hallyburton, I. Giorgio, and
C. Rodriguez, *One-dimensional second-gradient elasticity: pantograph-inspired energies and
solitary waves* (`arXiv:2610.36198v1`).

## Main declarations

* `quadraticGL_effectivePotential_eq`: factored effective potential
  `Q_c(E) = \frac{\mu}{2} s^2 [(1 + s/2)^2 - \theta^2]`.
* `quadraticGL_turning_point`, `quadraticGL_solitary_wave_exists`: turning-point analysis and
  existence/uniqueness of compressive solitary waves for `\frac{1}{2} < \theta < 1`.
* `quadraticGL_no_tensile_turning_point`, `quadraticGL_no_compressive_turning_point`,
  `quadraticGL_subsonic_solitary_wave_exhaustion`: nonexistence outside `\frac{1}{2} < \theta < 1`
  and complete classification of nonconstant subsonic solitary waves.

## Source correspondence

Corresponds to `1D_SG_Elasticity_v26.tex`, Section 4.2.1
(lines 1325–1349).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36198

open Filter MeasureTheory Set Topology

/-! ### Section 4.2.1: Quadratic Green–Lagrange Strain Model -/

/-- Factored effective potential for Green–Lagrange strain with quadratic spring energy:
for stretch `F > 0`, `s = F - 1`, `E = (F^2 - 1)/2`, and `\theta = |c|\sqrt{\rho_0/\mu}`,
`Q_c(E) = \frac{\mu}{2} s^2 \left[(1 + s/2)^2 - \theta^2\right]`. -/
theorem quadraticGL_effectivePotential_eq {μ ρ₀ c F : ℝ}
    (hρ : 0 ≤ ρ₀) (hμ : 0 < μ) (hF : 0 < F) :
    let s : ℝ := F - 1
    let E : ℝ := (F ^ 2 - 1) / 2
    let θ : ℝ := normalizedSpeed ρ₀ μ c
    effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c E =
      μ / 2 * s ^ 2 * ((1 + s / 2) ^ 2 - θ ^ 2) := by
  intro s E θ
  have hFJ : F ∈ greenLagrangeNormalizedStrain.J := by
    rw [greenLagrangeNormalizedStrain_J]; exact hF
  have hηF : greenLagrangeNormalizedStrain.η F = E := greenLagrangeNormalizedStrain_η F
  have hinv : greenLagrangeNormalizedStrain.inv E = F := by
    rw [← hηF]; exact greenLagrangeNormalizedStrain.inv_apply hFJ
  rw [effectivePotential_def, quadraticEnergy_def, hinv]
  have hμθ : ρ₀ * c ^ 2 = μ * θ ^ 2 := (mul_normalizedSpeed_sq hρ hμ).symm
  rw [hμθ]
  dsimp only [s, E]
  ring

/-- Turning-point analysis for the quadratic Green–Lagrange model on the compressive speed window
`1/2 < \theta < 1`: setting `A = 2\theta(1 - \theta)`, the segment `[-A, 0]` lies inside the
admissible strain range `(-1/2, \infty)`, the minimum stretch is `F_* = 2\theta - 1 > 0`,
`q(s) = Q_c(-s)` is strictly positive on `(0, A)`, vanishes at `A`, and satisfies
`Q_c'(-A) = 2\mu\theta(1-\theta)^2 / (2\theta - 1) > 0` and `q'(A) < 0`. -/
theorem quadraticGL_turning_point {μ ρ₀ c : ℝ} (hρ : 0 < ρ₀) (hμ : 0 < μ)
    (hθ_lo : 1 / 2 < normalizedSpeed ρ₀ μ c) (hθ_hi : normalizedSpeed ρ₀ μ c < 1) :
    let θ : ℝ := normalizedSpeed ρ₀ μ c
    let A : ℝ := 2 * θ * (1 - θ)
    let q : ℝ → ℝ :=
      fun s ↦ effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c (-s)
    (0 < A ∧ A < 1 / 2) ∧
    uIcc 0 (-A) ⊆ greenLagrangeNormalizedStrain.range ∧
    greenLagrangeNormalizedStrain.inv (-A) = 2 * θ - 1 ∧
    (∀ s ∈ Ioo 0 A, 0 < q s) ∧
    q A = 0 ∧
    deriv (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c) (-A) =
      2 * μ * θ * (1 - θ) ^ 2 / (2 * θ - 1) ∧
    deriv q A = -(2 * μ * θ * (1 - θ) ^ 2 / (2 * θ - 1)) ∧
    deriv q A < 0 := by
  intro θ A q
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith
  have hA_lt : A < 1 / 2 := by
    have hsq : 0 < (θ - 1 / 2) ^ 2 := sq_pos_of_pos (by linarith)
    dsimp only [A]; nlinarith
  have hseg : uIcc 0 (-A) ⊆ greenLagrangeNormalizedStrain.range := by
    intro E hE
    rw [uIcc_of_ge (by linarith : -A ≤ 0)] at hE
    rw [greenLagrangeNormalizedStrain_range, mem_Ioi]
    linarith [hE.1]
  have hFstar_pos : 0 < 2 * θ - 1 := by linarith
  have hFstar_η : greenLagrangeNormalizedStrain.η (2 * θ - 1) = -A := by
    rw [greenLagrangeNormalizedStrain_η]
    dsimp only [A]; ring
  have hinv_A : greenLagrangeNormalizedStrain.inv (-A) = 2 * θ - 1 := by
    rw [← hFstar_η]
    exact greenLagrangeNormalizedStrain.inv_apply
      (by rw [greenLagrangeNormalizedStrain_J]; exact hFstar_pos)
  have hq_pos : ∀ s ∈ Ioo 0 A, 0 < q s := by
    intro s hs
    have hmem : -s ∈ greenLagrangeNormalizedStrain.range := by
      rw [greenLagrangeNormalizedStrain_range, mem_Ioi]; linarith [hs.2]
    have hAmem : -A ∈ greenLagrangeNormalizedStrain.range := by
      rw [greenLagrangeNormalizedStrain_range, mem_Ioi]; linarith
    let F : ℝ := greenLagrangeNormalizedStrain.inv (-s)
    have hF_pos : 0 < F := greenLagrangeNormalizedStrain.inv_pos hmem
    have hF_lo : 2 * θ - 1 < F := by
      rw [← hinv_A]
      exact greenLagrangeNormalizedStrain.inv_strictMonoOn hAmem hmem (by linarith [hs.2])
    have hF_hi : F < 1 := by
      rw [← greenLagrangeNormalizedStrain.inv_zero]
      exact greenLagrangeNormalizedStrain.inv_strictMonoOn hmem
        greenLagrangeNormalizedStrain.zero_mem_range (by linarith [hs.1])
    have hE_eq : (F ^ 2 - 1) / 2 = -s := by
      rw [← greenLagrangeNormalizedStrain_η F]
      exact greenLagrangeNormalizedStrain.apply_inv hmem
    dsimp only [q]
    rw [← hE_eq, quadraticGL_effectivePotential_eq hρ.le hμ hF_pos]
    have hs_sq : 0 < (F - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have hmid : θ < 1 + (F - 1) / 2 := by linarith
    have hfac : 0 < (1 + (F - 1) / 2) ^ 2 - θ ^ 2 := by nlinarith
    exact mul_pos (mul_pos (half_pos hμ) hs_sq) hfac
  have hq_A : q A = 0 := by
    dsimp only [q]
    have hE_eq : ((2 * θ - 1) ^ 2 - 1) / 2 = -A := by dsimp only [A]; ring
    rw [← hE_eq, quadraticGL_effectivePotential_eq hρ.le hμ hFstar_pos]
    ring
  have hAmem : -A ∈ greenLagrangeNormalizedStrain.range := by
    rw [greenLagrangeNormalizedStrain_range, mem_Ioi]; linarith
  have hQ_deriv :
      deriv (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c) (-A) =
        2 * μ * θ * (1 - θ) ^ 2 / (2 * θ - 1) := by
    have hU_diff : DifferentiableAt ℝ (quadraticEnergy μ) (-A) :=
      (hasDerivAt_quadraticEnergy μ (-A)).differentiableAt
    rw [deriv_effectivePotential_eq_div greenLagrangeNormalizedStrain ρ₀ c hAmem hU_diff,
      deriv_quadraticEnergy, hinv_A]
    have hη_deriv : deriv greenLagrangeNormalizedStrain.η (2 * θ - 1) = 2 * θ - 1 := by
      have hfun : greenLagrangeNormalizedStrain.η = sethHillStrain 2 := by
        ext x; rw [greenLagrangeNormalizedStrain_η, sethHillStrain_two]
      rw [hfun, deriv_sethHillStrain 2 hFstar_pos]
      norm_num
    rw [hη_deriv, (mul_normalizedSpeed_sq hρ.le hμ).symm]
    have hne : 2 * θ - 1 ≠ 0 := hFstar_pos.ne'
    dsimp only [A]
    field_simp [hne]
    ring
  have hq_deriv : deriv q A = -(2 * μ * θ * (1 - θ) ^ 2 / (2 * θ - 1)) := by
    have hQ_diff : DifferentiableAt ℝ
        (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c) (-A) :=
      ((contDiffOn_effectivePotential greenLagrangeNormalizedStrain ρ₀ c
        (quadraticEnergy_contDiff μ).contDiffOn).contDiffAt
        (greenLagrangeNormalizedStrain.isOpen_range.mem_nhds hAmem)).differentiableAt (by simp)
    have hcomp : HasDerivAt q
        (deriv (effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c) (-A) *
          (-1)) A := by
      simpa only [Function.comp_def] using hQ_diff.hasDerivAt.comp A (hasDerivAt_neg A)
    rw [hcomp.deriv, hQ_deriv]
    ring
  have hq_deriv_neg : deriv q A < 0 := by
    rw [hq_deriv]
    have hnum : 0 < 2 * μ * θ * (1 - θ) ^ 2 :=
      mul_pos (mul_pos (mul_pos two_pos hμ) (by linarith)) (sq_pos_of_pos (by linarith))
    linarith [div_pos hnum hFstar_pos]
  exact ⟨⟨hA_pos, hA_lt⟩, hseg, hinv_A, hq_pos, hq_A, hQ_deriv, hq_deriv, hq_deriv_neg⟩

/-- Existence, qualitative properties, exponential tails, finite mechanical energy, negative
displacement offset, and uniqueness of the compressive solitary wave for Green–Lagrange strain
with quadratic spring energy on the speed window
`\frac{1}{2}\sqrt{\mu/\rho_0} < |c| < \sqrt{\mu/\rho_0}`. -/
theorem quadraticGL_solitary_wave_exists {μ ρ₀ c κ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ₀)
    (hμ : 0 < μ) (hc_lo : 1 / 2 * Real.sqrt (μ / ρ₀) < |c|) (hc_hi : |c| < Real.sqrt (μ / ρ₀)) :
    let θ : ℝ := normalizedSpeed ρ₀ μ c
    let A : ℝ := 2 * θ * (1 - θ)
    let q : ℝ → ℝ :=
      fun s ↦ effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c (-s)
    let ε : ℝ → ℝ := centeredStrainProfile (-1) κ q A
    let f : ℝ → ℝ :=
      centeredStretchProfile greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c κ (-1) A
    let disp : ℝ → ℝ :=
      centeredDisplacementProfile greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c κ (-1) A 0
    let lam : ℝ := Real.sqrt ((μ - ρ₀ * c ^ 2) / κ)
    IsMatchedTravelingSolitaryWave greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c κ disp ∧
    ContDiff ℝ (⊤ : ℕ∞) disp ∧
    (¬ ∃ C : ℝ, ∀ z, disp z = C) ∧
    (∀ z, 1 + deriv disp z = f z) ∧
    (∀ z, 0 < f z) ∧
    (∀ z, greenLagrangeNormalizedStrain.η (f z) = ε z) ∧
    f 0 = 2 * θ - 1 ∧
    StrictMonoOn f (Ici 0) ∧
    (∀ t : ℝ, StrictMono (fun X ↦ X + disp (X - c * t)) ∧
      Function.Bijective (fun X ↦ X + disp (X - c * t))) ∧
    (∀ z, ε (-z) = ε z) ∧
    ε 0 = -A ∧
    (∀ z, -A ≤ ε z ∧ ε z < 0) ∧
    (∀ z, κ / 2 * (deriv ε z) ^ 2 =
      effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c (ε z)) ∧
    Tendsto f (cocompact ℝ) (𝓝 1) ∧
    (∃ C > 0,
      (fun z ↦ ε z + C * Real.exp (-lam * |z|))
        =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|)) ∧
      (fun z ↦ f z - 1 + C * Real.exp (-lam * |z|))
        =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|))) ∧
    Integrable (fun z ↦ ρ₀ * c ^ 2 / 2 * (f z - 1) ^ 2 +
      κ / 2 * (deriv ε z) ^ 2 + quadraticEnergy μ (ε z)) volume ∧
    Tendsto disp atBot (𝓝 0) ∧
    Tendsto disp atTop (𝓝 (∫ y, (f y - 1))) ∧
    ∫ y, (f y - 1) < 0 ∧
    (∀ disp₂ : ℝ → ℝ,
      IsMatchedTravelingSolitaryWave greenLagrangeNormalizedStrain (quadraticEnergy μ)
        ρ₀ c κ disp₂ →
      (¬ ∃ C : ℝ, ∀ z, disp₂ z = C) →
      (∀ z, greenLagrangeNormalizedStrain.η (1 + deriv disp₂ z) ∈ uIcc 0 (-A)) →
      ∃ z₀ C₀ : ℝ, ∀ z, disp₂ (z + z₀) = disp z + C₀) := by
  intro θ A q ε f disp lam
  have hθ_lo : 1 / 2 < θ := (normalizedSpeed_gt_half_iff_abs hρ hμ).mpr hc_lo
  have hθ_hi : θ < 1 := (normalizedSpeed_lt_one_iff_abs hρ hμ).mpr hc_hi
  have hμc : 0 < μ - ρ₀ * c ^ 2 := (normalizedSpeed_lt_one_iff hρ hμ).mp hθ_hi
  obtain ⟨⟨hA_pos, -⟩, hseg, hinv_A, hq_pos, hq_A, -, -, hq'_A⟩ :=
    quadraticGL_turning_point hρ hμ hθ_lo hθ_hi
  obtain ⟨hU0, hU'0, hU''0⟩ := quadraticEnergy_reference μ
  have hq_eq : (fun s ↦
      effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c ((-1) * s)) = q :=
    funext fun s ↦ by dsimp only [q]; rw [neg_one_mul]
  have hseg' : uIcc 0 ((-1) * A) ⊆ greenLagrangeNormalizedStrain.range := by
    simpa only [neg_one_mul] using hseg
  have hq_pos' : ∀ s ∈ Ioo 0 A,
      0 < effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c ((-1) * s) :=
    fun s hs ↦ by simpa only [neg_one_mul] using hq_pos s hs
  have hq_A' : effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c
      ((-1) * A) = 0 := by simpa only [neg_one_mul] using hq_A
  have hq'_A' : deriv (fun s ↦
      effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c ((-1) * s)) A <
      0 := by rw [hq_eq]; exact hq'_A
  obtain ⟨hwave, hdisp_cd, hnc, h1add, hf_pos, hηf, hbij, hε_even, hε0, hε_bounds, hε_anti,
    hε_fi, hf_lim, -, -, ⟨C, hC_pos, hε_tail, hf_tail⟩, henergy, hbot, htop, hoff, huniq⟩ :=
    proposition_general_solitary_wave greenLagrangeNormalizedStrain hκ hμc
      (quadraticEnergy_contDiff μ).contDiffOn hU0 hU'0 hU''0 (Or.inr rfl) hA_pos hseg'
      hq_pos' hq_A' hq'_A'
  rw [hq_eq] at hηf hε_even hε0 hε_bounds hε_anti hε_fi hε_tail henergy
  have hε0' : ε 0 = -A := by simpa only [neg_one_mul] using hε0
  have hε_bounds' : ∀ z, -A ≤ ε z ∧ ε z < 0 := fun z ↦ by
    have hb := hε_bounds z
    constructor <;> linarith
  have hf0 : f 0 = 2 * θ - 1 := by
    dsimp only [f]
    rw [centeredStretchProfile_def, hq_eq]
    change greenLagrangeNormalizedStrain.inv (ε 0) = 2 * θ - 1
    rw [hε0', hinv_A]
  have hf_mono : StrictMonoOn f (Ici 0) := by
    intro x hx y hy hxy
    have habs : |ε y| < |ε x| := hε_anti hx hy hxy
    rw [abs_of_neg (hε_bounds' y).2, abs_of_neg (hε_bounds' x).2] at habs
    have hε_lt : ε x < ε y := by linarith
    have hx_mem : ε x ∈ greenLagrangeNormalizedStrain.range :=
      hseg (by rw [uIcc_of_ge (by linarith)]; exact ⟨(hε_bounds' x).1, (hε_bounds' x).2.le⟩)
    have hy_mem : ε y ∈ greenLagrangeNormalizedStrain.range :=
      hseg (by rw [uIcc_of_ge (by linarith)]; exact ⟨(hε_bounds' y).1, (hε_bounds' y).2.le⟩)
    dsimp only [f]
    rw [centeredStretchProfile_def, centeredStretchProfile_def, hq_eq]
    exact greenLagrangeNormalizedStrain.inv_strictMonoOn hx_mem hy_mem hε_lt
  have hε_tail' : (fun z ↦ ε z + C * Real.exp (-lam * |z|))
      =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|)) := by
    convert hε_tail using 1
    ext z; ring
  have hf_tail' : (fun z ↦ f z - 1 + C * Real.exp (-lam * |z|))
      =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|)) := by
    convert hf_tail using 1
    ext z; ring
  have hoff' : ∫ y, (f y - 1) < 0 := by linarith
  refine ⟨hwave, hdisp_cd, hnc, h1add, hf_pos, hηf, hf0, hf_mono, hbij, hε_even, hε0',
    hε_bounds', hε_fi, hf_lim, ⟨C, hC_pos, hε_tail', hf_tail'⟩, henergy, hbot, htop, hoff',
    fun disp₂ hw₂ hnc₂ hseg₂ ↦ huniq disp₂ hw₂ hnc₂ (by simpa only [neg_one_mul] using hseg₂)⟩

/-- For subsonic speeds `\mu - \rho_0 c^2 > 0`, the quadratic Green–Lagrange effective potential
is strictly positive for all tensile strains `E > 0`, so no tensile turning point exists. -/
theorem quadraticGL_no_tensile_turning_point {μ ρ₀ c E : ℝ} (hρ : 0 < ρ₀) (hμ : 0 < μ)
    (hsub : 0 < μ - ρ₀ * c ^ 2) (hE : 0 < E) :
    0 < effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c E := by
  have hθ_hi : normalizedSpeed ρ₀ μ c < 1 := (normalizedSpeed_lt_one_iff hρ hμ).mpr hsub
  have hmem : E ∈ greenLagrangeNormalizedStrain.range := by
    rw [greenLagrangeNormalizedStrain_range, mem_Ioi]; linarith
  let F : ℝ := greenLagrangeNormalizedStrain.inv E
  have hF_pos : 0 < F := greenLagrangeNormalizedStrain.inv_pos hmem
  have hF_gt : 1 < F := by
    rw [← greenLagrangeNormalizedStrain.inv_zero]
    exact greenLagrangeNormalizedStrain.inv_strictMonoOn
      greenLagrangeNormalizedStrain.zero_mem_range hmem hE
  have hE_eq : (F ^ 2 - 1) / 2 = E := by
    rw [← greenLagrangeNormalizedStrain_η F]
    exact greenLagrangeNormalizedStrain.apply_inv hmem
  rw [← hE_eq, quadraticGL_effectivePotential_eq hρ.le hμ hF_pos]
  have hs_sq : 0 < (F - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hθ0 : 0 ≤ normalizedSpeed ρ₀ μ c := normalizedSpeed_nonneg ρ₀ μ c
  have hfac : 0 < (1 + (F - 1) / 2) ^ 2 - (normalizedSpeed ρ₀ μ c) ^ 2 := by nlinarith
  exact mul_pos (mul_pos (half_pos hμ) hs_sq) hfac

/-- For speeds with `\theta \le 1/2`, the quadratic Green–Lagrange effective potential is strictly
positive on all admissible compressive strains `E \in (-1/2, 0)`, so no compressive turning point
exists. -/
theorem quadraticGL_no_compressive_turning_point {μ ρ₀ c E : ℝ} (hρ : 0 < ρ₀) (hμ : 0 < μ)
    (hθ : normalizedSpeed ρ₀ μ c ≤ 1 / 2) (hE_lo : -1 / 2 < E) (hE_hi : E < 0) :
    0 < effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c E := by
  have hmem : E ∈ greenLagrangeNormalizedStrain.range := by
    rw [greenLagrangeNormalizedStrain_range, mem_Ioi]; exact hE_lo
  let F : ℝ := greenLagrangeNormalizedStrain.inv E
  have hF_pos : 0 < F := greenLagrangeNormalizedStrain.inv_pos hmem
  have hF_lt : F < 1 := by
    rw [← greenLagrangeNormalizedStrain.inv_zero]
    exact greenLagrangeNormalizedStrain.inv_strictMonoOn hmem
      greenLagrangeNormalizedStrain.zero_mem_range hE_hi
  have hE_eq : (F ^ 2 - 1) / 2 = E := by
    rw [← greenLagrangeNormalizedStrain_η F]
    exact greenLagrangeNormalizedStrain.apply_inv hmem
  rw [← hE_eq, quadraticGL_effectivePotential_eq hρ.le hμ hF_pos]
  have hs_sq : 0 < (F - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hθ0 : 0 ≤ normalizedSpeed ρ₀ μ c := normalizedSpeed_nonneg ρ₀ μ c
  have hfac : 0 < (1 + (F - 1) / 2) ^ 2 - (normalizedSpeed ρ₀ μ c) ^ 2 := by nlinarith
  exact mul_pos (mul_pos (half_pos hμ) hs_sq) hfac

/-- Exhaustion of nonconstant subsonic solitary waves for the quadratic Green–Lagrange model:
any nonconstant classical subsonic solitary wave must have speed in the window
`\frac{1}{2}\sqrt{\mu/\rho_0} < |c| < \sqrt{\mu/\rho_0}`, must be strictly compressive
everywhere, and coincides up to spatial translation and an additive displacement constant with the
unique centered compressive profile. -/
theorem quadraticGL_subsonic_solitary_wave_exhaustion {μ ρ₀ c κ : ℝ} {disp : ℝ → ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ₀) (hμ : 0 < μ) (hsub : 0 < μ - ρ₀ * c ^ 2)
    (hwave : IsMatchedTravelingSolitaryWave greenLagrangeNormalizedStrain
      (quadraticEnergy μ) ρ₀ c κ disp)
    (hnc : ¬ ∃ C : ℝ, ∀ z, disp z = C) :
    let θ : ℝ := normalizedSpeed ρ₀ μ c
    let A : ℝ := 2 * θ * (1 - θ)
    let q : ℝ → ℝ :=
      fun s ↦ effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c (-s)
    1 / 2 * Real.sqrt (μ / ρ₀) < |c| ∧
    (∀ z, 1 + deriv disp z < 1) ∧
    (∀ z, greenLagrangeNormalizedStrain.η (1 + deriv disp z) ∈ Ico (-A) 0) ∧
    ∃ z₀ C₀ : ℝ,
      (∀ z, disp (z + z₀) =
        centeredDisplacementProfile greenLagrangeNormalizedStrain (quadraticEnergy μ)
          ρ₀ c κ (-1) A 0 z + C₀) ∧
      (∀ z, 1 + deriv disp (z + z₀) =
        centeredStretchProfile greenLagrangeNormalizedStrain (quadraticEnergy μ)
          ρ₀ c κ (-1) A z) ∧
      (∀ z, greenLagrangeNormalizedStrain.η (1 + deriv disp (z + z₀)) =
        centeredStrainProfile (-1) κ q A z) := by
  intro θ A q
  obtain ⟨hU0, hU'0, hU''0⟩ := quadraticEnergy_reference μ
  have hU_cd2 : ContDiffOn ℝ (2 : ℕ) (quadraticEnergy μ) greenLagrangeNormalizedStrain.range :=
    ((quadraticEnergy_contDiff μ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  obtain ⟨z₀, hz₀_mem, hz₀_ne, hQ_z₀, hmax_all, hsign⟩ :=
    solitary_wave_extremum_and_sign greenLagrangeNormalizedStrain hκ hU_cd2 hU0 hU'0 hwave hnc
  let f : ℝ → ℝ := fun z ↦ 1 + deriv disp z
  let ε : ℝ → ℝ := fun z ↦ greenLagrangeNormalizedStrain.η (f z)
  have hε_z₀_neg : ε z₀ < 0 := by
    rcases lt_or_gt_of_ne hz₀_ne with hneg | hpos
    · exact hneg
    · exact absurd hQ_z₀ (quadraticGL_no_tensile_turning_point hρ hμ hsub hpos).ne'
  have hz₀_lo : -1 / 2 < ε z₀ := by
    have hm := hz₀_mem
    rwa [greenLagrangeNormalizedStrain_range, mem_Ioi] at hm
  have hθ_lo : 1 / 2 < θ := by
    by_contra hle
    push Not at hle
    exact (quadraticGL_no_compressive_turning_point hρ hμ hle hz₀_lo hε_z₀_neg).ne' hQ_z₀
  have hc_lo : 1 / 2 * Real.sqrt (μ / ρ₀) < |c| := (normalizedSpeed_gt_half_iff_abs hρ hμ).mp hθ_lo
  have hθ_hi : θ < 1 := (normalizedSpeed_lt_one_iff hρ hμ).mpr hsub
  have hε_all_neg : ∀ z, ε z < 0 := by
    rcases hsign with hpos | hneg
    · exact absurd (hpos z₀) (not_lt_of_gt hε_z₀_neg)
    · exact hneg
  have hf_lt_one : ∀ z, f z < 1 := by
    intro z
    have hwave' := hwave
    rw [isMatchedTravelingSolitaryWave_iff_profile_ode] at hwave'
    have hfJ : f z ∈ greenLagrangeNormalizedStrain.J := hwave'.2.1 z
    have hlt : greenLagrangeNormalizedStrain.η (f z) < greenLagrangeNormalizedStrain.η 1 := by
      rw [greenLagrangeNormalizedStrain.map_one]
      exact hε_all_neg z
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq] at hlt; exact lt_irrefl _ hlt
    · exact lt_asymm hlt
        (greenLagrangeNormalizedStrain.strictMonoOn greenLagrangeNormalizedStrain.one_mem hfJ hgt)
  have hε_z₀_eq : ε z₀ = -A := by
    let F₀ : ℝ := greenLagrangeNormalizedStrain.inv (ε z₀)
    have hF₀_pos : 0 < F₀ := greenLagrangeNormalizedStrain.inv_pos hz₀_mem
    have hF₀_lt : F₀ < 1 := by
      rw [← greenLagrangeNormalizedStrain.inv_zero]
      exact greenLagrangeNormalizedStrain.inv_strictMonoOn hz₀_mem
        greenLagrangeNormalizedStrain.zero_mem_range hε_z₀_neg
    have hE₀ : (F₀ ^ 2 - 1) / 2 = ε z₀ := by
      rw [← greenLagrangeNormalizedStrain_η F₀]
      exact greenLagrangeNormalizedStrain.apply_inv hz₀_mem
    change effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c (ε z₀) = 0
      at hQ_z₀
    rw [← hE₀, quadraticGL_effectivePotential_eq hρ.le hμ hF₀_pos] at hQ_z₀
    have hfac0 : (1 + (F₀ - 1) / 2) ^ 2 - θ ^ 2 = 0 := by
      have hne : μ / 2 * (F₀ - 1) ^ 2 ≠ 0 :=
        (mul_pos (half_pos hμ) (sq_pos_of_ne_zero (by linarith))).ne'
      exact (mul_eq_zero.mp hQ_z₀).resolve_left hne
    have hF₀_eq : F₀ = 2 * θ - 1 := by
      have hpos_sum : 0 < 1 + (F₀ - 1) / 2 + θ := by linarith
      have hdiff : (1 + (F₀ - 1) / 2 - θ) * (1 + (F₀ - 1) / 2 + θ) = 0 := by linarith
      have h0 : 1 + (F₀ - 1) / 2 - θ = 0 := (mul_eq_zero.mp hdiff).resolve_right hpos_sum.ne'
      linarith
    rw [← hE₀, hF₀_eq]
    dsimp only [A]
    ring
  have hε_Ico : ∀ z, ε z ∈ Ico (-A) 0 := fun z ↦ by
    have hle := hmax_all z
    rw [abs_of_neg (hε_all_neg z), abs_of_neg hε_z₀_neg, hε_z₀_eq] at hle
    exact ⟨by linarith, hε_all_neg z⟩
  obtain ⟨⟨hA_pos, -⟩, hseg, -, hq_pos, hq_A, -, -, hq'_A⟩ :=
    quadraticGL_turning_point hρ hμ hθ_lo hθ_hi
  have hq_eq : (fun s ↦
      effectivePotential greenLagrangeNormalizedStrain (quadraticEnergy μ) ρ₀ c ((-1) * s)) = q :=
    funext fun s ↦ by dsimp only [q]; rw [neg_one_mul]
  have hseg_wave : ∀ z, ε z ∈ uIcc 0 ((-1) * A) := fun z ↦ by
    rw [neg_one_mul, uIcc_of_ge (by linarith)]
    exact ⟨(hε_Ico z).1, (hε_Ico z).2.le⟩
  obtain ⟨z₁, C₀, hdisp_eq, hf_eq, hε_eq⟩ :=
    matched_solitary_wave_unique greenLagrangeNormalizedStrain hκ hsub
      (quadraticEnergy_contDiff μ).contDiffOn hU0 hU'0 hU''0 (Or.inr rfl) hA_pos
      (by simpa only [neg_one_mul] using hseg)
      (fun s hs ↦ by simpa only [neg_one_mul] using hq_pos s hs)
      (by simpa only [neg_one_mul] using hq_A)
      (by rw [hq_eq]; exact hq'_A)
      hwave hnc hseg_wave
  rw [hq_eq] at hε_eq
  exact ⟨hc_lo, hf_lt_one, hε_Ico, z₁, C₀, hdisp_eq, hf_eq, hε_eq⟩

end Papers.arxiv_2610_36198
