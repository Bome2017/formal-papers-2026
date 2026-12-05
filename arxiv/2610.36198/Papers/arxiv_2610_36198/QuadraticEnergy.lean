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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2610_36198.Kinematics
public import Papers.arxiv_2610_36198.FirstIntegral
public import Papers.arxiv_2610_36198.ExistenceCriterion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quadratic Spring Energies, Normalized Speed, and Turning-Point Extraction

Formalizes the quadratic spring energy `\mathscr{U}(\varepsilon) = \frac{\mu}{2}\varepsilon^2`,
the normalized wave speed `\theta = |c|\sqrt{\rho_0/\mu}` (Section 4.2), and the shared
extremum/constant-sign extraction lemma for nonconstant classical solitary waves used in the
exhaustion arguments for the quadratic Green–Lagrange and Hencky models, from R. S. Hallyburton,
I. Giorgio, and C. Rodriguez, *One-dimensional second-gradient elasticity: pantograph-inspired
energies and solitary waves* (`arXiv:2610.36198v1`).

## Main declarations

* `quadraticEnergy`, `quadraticEnergy_contDiff`, `quadraticEnergy_reference`,
  `hasDerivAt_quadraticEnergy`, `deriv_quadraticEnergy`: quadratic lower-order energy and its
  reference-state normalization.
* `normalizedSpeed`, `normalizedSpeed_lt_one_iff`, `normalizedSpeed_lt_one_iff_abs`,
  `normalizedSpeed_gt_half_iff_abs`, `normalizedSpeed_pos_iff`: dimensionless speed parameter
  `\theta = |c|\sqrt{\rho_0/\mu}` and speed-window equivalences.
* `solitary_wave_extremum_and_sign`: extraction of a nonzero extremum turning point and strict
  constant sign for any nonconstant classical solitary wave.

## Source correspondence

Corresponds to `1D_SG_Elasticity_v26.tex`, Section 4.2
(lines 1311–1324).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36198

open Filter Set Topology

/-! ### Common Quadratic Spring Energy and Normalized Wave Speed -/

/-- Quadratic lower-order spring energy `\mathscr{U}(\varepsilon) = \frac{\mu}{2}\varepsilon^2`. -/
noncomputable def quadraticEnergy (μ ε : ℝ) : ℝ :=
  μ / 2 * ε ^ 2

lemma quadraticEnergy_def (μ ε : ℝ) : quadraticEnergy μ ε = μ / 2 * ε ^ 2 := by
  rfl

/-- Smoothness (`C^\infty`) of the quadratic lower-order energy on `\mathbb{R}`. -/
theorem quadraticEnergy_contDiff (μ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (quadraticEnergy μ) := by
  have hfun : quadraticEnergy μ = fun ε : ℝ ↦ μ / 2 * ε ^ 2 := funext (quadraticEnergy_def μ)
  rw [hfun]
  exact contDiff_const.mul (contDiff_id.pow 2)

/-- Derivative of the quadratic lower-order energy:
`\mathscr{U}'(\varepsilon) = \mu \varepsilon`. -/
lemma hasDerivAt_quadraticEnergy (μ ε : ℝ) :
    HasDerivAt (quadraticEnergy μ) (μ * ε) ε := by
  have hfun : quadraticEnergy μ = fun x : ℝ ↦ μ / 2 * x ^ 2 := funext (quadraticEnergy_def μ)
  rw [hfun]
  convert ((hasDerivAt_id' ε).pow 2).const_mul (μ / 2) using 1
  ring

/-- Pointwise derivative `\mathscr{U}'(\varepsilon) = \mu \varepsilon`. -/
lemma deriv_quadraticEnergy (μ ε : ℝ) : deriv (quadraticEnergy μ) ε = μ * ε :=
  (hasDerivAt_quadraticEnergy μ ε).deriv

/-- Reference-state normalization of the quadratic lower-order energy:
`\mathscr{U}(0) = 0`, `\mathscr{U}'(0) = 0`, and `\mathscr{U}''(0) = \mu`. -/
theorem quadraticEnergy_reference (μ : ℝ) :
    quadraticEnergy μ 0 = 0 ∧
    deriv (quadraticEnergy μ) 0 = 0 ∧
    iteratedDeriv 2 (quadraticEnergy μ) 0 = μ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [quadraticEnergy_def]; ring
  · rw [deriv_quadraticEnergy, mul_zero]
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (quadraticEnergy μ) = fun x ↦ μ * x := funext (deriv_quadraticEnergy μ)
    rw [hfun]
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul μ).deriv

/-- Normalized wave speed `\theta := |c| \sqrt{\rho_0 / \mu}`. -/
noncomputable def normalizedSpeed (ρ₀ μ c : ℝ) : ℝ :=
  |c| * Real.sqrt (ρ₀ / μ)

lemma normalizedSpeed_def (ρ₀ μ c : ℝ) :
    normalizedSpeed ρ₀ μ c = |c| * Real.sqrt (ρ₀ / μ) := by
  rfl

/-- Nonnegativity of `normalizedSpeed`. -/
lemma normalizedSpeed_nonneg (ρ₀ μ c : ℝ) : 0 ≤ normalizedSpeed ρ₀ μ c := by
  rw [normalizedSpeed_def]
  exact mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg _)

/-- Squared normalized speed identity `\theta^2 = \rho_0 c^2 / \mu`. -/
lemma normalizedSpeed_sq {ρ₀ μ c : ℝ} (hρ : 0 ≤ ρ₀) (hμ : 0 < μ) :
    (normalizedSpeed ρ₀ μ c) ^ 2 = ρ₀ * c ^ 2 / μ := by
  rw [normalizedSpeed_def, mul_pow, sq_abs, Real.sq_sqrt (div_nonneg hρ hμ.le)]
  ring

/-- Product identity `\mu \theta^2 = \rho_0 c^2`. -/
lemma mul_normalizedSpeed_sq {ρ₀ μ c : ℝ} (hρ : 0 ≤ ρ₀) (hμ : 0 < μ) :
    μ * (normalizedSpeed ρ₀ μ c) ^ 2 = ρ₀ * c ^ 2 := by
  rw [normalizedSpeed_sq hρ hμ, mul_div_cancel₀ _ hμ.ne']

/-- Equivalence of the subsonic condition `\theta < 1` with `\mu - \rho_0 c^2 > 0`. -/
theorem normalizedSpeed_lt_one_iff {ρ₀ μ c : ℝ} (hρ : 0 < ρ₀) (hμ : 0 < μ) :
    normalizedSpeed ρ₀ μ c < 1 ↔ 0 < μ - ρ₀ * c ^ 2 := by
  have hθ0 : 0 ≤ normalizedSpeed ρ₀ μ c := normalizedSpeed_nonneg ρ₀ μ c
  have hsq : normalizedSpeed ρ₀ μ c < 1 ↔ (normalizedSpeed ρ₀ μ c) ^ 2 < 1 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsq, normalizedSpeed_sq hρ.le hμ, div_lt_one hμ]
  constructor <;> intro h <;> linarith

/-- Equivalence of `\theta < 1` with `|c| < \sqrt{\mu / \rho_0}`. -/
lemma normalizedSpeed_lt_one_iff_abs {ρ₀ μ c : ℝ} (hρ : 0 < ρ₀) (hμ : 0 < μ) :
    normalizedSpeed ρ₀ μ c < 1 ↔ |c| < Real.sqrt (μ / ρ₀) := by
  rw [normalizedSpeed_def]
  have hprod : Real.sqrt (ρ₀ / μ) * Real.sqrt (μ / ρ₀) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hρ.le hμ.le)]
    have h1 : ρ₀ / μ * (μ / ρ₀) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  have hs_pos : 0 < Real.sqrt (ρ₀ / μ) := Real.sqrt_pos.mpr (div_pos hρ hμ)
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h (Real.sqrt_pos.mpr (div_pos hμ hρ))
    rw [mul_assoc, hprod, mul_one, one_mul] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h hs_pos
    rw [mul_comm (Real.sqrt (μ / ρ₀)), hprod] at hm
    exact hm

/-- Equivalence of `1 / 2 < \theta` with `\frac{1}{2} \sqrt{\mu / \rho_0} < |c|`. -/
lemma normalizedSpeed_gt_half_iff_abs {ρ₀ μ c : ℝ} (hρ : 0 < ρ₀) (hμ : 0 < μ) :
    1 / 2 < normalizedSpeed ρ₀ μ c ↔ 1 / 2 * Real.sqrt (μ / ρ₀) < |c| := by
  rw [normalizedSpeed_def]
  have hprod : Real.sqrt (ρ₀ / μ) * Real.sqrt (μ / ρ₀) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hρ.le hμ.le)]
    have h1 : ρ₀ / μ * (μ / ρ₀) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  have hs_pos : 0 < Real.sqrt (ρ₀ / μ) := Real.sqrt_pos.mpr (div_pos hρ hμ)
  have ht_pos : 0 < Real.sqrt (μ / ρ₀) := Real.sqrt_pos.mpr (div_pos hμ hρ)
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h ht_pos
    rw [mul_assoc, hprod, mul_one] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h hs_pos
    rw [mul_assoc, mul_comm (Real.sqrt (μ / ρ₀)), hprod, mul_one] at hm
    exact hm

/-- Equivalence of `0 < \theta` with `c \neq 0` for `\rho_0, \mu > 0`. -/
lemma normalizedSpeed_pos_iff {ρ₀ μ c : ℝ} (hρ : 0 < ρ₀) (hμ : 0 < μ) :
    0 < normalizedSpeed ρ₀ μ c ↔ c ≠ 0 := by
  rw [normalizedSpeed_def]
  have hs : 0 < Real.sqrt (ρ₀ / μ) := Real.sqrt_pos.mpr (div_pos hρ hμ)
  constructor
  · intro h hc
    rw [hc, abs_zero, zero_mul] at h
    exact lt_irrefl 0 h
  · intro hc
    exact mul_pos (abs_pos.mpr hc) hs

/-! ### Shared Turning-Point Extraction for Exhaustion Arguments -/

/-- Any nonconstant classical traveling solitary wave for a smooth lower-order energy with
`\mathscr{U}(0) = \mathscr{U}'(0) = 0` attains a nonzero extremum strain `z_0` where
`Q_c(\varepsilon(z_0)) = 0`, never vanishes anywhere, and maintains constant sign. -/
theorem solitary_wave_extremum_and_sign (S : NormalizedStrain) {U : ℝ → ℝ}
    {ρ₀ c κ : ℝ} {disp : ℝ → ℝ} (hκ : 0 < κ)
    (hU_cd : ContDiffOn ℝ (2 : ℕ) U S.range) (hU0 : U 0 = 0) (hU'0 : deriv U 0 = 0)
    (hwave : IsMatchedTravelingSolitaryWave S U ρ₀ c κ disp)
    (hnc : ¬ ∃ C : ℝ, ∀ z, disp z = C) :
    let f : ℝ → ℝ := fun z ↦ 1 + deriv disp z
    let ε : ℝ → ℝ := fun z ↦ S.η (f z)
    ∃ z₀ : ℝ,
      ε z₀ ∈ S.range ∧
      ε z₀ ≠ 0 ∧
      effectivePotential S U ρ₀ c (ε z₀) = 0 ∧
      (∀ z, |ε z| ≤ |ε z₀|) ∧
      ((∀ z, 0 < ε z) ∨ (∀ z, ε z < 0)) := by
  intro f ε
  obtain ⟨-, hode, hfi⟩ := matched_solitary_wave_first_integral_of_pde S hU_cd hU0 hU'0 hwave
  rw [isMatchedTravelingSolitaryWave_iff_profile_ode] at hwave
  rcases hwave with ⟨hdisp_cd, hfJ, -, hf_lim, -, -⟩
  have hf_cd3 : ContDiff ℝ (3 : ℕ) f := contDiff_const.add (hdisp_cd.deriv' (n := 3))
  have hε_mem : ∀ z, ε z ∈ S.range := fun z ↦ by
    rw [NormalizedStrain.range_def]
    exact ⟨f z, hfJ z, rfl⟩
  have hε_cd2 : ContDiff ℝ (2 : ℕ) ε :=
    (S.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiff
      (hf_cd3.of_le (by norm_num)) hfJ
  have hε_tend : Tendsto ε (cocompact ℝ) (𝓝 0) := by
    have hc : ContinuousAt S.η 1 := S.continuousOn.continuousAt (S.isOpen_J.mem_nhds S.one_mem)
    simpa only [Function.comp_def, S.map_one] using hc.tendsto.comp hf_lim
  have hε_ne_zero : ∃ z₁, ε z₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hd0 : ∀ z, deriv disp z = 0 := fun z ↦ by
      have hf1 : f z = 1 := S.injOn (hfJ z) S.one_mem ((hall z).trans S.map_one.symm)
      linarith [hf1]
    exact hnc ⟨disp 0, fun z ↦ is_const_of_deriv_eq_zero (hdisp_cd.differentiable (by simp))
      hd0 z 0⟩
  rcases hε_ne_zero with ⟨z₁, hz₁⟩
  have hε_abs_pos₁ : 0 < |ε z₁| := abs_pos.mpr hz₁
  have hε_abs_tend : Tendsto (fun z ↦ |ε z|) (cocompact ℝ) (𝓝 0) := by
    simpa only [abs_zero] using hε_tend.abs
  have hev : {z : ℝ | |ε z| < |ε z₁|} ∈ cocompact ℝ :=
    hε_abs_tend.eventually (Iio_mem_nhds hε_abs_pos₁)
  rw [Filter.mem_cocompact] at hev
  obtain ⟨K, hK_c, hK_sub⟩ := hev
  rcases hK_c.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  let M : ℝ := max (max R |z₁|) 1
  have hz₁_mem : z₁ ∈ Icc (-M) M := abs_le.mp (le_trans (le_max_right _ _) (le_max_left _ _))
  have hK_Icc : K ⊆ Icc (-M) M := fun x hx ↦ by
    have hb : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
    exact abs_le.mp (hb.trans (le_trans (le_max_left _ _) (le_max_left _ _)))
  obtain ⟨z₀, -, hmax_on⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨z₁, hz₁_mem⟩ hε_cd2.continuous.abs.continuousOn
  have hmax_all : ∀ z : ℝ, |ε z| ≤ |ε z₀| := fun z ↦ by
    by_cases hz : z ∈ Icc (-M) M
    · exact hmax_on hz
    · exact le_trans (le_of_lt (hK_sub fun h ↦ hz (hK_Icc h))) (hmax_on hz₁_mem)
  have hε_z₀_ne : ε z₀ ≠ 0 := abs_pos.mp (lt_of_lt_of_le hε_abs_pos₁ (hmax_on hz₁_mem))
  have hε'_z₀ : deriv ε z₀ = 0 := by
    rcases lt_or_gt_of_ne hε_z₀_ne with hneg | hpos
    · have hmin : ∀ z : ℝ, ε z₀ ≤ ε z := fun z ↦ by
        have hle := hmax_all z
        rw [abs_of_neg hneg] at hle
        linarith [neg_abs_le (ε z)]
      exact (IsMinOn.isLocalMin (fun z _ ↦ hmin z) univ_mem).deriv_eq_zero
    · have hmax : ∀ z : ℝ, ε z ≤ ε z₀ := fun z ↦ by
        have hle := hmax_all z
        rw [abs_of_pos hpos] at hle
        linarith [le_abs_self (ε z)]
      exact (IsMaxOn.isLocalMax (fun z _ ↦ hmax z) univ_mem).deriv_eq_zero
  have hQ_z₀ : effectivePotential S U ρ₀ c (ε z₀) = 0 := by
    rw [← hfi z₀, hε'_z₀, zero_pow two_ne_zero, mul_zero]
  have hε_never_zero : ∀ z, ε z ≠ 0 := by
    intro z₂ hz₂
    have hε'_z₂ : deriv ε z₂ = 0 := by
      have h1 := hfi z₂
      change κ / 2 * (deriv ε z₂) ^ 2 = effectivePotential S U ρ₀ c (ε z₂) at h1
      rw [hz₂, effectivePotential_zero S ρ₀ c hU0] at h1
      have hsq : (deriv ε z₂) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq
    have hQ_cd2 : ContDiffOn ℝ 2 (effectivePotential S U ρ₀ c) S.range := by
      have hfun : effectivePotential S U ρ₀ c =
          fun x ↦ U x - ρ₀ * c ^ 2 / 2 * (S.inv x - 1) ^ 2 :=
        funext (effectivePotential_def S U ρ₀ c)
      rw [hfun]
      exact hU_cd.sub (contDiffOn_const.mul
        (((S.contDiffOn_inv.of_le (WithTop.coe_le_coe.mpr le_top)).sub contDiffOn_const).pow 2))
    have hzero_ode : ∀ z : ℝ, κ * iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) z =
        deriv (effectivePotential S U ρ₀ c) ((fun _ : ℝ ↦ (0 : ℝ)) z) := fun z ↦ by
      rw [iteratedDeriv_const]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero]
      exact (effectivePotential_deriv_zero S ρ₀ c
        ((hU_cd.contDiffAt (S.isOpen_range.mem_nhds S.zero_mem_range)).differentiableAt
          (by simp)) hU'0).symm
    have heq_zero : ∀ z, ε z = 0 :=
      second_order_ode_unique_on_univ hκ.ne' S.isOpen_range hQ_cd2 hε_mem
        (fun _ ↦ S.zero_mem_range) (hε_cd2.differentiable (by simp))
        (differentiable_const 0)
        ((hε_cd2.deriv' (n := 1)).differentiable (by simp))
        (by simp [differentiable_const])
        hode hzero_ode hz₂ (by simpa using hε'_z₂)
    exact hz₁ (heq_zero z₁)
  have hsign : (∀ z, 0 < ε z) ∨ (∀ z, ε z < 0) := by
    rcases lt_or_gt_of_ne (hε_never_zero z₀) with hneg | hpos
    · right
      intro z
      by_contra hge
      push Not at hge
      have hpos_z : 0 < ε z := lt_of_le_of_ne hge (hε_never_zero z).symm
      rcases le_total z₀ z with hle | hle
      · have h0mem : (0 : ℝ) ∈ Icc (ε z₀) (ε z) := ⟨hneg.le, hpos_z.le⟩
        obtain ⟨w, -, hw⟩ :=
          intermediate_value_Icc hle hε_cd2.continuous.continuousOn h0mem
        exact hε_never_zero w hw
      · have h0mem : (0 : ℝ) ∈ Icc (ε z₀) (ε z) := ⟨hneg.le, hpos_z.le⟩
        obtain ⟨w, -, hw⟩ :=
          intermediate_value_Icc' hle hε_cd2.continuous.continuousOn h0mem
        exact hε_never_zero w hw
    · left
      intro z
      by_contra hle
      push Not at hle
      have hneg_z : ε z < 0 := lt_of_le_of_ne hle (hε_never_zero z)
      rcases le_total z₀ z with hord | hord
      · have h0mem : (0 : ℝ) ∈ Icc (ε z) (ε z₀) := ⟨hneg_z.le, hpos.le⟩
        obtain ⟨w, -, hw⟩ :=
          intermediate_value_Icc' hord hε_cd2.continuous.continuousOn h0mem
        exact hε_never_zero w hw
      · have h0mem : (0 : ℝ) ∈ Icc (ε z) (ε z₀) := ⟨hneg_z.le, hpos.le⟩
        obtain ⟨w, -, hw⟩ :=
          intermediate_value_Icc hord hε_cd2.continuous.continuousOn h0mem
        exact hε_never_zero w hw
  exact ⟨z₀, hε_mem z₀, hε_z₀_ne, hQ_z₀, hmax_all, hsign⟩

end Papers.arxiv_2610_36198
