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

public import Papers.arxiv_2610_36198.Kinematics
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Strain Transformation, Quartic Homoclinic Profile, and Engineering-Strain Model

Formalizes Sections 4.3, 4.4, and 4.5 (together with the engineering-strain tail asymptotics from
Section 4.8) of R. S. Hallyburton, I. Giorgio, and C. Rodriguez, *One-dimensional second-gradient
elasticity: pantograph-inspired energies and solitary waves* (`arXiv:2610.36198v1`).

## Main declarations

* `strainMapIntegrand`, `contDiffOn_strainMapIntegrand`: removable-singularity kernel
  `(\eta^{-1}(s) - 1)^{-1} - s^{-1}` and its `C^\infty` regularity on `S.range`.
* `canonicalStrainMap`, `canonicalStrainMap_contDiffOn`, `canonicalStrainMap_ode`,
  `canonicalStrainMap_deriv_pos`, `canonicalStrainMap_strictMonoOn`,
  `canonicalStrainMap_eq_of_ode`: canonical strain transformation `R(\varepsilon)`, its ODE
  `R'(\varepsilon)(\eta^{-1}(\varepsilon) - 1) = R(\varepsilon)`, strict monotonicity, and
  uniqueness among normalized differentiable solutions.
* `pullbackEnergy`, `transformedPotential`, `pullbackEnergy_contDiffOn`,
  `pullbackEnergy_reference_state`, `effectivePotential_pullback_eq`,
  `transformed_first_integral_iff`, `pullback_turning_point_transfer`: weighted pullback stored
  energy `\mathscr{U}(\varepsilon) = \mathscr{V}(R(\varepsilon)) / (R'(\varepsilon))^2`,
  preservation of the linearized modulus, first-integral equivalence, and turning-point transfer.
* `quarticPotential`, `quarticSign`, `quarticDelta`, `quarticDecayRate`, `quarticProfile`,
  `quarticAmplitude`: quartic transformed potential and explicit homoclinic wave profile `r_c(z)`.
* `quarticPotential_reference`, `quarticPotential_quadratic_min`, `quarticPotential_pos_iff`,
  `quartic_speed_window_iff`, `quarticAmplitude_eq`, `quarticProfile_contDiff`,
  `quarticProfile_even_centered`, `quarticProfile_sign`, `quarticProfile_strictAntiOn_abs`,
  `quarticProfile_first_integral`, `quarticProfile_second_order_ode`, `quarticProfile_decay`,
  `quartic_transformedPotential_turning_point`: positivity, wave-speed window, ODE/first-integral
  verification, exponential tail asymptotics, and turning-point conditions for `r_c(z)`.
* `canonicalStrainMap_engineering`, `pullbackEnergy_engineering`, `engineeringProfile`,
  `engineeringProfile_admissible_tensile`, `engineeringProfile_admissible_compressive`,
  `engineering_turning_point`, `engineeringProfile_decay`, `engineering_good_boussinesq_pde`:
  engineering-strain specialization and reduction of the full dynamic stretch equation to a
  generalized good Boussinesq PDE.

## Source correspondence

Corresponds to `1D_SG_Elasticity_v26.tex`, Section 4.3
(lines 1415–1487, `\label{canonical-strain-map-integral}` through
`\label{transformed-polynomial-first-integral}`), Section 4.4 (lines 1488–1588,
`\label{transformed-quartic-potential}` through `\label{finite-strain-wave-speed-window}`),
Section 4.5 (lines 1607–1640), and the engineering-strain case of Section 4.8 (lines 1928–1948).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36198

open Filter Set Topology Asymptotics MeasureTheory

/-! ### Private Calculus Helpers -/

private lemma eventually_differentiableAt_of_contDiffAt {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ) f x₀) : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x := by
  rcases hf.contDiffOn (m := (2 : ℕ)) le_rfl (by simp) with ⟨u, hu, hcd⟩
  rcases mem_nhds_iff.mp hu with ⟨v, hvu, hv_open, hv0⟩
  filter_upwards [hv_open.mem_nhds hv0] with x hx
  exact ((hcd.mono hvu).contDiffAt (hv_open.mem_nhds hx)).differentiableAt (by simp)

private lemma eq_of_deriv_eq_zero_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt g 0 x) : g a = g b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have hdiff : DifferentiableOn ℝ g (Ioo a b) := fun x hx ↦
      (hd x hx).differentiableAt.differentiableWithinAt
    rcases exists_deriv_eq_slope g hlt hcont hdiff with ⟨c, hc, hslope⟩
    rw [(hd c hc).deriv] at hslope
    have hsub : g b - g a = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith

private lemma mul_mem_uIcc_of_mem_Ioo {σ A s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hA : 0 < A)
    (hs : s ∈ Ioo 0 A) : σ * s ∈ uIcc 0 (σ * A) := by
  rcases hσ with rfl | rfl
  · rw [one_mul, one_mul, uIcc_of_le hA.le]; exact ⟨hs.1.le, hs.2.le⟩
  · rw [neg_one_mul, neg_one_mul, uIcc_of_ge (by linarith)]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-! ### Section 4.3: Canonical Strain Transformation and Weighted Pullback Energy -/

/-- Removable-singularity integrand `(\eta^{-1}(s) - 1)^{-1} - s^{-1}` for the canonical strain
transformation, extended smoothly to `s = 0` by `-(\eta^{-1})''(0) / 2`. -/
noncomputable def strainMapIntegrand (S : NormalizedStrain) (s : ℝ) : ℝ :=
  if s = 0 then -(iteratedDeriv 2 S.inv 0 / 2) else (S.inv s - 1)⁻¹ - s⁻¹

lemma strainMapIntegrand_def (S : NormalizedStrain) (s : ℝ) :
    strainMapIntegrand S s =
      if s = 0 then -(iteratedDeriv 2 S.inv 0 / 2) else (S.inv s - 1)⁻¹ - s⁻¹ := by
  rfl

/-- Value of `strainMapIntegrand` at the origin. -/
@[simp]
lemma strainMapIntegrand_zero (S : NormalizedStrain) :
    strainMapIntegrand S 0 = -(iteratedDeriv 2 S.inv 0 / 2) := by
  simp [strainMapIntegrand_def]

/-- Value of `strainMapIntegrand` away from `0`. -/
lemma strainMapIntegrand_of_ne_zero (S : NormalizedStrain) {s : ℝ} (hs : s ≠ 0) :
    strainMapIntegrand S s = (S.inv s - 1)⁻¹ - s⁻¹ := by
  simp [strainMapIntegrand_def, hs]

private lemma mul_mem_range_of_mem_Icc (S : NormalizedStrain) {s t : ℝ}
    (hs : s ∈ S.range) (ht : t ∈ Icc (0 : ℝ) 1) : t * s ∈ S.range := by
  have h := S.ordConnected_range.convex S.zero_mem_range hs (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simpa [smul_eq_mul] using h

private lemma contDiffOn_paramAvg (S : NormalizedStrain) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g S.range) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, g (t * s)) S.range := by
  let f : ℝ → ℝ → ℝ := fun s t ↦ g (t * s)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f.uncurry (S.range ×ˢ uIcc (0 : ℝ) 1) := by
    refine hg.comp (contDiffOn_snd.mul contDiffOn_fst) ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [uIcc_of_le zero_le_one] at ht
    exact mul_mem_range_of_mem_Icc S hs ht
  exact hf.parametric_intervalIntegral S.isOpen_range

private lemma sub_eq_mul_paramAvg_deriv (S : NormalizedStrain) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.range) {s : ℝ} (hs : s ∈ S.range) :
    f s - f 0 = s * ∫ t in (0 : ℝ)..1, deriv f (t * s) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ f (τ * s)) (deriv f (t * s) * s) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hmem : t * s ∈ S.range := mul_mem_range_of_mem_Icc S hs ht
    have hf_at : HasDerivAt f (deriv f (t * s)) (t * s) :=
      ((hf.contDiffAt (S.isOpen_range.mem_nhds hmem)).differentiableAt (by simp)).hasDerivAt
    exact hf_at.comp t (by simpa using (hasDerivAt_id t).mul_const s)
  have hint : IntervalIntegrable (fun t : ℝ ↦ deriv f (t * s) * s) volume 0 1 := by
    have hdf := hf.deriv_of_isOpen S.isOpen_range (m := (⊤ : ℕ∞)) (by simp)
    refine ((hdf.continuousOn.comp (continuousOn_id.mul continuousOn_const) fun t ht ↦ ?_).mul
      continuousOn_const).intervalIntegrable
    rw [uIcc_of_le zero_le_one] at ht
    exact mul_mem_range_of_mem_Icc S hs ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul] at hftc
  rw [← hftc, intervalIntegral.integral_mul_const, mul_comm]

/-- The removable-singularity integrand `strainMapIntegrand S` is `C^\infty` on `S.range`. -/
theorem contDiffOn_strainMapIntegrand (S : NormalizedStrain) :
    ContDiffOn ℝ (⊤ : ℕ∞) (strainMapIntegrand S) S.range := by
  let φ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..1, deriv S.inv (t * s)
  let ψ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..1, deriv φ (t * s)
  have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ S.range :=
    contDiffOn_paramAvg S
      (S.contDiffOn_inv.deriv_of_isOpen S.isOpen_range (m := (⊤ : ℕ∞)) (by simp))
  have hφ_d : ContDiffOn ℝ (⊤ : ℕ∞) (deriv φ) S.range :=
    hφ_cd.deriv_of_isOpen S.isOpen_range (m := (⊤ : ℕ∞)) (by simp)
  have hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ S.range := contDiffOn_paramAvg S hφ_d
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hinv_eq : ∀ s ∈ S.range, S.inv s - 1 = s * φ s := fun s hs ↦ by
    simpa [S.inv_zero] using sub_eq_mul_paramAvg_deriv S S.contDiffOn_inv hs
  have hφ_sub : ∀ s ∈ S.range, φ s - 1 = s * ψ s := fun s hs ↦ by
    simpa [hφ0] using sub_eq_mul_paramAvg_deriv S hφ_cd hs
  have hφ_pos : ∀ s ∈ S.range, 0 < φ s := by
    intro s hs
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · have := S.inv_strictMonoOn hs S.zero_mem_range hlt
      rw [S.inv_zero] at this; nlinarith [hinv_eq s hs]
    · rw [hφ0]; exact zero_lt_one
    · have := S.inv_strictMonoOn S.zero_mem_range hs hgt
      rw [S.inv_zero] at this; nlinarith [hinv_eq s hs]
  have hψ0 : ψ 0 = iteratedDeriv 2 S.inv 0 / 2 := by
    rw [show ψ 0 = deriv φ 0 by simp [ψ]]
    have hev0 : S.inv =ᶠ[𝓝 (0 : ℝ)] fun s ↦ 1 + s * φ s := by
      filter_upwards [S.isOpen_range.mem_nhds S.zero_mem_range] with s hs
      linarith [hinv_eq s hs]
    have hev1 : deriv S.inv =ᶠ[𝓝 (0 : ℝ)] fun s ↦ φ s + s * deriv φ s := by
      filter_upwards [S.isOpen_range.mem_nhds S.zero_mem_range,
        hev0.eventuallyEq_nhds] with s hs hev_s
      rw [hev_s.deriv_eq]
      have hφ_at := ((hφ_cd.contDiffAt (S.isOpen_range.mem_nhds hs)).differentiableAt
        (by simp)).hasDerivAt
      simpa using (((hasDerivAt_id s).fun_mul hφ_at).const_add 1).deriv
    have h2 : iteratedDeriv 2 S.inv 0 = 2 * deriv φ 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev1.deriv_eq]
      have hφ_at := ((hφ_cd.contDiffAt (S.isOpen_range.mem_nhds S.zero_mem_range)).differentiableAt
        (by simp)).hasDerivAt
      have hφ'_at := ((hφ_d.contDiffAt (S.isOpen_range.mem_nhds S.zero_mem_range)).differentiableAt
        (by simp)).hasDerivAt
      simpa [two_mul] using (hφ_at.fun_add ((hasDerivAt_id (0 : ℝ)).fun_mul hφ'_at)).deriv
    linarith
  refine (hψ_cd.neg.div hφ_cd fun s hs ↦ (hφ_pos s hs).ne').congr fun s hs ↦ ?_
  rw [Pi.div_apply]
  by_cases hs0 : s = 0
  · subst hs0; rw [strainMapIntegrand_zero, hψ0, hφ0, div_one]
  · rw [strainMapIntegrand_of_ne_zero S hs0, hinv_eq s hs]
    have hφ_ne : φ s ≠ 0 := (hφ_pos s hs).ne'
    have hsub := hφ_sub s hs
    field_simp [hs0, hφ_ne]; linarith

/-- The canonical strain transformation
`R(\varepsilon) = \varepsilon \exp(\int_0^\varepsilon ((\eta^{-1}(s) - 1)^{-1} - s^{-1})\,ds)`. -/
noncomputable def canonicalStrainMap (S : NormalizedStrain) (ε : ℝ) : ℝ :=
  ε * Real.exp (∫ s in (0 : ℝ)..ε, strainMapIntegrand S s)

lemma canonicalStrainMap_def (S : NormalizedStrain) (ε : ℝ) :
    canonicalStrainMap S ε =
      ε * Real.exp (∫ s in (0 : ℝ)..ε, strainMapIntegrand S s) := by
  rfl

/-- Normalization `R(0) = 0` of the canonical strain transformation. -/
@[simp]
theorem canonicalStrainMap_zero (S : NormalizedStrain) : canonicalStrainMap S 0 = 0 := by
  simp [canonicalStrainMap_def]

private lemma hasDerivAt_strainMapIntegral (S : NormalizedStrain) {ε : ℝ} (hε : ε ∈ S.range) :
    HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, strainMapIntegrand S s)
      (strainMapIntegrand S ε) ε := by
  have hcd := contDiffOn_strainMapIntegrand S
  have hsub := S.ordConnected_range.uIcc_subset S.zero_mem_range hε
  exact intervalIntegral.integral_hasDerivAt_right (hcd.continuousOn.mono hsub).intervalIntegrable
    (hcd.continuousOn.stronglyMeasurableAtFilter S.isOpen_range ε hε)
    (hcd.continuousOn.continuousAt (S.isOpen_range.mem_nhds hε))

private lemma contDiffOn_strainMapIntegral (S : NormalizedStrain) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, strainMapIntegrand S s) S.range := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen S.isOpen_range]
  refine ⟨fun x hx ↦ (hasDerivAt_strainMapIntegral S hx).differentiableAt.differentiableWithinAt,
    (contDiffOn_strainMapIntegrand S).congr fun x hx ↦ (hasDerivAt_strainMapIntegral S hx).deriv⟩

/-- Smoothness (`C^\infty`) of the canonical strain transformation `R` on `S.range`. -/
theorem canonicalStrainMap_contDiffOn (S : NormalizedStrain) :
    ContDiffOn ℝ (⊤ : ℕ∞) (canonicalStrainMap S) S.range := by
  rw [show canonicalStrainMap S =
    fun ε ↦ ε * Real.exp (∫ s in (0 : ℝ)..ε, strainMapIntegrand S s) from
    funext (canonicalStrainMap_def S)]
  exact contDiffOn_id.mul (Real.contDiff_exp.comp_contDiffOn (contDiffOn_strainMapIntegral S))

private lemma hasDerivAt_canonicalStrainMap (S : NormalizedStrain) {ε : ℝ} (hε : ε ∈ S.range) :
    HasDerivAt (canonicalStrainMap S)
      (Real.exp (∫ s in (0 : ℝ)..ε, strainMapIntegrand S s) *
        (1 + ε * strainMapIntegrand S ε)) ε := by
  rw [show canonicalStrainMap S =
    fun x ↦ x * Real.exp (∫ s in (0 : ℝ)..x, strainMapIntegrand S s) from
    funext (canonicalStrainMap_def S)]
  have hmul : HasDerivAt (fun x : ℝ ↦ x * Real.exp (∫ s in (0 : ℝ)..x, strainMapIntegrand S s))
      (1 * Real.exp (∫ s in (0 : ℝ)..ε, strainMapIntegrand S s) +
        ε * (Real.exp (∫ s in (0 : ℝ)..ε, strainMapIntegrand S s) * strainMapIntegrand S ε)) ε :=
    (hasDerivAt_id ε).fun_mul (hasDerivAt_strainMapIntegral S hε).exp
  convert hmul using 1; ring

/-- Canonical strain transformation ODE:
`R'(\varepsilon)(\eta^{-1}(\varepsilon) - 1) = R(\varepsilon)` for all `\varepsilon \in S.range`. -/
theorem canonicalStrainMap_ode (S : NormalizedStrain) :
    ∀ ε ∈ S.range, deriv (canonicalStrainMap S) ε * (S.inv ε - 1) = canonicalStrainMap S ε := by
  intro ε hε
  rw [(hasDerivAt_canonicalStrainMap S hε).deriv, canonicalStrainMap_def]
  by_cases hε0 : ε = 0
  · subst hε0; simp
  · rw [strainMapIntegrand_of_ne_zero S hε0]
    have hinv_ne : S.inv ε - 1 ≠ 0 := fun h ↦
      hε0 (S.inv_strictMonoOn.injOn hε S.zero_mem_range (by rw [S.inv_zero]; linarith))
    field_simp [hε0, hinv_ne]
    ring

/-- Unit slope `R'(0) = 1` of the canonical strain transformation at the reference state. -/
@[simp]
theorem canonicalStrainMap_deriv_zero (S : NormalizedStrain) :
    deriv (canonicalStrainMap S) 0 = 1 := by
  rw [(hasDerivAt_canonicalStrainMap S S.zero_mem_range).deriv]
  simp

/-- Strict positivity `R'(\varepsilon) > 0` for every `\varepsilon \in S.range`. -/
theorem canonicalStrainMap_deriv_pos (S : NormalizedStrain) :
    ∀ ε ∈ S.range, 0 < deriv (canonicalStrainMap S) ε := by
  intro ε hε
  by_cases hε0 : ε = 0
  · subst hε0; rw [canonicalStrainMap_deriv_zero]; exact zero_lt_one
  · have hode := canonicalStrainMap_ode S ε hε
    rw [canonicalStrainMap_def] at hode
    have hexp : 0 < Real.exp (∫ s in (0 : ℝ)..ε, strainMapIntegrand S s) := Real.exp_pos _
    rcases lt_or_gt_of_ne hε0 with hlt | hgt
    · have hinv := S.inv_strictMonoOn hε S.zero_mem_range hlt
      rw [S.inv_zero] at hinv
      nlinarith [mul_neg_of_neg_of_pos hlt hexp]
    · have hinv := S.inv_strictMonoOn S.zero_mem_range hε hgt
      rw [S.inv_zero] at hinv
      nlinarith [mul_pos hgt hexp]

/-- Strict monotonicity of the canonical strain transformation `R` on `S.range`. -/
theorem canonicalStrainMap_strictMonoOn (S : NormalizedStrain) :
    StrictMonoOn (canonicalStrainMap S) S.range :=
  strictMonoOn_of_deriv_pos S.ordConnected_range.convex
    (canonicalStrainMap_contDiffOn S).continuousOn fun ε hε ↦
    canonicalStrainMap_deriv_pos S ε (interior_subset hε)

/-- The canonical strain transformation preserves sign on `S.range`. -/
theorem canonicalStrainMap_sign (S : NormalizedStrain) :
    ∀ ε ∈ S.range,
      (0 < ε → 0 < canonicalStrainMap S ε) ∧ (ε < 0 → canonicalStrainMap S ε < 0) := by
  intro ε _
  rw [canonicalStrainMap_def]
  have hexp : 0 < Real.exp (∫ s in (0 : ℝ)..ε, strainMapIntegrand S s) := Real.exp_pos _
  exact ⟨fun h ↦ mul_pos h hexp, fun h ↦ mul_neg_of_neg_of_pos h hexp⟩

/-- Uniqueness of the normalized differentiable solution of the canonical strain-map ODE on
`S.range`. -/
theorem canonicalStrainMap_eq_of_ode (S : NormalizedStrain) {R : ℝ → ℝ}
    (hR_diff : DifferentiableOn ℝ R S.range) (hR0 : R 0 = 0) (hR'0 : deriv R 0 = 1)
    (hR_ode : ∀ ε ∈ S.range, deriv R ε * (S.inv ε - 1) = R ε) :
    ∀ ε ∈ S.range, R ε = canonicalStrainMap S ε := by
  let R₀ := canonicalStrainMap S
  let g : ℝ → ℝ := fun ε ↦ R ε / R₀ ε
  have hR₀_ne : ∀ ε ∈ S.range, ε ≠ 0 → R₀ ε ≠ 0 := fun ε hε hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((canonicalStrainMap_sign S ε hε).2 hlt).ne
    · exact ((canonicalStrainMap_sign S ε hε).1 hgt).ne'
  have hg_deriv : ∀ ε ∈ S.range, ε ≠ 0 → HasDerivAt g 0 ε := by
    intro ε hε hne
    have hR_at := (hR_diff.differentiableAt (S.isOpen_range.mem_nhds hε)).hasDerivAt
    have hR₀_at := (((canonicalStrainMap_contDiffOn S).contDiffAt
      (S.isOpen_range.mem_nhds hε)).differentiableAt (by simp)).hasDerivAt
    have hinv_ne : S.inv ε - 1 ≠ 0 := fun h ↦
      hne (S.inv_strictMonoOn.injOn hε S.zero_mem_range (by rw [S.inv_zero]; linarith))
    have hnum : deriv R ε * R₀ ε - R ε * deriv R₀ ε = 0 := by
      have hmul : (deriv R ε * R₀ ε - R ε * deriv R₀ ε) * (S.inv ε - 1) = 0 := by
        calc (deriv R ε * R₀ ε - R ε * deriv R₀ ε) * (S.inv ε - 1)
            = (deriv R ε * (S.inv ε - 1)) * R₀ ε - R ε * (deriv R₀ ε * (S.inv ε - 1)) := by ring
          _ = R ε * R₀ ε - R ε * R₀ ε := by rw [hR_ode ε hε, canonicalStrainMap_ode S ε hε]
          _ = 0 := sub_self _
      exact (mul_eq_zero.mp hmul).resolve_right hinv_ne
    simpa [g, R₀, hnum] using hR_at.fun_div hR₀_at (hR₀_ne ε hε hne)
  have hg_tendsto : Tendsto g (𝓝[≠] 0) (𝓝 1) := by
    have hR_hd : HasDerivAt R 1 0 := by
      rw [← hR'0]
      exact (hR_diff.differentiableAt (S.isOpen_range.mem_nhds S.zero_mem_range)).hasDerivAt
    have hR₀_hd : HasDerivAt R₀ 1 0 := by
      simpa using hasDerivAt_canonicalStrainMap S S.zero_mem_range
    have hdiv := (hasDerivAt_iff_tendsto_slope.mp hR_hd).div
      (hasDerivAt_iff_tendsto_slope.mp hR₀_hd) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    simp only [Pi.div_apply, slope, vsub_eq_sub, sub_zero, smul_eq_mul, hR0, R₀,
      canonicalStrainMap_zero]
    field_simp [hx']; rfl
  intro ε hε
  rcases lt_trichotomy ε 0 with hlt | rfl | hgt
  · have hconst : ∀ t ∈ Ioo ε 0, g ε = g t := fun t ht ↦ by
      have hsub : Icc ε t ⊆ S.range := S.ordConnected_range.out hε
        (S.ordConnected_range.out hε S.zero_mem_range ⟨ht.1.le, ht.2.le⟩)
      have hne_Icc : ∀ x ∈ Icc ε t, x ≠ 0 := fun x hx ↦ ne_of_lt (lt_of_le_of_lt hx.2 ht.2)
      exact eq_of_deriv_eq_zero_Icc ht.1.le
        (fun x hx ↦ (hg_deriv x (hsub hx) (hne_Icc x hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hg_deriv x (hsub (Ioo_subset_Icc_self hx)) (hne_Icc x (Ioo_subset_Icc_self hx)))
    have htend2 : Tendsto g (𝓝[<] 0) (𝓝 (g ε)) := tendsto_const_nhds.congr'
      (by filter_upwards [Ioo_mem_nhdsLT hlt] with t ht; exact hconst t ht)
    have hge : g ε = 1 := tendsto_nhds_unique htend2
      (hg_tendsto.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_lt hx))
    exact (div_eq_one_iff_eq (hR₀_ne ε hε hlt.ne)).mp hge
  · rw [hR0, canonicalStrainMap_zero]
  · have hconst : ∀ t ∈ Ioo 0 ε, g t = g ε := fun t ht ↦ by
      have hsub : Icc t ε ⊆ S.range := S.ordConnected_range.out
        (S.ordConnected_range.out S.zero_mem_range hε ⟨ht.1.le, ht.2.le⟩) hε
      have hne_Icc : ∀ x ∈ Icc t ε, x ≠ 0 := fun x hx ↦ ne_of_gt (lt_of_lt_of_le ht.1 hx.1)
      exact eq_of_deriv_eq_zero_Icc ht.2.le
        (fun x hx ↦ (hg_deriv x (hsub hx) (hne_Icc x hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hg_deriv x (hsub (Ioo_subset_Icc_self hx)) (hne_Icc x (Ioo_subset_Icc_self hx)))
    have htend2 : Tendsto g (𝓝[>] 0) (𝓝 (g ε)) := tendsto_const_nhds.congr'
      (by filter_upwards [Ioo_mem_nhdsGT hgt] with t ht; exact (hconst t ht).symm)
    have hge : g ε = 1 := tendsto_nhds_unique htend2
      (hg_tendsto.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx))
    exact (div_eq_one_iff_eq (hR₀_ne ε hε hgt.ne')).mp hge

/-- Weighted pullback lower-order stored energy
`\mathscr{U}(\varepsilon) = \mathscr{V}(R(\varepsilon)) / (R'(\varepsilon))^2`. -/
noncomputable def pullbackEnergy (S : NormalizedStrain) (V : ℝ → ℝ) (ε : ℝ) : ℝ :=
  V (canonicalStrainMap S ε) / (deriv (canonicalStrainMap S) ε) ^ 2

lemma pullbackEnergy_def (S : NormalizedStrain) (V : ℝ → ℝ) (ε : ℝ) :
    pullbackEnergy S V ε = V (canonicalStrainMap S ε) / (deriv (canonicalStrainMap S) ε) ^ 2 := by
  rfl

/-- Transformed effective potential
`\widetilde{Q}_c(r) = \mathscr{V}(r) - \frac{\rho_0 c^2}{2} r^2`. -/
noncomputable def transformedPotential (V : ℝ → ℝ) (ρ₀ c r : ℝ) : ℝ :=
  V r - ρ₀ * c ^ 2 / 2 * r ^ 2

lemma transformedPotential_def (V : ℝ → ℝ) (ρ₀ c r : ℝ) :
    transformedPotential V ρ₀ c r = V r - ρ₀ * c ^ 2 / 2 * r ^ 2 := by
  rfl

/-- If `\mathscr{V}` is `C^\infty` on `R(S.range)`, then the weighted pullback energy
`pullbackEnergy S V` is `C^\infty` on `S.range`. -/
theorem pullbackEnergy_contDiffOn (S : NormalizedStrain) {V : ℝ → ℝ}
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) V (canonicalStrainMap S '' S.range)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pullbackEnergy S V) S.range := by
  rw [show pullbackEnergy S V =
    fun ε ↦ V (canonicalStrainMap S ε) / (deriv (canonicalStrainMap S) ε) ^ 2 from
    funext (pullbackEnergy_def S V)]
  have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun ε ↦ (deriv (canonicalStrainMap S) ε) ^ 2) S.range :=
    ((canonicalStrainMap_contDiffOn S).deriv_of_isOpen S.isOpen_range (m := (⊤ : ℕ∞))
      (by simp)).pow 2
  exact (hV.comp (canonicalStrainMap_contDiffOn S) (mapsTo_image _ _)).div hden fun ε hε ↦
    pow_ne_zero 2 (canonicalStrainMap_deriv_pos S ε hε).ne'

/-- Reference-state preservation under the weighted pullback: if `\mathscr{V}` is `C^2` at `0` with
`\mathscr{V}(0) = \mathscr{V}'(0) = 0`, then `\mathscr{U}(0) = 0`, `\mathscr{U}'(0) = 0`, and
`\mathscr{U}''(0) = \mathscr{V}''(0)`. -/
theorem pullbackEnergy_reference_state (S : NormalizedStrain) {V : ℝ → ℝ}
    (hV : ContDiffAt ℝ (2 : ℕ) V 0) (hV0 : V 0 = 0) (hV'0 : deriv V 0 = 0) :
    pullbackEnergy S V 0 = 0 ∧
    deriv (pullbackEnergy S V) 0 = 0 ∧
    iteratedDeriv 2 (pullbackEnergy S V) 0 = iteratedDeriv 2 V 0 := by
  let R := canonicalStrainMap S
  let f : ℝ → ℝ := fun ε ↦ V (R ε)
  let g : ℝ → ℝ := fun ε ↦ ((deriv R ε) ^ 2)⁻¹
  have hfun : pullbackEnergy S V = fun ε ↦ f ε * g ε := by
    ext ε; rw [pullbackEnergy_def, div_eq_mul_inv]
  have hR_cd : ContDiffAt ℝ (2 : ℕ) R 0 :=
    ((canonicalStrainMap_contDiffOn S).contDiffAt
      (S.isOpen_range.mem_nhds S.zero_mem_range)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hR'_cd : ContDiffAt ℝ (2 : ℕ) (deriv R) 0 :=
    (((canonicalStrainMap_contDiffOn S).deriv_of_isOpen S.isOpen_range (m := (⊤ : ℕ∞))
      (by simp)).contDiffAt (S.isOpen_range.mem_nhds S.zero_mem_range)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hg_cd : ContDiffAt ℝ (2 : ℕ) g 0 := (hR'_cd.pow 2).inv (by simp [R])
  have hf_cd : ContDiffAt ℝ (2 : ℕ) f 0 :=
    (by simpa [R] using hV : ContDiffAt ℝ (2 : ℕ) V (R 0)).comp 0 hR_cd
  have hf0 : f 0 = 0 := by simp [f, R, hV0]
  have hg0 : g 0 = 1 := by simp [g, R]
  have hU0 : pullbackEnergy S V 0 = 0 := by rw [hfun]; dsimp only; rw [hf0, zero_mul]
  have hf_deriv_ev : deriv f =ᶠ[𝓝 (0 : ℝ)] fun ε ↦ deriv V (R ε) * deriv R ε := by
    have hV_nhds := eventually_differentiableAt_of_contDiffAt hV
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ V (R ε) :=
      hR_cd.continuousAt.eventually (by simpa [R] using hV_nhds)
    filter_upwards [h1, S.isOpen_range.mem_nhds S.zero_mem_range] with ε hVdiff hε
    have hRdiff : DifferentiableAt ℝ R ε :=
      ((canonicalStrainMap_contDiffOn S).contDiffAt
        (S.isOpen_range.mem_nhds hε)).differentiableAt (by simp)
    exact (hVdiff.hasDerivAt.comp ε hRdiff.hasDerivAt).deriv
  have hf'0 : deriv f 0 = 0 := by rw [hf_deriv_ev.self_of_nhds]; simp [R, hV'0]
  have hU_deriv_ev : deriv (pullbackEnergy S V) =ᶠ[𝓝 (0 : ℝ)]
      fun ε ↦ deriv f ε * g ε + f ε * deriv g ε := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt hf_cd,
      eventually_differentiableAt_of_contDiffAt hg_cd] with ε hfd hgd
    rw [hfun]
    exact (hfd.hasDerivAt.fun_mul hgd.hasDerivAt).deriv
  have hU'0 : deriv (pullbackEnergy S V) 0 = 0 := by
    rw [hU_deriv_ev.self_of_nhds]; dsimp only; rw [hf'0, hf0, zero_mul, zero_mul, add_zero]
  refine ⟨hU0, hU'0, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hU_deriv_ev.deriv_eq]
  have hf'_diff : DifferentiableAt ℝ (deriv f) 0 :=
    (hf_cd.derivWithin (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)
  have hg'_diff : DifferentiableAt ℝ (deriv g) 0 :=
    (hg_cd.derivWithin (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)
  have hprod := (hf'_diff.hasDerivAt.fun_mul (hg_cd.differentiableAt (by simp)).hasDerivAt).fun_add
    ((hf_cd.differentiableAt (by simp)).hasDerivAt.fun_mul hg'_diff.hasDerivAt)
  rw [hprod.deriv, hf0, hf'0, hg0]
  simp only [mul_one, zero_mul, add_zero]
  rw [hf_deriv_ev.deriv_eq]
  have hV'_diff : DifferentiableAt ℝ (deriv V) 0 :=
    (hV.derivWithin (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)
  have hV'_at : HasDerivAt (deriv V) (deriv (deriv V) (R 0)) (R 0) := by
    simpa [R] using hV'_diff.hasDerivAt
  have hcomp : HasDerivAt (fun ε : ℝ ↦ deriv V (R ε) * deriv R ε)
      (deriv (deriv V) (R 0) * deriv R 0 * deriv R 0 + deriv V (R 0) * deriv (deriv R) 0) 0 := by
    simpa [Function.comp_def] using
      (hV'_at.comp 0 (hR_cd.differentiableAt (by simp)).hasDerivAt).fun_mul
        (hR'_cd.differentiableAt (by simp)).hasDerivAt
  rw [hcomp.deriv]
  simp [R, hV'0, iteratedDeriv_succ]

/-- Pullback identity relating the physical effective potential `Q_c` and the transformed potential
`\widetilde{Q}_c`:
`Q_c(\varepsilon) = \widetilde{Q}_c(R(\varepsilon)) / (R'(\varepsilon))^2` on `S.range`. -/
theorem effectivePotential_pullback_eq (S : NormalizedStrain) (V : ℝ → ℝ) (ρ₀ c : ℝ)
    {ε : ℝ} (hε : ε ∈ S.range) :
    pullbackEnergy S V ε - ρ₀ * c ^ 2 / 2 * (S.inv ε - 1) ^ 2 =
      transformedPotential V ρ₀ c (canonicalStrainMap S ε) /
        (deriv (canonicalStrainMap S) ε) ^ 2 := by
  rw [pullbackEnergy_def, transformedPotential_def]
  have hd : deriv (canonicalStrainMap S) ε ≠ 0 := (canonicalStrainMap_deriv_pos S ε hε).ne'
  have hinv : S.inv ε - 1 = canonicalStrainMap S ε / deriv (canonicalStrainMap S) ε :=
    eq_div_of_mul_eq hd (by rw [mul_comm, canonicalStrainMap_ode S ε hε])
  rw [hinv]
  field_simp [hd]

/-- Equivalence of the physical and transformed traveling-wave first integrals along any
differentiable strain profile `\varepsilon` taking values in `S.range`. -/
theorem transformed_first_integral_iff (S : NormalizedStrain) (V : ℝ → ℝ) (ρ₀ c κ : ℝ)
    {ε : ℝ → ℝ} {z : ℝ} (hε_diff : DifferentiableAt ℝ ε z) (hε_mem : ε z ∈ S.range) :
    κ / 2 * (deriv (fun x ↦ canonicalStrainMap S (ε x)) z) ^ 2 =
      transformedPotential V ρ₀ c (canonicalStrainMap S (ε z)) ↔
    κ / 2 * (deriv ε z) ^ 2 =
      pullbackEnergy S V (ε z) - ρ₀ * c ^ 2 / 2 * (S.inv (ε z) - 1) ^ 2 := by
  have hR_diff : DifferentiableAt ℝ (canonicalStrainMap S) (ε z) :=
    ((canonicalStrainMap_contDiffOn S).contDiffAt
      (S.isOpen_range.mem_nhds hε_mem)).differentiableAt (by simp)
  have hchain : deriv (fun x ↦ canonicalStrainMap S (ε x)) z =
      deriv (canonicalStrainMap S) (ε z) * deriv ε z :=
    (hR_diff.hasDerivAt.comp z hε_diff.hasDerivAt).deriv
  have hd2 : (deriv (canonicalStrainMap S) (ε z)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (canonicalStrainMap_deriv_pos S (ε z) hε_mem).ne'
  rw [hchain, effectivePotential_pullback_eq S V ρ₀ c hε_mem, eq_div_iff hd2]
  have hrew : κ / 2 * (deriv (canonicalStrainMap S) (ε z) * deriv ε z) ^ 2 =
      κ / 2 * (deriv ε z) ^ 2 * (deriv (canonicalStrainMap S) (ε z)) ^ 2 := by ring
  rw [hrew]

/-- Transfer of simple turning-point conditions from the transformed potential `\widetilde{Q}_c`
to the physical effective potential `Q_c` associated with the weighted pullback energy. -/
theorem pullback_turning_point_transfer (S : NormalizedStrain) (V : ℝ → ℝ)
    {ρ₀ c σ Rstar : ℝ} (hσ : σ = 1 ∨ σ = -1) (hRstar : 0 < Rstar)
    (hseg : uIcc 0 (σ * Rstar) ⊆ canonicalStrainMap S '' S.range)
    (hpos : ∀ r ∈ Ioo 0 Rstar, 0 < transformedPotential V ρ₀ c (σ * r))
    (hzero : transformedPotential V ρ₀ c (σ * Rstar) = 0)
    (hneg : deriv (fun r ↦ transformedPotential V ρ₀ c (σ * r)) Rstar < 0) :
    ∃! A : ℝ, 0 < A ∧ uIcc 0 (σ * A) ⊆ S.range ∧
      canonicalStrainMap S (σ * A) = σ * Rstar ∧
      (∀ s ∈ Ioo 0 A, 0 < pullbackEnergy S V (σ * s) -
        ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2) ∧
      pullbackEnergy S V (σ * A) - ρ₀ * c ^ 2 / 2 * (S.inv (σ * A) - 1) ^ 2 = 0 ∧
      deriv (fun s ↦ pullbackEnergy S V (σ * s) -
        ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2) A < 0 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rcases hseg right_mem_uIcc with ⟨ε₀, hε₀_mem, hε₀_eq⟩
  let A : ℝ := σ * ε₀
  have hσA : σ * A = ε₀ := by simp [A, ← mul_assoc, hσ2]
  have hσA_mem : σ * A ∈ S.range := hσA ▸ hε₀_mem
  have hRA : canonicalStrainMap S (σ * A) = σ * Rstar := by rw [hσA, hε₀_eq]
  have hA_pos : 0 < A := by
    by_contra hle
    push Not at hle
    rcases hσ with rfl | rfl
    · have hA_eq : A = ε₀ := one_mul ε₀
      rw [hA_eq] at hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · linarith [(canonicalStrainMap_sign S ε₀ hε₀_mem).2 hlt, hε₀_eq]
      · rw [canonicalStrainMap_zero, one_mul] at hε₀_eq; linarith
    · have hε₀_ge : 0 ≤ ε₀ := by dsimp [A] at hle; linarith
      rcases lt_or_eq_of_le hε₀_ge with hgt | h0
      · linarith [(canonicalStrainMap_sign S ε₀ hε₀_mem).1 hgt, hε₀_eq]
      · rw [← h0, canonicalStrainMap_zero] at hε₀_eq; linarith
  have hsegA : uIcc 0 (σ * A) ⊆ S.range :=
    S.ordConnected_range.uIcc_subset S.zero_mem_range hσA_mem
  have hq_pos : ∀ s ∈ Ioo 0 A, 0 < pullbackEnergy S V (σ * s) -
      ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2 := by
    intro s hs
    have hσs_mem : σ * s ∈ S.range := hsegA (mul_mem_uIcc_of_mem_Ioo hσ hA_pos hs)
    rw [effectivePotential_pullback_eq S V ρ₀ c hσs_mem]
    have hr_mem : σ * canonicalStrainMap S (σ * s) ∈ Ioo 0 Rstar := by
      rcases hσ with rfl | rfl
      · have hs_mem : s ∈ S.range := by simpa using hσs_mem
        have hA_mem : A ∈ S.range := by simpa using hσA_mem
        have h1 := canonicalStrainMap_strictMonoOn S S.zero_mem_range hs_mem hs.1
        have h2 := canonicalStrainMap_strictMonoOn S hs_mem hA_mem hs.2
        rw [canonicalStrainMap_zero] at h1
        rw [one_mul, one_mul] at hRA ⊢
        rw [hRA] at h2
        exact ⟨h1, h2⟩
      · have h1 := canonicalStrainMap_strictMonoOn S hσs_mem S.zero_mem_range
          (by simp; linarith [hs.1])
        have h2 := canonicalStrainMap_strictMonoOn S hσA_mem hσs_mem
          (by simp; linarith [hs.2])
        rw [canonicalStrainMap_zero] at h1
        rw [hRA] at h2
        simp only [neg_one_mul, mem_Ioo] at h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩
    rw [show canonicalStrainMap S (σ * s) = σ * (σ * canonicalStrainMap S (σ * s)) by
      rw [← mul_assoc, hσ2, one_mul]]
    exact div_pos (hpos _ hr_mem) (sq_pos_of_pos (canonicalStrainMap_deriv_pos S _ hσs_mem))
  have hq_zero : pullbackEnergy S V (σ * A) -
      ρ₀ * c ^ 2 / 2 * (S.inv (σ * A) - 1) ^ 2 = 0 := by
    rw [effectivePotential_pullback_eq S V ρ₀ c hσA_mem, hRA, hzero, zero_div]
  have hq_deriv_neg : deriv (fun s ↦ pullbackEnergy S V (σ * s) -
      ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2) A < 0 := by
    let g : ℝ → ℝ := fun r ↦ transformedPotential V ρ₀ c (σ * r)
    have hg_diff : DifferentiableAt ℝ g Rstar := by
      by_contra hnd; linarith [deriv_zero_of_not_differentiableAt hnd]
    let num : ℝ → ℝ := fun s ↦ g (σ * canonicalStrainMap S (σ * s))
    let den : ℝ → ℝ := fun s ↦ (deriv (canonicalStrainMap S) (σ * s)) ^ 2
    have hev : (fun s ↦ pullbackEnergy S V (σ * s) -
        ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2) =ᶠ[𝓝 A] fun s ↦ num s / den s := by
      have hnhds : ∀ᶠ s in 𝓝 A, σ * s ∈ S.range :=
        ((continuous_const.mul continuous_id).continuousAt).eventually
          (S.isOpen_range.mem_nhds hσA_mem)
      filter_upwards [hnhds] with s hs
      rw [effectivePotential_pullback_eq S V ρ₀ c hs]
      simp only [num, den, g, ← mul_assoc, hσ2, one_mul]
    rw [hev.deriv_eq]
    have hR_at := (((canonicalStrainMap_contDiffOn S).contDiffAt
      (S.isOpen_range.mem_nhds hσA_mem)).differentiableAt (by simp)).hasDerivAt
    have hmul_at : HasDerivAt (fun s : ℝ ↦ σ * s) σ A := by
      simpa using (hasDerivAt_id A).const_mul σ
    have hinner_val : σ * canonicalStrainMap S (σ * A) = Rstar := by
      rw [hRA, ← mul_assoc, hσ2, one_mul]
    have hinner : HasDerivAt (fun s : ℝ ↦ σ * canonicalStrainMap S (σ * s))
        (σ * (deriv (canonicalStrainMap S) (σ * A) * σ)) A := by
      simpa [Function.comp_def] using (hR_at.comp A hmul_at).const_mul σ
    have hnum_at : HasDerivAt num
        (deriv g Rstar * (σ * (deriv (canonicalStrainMap S) (σ * A) * σ))) A := by
      have hg_at : HasDerivAt g (deriv g Rstar) (σ * canonicalStrainMap S (σ * A)) := by
        rw [hinner_val]; exact hg_diff.hasDerivAt
      simpa [num, Function.comp_def] using hg_at.comp A hinner
    have hR'_diff : DifferentiableAt ℝ (deriv (canonicalStrainMap S)) (σ * A) :=
      (((canonicalStrainMap_contDiffOn S).deriv_of_isOpen S.isOpen_range (m := (⊤ : ℕ∞))
        (by simp)).contDiffAt (S.isOpen_range.mem_nhds hσA_mem)).differentiableAt (by simp)
    have hden_at : HasDerivAt den (deriv den A) A :=
      ((hR'_diff.hasDerivAt.comp A hmul_at).fun_pow 2).differentiableAt.hasDerivAt
    have hd_pos : 0 < deriv (canonicalStrainMap S) (σ * A) :=
      canonicalStrainMap_deriv_pos S (σ * A) hσA_mem
    have hnum0 : num A = 0 := by simp [num, hinner_val, g, hzero]
    rw [(hnum_at.fun_div hden_at (sq_pos_of_pos hd_pos).ne').deriv, hnum0, zero_mul, sub_zero]
    have hsimp : deriv g Rstar * (σ * (deriv (canonicalStrainMap S) (σ * A) * σ)) * den A /
        (den A) ^ 2 = deriv g Rstar / deriv (canonicalStrainMap S) (σ * A) := by
      have hσσ : σ * (deriv (canonicalStrainMap S) (σ * A) * σ) =
          deriv (canonicalStrainMap S) (σ * A) := by
        calc σ * (deriv (canonicalStrainMap S) (σ * A) * σ)
            = (σ * σ) * deriv (canonicalStrainMap S) (σ * A) := by ring
          _ = deriv (canonicalStrainMap S) (σ * A) := by rw [hσ2, one_mul]
      rw [hσσ]; simp only [den]; field_simp [hd_pos.ne']
    rw [hsimp]
    exact div_neg_of_neg_of_pos hneg hd_pos
  refine ⟨A, ⟨hA_pos, hsegA, hRA, hq_pos, hq_zero, hq_deriv_neg⟩, ?_⟩
  rintro A' ⟨_, hsegA', hRA', _, _, _⟩
  have heq : σ * A' = σ * A :=
    (canonicalStrainMap_strictMonoOn S).injOn (hsegA' right_mem_uIcc) hσA_mem (hRA'.trans hRA.symm)
  calc A' = σ * (σ * A') := by rw [← mul_assoc, hσ2, one_mul]
    _ = σ * (σ * A) := by rw [heq]
    _ = A := by rw [← mul_assoc, hσ2, one_mul]

/-! ### Section 4.4: Quartic Potential and Its Explicit Homoclinic Profile -/

/-- Quartic transformed potential
`\mathscr{V}(r) = \frac{\mu}{2} r^2 - \frac{a}{3} r^3 + \frac{b}{4} r^4`. -/
noncomputable def quarticPotential (μ a b r : ℝ) : ℝ :=
  μ / 2 * r ^ 2 - a / 3 * r ^ 3 + b / 4 * r ^ 4

lemma quarticPotential_def (μ a b r : ℝ) :
    quarticPotential μ a b r = μ / 2 * r ^ 2 - a / 3 * r ^ 3 + b / 4 * r ^ 4 := by
  rfl

/-- Sign factor `\sigma = \mathrm{sgn}(a) \in \{-1, 1\}` for the quartic homoclinic profile,
taking `1` for `a > 0` and `-1` otherwise. -/
noncomputable def quarticSign (a : ℝ) : ℝ :=
  if 0 < a then 1 else -1

lemma quarticSign_def (a : ℝ) : quarticSign a = if 0 < a then 1 else -1 := by
  rfl

/-- `quarticSign a` lies in `{-1, 1}`. -/
lemma quarticSign_eq_one_or_neg_one (a : ℝ) : quarticSign a = 1 ∨ quarticSign a = -1 := by
  rw [quarticSign_def]; split_ifs <;> simp

/-- `quarticSign a = 1` whenever `a > 0`. -/
lemma quarticSign_of_pos {a : ℝ} (ha : 0 < a) : quarticSign a = 1 := by
  simp [quarticSign_def, ha]

/-- `quarticSign a = -1` whenever `a < 0`. -/
lemma quarticSign_of_neg {a : ℝ} (ha : a < 0) : quarticSign a = -1 := by
  simp [quarticSign_def, not_lt.mpr ha.le]

/-- `(quarticSign a) ^ 2 = 1`. -/
@[simp]
lemma quarticSign_sq (a : ℝ) : (quarticSign a) ^ 2 = 1 := by
  rcases quarticSign_eq_one_or_neg_one a with h | h <;> rw [h] <;> norm_num

/-- `quarticSign a * quarticSign a = 1`. -/
@[simp]
lemma quarticSign_mul_self (a : ℝ) : quarticSign a * quarticSign a = 1 := by
  rw [← sq, quarticSign_sq]

/-- `|quarticSign a| = 1`. -/
@[simp]
lemma abs_quarticSign (a : ℝ) : |quarticSign a| = 1 := by
  rcases quarticSign_eq_one_or_neg_one a with h | h <;> rw [h] <;> norm_num

/-- `quarticSign a * a = |a|` for every real number `a`. -/
lemma quarticSign_mul_eq_abs (a : ℝ) : quarticSign a * a = |a| := by
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [quarticSign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [quarticSign_of_pos hgt, abs_of_pos hgt, one_mul]

/-- `quarticSign a * |a| = a` for every real number `a`. -/
lemma quarticSign_mul_abs (a : ℝ) : quarticSign a * |a| = a := by
  rw [← quarticSign_mul_eq_abs, ← mul_assoc, quarticSign_mul_self, one_mul]

/-- Discriminant parameter `\delta_c = \sqrt{4 a^2 / 9 - 2 b \mu_c}` for the quartic profile. -/
noncomputable def quarticDelta (a b μc : ℝ) : ℝ :=
  Real.sqrt (4 * a ^ 2 / 9 - 2 * b * μc)

lemma quarticDelta_def (a b μc : ℝ) :
    quarticDelta a b μc = Real.sqrt (4 * a ^ 2 / 9 - 2 * b * μc) := by
  rfl

/-- Spatial exponential decay rate `\lambda_{\eta,c} = \sqrt{\mu_c / \kappa}` of the quartic
homoclinic profile. -/
noncomputable def quarticDecayRate (μc κ : ℝ) : ℝ :=
  Real.sqrt (μc / κ)

lemma quarticDecayRate_def (μc κ : ℝ) : quarticDecayRate μc κ = Real.sqrt (μc / κ) := by
  rfl

/-- Explicit homoclinic solitary-wave profile `r_c(z)` for the quartic transformed potential. -/
noncomputable def quarticProfile (μc a b κ z₀ z : ℝ) : ℝ :=
  quarticSign a *
    (2 * μc /
      (2 * |a| / 3 + quarticDelta a b μc * Real.cosh (quarticDecayRate μc κ * (z - z₀))))

lemma quarticProfile_def (μc a b κ z₀ z : ℝ) :
    quarticProfile μc a b κ z₀ z =
      quarticSign a *
        (2 * μc /
          (2 * |a| / 3 + quarticDelta a b μc * Real.cosh (quarticDecayRate μc κ * (z - z₀)))) := by
  rfl

/-- Peak amplitude `\widehat{r}_*(c) = 2 \mu_c / (2 |a| / 3 + \delta_c)` of the quartic profile. -/
noncomputable def quarticAmplitude (μc a b : ℝ) : ℝ :=
  2 * μc / (2 * |a| / 3 + quarticDelta a b μc)

lemma quarticAmplitude_def (μc a b : ℝ) :
    quarticAmplitude μc a b = 2 * μc / (2 * |a| / 3 + quarticDelta a b μc) := by
  rfl

/-- Reference-state properties and `C^\infty` regularity of the quartic potential `\mathscr{V}`. -/
theorem quarticPotential_reference (μ a b : ℝ) :
    quarticPotential μ a b 0 = 0 ∧
    deriv (quarticPotential μ a b) 0 = 0 ∧
    iteratedDeriv 2 (quarticPotential μ a b) 0 = μ ∧
    ContDiff ℝ (⊤ : ℕ∞) (quarticPotential μ a b) := by
  have hfun : quarticPotential μ a b = fun r ↦ μ / 2 * r ^ 2 - a / 3 * r ^ 3 + b / 4 * r ^ 4 :=
    funext (quarticPotential_def μ a b)
  have hd1 : ∀ r : ℝ,
      HasDerivAt (quarticPotential μ a b) (μ * r - a * r ^ 2 + b * r ^ 3) r := fun r ↦ by
    rw [hfun]
    have h := (((hasDerivAt_pow 2 r).const_mul (μ / 2)).fun_sub
      ((hasDerivAt_pow 3 r).const_mul (a / 3))).fun_add ((hasDerivAt_pow 4 r).const_mul (b / 4))
    convert h using 1; ring
  have hd1_eq : deriv (quarticPotential μ a b) = fun r ↦ μ * r - a * r ^ 2 + b * r ^ 3 :=
    funext fun r ↦ (hd1 r).deriv
  have hd2 : HasDerivAt (deriv (quarticPotential μ a b)) μ 0 := by
    rw [hd1_eq]
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul μ).fun_sub
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul a)).fun_add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul b)
    simpa [id] using h
  refine ⟨by simp [quarticPotential_def], by simp [hd1_eq], ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd2.deriv
  · rw [hfun]
    exact ((contDiff_const.mul (contDiff_id.pow 2)).sub
      (contDiff_const.mul (contDiff_id.pow 3))).add (contDiff_const.mul (contDiff_id.pow 4))

/-- Completing-the-square minimum identity for the quadratic factor of `quarticPotential`. -/
theorem quarticPotential_quadratic_min {μ a b : ℝ} (hb : 0 < b) :
    (∀ r : ℝ, μ / 2 - a ^ 2 / (9 * b) ≤ μ / 2 - a / 3 * r + b / 4 * r ^ 2) ∧
    μ / 2 - a / 3 * (2 * a / (3 * b)) + b / 4 * (2 * a / (3 * b)) ^ 2 =
      μ / 2 - a ^ 2 / (9 * b) := by
  have hsq : ∀ r : ℝ,
      μ / 2 - a / 3 * r + b / 4 * r ^ 2 =
        (μ / 2 - a ^ 2 / (9 * b)) + b / 4 * (r - 2 * a / (3 * b)) ^ 2 := fun r ↦ by
    field_simp [hb.ne']; ring
  refine ⟨fun r ↦ ?_, by rw [hsq]; ring⟩
  rw [hsq r]; linarith [show 0 ≤ b / 4 * (r - 2 * a / (3 * b)) ^ 2 by positivity]

/-- Strict positivity of the quartic potential `\mathscr{V}` away from `0` is equivalent to
`2 a^2 < 9 b \mu` whenever `b > 0` and `a \neq 0`. -/
theorem quarticPotential_pos_iff {μ a b : ℝ} (hb : 0 < b) (ha : a ≠ 0) :
    (∀ r : ℝ, r ≠ 0 → 0 < quarticPotential μ a b r) ↔ 2 * a ^ 2 < 9 * b * μ := by
  have hfac : ∀ r : ℝ, quarticPotential μ a b r = r ^ 2 * (μ / 2 - a / 3 * r + b / 4 * r ^ 2) :=
    fun r ↦ by rw [quarticPotential_def]; ring
  have hmin := quarticPotential_quadratic_min (μ := μ) (a := a) hb
  have h9b : (0 : ℝ) < 9 * b := by positivity
  constructor
  · intro hpos
    set r₀ := 2 * a / (3 * b)
    have hr₀ : r₀ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero ha) (mul_ne_zero (by norm_num) hb.ne')
    have hval := hpos r₀ hr₀
    rw [hfac r₀, hmin.2] at hval
    have hdiv : a ^ 2 / (9 * b) < μ / 2 := by
      linarith [pos_of_mul_pos_right hval (sq_nonneg r₀)]
    rw [div_lt_iff₀ h9b] at hdiv; linarith
  · intro hlt r hr
    rw [hfac r]
    have hq : 0 < μ / 2 - a ^ 2 / (9 * b) := by rw [sub_pos, div_lt_iff₀ h9b]; linarith
    exact mul_pos (sq_pos_of_ne_zero hr) (lt_of_lt_of_le hq (hmin.1 r))

/-- Wave-speed window equivalence: for `b > 0`, `\rho_0 > 0`, and `2 a^2 < 9 b \mu`, positivity of
`\mu_c = \mu - \rho_0 c^2` and of the discriminant `4 a^2 / 9 - 2 b \mu_c` holds if and only if
`\sqrt{(\mu - 2 a^2 / (9 b)) / \rho_0} < |c| < \sqrt{\mu / \rho_0}`. -/
theorem quartic_speed_window_iff {μ a b ρ₀ c : ℝ}
    (hb : 0 < b) (hρ : 0 < ρ₀) (hpos : 2 * a ^ 2 < 9 * b * μ) :
    0 < μ - ρ₀ * c ^ 2 ∧ 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2) ↔
      Real.sqrt ((μ - 2 * a ^ 2 / (9 * b)) / ρ₀) < |c| ∧ |c| < Real.sqrt (μ / ρ₀) := by
  have h9b : (0 : ℝ) < 9 * b := by positivity
  have h2b : (0 : ℝ) < 2 * b := by positivity
  have hlow_pos : 0 < (μ - 2 * a ^ 2 / (9 * b)) / ρ₀ :=
    div_pos (by rw [sub_pos, div_lt_iff₀ h9b]; linarith) hρ
  have h1 : 0 < μ - ρ₀ * c ^ 2 ↔ |c| < Real.sqrt (μ / ρ₀) := by
    rw [Real.lt_sqrt (abs_nonneg c), sq_abs, lt_div_iff₀' hρ]
    constructor <;> intro h <;> linarith
  have h2 : 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2) ↔
      Real.sqrt ((μ - 2 * a ^ 2 / (9 * b)) / ρ₀) < |c| := by
    have hsqrt_iff : Real.sqrt ((μ - 2 * a ^ 2 / (9 * b)) / ρ₀) < |c| ↔
        (μ - 2 * a ^ 2 / (9 * b)) / ρ₀ < c ^ 2 := by
      constructor
      · intro h
        have hsq := (Real.sqrt_lt' (lt_trans (Real.sqrt_pos.mpr hlow_pos) h)).mp h
        rwa [sq_abs] at hsq
      · intro h
        have hc2 : 0 < c ^ 2 := lt_trans hlow_pos h
        have hc_pos : 0 < |c| := abs_pos.mpr fun h0 ↦ by
          rw [h0, zero_pow two_ne_zero] at hc2; exact lt_irrefl 0 hc2
        rw [Real.sqrt_lt' hc_pos, sq_abs]; exact h
    rw [hsqrt_iff, div_lt_iff₀' hρ]
    have heq : 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2) =
        2 * b * (ρ₀ * c ^ 2 - (μ - 2 * a ^ 2 / (9 * b))) := by
      field_simp [hb.ne']; ring
    rw [heq, mul_pos_iff_of_pos_left h2b, sub_pos]
  exact ⟨fun ⟨ha, hb'⟩ ↦ ⟨h2.mp hb', h1.mp ha⟩, fun ⟨ha, hb'⟩ ↦ ⟨h1.mpr hb', h2.mpr ha⟩⟩

private lemma quarticDenom_pos {a b μc κ z₀ : ℝ}
    (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) (z : ℝ) :
    0 < 2 * |a| / 3 + quarticDelta a b μc * Real.cosh (quarticDecayRate μc κ * (z - z₀)) := by
  have hδ : 0 < quarticDelta a b μc := Real.sqrt_pos.mpr hΔ
  nlinarith [Real.one_le_cosh (quarticDecayRate μc κ * (z - z₀)),
    show (0 : ℝ) ≤ 2 * |a| / 3 by positivity]

/-- Peak amplitude identities and strict global maximality of `|r_c(z)|` at `z = z_0`. -/
theorem quarticAmplitude_eq {μc a b κ z₀ : ℝ}
    (hμc : 0 < μc) (hb : 0 < b) (hκ : 0 < κ) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    |quarticProfile μc a b κ z₀ z₀| = quarticAmplitude μc a b ∧
    quarticAmplitude μc a b = (2 * |a| / 3 - quarticDelta a b μc) / b ∧
    0 < quarticAmplitude μc a b ∧
    (∀ z : ℝ, |quarticProfile μc a b κ z₀ z| ≤ quarticAmplitude μc a b) ∧
    (∀ z : ℝ, z ≠ z₀ → |quarticProfile μc a b κ z₀ z| < quarticAmplitude μc a b) := by
  have hδ_pos : 0 < quarticDelta a b μc := Real.sqrt_pos.mpr hΔ
  have hδ_sq : (quarticDelta a b μc) ^ 2 = 4 * a ^ 2 / 9 - 2 * b * μc := Real.sq_sqrt hΔ.le
  have hden0 : 0 < 2 * |a| / 3 + quarticDelta a b μc := by
    linarith [show (0 : ℝ) ≤ 2 * |a| / 3 by positivity]
  have hamp_alt : quarticAmplitude μc a b = (2 * |a| / 3 - quarticDelta a b μc) / b := by
    rw [quarticAmplitude_def, div_eq_div_iff hden0.ne' hb.ne']
    nlinarith [hδ_sq, sq_abs a]
  have habs_prof : ∀ z : ℝ, |quarticProfile μc a b κ z₀ z| =
      2 * μc /
        (2 * |a| / 3 + quarticDelta a b μc * Real.cosh (quarticDecayRate μc κ * (z - z₀))) := by
    intro z
    rw [quarticProfile_def, abs_mul, abs_quarticSign, one_mul,
      abs_of_pos (div_pos (by linarith) (quarticDenom_pos hΔ z))]
  refine ⟨by rw [habs_prof z₀, quarticAmplitude_def]; simp, hamp_alt,
    div_pos (by linarith) hden0, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · rw [habs_prof z, quarticAmplitude_def]
    exact div_le_div_of_nonneg_left (by linarith) hden0
      (by nlinarith [Real.one_le_cosh (quarticDecayRate μc κ * (z - z₀))])
  · rw [habs_prof z, quarticAmplitude_def]
    have hlam : 0 < quarticDecayRate μc κ := Real.sqrt_pos.mpr (div_pos hμc hκ)
    have hcosh : 1 < Real.cosh (quarticDecayRate μc κ * (z - z₀)) := by
      rw [← Real.cosh_abs, ← Real.cosh_zero]
      exact Real.cosh_strictMonoOn le_rfl (abs_nonneg _)
        (abs_pos.mpr (mul_ne_zero hlam.ne' (sub_ne_zero.mpr hz)))
    exact div_lt_div_of_pos_left (by linarith) hden0 (by nlinarith)

/-- Smoothness (`C^\infty`) of the explicit quartic homoclinic profile `r_c`. -/
theorem quarticProfile_contDiff {μc a b κ z₀ : ℝ}
    (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    ContDiff ℝ (⊤ : ℕ∞) (quarticProfile μc a b κ z₀) := by
  have hfun : quarticProfile μc a b κ z₀ = fun z ↦
      quarticSign a *
        (2 * μc /
          (2 * |a| / 3 + quarticDelta a b μc * Real.cosh (quarticDecayRate μc κ * (z - z₀)))) :=
    funext (quarticProfile_def μc a b κ z₀)
  rw [hfun]
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦
      2 * |a| / 3 + quarticDelta a b μc * Real.cosh (quarticDecayRate μc κ * (z - z₀))) :=
    contDiff_const.add (contDiff_const.mul
      (Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  exact contDiff_const.mul (contDiff_const.div hden fun z ↦ (quarticDenom_pos hΔ z).ne')

/-- The centered quartic homoclinic profile (`z_0 = 0`) is even. -/
theorem quarticProfile_even_centered (μc a b κ z : ℝ) :
    quarticProfile μc a b κ 0 (-z) = quarticProfile μc a b κ 0 z := by
  simp only [quarticProfile_def, sub_zero, mul_neg, Real.cosh_neg]

/-- Sign of the quartic homoclinic profile matches the sign of `a`: positive for `a > 0`
(tensile) and negative for `a < 0` (compressive). -/
theorem quarticProfile_sign {μc a b κ z₀ : ℝ}
    (hμc : 0 < μc) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    (0 < a → ∀ z : ℝ, 0 < quarticProfile μc a b κ z₀ z) ∧
    (a < 0 → ∀ z : ℝ, quarticProfile μc a b κ z₀ z < 0) := by
  refine ⟨fun ha z ↦ ?_, fun ha z ↦ ?_⟩
  · rw [quarticProfile_def, quarticSign_of_pos ha, one_mul]
    exact div_pos (by linarith) (quarticDenom_pos hΔ z)
  · rw [quarticProfile_def, quarticSign_of_neg ha, neg_one_mul, neg_lt_zero]
    exact div_pos (by linarith) (quarticDenom_pos hΔ z)

/-- The magnitude `|r_c(z)|` of the quartic homoclinic profile decreases strictly on
`[z_0, \infty)`. -/
theorem quarticProfile_strictAntiOn_abs {μc a b κ z₀ : ℝ}
    (hμc : 0 < μc) (hκ : 0 < κ) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    StrictAntiOn (fun z : ℝ ↦ |quarticProfile μc a b κ z₀ z|) (Ici z₀) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have hlam : 0 < quarticDecayRate μc κ := Real.sqrt_pos.mpr (div_pos hμc hκ)
  have hδ : 0 < quarticDelta a b μc := Real.sqrt_pos.mpr hΔ
  have hcosh_lt := Real.cosh_strictMonoOn (mul_nonneg hlam.le (sub_nonneg.mpr hz₁))
    (mul_nonneg hlam.le (sub_nonneg.mpr hz₂))
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hlt z₀) hlam)
  simp only [quarticProfile_def, abs_mul, abs_quarticSign, one_mul,
    abs_of_pos (div_pos (by linarith : 0 < 2 * μc) (quarticDenom_pos hΔ _))]
  exact div_lt_div_of_pos_left (by linarith) (quarticDenom_pos hΔ z₁) (by nlinarith)

private lemma hasDerivAt_quarticProfile {μc a b κ z₀ : ℝ}
    (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) (z : ℝ) :
    HasDerivAt (quarticProfile μc a b κ z₀)
      (-(quarticSign a * (2 * μc * quarticDelta a b μc * quarticDecayRate μc κ *
        Real.sinh (quarticDecayRate μc κ * (z - z₀))) /
        (2 * |a| / 3 +
          quarticDelta a b μc * Real.cosh (quarticDecayRate μc κ * (z - z₀))) ^ 2)) z := by
  have hfun : quarticProfile μc a b κ z₀ = fun x ↦
      quarticSign a * (2 * μc) *
        (2 * |a| / 3 + quarticDelta a b μc * Real.cosh (quarticDecayRate μc κ * (x - z₀)))⁻¹ := by
    ext x; rw [quarticProfile_def]; ring
  rw [hfun]
  have harg : HasDerivAt (fun x : ℝ ↦ quarticDecayRate μc κ * (x - z₀))
      (quarticDecayRate μc κ) z := by
    simpa using ((hasDerivAt_id z).sub_const z₀).const_mul (quarticDecayRate μc κ)
  have hden : HasDerivAt (fun x : ℝ ↦
      2 * |a| / 3 + quarticDelta a b μc * Real.cosh (quarticDecayRate μc κ * (x - z₀)))
      (quarticDelta a b μc * (Real.sinh (quarticDecayRate μc κ * (z - z₀)) *
        quarticDecayRate μc κ)) z := by
    simpa [Function.comp_def] using
      (((Real.hasDerivAt_cosh _).comp z harg).const_mul (quarticDelta a b μc)).const_add
        (2 * |a| / 3)
  convert (hden.inv (quarticDenom_pos hΔ z).ne').const_mul (quarticSign a * (2 * μc)) using 1; ring

/-- The explicit quartic profile satisfies the transformed traveling-wave first integral
`\frac{\kappa}{2} (r_c')^2 = \widetilde{Q}_c(r_c)`. -/
theorem quarticProfile_first_integral {μ a b ρ₀ c κ z₀ : ℝ}
    (hμc : 0 < μ - ρ₀ * c ^ 2) (hκ : 0 < κ) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2))
    (z : ℝ) :
    κ / 2 * (deriv (quarticProfile (μ - ρ₀ * c ^ 2) a b κ z₀) z) ^ 2 =
      transformedPotential (quarticPotential μ a b) ρ₀ c
        (quarticProfile (μ - ρ₀ * c ^ 2) a b κ z₀ z) := by
  set μc := μ - ρ₀ * c ^ 2
  set σ := quarticSign a
  set δ := quarticDelta a b μc
  set lam := quarticDecayRate μc κ
  set θ := lam * (z - z₀)
  set C := Real.cosh θ
  set S := Real.sinh θ
  set D := 2 * |a| / 3 + δ * C
  have hD_ne : D ≠ 0 := (quarticDenom_pos hΔ z).ne'
  rw [(hasDerivAt_quarticProfile hΔ z).deriv, quarticProfile_def, transformedPotential_def,
    quarticPotential_def]
  have hlam2 : lam ^ 2 = μc / κ := Real.sq_sqrt (div_pos hμc hκ).le
  have hδ2 : δ ^ 2 = 4 * a ^ 2 / 9 - 2 * b * μc := Real.sq_sqrt hΔ.le
  have hS2 : S ^ 2 = C ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
  have hσ2 : σ ^ 2 = 1 := quarticSign_sq a
  have hσa : σ * a = |a| := quarticSign_mul_eq_abs a
  have hLHS : κ / 2 * (-(σ * (2 * μc * δ * lam * S) / D ^ 2)) ^ 2 =
      2 * μc ^ 3 * δ ^ 2 * (C ^ 2 - 1) / D ^ 4 := by
    calc κ / 2 * (-(σ * (2 * μc * δ * lam * S) / D ^ 2)) ^ 2
        = κ / 2 * (σ ^ 2 * (4 * μc ^ 2 * δ ^ 2 * lam ^ 2 * S ^ 2) / D ^ 4) := by ring
      _ = κ / 2 * (1 * (4 * μc ^ 2 * δ ^ 2 * (μc / κ) * (C ^ 2 - 1)) / D ^ 4) := by
          rw [hσ2, hlam2, hS2]
      _ = 2 * μc ^ 3 * δ ^ 2 * (C ^ 2 - 1) / D ^ 4 := by field_simp [hκ.ne', hD_ne]; ring
  have hRHS : μ / 2 * (σ * (2 * μc / D)) ^ 2 - a / 3 * (σ * (2 * μc / D)) ^ 3 +
      b / 4 * (σ * (2 * μc / D)) ^ 4 - ρ₀ * c ^ 2 / 2 * (σ * (2 * μc / D)) ^ 2 =
      2 * μc ^ 3 * δ ^ 2 * (C ^ 2 - 1) / D ^ 4 := by
    have h1 : (σ * (2 * μc / D)) ^ 2 = 4 * μc ^ 2 / D ^ 2 := by
      rw [mul_pow, hσ2, one_mul]; ring
    have h2 : a / 3 * (σ * (2 * μc / D)) ^ 3 = 8 * |a| * μc ^ 3 / (3 * D ^ 3) := by
      calc a / 3 * (σ * (2 * μc / D)) ^ 3
          = (σ * a) * σ ^ 2 / 3 * (2 * μc / D) ^ 3 := by ring
        _ = |a| * 1 / 3 * (2 * μc / D) ^ 3 := by rw [hσa, hσ2]
        _ = 8 * |a| * μc ^ 3 / (3 * D ^ 3) := by ring
    have h3 : (σ * (2 * μc / D)) ^ 4 = 16 * μc ^ 4 / D ^ 4 := by
      calc (σ * (2 * μc / D)) ^ 4 = (σ ^ 2) ^ 2 * (2 * μc / D) ^ 4 := by ring
        _ = 16 * μc ^ 4 / D ^ 4 := by rw [hσ2]; ring
    have hstep : μ / 2 * (σ * (2 * μc / D)) ^ 2 - a / 3 * (σ * (2 * μc / D)) ^ 3 +
        b / 4 * (σ * (2 * μc / D)) ^ 4 - ρ₀ * c ^ 2 / 2 * (σ * (2 * μc / D)) ^ 2 =
        2 * μc ^ 3 * (D ^ 2 - 4 * |a| / 3 * D + 2 * b * μc) / D ^ 4 := by
      have hsub : μ / 2 * (σ * (2 * μc / D)) ^ 2 - ρ₀ * c ^ 2 / 2 * (σ * (2 * μc / D)) ^ 2 =
          μc / 2 * (σ * (2 * μc / D)) ^ 2 := by dsimp only [μc]; ring
      calc μ / 2 * (σ * (2 * μc / D)) ^ 2 - a / 3 * (σ * (2 * μc / D)) ^ 3 +
            b / 4 * (σ * (2 * μc / D)) ^ 4 - ρ₀ * c ^ 2 / 2 * (σ * (2 * μc / D)) ^ 2
          = (μ / 2 * (σ * (2 * μc / D)) ^ 2 - ρ₀ * c ^ 2 / 2 * (σ * (2 * μc / D)) ^ 2) -
            a / 3 * (σ * (2 * μc / D)) ^ 3 + b / 4 * (σ * (2 * μc / D)) ^ 4 := by ring
        _ = μc / 2 * (4 * μc ^ 2 / D ^ 2) - 8 * |a| * μc ^ 3 / (3 * D ^ 3) +
            b / 4 * (16 * μc ^ 4 / D ^ 4) := by rw [hsub, h1, h2, h3]
        _ = 2 * μc ^ 3 * (D ^ 2 - 4 * |a| / 3 * D + 2 * b * μc) / D ^ 4 := by
            field_simp [hD_ne]; ring
    rw [hstep, show D ^ 2 - 4 * |a| / 3 * D + 2 * b * μc = δ ^ 2 * (C ^ 2 - 1) by
      dsimp only [D]; nlinarith [hδ2, sq_abs a]]
    ring
  rw [hLHS, hRHS]

/-- The explicit quartic profile satisfies the second-order ODE
`\kappa r_c'' = \mu_c r_c - a r_c^2 + b r_c^3`. -/
theorem quarticProfile_second_order_ode {μc a b κ z₀ : ℝ}
    (hμc : 0 < μc) (hκ : 0 < κ) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) (z : ℝ) :
    κ * iteratedDeriv 2 (quarticProfile μc a b κ z₀) z =
      μc * quarticProfile μc a b κ z₀ z -
        a * (quarticProfile μc a b κ z₀ z) ^ 2 +
        b * (quarticProfile μc a b κ z₀ z) ^ 3 := by
  set σ := quarticSign a
  set δ := quarticDelta a b μc
  set lam := quarticDecayRate μc κ
  set θ := lam * (z - z₀)
  set C := Real.cosh θ
  set S := Real.sinh θ
  set D := 2 * |a| / 3 + δ * C
  have hD_ne : D ≠ 0 := (quarticDenom_pos hΔ z).ne'
  have hd1_fun : deriv (quarticProfile μc a b κ z₀) = fun x ↦
      -(σ * (2 * μc * δ * lam)) *
        (Real.sinh (lam * (x - z₀)) /
          (2 * |a| / 3 + δ * Real.cosh (lam * (x - z₀))) ^ 2) := by
    ext x; rw [(hasDerivAt_quarticProfile hΔ x).deriv]; ring
  have hd2_at : HasDerivAt (deriv (quarticProfile μc a b κ z₀))
      (-(σ * (2 * μc * δ * lam)) * (lam * (C * D - 2 * δ * S ^ 2) / D ^ 3)) z := by
    rw [hd1_fun]
    have harg : HasDerivAt (fun x : ℝ ↦ lam * (x - z₀)) lam z := by
      simpa using ((hasDerivAt_id z).sub_const z₀).const_mul lam
    have hnum : HasDerivAt (fun x : ℝ ↦ Real.sinh (lam * (x - z₀))) (C * lam) z :=
      (Real.hasDerivAt_sinh _).comp z harg
    have hden1 : HasDerivAt (fun x : ℝ ↦ 2 * |a| / 3 + δ * Real.cosh (lam * (x - z₀)))
        (δ * (S * lam)) z := by
      simpa using (((Real.hasDerivAt_cosh _).comp z harg).const_mul δ).const_add (2 * |a| / 3)
    have hden2 : HasDerivAt (fun x : ℝ ↦ (2 * |a| / 3 + δ * Real.cosh (lam * (x - z₀))) ^ 2)
        (2 * D * (δ * (S * lam))) z := by
      simpa [D, C, θ] using hden1.fun_pow 2
    have hq := (hnum.fun_div hden2 (pow_ne_zero 2 hD_ne)).const_mul (-(σ * (2 * μc * δ * lam)))
    change HasDerivAt _ (-(σ * (2 * μc * δ * lam)) *
      ((C * lam * D ^ 2 - S * (2 * D * (δ * (S * lam)))) / (D ^ 2) ^ 2)) z at hq
    convert hq using 1
    field_simp [hD_ne]
  have hd2 : iteratedDeriv 2 (quarticProfile μc a b κ z₀) z =
      -(σ * (2 * μc * δ * lam ^ 2) * (C * D - 2 * δ * S ^ 2) / D ^ 3) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_at.deriv]; ring
  rw [hd2, quarticProfile_def]
  have hlam2 : lam ^ 2 = μc / κ := Real.sq_sqrt (div_pos hμc hκ).le
  have hδ2 : δ ^ 2 = 4 * a ^ 2 / 9 - 2 * b * μc := Real.sq_sqrt hΔ.le
  have hS2 : S ^ 2 = C ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
  have hσ2 : σ ^ 2 = 1 := quarticSign_sq a
  have hσa : σ * a = |a| := quarticSign_mul_eq_abs a
  have hLHS : κ * (-(σ * (2 * μc * δ * lam ^ 2) * (C * D - 2 * δ * S ^ 2) / D ^ 3)) =
      σ * (2 * μc ^ 2 / D ^ 3) * (-δ * (C * D - 2 * δ * (C ^ 2 - 1))) := by
    rw [hlam2, hS2]; field_simp [hκ.ne', hD_ne]
  have hRHS : μc * (σ * (2 * μc / D)) - a * (σ * (2 * μc / D)) ^ 2 +
      b * (σ * (2 * μc / D)) ^ 3 =
      σ * (2 * μc ^ 2 / D ^ 3) * (D ^ 2 - 2 * |a| * D + 4 * b * μc) := by
    have h1 : a * (σ * (2 * μc / D)) ^ 2 = σ * (4 * |a| * μc ^ 2 / D ^ 2) := by
      calc a * (σ * (2 * μc / D)) ^ 2 = σ * (σ * a) * (2 * μc / D) ^ 2 := by ring
        _ = σ * (4 * |a| * μc ^ 2 / D ^ 2) := by rw [hσa]; ring
    have h2 : (σ * (2 * μc / D)) ^ 3 = σ * (8 * μc ^ 3 / D ^ 3) := by
      calc (σ * (2 * μc / D)) ^ 3 = σ * σ ^ 2 * (2 * μc / D) ^ 3 := by ring
        _ = σ * (8 * μc ^ 3 / D ^ 3) := by rw [hσ2]; ring
    rw [h1, h2]
    field_simp [hD_ne]; ring
  rw [hLHS, hRHS]
  congr 1
  dsimp only [D]
  nlinarith [hδ2, sq_abs a]

/-- Exponential tail asymptotics of the explicit quartic profile:
`r_c(z) = \sigma (4 \mu_c / \delta_c) \exp(-\lambda_{\eta,c} |z - z_0|)
 + O(\exp(-2 \lambda_{\eta,c} |z - z_0|))` as `|z| \to \infty`. -/
theorem quarticProfile_decay {μc a b κ z₀ : ℝ}
    (hμc : 0 < μc) (hκ : 0 < κ) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    (fun z : ℝ ↦ quarticProfile μc a b κ z₀ z -
      quarticSign a * (4 * μc / quarticDelta a b μc) *
        Real.exp (-quarticDecayRate μc κ * |z - z₀|)) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-2 * quarticDecayRate μc κ * |z - z₀|)) := by
  set δ := quarticDelta a b μc
  set lam := quarticDecayRate μc κ
  have hδ : 0 < δ := Real.sqrt_pos.mpr hΔ
  have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos hμc hκ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * μc * (4 * |a| / 3 + δ) / δ ^ 2, Eventually.of_forall fun z ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, quarticProfile_def]
  set u := lam * |z - z₀|
  set e := Real.exp (-u)
  have he_pos : 0 < e := Real.exp_pos _
  have he_le : e ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith [mul_nonneg hlam.le (abs_nonneg (z - z₀))])
  have he_sq : Real.exp (-2 * lam * |z - z₀|) = e ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; dsimp only [u]; ring
  have hcosh_eq : Real.cosh (lam * (z - z₀)) = (e⁻¹ + e) / 2 := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos hlam, Real.cosh_eq]
    simp only [e, u, Real.exp_neg, inv_inv]
  set D := 2 * |a| / 3 + δ * Real.cosh (lam * (z - z₀))
  have hD_pos : 0 < D := quarticDenom_pos hΔ z
  set E := δ + 4 * |a| / 3 * e + δ * e ^ 2
  have hE_ge : δ ≤ E := by
    dsimp only [E]
    linarith [show 0 ≤ 4 * |a| / 3 * e by positivity, show 0 ≤ δ * e ^ 2 by positivity]
  have hE_pos : 0 < E := lt_of_lt_of_le hδ hE_ge
  have h2eD : 2 * e * D = E := by
    dsimp only [D, E]; rw [hcosh_eq]; field_simp [he_pos.ne']; ring
  have hdiff : 2 * μc / D - (4 * μc / δ) * e =
      -(4 * μc * (4 * |a| / 3 + δ * e) / (δ * E)) * e ^ 2 := by
    have hrew : 2 * μc / D = 4 * μc * e / E := by
      rw [← h2eD]; field_simp [he_pos.ne', hD_pos.ne']; ring
    rw [hrew]; dsimp only [E]; field_simp [hδ.ne', hE_pos.ne']; ring
  have hfactor : quarticSign a * (2 * μc / D) -
      quarticSign a * (4 * μc / δ) * Real.exp (-lam * |z - z₀|) =
      quarticSign a * (2 * μc / D - (4 * μc / δ) * e) := by
    rw [show Real.exp (-lam * |z - z₀|) = e by simp [e, u, neg_mul]]; ring
  rw [hfactor, abs_mul, abs_quarticSign, one_mul, hdiff, abs_mul, abs_neg, he_sq,
    abs_of_pos (sq_pos_of_pos he_pos),
    abs_of_nonneg (show 0 ≤ 4 * μc * (4 * |a| / 3 + δ * e) / (δ * E) by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg e)
  have hδe : δ * e ≤ δ := mul_le_of_le_one_right hδ.le he_le
  have hnum_le : 4 * μc * (4 * |a| / 3 + δ * e) ≤ 4 * μc * (4 * |a| / 3 + δ) := by nlinarith
  have hden_le : δ ^ 2 ≤ δ * E := by rw [sq]; exact mul_le_mul_of_nonneg_left hE_ge hδ.le
  exact div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hδ) hden_le

/-- Turning-point verification for the transformed quartic potential `\widetilde{Q}_c` at
`\sigma = \mathrm{sgn}(a)` and `R_* = \widehat{r}_*(c)`. -/
theorem quartic_transformedPotential_turning_point {μ a b ρ₀ c : ℝ}
    (hμc : 0 < μ - ρ₀ * c ^ 2) (hb : 0 < b) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2)) :
    let σ := quarticSign a
    let Rstar := quarticAmplitude (μ - ρ₀ * c ^ 2) a b
    (σ = 1 ∨ σ = -1) ∧
    0 < Rstar ∧
    (∀ r ∈ Ioo 0 Rstar, 0 < transformedPotential (quarticPotential μ a b) ρ₀ c (σ * r)) ∧
    transformedPotential (quarticPotential μ a b) ρ₀ c (σ * Rstar) = 0 ∧
    deriv (fun r ↦ transformedPotential (quarticPotential μ a b) ρ₀ c (σ * r)) Rstar < 0 := by
  intro σ Rstar
  set μc := μ - ρ₀ * c ^ 2
  set δ := quarticDelta a b μc
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hΔ
  have hδ_sq : δ ^ 2 = 4 * a ^ 2 / 9 - 2 * b * μc := Real.sq_sqrt hΔ.le
  have hden0 : 0 < 2 * |a| / 3 + δ := by linarith [show (0 : ℝ) ≤ 2 * |a| / 3 by positivity]
  have hRstar_pos : 0 < Rstar := div_pos (by linarith) hden0
  have hRstar_eq : Rstar = (2 * |a| / 3 - δ) / b := by
    change quarticAmplitude μc a b = (2 * |a| / 3 - δ) / b
    rw [quarticAmplitude_def, div_eq_div_iff hden0.ne' hb.ne']
    nlinarith [hδ_sq, sq_abs a]
  set r₂ := (2 * |a| / 3 + δ) / b
  have hRstar_lt_r₂ : Rstar < r₂ := by
    rw [hRstar_eq]; exact div_lt_div_of_pos_right (by linarith) hb
  have hfac : ∀ r : ℝ, transformedPotential (quarticPotential μ a b) ρ₀ c (σ * r) =
      b / 4 * r ^ 2 * (r - Rstar) * (r - r₂) := fun r ↦ by
    rw [transformedPotential_def, quarticPotential_def]
    have hsum : Rstar + r₂ = 4 * |a| / (3 * b) := by
      dsimp only [r₂]; rw [hRstar_eq]; field_simp [hb.ne']; ring
    have hprod : Rstar * r₂ = 2 * μc / b := by
      dsimp only [r₂]; rw [hRstar_eq]; field_simp [hb.ne']; nlinarith [hδ_sq, sq_abs a]
    have hσ2 : σ ^ 2 = 1 := quarticSign_sq a
    have hσa : σ * a = |a| := quarticSign_mul_eq_abs a
    have hμ_eq : μ - ρ₀ * c ^ 2 = μc := rfl
    calc μ / 2 * (σ * r) ^ 2 - a / 3 * (σ * r) ^ 3 + b / 4 * (σ * r) ^ 4 -
          ρ₀ * c ^ 2 / 2 * (σ * r) ^ 2
        = (μ - ρ₀ * c ^ 2) / 2 * σ ^ 2 * r ^ 2 - (σ * a) / 3 * σ ^ 2 * r ^ 3 +
          b / 4 * (σ ^ 2) ^ 2 * r ^ 4 := by ring
      _ = μc / 2 * r ^ 2 - |a| / 3 * r ^ 3 + b / 4 * r ^ 4 := by rw [hμ_eq, hσ2, hσa]; ring
      _ = b / 4 * r ^ 2 * (r ^ 2 - (4 * |a| / (3 * b)) * r + 2 * μc / b) := by
          field_simp [hb.ne']; ring
      _ = b / 4 * r ^ 2 * (r ^ 2 - (Rstar + r₂) * r + Rstar * r₂) := by rw [hsum, hprod]
      _ = b / 4 * r ^ 2 * (r - Rstar) * (r - r₂) := by ring
  refine ⟨quarticSign_eq_one_or_neg_one a, hRstar_pos, fun r hr ↦ ?_, ?_, ?_⟩
  · rw [hfac r]
    have h1 : 0 < b / 4 * r ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hr.1)
    have h2 : 0 < (r - Rstar) * (r - r₂) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hr.2) (sub_neg.mpr (lt_trans hr.2 hRstar_lt_r₂))
    nlinarith
  · rw [hfac Rstar, sub_self, mul_zero, zero_mul]
  · have hfun : (fun r ↦ transformedPotential (quarticPotential μ a b) ρ₀ c (σ * r)) =
        fun r ↦ (b / 4 * r ^ 2 * (r - r₂)) * (r - Rstar) := by ext r; rw [hfac r]; ring
    rw [hfun]
    have h1 : HasDerivAt (fun r : ℝ ↦ b / 4 * r ^ 2 * (r - r₂))
        (b / 4 * (2 * Rstar) * (Rstar - r₂) + b / 4 * Rstar ^ 2 * 1) Rstar := by
      simpa using ((hasDerivAt_pow 2 Rstar).const_mul (b / 4)).fun_mul
        ((hasDerivAt_id Rstar).sub_const r₂)
    have h2 : HasDerivAt (fun r : ℝ ↦ r - Rstar) 1 Rstar := (hasDerivAt_id Rstar).sub_const Rstar
    rw [(h1.fun_mul h2).deriv, sub_self, mul_zero, zero_add, mul_one]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (sq_pos_of_pos hRstar_pos))
      (sub_neg.mpr hRstar_lt_r₂)

/-! ### Section 4.5: Engineering-Strain Model -/

/-- For the engineering strain `\eta_1(F) = F - 1`, the canonical strain transformation is the
identity map on `(-1, \infty)`. -/
theorem canonicalStrainMap_engineering :
    ∀ ε ∈ engineeringNormalizedStrain.range,
      canonicalStrainMap engineeringNormalizedStrain ε = ε := by
  have hode : ∀ ε ∈ engineeringNormalizedStrain.range,
      deriv (id : ℝ → ℝ) ε * (engineeringNormalizedStrain.inv ε - 1) = id ε := by
    intro ε hε
    rw [engineeringNormalizedStrain_range, mem_Ioi] at hε
    rw [deriv_id, one_mul, engineeringNormalizedStrain_inv hε]
    simp
  have heq := canonicalStrainMap_eq_of_ode engineeringNormalizedStrain differentiableOn_id
    rfl (deriv_id 0) hode
  exact fun ε hε ↦ (heq ε hε).symm

/-- For the engineering strain, the derivative of the canonical strain transformation equals `1`
on `(-1, \infty)`. -/
theorem deriv_canonicalStrainMap_engineering :
    ∀ ε ∈ engineeringNormalizedStrain.range,
      deriv (canonicalStrainMap engineeringNormalizedStrain) ε = 1 := by
  intro ε hε
  have hev : canonicalStrainMap engineeringNormalizedStrain =ᶠ[𝓝 ε] id := by
    filter_upwards [engineeringNormalizedStrain.isOpen_range.mem_nhds hε] with x hx
    exact canonicalStrainMap_engineering x hx
  rw [hev.deriv_eq, deriv_id]

/-- For the engineering strain, the weighted pullback energy equals the transformed potential
`\mathscr{V}` on `(-1, \infty)`. -/
theorem pullbackEnergy_engineering (V : ℝ → ℝ) :
    ∀ ε ∈ engineeringNormalizedStrain.range,
      pullbackEnergy engineeringNormalizedStrain V ε = V ε := by
  intro ε hε
  rw [pullbackEnergy_def, canonicalStrainMap_engineering ε hε,
    deriv_canonicalStrainMap_engineering ε hε]
  simp

/-- Explicit engineering-strain stretch profile `F_{\mathrm{eng}, c}(z) = 1 + r_c(z)`. -/
noncomputable def engineeringProfile (μc a b κH z₀ z : ℝ) : ℝ :=
  1 + quarticProfile μc a b κH z₀ z

lemma engineeringProfile_def (μc a b κH z₀ z : ℝ) :
    engineeringProfile μc a b κH z₀ z = 1 + quarticProfile μc a b κH z₀ z := by
  rfl

/-- Tensile engineering-strain profiles (`a > 0`) are automatically admissible with `F > 1`. -/
theorem engineeringProfile_admissible_tensile {μc a b κH z₀ : ℝ}
    (hμc : 0 < μc) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) (ha : 0 < a) :
    ∀ z : ℝ, 1 < engineeringProfile μc a b κH z₀ z := fun z ↦ by
  rw [engineeringProfile_def]
  linarith [(quarticProfile_sign (κ := κH) (z₀ := z₀) hμc hΔ).1 ha z]

/-- Compressive engineering-strain profiles (`a < 0`) with peak amplitude `\widehat{r}_*(c) < 1`
satisfy `0 < F_{\mathrm{eng}, c}(z) < 1` everywhere. -/
theorem engineeringProfile_admissible_compressive {μc a b κH z₀ : ℝ}
    (hμc : 0 < μc) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) (ha : a < 0)
    (hamp : quarticAmplitude μc a b < 1) :
    ∀ z : ℝ, 0 < engineeringProfile μc a b κH z₀ z ∧ engineeringProfile μc a b κH z₀ z < 1 := by
  intro z
  have hneg : quarticProfile μc a b κH z₀ z < 0 :=
    (quarticProfile_sign (κ := κH) (z₀ := z₀) hμc hΔ).2 ha z
  have hδ : 0 < quarticDelta a b μc := Real.sqrt_pos.mpr hΔ
  have hden0 : 0 < 2 * |a| / 3 + quarticDelta a b μc := by
    linarith [show (0 : ℝ) ≤ 2 * |a| / 3 by positivity]
  have hle : |quarticProfile μc a b κH z₀ z| ≤ quarticAmplitude μc a b := by
    rw [quarticProfile_def, quarticSign_of_neg ha, neg_one_mul, abs_neg,
      abs_of_pos (div_pos (by linarith) (quarticDenom_pos hΔ z)), quarticAmplitude_def]
    exact div_le_div_of_nonneg_left (by linarith) hden0
      (by nlinarith [Real.one_le_cosh (quarticDecayRate μc κH * (z - z₀))])
  rw [abs_of_neg hneg] at hle
  rw [engineeringProfile_def]
  exact ⟨by linarith, by linarith⟩

/-- Turning-point verification for the engineering-strain model with quartic potential
`\mathscr{V}` under the homoclinic existence conditions and compressive amplitude bound. -/
theorem engineering_turning_point {μ a b ρ₀ c : ℝ}
    (hμc : 0 < μ - ρ₀ * c ^ 2) (hb : 0 < b) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2))
    (hamp : a < 0 → quarticAmplitude (μ - ρ₀ * c ^ 2) a b < 1) :
    let σ := quarticSign a
    let A := quarticAmplitude (μ - ρ₀ * c ^ 2) a b
    (σ = 1 ∨ σ = -1) ∧
    0 < A ∧
    uIcc 0 (σ * A) ⊆ engineeringNormalizedStrain.range ∧
    (∀ s ∈ Ioo 0 A, 0 < quarticPotential μ a b (σ * s) -
      ρ₀ * c ^ 2 / 2 * (engineeringNormalizedStrain.inv (σ * s) - 1) ^ 2) ∧
    quarticPotential μ a b (σ * A) -
      ρ₀ * c ^ 2 / 2 * (engineeringNormalizedStrain.inv (σ * A) - 1) ^ 2 = 0 ∧
    deriv (fun s ↦ quarticPotential μ a b (σ * s) -
      ρ₀ * c ^ 2 / 2 * (engineeringNormalizedStrain.inv (σ * s) - 1) ^ 2) A < 0 := by
  intro σ A
  let S := engineeringNormalizedStrain
  let V := quarticPotential μ a b
  have ha_ne : a ≠ 0 := fun h0 ↦ by subst h0; nlinarith
  rcases quartic_transformedPotential_turning_point hμc hb hΔ with
    ⟨hσ, hA_pos, hpos, hzero, hneg⟩
  have hseg_K : uIcc 0 (σ * A) ⊆ S.range := by
    rw [engineeringNormalizedStrain_range]
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have hA_lt : A < 1 := hamp ha_neg
      rw [show σ = -1 from quarticSign_of_neg ha_neg, neg_one_mul, uIcc_of_ge (by linarith)]
      exact fun x hx ↦ by simp only [mem_Ioi]; linarith [hx.1]
    · rw [show σ = 1 from quarticSign_of_pos ha_pos, one_mul, uIcc_of_le hA_pos.le]
      exact fun x hx ↦ by simp only [mem_Ioi]; linarith [hx.1]
  have him : uIcc 0 (σ * A) ⊆ canonicalStrainMap S '' S.range :=
    fun x hx ↦ ⟨x, hseg_K hx, canonicalStrainMap_engineering x (hseg_K hx)⟩
  rcases pullback_turning_point_transfer S V hσ hA_pos him hpos hzero hneg with
    ⟨A', ⟨_, hsegA', hRA', hqpos', hqzero', hqneg'⟩, _⟩
  have hA'_eq : A' = A := by
    rw [canonicalStrainMap_engineering (σ * A') (hsegA' right_mem_uIcc)] at hRA'
    have hσ2 : σ * σ = 1 := quarticSign_mul_self a
    calc A' = σ * (σ * A') := by rw [← mul_assoc, hσ2, one_mul]
      _ = σ * (σ * A) := by rw [hRA']
      _ = A := by rw [← mul_assoc, hσ2, one_mul]
  subst hA'_eq
  have heq_on : ∀ s : ℝ, σ * s ∈ S.range →
      pullbackEnergy S V (σ * s) - ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2 =
      V (σ * s) - ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2 := fun s hs ↦ by
    rw [pullbackEnergy_engineering V (σ * s) hs]
  refine ⟨hσ, hA_pos, hseg_K, fun s hs ↦ ?_, ?_, ?_⟩
  · rw [← heq_on s (hseg_K (mul_mem_uIcc_of_mem_Ioo hσ hA_pos hs))]; exact hqpos' s hs
  · rw [← heq_on A (hseg_K right_mem_uIcc)]; exact hqzero'
  · have hev : (fun s ↦ pullbackEnergy S V (σ * s) - ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2)
        =ᶠ[𝓝 A] fun s ↦ V (σ * s) - ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2 := by
      filter_upwards [((continuous_const.mul continuous_id).continuousAt).eventually
        (S.isOpen_range.mem_nhds (hseg_K right_mem_uIcc))] with s hs
      exact heq_on s hs
    rwa [← hev.deriv_eq]

/-- Exponential physical tail asymptotics for the engineering-strain solitary wave:
`F_{\mathrm{eng}, c}(z) - 1 = \sigma (4 \mu_c / \delta_c) \exp(-\lambda_c |z - z_0|)
 + O(\exp(-2 \lambda_c |z - z_0|))` as `|z| \to \infty`. -/
theorem engineeringProfile_decay {μc a b κH z₀ : ℝ}
    (hμc : 0 < μc) (hκ : 0 < κH) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    (fun z : ℝ ↦ (engineeringProfile μc a b κH z₀ z - 1) -
      quarticSign a * (4 * μc / quarticDelta a b μc) *
        Real.exp (-quarticDecayRate μc κH * |z - z₀|)) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-2 * quarticDecayRate μc κH * |z - z₀|)) :=
  (quarticProfile_decay (z₀ := z₀) hμc hκ hΔ).congr'
    (Eventually.of_forall fun _ ↦ by simp [engineeringProfile_def])
    (Eventually.of_forall fun _ ↦ rfl)

private lemma partial_deriv_fst_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (X t : ℝ) :
    deriv (fun x ↦ f (x, t)) X = fderiv ℝ f (X, t) (1, 0) :=
  ((hf (X, t)).hasFDerivAt.comp_hasDerivAt X
    (HasDerivAt.prodMk (hasDerivAt_id X) (hasDerivAt_const X t))).deriv

private lemma partial_deriv_snd_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (X t : ℝ) :
    deriv (fun s ↦ f (X, s)) t = fderiv ℝ f (X, t) (0, 1) :=
  ((hf (X, t)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t X) (hasDerivAt_id t))).deriv

private lemma partial_deriv_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (2 : ℕ) f) (X t : ℝ) :
    deriv (fun x ↦ deriv (fun s ↦ f (x, s)) t) X =
      deriv (fun s ↦ deriv (fun x ↦ f (x, s)) X) t := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hf'_diff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by simp)
  have h1 : (fun x ↦ deriv (fun s ↦ f (x, s)) t) = fun x ↦ fderiv ℝ f (x, t) ((0 : ℝ), (1 : ℝ)) :=
    funext fun x ↦ partial_deriv_snd_eq_fderiv hf_diff x t
  have h2 : (fun s ↦ deriv (fun x ↦ f (x, s)) X) = fun s ↦ fderiv ℝ f (X, s) ((1 : ℝ), (0 : ℝ)) :=
    funext fun s ↦ partial_deriv_fst_eq_fderiv hf_diff X s
  rw [h1, h2]
  have heval1 : HasDerivAt (fun x ↦ fderiv ℝ f (x, t) ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ (fderiv ℝ f) (X, t) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) X :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt X
      ((hf'_diff (X, t)).hasFDerivAt.comp_hasDerivAt X
        (HasDerivAt.prodMk (hasDerivAt_id X) (hasDerivAt_const X t)))
  have heval2 : HasDerivAt (fun s ↦ fderiv ℝ f (X, s) ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ (fderiv ℝ f) (X, t) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))) t :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      ((hf'_diff (X, t)).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t X) (hasDerivAt_id t)))
  rw [heval1.deriv, heval2.deriv]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))

/-- Reduction of the unforced engineering-strain dynamic equation to the generalized good
Boussinesq equation for the engineering strain `e(X, t) = \partial_X u(X, t)`:
`\rho_0 e_{tt} = \partial_X^2 (\mathscr{U}'(e) - \kappa_H e_{XX})` and equivalently
`\rho_0 e_{tt} - \partial_X^2 \mathscr{U}'(e) + \kappa_H e_{XXXX} = 0`. -/
theorem engineering_good_boussinesq_pde {u : ℝ × ℝ → ℝ} {U : ℝ → ℝ} {ρ₀ κH X t : ℝ}
    (hu : ContDiff ℝ (5 : ℕ) u)
    (hU : ContDiffAt ℝ (3 : ℕ) U (deriv (fun x ↦ u (x, t)) X))
    (h_dyn : ∀ x : ℝ,
      ρ₀ * iteratedDeriv 2 (fun s ↦ u (x, s)) t =
        deriv (fun y ↦ deriv U (deriv (fun z ↦ u (z, t)) y) -
          κH * iteratedDeriv 3 (fun z ↦ u (z, t)) y) x) :
    let e : ℝ → ℝ → ℝ := fun x s ↦ deriv (fun z ↦ u (z, s)) x
    ρ₀ * iteratedDeriv 2 (fun s ↦ e X s) t =
      iteratedDeriv 2 (fun x ↦ deriv U (e x t) - κH * iteratedDeriv 2 (fun y ↦ e y t) x) X ∧
    ρ₀ * iteratedDeriv 2 (fun s ↦ e X s) t -
      iteratedDeriv 2 (fun x ↦ deriv U (e x t)) X +
      κH * iteratedDeriv 4 (fun x ↦ e x t) X = 0 := by
  intro e
  have hiter2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hu_t_cd : ContDiff ℝ (4 : ℕ) (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u (p.1, s)) p.2) := by
    have hfun : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u (p.1, s)) p.2) =
        fun p ↦ fderiv ℝ u p ((0 : ℝ), (1 : ℝ)) :=
      funext fun p ↦ partial_deriv_snd_eq_fderiv (hu.differentiable (by simp)) p.1 p.2
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hu.fderiv_right (m := (4 : ℕ)) (by norm_num))
  have hcomm_tt : deriv (fun x ↦ iteratedDeriv 2 (fun s ↦ u (x, s)) t) X =
      iteratedDeriv 2 (fun s ↦ e X s) t := by
    let ut : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ u (p.1, s)) p.2
    have h1 : (fun x ↦ iteratedDeriv 2 (fun s ↦ u (x, s)) t) =
        fun x ↦ deriv (fun s ↦ ut (x, s)) t :=
      funext fun x ↦ congrFun (hiter2 (fun s ↦ u (x, s))) t
    rw [h1, partial_deriv_comm (hu_t_cd.of_le (by norm_num)) X t]
    have h2 : (fun s ↦ deriv (fun x ↦ ut (x, s)) X) = fun s ↦ deriv (fun r ↦ e X r) s :=
      funext fun s ↦ partial_deriv_comm (hu.of_le (by norm_num)) X s
    rw [h2, ← congrFun (hiter2 (fun s ↦ e X s)) t]
  have h3_eq : ∀ y : ℝ, iteratedDeriv 3 (fun z ↦ u (z, t)) y =
      iteratedDeriv 2 (fun z ↦ e z t) y := fun y ↦ by
    change iteratedDeriv (2 + 1) (fun z ↦ u (z, t)) y = _; rw [iteratedDeriv_succ']
  have hdyn_fun : (fun x ↦ ρ₀ * iteratedDeriv 2 (fun s ↦ u (x, s)) t) =
      fun x ↦ deriv (fun y ↦ deriv U (e y t) - κH * iteratedDeriv 2 (fun z ↦ e z t) y) x := by
    ext x; simpa only [h3_eq, e] using h_dyn x
  have heq1 : ρ₀ * iteratedDeriv 2 (fun s ↦ e X s) t =
      iteratedDeriv 2 (fun x ↦ deriv U (e x t) - κH * iteratedDeriv 2 (fun y ↦ e y t) x) X := by
    have hderiv_eq := congrArg (fun f : ℝ → ℝ ↦ deriv f X) hdyn_fun
    rw [deriv_const_mul_field, hcomm_tt] at hderiv_eq
    rw [hderiv_eq, ← congrFun (hiter2 _) X]
  refine ⟨heq1, ?_⟩
  have hslice : ContDiff ℝ (5 : ℕ) (fun x : ℝ ↦ u (x, t)) :=
    hu.comp (contDiff_id.prodMk contDiff_const)
  have he_cd : ContDiff ℝ (4 : ℕ) (fun x : ℝ ↦ e x t) :=
    (show ContDiff ℝ ((4 : ℕ) + 1) (fun x : ℝ ↦ u (x, t)) from hslice).deriv'
  have he2_cd : ContDiff ℝ (2 : ℕ) (fun x : ℝ ↦ iteratedDeriv 2 (fun y ↦ e y t) x) := by
    have h1 : ContDiff ℝ (3 : ℕ) (deriv (fun x : ℝ ↦ e x t)) :=
      (show ContDiff ℝ ((3 : ℕ) + 1) (fun x : ℝ ↦ e x t) from he_cd).deriv'
    have h2 : ContDiff ℝ (2 : ℕ) (deriv (deriv (fun x : ℝ ↦ e x t))) :=
      (show ContDiff ℝ ((2 : ℕ) + 1) (deriv (fun x : ℝ ↦ e x t)) from h1).deriv'
    exact (hiter2 (fun y ↦ e y t)).symm ▸ h2
  have hf1_cd : ContDiffAt ℝ (2 : ℕ) (fun x : ℝ ↦ deriv U (e x t)) X :=
    (hU.derivWithin (m := (2 : ℕ)) (by norm_num)).comp X (he_cd.contDiffAt.of_le (by norm_num))
  have hf2_cd : ContDiff ℝ (2 : ℕ) (fun x : ℝ ↦ κH * iteratedDeriv 2 (fun y ↦ e y t) x) :=
    contDiff_const.mul he2_cd
  have hsub_ev : deriv (fun x ↦ deriv U (e x t) - κH * iteratedDeriv 2 (fun y ↦ e y t) x) =ᶠ[𝓝 X]
      fun x ↦ deriv (fun y ↦ deriv U (e y t)) x -
        deriv (fun y ↦ κH * iteratedDeriv 2 (fun z ↦ e z t) y) x := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt hf1_cd] with x hx
    exact deriv_fun_sub hx (hf2_cd.differentiable (by simp) x)
  have hiter_sub :
      iteratedDeriv 2 (fun x ↦ deriv U (e x t) - κH * iteratedDeriv 2 (fun y ↦ e y t) x) X =
        iteratedDeriv 2 (fun x ↦ deriv U (e x t)) X -
          κH * iteratedDeriv 4 (fun x ↦ e x t) X := by
    rw [congrFun (hiter2 _) X, hsub_ev.deriv_eq]
    have hd1 : DifferentiableAt ℝ (deriv (fun y ↦ deriv U (e y t))) X :=
      (hf1_cd.derivWithin (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (deriv (fun y ↦ κH * iteratedDeriv 2 (fun z ↦ e z t) y)) X :=
      hf2_cd.differentiable_deriv_two X
    rw [deriv_fun_sub hd1 hd2]
    have hc1 : deriv (fun y ↦ κH * iteratedDeriv 2 (fun z ↦ e z t) y) =
        fun y ↦ κH * iteratedDeriv 3 (fun z ↦ e z t) y := by
      ext y
      rw [deriv_const_mul_field]
      exact congrArg (κH * ·) (congrFun (iteratedDeriv_succ (n := 2) (f := fun z ↦ e z t)).symm y)
    rw [hc1, deriv_const_mul_field, ← congrFun (hiter2 _) X]
    exact congrArg (fun v ↦ iteratedDeriv 2 (fun x ↦ deriv U (e x t)) X - κH * v)
      (congrFun (iteratedDeriv_succ (n := 3) (f := fun z ↦ e z t)).symm X)
  linarith [heq1, hiter_sub]

end Papers.arxiv_2610_36198
