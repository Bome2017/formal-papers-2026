module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Mas, Fatma Terzioglu, Ilse C. F.
   Ipsen, "THE ROLE OF FOURIER ANALYSIS IN TWO DIMENSIONAL TOMOGRAPHY", arXiv:2604.18541 (v1),
   https://arxiv.org/abs/2604.18541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral Transforms and Geometry for Two-Dimensional Tomography

This module introduces the core definitions and physical-space properties from Sections 1 and 3 of
Mas, Terzioglu, and Ipsen, *The Role of Fourier Analysis in Two Dimensional Tomography*
(`arXiv:2604.18541v1`):

* The divergent beam transform `dbt` and its fixed-direction specialization `dbtFixed`, together
  with the exponentially damped regularization `regDbtFixed`.
* Linearity and finite-interval reduction for compactly supported attenuations.
* Direct physical-space inversion `-∂_u (dbtFixed u f) = f` via the fundamental theorem of
  calculus for Schwartz and smooth compactly supported functions.
* Smoothness, uniform boundedness, and temperate growth of `dbtFixed u f` for Schwartz data,
  yielding the tempered distribution `dbtDist`.
* The V-line transform `vline`, its fixed-direction form `vlineFixed`, the unit bisector
  `bisectorVec`, and the scaling factor `vlineScale`.

## Main declarations

* `Papers.arxiv_2604_18541.dbt`, `Papers.arxiv_2604_18541.dbtFixed`,
  `Papers.arxiv_2604_18541.regDbtFixed`
* `Papers.arxiv_2604_18541.dbt_eq_intervalIntegral_of_hasCompactSupport`
* `Papers.arxiv_2604_18541.neg_lineDeriv_dbtFixed_eq_of_schwartz`,
  `Papers.arxiv_2604_18541.neg_lineDeriv_dbtFixed_eq_of_hasCompactSupport`
* `Papers.arxiv_2604_18541.dbtFixed_hasTemperateGrowth`,
  `Papers.arxiv_2604_18541.dbtDist`
* `Papers.arxiv_2604_18541.vline`, `Papers.arxiv_2604_18541.vlineFixed`,
  `Papers.arxiv_2604_18541.regVlineFixed`
* `Papers.arxiv_2604_18541.bisectorVec`, `Papers.arxiv_2604_18541.vlineScale`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.18541v1`):
* `\label{DBT_Def}` and Section 1.3: `dbt`, `dbtFixed`,
  `dbt_eq_intervalIntegral_of_hasCompactSupport`, `dbtFixed_linear_comb`.
* `\label{ftoc1}`: `hasLineDerivAt_dbtFixed_of_schwartz`,
  `neg_lineDeriv_dbtFixed_eq_of_schwartz`, `neg_lineDeriv_dbtFixed_eq_of_hasCompactSupport`.
* Section 3 (V-line transform and bisector geometry): `vline`, `vlineFixed`,
  `bisectorVec`, `vlineScale`.
-/

public section

namespace Papers.arxiv_2604_18541

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace SchwartzMap

noncomputable section

section Transforms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The divergent beam transform $\mathcal{X} f(x, \mathbf{u}) = \int_0^\infty f(x + t\mathbf{u})
\,dt$ integrating `f` along the ray starting at `x` in direction `u`. -/
@[expose]
def dbt (f : E → F) (x u : E) : F :=
  ∫ t in Ioi (0 : ℝ), f (x + t • u)

/-- Definitional formula for `dbt`. -/
theorem dbt_def (f : E → F) (x u : E) :
    dbt f x u = ∫ t in Ioi (0 : ℝ), f (x + t • u) := rfl

/-- The fixed-direction divergent beam transform
$\mathcal{X}_{\mathbf{u}} f(x) = \mathcal{X} f(x, \mathbf{u})$. -/
@[expose]
def dbtFixed (u : E) (f : E → F) (x : E) : F :=
  dbt f x u

/-- Definitional formula for `dbtFixed`. -/
theorem dbtFixed_def (u : E) (f : E → F) :
    dbtFixed u f = fun x ↦ ∫ t in Ioi (0 : ℝ), f (x + t • u) := rfl

/-- Application lemma for `dbtFixed`. -/
@[simp]
theorem dbtFixed_apply (u : E) (f : E → F) (x : E) :
    dbtFixed u f x = ∫ t in Ioi (0 : ℝ), f (x + t • u) := rfl

/-- Exponentially regularized fixed-direction divergent beam transform
$\mathcal{X}_{\mathbf{u}}^{\varepsilon} f(x) = \int_0^\infty e^{-\varepsilon t}
f(x + t\mathbf{u})\,dt$. -/
@[expose]
def regDbtFixed (u : E) (ε : ℝ) (f : E → F) (x : E) : F :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-ε * t) • f (x + t • u)

/-- Definitional formula for `regDbtFixed`. -/
theorem regDbtFixed_def (u : E) (ε : ℝ) (f : E → F) :
    regDbtFixed u ε f = fun x ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-ε * t) • f (x + t • u) := rfl

/-- Application lemma for `regDbtFixed`. -/
@[simp]
theorem regDbtFixed_apply (u : E) (ε : ℝ) (f : E → F) (x : E) :
    regDbtFixed u ε f x = ∫ t in Ioi (0 : ℝ), Real.exp (-ε * t) • f (x + t • u) := rfl

/-- The V-line (broken-ray) transform $\mathcal{V} f(x, \mathbf{u}_1, \mathbf{u}_2) =
\mathcal{X} f(x, \mathbf{u}_1) + \mathcal{X} f(x, \mathbf{u}_2)$. -/
@[expose]
def vline (f : E → F) (x u₁ u₂ : E) : F :=
  dbt f x u₁ + dbt f x u₂

/-- Definitional formula for `vline`. -/
theorem vline_def (f : E → F) (x u₁ u₂ : E) :
    vline f x u₁ u₂ = dbt f x u₁ + dbt f x u₂ := rfl

/-- The fixed-direction V-line transform $\mathcal{V}_{\mathbf{u}_1, \mathbf{u}_2} f(x) =
\mathcal{X}_{\mathbf{u}_1} f(x) + \mathcal{X}_{\mathbf{u}_2} f(x)$. -/
@[expose]
def vlineFixed (u₁ u₂ : E) (f : E → F) (x : E) : F :=
  dbtFixed u₁ f x + dbtFixed u₂ f x

/-- Definitional formula for `vlineFixed`. -/
theorem vlineFixed_def (u₁ u₂ : E) (f : E → F) :
    vlineFixed u₁ u₂ f = fun x ↦ dbtFixed u₁ f x + dbtFixed u₂ f x := rfl

/-- Application lemma for `vlineFixed`. -/
@[simp]
theorem vlineFixed_apply (u₁ u₂ : E) (f : E → F) (x : E) :
    vlineFixed u₁ u₂ f x = dbtFixed u₁ f x + dbtFixed u₂ f x := rfl

/-- Exponentially regularized fixed-direction V-line transform. -/
@[expose]
def regVlineFixed (u₁ u₂ : E) (ε : ℝ) (f : E → F) (x : E) : F :=
  regDbtFixed u₁ ε f x + regDbtFixed u₂ ε f x

/-- Definitional formula for `regVlineFixed`. -/
theorem regVlineFixed_def (u₁ u₂ : E) (ε : ℝ) (f : E → F) :
    regVlineFixed u₁ u₂ ε f = fun x ↦ regDbtFixed u₁ ε f x + regDbtFixed u₂ ε f x := rfl

/-- Application lemma for `regVlineFixed`. -/
@[simp]
theorem regVlineFixed_apply (u₁ u₂ : E) (ε : ℝ) (f : E → F) (x : E) :
    regVlineFixed u₁ u₂ ε f x = regDbtFixed u₁ ε f x + regDbtFixed u₂ ε f x := rfl

/-- Compatibility of `dbt` with coercion `ℝ → ℂ`. -/
theorem dbt_ofReal (f : E → ℝ) (x u : E) :
    dbt (fun y ↦ (f y : ℂ)) x u = ((dbt f x u : ℝ) : ℂ) := by
  simp only [dbt_def]
  change (∫ t in Ioi (0 : ℝ), Complex.ofRealLI (f (x + t • u))) =
    Complex.ofRealLI (∫ t in Ioi (0 : ℝ), f (x + t • u))
  exact Complex.ofRealLI.integral_comp_comm (fun t : ℝ ↦ f (x + t • u))

/-- Compatibility of `dbtFixed` with coercion `ℝ → ℂ`. -/
theorem dbtFixed_ofReal (u : E) (f : E → ℝ) (x : E) :
    dbtFixed u (fun y ↦ (f y : ℂ)) x = ((dbtFixed u f x : ℝ) : ℂ) :=
  dbt_ofReal f x u

/-- Compatibility of `regDbtFixed` with coercion `ℝ → ℂ`. -/
theorem regDbtFixed_ofReal (u : E) (ε : ℝ) (f : E → ℝ) (x : E) :
    regDbtFixed u ε (fun y ↦ (f y : ℂ)) x = ((regDbtFixed u ε f x : ℝ) : ℂ) := by
  simp only [regDbtFixed_apply]
  rw [show (fun t : ℝ ↦ Real.exp (-ε * t) • (f (x + t • u) : ℂ)) =
      fun t ↦ Complex.ofRealLI (Real.exp (-ε * t) • f (x + t • u)) by
    ext t; simp [Complex.real_smul]]
  exact Complex.ofRealLI.integral_comp_comm (fun t : ℝ ↦ Real.exp (-ε * t) • f (x + t • u))

/-- Compatibility of `vlineFixed` with coercion `ℝ → ℂ`. -/
theorem vlineFixed_ofReal (u₁ u₂ : E) (f : E → ℝ) (x : E) :
    vlineFixed u₁ u₂ (fun y ↦ (f y : ℂ)) x = ((vlineFixed u₁ u₂ f x : ℝ) : ℂ) := by
  simp only [vlineFixed_apply, dbtFixed_ofReal, Complex.ofReal_add]

/-- Compatibility of `regVlineFixed` with coercion `ℝ → ℂ`. -/
theorem regVlineFixed_ofReal (u₁ u₂ : E) (ε : ℝ) (f : E → ℝ) (x : E) :
    regVlineFixed u₁ u₂ ε (fun y ↦ (f y : ℂ)) x = ((regVlineFixed u₁ u₂ ε f x : ℝ) : ℂ) := by
  simp only [regVlineFixed_apply, regDbtFixed_ofReal, Complex.ofReal_add]

/-- Linearity of `dbtFixed` in the attenuation function. -/
theorem dbtFixed_linear_comb {f g : E → F} (u x : E) (c : ℝ)
    (hf : IntegrableOn (fun t : ℝ ↦ f (x + t • u)) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ g (x + t • u)) (Ioi 0)) :
    dbtFixed u (fun y ↦ c • f y + g y) x = c • dbtFixed u f x + dbtFixed u g x := by
  simp only [dbtFixed_apply]
  exact (integral_add (hf.smul c) hg).trans (by simp [integral_smul])

/-- Linearity of `regDbtFixed` in the attenuation function. -/
theorem regDbtFixed_linear_comb {f g : E → F} (u : E) (ε : ℝ) (x : E) (c : ℝ)
    (hf : IntegrableOn (fun t : ℝ ↦ Real.exp (-ε * t) • f (x + t • u)) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Real.exp (-ε * t) • g (x + t • u)) (Ioi 0)) :
    regDbtFixed u ε (fun y ↦ c • f y + g y) x =
      c • regDbtFixed u ε f x + regDbtFixed u ε g x := by
  simp only [regDbtFixed_apply, smul_add, smul_comm (Real.exp (-ε * _)) c]
  exact (integral_add (hf.smul c) hg).trans (by simp [integral_smul])

/-- Linearity of `vlineFixed` in the attenuation function. -/
theorem vlineFixed_linear_comb {f g : E → F} (u₁ u₂ x : E) (c : ℝ)
    (hf₁ : IntegrableOn (fun t : ℝ ↦ f (x + t • u₁)) (Ioi 0))
    (hg₁ : IntegrableOn (fun t : ℝ ↦ g (x + t • u₁)) (Ioi 0))
    (hf₂ : IntegrableOn (fun t : ℝ ↦ f (x + t • u₂)) (Ioi 0))
    (hg₂ : IntegrableOn (fun t : ℝ ↦ g (x + t • u₂)) (Ioi 0)) :
    vlineFixed u₁ u₂ (fun y ↦ c • f y + g y) x =
      c • vlineFixed u₁ u₂ f x + vlineFixed u₁ u₂ g x := by
  simp only [vlineFixed_apply, dbtFixed_linear_comb u₁ x c hf₁ hg₁,
    dbtFixed_linear_comb u₂ x c hf₂ hg₂, smul_add]
  abel

/-- Along a nonzero direction `u`, points with `t ≥ 0` and `t > (R + M) / ‖u‖` satisfy
`R < ‖x + t • u‖` whenever `‖x‖ ≤ M`. -/
private lemma ray_norm_gt_of_gt {u : E} (hu : u ≠ 0) {R M t : ℝ} (x : E) (hx : ‖x‖ ≤ M)
    (ht0 : 0 ≤ t) (ht : (R + M) / ‖u‖ < t) : R < ‖x + t • u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1 : R + M < t * ‖u‖ := (div_lt_iff₀ hu_pos).mp ht
  have htri : ‖t • u‖ ≤ ‖x + t • u‖ + ‖x‖ := by
    calc ‖t • u‖ = ‖(x + t • u) - x‖ := by congr 1; abel
      _ ≤ ‖x + t • u‖ + ‖x‖ := norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg ht0] at htri
  linarith

/-- For continuous compactly supported `f` and nonzero `u`, the divergent beam integral over
`[0, ∞)` agrees with the finite-interval integral over `[0, L]` for sufficiently large `L`. -/
theorem dbt_eq_intervalIntegral_of_hasCompactSupport {f : E → F} (hc : Continuous f)
    (hf : HasCompactSupport f) {u : E} (hu : u ≠ 0) (x : E) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, dbt f x u = ∫ t in (0 : ℝ)..L, f (x + t • u) := by
  obtain ⟨R, hRpos, hR⟩ := hf.exists_pos_le_norm
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine ⟨(R + ‖x‖) / ‖u‖ + 1, by positivity, fun L hL ↦ ?_⟩
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hvan : ∀ t : ℝ, L < t → f (x + t • u) = 0 := fun t ht ↦
    hR _ (ray_norm_gt_of_gt hu x le_rfl (le_trans hLpos.le ht.le)
      (lt_of_le_of_lt (by linarith) ht)).le
  have hcont_ray : Continuous fun t : ℝ ↦ f (x + t • u) :=
    hc.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ f (x + t • u)) (Ioc 0 L) :=
    hcont_ray.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ f (x + t • u)) (Ioi L) :=
    integrableOn_zero.congr_fun (fun t ht ↦ (hvan t ht).symm) measurableSet_Ioi
  have hzero : ∫ t in Ioi L, f (x + t • u) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hvan t ht
  rw [dbt_def, ← Ioc_union_Ioi_eq_Ioi hLpos.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi,
    hzero, add_zero, intervalIntegral.integral_of_le hLpos.le]

end Transforms

section Bisector

section

variable {E : Type*} [NormedAddCommGroup E]

/-- The scalar factor $c_{\mathbf{u}_1,\mathbf{u}_2} = 1 / \|\mathbf{u}_1 + \mathbf{u}_2\|$ in
the V-line inversion formula. -/
@[expose]
def vlineScale (u₁ u₂ : E) : ℝ :=
  ‖u₁ + u₂‖⁻¹

/-- Definitional formula for `vlineScale`. -/
theorem vlineScale_def (u₁ u₂ : E) :
    vlineScale u₁ u₂ = ‖u₁ + u₂‖⁻¹ := rfl

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized bisector unit vector $\mathbf{v} = (\mathbf{u}_1 + \mathbf{u}_2) /
\|\mathbf{u}_1 + \mathbf{u}_2\|$ appearing in the V-line inversion formula. -/
@[expose]
def bisectorVec (u₁ u₂ : E) : E :=
  ‖u₁ + u₂‖⁻¹ • (u₁ + u₂)

/-- Definitional formula for `bisectorVec`. -/
theorem bisectorVec_def (u₁ u₂ : E) :
    bisectorVec u₁ u₂ = ‖u₁ + u₂‖⁻¹ • (u₁ + u₂) := rfl

/-- When `u₁ + u₂ ≠ 0`, `bisectorVec u₁ u₂` has unit norm. -/
theorem norm_bisectorVec {u₁ u₂ : E} (hne : u₁ + u₂ ≠ 0) :
    ‖bisectorVec u₁ u₂‖ = 1 := by
  rw [bisectorVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- When `u₁ + u₂ ≠ 0`, `bisectorVec u₁ u₂` is nonzero. -/
theorem bisectorVec_ne_zero {u₁ u₂ : E} (hne : u₁ + u₂ ≠ 0) :
    bisectorVec u₁ u₂ ≠ 0 := by
  intro h
  have := norm_bisectorVec hne
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- For unit vectors `u₁, u₂` with `u₁ + u₂ ≠ 0`, `⟪u₁, bisectorVec u₁ u₂⟫ = ‖u₁ + u₂‖ / 2`. -/
theorem inner_left_bisectorVec_eq {u₁ u₂ : E} (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1)
    (hne : u₁ + u₂ ≠ 0) :
    ⟪u₁, bisectorVec u₁ u₂⟫ = ‖u₁ + u₂‖ / 2 := by
  have hnorm_sq : ‖u₁ + u₂‖ ^ 2 = 2 * (1 + ⟪u₁, u₂⟫) := by
    rw [norm_add_sq_real, h₁, h₂]
    ring
  have hne_norm : ‖u₁ + u₂‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [bisectorVec_def, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, h₁, one_pow]
  field_simp [hne_norm]
  linarith [hnorm_sq]

/-- For unit vectors `u₁, u₂` with `u₁ + u₂ ≠ 0`, `⟪u₂, bisectorVec u₁ u₂⟫ = ‖u₁ + u₂‖ / 2`. -/
theorem inner_right_bisectorVec_eq {u₁ u₂ : E} (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1)
    (hne : u₁ + u₂ ≠ 0) :
    ⟪u₂, bisectorVec u₁ u₂⟫ = ‖u₁ + u₂‖ / 2 := by
  have heq : bisectorVec u₁ u₂ = bisectorVec u₂ u₁ := by
    simp [bisectorVec_def, add_comm]
  rw [heq, inner_left_bisectorVec_eq h₂ h₁ (by rwa [add_comm]), add_comm]

/-- For unit vectors `u₁, u₂` with `u₁ + u₂ ≠ 0`, `0 < ⟪u₁, bisectorVec u₁ u₂⟫`. -/
theorem inner_left_bisectorVec_pos {u₁ u₂ : E} (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1)
    (hne : u₁ + u₂ ≠ 0) :
    0 < ⟪u₁, bisectorVec u₁ u₂⟫ := by
  rw [inner_left_bisectorVec_eq h₁ h₂ hne]
  exact half_pos (norm_pos_iff.mpr hne)

/-- For unit vectors `u₁, u₂` with `u₁ + u₂ ≠ 0`, `0 < ⟪u₂, bisectorVec u₁ u₂⟫`. -/
theorem inner_right_bisectorVec_pos {u₁ u₂ : E} (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1)
    (hne : u₁ + u₂ ≠ 0) :
    0 < ⟪u₂, bisectorVec u₁ u₂⟫ := by
  rw [inner_right_bisectorVec_eq h₁ h₂ hne]
  exact half_pos (norm_pos_iff.mpr hne)

end Bisector

section CompactRaySupport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

/-- Continuous compactly supported functions are integrable along any nonzero ray. -/
theorem integrableOn_ray_of_hasCompactSupport {f : E → F} (hc : Continuous f)
    (hf : HasCompactSupport f) {u : E} (hu : u ≠ 0) (x : E) :
    IntegrableOn (fun t : ℝ ↦ f (x + t • u)) (Ioi 0) := by
  obtain ⟨R, _, hR⟩ := hf.exists_pos_le_norm
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set L : ℝ := (R + ‖x‖) / ‖u‖ + 1
  have hLpos : 0 < L := by positivity
  have hvan : ∀ t : ℝ, L < t → f (x + t • u) = 0 := fun t ht ↦
    hR _ (ray_norm_gt_of_gt hu x le_rfl (le_trans hLpos.le ht.le)
      (lt_of_le_of_lt (by linarith) ht)).le
  have hcont_ray : Continuous fun t : ℝ ↦ f (x + t • u) :=
    hc.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hIoc : IntegrableOn (fun t : ℝ ↦ f (x + t • u)) (Ioc 0 L) :=
    hcont_ray.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun t : ℝ ↦ f (x + t • u)) (Ioi L) :=
    integrableOn_zero.congr_fun (fun t ht ↦ (hvan t ht).symm) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hLpos.le]
  exact hIoc.union hIoi

end CompactRaySupport

section ShiftQuadMajorant

variable {E : Type*} [NormedAddCommGroup E]

/-- Integrability over `ℝ` of the shifted inverse quadratic majorant. -/
private lemma integrable_inv_one_add_shift_sq {u : E} (hu : u ≠ 0) (a : ℝ) :
    Integrable (fun t : ℝ ↦ (1 + (t * ‖u‖ + a) ^ 2)⁻¹) := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hbase : Integrable (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) := integrable_inv_one_add_sq
  have hcomp := (hbase.comp_add_right a).comp_mul_left' hun.ne'
  simpa [mul_comm ‖u‖ _] using hcomp

/-- Exact integral of the shifted inverse quadratic majorant. -/
private lemma integral_inv_one_add_shift_sq {u : E} (hu : u ≠ 0) (a : ℝ) :
    ∫ t : ℝ, (1 + (t * ‖u‖ + a) ^ 2)⁻¹ = Real.pi / ‖u‖ := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1 : (∫ t : ℝ, (1 + (t * ‖u‖ + a) ^ 2)⁻¹) =
      ∫ t : ℝ, (1 + (‖u‖ * t + a) ^ 2)⁻¹ := by
    simp_rw [mul_comm _ ‖u‖]
  rw [h1, Measure.integral_comp_mul_left (fun s : ℝ ↦ (1 + (s + a) ^ 2)⁻¹) ‖u‖,
    integral_add_right_eq_self (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) a,
    integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (inv_pos.mpr hun),
    mul_comm, ← div_eq_mul_inv]

end ShiftQuadMajorant

section RayBounds

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Orthogonal lower bound along a ray: decomposing `x` along `u ≠ 0` gives
`(t * ‖u‖ + ⟪x, u⟫ / ‖u‖) ^ 2 ≤ ‖x + t • u‖ ^ 2`. -/
theorem shift_sq_le_norm_add_smul_sq {u : E} (hu : u ≠ 0) (x : E) (t : ℝ) :
    (t * ‖u‖ + ⟪x, u⟫ / ‖u‖) ^ 2 ≤ ‖x + t • u‖ ^ 2 := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set c : ℝ := t + ⟪x, u⟫ / ‖u‖ ^ 2
  set xPerp : E := x - (⟪x, u⟫ / ‖u‖ ^ 2) • u
  have hdecomp : x + t • u = xPerp + c • u := by
    simp only [xPerp, c, add_smul]
    abel
  have horth : ⟪xPerp, c • u⟫ = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
      starRingEnd_apply, star_trivial]
    field_simp [hun.ne']
    ring
  have hpyth : ‖x + t • u‖ ^ 2 = ‖xPerp‖ ^ 2 + ‖c • u‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, horth]
    ring
  have hnorm_cu : ‖c • u‖ ^ 2 = (t * ‖u‖ + ⟪x, u⟫ / ‖u‖) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hc : c * ‖u‖ = t * ‖u‖ + ⟪x, u⟫ / ‖u‖ := by
      simp only [c]
      field_simp [hun.ne']
    rw [← mul_pow, hc]
  linarith [sq_nonneg ‖xPerp‖, hpyth, hnorm_cu]

/-- Uniformly integrable quadratic majorant for a Schwartz function along any ray. -/
theorem norm_schwartz_ray_le (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) (x : E) (t : ℝ) :
    ‖f (x + t • u)‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) *
        (1 + (t * ‖u‖ + ⟪x, u⟫ / ‖u‖) ^ 2)⁻¹ := by
  set S : ℝ := SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f
  have h0 := SchwartzMap.norm_le_seminorm ℝ f (x + t • u)
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ f 2 (x + t • u)
  have h1 : (1 + ‖x + t • u‖ ^ 2) * ‖f (x + t • u)‖ ≤ S := by
    rw [add_mul, one_mul]
    exact add_le_add h0 h2
  have hden : 1 + (t * ‖u‖ + ⟪x, u⟫ / ‖u‖) ^ 2 ≤ 1 + ‖x + t • u‖ ^ 2 := by
    linarith [shift_sq_le_norm_add_smul_sq hu x t]
  have hpos : 0 < 1 + (t * ‖u‖ + ⟪x, u⟫ / ‖u‖) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc
    ‖f (x + t • u)‖ * (1 + (t * ‖u‖ + ⟪x, u⟫ / ‖u‖) ^ 2)
      ≤ ‖f (x + t • u)‖ * (1 + ‖x + t • u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hden (norm_nonneg _)
    _ = (1 + ‖x + t • u‖ ^ 2) * ‖f (x + t • u)‖ := mul_comm _ _
    _ ≤ S := h1

/-- A Schwartz function `f` is integrable along the entire line `t ↦ f (x + t • u)` when `u ≠ 0`. -/
theorem integrable_ray_of_schwartz (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) (x : E) :
    Integrable (fun t : ℝ ↦ f (x + t • u)) := by
  have hcont : Continuous fun t : ℝ ↦ f (x + t • u) :=
    f.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact ((integrable_inv_one_add_shift_sq hu (⟪x, u⟫ / ‖u‖)).const_mul
    (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f)).mono'
    hcont.aestronglyMeasurable (.of_forall fun t ↦ norm_schwartz_ray_le f hu x t)

/-- A Schwartz function `f` is integrable along the ray `(0, ∞)` when `u ≠ 0`. -/
theorem integrableOn_ray_of_schwartz (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) (x : E) :
    IntegrableOn (fun t : ℝ ↦ f (x + t • u)) (Ioi 0) :=
  (integrable_ray_of_schwartz f hu x).integrableOn

/-- For `ε > 0`, `t ↦ exp (-ε * t) • f (x + t • u)` is integrable on `(0, ∞)` for any
Schwartz function `f`. -/
theorem integrableOn_exp_ray_of_schwartz (f : 𝓢(E, F)) (u : E) {ε : ℝ} (hε : 0 < ε) (x : E) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-ε * t) • f (x + t • u)) (Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦ Real.exp (-ε * t) • f (x + t • u) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (f.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hexp : IntegrableOn (fun t : ℝ ↦ SchwartzMap.seminorm ℝ 0 0 f * Real.exp (-ε * t))
      (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (b := ε) hε).const_mul (SchwartzMap.seminorm ℝ 0 0 f)
  refine hexp.mono' hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ f _) (Real.exp_nonneg _)

/-- Uniform pointwise bound on `dbtFixed u f x` independent of `x` for Schwartz `f` and `u ≠ 0`. -/
theorem norm_dbtFixed_le_of_schwartz (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) (x : E) :
    ‖dbtFixed u f x‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) * (Real.pi / ‖u‖) := by
  calc
    ‖dbtFixed u f x‖ = ‖∫ t in Ioi (0 : ℝ), f (x + t • u)‖ := rfl
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖f (x + t • u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, ‖f (x + t • u)‖ :=
        setIntegral_le_integral (integrable_ray_of_schwartz f hu x).norm
          (.of_forall fun _ ↦ norm_nonneg _)
    _ ≤ ∫ t : ℝ, (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) *
          (1 + (t * ‖u‖ + ⟪x, u⟫ / ‖u‖) ^ 2)⁻¹ := by
        refine integral_mono (integrable_ray_of_schwartz f hu x).norm ?_
          fun t ↦ norm_schwartz_ray_le f hu x t
        exact (integrable_inv_one_add_shift_sq hu _).const_mul _
    _ = (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) * (Real.pi / ‖u‖) := by
        rw [integral_const_mul, integral_inv_one_add_shift_sq hu]

/-- Uniform pointwise bound on `regDbtFixed u ε f x` independent of `x` for `ε > 0`. -/
theorem norm_regDbtFixed_le_of_schwartz (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) {ε : ℝ}
    (hε : 0 < ε) (x : E) :
    ‖regDbtFixed u ε f x‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) * (Real.pi / ‖u‖) := by
  calc
    ‖regDbtFixed u ε f x‖
      = ‖∫ t in Ioi (0 : ℝ), Real.exp (-ε * t) • f (x + t • u)‖ := rfl
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-ε * t) • f (x + t • u)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖f (x + t • u)‖ := by
        refine setIntegral_mono_on ?_ (integrableOn_ray_of_schwartz f hu x).norm
          measurableSet_Ioi fun t ht ↦ ?_
        · exact (integrableOn_exp_ray_of_schwartz f u hε x).norm
        · rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          have hexp : Real.exp (-ε * t) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [show 0 < t from ht]
          exact mul_le_of_le_one_left (norm_nonneg _) hexp
    _ ≤ ∫ t : ℝ, ‖f (x + t • u)‖ :=
        setIntegral_le_integral (integrable_ray_of_schwartz f hu x).norm
          (.of_forall fun _ ↦ norm_nonneg _)
    _ ≤ ∫ t : ℝ, (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) *
          (1 + (t * ‖u‖ + ⟪x, u⟫ / ‖u‖) ^ 2)⁻¹ := by
        refine integral_mono (integrable_ray_of_schwartz f hu x).norm
          ((integrable_inv_one_add_shift_sq hu _).const_mul _)
          fun t ↦ norm_schwartz_ray_le f hu x t
    _ = (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) * (Real.pi / ‖u‖) := by
        rw [integral_const_mul, integral_inv_one_add_shift_sq hu]

end RayBounds

section DirectInversion

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform ray-tail bound on `ball x₀ 1` for a Schwartz function. -/
private lemma schwartz_ray_ball_bound (g : 𝓢(E, F)) {u : E} (hu : u ≠ 0) (x₀ : E) :
    ∃ (B : ℝ → ℝ), IntegrableOn B (Ioi 0) ∧
      ∀ x ∈ Metric.ball x₀ 1, ∀ t ∈ Ioi (0 : ℝ), ‖g (x + t • u)‖ ≤ B t := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set T₀ : ℝ := max 1 (2 * (‖x₀‖ + 1) / ‖u‖)
  have hT₀_ge : 1 ≤ T₀ := le_max_left _ _
  set M₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 g
  set M₂ : ℝ := 8 / ‖u‖ ^ 2 * SchwartzMap.seminorm ℝ 2 0 g
  let B : ℝ → ℝ := fun t ↦ (Ioc 0 T₀).indicator (fun _ ↦ M₀) t + M₂ * (1 + t ^ 2)⁻¹
  refine ⟨B, ?_, fun x hx t ht ↦ ?_⟩
  · have h1 : IntegrableOn ((Ioc 0 T₀).indicator (fun _ ↦ M₀)) (Ioi 0) :=
      (integrableOn_const (C := M₀) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
        measurableSet_Ioc |>.integrableOn
    have h2 : IntegrableOn (fun t : ℝ ↦ M₂ * (1 + t ^ 2)⁻¹) (Ioi 0) :=
      (integrable_inv_one_add_sq.const_mul M₂).integrableOn
    exact h1.add h2
  · have ht_pos : 0 < t := ht
    have hnorm_x : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have hdist : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₀‖ := by linarith
        _ = ‖x₀‖ + 1 := add_comm _ _
    by_cases ht_le : t ≤ T₀
    · have hmem : t ∈ Ioc 0 T₀ := ⟨ht_pos, ht_le⟩
      have hnonneg : 0 ≤ M₂ * (1 + t ^ 2)⁻¹ := by positivity
      calc ‖g (x + t • u)‖ ≤ M₀ := SchwartzMap.norm_le_seminorm ℝ g _
        _ = (Ioc 0 T₀).indicator (fun _ ↦ M₀) t := (indicator_of_mem hmem (fun _ ↦ M₀)).symm
        _ ≤ B t := le_add_of_nonneg_right hnonneg
    · push Not at ht_le
      have hT : 2 * (‖x₀‖ + 1) / ‖u‖ < t := lt_of_le_of_lt (le_max_right _ _) ht_le
      have htu : 2 * (‖x₀‖ + 1) < t * ‖u‖ := (div_lt_iff₀ hun).mp hT
      have hnorm_xtu : t * ‖u‖ / 2 ≤ ‖x + t • u‖ := by
        have h0 : ‖t • u‖ ≤ ‖x + t • u‖ + ‖x‖ := by
          calc ‖t • u‖ = ‖(x + t • u) - x‖ := by congr 1; abel
            _ ≤ ‖x + t • u‖ + ‖x‖ := norm_sub_le _ _
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at h0
        linarith
      have h2_norm := SchwartzMap.norm_pow_mul_le_seminorm ℝ g 2 (x + t • u)
      have hsq : (t * ‖u‖ / 2) ^ 2 * ‖g (x + t • u)‖ ≤ SchwartzMap.seminorm ℝ 2 0 g := by
        calc (t * ‖u‖ / 2) ^ 2 * ‖g (x + t • u)‖
          _ ≤ ‖x + t • u‖ ^ 2 * ‖g (x + t • u)‖ := by gcongr
          _ ≤ SchwartzMap.seminorm ℝ 2 0 g := h2_norm
      have hge1 : 1 ≤ t := le_trans hT₀_ge ht_le.le
      have htu_pos : 0 < (t * ‖u‖ / 2) ^ 2 := by positivity
      have hle_t2 : (1 + t ^ 2) * (‖u‖ ^ 2 / 8) ≤ (t * ‖u‖ / 2) ^ 2 := by
        have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ hge1
        have h1 : 1 + t ^ 2 ≤ 2 * t ^ 2 := by linarith
        calc (1 + t ^ 2) * (‖u‖ ^ 2 / 8)
          _ ≤ (2 * t ^ 2) * (‖u‖ ^ 2 / 8) := by gcongr
          _ = (t * ‖u‖ / 2) ^ 2 := by ring
      have hbound2 : ‖g (x + t • u)‖ ≤ M₂ * (1 + t ^ 2)⁻¹ := by
        have hpos_m : 0 < (1 + t ^ 2) * (‖u‖ ^ 2 / 8) := by positivity
        calc ‖g (x + t • u)‖
          _ ≤ SchwartzMap.seminorm ℝ 2 0 g / (t * ‖u‖ / 2) ^ 2 :=
              (le_div_iff₀ htu_pos).mpr (by linarith)
          _ ≤ SchwartzMap.seminorm ℝ 2 0 g / ((1 + t ^ 2) * (‖u‖ ^ 2 / 8)) := by gcongr
          _ = M₂ * (1 + t ^ 2)⁻¹ := by
              simp only [M₂, div_eq_mul_inv, mul_inv]
              ring
      have hnonneg : 0 ≤ (Ioc 0 T₀).indicator (fun _ ↦ M₀) t := by
        rw [indicator_of_notMem (s := Ioc 0 T₀) (fun h ↦ ht_le.not_ge h.2)]
      exact hbound2.trans (le_add_of_nonneg_left hnonneg)

/-- Fréchet differentiability of `dbtFixed u f` for any Schwartz function `f` and `u ≠ 0`:
`HasFDerivAt (dbtFixed u f) (dbtFixed u (fderivCLM ℝ E F f) x) x`. -/
theorem hasFDerivAt_dbtFixed_of_schwartz (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) (x₀ : E) :
    HasFDerivAt (dbtFixed u f) (dbtFixed u (SchwartzMap.fderivCLM ℝ E F f) x₀) x₀ := by
  let g := SchwartzMap.fderivCLM ℝ E F f
  obtain ⟨B, hB_int, hB⟩ := schwartz_ray_ball_bound g hu x₀
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun t : ℝ ↦ f (x + t • u)) (volume.restrict (Ioi 0)) :=
    .of_forall fun x ↦
      (f.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).aestronglyMeasurable
  have hF_int : Integrable (fun t : ℝ ↦ f (x₀ + t • u)) (volume.restrict (Ioi 0)) :=
    integrableOn_ray_of_schwartz f hu x₀
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ g (x₀ + t • u)) (volume.restrict (Ioi 0)) :=
    (g.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ Metric.ball x₀ 1,
      ‖g (x + t • u)‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    exact hB x hx t ht
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun y : E ↦ f (y + t • u)) (g (x + t • u)) x := by
    filter_upwards with t x _
    have hadd : HasFDerivAt (fun y : E ↦ y + t • u) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).add_const (t • u)
    exact ((f.hasFDerivAt (x + t • u)).comp x hadd).congr_fderiv
      (by simp [g, ContinuousLinearMap.comp_id])
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
    hF_meas hF_int hF'_meas h_bound hB_int h_diff

/-- Fréchet derivative of `dbtFixed u f` equals `dbtFixed u (fderivCLM ℝ E F f)`. -/
theorem fderiv_dbtFixed_of_schwartz (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) :
    fderiv ℝ (dbtFixed u f) = dbtFixed u (SchwartzMap.fderivCLM ℝ E F f) := by
  ext x₀ : 1
  exact (hasFDerivAt_dbtFixed_of_schwartz f hu x₀).fderiv

end

/-- `dbtFixed u f` is `C^n` for stabilized codomain universe `max u₁ u₂`. -/
private lemma dbtFixed_contDiff_nat_aux.{u₁, u₂} {E : Type u₁} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ∀ (n : ℕ) {G : Type (max u₁ u₂)} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (f : 𝓢(E, G)) {u : E}, u ≠ 0 → ContDiff ℝ (n : ℕ) (dbtFixed u f) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ _ f u hu
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_dbtFixed_of_schwartz f hu x).differentiableAt.continuousAt
  | succ n ih =>
    intro G _ _ _ f u hu
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_dbtFixed_of_schwartz f hu x).differentiableAt,
      by simp, ?_⟩
    rw [fderiv_dbtFixed_of_schwartz f hu]
    exact ih (SchwartzMap.fderivCLM ℝ E G f) hu

/-- `dbtFixed u f` is `C^n` for every `n : ℕ`, Schwartz `f`, and `u ≠ 0`. -/
theorem dbtFixed_contDiff_nat {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (n : ℕ) (f : 𝓢(E, F)) {u : E}
    (hu : u ≠ 0) :
    ContDiff ℝ (n : ℕ) (dbtFixed u f) := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_dbtFixed_of_schwartz f hu x).differentiableAt.continuousAt
  | succ n =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_dbtFixed_of_schwartz f hu x).differentiableAt,
      by simp, ?_⟩
    rw [fderiv_dbtFixed_of_schwartz f hu]
    exact dbtFixed_contDiff_nat_aux n (SchwartzMap.fderivCLM ℝ E F f) hu

/-- Polynomial bound on `iteratedFDeriv ℝ n (dbtFixed u g)` with `G` stabilized in universe
`max u₁ u₂` so `E →L[ℝ] G` remains in the same universe across induction steps. -/
private lemma dbtFixed_iteratedFDeriv_bound.{u₁, u₂} {E : Type u₁} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ∀ (n : ℕ) {G : Type (max u₁ u₂)} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (g : 𝓢(E, G)) {u : E}, u ≠ 0 →
      ∃ k : ℕ, ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ n (dbtFixed u g) x‖ ≤ C * (1 + ‖x‖) ^ k := by
  intro n
  induction n with
  | zero =>
    intro G _ _ _ g u hu
    refine ⟨0, (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 2 0 g) * (Real.pi / ‖u‖),
      fun x ↦ ?_⟩
    simpa [norm_iteratedFDeriv_zero] using norm_dbtFixed_le_of_schwartz g hu x
  | succ n ih =>
    intro G _ _ _ g u hu
    obtain ⟨k, C, hC⟩ := ih (SchwartzMap.fderivCLM ℝ E G g) hu
    refine ⟨k, C, fun x ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, fderiv_dbtFixed_of_schwartz g hu]
    exact hC x

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `dbtFixed u f` has `Function.HasTemperateGrowth` for every Schwartz function `f` and `u ≠ 0`. -/
theorem dbtFixed_hasTemperateGrowth (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) :
    (dbtFixed u f).HasTemperateGrowth := by
  have hsmooth : ContDiff ℝ ∞ (dbtFixed u f) := by
    rw [contDiff_infty]
    intro n
    exact dbtFixed_contDiff_nat n f hu
  refine ⟨hsmooth, ?_⟩
  intro n
  cases n with
  | zero =>
    refine ⟨0, (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) * (Real.pi / ‖u‖),
      fun x ↦ ?_⟩
    simpa [norm_iteratedFDeriv_zero] using norm_dbtFixed_le_of_schwartz f hu x
  | succ n =>
    obtain ⟨k, C, hC⟩ := dbtFixed_iteratedFDeriv_bound n (SchwartzMap.fderivCLM ℝ E F f) hu
    refine ⟨k, C, fun x ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, fderiv_dbtFixed_of_schwartz f hu]
    exact hC x

/-- **Direct FTC inversion (`\label{ftoc1}`)**: for Schwartz `f` and `u ≠ 0`, `dbtFixed u f` has
directional derivative `-f x` along `u`. -/
theorem hasLineDerivAt_dbtFixed_of_schwartz (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) (x : E) :
    HasLineDerivAt ℝ (dbtFixed u f) (-f x) x u := by
  have hfderiv := (hasFDerivAt_dbtFixed_of_schwartz f hu x).hasLineDerivAt u
  have hray_int : IntegrableOn (fun t : ℝ ↦ fderiv ℝ f (x + t • u) u) (Ioi 0) := by
    have heq : (fun t : ℝ ↦ fderiv ℝ f (x + t • u) u) =
        fun t ↦ (LineDeriv.lineDerivOp u f) (x + t • u) := by
      ext t
      exact (SchwartzMap.lineDerivOp_apply_eq_fderiv u f (x + t • u)).symm
    rw [heq]
    exact integrableOn_ray_of_schwartz (LineDeriv.lineDerivOp u f) hu x
  have hray_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ f (x + s • u)) (fderiv ℝ f (x + t • u) u) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x
    exact (f.hasFDerivAt (x + t • u)).comp_hasDerivAt t hline
  have htend : Tendsto (fun t : ℝ ↦ f (x + t • u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj : Tendsto (fun t : ℝ ↦ (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) *
        (1 + (t * ‖u‖ + ⟪x, u⟫ / ‖u‖) ^ 2)⁻¹) atTop (𝓝 0) := by
      have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hlin : Tendsto (fun t : ℝ ↦ t * ‖u‖ + ⟪x, u⟫ / ‖u‖) atTop atTop :=
        (tendsto_id.atTop_mul_const hun).atTop_add tendsto_const_nhds
      have hsq : Tendsto (fun t : ℝ ↦ 1 + (t * ‖u‖ + ⟪x, u⟫ / ‖u‖) ^ 2) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num) |>.comp hlin)
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsq)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun _ ↦ norm_nonneg _) (fun t ↦ norm_schwartz_ray_le f hu x t)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hray_deriv hray_int htend
  have heval : (∫ t in Ioi (0 : ℝ), fderiv ℝ f (x + t • u)) u = -f x := by
    rw [ContinuousLinearMap.integral_apply]
    · simpa [zero_sub] using hftc
    · exact integrableOn_ray_of_schwartz (SchwartzMap.fderivCLM ℝ E F f) hu x
  simpa [dbtFixed_apply, heval] using hfderiv

/-- **Direct FTC inversion (`\label{ftoc1}`)**: `-lineDeriv ℝ (dbtFixed u f) x u = f x` for
Schwartz `f` and `u ≠ 0`. -/
theorem neg_lineDeriv_dbtFixed_eq_of_schwartz (f : 𝓢(E, F)) {u : E} (hu : u ≠ 0) (x : E) :
    -lineDeriv ℝ (dbtFixed u f) x u = f x := by
  rw [(hasLineDerivAt_dbtFixed_of_schwartz f hu x).lineDeriv, neg_neg]

/-- **Direct FTC inversion (`\label{ftoc1}`)**: `-lineDeriv ℝ (dbtFixed u f) x u = f x` for
smooth (`C^1`) compactly supported `f` and `u ≠ 0`. -/
theorem neg_lineDeriv_dbtFixed_eq_of_hasCompactSupport {f : E → F}
    (hc : ContDiff ℝ 1 f) (hf : HasCompactSupport f) {u : E} (hu : u ≠ 0) (x₀ : E) :
    -lineDeriv ℝ (dbtFixed u f) x₀ u = f x₀ := by
  obtain ⟨R, _, hR⟩ := hf.exists_pos_le_norm
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set L₀ : ℝ := (R + (‖x₀‖ + 1)) / ‖u‖ + 1
  have hL₀_pos : 0 < L₀ := by positivity
  have hf_diff : Differentiable ℝ f := hc.differentiable one_ne_zero
  obtain ⟨M, hM⟩ :=
    (hc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hf.fderiv ℝ)
  let B : ℝ → ℝ := (Ioc 0 L₀).indicator (fun _ ↦ max M 0)
  have hB_int : IntegrableOn B (Ioi 0) :=
    (integrableOn_const (C := max M 0) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc |>.integrableOn
  have hvan : ∀ x ∈ Metric.ball x₀ 1, ∀ t : ℝ, L₀ < t →
      f (x + t • u) = 0 ∧ fderiv ℝ f (x + t • u) = 0 := by
    intro x hx t ht
    have hnorm_x : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have hdist : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₀‖ := by linarith
        _ = ‖x₀‖ + 1 := add_comm _ _
    have hgt : R < ‖x + t • u‖ :=
      ray_norm_gt_of_gt hu x hnorm_x (le_trans hL₀_pos.le ht.le) (lt_of_le_of_lt (by linarith) ht)
    have hf0 : f (x + t • u) = 0 := hR _ hgt.le
    have hfderiv0 : fderiv ℝ f (x + t • u) = 0 := by
      have hnhds : f =ᶠ[𝓝 (x + t • u)] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        exact hR _ (le_of_lt hy)
      rw [hnhds.fderiv_eq]
      simp
    exact ⟨hf0, hfderiv0⟩
  have hfderiv_int : IntegrableOn (fun t : ℝ ↦ fderiv ℝ f (x₀ + t • u)) (Ioi 0) := by
    have hcont : Continuous fun t : ℝ ↦ fderiv ℝ f (x₀ + t • u) :=
      (hc.continuous_fderiv one_ne_zero).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    refine hB_int.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases ht_le : t ≤ L₀
    · dsimp only [B]
      rw [indicator_of_mem (show t ∈ Ioc 0 L₀ from ⟨ht, ht_le⟩)]
      exact (hM _).trans (le_max_left _ _)
    · push Not at ht_le
      rw [(hvan x₀ (Metric.mem_ball_self one_pos) t ht_le).2, norm_zero]
      dsimp only [B]
      rw [indicator_of_notMem (s := Ioc 0 L₀) (fun h ↦ ht_le.not_ge h.2)]
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun t : ℝ ↦ f (x + t • u)) (volume.restrict (Ioi 0)) :=
    .of_forall fun x ↦
      (hc.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).aestronglyMeasurable
  have hF_int : Integrable (fun t : ℝ ↦ f (x₀ + t • u)) (volume.restrict (Ioi 0)) :=
    integrableOn_ray_of_hasCompactSupport hc.continuous hf hu x₀
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ x ∈ Metric.ball x₀ 1,
      ‖fderiv ℝ f (x + t • u)‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    by_cases ht_le : t ≤ L₀
    · dsimp only [B]
      rw [indicator_of_mem (show t ∈ Ioc 0 L₀ from ⟨ht, ht_le⟩)]
      exact (hM _).trans (le_max_left _ _)
    · push Not at ht_le
      rw [(hvan x hx t ht_le).2, norm_zero]
      dsimp only [B]
      rw [indicator_of_notMem (s := Ioc 0 L₀) (fun h ↦ ht_le.not_ge h.2)]
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun y : E ↦ f (y + t • u)) (fderiv ℝ f (x + t • u)) x := by
    filter_upwards with t x _
    have hadd : HasFDerivAt (fun y : E ↦ y + t • u) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).add_const (t • u)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      (hf_diff (x + t • u)).hasFDerivAt.comp x hadd
  have hfderiv_dbt := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x₀ one_pos) hF_meas hF_int hfderiv_int.aestronglyMeasurable
    h_bound hB_int h_diff
  have hline := hfderiv_dbt.hasLineDerivAt u
  have hray_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ f (x₀ + s • u)) (fderiv ℝ f (x₀ + t • u) u) t := by
    intro t _
    have hline_t : HasDerivAt (fun s : ℝ ↦ x₀ + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x₀
    simpa only [Function.comp_def] using
      (hf_diff (x₀ + t • u)).hasFDerivAt.comp_hasDerivAt t hline_t
  have hray_int_u : IntegrableOn (fun t : ℝ ↦ fderiv ℝ f (x₀ + t • u) u) (Ioi 0) :=
    (ContinuousLinearMap.apply ℝ F u).integrable_comp hfderiv_int
  have htend : Tendsto (fun t : ℝ ↦ f (x₀ + t • u)) atTop (𝓝 0) := by
    refine tendsto_atTop_of_eventually_const (i₀ := L₀ + 1) fun t ht ↦ ?_
    exact (hvan x₀ (Metric.mem_ball_self one_pos) t (by linarith)).1
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hray_deriv hray_int_u htend
  have heval : (∫ t in Ioi (0 : ℝ), fderiv ℝ f (x₀ + t • u)) u = -f x₀ := by
    rw [ContinuousLinearMap.integral_apply hfderiv_int]
    simpa [zero_sub] using hftc
  have hline' : HasLineDerivAt ℝ (dbtFixed u f) (-f x₀) x₀ u := by
    simpa [dbtFixed_def, heval] using hline
  rw [hline'.lineDeriv, neg_neg]

end

end DirectInversion

section TemperedEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The fixed-direction divergent beam transform of a complex Schwartz function `f` in direction
`u ≠ 0` viewed as a tempered distribution in `𝓢'(E, ℂ)`. -/
@[expose]
def dbtDist (u : E) (hu : u ≠ 0) (f : 𝓢(E, ℂ)) : 𝓢'(E, ℂ) :=
  (dbtFixed_hasTemperateGrowth f hu).toTemperedDistribution volume

/-- Definitional formula for `dbtDist`. -/
theorem dbtDist_def (u : E) (hu : u ≠ 0) (f : 𝓢(E, ℂ)) :
    dbtDist u hu f = (dbtFixed_hasTemperateGrowth f hu).toTemperedDistribution volume := rfl

/-- Evaluation of `dbtDist u hu f` on a Schwartz test function `φ`. -/
@[simp]
theorem dbtDist_apply (u : E) (hu : u ≠ 0) (f φ : 𝓢(E, ℂ)) :
    dbtDist u hu f φ = ∫ x : E, φ x * dbtFixed u f x := by
  simp [dbtDist_def, Function.HasTemperateGrowth.toTemperedDistribution_apply]

/-- The fixed-direction V-line transform of a complex Schwartz function `f` in directions
`u₁ ≠ 0`, `u₂ ≠ 0` viewed as a tempered distribution in `𝓢'(E, ℂ)`. -/
@[expose]
def vlineDist (u₁ u₂ : E) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (f : 𝓢(E, ℂ)) : 𝓢'(E, ℂ) :=
  dbtDist u₁ hu₁ f + dbtDist u₂ hu₂ f

/-- Definitional formula for `vlineDist`. -/
theorem vlineDist_def (u₁ u₂ : E) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (f : 𝓢(E, ℂ)) :
    vlineDist u₁ u₂ hu₁ hu₂ f = dbtDist u₁ hu₁ f + dbtDist u₂ hu₂ f := rfl

/-- Evaluation of `vlineDist` on a Schwartz test function `φ`. -/
@[simp]
theorem vlineDist_apply (u₁ u₂ : E) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (f φ : 𝓢(E, ℂ)) :
    vlineDist u₁ u₂ hu₁ hu₂ f φ = ∫ x : E, φ x * vlineFixed u₁ u₂ f x := by
  simp only [vlineDist_def, add_apply, dbtDist_apply, vlineFixed_apply, mul_add]
  have hint (v : E) (hv : v ≠ 0) : Integrable fun x : E ↦ φ x * dbtFixed v f x := by
    have hb : ∃ C : ℝ, ∀ x : E, ‖dbtFixed v f x‖ ≤ C :=
      ⟨_, norm_dbtFixed_le_of_schwartz f hv⟩
    obtain ⟨C, hC⟩ := hb
    have hcont : Continuous fun x : E ↦ dbtFixed v f x :=
      (dbtFixed_hasTemperateGrowth f hv).1.continuous
    exact (φ.integrable.norm.const_mul C).mono'
      (φ.continuous.mul hcont).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  rw [← integral_add (hint u₁ hu₁) (hint u₂ hu₂)]

end TemperedEmbedding

end

end Papers.arxiv_2604_18541
