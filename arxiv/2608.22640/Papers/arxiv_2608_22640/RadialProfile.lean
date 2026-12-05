module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_22640.MonodKinetics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Radial Nutrient Concentration Profile

Steady-state radial nutrient concentration profile on a circular bacterial colony disk of radius
`R > 0`, harmonic elimination of radial pressure, and existence, uniqueness, `C^∞((0, R]) ∩ C^2`
regularity, strict positivity, and radial monotonicity of the nonnegative solution
(`arXiv:2608.22640v1`).

## Main declarations

* `eq_const_of_deriv_mul_deriv_eq_zero`, `pressure_eq_sub_of_radial_harmonic`: harmonic elimination
  of radial pressure `p = c₀ - c` and boundary flux relation `-p'(R) = c'(R)`.
* `IsRadialSteadySol`, `IsRadialPressureCoupledSol`, `isRadialPressureCoupledSol_iff`: steady-state
  radial nutrient boundary-value problem and equivalence with the coupled nutrient-pressure system.
* `isRadialSteadySol_unique`, `radialSteadySol`, `exists_unique_isRadialSteadySol`: canonical
  nonnegative radial steady profile, uniqueness, `C^∞((0, R]) ∩ C^2([0, R])` regularity, strict
  positivity `0 < c_R(r) < c₀`, and strict radial monotonicity `c_R'(r) > 0`.

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  - Section 4.1 (`\label{vfbp2d-nondim}`, lines 3384–3412):
    `eq_const_of_deriv_mul_deriv_eq_zero`, `pressure_eq_sub_of_radial_harmonic`,
    `IsRadialPressureCoupledSol`, `isRadialPressureCoupledSol_iff`,
    `neg_derivWithin_pressure_eq_of_coupled`.
  - Section 4.3 (`\label{eq:radial-simple}`, lines
    3541–3733): `IsRadialSteadySol`, `isRadialSteadySol_unique`, `radialSteadySol`,
    `isRadialSteadySol_radialSteadySol`, `exists_unique_isRadialSteadySol`,
    `contDiffOn_radialSteadySol_Ioc`, `contDiffOn_radialSteadySol_Icc`,
    `radialSteadySol_bounds_Ioo`, `deriv_radialSteadySol_pos`,
    `radius_mul_derivWithin_radialSteadySol_eq_integral`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff NNReal

namespace Papers.arxiv_2608_22640

/-! ### Harmonic elimination of radial pressure and radial steady-state BVP -/

private lemma eq_const_of_deriv_eq_zero_on_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x = f y := by
  intro x hx y hy; wlog! hxy : x ≤ y generalizing x y; · exact (this y hy x hx hxy.le).symm
  rcases hxy.eq_or_lt with rfl | hlt; · rfl
  obtain ⟨z, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hlt
    (hf_cont.mono (Icc_subset_Icc hx.1 hy.2))
    fun z hz ↦ hf_deriv z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right
    (sub_ne_zero.mpr hlt.ne'))).symm

private lemma differentiableAt_mul_deriv_of_contDiffOn_two {a b r : ℝ} {u : ℝ → ℝ}
    (hu₂ : ContDiffOn ℝ 2 u (Ioo a b)) (hr : r ∈ Ioo a b) :
    DifferentiableAt ℝ (fun s ↦ s * deriv u s) r := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hu₂
  exact differentiableAt_id.mul
    ((hu₂.2.2.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hr))

private lemma derivWithin_Icc_eq_deriv_of_mem_Ioo {a b r : ℝ} (f : ℝ → ℝ) (hr : r ∈ Ioo a b) :
    derivWithin f (Icc a b) r = deriv f r := derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)

private lemma neg_derivWithin_const_sub_eq {R c₀ x : ℝ} {c p : ℝ → ℝ} (hR : 0 < R)
    (hc₁ : ContDiffOn ℝ 1 c (Icc 0 R)) (hp_eq : ∀ r ∈ Icc 0 R, p r = c₀ - c r)
    (hx : x ∈ Icc 0 R) : derivWithin p (Icc 0 R) x = -derivWithin c (Icc 0 R) x := by
  have hd := (((hasDerivWithinAt_const x (Icc 0 R) c₀).sub
    ((hc₁.differentiableOn one_ne_zero) x hx).hasDerivWithinAt).congr_deriv (zero_sub _)).congr
    hp_eq (hp_eq x hx)
  exact hd.derivWithin (uniqueDiffOn_Icc hR x hx)

/-- A radially symmetric function `u ∈ C²((0, R)) ∩ C¹([0, R])` satisfying `(r u'(r))' = 0` on
`(0, R)` and `u(R) = c₀` is identically equal to `c₀` on `[0, R]`. -/
theorem eq_const_of_deriv_mul_deriv_eq_zero {R c₀ : ℝ} {u : ℝ → ℝ} (hR : 0 < R)
    (hu₂ : ContDiffOn ℝ 2 u (Ioo 0 R)) (hu₁ : ContDiffOn ℝ 1 u (Icc 0 R))
    (hharm : ∀ r ∈ Ioo 0 R, deriv (fun s ↦ s * deriv u s) r = 0) (huR : u R = c₀) :
    ∀ r ∈ Icc 0 R, u r = c₀ := by
  let m : ℝ → ℝ := fun s ↦ s * derivWithin u (Icc 0 R) s
  have hm_cont : ContinuousOn m (Icc 0 R) :=
    continuousOn_id.mul (hu₁.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl)
  have hm_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt m 0 r := fun r hr ↦ by
    have hev : m =ᶠ[𝓝 r] fun s ↦ s * deriv u s := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr)
      fun s hs ↦ by simp [m, derivWithin_Icc_eq_deriv_of_mem_Ioo u hs]
    have hd := (differentiableAt_mul_deriv_of_contDiffOn_two hu₂ hr).hasDerivAt
    rw [hharm r hr] at hd; exact hd.congr_of_eventuallyEq hev
  have hu_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt u 0 r := fun r hr ↦ by
    have hmr := eq_const_of_deriv_eq_zero_on_Icc hm_cont hm_deriv r (Ioo_subset_Icc_self hr) 0
      ⟨le_rfl, hR.le⟩
    simp only [m, zero_mul, derivWithin_Icc_eq_deriv_of_mem_Ioo u hr] at hmr
    have hd := ((hu₁.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds hr.1 hr.2)).hasDerivAt
    rwa [(mul_eq_zero.mp hmr).resolve_left hr.1.ne'] at hd
  exact fun r hr ↦
    eq_const_of_deriv_eq_zero_on_Icc hu₁.continuousOn hu_deriv r hr R ⟨hR.le, le_rfl⟩ ▸ huR

/-- Harmonic elimination of radial pressure: if `c` and `p` lie in `C²((0, R)) ∩ C¹([0, R])` with
`(r (c + p)'(r))' = 0` on `(0, R)` and `(c + p)(R) = c₀`, then `p(r) = c₀ - c(r)` on `[0, R]` and
`-p'(R) = c'(R)`. -/
theorem pressure_eq_sub_of_radial_harmonic {R c₀ : ℝ} {c p : ℝ → ℝ} (hR : 0 < R)
    (hc₂ : ContDiffOn ℝ 2 c (Ioo 0 R)) (hc₁ : ContDiffOn ℝ 1 c (Icc 0 R))
    (hp₂ : ContDiffOn ℝ 2 p (Ioo 0 R)) (hp₁ : ContDiffOn ℝ 1 p (Icc 0 R))
    (hharm : ∀ r ∈ Ioo 0 R, deriv (fun s ↦ s * deriv (c + p) s) r = 0) (hbcR : (c + p) R = c₀) :
    (∀ r ∈ Icc 0 R, p r = c₀ - c r) ∧
      -derivWithin p (Icc 0 R) R = derivWithin c (Icc 0 R) R := by
  have hsum := eq_const_of_deriv_mul_deriv_eq_zero hR (hc₂.add hp₂) (hc₁.add hp₁) hharm hbcR
  have hp_eq : ∀ r ∈ Icc 0 R, p r = c₀ - c r := fun r hr ↦ by
    have h : c r + p r = c₀ := hsum r hr; linarith
  exact ⟨hp_eq, by rw [neg_derivWithin_const_sub_eq hR hc₁ hp_eq ⟨hR.le, le_rfl⟩, neg_neg]⟩

/-- Solution predicate for the dimensionless radial steady-state nutrient BVP
`(r c'(r))' = r * monodRate (c r)` on `(0, R)` with `c'(0) = 0`, `c(R) = c₀`, and regularity
`c ∈ C²((0, R)) ∩ C¹([0, R])`. -/
def IsRadialSteadySol (R c₀ : ℝ) (c : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 c (Ioo 0 R) ∧ ContDiffOn ℝ 1 c (Icc 0 R) ∧
    (∀ r ∈ Ioo 0 R, deriv (fun s ↦ s * deriv c s) r = r * monodRate (c r)) ∧
    derivWithin c (Icc 0 R) 0 = 0 ∧ c R = c₀

/-- Unfolds `IsRadialSteadySol`. -/
theorem isRadialSteadySol_def (R c₀ : ℝ) (c : ℝ → ℝ) :
    IsRadialSteadySol R c₀ c = (ContDiffOn ℝ 2 c (Ioo 0 R) ∧ ContDiffOn ℝ 1 c (Icc 0 R) ∧
      (∀ r ∈ Ioo 0 R, deriv (fun s ↦ s * deriv c s) r = r * monodRate (c r)) ∧
      derivWithin c (Icc 0 R) 0 = 0 ∧ c R = c₀) := by rfl

/-- Equivalence form of `IsRadialSteadySol`. -/
theorem isRadialSteadySol_iff {R c₀ : ℝ} {c : ℝ → ℝ} :
    IsRadialSteadySol R c₀ c ↔ ContDiffOn ℝ 2 c (Ioo 0 R) ∧ ContDiffOn ℝ 1 c (Icc 0 R) ∧
      (∀ r ∈ Ioo 0 R, deriv (fun s ↦ s * deriv c s) r = r * monodRate (c r)) ∧
      derivWithin c (Icc 0 R) 0 = 0 ∧ c R = c₀ := by rfl

/-- Coupled dimensionless radial nutrient-pressure steady-state system with `Δ_r c = monodRate c`,
`c'(0) = 0`, `c(R) = c₀`, `Δ_r p = -monodRate c`, `p'(0) = 0`, and `p(R) = 0`. -/
def IsRadialPressureCoupledSol (R c₀ : ℝ) (c p : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 c (Ioo 0 R) ∧ ContDiffOn ℝ 1 c (Icc 0 R) ∧
    ContDiffOn ℝ 2 p (Ioo 0 R) ∧ ContDiffOn ℝ 1 p (Icc 0 R) ∧
    (∀ r ∈ Ioo 0 R, deriv (fun s ↦ s * deriv c s) r = r * monodRate (c r)) ∧
    derivWithin c (Icc 0 R) 0 = 0 ∧ c R = c₀ ∧
    (∀ r ∈ Ioo 0 R, deriv (fun s ↦ s * deriv p s) r = -(r * monodRate (c r))) ∧
    derivWithin p (Icc 0 R) 0 = 0 ∧ p R = 0

/-- Unfolds `IsRadialPressureCoupledSol`. -/
theorem isRadialPressureCoupledSol_def (R c₀ : ℝ) (c p : ℝ → ℝ) :
    IsRadialPressureCoupledSol R c₀ c p = (ContDiffOn ℝ 2 c (Ioo 0 R) ∧
      ContDiffOn ℝ 1 c (Icc 0 R) ∧ ContDiffOn ℝ 2 p (Ioo 0 R) ∧ ContDiffOn ℝ 1 p (Icc 0 R) ∧
      (∀ r ∈ Ioo 0 R, deriv (fun s ↦ s * deriv c s) r = r * monodRate (c r)) ∧
      derivWithin c (Icc 0 R) 0 = 0 ∧ c R = c₀ ∧
      (∀ r ∈ Ioo 0 R, deriv (fun s ↦ s * deriv p s) r = -(r * monodRate (c r))) ∧
      derivWithin p (Icc 0 R) 0 = 0 ∧ p R = 0) := by rfl

/-- Exact equivalence between the coupled radial nutrient-pressure system and the pressure-free
radial nutrient problem together with `p = c₀ - c` on `[0, R]`. -/
theorem isRadialPressureCoupledSol_iff {R c₀ : ℝ} {c p : ℝ → ℝ} (hR : 0 < R) :
    IsRadialPressureCoupledSol R c₀ c p ↔
      IsRadialSteadySol R c₀ c ∧ ∀ r ∈ Icc 0 R, p r = c₀ - c r := by
  constructor
  · rintro ⟨hc₂, hc₁, hp₂, hp₁, hode_c, hbc_c0, hbc_cR, hode_p, _, hbc_pR⟩
    refine ⟨⟨hc₂, hc₁, hode_c, hbc_c0, hbc_cR⟩, ?_⟩
    have hharm : ∀ r ∈ Ioo 0 R, deriv (fun s ↦ s * deriv (c + p) s) r = 0 := fun r hr ↦ by
      have hev : (fun s ↦ s * deriv (c + p) s) =ᶠ[𝓝 r]
          (fun s ↦ s * deriv c s) + fun s ↦ s * deriv p s := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
        have hcs := (hc₂.differentiableOn two_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hs)
        have hps := (hp₂.differentiableOn two_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hs)
        simp only [Pi.add_apply, (hcs.hasDerivAt.add hps.hasDerivAt).deriv, mul_add]
      have hd1 := (differentiableAt_mul_deriv_of_contDiffOn_two hc₂ hr).hasDerivAt
      have hd2 := (differentiableAt_mul_deriv_of_contDiffOn_two hp₂ hr).hasDerivAt
      rw [((hd1.add hd2).congr_of_eventuallyEq hev).deriv, hode_c r hr, hode_p r hr, add_neg_cancel]
    exact (pressure_eq_sub_of_radial_harmonic hR hc₂ hc₁ hp₂ hp₁ hharm (by simp [hbc_cR, hbc_pR])).1
  · rintro ⟨⟨hc₂, hc₁, hode_c, hbc_c0, hbc_cR⟩, hp_eq⟩
    refine ⟨hc₂, hc₁, (contDiffOn_const.sub hc₂).congr fun r hr ↦ hp_eq r (Ioo_subset_Icc_self hr),
      (contDiffOn_const.sub hc₁).congr hp_eq, hode_c, hbc_c0, hbc_cR, fun r hr ↦ ?_,
      by rw [neg_derivWithin_const_sub_eq hR hc₁ hp_eq ⟨le_rfl, hR.le⟩, hbc_c0, neg_zero],
      by rw [hp_eq R ⟨hR.le, le_rfl⟩, hbc_cR, sub_self]⟩
    have hev_dp : (fun s ↦ s * deriv p s) =ᶠ[𝓝 r] -(fun s ↦ s * deriv c s) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      have hcs := (hc₂.differentiableOn two_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hs)
      have h0 := ((hasDerivAt_const s c₀).sub hcs.hasDerivAt).congr_deriv (zero_sub _)
      have hev_p : p =ᶠ[𝓝 s] (fun _ ↦ c₀) - c := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
        fun t ht ↦ hp_eq t (Ioo_subset_Icc_self ht)
      simp only [Pi.neg_apply, (h0.congr_of_eventuallyEq hev_p).deriv, mul_neg]
    rw [((differentiableAt_mul_deriv_of_contDiffOn_two hc₂ hr).hasDerivAt.neg.congr_of_eventuallyEq
      hev_dp).deriv, hode_c r hr]

/-- Boundary velocity elimination `-p'(R) = c'(R)` for any solution of the coupled system. -/
theorem neg_derivWithin_pressure_eq_of_coupled {R c₀ : ℝ} {c p : ℝ → ℝ} (hR : 0 < R)
    (h : IsRadialPressureCoupledSol R c₀ c p) :
    -derivWithin p (Icc 0 R) R = derivWithin c (Icc 0 R) R := by
  obtain ⟨hc, hp_eq⟩ := (isRadialPressureCoupledSol_iff hR).mp h
  rw [neg_derivWithin_const_sub_eq hR hc.2.1 hp_eq ⟨hR.le, le_rfl⟩, neg_neg]

/-! ### Uniqueness and pure-1D Bielecki contraction construction -/

/-- Any two nonnegative solutions to `IsRadialSteadySol R c₀` agree on `[0, R]`. -/
theorem isRadialSteadySol_unique {R c₀ : ℝ} {c₁ c₂ : ℝ → ℝ} (hR : 0 < R)
    (h₁ : IsRadialSteadySol R c₀ c₁) (h₁_nn : ∀ r ∈ Icc 0 R, 0 ≤ c₁ r)
    (h₂ : IsRadialSteadySol R c₀ c₂) (h₂_nn : ∀ r ∈ Icc 0 R, 0 ≤ c₂ r) :
    ∀ r ∈ Icc 0 R, c₁ r = c₂ r := by
  let h : ℝ → ℝ := fun r ↦ c₁ r - c₂ r
  have hh₁ : ContDiffOn ℝ 1 h (Icc 0 R) := h₁.2.1.sub h₂.2.1
  let Φ : ℝ → ℝ := fun r ↦ r * derivWithin h (Icc 0 R) r * h r
  have hΦ_cont : ContinuousOn Φ (Icc 0 R) :=
    (continuousOn_id.mul (hh₁.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl)).mul
      hh₁.continuousOn
  have hΦ_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt Φ
      (r * (h r) ^ 2 / ((1 + c₁ r) * (1 + c₂ r)) + r * (deriv h r) ^ 2) r := fun r hr ↦ by
    have hc1_nn := h₁_nn r (Ioo_subset_Icc_self hr); have hc2_nn := h₂_nn r (Ioo_subset_Icc_self hr)
    have hd_m1 := (differentiableAt_mul_deriv_of_contDiffOn_two h₁.1 hr).hasDerivAt
    have hd_m2 := (differentiableAt_mul_deriv_of_contDiffOn_two h₂.1 hr).hasDerivAt
    rw [h₁.2.2.1 r hr] at hd_m1; rw [h₂.2.2.1 r hr] at hd_m2
    have hev_m : (fun s ↦ s * deriv h s) =ᶠ[𝓝 r]
        (fun s ↦ s * deriv c₁ s) - fun s ↦ s * deriv c₂ s := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      have hs1 := (h₁.2.1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 hs.2)
      have hs2 := (h₂.2.1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 hs.2)
      change s * deriv (c₁ - c₂) s = s * deriv c₁ s - s * deriv c₂ s
      rw [(hs1.hasDerivAt.sub hs2.hasDerivAt).deriv, mul_sub]
    have hh_diff := (hh₁.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hr.1 hr.2)
    have hev_Φ : Φ =ᶠ[𝓝 r] fun s ↦ (s * deriv h s) * h s := eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhds hr) fun s hs ↦ by simp [Φ, derivWithin_Icc_eq_deriv_of_mem_Ioo h hs]
    refine ((((hd_m1.sub hd_m2).congr_of_eventuallyEq hev_m).mul
      hh_diff.hasDerivAt).congr_of_eventuallyEq hev_Φ).congr_deriv ?_
    change (r * monodRate (c₁ r) - r * monodRate (c₂ r)) * h r + r * deriv h r * deriv h r = _
    rw [← mul_sub, monodRate_sub_monodRate (by linarith) (by linarith)]; dsimp [h]; ring
  have hΦ_mono : MonotoneOn Φ (Icc 0 R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R) hΦ_cont ?_ ?_ <;> rw [interior_Icc]
    · exact fun r hr ↦ (hΦ_deriv r hr).differentiableAt.differentiableWithinAt
    · intro r hr; rw [(hΦ_deriv r hr).deriv]; have := hr.1
      have := h₁_nn r (Ioo_subset_Icc_self hr); have := h₂_nn r (Ioo_subset_Icc_self hr); positivity
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦR : Φ R = 0 := by simp [Φ, h, h₁.2.2.2.2, h₂.2.2.2.2]
  have hΦ_eq_zero : ∀ r ∈ Icc 0 R, Φ r = 0 := fun r hr ↦
    le_antisymm (hΦR ▸ hΦ_mono hr ⟨hR.le, le_rfl⟩ hr.2) (hΦ0 ▸ hΦ_mono ⟨le_rfl, hR.le⟩ hr hr.1)
  have hh_Ioo : ∀ r ∈ Ioo 0 R, h r = 0 := fun r hr ↦ by
    have hev0 : Φ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ hΦ_eq_zero s (Ioo_subset_Icc_self hs)
    have hsum0 := (hΦ_deriv r hr).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev0)
    have := hr.1; have := h₁_nn r (Ioo_subset_Icc_self hr); have := h₂_nn r (Ioo_subset_Icc_self hr)
    have hz1 : r * (h r) ^ 2 / ((1 + c₁ r) * (1 + c₂ r)) = 0 := by
      linarith [show 0 ≤ r * (h r) ^ 2 / ((1 + c₁ r) * (1 + c₂ r)) by positivity,
        show 0 ≤ r * (deriv h r) ^ 2 by positivity]
    exact sq_eq_zero_iff.mp
      ((mul_eq_zero.mp ((div_eq_zero_iff.mp hz1).resolve_right (by positivity))).resolve_left
        hr.1.ne')
  intro r hr; suffices hh0 : h r = 0 by dsimp [h] at hh0; linarith
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · have hcont0 : ContinuousWithinAt h (Ioo 0 R) 0 :=
      (hh₁.continuousOn 0 ⟨le_rfl, hR.le⟩).mono Ioo_subset_Icc_self
    have hne : (𝓝[Ioo 0 R] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hR.ne]; exact ⟨le_rfl, hR.le⟩)
    exact tendsto_nhds_unique hcont0.tendsto (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hh_Ioo s hs).symm))
  · rcases eq_or_lt_of_le hr.2 with rfl | hrR; · simp [h, h₁.2.2.2.2, h₂.2.2.2.2]
    · exact hh_Ioo r ⟨hr0, hrR⟩

private abbrev shootBox (R : ℝ) : Set ℝ := Icc (-2 * R) (2 * R)
private lemma shootBox_le {R : ℝ} (hR : 0 < R) : -2 * R ≤ 2 * R := by linarith
private def shootUnweight {R : ℝ} (hR : 0 < R) (w : C(shootBox R, ℝ)) (x : ℝ) : ℝ :=
  Real.exp (x ^ 2) * IccExtend (shootBox_le hR) w x
private lemma continuous_shootUnweight {R : ℝ} (hR : 0 < R) (w : C(shootBox R, ℝ)) :
    Continuous (shootUnweight hR w) :=
  (Real.continuous_exp.comp (continuous_id.pow 2)).mul (continuous_IccExtend_iff.mpr w.continuous)
private def shootQ {R : ℝ} (hR : 0 < R) (w : C(shootBox R, ℝ)) (ρ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, τ * monodRateClamp (shootUnweight hR w (ρ * τ))
private lemma continuous_shootQ {R : ℝ} (hR : 0 < R) (w : C(shootBox R, ℝ)) :
    Continuous (shootQ hR w) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_snd.mul (continuous_monodRateClamp.comp
      ((continuous_shootUnweight hR w).comp (continuous_fst.mul continuous_snd)))) 0 1
private lemma shootQ_nonneg {R : ℝ} (hR : 0 < R) (w : C(shootBox R, ℝ)) (ρ : ℝ) :
    0 ≤ shootQ hR w ρ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hτ ↦ mul_nonneg hτ.1 (monodRateClamp_nonneg _)
private def shootSlope {R : ℝ} (hR : 0 < R) (w : C(shootBox R, ℝ)) (ρ : ℝ) : ℝ :=
  ρ * shootQ hR w ρ
private lemma continuous_shootSlope {R : ℝ} (hR : 0 < R) (w : C(shootBox R, ℝ)) :
    Continuous (shootSlope hR w) := continuous_id.mul (continuous_shootQ hR w)
private def shootRaw {R : ℝ} (hR : 0 < R) (b : ℝ) (w : C(shootBox R, ℝ)) (r : ℝ) : ℝ :=
  b + ∫ ρ in (0 : ℝ)..r, shootSlope hR w ρ
private lemma hasDerivAt_shootRaw {R : ℝ} (hR : 0 < R) (b : ℝ) (w : C(shootBox R, ℝ)) (r : ℝ) :
    HasDerivAt (shootRaw hR b w) (shootSlope hR w r) r :=
  (intervalIntegral.integral_hasDerivAt_right ((continuous_shootSlope hR w).intervalIntegrable 0 r)
    ((continuous_shootSlope hR w).stronglyMeasurableAtFilter volume (𝓝 r))
    (continuous_shootSlope hR w).continuousAt).const_add b
private lemma continuous_shootRaw {R : ℝ} (hR : 0 < R) (b : ℝ) (w : C(shootBox R, ℝ)) :
    Continuous (shootRaw hR b w) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_shootRaw hR b w r).continuousAt
private def shootOp {R : ℝ} (hR : 0 < R) (b : ℝ) (w : C(shootBox R, ℝ)) : C(shootBox R, ℝ) :=
  ⟨fun r ↦ Real.exp (-((r : ℝ) ^ 2)) * shootRaw hR b w r,
    (Real.continuous_exp.comp (continuous_subtype_val.pow 2).neg).mul
      ((continuous_shootRaw hR b w).comp continuous_subtype_val)⟩

private lemma abs_shootSlope_sub_le {R : ℝ} (hR : 0 < R) (w₁ w₂ : C(shootBox R, ℝ))
    {ρ : ℝ} (hρ : ρ ∈ shootBox R) :
    |shootSlope hR w₁ ρ - shootSlope hR w₂ ρ| ≤ |ρ| * Real.exp (ρ ^ 2) * ‖w₁ - w₂‖ := by
  have hc (w : C(shootBox R, ℝ)) :
      Continuous fun τ : ℝ ↦ τ * monodRateClamp (shootUnweight hR w (ρ * τ)) :=
    continuous_id.mul (continuous_monodRateClamp.comp
      ((continuous_shootUnweight hR w).comp (continuous_const.mul continuous_id)))
  dsimp [shootSlope, shootQ]
  rw [← mul_sub, abs_mul, ← intervalIntegral.integral_sub ((hc w₁).intervalIntegrable 0 1)
    ((hc w₂).intervalIntegrable 0 1), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ρ)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun τ ↦ τ * monodRateClamp (shootUnweight hR w₁ (ρ * τ)) -
      τ * monodRateClamp (shootUnweight hR w₂ (ρ * τ)))
    (C := Real.exp (ρ ^ 2) * ‖w₁ - w₂‖) fun τ hτ ↦ by
      rw [uIoc_of_le zero_le_one] at hτ
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hτ.1]
      have hmem : ρ * τ ∈ shootBox R :=
        ⟨by nlinarith [hρ.1, hρ.2, hτ.1, hτ.2], by nlinarith [hρ.1, hρ.2, hτ.1, hτ.2]⟩
      have hunw : |shootUnweight hR w₁ (ρ * τ) - shootUnweight hR w₂ (ρ * τ)| ≤
          Real.exp (ρ ^ 2) * ‖w₁ - w₂‖ := by
        dsimp [shootUnweight]
        rw [IccExtend_of_mem (shootBox_le hR) w₁ hmem, IccExtend_of_mem (shootBox_le hR) w₂ hmem,
          ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_pow ρ τ 2 ▸ mul_le_of_le_one_right (sq_nonneg ρ)
            (by nlinarith [hτ.1, hτ.2])))
          (ContinuousMap.norm_coe_le_norm (w₁ - w₂) ⟨ρ * τ, hmem⟩) (abs_nonneg _)
          (Real.exp_pos _).le
      exact (mul_le_mul hτ.2 (abs_monodRateClamp_sub_le _ _) (abs_nonneg _) zero_le_one).trans
        (by simpa using hunw)
  simpa [Real.norm_eq_abs] using hint

private lemma integral_mul_exp_sq (a b : ℝ) :
    (∫ ρ in a..b, ρ * Real.exp (ρ ^ 2)) = Real.exp (b ^ 2) / 2 - Real.exp (a ^ 2) / 2 := by
  have hd : ∀ ρ : ℝ, HasDerivAt (fun s ↦ Real.exp (s ^ 2) / 2) (ρ * Real.exp (ρ ^ 2)) ρ :=
    fun ρ ↦ (((hasDerivAt_id' ρ).pow 2).exp.div_const 2).congr_deriv (by dsimp; ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ ↦ hd ρ)
    ((continuous_id.mul (Real.continuous_exp.comp (continuous_id.pow 2))).intervalIntegrable a b)

private lemma norm_shootOp_sub_le {R : ℝ} (hR : 0 < R) (b : ℝ) (w₁ w₂ : C(shootBox R, ℝ)) :
    ‖shootOp hR b w₁ - shootOp hR b w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
  refine (ContinuousMap.norm_le (shootOp hR b w₁ - shootOp hR b w₂) (by positivity)).mpr
    fun ⟨r, hr⟩ ↦ ?_
  simp only [ContinuousMap.sub_apply, shootOp, ContinuousMap.coe_mk, Real.norm_eq_abs, ← mul_sub,
    shootRaw, add_sub_add_left_eq_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [← intervalIntegral.integral_sub ((continuous_shootSlope hR w₁).intervalIntegrable 0 r)
    ((continuous_shootSlope hR w₂).intervalIntegrable 0 r)]
  have hg_cont : Continuous fun ρ : ℝ ↦ |ρ| * Real.exp (ρ ^ 2) * ‖w₁ - w₂‖ :=
    (continuous_abs.mul (Real.continuous_exp.comp (continuous_id.pow 2))).mul continuous_const
  have hint_bound : |∫ ρ in (0 : ℝ)..r, (shootSlope hR w₁ ρ - shootSlope hR w₂ ρ)| ≤
      (Real.exp (r ^ 2) / 2) * ‖w₁ - w₂‖ := by
    rcases le_or_gt 0 r with hr0 | hr0
    · have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hr0
        (Eventually.of_forall fun ρ hρ ↦ Real.norm_eq_abs _ ▸
          abs_shootSlope_sub_le hR w₁ w₂ ⟨by linarith [hr.1, hρ.1], by linarith [hr.2, hρ.2]⟩)
        (hg_cont.intervalIntegrable 0 r)
      have hcongr : (∫ ρ in (0 : ℝ)..r, |ρ| * Real.exp (ρ ^ 2) * ‖w₁ - w₂‖) =
          (∫ ρ in (0 : ℝ)..r, ρ * Real.exp (ρ ^ 2)) * ‖w₁ - w₂‖ := by
        rw [← intervalIntegral.integral_mul_const]; exact intervalIntegral.integral_congr fun ρ hρ ↦
          by rw [uIcc_of_le hr0] at hρ; rw [abs_of_nonneg hρ.1]
      rw [Real.norm_eq_abs, hcongr, integral_mul_exp_sq, zero_pow two_ne_zero, Real.exp_zero] at hle
      linarith [norm_nonneg (w₁ - w₂)]
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hr0.le
        (Eventually.of_forall fun ρ hρ ↦ Real.norm_eq_abs _ ▸
          abs_shootSlope_sub_le hR w₁ w₂ ⟨by linarith [hr.1, hρ.1], by linarith [hr.2, hρ.2]⟩)
        (hg_cont.intervalIntegrable r 0)
      have hcongr : (∫ ρ in r..0, |ρ| * Real.exp (ρ ^ 2) * ‖w₁ - w₂‖) =
          (-(∫ ρ in r..0, ρ * Real.exp (ρ ^ 2))) * ‖w₁ - w₂‖ := by
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun ρ hρ ↦ by
          rw [uIcc_of_le hr0.le] at hρ; rw [abs_of_nonpos hρ.2, neg_mul]
      rw [Real.norm_eq_abs, hcongr, integral_mul_exp_sq, zero_pow two_ne_zero, Real.exp_zero] at hle
      linarith [norm_nonneg (w₁ - w₂)]
  calc Real.exp (-(r ^ 2)) * |∫ ρ in (0 : ℝ)..r, (shootSlope hR w₁ ρ - shootSlope hR w₂ ρ)|
      ≤ Real.exp (-(r ^ 2)) * ((Real.exp (r ^ 2) / 2) * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left hint_bound (Real.exp_pos _).le
    _ = (1 / 2) * ‖w₁ - w₂‖ := by
        rw [← mul_assoc, show Real.exp (-(r ^ 2)) * (Real.exp (r ^ 2) / 2) =
          (Real.exp (-(r ^ 2)) * Real.exp (r ^ 2)) / 2 by ring, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero]

private lemma contractingWith_shootOp {R : ℝ} (hR : 0 < R) (b : ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (shootOp hR b) :=
  ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ by
    simpa [dist_eq_norm] using norm_shootOp_sub_le hR b w₁ w₂⟩

private def shootWeightFp {R : ℝ} (hR : 0 < R) (b : ℝ) : C(shootBox R, ℝ) :=
  ContractingWith.fixedPoint (shootOp hR b) (contractingWith_shootOp hR b)
private def shootSol {R : ℝ} (hR : 0 < R) (b : ℝ) : ℝ → ℝ := shootRaw hR b (shootWeightFp hR b)

private lemma shootUnweight_fp_eq {R : ℝ} (hR : 0 < R) (b : ℝ) {r : ℝ} (hr : r ∈ shootBox R) :
    shootUnweight hR (shootWeightFp hR b) r = shootSol hR b r := by
  have hval : shootOp hR b (shootWeightFp hR b) = shootWeightFp hR b :=
    ContractingWith.fixedPoint_isFixedPt (contractingWith_shootOp hR b)
  have hpt := congr_arg (fun g : C(shootBox R, ℝ) ↦ g ⟨r, hr⟩) hval
  simp only [shootOp, ContinuousMap.coe_mk] at hpt; dsimp [shootUnweight, shootSol]
  rw [IccExtend_of_mem (shootBox_le hR) (shootWeightFp hR b) hr, ← hpt, ← mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma shootSol_zero {R : ℝ} (hR : 0 < R) (b : ℝ) : shootSol hR b 0 = b := by
  simp [shootSol, shootRaw]
private lemma le_shootSol {R : ℝ} (hR : 0 < R) (b r : ℝ) : b ≤ shootSol hR b r := by
  dsimp [shootSol, shootRaw]
  suffices h0 : 0 ≤ ∫ ρ in (0 : ℝ)..r, shootSlope hR (shootWeightFp hR b) ρ by linarith
  rcases le_or_gt 0 r with hr | hr
  · exact intervalIntegral.integral_nonneg hr fun ρ hρ ↦ mul_nonneg hρ.1 (shootQ_nonneg hR _ ρ)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hr.le fun ρ hρ ↦
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hρ.2 (shootQ_nonneg hR _ ρ))
private lemma hasDerivAt_shootSol {R : ℝ} (hR : 0 < R) (b r : ℝ) :
    HasDerivAt (shootSol hR b) (shootSlope hR (shootWeightFp hR b) r) r :=
  hasDerivAt_shootRaw hR b (shootWeightFp hR b) r

private lemma shootQ_fp_eq {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 ≤ b) {r : ℝ}
    (hr : r ∈ shootBox R) :
    shootQ hR (shootWeightFp hR b) r =
      ∫ τ in (0 : ℝ)..1, τ * monodRate (shootSol hR b (r * τ)) := by
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_; rw [uIcc_of_le zero_le_one] at hτ
  rw [shootUnweight_fp_eq hR b ⟨by nlinarith [hr.1, hr.2, hτ.1, hτ.2],
      by nlinarith [hr.1, hr.2, hτ.1, hτ.2]⟩,
    monodRateClamp_of_nonneg (hb.trans (le_shootSol hR b (r * τ)))]

private lemma continuous_mul_monodRate_shootSol {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 ≤ b) :
    Continuous fun s : ℝ ↦ s * monodRate (shootSol hR b s) :=
  continuous_id.mul (contDiffOn_monodRate.continuousOn.comp_continuous
    (continuous_shootRaw hR b (shootWeightFp hR b)) fun s ↦
      mem_Ioi.mpr (by linarith [hb, le_shootSol hR b s]))

private lemma mul_deriv_shootSol_eq_integral {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 ≤ b) {r : ℝ}
    (hr : r ∈ shootBox R) :
    r * deriv (shootSol hR b) r = ∫ s in (0 : ℝ)..r, s * monodRate (shootSol hR b s) := by
  rw [(hasDerivAt_shootSol hR b r).deriv]; dsimp [shootSlope]
  rw [shootQ_fp_eq hR hb hr, ← intervalIntegral.integral_const_mul]
  simpa [mul_assoc] using intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (c := r) (f := fun s ↦ s * monodRate (shootSol hR b s))

private lemma hasDerivAt_mul_deriv_shootSol {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 ≤ b) {r : ℝ}
    (hr : r ∈ Ioo (-2 * R) (2 * R)) :
    HasDerivAt (fun s ↦ s * deriv (shootSol hR b) s) (r * monodRate (shootSol hR b r)) r := by
  have hcont := continuous_mul_monodRate_shootSol hR hb
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 r)) hcont.continuousAt).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦
        mul_deriv_shootSol_eq_integral hR hb (Ioo_subset_Icc_self hs))

private lemma contDiffOn_shootSol_Ioo_pos {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 ≤ b) :
    ∀ n : ℕ, ContDiffOn ℝ n (shootSol hR b) (Ioo 0 (2 * R))
  | 0 => contDiffOn_zero.mpr (continuous_shootRaw hR b (shootWeightFp hR b)).continuousOn
  | n + 1 => by
    have ih := contDiffOn_shootSol_Ioo_pos hR hb n
    push_cast; rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun r _ ↦ (hasDerivAt_shootSol hR b r).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    let M : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, t * monodRate (shootSol hR b t)
    have hcont := continuous_mul_monodRate_shootSol hR hb
    have hM_deriv : ∀ r ∈ Ioo 0 (2 * R), HasDerivAt M (r * monodRate (shootSol hR b r)) r :=
      fun r _ ↦ intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 r)) hcont.continuousAt
    have hM_cn : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) M (Ioo 0 (2 * R)) := by
      rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun r hr ↦ (hM_deriv r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (contDiffOn_id.mul ((contDiffOn_monodRate.of_le (by norm_cast; exact le_top)).comp ih
        fun r _ ↦ mem_Ioi.mpr (by linarith [hb, le_shootSol hR b r]))).congr fun r hr ↦
          (hM_deriv r hr).deriv
    exact ((hM_cn.of_le (by norm_cast; omega)).div contDiffOn_id fun r hr ↦ hr.1.ne').congr
      fun r hr ↦ eq_div_of_mul_eq hr.1.ne' (by
        change deriv (shootSol hR b) r * r = _; rw [mul_comm]
        exact mul_deriv_shootSol_eq_integral hR hb ⟨by linarith [hr.1], hr.2.le⟩)

private lemma contDiffOn_shootSol_two_Ioo {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 ≤ b) :
    ContDiffOn ℝ 2 (shootSol hR b) (Ioo (-2 * R) (2 * R)) := by
  have hu_cont : Continuous (shootSol hR b) := continuous_shootRaw hR b (shootWeightFp hR b)
  let q : ℝ → ℝ := shootQ hR (shootWeightFp hR b)
  have hq_cont : Continuous q := continuous_shootQ hR (shootWeightFp hR b)
  have hdu_eq : ∀ r, deriv (shootSol hR b) r = r * q r := fun r ↦ (hasDerivAt_shootSol hR b r).deriv
  have hq0 : q 0 = monodRate b / 2 := by
    have h0m : (0 : ℝ) ∈ shootBox R := ⟨by linarith, by linarith⟩
    have hcongr : (∫ τ in (0 : ℝ)..1, τ * monodRate (shootSol hR b (0 * τ))) =
        (∫ τ in (0 : ℝ)..1, τ) * monodRate b := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [zero_mul, shootSol_zero hR b]
    have hd_tau : ∀ τ : ℝ, HasDerivAt (fun s ↦ s ^ 2 / 2) τ τ := fun τ ↦
      (((hasDerivAt_id' τ).pow 2).div_const 2).congr_deriv (by dsimp; ring)
    dsimp [q]; rw [shootQ_fp_eq hR hb h0m, hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd_tau τ)
        (continuous_id.intervalIntegrable 0 1)]; ring
  have hd2 : ∀ r ∈ Ioo (-2 * R) (2 * R),
      HasDerivAt (deriv (shootSol hR b)) (monodRate (shootSol hR b r) - q r) r := fun r hr ↦ by
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hdu0 : deriv (shootSol hR b) 0 = 0 := by rw [hdu_eq 0, zero_mul]
      have hlim : Tendsto q (𝓝[≠] 0) (𝓝 (monodRate (shootSol hR b 0) - q 0)) := by
        rw [show monodRate (shootSol hR b 0) - q 0 = q 0 by rw [shootSol_zero hR b, hq0]; ring]
        exact hq_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun t ht0 ↦ ?_)
      simp only [zero_add, hdu0, sub_zero, smul_eq_mul, hdu_eq t]
      exact (inv_mul_cancel_left₀ ht0 (q t)).symm
    · have hquot := (hasDerivAt_mul_deriv_shootSol hR hb hr).div (hasDerivAt_id' r) hr0
      have hev : deriv (shootSol hR b) =ᶠ[𝓝 r] fun s ↦ (s * deriv (shootSol hR b) s) / s :=
        eventually_ne_nhds hr0 |>.mono fun s hs ↦ (mul_div_cancel_left₀ _ hs).symm
      exact (hquot.congr_of_eventuallyEq hev).congr_deriv (by rw [hdu_eq r]; field_simp [hr0])
  have hc1 : ContDiffOn ℝ 1 (deriv (shootSol hR b)) (Ioo (-2 * R) (2 * R)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun r hr ↦ (hd2 r hr).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ?_⟩
    exact ((contDiffOn_monodRate.continuousOn.comp hu_cont.continuousOn fun r _ ↦
      mem_Ioi.mpr (by linarith [hb, le_shootSol hR b r])).sub hq_cont.continuousOn).congr
        fun r hr ↦ (hd2 r hr).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun r _ ↦ (hasDerivAt_shootSol hR b r).differentiableAt.differentiableWithinAt,
    by simp, hc1⟩

private lemma continuous_shootSol_at_radius {R : ℝ} (hR : 0 < R) :
    Continuous fun b : ℝ ↦ shootSol hR b R := by
  have hlip_fp : ∀ b₁ b₂ : ℝ, dist (shootWeightFp hR b₁) (shootWeightFp hR b₂) ≤
      2 * |b₁ - b₂| := fun b₁ b₂ ↦ by
    have hd := ContractingWith.fixedPoint_lipschitz_in_map (contractingWith_shootOp hR b₁)
      (contractingWith_shootOp hR b₂) (C := |b₁ - b₂|) fun w ↦ by
        rw [dist_eq_norm]
        refine (ContinuousMap.norm_le (shootOp hR b₁ w - shootOp hR b₂ w) (abs_nonneg _)).mpr
          fun ⟨r, _⟩ ↦ ?_
        simp only [ContinuousMap.sub_apply, shootOp, ContinuousMap.coe_mk, Real.norm_eq_abs,
          ← mul_sub, shootRaw, add_sub_add_right_eq_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r]))
          (abs_nonneg _)).trans_eq (one_mul _)
    norm_num at hd; dsimp [shootWeightFp]; linarith
  refine Metric.continuous_iff.mpr fun b₁ ε hε ↦ ?_
  have hC : 0 < 2 * Real.exp (R ^ 2) := by positivity
  refine ⟨ε / (2 * Real.exp (R ^ 2)), div_pos hε hC, fun b₂ hb₂ ↦ ?_⟩
  have hRm : R ∈ shootBox R := ⟨by linarith, by linarith⟩
  rw [Real.dist_eq, ← shootUnweight_fp_eq hR b₁ hRm, ← shootUnweight_fp_eq hR b₂ hRm]
  dsimp [shootUnweight]
  rw [IccExtend_of_mem (shootBox_le hR) _ hRm, IccExtend_of_mem (shootBox_le hR) _ hRm, ← mul_sub,
    abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
  have hw : |shootWeightFp hR b₁ ⟨R, hRm⟩ - shootWeightFp hR b₂ ⟨R, hRm⟩| ≤ 2 * |b₁ - b₂| :=
    (ContinuousMap.norm_coe_le_norm (shootWeightFp hR b₁ - shootWeightFp hR b₂) ⟨R, hRm⟩).trans
      (by simpa [dist_eq_norm] using hlip_fp b₁ b₂)
  rw [Real.dist_eq, abs_sub_comm] at hb₂
  calc Real.exp (R ^ 2) * |shootWeightFp hR b₁ ⟨R, hRm⟩ - shootWeightFp hR b₂ ⟨R, hRm⟩|
      ≤ (2 * Real.exp (R ^ 2)) * |b₁ - b₂| := by
        linarith [mul_le_mul_of_nonneg_left hw (Real.exp_pos (R ^ 2)).le]
    _ < (2 * Real.exp (R ^ 2)) * (ε / (2 * Real.exp (R ^ 2))) := mul_lt_mul_of_pos_left hb₂ hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma shootSol_zero_param {R : ℝ} (hR : 0 < R) : shootSol hR 0 = fun _ ↦ 0 := by
  have hunw0 : ∀ y, shootUnweight hR 0 y = 0 := fun y ↦ by simp [shootUnweight, IccExtend_apply]
  have hfp0 : shootOp hR 0 0 = 0 := by
    ext ⟨r, _⟩; simp [shootOp, shootRaw, shootSlope, shootQ, hunw0]
  have hw0 : (0 : C(shootBox R, ℝ)) = shootWeightFp hR 0 :=
    (contractingWith_shootOp hR 0).fixedPoint_unique hfp0
  ext r; dsimp [shootSol]; rw [← hw0]; simp [shootRaw, shootSlope, shootQ, hunw0]

private lemma lt_shootSol_at_radius_of_pos {R b : ℝ} (hR : 0 < R) (hb : 0 < b) :
    b < shootSol hR b R := by
  dsimp [shootSol, shootRaw]
  suffices hpos : 0 < ∫ ρ in (0 : ℝ)..R, shootSlope hR (shootWeightFp hR b) ρ by linarith
  refine intervalIntegral.integral_pos hR (continuous_shootSlope hR _).continuousOn
    (fun ρ hρ ↦ mul_nonneg hρ.1.le (shootQ_nonneg hR _ ρ))
    ⟨R / 2, ⟨by positivity, by linarith⟩, mul_pos (half_pos hR) ?_⟩
  rw [shootQ_fp_eq hR hb.le ⟨by linarith, by linarith⟩]
  have hcont : ContinuousOn (fun τ ↦ τ * monodRate (shootSol hR b ((R / 2) * τ))) (Icc 0 1) :=
    continuousOn_id.mul (contDiffOn_monodRate.continuousOn.comp
      ((continuous_shootRaw hR b (shootWeightFp hR b)).continuousOn.comp
        (continuous_const.mul continuous_id).continuousOn (mapsTo_univ _ _))
      fun τ _ ↦ mem_Ioi.mpr (by linarith [hb, le_shootSol hR b ((R / 2) * τ)]))
  exact intervalIntegral.integral_pos zero_lt_one hcont
    (fun τ hτ ↦ mul_nonneg hτ.1.le (monodRate_nonneg (hb.le.trans (le_shootSol hR b _))))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      mul_pos (by norm_num) (monodRate_pos (hb.trans_le (le_shootSol hR b _)))⟩

private lemma exists_shootCenter {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ∃ b : ℝ, 0 < b ∧ b < c₀ ∧ shootSol hR b R = c₀ := by
  have h0 : shootSol hR 0 R = 0 := by rw [shootSol_zero_param hR]
  have hc : c₀ < shootSol hR c₀ R := lt_shootSol_at_radius_of_pos hR hc₀
  obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc hc₀.le
    (continuous_shootSol_at_radius hR).continuousOn ⟨by linarith, hc.le⟩
  exact ⟨b, lt_of_le_of_ne hb_mem.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hb_mem.2 (by rintro rfl; linarith), hb_eq⟩

/-! ### Canonical radial steady-state solution and properties -/

/-- Canonical radial steady-state nutrient concentration profile `c_R` on `[0, R]` for `0 < R` and
`0 < c₀` (and `0` outside the physical parameter domain). -/
def radialSteadySol (R c₀ : ℝ) : ℝ → ℝ :=
  if h : 0 < R ∧ 0 < c₀ then shootSol h.1 (Classical.choose (exists_shootCenter h.1 h.2))
  else fun _ ↦ 0

private lemma radialSteadySol_eq_shootSol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ∃ b : ℝ, 0 < b ∧ b < c₀ ∧ shootSol hR b R = c₀ ∧ radialSteadySol R c₀ = shootSol hR b := by
  have h : 0 < R ∧ 0 < c₀ := ⟨hR, hc₀⟩
  obtain ⟨hb0, hbc, hbR⟩ := Classical.choose_spec (exists_shootCenter h.1 h.2)
  exact ⟨_, hb0, hbc, hbR, by simp [radialSteadySol, hR, hc₀]⟩

/-- For `0 < R` and `0 < c₀`, `radialSteadySol R c₀` is `C^∞` on `(0, R]`. -/
theorem contDiffOn_radialSteadySol_Ioc {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ContDiffOn ℝ ∞ (radialSteadySol R c₀) (Ioc 0 R) := by
  obtain ⟨b, hb0, _, _, hsol⟩ := radialSteadySol_eq_shootSol hR hc₀; rw [hsol, contDiffOn_infty]
  exact fun n ↦ (contDiffOn_shootSol_Ioo_pos hR hb0.le n).mono fun _ hr ↦ ⟨hr.1, by linarith [hr.2]⟩

/-- For `0 < R` and `0 < c₀`, `radialSteadySol R c₀` is `C²` on `[0, R]`. -/
theorem contDiffOn_radialSteadySol_Icc {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ContDiffOn ℝ 2 (radialSteadySol R c₀) (Icc 0 R) := by
  obtain ⟨b, hb0, _, _, hsol⟩ := radialSteadySol_eq_shootSol hR hc₀; rw [hsol]
  exact (contDiffOn_shootSol_two_Ioo hR hb0.le).mono fun _ hr ↦
    ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- For `0 < R` and `0 < c₀`, `radialSteadySol R c₀` is continuous on `[0, R]`. -/
theorem continuousOn_radialSteadySol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ContinuousOn (radialSteadySol R c₀) (Icc 0 R) :=
  (contDiffOn_radialSteadySol_Icc hR hc₀).continuousOn

/-- At every radius `r : ℝ`, `radialSteadySol R c₀` is differentiable. -/
theorem hasDerivAt_radialSteadySol {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    HasDerivAt (radialSteadySol R c₀) (deriv (radialSteadySol R c₀) r) r := by
  obtain ⟨b, _, _, _, hsol⟩ := radialSteadySol_eq_shootSol hR hc₀
  rw [hsol]; exact (hasDerivAt_shootSol hR b r).differentiableAt.hasDerivAt

/-- On `[0, R]`, `derivWithin (radialSteadySol R c₀) (Icc 0 R)` agrees with `deriv`. -/
theorem derivWithin_radialSteadySol_eq_deriv {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hr : r ∈ Icc 0 R) :
    derivWithin (radialSteadySol R c₀) (Icc 0 R) r = deriv (radialSteadySol R c₀) r :=
  (hasDerivAt_radialSteadySol hR hc₀).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hR r hr)

/-- On `[0, R]`, `radialSteadySol R c₀` has `Icc 0 R`-derivative equal to its `derivWithin`. -/
theorem hasDerivWithinAt_radialSteadySol {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hr : r ∈ Icc 0 R) :
    HasDerivWithinAt (radialSteadySol R c₀)
      (derivWithin (radialSteadySol R c₀) (Icc 0 R) r) (Icc 0 R) r :=
  derivWithin_radialSteadySol_eq_deriv hR hc₀ hr ▸
    (hasDerivAt_radialSteadySol hR hc₀).hasDerivWithinAt

/-- Outer Dirichlet boundary value `radialSteadySol R c₀ R = c₀`. -/
theorem radialSteadySol_at_radius {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    radialSteadySol R c₀ R = c₀ := by
  obtain ⟨_, _, _, hbR, hsol⟩ := radialSteadySol_eq_shootSol hR hc₀; rw [hsol, hbR]

/-- Symmetry boundary condition `deriv (radialSteadySol R c₀) 0 = 0` at the origin. -/
theorem deriv_radialSteadySol_zero {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    deriv (radialSteadySol R c₀) 0 = 0 := by
  obtain ⟨b, _, _, _, hsol⟩ := radialSteadySol_eq_shootSol hR hc₀
  rw [hsol, (hasDerivAt_shootSol hR b 0).deriv]; simp [shootSlope]

/-- Symmetry boundary condition `derivWithin (radialSteadySol R c₀) (Icc 0 R) 0 = 0`. -/
theorem derivWithin_radialSteadySol_zero {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    derivWithin (radialSteadySol R c₀) (Icc 0 R) 0 = 0 := by
  rw [derivWithin_radialSteadySol_eq_deriv hR hc₀ ⟨le_rfl, hR.le⟩,
    deriv_radialSteadySol_zero hR hc₀]

/-- Derivative of `s ↦ s * deriv (radialSteadySol R c₀) s` at every `r ∈ [0, R]`. -/
theorem hasDerivAt_mul_deriv_radialSteadySol {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hr : r ∈ Icc 0 R) :
    HasDerivAt (fun s ↦ s * deriv (radialSteadySol R c₀) s)
      (r * monodRate (radialSteadySol R c₀ r)) r := by
  obtain ⟨b, hb0, _, _, hsol⟩ := radialSteadySol_eq_shootSol hR hc₀
  rw [hsol]; exact hasDerivAt_mul_deriv_shootSol hR hb0.le ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- Radial reaction-diffusion ODE `(r c'(r))' = r * monodRate (c(r))` on `(0, R)`. -/
theorem deriv_mul_deriv_radialSteadySol {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hr : r ∈ Ioo 0 R) :
    deriv (fun s ↦ s * deriv (radialSteadySol R c₀) s) r =
      r * monodRate (radialSteadySol R c₀ r) :=
  (hasDerivAt_mul_deriv_radialSteadySol hR hc₀ (Ioo_subset_Icc_self hr)).deriv

/-- For `0 < R` and `0 < c₀`, `radialSteadySol R c₀` solves `IsRadialSteadySol R c₀`. -/
theorem isRadialSteadySol_radialSteadySol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    IsRadialSteadySol R c₀ (radialSteadySol R c₀) :=
  ⟨(contDiffOn_radialSteadySol_Icc hR hc₀).mono Ioo_subset_Icc_self,
    (contDiffOn_radialSteadySol_Icc hR hc₀).of_le one_le_two,
    fun _ hr ↦ deriv_mul_deriv_radialSteadySol hR hc₀ hr,
    derivWithin_radialSteadySol_zero hR hc₀, radialSteadySol_at_radius hR hc₀⟩

/-- At `r = 0`, `0 < radialSteadySol R c₀ 0` and `radialSteadySol R c₀ 0 < c₀`. -/
theorem radialSteadySol_zero_bounds {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    0 < radialSteadySol R c₀ 0 ∧ radialSteadySol R c₀ 0 < c₀ := by
  obtain ⟨b, hb0, hbc, _, hsol⟩ := radialSteadySol_eq_shootSol hR hc₀
  rw [hsol, shootSol_zero hR b]; exact ⟨hb0, hbc⟩

/-- Strict positivity `0 < radialSteadySol R c₀ r` for every `r : ℝ` when `0 < R` and `0 < c₀`. -/
theorem radialSteadySol_pos {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    0 < radialSteadySol R c₀ r := by
  obtain ⟨b, hb0, _, _, hsol⟩ := radialSteadySol_eq_shootSol hR hc₀
  rw [hsol]; exact hb0.trans_le (le_shootSol hR b r)

/-- Nonnegativity `0 ≤ radialSteadySol R c₀ r` when `0 < R` and `0 < c₀`. -/
theorem radialSteadySol_nonneg {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    0 ≤ radialSteadySol R c₀ r := (radialSteadySol_pos hR hc₀).le

/-- Every nonnegative solution of `IsRadialSteadySol R c₀` coincides with `radialSteadySol R c₀`
on `[0, R]`. -/
theorem eq_radialSteadySol_of_isRadialSteadySol {R c₀ : ℝ} {c : ℝ → ℝ} (hR : 0 < R)
    (hc₀ : 0 < c₀) (hc : IsRadialSteadySol R c₀ c) (hnn : ∀ r ∈ Icc 0 R, 0 ≤ c r) {r : ℝ}
    (hr : r ∈ Icc 0 R) : c r = radialSteadySol R c₀ r :=
  isRadialSteadySol_unique hR hc hnn (isRadialSteadySol_radialSteadySol hR hc₀)
    (fun _ _ ↦ radialSteadySol_nonneg hR hc₀) r hr

/-- Flux integral identity `r c'(r) = ∫₀ʳ s * monodRate (c(s)) ds` on `[0, R]`. -/
theorem mul_derivWithin_radialSteadySol_eq_integral {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hr : r ∈ Icc 0 R) :
    r * derivWithin (radialSteadySol R c₀) (Icc 0 R) r =
      ∫ s in (0 : ℝ)..r, s * monodRate (radialSteadySol R c₀ s) := by
  rw [derivWithin_radialSteadySol_eq_deriv hR hc₀ hr]
  obtain ⟨b, hb0, _, _, hsol⟩ := radialSteadySol_eq_shootSol hR hc₀
  rw [hsol]; exact mul_deriv_shootSol_eq_integral hR hb0.le ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- Boundary flux integral identity `R c'(R) = ∫₀ᴿ r * monodRate (c(r)) dr`. -/
theorem radius_mul_derivWithin_radialSteadySol_eq_integral {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    R * derivWithin (radialSteadySol R c₀) (Icc 0 R) R =
      ∫ r in (0 : ℝ)..R, r * monodRate (radialSteadySol R c₀ r) :=
  mul_derivWithin_radialSteadySol_eq_integral hR hc₀ ⟨hR.le, le_rfl⟩

private lemma deriv_radialSteadySol_pos_of_mem_Ioc {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hr : r ∈ Ioc 0 R) : 0 < deriv (radialSteadySol R c₀) r := by
  have hmul : r * deriv (radialSteadySol R c₀) r =
      ∫ s in (0 : ℝ)..r, s * monodRate (radialSteadySol R c₀ s) :=
    derivWithin_radialSteadySol_eq_deriv hR hc₀ ⟨hr.1.le, hr.2⟩ ▸
      mul_derivWithin_radialSteadySol_eq_integral hR hc₀ ⟨hr.1.le, hr.2⟩
  have hcont : ContinuousOn (fun s ↦ s * monodRate (radialSteadySol R c₀ s)) (Icc 0 r) :=
    continuousOn_id.mul (contDiffOn_monodRate.continuousOn.comp
      ((continuousOn_radialSteadySol hR hc₀).mono (Icc_subset_Icc_right hr.2)) fun s _ ↦
        mem_Ioi.mpr (by linarith [radialSteadySol_pos (r := s) hR hc₀]))
  have hint_pos : 0 < ∫ s in (0 : ℝ)..r, s * monodRate (radialSteadySol R c₀ s) :=
    intervalIntegral.integral_pos hr.1 hcont
      (fun s hs ↦ mul_nonneg hs.1.le (monodRate_nonneg (radialSteadySol_nonneg hR hc₀)))
      ⟨r / 2, ⟨(half_pos hr.1).le, by linarith [hr.1]⟩,
        mul_pos (half_pos hr.1) (monodRate_pos (radialSteadySol_pos hR hc₀))⟩
  exact pos_of_mul_pos_right (hmul.symm ▸ hint_pos) hr.1.le

/-- Strict radial monotonicity `deriv (radialSteadySol R c₀) r > 0` for all `r ∈ (0, R)`. -/
theorem deriv_radialSteadySol_pos {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hr : r ∈ Ioo 0 R) :
    0 < deriv (radialSteadySol R c₀) r :=
  deriv_radialSteadySol_pos_of_mem_Ioc hR hc₀ ⟨hr.1, hr.2.le⟩

/-- Strictly positive outer boundary flux `derivWithin (radialSteadySol R c₀) (Icc 0 R) R > 0`. -/
theorem derivWithin_radialSteadySol_at_radius_pos {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    0 < derivWithin (radialSteadySol R c₀) (Icc 0 R) R :=
  derivWithin_radialSteadySol_eq_deriv hR hc₀ ⟨hR.le, le_rfl⟩ ▸
    deriv_radialSteadySol_pos_of_mem_Ioc hR hc₀ ⟨hR, le_rfl⟩

/-- `radialSteadySol R c₀` is strictly increasing on `[0, R]`. -/
theorem strictMonoOn_radialSteadySol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    StrictMonoOn (radialSteadySol R c₀) (Icc 0 R) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 R) (continuousOn_radialSteadySol hR hc₀) ?_
  rw [interior_Icc]; exact fun _ hr ↦ deriv_radialSteadySol_pos hR hc₀ hr

/-- Strict upper bound `radialSteadySol R c₀ r < c₀` for all `r ∈ [0, R)`. -/
theorem radialSteadySol_lt_c₀ {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hr : r ∈ Ico 0 R) :
    radialSteadySol R c₀ r < c₀ :=
  (strictMonoOn_radialSteadySol hR hc₀ ⟨hr.1, hr.2.le⟩ ⟨hR.le, le_rfl⟩ hr.2).trans_eq
    (radialSteadySol_at_radius hR hc₀)

/-- Upper bound `radialSteadySol R c₀ r ≤ c₀` for all `r ∈ [0, R]`. -/
theorem radialSteadySol_le_c₀ {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hr : r ∈ Icc 0 R) :
    radialSteadySol R c₀ r ≤ c₀ :=
  ((strictMonoOn_radialSteadySol hR hc₀).monotoneOn hr ⟨hR.le, le_rfl⟩ hr.2).trans_eq
    (radialSteadySol_at_radius hR hc₀)

/-- Interior two-sided bounds `0 < radialSteadySol R c₀ r < c₀` for all `r ∈ (0, R)`. -/
theorem radialSteadySol_bounds_Ioo {R c₀ r : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hr : r ∈ Ioo 0 R) :
    0 < radialSteadySol R c₀ r ∧ radialSteadySol R c₀ r < c₀ :=
  ⟨radialSteadySol_pos hR hc₀, radialSteadySol_lt_c₀ hR hc₀ ⟨hr.1.le, hr.2⟩⟩

/-- Existence, `[0, R]`-uniqueness, `C^∞((0, R]) ∩ C²([0, R])` regularity, interior bounds
`0 < c(r) < c₀`, and strict monotonicity `c'(r) > 0` for the radial steady-state nutrient BVP. -/
theorem exists_unique_isRadialSteadySol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    (∃ c : ℝ → ℝ, IsRadialSteadySol R c₀ c ∧ (∀ r ∈ Icc 0 R, 0 ≤ c r) ∧
      ContDiffOn ℝ ∞ c (Ioc 0 R) ∧ ContDiffOn ℝ 2 c (Icc 0 R) ∧
      (∀ r ∈ Ioo 0 R, 0 < c r ∧ c r < c₀) ∧ ∀ r ∈ Ioo 0 R, 0 < deriv c r) ∧
    ∀ c₁ c₂ : ℝ → ℝ, IsRadialSteadySol R c₀ c₁ → (∀ r ∈ Icc 0 R, 0 ≤ c₁ r) →
      IsRadialSteadySol R c₀ c₂ → (∀ r ∈ Icc 0 R, 0 ≤ c₂ r) → EqOn c₁ c₂ (Icc 0 R) :=
  ⟨⟨radialSteadySol R c₀, isRadialSteadySol_radialSteadySol hR hc₀,
      fun _ _ ↦ radialSteadySol_nonneg hR hc₀, contDiffOn_radialSteadySol_Ioc hR hc₀,
      contDiffOn_radialSteadySol_Icc hR hc₀, fun _ hr ↦ radialSteadySol_bounds_Ioo hR hc₀ hr,
      fun _ hr ↦ deriv_radialSteadySol_pos hR hc₀ hr⟩,
    fun _ _ h₁ h₁_nn h₂ h₂_nn _ hr ↦ isRadialSteadySol_unique hR h₁ h₁_nn h₂ h₂_nn _ hr⟩

end Papers.arxiv_2608_22640

end
