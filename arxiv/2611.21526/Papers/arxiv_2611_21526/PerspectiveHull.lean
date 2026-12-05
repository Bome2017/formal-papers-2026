module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan M. Morales, "Second-Order Cone Valid Inequalities for Set-Point Tracking with Energy
Storage", arXiv:2611.21526 (v1), https://arxiv.org/abs/2611.21526. Original paper copyright (c)
2026 Juan M. Morales, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2611_21526.CylinderHull

import Mathlib.Tactic.Positivity

/-!
# Perspective Reformulation with Power Limits and Case-Study Certificate

Formalization of Section 3.1 ("Power Limits: Perspective Reformulation") and the optimality
certificate of Section 4 ("Case Study") of Juan M. Morales, *Second-Order Cone Valid Inequalities
for Set-Point Tracking with Energy Storage* (`arXiv:2611.21526v1`):

1. **Mode-variable set and perspective quadratic**: the single-period mixed-binary set `modeSet`
   (`\mathcal{M}`) with binary mode indicator `u ∈ {0, 1}` and power limits `PbarD`, `PbarC`,
   together with the perspective quadratic function `perspQuad` (`h`).
2. **Perspective hull and rotated SOC representation**: the perspective epigraph set
   `perspectiveHullSet` (`\mathcal{F}`), its rotated second-order cone formulation
   `SatisfiesPerspSOC`, equivalence with `ProperCone.secondOrderCone`, and convexity of
   `perspectiveHullSet`.
3. **Convex hull of the mode-variable set**: proof that `convexHull ℝ (modeSet PbarD PbarC ps)`
   equals `perspectiveHullSet PbarD PbarC ps`.
4. **Domination over the parabolic cylinder**: proof that
   `cylinderQuad ps pd pc ≤ perspQuad ps pd pc u` for `u ∈ [0, 1]` satisfying the boundary
   conditions, with equality iff `u = pc / (pd + pc)`.
5. **Projection and power-limited epigraph hull**: projection `projMode` onto `(z, pd, pc)`,
   characterization of `convexHull ℝ (powerLimitedEpigraph PbarD PbarC ps)`, the cylinder regime
   `pd + pc ≤ min PbarD PbarC` (including the equal-limits identity `PbarD = PbarC`), and the
   explicit discharge-limit and charge-limit second-order cones when `pd + pc > min PbarD PbarC`.
6. **Optimality certificate**: sufficiency of complementarity `pd t * pc t = 0` on a
   minimizer of `cylinderObj` over `naturalRelaxationSet` for global optimality in `operationalSet`.
7. **Non-vacuity and tightness witnesses**: strict separation between `cylinderHullSet` and the
   power-limited convex hull in the `PbarD < pd + pc` cone regime, and a `T = 2` active-schedule
   certificate via `optimal_of_cylinderRelax_compl`.

## Main declarations

- **Mode set & perspective**: `Optimization.SetPointTracking.modeSet`,
  `Optimization.SetPointTracking.perspQuad`,
  `Optimization.SetPointTracking.perspQuad_at_zero`,
  `Optimization.SetPointTracking.perspQuad_at_one`,
  `Optimization.SetPointTracking.perspectiveHullSet`,
  `Optimization.SetPointTracking.perspectiveHullSet_u_bounds`.
- **Rotated SOC & perspective hull**: `Optimization.SetPointTracking.SatisfiesPerspSOC`,
  `Optimization.SetPointTracking.mem_secondOrderCone_persp_iff`,
  `Optimization.SetPointTracking.perspQuad_le_iff_exists_perspSOC`,
  `Optimization.SetPointTracking.mem_perspectiveHullSet_iff_exists_perspSOC`,
  `Optimization.SetPointTracking.convex_perspectiveHullSet`,
  `Optimization.SetPointTracking.modeSet_subset_perspectiveHullSet`,
  `Optimization.SetPointTracking.convexHull_modeSet_eq`.
- **Cylinder domination**: `Optimization.SetPointTracking.cylinderQuad_le_perspQuad`,
  `Optimization.SetPointTracking.perspQuad_eq_cylinderQuad_iff`.
- **Power-limited hull & cones**: `Optimization.SetPointTracking.projMode`,
  `Optimization.SetPointTracking.powerLimitedEpigraph`,
  `Optimization.SetPointTracking.projMode_image_modeSet`,
  `Optimization.SetPointTracking.convexHull_powerLimitedEpigraph_eq`,
  `Optimization.SetPointTracking.mem_convexHull_powerLimitedEpigraph_iff`,
  `Optimization.SetPointTracking.mem_convexHull_powerLimitedEpigraph_of_sum_le_min`,
  `Optimization.SetPointTracking.convexHull_powerLimitedEpigraph_eq_of_eq`,
  `Optimization.SetPointTracking.dischargeConeAffine`,
  `Optimization.SetPointTracking.dischargeConeBound`,
  `Optimization.SetPointTracking.perspQuad_at_dischargeLimit`,
  `Optimization.SetPointTracking.dischargeConeBound_le_iff_mul`,
  `Optimization.SetPointTracking.dischargeConeBound_le_perspQuad_of_lt`,
  `Optimization.SetPointTracking.mem_convexHull_powerLimitedEpigraph_of_discharge_gt`,
  `Optimization.SetPointTracking.chargeConeAffine`,
  `Optimization.SetPointTracking.chargeConeBound`,
  `Optimization.SetPointTracking.perspQuad_at_chargeLimit`,
  `Optimization.SetPointTracking.chargeConeBound_le_iff_mul`,
  `Optimization.SetPointTracking.chargeConeBound_le_perspQuad_of_lt`,
  `Optimization.SetPointTracking.mem_convexHull_powerLimitedEpigraph_of_charge_gt`,
  `Optimization.SetPointTracking.not_discharge_gt_and_charge_gt`.
- **Case-study optimality certificate**:
  `Optimization.SetPointTracking.optimal_of_cylinderRelax_compl`.
- **Witnesses**: `Optimization.SetPointTracking.mem_perspectiveHullSet_diff_modeSet_witness`,
  `Optimization.SetPointTracking.powerLimitedHull_strict_witness`,
  `Optimization.SetPointTracking.optimal_of_cylinderRelax_compl_witness`.

## Source correspondence

Corresponds to `main_STP_Letter.tex` (`arXiv:2611.21526v1`,
Section 3.1 `\label{sec:perspective}` and Section 4 `\label{sec:case_study}`): `\label{eq:M}`,
`\label{eq:persp}`, `\label{prop:perspective}`, `\label{eq:persp_soc}`, and `\label{eq:cone}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Optimization.SetPointTracking

/-! ### 1. Mode-variable set, perspective quadratic, and perspective hull set -/

section PerspectiveDefinitions

/-- Single-period mixed-binary mode-variable set `\mathcal{M}`: tuples `(z, pd, pc, u)` with
nonnegative powers `pd, pc`, binary mode indicator `u ∈ {0, 1}`, power limits `pd ≤ PbarD * (1 - u)`
and `pc ≤ PbarC * u`, and tracking epigraph `(pd - pc - ps) ^ 2 ≤ z`. -/
def modeSet (PbarD PbarC ps : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | 0 ≤ q.2.1 ∧ 0 ≤ q.2.2.1 ∧ (q.2.2.2 = 0 ∨ q.2.2.2 = 1) ∧
    q.2.1 ≤ PbarD * (1 - q.2.2.2) ∧ q.2.2.1 ≤ PbarC * q.2.2.2 ∧
    (q.2.1 - q.2.2.1 - ps) ^ 2 ≤ q.1}

lemma modeSet_def (PbarD PbarC ps : ℝ) :
    modeSet PbarD PbarC ps =
      {q : ℝ × ℝ × ℝ × ℝ | 0 ≤ q.2.1 ∧ 0 ≤ q.2.2.1 ∧ (q.2.2.2 = 0 ∨ q.2.2.2 = 1) ∧
        q.2.1 ≤ PbarD * (1 - q.2.2.2) ∧ q.2.2.1 ≤ PbarC * q.2.2.2 ∧
        (q.2.1 - q.2.2.1 - ps) ^ 2 ≤ q.1} := rfl

@[simp, grind =]
lemma mem_modeSet_iff {PbarD PbarC ps : ℝ} {q : ℝ × ℝ × ℝ × ℝ} :
    q ∈ modeSet PbarD PbarC ps ↔
      0 ≤ q.2.1 ∧ 0 ≤ q.2.2.1 ∧ (q.2.2.2 = 0 ∨ q.2.2.2 = 1) ∧
      q.2.1 ≤ PbarD * (1 - q.2.2.2) ∧ q.2.2.1 ≤ PbarC * q.2.2.2 ∧
      (q.2.1 - q.2.2.1 - ps) ^ 2 ≤ q.1 := Iff.rfl

/-- Perspective quadratic function
`h(pd, pc, u) = pd^2 / (1 - u) + pc^2 / u - 2*ps*(pd - pc) + ps^2`, using Lean's real division
convention `0 ^ 2 / 0 = 0`. -/
noncomputable def perspQuad (ps pd pc u : ℝ) : ℝ :=
  pd ^ 2 / (1 - u) + pc ^ 2 / u - 2 * ps * (pd - pc) + ps ^ 2

lemma perspQuad_def (ps pd pc u : ℝ) :
    perspQuad ps pd pc u = pd ^ 2 / (1 - u) + pc ^ 2 / u - 2 * ps * (pd - pc) + ps ^ 2 := rfl

@[simp, grind =]
lemma perspQuad_apply (ps pd pc u : ℝ) :
    perspQuad ps pd pc u = pd ^ 2 / (1 - u) + pc ^ 2 / u - 2 * ps * (pd - pc) + ps ^ 2 := rfl

/-- At `u = 0` and `pc = 0`, `perspQuad` reduces to the pure-discharge tracking error
`(pd - ps) ^ 2`. -/
theorem perspQuad_at_zero (ps pd : ℝ) : perspQuad ps pd 0 0 = (pd - ps) ^ 2 := by
  simp only [perspQuad_apply, sub_zero, div_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero]
  ring

/-- At `u = 1` and `pd = 0`, `perspQuad` reduces to the pure-charge tracking error
`(pc + ps) ^ 2`. -/
theorem perspQuad_at_one (ps pc : ℝ) : perspQuad ps 0 pc 1 = (pc + ps) ^ 2 := by
  simp only [perspQuad_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self,
    div_zero, div_one, zero_add, zero_sub, mul_neg]
  ring

/-- Symmetry of `perspQuad` under swapping `(pd, pc, ps, u) ↔ (pc, pd, -ps, 1 - u)`. -/
theorem perspQuad_symm (ps pd pc u : ℝ) :
    perspQuad (-ps) pc pd (1 - u) = perspQuad ps pd pc u := by
  simp only [perspQuad_apply, sub_sub_cancel]
  ring

/-- Perspective hull set `\mathcal{F}`: tuples `(z, pd, pc, u)` with `0 ≤ pd ≤ PbarD * (1 - u)`,
`0 ≤ pc ≤ PbarC * u`, and `perspQuad ps pd pc u ≤ z`. -/
def perspectiveHullSet (PbarD PbarC ps : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | 0 ≤ q.2.1 ∧ q.2.1 ≤ PbarD * (1 - q.2.2.2) ∧ 0 ≤ q.2.2.1 ∧
    q.2.2.1 ≤ PbarC * q.2.2.2 ∧ perspQuad ps q.2.1 q.2.2.1 q.2.2.2 ≤ q.1}

lemma perspectiveHullSet_def (PbarD PbarC ps : ℝ) :
    perspectiveHullSet PbarD PbarC ps =
      {q : ℝ × ℝ × ℝ × ℝ | 0 ≤ q.2.1 ∧ q.2.1 ≤ PbarD * (1 - q.2.2.2) ∧ 0 ≤ q.2.2.1 ∧
        q.2.2.1 ≤ PbarC * q.2.2.2 ∧ perspQuad ps q.2.1 q.2.2.1 q.2.2.2 ≤ q.1} := rfl

@[simp, grind =]
lemma mem_perspectiveHullSet_iff {PbarD PbarC ps : ℝ} {q : ℝ × ℝ × ℝ × ℝ} :
    q ∈ perspectiveHullSet PbarD PbarC ps ↔
      0 ≤ q.2.1 ∧ q.2.1 ≤ PbarD * (1 - q.2.2.2) ∧ 0 ≤ q.2.2.1 ∧
      q.2.2.1 ≤ PbarC * q.2.2.2 ∧ perspQuad ps q.2.1 q.2.2.1 q.2.2.2 ≤ q.1 := Iff.rfl

/-- Under positive power limits `0 < PbarD` and `0 < PbarC`, any point `(z, pd, pc, u)` of
`perspectiveHullSet PbarD PbarC ps` satisfies `0 ≤ u ≤ 1` together with the boundary vanishing
conditions `u = 1 → pd = 0` and `u = 0 → pc = 0`. -/
theorem perspectiveHullSet_u_bounds {PbarD PbarC ps z pd pc u : ℝ}
    (hPd : 0 < PbarD) (hPc : 0 < PbarC)
    (hq : (z, pd, pc, u) ∈ perspectiveHullSet PbarD PbarC ps) :
    0 ≤ u ∧ u ≤ 1 ∧ (u = 1 → pd = 0) ∧ (u = 0 → pc = 0) := by
  rw [mem_perspectiveHullSet_iff] at hq
  rcases hq with ⟨hpd0, hpdU, hpc0, hpcU, _⟩
  dsimp only at hpd0 hpdU hpc0 hpcU
  have hu0 : 0 ≤ u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  refine ⟨hu0, hu1, ?_, ?_⟩
  · intro rfl; linarith
  · intro rfl; linarith

end PerspectiveDefinitions

/-! ### 2. Rotated SOC representation and convexity of `perspectiveHullSet` -/

section RotatedSOC

/-- Explicit second-order cone constraint system for the perspective epigraph with auxiliary
variables `wd, wc ≥ 0`. -/
def SatisfiesPerspSOC (ps z pd pc u wd wc : ℝ) : Prop :=
  0 ≤ wd ∧ 0 ≤ wc ∧ wd + wc - 2 * ps * (pd - pc) + ps ^ 2 ≤ z ∧
    WithLp.toLp 2 (wd + 1 - u, WithLp.toLp 2 (2 * pd, wd - 1 + u)) ∈
      ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) ∧
    WithLp.toLp 2 (wc + u, WithLp.toLp 2 (2 * pc, wc - u)) ∈
      ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))

lemma satisfiesPerspSOC_def (ps z pd pc u wd wc : ℝ) :
    SatisfiesPerspSOC ps z pd pc u wd wc =
      (0 ≤ wd ∧ 0 ≤ wc ∧ wd + wc - 2 * ps * (pd - pc) + ps ^ 2 ≤ z ∧
        WithLp.toLp 2 (wd + 1 - u, WithLp.toLp 2 (2 * pd, wd - 1 + u)) ∈
          ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) ∧
        WithLp.toLp 2 (wc + u, WithLp.toLp 2 (2 * pc, wc - u)) ∈
          ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))) := rfl

@[simp, grind =]
lemma satisfiesPerspSOC_iff {ps z pd pc u wd wc : ℝ} :
    SatisfiesPerspSOC ps z pd pc u wd wc ↔
      0 ≤ wd ∧ 0 ≤ wc ∧ wd + wc - 2 * ps * (pd - pc) + ps ^ 2 ≤ z ∧
      WithLp.toLp 2 (wd + 1 - u, WithLp.toLp 2 (2 * pd, wd - 1 + u)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) ∧
      WithLp.toLp 2 (wc + u, WithLp.toLp 2 (2 * pc, wc - u)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) := Iff.rfl

/-- Equivalence between the rotated second-order cone inequality `x ^ 2 ≤ w * y` with `0 ≤ y` (for
`0 ≤ w`) and standard Lorentz second-order cone membership of `(w + y, (2 * x, w - y))`. -/
theorem mem_secondOrderCone_persp_iff {x w y : ℝ} (hw : 0 ≤ w) :
    WithLp.toLp 2 (w + y, WithLp.toLp 2 (2 * x, w - y)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) ↔
      x ^ 2 ≤ w * y ∧ 0 ≤ y := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd]
  have hnormSq : ‖WithLp.toLp 2 (2 * x, w - y)‖ ^ 2 = (2 * x) ^ 2 + (w - y) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  constructor
  · intro h
    have hyAbs : |w - y| ≤ w + y := by
      have hle := (WithLp.norm_snd_le ℝ (WithLp.toLp 2 (2 * x, w - y))).trans h
      simpa only [WithLp.toLp_snd, Real.norm_eq_abs] using hle
    have hy : 0 ≤ y := by linarith [(abs_le.mp hyAbs).2]
    have hsq : ‖WithLp.toLp 2 (2 * x, w - y)‖ ^ 2 ≤ (w + y) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [hnormSq] at hsq
    exact ⟨by linarith, hy⟩
  · rintro ⟨hx, hy⟩
    have hwy : 0 ≤ w + y := add_nonneg hw hy
    refine (sq_le_sq₀ (norm_nonneg _) hwy).mp ?_
    rw [hnormSq]
    linarith

/-- On `u ∈ [0, 1]` satisfying the boundary vanishing conditions `u = 1 → pd = 0` and
`u = 0 → pc = 0`, the perspective inequality `perspQuad ps pd pc u ≤ z` holds if and only if
there exist `wd, wc : ℝ` satisfying `SatisfiesPerspSOC ps z pd pc u wd wc`. -/
theorem perspQuad_le_iff_exists_perspSOC {ps z pd pc u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hpd0 : u = 1 → pd = 0) (hpc0 : u = 0 → pc = 0) :
    perspQuad ps pd pc u ≤ z ↔ ∃ wd wc : ℝ, SatisfiesPerspSOC ps z pd pc u wd wc := by
  constructor
  · intro hz
    let wd : ℝ := pd ^ 2 / (1 - u)
    let wc : ℝ := pc ^ 2 / u
    have hwd : 0 ≤ wd := div_nonneg (sq_nonneg _) (sub_nonneg.mpr hu1)
    have hwc : 0 ≤ wc := div_nonneg (sq_nonneg _) hu0
    refine ⟨wd, wc, ?_⟩
    rw [satisfiesPerspSOC_iff]
    refine ⟨hwd, hwc, ?_, ?_, ?_⟩
    · simpa only [wd, wc, perspQuad_apply] using hz
    · rw [show wd + 1 - u = wd + (1 - u) by ring, show wd - 1 + u = wd - (1 - u) by ring,
        mem_secondOrderCone_persp_iff hwd]
      refine ⟨?_, sub_nonneg.mpr hu1⟩
      rcases eq_or_ne u 1 with rfl | hu1'
      · simp [hpd0 rfl]
      · have hne : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1')
        simp [wd, div_mul_cancel₀ _ hne]
    · rw [mem_secondOrderCone_persp_iff hwc]
      refine ⟨?_, hu0⟩
      rcases eq_or_ne u 0 with rfl | hu0'
      · simp [hpc0 rfl]
      · simp [wc, div_mul_cancel₀ _ hu0']
  · rintro ⟨wd, wc, h⟩
    rw [satisfiesPerspSOC_iff] at h
    rcases h with ⟨hwd, hwc, hz, hsocd, hsocc⟩
    rw [show wd + 1 - u = wd + (1 - u) by ring, show wd - 1 + u = wd - (1 - u) by ring,
      mem_secondOrderCone_persp_iff hwd] at hsocd
    rw [mem_secondOrderCone_persp_iff hwc] at hsocc
    have hleD : pd ^ 2 / (1 - u) ≤ wd := by
      rcases eq_or_ne u 1 with rfl | hu1'
      · simp [hpd0 rfl, hwd]
      · exact (div_le_iff₀ (sub_pos.mpr (lt_of_le_of_ne hu1 hu1'))).mpr hsocd.1
    have hleC : pc ^ 2 / u ≤ wc := by
      rcases eq_or_ne u 0 with rfl | hu0'
      · simp [hpc0 rfl, hwc]
      · exact (div_le_iff₀ (lt_of_le_of_ne hu0 (Ne.symm hu0'))).mpr hsocc.1
    rw [perspQuad_apply]
    linarith

/-- Under positive power limits `0 < PbarD` and `0 < PbarC`, membership in
`perspectiveHullSet PbarD PbarC ps` is equivalent to the linear bounds plus existence of auxiliary
variables `wd, wc` satisfying `SatisfiesPerspSOC`. -/
theorem mem_perspectiveHullSet_iff_exists_perspSOC {PbarD PbarC ps z pd pc u : ℝ}
    (hPd : 0 < PbarD) (hPc : 0 < PbarC) :
    (z, pd, pc, u) ∈ perspectiveHullSet PbarD PbarC ps ↔
      0 ≤ pd ∧ pd ≤ PbarD * (1 - u) ∧ 0 ≤ pc ∧ pc ≤ PbarC * u ∧
        ∃ wd wc : ℝ, SatisfiesPerspSOC ps z pd pc u wd wc := by
  constructor
  · intro hq
    have ⟨hu0, hu1, hpd0, hpc0⟩ := perspectiveHullSet_u_bounds hPd hPc hq
    rw [mem_perspectiveHullSet_iff] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, (perspQuad_le_iff_exists_perspSOC hu0 hu1 hpd0 hpc0).mp h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hu0 : 0 ≤ u := by nlinarith
    have hu1 : u ≤ 1 := by nlinarith
    have hpd0 : u = 1 → pd = 0 := fun hu ↦ by rw [hu] at h2; linarith
    have hpc0 : u = 0 → pc = 0 := fun hu ↦ by rw [hu] at h4; linarith
    rw [mem_perspectiveHullSet_iff]
    exact ⟨h1, h2, h3, h4, (perspQuad_le_iff_exists_perspSOC hu0 hu1 hpd0 hpc0).mpr h5⟩

/-- Under positive power limits `0 < PbarD` and `0 < PbarC`, the perspective hull set
`perspectiveHullSet PbarD PbarC ps` is convex over `ℝ`. -/
theorem convex_perspectiveHullSet {PbarD PbarC ps : ℝ} (hPd : 0 < PbarD) (hPc : 0 < PbarC) :
    Convex ℝ (perspectiveHullSet PbarD PbarC ps) := by
  rw [convex_iff_forall_pos]
  rintro ⟨z₁, pd₁, pc₁, u₁⟩ hq₁ ⟨z₂, pd₂, pc₂, u₂⟩ hq₂ a b ha hb hab
  rw [mem_perspectiveHullSet_iff_exists_perspSOC hPd hPc] at hq₁ hq₂
  rcases hq₁ with ⟨hpd₁, hpdU₁, hpc₁, hpcU₁, wd₁, wc₁, hsoc₁⟩
  rcases hq₂ with ⟨hpd₂, hpdU₂, hpc₂, hpcU₂, wd₂, wc₂, hsoc₂⟩
  rw [satisfiesPerspSOC_iff] at hsoc₁ hsoc₂
  rcases hsoc₁ with ⟨hwd₁, hwc₁, hz₁, hsD₁, hsC₁⟩
  rcases hsoc₂ with ⟨hwd₂, hwc₂, hz₂, hsD₂, hsC₂⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [mem_perspectiveHullSet_iff_exists_perspSOC hPd hPc]
  refine ⟨by nlinarith, ?_, by nlinarith, ?_, a * wd₁ + b * wd₂, a * wc₁ + b * wc₂, ?_⟩
  · calc a * pd₁ + b * pd₂
        ≤ a * (PbarD * (1 - u₁)) + b * (PbarD * (1 - u₂)) := by nlinarith
      _ = PbarD * ((a + b) - (a * u₁ + b * u₂)) := by ring
      _ = PbarD * (1 - (a * u₁ + b * u₂)) := by rw [hab]
  · calc a * pc₁ + b * pc₂
        ≤ a * (PbarC * u₁) + b * (PbarC * u₂) := by nlinarith
      _ = PbarC * (a * u₁ + b * u₂) := by ring
  · rw [satisfiesPerspSOC_iff]
    refine ⟨by nlinarith, by nlinarith, ?_, ?_, ?_⟩
    · calc (a * wd₁ + b * wd₂) + (a * wc₁ + b * wc₂) -
            2 * ps * (a * pd₁ + b * pd₂ - (a * pc₁ + b * pc₂)) + ps ^ 2
          = (a * wd₁ + b * wd₂) + (a * wc₁ + b * wc₂) -
              2 * ps * (a * pd₁ + b * pd₂ - (a * pc₁ + b * pc₂)) + (a + b) * ps ^ 2 := by
              rw [hab, one_mul]
        _ = a * (wd₁ + wc₁ - 2 * ps * (pd₁ - pc₁) + ps ^ 2) +
              b * (wd₂ + wc₂ - 2 * ps * (pd₂ - pc₂) + ps ^ 2) := by ring
        _ ≤ a * z₁ + b * z₂ := by nlinarith
    · have hcone := (ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))).convex
        hsD₁ hsD₂ ha.le hb.le hab
      have hvec :
          WithLp.toLp 2 (a * wd₁ + b * wd₂ + 1 - (a * u₁ + b * u₂),
            WithLp.toLp 2 (2 * (a * pd₁ + b * pd₂), a * wd₁ + b * wd₂ - 1 + (a * u₁ + b * u₂))) =
          a • WithLp.toLp 2 (wd₁ + 1 - u₁, WithLp.toLp 2 (2 * pd₁, wd₁ - 1 + u₁)) +
            b • WithLp.toLp 2 (wd₂ + 1 - u₂, WithLp.toLp 2 (2 * pd₂, wd₂ - 1 + u₂)) := by
        apply (WithLp.equiv 2 (ℝ × WithLp 2 (ℝ × ℝ))).injective
        refine Prod.ext ?_ ?_
        · simp only [WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
            Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          calc a * wd₁ + b * wd₂ + 1 - (a * u₁ + b * u₂)
                = a * wd₁ + b * wd₂ + (a + b) - (a * u₁ + b * u₂) := by rw [hab]
              _ = a * (wd₁ + 1 - u₁) + b * (wd₂ + 1 - u₂) := by ring
        · apply (WithLp.equiv 2 (ℝ × ℝ)).injective
          refine Prod.ext ?_ ?_ <;>
            simp only [WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
              Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          · ring
          · calc a * wd₁ + b * wd₂ - 1 + (a * u₁ + b * u₂)
                = a * wd₁ + b * wd₂ - (a + b) + (a * u₁ + b * u₂) := by rw [hab]
              _ = a * (wd₁ - 1 + u₁) + b * (wd₂ - 1 + u₂) := by ring
      rw [hvec]
      exact hcone
    · have hcone := (ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))).convex
        hsC₁ hsC₂ ha.le hb.le hab
      have hvec :
          WithLp.toLp 2 (a * wc₁ + b * wc₂ + (a * u₁ + b * u₂),
            WithLp.toLp 2 (2 * (a * pc₁ + b * pc₂), a * wc₁ + b * wc₂ - (a * u₁ + b * u₂))) =
          a • WithLp.toLp 2 (wc₁ + u₁, WithLp.toLp 2 (2 * pc₁, wc₁ - u₁)) +
            b • WithLp.toLp 2 (wc₂ + u₂, WithLp.toLp 2 (2 * pc₂, wc₂ - u₂)) := by
        apply (WithLp.equiv 2 (ℝ × WithLp 2 (ℝ × ℝ))).injective
        refine Prod.ext ?_ ?_
        · simp only [WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
            Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          ring
        · apply (WithLp.equiv 2 (ℝ × ℝ)).injective
          refine Prod.ext ?_ ?_ <;>
            simp only [WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
              Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul] <;> ring
      rw [hvec]
      exact hcone

end RotatedSOC

/-! ### 3. Convex hull of `modeSet` -/

section ModeConvexHull

/-- Every point of `modeSet PbarD PbarC ps` lies in `perspectiveHullSet PbarD PbarC ps`. -/
theorem modeSet_subset_perspectiveHullSet (PbarD PbarC ps : ℝ) :
    modeSet PbarD PbarC ps ⊆ perspectiveHullSet PbarD PbarC ps := by
  rintro ⟨z, pd, pc, u⟩ hq
  rw [mem_modeSet_iff] at hq
  rw [mem_perspectiveHullSet_iff]
  rcases hq with ⟨hpd, hpc, hu, hpdU, hpcU, hz⟩
  dsimp only at hpd hpc hu hpdU hpcU hz ⊢
  refine ⟨hpd, hpdU, hpc, hpcU, ?_⟩
  rcases hu with rfl | rfl
  · have hpc0 : pc = 0 := by linarith
    rw [hpc0, perspQuad_at_zero]
    simpa [hpc0] using hz
  · have hpd0 : pd = 0 := by linarith
    rw [hpd0, perspQuad_at_one]
    have heq : (pc + ps) ^ 2 = (0 - pc - ps) ^ 2 := by ring
    rw [heq]
    simpa [hpd0] using hz

/-- Under positive power limits `0 < PbarD` and `0 < PbarC`, the convex hull of the
mode-variable set `modeSet PbarD PbarC ps` equals `perspectiveHullSet PbarD PbarC ps`. -/
theorem convexHull_modeSet_eq {PbarD PbarC ps : ℝ} (hPd : 0 < PbarD) (hPc : 0 < PbarC) :
    convexHull ℝ (modeSet PbarD PbarC ps) = perspectiveHullSet PbarD PbarC ps := by
  refine le_antisymm ?_ ?_
  · exact convexHull_min (modeSet_subset_perspectiveHullSet PbarD PbarC ps)
      (convex_perspectiveHullSet hPd hPc)
  · rintro ⟨z, pd, pc, u⟩ hq
    have ⟨hu0, hu1, hpd0, hpc0⟩ := perspectiveHullSet_u_bounds hPd hPc hq
    rw [mem_perspectiveHullSet_iff] at hq
    rcases hq with ⟨hpd, hpdU, hpc, hpcU, hz⟩
    dsimp only at hpd hpdU hpc hpcU hz
    rcases eq_or_lt_of_le hu0 with rfl | huPos
    · have hpcZ : pc = 0 := hpc0 rfl
      have hmem : (z, pd, pc, (0 : ℝ)) ∈ modeSet PbarD PbarC ps := by
        rw [mem_modeSet_iff]
        refine ⟨hpd, hpc, Or.inl rfl, hpdU, hpcU, ?_⟩
        rw [hpcZ, perspQuad_at_zero] at hz
        simpa [hpcZ] using hz
      exact subset_convexHull ℝ (modeSet PbarD PbarC ps) hmem
    · rcases eq_or_lt_of_le hu1 with rfl | huLt
      · have hpdZ : pd = 0 := hpd0 rfl
        have hmem : (z, pd, pc, (1 : ℝ)) ∈ modeSet PbarD PbarC ps := by
          rw [mem_modeSet_iff]
          refine ⟨hpd, hpc, Or.inr rfl, hpdU, hpcU, ?_⟩
          rw [hpdZ, perspQuad_at_one] at hz
          have heq : (0 - pc - ps) ^ 2 = (pc + ps) ^ 2 := by ring
          dsimp only
          rw [hpdZ, heq]
          exact hz
        exact subset_convexHull ℝ (modeSet PbarD PbarC ps) hmem
      · have h1uPos : 0 < 1 - u := sub_pos.mpr huLt
        set δ : ℝ := z - perspQuad ps pd pc u
        have hδ : 0 ≤ δ := sub_nonneg.mpr hz
        set a : ℝ := pd / (1 - u)
        set b : ℝ := pc / u
        have ha0 : 0 ≤ a := div_nonneg hpd h1uPos.le
        have hb0 : 0 ≤ b := div_nonneg hpc huPos.le
        have haU : a ≤ PbarD := (div_le_iff₀ h1uPos).mpr hpdU
        have hbU : b ≤ PbarC := (div_le_iff₀ huPos).mpr hpcU
        let A : ℝ × ℝ × ℝ × ℝ := ((a - ps) ^ 2 + δ, a, 0, 0)
        let B : ℝ × ℝ × ℝ × ℝ := ((b + ps) ^ 2 + δ, 0, b, 1)
        have hA : A ∈ modeSet PbarD PbarC ps := by
          rw [mem_modeSet_iff]
          refine ⟨ha0, le_rfl, Or.inl rfl, ?_, ?_, ?_⟩
          · simpa [A] using haU
          · simp [A]
          · simp [A, hδ]
        have hB : B ∈ modeSet PbarD PbarC ps := by
          rw [mem_modeSet_iff]
          refine ⟨le_rfl, hb0, Or.inr rfl, ?_, ?_, ?_⟩
          · simp [B]
          · simpa [B] using hbU
          · dsimp [B]
            have heq : (0 - b - ps) ^ 2 = (b + ps) ^ 2 := by ring
            linarith
        have hComb : (1 - u) • A + u • B = (z, pd, pc, u) := by
          have ha_mul : (1 - u) * a = pd := mul_div_cancel₀ pd h1uPos.ne'
          have hb_mul : u * b = pc := mul_div_cancel₀ pc huPos.ne'
          have hpersp : (1 - u) * (a - ps) ^ 2 + u * (b + ps) ^ 2 = perspQuad ps pd pc u := by
            rw [perspQuad_apply]
            have hpd_sq : pd ^ 2 / (1 - u) = (1 - u) * a ^ 2 := by
              dsimp [a]
              field_simp [h1uPos.ne']
            have hpc_sq : pc ^ 2 / u = u * b ^ 2 := by
              dsimp [b]
              field_simp [huPos.ne']
            rw [hpd_sq, hpc_sq, ← ha_mul, ← hb_mul]
            ring
          ext
          · simp only [A, B, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            calc (1 - u) * ((a - ps) ^ 2 + δ) + u * ((b + ps) ^ 2 + δ)
                = ((1 - u) * (a - ps) ^ 2 + u * (b + ps) ^ 2) + ((1 - u) + u) * δ := by ring
              _ = perspQuad ps pd pc u + δ := by rw [hpersp]; ring
              _ = z := by dsimp [δ]; ring
          · simp only [A, B, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
              smul_eq_mul, mul_zero, add_zero]
            exact ha_mul
          · simp only [A, B, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
              smul_eq_mul, mul_zero, zero_add]
            exact hb_mul
          · simp only [A, B, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one, zero_add]
        rw [← hComb]
        exact (convex_convexHull ℝ (modeSet PbarD PbarC ps))
          (subset_convexHull ℝ _ hA) (subset_convexHull ℝ _ hB)
          h1uPos.le huPos.le (sub_add_cancel 1 u)

end ModeConvexHull

/-! ### 4. Domination over the parabolic cylinder -/

section CylinderDomination

private lemma perspQuad_sub_cylinderQuad {ps pd pc u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    perspQuad ps pd pc u - cylinderQuad ps pd pc =
      (u * pd - (1 - u) * pc) ^ 2 / (u * (1 - u)) := by
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu1)
  rw [perspQuad_apply, cylinderQuad_apply]
  field_simp [hu0.ne', h1u]
  ring

/-- On `u ∈ [0, 1]` satisfying the boundary vanishing conditions `u = 1 → pd = 0` and
`u = 0 → pc = 0`, the perspective quadratic dominates the parabolic cylinder:
`cylinderQuad ps pd pc ≤ perspQuad ps pd pc u`. -/
theorem cylinderQuad_le_perspQuad {ps pd pc u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hpd0 : u = 1 → pd = 0) (hpc0 : u = 0 → pc = 0) :
    cylinderQuad ps pd pc ≤ perspQuad ps pd pc u := by
  rcases eq_or_lt_of_le hu0 with rfl | huPos
  · have hpcZ : pc = 0 := hpc0 rfl
    rw [hpcZ, perspQuad_at_zero, cylinderQuad_apply]
    ring_nf
    exact le_rfl
  · rcases eq_or_lt_of_le hu1 with rfl | huLt
    · have hpdZ : pd = 0 := hpd0 rfl
      rw [hpdZ, perspQuad_at_one, cylinderQuad_apply]
      ring_nf
      exact le_rfl
    · have hdiff := perspQuad_sub_cylinderQuad (ps := ps) (pd := pd) (pc := pc) huPos huLt
      have hpos : 0 ≤ (u * pd - (1 - u) * pc) ^ 2 / (u * (1 - u)) :=
        div_nonneg (sq_nonneg _) (mul_nonneg huPos.le (sub_nonneg.mpr huLt.le))
      linarith

/-- When `pd + pc ≠ 0` and `u ∈ [0, 1]` satisfies the boundary vanishing conditions
`u = 1 → pd = 0` and `u = 0 → pc = 0`, `perspQuad ps pd pc u = cylinderQuad ps pd pc` if and
only if `u = pc / (pd + pc)`. -/
theorem perspQuad_eq_cylinderQuad_iff {ps pd pc u : ℝ}
    (hr : pd + pc ≠ 0)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hpd0 : u = 1 → pd = 0) (hpc0 : u = 0 → pc = 0) :
    perspQuad ps pd pc u = cylinderQuad ps pd pc ↔ u = pc / (pd + pc) := by
  rcases eq_or_lt_of_le hu0 with rfl | huPos
  · have hpcZ : pc = 0 := hpc0 rfl
    rw [hpcZ, perspQuad_at_zero, cylinderQuad_apply]
    simp only [add_zero, sub_zero, zero_div]
    refine ⟨fun _ ↦ trivial, fun _ ↦ by ring⟩
  · rcases eq_or_lt_of_le hu1 with rfl | huLt
    · have hpdZ : pd = 0 := hpd0 rfl
      rw [hpdZ, perspQuad_at_one, cylinderQuad_apply]
      have hpcNe : pc ≠ 0 := by simpa [hpdZ] using hr
      simp only [zero_add, zero_sub, mul_neg, div_self hpcNe]
      refine ⟨fun _ ↦ trivial, fun _ ↦ by ring⟩
    · have hdiff := perspQuad_sub_cylinderQuad (ps := ps) (pd := pd) (pc := pc) huPos huLt
      have hden : 0 < u * (1 - u) := mul_pos huPos (sub_pos.mpr huLt)
      rw [← sub_eq_zero, hdiff, div_eq_zero_iff, sq_eq_zero_iff]
      constructor
      · rintro (hnum | hden0)
        · exact eq_div_of_mul_eq hr (by linarith)
        · linarith
      · intro huEq
        left
        have hmul : u * (pd + pc) = pc := (eq_div_iff hr).mp huEq
        linarith

end CylinderDomination

/-! ### 5. Projection onto `(z, pd, pc)` and power-limited convex hull -/

section PowerLimitedHull

/-- Linear projection `(z, pd, pc, u) ↦ (z, pd, pc)` forgetting the mode variable `u`. -/
def projMode : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun q := (q.1, q.2.1, q.2.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma projMode_def (q : ℝ × ℝ × ℝ × ℝ) : projMode q = (q.1, q.2.1, q.2.2.1) := rfl

@[simp, grind =]
lemma projMode_apply (q : ℝ × ℝ × ℝ × ℝ) : projMode q = (q.1, q.2.1, q.2.2.1) := rfl

/-- Single-period tracking epigraph restricted by discharging and charging power limits:
triples `(z, pd, pc) ∈ singlePeriodEpigraph ps` with `pd ≤ PbarD` and `pc ≤ PbarC`. -/
def powerLimitedEpigraph (PbarD PbarC ps : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p ∈ singlePeriodEpigraph ps | p.2.1 ≤ PbarD ∧ p.2.2 ≤ PbarC}

lemma powerLimitedEpigraph_def (PbarD PbarC ps : ℝ) :
    powerLimitedEpigraph PbarD PbarC ps =
      {p : ℝ × ℝ × ℝ | p ∈ singlePeriodEpigraph ps ∧ p.2.1 ≤ PbarD ∧ p.2.2 ≤ PbarC} := rfl

@[simp, grind =]
lemma mem_powerLimitedEpigraph_iff {PbarD PbarC ps : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ powerLimitedEpigraph PbarD PbarC ps ↔
      p ∈ singlePeriodEpigraph ps ∧ p.2.1 ≤ PbarD ∧ p.2.2 ≤ PbarC := Iff.rfl

/-- Under `0 ≤ PbarD` and `0 ≤ PbarC`, the projection of `modeSet PbarD PbarC ps` onto
`(z, pd, pc)` equals `powerLimitedEpigraph PbarD PbarC ps`. -/
theorem projMode_image_modeSet {PbarD PbarC ps : ℝ} (hPd : 0 ≤ PbarD) (hPc : 0 ≤ PbarC) :
    projMode '' modeSet PbarD PbarC ps = powerLimitedEpigraph PbarD PbarC ps := by
  ext ⟨z, pd, pc⟩
  simp only [Set.mem_image, mem_modeSet_iff, projMode_apply, mem_powerLimitedEpigraph_iff,
    mem_singlePeriodEpigraph_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨z', pd', pc', u⟩, ⟨h1, h2, hu, h4, h5, h6⟩, rfl, rfl, rfl⟩
    rcases hu with rfl | rfl
    · have hpc0 : pc' = 0 := by linarith
      exact ⟨⟨h1, h2, h6, by simp [hpc0]⟩, by linarith, by linarith⟩
    · have hpd0 : pd' = 0 := by linarith
      exact ⟨⟨h1, h2, h6, by simp [hpd0]⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hpdP, hpcP⟩
    rcases mul_eq_zero.mp h4 with hpd0 | hpc0
    · refine ⟨(z, pd, pc, 1), ⟨h1, h2, Or.inr rfl, by linarith, by linarith, h3⟩,
        rfl, rfl, rfl⟩
    · refine ⟨(z, pd, pc, 0), ⟨h1, h2, Or.inl rfl, by linarith, by linarith, h3⟩,
        rfl, rfl, rfl⟩

/-- Under positive power limits `0 < PbarD` and `0 < PbarC`, the convex hull of
`powerLimitedEpigraph PbarD PbarC ps` equals the `projMode` image of
`perspectiveHullSet PbarD PbarC ps`. -/
theorem convexHull_powerLimitedEpigraph_eq {PbarD PbarC ps : ℝ}
    (hPd : 0 < PbarD) (hPc : 0 < PbarC) :
    convexHull ℝ (powerLimitedEpigraph PbarD PbarC ps) =
      projMode '' perspectiveHullSet PbarD PbarC ps := by
  rw [← projMode_image_modeSet hPd.le hPc.le, ← LinearMap.image_convexHull,
    convexHull_modeSet_eq hPd hPc]

/-- Membership in `convexHull ℝ (powerLimitedEpigraph PbarD PbarC ps)` is equivalent to
nonnegativity, the joint limit `pd / PbarD + pc / PbarC ≤ 1`, and the existence of a feasible
split `u ∈ [pc / PbarC, 1 - pd / PbarD]` with `perspQuad ps pd pc u ≤ z`. -/
theorem mem_convexHull_powerLimitedEpigraph_iff {PbarD PbarC ps z pd pc : ℝ}
    (hPd : 0 < PbarD) (hPc : 0 < PbarC) :
    (z, pd, pc) ∈ convexHull ℝ (powerLimitedEpigraph PbarD PbarC ps) ↔
      0 ≤ pd ∧ 0 ≤ pc ∧ pd / PbarD + pc / PbarC ≤ 1 ∧
        ∃ u ∈ Set.Icc (pc / PbarC) (1 - pd / PbarD), perspQuad ps pd pc u ≤ z := by
  rw [convexHull_powerLimitedEpigraph_eq hPd hPc]
  simp only [Set.mem_image, mem_perspectiveHullSet_iff, projMode_apply, Prod.mk.injEq,
    Set.mem_Icc]
  constructor
  · rintro ⟨⟨z', pd', pc', u⟩, ⟨hpd, hpdU, hpc, hpcU, hz⟩, rfl, rfl, rfl⟩
    have huLo : pc' / PbarC ≤ u := (div_le_iff₀' hPc).mpr hpcU
    have huHi : u ≤ 1 - pd' / PbarD := by
      have hdiv : pd' / PbarD ≤ 1 - u := (div_le_iff₀' hPd).mpr hpdU
      linarith
    exact ⟨hpd, hpc, by linarith, u, ⟨huLo, huHi⟩, hz⟩
  · rintro ⟨hpd, hpc, _, u, ⟨huLo, huHi⟩, hz⟩
    refine ⟨(z, pd, pc, u), ⟨hpd, ?_, hpc, ?_, hz⟩, rfl, rfl, rfl⟩
    · have hdiv : pd / PbarD ≤ 1 - u := by linarith
      exact (div_le_iff₀' hPd).mp hdiv
    · exact (div_le_iff₀' hPc).mp huLo

/-- **Cylinder regime**: when `0 ≤ pd`, `0 ≤ pc`, and `pd + pc ≤ min PbarD PbarC`, the convex hull
of `powerLimitedEpigraph PbarD PbarC ps` at `(pd, pc)` coincides with the parabolic cylinder
inequality `cylinderQuad ps pd pc ≤ z`. -/
theorem mem_convexHull_powerLimitedEpigraph_of_sum_le_min {PbarD PbarC ps z pd pc : ℝ}
    (hPd : 0 < PbarD) (hPc : 0 < PbarC) (hpd : 0 ≤ pd) (hpc : 0 ≤ pc)
    (hsum : pd + pc ≤ min PbarD PbarC) :
    (z, pd, pc) ∈ convexHull ℝ (powerLimitedEpigraph PbarD PbarC ps) ↔
      cylinderQuad ps pd pc ≤ z := by
  rw [mem_convexHull_powerLimitedEpigraph_iff hPd hPc]
  have hsumD : pd + pc ≤ PbarD := hsum.trans (min_le_left _ _)
  have hsumC : pd + pc ≤ PbarC := hsum.trans (min_le_right _ _)
  constructor
  · rintro ⟨_, _, _, u, ⟨huLo, huHi⟩, hz⟩
    have hu0 : 0 ≤ u := (div_nonneg hpc hPc.le).trans huLo
    have hu1 : u ≤ 1 := huHi.trans (by linarith [div_nonneg hpd hPd.le])
    have hpd0 : u = 1 → pd = 0 := fun hu ↦ by
      rw [hu] at huHi
      have hle0 : pd / PbarD ≤ 0 := by linarith
      exact le_antisymm (((div_le_iff₀ hPd).mp (by simpa using hle0)).trans_eq (zero_mul _)) hpd
    have hpc0 : u = 0 → pc = 0 := fun hu ↦ by
      rw [hu] at huLo
      exact le_antisymm (((div_le_iff₀ hPc).mp (by simpa using huLo)).trans_eq (zero_mul _)) hpc
    exact (cylinderQuad_le_perspQuad hu0 hu1 hpd0 hpc0).trans hz
  · intro hcyl
    have hMinPos : 0 < min PbarD PbarC := lt_min hPd hPc
    refine ⟨hpd, hpc, ?_, ?_⟩
    · calc pd / PbarD + pc / PbarC
          ≤ pd / min PbarD PbarC + pc / min PbarD PbarC := by
            gcongr
            · exact min_le_left _ _
            · exact min_le_right _ _
        _ = (pd + pc) / min PbarD PbarC := (add_div _ _ _).symm
        _ ≤ 1 := (div_le_one hMinPos).mpr hsum
    · rcases eq_or_lt_of_le (add_nonneg hpd hpc) with hr0 | hrPos
      · have hpdZ : pd = 0 := by linarith
        have hpcZ : pc = 0 := by linarith
        refine ⟨0, ⟨by simp [hpcZ], by simp [hpdZ]⟩, ?_⟩
        rw [hpdZ, hpcZ, perspQuad_at_zero]
        simpa [hpdZ, hpcZ, cylinderQuad_apply] using hcyl
      · refine ⟨pc / (pd + pc), ⟨?_, ?_⟩, ?_⟩
        · exact div_le_div_of_nonneg_left hpc hrPos hsumC
        · have h1m : 1 - pc / (pd + pc) = pd / (pd + pc) := by
            field_simp [hrPos.ne']
            ring
          rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, h1m]
          exact div_le_div_of_nonneg_left hpd hrPos hsumD
        · have hu0 : 0 ≤ pc / (pd + pc) := div_nonneg hpc hrPos.le
          have hu1 : pc / (pd + pc) ≤ 1 := (div_le_one hrPos).mpr (by linarith)
          have hpd0 : pc / (pd + pc) = 1 → pd = 0 := fun h ↦ by
            have := (div_eq_one_iff_eq hrPos.ne').mp h
            linarith
          have hpc0 : pc / (pd + pc) = 0 → pc = 0 := fun h ↦
            (div_eq_zero_iff.mp h).resolve_right hrPos.ne'
          rw [(perspQuad_eq_cylinderQuad_iff hrPos.ne' hu0 hu1 hpd0 hpc0).mpr rfl]
          exact hcyl

/-- **Equal power limits**: when `PbarD = PbarC = Pbar > 0`, the convex hull of
`powerLimitedEpigraph Pbar Pbar ps` adds no further conic cuts beyond the parabolic cylinder
and the linear power-sum bound `pd + pc ≤ Pbar`. -/
theorem convexHull_powerLimitedEpigraph_eq_of_eq {Pbar ps : ℝ} (hP : 0 < Pbar) :
    convexHull ℝ (powerLimitedEpigraph Pbar Pbar ps) =
      {p ∈ cylinderHullSet ps | p.2.1 + p.2.2 ≤ Pbar} := by
  refine le_antisymm ?_ ?_
  · refine convexHull_min ?_ ?_
    · rintro ⟨z, pd, pc⟩ hp
      rw [mem_powerLimitedEpigraph_iff, mem_singlePeriodEpigraph_iff] at hp
      rcases hp with ⟨⟨hpd, hpc, hz, hcomp⟩, hpdP, hpcP⟩
      dsimp only at hpd hpc hz hcomp hpdP hpcP
      refine ⟨singlePeriodEpigraph_subset_cylinderHullSet ps ⟨hpd, hpc, hz, hcomp⟩, ?_⟩
      rcases mul_eq_zero.mp hcomp with rfl | rfl <;> linarith
    · rw [convex_iff_forall_pos]
      rintro p ⟨hpC, hpS⟩ q ⟨hqC, hqS⟩ a b ha hb hab
      refine ⟨(convex_cylinderHullSet ps) hpC hqC ha.le hb.le hab, ?_⟩
      simp only [Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.smul_fst, smul_eq_mul]
      calc a * p.2.1 + b * q.2.1 + (a * p.2.2 + b * q.2.2)
          = a * (p.2.1 + p.2.2) + b * (q.2.1 + q.2.2) := by ring
        _ ≤ a * Pbar + b * Pbar := by nlinarith
        _ = Pbar := by rw [← add_mul, hab, one_mul]
  · rintro ⟨z, pd, pc⟩ ⟨hcyl, hsum⟩
    rw [mem_cylinderHullSet_iff] at hcyl
    rcases hcyl with ⟨hpd, hpc, hz⟩
    dsimp only at hpd hpc hz hsum
    exact (mem_convexHull_powerLimitedEpigraph_of_sum_le_min hP hP hpd hpc
      (by simpa [min_self] using hsum)).mpr hz

/-- Affine part `\ell` of the discharge-limit cone inequality:
`PbarD * pd - 2 * ps * (pd - pc) + ps ^ 2`. -/
def dischargeConeAffine (PbarD ps pd pc : ℝ) : ℝ :=
  PbarD * pd - 2 * ps * (pd - pc) + ps ^ 2

lemma dischargeConeAffine_def (PbarD ps pd pc : ℝ) :
    dischargeConeAffine PbarD ps pd pc = PbarD * pd - 2 * ps * (pd - pc) + ps ^ 2 := rfl

@[simp, grind =]
lemma dischargeConeAffine_apply (PbarD ps pd pc : ℝ) :
    dischargeConeAffine PbarD ps pd pc = PbarD * pd - 2 * ps * (pd - pc) + ps ^ 2 := rfl

/-- Right-hand side of the discharge-limit cone inequality when `pd + pc > PbarD`:
`PbarD * pd + PbarD * pc ^ 2 / (PbarD - pd) - 2 * ps * (pd - pc) + ps ^ 2`. -/
noncomputable def dischargeConeBound (PbarD ps pd pc : ℝ) : ℝ :=
  PbarD * pd + PbarD * pc ^ 2 / (PbarD - pd) - 2 * ps * (pd - pc) + ps ^ 2

lemma dischargeConeBound_def (PbarD ps pd pc : ℝ) :
    dischargeConeBound PbarD ps pd pc =
      PbarD * pd + PbarD * pc ^ 2 / (PbarD - pd) - 2 * ps * (pd - pc) + ps ^ 2 := rfl

@[simp, grind =]
lemma dischargeConeBound_apply (PbarD ps pd pc : ℝ) :
    dischargeConeBound PbarD ps pd pc =
      PbarD * pd + PbarD * pc ^ 2 / (PbarD - pd) - 2 * ps * (pd - pc) + ps ^ 2 := rfl

/-- Evaluating `perspQuad` at the upper mode limit `u = 1 - pd / PbarD` yields
`dischargeConeBound PbarD ps pd pc`. -/
theorem perspQuad_at_dischargeLimit {PbarD ps pd pc : ℝ}
    (hPd : 0 < PbarD) (hpd0 : 0 ≤ pd) (hpdLt : pd < PbarD) :
    perspQuad ps pd pc (1 - pd / PbarD) = dischargeConeBound PbarD ps pd pc := by
  have hdiff : PbarD - pd ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpdLt)
  rcases eq_or_lt_of_le hpd0 with rfl | hpdPos
  · simp only [zero_div, sub_zero, perspQuad_at_one, dischargeConeBound_apply, mul_zero,
      mul_div_cancel_left₀ _ hPd.ne']
    ring
  · rw [perspQuad_apply, dischargeConeBound_apply]
    field_simp [hPd.ne', hpdPos.ne', hdiff]
    ring

/-- Bilinear cone form `(z - \ell) * (PbarD - pd) ≥ PbarD * pc ^ 2` of the discharge-limit
inequality for `pd < PbarD`. -/
theorem dischargeConeBound_le_iff_mul {PbarD ps pd pc z : ℝ} (hpdLt : pd < PbarD) :
    dischargeConeBound PbarD ps pd pc ≤ z ↔
      PbarD * pc ^ 2 ≤ (z - dischargeConeAffine PbarD ps pd pc) * (PbarD - pd) := by
  have hpos : 0 < PbarD - pd := sub_pos.mpr hpdLt
  rw [dischargeConeBound_apply, dischargeConeAffine_apply, ← div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- In the discharge-active regime `PbarD < pd + pc` under `pd / PbarD + pc / PbarC ≤ 1`,
any feasible mode split `u ∈ [pc / PbarC, 1 - pd / PbarD]` satisfies `pd < PbarD` and
`dischargeConeBound PbarD ps pd pc ≤ perspQuad ps pd pc u`. -/
theorem dischargeConeBound_le_perspQuad_of_lt {PbarD PbarC ps pd pc u : ℝ}
    (hPd : 0 < PbarD) (hPc : 0 < PbarC) (hpd : 0 ≤ pd) (hpc : 0 ≤ pc)
    (hle : pd / PbarD + pc / PbarC ≤ 1) (hgt : PbarD < pd + pc)
    (hu : u ∈ Set.Icc (pc / PbarC) (1 - pd / PbarD)) :
    pd < PbarD ∧ dischargeConeBound PbarD ps pd pc ≤ perspQuad ps pd pc u := by
  have hpdLe : pd ≤ PbarD := by
    have hdiv : pd / PbarD ≤ 1 := by linarith [div_nonneg hpc hPc.le]
    exact (div_le_one hPd).mp hdiv
  have hpdLt : pd < PbarD := by
    refine lt_of_le_of_ne hpdLe ?_
    rintro rfl
    rw [div_self hPd.ne'] at hle
    have hpc0 : pc = 0 := by
      have hle0 : pc / PbarC ≤ 0 := by linarith
      exact le_antisymm ((div_le_iff₀ hPc).mp (by simpa using hle0) |>.trans_eq (zero_mul _)) hpc
    linarith
  refine ⟨hpdLt, ?_⟩
  rcases hu with ⟨huLo, huHi⟩
  have hpcPos : 0 < pc := by linarith
  have huPos : 0 < u := lt_of_lt_of_le (div_pos hpcPos hPc) huLo
  let u₀ : ℝ := 1 - pd / PbarD
  have hu₀Pos : 0 < u₀ := by
    dsimp [u₀]
    rw [sub_pos, div_lt_one hPd]
    exact hpdLt
  rcases eq_or_lt_of_le hpd with rfl | hpdPos
  · have huLe1 : u ≤ 1 := by simpa [u₀] using huHi
    rw [perspQuad_apply, dischargeConeBound_apply]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add,
      mul_zero, sub_zero, mul_div_cancel_left₀ _ hPd.ne']
    have hdiv : pc ^ 2 ≤ pc ^ 2 / u :=
      (le_div_iff₀ huPos).mpr (mul_le_of_le_one_right (sq_nonneg _) huLe1)
    linarith
  · have hu₀Lt1 : u₀ < 1 := by
      dsimp [u₀]
      linarith [div_pos hpdPos hPd]
    have huLt1 : u < 1 := huHi.trans_lt hu₀Lt1
    have h1uPos : 0 < 1 - u := sub_pos.mpr huLt1
    have hgap : PbarD - pd ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpdLt)
    have hident :
        perspQuad ps pd pc u - dischargeConeBound PbarD ps pd pc =
          (u₀ - u) * (pc ^ 2 / (u * u₀) - PbarD * pd / (1 - u)) := by
      rw [perspQuad_apply, dischargeConeBound_apply]
      dsimp [u₀]
      field_simp [hPd.ne', huPos.ne', h1uPos.ne', hgap]
      ring
    have hterm1 : PbarD * pd / (1 - u) ≤ PbarD ^ 2 := by
      have h1uGe : pd / PbarD ≤ 1 - u := by linarith
      rw [div_le_iff₀ h1uPos]
      calc PbarD * pd = PbarD ^ 2 * (pd / PbarD) := by field_simp [hPd.ne']
        _ ≤ PbarD ^ 2 * (1 - u) := mul_le_mul_of_nonneg_left h1uGe (sq_nonneg PbarD)
    have hterm2 : PbarD ^ 2 ≤ pc ^ 2 / (u * u₀) := by
      have hu₀_eq : u₀ = (PbarD - pd) / PbarD := by dsimp [u₀]; field_simp [hPd.ne']
      have hu₀_sq : PbarD ^ 2 * u₀ ^ 2 = (PbarD - pd) ^ 2 := by
        rw [hu₀_eq]
        field_simp [hPd.ne']
      have hpc_sq : (PbarD - pd) ^ 2 ≤ pc ^ 2 := by
        have hlt : PbarD - pd < pc := by linarith
        nlinarith [sub_pos.mpr hpdLt]
      have hu_mul : u * u₀ ≤ u₀ ^ 2 := by nlinarith
      rw [le_div_iff₀ (mul_pos huPos hu₀Pos)]
      calc PbarD ^ 2 * (u * u₀) ≤ PbarD ^ 2 * u₀ ^ 2 :=
            mul_le_mul_of_nonneg_left hu_mul (sq_nonneg PbarD)
        _ = (PbarD - pd) ^ 2 := hu₀_sq
        _ ≤ pc ^ 2 := hpc_sq
    have hprod : 0 ≤ (u₀ - u) * (pc ^ 2 / (u * u₀) - PbarD * pd / (1 - u)) :=
      mul_nonneg (sub_nonneg.mpr huHi) (sub_nonneg.mpr (hterm1.trans hterm2))
    linarith

/-- **Discharge-limit cone characterization**: when `0 < PbarD`, `0 < PbarC`, `0 ≤ pd`, `0 ≤ pc`,
`pd / PbarD + pc / PbarC ≤ 1`, and `PbarD < pd + pc`, membership in
`convexHull ℝ (powerLimitedEpigraph PbarD PbarC ps)` is equivalent to
`dischargeConeBound PbarD ps pd pc ≤ z`. -/
theorem mem_convexHull_powerLimitedEpigraph_of_discharge_gt {PbarD PbarC ps z pd pc : ℝ}
    (hPd : 0 < PbarD) (hPc : 0 < PbarC) (hpd : 0 ≤ pd) (hpc : 0 ≤ pc)
    (hle : pd / PbarD + pc / PbarC ≤ 1) (hgt : PbarD < pd + pc) :
    (z, pd, pc) ∈ convexHull ℝ (powerLimitedEpigraph PbarD PbarC ps) ↔
      dischargeConeBound PbarD ps pd pc ≤ z := by
  rw [mem_convexHull_powerLimitedEpigraph_iff hPd hPc]
  constructor
  · rintro ⟨_, _, _, u, hu, hz⟩
    exact (dischargeConeBound_le_perspQuad_of_lt hPd hPc hpd hpc hle hgt hu).2.trans hz
  · intro hz
    have hpdLt : pd < PbarD := by
      have hdiv : pd / PbarD ≤ 1 := by linarith [div_nonneg hpc hPc.le]
      have hpdLe : pd ≤ PbarD := (div_le_one hPd).mp hdiv
      refine lt_of_le_of_ne hpdLe ?_
      rintro rfl
      rw [div_self hPd.ne'] at hle
      have hpc0 : pc = 0 := by
        have hle0 : pc / PbarC ≤ 0 := by linarith
        exact le_antisymm ((div_le_iff₀ hPc).mp (by simpa using hle0) |>.trans_eq (zero_mul _)) hpc
      linarith
    refine ⟨hpd, hpc, hle, 1 - pd / PbarD, ⟨by linarith, le_rfl⟩, ?_⟩
    rw [perspQuad_at_dischargeLimit hPd hpd hpdLt]
    exact hz

/-- Affine part of the symmetric charge-limit cone inequality:
`PbarC * pc - 2 * ps * (pd - pc) + ps ^ 2`. -/
def chargeConeAffine (PbarC ps pd pc : ℝ) : ℝ :=
  PbarC * pc - 2 * ps * (pd - pc) + ps ^ 2

lemma chargeConeAffine_def (PbarC ps pd pc : ℝ) :
    chargeConeAffine PbarC ps pd pc = PbarC * pc - 2 * ps * (pd - pc) + ps ^ 2 := rfl

@[simp, grind =]
lemma chargeConeAffine_apply (PbarC ps pd pc : ℝ) :
    chargeConeAffine PbarC ps pd pc = PbarC * pc - 2 * ps * (pd - pc) + ps ^ 2 := rfl

/-- Right-hand side of the symmetric charge-limit cone inequality when `pd + pc > PbarC`:
`PbarC * pc + PbarC * pd ^ 2 / (PbarC - pc) - 2 * ps * (pd - pc) + ps ^ 2`. -/
noncomputable def chargeConeBound (PbarC ps pd pc : ℝ) : ℝ :=
  PbarC * pc + PbarC * pd ^ 2 / (PbarC - pc) - 2 * ps * (pd - pc) + ps ^ 2

lemma chargeConeBound_def (PbarC ps pd pc : ℝ) :
    chargeConeBound PbarC ps pd pc =
      PbarC * pc + PbarC * pd ^ 2 / (PbarC - pc) - 2 * ps * (pd - pc) + ps ^ 2 := rfl

@[simp, grind =]
lemma chargeConeBound_apply (PbarC ps pd pc : ℝ) :
    chargeConeBound PbarC ps pd pc =
      PbarC * pc + PbarC * pd ^ 2 / (PbarC - pc) - 2 * ps * (pd - pc) + ps ^ 2 := rfl

private lemma chargeConeAffine_eq_dischargeConeAffine (PbarC ps pd pc : ℝ) :
    chargeConeAffine PbarC ps pd pc = dischargeConeAffine PbarC (-ps) pc pd := by
  simp only [chargeConeAffine_apply, dischargeConeAffine_apply]
  ring

private lemma chargeConeBound_eq_dischargeConeBound (PbarC ps pd pc : ℝ) :
    chargeConeBound PbarC ps pd pc = dischargeConeBound PbarC (-ps) pc pd := by
  simp only [chargeConeBound_apply, dischargeConeBound_apply]
  ring

/-- Evaluating `perspQuad` at the lower mode limit `u = pc / PbarC` yields
`chargeConeBound PbarC ps pd pc`. -/
theorem perspQuad_at_chargeLimit {PbarC ps pd pc : ℝ}
    (hPc : 0 < PbarC) (hpc0 : 0 ≤ pc) (hpcLt : pc < PbarC) :
    perspQuad ps pd pc (pc / PbarC) = chargeConeBound PbarC ps pd pc := by
  rw [← perspQuad_symm, chargeConeBound_eq_dischargeConeBound]
  exact perspQuad_at_dischargeLimit hPc hpc0 hpcLt

/-- Bilinear cone form `(z - \ell) * (PbarC - pc) ≥ PbarC * pd ^ 2` of the charge-limit
inequality for `pc < PbarC`. -/
theorem chargeConeBound_le_iff_mul {PbarC ps pd pc z : ℝ} (hpcLt : pc < PbarC) :
    chargeConeBound PbarC ps pd pc ≤ z ↔
      PbarC * pd ^ 2 ≤ (z - chargeConeAffine PbarC ps pd pc) * (PbarC - pc) := by
  rw [chargeConeBound_eq_dischargeConeBound, chargeConeAffine_eq_dischargeConeAffine]
  exact dischargeConeBound_le_iff_mul hpcLt

/-- In the charge-active regime `PbarC < pd + pc` under `pd / PbarD + pc / PbarC ≤ 1`,
any feasible mode split `u ∈ [pc / PbarC, 1 - pd / PbarD]` satisfies `pc < PbarC` and
`chargeConeBound PbarC ps pd pc ≤ perspQuad ps pd pc u`. -/
theorem chargeConeBound_le_perspQuad_of_lt {PbarD PbarC ps pd pc u : ℝ}
    (hPd : 0 < PbarD) (hPc : 0 < PbarC) (hpd : 0 ≤ pd) (hpc : 0 ≤ pc)
    (hle : pd / PbarD + pc / PbarC ≤ 1) (hgt : PbarC < pd + pc)
    (hu : u ∈ Set.Icc (pc / PbarC) (1 - pd / PbarD)) :
    pc < PbarC ∧ chargeConeBound PbarC ps pd pc ≤ perspQuad ps pd pc u := by
  rw [chargeConeBound_eq_dischargeConeBound, ← perspQuad_symm]
  have hu' : 1 - u ∈ Set.Icc (pd / PbarD) (1 - pc / PbarC) :=
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  exact dischargeConeBound_le_perspQuad_of_lt hPc hPd hpc hpd
    (by linarith) (by linarith) hu'

/-- **Charge-limit cone characterization**: when `0 < PbarD`, `0 < PbarC`, `0 ≤ pd`, `0 ≤ pc`,
`pd / PbarD + pc / PbarC ≤ 1`, and `PbarC < pd + pc`, membership in
`convexHull ℝ (powerLimitedEpigraph PbarD PbarC ps)` is equivalent to
`chargeConeBound PbarC ps pd pc ≤ z`. -/
theorem mem_convexHull_powerLimitedEpigraph_of_charge_gt {PbarD PbarC ps z pd pc : ℝ}
    (hPd : 0 < PbarD) (hPc : 0 < PbarC) (hpd : 0 ≤ pd) (hpc : 0 ≤ pc)
    (hle : pd / PbarD + pc / PbarC ≤ 1) (hgt : PbarC < pd + pc) :
    (z, pd, pc) ∈ convexHull ℝ (powerLimitedEpigraph PbarD PbarC ps) ↔
      chargeConeBound PbarC ps pd pc ≤ z := by
  have hsymm : (z, pd, pc) ∈ convexHull ℝ (powerLimitedEpigraph PbarD PbarC ps) ↔
      (z, pc, pd) ∈ convexHull ℝ (powerLimitedEpigraph PbarC PbarD (-ps)) := by
    rw [mem_convexHull_powerLimitedEpigraph_iff hPd hPc,
      mem_convexHull_powerLimitedEpigraph_iff hPc hPd]
    constructor
    · rintro ⟨h1, h2, h3, u, hu, hz⟩
      refine ⟨h2, h1, by linarith, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
      simpa only [perspQuad_symm] using hz
    · rintro ⟨h1, h2, h3, u, hu, hz⟩
      refine ⟨h2, h1, by linarith, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
      rw [← perspQuad_symm]
      simpa only [neg_neg, sub_sub_cancel] using hz
  rw [hsymm, chargeConeBound_eq_dischargeConeBound]
  exact mem_convexHull_powerLimitedEpigraph_of_discharge_gt hPc hPd hpc hpd
    (by linarith) (by linarith)

/-- Under `0 ≤ pd`, `0 ≤ pc`, and `pd / PbarD + pc / PbarC ≤ 1` with `0 < PbarD` and
`0 < PbarC`, the discharge-cone regime `PbarD < pd + pc` and the charge-cone regime
`PbarC < pd + pc` are mutually exclusive. -/
theorem not_discharge_gt_and_charge_gt {PbarD PbarC pd pc : ℝ}
    (hPd : 0 < PbarD) (hPc : 0 < PbarC) (hpd : 0 ≤ pd) (hpc : 0 ≤ pc)
    (hle : pd / PbarD + pc / PbarC ≤ 1) :
    ¬ (PbarD < pd + pc ∧ PbarC < pd + pc) := by
  rintro ⟨hD, hC⟩
  have hMaxPos : 0 < max PbarD PbarC := lt_max_of_lt_left hPd
  have hsum : (pd + pc) / max PbarD PbarC ≤ 1 := by
    calc (pd + pc) / max PbarD PbarC
        = pd / max PbarD PbarC + pc / max PbarD PbarC := add_div _ _ _
      _ ≤ pd / PbarD + pc / PbarC := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ ≤ 1 := hle
  have hleMax : pd + pc ≤ max PbarD PbarC := (div_le_one hMaxPos).mp hsum
  exact not_lt_of_ge hleMax (max_lt hD hC)

end PowerLimitedHull

/-! ### 6. Optimality certificate for the parabolic cylinder relaxation -/

section CaseStudyCertificate

/-- Optimality certificate for the parabolic cylinder relaxation: if `x` lies in
`naturalRelaxationSet`, minimizes the parabolic cylinder objective `cylinderObj ps` over
`naturalRelaxationSet`, and satisfies complementarity `x.1 t * x.2.1 t = 0` for all `t : Fin T`,
then `x` is feasible for `operationalSet`, globally minimizes `trackingObj ps` on `operationalSet`,
and attains zero relaxation gap `trackingObj ps x.1 x.2.1 = cylinderObj ps x.1 x.2.1`. -/
theorem optimal_of_cylinderRelax_compl {T : ℕ}
    {PbarD PbarC sLo sHi etaD etaC delta s0 : ℝ} {ps : Fin T → ℝ}
    {x : (Fin T → ℝ) × (Fin T → ℝ) × (Fin T → ℝ)}
    (hx : x ∈ naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0)
    (hMin : IsMinOn (fun y ↦ cylinderObj ps y.1 y.2.1)
      (naturalRelaxationSet PbarD PbarC sLo sHi etaD etaC delta s0) x)
    (hCompl : ∀ t : Fin T, x.1 t * x.2.1 t = 0) :
    x ∈ operationalSet PbarD PbarC sLo sHi etaD etaC delta s0 ∧
      IsMinOn (fun y ↦ trackingObj ps y.1 y.2.1)
        (operationalSet PbarD PbarC sLo sHi etaD etaC delta s0) x ∧
      trackingObj ps x.1 x.2.1 = cylinderObj ps x.1 x.2.1 := by
  have hxOp : x ∈ operationalSet PbarD PbarC sLo sHi etaD etaC delta s0 := by
    rw [mem_naturalRelaxationSet_iff] at hx
    rw [mem_operationalSet_iff]
    intro t
    rcases hx t with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hCompl t⟩
  have hEq : trackingObj ps x.1 x.2.1 = cylinderObj ps x.1 x.2.1 :=
    (cylinderObj_eq_trackingObj_of_mem_operationalSet hxOp).symm
  refine ⟨hxOp, ?_, hEq⟩
  intro y hy
  calc trackingObj ps x.1 x.2.1
      = cylinderObj ps x.1 x.2.1 := hEq
    _ ≤ cylinderObj ps y.1 y.2.1 :=
        hMin (operationalSet_subset_naturalRelaxationSet _ _ _ _ _ _ _ _ hy)
    _ = trackingObj ps y.1 y.2.1 := cylinderObj_eq_trackingObj_of_mem_operationalSet hy

end CaseStudyCertificate

/-! ### 7. Non-vacuity and tightness witnesses -/

section Witnesses

/-- Non-vacuity witness for `perspectiveHullSet` and `SatisfiesPerspSOC`: the fractional-mode
point `(5 / 2, 1 / 2, 1, 1 / 2)` lies in `perspectiveHullSet 1 2 0 \ modeSet 1 2 0` and admits
an explicit `SatisfiesPerspSOC` certificate. -/
theorem mem_perspectiveHullSet_diff_modeSet_witness :
    ((5 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ), (1 / 2 : ℝ)) ∈
        perspectiveHullSet 1 2 0 \ modeSet 1 2 0 ∧
      ∃ wd wc : ℝ, SatisfiesPerspSOC 0 (5 / 2) (1 / 2) 1 (1 / 2) wd wc := by
  have hmem : ((5 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ), (1 / 2 : ℝ)) ∈ perspectiveHullSet 1 2 0 := by
    rw [mem_perspectiveHullSet_iff, perspQuad_apply]
    norm_num
  have hnot : ((5 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ), (1 / 2 : ℝ)) ∉ modeSet 1 2 0 := by
    rw [mem_modeSet_iff]
    norm_num
  refine ⟨⟨hmem, hnot⟩, ?_⟩
  exact ((mem_perspectiveHullSet_iff_exists_perspSOC zero_lt_one zero_lt_two).mp hmem).2.2.2.2

/-- Strict tightness of the power-limited hull over the parabolic cylinder in the discharge-limit
cone regime: for `PbarD = 1, PbarC = 2, ps = 0, pd = 1 / 2, pc = 1`, the point `(9 / 4, 1 / 2, 1)`
lies in `cylinderHullSet 0` yet outside `convexHull ℝ (powerLimitedEpigraph 1 2 0)`, while
`(5 / 2, 1 / 2, 1)` lies in the power-limited hull. -/
theorem powerLimitedHull_strict_witness :
    ((9 / 4 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ cylinderHullSet 0 ∧
      ((9 / 4 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∉ convexHull ℝ (powerLimitedEpigraph 1 2 0) ∧
      ((5 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ convexHull ℝ (powerLimitedEpigraph 1 2 0) := by
  have hcyl : ((9 / 4 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ cylinderHullSet 0 := by
    rw [mem_cylinderHullSet_iff, cylinderQuad_apply]
    norm_num
  have h94 : ((9 / 4 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∉ convexHull ℝ (powerLimitedEpigraph 1 2 0) := by
    rw [mem_convexHull_powerLimitedEpigraph_of_discharge_gt zero_lt_one zero_lt_two
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), dischargeConeBound_apply]
    norm_num
  have h52 : ((5 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ convexHull ℝ (powerLimitedEpigraph 1 2 0) := by
    rw [mem_convexHull_powerLimitedEpigraph_of_discharge_gt zero_lt_one zero_lt_two
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), dischargeConeBound_apply]
    norm_num
  exact ⟨hcyl, h94, h52⟩

/-- Concrete `T = 2` witness firing `optimal_of_cylinderRelax_compl` on an active schedule with
charging at `t = 0` (`pc 0 = 5 / 4`) and discharging at `t = 1` (`pd 1 = 1 / 2`) matching the
reference signal `ps = ![-(5 / 4), 1 / 2]` with zero tracking error. -/
theorem optimal_of_cylinderRelax_compl_witness :
    let ps : Fin 2 → ℝ := ![-(5 / 4 : ℝ), 1 / 2]
    let x : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
      (![(0 : ℝ), 1 / 2], ![5 / 4, 0], ![3, 2])
    x ∈ operationalSet (T := 2) 2 3 1 5 (1 / 2) (4 / 5) 1 2 ∧
      IsMinOn (fun y ↦ trackingObj ps y.1 y.2.1)
        (operationalSet (T := 2) 2 3 1 5 (1 / 2) (4 / 5) 1 2) x ∧
      trackingObj ps x.1 x.2.1 = 0 := by
  intro ps x
  have hx : x ∈ naturalRelaxationSet (T := 2) 2 3 1 5 (1 / 2) (4 / 5) 1 2 :=
    operationalSet_subset_naturalRelaxationSet _ _ _ _ _ _ _ _ operationalSet_witness_mem
  have hzero : cylinderObj ps x.1 x.2.1 = 0 := by
    rw [cylinderObj_apply, Fin.sum_univ_two]
    simp only [ps, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      cylinderQuad_apply]
    norm_num
  have hMin : IsMinOn (fun y ↦ cylinderObj ps y.1 y.2.1)
      (naturalRelaxationSet (T := 2) 2 3 1 5 (1 / 2) (4 / 5) 1 2) x := by
    intro y hy
    rw [mem_naturalRelaxationSet_iff] at hy
    dsimp only
    rw [hzero]
    exact cylinderObj_nonneg ps (fun t ↦ (hy t).1) (fun t ↦ (hy t).2.2.1)
  have hCompl : ∀ t : Fin 2, x.1 t * x.2.1 t = 0 := by
    intro t
    fin_cases t <;> norm_num [x]
  rcases optimal_of_cylinderRelax_compl hx hMin hCompl with ⟨hxOp, hMinOp, hEq⟩
  exact ⟨hxOp, hMinOp, hEq.trans hzero⟩

end Witnesses

end Optimization.SetPointTracking
