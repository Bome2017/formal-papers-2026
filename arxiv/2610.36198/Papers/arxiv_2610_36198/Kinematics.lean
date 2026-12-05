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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kinematics, Seth–Hill Strains, and Pantograph-Inspired Stored Energies

Formalizes Section 2.1 (one-dimensional finite-strain kinematics and the Seth–Hill strain family)
and Section 3 (discrete pantographic kinematics, finite-strain continuum limits, and matched
pantograph-inspired second-gradient stored energies) of R. S. Hallyburton, I. Giorgio, and
C. Rodriguez, *One-dimensional second-gradient elasticity: pantograph-inspired energies and
solitary waves* (`arXiv:2610.36198v1`).

## Main declarations

* `isBigO_taylor_sub_of_contDiffAt`: `O((x - x_0)^{n+1})` Taylor remainder bound for `C^{n+1}` maps.
* `sethHillStrain`: the normalized one-parameter Seth–Hill family `\eta_m(F)` with `\eta_0 = \log`.
* `tendsto_sethHillStrain_zero`: continuous limit `\lim_{m \to 0} (F^m - 1)/m = \log F`.
* `sethHillStrain_taylor`: second-order expansion `\eta_m(1 + u) = u + \frac{m-1}{2} u^2 + O(u^3)`.
* `sethHillStrain_range_eq_univ_iff`: Hencky (`m = 0`) is the unique Seth–Hill strain mapping
  `(0, \infty)` onto `\mathbb{R}`.
* `NormalizedStrain`: smooth strictly increasing normalized strain measure `\eta : J \to \mathbb{R}`
  on an open interval `J \subseteq (0, \infty)` containing `1`, with smooth inverse
  `NormalizedStrain.inv` on `NormalizedStrain.range`.
* `sethHillNormalizedStrain`, `engineeringNormalizedStrain`, `greenLagrangeNormalizedStrain`,
  `henckyNormalizedStrain`: canonical instances of `NormalizedStrain`.
* `matchedEnergy`, `mixedEnergy`: matched and mixed pantograph-inspired second-gradient stored
  energy densities, plus reference-state linearization and global-minimizer properties.
* `discreteStretch`, `discreteGrad`, `discretePantographicEnergy`: discrete pantographic chain
  kinematics and finite-difference Taylor expansions.

## Source correspondence

Corresponds to `1D_SG_Elasticity_v26.tex`, Section 2.1
(lines 329–487) and Section 3
(lines 793–1171, `\label{pantographic-discrete-bond-strains}` through
`\label{mixed-pantographic-energy-family}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36198

open Filter Set Topology Asymptotics

/-! ### Taylor Remainder Helper -/

/-- If `f : \mathbb{R} \to \mathbb{R}` is `C^{n+1}` at `x_0`, then its `n`-th Taylor polynomial
approximates `f` up to `O((x - x_0)^{n+1})` as `x \to x_0`. -/
theorem isBigO_taylor_sub_of_contDiffAt {f : ℝ → ℝ} {x₀ : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f x₀) :
    (fun x : ℝ ↦ f x - ∑ k ∈ Finset.range (n + 1),
      (iteratedDeriv k f x₀ / (k.factorial : ℝ)) * (x - x₀) ^ k) =O[𝓝 x₀]
      (fun x : ℝ ↦ (x - x₀) ^ (n + 1)) := by
  rcases hf.contDiffOn (m := (n + 1 : ℕ)) le_rfl (by simp) with ⟨u, hu_nhds, hu_cd⟩
  rcases Metric.mem_nhds_iff.mp hu_nhds with ⟨δ, hδ, hball⟩
  have hcd_ball : ContDiffOn ℝ (n + 1 : ℕ) f (Metric.ball x₀ δ) := hu_cd.mono hball
  have hx₀_ball : x₀ ∈ Metric.ball x₀ δ := Metric.mem_ball_self hδ
  have hlittle := taylor_isLittleO (convex_ball x₀ δ) hx₀_ball hcd_ball
  have hnhds_eq : 𝓝[Metric.ball x₀ δ] x₀ = 𝓝 x₀ :=
    nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x₀ hδ)
  rw [hnhds_eq] at hlittle
  have hbig : (fun x ↦ f x - taylorWithinEval f (n + 1) (Metric.ball x₀ δ) x₀ x) =O[𝓝 x₀]
      (fun x ↦ (x - x₀) ^ (n + 1)) := hlittle.isBigO
  have hiter_eq : ∀ k : ℕ, iteratedDerivWithin k f (Metric.ball x₀ δ) x₀ = iteratedDeriv k f x₀ :=
    fun k ↦ iteratedDerivWithin_of_isOpen Metric.isOpen_ball hx₀_ball
  have heval : ∀ x : ℝ, taylorWithinEval f (n + 1) (Metric.ball x₀ δ) x₀ x =
      (∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f x₀ / (k.factorial : ℝ)) * (x - x₀) ^ k) +
      (iteratedDeriv (n + 1) f x₀ / ((n + 1).factorial : ℝ)) * (x - x₀) ^ (n + 1) := by
    intro x
    rw [taylor_within_apply, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hiter_eq k, smul_eq_mul]
      ring
    · rw [hiter_eq (n + 1), smul_eq_mul]
      ring
  have hterm : (fun x : ℝ ↦
      (iteratedDeriv (n + 1) f x₀ / ((n + 1).factorial : ℝ)) * (x - x₀) ^ (n + 1)) =O[𝓝 x₀]
      (fun x : ℝ ↦ (x - x₀) ^ (n + 1)) :=
    (isBigO_refl _ _).const_mul_left _
  have hsum := hbig.add hterm
  refine hsum.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [heval x]
  ring

/-! ### Section 2.1: One-Dimensional Kinematics and Seth–Hill Strains -/

/-- The one-dimensional Seth–Hill family of normalized finite-strain measures:
`\eta_m(F) = (F^m - 1) / m` for `m ≠ 0` and `\eta_0(F) = \log F`. -/
noncomputable def sethHillStrain (m F : ℝ) : ℝ :=
  if m = 0 then Real.log F else (F ^ m - 1) / m

lemma sethHillStrain_def (m F : ℝ) :
    sethHillStrain m F = if m = 0 then Real.log F else (F ^ m - 1) / m := by
  rfl

/-- Evaluation of the Seth–Hill strain at `m = 0` yields the Hencky (logarithmic) strain. -/
@[simp]
lemma sethHillStrain_zero (F : ℝ) : sethHillStrain 0 F = Real.log F := by
  simp [sethHillStrain]

/-- Evaluation of the Seth–Hill strain for `m ≠ 0`. -/
lemma sethHillStrain_of_ne_zero {m : ℝ} (hm : m ≠ 0) (F : ℝ) :
    sethHillStrain m F = (F ^ m - 1) / m := by
  simp [sethHillStrain, hm]

/-- Evaluation at `m = 1` yields the engineering strain `F - 1`. -/
@[simp]
lemma sethHillStrain_one (F : ℝ) : sethHillStrain 1 F = F - 1 := by
  simp [sethHillStrain]

/-- Evaluation at `m = 2` yields the Green–Lagrange strain `(F^2 - 1) / 2`. -/
@[simp]
lemma sethHillStrain_two (F : ℝ) : sethHillStrain 2 F = (F ^ 2 - 1) / 2 := by
  rw [sethHillStrain_of_ne_zero two_ne_zero, Real.rpow_two]

/-- Every Seth–Hill strain vanishes at the natural stretch `F = 1`. -/
@[simp]
lemma sethHillStrain_apply_one (m : ℝ) : sethHillStrain m 1 = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp [sethHillStrain, hm]

/-- Orientation-preserving one-dimensional motions with strictly positive stretch on an interval
are strictly increasing and therefore injective. -/
theorem motion_strictMonoOn_of_deriv_pos {I : Set ℝ} (hI : Convex ℝ I) {χ : ℝ → ℝ}
    (hcont : ContinuousOn χ I) (hpos : ∀ X ∈ interior I, 0 < deriv χ X) :
    StrictMonoOn χ I :=
  strictMonoOn_of_deriv_pos hI hcont fun x hx ↦ hpos x hx

/-- For any stretch `F > 0`, the logarithmic (Hencky) strain arises continuously as
`\lim_{m \to 0} (F^m - 1) / m = \log F`. -/
theorem tendsto_sethHillStrain_zero {F : ℝ} (hF : 0 < F) :
    Tendsto (fun m : ℝ ↦ sethHillStrain m F) (𝓝 0) (𝓝 (Real.log F)) := by
  have hderiv : HasDerivAt (fun m : ℝ ↦ F ^ m) (F ^ (0 : ℝ) * Real.log F) 0 :=
    (Real.hasStrictDerivAt_const_rpow hF 0).hasDerivAt
  rw [Real.rpow_zero, one_mul] at hderiv
  rw [hasDerivAt_iff_tendsto_slope] at hderiv
  have hslope : Tendsto (fun m : ℝ ↦ (F ^ m - 1) / m) (𝓝[≠] 0) (𝓝 (Real.log F)) := by
    refine hderiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m hm
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul, Real.rpow_zero]
  rw [Metric.tendsto_nhds] at hslope ⊢
  intro ε hε
  have hev := eventually_nhdsWithin_iff.mp (hslope ε hε)
  filter_upwards [hev] with m hm
  by_cases hm0 : m = 0
  · subst hm0; simpa using hε
  · rw [sethHillStrain_of_ne_zero hm0]
    exact hm hm0

/-- Derivative of the Seth–Hill strain `\eta_m(F)` is `F^{m-1}` for every `F > 0`. -/
theorem hasDerivAt_sethHillStrain (m : ℝ) {F : ℝ} (hF : 0 < F) :
    HasDerivAt (sethHillStrain m) (F ^ (m - 1)) F := by
  by_cases hm : m = 0
  · subst hm
    have hfun : sethHillStrain 0 = Real.log := funext sethHillStrain_zero
    rw [hfun, zero_sub, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hF.ne'
  · have hfun : sethHillStrain m = fun x ↦ (x ^ m - 1) / m :=
      funext (sethHillStrain_of_ne_zero hm)
    rw [hfun]
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ m - 1) (m * F ^ (m - 1)) F := by
      simpa using (Real.hasDerivAt_rpow_const (p := m) (Or.inl hF.ne')).sub_const 1
    have h2 := h1.div_const m
    rwa [mul_div_cancel_left₀ _ hm] at h2

/-- Pointwise derivative formula `\eta_m'(F) = F^{m-1}` for `F > 0`. -/
lemma deriv_sethHillStrain (m : ℝ) {F : ℝ} (hF : 0 < F) :
    deriv (sethHillStrain m) F = F ^ (m - 1) :=
  (hasDerivAt_sethHillStrain m hF).deriv

/-- Normalization `\eta_m'(1) = 1` for every Seth–Hill parameter `m`. -/
@[simp]
lemma deriv_sethHillStrain_one (m : ℝ) : deriv (sethHillStrain m) 1 = 1 := by
  rw [deriv_sethHillStrain m zero_lt_one, Real.one_rpow]

/-- Strict positivity `\eta_m'(F) > 0` for every `F > 0`. -/
lemma deriv_sethHillStrain_pos (m : ℝ) {F : ℝ} (hF : 0 < F) :
    0 < deriv (sethHillStrain m) F := by
  rw [deriv_sethHillStrain m hF]
  exact Real.rpow_pos_of_pos hF _

/-- Smoothness (`C^\infty`) of `\eta_m` on `(0, \infty)`. -/
theorem contDiffOn_sethHillStrain (m : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sethHillStrain m) (Ioi 0) := by
  by_cases hm : m = 0
  · subst hm
    have hfun : sethHillStrain 0 = Real.log := funext sethHillStrain_zero
    rw [hfun]
    intro x hx
    exact (Real.contDiffAt_log.mpr (ne_of_gt hx)).contDiffWithinAt
  · have hfun : sethHillStrain m = fun x ↦ (x ^ m - 1) / m :=
      funext (sethHillStrain_of_ne_zero hm)
    rw [hfun]
    refine ContDiffOn.div_const ?_ m
    refine ContDiffOn.sub ?_ contDiffOn_const
    intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt

/-- Every Seth–Hill strain is strictly increasing on `(0, \infty)`. -/
theorem strictMonoOn_sethHillStrain (m : ℝ) :
    StrictMonoOn (sethHillStrain m) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (contDiffOn_sethHillStrain m).continuousOn ?_
  intro x hx
  rw [interior_Ioi] at hx
  exact deriv_sethHillStrain_pos m hx

/-- Image of `(0, \infty)` under the Seth–Hill strain `\eta_m`:
`(-1/m, \infty)` for `m > 0`, `\mathbb{R}` for `m = 0`, and `(-\infty, -1/m)` for `m < 0`. -/
theorem image_sethHillStrain_Ioi (m : ℝ) :
    sethHillStrain m '' Ioi 0 =
      if 0 < m then Ioi (-1 / m)
      else if m < 0 then Iio (-1 / m)
      else univ := by
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · simp only [not_lt.mpr hm_neg.le, ↓reduceIte, hm_neg]
    ext y
    constructor
    · rintro ⟨F, hF, rfl⟩
      rw [sethHillStrain_of_ne_zero hm_neg.ne, mem_Iio]
      have hFp : 0 < F ^ m := Real.rpow_pos_of_pos hF m
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.mpr hm_neg)
    · intro hy
      rw [mem_Iio] at hy
      have hpos : 0 < 1 + m * y := by
        have hmul : m * (-1 / m) < m * y := mul_lt_mul_of_neg_left hy hm_neg
        have : m * (-1 / m) = -1 := by field_simp [hm_neg.ne]
        linarith
      refine ⟨(1 + m * y) ^ m⁻¹, Real.rpow_pos_of_pos hpos _, ?_⟩
      rw [sethHillStrain_of_ne_zero hm_neg.ne, ← Real.rpow_mul hpos.le,
        inv_mul_cancel₀ hm_neg.ne, Real.rpow_one]
      field_simp [hm_neg.ne]
      ring
  · simp only [lt_self_iff_false, ↓reduceIte, sethHillStrain_zero]
    ext y
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Real.exp y, Real.exp_pos y, Real.log_exp y⟩⟩
  · simp only [hm_pos, ↓reduceIte]
    ext y
    constructor
    · rintro ⟨F, hF, rfl⟩
      rw [sethHillStrain_of_ne_zero hm_pos.ne', mem_Ioi]
      have hFp : 0 < F ^ m := Real.rpow_pos_of_pos hF m
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hm_pos)
    · intro hy
      rw [mem_Ioi] at hy
      have hpos : 0 < 1 + m * y := by
        have hmul : m * (-1 / m) < m * y := mul_lt_mul_of_pos_left hy hm_pos
        have : m * (-1 / m) = -1 := by field_simp [hm_pos.ne']
        linarith
      refine ⟨(1 + m * y) ^ m⁻¹, Real.rpow_pos_of_pos hpos _, ?_⟩
      rw [sethHillStrain_of_ne_zero hm_pos.ne', ← Real.rpow_mul hpos.le,
        inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
      field_simp [hm_pos.ne']
      ring

/-- Hencky strain (`m = 0`) is the unique Seth–Hill strain mapping `(0, \infty)` onto
`\mathbb{R}`. -/
theorem sethHillStrain_range_eq_univ_iff (m : ℝ) :
    sethHillStrain m '' Ioi 0 = univ ↔ m = 0 := by
  rw [image_sethHillStrain_Ioi]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp only [not_lt.mpr hm.le, ↓reduceIte, hm]
    refine ⟨fun h ↦ ?_, fun h ↦ absurd h hm.ne⟩
    have : -1 / m ∈ Iio (-1 / m) := by rw [h]; trivial
    exact (lt_irrefl _ this).elim
  · simp
  · simp only [hm, ↓reduceIte]
    refine ⟨fun h ↦ ?_, fun h ↦ absurd h hm.ne'⟩
    have : -1 / m ∈ Ioi (-1 / m) := by rw [h]; trivial
    exact (lt_irrefl _ this).elim

/-- Second-order Taylor expansion of every Seth–Hill strain about the reference state `F = 1`:
`\eta_m(1 + u) = u + \frac{m - 1}{2} u^2 + O(u^3)` as `u \to 0`. -/
theorem sethHillStrain_taylor (m : ℝ) :
    (fun u : ℝ ↦ sethHillStrain m (1 + u) - (u + (m - 1) / 2 * u ^ 2)) =O[𝓝 0]
      (fun u : ℝ ↦ u ^ 3) := by
  have hsmooth : ContDiffAt ℝ (3 : ℕ) (fun u : ℝ ↦ sethHillStrain m (1 + u)) 0 := by
    have h1 : ContDiffAt ℝ (3 : ℕ) (sethHillStrain m) (1 + 0) := by
      rw [add_zero]
      exact ((contDiffOn_sethHillStrain m).contDiffAt (Ioi_mem_nhds zero_lt_one)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have h2 : ContDiffAt ℝ (3 : ℕ) (fun u : ℝ ↦ (1 : ℝ) + u) 0 :=
      contDiffAt_const.add contDiffAt_id
    exact h1.comp 0 h2
  have hT := isBigO_taylor_sub_of_contDiffAt (n := 2) hsmooth
  have h0 : sethHillStrain m (1 + 0) = 0 := by simp
  have hderiv1_eq : ∀ᶠ u in 𝓝 (0 : ℝ),
      deriv (fun x : ℝ ↦ sethHillStrain m (1 + x)) u = (1 + u) ^ (m - 1) := by
    filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
    have hpos : 0 < 1 + u := by linarith
    have hd : HasDerivAt (fun x : ℝ ↦ sethHillStrain m (1 + x)) ((1 + u) ^ (m - 1) * 1) u :=
      (hasDerivAt_sethHillStrain m hpos).comp u ((hasDerivAt_id u).const_add 1)
    simpa using hd.deriv
  have h1 : iteratedDeriv 1 (fun x : ℝ ↦ sethHillStrain m (1 + x)) 0 = 1 := by
    rw [iteratedDeriv_one, hderiv1_eq.self_of_nhds]; simp
  have h2 : iteratedDeriv 2 (fun x : ℝ ↦ sethHillStrain m (1 + x)) 0 = m - 1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hderiv1_eq]
    have hr : HasDerivAt (fun x : ℝ ↦ x ^ (m - 1)) ((m - 1) * (1 + 0) ^ (m - 1 - 1)) (1 + 0) :=
      Real.hasDerivAt_rpow_const (Or.inl (by norm_num))
    have hd : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (m - 1))
        ((m - 1) * (1 + 0) ^ (m - 1 - 1) * 1) 0 :=
      hr.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add 1)
    simpa using hd.deriv
  refine hT.congr' (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ by simp)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, h0, h1, h2, Nat.factorial, Nat.cast_one, sub_zero]
  ring

/-- Chain-rule formula for the spatial gradient of a Seth–Hill strain:
`\partial_X (\eta_m(F(X))) = F(X)^{m-1} F'(X)` whenever `F(X) > 0`. -/
theorem hasDerivAt_sethHillStrain_comp (m : ℝ) {F : ℝ → ℝ} {X H : ℝ}
    (hF : 0 < F X) (hderiv : HasDerivAt F H X) :
    HasDerivAt (fun x ↦ sethHillStrain m (F x)) (F X ^ (m - 1) * H) X :=
  (hasDerivAt_sethHillStrain m hF).comp X hderiv

/-- Specializations of the Seth–Hill strain gradient for engineering (`m = 1`),
Green–Lagrange (`m = 2`), and Hencky (`m = 0`) strains. -/
theorem deriv_sethHillStrain_comp_special {F : ℝ → ℝ} {X : ℝ}
    (hF : 0 < F X) (hdiff : DifferentiableAt ℝ F X) :
    deriv (fun x ↦ sethHillStrain 1 (F x)) X = deriv F X ∧
    deriv (fun x ↦ sethHillStrain 2 (F x)) X = F X * deriv F X ∧
    deriv (fun x ↦ sethHillStrain 0 (F x)) X = deriv F X / F X := by
  have hd := hdiff.hasDerivAt
  refine ⟨?_, ?_, ?_⟩
  · simp
  · have h2 := (hasDerivAt_sethHillStrain_comp 2 hF hd).deriv
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h2
    exact h2
  · have h0 := (hasDerivAt_sethHillStrain_comp 0 hF hd).deriv
    rw [zero_sub, Real.rpow_neg_one, inv_mul_eq_div] at h0
    exact h0

/-- A superposed rigid translation `\chi(X) \mapsto \chi(X) + c` leaves the stretch `F = \chi'`
and every Seth–Hill strain `\eta_m(F)` unchanged. -/
theorem sethHillStrain_translation_invariant (m c : ℝ) (χ : ℝ → ℝ) (X : ℝ) :
    sethHillStrain m (deriv (fun y ↦ χ y + c) X) = sethHillStrain m (deriv χ X) := by
  rw [deriv_add_const]

/-! ### Normalized Finite-Strain Measures and Smooth Inverse API -/

/-- A smooth normalized finite-strain measure `\eta` on an open interval `J \subseteq (0, \infty)`
containing `1`, satisfying `\eta(1) = 0`, `\eta'(1) = 1`, and `\eta'(F) > 0` for all `F \in J`. -/
structure NormalizedStrain where
  /-- Domain interval of admissible stretches `J \subseteq (0, \infty)`. -/
  J : Set ℝ
  /-- Strain measure function `\eta : \mathbb{R} \to \mathbb{R}`. -/
  η : ℝ → ℝ
  /-- Openness of the admissible stretch interval `J`. -/
  isOpen_J : IsOpen J
  /-- Interval (order-connectedness) property of `J`. -/
  ordConnected_J : J.OrdConnected
  /-- Positivity of all admissible stretches in `J`. -/
  subset_Ioi : J ⊆ Ioi 0
  /-- The reference stretch `1` lies in `J`. -/
  one_mem : (1 : ℝ) ∈ J
  /-- Smoothness (`C^\infty`) of `\eta` on `J`. -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) η J
  /-- Reference-state vanishing `\eta(1) = 0`. -/
  map_one : η 1 = 0
  /-- Reference-state unit slope `\eta'(1) = 1`. -/
  deriv_one : deriv η 1 = 1
  /-- Strict positivity of `\eta'` on `J`. -/
  deriv_pos : ∀ F ∈ J, 0 < deriv η F

namespace NormalizedStrain

/-- Image strain interval `K = \eta(J)`. -/
def range (S : NormalizedStrain) : Set ℝ := S.η '' S.J

lemma range_def (S : NormalizedStrain) : S.range = S.η '' S.J := by rfl

/-- Inverse stretch map `\eta^{-1} : K \to J`, defined via `Function.invFunOn`. -/
noncomputable def inv (S : NormalizedStrain) : ℝ → ℝ := Function.invFunOn S.η S.J

lemma inv_def (S : NormalizedStrain) : S.inv = Function.invFunOn S.η S.J := by rfl

/-- The domain `J` is convex. -/
lemma convex_J (S : NormalizedStrain) : Convex ℝ S.J :=
  S.ordConnected_J.convex

/-- Every `F \in J` is strictly positive. -/
lemma pos_of_mem_J (S : NormalizedStrain) {F : ℝ} (hF : F ∈ S.J) : 0 < F :=
  S.subset_Ioi hF

/-- Continuity of `\eta` on `J`. -/
lemma continuousOn (S : NormalizedStrain) : ContinuousOn S.η S.J :=
  S.contDiffOn.continuousOn

/-- Differentiability of `\eta` at every point of `J`. -/
lemma differentiableAt (S : NormalizedStrain) {F : ℝ} (hF : F ∈ S.J) :
    DifferentiableAt ℝ S.η F :=
  (S.contDiffOn.contDiffAt (S.isOpen_J.mem_nhds hF)).differentiableAt (by simp)

/-- Derivative of `\eta` at every point of `J`. -/
lemma hasDerivAt (S : NormalizedStrain) {F : ℝ} (hF : F ∈ S.J) :
    HasDerivAt S.η (deriv S.η F) F :=
  (S.differentiableAt hF).hasDerivAt

/-- Strict monotonicity of `\eta` on `J`. -/
theorem strictMonoOn (S : NormalizedStrain) : StrictMonoOn S.η S.J := by
  refine strictMonoOn_of_deriv_pos S.convex_J S.continuousOn fun F hF ↦ ?_
  exact S.deriv_pos F (interior_subset hF)

/-- Injectivity of `\eta` on `J`. -/
lemma injOn (S : NormalizedStrain) : InjOn S.η S.J :=
  S.strictMonoOn.injOn

/-- Zero belongs to `K = \eta(J)`. -/
lemma zero_mem_range (S : NormalizedStrain) : (0 : ℝ) ∈ S.range :=
  ⟨1, S.one_mem, S.map_one⟩

/-- The strain range `K = \eta(J)` is an interval (`OrdConnected`). -/
theorem ordConnected_range (S : NormalizedStrain) : S.range.OrdConnected :=
  (S.convex_J.isPreconnected.image S.η S.continuousOn).ordConnected

/-- The strain range `K = \eta(J)` is open in `\mathbb{R}`. -/
theorem isOpen_range (S : NormalizedStrain) : IsOpen S.range := by
  rw [Metric.isOpen_iff]
  rintro ε ⟨F, hF, rfl⟩
  rcases Metric.isOpen_iff.mp S.isOpen_J F hF with ⟨δ, hδ, hball⟩
  have hlo : F - δ / 2 ∈ S.J := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; simp only [sub_sub_cancel_left, abs_neg]
    rw [abs_of_pos (half_pos hδ)]; linarith)
  have hhi : F + δ / 2 ∈ S.J := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; simp only [add_sub_cancel_left]
    rw [abs_of_pos (half_pos hδ)]; linarith)
  have hlt1 : S.η (F - δ / 2) < S.η F := S.strictMonoOn hlo hF (by linarith)
  have hlt2 : S.η F < S.η (F + δ / 2) := S.strictMonoOn hF hhi (by linarith)
  refine ⟨min (S.η F - S.η (F - δ / 2)) (S.η (F + δ / 2) - S.η F),
    lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  have hy1 : S.η (F - δ / 2) ≤ y := by
    linarith [min_le_left (S.η F - S.η (F - δ / 2)) (S.η (F + δ / 2) - S.η F)]
  have hy2 : y ≤ S.η (F + δ / 2) := by
    linarith [min_le_right (S.η F - S.η (F - δ / 2)) (S.η (F + δ / 2) - S.η F)]
  exact S.ordConnected_range.out ⟨F - δ / 2, hlo, rfl⟩ ⟨F + δ / 2, hhi, rfl⟩ ⟨hy1, hy2⟩

/-- `S.inv` maps `K` into `J`. -/
lemma inv_mem_J (S : NormalizedStrain) {ε : ℝ} (hε : ε ∈ S.range) : S.inv ε ∈ S.J :=
  Function.invFunOn_mem hε

/-- `S.inv ε > 0` for all `\varepsilon \in K`. -/
lemma inv_pos (S : NormalizedStrain) {ε : ℝ} (hε : ε ∈ S.range) : 0 < S.inv ε :=
  S.pos_of_mem_J (S.inv_mem_J hε)

/-- Right inverse identity `\eta(\eta^{-1}(\varepsilon)) = \varepsilon` for `\varepsilon \in K`. -/
@[simp]
lemma apply_inv (S : NormalizedStrain) {ε : ℝ} (hε : ε ∈ S.range) : S.η (S.inv ε) = ε :=
  Function.invFunOn_eq hε

/-- Left inverse identity `\eta^{-1}(\eta(F)) = F` for `F \in J`. -/
@[simp]
lemma inv_apply (S : NormalizedStrain) {F : ℝ} (hF : F ∈ S.J) : S.inv (S.η F) = F :=
  S.injOn (S.inv_mem_J ⟨F, hF, rfl⟩) hF (S.apply_inv ⟨F, hF, rfl⟩)

/-- `\eta^{-1}(0) = 1`. -/
@[simp]
lemma inv_zero (S : NormalizedStrain) : S.inv 0 = 1 := by
  rw [← S.map_one, S.inv_apply S.one_mem]

/-- `S.inv` is strictly increasing on `K`. -/
theorem inv_strictMonoOn (S : NormalizedStrain) : StrictMonoOn S.inv S.range := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have h1 : S.η (S.inv y) ≤ S.η (S.inv x) :=
    S.strictMonoOn.monotoneOn (S.inv_mem_J hy) (S.inv_mem_J hx) hle
  rw [S.apply_inv hy, S.apply_inv hx] at h1
  linarith

/-- `S.inv` is continuous on `K`. -/
theorem continuousOn_inv (S : NormalizedStrain) : ContinuousOn S.inv S.range := by
  intro ε hε
  rw [Metric.continuousWithinAt_iff]
  intro δ hδ
  set F := S.inv ε
  have hFJ : F ∈ S.J := S.inv_mem_J hε
  rcases Metric.isOpen_iff.mp S.isOpen_J F hFJ with ⟨r, hr, hball⟩
  set δ' := min (δ / 2) (r / 2)
  have hδ' : 0 < δ' := lt_min (half_pos hδ) (half_pos hr)
  have hδ'_lt_r : δ' < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  have hlo : F - δ' ∈ S.J := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hδ', hδ'_lt_r])
  have hhi : F + δ' ∈ S.J := hball (by
    rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hδ', hδ'_lt_r])
  have hlt1 : S.η (F - δ') < ε := by
    rw [← S.apply_inv hε]; exact S.strictMonoOn hlo hFJ (by linarith)
  have hlt2 : ε < S.η (F + δ') := by
    rw [← S.apply_inv hε]; exact S.strictMonoOn hFJ hhi (by linarith)
  refine ⟨min (ε - S.η (F - δ')) (S.η (F + δ') - ε),
    lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist
  have hy1 : S.η (F - δ') < y := by
    linarith [min_le_left (ε - S.η (F - δ')) (S.η (F + δ') - ε)]
  have hy2 : y < S.η (F + δ') := by
    linarith [min_le_right (ε - S.η (F - δ')) (S.η (F + δ') - ε)]
  have h1 : F - δ' < S.inv y := by
    rw [← S.inv_apply hlo]
    exact S.inv_strictMonoOn ⟨F - δ', hlo, rfl⟩ hy hy1
  have h2 : S.inv y < F + δ' := by
    rw [← S.inv_apply hhi]
    exact S.inv_strictMonoOn hy ⟨F + δ', hhi, rfl⟩ hy2
  rw [Real.dist_eq, abs_lt]
  have hδ'_lt : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  constructor <;> linarith

/-- Inverse-function derivative formula:
`(\eta^{-1})'(\varepsilon) = 1 / \eta'(\eta^{-1}(\varepsilon))` for all `\varepsilon \in K`. -/
theorem hasDerivAt_inv (S : NormalizedStrain) {ε : ℝ} (hε : ε ∈ S.range) :
    HasDerivAt S.inv (deriv S.η (S.inv ε))⁻¹ ε := by
  have hFJ : S.inv ε ∈ S.J := S.inv_mem_J hε
  have hη' : HasDerivAt S.η (deriv S.η (S.inv ε)) (S.inv ε) := S.hasDerivAt hFJ
  have hpos : deriv S.η (S.inv ε) ≠ 0 := (S.deriv_pos _ hFJ).ne'
  have hcont : ContinuousAt S.inv ε :=
    S.continuousOn_inv.continuousAt (S.isOpen_range.mem_nhds hε)
  have hleft : ∀ᶠ y in 𝓝 ε, S.η (S.inv y) = y := by
    filter_upwards [S.isOpen_range.mem_nhds hε] with y hy
    exact S.apply_inv hy
  exact HasDerivAt.of_local_left_inverse hcont hη' hpos hleft

/-- Pointwise derivative `(\eta^{-1})'(\varepsilon) = (\eta'(\eta^{-1}(\varepsilon)))^{-1}`. -/
lemma deriv_inv (S : NormalizedStrain) {ε : ℝ} (hε : ε ∈ S.range) :
    deriv S.inv ε = (deriv S.η (S.inv ε))⁻¹ :=
  (S.hasDerivAt_inv hε).deriv

/-- Positivity `(\eta^{-1})'(\varepsilon) > 0` for all `\varepsilon \in K`. -/
lemma deriv_inv_pos (S : NormalizedStrain) {ε : ℝ} (hε : ε ∈ S.range) :
    0 < deriv S.inv ε := by
  rw [S.deriv_inv hε]
  exact _root_.inv_pos.mpr (S.deriv_pos _ (S.inv_mem_J hε))

/-- Normalization `(\eta^{-1})'(0) = 1`. -/
@[simp]
lemma deriv_inv_zero (S : NormalizedStrain) : deriv S.inv 0 = 1 := by
  rw [S.deriv_inv S.zero_mem_range, S.inv_zero, S.deriv_one, inv_one]

/-- Smoothness (`C^\infty`) of `\eta^{-1}` on `K = \eta(J)`. -/
theorem contDiffOn_inv (S : NormalizedStrain) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.inv S.range := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    simpa using S.continuousOn_inv
  | succ n ih =>
    have hsucc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by simp
    rw [hsucc, contDiffOn_succ_iff_deriv_of_isOpen S.isOpen_range]
    refine ⟨fun ε hε ↦ (S.hasDerivAt_inv hε).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hderiv_eq : EqOn (deriv S.inv) (fun ε ↦ (deriv S.η (S.inv ε))⁻¹) S.range :=
      fun ε hε ↦ S.deriv_inv hε
    refine ContDiffOn.congr ?_ hderiv_eq
    have hη_deriv : ContDiffOn ℝ (n : ℕ∞) (deriv S.η) S.J :=
      (S.contDiffOn.deriv_of_isOpen S.isOpen_J (by simp)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    refine (hη_deriv.comp ih fun ε hε ↦ S.inv_mem_J hε).inv fun ε hε ↦ ?_
    exact (S.deriv_pos _ (S.inv_mem_J hε)).ne'

/-- Small-strain linearization `\eta(F) = F - 1 + O((F - 1)^2)` as `F \to 1`. -/
theorem linearization (S : NormalizedStrain) :
    (fun F : ℝ ↦ S.η F - (F - 1)) =O[𝓝 1] (fun F : ℝ ↦ (F - 1) ^ 2) := by
  have hsmooth : ContDiffAt ℝ (2 : ℕ) S.η 1 :=
    (S.contDiffOn.contDiffAt (S.isOpen_J.mem_nhds S.one_mem)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hT := isBigO_taylor_sub_of_contDiffAt (n := 1) hsmooth
  refine hT.congr' (Eventually.of_forall fun F ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, S.map_one, S.deriv_one, Nat.factorial, Nat.cast_one]
  ring

end NormalizedStrain

/-! ### Canonical Instances of `NormalizedStrain` -/

/-- Every Seth–Hill strain `\eta_m` defines a canonical `NormalizedStrain` on `(0, \infty)`. -/
noncomputable def sethHillNormalizedStrain (m : ℝ) : NormalizedStrain where
  J := Ioi 0
  η := sethHillStrain m
  isOpen_J := isOpen_Ioi
  ordConnected_J := ordConnected_Ioi
  subset_Ioi := Subset.rfl
  one_mem := zero_lt_one
  contDiffOn := contDiffOn_sethHillStrain m
  map_one := sethHillStrain_apply_one m
  deriv_one := deriv_sethHillStrain_one m
  deriv_pos := fun _ hF ↦ deriv_sethHillStrain_pos m hF

/-- Canonical engineering strain measure `\eta_1(F) = F - 1` on `(0, \infty)`. -/
noncomputable def engineeringNormalizedStrain : NormalizedStrain :=
  sethHillNormalizedStrain 1

/-- Canonical Green–Lagrange strain measure `\eta_2(F) = (F^2 - 1)/2` on `(0, \infty)`. -/
noncomputable def greenLagrangeNormalizedStrain : NormalizedStrain :=
  sethHillNormalizedStrain 2

/-- Canonical Hencky (logarithmic) strain measure `\eta_0(F) = \log F` on `(0, \infty)`. -/
noncomputable def henckyNormalizedStrain : NormalizedStrain :=
  sethHillNormalizedStrain 0

@[simp]
lemma sethHillNormalizedStrain_J (m : ℝ) : (sethHillNormalizedStrain m).J = Ioi 0 := by rfl

@[simp]
lemma sethHillNormalizedStrain_η (m : ℝ) :
    (sethHillNormalizedStrain m).η = sethHillStrain m := by rfl

@[simp]
lemma engineeringNormalizedStrain_J : engineeringNormalizedStrain.J = Ioi 0 := by rfl

@[simp]
lemma engineeringNormalizedStrain_η (F : ℝ) : engineeringNormalizedStrain.η F = F - 1 := by
  rw [engineeringNormalizedStrain, sethHillNormalizedStrain_η, sethHillStrain_one]

@[simp]
lemma greenLagrangeNormalizedStrain_J : greenLagrangeNormalizedStrain.J = Ioi 0 := by rfl

@[simp]
lemma greenLagrangeNormalizedStrain_η (F : ℝ) :
    greenLagrangeNormalizedStrain.η F = (F ^ 2 - 1) / 2 := by
  rw [greenLagrangeNormalizedStrain, sethHillNormalizedStrain_η, sethHillStrain_two]

@[simp]
lemma henckyNormalizedStrain_J : henckyNormalizedStrain.J = Ioi 0 := by rfl

@[simp]
lemma henckyNormalizedStrain_η (F : ℝ) : henckyNormalizedStrain.η F = Real.log F := by
  rw [henckyNormalizedStrain, sethHillNormalizedStrain_η, sethHillStrain_zero]

/-- Range of engineering strain on `(0, \infty)` is `(-1, \infty)`. -/
@[simp]
lemma engineeringNormalizedStrain_range :
    engineeringNormalizedStrain.range = Ioi (-1) := by
  change sethHillStrain 1 '' Ioi 0 = Ioi (-1)
  rw [image_sethHillStrain_Ioi]
  norm_num

/-- Inverse of engineering strain on `(-1, \infty)` is `1 + \varepsilon`. -/
lemma engineeringNormalizedStrain_inv {ε : ℝ} (hε : -1 < ε) :
    engineeringNormalizedStrain.inv ε = 1 + ε := by
  have hmem : 1 + ε ∈ engineeringNormalizedStrain.J := by
    simp only [engineeringNormalizedStrain_J, mem_Ioi]; linarith
  have hη : engineeringNormalizedStrain.η (1 + ε) = ε := by
    simp [engineeringNormalizedStrain_η]
  calc engineeringNormalizedStrain.inv ε
      = engineeringNormalizedStrain.inv (engineeringNormalizedStrain.η (1 + ε)) := by rw [hη]
    _ = 1 + ε := engineeringNormalizedStrain.inv_apply hmem

/-- Range of Green–Lagrange strain on `(0, \infty)` is `(-1/2, \infty)`. -/
@[simp]
lemma greenLagrangeNormalizedStrain_range :
    greenLagrangeNormalizedStrain.range = Ioi (-1 / 2) := by
  change sethHillStrain 2 '' Ioi 0 = Ioi (-1 / 2)
  rw [image_sethHillStrain_Ioi]
  norm_num

/-- Inverse of Green–Lagrange strain on `(-1/2, \infty)` is `\sqrt{1 + 2E}`. -/
lemma greenLagrangeNormalizedStrain_inv {E : ℝ} (hE : -1 / 2 < E) :
    greenLagrangeNormalizedStrain.inv E = Real.sqrt (1 + 2 * E) := by
  have hpos : 0 < 1 + 2 * E := by linarith
  have hmem : Real.sqrt (1 + 2 * E) ∈ greenLagrangeNormalizedStrain.J := by
    simp only [greenLagrangeNormalizedStrain_J, mem_Ioi]
    exact Real.sqrt_pos.mpr hpos
  have hη : greenLagrangeNormalizedStrain.η (Real.sqrt (1 + 2 * E)) = E := by
    rw [greenLagrangeNormalizedStrain_η, Real.sq_sqrt hpos.le]
    ring
  calc greenLagrangeNormalizedStrain.inv E
      = greenLagrangeNormalizedStrain.inv
          (greenLagrangeNormalizedStrain.η (Real.sqrt (1 + 2 * E))) := by rw [hη]
    _ = Real.sqrt (1 + 2 * E) := greenLagrangeNormalizedStrain.inv_apply hmem

/-- Range of Hencky strain on `(0, \infty)` is `\mathbb{R}`. -/
@[simp]
lemma henckyNormalizedStrain_range :
    henckyNormalizedStrain.range = univ := by
  change sethHillStrain 0 '' Ioi 0 = univ
  exact (sethHillStrain_range_eq_univ_iff 0).mpr rfl

/-- Inverse of Hencky strain on `\mathbb{R}` is `\exp L`. -/
@[simp]
lemma henckyNormalizedStrain_inv (L : ℝ) :
    henckyNormalizedStrain.inv L = Real.exp L := by
  have hmem : Real.exp L ∈ henckyNormalizedStrain.J := by
    simp only [henckyNormalizedStrain_J, mem_Ioi]
    exact Real.exp_pos L
  have hη : henckyNormalizedStrain.η (Real.exp L) = L := by
    simp [henckyNormalizedStrain_η]
  calc henckyNormalizedStrain.inv L
      = henckyNormalizedStrain.inv (henckyNormalizedStrain.η (Real.exp L)) := by rw [hη]
    _ = Real.exp L := henckyNormalizedStrain.inv_apply hmem

/-! ### Section 3: Discrete Pantographic Microstructure and Continuum Stored Energies -/

/-- Discrete cell stretch `F_i^\varepsilon = (\chi(X + \varepsilon) - \chi(X)) / \varepsilon`. -/
noncomputable def discreteStretch (χ : ℝ → ℝ) (X ε : ℝ) : ℝ :=
  (χ (X + ε) - χ X) / ε

lemma discreteStretch_def (χ : ℝ → ℝ) (X ε : ℝ) :
    discreteStretch χ X ε = (χ (X + ε) - χ X) / ε := by rfl

/-- Discrete stretch gradient
`H_i^\varepsilon = (F_i^\varepsilon - F_{i-1}^\varepsilon) / \varepsilon`. -/
noncomputable def discreteGrad (u : ℝ → ℝ) (X ε : ℝ) : ℝ :=
  (u (X + ε) - 2 * u X + u (X - ε)) / ε ^ 2

lemma discreteGrad_def (u : ℝ → ℝ) (X ε : ℝ) :
    discreteGrad u X ε = (u (X + ε) - 2 * u X + u (X - ε)) / ε ^ 2 := by rfl

/-- Algebraic relation between `discreteStretch` and displacement `u(X) = \chi(X) - X`. -/
lemma discreteStretch_eq_one_add {u : ℝ → ℝ} {X ε : ℝ} (hε : ε ≠ 0) :
    discreteStretch (fun x ↦ x + u x) X ε = 1 + (u (X + ε) - u X) / ε := by
  simp only [discreteStretch_def]
  field_simp [hε]
  ring

/-- Algebraic relation `H_i^\varepsilon = (F_i^\varepsilon - F_{i-1}^\varepsilon) / \varepsilon`. -/
lemma discreteGrad_eq_diff_discreteStretch {u : ℝ → ℝ} {X ε : ℝ} (hε : ε ≠ 0) :
    discreteGrad u X ε =
      (discreteStretch (fun x ↦ x + u x) X ε -
        discreteStretch (fun x ↦ x + u x) (X - ε) ε) / ε := by
  simp only [discreteGrad_def, discreteStretch_def, sub_add_cancel]
  field_simp [hε]
  ring

/-- Generalized discrete pantographic cell energy
`\Phi_{\mathrm{pan},i}^{\varepsilon,\eta} = \varepsilon (\kappa_\eta / 2)
 ((\eta(F_i^\varepsilon) - \eta(F_{i-1}^\varepsilon)) / \varepsilon)^2`. -/
noncomputable def discretePantographicEnergy (κ : ℝ) (η : ℝ → ℝ) (Fprev Fcurr ε : ℝ) : ℝ :=
  ε * (κ / 2) * ((η Fcurr - η Fprev) / ε) ^ 2

lemma discretePantographicEnergy_def (κ : ℝ) (η : ℝ → ℝ) (Fprev Fcurr ε : ℝ) :
    discretePantographicEnergy κ η Fprev Fcurr ε =
      ε * (κ / 2) * ((η Fcurr - η Fprev) / ε) ^ 2 := by rfl

/-- Nonnegativity of the generalized discrete pantographic cell energy. -/
lemma discretePantographicEnergy_nonneg {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (η : ℝ → ℝ) (Fprev Fcurr : ℝ) :
    0 ≤ discretePantographicEnergy κ η Fprev Fcurr ε := by
  rw [discretePantographicEnergy_def]
  positivity

/-- For an injective strain measure `\eta` on `J` and positive `\kappa, \varepsilon`, the discrete
pantographic cell energy vanishes precisely when neighboring stretches coincide. -/
theorem discretePantographicEnergy_eq_zero_iff {S : NormalizedStrain} {κ ε Fprev Fcurr : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) (hprev : Fprev ∈ S.J) (hcurr : Fcurr ∈ S.J) :
    discretePantographicEnergy κ S.η Fprev Fcurr ε = 0 ↔ Fcurr = Fprev := by
  rw [discretePantographicEnergy_def]
  constructor
  · intro h
    have hsq : ((S.η Fcurr - S.η Fprev) / ε) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · exfalso; linarith [mul_pos hε (half_pos hκ)]
      · exact h2
    have hsub : S.η Fcurr - S.η Fprev = 0 := by
      have := div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq)
      exact this.resolve_right hε.ne'
    exact S.injOn hcurr hprev (sub_eq_zero.mp hsub)
  · rintro rfl
    simp

/-- Taylor expansion of the discrete stretch: `F_i^\varepsilon = F(X) + O(\varepsilon)` as
`\varepsilon \to 0` for any `C^2` motion `\chi`. -/
theorem discreteStretch_taylor {χ : ℝ → ℝ} {X : ℝ} (hχ : ContDiffAt ℝ (2 : ℕ) χ X) :
    (fun ε : ℝ ↦ discreteStretch χ X ε - deriv χ X) =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε) := by
  have hT := isBigO_taylor_sub_of_contDiffAt (n := 1) hχ
  have hshift : Tendsto (fun ε : ℝ ↦ X + ε) (𝓝[≠] 0) (𝓝 X) := by
    have : Tendsto (fun ε : ℝ ↦ X + ε) (𝓝 0) (𝓝 (X + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hcomp := hT.comp_tendsto hshift
  rw [Asymptotics.isBigO_iff] at hcomp ⊢
  rcases hcomp with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with ε hε hne
  have hne' : ε ≠ 0 := hne
  simp only [Function.comp_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one, div_one,
    pow_zero, mul_one, pow_one, add_sub_cancel_left, Real.norm_eq_abs] at hε
  rw [discreteStretch_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hrew : (χ (X + ε) - χ X) / ε - deriv χ X =
      (χ (X + ε) - (χ X + deriv χ X * ε)) / ε := by
    field_simp [hne']; ring
  rw [hrew, abs_div]
  calc |χ (X + ε) - (χ X + deriv χ X * ε)| / |ε|
      ≤ C * |ε ^ 2| / |ε| := by gcongr
    _ = C * |ε| := by
        rw [abs_pow, sq]
        field_simp [abs_pos.mpr hne']

/-- Taylor expansion of the centered second difference:
`H_i^\varepsilon = u''(X) + O(\varepsilon^2)` as `\varepsilon \to 0` for any `C^4`
displacement `u`. -/
theorem discreteGrad_taylor {u : ℝ → ℝ} {X : ℝ} (hu : ContDiffAt ℝ (4 : ℕ) u X) :
    (fun ε : ℝ ↦ discreteGrad u X ε - iteratedDeriv 2 u X) =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε ^ 2) := by
  have hT := isBigO_taylor_sub_of_contDiffAt (n := 3) hu
  have hplus : Tendsto (fun ε : ℝ ↦ X + ε) (𝓝[≠] 0) (𝓝 X) := by
    have h0 : Tendsto (fun ε : ℝ ↦ X + ε) (𝓝 0) (𝓝 (X + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hminus : Tendsto (fun ε : ℝ ↦ X - ε) (𝓝[≠] 0) (𝓝 X) := by
    have h0 : Tendsto (fun ε : ℝ ↦ X - ε) (𝓝 0) (𝓝 (X - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hc1 := hT.comp_tendsto hplus
  have hc2 := hT.comp_tendsto hminus
  rw [Asymptotics.isBigO_iff] at hc1 hc2 ⊢
  rcases hc1 with ⟨C₁, hC₁⟩
  rcases hc2 with ⟨C₂, hC₂⟩
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [hC₁, hC₂, self_mem_nhdsWithin] with ε h1 h2 hne
  have hne' : ε ≠ 0 := hne
  simp only [Function.comp_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one,
    div_one, pow_zero, mul_one, pow_one, add_sub_cancel_left, sub_sub_cancel_left,
    Real.norm_eq_abs] at h1 h2
  have hneg4 : (-ε) ^ 4 = ε ^ 4 := by ring
  rw [hneg4] at h2
  have hsum : discreteGrad u X ε - iteratedDeriv 2 u X =
      ((u (X + ε) - (u X + deriv u X * ε + iteratedDeriv 2 u X / 2 * ε ^ 2 +
          iteratedDeriv 3 u X / 6 * ε ^ 3)) +
        (u (X - ε) - (u X + -(deriv u X * ε) + iteratedDeriv 2 u X / 2 * ε ^ 2 +
          iteratedDeriv 3 u X / 6 * (-ε) ^ 3))) / ε ^ 2 := by
    rw [discreteGrad_def]
    field_simp [hne']
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hsum, abs_div]
  have htri : |u (X + ε) - (u X + deriv u X * ε + iteratedDeriv 2 u X / 2 * ε ^ 2 +
      iteratedDeriv 3 u X / 6 * ε ^ 3) +
      (u (X - ε) - (u X + -(deriv u X * ε) + iteratedDeriv 2 u X / 2 * ε ^ 2 +
      iteratedDeriv 3 u X / 6 * (-ε) ^ 3))| ≤ (C₁ + C₂) * |ε| ^ 4 := by
    norm_num at h1 h2
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ C₁ * |ε| ^ 4 + C₂ * |ε| ^ 4 := add_le_add h1 h2
      _ = (C₁ + C₂) * |ε| ^ 4 := by ring
  calc _ ≤ (C₁ + C₂) * |ε| ^ 4 / |ε ^ 2| := by gcongr
    _ = (C₁ + C₂) * |ε ^ 2| := by
        rw [abs_pow]
        have hpos : |ε| ^ 2 ≠ 0 := pow_ne_zero 2 (abs_ne_zero.mpr hne')
        field_simp [hpos]

/-- Discrete finite-strain gradient expansion: for a smooth normalized strain `\eta` and a `C^3`
motion `\chi` with `\chi'(X) \in J`,
`(\eta(F_i^\varepsilon) - \eta(F_{i-1}^\varepsilon)) / \varepsilon`
equals `\eta'(F(X)) H(X) + O(\varepsilon)` as `\varepsilon \to 0`. -/
theorem discreteStrainDiff_taylor (S : NormalizedStrain) {χ : ℝ → ℝ} {X : ℝ}
    (hχ : ContDiffAt ℝ (3 : ℕ) χ X) (hFX : deriv χ X ∈ S.J) :
    (fun ε : ℝ ↦
      (S.η (discreteStretch χ X ε) - S.η (discreteStretch χ (X - ε) ε)) / ε -
        deriv S.η (deriv χ X) * iteratedDeriv 2 χ X) =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε) := by
  have hTχ := isBigO_taylor_sub_of_contDiffAt (n := 2) hχ
  have hF_plus : (fun ε : ℝ ↦ discreteStretch χ X ε -
      (deriv χ X + iteratedDeriv 2 χ X / 2 * ε)) =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε ^ 2) := by
    have hshift : Tendsto (fun ε : ℝ ↦ X + ε) (𝓝[≠] 0) (𝓝 X) := by
      have h0 : Tendsto (fun ε : ℝ ↦ X + ε) (𝓝 0) (𝓝 (X + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hc := hTχ.comp_tendsto hshift
    rw [Asymptotics.isBigO_iff] at hc ⊢
    rcases hc with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with ε hε hne
    have hne' : ε ≠ 0 := hne
    simp only [Function.comp_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one,
      div_one, pow_zero, mul_one, pow_one, add_sub_cancel_left, Real.norm_eq_abs] at hε
    norm_num at hε
    rw [discreteStretch_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hrew : (χ (X + ε) - χ X) / ε - (deriv χ X + iteratedDeriv 2 χ X / 2 * ε) =
        (χ (X + ε) - (χ X + deriv χ X * ε + iteratedDeriv 2 χ X / 2 * ε ^ 2)) / ε := by
      field_simp [hne']; ring
    rw [hrew, abs_div]
    calc _ ≤ C * |ε| ^ 3 / |ε| := by gcongr
      _ = C * |ε ^ 2| := by
          rw [abs_pow]
          field_simp [abs_pos.mpr hne']
  have hF_minus : (fun ε : ℝ ↦ discreteStretch χ (X - ε) ε -
      (deriv χ X - iteratedDeriv 2 χ X / 2 * ε)) =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε ^ 2) := by
    have hshift : Tendsto (fun ε : ℝ ↦ X - ε) (𝓝[≠] 0) (𝓝 X) := by
      have h0 : Tendsto (fun ε : ℝ ↦ X - ε) (𝓝 0) (𝓝 (X - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hc := hTχ.comp_tendsto hshift
    rw [Asymptotics.isBigO_iff] at hc ⊢
    rcases hc with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with ε hε hne
    have hne' : ε ≠ 0 := hne
    simp only [Function.comp_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one,
      div_one, pow_zero, mul_one, pow_one, sub_sub_cancel_left, Real.norm_eq_abs] at hε
    norm_num at hε
    rw [discreteStretch_def, sub_add_cancel, Real.norm_eq_abs, Real.norm_eq_abs]
    have hrew : (χ X - χ (X - ε)) / ε - (deriv χ X - iteratedDeriv 2 χ X / 2 * ε) =
        -(χ (X - ε) - (χ X + -(deriv χ X * ε) + iteratedDeriv 2 χ X / 2 * ε ^ 2)) / ε := by
      field_simp [hne']; ring
    rw [hrew, abs_div, abs_neg]
    calc _ ≤ C * |ε| ^ 3 / |ε| := by gcongr
      _ = C * |ε ^ 2| := by
          rw [abs_pow]
          field_simp [abs_pos.mpr hne']
  have hη_at : ContDiffAt ℝ (2 : ℕ) S.η (deriv χ X) :=
    (S.contDiffOn.contDiffAt (S.isOpen_J.mem_nhds hFX)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hTη := isBigO_taylor_sub_of_contDiffAt (n := 1) hη_at
  have hsq0 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hFp_tend : Tendsto (fun ε : ℝ ↦ discreteStretch χ X ε) (𝓝[≠] 0) (𝓝 (deriv χ X)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ deriv χ X + iteratedDeriv 2 χ X / 2 * ε) (𝓝[≠] 0)
        (𝓝 (deriv χ X)) := by
      have ht : Tendsto (fun ε : ℝ ↦ deriv χ X + iteratedDeriv 2 χ X / 2 * ε) (𝓝 0)
          (𝓝 (deriv χ X + iteratedDeriv 2 χ X / 2 * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
      rw [mul_zero, add_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hdiff0 := hF_plus.trans_tendsto hsq0
    simpa using hdiff0.add h0
  have hFm_tend : Tendsto (fun ε : ℝ ↦ discreteStretch χ (X - ε) ε) (𝓝[≠] 0) (𝓝 (deriv χ X)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ deriv χ X - iteratedDeriv 2 χ X / 2 * ε) (𝓝[≠] 0)
        (𝓝 (deriv χ X)) := by
      have ht : Tendsto (fun ε : ℝ ↦ deriv χ X - iteratedDeriv 2 χ X / 2 * ε) (𝓝 0)
          (𝓝 (deriv χ X - iteratedDeriv 2 χ X / 2 * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
      rw [mul_zero, sub_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hdiff0 := hF_minus.trans_tendsto hsq0
    simpa using hdiff0.add h0
  have hηp := hTη.comp_tendsto hFp_tend
  have hηm := hTη.comp_tendsto hFm_tend
  have hFp_lin : (fun ε : ℝ ↦ discreteStretch χ X ε - deriv χ X) =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε) :=
    discreteStretch_taylor (hχ.of_le (by norm_num))
  have hFm_lin : (fun ε : ℝ ↦ discreteStretch χ (X - ε) ε - deriv χ X) =O[𝓝[≠] 0]
      (fun ε : ℝ ↦ ε) := by
    have hlin : (fun ε : ℝ ↦ -(iteratedDeriv 2 χ X / 2 * ε)) =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε) :=
      (isBigO_refl _ _).const_mul_left _ |>.neg_left
    have hsq : (fun ε : ℝ ↦ ε ^ 2) =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with ε hε
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq, one_mul]
      exact mul_le_of_le_one_left (abs_nonneg ε) hε.le
    have hsum := (hF_minus.trans hsq).add hlin
    refine hsum.congr' (Eventually.of_forall fun ε ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hηp2 : (fun ε : ℝ ↦ S.η (discreteStretch χ X ε) -
      (S.η (deriv χ X) + deriv S.η (deriv χ X) * (discreteStretch χ X ε - deriv χ X)))
      =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε ^ 2) := by
    refine (hηp.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)).trans
      (hFp_lin.pow 2)
    simp only [Function.comp_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one, div_one,
      pow_zero, mul_one, pow_one]
  have hηm2 : (fun ε : ℝ ↦ S.η (discreteStretch χ (X - ε) ε) -
      (S.η (deriv χ X) + deriv S.η (deriv χ X) * (discreteStretch χ (X - ε) ε - deriv χ X)))
      =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε ^ 2) := by
    refine (hηm.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)).trans
      (hFm_lin.pow 2)
    simp only [Function.comp_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one, div_one,
      pow_zero, mul_one, pow_one]
  have hdiff_F : (fun ε : ℝ ↦ discreteStretch χ X ε - discreteStretch χ (X - ε) ε -
      iteratedDeriv 2 χ X * ε) =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε ^ 2) := by
    refine (hF_plus.sub hF_minus).congr' (Eventually.of_forall fun ε ↦ by ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hnum : (fun ε : ℝ ↦ (S.η (discreteStretch χ X ε) - S.η (discreteStretch χ (X - ε) ε)) -
      deriv S.η (deriv χ X) * iteratedDeriv 2 χ X * ε) =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε ^ 2) := by
    have hcomb := (hηp2.sub hηm2).add (hdiff_F.const_mul_left (deriv S.η (deriv χ X)))
    refine hcomb.congr' (Eventually.of_forall fun ε ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  rw [Asymptotics.isBigO_iff] at hnum ⊢
  rcases hnum with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with ε hε hne
  have hne' : ε ≠ 0 := hne
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hε ⊢
  have hrew : (S.η (discreteStretch χ X ε) - S.η (discreteStretch χ (X - ε) ε)) / ε -
      deriv S.η (deriv χ X) * iteratedDeriv 2 χ X =
      ((S.η (discreteStretch χ X ε) - S.η (discreteStretch χ (X - ε) ε)) -
        deriv S.η (deriv χ X) * iteratedDeriv 2 χ X * ε) / ε := by
    field_simp [hne']
  rw [hrew, abs_div]
  calc _ ≤ C * |ε ^ 2| / |ε| := by gcongr
    _ = C * |ε| := by
        rw [abs_pow, sq]
        field_simp [abs_pos.mpr hne']

/-- Second-gradient continuum strain-gradient density
`\Psi_{\mathrm{grad},\eta}(F, H) = \frac{1}{2} \kappa_\eta (\eta'(F) H)^2`. -/
noncomputable def gradientEnergy (κ : ℝ) (η : ℝ → ℝ) (F H : ℝ) : ℝ :=
  κ / 2 * (deriv η F * H) ^ 2

lemma gradientEnergy_def (κ : ℝ) (η : ℝ → ℝ) (F H : ℝ) :
    gradientEnergy κ η F H = κ / 2 * (deriv η F * H) ^ 2 := by rfl

/-- Deformation-dependent gradient modulus `A_\eta(F) = \kappa_\eta (\eta'(F))^2`. -/
noncomputable def gradientModulus (κ : ℝ) (η : ℝ → ℝ) (F : ℝ) : ℝ :=
  κ * (deriv η F) ^ 2

lemma gradientModulus_def (κ : ℝ) (η : ℝ → ℝ) (F : ℝ) :
    gradientModulus κ η F = κ * (deriv η F) ^ 2 := by rfl

/-- `gradientEnergy κ η F H = gradientModulus κ η F / 2 * H ^ 2`. -/
lemma gradientEnergy_eq_half_modulus_mul_sq (κ : ℝ) (η : ℝ → ℝ) (F H : ℝ) :
    gradientEnergy κ η F H = gradientModulus κ η F / 2 * H ^ 2 := by
  rw [gradientEnergy_def, gradientModulus_def]
  ring

/-- For Seth–Hill strain `\eta_m`, `A_m(F) = \kappa_m F^{2m-2}` for `F > 0`. -/
theorem gradientModulus_sethHill (κ m : ℝ) {F : ℝ} (hF : 0 < F) :
    gradientModulus κ (sethHillStrain m) F = κ * F ^ (2 * m - 2) := by
  rw [gradientModulus_def, deriv_sethHillStrain m hF, ← Real.rpow_natCast (F ^ (m - 1)) 2,
    ← Real.rpow_mul hF.le]
  congr 2
  ring

/-- Matched pantograph-inspired stored energy
`\Psi_\eta(F, H) = \frac{\kappa_\eta}{2} (\eta'(F) H)^2 + \mathscr{U}(\eta(F))`. -/
noncomputable def matchedEnergy (κ : ℝ) (η U : ℝ → ℝ) (F H : ℝ) : ℝ :=
  κ / 2 * (deriv η F * H) ^ 2 + U (η F)

lemma matchedEnergy_def (κ : ℝ) (η U : ℝ → ℝ) (F H : ℝ) :
    matchedEnergy κ η U F H = κ / 2 * (deriv η F * H) ^ 2 + U (η F) := by rfl

/-- Mixed pantograph-inspired stored energy
`\Psi_{\eta,\xi}(F, H) = \frac{\kappa_\eta}{2} (\eta'(F) H)^2 + \mathscr{U}(\xi(F))`. -/
noncomputable def mixedEnergy (κ : ℝ) (η ξ U : ℝ → ℝ) (F H : ℝ) : ℝ :=
  κ / 2 * (deriv η F * H) ^ 2 + U (ξ F)

lemma mixedEnergy_def (κ : ℝ) (η ξ U : ℝ → ℝ) (F H : ℝ) :
    mixedEnergy κ η ξ U F H = κ / 2 * (deriv η F * H) ^ 2 + U (ξ F) := by rfl

/-- Matched energy specializations for engineering, Green–Lagrange, and Hencky strains. -/
theorem matchedEnergy_specializations (κ : ℝ) (U : ℝ → ℝ) {F : ℝ} (hF : 0 < F) (H : ℝ) :
    matchedEnergy κ engineeringNormalizedStrain.η U F H =
      κ / 2 * H ^ 2 + U (F - 1) ∧
    matchedEnergy κ greenLagrangeNormalizedStrain.η U F H =
      κ / 2 * (F * H) ^ 2 + U ((F ^ 2 - 1) / 2) ∧
    matchedEnergy κ henckyNormalizedStrain.η U F H =
      κ / (2 * F ^ 2) * H ^ 2 + U (Real.log F) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [matchedEnergy_def, engineeringNormalizedStrain_η]
    have hd : deriv engineeringNormalizedStrain.η F = 1 := by
      change deriv (sethHillStrain 1) F = 1
      rw [deriv_sethHillStrain 1 hF, sub_self, Real.rpow_zero]
    rw [hd, one_mul]
  · rw [matchedEnergy_def, greenLagrangeNormalizedStrain_η]
    have hd : deriv greenLagrangeNormalizedStrain.η F = F := by
      change deriv (sethHillStrain 2) F = F
      rw [deriv_sethHillStrain 2 hF, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [hd]
  · rw [matchedEnergy_def, henckyNormalizedStrain_η]
    have hd : deriv henckyNormalizedStrain.η F = F⁻¹ := by
      change deriv (sethHillStrain 0) F = F⁻¹
      rw [deriv_sethHillStrain 0 hF, zero_sub, Real.rpow_neg_one]
    rw [hd]
    field_simp [hF.ne']

/-- Reference-state linearization: if `\mathscr{U}(0) = \mathscr{U}'(0) = 0` and
`\mathscr{U}''(0) = \mu`, then for every normalized strain measure `\eta`,
`\frac{d}{dF}\mathscr{U}(\eta(F))|_{F=1} = 0` and
`\frac{d^2}{dF^2}\mathscr{U}(\eta(F))|_{F=1} = \mu`. -/
theorem reference_state_linearization (S : NormalizedStrain) {U : ℝ → ℝ} {μ : ℝ}
    (hU : ContDiffOn ℝ 2 U S.range) (hU'0 : deriv U 0 = 0) (hU''0 : iteratedDeriv 2 U 0 = μ) :
    deriv (fun F ↦ U (S.η F)) 1 = 0 ∧ iteratedDeriv 2 (fun F ↦ U (S.η F)) 1 = μ := by
  have hderiv1 : ∀ᶠ F in 𝓝 (1 : ℝ),
      deriv (fun x ↦ U (S.η x)) F = deriv U (S.η F) * deriv S.η F := by
    filter_upwards [S.isOpen_J.mem_nhds S.one_mem] with F hF
    have hUdiff : DifferentiableAt ℝ U (S.η F) :=
      (hU.contDiffAt (S.isOpen_range.mem_nhds ⟨F, hF, rfl⟩)).differentiableAt (by simp)
    exact (hUdiff.hasDerivAt.comp F (S.hasDerivAt hF)).deriv
  have hd1 : deriv (fun F ↦ U (S.η F)) 1 = 0 := by
    rw [hderiv1.self_of_nhds, S.map_one, hU'0, zero_mul]
  refine ⟨hd1, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hderiv1]
  have hU'_diff : DifferentiableAt ℝ (deriv U) 0 := by
    have : ContDiffAt ℝ 1 (deriv U) 0 :=
      (hU.deriv_of_isOpen S.isOpen_range (by norm_num)).contDiffAt
        (S.isOpen_range.mem_nhds S.zero_mem_range)
    exact this.differentiableAt (by simp)
  have hη'_diff : DifferentiableAt ℝ (deriv S.η) 1 := by
    have : ContDiffAt ℝ 1 (deriv S.η) 1 :=
      ((S.contDiffOn.deriv_of_isOpen S.isOpen_J (by simp)).contDiffAt
        (S.isOpen_J.mem_nhds S.one_mem)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact this.differentiableAt (by simp)
  have hU'1 : HasDerivAt (deriv U) (deriv (deriv U) (S.η 1)) (S.η 1) := by
    rw [S.map_one]
    exact hU'_diff.hasDerivAt
  have hc : HasDerivAt (fun F ↦ deriv U (S.η F)) (deriv (deriv U) (S.η 1) * deriv S.η 1) 1 :=
    hU'1.comp 1 (S.hasDerivAt S.one_mem)
  have hprod := hc.fun_mul hη'_diff.hasDerivAt
  rw [hprod.deriv, S.map_one, S.deriv_one, hU'0, zero_mul, add_zero, mul_one, mul_one]
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using hU''0

/-- If `\mathscr{U}(0) = 0` and `\mathscr{U}(s) > 0` for all `s \in K \setminus \{0\}`,
then `F = 1` is the unique global minimizer of `F \mapsto \mathscr{U}(\eta(F))` on `J`. -/
theorem unique_global_minimizer_lower_order (S : NormalizedStrain) {U : ℝ → ℝ}
    (hU0 : U 0 = 0) (hUpos : ∀ s ∈ S.range, s ≠ 0 → 0 < U s) :
    U (S.η 1) = 0 ∧ ∀ F ∈ S.J, F ≠ 1 → 0 < U (S.η F) := by
  refine ⟨by rw [S.map_one, hU0], fun F hF hne ↦ ?_⟩
  refine hUpos (S.η F) ⟨F, hF, rfl⟩ ?_
  intro heq
  exact hne (S.injOn hF S.one_mem (heq.trans S.map_one.symm))

end Papers.arxiv_2610_36198
