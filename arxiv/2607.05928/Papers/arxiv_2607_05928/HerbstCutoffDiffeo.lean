module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Reversed
   inequality of the Herbst-type and the related Euler-Lagrange system", arXiv:2607.05928,
   https://arxiv.org/abs/2607.05928. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.05928/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_05928.HerbstAnnulusLipschitz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Smooth Radial Cutoff Diffeomorphism and Kernel Perturbation Bounds

Construction of the $C^1$ compactly supported radial cutoff dilation diffeomorphism on
$\mathbb{R}^n$, its Jacobian determinant bounds, spherical-coordinate change of variables, and
uniform kernel perturbation estimates for the Herbst-type integral kernel, from
`arXiv:2607.05928v1` (*Reversed inequality of the Herbst-type and the related Euler–Lagrange
system* by Tiantian Zhou and Yutian Lei), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.05928».radialCutoff`, `radialCutoffDeriv`, `radialCutoff_bounds`,
  `radialCutoff_support_props`: $C^1$ radial cutoff function supported in $[d, 2 R]$ and equal to
  $1$ on $[2 d, R]$.
- `Papers.«arxiv-2607.05928».cutoffDiffeo`, `cutoffJacobian`, `cutoffDiffeo_annulus_props`,
  `cutoffJacobian_bounds`: radial diffeomorphism $\psi_t(x) = \exp(t \eta(\|x\|)) x$ and its
  Jacobian determinant $J_{\psi_t}(x)$.
- `Papers.«arxiv-2607.05928».quasiMeasurePreserving_cutoffDiffeo`, `lintegral_comp_cutoffDiffeo`:
  Lebesgue change-of-variables formula via spherical coordinates.
- `Papers.«arxiv-2607.05928».kernelPerturbConst`, `cutoffKernel_perturbation_bound`: exact
  kernel invariance inside $[2 d, R]^2$ and $O(|t|)$ pointwise relative perturbation bound on
  $\mathbb{R}^n \times \mathbb{R}^n$.

## Source correspondence

- `20246.tex` (`arXiv:2607.05928v1`):
  - Section 8 (`L1816-2095`, localized Pohozaev scaling machinery replacing formal radial
    differentiation across singularities): `cutoffDiffeo`, `lintegral_comp_cutoffDiffeo`,
    `cutoffKernel_perturbation_bound`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_05928

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

/-! ### Part 1: Smoothstep cutoff and radial cutoff diffeomorphism -/

private lemma nontrivial_euc_cd (n : ℕ) (hn : 1 ≤ n) : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
    have h1 : ‖(EuclideanSpace.single ⟨0, hn⟩ 1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      simp [PiLp.norm_single]
    simp [h] at h1⟩⟩

private def smoothStep (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3

private def smoothStepDeriv (s : ℝ) : ℝ := max 0 (6 * s * (1 - s))

private lemma smoothStep_spec :
    (∀ s ≤ 0, smoothStep s = 0) ∧ (∀ s, 1 ≤ s → smoothStep s = 1) ∧
    (∀ s, 0 ≤ smoothStep s ∧ smoothStep s ≤ 1) ∧
    (∀ s, 0 ≤ smoothStepDeriv s ∧ smoothStepDeriv s ≤ 3 / 2) ∧
    (∀ s, HasDerivAt smoothStep (smoothStepDeriv s) s) ∧
    Continuous smoothStep ∧ Continuous smoothStepDeriv := by
  have h0 : ∀ s ≤ 0, smoothStep s = 0 := fun s hs ↦ by dsimp only [smoothStep]; split_ifs; rfl
  have h1 : ∀ s, 1 ≤ s → smoothStep s = 1 := fun s hs ↦ by
    dsimp only [smoothStep]; split_ifs <;> first | rfl | linarith
  have hp : ∀ {s}, 0 < s → s < 1 → smoothStep s = 3 * s ^ 2 - 2 * s ^ 3 := fun {s} a b ↦ by
    dsimp only [smoothStep]; split_ifs <;> first | rfl | linarith
  have hbd : ∀ s, 0 ≤ smoothStep s ∧ smoothStep s ≤ 1 := fun s ↦ by
    dsimp only [smoothStep]; split_ifs with a b
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · push Not at a b; exact ⟨by nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 3 - 2 * s by
        linarith)], by nlinarith [mul_nonneg (sq_nonneg (1 - s)) (show 0 ≤ 1 + 2 * s by linarith)]⟩
  have hdbd : ∀ s, 0 ≤ smoothStepDeriv s ∧ smoothStepDeriv s ≤ 3 / 2 := fun s ↦
    ⟨le_max_left _ _, max_le (by norm_num) (by nlinarith [sq_nonneg (s - 1 / 2)])⟩
  have hderiv : ∀ s, HasDerivAt smoothStep (smoothStepDeriv s) s := fun s ↦ by
    let p : ℝ → ℝ := fun u ↦ 3 * u ^ 2 - 2 * u ^ 3
    have hpd : ∀ u : ℝ, HasDerivAt p (6 * u * (1 - u)) u := fun u ↦
      (((hasDerivAt_pow 2 u).const_mul 3).sub ((hasDerivAt_pow 3 u).const_mul 2)).congr_deriv
        (by ring)
    rcases lt_trichotomy s 0 with hs0 | rfl | hsp
    · rw [show smoothStepDeriv s = 0 from max_eq_left (by nlinarith)]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hs0) fun _ hu ↦ h0 _ hu.le)
    · rw [show smoothStepDeriv 0 = 0 from max_eq_left (by norm_num)]
      have hL : HasDerivWithinAt smoothStep 0 (Iic 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr (fun _ hu ↦ h0 _ hu) (h0 0 le_rfl)
      have hR : HasDerivWithinAt smoothStep 0 (Ici 0) 0 :=
        (by simpa using (hpd 0).hasDerivWithinAt :
          HasDerivWithinAt p 0 (Ici 0) 0).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ico_mem_nhdsGE zero_lt_one) fun u hu ↦ by
            rcases eq_or_lt_of_le hu.1 with rfl | hpos
            · norm_num [p, h0 0 le_rfl]
            · exact hp hpos hu.2) (by norm_num [p, h0 0 le_rfl])
      exact hasDerivWithinAt_univ.1 (Iic_union_Ici (a := (0 : ℝ)) ▸ hL.union hR)
    · rcases lt_trichotomy s 1 with hs1 | rfl | hsgt1
      · rw [show smoothStepDeriv s = 6 * s * (1 - s) from max_eq_right (by nlinarith)]
        exact (hpd s).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hsp hs1) fun _ hu ↦ hp hu.1 hu.2)
      · rw [show smoothStepDeriv 1 = 0 from max_eq_left (by norm_num)]
        have hL : HasDerivWithinAt smoothStep 0 (Iic 1) 1 :=
          (by simpa using (hpd 1).hasDerivWithinAt :
            HasDerivWithinAt p 0 (Iic 1) 1).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioc_mem_nhdsLE zero_lt_one) fun u hu ↦ by
              rcases eq_or_lt_of_le hu.2 with rfl | hlt
              · norm_num [p, h1 1 le_rfl]
              · exact hp hu.1 hlt) (by norm_num [p, h1 1 le_rfl])
        have hR : HasDerivWithinAt smoothStep 0 (Ici 1) 1 :=
          (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr (fun _ hu ↦ h1 _ hu)
            (h1 1 le_rfl)
        exact hasDerivWithinAt_univ.1 (Iic_union_Ici (a := (1 : ℝ)) ▸ hL.union hR)
      · rw [show smoothStepDeriv s = 0 from max_eq_left (by nlinarith)]
        exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds hsgt1) fun _ hu ↦ h1 _ hu.le)
  exact ⟨h0, h1, hbd, hdbd, hderiv,
    continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt,
    continuous_const.max
      ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))⟩

/-- $C^1$ radial cutoff supported in $[d, 2R]$ and identically $1$ on $[2d, R]$. -/
def radialCutoff (d R r : ℝ) : ℝ :=
  smoothStep ((r - d) / d) * (1 - smoothStep ((r - R) / R))

/-- Derivative of `radialCutoff d R`. -/
def radialCutoffDeriv (d R r : ℝ) : ℝ :=
  (smoothStepDeriv ((r - d) / d) / d) * (1 - smoothStep ((r - R) / R)) -
    smoothStep ((r - d) / d) * (smoothStepDeriv ((r - R) / R) / R)

private lemma hasDerivAt_radialCutoff {d R : ℝ} (r : ℝ) :
    HasDerivAt (radialCutoff d R) (radialCutoffDeriv d R r) r := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (u - d) / d) (1 / d) r :=
    (((hasDerivAt_id r).sub_const d).div_const d).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ (u - R) / R) (1 / R) r :=
    (((hasDerivAt_id r).sub_const R).div_const R).congr_deriv (by ring)
  change HasDerivAt (fun u ↦ smoothStep ((u - d) / d) * (1 - smoothStep ((u - R) / R))) _ r
  refine (((smoothStep_spec.2.2.2.2.1 _).comp r h1).mul ((hasDerivAt_const r (1 : ℝ)).sub
    ((smoothStep_spec.2.2.2.2.1 _).comp r h2))).congr_deriv ?_
  dsimp only [radialCutoffDeriv, Function.comp_def]; simp only [Pi.sub_apply, div_eq_mul_inv]; ring

/-- Continuity of `radialCutoff d R`. -/
lemma continuous_radialCutoff (d R : ℝ) : Continuous (radialCutoff d R) :=
  let hc := smoothStep_spec.2.2.2.2.2.1
  (hc.comp ((continuous_id.sub continuous_const).div_const d)).mul
    (continuous_const.sub (hc.comp ((continuous_id.sub continuous_const).div_const R)))

/-- Continuity of `radialCutoffDeriv d R`. -/
lemma continuous_radialCutoffDeriv (d R : ℝ) : Continuous (radialCutoffDeriv d R) :=
  let hc := smoothStep_spec.2.2.2.2.2.1; let hcd := smoothStep_spec.2.2.2.2.2.2
  ((hcd.comp ((continuous_id.sub continuous_const).div_const d) |>.div_const d).mul
    (continuous_const.sub (hc.comp ((continuous_id.sub continuous_const).div_const R)))).sub
    ((hc.comp ((continuous_id.sub continuous_const).div_const d)).mul
      ((hcd.comp ((continuous_id.sub continuous_const).div_const R)).div_const R))

/-- Pointwise `[0, 1]` range of `radialCutoff d R`. -/
lemma radialCutoff_bounds (d R r : ℝ) :
    0 ≤ radialCutoff d R r ∧ radialCutoff d R r ≤ 1 := by
  obtain ⟨a1, b1⟩ := smoothStep_spec.2.2.1 ((r - d) / d)
  obtain ⟨a2, b2⟩ := smoothStep_spec.2.2.1 ((r - R) / R)
  exact ⟨mul_nonneg a1 (by linarith),
    (mul_le_mul_of_nonneg_left (by linarith : 1 - smoothStep ((r - R) / R) ≤ 1) a1).trans
      (by linarith)⟩

/-- Support, plateau, and scale-invariant derivative bound `r * |radialCutoffDeriv d R r| ≤ 6` for
`radialCutoff`. -/
lemma radialCutoff_support_props {d R r : ℝ} (hd : 0 < d) (hR : 0 < R) :
    (r ≤ d → radialCutoff d R r = 0 ∧ radialCutoffDeriv d R r = 0) ∧
    (2 * R ≤ r → radialCutoff d R r = 0 ∧ radialCutoffDeriv d R r = 0) ∧
    (2 * d ≤ r → r ≤ R → radialCutoff d R r = 1 ∧ radialCutoffDeriv d R r = 0) ∧
    (0 ≤ r → r * |radialCutoffDeriv d R r| ≤ 6) := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_, fun hlo hhi ↦ ?_, fun hr ↦ ?_⟩
  · have hle : (r - d) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    simp [radialCutoff, radialCutoffDeriv, smoothStep_spec.1 _ hle,
      show smoothStepDeriv ((r - d) / d) = 0 from max_eq_left (by nlinarith)]
  · have hge : 1 ≤ (r - R) / R := (one_le_div hR).2 (by linarith)
    simp [radialCutoff, radialCutoffDeriv, smoothStep_spec.2.1 _ hge,
      show smoothStepDeriv ((r - R) / R) = 0 from max_eq_left (by nlinarith)]
  · have hge : 1 ≤ (r - d) / d := (one_le_div hd).2 (by linarith)
    have hle : (r - R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
    simp [radialCutoff, radialCutoffDeriv, smoothStep_spec.2.1 _ hge, smoothStep_spec.1 _ hle,
      show smoothStepDeriv ((r - d) / d) = 0 from max_eq_left (by nlinarith),
      show smoothStepDeriv ((r - R) / R) = 0 from max_eq_left (by nlinarith)]
  · obtain ⟨hs1_lo, hs1_hi⟩ := smoothStep_spec.2.2.1 ((r - d) / d)
    have hbd : ∀ {c : ℝ}, 0 < c → r * (smoothStepDeriv ((r - c) / c) / c) ≤ 3 := fun {c} hc ↦ by
      by_cases h2c : 2 * c ≤ r
      · have hs : 1 ≤ (r - c) / c := (one_le_div hc).2 (by linarith)
        rw [show smoothStepDeriv ((r - c) / c) = 0 from
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))]; norm_num
      · push Not at h2c
        rw [show r * (smoothStepDeriv ((r - c) / c) / c) = (r / c) * smoothStepDeriv ((r - c) / c)
          by ring]
        exact (mul_le_mul ((div_le_iff₀ hc).2 h2c.le) (smoothStep_spec.2.2.2.1 _).2
          (smoothStep_spec.2.2.2.1 _).1 zero_le_two).trans (by norm_num)
    have hnn1 : 0 ≤ smoothStepDeriv ((r - d) / d) / d :=
      div_nonneg (smoothStep_spec.2.2.2.1 _).1 hd.le
    have hnn2 : 0 ≤ smoothStepDeriv ((r - R) / R) / R :=
      div_nonneg (smoothStep_spec.2.2.2.1 _).1 hR.le
    have hsub1 : 1 - smoothStep ((r - R) / R) ≤ 1 := by
      linarith [(smoothStep_spec.2.2.1 ((r - R) / R)).1]
    have hnn_sub1 : 0 ≤ 1 - smoothStep ((r - R) / R) := by
      linarith [(smoothStep_spec.2.2.1 ((r - R) / R)).2]
    dsimp only [radialCutoffDeriv]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hr).trans ?_
    rw [abs_of_nonneg (mul_nonneg hnn1 hnn_sub1), abs_of_nonneg (mul_nonneg hs1_lo hnn2), mul_add,
      show r * (smoothStepDeriv ((r - d) / d) / d * (1 - smoothStep ((r - R) / R))) =
        (r * (smoothStepDeriv ((r - d) / d) / d)) * (1 - smoothStep ((r - R) / R)) by ring,
      show r * (smoothStep ((r - d) / d) * (smoothStepDeriv ((r - R) / R) / R)) =
        smoothStep ((r - d) / d) * (r * (smoothStepDeriv ((r - R) / R) / R)) by ring]
    linarith [mul_le_mul (hbd hd) hsub1 hnn_sub1 (by norm_num),
      mul_le_mul hs1_hi (hbd hR) (mul_nonneg hr hnn2) zero_le_one]

/-- Small-step bound `1 / (64 * (n + 1))` guaranteeing uniform invertibility of `cutoffDiffeo`. -/
def stepParamBound (n : ℕ) : ℝ := 1 / (64 * ((n : ℝ) + 1))

/-- Positivity and upper bounds on `stepParamBound n`. -/
lemma stepParamBound_props (n : ℕ) :
    0 < stepParamBound n ∧ stepParamBound n ≤ 1 / 64 ∧ (n : ℝ) * stepParamBound n ≤ 1 / 64 := by
  dsimp only [stepParamBound]; have hden : 0 < 64 * ((n : ℝ) + 1) := by positivity
  refine ⟨by positivity,
    (div_le_div_iff₀ hden (by norm_num)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n]), ?_⟩
  rw [mul_one_div, div_le_div_iff₀ hden (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]

private def radialProfile (d R t r : ℝ) : ℝ := r * Real.exp (t * radialCutoff d R r)

private def radialProfileDeriv (d R t r : ℝ) : ℝ :=
  Real.exp (t * radialCutoff d R r) * (1 + t * r * radialCutoffDeriv d R r)

/-- Radial cutoff dilation diffeomorphism `ψ_t(x) = exp(t η(‖x‖)) x` on `ℝⁿ`. -/
def cutoffDiffeo {n : ℕ} (d R t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := Real.exp (t * radialCutoff d R ‖x‖) • x

/-- Evaluation lemma for `cutoffDiffeo`. -/
lemma cutoffDiffeo_apply {n : ℕ} (d R t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cutoffDiffeo d R t x = Real.exp (t * radialCutoff d R ‖x‖) • x := by rfl

/-- At `t = 0`, `cutoffDiffeo d R 0` is the identity. -/
@[simp]
lemma cutoffDiffeo_zero {n : ℕ} (d R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cutoffDiffeo d R 0 x = x := by
  simp [cutoffDiffeo]

/-- `cutoffDiffeo d R t` maps nonzero points to nonzero points. -/
lemma cutoffDiffeo_ne_zero {n : ℕ} (d R t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    cutoffDiffeo d R t x ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' hx

/-- Differentiability of `t ↦ cutoffDiffeo d R t x` for fixed `x`. -/
lemma differentiableAt_cutoffDiffeo {n : ℕ} (d R : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ cutoffDiffeo d R t x) t₀ := by
  unfold cutoffDiffeo
  exact ((differentiableAt_id.mul_const (radialCutoff d R ‖x‖)).exp).smul_const x

/-- Jacobian determinant `J_{ψ_t}(x)` of `cutoffDiffeo d R t` on `ℝⁿ`. -/
def cutoffJacobian {n : ℕ} (d R t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp ((n : ℝ) * t * radialCutoff d R ‖x‖) * (1 + t * ‖x‖ * radialCutoffDeriv d R ‖x‖)

/-- Evaluation lemma for `cutoffJacobian`. -/
lemma cutoffJacobian_apply {n : ℕ} (d R t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cutoffJacobian d R t x =
      Real.exp ((n : ℝ) * t * radialCutoff d R ‖x‖) *
        (1 + t * ‖x‖ * radialCutoffDeriv d R ‖x‖) := by rfl

/-- At `t = 0`, `cutoffJacobian d R 0 x = 1`. -/
@[simp]
lemma cutoffJacobian_zero {n : ℕ} (d R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cutoffJacobian d R 0 x = 1 := by
  simp [cutoffJacobian]

/-- Continuity of `cutoffDiffeo d R t`. -/
lemma continuous_cutoffDiffeo {n : ℕ} (d R t : ℝ) : Continuous (cutoffDiffeo (n := n) d R t) :=
  (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_radialCutoff d R).comp continuous_norm))).smul continuous_id

/-- Continuity of `cutoffJacobian d R t`. -/
lemma continuous_cutoffJacobian {n : ℕ} (d R t : ℝ) :
    Continuous (cutoffJacobian (n := n) d R t) :=
  (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_radialCutoff d R).comp continuous_norm))).mul
    (continuous_const.add ((continuous_const.mul continuous_norm).mul
      ((continuous_radialCutoffDeriv d R).comp continuous_norm)))

/-- Two-sided and Lipschitz bounds for `exp (c * t * radialCutoff d R r)`. -/
lemma exp_radialCutoff_bounds {d R c t r : ℝ} (hct : |c| * |t| ≤ 1 / 2) :
    1 / 2 ≤ Real.exp (c * t * radialCutoff d R r) ∧
      Real.exp (c * t * radialCutoff d R r) ≤ 2 ∧
      |Real.exp (c * t * radialCutoff d R r) - 1| ≤ 2 * |c| * |t| := by
  obtain ⟨hη0, hη1⟩ := radialCutoff_bounds d R r
  have harg : |c * t * radialCutoff d R r| ≤ |c| * |t| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hη0]; exact mul_le_of_le_one_right (by positivity) hη1
  obtain ⟨a, b, l⟩ := exp_bounds_of_abs_le_half (harg.trans hct)
  exact ⟨a, b, l.trans (by nlinarith [mul_le_mul_of_nonneg_left harg zero_le_two])⟩

/-- Annulus mapping and exterior identity properties of `cutoffDiffeo d R t`. -/
lemma cutoffDiffeo_annulus_props {n : ℕ} {d R t : ℝ} (hd : 0 < d) (hR : 0 < R)
    (ht : |t| ≤ stepParamBound n) :
    (∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ closedAnnulus n d (2 * R) →
      cutoffDiffeo d R t x ∈ closedAnnulus n (d / 2) (4 * R)) ∧
    (∀ {x : EuclideanSpace ℝ (Fin n)}, x ∉ closedAnnulus n d (2 * R) →
      radialCutoff d R ‖x‖ = 0 ∧ cutoffDiffeo d R t x = x) := by
  have ht1 : |(1 : ℝ)| * |t| ≤ 1 / 2 := by
    rw [abs_one, one_mul]; exact (ht.trans (stepParamBound_props n).2.1).trans (by norm_num)
  refine ⟨fun {x} hx ↦ ?_, fun {x} hx ↦ ?_⟩
  · rw [mem_closedAnnulus] at hx
    obtain ⟨hlo, hhi, _⟩ := exp_radialCutoff_bounds (d := d) (R := R) (c := 1) (t := t)
      (r := ‖x‖) ht1
    rw [one_mul] at hlo hhi; dsimp only [cutoffDiffeo]; rw [mem_closedAnnulus]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ⟨(by linarith : d / 2 = (1 / 2 : ℝ) * d) ▸
      (mul_le_mul hlo hx.1 hd.le (Real.exp_pos _).le),
      (mul_le_mul hhi hx.2 (norm_nonneg x) zero_le_two).trans_eq (by ring)⟩
  · have hη0 : radialCutoff d R ‖x‖ = 0 := by
      by_cases hlt : ‖x‖ < d
      · exact ((radialCutoff_support_props hd hR).1 hlt.le).1
      · push Not at hlt
        exact ((radialCutoff_support_props hd hR).2.1
          (lt_of_not_ge fun hle ↦ hx (mem_closedAnnulus.2 ⟨hlt, hle⟩)).le).1
    exact ⟨hη0, by simp [cutoffDiffeo, hη0]⟩

private lemma radialProfile_and_jacobian_bounds {n : ℕ} {d R t : ℝ} (hd : 0 < d) (hR : 0 < R)
    (ht : |t| ≤ stepParamBound n) :
    (∀ r, HasDerivAt (radialProfile d R t) (radialProfileDeriv d R t r) r) ∧
    (∀ r, 0 ≤ r → 1 / 4 ≤ radialProfileDeriv d R t r ∧ radialProfileDeriv d R t r ≤ 4) ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      1 / 4 ≤ cutoffJacobian d R t x ∧ cutoffJacobian d R t x ≤ 4) := by
  have ht1 : |(1 : ℝ)| * |t| ≤ 1 / 2 := by
    rw [abs_one, one_mul]; exact (ht.trans (stepParamBound_props n).2.1).trans (by norm_num)
  have hnt : |(n : ℝ)| * |t| ≤ 1 / 2 := by
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    exact ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)).trans
      (stepParamBound_props n).2.2).trans (by norm_num)
  have ht_le := ht.trans (stepParamBound_props n).2.1
  have hbd_lin : ∀ r ≥ 0, 1 / 2 ≤ 1 + t * r * radialCutoffDeriv d R r ∧
      1 + t * r * radialCutoffDeriv d R r ≤ 2 := fun r hr ↦ by
    have htr : |t * r * radialCutoffDeriv d R r| ≤ 6 * |t| := by
      rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg hr, mul_comm 6]
      exact mul_le_mul_of_nonneg_left ((radialCutoff_support_props hd hR).2.2.2 hr) (abs_nonneg t)
    exact ⟨by linarith [(abs_le.1 htr).1], by linarith [(abs_le.1 htr).2]⟩
  refine ⟨fun r ↦ ((hasDerivAt_id r).mul (((hasDerivAt_radialCutoff r).const_mul t).exp)
      ).congr_deriv (by dsimp only [radialProfileDeriv, id_eq]; ring),
    fun r hr ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨elo, ehi, _⟩ := exp_radialCutoff_bounds (d := d) (R := R) (r := r) ht1
    rw [one_mul] at elo ehi; obtain ⟨l1, l2⟩ := hbd_lin r hr
    dsimp only [radialProfileDeriv]; exact ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨elo, ehi, _⟩ := exp_radialCutoff_bounds (d := d) (R := R) (c := (n : ℝ))
      (t := t) (r := ‖x‖) hnt
    obtain ⟨l1, l2⟩ := hbd_lin ‖x‖ (norm_nonneg x)
    dsimp only [cutoffJacobian]; exact ⟨by nlinarith, by nlinarith⟩

/-- Uniform two-sided bounds `1 / 4 ≤ cutoffJacobian d R t x ≤ 4` for `|t| ≤ stepParamBound n`. -/
lemma cutoffJacobian_bounds {n : ℕ} {d R t : ℝ} (hd : 0 < d) (hR : 0 < R)
    (ht : |t| ≤ stepParamBound n) (x : EuclideanSpace ℝ (Fin n)) :
    1 / 4 ≤ cutoffJacobian d R t x ∧ cutoffJacobian d R t x ≤ 4 :=
  (radialProfile_and_jacobian_bounds hd hR ht).2.2 x

private lemma lintegral_comp_cutoffDiffeo_measurable {n : ℕ} (hn : 1 ≤ n) {d R t : ℝ}
    (hd : 0 < d) (hR : 0 < R) (ht : |t| ≤ stepParamBound n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ ξ, f (cutoffDiffeo d R t ξ) * ENNReal.ofReal (cutoffJacobian d R t ξ) := by
  have := nontrivial_euc_cd n hn
  obtain ⟨hdrv, hdrv_bd, _⟩ := radialProfile_and_jacobian_bounds hd hR ht
  have hcont : Continuous (radialProfile d R t) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hdrv r).continuousAt
  have hstrict : StrictMonoOn (radialProfile d R t) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun r hr ↦ by
      rw [interior_Ici] at hr; rw [(hdrv r).deriv]; linarith [(hdrv_bd r hr.le).1]
  have himg : radialProfile d R t '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    refine Subset.antisymm (fun _ ⟨r, hr, hrx⟩ ↦ hrx ▸ (show radialProfile d R t 0 = 0 by
      simp [radialProfile]) ▸ hstrict (le_rfl : (0 : ℝ) ∈ Ici 0) hr.le hr) fun y (hy : 0 < y) ↦ ?_
    let M : ℝ := max (2 * R) (y + 1)
    have hval0 : radialProfile d R t 0 = 0 := by simp [radialProfile]
    have hvalM : radialProfile d R t M = M := by
      dsimp only [radialProfile]
      rw [((radialCutoff_support_props hd hR).2.1 (le_max_left _ _)).1, mul_zero, Real.exp_zero,
        mul_one]
    obtain ⟨r, hrIcc, hry⟩ := intermediate_value_Icc
      (lt_of_lt_of_le (by positivity) (le_max_left (2 * R) (y + 1))).le hcont.continuousOn
      (by rw [hval0, hvalM]; exact ⟨hy.le, (lt_add_one y).le.trans (le_max_right _ _)⟩)
    refine ⟨r, lt_of_le_of_ne hrIcc.1 ?_, hry⟩
    rintro rfl; rw [hval0] at hry; linarith
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun ξ ↦ f (cutoffDiffeo d R t ξ) * ENNReal.ofReal (cutoffJacobian d R t ξ)
  have hg_meas : Measurable g := (hf.comp (continuous_cutoffDiffeo d R t).measurable).mul
    (ENNReal.measurable_ofReal.comp (continuous_cutoffJacobian d R t).measurable)
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hg_meas, finrank_euclideanSpace_fin]
  refine lintegral_congr fun ω ↦ ?_
  have hω_norm : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.1 ω.2
  conv_lhs => rw [← himg]
  rw [MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    (fun r _ ↦ (hdrv r).hasDerivWithinAt) (hstrict.mono Ioi_subset_Ici_self).monotoneOn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hrω : ‖r • (ω : EuclideanSpace ℝ (Fin n))‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hω_norm, mul_one]
  have hψ_eq : cutoffDiffeo d R t (r • (ω : EuclideanSpace ℝ (Fin n))) =
      radialProfile d R t r • (ω : EuclideanSpace ℝ (Fin n)) := by
    dsimp only [cutoffDiffeo, radialProfile]; rw [hrω, smul_smul, mul_comm]
  have hjac_id : radialProfileDeriv d R t r * (radialProfile d R t r) ^ (n - 1) =
      r ^ (n - 1) * cutoffJacobian d R t (r • (ω : EuclideanSpace ℝ (Fin n))) := by
    dsimp only [radialProfile, radialProfileDeriv, cutoffJacobian]; rw [hrω, mul_pow]
    have hexp_pow : Real.exp (t * radialCutoff d R r) *
        Real.exp (t * radialCutoff d R r) ^ (n - 1) =
        Real.exp ((n : ℝ) * t * radialCutoff d R r) := by
      rw [← pow_succ' _ (n - 1), Nat.sub_add_cancel hn, ← Real.exp_nat_mul, mul_assoc]
    calc Real.exp (t * radialCutoff d R r) * (1 + t * r * radialCutoffDeriv d R r) *
          (r ^ (n - 1) * Real.exp (t * radialCutoff d R r) ^ (n - 1))
        = r ^ (n - 1) * (Real.exp (t * radialCutoff d R r) *
            Real.exp (t * radialCutoff d R r) ^ (n - 1)) *
            (1 + t * r * radialCutoffDeriv d R r) := by ring
      _ = r ^ (n - 1) * (Real.exp ((n : ℝ) * t * radialCutoff d R r) *
            (1 + t * r * radialCutoffDeriv d R r)) := by rw [hexp_pow]; ring
  dsimp only [g]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith [(hdrv_bd r hr.le).1]), hjac_id, hψ_eq,
    ENNReal.ofReal_mul (pow_nonneg hr.le _)]; ring

/-- `cutoffDiffeo d R t` is quasi-measure-preserving for Lebesgue measure on `ℝⁿ`. -/
lemma quasiMeasurePreserving_cutoffDiffeo {n : ℕ} (hn : 1 ≤ n) {d R t : ℝ}
    (hd : 0 < d) (hR : 0 < R) (ht : |t| ≤ stepParamBound n) :
    QuasiMeasurePreserving (cutoffDiffeo (n := n) d R t) volume volume := by
  refine ⟨(continuous_cutoffDiffeo d R t).measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  have h1 := lintegral_comp_cutoffDiffeo_measurable hn hd hR ht (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs, h0] at h1
  have hle : ENNReal.ofReal (1 / 4 : ℝ) * volume (cutoffDiffeo d R t ⁻¹' s) ≤
      ∫⁻ ξ, s.indicator 1 (cutoffDiffeo d R t ξ) * ENNReal.ofReal (cutoffJacobian d R t ξ) := by
    rw [← lintegral_indicator_one ((continuous_cutoffDiffeo d R t).measurable hs),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ ↦ ?_
    by_cases hξ : cutoffDiffeo d R t ξ ∈ s
    · simp only [mem_preimage, hξ, indicator_of_mem, Pi.one_apply, mul_one, one_mul]
      exact ENNReal.ofReal_le_ofReal (cutoffJacobian_bounds hd hR ht ξ).1
    · simp [hξ]
  rw [Measure.map_apply (continuous_cutoffDiffeo d R t).measurable hs]
  exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 (hle.trans h1.symm.le))).resolve_left
    (ENNReal.ofReal_pos.2 (by norm_num)).ne'

/-- Lebesgue change-of-variables formula along `cutoffDiffeo d R t` on `ℝⁿ`. -/
lemma lintegral_comp_cutoffDiffeo {n : ℕ} (hn : 1 ≤ n) {d R t : ℝ} (hd : 0 < d)
    (hR : 0 < R) (ht : |t| ≤ stepParamBound n) {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf : AEMeasurable f volume) :
    (∫⁻ x, f x) = ∫⁻ ξ, f (cutoffDiffeo d R t ξ) * ENNReal.ofReal (cutoffJacobian d R t ξ) := by
  have hae := (quasiMeasurePreserving_cutoffDiffeo hn hd hR ht).ae_eq_comp hf.ae_eq_mk
  rw [lintegral_congr_ae hf.ae_eq_mk,
    lintegral_comp_cutoffDiffeo_measurable hn hd hR ht hf.measurable_mk]
  refine lintegral_congr_ae (hae.mono fun ξ hξ ↦ ?_)
  dsimp only [Function.comp_def] at hξ ⊢; rw [← hξ]

/-! ### Part 2: Kernel perturbation bounds under `cutoffDiffeo` -/

private lemma cutoffDiffeo_sub_id_lipschitz {n : ℕ} {d R t : ℝ} (hd : 0 < d) (hR : 0 < R)
    (ht : |t| ≤ stepParamBound n) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖(cutoffDiffeo d R t y - y) - (cutoffDiffeo d R t x - x)‖ ≤ 14 * |t| * ‖x - y‖ := by
  let g_t : ℝ → ℝ := fun r ↦ Real.exp (t * radialCutoff d R r) - 1
  have ht_half : |1| * |t| ≤ 1 / 2 := by
    rw [abs_one, one_mul]; exact (ht.trans (stepParamBound_props n).2.1).trans (by norm_num)
  have hg_abs : ∀ r, |g_t r| ≤ 2 * |t| := fun r ↦ by
    simpa [g_t] using (exp_radialCutoff_bounds (d := d) (R := R) (r := r) ht_half).2.2
  have hg_deriv : ∀ r, HasDerivAt g_t
      (Real.exp (t * radialCutoff d R r) * (t * radialCutoffDeriv d R r)) r := fun r ↦
    (((hasDerivAt_radialCutoff r).const_mul t).exp.sub_const 1).congr_deriv (by ring)
  have hstep : ∀ {u v : EuclideanSpace ℝ (Fin n)}, ‖u‖ ≤ ‖v‖ →
      ‖g_t ‖v‖ • v - g_t ‖u‖ • u‖ ≤ 14 * |t| * ‖u - v‖ := fun {u v} huv ↦ by
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · have hu_zero : u = 0 := norm_eq_zero.1 hu0.symm; subst hu_zero
      simp only [smul_zero, sub_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hg_abs ‖v‖) (norm_nonneg v)).trans
        (by nlinarith [abs_nonneg t, norm_nonneg v])
    · have hbd : ∀ r ∈ Icc ‖u‖ ‖v‖, ‖deriv g_t r‖ ≤ (12 * |t|) / ‖u‖ := fun r hr ↦ by
        have hr_pos : 0 < r := hu_pos.trans_le hr.1
        rw [(hg_deriv r).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_hi := (exp_radialCutoff_bounds (d := d) (R := R) (r := r) ht_half).2.1
        rw [one_mul] at hexp_hi
        have h1 : |radialCutoffDeriv d R r| * ‖u‖ ≤ 6 :=
          (mul_le_mul_of_nonneg_left hr.1 (abs_nonneg _)).trans
            (by linarith [(radialCutoff_support_props hd hR).2.2.2 hr_pos.le])
        rw [le_div_iff₀ hu_pos]
        linarith [mul_le_mul (mul_le_mul_of_nonneg_right hexp_hi (abs_nonneg t)) h1
          (by positivity) (by positivity)]
      have hmvt := (convex_Icc ‖u‖ ‖v‖).norm_image_sub_le_of_norm_deriv_le
        (fun r _ ↦ (hg_deriv r).differentiableAt) hbd ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hterm2 : |g_t ‖v‖ - g_t ‖u‖| * ‖u‖ ≤ 12 * |t| * ‖u - v‖ := by
        have hm1 := mul_le_mul_of_nonneg_right hmvt hu_pos.le
        rw [show (12 * |t|) / ‖u‖ * |‖v‖ - ‖u‖| * ‖u‖ = 12 * |t| * |‖v‖ - ‖u‖| by
          field_simp [hu_pos.ne'], abs_sub_comm ‖v‖ ‖u‖] at hm1
        exact hm1.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (by positivity))
      rw [show g_t ‖v‖ • v - g_t ‖u‖ • u = g_t ‖v‖ • (v - u) + (g_t ‖v‖ - g_t ‖u‖) • u by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev v u]
      linarith [mul_le_mul_of_nonneg_right (hg_abs ‖v‖) (norm_nonneg (u - v)), hterm2]
  have hrew : ∀ z : EuclideanSpace ℝ (Fin n), cutoffDiffeo d R t z - z = g_t ‖z‖ • z := fun z ↦ by
    dsimp only [cutoffDiffeo, g_t]; rw [sub_smul, one_smul]
  rw [hrew y, hrew x]
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact hstep hxy
  · rw [← norm_neg, neg_sub, norm_sub_rev x y]; exact hstep hyx

/-- Uniform constant controlling the kernel relative error under `cutoffDiffeo`. -/
def kernelPerturbConst (n : ℕ) (γ : ℝ) : ℝ :=
  8 * (((n : ℝ) - γ) * (1 / 2 : ℝ) ^ (γ - (n : ℝ) - 1) * 14) +
    4 * (γ * (1 / 2 : ℝ) ^ (-γ - 1) * 2) + (4 * (n : ℝ) + 6) + 1

/-- Positivity of `kernelPerturbConst n γ` when `1 < γ < n`. -/
lemma kernelPerturbConst_pos (n : ℕ) {γ : ℝ} (hγ1 : 1 < γ) (hγn : γ < (n : ℝ)) :
    0 < kernelPerturbConst n γ := by
  have : 0 < (n : ℝ) - γ := sub_pos.2 hγn; have : 0 < γ := zero_lt_one.trans hγ1
  dsimp only [kernelPerturbConst]; positivity

/-- Exact invariance on `closedAnnulus n (2 * d) R ×ˢ closedAnnulus n (2 * d) R` and uniform
`O(|t|)` relative perturbation estimate on `ℝⁿ × ℝⁿ` for `herbstKernel` under `cutoffDiffeo`. -/
lemma cutoffKernel_perturbation_bound {n : ℕ} {γ d R t : ℝ} (hγ1 : 1 < γ)
    (hγn : γ < (n : ℝ)) (hd : 0 < d) (hR : 8 * d < R) (ht : |t| ≤ stepParamBound n)
    {ξ y : EuclideanSpace ℝ (Fin n)} (hy0 : y ≠ 0) (hξy : ξ ≠ y) :
    let N := herbstKernel γ (cutoffDiffeo d R t ξ) (cutoffDiffeo d R t y) *
      cutoffJacobian d R t ξ
    (ξ ∈ closedAnnulus n (2 * d) R → y ∈ closedAnnulus n (2 * d) R → N = herbstKernel γ ξ y) ∧
      |N - herbstKernel γ ξ y| ≤ kernelPerturbConst n γ * |t| * herbstKernel γ ξ y := by
  intro N; have hR_pos : 0 < R := by linarith
  have hxy_pos : 0 < ‖ξ - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hξy)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  refine ⟨fun hξA hyA ↦ ?_, ?_⟩
  · obtain ⟨hηξ, hηξ'⟩ := (radialCutoff_support_props hd hR_pos).2.2.1
      (mem_closedAnnulus.1 hξA).1 (mem_closedAnnulus.1 hξA).2
    obtain ⟨hηy, _⟩ := (radialCutoff_support_props hd hR_pos).2.2.1
      (mem_closedAnnulus.1 hyA).1 (mem_closedAnnulus.1 hyA).2
    have hψξ : cutoffDiffeo d R t ξ = Real.exp t • ξ := by simp [cutoffDiffeo, hηξ]
    have hψy : cutoffDiffeo d R t y = Real.exp t • y := by simp [cutoffDiffeo, hηy]
    have hjac : cutoffJacobian d R t ξ = Real.exp ((n : ℝ) * t) := by
      simp [cutoffJacobian, hηξ, hηξ']
    dsimp only [N]; rw [herbstKernel_apply, herbstKernel_apply]
    rw [hψξ, hψy, hjac, ← smul_sub, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos t).le, Real.mul_rpow (Real.exp_pos t).le hxy_pos.le,
      Real.mul_rpow (Real.exp_pos t).le hy_pos.le, ← Real.exp_mul, ← Real.exp_mul]
    have hexp_c : Real.exp (t * (γ - (n : ℝ))) * Real.exp (t * (-γ)) * Real.exp ((n : ℝ) * t) =
        1 := by
      rw [← Real.exp_add, ← Real.exp_add,
        show t * (γ - (n : ℝ)) + t * (-γ) + (n : ℝ) * t = 0 by ring, Real.exp_zero]
    calc Real.exp (t * (γ - (n : ℝ))) * ‖ξ - y‖ ^ (γ - (n : ℝ)) *
          (Real.exp (t * (-γ)) * ‖y‖ ^ (-γ)) * Real.exp ((n : ℝ) * t)
        = (Real.exp (t * (γ - (n : ℝ))) * Real.exp (t * (-γ)) * Real.exp ((n : ℝ) * t)) *
            (‖ξ - y‖ ^ (γ - (n : ℝ)) * ‖y‖ ^ (-γ)) := by ring
      _ = ‖ξ - y‖ ^ (γ - (n : ℝ)) * ‖y‖ ^ (-γ) := by rw [hexp_c, one_mul]
  · have ht_half : |1| * |t| ≤ 1 / 2 := by
      rw [abs_one, one_mul]; exact (ht.trans (stepParamBound_props n).2.1).trans (by norm_num)
    have hnt_half : |(n : ℝ)| * |t| ≤ 1 / 2 := by
      rw [abs_of_nonneg (Nat.cast_nonneg n)]
      exact ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)).trans
        (stepParamBound_props n).2.2).trans (by norm_num)
    let q₁_r : ℝ := ‖cutoffDiffeo d R t ξ - cutoffDiffeo d R t y‖ / ‖ξ - y‖
    have hq₁_diff : |q₁_r - 1| ≤ 14 * |t| := by
      have hlip := cutoffDiffeo_sub_id_lipschitz hd hR_pos ht y ξ
      rw [norm_sub_rev y ξ] at hlip
      have hsub : |‖cutoffDiffeo d R t ξ - cutoffDiffeo d R t y‖ - ‖ξ - y‖| ≤
          14 * |t| * ‖ξ - y‖ :=
        (abs_norm_sub_norm_le _ _).trans ((congr_arg norm (show
          (cutoffDiffeo d R t ξ - cutoffDiffeo d R t y) - (ξ - y) =
            (cutoffDiffeo d R t ξ - ξ) - (cutoffDiffeo d R t y - y) by abel)) ▸ hlip)
      dsimp only [q₁_r]; rwa [div_sub_one hxy_pos.ne', abs_div, abs_of_pos hxy_pos,
        div_le_iff₀ hxy_pos]
    have hq₁_lo : 1 / 2 ≤ q₁_r := by
      linarith [(abs_le.1 hq₁_diff).1, ht.trans (stepParamBound_props n).2.1]
    let α₁ : ℝ := q₁_r ^ (γ - (n : ℝ))
    let c₁ : ℝ := ((n : ℝ) - γ) * (1 / 2 : ℝ) ^ (γ - (n : ℝ) - 1) * 14
    have hα₁_sub : |α₁ - 1| ≤ c₁ * |t| := by
      have hmvt := abs_rpow_sub_rpow_le_of_le_one (α := γ - (n : ℝ)) (by linarith)
        (by norm_num : (0 : ℝ) < 1 / 2) hq₁_lo (by norm_num : (1 / 2 : ℝ) ≤ 1)
      rw [Real.one_rpow, abs_of_neg (by linarith : γ - (n : ℝ) < 0), neg_sub] at hmvt
      exact hmvt.trans ((mul_le_mul_of_nonneg_left hq₁_diff (by
        have := sub_pos.2 hγn; positivity)).trans_eq (by dsimp only [c₁]; ring))
    let q₂_r : ℝ := Real.exp (t * radialCutoff d R ‖y‖)
    have hq₂_bd := exp_radialCutoff_bounds (d := d) (R := R) (r := ‖y‖) ht_half
    let α₂ : ℝ := q₂_r ^ (-γ); let c₂ : ℝ := γ * (1 / 2 : ℝ) ^ (-γ - 1) * 2
    have hα₂_sub : |α₂ - 1| ≤ c₂ * |t| := by
      have hmvt := abs_rpow_sub_rpow_le_of_le_one (α := -γ) (by linarith)
        (by norm_num : (0 : ℝ) < 1 / 2) (by simpa only [one_mul] using hq₂_bd.1)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      rw [Real.one_rpow, abs_of_neg (by linarith : -γ < 0), neg_neg] at hmvt
      exact hmvt.trans ((mul_le_mul_of_nonneg_left (by
        simpa only [abs_one, mul_one, one_mul] using hq₂_bd.2.2) (by positivity)).trans_eq
        (by dsimp only [c₂]; ring))
    have hα₂_ub : |α₂| ≤ 2 := by
      rw [abs_of_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _)]
      have hexp_le := (exp_radialCutoff_bounds (d := d) (R := R) (c := -γ) (t := t) (r := ‖y‖)
        (by rw [abs_neg, abs_of_pos (zero_lt_one.trans hγ1)]
            exact (mul_le_mul_of_nonneg_right hγn.le (abs_nonneg t)).trans (by
              rw [abs_of_nonneg (Nat.cast_nonneg n)] at hnt_half; exact hnt_half))).2.1
      rwa [← Real.exp_mul, mul_comm _ (-γ), ← mul_assoc]
    let α₃ : ℝ := cutoffJacobian d R t ξ
    have hα₃_ub : |α₃| ≤ 4 := by
      have hj := cutoffJacobian_bounds hd hR_pos ht ξ
      rw [abs_of_nonneg (by linarith [hj.1])]; exact hj.2
    let c₃ : ℝ := 4 * (n : ℝ) + 6
    have hα₃_sub : |α₃ - 1| ≤ c₃ * |t| := by
      let e₃ := Real.exp ((n : ℝ) * t * radialCutoff d R ‖ξ‖)
      let b₃ := t * ‖ξ‖ * radialCutoffDeriv d R ‖ξ‖
      have he₃_diff : |e₃ - 1| ≤ 2 * (n : ℝ) * |t| := by
        simpa [e₃, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
          (exp_radialCutoff_bounds (d := d) (R := R) (r := ‖ξ‖) hnt_half).2.2
      have hb₃_abs : |b₃| ≤ 6 * |t| := by
        dsimp only [b₃]; rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg ξ), mul_comm 6]
        exact mul_le_mul_of_nonneg_left ((radialCutoff_support_props hd hR_pos).2.2.2
          (norm_nonneg ξ)) (abs_nonneg t)
      have hb₃_1 : |1 + b₃| ≤ 2 := by
        have := ht.trans (stepParamBound_props n).2.1
        linarith [abs_add_le (1 : ℝ) b₃, show |(1 : ℝ)| = 1 from abs_one]
      have hprod_bd : |(e₃ - 1) * (1 + b₃)| ≤ 2 * (n : ℝ) * |t| * 2 := by
        rw [abs_mul]; exact mul_le_mul he₃_diff hb₃_1 (abs_nonneg _) (by positivity)
      rw [show α₃ - 1 = (e₃ - 1) * (1 + b₃) + b₃ by
        dsimp only [α₃, cutoffJacobian, e₃, b₃]; ring]
      exact ((abs_add_le _ _).trans (add_le_add hprod_bd hb₃_abs)).trans_eq
        (by dsimp only [c₃]; ring)
    have hN_eq : N = (α₁ * α₂ * α₃) * herbstKernel γ ξ y := by
      have h1 : ‖cutoffDiffeo d R t ξ - cutoffDiffeo d R t y‖ ^ (γ - (n : ℝ)) =
          α₁ * ‖ξ - y‖ ^ (γ - (n : ℝ)) := by
        have hmul : ‖cutoffDiffeo d R t ξ - cutoffDiffeo d R t y‖ = q₁_r * ‖ξ - y‖ := by
          dsimp only [q₁_r]; rw [div_mul_cancel₀ _ hxy_pos.ne']
        rw [hmul, Real.mul_rpow (by linarith) hxy_pos.le]
      have h2 : ‖cutoffDiffeo d R t y‖ ^ (-γ) = α₂ * ‖y‖ ^ (-γ) := by
        dsimp only [cutoffDiffeo, α₂, q₂_r]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.mul_rpow (Real.exp_pos _).le hy_pos.le]
      dsimp only [N, α₃]; rw [herbstKernel_apply, herbstKernel_apply, h1, h2]; ring
    have hprod_sub : |α₁ * α₂ * α₃ - 1| ≤ kernelPerturbConst n γ * |t| := by
      have hc₁_nn : 0 ≤ c₁ := by have := sub_pos.2 hγn; dsimp only [c₁]; positivity
      have hc₂_nn : 0 ≤ c₂ := by dsimp only [c₂]; positivity
      rw [show α₁ * α₂ * α₃ - 1 = (α₁ - 1) * (α₂ * α₃) + (α₂ - 1) * α₃ + (α₃ - 1) by ring]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      simp_rw [abs_mul]
      have hbd12 := add_le_add (add_le_add (mul_le_mul hα₁_sub (mul_le_mul hα₂_ub hα₃_ub
        (abs_nonneg _) zero_le_two) (by positivity) (by positivity))
        (mul_le_mul hα₂_sub hα₃_ub (abs_nonneg _) (by positivity))) hα₃_sub
      exact hbd12.trans (by dsimp only [kernelPerturbConst, c₁, c₂, c₃]; nlinarith [abs_nonneg t])
    rw [hN_eq, show (α₁ * α₂ * α₃) * herbstKernel γ ξ y - herbstKernel γ ξ y =
      (α₁ * α₂ * α₃ - 1) * herbstKernel γ ξ y by ring, abs_mul,
      abs_of_nonneg (herbstKernel_nonneg γ ξ y)]
    exact mul_le_mul_of_nonneg_right hprod_sub (herbstKernel_nonneg γ ξ y)

end Papers.arxiv_2607_05928

end
