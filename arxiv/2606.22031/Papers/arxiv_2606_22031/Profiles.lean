module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.NFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quasilinear Profiles, Momentum Fields, and Mechanical Energy

Structural profile hypotheses `(φ₁)–(φ₂)` (`IsQuasilinearProfile`) and Orlicz
$N$-function estimates for `Piero-Renan_2026_.tex`, together
with the conjugate momentum map `momentumField`, radial inverse `momentumInv`, global
homeomorphism `momentumHomeomorph`, mechanical energy density `energyDensity`, and
trajectory energy `energy`.

## Main declarations

* `Papers.arxiv_2606_22031.IsQuasilinearProfile`:
  structural conditions `(φ₁)–(φ₂)` on `ϕ : ℝ → ℝ`.
* `Papers.arxiv_2606_22031.radialProfile`, `Papers.arxiv_2606_22031.radialInv`,
  `Papers.arxiv_2606_22031.momentumField`, `Papers.arxiv_2606_22031.momentumInv`,
  `Papers.arxiv_2606_22031.IsQuasilinearProfile.momentumHomeomorph`:
  conjugate momentum map and its explicit inverse homeomorphism.
* `Papers.arxiv_2606_22031.energyDensity`, `Papers.arxiv_2606_22031.energy`:
  scalar energy density and energy.

## Source correspondence

* `\label{S}`, `(\phi_1)`, `(\phi_2)`, `\label{eq:convexity}`: Section 2.1.
* `\label{NewEq.}`, `\label{eq:domination}`: Sections 2.2 and 3.2.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2606_22031

/-! ### Section 2.1: Structural profile `(φ₁)–(φ₂)` and $N$-function estimates -/

section QuasilinearProfile

/-- Structural hypotheses `(φ₁)–(φ₂)` on `ϕ : ℝ → ℝ` with Simonenko indices `1 < ℓ ≤ m`. -/
def IsQuasilinearProfile (ϕ : ℝ → ℝ) (ℓ m : ℝ) : Prop :=
  ContDiffOn ℝ 1 ϕ (Ioi 0) ∧ (∀ s > 0, 0 < ϕ s) ∧ (∀ s > 0, 0 < deriv (fun r ↦ ϕ r * r) s) ∧
    1 < ℓ ∧ ℓ ≤ m ∧ ∀ s > 0, ℓ - 1 ≤ deriv (fun r ↦ ϕ r * r) s / ϕ s ∧
      deriv (fun r ↦ ϕ r * r) s / ϕ s ≤ m - 1

@[simp, grind =]
theorem isQuasilinearProfile_iff {ϕ : ℝ → ℝ} {ℓ m : ℝ} :
    IsQuasilinearProfile ϕ ℓ m ↔
      ContDiffOn ℝ 1 ϕ (Ioi 0) ∧ (∀ s > 0, 0 < ϕ s) ∧ (∀ s > 0, 0 < deriv (fun r ↦ ϕ r * r) s) ∧
        1 < ℓ ∧ ℓ ≤ m ∧ ∀ s > 0, ℓ - 1 ≤ deriv (fun r ↦ ϕ r * r) s / ϕ s ∧
          deriv (fun r ↦ ϕ r * r) s / ϕ s ≤ m - 1 := Iff.rfl

/-- Constructor deducing `(φ₁)` from `1 < ℓ`, `0 < ϕ s`, and the lower `(φ₂)` bound. -/
theorem IsQuasilinearProfile.mk_of_bounds {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hcd : ContDiffOn ℝ 1 ϕ (Ioi 0)) (hpos : ∀ s > 0, 0 < ϕ s) (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hb : ∀ s > 0, ℓ - 1 ≤ deriv (fun r ↦ ϕ r * r) s / ϕ s ∧
      deriv (fun r ↦ ϕ r * r) s / ϕ s ≤ m - 1) : IsQuasilinearProfile ϕ ℓ m :=
  ⟨hcd, hpos, fun s hs ↦ (mul_pos (sub_pos.2 hℓ) (hpos s hs)).trans_le
    ((le_div_iff₀ (hpos s hs)).1 (hb s hs).1), hℓ, hℓm, hb⟩

namespace IsQuasilinearProfile

variable {ϕ : ℝ → ℝ} {ℓ m : ℝ}

theorem contDiffOn (h : IsQuasilinearProfile ϕ ℓ m) : ContDiffOn ℝ 1 ϕ (Ioi 0) := h.1
theorem pos (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 < s) : 0 < ϕ s := h.2.1 s hs
theorem deriv_mul_pos (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 < s) :
    0 < deriv (fun r ↦ ϕ r * r) s := h.2.2.1 s hs
theorem one_lt_left (h : IsQuasilinearProfile ϕ ℓ m) : 1 < ℓ := h.2.2.2.1
theorem le (h : IsQuasilinearProfile ϕ ℓ m) : ℓ ≤ m := h.2.2.2.2.1
theorem one_lt_right (h : IsQuasilinearProfile ϕ ℓ m) : 1 < m := h.one_lt_left.trans_le h.le
theorem left_pos (h : IsQuasilinearProfile ϕ ℓ m) : 0 < ℓ := zero_lt_one.trans h.one_lt_left
theorem right_pos (h : IsQuasilinearProfile ϕ ℓ m) : 0 < m := zero_lt_one.trans h.one_lt_right
theorem bounds (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 < s) :
    ℓ - 1 ≤ deriv (fun r ↦ ϕ r * r) s / ϕ s ∧ deriv (fun r ↦ ϕ r * r) s / ϕ s ≤ m - 1 :=
  h.2.2.2.2.2 s hs
theorem mul_bounds (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 < s) :
    (ℓ - 1) * ϕ s ≤ deriv (fun r ↦ ϕ r * r) s ∧ deriv (fun r ↦ ϕ r * r) s ≤ (m - 1) * ϕ s :=
  ⟨(le_div_iff₀ (h.pos hs)).1 (h.bounds hs).1, (div_le_iff₀ (h.pos hs)).1 (h.bounds hs).2⟩
theorem contDiffAt (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ 1 ϕ s :=
  h.contDiffOn.contDiffAt (Ioi_mem_nhds hs)
theorem differentiableAt (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ ϕ s := (h.contDiffAt hs).differentiableAt one_ne_zero
theorem continuousOn (h : IsQuasilinearProfile ϕ ℓ m) : ContinuousOn ϕ (Ioi 0) :=
  h.contDiffOn.continuousOn
theorem continuousOn_deriv (h : IsQuasilinearProfile ϕ ℓ m) : ContinuousOn (deriv ϕ) (Ioi 0) :=
  h.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
theorem hasDerivAt_mul_self (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ ϕ r * r) (deriv ϕ s * s + ϕ s) s := by
  convert (h.differentiableAt hs).hasDerivAt.mul (hasDerivAt_id s) using 1
  · rfl
  · simp
theorem deriv_mul_self_eq (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 < s) :
    deriv (fun r ↦ ϕ r * r) s = deriv ϕ s * s + ϕ s := (h.hasDerivAt_mul_self hs).deriv
theorem hasDerivAt_mul_self' (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ ϕ r * r) (deriv (fun r ↦ ϕ r * r) s) s :=
  (h.deriv_mul_self_eq hs).symm ▸ h.hasDerivAt_mul_self hs
theorem strictMonoOn_mul_self (h : IsQuasilinearProfile ϕ ℓ m) :
    StrictMonoOn (fun s ↦ ϕ s * s) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (h.continuousOn.mul continuousOn_id) ?_
  rw [interior_Ioi]; exact fun _ hs ↦ h.deriv_mul_pos hs

private lemma monotoneOn_mul_self_rpow_neg_left (h : IsQuasilinearProfile ϕ ℓ m) :
    MonotoneOn (fun r ↦ ϕ r * r * r ^ (-(ℓ - 1))) (Ioi 0) := by
  have hd : ∀ s > 0, HasDerivAt (fun r ↦ ϕ r * r * r ^ (-(ℓ - 1)))
      (s ^ (-(ℓ - 1)) * (deriv (fun r ↦ ϕ r * r) s - (ℓ - 1) * ϕ s)) s := fun s hs ↦ by
    refine ((h.hasDerivAt_mul_self' hs).mul
      (Real.hasDerivAt_rpow_const (p := -(ℓ - 1)) (Or.inl hs.ne'))).congr_deriv ?_
    have hrpow : s * s ^ (-(ℓ - 1) - 1) = s ^ (-(ℓ - 1)) := by
      nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add hs]; ring_nf
    calc deriv (fun r ↦ ϕ r * r) s * s ^ (-(ℓ - 1)) + ϕ s * s * (-(ℓ - 1) * s ^ (-(ℓ - 1) - 1))
        = deriv (fun r ↦ ϕ r * r) s * s ^ (-(ℓ - 1)) -
            (ℓ - 1) * ϕ s * (s * s ^ (-(ℓ - 1) - 1)) := by ring
      _ = s ^ (-(ℓ - 1)) * (deriv (fun r ↦ ϕ r * r) s - (ℓ - 1) * ϕ s) := by rw [hrpow]; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun s hs ↦ (hd s hs).differentiableAt.continuousAt.continuousWithinAt)
    (by rw [interior_Ioi]; exact fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ioi]; intro s hs; rw [(hd s hs).deriv]
  exact mul_nonneg (Real.rpow_pos_of_pos hs _).le (sub_nonneg.2 (h.mul_bounds hs).1)

theorem mul_self_le_mul_rpow_of_le_one (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) : ϕ s * s ≤ ϕ 1 * s ^ (ℓ - 1) := by
  have hle := h.monotoneOn_mul_self_rpow_neg_left hs0 zero_lt_one hs1
  simp only [mul_one, Real.one_rpow] at hle
  have hm := mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hs0 (ℓ - 1)).le
  rwa [mul_assoc (ϕ s * s), ← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero, mul_one] at hm

theorem mul_rpow_le_mul_self_of_one_le (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs1 : 1 ≤ s) :
    ϕ 1 * s ^ (ℓ - 1) ≤ ϕ s * s := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hle := h.monotoneOn_mul_self_rpow_neg_left zero_lt_one hs0 hs1
  simp only [mul_one, Real.one_rpow] at hle
  have hm := mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hs0 (ℓ - 1)).le
  rwa [mul_assoc (ϕ s * s), ← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero, mul_one] at hm

theorem tendsto_mul_self_nhdsWithin_zero (h : IsQuasilinearProfile ϕ ℓ m) :
    Tendsto (fun s ↦ ϕ s * s) (𝓝[>] 0) (𝓝 0) := by
  have hℓ1 : 0 < ℓ - 1 := sub_pos.2 h.one_lt_left
  have hup : Tendsto (fun s : ℝ ↦ ϕ 1 * s ^ (ℓ - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hℓ1.ne'] using
      ((Real.continuousAt_rpow_const 0 (ℓ - 1) (Or.inr hℓ1.le)).tendsto.const_mul
        (ϕ 1)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (eventually_nhdsWithin_of_forall fun _ hs ↦ mul_nonneg (h.pos hs).le hs.le) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  exact h.mul_self_le_mul_rpow_of_le_one hs.1 hs.2.le

theorem tendsto_mul_self_atTop (h : IsQuasilinearProfile ϕ ℓ m) :
    Tendsto (fun s ↦ ϕ s * s) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_rpow_atTop (sub_pos.2 h.one_lt_left)).const_mul_atTop (h.pos zero_lt_one))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  exact h.mul_rpow_le_mul_self_of_one_le hs

/-- Every quasilinear profile `(φ₁)–(φ₂)` is an $N$-function density (`IsNFunctionDensity ϕ`). -/
theorem isNFunctionDensity (h : IsQuasilinearProfile ϕ ℓ m) : IsNFunctionDensity ϕ := by
  refine isNFunctionDensity_iff.2 ⟨h.continuousOn, fun _ ht ↦ h.pos ht, ?_, ?_, ?_⟩
  · intro a ha b hb hab; simpa only [mul_comm] using h.strictMonoOn_mul_self.monotoneOn ha hb hab
  · simpa only [mul_comm] using h.tendsto_mul_self_nhdsWithin_zero
  · simpa only [mul_comm] using h.tendsto_mul_self_atTop

/-- The primitive `Φ(s) = ∫ r in 0..|s|, r * ϕ r` (`nFunctionOfDensity ϕ`) is an $N$-function. -/
theorem isNFunction (h : IsQuasilinearProfile ϕ ℓ m) : IsNFunction (nFunctionOfDensity ϕ) :=
  h.isNFunctionDensity.isNFunction

private lemma simonenko_aux_continuousOn (h : IsQuasilinearProfile ϕ ℓ m) (p : ℝ) :
    ContinuousOn (fun s ↦ ϕ s * s ^ 2 - p * nFunctionOfDensity ϕ s) (Ici 0) := by
  refine ContinuousOn.sub ?_ (continuous_const.mul h.isNFunction.continuous).continuousOn
  intro x hx; rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [ContinuousWithinAt, show Ici (0 : ℝ) = insert 0 (Ioi 0) by
        ext y; simp [le_iff_eq_or_lt, eq_comm], nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds _ 0, ?_⟩; rw [show ϕ 0 * 0 ^ 2 = 0 by ring]
    have ht := h.tendsto_mul_self_nhdsWithin_zero.mul
      ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)
    simp only [id_eq, mul_zero] at ht; exact ht.congr fun s ↦ by ring
  · exact ((h.continuousOn.continuousAt (Ioi_mem_nhds hx_pos)).mul
      (continuous_pow 2).continuousAt).continuousWithinAt

private lemma simonenko_aux_hasDerivAt (h : IsQuasilinearProfile ϕ ℓ m) (p : ℝ) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt (fun r ↦ ϕ r * r ^ 2 - p * nFunctionOfDensity ϕ r)
      (s * (deriv (fun r ↦ ϕ r * r) s - (p - 1) * ϕ s)) s := by
  have hd1 : HasDerivAt (fun r ↦ ϕ r * r ^ 2)
      (deriv (fun r ↦ ϕ r * r) s * s + ϕ s * s) s := by
    convert (h.hasDerivAt_mul_self' hs).mul (hasDerivAt_id s) using 1
    · ext r; dsimp; ring
    · dsimp; ring
  convert hd1.sub ((h.isNFunctionDensity.hasDerivAt hs).const_mul p) using 1; ring

/-- Two-sided Simonenko growth: `ℓ * Φ t ≤ ϕ t * t ^ 2 ≤ m * Φ t`. -/
theorem hasSimonenkoBounds (h : IsQuasilinearProfile ϕ ℓ m) :
    HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) ℓ m := by
  rw [hasSimonenkoBounds_iff]
  have hdiff : ∀ p : ℝ, DifferentiableOn ℝ
      (fun r ↦ ϕ r * r ^ 2 - p * nFunctionOfDensity ϕ r) (interior (Ici 0)) := fun p ↦ by
    rw [interior_Ici]
    exact fun _ hs ↦ (h.simonenko_aux_hasDerivAt p hs).differentiableAt.differentiableWithinAt
  have hmon : MonotoneOn (fun r ↦ ϕ r * r ^ 2 - ℓ * nFunctionOfDensity ϕ r) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (h.simonenko_aux_continuousOn ℓ) (hdiff ℓ) ?_
    rw [interior_Ici]; intro s hs; rw [(h.simonenko_aux_hasDerivAt ℓ hs).deriv]
    exact mul_nonneg hs.le (sub_nonneg.2 (h.mul_bounds hs).1)
  have hant : AntitoneOn (fun r ↦ ϕ r * r ^ 2 - m * nFunctionOfDensity ϕ r) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (h.simonenko_aux_continuousOn m) (hdiff m) ?_
    rw [interior_Ici]; intro s hs; rw [(h.simonenko_aux_hasDerivAt m hs).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.2 (h.mul_bounds hs).2)
  intro t ht; have hlo := hmon le_rfl ht.le ht.le; have hhi := hant le_rfl ht.le ht.le
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    nFunctionOfDensity_zero, sub_zero] at hlo hhi
  exact ⟨sub_nonneg.1 hlo, sub_nonpos.1 hhi⟩

theorem nFunctionOfDensity_mul_bounds (h : IsQuasilinearProfile ϕ ℓ m) (s : ℝ) :
    ℓ * nFunctionOfDensity ϕ s ≤ ϕ |s| * s ^ 2 ∧ ϕ |s| * s ^ 2 ≤ m * nFunctionOfDensity ϕ s := by
  by_cases hs : s = 0; · simp [hs]
  simpa [sq_abs] using hasSimonenkoBounds_iff.1 h.hasSimonenkoBounds |s| (abs_pos.2 hs)

theorem nFunctionOfDensity_div_bounds (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 < s) :
    ℓ ≤ ϕ s * s ^ 2 / nFunctionOfDensity ϕ s ∧ ϕ s * s ^ 2 / nFunctionOfDensity ϕ s ≤ m := by
  have hΦ : 0 < nFunctionOfDensity ϕ s := h.isNFunction.pos_of_ne_zero hs.ne'
  obtain ⟨hlo, hhi⟩ := hasSimonenkoBounds_iff.1 h.hasSimonenkoBounds s hs
  exact ⟨(le_div_iff₀ hΦ).2 hlo, (div_le_iff₀ hΦ).2 hhi⟩

/-- Fukagai–Narukawa scaling bounds. -/
theorem hasScalingBounds (h : IsQuasilinearProfile ϕ ℓ m) :
    HasScalingBounds (nFunctionOfDensity ϕ) ℓ m :=
  h.isNFunctionDensity.hasScalingBounds h.left_pos h.le h.hasSimonenkoBounds

theorem nFunctionOfDensity_mul_scaling_abs (h : IsQuasilinearProfile ϕ ℓ m) (s t : ℝ) :
    simonenkoLower ℓ m |t| * nFunctionOfDensity ϕ s ≤ nFunctionOfDensity ϕ (s * t) ∧
      nFunctionOfDensity ϕ (s * t) ≤ simonenkoUpper ℓ m |t| * nFunctionOfDensity ϕ s := by
  have hsc := hasScalingBounds_iff.1 h.hasScalingBounds |s| (abs_nonneg s) |t| (abs_nonneg t)
  rwa [← abs_mul, nFunctionOfDensity_abs, nFunctionOfDensity_abs] at hsc

theorem nFunctionOfDensity_mul_le_of_abs_le_one (h : IsQuasilinearProfile ϕ ℓ m) {t : ℝ}
    (ht : |t| ≤ 1) (s : ℝ) :
    nFunctionOfDensity ϕ (t * s) ≤ |t| ^ ℓ * nFunctionOfDensity ϕ s ∧
      nFunctionOfDensity ϕ (t * s) ≤ nFunctionOfDensity ϕ s := by
  have h1 := (h.nFunctionOfDensity_mul_scaling_abs s t).2
  rw [mul_comm s t, simonenkoUpper_of_le_one h.left_pos h.le (abs_nonneg t) ht] at h1
  exact ⟨h1, h1.trans (mul_le_of_le_one_left (h.isNFunction.nonneg s)
    (Real.rpow_le_one (abs_nonneg t) ht h.left_pos.le))⟩

theorem satisfiesDelta2 (h : IsQuasilinearProfile ϕ ℓ m) :
    SatisfiesDelta2 (toYoungFunction (nFunctionOfDensity ϕ)) :=
  h.hasScalingBounds.satisfiesDelta2 h.isNFunction h.le

theorem nFunctionOfDensity_two_mul_le (h : IsQuasilinearProfile ϕ ℓ m) (s : ℝ) :
    nFunctionOfDensity ϕ (2 * s) ≤ 2 ^ m * nFunctionOfDensity ϕ s := by
  have h1 := (h.nFunctionOfDensity_mul_scaling_abs s 2).2
  rwa [abs_of_pos zero_lt_two, simonenkoUpper_of_one_le h.le one_le_two, mul_comm s 2] at h1

theorem mul_self_le_mul_nFunctionOfDensity_add (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ}
    (hs : 0 ≤ s) : ϕ s * s ≤ m * nFunctionOfDensity ϕ s + ϕ 1 := by
  have hΦ_nn : 0 ≤ m * nFunctionOfDensity ϕ s :=
    mul_nonneg h.right_pos.le (h.isNFunction.nonneg s)
  have hϕ1 : 0 < ϕ 1 := h.pos zero_lt_one
  rcases eq_or_lt_of_le hs with rfl | hs_pos; · simp [hϕ1.le]
  rcases le_or_gt s 1 with hs1 | hs1
  · linarith [h.strictMonoOn_mul_self.monotoneOn hs_pos zero_lt_one hs1]
  · have hsq : ϕ s * s ≤ ϕ s * s ^ 2 := by
      simpa [sq, mul_assoc] using
        mul_le_mul_of_nonneg_left hs1.le (mul_pos (h.pos hs_pos) hs_pos).le
    linarith [(hasSimonenkoBounds_iff.1 h.hasSimonenkoBounds s hs_pos).2]

/-- Existential linear-plus-modular bound. -/
theorem exists_pos_mul_self_le (h : IsQuasilinearProfile ϕ ℓ m) :
    ∃ C₀ > 0, (∀ s ≥ 0, ϕ s * s ≤ m * nFunctionOfDensity ϕ s + C₀) ∧
      (∀ s ≥ 0, ϕ |s| * s ≤ m * nFunctionOfDensity ϕ s + C₀) :=
  ⟨ϕ 1, h.pos zero_lt_one, fun _ hs ↦ h.mul_self_le_mul_nFunctionOfDensity_add hs,
    fun s hs ↦ by rw [abs_of_nonneg hs]; exact h.mul_self_le_mul_nFunctionOfDensity_add hs⟩

/-- Convexity-doubling inequality `Φ ‖a • x + b • y‖ ≤ 2 ^ (m - 1) * (Φ ‖x‖ + Φ ‖y‖)`. -/
theorem nFunctionOfDensity_norm_smul_add_smul_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsQuasilinearProfile ϕ ℓ m) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : E) :
    nFunctionOfDensity ϕ ‖a • x + b • y‖ ≤
      2 ^ (m - 1) * (nFunctionOfDensity ϕ ‖x‖ + nFunctionOfDensity ϕ ‖y‖) := by
  have htri : ‖a • x + b • y‖ ≤ ‖x‖ + ‖y‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg x),
        mul_le_mul_of_nonneg_right hb (norm_nonneg y)])
  have hmon := h.isNFunction.strictMonoOn_Ici.monotoneOn (norm_nonneg _)
    (add_nonneg (norm_nonneg x) (norm_nonneg y)) htri
  have hconv := h.isNFunction.convexOn.2 (mem_univ (2 * ‖x‖)) (mem_univ (2 * ‖y‖))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * (2 * ‖x‖) + 1 / 2 * (2 * ‖y‖) = ‖x‖ + ‖y‖ by ring] at hconv
  have hpow : (1 / 2 : ℝ) * 2 ^ m = 2 ^ (m - 1) := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]; ring_nf
  linarith [h.nFunctionOfDensity_two_mul_le ‖x‖, h.nFunctionOfDensity_two_mul_le ‖y‖,
    show 1 / 2 * (2 ^ m * nFunctionOfDensity ϕ ‖x‖) +
        1 / 2 * (2 ^ m * nFunctionOfDensity ϕ ‖y‖) =
      2 ^ (m - 1) * (nFunctionOfDensity ϕ ‖x‖ + nFunctionOfDensity ϕ ‖y‖) by
      rw [← hpow]; ring]

theorem exists_pos_abs_le_nFunctionOfDensity_add (h : IsQuasilinearProfile ϕ ℓ m) :
    ∃ C > 0, ∀ s : ℝ, |s| ≤ nFunctionOfDensity ϕ s + C :=
  ⟨nComplement (nFunctionOfDensity ϕ) 1, h.isNFunction.nComplement.pos_of_ne_zero one_ne_zero,
    fun s ↦ by simpa using abs_mul_le_add_nComplement h.isNFunction s 1⟩

end IsQuasilinearProfile

end QuasilinearProfile

/-! ### Section 2.2: Radial profile, momentum field, energy density, and trajectory energy -/

section MomentumAndEnergy

/-- Scalar radial momentum profile `a(r) = ϕ(r) r` for `r > 0`, extended by `0` on `(-∞, 0]`. -/
def radialProfile (ϕ : ℝ → ℝ) (r : ℝ) : ℝ := if r ≤ 0 then 0 else ϕ r * r
theorem radialProfile_def (ϕ : ℝ → ℝ) (r : ℝ) :
    radialProfile ϕ r = if r ≤ 0 then 0 else ϕ r * r := rfl
theorem radialProfile_of_nonpos (ϕ : ℝ → ℝ) {r : ℝ} (hr : r ≤ 0) : radialProfile ϕ r = 0 :=
  ite_eq_left_iff.2 fun h ↦ absurd hr h
@[simp, grind =]
theorem radialProfile_zero (ϕ : ℝ → ℝ) : radialProfile ϕ 0 = 0 := radialProfile_of_nonpos ϕ le_rfl
theorem radialProfile_of_pos (ϕ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) : radialProfile ϕ r = ϕ r * r :=
  ite_eq_right_iff.2 fun h ↦ absurd hr (not_lt.2 h)
theorem radialProfile_of_nonneg (ϕ : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) : radialProfile ϕ r = ϕ r * r :=
  (eq_or_lt_of_le hr).elim (fun h ↦ by simp [← h]) (radialProfile_of_pos ϕ)

/-- Explicit inverse of `radialProfile ϕ` on `[0, ∞)`, extended by `0` on `(-∞, 0]`. -/
def radialInv (ϕ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then sSup {r : ℝ | 0 ≤ r ∧ radialProfile ϕ r ≤ s} else 0
theorem radialInv_def (ϕ : ℝ → ℝ) (s : ℝ) :
    radialInv ϕ s = if 0 < s then sSup {r : ℝ | 0 ≤ r ∧ radialProfile ϕ r ≤ s} else 0 := rfl
theorem radialInv_of_nonpos (ϕ : ℝ → ℝ) {s : ℝ} (hs : s ≤ 0) : radialInv ϕ s = 0 :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 hs)
@[simp, grind =]
theorem radialInv_zero (ϕ : ℝ → ℝ) : radialInv ϕ 0 = 0 := radialInv_of_nonpos ϕ le_rfl

namespace IsQuasilinearProfile

variable {ϕ : ℝ → ℝ} {ℓ m : ℝ}

theorem radialProfile_nonneg (h : IsQuasilinearProfile ϕ ℓ m) (r : ℝ) : 0 ≤ radialProfile ϕ r := by
  rw [radialProfile_def]; split_ifs with hr; · exact le_rfl
  exact mul_nonneg (h.pos (not_le.1 hr)).le (not_le.1 hr).le
theorem radialProfile_pos (h : IsQuasilinearProfile ϕ ℓ m) {r : ℝ} (hr : 0 < r) :
    0 < radialProfile ϕ r := by rw [radialProfile_of_pos ϕ hr]; exact mul_pos (h.pos hr) hr
theorem strictMonoOn_radialProfile (h : IsQuasilinearProfile ϕ ℓ m) :
    StrictMonoOn (radialProfile ϕ) (Ici 0) := fun a ha b _ hab ↦ by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simpa using h.radialProfile_pos hb_pos
  rw [radialProfile_of_pos ϕ ha_pos, radialProfile_of_pos ϕ hb_pos]
  exact h.strictMonoOn_mul_self ha_pos hb_pos hab

@[fun_prop]
theorem continuous_radialProfile (h : IsQuasilinearProfile ϕ ℓ m) :
    Continuous (radialProfile ϕ) := by
  rw [← continuousOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ici 0 by ext x; simp]
  refine ContinuousOn.union_of_isClosed
    (continuousOn_const.congr fun _ hx ↦ radialProfile_of_nonpos ϕ hx) ?_ isClosed_Iic isClosed_Ici
  intro x hx; rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [ContinuousWithinAt,
      show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext y; simp [le_iff_eq_or_lt, eq_comm],
      nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds _ 0, ?_⟩; rw [radialProfile_zero]
    exact h.tendsto_mul_self_nhdsWithin_zero.congr'
      (eventually_nhdsWithin_of_forall fun _ hr ↦ (radialProfile_of_pos ϕ hr).symm)
  · exact (((h.continuousOn.continuousAt (Ioi_mem_nhds hx_pos)).mul continuousAt_id).congr
      (Eventually.mono (Ioi_mem_nhds hx_pos) fun _ hr ↦
        (radialProfile_of_pos ϕ hr).symm)).continuousWithinAt

theorem surjOn_radialProfile_Ici (h : IsQuasilinearProfile ϕ ℓ m) :
    SurjOn (radialProfile ϕ) (Ici 0) (Ici 0) := by
  have ht : Tendsto (radialProfile ϕ) atTop atTop := h.tendsto_mul_self_atTop.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ (radialProfile_of_pos ϕ hr).symm)
  have hs := intermediate_value_Ici (a := (0 : ℝ)) h.continuous_radialProfile.continuousOn ht
  rwa [radialProfile_zero] at hs

private lemma bddAbove_radialProfile_sublevel (h : IsQuasilinearProfile ϕ ℓ m) (s : ℝ) :
    BddAbove {r : ℝ | 0 ≤ r ∧ radialProfile ϕ r ≤ s} := by
  have ht : Tendsto (radialProfile ϕ) atTop atTop := h.tendsto_mul_self_atTop.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ (radialProfile_of_pos ϕ hr).symm)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Filter.tendsto_atTop.1 ht (s + 1))
  refine ⟨max M 0, fun r hr ↦ ?_⟩; by_contra hgt; push Not at hgt
  linarith [hM r (le_trans (le_max_left M 0) hgt.le), hr.2]

theorem radialInv_nonneg (h : IsQuasilinearProfile ϕ ℓ m) (s : ℝ) : 0 ≤ radialInv ϕ s := by
  rw [radialInv_def]; split_ifs with hs
  · exact le_csSup (h.bddAbove_radialProfile_sublevel s) ⟨le_rfl, by simp [hs.le]⟩
  · exact le_rfl

theorem radialProfile_radialInv (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 ≤ s) :
    radialProfile ϕ (radialInv ϕ s) = s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos; · simp
  obtain ⟨r₀, hr₀, hprof⟩ := h.surjOn_radialProfile_Ici hs
  suffices radialInv ϕ s = r₀ by rw [this, hprof]
  rw [radialInv_def, ite_eq_left_iff.2 fun hn ↦ (hn hs_pos).elim]
  refine le_antisymm (csSup_le ⟨r₀, hr₀, hprof.le⟩ fun r hr ↦ ?_)
    (le_csSup (h.bddAbove_radialProfile_sublevel s) ⟨hr₀, hprof.le⟩)
  by_contra hgt; push Not at hgt
  linarith [h.strictMonoOn_radialProfile hr₀ hr.1 hgt, hr.2]

theorem radialInv_radialProfile (h : IsQuasilinearProfile ϕ ℓ m) {r : ℝ} (hr : 0 ≤ r) :
    radialInv ϕ (radialProfile ϕ r) = r :=
  h.strictMonoOn_radialProfile.injOn (h.radialInv_nonneg _) hr
    (h.radialProfile_radialInv (h.radialProfile_nonneg r))
theorem radialInv_mul_self (h : IsQuasilinearProfile ϕ ℓ m) {r : ℝ} (hr : 0 ≤ r) :
    radialInv ϕ (ϕ r * r) = r := by
  rw [← radialProfile_of_nonneg ϕ hr]; exact h.radialInv_radialProfile hr
theorem radialInv_pos (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 < s) :
    0 < radialInv ϕ s :=
  lt_of_le_of_ne (h.radialInv_nonneg s) fun heq ↦ by
    have h1 := h.radialProfile_radialInv hs.le; rw [← heq, radialProfile_zero] at h1; linarith
theorem mul_self_radialInv (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 ≤ s) :
    ϕ (radialInv ϕ s) * radialInv ϕ s = s := by
  rw [← radialProfile_of_nonneg ϕ (h.radialInv_nonneg s), h.radialProfile_radialInv hs]

@[fun_prop]
theorem continuous_radialInv (h : IsQuasilinearProfile ϕ ℓ m) : Continuous (radialInv ϕ) := by
  let e : Ici (0 : ℝ) ≃o Ici (0 : ℝ) := StrictMono.orderIsoOfSurjective
    (fun x : Ici (0 : ℝ) ↦ ⟨radialProfile ϕ x.1, h.radialProfile_nonneg x.1⟩)
    (fun a b hab ↦ h.strictMonoOn_radialProfile a.2 b.2 hab)
    (fun y ↦ ⟨⟨radialInv ϕ y.1, h.radialInv_nonneg y.1⟩,
      Subtype.ext (h.radialProfile_radialInv y.2)⟩)
  have heq : radialInv ϕ = fun s ↦ (e.symm ⟨max s 0, le_max_right s 0⟩).1 := funext fun s ↦ by
    rcases le_or_gt s 0 with hs | hs
    · have h0 : e ⟨0, le_rfl⟩ = ⟨max s 0, le_max_right s 0⟩ :=
        Subtype.ext (by change radialProfile ϕ 0 = max s 0; simp [max_eq_right hs])
      rw [radialInv_of_nonpos ϕ hs]; exact congrArg Subtype.val (e.eq_symm_apply.2 h0)
    · have hs' : e ⟨radialInv ϕ s, h.radialInv_nonneg s⟩ = ⟨max s 0, le_max_right s 0⟩ :=
        Subtype.ext (by
          change radialProfile ϕ (radialInv ϕ s) = max s 0
          rw [h.radialProfile_radialInv hs.le, max_eq_left hs.le])
      exact congrArg Subtype.val (e.eq_symm_apply.2 hs')
  rw [heq]
  exact continuous_subtype_val.comp (e.symm.continuous.comp
    ((continuous_id.max continuous_const).subtype_mk fun s ↦ le_max_right s 0))

end IsQuasilinearProfile

section VectorMomentum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conjugate momentum vector field `g(x) = ϕ ‖x‖ • x` (vanishing at `0` by `smul_zero`). -/
def momentumField (ϕ : ℝ → ℝ) (x : E) : E := ϕ ‖x‖ • x
theorem momentumField_def (ϕ : ℝ → ℝ) (x : E) : momentumField ϕ x = ϕ ‖x‖ • x := rfl
@[simp, grind =]
theorem momentumField_zero (ϕ : ℝ → ℝ) : momentumField ϕ (0 : E) = 0 := by simp [momentumField_def]
@[simp, grind =]
theorem momentumField_neg (ϕ : ℝ → ℝ) (x : E) : momentumField ϕ (-x) = -momentumField ϕ x := by
  simp [momentumField_def]
theorem norm_momentumField_eq_abs (ϕ : ℝ → ℝ) (x : E) : ‖momentumField ϕ x‖ = |ϕ ‖x‖| * ‖x‖ := by
  rw [momentumField_def, norm_smul, Real.norm_eq_abs]

/-- Explicit radial inverse map `g⁻¹(y) = (radialInv ϕ ‖y‖ / ‖y‖) • y` (vanishing at `0`). -/
def momentumInv (ϕ : ℝ → ℝ) (y : E) : E := (radialInv ϕ ‖y‖ / ‖y‖) • y
theorem momentumInv_def (ϕ : ℝ → ℝ) (y : E) :
    momentumInv ϕ y = (radialInv ϕ ‖y‖ / ‖y‖) • y := rfl
@[simp, grind =]
theorem momentumInv_zero (ϕ : ℝ → ℝ) : momentumInv ϕ (0 : E) = 0 := by simp [momentumInv_def]
@[simp, grind =]
theorem momentumInv_neg (ϕ : ℝ → ℝ) (y : E) : momentumInv ϕ (-y) = -momentumInv ϕ y := by
  simp [momentumInv_def]

end VectorMomentum

theorem inner_self_momentumField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ϕ : ℝ → ℝ) (x : E) : ⟪momentumField ϕ x, x⟫_ℝ = ϕ ‖x‖ * ‖x‖ ^ 2 := by
  rw [momentumField_def, real_inner_smul_left, real_inner_self_eq_norm_sq]

namespace IsQuasilinearProfile

variable {ϕ : ℝ → ℝ} {ℓ m : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_momentumField_eq_radialProfile (h : IsQuasilinearProfile ϕ ℓ m) (x : E) :
    ‖momentumField ϕ x‖ = radialProfile ϕ ‖x‖ := by
  by_cases hx : x = 0; · simp [hx]
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_momentumField_eq_abs, abs_of_pos (h.pos hpos), radialProfile_of_pos ϕ hpos]
theorem norm_momentumField (h : IsQuasilinearProfile ϕ ℓ m) (x : E) :
    ‖momentumField ϕ x‖ = ϕ ‖x‖ * ‖x‖ := by
  rw [h.norm_momentumField_eq_radialProfile, radialProfile_of_nonneg ϕ (norm_nonneg x)]
theorem momentumField_eq_zero_iff (h : IsQuasilinearProfile ϕ ℓ m) {x : E} :
    momentumField ϕ x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ by_contra fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  have hnorm : ‖momentumField ϕ x‖ = 0 := by simp [h0]
  rw [h.norm_momentumField_eq_radialProfile] at hnorm
  exact (h.radialProfile_pos (norm_pos_iff.2 hx)).ne' hnorm
theorem norm_momentumField_le (h : IsQuasilinearProfile ϕ ℓ m) (x : E) :
    ‖momentumField ϕ x‖ ≤ m * nFunctionOfDensity ϕ ‖x‖ + ϕ 1 := by
  rw [h.norm_momentumField]; exact h.mul_self_le_mul_nFunctionOfDensity_add (norm_nonneg x)

@[fun_prop]
theorem continuous_momentumField (h : IsQuasilinearProfile ϕ ℓ m) :
    Continuous (momentumField ϕ : E → E) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx; rw [ContinuousAt, momentumField_zero, tendsto_zero_iff_norm_tendsto_zero]
    have ht := (h.continuous_radialProfile.comp continuous_norm).tendsto (0 : E)
    simp only [Function.comp_apply, norm_zero, radialProfile_zero] at ht
    exact ht.congr fun z ↦ (h.norm_momentumField_eq_radialProfile z).symm
  · exact ((h.continuousOn.continuousAt (Ioi_mem_nhds (norm_pos_iff.2 hx))).comp
      continuous_norm.continuousAt).smul continuousAt_id

theorem exists_pos_le_norm_momentumField_of_le_norm (h : IsQuasilinearProfile ϕ ℓ m)
    {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ x : E, η ≤ ‖x‖ → ε ≤ ‖momentumField ϕ x‖ :=
  ⟨radialProfile ϕ η, h.radialProfile_pos hη, fun x hx ↦ by
    rw [h.norm_momentumField_eq_radialProfile]
    exact h.strictMonoOn_radialProfile.monotoneOn hη.le (hη.le.trans hx) hx⟩

theorem norm_momentumInv (h : IsQuasilinearProfile ϕ ℓ m) (y : E) :
    ‖momentumInv ϕ y‖ = radialInv ϕ ‖y‖ := by
  by_cases hy : y = 0; · simp [hy]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [momentumInv_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (h.radialInv_nonneg ‖y‖) hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
theorem momentumInv_eq_zero_iff (h : IsQuasilinearProfile ϕ ℓ m) {y : E} :
    momentumInv ϕ y = 0 ↔ y = 0 := by
  refine ⟨fun h0 ↦ by_contra fun hy ↦ ?_, fun hy ↦ by simp [hy]⟩
  have hnorm : ‖momentumInv ϕ y‖ = 0 := by simp [h0]
  rw [h.norm_momentumInv] at hnorm
  exact (h.radialInv_pos (norm_pos_iff.2 hy)).ne' hnorm

theorem momentumInv_momentumField (h : IsQuasilinearProfile ϕ ℓ m) (x : E) :
    momentumInv ϕ (momentumField ϕ x) = x := by
  by_cases hx : x = 0; · simp [hx]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx; have hϕ_pos : 0 < ϕ ‖x‖ := h.pos hx_pos
  rw [momentumInv_def, h.norm_momentumField, h.radialInv_mul_self hx_pos.le,
    momentumField_def, smul_smul]
  have hcancel : ‖x‖ / (ϕ ‖x‖ * ‖x‖) * ϕ ‖x‖ = 1 := by field_simp [hx_pos.ne', hϕ_pos.ne']
  rw [hcancel, one_smul]

theorem momentumField_momentumInv (h : IsQuasilinearProfile ϕ ℓ m) (y : E) :
    momentumField ϕ (momentumInv ϕ y) = y := by
  by_cases hy : y = 0; · simp [hy]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [momentumField_def, h.norm_momentumInv, momentumInv_def, smul_smul,
    mul_div_assoc', h.mul_self_radialInv hy_pos.le, div_self hy_pos.ne', one_smul]

@[fun_prop]
theorem continuous_momentumInv (h : IsQuasilinearProfile ϕ ℓ m) :
    Continuous (momentumInv ϕ : E → E) := by
  rw [continuous_iff_continuousAt]; intro y
  by_cases hy : y = 0
  · subst hy; rw [ContinuousAt, momentumInv_zero, tendsto_zero_iff_norm_tendsto_zero]
    have ht := (h.continuous_radialInv.comp continuous_norm).tendsto (0 : E)
    simp only [Function.comp_apply, norm_zero, radialInv_zero] at ht
    exact ht.congr fun z ↦ (h.norm_momentumInv z).symm
  · exact (((h.continuous_radialInv.comp continuous_norm).continuousAt.div
      continuous_norm.continuousAt (norm_pos_iff.2 hy).ne').smul continuousAt_id)

/-- Global homeomorphism `E ≃ₜ E` induced by `momentumField ϕ` and `momentumInv ϕ`. -/
def momentumHomeomorph (h : IsQuasilinearProfile ϕ ℓ m) : E ≃ₜ E where
  toFun := momentumField ϕ
  invFun := momentumInv ϕ
  left_inv := h.momentumInv_momentumField
  right_inv := h.momentumField_momentumInv
  continuous_toFun := h.continuous_momentumField
  continuous_invFun := h.continuous_momentumInv

@[simp, grind =]
theorem momentumHomeomorph_apply (h : IsQuasilinearProfile ϕ ℓ m) (x : E) :
    h.momentumHomeomorph x = momentumField ϕ x := rfl
@[simp, grind =]
theorem momentumHomeomorph_symm_apply (h : IsQuasilinearProfile ϕ ℓ m) (y : E) :
    h.momentumHomeomorph.symm y = momentumInv ϕ y := rfl
theorem image_momentumField_compl_zero (h : IsQuasilinearProfile ϕ ℓ m) :
    momentumField ϕ '' ({0}ᶜ : Set E) = ({0}ᶜ : Set E) := by
  ext y; simp only [mem_image, mem_compl_iff, mem_singleton_iff]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mt h.momentumField_eq_zero_iff.1 hx,
    fun hy ↦ ⟨momentumInv ϕ y, mt h.momentumInv_eq_zero_iff.1 hy, h.momentumField_momentumInv y⟩⟩

end IsQuasilinearProfile

/-- Mechanical energy density `G(s) = ϕ |s| * s ^ 2 - Φ(s)`. -/
def energyDensity (ϕ : ℝ → ℝ) (s : ℝ) : ℝ := ϕ |s| * s ^ 2 - nFunctionOfDensity ϕ s
theorem energyDensity_def (ϕ : ℝ → ℝ) (s : ℝ) :
    energyDensity ϕ s = ϕ |s| * s ^ 2 - nFunctionOfDensity ϕ s := rfl
@[simp, grind =]
theorem energyDensity_zero (ϕ : ℝ → ℝ) : energyDensity ϕ 0 = 0 := by simp [energyDensity_def]
theorem energyDensity_of_nonneg (ϕ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    energyDensity ϕ s = ϕ s * s ^ 2 - nFunctionOfDensity ϕ s := by
  rw [energyDensity_def, abs_of_nonneg hs]
@[simp, grind =]
theorem energyDensity_neg (ϕ : ℝ → ℝ) (s : ℝ) : energyDensity ϕ (-s) = energyDensity ϕ s := by
  simp [energyDensity_def]
@[simp, grind =]
theorem energyDensity_abs (ϕ : ℝ → ℝ) (s : ℝ) : energyDensity ϕ |s| = energyDensity ϕ s := by
  simp [energyDensity_def]

/-- Mechanical energy `E_q(t) = G(‖q'(t)‖) - V(q(t))` along a trajectory `(q, q')`. -/
def energy {E : Type*} [SeminormedAddCommGroup E]
    (ϕ : ℝ → ℝ) (V : E → ℝ) (q q' : ℝ → E) (t : ℝ) : ℝ :=
  energyDensity ϕ ‖q' t‖ - V (q t)
theorem energy_def {E : Type*} [SeminormedAddCommGroup E]
    (ϕ : ℝ → ℝ) (V : E → ℝ) (q q' : ℝ → E) (t : ℝ) :
    energy ϕ V q q' t = energyDensity ϕ ‖q' t‖ - V (q t) := rfl
@[simp, grind =]
theorem energy_apply {E : Type*} [SeminormedAddCommGroup E]
    (ϕ : ℝ → ℝ) (V : E → ℝ) (q q' : ℝ → E) (t : ℝ) :
    energy ϕ V q q' t = energyDensity ϕ ‖q' t‖ - V (q t) := rfl

namespace IsQuasilinearProfile

variable {ϕ : ℝ → ℝ} {ℓ m : ℝ}

/-- Legendre–Fenchel duality identity `G(s) = Φ̃(ϕ |s| * |s|)`. -/
theorem energyDensity_eq_nComplement (h : IsQuasilinearProfile ϕ ℓ m) (s : ℝ) :
    energyDensity ϕ s = nComplement (nFunctionOfDensity ϕ) (ϕ |s| * |s|) := by
  rw [mul_comm (ϕ |s|) |s|, h.isNFunctionDensity.nComplement_mul_density_eq (abs_nonneg s),
    sq_abs, nFunctionOfDensity_abs, energyDensity_def]

theorem energyDensity_norm_eq_nComplement_norm_momentumField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsQuasilinearProfile ϕ ℓ m) (x : E) :
    energyDensity ϕ ‖x‖ = nComplement (nFunctionOfDensity ϕ) ‖momentumField ϕ x‖ := by
  rw [h.energyDensity_eq_nComplement, abs_of_nonneg (norm_nonneg x), h.norm_momentumField]

/-- Two-sided modular comparison `(ℓ - 1) * Φ s ≤ G(s) ≤ (m - 1) * Φ s`. -/
theorem energyDensity_bounds (h : IsQuasilinearProfile ϕ ℓ m) (s : ℝ) :
    (ℓ - 1) * nFunctionOfDensity ϕ s ≤ energyDensity ϕ s ∧
      energyDensity ϕ s ≤ (m - 1) * nFunctionOfDensity ϕ s := by
  obtain ⟨hlo, hhi⟩ := h.nFunctionOfDensity_mul_bounds s
  rw [energyDensity_def]; exact ⟨by linarith, by linarith⟩

theorem energyDensity_nonneg (h : IsQuasilinearProfile ϕ ℓ m) (s : ℝ) : 0 ≤ energyDensity ϕ s :=
  (mul_nonneg (sub_nonneg.2 h.one_lt_left.le) (h.isNFunction.nonneg s)).trans
    (h.energyDensity_bounds s).1
theorem energyDensity_pos_of_ne_zero (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : s ≠ 0) :
    0 < energyDensity ϕ s :=
  (mul_pos (sub_pos.2 h.one_lt_left) (h.isNFunction.pos_of_ne_zero hs)).trans_le
    (h.energyDensity_bounds s).1
theorem energyDensity_eq_zero_iff (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} :
    energyDensity ϕ s = 0 ↔ s = 0 :=
  ⟨fun h0 ↦ by_contra fun hs ↦ (h.energyDensity_pos_of_ne_zero hs).ne' h0, fun hs ↦ by simp [hs]⟩

@[fun_prop]
theorem continuous_energyDensity (h : IsQuasilinearProfile ϕ ℓ m) :
    Continuous (energyDensity ϕ) := by
  have heq : energyDensity ϕ = fun s : ℝ ↦ radialProfile ϕ |s| * |s| - nFunctionOfDensity ϕ s := by
    ext s; rw [energyDensity_def, radialProfile_of_nonneg ϕ (abs_nonneg s), mul_assoc, ← sq, sq_abs]
  rw [heq]
  exact ((h.continuous_radialProfile.comp continuous_abs).mul continuous_abs).sub
    h.isNFunction.continuous

theorem continuousOn_energy {E : Type*} [SeminormedAddCommGroup E]
    (h : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} {q q' : ℝ → E} {I : Set ℝ}
    (hV : Continuous V) (hq : ContinuousOn q I) (hq' : ContinuousOn q' I) :
    ContinuousOn (energy ϕ V q q') I :=
  ((h.continuous_energyDensity.comp continuous_norm).comp_continuousOn hq').sub
    (hV.comp_continuousOn hq)

theorem hasDerivAt_energyDensity (h : IsQuasilinearProfile ϕ ℓ m) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (energyDensity ϕ) (deriv (fun r ↦ ϕ r * r) s * s) s := by
  refine ((h.simonenko_aux_hasDerivAt 1 hs).congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [Ioi_mem_nhds hs] with r hr
  rw [energyDensity_of_nonneg ϕ hr.le, one_mul]

theorem strictMonoOn_energyDensity (h : IsQuasilinearProfile ϕ ℓ m) :
    StrictMonoOn (energyDensity ϕ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) h.continuous_energyDensity.continuousOn ?_
  rw [interior_Ici]; intro s hs; rw [(h.hasDerivAt_energyDensity hs).deriv]
  exact mul_pos (h.deriv_mul_pos hs) hs

theorem exists_pos_le_abs_of_le_energyDensity (h : IsQuasilinearProfile ϕ ℓ m) {δ : ℝ}
    (hδ : 0 < δ) : ∃ η > 0, ∀ s : ℝ, δ ≤ energyDensity ϕ s → η ≤ |s| := by
  have hm1 : 0 < m - 1 := sub_pos.2 h.one_lt_right
  have hdiv_pos : 0 < δ / (m - 1) := div_pos hδ hm1
  refine ⟨nFunctionInv (nFunctionOfDensity ϕ) (δ / (m - 1)), ?_, fun s hs ↦ ?_⟩
  · simpa using h.isNFunction.strictMonoOn_nFunctionInv le_rfl hdiv_pos.le hdiv_pos
  · have hΦ : δ / (m - 1) ≤ nFunctionOfDensity ϕ s :=
      (div_le_iff₀ hm1).2 ((hs.trans (h.energyDensity_bounds s).2).trans_eq (mul_comm _ _))
    simpa [h.isNFunction.nFunctionInv_apply] using
      h.isNFunction.strictMonoOn_nFunctionInv.monotoneOn hdiv_pos.le (h.isNFunction.nonneg s) hΦ

theorem tendsto_zero_of_energyDensity_tendsto_zero {α E : Type*} [SeminormedAddCommGroup E]
    (h : IsQuasilinearProfile ϕ ℓ m) {l : Filter α} {f : α → E}
    (ht : Tendsto (fun t ↦ energyDensity ϕ ‖f t‖) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hℓ1 : 0 < ℓ - 1 := sub_pos.2 h.one_lt_left
  have hΦ : Tendsto (fun t ↦ nFunctionOfDensity ϕ ‖f t‖) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht.const_mul (ℓ - 1)⁻¹)
      (Eventually.of_forall fun _ ↦ h.isNFunction.nonneg _)
      (Eventually.of_forall fun t ↦ (le_inv_mul_iff₀ hℓ1).2 (h.energyDensity_bounds ‖f t‖).1)
  simpa [Function.comp_def, h.isNFunction.nFunctionInv_apply, abs_of_nonneg (norm_nonneg _)] using
    (h.isNFunction.continuous_nFunctionInv.tendsto 0).comp hΦ

theorem hasDerivAt_mul_nFunctionOfDensity_div (h : IsQuasilinearProfile ϕ ℓ m) (a : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun τ : ℝ ↦ τ * nFunctionOfDensity ϕ (a / τ))
      (nFunctionOfDensity ϕ (a / s) - ϕ (|a| / s) * (a / s) ^ 2) s := by
  have hdiv : HasDerivAt (fun τ : ℝ ↦ a / τ) (-a / s ^ 2) s := by
    simpa [div_eq_mul_inv, neg_div, sq] using (hasDerivAt_inv hs.ne').const_mul a
  convert (hasDerivAt_id s).mul ((h.isNFunctionDensity.hasDerivAt_all (a / s)).comp s hdiv) using 1
  · rfl
  · dsimp; rw [abs_div, abs_of_pos hs]; field_simp [hs.ne']; ring

theorem hasDerivAt_mul_nFunctionOfDensity_div_one (h : IsQuasilinearProfile ϕ ℓ m) (a : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ τ * nFunctionOfDensity ϕ (a / τ)) (-energyDensity ϕ a) 1 := by
  simpa [energyDensity_def] using h.hasDerivAt_mul_nFunctionOfDensity_div a zero_lt_one

/-- Uniform domination of perspective difference quotients on `[1 / 2, 2]`. -/
theorem abs_div_mul_nFunctionOfDensity_div_sub_le (h : IsQuasilinearProfile ϕ ℓ m) (a : ℝ)
    {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 2) :
    |(s * nFunctionOfDensity ϕ (a / s) - nFunctionOfDensity ϕ a) / (s - 1)| ≤
      (1 + m) * 2 ^ m * nFunctionOfDensity ϕ a := by
  have h1m : (0 : ℝ) ≤ 1 + m := by linarith [h.right_pos]
  have hC_nn : 0 ≤ (1 + m) * 2 ^ m * nFunctionOfDensity ϕ a :=
    mul_nonneg (mul_nonneg h1m (Real.rpow_pos_of_pos zero_lt_two m).le) (h.isNFunction.nonneg a)
  by_cases hs1 : s = 1; · simp [hs1, hC_nn]
  have hbound : ∀ τ ∈ Icc (1 / 2 : ℝ) 2,
      ‖nFunctionOfDensity ϕ (a / τ) - ϕ (|a| / τ) * (a / τ) ^ 2‖ ≤
        (1 + m) * 2 ^ m * nFunctionOfDensity ϕ a := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := by linarith [hτ.1]
    have hb := h.nFunctionOfDensity_mul_bounds (a / τ); rw [abs_div, abs_of_pos hτ_pos] at hb
    have hnn1 := h.isNFunction.nonneg (a / τ)
    have hnn2 : 0 ≤ ϕ (|a| / τ) * (a / τ) ^ 2 := (mul_nonneg h.left_pos.le hnn1).trans hb.1
    have htri : |nFunctionOfDensity ϕ (a / τ) - ϕ (|a| / τ) * (a / τ) ^ 2| ≤
        (1 + m) * nFunctionOfDensity ϕ (a / τ) := abs_le.2 ⟨by linarith [hb.2], by linarith⟩
    have hinv_le : τ⁻¹ ≤ 2 := (inv_le_comm₀ hτ_pos zero_lt_two).2 (by simpa using hτ.1)
    have hscale : nFunctionOfDensity ϕ (a / τ) ≤ 2 ^ m * nFunctionOfDensity ϕ a := by
      have h1 : nFunctionOfDensity ϕ (a / τ) ≤ nFunctionOfDensity ϕ (|a| * 2) := by
        rw [div_eq_mul_inv, ← nFunctionOfDensity_abs, abs_mul, abs_of_pos (inv_pos.2 hτ_pos)]
        exact h.isNFunction.strictMonoOn_Ici.monotoneOn
          (mul_nonneg (abs_nonneg a) (inv_nonneg.2 hτ_pos.le))
          (mul_nonneg (abs_nonneg a) zero_le_two) (mul_le_mul_of_nonneg_left hinv_le (abs_nonneg a))
      have heq : |a| * 2 = |2 * a| := by
        rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), mul_comm]
      exact (h1.trans_eq (by rw [heq, nFunctionOfDensity_abs])).trans
        (h.nFunctionOfDensity_two_mul_le a)
    rw [Real.norm_eq_abs, mul_assoc]
    exact htri.trans (mul_le_mul_of_nonneg_left hscale h1m)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ : ℝ ↦ τ * nFunctionOfDensity ϕ (a / τ))
    (f' := fun τ : ℝ ↦ nFunctionOfDensity ϕ (a / τ) - ϕ (|a| / τ) * (a / τ) ^ 2)
    (s := Icc (1 / 2 : ℝ) 2)
    (fun τ hτ ↦ (h.hasDerivAt_mul_nFunctionOfDensity_div a (by linarith [hτ.1])).hasDerivWithinAt)
    hbound (convex_Icc _ _) (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Icc (1 / 2) 2) hs
  simp only [one_mul, div_one, Real.norm_eq_abs] at hmvt
  rwa [abs_div, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hs1))]

end IsQuasilinearProfile

end MomentumAndEnergy

/-! ### Section 2.5: Positive and negative witnesses -/

section Witnesses

/-- Positive witness for `IsQuasilinearProfile`: `ϕ(s) = s ^ (p - 2)` for `p > 1`. -/
theorem isQuasilinearProfile_rpow_sub_two {p : ℝ} (hp : 1 < p) :
    IsQuasilinearProfile (fun s ↦ s ^ (p - 2)) p p := by
  refine IsQuasilinearProfile.mk_of_bounds
    (fun s (hs : 0 < s) ↦ (Real.contDiffAt_rpow_const_of_ne hs.ne').contDiffWithinAt)
    (fun s hs ↦ Real.rpow_pos_of_pos hs _) hp le_rfl fun s hs ↦ ?_
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ (p - 2) * r) ((p - 1) * s ^ (p - 2)) s := by
    refine ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hs.ne')).congr_of_eventuallyEq
      ?_).congr_deriv (by rw [show p - 1 - 1 = p - 2 by ring])
    filter_upwards [Ioi_mem_nhds hs] with r (hr : 0 < r)
    rw [← Real.rpow_add_one hr.ne', show p - 2 + 1 = p - 1 by ring]
  rw [hd.deriv, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hs _).ne']
  exact ⟨le_rfl, le_rfl⟩

/-- Nonhomogeneous globally `C¹` positive witness `ϕ(s) = 1 + s ^ 2` with `ℓ = 2 < 4 = m`. -/
theorem isQuasilinearProfile_one_add_sq :
    IsQuasilinearProfile (fun s ↦ 1 + s ^ 2) 2 4 := by
  refine IsQuasilinearProfile.mk_of_bounds
    (contDiff_const.add (contDiff_id.pow 2)).contDiffOn
    (fun _ _ ↦ by positivity) one_lt_two (by norm_num) fun s _ ↦ ?_
  have hd : HasDerivAt (fun r : ℝ ↦ (1 + r ^ 2) * r) (1 + 3 * s ^ 2) s :=
    (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s)).mul (hasDerivAt_id s)).congr_deriv
      (by simp; ring)
  have hpos : 0 < 1 + s ^ 2 := by positivity
  rw [hd.deriv, le_div_iff₀ hpos, div_le_iff₀ hpos]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Negative witness for `IsQuasilinearProfile`: `ϕ(s) = s⁻¹` violates `(φ₁)`. -/
theorem not_isQuasilinearProfile_inv (ℓ m : ℝ) :
    ¬ IsQuasilinearProfile (fun s : ℝ ↦ s⁻¹) ℓ m := fun h ↦ by
  have hd1 : HasDerivAt (fun r : ℝ ↦ r⁻¹ * r) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds zero_lt_one) fun r (hr : 0 < r) ↦ inv_mul_cancel₀ hr.ne')
  have hpos := h.deriv_mul_pos zero_lt_one
  rw [hd1.deriv] at hpos; exact lt_irrefl 0 hpos

end Witnesses

end Papers.arxiv_2606_22031
