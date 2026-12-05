module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Suijie Wang, "Log-Concavity of
   Conic Intrinsic Volumes", arXiv:2607.17278 (v1), https://arxiv.org/abs/2607.17278. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ConicIntrinsicVolume.Hausdorff
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase
public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Takemura–Kuriki Set Identity, Tilted Chi-Squared Moments, and Binary Mixed Volumes

This module formalizes the convex-geometric and probabilistic building blocks from Sections 2 and 3
of Houshan Fu and Suijie Wang, *Log-Concavity of Conic Intrinsic Volumes* (`arXiv:2607.17278v1`):

1. **Cone-ball convex bodies**: `coneBallBody` and `polarBallBody`, representing `C ∩ Bⁿ` and
   `C° ∩ Bⁿ` as convex bodies in `EuclideanSpace ℝ (Fin n)` via `ProperCone.ballBody`.
2. **Distance and Takemura–Kuriki set identities**: `infDist_cone_eq_norm_polar_proj`,
   `infDist_polar_eq_norm_proj`, `takemura_kuriki_set_identity`, and
   `takemura_kuriki_set_identity_proj`.
3. **Tilted chi-squared identity**: `integrable_exp_half_indicator_chiSquaredMeasure` and
   `integral_exp_half_indicator_chiSquaredMeasure`, evaluating
   `𝔼[exp (X_d / 2) 1_{X_d ≤ r²}]` for all integer degrees of freedom `d ≥ 0`.
4. **Binary mixed volumes, Minkowski expansion, and Aleksandrov–Fenchel inequality**:
   `binaryMixedVolume`, `binaryMixedVolume_eq_of_comp_perm`, `volumeReal_t_smul_add_s_smul`,
   `binaryMixedVolume_sq_ge_mul`, and bivariate homogeneous polynomial coefficient extraction
   `eq_of_sum_laplace_chiSq_eq` / `eq_of_sum_homog_eq_on_pos`.

## Main declarations

- `Papers.arxiv_2607_17278.coneBallBody`, `Papers.arxiv_2607_17278.coneBallBody_def`,
  `Papers.arxiv_2607_17278.coe_coneBallBody`, `Papers.arxiv_2607_17278.polarBallBody`
- `Papers.arxiv_2607_17278.infDist_cone_eq_norm_polar_proj`,
  `Papers.arxiv_2607_17278.infDist_polar_eq_norm_proj`,
  `Papers.arxiv_2607_17278.takemura_kuriki_set_identity`,
  `Papers.arxiv_2607_17278.takemura_kuriki_set_identity_proj`
- `Papers.arxiv_2607_17278.integrable_exp_half_indicator_chiSquaredMeasure`,
  `Papers.arxiv_2607_17278.integral_exp_half_indicator_chiSquaredMeasure`
- `Papers.arxiv_2607_17278.binaryMixedVolume`,
  `Papers.arxiv_2607_17278.binaryMixedVolume_eq_of_comp_perm`,
  `Papers.arxiv_2607_17278.volumeReal_t_smul_add_s_smul`,
  `Papers.arxiv_2607_17278.binaryMixedVolume_sq_ge_mul`,
  `Papers.arxiv_2607_17278.eq_of_sum_homog_eq_on_pos`

## Source correspondence

Formalizes `Manuscript.tex` Section 2 (`\eqref{eq:mixed-expansion}`, `\eqref{eq:AF-prelim}`)
and Section 3 (`\eqref{eq:set-identity}`, `\eqref{eq:tilted-chi}`), proved in Lean with standard
Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Pointwise RealInnerProductSpace

namespace Papers.arxiv_2607_17278

/-! ### Cone-ball intersection convex bodies -/

section ConeBallBodies

/-- The compact convex body `C ∩ closedBall 0 1` associated to a proper cone `C` in
`EuclideanSpace ℝ (Fin n)`, defined via `ProperCone.ballBody`. -/
def coneBallBody {n : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  C.ballBody

/-- Definitional equality relating `coneBallBody` and `ProperCone.ballBody`. -/
theorem coneBallBody_def {n : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    coneBallBody C = C.ballBody := rfl

/-- Definitional carrier equality for `coneBallBody`. -/
theorem coe_coneBallBody {n : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    (coneBallBody C : Set (EuclideanSpace ℝ (Fin n))) =
      (C : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 1 := rfl

/-- Membership in `coneBallBody C` means `x ∈ C` and `‖x‖ ≤ 1`. -/
@[simp, grind =]
theorem mem_coneBallBody_iff {n : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coneBallBody C ↔ x ∈ C ∧ ‖x‖ ≤ 1 :=
  C.mem_ballBody_iff

/-- The origin always belongs to `coneBallBody C`. -/
theorem zero_mem_coneBallBody {n : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ coneBallBody C :=
  C.zero_mem_ballBody

/-- The compact convex body `C.polar ∩ closedBall 0 1` associated to the polar cone `C.polar` in
`EuclideanSpace ℝ (Fin n)`. -/
def polarBallBody {n : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  coneBallBody C.polar

/-- Definitional equality for `polarBallBody`. -/
theorem polarBallBody_def {n : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    polarBallBody C = coneBallBody C.polar := rfl

/-- Carrier equality for `polarBallBody`. -/
theorem coe_polarBallBody {n : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    (polarBallBody C : Set (EuclideanSpace ℝ (Fin n))) =
      (C.polar : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 1 := rfl

/-- Membership in `polarBallBody C` means `x ∈ C.polar` and `‖x‖ ≤ 1`. -/
@[simp, grind =]
theorem mem_polarBallBody_iff {n : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polarBallBody C ↔ x ∈ C.polar ∧ ‖x‖ ≤ 1 :=
  mem_coneBallBody_iff C.polar

/-- The polar ball body of `C.polar` coincides with `coneBallBody C`. -/
@[simp]
theorem polarBallBody_polar {n : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    polarBallBody C.polar = coneBallBody C := by
  rw [polarBallBody_def, ProperCone.polar_polar]

end ConeBallBodies

/-! ### Distance identities and Takemura–Kuriki set identity -/

section SetIdentity

/-- Distance from `x` to a proper cone `C` equals the norm of the polar projection `C.polar.proj x`.
-/
theorem infDist_cone_eq_norm_polar_proj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : ProperCone ℝ E) (x : E) :
    Metric.infDist x (C : Set E) = ‖C.polar.proj x‖ := by
  have hsub : C.polar.proj x = x - C.proj x :=
    eq_sub_of_add_eq' (C.add_polar_proj_eq_self x)
  refine le_antisymm ?_ ?_
  · calc
      Metric.infDist x (C : Set E) ≤ dist x (C.proj x) :=
        Metric.infDist_le_dist_of_mem (C.proj_mem x)
      _ = ‖x - C.proj x‖ := dist_eq_norm x (C.proj x)
      _ = ‖C.polar.proj x‖ := by rw [hsub]
  · refine (Metric.le_infDist C.nonempty).mpr fun y hy ↦ ?_
    rw [hsub, C.norm_sub_proj_eq_iInf x, dist_eq_norm]
    have hbdd : BddBelow (Set.range fun w : ↥(C : Set E) ↦ ‖x - w.1‖) :=
      ⟨0, fun _ ⟨_, hw⟩ ↦ hw ▸ norm_nonneg _⟩
    exact ciInf_le hbdd ⟨y, hy⟩

/-- Distance from `x` to the polar cone `C.polar` equals the norm of the primal projection
`C.proj x`. -/
theorem infDist_polar_eq_norm_proj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : ProperCone ℝ E) (x : E) :
    Metric.infDist x (C.polar : Set E) = ‖C.proj x‖ := by
  simpa [ProperCone.polar_polar] using infDist_cone_eq_norm_polar_proj C.polar x

/-- Membership in `C + s • closedBall 0 1` for `0 ≤ s` is equivalent to `‖C.polar.proj x‖ ≤ s`. -/
theorem mem_cone_add_smul_closedBall_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : ProperCone ℝ E) {s : ℝ} (hs : 0 ≤ s)
    {x : E} :
    x ∈ (C : Set E) + s • Metric.closedBall (0 : E) 1 ↔ ‖C.polar.proj x‖ ≤ s := by
  constructor
  · rintro ⟨c, hc, _, ⟨b, hb, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have hinf : Metric.infDist (c + s • b) (C : Set E) ≤ dist (c + s • b) c :=
      Metric.infDist_le_dist_of_mem hc
    rw [infDist_cone_eq_norm_polar_proj, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs] at hinf
    exact hinf.trans (mul_le_of_le_one_right hs hb)
  · intro hx
    refine ⟨C.proj x, C.proj_mem x, C.polar.proj x, ?_, C.add_polar_proj_eq_self x⟩
    rcases hs.eq_or_lt with rfl | hs_pos
    · have h0 : C.polar.proj x = 0 := norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))
      rw [h0, Set.zero_smul_set ⟨(0 : E), Metric.mem_closedBall_self zero_le_one⟩]
      exact Set.mem_singleton 0
    · refine ⟨s⁻¹ • C.polar.proj x, ?_, by simp [smul_smul, hs_pos.ne']⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
      exact hx

/-- Takemura–Kuriki set identity (projection form): for `0 ≤ s, t`, the Minkowski combination
`t • coneBallBody C + s • polarBallBody C` equals `{x | ‖C.proj x‖ ≤ t ∧ ‖C.polar.proj x‖ ≤ s}`.
-/
theorem takemura_kuriki_set_identity_proj {n : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((t • coneBallBody C + s • polarBallBody C :
        ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
      {x | ‖C.proj x‖ ≤ t ∧ ‖C.polar.proj x‖ ≤ s} := by
  ext x
  rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul, Set.mem_add]
  simp only [Set.mem_smul_set, SetLike.mem_coe, mem_coneBallBody_iff, mem_polarBallBody_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨a, ⟨haC, ha1⟩, rfl⟩, _, ⟨b, ⟨hbP, hb1⟩, rfl⟩, rfl⟩
    have hta : t • a ∈ C := C.smul_mem haC ht
    have hsb : s • b ∈ C.polar := C.polar.smul_mem hbP hs
    have h1 : t • a + s • b ∈ (C : Set (EuclideanSpace ℝ (Fin n))) +
        s • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨t • a, hta, s • b, ⟨b, mem_closedBall_zero_iff.mpr hb1, rfl⟩, rfl⟩
    have h2 : t • a + s • b ∈ (C.polar : Set (EuclideanSpace ℝ (Fin n))) +
        t • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨s • b, hsb, t • a, ⟨a, mem_closedBall_zero_iff.mpr ha1, rfl⟩, add_comm _ _⟩
    rw [mem_cone_add_smul_closedBall_iff C hs] at h1
    rw [mem_cone_add_smul_closedBall_iff C.polar ht, ProperCone.polar_polar] at h2
    exact ⟨h2, h1⟩
  · rintro ⟨hxt, hxs⟩
    have ha : ∃ a, (a ∈ C ∧ ‖a‖ ≤ 1) ∧ t • a = C.proj x := by
      rcases ht.eq_or_lt with rfl | ht_pos
      · have h0 : C.proj x = 0 := norm_eq_zero.mp (le_antisymm hxt (norm_nonneg _))
        exact ⟨0, ⟨C.zero_mem, by simp⟩, by simp [h0]⟩
      · refine ⟨t⁻¹ • C.proj x, ⟨C.smul_mem (C.proj_mem x) (inv_nonneg.mpr ht_pos.le), ?_⟩,
          by simp [smul_smul, ht_pos.ne']⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_eq_div,
          div_le_one ht_pos]
        exact hxt
    have hb : ∃ b, (b ∈ C.polar ∧ ‖b‖ ≤ 1) ∧ s • b = C.polar.proj x := by
      rcases hs.eq_or_lt with rfl | hs_pos
      · have h0 : C.polar.proj x = 0 := norm_eq_zero.mp (le_antisymm hxs (norm_nonneg _))
        exact ⟨0, ⟨C.polar.zero_mem, by simp⟩, by simp [h0]⟩
      · refine ⟨s⁻¹ • C.polar.proj x,
          ⟨C.polar.smul_mem (C.polar.proj_mem x) (inv_nonneg.mpr hs_pos.le), ?_⟩,
          by simp [smul_smul, hs_pos.ne']⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div,
          div_le_one hs_pos]
        exact hxs
    obtain ⟨a, ha_mem, hta⟩ := ha
    obtain ⟨b, hb_mem, hsb⟩ := hb
    exact ⟨t • a, ⟨a, ha_mem, rfl⟩, s • b, ⟨b, hb_mem, rfl⟩,
      by rw [hta, hsb, C.add_polar_proj_eq_self x]⟩

/-- Takemura–Kuriki set identity (Minkowski thickened cone intersection form): for `0 ≤ s, t`,
`t • coneBallBody C + s • polarBallBody C` equals `(C + s • closedBall 0 1) ∩`
`(C.polar + t • closedBall 0 1)`. -/
theorem takemura_kuriki_set_identity {n : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((t • coneBallBody C + s • polarBallBody C :
        ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
      ((C : Set (EuclideanSpace ℝ (Fin n))) +
          s • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∩
        ((C.polar : Set (EuclideanSpace ℝ (Fin n))) +
          t • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [takemura_kuriki_set_identity_proj C hs ht]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_cone_add_smul_closedBall_iff C hs,
    mem_cone_add_smul_closedBall_iff C.polar ht, ProperCone.polar_polar, and_comm]

end SetIdentity

/-! ### Tilted chi-squared moment identity -/

section TiltedChiSquared

private lemma chiSquared_integrand_eq_indicator {d : ℕ} (r : ℝ) :
    Set.EqOn
      (fun x : ℝ ↦
        ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
          x ^ ((d : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * x))) •
          (if x ≤ r ^ 2 then Real.exp (x / 2) else 0))
      ((Set.Ioc 0 (r ^ 2)).indicator fun x : ℝ ↦
        ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) * x ^ ((d : ℝ) / 2 - 1))
      (Set.Ioi 0) := by
  intro x hx
  simp only [Set.mem_Ioi] at hx
  dsimp only
  rw [smul_eq_mul]
  by_cases hxr : x ≤ r ^ 2
  · rw [ite_eq_left hxr, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxr⟩)]
    have hexp : Real.exp (-(1 / 2 * x)) * Real.exp (x / 2) = 1 := by
      rw [← Real.exp_add]
      have h0 : -(1 / 2 * x) + x / 2 = 0 := by ring
      rw [h0, Real.exp_zero]
    calc
      ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
          x ^ ((d : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * x))) * Real.exp (x / 2)
        = ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
            x ^ ((d : ℝ) / 2 - 1)) * (Real.exp (-(1 / 2 * x)) * Real.exp (x / 2)) := by ring
      _ = ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
            x ^ ((d : ℝ) / 2 - 1) := by rw [hexp, mul_one]
  · rw [ite_eq_right hxr, mul_zero,
      Set.indicator_of_notMem (fun hmem ↦ hxr (Set.mem_Ioc.mp hmem).2)]

/-- Integrability of the tilted chi-squared cutoff `x ↦ 1_{x ≤ r^2} exp (x / 2)` under the
chi-squared distribution with `d : ℕ` degrees of freedom. -/
theorem integrable_exp_half_indicator_chiSquaredMeasure (d : ℕ) (r : ℝ) :
    Integrable (fun x : ℝ ↦ if x ≤ r ^ 2 then Real.exp (x / 2) else 0)
      (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.cast_zero, TauCeti.Probability.chiSquaredMeasure_zero]
    exact integrable_dirac (by simp)
  · have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd_real,
      TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi
        (half_pos hd_real) one_half_pos]
    refine IntegrableOn.congr_fun ?_ (fun x hx ↦ (chiSquared_integrand_eq_indicator r hx).symm)
      measurableSet_Ioi
    rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    have hpow : IntegrableOn (fun x : ℝ ↦ x ^ ((d : ℝ) / 2 - 1)) (Set.Ioc 0 (r ^ 2)) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [half_pos hd_real])
        (a := 0) (b := r ^ 2)).1
    exact hpow.const_mul ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2))

/-- Closed form for the truncated exponential moment of the chi-squared distribution with
`d : ℕ` degrees of freedom at `r > 0`:
`∫ x, (if x ≤ r ^ 2 then Real.exp (x / 2) else 0) ∂(chiSquaredMeasure d) =`
`r ^ d / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1))`. -/
theorem integral_exp_half_indicator_chiSquaredMeasure (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, (if x ≤ r ^ 2 then Real.exp (x / 2) else 0)
        ∂(TauCeti.Probability.chiSquaredMeasure (d : ℝ)) =
      r ^ d / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.cast_zero, TauCeti.Probability.chiSquaredMeasure_zero, integral_dirac]
    simp only [zero_div, Real.rpow_zero, zero_add, Real.Gamma_one, mul_one, pow_zero, div_one]
    rw [ite_eq_left (sq_nonneg r), Real.exp_zero]
  · have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have ha : (0 : ℝ) < (d : ℝ) / 2 := half_pos hd_real
    rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd_real,
      TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha one_half_pos,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        (chiSquared_integrand_eq_indicator r),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le (sq_nonneg r),
      intervalIntegral.integral_const_mul,
      _root_.integral_rpow (Or.inl (by linarith))]
    have hsub : (d : ℝ) / 2 - 1 + 1 = (d : ℝ) / 2 := by ring
    rw [hsub, Real.zero_rpow ha.ne', sub_zero]
    have hrpow : (r ^ 2) ^ ((d : ℝ) / 2) = r ^ d := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      have hexp : ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hhalf : (1 / 2 : ℝ) ^ ((d : ℝ) / 2) = (2 ^ ((d : ℝ) / 2))⁻¹ := by
      rw [one_div, Real.inv_rpow zero_le_two]
    have hgamma : Real.Gamma ((d : ℝ) / 2 + 1) = (d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2) :=
      Real.Gamma_add_one ha.ne'
    have hGne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have h2ne : (2 : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    rw [hrpow, hhalf, hgamma]
    field_simp [ha.ne', hGne, h2ne]

end TiltedChiSquared

/-! ### Binary mixed volume, Minkowski polynomial expansion, and Aleksandrov–Fenchel -/

section BinaryMixedVolume

private lemma card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  trans (Finset.range k).card
  · exact Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  · exact Finset.card_range k

private lemma card_filter_not_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < k).card = n - k := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n ↦ i.1 < k)
  rw [Finset.card_univ, Fintype.card_fin, card_filter_lt_eq hk] at hsum
  omega

/-- The binary mixed volume `V(K[k], L[n - k])` of two convex bodies `K, L` in
`EuclideanSpace ℝ (Fin n)`, placing `K` in the first `k` slots and `L` in the remaining slots. -/
def binaryMixedVolume {n : ℕ} (k : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ConvexBody.mixedVolume (fun i : Fin n ↦ if i.1 < k then K else L)

/-- Definitional unfolding of `binaryMixedVolume`. -/
theorem binaryMixedVolume_def {n : ℕ} (k : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    binaryMixedVolume k K L =
      ConvexBody.mixedVolume (fun i : Fin n ↦ if i.1 < k then K else L) := rfl

/-- Symmetry of `binaryMixedVolume`: any `n`-tuple placing `K` in the slots of a `k`-element
subset `S ⊆ Fin n` and `L` in the remaining `n - k` slots has mixed volume
`binaryMixedVolume k K L`. -/
theorem binaryMixedVolume_eq_of_comp_perm {n k : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {S : Finset (Fin n)} (hS : S.card = k) :
    ConvexBody.mixedVolume (fun i : Fin n ↦ if i ∈ S then K else L) =
      binaryMixedVolume k K L := by
  classical
  let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  have hk : k ≤ n := hS ▸ (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hcardT : T.card = S.card := by
    rw [hS]
    exact card_filter_lt_eq hk
  have hc2 : (Finset.univ.filter (· ∉ T)).card = (Finset.univ.filter (· ∉ S)).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := (· ∈ T))
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := (· ∈ S))
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at h1 h2
    omega
  let e₁ : {i : Fin n // i ∈ T} ≃ {i : Fin n // i ∈ S} :=
    Fintype.equivOfCardEq (by simp [hcardT])
  let e₂ : {i : Fin n // i ∉ T} ≃ {i : Fin n // i ∉ S} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using hc2)
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ if hi : i ∈ T then (e₁ ⟨i, hi⟩).1 else (e₂ ⟨i, hi⟩).1
      invFun := fun j ↦ if hj : j ∈ S then (e₁.symm ⟨j, hj⟩).1 else (e₂.symm ⟨j, hj⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ T
        · simp only [hi, dite_true, (e₁ ⟨i, hi⟩).2]
          exact congrArg Subtype.val (e₁.symm_apply_apply ⟨i, hi⟩)
        · simp only [hi, dite_false, (e₂ ⟨i, hi⟩).2]
          exact congrArg Subtype.val (e₂.symm_apply_apply ⟨i, hi⟩)
      right_inv := fun j ↦ by
        by_cases hj : j ∈ S
        · simp only [hj, dite_true, (e₁.symm ⟨j, hj⟩).2]
          exact congrArg Subtype.val (e₁.apply_symm_apply ⟨j, hj⟩)
        · simp only [hj, dite_false, (e₂.symm ⟨j, hj⟩).2]
          exact congrArg Subtype.val (e₂.apply_symm_apply ⟨j, hj⟩) }
  rw [binaryMixedVolume_def, ← ConvexBody.mixedVolume_comp_perm _ σ]
  congr 1
  funext i
  dsimp only [Function.comp_apply]
  by_cases hi : i.1 < k
  · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hσ : σ i ∈ S := by simp only [σ, Equiv.coe_fn_mk, hiT, dite_true]; exact (e₁ ⟨i, hiT⟩).2
    simp [hσ, hi]
  · have hiT : i ∉ T := by simp [T, hi]
    have hσ : σ i ∉ S := by simp only [σ, Equiv.coe_fn_mk, hiT, dite_false]; exact (e₂ ⟨i, hiT⟩).2
    simp [hσ, hi]

/-- Symmetry in the two body arguments: `binaryMixedVolume k K L = binaryMixedVolume (n - k) L K`
for `k ≤ n`. -/
theorem binaryMixedVolume_comm {n k : ℕ} (hk : k ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    binaryMixedVolume k K L = binaryMixedVolume (n - k) L K := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ¬ (i.1 < k)
  have hS_card : S.card = n - k := card_filter_not_lt_eq hk
  rw [binaryMixedVolume_def, ← binaryMixedVolume_eq_of_comp_perm L K hS_card]
  congr 1
  funext i
  by_cases hi : i.1 < k <;> simp [S, hi]

/-- Nonnegativity of `binaryMixedVolume`. -/
theorem binaryMixedVolume_nonneg {n : ℕ} (k : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ binaryMixedVolume k K L :=
  ConvexBody.mixedVolume_nonneg _

/-- Endpoint evaluation at `k = 0`: `binaryMixedVolume 0 K L = volume.real L` for `1 ≤ n`. -/
@[simp]
theorem binaryMixedVolume_zero {n : ℕ} (hn : 1 ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    binaryMixedVolume 0 K L =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (L : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [binaryMixedVolume_def]
  have heq : (fun i : Fin n ↦ if i.1 < 0 then K else L) = fun _ ↦ L := by
    funext i; simp
  rw [heq, ConvexBody.mixedVolume_const hn]

/-- Endpoint evaluation at `k = n`: `binaryMixedVolume n K L = volume.real K` for `1 ≤ n`. -/
@[simp]
theorem binaryMixedVolume_self {n : ℕ} (hn : 1 ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    binaryMixedVolume n K L =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (K : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [binaryMixedVolume_comm (le_refl n), Nat.sub_self, binaryMixedVolume_zero hn]

/-- Joint positive homogeneity of `binaryMixedVolume`: for `k ≤ n` and `0 ≤ t, s`,
`binaryMixedVolume k (t • K) (s • L) = t ^ k * s ^ (n - k) * binaryMixedVolume k K L`. -/
theorem binaryMixedVolume_smul {n k : ℕ} (hk : k ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    binaryMixedVolume k (t • K) (s • L) =
      t ^ k * s ^ (n - k) * binaryMixedVolume k K L := by
  rw [binaryMixedVolume_def, binaryMixedVolume_def]
  have heq : (fun i : Fin n ↦ if i.1 < k then t • K else s • L) =
      fun i : Fin n ↦ (if i.1 < k then t else s) • (if i.1 < k then K else L) := by
    funext i; by_cases hi : i.1 < k <;> simp [hi]
  rw [heq, ConvexBody.mixedVolume_smul _ (fun i ↦ by split_ifs <;> assumption)]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k)]
  have hT := card_filter_lt_eq hk
  have hTc := card_filter_not_lt_eq hk
  congr 1
  · calc
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), (if i.1 < k then t else s)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), t :=
          Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2
      _ = t ^ k := by rw [Finset.prod_const, hT]
  · calc
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i.1 < k)), (if i.1 < k then t else s)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i.1 < k)), s :=
          Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2
      _ = s ^ (n - k) := by rw [Finset.prod_const, hTc]

/-- Minkowski polynomial expansion for a nonnegative combination of two convex bodies `K, L` in
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
theorem volumeReal_t_smul_add_s_smul {n : ℕ} (hn : 1 ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((t • K + s • L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * binaryMixedVolume k K L * t ^ k * s ^ (n - k) := by
  classical
  let pair : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin n)) := ![K, L]
  let coeff : Fin 2 → ℝ := ![t, s]
  have hsum : (∑ r : Fin 2, coeff r • pair r : ConvexBody (EuclideanSpace ℝ (Fin n))) =
      t • K + s • L := by
    rw [Fin.sum_univ_two]
    rfl
  rw [← hsum, ConvexBody.volume_sum_smul_eq_sum_mixedVolume hn pair coeff
    (fun r ↦ by fin_cases r <;> assumption)]
  let zeroSet : (Fin n → Fin 2) → Finset (Fin n) :=
    fun j ↦ Finset.univ.filter fun i : Fin n ↦ j i = 0
  have hterm : ∀ j : Fin n → Fin 2,
      ConvexBody.mixedVolume (pair ∘ j) * ∏ i : Fin n, coeff (j i) =
        binaryMixedVolume (zeroSet j).card K L * t ^ (zeroSet j).card *
          s ^ (n - (zeroSet j).card) := fun j ↦ by
    have hmv : ConvexBody.mixedVolume (pair ∘ j) = binaryMixedVolume (zeroSet j).card K L := by
      have hfun : pair ∘ j = fun i : Fin n ↦ if i ∈ zeroSet j then K else L := by
        funext i
        simp only [Function.comp_apply, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize h : j i = x
        fin_cases x <;> simp [pair]
      rw [hfun]
      exact binaryMixedVolume_eq_of_comp_perm K L rfl
    have hprod : (∏ i : Fin n, coeff (j i)) =
        t ^ (zeroSet j).card * s ^ (n - (zeroSet j).card) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ j i = 0)]
      have hcard : (Finset.univ.filter fun i : Fin n ↦ ¬ j i = 0).card = n - (zeroSet j).card := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i ↦ j i = 0)
        rw [Finset.card_univ, Fintype.card_fin] at h
        change (zeroSet j).card + _ = n at h
        omega
      congr 1
      · calc
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ j i = 0), coeff (j i)
            = ∏ _i ∈ zeroSet j, t := Finset.prod_congr rfl fun i hi ↦ by
              rw [(Finset.mem_filter.mp hi).2]; rfl
          _ = t ^ (zeroSet j).card := Finset.prod_const _
      · calc
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ j i = 0), coeff (j i)
            = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ j i = 0), s :=
              Finset.prod_congr rfl fun i hi ↦ by
                have hne : j i ≠ 0 := (Finset.mem_filter.mp hi).2
                generalize h : j i = x at hne ⊢
                fin_cases x <;> [contradiction; rfl]
          _ = s ^ (n - (zeroSet j).card) := by rw [Finset.prod_const, hcard]
    rw [hmv, hprod, mul_assoc]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
    (g := fun j : Fin n → Fin 2 ↦ (zeroSet j).card)
    (fun j _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
    Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun j : Fin n → Fin 2 ↦ (zeroSet j).card = k).card =
      Nat.choose n k := by
    have hbij : (Finset.univ.filter fun j : Fin n → Fin 2 ↦ (zeroSet j).card = k).card =
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card :=
      Finset.card_bij (fun j _ ↦ zeroSet j)
        (fun j hj ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun j₁ _ j₂ _ h ↦ funext fun i ↦ by
          have hi : j₁ i = 0 ↔ j₂ i = 0 := by simpa [zeroSet] using Finset.ext_iff.mp h i
          generalize h1 : j₁ i = x at hi ⊢
          generalize h2 : j₂ i = y at hi ⊢
          fin_cases x <;> fin_cases y <;> simp_all)
        (fun S hS ↦ ⟨fun i ↦ if i ∈ S then 0 else 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [show zeroSet (fun i ↦ if i ∈ S then 0 else 1) = S by ext i; simp [zeroSet],
            (Finset.mem_powersetCard.mp hS).2]⟩, by ext i; simp [zeroSet]⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  ring

/-- Binary Aleksandrov–Fenchel inequality: for `1 ≤ k` and `k + 1 ≤ n`, the sequence
`k ↦ binaryMixedVolume k K L` is log-concave. -/
theorem binaryMixedVolume_sq_ge_mul {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    binaryMixedVolume k K L ^ 2 ≥
      binaryMixedVolume (k - 1) K L * binaryMixedVolume (k + 1) K L := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  let A : Fin m → ConvexBody (EuclideanSpace ℝ (Fin (m + 2))) :=
    fun i ↦ if i.1 < k - 1 then K else L
  have hAF := ConvexBody.mixedVolume_cons_sq_ge_mul K L A
  have hKK : Fin.cons K (Fin.cons K A) =
      fun i : Fin (m + 2) ↦ if i.1 < k + 1 then K else L := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_) i
    · simp
    · simp [show (1 : ℕ) < k + 1 by omega]
    · simp only [Fin.cons_succ, Fin.val_succ, A]
      have hlt : j.1 + 1 + 1 < k + 1 ↔ j.1 < k - 1 := by omega
      simp [hlt]
  let S0 : Finset (Fin (m + 2)) :=
    Finset.univ.filter fun i : Fin (m + 2) ↦ 2 ≤ i.1 ∧ i.1 - 2 < k - 1
  have hS0_card : S0.card = k - 1 := by
    rw [← Finset.card_range (k - 1)]
    refine Finset.card_bij (fun i _ ↦ i.1 - 2)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.2)
      (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp hi₁).2.1
        have h2 := (Finset.mem_filter.mp hi₂).2.1
        omega))
      (fun r hr ↦ ⟨⟨r + 2, by have := Finset.mem_range.mp hr; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hr]⟩,
        by simp⟩)
  have hLL : Fin.cons L (Fin.cons L A) =
      fun i : Fin (m + 2) ↦ if i ∈ S0 then K else L := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_) i
    · simp [S0]
    · simp [S0]
    · simp only [Fin.cons_succ, S0, Finset.mem_filter, Finset.mem_univ, Fin.val_succ, true_and, A]
      have h2 : 2 ≤ j.1 + 1 + 1 := by omega
      have hsub : j.1 + 1 + 1 - 2 = j.1 := by omega
      simp [h2, hsub]
  let S1 : Finset (Fin (m + 2)) := insert 0 S0
  have h0_notMem : (0 : Fin (m + 2)) ∉ S0 := by simp [S0]
  have hS1_card : S1.card = k := by
    rw [Finset.card_insert_of_notMem h0_notMem, hS0_card]
    omega
  have hKL : Fin.cons K (Fin.cons L A) =
      fun i : Fin (m + 2) ↦ if i ∈ S1 then K else L := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_) i
    · simp [S1]
    · simp [S1, S0]
    · simp only [Fin.cons_succ, Finset.mem_insert, Fin.succ_ne_zero, false_or, S1, S0,
        Finset.mem_filter, Finset.mem_univ, Fin.val_succ, true_and, A]
      have h2 : 2 ≤ j.1 + 1 + 1 := by omega
      have hsub : j.1 + 1 + 1 - 2 = j.1 := by omega
      simp [h2, hsub]
  rw [hKK, ← binaryMixedVolume_def, hLL, binaryMixedVolume_eq_of_comp_perm K L hS0_card,
    hKL, binaryMixedVolume_eq_of_comp_perm K L hS1_card, mul_comm] at hAF
  exact hAF

/-- Coefficient extraction for bivariate homogeneous polynomials: if two homogeneous polynomials
of degree `n` agree for all positive `t, s > 0`, their coefficients agree for all `k ≤ n`. -/
theorem eq_of_sum_homog_eq_on_pos {n : ℕ} (a b : ℕ → ℝ)
    (h : ∀ t s : ℝ, 0 < t → 0 < s →
      ∑ k ∈ Finset.range (n + 1), a k * t ^ k * s ^ (n - k) =
        ∑ k ∈ Finset.range (n + 1), b k * t ^ k * s ^ (n - k))
    {k : ℕ} (hk : k ≤ n) : a k = b k := by
  let p : Polynomial ℝ := ∑ j ∈ Finset.range (n + 1), Polynomial.C (a j) * Polynomial.X ^ j
  let q : Polynomial ℝ := ∑ j ∈ Finset.range (n + 1), Polynomial.C (b j) * Polynomial.X ^ j
  have heval : ∀ t ∈ Set.Ioi (0 : ℝ), p.eval t = q.eval t := fun t ht ↦ by
    have h1 := h t 1 ht zero_lt_one
    simpa [p, q, Polynomial.eval_finsetSum] using h1
  have hinf : Set.Infinite {t : ℝ | p.eval t = q.eval t} :=
    (Set.Ioi_infinite (0 : ℝ)).mono heval
  have hpq : p = q := Polynomial.eq_of_infinite_eval_eq p q hinf
  have hcoeff := congrArg (fun r : Polynomial ℝ ↦ r.coeff k) hpq
  have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  simpa [p, q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk_mem] using hcoeff

end BinaryMixedVolume

end Papers.arxiv_2607_17278
