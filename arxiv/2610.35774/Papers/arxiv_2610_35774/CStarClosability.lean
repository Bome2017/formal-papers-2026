module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Ikhan Choi, "A solution
   to Haagerup's problem: Normality of weights is commutatively determined", arXiv:2610.35774,
   https://arxiv.org/abs/2610.35774. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35774.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.NonUnitalStarAlgebra

/-!
# Right Orthogonal Sequences and Closability of the Semi-Cyclic GNS Map

Piecewise-linear CFC bounds, right orthogonal sequences (`cnw.tex:123-138`), and closability of
`Λ_φ` for weights preserving commutative norm convergent positive sums (`cnw.tex:154-204`).
Main declarations: `fFn`, `gFn`, `hFn`, `graveFFn`, `right_orthogonal_series_mem_weightLeftIdeal`,
`weightGNSMap_closable_of_preservesCommutativeNormSums`.
-/

public section
universe u
open Filter Set Topology
open scoped ComplexOrder ComplexStarModule CStarAlgebra ENNReal InnerProductSpace NNReal
namespace Papers.arxiv_2610_35774

/-! ### Piecewise-Linear Cutoff Functions and Real Estimates -/
section PiecewiseLinearFunctions

/-- Piecewise-linear ramp function `f_δ(t) = max 0 (min (t / δ) 1)`. -/
@[expose] noncomputable def fFn (δ t : ℝ) : ℝ := max 0 (min (t / δ) 1)
theorem fFn_def (δ t : ℝ) : fFn δ t = max 0 (min (t / δ) 1) := rfl
theorem continuous_fFn (δ : ℝ) : Continuous (fFn δ) :=
  continuous_const.max ((continuous_id.div_const δ).min continuous_const)
@[simp] theorem fFn_zero (δ : ℝ) : fFn δ 0 = 0 := by simp [fFn]
theorem fFn_nonneg (δ t : ℝ) : 0 ≤ fFn δ t := le_max_left _ _
theorem fFn_le_one (δ t : ℝ) : fFn δ t ≤ 1 := max_le zero_le_one (min_le_right _ _)
theorem fFn_le_div {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) : fFn δ t ≤ t / δ :=
  max_le (div_nonneg ht hδ.le) (min_le_left _ _)
theorem fFn_eq_one {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) : fFn δ t = 1 := by
  simp [fFn, min_eq_right ((one_le_div hδ).mpr ht)]

/-- Piecewise-linear shifted ramp `g_δ(t) = max 0 (min ((t - δ) / δ) 1)`. -/
@[expose] noncomputable def gFn (δ t : ℝ) : ℝ := max 0 (min ((t - δ) / δ) 1)
theorem gFn_def (δ t : ℝ) : gFn δ t = max 0 (min ((t - δ) / δ) 1) := rfl
theorem continuous_gFn (δ : ℝ) : Continuous (gFn δ) :=
  continuous_const.max (((continuous_id.sub continuous_const).div_const δ).min continuous_const)
@[simp] theorem gFn_zero (δ : ℝ) : gFn δ 0 = 0 := by
  simp only [gFn, zero_sub, neg_div]; rcases eq_or_ne δ 0 with rfl | h <;> simp_all
theorem gFn_nonneg (δ t : ℝ) : 0 ≤ gFn δ t := le_max_left _ _
theorem gFn_le_one (δ t : ℝ) : gFn δ t ≤ 1 := max_le zero_le_one (min_le_right _ _)
theorem gFn_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) : gFn δ t = 0 :=
  max_eq_left (min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le))
theorem gFn_eq_one {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ t) : gFn δ t = 1 := by
  rw [gFn_def, min_eq_right ((one_le_div hδ).mpr (by linarith)), max_eq_right zero_le_one]
theorem gFn_le_fFn {δ t : ℝ} (hδ : 0 < δ) : gFn δ t ≤ fFn δ t :=
  max_le_max_left 0 (min_le_min_right 1 (div_le_div_of_nonneg_right (sub_le_self t hδ.le) hδ.le))
/-- Disjoint support: `(1 - fFn δ t) * gFn δ t = 0` for `δ > 0`. -/
theorem one_sub_fFn_mul_gFn {δ t : ℝ} (hδ : 0 < δ) : (1 - fFn δ t) * gFn δ t = 0 := by
  rcases le_total t δ with ht | ht <;> simp [gFn_eq_zero, fFn_eq_one, hδ, ht]
/-- Unit identity: `gFn δ t * fFn δ t = gFn δ t` for `δ > 0`. -/
theorem gFn_mul_fFn {δ t : ℝ} (hδ : 0 < δ) : gFn δ t * fFn δ t = gFn δ t := by
  rcases le_total t δ with ht | ht <;> simp [gFn_eq_zero, fFn_eq_one, hδ, ht]
/-- On `t ≤ 1`, `(1 - gFn (2⁻¹) t)^2 ≤ 2 * (1 - t)`. -/
theorem one_sub_gFn_half_sq_le {t : ℝ} (ht1 : t ≤ 1) : (1 - gFn (2⁻¹) t) ^ 2 ≤ 2 * (1 - t) := by
  rcases le_total t (2⁻¹) with ht | ht
  · rw [gFn_eq_zero (by norm_num) ht]; nlinarith
  · rw [gFn_def, min_eq_left ((div_le_one (by norm_num)).mpr (by linarith)),
      max_eq_right (div_nonneg (sub_nonneg.mpr ht) (by norm_num))]
    nlinarith [show 1 - (t - 2⁻¹) / 2⁻¹ = 2 * (1 - t) by ring]
/-- For `t ≥ 0` and `0 < δ₁ ≤ δ₂`, `gFn δ₂ t ≤ gFn δ₁ t`. -/
theorem gFn_anti_delta {δ₁ δ₂ t : ℝ} (h1 : 0 < δ₁) (h12 : δ₁ ≤ δ₂) (ht : 0 ≤ t) :
    gFn δ₂ t ≤ gFn δ₁ t := by
  refine max_le_max_left 0 (min_le_min_right 1 ?_)
  rw [sub_div, div_self (h1.trans_le h12).ne', sub_div, div_self h1.ne']
  linarith [div_le_div_of_nonneg_left ht h1 h12]

/-- Piecewise-linear ramp `h_δ(t) = max 0 (min ((t - δ) / (1 - δ)) 1)`. -/
@[expose] noncomputable def hFn (δ t : ℝ) : ℝ := max 0 (min ((t - δ) / (1 - δ)) 1)
theorem hFn_def (δ t : ℝ) : hFn δ t = max 0 (min ((t - δ) / (1 - δ)) 1) := rfl
theorem continuous_hFn (δ : ℝ) : Continuous (hFn δ) := continuous_const.max
  (((continuous_id.sub continuous_const).div_const (1 - δ)).min continuous_const)
theorem hFn_eq_zero {δ t : ℝ} (hδ1 : δ < 1) (ht : t ≤ δ) : hFn δ t = 0 := max_eq_left
  (min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hδ1).le))
theorem hFn_zero {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) : hFn δ 0 = 0 := hFn_eq_zero hδ1 hδ0
theorem hFn_nonneg (δ t : ℝ) : 0 ≤ hFn δ t := le_max_left _ _
theorem hFn_le_one (δ t : ℝ) : hFn δ t ≤ 1 := max_le zero_le_one (min_le_right _ _)
theorem hFn_eq_one {δ t : ℝ} (hδ : δ < 1) (ht : 1 ≤ t) : hFn δ t = 1 := by
  rw [hFn_def, min_eq_right ((one_le_div (sub_pos.mpr hδ)).mpr (by linarith)),
    max_eq_right zero_le_one]
/-- For `0 < δ < 1`, `hFn δ t * fFn δ t = hFn δ t`. -/
theorem hFn_mul_fFn {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : hFn δ t * fFn δ t = hFn δ t := by
  rcases le_total t δ with ht | ht <;> simp [hFn_eq_zero, fFn_eq_one, hδ0, hδ1, ht]
private lemma hFn_eq_div_of_le {δ t : ℝ} (hδ1 : δ < 1) (htd : δ ≤ t) (ht1 : t ≤ 1) :
    hFn δ t = (t - δ) / (1 - δ) := by
  have hd := sub_pos.mpr hδ1; rw [hFn_def, min_eq_left ((div_le_one hd).mpr (by linarith)),
    max_eq_right (div_nonneg (sub_nonneg.mpr htd) hd.le)]
/-- For `δ < 1` and `t ≤ 1`, `(1 - hFn δ t)^2 ≤ (1 - δ)⁻¹ * (1 - t)`. -/
theorem one_sub_hFn_sq_le {δ t : ℝ} (hδ1 : δ < 1) (ht1 : t ≤ 1) :
    (1 - hFn δ t) ^ 2 ≤ (1 - δ)⁻¹ * (1 - t) := by
  have hd := sub_pos.mpr hδ1; rcases le_total t δ with ht | ht
  · rw [hFn_eq_zero hδ1 ht, sub_zero, one_pow, le_inv_mul_iff₀ hd]; linarith
  · rw [hFn_eq_div_of_le hδ1 ht ht1, show 1 - (t - δ) / (1 - δ) = (1 - t) / (1 - δ) by
      field_simp [hd.ne']; ring, sq, ← div_eq_inv_mul]
    exact mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr ht1) hd.le)
      ((div_le_one hd).mpr (by linarith))
/-- On `[0, 1]` with `0 ≤ δ < 1`, `0 ≤ t - hFn δ t ≤ δ`. -/
theorem sub_hFn_nonneg_and_le {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ t - hFn δ t ∧ t - hFn δ t ≤ δ := by
  have hd := sub_pos.mpr hδ1; rcases le_total t δ with ht | ht
  · rw [hFn_eq_zero hδ1 ht, sub_zero]; exact ⟨ht0, ht⟩
  · rw [hFn_eq_div_of_le hδ1 ht ht1,
      show t - (t - δ) / (1 - δ) = δ * ((1 - t) / (1 - δ)) by field_simp [hd.ne']; ring]
    exact ⟨mul_nonneg hδ0 (div_nonneg (sub_nonneg.mpr ht1) hd.le),
      mul_le_of_le_one_right hδ0 ((div_le_one hd).mpr (by linarith))⟩
/-- On `[0, 1]` with `0 ≤ δ < 1`, `(t - hFn δ t)^2 ≤ δ * t`. -/
theorem sub_hFn_sq_le {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t - hFn δ t) ^ 2 ≤ δ * t := by
  obtain ⟨h0, hle⟩ := sub_hFn_nonneg_and_le hδ0 hδ1 ht0 ht1
  rw [sq]; exact mul_le_mul hle (sub_le_self t (hFn_nonneg δ t)) h0 hδ0

/-- Bounded inverse `\grave{f}_δ(t) = (max t δ)⁻¹`. -/
@[expose] noncomputable def graveFFn (δ t : ℝ) : ℝ := (max t δ)⁻¹
theorem graveFFn_def (δ t : ℝ) : graveFFn δ t = (max t δ)⁻¹ := rfl
theorem continuous_graveFFn {δ : ℝ} (hδ : 0 < δ) : Continuous (graveFFn δ) :=
  Continuous.inv₀ (continuous_id.max continuous_const) fun t ↦ (hδ.trans_le (le_max_right t δ)).ne'
/-- Identity `t * graveFFn δ t = fFn δ t` for `δ > 0` and `t ≥ 0`. -/
theorem mul_graveFFn_eq_fFn {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) : t * graveFFn δ t = fFn δ t := by
  rw [graveFFn_def, fFn_def]; rcases le_total t δ with hle | hle
  · rw [max_eq_right hle, min_eq_left ((div_le_one hδ).mpr hle),
      max_eq_right (div_nonneg ht hδ.le), div_eq_mul_inv]
  · rw [max_eq_left hle, mul_inv_cancel₀ (hδ.trans_le hle).ne',
      min_eq_right ((one_le_div hδ).mpr hle), max_eq_right zero_le_one]
private noncomputable def geomPoly (k : ℕ) (t : ℝ) : ℝ :=
  t * (1 - (1 - gFn ((2 : ℝ)⁻¹ ^ (k + 1)) t) ^ 2)
private lemma geomPoly_cont (k : ℕ) : Continuous (geomPoly k) :=
  continuous_id.mul (continuous_const.sub ((continuous_const.sub (continuous_gFn _)).pow 2))
private lemma geomPoly_zero (k : ℕ) : geomPoly k 0 = 0 := by simp [geomPoly]
private lemma geomPoly_bounds (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ geomPoly m t ∧
    geomPoly m t ≤ geomPoly (m + 1) t ∧ geomPoly m t ≤ t ∧ t - geomPoly m t ≤ (2 : ℝ)⁻¹ ^ m := by
  have hsq k : (1 - gFn ((2 : ℝ)⁻¹ ^ (k + 1)) t) ^ 2 ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (gFn_le_one _ _)) (sub_le_self 1 (gFn_nonneg _ _))
  refine ⟨mul_nonneg ht (sub_nonneg.mpr (hsq m)), mul_le_mul_of_nonneg_left (sub_le_sub_left
    ((sq_le_sq₀ (sub_nonneg.mpr (gFn_le_one _ _)) (sub_nonneg.mpr (gFn_le_one _ _))).mpr
      (sub_le_sub_left (gFn_anti_delta (by positivity) (pow_le_pow_of_le_one (by norm_num)
        (by norm_num) (Nat.le_succ _)) ht) 1)) 1) ht,
    mul_le_of_le_one_right ht (sub_le_self 1 (sq_nonneg _)), ?_⟩
  rw [show t - geomPoly m t = t * (1 - gFn ((2 : ℝ)⁻¹ ^ (m + 1)) t) ^ 2 by dsimp [geomPoly]; ring]
  rcases le_total t (2 * (2 : ℝ)⁻¹ ^ (m + 1)) with hle | hge
  · exact (mul_le_of_le_one_right ht (hsq m)).trans (hle.trans_eq (by rw [pow_succ']; ring))
  · rw [gFn_eq_one (by positivity) hge, sub_self, zero_pow two_ne_zero, mul_zero]; positivity
end PiecewiseLinearFunctions

/-! ### Continuous Functional Calculus Estimates in `A` and `A⁺¹` -/
section FunctionalCalculusEstimates

section NonUnitalOnly
variable {A : Type*} [NonUnitalCStarAlgebra A]
private lemma cfcₙ_le_one_of_le_one {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf1 : ∀ t, f t ≤ 1) (a : A) :
    ((cfcₙ f a : A) : A⁺¹) ≤ 1 :=
  (Unitization.real_cfcₙ_eq_cfc_inr a f hf0).symm ▸ cfc_le_one f (a : A⁺¹) fun t _ ↦ hf1 t
theorem cfcₙ_fFn_le_one (δ : ℝ) (a : A) : ((cfcₙ (fFn δ) a : A) : A⁺¹) ≤ 1 :=
  cfcₙ_le_one_of_le_one (fFn_zero δ) (fFn_le_one δ) a
theorem cfcₙ_gFn_le_one (δ : ℝ) (a : A) : ((cfcₙ (gFn δ) a : A) : A⁺¹) ≤ 1 :=
  cfcₙ_le_one_of_le_one (gFn_zero δ) (gFn_le_one δ) a
theorem cfcₙ_hFn_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (a : A) :
    ((cfcₙ (hFn δ) a : A) : A⁺¹) ≤ 1 := cfcₙ_le_one_of_le_one (hFn_zero hδ0 hδ1) (hFn_le_one δ) a
/-- For `0 < δ`, `(a - a * cfcₙ (fFn δ) e) * cfcₙ (gFn δ) e = 0`. -/
theorem sub_mul_cfcₙ_fFn_mul_cfcₙ_gFn {δ : ℝ} (hδ : 0 < δ) (a e : A) :
    (a - a * cfcₙ (fFn δ) e) * cfcₙ (gFn δ) e = 0 := by
  by_cases he : IsSelfAdjoint e
  · apply Unitization.inr_injective (R := ℂ)
    have hprod : ((1 : A⁺¹) - ((cfcₙ (fFn δ) e : A) : A⁺¹)) *
        ((cfcₙ (gFn δ) e : A) : A⁺¹) = 0 := by
      rw [Unitization.real_cfcₙ_eq_cfc_inr e _ (fFn_zero δ), Unitization.real_cfcₙ_eq_cfc_inr e _
        (gFn_zero δ), ← cfc_const_one ℝ (e : A⁺¹) (Unitization.isSelfAdjoint_inr.mpr he),
        ← cfc_sub (fun _ ↦ (1 : ℝ)) (fFn δ) _ continuousOn_const (continuous_fFn δ).continuousOn,
        ← cfc_mul (fun t ↦ 1 - fFn δ t) _ _ (continuous_const.sub (continuous_fFn δ)).continuousOn
          (continuous_gFn δ).continuousOn, cfc_congr fun t _ ↦ one_sub_fFn_mul_gFn hδ,
        cfc_const_zero ℝ (e : A⁺¹)]
    simpa [Unitization.inr_zero, Unitization.inr_mul, Unitization.inr_sub,
      show ∀ x y z : A⁺¹, (x - x * y) * z = x * ((1 - y) * z) from fun _ _ _ ↦ by noncomm_ring]
      using congrArg ((a : A⁺¹) * ·) hprod
  · simp [cfcₙ_apply_of_not_predicate e he]
private lemma cfcₙ_mul_eq_left {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hfg : ∀ t, f t * g t = f t) (e : A) :
    cfcₙ f e * cfcₙ g e = cfcₙ f e := by
  by_cases he : IsSelfAdjoint e
  · rw [← cfcₙ_mul f g e hf.continuousOn hf0 hg.continuousOn hg0]; exact cfcₙ_congr fun t _ ↦ hfg t
  · simp [cfcₙ_apply_of_not_predicate e he]
/-- For `0 < δ`, `cfcₙ (gFn δ) e * cfcₙ (fFn δ) e = cfcₙ (gFn δ) e`. -/
theorem cfcₙ_gFn_mul_cfcₙ_fFn {δ : ℝ} (hδ : 0 < δ) (e : A) :
    cfcₙ (gFn δ) e * cfcₙ (fFn δ) e = cfcₙ (gFn δ) e :=
  cfcₙ_mul_eq_left (continuous_gFn δ) (continuous_fFn δ) (gFn_zero δ) (fFn_zero δ)
    (fun _ ↦ gFn_mul_fFn hδ) e
/-- For `0 < δ < 1`, `cfcₙ (hFn δ) e * cfcₙ (fFn δ) e = cfcₙ (hFn δ) e`. -/
theorem cfcₙ_hFn_mul_cfcₙ_fFn {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (e : A) :
    cfcₙ (hFn δ) e * cfcₙ (fFn δ) e = cfcₙ (hFn δ) e :=
  cfcₙ_mul_eq_left (continuous_hFn δ) (continuous_fFn δ) (hFn_zero hδ0.le hδ1) (fFn_zero δ)
    (fun _ ↦ hFn_mul_fFn hδ0 hδ1) e
end NonUnitalOnly

section OrderedFunctionalCalculus
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
private lemma spectrum_inr_mem_Icc {a : A} (ha : 0 ≤ a) (ha1 : (a : A⁺¹) ≤ 1)
    {t : ℝ} (ht : t ∈ spectrum ℝ (a : A⁺¹)) : 0 ≤ t ∧ t ≤ 1 :=
  ⟨spectrum_nonneg_of_nonneg (Unitization.inr_nonneg a ha) ht, (Real.le_norm_self t).trans
    ((spectrum.norm_le_norm_of_mem ht).trans ((CStarAlgebra.norm_le_one_iff_of_nonneg (a : A⁺¹)
      (Unitization.inr_nonneg a ha)).mpr ha1))⟩
theorem cfcₙ_fFn_nonneg (δ : ℝ) (a : A) : 0 ≤ cfcₙ (fFn δ) a := cfcₙ_nonneg fun t _ ↦ fFn_nonneg δ t
theorem cfcₙ_gFn_nonneg (δ : ℝ) (a : A) : 0 ≤ cfcₙ (gFn δ) a := cfcₙ_nonneg fun t _ ↦ gFn_nonneg δ t
theorem cfcₙ_hFn_nonneg (δ : ℝ) (a : A) : 0 ≤ cfcₙ (hFn δ) a := cfcₙ_nonneg fun t _ ↦ hFn_nonneg δ t
/-- For `δ > 0` and `0 ≤ a`, `cfcₙ (fFn δ) a ≤ δ⁻¹ • a`. -/
theorem cfcₙ_fFn_le_inv_smul {δ : ℝ} (hδ : 0 < δ) {a : A} (ha : 0 ≤ a) :
    cfcₙ (fFn δ) a ≤ δ⁻¹ • a := by
  conv_rhs => rw [← cfcₙ_id ℝ a ha.isSelfAdjoint, ← cfcₙ_const_mul δ⁻¹ _ a continuousOn_id rfl]
  refine cfcₙ_mono (fun t ht ↦ ?_) (continuous_fFn δ).continuousOn
    (continuous_const.mul continuous_id).continuousOn (fFn_zero δ) (by simp)
  simpa [div_eq_inv_mul] using fFn_le_div hδ (quasispectrum_nonneg_of_nonneg a ha t ht)
/-- If `x * y = 0` with `0 ≤ x`, then `cfcₙ f x * y = 0` for every `f : ℝ → ℝ`. -/
theorem cfcₙ_mul_eq_zero_of_mul_eq_zero {x y : A} (hx : 0 ≤ x) (hxy : x * y = 0) (f : ℝ → ℝ) :
    cfcₙ f x * y = 0 := by
  let S : NonUnitalStarSubalgebra ℝ A :=
    { carrier := {z : A | z * y = 0 ∧ star z * y = 0}, zero_mem' := by simp
      add_mem' := fun h1 h2 ↦ ⟨by simp [add_mul, h1.1, h2.1], by simp [add_mul, h1.2, h2.2]⟩
      mul_mem' := fun h1 h2 ↦ ⟨by rw [mul_assoc, h2.1, mul_zero], by simp [mul_assoc, h1.2]⟩
      smul_mem' := fun r {z} hz ↦ ⟨by simp [smul_mul_assoc, hz.1], by simp [smul_mul_assoc, hz.2]⟩
      star_mem' := fun hz ↦ ⟨hz.2, by simpa using hz.1⟩ }
  have hclosed : IsClosed (S : Set A) := (isClosed_eq (continuous_mul_const y)
    continuous_const).inter (isClosed_eq ((continuous_mul_const y).comp continuous_star)
    continuous_const)
  have := hx.isSelfAdjoint.isStarNormal
  exact (cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℝ) (s := S) f
    (show x ∈ S from ⟨hxy, by rwa [hx.isSelfAdjoint.star_eq]⟩)).1
private lemma mul_cfcₙ_eq_of_mul_eq {c e : A} (he0 : 0 ≤ e) (he1 : (e : A⁺¹) ≤ 1)
    (hce : c * e = c) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf0 : f 0 = 0)
    {C : ℝ} (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - f t) ^ 2 ≤ C * (1 - t)) : c * cfcₙ f e = c := by
  apply Unitization.inr_injective (R := ℂ); rw [Unitization.inr_mul]
  have he1_sa : IsSelfAdjoint (e : A⁺¹) := Unitization.isSelfAdjoint_inr.mpr he0.isSelfAdjoint
  let d : A⁺¹ := cfc (fun t : ℝ ↦ 1 - f t) (e : A⁺¹)
  have h1e : cfc (fun t : ℝ ↦ C * (1 - t)) (e : A⁺¹) = C • ((1 : A⁺¹) - (e : A⁺¹)) := by
    rw [show (fun t : ℝ ↦ C * (1 - t)) = fun t : ℝ ↦ C • (1 - t) from rfl, cfc_smul C
        (fun t : ℝ ↦ 1 - t) _ (continuousOn_const.sub continuousOn_id), cfc_sub (fun _ ↦ (1 : ℝ))
        (fun t : ℝ ↦ t) _ continuousOn_const continuousOn_id, cfc_const_one ℝ _ he1_sa,
      cfc_id' ℝ _ he1_sa]
  have hd_sq_le : d * d ≤ C • ((1 : A⁺¹) - (e : A⁺¹)) := by
    have hc1 : ContinuousOn (fun t : ℝ ↦ 1 - f t) (spectrum ℝ (e : A⁺¹)) :=
      continuousOn_const.sub hf_cont.continuousOn
    rw [← cfc_mul (fun t ↦ 1 - f t) (fun t ↦ 1 - f t) (e : A⁺¹) hc1 hc1, ← h1e]
    refine cfc_mono (fun t ht ↦ ?_) (hc1.mul hc1)
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
    simpa only [sq] using hle t (spectrum_inr_mem_Icc he0 he1 ht)
  have hcd : (c : A⁺¹) * d = 0 := by
    have h0 : ((c : A⁺¹) * d) * star ((c : A⁺¹) * d) = 0 := le_antisymm (by
      rw [star_mul, (IsSelfAdjoint.cfc : IsSelfAdjoint d).star_eq]
      simpa only [mul_assoc] using (star_right_conjugate_le_conjugate hd_sq_le (c : A⁺¹)).trans_eq
        (by rw [mul_smul_comm, smul_mul_assoc, mul_sub, mul_one, ← Unitization.inr_mul, hce,
          sub_self, zero_mul, smul_zero])) (mul_star_self_nonneg _)
    rw [← norm_eq_zero, ← sq_eq_zero_iff, sq, ← CStarRing.norm_self_mul_star, h0, norm_zero]
  exact (sub_eq_zero.mp <| by
    simpa [d, cfc_sub (fun _ ↦ (1 : ℝ)) f _ continuousOn_const hf_cont.continuousOn,
      cfc_const_one ℝ _ he1_sa, Unitization.real_cfcₙ_eq_cfc_inr e f hf0, mul_sub] using hcd).symm
/-- If `0 ≤ e ≤ 1` in `A⁺¹` and `c * e = c`, then `c * cfcₙ (gFn (2⁻¹)) e = c`. -/
theorem mul_cfcₙ_gFn_half_eq_of_mul_eq {c e : A} (he0 : 0 ≤ e) (he1 : (e : A⁺¹) ≤ 1)
    (hce : c * e = c) : c * cfcₙ (gFn (2⁻¹)) e = c := mul_cfcₙ_eq_of_mul_eq he0 he1 hce
  (continuous_gFn _) (gFn_zero _) fun _ ht ↦ one_sub_gFn_half_sq_le ht.2
/-- If `0 ≤ e ≤ 1` in `A⁺¹`, `0 ≤ δ < 1`, and `h * e = h`, then `h * cfcₙ (hFn δ) e = h`. -/
theorem mul_cfcₙ_hFn_eq_of_mul_eq {h e : A} (he0 : 0 ≤ e) (he1 : (e : A⁺¹) ≤ 1) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hhe : h * e = h) : h * cfcₙ (hFn δ) e = h :=
  mul_cfcₙ_eq_of_mul_eq he0 he1 hhe (continuous_hFn δ) (hFn_zero hδ0 hδ1) fun _ ht ↦
    one_sub_hFn_sq_le hδ1 ht.2
/-- Bounds for `g - cfcₙ (hFn δ) g` when `0 ≤ g ≤ 1` in `A⁺¹` and `0 ≤ δ < 1`. -/
theorem sub_cfcₙ_hFn_bounds {g : A} (hg0 : 0 ≤ g) (hg1 : (g : A⁺¹) ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    0 ≤ g - cfcₙ (hFn δ) g ∧ ((g - cfcₙ (hFn δ) g : A) : A⁺¹) ≤ algebraMap ℝ A⁺¹ δ ∧
      (g - cfcₙ (hFn δ) g) * (g - cfcₙ (hFn δ) g) ≤ δ • g := by
  have hgsa := hg0.isSelfAdjoint; have hs0 : (0 : ℝ) - hFn δ 0 = 0 := by simp [hFn_zero hδ0 hδ1]
  have hsc : Continuous (fun t : ℝ ↦ t - hFn δ t) := continuous_id.sub (continuous_hFn δ)
  have hsub_eq : g - cfcₙ (hFn δ) g = cfcₙ (fun t : ℝ ↦ t - hFn δ t) g := by
    nth_rw 1 [← cfcₙ_id ℝ g hgsa]; exact (cfcₙ_sub (id : ℝ → ℝ) (hFn δ) g continuousOn_id rfl
      (continuous_hFn δ).continuousOn (hFn_zero hδ0 hδ1)).symm
  have ht01 {t : ℝ} (ht : t ∈ quasispectrum ℝ g) :=
    spectrum_inr_mem_Icc hg0 hg1 (Unitization.quasispectrum_eq_spectrum_inr' ℝ ℂ g ▸ ht)
  refine ⟨hsub_eq ▸ cfcₙ_nonneg fun t ht ↦
    (sub_hFn_nonneg_and_le hδ0 hδ1 (ht01 ht).1 (ht01 ht).2).1, ?_, ?_⟩
  · rw [hsub_eq, Unitization.real_cfcₙ_eq_cfc_inr g _ hs0,
      ← cfc_const δ (g : A⁺¹) (Unitization.isSelfAdjoint_inr.mpr hgsa)]
    exact cfc_mono (fun t ht ↦ (sub_hFn_nonneg_and_le hδ0 hδ1 (spectrum_inr_mem_Icc hg0 hg1 ht).1
      (spectrum_inr_mem_Icc hg0 hg1 ht).2).2) hsc.continuousOn continuousOn_const
  · rw [hsub_eq, ← cfcₙ_mul (fun t : ℝ ↦ t - hFn δ t) _ g hsc.continuousOn hs0 hsc.continuousOn hs0]
    conv_rhs => rw [← cfcₙ_id ℝ g hgsa, ← cfcₙ_const_mul δ (id : ℝ → ℝ) g continuousOn_id rfl]
    refine cfcₙ_mono (fun t ht ↦ ?_) (hsc.mul hsc).continuousOn
      (continuous_const.mul continuous_id).continuousOn (by simp [hs0]) (by simp)
    simpa only [sq, id_eq] using sub_hFn_sq_le hδ0 hδ1 (ht01 ht).1 (ht01 ht).2
/-- Identity `(a : A⁺¹) * cfc (graveFFn δ) (a : A⁺¹) = ((cfcₙ (fFn δ) a : A) : A⁺¹)`. -/
theorem inr_mul_cfc_graveFFn {a : A} (ha : 0 ≤ a) {δ : ℝ} (hδ : 0 < δ) :
    (a : A⁺¹) * cfc (graveFFn δ) (a : A⁺¹) = ((cfcₙ (fFn δ) a : A) : A⁺¹) := by
  rw [Unitization.real_cfcₙ_eq_cfc_inr a (fFn δ) (fFn_zero δ)]
  nth_rw 1 [← cfc_id ℝ _ (Unitization.isSelfAdjoint_inr.mpr ha.isSelfAdjoint)]
  rw [← cfc_mul (id : ℝ → ℝ) _ _ continuousOn_id (continuous_graveFFn hδ).continuousOn]
  exact cfc_congr fun t ht ↦ mul_graveFFn_eq_fFn hδ
    (spectrum_nonneg_of_nonneg (Unitization.inr_nonneg a ha) ht)
private lemma add_le_one_of_mul_eq_zero {u v : A} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hu1 : (u : A⁺¹) ≤ 1) (hv1 : (v : A⁺¹) ≤ 1) (huv : u * v = 0) : ((u + v : A) : A⁺¹) ≤ 1 := by
  let u1 : A⁺¹ := u; let v1 : A⁺¹ := v
  have huv1 : u1 * v1 = 0 := by rw [← Unitization.inr_mul, huv, Unitization.inr_zero]
  have hvu1 : v1 * u1 = 0 := by
    simpa [u1, v1, star_mul, (Unitization.isSelfAdjoint_inr.mpr hu0.isSelfAdjoint).star_eq,
      (Unitization.isSelfAdjoint_inr.mpr hv0.isSelfAdjoint).star_eq] using congrArg star huv1
  have hnn := (show Commute (1 - u1) (1 - v1) by
    simp only [Commute, SemiconjBy, sub_mul, mul_sub, one_mul, mul_one, huv1, hvu1]
    abel).mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1)
  rw [show (1 - u1) * (1 - v1) = 1 - (u1 + v1) by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, huv1, sub_zero]; abel] at hnn
  rw [Unitization.inr_add]; exact sub_nonneg.mp hnn
end OrderedFunctionalCalculus
end FunctionalCalculusEstimates

/-! ### Lemma on Right Orthogonal Sequences -/
section RightOrthogonalSequences

open CStarAlgebra (weightLeftIdeal weightGNSMap WeightGNSSpace mem_weightLeftIdeal_iff
  norm_sq_weightGNSMap isClosed_nonneg)

private lemma operator_cauchy_schwarz_finset {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a : ℕ → A) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (F : Finset ℕ) :
    star (∑ n ∈ F, a n) * (∑ n ∈ F, a n) ≤
      (∑ n ∈ F, r n) • ∑ n ∈ F, (r n)⁻¹ • (star (a n) * a n) := by
  let v : ℕ → ℕ → A := fun m n ↦ Real.sqrt (r n / r m) • a m - Real.sqrt (r m / r n) • a n
  have hterm m n : star (v m n) * v m n = (r n / r m) • (star (a m) * a m) -
      star (a m) * a n - star (a n) * a m + (r m / r n) • (star (a n) * a n) := by
    have hcr : Real.sqrt (r n / r m) * Real.sqrt (r m / r n) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg (hr n).le (hr m).le),
        show r n / r m * (r m / r n) = 1 by field_simp [(hr m).ne', (hr n).ne'], Real.sqrt_one]
    simp only [v, star_sub, star_smul, star_trivial, sub_mul, mul_sub, smul_sub, smul_mul_assoc,
      mul_smul_comm, smul_smul, Real.mul_self_sqrt (div_nonneg (hr n).le (hr m).le),
      Real.mul_self_sqrt (div_nonneg (hr m).le (hr n).le), hcr, mul_comm (Real.sqrt (r m / r n)) _,
      one_smul]; abel
  have h1 : (∑ m ∈ F, ∑ n ∈ F, (r n / r m) • (star (a m) * a m)) =
      (∑ n ∈ F, r n) • ∑ m ∈ F, (r m)⁻¹ • (star (a m) * a m) := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← Finset.sum_smul, smul_smul, ← Finset.sum_div, div_eq_mul_inv]
  have h2 : (∑ m ∈ F, ∑ n ∈ F, star (a m) * a n) = star (∑ m ∈ F, a m) * ∑ n ∈ F, a n := by
    rw [star_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).symm
  have hsum_eq : (∑ m ∈ F, ∑ n ∈ F, star (v m n) * v m n) = (2 : ℝ) • ((∑ n ∈ F, r n) •
      ∑ n ∈ F, (r n)⁻¹ • (star (a n) * a n) - star (∑ n ∈ F, a n) * ∑ n ∈ F, a n) := by
    have h4 := Finset.sum_comm.trans h1; have h3 := Finset.sum_comm.trans h2
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3, h4, two_smul]; abel
  have hhalf := smul_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (hsum_eq ▸ Finset.sum_nonneg
    fun m _ ↦ Finset.sum_nonneg fun n _ ↦ star_mul_self_nonneg _)
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, sub_nonneg] at hhalf

/-- **Right orthogonal sequences** (`Lemma: Right orthogonal sequences`): if `φ` is a weight on
`A : Type u` preserving norm convergent positive sums on commutative $C^*$-subalgebras, and `(a n)`
in `weightLeftIdeal A φ hφ` satisfies `a m * star (a n) = 0` for `m ≠ n` with
`∑' n, (‖a n‖ + ‖Λ_φ(a n)‖) < ∞`, then `∑' n, a n ∈ weightLeftIdeal A φ hφ` and
`Λ_φ(∑' n, a n) = ∑' n, Λ_φ(a n)` unconditionally in `WeightGNSSpace A φ hφ`. -/
theorem right_orthogonal_series_mem_weightLeftIdeal
    {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    (hcomm : PreservesCommutativeNormSums A φ)
    {a : ℕ → A} (ha : ∀ n, a n ∈ CStarAlgebra.weightLeftIdeal A φ hφ)
    (horth : ∀ m n, m ≠ n → a m * star (a n) = 0)
    (hsum : Summable (fun n ↦ ‖a n‖ + ‖CStarAlgebra.weightGNSMap A φ hφ ⟨a n, ha n⟩‖)) :
    ∃ hs : (∑' n, a n) ∈ CStarAlgebra.weightLeftIdeal A φ hφ,
      HasSum (fun n ↦ CStarAlgebra.weightGNSMap A φ hφ ⟨a n, ha n⟩)
        (CStarAlgebra.weightGNSMap A φ hφ ⟨∑' n, a n, hs⟩) ∧
      CStarAlgebra.weightGNSMap A φ hφ ⟨∑' n, a n, hs⟩ =
        ∑' n, CStarAlgebra.weightGNSMap A φ hφ ⟨a n, ha n⟩ := by
  let N := weightLeftIdeal A φ hφ; let Λ := weightGNSMap A φ hφ
  let gns : ℕ → WeightGNSSpace A φ hφ := fun n ↦ Λ ⟨a n, ha n⟩
  let r : ℕ → ℝ := fun n ↦ ‖a n‖ + ‖gns n‖ + (2 : ℝ)⁻¹ ^ (n + 1)
  have hr_pos n : 0 < r n := by dsimp [r]; positivity
  have hsum_a : Summable (fun n ↦ ‖a n‖) :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)
  have hsum_g : Summable (fun n ↦ ‖gns n‖) :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ le_add_of_nonneg_left (norm_nonneg _)
  have hsum_r : Summable r := hsum.add <| (summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left _ |>.congr fun n ↦ by rw [pow_succ']
  let b : ℕ → A := fun n ↦ (r n)⁻¹ • (star (a n) * a n)
  have hb_nn n : 0 ≤ b n := smul_nonneg (inv_nonneg.mpr (hr_pos n).le) (star_mul_self_nonneg _)
  have hb_comm i j : Commute (b i) (b j) := by
    rcases eq_or_ne i j with rfl | hij; · rfl
    have hor p q (hpq : p ≠ q) : b p * b q = 0 := by
      simp only [b, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      rw [← mul_assoc (a p), horth p q hpq, zero_mul, mul_zero, smul_zero]
    exact (hor i j hij).trans (hor j i hij.symm).symm
  have hsum_b : Summable (fun n ↦ ‖b n‖) := hsum_a.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos n).le),
        CStarRing.norm_star_mul_self, ← sq, show (r n)⁻¹ * ‖a n‖ ^ 2 = ‖a n‖ * (‖a n‖ / r n) by
        ring]
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hr_pos n)).mpr
        ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))))
  let C := (NonUnitalStarAlgebra.adjoin ℂ (Set.range b)).topologicalClosure
  have hCc : IsClosed (C : Set A) := NonUnitalStarSubalgebra.isClosed_topologicalClosure _
  have : IsMulCommutative (NonUnitalStarAlgebra.adjoin ℂ (Set.range b)) :=
    NonUnitalStarAlgebra.isMulCommutative_adjoin ℂ
      (by rintro _ ⟨n, rfl⟩; exact (hb_nn n).isSelfAdjoint.isStarNormal)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hb_comm i j)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; rw [(hb_nn j).isSelfAdjoint.star_eq]; exact hb_comm i j)
  have hb_mem n : b n ∈ C := NonUnitalStarSubalgebra.le_topologicalClosure _
    (NonUnitalStarAlgebra.subset_adjoin ℂ (Set.range b) ⟨n, rfl⟩)
  have hφ_b_le n : φ (b n) ≤ ENNReal.ofReal ‖gns n‖ := by
    have hp := hr_pos n
    rw [hφ.smul_real (inv_nonneg.mpr hp.le) (star_mul_self_nonneg _), show φ (star (a n) * a n) =
      ENNReal.ofReal (‖gns n‖ ^ 2) by dsimp [gns]; rw [norm_sq_weightGNSMap hφ ⟨a n, ha n⟩,
        ENNReal.ofReal_toReal (mem_weightLeftIdeal_iff.mp (ha n)).ne], ← ENNReal.ofReal_mul
        (inv_nonneg.mpr hp.le), show (r n)⁻¹ * ‖gns n‖ ^ 2 = ‖gns n‖ * (‖gns n‖ / r n) by ring]
    exact ENNReal.ofReal_le_ofReal <| mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hp).mpr
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))))
  have htail m : φ (star (∑' k, a (k + m)) * (∑' k, a (k + m))) ≤
      ENNReal.ofReal (∑' k, r (k + m)) * ENNReal.ofReal (∑' k, ‖gns (k + m)‖) := by
    have hsum_am := (summable_nat_add_iff m).mpr (Summable.of_norm hsum_a)
    have hbt := ((summable_nat_add_iff m).mpr (Summable.of_norm hsum_b)).hasSum.tendsto_sum_nat
    have hcs : star (∑' k, a (k + m)) * (∑' k, a (k + m)) ≤
        (∑' k, r (k + m)) • ∑' k, b (k + m) := by
      rw [← sub_nonneg]; exact isClosed_nonneg.mem_of_tendsto ((((summable_nat_add_iff m).mpr
        hsum_r).hasSum.tendsto_sum_nat.smul hbt).sub (hsum_am.hasSum.tendsto_sum_nat.star.mul
        hsum_am.hasSum.tendsto_sum_nat)) (Eventually.of_forall fun N ↦ sub_nonneg.mpr <|
        operator_cauchy_schwarz_finset _ (fun k ↦ hr_pos (k + m)) (Finset.range N))
    have hbm_nn : 0 ≤ ∑' k, b (k + m) := isClosed_nonneg.mem_of_tendsto hbt
      (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hb_nn _)
    have hbmC_has : HasSum (fun k ↦ (⟨b (k + m), hb_mem (k + m)⟩ : C)) ⟨∑' k, b (k + m),
        hCc.mem_of_tendsto hbt (Eventually.of_forall fun _ ↦ C.sum_mem fun _ _ ↦ hb_mem _)⟩ := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm (f := fun k ↦ (⟨b (k + m), hb_mem (k + m)⟩ : C))
        ((summable_nat_add_iff m).mpr hsum_b), IsInducing.subtypeVal.tendsto_nhds_iff]
      simpa [Function.comp_def] using hbt
    refine (hφ.mono (star_mul_self_nonneg _) hcs).trans ((hφ.smul_real
      (tsum_nonneg fun k ↦ (hr_pos (k + m)).le) hbm_nn).trans_le ?_)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ norm_nonneg _)
      ((summable_nat_add_iff m).mpr hsum_g)]
    exact mul_le_mul_right (((@hcomm C hCc
      (NonUnitalStarSubalgebra.isMulCommutative_topologicalClosure _)).map_hasSum hφ.map_zero
      (fun k ↦ Subtype.coe_le_coe.mpr (hb_nn (k + m))) (Subtype.coe_le_coe.mpr hbm_nn)
      hbmC_has).trans_le (tsum_le_tsum fun k ↦ hφ_b_le _)) _
  have hs : (∑' n, a n) ∈ N := mem_weightLeftIdeal_iff.mpr <| by
    simpa only [add_zero] using
      (htail 0).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have h_hasSum : HasSum gns (Λ ⟨∑' n, a n, hs⟩) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_g, tendsto_iff_norm_sub_tendsto_zero]
    have hbd m : ‖∑ n ∈ Finset.range m, gns n - Λ ⟨∑' n, a n, hs⟩‖ ^ 2 ≤
        (∑' k, r (k + m)) * ∑' k, ‖gns (k + m)‖ := by
      let s : N := ⟨∑' n, a n, hs⟩; let sm : N := ∑ n ∈ Finset.range m, ⟨a n, ha n⟩
      have hd_v : (s - sm).1 = ∑' k, a (k + m) := by
        rw [Submodule.coe_sub, Submodule.coe_sum]; simp only [s]
        rw [← (Summable.of_norm hsum_a).sum_add_tsum_nat_add m, add_sub_cancel_left]
      rw [show ∑ n ∈ Finset.range m, gns n - Λ s = -Λ (s - sm) by
        rw [map_sub, neg_sub, show Λ sm = ∑ n ∈ Finset.range m, gns n by simp [sm, gns]],
        norm_neg, norm_sq_weightGNSMap hφ (s - sm), hd_v]
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ (hr_pos (k + m)).le),
        ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ norm_nonneg _)] using ENNReal.toReal_mono
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne (htail m)
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (squeeze_zero (fun _ ↦ sq_nonneg _) hbd
        (by simpa using (tendsto_sum_nat_add r).mul (tendsto_sum_nat_add fun n ↦ ‖gns n‖)))
  exact ⟨hs, h_hasSum, h_hasSum.tsum_eq.symm⟩
end RightOrthogonalSequences

/-! ### Closability of the Semi-Cyclic GNS Map -/
section WeightGNSClosability

open CStarAlgebra (weightLeftIdeal weightGNSMap WeightGNSSpace mem_weightLeftIdeal_iff
  norm_sq_weightGNSMap le_norm_sq_mul_weightLeftIdeal mul_mem_weightLeftIdeal)

private lemma cfcₙ_mem_weightLeftIdeal_of_le_mul {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    {e : A} (he : e ∈ weightLeftIdeal A φ hφ) (he0 : 0 ≤ e) {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : f 0 = 0) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ t, 0 ≤ t → f t ^ 2 ≤ C * t ^ 2) :
    cfcₙ f e ∈ weightLeftIdeal A φ hφ := by
  rw [mem_weightLeftIdeal_iff]; refine ((hφ.mono (star_mul_self_nonneg _) ?_).trans_eq
    (hφ.smul_real hC (star_mul_self_nonneg e))).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mem_weightLeftIdeal_iff.mp he))
  rw [(IsSelfAdjoint.cfcₙ (R := ℝ) (f := f) (a := e)).star_eq, he0.isSelfAdjoint.star_eq,
    ← cfcₙ_mul f f e hf.continuousOn hf0 hf.continuousOn hf0]
  conv_rhs => rw [← cfcₙ_id ℝ e he0.isSelfAdjoint, ← cfcₙ_mul (id : ℝ → ℝ) id e
    continuousOn_id rfl continuousOn_id rfl, ← cfcₙ_const_mul C (fun t : ℝ ↦ id t * id t) e
    (continuous_id.mul continuous_id).continuousOn (by simp)]
  refine cfcₙ_mono (fun t ht ↦ ?_) (hf.mul hf).continuousOn
    (continuous_const.mul (continuous_id.mul continuous_id)).continuousOn (by simp [hf0]) (by simp)
  simpa only [sq, id_eq] using hle t (quasispectrum_nonneg_of_nonneg e he0 t ht)

private lemma exists_geom_gFn_approx_elem {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    (hcomm : PreservesCommutativeNormSums A φ) {b : A} (hb : b ∈ weightLeftIdeal A φ hφ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (hc : b * cfcₙ (gFn δ) (star b * b) ∈ weightLeftIdeal A φ hφ), 0 < δ ∧
      ‖b * cfcₙ (gFn δ) (star b * b) - b‖ < ε ∧ ‖weightGNSMap A φ hφ
        ⟨b * cfcₙ (gFn δ) (star b * b), hc⟩ - weightGNSMap A φ hφ ⟨b, hb⟩‖ < ε := by
  let N := weightLeftIdeal A φ hφ; let Λ := weightGNSMap A φ hφ
  let y : A := star b * b; have hy0 : 0 ≤ y := star_mul_self_nonneg b
  have hyf : φ y < ⊤ := mem_weightLeftIdeal_iff.mp hb
  have hp_nn m : 0 ≤ cfcₙ (geomPoly m) y :=
    cfcₙ_nonneg fun t ht ↦ (geomPoly_bounds m (quasispectrum_nonneg_of_nonneg y hy0 t ht)).1
  have hp_le m : cfcₙ (geomPoly m) y ≤ y := by
    nth_rw 2 [← cfcₙ_id ℝ y hy0.isSelfAdjoint]
    exact cfcₙ_mono (fun t ht ↦ (geomPoly_bounds m (quasispectrum_nonneg_of_nonneg y hy0 t
      ht)).2.2.1) (geomPoly_cont m).continuousOn continuousOn_id (geomPoly_zero m) rfl
  have hnorm_sub m : ‖y - cfcₙ (geomPoly m) y‖ ≤ (2 : ℝ)⁻¹ ^ m := by
    rw [show y - cfcₙ (geomPoly m) y = cfcₙ (fun t ↦ t - geomPoly m t) y by
      nth_rw 1 [← cfcₙ_id ℝ y hy0.isSelfAdjoint]
      exact (cfcₙ_sub (id : ℝ → ℝ) _ y continuousOn_id rfl (geomPoly_cont m).continuousOn
        (geomPoly_zero m)).symm]
    exact norm_cfcₙ_le fun t ht ↦ by
      have hbd := geomPoly_bounds m (quasispectrum_nonneg_of_nonneg y hy0 t ht)
      exact (Real.norm_of_nonneg (sub_nonneg.mpr hbd.2.2.1)).trans_le hbd.2.2.2
  let C := NonUnitalStarAlgebra.elemental ℂ y; have := hy0.isSelfAdjoint.isStarNormal
  have hyC := NonUnitalStarAlgebra.elemental.self_mem ℂ y
  have : IsClosed (C : Set A) := NonUnitalStarAlgebra.elemental.isClosed ℂ y
  have hcm k : cfcₙ (geomPoly k) y ∈ C := cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := C) (geomPoly k) hyC
  let q : ℕ → A := fun
    | 0 => cfcₙ (geomPoly 0) y | m + 1 => cfcₙ (geomPoly (m + 1)) y - cfcₙ (geomPoly m) y
  have hq_nn : ∀ k, 0 ≤ q k | 0 => hp_nn 0 | m + 1 => sub_nonneg.mpr (cfcₙ_mono (fun t ht ↦
    (geomPoly_bounds m (quasispectrum_nonneg_of_nonneg y hy0 t ht)).2.1)
    (geomPoly_cont m).continuousOn (geomPoly_cont (m + 1)).continuousOn (geomPoly_zero m)
    (geomPoly_zero (m + 1)))
  have hq_mem : ∀ k, q k ∈ C | 0 => hcm 0 | m + 1 => C.sub_mem (hcm (m + 1)) (hcm m)
  have hq_sum k : ∑ i ∈ Finset.range (k + 1), q i = cfcₙ (geomPoly k) y := by
    induction k with | zero => simp [q] | succ k ih => rw [Finset.sum_range_succ, ih]; simp [q]
  have hq_norm : Summable (fun k ↦ ‖q k‖) := (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun m ↦ (CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_le_sub_right
      (hp_le (m + 1)) _) (hq_nn (m + 1))).trans (hnorm_sub m)) (summable_geometric_of_lt_one
        (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
  have hqC_has : HasSum (fun k ↦ (⟨q k, hq_mem k⟩ : C)) ⟨y, hyC⟩ := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm (f := fun k ↦ (⟨q k, hq_mem k⟩ : C)) hq_norm,
      IsInducing.subtypeVal.tendsto_nhds_iff]
    refine (tendsto_add_atTop_iff_nat 1).mp ((tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun k ↦ norm_sub_rev (cfcₙ (geomPoly k) y) y ▸ hnorm_sub k)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).congr fun k ↦ by
      simpa using (hq_sum k).symm)
  have hp_t : Tendsto (fun k ↦ φ (cfcₙ (geomPoly k) y)) atTop (𝓝 (φ y)) :=
    ((tendsto_add_atTop_iff_nat 1).mpr ((@hcomm C (NonUnitalStarAlgebra.elemental.isClosed ℂ y)
      (NonUnitalStarAlgebra.elemental.isMulCommutative ℂ y)).map_hasSum hφ.map_zero
      (fun k ↦ Subtype.coe_le_coe.mpr (hq_nn k)) (Subtype.coe_le_coe.mpr hy0) hqC_has ▸
      CompleteLattice.summable.hasSum.tendsto_sum_nat)).congr fun k ↦ by
        rw [← hφ.map_sum (Finset.range (k + 1)) q fun i _ ↦ hq_nn i, hq_sum k]
  have hsub_t : Tendsto (fun k ↦ (φ (y - cfcₙ (geomPoly k) y)).toReal) atTop (𝓝 0) :=
    sub_self (φ y).toReal ▸ ((tendsto_const_nhds.sub ((ENNReal.continuousAt_toReal
      hyf.ne).tendsto.comp hp_t)).congr' <| Eventually.of_forall fun k ↦ by
      have hr := congrArg ENNReal.toReal (hφ.map_add (hp_nn k) (sub_nonneg.mpr (hp_le k)))
      rw [add_sub_cancel, ENNReal.toReal_add ((hφ.mono (hp_nn k) (hp_le k)).trans_lt hyf).ne
        ((hφ.mono (sub_nonneg.mpr (hp_le k)) (sub_le_self y (hp_nn k))).trans_lt hyf).ne] at hr
      dsimp only [Function.comp_apply]; linarith)
  obtain ⟨k, hk_p, hk_φ⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
    (by norm_num) (by norm_num)).eventually (Iio_mem_nhds (sq_pos_of_pos hε))).and
      (hsub_t.eventually (Iio_mem_nhds (sq_pos_of_pos hε))) |>.exists
  let δ : ℝ := (2 : ℝ)⁻¹ ^ (k + 1); let c : A := b * cfcₙ (gFn δ) y
  have hδ : 0 < δ := by positivity
  have hc_mem : c ∈ N := mul_mem_weightLeftIdeal hφ b <| cfcₙ_mem_weightLeftIdeal_of_le_mul hφ
    (mul_mem_weightLeftIdeal hφ (star b) hb) hy0 (continuous_gFn δ) (gFn_zero δ) (C := (δ⁻¹) ^ 2)
    (sq_nonneg _) fun t ht ↦ ((sq_le_sq₀ (gFn_nonneg _ _) (div_nonneg ht hδ.le)).mpr
      ((gFn_le_fFn hδ).trans (fFn_le_div hδ ht))).trans_eq (by ring)
  have hbc : star (b - c) * (b - c) = y - cfcₙ (geomPoly k) y := by
    apply Unitization.inr_injective (R := ℂ)
    have hysa : IsSelfAdjoint (y : A⁺¹) := Unitization.isSelfAdjoint_inr.mpr hy0.isSelfAdjoint
    let f := fun t : ℝ ↦ 1 - gFn δ t
    have hf_c : Continuous f := continuous_const.sub (continuous_gFn δ)
    have hbi : ((b - c : A) : A⁺¹) = (b : A⁺¹) * cfc f (y : A⁺¹) := by
      rw [Unitization.inr_sub, cfc_sub (fun _ ↦ (1 : ℝ)) (gFn δ) _ continuousOn_const
        (continuous_gFn δ).continuousOn, cfc_const_one ℝ _ hysa, mul_sub, mul_one,
        ← Unitization.real_cfcₙ_eq_cfc_inr y _ (gFn_zero δ), ← Unitization.inr_mul]
    rw [Unitization.inr_mul, Unitization.inr_star, hbi, star_mul,
      (IsSelfAdjoint.cfc : IsSelfAdjoint (cfc f (y : A⁺¹))).star_eq, mul_assoc,
      ← mul_assoc (star (b : A⁺¹)), ← Unitization.inr_star, ← Unitization.inr_mul, ← mul_assoc]
    nth_rw 2 [← cfc_id' ℝ (y : A⁺¹) hysa]
    rw [← cfc_mul f (fun t ↦ t) _ hf_c.continuousOn continuousOn_id, ← cfc_mul
        (fun t ↦ f t * t) f _ (hf_c.mul continuous_id).continuousOn hf_c.continuousOn,
      cfc_congr (g := fun t ↦ t - geomPoly k t) fun t _ ↦ by dsimp [f, geomPoly, δ]; ring,
      cfc_sub (fun t : ℝ ↦ t) (geomPoly k) (y : A⁺¹) continuousOn_id
        (geomPoly_cont k).continuousOn, cfc_id' ℝ _ hysa,
      ← Unitization.real_cfcₙ_eq_cfc_inr y _ (geomPoly_zero k), Unitization.inr_sub]
  refine ⟨δ, hc_mem, hδ, (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_,
    (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_⟩
  · rw [norm_sub_rev, sq, ← CStarRing.norm_star_mul_self, hbc]; exact (hnorm_sub k).trans_lt hk_p
  · rw [norm_sub_rev, show Λ ⟨b, hb⟩ - Λ ⟨c, hc_mem⟩ = Λ ⟨b - c, N.sub_mem hb hc_mem⟩ from
      (map_sub _ _ _).symm, norm_sq_weightGNSMap hφ, hbc]; exact hk_φ

private lemma exists_closability_step {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    (hcomm : PreservesCommutativeNormSums A φ) {a : ℕ → A} (ha : ∀ m, a m ∈ weightLeftIdeal A φ hφ)
    (ha_lim : Tendsto a atTop (𝓝 0)) {ξ : WeightGNSSpace A φ hφ}
    (hξ_lim : Tendsto (fun m ↦ weightGNSMap A φ hφ ⟨a m, ha m⟩) atTop (𝓝 ξ))
    (n : ℕ) (e : weightLeftIdeal A φ hφ) (he0 : 0 ≤ e.1) (he1 : (e.1 : A⁺¹) ≤ 1) :
    ∃ (cNext eNext : weightLeftIdeal A φ hφ), 0 ≤ eNext.1 ∧ (eNext.1 : A⁺¹) ≤ 1 ∧
      cNext.1 * eNext.1 = cNext.1 ∧
      (∀ x : A, x * e.1 = x → x * eNext.1 = x ∧ x * star cNext.1 = 0) ∧
      ‖cNext.1‖ + ‖weightGNSMap A φ hφ cNext - ξ‖ < (2 : ℝ)⁻¹ ^ (n + 1) := by
  let N := weightLeftIdeal A φ hφ; let Λ := weightGNSMap A φ hφ
  let f_e := cfcₙ (fFn (2⁻¹)) e.1; let g_e := cfcₙ (gFn (2⁻¹)) e.1
  have hf_mem : f_e ∈ N := cfcₙ_mem_weightLeftIdeal_of_le_mul hφ e.2 he0 (continuous_fFn _)
    (fFn_zero _) (C := 4) (by norm_num) fun t ht ↦ ((sq_le_sq₀ (fFn_nonneg _ _)
      (by positivity)).mpr (fFn_le_div (by norm_num) ht)).trans_eq (by ring)
  have hg_mem : g_e ∈ N := cfcₙ_mem_weightLeftIdeal_of_le_mul hφ e.2 he0 (continuous_gFn _)
    (gFn_zero _) (C := 4) (by norm_num) fun t ht ↦ ((sq_le_sq₀ (gFn_nonneg _ _) (by positivity)).mpr
      ((gFn_le_fFn (by norm_num)).trans (fFn_le_div (by norm_num) ht))).trans_eq (by ring)
  let fw : N := ⟨f_e, hf_mem⟩; let ε : ℝ := (5 + ‖Λ fw‖)⁻¹ * (2 : ℝ)⁻¹ ^ (n + 1)
  have hdp : 0 < 5 + ‖Λ fw‖ := by linarith [norm_nonneg (Λ fw)]
  have hε : 0 < ε := mul_pos (inv_pos.mpr hdp) (by positivity)
  obtain ⟨m, hm_a, hm_ξ⟩ :=
    ((tendsto_zero_iff_norm_tendsto_zero.mp ha_lim).eventually (Iio_mem_nhds hε)).and
      ((tendsto_iff_norm_sub_tendsto_zero.mp hξ_lim).eventually (Iio_mem_nhds hε)) |>.exists
  let a' := a m; let b := a' - a' * f_e
  have hb_mem : b ∈ N := N.sub_mem (ha m) (mul_mem_weightLeftIdeal hφ a' hf_mem)
  have hb_sub_a : ‖b - a'‖ < ε := by
    rw [show b - a' = -(a' * f_e) by dsimp [b]; abel, norm_neg]
    exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) (norm_cfcₙ_le
      fun _ _ ↦ by rw [Real.norm_of_nonneg (fFn_nonneg _ _)]; exact fFn_le_one _ _)).trans_lt
      hm_a)
  have hΛb_sub : ‖Λ ⟨b, hb_mem⟩ - Λ ⟨a', ha m⟩‖ ≤ ε * ‖Λ fw‖ := by
    let p : N := ⟨a' * f_e, mul_mem_weightLeftIdeal hφ a' hf_mem⟩
    rw [← map_sub, show (⟨b, hb_mem⟩ : N) - ⟨a', ha m⟩ = -p by ext; dsimp [b, p]; abel,
      map_neg, norm_neg, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε.le (norm_nonneg _)), mul_pow]
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (mem_weightLeftIdeal_iff.mp hf_mem).ne) (le_norm_sq_mul_weightLeftIdeal hφ a' f_e)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← norm_sq_weightGNSMap hφ p,
      ← norm_sq_weightGNSMap hφ fw] at hto
    exact hto.trans (mul_le_mul_of_nonneg_right
      ((sq_lt_sq₀ (norm_nonneg _) hε.le).mpr hm_a).le (sq_nonneg _))
  obtain ⟨δ, hc_mem, hδ, hc_sub_b, hΛc_sub⟩ := exists_geom_gFn_approx_elem hφ hcomm hb_mem hε
  let y := star b * b; let c := b * cfcₙ (gFn δ) y; have hy0 : 0 ≤ y := star_mul_self_nonneg b
  have hy_ge : y * g_e = 0 := by
    dsimp [y]; rw [mul_assoc, sub_mul_cfcₙ_fFn_mul_cfcₙ_gFn (by norm_num) a' e.1, mul_zero]
  have hsum_c : ‖c‖ + ‖Λ ⟨c, hc_mem⟩ - ξ‖ < (2 : ℝ)⁻¹ ^ (n + 1) := by
    have : (5 + ‖Λ fw‖) * ε = (2 : ℝ)⁻¹ ^ (n + 1) := by dsimp [ε]; field_simp [hdp.ne']
    linarith [sub_add_cancel c b ▸ norm_add_le (c - b) b, sub_add_cancel b a' ▸
      norm_add_le (b - a') a', norm_sub_le_norm_sub_add_norm_sub (Λ ⟨c, hc_mem⟩) (Λ ⟨b, hb_mem⟩) ξ,
      norm_sub_le_norm_sub_add_norm_sub (Λ ⟨b, hb_mem⟩) (Λ ⟨a', ha m⟩) ξ]
  let f_y := cfcₙ (fFn δ) y
  have hf_y_mem : f_y ∈ N := cfcₙ_mem_weightLeftIdeal_of_le_mul hφ
    (mul_mem_weightLeftIdeal hφ (star b) hb_mem) hy0 (continuous_fFn δ) (fFn_zero δ)
    (C := (δ⁻¹) ^ 2) (sq_nonneg _) fun t ht ↦
      ((sq_le_sq₀ (fFn_nonneg δ t) (div_nonneg ht hδ.le)).mpr (fFn_le_div hδ ht)).trans_eq (by ring)
  have hf_y_ge : f_y * g_e = 0 := cfcₙ_mul_eq_zero_of_mul_eq_zero hy0 hy_ge (fFn δ)
  have hc_ge : c * g_e = 0 := by
    dsimp [c]; rw [mul_assoc, cfcₙ_mul_eq_zero_of_mul_eq_zero hy0 hy_ge (gFn δ), mul_zero]
  have hge_star {u : A} (hu : u * g_e = 0) : g_e * star u = 0 := by
    simpa [g_e, star_mul, (cfcₙ_gFn_nonneg (2⁻¹) e.1).isSelfAdjoint.star_eq] using congrArg star hu
  refine ⟨⟨c, hc_mem⟩, ⟨f_y + g_e, N.add_mem hf_y_mem hg_mem⟩, add_nonneg (cfcₙ_fFn_nonneg δ y)
    (cfcₙ_gFn_nonneg (2⁻¹) e.1), add_le_one_of_mul_eq_zero (cfcₙ_fFn_nonneg δ y)
    (cfcₙ_gFn_nonneg (2⁻¹) e.1) (cfcₙ_fFn_le_one δ y) (cfcₙ_gFn_le_one (2⁻¹) e.1) hf_y_ge, ?_,
    fun x hx ↦ ?_, hsum_c⟩
  · rw [mul_add, mul_assoc, cfcₙ_gFn_mul_cfcₙ_fFn hδ y, hc_ge, add_zero]
  · have hx_ge := mul_cfcₙ_gFn_half_eq_of_mul_eq he0 he1 hx
    exact ⟨by rw [mul_add]; nth_rw 1 [← hx_ge]; rw [mul_assoc, (by simpa [f_y,
        (cfcₙ_fFn_nonneg δ y).isSelfAdjoint.star_eq] using hge_star hf_y_ge : g_e * f_y = 0),
      mul_zero, zero_add, hx_ge], by rw [← hx_ge, mul_assoc, hge_star hc_ge, mul_zero]⟩

private lemma exists_closability_seq {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    (hcomm : PreservesCommutativeNormSums A φ) {a : ℕ → A} (ha : ∀ m, a m ∈ weightLeftIdeal A φ hφ)
    (ha_lim : Tendsto a atTop (𝓝 0)) {ξ : WeightGNSSpace A φ hφ}
    (hξ_lim : Tendsto (fun m ↦ weightGNSMap A φ hφ ⟨a m, ha m⟩) atTop (𝓝 ξ)) :
    ∃ c : ℕ → weightLeftIdeal A φ hφ, c 0 = 0 ∧ (∀ m n, m ≠ n → (c m).1 * star (c n).1 = 0) ∧
      (∀ n, 1 ≤ n → ‖(c n).1‖ + ‖weightGNSMap A φ hφ (c n) - ξ‖ < (2 : ℝ)⁻¹ ^ n) := by
  classical
  let N := weightLeftIdeal A φ hφ
  let Step := {p : N × N // 0 ≤ p.2.1 ∧ (p.2.1 : A⁺¹) ≤ 1 ∧ p.1.1 * p.2.1 = p.1.1}
  let step n (p : Step) := exists_closability_step hφ hcomm ha ha_lim hξ_lim n p.1.2 p.2.1 p.2.2.1
  let seq : ℕ → Step := Nat.rec ⟨(0, 0), le_rfl, by simp, by simp⟩ fun n prev ↦
    let h := step n prev; ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.1⟩
  let c : ℕ → N := fun n ↦ (seq n).1.1; let e : ℕ → N := fun n ↦ (seq n).1.2
  have hst n := (step n (seq n)).choose_spec.choose_spec.2.2.2
  have hce {i n : ℕ} (hin : i ≤ n) : (c i).1 * (e n).1 = (c i).1 := by
    induction n with
    | zero => obtain rfl := Nat.le_zero.mp hin; exact (seq 0).2.2.2
    | succ k ih => exact (Nat.lt_or_eq_of_le hin).elim (fun h ↦ ((hst k).1 (c i).1
      (ih (Nat.lt_succ_iff.mp h))).1) fun h ↦ by subst h; exact (seq (k + 1)).2.2.2
  have hor {i j : ℕ} (hij : i < j) : (c i).1 * star (c j).1 = 0 := by
    cases j with | zero => omega | succ k => exact ((hst k).1 _ (hce (Nat.lt_succ_iff.mp hij))).2
  refine ⟨c, rfl, fun m n hmn ↦ (ne_iff_lt_or_gt.mp hmn).elim hor fun h ↦ by
    simpa [star_mul] using congrArg star (hor h), fun n hn ↦ by
    cases n with | zero => omega | succ k => exact (hst k).2⟩

/-- **Closability of $\Lambda_\varphi$** (`cnw.tex:154-203`): if `φ` is a weight on `A : Type u`
preserving norm convergent positive sums on commutative $C^*$-subalgebras, and `(a m)` in
`weightLeftIdeal A φ hφ` satisfies `a m → 0` in norm and `Λ_φ(a m) → ξ` in `WeightGNSSpace A φ hφ`,
then `ξ = 0`. -/
theorem weightGNSMap_closable_of_preservesCommutativeNormSums
    {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ) (hcomm : PreservesCommutativeNormSums A φ)
    {a : ℕ → A} (ha : ∀ m, a m ∈ CStarAlgebra.weightLeftIdeal A φ hφ)
    (ha_lim : Tendsto a atTop (𝓝 0)) {ξ : CStarAlgebra.WeightGNSSpace A φ hφ}
    (hξ_lim : Tendsto (fun m ↦ CStarAlgebra.weightGNSMap A φ hφ ⟨a m, ha m⟩) atTop (𝓝 ξ)) :
    ξ = 0 := by
  let N := weightLeftIdeal A φ hφ; let Λ := weightGNSMap A φ hφ
  obtain ⟨c, hc0, hc_orth, hc_bound⟩ := exists_closability_seq hφ hcomm ha ha_lim hξ_lim
  let d₁ : ℕ → N := fun n ↦ c (2 * n + 2) - c (2 * n + 1)
  let d₂ : ℕ → N := fun n ↦ c (2 * n + 1) - c (2 * n)
  have hd_orth k m n (hmn : m ≠ n) : (c (2 * m + k + 1) - c (2 * m + k)).1 *
      star (c (2 * n + k + 1) - c (2 * n + k)).1 = 0 := by
    rw [Submodule.coe_sub, Submodule.coe_sub, star_sub, sub_mul, mul_sub, mul_sub, hc_orth _ _
      (by omega), hc_orth _ _ (by omega), hc_orth _ _ (by omega), hc_orth _ _ (by omega)]; simp
  have hd_step k : Summable (fun n ↦ ‖(c (2 * n + k + 1) - c (2 * n + k)).1‖ +
      ‖Λ (c (2 * n + k + 1) - c (2 * n + k))‖) := by
    rw [← summable_nat_add_iff 1]; refine Summable.of_nonneg_of_le (fun _ ↦ add_nonneg
      (norm_nonneg _) (norm_nonneg _)) (fun n ↦ ?_) ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left 2)
    let j := 2 * (n + 1) + k
    change ‖(c (j + 1) - c j).1‖ + ‖Λ (c (j + 1) - c j)‖ ≤ 2 * (2 : ℝ)⁻¹ ^ n
    have h1 : ‖(c (j + 1) - c j).1‖ ≤ ‖(c (j + 1)).1‖ + ‖(c j).1‖ := norm_sub_le _ _
    have h2 : ‖Λ (c (j + 1) - c j)‖ ≤ ‖Λ (c (j + 1)) - ξ‖ + ‖Λ (c j) - ξ‖ := by
      rw [map_sub, ← sub_sub_sub_cancel_right _ _ ξ]; exact norm_sub_le _ _
    linarith [h1, h2, hc_bound (j + 1) (by omega), hc_bound j (by omega),
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (by omega : n ≤ j + 1),
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (by omega : n ≤ j)]
  obtain ⟨hs₁, hhas₁, htsum₁⟩ := right_orthogonal_series_mem_weightLeftIdeal hφ hcomm
    (fun n ↦ (d₁ n).2) (fun m n ↦ hd_orth 1 m n) (hd_step 1)
  obtain ⟨hs₂, hhas₂, htsum₂⟩ := right_orthogonal_series_mem_weightLeftIdeal hφ hcomm
    (fun n ↦ (d₂ n).2) (fun m n ↦ hd_orth 0 m n) (hd_step 0)
  have hsum_d k := Summable.of_norm <| (hd_step k).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)
  have hsum_eq {E : Type u} [NormedAddCommGroup E] (f : ℕ → E) (hf0 : f 0 = 0) {L : E}
      (hf_bd : ∀ N, 1 ≤ N → ‖f (2 * N) - L‖ ≤ (2 : ℝ)⁻¹ ^ (2 * N))
      (h1 : Summable fun n ↦ f (2 * n + 2) - f (2 * n + 1))
      (h2 : Summable fun n ↦ f (2 * n + 1) - f (2 * n)) :
      (∑' n, (f (2 * n + 2) - f (2 * n + 1))) + (∑' n, (f (2 * n + 1) - f (2 * n))) = L := by
    have ht := h1.hasSum.tendsto_sum_nat.add h2.hasSum.tendsto_sum_nat
    simp_rw [← Finset.sum_add_distrib, show ∀ n, (f (2 * n + 2) - f (2 * n + 1)) +
      (f (2 * n + 1) - f (2 * n)) = f (2 * (n + 1)) - f (2 * n) from fun n ↦ (by
        simp only [Nat.mul_add, mul_one]; abel), Finset.sum_range_sub (fun n ↦ f (2 * n)),
      mul_zero, hf0, sub_zero] at ht
    exact tendsto_nhds_unique ht (tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, hf_bd⟩)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)))
  have hsum_a_zero : ∑' n, (d₁ n).1 + ∑' n, (d₂ n).1 = 0 := hsum_eq (fun n ↦ (c n).1)
    (by rw [hc0]; rfl) (fun N hN ↦ (sub_zero (c (2 * N)).1).symm ▸ (le_add_of_nonneg_right
      (norm_nonneg _)).trans (hc_bound (2 * N) (by omega)).le) (hsum_d 1) (hsum_d 0)
  have hsum_gns_xi : ∑' n, Λ (d₁ n) + ∑' n, Λ (d₂ n) = ξ := by
    simpa only [d₁, d₂, Λ, Subtype.coe_eta, map_sub] using hsum_eq (fun n ↦ Λ (c n))
      (by rw [hc0, map_zero]) (fun N hN ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans
        (hc_bound (2 * N) (by omega)).le)
      (by simpa only [d₁, Λ, Subtype.coe_eta, map_sub] using hhas₁.summable)
      (by simpa only [d₂, Λ, Subtype.coe_eta, map_sub] using hhas₂.summable)
  exact hsum_gns_xi.symm.trans (by rw [← htsum₁, ← htsum₂, ← map_add, show (⟨∑' n, (d₁ n).1,
    hs₁⟩ : N) + ⟨∑' n, (d₂ n).1, hs₂⟩ = 0 from Subtype.ext hsum_a_zero, map_zero])
end WeightGNSClosability
end Papers.arxiv_2610_35774
