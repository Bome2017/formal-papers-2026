/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2601_13291.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Explicit Table 1 Dirichlet Eigenvalues and Shifted-Minimum Conjecture

Formalizes the Dirichlet eigenvalue conjecture `\eqref{zsinxelo}` and explicit Table 1 formulas
for $z''(t) = -M z([t])$, $z(-T) = z(T) = 0$ on $I = [-T, T]$ for $0 < T < 3$:

1. **Shifted-minimum conjecture**: `ConjectureEigenPiecewiseMinAtT` asserting that for every
   `T > 0`, the smallest positive Dirichlet eigenvalue of `IsDirichletEigenPiecewise T` bounds
   every positive eigenvalue of `IsDirichletEigenShift T 0 s₀` over all `s₀ ∈ [0, T]`.
2. **Interval `0 < T ≤ 1`**: complete characterization `IsDirichletEigenPiecewise T M ↔ M = 2 / T²`.
3. **Interval `1 < T < 2`**: complete characterization via `table1M12Repaired`, `table1M12Upper`,
   and `table1M12Anti`, proof that `table1M12Repaired T` is the smallest positive eigenvalue, and
   counterexample `table1M12Paper_counterexample` to the literal `T³` formula at `T = 3/2`.
4. **Interval `2 < T < 3`**: explicit complex cubic-root formula `table1M23C` via `table1P`,
   `table1Rad`, and `table1DeltaC`, casus irreducibilis (`table1P_pos`, `table1Rad_neg`), reality
   (`table1M23C_im_zero`), complete eigenvalue characterization (`table1M23Cubic = 0` or
   `table1M23AntiQuad = 0`), and verification that `table1M23 T` is the smallest Dirichlet
   eigenvalue.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

/-! ### Section 1: Shifted-minimum eigenvalue conjecture -/

/-- Conjecture asserting that for every `T > 0`, the smallest positive Dirichlet eigenvalue of
the unshifted piecewise problem (`s₀ = T`) bounds from below every positive Dirichlet eigenvalue
of the shifted problems with `m = 0` over all `s₀ ∈ [0, T]`. -/
def ConjectureEigenPiecewiseMinAtT : Prop :=
  ∀ T : ℝ, 0 < T →
    ∃ lamT > 0, IsDirichletEigenPiecewise T lamT ∧
      (∀ M > 0, IsDirichletEigenPiecewise T M → lamT ≤ M) ∧
      ∀ s₀ ∈ Icc (0 : ℝ) T, ∀ M > 0, IsDirichletEigenShift T 0 s₀ M → lamT ≤ M

/-- Definitional unfolding of `ConjectureEigenPiecewiseMinAtT`. -/
lemma conjectureEigenPiecewiseMinAtT_def :
    ConjectureEigenPiecewiseMinAtT =
      (∀ T : ℝ, 0 < T →
        ∃ lamT > 0, IsDirichletEigenPiecewise T lamT ∧
          (∀ M > 0, IsDirichletEigenPiecewise T M → lamT ≤ M) ∧
          ∀ s₀ ∈ Icc (0 : ℝ) T, ∀ M > 0, IsDirichletEigenShift T 0 s₀ M → lamT ≤ M) := by
  rw [ConjectureEigenPiecewiseMinAtT]

/-! ### Section 2: Piecewise-constant argument and `W^{2,1}` spline helpers -/

private lemma piecewiseArgInt_of_nonneg {t : ℝ} (ht : 0 ≤ t) : piecewiseArgInt t = ⌊t⌋ := by
  rw [piecewiseArgInt_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private lemma piecewiseArgInt_of_nonpos {t : ℝ} (ht : t ≤ 0) : piecewiseArgInt t = -⌊-t⌋ := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · rw [piecewiseArgInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]

private lemma piecewiseArg_eq_of_Ioo_nonneg {n : ℕ} {t : ℝ}
    (ht1 : (n : ℝ) ≤ t) (ht2 : t < (n : ℝ) + 1) : piecewiseArg t = (n : ℝ) := by
  rw [piecewiseArg_def, piecewiseArgInt_of_nonneg (le_trans (Nat.cast_nonneg n) ht1)]
  have hfl : ⌊t⌋ = (n : ℤ) := Int.floor_eq_iff.mpr ⟨by simpa using ht1, by simpa using ht2⟩
  rw [hfl, Int.cast_natCast]

private lemma piecewiseArg_eq_of_Ioo_neg {n : ℕ} {t : ℝ}
    (ht1 : -(n : ℝ) - 1 < t) (ht2 : t ≤ -(n : ℝ)) : piecewiseArg t = -(n : ℝ) := by
  rw [piecewiseArg_def,
    piecewiseArgInt_of_nonpos (le_trans ht2 (neg_nonpos.mpr (Nat.cast_nonneg n)))]
  have hfl : ⌊-t⌋ = (n : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by simpa using by linarith, by simpa using by linarith⟩
  rw [hfl, Int.cast_neg, Int.cast_natCast]

private lemma piecewiseArg_eq_zero_of_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    piecewiseArg t = 0 := by
  rcases le_total 0 t with h0 | h0
  · simpa using piecewiseArg_eq_of_Ioo_nonneg (n := 0) (by simpa using h0) (by simpa using ht.2)
  · simpa using piecewiseArg_eq_of_Ioo_neg (n := 0) (by linarith [ht.1]) (by simpa using h0)

private lemma piecewiseArg_eq_neg_one_of_Ioo {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) (-1)) :
    piecewiseArg t = -1 := by
  simpa using piecewiseArg_eq_of_Ioo_neg (n := 1)
    (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2])

private lemma piecewiseArg_eq_one_of_Ioo {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) :
    piecewiseArg t = 1 := by
  simpa using piecewiseArg_eq_of_Ioo_nonneg (n := 1)
    (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2])

private lemma piecewiseArg_eq_neg_two_of_Ioo {t : ℝ} (ht : t ∈ Ioo (-3 : ℝ) (-2)) :
    piecewiseArg t = -2 := by
  simpa using piecewiseArg_eq_of_Ioo_neg (n := 2)
    (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2])

private lemma piecewiseArg_eq_two_of_Ioo {t : ℝ} (ht : t ∈ Ioo (2 : ℝ) 3) :
    piecewiseArg t = 2 := by
  simpa using piecewiseArg_eq_of_Ioo_nonneg (n := 2)
    (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2])

private lemma ae_hasDerivAt_cell {T M a b c : ℝ} {z : ℝ → ℝ}
    (ha : -T ≤ a) (hb : b ≤ T) (harg : ∀ t ∈ Ioo a b, piecewiseArg t = c)
    (hae : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv z) (-0 * z (-t) - M * z (piecewiseArg t)) t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt (deriv z) (-M * z c) t := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  rw [symInterval_def, ae_restrict_iff' measurableSet_Icc] at hae
  filter_upwards [hae] with t ht htIoo
  have hd := ht ⟨by linarith [htIoo.1], by linarith [htIoo.2]⟩
  rw [harg t htIoo] at hd
  simpa using hd

private lemma quad_on_cell {T a b C : ℝ} (ha : -T ≤ a) (hab : a < b) (hb : b ≤ T)
    {z : ℝ → ℝ} (hz : IsW21On T z)
    (hae : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt (deriv z) C t) :
    ∃ α β : ℝ, (∀ t ∈ Icc a b, deriv z t = C * t + α) ∧
      (∀ t ∈ Icc a b, z t = C / 2 * t ^ 2 + α * t + β) := by
  rcases isW21On_iff.mp hz with ⟨hz_cd, hz_ac⟩
  have hsubIcc : Icc a b ⊆ symInterval T := by
    rw [symInterval_def]; exact Icc_subset_Icc ha hb
  have hu_eq : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hz_ac_sub : AbsolutelyContinuousOnInterval (deriv z) a b :=
    hz_ac.mono (by rw [hu_eq, uIcc_of_le (by linarith)]; exact Icc_subset_Icc ha hb)
  have hg_ac : AbsolutelyContinuousOnInterval (fun t ↦ deriv z t - C * t) a b :=
    hz_ac_sub.sub ((contDiffOn_const.mul contDiffOn_id).absolutelyContinuousOnInterval)
  have hae_diff : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun x ↦ deriv z x - C * x) 0 t := by
    have hzero : volume ({a, b} : Set ℝ) = 0 := (Set.finite_singleton b |>.insert a).measure_zero _
    rw [ae_restrict_iff' measurableSet_Ioo] at hae
    have hnot : ∀ᵐ t : ℝ, t ∉ ({a, b} : Set ℝ) := by
      rw [ae_iff]
      convert hzero using 2
      ext t
      exact not_not
    filter_upwards [hae, hnot] with t ht htab htu
    rw [hu_eq] at htu
    have ht_Ioo : t ∈ Ioo a b :=
      ⟨lt_of_le_of_ne htu.1 fun h ↦ htab (by simp [h]),
        lt_of_le_of_ne htu.2 fun h ↦ htab (by simp [h])⟩
    have hd1 := ht ht_Ioo
    have hd2 : HasDerivAt (fun x ↦ C * x) C t := by simpa using (hasDerivAt_id' t).const_mul C
    exact (hd1.fun_sub hd2).congr_deriv (by ring)
  obtain ⟨α, hα⟩ := hg_ac.const_of_ae_hasDerivAt_zero hae_diff
  have hderiv_Icc : ∀ t ∈ Icc a b, deriv z t = C * t + α := fun t ht ↦ by
    have := hα t (hu_eq ▸ ht)
    linarith
  let w : ℝ → ℝ := fun t ↦ z t - (C / 2 * t ^ 2 + α * t)
  have hw_cont : ContinuousOn w (Icc a b) :=
    (hz_cd.continuousOn.mono hsubIcc).sub
      ((continuousOn_const.mul (continuousOn_pow 2)).add (continuousOn_const.mul continuousOn_id))
  have hz_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ z t := fun t ht ↦
    have htI : t ∈ Ioo (-T) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ((hz_cd.differentiableOn one_ne_zero) t
      (mem_symInterval_iff.mpr (Ioo_subset_Icc_self htI))).differentiableAt
      ((symInterval_def T).symm ▸ Icc_mem_nhds htI.1 htI.2)
  have hw_diff : DifferentiableOn ℝ w (Ioo a b) := fun t ht ↦
    ((hz_diff t ht).sub (((differentiableAt_pow 2).const_mul (C / 2)).add
      (differentiableAt_id.const_mul α))).differentiableWithinAt
  have hw_deriv : (Ioo a b).EqOn (deriv w) 0 := fun t ht ↦ by
    have hq_d : HasDerivAt (fun x ↦ C / 2 * x ^ 2 + α * x) (C * t + α) t :=
      (((hasDerivAt_pow 2 t).const_mul (C / 2)).fun_add
        ((hasDerivAt_id' t).const_mul α)).congr_deriv (by simp; ring)
    have hdw : HasDerivAt w (deriv z t - (C * t + α)) t := (hz_diff t ht).hasDerivAt.fun_sub hq_d
    rw [hdw.deriv, hderiv_Icc t (Ioo_subset_Icc_self ht), sub_self]; rfl
  obtain ⟨β, hβ⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hw_diff hw_deriv
  have hw_Icc : ∀ t ∈ Icc a b, w t = β := fun t ht ↦ by
    have : (𝓝[Ioo a b] t).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ht)
    exact tendsto_nhds_unique ((hw_cont t ht).mono Ioo_subset_Icc_self).tendsto
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hβ s hs).symm))
  refine ⟨α, β, hderiv_Icc, fun t ht ↦ ?_⟩
  have := hw_Icc t ht
  dsimp only [w] at this
  linarith

private lemma quad_cell_slopes {a b C α β : ℝ} {z dz : ℝ → ℝ}
    (hab : a ≤ b) (hdz : ∀ t ∈ Icc a b, dz t = C * t + α)
    (hz : ∀ t ∈ Icc a b, z t = C / 2 * t ^ 2 + α * t + β) :
    (b - a) * dz a = z b - z a - C / 2 * (b - a) ^ 2 ∧
      (b - a) * dz b = z b - z a + C / 2 * (b - a) ^ 2 := by
  have ha := hz a ⟨le_rfl, hab⟩
  have hb := hz b ⟨hab, le_rfl⟩
  have hda := hdz a ⟨le_rfl, hab⟩
  have hdb := hdz b ⟨hab, le_rfl⟩
  exact ⟨by rw [hda, ha, hb]; ring, by rw [hdb, ha, hb]; ring⟩

private lemma quad_cell_zero_of_endpoints {a b α β : ℝ} {z : ℝ → ℝ} (hab : a ≤ b)
    (hz : ∀ t ∈ Icc a b, z t = 0 / 2 * t ^ 2 + α * t + β)
    (hza : z a = 0) (hzb : z b = 0) (hneq : a ≠ b) :
    ∀ t ∈ Icc a b, z t = 0 := by
  have ha := hz a ⟨le_rfl, hab⟩
  have hb := hz b ⟨hab, le_rfl⟩
  rw [hza, zero_div, zero_mul, zero_add] at ha
  rw [hzb, zero_div, zero_mul, zero_add] at hb
  have hα : α = 0 :=
    (mul_eq_zero.mp (by linarith : (b - a) * α = 0)).resolve_left (sub_ne_zero.mpr hneq.symm)
  have hβ : β = 0 := by rw [hα, zero_mul, zero_add] at ha; exact ha.symm
  intro t ht
  rw [hz t ht, hα, hβ]
  ring

private def ramp2 (a t : ℝ) : ℝ := if t ≤ a then 0 else (t - a) ^ 2 / 2

private lemma ramp2_of_le {a t : ℝ} (ht : t ≤ a) : ramp2 a t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma ramp2_of_ge {a t : ℝ} (ht : a ≤ t) : ramp2 a t = (t - a) ^ 2 / 2 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [ramp2]
  · rw [ramp2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]

private lemma hasDerivAt_ramp2 (a t : ℝ) : HasDerivAt (ramp2 a) (max (t - a) 0) t := by
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · have hcon : ramp2 a =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs; exact ramp2_of_le (le_of_lt hs)
    rw [max_eq_right (by linarith)]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq hcon
  · rw [sub_self, max_self, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    rw [ramp2_of_le le_rfl, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hle : t + h ≤ t
    · rw [ramp2_of_le hle, abs_zero]; exact mul_nonneg hc.le (abs_nonneg h)
    · rw [ramp2_of_ge (le_of_not_ge hle), add_sub_cancel_left, abs_div, abs_pow,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have h1 : |h| / 2 ≤ c := by linarith
      calc |h| ^ 2 / 2 = (|h| / 2) * |h| := by ring
        _ ≤ c * |h| := mul_le_mul_of_nonneg_right h1 (abs_nonneg h)
  · have hcon : ramp2 a =ᶠ[𝓝 t] fun s ↦ (s - a) ^ 2 / 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs; exact ramp2_of_ge (le_of_lt hs)
    rw [max_eq_left (by linarith)]
    exact (((((hasDerivAt_id' t).sub_const a).fun_pow 2).div_const 2).congr_deriv
      (by simp)).congr_of_eventuallyEq hcon

private lemma deriv_ramp2 (a : ℝ) : deriv (ramp2 a) = fun t ↦ max (t - a) 0 :=
  funext fun t ↦ (hasDerivAt_ramp2 a t).deriv

private lemma hasDerivAt_deriv_ramp2_term (c a : ℝ) {t : ℝ} (ht : t ≠ a) :
    HasDerivAt (fun x ↦ c * deriv (ramp2 a) x) (if t < a then 0 else c) t := by
  rw [deriv_ramp2]
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hcon : (fun s ↦ c * max (s - a) 0) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      rw [max_eq_right (by linarith [mem_Iio.mp hs]), mul_zero]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq hcon
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
    have hcon : (fun s ↦ c * max (s - a) 0) =ᶠ[𝓝 t] fun s ↦ c * (s - a) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      rw [max_eq_left (by linarith [mem_Ioi.mp hs])]
    exact ((((hasDerivAt_id' t).sub_const a).const_mul c).congr_deriv
      (by simp)).congr_of_eventuallyEq hcon

private def IsC1AC (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ AbsolutelyContinuousOnInterval (deriv f) (-T) T

private lemma isC1AC_to_isW21On {T : ℝ} {f : ℝ → ℝ} (hf : IsC1AC T f) : IsW21On T f :=
  isW21On_iff.mpr ⟨hf.1.contDiffOn, hf.2⟩

private lemma isC1AC_add {T : ℝ} {f g : ℝ → ℝ} (hf : IsC1AC T f) (hg : IsC1AC T g) :
    IsC1AC T (fun t ↦ f t + g t) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hder : deriv (fun t ↦ f t + g t) = fun t ↦ deriv f t + deriv g t :=
    funext fun t ↦ deriv_add (hf.1.differentiable one_ne_zero t) (hg.1.differentiable one_ne_zero t)
  rw [hder]
  exact hf.2.add hg.2

private lemma isC1AC_const_mul {T c : ℝ} {f : ℝ → ℝ} (hf : IsC1AC T f) :
    IsC1AC T (fun t ↦ c * f t) := by
  refine ⟨contDiff_const.mul hf.1, ?_⟩
  have hder : deriv (fun t ↦ c * f t) = fun t ↦ c * deriv f t :=
    funext fun t ↦ deriv_const_mul c (hf.1.differentiable one_ne_zero t)
  rw [hder]
  exact hf.2.const_mul c

private lemma isC1AC_ramp2 (T a : ℝ) : IsC1AC T (ramp2 a) := by
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_ramp2 a t).differentiableAt, ?_⟩, ?_⟩
  · rw [deriv_ramp2]; exact (continuous_id.sub continuous_const).max continuous_const
  · rw [deriv_ramp2]
    have hlip : LipschitzWith 1 (fun t : ℝ ↦ max (t - a) 0) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
        rcases le_total (x - a) 0 with hx | hx <;> rcases le_total (y - a) 0 with hy | hy
        · simp [max_eq_right hx, max_eq_right hy]
        · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
          exact (le_trans (by linarith) (le_abs_self (y - x))).trans_eq (abs_sub_comm y x)
        · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
          exact le_trans (by linarith) (le_abs_self (x - y))
        · rw [max_eq_left hx, max_eq_left hy]; exact le_of_eq (by ring_nf)
    exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval

private lemma isC1AC_poly2 (T a b c : ℝ) : IsC1AC T (fun t ↦ a * t ^ 2 + b * t + c) := by
  have hcd : ContDiff ℝ 1 (fun t : ℝ ↦ a * t ^ 2 + b * t + c) :=
    ((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)).add
      contDiff_const
  refine ⟨hcd, ?_⟩
  have hder : deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c) = fun t ↦ 2 * a * t + b := by
    ext t
    exact ((((hasDerivAt_pow 2 t).const_mul a).fun_add
      ((hasDerivAt_id' t).const_mul b)).add_const c).congr_deriv (by simp; ring) |>.deriv
  rw [hder]
  exact ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).absolutelyContinuousOnInterval

private lemma hasDerivAt_deriv_poly2 (a b c t : ℝ) :
    HasDerivAt (deriv (fun x : ℝ ↦ a * x ^ 2 + b * x + c)) (2 * a) t := by
  have hder : deriv (fun x : ℝ ↦ a * x ^ 2 + b * x + c) = fun x ↦ 2 * a * x + b := by
    ext x
    exact ((((hasDerivAt_pow 2 x).const_mul a).fun_add
      ((hasDerivAt_id' x).const_mul b)).add_const c).congr_deriv (by simp; ring) |>.deriv
  rw [hder]
  exact (((hasDerivAt_id' t).const_mul (2 * a)).add_const b).congr_deriv (by ring)

private lemma ae_symInterval_of_finite_bad {T : ℝ} {S : Set ℝ} (hS : S.Finite)
    {P : ℝ → Prop} (hP : ∀ t ∈ symInterval T, t ∉ S → P t) :
    ∀ᵐ t ∂volume.restrict (symInterval T), P t := by
  have hnull : volume S = 0 := hS.measure_zero volume
  rw [symInterval_def, ae_restrict_iff' measurableSet_Icc]
  have hnot : ∀ᵐ t : ℝ, t ∉ S := by
    rw [ae_iff]; convert hnull using 2; ext t; exact not_not
  filter_upwards [hnot] with t htS htIcc
  exact hP t (mem_symInterval_iff.mpr htIcc) htS

/-! ### Section 3: Table 1 (`0 < T ≤ 1`) -/

/-- Complete characterization of Dirichlet eigenvalues of the unshifted piecewise problem for
`0 < T ≤ 1`: `M` is an eigenvalue if and only if `M = 2 / T²`. -/
theorem isDirichletEigenPiecewise_of_le_one {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (M : ℝ) :
    IsDirichletEigenPiecewise T M ↔ M = 2 / T ^ 2 := by
  rw [isDirichletEigenPiecewise_iff, isDirichletEigenFull_def]
  constructor
  · rintro ⟨z, hzW21, ⟨t₀, ht₀, hzt₀⟩, hznegT, hzT, hae⟩
    have hae_cell := ae_hasDerivAt_cell le_rfl le_rfl
      (fun t ht ↦ piecewiseArg_eq_zero_of_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩) hae
    obtain ⟨α, β, -, hquad⟩ :=
      quad_on_cell le_rfl (by linarith : -T < T) le_rfl hzW21 hae_cell
    have hz0 : z 0 = β := by simpa using hquad 0 ⟨by linarith, by linarith⟩
    have hznT := hquad (-T) ⟨le_rfl, by linarith⟩
    have hzT' := hquad T ⟨by linarith, le_rfl⟩
    rw [hznegT] at hznT
    rw [hzT] at hzT'
    have hα : α = 0 := by
      have hsub : 2 * α * T = 0 := by linear_combination hznT - hzT'
      linarith [(mul_eq_zero.mp hsub).resolve_right hT0.ne']
    have hprod : z 0 * (2 - M * T ^ 2) = 0 := by
      linear_combination 2 * hz0 - hznT - hzT'
    have hz0_ne : z 0 ≠ 0 := by
      intro hz0_eq
      rw [hz0_eq] at hz0
      have hquad0 := hquad t₀ (symInterval_def T ▸ ht₀)
      rw [hz0_eq, ← hz0, hα] at hquad0
      exact hzt₀ (by simpa using hquad0)
    have hM : 2 - M * T ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hz0_ne
    rw [eq_div_iff (pow_ne_zero 2 hT0.ne')]
    linarith
  · rintro rfl
    refine ⟨fun t ↦ T ^ 2 - t ^ 2, ?_,
      ⟨0, mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩, by simp [hT0.ne']⟩,
      by simp, by simp, ?_⟩
    · have hcd : ContDiff ℝ 1 (fun t : ℝ ↦ T ^ 2 - t ^ 2) :=
        contDiff_const.sub (contDiff_id.pow 2)
      refine isW21On_iff.mpr ⟨hcd.contDiffOn, ?_⟩
      have hder : deriv (fun t : ℝ ↦ T ^ 2 - t ^ 2) = fun t ↦ -2 * t := by
        ext t
        exact ((hasDerivAt_const t (T ^ 2)).fun_sub (hasDerivAt_pow 2 t)).congr_deriv
          (by simp) |>.deriv
      rw [hder]
      exact (contDiffOn_const.mul contDiffOn_id).absolutelyContinuousOnInterval
    · refine ae_symInterval_of_finite_bad (Set.finite_singleton T |>.insert (-T)) fun t ht hnot ↦ ?_
      have ht_Ioo : t ∈ Ioo (-T) T := by
        rw [mem_symInterval_iff] at ht
        exact ⟨lt_of_le_of_ne ht.1 fun h ↦ hnot (by simp [h]),
          lt_of_le_of_ne ht.2 fun h ↦ hnot (by simp [h])⟩
      have harg : piecewiseArg t = 0 :=
        piecewiseArg_eq_zero_of_Ioo ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
      have hder : deriv (fun x : ℝ ↦ T ^ 2 - x ^ 2) = fun x ↦ -2 * x := by
        ext x
        exact ((hasDerivAt_const x (T ^ 2)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv
          (by simp) |>.deriv
      rw [hder, harg]
      have hval : -(0 : ℝ) * (T ^ 2 - (-t) ^ 2) - 2 / T ^ 2 * (T ^ 2 - 0 ^ 2) = -2 := by
        field_simp [hT0.ne']; ring
      rw [hval]
      exact ((hasDerivAt_id' t).const_mul (-2 : ℝ)).congr_deriv (by ring)

/-! ### Section 4: Table 1 (`1 < T < 2`) and counterexample to the `T³` formula -/

/-- Repaired smallest positive Dirichlet eigenvalue on `(1, 2)` (replacing `T³` by `T²`). -/
def table1M12Repaired (T : ℝ) : ℝ :=
  (T ^ 2 - Real.sqrt (-4 + 8 * T - 4 * T ^ 2 + T ^ 4)) / (1 - 2 * T + T ^ 2)

/-- Definitional unfolding of `table1M12Repaired`. -/
lemma table1M12Repaired_def (T : ℝ) :
    table1M12Repaired T =
      (T ^ 2 - Real.sqrt (-4 + 8 * T - 4 * T ^ 2 + T ^ 4)) / (1 - 2 * T + T ^ 2) := by
  rw [table1M12Repaired]

/-- Upper symmetric Dirichlet eigenvalue on `(1, 2)`. -/
def table1M12Upper (T : ℝ) : ℝ :=
  (T ^ 2 + Real.sqrt (-4 + 8 * T - 4 * T ^ 2 + T ^ 4)) / (1 - 2 * T + T ^ 2)

/-- Definitional unfolding of `table1M12Upper`. -/
lemma table1M12Upper_def (T : ℝ) :
    table1M12Upper T =
      (T ^ 2 + Real.sqrt (-4 + 8 * T - 4 * T ^ 2 + T ^ 4)) / (1 - 2 * T + T ^ 2) := by
  rw [table1M12Upper]

/-- Antisymmetric Dirichlet eigenvalue `2 T / (T - 1)²` on `(1, 2)`. -/
def table1M12Anti (T : ℝ) : ℝ := 2 * T / (T - 1) ^ 2

/-- Definitional unfolding of `table1M12Anti`. -/
lemma table1M12Anti_def (T : ℝ) : table1M12Anti T = 2 * T / (T - 1) ^ 2 := by
  rw [table1M12Anti]

/-- Literal formula reported in the source table for `1 < T < 2` (containing a `T³` typo). -/
def table1M12Paper (T : ℝ) : ℝ :=
  (T ^ 3 - Real.sqrt (-4 + 8 * T - 4 * T ^ 2 + T ^ 4)) / (1 - 2 * T + T ^ 2)

/-- Definitional unfolding of `table1M12Paper`. -/
lemma table1M12Paper_def (T : ℝ) :
    table1M12Paper T =
      (T ^ 3 - Real.sqrt (-4 + 8 * T - 4 * T ^ 2 + T ^ 4)) / (1 - 2 * T + T ^ 2) := by
  rw [table1M12Paper]

private def spline12Base (T M wm1 t : ℝ) : ℝ :=
  (-M * wm1 / 2) * t ^ 2 + (-M * wm1 / 2 * (T + 1) + wm1 / (T - 1)) * t +
    (-M * wm1 / 2 * T + wm1 * T / (T - 1))

private lemma spline12Base_mul {T M wm1 t : ℝ} (hT : T ≠ 1) :
    2 * (T - 1) * spline12Base T M wm1 t = (t + T) * (2 * wm1 - M * wm1 * (T - 1) * (t + 1)) := by
  rw [spline12Base]
  field_simp [sub_ne_zero.mpr hT]
  ring

private def spline12 (T M wm1 w0 w1 t : ℝ) : ℝ :=
  spline12Base T M wm1 t + M * (wm1 - w0) * ramp2 (-1) t + M * (w0 - w1) * ramp2 1 t

private lemma spline12_isW21On (T M wm1 w0 w1 : ℝ) :
    IsW21On T (spline12 T M wm1 w0 w1) := by
  have hb : IsC1AC T (spline12Base T M wm1) := isC1AC_poly2 T _ _ _
  have h1 : IsC1AC T (fun t ↦ M * (wm1 - w0) * ramp2 (-1) t) :=
    isC1AC_const_mul (isC1AC_ramp2 T (-1))
  have h2 : IsC1AC T (fun t ↦ M * (w0 - w1) * ramp2 1 t) :=
    isC1AC_const_mul (isC1AC_ramp2 T 1)
  exact isC1AC_to_isW21On (isC1AC_add (isC1AC_add hb h1) h2)

private lemma spline12_hasDerivAt_deriv (T M wm1 w0 w1 : ℝ) {t : ℝ}
    (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    HasDerivAt (deriv (spline12 T M wm1 w0 w1))
      (-M * (if t < -1 then wm1 else if t < 1 then w0 else w1)) t := by
  have hb_cd : ContDiff ℝ 1 (spline12Base T M wm1) := (isC1AC_poly2 T _ _ _).1
  have h1_cd : ContDiff ℝ 1 (fun x ↦ M * (wm1 - w0) * ramp2 (-1) x) :=
    (isC1AC_const_mul (isC1AC_ramp2 T (-1))).1
  have h2_cd : ContDiff ℝ 1 (fun x ↦ M * (w0 - w1) * ramp2 1 x) :=
    (isC1AC_const_mul (isC1AC_ramp2 T 1)).1
  have hder : deriv (spline12 T M wm1 w0 w1) =
      fun x ↦ deriv (spline12Base T M wm1) x +
        M * (wm1 - w0) * deriv (ramp2 (-1)) x +
        M * (w0 - w1) * deriv (ramp2 1) x := by
    ext x
    have h12 : HasDerivAt (fun y ↦ spline12Base T M wm1 y + M * (wm1 - w0) * ramp2 (-1) y)
        (deriv (spline12Base T M wm1) x + M * (wm1 - w0) * deriv (ramp2 (-1)) x) x :=
      (hb_cd.differentiable one_ne_zero x).hasDerivAt.fun_add
        ((h1_cd.differentiable one_ne_zero x).hasDerivAt.congr_deriv
          (deriv_const_mul _ ((isC1AC_ramp2 T (-1)).1.differentiable one_ne_zero x)))
    have h3 : HasDerivAt (fun y ↦ M * (w0 - w1) * ramp2 1 y)
        (M * (w0 - w1) * deriv (ramp2 1) x) x :=
      (h2_cd.differentiable one_ne_zero x).hasDerivAt.congr_deriv
        (deriv_const_mul _ ((isC1AC_ramp2 T 1).1.differentiable one_ne_zero x))
    exact (h12.fun_add h3).deriv
  rw [hder]
  have hd_base : HasDerivAt (deriv (spline12Base T M wm1)) (2 * (-M * wm1 / 2)) t :=
    hasDerivAt_deriv_poly2 _ _ _ t
  have hsum := (hd_base.fun_add
    (hasDerivAt_deriv_ramp2_term (M * (wm1 - w0)) (-1) ht1)).fun_add
    (hasDerivAt_deriv_ramp2_term (M * (w0 - w1)) 1 ht2)
  refine hsum.congr_deriv ?_
  by_cases h1 : t < -1 <;> by_cases h2 : t < 1 <;> simp [h1, h2] <;> linarith

private lemma isDirichletEigenPiecewise_of_spline12 {T M wm1 w0 w1 : ℝ}
    (hT1 : 1 < T) (hT2 : T < 2)
    (heq1 : 2 * (wm1 - M * wm1 / 2 * (T - 1) ^ 2) = (T - 1) * (w1 - wm1 + 2 * M * w0))
    (heq2 : (T - 1) * (w1 - wm1 - 2 * M * w0) = 2 * (-w1 + M * w1 / 2 * (T - 1) ^ 2))
    (heq3 : (2 - M) * w0 = wm1 + w1)
    (hnonzero : wm1 ≠ 0 ∨ w0 ≠ 0 ∨ w1 ≠ 0) :
    IsDirichletEigenPiecewise T M := by
  have hden : 2 * (T - 1) ≠ 0 := by positivity
  have hz_negT : spline12 T M wm1 w0 w1 (-T) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hden
    rw [spline12, mul_add, mul_add, spline12Base_mul hT1.ne', ramp2_of_le (by linarith),
      ramp2_of_le (by linarith)]
    ring
  have hz_m1 : spline12 T M wm1 w0 w1 (-1) = wm1 := by
    rw [← sub_eq_zero]
    apply (mul_eq_zero.mp _).resolve_left hden
    rw [spline12, mul_sub, mul_add, mul_add, spline12Base_mul hT1.ne', ramp2_of_le le_rfl,
      ramp2_of_le (by linarith)]
    ring
  have hz_0 : spline12 T M wm1 w0 w1 0 = w0 := by
    rw [← sub_eq_zero]
    apply (mul_eq_zero.mp _).resolve_left hden
    rw [spline12, mul_sub, mul_add, mul_add, spline12Base_mul hT1.ne', ramp2_of_ge (by linarith),
      ramp2_of_le (by linarith)]
    linear_combination heq1 + (1 - T) * heq3
  have hz_p1 : spline12 T M wm1 w0 w1 1 = w1 := by
    rw [← sub_eq_zero]
    apply (mul_eq_zero.mp _).resolve_left hden
    rw [spline12, mul_sub, mul_add, mul_add, spline12Base_mul hT1.ne', ramp2_of_ge (by linarith),
      ramp2_of_le le_rfl]
    linear_combination 2 * heq1
  have hz_T : spline12 T M wm1 w0 w1 T = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hden
    rw [spline12, mul_add, mul_add, spline12Base_mul hT1.ne', ramp2_of_ge (by linarith),
      ramp2_of_ge (by linarith)]
    linear_combination (T + 1) * heq1 + (T - 1) * heq2
  rw [isDirichletEigenPiecewise_iff, isDirichletEigenFull_def]
  refine ⟨spline12 T M wm1 w0 w1, spline12_isW21On T M wm1 w0 w1, ?_, hz_negT, hz_T, ?_⟩
  · rcases hnonzero with hm1 | h0 | hp1
    · exact ⟨-1, mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩, by rwa [hz_m1]⟩
    · exact ⟨0, mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩, by rwa [hz_0]⟩
    · exact ⟨1, mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩, by rwa [hz_p1]⟩
  · refine ae_symInterval_of_finite_bad
      (((Set.finite_singleton T |>.insert (-T)).insert 1).insert (-1)) fun t ht hnot ↦ ?_
    rw [mem_symInterval_iff] at ht
    have hnt : t ≠ -T ∧ t ≠ T ∧ t ≠ -1 ∧ t ≠ 1 :=
      ⟨fun h ↦ hnot (by simp [h]), fun h ↦ hnot (by simp [h]),
        fun h ↦ hnot (by simp [h]), fun h ↦ hnot (by simp [h])⟩
    have hderiv := spline12_hasDerivAt_deriv T M wm1 w0 w1 hnt.2.2.1 hnt.2.2.2
    have ht_lt : -T < t ∧ t < T :=
      ⟨lt_of_le_of_ne ht.1 hnt.1.symm, lt_of_le_of_ne ht.2 hnt.2.1⟩
    rcases lt_or_gt_of_ne hnt.2.2.1 with hm1 | hm1
    · rw [piecewiseArg_eq_neg_one_of_Ioo ⟨by linarith, hm1⟩, hz_m1]
      simpa [hm1] using hderiv
    · rcases lt_or_gt_of_ne hnt.2.2.2 with hp1 | hp1
      · rw [piecewiseArg_eq_zero_of_Ioo ⟨hm1, hp1⟩, hz_0]
        simpa [not_lt.mpr hm1.le, hp1] using hderiv
      · rw [piecewiseArg_eq_one_of_Ioo ⟨hp1, by linarith⟩, hz_p1]
        simpa [not_lt.mpr hm1.le, not_lt.mpr hp1.le] using hderiv

/-- Complete characterization of Dirichlet eigenvalues of the unshifted piecewise problem for
`1 < T < 2`. -/
theorem isDirichletEigenPiecewise_of_one_lt_two {T : ℝ} (hT1 : 1 < T) (hT2 : T < 2) (M : ℝ) :
    IsDirichletEigenPiecewise T M ↔
      M = table1M12Repaired T ∨ M = table1M12Upper T ∨ M = table1M12Anti T := by
  have hTm1_pos : 0 < T - 1 := sub_pos.mpr hT1
  have hrad_pos : 0 < -4 + 8 * T - 4 * T ^ 2 + T ^ 4 := by
    rw [show -4 + 8 * T - 4 * T ^ 2 + T ^ 4 = (T ^ 2 - 2) ^ 2 + 8 * (T - 1) by ring]
    linarith [sq_nonneg (T ^ 2 - 2)]
  have hpoly_iff : M ^ 2 * (T - 1) ^ 2 - 2 * M * T ^ 2 + 4 = 0 ↔
      M = table1M12Repaired T ∨ M = table1M12Upper T := by
    have hsq_eq : (M * (T - 1) ^ 2 - T ^ 2) ^ 2 -
        (Real.sqrt (-4 + 8 * T - 4 * T ^ 2 + T ^ 4)) ^ 2 =
        (T - 1) ^ 2 * (M ^ 2 * (T - 1) ^ 2 - 2 * M * T ^ 2 + 4) := by
      rw [Real.sq_sqrt hrad_pos.le]; ring
    rw [← mul_eq_zero_iff_left (sq_pos_of_pos hTm1_pos).ne', ← hsq_eq, sq_sub_sq, mul_eq_zero]
    rw [table1M12Repaired_def, table1M12Upper_def, show 1 - 2 * T + T ^ 2 = (T - 1) ^ 2 by ring]
    constructor
    · rintro (h | h)
      · left; rw [eq_div_iff (sq_pos_of_pos hTm1_pos).ne']; linarith
      · right; rw [eq_div_iff (sq_pos_of_pos hTm1_pos).ne']; linarith
    · rintro (h | h)
      · left; rw [h, div_mul_cancel₀ _ (sq_pos_of_pos hTm1_pos).ne']; ring
      · right; rw [h, div_mul_cancel₀ _ (sq_pos_of_pos hTm1_pos).ne']; ring
  constructor
  · intro heig
    rw [isDirichletEigenPiecewise_iff, isDirichletEigenFull_def] at heig
    rcases heig with ⟨z, hzW21, ⟨t₀, ht₀, hzt₀⟩, hznegT, hzT, hae⟩
    have hae_L := ae_hasDerivAt_cell le_rfl (by linarith)
      (fun t ht ↦ piecewiseArg_eq_neg_one_of_Ioo ⟨by linarith [ht.1], ht.2⟩) hae
    have hae_M := ae_hasDerivAt_cell (by linarith) (by linarith)
      (fun t ht ↦ piecewiseArg_eq_zero_of_Ioo ht) hae
    have hae_R := ae_hasDerivAt_cell (by linarith) le_rfl
      (fun t ht ↦ piecewiseArg_eq_one_of_Ioo ⟨ht.1, by linarith [ht.2]⟩) hae
    obtain ⟨αL, βL, hdL, hqL⟩ :=
      quad_on_cell le_rfl (by linarith : -T < -1) (by linarith) hzW21 hae_L
    obtain ⟨αM, βM, hdM, hqM⟩ :=
      quad_on_cell (by linarith) (by linarith : (-1 : ℝ) < 1) (by linarith) hzW21 hae_M
    obtain ⟨αR, βR, hdR, hqR⟩ :=
      quad_on_cell (by linarith) (by linarith : 1 < T) le_rfl hzW21 hae_R
    have hslL := (quad_cell_slopes (by linarith : -T ≤ -1) hdL hqL).2
    have hslM := quad_cell_slopes (by linarith : (-1 : ℝ) ≤ 1) hdM hqM
    have hslR := (quad_cell_slopes (by linarith : 1 ≤ T) hdR hqR).1
    rw [hznegT] at hslL
    rw [hzT] at hslR
    have heq3 : (2 - M) * z 0 = z (-1) + z 1 := by
      linarith [hqM (-1) ⟨le_rfl, by linarith⟩, hqM 0 ⟨by linarith, by linarith⟩,
        hqM 1 ⟨by linarith, le_rfl⟩]
    have heq1 : 2 * (z (-1) - M * z (-1) / 2 * (T - 1) ^ 2) =
        (T - 1) * (z 1 - z (-1) + 2 * M * z 0) := by
      linear_combination -2 * hslL + (T - 1) * hslM.1
    have heq2 : (T - 1) * (z 1 - z (-1) - 2 * M * z 0) =
        2 * (-z 1 + M * z 1 / 2 * (T - 1) ^ 2) := by
      linear_combination -(T - 1) * hslM.2 + 2 * hslR
    have hanti_eq : (2 * T - M * (T - 1) ^ 2) * (z (-1) - z 1) = 0 := by
      linear_combination heq1 - heq2
    have hsym_eq : (M ^ 2 * (T - 1) ^ 2 - 2 * M * T ^ 2 + 4) * z 0 = 0 := by
      linear_combination (2 - M * (T - 1) ^ 2) * heq3 + heq1 + heq2
    by_cases hanti : z (-1) - z 1 = 0
    · by_cases hz0_eq : z 0 = 0
      · rw [hz0_eq, mul_zero] at heq3
        have hzm1_eq : z (-1) = 0 := by linarith
        have hzp1_eq : z 1 = 0 := by linarith
        have hL := quad_cell_zero_of_endpoints (by linarith)
          (fun t ht ↦ by simpa [hzm1_eq] using hqL t ht) hznegT hzm1_eq (by linarith)
        have hM := quad_cell_zero_of_endpoints (by linarith)
          (fun t ht ↦ by simpa [hz0_eq] using hqM t ht) hzm1_eq hzp1_eq (by linarith)
        have hR := quad_cell_zero_of_endpoints (by linarith)
          (fun t ht ↦ by simpa [hzp1_eq] using hqR t ht) hzp1_eq hzT (by linarith)
        exfalso
        rw [mem_symInterval_iff] at ht₀
        rcases le_or_gt t₀ (-1) with h1 | h1
        · exact hzt₀ (hL t₀ ⟨ht₀.1, h1⟩)
        · rcases le_or_gt t₀ 1 with h2 | h2
          · exact hzt₀ (hM t₀ ⟨h1.le, h2⟩)
          · exact hzt₀ (hR t₀ ⟨h2.le, ht₀.2⟩)
      · rcases hpoly_iff.mp ((mul_eq_zero.mp hsym_eq).resolve_right hz0_eq) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · have ha : 2 * T - M * (T - 1) ^ 2 = 0 := (mul_eq_zero.mp hanti_eq).resolve_right hanti
      right; right
      rw [table1M12Anti_def, eq_div_iff (sq_pos_of_pos hTm1_pos).ne']
      linarith
  · rintro (hrep | hup | hanti)
    · have hpoly := hpoly_iff.mpr (Or.inl hrep)
      exact isDirichletEigenPiecewise_of_spline12 hT1 hT2 (wm1 := 1 - M / 2) (w0 := 1)
        (w1 := 1 - M / 2) (by linear_combination (1 / 2 : ℝ) * hpoly)
        (by linear_combination (1 / 2 : ℝ) * hpoly) (by ring) (Or.inr (Or.inl one_ne_zero))
    · have hpoly := hpoly_iff.mpr (Or.inr hup)
      exact isDirichletEigenPiecewise_of_spline12 hT1 hT2 (wm1 := 1 - M / 2) (w0 := 1)
        (w1 := 1 - M / 2) (by linear_combination (1 / 2 : ℝ) * hpoly)
        (by linear_combination (1 / 2 : ℝ) * hpoly) (by ring) (Or.inr (Or.inl one_ne_zero))
    · have ha : M * (T - 1) ^ 2 - 2 * T = 0 := by
        rw [hanti, table1M12Anti_def, div_mul_cancel₀ _ (sq_pos_of_pos hTm1_pos).ne', sub_self]
      exact isDirichletEigenPiecewise_of_spline12 hT1 hT2 (wm1 := -1) (w0 := 0) (w1 := 1)
        (by linear_combination ha) (by linear_combination -ha) (by ring) (Or.inl (by norm_num))

/-- Positivity and strict minimality of `table1M12Repaired T` among all Dirichlet eigenvalues
for `1 < T < 2`. -/
theorem table1M12Repaired_pos_and_lt {T : ℝ} (hT1 : 1 < T) (hT2 : T < 2) :
    0 < table1M12Repaired T ∧
      table1M12Repaired T < table1M12Upper T ∧
      table1M12Repaired T < table1M12Anti T := by
  have hden_pos : 0 < 1 - 2 * T + T ^ 2 := by
    rw [show 1 - 2 * T + T ^ 2 = (T - 1) ^ 2 by ring]
    exact sq_pos_of_pos (sub_pos.mpr hT1)
  have hrad_pos : 0 < -4 + 8 * T - 4 * T ^ 2 + T ^ 4 := by
    rw [show -4 + 8 * T - 4 * T ^ 2 + T ^ 4 = (T ^ 2 - 2) ^ 2 + 8 * (T - 1) by ring]
    linarith [sq_nonneg (T ^ 2 - 2)]
  have hsqrt_pos : 0 < Real.sqrt (-4 + 8 * T - 4 * T ^ 2 + T ^ 4) := Real.sqrt_pos.mpr hrad_pos
  have hsqrt_lt : Real.sqrt (-4 + 8 * T - 4 * T ^ 2 + T ^ 4) < T ^ 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hsq : (T ^ 2) ^ 2 - (-4 + 8 * T - 4 * T ^ 2 + T ^ 4) = 4 * (T - 1) ^ 2 := by ring
    nlinarith [sq_pos_of_pos (sub_pos.mpr hT1)]
  rw [table1M12Repaired_def, table1M12Upper_def, table1M12Anti_def,
    show (T - 1) ^ 2 = 1 - 2 * T + T ^ 2 by ring]
  refine ⟨div_pos (sub_pos.mpr hsqrt_lt) hden_pos,
    div_lt_div_of_pos_right (by linarith) hden_pos, ?_⟩
  refine div_lt_div_of_pos_right ?_ hden_pos
  have hT2_lt : T ^ 2 < 2 * T := by nlinarith
  linarith

/-- Counterexample refuting the literal `T³` formula reported for `1 < T < 2` at `T = 3 / 2`. -/
theorem table1M12Paper_counterexample :
    ¬ IsDirichletEigenPiecewise (3 / 2) (table1M12Paper (3 / 2)) ∧
      table1M12Repaired (3 / 2) < table1M12Paper (3 / 2) := by
  have hrad : (-4 + 8 * (3 / 2 : ℝ) - 4 * (3 / 2) ^ 2 + (3 / 2) ^ 4) = 65 / 16 := by norm_num
  have hden : (1 - 2 * (3 / 2 : ℝ) + (3 / 2) ^ 2) = 1 / 4 := by norm_num
  have hsqrt_gt : (2 : ℝ) < Real.sqrt (65 / 16) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpaper : table1M12Paper (3 / 2) = 27 / 2 - 4 * Real.sqrt (65 / 16) := by
    rw [table1M12Paper_def, hrad, hden]; ring
  have hrep : table1M12Repaired (3 / 2) = 9 - 4 * Real.sqrt (65 / 16) := by
    rw [table1M12Repaired_def, hrad, hden]; ring
  have hup : table1M12Upper (3 / 2) = 9 + 4 * Real.sqrt (65 / 16) := by
    rw [table1M12Upper_def, hrad, hden]; ring
  have hanti : table1M12Anti (3 / 2) = 12 := by
    rw [table1M12Anti_def]; norm_num
  refine ⟨?_, ?_⟩
  · rw [isDirichletEigenPiecewise_of_one_lt_two (by norm_num) (by norm_num)]
    rw [hpaper, hrep, hup, hanti]
    rintro (h | h | h) <;> linarith
  · rw [hrep, hpaper]; linarith

/-! ### Section 5: Table 1 (`2 < T < 3`) and casus irreducibilis verification -/

/-- Auxiliary polynomial `P(T)` appearing in the explicit eigenvalue formula on `(2, 3)`. -/
def table1P (T : ℝ) : ℝ :=
  169 + T * (-364 + T * (288 + T * (-100 + 13 * T)))

/-- Definitional unfolding of `table1P`. -/
lemma table1P_def (T : ℝ) :
    table1P T = 169 + T * (-364 + T * (288 + T * (-100 + 13 * T))) := by
  rw [table1P]

/-- Inner radicand inside `Δ` for `2 < T < 3` (negative on `(2, 3)`). -/
def table1Rad (T : ℝ) : ℝ :=
  (-2 + T) ^ 4 *
    (2305 - T * (7314 + T * (-9600 + T * (6680 + T * (-2558 +
      T * (446 + T * (25 + 3 * (-8 + T) * T)))))))

/-- Definitional unfolding of `table1Rad`. -/
lemma table1Rad_def (T : ℝ) :
    table1Rad T =
      (-2 + T) ^ 4 *
        (2305 - T * (7314 + T * (-9600 + T * (6680 + T * (-2558 +
          T * (446 + T * (25 + 3 * (-8 + T) * T))))))) := by
  rw [table1Rad]

private def table1A (T : ℝ) : ℝ :=
  2413 + T * (-7530 + T * (9762 + T * (-6734 + T * (2607 + T * (-537 + 46 * T)))))

/-- Complex discriminant-root quantity `Δ(T)` for `2 < T < 3`. -/
def table1DeltaC (T : ℝ) : ℂ :=
  (table1A T : ℂ) + 3 * (Real.sqrt 3 : ℂ) * Complex.sqrt (table1Rad T : ℂ)

/-- Definitional unfolding of `table1DeltaC`. -/
lemma table1DeltaC_def (T : ℝ) :
    table1DeltaC T =
      ((2413 + T * (-7530 + T * (9762 + T * (-6734 + T * (2607 + T * (-537 + 46 * T))))) : ℝ) :
        ℂ) + 3 * (Real.sqrt 3 : ℂ) * Complex.sqrt (table1Rad T : ℂ) := by
  rw [table1DeltaC, table1A]

/-- Complex Cardano expression for the smallest Dirichlet eigenvalue on `(2, 3)`. -/
def table1M23C (T : ℝ) : ℂ :=
  (1 / ((24 * (-2 + T) ^ 2 : ℝ) : ℂ)) *
    (((208 + 32 * T * (-7 + 2 * T) : ℝ) : ℂ) -
      8 * Complex.I * (-Complex.I + (Real.sqrt 3 : ℂ)) * (table1P T : ℂ) /
        (table1DeltaC T) ^ ((1 : ℂ) / 3) +
      8 * Complex.I * (Complex.I + (Real.sqrt 3 : ℂ)) *
        (table1DeltaC T) ^ ((1 : ℂ) / 3))

/-- Definitional unfolding of `table1M23C`. -/
lemma table1M23C_def (T : ℝ) :
    table1M23C T =
      (1 / ((24 * (-2 + T) ^ 2 : ℝ) : ℂ)) *
        (((208 + 32 * T * (-7 + 2 * T) : ℝ) : ℂ) -
          8 * Complex.I * (-Complex.I + (Real.sqrt 3 : ℂ)) * (table1P T : ℂ) /
            (table1DeltaC T) ^ ((1 : ℂ) / 3) +
          8 * Complex.I * (Complex.I + (Real.sqrt 3 : ℂ)) *
            (table1DeltaC T) ^ ((1 : ℂ) / 3)) := by
  rw [table1M23C]

/-- Real value of the smallest positive Dirichlet eigenvalue on `(2, 3)`. -/
def table1M23 (T : ℝ) : ℝ := (table1M23C T).re

/-- Definitional unfolding of `table1M23`. -/
lemma table1M23_def (T : ℝ) : table1M23 T = (table1M23C T).re := by
  rw [table1M23]

/-- Symmetric-mode cubic polynomial for `2 < T < 3`. -/
def table1M23Cubic (T M : ℝ) : ℝ :=
  (T - 2) ^ 2 * M ^ 3 - 2 * (4 * T ^ 2 - 14 * T + 13) * M ^ 2 + 4 * T ^ 2 * M - 8

/-- Definitional unfolding of `table1M23Cubic`. -/
lemma table1M23Cubic_def (T M : ℝ) :
    table1M23Cubic T M =
      (T - 2) ^ 2 * M ^ 3 - 2 * (4 * T ^ 2 - 14 * T + 13) * M ^ 2 + 4 * T ^ 2 * M - 8 := by
  rw [table1M23Cubic]

/-- Antisymmetric-mode quadratic polynomial for `2 < T < 3`. -/
def table1M23AntiQuad (T M : ℝ) : ℝ :=
  (T - 2) ^ 2 * M ^ 2 - 2 * (2 * T ^ 2 - 6 * T + 5) * M + 4 * T

/-- Definitional unfolding of `table1M23AntiQuad`. -/
lemma table1M23AntiQuad_def (T M : ℝ) :
    table1M23AntiQuad T M =
      (T - 2) ^ 2 * M ^ 2 - 2 * (2 * T ^ 2 - 6 * T + 5) * M + 4 * T := by
  rw [table1M23AntiQuad]

/-- Positivity of `table1P T` for all `2 < T < 3`. -/
theorem table1P_pos {T : ℝ} (hT2 : 2 < T) (_hT3 : T < 3) : 0 < table1P T := by
  let u : ℝ := T - 2
  have hu : 0 < u := sub_pos.mpr hT2
  have hid : table1P T = 13 * u ^ 4 + 4 * u ^ 3 + 4 * u + 1 := by
    rw [table1P_def]; dsimp only [u]; ring
  rw [hid]
  positivity

/-- Negativity of `table1Rad T` for all `2 < T < 3` (casus irreducibilis). -/
theorem table1Rad_neg {T : ℝ} (hT2 : 2 < T) (hT3 : T < 3) : table1Rad T < 0 := by
  let u : ℝ := T - 2
  have hu0 : 0 < u := sub_pos.mpr hT2
  have hu1 : u < 1 := by dsimp only [u]; linarith
  have hid : table1Rad T =
      -(u ^ 4 * (3 * u ^ 8 + 24 * u ^ 7 + 25 * u ^ 6 + 74 * u ^ 5 + 42 * u ^ 4 +
        8 * u ^ 2 * (2 - u) + 18 * u + 3)) := by
    rw [table1Rad_def]; dsimp only [u]; ring
  rw [hid, neg_lt_zero]
  have h2u : 0 < 2 - u := by linarith
  positivity

private lemma table1A_pos {T : ℝ} (hT2 : 2 < T) (hT3 : T < 3) : 0 < table1A T := by
  let u : ℝ := T - 2
  have hu0 : 0 < u := sub_pos.mpr hT2
  have hu1 : u < 1 := by dsimp only [u]; linarith
  have hid : table1A T =
      46 * u ^ 6 + 15 * u ^ 5 + 3 * u ^ 2 * (2 - u ^ 2) + 2 * u ^ 3 + 6 * u + 1 := by
    rw [table1A]; dsimp only [u]; ring
  rw [hid]
  have h2u2 : 0 < 2 - u ^ 2 := by nlinarith
  positivity

private lemma table1DeltaC_props {T : ℝ} (hT2 : 2 < T) (hT3 : T < 3) :
    let Δ := table1DeltaC T
    let w := Δ ^ ((1 : ℂ) / 3)
    Δ.re = table1A T ∧ 0 < Δ.im ∧ Δ ≠ 0 ∧
      ‖w‖ ^ 2 = table1P T ∧
      (table1P T : ℂ) / w = star w ∧
      w ^ 3 = Δ ∧
      0 < w.re ∧ 0 < w.im ∧ Real.sqrt 3 * w.im < w.re := by
  intro Δ w
  have hP : 0 < table1P T := table1P_pos hT2 hT3
  have hrad : table1Rad T < 0 := table1Rad_neg hT2 hT3
  have hA : 0 < table1A T := table1A_pos hT2 hT3
  let r : ℝ := -table1Rad T
  have hr : 0 < r := neg_pos.mpr hrad
  have hsqrt_rad : Complex.sqrt (table1Rad T : ℂ) = Complex.I * (Real.sqrt r : ℂ) := by
    have hrC : (table1Rad T : ℂ) = ((-r : ℝ) : ℂ) := by simp [r]
    rw [hrC, Complex.sqrt_eq_real_add_ite]
    simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, Complex.ofReal_im,
      le_refl, ↓reduceIte, one_mul, abs_neg, abs_of_pos hr]
    have hadd : (r + -r) / 2 = 0 := by ring
    have hsub : (r - -r) / 2 = r := by ring
    rw [hadd, hsub, Real.sqrt_zero, Complex.ofReal_zero, zero_add, mul_comm Complex.I]
  have hΔ_eq : Δ = (table1A T : ℂ) + ((3 * Real.sqrt 3 * Real.sqrt r : ℝ) : ℂ) * Complex.I := by
    dsimp only [Δ]
    rw [table1DeltaC_def, show 2413 + T * (-7530 + T * (9762 + T * (-6734 +
      T * (2607 + T * (-537 + 46 * T))))) = table1A T from rfl, hsqrt_rad]
    push_cast; ring
  have hre_eq : Δ.re = table1A T := by rw [hΔ_eq]; simp
  have hre : 0 < Δ.re := by rw [hre_eq]; exact hA
  have him_eq : Δ.im = 3 * Real.sqrt 3 * Real.sqrt r := by
    rw [hΔ_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have him : 0 < Δ.im := by rw [him_eq]; positivity
  have hne : Δ ≠ 0 := fun h ↦ by rw [h] at hre; simp at hre
  have hnorm_sq : ‖Δ‖ ^ 2 = (table1P T) ^ 3 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hΔ_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, zero_add,
      Complex.mul_im, mul_one]
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by positivity)
    have hsqr : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr.le
    have hmul : (3 * Real.sqrt 3 * Real.sqrt r) * (3 * Real.sqrt 3 * Real.sqrt r) = 27 * r := by
      calc (3 * Real.sqrt 3 * Real.sqrt r) * (3 * Real.sqrt 3 * Real.sqrt r)
          = 9 * (Real.sqrt 3) ^ 2 * (Real.sqrt r) ^ 2 := by ring
        _ = 27 * r := by rw [hsq3, hsqr]; ring
    rw [hmul]
    dsimp only [r]
    rw [table1A, table1Rad_def, table1P_def]
    ring
  have hw3 : w ^ 3 = Δ := by
    dsimp only [w]
    rw [one_div]
    exact Complex.cpow_ofNat_inv_pow Δ 3
  have hw_norm : ‖w‖ ^ 2 = table1P T := by
    have hcub : (‖w‖ ^ 2) ^ 3 = (table1P T) ^ 3 := by
      calc (‖w‖ ^ 2) ^ 3 = (‖w‖ ^ 3) ^ 2 := by ring
        _ = ‖w ^ 3‖ ^ 2 := by rw [norm_pow]
        _ = ‖Δ‖ ^ 2 := by rw [hw3]
        _ = (table1P T) ^ 3 := hnorm_sq
    have hdiff : (‖w‖ ^ 2 - table1P T) *
        ((‖w‖ ^ 2) ^ 2 + ‖w‖ ^ 2 * table1P T + (table1P T) ^ 2) = 0 := by linarith
    have hpos_fac : 0 < (‖w‖ ^ 2) ^ 2 + ‖w‖ ^ 2 * table1P T + (table1P T) ^ 2 := by positivity
    linarith [(mul_eq_zero.mp hdiff).resolve_right hpos_fac.ne']
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, norm_zero, zero_pow two_ne_zero] at hw_norm; linarith
  have hP_div : (table1P T : ℂ) / w = star w := by
    rw [div_eq_iff hw_ne]
    have hmul : star w * w = (Complex.normSq w : ℂ) := by rw [mul_comm]; exact Complex.mul_conj w
    rw [hmul, Complex.normSq_eq_norm_sq, hw_norm]
  have harg_pos : 0 < Δ.arg := by
    rw [Complex.arg_of_re_nonneg hre.le]
    exact Real.arcsin_pos.mpr (div_pos him (norm_pos_iff.mpr hne))
  have harg_lt : Δ.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hw_exp : w = ((Real.exp (Real.log ‖Δ‖ / 3) : ℝ) : ℂ) *
      Complex.exp (((Δ.arg / 3 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [w]
    rw [Complex.cpow_def_of_ne_zero hne, ← Complex.re_add_im (Complex.log Δ),
      Complex.log_re, Complex.log_im, add_mul, Complex.exp_add, Complex.ofReal_exp]
    congr 2 <;> push_cast <;> ring
  have hw_re : w.re = Real.exp (Real.log ‖Δ‖ / 3) * Real.cos (Δ.arg / 3) := by
    rw [hw_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hw_im : w.im = Real.exp (Real.log ‖Δ‖ / 3) * Real.sin (Δ.arg / 3) := by
    rw [hw_exp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hθ0 : 0 < Δ.arg / 3 := by linarith
  have hθ1 : Δ.arg / 3 < Real.pi / 6 := by linarith
  have hcos_gt : Real.sqrt 3 / 2 < Real.cos (Δ.arg / 3) := by
    rw [← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos ⟨hθ0.le, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ1
  have hsin_gt : 0 < Real.sin (Δ.arg / 3) :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (Δ.arg / 3) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ1
  have hexp_pos : 0 < Real.exp (Real.log ‖Δ‖ / 3) := Real.exp_pos _
  have hw_re_pos : 0 < w.re := by
    rw [hw_re]
    exact mul_pos hexp_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3), hcos_gt])
  have hw_im_pos : 0 < w.im := by rw [hw_im]; exact mul_pos hexp_pos hsin_gt
  have hratio : Real.sqrt 3 * w.im < w.re := by
    rw [hw_re, hw_im]
    have h3 : Real.sqrt 3 * Real.sin (Δ.arg / 3) < Real.cos (Δ.arg / 3) := by
      have : Real.sqrt 3 * Real.sin (Δ.arg / 3) < Real.sqrt 3 * (1 / 2) :=
        mul_lt_mul_of_pos_left hsin_lt (Real.sqrt_pos.mpr (by norm_num))
      linarith
    nlinarith
  exact ⟨hre_eq, him, hne, hw_norm, hP_div, hw3, hw_re_pos, hw_im_pos, hratio⟩

private lemma table1M23C_formula {T : ℝ} (hT2 : 2 < T) (hT3 : T < 3) :
    let w := (table1DeltaC T) ^ ((1 : ℂ) / 3)
    table1M23C T =
      (((2 * (4 * T ^ 2 - 14 * T + 13) + 2 * (-w.re - Real.sqrt 3 * w.im)) /
        (3 * (T - 2) ^ 2) : ℝ) : ℂ) := by
  intro w
  obtain ⟨-, -, -, -, hP_div, -, -, -, -⟩ := table1DeltaC_props hT2 hT3
  have hd24_ne : ((24 * (-2 + T) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < 24 * (-2 + T) ^ 2 := by
      rw [show -2 + T = T - 2 by ring]
      positivity
    exact_mod_cast hpos.ne'
  rw [table1M23C_def,
    mul_div_assoc (8 * Complex.I * (-Complex.I + (Real.sqrt 3 : ℂ))) (table1P T : ℂ) w,
    hP_div, one_div_mul_eq_div, div_eq_iff hd24_ne]
  have hrhs :
      (((2 * (4 * T ^ 2 - 14 * T + 13) + 2 * (-w.re - Real.sqrt 3 * w.im)) /
        (3 * (T - 2) ^ 2) : ℝ) : ℂ) * ((24 * (-2 + T) ^ 2 : ℝ) : ℂ) =
      ((8 * (2 * (4 * T ^ 2 - 14 * T + 13) + 2 * (-w.re - Real.sqrt 3 * w.im)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [(sub_pos.mpr hT2).ne']
    ring
  rw [hrhs, Complex.ext_iff]
  dsimp only [w]
  constructor
  · simp [Complex.add_re, Complex.sub_re, Complex.mul_re, pow_two]
    ring
  · simp [Complex.add_im, Complex.sub_im, Complex.mul_im, pow_two]

/-- Reality of the explicit complex eigenvalue expression on `(2, 3)`. -/
theorem table1M23C_im_zero {T : ℝ} (hT2 : 2 < T) (hT3 : T < 3) :
    (table1M23C T).im = 0 := by
  rw [table1M23C_formula hT2 hT3, Complex.ofReal_im]

private lemma table1M23Cubic_factorization {T : ℝ} (hT2 : 2 < T) (hT3 : T < 3) :
    ∃ r₁ r₃ : ℝ, table1M23 T < r₃ ∧ r₃ < r₁ ∧ 1 < r₁ ∧
      ∀ M : ℝ, table1M23Cubic T M = (T - 2) ^ 2 * (M - r₁) * (M - table1M23 T) * (M - r₃) := by
  let w := (table1DeltaC T) ^ ((1 : ℂ) / 3)
  let u₁ : ℝ := 2 * w.re
  let u₂ : ℝ := -w.re - Real.sqrt 3 * w.im
  let u₃ : ℝ := -w.re + Real.sqrt 3 * w.im
  let r₁ : ℝ := (2 * (4 * T ^ 2 - 14 * T + 13) + 2 * u₁) / (3 * (T - 2) ^ 2)
  let r₂ : ℝ := (2 * (4 * T ^ 2 - 14 * T + 13) + 2 * u₂) / (3 * (T - 2) ^ 2)
  let r₃ : ℝ := (2 * (4 * T ^ 2 - 14 * T + 13) + 2 * u₃) / (3 * (T - 2) ^ 2)
  obtain ⟨hΔ_re, -, -, hw_norm, -, hw3, hw_re_pos, hw_im_pos, hratio⟩ := table1DeltaC_props hT2 hT3
  have hw_norm' : w.re ^ 2 + w.im ^ 2 = table1P T := by
    rw [← hw_norm, Complex.sq_norm, Complex.normSq_apply]; ring
  have hw3_re : w.re ^ 3 - 3 * w.re * w.im ^ 2 = table1A T := by
    have hre : (w ^ 3).re = (table1DeltaC T).re := congrArg Complex.re hw3
    have h3 : (w ^ 3).re = w.re ^ 3 - 3 * w.re * w.im ^ 2 := by
      simp [pow_three, Complex.mul_re]; ring
    linarith
  have hdep : ∀ z : ℝ,
      (z - u₁) * (z - u₂) * (z - u₃) = z ^ 3 - 3 * table1P T * z - 2 * table1A T := by
    intro z
    have h3 : (z - u₁) * (z - u₂) * (z - u₃) =
        (z - 2 * w.re) * ((z + w.re) ^ 2 - (Real.sqrt 3) ^ 2 * w.im ^ 2) := by
      dsimp only [u₁, u₂, u₃]; ring
    rw [h3, Real.sq_sqrt (by positivity), ← hw_norm', ← hw3_re]
    ring
  have hr2_eq : table1M23 T = r₂ := by
    rw [table1M23_def, table1M23C_formula hT2 hT3, Complex.ofReal_re]
  have hr2_lt_r3 : r₂ < r₃ := by
    dsimp only [r₂, r₃, u₂, u₃]
    refine div_lt_div_of_pos_right ?_ (by positivity : 0 < 3 * (T - 2) ^ 2)
    have : 0 < Real.sqrt 3 * w.im := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hw_im_pos
    linarith
  have hr3_lt_r1 : r₃ < r₁ := by
    dsimp only [r₃, r₁, u₃, u₁]
    exact div_lt_div_of_pos_right (by linarith) (by positivity : 0 < 3 * (T - 2) ^ 2)
  have hr1_gt1 : 1 < r₁ := by
    dsimp only [r₁, u₁]
    rw [lt_div_iff₀ (by positivity : 0 < 3 * (T - 2) ^ 2)]
    have hquad_pos : 0 < 2 * (4 * T ^ 2 - 14 * T + 13) - 3 * (T - 2) ^ 2 := by
      rw [show 2 * (4 * T ^ 2 - 14 * T + 13) - 3 * (T - 2) ^ 2 =
        5 * (T - 8 / 5) ^ 2 + 6 / 5 by ring]
      positivity
    linarith
  refine ⟨r₁, r₃, hr2_eq ▸ hr2_lt_r3, hr3_lt_r1, hr1_gt1, fun M ↦ ?_⟩
  rw [hr2_eq]
  let z : ℝ := (3 * (T - 2) ^ 2 * M - 2 * (4 * T ^ 2 - 14 * T + 13)) / 2
  have hMz : M = (2 * (4 * T ^ 2 - 14 * T + 13) + 2 * z) / (3 * (T - 2) ^ 2) := by
    dsimp only [z]; field_simp [(sub_pos.mpr hT2).ne']; ring
  have hfac : (T - 2) ^ 2 * (M - r₁) * (M - r₂) * (M - r₃) =
      8 * ((z - u₁) * (z - u₂) * (z - u₃)) / (27 * (T - 2) ^ 4) := by
    dsimp only [r₁, r₂, r₃]; rw [hMz]; field_simp [(sub_pos.mpr hT2).ne']; ring
  rw [hfac, hdep z]
  dsimp only [z]
  rw [table1M23Cubic_def, table1P_def, table1A]
  field_simp [(sub_pos.mpr hT2).ne']
  ring

/-- The real root `table1M23 T` satisfies the symmetric-mode cubic equation on `(2, 3)`. -/
theorem table1M23_cubic_eq_zero {T : ℝ} (hT2 : 2 < T) (hT3 : T < 3) :
    (T - 2) ^ 2 * (table1M23 T) ^ 3 - 2 * (4 * T ^ 2 - 14 * T + 13) * (table1M23 T) ^ 2 +
      4 * T ^ 2 * table1M23 T - 8 = 0 := by
  obtain ⟨r₁, r₃, -, -, -, hfac⟩ := table1M23Cubic_factorization hT2 hT3
  rw [← table1M23Cubic_def, hfac (table1M23 T), sub_self, mul_zero, zero_mul]

private def spline23Base (T M wm2 t : ℝ) : ℝ :=
  (-M * wm2 / 2) * t ^ 2 + (-M * wm2 / 2 * (T + 2) + wm2 / (T - 2)) * t +
    (-M * wm2 / 2 * (2 * T) + wm2 * T / (T - 2))

private lemma spline23Base_mul {T M wm2 t : ℝ} (hT : T ≠ 2) :
    2 * (T - 2) * spline23Base T M wm2 t = (t + T) * (2 * wm2 - M * wm2 * (T - 2) * (t + 2)) := by
  rw [spline23Base]
  field_simp [sub_ne_zero.mpr hT]
  ring

private def spline23 (T M wm2 wm1 w0 w1 w2 t : ℝ) : ℝ :=
  spline23Base T M wm2 t +
    M * (wm2 - wm1) * ramp2 (-2) t + M * (wm1 - w0) * ramp2 (-1) t +
    M * (w0 - w1) * ramp2 1 t + M * (w1 - w2) * ramp2 2 t

private lemma spline23_isW21On (T M wm2 wm1 w0 w1 w2 : ℝ) :
    IsW21On T (spline23 T M wm2 wm1 w0 w1 w2) := by
  have hb : IsC1AC T (spline23Base T M wm2) := isC1AC_poly2 T _ _ _
  have h1 := isC1AC_const_mul (c := M * (wm2 - wm1)) (isC1AC_ramp2 T (-2))
  have h2 := isC1AC_const_mul (c := M * (wm1 - w0)) (isC1AC_ramp2 T (-1))
  have h3 := isC1AC_const_mul (c := M * (w0 - w1)) (isC1AC_ramp2 T 1)
  have h4 := isC1AC_const_mul (c := M * (w1 - w2)) (isC1AC_ramp2 T 2)
  exact isC1AC_to_isW21On
    (isC1AC_add (isC1AC_add (isC1AC_add (isC1AC_add hb h1) h2) h3) h4)

private lemma spline23_hasDerivAt_deriv (T M wm2 wm1 w0 w1 w2 : ℝ) {t : ℝ}
    (ht_m2 : t ≠ -2) (ht_m1 : t ≠ -1) (ht_p1 : t ≠ 1) (ht_p2 : t ≠ 2) :
    HasDerivAt (deriv (spline23 T M wm2 wm1 w0 w1 w2))
      (-M * (if t < -2 then wm2 else if t < -1 then wm1 else
        if t < 1 then w0 else if t < 2 then w1 else w2)) t := by
  have hb_cd : ContDiff ℝ 1 (spline23Base T M wm2) := (isC1AC_poly2 T _ _ _).1
  have h1_cd : ContDiff ℝ 1 (fun x ↦ M * (wm2 - wm1) * ramp2 (-2) x) :=
    (isC1AC_const_mul (isC1AC_ramp2 T (-2))).1
  have h2_cd : ContDiff ℝ 1 (fun x ↦ M * (wm1 - w0) * ramp2 (-1) x) :=
    (isC1AC_const_mul (isC1AC_ramp2 T (-1))).1
  have h3_cd : ContDiff ℝ 1 (fun x ↦ M * (w0 - w1) * ramp2 1 x) :=
    (isC1AC_const_mul (isC1AC_ramp2 T 1)).1
  have h4_cd : ContDiff ℝ 1 (fun x ↦ M * (w1 - w2) * ramp2 2 x) :=
    (isC1AC_const_mul (isC1AC_ramp2 T 2)).1
  have hder : deriv (spline23 T M wm2 wm1 w0 w1 w2) =
      fun x ↦ deriv (spline23Base T M wm2) x +
        M * (wm2 - wm1) * deriv (ramp2 (-2)) x +
        M * (wm1 - w0) * deriv (ramp2 (-1)) x +
        M * (w0 - w1) * deriv (ramp2 1) x +
        M * (w1 - w2) * deriv (ramp2 2) x := by
    ext x
    have h12 : HasDerivAt (fun y ↦ spline23Base T M wm2 y + M * (wm2 - wm1) * ramp2 (-2) y)
        (deriv (spline23Base T M wm2) x + M * (wm2 - wm1) * deriv (ramp2 (-2)) x) x :=
      (hb_cd.differentiable one_ne_zero x).hasDerivAt.fun_add
        ((h1_cd.differentiable one_ne_zero x).hasDerivAt.congr_deriv
          (deriv_const_mul _ ((isC1AC_ramp2 T (-2)).1.differentiable one_ne_zero x)))
    have h3 : HasDerivAt (fun y ↦ M * (wm1 - w0) * ramp2 (-1) y)
        (M * (wm1 - w0) * deriv (ramp2 (-1)) x) x :=
      (h2_cd.differentiable one_ne_zero x).hasDerivAt.congr_deriv
        (deriv_const_mul _ ((isC1AC_ramp2 T (-1)).1.differentiable one_ne_zero x))
    have h4 : HasDerivAt (fun y ↦ M * (w0 - w1) * ramp2 1 y)
        (M * (w0 - w1) * deriv (ramp2 1) x) x :=
      (h3_cd.differentiable one_ne_zero x).hasDerivAt.congr_deriv
        (deriv_const_mul _ ((isC1AC_ramp2 T 1).1.differentiable one_ne_zero x))
    have h5 : HasDerivAt (fun y ↦ M * (w1 - w2) * ramp2 2 y)
        (M * (w1 - w2) * deriv (ramp2 2) x) x :=
      (h4_cd.differentiable one_ne_zero x).hasDerivAt.congr_deriv
        (deriv_const_mul _ ((isC1AC_ramp2 T 2).1.differentiable one_ne_zero x))
    exact (((h12.fun_add h3).fun_add h4).fun_add h5).deriv
  rw [hder]
  have hd_base : HasDerivAt (deriv (spline23Base T M wm2)) (2 * (-M * wm2 / 2)) t :=
    hasDerivAt_deriv_poly2 _ _ _ t
  have hsum := (((hd_base.fun_add
    (hasDerivAt_deriv_ramp2_term (M * (wm2 - wm1)) (-2) ht_m2)).fun_add
    (hasDerivAt_deriv_ramp2_term (M * (wm1 - w0)) (-1) ht_m1)).fun_add
    (hasDerivAt_deriv_ramp2_term (M * (w0 - w1)) 1 ht_p1)).fun_add
    (hasDerivAt_deriv_ramp2_term (M * (w1 - w2)) 2 ht_p2)
  refine hsum.congr_deriv ?_
  by_cases h1 : t < -2 <;> by_cases h2 : t < -1 <;> by_cases h3 : t < 1 <;>
    by_cases h4 : t < 2 <;> simp [h1, h2, h3, h4] <;> linarith

private lemma isDirichletEigenPiecewise_of_spline23 {T M wm2 wm1 w0 w1 w2 : ℝ}
    (hT2 : 2 < T) (hT3 : T < 3)
    (heq0 : (2 - M) * w0 = wm1 + w1)
    (heqm2 : wm2 - M * wm2 / 2 * (T - 2) ^ 2 = (T - 2) * (wm1 - wm2 + M * wm1 / 2))
    (heqp2 : (T - 2) * (w2 - w1 - M * w1 / 2) = -w2 + M * w2 / 2 * (T - 2) ^ 2)
    (heqm1 : 2 * (wm1 - wm2 - M * wm1 / 2) = w1 - wm1 + 2 * M * w0)
    (heqp1 : w1 - wm1 - 2 * M * w0 = 2 * (w2 - w1 + M * w1 / 2))
    (hnonzero : w0 ≠ 0 ∨ w1 ≠ 0) :
    IsDirichletEigenPiecewise T M := by
  have hden : 2 * (T - 2) ≠ 0 := by positivity
  have hz_negT : spline23 T M wm2 wm1 w0 w1 w2 (-T) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hden
    rw [spline23, mul_add, mul_add, mul_add, mul_add, spline23Base_mul hT2.ne',
      ramp2_of_le (by linarith), ramp2_of_le (by linarith), ramp2_of_le (by linarith),
      ramp2_of_le (by linarith)]
    ring
  have hz_m2 : spline23 T M wm2 wm1 w0 w1 w2 (-2) = wm2 := by
    rw [← sub_eq_zero]; apply (mul_eq_zero.mp _).resolve_left hden
    rw [spline23, mul_sub, mul_add, mul_add, mul_add, mul_add, spline23Base_mul hT2.ne',
      ramp2_of_le le_rfl, ramp2_of_le (by linarith), ramp2_of_le (by linarith),
      ramp2_of_le (by linarith)]
    ring
  have hz_m1 : spline23 T M wm2 wm1 w0 w1 w2 (-1) = wm1 := by
    rw [← sub_eq_zero]; apply (mul_eq_zero.mp _).resolve_left hden
    rw [spline23, mul_sub, mul_add, mul_add, mul_add, mul_add, spline23Base_mul hT2.ne',
      ramp2_of_ge (by linarith), ramp2_of_le le_rfl, ramp2_of_le (by linarith),
      ramp2_of_le (by linarith)]
    linear_combination 2 * heqm2
  have hz_0 : spline23 T M wm2 wm1 w0 w1 w2 0 = w0 := by
    rw [← sub_eq_zero]; apply (mul_eq_zero.mp _).resolve_left hden
    rw [spline23, mul_sub, mul_add, mul_add, mul_add, mul_add, spline23Base_mul hT2.ne',
      ramp2_of_ge (by linarith), ramp2_of_ge (by linarith), ramp2_of_le (by linarith),
      ramp2_of_le (by linarith)]
    linear_combination (2 - T) * heq0 + 4 * heqm2 + (T - 2) * heqm1
  have hz_p1 : spline23 T M wm2 wm1 w0 w1 w2 1 = w1 := by
    rw [← sub_eq_zero]; apply (mul_eq_zero.mp _).resolve_left hden
    rw [spline23, mul_sub, mul_add, mul_add, mul_add, mul_add, spline23Base_mul hT2.ne',
      ramp2_of_ge (by linarith), ramp2_of_ge (by linarith), ramp2_of_le le_rfl,
      ramp2_of_le (by linarith)]
    linear_combination 6 * heqm2 + 2 * (T - 2) * heqm1
  have hz_p2 : spline23 T M wm2 wm1 w0 w1 w2 2 = w2 := by
    rw [← sub_eq_zero]; apply (mul_eq_zero.mp _).resolve_left hden
    rw [spline23, mul_sub, mul_add, mul_add, mul_add, mul_add, spline23Base_mul hT2.ne',
      ramp2_of_ge (by linarith), ramp2_of_ge (by linarith), ramp2_of_ge (by linarith),
      ramp2_of_le le_rfl]
    linear_combination 8 * heqm2 + 3 * (T - 2) * heqm1 + (T - 2) * heqp1
  have hz_T : spline23 T M wm2 wm1 w0 w1 w2 T = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hden
    rw [spline23, mul_add, mul_add, mul_add, mul_add, spline23Base_mul hT2.ne',
      ramp2_of_ge (by linarith), ramp2_of_ge (by linarith), ramp2_of_ge (by linarith),
      ramp2_of_ge (by linarith)]
    linear_combination 2 * (T + 2) * heqm2 + 2 * (T - 2) * heqp2 +
      (T - 2) * (T + 1) * heqm1 + (T - 2) * (T - 1) * heqp1
  rw [isDirichletEigenPiecewise_iff, isDirichletEigenFull_def]
  refine ⟨spline23 T M wm2 wm1 w0 w1 w2, spline23_isW21On T M wm2 wm1 w0 w1 w2, ?_,
    hz_negT, hz_T, ?_⟩
  · rcases hnonzero with h0 | hp1
    · exact ⟨0, mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩, by rwa [hz_0]⟩
    · exact ⟨1, mem_symInterval_iff.mpr ⟨by linarith, by linarith⟩, by rwa [hz_p1]⟩
  · refine ae_symInterval_of_finite_bad
      (((((Set.finite_singleton T |>.insert (-T)).insert 2).insert (-2)).insert 1).insert (-1))
      fun t ht hnot ↦ ?_
    rw [mem_symInterval_iff] at ht
    have hnt : t ≠ -T ∧ t ≠ T ∧ t ≠ -2 ∧ t ≠ -1 ∧ t ≠ 1 ∧ t ≠ 2 :=
      ⟨fun h ↦ hnot (by simp [h]), fun h ↦ hnot (by simp [h]),
        fun h ↦ hnot (by simp [h]), fun h ↦ hnot (by simp [h]),
        fun h ↦ hnot (by simp [h]), fun h ↦ hnot (by simp [h])⟩
    have hderiv := spline23_hasDerivAt_deriv T M wm2 wm1 w0 w1 w2
      hnt.2.2.1 hnt.2.2.2.1 hnt.2.2.2.2.1 hnt.2.2.2.2.2
    have ht_lt : -T < t ∧ t < T :=
      ⟨lt_of_le_of_ne ht.1 hnt.1.symm, lt_of_le_of_ne ht.2 hnt.2.1⟩
    rcases lt_or_gt_of_ne hnt.2.2.1 with hm2 | hm2
    · rw [piecewiseArg_eq_neg_two_of_Ioo ⟨by linarith, hm2⟩, hz_m2]; simpa [hm2] using hderiv
    · rcases lt_or_gt_of_ne hnt.2.2.2.1 with hm1 | hm1
      · rw [piecewiseArg_eq_neg_one_of_Ioo ⟨hm2, hm1⟩, hz_m1]
        simpa [not_lt.mpr hm2.le, hm1] using hderiv
      · rcases lt_or_gt_of_ne hnt.2.2.2.2.1 with hp1 | hp1
        · rw [piecewiseArg_eq_zero_of_Ioo ⟨hm1, hp1⟩, hz_0]
          simpa [not_lt.mpr hm2.le, not_lt.mpr hm1.le, hp1] using hderiv
        · rcases lt_or_gt_of_ne hnt.2.2.2.2.2 with hp2 | hp2
          · rw [piecewiseArg_eq_one_of_Ioo ⟨hp1, hp2⟩, hz_p1]
            simpa [not_lt.mpr hm2.le, not_lt.mpr hm1.le, not_lt.mpr hp1.le, hp2] using hderiv
          · rw [piecewiseArg_eq_two_of_Ioo ⟨hp2, by linarith⟩, hz_p2]
            simpa [not_lt.mpr hm2.le, not_lt.mpr hm1.le, not_lt.mpr hp1.le,
              not_lt.mpr hp2.le] using hderiv

/-- Complete characterization of Dirichlet eigenvalues of the unshifted piecewise problem for
`2 < T < 3`, decomposing into the symmetric-mode cubic and antisymmetric-mode quadratic. -/
theorem isDirichletEigenPiecewise_of_two_lt_three {T : ℝ} (hT2 : 2 < T) (hT3 : T < 3) (M : ℝ) :
    IsDirichletEigenPiecewise T M ↔
      table1M23Cubic T M = 0 ∨ table1M23AntiQuad T M = 0 := by
  constructor
  · intro heig
    rw [isDirichletEigenPiecewise_iff, isDirichletEigenFull_def] at heig
    rcases heig with ⟨z, hzW21, ⟨t₀, ht₀, hzt₀⟩, hznegT, hzT, hae⟩
    have hae_LL := ae_hasDerivAt_cell le_rfl (by linarith)
      (fun t ht ↦ piecewiseArg_eq_neg_two_of_Ioo ⟨by linarith [ht.1], ht.2⟩) hae
    have hae_LM := ae_hasDerivAt_cell (by linarith) (by linarith)
      (fun t ht ↦ piecewiseArg_eq_neg_one_of_Ioo ht) hae
    have hae_MM := ae_hasDerivAt_cell (by linarith) (by linarith)
      (fun t ht ↦ piecewiseArg_eq_zero_of_Ioo ht) hae
    have hae_RM := ae_hasDerivAt_cell (by linarith) (by linarith)
      (fun t ht ↦ piecewiseArg_eq_one_of_Ioo ht) hae
    have hae_RR := ae_hasDerivAt_cell (by linarith) le_rfl
      (fun t ht ↦ piecewiseArg_eq_two_of_Ioo ⟨ht.1, by linarith [ht.2]⟩) hae
    obtain ⟨αLL, βLL, hdLL, hqLL⟩ :=
      quad_on_cell le_rfl (by linarith : -T < -2) (by linarith) hzW21 hae_LL
    obtain ⟨αLM, βLM, hdLM, hqLM⟩ :=
      quad_on_cell (by linarith) (by linarith : (-2 : ℝ) < -1) (by linarith) hzW21 hae_LM
    obtain ⟨αMM, βMM, hdMM, hqMM⟩ :=
      quad_on_cell (by linarith) (by linarith : (-1 : ℝ) < 1) (by linarith) hzW21 hae_MM
    obtain ⟨αRM, βRM, hdRM, hqRM⟩ :=
      quad_on_cell (by linarith) (by linarith : (1 : ℝ) < 2) (by linarith) hzW21 hae_RM
    obtain ⟨αRR, βRR, hdRR, hqRR⟩ :=
      quad_on_cell (by linarith) (by linarith : 2 < T) le_rfl hzW21 hae_RR
    have hslLL := (quad_cell_slopes (by linarith : -T ≤ -2) hdLL hqLL).2
    have hslLM := quad_cell_slopes (by linarith : (-2 : ℝ) ≤ -1) hdLM hqLM
    have hslMM := quad_cell_slopes (by linarith : (-1 : ℝ) ≤ 1) hdMM hqMM
    have hslRM := quad_cell_slopes (by linarith : (1 : ℝ) ≤ 2) hdRM hqRM
    have hslRR := (quad_cell_slopes (by linarith : 2 ≤ T) hdRR hqRR).1
    rw [hznegT] at hslLL
    rw [hzT] at hslRR
    have heq_0 : (2 - M) * z 0 = z (-1) + z 1 := by
      linarith [hqMM (-1) ⟨le_rfl, by linarith⟩, hqMM 0 ⟨by linarith, by linarith⟩,
        hqMM 1 ⟨by linarith, le_rfl⟩]
    have heq_m2 : z (-2) - M * z (-2) / 2 * (T - 2) ^ 2 =
        (T - 2) * (z (-1) - z (-2) + M * z (-1) / 2) := by
      linear_combination -hslLL + (T - 2) * hslLM.1
    have heq_p2 : (T - 2) * (z 2 - z 1 - M * z 1 / 2) =
        -z 2 + M * z 2 / 2 * (T - 2) ^ 2 := by
      linear_combination -(T - 2) * hslRM.2 + hslRR
    have heq_m1 : 2 * (z (-1) - z (-2) - M * z (-1) / 2) = z 1 - z (-1) + 2 * M * z 0 := by
      linear_combination -2 * hslLM.2 + hslMM.1
    have heq_p1 : z 1 - z (-1) - 2 * M * z 0 = 2 * (z 2 - z 1 + M * z 1 / 2) := by
      linear_combination -hslMM.2 + 2 * hslRM.1
    let s₀ : ℝ := z 0
    let s₁ : ℝ := (z (-1) + z 1) / 2
    let s₂ : ℝ := (z (-2) + z 2) / 2
    let a₁ : ℝ := (z 1 - z (-1)) / 2
    let a₂ : ℝ := (z 2 - z (-2)) / 2
    have hs1_eq : s₁ = (1 - M / 2) * s₀ := by dsimp only [s₁, s₀]; linarith [heq_0]
    have hs2_eq : s₂ = (1 - M / 2) * s₁ - M * s₀ := by
      dsimp only [s₂, s₁, s₀]; linarith [heq_m1, heq_p1]
    have ha2_eq : a₂ = (2 - M / 2) * a₁ := by
      dsimp only [a₂, a₁]; linarith [heq_m1, heq_p1]
    have hcubic_s0 : table1M23Cubic T M * s₀ = 0 := by
      rw [table1M23Cubic_def]
      linear_combination
        (-(T - 2) ^ 2 * M ^ 2 + 2 * (T - 1) ^ 2 * M - 4) * heq_0 -
        4 * heq_m2 - 4 * heq_p2 +
        ((T - 2) ^ 2 * M - 2 * (T - 1)) * (heq_m1 + heq_p1)
    have hquad_a1 : table1M23AntiQuad T M * a₁ = 0 := by
      rw [table1M23AntiQuad_def]
      linear_combination
        2 * (heq_p2 - heq_m2) + ((T - 2) ^ 2 * M - 2 * (T - 1)) / 2 * (heq_m1 - heq_p1)
    by_cases hs0_eq : s₀ = 0
    · by_cases ha1_eq : a₁ = 0
      · have hs1_0 : s₁ = 0 := by rw [hs1_eq, hs0_eq, mul_zero]
        have hs2_0 : s₂ = 0 := by rw [hs2_eq, hs1_0, hs0_eq]; ring
        have ha2_0 : a₂ = 0 := by rw [ha2_eq, ha1_eq, mul_zero]
        have hz0_0 : z 0 = 0 := hs0_eq
        have hzm1_0 : z (-1) = 0 := by dsimp only [s₁, a₁] at hs1_0 ha1_eq; linarith
        have hzp1_0 : z 1 = 0 := by dsimp only [s₁, a₁] at hs1_0 ha1_eq; linarith
        have hzm2_0 : z (-2) = 0 := by dsimp only [s₂, a₂] at hs2_0 ha2_0; linarith
        have hzp2_0 : z 2 = 0 := by dsimp only [s₂, a₂] at hs2_0 ha2_0; linarith
        have hLL := quad_cell_zero_of_endpoints (by linarith)
          (fun t ht ↦ by simpa [hzm2_0] using hqLL t ht) hznegT hzm2_0 (by linarith)
        have hLM := quad_cell_zero_of_endpoints (by linarith)
          (fun t ht ↦ by simpa [hzm1_0] using hqLM t ht) hzm2_0 hzm1_0 (by linarith)
        have hMM := quad_cell_zero_of_endpoints (by linarith)
          (fun t ht ↦ by simpa [hz0_0] using hqMM t ht) hzm1_0 hzp1_0 (by linarith)
        have hRM := quad_cell_zero_of_endpoints (by linarith)
          (fun t ht ↦ by simpa [hzp1_0] using hqRM t ht) hzp1_0 hzp2_0 (by linarith)
        have hRR := quad_cell_zero_of_endpoints (by linarith)
          (fun t ht ↦ by simpa [hzp2_0] using hqRR t ht) hzp2_0 hzT (by linarith)
        exfalso
        rw [mem_symInterval_iff] at ht₀
        rcases le_or_gt t₀ (-2) with h1 | h1
        · exact hzt₀ (hLL t₀ ⟨ht₀.1, h1⟩)
        · rcases le_or_gt t₀ (-1) with h2 | h2
          · exact hzt₀ (hLM t₀ ⟨h1.le, h2⟩)
          · rcases le_or_gt t₀ 1 with h3 | h3
            · exact hzt₀ (hMM t₀ ⟨h2.le, h3⟩)
            · rcases le_or_gt t₀ 2 with h4 | h4
              · exact hzt₀ (hRM t₀ ⟨h3.le, h4⟩)
              · exact hzt₀ (hRR t₀ ⟨h4.le, ht₀.2⟩)
      · exact Or.inr ((mul_eq_zero.mp hquad_a1).resolve_right ha1_eq)
    · exact Or.inl ((mul_eq_zero.mp hcubic_s0).resolve_right hs0_eq)
  · rintro (hcubic | hquad)
    · rw [table1M23Cubic_def] at hcubic
      let wm1 : ℝ := 1 - M / 2
      let wm2 : ℝ := (1 - M / 2) ^ 2 - M
      exact isDirichletEigenPiecewise_of_spline23 hT2 hT3 (wm2 := wm2) (wm1 := wm1) (w0 := 1)
        (w1 := wm1) (w2 := wm2) (by dsimp only [wm1]; ring)
        (by dsimp only [wm2, wm1]; linear_combination -(1 / 8 : ℝ) * hcubic)
        (by dsimp only [wm2, wm1]; linear_combination -(1 / 8 : ℝ) * hcubic)
        (by dsimp only [wm2, wm1]; ring) (by dsimp only [wm2, wm1]; ring) (Or.inl one_ne_zero)
    · rw [table1M23AntiQuad_def] at hquad
      exact isDirichletEigenPiecewise_of_spline23 hT2 hT3 (wm2 := -(2 - M / 2)) (wm1 := -1)
        (w0 := 0) (w1 := 1) (w2 := 2 - M / 2) (by ring)
        (by linear_combination -(1 / 4 : ℝ) * hquad) (by linear_combination (1 / 4 : ℝ) * hquad)
        (by ring) (by ring) (Or.inr one_ne_zero)

private lemma table1M23_pos_and_lt_one {T : ℝ} (hT2 : 2 < T) (hT3 : T < 3) :
    0 < table1M23 T ∧ table1M23 T < 1 := by
  obtain ⟨r₁, r₃, hr2_lt_r3, hr3_lt_r1, hr1_gt1, hfac⟩ :=
    table1M23Cubic_factorization hT2 hT3
  have hcubic_neg : ∀ M : ℝ, M ≤ 0 → table1M23Cubic T M < 0 := fun M hM ↦ by
    rw [table1M23Cubic_def]
    have hcoeff : 0 < 4 * T ^ 2 - 14 * T + 13 := by
      rw [show 4 * T ^ 2 - 14 * T + 13 = 4 * (T - 7 / 4) ^ 2 + 3 / 4 by ring]; positivity
    have h1 : (T - 2) ^ 2 * M ^ 3 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ((by decide : Odd 3).pow_nonpos hM)
    have h2 : 0 ≤ 2 * (4 * T ^ 2 - 14 * T + 13) * M ^ 2 := by positivity
    have h3 : 4 * T ^ 2 * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hM
    linarith
  have hr2_pos : 0 < table1M23 T := by
    by_contra hle
    push Not at hle
    have hzero : table1M23Cubic T (table1M23 T) = 0 := by
      rw [hfac (table1M23 T), sub_self, mul_zero, zero_mul]
    linarith [hcubic_neg (table1M23 T) hle]
  have hcubic_at_one : 0 < table1M23Cubic T 1 := by
    rw [table1M23Cubic_def]
    have hid : (T - 2) ^ 2 * 1 ^ 3 - 2 * (4 * T ^ 2 - 14 * T + 13) * 1 ^ 2 + 4 * T ^ 2 * 1 - 8 =
        3 * (6 - (T - 4) ^ 2) := by ring
    rw [hid]
    have hT4 : (T - 4) ^ 2 < 4 := by nlinarith
    linarith
  rw [hfac 1] at hcubic_at_one
  refine ⟨hr2_pos, ?_⟩
  by_contra hle
  push Not at hle
  have h1r1 : 1 - r₁ < 0 := by linarith
  have h1r2 : 1 - table1M23 T ≤ 0 := by linarith
  have h1r3 : 1 - r₃ < 0 := by linarith
  have hpos_tm : 0 < (T - 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr hT2)
  have hprod1 : 0 ≤ (1 - r₁) * (1 - table1M23 T) := mul_nonneg_of_nonpos_of_nonpos h1r1.le h1r2
  have hprod2 : (1 - r₁) * (1 - table1M23 T) * (1 - r₃) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hprod1 h1r3.le
  nlinarith

/-- Verification that `table1M23 T` is a positive Dirichlet eigenvalue for all `2 < T < 3`. -/
theorem isDirichletEigenPiecewise_table1M23 {T : ℝ} (hT2 : 2 < T) (hT3 : T < 3) :
    0 < table1M23 T ∧ IsDirichletEigenPiecewise T (table1M23 T) := by
  refine ⟨(table1M23_pos_and_lt_one hT2 hT3).1, ?_⟩
  rw [isDirichletEigenPiecewise_of_two_lt_three hT2 hT3]
  left
  rw [table1M23Cubic_def]
  exact table1M23_cubic_eq_zero hT2 hT3

/-- For all `2 < T < 3`, `table1M23 T` is the smallest Dirichlet eigenvalue of the unshifted
piecewise problem. -/
theorem table1M23_is_smallest_root {T M : ℝ} (hT2 : 2 < T) (hT3 : T < 3)
    (heig : IsDirichletEigenPiecewise T M) : table1M23 T ≤ M := by
  rw [isDirichletEigenPiecewise_of_two_lt_three hT2 hT3] at heig
  obtain ⟨r₁, r₃, hr2_lt_r3, hr3_lt_r1, hr1_gt1, hfac⟩ :=
    table1M23Cubic_factorization hT2 hT3
  have hlt1 := (table1M23_pos_and_lt_one hT2 hT3).2
  rcases heig with hcubic | hquad
  · rw [hfac M] at hcubic
    have hTm2 : (T - 2) ^ 2 ≠ 0 := (sq_pos_of_pos (sub_pos.mpr hT2)).ne'
    rcases mul_eq_zero.mp hcubic with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hTm2); linarith
      · have := sub_eq_zero.mp h2; linarith
    · have := sub_eq_zero.mp h3; linarith
  · have hquad_pos : ∀ x : ℝ, x ≤ 1 → 0 < table1M23AntiQuad T x := fun x hx ↦ by
      rw [table1M23AntiQuad_def]
      have hid : (T - 2) ^ 2 * x ^ 2 - 2 * (2 * T ^ 2 - 6 * T + 5) * x + 4 * T =
          (T - 2) ^ 2 * (1 - x) ^ 2 + 2 * (T - 1) ^ 2 * (1 - x) + 3 * (2 - (T - 2) ^ 2) := by ring
      rw [hid]
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx
      have h2t : 0 < 2 - (T - 2) ^ 2 := by nlinarith
      positivity
    have hgt1 : 1 < M := by
      by_contra hle; push Not at hle; linarith [hquad_pos M hle]
    linarith

end Papers.arxiv_2601_13291
