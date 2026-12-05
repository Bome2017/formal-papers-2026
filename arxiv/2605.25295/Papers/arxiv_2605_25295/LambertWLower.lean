module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Akame Mfoumou, David Holcman,
   "Accelerated Simulation Algorithms for Extreme First-Passage Problems with General Emission
   Profiles", arXiv:2605.25295, https://arxiv.org/abs/2605.25295v1, DOI:
   https://doi.org/10.1098/rspa.2025.0990. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lower Real Branch of the Lambert $W$ Function

Local construction and inversion API for the lower real branch `lambertWLower` ($W_{-1}$) of the
Lambert $W$ function as the inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$,
used for the 3D short-time arrival inversion in Section 2.3 (eq. 316) and Section 3.2 (eq. 373) of
`arXiv:2605.25295`, under standard Lean axioms. The principal branch `Real.lambertW` ($W_0$) is
imported from `PaperLib.Analysis.SpecialFunctions.LambertW`.

## Main declarations

* `lambertWLower`, `lambertWLower_def`, `lambertWLower_le_neg_one`, `lambertWLower_mul_exp`,
  `lambertWLower_mul_exp_self`, `lambertWLower_eq_iff`, `lambertWLower_neg`,
  `continuousOn_lambertWLower`: lower real branch $W_{-1}$, inverse laws, and continuity.
* `not_exists_mul_exp_eq_of_lt_neg_exp_neg_one`, `mul_exp_eq_iff_eq_lambertW_or_lambertWLower`,
  `mul_exp_eq_iff_eq_lambertW_of_nonneg`: real root classification of $w e^w = x$.
* `half_le_neg_half_mul_lambertWLower_neg_two_mul_sq`, `sqrt_mul_exp_neg_eq_iff`,
  `sqrt_mul_exp_neg_eq_iff_or`, `tendsto_neg_half_mul_lambertWLower_neg_two_mul_sq_div_neg_log`:
  large-argument power-exponential inversion $\sqrt{y}\,e^{-y} = b$ and small-$b$ scaling.

## Source correspondence

* Section 2.3 (`eq. 316`) and Section 3.2 (`eq. 373`): supporting $W_{-1}$ branch inversion.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_25295

open Asymptotics Filter Real Set
open scoped Asymptotics Topology

/-! ### 1. Global Minimum, Bijection, and Lower Branch `lambertWLower` -/

private lemma hasStrictDerivAt_mul_exp' (w : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ t * exp t) ((w + 1) * exp w) w := by
  have h : HasStrictDerivAt (fun t : ℝ ↦ t * exp t) (1 * exp w + w * exp w) w :=
    (hasStrictDerivAt_id w).mul (hasStrictDerivAt_exp w)
  convert h using 1; ring

private lemma continuous_mul_exp' : Continuous fun w : ℝ ↦ w * exp w :=
  continuous_id.mul continuous_exp

private lemma mul_exp_ge_neg_exp_neg_one (w : ℝ) : -exp (-1) ≤ w * exp w := by
  have hmul : -w * exp w ≤ exp (-w - 1) * exp w :=
    mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-w - 1)]) (exp_pos w).le
  have hexp : exp (-w - 1) * exp w = exp (-1) := by rw [← exp_add]; congr 1; ring
  linarith

private lemma neg_exp_neg_one_lt_mul_exp {w : ℝ} (hw : w ≠ -1) : -exp (-1) < w * exp w := by
  have hne : -w - 1 ≠ 0 := fun h0 ↦ hw (by linarith)
  have hmul : -w * exp w < exp (-w - 1) * exp w :=
    mul_lt_mul_of_pos_right (by linarith [add_one_lt_exp hne]) (exp_pos w)
  have hexp : exp (-w - 1) * exp w = exp (-1) := by rw [← exp_add]; congr 1; ring
  linarith

/-- For $x < -e^{-1}$, the equation $w e^w = x$ has no real solution. -/
theorem not_exists_mul_exp_eq_of_lt_neg_exp_neg_one {x : ℝ} (hx : x < -exp (-1)) :
    ¬∃ w : ℝ, w * exp w = x := by
  rintro ⟨w, rfl⟩; linarith [mul_exp_ge_neg_exp_neg_one w]

private lemma strictAntiOn_mul_exp_Iic : StrictAntiOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1)) continuous_mul_exp'.continuousOn fun w hw ↦ ?_
  rw [interior_Iic] at hw; rw [(hasStrictDerivAt_mul_exp' w).hasDerivAt.deriv]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hw]) (exp_pos w)

private lemma tendsto_mul_exp_atBot : Tendsto (fun w : ℝ ↦ w * exp w) atBot (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
  have hneg : Tendsto (fun w : ℝ ↦ -((-w) ^ 1 * exp (- -w))) atBot (𝓝 0) := by simpa using h.neg
  exact hneg.congr fun w ↦ by simp [pow_one]

private lemma mapsTo_mul_exp_Iic :
    MapsTo (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) :=
  fun w hw ↦ ⟨mul_exp_ge_neg_exp_neg_one w,
    mul_neg_of_neg_of_pos (by linarith [mem_Iic.mp hw]) (exp_pos w)⟩

private lemma surjOn_mul_exp_Iic :
    SurjOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro x hx
  obtain ⟨a, hax, ha1⟩ := ((tendsto_mul_exp_atBot.eventually (Ioi_mem_nhds hx.2)).and
    (eventually_le_atBot (-1))).exists
  obtain ⟨w, hwIcc, hw⟩ := intermediate_value_Icc' ha1 continuous_mul_exp'.continuousOn
    ⟨by simpa using hx.1, hax.le⟩
  exact ⟨w, hwIcc.2, hw⟩

/-- Lower real branch $W_{-1}$ of the Lambert $W$ function, defined as the inverse of
$w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$. -/
def lambertWLower (x : ℝ) : ℝ :=
  Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x

/-- Definitional unfolding of `lambertWLower`. -/
theorem lambertWLower_def (x : ℝ) :
    lambertWLower x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x := (rfl)

/-- For every $x \in [-e^{-1}, 0)$, $W_{-1}(x) \le -1$. -/
theorem lambertWLower_le_neg_one {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x ≤ -1 :=
  Function.invFunOn_mem (surjOn_mul_exp_Iic hx)

/-- Defining functional equation on $[-e^{-1}, 0)$: $W_{-1}(x) e^{W_{-1}(x)} = x$. -/
theorem lambertWLower_mul_exp {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x * exp (lambertWLower x) = x :=
  Function.invFunOn_eq (surjOn_mul_exp_Iic hx)

/-- Left inverse property on $(-\infty, -1]$: $W_{-1}(w e^w) = w$. -/
@[simp, grind =]
theorem lambertWLower_mul_exp_self {w : ℝ} (hw : w ≤ -1) :
    lambertWLower (w * exp w) = w := by
  have hx : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  exact strictAntiOn_mul_exp_Iic.injOn (lambertWLower_le_neg_one hx) hw (lambertWLower_mul_exp hx)

/-- Characterization of $W_{-1}(x) = w$ for $x \in [-e^{-1}, 0)$ and $w \le -1$. -/
theorem lambertWLower_eq_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWLower x = w ↔ w * exp w = x :=
  ⟨fun h ↦ h ▸ lambertWLower_mul_exp hx, fun h ↦ h ▸ lambertWLower_mul_exp_self hw⟩

/-- For every $x \in [-e^{-1}, 0)$, $W_{-1}(x) < 0$. -/
theorem lambertWLower_neg {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) : lambertWLower x < 0 :=
  (lambertWLower_le_neg_one hx).trans_lt neg_one_lt_zero

private lemma one_le_neg_lambertWLower {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    1 ≤ -lambertWLower x := by
  linarith [lambertWLower_le_neg_one hx]

private lemma log_neg_lambertWLower_add_lambertWLower {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    log (-lambertWLower x) + lambertWLower x = log (-x) := by
  have hWpos : 0 < -lambertWLower x := neg_pos.mpr (lambertWLower_neg hx)
  have hmul : -lambertWLower x * exp (lambertWLower x) = -x := by
    linarith [lambertWLower_mul_exp hx]
  calc log (-lambertWLower x) + lambertWLower x
      = log (-lambertWLower x) + log (exp (lambertWLower x)) := by rw [log_exp]
    _ = log (-lambertWLower x * exp (lambertWLower x)) :=
      (log_mul hWpos.ne' (exp_ne_zero _)).symm
    _ = log (-x) := by rw [hmul]

/-- Branch-point value $W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertWLower_neg_exp_neg_one : lambertWLower (-exp (-1)) = -1 := by
  simpa using lambertWLower_mul_exp_self (w := -1) le_rfl

/-- Two-branch root characterization on $(-e^{-1}, 0)$:
$w e^w = x \iff w = W_0(x) \lor w = W_{-1}(x)$. -/
theorem mul_exp_eq_iff_eq_lambertW_or_lambertWLower {x w : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    w * exp w = x ↔ w = lambertW x ∨ w = lambertWLower x := by
  have hxIco := Ioo_subset_Ico_self hx
  refine ⟨fun hw ↦ ?_, ?_⟩
  · rcases le_total (-1) w with hw1 | hw1
    · exact Or.inl ((lambertW_eq_iff hx.1.le hw1).mpr hw).symm
    · exact Or.inr ((lambertWLower_eq_iff hxIco hw1).mpr hw).symm
  · rintro (rfl | rfl)
    · exact lambertW_mul_exp hx.1.le
    · exact lambertWLower_mul_exp hxIco

/-- Single-root characterization on $[0, \infty)$: $w e^w = x \iff w = W_0(x)$. -/
theorem mul_exp_eq_iff_eq_lambertW_of_nonneg {x w : ℝ} (hx : 0 ≤ x) :
    w * exp w = x ↔ w = lambertW x := by
  have hxge : -exp (-1) ≤ x := by linarith [exp_pos (-1)]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hw0 : 0 ≤ w := nonneg_of_mul_nonneg_left (by linarith [hw]) (exp_pos w)
    exact ((lambertW_eq_iff hxge (by linarith)).mpr hw).symm
  · rintro rfl; exact lambertW_mul_exp hxge

/-! ### 2. Antitonicity, Continuity, and Logarithmic Asymptotics -/

private lemma strictAntiOn_lambertWLower : StrictAntiOn lambertWLower (Ico (-exp (-1)) 0) := by
  intro x hx y hy hxy
  by_contra hle; push Not at hle
  have hanti : lambertWLower y * exp (lambertWLower y) ≤
      lambertWLower x * exp (lambertWLower x) :=
    strictAntiOn_mul_exp_Iic.antitoneOn (lambertWLower_le_neg_one hx)
      (lambertWLower_le_neg_one hy) hle
  rw [lambertWLower_mul_exp hx, lambertWLower_mul_exp hy] at hanti
  linarith

private lemma le_lambertWLower_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    w ≤ lambertWLower x ↔ x ≤ w * exp w := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  exact ⟨fun h ↦ (lambertWLower_mul_exp hx).symm.trans_le
      (strictAntiOn_mul_exp_Iic.antitoneOn hw (lambertWLower_le_neg_one hx) h),
    fun h ↦ (lambertWLower_mul_exp_self hw).symm.trans_le
      (strictAntiOn_lambertWLower.antitoneOn hx hxw h)⟩

private lemma lambertWLower_le_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWLower x ≤ w ↔ w * exp w ≤ x := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  exact ⟨fun h ↦ (strictAntiOn_mul_exp_Iic.antitoneOn (lambertWLower_le_neg_one hx) hw h).trans_eq
      (lambertWLower_mul_exp hx),
    fun h ↦ (strictAntiOn_lambertWLower.antitoneOn hxw hx h).trans_eq
      (lambertWLower_mul_exp_self hw)⟩

private lemma lt_lambertWLower_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    w < lambertWLower x ↔ x < w * exp w := by
  rw [← not_le, lambertWLower_le_iff hx hw, not_le]

private def negWewOrderIso : Ici (1 : ℝ) ≃o Ico (-exp (-1)) 0 where
  toFun t := ⟨-t.1 * exp (-t.1),
    mapsTo_mul_exp_Iic (mem_Iic.mpr (by have ht : (1 : ℝ) ≤ t.1 := t.2; linarith))⟩
  invFun x := ⟨-lambertWLower x.1, mem_Ici.mpr (one_le_neg_lambertWLower x.2)⟩
  left_inv t := Subtype.ext (by
    change -lambertWLower (-t.1 * exp (-t.1)) = t.1
    rw [show -t.1 * exp (-t.1) = (-t.1) * exp (-t.1) by ring,
      lambertWLower_mul_exp_self (by have ht : (1 : ℝ) ≤ t.1 := t.2; linarith), neg_neg])
  right_inv x := Subtype.ext (by
    change -(-lambertWLower x.1) * exp (-(-lambertWLower x.1)) = x.1
    rw [neg_neg]; exact lambertWLower_mul_exp x.2)
  map_rel_iff' {u v} := by
    change -u.1 * exp (-u.1) ≤ -v.1 * exp (-v.1) ↔ u.1 ≤ v.1
    have hu : -u.1 ≤ -1 := by have h : (1 : ℝ) ≤ u.1 := u.2; linarith
    have hv : -v.1 ≤ -1 := by have h : (1 : ℝ) ≤ v.1 := v.2; linarith
    rw [strictAntiOn_mul_exp_Iic.le_iff_ge hu hv, neg_le_neg_iff]

/-- The lower Lambert $W$ branch is continuous on $[-e^{-1}, 0)$. -/
theorem continuousOn_lambertWLower : ContinuousOn lambertWLower (Ico (-exp (-1)) 0) := by
  have hneg : ContinuousOn (fun x : ℝ ↦ -lambertWLower x) (Ico (-exp (-1)) 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp negWewOrderIso.toHomeomorph.symm.continuous
  simpa using hneg.neg

private lemma one_lt_neg_log_neg {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) : 1 < -log (-x) := by
  have hxlt : -x < exp (-1) := by linarith [hx.1]
  have hlog : log (-x) < -1 := by simpa [log_exp] using log_lt_log (neg_pos.mpr hx.2) hxlt
  linarith

private lemma lambertWLower_le_log_neg {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWLower x ≤ log (-x) := by
  linarith [log_nonneg (one_le_neg_lambertWLower hx), log_neg_lambertWLower_add_lambertWLower hx]

private lemma two_mul_log_neg_lt_lambertWLower {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    2 * log (-x) < lambertWLower x := by
  have hxpos : 0 < -x := neg_pos.mpr hx.2
  set u : ℝ := -log (-x)
  have hu1 : 1 ≤ u := by
    have hxle : -x ≤ exp (-1) := by linarith [hx.1]
    have hlog : log (-x) ≤ -1 := by simpa [log_exp] using log_le_log hxpos hxle
    linarith
  have hupos : 0 < u := zero_lt_one.trans_le hu1
  have hlu : log (-x) = -u := by ring
  rw [lt_lambertWLower_iff hx (by linarith)]
  have h2e : (2 : ℝ) < exp 1 := by linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h2u_lt : 2 * u < exp u := by
    have hmul : exp 1 * u ≤ exp 1 * exp (u - 1) :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (u - 1)]) (exp_pos 1).le
    have hexp : exp 1 * exp (u - 1) = exp u := by rw [← exp_add]; congr 1; ring
    exact (mul_lt_mul_of_pos_right h2e hupos).trans_le (by rwa [hexp] at hmul)
  have hexpu : exp (-u) = -x := by rw [← hlu, exp_log hxpos]
  have hprod : 2 * u * exp (-2 * u) < exp (-u) := by
    have h := mul_lt_mul_of_pos_right h2u_lt (exp_pos (-2 * u))
    have hsum : exp u * exp (-2 * u) = exp (-u) := by rw [← exp_add]; congr 1; ring
    rwa [hsum] at h
  have hw_eq : 2 * log (-x) * exp (2 * log (-x)) = -(2 * u * exp (-2 * u)) := by
    rw [hlu, show 2 * -u = -2 * u by ring]; ring
  linarith

private lemma log_neg_sub_log_neg_log_neg_sub_log_two_lt_lambertWLower {x : ℝ}
    (hx : x ∈ Ioo (-exp (-1)) 0) :
    log (-x) - log (-log (-x)) - log 2 < lambertWLower x := by
  have hxIco := Ioo_subset_Ico_self hx
  have hWpos : 0 < -lambertWLower x := neg_pos.mpr (lambertWLower_neg hxIco)
  have hupos : 0 < -log (-x) := zero_lt_one.trans (one_lt_neg_log_neg hx)
  have hlog : log (-lambertWLower x) < log 2 + log (-log (-x)) := by
    rw [← log_mul two_ne_zero hupos.ne']
    exact log_lt_log hWpos (by linarith [two_mul_log_neg_lt_lambertWLower hxIco])
  linarith [log_neg_lambertWLower_add_lambertWLower hxIco]

private lemma tendsto_neg_nhdsLT_zero_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ -x) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    exact neg_pos.mpr hx

private lemma tendsto_lambertWLower_div_log_neg :
    Tendsto (fun x : ℝ ↦ lambertWLower x / log (-x)) (𝓝[<] 0) (𝓝 1) := by
  have hu_top : Tendsto (fun x : ℝ ↦ -log (-x)) (𝓝[<] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp tendsto_neg_nhdsLT_zero_nhdsGT_zero)
  have hlog_div : Tendsto (fun x : ℝ ↦ log (-log (-x)) / (-log (-x))) (𝓝[<] 0) (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hu_top
  have hconst_div : Tendsto (fun x : ℝ ↦ log 2 / (-log (-x))) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hu_top
  have hupp := (tendsto_const_nhds (x := (1 : ℝ)).add hlog_div).add hconst_div
  rw [add_zero, add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (exp_pos (-1)))] with x hx
    exact (one_le_div_of_neg (by linarith [one_lt_neg_log_neg hx])).mpr
      (lambertWLower_le_log_neg (Ioo_subset_Ico_self hx))
  · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (exp_pos (-1)))] with x hx
    have hu_pos : 0 < -log (-x) := zero_lt_one.trans (one_lt_neg_log_neg hx)
    have hlog_ne : log (-x) ≠ 0 := by linarith
    have hlow := (log_neg_sub_log_neg_log_neg_sub_log_two_lt_lambertWLower hx).le
    rw [show lambertWLower x / log (-x) = (-lambertWLower x) / (-log (-x)) by rw [neg_div_neg_eq],
      div_le_iff₀ hu_pos]
    have hid : (1 + log (-log (-x)) / (-log (-x)) + log 2 / (-log (-x))) * (-log (-x)) =
        -log (-x) + log (-log (-x)) + log 2 := by field_simp [hlog_ne]; ring
    linarith

/-! ### 3. Large-Argument Inversion of `√y * exp (-y) = b` and Small-`b` Limit -/

private lemma sq_sqrt_mul_exp_neg {y : ℝ} (hy : 0 ≤ y) :
    (sqrt y * exp (-y)) ^ 2 = y * exp (-2 * y) := by
  rw [mul_pow, sq_sqrt hy, ← exp_nat_mul]; ring_nf

private lemma sq_one_div_sqrt_two_mul_exp_one :
    (1 / sqrt (2 * exp 1)) ^ 2 = exp (-1) / 2 := by
  have h2e : 0 < 2 * exp 1 := mul_pos two_pos (exp_pos 1)
  rw [div_pow, one_pow, sq_sqrt h2e.le, exp_neg]; field_simp [(exp_pos 1).ne']

private lemma sqrt_mul_exp_neg_eq_iff_mul_exp {y b : ℝ} (hy : 0 ≤ y) (hb : 0 ≤ b) :
    sqrt y * exp (-y) = b ↔ (-2 * y) * exp (-2 * y) = -2 * b ^ 2 := by
  have hlhs : 0 ≤ sqrt y * exp (-y) := mul_nonneg (sqrt_nonneg y) (exp_pos _).le
  have hsq : sqrt y * exp (-y) = b ↔ (sqrt y * exp (-y)) ^ 2 = b ^ 2 :=
    ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith⟩
  rw [hsq, sq_sqrt_mul_exp_neg hy]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma neg_two_mul_sq_mem_Ico {b : ℝ} (hb : b ∈ Ioc 0 (1 / sqrt (2 * exp 1))) :
    -2 * b ^ 2 ∈ Ico (-exp (-1)) 0 := by
  have hsq_le : b ^ 2 ≤ exp (-1) / 2 :=
    (pow_le_pow_left₀ hb.1.le hb.2 2).trans_eq sq_one_div_sqrt_two_mul_exp_one
  exact ⟨by linarith, by nlinarith [sq_pos_of_pos hb.1]⟩

/-- For $b \in (0, \frac{1}{\sqrt{2e}}]$, $-\frac{1}{2} W_{-1}(-2 b^2) \ge \frac{1}{2}$. -/
theorem half_le_neg_half_mul_lambertWLower_neg_two_mul_sq {b : ℝ}
    (hb : b ∈ Ioc 0 (1 / sqrt (2 * exp 1))) :
    1 / 2 ≤ -(1 / 2) * lambertWLower (-2 * b ^ 2) := by
  linarith [lambertWLower_le_neg_one (neg_two_mul_sq_mem_Ico hb)]

/-- Exact large-argument branch inversion of $\sqrt{y}\,e^{-y} = b$ on $[\frac{1}{2}, \infty)$. -/
theorem sqrt_mul_exp_neg_eq_iff {y b : ℝ} (hy : 1 / 2 ≤ y)
    (hb : b ∈ Ioc 0 (1 / sqrt (2 * exp 1))) :
    sqrt y * exp (-y) = b ↔ y = -(1 / 2) * lambertWLower (-2 * b ^ 2) := by
  rw [sqrt_mul_exp_neg_eq_iff_mul_exp (by linarith) hb.1.le,
    ← lambertWLower_eq_iff (neg_two_mul_sq_mem_Ico hb) (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Full two-branch solution of $\sqrt{y}\,e^{-y} = b$ on $[0, \infty)$ for
$b \in (0, \frac{1}{\sqrt{2e}})$. -/
theorem sqrt_mul_exp_neg_eq_iff_or {y b : ℝ} (hy : 0 ≤ y)
    (hb : b ∈ Ioo 0 (1 / sqrt (2 * exp 1))) :
    sqrt y * exp (-y) = b ↔
      y = -(1 / 2) * lambertW (-2 * b ^ 2) ∨ y = -(1 / 2) * lambertWLower (-2 * b ^ 2) := by
  have hsq_lt : b ^ 2 < exp (-1) / 2 :=
    (pow_lt_pow_left₀ hb.2 hb.1.le two_ne_zero).trans_eq sq_one_div_sqrt_two_mul_exp_one
  have harg : -2 * b ^ 2 ∈ Ioo (-exp (-1)) 0 :=
    ⟨by linarith, by nlinarith [sq_pos_of_pos hb.1]⟩
  rw [sqrt_mul_exp_neg_eq_iff_mul_exp hy hb.1.le,
    mul_exp_eq_iff_eq_lambertW_or_lambertWLower harg]
  exact ⟨fun h ↦ h.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith),
    fun h ↦ h.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)⟩

private lemma tendsto_neg_two_mul_sq_nhdsLT_zero :
    Tendsto (fun b : ℝ ↦ -2 * b ^ 2) (𝓝[>] 0) (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun b : ℝ ↦ -2 * b ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    exact mem_Iio.mpr (by nlinarith [sq_pos_of_pos hb])

/-- First-order ratio limit as $b \to 0^+$:
$\frac{-\frac{1}{2} W_{-1}(-2 b^2)}{-\ln b} \to 1$. -/
theorem tendsto_neg_half_mul_lambertWLower_neg_two_mul_sq_div_neg_log :
    Tendsto (fun b : ℝ ↦ (-(1 / 2) * lambertWLower (-2 * b ^ 2)) / (-log b)) (𝓝[>] 0) (𝓝 1) := by
  have hW : Tendsto (fun b : ℝ ↦ lambertWLower (-2 * b ^ 2) / log (-(-2 * b ^ 2)))
      (𝓝[>] 0) (𝓝 1) :=
    tendsto_lambertWLower_div_log_neg.comp tendsto_neg_two_mul_sq_nhdsLT_zero
  have hlog_top : Tendsto (fun b : ℝ ↦ 2 * log b) (𝓝[>] (0 : ℝ)) atBot :=
    (tendsto_log_nhdsGT_zero).const_mul_atBot two_pos
  have hratio : Tendsto (fun b : ℝ ↦ log 2 / (2 * log b) + 1) (𝓝[>] 0) (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atBot hlog_top).add tendsto_const_nhds
  rw [zero_add] at hratio
  have hprod := hW.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (exp_pos (-1))] with b hb
  have hb_pos : 0 < b := hb.1
  have hb_lt_one : b < 1 := hb.2.trans (exp_lt_one_iff.mpr (by norm_num))
  have hlog_ne : log b ≠ 0 := (log_neg hb_pos hb_lt_one).ne
  have hlog_x : log (-(-2 * b ^ 2)) = log 2 + 2 * log b := by
    rw [show -(-2 * b ^ 2) = 2 * (b * b) by ring,
      log_mul two_ne_zero (mul_ne_zero hb_pos.ne' hb_pos.ne'), log_mul hb_pos.ne' hb_pos.ne']
    ring
  have hlog_x_ne : log (-(-2 * b ^ 2)) ≠ 0 := by
    have hlog2 : log 2 < 1 := by
      have h2e : (2 : ℝ) < exp 1 := by linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      simpa [log_exp] using log_lt_log two_pos h2e
    have hlogb : log b < -1 := by
      simpa [log_exp] using log_lt_log hb_pos hb.2
    linarith
  have hsum_ne : log 2 + 2 * log b ≠ 0 := hlog_x ▸ hlog_x_ne
  rw [hlog_x]
  field_simp [hlog_ne, hsum_ne]

end Papers.arxiv_2605_25295
