module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin You, Juntian Zheng, Minchen Li,
   "Energy-Controllable Time Integration for Elastodynamic Contact", arXiv:2602.08094 (v1),
   https://arxiv.org/abs/2602.08094v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08094.QuadraticCollision
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# 1D IPC Barrier Analysis and Large-Step A-1 Exact Elastic Restitution

Formalization of the IPC barrier analysis in Appendix E (`main.tex:1833–1852`) of
*Energy-Controllable Time Integration for Elastodynamic Contact* (`arXiv:2602.08094v1`):

1. One-dimensional IPC barrier $P(x) = -\kappa (x/\hat{d} - 1)^2 \log(x/\hat{d})
   \mathbf{1}_{0 < x < \hat{d}}$ with first and second derivatives `ipcBarrierGrad` and
   `ipcBarrierDeriv2`.
2. Nonnegativity, positivity and negative gradient on $(0, \hat{d})$, $C^2$ smoothness across the
   threshold $x = \hat{d}$, strict convexity on $(0, \hat{d})$, blowup $P(x) \to +\infty$ as
   $x \to 0^+$, and sublevel non-penetration guarantee (`ipc_nonpenetration_sublevel`).
3. Large-$h$ 4-step A-1 exact elastic restitution (`ipc_a1_four_step_exact`): for any
   $\kappa > 0$ and $\beta \in (0, 1)$, $0 < x_1, x_2, x_3 < 1 < x_4$, $v_1 = -1$, temporary
   kinetic energy drops at steps 2 and 3, and $x_1, x_2, x_3 \to 1$, $x_4 / h \to 1 - \beta$,
   $v_2 \to -\beta$, $v_3 \to 1 - \beta$, and $v_4 \to 1$ as $h \to \infty$.

## Source correspondence

- `main.tex` (`arXiv:2602.08094v1`):
  - Appendix E (`\label{appendix:collision}`, L1833–1852): `ipcBarrier`, `ipcBarrierGrad`,
    `ipcBarrierDeriv2`, `ipcBarrier_nonneg`, `ipcBarrier_pos`, `ipcBarrierGrad_neg`,
    `ipcBarrierDeriv2_pos`, `hasDerivAt_ipcBarrier`, `hasDerivAt_ipcBarrierGrad`,
    `contDiffOn_ipcBarrier`, `strictConvexOn_ipcBarrier`, `tendsto_ipcBarrier_nhdsGT_zero`,
    `ipc_nonpenetration_sublevel`, `ipc_a1_four_step_exact`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_08094

open Filter
open scoped Topology

/-! ### 1. One-Dimensional IPC Barrier Smoothness, Strict Convexity, and Non-Penetration -/

/-- One-dimensional IPC barrier potential
$P(x) = -\kappa (x/\hat{d} - 1)^2 \log(x/\hat{d}) \mathbf{1}_{0 < x < \hat{d}}$. -/
def ipcBarrier (κ dHat x : ℝ) : ℝ :=
  if 0 < x ∧ x < dHat then -κ * (x / dHat - 1) ^ 2 * Real.log (x / dHat) else 0

lemma ipcBarrier_def (κ dHat x : ℝ) : ipcBarrier κ dHat x =
    if 0 < x ∧ x < dHat then -κ * (x / dHat - 1) ^ 2 * Real.log (x / dHat) else 0 := by
  rw [ipcBarrier]

@[simp, grind =] lemma ipcBarrier_of_mem {κ dHat x : ℝ} (hx0 : 0 < x) (hxd : x < dHat) :
    ipcBarrier κ dHat x = -κ * (x / dHat - 1) ^ 2 * Real.log (x / dHat) := by
  rw [ipcBarrier_def]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hx0, hxd⟩).elim

@[simp, grind =] lemma ipcBarrier_eq_zero_of_ge {κ dHat x : ℝ} (hxd : dHat ≤ x) :
    ipcBarrier κ dHat x = 0 := by
  rw [ipcBarrier_def]; exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hxd h.2).elim

@[simp, grind =] lemma ipcBarrier_eq_zero_of_le {κ dHat x : ℝ} (hx0 : x ≤ 0) :
    ipcBarrier κ dHat x = 0 := by
  rw [ipcBarrier_def]; exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx0 h.1).elim

/-- First derivative $P'(x)$ of the 1D IPC barrier for $x > 0$ and $\hat{d} > 0$. -/
def ipcBarrierGrad (κ dHat x : ℝ) : ℝ :=
  if 0 < x ∧ x < dHat then
    -(κ / dHat) * (2 * (x / dHat - 1) * Real.log (x / dHat) + x / dHat - 2 + (x / dHat)⁻¹)
  else 0

lemma ipcBarrierGrad_def (κ dHat x : ℝ) : ipcBarrierGrad κ dHat x =
    if 0 < x ∧ x < dHat then
      -(κ / dHat) * (2 * (x / dHat - 1) * Real.log (x / dHat) + x / dHat - 2 + (x / dHat)⁻¹)
    else 0 := by rw [ipcBarrierGrad]

@[simp, grind =] lemma ipcBarrierGrad_of_mem {κ dHat x : ℝ} (hx0 : 0 < x) (hxd : x < dHat) :
    ipcBarrierGrad κ dHat x =
      -(κ / dHat) * (2 * (x / dHat - 1) * Real.log (x / dHat) + x / dHat - 2 + (x / dHat)⁻¹) := by
  rw [ipcBarrierGrad_def]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hx0, hxd⟩).elim

@[simp, grind =] lemma ipcBarrierGrad_eq_zero_of_ge {κ dHat x : ℝ} (hxd : dHat ≤ x) :
    ipcBarrierGrad κ dHat x = 0 := by
  rw [ipcBarrierGrad_def]; exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hxd h.2).elim

/-- Second derivative $P''(x)$ of the 1D IPC barrier for $x > 0$ and $\hat{d} > 0$. -/
def ipcBarrierDeriv2 (κ dHat x : ℝ) : ℝ :=
  if 0 < x ∧ x < dHat then
    -(κ / dHat ^ 2) * (2 * Real.log (x / dHat) + 3 - 2 * (x / dHat)⁻¹ - (x / dHat)⁻¹ ^ 2)
  else 0

lemma ipcBarrierDeriv2_def (κ dHat x : ℝ) : ipcBarrierDeriv2 κ dHat x =
    if 0 < x ∧ x < dHat then
      -(κ / dHat ^ 2) * (2 * Real.log (x / dHat) + 3 - 2 * (x / dHat)⁻¹ - (x / dHat)⁻¹ ^ 2)
    else 0 := by rw [ipcBarrierDeriv2]

@[simp, grind =] lemma ipcBarrierDeriv2_of_mem {κ dHat x : ℝ} (hx0 : 0 < x) (hxd : x < dHat) :
    ipcBarrierDeriv2 κ dHat x =
      -(κ / dHat ^ 2) * (2 * Real.log (x / dHat) + 3 - 2 * (x / dHat)⁻¹ - (x / dHat)⁻¹ ^ 2) := by
  rw [ipcBarrierDeriv2_def]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hx0, hxd⟩).elim

@[simp, grind =] lemma ipcBarrierDeriv2_eq_zero_of_ge {κ dHat x : ℝ} (hxd : dHat ≤ x) :
    ipcBarrierDeriv2 κ dHat x = 0 := by
  rw [ipcBarrierDeriv2_def]; exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hxd h.2).elim

/-- Nonnegativity of `ipcBarrier κ dHat x` for `0 ≤ κ` and `0 < dHat`. -/
lemma ipcBarrier_nonneg {κ dHat : ℝ} (hκ : 0 ≤ κ) (hd : 0 < dHat) (x : ℝ) :
    0 ≤ ipcBarrier κ dHat x := by
  rw [ipcBarrier_def]; split_ifs with h
  · have hlog : 0 ≤ -Real.log (x / dHat) :=
      neg_nonneg.mpr (Real.log_neg (div_pos h.1 hd) ((div_lt_one hd).mpr h.2)).le
    have : 0 ≤ κ * (x / dHat - 1) ^ 2 * (-Real.log (x / dHat)) := by positivity
    linarith
  · exact le_rfl

/-- Strict positivity of `ipcBarrier κ dHat x` on `(0, dHat)` for `0 < κ` and `0 < dHat`. -/
lemma ipcBarrier_pos {κ dHat x : ℝ} (hκ : 0 < κ) (hd : 0 < dHat) (hx0 : 0 < x) (hxd : x < dHat) :
    0 < ipcBarrier κ dHat x := by
  rw [ipcBarrier_of_mem hx0 hxd]; have hu1 : x / dHat < 1 := (div_lt_one hd).mpr hxd
  have hlog : 0 < -Real.log (x / dHat) := neg_pos.mpr (Real.log_neg (div_pos hx0 hd) hu1)
  have hne : x / dHat - 1 ≠ 0 := sub_ne_zero.mpr hu1.ne
  have : 0 < κ * (x / dHat - 1) ^ 2 * (-Real.log (x / dHat)) := by positivity
  linarith

/-- Strict negativity of `ipcBarrierGrad κ dHat x` on `(0, dHat)` for `0 < κ` and `0 < dHat`. -/
lemma ipcBarrierGrad_neg {κ dHat x : ℝ} (hκ : 0 < κ) (hd : 0 < dHat)
    (hx0 : 0 < x) (hxd : x < dHat) : ipcBarrierGrad κ dHat x < 0 := by
  rw [ipcBarrierGrad_of_mem hx0 hxd]; set u := x / dHat
  have hu0 : 0 < u := div_pos hx0 hd; have hu1 : u < 1 := (div_lt_one hd).mpr hxd
  have hlog : Real.log u < 0 := Real.log_neg hu0 hu1
  have hquad : 0 < (u - 1) ^ 2 * u⁻¹ := by have : u - 1 ≠ 0 := sub_ne_zero.mpr hu1.ne; positivity
  have hid : 2 * (u - 1) * Real.log u + u - 2 + u⁻¹ =
      2 * (u - 1) * Real.log u + (u - 1) ^ 2 * u⁻¹ := by field_simp [hu0.ne']; ring
  have hpos : 0 < 2 * (u - 1) * Real.log u + u - 2 + u⁻¹ := by
    rw [hid]; nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hu1) hlog]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hκ hd)) hpos

/-- Strict positivity of `ipcBarrierDeriv2 κ dHat x` on `(0, dHat)` for `0 < κ` and `0 < dHat`. -/
lemma ipcBarrierDeriv2_pos {κ dHat x : ℝ} (hκ : 0 < κ) (hd : 0 < dHat)
    (hx0 : 0 < x) (hxd : x < dHat) : 0 < ipcBarrierDeriv2 κ dHat x := by
  rw [ipcBarrierDeriv2_of_mem hx0 hxd]; set u := x / dHat
  have hu0 : 0 < u := div_pos hx0 hd; have hu1 : u < 1 := (div_lt_one hd).mpr hxd
  have hlog : Real.log u < 0 := Real.log_neg hu0 hu1
  have hinv : 1 < u⁻¹ := (one_lt_inv₀ hu0).mpr hu1
  have hneg : 2 * Real.log u + 3 - 2 * u⁻¹ - u⁻¹ ^ 2 < 0 := by
    have hid : 2 * Real.log u + 3 - 2 * u⁻¹ - u⁻¹ ^ 2 =
        2 * Real.log u - (u⁻¹ - 1) * (u⁻¹ + 3) := by ring
    rw [hid]; nlinarith
  have hpos : 0 < -(2 * Real.log u + 3 - 2 * u⁻¹ - u⁻¹ ^ 2) := neg_pos.mpr hneg
  have : 0 < (κ / dHat ^ 2) * (-(2 * Real.log u + 3 - 2 * u⁻¹ - u⁻¹ ^ 2)) := by positivity
  linarith

private lemma hasDerivAt_ipcBarrierRaw {κ dHat x : ℝ} (hd : 0 < dHat) (hx0 : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ -κ * (y / dHat - 1) ^ 2 * Real.log (y / dHat))
      (-(κ / dHat) * (2 * (x / dHat - 1) * Real.log (x / dHat) + x / dHat - 2 + (x / dHat)⁻¹))
      x := by
  have hu : HasDerivAt (fun y : ℝ ↦ y / dHat) (1 / dHat) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const dHat⁻¹
  have hu0 : x / dHat ≠ 0 := (div_pos hx0 hd).ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ -κ * (y / dHat - 1) ^ 2)
      (-κ * (2 * (x / dHat - 1) ^ 1 * (1 / dHat))) x := by
    simpa using (((hu.sub_const 1).pow 2).const_mul (-κ))
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (y / dHat)) ((x / dHat)⁻¹ * (1 / dHat)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hu0).comp x hu
  convert h1.mul h2 using 1; field_simp [hd.ne', hu0]; ring

private lemma hasDerivAt_ipcBarrierGradRaw {κ dHat x : ℝ} (hd : 0 < dHat) (hx0 : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ -(κ / dHat) *
        (2 * (y / dHat - 1) * Real.log (y / dHat) + y / dHat - 2 + (y / dHat)⁻¹))
      (-(κ / dHat ^ 2) *
        (2 * Real.log (x / dHat) + 3 - 2 * (x / dHat)⁻¹ - (x / dHat)⁻¹ ^ 2)) x := by
  have hu : HasDerivAt (fun y : ℝ ↦ y / dHat) (1 / dHat) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const dHat⁻¹
  have hu0 : x / dHat ≠ 0 := (div_pos hx0 hd).ne'
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y / dHat)) ((x / dHat)⁻¹ * (1 / dHat)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hu0).comp x hu
  have hinv : HasDerivAt (fun y : ℝ ↦ (y / dHat)⁻¹) (-((x / dHat) ^ 2)⁻¹ * (1 / dHat)) x :=
    (hu.inv hu0).congr_deriv (by ring)
  convert (((((hu.sub_const 1).const_mul 2).mul hlog).add (hu.sub_const 2)).add hinv).const_mul
    (-(κ / dHat)) using 1
  · ext y; dsimp; ring
  · field_simp [hd.ne', hu0]; ring

/-- First derivative of `ipcBarrier κ dHat` on `(0, ∞)` is `ipcBarrierGrad κ dHat`, including
smooth matching at `x = dHat`. -/
theorem hasDerivAt_ipcBarrier {κ dHat x : ℝ} (hd : 0 < dHat) (hx0 : 0 < x) :
    HasDerivAt (ipcBarrier κ dHat) (ipcBarrierGrad κ dHat x) x := by
  rcases lt_trichotomy x dHat with hxd | heq | hxd
  · rw [ipcBarrierGrad_of_mem hx0 hxd]
    exact (hasDerivAt_ipcBarrierRaw hd hx0).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hx0 hxd] with y hy; exact ipcBarrier_of_mem hy.1 hy.2)
  · subst heq; rw [ipcBarrierGrad_eq_zero_of_ge le_rfl]
    have hleft : HasDerivWithinAt (ipcBarrier κ x) 0 (Set.Icc (x / 2) x) x := by
      have hraw := hasDerivAt_ipcBarrierRaw (κ := κ) hd hx0
      rw [show -(κ / x) * (2 * (x / x - 1) * Real.log (x / x) + x / x - 2 + (x / x)⁻¹) = 0 by
        rw [div_self hd.ne', Real.log_one]; ring] at hraw
      refine hraw.hasDerivWithinAt.congr (fun y hy ↦ ?_) (by simp [ipcBarrier_eq_zero_of_ge])
      rcases lt_or_eq_of_le hy.2 with hlt | rfl
      · exact ipcBarrier_of_mem (by linarith [hy.1]) hlt
      · simp [ipcBarrier_eq_zero_of_ge]
    have hright : HasDerivWithinAt (ipcBarrier κ x) 0 (Set.Ici x) x :=
      (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr
        (fun _ hy ↦ ipcBarrier_eq_zero_of_ge hy) (ipcBarrier_eq_zero_of_ge le_rfl)
    exact (hleft.union hright).hasDerivAt
      (by rw [Set.Icc_union_Ici_eq_Ici (half_le_self hd.le)]; exact Ici_mem_nhds (half_lt_self hd))
  · rw [ipcBarrierGrad_eq_zero_of_ge hxd.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hxd] with y hy; exact ipcBarrier_eq_zero_of_ge hy.le)

/-- Second derivative of `ipcBarrier κ dHat` on `(0, ∞)` is `ipcBarrierDeriv2 κ dHat`, including
smooth matching at `x = dHat`. -/
theorem hasDerivAt_ipcBarrierGrad {κ dHat x : ℝ} (hd : 0 < dHat) (hx0 : 0 < x) :
    HasDerivAt (ipcBarrierGrad κ dHat) (ipcBarrierDeriv2 κ dHat x) x := by
  rcases lt_trichotomy x dHat with hxd | heq | hxd
  · rw [ipcBarrierDeriv2_of_mem hx0 hxd]
    exact (hasDerivAt_ipcBarrierGradRaw hd hx0).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hx0 hxd] with y hy; exact ipcBarrierGrad_of_mem hy.1 hy.2)
  · subst heq; rw [ipcBarrierDeriv2_eq_zero_of_ge le_rfl]
    have hleft : HasDerivWithinAt (ipcBarrierGrad κ x) 0 (Set.Icc (x / 2) x) x := by
      have hraw := hasDerivAt_ipcBarrierGradRaw (κ := κ) hd hx0
      rw [show -(κ / x ^ 2) * (2 * Real.log (x / x) + 3 - 2 * (x / x)⁻¹ - (x / x)⁻¹ ^ 2) = 0 by
        rw [div_self hd.ne', Real.log_one]; ring] at hraw
      have hval : ipcBarrierGrad κ x x =
          -(κ / x) * (2 * (x / x - 1) * Real.log (x / x) + x / x - 2 + (x / x)⁻¹) := by
        rw [ipcBarrierGrad_eq_zero_of_ge le_rfl, div_self hd.ne', Real.log_one]; ring
      refine hraw.hasDerivWithinAt.congr (fun y hy ↦ ?_) hval
      rcases lt_or_eq_of_le hy.2 with hlt | rfl
      · exact ipcBarrierGrad_of_mem (by linarith [hy.1]) hlt
      · exact hval
    have hright : HasDerivWithinAt (ipcBarrierGrad κ x) 0 (Set.Ici x) x :=
      (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr
        (fun _ hy ↦ ipcBarrierGrad_eq_zero_of_ge hy) (ipcBarrierGrad_eq_zero_of_ge le_rfl)
    exact (hleft.union hright).hasDerivAt
      (by rw [Set.Icc_union_Ici_eq_Ici (half_le_self hd.le)]; exact Ici_mem_nhds (half_lt_self hd))
  · rw [ipcBarrierDeriv2_eq_zero_of_ge hxd.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hxd] with y hy; exact ipcBarrierGrad_eq_zero_of_ge hy.le)

private lemma continuousAt_ipcBarrierDeriv2Raw {κ dHat x : ℝ} (hd : 0 < dHat) (hx0 : 0 < x) :
    ContinuousAt (fun y : ℝ ↦ -(κ / dHat ^ 2) *
      (2 * Real.log (y / dHat) + 3 - 2 * (y / dHat)⁻¹ - (y / dHat)⁻¹ ^ 2)) x := by
  have hu : ContinuousAt (fun y : ℝ ↦ y / dHat) x := (continuous_id.div_const dHat).continuousAt
  have hu0 : x / dHat ≠ 0 := (div_pos hx0 hd).ne'
  have hlog : ContinuousAt (fun y : ℝ ↦ Real.log (y / dHat)) x :=
    ContinuousAt.comp (g := Real.log) (f := fun y : ℝ ↦ y / dHat) (Real.continuousAt_log hu0) hu
  have hinv : ContinuousAt (fun y : ℝ ↦ (y / dHat)⁻¹) x := hu.inv₀ hu0
  exact continuousAt_const.mul ((((continuousAt_const.mul hlog).add continuousAt_const).sub
    (continuousAt_const.mul hinv)).sub (hinv.pow 2))

private lemma continuousOn_ipcBarrierDeriv2 {κ dHat : ℝ} (hd : 0 < dHat) :
    ContinuousOn (ipcBarrierDeriv2 κ dHat) (Set.Ioi 0) := by
  intro x hx0
  rcases lt_trichotomy x dHat with hxd | heq | hxd
  · exact ((continuousAt_ipcBarrierDeriv2Raw (κ := κ) hd hx0).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hx0 hxd] with y hy
          exact ipcBarrierDeriv2_of_mem hy.1 hy.2)).continuousWithinAt
  · subst heq
    have hval : ipcBarrierDeriv2 κ x x =
        -(κ / x ^ 2) * (2 * Real.log (x / x) + 3 - 2 * (x / x)⁻¹ - (x / x)⁻¹ ^ 2) := by
      rw [ipcBarrierDeriv2_eq_zero_of_ge le_rfl, div_self hd.ne', Real.log_one]; ring
    have hleft : ContinuousWithinAt (ipcBarrierDeriv2 κ x) (Set.Icc (x / 2) x) x := by
      refine (continuousAt_ipcBarrierDeriv2Raw (κ := κ) hd hx0).continuousWithinAt.congr
        (fun y hy ↦ ?_) hval
      rcases lt_or_eq_of_le hy.2 with hlt | rfl
      · exact ipcBarrierDeriv2_of_mem (by linarith [hy.1]) hlt
      · exact hval
    have hright : ContinuousWithinAt (ipcBarrierDeriv2 κ x) (Set.Ici x) x :=
      continuousAt_const.continuousWithinAt.congr
        (fun _ hy ↦ ipcBarrierDeriv2_eq_zero_of_ge hy) (ipcBarrierDeriv2_eq_zero_of_ge le_rfl)
    have hunion : ContinuousWithinAt (ipcBarrierDeriv2 κ x) (Set.Ici (x / 2)) x := by
      rw [← Set.Icc_union_Ici_eq_Ici (half_le_self hd.le)]; exact hleft.union hright
    exact (hunion.continuousAt (Ici_mem_nhds (half_lt_self hd))).continuousWithinAt
  · exact ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hxd] with y hy
          exact ipcBarrierDeriv2_eq_zero_of_ge hy.le)).continuousWithinAt

/-- `ipcBarrier κ dHat` is $C^2$ on `(0, ∞)` across the threshold `x = dHat`. -/
theorem contDiffOn_ipcBarrier {κ dHat : ℝ} (hd : 0 < dHat) :
    ContDiffOn ℝ 2 (ipcBarrier κ dHat) (Set.Ioi 0) := by
  have hdiff1 : DifferentiableOn ℝ (ipcBarrier κ dHat) (Set.Ioi 0) := fun x hx ↦
    (hasDerivAt_ipcBarrier (κ := κ) hd hx).differentiableAt.differentiableWithinAt
  have heq1 : Set.EqOn (deriv (ipcBarrier κ dHat)) (ipcBarrierGrad κ dHat) (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_ipcBarrier (κ := κ) hd hx).deriv
  have hdiff2 : DifferentiableOn ℝ (ipcBarrierGrad κ dHat) (Set.Ioi 0) := fun x hx ↦
    (hasDerivAt_ipcBarrierGrad (κ := κ) hd hx).differentiableAt.differentiableWithinAt
  have heq2 : Set.EqOn (deriv (ipcBarrierGrad κ dHat)) (ipcBarrierDeriv2 κ dHat) (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_ipcBarrierGrad (κ := κ) hd hx).deriv
  have heq12 : Set.EqOn (deriv (deriv (ipcBarrier κ dHat))) (ipcBarrierDeriv2 κ dHat) (Set.Ioi 0) :=
    fun y hy ↦ by rw [heq1.deriv isOpen_Ioi hy]; exact heq2 hy
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨hdiff1, fun h ↦ by simp at h, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨hdiff2.congr heq1, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]; exact (continuousOn_ipcBarrierDeriv2 hd).congr heq12

private lemma strictMonoOn_ipcBarrierGrad {κ dHat : ℝ} (hκ : 0 < κ) (hd : 0 < dHat) :
    StrictMonoOn (ipcBarrierGrad κ dHat) (Set.Ioo 0 dHat) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 dHat)
    (fun x hx ↦ (hasDerivAt_ipcBarrierGrad (κ := κ) hd hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioo] at hx; exact (hasDerivAt_ipcBarrierGrad (κ := κ) hd hx.1).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Ioo] at hx; exact ipcBarrierDeriv2_pos hκ hd hx.1 hx.2)

/-- `ipcBarrier κ dHat` is strictly convex on `(0, dHat)` when `0 < κ` and `0 < dHat`. -/
theorem strictConvexOn_ipcBarrier {κ dHat : ℝ} (hκ : 0 < κ) (hd : 0 < dHat) :
    StrictConvexOn ℝ (Set.Ioo 0 dHat) (ipcBarrier κ dHat) := by
  have hmono_deriv : StrictMonoOn (deriv (ipcBarrier κ dHat)) (interior (Set.Ioo 0 dHat)) := by
    rw [interior_Ioo]; intro a ha b hb hab
    rw [(hasDerivAt_ipcBarrier (κ := κ) hd ha.1).deriv,
      (hasDerivAt_ipcBarrier (κ := κ) hd hb.1).deriv]
    exact strictMonoOn_ipcBarrierGrad hκ hd ha hb hab
  exact hmono_deriv.strictConvexOn_of_deriv (convex_Ioo 0 dHat)
    (fun x hx ↦ (hasDerivAt_ipcBarrier (κ := κ) hd hx.1).continuousAt.continuousWithinAt)

/-- `ipcBarrier κ dHat x → +∞` as `x → 0⁺` for `0 < κ` and `0 < dHat`. -/
theorem tendsto_ipcBarrier_nhdsGT_zero {κ dHat : ℝ} (hκ : 0 < κ) (hd : 0 < dHat) :
    Tendsto (ipcBarrier κ dHat) (𝓝[>] 0) atTop := by
  have hdiv : Tendsto (fun x : ℝ ↦ x / dHat) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have ht : Tendsto (fun x : ℝ ↦ x / dHat) (𝓝 0) (𝓝 ((0 : ℝ) / dHat)) :=
        ((continuous_id.div_const dHat).continuousAt (x := (0 : ℝ))).tendsto
      rw [zero_div] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); exact div_pos hx hd
  have hlog : Tendsto (fun x : ℝ ↦ -Real.log (x / dHat)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hdiv)
  have hcoef : Tendsto (fun x : ℝ ↦ κ * (x / dHat - 1) ^ 2) (𝓝[>] 0) (𝓝 κ) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ κ * (x / dHat - 1) ^ 2) 0 := by fun_prop
    have ht : Tendsto (fun x : ℝ ↦ κ * (x / dHat - 1) ^ 2) (𝓝[>] 0)
        (𝓝 (κ * ((0 : ℝ) / dHat - 1) ^ 2)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_div, zero_sub, neg_one_sq, mul_one] at ht
    exact ht
  refine (Tendsto.pos_mul_atTop hκ hcoef hlog).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hd] with x hx; rw [ipcBarrier_of_mem hx.1 hx.2]; ring

/-- Sublevel non-penetration guarantee (`main.tex:1834–1836`): for any `κ > 0, dHat > 0, m > 0`
and any `h x₀ : ℝ`, every positive point `x₁` in the incremental-potential sublevel set
`{x₁ > 0 | (1/2) m ((x₁ - x₀)/h)^2 + ipcBarrier κ dHat x₁ ≤ J(x₀)}` is bounded away from `0` by
an explicit `δ > 0`. -/
theorem ipc_nonpenetration_sublevel {κ dHat m h : ℝ} (x₀ : ℝ)
    (hκ : 0 < κ) (hd : 0 < dHat) (hm : 0 < m) :
    let J (x : ℝ) : ℝ := (1 / 2 : ℝ) * m * ((x - x₀) / h) ^ 2 + ipcBarrier κ dHat x
    ∃ δ : ℝ, 0 < δ ∧ ∀ x₁ : ℝ, 0 < x₁ → J x₁ ≤ J x₀ → δ ≤ x₁ := by
  intro J
  obtain ⟨u, hu0, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
    ((tendsto_ipcBarrier_nhdsGT_zero hκ hd).eventually_gt_atTop (J x₀))
  refine ⟨u / 2, half_pos hu0, fun x₁ hx₁ hJ ↦ ?_⟩; by_contra hlt
  have hgt : J x₀ < ipcBarrier κ dHat x₁ := hsub ⟨hx₁, by linarith⟩
  have hkin : 0 ≤ (1 / 2 : ℝ) * m * ((x₁ - x₀) / h) ^ 2 := by positivity
  have hle : ipcBarrier κ dHat x₁ ≤ J x₀ := by dsimp only [J] at hJ ⊢; linarith
  linarith

/-! ### 2. Large-Step Four-Step A-1 Exact Restitution on the 1D IPC Barrier -/

private lemma exists_ipc_a1_unique_root {κ h rhs : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hrhs : rhs < 1) :
    ∃! x : ℝ, 0 < x ∧ x < 1 ∧ x + h ^ 2 * ipcBarrierGrad κ 1 x = rhs := by
  set f : ℝ → ℝ := fun x ↦ x + h ^ 2 * ipcBarrierGrad κ 1 x
  have hdiv_tendsto : Tendsto (fun x : ℝ ↦ ipcBarrierGrad κ 1 x) (𝓝[>] 0) atBot := by
    have h2x : Tendsto (fun x : ℝ ↦ 2 * (x - 1)) (𝓝[>] 0) (𝓝 (-2)) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ 2 * (x - 1)) 0 := by fun_prop
      have ht : Tendsto (fun x : ℝ ↦ 2 * (x - 1)) (𝓝[>] 0) (𝓝 (2 * ((0 : ℝ) - 1))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      norm_num at ht
      exact ht
    have hterm1 : Tendsto (fun x : ℝ ↦ 2 * (x - 1) * Real.log x) (𝓝[>] 0) atTop :=
      Tendsto.neg_mul_atBot (by norm_num : (-2 : ℝ) < 0) h2x Real.tendsto_log_nhdsGT_zero
    have hx2 : Tendsto (fun x : ℝ ↦ x - 2) (𝓝[>] 0) (𝓝 (-2)) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ x - 2) 0 := by fun_prop
      have ht : Tendsto (fun x : ℝ ↦ x - 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) - 2)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      norm_num at ht
      exact ht
    have htot := (by simpa [sub_eq_add_neg, add_assoc] using hterm1.atTop_add hx2 :
      Tendsto (fun x : ℝ ↦ 2 * (x - 1) * Real.log x + x - 2) _ _).atTop_add_atTop
      tendsto_inv_nhdsGT_zero
    have hneg : Tendsto (fun x : ℝ ↦ -(κ / 1 * (2 * (x - 1) * Real.log x + x - 2 + x⁻¹)))
        (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp (htot.const_mul_atTop (div_pos hκ zero_lt_one))
    refine hneg.congr' ?_; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    rw [ipcBarrierGrad_of_mem hx.1 hx.2]; simp only [div_one]; ring
  have hf_bot : Tendsto f (𝓝[>] 0) atBot := by
    have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun x : ℝ ↦ h ^ 2 * ipcBarrierGrad κ 1 x) (𝓝[>] 0) atBot :=
      (tendsto_const_mul_atBot_of_pos (sq_pos_of_pos hh)).mpr hdiv_tendsto
    simpa [f, add_comm] using hmul.atBot_add hid
  obtain ⟨a, ha0, ha1, hfa⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ f a < rhs := by
    have hex := ((hf_bot.eventually_lt_atBot rhs).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    obtain ⟨a, hfa, ha⟩ := hex; exact ⟨a, ha.1, ha.2, hfa⟩
  have hf1 : rhs < f 1 := by simp [f]; linarith
  have hcont : ContinuousOn f (Set.Icc a 1) := fun x hx ↦
    (continuousAt_id.add ((hasDerivAt_ipcBarrierGrad (κ := κ) zero_lt_one
      (lt_of_lt_of_le ha0 hx.1)).continuousAt.const_mul (h ^ 2))).continuousWithinAt
  obtain ⟨x, hxmem, hfx⟩ := intermediate_value_Ioo ha1.le hcont ⟨hfa, hf1⟩
  have hmono : StrictMonoOn f (Set.Ioo 0 1) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1)
    (fun y hy ↦ (continuousAt_id.add ((hasDerivAt_ipcBarrierGrad (κ := κ) zero_lt_one
      hy.1).continuousAt.const_mul (h ^ 2))).continuousWithinAt)
    (fun y hy ↦ by rw [interior_Ioo] at hy; exact ((hasDerivAt_id y).add
      ((hasDerivAt_ipcBarrierGrad (κ := κ) zero_lt_one hy.1).const_mul (h ^ 2))).hasDerivWithinAt)
    (fun y hy ↦ by
      rw [interior_Ioo] at hy; have hd2 := ipcBarrierDeriv2_pos hκ zero_lt_one hy.1 hy.2
      have : 0 < 1 + h ^ 2 * ipcBarrierDeriv2 κ 1 y := by positivity
      simpa using this)
  refine ⟨x, ⟨lt_trans ha0 hxmem.1, hxmem.2, hfx⟩, fun y ⟨hy0, hy1, hfy⟩ ↦ ?_⟩
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · linarith [hmono ⟨hy0, hy1⟩ ⟨lt_trans ha0 hxmem.1, hxmem.2⟩ hlt]
  · rfl
  · linarith [hmono ⟨lt_trans ha0 hxmem.1, hxmem.2⟩ ⟨hy0, hy1⟩ hgt]

private lemma ipc_a1_root_tendsto_one {κ : ℝ} (hκ : 0 < κ)
    {rhs x : ℝ → ℝ} (hrhs_lim : Tendsto (fun h : ℝ ↦ rhs h / h ^ 2) atTop (𝓝 0))
    (hx_mem : ∀ᶠ h in atTop, 0 < x h ∧ x h < 1 ∧ x h + h ^ 2 * ipcBarrierGrad κ 1 (x h) = rhs h) :
    Tendsto x atTop (𝓝 1) := by
  have hmono := strictMonoOn_ipcBarrierGrad hκ zero_lt_one
  rw [Metric.tendsto_nhds]; intro ε hε; set δ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hg_neg : ipcBarrierGrad κ 1 (1 - δ) < 0 :=
    ipcBarrierGrad_neg hκ zero_lt_one (by linarith) (by linarith)
  have hgrad_lim : Tendsto (fun h : ℝ ↦ ipcBarrierGrad κ 1 (x h)) atTop (𝓝 0) := by
    have hx_div : Tendsto (fun h : ℝ ↦ x h / h ^ 2) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro r hr
      filter_upwards [hx_mem, eventually_gt_atTop (max 1 (Real.sqrt (1 / r)))] with h hx hh
      have hh0 : 0 < h := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hh.le)
      have hsq : 1 / r < h ^ 2 := by
        have hsqrt : Real.sqrt (1 / r) < h := lt_of_le_of_lt (le_max_right _ _) hh
        have hnn : 0 ≤ Real.sqrt (1 / r) := Real.sqrt_nonneg _
        have hsq_lt : (Real.sqrt (1 / r)) ^ 2 < h ^ 2 := by nlinarith
        rwa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / r)] at hsq_lt
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hx.1 (sq_pos_of_pos hh0)),
        div_lt_iff₀ (sq_pos_of_pos hh0)]
      have := (div_lt_iff₀ hr).mp hsq; linarith [hx.2.1]
    have ht : Tendsto (fun h ↦ rhs h / h ^ 2 - x h / h ^ 2) atTop (𝓝 (0 - 0)) :=
      hrhs_lim.sub hx_div
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hx_mem, eventually_gt_atTop (0 : ℝ)] with h hx hh
    have hgrad : ipcBarrierGrad κ 1 (x h) = (rhs h - x h) / h ^ 2 := by
      rw [eq_div_iff (by positivity : h ^ 2 ≠ 0)]; linarith [hx.2.2]
    rw [hgrad]; ring
  filter_upwards [hx_mem, hgrad_lim.eventually (eventually_gt_nhds hg_neg)] with h hx hg
  have hgt : 1 - δ < x h := by
    by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · linarith [hmono ⟨hx.1, hx.2.1⟩ ⟨by linarith, by linarith⟩ hlt]
    · rw [heq] at hg; exact lt_irrefl _ hg
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left (ε / 2) (1 / 2)], by linarith [hx.2.1]⟩

/-- Large-`h` 4-step A-1 exact restitution on the 1D IPC barrier (`main.tex:1848–1849`): for any
stiffness `κ > 0`, `dHat = 1`, and phase `β ∈ (0, 1)` starting at `(β * h, -1)`, for all
sufficiently large `h` there exists an exact 4-step A-1 trajectory `(x₁, v₁), ..., (x₄, v₄)` with
`0 < x₁, x₂, x₃ < 1 < x₄`, `v₁ = -1`, and temporary kinetic energy drops at steps 2 and 3
(`(1/2) v₂^2 < 1/2` and `(1/2) v₃^2 < 1/2`), such that as `h → ∞`, `x₁, x₂, x₃ → 1`,
`x₄ / h → 1 - β`, `v₂ → -β`, `v₃ → 1 - β`, and `v₄ → 1`. -/
theorem ipc_a1_four_step_exact {κ β : ℝ} (hκ : 0 < κ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (x₁ v₁ x₂ v₂ x₃ v₃ x₄ v₄ : ℝ → ℝ),
      (∀ᶠ h in atTop,
        IsA1Step1D (ipcBarrierGrad κ 1) h (β * h) (-1) (x₁ h) (v₁ h) ∧
        IsA1Step1D (ipcBarrierGrad κ 1) h (x₁ h) (v₁ h) (x₂ h) (v₂ h) ∧
        IsA1Step1D (ipcBarrierGrad κ 1) h (x₂ h) (v₂ h) (x₃ h) (v₃ h) ∧
        IsA1Step1D (ipcBarrierGrad κ 1) h (x₃ h) (v₃ h) (x₄ h) (v₄ h) ∧
        0 < x₁ h ∧ x₁ h < 1 ∧ 0 < x₂ h ∧ x₂ h < 1 ∧ 0 < x₃ h ∧ x₃ h < 1 ∧ 1 < x₄ h ∧
        v₁ h = -1 ∧ (1 / 2 : ℝ) * v₂ h ^ 2 < 1 / 2 ∧ (1 / 2 : ℝ) * v₃ h ^ 2 < 1 / 2) ∧
      Tendsto x₁ atTop (𝓝 1) ∧ Tendsto x₂ atTop (𝓝 1) ∧ Tendsto x₃ atTop (𝓝 1) ∧
      Tendsto (fun h : ℝ ↦ x₄ h / h) atTop (𝓝 (1 - β)) ∧
      Tendsto v₂ atTop (𝓝 (-β)) ∧ Tendsto v₃ atTop (𝓝 (1 - β)) ∧ Tendsto v₄ atTop (𝓝 1) := by
  classical
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hinv1 : Tendsto (fun h : ℝ ↦ (1 : ℝ) / h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hinv2 : Tendsto (fun h : ℝ ↦ (1 : ℝ) / h ^ 2) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using hinv1.pow 2
  let root (h rhs : ℝ) : ℝ :=
    if hh : 0 < h then
      if hr : rhs < 1 then (exists_ipc_a1_unique_root hκ hh hr).choose else rhs
    else 1 / 2
  have hroot_lt : ∀ {h rhs : ℝ}, 0 < h → rhs < 1 →
      0 < root h rhs ∧ root h rhs < 1 ∧
        root h rhs + h ^ 2 * ipcBarrierGrad κ 1 (root h rhs) = rhs := fun hh hr ↦ by
    dsimp only [root]; rw [dite_eq_left hh, dite_eq_left hr]
    exact (exists_ipc_a1_unique_root hκ hh hr).choose_spec.1
  let x₁ : ℝ → ℝ := fun h ↦ root h ((β - 1) * h)
  let v₁ : ℝ → ℝ := fun h ↦ (-1 : ℝ) - h * ipcBarrierGrad κ 1 (β * h)
  let v₂ : ℝ → ℝ := fun h ↦ v₁ h - h * ipcBarrierGrad κ 1 (x₁ h)
  let x₂ : ℝ → ℝ := fun h ↦ root h (x₁ h + h * v₁ h)
  let v₃ : ℝ → ℝ := fun h ↦ v₂ h - h * ipcBarrierGrad κ 1 (x₂ h)
  let x₃ : ℝ → ℝ := fun h ↦ root h (x₂ h + h * v₂ h)
  let v₄ : ℝ → ℝ := fun h ↦ v₃ h - h * ipcBarrierGrad κ 1 (x₃ h)
  let x₄ : ℝ → ℝ := fun h ↦ x₃ h + h * v₃ h
  have hx₁_prop : ∀ᶠ h in atTop,
      0 < x₁ h ∧ x₁ h < 1 ∧ x₁ h + h ^ 2 * ipcBarrierGrad κ 1 (x₁ h) = (β - 1) * h ∧
        v₁ h = -1 := by
    filter_upwards [eventually_gt_atTop (max 1 (1 / β))] with h hh
    have hh0 : 0 < h := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hh.le)
    have hhb : 1 / β < h := lt_of_le_of_lt (le_max_right _ _) hh
    have hspec := hroot_lt hh0 (by nlinarith : (β - 1) * h < 1)
    have hx₀_ge : 1 ≤ β * h := by have := (div_lt_iff₀ hβ0).mp hhb; linarith
    exact ⟨hspec.1, hspec.2.1, hspec.2.2, by simp [v₁, ipcBarrierGrad_eq_zero_of_ge hx₀_ge]⟩
  have hx₁_lim : Tendsto x₁ atTop (𝓝 1) := by
    refine ipc_a1_root_tendsto_one hκ ?_ (hx₁_prop.mono fun h hh ↦ ⟨hh.1, hh.2.1, hh.2.2.1⟩)
    have ht : Tendsto (fun h : ℝ ↦ (β - 1) * (1 / h)) atTop (𝓝 ((β - 1) * 0)) :=
      hinv1.const_mul (β - 1)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh; field_simp [hh.ne']
  have hv₂_eq : ∀ᶠ h in atTop, v₂ h = -β + x₁ h / h := by
    filter_upwards [hx₁_prop, eventually_gt_atTop (0 : ℝ)] with h hx hh
    have hgrad : ipcBarrierGrad κ 1 (x₁ h) = ((β - 1) * h - x₁ h) / h ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hh.ne')]; linarith [hx.2.2.1]
    dsimp only [v₂]; rw [hx.2.2.2, hgrad]; field_simp [hh.ne']; ring
  have hv₂_lim : Tendsto v₂ atTop (𝓝 (-β)) := by
    have ht : Tendsto (fun h : ℝ ↦ -β + x₁ h * (1 / h)) atTop (𝓝 (-β + 1 * 0)) :=
      (tendsto_const_nhds (x := -β)).add (hx₁_lim.mul hinv1)
    rw [mul_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hv₂_eq] with h hv; rw [hv]; ring
  have hx₂_prop : ∀ᶠ h in atTop,
      0 < x₂ h ∧ x₂ h < 1 ∧ x₂ h + h ^ 2 * ipcBarrierGrad κ 1 (x₂ h) = x₁ h - h := by
    filter_upwards [hx₁_prop, eventually_gt_atTop (2 : ℝ)] with h hx1 hh
    have hrhs_eq : x₁ h + h * v₁ h = x₁ h - h := by rw [hx1.2.2.2]; ring
    have hrhs_lt : x₁ h + h * v₁ h < 1 := by rw [hrhs_eq]; linarith [hx1.2.1]
    have hspec := hroot_lt (by linarith : (0 : ℝ) < h) hrhs_lt
    dsimp only [x₂]; rw [← hrhs_eq]; exact hspec
  have hx₂_lim : Tendsto x₂ atTop (𝓝 1) := by
    refine ipc_a1_root_tendsto_one hκ ?_ hx₂_prop
    have ht : Tendsto (fun h : ℝ ↦ x₁ h * (1 / h ^ 2) - 1 / h) atTop (𝓝 (1 * 0 - 0)) :=
      (hx₁_lim.mul hinv2).sub hinv1
    rw [mul_zero, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh; field_simp [hh.ne']
  have hv₃_eq : ∀ᶠ h in atTop, v₃ h = (1 - β) + x₂ h / h := by
    filter_upwards [hx₂_prop, hv₂_eq, eventually_gt_atTop (0 : ℝ)] with h hx hv hh
    have hgrad : ipcBarrierGrad κ 1 (x₂ h) = (x₁ h - h - x₂ h) / h ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hh.ne')]; linarith [hx.2.2]
    dsimp only [v₃]; rw [hv, hgrad]; field_simp [hh.ne']; ring
  have hv₃_lim : Tendsto v₃ atTop (𝓝 (1 - β)) := by
    have ht : Tendsto (fun h : ℝ ↦ (1 - β) + x₂ h * (1 / h)) atTop (𝓝 ((1 - β) + 1 * 0)) :=
      (tendsto_const_nhds (x := 1 - β)).add (hx₂_lim.mul hinv1)
    rw [mul_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hv₃_eq] with h hv; rw [hv]; ring
  have hx₃_prop : ∀ᶠ h in atTop,
      0 < x₃ h ∧ x₃ h < 1 ∧ x₃ h + h ^ 2 * ipcBarrierGrad κ 1 (x₃ h) = x₂ h + x₁ h - β * h := by
    filter_upwards [hx₁_prop, hx₂_prop, hv₂_eq, eventually_gt_atTop (max 1 (2 / β))]
      with h hx1 hx2 hv2 hh
    have hh0 : 0 < h := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hh.le)
    have hhb : 2 < β * h := by
      have := (div_lt_iff₀ hβ0).mp (lt_of_le_of_lt (le_max_right _ _) hh); linarith
    have hrhs_eq : x₂ h + h * v₂ h = x₂ h + x₁ h - β * h := by rw [hv2]; field_simp [hh0.ne']; ring
    have hrhs_lt : x₂ h + h * v₂ h < 1 := by rw [hrhs_eq]; linarith [hx1.2.1, hx2.2.1]
    have hspec := hroot_lt hh0 hrhs_lt
    dsimp only [x₃]; rw [← hrhs_eq]; exact hspec
  have hx₃_lim : Tendsto x₃ atTop (𝓝 1) := by
    refine ipc_a1_root_tendsto_one hκ ?_ hx₃_prop
    have ht : Tendsto (fun h : ℝ ↦ (x₂ h + x₁ h) * (1 / h ^ 2) - β * (1 / h))
        atTop (𝓝 ((1 + 1) * 0 - β * 0)) :=
      ((hx₂_lim.add hx₁_lim).mul hinv2).sub (hinv1.const_mul β)
    rw [mul_zero, mul_zero, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh; field_simp [hh.ne']
  have hv₄_eq : ∀ᶠ h in atTop, v₄ h = 1 + (x₃ h - x₁ h) / h := by
    filter_upwards [hx₃_prop, hv₃_eq, eventually_gt_atTop (0 : ℝ)] with h hx3 hv3 hh
    have hgrad : ipcBarrierGrad κ 1 (x₃ h) = (x₂ h + x₁ h - β * h - x₃ h) / h ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hh.ne')]; linarith [hx3.2.2]
    dsimp only [v₄]; rw [hv3, hgrad]; field_simp [hh.ne']; ring
  have hv₄_lim : Tendsto v₄ atTop (𝓝 1) := by
    have ht : Tendsto (fun h : ℝ ↦ 1 + (x₃ h - x₁ h) * (1 / h))
        atTop (𝓝 (1 + (1 - 1) * 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add ((hx₃_lim.sub hx₁_lim).mul hinv1)
    rw [sub_self, zero_mul, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hv₄_eq] with h hv; rw [hv]; ring
  have hx₄_gt : ∀ᶠ h in atTop, 1 < x₄ h := by
    filter_upwards [hx₂_prop, hx₃_prop, hv₃_eq, eventually_gt_atTop (max 1 (1 / (1 - β)))]
      with h hx2 hx3 hv3 hh
    have hh0 : 0 < h := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hh.le)
    have hh1β : 1 < (1 - β) * h := by
      have := (div_lt_iff₀ h1β).mp (lt_of_le_of_lt (le_max_right _ _) hh); linarith
    have hx₄_eq : x₄ h = x₃ h + x₂ h + (1 - β) * h := by
      dsimp only [x₄]; rw [hv3]; field_simp [hh0.ne']; ring
    linarith [hx2.1, hx3.1]
  have hx₄_lim : Tendsto (fun h : ℝ ↦ x₄ h / h) atTop (𝓝 (1 - β)) := by
    have ht : Tendsto (fun h : ℝ ↦ x₃ h * (1 / h) + v₃ h) atTop (𝓝 (1 * 0 + (1 - β))) :=
      (hx₃_lim.mul hinv1).add hv₃_lim
    rw [mul_zero, zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh; dsimp only [x₄]; field_simp [hh.ne']
  have hkin₂ : ∀ᶠ h in atTop, (1 / 2 : ℝ) * v₂ h ^ 2 < 1 / 2 :=
    ((hv₂_lim.pow 2).const_mul (1 / 2 : ℝ)).eventually (eventually_lt_nhds (by nlinarith))
  have hkin₃ : ∀ᶠ h in atTop, (1 / 2 : ℝ) * v₃ h ^ 2 < 1 / 2 :=
    ((hv₃_lim.pow 2).const_mul (1 / 2 : ℝ)).eventually (eventually_lt_nhds (by nlinarith))
  refine ⟨x₁, v₁, x₂, v₂, x₃, v₃, x₄, v₄, ?_, hx₁_lim, hx₂_lim, hx₃_lim, hx₄_lim,
    hv₂_lim, hv₃_lim, hv₄_lim⟩
  filter_upwards [hx₁_prop, hx₂_prop, hx₃_prop, hv₂_eq, hv₃_eq, hx₄_gt, hkin₂, hkin₃,
    eventually_gt_atTop (0 : ℝ)] with h hx1 hx2 hx3 hv2 hv3 hx4 hke2 hke3 hh
  have hs1 : IsA1Step1D (ipcBarrierGrad κ 1) h (β * h) (-1) (x₁ h) (v₁ h) := by
    rw [isA1Step1D_def]; exact ⟨by linarith [hx1.2.2.1], rfl⟩
  have hs2 : IsA1Step1D (ipcBarrierGrad κ 1) h (x₁ h) (v₁ h) (x₂ h) (v₂ h) := by
    rw [isA1Step1D_def]; exact ⟨by rw [hx1.2.2.2]; linarith [hx2.2.2], rfl⟩
  have hs3 : IsA1Step1D (ipcBarrierGrad κ 1) h (x₂ h) (v₂ h) (x₃ h) (v₃ h) := by
    rw [isA1Step1D_def]; refine ⟨?_, rfl⟩
    have hrhs_eq : x₂ h + h * v₂ h = x₂ h + x₁ h - β * h := by rw [hv2]; field_simp [hh.ne']; ring
    linarith [hx3.2.2]
  have hs4 : IsA1Step1D (ipcBarrierGrad κ 1) h (x₃ h) (v₃ h) (x₄ h) (v₄ h) := by
    rw [isA1Step1D_def]; refine ⟨?_, rfl⟩
    rw [ipcBarrierGrad_eq_zero_of_ge hx4.le]; dsimp only [x₄]; ring
  exact ⟨hs1, hs2, hs3, hs4, hx1.1, hx1.2.1, hx2.1, hx2.2.1, hx3.1, hx3.2.1, hx4, hx1.2.2.2,
    hke2, hke3⟩

end Papers.arxiv_2602_08094
