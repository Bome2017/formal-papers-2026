module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghua Deng, Jianfeng Hou, "Fixed-density
   profiles for the semi-induced 4-vertex star", arXiv:2606.23351,
   https://arxiv.org/abs/2606.23351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23351.Preliminary
public import Papers.arxiv_2606_23351.LowerStaircaseFirstVar

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

/-!
# Small-Length Staircase Lower Bounds ($r \le 3$)

Second-derivative necessary condition at interior local minima, unit-interval bounds for the
staircase edge-density functional $\beta_r$, the one-variable two-gap functional $F_\beta$, and
lower bounds $F_r(\mathbf{x}) \ge M(\beta_r(\mathbf{x}))$ for all strict closed staircase patterns
of length $r \le 3$ in `arXiv:2606.23351` (*Fixed-density profiles for the semi-induced 4-vertex
star* by Jinghua Deng and Jianfeng Hou). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_23351.second_deriv_nonneg_of_isLocalMin`: second-derivative necessary
  condition $f''(u) \ge 0$ at an interior local minimum $u$ of a twice-differentiable real
  function.
* `Papers.arxiv_2606_23351.staircaseBeta_mem_Icc`,
  `Papers.arxiv_2606_23351.staircaseBeta_pos`: unit-interval membership
  $\beta_r(\mathbf{x}) \in [0, 1]$ for weak staircase patterns and strict positivity for strict
  staircase patterns of length $r \ge 1$.
* `Papers.arxiv_2606_23351.twoGapF`, `min_quasiStar_quasiClique_le_twoGapF`,
  `mBeta_le_twoGapF`, `mBeta_le_staircaseF_of_le_two`: the one-variable two-gap functional
  $F_\beta(t)$ and lower bound $F_r(\mathbf{x}) \ge M(\beta_r(\mathbf{x}))$ for strict patterns
  with $r \le 2$ and $x_r < 1$.
* `Papers.arxiv_2606_23351.mBeta_le_staircaseF_three_of_lt_one`: lower bound
  $F_3(\mathbf{x}) \ge M(\beta_3(\mathbf{x}))$ for strict three-gap patterns with $x_3 < 1$.
* `Papers.arxiv_2606_23351.mBeta_le_staircaseF_of_le_three_eq_one`,
  `Papers.arxiv_2606_23351.mBeta_le_staircaseF_of_le_three`: boundary ($x_r = 1$) and combined
  lower bounds $F_r(\mathbf{x}) \ge M(\beta_r(\mathbf{x}))$ for all strict staircase patterns of
  length $r \le 3$.

## Source correspondence

* `main.tex`, Section 4:
  * Lemma 4.8 (`\label{lem:one-two-gaps}`, `\eqref{eq:Fbeta-two}`, `\eqref{eq:two-gap-range}`,
    `\eqref{eq:two-gap-eq1}`, `\eqref{eq:two-gap-eq2}`): `twoGapF`,
    `min_quasiStar_quasiClique_le_twoGapF`, `mBeta_le_twoGapF`, `mBeta_le_staircaseF_of_le_two`.
  * Lemma 4.9 (`\label{lem:three-gaps}`, `\eqref{eq:three-beta}`--`\eqref{eq:b-x2-bound}`):
    `mBeta_le_staircaseF_three_of_lt_one`.
  * Lemma 4.11 small-length boundary cases (`main.tex` lines 2732--2758):
    `mBeta_le_staircaseF_of_le_three_eq_one`, `mBeta_le_staircaseF_of_le_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

open Filter Topology

/-! ### 1. Second-Derivative Necessary Condition at Interior Local Minima -/

/-- Second-derivative necessary condition at an interior local minimum of a twice-differentiable
real function. -/
theorem second_deriv_nonneg_of_isLocalMin {f f' : ℝ → ℝ} {u f'' δ : ℝ} (hδ : 0 < δ)
    (hmin : IsLocalMin f u)
    (hf' : ∀ x ∈ Set.Ioo (u - δ) (u + δ), HasDerivAt f (f' x) x)
    (hf'0 : f' u = 0)
    (hf'' : HasDerivAt f' f'' u) :
    0 ≤ f'' := by
  by_contra! hneg
  have hslope : Tendsto (slope f' u) (𝓝[>] u) (𝓝 f'') :=
    (hasDerivAt_iff_tendsto_slope.mp hf'').mono_left
      (nhdsWithin_mono u fun x (hx : u < x) ↦ ne_of_gt hx)
  have hev_neg : ∀ᶠ x in 𝓝[>] u, slope f' u x < 0 :=
    hslope.eventually (gt_mem_nhds hneg)
  obtain ⟨b, hub, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_neg
  have hub' : u < b := hub
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmin
  set h : ℝ := min (δ / 2) (min ((b - u) / 2) (ε / 2))
  have hh_pos : 0 < h := by
    simp only [h, lt_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hh_lt_δ : h < δ := by
    have : h ≤ δ / 2 := min_le_left _ _
    linarith
  have hh_lt_bu : u + h ≤ b := by
    have : h ≤ (b - u) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hh_lt_ε : h < ε := by
    have : h ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hle_uh : f u ≤ f (u + h) := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, show u + h - u = h by ring, abs_of_pos hh_pos]
    exact hh_lt_ε
  have hcont : ContinuousOn f (Set.Icc u (u + h)) := fun x hx ↦
    (hf' x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
  have hd_on : ∀ x ∈ Set.Ioo u (u + h), HasDerivAt f (f' x) x := fun x hx ↦
    hf' x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ :=
    exists_hasDerivAt_eq_slope f f' (by linarith : u < u + h) hcont hd_on
  have hξ_ge : 0 ≤ f' ξ := by
    rw [hξ_eq]
    exact div_nonneg (by linarith) (by linarith)
  have hξ_neg : f' ξ < 0 := by
    have hmul : slope f' u ξ < 0 := hb ⟨hξ.1, lt_of_lt_of_le hξ.2 hh_lt_bu⟩
    rw [slope_def_field, hf'0, sub_zero, div_lt_iff₀ (by linarith [hξ.1])] at hmul
    linarith
  linarith

/-! ### 2. Unit-Interval Bounds and Positivity for $\beta_r$ -/

private lemma sum_staircase_gaps (r : ℕ) (x : Fin (r + 1) → ℝ) :
    ∑ i : Fin r, (x i.succ - x i.castSucc) = x (Fin.last r) - x 0 := by
  induction r with
  | zero =>
    simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := ih (fun j : Fin (n + 1) ↦ x j.castSucc)
    simp only [Fin.castSucc_zero] at hstep
    have hsucc : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hsucc]
    rw [hstep]
    simp only [Fin.succ_last]
    ring

/-- For every weak closed staircase pattern $\mathbf{x}$, the edge-density functional
$\beta_r(\mathbf{x})$ lies in $[0, 1]$. -/
theorem staircaseBeta_mem_Icc {r : ℕ} {x : Fin (r + 1) → ℝ} (hx : IsWeakStaircase r x) :
    staircaseBeta r x ∈ Set.Icc 0 1 := by
  rw [isWeakStaircase_iff] at hx
  obtain ⟨hx0, hmono, hxr⟩ := hx
  have hx_nonneg : ∀ j : Fin (r + 1), 0 ≤ x j := fun j ↦ hx0 ▸ hmono (Fin.zero_le j)
  have hx_le_one : ∀ j : Fin (r + 1), x j ≤ 1 := fun j ↦ (hmono (Fin.le_last j)).trans hxr
  have hgap_nonneg : ∀ i : Fin r, 0 ≤ x i.succ - x i.castSucc := fun i ↦
    sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i))
  rw [staircaseBeta_def, Set.mem_Icc]
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hgap_nonneg i) (hx_nonneg _), ?_⟩
  calc
    ∑ i : Fin r, (x i.succ - x i.castSucc) * x ⟨r - i.1, by omega⟩
      ≤ ∑ i : Fin r, (x i.succ - x i.castSucc) * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hx_le_one _) (hgap_nonneg i)
    _ = ∑ i : Fin r, (x i.succ - x i.castSucc) := by simp
    _ = x (Fin.last r) - x 0 := sum_staircase_gaps r x
    _ ≤ 1 := by linarith

/-- For every strict closed staircase pattern $\mathbf{x}$ of length $r \ge 1$, the edge-density
functional $\beta_r(\mathbf{x})$ is strictly positive. -/
theorem staircaseBeta_pos {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hr : 1 ≤ r) (hx : IsStrictStaircase r x) :
    0 < staircaseBeta r x := by
  have hweak := hx.isWeakStaircase
  rw [isWeakStaircase_iff] at hweak
  obtain ⟨hx0, hmono, _⟩ := hweak
  rw [isStrictStaircase_iff] at hx
  obtain ⟨_, hstrict, _⟩ := hx
  rw [staircaseBeta_def]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨⟨0, hr⟩, Finset.mem_univ _, ?_⟩
  · have hgap : 0 ≤ x i.succ - x i.castSucc := sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i))
    have hlev : 0 ≤ x ⟨r - i.1, by omega⟩ := hx0 ▸ hmono (Fin.zero_le _)
    exact mul_nonneg hgap hlev
  · have h01 : (0 : Fin (r + 1)) < ⟨1, by omega⟩ := by
      simp [Fin.lt_def]
    have h0r : (0 : Fin (r + 1)) < ⟨r, by omega⟩ := by
      simp [Fin.lt_def]
      omega
    have hgap : 0 < x (⟨0, hr⟩ : Fin r).succ - x (⟨0, hr⟩ : Fin r).castSucc := by
      change 0 < x ⟨1, by omega⟩ - x 0
      linarith [hstrict h01]
    have hlev : 0 < x ⟨r - 0, by omega⟩ := by
      have := hstrict h0r
      simpa only [Nat.sub_zero, hx0] using this
    exact mul_pos hgap hlev

/-! ### 3. One-Variable Two-Gap Functional and $r \le 2$ Bound -/

/-- One-variable two-gap $S_{2,1}$-density functional
$F_\beta(t) = \frac{\beta - t^2}{2t}\psi(t) + t\,\psi\!\left(\frac{\beta + t^2}{2t}\right)$
(`\eqref{eq:Fbeta-two}`). -/
noncomputable def twoGapF (β t : ℝ) : ℝ :=
  ((β - t ^ 2) / (2 * t)) * psi t + t * psi ((β + t ^ 2) / (2 * t))

theorem twoGapF_def :
    twoGapF =
      fun β t ↦ ((β - t ^ 2) / (2 * t)) * psi t + t * psi ((β + t ^ 2) / (2 * t)) := by
  rfl

@[simp, grind =]
theorem twoGapF_apply (β t : ℝ) :
    twoGapF β t = ((β - t ^ 2) / (2 * t)) * psi t + t * psi ((β + t ^ 2) / (2 * t)) := by
  rfl

private def twoGapR (β x : ℝ) : ℝ :=
  -β ^ 2 - β * x ^ 2 + β * x + 6 * x ^ 4 - 3 * x ^ 3

private noncomputable def twoGapH (β x : ℝ) : ℝ :=
  (x ^ 2 - β) / (4 * x ^ 3)

private noncomputable def twoGapDeriv (β x : ℝ) : ℝ :=
  twoGapH β x * twoGapR β x

private lemma twoGapF_left_endpoint {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    twoGapF β (1 - √(1 - β)) = quasiStarProfile β := by
  set a : ℝ := 1 - √(1 - β) with ha_def
  have hs_sq : (√(1 - β)) ^ 2 = 1 - β := Real.sq_sqrt (by linarith)
  have hs_lt1 : √(1 - β) < 1 := by
    by_contra! hge
    nlinarith [Real.sqrt_nonneg (1 - β)]
  have ha_pos : 0 < a := by linarith
  have ha_ne : 2 * a ≠ 0 := by linarith
  have h1a : 1 - a = √(1 - β) := by rw [ha_def]; ring
  have h1a_sq : (1 - a) ^ 2 = 1 - β := by rw [h1a, hs_sq]
  have hbeta_eq : β = 2 * a - a ^ 2 := by
    linarith [show (1 - a) ^ 2 = 1 - 2 * a + a ^ 2 by ring]
  have hquot1 : (β + a ^ 2) / (2 * a) = 1 := by
    rw [div_eq_iff ha_ne]
    linarith
  have hquot2 : (β - a ^ 2) / (2 * a) = 1 - a := by
    rw [div_eq_iff ha_ne, hbeta_eq]
    ring
  rw [twoGapF_apply, hquot1, hquot2, psi_apply, psi_apply, quasiStarProfile_apply, ← ha_def,
    ← h1a_sq]
  ring

private lemma twoGapF_right_endpoint {β : ℝ} (hβ0 : 0 < β) :
    twoGapF β (√β) = quasiCliqueProfile β := by
  set b : ℝ := √β with hb_def
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hβ0
  have hb_ne : 2 * b ≠ 0 := by linarith
  have hb_sq : b ^ 2 = β := Real.sq_sqrt hβ0.le
  rw [twoGapF_apply, quasiCliqueProfile_apply, ← hb_def]
  have hquot1 : (β - b ^ 2) / (2 * b) = 0 := by rw [hb_sq, sub_self, zero_div]
  have hquot2 : (β + b ^ 2) / (2 * b) = b := by
    rw [div_eq_iff hb_ne, ← hb_sq]
    ring
  rw [hquot1, hquot2, psi_apply]
  ring

private lemma hasDerivAt_twoGapF {β x : ℝ} (hx : 0 < x) :
    HasDerivAt (twoGapF β) (twoGapDeriv β x) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have h2x_ne : 2 * x ≠ 0 := by positivity
  have hd_num1 : HasDerivAt (fun t : ℝ ↦ β - t ^ 2) (0 - 2 * x ^ 1) x :=
    (hasDerivAt_const x β).sub (hasDerivAt_pow 2 x)
  have hd_num2 : HasDerivAt (fun t : ℝ ↦ β + t ^ 2) (0 + 2 * x ^ 1) x :=
    (hasDerivAt_const x β).add (hasDerivAt_pow 2 x)
  have hd_den : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) x :=
    (hasDerivAt_id x).const_mul 2
  have hd_q1 := hd_num1.div hd_den h2x_ne
  have hd_q2 := hd_num2.div hd_den h2x_ne
  have hd_psi1 := hasDerivAt_psi x
  have hd_psi2 := (hasDerivAt_psi ((β + x ^ 2) / (2 * x))).comp x hd_q2
  have hd_sum := (hd_q1.mul hd_psi1).add ((hasDerivAt_id x).mul hd_psi2)
  have hfun : twoGapF β =
      (((fun t ↦ β - t ^ 2) / fun t ↦ 2 * t) * psi +
        id * (psi ∘ ((fun t ↦ β + t ^ 2) / fun t ↦ 2 * t))) := by
    ext t
    exact twoGapF_apply β t
  rw [hfun]
  refine hd_sum.congr_deriv ?_
  dsimp [twoGapDeriv, twoGapH, twoGapR]
  rw [psi_apply, psi_apply, psiDeriv_apply, psiDeriv_apply]
  have h4x3_ne : 4 * x ^ 3 ≠ 0 := by positivity
  have h2x2_ne : (2 * x) ^ 2 ≠ 0 := by positivity
  field_simp [hx_ne, h2x_ne, h2x2_ne, h4x3_ne]
  ring

private lemma hasDerivAt_twoGapDeriv_of_root {β u : ℝ} (hu : 0 < u) (hR : twoGapR β u = 0) :
    HasDerivAt (twoGapDeriv β)
      (twoGapH β u * (-2 * β * u + β + 24 * u ^ 3 - 9 * u ^ 2)) u := by
  have hd_H : HasDerivAt (twoGapH β)
      (((2 * u ^ 1 - 0) * (4 * u ^ 3) - (u ^ 2 - β) * (4 * (3 * u ^ 2))) /
        (4 * u ^ 3) ^ 2) u := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - β) (2 * u ^ 1 - 0) u :=
      (hasDerivAt_pow 2 u).sub (hasDerivAt_const u β)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 3) (4 * (3 * u ^ 2)) u :=
      (hasDerivAt_pow 3 u).const_mul 4
    have h4u3_ne : 4 * u ^ 3 ≠ 0 := by positivity
    have hfun : twoGapH β = (fun x ↦ x ^ 2 - β) / (fun x ↦ 4 * x ^ 3) := by
      ext x; rfl
    rw [hfun]
    exact hd1.div hd2 h4u3_ne
  have hd_R : HasDerivAt (twoGapR β) (-2 * β * u + β + 24 * u ^ 3 - 9 * u ^ 2) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -β ^ 2 - β * x ^ 2) (0 - β * (2 * u ^ 1)) u :=
      (hasDerivAt_const u (-β ^ 2)).sub ((hasDerivAt_pow 2 u).const_mul β)
    have h2 : HasDerivAt (fun x : ℝ ↦ β * x) (β * 1) u := (hasDerivAt_id u).const_mul β
    have h3 : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 4) (6 * (4 * u ^ 3)) u :=
      (hasDerivAt_pow 4 u).const_mul 6
    have h4 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 3) (3 * (3 * u ^ 2)) u :=
      (hasDerivAt_pow 3 u).const_mul 3
    have hfun : twoGapR β =
        (((fun x ↦ -β ^ 2 - β * x ^ 2) + fun x ↦ β * x) + fun x ↦ 6 * x ^ 4) -
          fun x ↦ 3 * x ^ 3 := by
      ext x; rfl
    rw [hfun]
    refine (((h1.add h2).add h3).sub h4).congr_deriv ?_
    ring
  have hfun : twoGapDeriv β = twoGapH β * twoGapR β := by ext x; rfl
  rw [hfun]
  refine (hd_H.mul hd_R).congr_deriv ?_
  rw [hR]
  ring

private lemma twoGap_uv_lt_one {u v : ℝ} (hv1 : v < 1)
    (heq1 : -2 * v ^ 2 + u * v + v + 3 * u ^ 2 - 2 * u = 0)
    (heq2 : v * (1 - 2 * u) + 13 * u ^ 2 - 5 * u ≤ 0) :
    u + v < 1 := by
  have hu_lt_half : u < 1 / 2 := by
    by_contra! hu_ge
    have h12u : 1 - 2 * u ≤ 0 := by linarith only [hu_ge]
    have hv_ge : 1 - 2 * u ≤ v * (1 - 2 * u) := by nlinarith only [hv1, h12u]
    have hsq : 0 ≤ (26 * u - 7) ^ 2 := sq_nonneg (26 * u - 7)
    have hid : 52 * ((1 - 2 * u) + 13 * u ^ 2 - 5 * u) = (26 * u - 7) ^ 2 + 3 := by ring
    linarith only [heq2, hv_ge, hsq, hid]
  by_contra! huv_ge
  have hd_nn : 0 ≤ v - (1 - u) := by linarith only [huv_ge]
  have hQ_expand : -2 * v ^ 2 + u * v + v + 3 * u ^ 2 - 2 * u =
      (2 * u - 1) + (v - (1 - u)) * (5 * u - 3) - 2 * (v - (1 - u)) ^ 2 := by
    ring
  have hd1 : (v - (1 - u)) * (5 * u - 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hd_nn (by linarith only [hu_lt_half])
  have hd2 : 0 ≤ (v - (1 - u)) ^ 2 := sq_nonneg (v - (1 - u))
  linarith only [heq1, hQ_expand, hu_lt_half, hd1, hd2]

/-- For every $\beta \in (0, 1)$ and $t \in (1 - \sqrt{1 - \beta}, \sqrt{\beta})$, the two-gap
value $F_\beta(t)$ is at least $\min\{\mathrm{cc}(\beta), c(\beta)\}$.
-/
theorem min_quasiStar_quasiClique_le_twoGapF {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : t ∈ Set.Ioo (1 - √(1 - β)) (√β)) :
    min (quasiStarProfile β) (quasiCliqueProfile β) ≤ twoGapF β t := by
  by_contra! ht_lt
  set a : ℝ := 1 - √(1 - β) with ha_def
  set b : ℝ := √β with hb_def
  have hs1b_sq : (√(1 - β)) ^ 2 = 1 - β := Real.sq_sqrt (by linarith)
  have hsb_sq : b ^ 2 = β := Real.sq_sqrt hβ0.le
  have hs1b_lt1 : √(1 - β) < 1 := by
    by_contra! hge
    nlinarith [Real.sqrt_nonneg (1 - β)]
  have ha_pos : 0 < a := by linarith
  have hb_lt1 : b < 1 := by
    by_contra! hge
    nlinarith
  have hcont : ContinuousOn (twoGapF β) (Set.Icc a b) := by
    have hfun : twoGapF β = fun x : ℝ ↦
        ((β - x ^ 2) / (2 * x)) * psi x + x * psi ((β + x ^ 2) / (2 * x)) :=
      funext (twoGapF_apply β)
    have h2x_ne : ∀ x ∈ Set.Icc a b, 2 * x ≠ 0 := fun x hx ↦ by linarith [hx.1]
    have hpsi : Continuous psi := continuous_psi
    rw [hfun]
    have hq1 : ContinuousOn (fun x : ℝ ↦ (β - x ^ 2) / (2 * x)) (Set.Icc a b) :=
      (continuousOn_const.sub (continuousOn_id.pow 2)).div
        (continuousOn_const.mul continuousOn_id) h2x_ne
    have hq2 : ContinuousOn (fun x : ℝ ↦ (β + x ^ 2) / (2 * x)) (Set.Icc a b) :=
      (continuousOn_const.add (continuousOn_id.pow 2)).div
        (continuousOn_const.mul continuousOn_id) h2x_ne
    exact (hq1.mul (hpsi.comp_continuousOn continuousOn_id)).add
      (continuousOn_id.mul (hpsi.comp_continuousOn hq2))
  have hne_Icc : (Set.Icc a b).Nonempty := ⟨t, Set.Ioo_subset_Icc_self ht⟩
  obtain ⟨u, hu_Icc, hu_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hcont
  have hu_lt_min : twoGapF β u < min (quasiStarProfile β) (quasiCliqueProfile β) :=
    (hu_min (Set.Ioo_subset_Icc_self ht)).trans_lt ht_lt
  have hu_ne_a : u ≠ a := by
    intro heq
    rw [heq, ha_def, twoGapF_left_endpoint hβ0 hβ1] at hu_lt_min
    exact lt_irrefl _ (hu_lt_min.trans_le (min_le_left _ _))
  have hu_ne_b : u ≠ b := by
    intro heq
    rw [heq, hb_def, twoGapF_right_endpoint hβ0] at hu_lt_min
    exact lt_irrefl _ (hu_lt_min.trans_le (min_le_right _ _))
  have hu_Ioo : u ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hu_Icc.1 hu_ne_a.symm, lt_of_le_of_ne hu_Icc.2 hu_ne_b⟩
  have hu_pos : 0 < u := ha_pos.trans hu_Ioo.1
  have hu_lt1 : u < 1 := hu_Ioo.2.trans hb_lt1
  have hu_sq_lt : u ^ 2 < β := by
    have := hu_Ioo.2
    nlinarith
  have hloc_min : IsLocalMin (twoGapF β) u :=
    hu_min.isLocalMin (Icc_mem_nhds hu_Ioo.1 hu_Ioo.2)
  have hdf_u : HasDerivAt (twoGapF β) (twoGapDeriv β u) u := hasDerivAt_twoGapF hu_pos
  have hf'0 : twoGapDeriv β u = 0 := by
    rw [← hdf_u.deriv]
    exact hloc_min.deriv_eq_zero
  have hHu_neg : twoGapH β u < 0 := by
    dsimp [twoGapH]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hRu_eq : twoGapR β u = 0 :=
    (mul_eq_zero.mp hf'0).resolve_left hHu_neg.ne
  set v : ℝ := (β + u ^ 2) / (2 * u) with hv_def
  have hu2_ne : 2 * u ≠ 0 := by positivity
  have hbeta_uv : β = 2 * u * v - u ^ 2 := by
    have : v * (2 * u) = β + u ^ 2 := by
      rw [hv_def, div_mul_cancel₀ _ hu2_ne]
    linarith
  have hv_gt_u : u < v := by
    have : (v - u) * (2 * u) = β - u ^ 2 := by linarith
    nlinarith
  have hv_lt1 : v < 1 := by
    have h1u_lt : 1 - u < √(1 - β) := by linarith [hu_Ioo.1]
    have h1u_sq : (1 - u) ^ 2 < 1 - β := by
      nlinarith [show 0 ≤ 1 - u by linarith]
    have : (1 - v) * (2 * u) = 1 - β - (1 - u) ^ 2 := by linarith
    nlinarith
  have heq1 : -2 * v ^ 2 + u * v + v + 3 * u ^ 2 - 2 * u = 0 := by
    have hR_factor :
        twoGapR β u = 2 * u ^ 2 * (-2 * v ^ 2 + u * v + v + 3 * u ^ 2 - 2 * u) := by
      dsimp [twoGapR]
      rw [hbeta_uv]
      ring
    rw [hR_factor] at hRu_eq
    exact (mul_eq_zero.mp hRu_eq).resolve_left (by positivity)
  have hf''_nonneg : 0 ≤ twoGapH β u * (-2 * β * u + β + 24 * u ^ 3 - 9 * u ^ 2) := by
    refine second_deriv_nonneg_of_isLocalMin (δ := u / 2) (by linarith) hloc_min
      (fun x hx ↦ hasDerivAt_twoGapF (by linarith [hx.1])) hf'0
      (hasDerivAt_twoGapDeriv_of_root hu_pos hRu_eq)
  have hR'_nonpos : -2 * β * u + β + 24 * u ^ 3 - 9 * u ^ 2 ≤ 0 := by
    by_contra! hpos
    linarith [mul_neg_of_neg_of_pos hHu_neg hpos]
  have heq2 : v * (1 - 2 * u) + 13 * u ^ 2 - 5 * u ≤ 0 := by
    have hR'_factor : -2 * β * u + β + 24 * u ^ 3 - 9 * u ^ 2 =
        2 * u * (v * (1 - 2 * u) + 13 * u ^ 2 - 5 * u) := by
      rw [hbeta_uv]
      ring
    rw [hR'_factor] at hR'_nonpos
    nlinarith
  have huv_lt1 : u + v < 1 := twoGap_uv_lt_one hv_lt1 heq1 heq2
  have hFu_gt : u ^ 2 * v ^ 2 < twoGapF β u := by
    have hquot : (β - u ^ 2) / (2 * u) = v - u := by
      rw [div_eq_iff hu2_ne]
      linarith
    rw [twoGapF_apply, hquot, ← hv_def, psi_apply, psi_apply]
    have hterm1 : 0 ≤ (v - u) * (u ^ 2 * (1 - u)) := by
      have : 0 ≤ v - u := by linarith
      have : 0 ≤ 1 - u := by linarith
      positivity
    have hterm2 : u ^ 2 * v ^ 2 < u * (v ^ 2 * (1 - v)) := by
      have huv2_pos : 0 < u * v ^ 2 := by positivity
      have h1v_gt : u < 1 - v := by linarith
      calc
        u ^ 2 * v ^ 2 = (u * v ^ 2) * u := by ring
        _ < (u * v ^ 2) * (1 - v) := mul_lt_mul_of_pos_left h1v_gt huv2_pos
        _ = u * (v ^ 2 * (1 - v)) := by ring
    linarith only [hterm1, hterm2]
  have hbeta_sq_le : β ^ 2 / 4 ≤ u ^ 2 * v ^ 2 := by
    have hle : β ≤ 2 * u * v := by linarith only [hbeta_uv, sq_nonneg u]
    have hsq : β ^ 2 ≤ 4 * (u ^ 2 * v ^ 2) := by nlinarith only [hβ0, hle]
    linarith only [hsq]
  have hcc_le : quasiStarProfile β ≤ β ^ 2 / 4 :=
    quasiStarProfile_le_sq_div_four ⟨hβ0.le, hβ1.le⟩
  have hmin_le : min (quasiStarProfile β) (quasiCliqueProfile β) ≤ quasiStarProfile β :=
    min_le_left _ _
  linarith only [hu_lt_min, hmin_le, hcc_le, hbeta_sq_le, hFu_gt]

/-- For every $\beta \in (0, 1)$ and $t \in (1 - \sqrt{1 - \beta}, \sqrt{\beta})$,
$M(\beta) \le F_\beta(t)$. -/
theorem mBeta_le_twoGapF {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : t ∈ Set.Ioo (1 - √(1 - β)) (√β)) :
    mBeta β ≤ twoGapF β t := by
  have hβ : β ∈ Set.Icc 0 1 := ⟨hβ0.le, hβ1.le⟩
  exact (le_min (mBeta_le_quasiStarProfile hβ) (mBeta_le_quasiCliqueProfile hβ)).trans
    (min_quasiStar_quasiClique_le_twoGapF hβ0 hβ1 ht)

/-- Lower bound $M(\beta_r(\mathbf{x})) \le F_r(\mathbf{x})$ for strict staircase patterns with at
most two positive gaps and $x_r < 1$. -/
theorem mBeta_le_staircaseF_of_le_two {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hr : r ≤ 2) (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) < 1) :
    mBeta (staircaseBeta r x) ≤ staircaseF r x := by
  rw [isStrictStaircase_iff] at hx
  obtain ⟨hx0, hstrict, _⟩ := hx
  interval_cases r
  · simp [mBeta_zero]
  · have hx1_pos : 0 < x 1 := hx0 ▸ hstrict (by decide : (0 : Fin 2) < 1)
    have hx1_lt1 : x 1 < 1 := hxr
    have hbeta : staircaseBeta 1 x = x 1 ^ 2 := by
      rw [staircaseBeta_one, hx0]
      ring
    have hF : staircaseF 1 x = quasiCliqueProfile (staircaseBeta 1 x) := by
      rw [staircaseF_one, hx0, psi_apply, hbeta, quasiCliqueProfile_apply,
        Real.sqrt_sq hx1_pos.le]
      ring
    have hβ_mem : staircaseBeta 1 x ∈ Set.Icc 0 1 := by
      rw [hbeta]
      exact ⟨by positivity, by nlinarith⟩
    rw [hF]
    exact mBeta_le_quasiCliqueProfile hβ_mem
  · have hx1_pos : 0 < x 1 := hx0 ▸ hstrict (by decide : (0 : Fin 3) < 1)
    have hx12 : x 1 < x 2 := hstrict (by decide : (1 : Fin 3) < 2)
    have hx2_lt1 : x 2 < 1 := hxr
    set β : ℝ := staircaseBeta 2 x
    have hbeta : β = 2 * x 1 * x 2 - x 1 ^ 2 := by
      rw [show β = staircaseBeta 2 x from rfl, staircaseBeta_two, hx0]
      ring
    have hβ0 : 0 < β := by nlinarith
    have h1β : 1 - β = (1 - x 1) ^ 2 + 2 * x 1 * (1 - x 2) := by
      rw [hbeta]
      ring
    have hβ1 : β < 1 := by
      have : 0 < (1 - x 1) ^ 2 + 2 * x 1 * (1 - x 2) := by
        have : 0 < 1 - x 1 := by linarith
        have : 0 < 1 - x 2 := by linarith
        positivity
      linarith
    have hx1_lt_sqrt : x 1 < √β := Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hx1_gt_left : 1 - √(1 - β) < x 1 := by
      have hsq : (1 - x 1) ^ 2 < 1 - β := by
        rw [h1β]
        have : 0 < 2 * x 1 * (1 - x 2) := by
          have : 0 < 1 - x 2 := by linarith
          positivity
        linarith
      linarith [Real.lt_sqrt_of_sq_lt hsq]
    have hF_eq : staircaseF 2 x = twoGapF β (x 1) := by
      rw [staircaseF_two, hx0, twoGapF_apply]
      have hx1_ne : 2 * x 1 ≠ 0 := by positivity
      have hq1 : (β - x 1 ^ 2) / (2 * x 1) = x 2 - x 1 := by
        rw [div_eq_iff hx1_ne, hbeta]
        ring
      have hq2 : (β + x 1 ^ 2) / (2 * x 1) = x 2 := by
        rw [div_eq_iff hx1_ne, hbeta]
        ring
      rw [hq1, hq2]
      ring
    rw [hF_eq]
    exact mBeta_le_twoGapF hβ0 hβ1 ⟨hx1_gt_left, hx1_lt_sqrt⟩

/-! ### 4. Three-Gap Strict Patterns with $x_3 < 1$ -/

private noncomputable def threeGapM0 (x₁ x₂ : ℝ) : ℝ :=
  -(2 * x₂ - 1) * x₁ ^ 2 - x₁ * (1 - x₂) * (3 * (x₂ - 1 / 3) ^ 2 + 2 / 3) -
    3 * x₂ * (1 - x₂) ^ 3

private lemma threeGapM0_neg {x₁ x₂ : ℝ} (hx1 : 0 < x₁) (hx2_half : 1 / 2 < x₂)
    (hx2_lt1 : x₂ < 1) :
    threeGapM0 x₁ x₂ < 0 := by
  dsimp [threeGapM0]
  have h2x2_pos : 0 < 2 * x₂ - 1 := by linarith
  have h1x2_pos : 0 < 1 - x₂ := by linarith
  have hp1 : 0 < (2 * x₂ - 1) * x₁ ^ 2 := by positivity
  have hp2 : 0 < x₁ * (1 - x₂) * (3 * (x₂ - 1 / 3) ^ 2 + 2 / 3) := by positivity
  have hp3 : 0 < 3 * x₂ * (1 - x₂) ^ 3 := by positivity
  linarith

private lemma threeGap_cBeta_le {x₁ x₂ x₃ β s : ℝ}
    (hx1_pos : 0 < x₁) (hx12 : x₁ < x₂) (hx23 : x₂ < x₃) (hx3_lt1 : x₃ < 1)
    (hs_def : s = β - x₂ ^ 2) (hs_eq : s = 2 * x₁ * (x₃ - x₂))
    (hT_ge : 0 ≤ s * (1 - 2 * x₂) + 6 * x₂ ^ 2 * (1 - x₂) ^ 2) :
    cBeta β x₂ ≤ x₁ * psi x₃ + (x₂ - x₁) * psi x₂ + (x₃ - x₂) * psi x₁ := by
  have hx2_pos : 0 < x₂ := hx1_pos.trans hx12
  have hx2_lt1 : x₂ < 1 := hx23.trans hx3_lt1
  have hx2_ne1 : x₂ ≠ 1 := hx2_lt1.ne
  have hs_pos : 0 < s := by
    rw [hs_eq]
    have : 0 < x₃ - x₂ := by linarith
    positivity
  have hs_lt_upper : s < 2 * x₁ * (1 - x₂) := by
    rw [hs_eq]
    nlinarith
  set N : ℝ :=
    s * ((1 - x₂) ^ 2 - x₁ ^ 2) + 2 * x₁ ^ 2 * (1 - x₂) * (1 - x₁) +
      4 * x₁ * x₂ * (1 - x₂) ^ 2 with hN_def
  have hdiff :
      (x₁ * psi x₃ + (x₂ - x₁) * psi x₂ + (x₃ - x₂) * psi x₁) - cBeta β x₂ =
        s * (2 * x₁ * (1 - x₂) - s) * N / (8 * x₁ ^ 2 * (1 - x₂) ^ 2) := by
    rw [cBeta_of_ne_one hx2_ne1, hBeta_of_ne_one hx2_ne1, ← hs_def]
    have h1x2_ne : 1 - x₂ ≠ 0 := by linarith
    have hden_ne : 8 * x₁ ^ 2 * (1 - x₂) ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hden_ne, hN_def, hs_eq, psi_apply, psi_apply, psi_apply]
    set h : ℝ := 2 * x₁ * (x₃ - x₂) / (2 * (1 - x₂)) with hh_def
    have hh_mul : h * (1 - x₂) = x₁ * (x₃ - x₂) := by
      rw [hh_def]
      field_simp [h1x2_ne]
    calc
      ((x₁ * (x₃ ^ 2 * (1 - x₃)) + (x₂ - x₁) * (x₂ ^ 2 * (1 - x₂)) +
          (x₃ - x₂) * (x₁ ^ 2 * (1 - x₁))) -
        ((x₂ - h) * x₂ ^ 2 * (1 - x₂) + (1 - x₂) * h ^ 2 * (1 - h))) *
          (8 * x₁ ^ 2 * (1 - x₂) ^ 2)
        = 8 * x₁ ^ 2 *
            ((x₁ * (x₃ ^ 2 * (1 - x₃)) + (x₂ - x₁) * (x₂ ^ 2 * (1 - x₂)) +
                (x₃ - x₂) * (x₁ ^ 2 * (1 - x₁))) * (1 - x₂) ^ 2 -
              (x₂ * (1 - x₂) - h * (1 - x₂)) * x₂ ^ 2 * (1 - x₂) ^ 2 -
              (h * (1 - x₂)) ^ 2 * ((1 - x₂) - h * (1 - x₂))) := by ring
      _ = 2 * x₁ * (x₃ - x₂) * (2 * x₁ * (1 - x₂) - 2 * x₁ * (x₃ - x₂)) *
            (2 * x₁ * (x₃ - x₂) * ((1 - x₂) ^ 2 - x₁ ^ 2) +
              2 * x₁ ^ 2 * (1 - x₂) * (1 - x₁) + 4 * x₁ * x₂ * (1 - x₂) ^ 2) := by
        rw [hh_mul]
        ring
  have hN_nonneg : 0 ≤ N := by
    rcases le_or_gt x₁ (1 - x₂) with hx1_le | hx1_gt
    · rw [hN_def]
      have hsq : 0 ≤ (1 - x₂) ^ 2 - x₁ ^ 2 := by
        have : (1 - x₂) ^ 2 - x₁ ^ 2 = (1 - x₂ - x₁) * (1 - x₂ + x₁) := by ring
        rw [this]
        exact mul_nonneg (by linarith) (by linarith)
      have h1x2 : 0 ≤ 1 - x₂ := by linarith
      have h1x1 : 0 ≤ 1 - x₁ := by linarith
      positivity
    · have hx2_gt_half : 1 / 2 < x₂ := by linarith
      have h2x2_pos : 0 < 2 * x₂ - 1 := by linarith
      have hs_mul_le : s * (2 * x₂ - 1) ≤ 6 * x₂ ^ 2 * (1 - x₂) ^ 2 := by linarith
      have hsq_neg : (1 - x₂) ^ 2 - x₁ ^ 2 ≤ 0 := by
        have : 0 ≤ 1 - x₂ := by linarith
        nlinarith
      have hM0_neg : threeGapM0 x₁ x₂ < 0 := threeGapM0_neg hx1_pos hx2_gt_half hx2_lt1
      have hN_scaled_ge :
          2 * (x₂ - x₁) * (x₂ - 1) * threeGapM0 x₁ x₂ ≤ (2 * x₂ - 1) * N := by
        have hid :
            2 * (x₂ - x₁) * (x₂ - 1) * threeGapM0 x₁ x₂ =
              (6 * x₂ ^ 2 * (1 - x₂) ^ 2) * ((1 - x₂) ^ 2 - x₁ ^ 2) +
                (2 * x₂ - 1) *
                  (2 * x₁ ^ 2 * (1 - x₂) * (1 - x₁) + 4 * x₁ * x₂ * (1 - x₂) ^ 2) := by
          dsimp [threeGapM0]
          ring
        rw [hid, hN_def]
        nlinarith
      have hprod_nn : 0 ≤ 2 * (x₂ - x₁) * (x₂ - 1) * threeGapM0 x₁ x₂ := by
        have hfac1 : 0 ≤ 2 * (x₂ - x₁) := by linarith
        have hfac2 : 0 ≤ (x₂ - 1) * threeGapM0 x₁ x₂ :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) hM0_neg.le
        calc
          0 ≤ (2 * (x₂ - x₁)) * ((x₂ - 1) * threeGapM0 x₁ x₂) := mul_nonneg hfac1 hfac2
          _ = 2 * (x₂ - x₁) * (x₂ - 1) * threeGapM0 x₁ x₂ := by ring
      nlinarith
  have hdiff_nn :
      0 ≤ (x₁ * psi x₃ + (x₂ - x₁) * psi x₂ + (x₃ - x₂) * psi x₁) - cBeta β x₂ := by
    rw [hdiff]
    have hfac : 0 ≤ 2 * x₁ * (1 - x₂) - s := by linarith
    exact div_nonneg (mul_nonneg (mul_nonneg hs_pos.le hfac) hN_nonneg) (by positivity)
  linarith

private def threeGapW (x₁ x₂ u : ℝ) : ℝ :=
  -(x₁ + x₂) * u ^ 2 + 2 * u * x₁ * x₂ * (1 - 3 * x₂) +
    4 * x₁ ^ 2 * x₂ ^ 2 * (x₁ + x₂ - 1)

private lemma threeGap_twoGapF_le {x₁ x₂ x₃ β s : ℝ}
    (hx1_pos : 0 < x₁) (hx12 : x₁ < x₂) (hx23 : x₂ < x₃) (hx3_lt1 : x₃ < 1)
    (hs_def : s = β - x₂ ^ 2) (hs_eq : s = 2 * x₁ * (x₃ - x₂))
    (hT_lt : s * (1 - 2 * x₂) + 6 * x₂ ^ 2 * (1 - x₂) ^ 2 < 0) :
    twoGapF β x₂ ≤ x₁ * psi x₃ + (x₂ - x₁) * psi x₂ + (x₃ - x₂) * psi x₁ := by
  have hx2_pos : 0 < x₂ := hx1_pos.trans hx12
  have hx2_lt1 : x₂ < 1 := hx23.trans hx3_lt1
  have hs_pos : 0 < s := by
    rw [hs_eq]
    have : 0 < x₃ - x₂ := by linarith
    positivity
  have hs_lt_upper : s < 2 * x₁ * (1 - x₂) := by
    rw [hs_eq]
    nlinarith
  have hdiff :
      (x₁ * psi x₃ + (x₂ - x₁) * psi x₂ + (x₃ - x₂) * psi x₁) - twoGapF β x₂ =
        s * (x₂ - x₁) * threeGapW x₁ x₂ s / (8 * x₁ ^ 2 * x₂ ^ 2) := by
    rw [twoGapF_apply]
    have hβ_s : β = x₂ ^ 2 + s := by linarith
    have hx2_ne : x₂ ≠ 0 := hx2_pos.ne'
    have hden_ne : 8 * x₁ ^ 2 * x₂ ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hden_ne, hβ_s, hs_eq, psi_apply, psi_apply, psi_apply, psi_apply]
    dsimp [threeGapW]
    set q : ℝ := (x₂ ^ 2 + 2 * x₁ * (x₃ - x₂) + x₂ ^ 2) / (2 * x₂) with hq_def
    have hq_mul : q * x₂ = x₂ ^ 2 + x₁ * (x₃ - x₂) := by
      rw [hq_def]
      field_simp [hx2_ne]
      ring
    have hq1_mul :
        ((x₂ ^ 2 + 2 * x₁ * (x₃ - x₂) - x₂ ^ 2) / (2 * x₂)) * x₂ = x₁ * (x₃ - x₂) := by
      field_simp [hx2_ne]
      ring
    calc
      ((x₁ * (x₃ ^ 2 * (1 - x₃)) + (x₂ - x₁) * (x₂ ^ 2 * (1 - x₂)) +
          (x₃ - x₂) * (x₁ ^ 2 * (1 - x₁))) -
        (((x₂ ^ 2 + 2 * x₁ * (x₃ - x₂) - x₂ ^ 2) / (2 * x₂)) * (x₂ ^ 2 * (1 - x₂)) +
          x₂ * (q ^ 2 * (1 - q)))) * (8 * x₁ ^ 2 * x₂ ^ 2)
        = 8 * x₁ ^ 2 *
            ((x₁ * (x₃ ^ 2 * (1 - x₃)) + (x₂ - x₁) * (x₂ ^ 2 * (1 - x₂)) +
                (x₃ - x₂) * (x₁ ^ 2 * (1 - x₁))) * x₂ ^ 2 -
              (((x₂ ^ 2 + 2 * x₁ * (x₃ - x₂) - x₂ ^ 2) / (2 * x₂)) * x₂) *
                (x₂ ^ 3 * (1 - x₂)) -
              (q * x₂) ^ 2 * (x₂ - q * x₂)) := by ring
      _ = 2 * x₁ * (x₃ - x₂) * (x₂ - x₁) *
            (-(x₁ + x₂) * (2 * x₁ * (x₃ - x₂)) ^ 2 +
              2 * (2 * x₁ * (x₃ - x₂)) * x₁ * x₂ * (1 - 3 * x₂) +
              4 * x₁ ^ 2 * x₂ ^ 2 * (x₁ + x₂ - 1)) := by
        rw [hq_mul, hq1_mul]
        ring
  have hx2_gt_half : 1 / 2 < x₂ := by
    by_contra! hle
    have h1 : 0 ≤ 1 - 2 * x₂ := by linarith
    have h2 : 0 ≤ 6 * x₂ ^ 2 * (1 - x₂) ^ 2 := by positivity
    nlinarith
  have h2x2_pos : 0 < 2 * x₂ - 1 := by linarith
  have h2x2_ne : 2 * x₂ - 1 ≠ 0 := h2x2_pos.ne'
  set s₁ : ℝ := 6 * x₂ ^ 2 * (1 - x₂) ^ 2 / (2 * x₂ - 1) with hs1_def
  set s₂ : ℝ := 2 * x₁ * (1 - x₂) with hs2_def
  have hs1_mul : s₁ * (2 * x₂ - 1) = 6 * x₂ ^ 2 * (1 - x₂) ^ 2 :=
    div_mul_cancel₀ _ h2x2_ne
  have hs1_le_s : s₁ ≤ s := by
    rw [hs1_def, div_le_iff₀ h2x2_pos]
    linarith
  have hs_le_s2 : s ≤ s₂ := hs_lt_upper.le
  set P : ℝ := x₁ * (2 * x₂ - 1) - 3 * x₂ ^ 2 * (1 - x₂) with hP_def
  have hP_nonneg : 0 ≤ P := by
    have hs12 : s₁ * (2 * x₂ - 1) ≤ s₂ * (2 * x₂ - 1) :=
      mul_le_mul_of_nonneg_right (hs1_le_s.trans hs_le_s2) h2x2_pos.le
    rw [hs1_mul, hs2_def] at hs12
    have h1x2_pos : 0 < 1 - x₂ := by linarith
    rw [hP_def]
    nlinarith
  have hM0_neg : threeGapM0 x₁ x₂ < 0 := threeGapM0_neg hx1_pos hx2_gt_half hx2_lt1
  have hWs1_nn : 0 ≤ threeGapW x₁ x₂ s₁ := by
    have hW_scaled :
        threeGapW x₁ x₂ s₁ * (2 * x₂ - 1) ^ 2 = -4 * x₂ ^ 2 * P * threeGapM0 x₁ x₂ := by
      dsimp [threeGapW, threeGapM0]
      rw [hP_def]
      calc
        (-(x₁ + x₂) * s₁ ^ 2 + 2 * s₁ * x₁ * x₂ * (1 - 3 * x₂) +
            4 * x₁ ^ 2 * x₂ ^ 2 * (x₁ + x₂ - 1)) * (2 * x₂ - 1) ^ 2
          = -(x₁ + x₂) * (s₁ * (2 * x₂ - 1)) ^ 2 +
              2 * (s₁ * (2 * x₂ - 1)) * x₁ * x₂ * (1 - 3 * x₂) * (2 * x₂ - 1) +
              4 * x₁ ^ 2 * x₂ ^ 2 * (x₁ + x₂ - 1) * (2 * x₂ - 1) ^ 2 := by ring
        _ = -4 * x₂ ^ 2 * (x₁ * (2 * x₂ - 1) - 3 * x₂ ^ 2 * (1 - x₂)) *
              (-(2 * x₂ - 1) * x₁ ^ 2 -
                x₁ * (1 - x₂) * (3 * (x₂ - 1 / 3) ^ 2 + 2 / 3) -
                3 * x₂ * (1 - x₂) ^ 3) := by
          rw [hs1_mul]
          ring
    have hrhs_nn : 0 ≤ -4 * x₂ ^ 2 * P * threeGapM0 x₁ x₂ := by
      have hpm : P * threeGapM0 x₁ x₂ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hP_nonneg hM0_neg.le
      have hx2_sq : 0 ≤ 4 * x₂ ^ 2 := by positivity
      nlinarith
    have hsq_pos : 0 < (2 * x₂ - 1) ^ 2 := by positivity
    nlinarith
  have hWs2_nn : 0 ≤ threeGapW x₁ x₂ s₂ := by
    have hW_s2 : threeGapW x₁ x₂ s₂ = 4 * x₁ ^ 2 * P := by
      dsimp [threeGapW]
      rw [hs2_def, hP_def]
      ring
    rw [hW_s2]
    positivity
  have hWs_nn : 0 ≤ threeGapW x₁ x₂ s := by
    rcases eq_or_lt_of_le (hs1_le_s.trans hs_le_s2) with heq | hlt
    · have hs_eq_s1 : s = s₁ := le_antisymm (heq ▸ hs_le_s2) hs1_le_s
      exact hs_eq_s1 ▸ hWs1_nn
    · set θ : ℝ := (s - s₁) / (s₂ - s₁) with hθ_def
      have hden_pos : 0 < s₂ - s₁ := by linarith
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden_pos.le
      have hθ1 : 0 ≤ 1 - θ := by
        have : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
        linarith
      have hs_comb : s = (1 - θ) * s₁ + θ * s₂ := by
        have : θ * (s₂ - s₁) = s - s₁ := div_mul_cancel₀ _ hden_pos.ne'
        linarith
      have hconc : threeGapW x₁ x₂ ((1 - θ) * s₁ + θ * s₂) =
          (1 - θ) * threeGapW x₁ x₂ s₁ + θ * threeGapW x₁ x₂ s₂ +
            (x₁ + x₂) * θ * (1 - θ) * (s₂ - s₁) ^ 2 := by
        dsimp [threeGapW]
        ring
      rw [hs_comb, hconc]
      have hsum_nn : 0 ≤ x₁ + x₂ := by linarith
      positivity
  have hdiff_nn :
      0 ≤ (x₁ * psi x₃ + (x₂ - x₁) * psi x₂ + (x₃ - x₂) * psi x₁) - twoGapF β x₂ := by
    rw [hdiff]
    have hx21 : 0 ≤ x₂ - x₁ := by linarith
    exact div_nonneg (mul_nonneg (mul_nonneg hs_pos.le hx21) hWs_nn) (by positivity)
  linarith

/-- Lower bound $M(\beta_3(\mathbf{x})) \le F_3(\mathbf{x})$ for strict three-gap staircase
patterns with $x_3 < 1$. -/
theorem mBeta_le_staircaseF_three_of_lt_one {x : Fin 4 → ℝ}
    (hx : IsStrictStaircase 3 x) (hx3 : x (Fin.last 3) < 1) :
    mBeta (staircaseBeta 3 x) ≤ staircaseF 3 x := by
  rw [isStrictStaircase_iff] at hx
  obtain ⟨hx0, hstrict, _⟩ := hx
  have hx1_pos : 0 < x 1 := hx0 ▸ hstrict (by decide : (0 : Fin 4) < 1)
  have hx12 : x 1 < x 2 := hstrict (by decide : (1 : Fin 4) < 2)
  have hx23 : x 2 < x 3 := hstrict (by decide : (2 : Fin 4) < 3)
  have hx3_lt1 : x 3 < 1 := hx3
  have hx2_lt1 : x 2 < 1 := hx23.trans hx3_lt1
  set β : ℝ := staircaseBeta 3 x
  set s : ℝ := β - x 2 ^ 2 with hs_def
  have hbeta : β = x 2 ^ 2 + 2 * x 1 * (x 3 - x 2) := by
    rw [show β = staircaseBeta 3 x from rfl, staircaseBeta_three, hx0]
    ring
  have hs_eq : s = 2 * x 1 * (x 3 - x 2) := by linarith
  have hs_pos : 0 < s := by
    rw [hs_eq]
    have : 0 < x 3 - x 2 := by linarith
    positivity
  have hβ0 : 0 < β := by
    have : 0 < x 2 ^ 2 := by
      have : 0 < x 2 := hx1_pos.trans hx12
      positivity
    linarith
  have h1β_gt : (1 - x 2) ^ 2 < 1 - β := by
    have hs_lt : s < 2 * x 2 * (1 - x 2) := by
      rw [hs_eq]
      nlinarith
    linarith [show 1 - β - (1 - x 2) ^ 2 = 2 * x 2 * (1 - x 2) - s by rw [hs_def]; ring]
  have hβ1 : β < 1 := by
    have : 0 < (1 - x 2) ^ 2 := by
      have : 0 < 1 - x 2 := by linarith
      positivity
    linarith
  have hx2_Ioo : x 2 ∈ Set.Ioo (1 - √(1 - β)) (√β) := by
    refine ⟨?_, Real.lt_sqrt_of_sq_lt (by linarith)⟩
    linarith [Real.lt_sqrt_of_sq_lt h1β_gt]
  have hx2_jBeta : x 2 ∈ jBeta β := by
    rw [jBeta_def]
    exact Set.Ioo_subset_Icc_self hx2_Ioo
  have hF_expand :
      staircaseF 3 x = x 1 * psi (x 3) + (x 2 - x 1) * psi (x 2) + (x 3 - x 2) * psi (x 1) := by
    rw [staircaseF_three, hx0, sub_zero]
  rw [hF_expand]
  rcases le_or_gt 0 (s * (1 - 2 * x 2) + 6 * x 2 ^ 2 * (1 - x 2) ^ 2) with hT_ge | hT_lt
  · exact (mBeta_le_of_mem_jBeta ⟨hβ0.le, hβ1.le⟩ hx2_jBeta).trans
      (threeGap_cBeta_le hx1_pos hx12 hx23 hx3_lt1 hs_def hs_eq hT_ge)
  · exact (mBeta_le_twoGapF hβ0 hβ1 hx2_Ioo).trans
      (threeGap_twoGapF_le hx1_pos hx12 hx23 hx3_lt1 hs_def hs_eq hT_lt)

/-! ### 5. Boundary Cases ($x_r = 1$) and Combined $r \le 3$ Theorem -/

/-- Lower bound $M(\beta_r(\mathbf{x})) \le F_r(\mathbf{x})$ for strict staircase patterns of
length $r \le 3$ satisfying $x_r = 1$. -/
theorem mBeta_le_staircaseF_of_le_three_eq_one {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hr : r ≤ 3) (hx : IsStrictStaircase r x) (hxr : x (Fin.last r) = 1) :
    mBeta (staircaseBeta r x) ≤ staircaseF r x := by
  rw [isStrictStaircase_iff] at hx
  obtain ⟨hx0, hstrict, _⟩ := hx
  interval_cases r
  · change x 0 = 1 at hxr
    linarith
  · change x 1 = 1 at hxr
    rw [staircaseBeta_one, staircaseF_one, hx0, hxr, psi_apply]
    norm_num [mBeta_one]
  · change x 2 = 1 at hxr
    have hx1_pos : 0 < x 1 := hx0 ▸ hstrict (by decide : (0 : Fin 3) < 1)
    have hx1_lt1 : x 1 < 1 := hxr ▸ hstrict (by decide : (1 : Fin 3) < 2)
    set β : ℝ := staircaseBeta 2 x
    have hbeta : β = 2 * x 1 - x 1 ^ 2 := by
      rw [show β = staircaseBeta 2 x from rfl, staircaseBeta_two, hx0, hxr]
      ring
    have h1β : 1 - β = (1 - x 1) ^ 2 := by
      rw [hbeta]
      ring
    have hβ_mem : β ∈ Set.Icc 0 1 := by
      refine ⟨by nlinarith, ?_⟩
      have : 0 ≤ (1 - x 1) ^ 2 := sq_nonneg _
      linarith
    have hsqrt : √(1 - β) = 1 - x 1 := by
      rw [h1β, Real.sqrt_sq (by linarith)]
    have hF : staircaseF 2 x = quasiStarProfile β := by
      rw [staircaseF_two, hx0, hxr, psi_apply, psi_apply, quasiStarProfile_apply, hsqrt, h1β]
      ring
    rw [hF]
    exact mBeta_le_quasiStarProfile hβ_mem
  · change x 3 = 1 at hxr
    set h : ℝ := x 1
    set z : ℝ := x 2
    have hh_pos : 0 < h := hx0 ▸ hstrict (by decide : (0 : Fin 4) < 1)
    have hhz : h < z := hstrict (by decide : (1 : Fin 4) < 2)
    have hz_lt1 : z < 1 := hxr ▸ hstrict (by decide : (2 : Fin 4) < 3)
    have hz_ne1 : z ≠ 1 := hz_lt1.ne
    set β : ℝ := staircaseBeta 3 x
    have hbeta : β = z ^ 2 + 2 * h * (1 - z) := by
      rw [show β = staircaseBeta 3 x from rfl, staircaseBeta_three, hx0, hxr]
      ring
    have h1β_ge : (1 - z) ^ 2 ≤ 1 - β := by
      have : 1 - β - (1 - z) ^ 2 = 2 * (z - h) * (1 - z) := by
        rw [hbeta]
        ring
      have hnn : 0 ≤ 2 * (z - h) * (1 - z) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hβ_mem : β ∈ Set.Icc 0 1 := by
      refine ⟨?_, ?_⟩
      · rw [hbeta]
        have : 0 ≤ 1 - z := by linarith
        positivity
      · have : 0 ≤ (1 - z) ^ 2 := sq_nonneg _
        linarith
    have hz_mem : z ∈ jBeta β := by
      rw [mem_jBeta_iff]
      refine ⟨?_, Real.le_sqrt_of_sq_le ?_⟩
      · linarith [Real.le_sqrt_of_sq_le h1β_ge]
      · rw [hbeta]
        have : 0 ≤ 2 * h * (1 - z) := mul_nonneg (by linarith) (by linarith)
        linarith
    have hh_eq : hBeta β z = h := by
      have h21z_ne : 2 * (1 - z) ≠ 0 := by linarith
      rw [hBeta_of_ne_one hz_ne1, div_eq_iff h21z_ne, hbeta]
      ring
    have hF : staircaseF 3 x = cBeta β z := by
      rw [staircaseF_three, hx0, hxr, cBeta_of_ne_one hz_ne1, hh_eq,
        psi_apply, psi_apply, psi_apply]
      change (h - 0) * (1 ^ 2 * (1 - 1)) + (z - h) * (z ^ 2 * (1 - z)) +
          (1 - z) * (h ^ 2 * (1 - h)) =
        (z - h) * z ^ 2 * (1 - z) + (1 - z) * h ^ 2 * (1 - h)
      ring
    rw [hF]
    exact mBeta_le_of_mem_jBeta hβ_mem hz_mem

/-- Combined lower bound $M(\beta_r(\mathbf{x})) \le F_r(\mathbf{x})$ for all strict closed
staircase patterns of length $r \le 3$. -/
theorem mBeta_le_staircaseF_of_le_three {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hr : r ≤ 3) (hx : IsStrictStaircase r x) :
    mBeta (staircaseBeta r x) ≤ staircaseF r x := by
  have hxr_le : x (Fin.last r) ≤ 1 := (isStrictStaircase_iff.mp hx).2.2
  rcases eq_or_lt_of_le hxr_le with hxr_eq | hxr_lt
  · exact mBeta_le_staircaseF_of_le_three_eq_one hr hx hxr_eq
  · rcases le_or_gt r 2 with hr2 | hr3
    · exact mBeta_le_staircaseF_of_le_two hr2 hx hxr_lt
    · obtain rfl : r = 3 := by omega
      exact mBeta_le_staircaseF_three_of_lt_one hx hxr_lt

end Papers.arxiv_2606_23351

end
