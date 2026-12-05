module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Xiaoqian Gong, Alexander Keimer,
   "Analysis of the long-term behavior of the "Bando--follow-the-leader'' car-following model",
   arXiv:2603.00300, https://arxiv.org/abs/2603.00300. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00300.Model
public import Papers.arxiv_2603_00300.WellPosedness
public import Papers.arxiv_2603_00300.Equilibrium
public import Papers.arxiv_2603_00300.PhasePlane

import Papers.arxiv_2603_00300.FiniteHorizon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples to Section 3.1 and Section 4.1 Statements

This module formalizes concrete counterexamples on genuine `OptimalVelocityFn` carriers for the
three Section 3.1 / Section 4.1 statements whose literal wording required sharp Case-1 repairs
during formalization of `arXiv:2603.00300v1` (`ex_article.tex`). A joint non-vacuity witness for
the intended-domain convergence theorems is provided separately in `JointWitness.lean`.

1. `twoVehicle_hMax_counterexample`: refutes the literal global upper bound $h(t) \le h_{\max}$
   of Theorem 3.5 (`theorem: h_max`, `ex_article.tex:455-465`) when $h_0 < V^{-1}(\bar{v}_{\max})$.
   For the $C^1$ optimal velocity function `piecewiseQuadOV 4 1` ($V(h) = 4h$ on $[0, 1]$ and
   $V(h) = 8 - 4/h$ on $[1, \infty)$) with $\alpha = 8$, $\beta = 10^{-4}$, $l = 1$,
   $v_\ell \equiv 4$, $h_0 = 1/2$, and $v_0 = 1/2$, we have $h_{\max} = 1$, yet any global
   solution exceeds $1$ on $[0, \pi/4]$, whereas `twoVehicle_headway_le_hMax` establishes the
   sharp bound $\max\{h_{\max}, \overline{h}(V^{-1}(\bar{v}_{\max}))\}$.
2. `bandoFtL_hMin_counterexample`: refutes the literal global lower bounds $h(t) \ge h_{\min}$
   (Corollary 3.4, `coro:cor1`) and $h_i(t) \ge h_{i,\min}$ (Corollary 3.7,
   `cor_well_posed_N_cars`) when $h_0 > V^{-1}(v_{\min})$. For the $C^1$ optimal velocity function
   `piecewiseQuadOV 2 5` ($V(h) = 2h$ on $[0, 5]$ and $V(h) = 20 - 50/h$ on $[5, \infty)$) with
   $\alpha = 6$, $\beta = 10^{-8}$, $l = 1$, $v_\ell \equiv 2$, $N = 2$,
   $(h_{1,0}, h_{2,0}) = (9/2, 1)$, and $(v_{1,0}, v_{2,0}) = (18, 2)$, we have
   $h_{2,\min} = h_{\min} = 1$, yet $h_1(t)$ drops strictly below $1$ on $[0, \pi]$, whereas
   `twoVehicle_headway_ge_hMin` and `bandoFtL_headway_ge_inductiveMinHeadway` establish the sharp
   global bounds.
3. `boundaryA_invariance_counterexample`: refutes open invariance in Lemma 4.4 (`lem:AD`,
   Eq. 4.16) under the weak inequality $\beta \ge \max_{[h_{\min}, h_{\max}]} V'(h) h^2$ of
   Assumption 5 (`assump_1`). For `piecewiseQuadOV 4 1` with
   $(\alpha, \beta, l, v^*, x_{\ell,0}, x_0, v_0) = (1, 4, 1, 7, 3, 0, 6)$, the boundary segment
   $\{v = V(h) < v^*\}$ is forward invariant, whereas `twoVehicle_enters_and_stays_in_closure_AD`
   establishes the sharp invariant set $\overline{A} \cup \overline{D}$.

## Source correspondence

* `ex_article.tex`, `theorem: h_min`, `coro:cor1`, `theorem: h_max`, `assum_N_cars_initial`,
  `cor_well_posed_N_cars` (Section 3.1).
* `ex_article.tex`, `lem:AD` (Lemma 4.4, Eq. 4.16) (Section 4.1).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2603_00300

/-! ### Private calculus, ODE gluing, and piecewise $C^1$ optimal velocity helper -/

private lemma gronwall_exp_le {f f' : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Icc a b, f' s ≤ K * f s) :
    f b ≤ f a * Real.exp (K * (b - a)) := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (-K * (s - a))
  have hg_deriv : ∀ s ∈ Icc a b,
      HasDerivAt g ((f' s - K * f s) * Real.exp (-K * (s - a))) s := by
    intro s hs
    have h1 : HasDerivAt (fun u ↦ -K * (u - a)) (-K) s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul (-K)
    have h2 : HasDerivAt (fun u ↦ Real.exp (-K * (u - a)))
        (Real.exp (-K * (s - a)) * -K) s := by
      convert (Real.hasDerivAt_exp (-K * (s - a))).comp s h1 using 1
      ext u; rfl
    convert (hf s hs).mul h2 using 1
    ring
  have hg_anti : AntitoneOn g (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_mem := interior_subset hs
    rw [(hg_deriv s hs_mem).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle s hs_mem)) (Real.exp_nonneg _)
  have hgb : g b ≤ g a := hg_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [g] at hgb
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hgb
  have hmul := mul_le_mul_of_nonneg_right hgb (Real.exp_nonneg (K * (b - a)))
  calc f b = f b * (Real.exp (-K * (b - a)) * Real.exp (K * (b - a))) := by
        rw [← Real.exp_add]
        have : -K * (b - a) + K * (b - a) = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
    _ = f b * Real.exp (-K * (b - a)) * Real.exp (K * (b - a)) := by ring
    _ ≤ f a * Real.exp (K * (b - a)) := hmul

private lemma exp_four_le_hundred : Real.exp 4 ≤ 100 := by
  have h1 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5) := by
    have := Real.add_one_le_exp (-1 / 5 : ℝ)
    linarith
  have h20 : ((4 / 5 : ℝ)) ^ 20 ≤ (Real.exp (-1 / 5)) ^ 20 :=
    pow_le_pow_left₀ (by norm_num) h1 20
  have hexp_neg : (Real.exp (-1 / 5)) ^ 20 = Real.exp (-4) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hexp_neg] at h20
  have hprod : Real.exp 4 * Real.exp (-4) = 1 := by
    rw [← Real.exp_add, show (4 : ℝ) + -4 = 0 by ring, Real.exp_zero]
  have h_inv_le : (1 / 100 : ℝ) ≤ Real.exp (-4) :=
    le_trans (by norm_num : (1 / 100 : ℝ) ≤ (4 / 5 : ℝ) ^ 20) h20
  nlinarith [Real.exp_pos (4 : ℝ)]

private noncomputable def piecewiseQuadOV (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    OptimalVelocityFn where
  toFun := fun h ↦ if h ≤ c then a * h else 2 * a * c - a * c ^ 2 / h
  derivFun := fun h ↦ if h ≤ c then a else a * c ^ 2 / h ^ 2
  vMax := 2 * a * c
  lipBound := a
  vMax_pos := by positivity
  lipBound_pos := ha
  hasDerivAt_of_nonneg {h} _ := by
    rcases lt_trichotomy h c with hlt | rfl | hgt
    · have hev : (fun x : ℝ ↦ if x ≤ c then a * x else 2 * a * c - a * c ^ 2 / x) =ᶠ[𝓝 h]
          fun x ↦ a * x :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦
          ite_eq_left_iff.mpr fun hnot ↦ absurd hx.le hnot
      have hd : HasDerivAt (fun x : ℝ ↦ a * x) a h := by
        simpa using (hasDerivAt_id h).const_mul a
      simpa [hlt.le] using hd.congr_of_eventuallyEq hev
    · simp only [le_rfl, ↓reduceIte]
      have hd_left : HasDerivWithinAt
          (fun x : ℝ ↦ if x ≤ h then a * x else 2 * a * h - a * h ^ 2 / x) a (Iic h) h := by
        have hd : HasDerivWithinAt (fun x : ℝ ↦ a * x) a (Iic h) h := by
          simpa using ((hasDerivAt_id h).const_mul a).hasDerivWithinAt
        exact hd.congr (fun x hx ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot) (by simp)
      have hd_right : HasDerivWithinAt
          (fun x : ℝ ↦ if x ≤ h then a * x else 2 * a * h - a * h ^ 2 / x) a (Ici h) h := by
        have hval : 2 * a * h - a * h ^ 2 / h = a * h := by
          field_simp [hc.ne']
          ring
        have hd : HasDerivWithinAt (fun x : ℝ ↦ 2 * a * h - a * h ^ 2 / x) a (Ici h) h := by
          have hinv : HasDerivAt (fun x : ℝ ↦ 2 * a * h - a * h ^ 2 / x)
              (a * h ^ 2 / h ^ 2) h := by
            simpa [div_eq_mul_inv] using
              ((hasDerivAt_inv hc.ne').const_mul (a * h ^ 2)).const_sub (2 * a * h)
          have hder : a * h ^ 2 / h ^ 2 = a := by field_simp [hc.ne']
          rw [hder] at hinv
          exact hinv.hasDerivWithinAt
        refine hd.congr (fun x hx ↦ ?_) (by simp [hval])
        rcases eq_or_lt_of_le hx with rfl | hgt1
        · simp [hval]
        · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt1)
      have hunion := hd_left.union hd_right
      rw [Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · have hev : (fun x : ℝ ↦ if x ≤ c then a * x else 2 * a * c - a * c ^ 2 / x) =ᶠ[𝓝 h]
          fun x ↦ 2 * a * c - a * c ^ 2 / x :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun x hx ↦
          ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hx)
      have hne : h ≠ 0 := (lt_trans hc hgt).ne'
      have hd : HasDerivAt (fun x : ℝ ↦ 2 * a * c - a * c ^ 2 / x) (a * c ^ 2 / h ^ 2) h := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_inv hne).const_mul (a * c ^ 2)).const_sub (2 * a * c)
      simpa [not_le.mpr hgt] using hd.congr_of_eventuallyEq hev
  continuousOn_deriv := by
    have heq : (fun h : ℝ ↦ if h ≤ c then a else a * c ^ 2 / h ^ 2) =
        fun h ↦ a * c ^ 2 / (max c h) ^ 2 := by
      ext h
      rcases le_or_gt h c with hle | hgt
      · simp [hle]
        have hc_ne : c ≠ 0 := hc.ne'
        field_simp
      · simp [not_le.mpr hgt, max_eq_right hgt.le]
    rw [heq]
    refine ContinuousOn.div continuousOn_const
      ((continuous_const.max continuous_id).pow 2 |>.continuousOn) ?_
    intro x _
    exact pow_ne_zero 2 (lt_of_lt_of_le hc (le_max_left c x)).ne'
  nonneg {h} hh := by
    split_ifs with hle
    · positivity
    · push Not at hle
      have hdiv : a * c ^ 2 / h ≤ a * c := by
        rw [div_le_iff₀ (lt_trans hc hle)]
        have hch : c ≤ h := hle.le
        have h1 : a * c * c ≤ a * c * h := mul_le_mul_of_nonneg_left hch (by positivity)
        linarith [show a * c ^ 2 = a * c * c by ring]
      have hpos : 0 ≤ a * c := by positivity
      linarith
  le_vMax {h} hh := by
    split_ifs with hle
    · nlinarith [ha, hle]
    · push Not at hle
      have hdiv : 0 ≤ a * c ^ 2 / h := by positivity
      linarith
  deriv_pos {h} hh := by
    split_ifs with hle
    · exact ha
    · push Not at hle
      have : 0 < h := lt_trans hc hle
      positivity
  deriv_le {h} hh := by
    split_ifs with hle
    · exact le_rfl
    · push Not at hle
      have hpos : 0 < h := lt_trans hc hle
      rw [div_le_iff₀ (sq_pos_of_pos hpos)]
      have hsq : c ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hc.le hle.le 2
      exact mul_le_mul_of_nonneg_left hsq ha.le
  exists_gt_of_lt_vMax {u} hu := by
    have hrem_pos : 0 < 2 * a * c - u := sub_pos.mpr hu
    set h : ℝ := max (c + 1) (a * c ^ 2 / (2 * a * c - u) + 1)
    have hc_lt : c < h := lt_of_lt_of_le (lt_add_one c) (le_max_left _ _)
    refine ⟨h, (lt_trans hc hc_lt).le, ?_⟩
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hc_lt)]
    have hlt : a * c ^ 2 / (2 * a * c - u) < h :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hdiv : a * c ^ 2 / h < 2 * a * c - u := by
      rw [div_lt_iff₀ (lt_trans hc hc_lt)]
      have := (div_lt_iff₀ hrem_pos).mp hlt
      nlinarith [lt_trans hc hc_lt]
    linarith

private lemma quadMaxHeadway_le_of {α β vBarMax h₀ d : ℝ} (hα : 0 < α)
    (hlin : headwayQuadCoeffMax α β vBarMax h₀ ≤ 2 * α * d)
    (hquad : -α * d ^ 2 + headwayQuadCoeffMax α β vBarMax h₀ * d + β ≤ 0) :
    quadMaxHeadway α β vBarMax h₀ ≤ d := by
  rw [quadMaxHeadway_def]
  set B₀ := headwayQuadCoeffMax α β vBarMax h₀
  rw [div_le_iff₀ (by positivity)]
  have hsq : Real.sqrt (B₀ ^ 2 + 4 * α * β) ≤ 2 * α * d - B₀ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have h1 : B₀ ^ 2 + 4 * α * β ≤ (2 * α * d - B₀) ^ 2 ↔
        4 * α * (-α * d ^ 2 + B₀ * d + β) ≤ 0 := by
      constructor <;> intro h <;> linarith
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad
  linarith

/-! ### Counterexample 1: Two-vehicle maximum headway (Theorem 3.5 / `theorem: h_max`) -/

/-- Counterexample refuting the literal global upper bound $h(t) \le h_{\max}$ of Theorem 3.5
(`theorem: h_max`, `ex_article.tex:455-465`) when $h_0 < V^{-1}(\bar{v}_{\max})$: for the
$C^1$ optimal velocity function `piecewiseQuadOV 4 1` ($V(h) = 4h$ on $[0, 1]$ and
$V(h) = 8 - 4/h$ on $[1, \infty)$) with $(\alpha, \beta, l, v_{\min}, \bar{v}_{\max},
x_{\ell,0}, x_0, v_0) = (8, 10^{-4}, 1, 4, 4, 3/2, 0, 1/2)$ and $v_\ell \equiv 4$, every
hypothesis of Theorem 3.5 holds and $h_{\max} = 1$, yet every global two-vehicle solution
exceeds $h_{\max}$ on $[0, \pi/4]$, whereas `twoVehicle_headway_le_hMax` establishes the sharp
bound $\max\{h_{\max}, \overline{h}(V^{-1}(\bar{v}_{\max}))\}$. -/
theorem twoVehicle_hMax_counterexample :
    ∃ (V : OptimalVelocityFn) (α β l vMin vBarMax xLead₀ x₀ v₀ : ℝ)
      (vLead xLead x v : ℝ → ℝ),
      0 < α ∧ 0 < β ∧ 0 < l ∧ V 0 < vMin ∧ vMin ≤ vBarMax ∧ vBarMax < V.vMax ∧
      ContinuousOn vLead (Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc vMin vBarMax) ∧
      v₀ ∈ Ioc 0 V.vMax ∧ 0 < xLead₀ - x₀ - l ∧ xLead₀ - x₀ - l < V.invVel vBarMax ∧
      IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v ∧
      hMax α β vBarMax (xLead₀ - x₀ - l) (V.invVel vBarMax) = 1 ∧
      ∃ t : ℝ, 0 ≤ t ∧
        hMax α β vBarMax (xLead₀ - x₀ - l) (V.invVel vBarMax) < headway l xLead x t := by
  let V := piecewiseQuadOV 4 1 (by norm_num) (by norm_num)
  have hV0 : V 0 = 0 := by
    change (if (0 : ℝ) ≤ 1 then 4 * 0 else _) = 0
    norm_num
  have hV1 : V 1 = 4 := by
    change (if (1 : ℝ) ≤ 1 then 4 * 1 else _) = 4
    norm_num
  have hvMax : V.vMax = 8 := by
    change 2 * (4 : ℝ) * 1 = 8
    norm_num
  have hinv4 : V.invVel 4 = 1 := by
    have h := V.invVel_apply zero_le_one (by rw [hV1, hvMax]; norm_num)
    rwa [hV1] at h
  let α : ℝ := 8
  let β : ℝ := 1 / 10000
  let vLead : ℝ → ℝ := fun _ ↦ 4
  obtain ⟨xLead, x, v, hsol⟩ := exists_global_twoVehicleSol (α := α) (β := β) (l := 1) (V := V)
    (vLead := vLead) (xLead₀ := 3 / 2) (x₀ := 0) (v₀ := 1 / 2)
    (by norm_num) (by norm_num) continuousOn_const
    (fun _ _ ↦ ⟨by norm_num, by rw [hvMax]; norm_num⟩) (by norm_num) (by norm_num)
  have hqmax_le : quadMaxHeadway α β 4 (1 / 2) ≤ 1 := by
    refine quadMaxHeadway_le_of (by norm_num) ?_ ?_
    · rw [headwayQuadCoeffMax_def]; dsimp [α, β]; norm_num
    · rw [headwayQuadCoeffMax_def]; dsimp [α, β]; norm_num
  have hMax_eq : hMax α β 4 ((3 / 2 : ℝ) - 0 - 1) (V.invVel 4) = 1 := by
    rw [hinv4]
    have h0 : (3 / 2 : ℝ) - 0 - 1 = 1 / 2 := by norm_num
    rw [h0, hMax_def]
    have hmax1 : max (1 / 2 : ℝ) 1 = 1 := by norm_num
    rw [hmax1]
    exact max_eq_right hqmax_le
  refine ⟨V, α, β, 1, 4, 4, 3 / 2, 0, 1 / 2, vLead, xLead, x, v,
    by norm_num, by norm_num, by norm_num, by rw [hV0]; norm_num, le_rfl,
    by rw [hvMax]; norm_num, continuousOn_const, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    ⟨by norm_num, by rw [hvMax]; norm_num⟩, by norm_num, by rw [hinv4]; norm_num,
    hsol, hMax_eq, ?_⟩
  by_contra h_all
  push Not at h_all
  rw [hMax_eq] at h_all
  let h : ℝ → ℝ := headway 1 xLead x
  have hh_le_one : ∀ t : ℝ, 0 ≤ t → h t ≤ 1 := fun t ht ↦ h_all t ht
  have hv_cont : ContinuousOn v (Ici 0) :=
    fun t ht ↦ (hsol.hasDerivAt_v ht).continuousAt.continuousWithinAt
  have hv_le4 : ∀ t : ℝ, 0 ≤ t → v t ≤ 4 := by
    refine barrier_le_of_hasDerivAt_nonpos
      (f' := fun s ↦ bandoAcc α β V (xLead s - x s - 1) (v s) 4)
      hv_cont (by rw [hsol.v_zero]; norm_num) ?_
    intro s hs hgt
    have hs0 : 0 ≤ s := hs.le
    refine ⟨hsol.hasDerivAt_v hs0, ?_⟩
    simp only [bandoAcc_apply]
    have hV_le : V (h s) ≤ 4 := by
      rw [← hV1]
      exact V.monotoneOn (hsol.headway_pos hs0).le zero_le_one (hh_le_one s hs0)
    have hh_sq_pos : 0 < (xLead s - x s - 1) ^ 2 := by
      exact sq_pos_of_pos (hsol.headway_pos hs0)
    have h1 : α * (V (xLead s - x s - 1) - v s) ≤ 0 := by
      dsimp [h] at hV_le
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num [α]) (by linarith)
    have h2 : β * ((4 - v s) / (xLead s - x s - 1) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num [β])
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hh_sq_pos.le)
    linarith
  have hh_ge_half : ∀ t : ℝ, 0 ≤ t → 1 / 2 ≤ h t := by
    have hh_mono : MonotoneOn h (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs ↦ (hsol.hasDerivAt_headway hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hsol.hasDerivAt_headway (interior_subset hs)).differentiableAt
          |>.differentiableWithinAt)
        fun s hs ↦ ?_
      have hs0 : 0 ≤ s := interior_subset hs
      rw [(hsol.hasDerivAt_headway hs0).deriv]
      dsimp [vLead]
      linarith [hv_le4 s hs0]
    intro t ht
    have hh0 : h 0 = 1 / 2 := by simp [h, headway_apply, hsol.xLead_zero, hsol.x_zero]; norm_num
    rw [← hh0]
    exact hh_mono le_rfl ht ht
  let b : ℝ := Real.pi / 4
  have hb_pos : 0 < b := div_pos Real.pi_pos (by norm_num)
  have hb_lt1 : b < 1 := by dsimp [b]; linarith [Real.pi_lt_four]
  let y : ℝ → ℝ := fun t ↦ 1 - h t
  let dy : ℝ → ℝ := fun t ↦ v t - 4
  let ddy : ℝ → ℝ := fun t ↦ bandoAcc α β V (h t) (v t) 4
  let z : ℝ → ℝ := fun t ↦ Real.exp (4 * t) * y t
  let dz : ℝ → ℝ := fun t ↦ Real.exp (4 * t) * (dy t + 4 * y t)
  let ddz : ℝ → ℝ := fun t ↦ Real.exp (4 * t) * (ddy t + 8 * dy t + 16 * y t)
  let F : ℝ → ℝ := fun t ↦ dz t * Real.sin (4 * t) - 4 * z t * Real.cos (4 * t)
  have hz_deriv : ∀ t ∈ Icc 0 b, HasDerivAt z (dz t) t := by
    intro t ht
    have h4 : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 t := by
      simpa using (hasDerivAt_id t).const_mul 4
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (4 * u)) (Real.exp (4 * t) * 4) t :=
      (Real.hasDerivAt_exp (4 * t)).comp t h4
    have hy : HasDerivAt y (dy t) t := by
      convert (hsol.hasDerivAt_headway ht.1).const_sub 1 using 1
      dsimp [dy, vLead]; ring
    convert he.mul hy using 1
    dsimp [dz, z]; ring
  have hdz_deriv : ∀ t ∈ Icc 0 b, HasDerivAt dz (ddz t) t := by
    intro t ht
    have h4 : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 t := by
      simpa using (hasDerivAt_id t).const_mul 4
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (4 * u)) (Real.exp (4 * t) * 4) t :=
      (Real.hasDerivAt_exp (4 * t)).comp t h4
    have hdy : HasDerivAt dy (ddy t) t :=
      (hsol.hasDerivAt_v ht.1).sub_const 4
    have hy : HasDerivAt y (dy t) t := by
      convert (hsol.hasDerivAt_headway ht.1).const_sub 1 using 1
      dsimp [dy, vLead]; ring
    have hsum : HasDerivAt (fun u ↦ dy u + 4 * y u) (ddy t + 4 * dy t) t :=
      hdy.add (hy.const_mul 4)
    convert he.mul hsum using 1
    dsimp [ddz]; ring
  have hF_deriv : ∀ t ∈ Icc 0 b, HasDerivAt F ((ddz t + 16 * z t) * Real.sin (4 * t)) t := by
    intro t ht
    have hlin : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 t := by
      simpa using (hasDerivAt_id t).const_mul 4
    have hsin : HasDerivAt (fun u ↦ Real.sin (4 * u)) (Real.cos (4 * t) * 4) t :=
      (Real.hasDerivAt_sin (4 * t)).comp t hlin
    have hcos : HasDerivAt (fun u ↦ Real.cos (4 * u)) (-Real.sin (4 * t) * 4) t :=
      (Real.hasDerivAt_cos (4 * t)).comp t hlin
    have h1 := (hdz_deriv t ht).mul hsin
    have h4z : HasDerivAt (fun u ↦ 4 * z u) (4 * dz t) t := (hz_deriv t ht).const_mul 4
    have h2 := h4z.mul hcos
    convert h1.sub h2 using 1
    ring
  have h_integrand_cont : ContinuousOn (fun t ↦ (ddz t +
    16 * z t) * Real.sin (4 * t)) (Icc 0 b) := by
    have hh_c : ContinuousOn h (Icc 0 b) :=
      fun t ht ↦ (hsol.hasDerivAt_headway ht.1).continuousAt.continuousWithinAt
    have hv_c : ContinuousOn v (Icc 0 b) := hv_cont.mono Icc_subset_Ici_self
    have hV_c : ContinuousOn (fun t ↦ V (h t)) (Icc 0 b) :=
      V.continuousOn.comp hh_c fun t ht ↦ (hsol.headway_pos ht.1).le
    have hden : ∀ t ∈ Icc 0 b, h t ^ 2 ≠ 0 :=
      fun t ht ↦ pow_ne_zero 2 (hsol.headway_pos ht.1).ne'
    have hddy_c : ContinuousOn ddy (Icc 0 b) := by
      simp only [ddy, bandoAcc_apply]
      exact (continuousOn_const.mul (hV_c.sub hv_c)).add
        (continuousOn_const.mul ((continuousOn_const.sub hv_c).div (hh_c.pow 2) hden))
    have hddz_c : ContinuousOn ddz (Icc 0 b) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hddy_c.add (continuousOn_const.mul (hv_c.sub continuousOn_const))).add
          (continuousOn_const.mul (continuousOn_const.sub hh_c)))
    have hz_c : ContinuousOn z (Icc 0 b) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (continuousOn_const.sub hh_c)
    exact (hddz_c.add (continuousOn_const.mul hz_c)).mul
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
  have hftc : ∫ t in (0 : ℝ)..b, (ddz t + 16 * z t) * Real.sin (4 * t) = F b - F 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_)
      (h_integrand_cont.intervalIntegrable_of_Icc hb_pos.le)
    rw [uIcc_of_le hb_pos.le] at ht
    exact hF_deriv t ht
  have hFb_sub_F0 : 2 ≤ F b - F 0 := by
    have hb4 : 4 * b = Real.pi := by dsimp [b]; ring
    have hz0 : z 0 = 1 / 2 := by
      dsimp [z, y, h]; simp [hsol.xLead_zero, hsol.x_zero]; norm_num
    have hzb : 0 ≤ z b :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hh_le_one b hb_pos.le))
    have hFb : F b = 4 * z b := by
      dsimp [F]; rw [hb4, Real.sin_pi, Real.cos_pi]; ring
    have hF0 : F 0 = -2 := by
      dsimp [F]; rw [mul_zero, Real.sin_zero, Real.cos_zero, hz0]; norm_num
    linarith
  have h_pt_bound : ∀ t ∈ Icc 0 b, (ddz t + 16 * z t) * Real.sin (4 * t) ≤ 16 * β * Real.exp 4 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hsin_nn : 0 ≤ Real.sin (4 * t) := Real.sin_nonneg_of_mem_Icc
      ⟨by linarith, by dsimp [b] at ht; linarith [ht.2]⟩
    have hsin_le1 : Real.sin (4 * t) ≤ 1 := Real.sin_le_one _
    have hVh_eq : V (h t) = 4 * h t := by
      change (if h t ≤ 1 then 4 * h t else _) = 4 * h t
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hh_le_one t ht0) hnot
    have h_ode : ddy t + 8 * dy t + 32 * y t = β * ((4 - v t) / h t ^ 2) := by
      dsimp only [ddy, dy, y, α]
      rw [bandoAcc_apply, hVh_eq]
      ring
    have hsum_eq : ddz t + 16 * z t =
      Real.exp (4 * t) * (β * ((4 - v t) / h t ^ 2)) := by
      dsimp [ddz, z]
      linear_combination Real.exp (4 * t) * h_ode
    have hden_ge : (1 / 4 : ℝ) ≤ h t ^ 2 := by
      have hh_half := hh_ge_half t ht0
      nlinarith
    have hv_nn : 0 ≤ v t := hsol.vel_nonneg ht0
    have hv_le : 4 - v t ≤ 4 := by linarith
    have hfrac_le : (4 - v t) / h t ^ 2 ≤ 16 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden_ge)]
      nlinarith
    have hterm_le : β * ((4 - v t) / h t ^ 2) ≤ 16 * β := by
      nlinarith [show 0 < β by norm_num [β]]
    have hexp_le : Real.exp (4 * t) ≤ Real.exp 4 := by
      refine Real.exp_le_exp.mpr ?_
      have hb4 : 4 * b = Real.pi := by dsimp [b]; ring
      linarith [ht.2, hb4, Real.pi_lt_four]
    have hddz_le : ddz t + 16 * z t ≤ 16 * β * Real.exp 4 := by
      rw [hsum_eq]
      calc Real.exp (4 * t) * (β * ((4 - v t) / h t ^ 2))
          ≤ Real.exp (4 * t) * (16 * β) :=
            mul_le_mul_of_nonneg_left hterm_le (Real.exp_pos _).le
        _ ≤ Real.exp 4 * (16 * β) := by nlinarith [show 0 ≤ 16 * β by norm_num [β]]
        _ = 16 * β * Real.exp 4 := by ring
    have h_rhs_nn : 0 ≤ 16 * β * Real.exp 4 := by norm_num [β]; positivity
    calc (ddz t + 16 * z t) * Real.sin (4 * t)
        ≤ (16 * β * Real.exp 4) * Real.sin (4 * t) := mul_le_mul_of_nonneg_right hddz_le hsin_nn
      _ ≤ (16 * β * Real.exp 4) * 1 := mul_le_mul_of_nonneg_left hsin_le1 h_rhs_nn
      _ = 16 * β * Real.exp 4 := mul_one _
  have hint_le : ∫ t in (0 : ℝ)..b, (ddz t + 16 * z t) * Real.sin (4 * t) ≤
      (16 * β * Real.exp 4) * b := by
    have h_const : ∫ _ in (0 : ℝ)..b, (16 * β * Real.exp 4) = (16 * β * Real.exp 4) * b := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [← h_const]
    refine intervalIntegral.integral_mono_on hb_pos.le
      (h_integrand_cont.intervalIntegrable_of_Icc hb_pos.le)
      intervalIntegrable_const h_pt_bound
  have hnum_lt : (16 * β * Real.exp 4) * b < 2 := by
    have hexp := exp_four_le_hundred
    have h1 : 16 * β * Real.exp 4 ≤ 16 / 100 := by
      dsimp [β]; nlinarith
    have h2 : (16 * β * Real.exp 4) * b ≤ 16 / 100 := by
      calc (16 * β * Real.exp 4) * b ≤ (16 / 100) * 1 :=
            mul_le_mul h1 hb_lt1.le hb_pos.le (by norm_num)
        _ = 16 / 100 := mul_one _
    exact lt_of_le_of_lt h2 (by norm_num)
  exact absurd (le_trans hFb_sub_F0 (hftc ▸ hint_le)) hnum_lt.not_ge

/-! ### Counterexample 2: Minimum headway for two and $N + 1$ vehicles (Corollaries 3.4 & 3.7) -/

/-- Counterexample refuting the literal global lower bounds $h(t) \ge h_{\min}$ of Corollary 3.4
(`coro:cor1`, `ex_article.tex:397-403`) and $h_i(t) \ge h_{i,\min}$ of Corollary 3.7
(`cor_well_posed_N_cars`, `ex_article.tex:579-583`) when $h_0 > V^{-1}(v_{\min})$ (and without
the initial-headway chain condition $h_{i+1,0} \le h_{i,\min}$): for `piecewiseQuadOV 2 5`
($V(h) = 2h$ on $[0, 5]$ and $V(h) = 20 - 50/h$ on $[5, \infty)$) with $\alpha = 6$,
$\beta = 10^{-8}$, $l = 1$, $v_{\min} = 2$, $v_\ell \equiv 2$, $N = 2$,
$(h_{1,0}, h_{2,0}) = (9/2, 1)$, and $(v_{1,0}, v_{2,0}) = (18, 2)$, we have
$h_{2,\min} = h_{\min} = 1$, yet both the two-vehicle solution and follower $1$ of the $3$-vehicle
solution drop strictly below $1$ on $[0, \pi]$. -/
theorem bandoFtL_hMin_counterexample :
    ∃ (V : OptimalVelocityFn) (α β l vMin : ℝ) (vLead : ℝ → ℝ)
      (xLead₀ x₀2 v₀2 : ℝ) (xLead x2 v2 : ℝ → ℝ)
      (x₀N v₀N : Fin 3 → ℝ) (xN vN : Fin 3 → ℝ → ℝ),
      0 < α ∧ 0 < β ∧ 0 < l ∧ V 0 < vMin ∧ vMin < V.vMax ∧
      ContinuousOn vLead (Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → vLead t ∈ Icc vMin V.vMax) ∧
      (v₀2 ∈ Icc (V (hMin α β V.vMax (xLead₀ - x₀2 - l) (V.invVel vMin))) V.vMax) ∧
      0 < xLead₀ - x₀2 - l ∧ V.invVel vMin < xLead₀ - x₀2 - l ∧
      IsTwoVehicleSol α β l V vLead xLead₀ x₀2 v₀2 xLead x2 v2 ∧
      hMin α β V.vMax (xLead₀ - x₀2 - l) (V.invVel vMin) = 1 ∧
      (∃ t : ℝ, 0 ≤ t ∧
        headway l xLead x2 t < hMin α β V.vMax (xLead₀ - x₀2 - l) (V.invVel vMin)) ∧
      (∀ (k : ℕ) (hk : k < 2),
        0 < x₀N ⟨k, Nat.lt_succ_of_lt hk⟩ - x₀N ⟨k + 1, Nat.succ_lt_succ hk⟩ - l) ∧
      (∀ (k : ℕ) (hk : k < 2),
        let hSeq : ℕ → ℝ := fun j ↦
          if hj : j < 2 then x₀N ⟨j, Nat.lt_succ_of_lt hj⟩ - x₀N ⟨j + 1, Nat.succ_lt_succ hj⟩ - l
          else 1
        v₀N ⟨k + 1, Nat.succ_lt_succ hk⟩ ∈
          Icc (V (inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq k)) V.vMax) ∧
      (∀ T : ℝ, 0 < T → IsBandoFtLSol α β l V T vLead x₀N v₀N xN vN) ∧
      (∃ t : ℝ, 0 ≤ t ∧
        let hSeq : ℕ → ℝ := fun j ↦
          if hj : j < 2 then x₀N ⟨j, Nat.lt_succ_of_lt hj⟩ - x₀N ⟨j + 1, Nat.succ_lt_succ hj⟩ - l
          else 1
        xN 0 t - xN 1 t - l < inductiveMinHeadway α β V.vMax (V.invVel vMin) hSeq 0) := by
  let V := piecewiseQuadOV 2 5 (by norm_num) (by norm_num)
  have hV0 : V 0 = 0 := by
    change (if (0 : ℝ) ≤ 5 then 2 * 0 else _) = 0
    norm_num
  have hV1 : V 1 = 2 := by
    change (if (1 : ℝ) ≤ 5 then 2 * 1 else _) = 2
    norm_num
  have hvMax : V.vMax = 20 := by
    change 2 * (2 : ℝ) * 5 = 20
    norm_num
  have hinv2 : V.invVel 2 = 1 := by
    have h := V.invVel_apply zero_le_one (by rw [hV1, hvMax]; norm_num)
    rwa [hV1] at h
  let α : ℝ := 6
  let β : ℝ := 1 / 100000000
  let vLead : ℝ → ℝ := fun _ ↦ 2
  have hqmin_ge1 : 1 ≤ quadMinHeadway α β 20 (9 / 2) := by
    rw [quadMinHeadway_def, headwayQuadCoeffMin_def]
    dsimp [α, β]
    rw [le_div_iff₀ (by norm_num)]
    have h_lin : -20 + 6 * (9 / 2 : ℝ) - 1 / 100000000 / (9 / 2) =
        7 - 2 / 900000000 := by norm_num
    have h_lhs : 2 * 6 * (1 : ℝ) - (-20 + 6 * (9 / 2) - 1 / 100000000 / (9 / 2)) =
        5 + 2 / 900000000 := by norm_num
    have h_sq : (5 + 2 / 900000000 : ℝ) ^ 2 ≤
        (-20 + 6 * (9 / 2) - 1 / 100000000 / (9 / 2)) ^ 2 + 4 * 6 * (1 / 100000000) := by
      norm_num
    have hsqrt : 5 + 2 / 900000000 ≤
        Real.sqrt ((-20 + 6 * (9 / 2 : ℝ) - 1 / 100000000 / (9 / 2)) ^ 2 +
          4 * 6 * (1 / 100000000)) := by
      calc (5 + 2 / 900000000 : ℝ)
          = Real.sqrt ((5 + 2 / 900000000) ^ 2) :=
            (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt h_sq
    linarith
  have hhMin_eq1 : hMin α β V.vMax ((11 / 2 : ℝ) - 0 - 1) (V.invVel 2) = 1 := by
    rw [hvMax, hinv2]
    have h0 : (11 / 2 : ℝ) - 0 - 1 = 9 / 2 := by norm_num
    rw [h0, hMin_def]
    have hm : min (9 / 2 : ℝ) 1 = 1 := by norm_num
    rw [hm]
    exact min_eq_right hqmin_ge1
  obtain ⟨xLead, x2, v2, hsol2⟩ := exists_global_twoVehicleSol (α := α) (β := β) (l := 1)
    (V := V) (vLead := vLead) (xLead₀ := 11 / 2) (x₀ := 0) (v₀ := 18)
    (by norm_num) (by norm_num) continuousOn_const
    (fun _ _ ↦ ⟨by norm_num, by rw [hvMax]; norm_num⟩) (by norm_num) (by norm_num)
  let x₀N : Fin 3 → ℝ := ![11 / 2, 0, -2]
  let v₀N : Fin 3 → ℝ := ![2, 18, 2]
  have hh₀N_pos : ∀ (k : ℕ) (hk : k < 2),
      0 < x₀N ⟨k, Nat.lt_succ_of_lt hk⟩ - x₀N ⟨k + 1, Nat.succ_lt_succ hk⟩ - 1 := by
    intro k hk
    interval_cases k
    · simp [x₀N]; norm_num
    · simp [x₀N]
  have hv₀N_nn : ∀ i : Fin 3, 0 ≤ v₀N i := fun i ↦ by
    fin_cases i <;> simp [v₀N]
  obtain ⟨xN, vN, hsolN⟩ := exists_global_bandoFtLSol (N := 2) (α := α) (β := β) (l := 1)
    (V := V) (vLead := vLead) (x₀ := x₀N) (v₀ := v₀N)
    (by norm_num) (by norm_num) continuousOn_const
    (fun _ _ ↦ ⟨by norm_num, by rw [hvMax]; norm_num⟩) hv₀N_nn hh₀N_pos
  have hInitN : ∀ (k : ℕ) (hk : k < 2),
      let hSeq : ℕ → ℝ := fun j ↦
        if hj : j < 2 then x₀N ⟨j, Nat.lt_succ_of_lt hj⟩ - x₀N ⟨j + 1, Nat.succ_lt_succ hj⟩ - 1
        else 1
      v₀N ⟨k + 1, Nat.succ_lt_succ hk⟩ ∈
        Icc (V (inductiveMinHeadway α β V.vMax (V.invVel 2) hSeq k)) V.vMax := by
    intro k hk hSeq
    have hk_le1 : inductiveMinHeadway α β V.vMax (V.invVel 2) hSeq k ≤ 1 := by
      rw [← hinv2]
      exact inductiveMinHeadway_le_hStarMin k
    have hk_pos : 0 < inductiveMinHeadway α β V.vMax (V.invVel 2) hSeq k := by
      refine inductiveMinHeadway_pos (by norm_num) (by norm_num) (by rw [hinv2]; norm_num)
        (fun j ↦ ?_) k
      dsimp [hSeq]
      split_ifs with hj
      · exact hh₀N_pos j hj
      · exact zero_lt_one
    have hV_le2 : V (inductiveMinHeadway α β V.vMax (V.invVel 2) hSeq k) ≤ 2 := by
      calc V (inductiveMinHeadway α β V.vMax (V.invVel 2) hSeq k)
          ≤ V 1 := V.monotoneOn hk_pos.le zero_le_one hk_le1
        _ = 2 := hV1
    interval_cases k
    · refine ⟨?_, ?_⟩
      · have hv1 : v₀N 1 = 18 := by simp [v₀N]
        change V (inductiveMinHeadway α β V.vMax (V.invVel 2) hSeq 0) ≤ v₀N ⟨0 + 1, _⟩
        rw [show (⟨0 + 1, by norm_num⟩ : Fin 3) = 1 from rfl, hv1]
        exact le_trans hV_le2 (by norm_num)
      · change v₀N ⟨0 + 1, _⟩ ≤ V.vMax
        rw [show (⟨0 + 1, by norm_num⟩ : Fin 3) = 1 from rfl, show v₀N 1 = 18 by simp [v₀N], hvMax]
        norm_num
    · refine ⟨?_, ?_⟩
      · have hv2 : v₀N 2 = 2 := by simp [v₀N]
        change V (inductiveMinHeadway α β V.vMax (V.invVel 2) hSeq 1) ≤ v₀N ⟨1 + 1, _⟩
        rw [show (⟨1 + 1, by norm_num⟩ : Fin 3) = 2 from rfl, hv2]
        exact hV_le2
      · change v₀N ⟨1 + 1, _⟩ ≤ V.vMax
        rw [show (⟨1 + 1, by norm_num⟩ : Fin 3) = 2 from rfl, show v₀N 2 = 2 by simp [v₀N], hvMax]
        norm_num
  have h2_exists_drop : ∃ t ∈ Icc (0 : ℝ) Real.pi, headway 1 xLead x2 t < 1 := by
    by_contra h_all
    push Not at h_all
    have hdMax_bnd : ∀ t : ℝ, 0 ≤ t → headway 1 xLead x2 t ≤ 5 := by
      obtain ⟨dMax, _, hdMax_eq, hdMax_ge, hh_le⟩ := twoVehicle_headway_le_hMax
        (α := α) (β := β) (l := 1) (vMin := 2) (vBarMax := 2) (V := V)
        (by norm_num) (by norm_num) (by rw [hV0]; norm_num) le_rfl (by rw [hvMax]; norm_num)
        (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (by norm_num) hsol2
      have h5 : quadMaxHeadway α β 2 (9 / 2) ≤ 5 := by
        refine quadMaxHeadway_le_of (by norm_num) ?_ ?_
        · rw [headwayQuadCoeffMax_def]; dsimp [α, β]; norm_num
        · rw [headwayQuadCoeffMax_def]; dsimp [α, β]; norm_num
      have hdMax_le5 : dMax ≤ 5 := by
        rw [hdMax_ge (by rw [hinv2]; norm_num)]
        have h0 : (11 / 2 : ℝ) - 0 - 1 = 9 / 2 := by norm_num
        rw [h0, hinv2, hMax_def]
        exact max_le h5 (by norm_num)
      intro t ht
      exact le_trans (hh_le t ht) hdMax_le5
    have hv_le20 : ∀ t : ℝ, 0 ≤ t → v2 t ≤ 20 := by
      have hv_cont2 : ContinuousOn v2 (Ici 0) :=
        fun t ht ↦ (hsol2.hasDerivAt_v ht).continuousAt.continuousWithinAt
      refine barrier_le_of_hasDerivAt_nonpos
        (f' := fun s ↦ bandoAcc α β V (xLead s - x2 s - 1) (v2 s) 2)
        hv_cont2 (by rw [hsol2.v_zero]; norm_num) ?_
      intro s hs hgt
      refine ⟨hsol2.hasDerivAt_v hs.le, ?_⟩
      simp only [bandoAcc_apply]
      have hV_le20 : V (xLead s - x2 s - 1) ≤ 20 := by
        rw [← hvMax]
        exact V.le_vMax (hsol2.headway_pos hs.le).le
      have hsq_pos : 0 < (xLead s - x2 s - 1) ^ 2 := sq_pos_of_pos (hsol2.headway_pos hs.le)
      have h1 : α * (V (xLead s - x2 s - 1) - v2 s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by norm_num [α]) (by linarith)
      have h2 : β * ((2 - v2 s) / (xLead s - x2 s - 1) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by norm_num [β])
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hsq_pos.le)
      linarith
    let h : ℝ → ℝ := headway 1 xLead x2
    let y : ℝ → ℝ := fun t ↦ h t - 1
    let dy : ℝ → ℝ := fun t ↦ 2 - v2 t
    let ddy : ℝ → ℝ := fun t ↦ -bandoAcc α β V (h t) (v2 t) 2
    let z : ℝ → ℝ := fun t ↦ Real.exp (3 * t) * y t
    let dz : ℝ → ℝ := fun t ↦ Real.exp (3 * t) * (dy t + 3 * y t)
    let ddz : ℝ → ℝ := fun t ↦ Real.exp (3 * t) * (ddy t + 6 * dy t + 9 * y t)
    let F : ℝ → ℝ := fun t ↦ dz t * Real.sin t - z t * Real.cos t
    have hpi_nn : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    have hz_deriv : ∀ t ∈ Icc 0 Real.pi, HasDerivAt z (dz t) t := by
      intro t ht
      have h3 : HasDerivAt (fun u : ℝ ↦ 3 * u) 3 t := by
        simpa using (hasDerivAt_id t).const_mul 3
      have he : HasDerivAt (fun u : ℝ ↦ Real.exp (3 * u)) (Real.exp (3 * t) * 3) t :=
        (Real.hasDerivAt_exp (3 * t)).comp t h3
      have hy : HasDerivAt y (dy t) t := by
        convert (hsol2.hasDerivAt_headway ht.1).sub_const 1 using 1
      convert he.mul hy using 1
      dsimp [dz, z]; ring
    have hdz_deriv : ∀ t ∈ Icc 0 Real.pi, HasDerivAt dz (ddz t) t := by
      intro t ht
      have h3 : HasDerivAt (fun u : ℝ ↦ 3 * u) 3 t := by
        simpa using (hasDerivAt_id t).const_mul 3
      have he : HasDerivAt (fun u : ℝ ↦ Real.exp (3 * u)) (Real.exp (3 * t) * 3) t :=
        (Real.hasDerivAt_exp (3 * t)).comp t h3
      have hdy : HasDerivAt dy (ddy t) t := by
        simp only [ddy, h, headway_apply]
        exact (hsol2.hasDerivAt_v ht.1).const_sub 2
      have hy : HasDerivAt y (dy t) t := by
        convert (hsol2.hasDerivAt_headway ht.1).sub_const 1 using 1
      have hsum : HasDerivAt (fun u ↦ dy u + 3 * y u) (ddy t + 3 * dy t) t :=
        hdy.add (hy.const_mul 3)
      convert he.mul hsum using 1
      dsimp [ddz]; ring
    have hF_deriv : ∀ t ∈ Icc 0 Real.pi, HasDerivAt F ((ddz t + z t) * Real.sin t) t := by
      intro t ht
      have h1 := (hdz_deriv t ht).mul (Real.hasDerivAt_sin t)
      have h2 := (hz_deriv t ht).mul (Real.hasDerivAt_cos t)
      convert h1.sub h2 using 1
      ring
    have h_int_cont : ContinuousOn (fun t ↦ (ddz t + z t) * Real.sin t) (Icc 0 Real.pi) := by
      have hh_c : ContinuousOn h (Icc 0 Real.pi) :=
        fun t ht ↦ (hsol2.hasDerivAt_headway ht.1).continuousAt.continuousWithinAt
      have hv_c : ContinuousOn v2 (Icc 0 Real.pi) :=
        fun t ht ↦ (hsol2.hasDerivAt_v ht.1).continuousAt.continuousWithinAt
      have hV_c : ContinuousOn (fun t ↦ V (h t)) (Icc 0 Real.pi) :=
        V.continuousOn.comp hh_c fun t ht ↦ (hsol2.headway_pos ht.1).le
      have hden : ∀ t ∈ Icc 0 Real.pi, h t ^ 2 ≠ 0 :=
        fun t ht ↦ pow_ne_zero 2 (hsol2.headway_pos ht.1).ne'
      have hddy_c : ContinuousOn ddy (Icc 0 Real.pi) := by
        simp only [ddy, bandoAcc_apply]
        exact ((continuousOn_const.mul (hV_c.sub hv_c)).add
          (continuousOn_const.mul ((continuousOn_const.sub hv_c).div (hh_c.pow 2) hden))).neg
      have hddz_c : ContinuousOn ddz (Icc 0 Real.pi) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((hddy_c.add (continuousOn_const.mul (continuousOn_const.sub hv_c))).add
            (continuousOn_const.mul (hh_c.sub continuousOn_const)))
      have hz_c : ContinuousOn z (Icc 0 Real.pi) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hh_c.sub continuousOn_const)
      exact (hddz_c.add hz_c).mul Real.continuous_sin.continuousOn
    have hftc : ∫ t in (0 : ℝ)..Real.pi, (ddz t + z t) * Real.sin t = F Real.pi - F 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_)
        (h_int_cont.intervalIntegrable_of_Icc hpi_nn)
      rw [uIcc_of_le hpi_nn] at ht
      exact hF_deriv t ht
    have hF_lower : 7 / 2 ≤ F Real.pi - F 0 := by
      have hz0 : z 0 = 7 / 2 := by
        dsimp [z, y, h]; simp [hsol2.xLead_zero, hsol2.x_zero]; norm_num
      have hzpi : 0 ≤ z Real.pi :=
        mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (h_all Real.pi ⟨hpi_nn, le_rfl⟩))
      have hFpi : F Real.pi = z Real.pi := by
        dsimp [F]; rw [Real.sin_pi, Real.cos_pi]; ring
      have hF0 : F 0 = -7 / 2 := by
        dsimp [F]; rw [Real.sin_zero, Real.cos_zero, hz0]; norm_num
      linarith
    have h_pt_bound : ∀ t ∈ Icc 0 Real.pi, (ddz t + z t) * Real.sin t ≤ 20 * β * Real.exp 12 := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ht
      have hsin_le1 : Real.sin t ≤ 1 := Real.sin_le_one _
      have hVh_eq : V (h t) = 2 * h t := by
        change (if h t ≤ 5 then 2 * h t else _) = 2 * h t
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hdMax_bnd t ht0) hnot
      have h_ode : ddy t + 6 * dy t + 12 * y t = β * ((v2 t - 2) / h t ^ 2) := by
        dsimp only [ddy, dy, y, α]
        rw [bandoAcc_apply, hVh_eq]
        ring
      have hsum_eq : ddz t + z t = Real.exp (3 * t) * (-2 * y t + β * ((v2 t - 2) / h t ^ 2)) := by
        dsimp [ddz, z]
        linear_combination Real.exp (3 * t) * h_ode
      have hh_ge1 : 1 ≤ h t := h_all t ht
      have hy_nn : 0 ≤ y t := sub_nonneg.mpr hh_ge1
      have hden_ge : 1 ≤ h t ^ 2 := by nlinarith
      have hv_le20' : v2 t - 2 ≤ 20 := by linarith [hv_le20 t ht0]
      have hfrac_le : (v2 t - 2) / h t ^ 2 ≤ 20 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hterm_le : -2 * y t + β * ((v2 t - 2) / h t ^ 2) ≤ 20 * β := by
        have : β * ((v2 t - 2) / h t ^ 2) ≤ 20 * β := by nlinarith [show 0 < β by norm_num [β]]
        linarith
      have hexp_le : Real.exp (3 * t) ≤ Real.exp 12 := by
        refine Real.exp_le_exp.mpr ?_
        linarith [ht.2, Real.pi_lt_four]
      have hddz_le : ddz t + z t ≤ 20 * β * Real.exp 12 := by
        rw [hsum_eq]
        calc Real.exp (3 * t) * (-2 * y t + β * ((v2 t - 2) / h t ^ 2))
            ≤ Real.exp (3 * t) * (20 * β) :=
              mul_le_mul_of_nonneg_left hterm_le (Real.exp_pos _).le
          _ ≤ Real.exp 12 * (20 * β) := by nlinarith [show 0 ≤ 20 * β by norm_num [β]]
          _ = 20 * β * Real.exp 12 := by ring
      have hrhs_nn : 0 ≤ 20 * β * Real.exp 12 := by norm_num [β]; positivity
      calc (ddz t + z t) * Real.sin t
          ≤ (20 * β * Real.exp 12) * Real.sin t := mul_le_mul_of_nonneg_right hddz_le hsin_nn
        _ ≤ (20 * β * Real.exp 12) * 1 := mul_le_mul_of_nonneg_left hsin_le1 hrhs_nn
        _ = 20 * β * Real.exp 12 := mul_one _
    have hint_le : ∫ t in (0 : ℝ)..Real.pi, (ddz t + z t) * Real.sin t ≤
        (20 * β * Real.exp 12) * Real.pi := by
      have h_const : ∫ _ in (0 : ℝ)..Real.pi, (20 * β * Real.exp 12) =
          (20 * β * Real.exp 12) * Real.pi := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      rw [← h_const]
      refine intervalIntegral.integral_mono_on hpi_nn
        (h_int_cont.intervalIntegrable_of_Icc hpi_nn)
        intervalIntegrable_const h_pt_bound
    have hexp12 : Real.exp 12 ≤ 1000000 := by
      have h3 : Real.exp 12 = (Real.exp 4) ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h3]
      have hpow := pow_le_pow_left₀ (Real.exp_pos 4).le exp_four_le_hundred 3
      linarith [show (100 : ℝ) ^ 3 = 1000000 by norm_num]
    have hnum_lt : (20 * β * Real.exp 12) * Real.pi < 7 / 2 := by
      have h1 : 20 * β * Real.exp 12 ≤ 1 / 5 := by
        dsimp [β]; nlinarith
      have h2 : (20 * β * Real.exp 12) * Real.pi ≤ 4 / 5 := by
        calc (20 * β * Real.exp 12) * Real.pi ≤ (1 / 5) * 4 :=
              mul_le_mul h1 Real.pi_lt_four.le hpi_nn (by norm_num)
          _ = 4 / 5 := by norm_num
      exact lt_of_le_of_lt h2 (by norm_num)
    exact absurd (le_trans hF_lower (hftc ▸ hint_le)) hnum_lt.not_ge
  obtain ⟨t₀, ht₀_mem, ht₀_lt⟩ := h2_exists_drop
  let x₀_pair : Fin 2 → ℝ := ![11 / 2, 0]
  let v₀_pair : Fin 2 → ℝ := ![2, 18]
  have hh₀_pair : ∀ (k : ℕ) (hk : k < 1),
      0 < x₀_pair ⟨k, Nat.lt_succ_of_lt hk⟩ - x₀_pair ⟨k + 1, Nat.succ_lt_succ hk⟩ - 1 := by
    intro k hk; obtain rfl := Nat.lt_one_iff.mp hk; simp [x₀_pair]; norm_num
  have hv₀_pair : ∀ i : Fin 2, 0 ≤ v₀_pair i := fun i ↦ by fin_cases i <;> simp [v₀_pair]
  obtain ⟨_, _, _, _, _, _, huniq_pair⟩ := existsUnique_finiteHorizon (N := 1)
    (α := α) (β := β) (l := 1) (T := 4) (V := V) (vLead := vLead)
    (x₀ := x₀_pair) (v₀ := v₀_pair) (by norm_num) (by norm_num) (by norm_num)
    continuousOn_const (fun _ _ ↦ ⟨by norm_num, by rw [hvMax]; norm_num⟩) hv₀_pair hh₀_pair
  let xpA : Fin 2 → ℝ → ℝ := ![xLead, x2]
  let vpA : Fin 2 → ℝ → ℝ := ![vLead, v2]
  have hsol_pairA : IsBandoFtLSol α β 1 V 4 vLead x₀_pair v₀_pair xpA vpA := by
    have h04 : (0 : ℝ) ≤ 4 := by norm_num
    refine
      { leader_vel := fun _ _ ↦ rfl
        vel_nonneg := fun i t ht ↦ by
          fin_cases i
          · dsimp [vpA, vLead]; norm_num
          · exact hsol2.vel_nonneg ht.1
        headway_pos := fun k hk t ht ↦ by
          obtain rfl := Nat.lt_one_iff.mp hk
          exact hsol2.headway_pos ht.1
        vel_integrable := fun i ↦ by
          fin_cases i
          · exact intervalIntegrable_const
          · refine ContinuousOn.intervalIntegrable_of_Icc h04 ?_
            exact fun s hs ↦ (hsol2.hasDerivAt_v hs.1).continuousAt.continuousWithinAt
        pos_eq := fun i t ht ↦ by
          fin_cases i
          · change xLead t = (11 / 2 : ℝ) + ∫ s in (0 : ℝ)..t, vLead s
            have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun s hs ↦ hsol2.hasDerivAt_xLead
                (uIcc_subset_Icc ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ hs).1)
              intervalIntegrable_const
            rw [hsub, hsol2.xLead_zero]
            ring
          · change x2 t = 0 + ∫ s in (0 : ℝ)..t, v2 s
            have hc : ContinuousOn v2 (Icc 0 t) :=
              fun s hs ↦ (hsol2.hasDerivAt_v hs.1).continuousAt.continuousWithinAt
            have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun s hs ↦ hsol2.hasDerivAt_x
                (uIcc_subset_Icc ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ hs).1)
              (hc.intervalIntegrable_of_Icc ht.1)
            rw [hsub, hsol2.x_zero]
            ring
        acc_integrable := fun k hk ↦ by
          obtain rfl := Nat.lt_one_iff.mp hk
          refine ContinuousOn.intervalIntegrable_of_Icc h04 ?_
          have hxL_c : ContinuousOn xLead (Icc 0 4) :=
            fun s hs ↦ (hsol2.hasDerivAt_xLead hs.1).continuousAt.continuousWithinAt
          have hx2_c : ContinuousOn x2 (Icc 0 4) :=
            fun s hs ↦ (hsol2.hasDerivAt_x hs.1).continuousAt.continuousWithinAt
          have hv2_c : ContinuousOn v2 (Icc 0 4) :=
            fun s hs ↦ (hsol2.hasDerivAt_v hs.1).continuousAt.continuousWithinAt
          have hh_c : ContinuousOn (fun s ↦ xLead s - x2 s - 1) (Icc 0 4) :=
            (hxL_c.sub hx2_c).sub continuousOn_const
          have hV_c : ContinuousOn (fun s ↦ V (xLead s - x2 s - 1)) (Icc 0 4) :=
            V.continuousOn.comp hh_c fun s hs ↦ (hsol2.headway_pos hs.1).le
          have hden : ∀ s ∈ Icc (0 : ℝ) 4, (xLead s - x2 s - 1) ^ 2 ≠ 0 :=
            fun s hs ↦ pow_ne_zero 2 (hsol2.headway_pos hs.1).ne'
          change ContinuousOn (fun s ↦ bandoAcc α β V (xLead s - x2 s - 1) (v2 s) (vLead s))
            (Icc 0 4)
          simp only [bandoAcc_apply]
          exact (continuousOn_const.mul (hV_c.sub hv2_c)).add
            (continuousOn_const.mul ((continuousOn_const.sub hv2_c).div (hh_c.pow 2) hden))
        vel_eq := fun k hk t ht ↦ by
          obtain rfl := Nat.lt_one_iff.mp hk
          change v2 t = (18 : ℝ) +
            ∫ s in (0 : ℝ)..t, bandoAcc α β V (xLead s - x2 s - 1) (v2 s) (vLead s)
          have hxL_c : ContinuousOn xLead (Icc 0 t) :=
            fun s hs ↦ (hsol2.hasDerivAt_xLead hs.1).continuousAt.continuousWithinAt
          have hx2_c : ContinuousOn x2 (Icc 0 t) :=
            fun s hs ↦ (hsol2.hasDerivAt_x hs.1).continuousAt.continuousWithinAt
          have hv2_c : ContinuousOn v2 (Icc 0 t) :=
            fun s hs ↦ (hsol2.hasDerivAt_v hs.1).continuousAt.continuousWithinAt
          have hh_c : ContinuousOn (fun s ↦ xLead s - x2 s - 1) (Icc 0 t) :=
            (hxL_c.sub hx2_c).sub continuousOn_const
          have hV_c : ContinuousOn (fun s ↦ V (xLead s - x2 s - 1)) (Icc 0 t) :=
            V.continuousOn.comp hh_c fun s hs ↦ (hsol2.headway_pos hs.1).le
          have hden : ∀ s ∈ Icc (0 : ℝ) t, (xLead s - x2 s - 1) ^ 2 ≠ 0 :=
            fun s hs ↦ pow_ne_zero 2 (hsol2.headway_pos hs.1).ne'
          have hacc_c : ContinuousOn
              (fun s ↦ bandoAcc α β V (xLead s - x2 s - 1) (v2 s) (vLead s)) (Icc 0 t) := by
            simp only [bandoAcc_apply]
            exact (continuousOn_const.mul (hV_c.sub hv2_c)).add
              (continuousOn_const.mul ((continuousOn_const.sub hv2_c).div (hh_c.pow 2) hden))
          have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s hs ↦ hsol2.hasDerivAt_v
              (uIcc_subset_Icc ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ hs).1)
            (hacc_c.intervalIntegrable_of_Icc ht.1)
          rw [hsub, hsol2.v_zero]
          ring }
  have hsol4 := hsolN 4 (by norm_num)
  let xpB : Fin 2 → ℝ → ℝ := ![xN 0, xN 1]
  let vpB : Fin 2 → ℝ → ℝ := ![vN 0, vN 1]
  have hsol_pairB : IsBandoFtLSol α β 1 V 4 vLead x₀_pair v₀_pair xpB vpB :=
    { leader_vel := hsol4.leader_vel
      vel_nonneg := fun i t ht ↦ by fin_cases i <;> exact hsol4.vel_nonneg _ t ht
      headway_pos := fun k hk t ht ↦ by
        obtain rfl := Nat.lt_one_iff.mp hk
        exact hsol4.headway_pos 0 (by norm_num) t ht
      vel_integrable := fun i ↦ by fin_cases i <;> exact hsol4.vel_integrable _
      pos_eq := fun i t ht ↦ by
        fin_cases i <;> [exact hsol4.pos_eq 0 t ht; exact hsol4.pos_eq 1 t ht]
      acc_integrable := fun k hk ↦ by
        obtain rfl := Nat.lt_one_iff.mp hk
        exact hsol4.acc_integrable 0 (by norm_num)
      vel_eq := fun k hk t ht ↦ by
        obtain rfl := Nat.lt_one_iff.mp hk
        exact hsol4.vel_eq 0 (by norm_num) t ht }
  have ht₀_le4 : t₀ ∈ Icc (0 : ℝ) 4 := ⟨ht₀_mem.1, le_trans ht₀_mem.2 Real.pi_lt_four.le⟩
  have h_eq0 : xpA 0 t₀ = xpB 0 t₀ := by
    have h1 := (huniq_pair.2 xpA vpA hsol_pairA 0 t₀ ht₀_le4).1
    have h2 := (huniq_pair.2 xpB vpB hsol_pairB 0 t₀ ht₀_le4).1
    exact h1.trans h2.symm
  have h_eq1 : xpA 1 t₀ = xpB 1 t₀ := by
    have h1 := (huniq_pair.2 xpA vpA hsol_pairA 1 t₀ ht₀_le4).1
    have h2 := (huniq_pair.2 xpB vpB hsol_pairB 1 t₀ ht₀_le4).1
    exact h1.trans h2.symm
  have hxN_lt1 : xN 0 t₀ - xN 1 t₀ - 1 < 1 := by
    change xpB 0 t₀ - xpB 1 t₀ - 1 < 1
    rw [← h_eq0, ← h_eq1]
    exact ht₀_lt
  refine ⟨V, α, β, 1, 2, vLead, 11 / 2, 0, 18, xLead, x2, v2, x₀N, v₀N, xN, vN,
    by norm_num, by norm_num, by norm_num, by rw [hV0]; norm_num,
    by rw [hvMax]; norm_num, continuousOn_const, fun _ _ ↦ ⟨le_rfl, by rw [hvMax]; norm_num⟩,
    ?_, by norm_num, by rw [hinv2]; norm_num, hsol2, hhMin_eq1,
    ⟨t₀, ht₀_mem.1, by rw [hhMin_eq1]; exact ht₀_lt⟩,
    hh₀N_pos, hInitN, hsolN, ⟨t₀, ht₀_mem.1, ?_⟩⟩
  · rw [hhMin_eq1, hV1, hvMax]; norm_num
  · intro hSeq
    have h0_eq : inductiveMinHeadway α β V.vMax (V.invVel 2) hSeq 0 = 1 := by
      change hMin α β V.vMax (hSeq 0) (V.invVel 2) = 1
      dsimp [hSeq, x₀N]
      exact hhMin_eq1
    rw [h0_eq]
    exact hxN_lt1

/-! ### Counterexample 3: Forward invariance of $\{v = V(h) < v^*\}$ (Lemma 4.4 / `lem:AD`) -/

/-- Counterexample refuting open invariance in Lemma 4.4 (`lem:AD`, Eq. 4.16) under weak
Assumption 5 (`assump_1`): for the $C^1$ optimal velocity function `piecewiseQuadOV 4 1`
($V(h) = 4h$ on $[0, 1]$ and $V(h) = 8 - 4/h$ on $[1, \infty)$, $v_{\max} = 8$, $L = 4$) and
$(\alpha, \beta, l, v^*, x_{\ell,0}, x_0, v_0) = (1, 4, 1, 7, 3, 0, 6)$, Assumption 5 holds on
every $[h_{\min}, h_{\max}] \subset (0, \infty)$, yet the global two-vehicle solution remains
strictly on the boundary segment $\{v = V(h) < v^*\}$ for all $t \ge 0$, never entering $A$,
$D$, or $\{(v^*, v^*)\}$. -/
theorem boundaryA_invariance_counterexample :
    ∃ (V : OptimalVelocityFn) (α β l vStar xLead₀ x₀ v₀ : ℝ) (xLead x v : ℝ → ℝ),
      0 < α ∧ 0 < β ∧ 0 < l ∧ vStar ∈ Ioo (V 0) V.vMax ∧
      0 < xLead₀ - x₀ - l ∧
      v₀ = V (xLead₀ - x₀ - l) ∧ v₀ < vStar ∧
      (∀ hMinVal hMaxVal : ℝ, 0 < hMinVal → hMinVal ≤ hMaxVal →
        ∀ h ∈ Icc hMinVal hMaxVal, V.derivFun h * h ^ 2 ≤ β) ∧
      IsTwoVehicleSol α β l V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v ∧
      ∀ t : ℝ, 0 ≤ t →
        v t = V (headway l xLead x t) ∧
        v t < vStar ∧
        ¬ (vStar > v t ∧ v t > V (headway l xLead x t)) ∧
        ¬ (V (headway l xLead x t) > v t ∧ v t > vStar) ∧
        ¬ (v t = vStar ∧ V (headway l xLead x t) = vStar) := by
  let V := piecewiseQuadOV 4 1 (by norm_num) (by norm_num)
  have hV0 : V 0 = 0 := by
    change (if (0 : ℝ) ≤ 1 then 4 * 0 else _) = 0
    norm_num
  have hV2 : V 2 = 6 := by
    change (if (2 : ℝ) ≤ 1 then 4 * 2 else 2 * 4 * 1 - 4 * 1 ^ 2 / 2) = 6
    norm_num
  have hvMax : V.vMax = 8 := by
    change 2 * (4 : ℝ) * 1 = 8
    norm_num
  have hvStar_ioo : (7 : ℝ) ∈ Ioo (V 0) V.vMax := by
    rw [hV0, hvMax]
    exact ⟨by norm_num, by norm_num⟩
  have hbeta_all : ∀ hMinVal hMaxVal : ℝ, 0 < hMinVal → hMinVal ≤ hMaxVal →
      ∀ h ∈ Icc hMinVal hMaxVal, V.derivFun h * h ^ 2 ≤ 4 := by
    intro hMinVal hMaxVal hhMin _ h hh
    have hh_pos : 0 < h := lt_of_lt_of_le hhMin hh.1
    change (if h ≤ 1 then 4 else 4 * 1 ^ 2 / h ^ 2) * h ^ 2 ≤ 4
    split_ifs with hle
    · nlinarith
    · have hh_ne : h ^ 2 ≠ 0 := pow_ne_zero 2 hh_pos.ne'
      field_simp [hh_ne]
      exact le_rfl
  obtain ⟨xLead, x, v, hsol⟩ := exists_global_twoVehicleSol (V := V)
    (α := 1) (β := 4) (l := 1) (vLead := fun _ ↦ 7) (xLead₀ := 3) (x₀ := 0) (v₀ := 6)
    zero_lt_one (by norm_num) continuousOn_const
    (fun _ _ ↦ ⟨by norm_num, by rw [hvMax]; norm_num⟩) (by norm_num) (by norm_num)
  have hh0 : headway 1 xLead x 0 = 2 := by
    simp [headway_apply, hsol.xLead_zero, hsol.x_zero]
    norm_num
  let P : ℝ → Prop := fun s ↦
    2 ≤ headway 1 xLead x s ∧ v s = V (headway 1 xLead x s) ∧ v s ≤ 7
  have hP0 : P 0 :=
    ⟨by linarith [hh0], by rw [hsol.v_zero, hh0, hV2], by rw [hsol.v_zero]; norm_num⟩
  have hh_cont : ContinuousOn (headway 1 xLead x) (Ici 0) :=
    fun s hs ↦ (hsol.hasDerivAt_headway hs).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Ici 0) :=
    fun s hs ↦ (hsol.hasDerivAt_v hs).continuousAt.continuousWithinAt
  have hV_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun u ↦ V (headway 1 xLead x u))
        (V.derivFun (headway 1 xLead x s) * (7 - v s)) s :=
    fun s hs ↦ (V.hasDerivAt_of_nonneg (hsol.headway_pos hs).le).comp s (hsol.hasDerivAt_headway hs)
  have hV_cont : ContinuousOn (fun s ↦ V (headway 1 xLead x s)) (Ici 0) :=
    fun s hs ↦ (hV_deriv s hs).continuousAt.continuousWithinAt
  have hP_all : ∀ t : ℝ, 0 ≤ t → P t := by
    intro τ hτ
    by_contra hnot
    have hP_closed : IsClosed {u ∈ Icc 0 τ | P u} := by
      have hC1 : IsClosed (Icc (0 : ℝ) τ ∩ headway 1 xLead x ⁻¹' Ici 2) :=
        (hh_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hC2 : IsClosed (Icc (0 : ℝ) τ ∩ (fun u ↦ v u - V (headway 1 xLead x u)) ⁻¹' {0}) :=
        ((hv_cont.mono Icc_subset_Ici_self).sub
          (hV_cont.mono Icc_subset_Ici_self)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      have hC3 : IsClosed (Icc (0 : ℝ) τ ∩ v ⁻¹' Iic 7) :=
        (hv_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have heq : {u ∈ Icc 0 τ | P u} =
          ((Icc 0 τ ∩ headway 1 xLead x ⁻¹' Ici 2) ∩
            (Icc 0 τ ∩ (fun u ↦ v u - V (headway 1 xLead x u)) ⁻¹' {0})) ∩
          (Icc 0 τ ∩ v ⁻¹' Iic 7) := by
        ext u
        simp only [P, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, mem_singleton_iff,
          sub_eq_zero, mem_Iic]
        tauto
      rw [heq]
      exact (hC1.inter hC2).inter hC3
    let S := {s ∈ Icc 0 τ | ∀ u ∈ Icc 0 s, P u}
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hτ⟩, fun u hu ↦ by
      have : u = 0 := le_antisymm hu.2 hu.1
      rwa [this]⟩
    have hS_bdd : BddAbove S := ⟨τ, fun _ hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S := by
      have hS_eq : S = {s ∈ Icc 0 τ | P s} ∩
          ⋂ u ∈ Icc 0 τ, (Icc 0 u ∪ {s ∈ Icc 0 τ | P u}) := by
        ext s
        simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_Icc]
        refine ⟨fun ⟨hs, hall⟩ ↦ ⟨⟨hs, hall s ⟨hs.1, le_rfl⟩⟩, fun u hu ↦ ?_⟩,
          fun ⟨⟨hs, hPs⟩, hinter⟩ ↦ ⟨hs, fun u hu ↦ ?_⟩⟩
        · rcases le_or_gt s u with hsu | hus
          · exact Or.inl ⟨hs.1, hsu⟩
          · exact Or.inr ⟨⟨hs.1, hs.2⟩, hall u ⟨hu.1, hus.le⟩⟩
        · rcases eq_or_lt_of_le hu.2 with rfl | hus
          · exact hPs
          · rcases hinter u ⟨hu.1, le_trans hu.2 hs.2⟩ with hle | ⟨_, hPu⟩
            · linarith [hle.2]
            · exact hPu
      rw [hS_eq]
      refine hP_closed.inter (isClosed_biInter fun u _ ↦ isClosed_Icc.union ?_)
      by_cases hPu : P u
      · have : {s ∈ Icc 0 τ | P u} = Icc 0 τ := by ext s; simp [hPu]
        rw [this]; exact isClosed_Icc
      · have : {s ∈ Icc 0 τ | P u} = ∅ := by ext s; simp [hPu]
        rw [this]; exact isClosed_empty
    let t₁ := sSup S
    have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₁_lt : t₁ < τ := lt_of_le_of_ne ht₁_mem.1.2 fun h_eq ↦
      hnot (ht₁_mem.2 τ ⟨hτ, h_eq.ge⟩)
    have ht₁0 : 0 ≤ t₁ := ht₁_mem.1.1
    have hPt₁ : P t₁ := ht₁_mem.2 t₁ ⟨ht₁0, le_rfl⟩
    have hev : ∀ᶠ s in 𝓝 t₁, 1 < headway 1 xLead x s :=
      ((hsol.hasDerivAt_headway ht₁0).continuousAt).eventually
        (Ioi_mem_nhds (by linarith [hPt₁.1]))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ₀, hδ₀, hball⟩ := hev
    set δ := min (δ₀ / 2) (τ - t₁)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (sub_pos.mpr ht₁_lt)
    have hδτ : t₁ + δ ≤ τ := by linarith [min_le_right (δ₀ / 2) (τ - t₁)]
    have hh_gt1 : ∀ s ∈ Icc t₁ (t₁ + δ), 1 < headway 1 xLead x s := by
      intro s hs
      have hdist : dist s t₁ < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, min_le_left (δ₀ / 2) (τ - t₁)]
      exact hball hdist
    have hdV_eq : ∀ s ∈ Icc t₁ (t₁ + δ),
        V.derivFun (headway 1 xLead x s) = 4 / headway 1 xLead x s ^ 2 := by
      intro s hs
      have h1 := hh_gt1 s hs
      change (if headway 1 xLead x s ≤ 1 then 4 else 4 * 1 ^ 2 / headway 1 xLead x s ^ 2) = _
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h1)]
      ring
    let W : ℝ → ℝ := fun s ↦ (v s - V (headway 1 xLead x s)) ^ 2
    have hW_deriv : ∀ s ∈ Icc t₁ (t₁ + δ), HasDerivAt W (-2 * W s) s := by
      intro s hs
      have hs0 : 0 ≤ s := le_trans ht₁0 hs.1
      have hd1 := (hsol.hasDerivAt_v hs0).sub (hV_deriv s hs0)
      have hd2 := hd1.pow 2
      convert hd2 using 1
      dsimp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, W]
      simp only [bandoAcc_apply, headway_apply] at hdV_eq ⊢
      rw [hdV_eq s hs]
      ring
    have hv_eq_V : ∀ s ∈ Icc t₁ (t₁ + δ), v s = V (headway 1 xLead x s) := by
      intro s hs
      have hgr := gronwall_exp_le (K := 0) hs.1
        (fun u hu ↦ hW_deriv u ⟨hu.1, le_trans hu.2 hs.2⟩)
        fun u hu ↦ by
          have : 0 ≤ W u := sq_nonneg _
          linarith
      have hW0 : W t₁ = 0 := by
        dsimp [W]
        rw [hPt₁.2.1]
        simp [headway_apply]
      rw [hW0, zero_mul] at hgr
      have hsq : (v s - V (headway 1 xLead x s)) ^ 2 ≤ 0 := hgr
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    have hv_le7 : ∀ s ∈ Icc t₁ (t₁ + δ), v s ≤ 7 := by
      refine barrier_le_of_derivWithin_nonpos
        (f' := fun s ↦ bandoAcc 1 4 V (xLead s - x s - 1) (v s) 7)
        (hv_cont.mono ((Icc_subset_Icc_left ht₁0).trans Icc_subset_Ici_self))
        hPt₁.2.2 ?_
      intro s hs hgt
      have hs_mem : s ∈ Icc t₁ (t₁ + δ) := ⟨hs.1.le, hs.2⟩
      have hs0 : 0 ≤ s := le_trans ht₁0 hs.1.le
      refine ⟨(hsol.hasDerivAt_v hs0).hasDerivWithinAt, ?_⟩
      simp only [bandoAcc_apply]
      have hveq : v s = V (xLead s - x s - 1) := by
        simpa [headway_apply] using hv_eq_V s hs_mem
      rw [← hveq, sub_self, mul_zero, zero_add]
      have hdiv_nonpos : (7 - v s) / (xLead s - x s - 1) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      nlinarith
    have hh_ge2 : ∀ s ∈ Icc t₁ (t₁ + δ), 2 ≤ headway 1 xLead x s := by
      have hh_mono : MonotoneOn (headway 1 xLead x) (Icc t₁ (t₁ + δ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ (t₁ + δ))
          (hh_cont.mono ((Icc_subset_Icc_left ht₁0).trans Icc_subset_Ici_self))
          (fun s hs ↦ (hsol.hasDerivAt_headway
            (le_trans ht₁0 (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
          fun s hs ↦ ?_
        have hs_mem := interior_subset hs
        rw [(hsol.hasDerivAt_headway (le_trans ht₁0 hs_mem.1)).deriv]
        linarith [hv_le7 s hs_mem]
      intro s hs
      exact le_trans hPt₁.1 (hh_mono ⟨le_rfl, le_add_of_nonneg_right hδ_pos.le⟩ hs hs.1)
    have hmem_new : t₁ + δ ∈ S := by
      refine ⟨⟨by linarith, hδτ⟩, fun u hu ↦ ?_⟩
      rcases le_or_gt u t₁ with hle | hgt
      · exact ht₁_mem.2 u ⟨hu.1, hle⟩
      · exact ⟨hh_ge2 u ⟨hgt.le, hu.2⟩, hv_eq_V u ⟨hgt.le, hu.2⟩, hv_le7 u ⟨hgt.le, hu.2⟩⟩
    have := le_csSup hS_bdd hmem_new
    linarith
  have hv_lt7 : ∀ t : ℝ, 0 ≤ t → v t < 7 := by
    intro t ht
    have hgr := gronwall_exp_le (f := fun s ↦ -(7 - v s))
      (f' := fun s ↦ bandoAcc 1 4 V (xLead s - x s - 1) (v s) 7) (K := -1) ht
      (fun s hs ↦ by
        convert ((hsol.hasDerivAt_v hs.1).const_sub 7).neg using 1
        ring)
      fun s hs ↦ by
        have hs0 : 0 ≤ s := hs.1
        obtain ⟨hh_s, hv_eq_s, hv_le_s⟩ := hP_all s hs0
        simp only [bandoAcc_apply, headway_apply] at hh_s hv_eq_s ⊢
        rw [← hv_eq_s, sub_self, mul_zero, zero_add]
        have hsq_ge : (4 : ℝ) ≤ (xLead s - x s - 1) ^ 2 := by nlinarith
        have hdiv : (7 - v s) / (xLead s - x s - 1) ^ 2 ≤ (7 - v s) / 4 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hsq_ge
        linarith
    rw [sub_zero, hsol.v_zero] at hgr
    have hexp_pos : 0 < Real.exp (-1 * t) := Real.exp_pos _
    linarith
  refine ⟨V, 1, 4, 1, 7, 3, 0, 6, xLead, x, v, zero_lt_one, by norm_num, zero_lt_one,
    hvStar_ioo, by norm_num, ?_, by norm_num, hbeta_all, hsol, ?_⟩
  · norm_num [hV2]
  · intro t ht
    obtain ⟨_, hv_eq, _⟩ := hP_all t ht
    have hlt := hv_lt7 t ht
    refine ⟨hv_eq, hlt, ?_, ?_, ?_⟩
    · intro hA; linarith [hA.2]
    · intro hD; linarith [hD.1]
    · intro hEq; linarith [hEq.1]

end Papers.arxiv_2603_00300
