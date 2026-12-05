module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, William Kyle Barker, "The
   traveling wave solutions of the 1D hyperbolic Keller-Segel equations", arXiv:2608.12226,
   https://arxiv.org/abs/2608.12226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12226.Defs
public import Papers.arxiv_2608_12226.VacuumJumps
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Right-Going Continuous Traveling Wave Solutions with Vacuum Left Far Field ($c > 0$)

Formalization of Section 4.2.1 (`subsubsec:rg-continous-tw`) of Liu and Barker
(`arXiv:2608.12226`): global active-region ODE analysis, exponential asymptotics, and continuous
right-going traveling semi-waves. The single-jump right-going family and jump exclusions
(Section 4.2.2) live in `Papers.arxiv_2608_12226.VacuumRightGoingJump`.

## Main declarations

- `rightActiveVF`, `locallyLipschitzOn_rightActiveVF`: the active-region ODE vector field
  $(S, Y) \mapsto (Y, S - 1 + c / Y)$ and its local Lipschitz regularity on $\{Y > 0\}$.
- `lm_S_Y_cnt_global`: Lemma `lm:S-Y-cnt-global` (global existence, uniqueness, strict
  monotonicity, and explicit bounds `cnt-tw-013`–`cnt-tw-015` on $[0, \infty)$).
- `rightActiveS`, `rightActiveY`: canonical global solution $(S_c, Y_c)$ of
  `sys:S-Y`–`cnt-S-Y-initial` on $[0, \infty)$ with specification lemmas.
- `lm_asymptotic_S_Y_cnt`: Lemma `lm:asymptotic-S-Y-cnt` (`cnt-tw-016`–`cnt-tw-023`).
- `rightContSigma`, `rightContS`, `prop_rightGoing_continuous_tw`: Proposition `prop:tw-cnt`.

## Source correspondence

`main.tex` (`arXiv:2608.12226`), Section 4.2.1 (`prop:tw-cnt`, `sys:S-Y`, `cnt-S-Y-initial`,
`lm:S-Y-cnt-global`, `lm:asymptotic-S-Y-cnt`). All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2608_12226

open Filter Set Topology

/-! ### Piecewise gluing and calculus helpers -/

/-- Gluing two functions continuously across a matching threshold `a`. -/
private lemma continuous_ite_le {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Iic a)) (hg : ContinuousOn g (Ici a)) (hmatch : f a = g a) :
    Continuous (fun ξ ↦ if ξ ≤ a then f ξ else g ξ) := by
  let h : ℝ → ℝ := fun ξ ↦ if ξ ≤ a then f ξ else g ξ
  have hL : EqOn h f (Iic a) := fun ξ hξ ↦ ite_eq_left hξ
  have hR : EqOn h g (Ici a) := fun ξ hξ ↦
    (eq_or_lt_of_le hξ).elim (fun h1 ↦ by simp [h, ← h1, hmatch]) (fun h1 ↦ ite_eq_right h1.not_ge)
  rw [continuous_iff_continuousAt]; intro ξ
  rcases lt_trichotomy ξ a with hlt | rfl | hgt
  · exact ((hf ξ hlt.le).continuousAt (Iic_mem_nhds hlt)).congr
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio a, Iio_mem_nhds hlt, fun y hy ↦ (hL hy.le).symm⟩)
  · simpa only [Iic_union_Ici, continuousWithinAt_univ] using
      ((hf ξ le_rfl).congr hL (hL le_rfl)).union ((hg ξ le_rfl).congr hR (hR le_rfl))
  · exact ((hg ξ hgt.le).continuousAt (Ici_mem_nhds hgt)).congr
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi a, Ioi_mem_nhds hgt, fun y hy ↦ (hR hy.le).symm⟩)

/-- Gluing left and right derivatives at a matching threshold `a`. -/
private lemma hasDerivAt_ite_le {f g : ℝ → ℝ} {a d : ℝ} (hmatch : f a = g a)
    (hf : HasDerivWithinAt f d (Iic a) a) (hg : HasDerivWithinAt g d (Ici a) a) :
    HasDerivAt (fun ξ ↦ if ξ ≤ a then f ξ else g ξ) d a := by
  let h : ℝ → ℝ := fun ξ ↦ if ξ ≤ a then f ξ else g ξ
  have hL : EqOn h f (Iic a) := fun ξ hξ ↦ ite_eq_left hξ
  have hR : EqOn h g (Ici a) := fun ξ hξ ↦
    (eq_or_lt_of_le hξ).elim (fun h1 ↦ by simp [h, ← h1, hmatch]) (fun h1 ↦ ite_eq_right h1.not_ge)
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using
    (hf.congr hL (hL le_rfl)).union (hg.congr hR (hR le_rfl))

/-- `MonotoneOn` on `[0, ∞)` from a nonnegative interior `HasDerivAt`. -/
private lemma mono_Ici_of_hasDerivAt {f f' : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t > 0, HasDerivAt f (f' t) t) (hnn : ∀ t > 0, 0 ≤ f' t) : MonotoneOn f (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) hc
    (fun t ht ↦ by rw [interior_Ici] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; rw [(hd t ht).deriv]; exact hnn t ht)

/-- `AntitoneOn` on `[a, b]` from a nonpositive interior `HasDerivAt`. -/
private lemma anti_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hnp : ∀ t ∈ Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; rw [(hd t ht).deriv]; exact hnp t ht)

/-- `StrictMonoOn` on `[a, b]` from a strictly positive interior `HasDerivAt`. -/
private lemma strictMono_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < f' t) :
    StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun t ht ↦ by
    rw [interior_Icc] at ht; rw [(hd t ht).deriv]; exact hpos t ht

/-! ### Active-region ODE vector field and Lemma `lm:S-Y-cnt-global` -/

/-- Autonomous vector field of the right-going active-region ODE system (`sys:S-Y`):
$(S, Y) \mapsto (Y, S - 1 + c / Y)$. -/
noncomputable def rightActiveVF (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, p.1 - 1 + c / p.2)

/-- Definitional expansion of `rightActiveVF`. -/
theorem rightActiveVF_def (c : ℝ) :
    rightActiveVF c = fun p : ℝ × ℝ ↦ (p.2, p.1 - 1 + c / p.2) := rfl

/-- Pointwise evaluation of `rightActiveVF`. -/
@[simp]
theorem rightActiveVF_apply (c : ℝ) (p : ℝ × ℝ) :
    rightActiveVF c p = (p.2, p.1 - 1 + c / p.2) := rfl

/-- Local Lipschitz continuity of `rightActiveVF c` on the open upper half-plane $\{Y > 0\}$. -/
theorem locallyLipschitzOn_rightActiveVF (c : ℝ) :
    LocallyLipschitzOn {p : ℝ × ℝ | 0 < p.2} (rightActiveVF c) := by
  intro p hp
  let r : ℝ := p.2 / 2
  have hr : 0 < r := half_pos hp
  let K : NNReal := ⟨1 + |c| / r ^ 2, by positivity⟩
  refine ⟨K, Metric.closedBall p r, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p hr),
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have hge : ∀ q ∈ Metric.closedBall p r, r ≤ q.2 := fun q hq ↦ by
    have h2 := Metric.mem_closedBall.mp hq
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h2
    dsimp only [r] at h2 ⊢; linarith [(abs_le.mp h2.2).1]
  have ha_pos : 0 < a.2 := hr.trans_le (hge a ha)
  have hb_pos : 0 < b.2 := hr.trans_le (hge b hb)
  have hprod : r ^ 2 ≤ a.2 * b.2 := by nlinarith [hge a ha, hge b hb]
  have hd1 : |a.1 - b.1| ≤ dist a b := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |a.2 - b.2| ≤ dist a b := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have hK1 : (1 : ℝ) ≤ K := by
    change 1 ≤ 1 + |c| / r ^ 2; linarith [div_nonneg (abs_nonneg c) (sq_nonneg r)]
  rw [Prod.dist_eq, max_le_iff]
  simp only [rightActiveVF_apply, Real.dist_eq]
  refine ⟨hd2.trans (by nlinarith [dist_nonneg (x := a) (y := b)]), ?_⟩
  have hdiff : (a.1 - 1 + c / a.2) - (b.1 - 1 + c / b.2) =
      (a.1 - b.1) + c * (b.2 - a.2) / (a.2 * b.2) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  rw [hdiff]
  have hdiv : |c| / (a.2 * b.2) ≤ |c| / r ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg c) (sq_pos_of_pos hr) hprod
  calc |(a.1 - b.1) + c * (b.2 - a.2) / (a.2 * b.2)|
      ≤ |a.1 - b.1| + |c * (b.2 - a.2) / (a.2 * b.2)| := abs_add_le _ _
    _ = |a.1 - b.1| + |c| / (a.2 * b.2) * |a.2 - b.2| := by
        rw [abs_div, abs_mul, abs_sub_comm b.2 a.2, abs_of_pos (mul_pos ha_pos hb_pos),
          div_mul_eq_mul_div]
    _ ≤ dist a b + |c| / r ^ 2 * dist a b := by gcongr
    _ = (K : ℝ) * dist a b := by
        change dist a b + |c| / r ^ 2 * dist a b = (1 + |c| / r ^ 2) * dist a b; ring

/-- A priori monotonicity and explicit bounds (`cnt-tw-013`–`cnt-tw-015`) on any half-open forward
ODE solution of `rightActiveVF c` on `[0, T)` starting at `(c, c)`. -/
private lemma rightActive_bounds_Ico {c T : ℝ} {x : ℝ → ℝ × ℝ} (hc : 0 < c)
    (hx : ODE.IsForwardODESolIco (rightActiveVF c) {p : ℝ × ℝ | 0 < p.2} (c, c) T x) :
    let S : ℝ → ℝ := fun ξ ↦ (x ξ).1
    let Y : ℝ → ℝ := fun ξ ↦ (x ξ).2
    StrictMonoOn S (Ico 0 T) ∧ StrictMonoOn Y (Ico 0 T) ∧
      (∀ ξ ∈ Ioo 0 T, c < S ξ ∧ c < Y ξ ∧ S ξ + Y ξ ≤ 2 * c * Real.exp ξ) ∧
      (∀ ξ ∈ Ioo 0 T, c * Real.exp (-ξ / c) < S ξ - 1 + c / Y ξ) ∧
      (∀ ξ ∈ Ioo 0 T, c + c ^ 2 * (1 - Real.exp (-ξ / c)) < Y ξ) := by
  intro S Y
  let Z : ℝ → ℝ := fun ξ ↦ S ξ - 1 + c / Y ξ
  let g : ℝ → ℝ := fun ξ ↦ c / (Y ξ) ^ 2
  have hS0 : S 0 = c := congrArg Prod.fst hx.apply_zero
  have hY0 : Y 0 = c := congrArg Prod.snd hx.apply_zero
  have hYpos : ∀ ξ ∈ Ico 0 T, 0 < Y ξ := fun ξ hξ ↦ hx.mem_domain hξ
  have hS_dw : ∀ ξ ∈ Ico 0 T, HasDerivWithinAt S (Y ξ) (Ico 0 T) ξ := fun ξ hξ ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt ξ (hx.hasDerivWithinAt hξ)
  have hY_dw : ∀ ξ ∈ Ico 0 T, HasDerivWithinAt Y (Z ξ) (Ico 0 T) ξ := fun ξ hξ ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt ξ (hx.hasDerivWithinAt hξ)
  have hS_d : ∀ ξ ∈ Ioo 0 T, HasDerivAt S (Y ξ) ξ := fun ξ hξ ↦
    (hS_dw ξ (Ioo_subset_Ico_self hξ)).hasDerivAt (Ico_mem_nhds hξ.1 hξ.2)
  have hY_d : ∀ ξ ∈ Ioo 0 T, HasDerivAt Y (Z ξ) ξ := fun ξ hξ ↦
    (hY_dw ξ (Ioo_subset_Ico_self hξ)).hasDerivAt (Ico_mem_nhds hξ.1 hξ.2)
  have hS_cont : ContinuousOn S (Ico 0 T) := fun ξ hξ ↦ (hS_dw ξ hξ).continuousWithinAt
  have hY_cont : ContinuousOn Y (Ico 0 T) := fun ξ hξ ↦ (hY_dw ξ hξ).continuousWithinAt
  have hZ_cont : ContinuousOn Z (Ico 0 T) :=
    (hS_cont.sub continuousOn_const).add
      (continuousOn_const.div hY_cont fun ξ hξ ↦ (hYpos ξ hξ).ne')
  have hg_cont : ContinuousOn g (Ico 0 T) :=
    continuousOn_const.div (hY_cont.pow 2) fun ξ hξ ↦ pow_ne_zero 2 (hYpos ξ hξ).ne'
  have hZ_d : ∀ ξ ∈ Ioo 0 T, HasDerivAt Z (Y ξ - g ξ * Z ξ) ξ := fun ξ hξ ↦
    (((hS_d ξ hξ).sub_const 1).add ((hasDerivAt_const ξ c).div (hY_d ξ hξ)
      (hYpos ξ (Ioo_subset_Ico_self hξ)).ne')).congr_deriv (by dsimp [g]; ring)
  have hZ0 : Z 0 = c := by dsimp [Z]; rw [hS0, hY0, div_self hc.ne']; ring
  -- Integrating factor E(ξ) = exp (∫_0^ξ c / Y(s)^2 ds) makes E(ξ) * Z(ξ) strictly increasing
  have hEZ_gt : ∀ b ∈ Ioo 0 T, c < Real.exp (∫ s in (0 : ℝ)..b, g s) * Z b := fun b hb ↦ by
    have hsub : Icc 0 b ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hb.2⟩
    have hg_Icc : ContinuousOn g (Icc 0 b) := hg_cont.mono hsub
    let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
    let F : ℝ → ℝ := fun t ↦ Real.exp (A t) * Z t
    have hA_cont : ContinuousOn A (Icc 0 b) :=
      uIcc_of_le hb.1.le ▸ intervalIntegral.continuousOn_primitive_interval'
        (hg_Icc.intervalIntegrable_of_Icc hb.1.le) left_mem_uIcc
    have hF_mono : StrictMonoOn F (Icc 0 b) :=
      strictMono_Icc_of_hasDerivAt
        ((Real.continuous_exp.comp_continuousOn hA_cont).mul (hZ_cont.mono hsub))
        (fun t ht ↦ by
          have ht_ioo : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hb.2⟩
          have hA_d : HasDerivAt A (g t) t := intervalIntegral.integral_hasDerivAt_right
            ((hg_Icc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
            ((hg_cont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo t ht_ioo)
            ((hg_cont.mono Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds ht_ioo))
          exact ((hA_d.exp).mul (hZ_d t ht_ioo)).congr_deriv (by ring))
        (fun t ht ↦ mul_pos (Real.exp_pos _) (hYpos t ⟨ht.1.le, ht.2.trans hb.2⟩))
    simpa [F, A, hZ0] using hF_mono ⟨le_rfl, hb.1.le⟩ ⟨hb.1.le, le_rfl⟩ hb.1
  have hZpos : ∀ ξ ∈ Ioo 0 T, 0 < Z ξ := fun ξ hξ ↦
    pos_of_mul_pos_right (hc.trans (hEZ_gt ξ hξ)) (Real.exp_pos _).le
  have hY_mono : StrictMonoOn Y (Ico 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 T) hY_cont fun t ht ↦ by
      rw [interior_Ico] at ht; rw [(hY_d t ht).deriv]; exact hZpos t ht
  have hS_mono : StrictMonoOn S (Ico 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 T) hS_cont fun t ht ↦ by
      rw [interior_Ico] at ht; rw [(hS_d t ht).deriv]; exact hYpos t (Ioo_subset_Ico_self ht)
  have hY_ge : ∀ ξ ∈ Ico 0 T, c ≤ Y ξ := fun ξ hξ ↦
    hY0 ▸ hY_mono.monotoneOn ⟨le_rfl, hx.pos⟩ hξ hξ.1
  have hZ_lower : ∀ ξ ∈ Ioo 0 T, c * Real.exp (-ξ / c) < Z ξ := fun ξ hξ ↦ by
    have hsub : Icc 0 ξ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hξ.2⟩
    have hA_le : (∫ s in (0 : ℝ)..ξ, g s) ≤ ξ / c := by
      have h1 : (∫ s in (0 : ℝ)..ξ, g s) ≤ ∫ _ in (0 : ℝ)..ξ, (1 / c : ℝ) :=
        intervalIntegral.integral_mono_on hξ.1.le
          ((hg_cont.mono hsub).intervalIntegrable_of_Icc hξ.1.le) intervalIntegrable_const
          fun s hs ↦ by
            have hYs : c ≤ Y s := hY_ge s (hsub hs)
            calc c / (Y s) ^ 2 ≤ c / c ^ 2 :=
                  div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hc) (by nlinarith)
              _ = 1 / c := by field_simp [hc.ne']
      simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv] using h1
    have hmul : c < Real.exp (ξ / c) * Z ξ :=
      (hEZ_gt ξ hξ).trans_le (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hA_le)
        (hZpos ξ hξ).le)
    have hmul2 := mul_lt_mul_of_pos_left hmul (Real.exp_pos (-ξ / c))
    have hcan : Real.exp (-ξ / c) * Real.exp (ξ / c) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    linarith [show Real.exp (-ξ / c) * (Real.exp (ξ / c) * Z ξ) = Z ξ by
      rw [← mul_assoc, hcan, one_mul]]
  have hY_lower : ∀ ξ ∈ Ioo 0 T, c + c ^ 2 * (1 - Real.exp (-ξ / c)) < Y ξ := fun ξ hξ ↦ by
    let G : ℝ → ℝ := fun t ↦ Y t - (c + c ^ 2 * (1 - Real.exp (-t / c)))
    have hsub : Icc 0 ξ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hξ.2⟩
    have hG_mono := strictMono_Icc_of_hasDerivAt (f := G)
      ((hY_cont.mono hsub).sub (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.sub (Real.continuous_exp.comp
          (continuous_neg.div_const c)).continuousOn))))
      (fun t ht ↦ (hY_d t ⟨ht.1, ht.2.trans hξ.2⟩).sub
        (((((hasDerivAt_neg t).div_const c).exp.const_sub 1).const_mul (c ^ 2)).const_add c
          |>.congr_deriv (by field_simp [hc.ne'])))
      (fun t ht ↦ sub_pos.mpr (hZ_lower t ⟨ht.1, ht.2.trans hξ.2⟩))
    have hGξ : 0 < G ξ := (by simp [G, hY0] : G 0 = 0) ▸
      hG_mono ⟨le_rfl, hξ.1.le⟩ ⟨hξ.1.le, le_rfl⟩ hξ.1
    dsimp [G] at hGξ; linarith
  have hsum_le : ∀ ξ ∈ Ioo 0 T, S ξ + Y ξ ≤ 2 * c * Real.exp ξ := fun ξ hξ ↦ by
    let H : ℝ → ℝ := fun t ↦ Real.exp (-t) * (S t + Y t)
    have hsub : Icc 0 ξ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hξ.2⟩
    have hH_anti := anti_Icc_of_hasDerivAt (f := H)
      ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        ((hS_cont.mono hsub).add (hY_cont.mono hsub)))
      (fun t ht ↦ (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul
        ((hS_d t ⟨ht.1, ht.2.trans hξ.2⟩).add (hY_d t ⟨ht.1, ht.2.trans hξ.2⟩))).congr_deriv
          (by dsimp only [Z, Pi.add_apply, Function.comp_def]; ring))
      (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr
        ((div_le_one (hYpos t ⟨ht.1.le, ht.2.trans hξ.2⟩)).mpr
          (hY_ge t ⟨ht.1.le, ht.2.trans hξ.2⟩))))
    have hHξ : H ξ ≤ 2 * c := (by simp [H, hS0, hY0]; ring : H 0 = 2 * c) ▸
      hH_anti ⟨le_rfl, hξ.1.le⟩ ⟨hξ.1.le, le_rfl⟩ hξ.1.le
    have hmul := mul_le_mul_of_nonneg_left hHξ (Real.exp_pos ξ).le
    have hcan : Real.exp ξ * H ξ = S ξ + Y ξ := by
      dsimp [H]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  exact ⟨hS_mono, hY_mono, fun ξ hξ ↦
    ⟨hS0 ▸ hS_mono ⟨le_rfl, hx.pos⟩ (Ioo_subset_Ico_self hξ) hξ.1,
      hY0 ▸ hY_mono ⟨le_rfl, hx.pos⟩ (Ioo_subset_Ico_self hξ) hξ.1, hsum_le ξ hξ⟩,
    hZ_lower, hY_lower⟩

/-- Any global solution `(S', Y')` of `rightActiveVF c` on `[0, ∞)` starting at `(A, A)`
($0 < c \le A$) with a priori barrier $Y \ge c$ on half-open intervals stays strictly positive. -/
theorem rightActive_pos_of_Ici_sol {c A : ℝ} {S' Y' : ℝ → ℝ} (hc : 0 < c) (hA : c ≤ A)
    (hS0 : S' 0 = A) (hY0 : Y' 0 = A)
    (hode : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S' (Y' ξ) (Ici 0) ξ ∧
      HasDerivWithinAt Y' (S' ξ - 1 + c / Y' ξ) (Ici 0) ξ)
    (hge : ∀ {T : ℝ} {x : ℝ → ℝ × ℝ},
      ODE.IsForwardODESolIco (rightActiveVF c) {p : ℝ × ℝ | 0 < p.2} (A, A) T x →
      ∀ t ∈ Ioo 0 T, c ≤ (x t).2) :
    ∀ ξ ∈ Ici (0 : ℝ), 0 < Y' ξ := by
  intro ξ hξ; by_contra hle; push Not at hle
  let B : Set ℝ := {t ∈ Ici (0 : ℝ) | Y' t ≤ 0}
  have hBne : B.Nonempty := ⟨ξ, hξ, hle⟩
  have hBbdd : BddBelow B := ⟨0, fun t ht ↦ ht.1⟩
  let T : ℝ := sInf B
  have hT_nonneg : 0 ≤ T := le_csInf hBne fun t ht ↦ ht.1
  have hY_cont : ContinuousOn Y' (Ici 0) := fun t ht ↦ (hode t ht).2.continuousWithinAt
  have hYT_le : Y' T ≤ 0 := by
    by_contra hpos; push Not at hpos
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hY_cont T hT_nonneg).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hpos))
    obtain ⟨t, htB, htlt⟩ := Real.lt_sInf_add_pos hBne hε
    have ht_dist : t ∈ Metric.ball T ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hBbdd htB))]
      linarith
    linarith [show 0 < Y' t from hball ⟨ht_dist, htB.1⟩, htB.2]
  have hT_pos : 0 < T := lt_of_le_of_ne hT_nonneg fun h0 ↦ by rw [← h0, hY0] at hYT_le; linarith
  have hsol_ico : ODE.IsForwardODESolIco (rightActiveVF c) {p : ℝ × ℝ | 0 < p.2} (A, A) T
      (fun t ↦ (S' t, Y' t)) :=
    ⟨hT_pos, Prod.ext hS0 hY0, fun t ht ↦ by
      by_contra hnt; change ¬ (0 < Y' t) at hnt; push Not at hnt
      exact not_lt_of_ge (csInf_le hBbdd ⟨ht.1, hnt⟩) ht.2,
      fun t ht ↦ ((hode t ht.1).1.prodMk (hode t ht.1).2).mono Ico_subset_Ici_self⟩
  have : (𝓝[Ioo 0 T] T).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hT_pos]; infer_instance
  have hYT_ge : c ≤ Y' T := ge_of_tendsto
    ((hY_cont T hT_nonneg).mono_left (nhdsWithin_mono T fun t (ht : t ∈ Ioo 0 T) ↦ ht.1.le))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hge hsol_ico t ht)
  linarith

/-- Global existence, uniqueness, strict monotonicity, and explicit bounds for the right-going
active-region IVP with $c > 0$: $(S_c, Y_c)$ solves $S_c' = Y_c$ and $Y_c' = S_c - 1 + c / Y_c$
on $[0, \infty)$ with $S_c(0) = Y_c(0) = c$, $S_c(\xi), Y_c(\xi) > c$,
$S_c(\xi) + Y_c(\xi) \le 2 c e^\xi$, $\partial_\xi Y_c(\xi) > c e^{-\xi/c}$,
$Y_c(\xi) > c + c^2(1 - e^{-\xi/c})$, and $0 < 1 - c / Y_c(\xi) < 1$ strictly increasing on
$[0, \infty)$. -/
theorem lm_S_Y_cnt_global {c : ℝ} (hc : 0 < c) :
    ∃ S_c Y_c : ℝ → ℝ,
      S_c 0 = c ∧ Y_c 0 = c ∧
      (∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S_c (Y_c ξ) (Ici 0) ξ ∧
        HasDerivWithinAt Y_c (S_c ξ - 1 + c / Y_c ξ) (Ici 0) ξ) ∧
      (∀ ξ > 0, HasDerivAt S_c (Y_c ξ) ξ ∧ HasDerivAt Y_c (S_c ξ - 1 + c / Y_c ξ) ξ) ∧
      (∀ ξ > 0, c < S_c ξ ∧ c < Y_c ξ ∧ S_c ξ + Y_c ξ ≤ 2 * c * Real.exp ξ) ∧
      (∀ ξ > 0, c * Real.exp (-ξ / c) < S_c ξ - 1 + c / Y_c ξ) ∧
      (∀ ξ > 0, c + c ^ 2 * (1 - Real.exp (-ξ / c)) < Y_c ξ) ∧
      StrictMonoOn S_c (Ici 0) ∧ StrictMonoOn Y_c (Ici 0) ∧
      (∀ ξ > 0, 0 < 1 - c / Y_c ξ ∧ 1 - c / Y_c ξ < 1) ∧
      StrictMonoOn (fun ξ ↦ 1 - c / Y_c ξ) (Ici 0) ∧
      (∀ S' Y' : ℝ → ℝ, S' 0 = c → Y' 0 = c →
        (∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S' (Y' ξ) (Ici 0) ξ ∧
          HasDerivWithinAt Y' (S' ξ - 1 + c / Y' ξ) (Ici 0) ξ) →
        ∀ ξ ∈ Ici (0 : ℝ), S' ξ = S_c ξ ∧ Y' ξ = Y_c ξ) := by
  let Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2}
  rcases ODE.exists_globalForwardODESol_or_compact_exit
      (isOpen_lt continuous_const continuous_snd) (locallyLipschitzOn_rightActiveVF c)
      (show (c, c) ∈ Ω from hc) with
    ⟨x, hx, huniq⟩ | ⟨T_max, hT_pos, x, _, hx, _, hexit⟩
  · let S_c : ℝ → ℝ := fun ξ ↦ (x ξ).1
    let Y_c : ℝ → ℝ := fun ξ ↦ (x ξ).2
    have hS0 : S_c 0 = c := congrArg Prod.fst hx.apply_zero
    have hY0 : Y_c 0 = c := congrArg Prod.snd hx.apply_zero
    have hdw : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S_c (Y_c ξ) (Ici 0) ξ ∧
        HasDerivWithinAt Y_c (S_c ξ - 1 + c / Y_c ξ) (Ici 0) ξ := fun ξ hξ ↦
      ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt ξ
          (hx.hasDerivWithinAt hξ),
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt ξ
          (hx.hasDerivWithinAt hξ)⟩
    let hico := fun (T : ℝ) (hT : 0 < T) ↦ rightActive_bounds_Ico hc (hx.restrict_Ico hT)
    have hbounds : ∀ ξ > 0, c < S_c ξ ∧ c < Y_c ξ ∧ S_c ξ + Y_c ξ ≤ 2 * c * Real.exp ξ :=
      fun ξ hξ ↦ (hico (ξ + 1) (by linarith)).2.2.1 ξ ⟨hξ, lt_add_one ξ⟩
    have hY_mono : StrictMonoOn Y_c (Ici 0) := fun a ha b hb hab ↦
      (hico (b + 1) (add_pos_of_nonneg_of_pos (mem_Ici.mp hb) zero_lt_one)).2.1
        ⟨ha, by linarith⟩ ⟨hb, lt_add_one b⟩ hab
    refine ⟨S_c, Y_c, hS0, hY0, hdw,
      fun ξ hξ ↦ ⟨(hdw ξ hξ.le).1.hasDerivAt (Ici_mem_nhds hξ),
        (hdw ξ hξ.le).2.hasDerivAt (Ici_mem_nhds hξ)⟩,
      hbounds,
      fun ξ hξ ↦ (hico (ξ + 1) (by linarith)).2.2.2.1 ξ ⟨hξ, lt_add_one ξ⟩,
      fun ξ hξ ↦ (hico (ξ + 1) (by linarith)).2.2.2.2 ξ ⟨hξ, lt_add_one ξ⟩,
      fun a ha b hb hab ↦
        (hico (b + 1) (add_pos_of_nonneg_of_pos (mem_Ici.mp hb) zero_lt_one)).1
          ⟨ha, by linarith⟩ ⟨hb, lt_add_one b⟩ hab,
      hY_mono,
      fun ξ hξ ↦ ⟨sub_pos.mpr ((div_lt_one (hc.trans (hbounds ξ hξ).2.1)).mpr (hbounds ξ hξ).2.1),
        sub_lt_self 1 (div_pos hc (hc.trans (hbounds ξ hξ).2.1))⟩,
      fun a ha b hb hab ↦ sub_lt_sub_left (div_lt_div_of_pos_left hc
        (hc.trans_le (hY0 ▸ hY_mono.monotoneOn le_rfl ha ha)) (hY_mono ha hb hab)) 1,
      fun S' Y' hS'0 hY'0 hode' ξ hξ ↦ ?_⟩
    have hy : ODE.IsGlobalForwardODESol (rightActiveVF c) Ω (c, c) (fun t ↦ (S' t, Y' t)) :=
      ⟨Prod.ext hS'0 hY'0, rightActive_pos_of_Ici_sol hc le_rfl hS'0 hY'0 hode'
        (fun hsol t ht ↦ ((rightActive_bounds_Ico hc hsol).2.2.1 t ht).2.1.le),
        fun t ht ↦ (hode' t ht).1.prodMk (hode' t ht).2⟩
    exact ⟨congrArg Prod.fst (huniq _ hy hξ), congrArg Prod.snd (huniq _ hy hξ)⟩
  · let M : ℝ := 2 * c * Real.exp T_max
    let K : Set (ℝ × ℝ) := Icc c M ×ˢ Icc c M
    obtain ⟨t₀, ht₀, hout⟩ :=
      hexit K (isCompact_Icc.prod isCompact_Icc) (fun p hp ↦ hc.trans_le hp.2.1)
    have hmem : x t₀ ∈ K := by
      rcases eq_or_lt_of_le ht₀.1 with h0 | hpos
      · have hcM : c ≤ M := by dsimp [M]; nlinarith [Real.one_le_exp hT_pos.le]
        rw [← h0, hx.apply_zero]; exact ⟨⟨le_rfl, hcM⟩, ⟨le_rfl, hcM⟩⟩
      · obtain ⟨hS, hY, hsum⟩ := (rightActive_bounds_Ico hc hx).2.2.1 t₀ ⟨hpos, ht₀.2⟩
        have hexp : 2 * c * Real.exp t₀ ≤ M :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht₀.2.le) (by linarith)
        exact ⟨⟨hS.le, by linarith [hc.trans hY]⟩, ⟨hY.le, by linarith [hc.trans hS]⟩⟩
    exact False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩ hmem)

/-- Canonical global solution $S_c$ of the right-going active-region IVP on $[0, \infty)$ with
$S_c(0) = Y_c(0) = c > 0$. -/
noncomputable def rightActiveS (c : ℝ) : ℝ → ℝ :=
  if hc : 0 < c then (lm_S_Y_cnt_global hc).choose else 0

/-- Canonical global solution $Y_c = \partial_\xi S_c$ of the right-going active-region IVP on
$[0, \infty)$ with $S_c(0) = Y_c(0) = c > 0$. -/
noncomputable def rightActiveY (c : ℝ) : ℝ → ℝ :=
  if hc : 0 < c then (lm_S_Y_cnt_global hc).choose_spec.choose else 0

/-- Initial value $S_c(0) = c$ for `rightActiveS`. -/
theorem rightActiveS_zero {c : ℝ} (hc : 0 < c) : rightActiveS c 0 = c := by
  simp only [rightActiveS, dite_eq_left hc]; exact (lm_S_Y_cnt_global hc).choose_spec.choose_spec.1

/-- Initial value $Y_c(0) = c$ for `rightActiveY`. -/
theorem rightActiveY_zero {c : ℝ} (hc : 0 < c) : rightActiveY c 0 = c := by
  simp only [rightActiveY, dite_eq_left hc]
  exact (lm_S_Y_cnt_global hc).choose_spec.choose_spec.2.1

/-- Forward derivative identity on $[0, \infty)$ for `(rightActiveS c, rightActiveY c)`. -/
theorem rightActive_hasDerivWithinAt {c : ℝ} (hc : 0 < c) {ξ : ℝ} (hξ : ξ ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (rightActiveS c) (rightActiveY c ξ) (Ici 0) ξ ∧
      HasDerivWithinAt (rightActiveY c)
        (rightActiveS c ξ - 1 + c / rightActiveY c ξ) (Ici 0) ξ := by
  simp only [rightActiveS, rightActiveY, dite_eq_left hc]
  exact (lm_S_Y_cnt_global hc).choose_spec.choose_spec.2.2.1 ξ hξ

/-- Classical derivative identity on $(0, \infty)$ for `(rightActiveS c, rightActiveY c)`. -/
theorem rightActive_hasDerivAt {c : ℝ} (hc : 0 < c) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (rightActiveS c) (rightActiveY c ξ) ξ ∧
      HasDerivAt (rightActiveY c) (rightActiveS c ξ - 1 + c / rightActiveY c ξ) ξ := by
  simp only [rightActiveS, rightActiveY, dite_eq_left hc]
  exact (lm_S_Y_cnt_global hc).choose_spec.choose_spec.2.2.2.1 ξ hξ

/-- Explicit bounds $S_c, Y_c > c$ and $S_c + Y_c \le 2 c e^\xi$ for
`(rightActiveS c, rightActiveY c)` on $(0, \infty)$. -/
theorem rightActive_bounds {c : ℝ} (hc : 0 < c) {ξ : ℝ} (hξ : 0 < ξ) :
    c < rightActiveS c ξ ∧ c < rightActiveY c ξ ∧
      rightActiveS c ξ + rightActiveY c ξ ≤ 2 * c * Real.exp ξ := by
  simp only [rightActiveS, rightActiveY, dite_eq_left hc]
  exact (lm_S_Y_cnt_global hc).choose_spec.choose_spec.2.2.2.2.1 ξ hξ

/-- Lower bounds on $\partial_\xi Y_c$ and $Y_c$ for $\xi > 0$. -/
theorem rightActive_lower_bounds {c : ℝ} (hc : 0 < c) {ξ : ℝ} (hξ : 0 < ξ) :
    c * Real.exp (-ξ / c) < rightActiveS c ξ - 1 + c / rightActiveY c ξ ∧
      c + c ^ 2 * (1 - Real.exp (-ξ / c)) < rightActiveY c ξ := by
  simp only [rightActiveS, rightActiveY, dite_eq_left hc]
  have h := (lm_S_Y_cnt_global hc).choose_spec.choose_spec.2.2.2.2.2
  exact ⟨h.1 ξ hξ, h.2.1 ξ hξ⟩

/-- Strict monotonicity of `rightActiveS c`, `rightActiveY c`, and `1 - c / rightActiveY c` on
$[0, \infty)$. -/
theorem rightActive_strictMonoOn {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (rightActiveS c) (Ici 0) ∧ StrictMonoOn (rightActiveY c) (Ici 0) ∧
      StrictMonoOn (fun ξ ↦ 1 - c / rightActiveY c ξ) (Ici 0) := by
  simp only [rightActiveS, rightActiveY, dite_eq_left hc]
  have h := (lm_S_Y_cnt_global hc).choose_spec.choose_spec.2.2.2.2.2.2.2
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

/-- Active density range $0 < 1 - c / Y_c(\xi) < 1$ for $\xi > 0$. -/
theorem rightActive_sigma_bounds {c : ℝ} (hc : 0 < c) {ξ : ℝ} (hξ : 0 < ξ) :
    0 < 1 - c / rightActiveY c ξ ∧ 1 - c / rightActiveY c ξ < 1 := by
  simp only [rightActiveY, dite_eq_left hc]
  exact (lm_S_Y_cnt_global hc).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1 ξ hξ

/-- Global uniqueness of `(rightActiveS c, rightActiveY c)` on $[0, \infty)$. -/
theorem rightActive_unique {c : ℝ} (hc : 0 < c) {S' Y' : ℝ → ℝ}
    (hS0 : S' 0 = c) (hY0 : Y' 0 = c)
    (hode : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S' (Y' ξ) (Ici 0) ξ ∧
      HasDerivWithinAt Y' (S' ξ - 1 + c / Y' ξ) (Ici 0) ξ) :
    ∀ ξ ∈ Ici (0 : ℝ), S' ξ = rightActiveS c ξ ∧ Y' ξ = rightActiveY c ξ := by
  simp only [rightActiveS, rightActiveY, dite_eq_left hc]
  exact (lm_S_Y_cnt_global hc).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2 S' Y' hS0 hY0 hode

/-! ### Asymptotics of the right-going active-region solution -/

/-- Shared asymptotic and exponential-envelope analysis for any global solution `(S_c, Y_c)` of
`rightActiveVF c` on `[0, ∞)` with $S_c(0) = Y_c(0) = A \ge c > 0$, $Y_c > c$ on $(0, \infty)$,
$A + c\xi \le S_c(\xi)$, and $S_c(\xi) + Y_c(\xi) \le 2 A e^\xi$ on $(0, \infty)$. -/
theorem rightActive_asymptotics_of_bounds {c A : ℝ} {S_c Y_c : ℝ → ℝ}
    (hc : 0 < c) (hA : c ≤ A) (hS0 : S_c 0 = A) (hY0 : Y_c 0 = A)
    (hode : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S_c (Y_c ξ) (Ici 0) ξ ∧
      HasDerivWithinAt Y_c (S_c ξ - 1 + c / Y_c ξ) (Ici 0) ξ)
    (hYgt : ∀ ξ > 0, c < Y_c ξ) (hSlin : ∀ ξ ≥ 0, A + c * ξ ≤ S_c ξ)
    (hsum : ∀ ξ > 0, S_c ξ + Y_c ξ ≤ 2 * A * Real.exp ξ) :
    Tendsto S_c atTop atTop ∧ Tendsto Y_c atTop atTop ∧
      Tendsto (fun ξ ↦ 1 - c / Y_c ξ) atTop (𝓝[<] 1) ∧
      Tendsto (fun ξ ↦ 1 - c / Y_c ξ) atTop (𝓝 1) ∧
      (∀ ξ > 0, 0 < S_c ξ - Y_c ξ ∧ S_c ξ - Y_c ξ < 1 ∧ |S_c ξ - 1 - Y_c ξ| ≤ 2) ∧
      ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 2 * A ∧
        ∀ ξ ≥ 0, c₁ * Real.exp ξ ≤ Y_c ξ ∧ Y_c ξ ≤ S_c ξ ∧ S_c ξ ≤ 2 * A * Real.exp ξ ∧
          Y_c ξ ≤ 2 * A * Real.exp ξ := by
  have hS_cont : ContinuousOn S_c (Ici 0) := fun ξ hξ ↦ (hode ξ hξ).1.continuousWithinAt
  have hY_cont : ContinuousOn Y_c (Ici 0) := fun ξ hξ ↦ (hode ξ hξ).2.continuousWithinAt
  have hd : ∀ ξ > 0, HasDerivAt S_c (Y_c ξ) ξ ∧
      HasDerivAt Y_c (S_c ξ - 1 + c / Y_c ξ) ξ := fun ξ hξ ↦
    ⟨(hode ξ hξ.le).1.hasDerivAt (Ici_mem_nhds hξ),
      (hode ξ hξ.le).2.hasDerivAt (Ici_mem_nhds hξ)⟩
  have hYge : ∀ ξ ≥ 0, c ≤ Y_c ξ := fun ξ hξ ↦
    (eq_or_lt_of_le hξ).elim (fun h0 ↦ by rw [← h0, hY0]; exact hA) (fun hpos ↦ (hYgt ξ hpos).le)
  have hdiff_pos : ∀ ξ > 0, 0 < S_c ξ - Y_c ξ := fun ξ hξ ↦ by
    let D₁ : ℝ → ℝ := fun t ↦ Real.exp t * (S_c t - Y_c t)
    have hD₁_mono : StrictMonoOn D₁ (Icc 0 ξ) := strictMono_Icc_of_hasDerivAt
      (Real.continuous_exp.continuousOn.mul ((hS_cont.sub hY_cont).mono Icc_subset_Ici_self))
      (fun t ht ↦ ((Real.hasDerivAt_exp t).mul ((hd t ht.1).1.sub (hd t ht.1).2)).congr_deriv
        (by dsimp only [Pi.sub_apply]; ring))
      (fun t ht ↦ mul_pos (Real.exp_pos t) (sub_pos.mpr
        ((div_lt_one (hc.trans (hYgt t ht.1))).mpr (hYgt t ht.1))))
    exact pos_of_mul_pos_right
      ((by simp [D₁, hS0, hY0] : D₁ 0 = 0) ▸ hD₁_mono ⟨le_rfl, hξ.le⟩ ⟨hξ.le, le_rfl⟩ hξ)
      (Real.exp_pos ξ).le
  have hdiff_lt : ∀ ξ > 0, S_c ξ - Y_c ξ < 1 := fun ξ hξ ↦ by
    let D₂ : ℝ → ℝ := fun t ↦ Real.exp t * (S_c t - 1 - Y_c t)
    have hD₂_anti : AntitoneOn D₂ (Icc 0 ξ) := anti_Icc_of_hasDerivAt
      (Real.continuous_exp.continuousOn.mul
        (((hS_cont.sub continuousOn_const).sub hY_cont).mono Icc_subset_Ici_self))
      (fun t ht ↦ ((Real.hasDerivAt_exp t).mul
        (((hd t ht.1).1.sub_const 1).sub (hd t ht.1).2)).congr_deriv
          (by dsimp only [Pi.sub_apply]; ring))
      (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le
        (neg_nonpos.mpr (div_pos hc (hc.trans (hYgt t ht.1))).le))
    have hD₂ξ : D₂ ξ ≤ -1 := (by simp [D₂, hS0, hY0] : D₂ 0 = -1) ▸
      hD₂_anti ⟨le_rfl, hξ.le⟩ ⟨hξ.le, le_rfl⟩ hξ.le
    have hlt0 : S_c ξ - 1 - Y_c ξ < 0 :=
      neg_of_mul_neg_right (by dsimp [D₂] at hD₂ξ; linarith) (Real.exp_pos ξ).le
    linarith
  have hS_top : Tendsto S_c atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun ξ hξ ↦ hSlin ξ hξ)
      (tendsto_atTop_add_const_left atTop A (tendsto_id.const_mul_atTop hc))
  have hY_top : Tendsto Y_c atTop atTop :=
    tendsto_atTop_mono' atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ by linarith [hdiff_lt ξ hξ])
      (tendsto_atTop_add_const_right atTop (-1) hS_top)
  have hσ_lim : Tendsto (fun ξ ↦ 1 - c / Y_c ξ) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_const_nhds.div_atTop hY_top)
  have hσ_limLT : Tendsto (fun ξ ↦ 1 - c / Y_c ξ) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hσ_lim, (eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦
      sub_lt_self 1 (div_pos hc (hc.trans (hYgt ξ hξ)))⟩
  let W : ℝ → ℝ := fun t ↦ Real.exp (-t) * (S_c t + Y_c t - 1)
  have hW_mono := mono_Ici_of_hasDerivAt (f := W)
    ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
      ((hS_cont.add hY_cont).sub continuousOn_const))
    (fun t ht ↦ (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul
      (((hd t ht).1.add (hd t ht).2).sub_const 1)).congr_deriv
        (by dsimp only [Pi.add_apply, Function.comp_def]; ring))
    (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (div_pos hc (hc.trans (hYgt t ht))).le)
  obtain ⟨ξ₂, hξ₂_ge, hSξ₂⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hS_top.eventually (eventually_ge_atTop (2 : ℝ)))).exists
  have hWξ₂_pos : 0 < W ξ₂ := mul_pos (Real.exp_pos _) (by linarith [hc.trans_le (hYge ξ₂ hξ₂_ge)])
  let c₁ : ℝ := min (W ξ₂ / 2) (c * Real.exp (-ξ₂))
  have hc₁_pos : 0 < c₁ := lt_min (half_pos hWξ₂_pos) (mul_pos hc (Real.exp_pos _))
  have hc₁_lt : c₁ < 2 * A := by
    have h1 : c₁ ≤ c * Real.exp (-ξ₂) := min_le_right _ _
    have h2 : Real.exp (-ξ₂) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hξ₂_ge)
    nlinarith
  refine ⟨hS_top, hY_top, hσ_limLT, hσ_lim,
    fun ξ hξ ↦ ⟨hdiff_pos ξ hξ, hdiff_lt ξ hξ,
      abs_le.mpr ⟨by linarith [hdiff_pos ξ hξ], by linarith [hdiff_lt ξ hξ]⟩⟩,
    c₁, hc₁_pos, hc₁_lt, fun ξ hξ ↦ ?_⟩
  have hY_exp_lo : c₁ * Real.exp ξ ≤ Y_c ξ := by
    rcases le_total ξ ξ₂ with hle | hge
    · have h1 := mul_le_mul_of_nonneg_right (min_le_right (W ξ₂ / 2) (c * Real.exp (-ξ₂)))
        (Real.exp_pos ξ).le
      have h2 : Real.exp (-ξ₂) * Real.exp ξ ≤ 1 := by
        rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [hYge ξ hξ]
    · have hWle : W ξ₂ ≤ W ξ := hW_mono hξ₂_ge hξ hge
      have h1 := mul_le_mul_of_nonneg_right (min_le_left (W ξ₂ / 2) (c * Real.exp (-ξ₂)))
        (Real.exp_pos ξ).le
      have hWmul : W ξ * Real.exp ξ = S_c ξ + Y_c ξ - 1 := by
        dsimp [W]; rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      have hd_le : S_c ξ - Y_c ξ ≤ 1 := (eq_or_lt_of_le hξ).elim
        (fun h0 ↦ by rw [← h0, hS0, hY0]; norm_num) (fun hpos ↦ (hdiff_lt ξ hpos).le)
      nlinarith [Real.exp_pos ξ]
  have hY_le_S : Y_c ξ ≤ S_c ξ := (eq_or_lt_of_le hξ).elim
    (fun h0 ↦ by rw [← h0, hS0, hY0]) (fun hpos ↦ by linarith [hdiff_pos ξ hpos])
  have hS_hi : S_c ξ ≤ 2 * A * Real.exp ξ := (eq_or_lt_of_le hξ).elim
    (fun h0 ↦ by rw [← h0, hS0, Real.exp_zero]; linarith)
    (fun hpos ↦ by linarith [hsum ξ hpos, hc.trans (hYgt ξ hpos)])
  exact ⟨hY_exp_lo, hY_le_S, hS_hi, hY_le_S.trans hS_hi⟩

/-- Asymptotic behavior of the continuous right-going active-region solution: for $c > 0$ and any
global solution $(S_c, Y_c)$ on $[0, \infty)$ with $S_c(0) = Y_c(0) = c$ and
$\sigma_c(\xi) = 1 - c / Y_c(\xi)$, one has $S_c(\xi), Y_c(\xi) \to +\infty$,
$\sigma_c(\xi) \to 1^-$, $0 < S_c(\xi) - Y_c(\xi) < 1$, $|S_c(\xi) - 1 - Y_c(\xi)| \le 2$, and
two-sided exponential bounds with a constant $0 < c_1 < 2c$. -/
theorem lm_asymptotic_S_Y_cnt {c : ℝ} (hc : 0 < c) {S_c Y_c : ℝ → ℝ}
    (hS0 : S_c 0 = c) (hY0 : Y_c 0 = c)
    (hode : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S_c (Y_c ξ) (Ici 0) ξ ∧
      HasDerivWithinAt Y_c (S_c ξ - 1 + c / Y_c ξ) (Ici 0) ξ) :
    let σ_c : ℝ → ℝ := fun ξ ↦ 1 - c / Y_c ξ
    Tendsto S_c atTop atTop ∧ Tendsto Y_c atTop atTop ∧
      Tendsto σ_c atTop (𝓝[<] 1) ∧ Tendsto σ_c atTop (𝓝 1) ∧
      (∀ ξ > 0, 0 < S_c ξ - Y_c ξ ∧ S_c ξ - Y_c ξ < 1 ∧ |S_c ξ - 1 - Y_c ξ| ≤ 2) ∧
      ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 2 * c ∧
        ∀ ξ > 0,
          c₁ * Real.exp ξ ≤ S_c ξ ∧ S_c ξ ≤ 2 * c * Real.exp ξ ∧
          c₁ * Real.exp ξ ≤ Y_c ξ ∧ Y_c ξ ≤ 2 * c * Real.exp ξ ∧
          1 - c / (c₁ * Real.exp ξ) ≤ σ_c ξ ∧ σ_c ξ ≤ 1 - 1 / (2 * Real.exp ξ) := by
  intro σ_c
  have heq := rightActive_unique hc hS0 hY0 hode
  have hbds : ∀ ξ > 0, c < S_c ξ ∧ c < Y_c ξ ∧ S_c ξ + Y_c ξ ≤ 2 * c * Real.exp ξ := fun ξ hξ ↦ by
    rw [(heq ξ hξ.le).1, (heq ξ hξ.le).2]; exact rightActive_bounds hc hξ
  have hSlin : ∀ ξ ≥ 0, c + c * ξ ≤ S_c ξ := fun ξ hξ ↦ by
    let L : ℝ → ℝ := fun t ↦ S_c t - (c + c * t)
    have hS_cont : ContinuousOn S_c (Ici 0) := fun t ht ↦ (hode t ht).1.continuousWithinAt
    have hL_mono := mono_Ici_of_hasDerivAt (f := L)
      (hS_cont.sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
      (fun t ht ↦ ((hode t ht.le).1.hasDerivAt (Ici_mem_nhds ht)).sub
        ((((hasDerivAt_id t).const_mul c).const_add c).congr_deriv (by ring)))
      (fun t ht ↦ sub_nonneg.mpr (hbds t ht).2.1.le)
    have hLξ : 0 ≤ L ξ := (by simp [L, hS0] : L 0 = 0) ▸ hL_mono le_rfl hξ hξ
    dsimp [L] at hLξ; linarith
  obtain ⟨hS_top, hY_top, hσ_limLT, hσ_lim, hdiff, c₁, hc₁_pos, hc₁_lt, hexp⟩ :=
    rightActive_asymptotics_of_bounds hc le_rfl hS0 hY0 hode
      (fun ξ hξ ↦ (hbds ξ hξ).2.1) hSlin (fun ξ hξ ↦ (hbds ξ hξ).2.2)
  refine ⟨hS_top, hY_top, hσ_limLT, hσ_lim, hdiff, c₁, hc₁_pos, hc₁_lt, fun ξ hξ ↦ ?_⟩
  obtain ⟨hY_lo, hY_le_S, hS_hi, hY_hi⟩ := hexp ξ hξ.le
  have hdiv := div_le_div_of_nonneg_left hc.le (hc.trans (hbds ξ hξ).2.1) hY_hi
  have hsimp : c / (2 * c * Real.exp ξ) = 1 / (2 * Real.exp ξ) := by field_simp [hc.ne']
  exact ⟨hY_lo.trans hY_le_S, hS_hi, hY_lo, hY_hi,
    sub_le_sub_left (div_le_div_of_nonneg_left hc.le (mul_pos hc₁_pos (Real.exp_pos ξ)) hY_lo) 1,
    by dsimp [σ_c]; linarith⟩

/-! ### Continuous right-going traveling semi-wave -/

/-- Continuous right-going traveling-wave density profile. -/
noncomputable def rightContSigma (c ξ : ℝ) : ℝ :=
  if ξ ≤ 0 then 0 else 1 - c / rightActiveY c ξ

/-- Continuous right-going traveling-wave potential profile. -/
noncomputable def rightContS (c ξ : ℝ) : ℝ :=
  if ξ ≤ 0 then c * Real.exp ξ else rightActiveS c ξ

/-- Pointwise evaluation of `rightContSigma` on $(-\infty, 0]$. -/
theorem rightContSigma_of_nonpos {c ξ : ℝ} (hξ : ξ ≤ 0) : rightContSigma c ξ = 0 :=
  ite_eq_left hξ

/-- Pointwise evaluation of `rightContSigma` on $(0, \infty)$. -/
theorem rightContSigma_of_pos {c ξ : ℝ} (hξ : 0 < ξ) :
    rightContSigma c ξ = 1 - c / rightActiveY c ξ := ite_eq_right hξ.not_ge

/-- Pointwise evaluation of `rightContS` on $(-\infty, 0]$. -/
theorem rightContS_of_nonpos {c ξ : ℝ} (hξ : ξ ≤ 0) : rightContS c ξ = c * Real.exp ξ :=
  ite_eq_left hξ

/-- Pointwise evaluation of `rightContS` on $(0, \infty)$. -/
theorem rightContS_of_pos {c ξ : ℝ} (hξ : 0 < ξ) : rightContS c ξ = rightActiveS c ξ :=
  ite_eq_right hξ.not_ge

/-- Global derivative of `rightContS c` for $c > 0$. -/
theorem rightContS_hasDerivAt {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    HasDerivAt (rightContS c) (if ξ ≤ 0 then c * Real.exp ξ else rightActiveY c ξ) ξ := by
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    exact ((Real.hasDerivAt_exp ξ).const_mul c).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iio 0, Iio_mem_nhds hlt, fun y hy ↦ rightContS_of_nonpos hy.le⟩)
  · rw [ite_eq_left le_rfl, Real.exp_zero, mul_one]
    exact hasDerivAt_ite_le (by simp [rightActiveS_zero hc])
      (by simpa using ((Real.hasDerivAt_exp 0).const_mul c).hasDerivWithinAt)
      (by simpa [rightActiveY_zero hc] using (rightActive_hasDerivWithinAt hc le_rfl).1)
  · rw [ite_eq_right hgt.not_ge]
    exact (rightActive_hasDerivAt hc hgt).1.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, Ioi_mem_nhds hgt, fun y hy ↦ rightContS_of_pos hy⟩)

/-- Explicit `deriv` formula for `rightContS c`. -/
theorem deriv_rightContS {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    deriv (rightContS c) ξ = if ξ ≤ 0 then c * Real.exp ξ else rightActiveY c ξ :=
  (rightContS_hasDerivAt hc ξ).deriv

/-- Global continuity of `rightContSigma c` for $c > 0$. -/
theorem continuous_rightContSigma {c : ℝ} (hc : 0 < c) : Continuous (rightContSigma c) :=
  continuous_ite_le continuousOn_const
    (continuousOn_const.sub (continuousOn_const.div
      (fun ξ hξ ↦ (rightActive_hasDerivWithinAt hc hξ).2.continuousWithinAt)
      (fun ξ hξ ↦ (eq_or_lt_of_le hξ).elim
        (fun h0 ↦ by rw [← h0, rightActiveY_zero hc]; exact hc.ne')
        (fun hpos ↦ (hc.trans (rightActive_bounds hc hpos).2.1).ne'))))
    (by rw [rightActiveY_zero hc, div_self hc.ne', sub_self])

/-- $C^1$ regularity of `rightContS c` for $c > 0$. -/
theorem contDiff_rightContS {c : ℝ} (hc : 0 < c) : ContDiff ℝ 1 (rightContS c) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun ξ ↦ (rightContS_hasDerivAt hc ξ).differentiableAt, ?_⟩
  rw [show deriv (rightContS c) = fun ξ ↦ if ξ ≤ 0 then c * Real.exp ξ else rightActiveY c ξ
    from funext (deriv_rightContS hc)]
  exact continuous_ite_le (continuousOn_const.mul Real.continuous_exp.continuousOn)
    (fun ξ hξ ↦ (rightActive_hasDerivWithinAt hc hξ).2.continuousWithinAt)
    (by simp [rightActiveY_zero hc])

/-- Zero-flux identity for `(rightContSigma c, rightContS c)` on all of $\mathbb{R}$. -/
private lemma rightCont_zero_flux {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    -c * rightContSigma c ξ + logisticFlux (rightContSigma c ξ) * deriv (rightContS c) ξ = 0 := by
  rw [deriv_rightContS hc, logisticFlux_apply]
  by_cases hξ : ξ ≤ 0
  · rw [rightContSigma_of_nonpos hξ, ite_eq_left hξ]; ring
  · have hpos : 0 < ξ := lt_of_not_ge hξ
    rw [rightContSigma_of_pos hpos, ite_eq_right hξ]
    have hYne : rightActiveY c ξ ≠ 0 := (hc.trans (rightActive_bounds hc hpos).2.1).ne'
    field_simp [hYne]; ring

/-- `(rightContSigma c, rightContS c)` is an entropy traveling wave with interface set `{0}`. -/
theorem rightCont_isEntropyTravelingWave {c : ℝ} (hc : 0 < c) :
    IsEntropyTravelingWave c {0} (rightContSigma c) (rightContS c) := by
  rw [isEntropyTravelingWave_iff]
  refine ⟨fun ξ ↦ ?_, contDiff_rightContS hc, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · by_cases hle : ξ ≤ 0
    · rw [rightContSigma_of_nonpos hle]; exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < ξ := lt_of_not_ge hle
      rw [rightContSigma_of_pos hpos]
      exact ⟨(rightActive_sigma_bounds hc hpos).1.le, (rightActive_sigma_bounds hc hpos).2.le⟩
  · have hflux : HasDerivAt (fun y ↦ -c * rightContSigma c y +
        logisticFlux (rightContSigma c y) * deriv (rightContS c) y) 0 ξ := by
      simpa only [show (fun y ↦ -c * rightContSigma c y +
        logisticFlux (rightContSigma c y) * deriv (rightContS c) y) = fun _ ↦ (0 : ℝ)
        from funext (rightCont_zero_flux hc)] using hasDerivAt_const ξ (0 : ℝ)
    rcases lt_or_gt_of_ne (show ξ ≠ 0 from hξ) with hlt | hgt
    · refine ⟨((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Iio 0, Iio_mem_nhds hlt, fun y hy ↦ rightContSigma_of_nonpos hy.le⟩)).differentiableAt,
        hflux, ?_⟩
      rw [rightContS_of_nonpos hlt.le, rightContSigma_of_nonpos hlt.le, sub_zero]
      exact ((Real.hasDerivAt_exp ξ).const_mul c).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Iio 0, Iio_mem_nhds hlt, fun y hy ↦ by rw [deriv_rightContS hc, ite_eq_left hy.le]⟩)
    · have hYne : rightActiveY c ξ ≠ 0 := (hc.trans (rightActive_bounds hc hgt).2.1).ne'
      refine ⟨(((differentiableAt_const (1 : ℝ)).sub ((differentiableAt_const c).div
          (rightActive_hasDerivAt hc hgt).2.differentiableAt hYne)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioi 0, Ioi_mem_nhds hgt, fun y hy ↦ rightContSigma_of_pos hy⟩)), hflux, ?_⟩
      rw [rightContS_of_pos hgt, rightContSigma_of_pos hgt]
      exact ((rightActive_hasDerivAt hc hgt).2.congr_deriv
        (by ring : rightActiveS c ξ - 1 + c / rightActiveY c ξ =
          rightActiveS c ξ - (1 - c / rightActiveY c ξ))).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioi 0, Ioi_mem_nhds hgt, fun y hy ↦ by rw [deriv_rightContS hc, ite_eq_right hy.not_ge]⟩)
  · have h0 : ξ = 0 := hξ; subst h0
    have hσ0 : rightContSigma c 0 = 0 := rightContSigma_of_nonpos le_rfl
    have hlim0 : HasOneSidedLimits (rightContSigma c) 0 0 0 := by
      have h := hasOneSidedLimits_of_continuousAt
        ((continuous_rightContSigma hc).continuousAt (x := 0))
      rwa [hσ0] at h
    exact ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, hlim0, Or.inl hσ0,
      ⟨by ring, by ring, by ring⟩, fun σ₀ _ ↦ by simp⟩

/-- Left vacuum far-field condition for `(rightContSigma c, rightContS c)`. -/
theorem rightCont_isLeftFarField {c : ℝ} (hc : 0 < c) :
    IsLeftFarField 0 (rightContSigma c) (rightContS c) := by
  rw [isLeftFarField_iff]
  have hexp0 : Tendsto (fun ξ ↦ c * Real.exp ξ) atBot (𝓝 0) := by
    simpa using tendsto_const_nhds (x := c).mul Real.tendsto_exp_atBot
  refine ⟨tendsto_const_nhds.congr'
      ((eventually_le_atBot (0 : ℝ)).mono fun ξ hξ ↦ (rightContSigma_of_nonpos hξ).symm),
    hexp0.congr' ((eventually_le_atBot (0 : ℝ)).mono fun ξ hξ ↦ (rightContS_of_nonpos hξ).symm),
    hexp0.congr' ((eventually_le_atBot (0 : ℝ)).mono fun ξ hξ ↦ by
      rw [deriv_rightContS hc, ite_eq_left hξ])⟩

/-- `(rightContSigma c, rightContS c)` is a one-sided traveling semi-wave attached to vacuum at
$-\infty$. -/
theorem rightCont_isOneSidedTravelingSemiWave {c : ℝ} (hc : 0 < c) :
    IsOneSidedTravelingSemiWave c 0 {0} (rightContSigma c) (rightContS c) :=
  ⟨⟨le_rfl, zero_le_one⟩, rightCont_isEntropyTravelingWave hc, Or.inl (rightCont_isLeftFarField hc)⟩

/-- Pointwise left/right values, active range, and right-asymptotic properties of
`(rightContSigma c, rightContS c)`. -/
theorem rightCont_properties {c : ℝ} (hc : 0 < c) :
    (∀ ξ ≤ 0, rightContSigma c ξ = 0 ∧ rightContS c ξ = c * Real.exp ξ) ∧
      (∀ ξ > 0, c < deriv (rightContS c) ξ ∧ 0 < rightContSigma c ξ ∧
        rightContSigma c ξ < 1 ∧ rightContSigma c ξ = 1 - c / deriv (rightContS c) ξ) ∧
      Tendsto (rightContS c) atTop atTop ∧ Tendsto (deriv (rightContS c)) atTop atTop ∧
      Tendsto (rightContSigma c) atTop (𝓝[<] 1) := by
  obtain ⟨hS_top, hY_top, hσ_top, _, _, _⟩ := lm_asymptotic_S_Y_cnt hc
    (rightActiveS_zero hc) (rightActiveY_zero hc) (fun ξ hξ ↦ rightActive_hasDerivWithinAt hc hξ)
  refine ⟨fun ξ hξ ↦ ⟨rightContSigma_of_nonpos hξ, rightContS_of_nonpos hξ⟩,
    fun ξ hξ ↦ by
      rw [deriv_rightContS hc, ite_eq_right hξ.not_ge, rightContSigma_of_pos hξ]
      exact ⟨(rightActive_bounds hc hξ).2.1, (rightActive_sigma_bounds hc hξ).1,
        (rightActive_sigma_bounds hc hξ).2, rfl⟩,
    hS_top.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ (rightContS_of_pos hξ).symm),
    hY_top.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ by
      rw [deriv_rightContS hc, ite_eq_right hξ.not_ge]),
    hσ_top.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ (rightContSigma_of_pos hξ).symm)⟩

/-- Right-going continuous traveling wave: for any $c > 0$, there exists a continuous global
entropy traveling-wave profile $(\sigma_c, S_c)$ with vacuum left far field satisfying
$S_c(\xi) = c e^\xi$ and $\sigma_c(\xi) = 0$ for $\xi \le 0$,
$Y_c(\xi) = \partial_\xi S_c(\xi) > c$ and $0 < \sigma_c(\xi) < 1$ for $\xi > 0$, and
$(S_c, Y_c, \sigma_c) \to (+\infty, +\infty, 1^-)$ as $\xi \to +\infty$. -/
theorem prop_rightGoing_continuous_tw {c : ℝ} (hc : 0 < c) :
    ∃ σ_c S_c : ℝ → ℝ,
      Continuous σ_c ∧ ContDiff ℝ 1 S_c ∧
      IsEntropyTravelingWave c {0} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
      IsOneSidedTravelingSemiWave c 0 {0} σ_c S_c ∧
      (∀ ξ ≤ 0, σ_c ξ = 0 ∧ S_c ξ = c * Real.exp ξ) ∧ S_c 0 = c ∧ deriv S_c 0 = c ∧
      (∀ ξ > 0, HasDerivAt S_c (deriv S_c ξ) ξ ∧
        HasDerivAt (deriv S_c) (S_c ξ - 1 + c / deriv S_c ξ) ξ ∧
        σ_c ξ = 1 - c / deriv S_c ξ ∧ c < deriv S_c ξ ∧ 0 < σ_c ξ ∧ σ_c ξ < 1) ∧
      Tendsto S_c atTop atTop ∧ Tendsto (deriv S_c) atTop atTop ∧
      Tendsto σ_c atTop (𝓝[<] 1) := by
  have htw := rightCont_isEntropyTravelingWave hc
  obtain ⟨hleft, hright, hS_top, hY_top, hσ_top⟩ := rightCont_properties hc
  refine ⟨rightContSigma c, rightContS c, continuous_rightContSigma hc, contDiff_rightContS hc,
    htw, rightCont_isLeftFarField hc, rightCont_isOneSidedTravelingSemiWave hc, hleft,
    by rw [rightContS_of_nonpos le_rfl, Real.exp_zero, mul_one],
    by rw [deriv_rightContS hc, ite_eq_left le_rfl, Real.exp_zero, mul_one],
    fun ξ hξ ↦ ?_, hS_top, hY_top, hσ_top⟩
  obtain ⟨hYgt, hσ0, hσ1, hσeq⟩ := hright ξ hξ
  have hSxx := (htw.2.2.1 ξ hξ.ne').2.2
  rw [hσeq] at hSxx
  exact ⟨(rightContS_hasDerivAt hc ξ).congr_deriv (deriv_rightContS hc ξ).symm,
    hSxx.congr_deriv (by ring), hσeq, hYgt, hσ0, hσ1⟩

end Papers.arxiv_2608_12226
