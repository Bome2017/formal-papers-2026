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
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.EMetricSpace.Lipschitz
import PaperLib.Analysis.ODE.CompactExit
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
# Left-Going Traveling Wave Solutions with Vacuum Left Far Field ($c < 0$)

Formalization of Section 4.3 (`subsec:left-going-tw`) of Liu and Barker (`arXiv:2608.12226`):
unified active-region ODE existence, uniqueness, quadratic lower growth, sharp two-sided
exponential bounds, and asymptotics for $A \le c < 0$; continuous left-going traveling
semi-waves (`prop:lg-cnt-tw`); repaired single-jump left-going traveling semi-waves under the
distributional entropy inequality `(2.4)`; and exclusion of a second active region or multiple
jumps.

## Main declarations

- `leftActiveVF`, `locallyLipschitzOn_leftActiveVF`: active-region vector field on $\{Y < 0\}$.
- `existsUnique_leftActive_global`, `leftActiveS`, `leftActiveY`: unified global solution on
  $[0, \infty)$ for any $c < 0$ and $A \le c$, with quadratic lower growth
  (`cnt-tw-l:007`–`cnt-tw-l:009`), sharp two-sided exponential bounds (repaired
  `cnt-tw-l:010`–`cnt-tw-l:012`), asymptotics, and uniqueness.
- `leftContSigma`, `leftContS`, `prop_leftGoing_continuous_tw`: Proposition `prop:lg-cnt-tw`.
- `leftJumpSigma`, `leftJumpS`, `prop_leftGoing_jump_tw`: repaired single-jump left-going
  traveling wave under `(2.4)` (continuous active profile on $[\xi_0, \xi_1]$ with downward jump
  at $\xi_1$ to vacuum solving $S'' = S$ on $(\xi_1, \infty)$).
- `no_vacuum_to_active_jump_of_neg`, `vacuum_after_jump_leftGoing`,
  `no_second_active_region_leftGoing`, `at_most_one_jump_of_neg`: exclusion of vacuum-to-active
  jumps, persistence of vacuum after a left-going downward jump, and proof that every finite-jump
  left-going vacuum traveling wave has at most one jump.

## Source correspondence

`main.tex` (`arXiv:2608.12226`), Section 4.3.1 (`cnt-tw-l:001`–`cnt-tw-l:012`, `prop:lg-cnt-tw`,
`eq:tw-l-system`, `eq:tw-l-sigma`) and Section 4.3.2 (`jump-tw-l:001`–`jump-tw-l:004`,
`prop:lg-jump-tw`). All results are proved under standard Lean axioms.

## Formalization Notes

Under the distributional entropy inequality `(2.4)` (`eq:entropy_inequality`), left-going
($c < 0$) vacuum traveling waves can only jump downward ($1 - c / S'(\xi_1) \to 0$ with
$S'(\xi_1) < c < 0$). The upward-jump wave stated in Proposition 4.9 (`prop:lg-jump-tw`) is a
rarefaction shock violating `(2.4)` (disproved in `ErrataCounterexamples.lean`); the repaired
single-jump left-going family transitions continuously into the active region at $\xi_0$, jumps
downward to vacuum at arbitrary $\xi_1 > \xi_0$, and remains vacuum for all $\xi > \xi_1$ with
exponential growth $S_c, S_c' \to -\infty$.
-/

@[expose] public section

namespace Papers.arxiv_2608_12226

open Filter Set Topology

/-! ### Piecewise gluing and differential-inequality helpers -/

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

private lemma hasDerivAt_ite_le {f g : ℝ → ℝ} {a d : ℝ} (hmatch : f a = g a)
    (hf : HasDerivWithinAt f d (Iic a) a) (hg : HasDerivWithinAt g d (Ici a) a) :
    HasDerivAt (fun ξ ↦ if ξ ≤ a then f ξ else g ξ) d a := by
  let h : ℝ → ℝ := fun ξ ↦ if ξ ≤ a then f ξ else g ξ
  have hL : EqOn h f (Iic a) := fun ξ hξ ↦ ite_eq_left hξ
  have hR : EqOn h g (Ici a) := fun ξ hξ ↦
    (eq_or_lt_of_le hξ).elim (fun h1 ↦ by simp [h, ← h1, hmatch]) (fun h1 ↦ ite_eq_right h1.not_ge)
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using
    (hf.congr hL (hL le_rfl)).union (hg.congr hR (hR le_rfl))

private lemma lt_of_deriv_neg {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hc : ContinuousOn f (Icc 0 b))
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt f (f' t) t) (hneg : ∀ t ∈ Ioo 0 b, f' t < 0) : f b < f 0 :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 b) hc
    (fun t ht ↦ by rw [interior_Icc] at ht; rw [(hd t ht).deriv]; exact hneg t ht)
    ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb

private lemma gt_of_deriv_pos {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hc : ContinuousOn f (Icc 0 b))
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ioo 0 b, 0 < f' t) : f 0 < f b :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 b) hc
    (fun t ht ↦ by rw [interior_Icc] at ht; rw [(hd t ht).deriv]; exact hpos t ht)
    ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb

private lemma hasDerivAt_exp_neg_mul {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Real.exp (-s) * f s) (Real.exp (-t) * (f' - f t)) t :=
  (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul hf).congr_deriv
    (by dsimp only [Function.comp_def]; ring)

private lemma hasDerivAt_exp_mul {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Real.exp s * f s) (Real.exp t * (f' + f t)) t :=
  ((Real.hasDerivAt_exp t).mul hf).congr_deriv (by ring)

private lemma exp_mul_exp_neg_mul (t a : ℝ) : Real.exp t * (Real.exp (-t) * a) = a := by
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma one_sub_div_lt_of_neg {c y₁ y₂ : ℝ} (hc : c < 0) (hy₂ : y₂ < 0) (h12 : y₁ < y₂) :
    1 - c / y₂ < 1 - c / y₁ := by
  have hdiv : (-c) / (-y₁) < (-c) / (-y₂) :=
    div_lt_div_of_pos_left (neg_pos.mpr hc) (neg_pos.mpr hy₂) (neg_lt_neg h12)
  rw [neg_div_neg_eq, neg_div_neg_eq] at hdiv; linarith

/-! ### Active-region ODE vector field and unified global existence (`cnt-tw-l:003`) -/

/-- Autonomous vector field of the left-going active-region ODE system (`cnt-tw-l:003`):
$(S, Y) \mapsto (Y, S - 1 + c / Y)$. -/
noncomputable def leftActiveVF (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, p.1 - 1 + c / p.2)

/-- Definitional expansion of `leftActiveVF`. -/
theorem leftActiveVF_def (c : ℝ) :
    leftActiveVF c = fun p : ℝ × ℝ ↦ (p.2, p.1 - 1 + c / p.2) := rfl

/-- Pointwise evaluation of `leftActiveVF`. -/
@[simp]
theorem leftActiveVF_apply (c : ℝ) (p : ℝ × ℝ) :
    leftActiveVF c p = (p.2, p.1 - 1 + c / p.2) := rfl

/-- Local Lipschitz continuity of `leftActiveVF c` on the open lower half-plane $\{Y < 0\}$. -/
theorem locallyLipschitzOn_leftActiveVF (c : ℝ) :
    LocallyLipschitzOn {p : ℝ × ℝ | p.2 < 0} (leftActiveVF c) := by
  intro p hp
  let r : ℝ := -p.2 / 2
  have hr : 0 < r := half_pos (neg_pos.mpr hp)
  let K : NNReal := ⟨1 + |c| / r ^ 2, by positivity⟩
  refine ⟨K, Metric.closedBall p r, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p hr),
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have hle : ∀ q ∈ Metric.closedBall p r, q.2 ≤ -r := fun q hq ↦ by
    have h2 := Metric.mem_closedBall.mp hq
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h2
    dsimp only [r] at h2 ⊢; linarith [(abs_le.mp h2.2).2]
  have ha_neg : a.2 < 0 := (hle a ha).trans_lt (neg_lt_zero.mpr hr)
  have hb_neg : b.2 < 0 := (hle b hb).trans_lt (neg_lt_zero.mpr hr)
  have hprod : r ^ 2 ≤ a.2 * b.2 := by nlinarith [hle a ha, hle b hb]
  have hd1 : |a.1 - b.1| ≤ dist a b := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |a.2 - b.2| ≤ dist a b := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have hK1 : (1 : ℝ) ≤ K := by
    change 1 ≤ 1 + |c| / r ^ 2; linarith [div_nonneg (abs_nonneg c) (sq_nonneg r)]
  rw [Prod.dist_eq, max_le_iff]; simp only [leftActiveVF_apply, Real.dist_eq]
  refine ⟨hd2.trans (by nlinarith [dist_nonneg (x := a) (y := b)]), ?_⟩
  have hdiff : (a.1 - 1 + c / a.2) - (b.1 - 1 + c / b.2) =
      (a.1 - b.1) + c * (b.2 - a.2) / (a.2 * b.2) := by field_simp [ha_neg.ne, hb_neg.ne]; ring
  have hdiv : |c| / (a.2 * b.2) ≤ |c| / r ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg c) (sq_pos_of_pos hr) hprod
  rw [hdiff]
  calc |(a.1 - b.1) + c * (b.2 - a.2) / (a.2 * b.2)|
      ≤ |a.1 - b.1| + |c * (b.2 - a.2) / (a.2 * b.2)| := abs_add_le _ _
    _ = |a.1 - b.1| + |c| / (a.2 * b.2) * |a.2 - b.2| := by
        rw [abs_div, abs_mul, abs_sub_comm b.2 a.2,
          abs_of_pos (mul_pos_of_neg_of_neg ha_neg hb_neg), div_mul_eq_mul_div]
    _ ≤ dist a b + |c| / r ^ 2 * dist a b := by gcongr
    _ = (K : ℝ) * dist a b := by
        change dist a b + |c| / r ^ 2 * dist a b = (1 + |c| / r ^ 2) * dist a b; ring

/-- A priori antitonicity and sum bounds on any half-open solution of `leftActiveVF c` on
`[0, T)` starting at `(A, A)` ($A \le c < 0$). -/
private lemma leftActive_bounds_Ico {c A T : ℝ} {x : ℝ → ℝ × ℝ} (hc : c < 0) (hA : A ≤ c)
    (hx : ODE.IsForwardODESolIco (leftActiveVF c) {p : ℝ × ℝ | p.2 < 0} (A, A) T x) :
    let S : ℝ → ℝ := fun ξ ↦ (x ξ).1
    let Y : ℝ → ℝ := fun ξ ↦ (x ξ).2
    StrictAntiOn S (Ico 0 T) ∧ StrictAntiOn Y (Ico 0 T) ∧
      ∀ ξ ∈ Ioo 0 T, Y ξ < A ∧ S ξ < A ∧
        (2 * A - 1) * Real.exp ξ < S ξ + Y ξ ∧ S ξ + Y ξ < 2 * A * Real.exp ξ := by
  intro S Y
  have hA_neg : A < 0 := hA.trans_lt hc
  let Z : ℝ → ℝ := fun ξ ↦ S ξ - 1 + c / Y ξ
  let g : ℝ → ℝ := fun ξ ↦ c / (Y ξ) ^ 2
  have hS0 : S 0 = A := congrArg Prod.fst hx.apply_zero
  have hY0 : Y 0 = A := congrArg Prod.snd hx.apply_zero
  have hYneg : ∀ ξ ∈ Ico 0 T, Y ξ < 0 := fun ξ hξ ↦ hx.mem_domain hξ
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
    (hS_cont.sub continuousOn_const).add (continuousOn_const.div hY_cont fun ξ hξ ↦ (hYneg ξ hξ).ne)
  have hg_cont : ContinuousOn g (Ico 0 T) :=
    continuousOn_const.div (hY_cont.pow 2) fun ξ hξ ↦ pow_ne_zero 2 (hYneg ξ hξ).ne
  have hZ_d : ∀ ξ ∈ Ioo 0 T, HasDerivAt Z (Y ξ - g ξ * Z ξ) ξ := fun ξ hξ ↦
    (((hS_d ξ hξ).sub_const 1).add ((hasDerivAt_const ξ c).div (hY_d ξ hξ)
      (hYneg ξ (Ioo_subset_Ico_self hξ)).ne)).congr_deriv (by dsimp [g]; ring)
  have hZ0_le : Z 0 ≤ A := by
    have hdiv : c / A ≤ 1 := by
      rw [← neg_div_neg_eq]; exact (div_le_one (neg_pos.mpr hA_neg)).mpr (neg_le_neg hA)
    dsimp [Z]; rw [hS0, hY0]; linarith
  have hZneg : ∀ b ∈ Ioo 0 T, Z b < 0 := fun b hb ↦ by
    have hsub : Icc 0 b ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hb.2⟩
    have hg_Icc : ContinuousOn g (Icc 0 b) := hg_cont.mono hsub
    let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
    have hI_cont : ContinuousOn I (Icc 0 b) :=
      uIcc_of_le hb.1.le ▸ intervalIntegral.continuousOn_primitive_interval'
        (hg_Icc.intervalIntegrable_of_Icc hb.1.le) left_mem_uIcc
    have hFb : Real.exp (I b) * Z b < Z 0 := by
      simpa [I] using lt_of_deriv_neg (f' := fun t ↦ Real.exp (I t) * Y t) hb.1
        ((Real.continuous_exp.comp_continuousOn hI_cont).mul (hZ_cont.mono hsub))
        (fun t ht ↦ by
          have hti : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hb.2⟩
          have hId : HasDerivAt I (g t) t := intervalIntegral.integral_hasDerivAt_right
            ((hg_Icc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
            ((hg_cont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo t hti)
            ((hg_cont.mono Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds hti))
          exact (hId.exp.mul (hZ_d t hti)).congr_deriv (by ring))
        (fun t ht ↦ mul_neg_of_pos_of_neg (Real.exp_pos _) (hYneg t ⟨ht.1.le, ht.2.trans hb.2⟩))
    exact neg_of_mul_neg_right (hFb.trans_le hZ0_le |>.trans hA_neg) (Real.exp_pos _).le
  have hY_anti : StrictAntiOn Y (Ico 0 T) := strictAntiOn_of_deriv_neg (convex_Ico 0 T) hY_cont
    fun t ht ↦ by rw [interior_Ico] at ht; rw [(hY_d t ht).deriv]; exact hZneg t ht
  have hS_anti : StrictAntiOn S (Ico 0 T) := strictAntiOn_of_deriv_neg (convex_Ico 0 T) hS_cont
    fun t ht ↦ by
      rw [interior_Ico] at ht; rw [(hS_d t ht).deriv]; exact hYneg t (Ioo_subset_Ico_self ht)
  refine ⟨hS_anti, hY_anti, fun ξ hξ ↦ ?_⟩
  have hsub : Icc 0 ξ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hξ.2⟩
  have hY_lt : ∀ t ∈ Ioo 0 T, Y t < A := fun t ht ↦
    hY0 ▸ hY_anti ⟨le_rfl, hx.pos⟩ (Ioo_subset_Ico_self ht) ht.1
  have h1 := lt_of_deriv_neg hξ.1
    ((Real.continuous_exp.comp continuous_neg).continuousOn.mul ((hS_cont.add hY_cont).mono hsub))
    (fun t ht ↦ hasDerivAt_exp_neg_mul
      ((hS_d t ⟨ht.1, ht.2.trans hξ.2⟩).add (hY_d t ⟨ht.1, ht.2.trans hξ.2⟩)))
    (fun t ht ↦ by
      have hYt : Y t < c := (hY_lt t ⟨ht.1, ht.2.trans hξ.2⟩).trans_le hA
      have hdiv : c / Y t < 1 := by
        rw [← neg_div_neg_eq]
        exact (div_lt_one (neg_pos.mpr (hYt.trans hc))).mpr (neg_lt_neg hYt)
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by dsimp only [Z, Pi.add_apply]; linarith))
  have h2 := gt_of_deriv_pos hξ.1
    ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (((hS_cont.add hY_cont).sub continuousOn_const).mono hsub))
    (fun t ht ↦ hasDerivAt_exp_neg_mul
      (((hS_d t ⟨ht.1, ht.2.trans hξ.2⟩).add (hY_d t ⟨ht.1, ht.2.trans hξ.2⟩)).sub_const 1))
    (fun t ht ↦ mul_pos (Real.exp_pos _) (by
      dsimp only [Z, Pi.add_apply, Pi.sub_apply]
      linarith [div_pos_of_neg_of_neg hc (hYneg t ⟨ht.1.le, ht.2.trans hξ.2⟩)]))
  have h1' := mul_lt_mul_of_pos_left (by simpa [hS0, hY0, two_mul] using h1 :
    Real.exp (-ξ) * (S ξ + Y ξ) < 2 * A) (Real.exp_pos ξ)
  have h2' := mul_lt_mul_of_pos_left (by simpa [hS0, hY0, two_mul] using h2 :
    2 * A - 1 < Real.exp (-ξ) * (S ξ + Y ξ - 1)) (Real.exp_pos ξ)
  rw [exp_mul_exp_neg_mul] at h1' h2'
  exact ⟨hY_lt ξ hξ, hS0 ▸ hS_anti ⟨le_rfl, hx.pos⟩ (Ioo_subset_Ico_self hξ) hξ.1,
    by linarith, by linarith⟩

/-- Any global solution `(S', Y')` of `cnt-tw-l:003` starting at `(A, A)` ($A \le c < 0$) on
`[0, ∞)` stays in $\{Y < 0\}$. -/
private lemma leftActive_neg_of_Ici_sol {c A : ℝ} {S' Y' : ℝ → ℝ} (hc : c < 0) (hA : A ≤ c)
    (hS0 : S' 0 = A) (hY0 : Y' 0 = A)
    (hode : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S' (Y' ξ) (Ici 0) ξ ∧
      HasDerivWithinAt Y' (S' ξ - 1 + c / Y' ξ) (Ici 0) ξ) :
    ∀ ξ ∈ Ici (0 : ℝ), Y' ξ < 0 := by
  intro ξ hξ; by_contra hge; push Not at hge
  let B : Set ℝ := {t ∈ Ici (0 : ℝ) | 0 ≤ Y' t}
  have hBne : B.Nonempty := ⟨ξ, hξ, hge⟩
  have hBbdd : BddBelow B := ⟨0, fun t ht ↦ ht.1⟩
  let T : ℝ := sInf B
  have hT_nn : 0 ≤ T := le_csInf hBne fun t ht ↦ ht.1
  have hYc : ContinuousOn Y' (Ici 0) := fun t ht ↦ (hode t ht).2.continuousWithinAt
  have hYT_ge : 0 ≤ Y' T := by
    by_contra hneg; push Not at hneg
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hYc T hT_nn).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hneg))
    obtain ⟨t, htB, htlt⟩ := Real.lt_sInf_add_pos hBne hε
    have hd : t ∈ Metric.ball T ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hBbdd htB))]
      linarith
    linarith [show Y' t < 0 from hball ⟨hd, htB.1⟩, htB.2]
  have hT_pos : 0 < T := lt_of_le_of_ne hT_nn fun h0 ↦ by rw [← h0, hY0] at hYT_ge; linarith
  have hsol : ODE.IsForwardODESolIco (leftActiveVF c) {p : ℝ × ℝ | p.2 < 0} (A, A) T
      (fun t ↦ (S' t, Y' t)) :=
    ⟨hT_pos, Prod.ext hS0 hY0, fun t ht ↦ by
      by_contra hnt; change ¬ (Y' t < 0) at hnt; push Not at hnt
      exact not_lt_of_ge (csInf_le hBbdd ⟨ht.1, hnt⟩) ht.2,
      fun t ht ↦ ((hode t ht.1).1.prodMk (hode t ht.1).2).mono Ico_subset_Ici_self⟩
  have : (𝓝[Ioo 0 T] T).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hT_pos]; infer_instance
  have hYT_le : Y' T ≤ A := le_of_tendsto
    ((hYc T hT_nn).mono_left (nhdsWithin_mono T fun t (ht : t ∈ Ioo 0 T) ↦ ht.1.le))
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact (leftActive_bounds_Ico hc hA hsol).2.2 t ht |>.1.le)
  linarith

/-- Unified global existence, uniqueness, sharp bounds, and asymptotics for the left-going
active-region ODE system (`cnt-tw-l:003`–`cnt-tw-l:012`, `jump-tw-l:004`): for any $c < 0$ and
$A \le c$, there exist unique global functions $(S_c, Y_c)$ on $[0, \infty)$ solving
$\partial_\xi S_c = Y_c$, $\partial_\xi Y_c = S_c - 1 + c / Y_c$ with $S_c(0) = Y_c(0) = A$,
strictly decreasing on $[0, \infty)$, with quadratic lower growth $Y_c(\xi) < A\sqrt{1 + \xi^2}$,
sharp two-sided exponential bounds $(2A - 1)e^\xi < Y_c(\xi) < S_c(\xi) < A e^\xi < 0$, and
$(S_c, Y_c, 1 - c / Y_c) \to (-\infty, -\infty, 1^-)$ as $\xi \to +\infty$. -/
theorem existsUnique_leftActive_global {c A : ℝ} (hc : c < 0) (hA : A ≤ c) :
    ∃ S_c Y_c : ℝ → ℝ,
      S_c 0 = A ∧ Y_c 0 = A ∧
      (∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S_c (Y_c ξ) (Ici 0) ξ ∧
        HasDerivWithinAt Y_c (S_c ξ - 1 + c / Y_c ξ) (Ici 0) ξ) ∧
      (∀ ξ > 0, HasDerivAt S_c (Y_c ξ) ξ ∧ HasDerivAt Y_c (S_c ξ - 1 + c / Y_c ξ) ξ) ∧
      (∀ ξ > 0, Y_c ξ < A ∧ S_c ξ < A ∧ 0 < 1 - c / Y_c ξ ∧ 1 - c / Y_c ξ < 1) ∧
      StrictAntiOn S_c (Ici 0) ∧ StrictAntiOn Y_c (Ici 0) ∧
      StrictMonoOn (fun ξ ↦ 1 - c / Y_c ξ) (Ici 0) ∧
      (∀ ξ > 0, Y_c ξ < A * Real.sqrt (1 + ξ ^ 2) ∧
        1 - c / (A * Real.sqrt (1 + ξ ^ 2)) < 1 - c / Y_c ξ) ∧
      (∀ ξ > 0,
        (2 * A - 1) * Real.exp ξ < S_c ξ + Y_c ξ ∧ S_c ξ + Y_c ξ < 2 * A * Real.exp ξ ∧
        0 < S_c ξ - Y_c ξ ∧ S_c ξ - Y_c ξ < 1 ∧
        (2 * A - 1) * Real.exp ξ < Y_c ξ ∧ Y_c ξ < S_c ξ ∧ S_c ξ < A * Real.exp ξ ∧
        1 - c / (A * Real.exp ξ) < 1 - c / Y_c ξ ∧
        1 - c / Y_c ξ < 1 - c / ((2 * A - 1) * Real.exp ξ)) ∧
      Tendsto S_c atTop atBot ∧ Tendsto Y_c atTop atBot ∧
      Tendsto (fun ξ ↦ 1 - c / Y_c ξ) atTop (𝓝[<] 1) ∧
      Tendsto (fun ξ ↦ 1 - c / Y_c ξ) atTop (𝓝 1) ∧
      (∀ S' Y' : ℝ → ℝ, S' 0 = A → Y' 0 = A →
        (∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S' (Y' ξ) (Ici 0) ξ ∧
          HasDerivWithinAt Y' (S' ξ - 1 + c / Y' ξ) (Ici 0) ξ) →
        ∀ ξ ∈ Ici (0 : ℝ), S' ξ = S_c ξ ∧ Y' ξ = Y_c ξ) := by
  have hA_neg : A < 0 := hA.trans_lt hc
  let Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < 0}
  rcases ODE.exists_globalForwardODESol_or_compact_exit
      (isOpen_lt continuous_snd continuous_const) (locallyLipschitzOn_leftActiveVF c)
      (show (A, A) ∈ Ω from hA_neg) with
    ⟨x, hx, huniq⟩ | ⟨T_max, hT_pos, x, _, hx, _, hexit⟩
  · let S_c : ℝ → ℝ := fun ξ ↦ (x ξ).1
    let Y_c : ℝ → ℝ := fun ξ ↦ (x ξ).2
    have hS0 : S_c 0 = A := congrArg Prod.fst hx.apply_zero
    have hY0 : Y_c 0 = A := congrArg Prod.snd hx.apply_zero
    have hdw : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S_c (Y_c ξ) (Ici 0) ξ ∧
        HasDerivWithinAt Y_c (S_c ξ - 1 + c / Y_c ξ) (Ici 0) ξ := fun ξ hξ ↦
      ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt ξ
          (hx.hasDerivWithinAt hξ),
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt ξ
          (hx.hasDerivWithinAt hξ)⟩
    have hd : ∀ ξ > 0, HasDerivAt S_c (Y_c ξ) ξ ∧
        HasDerivAt Y_c (S_c ξ - 1 + c / Y_c ξ) ξ := fun ξ hξ ↦
      ⟨(hdw ξ hξ.le).1.hasDerivAt (Ici_mem_nhds hξ),
        (hdw ξ hξ.le).2.hasDerivAt (Ici_mem_nhds hξ)⟩
    have hSc : ContinuousOn S_c (Ici 0) := fun ξ hξ ↦ (hdw ξ hξ).1.continuousWithinAt
    have hYc : ContinuousOn Y_c (Ici 0) := fun ξ hξ ↦ (hdw ξ hξ).2.continuousWithinAt
    let hico := fun (T : ℝ) (hT : 0 < T) ↦ leftActive_bounds_Ico hc hA (hx.restrict_Ico hT)
    have hbase : ∀ ξ > 0, Y_c ξ < A ∧ S_c ξ < A ∧
        (2 * A - 1) * Real.exp ξ < S_c ξ + Y_c ξ ∧ S_c ξ + Y_c ξ < 2 * A * Real.exp ξ :=
      fun ξ hξ ↦ (hico (ξ + 1) (by linarith)).2.2 ξ ⟨hξ, lt_add_one ξ⟩
    have hYn : ∀ ξ ∈ Ici (0 : ℝ), Y_c ξ < 0 := fun ξ hξ ↦ hx.mem_domain hξ
    have hσ_bds : ∀ ξ > 0, 0 < 1 - c / Y_c ξ ∧ 1 - c / Y_c ξ < 1 := fun ξ hξ ↦ by
      have hYc' : Y_c ξ < c := (hbase ξ hξ).1.trans_le hA
      have hdiv_lt : c / Y_c ξ < 1 := by
        rw [← neg_div_neg_eq]
        exact (div_lt_one (neg_pos.mpr (hYc'.trans hc))).mpr (neg_lt_neg hYc')
      exact ⟨by linarith, sub_lt_self 1 (div_pos_of_neg_of_neg hc (hYc'.trans hc))⟩
    have hY_anti : StrictAntiOn Y_c (Ici 0) := fun a ha b hb hab ↦
      (hico (b + 1) (add_pos_of_nonneg_of_pos (mem_Ici.mp hb) zero_lt_one)).2.1
        ⟨ha, by linarith⟩ ⟨hb, lt_add_one b⟩ hab
    have hdiff : ∀ ξ > 0, 0 < S_c ξ - Y_c ξ ∧ S_c ξ - Y_c ξ < 1 := fun ξ hξ ↦ by
      have h1 := gt_of_deriv_pos hξ
        (Real.continuous_exp.continuousOn.mul ((hSc.sub hYc).mono Icc_subset_Ici_self))
        (fun t ht ↦ hasDerivAt_exp_mul ((hd t ht.1).1.sub (hd t ht.1).2))
        (fun t ht ↦ mul_pos (Real.exp_pos t)
          (by dsimp only [Pi.sub_apply]; linarith [(hσ_bds t ht.1).1]))
      have h2 := lt_of_deriv_neg hξ
        (Real.continuous_exp.continuousOn.mul
          (((hSc.sub hYc).sub continuousOn_const).mono Icc_subset_Ici_self))
        (fun t ht ↦ hasDerivAt_exp_mul (((hd t ht.1).1.sub (hd t ht.1).2).sub_const 1))
        (fun t ht ↦ mul_neg_of_pos_of_neg (Real.exp_pos t)
          (by dsimp only [Pi.sub_apply]; linarith [div_pos_of_neg_of_neg hc (hYn t ht.1.le)]))
      have hpos : 0 < S_c ξ - Y_c ξ :=
        pos_of_mul_pos_right (by simpa [hS0, hY0] using h1) (Real.exp_pos ξ).le
      have hneg : S_c ξ - Y_c ξ - 1 < 0 := neg_of_mul_neg_right
        ((by simpa [hS0, hY0] using h2 : Real.exp ξ * (S_c ξ - Y_c ξ - 1) < -1).trans (by norm_num))
        (Real.exp_pos ξ).le
      exact ⟨hpos, by linarith⟩
    have hS_exp : ∀ ξ > 0, S_c ξ < A * Real.exp ξ := fun ξ hξ ↦ by
      have h := lt_of_deriv_neg hξ
        ((Real.continuous_exp.comp continuous_neg).continuousOn.mul (hSc.mono Icc_subset_Ici_self))
        (fun t ht ↦ hasDerivAt_exp_neg_mul (hd t ht.1).1)
        (fun t ht ↦ mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith [(hdiff t ht.1).1]))
      have hm := mul_lt_mul_of_pos_left (by simpa [hS0] using h : Real.exp (-ξ) * S_c ξ < A)
        (Real.exp_pos ξ)
      rw [exp_mul_exp_neg_mul] at hm; linarith
    have hS_lin : ∀ ξ > 0, S_c ξ < A * (1 + ξ) := fun ξ hξ ↦ by
      have h := lt_of_deriv_neg hξ
        ((hSc.mono Icc_subset_Ici_self).sub
          (continuousOn_const.mul (continuousOn_const.add continuousOn_id)))
        (fun t ht ↦ (hd t ht.1).1.sub (((hasDerivAt_id' t).const_add 1).const_mul A))
        (fun t ht ↦ by linarith [(hbase t ht.1).1])
      simpa [hS0, sub_lt_zero] using h
    have hsqrt : ∀ ξ > 0, Y_c ξ < A * Real.sqrt (1 + ξ ^ 2) ∧
        1 - c / (A * Real.sqrt (1 + ξ ^ 2)) < 1 - c / Y_c ξ := fun ξ hξ ↦ by
      have hQ := gt_of_deriv_pos (f' := fun t ↦ 2 * ((S_c t - 1) * Y_c t + c) - 2 * A ^ 2 * (1 + t))
        hξ (((hYc.mono Icc_subset_Ici_self).mul (hYc.mono Icc_subset_Ici_self)).sub
          (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).mul
            (continuousOn_const.add continuousOn_id))))
        (fun t ht ↦ (((hd t ht.1).2.mul (hd t ht.1).2).congr_deriv
          (by field_simp [(hYn t ht.1.le).ne]; ring)).sub
          (((((hasDerivAt_id' t).const_add 1).mul ((hasDerivAt_id' t).const_add 1)).const_mul
            (A ^ 2)).congr_deriv (by ring)))
        (fun t ht ↦ by
          have hSt : S_c t < A * (1 + t) := hS_lin t ht.1
          have hYt : Y_c t < A := (hbase t ht.1).1
          have h1 : A * (1 + t) - 1 < 0 := by nlinarith [ht.1]
          nlinarith [show (A * (1 + t) - 1) * A < (S_c t - 1) * Y_c t by nlinarith])
      dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, id_eq] at hQ
      have hQξ : A ^ 2 * ((1 + ξ) * (1 + ξ)) < Y_c ξ * Y_c ξ := by
        have h0 : Y_c 0 * Y_c 0 - A ^ 2 * ((1 + 0) * (1 + 0)) = 0 := by rw [hY0]; ring
        linarith
      have hsq : (A * Real.sqrt (1 + ξ ^ 2)) ^ 2 < (Y_c ξ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_pos_of_neg hA_neg]
      have hsr : A * Real.sqrt (1 + ξ ^ 2) < 0 :=
        mul_neg_of_neg_of_pos hA_neg (Real.sqrt_pos.mpr (by positivity))
      have hY_lt : Y_c ξ < A * Real.sqrt (1 + ξ ^ 2) := by nlinarith [hYn ξ hξ.le]
      exact ⟨hY_lt, one_sub_div_lt_of_neg hc hsr hY_lt⟩
    have hS_bot : Tendsto S_c atTop atBot :=
      tendsto_atBot_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ (hS_exp ξ hξ).le)
        (Real.tendsto_exp_atTop.const_mul_atTop_of_neg hA_neg)
    have hY_bot : Tendsto Y_c atTop atBot :=
      tendsto_atBot_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦
        by linarith [(hdiff ξ hξ).1]) hS_bot
    have hσ_lim : Tendsto (fun ξ ↦ 1 - c / Y_c ξ) atTop (𝓝 1) := by
      have hdiv0 : Tendsto (fun ξ ↦ c / Y_c ξ) atTop (𝓝 0) := by
        simpa [neg_div_neg_eq] using
          tendsto_const_nhds (x := -c).div_atTop (tendsto_neg_atBot_atTop.comp hY_bot)
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hdiv0
    refine ⟨S_c, Y_c, hS0, hY0, hdw, hd,
      fun ξ hξ ↦ ⟨(hbase ξ hξ).1, (hbase ξ hξ).2.1, (hσ_bds ξ hξ).1, (hσ_bds ξ hξ).2⟩,
      fun a ha b hb hab ↦ (hico (b + 1) (add_pos_of_nonneg_of_pos (mem_Ici.mp hb) zero_lt_one)).1
        ⟨ha, by linarith⟩ ⟨hb, lt_add_one b⟩ hab,
      hY_anti, fun a ha b hb hab ↦ one_sub_div_lt_of_neg hc (hYn a ha) (hY_anti ha hb hab),
      hsqrt, fun ξ hξ ↦ ?_, hS_bot, hY_bot,
      tendsto_nhdsWithin_iff.mpr ⟨hσ_lim,
        (eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ (hσ_bds ξ hξ).2⟩,
      hσ_lim, fun S' Y' hS'0 hY'0 hode' ξ hξ ↦ ?_⟩
    · obtain ⟨_, hS_ltA, hsum_lo, hsum_hi⟩ := hbase ξ hξ
      obtain ⟨hdp, hdl⟩ := hdiff ξ hξ
      have hS_lt_exp : S_c ξ < A * Real.exp ξ := hS_exp ξ hξ
      have hY_lt_S : Y_c ξ < S_c ξ := by linarith
      have hlo_lt_Y : (2 * A - 1) * Real.exp ξ < Y_c ξ := by linarith [hS_ltA.trans hA_neg]
      exact ⟨hsum_lo, hsum_hi, hdp, hdl, hlo_lt_Y, hY_lt_S, hS_lt_exp,
        one_sub_div_lt_of_neg hc (mul_neg_of_neg_of_pos hA_neg (Real.exp_pos ξ))
          (hY_lt_S.trans hS_lt_exp),
        one_sub_div_lt_of_neg hc (hYn ξ hξ.le) hlo_lt_Y⟩
    · have hy : ODE.IsGlobalForwardODESol (leftActiveVF c) Ω (A, A) (fun t ↦ (S' t, Y' t)) :=
        ⟨Prod.ext hS'0 hY'0, leftActive_neg_of_Ici_sol hc hA hS'0 hY'0 hode',
          fun t ht ↦ (hode' t ht).1.prodMk (hode' t ht).2⟩
      exact ⟨congrArg Prod.fst (huniq _ hy hξ), congrArg Prod.snd (huniq _ hy hξ)⟩
  · let m : ℝ := (2 * A - 1) * Real.exp T_max
    let K : Set (ℝ × ℝ) := Icc m A ×ˢ Icc m A
    obtain ⟨t₀, ht₀, hout⟩ :=
      hexit K (isCompact_Icc.prod isCompact_Icc) (fun p hp ↦ hp.2.2.trans_lt hA_neg)
    have hmem : x t₀ ∈ K := by
      rcases eq_or_lt_of_le ht₀.1 with h0 | hpos
      · have hmA : m ≤ A := by dsimp [m]; nlinarith [Real.one_le_exp hT_pos.le]
        rw [← h0, hx.apply_zero]; exact ⟨⟨hmA, le_rfl⟩, ⟨hmA, le_rfl⟩⟩
      · obtain ⟨hY, hS, hsum_lo, _⟩ := (leftActive_bounds_Ico hc hA hx).2.2 t₀ ⟨hpos, ht₀.2⟩
        have hexp : m ≤ (2 * A - 1) * Real.exp t₀ :=
          mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr ht₀.2.le) (by linarith)
        exact ⟨⟨by linarith [hY.trans hA_neg], hS.le⟩, ⟨by linarith [hS.trans hA_neg], hY.le⟩⟩
    exact False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩ hmem)

/-! ### Canonical active-region solution `(leftActiveS, leftActiveY)` -/

/-- Canonical global solution $S_c$ of `cnt-tw-l:003` on $[0, \infty)$ with $S_c(0) = Y_c(0) = A$
($A \le c < 0$). -/
noncomputable def leftActiveS (c A : ℝ) : ℝ → ℝ :=
  if h : c < 0 ∧ A ≤ c then (existsUnique_leftActive_global h.1 h.2).choose else 0

/-- Canonical global solution $Y_c = \partial_\xi S_c$ of `cnt-tw-l:003` on $[0, \infty)$ with
$S_c(0) = Y_c(0) = A$ ($A \le c < 0$). -/
noncomputable def leftActiveY (c A : ℝ) : ℝ → ℝ :=
  if h : c < 0 ∧ A ≤ c then (existsUnique_leftActive_global h.1 h.2).choose_spec.choose else 0

/-- Initial value $S_c(0) = A$ for `leftActiveS`. -/
theorem leftActiveS_zero {c A : ℝ} (hc : c < 0) (hA : A ≤ c) : leftActiveS c A 0 = A := by
  simp only [leftActiveS, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_leftActive_global hc hA).choose_spec.choose_spec.1

/-- Initial value $Y_c(0) = A$ for `leftActiveY`. -/
theorem leftActiveY_zero {c A : ℝ} (hc : c < 0) (hA : A ≤ c) : leftActiveY c A 0 = A := by
  simp only [leftActiveY, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_leftActive_global hc hA).choose_spec.choose_spec.2.1

/-- Forward derivative identity (`cnt-tw-l:003`) on $[0, \infty)$. -/
theorem leftActive_hasDerivWithinAt {c A : ℝ} (hc : c < 0) (hA : A ≤ c)
    {ξ : ℝ} (hξ : ξ ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (leftActiveS c A) (leftActiveY c A ξ) (Ici 0) ξ ∧
      HasDerivWithinAt (leftActiveY c A)
        (leftActiveS c A ξ - 1 + c / leftActiveY c A ξ) (Ici 0) ξ := by
  simp only [leftActiveS, leftActiveY, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_leftActive_global hc hA).choose_spec.choose_spec.2.2.1 ξ hξ

/-- Classical derivative identity (`cnt-tw-l:003`) on $(0, \infty)$. -/
theorem leftActive_hasDerivAt {c A : ℝ} (hc : c < 0) (hA : A ≤ c) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (leftActiveS c A) (leftActiveY c A ξ) ξ ∧
      HasDerivAt (leftActiveY c A) (leftActiveS c A ξ - 1 + c / leftActiveY c A ξ) ξ := by
  simp only [leftActiveS, leftActiveY, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_leftActive_global hc hA).choose_spec.choose_spec.2.2.2.1 ξ hξ

/-- Active-region bounds $Y_c(\xi) < A$, $S_c(\xi) < A$, and $0 < 1 - c / Y_c(\xi) < 1$ for
$\xi > 0$. -/
theorem leftActive_bounds {c A : ℝ} (hc : c < 0) (hA : A ≤ c) {ξ : ℝ} (hξ : 0 < ξ) :
    leftActiveY c A ξ < A ∧ leftActiveS c A ξ < A ∧
      0 < 1 - c / leftActiveY c A ξ ∧ 1 - c / leftActiveY c A ξ < 1 := by
  simp only [leftActiveS, leftActiveY, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_leftActive_global hc hA).choose_spec.choose_spec.2.2.2.2.1 ξ hξ

/-- Strict monotonicity of `leftActiveS`, `leftActiveY`, and `1 - c / leftActiveY` on
$[0, \infty)$. -/
theorem leftActive_strictAntiOn {c A : ℝ} (hc : c < 0) (hA : A ≤ c) :
    StrictAntiOn (leftActiveS c A) (Ici 0) ∧ StrictAntiOn (leftActiveY c A) (Ici 0) ∧
      StrictMonoOn (fun ξ ↦ 1 - c / leftActiveY c A ξ) (Ici 0) := by
  simp only [leftActiveS, leftActiveY, dite_eq_left (And.intro hc hA)]
  have h := (existsUnique_leftActive_global hc hA).choose_spec.choose_spec.2.2.2.2.2
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Quadratic lower growth (`cnt-tw-l:007`–`cnt-tw-l:009`) for `leftActiveY c A` on $(0, \infty)$.
-/
theorem leftActive_sqrt_bounds {c A : ℝ} (hc : c < 0) (hA : A ≤ c) {ξ : ℝ} (hξ : 0 < ξ) :
    leftActiveY c A ξ < A * Real.sqrt (1 + ξ ^ 2) ∧
      1 - c / (A * Real.sqrt (1 + ξ ^ 2)) < 1 - c / leftActiveY c A ξ := by
  simp only [leftActiveY, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_leftActive_global hc hA).choose_spec.choose_spec.2.2.2.2.2.2.2.2.1 ξ hξ

/-- Sharp two-sided exponential bounds (repaired `cnt-tw-l:010`–`cnt-tw-l:012`) on $(0, \infty)$. -/
theorem leftActive_exp_bounds {c A : ℝ} (hc : c < 0) (hA : A ≤ c) {ξ : ℝ} (hξ : 0 < ξ) :
    (2 * A - 1) * Real.exp ξ < leftActiveS c A ξ + leftActiveY c A ξ ∧
      leftActiveS c A ξ + leftActiveY c A ξ < 2 * A * Real.exp ξ ∧
      0 < leftActiveS c A ξ - leftActiveY c A ξ ∧ leftActiveS c A ξ - leftActiveY c A ξ < 1 ∧
      (2 * A - 1) * Real.exp ξ < leftActiveY c A ξ ∧ leftActiveY c A ξ < leftActiveS c A ξ ∧
      leftActiveS c A ξ < A * Real.exp ξ ∧
      1 - c / (A * Real.exp ξ) < 1 - c / leftActiveY c A ξ ∧
      1 - c / leftActiveY c A ξ < 1 - c / ((2 * A - 1) * Real.exp ξ) := by
  simp only [leftActiveS, leftActiveY, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_leftActive_global hc hA).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1 ξ hξ

/-- Specialized sharp exponential density bounds for $A = c < 0$:
$1 - e^{-\xi} < 1 - c / Y_c(\xi) < 1 + c / ((1 - 2c) e^\xi)$ for $\xi > 0$. -/
theorem leftActive_exp_bounds_self {c : ℝ} (hc : c < 0) {ξ : ℝ} (hξ : 0 < ξ) :
    1 - 1 / Real.exp ξ < 1 - c / leftActiveY c c ξ ∧
      1 - c / leftActiveY c c ξ < 1 + c / ((1 - 2 * c) * Real.exp ξ) := by
  have hb := leftActive_exp_bounds hc le_rfl hξ
  have h1 : 1 - c / (c * Real.exp ξ) = 1 - 1 / Real.exp ξ := by field_simp [hc.ne]
  have h2 : 1 - c / ((2 * c - 1) * Real.exp ξ) = 1 + c / ((1 - 2 * c) * Real.exp ξ) := by
    rw [show (2 * c - 1) * Real.exp ξ = -((1 - 2 * c) * Real.exp ξ) by ring, div_neg,
      sub_neg_eq_add]
  exact ⟨h1 ▸ hb.2.2.2.2.2.2.2.1, h2 ▸ hb.2.2.2.2.2.2.2.2⟩

/-- Right-asymptotics $(S_c, Y_c, 1 - c / Y_c) \to (-\infty, -\infty, 1^-)$ as $\xi \to +\infty$. -/
theorem leftActive_asymptotics {c A : ℝ} (hc : c < 0) (hA : A ≤ c) :
    Tendsto (leftActiveS c A) atTop atBot ∧ Tendsto (leftActiveY c A) atTop atBot ∧
      Tendsto (fun ξ ↦ 1 - c / leftActiveY c A ξ) atTop (𝓝[<] 1) ∧
      Tendsto (fun ξ ↦ 1 - c / leftActiveY c A ξ) atTop (𝓝 1) := by
  simp only [leftActiveS, leftActiveY, dite_eq_left (And.intro hc hA)]
  have h := (existsUnique_leftActive_global hc hA).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Global uniqueness of `(leftActiveS c A, leftActiveY c A)` on $[0, \infty)$. -/
theorem leftActive_unique {c A : ℝ} (hc : c < 0) (hA : A ≤ c) {S' Y' : ℝ → ℝ}
    (hS0 : S' 0 = A) (hY0 : Y' 0 = A)
    (hode : ∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S' (Y' ξ) (Ici 0) ξ ∧
      HasDerivWithinAt Y' (S' ξ - 1 + c / Y' ξ) (Ici 0) ξ) :
    ∀ ξ ∈ Ici (0 : ℝ), S' ξ = leftActiveS c A ξ ∧ Y' ξ = leftActiveY c A ξ := by
  simp only [leftActiveS, leftActiveY, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_leftActive_global hc hA).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    S' Y' hS0 hY0 hode

/-! ### Continuous left-going traveling semi-wave -/

/-- Continuous left-going traveling-wave density profile. -/
noncomputable def leftContSigma (c ξ : ℝ) : ℝ :=
  if ξ ≤ 0 then 0 else 1 - c / leftActiveY c c ξ

/-- Continuous left-going traveling-wave potential profile. -/
noncomputable def leftContS (c ξ : ℝ) : ℝ :=
  if ξ ≤ 0 then c * Real.exp ξ else leftActiveS c c ξ

/-- Pointwise evaluation of `leftContSigma` on $(-\infty, 0]$. -/
theorem leftContSigma_of_nonpos {c ξ : ℝ} (hξ : ξ ≤ 0) : leftContSigma c ξ = 0 := ite_eq_left hξ

/-- Pointwise evaluation of `leftContSigma` on $(0, \infty)$. -/
theorem leftContSigma_of_pos {c ξ : ℝ} (hξ : 0 < ξ) :
    leftContSigma c ξ = 1 - c / leftActiveY c c ξ := ite_eq_right hξ.not_ge

/-- Value of `leftContSigma` at $\xi = 0$: $\sigma_c(0) = 0$. -/
theorem leftContSigma_zero (c : ℝ) : leftContSigma c 0 = 0 := leftContSigma_of_nonpos le_rfl

/-- Pointwise evaluation of `leftContS` on $(-\infty, 0]$. -/
theorem leftContS_of_nonpos {c ξ : ℝ} (hξ : ξ ≤ 0) : leftContS c ξ = c * Real.exp ξ :=
  ite_eq_left hξ

/-- Pointwise evaluation of `leftContS` on $(0, \infty)$. -/
theorem leftContS_of_pos {c ξ : ℝ} (hξ : 0 < ξ) : leftContS c ξ = leftActiveS c c ξ :=
  ite_eq_right hξ.not_ge

/-- Value of `leftContS` at $\xi = 0$: $S_c(0) = c$. -/
theorem leftContS_zero (c : ℝ) : leftContS c 0 = c := by
  rw [leftContS_of_nonpos le_rfl, Real.exp_zero, mul_one]

/-- Global derivative of `leftContS c` for $c < 0$. -/
theorem leftContS_hasDerivAt {c : ℝ} (hc : c < 0) (ξ : ℝ) :
    HasDerivAt (leftContS c) (if ξ ≤ 0 then c * Real.exp ξ else leftActiveY c c ξ) ξ := by
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    exact ((Real.hasDerivAt_exp ξ).const_mul c).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iio 0, Iio_mem_nhds hlt, fun y hy ↦ leftContS_of_nonpos hy.le⟩)
  · rw [ite_eq_left le_rfl, Real.exp_zero, mul_one]
    exact hasDerivAt_ite_le (by simp [leftActiveS_zero hc le_rfl])
      (by simpa using ((Real.hasDerivAt_exp 0).const_mul c).hasDerivWithinAt)
      (by simpa [leftActiveY_zero hc le_rfl] using (leftActive_hasDerivWithinAt hc le_rfl le_rfl).1)
  · rw [ite_eq_right hgt.not_ge]
    exact (leftActive_hasDerivAt hc le_rfl hgt).1.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, Ioi_mem_nhds hgt, fun y hy ↦ leftContS_of_pos hy⟩)

/-- Explicit `deriv` formula for `leftContS c`. -/
theorem deriv_leftContS {c : ℝ} (hc : c < 0) (ξ : ℝ) :
    deriv (leftContS c) ξ = if ξ ≤ 0 then c * Real.exp ξ else leftActiveY c c ξ :=
  (leftContS_hasDerivAt hc ξ).deriv

/-- Global continuity of `leftContSigma c` for $c < 0$. -/
theorem continuous_leftContSigma {c : ℝ} (hc : c < 0) : Continuous (leftContSigma c) :=
  continuous_ite_le continuousOn_const
    (continuousOn_const.sub (continuousOn_const.div
      (fun ξ hξ ↦ (leftActive_hasDerivWithinAt hc le_rfl hξ).2.continuousWithinAt)
      (fun ξ hξ ↦ (eq_or_lt_of_le hξ).elim
        (fun h0 ↦ by rw [← h0, leftActiveY_zero hc le_rfl]; exact hc.ne)
        (fun hpos ↦ ((leftActive_bounds hc le_rfl hpos).1.trans hc).ne))))
    (by rw [leftActiveY_zero hc le_rfl, div_self hc.ne, sub_self])

/-- $C^1$ regularity of `leftContS c` for $c < 0$. -/
theorem contDiff_leftContS {c : ℝ} (hc : c < 0) : ContDiff ℝ 1 (leftContS c) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun ξ ↦ (leftContS_hasDerivAt hc ξ).differentiableAt, ?_⟩
  rw [show deriv (leftContS c) = fun ξ ↦ if ξ ≤ 0 then c * Real.exp ξ else leftActiveY c c ξ
    from funext (deriv_leftContS hc)]
  exact continuous_ite_le (continuousOn_const.mul Real.continuous_exp.continuousOn)
    (fun ξ hξ ↦ (leftActive_hasDerivWithinAt hc le_rfl hξ).2.continuousWithinAt)
    (by simp [leftActiveY_zero hc le_rfl])

/-- Zero-flux identity for `(leftContSigma c, leftContS c)` on all of $\mathbb{R}$. -/
private lemma leftCont_zero_flux {c : ℝ} (hc : c < 0) (ξ : ℝ) :
    -c * leftContSigma c ξ + logisticFlux (leftContSigma c ξ) * deriv (leftContS c) ξ = 0 := by
  rw [deriv_leftContS hc, logisticFlux_apply]
  by_cases hξ : ξ ≤ 0
  · rw [leftContSigma_of_nonpos hξ, ite_eq_left hξ]; ring
  · have hpos : 0 < ξ := lt_of_not_ge hξ
    rw [leftContSigma_of_pos hpos, ite_eq_right hξ]
    have hYne : leftActiveY c c ξ ≠ 0 := ((leftActive_bounds hc le_rfl hpos).1.trans hc).ne
    field_simp [hYne]; ring

/-- `(leftContSigma c, leftContS c)` is an entropy traveling wave with interface set `{0}`. -/
theorem leftCont_isEntropyTravelingWave {c : ℝ} (hc : c < 0) :
    IsEntropyTravelingWave c {0} (leftContSigma c) (leftContS c) := by
  rw [isEntropyTravelingWave_iff]
  refine ⟨fun ξ ↦ ?_, contDiff_leftContS hc, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · by_cases hle : ξ ≤ 0
    · rw [leftContSigma_of_nonpos hle]; exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < ξ := lt_of_not_ge hle
      rw [leftContSigma_of_pos hpos]
      exact ⟨(leftActive_bounds hc le_rfl hpos).2.2.1.le,
        (leftActive_bounds hc le_rfl hpos).2.2.2.le⟩
  · have hflux : HasDerivAt (fun y ↦ -c * leftContSigma c y +
        logisticFlux (leftContSigma c y) * deriv (leftContS c) y) 0 ξ := by
      simpa only [show (fun y ↦ -c * leftContSigma c y +
        logisticFlux (leftContSigma c y) * deriv (leftContS c) y) = fun _ ↦ (0 : ℝ)
        from funext (leftCont_zero_flux hc)] using hasDerivAt_const ξ (0 : ℝ)
    rcases lt_or_gt_of_ne (show ξ ≠ 0 from hξ) with hlt | hgt
    · refine ⟨((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Iio 0, Iio_mem_nhds hlt, fun y hy ↦ leftContSigma_of_nonpos hy.le⟩)).differentiableAt,
        hflux, ?_⟩
      rw [leftContS_of_nonpos hlt.le, leftContSigma_of_nonpos hlt.le, sub_zero]
      exact ((Real.hasDerivAt_exp ξ).const_mul c).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Iio 0, Iio_mem_nhds hlt, fun y hy ↦ by rw [deriv_leftContS hc, ite_eq_left hy.le]⟩)
    · have hYne : leftActiveY c c ξ ≠ 0 := ((leftActive_bounds hc le_rfl hgt).1.trans hc).ne
      refine ⟨(((differentiableAt_const (1 : ℝ)).sub ((differentiableAt_const c).div
          (leftActive_hasDerivAt hc le_rfl hgt).2.differentiableAt hYne)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioi 0, Ioi_mem_nhds hgt, fun y hy ↦ leftContSigma_of_pos hy⟩)), hflux, ?_⟩
      rw [leftContS_of_pos hgt, leftContSigma_of_pos hgt]
      exact ((leftActive_hasDerivAt hc le_rfl hgt).2.congr_deriv
        (by ring : leftActiveS c c ξ - 1 + c / leftActiveY c c ξ =
          leftActiveS c c ξ - (1 - c / leftActiveY c c ξ))).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioi 0, Ioi_mem_nhds hgt, fun y hy ↦ by rw [deriv_leftContS hc, ite_eq_right hy.not_ge]⟩)
  · have h0 : ξ = 0 := hξ; subst h0
    have hσ0 : leftContSigma c 0 = 0 := leftContSigma_of_nonpos le_rfl
    have hlim0 : HasOneSidedLimits (leftContSigma c) 0 0 0 := by
      have h := hasOneSidedLimits_of_continuousAt
        ((continuous_leftContSigma hc).continuousAt (x := 0))
      rwa [hσ0] at h
    exact ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, hlim0, Or.inl hσ0,
      ⟨by ring, by ring, by ring⟩, fun σ₀ _ ↦ by simp⟩

/-- Left vacuum far-field condition for `(leftContSigma c, leftContS c)`. -/
theorem leftCont_isLeftFarField {c : ℝ} (hc : c < 0) :
    IsLeftFarField 0 (leftContSigma c) (leftContS c) := by
  rw [isLeftFarField_iff]
  have hexp0 : Tendsto (fun ξ ↦ c * Real.exp ξ) atBot (𝓝 0) := by
    simpa using tendsto_const_nhds (x := c).mul Real.tendsto_exp_atBot
  refine ⟨tendsto_const_nhds.congr'
      ((eventually_le_atBot (0 : ℝ)).mono fun ξ hξ ↦ (leftContSigma_of_nonpos hξ).symm),
    hexp0.congr' ((eventually_le_atBot (0 : ℝ)).mono fun ξ hξ ↦ (leftContS_of_nonpos hξ).symm),
    hexp0.congr' ((eventually_le_atBot (0 : ℝ)).mono fun ξ hξ ↦ by
      rw [deriv_leftContS hc, ite_eq_left hξ])⟩

/-- `(leftContSigma c, leftContS c)` is a one-sided traveling semi-wave attached to vacuum at
$-\infty$. -/
theorem leftCont_isOneSidedTravelingSemiWave {c : ℝ} (hc : c < 0) :
    IsOneSidedTravelingSemiWave c 0 {0} (leftContSigma c) (leftContS c) :=
  ⟨⟨le_rfl, zero_le_one⟩, leftCont_isEntropyTravelingWave hc, Or.inl (leftCont_isLeftFarField hc)⟩

/-- Left-going continuous traveling wave: for any $c < 0$, there exists a continuous global
entropy traveling-wave profile $(\sigma_c, S_c)$ with vacuum left far field satisfying
$\sigma_c(\xi) = 0$ and $S_c(\xi) = c e^\xi$ for $\xi \le 0$,
$Y_c(\xi) = \partial_\xi S_c(\xi) < c < 0$ and $0 < \sigma_c(\xi) < 1$ for $\xi > 0$, and
$(S_c, Y_c, \sigma_c) \to (-\infty, -\infty, 1^-)$ as $\xi \to +\infty$. -/
theorem prop_leftGoing_continuous_tw {c : ℝ} (hc : c < 0) :
    ∃ σ_c S_c : ℝ → ℝ,
      Continuous σ_c ∧ ContDiff ℝ 1 S_c ∧
      IsEntropyTravelingWave c {0} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
      IsOneSidedTravelingSemiWave c 0 {0} σ_c S_c ∧
      (∀ ξ ≤ 0, σ_c ξ = 0 ∧ S_c ξ = c * Real.exp ξ) ∧ S_c 0 = c ∧ deriv S_c 0 = c ∧
      (∀ ξ > 0, HasDerivAt S_c (deriv S_c ξ) ξ ∧
        HasDerivAt (deriv S_c) (S_c ξ - 1 + c / deriv S_c ξ) ξ ∧
        σ_c ξ = 1 - c / deriv S_c ξ ∧ deriv S_c ξ < c ∧ 0 < σ_c ξ ∧ σ_c ξ < 1) ∧
      Tendsto S_c atTop atBot ∧ Tendsto (deriv S_c) atTop atBot ∧
      Tendsto σ_c atTop (𝓝[<] 1) := by
  have htw := leftCont_isEntropyTravelingWave hc
  obtain ⟨hS_bot, hY_bot, hσ_bot, _⟩ := leftActive_asymptotics hc le_rfl
  refine ⟨leftContSigma c, leftContS c, continuous_leftContSigma hc, contDiff_leftContS hc,
    htw, leftCont_isLeftFarField hc, leftCont_isOneSidedTravelingSemiWave hc,
    fun ξ hξ ↦ ⟨leftContSigma_of_nonpos hξ, leftContS_of_nonpos hξ⟩,
    leftContS_zero c, by rw [deriv_leftContS hc, ite_eq_left le_rfl, Real.exp_zero, mul_one],
    fun ξ hξ ↦ ?_,
    hS_bot.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ (leftContS_of_pos hξ).symm),
    hY_bot.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ by
      rw [deriv_leftContS hc, ite_eq_right hξ.not_ge]),
    hσ_bot.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ (leftContSigma_of_pos hξ).symm)⟩
  have hYeq : deriv (leftContS c) ξ = leftActiveY c c ξ := by
    rw [deriv_leftContS hc, ite_eq_right hξ.not_ge]
  have hσeq : leftContSigma c ξ = 1 - c / deriv (leftContS c) ξ := by
    rw [leftContSigma_of_pos hξ, hYeq]
  have hSxx := (htw.2.2.1 ξ hξ.ne').2.2; rw [hσeq] at hSxx
  have hb := leftActive_bounds hc le_rfl hξ
  exact ⟨(leftContS_hasDerivAt hc ξ).congr_deriv (deriv_leftContS hc ξ).symm,
    hSxx.congr_deriv (by ring), hσeq, hYeq ▸ hb.1,
    leftContSigma_of_pos hξ ▸ hb.2.2.1, leftContSigma_of_pos hξ ▸ hb.2.2.2⟩

/-! ### Repaired single-jump left-going traveling semi-wave under `(2.4)` -/

private lemma hasDerivAt_cosh_sinh_left (A B a y : ℝ) :
    HasDerivAt (fun t ↦ A * Real.cosh (t - a) + B * Real.sinh (t - a))
        (A * Real.sinh (y - a) + B * Real.cosh (y - a)) y ∧
      HasDerivAt (fun t ↦ A * Real.sinh (t - a) + B * Real.cosh (t - a))
        (A * Real.cosh (y - a) + B * Real.sinh (y - a)) y := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - a) 1 y := (hasDerivAt_id' y).sub_const a
  have hc : HasDerivAt (fun t ↦ Real.cosh (t - a)) (Real.sinh (y - a)) y := by
    simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_cosh (y - a)).comp y hsub
  have hs : HasDerivAt (fun t ↦ Real.sinh (t - a)) (Real.cosh (y - a)) y := by
    simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_sinh (y - a)).comp y hsub
  exact ⟨(hc.const_mul A).add (hs.const_mul B), (hs.const_mul A).add (hc.const_mul B)⟩

/-- Shifted left-going single-jump density profile (continuous active profile on $[\xi_0, \xi_1]$
with an entropy-admissible downward jump to vacuum at $\xi_1$). -/
noncomputable def leftJumpSigma (c ξ₀ ξ₁ ξ : ℝ) : ℝ :=
  if ξ ≤ ξ₀ then 0 else if ξ ≤ ξ₁ then 1 - c / leftActiveY c c (ξ - ξ₀) else 0

/-- Shifted left-going single-jump potential profile solving the vacuum ODE $S'' = S$ on
$(-\infty, \xi_0) \cup (\xi_1, \infty)$ and the active ODE on $(\xi_0, \xi_1)$. -/
noncomputable def leftJumpS (c ξ₀ ξ₁ ξ : ℝ) : ℝ :=
  if ξ ≤ ξ₀ then c * Real.exp (ξ - ξ₀)
  else if ξ ≤ ξ₁ then leftActiveS c c (ξ - ξ₀)
  else leftActiveS c c (ξ₁ - ξ₀) * Real.cosh (ξ - ξ₁) +
    leftActiveY c c (ξ₁ - ξ₀) * Real.sinh (ξ - ξ₁)

private lemma leftJumpSigma_eq_ite (c ξ₀ ξ₁ ξ : ℝ) :
    leftJumpSigma c ξ₀ ξ₁ ξ = if ξ ≤ ξ₁ then leftContSigma c (ξ - ξ₀) else 0 := by
  dsimp [leftJumpSigma, leftContSigma]; split_ifs <;> first | rfl | linarith

private lemma leftJumpS_eq_ite {c ξ₀ ξ₁ : ℝ} (hξ : ξ₀ < ξ₁) (ξ : ℝ) :
    leftJumpS c ξ₀ ξ₁ ξ =
      if ξ ≤ ξ₁ then leftContS c (ξ - ξ₀)
      else leftActiveS c c (ξ₁ - ξ₀) * Real.cosh (ξ - ξ₁) +
        leftActiveY c c (ξ₁ - ξ₀) * Real.sinh (ξ - ξ₁) := by
  dsimp [leftJumpS, leftContS]; split_ifs <;> first | rfl | linarith

/-- Global derivative of `leftJumpS c ξ₀ ξ₁` for $c < 0$ and $\xi_0 < \xi_1$. -/
theorem leftJumpS_hasDerivAt {c ξ₀ ξ₁ : ℝ} (hc : c < 0) (hξ : ξ₀ < ξ₁) (ξ : ℝ) :
    HasDerivAt (leftJumpS c ξ₀ ξ₁)
      (if ξ ≤ ξ₁ then deriv (leftContS c) (ξ - ξ₀)
       else leftActiveS c c (ξ₁ - ξ₀) * Real.sinh (ξ - ξ₁) +
         leftActiveY c c (ξ₁ - ξ₀) * Real.cosh (ξ - ξ₁)) ξ := by
  rw [show leftJumpS c ξ₀ ξ₁ = fun y ↦ if y ≤ ξ₁ then leftContS c (y - ξ₀)
      else leftActiveS c c (ξ₁ - ξ₀) * Real.cosh (y - ξ₁) +
        leftActiveY c c (ξ₁ - ξ₀) * Real.sinh (y - ξ₁)
    from funext (leftJumpS_eq_ite hξ)]
  have hleft_d : ∀ y : ℝ, HasDerivAt (fun t ↦ leftContS c (t - ξ₀))
      (deriv (leftContS c) (y - ξ₀)) y := fun y ↦ by
    simpa only [Function.comp_def, mul_one] using
      ((leftContS_hasDerivAt hc (y - ξ₀)).congr_deriv
        (deriv_leftContS hc (y - ξ₀)).symm).comp y ((hasDerivAt_id' y).sub_const ξ₀)
  rcases lt_trichotomy ξ ξ₁ with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    exact (hleft_d ξ).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Iio ξ₁, Iio_mem_nhds hlt, fun y hy ↦ ite_eq_left hy.le⟩)
  · rw [ite_eq_left le_rfl]
    have hpos : 0 < ξ - ξ₀ := sub_pos.mpr hξ
    have hmatch : leftContS c (ξ - ξ₀) = leftActiveS c c (ξ - ξ₀) * Real.cosh (ξ - ξ) +
        leftActiveY c c (ξ - ξ₀) * Real.sinh (ξ - ξ) := by
      rw [leftContS_of_pos hpos, sub_self, Real.cosh_zero, Real.sinh_zero]; ring
    have hd_eq : leftActiveS c c (ξ - ξ₀) * Real.sinh (ξ - ξ) +
        leftActiveY c c (ξ - ξ₀) * Real.cosh (ξ - ξ) = deriv (leftContS c) (ξ - ξ₀) := by
      rw [sub_self, Real.sinh_zero, Real.cosh_zero, deriv_leftContS hc, ite_eq_right hpos.not_ge]
      ring
    exact hasDerivAt_ite_le hmatch (hleft_d ξ).hasDerivWithinAt
      (hd_eq ▸ (hasDerivAt_cosh_sinh_left _ _ ξ ξ).1.hasDerivWithinAt)
  · rw [ite_eq_right hgt.not_ge]
    exact (hasDerivAt_cosh_sinh_left _ _ ξ₁ ξ).1.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi ξ₁, Ioi_mem_nhds hgt, fun y hy ↦ ite_eq_right hy.not_ge⟩)

/-- Explicit `deriv` formula for `leftJumpS c ξ₀ ξ₁`. -/
theorem deriv_leftJumpS {c ξ₀ ξ₁ : ℝ} (hc : c < 0) (hξ : ξ₀ < ξ₁) (ξ : ℝ) :
    deriv (leftJumpS c ξ₀ ξ₁) ξ =
      if ξ ≤ ξ₁ then deriv (leftContS c) (ξ - ξ₀)
      else leftActiveS c c (ξ₁ - ξ₀) * Real.sinh (ξ - ξ₁) +
        leftActiveY c c (ξ₁ - ξ₀) * Real.cosh (ξ - ξ₁) :=
  (leftJumpS_hasDerivAt hc hξ ξ).deriv

/-- $C^1$ regularity of `leftJumpS c ξ₀ ξ₁` for $c < 0$ and $\xi_0 < \xi_1$. -/
theorem contDiff_leftJumpS {c ξ₀ ξ₁ : ℝ} (hc : c < 0) (hξ : ξ₀ < ξ₁) :
    ContDiff ℝ 1 (leftJumpS c ξ₀ ξ₁) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun ξ ↦ (leftJumpS_hasDerivAt hc hξ ξ).differentiableAt, ?_⟩
  rw [show deriv (leftJumpS c ξ₀ ξ₁) = fun ξ ↦
      if ξ ≤ ξ₁ then deriv (leftContS c) (ξ - ξ₀)
      else leftActiveS c c (ξ₁ - ξ₀) * Real.sinh (ξ - ξ₁) +
        leftActiveY c c (ξ₁ - ξ₀) * Real.cosh (ξ - ξ₁)
    from funext (deriv_leftJumpS hc hξ)]
  have hY_cont : Continuous (deriv (leftContS c)) :=
    (contDiff_leftContS hc).continuous_deriv le_rfl
  exact continuous_ite_le (hY_cont.comp (continuous_id.sub continuous_const)).continuousOn
    ((continuous_const.mul (Real.continuous_sinh.comp (continuous_id.sub continuous_const))).add
      (continuous_const.mul (Real.continuous_cosh.comp
        (continuous_id.sub continuous_const)))).continuousOn
    (by rw [deriv_leftContS hc, ite_eq_right (sub_pos.mpr hξ).not_ge, sub_self,
      Real.sinh_zero, Real.cosh_zero]; ring)

/-- Left-going single-jump traveling wave under the distributional entropy inequality: for any
$c < 0$ and $\xi_0 < \xi_1$, there exists a one-sided entropy traveling semi-wave $(\sigma_c, S_c)$
with jump set $\{\xi_0, \xi_1\}$ satisfying $\sigma_c = 0$ on
$(-\infty, \xi_0] \cup (\xi_1, \infty)$, $\sigma_c$ continuous and strictly increasing on
$[\xi_0, \xi_1)$, continuous at every $\xi \ne \xi_1$, with a single entropy-admissible downward
jump at $\xi_1$, solving the active ODE on $(\xi_0, \xi_1)$ and the vacuum ODE $S'' = S$ on
$(\xi_1, \infty)$ with two-sided negative exponential growth $-e^\xi$ as $\xi \to +\infty$. -/
theorem prop_leftGoing_jump_tw {c ξ₀ ξ₁ : ℝ} (hc : c < 0) (hξ : ξ₀ < ξ₁) :
    ∃ σ_c S_c : ℝ → ℝ,
      IsEntropyTravelingWave c {ξ₀, ξ₁} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
      IsOneSidedTravelingSemiWave c 0 {ξ₀, ξ₁} σ_c S_c ∧
      (∀ ξ ≤ ξ₀, σ_c ξ = 0) ∧ (∀ ξ > ξ₁, σ_c ξ = 0) ∧
      ContinuousOn σ_c (Ico ξ₀ ξ₁) ∧ StrictMonoOn σ_c (Ico ξ₀ ξ₁) ∧ ContinuousAt σ_c ξ₀ ∧
      0 < σ_c ξ₁ ∧ σ_c ξ₁ < 1 ∧
      Tendsto σ_c (𝓝[<] ξ₁) (𝓝 (σ_c ξ₁)) ∧ Tendsto σ_c (𝓝[>] ξ₁) (𝓝 0) ∧
      ¬ ContinuousAt σ_c ξ₁ ∧ (∀ ξ ≠ ξ₁, ContinuousAt σ_c ξ) ∧
      (∀ ξ ∈ Ioo ξ₀ ξ₁, HasDerivAt S_c (deriv S_c ξ) ξ ∧
        HasDerivAt (deriv S_c) (S_c ξ - 1 + c / deriv S_c ξ) ξ ∧
        σ_c ξ = 1 - c / deriv S_c ξ ∧ deriv S_c ξ < c ∧ 0 < σ_c ξ ∧ σ_c ξ < 1) ∧
      (∀ ξ > ξ₁, HasDerivAt S_c (deriv S_c ξ) ξ ∧ HasDerivAt (deriv S_c) (S_c ξ) ξ ∧
        S_c ξ < c ∧ deriv S_c ξ < c) ∧
      (∃ c₁ > 0, ∀ ξ ≥ ξ₁, S_c ξ ≤ -c₁ * Real.exp ξ ∧ deriv S_c ξ ≤ -c₁ * Real.exp ξ) ∧
      (∃ c₂ > 0, ∀ ξ ≥ ξ₁, -c₂ * Real.exp ξ ≤ S_c ξ ∧ -c₂ * Real.exp ξ ≤ deriv S_c ξ) ∧
      Tendsto S_c atTop atBot ∧ Tendsto (deriv S_c) atTop atBot := by
  let σ_c := leftJumpSigma c ξ₀ ξ₁
  let S_c := leftJumpS c ξ₀ ξ₁
  have hL_pos : 0 < ξ₁ - ξ₀ := sub_pos.mpr hξ
  have hY₁_lt : leftActiveY c c (ξ₁ - ξ₀) < c := (leftActive_bounds hc le_rfl hL_pos).1
  have hS₁_lt : leftActiveS c c (ξ₁ - ξ₀) < c := (leftActive_bounds hc le_rfl hL_pos).2.1
  have hσ_le : ∀ {y}, y ≤ ξ₁ → σ_c y = leftContSigma c (y - ξ₀) := fun {y} hy ↦ by
    dsimp [σ_c]; rw [leftJumpSigma_eq_ite, ite_eq_left hy]
  have hσ_gt : ∀ {y}, ξ₁ < y → σ_c y = 0 := fun {y} hy ↦ by
    dsimp [σ_c]; rw [leftJumpSigma_eq_ite, ite_eq_right hy.not_ge]
  have hS'_le : ∀ {y}, y ≤ ξ₁ → deriv S_c y = deriv (leftContS c) (y - ξ₀) := fun {y} hy ↦ by
    dsimp [S_c]; rw [deriv_leftJumpS hc hξ, ite_eq_left hy]
  have hσ₁_eq : σ_c ξ₁ = 1 - c / leftActiveY c c (ξ₁ - ξ₀) := by
    rw [hσ_le le_rfl, leftContSigma_of_pos hL_pos]
  have hσ₁_bds : 0 < σ_c ξ₁ ∧ σ_c ξ₁ < 1 :=
    ⟨hσ₁_eq ▸ (leftActive_bounds hc le_rfl hL_pos).2.2.1,
      hσ₁_eq ▸ (leftActive_bounds hc le_rfl hL_pos).2.2.2⟩
  have hSξ₁ : S_c ξ₁ = leftActiveS c c (ξ₁ - ξ₀) := by
    dsimp [S_c]; rw [leftJumpS_eq_ite hξ, ite_eq_left le_rfl, leftContS_of_pos hL_pos]
  have hS'ξ₁ : deriv S_c ξ₁ = leftActiveY c c (ξ₁ - ξ₀) := by
    rw [hS'_le le_rfl, deriv_leftContS hc, ite_eq_right hL_pos.not_ge]
  have hS_c1 : ContDiff ℝ 1 S_c := contDiff_leftJumpS hc hξ
  have htw_cont := leftCont_isEntropyTravelingWave hc
  have hσ_shift : Continuous (fun y ↦ leftContSigma c (y - ξ₀)) :=
    (continuous_leftContSigma hc).comp (continuous_id.sub continuous_const)
  have hflux_zero : ∀ y, -c * σ_c y + logisticFlux (σ_c y) * deriv S_c y = 0 := fun y ↦ by
    by_cases hy : y ≤ ξ₁
    · rw [hσ_le hy, hS'_le hy]; exact leftCont_zero_flux hc (y - ξ₀)
    · rw [hσ_gt (lt_of_not_ge hy), logisticFlux_zero]; ring
  have hSxx_gt : ∀ ξ > ξ₁, HasDerivAt (deriv S_c) (S_c ξ) ξ := fun ξ hξ1 ↦ by
    have hSξ : S_c ξ = leftActiveS c c (ξ₁ - ξ₀) * Real.cosh (ξ - ξ₁) +
        leftActiveY c c (ξ₁ - ξ₀) * Real.sinh (ξ - ξ₁) := by
      dsimp [S_c]; rw [leftJumpS_eq_ite hξ, ite_eq_right hξ1.not_ge]
    rw [hSξ]
    exact (hasDerivAt_cosh_sinh_left _ _ ξ₁ ξ).2.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi ξ₁, Ioi_mem_nhds hξ1, fun y hy ↦ by
        dsimp [S_c]; rw [deriv_leftJumpS hc hξ, ite_eq_right hy.not_ge]⟩)
  have hlim_lt : Tendsto σ_c (𝓝[<] ξ₁) (𝓝 (σ_c ξ₁)) := by
    have h1 : Tendsto (fun y ↦ leftContSigma c (y - ξ₀)) (𝓝[<] ξ₁) (𝓝 (σ_c ξ₁)) := by
      rw [hσ_le le_rfl]; exact hσ_shift.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (hσ_le hy.le).symm
  have hlim_gt : Tendsto σ_c (𝓝[>] ξ₁) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (hσ_gt hy).symm
  have hcont_ne : ∀ ξ ≠ ξ₁, ContinuousAt σ_c ξ := fun ξ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hσ_shift.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iio ξ₁, Iio_mem_nhds hlt, fun y hy ↦ (hσ_le hy.le).symm⟩)
    · exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi ξ₁, Ioi_mem_nhds hgt, fun y hy ↦ (hσ_gt hy).symm⟩)
  have htw : IsEntropyTravelingWave c {ξ₀, ξ₁} σ_c S_c := by
    rw [isEntropyTravelingWave_iff]
    refine ⟨fun ξ ↦ ?_, hS_c1, fun ξ hξ_not ↦ ?_, fun ξ hξ_mem ↦ ?_⟩
    · by_cases h1 : ξ ≤ ξ₁
      · rw [hσ_le h1]; exact htw_cont.1 (ξ - ξ₀)
      · rw [hσ_gt (lt_of_not_ge h1)]; exact ⟨le_rfl, zero_le_one⟩
    · have hflux : HasDerivAt (fun y ↦ -c * σ_c y + logisticFlux (σ_c y) * deriv S_c y) 0 ξ := by
        simpa only [show (fun y ↦ -c * σ_c y + logisticFlux (σ_c y) * deriv S_c y) = fun _ ↦ (0 : ℝ)
          from funext hflux_zero] using hasDerivAt_const ξ (0 : ℝ)
      rcases lt_or_gt_of_ne (show ξ ≠ ξ₁ from fun h ↦ hξ_not (by simp [h])) with hlt | hgt
      · obtain ⟨hσ_d0, _, hSxx0⟩ :=
          htw_cont.2.2.1 (ξ - ξ₀) (sub_ne_zero.mpr fun h ↦ hξ_not (by simp [h]))
        have hcomp : HasDerivAt (fun y ↦ deriv (leftContS c) (y - ξ₀))
            (leftContS c (ξ - ξ₀) - leftContSigma c (ξ - ξ₀)) ξ := by
          simpa only [Function.comp_def, mul_one] using
            hSxx0.comp ξ ((hasDerivAt_id' ξ).sub_const ξ₀)
        have hval : S_c ξ - σ_c ξ = leftContS c (ξ - ξ₀) - leftContSigma c (ξ - ξ₀) := by
          rw [hσ_le hlt.le]; dsimp [S_c]; rw [leftJumpS_eq_ite hξ, ite_eq_left hlt.le]
        have hσ_shift_d : DifferentiableAt ℝ (fun y ↦ leftContSigma c (y - ξ₀)) ξ := by
          simpa only [Function.comp_def] using
            hσ_d0.comp ξ ((hasDerivAt_id' ξ).sub_const ξ₀).differentiableAt
        exact ⟨hσ_shift_d.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨Iio ξ₁, Iio_mem_nhds hlt, fun y hy ↦ hσ_le hy.le⟩),
          hflux, hval ▸ hcomp.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Iio ξ₁, Iio_mem_nhds hlt, fun y hy ↦ hS'_le hy.le⟩)⟩
      · exact ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Ioi ξ₁, Ioi_mem_nhds hgt, fun y hy ↦ hσ_gt hy⟩),
          hflux, by rw [hσ_gt hgt, sub_zero]; exact hSxx_gt ξ hgt⟩
    · rcases hξ_mem with rfl | rfl
      · have hσ0 : σ_c ξ = 0 := by rw [hσ_le hξ.le, sub_self, leftContSigma_of_nonpos le_rfl]
        have hlim0 : HasOneSidedLimits σ_c ξ 0 0 := by
          have h := hasOneSidedLimits_of_continuousAt (hcont_ne ξ hξ.ne); rwa [hσ0] at h
        exact ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, hlim0, Or.inl hσ0,
          ⟨by ring, by ring, by ring⟩, fun σ₀ _ ↦ by simp⟩
      · have hM : σ_c ξ ∈ Icc (0 : ℝ) 1 := ⟨hσ₁_bds.1.le, hσ₁_bds.2.le⟩
        have hP : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hadm : HasAdmissibleJump c (σ_c ξ) 0 (S_c ξ) (S_c ξ) (deriv S_c ξ) (deriv S_c ξ) := by
          rw [hasAdmissibleJump_iff, hS'ξ₁]
          refine ⟨by ring, by ring, fun _ ↦ ?_, fun hlt ↦ by linarith [hσ₁_bds.1],
            fun _ ↦ (hY₁_lt.trans hc).le⟩
          rw [hσ₁_eq]; field_simp [(hY₁_lt.trans hc).ne]; ring
        obtain ⟨hRH, hEnt⟩ := (hasRHJump_and_kruzkov_iff_admissible hM hP).mpr hadm
        exact ⟨σ_c ξ, 0, hM, hP, ⟨hlim_lt, hlim_gt⟩, Or.inl rfl, hRH, hEnt⟩
  have hff : IsLeftFarField 0 σ_c S_c := by
    rw [isLeftFarField_iff]
    have hshift : Tendsto (fun y : ℝ ↦ y - ξ₀) atBot atBot :=
      tendsto_atBot_add_const_right atBot (-ξ₀) tendsto_id
    have hff0 := leftCont_isLeftFarField hc
    refine ⟨(hff0.1.comp hshift).congr' ((eventually_le_atBot ξ₁).mono fun y hy ↦ (hσ_le hy).symm),
      (hff0.2.1.comp hshift).congr' ((eventually_le_atBot ξ₁).mono fun y hy ↦ by
        dsimp [S_c]; rw [leftJumpS_eq_ite hξ, ite_eq_left hy]),
      (hff0.2.2.comp hshift).congr' ((eventually_le_atBot ξ₁).mono fun y hy ↦ (hS'_le hy).symm)⟩
  obtain ⟨hneg_gt, ⟨c₁, hc₁, hlo⟩, ⟨c₂, hc₂, hhi⟩⟩ :=
    vacuum_ode_neg_growth_on_Ioi hS_c1 hc (hSξ₁ ▸ hS₁_lt) (hS'ξ₁ ▸ hY₁_lt) hSxx_gt
  refine ⟨σ_c, S_c, htw, hff, ⟨⟨le_rfl, zero_le_one⟩, htw, Or.inl hff⟩,
    fun ξ hξ0 ↦ by rw [hσ_le (hξ0.trans hξ.le), leftContSigma_of_nonpos (sub_nonpos.mpr hξ0)],
    fun ξ hξ1 ↦ hσ_gt hξ1, fun ξ hξm ↦ (hcont_ne ξ hξm.2.ne).continuousWithinAt,
    fun a ha b hb hab ↦ ?_, hcont_ne ξ₀ hξ.ne, hσ₁_bds.1, hσ₁_bds.2, hlim_lt, hlim_gt,
    fun hcont ↦ by
      have h0 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim_gt
      linarith [hσ₁_bds.1],
    hcont_ne, fun ξ hξm ↦ ?_,
    fun ξ hξ1 ↦ ⟨(leftJumpS_hasDerivAt hc hξ ξ).congr_deriv (deriv_leftJumpS hc hξ ξ).symm,
      hSxx_gt ξ hξ1, (hneg_gt ξ hξ1.le).1, (hneg_gt ξ hξ1.le).2⟩,
    ⟨c₁, hc₁, hlo⟩, ⟨c₂, hc₂, hhi⟩,
    tendsto_atBot_mono' atTop ((eventually_ge_atTop ξ₁).mono fun ξ hξ1 ↦ (hlo ξ hξ1).1)
      (Real.tendsto_exp_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₁)),
    tendsto_atBot_mono' atTop ((eventually_ge_atTop ξ₁).mono fun ξ hξ1 ↦ (hlo ξ hξ1).2)
      (Real.tendsto_exp_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₁))⟩
  · have hval : ∀ y ∈ Ico ξ₀ ξ₁, σ_c y = 1 - c / leftActiveY c c (y - ξ₀) := fun y hy ↦ by
      rw [hσ_le hy.2.le]
      rcases eq_or_lt_of_le hy.1 with rfl | hgt
      · rw [sub_self, leftContSigma_of_nonpos le_rfl, leftActiveY_zero hc le_rfl, div_self hc.ne,
          sub_self]
      · exact leftContSigma_of_pos (sub_pos.mpr hgt)
    rw [hval a ha, hval b hb]
    exact (leftActive_strictAntiOn hc le_rfl).2.2 (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.1)
      (sub_lt_sub_right hab ξ₀)
  · have hsub_pos : 0 < ξ - ξ₀ := sub_pos.mpr hξm.1
    have hS'ξ : deriv S_c ξ = leftActiveY c c (ξ - ξ₀) := by
      rw [hS'_le hξm.2.le, deriv_leftContS hc, ite_eq_right hsub_pos.not_ge]
    have hσξ : σ_c ξ = 1 - c / leftActiveY c c (ξ - ξ₀) := by
      rw [hσ_le hξm.2.le, leftContSigma_of_pos hsub_pos]
    have hSxx := (htw.2.2.1 ξ (by simp [hξm.1.ne', hξm.2.ne])).2.2
    rw [hσξ, ← hS'ξ] at hSxx
    have hb := leftActive_bounds hc le_rfl hsub_pos
    exact ⟨(leftJumpS_hasDerivAt hc hξ ξ).congr_deriv (deriv_leftJumpS hc hξ ξ).symm,
      hSxx.congr_deriv (by ring), hS'ξ ▸ hσξ, hS'ξ ▸ hb.1,
      hσξ ▸ hb.2.2.1, hσξ ▸ hb.2.2.2⟩

/-! ### Jump exclusions and at-most-one-jump classification for $c < 0$ -/

/-- Exclusion of vacuum-to-active jumps for left-going ($c < 0$) entropy traveling waves with
vacuum left far field under the distributional entropy inequality. -/
theorem no_vacuum_to_active_jump_of_neg {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hc : c < 0) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ₀ σPlus : ℝ}
    (hlim : HasOneSidedLimits σ ξ₀ 0 σPlus) (hpos : 0 < σPlus) : False :=
  (prop_no_jump_tw_of_neg hc htw hJ hff hlim hpos.ne).1.ne' rfl

/-- Global vacuum persistence after a left-going downward jump: if a left-going ($c < 0$) entropy
traveling wave with finite jump set and vacuum left far field satisfies $S(\xi_1) < c$,
$\partial_\xi S(\xi_1) < c$, and $\sigma(\xi_1^+) = 0$, then $\sigma(\xi) = 0$ for all
$\xi > \xi_1$. -/
theorem vacuum_after_jump_leftGoing {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ} {ξ₁ : ℝ}
    (hc : c < 0) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) (hS1 : S ξ₁ < c) (hS'1 : deriv S ξ₁ < c)
    (hlim0 : Tendsto σ (𝓝[>] ξ₁) (𝓝 0)) :
    ∀ ξ > ξ₁, σ ξ = 0 := by
  intro ξ hξ1; by_contra hne
  let A : Set ℝ := {x ∈ Ioi ξ₁ | 0 < σ x}
  have hAne : A.Nonempty := ⟨ξ, hξ1, lt_of_le_of_ne (htw.1 ξ).1 (Ne.symm hne)⟩
  have hAbdd : BddBelow A := ⟨ξ₁, fun x hx ↦ hx.1.le⟩
  let ξ₂ : ℝ := sInf A
  have hξ12 : ξ₁ ≤ ξ₂ := le_csInf hAne fun x hx ↦ hx.1.le
  have hvac : ∀ y ∈ Ioo ξ₁ ξ₂, σ y = 0 := fun y hy ↦ by
    by_contra hny
    exact not_lt_of_ge (csInf_le hAbdd ⟨hy.1, lt_of_le_of_ne (htw.1 y).1 (Ne.symm hny)⟩) hy.2
  have hS'2_lt : deriv S ξ₂ < c := by
    rcases eq_or_lt_of_le hξ12 with hEq | hlt
    · exact hEq ▸ hS'1
    · obtain ⟨_, hS'2⟩ := vacuum_ode_cosh_sinh_Icc_of_tw htw hJ hvac
        (left_mem_Icc.mpr hlt.le) ξ₂ (right_mem_Icc.mpr hlt.le)
      have hcosh : 1 ≤ Real.cosh (ξ₂ - ξ₁) := by
        nlinarith [Real.cosh_sq (ξ₂ - ξ₁), sq_nonneg (Real.sinh (ξ₂ - ξ₁)),
          Real.cosh_pos (ξ₂ - ξ₁)]
      have hsinh : 0 ≤ Real.sinh (ξ₂ - ξ₁) := by
        rw [Real.sinh_eq]
        linarith [Real.exp_le_exp.mpr (show -(ξ₂ - ξ₁) ≤ ξ₂ - ξ₁ by linarith)]
      nlinarith
  obtain ⟨σM, σP, _, _, hlim, hval, _, _, _⟩ := htw.exists_limits_and_jumps ξ₂
  have hM0_of_lt : ξ₁ < ξ₂ → σM = 0 := fun hlt ↦ tendsto_nhds_unique hlim.1
    (tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo ξ₁ ξ₂, Ioo_mem_nhdsLT hlt, fun y hy ↦ (hvac y hy).symm⟩))
  have hP0 : σP = 0 := by
    rcases eq_or_lt_of_le hξ12 with hEq | hlt
    · exact tendsto_nhds_unique hlim.2 (hEq ▸ hlim0)
    · by_cases hMP : σM = σP
      · exact hMP.symm.trans (hM0_of_lt hlt)
      · exact (prop_no_jump_tw_of_neg hc htw hJ hff hlim hMP).2.2.1
  have hξ₂_notA : ξ₂ ∉ A := fun hmem ↦ by
    have hM0 := hM0_of_lt hmem.1; rcases hval with h1 | h2 <;> linarith [hmem.2]
  let L : ℝ := 1 - c / deriv S ξ₂
  have hL_pos : 0 < L := by
    have hdiv : c / deriv S ξ₂ < 1 := by
      rw [← neg_div_neg_eq]
      exact (div_lt_one (neg_pos.mpr (hS'2_lt.trans hc))).mpr (neg_lt_neg hS'2_lt)
    dsimp [L]; linarith
  have hcont : ContinuousAt (fun y ↦ 1 - c / deriv S y) ξ₂ :=
    continuousAt_const.sub (continuousAt_const.div
      (htw.2.1.continuous_deriv le_rfl).continuousAt (hS'2_lt.trans hc).ne)
  obtain ⟨u, hu_gt, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((hP0 ▸ hlim.2).eventually (Iio_mem_nhds (half_pos hL_pos))).and
      ((hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds (by linarith : L / 2 < L))))
  have hlb : u ∈ lowerBounds A := fun x hxA ↦ by
    have hx_gt : ξ₂ < x := lt_of_le_of_ne (csInf_le hAbdd hxA) fun hEq ↦ hξ₂_notA (hEq ▸ hxA)
    by_contra hlt; push Not at hlt
    have ⟨h1, h2⟩ := hIoo ⟨hx_gt, hlt⟩
    have hrel := ((vacuum_active_relation htw hJ hff hxA.2).2 hc.ne).2.2
    linarith
  exact not_lt_of_ge (le_csInf hAne hlb) hu_gt

/-- Exclusion of a second active region after a left-going downward jump: for a left-going ($c < 0$)
entropy traveling wave with finite jump set and vacuum left far field, if $S(\xi_1) < c$,
$\partial_\xi S(\xi_1) < c$, and $\sigma = 0$ on $(\xi_1, \xi_2)$ with $\xi_1 < \xi_2$, then
there is no $\delta > 0$ such that $\sigma > 0$ on $(\xi_2, \xi_2 + \delta)$. -/
theorem no_second_active_region_leftGoing {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    {ξ₁ ξ₂ δ : ℝ} (hc : c < 0) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) (hξ : ξ₁ < ξ₂) (hS1 : S ξ₁ < c) (hS'1 : deriv S ξ₁ < c)
    (hvac : ∀ ξ ∈ Ioo ξ₁ ξ₂, σ ξ = 0) (hδ : 0 < δ)
    (hact : ∀ ξ ∈ Ioo ξ₂ (ξ₂ + δ), 0 < σ ξ) : False := by
  have hlim0 : Tendsto σ (𝓝[>] ξ₁) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo ξ₁ ξ₂, Ioo_mem_nhdsGT hξ, fun y hy ↦ (hvac y hy).symm⟩)
  have hzero := vacuum_after_jump_leftGoing hc htw hJ hff hS1 hS'1 hlim0
    (ξ₂ + δ / 2) (by linarith)
  have hpos := hact (ξ₂ + δ / 2) ⟨by linarith, by linarith⟩
  linarith

private lemma continuousAt_of_limits_eq_left {f : ℝ → ℝ} {ξ L : ℝ}
    (hlim : HasOneSidedLimits f ξ L L) (hval : f ξ = L) : ContinuousAt f ξ := by
  rw [ContinuousAt, hval, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u, hu, hL⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hlim.1.eventually (Metric.ball_mem_nhds L hε))
  obtain ⟨v, hv, hR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hlim.2.eventually (Metric.ball_mem_nhds L hε))
  filter_upwards [Ioo_mem_nhds hu hv] with x hx
  rcases lt_trichotomy x ξ with hlt | rfl | hgt
  · exact hL ⟨hx.1, hlt⟩
  · simpa [hval] using hε
  · exact hR ⟨hgt, hx.2⟩

private lemma exists_Ioo_right_disjoint_finite_left {J : Set ℝ} (hJ : J.Finite) {a b : ℝ}
    (hab : a < b) : ∃ u ∈ Ioo a b, ∀ x ∈ Ioo a u, x ∉ J := by
  let S := (hJ.subset (inter_subset_left (s := J) (t := Ioo a b))).toFinset
  rcases S.eq_empty_or_nonempty with hemp | hne
  · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, fun x hx hxJ ↦ ?_⟩
    have hmem : x ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨hxJ, hx.1, by linarith [hx.2]⟩
    exact Finset.notMem_empty x (hemp ▸ hmem)
  · let m := S.min' hne
    have hm : m ∈ J ∩ Ioo a b := (Set.Finite.mem_toFinset _).mp (S.min'_mem hne)
    refine ⟨m, hm.2, fun x hx hxJ ↦ ?_⟩
    have hmem : x ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨hxJ, hx.1, hx.2.trans hm.2.2⟩
    exact not_lt_of_ge (S.min'_le x hmem) hx.2

private lemma exists_Ioo_left_disjoint_finite_left {J : Set ℝ} (hJ : J.Finite) {a b : ℝ}
    (hab : a < b) : ∃ v ∈ Ioo a b, ∀ x ∈ Ioo v b, x ∉ J := by
  let S := (hJ.subset (inter_subset_left (s := J) (t := Ioo a b))).toFinset
  rcases S.eq_empty_or_nonempty with hemp | hne
  · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, fun x hx hxJ ↦ ?_⟩
    have hmem : x ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨hxJ, by linarith [hx.1], hx.2⟩
    exact Finset.notMem_empty x (hemp ▸ hmem)
  · let M := S.max' hne
    have hM : M ∈ J ∩ Ioo a b := (Set.Finite.mem_toFinset _).mp (S.max'_mem hne)
    refine ⟨M, hM.2, fun x hx hxJ ↦ ?_⟩
    have hmem : x ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨hxJ, hM.2.1.trans hx.1, hx.2⟩
    exact not_lt_of_ge (S.le_max' x hmem) hx.1

private lemma vacuum_after_discontinuity_of_neg {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ} {ξ₁ : ℝ}
    (hc : c < 0) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) (hdisc : ¬ ContinuousAt σ ξ₁) :
    ∀ y > ξ₁, σ y = 0 := by
  obtain ⟨σM, σP, _, _, hlim, hval, _, _, _⟩ := htw.exists_limits_and_jumps ξ₁
  have hne : σM ≠ σP := fun hEq ↦ hdisc (continuousAt_of_limits_eq_left (hEq ▸ hlim)
    (hval.elim id fun h ↦ h.trans hEq.symm))
  obtain ⟨hMpos, _, hP0, _, hS'1⟩ := prop_no_jump_tw_of_neg hc htw hJ hff hlim hne
  have hEne : {x : ℝ | 0 < σ x}.Nonempty := by
    obtain ⟨u, hu, hIoo⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hlim.1.eventually (Ioi_mem_nhds hMpos))
    have hu' : u < ξ₁ := hu
    exact ⟨(u + ξ₁) / 2, hIoo ⟨by linarith, by linarith⟩⟩
  obtain ⟨a, ha⟩ := lm_no_asymptotic_vacuum hc.ne htw hJ hff
  have hEbdd : BddBelow {x : ℝ | 0 < σ x} := ⟨a, fun x hx ↦ by
    by_contra hlt; push Not at hlt; linarith [ha x hlt, show 0 < σ x from hx]⟩
  let ξ₀ : ℝ := sInf {x : ℝ | 0 < σ x}
  have hξ₀_lt : ξ₀ < ξ₁ := by
    obtain ⟨u, hu, hIoo⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hlim.1.eventually (Ioi_mem_nhds hMpos))
    have hu' : u < ξ₁ := hu
    have hmid : 0 < σ ((u + ξ₁) / 2) := hIoo ⟨by linarith, by linarith⟩
    exact (csInf_le hEbdd hmid).trans_lt (by linarith)
  have hvac_left : ∀ x < ξ₀, σ x = 0 := fun x hx ↦ by
    by_contra hnz
    exact not_lt_of_ge (csInf_le hEbdd (lt_of_le_of_ne (htw.1 x).1 (Ne.symm hnz))) hx
  have hSξ₀_eq : S ξ₀ = deriv S ξ₀ := (left_vacuum_exp_profile_of_tw htw hJ hff hvac_left).2
  have hS'₀_le : deriv S ξ₀ ≤ c := by
    by_contra hgt; push Not at hgt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((htw.2.1.continuous_deriv le_rfl).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt))
    obtain ⟨x, hxE, hxlt⟩ := Real.lt_sInf_add_pos hEne hε
    have hx_ge : ξ₀ ≤ x := csInf_le hEbdd hxE
    have hS'x_gt : c < deriv S x := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_ge)]; linarith)
    obtain ⟨hrel, hact⟩ := vacuum_active_relation htw hJ hff hxE
    obtain ⟨hlt1, _, _⟩ := hact hc.ne
    have hS'x_neg : deriv S x < 0 := by nlinarith [show 0 < 1 - σ x by linarith]
    nlinarith [show 0 < σ x from hxE]
  have hS'_right_lt : ∃ η > 0, ∀ t ∈ Ioc ξ₀ (ξ₀ + η), deriv S t < c := by
    rcases lt_or_eq_of_le hS'₀_le with hlt | hEq
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        ((htw.2.1.continuous_deriv le_rfl).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
      exact ⟨ε / 2, half_pos hε, fun t ht ↦ hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        linarith [ht.2])⟩
    · obtain ⟨_, σP0, _, _, hlim0, _, _, _, _⟩ := htw.exists_limits_and_jumps ξ₀
      have hfluxP := (vacuum_zero_flux_limits htw hJ hff hlim0).2
      rw [hEq, logisticFlux_apply] at hfluxP
      have hσP0 : σP0 = 0 := by
        have hsq : (-c) * (σP0 * σP0) = 0 := by linear_combination hfluxP
        exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left (neg_pos.mpr hc).ne')
      have hS_lim : Tendsto (fun t ↦ S t - σ t) (𝓝[>] ξ₀) (𝓝 c) := by
        simpa [hSξ₀_eq, hEq, hσP0] using
          (htw.2.1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub hlim0.2
      obtain ⟨u, hu, hneg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (hS_lim.eventually (Iio_mem_nhds hc))
      obtain ⟨w, hw, hdisj⟩ := exists_Ioo_right_disjoint_finite_left hJ hu
      have hanti : StrictAntiOn (deriv S) (Icc ξ₀ w) :=
        strictAntiOn_of_deriv_neg (convex_Icc ξ₀ w) (htw.2.1.continuous_deriv le_rfl).continuousOn
          fun t ht ↦ by
            rw [interior_Icc] at ht
            rw [(htw.2.2.1 t (hdisj t ht)).2.2.deriv]
            exact hneg ⟨ht.1, ht.2.trans hw.2⟩
      exact ⟨w - ξ₀, sub_pos.mpr hw.1, fun t ht ↦ by
        rw [← hEq]
        exact hanti (left_mem_Icc.mpr hw.1.le) ⟨ht.1.le, by linarith [ht.2]⟩ ht.1⟩
  obtain ⟨η, hη, hη_lt⟩ := hS'_right_lt
  have hS'_all_lt : ∀ t > ξ₀, deriv S t < c := by
    intro t ht; by_contra hge; push Not at hge
    let B : Set ℝ := {x ∈ Ioi ξ₀ | c ≤ deriv S x}
    have hBne : B.Nonempty := ⟨t, ht, hge⟩
    have hBbdd : BddBelow B := ⟨ξ₀ + η, fun x hx ↦ by
      by_contra hlt; push Not at hlt; linarith [hη_lt x ⟨hx.1, hlt.le⟩, hx.2]⟩
    let T : ℝ := sInf B
    have hT_ge : ξ₀ + η ≤ T := le_csInf hBne fun x hx ↦ by
      by_contra hlt; push Not at hlt; linarith [hη_lt x ⟨hx.1, hlt.le⟩, hx.2]
    have hT_gt : ξ₀ < T := by linarith
    have hlt_before : ∀ x ∈ Ioo ξ₀ T, deriv S x < c := fun x hx ↦ by
      by_contra hge'; push Not at hge'
      exact not_lt_of_ge (csInf_le hBbdd ⟨hx.1, hge'⟩) hx.2
    have hS'T_le : deriv S T ≤ c := le_of_tendsto
      ((htw.2.1.continuous_deriv le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hT_gt) fun x hx ↦ (hlt_before x hx).le)
    have hS'T_ge : c ≤ deriv S T := by
      by_contra hlt; push Not at hlt
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        ((htw.2.1.continuous_deriv le_rfl).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
      obtain ⟨x, hxB, hxlt⟩ := Real.lt_sInf_add_pos hBne hε
      have hx_ge : T ≤ x := csInf_le hBbdd hxB
      have hbad : deriv S x < c := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_ge)]; linarith)
      linarith [hxB.2]
    have hS'T : deriv S T = c := le_antisymm hS'T_le hS'T_ge
    have hS_anti : StrictAntiOn S (Icc ξ₀ T) :=
      strictAntiOn_of_deriv_neg (convex_Icc ξ₀ T) htw.2.1.continuous.continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx; exact (hlt_before x hx).trans hc
    have hST_lt : S T < c := (hS_anti (left_mem_Icc.mpr hT_gt.le) (right_mem_Icc.mpr hT_gt.le)
      hT_gt).trans_le (hSξ₀_eq ▸ hS'₀_le)
    obtain ⟨σMT, _, _, _, hlimT, _, _, _, _⟩ := htw.exists_limits_and_jumps T
    have hfluxMT := (vacuum_zero_flux_limits htw hJ hff hlimT).1
    rw [hS'T, logisticFlux_apply] at hfluxMT
    have hσMT : σMT = 0 := by
      have hsq : (-c) * (σMT * σMT) = 0 := by linear_combination hfluxMT
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left (neg_pos.mpr hc).ne')
    have hST_lim : Tendsto (fun x ↦ S x - σ x) (𝓝[<] T) (𝓝 (S T)) := by
      simpa [hσMT] using
        (htw.2.1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub hlimT.1
    obtain ⟨u, hu, hneg⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hST_lim.eventually (Iio_mem_nhds (hST_lt.trans hc)))
    let a' := max ξ₀ u
    have ha'_lt : a' < T := max_lt hT_gt hu
    obtain ⟨v, hv, hdisj⟩ := exists_Ioo_left_disjoint_finite_left hJ ha'_lt
    have hv_gt : ξ₀ < v := (le_max_left ξ₀ u).trans_lt hv.1
    have hantiT : StrictAntiOn (deriv S) (Icc v T) :=
      strictAntiOn_of_deriv_neg (convex_Icc v T) (htw.2.1.continuous_deriv le_rfl).continuousOn
        fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(htw.2.2.1 x (hdisj x hx)).2.2.deriv]
          exact hneg ⟨(le_max_right ξ₀ u).trans_lt (hv.1.trans hx.1), hx.2⟩
    have hcmp := hantiT (left_mem_Icc.mpr hv.2.le) (right_mem_Icc.mpr hv.2.le) hv.2
    linarith [hlt_before v ⟨hv_gt, hv.2⟩]
  have hS_anti : StrictAntiOn S (Icc ξ₀ ξ₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc ξ₀ ξ₁) htw.2.1.continuous.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; exact (hS'_all_lt x hx.1).trans hc
  have hS1 : S ξ₁ < c := (hS_anti (left_mem_Icc.mpr hξ₀_lt.le) (right_mem_Icc.mpr hξ₀_lt.le)
    hξ₀_lt).trans_le (hSξ₀_eq ▸ hS'₀_le)
  exact vacuum_after_jump_leftGoing hc htw hJ hff hS1 hS'1 (hP0 ▸ hlim.2)

/-- At-most-one-jump classification for left-going ($c < 0$) entropy traveling waves with finite
jump set and vacuum left far field: $\sigma$ has at most one point of discontinuity. -/
theorem at_most_one_jump_of_neg {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hc : c < 0) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ₁ ξ₂ : ℝ}
    (h₁ : ¬ ContinuousAt σ ξ₁) (h₂ : ¬ ContinuousAt σ ξ₂) : ξ₁ = ξ₂ := by
  rcases lt_trichotomy ξ₁ ξ₂ with hlt | hEq | hgt
  · have hvac := vacuum_after_discontinuity_of_neg hc htw hJ hff h₁
    exact absurd (continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioi ξ₁, Ioi_mem_nhds hlt, fun y hy ↦ (hvac y hy).symm⟩)) h₂
  · exact hEq
  · have hvac := vacuum_after_discontinuity_of_neg hc htw hJ hff h₂
    exact absurd (continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioi ξ₂, Ioi_mem_nhds hgt, fun y hy ↦ (hvac y hy).symm⟩)) h₁

end Papers.arxiv_2608_12226
