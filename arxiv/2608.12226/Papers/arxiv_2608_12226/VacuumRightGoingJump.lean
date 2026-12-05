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
public import Papers.arxiv_2608_12226.VacuumRightGoing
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
# Right-Going Single-Jump Traveling Wave Solutions ($c > 0$)

Formalization of Section 4.2.2 (`subsubsec:rg-jump-tw`) of Liu and Barker (`arXiv:2608.12226`)
under the distributional entropy inequality `(2.4)`: active-region global ODE solution for
initial data $S(0) = Y(0) = A > c > 0$, repaired single-jump right-going traveling semi-waves
(`prop_rightGoing_jump_tw`), exclusion of active-to-vacuum jumps, and proof that every
finite-jump right-going vacuum traveling wave has at most one jump.

## Main declarations

- `existsUnique_rightActive_global_of_init`, `rightActiveJumpS`, `rightActiveJumpY`: global
  active-region ODE solution for initial data $S(0) = Y(0) = A > c > 0$ with a priori bounds
  and asymptotics.
- `rightJumpSigma`, `rightJumpS`, `prop_rightGoing_jump_tw`: repaired single-jump right-going
  traveling wave under `(2.4)` (upward jump at $\xi = 0$ from $0$ to $1 - c/A$ for any $A > c$).
- `no_active_to_vacuum_jump_of_pos`, `at_most_one_jump_of_pos`: exclusion of active-to-vacuum
  jumps and proof that every finite-jump right-going vacuum traveling wave has at most one jump.

## Source correspondence

`main.tex` (`arXiv:2608.12226`), Section 4.2.2 (`jm-tw-001`–`jm-tw-005`, `prop:rg-jump-tw`).
All results are proved under standard Lean axioms.

## Formalization Notes

Under the distributional entropy inequality `(2.4)` (`eq:entropy_inequality`), right-going
($c > 0$) vacuum traveling waves can only jump upward ($0 \to 1 - c / S'(\xi_0)$ with
$S'(\xi_0) > c > 0$). The downward-jump wave stated in Proposition 4.7 (`prop:rg-jump-tw`) is a
rarefaction shock violating `(2.4)` (disproved in `ErrataCounterexamples.lean`); the repaired
single-jump right-going family jumps upward at $\xi = 0$ for arbitrary $A > c$ and continues
globally in the active region with $(S_c, Y_c, \sigma_c) \to (+\infty, +\infty, 1^-)$.
-/

@[expose] public section

namespace Papers.arxiv_2608_12226

open Filter Set Topology

/-! ### Piecewise gluing and calculus helpers -/

/-- Gluing two functions continuously across a matching threshold `a`. -/
private lemma continuous_ite_le_jump {f g : ℝ → ℝ} {a : ℝ}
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
private lemma hasDerivAt_ite_le_jump {f g : ℝ → ℝ} {a d : ℝ} (hmatch : f a = g a)
    (hf : HasDerivWithinAt f d (Iic a) a) (hg : HasDerivWithinAt g d (Ici a) a) :
    HasDerivAt (fun ξ ↦ if ξ ≤ a then f ξ else g ξ) d a := by
  let h : ℝ → ℝ := fun ξ ↦ if ξ ≤ a then f ξ else g ξ
  have hL : EqOn h f (Iic a) := fun ξ hξ ↦ ite_eq_left hξ
  have hR : EqOn h g (Ici a) := fun ξ hξ ↦
    (eq_or_lt_of_le hξ).elim (fun h1 ↦ by simp [h, ← h1, hmatch]) (fun h1 ↦ ite_eq_right h1.not_ge)
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using
    (hf.congr hL (hL le_rfl)).union (hg.congr hR (hR le_rfl))

/-- `StrictMonoOn` on `[a, b]` from a strictly positive interior `HasDerivAt`. -/
private lemma strictMono_Icc_of_hasDerivAt_jump {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < f' t) :
    StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun t ht ↦ by
    rw [interior_Icc] at ht; rw [(hd t ht).deriv]; exact hpos t ht

/-! ### Active-region ODE for general initial data $S(0) = Y(0) = A > c > 0$ -/

/-- A priori barrier $Y > c$, strict monotonicity of $S$, linear lower bound, and exponential sum
upper bound on any half-open forward ODE solution of `rightActiveVF c` on `[0, T)` starting at
`(A, A)` ($0 < c < A$). -/
private lemma rightActiveJump_bounds_Ico {c A T : ℝ} {x : ℝ → ℝ × ℝ} (hc : 0 < c) (hA : c < A)
    (hx : ODE.IsForwardODESolIco (rightActiveVF c) {p : ℝ × ℝ | 0 < p.2} (A, A) T x) :
    let S : ℝ → ℝ := fun ξ ↦ (x ξ).1
    let Y : ℝ → ℝ := fun ξ ↦ (x ξ).2
    (∀ ξ ∈ Ico 0 T, c < Y ξ) ∧ StrictMonoOn S (Ico 0 T) ∧
      ∀ ξ ∈ Ioo 0 T, A + c * ξ < S ξ ∧ S ξ + Y ξ < 2 * A * Real.exp ξ := by
  intro S Y
  have hS0 : S 0 = A := congrArg Prod.fst hx.apply_zero
  have hY0 : Y 0 = A := congrArg Prod.snd hx.apply_zero
  have hS_dw : ∀ ξ ∈ Ico 0 T, HasDerivWithinAt S (Y ξ) (Ico 0 T) ξ := fun ξ hξ ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt ξ (hx.hasDerivWithinAt hξ)
  have hY_dw : ∀ ξ ∈ Ico 0 T, HasDerivWithinAt Y (S ξ - 1 + c / Y ξ) (Ico 0 T) ξ := fun ξ hξ ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt ξ (hx.hasDerivWithinAt hξ)
  have hS_d : ∀ ξ ∈ Ioo 0 T, HasDerivAt S (Y ξ) ξ := fun ξ hξ ↦
    (hS_dw ξ (Ioo_subset_Ico_self hξ)).hasDerivAt (Ico_mem_nhds hξ.1 hξ.2)
  have hY_d : ∀ ξ ∈ Ioo 0 T, HasDerivAt Y (S ξ - 1 + c / Y ξ) ξ := fun ξ hξ ↦
    (hY_dw ξ (Ioo_subset_Ico_self hξ)).hasDerivAt (Ico_mem_nhds hξ.1 hξ.2)
  have hS_cont : ContinuousOn S (Ico 0 T) := fun ξ hξ ↦ (hS_dw ξ hξ).continuousWithinAt
  have hY_cont : ContinuousOn Y (Ico 0 T) := fun ξ hξ ↦ (hY_dw ξ hξ).continuousWithinAt
  have hY_gt : ∀ ξ ∈ Ico 0 T, c < Y ξ := by
    intro ξ hξ; by_contra hle; push Not at hle
    let B : Set ℝ := {t ∈ Ico 0 T | Y t ≤ c}
    have hBne : B.Nonempty := ⟨ξ, hξ, hle⟩
    have hBbdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t₁ : ℝ := sInf B
    have ht₁_nn : 0 ≤ t₁ := le_csInf hBne fun _ ht ↦ ht.1.1
    have ht₁_lt : t₁ < T := (csInf_le hBbdd ⟨hξ, hle⟩).trans_lt hξ.2
    have hYt₁_le : Y t₁ ≤ c := by
      by_contra hgt; push Not at hgt
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hY_cont t₁ ⟨ht₁_nn, ht₁_lt⟩).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hgt))
      obtain ⟨t, htB, htlt⟩ := Real.lt_sInf_add_pos hBne hε
      have hd : t ∈ Metric.ball t₁ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hBbdd htB))]
        linarith
      linarith [show c < Y t from hball ⟨hd, htB.1⟩, htB.2]
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_nn fun h0 ↦ by rw [← h0, hY0] at hYt₁_le; linarith
    have hY_before : ∀ t ∈ Ico 0 t₁, c < Y t := fun t ht ↦ by
      by_contra hle'; push Not at hle'
      exact not_lt_of_ge (csInf_le hBbdd ⟨⟨ht.1, ht.2.trans ht₁_lt⟩, hle'⟩) ht.2
    have hYt₁ : Y t₁ = c := le_antisymm hYt₁_le <| ge_of_tendsto
      (((hY_cont t₁ ⟨ht₁_nn, ht₁_lt⟩).continuousAt (Ico_mem_nhds ht₁_pos ht₁_lt)).tendsto.mono_left
        nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁_pos) fun t ht ↦
        (hY_before t ⟨ht.1.le, ht.2⟩).le)
    have hSt₁_pos : 0 < S t₁ := (hc.trans hA).trans (hS0 ▸ strictMono_Icc_of_hasDerivAt_jump
      (hS_cont.mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt ht₁_lt⟩)
      (fun t ht ↦ hS_d t ⟨ht.1, ht.2.trans ht₁_lt⟩)
      (fun t ht ↦ hc.trans (hY_before t ⟨ht.1.le, ht.2⟩))
      (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos)
    have hYd1 : HasDerivAt Y (S t₁) t₁ := by
      have h := hY_d t₁ ⟨ht₁_pos, ht₁_lt⟩
      rw [hYt₁, div_self hc.ne'] at h; exact h.congr_deriv (by ring)
    have : (𝓝[<] t₁).NeBot := inferInstance
    obtain ⟨t, ht_ioo, hst⟩ := ((show ∀ᶠ t in 𝓝[<] t₁, t ∈ Ioo 0 t₁ from Ioo_mem_nhdsLT ht₁_pos).and
      ((hYd1.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t₁)).eventually
        (Ioi_mem_nhds hSt₁_pos))).exists
    rw [slope_def_field] at hst
    have hsub_neg : t - t₁ < 0 := sub_neg.mpr ht_ioo.2
    have hnum_neg : Y t - Y t₁ < 0 := by
      have hmul := mul_neg_of_pos_of_neg hst hsub_neg; rwa [div_mul_cancel₀ _ hsub_neg.ne] at hmul
    linarith [hY_before t ⟨ht_ioo.1.le, ht_ioo.2⟩]
  have hS_mono : StrictMonoOn S (Ico 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 T) hS_cont fun t ht ↦ by
      rw [interior_Ico] at ht; rw [(hS_d t ht).deriv]
      exact hc.trans (hY_gt t (Ioo_subset_Ico_self ht))
  refine ⟨hY_gt, hS_mono, fun ξ hξ ↦ ⟨?_, ?_⟩⟩
  · have hsub : Icc 0 ξ ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hξ.2⟩
    let L : ℝ → ℝ := fun t ↦ S t - (A + c * t)
    have hLξ : 0 < L ξ := (by simp [L, hS0] : L 0 = 0) ▸
      strictMono_Icc_of_hasDerivAt_jump (f := L)
        ((hS_cont.mono hsub).sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
        (fun t ht ↦ (hS_d t ⟨ht.1, ht.2.trans hξ.2⟩).sub
          ((((hasDerivAt_id t).const_mul c).const_add A).congr_deriv (by ring)))
        (fun t ht ↦ sub_pos.mpr (hY_gt t ⟨ht.1.le, ht.2.trans hξ.2⟩))
        ⟨le_rfl, hξ.1.le⟩ ⟨hξ.1.le, le_rfl⟩ hξ.1
    dsimp [L] at hLξ; linarith
  · have hsub : Icc 0 ξ ⊆ Ico 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hξ.2⟩
    let H : ℝ → ℝ := fun t ↦ Real.exp (-t) * (S t + Y t)
    have hH_cont : ContinuousOn H (Icc 0 ξ) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.mul
        ((hS_cont.mono hsub).add (hY_cont.mono hsub))
    have hHξ : H ξ < 2 * A := (by simp [H, hS0, hY0]; ring : H 0 = 2 * A) ▸
      strictAntiOn_of_deriv_neg (convex_Icc 0 ξ) hH_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have hdH : HasDerivAt H (Real.exp (-t) * (c / Y t - 1)) t :=
            (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul
              ((hS_d t ⟨ht.1, ht.2.trans hξ.2⟩).add
                (hY_d t ⟨ht.1, ht.2.trans hξ.2⟩))).congr_deriv
              (by dsimp only [Pi.add_apply, Function.comp_def]; ring)
          rw [hdH.deriv]
          have hYt := hY_gt t ⟨ht.1.le, ht.2.trans hξ.2⟩
          exact mul_neg_of_pos_of_neg (Real.exp_pos _)
            (sub_neg.mpr ((div_lt_one (hc.trans hYt)).mpr hYt)))
        ⟨le_rfl, hξ.1.le⟩ ⟨hξ.1.le, le_rfl⟩ hξ.1
    have hmul := mul_lt_mul_of_pos_left hHξ (Real.exp_pos ξ)
    have hcan : Real.exp ξ * H ξ = S ξ + Y ξ := by
      dsimp [H]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith

/-- Global existence, uniqueness, bounds, and asymptotics for the right-going active-region ODE
with initial data $S_c(0) = Y_c(0) = A > c > 0$: $Y_c > c$ globally on $[0, \infty)$, $S_c$ is
strictly increasing with $0 < S_c - Y_c < 1$ on $(0, \infty)$, and
$(S_c, Y_c, 1 - c / Y_c) \to (+\infty, +\infty, 1^-)$ exponentially as $\xi \to +\infty$. -/
theorem existsUnique_rightActive_global_of_init {c A : ℝ} (hc : 0 < c) (hA : c < A) :
    ∃ S_c Y_c : ℝ → ℝ,
      S_c 0 = A ∧ Y_c 0 = A ∧
      (∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S_c (Y_c ξ) (Ici 0) ξ ∧
        HasDerivWithinAt Y_c (S_c ξ - 1 + c / Y_c ξ) (Ici 0) ξ) ∧
      (∀ ξ > 0, HasDerivAt S_c (Y_c ξ) ξ ∧ HasDerivAt Y_c (S_c ξ - 1 + c / Y_c ξ) ξ) ∧
      (∀ ξ ∈ Ici (0 : ℝ), c < Y_c ξ ∧ A ≤ S_c ξ ∧ 0 < 1 - c / Y_c ξ ∧ 1 - c / Y_c ξ < 1) ∧
      StrictMonoOn S_c (Ici 0) ∧
      (∀ ξ > 0, 0 < S_c ξ - Y_c ξ ∧ S_c ξ - Y_c ξ < 1 ∧ S_c ξ + Y_c ξ < 2 * A * Real.exp ξ) ∧
      Tendsto S_c atTop atTop ∧ Tendsto Y_c atTop atTop ∧
      Tendsto (fun ξ ↦ 1 - c / Y_c ξ) atTop (𝓝[<] 1) ∧
      Tendsto (fun ξ ↦ 1 - c / Y_c ξ) atTop (𝓝 1) ∧
      (∃ c₁ > 0, c₁ < 2 * A ∧ ∀ ξ ≥ 0,
        c₁ * Real.exp ξ ≤ Y_c ξ ∧ Y_c ξ ≤ S_c ξ ∧ S_c ξ ≤ 2 * A * Real.exp ξ) ∧
      (∀ S' Y' : ℝ → ℝ, S' 0 = A → Y' 0 = A →
        (∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S' (Y' ξ) (Ici 0) ξ ∧
          HasDerivWithinAt Y' (S' ξ - 1 + c / Y' ξ) (Ici 0) ξ) →
        ∀ ξ ∈ Ici (0 : ℝ), S' ξ = S_c ξ ∧ Y' ξ = Y_c ξ) := by
  have hA_pos : 0 < A := hc.trans hA
  let Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2}
  rcases ODE.exists_globalForwardODESol_or_compact_exit
      (isOpen_lt continuous_const continuous_snd) (locallyLipschitzOn_rightActiveVF c)
      (show (A, A) ∈ Ω from hA_pos) with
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
    let hico := fun (T : ℝ) (hT : 0 < T) ↦ rightActiveJump_bounds_Ico hc hA (hx.restrict_Ico hT)
    have hY_gt : ∀ ξ ∈ Ici (0 : ℝ), c < Y_c ξ := fun ξ hξ ↦
      (hico (ξ + 1) (add_pos_of_nonneg_of_pos hξ zero_lt_one)).1 ξ ⟨hξ, lt_add_one ξ⟩
    have hS_mono : StrictMonoOn S_c (Ici 0) := fun a ha b hb hab ↦
      (hico (b + 1) (add_pos_of_nonneg_of_pos (mem_Ici.mp hb) zero_lt_one)).2.1
        ⟨ha, by linarith⟩ ⟨hb, lt_add_one b⟩ hab
    have hIoo : ∀ ξ > 0, A + c * ξ < S_c ξ ∧ S_c ξ + Y_c ξ < 2 * A * Real.exp ξ := fun ξ hξ ↦
      (hico (ξ + 1) (by linarith)).2.2 ξ ⟨hξ, lt_add_one ξ⟩
    obtain ⟨hS_top, hY_top, hσ_limLT, hσ_lim, hdiff, c₁, hc₁_pos, hc₁_lt, hexp⟩ :=
      rightActive_asymptotics_of_bounds hc hA.le hS0 hY0 hdw (fun ξ hξ ↦ hY_gt ξ hξ.le)
        (fun ξ hξ ↦ (eq_or_lt_of_le hξ).elim (fun h0 ↦ by rw [← h0, hS0]; linarith)
          (fun hpos ↦ (hIoo ξ hpos).1.le))
        (fun ξ hξ ↦ (hIoo ξ hξ).2.le)
    refine ⟨S_c, Y_c, hS0, hY0, hdw,
      fun ξ hξ ↦ ⟨(hdw ξ hξ.le).1.hasDerivAt (Ici_mem_nhds hξ),
        (hdw ξ hξ.le).2.hasDerivAt (Ici_mem_nhds hξ)⟩,
      fun ξ hξ ↦ ⟨hY_gt ξ hξ, hS0 ▸ hS_mono.monotoneOn le_rfl hξ hξ,
        sub_pos.mpr ((div_lt_one (hc.trans (hY_gt ξ hξ))).mpr (hY_gt ξ hξ)),
        sub_lt_self 1 (div_pos hc (hc.trans (hY_gt ξ hξ)))⟩,
      hS_mono, fun ξ hξ ↦ ⟨(hdiff ξ hξ).1, (hdiff ξ hξ).2.1, (hIoo ξ hξ).2⟩,
      hS_top, hY_top, hσ_limLT, hσ_lim,
      ⟨c₁, hc₁_pos, hc₁_lt, fun ξ hξ ↦ ⟨(hexp ξ hξ).1, (hexp ξ hξ).2.1, (hexp ξ hξ).2.2.1⟩⟩,
      fun S' Y' hS'0 hY'0 hode' ξ hξ ↦ ?_⟩
    have hy : ODE.IsGlobalForwardODESol (rightActiveVF c) Ω (A, A) (fun t ↦ (S' t, Y' t)) :=
      ⟨Prod.ext hS'0 hY'0, rightActive_pos_of_Ici_sol hc hA.le hS'0 hY'0 hode'
        (fun hsol t ht ↦ ((rightActiveJump_bounds_Ico hc hA hsol).1 t (Ioo_subset_Ico_self ht)).le),
        fun t ht ↦ (hode' t ht).1.prodMk (hode' t ht).2⟩
    exact ⟨congrArg Prod.fst (huniq _ hy hξ), congrArg Prod.snd (huniq _ hy hξ)⟩
  · let M : ℝ := 2 * A * Real.exp T_max
    let K : Set (ℝ × ℝ) := Icc A M ×ˢ Icc c M
    obtain ⟨t₀, ht₀, hout⟩ :=
      hexit K (isCompact_Icc.prod isCompact_Icc) (fun p hp ↦ hc.trans_le hp.2.1)
    have hmem : x t₀ ∈ K := by
      rcases eq_or_lt_of_le ht₀.1 with h0 | hpos
      · have hAM : A ≤ M := by dsimp [M]; nlinarith [Real.one_le_exp hT_pos.le]
        rw [← h0, hx.apply_zero]; exact ⟨⟨le_rfl, hAM⟩, ⟨hA.le, hAM⟩⟩
      · have hb := rightActiveJump_bounds_Ico hc hA hx
        have hY : c < (x t₀).2 := hb.1 t₀ ht₀
        have hI : A + c * t₀ < (x t₀).1 ∧ (x t₀).1 + (x t₀).2 < 2 * A * Real.exp t₀ :=
          hb.2.2 t₀ ⟨hpos, ht₀.2⟩
        have hexp : 2 * A * Real.exp t₀ ≤ M :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht₀.2.le) (by linarith)
        exact ⟨⟨by nlinarith, by linarith [hc.trans hY]⟩, ⟨hY.le, by nlinarith⟩⟩
    exact False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩ hmem)

/-- Canonical global solution $S_c$ of the right-going active-region ODE on $[0, \infty)$ with
$S_c(0) = Y_c(0) = A > c > 0$. -/
noncomputable def rightActiveJumpS (c A : ℝ) : ℝ → ℝ :=
  if h : 0 < c ∧ c < A then (existsUnique_rightActive_global_of_init h.1 h.2).choose else 0

/-- Canonical global solution $Y_c = \partial_\xi S_c$ of the right-going active-region ODE on
$[0, \infty)$ with $S_c(0) = Y_c(0) = A > c > 0$. -/
noncomputable def rightActiveJumpY (c A : ℝ) : ℝ → ℝ :=
  if h : 0 < c ∧ c < A then
    (existsUnique_rightActive_global_of_init h.1 h.2).choose_spec.choose else 0

/-- Initial value $S_c(0) = A$ for `rightActiveJumpS`. -/
theorem rightActiveJumpS_zero {c A : ℝ} (hc : 0 < c) (hA : c < A) :
    rightActiveJumpS c A 0 = A := by
  simp only [rightActiveJumpS, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_rightActive_global_of_init hc hA).choose_spec.choose_spec.1

/-- Initial value $Y_c(0) = A$ for `rightActiveJumpY`. -/
theorem rightActiveJumpY_zero {c A : ℝ} (hc : 0 < c) (hA : c < A) :
    rightActiveJumpY c A 0 = A := by
  simp only [rightActiveJumpY, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_rightActive_global_of_init hc hA).choose_spec.choose_spec.2.1

/-- Forward derivative identity on $[0, \infty)$ for `(rightActiveJumpS c A, rightActiveJumpY c A)`.
-/
theorem rightActiveJump_hasDerivWithinAt {c A : ℝ} (hc : 0 < c) (hA : c < A)
    {ξ : ℝ} (hξ : ξ ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (rightActiveJumpS c A) (rightActiveJumpY c A ξ) (Ici 0) ξ ∧
      HasDerivWithinAt (rightActiveJumpY c A)
        (rightActiveJumpS c A ξ - 1 + c / rightActiveJumpY c A ξ) (Ici 0) ξ := by
  simp only [rightActiveJumpS, rightActiveJumpY, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_rightActive_global_of_init hc hA).choose_spec.choose_spec.2.2.1 ξ hξ

/-- Classical derivative identity on $(0, \infty)$ for
`(rightActiveJumpS c A, rightActiveJumpY c A)`. -/
theorem rightActiveJump_hasDerivAt {c A : ℝ} (hc : 0 < c) (hA : c < A) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (rightActiveJumpS c A) (rightActiveJumpY c A ξ) ξ ∧
      HasDerivAt (rightActiveJumpY c A)
        (rightActiveJumpS c A ξ - 1 + c / rightActiveJumpY c A ξ) ξ := by
  simp only [rightActiveJumpS, rightActiveJumpY, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_rightActive_global_of_init hc hA).choose_spec.choose_spec.2.2.2.1 ξ hξ

/-- Active-region bounds $c < Y_c$, $A \le S_c$, and $0 < 1 - c / Y_c < 1$ on $[0, \infty)$. -/
theorem rightActiveJump_bounds {c A : ℝ} (hc : 0 < c) (hA : c < A) {ξ : ℝ} (hξ : ξ ∈ Ici (0 : ℝ)) :
    c < rightActiveJumpY c A ξ ∧ A ≤ rightActiveJumpS c A ξ ∧
      0 < 1 - c / rightActiveJumpY c A ξ ∧ 1 - c / rightActiveJumpY c A ξ < 1 := by
  simp only [rightActiveJumpS, rightActiveJumpY, dite_eq_left (And.intro hc hA)]
  exact (existsUnique_rightActive_global_of_init hc hA).choose_spec.choose_spec.2.2.2.2.1 ξ hξ

/-- Right-asymptotics $(S_c, Y_c, 1 - c / Y_c) \to (+\infty, +\infty, 1^-)$ as $\xi \to +\infty$
for $0 < c < A$. -/
theorem rightActiveJump_asymptotics {c A : ℝ} (hc : 0 < c) (hA : c < A) :
    Tendsto (rightActiveJumpS c A) atTop atTop ∧ Tendsto (rightActiveJumpY c A) atTop atTop ∧
      Tendsto (fun ξ ↦ 1 - c / rightActiveJumpY c A ξ) atTop (𝓝[<] 1) ∧
      Tendsto (fun ξ ↦ 1 - c / rightActiveJumpY c A ξ) atTop (𝓝 1) := by
  simp only [rightActiveJumpS, rightActiveJumpY, dite_eq_left (And.intro hc hA)]
  have h := (existsUnique_rightActive_global_of_init hc hA).choose_spec.choose_spec.2.2.2.2.2.2.2
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### Repaired single-jump right-going traveling semi-wave under `(2.4)` -/

/-- Right-going single-jump traveling-wave density profile with parameter $A > c > 0$
(vacuum on $(-\infty, 0)$, upward entropy jump at $\xi = 0$ to $1 - c / A \in (0, 1)$, and active
ODE on $[0, \infty)$). -/
noncomputable def rightJumpSigma (c A ξ : ℝ) : ℝ :=
  if ξ < 0 then 0 else 1 - c / rightActiveJumpY c A ξ

/-- Right-going single-jump traveling-wave potential profile with parameter $A > c > 0$. -/
noncomputable def rightJumpS (c A ξ : ℝ) : ℝ :=
  if ξ < 0 then A * Real.exp ξ else rightActiveJumpS c A ξ

/-- Pointwise evaluation of `rightJumpSigma` on $(-\infty, 0)$. -/
theorem rightJumpSigma_of_neg {c A ξ : ℝ} (hξ : ξ < 0) : rightJumpSigma c A ξ = 0 := ite_eq_left hξ
/-- Pointwise evaluation of `rightJumpSigma` on $[0, \infty)$. -/
theorem rightJumpSigma_of_nonneg {c A ξ : ℝ} (hξ : 0 ≤ ξ) :
    rightJumpSigma c A ξ = 1 - c / rightActiveJumpY c A ξ := ite_eq_right hξ.not_gt
/-- Pointwise evaluation of `rightJumpS` on $(-\infty, 0)$. -/
theorem rightJumpS_of_neg {c A ξ : ℝ} (hξ : ξ < 0) : rightJumpS c A ξ = A * Real.exp ξ :=
  ite_eq_left hξ
/-- Pointwise evaluation of `rightJumpS` on $[0, \infty)$. -/
theorem rightJumpS_of_nonneg {c A ξ : ℝ} (hξ : 0 ≤ ξ) :
    rightJumpS c A ξ = rightActiveJumpS c A ξ := ite_eq_right hξ.not_gt

private lemma ite_lt_zero_eq_ite_le {f g : ℝ → ℝ} (h0 : f 0 = g 0) (ξ : ℝ) :
    (if ξ < 0 then f ξ else g ξ) = if ξ ≤ 0 then f ξ else g ξ := by
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · rw [ite_eq_left hlt, ite_eq_left hlt.le]
  · rw [ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_left le_rfl, h0]
  · rw [ite_eq_right hgt.not_gt, ite_eq_right hgt.not_ge]

/-- Global derivative of `rightJumpS c A` for $0 < c < A$. -/
theorem rightJumpS_hasDerivAt {c A : ℝ} (hc : 0 < c) (hA : c < A) (ξ : ℝ) :
    HasDerivAt (rightJumpS c A) (if ξ < 0 then A * Real.exp ξ else rightActiveJumpY c A ξ) ξ := by
  have hS0 : A * Real.exp 0 = rightActiveJumpS c A 0 := by simp [rightActiveJumpS_zero hc hA]
  have hY0 : A * Real.exp 0 = rightActiveJumpY c A 0 := by simp [rightActiveJumpY_zero hc hA]
  rw [show rightJumpS c A = fun y ↦ if y ≤ 0 then A * Real.exp y else rightActiveJumpS c A y
      from funext (ite_lt_zero_eq_ite_le (f := fun y ↦ A * Real.exp y)
        (g := rightActiveJumpS c A) hS0),
    ite_lt_zero_eq_ite_le (f := fun y ↦ A * Real.exp y) (g := rightActiveJumpY c A) hY0 ξ]
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    exact ((Real.hasDerivAt_exp ξ).const_mul A).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iio 0, Iio_mem_nhds hlt, fun _ hy ↦ ite_eq_left hy.le⟩)
  · rw [ite_eq_left le_rfl, Real.exp_zero, mul_one]
    exact hasDerivAt_ite_le_jump hS0
      (by simpa using ((Real.hasDerivAt_exp 0).const_mul A).hasDerivWithinAt)
      (by simpa [rightActiveJumpY_zero hc hA] using
        (rightActiveJump_hasDerivWithinAt hc hA le_rfl).1)
  · rw [ite_eq_right hgt.not_ge]
    exact (rightActiveJump_hasDerivAt hc hA hgt).1.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, Ioi_mem_nhds hgt, fun _ hy ↦ ite_eq_right hy.not_ge⟩)

/-- Explicit `deriv` formula for `rightJumpS c A` ($0 < c < A$). -/
theorem deriv_rightJumpS {c A : ℝ} (hc : 0 < c) (hA : c < A) (ξ : ℝ) :
    deriv (rightJumpS c A) ξ = if ξ < 0 then A * Real.exp ξ else rightActiveJumpY c A ξ :=
  (rightJumpS_hasDerivAt hc hA ξ).deriv

/-- Derivative value $\partial_\xi S_c(0) = A$ for `rightJumpS c A` ($0 < c < A$). -/
theorem deriv_rightJumpS_zero {c A : ℝ} (hc : 0 < c) (hA : c < A) :
    deriv (rightJumpS c A) 0 = A := by
  rw [deriv_rightJumpS hc hA, ite_eq_right (lt_irrefl (0 : ℝ)), rightActiveJumpY_zero hc hA]

/-- $C^1$ regularity of `rightJumpS c A` for $0 < c < A$. -/
theorem contDiff_rightJumpS {c A : ℝ} (hc : 0 < c) (hA : c < A) :
    ContDiff ℝ 1 (rightJumpS c A) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun ξ ↦ (rightJumpS_hasDerivAt hc hA ξ).differentiableAt, ?_⟩
  have hY0 : A * Real.exp 0 = rightActiveJumpY c A 0 := by simp [rightActiveJumpY_zero hc hA]
  rw [show deriv (rightJumpS c A) = fun ξ ↦ if ξ ≤ 0 then A * Real.exp ξ else rightActiveJumpY c A ξ
    from funext fun ξ ↦ (deriv_rightJumpS hc hA ξ).trans
      (ite_lt_zero_eq_ite_le (f := fun y ↦ A * Real.exp y) (g := rightActiveJumpY c A) hY0 ξ)]
  exact continuous_ite_le_jump (continuousOn_const.mul Real.continuous_exp.continuousOn)
    (fun ξ hξ ↦ (rightActiveJump_hasDerivWithinAt hc hA hξ).2.continuousWithinAt) hY0

/-- One-sided limits of `rightJumpSigma c A` at $\xi = 0$: $\sigma_c(0^-) = 0$ and
$\sigma_c(0^+) = 1 - c / A$ ($0 < c < A$). -/
theorem rightJumpSigma_limits_zero {c A : ℝ} (hc : 0 < c) (hA : c < A) :
    HasOneSidedLimits (rightJumpSigma c A) 0 0 (1 - c / A) := by
  have hcont : ContinuousOn (fun y ↦ 1 - c / rightActiveJumpY c A y) (Ici 0) :=
    continuousOn_const.sub (continuousOn_const.div
      (fun ξ hξ ↦ (rightActiveJump_hasDerivWithinAt hc hA hξ).2.continuousWithinAt)
      (fun ξ hξ ↦ (hc.trans (rightActiveJump_bounds hc hA hξ).1).ne'))
  refine ⟨tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with y hy using (ite_eq_left hy).symm), ?_⟩
  have h0 := (hcont 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  dsimp only at h0; rw [rightActiveJumpY_zero hc hA] at h0
  exact h0.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy
                      exact (ite_eq_right (not_lt.mpr (mem_Ioi.mp hy).le)).symm)

/-- `(rightJumpSigma c A, rightJumpS c A)` is an entropy traveling wave with jump set `{0}` under
the distributional entropy inequality for any $0 < c < A$. -/
theorem rightJump_isEntropyTravelingWave {c A : ℝ} (hc : 0 < c) (hA : c < A) :
    IsEntropyTravelingWave c {0} (rightJumpSigma c A) (rightJumpS c A) := by
  have hA_pos : 0 < A := hc.trans hA
  have hσ0_mem : 1 - c / A ∈ Icc (0 : ℝ) 1 :=
    ⟨(sub_pos.mpr ((div_lt_one hA_pos).mpr hA)).le, sub_le_self 1 (div_pos hc hA_pos).le⟩
  have hflux_zero : ∀ y, -c * rightJumpSigma c A y +
      logisticFlux (rightJumpSigma c A y) * deriv (rightJumpS c A) y = 0 := fun y ↦ by
    rw [deriv_rightJumpS hc hA, logisticFlux_apply]; dsimp [rightJumpSigma]
    by_cases hy : y < 0
    · rw [ite_eq_left hy, ite_eq_left hy]; ring
    · rw [ite_eq_right hy, ite_eq_right hy]
      have hYne : rightActiveJumpY c A y ≠ 0 :=
        (hc.trans (rightActiveJump_bounds hc hA (not_lt.mp hy)).1).ne'
      field_simp [hYne]; ring
  rw [isEntropyTravelingWave_iff]
  refine ⟨fun ξ ↦ ?_, contDiff_rightJumpS hc hA, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · by_cases hlt : ξ < 0
    · rw [rightJumpSigma_of_neg hlt]; exact ⟨le_rfl, zero_le_one⟩
    · rw [rightJumpSigma_of_nonneg (not_lt.mp hlt)]
      exact ⟨(rightActiveJump_bounds hc hA (not_lt.mp hlt)).2.2.1.le,
        (rightActiveJump_bounds hc hA (not_lt.mp hlt)).2.2.2.le⟩
  · have hflux : HasDerivAt (fun y ↦ -c * rightJumpSigma c A y +
        logisticFlux (rightJumpSigma c A y) * deriv (rightJumpS c A) y) 0 ξ := by
      simpa only [show (fun y ↦ -c * rightJumpSigma c A y +
        logisticFlux (rightJumpSigma c A y) * deriv (rightJumpS c A) y) = fun _ ↦ (0 : ℝ)
        from funext hflux_zero] using hasDerivAt_const ξ (0 : ℝ)
    rcases lt_or_gt_of_ne (show ξ ≠ 0 from hξ) with hlt | hgt
    · refine ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Iio 0, Iio_mem_nhds hlt, fun _ hy ↦ ite_eq_left (mem_Iio.mp hy)⟩), hflux, ?_⟩
      rw [rightJumpS_of_neg hlt, rightJumpSigma_of_neg hlt, sub_zero]
      exact ((Real.hasDerivAt_exp ξ).const_mul A).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio 0, Iio_mem_nhds hlt,
          fun _ hy ↦ by rw [deriv_rightJumpS hc hA, ite_eq_left (mem_Iio.mp hy)]⟩)
    · have hYne : rightActiveJumpY c A ξ ≠ 0 :=
        (hc.trans (rightActiveJump_bounds hc hA hgt.le).1).ne'
      refine ⟨((differentiableAt_const (1 : ℝ)).sub ((differentiableAt_const c).div
          (rightActiveJump_hasDerivAt hc hA hgt).2.differentiableAt hYne)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioi 0, Ioi_mem_nhds hgt, fun _ hy ↦ ite_eq_right (not_lt.mpr (mem_Ioi.mp hy).le)⟩),
        hflux, ?_⟩
      rw [rightJumpS_of_nonneg hgt.le, rightJumpSigma_of_nonneg hgt.le]
      exact ((rightActiveJump_hasDerivAt hc hA hgt).2.congr_deriv
        (by ring : rightActiveJumpS c A ξ - 1 + c / rightActiveJumpY c A ξ =
          rightActiveJumpS c A ξ - (1 - c / rightActiveJumpY c A ξ))).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, Ioi_mem_nhds hgt,
          fun _ hy ↦ by rw [deriv_rightJumpS hc hA, ite_eq_right (not_lt.mpr (mem_Ioi.mp hy).le)]⟩)
  · have h0 : ξ = 0 := hξ; subst h0
    have hadm : HasAdmissibleJump c 0 (1 - c / A) (rightJumpS c A 0) (rightJumpS c A 0)
        (deriv (rightJumpS c A) 0) (deriv (rightJumpS c A) 0) := by
      rw [hasAdmissibleJump_iff, deriv_rightJumpS_zero hc hA]
      refine ⟨by ring, by ring, fun _ ↦ by field_simp [hA_pos.ne']; ring,
        fun _ ↦ hA_pos.le, fun hlt ↦ by linarith [hσ0_mem.1]⟩
    obtain ⟨hRH, hEnt⟩ :=
      (hasRHJump_and_kruzkov_iff_admissible ⟨le_rfl, zero_le_one⟩ hσ0_mem).mpr hadm
    exact ⟨0, 1 - c / A, ⟨le_rfl, zero_le_one⟩, hσ0_mem, rightJumpSigma_limits_zero hc hA,
      Or.inr (by simp [rightJumpSigma, rightActiveJumpY_zero hc hA]), hRH, hEnt⟩

/-- Left vacuum far-field condition for `(rightJumpSigma c A, rightJumpS c A)` ($0 < c < A$). -/
theorem rightJump_isLeftFarField {c A : ℝ} (hc : 0 < c) (hA : c < A) :
    IsLeftFarField 0 (rightJumpSigma c A) (rightJumpS c A) := by
  rw [isLeftFarField_iff]
  have hexp0 : Tendsto (fun ξ ↦ A * Real.exp ξ) atBot (𝓝 0) := by
    simpa using tendsto_const_nhds (x := A).mul Real.tendsto_exp_atBot
  exact ⟨tendsto_const_nhds.congr'
      ((eventually_lt_atBot (0 : ℝ)).mono fun _ hξ ↦ (rightJumpSigma_of_neg hξ).symm),
    hexp0.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun _ hξ ↦ (rightJumpS_of_neg hξ).symm),
    hexp0.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun _ hξ ↦ by
      rw [deriv_rightJumpS hc hA, ite_eq_left hξ])⟩

/-- `(rightJumpSigma c A, rightJumpS c A)` is a one-sided traveling semi-wave ($0 < c < A$). -/
theorem rightJump_isOneSidedTravelingSemiWave {c A : ℝ} (hc : 0 < c) (hA : c < A) :
    IsOneSidedTravelingSemiWave c 0 {0} (rightJumpSigma c A) (rightJumpS c A) :=
  ⟨⟨le_rfl, zero_le_one⟩, rightJump_isEntropyTravelingWave hc hA,
    Or.inl (rightJump_isLeftFarField hc hA)⟩

/-- Right-going single-jump traveling wave under the distributional entropy inequality: for any
$c > 0$ and arbitrary $A > c$, there exists a global one-sided entropy traveling semi-wave
$(\sigma_c, S_c)$ with a single admissible upward jump at $\xi = 0$, satisfying
$\sigma_c(\xi) = 0$ and $S_c(\xi) = A e^\xi$ for $\xi < 0$, $\sigma_c(0^-) = 0$,
$\sigma_c(0^+) = 1 - c / A \in (0, 1)$, continuous at every $\xi \ne 0$, solving the active ODE
with $S_c(0) = Y_c(0) = A$ on $[0, \infty)$, and $(S_c, Y_c, \sigma_c) \to (+\infty, +\infty, 1^-)$
as $\xi \to +\infty$. -/
theorem prop_rightGoing_jump_tw {c A : ℝ} (hc : 0 < c) (hA : c < A) :
    ∃ σ_c S_c : ℝ → ℝ,
      ContDiff ℝ 1 S_c ∧
      IsEntropyTravelingWave c {0} σ_c S_c ∧ IsLeftFarField 0 σ_c S_c ∧
      IsOneSidedTravelingSemiWave c 0 {0} σ_c S_c ∧
      (∀ ξ < 0, σ_c ξ = 0 ∧ S_c ξ = A * Real.exp ξ) ∧ S_c 0 = A ∧ deriv S_c 0 = A ∧
      Tendsto σ_c (𝓝[<] 0) (𝓝 0) ∧ Tendsto σ_c (𝓝[>] 0) (𝓝 (1 - c / A)) ∧
      0 < 1 - c / A ∧ 1 - c / A < 1 ∧ ¬ ContinuousAt σ_c 0 ∧ (∀ ξ ≠ 0, ContinuousAt σ_c ξ) ∧
      (∀ ξ ∈ Ici (0 : ℝ), HasDerivWithinAt S_c (deriv S_c ξ) (Ici 0) ξ ∧
        HasDerivWithinAt (deriv S_c) (S_c ξ - 1 + c / deriv S_c ξ) (Ici 0) ξ) ∧
      (∀ ξ > 0, HasDerivAt S_c (deriv S_c ξ) ξ ∧
        HasDerivAt (deriv S_c) (S_c ξ - 1 + c / deriv S_c ξ) ξ ∧
        σ_c ξ = 1 - c / deriv S_c ξ ∧ c < deriv S_c ξ ∧ 0 < σ_c ξ ∧ σ_c ξ < 1) ∧
      Tendsto S_c atTop atTop ∧ Tendsto (deriv S_c) atTop atTop ∧
      Tendsto σ_c atTop (𝓝[<] 1) := by
  have hA_pos : 0 < A := hc.trans hA
  have hσ0_pos : 0 < 1 - c / A := sub_pos.mpr ((div_lt_one hA_pos).mpr hA)
  have htw := rightJump_isEntropyTravelingWave hc hA
  obtain ⟨hlimL, hlimR⟩ := rightJumpSigma_limits_zero hc hA
  obtain ⟨hS_top, hY_top, hσ_top, _⟩ := rightActiveJump_asymptotics hc hA
  refine ⟨rightJumpSigma c A, rightJumpS c A, contDiff_rightJumpS hc hA,
    htw, rightJump_isLeftFarField hc hA, rightJump_isOneSidedTravelingSemiWave hc hA,
    fun _ hξ ↦ ⟨rightJumpSigma_of_neg hξ, rightJumpS_of_neg hξ⟩,
    by rw [rightJumpS_of_nonneg le_rfl, rightActiveJumpS_zero hc hA], deriv_rightJumpS_zero hc hA,
    hlimL, hlimR, hσ0_pos, sub_lt_self 1 (div_pos hc hA_pos),
    fun hcont ↦ by
      have hL := tendsto_nhds_unique hlimL (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      have hR := tendsto_nhds_unique hlimR (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      linarith,
    fun ξ hne ↦ (htw.2.2.1 ξ hne).1.continuousAt, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_,
    hS_top.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hξ ↦ (rightJumpS_of_nonneg hξ).symm),
    hY_top.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hξ ↦ by
      rw [deriv_rightJumpS hc hA, ite_eq_right (not_lt.mpr hξ)]),
    hσ_top.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hξ ↦
      (rightJumpSigma_of_nonneg hξ).symm)⟩
  · have hEqS : EqOn (rightJumpS c A) (rightActiveJumpS c A) (Ici 0) := fun _ hy ↦
      rightJumpS_of_nonneg hy
    have hEqY : EqOn (deriv (rightJumpS c A)) (rightActiveJumpY c A) (Ici 0) := fun _ hy ↦ by
      rw [deriv_rightJumpS hc hA, ite_eq_right (not_lt.mpr hy)]
    obtain ⟨hdS, hdY⟩ := rightActiveJump_hasDerivWithinAt hc hA hξ
    rw [hEqS hξ, hEqY hξ]; exact ⟨hdS.congr hEqS (hEqS hξ), hdY.congr hEqY (hEqY hξ)⟩
  · have hYeq : deriv (rightJumpS c A) ξ = rightActiveJumpY c A ξ := by
      rw [deriv_rightJumpS hc hA, ite_eq_right hξ.not_gt]
    have hσeq : rightJumpSigma c A ξ = 1 - c / deriv (rightJumpS c A) ξ := by
      rw [rightJumpSigma_of_nonneg hξ.le, hYeq]
    have hSxx := (htw.2.2.1 ξ hξ.ne').2.2; rw [hσeq] at hSxx
    have hb := rightActiveJump_bounds hc hA hξ.le
    exact ⟨(rightJumpS_hasDerivAt hc hA ξ).congr_deriv (deriv_rightJumpS hc hA ξ).symm,
      hSxx.congr_deriv (by ring), hσeq, hYeq ▸ hb.1,
      rightJumpSigma_of_nonneg hξ.le ▸ hb.2.2.1, rightJumpSigma_of_nonneg hξ.le ▸ hb.2.2.2⟩

/-! ### Jump exclusions and at-most-one-jump classification for $c > 0$ -/

/-- Exclusion of active-to-vacuum jumps for right-going ($c > 0$) entropy traveling waves with
vacuum left far field under the distributional entropy inequality. -/
theorem no_active_to_vacuum_jump_of_pos {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hc : 0 < c) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ₀ σMinus : ℝ}
    (hlim : HasOneSidedLimits σ ξ₀ σMinus 0) (hpos : 0 < σMinus) : False :=
  hpos.ne' (prop_no_jump_tw_of_pos hc htw hJ hff hlim hpos.ne').1

private lemma exists_Ioo_right_disjoint_finite_right {J : Set ℝ} (hJ : J.Finite) {a b : ℝ}
    (hab : a < b) : ∃ u ∈ Ioo a b, ∀ x ∈ Ioo a u, x ∉ J := by
  let S := (hJ.subset (inter_subset_left (s := J) (t := Ioo a b))).toFinset
  rcases S.eq_empty_or_nonempty with hemp | hne
  · exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, fun x hx hxJ ↦ Finset.notMem_empty x
      (hemp ▸ (Set.Finite.mem_toFinset _).mpr ⟨hxJ, hx.1, by linarith [hx.2]⟩)⟩
  · have hm : S.min' hne ∈ J ∩ Ioo a b := (Set.Finite.mem_toFinset _).mp (S.min'_mem hne)
    exact ⟨S.min' hne, hm.2, fun x hx hxJ ↦ not_lt_of_ge (S.min'_le x
      ((Set.Finite.mem_toFinset _).mpr ⟨hxJ, hx.1, hx.2.trans hm.2.2⟩)) hx.2⟩

private lemma exists_Ioo_left_disjoint_finite_right {J : Set ℝ} (hJ : J.Finite) {a b : ℝ}
    (hab : a < b) : ∃ v ∈ Ioo a b, ∀ x ∈ Ioo v b, x ∉ J := by
  let S := (hJ.subset (inter_subset_left (s := J) (t := Ioo a b))).toFinset
  rcases S.eq_empty_or_nonempty with hemp | hne
  · exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, fun x hx hxJ ↦ Finset.notMem_empty x
      (hemp ▸ (Set.Finite.mem_toFinset _).mpr ⟨hxJ, by linarith [hx.1], hx.2⟩)⟩
  · have hM : S.max' hne ∈ J ∩ Ioo a b := (Set.Finite.mem_toFinset _).mp (S.max'_mem hne)
    exact ⟨S.max' hne, hM.2, fun x hx hxJ ↦ not_lt_of_ge (S.le_max' x
      ((Set.Finite.mem_toFinset _).mpr ⟨hxJ, hM.2.1.trans hx.1, hx.2⟩)) hx.1⟩

/-- At-most-one-jump classification for right-going ($c > 0$) entropy traveling waves with finite
jump set and vacuum left far field: $\sigma$ has at most one point of discontinuity (at the onset
of the unique active half-line). -/
theorem at_most_one_jump_of_pos {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hc : 0 < c) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ₁ ξ₂ : ℝ}
    (h₁ : ¬ ContinuousAt σ ξ₁) (h₂ : ¬ ContinuousAt σ ξ₂) : ξ₁ = ξ₂ := by
  let E : Set ℝ := {x : ℝ | 0 < σ x}
  have hEne : E.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    exact h₁ (by
      rw [show σ = fun _ ↦ (0 : ℝ) from funext fun x ↦ le_antisymm
        (not_lt.mp fun h ↦ by have : x ∈ E := h; rw [hemp] at this; exact this) (htw.1 x).1]
      exact continuousAt_const)
  obtain ⟨a, ha⟩ := lm_no_asymptotic_vacuum hc.ne' htw hJ hff
  have hEbdd : BddBelow E := ⟨a, fun x hx ↦ by
    by_contra hlt; push Not at hlt; linarith [ha x hlt, show 0 < σ x from hx]⟩
  let ξ₀ : ℝ := sInf E
  have hvac_left : ∀ x < ξ₀, σ x = 0 := fun x hx ↦ by
    by_contra hnz
    exact not_lt_of_ge (csInf_le hEbdd (lt_of_le_of_ne (htw.1 x).1 (Ne.symm hnz))) hx
  have hSξ₀_eq : S ξ₀ = deriv S ξ₀ := (left_vacuum_exp_profile_of_tw htw hJ hff hvac_left).2
  have hS'₀_ge : c ≤ deriv S ξ₀ := by
    by_contra hlt; push Not at hlt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((htw.2.1.continuous_deriv le_rfl).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
    obtain ⟨x, hxE, hxlt⟩ := Real.lt_sInf_add_pos hEne hε
    have hS'x_lt : deriv S x < c := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hEbdd hxE))]
      linarith)
    obtain ⟨hrel, hact⟩ := vacuum_active_relation htw hJ hff hxE
    obtain ⟨hlt1, _, _⟩ := hact hc.ne'
    have hS'x_pos : 0 < deriv S x := by nlinarith [show 0 < 1 - σ x by linarith]
    nlinarith [show 0 < σ x from hxE]
  have hS'_right_gt : ∃ η > 0, ∀ t ∈ Ioc ξ₀ (ξ₀ + η), c < deriv S t := by
    rcases lt_or_eq_of_le hS'₀_ge with hlt | hEq
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        ((htw.2.1.continuous_deriv le_rfl).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hlt))
      exact ⟨ε / 2, half_pos hε, fun t ht ↦ hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        linarith [ht.2])⟩
    · obtain ⟨_, σP0, _, _, hlim0, _, _, _, _⟩ := htw.exists_limits_and_jumps ξ₀
      have hfluxP := (vacuum_zero_flux_limits htw hJ hff hlim0).2
      rw [← hEq, logisticFlux_apply] at hfluxP
      have hσP0 : σP0 = 0 := mul_self_eq_zero.mp
        ((mul_eq_zero.mp (by linear_combination -hfluxP : c * (σP0 * σP0) = 0)).resolve_left hc.ne')
      have hS_lim : Tendsto (fun t ↦ S t - σ t) (𝓝[>] ξ₀) (𝓝 c) := by
        simpa [hSξ₀_eq, ← hEq, hσP0] using
          (htw.2.1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub hlim0.2
      obtain ⟨u, hu, hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (hS_lim.eventually (Ioi_mem_nhds hc))
      obtain ⟨w, hw, hdisj⟩ := exists_Ioo_right_disjoint_finite_right hJ hu
      have hmono : StrictMonoOn (deriv S) (Icc ξ₀ w) :=
        strictMonoOn_of_deriv_pos (convex_Icc ξ₀ w) (htw.2.1.continuous_deriv le_rfl).continuousOn
          fun t ht ↦ by
            rw [interior_Icc] at ht; rw [(htw.2.2.1 t (hdisj t ht)).2.2.deriv]
            exact hpos ⟨ht.1, ht.2.trans hw.2⟩
      exact ⟨w - ξ₀, sub_pos.mpr hw.1, fun t ht ↦
        hEq ▸ hmono (left_mem_Icc.mpr hw.1.le) ⟨ht.1.le, by linarith [ht.2]⟩ ht.1⟩
  obtain ⟨η, hη, hη_gt⟩ := hS'_right_gt
  have hS'_all_gt : ∀ t > ξ₀, c < deriv S t := by
    intro t ht; by_contra hle; push Not at hle
    let B : Set ℝ := {x ∈ Ioi ξ₀ | deriv S x ≤ c}
    have hBne : B.Nonempty := ⟨t, ht, hle⟩
    have hlbB : ∀ x ∈ B, ξ₀ + η ≤ x := fun x hx ↦ by
      by_contra hlt; push Not at hlt; linarith [hη_gt x ⟨hx.1, hlt.le⟩, hx.2]
    have hBbdd : BddBelow B := ⟨ξ₀ + η, hlbB⟩
    let T : ℝ := sInf B
    have hT_gt : ξ₀ < T := by linarith [le_csInf hBne hlbB]
    have hgt_before : ∀ x ∈ Ioo ξ₀ T, c < deriv S x := fun x hx ↦ by
      by_contra hle'; push Not at hle'; exact not_lt_of_ge (csInf_le hBbdd ⟨hx.1, hle'⟩) hx.2
    have hS'T_ge : c ≤ deriv S T := ge_of_tendsto
      ((htw.2.1.continuous_deriv le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hT_gt) fun x hx ↦ (hgt_before x hx).le)
    have hS'T_le : deriv S T ≤ c := by
      by_contra hgt; push Not at hgt
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        ((htw.2.1.continuous_deriv le_rfl).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt))
      obtain ⟨x, hxB, hxlt⟩ := Real.lt_sInf_add_pos hBne hε
      have hbad : c < deriv S x := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hBbdd hxB))]
        linarith)
      linarith [hxB.2]
    have hS'T : deriv S T = c := le_antisymm hS'T_le hS'T_ge
    have hST_gt : c < S T := (hSξ₀_eq ▸ hS'₀_ge).trans_lt
      (strictMonoOn_of_deriv_pos (convex_Icc ξ₀ T) htw.2.1.continuous.continuousOn
        (fun x hx ↦ by rw [interior_Icc] at hx; exact hc.trans (hgt_before x hx))
        (left_mem_Icc.mpr hT_gt.le) (right_mem_Icc.mpr hT_gt.le) hT_gt)
    obtain ⟨σMT, _, _, _, hlimT, _, _, _, _⟩ := htw.exists_limits_and_jumps T
    have hfluxMT := (vacuum_zero_flux_limits htw hJ hff hlimT).1
    rw [hS'T, logisticFlux_apply] at hfluxMT
    have hσMT : σMT = 0 := mul_self_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination -hfluxMT : c * (σMT * σMT) = 0)).resolve_left hc.ne')
    have hST_lim : Tendsto (fun x ↦ S x - σ x) (𝓝[<] T) (𝓝 (S T)) := by
      simpa [hσMT] using
        (htw.2.1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub hlimT.1
    obtain ⟨u, hu, hpos⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hST_lim.eventually (Ioi_mem_nhds (hc.trans hST_gt)))
    obtain ⟨v, hv, hdisj⟩ := exists_Ioo_left_disjoint_finite_right hJ (max_lt hT_gt hu)
    have hcmp := strictMonoOn_of_deriv_pos (convex_Icc v T)
      (htw.2.1.continuous_deriv le_rfl).continuousOn (fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(htw.2.2.1 x (hdisj x hx)).2.2.deriv]
        exact hpos ⟨(le_max_right ξ₀ u).trans_lt (hv.1.trans hx.1), hx.2⟩)
      (left_mem_Icc.mpr hv.2.le) (right_mem_Icc.mpr hv.2.le) hv.2
    linarith [hgt_before v ⟨(le_max_left ξ₀ u).trans_lt hv.1, hv.2⟩]
  have hact_all : ∀ x > ξ₀, 0 < σ x := by
    intro x hx; by_contra hle; push Not at hle
    have hx0 : σ x = 0 := le_antisymm hle (htw.1 x).1
    have hy_ex : ∃ y ∈ Ioo ξ₀ x, 0 < σ y := by
      by_cases h0E : ξ₀ ∈ E
      · obtain ⟨σM0, σP0, _, _, hlim0, hval0, _, _, _⟩ := htw.exists_limits_and_jumps ξ₀
        have hM0 : σM0 = 0 := tendsto_nhds_unique hlim0.1 (tendsto_const_nhds.congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ (hvac_left z hz).symm))
        have hP0_pos : 0 < σP0 := by rcases hval0 with h1 | h2 <;> linarith [show 0 < σ ξ₀ from h0E]
        obtain ⟨v, hv, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
          (hlim0.2.eventually (Ioi_mem_nhds hP0_pos))
        have hv' : ξ₀ < v := hv
        exact ⟨(ξ₀ + min x v) / 2, ⟨by linarith [lt_min hx hv'], by linarith [min_le_left x v]⟩,
          hIoo ⟨by linarith [lt_min hx hv'], by linarith [min_le_right x v]⟩⟩
      · obtain ⟨y, hyE, hylt⟩ := Real.lt_sInf_add_pos hEne (sub_pos.mpr hx)
        exact ⟨y, ⟨lt_of_le_of_ne (csInf_le hEbdd hyE) fun hEq ↦ h0E (hEq ▸ hyE), by linarith⟩, hyE⟩
    obtain ⟨y, ⟨hy_gt, hy_lt⟩, hy_pos⟩ := hy_ex
    let Z : Set ℝ := {t ∈ Ioi y | σ t = 0}
    have hZne : Z.Nonempty := ⟨x, hy_lt, hx0⟩
    have hZbdd : BddBelow Z := ⟨y, fun _ ht ↦ ht.1.le⟩
    let t_star : ℝ := sInf Z
    have ht_ge : y ≤ t_star := le_csInf hZne fun _ ht ↦ ht.1.le
    have hS't : c < deriv S t_star := hS'_all_gt t_star (hy_gt.trans_le ht_ge)
    obtain ⟨σM, σP, _, _, hlim, hval, _, _, _⟩ := htw.exists_limits_and_jumps t_star
    have hM_pos_of_lt : y < t_star → 0 < σM := fun hlt ↦ by
      have hact_before : ∀ s ∈ Ioo y t_star, 0 < σ s := fun s hs ↦ by
        by_contra hle'; push Not at hle'
        exact not_lt_of_ge (csInf_le hZbdd ⟨hs.1, le_antisymm hle' (htw.1 s).1⟩) hs.2
      have hcont_f : ContinuousAt (fun s ↦ 1 - c / deriv S s) t_star :=
        continuousAt_const.sub (continuousAt_const.div
          (htw.2.1.continuous_deriv le_rfl).continuousAt (hc.trans hS't).ne')
      have hM_eq : σM = 1 - c / deriv S t_star := tendsto_nhds_unique hlim.1
        ((hcont_f.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt) fun s hs ↦
            ((vacuum_active_relation htw hJ hff (hact_before s hs)).2 hc.ne').2.2.symm))
      rw [hM_eq]; exact sub_pos.mpr ((div_lt_one (hc.trans hS't)).mpr hS't)
    have hP_pos : 0 < σP := by
      rcases eq_or_lt_of_le ht_ge with hEq | hlt
      · by_contra hPle; push Not at hPle
        have hP0 : σP = 0 := le_antisymm hPle (ge_of_tendsto hlim.2
          (Eventually.of_forall fun z ↦ (htw.1 z).1))
        have hM_pos : 0 < σM := by
          rcases hval with h1 | h2 <;> [rw [← hEq] at h1; rw [← hEq, hP0] at h2] <;> linarith
        exact no_active_to_vacuum_jump_of_pos hc htw hJ hff (hP0 ▸ hlim) hM_pos
      · have hM_pos := hM_pos_of_lt hlt
        have hMP : σM = σP := by_contra fun hne ↦
          hM_pos.ne' (prop_no_jump_tw_of_pos hc htw hJ hff hlim hne).1
        linarith
    obtain ⟨v, hv, hpos_v⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hlim.2.eventually (Ioi_mem_nhds hP_pos))
    have hlb : v ∈ lowerBounds Z := fun z hzZ ↦ by
      have hz_gt : t_star < z := lt_of_le_of_ne (csInf_le hZbdd hzZ) fun hEq ↦ by
        rcases eq_or_lt_of_le ht_ge with hEq2 | hlt
        · rw [← hEq, ← hEq2] at hzZ; exact lt_irrefl y hzZ.1
        · have hM_pos := hM_pos_of_lt hlt; rcases hval with h1 | h2 <;> linarith [hEq ▸ hzZ.2]
      by_contra hlt; push Not at hlt
      linarith [show 0 < σ z from hpos_v ⟨hz_gt, hlt⟩, hzZ.2]
    exact not_lt_of_ge (le_csInf hZne hlb) hv
  have hcont_ne : ∀ ξ ≠ ξ₀, ContinuousAt σ ξ := fun ξ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iio ξ₀, Iio_mem_nhds hlt, fun _ hy ↦ (hvac_left _ hy).symm⟩)
    · have hcont_f : ContinuousAt (fun y ↦ 1 - c / deriv S y) ξ :=
        continuousAt_const.sub (continuousAt_const.div
          (htw.2.1.continuous_deriv le_rfl).continuousAt (hc.trans (hS'_all_gt ξ hgt)).ne')
      exact hcont_f.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi ξ₀, Ioi_mem_nhds hgt, fun _ hy ↦
          ((vacuum_active_relation htw hJ hff (hact_all _ hy)).2 hc.ne').2.2.symm⟩)
  exact (by_contra fun hne ↦ h₁ (hcont_ne ξ₁ hne) : ξ₁ = ξ₀).trans
    (by_contra fun hne ↦ h₂ (hcont_ne ξ₂ hne) : ξ₂ = ξ₀).symm

end Papers.arxiv_2608_12226
