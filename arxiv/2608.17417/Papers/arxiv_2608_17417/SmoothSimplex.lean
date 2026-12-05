module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pahan Dewasurendra, Subhashini
   Jayawardhana, "Self-Bounding Regret Matching+ in Potential Games and Product-Simplex
   Optimization", arXiv:2608.17417, https://arxiv.org/abs/2608.17417. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17417.ConservationLaw
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Smooth Optimization over One Simplex (`δ`-Free Bound)

This module formalizes Section 3.1 (`sec:optimization`) and Appendix C (`app:smooth`) of
`arXiv:2608.17417`:

* `simplexRange`: objective range `Δ_f = max_{x ∈ Δ} f(x) - min_{x ∈ Δ} f(x)`.
* `simplexGapOfUtility`, `simplexKKTGap`: the simplex KKT gap
  `Gap(x) = max_{y ∈ Δ} ⟨y - x, ∇ f(x)⟩ = max_a ∇_a f(x) - ⟨x, ∇ f(x)⟩` (`eq:kktgap`).
* `rmPlus_high_state_smooth_cost`: the high-state normalization and smoothness inequality
  (`eq:smoothcost`, Appendix C), also reused blockwise in `ProductSimplex`.
* `smooth_simplex_uniform_regret_and_kkt_rate` (**Theorem 4**, `thm:smooth`): uniform regret
  and state-norm bound `Reg_T ≤ R_T ≤ M` (`eq:smoothstate`), squared KKT-gap budget
  `∑_{t < T} Gap(x_t)^2 ≤ C` (`eq:gapsum`), and `O(ε^{-2})` KKT rate (`eq:kktrate`).
-/

public section

namespace Papers.arxiv_2608_17417

open Finset Cslib.GameTheory
open scoped RealInnerProductSpace

section SimplexGapAndRange

variable {ι : Type*} [Fintype ι]

/-- The range `Δ_f = sup_{x ∈ Δ} f(x) - inf_{x ∈ Δ} f(x)` of an objective `f` on `simplexSet ι`. -/
noncomputable def simplexRange (f : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  sSup (f '' simplexSet ι) - sInf (f '' simplexSet ι)

/-- Attainment of the maximum and minimum of a continuous objective on `simplexSet ι`, showing
that `simplexRange f = max_{x ∈ Δ} f(x) - min_{x ∈ Δ} f(x)`. -/
theorem exists_max_min_on_simplexSet [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContinuousOn f (simplexSet ι)) :
    ∃ xMax ∈ simplexSet ι, ∃ xMin ∈ simplexSet ι,
      (∀ x ∈ simplexSet ι, f x ≤ f xMax) ∧
      (∀ x ∈ simplexSet ι, f xMin ≤ f x) ∧
      simplexRange f = f xMax - f xMin := by
  obtain ⟨xMax, hxMax, hMax⟩ := isCompact_simplexSet.exists_isMaxOn nonempty_simplexSet hf
  obtain ⟨xMin, hxMin, hMin⟩ := isCompact_simplexSet.exists_isMinOn nonempty_simplexSet hf
  have hsup : sSup (f '' simplexSet ι) = f xMax := by
    refine IsGreatest.csSup_eq ⟨⟨xMax, hxMax, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hMax hx
  have hinf : sInf (f '' simplexSet ι) = f xMin := by
    refine IsLeast.csInf_eq ⟨⟨xMin, hxMin, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hMin hx
  exact ⟨xMax, hxMax, xMin, hxMin, fun x hx ↦ hMax hx, fun x hx ↦ hMin hx,
    by rw [simplexRange, hsup, hinf]⟩

/-- Any two points in `simplexSet ι` satisfy `f y - f x ≤ simplexRange f`. -/
theorem sub_le_simplexRange {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContinuousOn f (simplexSet ι)) {x y : EuclideanSpace ℝ ι}
    (hx : x ∈ simplexSet ι) (hy : y ∈ simplexSet ι) :
    f y - f x ≤ simplexRange f := by
  have : Nonempty ι := let ⟨a, _⟩ := (mem_simplexSet_iff.1 hx).exists_pos; ⟨a⟩
  obtain ⟨xMax, -, xMin, -, hMax, hMin, hR⟩ := exists_max_min_on_simplexSet hf
  rw [hR]
  linarith [hMax y hy, hMin x hx]

/-- `simplexRange f` is nonnegative for any continuous objective on a nonempty simplex. -/
theorem simplexRange_nonneg [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContinuousOn f (simplexSet ι)) : 0 ≤ simplexRange f := by
  obtain ⟨x, hx⟩ := nonempty_simplexSet (ι := ι)
  have h := sub_le_simplexRange hf hx hx
  linarith

/-- The linear simplex gap `max_a u[a] - ⟨x, u⟩` of a strategy `x` against utility vector `u`
(defined as `0` when `ι` is empty). -/
noncomputable def simplexGapOfUtility (x u : ι → ℝ) : ℝ :=
  if h : (univ : Finset ι).Nonempty then univ.sup' h u - ∑ a, x a * u a else 0

/-- Formula for `simplexGapOfUtility` on a nonempty index type. -/
theorem simplexGapOfUtility_eq_sup'_sub [Nonempty ι] (x u : ι → ℝ) :
    simplexGapOfUtility x u = univ.sup' univ_nonempty u - ∑ a, x a * u a := by
  unfold simplexGapOfUtility
  exact dite_eq_left univ_nonempty

/-- For any mixed strategy `x`, `simplexGapOfUtility x u ≥ 0`. -/
theorem simplexGapOfUtility_nonneg {x : ι → ℝ} (hx : IsMixedStrategy x) (u : ι → ℝ) :
    0 ≤ simplexGapOfUtility x u := by
  unfold simplexGapOfUtility
  split_ifs with hne
  · have hle : ∑ a, x a * u a ≤ univ.sup' hne u :=
      hx.dotProduct_le_of_forall_le fun a ↦ le_sup' u (mem_univ a)
    linarith
  · exact le_rfl

/-- `simplexGapOfUtility x u` is at most the `ℓ_∞` norm of the one-step RM+ state increment
`rmPlusStepIncrement r x u`. -/
theorem simplexGapOfUtility_le_linfNorm_stepIncrement {r x : ι → ℝ}
    (hr : ∀ a, 0 ≤ r a) (hx : IsMixedStrategy x) (u : ι → ℝ) :
    simplexGapOfUtility x u ≤ linfNorm (rmPlusStepIncrement r x u) := by
  unfold simplexGapOfUtility
  split_ifs with hne
  · obtain ⟨a₀, -, ha₀⟩ := exists_max_image univ u hne
    have hsup : univ.sup' hne u = u a₀ :=
      le_antisymm (sup'_le hne u fun a ha ↦ ha₀ a ha) (le_sup' u (mem_univ a₀))
    have hgap0 : 0 ≤ u a₀ - ∑ b, x b * u b := by
      have hle : ∑ b, x b * u b ≤ u a₀ :=
        hx.dotProduct_le_of_forall_le fun b ↦ ha₀ b (mem_univ b)
      linarith
    have hg : rmPlusGain x u a₀ = u a₀ - ∑ b, x b * u b := rmPlusGain_apply x u a₀
    have hnonneg : 0 ≤ r a₀ + rmPlusGain x u a₀ := add_nonneg (hr a₀) (by linarith)
    have hr' := rmPlusNextState_eq_of_nonneg hnonneg
    have hq : rmPlusStepIncrement r x u a₀ = u a₀ - ∑ b, x b * u b := by
      rw [rmPlusStepIncrement_apply, hr', add_sub_cancel_left, hg]
    rw [hsup, ← hq]
    exact (le_abs_self _).trans (abs_le_linfNorm _ a₀)
  · exact linfNorm_nonneg _

/-- `simplexGapOfUtility x u ≤ ‖rmPlusStepIncrement r x u‖₂`. -/
theorem simplexGapOfUtility_le_l2Norm_stepIncrement {r x : ι → ℝ}
    (hr : ∀ a, 0 ≤ r a) (hx : IsMixedStrategy x) (u : ι → ℝ) :
    simplexGapOfUtility x u ≤ l2Norm (rmPlusStepIncrement r x u) :=
  (simplexGapOfUtility_le_linfNorm_stepIncrement hr hx u).trans (linfNorm_le_l2Norm _)

/-- `√2`-Lipschitzness of `u ↦ simplexGapOfUtility p u` in Euclidean norm for any fixed mixed
strategy `p` (Appendix D, Equation `eq:postgap`ff.). -/
theorem simplexGapOfUtility_sub_le {p : ι → ℝ} (hp : IsMixedStrategy p) (u v : ι → ℝ) :
    simplexGapOfUtility p u - simplexGapOfUtility p v ≤ Real.sqrt 2 * l2Norm (u - v) := by
  classical
  unfold simplexGapOfUtility
  split_ifs with hne
  · obtain ⟨a₀, -, ha₀⟩ := exists_max_image univ u hne
    have hsup_u : univ.sup' hne u = u a₀ :=
      le_antisymm (sup'_le hne u fun a ha ↦ ha₀ a ha) (le_sup' u (mem_univ a₀))
    have hsup_v : v a₀ ≤ univ.sup' hne v := le_sup' v (mem_univ a₀)
    let e : ι → ℝ := Pi.single a₀ 1
    have he : IsMixedStrategy e := isMixedStrategy_single a₀
    have hdiff : (u a₀ - ∑ b, p b * u b) - (v a₀ - ∑ b, p b * v b) =
        ∑ b, (e b - p b) * (u b - v b) := by
      have hu : ∑ b, e b * (u b - v b) = u a₀ - v a₀ := by
        rw [sum_eq_single a₀]
        · simp [e]
        · intro b _ hb; simp [e, Pi.single_eq_of_ne hb]
        · intro h; exact absurd (mem_univ a₀) h
      rw [show (∑ b, (e b - p b) * (u b - v b)) =
          (∑ b, e b * (u b - v b)) - ∑ b, p b * (u b - v b) by
        simp only [sub_mul, sum_sub_distrib]]
      rw [hu]
      simp only [mul_sub, sum_sub_distrib]
      ring
    calc (univ.sup' hne u - ∑ a, p a * u a) - (univ.sup' hne v - ∑ a, p a * v a)
        ≤ (u a₀ - ∑ a, p a * u a) - (v a₀ - ∑ a, p a * v a) := by linarith
      _ = ∑ b, (e b - p b) * (u b - v b) := hdiff
      _ ≤ |∑ b, (e b - p b) * (u b - v b)| := le_abs_self _
      _ ≤ l2Norm (e - p) * l2Norm (u - v) := abs_sum_mul_le_l2Norm_mul (e - p) (u - v)
      _ ≤ Real.sqrt 2 * l2Norm (u - v) :=
          mul_le_mul_of_nonneg_right (simplex_l2Norm_sub_le_sqrt_two he hp) (l2Norm_nonneg _)
  · rw [sub_self]
    exact mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _)

/-- The simplex KKT gap `Gap(x) = max_a ∇_a f(x) - ⟨x, ∇ f(x)⟩` (Equation `eq:kktgap`). -/
noncomputable def simplexKKTGap (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  simplexGapOfUtility x.ofLp (gradient f x).ofLp

/-- Equation `eq:kktgap`: `simplexKKTGap f x = sup_{y ∈ Δ} ⟨y - x, ∇ f(x)⟩` (attained at a vertex).
-/
theorem simplexKKTGap_eq_sSup [Nonempty ι] (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    simplexKKTGap f x = sSup ((fun y ↦ ⟪y - x, gradient f x⟫) '' simplexSet ι) := by
  classical
  have hne : (univ : Finset ι).Nonempty := univ_nonempty
  obtain ⟨a₀, -, ha₀⟩ := exists_max_image univ (gradient f x).ofLp hne
  have hsup : univ.sup' hne (gradient f x).ofLp = (gradient f x).ofLp a₀ :=
    le_antisymm (sup'_le hne _ fun a ha ↦ ha₀ a ha) (le_sup' _ (mem_univ a₀))
  have hgap : simplexKKTGap f x =
      (gradient f x).ofLp a₀ - ∑ a, x.ofLp a * (gradient f x).ofLp a := by
    unfold simplexKKTGap simplexGapOfUtility
    rw [dite_eq_left hne, hsup]
  have hinner : ∀ y : EuclideanSpace ℝ ι,
      ⟪y - x, gradient f x⟫ =
        (∑ a, y.ofLp a * (gradient f x).ofLp a) - ∑ a, x.ofLp a * (gradient f x).ofLp a := by
    intro y
    rw [PiLp.inner_apply, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    change (gradient f x).ofLp a * (y.ofLp a - x.ofLp a) =
      y.ofLp a * (gradient f x).ofLp a - x.ofLp a * (gradient f x).ofLp a
    ring
  symm
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · refine ⟨WithLp.toLp 2 (Pi.single a₀ 1), mem_simplexSet_iff.2 (isMixedStrategy_single a₀), ?_⟩
    dsimp only
    rw [hinner, hgap]
    have hsingle : ∑ a, (Pi.single a₀ (1 : ℝ) : ι → ℝ) a * (gradient f x).ofLp a =
        (gradient f x).ofLp a₀ := by
      rw [sum_eq_single a₀]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (mem_univ a₀) h
    change (∑ a, (Pi.single a₀ (1 : ℝ) : ι → ℝ) a * (gradient f x).ofLp a) -
      ∑ a, x.ofLp a * (gradient f x).ofLp a = _
    rw [hsingle]
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [hinner, hgap]
    have hle : ∑ a, y.ofLp a * (gradient f x).ofLp a ≤ (gradient f x).ofLp a₀ :=
      (mem_simplexSet_iff.1 hy).dotProduct_le_of_forall_le fun a ↦ ha₀ a (mem_univ a)
    linarith

/-- Nonnegativity of `simplexKKTGap f x` for `x ∈ simplexSet ι`. -/
theorem simplexKKTGap_nonneg (f : EuclideanSpace ℝ ι → ℝ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ simplexSet ι) : 0 ≤ simplexKKTGap f x :=
  simplexGapOfUtility_nonneg (mem_simplexSet_iff.1 hx) _

end SimplexGapAndRange

section SmoothOneStep

variable {ι : Type*} [Fintype ι]

/-- Threshold `H = max {2 m G, 9 m L}` from Equation `eq:constants`. -/
def smoothThreshold (m : ℕ) (G L : ℝ) : ℝ :=
  max (2 * (m : ℝ) * G) (9 * (m : ℝ) * L)

/-- Formula for `smoothThreshold`. -/
theorem smoothThreshold_eq (m : ℕ) (G L : ℝ) :
    smoothThreshold m G L = max (2 * (m : ℝ) * G) (9 * (m : ℝ) * L) := by
  rfl

/-- Nonnegativity of `smoothThreshold` when `0 ≤ G`. -/
theorem smoothThreshold_nonneg (m : ℕ) {G : ℝ} (hG : 0 ≤ G) (L : ℝ) :
    0 ≤ smoothThreshold m G L := by
  rw [smoothThreshold_eq]
  exact le_trans (by positivity) (le_max_left _ _)

/-- Uniform state-norm bound `M = H + 2 √(m - 1) Δ_f` from Equation `eq:constants`. -/
noncomputable def smoothStateBound (m : ℕ) (G L Δ : ℝ) : ℝ :=
  smoothThreshold m G L + 2 * Real.sqrt (m - 1 : ℕ) * Δ

/-- Squared KKT-gap constant `C = H^2 + 2 √m M Δ_f` from Equation `eq:constants`. -/
noncomputable def smoothGapConstant (m : ℕ) (G L Δ : ℝ) : ℝ :=
  smoothThreshold m G L ^ 2 + 2 * Real.sqrt (m : ℝ) * smoothStateBound m G L Δ * Δ

/-- Coordinatewise bound `|g[a]| ≤ G` when the utility coordinate range is at most `G`. -/
theorem abs_rmPlusGain_le_of_range {x u : ι → ℝ} (hx : IsMixedStrategy x) {G : ℝ}
    (hG : ∀ a b, |u a - u b| ≤ G) (a : ι) : |rmPlusGain x u a| ≤ G := by
  have hrew : rmPlusGain x u a = ∑ b, x b * (u a - u b) := by
    rw [rmPlusGain_apply]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hx.sum_eq_one, one_mul]
  rw [hrew]
  calc |∑ b, x b * (u a - u b)|
      ≤ ∑ b, |x b * (u a - u b)| := abs_sum_le_sum_abs _ _
    _ = ∑ b, x b * |u a - u b| := sum_congr rfl fun b _ ↦ by
        rw [abs_mul, abs_of_nonneg (hx.nonneg b)]
    _ ≤ ∑ b, x b * G := sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (hG a b) (hx.nonneg b)
    _ = G := by rw [← sum_mul, hx.sum_eq_one, one_mul]

/-- Coordinatewise increment bound `|q[a]| ≤ G` under utility coordinate range `≤ G`
(Appendix C). -/
theorem abs_rmPlusStepIncrement_le_of_range {r x u : ι → ℝ} (hr : ∀ a, 0 ≤ r a)
    (hx : IsMixedStrategy x) {G : ℝ} (hG : ∀ a b, |u a - u b| ≤ G) (a : ι) :
    |rmPlusStepIncrement r x u a| ≤ G := by
  have hg := abs_rmPlusGain_le_of_range hx hG a
  rw [rmPlusStepIncrement_apply, rmPlusNextState_apply]
  rcases le_total 0 (r a + rmPlusGain x u a) with hpos | hneg
  · rw [max_eq_right hpos, add_sub_cancel_left]
    exact hg
  · rw [max_eq_left hneg, zero_sub, abs_neg, abs_of_nonneg (hr a)]
    have h1 : -rmPlusGain x u a ≤ G := (neg_le_abs _).trans hg
    linarith

/-- If the utility range is `0`, then `rmPlusGain = 0`, `rmPlusNextState = r`,
`rmPlusStepIncrement = 0`, `rmPlusNextStrategy = x`, and `simplexGapOfUtility = 0`. -/
theorem rmPlus_eq_of_range_zero {r x u : ι → ℝ} (h : IsConsistentRegretState r x)
    (hG0 : ∀ a b, |u a - u b| ≤ 0) :
    rmPlusGain x u = 0 ∧ rmPlusNextState r x u = r ∧ rmPlusStepIncrement r x u = 0 ∧
      rmPlusNextStrategy r x u = x ∧ simplexGapOfUtility x u = 0 := by
  have hg0 : rmPlusGain x u = 0 := by
    funext a
    have hab := abs_rmPlusGain_le_of_range h.isMixedStrategy hG0 a
    exact abs_nonpos_iff.1 hab
  have hr' : rmPlusNextState r x u = r := by
    funext a
    rw [rmPlusNextState_apply, hg0, Pi.zero_apply, add_zero, max_eq_right (h.nonneg a)]
  have hq : rmPlusStepIncrement r x u = 0 := by
    funext a
    rw [rmPlusStepIncrement_apply, hr', sub_self, Pi.zero_apply]
  have hx' : rmPlusNextStrategy r x u = x := by
    by_cases hr0 : r = 0
    · exact rmPlusNextStrategy_of_eq_zero (hr'.trans hr0)
    · rw [rmPlusNextStrategy_of_ne_zero (hr'.symm ▸ hr0), hr', ← h.eq_normalize hr0]
  have hgap : simplexGapOfUtility x u = 0 := by
    refine le_antisymm ?_ (simplexGapOfUtility_nonneg h.isMixedStrategy u)
    calc simplexGapOfUtility x u
        ≤ l2Norm (rmPlusStepIncrement r x u) :=
          simplexGapOfUtility_le_l2Norm_stepIncrement h.nonneg h.isMixedStrategy u
      _ = 0 := by rw [hq, l2Norm_zero]
  exact ⟨hg0, hr', hq, hx', hgap⟩

/-- **High-state normalization & smoothness inequality (`eq:smoothcost`, Appendix C)**:
when `0 < G`, utility coordinate range is `≤ G`, and `R' ≥ H = max {2 m G, 9 m L}`:
1. `r ≠ 0` (the update cannot leave the origin),
2. `(L / 2) * ‖x' - x‖₂^2 ≤ ‖q‖₂^2 / (2 s')`,
3. `(L / 2) * ‖x' - x‖₂^2 ≤ D / 2`.
Also reused blockwise in `ProductSimplex`. -/
theorem rmPlus_high_state_smooth_cost {r x u : ι → ℝ} (h : IsConsistentRegretState r x)
    {G : ℝ} (hGpos : 0 < G) (hG : ∀ a b, |u a - u b| ≤ G) (L : NNReal)
    (hhigh : smoothThreshold (Fintype.card ι) G (L : ℝ) ≤ l2Norm (rmPlusNextState r x u)) :
    r ≠ 0 ∧ 0 < l1Norm (rmPlusNextState r x u) ∧
      (L : ℝ) / 2 * l2Norm (rmPlusNextStrategy r x u - x) ^ 2 ≤
        l2Norm (rmPlusStepIncrement r x u) ^ 2 / (2 * l1Norm (rmPlusNextState r x u)) ∧
      (L : ℝ) / 2 * l2Norm (rmPlusNextStrategy r x u - x) ^ 2 ≤
        rmPlusForwardGain r x u / 2 := by
  set r' := rmPlusNextState r x u
  set x' := rmPlusNextStrategy r x u
  set q := rmPlusStepIncrement r x u
  set s' := l1Norm r'
  set m := Fintype.card ι
  have hm_pos : 0 < m := Fintype.card_pos_iff.2 (let ⟨a, _⟩ := h.isMixedStrategy.exists_pos; ⟨a⟩)
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  have hH_ge_2mG : 2 * (m : ℝ) * G ≤ l2Norm r' :=
    (le_max_left _ _).trans hhigh
  have hH_ge_9mL : 9 * (m : ℝ) * (L : ℝ) ≤ l2Norm r' :=
    (le_max_right _ _).trans hhigh
  have hs'_ge_R' : l2Norm r' ≤ s' := l2Norm_le_l1Norm r'
  have hs'_pos : 0 < s' := by
    have : 0 < 2 * (m : ℝ) * G := by positivity
    linarith
  have hr'_ne : r' ≠ 0 := by
    intro h0
    dsimp only [s'] at hs'_pos
    rw [h0, l1Norm_zero] at hs'_pos
    exact lt_irrefl 0 hs'_pos
  -- Step 1: Cannot transition from the origin because `‖[g]_+‖₂ ≤ √m G < 2 m G ≤ H`.
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hsq : ∑ a, r' a ^ 2 ≤ (m : ℝ) * G ^ 2 := by
      calc ∑ a, r' a ^ 2
          ≤ ∑ _a : ι, G ^ 2 := sum_le_sum fun a _ ↦ by
            have hqa : |q a| ≤ G := abs_rmPlusStepIncrement_le_of_range h.nonneg
              h.isMixedStrategy hG a
            have heq : q a = r' a := by
              dsimp only [q]
              rw [rmPlusStepIncrement_apply]
              change r' a - r a = r' a
              rw [hr0, Pi.zero_apply, sub_zero]
            rw [heq] at hqa
            rw [← sq_abs (r' a)]
            exact pow_le_pow_left₀ (abs_nonneg _) hqa 2
        _ = (m : ℝ) * G ^ 2 := by simp [m]
    have hR'_le : l2Norm r' ≤ Real.sqrt (m : ℝ) * G := by
      rw [l2Norm_eq_sqrt, ← Real.sqrt_sq hGpos.le, ← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have hsqrt_lt : Real.sqrt (m : ℝ) < 2 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have hsq_le : Real.sqrt (m : ℝ) ≤ m := by
        rw [Real.sqrt_le_iff]
        exact ⟨hm_real_pos.le, by nlinarith⟩
      linarith
    have hlt : Real.sqrt (m : ℝ) * G < 2 * (m : ℝ) * G :=
      mul_lt_mul_of_pos_right hsqrt_lt hGpos
    linarith
  -- Step 2: Normalization bound `‖x' - x‖₂ ≤ (2 √m / s') ‖q‖₂ ≤ (3 √m / s') ‖q‖₂`.
  have hs_pos : 0 < ∑ a, r a := (sum_pos_iff_ne_zero_of_nonneg h.nonneg).2 hr_ne
  have hs'_sum : ∑ a, r' a = s' := (l1Norm_of_nonneg (rmPlusNextState_nonneg r x u)).symm
  have hs'_sum_pos : 0 < ∑ a, r' a := hs'_sum.symm ▸ hs'_pos
  have hx_eq : x = (∑ a, r a)⁻¹ • r := h.eq_normalize hr_ne
  have hx'_eq : x' = (∑ a, r' a)⁻¹ • r' := rmPlusNextStrategy_of_ne_zero hr'_ne
  have hnorm_diff : l2Norm (x' - x) ≤ 2 * Real.sqrt (m : ℝ) / s' * l2Norm q := by
    calc l2Norm (x' - x)
        ≤ l1Norm (x' - x) := l2Norm_le_l1Norm _
      _ = l1Norm (x - x') := l1Norm_sub_comm _ _
      _ ≤ 2 * (∑ a, r' a)⁻¹ * l1Norm (r - r') := by
          rw [hx_eq, hx'_eq]
          exact l1Norm_normalize_sub_le_two_div h.nonneg hs_pos hs'_sum_pos
      _ = 2 * s'⁻¹ * l1Norm q := by
          have hq_eq : r' - r = q := funext fun a ↦ (rmPlusStepIncrement_apply r x u a).symm
          rw [hs'_sum, l1Norm_sub_comm r r', hq_eq]
      _ ≤ 2 * s'⁻¹ * (Real.sqrt (m : ℝ) * l2Norm q) := by
          gcongr
          exact l1Norm_le_sqrt_card_mul_l2Norm q
      _ = 2 * Real.sqrt (m : ℝ) / s' * l2Norm q := by ring
  have hsq_diff : l2Norm (x' - x) ^ 2 ≤ 9 * (m : ℝ) / s' ^ 2 * l2Norm q ^ 2 := by
    have hle1 : l2Norm (x' - x) ^ 2 ≤ (2 * Real.sqrt (m : ℝ) / s' * l2Norm q) ^ 2 :=
      pow_le_pow_left₀ (l2Norm_nonneg _) hnorm_diff 2
    have hrew : (2 * Real.sqrt (m : ℝ) / s' * l2Norm q) ^ 2 =
        4 * (m : ℝ) / s' ^ 2 * l2Norm q ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [hrew] at hle1
    have h49 : 4 * (m : ℝ) / s' ^ 2 ≤ 9 * (m : ℝ) / s' ^ 2 := by
      gcongr
      norm_num
    exact hle1.trans (mul_le_mul_of_nonneg_right h49 (sq_nonneg _))
  -- Step 3: Multiply by `L / 2` and use `9 m L ≤ s'`.
  have hcost_q : (L : ℝ) / 2 * l2Norm (x' - x) ^ 2 ≤ l2Norm q ^ 2 / (2 * s') := by
    have h9mL_le_s' : 9 * (m : ℝ) * (L : ℝ) ≤ s' := hH_ge_9mL.trans hs'_ge_R'
    calc (L : ℝ) / 2 * l2Norm (x' - x) ^ 2
        ≤ (L : ℝ) / 2 * (9 * (m : ℝ) / s' ^ 2 * l2Norm q ^ 2) := by
          exact mul_le_mul_of_nonneg_left hsq_diff (by positivity)
      _ = (9 * (m : ℝ) * (L : ℝ)) / (2 * s' ^ 2) * l2Norm q ^ 2 := by ring
      _ ≤ s' / (2 * s' ^ 2) * l2Norm q ^ 2 := by gcongr
      _ = l2Norm q ^ 2 / (2 * s') := by field_simp [hs'_pos.ne']
  have hcost_D : (L : ℝ) / 2 * l2Norm (x' - x) ^ 2 ≤ rmPlusForwardGain r x u / 2 := by
    have hstep := rmPlus_stepgain h u hs'_pos
    calc (L : ℝ) / 2 * l2Norm (x' - x) ^ 2
        ≤ l2Norm q ^ 2 / (2 * s') := hcost_q
      _ = (l2Norm q ^ 2 / s') / 2 := by ring
      _ ≤ rmPlusForwardGain r x u / 2 := by linarith
  exact ⟨hr_ne, hs'_pos, hcost_q, hcost_D⟩

end SmoothOneStep

section SmoothSimplexTrajectory

variable {ι : Type*} [Fintype ι]

/-- Parameter-free RM+ trajectory on a single simplex from zero initialization `r_0 = 0` with
utilities `u_t = ∇ f(x_t)`. -/
noncomputable def smoothRMPlusIter (f : EuclideanSpace ℝ ι → ℝ) (x₀ : ι → ℝ) :
    ℕ → (ι → ℝ) × (ι → ℝ)
  | 0 => (0, x₀)
  | t + 1 =>
    let p := smoothRMPlusIter f x₀ t
    let u := (gradient f (WithLp.toLp 2 p.2)).ofLp
    (rmPlusNextState p.1 p.2 u, rmPlusNextStrategy p.1 p.2 u)

/-- Regret state `r_t` of one-simplex smooth RM+ at step `t`. -/
noncomputable def smoothRMPlusState (f : EuclideanSpace ℝ ι → ℝ) (x₀ : ι → ℝ) (t : ℕ) : ι → ℝ :=
  (smoothRMPlusIter f x₀ t).1

/-- Strategy `x_{t+1}` of one-simplex smooth RM+ at step `t` (`t = 0` is `x₀`). -/
noncomputable def smoothRMPlusStrategy (f : EuclideanSpace ℝ ι → ℝ) (x₀ : ι → ℝ) (t : ℕ) : ι → ℝ :=
  (smoothRMPlusIter f x₀ t).2

/-- Utility vector `u_t = ∇ f(x_t)` observed at step `t` of one-simplex smooth RM+. -/
noncomputable def smoothRMPlusUtility (f : EuclideanSpace ℝ ι → ℝ) (x₀ : ι → ℝ) (t : ℕ) : ι → ℝ :=
  (gradient f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t))).ofLp

/-- Equivalence of `smoothRMPlusState` and `smoothRMPlusStrategy` with `rmPlusState` and
`rmPlusStrategy` driven by `smoothRMPlusUtility`. -/
theorem smoothRMPlus_eq_rmPlus (f : EuclideanSpace ℝ ι → ℝ) (x₀ : ι → ℝ) (t : ℕ) :
    smoothRMPlusState f x₀ t = rmPlusState (smoothRMPlusUtility f x₀) 0 x₀ t ∧
      smoothRMPlusStrategy f x₀ t = rmPlusStrategy (smoothRMPlusUtility f x₀) 0 x₀ t := by
  induction t with
  | zero =>
    exact ⟨(rmPlusState_zero _ _ _).symm, (rmPlusStrategy_zero _ _ _).symm⟩
  | succ t ih =>
    constructor
    · change rmPlusNextState (smoothRMPlusState f x₀ t) (smoothRMPlusStrategy f x₀ t)
        (smoothRMPlusUtility f x₀ t) = _
      rw [ih.1, ih.2, rmPlusState_succ]
    · change rmPlusNextStrategy (smoothRMPlusState f x₀ t) (smoothRMPlusStrategy f x₀ t)
        (smoothRMPlusUtility f x₀ t) = _
      rw [ih.1, ih.2, rmPlusStrategy_succ]

/-- State equivalence with `rmPlusState`. -/
theorem smoothRMPlusState_eq (f : EuclideanSpace ℝ ι → ℝ) (x₀ : ι → ℝ) (t : ℕ) :
    smoothRMPlusState f x₀ t = rmPlusState (smoothRMPlusUtility f x₀) 0 x₀ t :=
  (smoothRMPlus_eq_rmPlus f x₀ t).1

/-- Strategy equivalence with `rmPlusStrategy`. -/
theorem smoothRMPlusStrategy_eq (f : EuclideanSpace ℝ ι → ℝ) (x₀ : ι → ℝ) (t : ℕ) :
    smoothRMPlusStrategy f x₀ t = rmPlusStrategy (smoothRMPlusUtility f x₀) 0 x₀ t :=
  (smoothRMPlus_eq_rmPlus f x₀ t).2

/-- Consistency of every iterate of `smoothRMPlusIter`. -/
theorem isConsistentRegretState_smoothRMPlus (f : EuclideanSpace ℝ ι → ℝ) {x₀ : ι → ℝ}
    (hx₀ : IsMixedStrategy x₀) (t : ℕ) :
    IsConsistentRegretState (smoothRMPlusState f x₀ t) (smoothRMPlusStrategy f x₀ t) := by
  rw [smoothRMPlusState_eq, smoothRMPlusStrategy_eq]
  exact isConsistentRegretState_rmPlusIter _ (isConsistentRegretState_zero hx₀) t

/-- One-step ascent inequality (`eq:halfgain`) when `R_{t+1} ≥ H` and `G > 0`:
both `f(x_{t+1}) - f(x_t) ≥ D_t / 2` and `f(x_{t+1}) - f(x_t) ≥ ‖q_t‖₂^2 / (2 s_{t+1})`. -/
theorem smoothRMPlus_high_step_ascent {f : EuclideanSpace ℝ ι → ℝ} {L : NNReal} {G : ℝ}
    (hf : ∀ x ∈ simplexSet ι, DifferentiableAt ℝ f x)
    (hlip : LipschitzOnWith L (gradient f) (simplexSet ι))
    (hGpos : 0 < G)
    (hG : ∀ x ∈ simplexSet ι, ∀ a b, |(gradient f x).ofLp a - (gradient f x).ofLp b| ≤ G)
    {x₀ : ι → ℝ} (hx₀ : IsMixedStrategy x₀) {t : ℕ}
    (hhigh : smoothThreshold (Fintype.card ι) G (L : ℝ) ≤
      l2Norm (smoothRMPlusState f x₀ (t + 1))) :
    let u := smoothRMPlusUtility f x₀
    let xt : EuclideanSpace ℝ ι := WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)
    let xt1 : EuclideanSpace ℝ ι := WithLp.toLp 2 (smoothRMPlusStrategy f x₀ (t + 1))
    let r := smoothRMPlusState f x₀ t
    let r1 := smoothRMPlusState f x₀ (t + 1)
    let x := smoothRMPlusStrategy f x₀ t
    f xt1 - f xt ≥ rmPlusForwardGain r x (u t) / 2 ∧
      f xt1 - f xt ≥ l2Norm (rmPlusStepIncrement r x (u t)) ^ 2 / (2 * l1Norm r1) := by
  intro u xt xt1 r r1 x
  have hcons := isConsistentRegretState_smoothRMPlus f hx₀ t
  have hxt_mem : xt ∈ simplexSet ι := mem_simplexSet_iff.2 hcons.isMixedStrategy
  have hcons1 := isConsistentRegretState_smoothRMPlus f hx₀ (t + 1)
  have hxt1_mem : xt1 ∈ simplexSet ι := mem_simplexSet_iff.2 hcons1.isMixedStrategy
  have hr1_eq : r1 = rmPlusNextState r x (u t) := by
    simp only [r1, r, x, u, smoothRMPlusState_eq, smoothRMPlusStrategy_eq, rmPlusState_succ]
  have hx1_eq : smoothRMPlusStrategy f x₀ (t + 1) = rmPlusNextStrategy r x (u t) := by
    simp only [r, x, u, smoothRMPlusState_eq, smoothRMPlusStrategy_eq, rmPlusStrategy_succ]
  have hhigh' : smoothThreshold (Fintype.card ι) G (L : ℝ) ≤ l2Norm (rmPlusNextState r x (u t)) :=
    hr1_eq ▸ hhigh
  have hG_ut : ∀ a b, |u t a - u t b| ≤ G := hG xt hxt_mem
  have hcost := rmPlus_high_state_smooth_cost hcons hGpos hG_ut L hhigh'
  have hquad := smooth_lower_bound_on_convex convex_simplexSet hf hlip hxt_mem hxt1_mem
  have hinner : ⟪gradient f xt, xt1 - xt⟫ = rmPlusForwardGain r x (u t) := by
    rw [PiLp.inner_apply, rmPlusForwardGain_eq_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    have hdiff : (xt1 - xt).ofLp a = rmPlusNextStrategy r x (u t) a - x a := by
      change smoothRMPlusStrategy f x₀ (t + 1) a - x a = _
      rw [hx1_eq]
    change (xt1 - xt).ofLp a * (gradient f xt).ofLp a = _
    rw [hdiff]
    rfl
  have hnorm_eq : ‖xt1 - xt‖ = l2Norm (rmPlusNextStrategy r x (u t) - x) := by
    rw [l2Norm_eq_euclideanNorm]
    congr 1
  rw [hinner, hnorm_eq] at hquad
  have hstep := rmPlus_stepgain hcons (u t) hcost.2.1
  rw [hr1_eq]
  refine ⟨by linarith [hcost.2.2.2], ?_⟩
  have h2 : l2Norm (rmPlusStepIncrement r x (u t)) ^ 2 / (2 * l1Norm (rmPlusNextState r x (u t))) =
      l2Norm (rmPlusStepIncrement r x (u t)) ^ 2 / l1Norm (rmPlusNextState r x (u t)) -
        l2Norm (rmPlusStepIncrement r x (u t)) ^ 2 / (2 * l1Norm (rmPlusNextState r x (u t))) := by
    ring
  linarith [hcost.2.2.1]

/-- **Theorem 4 (Uniform regret and an `ε^{-2}` KKT rate, `thm:smooth`, Equations `eq:smoothstate`,
`eq:gapsum`, `eq:kktrate`)**:
on a single simplex `Δ_m` with `L`-smooth objective `f`, range `Δ_f`, and gradient coordinate
range `≤ G`, parameter-free RM+ from `r_0 = 0` satisfies for every `T ≥ 1`:
1. `Reg_T ≤ R_T ≤ M`,
2. `∑_{t < T} Gap(x_t)^2 ≤ C`,
3. `min_{t < T} Gap(x_t) ≤ √(C / T)`, and
4. `T ≥ C / ε^2` suffices for an `ε`-KKT point. -/
theorem smooth_simplex_uniform_regret_and_kkt_rate {f : EuclideanSpace ℝ ι → ℝ} {L : NNReal}
    {G : ℝ} (hf : ∀ x ∈ simplexSet ι, DifferentiableAt ℝ f x)
    (hlip : LipschitzOnWith L (gradient f) (simplexSet ι))
    (hG : ∀ x ∈ simplexSet ι, ∀ a b, |(gradient f x).ofLp a - (gradient f x).ofLp b| ≤ G)
    {x₀ : ι → ℝ} (hx₀ : IsMixedStrategy x₀) {T : ℕ} (hT : 1 ≤ T) :
    let u := smoothRMPlusUtility f x₀
    let m := Fintype.card ι
    let Δ := simplexRange f
    let M := smoothStateBound m G (L : ℝ) Δ
    let C := smoothGapConstant m G (L : ℝ) Δ
    (rmPlusRegret u 0 x₀ T ≤ l2Norm (smoothRMPlusState f x₀ T) ∧
      l2Norm (smoothRMPlusState f x₀ T) ≤ M) ∧
    (∑ t ∈ range T, simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2 ≤ C) ∧
    (∃ t < T, simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ≤
      Real.sqrt (C / (T : ℝ))) ∧
    (∀ ε > 0, C / ε ^ 2 ≤ (T : ℝ) →
      ∃ t < T, simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ≤ ε) := by
  classical
  intro u m Δ M C
  have hne_i : Nonempty ι := let ⟨a, _⟩ := hx₀.exists_pos; ⟨a⟩
  have hcont : ContinuousOn f (simplexSet ι) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hΔ0 : 0 ≤ Δ := simplexRange_nonneg hcont
  have hG0 : 0 ≤ G := by
    obtain ⟨a⟩ := hne_i
    have h0 := hG (WithLp.toLp 2 x₀) (mem_simplexSet_iff.2 hx₀) a a
    simpa using h0
  have hH0 : 0 ≤ smoothThreshold m G (L : ℝ) :=
    le_trans (by positivity) (le_max_left _ _)
  have hM0 : 0 ≤ M := by
    dsimp only [M, smoothStateBound]
    positivity
  have hC0 : 0 ≤ C := by
    dsimp only [C, smoothGapConstant]
    positivity
  have h₀ : IsConsistentRegretState (0 : ι → ℝ) x₀ := isConsistentRegretState_zero hx₀
  have hpath := rmPlus_path_regret_bound u h₀ T
  have hreg_le_R : rmPlusRegret u 0 x₀ T ≤ l2Norm (smoothRMPlusState f x₀ T) := by
    rw [smoothRMPlusState_eq]
    exact hpath.1.trans hpath.2.1
  -- Helper: state-norm monotonicity along the trajectory.
  have hmono : ∀ t,
      l2Norm (smoothRMPlusState f x₀ t) ≤ l2Norm (smoothRMPlusState f x₀ (t + 1)) := by
    intro t
    have hcons := isConsistentRegretState_smoothRMPlus f hx₀ t
    rw [smoothRMPlusState_eq, smoothRMPlusState_eq, rmPlusState_succ]
    exact rmPlus_l2Norm_le_next (by rwa [← smoothRMPlusState_eq, ← smoothRMPlusStrategy_eq]) (u t)
  have hmono_le : ∀ {a b}, a ≤ b →
      l2Norm (smoothRMPlusState f x₀ a) ≤ l2Norm (smoothRMPlusState f x₀ b) :=
    fun {_ _} hab ↦ monotone_nat_of_le_succ hmono hab
  -- Prove both the uniform state bound (for all `t`) and the squared-gap sum bound.
  have hstate_and_gap :
      (∀ t, l2Norm (smoothRMPlusState f x₀ t) ≤ M) ∧
        ∑ t ∈ range T, simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2 ≤ C := by
    rcases hG0.eq_or_lt with rfl | hGpos
    · -- Degenerate case `G = 0`: every gradient is constant across coordinates, so `r_t = 0` and
      -- `Gap(x_t) = 0` for all `t`.
      have hzero : ∀ t, smoothRMPlusState f x₀ t = 0 ∧
          simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) = 0 := by
        intro t
        have hr0 : smoothRMPlusState f x₀ t = 0 := by
          induction t with
          | zero => rfl
          | succ k ih =>
            have hcons := isConsistentRegretState_smoothRMPlus f hx₀ k
            have hstep := rmPlus_eq_of_range_zero hcons
              (hG (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ k))
                (mem_simplexSet_iff.2 hcons.isMixedStrategy))
            rw [smoothRMPlusState_eq, rmPlusState_succ, ← smoothRMPlusState_eq,
              ← smoothRMPlusStrategy_eq]
            exact hstep.2.1.trans ih
        have hcons := isConsistentRegretState_smoothRMPlus f hx₀ t
        have hstep := rmPlus_eq_of_range_zero hcons
          (hG (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t))
            (mem_simplexSet_iff.2 hcons.isMixedStrategy))
        exact ⟨hr0, hstep.2.2.2.2⟩
      refine ⟨fun t ↦ by rw [(hzero t).1, l2Norm_zero]; exact hM0, ?_⟩
      have hsum0 : ∑ t ∈ range T,
          simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2 = 0 :=
        sum_eq_zero fun t _ ↦ by rw [(hzero t).2, zero_pow two_ne_zero]
      linarith
    · -- Generic case `0 < G`.
      set H := smoothThreshold m G (L : ℝ)
      -- First prove `∀ t, l2Norm (smoothRMPlusState f x₀ t) ≤ M`.
      have hR_le_M : ∀ t, l2Norm (smoothRMPlusState f x₀ t) ≤ M := by
        intro t
        by_cases hreach : ∃ s ≤ t, H ≤ l2Norm (smoothRMPlusState f x₀ s)
        · -- Let `τ` be the first step `s` with `H ≤ R_s`. Since `R_0 = 0 < H`, `τ ≥ 1`.
          let τ := Nat.find hreach
          have hτ_spec := Nat.find_spec hreach
          have hτ_le_t : τ ≤ t := hτ_spec.1
          have hτ_high : H ≤ l2Norm (smoothRMPlusState f x₀ τ) := hτ_spec.2
          have hH_pos : 0 < H := by
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 Fintype.card_pos
            have : 0 < 2 * (m : ℝ) * G := by positivity
            exact lt_of_lt_of_le this (le_max_left _ _)
          have hτ_pos : 1 ≤ τ := by
            by_contra h0
            have hτ0 : τ = 0 := by omega
            rw [hτ0] at hτ_high
            have : l2Norm (smoothRMPlusState f x₀ 0) = 0 := by
              rw [smoothRMPlusState_eq, rmPlusState_zero, l2Norm_zero]
            linarith
          have hprev_lt : l2Norm (smoothRMPlusState f x₀ (τ - 1)) < H := by
            by_contra hge
            push Not at hge
            have hlt : τ - 1 < τ := by omega
            exact Nat.find_min hreach hlt ⟨by omega, hge⟩
          -- From `τ - 1` onward, every step `s` (`τ - 1 ≤ s < t`) has `R_{s+1} ≥ R_τ ≥ H`.
          have hhigh_all : ∀ s, τ - 1 ≤ s → H ≤ l2Norm (smoothRMPlusState f x₀ (s + 1)) :=
            fun s hs ↦ hτ_high.trans (hmono_le (by omega))
          -- Sum sharp charge from `τ - 1` to `t`.
          have hcharge_sum : l2Norm (smoothRMPlusState f x₀ t) -
              l2Norm (smoothRMPlusState f x₀ (τ - 1)) ≤
              Real.sqrt (m - 1 : ℕ) * ∑ s ∈ Ico (τ - 1) t, rmPlusForwardGainAt u 0 x₀ s := by
            have htele : l2Norm (smoothRMPlusState f x₀ t) -
                l2Norm (smoothRMPlusState f x₀ (τ - 1)) =
                ∑ s ∈ Ico (τ - 1) t,
                  (l2Norm (smoothRMPlusState f x₀ (s + 1)) -
                    l2Norm (smoothRMPlusState f x₀ s)) := by
              rw [sum_Ico_eq_sub _ (by omega : τ - 1 ≤ t),
                sum_range_sub (fun k ↦ l2Norm (smoothRMPlusState f x₀ k)) t,
                sum_range_sub (fun k ↦ l2Norm (smoothRMPlusState f x₀ k)) (τ - 1)]
              ring
            rw [htele, mul_sum]
            refine sum_le_sum fun s _ ↦ ?_
            have hcons := isConsistentRegretState_rmPlusIter u h₀ s
            have hsc := rmPlus_sharp_charge hcons (u s)
            rw [← rmPlusForwardGainAt_eq] at hsc
            simpa only [smoothRMPlusState_eq, rmPlusState_succ] using hsc
          -- Sum ascent `D_s ≤ 2 (f(x_{s+1}) - f(x_s))` over `Ico (τ - 1) t`.
          have hgain_sum : ∑ s ∈ Ico (τ - 1) t, rmPlusForwardGainAt u 0 x₀ s ≤ 2 * Δ := by
            have hstep_le : ∀ s ∈ Ico (τ - 1) t, rmPlusForwardGainAt u 0 x₀ s ≤
                2 * (f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ (s + 1))) -
                  f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ s))) := by
              intro s hs
              have hasc := smoothRMPlus_high_step_ascent hf hlip hGpos hG hx₀
                (hhigh_all s (mem_Ico.1 hs).1)
              have hD_eq : rmPlusForwardGainAt u 0 x₀ s =
                  rmPlusForwardGain (smoothRMPlusState f x₀ s)
                    (smoothRMPlusStrategy f x₀ s) (u s) := by
                rw [rmPlusForwardGainAt_eq, smoothRMPlusState_eq, smoothRMPlusStrategy_eq]
              linarith [hasc.1]
            calc ∑ s ∈ Ico (τ - 1) t, rmPlusForwardGainAt u 0 x₀ s
                ≤ ∑ s ∈ Ico (τ - 1) t,
                    2 * (f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ (s + 1))) -
                      f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ s))) :=
                  sum_le_sum hstep_le
              _ = 2 * (f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) -
                    f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ (τ - 1)))) := by
                  rw [← mul_sum, sum_Ico_eq_sub _ (by omega : τ - 1 ≤ t),
                    sum_range_sub (fun k ↦ f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ k))) t,
                    sum_range_sub (fun k ↦ f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ k)))
                      (τ - 1)]
                  ring
              _ ≤ 2 * Δ := by
                  gcongr
                  exact sub_le_simplexRange hcont
                    (mem_simplexSet_iff.2
                      (isConsistentRegretState_smoothRMPlus f hx₀ (τ - 1)).isMixedStrategy)
                    (mem_simplexSet_iff.2
                      (isConsistentRegretState_smoothRMPlus f hx₀ t).isMixedStrategy)
          have hmul : Real.sqrt (m - 1 : ℕ) * ∑ s ∈ Ico (τ - 1) t, rmPlusForwardGainAt u 0 x₀ s ≤
              Real.sqrt (m - 1 : ℕ) * (2 * Δ) :=
            mul_le_mul_of_nonneg_left hgain_sum (Real.sqrt_nonneg _)
          dsimp only [M, smoothStateBound]
          linarith
        · push Not at hreach
          have hlt := hreach t le_rfl
          dsimp only [M, smoothStateBound]
          nlinarith [Real.sqrt_nonneg (m - 1 : ℕ)]
      -- Now prove the squared KKT-gap sum bound `∑_{t < T} Gap(x_t)^2 ≤ C`.
      have hgap_sq_le : ∀ s,
          simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ s)) ^ 2 ≤
            l2Norm (smoothRMPlusState f x₀ (s + 1)) ^ 2 -
              l2Norm (smoothRMPlusState f x₀ s) ^ 2 := by
        intro s
        have hcons := isConsistentRegretState_smoothRMPlus f hx₀ s
        have hgap_q := simplexGapOfUtility_le_l2Norm_stepIncrement hcons.nonneg
          hcons.isMixedStrategy (u s)
        have hgap_nonneg := simplexGapOfUtility_nonneg hcons.isMixedStrategy (u s)
        have hsq_q := rmPlus_sq_stepIncrement_le_sq_norm_sub hcons (u s)
        have hr1 : rmPlusNextState (smoothRMPlusState f x₀ s) (smoothRMPlusStrategy f x₀ s) (u s) =
            smoothRMPlusState f x₀ (s + 1) := by
          simp only [u, smoothRMPlusState_eq, smoothRMPlusStrategy_eq, rmPlusState_succ]
        rw [hr1] at hsq_q
        calc simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ s)) ^ 2
            ≤ l2Norm (rmPlusStepIncrement (smoothRMPlusState f x₀ s)
                (smoothRMPlusStrategy f x₀ s) (u s)) ^ 2 :=
              pow_le_pow_left₀ hgap_nonneg hgap_q 2
          _ ≤ l2Norm (smoothRMPlusState f x₀ (s + 1)) ^ 2 -
                l2Norm (smoothRMPlusState f x₀ s) ^ 2 := hsq_q
      have hgap_sum :
          ∑ t ∈ range T, simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2 ≤ C := by
        by_cases hreach : ∃ s ≤ T, H ≤ l2Norm (smoothRMPlusState f x₀ s)
        · let τ := Nat.find hreach
          have hτ_spec := Nat.find_spec hreach
          have hτ_le_T : τ ≤ T := hτ_spec.1
          have hτ_high : H ≤ l2Norm (smoothRMPlusState f x₀ τ) := hτ_spec.2
          have hH_pos : 0 < H := by
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 Fintype.card_pos
            have : 0 < 2 * (m : ℝ) * G := by positivity
            exact lt_of_lt_of_le this (le_max_left _ _)
          have hτ_pos : 1 ≤ τ := by
            by_contra h0
            have hτ0 : τ = 0 := by omega
            rw [hτ0] at hτ_high
            have : l2Norm (smoothRMPlusState f x₀ 0) = 0 := by
              rw [smoothRMPlusState_eq, rmPlusState_zero, l2Norm_zero]
            linarith
          have hprev_lt : l2Norm (smoothRMPlusState f x₀ (τ - 1)) < H := by
            by_contra hge
            push Not at hge
            exact Nat.find_min hreach (by omega : τ - 1 < τ) ⟨by omega, hge⟩
          -- Split `range T` at `τ - 1`.
          have hsplit : ∑ t ∈ range T,
              simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2 =
              (∑ t ∈ range (τ - 1),
                simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2) +
              ∑ t ∈ Ico (τ - 1) T,
                simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2 := by
            rw [← sum_range_add_sum_Ico _ (by omega : τ - 1 ≤ T)]
          -- Pre-threshold sum `≤ H^2`.
          have hpre : ∑ t ∈ range (τ - 1),
              simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2 ≤ H ^ 2 := by
            calc ∑ t ∈ range (τ - 1),
                  simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2
                ≤ ∑ t ∈ range (τ - 1),
                    (l2Norm (smoothRMPlusState f x₀ (t + 1)) ^ 2 -
                      l2Norm (smoothRMPlusState f x₀ t) ^ 2) :=
                  sum_le_sum fun t _ ↦ hgap_sq_le t
              _ = l2Norm (smoothRMPlusState f x₀ (τ - 1)) ^ 2 -
                    l2Norm (smoothRMPlusState f x₀ 0) ^ 2 :=
                  sum_range_sub (fun k ↦ l2Norm (smoothRMPlusState f x₀ k) ^ 2) (τ - 1)
              _ = l2Norm (smoothRMPlusState f x₀ (τ - 1)) ^ 2 := by
                  have h0 : l2Norm (smoothRMPlusState f x₀ 0) = 0 := by
                    rw [smoothRMPlusState_eq, rmPlusState_zero, l2Norm_zero]
                  rw [h0, zero_pow two_ne_zero, sub_zero]
              _ ≤ H ^ 2 := pow_le_pow_left₀ (l2Norm_nonneg _) hprev_lt.le 2
          -- Post-threshold sum `≤ 2 √m M Δ`.
          have hpost : ∑ t ∈ Ico (τ - 1) T,
              simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2 ≤
              2 * Real.sqrt (m : ℝ) * M * Δ := by
            have hstep_post : ∀ s ∈ Ico (τ - 1) T,
                simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ s)) ^ 2 ≤
                  2 * Real.sqrt (m : ℝ) * M *
                    (f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ (s + 1))) -
                      f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ s))) := by
              intro s hs
              have hhigh_s : H ≤ l2Norm (smoothRMPlusState f x₀ (s + 1)) :=
                hτ_high.trans (hmono_le (by have := (mem_Ico.1 hs).1; omega))
              have hasc := smoothRMPlus_high_step_ascent hf hlip hGpos hG hx₀ hhigh_s
              have hcons := isConsistentRegretState_smoothRMPlus f hx₀ s
              have hgap_q := simplexGapOfUtility_le_l2Norm_stepIncrement hcons.nonneg
                hcons.isMixedStrategy (u s)
              have hgap_nonneg := simplexGapOfUtility_nonneg hcons.isMixedStrategy (u s)
              have hs1_pos : 0 < l1Norm (smoothRMPlusState f x₀ (s + 1)) :=
                lt_of_lt_of_le (lt_of_lt_of_le hH_pos hhigh_s) (l2Norm_le_l1Norm _)
              have hs1_le : l1Norm (smoothRMPlusState f x₀ (s + 1)) ≤ Real.sqrt (m : ℝ) * M := by
                calc l1Norm (smoothRMPlusState f x₀ (s + 1))
                    ≤ Real.sqrt (m : ℝ) * l2Norm (smoothRMPlusState f x₀ (s + 1)) :=
                      l1Norm_le_sqrt_card_mul_l2Norm _
                  _ ≤ Real.sqrt (m : ℝ) * M :=
                      mul_le_mul_of_nonneg_left (hR_le_M (s + 1)) (Real.sqrt_nonneg _)
              have hq_le : l2Norm (rmPlusStepIncrement (smoothRMPlusState f x₀ s)
                  (smoothRMPlusStrategy f x₀ s) (u s)) ^ 2 ≤
                  2 * l1Norm (smoothRMPlusState f x₀ (s + 1)) *
                    (f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ (s + 1))) -
                      f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ s))) := by
                have h2s : 0 < 2 * l1Norm (smoothRMPlusState f x₀ (s + 1)) := by positivity
                have hdiv := (div_le_iff₀ h2s).1 hasc.2
                linarith
              have hdf_nonneg : 0 ≤ f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ (s + 1))) -
                  f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ s)) := by
                have hD0 := rmPlus_forwardGain_nonneg hcons (u s)
                linarith [hasc.1]
              calc simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ s)) ^ 2
                  ≤ l2Norm (rmPlusStepIncrement (smoothRMPlusState f x₀ s)
                      (smoothRMPlusStrategy f x₀ s) (u s)) ^ 2 :=
                    pow_le_pow_left₀ hgap_nonneg hgap_q 2
                _ ≤ 2 * l1Norm (smoothRMPlusState f x₀ (s + 1)) *
                      (f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ (s + 1))) -
                        f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ s))) := hq_le
                _ ≤ 2 * (Real.sqrt (m : ℝ) * M) *
                      (f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ (s + 1))) -
                        f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ s))) := by
                    gcongr
                _ = 2 * Real.sqrt (m : ℝ) * M *
                      (f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ (s + 1))) -
                        f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ s))) := by ring
            calc ∑ t ∈ Ico (τ - 1) T,
                  simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2
                ≤ ∑ t ∈ Ico (τ - 1) T,
                    2 * Real.sqrt (m : ℝ) * M *
                      (f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ (t + 1))) -
                        f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t))) :=
                  sum_le_sum hstep_post
              _ = 2 * Real.sqrt (m : ℝ) * M *
                    (f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ T)) -
                      f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ (τ - 1)))) := by
                  rw [← mul_sum, sum_Ico_eq_sub _ (by omega : τ - 1 ≤ T),
                    sum_range_sub (fun k ↦ f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ k))) T,
                    sum_range_sub (fun k ↦ f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ k)))
                      (τ - 1)]
                  ring
              _ ≤ 2 * Real.sqrt (m : ℝ) * M * Δ := by
                  gcongr
                  exact sub_le_simplexRange hcont
                    (mem_simplexSet_iff.2
                      (isConsistentRegretState_smoothRMPlus f hx₀ (τ - 1)).isMixedStrategy)
                    (mem_simplexSet_iff.2
                      (isConsistentRegretState_smoothRMPlus f hx₀ T).isMixedStrategy)
          dsimp only [C, smoothGapConstant]
          linarith
        · push Not at hreach
          have hT_lt := hreach T le_rfl
          have hsum_le : ∑ t ∈ range T,
              simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2 ≤ H ^ 2 := by
            calc ∑ t ∈ range T,
                  simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2
                ≤ ∑ t ∈ range T,
                    (l2Norm (smoothRMPlusState f x₀ (t + 1)) ^ 2 -
                      l2Norm (smoothRMPlusState f x₀ t) ^ 2) :=
                  sum_le_sum fun t _ ↦ hgap_sq_le t
              _ = l2Norm (smoothRMPlusState f x₀ T) ^ 2 -
                    l2Norm (smoothRMPlusState f x₀ 0) ^ 2 :=
                  sum_range_sub (fun k ↦ l2Norm (smoothRMPlusState f x₀ k) ^ 2) T
              _ = l2Norm (smoothRMPlusState f x₀ T) ^ 2 := by
                  have h0 : l2Norm (smoothRMPlusState f x₀ 0) = 0 := by
                    rw [smoothRMPlusState_eq, rmPlusState_zero, l2Norm_zero]
                  rw [h0, zero_pow two_ne_zero, sub_zero]
              _ ≤ H ^ 2 := pow_le_pow_left₀ (l2Norm_nonneg _) hT_lt.le 2
          have hC_ge : H ^ 2 ≤ C := by
            dsimp only [C, smoothGapConstant, H]
            have hterm : 0 ≤ 2 * Real.sqrt (m : ℝ) * M * Δ := by positivity
            linarith
          exact hsum_le.trans hC_ge
      exact ⟨hR_le_M, hgap_sum⟩
  -- Deduce the minimum KKT gap and `ε^{-2}` rate by averaging.
  have hT_ne : (range T).Nonempty := ⟨0, mem_range.2 (by omega)⟩
  obtain ⟨tMin, htMin_mem, htMin⟩ :=
    exists_min_image (range T)
      (fun t ↦ simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t))) hT_ne
  have hmin_nonneg : 0 ≤ simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ tMin)) :=
    simplexKKTGap_nonneg f
      (mem_simplexSet_iff.2 (isConsistentRegretState_smoothRMPlus f hx₀ tMin).isMixedStrategy)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hmin_sq : simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ tMin)) ^ 2 ≤
      C / (T : ℝ) := by
    rw [le_div_iff₀ hT_pos]
    calc simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ tMin)) ^ 2 * (T : ℝ)
        = ∑ _t ∈ range T,
            simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ tMin)) ^ 2 := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ range T,
            simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ t)) ^ 2 :=
          sum_le_sum fun t ht ↦ pow_le_pow_left₀ hmin_nonneg (htMin t ht) 2
      _ ≤ C := hstate_and_gap.2
  have hmin_le : simplexKKTGap f (WithLp.toLp 2 (smoothRMPlusStrategy f x₀ tMin)) ≤
      Real.sqrt (C / (T : ℝ)) := by
    rw [← Real.sqrt_sq hmin_nonneg]
    exact Real.sqrt_le_sqrt hmin_sq
  refine ⟨⟨hreg_le_R, hstate_and_gap.1 T⟩, hstate_and_gap.2,
    ⟨tMin, mem_range.1 htMin_mem, hmin_le⟩, ?_⟩
  intro ε hε hTε
  refine ⟨tMin, mem_range.1 htMin_mem, hmin_le.trans ?_⟩
  rw [Real.sqrt_le_iff]
  refine ⟨hε.le, ?_⟩
  rw [div_le_iff₀ hT_pos]
  have hC_le : C ≤ (T : ℝ) * ε ^ 2 := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hε)).1 hTε
    linarith
  linarith

end SmoothSimplexTrajectory

end Papers.arxiv_2608_17417
