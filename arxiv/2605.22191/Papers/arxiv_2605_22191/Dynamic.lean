module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22191.TwoPointVR

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Dynamic Regret for `TP-VR-Opt`

Formalization of Section 5 (`thm:dynamic_regret`) and Appendix C (`lem:dynamic_optimistic_ineq`,
`lem:epoch-dynamic-optimistic`) of `arXiv:2605.22191v1`, building on
`Papers.arxiv_2605_22191.TwoPointVR`:
* Dynamic optimistic projected-gradient inequalities over contiguous intervals `Finset.Ico a b`
  and `Finset.range T` (`lem:epoch-dynamic-optimistic`, `lem:dynamic_optimistic_ineq`);
* Path-length contraction under shrinking and dynamic regret reduction to the center sequence;
* General `(η, δ)` expected dynamic regret bound (`thm:dynamic_regret`, part 1);
* Oracle-tuned `O(√(d S_bar_T (D^2 + D P_T)))` bound (`thm:dynamic_regret`, part 2) and an
  intended-domain non-vacuity witness on `unitBallDomain 2` with non-constant comparator.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Dynamic Optimistic Projected-Gradient Inequalities
(`lem:dynamic_optimistic_ineq`, `lem:epoch-dynamic-optimistic`) -/

section DynamicOptimistic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma sum_Ico_dynamic_potential_eq (y' u' : ℕ → E) {a b : ℕ} (hab : a < b) :
    ∑ t ∈ Finset.Ico a b, (‖u' t - y' t‖ ^ 2 - ‖u' t - y' (t + 1)‖ ^ 2) =
      (‖u' a - y' a‖ ^ 2 - ‖u' (b - 1) - y' b‖ ^ 2) +
        ∑ t ∈ Finset.Ico (a + 1) b, (‖u' t - y' t‖ ^ 2 - ‖u' (t - 1) - y' t‖ ^ 2) := by
  have h1 : a + 1 ≤ b := hab
  induction b, h1 using Nat.le_induction with
  | base =>
      simp only [Nat.add_sub_cancel, Finset.Ico_self, Finset.sum_empty, add_zero]
      rw [Finset.sum_Ico_succ_top (le_refl a), Finset.Ico_self, Finset.sum_empty, zero_add]
  | succ b hb ih =>
      have hab' : a < b := hb
      rw [Finset.sum_Ico_succ_top hab'.le, ih hab',
        Finset.sum_Ico_succ_top hb, Nat.add_sub_cancel]
      ring

omit [CompleteSpace E] in
private lemma norm_sq_sub_norm_sq_le_diam {C : Set E} {D : ℝ}
    (hCdiam : ∀ u ∈ C, ∀ v ∈ C, ‖u - v‖ ≤ D) {x xPrev y : E}
    (hx : x ∈ C) (hxPrev : xPrev ∈ C) (hy : y ∈ C) :
    ‖x - y‖ ^ 2 - ‖xPrev - y‖ ^ 2 ≤ 2 * D * ‖x - xPrev‖ := by
  have hid : ‖x - y‖ ^ 2 - ‖xPrev - y‖ ^ 2 =
      ⟪x - xPrev, (x - y) + (xPrev - y)⟫_ℝ := by
    rw [show x - xPrev = (x - y) - (xPrev - y) by abel, inner_sub_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (xPrev - y) (x - y)]
    ring
  have hcs := real_inner_le_norm (x - xPrev) ((x - y) + (xPrev - y))
  have htri : ‖(x - y) + (xPrev - y)‖ ≤ 2 * D := by
    calc ‖(x - y) + (xPrev - y)‖ ≤ ‖x - y‖ + ‖xPrev - y‖ := norm_add_le _ _
      _ ≤ D + D := add_le_add (hCdiam x hx y hy) (hCdiam xPrev hxPrev y hy)
      _ = 2 * D := by ring
  have hmul := mul_le_mul_of_nonneg_left htri (norm_nonneg (x - xPrev))
  linarith

/-- **Lemma `lem:epoch-dynamic-optimistic`**: dynamic optimistic projected-gradient bound over a
contiguous round interval `Finset.Ico a b`. -/
lemma epoch_dynamic_optimistic_ico {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcv : Convex ℝ C) {D : ℝ} (hCdiam : ∀ u ∈ C, ∀ v ∈ C, ‖u - v‖ ≤ D)
    (y' y m gHat u' : ℕ → E) {η : ℝ} (hη : 0 < η) {a b : ℕ} (hab : a ≤ b)
    (hu' : ∀ t ∈ Finset.Ico a b, u' t ∈ C)
    (hy : ∀ t ∈ Finset.Ico a b, y t = Optimization.metricProj C (y' t - η • m t))
    (hy' : ∀ t ∈ Finset.Ico a b,
      y' (t + 1) = Optimization.metricProj C (y' t - η • gHat t)) :
    ∑ t ∈ Finset.Ico a b, ⟪gHat t, y t - u' t⟫_ℝ ≤
      ‖u' a - y' a‖ ^ 2 / (2 * η) + η * ∑ t ∈ Finset.Ico a b, ‖gHat t - m t‖ ^ 2 +
        (D / η) * ∑ t ∈ Finset.Ico (a + 1) b, ‖u' t - u' (t - 1)‖ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    rw [show Finset.Ico (a + 1) a = ∅ by exact Finset.Ico_eq_empty_of_le (Nat.le_succ a),
      Finset.sum_empty, mul_zero, add_zero]
    positivity
  have hstep : ∀ t ∈ Finset.Ico a b, ⟪gHat t, y t - u' t⟫_ℝ ≤
      (‖u' t - y' t‖ ^ 2 - ‖u' t - y' (t + 1)‖ ^ 2) / (2 * η) +
        η * ‖gHat t - m t‖ ^ 2 := fun t ht ↦ by
    have ht_ogd := optimistic_ogd_step_tight hCne hCcl hCcv hη (hu' t ht)
      (y' := y' t) (m := m t) (gHat := gHat t)
    dsimp only at ht_ogd
    rw [← hy t ht, ← hy' t ht] at ht_ogd
    have hnn : 0 ≤ (‖y t - y' t‖ ^ 2 + ‖y' (t + 1) - y t‖ ^ 2) / (2 * η) := by positivity
    linarith
  have hsum : ∑ t ∈ Finset.Ico a b, ⟪gHat t, y t - u' t⟫_ℝ ≤
      (∑ t ∈ Finset.Ico a b, (‖u' t - y' t‖ ^ 2 - ‖u' t - y' (t + 1)‖ ^ 2)) / (2 * η) +
        η * ∑ t ∈ Finset.Ico a b, ‖gHat t - m t‖ ^ 2 := by
    calc ∑ t ∈ Finset.Ico a b, ⟪gHat t, y t - u' t⟫_ℝ
        ≤ ∑ t ∈ Finset.Ico a b,
            ((‖u' t - y' t‖ ^ 2 - ‖u' t - y' (t + 1)‖ ^ 2) / (2 * η) +
              η * ‖gHat t - m t‖ ^ 2) := Finset.sum_le_sum hstep
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have hpot_sum : ∑ t ∈ Finset.Ico (a + 1) b,
      (‖u' t - y' t‖ ^ 2 - ‖u' (t - 1) - y' t‖ ^ 2) ≤
      2 * D * ∑ t ∈ Finset.Ico (a + 1) b, ‖u' t - u' (t - 1)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    have hta : a < t := Nat.lt_of_succ_le ht.1
    have htm1_mem : t - 1 ∈ Finset.Ico a b :=
      Finset.mem_Ico.2 ⟨Nat.le_sub_of_add_le ht.1, (Nat.sub_lt hta.bot_lt zero_lt_one).trans ht.2⟩
    have ht_mem : t ∈ Finset.Ico a b := Finset.mem_Ico.2 ⟨hta.le, ht.2⟩
    have hy't_mem : y' t ∈ C := by
      have hsucc : t - 1 + 1 = t := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 a) ht.1)
      rw [← hsucc, hy' (t - 1) htm1_mem]
      exact Optimization.metricProj_mem hCne hCcl hCcv _
    exact norm_sq_sub_norm_sq_le_diam hCdiam (hu' t ht_mem) (hu' (t - 1) htm1_mem) hy't_mem
  have hpot : ∑ t ∈ Finset.Ico a b, (‖u' t - y' t‖ ^ 2 - ‖u' t - y' (t + 1)‖ ^ 2) ≤
      ‖u' a - y' a‖ ^ 2 + 2 * D * ∑ t ∈ Finset.Ico (a + 1) b, ‖u' t - u' (t - 1)‖ := by
    rw [sum_Ico_dynamic_potential_eq y' u' hlt]
    have hnn : 0 ≤ ‖u' (b - 1) - y' b‖ ^ 2 := sq_nonneg _
    linarith
  have hdiv := div_le_div_of_nonneg_right hpot (by positivity : 0 ≤ 2 * η)
  have halg : (‖u' a - y' a‖ ^ 2 +
      2 * D * ∑ t ∈ Finset.Ico (a + 1) b, ‖u' t - u' (t - 1)‖) / (2 * η) =
      ‖u' a - y' a‖ ^ 2 / (2 * η) +
        (D / η) * ∑ t ∈ Finset.Ico (a + 1) b, ‖u' t - u' (t - 1)‖ := by
    field_simp [hη.ne']
  linarith

/-- **Lemma `lem:dynamic_optimistic_ineq`** (general Hilbert space form): dynamic optimistic
projected-gradient bound over `Finset.range T`. -/
lemma dynamic_optimistic_ineq_hilbert {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcv : Convex ℝ C) {D : ℝ} (hCdiam : ∀ u ∈ C, ∀ v ∈ C, ‖u - v‖ ≤ D)
    (y' y m gHat u' : ℕ → E) {η : ℝ} (hη : 0 < η)
    (hy : ∀ t, y t = Optimization.metricProj C (y' t - η • m t))
    (hy' : ∀ t, y' (t + 1) = Optimization.metricProj C (y' t - η • gHat t))
    (hy'0 : y' 0 ∈ C) {T : ℕ} (hu' : ∀ t < T, u' t ∈ C) :
    ∑ t ∈ Finset.range T, ⟪gHat t, y t - u' t⟫_ℝ ≤
      (D ^ 2 + 2 * D * ∑ t ∈ Finset.range (T - 1), ‖u' (t + 1) - u' t‖) / (2 * η) +
        η * ∑ t ∈ Finset.range T, ‖gHat t - m t‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · obtain ⟨u0, hu0⟩ := hCne
    have hD : 0 ≤ D := by simpa using hCdiam u0 hu0 u0 hu0
    simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_sub, mul_zero, add_zero]
    positivity
  have hico := epoch_dynamic_optimistic_ico hCne hCcl hCcv hCdiam y' y m gHat u' hη
    (Nat.zero_le T) (fun t ht ↦ hu' t (Finset.mem_Ico.1 ht).2)
    (fun t _ ↦ hy t) (fun t _ ↦ hy' t)
  rw [Nat.Ico_zero_eq_range] at hico
  have hdiam0 : ‖u' 0 - y' 0‖ ^ 2 / (2 * η) ≤ D ^ 2 / (2 * η) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hCdiam (u' 0) (hu' 0 hTpos) (y' 0) hy'0) 2)
      (by positivity)
  have hshift : ∑ t ∈ Finset.Ico 1 T, ‖u' t - u' (t - 1)‖ =
      ∑ t ∈ Finset.range (T - 1), ‖u' (t + 1) - u' t‖ := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Nat.add_comm 1 t, Nat.add_sub_cancel]
  rw [hshift] at hico
  have halg : D ^ 2 / (2 * η) + (D / η) * ∑ t ∈ Finset.range (T - 1), ‖u' (t + 1) - u' t‖ =
      (D ^ 2 + 2 * D * ∑ t ∈ Finset.range (T - 1), ‖u' (t + 1) - u' t‖) / (2 * η) := by
    field_simp [hη.ne']
  linarith

/-- **Lemma `lem:dynamic_optimistic_ineq`** (Euclidean specialization using `pathLength`). -/
lemma dynamic_optimistic_ineq {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcv : Convex ℝ C) {D : ℝ}
    (hCdiam : ∀ u ∈ C, ∀ v ∈ C, ‖u - v‖ ≤ D)
    (y' y m gHat u' : ℕ → EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η)
    (hy : ∀ t, y t = Optimization.metricProj C (y' t - η • m t))
    (hy' : ∀ t, y' (t + 1) = Optimization.metricProj C (y' t - η • gHat t))
    (hy'0 : y' 0 ∈ C) {T : ℕ} (hu' : ∀ t < T, u' t ∈ C) :
    ∑ t ∈ Finset.range T, ⟪gHat t, y t - u' t⟫_ℝ ≤
      (D ^ 2 + 2 * D * pathLength u' T) / (2 * η) +
        η * ∑ t ∈ Finset.range T, ‖gHat t - m t‖ ^ 2 :=
  dynamic_optimistic_ineq_hilbert hCne hCcl hCcv hCdiam y' y m gHat u' hη hy hy' hy'0 hu'

end DynamicOptimistic

/-! ### Path-Length Contraction and Shrinking Reduction -/

section ShrinkingReduction

/-- Shrinking a comparator sequence by `1 - α` (`0 ≤ α ≤ 1`) does not increase path length. -/
lemma pathLength_smul_le {d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    pathLength (fun t ↦ (1 - α) • u t) T ≤ pathLength u T := by
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hα1)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- Dynamic regret reduction to the center sequence over an arbitrary round finset `J`. -/
lemma finsetDynamicRegret_le_shrunk {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss dom.X L β)
    {x y u : ℕ → EuclideanSpace ℝ (Fin d)} {J : Finset ℕ} {α δ : ℝ}
    (hL : 0 ≤ L) (hu : ∀ t ∈ J, u t ∈ dom.X) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : ∀ t ∈ J, x t ∈ dom.X) (hy : ∀ t ∈ J, y t ∈ dom.X)
    (hxy : ∀ t ∈ J, ‖x t - y t‖ ≤ δ) :
    finsetDynamicRegret (fun t ↦ (f t).fn) x u J ≤
      ∑ t ∈ J, ((f t).fn (y t) - (f t).fn ((1 - α) • u t)) +
        (L * δ + L * α * dom.D) * J.card := by
  have hstep : ∀ t ∈ J, (f t).fn (x t) - (f t).fn (u t) ≤
      ((f t).fn (y t) - (f t).fn ((1 - α) • u t)) + (L * δ + L * α * dom.D) := fun t ht ↦ by
    have hu'_X : (1 - α) • u t ∈ dom.X :=
      dom.shrunkSet_subset_X hα0 hα1 (dom.smul_mem_shrunkSet (hu t ht))
    have hA := ((f t).sub_le_of_mem hL (hx t ht) (hy t ht)).trans
      (mul_le_mul_of_nonneg_left (hxy t ht) hL)
    have h2 := dom.norm_shrunk_sub_le (α := α) (hu t ht)
    rw [abs_of_nonneg hα0] at h2
    have hB : (f t).fn ((1 - α) • u t) - (f t).fn (u t) ≤ L * α * dom.D :=
      ((f t).sub_le_of_mem hL hu'_X (hu t ht)).trans
        ((mul_le_mul_of_nonneg_left h2 hL).trans_eq (by ring))
    linarith
  calc finsetDynamicRegret (fun t ↦ (f t).fn) x u J
      ≤ ∑ t ∈ J, (((f t).fn (y t) - (f t).fn ((1 - α) • u t)) + (L * δ + L * α * dom.D)) :=
        Finset.sum_le_sum hstep
    _ = ∑ t ∈ J, ((f t).fn (y t) - (f t).fn ((1 - α) • u t)) +
          (L * δ + L * α * dom.D) * J.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (J.card : ℝ)]

/-- Dynamic regret reduction to the center sequence over `Finset.range T` with `α = δ / dom.r`.
-/
lemma dynamicRegret_le_shrunk {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss dom.X L β)
    {x y v u : ℕ → EuclideanSpace ℝ (Fin d)} {δ : ℝ} (T : ℕ) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Finset.range T, u t ∈ dom.X) (hδ0 : 0 ≤ δ) (hδr : δ ≤ dom.r)
    (hy : ∀ t ∈ Finset.range T, y t ∈ dom.shrunkSet (δ / dom.r))
    (hv : ∀ t ∈ Finset.range T, ‖v t‖ ≤ 1)
    (hx : ∀ t ∈ Finset.range T, x t = y t + δ • v t) :
    dynamicRegret (fun t ↦ (f t).fn) x u T ≤
      ∑ t ∈ Finset.range T, ((f t).fn (y t) - (f t).fn ((1 - δ / dom.r) • u t)) +
        (L + L * dom.D / dom.r) * δ * T := by
  have hα0 : 0 ≤ δ / dom.r := div_nonneg hδ0 dom.r_pos.le
  have hα1 : δ / dom.r ≤ 1 := (div_le_one dom.r_pos).2 hδr
  have hfin := finsetDynamicRegret_le_shrunk dom f (x := x) (y := y) (u := u) hL hu hα0 hα1
    (fun t ht ↦ by rw [hx t ht]; exact dom.add_perturbation_mem_X hδ0 hδr (hy t ht) (hv t ht))
    (fun t ht ↦ dom.shrunkSet_subset_X hα0 hα1 (hy t ht))
    (fun t ht ↦ by
      rw [hx t ht, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0]
      exact mul_le_of_le_one_right hδ0 (hv t ht))
  rw [show (L * δ + L * (δ / dom.r) * dom.D) * (Finset.range T).card =
    (L + L * dom.D / dom.r) * δ * T by rw [Finset.card_range]; ring] at hfin
  exact hfin

end ShrinkingReduction

/-! ### Expected Dynamic Regret for `TP-VR-Opt` (`thm:dynamic_regret`) -/

section DynamicRegret

private lemma integral_grad_sub_tpvrGrad_inner_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β) {t : ℕ}
    {mPred : Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : Measurable[F t] mPred)
    (hm_bdd : ∀ ω, ‖mPred ω‖ ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    {y : Ω → EuclideanSpace ℝ (Fin d)} (hy_meas : Measurable[F t] y)
    (hy_mem : ∀ ω, y ω ∈ dom.shrunkSet (δ / dom.r))
    {u' : EuclideanSpace ℝ (Fin d)} (hu' : u' ∈ dom.X) :
    let gHat : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ tpvrGradEst d f.fn (y ω) (mPred ω) (v t ω : EuclideanSpace ℝ (Fin d)) δ
    ∫ ω, ⟪f.grad (y ω) - gHat ω, y ω - u'⟫_ℝ ∂P ≤ dom.D * d * β * δ / 2 := by
  intro gHat
  have hL : 0 ≤ L := f.nonneg_L_of_nonempty dom.nonempty
  have hα0 : 0 ≤ δ / dom.r := div_nonneg hδ0.le dom.r_pos.le
  have hα1 : δ / dom.r ≤ 1 := (div_le_one dom.r_pos).2 hδr
  have hy_X : ∀ ω, y ω ∈ dom.X := fun ω ↦ dom.shrunkSet_subset_X hα0 hα1 (hy_mem ω)
  have hv_meas : Measurable[mΩ] (v t) := (hv_adapt t).mono (F.le (t + 1)) le_rfl
  have hy0 : Measurable[mΩ] y := hy_meas.mono (F.le t) le_rfl
  have hm0 : Measurable[mΩ] mPred := hm_adapt.mono (F.le t) le_rfl
  have hgHat_meas : Measurable[mΩ] gHat :=
    measurable_tpvrGradEst_of f.fn f.measurable_fn hy0 hm0 hv_meas δ
  have hgHat_bdd : ∀ ω, ‖gHat ω - mPred ω‖ ≤ 2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ :=
    fun ω ↦ norm_tpvrGradEst_sub_pred_le dom f hβ hδ0 hδr (hy_mem ω) (hm_bdd ω) (v t ω)
  have hm_int : Integrable mPred P :=
    Integrable.of_bound hm0.aestronglyMeasurable L (Eventually.of_forall hm_bdd)
  have hgrad_int : Integrable (fun ω ↦ f.grad (y ω)) P :=
    Integrable.of_bound (f.measurable_grad.comp hy0).aestronglyMeasurable L
      (Eventually.of_forall fun ω ↦ f.grad_norm_le _ (hy_X ω))
  have hgHat_int : Integrable gHat P :=
    Integrable.mono' (hm_int.norm.add (integrable_const
      (2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ))) hgHat_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]
        have htri := norm_add_le (mPred ω) (gHat ω - mPred ω)
        rw [add_sub_cancel] at htri
        exact htri.trans (add_le_add le_rfl (hgHat_bdd ω)))
  have hbias_int : Integrable (fun ω ↦ ⟪f.grad (y ω) - gHat ω, y ω - u'⟫_ℝ) P :=
    Integrable.of_bound (measurable_inner_of
      ((f.measurable_grad.comp hy0).sub hgHat_meas) (hy0.sub_const u')).aestronglyMeasurable
      ((2 * L + 2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ) * dom.D)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have h2 : ‖f.grad (y ω) - gHat ω‖ ≤
            2 * L + 2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ := by
          rw [show f.grad (y ω) - gHat ω = (f.grad (y ω) - mPred ω) - (gHat ω - mPred ω) by abel]
          linarith [norm_sub_le (f.grad (y ω) - mPred ω) (gHat ω - mPred ω),
            norm_sub_le (f.grad (y ω)) (mPred ω), f.grad_norm_le _ (hy_X ω),
            hm_bdd ω, hgHat_bdd ω]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul h2 (dom.norm_sub_le_D (hy_X ω) hu') (norm_nonneg _) (by positivity)))
  have hpull : P[fun ω ↦ ⟪f.grad (y ω) - gHat ω, y ω - u'⟫_ℝ | F t] =ᵐ[P]
      fun ω ↦ ⟪P[fun ω ↦ f.grad (y ω) - gHat ω | F t] ω, y ω - u'⟫_ℝ := by
    have hinner : ∀ a b : EuclideanSpace ℝ (Fin d), ((innerSL ℝ) a) b = ⟪a, b⟫_ℝ :=
      fun a b ↦ by simp
    have hraw := condExp_bilin_of_aestronglyMeasurable_right (μ := P) (m := F t)
      (innerSL ℝ) (hy_meas.sub_const u').aestronglyMeasurable
      (hbias_int.congr (Eventually.of_forall fun ω ↦ (hinner _ _).symm))
      (hgrad_int.sub hgHat_int)
    simpa only [hinner, Pi.sub_apply] using hraw
  have hsub_ce : P[fun ω ↦ f.grad (y ω) - gHat ω | F t] =ᵐ[P]
      fun ω ↦ P[fun ω ↦ f.grad (y ω) | F t] ω - P[gHat | F t] ω :=
    condExp_sub hgrad_int hgHat_int (F t)
  have hgrad_ce : P[fun ω ↦ f.grad (y ω) | F t] = fun ω ↦ f.grad (y ω) :=
    condExp_of_stronglyMeasurable (F.le t)
      (f.measurable_grad.comp hy_meas).stronglyMeasurable hgrad_int
  have htp_ce : P[gHat | F t] =ᵐ[P] fun ω ↦ f.grad (y ω) +
      P[fun ω ↦ smoothnessBias d f.fn f.grad (y ω)
        (v t ω : EuclideanSpace ℝ (Fin d)) δ | F t] ω :=
    condExp_tpvrGradEst_eq (F.le t) hv_meas (hv_law t) (hv_indep t)
      dom f hβ hδ0 hδr hy_meas hy_mem hm_adapt hm_int
  have hbnorm := norm_condExp_smoothnessBias_le (P := P) (m := F t)
    dom f hβ hδ0 hδr hy_mem (v t)
  have hae : P[fun ω ↦ ⟪f.grad (y ω) - gHat ω, y ω - u'⟫_ℝ | F t] ≤ᵐ[P]
      fun _ ↦ dom.D * d * β * δ / 2 := by
    filter_upwards [hpull, hsub_ce, htp_ce, hbnorm] with ω h1 h2 h3 h4
    rw [h1, h2, hgrad_ce, h3, sub_add_cancel_left]
    have hcs := real_inner_le_norm (-P[fun ω ↦ smoothnessBias d f.fn f.grad (y ω)
      (v t ω : EuclideanSpace ℝ (Fin d)) δ | F t] ω) (y ω - u')
    rw [norm_neg] at hcs
    have hmul := mul_le_mul h4 (dom.norm_sub_le_D (hy_X ω) hu') (norm_nonneg _) (by positivity)
    linarith
  rw [← integral_condExp (F.le t)]
  have hint_ae := integral_mono_ae integrable_condExp (integrable_const _) hae
  rwa [integral_const, smul_eq_mul, probReal_univ, one_mul] at hint_ae

/-- **Theorem `thm:dynamic_regret`** (part 1): general `(η, δ)` expected dynamic regret bound for
`TP-VR-Opt` against any comparator sequence `u : ℕ → EuclideanSpace ℝ (Fin d)` in `dom.X`. -/
theorem exp_dynamicRegret_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) {y0 : EuclideanSpace ℝ (Fin d)} {η δ : ℝ}
    (hy0 : y0 ∈ dom.shrunkSet (δ / dom.r)) (hη : 0 < η) (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    {u : ℕ → EuclideanSpace ℝ (Fin d)} (T : ℕ) (hu : ∀ t < T, u t ∈ dom.X) :
    let x := tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ
    let path := pathLength u T
    let S := expectedPredError P (fun t ↦ (f t).grad) x m T
    ∫ ω, dynamicRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T ∂P ≤
      (dom.D ^ 2 + 2 * dom.D * path) / (2 * η) +
        η * (4 * (d : ℝ) * S + ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T) +
        dom.D * d * β * δ * T / 2 + (L + L * dom.D / dom.r) * δ * T := by
  intro x path S
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hβ : 0 ≤ β := (f 0).nonneg_beta_of_domain dom
  have hα0 : 0 ≤ δ / dom.r := div_nonneg hδ0.le dom.r_pos.le
  have hα1 : δ / dom.r ≤ 1 := (div_le_one dom.r_pos).2 hδr
  let y := tpvrCenter dom (fun t ↦ (f t).fn) m v y0 η δ
  let y' := tpvrAux dom (fun t ↦ (f t).fn) m v y0 η δ
  let gHat := tpvrGrad dom (fun t ↦ (f t).fn) m v y0 η δ
  let u' : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - δ / dom.r) • u t
  have hu'_shr : ∀ t < T, u' t ∈ dom.shrunkSet (δ / dom.r) :=
    fun t ht ↦ dom.smul_mem_shrunkSet (hu t ht)
  have hu'_X : ∀ t < T, u' t ∈ dom.X :=
    fun t ht ↦ dom.shrunkSet_subset_X hα0 hα1 (hu'_shr t ht)
  have hshr_diam : ∀ a ∈ dom.shrunkSet (δ / dom.r), ∀ b ∈ dom.shrunkSet (δ / dom.r),
      ‖a - b‖ ≤ dom.D := fun a ha b hb ↦
    dom.norm_sub_le_D (dom.shrunkSet_subset_X hα0 hα1 ha) (dom.shrunkSet_subset_X hα0 hα1 hb)
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  have hv_meas : ∀ t, Measurable[mΩ] (v t) := fun t ↦ (hv_adapt t).mono (F.le (t + 1)) le_rfl
  have hy_meas : ∀ t, Measurable[F t] (y t) :=
    measurable_tpvrCenter F dom hf_meas hm_adapt hv_adapt y0 η δ
  have hy_mem : ∀ t ω, y t ω ∈ dom.shrunkSet (δ / dom.r) :=
    tpvrCenter_mem_shrunkSet dom (fun t ↦ (f t).fn) m v y0 η δ
  have hy_X : ∀ t ω, y t ω ∈ dom.X := fun t ω ↦ dom.shrunkSet_subset_X hα0 hα1 (hy_mem t ω)
  have hx_mem : ∀ t ω, x t ω ∈ dom.X :=
    tpvrPlay_mem_X dom (fun t ↦ (f t).fn) m v y0 η hδ0.le hδr
  have hm_sq : ∀ t, Integrable (fun ω ↦ ‖m t ω‖ ^ 2) P := fun t ↦
    Integrable.of_bound
      (((hm_adapt t).mono (F.le t) le_rfl).norm.pow_const 2).aestronglyMeasurable (L ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hm_bdd t ω) 2)
  have hreg_int : Integrable (fun ω ↦ dynamicRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T) P :=
    Integrable.of_bound ((Finset.measurable_sum (Finset.range T) fun t _ ↦
      ((f t).measurable_fn.comp ((measurable_tpvrPlay F dom hf_meas hm_adapt hv_adapt y0 η δ
        t).mono (F.le (t + 1)) le_rfl)).sub_const ((f t).fn (u t))).aestronglyMeasurable)
      ((T : ℝ) * (L * dom.D)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        calc |dynamicRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T|
            ≤ ∑ t ∈ Finset.range T, |(f t).fn (x t ω) - (f t).fn (u t)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range T, (L * dom.D) := Finset.sum_le_sum fun t ht ↦
              ((f t).abs_sub_le_of_mem hL (hx_mem t ω)
                (hu t (Finset.mem_range.1 ht))).trans
                (mul_le_mul_of_nonneg_left
                  (dom.norm_sub_le_D (hx_mem t ω) (hu t (Finset.mem_range.1 ht))) hL)
          _ = (T : ℝ) * (L * dom.D) := by simp)
  have hgHat_bdd : ∀ t ω, ‖gHat t ω - m t ω‖ ≤ 2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ :=
    fun t ω ↦ norm_tpvrGradEst_sub_pred_le dom (f t) hβ hδ0 hδr (hy_mem t ω) (hm_bdd t ω) (v t ω)
  have hgHat_meas : ∀ t, Measurable[mΩ] (gHat t) := fun t ↦
    measurable_tpvrGradEst_of (f t).fn (hf_meas t) ((hy_meas t).mono (F.le t) le_rfl)
      ((hm_adapt t).mono (F.le t) le_rfl) (hv_meas t) δ
  have hsq_int : ∀ t, Integrable (fun ω ↦ ‖gHat t ω - m t ω‖ ^ 2) P := fun t ↦
    Integrable.of_bound
      (((hgHat_meas t).sub ((hm_adapt t).mono (F.le t) le_rfl)).norm.pow_const
        2).aestronglyMeasurable ((2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ) ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgHat_bdd t ω) 2)
  have hbias_int : ∀ t ∈ Finset.range T,
      Integrable (fun ω ↦ ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u' t⟫_ℝ) P := fun t ht ↦
    Integrable.of_bound (measurable_inner_of
      (((f t).measurable_grad.comp ((hy_meas t).mono (F.le t) le_rfl)).sub (hgHat_meas t))
      (((hy_meas t).mono (F.le t) le_rfl).sub_const (u' t))).aestronglyMeasurable
      ((2 * L + 2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ) * dom.D)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have h2 : ‖(f t).grad (y t ω) - gHat t ω‖ ≤
            2 * L + 2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ := by
          rw [show (f t).grad (y t ω) - gHat t ω =
            ((f t).grad (y t ω) - m t ω) - (gHat t ω - m t ω) by abel]
          linarith [norm_sub_le ((f t).grad (y t ω) - m t ω) (gHat t ω - m t ω),
            norm_sub_le ((f t).grad (y t ω)) (m t ω), (f t).grad_norm_le _ (hy_X t ω),
            hm_bdd t ω, hgHat_bdd t ω]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul h2 (dom.norm_sub_le_D (hy_X t ω) (hu'_X t (Finset.mem_range.1 ht)))
            (norm_nonneg _) (by positivity)))
  have hpw : ∀ ω, dynamicRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T ≤
      (dom.D ^ 2 + 2 * dom.D * path) / (2 * η) +
        η * ∑ t ∈ Finset.range T, ‖gHat t ω - m t ω‖ ^ 2 +
        ∑ t ∈ Finset.range T, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u' t⟫_ℝ +
        (L + L * dom.D / dom.r) * δ * T := fun ω ↦ by
    have hdec := dynamicRegret_le_shrunk dom f (x := fun t ↦ x t ω) (y := fun t ↦ y t ω)
      (v := fun t ↦ (v t ω : EuclideanSpace ℝ (Fin d))) T hL
      (fun t ht ↦ hu t (Finset.mem_range.1 ht)) hδ0.le hδr (fun t _ ↦ hy_mem t ω)
      (fun t _ ↦ (norm_eq_of_mem_sphere (v t ω)).le) (fun t _ ↦ rfl)
    have hconv : ∑ t ∈ Finset.range T, ((f t).fn (y t ω) - (f t).fn (u' t)) ≤
        ∑ t ∈ Finset.range T, ⟪gHat t ω, y t ω - u' t⟫_ℝ +
          ∑ t ∈ Finset.range T, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u' t⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hc := (f t).sub_le_inner_grad (hy_X t ω) (hu'_X t (Finset.mem_range.1 ht))
      rw [show (f t).grad (y t ω) = gHat t ω + ((f t).grad (y t ω) - gHat t ω) by abel,
        inner_add_left] at hc
      linarith
    have hogd := dynamic_optimistic_ineq (dom.shrunkSet_nonempty (δ / dom.r))
      (dom.shrunkSet_isClosed (δ / dom.r)) (dom.shrunkSet_convex (δ / dom.r)) hshr_diam
      (fun t ↦ y' t ω) (fun t ↦ y t ω) (fun t ↦ m t ω) (fun t ↦ gHat t ω) u'
      hη (fun _ ↦ rfl) (fun _ ↦ rfl) hy0 hu'_shr
    have hpath : (dom.D ^ 2 + 2 * dom.D * pathLength u' T) / (2 * η) ≤
        (dom.D ^ 2 + 2 * dom.D * path) / (2 * η) :=
      div_le_div_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pathLength_smul_le hα0 hα1 u T)
          (mul_nonneg zero_le_two dom.D_nonneg))) (by positivity)
    linarith
  let f1 : Ω → ℝ := fun _ ↦ (dom.D ^ 2 + 2 * dom.D * path) / (2 * η)
  let f2 : Ω → ℝ := fun ω ↦ η * ∑ t ∈ Finset.range T, ‖gHat t ω - m t ω‖ ^ 2
  let f3 : Ω → ℝ :=
    fun ω ↦ ∑ t ∈ Finset.range T, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u' t⟫_ℝ
  let f4 : Ω → ℝ := fun _ ↦ (L + L * dom.D / dom.r) * δ * T
  have hi1 : Integrable f1 P := integrable_const _
  have hi2 : Integrable f2 P :=
    (integrable_finsetSum (Finset.range T) fun t _ ↦ hsq_int t).const_mul η
  have hi3 : Integrable f3 P := integrable_finsetSum (Finset.range T) hbias_int
  have hi4 : Integrable f4 P := integrable_const _
  have hi12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := hi1.add hi2
  have hi123 : Integrable (fun ω ↦ (f1 ω + f2 ω) + f3 ω) P := hi12.add hi3
  have hi1234 : Integrable (fun ω ↦ ((f1 ω + f2 ω) + f3 ω) + f4 ω) P := hi123.add hi4
  have hint := integral_mono hreg_int hi1234 hpw
  rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2] at hint
  dsimp only [f1, f2, f3, f4] at hint
  rw [integral_const, integral_const] at hint
  simp only [smul_eq_mul, probReal_univ, one_mul] at hint
  rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hsq_int t,
    integral_finsetSum _ hbias_int] at hint
  have hsm := sum_integral_tpvrGradEst_sub_sq_le F hv_meas hv_law hv_indep dom f hβ hδ0 hδr
    y m hy_meas hy_mem hm_adapt hm_sq T
  have hbias_sum : ∑ t ∈ Finset.range T,
      ∫ ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u' t⟫_ℝ ∂P ≤
      dom.D * d * β * δ * T / 2 := by
    have hterm : ∀ t ∈ Finset.range T,
        ∫ ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u' t⟫_ℝ ∂P ≤
          dom.D * d * β * δ / 2 := fun t ht ↦
      integral_grad_sub_tpvrGrad_inner_le F hv_adapt hv_law hv_indep dom (f t) hβ
        (hm_adapt t) (hm_bdd t) hδ0 hδr (hy_meas t) (hy_mem t)
        (hu'_X t (Finset.mem_range.1 ht))
    calc ∑ t ∈ Finset.range T, ∫ ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u' t⟫_ℝ ∂P
        ≤ ∑ _ ∈ Finset.range T, (dom.D * d * β * δ / 2) := Finset.sum_le_sum hterm
      _ = dom.D * d * β * δ * T / 2 := by simp [nsmul_eq_mul]; ring
  have hη_sm : η * ∑ t ∈ Finset.range T, ∫ ω, ‖gHat t ω - m t ω‖ ^ 2 ∂P ≤
      η * (4 * (d : ℝ) * S + ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T) :=
    mul_le_mul_of_nonneg_left hsm hη.le
  linarith

/-- **Theorem `thm:dynamic_regret`** (part 2, exact four-term oracle-tuned bound). -/
theorem dynamic_regret_exact {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) {T : ℕ} (hT : 0 < T)
    {u : ℕ → EuclideanSpace ℝ (Fin d)} (hu : ∀ t < T, u t ∈ dom.X)
    {η δ : ℝ} {y0 : EuclideanSpace ℝ (Fin d)} (hy0 : y0 ∈ dom.shrunkSet (δ / dom.r))
    (hη_eq : η = Real.sqrt ((dom.D ^ 2 + 2 * dom.D * pathLength u T) / (8 * (d : ℝ) *
      (expectedPredError P (fun t ↦ (f t).grad)
        (tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ) m T + 1))))
    (hδ_eq : δ = min (Real.sqrt (expectedPredError P (fun t ↦ (f t).grad)
        (tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ) m T + 1) / ((d : ℝ) * β * T))
      (min (1 / (β * Real.sqrt T)) (dom.r / 2))) :
    let x := tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ
    let path := pathLength u T
    let S := expectedPredError P (fun t ↦ (f t).grad) x m T
    ∫ ω, dynamicRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T ∂P ≤
      Real.sqrt (2 * d * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path)) +
        Real.sqrt (2 * d * S * (dom.D ^ 2 + 2 * dom.D * path)) +
        (Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) / Real.sqrt (8 * d)) *
          (1 / 2 + 4 / (d : ℝ)) * (Real.sqrt (S + 1) / T) +
        (dom.D / 2 + (L * (1 + dom.D / dom.r)) / (d * β)) * Real.sqrt (S + 1) := by
  intro x path S
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hS0 : 0 ≤ S := expectedPredError_nonneg P _ _ _ T
  have hS1 : 0 < S + 1 := by linarith
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hP0 : 0 ≤ path := pathLength_nonneg u T
  have hA0 : 0 < dom.D ^ 2 + 2 * dom.D * path := by positivity [dom.D_pos]
  have hS_def : expectedPredError P (fun t ↦ (f t).grad) x m T = S := rfl
  rw [hS_def] at hη_eq hδ_eq
  have hη : 0 < η := by
    rw [hη_eq]
    exact Real.sqrt_pos.2 (div_pos hA0 (mul_pos (mul_pos (by norm_num) hd0) hS1))
  have hδ0 : 0 < δ := by
    rw [hδ_eq]
    exact lt_min (div_pos (Real.sqrt_pos.2 hS1) (mul_pos (mul_pos hd0 hβ) hT0))
      (lt_min (div_pos one_pos (mul_pos hβ (Real.sqrt_pos.2 hT0))) (by linarith [dom.r_pos]))
  have hδ_le1 : δ ≤ Real.sqrt (S + 1) / ((d : ℝ) * β * T) := hδ_eq ▸ min_le_left _ _
  have hδr : δ ≤ dom.r :=
    (hδ_eq ▸ (min_le_right _ _).trans (min_le_right _ _)).trans (by linarith [dom.r_pos])
  have hexp := exp_dynamicRegret_le F hv_adapt hv_law hv_indep dom f hm_adapt hm_bdd hy0 hη hδ0
    hδr T hu
  have hη_split : η = Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) /
      Real.sqrt (8 * (d : ℝ) * (S + 1)) := by
    rw [hη_eq, Real.sqrt_div hA0.le]
  have hA1 : (dom.D ^ 2 + 2 * dom.D * path) / (2 * η) =
      Real.sqrt (2 * d * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path)) := by
    rw [hη_split, show 8 * (d : ℝ) * (S + 1) = 2 ^ 2 * (2 * (d : ℝ) * (S + 1)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two,
      Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) hd0.le) hS1.le)]
    have hsA : Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) ≠ 0 := (Real.sqrt_pos.2 hA0).ne'
    have hs2 : Real.sqrt (2 * (d : ℝ) * (S + 1)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hnum : (dom.D ^ 2 + 2 * dom.D * path) /
        (2 * (Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) /
          (2 * Real.sqrt (2 * (d : ℝ) * (S + 1))))) =
        ((dom.D ^ 2 + 2 * dom.D * path) / Real.sqrt (dom.D ^ 2 + 2 * dom.D * path)) *
          Real.sqrt (2 * (d : ℝ) * (S + 1)) := by field_simp [hsA, hs2]
    have hdiv : (dom.D ^ 2 + 2 * dom.D * path) / Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) =
        Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) := by
      rw [div_eq_iff hsA, Real.mul_self_sqrt hA0.le]
    rw [hnum, hdiv]; ring
  have hA2 : 4 * (d : ℝ) * η * S ≤
      Real.sqrt (2 * d * S * (dom.D ^ 2 + 2 * dom.D * path)) := by
    rw [hη_split, Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) hd0.le) hS0)]
    have hfrac : (4 * (d : ℝ) * S) / Real.sqrt (8 * (d : ℝ) * (S + 1)) ≤
        Real.sqrt (2 * (d : ℝ) * S) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hd0.le) hS1.le),
        show (4 * (d : ℝ) * S) ^ 2 / (8 * (d : ℝ) * (S + 1)) = (2 * (d : ℝ) * S) * (S / (S + 1))
          by field_simp [hd0.ne']; ring]
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg two_pos.le hd0.le) hS0)
        ((div_le_one hS1).2 (by linarith))
    calc 4 * (d : ℝ) * (Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) /
            Real.sqrt (8 * (d : ℝ) * (S + 1))) * S
        = ((4 * (d : ℝ) * S) / Real.sqrt (8 * (d : ℝ) * (S + 1))) *
            Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (Real.sqrt_nonneg _)
  have hB : η * ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T ≤
      (Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) / Real.sqrt (8 * d)) *
        (1 / 2 + 4 / (d : ℝ)) * (Real.sqrt (S + 1) / T) := by
    have hδ2 : δ ^ 2 ≤ (S + 1) / ((d : ℝ) ^ 2 * β ^ 2 * T ^ 2) := by
      have hp := pow_le_pow_left₀ hδ0.le hδ_le1 2
      rwa [div_pow, Real.sq_sqrt hS1.le, mul_pow, mul_pow] at hp
    have h1 : η * ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T ≤
        η * (1 / 2 + 4 / (d : ℝ)) * ((S + 1) / T) := by
      have hcoef : 0 ≤ η * ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 := by positivity
      calc η * ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T
          ≤ η * ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 *
              ((S + 1) / ((d : ℝ) ^ 2 * β ^ 2 * T ^ 2)) * T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 hcoef) hT0.le
        _ = η * (1 / 2 + 4 / (d : ℝ)) * ((S + 1) / T) := by
            field_simp [hd0.ne', hβ.ne', hT0.ne']
    refine h1.trans_eq ?_
    rw [hη_split, Real.sqrt_mul (mul_nonneg (by norm_num) hd0.le)]
    have hs : Real.sqrt (S + 1) ≠ 0 := (Real.sqrt_pos.2 hS1).ne'
    field_simp [hs]
    rw [Real.sq_sqrt hS1.le]
  have hC : dom.D * d * β * δ * T / 2 + (L + L * dom.D / dom.r) * δ * T ≤
      (dom.D / 2 + (L * (1 + dom.D / dom.r)) / (d * β)) * Real.sqrt (S + 1) := by
    have hcoef : 0 ≤ (dom.D * d * β / 2 + (L + L * dom.D / dom.r)) * T :=
      mul_nonneg (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg dom.D_nonneg hd0.le) hβ.le)
        two_pos.le) (add_nonneg hL (div_nonneg (mul_nonneg hL dom.D_nonneg) dom.r_pos.le)))
        hT0.le
    calc dom.D * d * β * δ * T / 2 + (L + L * dom.D / dom.r) * δ * T
        = (dom.D * d * β / 2 + (L + L * dom.D / dom.r)) * T * δ := by ring
      _ ≤ (dom.D * d * β / 2 + (L + L * dom.D / dom.r)) * T *
            (Real.sqrt (S + 1) / ((d : ℝ) * β * T)) := mul_le_mul_of_nonneg_left hδ_le1 hcoef
      _ = (dom.D / 2 + (L * (1 + dom.D / dom.r)) / (d * β)) * Real.sqrt (S + 1) := by
          field_simp [hd0.ne', hβ.ne', hT0.ne']
  linarith [show η * (4 * (d : ℝ) * S + ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T) =
    4 * (d : ℝ) * η * S + η * ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T by ring]

/-- **Theorem `thm:dynamic_regret`** (part 2, explicit `O(√(d S_bar_T (D^2 + 2 D P_T)))`
bound). -/
theorem dynamic_regret_two_path {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) {T : ℕ} (hT : 0 < T)
    {u : ℕ → EuclideanSpace ℝ (Fin d)} (hu : ∀ t < T, u t ∈ dom.X)
    {η δ : ℝ} {y0 : EuclideanSpace ℝ (Fin d)} (hy0 : y0 ∈ dom.shrunkSet (δ / dom.r))
    (hη_eq : η = Real.sqrt ((dom.D ^ 2 + 2 * dom.D * pathLength u T) / (8 * (d : ℝ) *
      (expectedPredError P (fun t ↦ (f t).grad)
        (tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ) m T + 1))))
    (hδ_eq : δ = min (Real.sqrt (expectedPredError P (fun t ↦ (f t).grad)
        (tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ) m T + 1) / ((d : ℝ) * β * T))
      (min (1 / (β * Real.sqrt T)) (dom.r / 2))) :
    let x := tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ
    let path := pathLength u T
    let S := expectedPredError P (fun t ↦ (f t).grad) x m T
    ∫ ω, dynamicRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T ∂P ≤
      (2 * Real.sqrt 2 + 5 / 2 + 3 * L / (2 * dom.r * β)) *
        Real.sqrt (d * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path)) := by
  intro x path S
  have hS0 : 0 ≤ S := expectedPredError_nonneg P _ _ _ T
  have hS1 : 0 < S + 1 := by linarith
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hr0 := dom.r_pos
  have hD0 := dom.D_nonneg
  have hP0 : 0 ≤ path := pathLength_nonneg u T
  have hA0 : 0 ≤ dom.D ^ 2 + 2 * dom.D * path := by positivity
  have hex := dynamic_regret_exact F hv_adapt hv_law hv_indep dom f hβ hm_adapt hm_bdd hT hu hy0
    hη_eq hδ_eq
  have hD_le_sqrtA : dom.D ≤ Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [mul_nonneg (mul_nonneg zero_le_two hD0) hP0]
  have hsqrt_le : Real.sqrt (S + 1) ≤ Real.sqrt (d * (S + 1)) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left hS1.le hd1)
  have hsqrt_prod : Real.sqrt (d * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path)) =
      Real.sqrt (d * (S + 1)) * Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) :=
    Real.sqrt_mul (by positivity) _
  have hsqrt2 : Real.sqrt (2 * d * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path)) =
      Real.sqrt 2 * Real.sqrt (d * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path)) := by
    rw [show 2 * (d : ℝ) * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path) =
      2 * ((d : ℝ) * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path)) by ring,
      Real.sqrt_mul zero_le_two]
  have hA2 : Real.sqrt (2 * d * S * (dom.D ^ 2 + 2 * dom.D * path)) ≤
      Real.sqrt 2 * Real.sqrt (d * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path)) :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by nlinarith [hd1]) hA0)).trans hsqrt2.le
  have hB : (Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) / Real.sqrt (8 * d)) *
      (1 / 2 + 4 / (d : ℝ)) * (Real.sqrt (S + 1) / T) ≤
      2 * Real.sqrt (d * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path)) := by
    have hcoef1 : (1 / 2 + 4 / (d : ℝ)) ≤ 9 / 2 := by
      linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 4) hd1]
    have hcoef2 : (9 / 2 : ℝ) / Real.sqrt (8 * d) ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
      have hs8 : 9 / 2 ≤ 2 * Real.sqrt 8 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num), Real.sqrt_nonneg 8]
      exact hs8.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by norm_num) hd1)) zero_le_two)
    rw [hsqrt_prod]
    calc (Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) / Real.sqrt (8 * d)) *
          (1 / 2 + 4 / (d : ℝ)) * (Real.sqrt (S + 1) / T)
        = ((1 / 2 + 4 / (d : ℝ)) / Real.sqrt (8 * d)) *
            (Real.sqrt (S + 1) / T) * Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) := by ring
      _ ≤ 2 * Real.sqrt (d * (S + 1)) * Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul ((div_le_div_of_nonneg_right hcoef1 (Real.sqrt_nonneg _)).trans hcoef2)
              ((div_le_self (Real.sqrt_nonneg _) hT1).trans hsqrt_le) (by positivity)
              (by positivity)) (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (d * (S + 1)) * Real.sqrt (dom.D ^ 2 + 2 * dom.D * path)) := by ring
  have hC : (dom.D / 2 + (L * (1 + dom.D / dom.r)) / (d * β)) * Real.sqrt (S + 1) ≤
      (1 / 2 + 3 * L / (2 * dom.r * β)) *
        Real.sqrt (d * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path)) := by
    have hdom1 : 1 + dom.D / dom.r ≤ (3 / 2) * (dom.D / dom.r) := by
      have : (1 : ℝ) ≤ dom.D / (2 * dom.r) := (one_le_div (by positivity)).2 dom.two_mul_r_le_D
      linarith [show dom.D / (2 * dom.r) = (1 / 2) * (dom.D / dom.r) by ring]
    have hfrac : (L * (1 + dom.D / dom.r)) / (d * β) ≤ (3 * L / (2 * dom.r * β)) * dom.D :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdom1 hL) hβ
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 hβ.le)).trans_eq (by ring)
    have hcoef_le : dom.D / 2 + (L * (1 + dom.D / dom.r)) / (d * β) ≤
        (1 / 2 + 3 * L / (2 * dom.r * β)) * Real.sqrt (dom.D ^ 2 + 2 * dom.D * path) := by
      calc dom.D / 2 + (L * (1 + dom.D / dom.r)) / (d * β)
          ≤ (1 / 2 + 3 * L / (2 * dom.r * β)) * dom.D := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hD_le_sqrtA (by positivity)
    rw [hsqrt_prod]
    exact (mul_le_mul hcoef_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  linarith [hsqrt2]

/-- **Theorem `thm:dynamic_regret`** (part 2, explicit `O(√(d S_bar_T (D^2 + D P_T)))` bound). -/
theorem dynamic_regret {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) {T : ℕ} (hT : 0 < T)
    {u : ℕ → EuclideanSpace ℝ (Fin d)} (hu : ∀ t < T, u t ∈ dom.X)
    {η δ : ℝ} {y0 : EuclideanSpace ℝ (Fin d)} (hy0 : y0 ∈ dom.shrunkSet (δ / dom.r))
    (hη_eq : η = Real.sqrt ((dom.D ^ 2 + 2 * dom.D * pathLength u T) / (8 * (d : ℝ) *
      (expectedPredError P (fun t ↦ (f t).grad)
        (tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ) m T + 1))))
    (hδ_eq : δ = min (Real.sqrt (expectedPredError P (fun t ↦ (f t).grad)
        (tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ) m T + 1) / ((d : ℝ) * β * T))
      (min (1 / (β * Real.sqrt T)) (dom.r / 2))) :
    let x := tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ
    let path := pathLength u T
    let S := expectedPredError P (fun t ↦ (f t).grad) x m T
    ∫ ω, dynamicRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T ∂P ≤
      (4 + (5 / 2 + 3 * L / (2 * dom.r * β)) * Real.sqrt 2) *
        Real.sqrt (d * (S + 1) * (dom.D ^ 2 + dom.D * path)) := by
  intro x path S
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hS0 : 0 ≤ S := expectedPredError_nonneg P _ _ _ T
  have hr0 := dom.r_pos
  have hD0 := dom.D_nonneg
  have hP0 : 0 ≤ path := pathLength_nonneg u T
  have htwo := dynamic_regret_two_path F hv_adapt hv_law hv_indep dom f hβ hm_adapt hm_bdd hT hu
    hy0 hη_eq hδ_eq
  have hpath_le : Real.sqrt (d * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path)) ≤
      Real.sqrt 2 * Real.sqrt (d * (S + 1) * (dom.D ^ 2 + dom.D * path)) := by
    rw [← Real.sqrt_mul zero_le_two]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (by linarith : 0 ≤ S + 1)]
  have hcoef : 0 ≤ 2 * Real.sqrt 2 + 5 / 2 + 3 * L / (2 * dom.r * β) := by positivity
  have hid : (2 * Real.sqrt 2 + 5 / 2 + 3 * L / (2 * dom.r * β)) * Real.sqrt 2 =
      4 + (5 / 2 + 3 * L / (2 * dom.r * β)) * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt zero_le_two]
  calc ∫ ω, dynamicRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T ∂P
      ≤ (2 * Real.sqrt 2 + 5 / 2 + 3 * L / (2 * dom.r * β)) *
          Real.sqrt (d * (S + 1) * (dom.D ^ 2 + 2 * dom.D * path)) := htwo
    _ ≤ (2 * Real.sqrt 2 + 5 / 2 + 3 * L / (2 * dom.r * β)) *
          (Real.sqrt 2 * Real.sqrt (d * (S + 1) * (dom.D ^ 2 + dom.D * path))) :=
        mul_le_mul_of_nonneg_left hpath_le hcoef
    _ = _ := by rw [← mul_assoc, hid]

/-- Non-vacuity witness for `dynamic_regret` on `unitBallDomain 2` with `T = 2`,
`f_t(x) = ‖x‖^2 / 8` (`L = β = 1 / 4`, `δ = 1 / 2`, `S = 1 / 32`), and non-constant comparator
`u 0 = 0`, `u 1 = single 0 (1 / 2)` (`pathLength u 2 = 1 / 2 > 0`). -/
lemma dynamic_nonvacuous :
    let dom := unitBallDomain 2
    let f : ℕ → SmoothConvexLoss dom.X (1 / 4) (1 / 4) := fun _ ↦
      { fn := fun x ↦ (1 / 8 : ℝ) * ‖x‖ ^ 2
        grad := fun x ↦ (1 / 4 : ℝ) • x
        convex := ⟨convex_closedBall 0 1, fun x _ y _ a b ha hb hab ↦ by
          simp only [smul_eq_mul]
          have h1 := norm_add_sq_real (a • x) (b • y)
          have h2 := norm_sub_sq_real x y
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
            inner_smul_left, inner_smul_right, conj_trivial] at h1
          have hlin : (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - ‖a • x + b • y‖ ^ 2 =
              a * b * ‖x - y‖ ^ 2 := by rw [h1, h2]; ring
          rw [hab, one_mul] at hlin
          linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)]⟩
        hasFDeriv := fun x ↦ by
          rw [hasFDerivAt_iff_isLittleO_nhds_zero]
          have hid : ∀ h : EuclideanSpace ℝ (Fin 2),
              (1 / 8 : ℝ) * ‖x + h‖ ^ 2 - (1 / 8 : ℝ) * ‖x‖ ^ 2 -
                (innerSL ℝ ((1 / 4 : ℝ) • x)) h = (1 / 8 : ℝ) * ‖h‖ ^ 2 := fun h ↦ by
            rw [norm_add_sq_real, innerSL_apply_apply, inner_smul_left, conj_trivial]; ring
          simp_rw [hid]
          refine Asymptotics.isLittleO_iff.2 fun c hc ↦
            Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity : 0 < 8 * c))
              fun h hh ↦ ?_
          rw [mem_ball_zero_iff] at hh
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          nlinarith [norm_nonneg h]
        lipschitzOn := by
          rw [lipschitzOnWith_iff_dist_le_mul]
          intro x hx y hy
          have hR1 : dom.R = 1 := rfl
          have hx1 : ‖x‖ ≤ 1 := by
            simpa [dist_zero_right, hR1] using Metric.mem_closedBall.mp (dom.subset_ball hx)
          have hy1 : ‖y‖ ≤ 1 := by
            simpa [dist_zero_right, hR1] using Metric.mem_closedBall.mp (dom.subset_ball hy)
          rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal (1 / 4) (by norm_num),
            show (1 / 8 : ℝ) * ‖x‖ ^ 2 - (1 / 8 : ℝ) * ‖y‖ ^ 2 =
              ((‖x‖ + ‖y‖) / 8) * (‖x‖ - ‖y‖) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity)).trans
            (by nlinarith [norm_nonneg (x - y)])
        grad_norm_le := fun x hx ↦ by
          have hR1 : dom.R = 1 := rfl
          have hx1 : ‖x‖ ≤ 1 := by
            simpa [dist_zero_right, hR1] using Metric.mem_closedBall.mp (dom.subset_ball hx)
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          nlinarith
        smoothOn := fun x _ y _ ↦ by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)] }
    let u : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ if t = 0 then 0 else EuclideanSpace.single 0 (1 / 2 : ℝ)
    let η := Real.sqrt ((dom.D ^ 2 + 2 * dom.D * (1 / 2 : ℝ)) / (16 * ((1 / 32 : ℝ) + 1)))
    let δ : ℝ := 1 / 2
    pathLength u 2 = 1 / 2 ∧
      ∫ ω, dynamicRegret (fun t ↦ (f t).fn)
          (fun t ↦ tpvrPlay dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0)
            (fun t ω ↦ ω t) 0 η δ t ω) u 2 ∂sphereMeasure 2 ≤
        (4 + (5 / 2 + 3 * (1 / 4) / (2 * dom.r * (1 / 4))) * Real.sqrt 2) *
          Real.sqrt (2 * ((1 / 32 : ℝ) + 1) * (dom.D ^ 2 + dom.D * (1 / 2))) := by
  intro dom f u η δ
  have hpath : pathLength u 2 = 1 / 2 := by
    change ∑ t ∈ Finset.range (2 - 1), ‖u (t + 1) - u t‖ = 1 / 2
    simp [u]
  have hu : ∀ t < 2, u t ∈ dom.X := fun t _ ↦ by
    by_cases ht : t = 0
    · simp [u, ht, dom.zero_mem]
    · have h1 : ‖u t‖ = 1 / 2 := by simp [u, ht]
      change u t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      rw [Metric.mem_closedBall, dist_zero_right, h1]; norm_num
  have hzero : dom.projShrunk (δ / dom.r) 0 = 0 := by
    have h0 := dom.inner_sub_projShrunk_le_zero (δ / dom.r) 0 (dom.zero_mem_shrunkSet _)
    rw [zero_sub, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg _)))
  have haux_zero : ∀ t (ω : sphereSampleSpace 2), tpvrAux dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0)
      (fun t ω ↦ ω t) 0 η δ t ω = 0 := by
    intro t ω
    induction t with
    | zero => simp
    | succ t ih =>
        rw [tpvrAux_succ]
        have hy : tpvrCenter dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 η δ t ω =
            0 := by
          change dom.projShrunk (δ / dom.r) (tpvrAux dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0)
            (fun t ω ↦ ω t) 0 η δ t ω - η • 0) = 0
          rw [ih, smul_zero, sub_zero, hzero]
        have hg : tpvrGrad dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 η δ t ω =
            0 := by
          change tpvrGradEst 2 (f t).fn (tpvrCenter dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0)
            (fun t ω ↦ ω t) 0 η δ t ω) 0 (ω t : EuclideanSpace ℝ (Fin 2)) δ = 0
          rw [hy]
          change 0 + (2 / (2 * δ) * ((f t).fn (0 + δ • (ω t : EuclideanSpace ℝ (Fin 2))) -
            (f t).fn (0 - δ • (ω t : EuclideanSpace ℝ (Fin 2))) - 2 * δ * ⟪0, _⟫_ℝ)) • _ = 0
          simp [f]
        rw [ih, hg, smul_zero, sub_zero, hzero]
  have hc_zero : ∀ t (ω : sphereSampleSpace 2), tpvrCenter dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0)
      (fun t ω ↦ ω t) 0 η δ t ω = 0 := fun t ω ↦ by
    change dom.projShrunk (δ / dom.r) (tpvrAux dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0)
      (fun t ω ↦ ω t) 0 η δ t ω - η • 0) = 0
    rw [haux_zero t ω, smul_zero, sub_zero, hzero]
  have hS : expectedPredError (sphereMeasure 2) (fun t ↦ (f t).grad)
      (tpvrPlay dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 η δ)
      (fun _ _ ↦ 0) 2 = 1 / 32 := by
    change ∫ ω, ∑ t ∈ Finset.range 2, ‖(f t).grad (tpvrPlay dom (fun t ↦ (f t).fn)
      (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 η δ t ω) - 0‖ ^ 2 ∂sphereMeasure 2 = 1 / 32
    have hpt : ∀ (ω : sphereSampleSpace 2) (t : ℕ),
        ‖(f t).grad (tpvrPlay dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0)
          (fun t ω ↦ ω t) 0 η δ t ω) - 0‖ ^ 2 = 1 / 64 := fun ω t ↦ by
      have hc := hc_zero t ω
      change ‖(f t).grad (tpvrCenter dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0)
        (fun t ω ↦ ω t) 0 η δ t ω + δ • (ω t : EuclideanSpace ℝ (Fin 2))) - 0‖ ^ 2 = 1 / 64
      rw [hc, zero_add, sub_zero]
      simp only [f, smul_smul, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one, δ]
      norm_num
    simp only [hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_const,
      smul_eq_mul, probReal_univ, one_mul]
    norm_num
  have hη_eq : η = Real.sqrt ((dom.D ^ 2 + 2 * dom.D * pathLength u 2) /
      (8 * ((2 : ℕ) : ℝ) * (expectedPredError (sphereMeasure 2) (fun t ↦ (f t).grad)
        (tpvrPlay dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 η δ)
        (fun _ _ ↦ 0) 2 + 1))) := by
    rw [hpath, hS]; norm_num [η]
  have hδ_eq : δ = min (Real.sqrt (expectedPredError (sphereMeasure 2) (fun t ↦ (f t).grad)
      (tpvrPlay dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 η δ)
        (fun _ _ ↦ 0) 2 + 1) / (((2 : ℕ) : ℝ) * (1 / 4) * ((2 : ℕ) : ℝ)))
      (min (1 / ((1 / 4) * Real.sqrt ((2 : ℕ) : ℝ))) (dom.r / 2)) := by
    rw [hS]
    have hr1 : dom.r = 1 := rfl
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt ((1 / 32 : ℝ) + 1) / 1 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt ((1 / 32 : ℝ) + 1) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hsq2 : (1 / 2 : ℝ) ≤ 1 / ((1 / 4 : ℝ) * Real.sqrt ((2 : ℕ) : ℝ)) := by
      have hrt2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (zero_le_two)]; exact Real.sqrt_le_sqrt (by norm_num)
      rw [le_div_iff₀ (by positivity)]; norm_num; linarith
    rw [hr1, min_eq_right hsq2,
      show (((2 : ℕ) : ℝ) * (1 / 4) * ((2 : ℕ) : ℝ)) = 1 by norm_num,
      show (1 / 2 : ℝ) = dom.r / 2 by rw [hr1], hr1]
    exact (min_eq_right hsq).symm
  have hbound := dynamic_regret (sphereFiltration 2)
    (fun t ↦ measurable_eval_sphereFiltration 2 t) (hasLaw_eval_sphereMeasure 2)
    (indep_sphereFiltration_eval 2) dom f (by norm_num : (0 : ℝ) < 1 / 4)
    (m := fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ ↦ by simp)
    (by norm_num : 0 < 2) hu (y0 := 0) (dom.zero_mem_shrunkSet (δ / dom.r)) hη_eq hδ_eq
  refine ⟨hpath, ?_⟩
  simpa [hpath, hS] using hbound

end DynamicRegret

end Papers.arxiv_2605_22191

end
