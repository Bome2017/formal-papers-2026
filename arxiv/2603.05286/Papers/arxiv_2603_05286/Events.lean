module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chek-Manh Loi, Michael Perk, Malte
   Hoffmann, Sándor Fekete, "Drone Air Traffic Control: Tracking a Set of Moving Objects with
   Minimal Power", arXiv:2603.05286, https://arxiv.org/abs/2603.05286. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05286.Defs
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.List.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting-Point and Handover Event Point Bounds (Lemmas 1 and 2)

This module formalizes Sections 6.1 and 6.2 of
Chek-Manh Loi, Michael Perk, Malte Hoffmann, and Sándor Fekete,
*Drone Air Traffic Control: Tracking a Set of Moving Objects with Minimal Power*
(`arXiv:2603.05286`), including:

* **Lemma 1 (`lemma:suppnt-changes`, `main.tex:577-591`)**: Exact quadratic-root enumeration
  of all `O(m n²)` possible supporting-point changes when extending a stationary solution to
  `t ∈ [0, 1]`, together with `O(m n²)` real-RAM operation complexity, constant dominance on
  event-free subintervals, and local derivative tie-breaking (`main.tex:595-598`).
* **Lemma 2 (`lemma:handover-changes`, `main.tex:660-675`)**: Exact quadratic-root enumeration
  of all `O(m² n³)` possible two-station object handovers, together with `O(m² n³)` real-RAM
  operation complexity.
* **Multi-station exponential transition chain (`main.tex:689-695`)**: An explicit family of
  instances with `2k` stations and `k` moving objects transitioning simultaneously at `t = 1/2`
  with `2^k` distinct optimal assignments at the transition time.

## Main definitions

* `Papers.arxiv_2603_05286.QuadPoly`: real quadratic polynomials `a t² + b t + c` and their
  analytic root solver `QuadPoly.rootsInUnit`.
* `Papers.arxiv_2603_05286.sqDistPoly`: exact quadratic expansion of `‖y - p(t)‖²`.
* `Papers.arxiv_2603_05286.KDCInstance.supportChangeEvents`,
  `Papers.arxiv_2603_05286.KDCInstance.handoverEvents`: explicit event-point enumerations.
* `Papers.arxiv_2603_05286.chainInstance`: the Section 6.2 simultaneous-transition family.

## Main results

* `Papers.arxiv_2603_05286.KDCInstance.supportChangeEvents_length_le`,
  `Papers.arxiv_2603_05286.KDCInstance.mem_supportChangeEvents_of_eq`,
  `Papers.arxiv_2603_05286.supportChangeOps_le`: Lemma 1 (`lemma:suppnt-changes`).
* `Papers.arxiv_2603_05286.KDCInstance.handoverEventsNonempty_length_le`,
  `Papers.arxiv_2603_05286.KDCInstance.handoverEvents_length_le`,
  `Papers.arxiv_2603_05286.KDCInstance.mem_handoverEvents_of_eq`,
  `Papers.arxiv_2603_05286.handoverOps_le`: Lemma 2 (`lemma:handover-changes`).
* `Papers.arxiv_2603_05286.chainInstance_transition`: Section 6.2 simultaneous transition
  with `2^k` co-optimal assignments at `t = 1/2`.
-/

public section

namespace Papers.arxiv_2603_05286

/-! ### Quadratic Polynomials and Analytic Root Finding -/

/-- A real quadratic polynomial `q(t) = a t² + b t + c`. -/
@[ext] structure QuadPoly where
  /-- Quadratic coefficient `a`. -/
  a : ℝ
  /-- Linear coefficient `b`. -/
  b : ℝ
  /-- Constant coefficient `c`. -/
  c : ℝ

namespace QuadPoly

/-- Evaluate `q(t) = a t² + b t + c`. -/
def eval (q : QuadPoly) (t : ℝ) : ℝ :=
  q.a * t ^ 2 + q.b * t + q.c

/-- First derivative `q'(t) = 2 a t + b`. -/
def deriv (q : QuadPoly) (t : ℝ) : ℝ :=
  2 * q.a * t + q.b

/-- Second derivative `q''(t) = 2 a`. -/
def secondDeriv (q : QuadPoly) : ℝ :=
  2 * q.a

/-- Pointwise sum of two quadratic polynomials. -/
def add (q₁ q₂ : QuadPoly) : QuadPoly where
  a := q₁.a + q₂.a
  b := q₁.b + q₂.b
  c := q₁.c + q₂.c

/-- Pointwise difference of two quadratic polynomials. -/
def sub (q₁ q₂ : QuadPoly) : QuadPoly where
  a := q₁.a - q₂.a
  b := q₁.b - q₂.b
  c := q₁.c - q₂.c

/-- The zero quadratic polynomial. -/
def zero : QuadPoly where
  a := 0
  b := 0
  c := 0

/-- Predicate asserting that all three coefficients vanish. -/
def IsZero (q : QuadPoly) : Prop :=
  q.a = 0 ∧ q.b = 0 ∧ q.c = 0

theorem eval_eq (q : QuadPoly) (t : ℝ) : q.eval t = q.a * t ^ 2 + q.b * t + q.c := by
  rfl

@[simp] theorem zero_a : zero.a = 0 := by rfl
@[simp] theorem zero_b : zero.b = 0 := by rfl
@[simp] theorem zero_c : zero.c = 0 := by rfl

theorem eval_add (q₁ q₂ : QuadPoly) (t : ℝ) :
    (q₁.add q₂).eval t = q₁.eval t + q₂.eval t := by
  unfold eval add
  ring

theorem eval_sub (q₁ q₂ : QuadPoly) (t : ℝ) :
    (q₁.sub q₂).eval t = q₁.eval t - q₂.eval t := by
  unfold eval sub
  ring

@[simp] theorem eval_zero (t : ℝ) : zero.eval t = 0 := by
  simp [eval, zero]

/-- Exact Taylor expansion `q(t₀ + h) = q(t₀) + q'(t₀) h + (1/2) q'' h²`. -/
theorem eval_add_eq_taylor (q : QuadPoly) (t₀ h : ℝ) :
    q.eval (t₀ + h) = q.eval t₀ + q.deriv t₀ * h + q.secondDeriv / 2 * h ^ 2 := by
  unfold eval deriv secondDeriv
  ring

/-- A quadratic polynomial vanishes identically on `ℝ` iff all three coefficients are zero. -/
theorem isZero_iff_forall_eval_eq_zero (q : QuadPoly) :
    q.IsZero ↔ ∀ t : ℝ, q.eval t = 0 := by
  constructor
  · rintro ⟨ha, hb, hc⟩ t
    simp [eval, ha, hb, hc]
  · intro h
    have h0 := h 0
    have h1 := h 1
    have hm1 := h (-1)
    simp only [eval] at h0 h1 hm1
    exact ⟨by linarith, by linarith, by linarith⟩

@[fun_prop] theorem continuous_eval (q : QuadPoly) : Continuous q.eval := by
  unfold eval
  fun_prop

/-- Upward-opening quadratics (`0 ≤ q.a`) are convex on `ℝ` (`main.tex:711`). -/
theorem convexOn_eval_of_a_nonneg (q : QuadPoly) (ha : 0 ≤ q.a) :
    ConvexOn ℝ Set.univ q.eval := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv => ?_⟩
  have hdiff :
      u * q.eval x + v * q.eval y - q.eval (u * x + v * y) =
        q.a * u * v * (x - y) ^ 2 := by
    have hv' : v = 1 - u := by linarith
    subst hv'
    unfold eval
    ring
  have hnonneg : 0 ≤ q.a * u * v * (x - y) ^ 2 := by positivity
  simp only [smul_eq_mul]
  linarith

/-- Analytic root list of `a t² + b t + c = 0` (`main.tex:587-588`), returning at most two real
solutions in `O(1)` real-RAM operations. -/
noncomputable def roots (q : QuadPoly) : List ℝ := by
  classical
  exact
    if q.a ≠ 0 then
      let disc := q.b ^ 2 - 4 * q.a * q.c
      if disc < 0 then []
      else if disc = 0 then [-q.b / (2 * q.a)]
      else [(-q.b - Real.sqrt disc) / (2 * q.a), (-q.b + Real.sqrt disc) / (2 * q.a)]
    else if q.b ≠ 0 then
      [-q.c / q.b]
    else []

/-- Real-RAM arithmetic/square-root operation count for solving a single quadratic equation
(`O(1)`, `main.tex:588`). -/
def quadSolveOps : ℕ := 12

theorem roots_length_le_two (q : QuadPoly) : q.roots.length ≤ 2 := by
  classical
  unfold roots
  dsimp only
  split_ifs <;> simp

/-- For every non-identically-zero quadratic polynomial `q`, `q.roots` contains precisely all
real solutions of `q(t) = 0`. -/
theorem mem_roots_iff (q : QuadPoly) (hq : ¬ q.IsZero) (t : ℝ) :
    t ∈ q.roots ↔ q.eval t = 0 := by
  classical
  unfold roots eval
  dsimp only
  set disc := q.b ^ 2 - 4 * q.a * q.c
  have hcomp :
      4 * q.a * (q.a * t ^ 2 + q.b * t + q.c) = (2 * q.a * t + q.b) ^ 2 - disc := by
    dsimp only [disc]
    ring
  split_ifs with ha hneg hzero hb
  · simp only [List.not_mem_nil, false_iff]
    intro hval
    have hsq : (2 * q.a * t + q.b) ^ 2 = disc := by
      have h0 : (2 * q.a * t + q.b) ^ 2 - disc = 0 := by rw [← hcomp, hval, mul_zero]
      linarith
    nlinarith [sq_nonneg (2 * q.a * t + q.b)]
  · simp only [List.mem_singleton]
    constructor
    · rintro rfl
      have h0 : 4 * q.a * (q.a * (-q.b / (2 * q.a)) ^ 2 + q.b * (-q.b / (2 * q.a)) + q.c) = 0 := by
        rw [hcomp, hzero]
        field_simp [ha]
        ring
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) ha)
    · intro hval
      have hsq : (2 * q.a * t + q.b) ^ 2 = 0 := by
        have h0 : (2 * q.a * t + q.b) ^ 2 - disc = 0 := by rw [← hcomp, hval, mul_zero]
        linarith
      have hlin : 2 * q.a * t + q.b = 0 := sq_eq_zero_iff.mp hsq
      have h2a : (2 : ℝ) * q.a ≠ 0 := mul_ne_zero (by norm_num) ha
      field_simp [h2a]
      linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hdisc_nonneg : 0 ≤ disc := le_of_not_gt hneg
    have hsqrt_sq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
    have h2a : (2 : ℝ) * q.a ≠ 0 := mul_ne_zero (by norm_num) ha
    constructor
    · rintro (rfl | rfl)
      · have h0 : 4 * q.a * (q.a * ((-q.b - Real.sqrt disc) / (2 * q.a)) ^ 2 +
            q.b * ((-q.b - Real.sqrt disc) / (2 * q.a)) + q.c) = 0 := by
          rw [hcomp]
          have hnum : 2 * q.a * ((-q.b - Real.sqrt disc) / (2 * q.a)) + q.b =
              -Real.sqrt disc := by
            field_simp [h2a]
            ring
          rw [hnum, neg_sq, hsqrt_sq, sub_self]
        exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) ha)
      · have h0 : 4 * q.a * (q.a * ((-q.b + Real.sqrt disc) / (2 * q.a)) ^ 2 +
            q.b * ((-q.b + Real.sqrt disc) / (2 * q.a)) + q.c) = 0 := by
          rw [hcomp]
          have hnum : 2 * q.a * ((-q.b + Real.sqrt disc) / (2 * q.a)) + q.b =
              Real.sqrt disc := by
            field_simp [h2a]
            ring
          rw [hnum, hsqrt_sq, sub_self]
        exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) ha)
    · intro hval
      have hsq : (2 * q.a * t + q.b) ^ 2 = (Real.sqrt disc) ^ 2 := by
        have h0 : (2 * q.a * t + q.b) ^ 2 - disc = 0 := by rw [← hcomp, hval, mul_zero]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg'
      · right
        field_simp [h2a]
        linarith
      · left
        field_simp [h2a]
        linarith
  · push Not at ha
    simp only [ha, zero_mul, zero_add, List.mem_singleton]
    constructor
    · rintro rfl
      field_simp [hb]
      ring
    · intro hval
      field_simp [hb]
      linarith
  · push Not at ha hb
    have hc : q.c ≠ 0 := fun hc => hq ⟨ha, hb, hc⟩
    simp [ha, hb, hc]

/-- Real roots of `q` restricted to the time interval `[0, 1]`. -/
noncomputable def rootsInUnit (q : QuadPoly) : List ℝ := by
  classical
  exact q.roots.filter fun t => decide (0 ≤ t ∧ t ≤ 1)

theorem rootsInUnit_length_le_two (q : QuadPoly) : q.rootsInUnit.length ≤ 2 :=
  (List.length_filter_le _ _).trans (roots_length_le_two q)

theorem rootsInUnit_mem_Icc (q : QuadPoly) {t : ℝ} (ht : t ∈ q.rootsInUnit) :
    0 ≤ t ∧ t ≤ 1 := by
  classical
  simp only [rootsInUnit, List.mem_filter, decide_eq_true_eq] at ht
  exact ht.2

theorem mem_rootsInUnit_iff (q : QuadPoly) (hq : ¬ q.IsZero) (t : ℝ) :
    t ∈ q.rootsInUnit ↔ 0 ≤ t ∧ t ≤ 1 ∧ q.eval t = 0 := by
  classical
  simp only [rootsInUnit, List.mem_filter, decide_eq_true_eq, mem_roots_iff q hq]
  tauto

end QuadPoly

/-! ### Squared-Distance Quadratics -/

/-- Exact quadratic polynomial representing `t ↦ ‖y - p(t)‖²` for a stationary center `y` and
linearly moving point `p` (`main.tex:584`). -/
noncomputable def sqDistPoly (y : Point2) (p : MovingPoint) : QuadPoly where
  a := ‖p.endPt - p.startPt‖ ^ 2
  b := 2 * inner ℝ (p.startPt - y) (p.endPt - p.startPt)
  c := ‖p.startPt - y‖ ^ 2

theorem sqDistPoly_eval (y : Point2) (p : MovingPoint) (t : ℝ) :
    (sqDistPoly y p).eval t = ‖y - p.pos t‖ ^ 2 := by
  unfold sqDistPoly QuadPoly.eval
  have hsub : y - p.pos t = -((p.startPt - y) + t • (p.endPt - p.startPt)) := by
    rw [p.pos_eq_add_smul]
    abel
  rw [hsub, norm_neg, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_right]
  ring

theorem sqDistPoly_a_nonneg (y : Point2) (p : MovingPoint) :
    0 ≤ (sqDistPoly y p).a := by
  unfold sqDistPoly
  exact sq_nonneg _

/-- Each squared-distance function `t ↦ ‖y - p(t)‖²` is convex on `ℝ`. -/
theorem convexOn_sqDist (y : Point2) (p : MovingPoint) :
    ConvexOn ℝ Set.univ fun t : ℝ => ‖y - p.pos t‖ ^ 2 := by
  have heq : (fun t : ℝ => ‖y - p.pos t‖ ^ 2) = (sqDistPoly y p).eval := by
    funext t
    exact (sqDistPoly_eval y p t).symm
  rw [heq]
  exact (sqDistPoly y p).convexOn_eval_of_a_nonneg (sqDistPoly_a_nonneg y p)

/-! ### Lemma 1: Supporting-Point Change Events (`lemma:suppnt-changes`, `main.tex:577-591`) -/

/-- Quadratic difference polynomial `‖y - p₁(t)‖² - ‖y - p₂(t)‖²` (`main.tex:584`). -/
noncomputable def supportDiffPoly (y : Point2) (p₁ p₂ : MovingPoint) : QuadPoly :=
  (sqDistPoly y p₁).sub (sqDistPoly y p₂)

theorem supportDiffPoly_eval (y : Point2) (p₁ p₂ : MovingPoint) (t : ℝ) :
    (supportDiffPoly y p₁ p₂).eval t = ‖y - p₁.pos t‖ ^ 2 - ‖y - p₂.pos t‖ ^ 2 := by
  rw [supportDiffPoly, QuadPoly.eval_sub, sqDistPoly_eval, sqDistPoly_eval]

theorem supportDiffPoly_isZero_iff (y : Point2) (p₁ p₂ : MovingPoint) :
    (supportDiffPoly y p₁ p₂).IsZero ↔ ∀ t : ℝ, ‖y - p₁.pos t‖ ^ 2 = ‖y - p₂.pos t‖ ^ 2 := by
  rw [QuadPoly.isZero_iff_forall_eval_eq_zero]
  simp only [supportDiffPoly_eval, sub_eq_zero]

private theorem list_length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
    omega

private theorem card_filter_ne_diag (a : ℕ) :
    ((Finset.univ : Finset (Fin a × Fin a)).filter fun p => p.1 ≠ p.2).card = a * (a - 1) := by
  let D := (Finset.univ : Finset (Fin a × Fin a)).filter fun p => p.1 = p.2
  let N := (Finset.univ : Finset (Fin a × Fin a)).filter fun p => p.1 ≠ p.2
  have hdisj : Disjoint D N := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [D, N, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2 h1
  have hunion : D ∪ N = Finset.univ := by
    ext p
    simp [D, N, em]
  have hpart : D.card + N.card = a * a := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp
  have hD : D.card = a := by
    have : D = Finset.univ.image fun i : Fin a => (i, i) := by
      ext ⟨i, j⟩
      simp [D, eq_comm]
    rw [this, Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1]
    simp
  have hmul : a * a = a * (a - 1) + a := by
    cases a with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  rw [hD, hmul] at hpart
  change N.card = a * (a - 1)
  omega

/-- Ordered pairs `(j₁, j₂)` of indices in `Fin n` with `j₁ < j₂`. -/
def strictPairs (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun j₁ =>
    (List.finRange n).map fun j₂ => (j₁, j₂)).filter fun p => decide (p.1.1 < p.2.1)

theorem mem_strictPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ strictPairs n ↔ p.1.1 < p.2.1 := by
  simp [strictPairs]

theorem strictPairs_length (n : ℕ) : (strictPairs n).length = n * (n - 1) / 2 := by
  have hcard : (strictPairs n).length =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1.1 < p.2.1).card := by
    have hnodup : (strictPairs n).Nodup := by
      unfold strictPairs
      refine List.Nodup.filter _ ?_
      refine (List.nodup_flatMap).2 ⟨?_, ?_⟩
      · intro j₁ _
        exact (List.nodup_finRange n).map fun _ _ h => (Prod.mk.inj h).2
      · exact (List.nodup_finRange n).pairwise_of_forall_ne fun j₁ _ j₂ _ hne =>
          List.disjoint_left.2 fun p hp₁ hp₂ => by
            simp only [List.mem_map] at hp₁ hp₂
            obtain ⟨_, _, rfl⟩ := hp₁
            obtain ⟨_, _, heq⟩ := hp₂
            exact hne (Prod.mk.inj heq).1.symm
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext p
    simp [mem_strictPairs_iff]
  rw [hcard]
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1.1 < p.2.1
  let T := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2.1 < p.1.1
  have hT : T.card = S.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      ext <;> simp [Prod.ext_iff] at h <;> tauto
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hpS hpT
    omega
  have hunion : S ∪ T =
      (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2 := by
    ext p
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_eq, Fin.ext_iff]
    omega
  have hsum : S.card + T.card = n * (n - 1) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_filter_ne_diag]
  change S.card = n * (n - 1) / 2
  omega

/-- Exact real-RAM operation count to enumerate all supporting-point changes for `m` stations
and `n` moving objects (`main.tex:578`). -/
def supportChangeOps (m n : ℕ) : ℕ :=
  m * (strictPairs n).length * QuadPoly.quadSolveOps

/-- Lemma 1 time bound: computing all supporting-point changes takes `O(m n²)` real-RAM
operations (explicitly at most `6 m n²`) (`lemma:suppnt-changes`, `main.tex:578`). -/
theorem supportChangeOps_le (m n : ℕ) : supportChangeOps m n ≤ 6 * m * n ^ 2 := by
  unfold supportChangeOps QuadPoly.quadSolveOps
  rw [strictPairs_length]
  have hdiv : n * (n - 1) / 2 * 2 ≤ n * (n - 1) := Nat.div_mul_le_self _ 2
  have hsub : n * (n - 1) ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have h6 : (n * (n - 1) / 2) * 12 ≤ 6 * n ^ 2 := by
    calc (n * (n - 1) / 2) * 12
        = (n * (n - 1) / 2 * 2) * 6 := by ring
      _ ≤ (n * (n - 1)) * 6 := Nat.mul_le_mul_right 6 hdiv
      _ ≤ n ^ 2 * 6 := Nat.mul_le_mul_right 6 hsub
      _ = 6 * n ^ 2 := by ring
  calc m * (n * (n - 1) / 2) * 12
      = m * ((n * (n - 1) / 2) * 12) := by ring
    _ ≤ m * (6 * n ^ 2) := Nat.mul_le_mul_left m h6
    _ = 6 * m * n ^ 2 := by ring

namespace KDCInstance

/-- All non-degenerate supporting-point change event times in `[0, 1]` across all `m` stations
and unordered pairs of distinct objects (`lemma:suppnt-changes`, `main.tex:577-591`). -/
noncomputable def supportChangeEvents {n m : ℕ} (I : KDCInstance n m) : List ℝ :=
  (List.finRange m).flatMap fun i =>
    (strictPairs n).flatMap fun p =>
      (supportDiffPoly (I.centers i) (I.points p.1) (I.points p.2)).rootsInUnit

theorem supportChangeEvents_mem_Icc {n m : ℕ} (I : KDCInstance n m) {t : ℝ}
    (ht : t ∈ I.supportChangeEvents) : 0 ≤ t ∧ t ≤ 1 := by
  simp only [supportChangeEvents, List.mem_flatMap, List.mem_finRange, true_and] at ht
  obtain ⟨_, _, _, hroot⟩ := ht
  exact QuadPoly.rootsInUnit_mem_Icc _ hroot

/-- Lemma 1 cardinality bound: there are at most `m n (n - 1) ≤ m n²` supporting-point change
events (`lemma:suppnt-changes`, `main.tex:578`, `main.tex:590`). -/
theorem supportChangeEvents_length_le {n m : ℕ} (I : KDCInstance n m) :
    I.supportChangeEvents.length ≤ m * n * (n - 1) := by
  have hinner : ∀ i : Fin m,
      ((strictPairs n).flatMap fun p =>
        (supportDiffPoly (I.centers i) (I.points p.1) (I.points p.2)).rootsInUnit).length ≤
        n * (n - 1) := by
    intro i
    have hle := list_length_flatMap_le (strictPairs n)
      (fun p => (supportDiffPoly (I.centers i) (I.points p.1) (I.points p.2)).rootsInUnit) 2
      (fun p _ => QuadPoly.rootsInUnit_length_le_two _)
    rw [strictPairs_length] at hle
    have hdiv : n * (n - 1) / 2 * 2 ≤ n * (n - 1) := Nat.div_mul_le_self _ 2
    omega
  have houter := list_length_flatMap_le (List.finRange m)
    (fun i => (strictPairs n).flatMap fun p =>
      (supportDiffPoly (I.centers i) (I.points p.1) (I.points p.2)).rootsInUnit)
    (n * (n - 1)) (fun i _ => hinner i)
  rw [List.length_finRange] at houter
  calc I.supportChangeEvents.length ≤ m * (n * (n - 1)) := houter
    _ = m * n * (n - 1) := by ring

theorem supportChangeEvents_length_le_sq {n m : ℕ} (I : KDCInstance n m) :
    I.supportChangeEvents.length ≤ m * n ^ 2 := by
  calc I.supportChangeEvents.length
      ≤ m * n * (n - 1) := I.supportChangeEvents_length_le
    _ = m * (n * (n - 1)) := by ring
    _ ≤ m * n ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left m (Nat.mul_le_mul_left n (Nat.sub_le n 1))

/-- Completeness of Lemma 1: every non-degenerate time `t ∈ [0, 1]` where two objects `p_{j₁}`
and `p_{j₂}` have equal squared distance to station `yᵢ` (without being identically equidistant
for all `t`) appears in `I.supportChangeEvents` (`main.tex:582-588`). -/
theorem mem_supportChangeEvents_of_eq {n m : ℕ} (I : KDCInstance n m)
    {i : Fin m} {j₁ j₂ : Fin n} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : ‖I.centers i - (I.points j₁).pos t‖ ^ 2 =
      ‖I.centers i - (I.points j₂).pos t‖ ^ 2)
    (hnondeg : ¬ ∀ s : ℝ, ‖I.centers i - (I.points j₁).pos s‖ ^ 2 =
      ‖I.centers i - (I.points j₂).pos s‖ ^ 2) :
    t ∈ I.supportChangeEvents := by
  have hne : j₁ ≠ j₂ := by
    rintro rfl
    exact hnondeg fun _ => rfl
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · simp only [supportChangeEvents, List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨i, (j₁, j₂), mem_strictPairs_iff.mpr hlt, ?_⟩
    rw [QuadPoly.mem_rootsInUnit_iff _ ((supportDiffPoly_isZero_iff _ _ _).not.mpr hnondeg)]
    exact ⟨ht0, ht1, by rw [supportDiffPoly_eval, heq, sub_self]⟩
  · simp only [supportChangeEvents, List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨i, (j₂, j₁), mem_strictPairs_iff.mpr hgt, ?_⟩
    have hnondeg' : ¬ ∀ s : ℝ, ‖I.centers i - (I.points j₂).pos s‖ ^ 2 =
        ‖I.centers i - (I.points j₁).pos s‖ ^ 2 :=
      fun h => hnondeg fun s => (h s).symm
    rw [QuadPoly.mem_rootsInUnit_iff _ ((supportDiffPoly_isZero_iff _ _ _).not.mpr hnondeg')]
    exact ⟨ht0, ht1, by rw [supportDiffPoly_eval, heq, sub_self]⟩

/-- Between consecutive supporting-point events, the distance order between any two objects
relative to any station `yᵢ` never strictly reverses (`main.tex:538-544`, `main.tex:577-591`). -/
theorem constant_distance_order_on_eventFree_Icc {n m : ℕ} (I : KDCInstance n m)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hfree : ∀ t, a < t → t < b → t ∉ I.supportChangeEvents)
    (i : Fin m) (j₁ j₂ : Fin n) :
    (∀ t, a ≤ t → t ≤ b →
        ‖I.centers i - (I.points j₁).pos t‖ ≤ ‖I.centers i - (I.points j₂).pos t‖) ∨
      (∀ t, a ≤ t → t ≤ b →
        ‖I.centers i - (I.points j₂).pos t‖ ≤ ‖I.centers i - (I.points j₁).pos t‖) := by
  let f : ℝ → ℝ := (supportDiffPoly (I.centers i) (I.points j₁) (I.points j₂)).eval
  have hcont : Continuous f := (supportDiffPoly _ _ _).continuous_eval
  have hsq_iff : ∀ t, ‖I.centers i - (I.points j₁).pos t‖ ≤ ‖I.centers i - (I.points j₂).pos t‖ ↔
      f t ≤ 0 := by
    intro t
    have hfeq : f t = ‖I.centers i - (I.points j₁).pos t‖ ^ 2 -
        ‖I.centers i - (I.points j₂).pos t‖ ^ 2 := supportDiffPoly_eval _ _ _ t
    rw [hfeq, sub_nonpos]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  have hsq_iff' : ∀ t, ‖I.centers i - (I.points j₂).pos t‖ ≤ ‖I.centers i - (I.points j₁).pos t‖ ↔
      0 ≤ f t := by
    intro t
    have hfeq : f t = ‖I.centers i - (I.points j₁).pos t‖ ^ 2 -
        ‖I.centers i - (I.points j₂).pos t‖ ^ 2 := supportDiffPoly_eval _ _ _ t
    rw [hfeq, sub_nonneg]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  by_cases hident : ∀ s : ℝ,
      ‖I.centers i - (I.points j₁).pos s‖ ^ 2 = ‖I.centers i - (I.points j₂).pos s‖ ^ 2
  · left
    intro t _ _
    rw [hsq_iff]
    simp [f, supportDiffPoly_eval, hident t]
  · have hnozero : ∀ t, a < t → t < b → f t ≠ 0 := by
      intro t hat htb hft
      have heq : ‖I.centers i - (I.points j₁).pos t‖ ^ 2 =
          ‖I.centers i - (I.points j₂).pos t‖ ^ 2 := by
        have := supportDiffPoly_eval (I.centers i) (I.points j₁) (I.points j₂) t
        dsimp only [f] at hft
        linarith
      exact hfree t hat htb (I.mem_supportChangeEvents_of_eq (by linarith) (by linarith) heq hident)
    set mid := (a + b) / 2
    have hmid_a : a < mid := by dsimp [mid]; linarith
    have hmid_b : mid < b := by dsimp [mid]; linarith
    have hmid_ne : f mid ≠ 0 := hnozero mid hmid_a hmid_b
    rcases lt_or_gt_of_ne hmid_ne with hneg | hpos
    · left
      intro t hat htb
      rw [hsq_iff]
      by_contra hgt
      push Not at hgt
      by_cases htm : t < mid
      · have h0 : (0 : ℝ) ∈ Set.Ioo (f mid) (f t) := ⟨hneg, hgt⟩
        have hiv := intermediate_value_Ioo' htm.le hcont.continuousOn h0
        obtain ⟨c, ⟨hct, hcm⟩, hfc⟩ := hiv
        exact hnozero c (lt_of_le_of_lt hat hct) (lt_trans hcm hmid_b) hfc
      · push Not at htm
        have h0 : (0 : ℝ) ∈ Set.Ioo (f mid) (f t) := ⟨hneg, hgt⟩
        have hiv := intermediate_value_Ioo htm hcont.continuousOn h0
        obtain ⟨c, ⟨hcm, hct⟩, hfc⟩ := hiv
        exact hnozero c (lt_trans hmid_a hcm) (lt_of_lt_of_le hct htb) hfc
    · right
      intro t hat htb
      rw [hsq_iff']
      by_contra hlt
      push Not at hlt
      by_cases htm : t < mid
      · have h0 : (0 : ℝ) ∈ Set.Ioo (f t) (f mid) := ⟨hlt, hpos⟩
        have hiv := intermediate_value_Ioo htm.le hcont.continuousOn h0
        obtain ⟨c, ⟨hct, hcm⟩, hfc⟩ := hiv
        exact hnozero c (lt_of_le_of_lt hat hct) (lt_trans hcm hmid_b) hfc
      · push Not at htm
        have h0 : (0 : ℝ) ∈ Set.Ioo (f t) (f mid) := ⟨hlt, hpos⟩
        have hiv := intermediate_value_Ioo' htm hcont.continuousOn h0
        obtain ⟨c, ⟨hcm, hct⟩, hfc⟩ := hiv
        exact hnozero c (lt_trans hmid_a hcm) (lt_of_lt_of_le hct htb) hfc

/-- On any closed subinterval `[a, b] ⊆ [0, 1]` whose interior is free of supporting-point
change events, extending any object-to-station assignment `σ` is realized by a single fixed
supporting-point assignment `A` across the entire interval `[a, b]` (`main.tex:538-544`). -/
theorem exists_constant_supporting_on_eventFree_Icc {n m : ℕ} (I : KDCInstance n m)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hfree : ∀ t, a < t → t < b → t ∉ I.supportChangeEvents)
    (σ : Fin n → Fin m) :
    ∃ A : StaticDCInstance.SupportingAssignment n m,
      ∀ t, a ≤ t → t ≤ b → I.supportRadiusAt A t = I.extendedRadiusAt σ t := by
  classical
  set mid := (a + b) / 2
  have hmid_a : a ≤ mid := by dsimp [mid]; linarith
  have hmid_b : mid ≤ b := by dsimp [mid]; linarith
  have hmid_lt_a : a < mid := by dsimp [mid]; linarith
  have hmid_lt_b : mid < b := by dsimp [mid]; linarith
  let assigned (i : Fin m) : Finset (Fin n) := Finset.univ.filter fun j => σ j = i
  let A : StaticDCInstance.SupportingAssignment n m := fun i =>
    if h : (assigned i).Nonempty then
      some (Classical.choose
        (Finset.exists_max_image (assigned i) (fun j => ‖I.centers i - (I.points j).pos mid‖) h))
    else none
  refine ⟨A, fun t hat htb => funext fun i => ?_⟩
  by_cases hne : (assigned i).Nonempty
  · let jStar := Classical.choose
      (Finset.exists_max_image (assigned i) (fun j => ‖I.centers i - (I.points j).pos mid‖) hne)
    have hspec := Classical.choose_spec
      (Finset.exists_max_image (assigned i) (fun j => ‖I.centers i - (I.points j).pos mid‖) hne)
    have hA : A i = some jStar := by simp [A, hne, jStar]
    have hdom : ∀ j ∈ assigned i,
        ‖I.centers i - (I.points j).pos t‖ ≤ ‖I.centers i - (I.points jStar).pos t‖ := by
      intro j hj
      have hmid_le : ‖I.centers i - (I.points j).pos mid‖ ≤
          ‖I.centers i - (I.points jStar).pos mid‖ := hspec.2 j hj
      rcases I.constant_distance_order_on_eventFree_Icc ha0 hab hb1 hfree i j jStar with h₁ | h₂
      · exact h₁ t hat htb
      · have hmid_ge := h₂ mid hmid_a hmid_b
        have hmid_eq : ‖I.centers i - (I.points j).pos mid‖ ^ 2 =
            ‖I.centers i - (I.points jStar).pos mid‖ ^ 2 := by
          have : ‖I.centers i - (I.points j).pos mid‖ =
              ‖I.centers i - (I.points jStar).pos mid‖ := le_antisymm hmid_le hmid_ge
          rw [this]
        have hident : ∀ s : ℝ, ‖I.centers i - (I.points j).pos s‖ ^ 2 =
            ‖I.centers i - (I.points jStar).pos s‖ ^ 2 := by
          by_contra hnondeg
          exact hfree mid hmid_lt_a hmid_lt_b
            (I.mem_supportChangeEvents_of_eq (by linarith) (by linarith) hmid_eq hnondeg)
        exact le_of_eq (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp (hident t))
    apply NNReal.coe_injective
    rw [supportRadiusAt_eq, (I.snapshot t).supportRadius_some A i jStar hA, snapshot_centers,
      snapshot_points, extendedRadiusAt_apply]
    have hge : (⟨‖I.centers i - (I.points jStar).pos t‖, norm_nonneg _⟩ : NNReal) ≤
        (Finset.univ.filter fun j : Fin n => σ j = i).sup
          (fun j => (⟨‖I.centers i - (I.points j).pos t‖, norm_nonneg _⟩ : NNReal)) :=
      Finset.le_sup (f := fun j => (⟨‖I.centers i - (I.points j).pos t‖, norm_nonneg _⟩ : NNReal))
        hspec.1
    have hle : (Finset.univ.filter fun j : Fin n => σ j = i).sup
          (fun j => (⟨‖I.centers i - (I.points j).pos t‖, norm_nonneg _⟩ : NNReal)) ≤
        (⟨‖I.centers i - (I.points jStar).pos t‖, norm_nonneg _⟩ : NNReal) :=
      Finset.sup_le fun j hj => hdom j hj
    exact congrArg NNReal.toReal (le_antisymm hle hge).symm
  · have hA : A i = none := by simp [A, hne]
    rw [supportRadiusAt_eq, (I.snapshot t).supportRadius_none A i hA, extendedRadiusAt_apply]
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hfilt : (Finset.univ.filter fun j : Fin n => σ j = i) = ∅ := hne
    rw [hfilt]
    rfl

end KDCInstance

/-- Degenerate tie-breaking by derivatives (`main.tex:595-598`): when two moving objects have
the same distance to station `y` at time `t₀`, the one with larger radial squared-distance
derivative (or second derivative in a second-order tie) stays at least as far on a right
neighborhood `(t₀, t₀ + δ)`. -/
theorem right_nbhd_sqDist_le_of_lex (y : Point2) (p₁ p₂ : MovingPoint) (t₀ : ℝ)
    (h0 : (sqDistPoly y p₁).eval t₀ = (sqDistPoly y p₂).eval t₀)
    (hlex : (sqDistPoly y p₁).deriv t₀ < (sqDistPoly y p₂).deriv t₀ ∨
      ((sqDistPoly y p₁).deriv t₀ = (sqDistPoly y p₂).deriv t₀ ∧
        (sqDistPoly y p₁).secondDeriv ≤ (sqDistPoly y p₂).secondDeriv)) :
    ∃ δ > 0, ∀ t, t₀ ≤ t → t < t₀ + δ →
      ‖y - p₁.pos t‖ ^ 2 ≤ ‖y - p₂.pos t‖ ^ 2 := by
  let q₁ := sqDistPoly y p₁
  let q₂ := sqDistPoly y p₂
  rcases hlex with hlt | ⟨heq, hle⟩
  · let Δa := |q₂.secondDeriv - q₁.secondDeriv| / 2 + 1
    have hΔa_pos : 0 < Δa := by positivity
    refine ⟨(q₂.deriv t₀ - q₁.deriv t₀) / Δa, div_pos (sub_pos.mpr hlt) hΔa_pos, ?_⟩
    intro t ht0 ht1
    rw [← sqDistPoly_eval, ← sqDistPoly_eval]
    set h := t - t₀
    have ht_eq : t = t₀ + h := by ring
    rw [ht_eq, q₁.eval_add_eq_taylor t₀ h, q₂.eval_add_eq_taylor t₀ h]
    have hh0 : 0 ≤ h := by linarith
    have hh1 : h < (q₂.deriv t₀ - q₁.deriv t₀) / Δa := by linarith
    have hprod : Δa * h < q₂.deriv t₀ - q₁.deriv t₀ := by
      have := (lt_div_iff₀ hΔa_pos).mp hh1
      linarith
    have hquad : -(Δa * h ^ 2) ≤ (q₂.secondDeriv / 2 - q₁.secondDeriv / 2) * h ^ 2 := by
      have habs : -(Δa) ≤ (q₂.secondDeriv - q₁.secondDeriv) / 2 := by
        have h1 : -|q₂.secondDeriv - q₁.secondDeriv| ≤ q₂.secondDeriv - q₁.secondDeriv :=
          neg_abs_le _
        dsimp only [Δa]
        linarith
      have hsq : 0 ≤ h ^ 2 := sq_nonneg h
      nlinarith
    nlinarith
  · refine ⟨1, zero_lt_one, fun t _ _ => ?_⟩
    rw [← sqDistPoly_eval, ← sqDistPoly_eval]
    set h := t - t₀
    have ht_eq : t = t₀ + h := by ring
    rw [ht_eq, q₁.eval_add_eq_taylor t₀ h, q₂.eval_add_eq_taylor t₀ h]
    nlinarith [sq_nonneg h]

/-! ### Lemma 2: Two-Station Handover Events (`lemma:handover-changes`, `main.tex:660-675`) -/

/-- Optional squared-distance quadratic (`none` represents an inactive zero-radius station). -/
noncomputable def optSqDistPoly (y : Point2) (p : Option MovingPoint) : QuadPoly :=
  match p with
  | none => QuadPoly.zero
  | some q => sqDistPoly y q

@[simp] theorem optSqDistPoly_none (y : Point2) : optSqDistPoly y none = QuadPoly.zero := by rfl

@[simp] theorem optSqDistPoly_some (y : Point2) (p : MovingPoint) :
    optSqDistPoly y (some p) = sqDistPoly y p := by rfl

theorem optSqDistPoly_eval_none (y : Point2) (t : ℝ) :
    (optSqDistPoly y none).eval t = 0 := by
  simp [optSqDistPoly]

theorem optSqDistPoly_eval_some (y : Point2) (p : MovingPoint) (t : ℝ) :
    (optSqDistPoly y (some p)).eval t = ‖y - p.pos t‖ ^ 2 := by
  simp [optSqDistPoly, sqDistPoly_eval]

/-- Quadratic handover cost-difference polynomial (`main.tex:668-672`):
`(‖y₁ - p₂(t)‖² + ‖y₂ - p₃(t)‖²) - (‖y₁ - p₁(t)‖² + ‖y₂ - p₂(t)‖²)`,
where `p₁` and `p₃` may be `none` (zero radius). -/
noncomputable def handoverDiffPoly (y₁ y₂ : Point2)
    (p₁ : Option MovingPoint) (p₂ : MovingPoint) (p₃ : Option MovingPoint) : QuadPoly :=
  ((sqDistPoly y₁ p₂).add (optSqDistPoly y₂ p₃)).sub
    ((optSqDistPoly y₁ p₁).add (sqDistPoly y₂ p₂))

theorem handoverDiffPoly_eval_some (y₁ y₂ : Point2) (p₁ p₂ p₃ : MovingPoint) (t : ℝ) :
    (handoverDiffPoly y₁ y₂ (some p₁) p₂ (some p₃)).eval t =
      (‖y₁ - p₂.pos t‖ ^ 2 + ‖y₂ - p₃.pos t‖ ^ 2) -
        (‖y₁ - p₁.pos t‖ ^ 2 + ‖y₂ - p₂.pos t‖ ^ 2) := by
  simp [handoverDiffPoly, QuadPoly.eval_sub, QuadPoly.eval_add, sqDistPoly_eval]

/-- All ordered pairs `(i₁, i₂)` of distinct stations in `Fin m`. -/
def distinctStationPairs (m : ℕ) : List (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun i₁ =>
    (List.finRange m).map fun i₂ => (i₁, i₂)).filter fun p => decide (p.1 ≠ p.2)

theorem mem_distinctStationPairs_iff {m : ℕ} {p : Fin m × Fin m} :
    p ∈ distinctStationPairs m ↔ p.1 ≠ p.2 := by
  simp [distinctStationPairs]

theorem distinctStationPairs_length (m : ℕ) :
    (distinctStationPairs m).length = m * (m - 1) := by
  have hnodup : (distinctStationPairs m).Nodup := by
    unfold distinctStationPairs
    refine List.Nodup.filter _ ?_
    refine (List.nodup_flatMap).2 ⟨?_, ?_⟩
    · intro i₁ _
      exact (List.nodup_finRange m).map fun _ _ h => (Prod.mk.inj h).2
    · exact (List.nodup_finRange m).pairwise_of_forall_ne fun i₁ _ i₂ _ hne =>
        List.disjoint_left.2 fun p hp₁ hp₂ => by
          simp only [List.mem_map] at hp₁ hp₂
          obtain ⟨_, _, rfl⟩ := hp₁
          obtain ⟨_, _, heq⟩ := hp₂
          exact hne (Prod.mk.inj heq).1.symm
  rw [← List.toFinset_card_of_nodup hnodup]
  have hset : (distinctStationPairs m).toFinset =
      (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2 := by
    ext p
    simp [mem_distinctStationPairs_iff]
  rw [hset, card_filter_ne_diag]

/-- All `n + 1` optional object indices (`none` or `some j`). -/
def optFinList (n : ℕ) : List (Option (Fin n)) :=
  none :: (List.finRange n).map some

theorem optFinList_length (n : ℕ) : (optFinList n).length = n + 1 := by
  simp [optFinList]

theorem mem_optFinList {n : ℕ} (o : Option (Fin n)) : o ∈ optFinList n := by
  cases o with
  | none => simp [optFinList]
  | some j => simp [optFinList]

/-- Real-RAM operation count for enumerating all two-station handovers (non-empty supporting
points) (`lemma:handover-changes`, `main.tex:660-675`). -/
def handoverOpsNonempty (m n : ℕ) : ℕ :=
  (distinctStationPairs m).length * n * n * n * QuadPoly.quadSolveOps

/-- Real-RAM operation count for enumerating all two-station handovers including empty
(zero-radius) supporting states. -/
def handoverOps (m n : ℕ) : ℕ :=
  (distinctStationPairs m).length * (n + 1) * n * (n + 1) * QuadPoly.quadSolveOps

theorem handoverOpsNonempty_le (m n : ℕ) :
    handoverOpsNonempty m n ≤ 12 * m ^ 2 * n ^ 3 := by
  unfold handoverOpsNonempty QuadPoly.quadSolveOps
  rw [distinctStationPairs_length]
  have hm : m * (m - 1) ≤ m ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left m (Nat.sub_le m 1)
  calc m * (m - 1) * n * n * n * 12
      = 12 * (m * (m - 1)) * n ^ 3 := by ring
    _ ≤ 12 * m ^ 2 * n ^ 3 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hm)

theorem handoverOps_le (m n : ℕ) :
    handoverOps m n ≤ 12 * m ^ 2 * (n + 1) ^ 3 := by
  unfold handoverOps QuadPoly.quadSolveOps
  rw [distinctStationPairs_length]
  have hm : m * (m - 1) ≤ m ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left m (Nat.sub_le m 1)
  have hn : n ≤ n + 1 := Nat.le_succ n
  have hcube : (n + 1) * n * (n + 1) ≤ (n + 1) ^ 3 := by
    calc (n + 1) * n * (n + 1)
        ≤ (n + 1) * (n + 1) * (n + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)
      _ = (n + 1) ^ 3 := by ring
  calc m * (m - 1) * (n + 1) * n * (n + 1) * 12
      = 12 * (m * (m - 1)) * ((n + 1) * n * (n + 1)) := by ring
    _ ≤ 12 * m ^ 2 * (n + 1) ^ 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 12 hm) hcube

namespace KDCInstance

/-- All non-degenerate two-station handover event times in `[0, 1]` with nonempty supporting
points (`lemma:handover-changes`, `main.tex:660-675`). -/
noncomputable def handoverEventsNonempty {n m : ℕ} (I : KDCInstance n m) : List ℝ :=
  (distinctStationPairs m).flatMap fun st =>
    (List.finRange n).flatMap fun j₁ =>
      (List.finRange n).flatMap fun j₂ =>
        (List.finRange n).flatMap fun j₃ =>
          (handoverDiffPoly (I.centers st.1) (I.centers st.2)
            (some (I.points j₁)) (I.points j₂) (some (I.points j₃))).rootsInUnit

/-- All non-degenerate two-station handover event times in `[0, 1]`, including handovers
involving empty (zero-radius) station states (`lemma:handover-changes`, `main.tex:660-675`). -/
noncomputable def handoverEvents {n m : ℕ} (I : KDCInstance n m) : List ℝ :=
  (distinctStationPairs m).flatMap fun st =>
    (optFinList n).flatMap fun j₁ =>
      (List.finRange n).flatMap fun j₂ =>
        (optFinList n).flatMap fun j₃ =>
          (handoverDiffPoly (I.centers st.1) (I.centers st.2)
            (j₁.map I.points) (I.points j₂) (j₃.map I.points)).rootsInUnit

/-- Lemma 2 cardinality bound (non-empty supporting points): at most `2 m (m - 1) n³ ≤ 2 m² n³`
handover events (`lemma:handover-changes`, `main.tex:661`, `main.tex:674`). -/
theorem handoverEventsNonempty_length_le {n m : ℕ} (I : KDCInstance n m) :
    I.handoverEventsNonempty.length ≤ 2 * m * (m - 1) * n ^ 3 := by
  have h3 : ∀ (st : Fin m × Fin m) (j₁ j₂ : Fin n),
      ((List.finRange n).flatMap fun j₃ =>
        (handoverDiffPoly (I.centers st.1) (I.centers st.2)
          (some (I.points j₁)) (I.points j₂) (some (I.points j₃))).rootsInUnit).length ≤
        n * 2 := fun st j₁ j₂ => by
    simpa [List.length_finRange] using list_length_flatMap_le (List.finRange n)
      (fun j₃ => (handoverDiffPoly (I.centers st.1) (I.centers st.2)
        (some (I.points j₁)) (I.points j₂) (some (I.points j₃))).rootsInUnit) 2
      (fun j₃ _ => QuadPoly.rootsInUnit_length_le_two _)
  have h2 : ∀ (st : Fin m × Fin m) (j₁ : Fin n),
      ((List.finRange n).flatMap fun j₂ =>
        (List.finRange n).flatMap fun j₃ =>
          (handoverDiffPoly (I.centers st.1) (I.centers st.2)
            (some (I.points j₁)) (I.points j₂) (some (I.points j₃))).rootsInUnit).length ≤
        n * (n * 2) := fun st j₁ => by
    simpa [List.length_finRange] using list_length_flatMap_le (List.finRange n)
      (fun j₂ => (List.finRange n).flatMap fun j₃ =>
        (handoverDiffPoly (I.centers st.1) (I.centers st.2)
          (some (I.points j₁)) (I.points j₂) (some (I.points j₃))).rootsInUnit) (n * 2)
      (fun j₂ _ => h3 st j₁ j₂)
  have h1 : ∀ st : Fin m × Fin m,
      ((List.finRange n).flatMap fun j₁ =>
        (List.finRange n).flatMap fun j₂ =>
          (List.finRange n).flatMap fun j₃ =>
            (handoverDiffPoly (I.centers st.1) (I.centers st.2)
              (some (I.points j₁)) (I.points j₂) (some (I.points j₃))).rootsInUnit).length ≤
        n * (n * (n * 2)) := fun st => by
    simpa [List.length_finRange] using list_length_flatMap_le (List.finRange n)
      (fun j₁ => (List.finRange n).flatMap fun j₂ =>
        (List.finRange n).flatMap fun j₃ =>
          (handoverDiffPoly (I.centers st.1) (I.centers st.2)
            (some (I.points j₁)) (I.points j₂) (some (I.points j₃))).rootsInUnit)
      (n * (n * 2)) (fun j₁ _ => h2 st j₁)
  have h0 := list_length_flatMap_le (distinctStationPairs m)
    (fun st => (List.finRange n).flatMap fun j₁ =>
      (List.finRange n).flatMap fun j₂ =>
        (List.finRange n).flatMap fun j₃ =>
          (handoverDiffPoly (I.centers st.1) (I.centers st.2)
            (some (I.points j₁)) (I.points j₂) (some (I.points j₃))).rootsInUnit)
    (n * (n * (n * 2))) (fun st _ => h1 st)
  rw [distinctStationPairs_length] at h0
  calc I.handoverEventsNonempty.length
      ≤ m * (m - 1) * (n * (n * (n * 2))) := h0
    _ = 2 * m * (m - 1) * n ^ 3 := by ring

theorem handoverEventsNonempty_length_le_cube {n m : ℕ} (I : KDCInstance n m) :
    I.handoverEventsNonempty.length ≤ 2 * m ^ 2 * n ^ 3 := by
  have hm : m * (m - 1) ≤ m ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left m (Nat.sub_le m 1)
  calc I.handoverEventsNonempty.length
      ≤ 2 * m * (m - 1) * n ^ 3 := I.handoverEventsNonempty_length_le
    _ = 2 * (m * (m - 1)) * n ^ 3 := by ring
    _ ≤ 2 * m ^ 2 * n ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm)

/-- Lemma 2 cardinality bound including empty (zero-radius) station states: at most
`2 m² (n + 1)³` events (`lemma:handover-changes`, `main.tex:661`). -/
theorem handoverEvents_length_le {n m : ℕ} (I : KDCInstance n m) :
    I.handoverEvents.length ≤ 2 * m ^ 2 * (n + 1) ^ 3 := by
  have h3 : ∀ (st : Fin m × Fin m) (j₁ : Option (Fin n)) (j₂ : Fin n),
      ((optFinList n).flatMap fun j₃ =>
        (handoverDiffPoly (I.centers st.1) (I.centers st.2)
          (j₁.map I.points) (I.points j₂) (j₃.map I.points)).rootsInUnit).length ≤
        (n + 1) * 2 := fun st j₁ j₂ => by
    simpa [optFinList_length] using list_length_flatMap_le (optFinList n)
      (fun j₃ => (handoverDiffPoly (I.centers st.1) (I.centers st.2)
        (j₁.map I.points) (I.points j₂) (j₃.map I.points)).rootsInUnit) 2
      (fun j₃ _ => QuadPoly.rootsInUnit_length_le_two _)
  have h2 : ∀ (st : Fin m × Fin m) (j₁ : Option (Fin n)),
      ((List.finRange n).flatMap fun j₂ =>
        (optFinList n).flatMap fun j₃ =>
          (handoverDiffPoly (I.centers st.1) (I.centers st.2)
            (j₁.map I.points) (I.points j₂) (j₃.map I.points)).rootsInUnit).length ≤
        n * ((n + 1) * 2) := fun st j₁ => by
    simpa [List.length_finRange] using list_length_flatMap_le (List.finRange n)
      (fun j₂ => (optFinList n).flatMap fun j₃ =>
        (handoverDiffPoly (I.centers st.1) (I.centers st.2)
          (j₁.map I.points) (I.points j₂) (j₃.map I.points)).rootsInUnit)
      ((n + 1) * 2) (fun j₂ _ => h3 st j₁ j₂)
  have h1 : ∀ st : Fin m × Fin m,
      ((optFinList n).flatMap fun j₁ =>
        (List.finRange n).flatMap fun j₂ =>
          (optFinList n).flatMap fun j₃ =>
            (handoverDiffPoly (I.centers st.1) (I.centers st.2)
              (j₁.map I.points) (I.points j₂) (j₃.map I.points)).rootsInUnit).length ≤
        (n + 1) * (n * ((n + 1) * 2)) := fun st => by
    simpa [optFinList_length] using list_length_flatMap_le (optFinList n)
      (fun j₁ => (List.finRange n).flatMap fun j₂ =>
        (optFinList n).flatMap fun j₃ =>
          (handoverDiffPoly (I.centers st.1) (I.centers st.2)
            (j₁.map I.points) (I.points j₂) (j₃.map I.points)).rootsInUnit)
      (n * ((n + 1) * 2)) (fun j₁ _ => h2 st j₁)
  have h0 := list_length_flatMap_le (distinctStationPairs m)
    (fun st => (optFinList n).flatMap fun j₁ =>
      (List.finRange n).flatMap fun j₂ =>
        (optFinList n).flatMap fun j₃ =>
          (handoverDiffPoly (I.centers st.1) (I.centers st.2)
            (j₁.map I.points) (I.points j₂) (j₃.map I.points)).rootsInUnit)
    ((n + 1) * (n * ((n + 1) * 2))) (fun st _ => h1 st)
  rw [distinctStationPairs_length] at h0
  have hm : m * (m - 1) ≤ m ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left m (Nat.sub_le m 1)
  have hn : n ≤ n + 1 := Nat.le_succ n
  have hcube : (n + 1) * (n * ((n + 1) * 2)) ≤ 2 * (n + 1) ^ 3 := by
    calc (n + 1) * (n * ((n + 1) * 2))
        = 2 * ((n + 1) * n * (n + 1)) := by ring
      _ ≤ 2 * ((n + 1) * (n + 1) * (n + 1)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))
      _ = 2 * (n + 1) ^ 3 := by ring
  calc I.handoverEvents.length
      ≤ m * (m - 1) * ((n + 1) * (n * ((n + 1) * 2))) := h0
    _ ≤ m ^ 2 * (2 * (n + 1) ^ 3) := Nat.mul_le_mul hm hcube
    _ = 2 * m ^ 2 * (n + 1) ^ 3 := by ring

/-- Completeness of Lemma 2: every non-degenerate time `t ∈ [0, 1]` satisfying the two-station
handover cost-equality equation (`main.tex:668-672`) appears in `I.handoverEventsNonempty`
(and in `I.handoverEvents`). -/
theorem mem_handoverEventsNonempty_of_eq {n m : ℕ} (I : KDCInstance n m)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) {j₁ j₂ j₃ : Fin n} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : ‖I.centers i₁ - (I.points j₂).pos t‖ ^ 2 +
        ‖I.centers i₂ - (I.points j₃).pos t‖ ^ 2 =
      ‖I.centers i₁ - (I.points j₁).pos t‖ ^ 2 +
        ‖I.centers i₂ - (I.points j₂).pos t‖ ^ 2)
    (hnondeg : ¬ ∀ s : ℝ,
      ‖I.centers i₁ - (I.points j₂).pos s‖ ^ 2 +
        ‖I.centers i₂ - (I.points j₃).pos s‖ ^ 2 =
      ‖I.centers i₁ - (I.points j₁).pos s‖ ^ 2 +
        ‖I.centers i₂ - (I.points j₂).pos s‖ ^ 2) :
    t ∈ I.handoverEventsNonempty := by
  simp only [handoverEventsNonempty, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨(i₁, i₂), mem_distinctStationPairs_iff.mpr hne, j₁, j₂, j₃, ?_⟩
  have hnz : ¬ (handoverDiffPoly (I.centers i₁) (I.centers i₂)
      (some (I.points j₁)) (I.points j₂) (some (I.points j₃))).IsZero := by
    rw [QuadPoly.isZero_iff_forall_eval_eq_zero]
    intro hall
    apply hnondeg
    intro s
    have hs := hall s
    rw [handoverDiffPoly_eval_some] at hs
    linarith
  rw [QuadPoly.mem_rootsInUnit_iff _ hnz]
  exact ⟨ht0, ht1, by rw [handoverDiffPoly_eval_some, heq, sub_self]⟩

/-- Completeness of Lemma 2 including optional empty-station supporting states (`none` = zero
radius). -/
theorem mem_handoverEvents_of_eq {n m : ℕ} (I : KDCInstance n m)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂)
    {j₁ : Option (Fin n)} {j₂ : Fin n} {j₃ : Option (Fin n)} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : (handoverDiffPoly (I.centers i₁) (I.centers i₂)
      (j₁.map I.points) (I.points j₂) (j₃.map I.points)).eval t = 0)
    (hnondeg : ¬ ∀ s : ℝ, (handoverDiffPoly (I.centers i₁) (I.centers i₂)
      (j₁.map I.points) (I.points j₂) (j₃.map I.points)).eval s = 0) :
    t ∈ I.handoverEvents := by
  simp only [handoverEvents, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨(i₁, i₂), mem_distinctStationPairs_iff.mpr hne, j₁, mem_optFinList j₁,
    j₂, j₃, mem_optFinList j₃, ?_⟩
  have hnz : ¬ (handoverDiffPoly (I.centers i₁) (I.centers i₂)
      (j₁.map I.points) (I.points j₂) (j₃.map I.points)).IsZero := by
    rw [QuadPoly.isZero_iff_forall_eval_eq_zero]
    exact hnondeg
  rw [QuadPoly.mem_rootsInUnit_iff _ hnz]
  exact ⟨ht0, ht1, heq⟩

end KDCInstance

/-! ### Section 6.2: Multi-Station Exponential Transition Family (`main.tex:689-695`) -/

/-- Explicit family of KDC instances with `k` moving objects and `2k` stations (`k` blue stations
at `(10 r, 0)` and `k` red stations at `(10 r + 2, 0)`), where object `r` moves from `(10 r, 0)`
to `(10 r + 2, 0)` (`main.tex:689-695`). -/
noncomputable def chainInstance (k : ℕ) : KDCInstance k (2 * k) where
  points r := ⟨mkPoint2 (10 * (r.1 : ℝ)) 0, mkPoint2 (10 * (r.1 : ℝ) + 2) 0⟩
  centers i :=
    if i.1 < k then mkPoint2 (10 * (i.1 : ℝ)) 0
    else mkPoint2 (10 * ((i.1 - k : ℕ) : ℝ) + 2) 0

/-- Position of object `r` in `chainInstance k` at time `t`. -/
theorem chainInstance_point_pos (k : ℕ) (r : Fin k) (t : ℝ) :
    ((chainInstance k).points r).pos t = mkPoint2 (10 * (r.1 : ℝ) + 2 * t) 0 := by
  ext c
  fin_cases c
  · rw [MovingPoint.pos_apply]
    simp [chainInstance]
    ring
  · rw [MovingPoint.pos_apply]
    simp [chainInstance]

/-- For any Boolean choice `b : Fin k → Bool`, assign object `r` to blue station `r` if
`b r = false` or red station `k + r` if `b r = true`. -/
def chainChoice (k : ℕ) (b : Fin k → Bool) (r : Fin k) : Fin (2 * k) :=
  if b r then ⟨k + r.1, by omega⟩ else ⟨r.1, by omega⟩

/-- At `t = 1/2`, all `2^k` blue/red station choices achieve the exact optimal total area `k π`,
witnessing `2^k` distinct optimal assignments at the simultaneous transition time `t = 1/2`
(`main.tex:689-695`). -/
theorem chainInstance_half_all_choices_optimal (k : ℕ) (b : Fin k → Bool) :
    ((chainInstance k).snapshot (1 / 2)).IsOptimal
      ((chainInstance k).extendedRadiusAt (chainChoice k b) (1 / 2)) ∧
      (chainInstance k).extendedAreaAt (chainChoice k b) (1 / 2) = (k : ℝ) * Real.pi := by
  have hdist_choice : ∀ r : Fin k,
      ‖(chainInstance k).centers (chainChoice k b r) -
        ((chainInstance k).points r).pos (1 / 2)‖ = 1 := by
    intro r
    rw [chainInstance_point_pos]
    have hsq : ‖(chainInstance k).centers (chainChoice k b r) -
        mkPoint2 (10 * (r.1 : ℝ) + 2 * (1 / 2)) 0‖ ^ 2 = 1 := by
      unfold chainChoice chainInstance
      split_ifs with hbr
      · have hnotlt : ¬ (k + r.1 < k) := by omega
        have hsub : k + r.1 - k = r.1 := by omega
        simp only [hnotlt, ↓reduceIte, hsub, norm_mkPoint2_sub_sq]
        ring
      · have hlt : r.1 < k := r.2
        simp only [hlt, ↓reduceIte, norm_mkPoint2_sub_sq]
        ring
    have hnn : 0 ≤ ‖(chainInstance k).centers (chainChoice k b r) -
        mkPoint2 (10 * (r.1 : ℝ) + 2 * (1 / 2)) 0‖ := norm_nonneg _
    nlinarith
  have hchoice_inj : Function.Injective (chainChoice k b) := by
    intro r₁ r₂ h
    unfold chainChoice at h
    split_ifs at h with h₁ h₂
    · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · exfalso; have := congrArg Fin.val h; dsimp at this; omega
    · exfalso; have := congrArg Fin.val h; dsimp at this; omega
    · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have harea : (chainInstance k).extendedAreaAt (chainChoice k b) (1 / 2) = (k : ℝ) * Real.pi := by
    rw [KDCInstance.extendedAreaAt_eq, totalArea_eq_pi_mul, squaredRadiusSum_eq_sum]
    have hsum :
        (∑ i : Fin (2 * k),
          (((chainInstance k).extendedRadiusAt (chainChoice k b) (1 / 2) i : ℝ) ^ 2)) =
        (k : ℝ) := by
      have hterm : ∀ i : Fin (2 * k),
          (((chainInstance k).extendedRadiusAt (chainChoice k b) (1 / 2) i : ℝ) ^ 2) =
            if i ∈ Finset.univ.image (chainChoice k b) then 1 else 0 := by
        intro i
        by_cases hi : i ∈ Finset.univ.image (chainChoice k b)
        · simp only [hi, ↓reduceIte]
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
          have hfilt : (Finset.univ.filter fun j : Fin k =>
              chainChoice k b j = chainChoice k b r) = {r} := by
            ext j
            simp [hchoice_inj.eq_iff]
          rw [KDCInstance.extendedRadiusAt_apply, hfilt, Finset.sup_singleton]
          change ‖(chainInstance k).centers (chainChoice k b r) -
            ((chainInstance k).points r).pos (1 / 2)‖ ^ 2 = 1
          rw [hdist_choice r]
          norm_num
        · simp only [hi, ↓reduceIte]
          have hfilt : (Finset.univ.filter fun j : Fin k => chainChoice k b j = i) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro heq
            exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)
          rw [KDCInstance.extendedRadiusAt_apply, hfilt]
          change ((0 : NNReal) : ℝ) ^ 2 = 0
          norm_num
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_image_of_injective _ hchoice_inj, Finset.card_fin]
    rw [hsum, mul_comm]
  refine ⟨(StaticDCInstance.isOptimal_iff _ _).mpr
    ⟨(chainInstance k).extendedRadiusAt_covers (chainChoice k b) (1 / 2), ?_⟩, harea⟩
  intro r' hr'
  rw [← KDCInstance.extendedAreaAt_eq, harea, totalArea_eq_pi_mul, squaredRadiusSum_eq_sum]
  rw [mul_comm (k : ℝ) Real.pi]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  -- Each object `r` is covered by some center `i_r`; distinct objects either use distinct
  -- centers of radius ≥ 1 or share a center of radius ≥ 9, so `∑ r'(i)² ≥ k`.
  have hge_one : ∀ (i : Fin (2 * k)) (r : Fin k),
      1 ≤ ‖(chainInstance k).centers i - ((chainInstance k).points r).pos (1 / 2)‖ := by
    intro i r
    rw [chainInstance_point_pos]
    have hsq : 1 ≤ ‖(chainInstance k).centers i -
        mkPoint2 (10 * (r.1 : ℝ) + 2 * (1 / 2)) 0‖ ^ 2 := by
      unfold chainInstance
      dsimp only
      split_ifs with hik
      · rw [norm_mkPoint2_sub_sq]
        have hdiff : (10 * (i.1 : ℝ) - (10 * (r.1 : ℝ) + 2 * (1 / 2))) ^ 2 ≥ 1 := by
          have : (i.1 : ℤ) = r.1 ∨ (i.1 : ℤ) + 1 ≤ r.1 ∨ (r.1 : ℤ) + 1 ≤ i.1 := by omega
          rcases this with h | h | h
          · have hr : (i.1 : ℝ) = (r.1 : ℝ) := by exact_mod_cast h
            rw [hr]; norm_num
          · have hr : (i.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast h
            nlinarith
          · have hr : (r.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast h
            nlinarith
        nlinarith
      · rw [norm_mkPoint2_sub_sq]
        have hdiff : (10 * ((i.1 - k : ℕ) : ℝ) + 2 - (10 * (r.1 : ℝ) + 2 * (1 / 2))) ^ 2 ≥ 1 := by
          have : ((i.1 - k : ℕ) : ℤ) = r.1 ∨ ((i.1 - k : ℕ) : ℤ) + 1 ≤ r.1 ∨
              (r.1 : ℤ) + 1 ≤ ((i.1 - k : ℕ) : ℤ) := by omega
          rcases this with h | h | h
          · have hr : ((i.1 - k : ℕ) : ℝ) = (r.1 : ℝ) := by exact_mod_cast h
            rw [hr]; norm_num
          · have hr : ((i.1 - k : ℕ) : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast h
            nlinarith
          · have hr : (r.1 : ℝ) + 1 ≤ ((i.1 - k : ℕ) : ℝ) := by exact_mod_cast h
            nlinarith
        nlinarith
    have hnn := norm_nonneg ((chainInstance k).centers i -
      mkPoint2 (10 * (r.1 : ℝ) + 2 * (1 / 2)) 0)
    nlinarith
  have hsep : ∀ (i : Fin (2 * k)) (r₁ r₂ : Fin k), r₁ ≠ r₂ →
      5 ≤ max ‖(chainInstance k).centers i - ((chainInstance k).points r₁).pos (1 / 2)‖
        ‖(chainInstance k).centers i - ((chainInstance k).points r₂).pos (1 / 2)‖ := by
    intro i r₁ r₂ hne
    have htri : ‖((chainInstance k).points r₁).pos (1 / 2) -
        ((chainInstance k).points r₂).pos (1 / 2)‖ ≤
        ‖(chainInstance k).centers i - ((chainInstance k).points r₁).pos (1 / 2)‖ +
          ‖(chainInstance k).centers i - ((chainInstance k).points r₂).pos (1 / 2)‖ := by
      have heq : ((chainInstance k).points r₁).pos (1 / 2) -
          ((chainInstance k).points r₂).pos (1 / 2) =
          ((chainInstance k).centers i - ((chainInstance k).points r₂).pos (1 / 2)) -
          ((chainInstance k).centers i - ((chainInstance k).points r₁).pos (1 / 2)) := by abel
      rw [heq]
      linarith [norm_sub_le
        ((chainInstance k).centers i - ((chainInstance k).points r₂).pos (1 / 2))
        ((chainInstance k).centers i - ((chainInstance k).points r₁).pos (1 / 2))]
    have h10 : 10 ≤ ‖((chainInstance k).points r₁).pos (1 / 2) -
        ((chainInstance k).points r₂).pos (1 / 2)‖ := by
      rw [chainInstance_point_pos, chainInstance_point_pos]
      have hsq : 100 ≤ ‖mkPoint2 (10 * (r₁.1 : ℝ) + 2 * (1 / 2)) 0 -
          mkPoint2 (10 * (r₂.1 : ℝ) + 2 * (1 / 2)) 0‖ ^ 2 := by
        rw [norm_mkPoint2_sub_sq]
        have hne' : (r₁.1 : ℤ) + 1 ≤ r₂.1 ∨ (r₂.1 : ℤ) + 1 ≤ r₁.1 := by
          have := Fin.val_ne_of_ne hne
          omega
        rcases hne' with h | h
        · have hr : (r₁.1 : ℝ) + 1 ≤ (r₂.1 : ℝ) := by exact_mod_cast h
          nlinarith
        · have hr : (r₂.1 : ℝ) + 1 ≤ (r₁.1 : ℝ) := by exact_mod_cast h
          nlinarith
      have hnn := norm_nonneg (mkPoint2 (10 * (r₁.1 : ℝ) + 2 * (1 / 2)) 0 -
        mkPoint2 (10 * (r₂.1 : ℝ) + 2 * (1 / 2)) 0)
      nlinarith
    rcases le_total
        ‖(chainInstance k).centers i - ((chainInstance k).points r₁).pos (1 / 2)‖
        ‖(chainInstance k).centers i - ((chainInstance k).points r₂).pos (1 / 2)‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  -- Bound each station's squared radius from below by the number of points it covers.
  classical
  have hr'_cov : ∀ r : Fin k,
      ∃ i : Fin (2 * k),
        ‖(chainInstance k).centers i - ((chainInstance k).points r).pos (1 / 2)‖ ≤ (r' i : ℝ) := by
    intro r
    simpa only [KDCInstance.snapshot_centers, KDCInstance.snapshot_points] using
      (StaticDCInstance.covers_iff _ _).mp hr' r
  let σ : Fin k → Fin (2 * k) := fun r => Classical.choose (hr'_cov r)
  have hσ_cov : ∀ r : Fin k,
      ‖(chainInstance k).centers (σ r) - ((chainInstance k).points r).pos (1 / 2)‖ ≤
        (r' (σ r) : ℝ) := fun r => Classical.choose_spec (hr'_cov r)
  have hstation_lb : ∀ i : Fin (2 * k),
      ((Finset.univ.filter fun r : Fin k => σ r = i).card : ℝ) ≤ (r' i : ℝ) ^ 2 := by
    intro i
    let S := Finset.univ.filter fun r : Fin k => σ r = i
    change (S.card : ℝ) ≤ (r' i : ℝ) ^ 2
    by_cases h0 : S.card = 0
    · rw [h0, Nat.cast_zero]
      exact sq_nonneg _
    · by_cases h1 : S.card = 1
      · rw [h1, Nat.cast_one]
        obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
        have hrmem : r ∈ S := by rw [hr]; simp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hrmem
        have hle := hσ_cov r
        rw [hrmem] at hle
        have hge := hge_one i r
        nlinarith [NNReal.coe_nonneg (r' i)]
      · have hge2 : 2 ≤ S.card := by omega
        obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        -- Look at extreme indices `r_min` and `r_max` in `S`: span ≥ 10 * (S.card - 1),
        -- so `2 * r'(i) ≥ 10 * (S.card - 1)`, i.e., `r'(i) ≥ 5 * (S.card - 1) ≥ S.card`.
        have hneS : S.Nonempty := ⟨r₁, hr₁⟩
        obtain ⟨rmin, hrmin_mem, hrmin⟩ := Finset.exists_min_image S (fun r : Fin k => r.1) hneS
        obtain ⟨rmax, hrmax_mem, hrmax⟩ := Finset.exists_max_image S (fun r : Fin k => r.1) hneS
        have hmin_le_max : rmin.1 ≤ rmax.1 := hrmin rmax hrmax_mem
        have hcard_le : S.card ≤ rmax.1 - rmin.1 + 1 := by
          have hsub : S.image (fun r : Fin k => r.1) ⊆ Finset.Icc rmin.1 rmax.1 := by
            intro x hx
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_Icc.mpr ⟨hrmin r hr, hrmax r hr⟩
          have hcard_img := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at hcard_img
          omega
        have hspan : 10 * ((S.card : ℝ) - 1) ≤
            ‖((chainInstance k).points rmax).pos (1 / 2) -
              ((chainInstance k).points rmin).pos (1 / 2)‖ := by
          rw [chainInstance_point_pos, chainInstance_point_pos]
          have hdiff : (S.card : ℝ) - 1 ≤ (rmax.1 : ℝ) - (rmin.1 : ℝ) := by
            have : (S.card : ℤ) - 1 ≤ (rmax.1 : ℤ) - (rmin.1 : ℤ) := by omega
            exact_mod_cast this
          have hsq : (10 * ((S.card : ℝ) - 1)) ^ 2 ≤
              ‖mkPoint2 (10 * (rmax.1 : ℝ) + 2 * (1 / 2)) 0 -
                mkPoint2 (10 * (rmin.1 : ℝ) + 2 * (1 / 2)) 0‖ ^ 2 := by
            rw [norm_mkPoint2_sub_sq]
            have h0' : 0 ≤ (S.card : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hge2
              linarith
            nlinarith
          have hnn := norm_nonneg (mkPoint2 (10 * (rmax.1 : ℝ) + 2 * (1 / 2)) 0 -
            mkPoint2 (10 * (rmin.1 : ℝ) + 2 * (1 / 2)) 0)
          have h0' : 0 ≤ 10 * ((S.card : ℝ) - 1) := by
            have : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hge2
            linarith
          nlinarith
        have htri : ‖((chainInstance k).points rmax).pos (1 / 2) -
            ((chainInstance k).points rmin).pos (1 / 2)‖ ≤ 2 * (r' i : ℝ) := by
          have heq : ((chainInstance k).points rmax).pos (1 / 2) -
              ((chainInstance k).points rmin).pos (1 / 2) =
              ((chainInstance k).centers i - ((chainInstance k).points rmin).pos (1 / 2)) -
              ((chainInstance k).centers i - ((chainInstance k).points rmax).pos (1 / 2)) := by
            abel
          rw [heq]
          have h1' : ‖(chainInstance k).centers i -
              ((chainInstance k).points rmin).pos (1 / 2)‖ ≤ (r' i : ℝ) := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hrmin_mem
            simpa [hrmin_mem] using hσ_cov rmin
          have h2' : ‖(chainInstance k).centers i -
              ((chainInstance k).points rmax).pos (1 / 2)‖ ≤ (r' i : ℝ) := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hrmax_mem
            simpa [hrmax_mem] using hσ_cov rmax
          linarith [norm_sub_le
            ((chainInstance k).centers i - ((chainInstance k).points rmin).pos (1 / 2))
            ((chainInstance k).centers i - ((chainInstance k).points rmax).pos (1 / 2))]
        have hcard_ge2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hge2
        have hri : 5 * ((S.card : ℝ) - 1) ≤ (r' i : ℝ) := by linarith
        nlinarith [NNReal.coe_nonneg (r' i)]
  have hsum_cards :
      (∑ i : Fin (2 * k), ((Finset.univ.filter fun r : Fin k => σ r = i).card : ℝ)) = (k : ℝ) := by
    norm_cast
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := σ) (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin (2 * k))))
      (fun _ _ => Finset.mem_univ _)
    simpa using hpart.symm
  rw [← hsum_cards]
  exact Finset.sum_le_sum fun i _ => hstation_lb i

/-- There are exactly `2^k` distinct optimal blue/red assignments at `t = 1/2` in
`chainInstance k` (`main.tex:694`). -/
theorem chainInstance_half_optimal_count (k : ℕ) :
    Fintype.card (Fin k → Bool) = 2 ^ k ∧
      Function.Injective (chainChoice k) := by
  refine ⟨by simp, fun b₁ b₂ h => funext fun r => ?_⟩
  have hr := congrFun h r
  unfold chainChoice at hr
  cases h₁ : b₁ r <;> cases h₂ : b₂ r <;> simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hr
  · rfl
  · exfalso; have := congrArg Fin.val hr; dsimp at this; omega
  · exfalso; have := congrArg Fin.val hr; dsimp at this; omega
  · rfl

end Papers.arxiv_2603_05286
