module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Geller, Michal Misiurewicz, "Sparse
   metric spaces and sparse ends", arXiv:2606.12202, https://arxiv.org/abs/2606.12202. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12202.Defs
public import Papers.arxiv_2606_12202.Tryposity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# General Metric-Space Basepoint Independence and Remark 3.3 for Tryposity

This module proves general pseudometric-space theorems for Section 3 of
William Geller and Michał Misiurewicz, *Sparse metric spaces and sparse ends*
(`arXiv:2606.12202v1`), without any restriction to subspaces of $\mathbb{R}$:

* **Midpoint-bisection inequalities**: quantitative logarithmic-factor comparison bounds for
  `ballConvexityGap` under basepoint shifts (`ballConvexityGap_le_of_basepoint`) and under passing
  to an $A$-dense subspace (`ballConvexityGap_subtype_le_of_dense`,
  `ballConvexityGap_le_subtype_of_dense`, `ballConvexityGap_le_subtype_of_dense_basepoint`).
* **Basepoint independence** (`sparse.tex:549–550`): for any pseudometric space $X$ and any
  $x_1, x_2 \in X$, $\max(0, \underline{\tau}(x_1)) = \max(0, \underline{\tau}(x_2))$ and
  $\max(0, \overline{\tau}(x_1)) = \max(0, \overline{\tau}(x_2))$, with exact equality whenever
  the order is positive or $\gamma(\overline{B}(x_1, R)) \to \infty$.
* **Remark 3.3** (`\label{trypnbhd}`, `sparse.tex:601–605`): invariance of lower, upper, and exact
  tryposity orders at infinity when passing to any $A$-dense subspace $S' \subseteq X$ of an
  arbitrary pseudometric space $X$.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### Part A: Midpoint-Bisection Inequalities on General Pseudometric Spaces -/

section Bisection

variable {X : Type*} [PseudoMetricSpace X]

/-- Points at distance zero share the exact same ball convexity gap at every radius. -/
theorem ballConvexityGap_eq_of_dist_zero {x₀ x₁ : X} (h : dist x₀ x₁ = 0) (R : ℝ) :
    ballConvexityGap x₀ R = ballConvexityGap x₁ R := by
  have hball : Metric.closedBall x₀ R = Metric.closedBall x₁ R := by
    ext z
    simp only [Metric.mem_closedBall]
    have h1 : dist z x₀ ≤ dist z x₁ := by
      have htri := dist_triangle z x₁ x₀
      rw [dist_comm x₁ x₀, h, add_zero] at htri
      exact htri
    have h2 : dist z x₁ ≤ dist z x₀ := by
      have htri := dist_triangle z x₀ x₁
      rw [h, add_zero] at htri
      exact htri
    exact ⟨fun hz ↦ h2.trans hz, fun hz ↦ h1.trans hz⟩
  rw [ballConvexityGap_def, ballConvexityGap_def, hball]

private theorem exists_last_nat {P : ℕ → Prop} (h0 : P 0) :
    ∀ {N : ℕ}, ¬ P N → ∃ k : ℕ, P k ∧ ¬ P (k + 1)
  | 0, hN => (hN h0).elim
  | n + 1, hN => by
    by_cases hn : P n
    · exact ⟨n, hn, hN⟩
    · exact exists_last_nat h0 hn

private theorem exists_approx_midpoint_of_ballConvexityGap_lt {y₀ : X} {R₁ g : ℝ}
    (hg : ballConvexityGap y₀ R₁ < g) {a b : X}
    (ha : a ∈ Metric.closedBall y₀ R₁) (hb : b ∈ Metric.closedBall y₀ R₁) :
    ∃ m ∈ Metric.closedBall y₀ R₁, max (dist a m) (dist b m) ≤ (dist a b + g) / 2 := by
  let a' : Metric.closedBall y₀ R₁ := ⟨a, ha⟩
  let b' : Metric.closedBall y₀ R₁ := ⟨b, hb⟩
  have hld : leipodist a' b' < g := (leipodist_le_ballConvexityGap y₀ R₁ a' b').trans_lt hg
  rw [leipodist_def, hyperdist_def] at hld
  have hlt : sInf (hyperdistRadiusSet a' b') < (dist a b + g) / 2 := by
    have hd : dist a' b' = dist a b := rfl
    linarith
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt (hyperdistRadiusSet_nonempty a' b') hlt
  rcases mem_hyperdistRadiusSet_iff.mp hr with ⟨m, hma, hmb⟩
  rw [Metric.mem_closedBall] at hma hmb
  refine ⟨m.1, m.2, max_le ?_ ?_⟩
  · have h1 : dist a m.1 ≤ r := by rw [dist_comm]; exact hma
    exact h1.trans hrlt.le
  · have h2 : dist b m.1 ≤ r := by rw [dist_comm]; exact hmb
    exact h2.trans hrlt.le

/-- **Midpoint-bisection walk lemma**: in any subset $B \subseteq X$ admitting $g$-approximate
midpoints ($g > 0$), for any $x_0, z \in B$ with $d(x_0, z) \le T + D$ ($T \ge 0$, $D > 0$),
iterated bisection produces a point $w \in B$ inside $\overline{B}(x_0, T)$ satisfying
$d(w, z) \le 2 D + (2 \log_2(T / D + 1) + 3) g$. -/
theorem exists_closedBall_point_of_approx_midpoint {B : Set X} {x₀ z : X} {g T D : ℝ}
    (hx₀ : x₀ ∈ B) (hz : z ∈ B) (hg : 0 < g) (hT : 0 ≤ T) (hD : 0 < D)
    (hxz : dist x₀ z ≤ T + D)
    (hmid : ∀ a ∈ B, ∀ b ∈ B, ∃ m ∈ B, max (dist a m) (dist b m) ≤ (dist a b + g) / 2) :
    ∃ w ∈ B, dist w x₀ ≤ T ∧ dist w z ≤ 2 * D + (2 * Real.logb 2 (T / D + 1) + 3) * g := by
  classical
  let next : {p : X // p ∈ B} → {p : X // p ∈ B} := fun p ↦
    ⟨Classical.choose (hmid p.1 p.2 z hz), (Classical.choose_spec (hmid p.1 p.2 z hz)).1⟩
  let seq : ℕ → {p : X // p ∈ B} := Nat.rec ⟨x₀, hx₀⟩ (fun _ p ↦ next p)
  have hseq0 : (seq 0).1 = x₀ := rfl
  have hstep : ∀ k : ℕ,
      max (dist (seq k).1 (seq (k + 1)).1) (dist z (seq (k + 1)).1) ≤
        (dist (seq k).1 z + g) / 2 :=
    fun k ↦ (Classical.choose_spec (hmid (seq k).1 (seq k).2 z hz)).2
  have hdist_z : ∀ k : ℕ, dist (seq k).1 z ≤ (1 / 2 : ℝ) ^ k * dist x₀ z + g := by
    intro k
    induction k with
    | zero => rw [hseq0, pow_zero, one_mul]; linarith
    | succ k ih =>
      have h1 : dist (seq (k + 1)).1 z ≤ (dist (seq k).1 z + g) / 2 := by
        rw [dist_comm]; exact (le_max_right _ _).trans (hstep k)
      have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 := by rw [pow_succ]; ring
      rw [hpow]; linarith
  have hdist_x₀ : ∀ k : ℕ, dist x₀ (seq k).1 ≤ (1 - (1 / 2 : ℝ) ^ k) * dist x₀ z + k * g := by
    intro k
    induction k with
    | zero => rw [hseq0, dist_self, pow_zero, sub_self, zero_mul, Nat.cast_zero, zero_mul, add_zero]
    | succ k ih =>
      have htri := dist_triangle x₀ (seq k).1 (seq (k + 1)).1
      have h1 : dist (seq k).1 (seq (k + 1)).1 ≤ (dist (seq k).1 z + g) / 2 :=
        (le_max_left _ _).trans (hstep k)
      have h2 := hdist_z k
      have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 := by rw [pow_succ]; ring
      rw [hpow, Nat.cast_add, Nat.cast_one]
      linarith
  let P : ℕ → Prop := fun k ↦ D + (k : ℝ) * g ≤ (1 / 2 : ℝ) ^ k * (T + D)
  have hP0 : P 0 := by
    dsimp [P]; rw [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((T + D) / g)
  have hnotPN : ¬ P N := by
    dsimp [P]
    have hpow_le : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : (1 / 2 : ℝ) ^ N * (T + D) ≤ T + D := mul_le_of_le_one_left (by linarith) hpow_le
    have h2 : T + D < (N : ℝ) * g := (div_lt_iff₀ hg).mp hN
    linarith
  obtain ⟨k, hPk, hnotPk1⟩ := exists_last_nat hP0 hnotPN
  dsimp [P] at hPk hnotPk1
  push Not at hnotPk1
  refine ⟨(seq k).1, (seq k).2, ?_, ?_⟩
  · rw [dist_comm]
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hcoef : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := sub_nonneg.mpr hpow_le
    have h1 : (1 - (1 / 2 : ℝ) ^ k) * dist x₀ z ≤ (1 - (1 / 2 : ℝ) ^ k) * (T + D) :=
      mul_le_mul_of_nonneg_left hxz hcoef
    linarith [hdist_x₀ k]
  · have hpow_succ : (1 / 2 : ℝ) ^ (k + 1) * (T + D) = (1 / 2 : ℝ) ^ k * (T + D) / 2 := by
      rw [pow_succ]; ring
    rw [hpow_succ, Nat.cast_add, Nat.cast_one] at hnotPk1
    have hpow_lt : (1 / 2 : ℝ) ^ k * (T + D) < 2 * D + 2 * ((k : ℝ) + 1) * g := by linarith
    have hk_le : (k : ℝ) ≤ Real.logb 2 (T / D + 1) := by
      have hkg : 0 ≤ (k : ℝ) * g := mul_nonneg (Nat.cast_nonneg k) hg.le
      have hD_le : D ≤ (1 / 2 : ℝ) ^ k * (T + D) := by linarith
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hinv : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
      rw [hinv] at hD_le
      have h2k_le : (2 : ℝ) ^ k ≤ T / D + 1 := by
        have hmul : (2 : ℝ) ^ k * D ≤ T + D := by
          have := mul_le_mul_of_nonneg_left hD_le h2k_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ h2k_pos.ne', one_mul] at this
        have hEq : T / D + 1 = (T + D) / D := by field_simp [hD.ne']
        rw [hEq, le_div_iff₀ hD]
        exact hmul
      have hlog := Real.logb_le_logb_of_le one_lt_two h2k_pos h2k_le
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
      exact hlog
    have h1 : (1 / 2 : ℝ) ^ k * dist x₀ z ≤ (1 / 2 : ℝ) ^ k * (T + D) :=
      mul_le_mul_of_nonneg_left hxz (by positivity)
    have h2 : 2 * (k : ℝ) * g ≤ 2 * Real.logb 2 (T / D + 1) * g := by
      nlinarith
    linarith [hdist_z k]

private theorem le_of_forall_gt_linear {a c K g₀ : ℝ} (hK : 0 ≤ K)
    (h : ∀ g : ℝ, g₀ < g → a ≤ c + K * g) :
    a ≤ c + K * g₀ := by
  by_contra! hlt
  have hKpos : 0 < K + 1 := by linarith
  let ε : ℝ := (a - (c + K * g₀)) / (2 * (K + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
  have h1 := h (g₀ + ε) (by linarith)
  have h2 : K * ε ≤ (K + 1) * ε := by nlinarith
  have h3 : (K + 1) * ε = (a - (c + K * g₀)) / 2 := by
    dsimp [ε]; field_simp [hKpos.ne']
  linarith

/-- **Basepoint comparison for `ballConvexityGap`** on an arbitrary pseudometric space:
for any $x_0, x_1 \in X$ with $d(x_0, x_1) > 0$ and any $R > 0$,
$\gamma(\overline{B}(x_0, R)) \le 8 d(x_0, x_1) +
(4 \log_2(R / (2 d(x_0, x_1)) + 1) + 7) \gamma(\overline{B}(x_1, R + d(x_0, x_1)))$. -/
theorem ballConvexityGap_le_of_basepoint {x₀ x₁ : X} (hd : 0 < dist x₀ x₁) {R : ℝ}
    (hR : 0 < R) :
    ballConvexityGap x₀ R ≤
      8 * dist x₀ x₁ +
        (4 * Real.logb 2 (R / (2 * dist x₀ x₁) + 1) + 7) *
          ballConvexityGap x₁ (R + dist x₀ x₁) := by
  have hlog_nonneg : 0 ≤ Real.logb 2 (R / (2 * dist x₀ x₁) + 1) := by
    refine Real.logb_nonneg one_lt_two ?_
    have : 0 < R / (2 * dist x₀ x₁) := by positivity
    linarith
  refine le_of_forall_gt_linear (by linarith) fun g hg ↦ ?_
  have hg_pos : 0 < g := (ballConvexityGap_nonneg x₁ (by linarith)).trans_lt hg
  rw [ballConvexityGap_def, convexityGap_def]
  let p : Metric.closedBall x₀ R := ⟨x₀, Metric.mem_closedBall_self hR.le⟩
  refine csSup_le ⟨0, p, p, (leipodist_self p).symm⟩ fun t ht ↦ ?_
  rcases ht with ⟨u, v, rfl⟩
  have hx₀B : x₀ ∈ Metric.closedBall x₁ (R + dist x₀ x₁) := by
    rw [Metric.mem_closedBall]; linarith
  have huB : (u : X) ∈ Metric.closedBall x₁ (R + dist x₀ x₁) := by
    rw [Metric.mem_closedBall]
    have huR : dist (u : X) x₀ ≤ R := Metric.mem_closedBall.mp u.2
    linarith [dist_triangle (u : X) x₀ x₁]
  have hvB : (v : X) ∈ Metric.closedBall x₁ (R + dist x₀ x₁) := by
    rw [Metric.mem_closedBall]
    have hvR : dist (v : X) x₀ ≤ R := Metric.mem_closedBall.mp v.2
    linarith [dist_triangle (v : X) x₀ x₁]
  obtain ⟨z, hzB, hzmid⟩ := exists_approx_midpoint_of_ballConvexityGap_lt hg huB hvB
  have hxz : dist x₀ z ≤ R + 2 * dist x₀ x₁ := by
    have hz1 : dist z x₁ ≤ R + dist x₀ x₁ := Metric.mem_closedBall.mp hzB
    rw [dist_comm] at hz1
    linarith [dist_triangle x₀ x₁ z]
  obtain ⟨w, _, hwR, hwz⟩ := exists_closedBall_point_of_approx_midpoint hx₀B hzB hg_pos hR.le
    (by positivity : 0 < 2 * dist x₀ x₁) hxz
    (fun a ha b hb ↦ exists_approx_midpoint_of_ballConvexityGap_lt hg ha hb)
  let w' : Metric.closedBall x₀ R := ⟨w, Metric.mem_closedBall.mpr hwR⟩
  have hld := leipodist_le_of_point u v w'
  have hduw : dist u w' ≤ dist (u : X) z + dist w z := by
    change dist (u : X) w ≤ dist (u : X) z + dist w z
    rw [dist_comm w z]; exact dist_triangle (u : X) z w
  have hdvw : dist v w' ≤ dist (v : X) z + dist w z := by
    change dist (v : X) w ≤ dist (v : X) z + dist w z
    rw [dist_comm w z]; exact dist_triangle (v : X) z w
  have hmax : max (dist u w') (dist v w') ≤ max (dist (u : X) z) (dist (v : X) z) + dist w z :=
    max_le (hduw.trans (add_le_add_left (le_max_left _ _) _))
      (hdvw.trans (add_le_add_left (le_max_right _ _) _))
  have huv_eq : dist u v = dist (u : X) (v : X) := rfl
  linarith

/-- If $S' \subseteq X$ is $0$-dense in a pseudometric space $X$, then every closed ball in $S'$
has the exact same convexity gap as the corresponding closed ball in $X$. -/
theorem ballConvexityGap_subtype_eq_of_dist_zero_dense {S' : Set X}
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ 0) (x₀ : S') (R : ℝ) :
    ballConvexityGap x₀ R = ballConvexityGap (x₀ : X) R := by
  have hdist_eq : ∀ a b c : X, dist b c = 0 → dist a b = dist a c := fun a b c hbc ↦
    le_antisymm (by linarith [dist_triangle a c b, dist_comm b c])
      (by linarith [dist_triangle a b c])
  have hrad : ∀ (u v : Metric.closedBall x₀ R) (x y : Metric.closedBall (x₀ : X) R),
      dist (u : X) (x : X) = 0 → dist (v : X) (y : X) = 0 →
      hyperdistRadiusSet u v = hyperdistRadiusSet x y := by
    intro u v x y hux hvy
    ext r
    simp only [mem_hyperdistRadiusSet_iff]
    constructor
    · rintro ⟨z, hzu, hzv⟩
      rw [Metric.mem_closedBall] at hzu hzv
      refine ⟨⟨(z : X), Metric.mem_closedBall.mpr (Metric.mem_closedBall.mp z.2)⟩, ?_, ?_⟩
      · rw [Metric.mem_closedBall]
        change dist (z : X) (x : X) ≤ r
        rw [← hdist_eq (z : X) (u : X) (x : X) hux]; exact hzu
      · rw [Metric.mem_closedBall]
        change dist (z : X) (y : X) ≤ r
        rw [← hdist_eq (z : X) (v : X) (y : X) hvy]; exact hzv
    · rintro ⟨z, hzx, hzy⟩
      rw [Metric.mem_closedBall] at hzx hzy
      obtain ⟨w, hwS, hzw⟩ := hA z.1
      have hzw0 : dist z.1 w = 0 := le_antisymm hzw dist_nonneg
      have hwR : dist w (x₀ : X) ≤ R := by
        rw [dist_comm, ← hdist_eq (x₀ : X) z.1 w hzw0, dist_comm]
        exact Metric.mem_closedBall.mp z.2
      refine ⟨⟨⟨w, hwS⟩, Metric.mem_closedBall.mpr hwR⟩, ?_, ?_⟩
      · rw [Metric.mem_closedBall]
        change dist w (u : X) ≤ r
        rw [dist_comm, ← hdist_eq (u : X) z.1 w hzw0, dist_comm,
          hdist_eq z.1 (u : X) (x : X) hux]
        exact hzx
      · rw [Metric.mem_closedBall]
        change dist w (v : X) ≤ r
        rw [dist_comm, ← hdist_eq (v : X) z.1 w hzw0, dist_comm,
          hdist_eq z.1 (v : X) (y : X) hvy]
        exact hzy
  have hld_eq : ∀ (u v : Metric.closedBall x₀ R) (x y : Metric.closedBall (x₀ : X) R),
      dist (u : X) (x : X) = 0 → dist (v : X) (y : X) = 0 →
      leipodist u v = leipodist x y := by
    intro u v x y hux hvy
    rw [leipodist_def, leipodist_def, hyperdist_def, hyperdist_def, hrad u v x y hux hvy]
    have hduv : dist u v = dist x y := by
      change dist (u : X) (v : X) = dist (x : X) (y : X)
      rw [hdist_eq (u : X) (v : X) (y : X) hvy, dist_comm,
        hdist_eq (y : X) (u : X) (x : X) hux, dist_comm]
    rw [hduv]
  rw [ballConvexityGap_def, ballConvexityGap_def, convexityGap_def, convexityGap_def]
  congr 1
  ext t
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨⟨(u : X), Metric.mem_closedBall.mpr (Metric.mem_closedBall.mp u.2)⟩,
      ⟨(v : X), Metric.mem_closedBall.mpr (Metric.mem_closedBall.mp v.2)⟩,
      hld_eq u v _ _ (dist_self _) (dist_self _)⟩
  · rintro ⟨x, y, rfl⟩
    obtain ⟨ux, huxS, hux⟩ := hA x.1
    obtain ⟨vy, hvyS, hvy⟩ := hA y.1
    have hux0 : dist ux x.1 = 0 := by rw [dist_comm]; exact le_antisymm hux dist_nonneg
    have hvy0 : dist vy y.1 = 0 := by rw [dist_comm]; exact le_antisymm hvy dist_nonneg
    have huxR : dist ux (x₀ : X) ≤ R := by
      rw [dist_comm, hdist_eq (x₀ : X) ux x.1 hux0, dist_comm]
      exact Metric.mem_closedBall.mp x.2
    have hvyR : dist vy (x₀ : X) ≤ R := by
      rw [dist_comm, hdist_eq (x₀ : X) vy y.1 hvy0, dist_comm]
      exact Metric.mem_closedBall.mp y.2
    exact ⟨⟨⟨ux, huxS⟩, Metric.mem_closedBall.mpr huxR⟩,
      ⟨⟨vy, hvyS⟩, Metric.mem_closedBall.mpr hvyR⟩, (hld_eq _ _ x y hux0 hvy0).symm⟩

/-- Upper comparison for an $A$-dense subspace $S' \subseteq X$ ($A > 0$, $R \ge A$):
$\gamma_{S'}(\overline{B}_{S'}(x_0, R)) \le 6 A + (4 \log_2(R / A) + 7)
\gamma_X(\overline{B}_X(x_0, R))$. -/
theorem ballConvexityGap_subtype_le_of_dense {S' : Set X} {A : ℝ} (hApos : 0 < A)
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ A) (x₀ : S') {R : ℝ} (hAR : A ≤ R) :
    ballConvexityGap x₀ R ≤
      6 * A + (4 * Real.logb 2 (R / A) + 7) * ballConvexityGap (x₀ : X) R := by
  have hR0 : 0 ≤ R := hApos.le.trans hAR
  have hlog_nonneg : 0 ≤ Real.logb 2 (R / A) :=
    Real.logb_nonneg one_lt_two ((one_le_div hApos).mpr hAR)
  refine le_of_forall_gt_linear (by linarith) fun g hg ↦ ?_
  have hg_pos : 0 < g := (ballConvexityGap_nonneg (x₀ : X) hR0).trans_lt hg
  rw [ballConvexityGap_def, convexityGap_def]
  let p : Metric.closedBall x₀ R := ⟨x₀, Metric.mem_closedBall_self hR0⟩
  refine csSup_le ⟨0, p, p, (leipodist_self p).symm⟩ fun t ht ↦ ?_
  rcases ht with ⟨u, v, rfl⟩
  have hx₀B : (x₀ : X) ∈ Metric.closedBall (x₀ : X) R := Metric.mem_closedBall_self hR0
  have huB : (u : X) ∈ Metric.closedBall (x₀ : X) R := Metric.mem_closedBall.mp u.2
  have hvB : (v : X) ∈ Metric.closedBall (x₀ : X) R := Metric.mem_closedBall.mp v.2
  obtain ⟨z, hzB, hzmid⟩ := exists_approx_midpoint_of_ballConvexityGap_lt hg huB hvB
  have hxz : dist (x₀ : X) z ≤ (R - A) + A := by
    rw [sub_add_cancel, dist_comm]; exact Metric.mem_closedBall.mp hzB
  obtain ⟨w, _, hwT, hwz⟩ := exists_closedBall_point_of_approx_midpoint hx₀B hzB hg_pos
    (sub_nonneg.mpr hAR) hApos hxz
    (fun a ha b hb ↦ exists_approx_midpoint_of_ballConvexityGap_lt hg ha hb)
  have hdiv_eq : (R - A) / A + 1 = R / A := by field_simp [hApos.ne']; ring
  rw [hdiv_eq] at hwz
  obtain ⟨w', hw'S, hww'⟩ := hA w
  have hw'R : dist w' (x₀ : X) ≤ R := by
    rw [dist_comm w w'] at hww'
    linarith [dist_triangle w' w (x₀ : X)]
  let w'' : Metric.closedBall x₀ R := ⟨⟨w', hw'S⟩, Metric.mem_closedBall.mpr hw'R⟩
  have hw'z : dist w' z ≤ dist w z + A := by
    rw [dist_comm w w'] at hww'
    linarith [dist_triangle w' w z]
  have hduw : dist u w'' ≤ dist (u : X) z + dist w' z := by
    change dist (u : X) w' ≤ dist (u : X) z + dist w' z
    rw [dist_comm w' z]; exact dist_triangle (u : X) z w'
  have hdvw : dist v w'' ≤ dist (v : X) z + dist w' z := by
    change dist (v : X) w' ≤ dist (v : X) z + dist w' z
    rw [dist_comm w' z]; exact dist_triangle (v : X) z w'
  have hmax : max (dist u w'') (dist v w'') ≤
      max (dist (u : X) z) (dist (v : X) z) + dist w' z :=
    max_le (hduw.trans (add_le_add_left (le_max_left _ _) _))
      (hdvw.trans (add_le_add_left (le_max_right _ _) _))
  have hld := leipodist_le_of_point u v w''
  have huv_eq : dist u v = dist (u : X) (v : X) := rfl
  linarith

/-- Lower comparison for an $A$-dense subspace $S' \subseteq X$ ($A > 0$, $R \ge 0$):
$\gamma_X(\overline{B}_X(x_0, R)) \le 8 A + (4 \log_2(R / A + 1) + 7)
\gamma_{S'}(\overline{B}_{S'}(x_0, R + A))$. -/
theorem ballConvexityGap_le_subtype_of_dense {S' : Set X} {A : ℝ} (hApos : 0 < A)
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ A) (x₀ : S') {R : ℝ} (hR : 0 ≤ R) :
    ballConvexityGap (x₀ : X) R ≤
      8 * A + (4 * Real.logb 2 (R / A + 1) + 7) * ballConvexityGap x₀ (R + A) := by
  have hlog_nonneg : 0 ≤ Real.logb 2 (R / A + 1) :=
    Real.logb_nonneg one_lt_two (by have : 0 ≤ R / A := div_nonneg hR hApos.le; linarith)
  refine le_of_forall_gt_linear (by linarith) fun g hg ↦ ?_
  have hg_pos : 0 < g := (ballConvexityGap_nonneg x₀ (by linarith)).trans_lt hg
  rw [ballConvexityGap_def, convexityGap_def]
  let p : Metric.closedBall (x₀ : X) R := ⟨(x₀ : X), Metric.mem_closedBall_self hR⟩
  refine csSup_le ⟨0, p, p, (leipodist_self p).symm⟩ fun t ht ↦ ?_
  rcases ht with ⟨x, y, rfl⟩
  obtain ⟨x', hx'S, hxx'⟩ := hA x.1
  obtain ⟨y', hy'S, hyy'⟩ := hA y.1
  let x's : S' := ⟨x', hx'S⟩
  let y's : S' := ⟨y', hy'S⟩
  have hx₀B : x₀ ∈ Metric.closedBall x₀ (R + A) := Metric.mem_closedBall_self (by linarith)
  have hx'B : x's ∈ Metric.closedBall x₀ (R + A) := by
    rw [Metric.mem_closedBall]
    change dist x' (x₀ : X) ≤ R + A
    rw [dist_comm x.1 x'] at hxx'
    have hxR : dist x.1 (x₀ : X) ≤ R := Metric.mem_closedBall.mp x.2
    linarith [dist_triangle x' x.1 (x₀ : X)]
  have hy'B : y's ∈ Metric.closedBall x₀ (R + A) := by
    rw [Metric.mem_closedBall]
    change dist y' (x₀ : X) ≤ R + A
    rw [dist_comm y.1 y'] at hyy'
    have hyR : dist y.1 (x₀ : X) ≤ R := Metric.mem_closedBall.mp y.2
    linarith [dist_triangle y' y.1 (x₀ : X)]
  obtain ⟨z', hz'B, hz'mid⟩ := exists_approx_midpoint_of_ballConvexityGap_lt hg hx'B hy'B
  have hxz' : dist x₀ z' ≤ R + A := by
    rw [dist_comm]; exact Metric.mem_closedBall.mp hz'B
  obtain ⟨w', _, hw'R, hw'z'⟩ := exists_closedBall_point_of_approx_midpoint hx₀B hz'B hg_pos
    hR hApos hxz' (fun a ha b hb ↦ exists_approx_midpoint_of_ballConvexityGap_lt hg ha hb)
  let w : Metric.closedBall (x₀ : X) R := ⟨(w' : X), Metric.mem_closedBall.mpr hw'R⟩
  have hdxw : dist x w ≤ A + dist x's z' + dist w' z' := by
    change dist x.1 (w' : X) ≤ A + dist x' (z' : X) + dist (w' : X) (z' : X)
    have h1 := dist_triangle x.1 x' (w' : X)
    have h2 := dist_triangle x' (z' : X) (w' : X)
    rw [dist_comm (z' : X) (w' : X)] at h2
    linarith
  have hdyw : dist y w ≤ A + dist y's z' + dist w' z' := by
    change dist y.1 (w' : X) ≤ A + dist y' (z' : X) + dist (w' : X) (z' : X)
    have h1 := dist_triangle y.1 y' (w' : X)
    have h2 := dist_triangle y' (z' : X) (w' : X)
    rw [dist_comm (z' : X) (w' : X)] at h2
    linarith
  have hdx'y' : dist x's y's ≤ dist x y + 2 * A := by
    change dist x' y' ≤ dist x.1 y.1 + 2 * A
    have h1 := dist_triangle x' x.1 y'
    have h2 := dist_triangle x.1 y.1 y'
    rw [dist_comm x.1 x'] at hxx'
    linarith
  have hmax : max (dist x w) (dist y w) ≤
      A + max (dist x's z') (dist y's z') + dist w' z' :=
    max_le (by linarith [le_max_left (dist x's z') (dist y's z')])
      (by linarith [le_max_right (dist x's z') (dist y's z')])
  have hld := leipodist_le_of_point x y w
  linarith

/-- Combined single-bisection comparison from any basepoint $x_0 \in X$ to any basepoint
$x'_0 \in S'$ of an $A$-dense subspace $S' \subseteq X$ (when $3 A + 2 d(x_0, x'_0) > 0$ and
$R \ge A$), avoiding any logarithmic growth in the additive term. -/
theorem ballConvexityGap_le_subtype_of_dense_basepoint {S' : Set X} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ A) (x'₀ : S') (x₀ : X)
    (hD : 0 < 3 * A + 2 * dist x₀ (x'₀ : X)) {R : ℝ} (hAR : A ≤ R) :
    ballConvexityGap x₀ R ≤
      (16 * A + 8 * dist x₀ (x'₀ : X)) +
        (4 * Real.logb 2 ((R - A) / (3 * A + 2 * dist x₀ (x'₀ : X)) + 1) + 7) *
          ballConvexityGap x'₀ (R + A + dist x₀ (x'₀ : X)) := by
  set d := dist x₀ (x'₀ : X)
  set D := 3 * A + 2 * d
  have hd0 : 0 ≤ d := dist_nonneg
  have hR0 : 0 ≤ R := hA0.trans hAR
  have hT0 : 0 ≤ R - A := sub_nonneg.mpr hAR
  have hlog_nonneg : 0 ≤ Real.logb 2 ((R - A) / D + 1) :=
    Real.logb_nonneg one_lt_two (by have : 0 ≤ (R - A) / D := div_nonneg hT0 hD.le; linarith)
  refine le_of_forall_gt_linear (by linarith) fun g hg ↦ ?_
  have hg_pos : 0 < g := (ballConvexityGap_nonneg x'₀ (by linarith)).trans_lt hg
  rw [ballConvexityGap_def, convexityGap_def]
  let p : Metric.closedBall x₀ R := ⟨x₀, Metric.mem_closedBall_self hR0⟩
  refine csSup_le ⟨0, p, p, (leipodist_self p).symm⟩ fun t ht ↦ ?_
  rcases ht with ⟨x, y, rfl⟩
  obtain ⟨x₀', hx₀'S, hx₀x₀'⟩ := hA x₀
  obtain ⟨x', hx'S, hxx'⟩ := hA x.1
  obtain ⟨y', hy'S, hyy'⟩ := hA y.1
  let x₀'s : S' := ⟨x₀', hx₀'S⟩
  let x's : S' := ⟨x', hx'S⟩
  let y's : S' := ⟨y', hy'S⟩
  have hx₀'B : x₀'s ∈ Metric.closedBall x'₀ (R + A + d) := by
    rw [Metric.mem_closedBall]
    change dist x₀' (x'₀ : X) ≤ R + A + d
    rw [dist_comm x₀ x₀'] at hx₀x₀'
    linarith [dist_triangle x₀' x₀ (x'₀ : X)]
  have hx'B : x's ∈ Metric.closedBall x'₀ (R + A + d) := by
    rw [Metric.mem_closedBall]
    change dist x' (x'₀ : X) ≤ R + A + d
    rw [dist_comm x.1 x'] at hxx'
    have hxR : dist x.1 x₀ ≤ R := Metric.mem_closedBall.mp x.2
    linarith [dist_triangle x' x.1 (x'₀ : X), dist_triangle x.1 x₀ (x'₀ : X)]
  have hy'B : y's ∈ Metric.closedBall x'₀ (R + A + d) := by
    rw [Metric.mem_closedBall]
    change dist y' (x'₀ : X) ≤ R + A + d
    rw [dist_comm y.1 y'] at hyy'
    have hyR : dist y.1 x₀ ≤ R := Metric.mem_closedBall.mp y.2
    linarith [dist_triangle y' y.1 (x'₀ : X), dist_triangle y.1 x₀ (x'₀ : X)]
  obtain ⟨z', hz'B, hz'mid⟩ := exists_approx_midpoint_of_ballConvexityGap_lt hg hx'B hy'B
  have hxz' : dist x₀'s z' ≤ (R - A) + D := by
    have hz'1 : dist z' x'₀ ≤ R + A + d := Metric.mem_closedBall.mp hz'B
    have hx₀'1 : dist x₀' (x'₀ : X) ≤ A + d := by
      rw [dist_comm x₀ x₀'] at hx₀x₀'
      linarith [dist_triangle x₀' x₀ (x'₀ : X)]
    have htri : dist x₀'s z' ≤ dist x₀'s x'₀ + dist x'₀ z' := dist_triangle x₀'s x'₀ z'
    rw [dist_comm x'₀ z'] at htri
    change dist x₀' (x'₀ : X) ≤ A + d at hx₀'1
    have hEq : dist x₀'s x'₀ = dist x₀' (x'₀ : X) := rfl
    dsimp [D]; linarith
  obtain ⟨w', _, hw'T, hw'z'⟩ := exists_closedBall_point_of_approx_midpoint hx₀'B hz'B hg_pos
    hT0 hD hxz' (fun a ha b hb ↦ exists_approx_midpoint_of_ballConvexityGap_lt hg ha hb)
  have hwR : dist (w' : X) x₀ ≤ R := by
    have htri := dist_triangle (w' : X) x₀' x₀
    rw [dist_comm x₀ x₀'] at hx₀x₀'
    have hEq : dist (w' : X) x₀' = dist w' x₀'s := rfl
    linarith
  let w : Metric.closedBall x₀ R := ⟨(w' : X), Metric.mem_closedBall.mpr hwR⟩
  have hdxw : dist x w ≤ A + dist x's z' + dist w' z' := by
    change dist x.1 (w' : X) ≤ A + dist x' (z' : X) + dist (w' : X) (z' : X)
    have h1 := dist_triangle x.1 x' (w' : X)
    have h2 := dist_triangle x' (z' : X) (w' : X)
    rw [dist_comm (z' : X) (w' : X)] at h2
    linarith
  have hdyw : dist y w ≤ A + dist y's z' + dist w' z' := by
    change dist y.1 (w' : X) ≤ A + dist y' (z' : X) + dist (w' : X) (z' : X)
    have h1 := dist_triangle y.1 y' (w' : X)
    have h2 := dist_triangle y' (z' : X) (w' : X)
    rw [dist_comm (z' : X) (w' : X)] at h2
    linarith
  have hdx'y' : dist x's y's ≤ dist x y + 2 * A := by
    change dist x' y' ≤ dist x.1 y.1 + 2 * A
    have h1 := dist_triangle x' x.1 y'
    have h2 := dist_triangle x.1 y.1 y'
    rw [dist_comm x.1 x'] at hxx'
    linarith
  have hmax : max (dist x w) (dist y w) ≤
      A + max (dist x's z') (dist y's z') + dist w' z' :=
    max_le (by linarith [le_max_left (dist x's z') (dist y's z')])
      (by linarith [le_max_right (dist x's z') (dist y's z')])
  have hld := leipodist_le_of_point x y w
  dsimp [D] at hw'z'
  linarith

end Bisection

/-! ### Part B: Logarithmic-Factor Asymptotics, Basepoint Independence, and Remark 3.3 -/

section Asymptotics

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private theorem log_max_one_div_eq {g R : ℝ} (hg : 0 ≤ g) (hR : 1 < R) :
    Real.log (max 1 g) / Real.log R = max 0 (Real.log g / Real.log R) := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  rcases le_or_gt g 1 with hle | hgt
  · rw [max_eq_left hle, Real.log_one, zero_div]
    symm
    refine max_eq_left ?_
    rcases eq_or_lt_of_le hg with rfl | hpos
    · rw [Real.log_zero, zero_div]
    · exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos.le hle) hlogR.le
  · rw [max_eq_right hgt.le]
    symm
    exact max_eq_right (div_nonneg (Real.log_nonneg hgt.le) hlogR.le)

private theorem max_zero_limsup_ereal (f : ℝ → ℝ) :
    max (0 : EReal) (limsup (fun R : ℝ ↦ (f R : EReal)) atTop) =
      limsup (fun R : ℝ ↦ ((max 0 (f R) : ℝ) : EReal)) atTop := by
  apply le_antisymm
  · refine max_le ?_ ?_
    · rw [← limsup_const (f := (atTop : Filter ℝ)) (b := (0 : EReal))]
      exact limsup_le_limsup (Eventually.of_forall fun R ↦ by exact_mod_cast le_max_left 0 (f R))
    · exact limsup_le_limsup (Eventually.of_forall fun R ↦ by exact_mod_cast le_max_right 0 (f R))
  · rw [limsup_le_iff]
    intro c hc
    have h0c : (0 : EReal) < c := (le_max_left _ _).trans_lt hc
    have hfc : limsup (fun R : ℝ ↦ (f R : EReal)) atTop < c := (le_max_right _ _).trans_lt hc
    filter_upwards [eventually_lt_of_limsup_lt hfc] with R hR
    have hEq : ((max 0 (f R) : ℝ) : EReal) = max (0 : EReal) (f R : EReal) := by
      rcases le_total 0 (f R) with h | h
      · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
      · rw [max_eq_left h, max_eq_left (by exact_mod_cast h), EReal.coe_zero]
    rw [hEq]
    exact max_lt h0c hR

private theorem max_zero_liminf_ereal (f : ℝ → ℝ) :
    max (0 : EReal) (liminf (fun R : ℝ ↦ (f R : EReal)) atTop) =
      liminf (fun R : ℝ ↦ ((max 0 (f R) : ℝ) : EReal)) atTop := by
  apply le_antisymm
  · refine max_le ?_ ?_
    · rw [← liminf_const (f := (atTop : Filter ℝ)) (b := (0 : EReal))]
      exact liminf_le_liminf (Eventually.of_forall fun R ↦ by exact_mod_cast le_max_left 0 (f R))
    · exact liminf_le_liminf (Eventually.of_forall fun R ↦ by exact_mod_cast le_max_right 0 (f R))
  · by_contra! hlt
    obtain ⟨c, hca, hcb⟩ := exists_between hlt
    have h0c : (0 : EReal) < c := (le_max_left _ _).trans_lt hca
    have hfc : liminf (fun R : ℝ ↦ (f R : EReal)) atTop < c := (le_max_right _ _).trans_lt hca
    have hfreq : ∃ᶠ R in atTop, (f R : EReal) < c :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hfc
    have hev : ∀ᶠ R in atTop, c < ((max 0 (f R) : ℝ) : EReal) := eventually_lt_of_lt_liminf hcb
    obtain ⟨R, hR1, hR2⟩ := (hfreq.and_eventually hev).exists
    have hEq : ((max 0 (f R) : ℝ) : EReal) = max (0 : EReal) (f R : EReal) := by
      rcases le_total 0 (f R) with h | h
      · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
      · rw [max_eq_left h, max_eq_left (by exact_mod_cast h), EReal.coe_zero]
    rw [hEq] at hR2
    exact not_lt_of_gt hR2 (max_lt h0c hR1)

private theorem eventually_log_polylog_div_log_le {C_add C₁ C₂ C₃ C₄ : ℝ}
    (hCadd : 0 ≤ C_add) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 < C₄)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop,
      Real.log (C_add + C₁ * Real.logb 2 (C₂ * R + C₃) + C₄ + 1) / Real.log R ≤ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := max (C₂ + C₃) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  let K : ℝ := C_add + C₄ + 1 + C₁ * (Real.log M + 1) / Real.log 2
  have hKpos : 0 < K := by
    have h1 : 0 ≤ Real.log M := Real.log_nonneg hM1
    have h2 : 0 ≤ C₁ * (Real.log M + 1) / Real.log 2 := by positivity
    dsimp [K]; linarith
  let δ : ℝ := ε / (2 * K)
  have hδpos : 0 < δ := div_pos hε (by linarith)
  let R₀ : ℝ := max (max (Real.exp 1) (1 / C₂)) (Real.exp (2 * |Real.log δ| / ε + 1))
  filter_upwards [eventually_ge_atTop R₀] with R hR
  have hR_exp1 : Real.exp 1 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR_C2 : 1 / C₂ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hR_δ : Real.exp (2 * |Real.log δ| / ε + 1) ≤ R := (le_max_right _ _).trans hR
  have h1_lt_exp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hR1 : 1 < R := h1_lt_exp1.trans_le hR_exp1
  have hRpos : 0 < R := zero_lt_one.trans hR1
  have hlogR1 : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hR_exp1
  have hlogRpos : 0 < Real.log R := zero_lt_one.trans_le hlogR1
  have hC2R1 : 1 ≤ C₂ * R + C₃ := by
    have h1 : 1 ≤ C₂ * R := by
      have := mul_le_mul_of_nonneg_left hR_C2 hC₂.le
      rwa [mul_one_div_cancel hC₂.ne'] at this
    linarith
  have hC2R_le : C₂ * R + C₃ ≤ M * R := by
    have h1 : C₂ + C₃ ≤ M := le_max_left _ _
    have h2 : C₃ ≤ C₃ * R := le_mul_of_one_le_right hC₃ hR1.le
    nlinarith
  have hlog_C2R : Real.log (C₂ * R + C₃) ≤ (Real.log M + 1) * Real.log R := by
    have h1 : Real.log (C₂ * R + C₃) ≤ Real.log (M * R) :=
      Real.log_le_log (zero_lt_one.trans_le hC2R1) hC2R_le
    rw [Real.log_mul hMpos.ne' hRpos.ne'] at h1
    have hMlog : 0 ≤ Real.log M := Real.log_nonneg hM1
    nlinarith
  let y : ℝ := C_add + C₁ * Real.logb 2 (C₂ * R + C₃) + C₄ + 1
  have hy_pos : 0 < y := by
    have hlb : 0 ≤ Real.logb 2 (C₂ * R + C₃) := Real.logb_nonneg one_lt_two hC2R1
    dsimp [y]; nlinarith
  have hy_le : y ≤ K * Real.log R := by
    have hlb_le : Real.logb 2 (C₂ * R + C₃) ≤ (Real.log M + 1) / Real.log 2 * Real.log R := by
      rw [Real.logb]
      have := div_le_div_of_nonneg_right hlog_C2R hlog2.le
      linarith [show (Real.log M + 1) * Real.log R / Real.log 2 =
        (Real.log M + 1) / Real.log 2 * Real.log R by ring]
    have hC1_le : C₁ * Real.logb 2 (C₂ * R + C₃) ≤
        C₁ * (Real.log M + 1) / Real.log 2 * Real.log R := by
      have := mul_le_mul_of_nonneg_left hlb_le hC₁
      linarith [show C₁ * ((Real.log M + 1) / Real.log 2 * Real.log R) =
        C₁ * (Real.log M + 1) / Real.log 2 * Real.log R by ring]
    dsimp [y, K]; nlinarith
  have hlogy : Real.log y ≤ δ * y - Real.log δ := by
    have hmul : Real.log (δ * y) = Real.log δ + Real.log y := Real.log_mul hδpos.ne' hy_pos.ne'
    have hle := Real.log_le_sub_one_of_pos (mul_pos hδpos hy_pos)
    linarith
  have hδy : δ * y ≤ (ε / 2) * Real.log R := by
    have h1 := mul_le_mul_of_nonneg_left hy_le hδpos.le
    have h2 : δ * (K * Real.log R) = (ε / 2) * Real.log R := by
      dsimp [δ]; field_simp [hKpos.ne']
    linarith
  have hlogR_δ : 2 * |Real.log δ| / ε ≤ Real.log R := by
    have h1 : 2 * |Real.log δ| / ε + 1 ≤ Real.log R := by
      rw [← Real.log_exp (2 * |Real.log δ| / ε + 1)]
      exact Real.log_le_log (Real.exp_pos _) hR_δ
    linarith
  have hneg_δ : -Real.log δ ≤ (ε / 2) * Real.log R := by
    have h1 := (div_le_iff₀ hε).mp hlogR_δ
    have h2 : -Real.log δ ≤ |Real.log δ| := neg_le_abs (Real.log δ)
    linarith
  rw [div_le_iff₀ hlogRpos]
  linarith

private theorem eventually_max_zero_tryposityRatio_le_of_log_bound
    {x₀ : X} {y₀ : Y} {C_add C₁ C₂ C₃ C₄ B : ℝ}
    (hCadd : 0 ≤ C_add) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hC₄ : 0 < C₄) (hB : 0 ≤ B)
    (hle : ∀ᶠ R in atTop,
      ballConvexityGap y₀ R ≤
        C_add + (C₁ * Real.logb 2 (C₂ * R + C₃) + C₄) * ballConvexityGap x₀ (R + B))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop,
      max 0 (tryposityRatio y₀ R) ≤
        (1 + ε) * max 0 (tryposityRatio x₀ (R + B)) + ε := by
  let R₁ : ℝ := max (max 2 B) (max (1 / C₂) (Real.exp (Real.log 2 / ε + 1)))
  filter_upwards [eventually_ge_atTop R₁, hle,
    eventually_log_polylog_div_log_le hCadd hC₁ hC₂ hC₃ hC₄ hε] with R hR hbound hlog_poly
  have hR2 : 2 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hRB : B ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hRC2 : 1 / C₂ ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRexp : Real.exp (Real.log 2 / ε + 1) ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hR1 : 1 < R := by linarith
  have hRpos : 0 < R := zero_lt_one.trans hR1
  have hRB1 : 1 < R + B := by linarith
  have hRBpos : 0 < R + B := zero_lt_one.trans hRB1
  have hlogRpos : 0 < Real.log R := Real.log_pos hR1
  have hlogRBpos : 0 < Real.log (R + B) := Real.log_pos hRB1
  have hC2R1 : 1 ≤ C₂ * R + C₃ := by
    have h1 : 1 ≤ C₂ * R := by
      have := mul_le_mul_of_nonneg_left hRC2 hC₂.le
      rwa [mul_one_div_cancel hC₂.ne'] at this
    linarith
  have hlb0 : 0 ≤ Real.logb 2 (C₂ * R + C₃) := Real.logb_nonneg one_lt_two hC2R1
  let M : ℝ := C_add + C₁ * Real.logb 2 (C₂ * R + C₃) + C₄ + 1
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hgy0 : 0 ≤ ballConvexityGap y₀ R := ballConvexityGap_nonneg y₀ hRpos.le
  have hgx0 : 0 ≤ ballConvexityGap x₀ (R + B) := ballConvexityGap_nonneg x₀ hRBpos.le
  have hmax_gx1 : 1 ≤ max 1 (ballConvexityGap x₀ (R + B)) := le_max_left _ _
  have hmax_gxpos : 0 < max 1 (ballConvexityGap x₀ (R + B)) := zero_lt_one.trans_le hmax_gx1
  have hmax_bound : max 1 (ballConvexityGap y₀ R) ≤
      M * max 1 (ballConvexityGap x₀ (R + B)) := by
    refine max_le (one_le_mul_of_one_le_of_one_le hM1 hmax_gx1) ?_
    have h1 : ballConvexityGap x₀ (R + B) ≤ max 1 (ballConvexityGap x₀ (R + B)) := le_max_right _ _
    have h2 : C_add ≤ C_add * max 1 (ballConvexityGap x₀ (R + B)) :=
      le_mul_of_one_le_right hCadd hmax_gx1
    have hcoef : 0 ≤ C₁ * Real.logb 2 (C₂ * R + C₃) + C₄ := by nlinarith
    have h3 : (C₁ * Real.logb 2 (C₂ * R + C₃) + C₄) * ballConvexityGap x₀ (R + B) ≤
        (C₁ * Real.logb 2 (C₂ * R + C₃) + C₄) * max 1 (ballConvexityGap x₀ (R + B)) :=
      mul_le_mul_of_nonneg_left h1 hcoef
    dsimp [M]; nlinarith
  have hlog_bound : Real.log (max 1 (ballConvexityGap y₀ R)) ≤
      Real.log M + Real.log (max 1 (ballConvexityGap x₀ (R + B))) := by
    have h1 := Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hmax_bound
    rwa [Real.log_mul hMpos.ne' hmax_gxpos.ne'] at h1
  have hdiv_RB : Real.log (R + B) / Real.log R ≤ 1 + ε := by
    have h1 : Real.log (R + B) ≤ Real.log (2 * R) :=
      Real.log_le_log hRBpos (by linarith)
    rw [Real.log_mul (by norm_num) hRpos.ne'] at h1
    have h2 : Real.log 2 / ε ≤ Real.log R := by
      have h3 : Real.log 2 / ε + 1 ≤ Real.log R := by
        rw [← Real.log_exp (Real.log 2 / ε + 1)]
        exact Real.log_le_log (Real.exp_pos _) hRexp
      linarith
    have h3 : Real.log 2 / Real.log R ≤ ε := by
      rw [div_le_iff₀ hlogRpos]
      have := (div_le_iff₀ hε).mp h2
      linarith
    have h4 := div_le_div_of_nonneg_right h1 hlogRpos.le
    rw [add_div, div_self hlogRpos.ne'] at h4
    linarith
  rw [tryposityRatio_def, tryposityRatio_def, ← log_max_one_div_eq hgy0 hR1,
    ← log_max_one_div_eq hgx0 hRB1]
  have hstep1 := div_le_div_of_nonneg_right hlog_bound hlogRpos.le
  rw [add_div] at hstep1
  have hrew : Real.log (max 1 (ballConvexityGap x₀ (R + B))) / Real.log R =
      (Real.log (max 1 (ballConvexityGap x₀ (R + B))) / Real.log (R + B)) *
        (Real.log (R + B) / Real.log R) := by
    rw [div_mul_div_cancel₀ hlogRBpos.ne']
  rw [hrew] at hstep1
  have hnonneg_x : 0 ≤ Real.log (max 1 (ballConvexityGap x₀ (R + B))) / Real.log (R + B) :=
    div_nonneg (Real.log_nonneg hmax_gx1) hlogRBpos.le
  have hmul_le := mul_le_mul_of_nonneg_left hdiv_RB hnonneg_x
  linarith

/-- Unconditional upper tryposity order comparison under a logarithmic-factor bound on
`ballConvexityGap`. -/
theorem max_zero_upperTryposityOrder_le_of_log_bound
    {x₀ : X} {y₀ : Y} {C_add C₁ C₂ C₃ C₄ B : ℝ}
    (hCadd : 0 ≤ C_add) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hC₄ : 0 < C₄) (hB : 0 ≤ B)
    (hle : ∀ᶠ R in atTop,
      ballConvexityGap y₀ R ≤
        C_add + (C₁ * Real.logb 2 (C₂ * R + C₃) + C₄) * ballConvexityGap x₀ (R + B)) :
    max 0 (upperTryposityOrder y₀) ≤ max 0 (upperTryposityOrder x₀) := by
  rw [upperTryposityOrder_def, upperTryposityOrder_def, max_zero_limsup_ereal,
    max_zero_limsup_ereal, limsup_le_iff]
  intro c hc
  induction c using EReal.rec with
  | bot => exact (not_lt_bot hc).elim
  | top => exact Eventually.of_forall fun R ↦ EReal.coe_lt_top _
  | coe r =>
    have h0x : (0 : EReal) ≤
        limsup (fun R : ℝ ↦ ((max 0 (tryposityRatio x₀ R) : ℝ) : EReal)) atTop := by
      rw [← max_zero_limsup_ereal]; exact le_max_left _ _
    obtain ⟨r', hr'0, hlt_r', hr'_lt⟩ : ∃ r' : ℝ, 0 ≤ r' ∧
        limsup (fun R : ℝ ↦ ((max 0 (tryposityRatio x₀ R) : ℝ) : EReal)) atTop < (r' : EReal) ∧
          r' < r := by
      generalize hlim :
        limsup (fun R : ℝ ↦ ((max 0 (tryposityRatio x₀ R) : ℝ) : EReal)) atTop = a at hc h0x
      induction a using EReal.rec with
      | bot => exact (not_le_of_gt EReal.bot_lt_zero h0x).elim
      | top => exact (not_top_lt hc).elim
      | coe s =>
        have hs0 : 0 ≤ s := by exact_mod_cast h0x
        have hsr : s < r := by exact_mod_cast hc
        exact ⟨(s + r) / 2, by linarith, by exact_mod_cast (by linarith : s < (s + r) / 2),
          by linarith⟩
    let ε : ℝ := (r - r') / (2 * (r' + 1))
    have hε : 0 < ε := div_pos (sub_pos.mpr hr'_lt) (by linarith)
    have hBtend : Tendsto (fun R : ℝ ↦ R + B) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hlt_ev : ∀ᶠ S in atTop, max 0 (tryposityRatio x₀ S) < r' := by
      filter_upwards [eventually_lt_of_limsup_lt hlt_r'] with S hS; exact_mod_cast hS
    filter_upwards [eventually_max_zero_tryposityRatio_le_of_log_bound
        hCadd hC₁ hC₂ hC₃ hC₄ hB hle hε, hBtend.eventually hlt_ev] with R hR1 hR2
    have hpos : 0 < r' + 1 := by linarith
    have hbound : (1 + ε) * r' + ε < r := by
      dsimp [ε]
      have : (r - r') / (2 * (r' + 1)) * (r' + 1) = (r - r') / 2 := by field_simp [hpos.ne']
      linarith
    exact_mod_cast (hR1.trans_lt (by nlinarith)).trans hbound

/-- Unconditional lower tryposity order comparison under a logarithmic-factor bound on
`ballConvexityGap`. -/
theorem max_zero_lowerTryposityOrder_le_of_log_bound
    {x₀ : X} {y₀ : Y} {C_add C₁ C₂ C₃ C₄ B : ℝ}
    (hCadd : 0 ≤ C_add) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hC₄ : 0 < C₄) (hB : 0 ≤ B)
    (hle : ∀ᶠ R in atTop,
      ballConvexityGap y₀ R ≤
        C_add + (C₁ * Real.logb 2 (C₂ * R + C₃) + C₄) * ballConvexityGap x₀ (R + B)) :
    max 0 (lowerTryposityOrder y₀) ≤ max 0 (lowerTryposityOrder x₀) := by
  rw [lowerTryposityOrder_def, lowerTryposityOrder_def, max_zero_liminf_ereal,
    max_zero_liminf_ereal, le_liminf_iff]
  intro c hc
  induction c using EReal.rec with
  | bot => exact Eventually.of_forall fun R ↦ EReal.bot_lt_coe _
  | top => exact (not_top_lt hc).elim
  | coe r =>
    by_cases hr : r < 0
    · exact Eventually.of_forall fun R ↦ by exact_mod_cast hr.trans_le (le_max_left 0 _)
    · push Not at hr
      obtain ⟨r', hrr', hr'_lt⟩ : ∃ r' : ℝ, r < r' ∧
          (r' : EReal) <
            liminf (fun R : ℝ ↦ ((max 0 (tryposityRatio y₀ R) : ℝ) : EReal)) atTop := by
        generalize hlim :
          liminf (fun R : ℝ ↦ ((max 0 (tryposityRatio y₀ R) : ℝ) : EReal)) atTop = a at hc
        induction a using EReal.rec with
        | bot => exact (not_lt_bot hc).elim
        | top => exact ⟨r + 1, lt_add_one r, EReal.coe_lt_top (r + 1)⟩
        | coe s =>
          have hrs : r < s := by exact_mod_cast hc
          exact ⟨(r + s) / 2, by linarith, by exact_mod_cast (by linarith : (r + s) / 2 < s)⟩
      let ε : ℝ := (r' - r) / (2 * (r + 1))
      have hε : 0 < ε := div_pos (sub_pos.mpr hrr') (by linarith)
      have hgt_ev : ∀ᶠ R in atTop, r' < max 0 (tryposityRatio y₀ R) := by
        filter_upwards [eventually_lt_of_lt_liminf hr'_lt] with R hR; exact_mod_cast hR
      have hcomb : ∀ᶠ R in atTop, r < max 0 (tryposityRatio x₀ (R + B)) := by
        filter_upwards [hgt_ev, eventually_max_zero_tryposityRatio_le_of_log_bound
            hCadd hC₁ hC₂ hC₃ hC₄ hB hle hε] with R hR1 hR2
        have hpos : 0 < r + 1 := by linarith
        have hbound : (1 + ε) * r + ε < r' := by
          dsimp [ε]
          have : (r' - r) / (2 * (r + 1)) * (r + 1) = (r' - r) / 2 := by field_simp [hpos.ne']
          linarith
        have : (1 + ε) * r + ε < (1 + ε) * max 0 (tryposityRatio x₀ (R + B)) + ε :=
          hbound.trans (hR1.trans_le hR2)
        nlinarith
      have hInv : Tendsto (fun S : ℝ ↦ S - B) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      filter_upwards [hInv.eventually hcomb] with S hS
      rw [sub_add_cancel] at hS
      exact_mod_cast hS

private theorem zero_le_lowerTryposityOrder_of_tendsto {x₀ : X}
    (hx₀ : Tendsto (ballConvexityGap x₀) atTop atTop) :
    (0 : EReal) ≤ lowerTryposityOrder x₀ := by
  rw [lowerTryposityOrder_def, ← liminf_const (f := (atTop : Filter ℝ)) (b := (0 : EReal))]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hx₀.eventually_ge_atTop (1 : ℝ)] with R hR hg
  rw [tryposityRatio_def]
  exact_mod_cast div_nonneg (Real.log_nonneg hg) (Real.log_pos hR).le

private theorem zero_le_lowerTryposityOrder_of_log_bound_of_tendsto
    {x₀ : X} {y₀ : Y} (hy₀ : Tendsto (ballConvexityGap y₀) atTop atTop)
    {C_add C₁ C₂ C₃ C₄ B : ℝ}
    (hCadd : 0 ≤ C_add) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hC₄ : 0 < C₄) (hB : 0 ≤ B)
    (hle : ∀ᶠ R in atTop,
      ballConvexityGap y₀ R ≤
        C_add + (C₁ * Real.logb 2 (C₂ * R + C₃) + C₄) * ballConvexityGap x₀ (R + B)) :
    (0 : EReal) ≤ lowerTryposityOrder x₀ := by
  rw [lowerTryposityOrder_def, le_liminf_iff]
  intro c hc
  induction c using EReal.rec with
  | bot => exact Eventually.of_forall fun R ↦ EReal.bot_lt_coe _
  | top => exact (not_top_lt hc).elim
  | coe r =>
    have hr_neg : r < 0 := by exact_mod_cast hc
    let ε : ℝ := -r / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hcomb : ∀ᶠ R in atTop, r < tryposityRatio x₀ (R + B) := by
      filter_upwards [eventually_gt_atTop (max 2 (1 / C₂)), hle,
        hy₀.eventually_ge_atTop (C_add + 1),
        eventually_log_polylog_div_log_le hCadd hC₁ hC₂ hC₃ hC₄ hε] with R hR hbound hgy hlog_poly
      have hR1 : 1 < R := by linarith [le_max_left (2 : ℝ) (1 / C₂)]
      have hRC2 : 1 / C₂ < R := (le_max_right (2 : ℝ) (1 / C₂)).trans_lt hR
      have hC2R1 : 1 ≤ C₂ * R + C₃ := by
        have h1 : 1 ≤ C₂ * R := by
          have := mul_le_mul_of_nonneg_left hRC2.le hC₂.le
          rwa [mul_one_div_cancel hC₂.ne'] at this
        linarith
      have hlb0 : 0 ≤ Real.logb 2 (C₂ * R + C₃) := Real.logb_nonneg one_lt_two hC2R1
      let L : ℝ := C₁ * Real.logb 2 (C₂ * R + C₃) + C₄
      have hLpos : 0 < L := by dsimp [L]; nlinarith
      have hM_ge : L ≤ C_add + C₁ * Real.logb 2 (C₂ * R + C₃) + C₄ + 1 := by dsimp [L]; linarith
      have hgx_ge : 1 ≤ L * ballConvexityGap x₀ (R + B) := by dsimp [L]; linarith
      have hgx_pos : 0 < ballConvexityGap x₀ (R + B) := by
        by_contra! hle0
        have : L * ballConvexityGap x₀ (R + B) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hLpos.le hle0
        linarith
      have hlog_ge : -Real.log L ≤ Real.log (ballConvexityGap x₀ (R + B)) := by
        have h1 := Real.log_le_log zero_lt_one hgx_ge
        rw [Real.log_one, Real.log_mul hLpos.ne' hgx_pos.ne'] at h1
        linarith
      have hlogL_le : Real.log L ≤ Real.log (C_add + C₁ * Real.logb 2 (C₂ * R + C₃) + C₄ + 1) :=
        Real.log_le_log hLpos hM_ge
      have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
      have hlogRB_pos : 0 < Real.log (R + B) := Real.log_pos (by linarith)
      have hlogR_le : Real.log R ≤ Real.log (R + B) :=
        Real.log_le_log (zero_lt_one.trans hR1) (by linarith)
      have hdiv_le : Real.log L / Real.log (R + B) ≤ ε := by
        have h1 : Real.log L / Real.log (R + B) ≤
            Real.log (C_add + C₁ * Real.logb 2 (C₂ * R + C₃) + C₄ + 1) / Real.log (R + B) :=
          div_le_div_of_nonneg_right hlogL_le hlogRB_pos.le
        have hM1 : 1 ≤ C_add + C₁ * Real.logb 2 (C₂ * R + C₃) + C₄ + 1 := by nlinarith
        have h2 : Real.log (C_add + C₁ * Real.logb 2 (C₂ * R + C₃) + C₄ + 1) / Real.log (R + B) ≤
            Real.log (C_add + C₁ * Real.logb 2 (C₂ * R + C₃) + C₄ + 1) / Real.log R :=
          div_le_div_of_nonneg_left (Real.log_nonneg hM1) hlogR_pos hlogR_le
        exact (h1.trans h2).trans hlog_poly
      rw [tryposityRatio_def]
      have hstep := div_le_div_of_nonneg_right hlog_ge hlogRB_pos.le
      rw [neg_div] at hstep
      dsimp [ε] at hdiv_le
      linarith
    have hInv : Tendsto (fun S : ℝ ↦ S - B) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    filter_upwards [hInv.eventually hcomb] with S hS
    rw [sub_add_cancel] at hS
    exact_mod_cast hS

private theorem eq_of_max_zero_eq_of_pos {a b : EReal} (heq : max 0 a = max 0 b) (ha : 0 < a) :
    a = b := by
  have h1 : max 0 a = a := max_eq_right ha.le
  rw [h1] at heq
  have hb : 0 < b := by
    by_contra! hle
    rw [max_eq_left hle] at heq
    exact not_lt_of_ge heq.le ha
  rw [max_eq_right hb.le] at heq
  exact heq

private theorem hasTryposityOrderAt_iff_lower_upper_eq {x₀ : X} {τ : ℝ} :
    HasTryposityOrderAt x₀ τ ↔
      lowerTryposityOrder x₀ = (τ : EReal) ∧ upperTryposityOrder x₀ = (τ : EReal) := by
  constructor
  · intro h
    rw [hasTryposityOrderAt_iff, ← EReal.tendsto_coe] at h
    exact ⟨by rw [lowerTryposityOrder_def]; exact h.liminf_eq,
      by rw [upperTryposityOrder_def]; exact h.limsup_eq⟩
  · rintro ⟨h1, h2⟩
    rw [hasTryposityOrderAt_iff, ← EReal.tendsto_coe]
    rw [lowerTryposityOrder_def] at h1
    rw [upperTryposityOrder_def] at h2
    exact tendsto_of_liminf_eq_limsup h1 h2

/-! ### Basepoint Independence on General Pseudometric Spaces (`sparse.tex:549–550`) -/

private theorem max_zero_lowerTryposityOrder_le_basepoint (x₁ x₂ : X) :
    max 0 (lowerTryposityOrder x₁) ≤ max 0 (lowerTryposityOrder x₂) := by
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x₁ x₂) with h0 | hd
  · have heq : ballConvexityGap x₁ = ballConvexityGap x₂ :=
      funext fun R ↦ ballConvexityGap_eq_of_dist_zero h0.symm R
    have htr : tryposityRatio x₁ = tryposityRatio x₂ := by
      ext R; rw [tryposityRatio_def, tryposityRatio_def, heq]
    rw [lowerTryposityOrder_def, lowerTryposityOrder_def, htr]
  · refine max_zero_lowerTryposityOrder_le_of_log_bound
      (C_add := 8 * dist x₁ x₂) (C₁ := 4) (C₂ := (2 * dist x₁ x₂)⁻¹) (C₃ := 1) (C₄ := 7)
      (B := dist x₁ x₂) (by positivity) (by norm_num) (by positivity) (by norm_num)
      (by norm_num) dist_nonneg ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h := ballConvexityGap_le_of_basepoint hd hR
    rwa [div_eq_inv_mul] at h

private theorem max_zero_upperTryposityOrder_le_basepoint (x₁ x₂ : X) :
    max 0 (upperTryposityOrder x₁) ≤ max 0 (upperTryposityOrder x₂) := by
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x₁ x₂) with h0 | hd
  · have heq : ballConvexityGap x₁ = ballConvexityGap x₂ :=
      funext fun R ↦ ballConvexityGap_eq_of_dist_zero h0.symm R
    have htr : tryposityRatio x₁ = tryposityRatio x₂ := by
      ext R; rw [tryposityRatio_def, tryposityRatio_def, heq]
    rw [upperTryposityOrder_def, upperTryposityOrder_def, htr]
  · refine max_zero_upperTryposityOrder_le_of_log_bound
      (C_add := 8 * dist x₁ x₂) (C₁ := 4) (C₂ := (2 * dist x₁ x₂)⁻¹) (C₃ := 1) (C₄ := 7)
      (B := dist x₁ x₂) (by positivity) (by norm_num) (by positivity) (by norm_num)
      (by norm_num) dist_nonneg ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h := ballConvexityGap_le_of_basepoint hd hR
    rwa [div_eq_inv_mul] at h

/-- **Basepoint independence** of $\max(0, \underline{\tau}(x))$ on any pseudometric space
(`sparse.tex:549–550`). -/
theorem max_zero_lowerTryposityOrder_eq (x₁ x₂ : X) :
    max 0 (lowerTryposityOrder x₁) = max 0 (lowerTryposityOrder x₂) :=
  le_antisymm (max_zero_lowerTryposityOrder_le_basepoint x₁ x₂)
    (max_zero_lowerTryposityOrder_le_basepoint x₂ x₁)

/-- **Basepoint independence** of $\max(0, \overline{\tau}(x))$ on any pseudometric space
(`sparse.tex:549–550`). -/
theorem max_zero_upperTryposityOrder_eq (x₁ x₂ : X) :
    max 0 (upperTryposityOrder x₁) = max 0 (upperTryposityOrder x₂) :=
  le_antisymm (max_zero_upperTryposityOrder_le_basepoint x₁ x₂)
    (max_zero_upperTryposityOrder_le_basepoint x₂ x₁)

/-- **Basepoint independence** of `lowerTryposityOrder` when positive (`sparse.tex:549–550`). -/
theorem lowerTryposityOrder_eq_of_basepoint_of_pos {x₁ : X} (x₂ : X)
    (h : 0 < lowerTryposityOrder x₁) :
    lowerTryposityOrder x₁ = lowerTryposityOrder x₂ :=
  eq_of_max_zero_eq_of_pos (max_zero_lowerTryposityOrder_eq x₁ x₂) h

/-- **Basepoint independence** of `upperTryposityOrder` when positive (`sparse.tex:549–550`). -/
theorem upperTryposityOrder_eq_of_basepoint_of_pos {x₁ : X} (x₂ : X)
    (h : 0 < upperTryposityOrder x₁) :
    upperTryposityOrder x₁ = upperTryposityOrder x₂ :=
  eq_of_max_zero_eq_of_pos (max_zero_upperTryposityOrder_eq x₁ x₂) h

/-- **Basepoint independence** of `HasTryposityOrderAt` for any positive tryposity order $\tau > 0$
on any pseudometric space (`sparse.tex:549–550`). -/
theorem hasTryposityOrderAt_iff_of_basepoint_of_pos (x₁ x₂ : X) {τ : ℝ} (hτ : 0 < τ) :
    HasTryposityOrderAt x₁ τ ↔ HasTryposityOrderAt x₂ τ := by
  have hτE : (0 : EReal) < (τ : EReal) := by exact_mod_cast hτ
  constructor
  · intro h
    rw [hasTryposityOrderAt_iff_lower_upper_eq] at h ⊢
    exact ⟨(lowerTryposityOrder_eq_of_basepoint_of_pos x₂ (h.1 ▸ hτE)).symm.trans h.1,
      (upperTryposityOrder_eq_of_basepoint_of_pos x₂ (h.2 ▸ hτE)).symm.trans h.2⟩
  · intro h
    rw [hasTryposityOrderAt_iff_lower_upper_eq] at h ⊢
    exact ⟨(lowerTryposityOrder_eq_of_basepoint_of_pos x₁ (h.1 ▸ hτE)).symm.trans h.1,
      (upperTryposityOrder_eq_of_basepoint_of_pos x₁ (h.2 ▸ hτE)).symm.trans h.2⟩

private theorem zero_le_lowerTryposityOrder_of_basepoint_of_tendsto {x₁ : X} (x₂ : X)
    (h : Tendsto (ballConvexityGap x₁) atTop atTop) :
    (0 : EReal) ≤ lowerTryposityOrder x₂ := by
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x₁ x₂) with h0 | hd
  · have heq : ballConvexityGap x₁ = ballConvexityGap x₂ :=
      funext fun R ↦ ballConvexityGap_eq_of_dist_zero h0.symm R
    have htr : tryposityRatio x₁ = tryposityRatio x₂ := by
      ext R; rw [tryposityRatio_def, tryposityRatio_def, heq]
    have hlo : lowerTryposityOrder x₁ = lowerTryposityOrder x₂ := by
      rw [lowerTryposityOrder_def, lowerTryposityOrder_def, htr]
    rw [← hlo]
    exact zero_le_lowerTryposityOrder_of_tendsto h
  · refine zero_le_lowerTryposityOrder_of_log_bound_of_tendsto h
      (C_add := 8 * dist x₁ x₂) (C₁ := 4) (C₂ := (2 * dist x₁ x₂)⁻¹) (C₃ := 1) (C₄ := 7)
      (B := dist x₁ x₂) (by positivity) (by norm_num) (by positivity) (by norm_num)
      (by norm_num) dist_nonneg ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h1 := ballConvexityGap_le_of_basepoint hd hR
    rwa [div_eq_inv_mul] at h1

/-- **Basepoint independence** of `lowerTryposityOrder` whenever
$\gamma(\overline{B}(x_1, R)) \to \infty$ (`sparse.tex:549–550`). -/
theorem lowerTryposityOrder_eq_of_basepoint_of_tendsto {x₁ : X} (x₂ : X)
    (h : Tendsto (ballConvexityGap x₁) atTop atTop) :
    lowerTryposityOrder x₁ = lowerTryposityOrder x₂ := by
  have h1 : (0 : EReal) ≤ lowerTryposityOrder x₁ := zero_le_lowerTryposityOrder_of_tendsto h
  have h2 : (0 : EReal) ≤ lowerTryposityOrder x₂ :=
    zero_le_lowerTryposityOrder_of_basepoint_of_tendsto x₂ h
  have heq := max_zero_lowerTryposityOrder_eq x₁ x₂
  rwa [max_eq_right h1, max_eq_right h2] at heq

/-- **Basepoint independence** of `upperTryposityOrder` whenever
$\gamma(\overline{B}(x_1, R)) \to \infty$ (`sparse.tex:549–550`). -/
theorem upperTryposityOrder_eq_of_basepoint_of_tendsto {x₁ : X} (x₂ : X)
    (h : Tendsto (ballConvexityGap x₁) atTop atTop) :
    upperTryposityOrder x₁ = upperTryposityOrder x₂ := by
  have h1 : (0 : EReal) ≤ upperTryposityOrder x₁ :=
    (zero_le_lowerTryposityOrder_of_tendsto h).trans (by
      rw [lowerTryposityOrder_def, upperTryposityOrder_def]; exact liminf_le_limsup)
  have h2 : (0 : EReal) ≤ upperTryposityOrder x₂ :=
    (zero_le_lowerTryposityOrder_of_basepoint_of_tendsto x₂ h).trans (by
      rw [lowerTryposityOrder_def, upperTryposityOrder_def]; exact liminf_le_limsup)
  have heq := max_zero_upperTryposityOrder_eq x₁ x₂
  rwa [max_eq_right h1, max_eq_right h2] at heq

/-- **Basepoint independence** of `HasTryposityOrderAt` whenever
$\gamma(\overline{B}(x_1, R)) \to \infty$ (`sparse.tex:549–550`). -/
theorem hasTryposityOrderAt_iff_of_basepoint_of_tendsto {x₁ : X} (x₂ : X)
    (h : Tendsto (ballConvexityGap x₁) atTop atTop) (τ : ℝ) :
    HasTryposityOrderAt x₁ τ ↔ HasTryposityOrderAt x₂ τ := by
  rw [hasTryposityOrderAt_iff_lower_upper_eq, hasTryposityOrderAt_iff_lower_upper_eq,
    lowerTryposityOrder_eq_of_basepoint_of_tendsto x₂ h,
    upperTryposityOrder_eq_of_basepoint_of_tendsto x₂ h]

/-! ### Remark 3.3 (`\label{trypnbhd}`, `sparse.tex:601–605`) on General Pseudometric Spaces -/

/-- **Remark 3.3** (`\label{trypnbhd}`, `sparse.tex:601–605`): for any $A$-dense subspace
$S' \subseteq X$ of an arbitrary pseudometric space $X$ and any basepoints $x'_0 \in S'$,
$x_0 \in X$, $\max(0, \underline{\tau}_{S'}(x'_0)) = \max(0, \underline{\tau}_X(x_0))$. -/
theorem remark_3_3_max_zero_lowerTryposityOrder_eq {S' : Set X} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ A) (x'₀ : S') (x₀ : X) :
    max 0 (lowerTryposityOrder x'₀) = max 0 (lowerTryposityOrder x₀) := by
  rw [max_zero_lowerTryposityOrder_eq x₀ (x'₀ : X)]
  rcases eq_or_lt_of_le hA0 with rfl | hApos
  · have heq : ballConvexityGap x'₀ = ballConvexityGap (x'₀ : X) :=
      funext fun R ↦ ballConvexityGap_subtype_eq_of_dist_zero_dense hA x'₀ R
    have htr : tryposityRatio x'₀ = tryposityRatio (x'₀ : X) := by
      ext R; rw [tryposityRatio_def, tryposityRatio_def, heq]
    rw [lowerTryposityOrder_def, lowerTryposityOrder_def, htr]
  · refine le_antisymm ?_ ?_
    · refine max_zero_lowerTryposityOrder_le_of_log_bound
        (C_add := 6 * A) (C₁ := 4) (C₂ := A⁻¹) (C₃ := 0) (C₄ := 7) (B := 0)
        (by positivity) (by norm_num) (by positivity) le_rfl (by norm_num) le_rfl ?_
      filter_upwards [eventually_ge_atTop A] with R hR
      rw [add_zero, add_zero, ← div_eq_inv_mul]
      exact ballConvexityGap_subtype_le_of_dense hApos hA x'₀ hR
    · refine max_zero_lowerTryposityOrder_le_of_log_bound
        (C_add := 8 * A) (C₁ := 4) (C₂ := A⁻¹) (C₃ := 1) (C₄ := 7) (B := A)
        (by positivity) (by norm_num) (by positivity) (by norm_num) (by norm_num) hApos.le ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have h := ballConvexityGap_le_subtype_of_dense hApos hA x'₀ hR
      rwa [div_eq_inv_mul] at h

/-- **Remark 3.3** (`\label{trypnbhd}`, `sparse.tex:601–605`): for any $A$-dense subspace
$S' \subseteq X$ of an arbitrary pseudometric space $X$ and any basepoints $x'_0 \in S'$,
$x_0 \in X$, $\max(0, \overline{\tau}_{S'}(x'_0)) = \max(0, \overline{\tau}_X(x_0))$. -/
theorem remark_3_3_max_zero_upperTryposityOrder_eq {S' : Set X} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ A) (x'₀ : S') (x₀ : X) :
    max 0 (upperTryposityOrder x'₀) = max 0 (upperTryposityOrder x₀) := by
  rw [max_zero_upperTryposityOrder_eq x₀ (x'₀ : X)]
  rcases eq_or_lt_of_le hA0 with rfl | hApos
  · have heq : ballConvexityGap x'₀ = ballConvexityGap (x'₀ : X) :=
      funext fun R ↦ ballConvexityGap_subtype_eq_of_dist_zero_dense hA x'₀ R
    have htr : tryposityRatio x'₀ = tryposityRatio (x'₀ : X) := by
      ext R; rw [tryposityRatio_def, tryposityRatio_def, heq]
    rw [upperTryposityOrder_def, upperTryposityOrder_def, htr]
  · refine le_antisymm ?_ ?_
    · refine max_zero_upperTryposityOrder_le_of_log_bound
        (C_add := 6 * A) (C₁ := 4) (C₂ := A⁻¹) (C₃ := 0) (C₄ := 7) (B := 0)
        (by positivity) (by norm_num) (by positivity) le_rfl (by norm_num) le_rfl ?_
      filter_upwards [eventually_ge_atTop A] with R hR
      rw [add_zero, add_zero, ← div_eq_inv_mul]
      exact ballConvexityGap_subtype_le_of_dense hApos hA x'₀ hR
    · refine max_zero_upperTryposityOrder_le_of_log_bound
        (C_add := 8 * A) (C₁ := 4) (C₂ := A⁻¹) (C₃ := 1) (C₄ := 7) (B := A)
        (by positivity) (by norm_num) (by positivity) (by norm_num) (by norm_num) hApos.le ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have h := ballConvexityGap_le_subtype_of_dense hApos hA x'₀ hR
      rwa [div_eq_inv_mul] at h

/-- **Remark 3.3** (`\label{trypnbhd}`, `sparse.tex:601–605`) for `lowerTryposityOrder` when
positive. -/
theorem remark_3_3_lowerTryposityOrder_eq_of_pos {S' : Set X} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ A) (x'₀ : S') (x₀ : X)
    (h : 0 < lowerTryposityOrder x₀) :
    lowerTryposityOrder x'₀ = lowerTryposityOrder x₀ :=
  (eq_of_max_zero_eq_of_pos (remark_3_3_max_zero_lowerTryposityOrder_eq hA0 hA x'₀ x₀).symm h).symm

/-- **Remark 3.3** (`\label{trypnbhd}`, `sparse.tex:601–605`) for `upperTryposityOrder` when
positive. -/
theorem remark_3_3_upperTryposityOrder_eq_of_pos {S' : Set X} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ A) (x'₀ : S') (x₀ : X)
    (h : 0 < upperTryposityOrder x₀) :
    upperTryposityOrder x'₀ = upperTryposityOrder x₀ :=
  (eq_of_max_zero_eq_of_pos (remark_3_3_max_zero_upperTryposityOrder_eq hA0 hA x'₀ x₀).symm h).symm

/-- **Remark 3.3** (`\label{trypnbhd}`, `sparse.tex:601–605`) for `HasTryposityOrderAt` at any
positive tryposity order $\tau > 0$. -/
theorem remark_3_3_hasTryposityOrderAt_iff_of_pos {S' : Set X} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ A) (x'₀ : S') (x₀ : X) {τ : ℝ} (hτ : 0 < τ) :
    HasTryposityOrderAt x'₀ τ ↔ HasTryposityOrderAt x₀ τ := by
  have hτE : (0 : EReal) < (τ : EReal) := by exact_mod_cast hτ
  have hlo := remark_3_3_max_zero_lowerTryposityOrder_eq hA0 hA x'₀ x₀
  have hhi := remark_3_3_max_zero_upperTryposityOrder_eq hA0 hA x'₀ x₀
  constructor
  · intro h
    rw [hasTryposityOrderAt_iff_lower_upper_eq] at h ⊢
    exact ⟨(eq_of_max_zero_eq_of_pos hlo (h.1 ▸ hτE)).symm.trans h.1,
      (eq_of_max_zero_eq_of_pos hhi (h.2 ▸ hτE)).symm.trans h.2⟩
  · intro h
    rw [hasTryposityOrderAt_iff_lower_upper_eq] at h ⊢
    exact ⟨(eq_of_max_zero_eq_of_pos hlo.symm (h.1 ▸ hτE)).symm.trans h.1,
      (eq_of_max_zero_eq_of_pos hhi.symm (h.2 ▸ hτE)).symm.trans h.2⟩

private theorem zero_le_lowerTryposityOrder_subtype_of_dense {S' : Set X} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ A) (x'₀ : S') (x₀ : X)
    (h : Tendsto (ballConvexityGap x₀) atTop atTop) :
    (0 : EReal) ≤ lowerTryposityOrder x'₀ := by
  set d := dist x₀ (x'₀ : X)
  have hd0 : 0 ≤ d := dist_nonneg
  rcases eq_or_lt_of_le (show 0 ≤ 3 * A + 2 * d by linarith) with hD0 | hDpos
  · have hAeq : A = 0 := by linarith
    have hdeq : d = 0 := by linarith
    subst hAeq
    have heq : ballConvexityGap x₀ = ballConvexityGap x'₀ :=
      funext fun R ↦ (ballConvexityGap_eq_of_dist_zero hdeq R).trans
        (ballConvexityGap_subtype_eq_of_dist_zero_dense hA x'₀ R).symm
    have htr : tryposityRatio x₀ = tryposityRatio x'₀ := by
      ext R; rw [tryposityRatio_def, tryposityRatio_def, heq]
    have hlo : lowerTryposityOrder x₀ = lowerTryposityOrder x'₀ := by
      rw [lowerTryposityOrder_def, lowerTryposityOrder_def, htr]
    rw [← hlo]
    exact zero_le_lowerTryposityOrder_of_tendsto h
  · set D := 3 * A + 2 * d
    refine zero_le_lowerTryposityOrder_of_log_bound_of_tendsto h
      (C_add := 16 * A + 8 * d) (C₁ := 4) (C₂ := D⁻¹) (C₃ := 1) (C₄ := 7) (B := A + d)
      (by linarith) (by norm_num) (by positivity) (by norm_num) (by norm_num) (by linarith) ?_
    filter_upwards [eventually_ge_atTop A] with R hR
    have h1 := ballConvexityGap_le_subtype_of_dense_basepoint hA0 hA x'₀ x₀ hDpos hR
    have hlog_le : Real.logb 2 ((R - A) / D + 1) ≤ Real.logb 2 (D⁻¹ * R + 1) := by
      refine Real.logb_le_logb_of_le one_lt_two ?_ ?_
      · have : 0 ≤ (R - A) / D := div_nonneg (sub_nonneg.mpr hR) hDpos.le
        linarith
      · rw [div_eq_inv_mul]
        have : D⁻¹ * (R - A) ≤ D⁻¹ * R := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    have hgap0 : 0 ≤ ballConvexityGap x'₀ (R + A + d) :=
      ballConvexityGap_nonneg x'₀ (by linarith)
    have hmul := mul_le_mul_of_nonneg_right (by linarith :
      4 * Real.logb 2 ((R - A) / D + 1) + 7 ≤ 4 * Real.logb 2 (D⁻¹ * R + 1) + 7) hgap0
    have hadd : R + (A + d) = R + A + d := by ring
    rw [hadd]
    exact h1.trans (add_le_add_right hmul _)

/-- **Remark 3.3** (`\label{trypnbhd}`, `sparse.tex:601–605`): invariance of `lowerTryposityOrder`
under passing to an $A$-dense subspace $S' \subseteq X$ whenever
$\gamma(\overline{B}(x_0, R)) \to \infty$. -/
theorem remark_3_3_lowerTryposityOrder_eq {S' : Set X} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ A) (x'₀ : S') (x₀ : X)
    (h : Tendsto (ballConvexityGap x₀) atTop atTop) :
    lowerTryposityOrder x'₀ = lowerTryposityOrder x₀ := by
  have h1 : (0 : EReal) ≤ lowerTryposityOrder x₀ := zero_le_lowerTryposityOrder_of_tendsto h
  have h2 : (0 : EReal) ≤ lowerTryposityOrder x'₀ :=
    zero_le_lowerTryposityOrder_subtype_of_dense hA0 hA x'₀ x₀ h
  have heq := remark_3_3_max_zero_lowerTryposityOrder_eq hA0 hA x'₀ x₀
  rwa [max_eq_right h2, max_eq_right h1] at heq

/-- **Remark 3.3** (`\label{trypnbhd}`, `sparse.tex:601–605`): invariance of `upperTryposityOrder`
under passing to an $A$-dense subspace $S' \subseteq X$ whenever
$\gamma(\overline{B}(x_0, R)) \to \infty$. -/
theorem remark_3_3_upperTryposityOrder_eq {S' : Set X} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ A) (x'₀ : S') (x₀ : X)
    (h : Tendsto (ballConvexityGap x₀) atTop atTop) :
    upperTryposityOrder x'₀ = upperTryposityOrder x₀ := by
  have h1 : (0 : EReal) ≤ upperTryposityOrder x₀ :=
    (zero_le_lowerTryposityOrder_of_tendsto h).trans (by
      rw [lowerTryposityOrder_def, upperTryposityOrder_def]; exact liminf_le_limsup)
  have h2 : (0 : EReal) ≤ upperTryposityOrder x'₀ :=
    (zero_le_lowerTryposityOrder_subtype_of_dense hA0 hA x'₀ x₀ h).trans (by
      rw [lowerTryposityOrder_def, upperTryposityOrder_def]; exact liminf_le_limsup)
  have heq := remark_3_3_max_zero_upperTryposityOrder_eq hA0 hA x'₀ x₀
  rwa [max_eq_right h2, max_eq_right h1] at heq

/-- **Remark 3.3** (`\label{trypnbhd}`, `sparse.tex:601–605`): invariance of `HasTryposityOrderAt`
under passing to an $A$-dense subspace $S' \subseteq X$ whenever
$\gamma(\overline{B}(x_0, R)) \to \infty$. -/
theorem remark_3_3_hasTryposityOrderAt_iff {S' : Set X} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : X, ∃ y ∈ S', dist x y ≤ A) (x'₀ : S') (x₀ : X)
    (h : Tendsto (ballConvexityGap x₀) atTop atTop) (τ : ℝ) :
    HasTryposityOrderAt x'₀ τ ↔ HasTryposityOrderAt x₀ τ := by
  rw [hasTryposityOrderAt_iff_lower_upper_eq, hasTryposityOrderAt_iff_lower_upper_eq,
    remark_3_3_lowerTryposityOrder_eq hA0 hA x'₀ x₀ h,
    remark_3_3_upperTryposityOrder_eq hA0 hA x'₀ x₀ h]

end Asymptotics

end Papers.arxiv_2606_12202
