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

/-!
# Section 3: Sparsity and Tryposity at Infinity

This module formalizes Section 3 (`\label{tryp}`, lines 506–681) of William Geller and
Michał Misiurewicz, *Sparse metric spaces and sparse ends* (`arXiv:2606.12202v1`):

* Fundamental properties of `hyperdist` ($hd$), `leipodist` ($ld$), `convexityGap` ($\gamma(X)$),
  and `ballConvexityGap` ($\gamma(\overline{B}(x_0, R))$), including $d(x, y) \le hd(x, y) \le
  2 d(x, y)$ and $0 \le ld(x, y) \le d(x, y)$.
* Quantitative $A$-dense subspace comparison for leipodistance and convexity gaps
  (Remark 3.3).
* Proposition 3.6: if $X$ is sparse (or quasi-sparse with a sparse
  skeleton) of sparsity order $0 < \sigma \le 1$, then its upper tryposity order at infinity
  satisfies $\overline{\tau}(X) \ge \sigma$.
* Errata counterexample (`not_forall_leipodist_ge_sparsityFunc_on_squares`) showing that the
  intermediate inequality $ld(x', x'') \ge s(R)$ on $X \setminus B(x_0, R + s(R))$ in the text of
  the proof of Proposition 3.6 fails on the space of squares $X_2 = \{n^2 : n \in \mathbb{N}\}$,
  even though $hd(x', x'') \ge 2 s(R)$ and Proposition 3.6 itself hold.
* Examples 3.2, 3.3 (`\label{mountainrange}` halfline $\tau = 0$), and 3.8
  ($\{0\} \cup \bigcup_{k=1}^\infty [2^{2k}, 2^{2k+1}]$ is not quasi-sparse).
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

variable {X : Type*} [PseudoMetricSpace X]

/-! ### Hyperdistance, Leipodistance, and Convexity Gap -/

theorem max_dist_mem_hyperdistRadiusSet (x y z : X) :
    max (dist x z) (dist y z) ∈ hyperdistRadiusSet x y := by
  rw [mem_hyperdistRadiusSet_iff]
  refine ⟨z, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_comm]
    exact le_max_left (dist x z) (dist y z)
  · rw [Metric.mem_closedBall, dist_comm]
    exact le_max_right (dist x z) (dist y z)

theorem dist_mem_hyperdistRadiusSet (x y : X) :
    dist x y ∈ hyperdistRadiusSet x y := by
  have h := max_dist_mem_hyperdistRadiusSet x y y
  rwa [dist_self, max_eq_left dist_nonneg] at h

theorem hyperdistRadiusSet_nonempty (x y : X) :
    (hyperdistRadiusSet x y).Nonempty :=
  ⟨dist x y, dist_mem_hyperdistRadiusSet x y⟩

theorem half_dist_le_of_mem_hyperdistRadiusSet {x y : X} {r : ℝ}
    (hr : r ∈ hyperdistRadiusSet x y) :
    dist x y / 2 ≤ r := by
  rw [mem_hyperdistRadiusSet_iff] at hr
  rcases hr with ⟨z, hzx, hzy⟩
  rw [Metric.mem_closedBall, dist_comm] at hzx hzy
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm z y] at htri
  linarith

theorem bddBelow_hyperdistRadiusSet (x y : X) :
    BddBelow (hyperdistRadiusSet x y) :=
  ⟨dist x y / 2, fun _ hr ↦ half_dist_le_of_mem_hyperdistRadiusSet hr⟩

theorem hyperdistRadiusSet_comm (x y : X) :
    hyperdistRadiusSet x y = hyperdistRadiusSet y x := by
  ext r
  simp only [mem_hyperdistRadiusSet_iff, inter_comm]

theorem hyperdist_symm (x y : X) :
    hyperdist x y = hyperdist y x := by
  rw [hyperdist_def, hyperdist_def, hyperdistRadiusSet_comm]

theorem leipodist_symm (x y : X) :
    leipodist x y = leipodist y x := by
  rw [leipodist_def, leipodist_def, hyperdist_symm, dist_comm]

theorem dist_le_hyperdist (x y : X) :
    dist x y ≤ hyperdist x y := by
  rw [hyperdist_def]
  have h : dist x y / 2 ≤ sInf (hyperdistRadiusSet x y) :=
    le_csInf (hyperdistRadiusSet_nonempty x y) fun _ hr ↦
      half_dist_le_of_mem_hyperdistRadiusSet hr
  linarith

theorem hyperdist_le_two_mul_max_dist (x y z : X) :
    hyperdist x y ≤ 2 * max (dist x z) (dist y z) := by
  rw [hyperdist_def]
  have h : sInf (hyperdistRadiusSet x y) ≤ max (dist x z) (dist y z) :=
    csInf_le (bddBelow_hyperdistRadiusSet x y) (max_dist_mem_hyperdistRadiusSet x y z)
  linarith

theorem hyperdist_le_two_mul_dist (x y : X) :
    hyperdist x y ≤ 2 * dist x y := by
  rw [hyperdist_def]
  have h : sInf (hyperdistRadiusSet x y) ≤ dist x y :=
    csInf_le (bddBelow_hyperdistRadiusSet x y) (dist_mem_hyperdistRadiusSet x y)
  linarith

theorem leipodist_nonneg (x y : X) :
    0 ≤ leipodist x y := by
  rw [leipodist_def]
  linarith [dist_le_hyperdist x y]

theorem leipodist_le_dist (x y : X) :
    leipodist x y ≤ dist x y := by
  rw [leipodist_def]
  linarith [hyperdist_le_two_mul_dist x y]

@[simp]
theorem hyperdist_self (x : X) :
    hyperdist x x = 0 := by
  have h1 := dist_le_hyperdist x x
  have h2 := hyperdist_le_two_mul_dist x x
  rw [dist_self] at h1 h2
  linarith

@[simp]
theorem leipodist_self (x : X) :
    leipodist x x = 0 := by
  rw [leipodist_def, hyperdist_self, dist_self, sub_zero]

theorem le_hyperdist_of_forall {x y : X} {m : ℝ}
    (h : ∀ z : X, m ≤ max (dist x z) (dist y z)) :
    2 * m ≤ hyperdist x y := by
  rw [hyperdist_def]
  have hinf : m ≤ sInf (hyperdistRadiusSet x y) := by
    refine le_csInf (hyperdistRadiusSet_nonempty x y) fun r hr ↦ ?_
    rw [mem_hyperdistRadiusSet_iff] at hr
    rcases hr with ⟨z, hzx, hzy⟩
    rw [Metric.mem_closedBall, dist_comm] at hzx hzy
    exact le_trans (h z) (max_le hzx hzy)
  linarith

theorem le_leipodist_of_forall {x y : X} {m : ℝ}
    (h : ∀ z : X, m ≤ max (dist x z) (dist y z)) :
    2 * m - dist x y ≤ leipodist x y := by
  rw [leipodist_def]
  linarith [le_hyperdist_of_forall h]

theorem leipodist_le_of_point (x y z : X) :
    leipodist x y ≤ 2 * max (dist x z) (dist y z) - dist x y := by
  rw [leipodist_def]
  linarith [hyperdist_le_two_mul_max_dist x y z]

theorem leipodist_eq_zero_of_midpoint {x y z : X}
    (hxz : dist x z = dist x y / 2) (hyz : dist y z = dist x y / 2) :
    leipodist x y = 0 := by
  apply le_antisymm _ (leipodist_nonneg x y)
  have h := leipodist_le_of_point x y z
  rw [hxz, hyz, max_self] at h
  linarith

theorem bddAbove_leipodist_set_of_dist_le {D : ℝ} (hD : ∀ x y : X, dist x y ≤ D) :
    BddAbove {t : ℝ | ∃ x y : X, t = leipodist x y} := by
  refine ⟨D, fun t ht ↦ ?_⟩
  rcases ht with ⟨x, y, rfl⟩
  exact le_trans (leipodist_le_dist x y) (hD x y)

theorem leipodist_le_convexityGap_of_bddAbove
    (hb : BddAbove {t : ℝ | ∃ x y : X, t = leipodist x y}) (x y : X) :
    leipodist x y ≤ convexityGap X := by
  rw [convexityGap_def]
  exact le_csSup hb ⟨x, y, rfl⟩

theorem bddAbove_closedBall_leipodist_set (x₀ : X) (R : ℝ) :
    BddAbove {t : ℝ | ∃ x y : Metric.closedBall x₀ R, t = leipodist x y} := by
  refine bddAbove_leipodist_set_of_dist_le (D := 2 * max R 0) fun x y ↦ ?_
  have hx : dist (x : X) x₀ ≤ max R 0 :=
    le_trans (Metric.mem_closedBall.mp x.2) (le_max_left R 0)
  have hy : dist (y : X) x₀ ≤ max R 0 :=
    le_trans (Metric.mem_closedBall.mp y.2) (le_max_left R 0)
  have htri : dist (x : X) (y : X) ≤ dist (x : X) x₀ + dist x₀ (y : X) :=
    dist_triangle (x : X) x₀ (y : X)
  rw [dist_comm x₀ (y : X)] at htri
  change dist (x : X) (y : X) ≤ 2 * max R 0
  linarith

theorem leipodist_le_ballConvexityGap (x₀ : X) (R : ℝ)
    (x y : Metric.closedBall x₀ R) :
    leipodist x y ≤ ballConvexityGap x₀ R := by
  rw [ballConvexityGap_def]
  exact leipodist_le_convexityGap_of_bddAbove (bddAbove_closedBall_leipodist_set x₀ R) x y

theorem ballConvexityGap_nonneg (x₀ : X) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ ballConvexityGap x₀ R := by
  let p : Metric.closedBall x₀ R := ⟨x₀, Metric.mem_closedBall_self hR⟩
  have h := leipodist_le_ballConvexityGap x₀ R p p
  rwa [leipodist_self] at h

theorem ballConvexityGap_le_two_mul (x₀ : X) {R : ℝ} (hR : 0 ≤ R) :
    ballConvexityGap x₀ R ≤ 2 * R := by
  rw [ballConvexityGap_def, convexityGap_def]
  let p : Metric.closedBall x₀ R := ⟨x₀, Metric.mem_closedBall_self hR⟩
  refine csSup_le ⟨0, p, p, (leipodist_self p).symm⟩ fun t ht ↦ ?_
  rcases ht with ⟨x, y, rfl⟩
  have hx : dist (x : X) x₀ ≤ R := Metric.mem_closedBall.mp x.2
  have hy : dist (y : X) x₀ ≤ R := Metric.mem_closedBall.mp y.2
  have htri : dist (x : X) (y : X) ≤ dist (x : X) x₀ + dist x₀ (y : X) :=
    dist_triangle (x : X) x₀ (y : X)
  rw [dist_comm x₀ (y : X)] at htri
  have hd : dist x y ≤ 2 * R := by
    change dist (x : X) (y : X) ≤ 2 * R
    linarith
  exact le_trans (leipodist_le_dist x y) hd

theorem le_ballConvexityGap_of_forall {x₀ : X} {R : ℝ} {x y : X}
    (hx : x ∈ Metric.closedBall x₀ R) (hy : y ∈ Metric.closedBall x₀ R) {m : ℝ}
    (hm : ∀ z ∈ Metric.closedBall x₀ R, m ≤ max (dist x z) (dist y z)) :
    2 * m - dist x y ≤ ballConvexityGap x₀ R := by
  let x' : Metric.closedBall x₀ R := ⟨x, hx⟩
  let y' : Metric.closedBall x₀ R := ⟨y, hy⟩
  have h1 : 2 * m - dist x' y' ≤ leipodist x' y' :=
    le_leipodist_of_forall fun z ↦ hm z.1 z.2
  exact le_trans h1 (leipodist_le_ballConvexityGap x₀ R x' y')

/-! ### Remark 3.3: Quantitative $A$-Dense Subspace Comparison -/

theorem hyperdist_coe_le_hyperdist_subtype (S : Set X) (x y : S) :
    hyperdist (x : X) (y : X) ≤ hyperdist x y := by
  rw [hyperdist_def, hyperdist_def]
  have hsub : hyperdistRadiusSet x y ⊆ hyperdistRadiusSet (x : X) (y : X) := by
    intro r hr
    rw [mem_hyperdistRadiusSet_iff] at hr ⊢
    rcases hr with ⟨z, hzx, hzy⟩
    exact ⟨z.1, hzx, hzy⟩
  have hinf := csInf_le_csInf (bddBelow_hyperdistRadiusSet (x : X) (y : X))
    (hyperdistRadiusSet_nonempty x y) hsub
  linarith

theorem leipodist_coe_le_leipodist_subtype (S : Set X) (x y : S) :
    leipodist (x : X) (y : X) ≤ leipodist x y := by
  rw [leipodist_def, leipodist_def]
  have h := hyperdist_coe_le_hyperdist_subtype S x y
  change hyperdist (x : X) (y : X) - dist (x : X) (y : X) ≤
    hyperdist x y - dist (x : X) (y : X)
  linarith

theorem hyperdist_subtype_le_add_two_mul_of_dense {S : Set X} {A : ℝ}
    (hA : ∀ z : X, ∃ s ∈ S, dist z s ≤ A) (x y : S) :
    hyperdist x y ≤ hyperdist (x : X) (y : X) + 2 * A := by
  rw [hyperdist_def, hyperdist_def]
  have hinf : sInf (hyperdistRadiusSet x y) - A ≤
      sInf (hyperdistRadiusSet (x : X) (y : X)) := by
    refine le_csInf (hyperdistRadiusSet_nonempty (x : X) (y : X)) fun r hr ↦ ?_
    rw [mem_hyperdistRadiusSet_iff] at hr
    rcases hr with ⟨z, hzx, hzy⟩
    rw [Metric.mem_closedBall] at hzx hzy
    obtain ⟨s, hs, hzs⟩ := hA z
    have hmem : r + A ∈ hyperdistRadiusSet x y := by
      rw [mem_hyperdistRadiusSet_iff]
      refine ⟨⟨s, hs⟩, ?_, ?_⟩
      · rw [Metric.mem_closedBall]
        change dist s (x : X) ≤ r + A
        have htri := dist_triangle s z (x : X)
        rw [dist_comm z s] at hzs
        linarith
      · rw [Metric.mem_closedBall]
        change dist s (y : X) ≤ r + A
        have htri := dist_triangle s z (y : X)
        rw [dist_comm z s] at hzs
        linarith
    have hle := csInf_le (bddBelow_hyperdistRadiusSet x y) hmem
    linarith
  linarith

theorem leipodist_subtype_le_add_two_mul_of_dense {S : Set X} {A : ℝ}
    (hA : ∀ z : X, ∃ s ∈ S, dist z s ≤ A) (x y : S) :
    leipodist x y ≤ leipodist (x : X) (y : X) + 2 * A := by
  rw [leipodist_def, leipodist_def]
  have h := hyperdist_subtype_le_add_two_mul_of_dense hA x y
  change hyperdist x y - dist (x : X) (y : X) ≤
    hyperdist (x : X) (y : X) - dist (x : X) (y : X) + 2 * A
  linarith

theorem abs_leipodist_subtype_sub_le_two_mul_of_dense {S : Set X} {A : ℝ}
    (_hA0 : 0 ≤ A) (hA : ∀ z : X, ∃ s ∈ S, dist z s ≤ A) (x y : S) :
    |leipodist x y - leipodist (x : X) (y : X)| ≤ 2 * A := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [leipodist_subtype_le_add_two_mul_of_dense hA x y]
  · linarith [leipodist_coe_le_leipodist_subtype S x y]

/-! ### Proposition 3.6 and Errata Counterexample -/

private theorem bddBelow_sparsityDistSet (x₀ : X) (R : ℝ) :
    BddBelow (sparsityDistSet x₀ R) := by
  refine ⟨0, fun d hd ↦ ?_⟩
  rw [mem_sparsityDistSet_iff] at hd
  rcases hd with ⟨x, y, _, _, _, rfl⟩
  exact dist_nonneg

private theorem sparsityFunc_nonneg (x₀ : X) (R : ℝ) :
    0 ≤ sparsityFunc x₀ R := by
  rw [sparsityFunc_def]
  refine Real.sInf_nonneg fun d hd ↦ ?_
  rw [mem_sparsityDistSet_iff] at hd
  rcases hd with ⟨x, y, _, _, _, rfl⟩
  exact dist_nonneg

theorem sparsityFunc_le_dist {x₀ : X} {R : ℝ} {x y : X}
    (hx : x ∉ Metric.ball x₀ R) (hy : y ∉ Metric.ball x₀ R) (hxy : x ≠ y) :
    sparsityFunc x₀ R ≤ dist x y := by
  rw [sparsityFunc_def]
  exact csInf_le (bddBelow_sparsityDistSet x₀ R)
    (mem_sparsityDistSet_iff.mpr ⟨x, y, hx, hy, hxy, rfl⟩)

/-- The valid step in the proof of Proposition 3.6 (`sparse.tex`, lines 644–645): for any distinct
$x', x'' \in X \setminus B(x_0, R + s(R))$ and every $z \in X$, at least one of $d(x', z)$ or
$d(x'', z)$ is at least $s(R)$. -/
theorem sparsityFunc_le_max_dist_of_not_mem_ball {x₀ : X} {R : ℝ} {x' x'' : X}
    (hx' : x' ∉ Metric.ball x₀ (R + sparsityFunc x₀ R))
    (hx'' : x'' ∉ Metric.ball x₀ (R + sparsityFunc x₀ R))
    (hne : x' ≠ x'') (z : X) :
    sparsityFunc x₀ R ≤ max (dist x' z) (dist x'' z) := by
  have hs0 : 0 ≤ sparsityFunc x₀ R := sparsityFunc_nonneg x₀ R
  by_cases hz : z ∈ Metric.ball x₀ R
  · rw [Metric.mem_ball] at hz hx'
    push Not at hx'
    have htri : dist x' x₀ ≤ dist x' z + dist z x₀ := dist_triangle x' z x₀
    have h1 : sparsityFunc x₀ R ≤ dist x' z := by linarith
    exact le_trans h1 (le_max_left _ _)
  · have hx'R : x' ∉ Metric.ball x₀ R := by
      rw [Metric.mem_ball] at hx' ⊢
      push Not at hx' ⊢
      linarith
    have hx''R : x'' ∉ Metric.ball x₀ R := by
      rw [Metric.mem_ball] at hx'' ⊢
      push Not at hx'' ⊢
      linarith
    by_cases hzx' : z = x'
    · subst hzx'
      have h1 : sparsityFunc x₀ R ≤ dist x'' z :=
        sparsityFunc_le_dist hx''R hz hne.symm
      exact le_trans h1 (le_max_right _ _)
    · have h1 : sparsityFunc x₀ R ≤ dist x' z :=
        sparsityFunc_le_dist hx'R hz (Ne.symm hzx')
      exact le_trans h1 (le_max_left _ _)

/-- Consequently, for distinct $x', x'' \in X \setminus B(x_0, R + s(R))$, the hyperdistance
satisfies $hd(x', x'') \ge 2 s(R)$ (`sparse.tex`, lines 644–646). -/
theorem two_mul_sparsityFunc_le_hyperdist_of_not_mem_ball {x₀ : X} {R : ℝ} {x' x'' : X}
    (hx' : x' ∉ Metric.ball x₀ (R + sparsityFunc x₀ R))
    (hx'' : x'' ∉ Metric.ball x₀ (R + sparsityFunc x₀ R))
    (hne : x' ≠ x'') :
    2 * sparsityFunc x₀ R ≤ hyperdist x' x'' :=
  le_hyperdist_of_forall (sparsityFunc_le_max_dist_of_not_mem_ball hx' hx'' hne)

/-- The space of squares $X_2 = \{n^2 : n \in \mathbb{N}\} \subset \mathbb{R}$ (`sparse.tex`,
Example 2.1 / 3.1 with $q = 2$). -/
def squaresSpace : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, x = (n : ℝ) ^ 2}

theorem squaresSpace_def :
    squaresSpace = {x : ℝ | ∃ n : ℕ, x = (n : ℝ) ^ 2} := by
  rfl

@[simp]
theorem mem_squaresSpace_iff {x : ℝ} :
    x ∈ squaresSpace ↔ ∃ n : ℕ, x = (n : ℝ) ^ 2 := by
  rfl

/-- Base point $0 \in X_2$. -/
def squaresBasepoint : squaresSpace :=
  ⟨0, 0, by norm_num⟩

theorem sparsityFunc_squaresBasepoint_one :
    sparsityFunc squaresBasepoint 1 = 3 := by
  apply le_antisymm
  · let p1 : squaresSpace := ⟨1, 1, by norm_num⟩
    let p4 : squaresSpace := ⟨4, 2, by norm_num⟩
    have hp1 : p1 ∉ Metric.ball squaresBasepoint 1 := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change ¬ |(1 : ℝ) - 0| < 1
      norm_num
    have hp4 : p4 ∉ Metric.ball squaresBasepoint 1 := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change ¬ |(4 : ℝ) - 0| < 1
      norm_num
    have hne : p1 ≠ p4 := by
      intro h
      have h' : (p1 : ℝ) = (p4 : ℝ) := congrArg Subtype.val h
      norm_num [p1, p4] at h'
    have hle := sparsityFunc_le_dist hp1 hp4 hne
    have hdist : dist p1 p4 = 3 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(1 : ℝ) - 4| = 3
      norm_num
    linarith
  · rw [sparsityFunc_def]
    let p1 : squaresSpace := ⟨1, 1, by norm_num⟩
    let p4 : squaresSpace := ⟨4, 2, by norm_num⟩
    have hp1 : p1 ∉ Metric.ball squaresBasepoint 1 := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change ¬ |(1 : ℝ) - 0| < 1
      norm_num
    have hp4 : p4 ∉ Metric.ball squaresBasepoint 1 := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change ¬ |(4 : ℝ) - 0| < 1
      norm_num
    have hne : p1 ≠ p4 := by
      intro h
      have h' : (p1 : ℝ) = (p4 : ℝ) := congrArg Subtype.val h
      norm_num [p1, p4] at h'
    refine le_csInf ⟨dist p1 p4, mem_sparsityDistSet_iff.mpr ⟨p1, p4, hp1, hp4, hne, rfl⟩⟩
      fun d hd ↦ ?_
    rw [mem_sparsityDistSet_iff] at hd
    rcases hd with ⟨x, y, hx, hy, hxy, rfl⟩
    rcases x.2 with ⟨m, hm⟩
    rcases y.2 with ⟨n, hn⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hx hy
    change ¬ |(x : ℝ) - 0| < 1 at hx
    change ¬ |(y : ℝ) - 0| < 1 at hy
    rw [hm, sub_zero, abs_of_nonneg (sq_nonneg _)] at hx
    rw [hn, sub_zero, abs_of_nonneg (sq_nonneg _)] at hy
    push Not at hx hy
    have hm1 : 1 ≤ m := by
      by_contra! hm0
      interval_cases m
      norm_num at hx
    have hn1 : 1 ≤ n := by
      by_contra! hn0
      interval_cases n
      norm_num at hy
    have hmn : m ≠ n := by
      intro hEq
      apply hxy
      ext
      rw [hm, hn, hEq]
    rw [Subtype.dist_eq, Real.dist_eq, hm, hn]
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hdiff : 3 ≤ (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hdiff
    · have hnm1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hdiff : 3 ≤ (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by nlinarith
      rw [abs_of_nonneg (by linarith)]
      exact hdiff

/-- Errata counterexample to the intermediate sentence in the proof of Proposition 3.6
(`sparse.tex`, line 646, *"So for all $x', x'' \in X \setminus B(x_0, R + s(R))$, we have
$ld(x', x'') \ge s(R)$"*): on $X_2 = \{n^2 : n \in \mathbb{N}\}$ with $x_0 = 0$ and $R = 1$,
$s(1) = 3$ and $R + s(R) = 4$, yet for $x' = 9, x'' = 25 \in X_2 \setminus B(0, 4)$, the
intermediate point $z = 16 \in X_2$ gives $ld(9, 25) \le 2 < 3 = s(1)$. -/
theorem not_forall_leipodist_ge_sparsityFunc_on_squares :
    ¬ (∀ x' x'' : squaresSpace,
      x' ∉ Metric.ball squaresBasepoint (1 + sparsityFunc squaresBasepoint 1) →
      x'' ∉ Metric.ball squaresBasepoint (1 + sparsityFunc squaresBasepoint 1) →
      x' ≠ x'' →
      sparsityFunc squaresBasepoint 1 ≤ leipodist x' x'') := by
  intro H
  let x' : squaresSpace := ⟨9, 3, by norm_num⟩
  let x'' : squaresSpace := ⟨25, 5, by norm_num⟩
  let z : squaresSpace := ⟨16, 4, by norm_num⟩
  have hs : sparsityFunc squaresBasepoint 1 = 3 := sparsityFunc_squaresBasepoint_one
  have hx' : x' ∉ Metric.ball squaresBasepoint (1 + sparsityFunc squaresBasepoint 1) := by
    rw [hs, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change ¬ |(9 : ℝ) - 0| < 1 + 3
    norm_num
  have hx'' : x'' ∉ Metric.ball squaresBasepoint (1 + sparsityFunc squaresBasepoint 1) := by
    rw [hs, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change ¬ |(25 : ℝ) - 0| < 1 + 3
    norm_num
  have hne : x' ≠ x'' := by
    intro h
    have h' : (x' : ℝ) = (x'' : ℝ) := congrArg Subtype.val h
    norm_num [x', x''] at h'
  have hge : 3 ≤ leipodist x' x'' := by
    simpa [hs] using H x' x'' hx' hx'' hne
  have hle : leipodist x' x'' ≤ 2 * max (dist x' z) (dist x'' z) - dist x' x'' :=
    leipodist_le_of_point x' x'' z
  have hd1 : dist x' z = 7 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(9 : ℝ) - 16| = 7
    norm_num
  have hd2 : dist x'' z = 9 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(25 : ℝ) - 16| = 9
    norm_num
  have hd3 : dist x' x'' = 16 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(9 : ℝ) - 25| = 16
    norm_num
  rw [hd1, hd2, hd3] at hle
  norm_num at hle
  linarith

private lemma coe_le_limsup_atTop_of_forall_lt {f : ℝ → ℝ} {σ : ℝ}
    (h : ∀ c < σ, ∀ M : ℝ, ∃ R ≥ M, c ≤ f R) :
    (σ : EReal) ≤ limsup (fun R : ℝ ↦ (f R : EReal)) atTop := by
  have hc : ∀ c < σ, (c : EReal) ≤ limsup (fun R : ℝ ↦ (f R : EReal)) atTop := by
    intro c hc
    rw [Filter.limsup_eq]
    refine le_sInf fun a ha ↦ ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp ha
    obtain ⟨R, hRM, hcf⟩ := h c hc M
    exact le_trans (EReal.coe_le_coe_iff.mpr hcf) (hM R hRM)
  induction hlim : limsup (fun R : ℝ ↦ (f R : EReal)) atTop using EReal.rec with
  | bot =>
    have h1 := hc (σ - 1) (by linarith)
    rw [hlim] at h1
    exact absurd (le_bot_iff.mp h1) (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra! hr
    have h1 := hc ((σ + r) / 2) (by linarith)
    rw [hlim, EReal.coe_le_coe_iff] at h1
    linarith

private lemma ballConvexityGap_lower_bound_of_dense_point {S : Set X} {A : ℝ}
    (hA : ∀ z : X, ∃ s ∈ S, dist z s ≤ A) (x₀ : X) (s₀ s : S)
    (hρ : 0 < dist s s₀)
    (hs : 2 * dist (s₀ : X) x₀ ≤ dist s s₀)
    (hsp : 0 < sparsityFunc s₀ (dist s s₀ / 2)) :
    min (sparsityFunc s₀ (dist s s₀ / 2)) (dist s s₀ / 2) / 2 - 2 * A ≤
      ballConvexityGap x₀ (3 * dist s s₀) := by
  set ρ := dist s s₀
  let NN : Set ℝ := {d : ℝ | ∃ w : S, w ≠ s ∧ d = dist s w}
  set δ := sInf NN
  have hs0_ne : s₀ ≠ s := by
    intro hEq
    have h0 : dist s s₀ = 0 := by rw [hEq, dist_self]
    exact hρ.ne' h0
  have hρ_mem : ρ ∈ NN := ⟨s₀, hs0_ne, rfl⟩
  have hNN : NN.Nonempty := ⟨ρ, hρ_mem⟩
  have hbNN : BddBelow NN := by
    refine ⟨0, fun d hd ↦ ?_⟩
    rcases hd with ⟨w, _, rfl⟩
    exact dist_nonneg
  have hδ_le_ρ : δ ≤ ρ := csInf_le hbNN hρ_mem
  have hmin_le_δ : min (sparsityFunc s₀ (ρ / 2)) (ρ / 2) ≤ δ := by
    refine le_csInf hNN fun d hd ↦ ?_
    rcases hd with ⟨w, hws, rfl⟩
    by_cases hw : w ∈ Metric.ball s₀ (ρ / 2)
    · rw [Metric.mem_ball] at hw
      have htri : ρ ≤ dist s w + dist w s₀ := dist_triangle s w s₀
      exact le_trans (min_le_right _ _) (by linarith)
    · have hs_ball : s ∉ Metric.ball s₀ (ρ / 2) := by
        rw [Metric.mem_ball]
        change ¬ ρ < ρ / 2
        linarith
      exact le_trans (min_le_left _ _) (sparsityFunc_le_dist hs_ball hw hws.symm)
  have hδ_pos : 0 < δ :=
    lt_of_lt_of_le (lt_min hsp (by linarith)) hmin_le_δ
  obtain ⟨d, ⟨y, hys, rfl⟩, hdy⟩ :=
    exists_lt_of_csInf_lt hNN (by linarith : δ < (3 / 2) * δ)
  have hδ_le_sy : δ ≤ dist s y := csInf_le hbNN ⟨y, hys, rfl⟩
  have hs_mem : (s : X) ∈ Metric.closedBall x₀ (3 * ρ) := by
    rw [Metric.mem_closedBall]
    have htri : dist (s : X) x₀ ≤ dist (s : X) (s₀ : X) + dist (s₀ : X) x₀ :=
      dist_triangle (s : X) (s₀ : X) x₀
    change dist (s : X) x₀ ≤ 3 * ρ
    have hss0 : dist (s : X) (s₀ : X) = ρ := rfl
    linarith
  have hy_mem : (y : X) ∈ Metric.closedBall x₀ (3 * ρ) := by
    rw [Metric.mem_closedBall]
    have htri1 : dist (y : X) x₀ ≤ dist (y : X) (s : X) + dist (s : X) x₀ :=
      dist_triangle (y : X) (s : X) x₀
    have htri2 : dist (s : X) x₀ ≤ dist (s : X) (s₀ : X) + dist (s₀ : X) x₀ :=
      dist_triangle (s : X) (s₀ : X) x₀
    have hys_eq : dist (y : X) (s : X) = dist s y := dist_comm (y : X) (s : X)
    have hss0 : dist (s : X) (s₀ : X) = ρ := rfl
    linarith
  have hfor : ∀ z ∈ Metric.closedBall x₀ (3 * ρ),
      δ - A ≤ max (dist (s : X) z) (dist (y : X) z) := by
    intro z _
    obtain ⟨w, hwS, hzw⟩ := hA z
    let w' : S := ⟨w, hwS⟩
    by_cases hw' : w' = s
    · have hzs : dist z (s : X) ≤ A := by
        have hEq : w = (s : X) := congrArg Subtype.val hw'
        rwa [← hEq]
      have htri : dist (s : X) (y : X) ≤ dist (s : X) z + dist z (y : X) :=
        dist_triangle (s : X) z (y : X)
      rw [dist_comm (s : X) z, dist_comm z (y : X)] at htri
      have hsy_eq : dist (s : X) (y : X) = dist s y := rfl
      have h1 : δ - A ≤ dist (y : X) z := by linarith
      exact le_trans h1 (le_max_right _ _)
    · have hsw : δ ≤ dist (s : X) w := csInf_le hbNN ⟨w', hw', rfl⟩
      have htri : dist (s : X) w ≤ dist (s : X) z + dist z w :=
        dist_triangle (s : X) z w
      have h1 : δ - A ≤ dist (s : X) z := by linarith
      exact le_trans h1 (le_max_left _ _)
  have hgap := le_ballConvexityGap_of_forall hs_mem hy_mem hfor
  have hsy_eq : dist (s : X) (y : X) = dist s y := rfl
  linarith

/-- **Proposition 3.6** (`\label{tryp/sparsity}`, `sparse.tex`, lines 634–662), general
quasi-sparse form: if $S \subseteq X$ is an $A$-dense sparse skeleton of $X$ whose sparsity order
at $s_0 \in S$ is $0 < \sigma \le 1$, then $\overline{\tau}(X) \ge \sigma$ at any basepoint
$x_0 \in X$. -/
theorem proposition_3_6_quasiSparse_upperTryposityOrder_ge {S : Set X} {A σ : ℝ}
    (x₀ : X) (s₀ : S) (_hA0 : 0 ≤ A) (hA : ∀ z : X, ∃ s ∈ S, dist z s ≤ A)
    (hsp : IsSparseAtInfinityAt s₀) (hord : HasSparsityOrderAt s₀ σ)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    (σ : EReal) ≤ upperTryposityOrder x₀ := by
  rw [upperTryposityOrder_def]
  rw [isSparseAtInfinityAt_iff] at hsp
  refine coe_le_limsup_atTop_of_forall_lt fun c hc M ↦ ?_
  let σ' := max c (σ / 2)
  have hcσ' : c ≤ σ' := le_max_left _ _
  have hσ'0 : 0 < σ' := lt_of_lt_of_le (by linarith) (le_max_right c (σ / 2))
  have hσ'lt : σ' < σ := max_lt hc (by linarith)
  let ε := (σ - σ') / 2
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hσε0 : 0 < σ - ε := by dsimp [ε]; linarith
  have hσε1 : σ - ε ≤ 1 := by linarith
  rw [hasSparsityOrderAt_iff] at hord
  have hev : ∀ᶠ r in atTop, σ - ε < sparsityRatio s₀ r :=
    hord.eventually (eventually_gt_nhds (by linarith))
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp hev
  let C := (σ - ε) * Real.log 6 + Real.log 4
  let R₀ := max (2 * max r₁ 2)
    (max (2 * dist (s₀ : X) x₀)
      (max (max M 6)
        (max (2 * Real.exp (Real.log (8 * |A| + 1) / (σ - ε)))
          (Real.exp (C / ε)))))
  obtain ⟨d, hdR₀⟩ := hsp.1 R₀
  rw [mem_sparsityDistSet_iff] at hdR₀
  rcases hdR₀ with ⟨s, _, hsR₀, _, _, _⟩
  set ρ := dist s s₀
  have hR₀_le_ρ : R₀ ≤ ρ := by
    rw [Metric.mem_ball] at hsR₀
    push Not at hsR₀
    exact hsR₀
  have h1 : 2 * max r₁ 2 ≤ R₀ := le_max_left _ _
  have h2 : 2 * dist (s₀ : X) x₀ ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : max M 6 ≤ R₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h4 : 2 * Real.exp (Real.log (8 * |A| + 1) / (σ - ε)) ≤ R₀ :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h5 : Real.exp (C / ε) ≤ R₀ :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  set r := ρ / 2
  have hr_ge_r1 : r₁ ≤ r := by
    have : 2 * r₁ ≤ 2 * max r₁ 2 := by linarith [le_max_left r₁ 2]
    dsimp [r]
    linarith
  have hr_ge_2 : 2 ≤ r := by
    have : 2 * 2 ≤ 2 * max r₁ 2 := by linarith [le_max_right r₁ 2]
    dsimp [r]
    linarith
  have hρ_pos : 0 < ρ := by dsimp [r] at hr_ge_2; linarith
  have hlog_r_pos : 0 < Real.log r := Real.log_pos (by linarith)
  have hratio : σ - ε < sparsityRatio s₀ r := hr₁ r hr_ge_r1
  rw [sparsityRatio_def, lt_div_iff₀ hlog_r_pos] at hratio
  have hsp_pos : 0 < sparsityFunc s₀ r := by
    have hnonneg := sparsityFunc_nonneg s₀ r
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · exfalso
      rw [← h0, Real.log_zero] at hratio
      have : 0 < (σ - ε) * Real.log r := mul_pos hσε0 hlog_r_pos
      linarith
    · exact hpos
  have hrpow_pos : 0 < r ^ (σ - ε) := Real.rpow_pos_of_pos (by linarith) (σ - ε)
  have hrpow_le_sp : r ^ (σ - ε) ≤ sparsityFunc s₀ r := by
    rw [← Real.log_le_log_iff hrpow_pos hsp_pos, Real.log_rpow (by linarith)]
    exact le_of_lt hratio
  have hrpow_le_r : r ^ (σ - ε) ≤ r := by
    calc
      r ^ (σ - ε) ≤ r ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hσε1
      _ = r := Real.rpow_one r
  have hrpow_le_min : r ^ (σ - ε) ≤ min (sparsityFunc s₀ r) r :=
    le_min hrpow_le_sp hrpow_le_r
  have h8A : 8 * A + 1 ≤ r ^ (σ - ε) := by
    have h8A_abs : 8 * A + 1 ≤ 8 * |A| + 1 := by linarith [le_abs_self A]
    have hexp_le : Real.exp (Real.log (8 * |A| + 1) / (σ - ε)) ≤ r := by
      dsimp [r]
      linarith
    have hlog_le := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, div_le_iff₀ hσε0, mul_comm (Real.log r) (σ - ε)] at hlog_le
    have hpos8 : 0 < 8 * |A| + 1 := by positivity
    have hr_pos : 0 < r := by linarith [hr_ge_2]
    rw [← Real.log_rpow hr_pos, Real.log_le_log_iff hpos8 hrpow_pos] at hlog_le
    linarith
  have hgap_ge := ballConvexityGap_lower_bound_of_dense_point hA x₀ s₀ s hρ_pos
    (by linarith) hsp_pos
  have hgap_rpow : r ^ (σ - ε) / 4 ≤ ballConvexityGap x₀ (3 * ρ) := by
    change min (sparsityFunc s₀ r) r / 2 - 2 * A ≤ ballConvexityGap x₀ (3 * ρ) at hgap_ge
    linarith
  refine ⟨3 * ρ, ?_, ?_⟩
  · have : M ≤ R₀ := le_trans (le_max_left M 6) h3
    linarith
  · rw [tryposityRatio_def]
    have h6_le_R₀ : 6 ≤ R₀ := le_trans (le_max_right M 6) h3
    have h3ρ_gt_1 : 1 < 3 * ρ := by linarith
    have hlog3ρ_pos : 0 < Real.log (3 * ρ) := Real.log_pos h3ρ_gt_1
    rw [le_div_iff₀ hlog3ρ_pos]
    have hdiv4_pos : 0 < r ^ (σ - ε) / 4 := by positivity
    have hgap_pos : 0 < ballConvexityGap x₀ (3 * ρ) := lt_of_lt_of_le hdiv4_pos hgap_rpow
    have hlog_gap : Real.log (r ^ (σ - ε) / 4) ≤ Real.log (ballConvexityGap x₀ (3 * ρ)) :=
      Real.log_le_log hdiv4_pos hgap_rpow
    have hlog_eq : Real.log (r ^ (σ - ε) / 4) =
        (σ - ε) * Real.log (3 * ρ) - C := by
      have hr_eq : r = (3 * ρ) / 6 := by dsimp [r]; ring
      rw [Real.log_div hrpow_pos.ne' (by norm_num), Real.log_rpow (by linarith),
        hr_eq, Real.log_div (by linarith) (by norm_num)]
      dsimp [C]
      ring
    have hC_le : C ≤ ε * Real.log (3 * ρ) := by
      have hexp_le : Real.exp (C / ε) ≤ 3 * ρ := by linarith
      have hlog_le := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp, div_le_iff₀ hε0] at hlog_le
      linarith
    have hσ'_eq : (σ - ε) * Real.log (3 * ρ) - ε * Real.log (3 * ρ) =
        σ' * Real.log (3 * ρ) := by
      dsimp [ε]
      ring
    have hc_le : c * Real.log (3 * ρ) ≤ σ' * Real.log (3 * ρ) :=
      mul_le_mul_of_nonneg_right hcσ' hlog3ρ_pos.le
    linarith

/-- **Proposition 3.6** (`\label{tryp/sparsity}`, `sparse.tex`, lines 634–662) for a sparse metric
space $X$: if $X$ has sparsity order $0 < \sigma \le 1$ at $x_0 \in X$, then
$\overline{\tau}(X) \ge \sigma$. -/
theorem proposition_3_6_upperTryposityOrder_ge_sparsityOrder (x₀ : X) {σ : ℝ}
    (hsp : IsSparseAtInfinityAt x₀) (hord : HasSparsityOrderAt x₀ σ)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    (σ : EReal) ≤ upperTryposityOrder x₀ := by
  let s₀ : (univ : Set X) := ⟨x₀, mem_univ x₀⟩
  have hsp_univ : IsSparseAtInfinityAt s₀ := by
    rw [isSparseAtInfinityAt_iff] at hsp ⊢
    refine ⟨fun R ↦ ?_, ?_⟩
    · obtain ⟨d, hd⟩ := hsp.1 R
      rw [mem_sparsityDistSet_iff] at hd
      rcases hd with ⟨x, y, hx, hy, hxy, rfl⟩
      refine ⟨dist (⟨x, mem_univ x⟩ : (univ : Set X)) ⟨y, mem_univ y⟩,
        mem_sparsityDistSet_iff.mpr ⟨⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩, hx, hy, ?_, rfl⟩⟩
      intro hEq
      exact hxy (congrArg Subtype.val hEq)
    · have hfun : sparsityFunc s₀ = sparsityFunc x₀ := by
        ext R
        rw [sparsityFunc_def, sparsityFunc_def]
        congr 1
        ext d
        simp only [mem_sparsityDistSet_iff]
        constructor
        · rintro ⟨x, y, hx, hy, hxy, rfl⟩
          exact ⟨x.1, y.1, hx, hy, fun h ↦ hxy (Subtype.ext h), rfl⟩
        · rintro ⟨x, y, hx, hy, hxy, rfl⟩
          exact ⟨⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩, hx, hy,
            fun h ↦ hxy (congrArg Subtype.val h), rfl⟩
      rw [hfun]
      exact hsp.2
  have hord_univ : HasSparsityOrderAt s₀ σ := by
    rw [hasSparsityOrderAt_iff] at hord ⊢
    have hfun : sparsityRatio s₀ = sparsityRatio x₀ := by
      ext R
      rw [sparsityRatio_def, sparsityRatio_def]
      congr 2
      rw [sparsityFunc_def, sparsityFunc_def]
      congr 1
      ext d
      simp only [mem_sparsityDistSet_iff]
      constructor
      · rintro ⟨x, y, hx, hy, hxy, rfl⟩
        exact ⟨x.1, y.1, hx, hy, fun h ↦ hxy (Subtype.ext h), rfl⟩
      · rintro ⟨x, y, hx, hy, hxy, rfl⟩
        exact ⟨⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩, hx, hy,
          fun h ↦ hxy (congrArg Subtype.val h), rfl⟩
    rwa [hfun]
  exact proposition_3_6_quasiSparse_upperTryposityOrder_ge x₀ s₀ le_rfl
    (fun z ↦ ⟨z, mem_univ z, by simp⟩) hsp_univ hord_univ hσ0 hσ1

/-- **Proposition 3.6** (`\label{tryp/sparsity}`, `sparse.tex`, lines 634–637), bundled skeleton
form: if $S \subseteq X$ is a sparse skeleton of $X$ with sparsity order $0 < \sigma \le 1$, then
$\overline{\tau}(X) \ge \sigma$ relative to every basepoint $x_0 \in X$. -/
theorem proposition_3_6_upperTryposityOrder_ge_of_isSparseSkeleton {S : Set X}
    (hS : IsSparseSkeleton S) {σ : ℝ} (hord : HasSparsityOrder S σ)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (x₀ : X) :
    (σ : EReal) ≤ upperTryposityOrder x₀ := by
  rw [isSparseSkeleton_iff] at hS
  rcases hS with ⟨hS_sparse, A, hA0, hA⟩
  rw [isSparseAtInfinity_iff] at hS_sparse
  rcases hS_sparse with ⟨s₀, hsp⟩
  have hord_s₀ : HasSparsityOrderAt s₀ σ := (hasSparsityOrder_iff.mp hord).2 s₀
  exact proposition_3_6_quasiSparse_upperTryposityOrder_ge x₀ s₀ hA0 hA hsp hord_s₀ hσ0 hσ1

/-- **Proposition 3.6** (`\label{tryp/sparsity}`, `sparse.tex`, lines 634–637) via an existential
sparse skeleton witness: if $X$ admits a sparse skeleton of sparsity order $0 < \sigma \le 1$, then
$\overline{\tau}(X) \ge \sigma$ relative to every basepoint $x_0 \in X$. -/
theorem proposition_3_6_upperTryposityOrder_ge_of_exists_isSparseSkeleton
    {σ : ℝ} (h : ∃ S : Set X, IsSparseSkeleton S ∧ HasSparsityOrder S σ)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (x₀ : X) :
    (σ : EReal) ≤ upperTryposityOrder x₀ := by
  rcases h with ⟨S, hS, hord⟩
  exact proposition_3_6_upperTryposityOrder_ge_of_isSparseSkeleton hS hord hσ0 hσ1 x₀

/-! ### Section 3 Examples -/

/-- The exponential space $\{0\} \cup \{2^n : n \ge 1\} \subset \mathbb{R}$ from Example 3.2
(`\label{trypexp}`, `sparse.tex`, lines 587–599). -/
def trypExpTwoSpace : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (2 : ℝ) ^ n}

theorem trypExpTwoSpace_def :
    trypExpTwoSpace = {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (2 : ℝ) ^ n} := by
  rfl

@[simp]
theorem mem_trypExpTwoSpace_iff {x : ℝ} :
    x ∈ trypExpTwoSpace ↔ x = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ x = (2 : ℝ) ^ n := by
  rfl

theorem pow_two_mem_trypExpTwoSpace {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) ^ n) ∈ trypExpTwoSpace :=
  Or.inr ⟨n, hn, rfl⟩

/-- On `trypExpTwoSpace`, consecutive powers $2^n$ and $2^{n+1}$ ($n \ge 1$) have leipodistance
$2^n$ (`sparse.tex`, lines 588–591). -/
theorem leipodist_expTwoSpace_succ {n : ℕ} (hn : 1 ≤ n) :
    leipodist (⟨(2 : ℝ) ^ n, pow_two_mem_trypExpTwoSpace hn⟩ : trypExpTwoSpace)
      ⟨(2 : ℝ) ^ (n + 1), pow_two_mem_trypExpTwoSpace (by omega)⟩ = (2 : ℝ) ^ n := by
  let x : trypExpTwoSpace := ⟨(2 : ℝ) ^ n, pow_two_mem_trypExpTwoSpace hn⟩
  let y : trypExpTwoSpace := ⟨(2 : ℝ) ^ (n + 1), pow_two_mem_trypExpTwoSpace (by omega)⟩
  have hxy : dist x y = (2 : ℝ) ^ n := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(2 : ℝ) ^ n - (2 : ℝ) ^ (n + 1)| = (2 : ℝ) ^ n
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    rw [hpow, abs_sub_comm, abs_of_nonneg (by linarith)]
    ring
  apply le_antisymm
  · exact le_trans (leipodist_le_dist x y) hxy.le
  · have hfor : ∀ z : trypExpTwoSpace, (2 : ℝ) ^ n ≤ max (dist x z) (dist y z) := by
      intro z
      rcases z.2 with hz0 | ⟨k, _, hzk⟩
      · have hyz : (2 : ℝ) ^ n ≤ dist y z := by
          rw [Subtype.dist_eq, Real.dist_eq]
          change (2 : ℝ) ^ n ≤ |(2 : ℝ) ^ (n + 1) - (z : ℝ)|
          have hz0' : (z : ℝ) = 0 := hz0
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
          have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
          rw [hz0', sub_zero, hpow, abs_of_nonneg (by linarith)]
          linarith
        exact le_trans hyz (le_max_right _ _)
      · rcases le_or_gt k n with hkn | hnk
        · have hkle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n :=
            pow_le_pow_right₀ (by norm_num) hkn
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
          have hyz : (2 : ℝ) ^ n ≤ dist y z := by
            rw [Subtype.dist_eq, Real.dist_eq]
            change (2 : ℝ) ^ n ≤ |(2 : ℝ) ^ (n + 1) - (z : ℝ)|
            have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
            rw [hzk, hpow, abs_of_nonneg (by linarith)]
            linarith
          exact le_trans hyz (le_max_right _ _)
        · have hnk1 : n + 1 ≤ k := Nat.succ_le_of_lt hnk
          have hge : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ k :=
            pow_le_pow_right₀ (by norm_num) hnk1
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
          have hxz : (2 : ℝ) ^ n ≤ dist x z := by
            rw [Subtype.dist_eq, Real.dist_eq]
            change (2 : ℝ) ^ n ≤ |(2 : ℝ) ^ n - (z : ℝ)|
            have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
            rw [hzk, abs_sub_comm, abs_of_nonneg (by linarith)]
            linarith
          exact le_trans hxz (le_max_left _ _)
    have hle := le_leipodist_of_forall hfor
    linarith

/-- Example 3.3 (`\label{mountainrange}`, `sparse.tex`, lines 610–618): every pair of points in the
nonnegative halfline $[0, \infty)$ has leipodistance $0$ because their midpoint lies in
$[0, \infty)$. -/
@[simp]
theorem leipodist_Ici_zero (x y : Ici (0 : ℝ)) :
    leipodist x y = 0 := by
  have hm : ((x : ℝ) + (y : ℝ)) / 2 ∈ Ici (0 : ℝ) := by
    rw [mem_Ici]
    have hx : (0 : ℝ) ≤ (x : ℝ) := x.2
    have hy : (0 : ℝ) ≤ (y : ℝ) := y.2
    linarith
  let m : Ici (0 : ℝ) := ⟨((x : ℝ) + (y : ℝ)) / 2, hm⟩
  refine leipodist_eq_zero_of_midpoint (z := m) ?_ ?_
  · rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    change |(x : ℝ) - ((x : ℝ) + (y : ℝ)) / 2| = |(x : ℝ) - (y : ℝ)| / 2
    have hEq : (x : ℝ) - ((x : ℝ) + (y : ℝ)) / 2 = ((x : ℝ) - (y : ℝ)) / 2 := by ring
    rw [hEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    change |(y : ℝ) - ((x : ℝ) + (y : ℝ)) / 2| = |(x : ℝ) - (y : ℝ)| / 2
    have hEq : (y : ℝ) - ((x : ℝ) + (y : ℝ)) / 2 = ((y : ℝ) - (x : ℝ)) / 2 := by ring
    rw [hEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]

/-- The convexity gap of the nonnegative halfline $[0, \infty)$ is $0$ (`sparse.tex`,
line 617). -/
@[simp]
theorem convexityGap_Ici_zero :
    convexityGap (Ici (0 : ℝ)) = 0 := by
  rw [convexityGap_def]
  have hset : {t : ℝ | ∃ x y : Ici (0 : ℝ), t = leipodist x y} = {0} := by
    ext t
    simp only [mem_singleton_iff, leipodist_Ici_zero]
    exact ⟨fun ⟨_, _, ht⟩ ↦ ht, fun ht ↦ ⟨⟨0, le_rfl⟩, ⟨0, le_rfl⟩, ht⟩⟩
  rw [hset, csSup_singleton]

/-- The union-of-intervals space $X = \{0\} \cup \bigcup_{k=1}^\infty [2^{2k}, 2^{2k+1}]$ from
Example 3.8 (`sparse.tex`, lines 676–680). -/
def unionIntervalsSpace : Set ℝ :=
  {0} ∪ ⋃ k : ℕ, Icc ((2 : ℝ) ^ (2 * (k + 1))) ((2 : ℝ) ^ (2 * (k + 1) + 1))

theorem unionIntervalsSpace_def :
    unionIntervalsSpace =
      {0} ∪ ⋃ k : ℕ, Icc ((2 : ℝ) ^ (2 * (k + 1))) ((2 : ℝ) ^ (2 * (k + 1) + 1)) := by
  rfl

/-- Example 3.8 (`sparse.tex`, lines 676–680): the space
$X = \{0\} \cup \bigcup_{k=1}^\infty [2^{2k}, 2^{2k+1}]$ is not quasi-sparse, because for any
$A$-dense subset $S \subseteq X$, the intervals $[2^{2k}, 2^{2k+1}]$ contain pairs of distinct
points of $S$ at bounded distance $\le 4 A + 1$ arbitrarily far from the basepoint. -/
theorem not_isQuasiSparse_unionIntervalsSpace :
    ¬ IsQuasiSparse unionIntervalsSpace := by
  intro hqs
  rw [isQuasiSparse_iff] at hqs
  rcases hqs with ⟨S, hskel⟩
  rw [isSparseSkeleton_iff] at hskel
  rcases hskel with ⟨hspS, A, hA0, hA⟩
  rw [isSparseAtInfinity_iff] at hspS
  rcases hspS with ⟨s₀, hsp⟩
  rw [isSparseAtInfinityAt_iff] at hsp
  have hev : ∀ᶠ R in atTop, 4 * A + 2 < sparsityFunc s₀ R :=
    hsp.2.eventually (eventually_gt_atTop (4 * A + 2))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  let B := max R₀ (max (2 * A + 1) (R₀ + |(s₀ : ℝ)| + A + 1))
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ (2 * (k + 1)) := by
    have h1 : (k : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k ≤ 2 * (k + 1))
    have h2 : ((2 * (k + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * (k + 1)) := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := 2 * (k + 1)))
    linarith
  have hB_le : B ≤ (2 : ℝ) ^ (2 * (k + 1)) := le_trans (le_of_lt hk) hk_pow
  have h2A_le : 2 * A + 1 ≤ (2 : ℝ) ^ (2 * (k + 1)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_le
  have hR₀_shift : R₀ + |(s₀ : ℝ)| + A + 1 ≤ (2 : ℝ) ^ (2 * (k + 1)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB_le
  let p₁_val : ℝ := (2 : ℝ) ^ (2 * (k + 1))
  let p₂_val : ℝ := (2 : ℝ) ^ (2 * (k + 1)) + (2 * A + 1)
  have hp₁_mem : p₁_val ∈ unionIntervalsSpace := by
    right
    rw [mem_iUnion]
    refine ⟨k, le_rfl, ?_⟩
    dsimp [p₁_val]
    have : (2 : ℝ) ^ (2 * (k + 1) + 1) = 2 * (2 : ℝ) ^ (2 * (k + 1)) := by ring
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (k + 1)) := by positivity
    linarith
  have hp₂_mem : p₂_val ∈ unionIntervalsSpace := by
    right
    rw [mem_iUnion]
    refine ⟨k, ?_, ?_⟩
    · dsimp [p₂_val]
      linarith
    · dsimp [p₂_val]
      have : (2 : ℝ) ^ (2 * (k + 1) + 1) = 2 * (2 : ℝ) ^ (2 * (k + 1)) := by ring
      linarith
  let p₁ : unionIntervalsSpace := ⟨p₁_val, hp₁_mem⟩
  let p₂ : unionIntervalsSpace := ⟨p₂_val, hp₂_mem⟩
  obtain ⟨s₁, hs₁S, hp₁s₁⟩ := hA p₁
  obtain ⟨s₂, hs₂S, hp₂s₂⟩ := hA p₂
  let u₁ : S := ⟨s₁, hs₁S⟩
  let u₂ : S := ⟨s₂, hs₂S⟩
  have hdist1 : |(p₁_val - (s₁ : ℝ))| ≤ A := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hp₁s₁
  have hdist2 : |(p₂_val - (s₂ : ℝ))| ≤ A := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hp₂s₂
  have hs₁_ge : p₁_val - A ≤ (s₁ : ℝ) := by linarith [(abs_le.mp hdist1).2]
  have hs₂_ge : p₂_val - A ≤ (s₂ : ℝ) := by linarith [(abs_le.mp hdist2).2]
  have hu₁_ball : u₁ ∉ Metric.ball s₀ R₀ := by
    rw [Metric.mem_ball, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq]
    push Not
    have hs0_le : ((s₀ : unionIntervalsSpace) : ℝ) ≤ |((s₀ : unionIntervalsSpace) : ℝ)| :=
      le_abs_self _
    have hdiff : R₀ ≤ (s₁ : ℝ) - ((s₀ : unionIntervalsSpace) : ℝ) := by
      dsimp [p₁_val] at hs₁_ge
      linarith
    exact le_trans hdiff (le_abs_self _)
  have hu₂_ball : u₂ ∉ Metric.ball s₀ R₀ := by
    rw [Metric.mem_ball, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq]
    push Not
    have hs0_le : ((s₀ : unionIntervalsSpace) : ℝ) ≤ |((s₀ : unionIntervalsSpace) : ℝ)| :=
      le_abs_self _
    have hdiff : R₀ ≤ (s₂ : ℝ) - ((s₀ : unionIntervalsSpace) : ℝ) := by
      dsimp [p₂_val, p₁_val] at hs₂_ge
      linarith
    exact le_trans hdiff (le_abs_self _)
  have hp₁p₂ : dist p₁ p₂ = 2 * A + 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |p₁_val - p₂_val| = 2 * A + 1
    have hEq : p₁_val - p₂_val = -(2 * A + 1) := by dsimp [p₁_val, p₂_val]; ring
    rw [hEq, abs_neg, abs_of_nonneg (by linarith)]
  have hu₁u₂_ge : 1 ≤ dist u₁ u₂ := by
    have htri1 : dist p₁ p₂ ≤ dist p₁ s₁ + dist s₁ p₂ := dist_triangle p₁ s₁ p₂
    have htri2 : dist s₁ p₂ ≤ dist s₁ s₂ + dist s₂ p₂ := dist_triangle s₁ s₂ p₂
    rw [dist_comm s₂ p₂] at htri2
    have hEq : dist u₁ u₂ = dist s₁ s₂ := rfl
    linarith
  have hu₁u₂_ne : u₁ ≠ u₂ := by
    intro hEq
    rw [hEq, dist_self] at hu₁u₂_ge
    linarith
  have hu₁u₂_le : dist u₁ u₂ ≤ 4 * A + 1 := by
    have htri1 : dist s₁ s₂ ≤ dist s₁ p₁ + dist p₁ s₂ := dist_triangle s₁ p₁ s₂
    have htri2 : dist p₁ s₂ ≤ dist p₁ p₂ + dist p₂ s₂ := dist_triangle p₁ p₂ s₂
    rw [dist_comm s₁ p₁] at htri1
    have hEq : dist u₁ u₂ = dist s₁ s₂ := rfl
    linarith
  have hsp_le : sparsityFunc s₀ R₀ ≤ dist u₁ u₂ :=
    sparsityFunc_le_dist hu₁_ball hu₂_ball hu₁u₂_ne
  have hsp_gt : 4 * A + 2 < sparsityFunc s₀ R₀ := hR₀ R₀ le_rfl
  linarith

end Papers.arxiv_2606_12202
