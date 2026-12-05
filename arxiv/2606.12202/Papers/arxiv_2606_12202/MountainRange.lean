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
public import Papers.arxiv_2606_12202.SparseSpaces
public import Papers.arxiv_2606_12202.Tryposity
public import Papers.arxiv_2606_12202.TryposityExamples
import Papers.arxiv_2606_12202.TryposityGeneral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Section 3 Mountain Range Examples (Examples 3.4 and 3.5)

This module formalizes Examples 3.4 and 3.5 (`\label{mountainrange}`,
`sparse.tex:610–632`) of William Geller and Michał Misiurewicz, *Sparse metric spaces and sparse
ends* (`arXiv:2606.12202v1`):

* **Example 3.4**: the Mountain Range $M \subset \mathbb{R}^2$ has
  tryposity order at infinity $\tau(M) = 1$, while its horizontal projection
  $\pi : M \to [0, \infty)$ is bi-Lipschitz (hence a quasi-isometry) and $\tau([0, \infty)) = 0$.
* **Example 3.5**: the sparse Mountain Range $M' \subset M$ is sparse
  at infinity with $\sigma(M') = 1 / 2$ and $\tau(M') = 1$, while its horizontal projection onto
  the $x$-axis has $\tau = 1 / 2$.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### Examples 3.4 & 3.5: Mountain Range -/

/-- Piecewise-linear height profile of the Mountain Range $M \subset \mathbb{R}^2$ from Example 3.4
(`\label{mountainrange}`, `sparse.tex:610–618`): $0$ for $t \le 0$, and
$2^n - 2 |t - \frac{3}{2} 2^n|$ for $t \in [2^n, 2^{n+1}]$ ($n \in \mathbb{Z}$). -/
noncomputable def mountainHeight (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let n : ℤ := ⌊Real.logb 2 t⌋
    (2 : ℝ) ^ n - 2 * |t - (3 / 2) * (2 : ℝ) ^ n|

theorem mountainHeight_def (t : ℝ) :
    mountainHeight t =
      if t ≤ 0 then 0
      else
        let n : ℤ := ⌊Real.logb 2 t⌋
        (2 : ℝ) ^ n - 2 * |t - (3 / 2) * (2 : ℝ) ^ n| := by
  rfl

@[simp]
theorem mountainHeight_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    mountainHeight t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

private theorem zpow_floor_logb_two_bounds {t : ℝ} (ht : 0 < t) :
    (2 : ℝ) ^ ⌊Real.logb 2 t⌋ ≤ t ∧ t < (2 : ℝ) ^ (⌊Real.logb 2 t⌋ + 1) := by
  set n : ℤ := ⌊Real.logb 2 t⌋
  have h1 : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 t :=
    Real.rpow_le_rpow_of_exponent_le one_lt_two.le (Int.floor_le _)
  have h2 : (2 : ℝ) ^ Real.logb 2 t < (2 : ℝ) ^ ((n : ℝ) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Int.lt_floor_add_one _)
  rw [Real.rpow_intCast] at h1
  rw [← Int.cast_one, ← Int.cast_add, Real.rpow_intCast] at h2
  rw [Real.rpow_logb zero_lt_two (by norm_num) ht] at h1 h2
  exact ⟨h1, h2⟩

private theorem floor_logb_two_eq_of_mem_Ico {n : ℤ} {t : ℝ}
    (h1 : (2 : ℝ) ^ n ≤ t) (h2 : t < (2 : ℝ) ^ (n + 1)) :
    ⌊Real.logb 2 t⌋ = n := by
  have ht : 0 < t := (zpow_pos zero_lt_two n).trans_le h1
  obtain ⟨hb1, hb2⟩ := zpow_floor_logb_two_bounds ht
  have hlt1 : ⌊Real.logb 2 t⌋ < n + 1 :=
    (zpow_lt_zpow_iff_right₀ one_lt_two).mp (hb1.trans_lt h2)
  have hlt2 : n < ⌊Real.logb 2 t⌋ + 1 :=
    (zpow_lt_zpow_iff_right₀ one_lt_two).mp (h1.trans_lt hb2)
  omega

theorem mountainHeight_eq_of_mem_Icc {n : ℤ} {t : ℝ}
    (h1 : (2 : ℝ) ^ n ≤ t) (h2 : t ≤ (2 : ℝ) ^ (n + 1)) :
    mountainHeight t = (2 : ℝ) ^ n - 2 * |t - (3 / 2) * (2 : ℝ) ^ n| := by
  have ht : 0 < t := (zpow_pos zero_lt_two n).trans_le h1
  rw [mountainHeight_def, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt ht h).elim]
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · have hfl : ⌊Real.logb 2 ((2 : ℝ) ^ (n + 1))⌋ = n + 1 :=
      floor_logb_two_eq_of_mem_Ico le_rfl (zpow_lt_zpow_right₀ one_lt_two (lt_add_one (n + 1)))
    dsimp only; rw [hfl]
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
      rw [zpow_add_one₀ (by norm_num)]; ring
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := (zpow_pos zero_lt_two n).le
    have hL : |(2 : ℝ) ^ (n + 1) - (3 / 2) * (2 : ℝ) ^ (n + 1)| = (2 : ℝ) ^ n := by
      rw [hpow, show 2 * (2 : ℝ) ^ n - 3 / 2 * (2 * (2 : ℝ) ^ n) = -(2 : ℝ) ^ n by ring,
        abs_neg, abs_of_nonneg hpos]
    have hR : |(2 : ℝ) ^ (n + 1) - (3 / 2) * (2 : ℝ) ^ n| = (1 / 2) * (2 : ℝ) ^ n := by
      rw [hpow, show 2 * (2 : ℝ) ^ n - 3 / 2 * (2 : ℝ) ^ n = 1 / 2 * (2 : ℝ) ^ n by ring,
        abs_of_nonneg (by linarith)]
    rw [hL, hR, hpow]; ring
  · dsimp only; rw [floor_logb_two_eq_of_mem_Ico h1 hlt]

private theorem mountainHeight_bounds_of_pos {t : ℝ} (ht : 0 < t) :
    0 ≤ mountainHeight t ∧
      mountainHeight t ≤ 2 * (t - (2 : ℝ) ^ ⌊Real.logb 2 t⌋) ∧
      mountainHeight t ≤ 2 * ((2 : ℝ) ^ (⌊Real.logb 2 t⌋ + 1) - t) := by
  obtain ⟨h1, h2⟩ := zpow_floor_logb_two_bounds ht
  set n : ℤ := ⌊Real.logb 2 t⌋
  rw [mountainHeight_eq_of_mem_Icc h1 h2.le]
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  have habs1 := le_abs_self (t - (3 / 2) * (2 : ℝ) ^ n)
  have habs2 := neg_le_abs (t - (3 / 2) * (2 : ℝ) ^ n)
  refine ⟨?_, by linarith, by linarith⟩
  rcases le_total t ((3 / 2) * (2 : ℝ) ^ n) with hle | hge
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem abs_mountainHeight_sub_le (s t : ℝ) :
    |mountainHeight s - mountainHeight t| ≤ 2 * |s - t| := by
  have hwlog : ∀ u v : ℝ, u ≤ v → |mountainHeight u - mountainHeight v| ≤ 2 * (v - u) := by
    intro u v huv
    rcases le_or_gt v 0 with hv0 | hv0
    · rw [mountainHeight_of_nonpos (huv.trans hv0), mountainHeight_of_nonpos hv0,
        sub_self, abs_zero]; linarith
    · rcases le_or_gt u 0 with hu0 | hu0
      · rw [mountainHeight_of_nonpos hu0, zero_sub, abs_neg]
        obtain ⟨hb0, hb1, _⟩ := mountainHeight_bounds_of_pos hv0
        have hpow0 : (0 : ℝ) < (2 : ℝ) ^ ⌊Real.logb 2 v⌋ := zpow_pos zero_lt_two _
        rw [abs_of_nonneg hb0]; linarith
      · obtain ⟨hu1, hu2⟩ := zpow_floor_logb_two_bounds hu0
        obtain ⟨hv1, hv2⟩ := zpow_floor_logb_two_bounds hv0
        set n : ℤ := ⌊Real.logb 2 u⌋
        set m : ℤ := ⌊Real.logb 2 v⌋
        have hnm : n ≤ m := by
          have : n < m + 1 :=
            (zpow_lt_zpow_iff_right₀ one_lt_two).mp ((hu1.trans huv).trans_lt hv2)
          omega
        rcases eq_or_lt_of_le hnm with hEq | hlt
        · have hu_eq := mountainHeight_eq_of_mem_Icc hu1 hu2.le
          have hv_eq := mountainHeight_eq_of_mem_Icc hv1 hv2.le
          rw [← hEq] at hv_eq; rw [hu_eq, hv_eq]
          have hsub : (2 : ℝ) ^ n - 2 * |u - (3 / 2) * (2 : ℝ) ^ n| -
              ((2 : ℝ) ^ n - 2 * |v - (3 / 2) * (2 : ℝ) ^ n|) =
              2 * (|v - (3 / 2) * (2 : ℝ) ^ n| - |u - (3 / 2) * (2 : ℝ) ^ n|) := by ring
          rw [hsub, abs_mul, abs_of_pos zero_lt_two]
          have htri := abs_abs_sub_abs_le_abs_sub
            (v - (3 / 2) * (2 : ℝ) ^ n) (u - (3 / 2) * (2 : ℝ) ^ n)
          have hdiff : v - (3 / 2) * (2 : ℝ) ^ n - (u - (3 / 2) * (2 : ℝ) ^ n) = v - u := by ring
          rw [hdiff, abs_of_nonneg (sub_nonneg.mpr huv)] at htri; linarith
        · obtain ⟨hbu0, _, hbu2⟩ := mountainHeight_bounds_of_pos hu0
          obtain ⟨hbv0, hbv1, _⟩ := mountainHeight_bounds_of_pos hv0
          have hnm1 : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m :=
            zpow_le_zpow_right₀ one_lt_two.le (Int.add_one_le_iff.mpr hlt)
          rw [abs_le]; constructor <;> linarith
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]; exact hwlog s t hst
  · rw [abs_sub_comm (mountainHeight s), abs_of_nonneg (sub_nonneg.mpr hts)]; exact hwlog t s hts

private def euc2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private theorem euc2_apply_zero (x y : ℝ) : euc2 x y 0 = x := by
  rfl

private theorem euc2_apply_one (x y : ℝ) : euc2 x y 1 = y := by
  rfl

private theorem euc2_dist_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem abs_sub_zero_le_dist_euc2 (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 0 - q 0| ≤ dist p q := by
  rw [euc2_dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p 1 - q 1)])

private theorem abs_sub_one_le_dist_euc2 (p q : EuclideanSpace ℝ (Fin 2)) :
    |p 1 - q 1| ≤ dist p q := by
  rw [euc2_dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p 0 - q 0)])

private theorem max_abs_le_dist_euc2 (p q : EuclideanSpace ℝ (Fin 2)) :
    max |p 0 - q 0| |p 1 - q 1| ≤ dist p q :=
  max_le (abs_sub_zero_le_dist_euc2 p q) (abs_sub_one_le_dist_euc2 p q)

private theorem dist_euc2_le_three_mul (p q : EuclideanSpace ℝ (Fin 2))
    (h : |p 1 - q 1| ≤ 2 * |p 0 - q 0|) :
    dist p q ≤ 3 * |p 0 - q 0| := by
  rw [euc2_dist_eq]
  have hsq1 : (p 1 - q 1) ^ 2 ≤ 4 * (p 0 - q 0) ^ 2 := by
    have h1 : |p 1 - q 1| ^ 2 ≤ (2 * |p 0 - q 0|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow, sq_abs] at h1
    linarith
  have hsq2 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ (3 * |p 0 - q 0|) ^ 2 := by
    rw [mul_pow, sq_abs]; linarith [sq_nonneg (p 0 - q 0)]
  calc Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)
      ≤ Real.sqrt ((3 * |p 0 - q 0|) ^ 2) := Real.sqrt_le_sqrt hsq2
    _ = 3 * |p 0 - q 0| := Real.sqrt_sq (by positivity)

/-- The Mountain Range $M \subset \mathbb{R}^2$ from Example 3.4 (`\label{mountainrange}`,
`sparse.tex:610–618`), consisting of the origin and the segments from $(2^n, 0)$ to
$((3/2) 2^n, 2^n)$ and from $((3/2) 2^n, 2^n)$ to $(2^{n+1}, 0)$ for $n \in \mathbb{Z}$, equipped
with the Euclidean metric on $\mathbb{R}^2$. -/
def mountainRange : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 1 = mountainHeight (p 0)}

theorem mountainRange_def :
    mountainRange = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 1 = mountainHeight (p 0)} := by
  rfl

@[simp]
theorem mem_mountainRange_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ mountainRange ↔ 0 ≤ p 0 ∧ p 1 = mountainHeight (p 0) := by
  rfl

/-- The origin $(0, 0) \in M$ of the Mountain Range. -/
def mountainOrigin : mountainRange :=
  ⟨0, by simp, by simp⟩

/-- Horizontal coordinate projection $\pi : M \to [0, \infty)$ from the Mountain Range onto the
nonnegative horizontal axis (`sparse.tex:614–617`). -/
def mountainProj (p : mountainRange) : Ici (0 : ℝ) :=
  ⟨p.1 0, p.2.1⟩

/-- The horizontal projection $\pi : M \to [0, \infty)$ is a bijection (`sparse.tex:614–617`). -/
theorem bijective_mountainProj : Function.Bijective mountainProj := by
  refine ⟨fun p q hpq ↦ ?_, fun t ↦
    ⟨⟨euc2 t.1 (mountainHeight t.1), t.2, rfl⟩, Subtype.ext rfl⟩⟩
  have h0 : p.1 0 = q.1 0 := congrArg Subtype.val hpq
  have h1 : p.1 1 = q.1 1 := p.2.2.trans (h0 ▸ q.2.2.symm)
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The horizontal projection $\pi : M \to [0, \infty)$ is bi-Lipschitz (`sparse.tex:614–617`). -/
theorem dist_mountainProj_le_and_dist_le (p q : mountainRange) :
    dist (mountainProj p) (mountainProj q) ≤ dist p q ∧
      dist p q ≤ 3 * dist (mountainProj p) (mountainProj q) := by
  have hd_proj : dist (mountainProj p) (mountainProj q) = |p.1 0 - q.1 0| := rfl
  rw [hd_proj, Subtype.dist_eq]
  refine ⟨abs_sub_zero_le_dist_euc2 p.1 q.1, dist_euc2_le_three_mul p.1 q.1 ?_⟩
  rw [p.2.2, q.2.2]
  exact abs_mountainHeight_sub_le (p.1 0) (q.1 0)

/-- The horizontal projection $\pi : M \to [0, \infty)$ is a quasi-isometry
(`sparse.tex:614–617`). -/
theorem isQuasiIsometry_mountainProj : Metric.IsQuasiIsometry 3 0 mountainProj := by
  refine ⟨⟨by norm_num, le_rfl, fun p q ↦ ?_⟩, fun y ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := dist_mountainProj_le_and_dist_le p q
    exact ⟨by linarith, by linarith [(dist_nonneg : 0 ≤ dist p q)]⟩
  · obtain ⟨x, rfl⟩ := bijective_mountainProj.2 y
    exact ⟨x, by simp⟩

/-- Every closed ball in $[0, \infty)$ has convexity gap $0$ (`sparse.tex:616–617`). -/
@[simp]
theorem ballConvexityGap_Ici_zero (x₀ : Ici (0 : ℝ)) (R : ℝ) :
    ballConvexityGap x₀ R = 0 := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [ballConvexityGap_def, convexityGap_def]
    have hempty : {t : ℝ | ∃ x y : Metric.closedBall x₀ R, t = leipodist x y} = ∅ := by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
      intro x _ _
      exact not_le_of_gt hR (dist_nonneg.trans (Metric.mem_closedBall.mp x.2))
    rw [hempty, Real.sSup_empty]
  · apply le_antisymm _ (ballConvexityGap_nonneg x₀ hR)
    have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
    have hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ x := fun _ hx ↦ hx
    have hle := ballConvexityGap_le_add_dist_of_real_subspace x₀ ⟨0, h0_mem⟩ hR
    refine hle.trans (ballConvexityGap_le_of_empty_Ioo_cover h0_mem hS_nonneg
      (by positivity) le_rfl fun M hM0 _ ↦ ?_)
    exact ⟨M, hM0.le, M, hM0.le, le_rfl, le_rfl, fun _ _ ⟨h1, h2⟩ ↦ lt_irrefl _ (h1.trans h2),
      by ring_nf; exact le_rfl⟩

/-- **Example 3.4** (`\label{mountainrange}`, `sparse.tex:616–617`): the nonnegative halfline
$[0, \infty)$ has tryposity order $\tau([0, \infty)) = 0$. -/
theorem example_3_4_hasTryposityOrderAt_Ici_zero (x₀ : Ici (0 : ℝ)) :
    HasTryposityOrderAt x₀ 0 := by
  rw [hasTryposityOrderAt_iff]
  have hzero : tryposityRatio x₀ = fun _ ↦ 0 := by
    ext R; rw [tryposityRatio_def, ballConvexityGap_Ici_zero, Real.log_zero, zero_div]
  rw [hzero]; exact tendsto_const_nhds

private theorem mountainRange_half_height_mem (n : ℕ) :
    euc2 ((5 / 4) * (2 : ℝ) ^ n) ((1 / 2) * (2 : ℝ) ^ n) ∈ mountainRange ∧
      euc2 ((7 / 4) * (2 : ℝ) ^ n) ((1 / 2) * (2 : ℝ) ^ n) ∈ mountainRange := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hzpow : (2 : ℝ) ^ (n : ℤ) = (2 : ℝ) ^ n := zpow_natCast 2 n
  have hzpow1 : (2 : ℝ) ^ ((n : ℤ) + 1) = 2 * (2 : ℝ) ^ n := by
    rw [zpow_add_one₀ (by norm_num), hzpow]; ring
  constructor
  · refine ⟨by rw [euc2_apply_zero]; positivity, ?_⟩
    rw [euc2_apply_zero, euc2_apply_one]
    have h1 : (2 : ℝ) ^ (n : ℤ) ≤ (5 / 4) * (2 : ℝ) ^ n := by rw [hzpow]; linarith
    have h2 : (5 / 4) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((n : ℤ) + 1) := by rw [hzpow1]; linarith
    rw [mountainHeight_eq_of_mem_Icc h1 h2, hzpow]
    have hEq : (5 / 4) * (2 : ℝ) ^ n - (3 / 2) * (2 : ℝ) ^ n = -(1 / 4) * (2 : ℝ) ^ n := by ring
    rw [hEq, show -(1 / 4) * (2 : ℝ) ^ n = -((1 / 4) * (2 : ℝ) ^ n) by ring,
      abs_neg, abs_of_nonneg (by positivity)]; ring
  · refine ⟨by rw [euc2_apply_zero]; positivity, ?_⟩
    rw [euc2_apply_zero, euc2_apply_one]
    have h1 : (2 : ℝ) ^ (n : ℤ) ≤ (7 / 4) * (2 : ℝ) ^ n := by rw [hzpow]; linarith
    have h2 : (7 / 4) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((n : ℤ) + 1) := by rw [hzpow1]; linarith
    rw [mountainHeight_eq_of_mem_Icc h1 h2, hzpow]
    have hEq : (7 / 4) * (2 : ℝ) ^ n - (3 / 2) * (2 : ℝ) ^ n = (1 / 4) * (2 : ℝ) ^ n := by ring
    rw [hEq, abs_of_nonneg (by positivity)]; ring

private theorem hasTryposityOrderAt_one_of_subspace_mountainRange
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hsub : S ⊆ mountainRange)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S)
    (huv : ∀ n : ℕ,
      euc2 ((5 / 4) * (2 : ℝ) ^ n) ((1 / 2) * (2 : ℝ) ^ n) ∈ S ∧
        euc2 ((7 / 4) * (2 : ℝ) ^ n) ((1 / 2) * (2 : ℝ) ^ n) ∈ S) :
    HasTryposityOrderAt (⟨0, h0⟩ : S) 1 := by
  let z₀ : S := ⟨0, h0⟩
  refine (hasTryposityOrderAt_of_interval_sandwich z₀
    (u := fun n : ℕ ↦ (2 : ℝ) ^ (n + 1))
    (g₁ := fun n : ℕ ↦ (1 / 6) * (2 : ℝ) ^ n)
    (g₂ := fun n : ℕ ↦ (2 : ℝ) ^ (n + 3))
    (hu_tend := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
    (hg₁_tend := Filter.Tendsto.const_mul_atTop (by norm_num)
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    ?_ ?_ ?_).2
  · filter_upwards [eventually_ge_atTop 1] with n _ R hRn hRn1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    let u : S := ⟨euc2 ((5 / 4) * (2 : ℝ) ^ n) ((1 / 2) * (2 : ℝ) ^ n), (huv n).1⟩
    let v : S := ⟨euc2 ((7 / 4) * (2 : ℝ) ^ n) ((1 / 2) * (2 : ℝ) ^ n), (huv n).2⟩
    have huR : u ∈ Metric.closedBall z₀ R := by
      rw [Metric.mem_closedBall, Subtype.dist_eq, euc2_dist_eq]
      simp only [u, z₀, euc2_apply_zero, euc2_apply_one, PiLp.zero_apply, sub_zero]
      have hsq : ((5 / 4) * (2 : ℝ) ^ n) ^ 2 + ((1 / 2) * (2 : ℝ) ^ n) ^ 2 ≤
          ((2 : ℝ) ^ (n + 1)) ^ 2 := by
        have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
        rw [hpow]; nlinarith [sq_nonneg ((2 : ℝ) ^ n)]
      exact (Real.sqrt_le_sqrt hsq).trans
        ((Real.sqrt_sq (by positivity)).le.trans hRn)
    have hvR : v ∈ Metric.closedBall z₀ R := by
      rw [Metric.mem_closedBall, Subtype.dist_eq, euc2_dist_eq]
      simp only [v, z₀, euc2_apply_zero, euc2_apply_one, PiLp.zero_apply, sub_zero]
      have hsq : ((7 / 4) * (2 : ℝ) ^ n) ^ 2 + ((1 / 2) * (2 : ℝ) ^ n) ^ 2 ≤
          ((2 : ℝ) ^ (n + 1)) ^ 2 := by
        have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
        rw [hpow]; nlinarith [sq_nonneg ((2 : ℝ) ^ n)]
      exact (Real.sqrt_le_sqrt hsq).trans
        ((Real.sqrt_sq (by positivity)).le.trans hRn)
    have huv_dist : dist u v = (1 / 2) * (2 : ℝ) ^ n := by
      rw [Subtype.dist_eq, euc2_dist_eq]
      simp only [u, v, euc2_apply_zero, euc2_apply_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      rw [show (5 / 4) * (2 : ℝ) ^ n - (7 / 4) * (2 : ℝ) ^ n = -((1 / 2) * (2 : ℝ) ^ n) by ring,
        neg_sq, Real.sqrt_sq (by positivity)]
    have hfor : ∀ z ∈ Metric.closedBall z₀ R,
        (1 / 3) * (2 : ℝ) ^ n ≤ max (dist u z) (dist v z) := by
      intro z _
      obtain ⟨hz1, hz2⟩ := hsub z.2
      set t : ℝ := z.1 0
      have hdu : max |(5 / 4) * (2 : ℝ) ^ n - t| |(1 / 2) * (2 : ℝ) ^ n - z.1 1| ≤ dist u z :=
        max_abs_le_dist_euc2 u.1 z.1
      have hdv : max |(7 / 4) * (2 : ℝ) ^ n - t| |(1 / 2) * (2 : ℝ) ^ n - z.1 1| ≤ dist v z :=
        max_abs_le_dist_euc2 v.1 z.1
      refine le_trans ?_ (max_le_max hdu hdv)
      rcases le_or_gt t ((5 / 4) * (2 : ℝ) ^ n) with hleft | hleft
      · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
        rw [abs_of_nonneg (by linarith)]; linarith
      · rcases le_or_gt ((7 / 4) * (2 : ℝ) ^ n) t with hright | hright
        · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have hzpow : (2 : ℝ) ^ (n : ℤ) = (2 : ℝ) ^ n := zpow_natCast 2 n
          have hzpow1 : (2 : ℝ) ^ ((n : ℤ) + 1) = 2 * (2 : ℝ) ^ n := by
            rw [zpow_add_one₀ (by norm_num), hzpow]; ring
          have ht1 : (2 : ℝ) ^ (n : ℤ) ≤ t := by rw [hzpow]; linarith
          have ht2 : t ≤ (2 : ℝ) ^ ((n : ℤ) + 1) := by rw [hzpow1]; linarith
          have hht : z.1 1 = (2 : ℝ) ^ n - 2 * |t - (3 / 2) * (2 : ℝ) ^ n| := by
            rw [hz2, mountainHeight_eq_of_mem_Icc ht1 ht2, hzpow]
          set δ : ℝ := |t - (3 / 2) * (2 : ℝ) ^ n|
          have hvert : (1 / 2) * (2 : ℝ) ^ n - 2 * δ ≤ |(1 / 2) * (2 : ℝ) ^ n - z.1 1| := by
            rw [abs_sub_comm, hht]
            exact (by ring_nf; exact le_rfl :
              (1 / 2) * (2 : ℝ) ^ n - 2 * δ ≤
                (2 : ℝ) ^ n - 2 * δ - (1 / 2) * (2 : ℝ) ^ n).trans (le_abs_self _)
          rcases le_or_gt ((1 / 3) * (2 : ℝ) ^ n) ((1 / 2) * (2 : ℝ) ^ n - 2 * δ) with hv_ge | hv_lt
          · exact (hv_ge.trans hvert).trans (le_trans (le_max_right _ _) (le_max_left _ _))
          · rcases le_total t ((3 / 2) * (2 : ℝ) ^ n) with hmid | hmid
            · have hδ : δ = (3 / 2) * (2 : ℝ) ^ n - t := by
                dsimp [δ]; rw [abs_sub_comm, abs_of_nonneg (by linarith)]
              refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
              rw [abs_of_nonneg (by linarith)]; linarith
            · have hδ : δ = t - (3 / 2) * (2 : ℝ) ^ n := by
                dsimp [δ]; rw [abs_of_nonneg (by linarith)]
              refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
              rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    have hlow := le_ballConvexityGap_of_forall huR hvR hfor
    rw [huv_dist] at hlow
    have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1)).trans hRn
    have h2R := ballConvexityGap_le_two_mul z₀ hR0
    have hpow3 : 2 * (2 : ℝ) ^ (n + 1 + 1) = (2 : ℝ) ^ (n + 3) := by ring
    exact ⟨by linarith, by linarith⟩
  · have h1 := tendsto_log_const_mul_pow_two_div (by norm_num : (0 : ℝ) < 1 / 6)
      1 0 1 2 zero_lt_one
    have hEq : ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [hEq] at h1
    refine h1.congr fun n ↦ ?_
    have h2 : 1 * n + 0 = n := by omega
    have h3 : 1 * n + 2 = n + 1 + 1 := by omega
    rw [h2, h3]
  · have h1 := tendsto_log_const_mul_pow_two_div zero_lt_one 1 3 1 1 zero_lt_one
    have hEq : ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [hEq] at h1
    refine h1.congr fun n ↦ ?_; rw [one_mul, show 1 * n + 3 = n + 3 by omega,
      show 1 * n + 1 = n + 1 by omega]

/-- **Example 3.4** (`\label{mountainrange}`, `sparse.tex:610–618`): the Mountain Range
$M \subset \mathbb{R}^2$ has tryposity order at infinity $\tau(M) = 1$ at every basepoint
$x_0 \in M$. -/
theorem example_3_4_hasTryposityOrderAt_mountainRange (x₀ : mountainRange) :
    HasTryposityOrderAt x₀ 1 :=
  (hasTryposityOrderAt_iff_of_basepoint_of_pos mountainOrigin x₀ zero_lt_one).mp
    (hasTryposityOrderAt_one_of_subspace_mountainRange Subset.rfl mountainOrigin.2
      mountainRange_half_height_mem)

/-- Step size $2^{n - \lfloor n/2 \rfloor} / 4$ of the discrete grid on $[2^n, 2^{n+1}]$ in the
sparse Mountain Range $M'$ of Example 3.5 (`\label{trypnotq-iinvar}`, `sparse.tex:624–632`). -/
noncomputable def sparseMountainStep (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (n - n / 2) / 4

theorem sparseMountainStep_def (n : ℕ) :
    sparseMountainStep n = (2 : ℝ) ^ (n - n / 2) / 4 := by
  rfl

private theorem sparseMountainStep_pos (n : ℕ) : 0 < sparseMountainStep n := by
  rw [sparseMountainStep_def]; positivity

private theorem sparseMountainStep_mono : Monotone sparseMountainStep := fun i j hij ↦ by
  rw [sparseMountainStep_def, sparseMountainStep_def]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)

private theorem four_mul_pow_mul_sparseMountainStep (n : ℕ) :
    ((4 * 2 ^ (n / 2) : ℕ) : ℝ) * sparseMountainStep n = (2 : ℝ) ^ n := by
  rw [sparseMountainStep_def]; push_cast
  have h1 : (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n - n / 2) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self n 2)]
  linarith

/-- Horizontal projection onto $[0, \infty)$ of the sparse Mountain Range $M'$ from Example 3.5
(`\label{trypnotq-iinvar}`, `sparse.tex:624–632`). -/
def sparseMountainProjSpace : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ n k : ℕ, k ≤ 4 * 2 ^ (n / 2) ∧
    x = (2 : ℝ) ^ n + (k : ℝ) * sparseMountainStep n}

theorem sparseMountainProjSpace_def :
    sparseMountainProjSpace =
      {0} ∪ {x : ℝ | ∃ n k : ℕ, k ≤ 4 * 2 ^ (n / 2) ∧
        x = (2 : ℝ) ^ n + (k : ℝ) * sparseMountainStep n} := by
  rfl

@[simp]
theorem mem_sparseMountainProjSpace_iff {x : ℝ} :
    x ∈ sparseMountainProjSpace ↔
      x = 0 ∨ ∃ n k : ℕ, k ≤ 4 * 2 ^ (n / 2) ∧
        x = (2 : ℝ) ^ n + (k : ℝ) * sparseMountainStep n := by
  rfl

private theorem mem_sparseMountainProjSpace_iff_lt {x : ℝ} :
    x ∈ sparseMountainProjSpace ↔
      x = 0 ∨ ∃ n k : ℕ, k < 4 * 2 ^ (n / 2) ∧
        x = (2 : ℝ) ^ n + (k : ℝ) * sparseMountainStep n := by
  rw [mem_sparseMountainProjSpace_iff]
  refine or_congr_right ⟨?_, fun ⟨n, k, hk, hx⟩ ↦ ⟨n, k, hk.le, hx⟩⟩
  rintro ⟨n, k, hk, rfl⟩
  rcases eq_or_lt_of_le hk with rfl | hlt
  · refine ⟨n + 1, 0, by positivity, ?_⟩
    rw [four_mul_pow_mul_sparseMountainStep, Nat.cast_zero, zero_mul, add_zero, pow_succ]
    ring
  · exact ⟨n, k, hlt, rfl⟩

private theorem le_sub_of_mem_sparseMountainProjSpace_of_lt {n k : ℕ}
    (hk : k < 4 * 2 ^ (n / 2)) {y : ℝ} (hy : y ∈ sparseMountainProjSpace)
    (hlt : (2 : ℝ) ^ n + (k : ℝ) * sparseMountainStep n < y) :
    sparseMountainStep n ≤ y - ((2 : ℝ) ^ n + (k : ℝ) * sparseMountainStep n) := by
  have hstep : 0 < sparseMountainStep n := sparseMountainStep_pos n
  have hx_pos : 0 < (2 : ℝ) ^ n + (k : ℝ) * sparseMountainStep n := by positivity
  rcases mem_sparseMountainProjSpace_iff_lt.mp hy with rfl | ⟨m, j, hj, rfl⟩
  · linarith
  · rcases lt_trichotomy m n with hmn | rfl | hnm
    · have hm_lt : (2 : ℝ) ^ m + (j : ℝ) * sparseMountainStep m < (2 : ℝ) ^ (m + 1) := by
        have h1 : (j : ℝ) * sparseMountainStep m <
            ((4 * 2 ^ (m / 2) : ℕ) : ℝ) * sparseMountainStep m :=
          mul_lt_mul_of_pos_right (by exact_mod_cast hj) (sparseMountainStep_pos m)
        rw [four_mul_pow_mul_sparseMountainStep] at h1
        have h2 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m + (2 : ℝ) ^ m := by ring
        linarith
      have hmn1 : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hmn)
      have hk0 : 0 ≤ (k : ℝ) * sparseMountainStep n := by positivity
      linarith
    · have hkj : k < j := by
        by_contra! hjk
        have : (j : ℝ) * sparseMountainStep m ≤ (k : ℝ) * sparseMountainStep m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hstep.le
        linarith
      have hkj1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkj
      nlinarith
    · have hk1 : (k : ℝ) + 1 ≤ ((4 * 2 ^ (n / 2) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hk
      have hx_le : (2 : ℝ) ^ n + ((k : ℝ) + 1) * sparseMountainStep n ≤ (2 : ℝ) ^ (n + 1) := by
        have h1 : ((k : ℝ) + 1) * sparseMountainStep n ≤
            ((4 * 2 ^ (n / 2) : ℕ) : ℝ) * sparseMountainStep n :=
          mul_le_mul_of_nonneg_right hk1 hstep.le
        rw [four_mul_pow_mul_sparseMountainStep] at h1
        have h2 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n + (2 : ℝ) ^ n := by ring
        linarith
      have hn1m : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hnm)
      have hj0 : 0 ≤ (j : ℝ) * sparseMountainStep m :=
        mul_nonneg (Nat.cast_nonneg j) (sparseMountainStep_pos m).le
      linarith

/-- The sparse Mountain Range $M' \subset M$ from Example 3.5 (`\label{trypnotq-iinvar}`,
`sparse.tex:624–632`), equipped with the Euclidean metric on $\mathbb{R}^2$. -/
def sparseMountainRange : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ sparseMountainProjSpace ∧ p 1 = mountainHeight (p 0)}

theorem sparseMountainRange_def :
    sparseMountainRange =
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ sparseMountainProjSpace ∧ p 1 = mountainHeight (p 0)} := by
  rfl

@[simp]
theorem mem_sparseMountainRange_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ sparseMountainRange ↔ p 0 ∈ sparseMountainProjSpace ∧ p 1 = mountainHeight (p 0) := by
  rfl

/-- The origin $(0, 0) \in M'$ of the sparse Mountain Range. -/
def sparseMountainOrigin : sparseMountainRange :=
  ⟨0, by simp [mem_sparseMountainProjSpace_iff], by simp⟩

/-- Horizontal coordinate projection $\pi' : M' \to \pi'(M') \subset [0, \infty)$ of the sparse
Mountain Range onto the $x$-axis (`sparse.tex:624–632`). -/
def sparseMountainProj (p : sparseMountainRange) : sparseMountainProjSpace :=
  ⟨p.1 0, p.2.1⟩

/-- The horizontal projection $\pi'$ of the sparse Mountain Range is a bijection
(`sparse.tex:624–632`). -/
theorem bijective_sparseMountainProj : Function.Bijective sparseMountainProj := by
  refine ⟨fun p q hpq ↦ ?_, fun t ↦
    ⟨⟨euc2 t.1 (mountainHeight t.1), t.2, rfl⟩, Subtype.ext rfl⟩⟩
  have h0 : p.1 0 = q.1 0 := congrArg Subtype.val hpq
  have h1 : p.1 1 = q.1 1 := p.2.2.trans (h0 ▸ q.2.2.symm)
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The horizontal projection $\pi'$ of the sparse Mountain Range is bi-Lipschitz
(`sparse.tex:624–632`). -/
theorem dist_sparseMountainProj_le_and_dist_le (p q : sparseMountainRange) :
    dist (sparseMountainProj p) (sparseMountainProj q) ≤ dist p q ∧
      dist p q ≤ 3 * dist (sparseMountainProj p) (sparseMountainProj q) := by
  have hd_proj : dist (sparseMountainProj p) (sparseMountainProj q) = |p.1 0 - q.1 0| := rfl
  rw [hd_proj, Subtype.dist_eq]
  refine ⟨abs_sub_zero_le_dist_euc2 p.1 q.1, dist_euc2_le_three_mul p.1 q.1 ?_⟩
  rw [p.2.2, q.2.2]
  exact abs_mountainHeight_sub_le (p.1 0) (q.1 0)

/-- The horizontal projection $\pi'$ of the sparse Mountain Range onto the $x$-axis is a
quasi-isometry (`sparse.tex:624–632`). -/
theorem isQuasiIsometry_sparseMountainProj : Metric.IsQuasiIsometry 3 0 sparseMountainProj := by
  refine ⟨⟨by norm_num, le_rfl, fun p q ↦ ?_⟩, fun y ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := dist_sparseMountainProj_le_and_dist_le p q
    exact ⟨by linarith, by linarith [(dist_nonneg : 0 ≤ dist p q)]⟩
  · obtain ⟨x, rfl⟩ := bijective_sparseMountainProj.2 y
    exact ⟨x, by simp⟩

private theorem sparseMountainProjSpace_nonneg {x : ℝ} (hx : x ∈ sparseMountainProjSpace) :
    0 ≤ x := by
  rcases mem_sparseMountainProjSpace_iff.mp hx with rfl | ⟨n, k, _, rfl⟩
  · exact le_rfl
  · exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg k) (sparseMountainStep_pos n).le)

private theorem tendsto_log_const_mul_pow_two_half_div {c : ℝ} (hc : 0 < c) (b₁ b₂ : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        Real.log (c * (2 : ℝ) ^ (n + b₁ - (n + b₁) / 2)) / Real.log ((2 : ℝ) ^ (n + b₂)))
      atTop (𝓝 (1 / 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_bnd : ∀ d : ℝ, Tendsto
      (fun n : ℕ ↦ ((d - (b₂ : ℝ) / 2) / ((n : ℝ) + (b₂ : ℝ)) + 1 / 2))
      atTop (𝓝 (1 / 2)) := fun d ↦ by
    simpa using ((tendsto_const_nhds (x := d - (b₂ : ℝ) / 2)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).add
      (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h_bnd (Real.log c / Real.log 2)) (h_bnd (Real.log c / Real.log 2 + (b₁ : ℝ) + 1)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hnb_pos : (0 : ℝ) < (n : ℝ) + (b₂ : ℝ) := by positivity
    have hpow_ne : (2 : ℝ) ^ (n + b₁ - (n + b₁) / 2) ≠ 0 := by positivity
    have hdiv_ge : (n : ℝ) / 2 ≤ ((n + b₁ - (n + b₁) / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n + b₁ - (n + b₁) / 2) := by omega
      have h' : (n : ℝ) ≤ (2 : ℝ) * ((n + b₁ - (n + b₁) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [Real.log_mul hc.ne' hpow_ne, Real.log_pow, Real.log_pow]; push_cast
    have hEq1 : (Real.log c / Real.log 2 - (b₂ : ℝ) / 2) / ((n : ℝ) + (b₂ : ℝ)) + 1 / 2 =
        (Real.log c + ((n : ℝ) / 2) * Real.log 2) / (((n : ℝ) + (b₂ : ℝ)) * Real.log 2) := by
      have h2 : Real.log 2 ≠ 0 := hlog2.ne'
      have h3 : (n : ℝ) + (b₂ : ℝ) ≠ 0 := hnb_pos.ne'
      field_simp [h2, h3]; ring
    rw [hEq1]
    exact div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_right hdiv_ge hlog2.le) _) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hnb_pos : (0 : ℝ) < (n : ℝ) + (b₂ : ℝ) := by positivity
    have hpow_ne : (2 : ℝ) ^ (n + b₁ - (n + b₁) / 2) ≠ 0 := by positivity
    have hdiv_le : ((n + b₁ - (n + b₁) / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + (b₁ : ℝ) + 1 := by
      have : 2 * (n + b₁ - (n + b₁) / 2) ≤ n + 2 * b₁ + 2 := by omega
      have h' : (2 : ℝ) * ((n + b₁ - (n + b₁) / 2 : ℕ) : ℝ) ≤
          (n : ℝ) + 2 * (b₁ : ℝ) + 2 := by exact_mod_cast this
      linarith
    rw [Real.log_mul hc.ne' hpow_ne, Real.log_pow, Real.log_pow]; push_cast
    have hEq2 : (Real.log c / Real.log 2 + (b₁ : ℝ) + 1 - (b₂ : ℝ) / 2) /
          ((n : ℝ) + (b₂ : ℝ)) + 1 / 2 =
        (Real.log c + ((n : ℝ) / 2 + (b₁ : ℝ) + 1) * Real.log 2) /
          (((n : ℝ) + (b₂ : ℝ)) * Real.log 2) := by
      have h2 : Real.log 2 ≠ 0 := hlog2.ne'
      have h3 : (n : ℝ) + (b₂ : ℝ) ≠ 0 := hnb_pos.ne'
      field_simp [h2, h3]; ring
    rw [hEq2]
    exact div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_right hdiv_le hlog2.le) _) (by positivity)

/-- **Example 3.5** (`\label{trypnotq-iinvar}`, `sparse.tex:624–632`): the sparse Mountain Range
$M' \subset \mathbb{R}^2$ has tryposity order at infinity $\tau(M') = 1$ at every basepoint
$x_0 \in M'$. -/
theorem example_3_5_hasTryposityOrderAt_sparseMountainRange (x₀ : sparseMountainRange) :
    HasTryposityOrderAt x₀ 1 := by
  refine (hasTryposityOrderAt_iff_of_basepoint_of_pos sparseMountainOrigin x₀ zero_lt_one).mp ?_
  refine hasTryposityOrderAt_one_of_subspace_mountainRange
    (fun p hp ↦ ⟨sparseMountainProjSpace_nonneg (mem_sparseMountainRange_iff.mp hp).1,
      (mem_sparseMountainRange_iff.mp hp).2⟩) sparseMountainOrigin.2 fun n ↦ ?_
  have h1 := mountainRange_half_height_mem n
  have hstep := four_mul_pow_mul_sparseMountainStep n
  push_cast at hstep
  constructor
  · refine ⟨Or.inr ⟨n, 2 ^ (n / 2), by omega, ?_⟩, h1.1.2⟩
    rw [euc2_apply_zero]; push_cast; linarith
  · refine ⟨Or.inr ⟨n, 3 * 2 ^ (n / 2), by omega, ?_⟩, h1.2.2⟩
    rw [euc2_apply_zero]; push_cast; linarith

private theorem exists_bracket_of_strictMono {a : ℕ → ℝ} (hmono : StrictMono a) :
    ∀ {j : ℕ} {M : ℝ}, a 0 ≤ M → M ≤ a j → j ≠ 0 → ∃ k < j, a k ≤ M ∧ M ≤ a (k + 1)
  | 0, _, _, _, hj => (hj rfl).elim
  | 1, _, h0, h1, _ => ⟨0, Nat.zero_lt_one, h0, h1⟩
  | m + 2, M, h0, hm2, _ => by
    rcases le_or_gt M (a (m + 1)) with hle | hgt
    · obtain ⟨k, hkm, hk1, hk2⟩ := exists_bracket_of_strictMono hmono h0 hle (Nat.succ_ne_zero m)
      exact ⟨k, Nat.lt_succ_of_lt hkm, hk1, hk2⟩
    · exact ⟨m + 1, Nat.lt_succ_self (m + 1), hgt.le, hm2⟩

/-- **Example 3.5** (`\label{trypnotq-iinvar}`, `sparse.tex:624–632`): the horizontal projection
of the sparse Mountain Range $M'$ onto the $x$-axis has tryposity order $\tau = 1 / 2$ at every
basepoint. -/
theorem example_3_5_hasTryposityOrderAt_proj (x₀ : sparseMountainProjSpace) :
    HasTryposityOrderAt x₀ (1 / 2) := by
  have h0_mem : (0 : ℝ) ∈ sparseMountainProjSpace := Or.inl rfl
  let z₀ : sparseMountainProjSpace := ⟨0, h0_mem⟩
  have hstep_tend : Tendsto sparseMountainStep atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    obtain ⟨K, hK⟩ :=
      (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (M * 4))).exists
    refine ⟨2 * K, fun n hn ↦ ?_⟩
    rw [sparseMountainStep_def, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact hK.trans (pow_le_pow_right₀ (by norm_num) (show K ≤ n - n / 2 by omega))
  have hmain : Tendsto (ballConvexityGap z₀) atTop atTop ∧ HasTryposityOrderAt z₀ (1 / 2) := by
    refine hasTryposityOrderAt_of_interval_sandwich z₀
      (u := fun n : ℕ ↦ (2 : ℝ) ^ (n + 1))
      (g₁ := sparseMountainStep)
      (g₂ := fun n : ℕ ↦ 4 * sparseMountainStep (n + 1))
      (hu_tend := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
      (hg₁_tend := hstep_tend)
      ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _ R hRn hRn1
      have ha_mem : (2 : ℝ) ^ n ∈ sparseMountainProjSpace :=
        Or.inr ⟨n, 0, Nat.zero_le _, by simp⟩
      have hb_mem : (2 : ℝ) ^ n + sparseMountainStep n ∈ sparseMountainProjSpace :=
        Or.inr ⟨n, 1, by have := Nat.one_le_two_pow (n := n / 2); omega, by simp⟩
      have hstep_pos : 0 < sparseMountainStep n := sparseMountainStep_pos n
      have hstep_le : sparseMountainStep n ≤ (2 : ℝ) ^ n := by
        have h1 : 1 ≤ ((4 * 2 ^ (n / 2) : ℕ) : ℝ) := by
          exact_mod_cast (by have := Nat.one_le_two_pow (n := n / 2); omega : 1 ≤ 4 * 2 ^ (n / 2))
        have h2 := mul_le_mul_of_nonneg_right h1 hstep_pos.le
        rwa [one_mul, four_mul_pow_mul_sparseMountainStep] at h2
      have hpow_succ : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n + (2 : ℝ) ^ n := by ring
      have haR : |(2 : ℝ) ^ n - (z₀ : ℝ)| ≤ R := by
        change |(2 : ℝ) ^ n - 0| ≤ R
        rw [sub_zero, abs_of_nonneg (by positivity)]; linarith
      have hbR : |((2 : ℝ) ^ n + sparseMountainStep n) - (z₀ : ℝ)| ≤ R := by
        change |((2 : ℝ) ^ n + sparseMountainStep n) - 0| ≤ R
        rw [sub_zero, abs_of_nonneg (by positivity)]; linarith
      have hempty_ab : ∀ z ∈ sparseMountainProjSpace,
          ¬((2 : ℝ) ^ n < z ∧ z < (2 : ℝ) ^ n + sparseMountainStep n) := by
        intro z hz ⟨h1, h2⟩
        have h0lt : 0 < 4 * 2 ^ (n / 2) := by positivity
        have hle := le_sub_of_mem_sparseMountainProjSpace_of_lt h0lt hz (by simpa using h1)
        simp only [Nat.cast_zero, zero_mul, add_zero] at hle; linarith
      have hlow := le_ballConvexityGap_of_empty_Ioo z₀ ha_mem hb_mem (by linarith) haR hbR hempty_ab
      rw [add_sub_cancel_left] at hlow
      have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1)).trans hRn
      have hhigh : ballConvexityGap z₀ R ≤ 4 * sparseMountainStep (n + 1) := by
        refine ballConvexityGap_le_of_empty_Ioo_cover h0_mem
          (fun _ hx ↦ sparseMountainProjSpace_nonneg hx) hR0
          (mul_nonneg (by norm_num) (sparseMountainStep_pos (n + 1)).le) fun M hM0 hMR ↦ ?_
        have hstep1_ge : 1 ≤ 4 * sparseMountainStep (n + 1) := by
          rw [sparseMountainStep_def]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
            (n := n + 1 - (n + 1) / 2)]
        rcases le_or_gt M 1 with hM1 | hM1
        · refine ⟨0, h0_mem, 1, Or.inr ⟨0, 0, Nat.zero_le _, by simp⟩,
            hM0.le, hM1, ?_, by linarith⟩
          intro z hz ⟨hz1, hz2⟩
          rcases mem_sparseMountainProjSpace_iff_lt.mp hz with rfl | ⟨m, j, _, rfl⟩
          · linarith
          · linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m),
              mul_nonneg (Nat.cast_nonneg j) (sparseMountainStep_pos m).le]
        · obtain ⟨m, hm, hm1, hm2⟩ := exists_bracket_of_strictMono
            (a := fun k : ℕ ↦ (2 : ℝ) ^ k)
            (fun i j hij ↦ pow_lt_pow_right₀ one_lt_two hij)
            (j := n + 2) (M := M) (by norm_num; exact hM1.le)
            (hMR.trans hRn1).le (Nat.succ_ne_zero _)
          let gseq : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ m + (k : ℝ) * sparseMountainStep m
          have hg_mono : StrictMono gseq := fun i j hij ↦
            add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij)
              (sparseMountainStep_pos m)) _
          have hg_end : gseq (4 * 2 ^ (m / 2)) = (2 : ℝ) ^ (m + 1) := by
            dsimp [gseq]; rw [four_mul_pow_mul_sparseMountainStep]; ring
          obtain ⟨k, hkm, hk1, hk2⟩ := exists_bracket_of_strictMono hg_mono
            (j := 4 * 2 ^ (m / 2)) (M := M) (by dsimp [gseq]; simpa using hm1)
            (by rw [hg_end]; exact hm2) (by positivity)
          have ha_m : gseq k ∈ sparseMountainProjSpace := Or.inr ⟨m, k, hkm.le, rfl⟩
          have hb_m : gseq (k + 1) ∈ sparseMountainProjSpace :=
            Or.inr ⟨m, k + 1, Nat.succ_le_of_lt hkm, rfl⟩
          have hempty_m : ∀ z ∈ sparseMountainProjSpace, ¬(gseq k < z ∧ z < gseq (k + 1)) := by
            intro z hz ⟨hz1, hz2⟩
            have hle := le_sub_of_mem_sparseMountainProjSpace_of_lt hkm hz hz1
            dsimp [gseq] at hz2; push_cast at hz2; linarith
          have hdiff : gseq (k + 1) - gseq k ≤ 4 * sparseMountainStep (n + 1) := by
            have h1 : gseq (k + 1) - gseq k = sparseMountainStep m := by
              dsimp [gseq]; push_cast; ring
            have h2 : sparseMountainStep m ≤ sparseMountainStep (n + 1) :=
              sparseMountainStep_mono (Nat.le_of_lt_succ hm)
            have h3 := sparseMountainStep_pos (n + 1)
            linarith
          exact ⟨gseq k, ha_m, gseq (k + 1), hb_m, hk1, hk2, hempty_m, hdiff⟩
      exact ⟨hlow, hhigh⟩
    · refine (tendsto_log_const_mul_pow_two_half_div (c := 1 / 4) (by norm_num) 0 2).congr
        fun n ↦ ?_
      rw [sparseMountainStep_def, Nat.add_zero]
      have h1 : (1 / 4 : ℝ) * (2 : ℝ) ^ (n - n / 2) = (2 : ℝ) ^ (n - n / 2) / 4 := by ring
      have h2 : n + 1 + 1 = n + 2 := by omega
      rw [h1, h2]
    · refine (tendsto_log_const_mul_pow_two_half_div (c := 1) zero_lt_one 1 1).congr fun n ↦ ?_
      rw [sparseMountainStep_def, one_mul, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  exact (hasTryposityOrderAt_iff_of_real_subspace z₀ x₀ hmain.1 (1 / 2)).mp hmain.2

private theorem sparseMountainRange_sparse_and_order :
    IsSparseAtInfinity sparseMountainRange ∧
      HasSparsityOrder sparseMountainRange (1 / 2) := by
  let z₀ : sparseMountainRange := sparseMountainOrigin
  have hstep_tend : Tendsto sparseMountainStep atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    obtain ⟨K, hK⟩ :=
      (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (M * 4))).exists
    refine ⟨2 * K, fun n hn ↦ ?_⟩
    rw [sparseMountainStep_def, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact hK.trans (pow_le_pow_right₀ (by norm_num) (show K ≤ n - n / 2 by omega))
  refine hasSparsityOrder_of_interval_sandwich z₀
    (u := fun n : ℕ ↦ (2 : ℝ) ^ (n + 2))
    (s₁ := sparseMountainStep)
    (s₂ := fun n : ℕ ↦ 3 * sparseMountainStep (n + 3))
    (hu_tend := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 2))
    (hs₁_tend := hstep_tend)
    ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _ R hRn hRn1
    let p1 : ℝ := (2 : ℝ) ^ (n + 3)
    let q1 : ℝ := (2 : ℝ) ^ (n + 3) + sparseMountainStep (n + 3)
    let p : sparseMountainRange :=
      ⟨euc2 p1 (mountainHeight p1),
        Or.inr ⟨n + 3, 0, Nat.zero_le _, by rw [euc2_apply_zero]; simp [p1]⟩, rfl⟩
    let q : sparseMountainRange :=
      ⟨euc2 q1 (mountainHeight q1),
        Or.inr ⟨n + 3, 1, by have := Nat.one_le_two_pow (n := (n + 3) / 2); omega,
          by rw [euc2_apply_zero]; simp [q1]⟩, rfl⟩
    have hp_ball : p ∉ Metric.ball z₀ R := by
      rw [Metric.mem_ball, not_lt, Subtype.dist_eq]
      refine hRn1.trans ?_
      have h1 := abs_sub_zero_le_dist_euc2 p.1 z₀.1
      simp only [p, z₀, sparseMountainOrigin, euc2_apply_zero, PiLp.zero_apply, sub_zero] at h1
      rw [abs_of_nonneg (by positivity)] at h1
      exact h1
    have hq_ball : q ∉ Metric.ball z₀ R := by
      rw [Metric.mem_ball, not_lt, Subtype.dist_eq]
      have hstep_pos := sparseMountainStep_pos (n + 3)
      refine hRn1.trans ((by dsimp [p1, q1]; linarith : (2 : ℝ) ^ (n + 3) ≤ q1).trans ?_)
      have h1 := abs_sub_zero_le_dist_euc2 q.1 z₀.1
      simp only [q, z₀, sparseMountainOrigin, euc2_apply_zero, PiLp.zero_apply, sub_zero] at h1
      rw [abs_of_nonneg (by positivity)] at h1
      exact h1
    have hpq_ne : p ≠ q := fun h ↦ by
      have h' : p1 = q1 := congrArg (fun w : sparseMountainRange ↦ w.1 0) h
      dsimp [p1, q1] at h'; linarith [sparseMountainStep_pos (n + 3)]
    have hpq_le : dist p q ≤ 3 * sparseMountainStep (n + 3) := by
      have h2 := (dist_sparseMountainProj_le_and_dist_le p q).2
      have hdiff : dist (sparseMountainProj p) (sparseMountainProj q) =
          sparseMountainStep (n + 3) := by
        change |p1 - q1| = sparseMountainStep (n + 3)
        dsimp [p1, q1]
        rw [show (2 : ℝ) ^ (n + 3) - ((2 : ℝ) ^ (n + 3) + sparseMountainStep (n + 3)) =
            -sparseMountainStep (n + 3) by ring, abs_neg,
          abs_of_nonneg (sparseMountainStep_pos (n + 3)).le]
      rwa [hdiff] at h2
    have hmem : dist p q ∈ sparsityDistSet z₀ R :=
      mem_sparsityDistSet_iff.mpr ⟨p, q, hp_ball, hq_ball, hpq_ne, rfl⟩
    refine ⟨⟨dist p q, hmem⟩, ?_,
      by rw [sparsityFunc_def]; exact (csInf_le (bddBelow_sparsityDistSet z₀ R) hmem).trans hpq_le⟩
    rw [sparsityFunc_def]
    refine le_csInf ⟨dist p q, hmem⟩ fun d hd ↦ ?_
    rcases mem_sparsityDistSet_iff.mp hd with ⟨x, y, hx, hy, hxy, rfl⟩
    have h_coord : ∀ w : sparseMountainRange, w ∉ Metric.ball z₀ R →
        ∃ m ≥ n, ∃ k : ℕ, k < 4 * 2 ^ (m / 2) ∧
          w.1 0 = (2 : ℝ) ^ m + (k : ℝ) * sparseMountainStep m := by
      intro w hw
      rw [Metric.mem_ball, not_lt] at hw
      have hw_dist : dist w z₀ ≤ 3 * w.1 0 := by
        have hw0 : 0 ≤ w.1 0 := sparseMountainProjSpace_nonneg w.2.1
        have h2 := (dist_sparseMountainProj_le_and_dist_le w z₀).2
        have hdiff : dist (sparseMountainProj w) (sparseMountainProj z₀) = w.1 0 := by
          change |w.1 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0| = w.1 0
          rw [PiLp.zero_apply, sub_zero, abs_of_nonneg hw0]
        rwa [hdiff] at h2
      have hw_gt : (2 : ℝ) ^ n < w.1 0 := by
        have hw0 : 0 ≤ w.1 0 := sparseMountainProjSpace_nonneg w.2.1
        have : 4 * (2 : ℝ) ^ n < 4 * w.1 0 := by
          calc 4 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 2) := by ring
            _ < R := hRn
            _ ≤ dist w z₀ := hw
            _ ≤ 3 * w.1 0 := hw_dist
            _ ≤ 4 * w.1 0 := by linarith
        linarith
      rcases mem_sparseMountainProjSpace_iff_lt.mp w.2.1 with h0 | ⟨m, k, hk, hwk⟩
      · linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      · refine ⟨m, ?_, k, hk, hwk⟩
        by_contra! hmn
        have hm_lt : w.1 0 < (2 : ℝ) ^ (m + 1) := by
          rw [hwk]
          have h1 : (k : ℝ) * sparseMountainStep m <
              ((4 * 2 ^ (m / 2) : ℕ) : ℝ) * sparseMountainStep m :=
            mul_lt_mul_of_pos_right (by exact_mod_cast hk) (sparseMountainStep_pos m)
          rw [four_mul_pow_mul_sparseMountainStep] at h1
          have h2 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m + (2 : ℝ) ^ m := by ring
          linarith
        have hmn1 : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hmn)
        linarith
    have hxy1 : x.1 0 ≠ y.1 0 := fun h ↦ by
      apply hxy
      exact bijective_sparseMountainProj.1 (Subtype.ext h)
    have hdist_ge : |x.1 0 - y.1 0| ≤ dist x y := abs_sub_zero_le_dist_euc2 x.1 y.1
    rcases hxy1.lt_or_gt with hlt | hgt
    · obtain ⟨m, hmn, k, hk, hxk⟩ := h_coord x hx
      have hlt' : (2 : ℝ) ^ m + (k : ℝ) * sparseMountainStep m < y.1 0 := hxk ▸ hlt
      have h1 := le_sub_of_mem_sparseMountainProjSpace_of_lt hk y.2.1 hlt'
      rw [← hxk] at h1
      have h2 := sparseMountainStep_mono hmn
      have h3 : y.1 0 - x.1 0 ≤ |x.1 0 - y.1 0| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · obtain ⟨m, hmn, k, hk, hyk⟩ := h_coord y hy
      have hgt' : (2 : ℝ) ^ m + (k : ℝ) * sparseMountainStep m < x.1 0 := hyk ▸ hgt
      have h1 := le_sub_of_mem_sparseMountainProjSpace_of_lt hk x.2.1 hgt'
      rw [← hyk] at h1
      have h2 := sparseMountainStep_mono hmn
      have h3 : x.1 0 - y.1 0 ≤ |x.1 0 - y.1 0| := by
        rw [abs_of_nonneg (by linarith)]
      linarith
  · refine (tendsto_log_const_mul_pow_two_half_div (c := 1 / 4) (by norm_num) 0 3).congr fun n ↦ ?_
    rw [sparseMountainStep_def, Nat.add_zero]
    have h1 : (1 / 4 : ℝ) * (2 : ℝ) ^ (n - n / 2) = (2 : ℝ) ^ (n - n / 2) / 4 := by ring
    have h2 : n + 1 + 2 = n + 3 := by omega
    rw [h1, h2]
  · refine (tendsto_log_const_mul_pow_two_half_div (c := 3 / 4) (by norm_num) 3 2).congr fun n ↦ ?_
    rw [sparseMountainStep_def]
    congr 2; ring

/-- **Example 3.5** (`\label{trypnotq-iinvar}`, `sparse.tex:624–632`): the sparse Mountain Range
$M'$ is sparse at infinity. -/
theorem isSparseAtInfinity_sparseMountainRange :
    IsSparseAtInfinity sparseMountainRange :=
  sparseMountainRange_sparse_and_order.1

/-- **Example 3.5** (`\label{trypnotq-iinvar}`, `sparse.tex:624–632`): the sparse Mountain Range
$M'$ has sparsity order at infinity $\sigma(M') = 1 / 2$. -/
theorem hasSparsityOrder_sparseMountainRange :
    HasSparsityOrder sparseMountainRange (1 / 2) :=
  sparseMountainRange_sparse_and_order.2

end Papers.arxiv_2606_12202
