module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongmeng Xi, "A very short unified proof of
   Dar's conjecture and Log-Brunn--Minkowski in the plane", arXiv:2609.08495,
   https://arxiv.org/abs/2609.08495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_08495/README.md.
-/

public import Papers.arxiv_2609_08495.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Corollaries of Theorem 1.1: Log-Brunn--Minkowski, Planar Dar's Conjecture, and Errata

This module derives all planar corollaries of `main_lp_brunn_minkowski_fin_two` from
Dongmeng Xi, *A very short unified proof of Dar's conjecture and Log-Brunn--Minkowski in the
plane*, together with two counterexample witnesses documenting repaired source slips:

- **Midpoint Log-BM (`log_brunn_minkowski_half_fin_two`,
  `log_brunn_minkowski_half_rpow_fin_two`)**: taking $p = 0$ and $\mu = \sqrt{|K|/|L|}$ in
  Theorem 1.1 yields $|\frac{1}{2} \cdot K +_0 \frac{1}{2} \cdot L| \ge \sqrt{|K||L|}$.
- **Full planar Log-BM (`continuousOn_volumeReal_logCombinationBody`,
  `log_brunn_minkowski_fin_two`)**: dyadic bisection and continuity of
  $\lambda \mapsto |(1 - \lambda) \cdot K +_0 \lambda \cdot L|$ prove planar Log-BM for
  origin-symmetric bodies and all $\lambda \in [0, 1]$.
- **Alternative intersection inequality (`inter_volume_ge_min_fin_two`)**: taking $p = -\infty$
  and $\mu = r(R - 1)/(1 - r)$ when $r < 1 < R$ yields $|K \cap L| \ge \min(|K|/R, r|L|)$ for
  planar convex bodies in dilation position with $r \le 1 \le R$.
- **Planar Dar's conjecture (`brunn_minkowski_fin_two`, `dar_dilationPosition_fin_two`,
  `exists_eq_maxIntersectionVol`, `dar_conjecture_fin_two`)**: proves Dar's conjecture in
  $\mathbb{R}^2$ and attainment of `maxIntersectionVol K L` in all dimensions.
- **Errata counterexamples (`erratum_bo1_literal_counterexample`,
  `erratum_kcl_unrestricted_counterexample_lt_one`,
  `erratum_kcl_unrestricted_counterexample_gt_one`)**: witness the missing factor of $2$ in the
  literal statement of relative Bonnesen and the necessity of $r \le 1 \le R$ in the alternative
  intersection inequality.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

open ConvexBody Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_08495

/-! ### Auxiliary geometric and measure lemmas -/

private lemma volumeReal_pos_of_nonempty_interior_fin_two
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) := by
  have hmv : 0 < mixedVolume (fun _ : Fin 2 ↦ K) :=
    mixedVolume_pos_of_nonempty_interior (fun _ ↦ hK)
  rwa [mixedVolume_const (n := 2) (by decide) K] at hmv

private lemma volumeReal_smul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (c • s) =
      c ^ n * (volume : Measure (EuclideanSpace ℝ (Fin n))).real s := by
  rw [Measure.real, Measure.real, Measure.addHaar_smul, ENNReal.toReal_mul,
    abs_of_nonneg (pow_nonneg hc _), ENNReal.toReal_ofReal (pow_nonneg hc _),
    finrank_euclideanSpace_fin]

private lemma interior_smul_nonempty {n : ℕ} {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) {c : ℝ} (hc : 0 < c) :
    (interior ((c • L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hL
  have hmem : c • x₀ ∈ Homeomorph.smulOfNeZero c hc.ne' '' interior (L : Set _) := ⟨x₀, hx₀, rfl⟩
  rw [Homeomorph.image_interior] at hmem
  have hEq : Homeomorph.smulOfNeZero c hc.ne' '' (L : Set _) =
      ((c • L : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [ConvexBody.coe_smul]; rfl
  exact ⟨c • x₀, hEq ▸ hmem⟩

private lemma interior_vadd_nonempty {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    (interior ((a +ᵥ K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hK
  have hmem : a + x₀ ∈ Homeomorph.addLeft a '' interior (K : Set _) := ⟨x₀, hx₀, rfl⟩
  rw [Homeomorph.image_interior] at hmem
  have hEq : Homeomorph.addLeft a '' (K : Set _) =
      ((a +ᵥ K : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [ConvexBody.coe_vadd]; rfl
  exact ⟨a + x₀, hEq ▸ hmem⟩

private lemma zero_mem_interior_of_isOriginSymmetric {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hKsym : K.IsOriginSymmetric) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨x₀, hx₀⟩ := hK
  have hneg : -x₀ ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) := by
    have hmem : -x₀ ∈ Homeomorph.neg (EuclideanSpace ℝ (Fin n)) '' interior (K : Set _) :=
      ⟨x₀, hx₀, rfl⟩
    rw [Homeomorph.image_interior] at hmem
    have hEq : Homeomorph.neg (EuclideanSpace ℝ (Fin n)) '' (K : Set _) = (K : Set _) := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; exact (isOriginSymmetric_def K).mp hKsym y hy
      · intro hz; exact ⟨-z, (isOriginSymmetric_def K).mp hKsym z hz, neg_neg z⟩
    rwa [hEq] at hmem
  have hmid := K.convex.interior hx₀ hneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa [smul_neg] using hmid

private lemma smul_subset_self_of_zero_mem {n : ℕ}
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c • (L : Set (EuclideanSpace ℝ (Fin n))) ⊆ (L : Set (EuclideanSpace ℝ (Fin n))) := by
  rintro _ ⟨y, hy, rfl⟩
  simpa using L.convex h0L hy (sub_nonneg.mpr hc1) hc0 (sub_add_cancel 1 c)

private lemma innerSupportFun_pos_of_zero_mem_interior {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < K.innerSupportFun v.1 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0K)
  have hmem : (δ / 2) • v.1 ∈ (K : Set _) := hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      mem_sphere_zero_iff_norm.mp v.2, mul_one]
    exact half_lt_self hδ
  have hle := K.inner_le_innerSupportFun v.1 hmem
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.2,
    one_pow, mul_one] at hle
  linarith

/-! ### Midpoint Log-Brunn--Minkowski inequality -/

/-- **Midpoint planar Log-Brunn--Minkowski inequality**: for planar convex bodies
$K, L \subset \mathbb{R}^2$ with nonempty interiors in dilation position,
$$\left|\frac{1}{2} \cdot K +_0 \frac{1}{2} \cdot L\right| \ge \sqrt{|K| |L|}.$$ -/
theorem log_brunn_minkowski_half_fin_two (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hpos : InDilationPosition K L) :
    Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) *
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((lpMeanBody 0 le_rfl K L (inDilationPosition_iff.mp hpos).1
          (inDilationPosition_iff.mp hpos).2.1 : ConvexBody _) : Set _) := by
  let vK := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _)
  let vL := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)
  have hvK : 0 < vK := volumeReal_pos_of_nonempty_interior_fin_two hK
  have hvL : 0 < vL := volumeReal_pos_of_nonempty_interior_fin_two hL
  let mu : ℝ := Real.sqrt (vK / vL)
  have hmu : 0 < mu := Real.sqrt_pos.mpr (div_pos hvK hvL)
  have hmain := main_lp_brunn_minkowski_fin_two K L hK hL hpos 0 le_rfl hmu
  have hcalc : ∀ t : ℝ, 0 < t →
      lpPrefactor 0 t * ((vK / t + mu * vL) / (t + mu)) = Real.sqrt (vK * vL) := fun t ht ↦ by
    rw [lpPrefactor_zero ht.le]
    have hmu_sq : mu ^ 2 = vK / vL := Real.sq_sqrt (div_pos hvK hvL).le
    have hvK_eq : vK = mu ^ 2 * vL := by rw [hmu_sq, div_mul_cancel₀ _ hvL.ne']
    have hprod : mu * vL = Real.sqrt (vK * vL) := by
      rw [← Real.sqrt_sq (mul_pos hmu hvL).le, mul_pow, hmu_sq]
      congr 1; field_simp [hvL.ne']
    rw [← hprod]; field_simp [ht.ne', (add_pos ht hmu).ne']; nlinarith [hvK_eq]
  dsimp only at hmain
  rw [hcalc _ (relativeInradius_pos hK hL), hcalc _ (relativeOutradius_pos hK hL), min_self]
    at hmain
  exact hmain

/-- Equivalent real-power form of the midpoint planar Log-Brunn--Minkowski inequality:
$|K|^{1/2} |L|^{1/2} \le |\frac{1}{2} \cdot K +_0 \frac{1}{2} \cdot L|$. -/
theorem log_brunn_minkowski_half_rpow_fin_two (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hpos : InDilationPosition K L) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) ^ (1 / 2 : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) ^ (1 / 2 : ℝ) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((lpMeanBody 0 le_rfl K L (inDilationPosition_iff.mp hpos).1
          (inDilationPosition_iff.mp hpos).2.1 : ConvexBody _) : Set _) := by
  rw [← Real.mul_rpow measureReal_nonneg measureReal_nonneg, ← Real.sqrt_eq_rpow]
  exact log_brunn_minkowski_half_fin_two K L hK hL hpos

/-! ### Continuity of log-combination volume and full planar Log-BM -/

/-- Continuity of $\lambda \mapsto |(1 - \lambda) \cdot K +_0 \lambda \cdot L|$ on $[0, 1]$
for convex bodies $K, L \subset \mathbb{R}^n$ containing the origin in their interiors. -/
theorem continuousOn_volumeReal_logCombinationBody {n : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set _)) :
    ContinuousOn (fun lam : ℝ ↦
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (logCombinationSet lam K L))
      (Set.Icc (0 : ℝ) 1) := by
  intro lam hlam
  refine ContinuousAt.continuousWithinAt ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst : (fun t : ℝ ↦
        (volume : Measure (EuclideanSpace ℝ (Fin 0))).real (logCombinationSet t K L)) =
        fun _ ↦ (volume : Measure (EuclideanSpace ℝ (Fin 0))).real Set.univ := by
      ext t; congr 1; ext x; simp only [mem_logCombinationSet_iff, Set.mem_univ, iff_true]
      intro v; exfalso
      have hnorm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
      rw [Subsingleton.elim v.1 0, norm_zero] at hnorm; exact zero_ne_one hnorm
    rw [hconst]; exact continuousAt_const
  · let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    have hKpos : ∀ v : S, 0 < K.innerSupportFun v.1 :=
      fun v ↦ innerSupportFun_pos_of_zero_mem_interior h0K v
    have hLpos : ∀ v : S, 0 < L.innerSupportFun v.1 :=
      fun v ↦ innerSupportFun_pos_of_zero_mem_interior h0L v
    have hq_cont : Continuous (fun v : S ↦
        max (L.innerSupportFun v.1 / K.innerSupportFun v.1)
          (K.innerSupportFun v.1 / L.innerSupportFun v.1)) :=
      ((Convex.continuous_innerSupportFun_sphere L).div
          (Convex.continuous_innerSupportFun_sphere K) (fun v ↦ (hKpos v).ne')).max
        ((Convex.continuous_innerSupportFun_sphere K).div
          (Convex.continuous_innerSupportFun_sphere L) (fun v ↦ (hLpos v).ne'))
    have : Nonempty S := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩⟩
    obtain ⟨v₀, _, hv₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hq_cont.continuousOn
    let M : ℝ := max (L.innerSupportFun v₀.1 / K.innerSupportFun v₀.1)
      (K.innerSupportFun v₀.1 / L.innerSupportFun v₀.1)
    have hM_ge1 : 1 ≤ M := by
      have hprod : (L.innerSupportFun v₀.1 / K.innerSupportFun v₀.1) *
          (K.innerSupportFun v₀.1 / L.innerSupportFun v₀.1) = 1 := by
        field_simp [(hKpos v₀).ne', (hLpos v₀).ne']
      by_contra hlt; push Not at hlt
      have h1 := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 := lt_of_le_of_lt (le_max_right _ _) hlt
      have hpos1 : 0 < L.innerSupportFun v₀.1 / K.innerSupportFun v₀.1 :=
        div_pos (hLpos v₀) (hKpos v₀)
      nlinarith
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    have hratio : ∀ (t : ℝ) (v : S),
        M ^ (-|t - lam|) *
            (K.innerSupportFun v.1 ^ (1 - lam) * L.innerSupportFun v.1 ^ lam) ≤
          K.innerSupportFun v.1 ^ (1 - t) * L.innerSupportFun v.1 ^ t ∧
        K.innerSupportFun v.1 ^ (1 - t) * L.innerSupportFun v.1 ^ t ≤
          M ^ |t - lam| *
            (K.innerSupportFun v.1 ^ (1 - lam) * L.innerSupportFun v.1 ^ lam) := fun t v ↦ by
      have hq_le : L.innerSupportFun v.1 / K.innerSupportFun v.1 ≤ M :=
        (le_max_left _ _).trans (hv₀ (Set.mem_univ v))
      have hqinv_le : K.innerSupportFun v.1 / L.innerSupportFun v.1 ≤ M :=
        (le_max_right _ _).trans (hv₀ (Set.mem_univ v))
      have hq_pos := div_pos (hLpos v) (hKpos v)
      have hqinv_pos := div_pos (hKpos v) (hLpos v)
      have hMinv_q : M⁻¹ ≤ L.innerSupportFun v.1 / K.innerSupportFun v.1 := by
        rw [inv_le_iff_one_le_mul₀ hM_pos]
        have := mul_le_mul_of_nonneg_right hqinv_le hq_pos.le
        have h1 : K.innerSupportFun v.1 / L.innerSupportFun v.1 *
            (L.innerSupportFun v.1 / K.innerSupportFun v.1) = 1 := by
          field_simp [(hKpos v).ne', (hLpos v).ne']
        linarith
      have hMinv_qinv : M⁻¹ ≤ K.innerSupportFun v.1 / L.innerSupportFun v.1 := by
        rw [inv_le_iff_one_le_mul₀ hM_pos]
        have := mul_le_mul_of_nonneg_right hq_le hqinv_pos.le
        have h1 : L.innerSupportFun v.1 / K.innerSupportFun v.1 *
            (K.innerSupportFun v.1 / L.innerSupportFun v.1) = 1 := by
          field_simp [(hKpos v).ne', (hLpos v).ne']
        linarith
      have hpow : M ^ (-|t - lam|) ≤
          (L.innerSupportFun v.1 / K.innerSupportFun v.1) ^ (t - lam) ∧
          (L.innerSupportFun v.1 / K.innerSupportFun v.1) ^ (t - lam) ≤ M ^ |t - lam| := by
        rcases le_total lam t with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle), Real.rpow_neg hM_pos.le,
            ← Real.inv_rpow hM_pos.le]
          exact ⟨Real.rpow_le_rpow (inv_nonneg.mpr hM_pos.le) hMinv_q (sub_nonneg.mpr hle),
            Real.rpow_le_rpow hq_pos.le hq_le (sub_nonneg.mpr hle)⟩
        · have habs : |t - lam| = lam - t := by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
          have hrew : (L.innerSupportFun v.1 / K.innerSupportFun v.1) ^ (t - lam) =
              (K.innerSupportFun v.1 / L.innerSupportFun v.1) ^ (lam - t) := by
            rw [show t - lam = -(lam - t) by ring, Real.rpow_neg hq_pos.le,
              ← Real.inv_rpow hq_pos.le, inv_div]
          rw [habs, hrew, Real.rpow_neg hM_pos.le, ← Real.inv_rpow hM_pos.le]
          exact ⟨Real.rpow_le_rpow (inv_nonneg.mpr hM_pos.le) hMinv_qinv (sub_nonneg.mpr hle),
            Real.rpow_le_rpow hqinv_pos.le hqinv_le (sub_nonneg.mpr hle)⟩
      have hfac : K.innerSupportFun v.1 ^ (1 - t) * L.innerSupportFun v.1 ^ t =
          (L.innerSupportFun v.1 / K.innerSupportFun v.1) ^ (t - lam) *
            (K.innerSupportFun v.1 ^ (1 - lam) * L.innerSupportFun v.1 ^ lam) := by
        rw [Real.div_rpow (hLpos v).le (hKpos v).le, div_eq_mul_inv, ← Real.rpow_neg (hKpos v).le]
        have hK1 : K.innerSupportFun v.1 ^ (-(t - lam)) * K.innerSupportFun v.1 ^ (1 - lam) =
            K.innerSupportFun v.1 ^ (1 - t) := by rw [← Real.rpow_add (hKpos v)]; congr 1; ring
        have hL1 : L.innerSupportFun v.1 ^ (t - lam) * L.innerSupportFun v.1 ^ lam =
            L.innerSupportFun v.1 ^ t := by rw [← Real.rpow_add (hLpos v)]; congr 1; ring
        rw [← hK1, ← hL1]; ring
      have hbase_nn : 0 ≤ K.innerSupportFun v.1 ^ (1 - lam) * L.innerSupportFun v.1 ^ lam :=
        mul_nonneg (Real.rpow_nonneg (hKpos v).le _) (Real.rpow_nonneg (hLpos v).le _)
      rw [hfac]
      exact ⟨mul_le_mul_of_nonneg_right hpow.1 hbase_nn,
        mul_le_mul_of_nonneg_right hpow.2 hbase_nn⟩
    have hfin_lam : (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (logCombinationSet lam K L) ≠ ⊤ := by
      rw [← coe_logCombinationBody hlam K L (interior_subset h0K) (interior_subset h0L)]
      exact (logCombinationBody hlam K L _ _).isCompact.measure_lt_top.ne
    have hvol : ∀ t : ℝ,
        (M ^ (-|t - lam|)) ^ n *
            (volume : Measure (EuclideanSpace ℝ (Fin n))).real (logCombinationSet lam K L) ≤
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (logCombinationSet t K L) ∧
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (logCombinationSet t K L) ≤
          (M ^ |t - lam|) ^ n *
            (volume : Measure (EuclideanSpace ℝ (Fin n))).real (logCombinationSet lam K L) := by
      intro t
      have hc1 : 0 < M ^ (-|t - lam|) := Real.rpow_pos_of_pos hM_pos _
      have hc2 : 0 < M ^ |t - lam| := Real.rpow_pos_of_pos hM_pos _
      have hsub1 : (M ^ (-|t - lam|)) • logCombinationSet lam K L ⊆ logCombinationSet t K L := by
        rintro _ ⟨x, hx, rfl⟩; rw [mem_logCombinationSet_iff] at hx ⊢; intro v
        rw [real_inner_smul_left]
        exact (mul_le_mul_of_nonneg_left (hx v) hc1.le).trans (hratio t v).1
      have hsub2 : logCombinationSet t K L ⊆ (M ^ |t - lam|) • logCombinationSet lam K L := by
        intro x hx; rw [mem_logCombinationSet_iff] at hx
        refine ⟨(M ^ |t - lam|)⁻¹ • x, ?_, by
          dsimp; rw [smul_smul, mul_inv_cancel₀ hc2.ne', one_smul]⟩
        rw [mem_logCombinationSet_iff]; intro v; rw [real_inner_smul_left]
        have h2 := mul_le_mul_of_nonneg_left ((hx v).trans (hratio t v).2) (inv_nonneg.mpr hc2.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc2.ne', one_mul] at h2
      have hfin_t : (volume : Measure (EuclideanSpace ℝ (Fin n)))
          ((M ^ |t - lam|) • logCombinationSet lam K L) ≠ ⊤ := by
        rw [Measure.addHaar_smul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_lam
      exact ⟨by
          rw [← volumeReal_smul_nonneg hc1.le]
          exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfin_t (measure_mono hsub2))
            (measure_mono hsub1),
        by
          rw [← volumeReal_smul_nonneg hc2.le]
          exact ENNReal.toReal_mono hfin_t (measure_mono hsub2)⟩
    have hlow : Tendsto (fun t : ℝ ↦ (M ^ (-|t - lam|)) ^ n *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (logCombinationSet lam K L))
        (𝓝 lam) (𝓝 ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
          (logCombinationSet lam K L))) := by
      have hc : Continuous (fun t : ℝ ↦ (M ^ (-|t - lam|)) ^ n *
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (logCombinationSet lam K L)) :=
        (((continuous_const.rpow ((continuous_id.sub continuous_const).abs.neg)
          (fun _ ↦ Or.inl hM_pos.ne')).pow n).mul continuous_const)
      simpa using hc.tendsto lam
    have hhigh : Tendsto (fun t : ℝ ↦ (M ^ |t - lam|) ^ n *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (logCombinationSet lam K L))
        (𝓝 lam) (𝓝 ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
          (logCombinationSet lam K L))) := by
      have hc : Continuous (fun t : ℝ ↦ (M ^ |t - lam|) ^ n *
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (logCombinationSet lam K L)) :=
        (((continuous_const.rpow (continuous_id.sub continuous_const).abs
          (fun _ ↦ Or.inl hM_pos.ne')).pow n).mul continuous_const)
      simpa using hc.tendsto lam
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
      (fun t ↦ (hvol t).1) (fun t ↦ (hvol t).2)

/-- **Full planar Log-Brunn--Minkowski inequality**: for origin-symmetric planar convex bodies
$K, L \subset \mathbb{R}^2$ with nonempty interiors and every $\lambda \in [0, 1]$,
$$|(1 - \lambda) \cdot K +_0 \lambda \cdot L| \ge |K|^{1 - \lambda} |L|^\lambda.$$ -/
theorem log_brunn_minkowski_fin_two (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hKsym : K.IsOriginSymmetric) (hLsym : L.IsOriginSymmetric)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) ^ (1 - lam) *
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) ^ lam ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((logCombinationBody hlam K L hKsym.zero_mem hLsym.zero_mem : ConvexBody _) : Set _) := by
  rw [coe_logCombinationBody]
  have h0K := zero_mem_interior_of_isOriginSymmetric hK hKsym
  have h0L := zero_mem_interior_of_isOriginSymmetric hL hLsym
  let vK := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _)
  let vL := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)
  have hvK : 0 < vK := volumeReal_pos_of_nonempty_interior_fin_two hK
  have hvL : 0 < vL := volumeReal_pos_of_nonempty_interior_fin_two hL
  have hdyadic : ∀ (m k : ℕ), k ≤ 2 ^ m →
      vK ^ (1 - (k : ℝ) / (2 ^ m : ℝ)) * vL ^ ((k : ℝ) / (2 ^ m : ℝ)) ≤
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          (logCombinationSet ((k : ℝ) / (2 ^ m : ℝ)) K L) := by
    intro m; induction m with
    | zero =>
      intro k hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · have hEq : logCombinationSet 0 K L = (K : Set _) := by
          simpa using congrArg SetLike.coe
            (logCombinationBody_zero K L hKsym.zero_mem hLsym.zero_mem)
        simp [hEq, vK]
      · have hEq : logCombinationSet 1 K L = (L : Set _) := by
          simpa using congrArg SetLike.coe
            (logCombinationBody_one K L hKsym.zero_mem hLsym.zero_mem)
        simp [hEq, vL]
    | succ m ih =>
      intro k hk
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hEq : ((j + j : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ) = (j : ℝ) / (2 ^ m : ℝ) := by
          push_cast; rw [pow_succ]; ring
        rw [hEq]; exact ih j (by omega)
      · have hj1 : j ≤ 2 ^ m := by omega
        have hj2 : j + 1 ≤ 2 ^ m := by omega
        let t₁ : ℝ := (j : ℝ) / (2 ^ m : ℝ)
        let t₂ : ℝ := ((j + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)
        have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
        have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one h2m_pos).mpr (by exact_mod_cast hj1)⟩
        have ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one h2m_pos).mpr (by exact_mod_cast hj2)⟩
        have hmid_eq : (t₁ + t₂) / 2 = ((2 * j + 1 : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ) := by
          dsimp [t₁, t₂]; push_cast; rw [pow_succ]; ring
        have hmid_mem : (t₁ + t₂) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [ht₁.1, ht₂.1], by linarith [ht₁.2, ht₂.2]⟩
        let M₁ := logCombinationBody ht₁ K L hKsym.zero_mem hLsym.zero_mem
        let M₂ := logCombinationBody ht₂ K L hKsym.zero_mem hLsym.zero_mem
        have hM₁_int : (interior (M₁ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
          ⟨0, zero_mem_interior_logCombinationBody ht₁ h0K h0L⟩
        have hM₂_int : (interior (M₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
          ⟨0, zero_mem_interior_logCombinationBody ht₂ h0K h0L⟩
        have hposM : InDilationPosition M₁ M₂ := inDilationPosition_of_isOriginSymmetric
          hM₁_int hM₂_int (logCombinationBody_isOriginSymmetric ht₁ hKsym hLsym)
          (logCombinationBody_isOriginSymmetric ht₂ hKsym hLsym)
        have hhalf := log_brunn_minkowski_half_fin_two M₁ M₂ hM₁_int hM₂_int hposM
        have hinc := lpMeanBody_zero_logCombinationBody_le ht₁ ht₂ K L hKsym.zero_mem hLsym.zero_mem
        have hvol_le : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
            ((lpMeanBody 0 le_rfl M₁ M₂ (inDilationPosition_iff.mp hposM).1
              (inDilationPosition_iff.mp hposM).2.1 : ConvexBody _) : Set _) ≤
            (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
              (logCombinationSet ((t₁ + t₂) / 2) K L) := by
          rw [← coe_logCombinationBody hmid_mem K L hKsym.zero_mem hLsym.zero_mem]
          exact ENNReal.toReal_mono
            (logCombinationBody hmid_mem K L _ _).isCompact.measure_lt_top.ne (measure_mono hinc)
        have hih₁ := ih j hj1
        have hih₂ := ih (j + 1) hj2
        rw [← coe_logCombinationBody ht₁ K L hKsym.zero_mem hLsym.zero_mem] at hih₁
        rw [← coe_logCombinationBody ht₂ K L hKsym.zero_mem hLsym.zero_mem] at hih₂
        have hsqrt_le : vK ^ (1 - (t₁ + t₂) / 2) * vL ^ ((t₁ + t₂) / 2) ≤
            Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (M₁ : Set _) *
              (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (M₂ : Set _)) := by
          have hLHS_eq : vK ^ (1 - (t₁ + t₂) / 2) * vL ^ ((t₁ + t₂) / 2) =
              Real.sqrt ((vK ^ (1 - t₁) * vL ^ t₁) * (vK ^ (1 - t₂) * vL ^ t₂)) := by
            rw [Real.sqrt_eq_rpow]
            have hre : (vK ^ (1 - t₁) * vL ^ t₁) * (vK ^ (1 - t₂) * vL ^ t₂) =
                (vK ^ (1 - t₁) * vK ^ (1 - t₂)) * (vL ^ t₁ * vL ^ t₂) := by ring
            rw [hre, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_add hvK,
              ← Real.rpow_mul hvK.le, ← Real.rpow_add hvL, ← Real.rpow_mul hvL.le]
            congr 2 <;> ring
          rw [hLHS_eq]
          exact Real.sqrt_le_sqrt (mul_le_mul hih₁ hih₂ (by positivity) measureReal_nonneg)
        rw [← hmid_eq]; exact hsqrt_le.trans (hhalf.trans hvol_le)
  let seq : ℕ → ℝ := fun m ↦ (Nat.floor (lam * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ)
  have hseq_mem : ∀ m : ℕ, seq m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
    have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    exact ⟨by positivity, (div_le_one h2m_pos).mpr
      ((Nat.floor_le (mul_nonneg hlam.1 h2m_pos.le)).trans (by nlinarith [hlam.2, h2m_pos]))⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝 lam) := by
    have hlow : Tendsto (fun m : ℕ ↦ lam - (1 / 2 : ℝ) ^ m) atTop (𝓝 lam) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
    · intro m
      have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have hlt := Nat.lt_floor_add_one (lam * (2 ^ m : ℝ))
      dsimp only [seq]
      rw [one_div, inv_pow, ← one_div, sub_le_iff_le_add]
      have hdiv := (div_le_div_iff_of_pos_right h2m_pos).mpr
        (by linarith : lam * 2 ^ m ≤ (Nat.floor (lam * 2 ^ m) : ℝ) + 1)
      simpa [mul_div_cancel_right₀ _ h2m_pos.ne', add_div] using hdiv
    · intro m; have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      dsimp only [seq]; rw [div_le_iff₀ h2m_pos]
      exact Nat.floor_le (mul_nonneg hlam.1 h2m_pos.le)
  have hLHS_tendsto : Tendsto (fun m : ℕ ↦ vK ^ (1 - seq m) * vL ^ seq m) atTop
      (𝓝 (vK ^ (1 - lam) * vL ^ lam)) :=
    (((continuous_const.rpow (continuous_const.sub continuous_id) (fun _ ↦ Or.inl hvK.ne')).mul
      (continuous_const.rpow continuous_id (fun _ ↦ Or.inl hvL.ne'))).tendsto lam).comp
      hseq_tendsto
  have hRHS_tendsto : Tendsto (fun m : ℕ ↦
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (logCombinationSet (seq m) K L)) atTop
      (𝓝 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (logCombinationSet lam K L))) :=
    ((continuousOn_volumeReal_logCombinationBody K L h0K h0L).continuousWithinAt hlam).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tendsto
        (Eventually.of_forall hseq_mem))
  refine le_of_tendsto_of_tendsto hLHS_tendsto hRHS_tendsto (Eventually.of_forall fun m ↦ ?_)
  have hk_le : Nat.floor (lam * (2 ^ m : ℝ)) ≤ 2 ^ m := by
    have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have h1 : (Nat.floor (lam * (2 ^ m : ℝ)) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.floor_le (mul_nonneg hlam.1 h2m_pos.le)).trans
        (by nlinarith [hlam.2, h2m_pos] : lam * (2 ^ m : ℝ) ≤ (2 ^ m : ℝ))
    exact_mod_cast h1
  exact hdyadic m (Nat.floor (lam * (2 ^ m : ℝ))) hk_le

/-! ### Alternative intersection inequality -/

/-- **Alternative intersection inequality**: for planar convex bodies
$K, L \subset \mathbb{R}^2$ with nonempty interiors in dilation position satisfying
$r(K, L) \le 1 \le R(K, L)$,
$$|K \cap L| \ge \min\!\left(\frac{|K|}{R(K, L)},\, r(K, L) |L|\right).$$ -/
theorem inter_volume_ge_min_fin_two (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hpos : InDilationPosition K L)
    (hr1 : relativeInradius K L ≤ 1) (h1R : 1 ≤ relativeOutradius K L) :
    min ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) / relativeOutradius K L)
        (relativeInradius K L * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real ((K : Set _) ∩ (L : Set _)) := by
  have hpos' := inDilationPosition_iff.mp hpos
  rcases eq_or_lt_of_le hr1 with hr_eq | hr_lt
  · have hLK : (L : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (K : Set _) := by
      have hsub := hpos'.2.2.1; rwa [hr_eq, one_smul] at hsub
    rw [Set.inter_eq_right.mpr hLK]
    exact (min_le_right _ _).trans (by rw [hr_eq, one_mul])
  · rcases eq_or_lt_of_le h1R with hR_eq | hR_gt
    · have hKL : (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (L : Set _) := by
        have hsub := hpos'.2.2.2; rwa [← hR_eq, one_smul] at hsub
      rw [Set.inter_eq_left.mpr hKL]
      exact (min_le_left _ _).trans (by rw [← hR_eq, div_one])
    · let r := relativeInradius K L
      let R := relativeOutradius K L
      let vK := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _)
      let vL := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)
      have hr_pos : 0 < r := relativeInradius_pos hK hL
      have hR_pos : 0 < R := relativeOutradius_pos hK hL
      have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
      have hRm1 : 0 < R - 1 := sub_pos.mpr hR_gt
      have hRmr : 0 < R - r := by linarith
      let mu : ℝ := r * (R - 1) / (1 - r)
      have hmu : 0 < mu := div_pos (mul_pos hr_pos hRm1) h1mr
      have hmain := main_lp_brunn_minkowski_fin_two K L hK hL hpos ⊥ bot_le hmu
      dsimp only at hmain
      rw [lpMeanBody_bot_coe, lpPrefactor_bot, lpPrefactor_bot,
        min_eq_left hr1, min_eq_right h1R, one_pow, one_mul] at hmain
      let m := min (vK / R) (r * vL)
      have hm1 : m ≤ vK / R := min_le_left _ _
      have hm2 : m ≤ r * vL := min_le_right _ _
      have hterm_r : m ≤ r ^ 2 * ((vK / r + mu * vL) / (r + mu)) := by
        have hden : r + mu = r * (R - r) / (1 - r) := by
          dsimp [mu]; field_simp [h1mr.ne']; ring
        have hrew : r ^ 2 * ((vK / r + mu * vL) / (r + mu)) =
            (R * (1 - r) / (R - r)) * (vK / R) + (r * (R - 1) / (R - r)) * (r * vL) := by
          rw [hden]; dsimp [mu]; field_simp [hr_pos.ne', hR_pos.ne', h1mr.ne', hRmr.ne']
        rw [hrew]
        have hw1 : 0 ≤ R * (1 - r) / (R - r) := div_nonneg (mul_nonneg hR_pos.le h1mr.le) hRmr.le
        have hw2 : 0 ≤ r * (R - 1) / (R - r) := div_nonneg (mul_nonneg hr_pos.le hRm1.le) hRmr.le
        have hwsum : R * (1 - r) / (R - r) + r * (R - 1) / (R - r) = 1 := by
          field_simp [hRmr.ne']; ring
        have h1 := mul_le_mul_of_nonneg_left hm1 hw1
        have h2 := mul_le_mul_of_nonneg_left hm2 hw2
        linarith [show (R * (1 - r) / (R - r) + r * (R - 1) / (R - r)) * m = m by
          rw [hwsum, one_mul]]
      have hterm_R : m ≤ (vK / R + mu * vL) / (R + mu) := by
        have hden : R + mu = (R - r) / (1 - r) := by
          dsimp [mu]; field_simp [h1mr.ne']; ring
        have hrew : (vK / R + mu * vL) / (R + mu) =
            ((1 - r) / (R - r)) * (vK / R) + ((R - 1) / (R - r)) * (r * vL) := by
          rw [hden]; dsimp [mu]; field_simp [hR_pos.ne', h1mr.ne', hRmr.ne']
        rw [hrew]
        have hw1 : 0 ≤ (1 - r) / (R - r) := div_nonneg h1mr.le hRmr.le
        have hw2 : 0 ≤ (R - 1) / (R - r) := div_nonneg hRm1.le hRmr.le
        have hwsum : (1 - r) / (R - r) + (R - 1) / (R - r) = 1 := by
          field_simp [hRmr.ne']; ring
        have h1 := mul_le_mul_of_nonneg_left hm1 hw1
        have h2 := mul_le_mul_of_nonneg_left hm2 hw2
        linarith [show ((1 - r) / (R - r) + (R - 1) / (R - r)) * m = m by
          rw [hwsum, one_mul]]
      exact (le_min hterm_r hterm_R).trans hmain

/-! ### Planar Brunn--Minkowski and Dar's conjecture -/

/-- **Planar Brunn--Minkowski inequality**: for all planar convex bodies
$K, L \subset \mathbb{R}^2$, $|K|^{1/2} + |L|^{1/2} \le |K + L|^{1/2}$. -/
theorem brunn_minkowski_fin_two (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _)) +
        Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) ≤
      Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((K + L : ConvexBody _) : Set _)) := by
  have hexp := volumeReal_add_smul_fin_two K L zero_le_one
  rw [one_smul, mul_one, one_pow, one_mul, ← mixedArea_eq_mixedVolume_fin2] at hexp
  have haf := sqrt_volume_mul_le_mixedArea K L
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg]
  linarith

/-- **Planar Dar inequality in dilation position**: for ALL planar convex bodies
$K, L \subset \mathbb{R}^2$ with nonempty interiors in dilation position (with no restriction
on $r(K, L)$ or $R(K, L)$),
$$|K \cap L|^{1/2} + \frac{|K|^{1/2} |L|^{1/2}}{|K \cap L|^{1/2}} \le |K + L|^{1/2}.$$ -/
theorem dar_dilationPosition_fin_two (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hpos : InDilationPosition K L) :
    Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real ((K : Set _) ∩ (L : Set _))) +
        Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _)) *
          Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) /
          Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real
            ((K : Set _) ∩ (L : Set _))) ≤
      Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((K + L : ConvexBody _) : Set _)) := by
  let r := relativeInradius K L
  let R := relativeOutradius K L
  let vK := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _)
  let vL := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)
  let vI := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real ((K : Set _) ∩ (L : Set _))
  have hvK : 0 < vK := volumeReal_pos_of_nonempty_interior_fin_two hK
  have hvL : 0 < vL := volumeReal_pos_of_nonempty_interior_fin_two hL
  have hvI : 0 < vI := by
    have h := volumeReal_lpMeanBody_pos hK hL hpos (p := ⊥) bot_le
    rwa [lpMeanBody_bot_coe] at h
  have hpos' := inDilationPosition_iff.mp hpos
  have hr_pos : 0 < r := relativeInradius_pos hK hL
  have hR_pos : 0 < R := relativeOutradius_pos hK hL
  by_cases hR1 : R ≤ 1
  · have hKL : (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (L : Set _) :=
      hpos'.2.2.2.trans (smul_subset_self_of_zero_mem hpos'.2.1 hR_pos.le hR1)
    have hIeq : vI = vK := by dsimp [vI, vK]; rw [Set.inter_eq_left.mpr hKL]
    change Real.sqrt vI + Real.sqrt vK * Real.sqrt vL / Real.sqrt vI ≤ _
    rw [hIeq, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hvK).ne']
    exact brunn_minkowski_fin_two K L
  · by_cases h1r : 1 ≤ r
    · have hLK : (L : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (K : Set _) := by
        intro y hy
        have hmem : r⁻¹ • y ∈ (L : Set _) := smul_subset_self_of_zero_mem hpos'.2.1
          (inv_nonneg.mpr hr_pos.le) (inv_le_one_of_one_le₀ h1r) ⟨y, hy, rfl⟩
        exact hpos'.2.2.1 ⟨r⁻¹ • y, hmem, by
          dsimp; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]⟩
      have hIeq : vI = vL := by dsimp [vI, vL]; rw [Set.inter_eq_right.mpr hLK]
      change Real.sqrt vI + Real.sqrt vK * Real.sqrt vL / Real.sqrt vI ≤ _
      rw [hIeq, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hvL).ne', add_comm]
      exact brunn_minkowski_fin_two K L
    · push Not at hR1 h1r
      have hinter := inter_volume_ge_min_fin_two K L hK hL hpos h1r.le hR1.le
      have hvI_le_K : vI ≤ vK :=
        ENNReal.toReal_mono K.isCompact.measure_lt_top.ne (measure_mono Set.inter_subset_left)
      have hvI_le_L : vI ≤ vL :=
        ENNReal.toReal_mono L.isCompact.measure_lt_top.ne (measure_mono Set.inter_subset_right)
      have hstep : ∃ t : ℝ, r ≤ t ∧ t ≤ R ∧
          (1 + 1 / t) * vK + (1 + t) * vL = vI + vK + vL + vK * vL / vI := by
        rcases min_le_iff.mp hinter with hcase1 | hcase2
        · refine ⟨vK / vI, h1r.le.trans ((one_le_div hvI).mpr hvI_le_K),
            (div_le_iff₀ hvI).mpr (by have := (div_le_iff₀ hR_pos).mp hcase1; linarith), ?_⟩
          field_simp [hvK.ne', hvI.ne']; ring
        · refine ⟨vI / vL, (le_div_iff₀ hvL).mpr hcase2,
            ((div_le_one hvL).mpr hvI_le_L).trans hR1.le, ?_⟩
          field_simp [hvL.ne', hvI.ne']; ring
      obtain ⟨t, htr, htR, hident⟩ := hstep
      have hbon := relative_bonnesen_add_fin_two K L hK hL htr htR
      have hamgm : 2 * (Real.sqrt vK * Real.sqrt vL) ≤ vK + vL := by
        have hsq : 0 ≤ (Real.sqrt vK - Real.sqrt vL) ^ 2 := sq_nonneg _
        have h1 : (Real.sqrt vK - Real.sqrt vL) ^ 2 =
            vK + vL - 2 * (Real.sqrt vK * Real.sqrt vL) := by
          rw [sub_sq, Real.sq_sqrt hvK.le, Real.sq_sqrt hvL.le]; ring
        linarith
      have hLHS_nn : 0 ≤ Real.sqrt vI + Real.sqrt vK * Real.sqrt vL / Real.sqrt vI := by positivity
      change Real.sqrt vI + Real.sqrt vK * Real.sqrt vL / Real.sqrt vI ≤ _
      rw [← Real.sqrt_sq hLHS_nn]
      refine Real.sqrt_le_sqrt ?_
      have hsq_eq : (Real.sqrt vI + Real.sqrt vK * Real.sqrt vL / Real.sqrt vI) ^ 2 =
          vI + 2 * (Real.sqrt vK * Real.sqrt vL) + vK * vL / vI := by
        rw [add_sq, Real.sq_sqrt hvI.le, div_pow, mul_pow,
          Real.sq_sqrt hvK.le, Real.sq_sqrt hvL.le, Real.sq_sqrt hvI.le]
        field_simp [(Real.sqrt_pos.mpr hvI).ne']
      rw [hsq_eq]
      change (1 + 1 / t) * vK + (1 + t) * vL ≤ _ at hbon
      linarith

private lemma continuous_volumeReal_inter_vadd {n : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real ((K : Set _) ∩ (x +ᵥ (L : Set _)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let uK : E → ℝ := (K : Set E).indicator (fun _ ↦ (1 : ℝ))
  let uL : E → ℝ := (L : Set E).indicator (fun _ ↦ (1 : ℝ))
  have huL_int : Integrable uL (volume : Measure E) :=
    (integrableOn_const (hs := L.isCompact.measure_lt_top.ne) (C := (1 : ℝ))).integrable_indicator
      L.isCompact.measurableSet
  have htrans := (memLp_one_iff_integrable.mpr huL_int).tendsto_eLpNorm_comp_add_sub
    le_rfl ENNReal.one_ne_top
  have hprod_eq : ∀ x : E, (fun y : E ↦ uK y * uL (y - x)) =
      ((K : Set E) ∩ (x +ᵥ (L : Set E))).indicator (fun _ ↦ (1 : ℝ)) := fun x ↦ by
    funext y
    by_cases hyK : y ∈ (K : Set E)
    · by_cases hyL : y - x ∈ (L : Set E)
      · have hyxL : y ∈ x +ᵥ (L : Set E) := ⟨y - x, hyL, by simp [vadd_eq_add]⟩
        simp [uK, uL, hyK, hyL, hyxL]
      · have hyxL : y ∉ x +ᵥ (L : Set E) := by
          rintro ⟨l, hl, rfl⟩; exact hyL (by simpa [vadd_eq_add] using hl)
        simp [uK, uL, hyK, hyL, hyxL]
    · simp [uK, hyK]
  have hprod_int : ∀ x : E, Integrable (fun y : E ↦ uK y * uL (y - x)) (volume : Measure E) :=
    fun x ↦ by
      rw [hprod_eq x]
      have hfin : (volume : Measure E) ((K : Set E) ∩ (x +ᵥ (L : Set E))) < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_left) K.isCompact.measure_lt_top
      exact (integrableOn_const (hs := hfin.ne) (C := (1 : ℝ))).integrable_indicator
        (K.isCompact.measurableSet.inter (L.isCompact.vadd x).measurableSet)
  have hval : ∀ x : E,
      (volume : Measure E).real ((K : Set E) ∩ (x +ᵥ (L : Set E))) =
        ∫ y : E, uK y * uL (y - x) ∂(volume : Measure E) := fun x ↦ by
    rw [hprod_eq x, integral_indicator_const _
      (K.isCompact.measurableSet.inter (L.isCompact.vadd x).measurableSet), smul_eq_mul, mul_one]
  rw [continuous_iff_continuousAt]
  intro x
  have hdiff_le : ∀ x' : E,
      |(volume : Measure E).real ((K : Set E) ∩ (x' +ᵥ (L : Set E))) -
          (volume : Measure E).real ((K : Set E) ∩ (x +ᵥ (L : Set E)))| ≤
        (eLpNorm (fun z : E ↦ uL (z + (x - x')) - uL z) 1 (volume : Measure E)).toReal := by
    intro x'
    rw [hval x', hval x, ← integral_sub (hprod_int x') (hprod_int x)]
    have hdiff_int : Integrable (fun y : E ↦ ‖uL (y - x') - uL (y - x)‖) (volume : Measure E) :=
      ((huL_int.comp_sub_right x').sub (huL_int.comp_sub_right x)).norm
    calc |∫ y : E, (uK y * uL (y - x') - uK y * uL (y - x)) ∂(volume : Measure E)|
        = ‖∫ y : E, (uK y * uL (y - x') - uK y * uL (y - x)) ∂(volume : Measure E)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ y : E, ‖uK y * uL (y - x') - uK y * uL (y - x)‖ ∂(volume : Measure E) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : E, ‖uL (y - x') - uL (y - x)‖ ∂(volume : Measure E) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdiff_int
            (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [← mul_sub, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (by by_cases hy : y ∈ (K : Set E) <;> simp [uK, hy])
      _ = ∫ z : E, ‖uL (z + (x - x')) - uL z‖ ∂(volume : Measure E) := by
          rw [← integral_add_right_eq_self (fun y : E ↦ ‖uL (y - x') - uL (y - x)‖) x]
          congr 1; funext z
          rw [show z + x - x' = z + (x - x') by abel, add_sub_cancel_right]
      _ = (eLpNorm (fun z : E ↦ uL (z + (x - x')) - uL z) 1 (volume : Measure E)).toReal := by
          have hmeas : AEStronglyMeasurable (fun z : E ↦ uL (z + (x - x')) - uL z)
              (volume : Measure E) :=
            ((huL_int.comp_add_right (x - x')).sub huL_int).aestronglyMeasurable
          rw [eLpNorm_one_eq_lintegral_eNorm, integral_norm_eq_lintegral_eNorm hmeas]
          exact hmeas
  have hto0 : Tendsto (fun x' : E ↦
      (eLpNorm (fun z : E ↦ uL (z + (x - x')) - uL z) 1 (volume : Measure E)).toReal)
      (𝓝 x) (𝓝 0) := by
    have hsub0 : Tendsto (fun x' : E ↦ x - x') (𝓝 x) (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := x)).sub (continuous_id.tendsto x)
    have htr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (htrans.comp hsub0)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using htr
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hto0) ε hε] with x' hx'
  change dist _ 0 < ε at hx'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hx'
  rw [Real.dist_eq]
  exact (hdiff_le x').trans_lt hx'

/-- **Attainment of `maxIntersectionVol`**: for any two convex bodies
$K, L \subset \mathbb{R}^n$, the supremum $M(K, L) = \sup_{x \in \mathbb{R}^n} |K \cap (x + L)|$
is attained at some translation $x \in \mathbb{R}^n$. -/
theorem exists_eq_maxIntersectionVol {n : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real ((K : Set _) ∩ (x +ᵥ (L : Set _))) =
        maxIntersectionVol K L := by
  let E := EuclideanSpace ℝ (Fin n)
  let C : Set E := (fun p : E × E ↦ p.1 - p.2) '' ((K : Set E) ×ˢ (L : Set E))
  have hC_comp : IsCompact C := (K.isCompact.prod L.isCompact).image continuous_sub
  have hC_ne : C.Nonempty := by
    obtain ⟨k, hk⟩ := K.nonempty; obtain ⟨l, hl⟩ := L.nonempty
    exact ⟨k - l, ⟨(k, l), ⟨hk, hl⟩, rfl⟩⟩
  obtain ⟨x₀, _, hx₀_max⟩ :=
    hC_comp.exists_isMaxOn hC_ne (continuous_volumeReal_inter_vadd K L).continuousOn
  refine ⟨x₀, le_antisymm (volumeReal_inter_vadd_le_maxIntersectionVol K L x₀) ?_⟩
  rw [maxIntersectionVol_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  by_cases hxC : x ∈ C
  · exact hx₀_max hxC
  · have hempty : (K : Set E) ∩ (x +ᵥ (L : Set E)) = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_vadd_set, vadd_eq_add, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro hzK ⟨l, hl, rfl⟩
      exact hxC ⟨(x + l, l), ⟨hzK, hl⟩, by dsimp; abel⟩
    dsimp only; rw [hempty, measureReal_empty]; exact measureReal_nonneg

/-- **Planar Dar's conjecture**: for ALL planar convex bodies $K, L \subset \mathbb{R}^2$
with nonempty interiors,
$$M(K, L)^{1/2} + \frac{|K|^{1/2} |L|^{1/2}}{M(K, L)^{1/2}} \le |K + L|^{1/2}.$$ -/
theorem dar_conjecture_fin_two (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    Real.sqrt (maxIntersectionVol K L) +
        Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _)) *
          Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) /
          Real.sqrt (maxIntersectionVol K L) ≤
      Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((K + L : ConvexBody _) : Set _)) := by
  obtain ⟨a, b, hpos⟩ := exists_vadd_inDilationPosition hK hL
  let K' := a +ᵥ K
  let L' := b +ᵥ L
  have hK' := interior_vadd_nonempty a hK
  have hL' := interior_vadd_nonempty b hL
  have hdar' := dar_dilationPosition_fin_two K' L' hK' hL' hpos
  have hvK_eq : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K' : Set _) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) := by
    simp [K', ConvexBody.coe_vadd, Measure.real, measure_vadd]
  have hvL_eq : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L' : Set _) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) := by
    simp [L', ConvexBody.coe_vadd, Measure.real, measure_vadd]
  have hvSum_eq : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      ((K' + L' : ConvexBody _) : Set _) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real ((K + L : ConvexBody _) : Set _) := by
    have hset : ((K' + L' : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) =
        (a + b) +ᵥ ((K + L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
      ext z
      simp only [K', L', ConvexBody.coe_add, ConvexBody.coe_vadd, Set.mem_add, Set.mem_vadd_set,
        vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
        exact ⟨k + l, ⟨k, hk, l, hl, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨k, hk, l, hl, rfl⟩, rfl⟩
        exact ⟨a + k, ⟨k, hk, rfl⟩, b + l, ⟨l, hl, rfl⟩, by abel⟩
    rw [hset, Measure.real, Measure.real, measure_vadd]
  have hM_eq : maxIntersectionVol K' L' = maxIntersectionVol K L := by
    dsimp [K', L']; rw [maxIntersectionVol_vadd_left, maxIntersectionVol_vadd_right]
  let s := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real ((K' : Set _) ∩ (L' : Set _))
  let M := maxIntersectionVol K L
  let P := Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _)) *
    Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _))
  have hs_pos : 0 < s := by
    have h := volumeReal_lpMeanBody_pos hK' hL' hpos (p := ⊥) bot_le
    rwa [lpMeanBody_bot_coe] at h
  have hs_le_M : s ≤ M := by
    dsimp only [s, M]; rw [← hM_eq]; exact volumeReal_inter_le_maxIntersectionVol K' L'
  have hM_pos : 0 < M := hs_pos.trans_le hs_le_M
  have hM_le_P : M ≤ P := by
    have h1 := maxIntersectionVol_le_sqrt_mul K L
    rwa [Real.sqrt_mul measureReal_nonneg] at h1
  have hu_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hv_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hu_le_v : Real.sqrt s ≤ Real.sqrt M := Real.sqrt_le_sqrt hs_le_M
  have huv_le_P : Real.sqrt s * Real.sqrt M ≤ P :=
    ((mul_le_mul_of_nonneg_right hu_le_v hv_pos.le).trans_eq (Real.mul_self_sqrt hM_pos.le)).trans
      hM_le_P
  have hmono : Real.sqrt M + P / Real.sqrt M ≤ Real.sqrt s + P / Real.sqrt s := by
    have hEq : (Real.sqrt s + P / Real.sqrt s) - (Real.sqrt M + P / Real.sqrt M) =
        (Real.sqrt M - Real.sqrt s) * (P - Real.sqrt s * Real.sqrt M) /
          (Real.sqrt s * Real.sqrt M) := by field_simp [hu_pos.ne', hv_pos.ne']; ring
    have hnn : 0 ≤ (Real.sqrt s + P / Real.sqrt s) - (Real.sqrt M + P / Real.sqrt M) := by
      rw [hEq]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu_le_v) (sub_nonneg.mpr huv_le_P))
        (mul_pos hu_pos hv_pos).le
    linarith
  rw [hvK_eq, hvL_eq, hvSum_eq] at hdar'
  exact hmono.trans hdar'

/-! ### Source-Typo Counterexamples -/

/-- Counterexample to the literal inequality $V(K, L) \ge |K|/t + t|L|$ (missing factor of $2$
on the left-hand side): at $K = L = B^2$ and $t = 1$, $r = R = 1$ and both bodies have nonempty
interiors in dilation position, yet $V(B^2, B^2) = |B^2| < 2 |B^2|$. -/
theorem erratum_bo1_literal_counterexample :
    (interior (ConvexBody.unitBall 2 : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      ConvexBody.InDilationPosition (ConvexBody.unitBall 2) (ConvexBody.unitBall 2) ∧
      ConvexBody.relativeInradius (ConvexBody.unitBall 2) (ConvexBody.unitBall 2) = 1 ∧
      ConvexBody.relativeOutradius (ConvexBody.unitBall 2) (ConvexBody.unitBall 2) = 1 ∧
      mixedArea (ConvexBody.unitBall 2) (ConvexBody.unitBall 2) <
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (ConvexBody.unitBall 2 : Set _) / 1 +
          1 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
            (ConvexBody.unitBall 2 : Set _) := by
  have hB : (interior (unitBall 2 : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    interior_unitBall_nonempty 2
  obtain ⟨hpos, hr, hR⟩ := inDilationPosition_smul_unitBall_fin_two zero_lt_one
  rw [one_smul] at hpos hr hR
  have hvB : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (unitBall 2 : Set _) :=
    volumeReal_pos_of_nonempty_interior_fin_two hB
  refine ⟨hB, hpos, hr, hR, ?_⟩
  rw [mixedArea_self]; linarith

/-- Counterexample showing that $|K \cap L| \ge \min(|K|/R, r|L|)$ fails without the hypothesis
$r \le 1 \le R$: at $K = \frac{1}{2} B^2$ and $L = B^2$, both bodies have nonempty interiors in
dilation position with $r = R = \frac{1}{2} < 1$, yet $|K \cap L| = \frac{1}{4}|B^2| <
\frac{1}{2}|B^2| = \min(|K|/R, r|L|)$. -/
theorem erratum_kcl_unrestricted_counterexample_lt_one :
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := (1 / 2 : ℝ) • ConvexBody.unitBall 2
    let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ConvexBody.unitBall 2
    (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      ConvexBody.InDilationPosition K L ∧
      ConvexBody.relativeInradius K L = 1 / 2 ∧
      ConvexBody.relativeOutradius K L = 1 / 2 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real ((K : Set _) ∩ (L : Set _)) <
        min ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) /
              ConvexBody.relativeOutradius K L)
            (ConvexBody.relativeInradius K L *
              (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) := by
  intro K L
  have hB := interior_unitBall_nonempty 2
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hpos, hr, hR⟩ := inDilationPosition_smul_unitBall_fin_two hc
  have hvL : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) :=
    volumeReal_pos_of_nonempty_interior_fin_two hB
  have hKL : (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (L : Set _) := by
    rw [ConvexBody.coe_smul]
    exact smul_subset_self_of_zero_mem (inDilationPosition_iff.mp hpos).2.1 hc.le (by norm_num)
  have hvK : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) =
      (1 / 4 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) := by
    change (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (((1 / 2 : ℝ) • L : ConvexBody _) : Set _) = _
    rw [ConvexBody.coe_smul, volumeReal_smul_nonneg hc.le]; ring
  refine ⟨interior_smul_nonempty hB hc, hB, hpos, hr, hR, ?_⟩
  rw [Set.inter_eq_left.mpr hKL, hr, hR, hvK]
  exact lt_min (by linarith) (by linarith)

/-- Counterexample showing that $|K \cap L| \ge \min(|K|/R, r|L|)$ also fails when $1 < r \le R$:
at $K = 2 B^2$ and $L = B^2$, both bodies have nonempty interiors in dilation position with
$r = R = 2 > 1$, yet $|K \cap L| = |B^2| < 2 |B^2| = \min(|K|/R, r|L|)$. -/
theorem erratum_kcl_unrestricted_counterexample_gt_one :
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := (2 : ℝ) • ConvexBody.unitBall 2
    let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ConvexBody.unitBall 2
    (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      ConvexBody.InDilationPosition K L ∧
      ConvexBody.relativeInradius K L = 2 ∧
      ConvexBody.relativeOutradius K L = 2 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real ((K : Set _) ∩ (L : Set _)) <
        min ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) /
              ConvexBody.relativeOutradius K L)
            (ConvexBody.relativeInradius K L *
              (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) := by
  intro K L
  have hB := interior_unitBall_nonempty 2
  have hc : (0 : ℝ) < 2 := by norm_num
  obtain ⟨hpos, hr, hR⟩ := inDilationPosition_smul_unitBall_fin_two hc
  have hvL : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) :=
    volumeReal_pos_of_nonempty_interior_fin_two hB
  have hLK : (L : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (K : Set _) := by
    intro y hy
    have hmem : (2 : ℝ)⁻¹ • y ∈ (L : Set _) := smul_subset_self_of_zero_mem
      (inDilationPosition_iff.mp hpos).2.1 (by norm_num) (by norm_num) ⟨y, hy, rfl⟩
    rw [ConvexBody.coe_smul]
    exact ⟨(2 : ℝ)⁻¹ • y, hmem, by dsimp; rw [smul_smul]; norm_num⟩
  have hvK : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) =
      4 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) := by
    change (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (((2 : ℝ) • L : ConvexBody _) : Set _) = _
    rw [ConvexBody.coe_smul, volumeReal_smul_nonneg hc.le]; ring
  refine ⟨interior_smul_nonempty hB hc, hB, hpos, hr, hR, ?_⟩
  rw [Set.inter_eq_right.mpr hLK, hr, hR, hvK]
  exact lt_min (by linarith) (by linarith)

end Papers.arxiv_2609_08495
