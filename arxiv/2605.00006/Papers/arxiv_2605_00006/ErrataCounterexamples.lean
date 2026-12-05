module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Discrete
   Quantization on Spherical Geometries: Explicit Models, Computations, and Didactic
   Exposition", arXiv:2605.00006, https://arxiv.org/abs/2605.00006. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00006.Defs
public import Mathlib.Analysis.Convex.Function

import Papers.arxiv_2605_00006.BlockEngine
import Papers.arxiv_2605_00006.SigmaProperties
import Papers.arxiv_2605_00006.SmallCircleOptimality
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Counterexamples for Source Discrepancies in `arXiv:2605.00006`

This module formalizes genuine-carrier counterexamples on `UnitSphere2` witnessing the mathematical
discrepancies in `Revisioin2.tex` (`arXiv:2605.00006`). Every result
is proved under standard Lean axioms without unfolding imported definitions.

## Main declarations

- `erratum_divisible_formula_false`, `erratum_nondivisible_formula_false`,
  `erratum_remark43_single_point_not_all_optimal`: equatorial Model I block-factor omission and
  non-constancy of single-point distortion.
- `erratum_sigma_not_convex`, `erratum_sigma_sq_not_convex_on_Ioo_pi`,
  `erratum_sigma_sq_not_convex_on_Icc_pi`: failure of convexity of `σ(φ₀, ·)` and `σ(φ₀, ·)²` on
  `(0, π)` and `[0, π]` for all `φ₀ ∈ (0, π / 2)`.
- `erratum_modelI_unconstrained_strict_lt`, `erratum_modelIII_unconstrained_strict_lt`,
  `erratum_modelII_unconstrained_lt_formula`, `erratum_modelII_unconstrained_strict_lt`: strict
  gap between unconstrained `S²` quantization error and latitude-constrained error in Models I--III.
- `erratum_modelII_odd_M_not_antipodal`, `erratum_modelII_odd_n_not_redundant`,
  `erratum_modelII_antipodal_closure_exceeds_budget`,
  `erratum_modelII_small_lat_nocross_and_formula_false`: Model II antipodal-support parity,
  non-redundancy of odd codebook budgets, cardinality growth under antipodal closure, and failure
  of no-cross-circle Voronoi optimality and the divisible formula at small latitude.
- `erratum_boundsBlock_unbounded_span`, `erratum_eq572_reversed_inequality`,
  `erratum_eq578_fixed_n_asymptotic_false`: missing span bound, omitted `4 / π²` factor, and false
  fixed-`n` `M → ∞` asymptotic limit for small-circle block distortion.

## Source correspondence

- Erratum 1: `\label{thm:divisible}` (`eq:Vn2-div`, `Revisioin2.tex:725-727`),
  `\label{prop:nondivisible}` (`eq:Vn2-nondiv`, `Revisioin2.tex:812-816`), Example `C.1`
  (`Revisioin2.tex:835-847, 2444-2464`), and `\label{R:4.3}` (`Revisioin2.tex:766-768`).
- Erratum 2: Appendix A.1(iii) (`Revisioin2.tex:2217`), Section 7.2 (`Revisioin2.tex:1776`), and
  global convexity assertions for `σ²` (`Revisioin2.tex:1119, 1564, 1951`).
- Erratum 3: unconstrained `S²` codebook definitions vs. circle-constrained codepoints in Models I,
  II, and III (`Revisioin2.tex:227-244, 720-730, 1108-1115, 1545-1558`).
- Erratum 4: Model II antipodal symmetry, odd `n`, and
  `\label{thm:II-divisible}` (`Revisioin2.tex:896-1122`).
- Erratum 5: `\label{lem:BoundsBlock}` (`Revisioin2.tex:1149-1159`), `\label{eq:5.7.2}`
  (`Revisioin2.tex:1270`), and `\label{eq:5.7.8-fixed}` (`Revisioin2.tex:1365-1368`).
-/

namespace Papers.arxiv_2605_00006

open scoped Topology

noncomputable section

public section

/-! ### Shared private helpers -/

private lemma sphereSetDist_singleton (q x : UnitSphere2) :
    Metric.sphereSetDist {q} x = Metric.sphericalDist x q := by
  simp only [Metric.sphereSetDist_def, Finset.singleton_nonempty, ↓reduceDIte,
    Finset.inf'_singleton]

private lemma sphericalDist_northPole (φ θ : ℝ) :
    Metric.sphericalDist (spherePoint φ θ) (spherePoint (Real.pi / 2) 0) =
      Real.arccos (Real.sin φ) := by
  rw [sphericalDist_spherePoint, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring_nf

private lemma sphericalDist_southPole (φ θ : ℝ) :
    Metric.sphericalDist (spherePoint (-φ) θ) (spherePoint (-(Real.pi / 2)) 0) =
      Real.arccos (Real.sin φ) := by
  rw [sphericalDist_spherePoint, Real.sin_neg, Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg,
    Real.cos_neg, Real.cos_pi_div_two]
  ring_nf

private lemma arccos_sin_eq_pi_div_two_sub {φ : ℝ} (h0 : 0 ≤ φ) (hπ : φ ≤ Real.pi / 2) :
    Real.arccos (Real.sin φ) = Real.pi / 2 - φ := by
  rw [← Real.cos_pi_div_two_sub, Real.arccos_cos (by linarith) (by linarith)]

private lemma smallCircleBlockDist_two (φ₀ : ℝ) :
    smallCircleBlockDist φ₀ Real.pi 2 = 2 * sigma φ₀ (Real.pi / 2) ^ 2 := by
  rw [smallCircleBlockDist_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [show ((0 : ℝ) - ((2 : ℝ) - 1) / 2) * Real.pi = -(Real.pi / 2) by ring,
    show ((1 : ℝ) - ((2 : ℝ) - 1) / 2) * Real.pi = Real.pi / 2 by ring, sigma_neg_right]
  ring

private lemma pi_div_two_sub_lt_sigma_half {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    Real.pi / 2 - φ₀ < sigma φ₀ (Real.pi / 2) := by
  rw [← arccos_sin_eq_pi_div_two_sub h0.le hπ.le, sigma_def, Real.cos_pi_div_two, mul_zero,
    add_zero]
  have hs_pos : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc_pos : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hs_lt1 : Real.sin φ₀ < 1 := by
    have h1 := Real.sin_sq_add_cos_sq φ₀
    nlinarith [sq_pos_of_pos hc_pos]
  exact Real.arccos_lt_arccos (by nlinarith) (by nlinarith) hs_lt1.le

private lemma balanced_smallCircleBlockDist_le_constrainedQuantError
    {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2) {N n : ℕ} (hN : 0 < N) (hn : 1 ≤ n) :
    (1 / (N : ℝ)) *
        (((n - N % n : ℕ) : ℝ) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (N / n) +
          ((N % n : ℕ) : ℝ) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (N / n + 1)) ≤
      constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n := by
  classical
  refine le_constrainedQuantError ⟨spherePoint φ₀ 0, spherePoint_mem_smallCircle φ₀ 0⟩ hn ?_
  intro Q hQ hcard hsub
  obtain ⟨m, start, len, θ, hm1, hmQ, hlen_pos, hlen_sum, _, _, _, hdist⟩ :=
    exists_cyclicBlock_partition_discreteDistortion h0 hπ hN hQ hsub
  rw [hdist]
  have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hN0
  have hmid : ∑ i : Fin m, smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (len i) ≤
      ∑ i : Fin m, ∑ j : Fin (len i),
        sigma φ₀ (2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hleN : len i ≤ N := by
      rw [← hlen_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hstep := smallCircle_midpoint_le h0 hπ (hlen_pos i) hleN
      (2 * Real.pi * (start i : ℝ) / (N : ℝ)) (θ i)
    refine hstep.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 2; push_cast; ring
  have hmn : m ≤ n := le_trans hmQ hcard
  let b : Fin n → ℕ := fun i ↦ if h : (i : ℕ) < m then len ⟨i, h⟩ else 0
  have hsum_fn : ∀ f : ℕ → ℝ, f 0 = 0 →
      ∑ i : Fin n, f (b i) = ∑ i : Fin m, f (len i) := fun f hf0 ↦ by
    set s := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)
    have hsub_s : ∑ i : Fin n, f (b i) = ∑ i ∈ s, f (b i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [b, hi, hf0]
    rw [hsub_s]
    symm
    exact Finset.sum_nbij (fun i : Fin m ↦ ⟨i, by omega⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.is_lt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun i _ ↦ by simp [b, i.is_lt])
  have hb_sum : ∑ i : Fin n, b i = N := by
    have hR := hsum_fn (fun x : ℕ ↦ (x : ℝ)) Nat.cast_zero
    simp only [← Nat.cast_sum] at hR
    have : ∑ i : Fin n, b i = ∑ i : Fin m, len i := by exact_mod_cast hR
    exact this.trans hlen_sum
  have hconv : IsStrictlyDiscreteConvexOn (smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ))) N := by
    rw [isStrictlyDiscreteConvexOn_iff]
    intro s hs1 hsN
    exact smallCircleBlockDist_strict_discrete_convex h0 hπ hs1 hsN
  have hsm := smoothing_min_sum hn hconv b hb_sum
  rw [hsum_fn (smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ))) (smallCircleBlockDist_zero _ _)]
    at hsm
  exact le_trans hsm hmid

private lemma equatorSample_eq_smallCircleSample (N : ℕ) :
    equatorSample N = smallCircleSample 0 N := by
  funext k
  rw [equatorSample_def, smallCircleSample_def]

private lemma mem_equator_spherePoint (θ : ℝ) : spherePoint 0 θ ∈ equator := by
  rw [equator_def]
  exact spherePoint_mem_smallCircle 0 θ

private lemma mem_twoSmallCircles_pos (φ₀ θ : ℝ) : spherePoint φ₀ θ ∈ twoSmallCircles φ₀ := by
  rw [twoSmallCircles_def]
  exact Or.inl (spherePoint_mem_smallCircle φ₀ θ)

private lemma mem_twoSmallCircles_neg (φ₀ θ : ℝ) : spherePoint (-φ₀) θ ∈ twoSmallCircles φ₀ := by
  rw [twoSmallCircles_def]
  exact Or.inr (spherePoint_mem_smallCircle (-φ₀) θ)

private lemma twoCircleSample_M2_vals (φ₀ : ℝ) :
    twoCircleSample φ₀ 2 (0 : Fin (2 * 2)) = spherePoint φ₀ 0 ∧
      twoCircleSample φ₀ 2 (1 : Fin (2 * 2)) = spherePoint φ₀ Real.pi ∧
      twoCircleSample φ₀ 2 (2 : Fin (2 * 2)) = spherePoint (-φ₀) 0 ∧
      twoCircleSample φ₀ 2 (3 : Fin (2 * 2)) = spherePoint (-φ₀) Real.pi := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [twoCircleSample_def]
  · simp only [twoCircleSample_def, Fin.val_one, show (1 : ℕ) < 2 by omega, ↓reduceIte,
      Nat.cast_one, Nat.cast_ofNat]
    congr 1; ring
  · simp only [twoCircleSample_def, Fin.val_two, show ¬ (2 : ℕ) < 2 by omega, ↓reduceIte,
      Nat.sub_self, Nat.cast_zero, mul_zero, zero_div]
  · simp only [twoCircleSample_def, show ((3 : Fin (2 * 2)) : ℕ) = 3 by rfl,
      show ¬ (3 : ℕ) < 2 by omega, ↓reduceIte, show 3 - 2 = 1 by omega, Nat.cast_one,
      Nat.cast_ofNat]
    congr 1; ring

private lemma smallCircle_disjoint_neg {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    Disjoint (smallCircle φ₀) (smallCircle (-φ₀)) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [smallCircle_def] at hp₁ hp₂
  rcases hp₁ with ⟨θ₁, rfl⟩
  rcases hp₂ with ⟨θ₂, hEq⟩
  have hz := congr_arg (fun q : UnitSphere2 ↦ (q : EuclideanSpace ℝ (Fin 3)) 2) hEq
  simp only [coe_spherePoint, sphereVec_two, Real.sin_neg] at hz
  have hsin : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  linarith

private lemma sphericalDist_same_lat_le_two_pi_sub {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2)
    (θ₁ θ₂ : ℝ) :
    Metric.sphericalDist (spherePoint φ₀ θ₁) (spherePoint φ₀ θ₂) ≤ Real.pi - 2 * φ₀ := by
  rw [sphericalDist_spherePoint_same_lat, sigma_eq_sigma_circleDist, ← sigma_pi_right h0 hπ]
  rcases eq_or_lt_of_le hπ with rfl | hπ'
  · rw [sigma_eq_two_arcsin h0 hπ, sigma_eq_two_arcsin h0 hπ, Real.cos_pi_div_two]
    simp
  · exact (sigma_strictMonoOn h0 hπ').monotoneOn
      ⟨circleDist_nonneg _ _, circleDist_le_pi _ _⟩ ⟨Real.pi_pos.le, le_rfl⟩
      (circleDist_le_pi _ _)

private lemma same_circle_pair_dist_ge {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {q : UnitSphere2} (hq : q ∈ twoSmallCircles φ₀) :
    2 * sigma φ₀ (Real.pi / 2) ^ 2 ≤
      Metric.sphericalDist (spherePoint φ₀ 0) q ^ 2 +
        Metric.sphericalDist (spherePoint φ₀ Real.pi) q ^ 2 := by
  rw [twoSmallCircles_def, Set.mem_union, smallCircle_def, smallCircle_def] at hq
  have hbase : ∀ θ : ℝ, 2 * sigma φ₀ (Real.pi / 2) ^ 2 ≤
      sigma φ₀ (0 - θ) ^ 2 + sigma φ₀ (Real.pi - θ) ^ 2 := fun θ ↦ by
    have hmid := smallCircle_midpoint_le h0 hπ (N := 2) (s := 2) (by omega) le_rfl 0 θ
    rw [show 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi by push_cast; ring,
      smallCircleBlockDist_two, Fin.sum_univ_two] at hmid
    simpa only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
      zero_add] using hmid
  rcases hq with ⟨θ, rfl⟩ | ⟨θ, rfl⟩
  · rw [sphericalDist_spherePoint_same_lat, sphericalDist_spherePoint_same_lat]
    exact hbase θ
  · have hstep : ∀ α : ℝ, sigma φ₀ (α - θ) ≤
        Metric.sphericalDist (spherePoint φ₀ α) (spherePoint (-φ₀) θ) := fun α ↦ by
      rw [sigma_def, sphericalDist_spherePoint_opp_lat]
      exact Real.arccos_le_arccos (by nlinarith [sq_nonneg (Real.sin φ₀)])
    have h1 := pow_le_pow_left₀ (sigma_nonneg _ _) (hstep 0) 2
    have h2 := pow_le_pow_left₀ (sigma_nonneg _ _) (hstep Real.pi) 2
    linarith [hbase θ]

private lemma neg_circle_pair_dist_ge {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {q : UnitSphere2} (hq : q ∈ twoSmallCircles φ₀) :
    2 * sigma φ₀ (Real.pi / 2) ^ 2 ≤
      Metric.sphericalDist (spherePoint (-φ₀) 0) q ^ 2 +
        Metric.sphericalDist (spherePoint (-φ₀) Real.pi) q ^ 2 := by
  have hneg_mem : -q ∈ twoSmallCircles φ₀ := by
    rw [twoSmallCircles_def, Set.mem_union, smallCircle_def, smallCircle_def] at hq ⊢
    rcases hq with ⟨θ, rfl⟩ | ⟨θ, rfl⟩
    · exact Or.inr ⟨θ + Real.pi, (neg_spherePoint φ₀ θ).symm⟩
    · exact Or.inl ⟨θ + Real.pi, by simpa using (neg_spherePoint (-φ₀) θ).symm⟩
  have hneg_dist : ∀ x y : UnitSphere2,
      Metric.sphericalDist (-x) (-y) = Metric.sphericalDist x y := fun x y ↦ by
    rw [Metric.sphericalDist_neg_left, Metric.sphericalDist_neg_right]; ring
  have h1 : Metric.sphericalDist (spherePoint (-φ₀) 0) q =
      Metric.sphericalDist (spherePoint φ₀ Real.pi) (-q) := by
    rw [← hneg_dist (spherePoint φ₀ Real.pi) (-q), neg_neg, neg_spherePoint,
      show Real.pi + Real.pi = 0 + 2 * Real.pi by ring, spherePoint_add_two_pi]
  have h2 : Metric.sphericalDist (spherePoint (-φ₀) Real.pi) q =
      Metric.sphericalDist (spherePoint φ₀ 0) (-q) := by
    rw [← hneg_dist (spherePoint φ₀ 0) (-q), neg_neg, neg_spherePoint, zero_add]
  rw [h1, h2, add_comm]
  exact same_circle_pair_dist_ge h0 hπ hneg_mem

private lemma modelII_M2_n2_lower_bound {φ₀ : ℝ} (h4 : Real.pi / 4 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    sigma φ₀ (Real.pi / 2) ^ 2 ≤
      constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ 2) 2 := by
  classical
  have h0 : 0 < φ₀ := by linarith [Real.pi_pos]
  have hsep : Real.pi - 2 * φ₀ < 2 * φ₀ := by linarith
  have hsig_lt_two_sq : sigma φ₀ (Real.pi / 2) ^ 2 < 2 * φ₀ ^ 2 := by
    have hcomp := sigma_sq_add_pi_sub_le h0.le hπ.le (t := Real.pi / 2) (by positivity)
      (by linarith [Real.pi_pos])
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
    nlinarith
  refine le_constrainedQuantError ⟨spherePoint φ₀ 0, mem_twoSmallCircles_pos φ₀ 0⟩ (by omega) ?_
  intro Q hQ hcard hsub
  obtain ⟨hx0, hx1, hx2, hx3⟩ := twoCircleSample_M2_vals φ₀
  have hsum4 : discreteDistortion (twoCircleSample φ₀ 2) Q =
      (1 / 4 : ℝ) *
        (Metric.sphereSetDist Q (spherePoint φ₀ 0) ^ 2 +
          Metric.sphereSetDist Q (spherePoint φ₀ Real.pi) ^ 2 +
          Metric.sphereSetDist Q (spherePoint (-φ₀) 0) ^ 2 +
          Metric.sphereSetDist Q (spherePoint (-φ₀) Real.pi) ^ 2) := by
    rw [discreteDistortion_def, Fin.sum_univ_four, hx0, hx1, hx2, hx3]
    push_cast; ring
  rw [hsum4]
  set Qp : Finset UnitSphere2 := Q.filter (fun q ↦ q ∈ smallCircle φ₀)
  set Qm : Finset UnitSphere2 := Q.filter (fun q ↦ q ∈ smallCircle (-φ₀))
  have hdisj : Disjoint Qp Qm := Finset.disjoint_left.mpr fun q hp hm ↦
    Set.disjoint_left.mp (smallCircle_disjoint_neg h0 hπ)
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hm).2
  have hunion : Qp ∪ Qm = Q := by
    ext q; simp only [Qp, Qm, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    · intro hq
      rcases (twoSmallCircles_def φ₀ ▸ hsub hq) with h1 | h2
      · exact Or.inl ⟨hq, h1⟩
      · exact Or.inr ⟨hq, h2⟩
  have hcard_sum : Qp.card + Qm.card = Q.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_cases hQp : Qp.Nonempty
  · by_cases hQm : Qm.Nonempty
    · have hQp1 : Qp.card = 1 := by
        have := hQp.card_pos; have := hQm.card_pos; omega
      have hQm1 : Qm.card = 1 := by
        have := hQp.card_pos; have := hQm.card_pos; omega
      obtain ⟨qp, hqp_eq⟩ := Finset.card_eq_one.mp hQp1
      obtain ⟨qm, hqm_eq⟩ := Finset.card_eq_one.mp hQm1
      have hqp_mem : qp ∈ Qp := hqp_eq ▸ Finset.mem_singleton_self qp
      have hqm_mem : qm ∈ Qm := hqm_eq ▸ Finset.mem_singleton_self qm
      have hqp_sc : qp ∈ smallCircle φ₀ := (Finset.mem_filter.mp hqp_mem).2
      have hqm_sc : qm ∈ smallCircle (-φ₀) := (Finset.mem_filter.mp hqm_mem).2
      have hqp_Q : qp ∈ Q := (Finset.mem_filter.mp hqp_mem).1
      have hqm_Q : qm ∈ Q := (Finset.mem_filter.mp hqm_mem).1
      have hnearest_pos : ∀ α : ℝ,
          Metric.sphereSetDist Q (spherePoint φ₀ α) =
            Metric.sphericalDist (spherePoint φ₀ α) qp := fun α ↦ by
        obtain ⟨q, hqQ, hqEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ (spherePoint φ₀ α)
        have hle := Metric.sphereSetDist_le hqp_Q (spherePoint φ₀ α)
        rcases (twoSmallCircles_def φ₀ ▸ hsub hqQ) with h1 | h2
        · have hq_in : q ∈ Qp := Finset.mem_filter.mpr ⟨hqQ, h1⟩
          rw [hqp_eq, Finset.mem_singleton] at hq_in
          rw [← hqEq, hq_in]
        · rcases smallCircle_def (-φ₀) ▸ h2 with ⟨θ, rfl⟩
          rcases smallCircle_def φ₀ ▸ hqp_sc with ⟨θp, hθp⟩
          have hlo := two_mul_le_sphericalDist_opp_lat h0.le hπ.le α θ
          have hhi : Metric.sphericalDist (spherePoint φ₀ α) qp ≤ Real.pi - 2 * φ₀ := by
            rw [← hθp]; exact sphericalDist_same_lat_le_two_pi_sub h0.le hπ.le α θp
          linarith
      have hnearest_neg : ∀ α : ℝ,
          Metric.sphereSetDist Q (spherePoint (-φ₀) α) =
            Metric.sphericalDist (spherePoint (-φ₀) α) qm := fun α ↦ by
        obtain ⟨q, hqQ, hqEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ (spherePoint (-φ₀) α)
        have hle := Metric.sphereSetDist_le hqm_Q (spherePoint (-φ₀) α)
        rcases (twoSmallCircles_def φ₀ ▸ hsub hqQ) with h1 | h2
        · rcases smallCircle_def φ₀ ▸ h1 with ⟨θ, rfl⟩
          rcases smallCircle_def (-φ₀) ▸ hqm_sc with ⟨θm, hθm⟩
          have hlo : 2 * φ₀ ≤ Metric.sphericalDist (spherePoint (-φ₀) α) (spherePoint φ₀ θ) := by
            rw [Metric.sphericalDist_comm]
            exact two_mul_le_sphericalDist_opp_lat h0.le hπ.le θ α
          have hhi : Metric.sphericalDist (spherePoint (-φ₀) α) qm ≤ Real.pi - 2 * φ₀ := by
            rw [← hθm, sphericalDist_spherePoint_same_lat, sigma_neg_left,
              ← sphericalDist_spherePoint_same_lat]
            exact sphericalDist_same_lat_le_two_pi_sub h0.le hπ.le α θm
          linarith
        · have hq_in : q ∈ Qm := Finset.mem_filter.mpr ⟨hqQ, h2⟩
          rw [hqm_eq, Finset.mem_singleton] at hq_in
          rw [← hqEq, hq_in]
      rw [hnearest_pos 0, hnearest_pos Real.pi, hnearest_neg 0, hnearest_neg Real.pi]
      have hp_ge := same_circle_pair_dist_ge h0.le hπ (hsub hqp_Q)
      have hm_ge := neg_circle_pair_dist_ge h0.le hπ (hsub hqm_Q)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hQm
      have hsub_pos : ∀ q ∈ Q, q ∈ smallCircle φ₀ := fun q hq ↦ by
        have hq' : q ∈ Qp := by rw [← hunion, hQm, Finset.union_empty] at hq; exact hq
        exact (Finset.mem_filter.mp hq').2
      have hopp : ∀ α : ℝ, 2 * φ₀ ≤ Metric.sphereSetDist Q (spherePoint (-φ₀) α) := fun α ↦ by
        obtain ⟨q, hqQ, hqEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ (spherePoint (-φ₀) α)
        rcases smallCircle_def φ₀ ▸ hsub_pos q hqQ with ⟨θ, rfl⟩
        rw [← hqEq, Metric.sphericalDist_comm]
        exact two_mul_le_sphericalDist_opp_lat h0.le hπ.le θ α
      have h2 := pow_le_pow_left₀ (by linarith) (hopp 0) 2
      have h3 := pow_le_pow_left₀ (by linarith) (hopp Real.pi) 2
      have h0nn := sq_nonneg (Metric.sphereSetDist Q (spherePoint φ₀ 0))
      have h1nn := sq_nonneg (Metric.sphereSetDist Q (spherePoint φ₀ Real.pi))
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hQp
    have hsub_neg : ∀ q ∈ Q, q ∈ smallCircle (-φ₀) := fun q hq ↦ by
      have hq' : q ∈ Qm := by rw [← hunion, hQp, Finset.empty_union] at hq; exact hq
      exact (Finset.mem_filter.mp hq').2
    have hopp : ∀ α : ℝ, 2 * φ₀ ≤ Metric.sphereSetDist Q (spherePoint φ₀ α) := fun α ↦ by
      obtain ⟨q, hqQ, hqEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ (spherePoint φ₀ α)
      rcases smallCircle_def (-φ₀) ▸ hsub_neg q hqQ with ⟨θ, rfl⟩
      rw [← hqEq]
      exact two_mul_le_sphericalDist_opp_lat h0.le hπ.le α θ
    have h0' := pow_le_pow_left₀ (by linarith) (hopp 0) 2
    have h1' := pow_le_pow_left₀ (by linarith) (hopp Real.pi) 2
    have h2nn := sq_nonneg (Metric.sphereSetDist Q (spherePoint (-φ₀) 0))
    have h3nn := sq_nonneg (Metric.sphereSetDist Q (spherePoint (-φ₀) Real.pi))
    linarith

/-! ### 1. Equatorial block-factor and single-point optimality counterexamples -/

/-- For `N = 4` and `n = 2` on the equator, the optimal constrained quantization error is
`π² / 16`, strictly smaller than `(π² / (3 * 4)) * ((4 / 2)² - 1) = π² / 4`. -/
theorem erratum_divisible_formula_false :
    constrainedQuantError equator (equatorSample 4) 2 = Real.pi ^ 2 / 16 ∧
      constrainedQuantError equator (equatorSample 4) 2 <
        (Real.pi ^ 2 / (3 * (4 : ℝ))) * (((4 : ℝ) / (2 : ℝ)) ^ 2 - 1) := by
  have hS2 : smallCircleBlockDist 0 (2 * Real.pi / ((4 : ℕ) : ℝ)) 2 = Real.pi ^ 2 / 8 := by
    rw [smallCircleBlockDist_zero_lat (by positivity)
      (by push_cast; linarith [Real.pi_pos]), blockTotalDistEquator_def]
    push_cast; ring
  have hlo : Real.pi ^ 2 / 16 ≤ constrainedQuantError equator (equatorSample 4) 2 := by
    have h := balanced_smallCircleBlockDist_le_constrainedQuantError (φ₀ := 0) le_rfl
      (by linarith [Real.pi_pos]) (N := 4) (n := 2) (by omega) (by omega)
    rw [show (4 : ℕ) % 2 = 0 by omega, show (4 : ℕ) / 2 = 2 by omega, hS2] at h
    rw [equator_def, equatorSample_eq_smallCircleSample]
    push_cast at h; linarith
  have hhi : constrainedQuantError equator (equatorSample 4) 2 ≤ Real.pi ^ 2 / 16 := by
    obtain ⟨Q, hQ, hcard, hsub, hdist⟩ := exists_codebook_le_sum_smallCircleBlockDist 0
      (N := 4) (m := 2) (n := 2) (by omega) (by omega) le_rfl (fun _ ↦ 2) (by decide)
    rw [equator_def, equatorSample_eq_smallCircleSample]
    refine (constrainedQuantError_le hQ hcard hsub).trans (hdist.trans_eq ?_)
    simp only [Fin.sum_univ_two, hS2]; push_cast; ring
  have heq : constrainedQuantError equator (equatorSample 4) 2 = Real.pi ^ 2 / 16 :=
    le_antisymm hhi hlo
  refine ⟨heq, ?_⟩
  rw [heq]
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- For `N = 12` and `n = 5` on the equator, the unnormalized block-cost expression using
`paperBlockDist` equals `25 π² / 5184`, strictly smaller than the true constrained quantization
error `11 π² / 864`. -/
theorem erratum_nondivisible_formula_false :
    (1 / (12 : ℝ)) *
        (3 * paperBlockDist (2 * Real.pi / 12) 2 + 2 * paperBlockDist (2 * Real.pi / 12) 3) =
        25 * Real.pi ^ 2 / 5184 ∧
      constrainedQuantError equator (equatorSample 12) 5 = 11 * Real.pi ^ 2 / 864 ∧
      (1 / (12 : ℝ)) *
          (3 * paperBlockDist (2 * Real.pi / 12) 2 + 2 * paperBlockDist (2 * Real.pi / 12) 3) <
        constrainedQuantError equator (equatorSample 12) 5 := by
  have hlit : (1 / (12 : ℝ)) *
      (3 * paperBlockDist (2 * Real.pi / 12) 2 + 2 * paperBlockDist (2 * Real.pi / 12) 3) =
      25 * Real.pi ^ 2 / 5184 := by
    rw [paperBlockDist_def, paperBlockDist_def]; push_cast; ring
  have hS2 : smallCircleBlockDist 0 (2 * Real.pi / ((12 : ℕ) : ℝ)) 2 = Real.pi ^ 2 / 72 := by
    rw [smallCircleBlockDist_zero_lat (by positivity)
      (by push_cast; linarith [Real.pi_pos]), blockTotalDistEquator_def]
    push_cast; ring
  have hS3 : smallCircleBlockDist 0 (2 * Real.pi / ((12 : ℕ) : ℝ)) 3 = Real.pi ^ 2 / 18 := by
    rw [smallCircleBlockDist_zero_lat (by positivity)
      (by push_cast; linarith [Real.pi_pos]), blockTotalDistEquator_def]
    push_cast; ring
  have hlo : 11 * Real.pi ^ 2 / 864 ≤ constrainedQuantError equator (equatorSample 12) 5 := by
    have h := balanced_smallCircleBlockDist_le_constrainedQuantError (φ₀ := 0) le_rfl
      (by linarith [Real.pi_pos]) (N := 12) (n := 5) (by omega) (by omega)
    rw [show (12 : ℕ) % 5 = 2 by omega, show (12 : ℕ) / 5 = 2 by omega,
      show 5 - 2 = 3 by omega, hS2, hS3] at h
    rw [equator_def, equatorSample_eq_smallCircleSample]
    push_cast at h; linarith
  have hhi : constrainedQuantError equator (equatorSample 12) 5 ≤ 11 * Real.pi ^ 2 / 864 := by
    let len : Fin 5 → ℕ := ![2, 2, 2, 3, 3]
    obtain ⟨Q, hQ, hcard, hsub, hdist⟩ := exists_codebook_le_sum_smallCircleBlockDist 0
      (N := 12) (m := 5) (n := 5) (by omega) (by omega) le_rfl len (by decide)
    rw [equator_def, equatorSample_eq_smallCircleSample]
    refine (constrainedQuantError_le hQ hcard hsub).trans (hdist.trans_eq ?_)
    rw [Fin.sum_univ_five]
    simp only [len, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hS2, hS3]
    push_cast; ring
  have heq : constrainedQuantError equator (equatorSample 12) 5 = 11 * Real.pi ^ 2 / 864 :=
    le_antisymm hhi hlo
  exact ⟨hlit, heq, by rw [hlit, heq]; nlinarith [sq_pos_of_pos Real.pi_pos]⟩

/-- For `N = 2` equally spaced points on the equator and `n = 1`, different equatorial points yield
strictly different total squared distortions (`π² / 4 < π² / 2`), so not every equatorial point is
optimal. -/
theorem erratum_remark43_single_point_not_all_optimal :
    spherePoint 0 (Real.pi / 2) ∈ equator ∧
      spherePoint 0 0 ∈ equator ∧
      discreteDistortion (equatorSample 2) {spherePoint 0 (Real.pi / 2)} = Real.pi ^ 2 / 4 ∧
      discreteDistortion (equatorSample 2) {spherePoint 0 0} = Real.pi ^ 2 / 2 ∧
      discreteDistortion (equatorSample 2) {spherePoint 0 (Real.pi / 2)} <
        discreteDistortion (equatorSample 2) {spherePoint 0 0} := by
  have hopt : discreteDistortion (equatorSample 2) {spherePoint 0 (Real.pi / 2)} =
      Real.pi ^ 2 / 4 := by
    rw [discreteDistortion_def, Fin.sum_univ_two]
    simp only [sphereSetDist_singleton, equatorSample_def, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sphericalDist_spherePoint_same_lat]
    rw [show 2 * Real.pi * 0 / 2 - Real.pi / 2 = -(Real.pi / 2) by ring,
      show 2 * Real.pi * 1 / 2 - Real.pi / 2 = Real.pi / 2 by ring,
      sigma_zero_left (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      sigma_zero_left (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      abs_neg, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
    ring
  have hbad : discreteDistortion (equatorSample 2) {spherePoint 0 0} = Real.pi ^ 2 / 2 := by
    rw [discreteDistortion_def, Fin.sum_univ_two]
    simp only [sphereSetDist_singleton, equatorSample_def, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sphericalDist_spherePoint_same_lat]
    rw [show 2 * Real.pi * 0 / 2 - 0 = 0 by ring,
      show 2 * Real.pi * 1 / 2 - 0 = Real.pi by ring,
      sigma_zero_right, sigma_zero_left (by linarith [Real.pi_pos]) le_rfl,
      abs_of_pos Real.pi_pos]
    ring
  refine ⟨mem_equator_spherePoint _, mem_equator_spherePoint _, hopt, hbad, ?_⟩
  rw [hopt, hbad]; nlinarith [sq_pos_of_pos Real.pi_pos]

/-! ### 2. Non-convexity of `σ(φ₀, ·)` and `σ(φ₀, ·)²` on `(0, π)` and `[0, π]` -/

/-- For every non-equatorial, non-polar latitude `φ₀ ∈ (0, π / 2)`, `Δθ ↦ σ(φ₀, Δθ)` is not
convex on `(0, π)` (it is strictly concave there). -/
theorem erratum_sigma_not_convex {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    ¬ ConvexOn ℝ (Set.Ioo 0 Real.pi) (sigma φ₀) := by
  intro hconv
  have hconc := strictConcaveOn_sigma h0 hπ
  have hx : Real.pi / 4 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hy : 3 * Real.pi / 4 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hne : Real.pi / 4 ≠ 3 * Real.pi / 4 := by linarith [Real.pi_pos]
  have hlt := hconc.2 (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hle := hconv.2 hx hy
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  linarith

private lemma hasDerivAt_sigma_sq_pi {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    HasDerivAt (fun t ↦ sigma φ₀ t ^ 2) 0 Real.pi := by
  let g : ℝ → ℝ := fun t ↦ Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2 * Real.cos t
  have hsig_eq : sigma φ₀ = Real.arccos ∘ g := funext fun t ↦ sigma_def φ₀ t
  have hs_pos : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc_pos : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hg_val : g Real.pi = Real.sin φ₀ ^ 2 - Real.cos φ₀ ^ 2 := by
    simp [g, Real.cos_pi]; ring
  have hg_gt : -1 < g Real.pi := by
    rw [hg_val]; nlinarith [Real.sin_sq_add_cos_sq φ₀, sq_pos_of_pos hs_pos]
  have hg_lt : g Real.pi < 1 := by
    rw [hg_val]; nlinarith [Real.sin_sq_add_cos_sq φ₀, sq_pos_of_pos hc_pos]
  have hg_deriv : HasDerivAt g 0 Real.pi := by
    have h1 := ((Real.hasDerivAt_cos Real.pi).const_mul (Real.cos φ₀ ^ 2)).const_add
      (Real.sin φ₀ ^ 2)
    simpa [g, Real.sin_pi] using h1
  have hσ_deriv : HasDerivAt (sigma φ₀) 0 Real.pi := by
    rw [hsig_eq]
    simpa using (Real.hasDerivAt_arccos hg_gt.ne' hg_lt.ne).comp Real.pi hg_deriv
  simpa using (HasDerivAt.fun_pow hσ_deriv 2)

/-- For every `φ₀ ∈ (0, π / 2)`, `t ↦ σ(φ₀, t)²` is not convex on `(0, π)`: its slope at `π`
vanishes while its secant slope between `π / 4` and `π / 2` is strictly positive. -/
theorem erratum_sigma_sq_not_convex_on_Ioo_pi {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    ¬ ConvexOn ℝ (Set.Ioo 0 Real.pi) (fun t ↦ sigma φ₀ t ^ 2) := by
  intro hconv
  set f : ℝ → ℝ := fun t ↦ sigma φ₀ t ^ 2
  set c : ℝ := (f (Real.pi / 2) - f (Real.pi / 4)) / (Real.pi / 2 - Real.pi / 4)
  have hσ_lt : sigma φ₀ (Real.pi / 4) < sigma φ₀ (Real.pi / 2) :=
    strictMonoOn_sigma_right h0.le hπ ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hc_pos : 0 < c := by
    have hsq_lt : f (Real.pi / 4) < f (Real.pi / 2) :=
      sq_lt_sq' (by linarith [sigma_nonneg φ₀ (Real.pi / 4), sigma_nonneg φ₀ (Real.pi / 2)]) hσ_lt
    exact div_pos (sub_pos.mpr hsq_lt) (by linarith [Real.pi_pos])
  have hsec_step : ∀ u v w : ℝ, u ∈ Set.Ioo 0 Real.pi → w ∈ Set.Ioo 0 Real.pi →
      u < v → v < w → (f v - f u) / (v - u) ≤ (f w - f v) / (w - v) := by
    intro u v w hu hw huv hvw
    have hwu : 0 < w - u := by linarith
    have hvu : 0 < v - u := by linarith
    have hwv : 0 < w - v := by linarith
    have hconv_pt := hconv.2 hu hw (div_nonneg hwv.le hwu.le) (div_nonneg hvu.le hwu.le)
      (by field_simp [hwu.ne']; ring)
    have hcomb : ((w - v) / (w - u)) • u + ((v - u) / (w - u)) • w = v := by
      simp only [smul_eq_mul]; field_simp [hwu.ne']; ring
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv_pt
    have hmul := mul_le_mul_of_nonneg_left hconv_pt hwu.le
    have hlin : (f v - f u) * (w - v) ≤ (f w - f v) * (v - u) := by
      have h1 : (w - u) * ((w - v) / (w - u) * f u + (v - u) / (w - u) * f w) =
          (w - v) * f u + (v - u) * f w := by
        field_simp [hwu.ne']
      linarith
    exact (div_le_div_iff₀ hvu hwv).mpr hlin
  have hslope_le : ∀ y ∈ Set.Ioo (Real.pi / 2) Real.pi, c ≤ slope f Real.pi y := by
    intro y hy
    have hsec : ∀ b ∈ Set.Ioo y Real.pi, c ≤ slope f y b := fun b hb ↦ by
      have ha_mem : Real.pi / 4 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hm_mem : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hy_mem : y ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
      have hb_mem : b ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hb.1, hy.1, Real.pi_pos], hb.2⟩
      have h1 := hsec_step (Real.pi / 4) (Real.pi / 2) y ha_mem hy_mem
        (by linarith [Real.pi_pos]) hy.1
      have h2 := hsec_step (Real.pi / 2) y b hm_mem hb_mem hy.1 hb.1
      simpa only [c, slope_def_field] using le_trans h1 h2
    have hf_cont : Continuous f := (continuous_sigma φ₀).pow 2
    have htend : Filter.Tendsto (fun b ↦ slope f y b) (𝓝[<] Real.pi) (𝓝 (slope f y Real.pi)) := by
      simp only [slope_def_field]
      exact ((hf_cont.continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hy.2.ne')).mono_left
        nhdsWithin_le_nhds
    have hge := ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hy.2) hsec)
    rwa [slope_comm] at hge
  have htend0 : Filter.Tendsto (slope f Real.pi) (𝓝[<] Real.pi) (𝓝 0) :=
    ((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sigma_sq_pi h0 hπ)).mono_left
      (nhdsLT_le_nhdsNE Real.pi))
  have hc_le : c ≤ 0 :=
    ge_of_tendsto htend0 (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith [Real.pi_pos]))
      hslope_le)
  linarith

/-- For every `φ₀ ∈ (0, π / 2)`, `t ↦ σ(φ₀, t)²` is not convex on `[0, π]`. -/
theorem erratum_sigma_sq_not_convex_on_Icc_pi {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    ¬ ConvexOn ℝ (Set.Icc 0 Real.pi) (fun t ↦ sigma φ₀ t ^ 2) :=
  fun hconv ↦ erratum_sigma_sq_not_convex_on_Ioo_pi h0 hπ
    (hconv.subset Set.Ioo_subset_Icc_self (convex_Ioo 0 Real.pi))

/-! ### 3. Unconstrained `S²` vs. circle-constrained quantization error -/

/-- For every `N ≥ 3` on the equator with `n = 1`, placing the single codepoint at the north pole
gives distortion `π² / 4`, strictly beating every equatorial codepoint (`≥ 8 π² / 27`). -/
theorem erratum_modelI_unconstrained_strict_lt {N : ℕ} (hN : 3 ≤ N) :
    quantError (equatorSample N) 1 < constrainedQuantError equator (equatorSample N) 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhi : quantError (equatorSample N) 1 ≤ Real.pi ^ 2 / 4 := by
    let pN : UnitSphere2 := spherePoint (Real.pi / 2) 0
    rw [quantError_def]
    refine (constrainedQuantError_le (Q := {pN}) (Finset.singleton_nonempty pN) le_rfl
      (Set.subset_univ _)).trans_eq ?_
    rw [discreteDistortion_def]
    have hterm : ∀ k : Fin N, Metric.sphereSetDist {pN} (equatorSample N k) ^ 2 =
        Real.pi ^ 2 / 4 := fun k ↦ by
      rw [sphereSetDist_singleton, equatorSample_def, sphericalDist_northPole, Real.sin_zero,
        Real.arccos_zero]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hlo : 8 * Real.pi ^ 2 / 27 ≤ constrainedQuantError equator (equatorSample N) 1 := by
    have h := balanced_smallCircleBlockDist_le_constrainedQuantError (φ₀ := 0) le_rfl
      (by linarith [Real.pi_pos]) (N := N) (n := 1) (by omega) le_rfl
    rw [Nat.mod_one, Nat.div_one, Nat.sub_zero, Nat.cast_zero, Nat.cast_one, one_mul, zero_mul,
      add_zero] at h
    have hspan : ((N : ℝ) - 1) * (2 * Real.pi / (N : ℝ)) ≤ 2 * Real.pi := by
      have h1 : (N : ℝ) - 1 ≤ (N : ℝ) := by linarith
      calc ((N : ℝ) - 1) * (2 * Real.pi / (N : ℝ))
          ≤ (N : ℝ) * (2 * Real.pi / (N : ℝ)) := by gcongr
        _ = 2 * Real.pi := mul_div_cancel₀ _ hN_pos.ne'
    rw [smallCircleBlockDist_zero_lat_avg (by positivity) (by omega) hspan] at h
    rw [equator_def, equatorSample_eq_smallCircleSample]
    refine le_trans ?_ h
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN2 : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hcalc : (2 * Real.pi / (N : ℝ)) ^ 2 / 12 * ((N : ℝ) ^ 2 - 1) - 8 * Real.pi ^ 2 / 27 =
        Real.pi ^ 2 * ((N : ℝ) ^ 2 - 9) / (27 * (N : ℝ) ^ 2) := by
      field_simp [hN_pos.ne']; ring
    have hnn : 0 ≤ Real.pi ^ 2 * ((N : ℝ) ^ 2 - 9) / (27 * (N : ℝ) ^ 2) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
    linarith
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- For every latitude `φ₀ ∈ (0, π / 2)` with `N = 2` and `n = 1`, placing the single codepoint at
the north pole yields strictly smaller distortion than constraining to `smallCircle φ₀`. -/
theorem erratum_modelIII_unconstrained_strict_lt {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    quantError (smallCircleSample φ₀ 2) 1 <
      constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ 2) 1 := by
  have hhi : quantError (smallCircleSample φ₀ 2) 1 ≤ (Real.pi / 2 - φ₀) ^ 2 := by
    let pN : UnitSphere2 := spherePoint (Real.pi / 2) 0
    rw [quantError_def]
    refine (constrainedQuantError_le (Q := {pN}) (Finset.singleton_nonempty pN) le_rfl
      (Set.subset_univ _)).trans_eq ?_
    rw [discreteDistortion_def]
    have hterm : ∀ k : Fin 2, Metric.sphereSetDist {pN} (smallCircleSample φ₀ 2 k) ^ 2 =
        (Real.pi / 2 - φ₀) ^ 2 := fun k ↦ by
      rw [sphereSetDist_singleton, smallCircleSample_def, sphericalDist_northPole,
        arccos_sin_eq_pi_div_two_sub h0.le hπ.le]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hlo : sigma φ₀ (Real.pi / 2) ^ 2 ≤
      constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ 2) 1 := by
    have h := balanced_smallCircleBlockDist_le_constrainedQuantError h0.le hπ (N := 2) (n := 1)
      (by omega) le_rfl
    rw [Nat.mod_one, Nat.div_one, Nat.sub_zero, Nat.cast_zero, Nat.cast_one, one_mul, zero_mul,
      add_zero, show 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi by push_cast; ring,
      smallCircleBlockDist_two] at h
    push_cast at h; linarith
  have hlt := pi_div_two_sub_lt_sigma_half h0 hπ
  have hsq_lt : (Real.pi / 2 - φ₀) ^ 2 < sigma φ₀ (Real.pi / 2) ^ 2 :=
    sq_lt_sq' (by linarith [sigma_nonneg φ₀ (Real.pi / 2)]) hlt
  linarith

private lemma modelII_unconstrained_poles_le {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    quantError (twoCircleSample φ₀ 2) 2 ≤ (Real.pi / 2 - φ₀) ^ 2 := by
  classical
  let pN : UnitSphere2 := spherePoint (Real.pi / 2) 0
  let pS : UnitSphere2 := spherePoint (-(Real.pi / 2)) 0
  let Q : Finset UnitSphere2 := {pN, pS}
  have hQ : Q.Nonempty := ⟨pN, Finset.mem_insert_self pN {pS}⟩
  have hcard : Q.card ≤ 2 := Finset.card_le_two
  rw [quantError_def]
  refine (constrainedQuantError_le hQ hcard (Set.subset_univ _)).trans ?_
  rw [discreteDistortion_def]
  have hterm : ∀ k : Fin (2 * 2), Metric.sphereSetDist Q (twoCircleSample φ₀ 2 k) ^ 2 ≤
      (Real.pi / 2 - φ₀) ^ 2 := fun k ↦ by
    have hnn := Metric.sphereSetDist_nonneg Q (twoCircleSample φ₀ 2 k)
    have hdist : Metric.sphereSetDist Q (twoCircleSample φ₀ 2 k) ≤ Real.pi / 2 - φ₀ := by
      rw [twoCircleSample_def]
      split_ifs
      · refine (Metric.sphereSetDist_le (Finset.mem_insert_self pN {pS}) _).trans_eq ?_
        rw [sphericalDist_northPole, arccos_sin_eq_pi_div_two_sub h0.le hπ.le]
      · refine (Metric.sphereSetDist_le (Finset.mem_insert_of_mem (Finset.mem_singleton_self pS))
          _).trans_eq ?_
        rw [sphericalDist_southPole, arccos_sin_eq_pi_div_two_sub h0.le hπ.le]
    exact pow_le_pow_left₀ hnn hdist 2
  calc (1 / ((2 * 2 : ℕ) : ℝ)) * ∑ k : Fin (2 * 2),
          Metric.sphereSetDist Q (twoCircleSample φ₀ 2 k) ^ 2
      ≤ (1 / ((2 * 2 : ℕ) : ℝ)) * ∑ _k : Fin (2 * 2), (Real.pi / 2 - φ₀) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (by positivity)
    _ = (Real.pi / 2 - φ₀) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- For every `φ₀ ∈ (0, π / 2)` with `M = 2` and `n = 2`, placing codepoints at the north and south
poles yields strictly smaller distortion than `(1 / 2) S(2, φ₀)`. -/
theorem erratum_modelII_unconstrained_lt_formula {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    quantError (twoCircleSample φ₀ 2) 2 < (1 / 2 : ℝ) * smallCircleBlockDist φ₀ Real.pi 2 := by
  have hhi := modelII_unconstrained_poles_le h0 hπ
  have hlt := pi_div_two_sub_lt_sigma_half h0 hπ
  have hsq_lt : (Real.pi / 2 - φ₀) ^ 2 < sigma φ₀ (Real.pi / 2) ^ 2 :=
    sq_lt_sq' (by linarith [sigma_nonneg φ₀ (Real.pi / 2)]) hlt
  rw [smallCircleBlockDist_two]
  linarith

/-- For every `φ₀ ∈ (π / 4, π / 2)` with `M = 2` and `n = 2`, the unconstrained two-point
quantization error on `S²` is strictly less than the error constrained to `twoSmallCircles φ₀`. -/
theorem erratum_modelII_unconstrained_strict_lt {φ₀ : ℝ} (h4 : Real.pi / 4 < φ₀)
    (hπ : φ₀ < Real.pi / 2) :
    quantError (twoCircleSample φ₀ 2) 2 <
      constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ 2) 2 := by
  have h0 : 0 < φ₀ := by linarith [Real.pi_pos]
  have hhi := modelII_unconstrained_poles_le h0 hπ
  have hlo := modelII_M2_n2_lower_bound h4 hπ
  have hlt := pi_div_two_sub_lt_sigma_half h0 hπ
  have hsq_lt : (Real.pi / 2 - φ₀) ^ 2 < sigma φ₀ (Real.pi / 2) ^ 2 :=
    sq_lt_sq' (by linarith [sigma_nonneg φ₀ (Real.pi / 2)]) hlt
  linarith

/-! ### 4. Two-circle parity, odd budget, and small-latitude cross-circle counterexamples -/

/-- When `M` is odd and `φ₀ ∈ (0, π / 2)`, the two-circle uniform sample `twoCircleSample φ₀ M` is
not antipodally symmetric: the antipode of its initial sample point is absent from its range. -/
theorem erratum_modelII_odd_M_not_antipodal {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2)
    {M : ℕ} (hM : Odd M) :
    -(twoCircleSample φ₀ M ⟨0, by rcases hM with ⟨k, rfl⟩; omega⟩) ∉
      Set.range (twoCircleSample φ₀ M) := by
  have hM_pos : 0 < M := by rcases hM with ⟨k, rfl⟩; omega
  have h0_val : -(twoCircleSample φ₀ M ⟨0, by omega⟩) = spherePoint (-φ₀) Real.pi := by
    simp only [twoCircleSample_def, hM_pos, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div]
    rw [neg_spherePoint, zero_add]
  rw [h0_val]
  rintro ⟨j, hj⟩
  rw [twoCircleSample_def] at hj
  split_ifs at hj with hlt
  · have hz := congr_arg (fun p : UnitSphere2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 2) hj
    simp only [coe_spherePoint, sphereVec_two, Real.sin_neg] at hz
    have hsin : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    linarith
  · have hcos : Real.cos (-φ₀) ≠ 0 := by
      rw [Real.cos_neg]
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩).ne'
    obtain ⟨t, ht⟩ := (spherePoint_eq_iff hcos).mp hj
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hR : 2 * (((j : ℕ) - M : ℕ) : ℝ) - (M : ℝ) = 2 * (t : ℝ) * (M : ℝ) := by
      have h1 := congr_arg (fun x : ℝ ↦ x * (M : ℝ) / Real.pi) ht
      field_simp [hM_ne, hpi_ne] at h1 ⊢
      linarith
    have hZ : 2 * (((j : ℕ) - M : ℕ) : ℤ) - (M : ℤ) = 2 * t * (M : ℤ) := by
      exact_mod_cast hR
    rcases hM with ⟨k, rfl⟩
    set z : ℤ := (((j : ℕ) - (2 * k + 1) : ℕ) : ℤ) - (k : ℤ) - t * ((2 * k + 1 : ℕ) : ℤ)
    have h2z : 2 * z = 1 := by
      simp only [z]; push_cast at hZ ⊢; linarith
    omega

/-- For every `φ₀ ∈ (π / 4, π / 2)` and `M = 2`, increasing the codebook budget from `n = 2` to
`n = 3` strictly reduces the constrained two-circle quantization error, so the third codepoint is
not redundant. -/
theorem erratum_modelII_odd_n_not_redundant {φ₀ : ℝ} (h4 : Real.pi / 4 < φ₀)
    (hπ : φ₀ < Real.pi / 2) :
    constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ 2) 3 <
      constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ 2) 2 := by
  classical
  have h0 : 0 < φ₀ := by linarith [Real.pi_pos]
  let q0 : UnitSphere2 := spherePoint φ₀ 0
  let q1 : UnitSphere2 := spherePoint φ₀ Real.pi
  let q2 : UnitSphere2 := spherePoint (-φ₀) (Real.pi / 2)
  let Q₃ : Finset UnitSphere2 := {q0, q1, q2}
  have hQ₃ : Q₃.Nonempty := ⟨q0, Finset.mem_insert_self _ _⟩
  have hcard : Q₃.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  have hsub : (↑Q₃ : Set UnitSphere2) ⊆ twoSmallCircles φ₀ := by
    intro p hp
    simp only [Q₃, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact mem_twoSmallCircles_pos φ₀ 0
    · exact mem_twoSmallCircles_pos φ₀ Real.pi
    · exact mem_twoSmallCircles_neg φ₀ (Real.pi / 2)
  obtain ⟨hx0, hx1, hx2, hx3⟩ := twoCircleSample_M2_vals φ₀
  have hhi : constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ 2) 3 ≤
      (1 / 2 : ℝ) * sigma φ₀ (Real.pi / 2) ^ 2 := by
    refine (constrainedQuantError_le hQ₃ hcard hsub).trans ?_
    rw [discreteDistortion_def, Fin.sum_univ_four]
    change (1 / ((2 * 2 : ℕ) : ℝ)) * _ ≤ _
    rw [hx0, hx1, hx2, hx3]
    have hd0 : Metric.sphereSetDist Q₃ (spherePoint φ₀ 0) = 0 :=
      le_antisymm ((Metric.sphereSetDist_le (Finset.mem_insert_self q0 _) _).trans_eq
        (Metric.sphericalDist_self _)) (Metric.sphereSetDist_nonneg _ _)
    have hd1 : Metric.sphereSetDist Q₃ (spherePoint φ₀ Real.pi) = 0 :=
      le_antisymm ((Metric.sphereSetDist_le
        (Finset.mem_insert_of_mem (Finset.mem_insert_self q1 _)) _).trans_eq
        (Metric.sphericalDist_self _)) (Metric.sphereSetDist_nonneg _ _)
    have hd2 : Metric.sphereSetDist Q₃ (spherePoint (-φ₀) 0) ≤ sigma φ₀ (Real.pi / 2) := by
      refine (Metric.sphereSetDist_le
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self q2)))
        _).trans_eq ?_
      rw [sphericalDist_spherePoint_same_lat, zero_sub, sigma_neg_left, sigma_neg_right]
    have hd3 : Metric.sphereSetDist Q₃ (spherePoint (-φ₀) Real.pi) ≤ sigma φ₀ (Real.pi / 2) := by
      refine (Metric.sphereSetDist_le
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self q2)))
        _).trans_eq ?_
      rw [sphericalDist_spherePoint_same_lat, sigma_neg_left,
        show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    have hsq2 := pow_le_pow_left₀ (Metric.sphereSetDist_nonneg _ _) hd2 2
    have hsq3 := pow_le_pow_left₀ (Metric.sphereSetDist_nonneg _ _) hd3 2
    rw [hd0, hd1]; push_cast; linarith
  have hlo := modelII_M2_n2_lower_bound h4 hπ
  have hsig_pos : 0 < sigma φ₀ (Real.pi / 2) := by
    have := strictMonoOn_sigma_right h0.le hπ ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity : (0 : ℝ) < Real.pi / 2)
    rwa [sigma_zero_right] at this
  nlinarith [sq_pos_of_pos hsig_pos]

/-- For every `φ₀ ∈ (0, π / 2)`, there exists a 3-point codebook `Q ⊆ twoSmallCircles φ₀` whose
antipodal closure `Q ∪ (-Q)` has cardinality `6 > 3`. -/
theorem erratum_modelII_antipodal_closure_exceeds_budget {φ₀ : ℝ} (h0 : 0 < φ₀)
    (hπ : φ₀ < Real.pi / 2) :
    ∃ Q : Finset UnitSphere2,
      Q.card = 3 ∧ (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀ ∧
        (Q ∪ Q.image (fun p ↦ -p)).card = 6 := by
  classical
  have hcos : Real.cos φ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩).ne'
  have hcos_neg : Real.cos (-φ₀) ≠ 0 := by rwa [Real.cos_neg]
  have hne_circle : ∀ θ₁ θ₂ : ℝ, spherePoint φ₀ θ₁ ≠ spherePoint (-φ₀) θ₂ := fun θ₁ θ₂ h ↦
    Set.disjoint_left.mp (smallCircle_disjoint_neg h0 hπ)
      (spherePoint_mem_smallCircle φ₀ θ₁) (h ▸ spherePoint_mem_smallCircle (-φ₀) θ₂)
  have hne_ang : ∀ {φ θ₁ θ₂ : ℝ}, Real.cos φ ≠ 0 →
      (∀ k : ℤ, θ₁ - θ₂ ≠ k * (2 * Real.pi)) → spherePoint φ θ₁ ≠ spherePoint φ θ₂ :=
    fun hc hne heq ↦ let ⟨k, hk⟩ := (spherePoint_eq_iff hc).mp heq; hne k hk
  have hne_half : ∀ {c : ℝ}, c ≠ 0 → |c| < 2 → ∀ k : ℤ, c * Real.pi ≠ (k : ℝ) * (2 * Real.pi) :=
    fun {c} hc hlt k h ↦ by
      have h1 : c = 2 * (k : ℝ) :=
        mul_right_cancel₀ Real.pi_pos.ne' (show c * Real.pi = (2 * (k : ℝ)) * Real.pi by linarith)
      have habs : |2 * (k : ℝ)| < 2 := h1 ▸ hlt
      have hk_abs : |(k : ℝ)| < 1 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs; linarith
      have hk0 : k = 0 := by
        have hlt1 : k < 1 := by exact_mod_cast (abs_lt.mp hk_abs).2
        have hgt1 : -1 < k := by exact_mod_cast (abs_lt.mp hk_abs).1
        omega
      rw [hk0, Int.cast_zero, mul_zero] at h1
      exact hc h1
  let p1 := spherePoint φ₀ 0
  let p2 := spherePoint φ₀ Real.pi
  let p3 := spherePoint (-φ₀) (Real.pi / 2)
  let Q : Finset UnitSphere2 := {p1, p2, p3}
  have h12 : p1 ≠ p2 := hne_ang hcos fun k ↦ by
    simpa [sub_eq_add_neg] using hne_half (c := -1) (by norm_num) (by norm_num) k
  have h13 : p1 ≠ p3 := hne_circle _ _
  have h23 : p2 ≠ p3 := hne_circle _ _
  have hQ_card : Q.card = 3 := by
    simp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  have hdisj : Disjoint Q (Q.image (fun p ↦ -p)) := by
    rw [Finset.disjoint_left]
    intro x hx hnx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hnx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hy with rfl | rfl | rfl <;> rw [neg_spherePoint] at hx
    · rcases hx with h | h | h
      · exact hne_circle _ _ h.symm
      · exact hne_circle _ _ h.symm
      · exact hne_ang hcos_neg (fun k ↦ by
          have : (0 + Real.pi) - Real.pi / 2 = (1 / 2 : ℝ) * Real.pi := by ring
          rw [this]; exact hne_half (c := 1 / 2) (by norm_num) (by norm_num) k) h
    · rcases hx with h | h | h
      · exact hne_circle _ _ h.symm
      · exact hne_circle _ _ h.symm
      · exact hne_ang hcos_neg (fun k ↦ by
          have : Real.pi + Real.pi - Real.pi / 2 = (3 / 2 : ℝ) * Real.pi := by ring
          rw [this]; exact hne_half (c := 3 / 2) (by norm_num) (by norm_num) k) h
    · rw [neg_neg] at hx
      rcases hx with h | h | h
      · exact hne_ang hcos (fun k ↦ by
          have : Real.pi / 2 + Real.pi - 0 = (3 / 2 : ℝ) * Real.pi := by ring
          rw [this]; exact hne_half (c := 3 / 2) (by norm_num) (by norm_num) k) h
      · exact hne_ang hcos (fun k ↦ by
          have : Real.pi / 2 + Real.pi - Real.pi = (1 / 2 : ℝ) * Real.pi := by ring
          rw [this]; exact hne_half (c := 1 / 2) (by norm_num) (by norm_num) k) h
      · exact hne_circle _ _ h
  have hsub : (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀ := by
    intro x hx
    simp only [Q, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_twoSmallCircles_pos φ₀ 0
    · exact mem_twoSmallCircles_pos φ₀ Real.pi
    · exact mem_twoSmallCircles_neg φ₀ (Real.pi / 2)
  refine ⟨Q, hQ_card, hsub, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective Q neg_injective, hQ_card]

/-- At latitude `φ₀ = π / 6` with `M = 2` and `n = 2`, an antipodally symmetric cross-circle
codebook achieves distortion `≤ π² / 18`, strictly beating both the same-circle divisible formula
`(1 / 2) S(2, π / 6) = arccos(1 / 4)²` and every admissible codebook in `twoSmallCircles (π / 6)`
whose Voronoi cells do not cross circles. -/
theorem erratum_modelII_small_lat_nocross_and_formula_false :
    constrainedQuantError (twoSmallCircles (Real.pi / 6)) (twoCircleSample (Real.pi / 6) 2) 2 <
        (1 / 2 : ℝ) * smallCircleBlockDist (Real.pi / 6) Real.pi 2 ∧
      ∀ Q : Finset UnitSphere2, Q.Nonempty → Q.card ≤ 2 →
        (↑Q : Set UnitSphere2) ⊆ twoSmallCircles (Real.pi / 6) →
        (∀ q ∈ Q,
          (∀ k : Fin (2 * 2),
            twoCircleSample (Real.pi / 6) 2 k ∈ Metric.sphericalVoronoiCell Q q → (k : ℕ) < 2) ∨
          (∀ k : Fin (2 * 2),
            twoCircleSample (Real.pi / 6) 2 k ∈ Metric.sphericalVoronoiCell Q q → 2 ≤ (k : ℕ))) →
        constrainedQuantError (twoSmallCircles (Real.pi / 6))
            (twoCircleSample (Real.pi / 6) 2) 2 <
          discreteDistortion (twoCircleSample (Real.pi / 6) 2) Q := by
  classical
  let φ₀ : ℝ := Real.pi / 6
  have h0 : 0 ≤ φ₀ := by positivity
  have hπ : φ₀ < Real.pi / 2 := by dsimp only [φ₀]; linarith [Real.pi_pos]
  obtain ⟨hx0, hx1, hx2, hx3⟩ := twoCircleSample_M2_vals φ₀
  let qA : UnitSphere2 := spherePoint φ₀ 0
  let qB : UnitSphere2 := spherePoint (-φ₀) Real.pi
  let Q_cross : Finset UnitSphere2 := {qA, qB}
  have hQ_sub : (↑Q_cross : Set UnitSphere2) ⊆ twoSmallCircles φ₀ := by
    intro p hp
    simp only [Q_cross, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact mem_twoSmallCircles_pos φ₀ 0
    · exact mem_twoSmallCircles_neg φ₀ Real.pi
  have hcross_le : constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ 2) 2 ≤
      Real.pi ^ 2 / 18 := by
    refine (constrainedQuantError_le (Q := Q_cross) ⟨qA, Finset.mem_insert_self _ _⟩
      Finset.card_le_two hQ_sub).trans ?_
    rw [discreteDistortion_def, Fin.sum_univ_four]
    change (1 / ((2 * 2 : ℕ) : ℝ)) * _ ≤ _
    rw [hx0, hx1, hx2, hx3]
    have hd0 : Metric.sphereSetDist Q_cross (spherePoint φ₀ 0) = 0 :=
      le_antisymm ((Metric.sphereSetDist_le (Finset.mem_insert_self qA _) _).trans_eq
        (Metric.sphericalDist_self _)) (Metric.sphereSetDist_nonneg _ _)
    have hd3 : Metric.sphereSetDist Q_cross (spherePoint (-φ₀) Real.pi) = 0 :=
      le_antisymm ((Metric.sphereSetDist_le
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self qB)) _).trans_eq
        (Metric.sphericalDist_self _)) (Metric.sphereSetDist_nonneg _ _)
    have hdist_opp : ∀ θ : ℝ,
        Metric.sphericalDist (spherePoint φ₀ θ) (spherePoint (-φ₀) θ) = Real.pi / 3 := fun θ ↦ by
      rw [sphericalDist_spherePoint_opp_lat, sub_self, Real.cos_zero, mul_one]
      have harg : -(Real.sin φ₀ ^ 2) + Real.cos φ₀ ^ 2 = Real.cos (Real.pi / 3) := by
        rw [show Real.pi / 3 = 2 * φ₀ by dsimp only [φ₀]; ring, Real.cos_two_mul']; ring
      rw [harg, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    have hd1 : Metric.sphereSetDist Q_cross (spherePoint φ₀ Real.pi) ≤ Real.pi / 3 :=
      (Metric.sphereSetDist_le (Finset.mem_insert_of_mem (Finset.mem_singleton_self qB)) _).trans_eq
        (hdist_opp Real.pi)
    have hd2 : Metric.sphereSetDist Q_cross (spherePoint (-φ₀) 0) ≤ Real.pi / 3 :=
      (Metric.sphereSetDist_le (Finset.mem_insert_self qA _) _).trans_eq
        ((Metric.sphericalDist_comm _ _).trans (hdist_opp 0))
    have hsq1 := pow_le_pow_left₀ (Metric.sphereSetDist_nonneg _ _) hd1 2
    have hsq2 := pow_le_pow_left₀ (Metric.sphereSetDist_nonneg _ _) hd2 2
    rw [hd0, hd3]; push_cast; linarith
  have hformula_val : (1 / 2 : ℝ) * smallCircleBlockDist φ₀ Real.pi 2 =
      sigma φ₀ (Real.pi / 2) ^ 2 := by
    rw [smallCircleBlockDist_two]; ring
  have hgap : Real.pi ^ 2 / 18 < sigma φ₀ (Real.pi / 2) ^ 2 := by
    have harc : Real.pi / 3 < sigma φ₀ (Real.pi / 2) := by
      rw [sigma_def, Real.cos_pi_div_two, mul_zero, add_zero,
        show Real.sin φ₀ = 1 / 2 from Real.sin_pi_div_six,
        ← Real.arccos_cos (x := Real.pi / 3) (by positivity) (by linarith [Real.pi_pos]),
        Real.cos_pi_div_three]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    have hsq : (Real.pi / 3) ^ 2 < sigma φ₀ (Real.pi / 2) ^ 2 :=
      sq_lt_sq' (by linarith [sigma_nonneg φ₀ (Real.pi / 2), Real.pi_pos]) harc
    nlinarith [sq_pos_of_pos Real.pi_pos]
  refine ⟨by rw [hformula_val]; linarith, ?_⟩
  intro Q hQ hcard hsub hnocross
  have hmem_cell : ∀ k : Fin (2 * 2), ∃ q ∈ Q,
      twoCircleSample φ₀ 2 k ∈ Metric.sphericalVoronoiCell Q q := fun k ↦ by
    obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ (twoCircleSample φ₀ 2 k)
    exact ⟨q, hq, Metric.mem_sphericalVoronoiCell.mpr hEq⟩
  obtain ⟨q0, hq0, hc0⟩ := hmem_cell (0 : Fin (2 * 2))
  obtain ⟨q1, hq1, hc1⟩ := hmem_cell (1 : Fin (2 * 2))
  obtain ⟨q2, hq2, hc2⟩ := hmem_cell (2 : Fin (2 * 2))
  obtain ⟨q3, hq3, hc3⟩ := hmem_cell (3 : Fin (2 * 2))
  have hq0_lt : ∀ k : Fin (2 * 2),
      twoCircleSample φ₀ 2 k ∈ Metric.sphericalVoronoiCell Q q0 → (k : ℕ) < 2 :=
    (hnocross q0 hq0).resolve_right fun h ↦ by
      have h' := h (0 : Fin (2 * 2)) hc0
      simp only [Fin.val_zero] at h'
      omega
  have hq2_ge : ∀ k : Fin (2 * 2),
      twoCircleSample φ₀ 2 k ∈ Metric.sphericalVoronoiCell Q q2 → 2 ≤ (k : ℕ) :=
    (hnocross q2 hq2).resolve_left fun h ↦ by
      have h' := h (2 : Fin (2 * 2)) hc2
      simp only [Fin.val_two] at h'
      omega
  have hne02 : q0 ≠ q2 := fun heq ↦ by
    have h' := hq0_lt (2 : Fin (2 * 2)) (heq ▸ hc2)
    simp only [Fin.val_two] at h'
    omega
  have hQ_eq : Q = {q0, q2} := by
    have hsub2 : ({q0, q2} : Finset UnitSphere2) ⊆ Q := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub2
      (hcard.trans_eq (Finset.card_pair hne02).symm)).symm
  have hq1_eq : q1 = q0 := by
    have h1 : q1 ∈ ({q0, q2} : Finset UnitSphere2) := hQ_eq ▸ hq1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    exact h1.resolve_right fun heq ↦ by
      have h' := hq2_ge (1 : Fin (2 * 2)) (heq ▸ hc1)
      simp only [Fin.val_one] at h'
      omega
  have hq3_eq : q3 = q2 := by
    have h3 : q3 ∈ ({q0, q2} : Finset UnitSphere2) := hQ_eq ▸ hq3
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    exact h3.resolve_left fun heq ↦ by
      have h' := hq0_lt (3 : Fin (2 * 2)) (heq ▸ hc3)
      have hv : ((3 : Fin (2 * 2)) : ℕ) = 3 := rfl
      omega
  have hd0 : Metric.sphereSetDist Q (spherePoint φ₀ 0) =
      Metric.sphericalDist (spherePoint φ₀ 0) q0 := by
    rw [← hx0]; exact (Metric.mem_sphericalVoronoiCell.mp hc0).symm
  have hd1 : Metric.sphereSetDist Q (spherePoint φ₀ Real.pi) =
      Metric.sphericalDist (spherePoint φ₀ Real.pi) q0 := by
    rw [← hx1, ← hq1_eq]; exact (Metric.mem_sphericalVoronoiCell.mp hc1).symm
  have hd2 : Metric.sphereSetDist Q (spherePoint (-φ₀) 0) =
      Metric.sphericalDist (spherePoint (-φ₀) 0) q2 := by
    rw [← hx2]; exact (Metric.mem_sphericalVoronoiCell.mp hc2).symm
  have hd3 : Metric.sphereSetDist Q (spherePoint (-φ₀) Real.pi) =
      Metric.sphericalDist (spherePoint (-φ₀) Real.pi) q2 := by
    rw [← hx3, ← hq3_eq]; exact (Metric.mem_sphericalVoronoiCell.mp hc3).symm
  have hdist_ge : sigma φ₀ (Real.pi / 2) ^ 2 ≤
      discreteDistortion (twoCircleSample φ₀ 2) Q := by
    rw [discreteDistortion_def, Fin.sum_univ_four, hx0, hx1, hx2, hx3, hd0, hd1, hd2, hd3]
    have hp := same_circle_pair_dist_ge h0 hπ (hsub hq0)
    have hm := neg_circle_pair_dist_ge h0 hπ (hsub hq2)
    push_cast; linarith
  linarith

/-! ### 5. Block-bound span, missing `4 / π²` factor, and fixed-`n` `M → ∞` asymptotic -/

/-- Without the span restriction `(s - 1) Δ ≤ 2π`, the global block lower bound fails: at `φ₀ = 0`,
`s = 2`, `Δ = 4π`, the average block distortion vanishes while the claimed lower bound is `16`. -/
theorem erratum_boundsBlock_unbounded_span :
    (1 / (2 : ℝ)) * smallCircleBlockDist 0 (4 * Real.pi) 2 = 0 ∧
      (4 / Real.pi ^ 2) * Real.cos 0 ^ 2 *
          ((4 * Real.pi) ^ 2 / 12 * ((2 : ℝ) ^ 2 - 1)) = 16 ∧
      (1 / (2 : ℝ)) * smallCircleBlockDist 0 (4 * Real.pi) 2 <
        (4 / Real.pi ^ 2) * Real.cos 0 ^ 2 *
          ((4 * Real.pi) ^ 2 / 12 * ((2 : ℝ) ^ 2 - 1)) := by
  have hS : smallCircleBlockDist 0 (4 * Real.pi) 2 = 0 := by
    rw [smallCircleBlockDist_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [show ((0 : ℝ) - ((2 : ℝ) - 1) / 2) * (4 * Real.pi) = -(0 + 2 * Real.pi) by ring,
      show ((1 : ℝ) - ((2 : ℝ) - 1) / 2) * (4 * Real.pi) = 0 + 2 * Real.pi by ring,
      sigma_neg_right, sigma_add_two_pi, sigma_zero_right]
    ring
  have hrhs : (4 / Real.pi ^ 2) * Real.cos 0 ^ 2 *
      ((4 * Real.pi) ^ 2 / 12 * ((2 : ℝ) ^ 2 - 1)) = 16 := by
    rw [Real.cos_zero]; field_simp [Real.pi_pos.ne']; ring
  refine ⟨by rw [hS]; ring, hrhs, by rw [hS, hrhs]; norm_num⟩

/-- Omitting the factor `4 / π²` reverses the uniform lower bound strictly: for every
`φ₀ ∈ (0, π / 2)`, `Δ > 0`, and `s ≥ 2` with `(s - 1) Δ ≤ 2π`, the per-point small-circle block
distortion is strictly less than `cos² φ₀ · (Δ² / 12)(s² - 1)`. -/
theorem erratum_eq572_reversed_inequality {φ₀ Δ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2)
    (hΔ : 0 < Δ) {s : ℕ} (hs : 2 ≤ s) (hspan : ((s : ℝ) - 1) * Δ ≤ 2 * Real.pi) :
    (1 / (s : ℝ)) * smallCircleBlockDist φ₀ Δ s <
      Real.cos φ₀ ^ 2 * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm_le : ∀ j : Fin s,
      sigma φ₀ (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 ≤
        Real.cos φ₀ ^ 2 * (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 := fun j ↦ by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hj1 : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast j.isLt
    have habs : |((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos hΔ]
      have h1 : |(j : ℝ) - ((s : ℝ) - 1) / 2| ≤ ((s : ℝ) - 1) / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    have hle := sigma_le_cos_mul_abs h0.le hπ.le (abs_le.mp habs).1 (abs_le.mp habs).2
    have hsq := pow_le_pow_left₀ (sigma_nonneg _ _) hle 2
    rwa [mul_pow, sq_abs] at hsq
  have hterm_lt :
      sigma φ₀ ((((⟨0, by omega⟩ : Fin s) : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 <
        Real.cos φ₀ ^ 2 * ((((⟨0, by omega⟩ : Fin s) : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 := by
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    set t₀ : ℝ := ((((⟨0, by omega⟩ : Fin s) : ℝ) - ((s : ℝ) - 1) / 2) * Δ)
    have ht₀_eq : t₀ = -(((s : ℝ) - 1) / 2 * Δ) := by simp [t₀]
    have ht₀_ne : t₀ ≠ 0 := by rw [ht₀_eq]; nlinarith
    have ht₀_lo : -Real.pi ≤ t₀ := by rw [ht₀_eq]; linarith
    have ht₀_hi : t₀ ≤ Real.pi := by rw [ht₀_eq]; nlinarith [Real.pi_pos]
    have hlt := sigma_lt_cos_mul_abs h0 hπ ht₀_ne ht₀_lo ht₀_hi
    have hsq := sq_lt_sq' (by
      have hc : 0 ≤ Real.cos φ₀ := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩).le
      linarith [sigma_nonneg φ₀ t₀, mul_nonneg hc (abs_nonneg t₀)]) hlt
    rwa [mul_pow, sq_abs] at hsq
  have hsum_lt : smallCircleBlockDist φ₀ Δ s <
      ∑ j : Fin s, Real.cos φ₀ ^ 2 * (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 := by
    rw [smallCircleBlockDist_def]
    exact Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨⟨0, by omega⟩, Finset.mem_univ _, hterm_lt⟩
  have hsum_eq : ∑ j : Fin s, Real.cos φ₀ ^ 2 * (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 =
      Real.cos φ₀ ^ 2 * ((s : ℝ) * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1))) := by
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sum_centered_sq s]; ring
  rw [hsum_eq] at hsum_lt
  have hmul := mul_lt_mul_of_pos_left hsum_lt (by positivity : (0 : ℝ) < 1 / (s : ℝ))
  have hrhs : (1 / (s : ℝ)) * (Real.cos φ₀ ^ 2 * ((s : ℝ) * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)))) =
      Real.cos φ₀ ^ 2 * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) := by
    field_simp [hs_pos.ne']
  linarith

private lemma full_circle_blockDist_le_half_diam_sq {φ₀ : ℝ} (h0 : 0 ≤ φ₀)
    (hπ : φ₀ < Real.pi / 2) {M : ℕ} (hM : 1 ≤ M) :
    (1 / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M ≤
      (1 / 2 : ℝ) * (Real.pi - 2 * φ₀) ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let Δ : ℝ := 2 * Real.pi / (M : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  have hshift := smallCircle_midpoint_le h0 hπ hM le_rfl
    (-(((M : ℝ) - 1) / 2) * Δ) Real.pi
  have hsum_pair : 2 * smallCircleBlockDist φ₀ Δ M ≤
      ∑ j : Fin M,
        (sigma φ₀ (((j : ℝ) - ((M : ℝ) - 1) / 2) * Δ) ^ 2 +
          sigma φ₀ (((j : ℝ) - ((M : ℝ) - 1) / 2) * Δ - Real.pi) ^ 2) := by
    rw [Finset.sum_add_distrib, ← smallCircleBlockDist_def]
    have hshift' : smallCircleBlockDist φ₀ Δ M ≤
        ∑ j : Fin M, sigma φ₀ (((j : ℝ) - ((M : ℝ) - 1) / 2) * Δ - Real.pi) ^ 2 := by
      refine hshift.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      congr 2; ring
    linarith
  have hterm_le : ∀ j : Fin M,
      sigma φ₀ (((j : ℝ) - ((M : ℝ) - 1) / 2) * Δ) ^ 2 +
        sigma φ₀ (((j : ℝ) - ((M : ℝ) - 1) / 2) * Δ - Real.pi) ^ 2 ≤
        (Real.pi - 2 * φ₀) ^ 2 := fun j ↦ by
    set t : ℝ := ((j : ℝ) - ((M : ℝ) - 1) / 2) * Δ
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hjM : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
    have ht_abs : |t| ≤ Real.pi := by
      rw [show t = ((j : ℝ) - ((M : ℝ) - 1) / 2) * Δ from rfl, abs_mul, abs_of_pos hΔ_pos]
      have h1 : |(j : ℝ) - ((M : ℝ) - 1) / 2| ≤ (M : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |(j : ℝ) - ((M : ℝ) - 1) / 2| * Δ
          ≤ ((M : ℝ) / 2) * (2 * Real.pi / (M : ℝ)) := by gcongr
        _ = Real.pi := by field_simp [hM_pos.ne']
    have h1 : sigma φ₀ t = sigma φ₀ |t| := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg ht, sigma_neg_right]
    have h2 : sigma φ₀ (t - Real.pi) = sigma φ₀ (Real.pi - |t|) := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht, ← sigma_neg_right, neg_sub]
      · rw [abs_of_neg ht, show t - Real.pi = (Real.pi - -t) + (-1 : ℤ) * (2 * Real.pi) by
          push_cast; ring, sigma_add_int_mul_two_pi]
    rw [h1, h2]
    exact sigma_sq_add_pi_sub_le h0 hπ.le (abs_nonneg t) ht_abs
  have h2le : 2 * smallCircleBlockDist φ₀ Δ M ≤ (M : ℝ) * (Real.pi - 2 * φ₀) ^ 2 := by
    refine hsum_pair.trans ?_
    calc ∑ j : Fin M, (sigma φ₀ (((j : ℝ) - ((M : ℝ) - 1) / 2) * Δ) ^ 2 +
            sigma φ₀ (((j : ℝ) - ((M : ℝ) - 1) / 2) * Δ - Real.pi) ^ 2)
        ≤ ∑ _j : Fin M, (Real.pi - 2 * φ₀) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (M : ℝ) * (Real.pi - 2 * φ₀) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left h2le (by positivity : (0 : ℝ) ≤ 1 / (2 * (M : ℝ)))
  have hlhs : (1 / (2 * (M : ℝ))) * (2 * smallCircleBlockDist φ₀ Δ M) =
      (1 / (M : ℝ)) * smallCircleBlockDist φ₀ Δ M := by
    field_simp [hM_pos.ne']
  have hrhs : (1 / (2 * (M : ℝ))) * ((M : ℝ) * (Real.pi - 2 * φ₀) ^ 2) =
      (1 / 2 : ℝ) * (Real.pi - 2 * φ₀) ^ 2 := by
    field_simp [hM_pos.ne']
  linarith

private lemma constrainedQuantError_twoCircle_n2_le_blockDist (φ₀ : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) 2 ≤
      (1 / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let θ₀ : ℝ := ((M : ℝ) - 1) / 2 * (2 * Real.pi / (M : ℝ))
  let qp : UnitSphere2 := spherePoint φ₀ θ₀
  let qm : UnitSphere2 := spherePoint (-φ₀) θ₀
  let Q : Finset UnitSphere2 := {qp, qm}
  have hsub : (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀ := by
    intro p hp
    simp only [Q, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact mem_twoSmallCircles_pos φ₀ θ₀
    · exact mem_twoSmallCircles_neg φ₀ θ₀
  refine (constrainedQuantError_le (Q := Q) ⟨qp, Finset.mem_insert_self _ _⟩
    Finset.card_le_two hsub).trans ?_
  rw [discreteDistortion_def]
  set s₁ : Finset (Fin (2 * M)) := Finset.univ.filter (fun k : Fin (2 * M) ↦ (k : ℕ) < M)
  set s₂ : Finset (Fin (2 * M)) := Finset.univ.filter (fun k : Fin (2 * M) ↦ ¬ (k : ℕ) < M)
  have hsplit : ∑ k : Fin (2 * M), Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 =
      ∑ k ∈ s₁, Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 +
        ∑ k ∈ s₂, Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * M) ↦ (k : ℕ) < M) _).symm
  have hs1_le : ∑ k ∈ s₁, Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 ≤
      smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M := by
    rw [smallCircleBlockDist_def]
    have hbij : ∑ k ∈ s₁, Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 =
        ∑ j : Fin M, Metric.sphereSetDist Q (twoCircleSample φ₀ M ⟨j, by omega⟩) ^ 2 := by
      symm
      exact Finset.sum_nbij (fun j : Fin M ↦ ⟨j, by omega⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.is_lt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
        (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2⟩,
          Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsample : twoCircleSample φ₀ M ⟨j, by omega⟩ =
        spherePoint φ₀ (2 * Real.pi * (j : ℝ) / (M : ℝ)) := by
      simp [twoCircleSample_def, j.is_lt]
    have hle : Metric.sphereSetDist Q (twoCircleSample φ₀ M ⟨j, by omega⟩) ≤
        sigma φ₀ (((j : ℝ) - ((M : ℝ) - 1) / 2) * (2 * Real.pi / (M : ℝ))) := by
      refine (Metric.sphereSetDist_le (Finset.mem_insert_self qp {qm}) _).trans_eq ?_
      rw [hsample, sphericalDist_spherePoint_same_lat]
      congr 1; dsimp only [θ₀]; ring
    exact pow_le_pow_left₀ (Metric.sphereSetDist_nonneg _ _) hle 2
  have hs2_le : ∑ k ∈ s₂, Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 ≤
      smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M := by
    rw [smallCircleBlockDist_def]
    have hbij : ∑ k ∈ s₂, Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 =
        ∑ j : Fin M, Metric.sphereSetDist Q (twoCircleSample φ₀ M ⟨M + j, by omega⟩) ^ 2 := by
      symm
      exact Finset.sum_nbij (fun j : Fin M ↦ ⟨M + j, by omega⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
        (fun k hk ↦ by
          have hk' : ¬ (k : ℕ) < M := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
          exact ⟨⟨(k : ℕ) - M, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.ext (by dsimp; omega)⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsample : twoCircleSample φ₀ M ⟨M + j, by omega⟩ =
        spherePoint (-φ₀) (2 * Real.pi * (j : ℝ) / (M : ℝ)) := by
      rw [twoCircleSample_def]
      simp only [show ¬ M + (j : ℕ) < M by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    have hle : Metric.sphereSetDist Q (twoCircleSample φ₀ M ⟨M + j, by omega⟩) ≤
        sigma φ₀ (((j : ℝ) - ((M : ℝ) - 1) / 2) * (2 * Real.pi / (M : ℝ))) := by
      refine (Metric.sphereSetDist_le
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self qm)) _).trans_eq ?_
      rw [hsample, sphericalDist_spherePoint_same_lat, sigma_neg_left]
      congr 1; dsimp only [θ₀]; ring
    exact pow_le_pow_left₀ (Metric.sphereSetDist_nonneg _ _) hle 2
  rw [hsplit]
  have hsum_le := add_le_add hs1_le hs2_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / ((2 * M : ℕ) : ℝ))
  have hrhs : (1 / ((2 * M : ℕ) : ℝ)) *
      (smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M +
        smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M) =
      (1 / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M := by
    push_cast; field_simp [hM_pos.ne']; ring
  linarith

/-- For fixed `n = 2` (`k = 1`) and latitude `φ₀ = π / 3 ∈ (π / 4, π / 2)`, both the constrained
two-circle quantization error and `(1 / M) S(M, π / 3)` are bounded above by `π² / 18` for every
`M ≥ 1`, leaving a constant gap below `cos²(π / 3) · 4π² / (3 · 2²) = π² / 12`; hence neither
sequence converges to `cos²(π / 3) · 4π² / (3 · 2²)` as `M → ∞`. -/
theorem erratum_eq578_fixed_n_asymptotic_false :
    (∀ M : ℕ, 1 ≤ M →
      constrainedQuantError (twoSmallCircles (Real.pi / 3))
          (twoCircleSample (Real.pi / 3) M) 2 ≤ Real.pi ^ 2 / 18 ∧
        (1 / (M : ℝ)) * smallCircleBlockDist (Real.pi / 3) (2 * Real.pi / (M : ℝ)) M ≤
          Real.pi ^ 2 / 18) ∧
      Real.pi ^ 2 / 18 < Real.cos (Real.pi / 3) ^ 2 * (4 * Real.pi ^ 2 / (3 * (2 : ℝ) ^ 2)) ∧
      ¬ Filter.Tendsto
          (fun M : ℕ ↦ constrainedQuantError (twoSmallCircles (Real.pi / 3))
            (twoCircleSample (Real.pi / 3) M) 2)
          Filter.atTop
          (𝓝 (Real.cos (Real.pi / 3) ^ 2 * (4 * Real.pi ^ 2 / (3 * (2 : ℝ) ^ 2)))) ∧
      ¬ Filter.Tendsto
          (fun M : ℕ ↦
            (1 / (M : ℝ)) * smallCircleBlockDist (Real.pi / 3) (2 * Real.pi / (M : ℝ)) M)
          Filter.atTop
          (𝓝 (Real.cos (Real.pi / 3) ^ 2 * (4 * Real.pi ^ 2 / (3 * (2 : ℝ) ^ 2)))) := by
  have hbd : ∀ M : ℕ, 1 ≤ M →
      constrainedQuantError (twoSmallCircles (Real.pi / 3))
          (twoCircleSample (Real.pi / 3) M) 2 ≤ Real.pi ^ 2 / 18 ∧
        (1 / (M : ℝ)) * smallCircleBlockDist (Real.pi / 3) (2 * Real.pi / (M : ℝ)) M ≤
          Real.pi ^ 2 / 18 := fun M hM ↦ by
    have h1 := full_circle_blockDist_le_half_diam_sq (φ₀ := Real.pi / 3) (by positivity)
      (by linarith [Real.pi_pos]) hM
    have h1' : (1 / (M : ℝ)) * smallCircleBlockDist (Real.pi / 3) (2 * Real.pi / (M : ℝ)) M ≤
        Real.pi ^ 2 / 18 := by
      linarith [show (1 / 2 : ℝ) * (Real.pi - 2 * (Real.pi / 3)) ^ 2 = Real.pi ^ 2 / 18 by ring]
    exact ⟨(constrainedQuantError_twoCircle_n2_le_blockDist (Real.pi / 3) hM).trans h1', h1'⟩
  have hgap : Real.pi ^ 2 / 18 <
      Real.cos (Real.pi / 3) ^ 2 * (4 * Real.pi ^ 2 / (3 * (2 : ℝ) ^ 2)) := by
    rw [Real.cos_pi_div_three]; nlinarith [sq_pos_of_pos Real.pi_pos]
  refine ⟨hbd, hgap, ?_, ?_⟩
  · intro htend
    have hle := le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ (hbd M hM).1⟩)
    linarith
  · intro htend
    have hle := le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ (hbd M hM).2⟩)
    linarith

end

end

end Papers.arxiv_2605_00006
