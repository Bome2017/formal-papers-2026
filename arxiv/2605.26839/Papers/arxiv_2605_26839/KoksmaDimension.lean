module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maiken Gravgaard, Simon Kristensen,
   Jaroslav Hančl, "Lower bounds for the Hausdorff dimension of expressible sets",
   arXiv:2605.26839, https://arxiv.org/abs/2605.26839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.MahlerClassification

import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.NumberTheory.Height.Counting

/-!
# Zero Hausdorff Dimension of Koksma $U^*$-Numbers

This module proves under standard Lean axioms that for every degree bound $d \in \mathbb{N}$, the
set of real numbers $\xi \in \mathbb{R}$ with infinite Koksma algebraic approximation exponent
$w^*_d(\xi) = \infty$ has Hausdorff dimension zero, and consequently the set of all Koksma
$U^*$-numbers in $\mathbb{R}$ has Hausdorff dimension zero.

For any real $s > 0$, choosing $w = \frac{d + 2}{s} + 2$ ensures $(d + 1) - s(w + 1) < -1$. Every
$\xi \in \mathbb{R}$ with $w^*_d(\xi) = \infty$ admits infinitely many algebraic approximations
$\alpha \in \mathbb{C}$ of degree at most $d$ satisfying $\|\xi - \alpha\| \le H(\alpha)^{-w - 1}$,
hence $|\xi - \mathrm{Re}\,\alpha| \le k^{-w - 1}$ where $k = \lfloor H(\alpha) \rfloor_+ \ge K_0$.
Counting algebraic numbers of degree at most $d$ and naive height at most $k + 1$ via
`TauCeti.finite_setOf_naiveHeight_le` bounds the $s$-dimensional Hausdorff measure tail by a
convergent $p$-series, yielding $\mu_{\mathrm{H}}^s(\{\xi : w^*_d(\xi) = \infty\}) = 0$ for all
$s > 0$.

## Main declarations

* `ExpressibleSet.dimH_setOf_algebraicApproximationExponent_eq_top`: for every $d \in \mathbb{N}$,
  $\dim_{\mathrm{H}}(\{\xi \in \mathbb{R} : w^*_d(\xi) = \top\}) = 0$.
* `ExpressibleSet.dimH_setOf_isKoksmaUNumber`: the set of Koksma $U^*$-numbers in $\mathbb{R}$ has
  Hausdorff dimension $0$.

## Source correspondence

* Auxiliary strengthening for Section 3 (Corollary 5, `cor:classification`):
  `ExpressibleSet.dimH_setOf_algebraicApproximationExponent_eq_top`,
  `ExpressibleSet.dimH_setOf_isKoksmaUNumber`.
-/

public section

open Filter MeasureTheory Polynomial
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_26839

namespace ExpressibleSet

private theorem hausdorffMeasure_setOf_algebraicApproximationExponent_eq_top
    (d : ℕ) {s : ℝ} (hs : 0 < s) :
    μH[s] {ξ : ℝ | TauCeti.algebraicApproximationExponent d ξ = ⊤} = 0 := by
  classical
  rw [← nonpos_iff_eq_zero]
  refine TauCeti.hausdorffMeasure_le_of_forall_exists_closedBall_cover
    fun δ hδ ε hε ↦ ?_
  let w : ℝ := ((d : ℝ) + 2) / s + 2
  have hw1_pos : 0 < w + 1 := by
    have hdiv : 0 < ((d : ℝ) + 2) / s := by positivity
    linarith
  have hexp_lt : (d : ℝ) + 1 - s * (w + 1) < -1 := by
    have hmul : s * (w + 1) = (d : ℝ) + 2 + 3 * s := by
      have hw_eq : w + 1 = ((d : ℝ) + 2) / s + 3 := by ring
      rw [hw_eq, mul_add, mul_div_cancel₀ ((d : ℝ) + 2) hs.ne']
      ring
    linarith
  let C : ℝ := (d : ℝ) * (5 : ℝ) ^ (d + 1) * (2 : ℝ) ^ s
  have hsum_real : Summable (fun k : ℕ ↦ C * (k : ℝ) ^ ((d : ℝ) + 1 - s * (w + 1))) :=
    (Real.summable_nat_rpow.2 hexp_lt).mul_left C
  have hnn_term : ∀ k : ℕ, 0 ≤ C * (k : ℝ) ^ ((d : ℝ) + 1 - s * (w + 1)) :=
    fun k ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have htsum_ne_top :
      (∑' k : ℕ, ENNReal.ofReal (C * (k : ℝ) ^ ((d : ℝ) + 1 - s * (w + 1)))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term hsum_real]
    exact ENNReal.ofReal_ne_top
  have htend_tail := ENNReal.tendsto_tsum_compl_atTop_zero htsum_ne_top
  have hrange_atTop : Tendsto Finset.range atTop atTop :=
    Finset.range_mono.tendsto_atTop_atTop fun t ↦
      ⟨t.sup id + 1, fun x hx ↦
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))⟩
  have htend_rad : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (-w - 1)) atTop (𝓝 0) := by
    have hneg : -w - 1 = -(w + 1) := by ring
    simpa only [hneg, Function.comp_def] using
      (tendsto_rpow_neg_atTop hw1_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨K₀, hK₀_pos, hK₀_rad, hK₀_tail⟩ := ((eventually_ge_atTop 1).and <|
    (htend_rad.eventually (ge_mem_nhds hδ)).and <|
    ((htend_tail.comp hrange_atTop).eventually (gt_mem_nhds hε))).exists
  let F : ℕ → Finset ℂ := fun k ↦
    (TauCeti.finite_setOf_naiveHeight_le (F := ℂ) d ((k + 1 : ℕ) : ℝ)).1.toFinset
  let J : Type := Σ k : {k : ℕ // k ∉ Finset.range K₀}, F k.1
  refine ⟨J, inferInstance,
    fun j ↦ j.2.1.re,
    fun j ↦ (j.1.1 : ℝ) ^ (-w - 1),
    fun j ↦ ?_,
    fun ξ hξ ↦ ?_,
    ?_⟩
  · have hk_ge : K₀ ≤ j.1.1 := by simpa [Finset.mem_range] using j.1.2
    have hK₀_pos' : (0 : ℝ) < K₀ := by exact_mod_cast hK₀_pos
    exact (Real.rpow_le_rpow_of_nonpos hK₀_pos' (by exact_mod_cast hk_ge)
      (by linarith)).trans hK₀_rad
  · rw [Set.mem_ofPred_eq] at hξ
    have hinf : (TauCeti.algebraicApproximations d ξ w).Infinite :=
      TauCeti.infinite_algebraicApproximations_of_lt (hξ ▸ ENNReal.ofReal_lt_top)
    have hB₀_fin := (TauCeti.finite_setOf_naiveHeight_le (F := ℂ) d (K₀ : ℝ)).1
    obtain ⟨α, hα_mem, hα_not_B₀⟩ := (hinf.sdiff hB₀_fin).nonempty
    rw [TauCeti.mem_algebraicApproximations] at hα_mem
    have halg : IsAlgebraic ℚ α := hα_mem.1
    have hdeg : (minpoly ℚ α).natDegree ≤ d := hα_mem.2.1
    have hdist : ‖(ξ : ℂ) - α‖ ≤ TauCeti.naiveHeight α ^ (-w - 1) := hα_mem.2.2.2
    have hH_gt : (K₀ : ℝ) < TauCeti.naiveHeight α := by
      by_contra! hle
      exact hα_not_B₀ ⟨halg, hdeg, hle⟩
    let k : ℕ := ⌊TauCeti.naiveHeight α⌋₊
    have hk_ge_K₀ : K₀ ≤ k := Nat.le_floor hH_gt.le
    have hk_not_range : k ∉ Finset.range K₀ := by simpa [Finset.mem_range] using hk_ge_K₀
    have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one (hK₀_pos.trans hk_ge_K₀)
    have hH_nonneg : 0 ≤ TauCeti.naiveHeight α :=
      zero_le_one.trans (TauCeti.one_le_naiveHeight α)
    have hk_le_H : (k : ℝ) ≤ TauCeti.naiveHeight α := Nat.floor_le hH_nonneg
    have hH_le_succ : TauCeti.naiveHeight α ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one (TauCeti.naiveHeight α)).le
    have hα_Fk : α ∈ F k :=
      (TauCeti.finite_setOf_naiveHeight_le (F := ℂ) d ((k + 1 : ℕ) : ℝ)).1.mem_toFinset.mpr
        ⟨halg, hdeg, hH_le_succ⟩
    refine Set.mem_iUnion.mpr ⟨⟨⟨k, hk_not_range⟩, ⟨α, hα_Fk⟩⟩, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    have hre_le : |ξ - α.re| ≤ ‖(ξ : ℂ) - α‖ := by
      simpa using Complex.abs_re_le_norm ((ξ : ℂ) - α)
    calc |ξ - α.re|
        ≤ ‖(ξ : ℂ) - α‖ := hre_le
      _ ≤ TauCeti.naiveHeight α ^ (-w - 1) := hdist
      _ ≤ (k : ℝ) ^ (-w - 1) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hk_pos) hk_le_H (by linarith)
  · rw [zero_add, tsum_sigma']
    refine (tsum_le_tsum fun k : {k : ℕ // k ∉ Finset.range K₀} ↦ ?_).trans hK₀_tail.le
    have hk_ge : K₀ ≤ k.1 := by simpa [Finset.mem_range] using k.2
    have hk_pos : 1 ≤ k.1 := hK₀_pos.trans hk_ge
    have hk_real_pos : (0 : ℝ) < k.1 := by exact_mod_cast hk_pos
    dsimp only
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_nat : (F k.1).card ≤ d * 5 ^ (d + 1) * k.1 ^ (d + 1) := by
      obtain ⟨hfin_k1, hncard⟩ :=
        TauCeti.finite_setOf_naiveHeight_le (F := ℂ) d ((k.1 + 1 : ℕ) : ℝ)
      rw [Set.ncard_eq_toFinset_card _ hfin_k1, Nat.floor_natCast] at hncard
      have hlin : 2 * (k.1 + 1) + 1 ≤ 5 * k.1 := by omega
      calc (F k.1).card
          ≤ d * (2 * (k.1 + 1) + 1) ^ (d + 1) := hncard
        _ ≤ d * (5 * k.1) ^ (d + 1) :=
            Nat.mul_le_mul_left d (Nat.pow_le_pow_left hlin (d + 1))
        _ = d * 5 ^ (d + 1) * k.1 ^ (d + 1) := by rw [Nat.mul_pow, mul_assoc]
    have hcard_real : ((F k.1).card : ℝ) ≤
        (d : ℝ) * (5 : ℝ) ^ (d + 1) * (k.1 : ℝ) ^ (d + 1) := by
      exact_mod_cast hcard_nat
    calc ((F k.1).card : ℝ) * (2 * (k.1 : ℝ) ^ (-w - 1)) ^ s
        ≤ ((d : ℝ) * (5 : ℝ) ^ (d + 1) * (k.1 : ℝ) ^ (d + 1)) *
            ((2 : ℝ) ^ s * ((k.1 : ℝ) ^ (-w - 1)) ^ s) := by
          rw [Real.mul_rpow zero_le_two (by positivity)]
          exact mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = C * ((k.1 : ℝ) ^ (d + 1) * (k.1 : ℝ) ^ ((-w - 1) * s)) := by
          rw [← Real.rpow_mul hk_real_pos.le]
          dsimp only [C]
          ring
      _ = C * (k.1 : ℝ) ^ ((d : ℝ) + 1 - s * (w + 1)) := by
          congr 1
          rw [← Real.rpow_natCast (k.1 : ℝ) (d + 1), ← Real.rpow_add hk_real_pos,
            Nat.cast_add, Nat.cast_one]
          congr 1
          ring

/-- For every degree bound $d \in \mathbb{N}$, the set of real numbers $\xi \in \mathbb{R}$ with
infinite Koksma algebraic approximation exponent $w^*_d(\xi) = \top$ has Hausdorff dimension $0$. -/
theorem dimH_setOf_algebraicApproximationExponent_eq_top (d : ℕ) :
    dimH {ξ : ℝ | TauCeti.algebraicApproximationExponent d ξ = ⊤} = 0 := by
  rw [← nonpos_iff_eq_zero]
  by_contra! hpos
  obtain ⟨s, hs0, hslt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hs_real : 0 < (s : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hs0)
  have hzero : μH[(s : ℝ)] {ξ : ℝ | TauCeti.algebraicApproximationExponent d ξ = ⊤} = 0 :=
    hausdorffMeasure_setOf_algebraicApproximationExponent_eq_top d hs_real
  have hle : dimH {ξ : ℝ | TauCeti.algebraicApproximationExponent d ξ = ⊤} ≤ (s : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top (d := s) (by rw [hzero]; exact ENNReal.zero_ne_top)
  exact hslt.not_ge hle

/-- The set of Koksma $U^*$-numbers in $\mathbb{R}$ has Hausdorff dimension $0$. -/
theorem dimH_setOf_isKoksmaUNumber :
    dimH {ξ : ℝ | TauCeti.IsKoksmaUNumber ξ} = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hsub : {ξ : ℝ | TauCeti.IsKoksmaUNumber ξ} ⊆
      ⋃ d : ℕ, {ξ : ℝ | TauCeti.algebraicApproximationExponent d ξ = ⊤} := fun ξ hξ ↦
    let ⟨d, hd⟩ := (TauCeti.isKoksmaUNumber_iff ξ).mp hξ
    Set.mem_iUnion.mpr ⟨d, hd.2⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  simp [dimH_setOf_algebraicApproximationExponent_eq_top]

end ExpressibleSet

end Papers.arxiv_2605_26839
