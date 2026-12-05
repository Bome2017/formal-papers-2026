module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, "FI-KAN:
   Fractal Interpolation Kolmogorov-Arnold Networks", arXiv:2603.28288 (v1),
   https://arxiv.org/abs/2603.28288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.Approximation.BSplineHolder
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2603_28288.FIF
public import Papers.arxiv_2603_28288.TruncationAndArchitecture

import PaperLib.NumericalAnalysis.Approximation.KnotVector
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Approximation Rates for Hölder-Continuous Targets and Hybrid FI-KAN Guarantees

Formalization of Sections 4.4 and 4.5 of `arXiv:2603.28288v1` under standard Lean axioms:

* Bridge between Mathlib's `HolderOnWith` on `Set.Icc a b` and `BSpline.HasHolderSmoothDerivOn` at
  smoothness order `r = 0` (Definition `\label{sec:theory:holder}`).
* B-spline approximation rate `O((n + 1)^{-α})` for `C^{0,α}([a, b])` functions, the exact
  piecewise-constant bound `[f]_α ((b - a) / N)^α`, and the cusp sharpness lower bound
  `Ω(h^α)` valid for every spline order `k = p + 1 ≥ 1` (Theorem `\label{thm:bspline-holder}`).
* Exact representation of self-affine fractal interpolation targets by Pure FI-KAN edges
  (Theorem `\label{thm:fif-selfaffine}`).
* Hybrid FI-KAN approximation bounds: subsumption of standard KAN edges, smooth-rough
  decomposition error bound, and strict improvement over spline-only approximation on targets
  with non-trivial fractal components (Theorem `\label{thm:hybrid-bound}`).

## Main declarations

* `Papers.arxiv_2603_28288.holderOnWith_iff_hasHolderSmoothDerivOn_zero`: equivalence between
  `HolderOnWith C α f (Set.Icc a b)` and `BSpline.HasHolderSmoothDerivOn f a b 0 α C`.
* `Papers.arxiv_2603_28288.exists_clampedSpline_approx_holder_rate`,
  `Papers.arxiv_2603_28288.exists_piecewiseConst_spline_approx_holder`,
  `Papers.arxiv_2603_28288.exists_holder_cusp_spline_lower_bound`: Theorem
  `\label{thm:bspline-holder}` upper bounds and cusp lower bound across all spline orders.
* `Papers.arxiv_2603_28288.fif_exact_representation_selfAffine`: Theorem
  `\label{thm:fif-selfaffine}` exact Pure FI-KAN representation of self-affine FIFs.
* `Papers.arxiv_2603_28288.continuousOn_clampedBasis_clampedUniformKnot`,
  `Papers.arxiv_2603_28288.kanEdgeCMap`, `Papers.arxiv_2603_28288.hybridFIKANEdgeCMap`,
  `Papers.arxiv_2603_28288.hybridFIKANEdge_subsumes_kanEdge`,
  `Papers.arxiv_2603_28288.hybridFIKANEdgeCMap_subsumes_kanEdge`,
  `Papers.arxiv_2603_28288.hybridFIKANEdge_smooth_rough_bound`,
  `Papers.arxiv_2603_28288.hybridFIKANEdge_strict_improvement`,
  `Papers.arxiv_2603_28288.exists_strict_improvement_fractal_target`: Theorem
  `\label{thm:hybrid-bound}` subsumption, smooth-rough bound, and strict improvement.

## Source correspondence

* Definition `\label{sec:theory:holder}` (`main.tex`, lines 833--838)
* Theorem `\label{thm:bspline-holder}` (`main.tex`, lines 840--860)
* Theorem `\label{thm:fif-selfaffine}` (`main.tex`, lines 862--873)
* Theorem `\label{thm:hybrid-bound}` (`main.tex`, lines 889--914)

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28288

open scoped NNReal Polynomial

section HolderApproximationRates

/-- Equivalence between Mathlib's `HolderOnWith C α f (Set.Icc a b)` (`0 < α ≤ 1`) and
`BSpline.HasHolderSmoothDerivOn f a b 0 α C` (Definition 4.8). -/
theorem holderOnWith_iff_hasHolderSmoothDerivOn_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {C α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HolderOnWith C α f (Set.Icc a b) ↔
      BSpline.HasHolderSmoothDerivOn f a b 0 (α : ℝ) (C : ℝ) := by
  constructor
  · intro hf
    refine ⟨hab, NNReal.coe_pos.2 hα0, NNReal.coe_le_coe.2 hα1, C.coe_nonneg,
      contDiffOn_zero.2 (hf.continuousOn hα0), fun s hs t ht ↦ ?_⟩
    simpa [iteratedDerivWithin_zero, Real.dist_eq] using hf.dist_le hs ht
  · intro hf s hs t ht
    have hbound : |f s - f t| ≤ (C : ℝ) * |s - t| ^ (α : ℝ) := by
      simpa [iteratedDerivWithin_zero] using hf.bound hs ht
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    have hrhs : ENNReal.ofReal ((C : ℝ) * |s - t| ^ (α : ℝ)) =
        (C : ENNReal) * ENNReal.ofReal |s - t| ^ (α : ℝ) := by
      rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg α)]
    rw [← hrhs]
    exact ENNReal.ofReal_le_ofReal hbound

/-- Clamped uniform B-spline approximation rate `O((n + 1)^{-α})` for `C^{0,α}([a, b])` functions
of any degree `p ≤ n` (Theorem 4.9, upper bound). -/
theorem exists_clampedSpline_approx_holder_rate {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {C α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (hf : HolderOnWith C α f (Set.Icc a b))
    {p n : ℕ} (hpn : p ≤ n) :
    ∃ wSpl : Fin (n + 1) → ℝ, ∀ x ∈ Set.Icc a b,
      |f x - ∑ m : Fin (n + 1),
        wSpl m * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n m.val x| ≤
        BSpline.holderApproxConst p 0 a b (α : ℝ) * (C : ℝ) * ((n + 1 : ℝ) ^ (-(α : ℝ))) := by
  have hh := (holderOnWith_iff_hasHolderSmoothDerivOn_zero hab hα0 hα1).1 hf
  simpa using BSpline.exists_clampedSpline_approx_holder (Nat.zero_le p) hpn hh

private theorem clampedUniformKnot_zero_eq_uniformGrid {a b : ℝ} (_hab : a < b) {N : ℕ} (hN : 0 < N)
    {j : ℕ} (hj : j ≤ N) :
    BSpline.clampedUniformKnot (N - 1) 0 a b j =
      uniformGrid a b N ⟨j, Nat.lt_succ_of_le hj⟩ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp [BSpline.clampedUniformKnot_of_le]
  · rcases eq_or_lt_of_le hj with hj_eq | hj_lt
    · have hge : (N - 1) + 1 ≤ j := by omega
      have hfin : (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (N + 1)) = Fin.last N := Fin.ext hj_eq
      rw [BSpline.clampedUniformKnot_of_ge (Nat.zero_le _) a b hge, hfin, uniformGrid_last hN]
    · have hnot_le : ¬ j ≤ 0 := by omega
      have hnot_ge : ¬ (N - 1) + 1 ≤ j := by omega
      have hden : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : N - 1 + 1 = N)
      simp only [BSpline.clampedUniformKnot_def, hnot_le, hnot_ge, ↓reduceIte, Nat.sub_zero,
        uniformGrid_def]
      rw [hden]
      ring

/-- Exact order-1 (`p = 0`) piecewise-constant B-spline approximation bound `[f]_α ((b - a) / N)^α`
on `N` uniform intervals (Theorem 4.9, piecewise-constant case). -/
theorem exists_piecewiseConst_spline_approx_holder {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {C α : ℝ≥0} (_hα0 : 0 < α) (_hα1 : α ≤ 1) (hf : HolderOnWith C α f (Set.Icc a b))
    {N : ℕ} (hN : 0 < N) :
    ∃ wSpl : Fin N → ℝ, ∀ x ∈ Set.Icc a b,
      |f x - ∑ m : Fin N,
        wSpl m *
          BSpline.clampedBasis (BSpline.clampedUniformKnot (N - 1) 0 a b) 0 (N - 1) m.val x| ≤
        (C : ℝ) * ((b - a) / N) ^ (α : ℝ) := by
  let k := BSpline.clampedUniformKnot (N - 1) 0 a b
  have hk_mono : Monotone k := BSpline.monotone_clampedUniformKnot (N - 1) 0 hab.le
  have hk0 : k 0 = a := BSpline.clampedUniformKnot_of_le (N - 1) 0 a b le_rfl
  have hkN : k ((N - 1) + 1) = b := BSpline.clampedUniformKnot_of_ge (Nat.zero_le _) a b le_rfl
  have hk_lt : k 0 < k ((N - 1) + 1) := by simpa [hk0, hkN] using hab
  let wSpl : Fin N → ℝ := fun m ↦ f (uniformGrid a b N m.castSucc)
  refine ⟨wSpl, fun x hx ↦ ?_⟩
  have hstep_eq : ∀ m : Fin N, k (m.val + 1) - k m.val = (b - a) / N := by
    intro m
    dsimp only [k]
    rw [clampedUniformKnot_zero_eq_uniformGrid hab hN (Nat.le_of_lt m.2),
      clampedUniformKnot_zero_eq_uniformGrid hab hN (Nat.succ_le_of_lt m.2)]
    simp only [uniformGrid_def, Nat.cast_succ]
    ring
  rcases eq_or_lt_of_le hx.2 with hxb | hx_lt
  · let mLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hsum : ∑ m : Fin N, wSpl m * BSpline.clampedBasis k 0 (N - 1) m.val b = wSpl mLast := by
      rw [← hkN]
      refine (Finset.sum_eq_single mLast (fun m _ hm ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      · rw [BSpline.clampedBasis_right hk_lt, ite_eq_right (fun h ↦ hm (Fin.ext h)), mul_zero]
      · rw [BSpline.clampedBasis_right hk_lt, ite_eq_left rfl, mul_one]
    rw [hxb, hsum]
    have hm_mem : uniformGrid a b N mLast.castSucc ∈ Set.Icc a b :=
      uniformGrid_mem_Icc hab.le hN mLast.castSucc
    have hdist_le : |b - uniformGrid a b N mLast.castSucc| ≤ (b - a) / N := by
      have hm1 : mLast.val + 1 = N := by dsimp [mLast]; omega
      have hkm : k mLast.val = uniformGrid a b N mLast.castSucc :=
        clampedUniformKnot_zero_eq_uniformGrid hab hN (Nat.le_of_lt mLast.2)
      have hkm1 : k (mLast.val + 1) = b := by
        rw [hm1, ← hkN]; congr 1; omega
      have hdiff := hstep_eq mLast
      rw [hkm, hkm1] at hdiff
      rw [abs_of_nonneg (sub_nonneg.2 hm_mem.2), hdiff]
    have hholder : |f b - f (uniformGrid a b N mLast.castSucc)| ≤
        (C : ℝ) * |b - uniformGrid a b N mLast.castSucc| ^ (α : ℝ) := by
      rw [hxb] at hx
      simpa [Real.dist_eq] using hf.dist_le hx hm_mem
    exact hholder.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hdist_le (NNReal.coe_nonneg α)) C.coe_nonneg)
  · let S : Finset (Fin N) := Finset.univ.filter fun m : Fin N ↦ x < k (m.val + 1)
    have hS : S.Nonempty := by
      refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      have heq : (N - 1) + 1 = N := by omega
      rw [heq, show k N = k ((N - 1) + 1) by congr 1; omega, hkN]
      exact hx_lt
    let m₀ : Fin N := S.min' hS
    have hm₀_lt : x < k (m₀.val + 1) := (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
    have hm₀_le : k m₀.val ≤ x := by
      rcases Nat.eq_zero_or_pos m₀.val with h0 | hpos
      · rw [h0, hk0]; exact hx.1
      · let mPrev : Fin N := ⟨m₀.val - 1, by omega⟩
        have hprev_not : mPrev ∉ S := fun h ↦
          Nat.not_lt_of_ge (Finset.min'_le S mPrev h) (by dsimp [mPrev]; omega)
        rw [Finset.mem_filter] at hprev_not
        push Not at hprev_not
        have hm1 : mPrev.val + 1 = m₀.val := by dsimp [mPrev]; omega
        simpa [hm1] using hprev_not (Finset.mem_univ mPrev)
    have hx_lt_end : x < k ((N - 1) + 1) := by rw [hkN]; exact hx_lt
    have hsum : ∑ m : Fin N, wSpl m * BSpline.clampedBasis k 0 (N - 1) m.val x = wSpl m₀ := by
      refine (Finset.sum_eq_single m₀ (fun m _ hm ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      · rw [BSpline.clampedBasis_eq_basis_of_lt k 0 (N - 1) m.val hx_lt_end,
          BSpline.basis_zero_apply]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm) with hlt | hgt
        · rw [ite_eq_right (fun h ↦ not_lt_of_ge ((hk_mono (Nat.succ_le_of_lt hlt)).trans hm₀_le)
            h.2), mul_zero]
        · rw [ite_eq_right (fun h ↦ not_le_of_gt (hm₀_lt.trans_le (hk_mono hgt)) h.1), mul_zero]
      · rw [BSpline.clampedBasis_eq_basis_of_lt k 0 (N - 1) m₀.val hx_lt_end,
          BSpline.basis_zero_apply, ite_eq_left ⟨hm₀_le, hm₀_lt⟩, mul_one]
    rw [hsum]
    have hm₀_mem : uniformGrid a b N m₀.castSucc ∈ Set.Icc a b :=
      uniformGrid_mem_Icc hab.le hN m₀.castSucc
    have hkm₀ : k m₀.val = uniformGrid a b N m₀.castSucc :=
      clampedUniformKnot_zero_eq_uniformGrid hab hN (Nat.le_of_lt m₀.2)
    have hdist_le : |x - uniformGrid a b N m₀.castSucc| ≤ (b - a) / N := by
      rw [← hkm₀, abs_of_nonneg (sub_nonneg.2 hm₀_le)]
      linarith [hstep_eq m₀]
    have hholder : |f x - f (uniformGrid a b N m₀.castSucc)| ≤
        (C : ℝ) * |x - uniformGrid a b N m₀.castSucc| ^ (α : ℝ) := by
      simpa [Real.dist_eq] using hf.dist_le hx hm₀_mem
    exact hholder.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hdist_le (NNReal.coe_nonneg α)) C.coe_nonneg)

private theorem holderOnWith_abs_sub_rpow {x₀ : ℝ} {α : ℝ≥0} (_hα0 : 0 < α) (hα1 : α ≤ 1)
    (s : Set ℝ) :
    HolderOnWith 1 α (fun x : ℝ ↦ |x - x₀| ^ (α : ℝ)) s := by
  intro x _ y _
  have hα0' : (0 : ℝ) ≤ (α : ℝ) := NNReal.coe_nonneg α
  have hα1' : (α : ℝ) ≤ 1 := NNReal.coe_le_coe.2 hα1
  have htri1 : |x - x₀| ≤ |x - y| + |y - x₀| := by
    simpa [sub_add_sub_cancel] using abs_add_le (x - y) (y - x₀)
  have htri2 : |y - x₀| ≤ |x - y| + |x - x₀| := by
    rw [abs_sub_comm x y]
    simpa [sub_add_sub_cancel] using abs_add_le (y - x) (x - x₀)
  have h1 : |x - x₀| ^ (α : ℝ) - |y - x₀| ^ (α : ℝ) ≤ |x - y| ^ (α : ℝ) := by
    have hp := (Real.rpow_le_rpow (abs_nonneg _) htri1 hα0').trans
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hα0' hα1')
    linarith
  have h2 : |y - x₀| ^ (α : ℝ) - |x - x₀| ^ (α : ℝ) ≤ |x - y| ^ (α : ℝ) := by
    have hp := (Real.rpow_le_rpow (abs_nonneg _) htri2 hα0').trans
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hα0' hα1')
    linarith
  have habs : |(|x - x₀| ^ (α : ℝ)) - |y - x₀| ^ (α : ℝ)| ≤ |x - y| ^ (α : ℝ) :=
    abs_le.2 ⟨by linarith, h1⟩
  dsimp only
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_one, one_mul,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (x - y)) hα0']
  exact ENNReal.ofReal_le_ofReal habs

private theorem iteratedDeriv_rpow_of_pos {α : ℝ} :
    ∀ (m : ℕ) {t : ℝ}, 0 < t →
      iteratedDeriv m (fun x : ℝ ↦ x ^ α) t =
        (∏ j ∈ Finset.range m, (α - (j : ℝ))) * t ^ (α - (m : ℝ))
  | 0, t, _ => by simp
  | m + 1, t, ht => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun x : ℝ ↦ x ^ α) =ᶠ[nhds t]
        fun x : ℝ ↦ (∏ j ∈ Finset.range m, (α - (j : ℝ))) * x ^ (α - (m : ℝ)) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun x hx ↦ iteratedDeriv_rpow_of_pos m hx
    rw [hev.deriv_eq]
    have hderiv : HasDerivAt
        (fun x : ℝ ↦ (∏ j ∈ Finset.range m, (α - (j : ℝ))) * x ^ (α - (m : ℝ)))
        ((∏ j ∈ Finset.range m, (α - (j : ℝ))) * ((α - (m : ℝ)) * t ^ (α - (m : ℝ) - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul _
    rw [hderiv.deriv, Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    have hexp : α - ((m : ℝ) + 1) = α - (m : ℝ) - 1 := by ring
    rw [hexp]; ring

private theorem exists_iteratedDeriv_eq_zero_of_zeros :
    ∀ {m : ℕ} (_hm : 1 ≤ m) {E : ℝ → ℝ} {t : Fin (m + 1) → ℝ},
      StrictMono t → ContDiffOn ℝ m E (Set.Icc (t 0) (t (Fin.last m))) →
      (∀ r : Fin (m + 1), E (t r) = 0) →
      ∃ ξ ∈ Set.Ioo (t 0) (t (Fin.last m)), iteratedDeriv m E ξ = 0
  | 0, hm, _, _, _, _, _ => by omega
  | 1, _, E, t, ht, hE, hzero => by
    have h01 : t 0 < t 1 := ht (by decide : (0 : Fin 2) < 1)
    obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_zero h01 hE.continuousOn
      (by rw [hzero 0, hzero 1])
    exact ⟨ξ, hξ, by simpa [iteratedDeriv_one] using hd⟩
  | m + 2, _, E, t, ht, hE, hzero => by
    have hstep : ∀ r : Fin (m + 2),
        ∃ s ∈ Set.Ioo (t r.castSucc) (t r.succ), deriv E s = 0 := by
      intro r
      have hsub : Set.Icc (t r.castSucc) (t r.succ) ⊆ Set.Icc (t 0) (t (Fin.last (m + 2))) :=
        Set.Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
      exact exists_deriv_eq_zero (ht r.castSucc_lt_succ) (hE.continuousOn.mono hsub)
        (by rw [hzero r.castSucc, hzero r.succ])
    choose s hs_mem hs_zero using hstep
    have hs_mono : StrictMono s := by
      intro r₁ r₂ hr
      have hle : r₁.succ ≤ r₂.castSucc := Fin.succ_le_castSucc_iff.2 hr
      exact (hs_mem r₁).2.trans_le ((ht.monotone hle).trans (hs_mem r₂).1.le)
    have h0_lt : t 0 < s 0 := (hs_mem 0).1
    have hlast_lt : s (Fin.last (m + 1)) < t (Fin.last (m + 2)) :=
      (hs_mem (Fin.last (m + 1))).2
    have hderiv_cd : ContDiffOn ℝ (m + 1) (deriv E)
        (Set.Icc (s 0) (s (Fin.last (m + 1)))) := by
      have ho : ContDiffOn ℝ (m + 1) (deriv E) (Set.Ioo (t 0) (t (Fin.last (m + 2)))) :=
        ((hE.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo le_rfl)
      exact ho.mono (Set.Icc_subset_Ioo h0_lt hlast_lt)
    obtain ⟨ξ, hξ, hd⟩ := exists_iteratedDeriv_eq_zero_of_zeros
      (Nat.succ_le_succ (Nat.zero_le m)) hs_mono hderiv_cd hs_zero
    refine ⟨ξ, ⟨h0_lt.trans hξ.1, hξ.2.trans hlast_lt⟩, ?_⟩
    rw [iteratedDeriv_succ']
    exact hd

private theorem polynomial_contDiff (P : Polynomial ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x : ℝ ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun x : ℝ ↦ (p + q).eval x) = fun x : ℝ ↦ p.eval x + q.eval x :=
      funext fun x ↦ Polynomial.eval_add
    rw [heq]
    exact hp.add hq
  | monomial n a =>
    have heq : (fun x : ℝ ↦ (Polynomial.monomial n a).eval x) = fun x : ℝ ↦ a * x ^ n :=
      funext fun x ↦ Polynomial.eval_monomial
    rw [heq]
    exact contDiff_const.mul (contDiff_id.pow n)

private theorem iteratedDeriv_monomial_of_lt :
    ∀ {m k : ℕ}, m < k → ∀ (a x : ℝ), iteratedDeriv k (fun t : ℝ ↦ a * t ^ m) x = 0
  | 0, 0, hmk, _, _ => by omega
  | 0, k + 1, _, a, _ => by
    rw [iteratedDeriv_succ']
    simp
  | m + 1, 0, hmk, _, _ => by omega
  | m + 1, k + 1, hmk, a, x => by
    rw [iteratedDeriv_succ']
    have hd : deriv (fun t : ℝ ↦ a * t ^ (m + 1)) =
        fun t : ℝ ↦ (a * ((m + 1 : ℕ) : ℝ)) * t ^ m := by
      funext t
      have h1 : HasDerivAt (fun s : ℝ ↦ a * s ^ (m + 1))
          (a * (((m + 1 : ℕ) : ℝ) * t ^ m)) t := by
        simpa using ((hasDerivAt_id t).fun_pow (m + 1)).const_mul a
      rw [h1.deriv, mul_assoc]
    rw [hd]
    exact iteratedDeriv_monomial_of_lt (by omega) _ x

private theorem polynomial_iteratedDeriv_eq_zero_of_natDegree_lt {P : Polynomial ℝ} {k : ℕ}
    (hPk : P.natDegree < k) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ P.eval t) x = 0 := by
  have hsum : ∀ s : Finset ℕ, (∀ i ∈ s, i < k) →
      iteratedDeriv k (fun t : ℝ ↦ ∑ i ∈ s, P.coeff i * t ^ i) x = 0 := by
    classical
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · have hzero : (fun _ : ℝ ↦ (0 : ℝ)) = fun t : ℝ ↦ 0 * t ^ 0 := funext fun _ ↦ by ring
        rw [hzero]
        exact iteratedDeriv_monomial_of_lt hk_pos 0 x
    | insert a s ha ih =>
      have ha_lt : a < k := hs a (Finset.mem_insert_self a s)
      have hs_lt : ∀ i ∈ s, i < k := fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, P.coeff i * t ^ i) =
          fun t : ℝ ↦ P.coeff a * t ^ a + ∑ i ∈ s, P.coeff i * t ^ i :=
        funext fun t ↦ Finset.sum_insert ha
      have hcd1 : ContDiff ℝ k (fun t : ℝ ↦ P.coeff a * t ^ a) :=
        contDiff_const.mul (contDiff_id.pow a)
      have hcd2 : ContDiff ℝ k (fun t : ℝ ↦ ∑ i ∈ s, P.coeff i * t ^ i) := by
        have hpoly : (fun t : ℝ ↦ ∑ i ∈ s, P.coeff i * t ^ i) =
            fun t : ℝ ↦ (∑ i ∈ s, Polynomial.monomial i (P.coeff i)).eval t :=
          funext fun t ↦ by simp [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
        rw [hpoly]
        exact polynomial_contDiff _ _
      rw [heq, iteratedDeriv_fun_add hcd1.contDiffAt hcd2.contDiffAt,
        iteratedDeriv_monomial_of_lt ha_lt _ x, ih hs_lt, add_zero]
  have hP_eq : (fun t : ℝ ↦ P.eval t) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range k, P.coeff i * t ^ i := by
    funext t
    nth_rw 1 [Polynomial.as_sum_range' P k hPk]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_monomial]
  rw [hP_eq]
  exact hsum (Finset.range k) fun i hi ↦ Finset.mem_range.1 hi

private theorem lagrange_basis_coeff_top {n : ℕ} {τ : Fin (n + 1) → ℝ} (r : Fin (n + 1)) :
    (Lagrange.basis Finset.univ τ r).coeff n =
      ∏ j ∈ Finset.univ.erase r, (τ r - τ j)⁻¹ := by
  let w : ℝ := ∏ j ∈ Finset.univ.erase r, (τ r - τ j)⁻¹
  let M : Polynomial ℝ := ∏ j ∈ Finset.univ.erase r, (Polynomial.X - Polynomial.C (τ j))
  have hbasis : Lagrange.basis Finset.univ τ r = Polynomial.C w * M := by
    dsimp only [Lagrange.basis, Lagrange.basisDivisor, w, M]
    rw [Finset.prod_mul_distrib, map_prod]
  have hM_monic : M.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (τ j)
  have hM_deg : M.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (τ j)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ r)]
  have hcoeff : M.coeff n = 1 := by
    rw [← hM_deg, Polynomial.coeff_natDegree, hM_monic.leadingCoeff]
  rw [hbasis, Polynomial.coeff_C_mul, hcoeff, mul_one]

private theorem exists_rpow_sub_poly_lower_bound (p : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : Polynomial ℝ, Q.natDegree ≤ p →
      ∃ τ ∈ Set.Ioo (0 : ℝ) (1 / 2), c ≤ |τ ^ α - Q.eval τ| := by
  let τ : Fin (p + 2) → ℝ := fun r ↦ ((r.val + 1 : ℕ) : ℝ) / ((2 * (p + 2) + 1 : ℕ) : ℝ)
  have hden_pos : (0 : ℝ) < ((2 * (p + 2) + 1 : ℕ) : ℝ) := by positivity
  have hτ_pos : ∀ r : Fin (p + 2), 0 < τ r := fun r ↦ div_pos (by positivity) hden_pos
  have hτ_lt : ∀ r : Fin (p + 2), τ r < 1 / 2 := by
    intro r
    dsimp only [τ]
    rw [div_lt_div_iff₀ hden_pos zero_lt_two]
    exact_mod_cast (by omega : (r.val + 1) * 2 < 1 * (2 * (p + 2) + 1))
  have hτ_mono : StrictMono τ := by
    intro r₁ r₂ hr
    dsimp only [τ]
    refine div_lt_div_of_pos_right ?_ hden_pos
    exact_mod_cast (by omega : r₁.val + 1 < r₂.val + 1)
  let w : Fin (p + 2) → ℝ := fun r ↦ ∏ j ∈ Finset.univ.erase r, (τ r - τ j)⁻¹
  have hw0_ne : w 0 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j hj ↦ inv_ne_zero ?_
    exact sub_ne_zero.2 (hτ_mono.injective.ne (Finset.ne_of_mem_erase hj).symm)
  have hW_pos : 0 < ∑ r : Fin (p + 2), |w r| :=
    Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨0, Finset.mem_univ _, abs_pos.2 hw0_ne⟩
  let L : Polynomial ℝ := Lagrange.interpolate Finset.univ τ (fun r ↦ (τ r) ^ α)
  let D : ℝ := ∑ r : Fin (p + 2), w r * (τ r) ^ α
  have hL_coeff : L.coeff (p + 1) = D := by
    dsimp only [L, D]
    rw [Lagrange.interpolate_apply]
    change Polynomial.lcoeff ℝ (p + 1) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change (Polynomial.C ((τ r) ^ α) * Lagrange.basis Finset.univ τ r).coeff (p + 1) = _
    rw [Polynomial.coeff_C_mul, lagrange_basis_coeff_top r, mul_comm]
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hL_deg_le : L.natDegree ≤ p + 1 := by
      have hd := @Lagrange.degree_interpolate_le ℝ _ _ _ Finset.univ τ (fun r ↦ (τ r) ^ α)
        hτ_mono.injective.injOn
      rw [Finset.card_univ, Fintype.card_fin] at hd
      exact Polynomial.natDegree_le_of_degree_le hd
    have hL_deg_p : L.natDegree ≤ p := by
      rcases lt_or_eq_of_le hL_deg_le with hlt | heq
      · omega
      · exfalso
        have hlc : L.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, heq, hL_coeff, hD0]
        have hL0 : L = 0 := Polynomial.leadingCoeff_eq_zero.1 hlc
        rw [hL0, Polynomial.natDegree_zero] at heq
        omega
    let E : ℝ → ℝ := fun t ↦ t ^ α - L.eval t
    have hE_cd : ContDiffOn ℝ (p + 1) E (Set.Icc (τ 0) (τ (Fin.last (p + 1)))) := by
      have hrpow_cd : ContDiffOn ℝ (p + 1) (fun t : ℝ ↦ t ^ α)
          (Set.Icc (τ 0) (τ (Fin.last (p + 1)))) := fun t ht ↦
        (Real.contDiffAt_rpow_const
          (Or.inl (ne_of_gt ((hτ_pos 0).trans_le ht.1)))).contDiffWithinAt
      exact hrpow_cd.sub (polynomial_contDiff L _).contDiffOn
    have hE_zero : ∀ r : Fin (p + 2), E (τ r) = 0 := by
      intro r
      dsimp only [E, L]
      rw [Lagrange.eval_interpolate_at_node _ hτ_mono.injective.injOn (Finset.mem_univ r), sub_self]
    obtain ⟨ξ, hξ, hd_zero⟩ := exists_iteratedDeriv_eq_zero_of_zeros
      (Nat.succ_le_succ (Nat.zero_le p)) hτ_mono hE_cd hE_zero
    have hξ_pos : 0 < ξ := (hτ_pos 0).trans hξ.1
    have hpoly_deriv : iteratedDeriv (p + 1) (fun t : ℝ ↦ L.eval t) ξ = 0 :=
      polynomial_iteratedDeriv_eq_zero_of_natDegree_lt (by omega) ξ
    have hsub_deriv : iteratedDeriv (p + 1) E ξ =
        iteratedDeriv (p + 1) (fun t : ℝ ↦ t ^ α) ξ -
          iteratedDeriv (p + 1) (fun t : ℝ ↦ L.eval t) ξ :=
      iteratedDeriv_fun_sub (Real.contDiffAt_rpow_const (Or.inl hξ_pos.ne'))
        (polynomial_contDiff L _).contDiffAt
    rw [hsub_deriv, hpoly_deriv, sub_zero, iteratedDeriv_rpow_of_pos (p + 1) hξ_pos] at hd_zero
    have hprod_ne : (∏ j ∈ Finset.range (p + 1), (α - (j : ℝ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun j _ ↦ ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using hα0.ne'
      · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith
    have hrpow_ne : ξ ^ (α - ((p + 1 : ℕ) : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hξ_pos _).ne'
    exact mul_ne_zero hprod_ne hrpow_ne hd_zero
  refine ⟨|D| / ∑ r : Fin (p + 2), |w r|, div_pos (abs_pos.2 hD_ne) hW_pos, fun Q hQ ↦ ?_⟩
  have hQ_ann : ∑ r : Fin (p + 2), w r * Q.eval (τ r) = 0 := by
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simp
    · have hdeg_lt : Q.degree < ((Finset.univ : Finset (Fin (p + 2))).card : WithBot ℕ) := by
        rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_eq_natDegree hQ0]
        exact Nat.cast_lt.2 (by omega)
      have hinterp := Lagrange.eq_interpolate hτ_mono.injective.injOn hdeg_lt
      have hcoeff0 : Q.coeff (p + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hcoeff_rhs : (Lagrange.interpolate Finset.univ τ fun r ↦ Q.eval (τ r)).coeff (p + 1) =
          ∑ r : Fin (p + 2), w r * Q.eval (τ r) := by
        rw [Lagrange.interpolate_apply]
        change Polynomial.lcoeff ℝ (p + 1) _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change (Polynomial.C (Q.eval (τ r)) * Lagrange.basis Finset.univ τ r).coeff (p + 1) = _
        rw [Polynomial.coeff_C_mul, lagrange_basis_coeff_top r, mul_comm]
      rw [← hcoeff_rhs, ← hinterp, hcoeff0]
  have hD_diff : D = ∑ r : Fin (p + 2), w r * ((τ r) ^ α - Q.eval (τ r)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hQ_ann, sub_zero, D]
  let S : Finset (Fin (p + 2)) := Finset.univ
  have hS : S.Nonempty := ⟨0, Finset.mem_univ _⟩
  let err : Fin (p + 2) → ℝ := fun r ↦ |(τ r) ^ α - Q.eval (τ r)|
  obtain ⟨rMax, _, hrMax⟩ := Finset.exists_max_image S err hS
  have hD_le : |D| ≤ (∑ r : Fin (p + 2), |w r|) * err rMax := by
    calc |D| = |∑ r : Fin (p + 2), w r * ((τ r) ^ α - Q.eval (τ r))| := by rw [hD_diff]
      _ ≤ ∑ r : Fin (p + 2), |w r * ((τ r) ^ α - Q.eval (τ r))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin (p + 2), |w r| * err r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [abs_mul]
      _ ≤ ∑ r : Fin (p + 2), |w r| * err rMax :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hrMax r hr) (abs_nonneg _)
      _ = (∑ r : Fin (p + 2), |w r|) * err rMax := by rw [← Finset.sum_mul]
  refine ⟨τ rMax, ⟨hτ_pos rMax, hτ_lt rMax⟩, ?_⟩
  rw [div_le_iff₀ hW_pos, mul_comm]
  exact hD_le

private theorem clampedUniformKnot_free_around_midpoint {a b : ℝ} (hab : a < b) {p n : ℕ}
    (_hpn : p ≤ n) :
    let xStar : ℝ := a + (b - a) / 2
    let h : ℝ := (b - a) / ((n - p + 1 : ℕ) : ℝ)
    ∀ j : ℕ, BSpline.clampedUniformKnot n p a b j ≤ xStar ∨
      xStar + h / 2 ≤ BSpline.clampedUniformKnot n p a b j := by
  intro xStar h j
  let M : ℕ := n - p + 1
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hh_pos : 0 < h := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hM_pos)
  let r₀ : ℕ := M / 2
  have hxStar_ge : a + (r₀ : ℝ) * h ≤ xStar := by
    have h2r : (2 * r₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.mul_div_le M 2
    dsimp only [xStar, h, M]
    have hmul : (r₀ : ℝ) * ((b - a) / (M : ℝ)) ≤ (b - a) / 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have h1 : (r₀ : ℝ) * (M : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [le_div_iff₀ zero_lt_two, mul_comm, ← mul_assoc, mul_inv_le_iff₀ (Nat.cast_pos.2 hM_pos)]
        linarith
      nlinarith [sub_pos.2 hab]
    linarith
  have hxStar_add_le : xStar + h / 2 ≤ a + ((r₀ + 1 : ℕ) : ℝ) * h := by
    have hM_le : (M : ℝ) ≤ (2 * r₀ + 1 : ℝ) := by
      have hnat : M ≤ 2 * (M / 2) + 1 := by omega
      exact_mod_cast hnat
    have hM_pos' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
    have hcoeff : (1 / 2 : ℝ) + (M : ℝ)⁻¹ * (1 / 2) ≤ ((r₀ : ℝ) + 1) * (M : ℝ)⁻¹ := by
      have hmul : (M : ℝ) * ((1 / 2 : ℝ) + (M : ℝ)⁻¹ * (1 / 2)) ≤
          (M : ℝ) * (((r₀ : ℝ) + 1) * (M : ℝ)⁻¹) := by
        have hcancel1 : (M : ℝ) * ((M : ℝ)⁻¹ * (1 / 2)) = 1 / 2 := by
          rw [← mul_assoc, mul_inv_cancel₀ hM_pos'.ne', one_mul]
        have hcancel2 : (M : ℝ) * (((r₀ : ℝ) + 1) * (M : ℝ)⁻¹) = (r₀ : ℝ) + 1 := by
          rw [mul_comm ((r₀ : ℝ) + 1), ← mul_assoc, mul_inv_cancel₀ hM_pos'.ne', one_mul]
        linarith
      exact le_of_mul_le_mul_left hmul hM_pos'
    dsimp only [xStar, h, M] at hcoeff ⊢
    push_cast at hcoeff ⊢
    norm_num at hcoeff ⊢
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    nlinarith [sub_pos.2 hab]
  simp only [BSpline.clampedUniformKnot_def]
  split_ifs with h1 h2
  · left
    exact (by linarith [mul_nonneg (Nat.cast_nonneg r₀) hh_pos.le] : a ≤ a + (r₀ : ℝ) * h).trans
      hxStar_ge
  · right
    refine hxStar_add_le.trans ?_
    have hleM : ((r₀ + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : r₀ + 1 ≤ M)
    have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.2 hM_pos).ne'
    dsimp only [h, M]
    have hmul : ((r₀ + 1 : ℕ) : ℝ) * ((b - a) / (M : ℝ)) ≤ b - a := by
      calc ((r₀ + 1 : ℕ) : ℝ) * ((b - a) / (M : ℝ))
          ≤ (M : ℝ) * ((b - a) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right hleM (div_nonneg (sub_nonneg.2 hab.le) (Nat.cast_nonneg M))
        _ = b - a := mul_div_cancel₀ _ hM_ne
    linarith
  · rcases le_or_gt (j - p) r₀ with hle | hgt
    · left
      refine le_trans ?_ hxStar_ge
      have hcast : ((j - p : ℕ) : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hle
      dsimp only [h, M]
      have hrew : ((j - p : ℕ) : ℝ) / ((n - p + 1 : ℕ) : ℝ) * (b - a) =
          ((j - p : ℕ) : ℝ) * ((b - a) / ((n - p + 1 : ℕ) : ℝ)) := by ring
      rw [hrew]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hcast hh_pos.le) a
    · right
      refine hxStar_add_le.trans ?_
      have hcast : ((r₀ + 1 : ℕ) : ℝ) ≤ ((j - p : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : r₀ + 1 ≤ j - p)
      dsimp only [h, M]
      have hrew : ((j - p : ℕ) : ℝ) / ((n - p + 1 : ℕ) : ℝ) * (b - a) =
          ((j - p : ℕ) : ℝ) * ((b - a) / ((n - p + 1 : ℕ) : ℝ)) := by ring
      rw [hrew]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hcast hh_pos.le) a

/-- Sharpness lower bound for B-spline approximation of Hölder functions across all spline
orders `k = p + 1 ≥ 1`: for the midpoint cusp `f(x) = |x - (a + b)/2|^α` (`0 < α < 1`), no
clamped uniform spline of any degree `p` achieves a rate better than `c * h^α`
(Theorem 4.9, sharpness). -/
theorem exists_holder_cusp_spline_lower_bound {a b : ℝ} (hab : a < b)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (p : ℕ) :
    let f : ℝ → ℝ := fun x ↦ |x - (a + (b - a) / 2)| ^ (α : ℝ)
    ∃ c : ℝ, 0 < c ∧ HolderOnWith 1 α f (Set.Icc a b) ∧
      ∀ {n : ℕ}, p ≤ n →
        let h : ℝ := (b - a) / ((n - p + 1 : ℕ) : ℝ)
        ∀ wSpl : Fin (n + 1) → ℝ,
          ∃ x ∈ Set.Icc a b,
            c * h ^ (α : ℝ) ≤
              |f x - ∑ m : Fin (n + 1),
                wSpl m *
                  BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n m.val x| := by
  intro f
  obtain ⟨c, hc_pos, hc_poly⟩ := exists_rpow_sub_poly_lower_bound p
    (NNReal.coe_pos.2 hα0) (NNReal.coe_lt_coe.2 hα1)
  refine ⟨c, hc_pos, holderOnWith_abs_sub_rpow hα0 hα1.le _, fun {n} hpn wSpl ↦ ?_⟩
  let h : ℝ := (b - a) / ((n - p + 1 : ℕ) : ℝ)
  change ∃ x ∈ Set.Icc a b,
    c * h ^ (α : ℝ) ≤
      |f x - ∑ m : Fin (n + 1),
        wSpl m * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n m.val x|
  let xStar : ℝ := a + (b - a) / 2
  let k := BSpline.clampedUniformKnot n p a b
  have hh_pos : 0 < h := by
    dsimp only [h]; positivity
  have hfree : ∀ j, k j ≤ xStar ∨ xStar + h / 2 ≤ k j :=
    clampedUniformKnot_free_around_midpoint hab hpn
  have hM_ge : (1 : ℝ) ≤ ((n - p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - p + 1)
  have hh_le : h ≤ b - a := by
    dsimp only [h]
    exact div_le_self (sub_nonneg.2 hab.le) hM_ge
  have htop_le : xStar + h / 2 ≤ b := by
    dsimp only [xStar]; linarith
  have hcell_sub : Set.Ioo xStar (xStar + h / 2) ⊆ Set.Icc a b := by
    intro x hx
    have hx_gt_a : a < x := by
      have ha_lt : a < xStar := by dsimp only [xStar]; linarith [sub_pos.2 hab]
      exact ha_lt.trans hx.1
    exact ⟨hx_gt_a.le, hx.2.le.trans htop_le⟩
  have hkn1 : k (n + 1) = b := BSpline.clampedUniformKnot_of_ge hpn a b le_rfl
  let P : Polynomial ℝ := ∑ m : Fin (n + 1),
    Polynomial.C (wSpl m) * BSpline.basisPoly k xStar (xStar + h / 2) p m.val
  have hP_deg : P.natDegree ≤ p := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le p, fun m _ ↦ ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans (BSpline.natDegree_basisPoly_le _ _ _ _ _)
  have hP_eq : ∀ x ∈ Set.Ioo xStar (xStar + h / 2),
      ∑ m : Fin (n + 1), wSpl m * BSpline.clampedBasis k p n m.val x = P.eval x := by
    intro x hx
    have hx_lt_b : x < k (n + 1) := by
      rw [hkn1]
      exact hx.2.trans_le htop_le
    dsimp only [P]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [BSpline.clampedBasis_eq_basis_of_lt k p n m.val hx_lt_b,
      BSpline.basis_eq_eval_basisPoly hfree p m.val hx, Polynomial.eval_mul, Polynomial.eval_C]
  let Q : Polynomial ℝ := Polynomial.C ((h ^ (α : ℝ))⁻¹) *
    P.comp (Polynomial.C xStar + Polynomial.C h * Polynomial.X)
  have hQ_deg : Q.natDegree ≤ p := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_comp_le).trans ?_
    have hlin_deg : (Polynomial.C xStar + Polynomial.C h * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left P.natDegree hlin_deg).trans (by simpa using hP_deg)
  obtain ⟨τ, hτ, hc_tau⟩ := hc_poly Q hQ_deg
  let x : ℝ := xStar + τ * h
  have hx_mem_Ioo : x ∈ Set.Ioo xStar (xStar + h / 2) := by
    refine ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  refine ⟨x, hcell_sub hx_mem_Ioo, ?_⟩
  rw [hP_eq x hx_mem_Ioo]
  have hh_rpow_pos : 0 < h ^ (α : ℝ) := Real.rpow_pos_of_pos hh_pos _
  have hfx : f x = (τ ^ (α : ℝ)) * (h ^ (α : ℝ)) := by
    dsimp only [f, x]
    rw [add_sub_cancel_left, abs_of_pos (mul_pos hτ.1 hh_pos),
      Real.mul_rpow hτ.1.le hh_pos.le]
  have hPx : P.eval x = Q.eval τ * (h ^ (α : ℝ)) := by
    dsimp only [Q, x]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X,
      mul_comm h τ, mul_comm ((h ^ (α : ℝ))⁻¹), inv_mul_cancel_right₀ hh_rpow_pos.ne']
  rw [hfx, hPx, ← sub_mul, abs_mul, abs_of_pos hh_rpow_pos]
  exact mul_le_mul_of_nonneg_right hc_tau hh_rpow_pos.le

end HolderApproximationRates

section SelfAffineRepresentation

/-- Exact representation of any self-affine fractal interpolation target `f*` on `N` uniform
intervals by a Pure FI-KAN edge with `wBase = 0`, `wScale = 1`, matching contraction parameters
`d = d₀`, and interpolation ordinates `wFrac j = f*(x_j)` (Theorem 4.10). -/
theorem fif_exact_representation_selfAffine {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y₀ : Fin (N + 1) → ℝ) (d₀ : Fin N → ℝ) (hd₀ : ∀ i, |d₀ i| < 1) :
    let fTarget := fif hab hN y₀ d₀ hd₀
    let wFrac : Fin (N + 1) → ℝ :=
      fun j ↦ fTarget ⟨uniformGrid a b N j, uniformGrid_mem_Icc hab.le hN j⟩
    ∀ x : Set.Icc a b, pureFIKANEdge hab hN 0 1 wFrac d₀ hd₀ x = fTarget x := by
  intro fTarget wFrac x
  have hw_eq : wFrac = y₀ := funext fun j ↦ fif_apply_grid hab hN y₀ d₀ hd₀ j
  rw [pureFIKANEdge_interp_eq, hw_eq]

end SelfAffineRepresentation

section HybridApproximationBounds

private def clampedExtBasis (k : ℕ → ℝ) (b : ℝ) (d n i : ℕ) (x : ℝ) : ℝ :=
  if x = b then (if i = n then 1 else 0) else BSpline.basis k d i x

private theorem continuousOn_clampedExtBasis_one {a b : ℝ} (hab : a < b) {q n : ℕ}
    (hqn : q + 1 ≤ n) (i : ℕ) :
    ContinuousOn (clampedExtBasis (BSpline.clampedUniformKnot n (q + 1) a b) b 1 n i)
      (Set.Icc a b) := by
  let k := BSpline.clampedUniformKnot n (q + 1) a b
  have hk_mono : Monotone k := BSpline.monotone_clampedUniformKnot n (q + 1) hab.le
  have hka : ∀ j ≤ q + 1, k j = a := fun j hj ↦ BSpline.clampedUniformKnot_of_le n (q + 1) a b hj
  have hkb : ∀ j, n + 1 ≤ j → k j = b := fun j hj ↦ BSpline.clampedUniformKnot_of_ge hqn a b hj
  have hk_strict : ∀ {u v : ℕ}, q + 1 ≤ u → u < v → v ≤ n + 1 → k u < k v := by
    intro u v hu huv hv
    have hsub := BSpline.clampedUniformKnot_sub hqn a b u v
    have hmin1 : min v (n + 1) - min v (q + 1) = v - (q + 1) := by omega
    have hmin2 : min u (n + 1) - min u (q + 1) = u - (q + 1) := by omega
    rw [hmin1, hmin2] at hsub
    have hpos : 0 < (((v - (q + 1) : ℕ) : ℝ) - ((u - (q + 1) : ℕ) : ℝ)) *
        ((b - a) / ((n - (q + 1) + 1 : ℕ) : ℝ)) := by
      refine mul_pos (sub_pos.2 ?_) (div_pos (sub_pos.2 hab) (by positivity))
      exact_mod_cast (by omega : u - (q + 1) < v - (q + 1))
    dsimp only [k]; linarith
  by_cases hi_lt_q : i < q
  · have hzero : Set.EqOn (clampedExtBasis k b 1 n i) (fun _ ↦ 0) (Set.Icc a b) := by
      intro x _
      dsimp only [clampedExtBasis]
      by_cases hxb : x = b
      · rw [ite_eq_left hxb, ite_eq_right (by omega)]
      · rw [ite_eq_right hxb]
        exact BSpline.basis_eq_zero_of_eq hk_mono
          (by rw [hka i (by omega), hka (i + 2) (by omega)]) x
    exact continuousOn_const.congr hzero
  · by_cases hi_eq_q : i = q
    · have hkq : k i = a := hka i (by omega)
      have hkq1 : k (i + 1) = a := hka (i + 1) (by omega)
      have hlt_q2 : a < k (i + 2) := by
        rw [← hkq1]; exact hk_strict (by omega) (by omega) (by omega)
      have hle_q2_b : k (i + 2) ≤ b := by
        rw [← hkb (n + 1) le_rfl]; exact hk_mono (by omega)
      have hformula : Set.EqOn (clampedExtBasis k b 1 n i)
          (fun x ↦ max 0 ((k (i + 2) - x) / (k (i + 2) - a))) (Set.Icc a b) := by
        intro x hx
        dsimp only [clampedExtBasis]
        by_cases hxb : x = b
        · rw [ite_eq_left hxb, ite_eq_right (by omega), hxb]
          symm
          exact max_eq_left
            (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle_q2_b) (sub_pos.2 hlt_q2).le)
        · rw [ite_eq_right hxb, BSpline.basis_succ_apply, ite_eq_left (by rw [hkq, hkq1]), zero_add,
            ite_eq_right (by rw [hkq1]; exact ne_of_gt hlt_q2),
            BSpline.basis_zero_apply, hkq1]
          by_cases hx_lt : x < k (i + 2)
          · rw [ite_eq_left ⟨hx.1, hx_lt⟩, mul_one]
            symm
            exact max_eq_right (div_nonneg (sub_nonneg.2 hx_lt.le) (sub_pos.2 hlt_q2).le)
          · rw [ite_eq_right (fun h ↦ hx_lt h.2), mul_zero]
            symm
            exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 hx_lt))
              (sub_pos.2 hlt_q2).le)
      have hcont : Continuous (fun x : ℝ ↦ max 0 ((k (i + 2) - x) / (k (i + 2) - a))) :=
        continuous_const.max ((continuous_const.sub continuous_id).div_const _)
      exact hcont.continuousOn.congr hformula
    · by_cases hi_lt_n : i < n
      · have hki1 : k i < k (i + 1) := hk_strict (by omega) (by omega) (by omega)
        have hki2 : k (i + 1) < k (i + 2) := hk_strict (by omega) (by omega) (by omega)
        have hki2_b : k (i + 2) ≤ b := by
          rw [← hkb (n + 1) le_rfl]; exact hk_mono (by omega)
        have hformula : Set.EqOn (clampedExtBasis k b 1 n i)
            (fun x ↦ min (max 0 ((x - k i) / (k (i + 1) - k i)))
              (max 0 ((k (i + 2) - x) / (k (i + 2) - k (i + 1))))) (Set.Icc a b) := by
          intro x _
          dsimp only [clampedExtBasis]
          by_cases hxb : x = b
          · rw [ite_eq_left hxb, ite_eq_right hi_lt_n.ne, hxb]
            symm
            rw [min_eq_right]
            · exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
                (sub_nonpos.2 hki2_b) (sub_pos.2 hki2).le)
            · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg
                (sub_nonpos.2 hki2_b) (sub_pos.2 hki2).le)]
              exact le_max_left _ _
          · rw [ite_eq_right hxb, BSpline.basis_succ_apply, Nat.add_zero,
              ite_eq_right (ne_of_gt hki1), ite_eq_right (ne_of_gt hki2),
              BSpline.basis_zero_apply, BSpline.basis_zero_apply]
            by_cases h1 : k i ≤ x ∧ x < k (i + 1)
            · have h2 : ¬ (k (i + 1) ≤ x ∧ x < k (i + 2)) := fun h ↦ not_lt_of_ge h.1 h1.2
              rw [ite_eq_left h1, ite_eq_right h2, mul_one, mul_zero, add_zero]
              have hleft_nn : 0 ≤ (x - k i) / (k (i + 1) - k i) :=
                div_nonneg (sub_nonneg.2 h1.1) (sub_pos.2 hki1).le
              have hleft_le1 : (x - k i) / (k (i + 1) - k i) ≤ 1 :=
                (div_le_one (sub_pos.2 hki1)).2 (by linarith [h1.2])
              have hright_ge1 : 1 ≤ (k (i + 2) - x) / (k (i + 2) - k (i + 1)) :=
                (one_le_div (sub_pos.2 hki2)).2 (by linarith [h1.2])
              rw [max_eq_right hleft_nn, max_eq_right (zero_le_one.trans hright_ge1),
                min_eq_left (hleft_le1.trans hright_ge1)]
            · by_cases h2 : k (i + 1) ≤ x ∧ x < k (i + 2)
              · rw [ite_eq_right h1, ite_eq_left h2, mul_zero, zero_add, mul_one]
                have hright_nn : 0 ≤ (k (i + 2) - x) / (k (i + 2) - k (i + 1)) :=
                  div_nonneg (sub_nonneg.2 h2.2.le) (sub_pos.2 hki2).le
                have hright_le1 : (k (i + 2) - x) / (k (i + 2) - k (i + 1)) ≤ 1 :=
                  (div_le_one (sub_pos.2 hki2)).2 (by linarith [h2.1])
                have hleft_ge1 : 1 ≤ (x - k i) / (k (i + 1) - k i) :=
                  (one_le_div (sub_pos.2 hki1)).2 (by linarith [h2.1])
                rw [max_eq_right hright_nn, max_eq_right (zero_le_one.trans hleft_ge1),
                  min_eq_right (hright_le1.trans hleft_ge1)]
              · rw [ite_eq_right h1, ite_eq_right h2, mul_zero, mul_zero, add_zero]
                rcases lt_or_ge x (k i) with hx_lt | hx_ge
                · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx_lt.le)
                    (sub_pos.2 hki1).le), min_eq_left (le_max_left _ _)]
                · have hx_ge2 : k (i + 2) ≤ x := by
                    by_contra hlt2; push Not at hlt2
                    rcases lt_or_ge x (k (i + 1)) with hlt1 | hge1
                    · exact h1 ⟨hx_ge, hlt1⟩
                    · exact h2 ⟨hge1, hlt2⟩
                  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx_ge2)
                    (sub_pos.2 hki2).le), min_eq_right (le_max_left _ _)]
        have hcont : Continuous (fun x : ℝ ↦ min (max 0 ((x - k i) / (k (i + 1) - k i)))
            (max 0 ((k (i + 2) - x) / (k (i + 2) - k (i + 1))))) :=
          (continuous_const.max ((continuous_id.sub continuous_const).div_const _)).min
            (continuous_const.max ((continuous_const.sub continuous_id).div_const _))
        exact hcont.continuousOn.congr hformula
      · by_cases hi_eq_n : i = n
        · have hkn : k i < b := by
            rw [← hkb (i + 1) (by omega)]; exact hk_strict (by omega) (by omega) (by omega)
          have hki1 : k (i + 1) = b := hkb (i + 1) (by omega)
          have hki2 : k (i + 2) = b := hkb (i + 2) (by omega)
          have hformula : Set.EqOn (clampedExtBasis k b 1 n i)
              (fun x ↦ max 0 ((x - k i) / (b - k i))) (Set.Icc a b) := by
            intro x hx
            dsimp only [clampedExtBasis]
            by_cases hxb : x = b
            · rw [ite_eq_left hxb, ite_eq_left hi_eq_n, hxb, div_self (sub_ne_zero.2 hkn.ne')]
              symm
              exact max_eq_right zero_le_one
            · rw [ite_eq_right hxb, BSpline.basis_succ_apply,
                ite_eq_right (by rw [hki1]; exact ne_of_gt hkn),
                ite_eq_left (by rw [hki1, hki2]), add_zero, BSpline.basis_zero_apply, hki1]
              have hx_lt_b : x < b := lt_of_le_of_ne hx.2 hxb
              by_cases hle : k i ≤ x
              · rw [ite_eq_left ⟨hle, hx_lt_b⟩, mul_one]
                symm
                exact max_eq_right (div_nonneg (sub_nonneg.2 hle) (sub_pos.2 hkn).le)
              · rw [ite_eq_right (fun h ↦ hle h.1), mul_zero]
                symm
                exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_le.1 hle).le)
                  (sub_pos.2 hkn).le)
          have hcont : Continuous (fun x : ℝ ↦ max 0 ((x - k i) / (b - k i))) :=
            continuous_const.max ((continuous_id.sub continuous_const).div_const _)
          exact hcont.continuousOn.congr hformula
        · have hzero : Set.EqOn (clampedExtBasis k b 1 n i) (fun _ ↦ 0) (Set.Icc a b) := by
            intro x _
            dsimp only [clampedExtBasis]
            by_cases hxb : x = b
            · rw [ite_eq_left hxb, ite_eq_right hi_eq_n]
            · rw [ite_eq_right hxb]
              exact BSpline.basis_eq_zero_of_eq hk_mono
                (by rw [hkb i (by omega), hkb (i + 2) (by omega)]) x
          exact continuousOn_const.congr hzero

private theorem continuousOn_clampedExtBasis {a b : ℝ} (hab : a < b) {q n : ℕ}
    (hqn : q + 1 ≤ n) :
    ∀ {d : ℕ}, 1 ≤ d → d ≤ q + 1 → ∀ i : ℕ,
      ContinuousOn (clampedExtBasis (BSpline.clampedUniformKnot n (q + 1) a b) b d n i)
        (Set.Icc a b)
  | 0, hd1, _, _ => by omega
  | 1, _, _, i => continuousOn_clampedExtBasis_one hab hqn i
  | d + 2, _, hd_le, i => by
    let k := BSpline.clampedUniformKnot n (q + 1) a b
    have hk_mono : Monotone k := BSpline.monotone_clampedUniformKnot n (q + 1) hab.le
    have hkb : ∀ j, n + 1 ≤ j → k j = b := fun j hj ↦
      BSpline.clampedUniformKnot_of_ge hqn a b hj
    let lCoeff : ℝ → ℝ := fun x ↦
      if k (i + (d + 1) + 1) = k i then 0 else (x - k i) / (k (i + (d + 1) + 1) - k i)
    let rCoeff : ℝ → ℝ := fun x ↦
      if k (i + (d + 1) + 2) = k (i + 1) then 0 else
        (k (i + (d + 1) + 2) - x) / (k (i + (d + 1) + 2) - k (i + 1))
    have hl_cont : Continuous lCoeff := by
      dsimp only [lCoeff]; split_ifs
      · exact continuous_const
      · exact (continuous_id.sub continuous_const).div_const _
    have hr_cont : Continuous rCoeff := by
      dsimp only [rCoeff]; split_ifs
      · exact continuous_const
      · exact (continuous_const.sub continuous_id).div_const _
    have ih1 := continuousOn_clampedExtBasis hab hqn (by omega : 1 ≤ d + 1) (by omega) i
    have ih2 := continuousOn_clampedExtBasis hab hqn (by omega : 1 ≤ d + 1) (by omega) (i + 1)
    have hrec : Set.EqOn (clampedExtBasis k b (d + 2) n i)
        (fun x ↦ lCoeff x * clampedExtBasis k b (d + 1) n i x +
          rCoeff x * clampedExtBasis k b (d + 1) n (i + 1) x) (Set.Icc a b) := by
      intro x _
      dsimp only [clampedExtBasis]
      by_cases hxb : x = b
      · rw [ite_eq_left hxb, ite_eq_left hxb, ite_eq_left hxb, hxb]
        by_cases hin : i = n
        · have hkn : k i < b := by
            have hsub := BSpline.clampedUniformKnot_sub hqn a b i (i + 1)
            have hmin1 : min (i + 1) (n + 1) - min (i + 1) (q + 1) = i + 1 - (q + 1) := by omega
            have hmin2 : min i (n + 1) - min i (q + 1) = i - (q + 1) := by omega
            have hb1 : BSpline.clampedUniformKnot n (q + 1) a b (i + 1) = b :=
              hkb (i + 1) (by omega)
            rw [hmin1, hmin2, hb1] at hsub
            have hpos : 0 < (((i + 1 - (q + 1) : ℕ) : ℝ) - ((i - (q + 1) : ℕ) : ℝ)) *
                ((b - a) / ((n - (q + 1) + 1 : ℕ) : ℝ)) := by
              refine mul_pos (sub_pos.2 ?_) (div_pos (sub_pos.2 hab) (by positivity))
              exact_mod_cast (by omega : i - (q + 1) < i + 1 - (q + 1))
            dsimp only [k] at *; linarith
          have hki_top : k (i + (d + 1) + 1) = b := hkb _ (by omega)
          have hki_r1 : k (i + (d + 1) + 2) = b := hkb _ (by omega)
          have hki_r2 : k (i + 1) = b := hkb _ (by omega)
          rw [ite_eq_right (by omega : ¬ i + 1 = n)]
          simp [lCoeff, rCoeff, hki_top, hki_r1, hki_r2, ne_of_gt hkn,
            div_self (sub_ne_zero.2 hkn.ne')]
        · rw [ite_eq_right hin, mul_zero, zero_add]
          by_cases hi1_n : i + 1 = n
          · have hki_r1 : k (i + (d + 1) + 2) = b := hkb _ (by omega)
            rw [ite_eq_left hi1_n, mul_one]
            dsimp only [rCoeff]
            split_ifs <;> simp [hki_r1]
          · rw [ite_eq_right hi1_n, mul_zero]
      · rw [ite_eq_right hxb, ite_eq_right hxb, ite_eq_right hxb]
        simp only [lCoeff, rCoeff, ite_mul, zero_mul]
        exact BSpline.basis_succ_apply k (d + 1) i x
    exact ((hl_cont.continuousOn.mul ih1).add (hr_cont.continuousOn.mul ih2)).congr hrec

/-- Continuity on `[a, b]` of clamped uniform B-spline basis functions of any positive degree
`1 ≤ p ≤ n`. -/
theorem continuousOn_clampedBasis_clampedUniformKnot {a b : ℝ} (hab : a < b)
    {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) (i : ℕ) :
    ContinuousOn (BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n i)
      (Set.Icc a b) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have hkn1 : BSpline.clampedUniformKnot n (q + 1) a b (n + 1) = b :=
    BSpline.clampedUniformKnot_of_ge hpn a b le_rfl
  have hkp : BSpline.clampedUniformKnot n (q + 1) a b (q + 1) = a :=
    BSpline.clampedUniformKnot_of_le n (q + 1) a b le_rfl
  have hk_lt : BSpline.clampedUniformKnot n (q + 1) a b (q + 1) <
      BSpline.clampedUniformKnot n (q + 1) a b (n + 1) := by
    simpa [hkp, hkn1] using hab
  have heq : Set.EqOn
      (BSpline.clampedBasis (BSpline.clampedUniformKnot n (q + 1) a b) (q + 1) n i)
      (clampedExtBasis (BSpline.clampedUniformKnot n (q + 1) a b) b (q + 1) n i)
      (Set.Icc a b) := by
    intro x _
    by_cases hxb : x = b
    · have hb_eq : x = BSpline.clampedUniformKnot n (q + 1) a b (n + 1) := hxb.trans hkn1.symm
      rw [hb_eq, BSpline.clampedBasis_right hk_lt]
      dsimp only [clampedExtBasis]
      rw [hkn1, ite_eq_left rfl]
    · rw [BSpline.clampedBasis_eq_basis_of_ne _ _ _ _ (by rw [hkn1]; exact hxb)]
      simp [clampedExtBasis, hxb]
  exact (continuousOn_clampedExtBasis hab hpn (Nat.succ_le_succ (Nat.zero_le q)) le_rfl i).congr heq

private theorem continuous_finsetSum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

/-- Standard KAN edge activation packaged as an element of `C(Set.Icc a b, ℝ)` for `1 ≤ p ≤ n`. -/
def kanEdgeCMap {a b : ℝ} (hab : a < b) {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    (wBase wScale : ℝ) (wSpl : Fin (n + 1) → ℝ) : C(Set.Icc a b, ℝ) where
  toFun x := kanEdge hab p n wBase wScale wSpl x
  continuous_toFun := by
    have heq : (fun x : Set.Icc a b ↦ kanEdge hab p n wBase wScale wSpl x) =
        fun x : Set.Icc a b ↦ wBase * (x.1 / (1 + Real.exp (-x.1))) +
          wScale * ∑ m : Fin (n + 1),
            wSpl m * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n m.val x.1 :=
      funext fun x ↦ by simp only [kanEdge_apply, silu_def]
    rw [heq]
    have hsilu : Continuous (fun x : Set.Icc a b ↦ wBase * (x.1 / (1 + Real.exp (-x.1)))) := by
      have hexp : Continuous (fun x : Set.Icc a b ↦ 1 + Real.exp (-x.1)) := by fun_prop
      exact continuous_const.mul (continuous_subtype_val.div hexp fun x ↦ by
        linarith [Real.exp_pos (-x.1)])
    have hspl : Continuous (fun x : Set.Icc a b ↦ wScale * ∑ m : Fin (n + 1),
        wSpl m * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n m.val x.1) :=
      continuous_const.mul (continuous_finsetSum _ fun m _ ↦ continuous_const.mul
        ((continuousOn_clampedBasis_clampedUniformKnot hab hp hpn m.val).comp_continuous
          continuous_subtype_val fun x ↦ x.2))
    exact hsilu.add hspl

@[simp]
theorem kanEdgeCMap_apply {a b : ℝ} (hab : a < b) {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    (wBase wScale : ℝ) (wSpl : Fin (n + 1) → ℝ) (x : Set.Icc a b) :
    kanEdgeCMap hab hp hpn wBase wScale wSpl x = kanEdge hab p n wBase wScale wSpl x := by rfl

/-- Hybrid FI-KAN edge activation packaged as an element of `C(Set.Icc a b, ℝ)` for `1 ≤ p ≤ n`. -/
def hybridFIKANEdgeCMap {a b : ℝ} (hab : a < b) {p n N : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    (hN : 0 < N) (wBase wSsc : ℝ) (wSpl : Fin (n + 1) → ℝ) (wFrac : Fin (N + 1) → ℝ)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) : C(Set.Icc a b, ℝ) where
  toFun x := hybridFIKANEdge hab p n hN wBase wSsc wSpl wFrac d hd x
  continuous_toFun := by
    have heq : (fun x : Set.Icc a b ↦ hybridFIKANEdge hab p n hN wBase wSsc wSpl wFrac d hd x) =
        fun x : Set.Icc a b ↦ kanEdgeCMap hab hp hpn wBase wSsc wSpl x +
          ∑ m : Fin (N + 1), wFrac m * fifBasis hab hN d hd m x :=
      funext fun x ↦ by
        simp only [hybridFIKANEdge_apply, kanEdgeCMap_apply, kanEdge_apply, add_assoc]
    rw [heq]
    have hkan := (kanEdgeCMap hab hp hpn wBase wSsc wSpl).continuous
    have hfrac : Continuous (fun x : Set.Icc a b ↦
        ∑ m : Fin (N + 1), wFrac m * fifBasis hab hN d hd m x) :=
      continuous_finsetSum _ fun m _ ↦ continuous_const.mul (fifBasis hab hN d hd m).continuous
    exact hkan.add hfrac

@[simp]
theorem hybridFIKANEdgeCMap_apply {a b : ℝ} (hab : a < b) {p n N : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    (hN : 0 < N) (wBase wSsc : ℝ) (wSpl : Fin (n + 1) → ℝ) (wFrac : Fin (N + 1) → ℝ)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (x : Set.Icc a b) :
    hybridFIKANEdgeCMap hab hp hpn hN wBase wSsc wSpl wFrac d hd x =
      hybridFIKANEdge hab p n hN wBase wSsc wSpl wFrac d hd x := by rfl

/-- Subsumption of standard KAN edges by Hybrid FI-KAN edges at `wFrac = 0, d = 0`
(Theorem 4.11(i), pointwise form for all `p, n : ℕ`). -/
theorem hybridFIKANEdge_subsumes_kanEdge {a b : ℝ} (hab : a < b) (p n : ℕ)
    {N : ℕ} (hN : 0 < N) (wBase wScale : ℝ) (wSpl : Fin (n + 1) → ℝ)
    (hd0 : ∀ i : Fin N, |(0 : Fin N → ℝ) i| < 1) (x : Set.Icc a b) :
    hybridFIKANEdge hab p n hN wBase wScale wSpl 0 0 hd0 x =
      kanEdge hab p n wBase wScale wSpl x :=
  hybridFIKANEdge_zero_eq_kanEdge hab p n hN wBase wScale wSpl hd0 x

/-- Subsumption of standard KAN edges by Hybrid FI-KAN edges in the uniform `C([a, b])` norm
(Theorem 4.11(i), norm form for `1 ≤ p ≤ n`). -/
theorem hybridFIKANEdgeCMap_subsumes_kanEdge {a b : ℝ} (hab : a < b) {p n N : ℕ}
    (hp : 1 ≤ p) (hpn : p ≤ n) (hN : 0 < N) (f : C(Set.Icc a b, ℝ))
    (wBase wScale : ℝ) (wSpl : Fin (n + 1) → ℝ)
    (hd0 : ∀ i : Fin N, |(0 : Fin N → ℝ) i| < 1) :
    ‖f - hybridFIKANEdgeCMap hab hp hpn hN wBase wScale wSpl 0 0 hd0‖ =
      ‖f - kanEdgeCMap hab hp hpn wBase wScale wSpl‖ := by
  congr 1
  ext x
  simp only [ContinuousMap.coe_sub, Pi.sub_apply, hybridFIKANEdgeCMap_apply, kanEdgeCMap_apply]
  rw [hybridFIKANEdge_subsumes_kanEdge]

/-- Smooth-rough decomposition approximation bound for Hybrid FI-KAN: for `f = g + r` with
`g ∈ C^{s,β}([a, b])` (`s ≤ p ≤ n`), setting `wBase = 0`, `wSsc = 1`, and `wFrac = y` yields
uniform error at most `C_1 M (n + 1)^{-(s + β)} + ‖r - fif(y, d)‖_∞` (Theorem 4.11(ii)). -/
theorem hybridFIKANEdge_smooth_rough_bound {a b : ℝ} (hab : a < b)
    {p n N s : ℕ} (hsp : s ≤ p) (hpn : p ≤ n) (hN : 0 < N)
    {g : ℝ → ℝ} {β M : ℝ} (hg : BSpline.HasHolderSmoothDerivOn g a b s β M)
    (r : C(Set.Icc a b, ℝ)) (f : Set.Icc a b → ℝ)
    (hf : ∀ x : Set.Icc a b, f x = g x.1 + r x)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) :
    ∃ wSpl : Fin (n + 1) → ℝ, ∀ x : Set.Icc a b,
      |f x - hybridFIKANEdge hab p n hN 0 1 wSpl y d hd x| ≤
        BSpline.holderApproxConst p s a b β * M * ((n + 1 : ℝ) ^ (-((s : ℝ) + β))) +
          ‖r - fif hab hN y d hd‖ := by
  obtain ⟨wSpl, hwSpl⟩ := BSpline.exists_clampedSpline_approx_holder hsp hpn hg
  refine ⟨wSpl, fun x ↦ ?_⟩
  have hhyb : hybridFIKANEdge hab p n hN 0 1 wSpl y d hd x =
      (∑ m : Fin (n + 1),
        wSpl m * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n m.val x.1) +
        fif hab hN y d hd x := by
    simp [hybridFIKANEdge_apply, fif_eq_sum_fifBasis]
  have hsplit : f x - hybridFIKANEdge hab p n hN 0 1 wSpl y d hd x =
      (g x.1 - ∑ m : Fin (n + 1),
        wSpl m * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n m.val x.1) +
        (r x - fif hab hN y d hd x) := by
    rw [hf x, hhyb]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add (hwSpl x.1 x.2)
    ((r - fif hab hN y d hd).norm_coe_le_norm x))

/-- Strict improvement of Hybrid FI-KAN over spline-only KAN edges on smooth-plus-fractal targets
`f = q + r` where `deg(q) ≤ p` and `r = fif(y₀, d₀)` lies outside the clamped B-spline span:
Hybrid FI-KAN achieves zero error, whereas every spline-only approximation has strictly positive
error (Theorem 4.11(iii)). -/
theorem hybridFIKANEdge_strict_improvement {a b : ℝ} (hab : a < b)
    {p n N : ℕ} (hpn : p ≤ n) (hN : 0 < N)
    (q : Polynomial ℝ) (hq : q.natDegree ≤ p)
    (y₀ : Fin (N + 1) → ℝ) (d₀ : Fin N → ℝ) (hd₀ : ∀ i, |d₀ i| < 1)
    (hr_not_spline : ∀ uSpl : Fin (n + 1) → ℝ, ∃ x : Set.Icc a b,
      fif hab hN y₀ d₀ hd₀ x ≠
        ∑ m : Fin (n + 1),
          uSpl m * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n m.val x.1) :
    let r := fif hab hN y₀ d₀ hd₀
    let f : Set.Icc a b → ℝ := fun x ↦ q.eval x.1 + r x
    (∃ (wSpl : Fin (n + 1) → ℝ) (wFrac : Fin (N + 1) → ℝ),
      ∀ x : Set.Icc a b, hybridFIKANEdge hab p n hN 0 1 wSpl wFrac d₀ hd₀ x = f x) ∧
    (∀ wSpl : Fin (n + 1) → ℝ,
      ∃ x : Set.Icc a b, 0 < |f x - kanEdge hab p n 0 1 wSpl x|) := by
  intro r f
  let k := BSpline.clampedUniformKnot n p a b
  have hk_mono : Monotone k := BSpline.monotone_clampedUniformKnot n p hab.le
  have hkp : k p = a := BSpline.clampedUniformKnot_of_le n p a b le_rfl
  have hkn1 : k (n + 1) = b := BSpline.clampedUniformKnot_of_ge hpn a b le_rfl
  have hkn : k n < k (n + 1) := by
    have hsub := BSpline.clampedUniformKnot_sub hpn a b n (n + 1)
    rw [show min (n + 1) (n + 1) - min (n + 1) p = n - p + 1 by omega,
      show min n (n + 1) - min n p = n - p by omega] at hsub
    have hpos : 0 < (b - a) / ((n - p + 1 : ℕ) : ℝ) := div_pos (sub_pos.2 hab) (by positivity)
    dsimp only [k]; push_cast at hsub hpos; linarith
  have hleft : ∀ j ≤ p, k j = k p := fun j hj ↦ by
    rw [hkp]; exact BSpline.clampedUniformKnot_of_le n p a b hj
  have hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1) := fun j hj _ ↦ by
    rw [hkn1]; exact BSpline.clampedUniformKnot_of_ge hpn a b hj
  let wSpl₀ : Fin (n + 1) → ℝ := fun m ↦ BSpline.quasiInterpCoeff k p m.val (fun t ↦ q.eval t)
  have hq_repro : ∀ x : Set.Icc a b,
      ∑ m : Fin (n + 1), wSpl₀ m * BSpline.clampedBasis k p n m.val x.1 = q.eval x.1 := by
    intro x
    have hx' : x.1 ∈ Set.Icc (k p) (k (n + 1)) := by rw [hkp, hkn1]; exact x.2
    simpa [BSpline.quasiInterp_apply, wSpl₀] using
      BSpline.quasiInterp_eval_eq hk_mono hpn hkn hleft hright hq hx'
  refine ⟨⟨wSpl₀, y₀, fun x ↦ ?_⟩, fun wSpl ↦ ?_⟩
  · simp only [f, r, hybridFIKANEdge_apply, zero_mul, zero_add, one_mul, fif_eq_sum_fifBasis]
    exact congrArg (fun z ↦ z + ∑ j, y₀ j * fifBasis hab hN d₀ hd₀ j x) (hq_repro x)
  · obtain ⟨x, hx_ne⟩ := hr_not_spline (fun m ↦ wSpl m - wSpl₀ m)
    refine ⟨x, abs_pos.2 ?_⟩
    have hdiff : f x - kanEdge hab p n 0 1 wSpl x =
        fif hab hN y₀ d₀ hd₀ x -
          ∑ m : Fin (n + 1), (wSpl m - wSpl₀ m) * BSpline.clampedBasis k p n m.val x.1 := by
      simp only [f, r, kanEdge_apply, zero_mul, zero_add, one_mul, sub_mul, Finset.sum_sub_distrib]
      linarith [hq_repro x]
    rw [hdiff]
    exact sub_ne_zero.2 hx_ne

/-- Explicit non-trivial fractal witness for Theorem 4.11(iii): on any `[a, b]` (`a < b`), the
self-affine FIF `r` on `N = 2` intervals with ordinates `(0, 1, 0)` and contraction factors
`d₀ = (3/4, 3/4)` (`∑_i |d_{0,i}| = 3/2 > 1`) is non-analytic on every neighborhood of `a` and
never lies in any clamped uniform B-spline space, so `f = q + r` (`deg(q) ≤ p`) is exactly
represented by Hybrid FI-KAN while having strictly positive error for every spline-only
approximation. -/
theorem exists_strict_improvement_fractal_target {a b : ℝ} (hab : a < b)
    {p n : ℕ} (hpn : p ≤ n) (q : Polynomial ℝ) (hq : q.natDegree ≤ p) :
    ∃ (y₀ : Fin 3 → ℝ) (d₀ : Fin 2 → ℝ) (hd₀ : ∀ i, |d₀ i| < 1),
      1 < ∑ i : Fin 2, |d₀ i| ∧
      let hN2 : 0 < (2 : ℕ) := by decide
      let r := fif hab hN2 y₀ d₀ hd₀
      let f : Set.Icc a b → ℝ := fun x ↦ q.eval x.1 + r x
      (∃ (wSpl : Fin (n + 1) → ℝ) (wFrac : Fin 3 → ℝ),
        ∀ x : Set.Icc a b, hybridFIKANEdge hab p n hN2 0 1 wSpl wFrac d₀ hd₀ x = f x) ∧
      (∀ wSpl : Fin (n + 1) → ℝ,
        ∃ x : Set.Icc a b, 0 < |f x - kanEdge hab p n 0 1 wSpl x|) := by
  let y₀ : Fin 3 → ℝ := ![0, 1, 0]
  let d₀ : Fin 2 → ℝ := fun _ ↦ 3 / 4
  have hd₀ : ∀ i : Fin 2, |d₀ i| < 1 := fun _ ↦ by norm_num [d₀]
  have hsum_gt : 1 < ∑ i : Fin 2, |d₀ i| := by norm_num [d₀, Fin.sum_univ_two]
  refine ⟨y₀, d₀, hd₀, hsum_gt, ?_⟩
  apply hybridFIKANEdge_strict_improvement hab hpn (by decide : 0 < 2) q hq y₀ d₀ hd₀
  intro uSpl
  by_contra hall
  push Not at hall
  have hN2 : 0 < (2 : ℕ) := by decide
  let r := fif hab hN2 y₀ d₀ hd₀
  let k := BSpline.clampedUniformKnot n p a b
  have hba : 0 < b - a := sub_pos.2 hab
  let h : ℝ := (b - a) / ((n - p + 1 : ℕ) : ℝ)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hfree : ∀ j, k j ≤ a ∨ a + h ≤ k j := by
    intro j
    simp only [k, BSpline.clampedUniformKnot_def]
    split_ifs with h1 h2
    · exact Or.inl le_rfl
    · right
      have hM_ge : (1 : ℝ) ≤ ((n - p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - p + 1)
      have hh_le : h ≤ b - a := div_le_self hba.le hM_ge
      linarith
    · right
      have hjp : (1 : ℝ) ≤ ((j - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - p)
      dsimp only [h]
      have hrew : ((j - p : ℕ) : ℝ) / ((n - p + 1 : ℕ) : ℝ) * (b - a) =
          ((j - p : ℕ) : ℝ) * ((b - a) / ((n - p + 1 : ℕ) : ℝ)) := by ring
      rw [hrew]
      nlinarith
  let P : Polynomial ℝ := ∑ m : Fin (n + 1),
    Polynomial.C (uSpl m) * BSpline.basisPoly k a (a + h) p m.val
  have hkn1 : k (n + 1) = b := BSpline.clampedUniformKnot_of_ge hpn a b le_rfl
  have hh_le_ba : h ≤ b - a := by
    have hM_ge : (1 : ℝ) ≤ ((n - p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - p + 1)
    exact div_le_self hba.le hM_ge
  have hr_poly : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a (a + h)),
      r ⟨x, ⟨hx.1.le, by linarith [hx.2]⟩⟩ = P.eval x := by
    intro x hx
    have hx_mem : x ∈ Set.Icc a b := ⟨hx.1.le, by linarith [hx.2]⟩
    have hx_lt_b : x < k (n + 1) := by rw [hkn1]; linarith [hx.2]
    have h1 := hall ⟨x, hx_mem⟩
    dsimp only [P]
    rw [h1, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [BSpline.clampedBasis_eq_basis_of_lt k p n m.val hx_lt_b,
      BSpline.basis_eq_eval_basisPoly hfree p m.val hx, Polynomial.eval_mul, Polynomial.eval_C]
  let ptOf : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → Set.Icc a b := fun {t} ht0 ht1 ↦
    ⟨a + t * (b - a), ⟨by nlinarith, by nlinarith⟩⟩
  have hpow_nonneg : ∀ m : ℕ, (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := fun _ ↦ by positivity
  have hpow_le_one : ∀ m : ℕ, (1 / 2 : ℝ) ^ m ≤ 1 := fun _ ↦
    pow_le_one₀ (by norm_num) (by norm_num)
  let g : ℕ → ℝ := fun m ↦ r (ptOf (hpow_nonneg m) (hpow_le_one m))
  have hg_zero : g 0 = 0 := by
    have hpt : ptOf (hpow_nonneg 0) (hpow_le_one 0) =
        ⟨uniformGrid a b 2 (Fin.last 2), uniformGrid_mem_Icc hab.le hN2 (Fin.last 2)⟩ := by
      ext
      simp only [ptOf, pow_zero, one_mul, uniformGrid_def, Fin.val_last, Nat.cast_ofNat]
      ring
    dsimp only [g, r]
    rw [hpt, fif_apply_grid]
    rfl
  have hg_succ : ∀ m : ℕ, g (m + 1) = (1 / 2 : ℝ) ^ m + (3 / 4 : ℝ) * g m := by
    intro m
    let u := ptOf (hpow_nonneg m) (hpow_le_one m)
    have hpt : ptOf (hpow_nonneg (m + 1)) (hpow_le_one (m + 1)) =
        ⟨affineSubMap a b 2 0 u.1, affineSubMap_mem_Icc hab.le hN2 0 u.2⟩ := by
      ext
      simp only [ptOf, u, affineSubMap_def, uniformGrid_def, Fin.val_castSucc, Fin.val_zero,
        CharP.cast_eq_zero, zero_mul, zero_div, add_zero, Nat.cast_ofNat, pow_succ']
      ring
    dsimp only [g, r]
    rw [hpt, fif_rb_eq hab hN2 y₀ d₀ hd₀ 0 u]
    have hshear0 : fifShear a b y₀ d₀ 0 = 1 / (b - a) := by
      simp [fifShear_def, y₀, d₀]
    have hshift0 : fifShift a b y₀ d₀ 0 = -a / (b - a) := by
      simp only [fifShift_def, hshear0, y₀, d₀]
      norm_num
      ring
    rw [hshear0, hshift0]
    have hd0_val : d₀ 0 = 3 / 4 := rfl
    rw [hd0_val]
    dsimp only [u, ptOf]
    field_simp [hba.ne']
    ring
  have hg_formula : ∀ m : ℕ, g m = 4 * ((3 / 4 : ℝ) ^ m - (1 / 2 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero => simp [hg_zero]
    | succ m ih =>
      rw [hg_succ, ih, pow_succ', pow_succ']
      ring
  let Q : Polynomial ℝ := P.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)
  have hQ_eq_g : ∀ m : ℕ, (1 / 2 : ℝ) ^ m < h / (b - a) →
      Q.eval ((1 / 2 : ℝ) ^ m) = g m := by
    intro m hm
    have hx_mem_Ioo : (ptOf (hpow_nonneg m) (hpow_le_one m)).1 ∈ Set.Ioo a (a + h) := by
      dsimp only [ptOf]
      refine ⟨by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m], ?_⟩
      have hmul : (1 / 2 : ℝ) ^ m * (b - a) < h := (lt_div_iff₀ hba).1 hm
      linarith
    have hr_eq := hr_poly _ hx_mem_Ioo
    dsimp only [Q, g]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_X, mul_comm (b - a)]
    exact hr_eq.symm
  have hδ_pos : 0 < h / (b - a) := div_pos hh_pos hba
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_le_of_ge : ∀ m : ℕ, m₀ ≤ m → (1 / 2 : ℝ) ^ m < h / (b - a) := fun m hm ↦
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_lt hm₀
  have hQ_zero : Q.eval 0 = 0 := by
    have ht1 : Filter.Tendsto (fun m : ℕ ↦ Q.eval ((1 / 2 : ℝ) ^ m)) Filter.atTop
        (nhds (Q.eval 0)) :=
      (Polynomial.continuous Q).continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have ht2 : Filter.Tendsto (fun m : ℕ ↦ 4 * ((3 / 4 : ℝ) ^ m - (1 / 2 : ℝ) ^ m))
        Filter.atTop (nhds 0) := by
      have h34 : Filter.Tendsto (fun m : ℕ ↦ (3 / 4 : ℝ) ^ m) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h12 : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h34.sub h12).const_mul 4
    have hev : (fun m : ℕ ↦ Q.eval ((1 / 2 : ℝ) ^ m)) =ᶠ[Filter.atTop]
        fun m : ℕ ↦ 4 * ((3 / 4 : ℝ) ^ m - (1 / 2 : ℝ) ^ m) :=
      Filter.eventually_atTop.2 ⟨m₀, fun m hm ↦
        (hQ_eq_g m (hpow_le_of_ge m hm)).trans (hg_formula m)⟩
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  have hdvd : Polynomial.X ∣ Q := by
    rw [← sub_zero Polynomial.X, ← Polynomial.C_0, Polynomial.dvd_iff_isRoot]
    exact hQ_zero
  obtain ⟨R, hQR⟩ := hdvd
  have hR_eq : ∀ m : ℕ, m₀ ≤ m → R.eval ((1 / 2 : ℝ) ^ m) = 4 * ((3 / 2 : ℝ) ^ m - 1) := by
    intro m hm
    have hq := (hQ_eq_g m (hpow_le_of_ge m hm)).trans (hg_formula m)
    rw [hQR, Polynomial.eval_mul, Polynomial.eval_X] at hq
    have hmul2 := congrArg (fun z : ℝ ↦ (2 : ℝ) ^ m * z) hq
    have hc1 : (2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m * R.eval ((1 / 2 : ℝ) ^ m)) =
        R.eval ((1 / 2 : ℝ) ^ m) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    have hc2 : (2 : ℝ) ^ m * (4 * ((3 / 4 : ℝ) ^ m - (1 / 2 : ℝ) ^ m)) =
        4 * ((3 / 2 : ℝ) ^ m - 1) := by
      have ha : (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ m = (3 / 2 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      have hb : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
        rw [← mul_pow]; norm_num
      linarith
    linarith
  have htR : Filter.Tendsto (fun m : ℕ ↦ R.eval ((1 / 2 : ℝ) ^ m)) Filter.atTop
      (nhds (R.eval 0)) :=
    (Polynomial.continuous R).continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨m₁, hm₁⟩ := Metric.tendsto_atTop.1 htR 1 zero_lt_one
  obtain ⟨m₂, hm₂⟩ := pow_unbounded_of_one_lt ((|R.eval 0| + 5) / 4) (by norm_num : (1 : ℝ) < 3 / 2)
  let m : ℕ := max m₀ (max m₁ m₂)
  have hm_ge0 : m₀ ≤ m := le_max_left _ _
  have hm_ge1 : m₁ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_ge2 : m₂ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hclose : |R.eval ((1 / 2 : ℝ) ^ m) - R.eval 0| < 1 := by
    simpa [Real.dist_eq] using hm₁ m hm_ge1
  have hbig : (|R.eval 0| + 5) / 4 < (3 / 2 : ℝ) ^ m :=
    hm₂.trans_le (pow_le_pow_right₀ (by norm_num) hm_ge2)
  have hval := hR_eq m hm_ge0
  have habs_le : R.eval ((1 / 2 : ℝ) ^ m) ≤ |R.eval 0| + 1 := by
    linarith [(abs_lt.1 hclose).2, le_abs_self (R.eval 0)]
  linarith

end HybridApproximationBounds

end Papers.arxiv_2603_28288

end
