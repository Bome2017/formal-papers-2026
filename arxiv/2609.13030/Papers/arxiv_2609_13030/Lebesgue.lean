module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, P. -C. Hang, "Equal-Phase
   Monotonicity for Weighted Jacobi-Radau Functions and Jacobi Lebesgue Constants",
   arXiv:2609.13030, https://arxiv.org/abs/2609.13030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_13030/README.md.
-/

public import Papers.arxiv_2609_13030.RadauExtrema

import PaperLib.Analysis.OrthogonalPolynomials.JacobiProduct.Measure
import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Endpoint and Global Jacobi Lebesgue Constants, Qu–Wong Corollary, and `α = 0` Obstruction

Formalizes Sections 5 and 6 (`\ref{sec:lebesgue}` and `\ref{sec:general}`) of K. Castillo and
P.-C. Hang, *Equal-Phase Monotonicity for Weighted Jacobi--Radau Functions and Jacobi Lebesgue
Constants* (`arXiv:2609.13030`).

## Main declarations and source correspondence

All declarations live in `namespace Papers.arxiv_2609_13030` and correspond to Sections 5–6
of `JacobiLebesgue.tex` (with the strict monotonicity results
`\ref{thm:endpoint-monotonicity}`, `\ref{thm:global-monotonicity}`, and the unlabeled Qu–Wong
Legendre corollary formalized in `Papers.arxiv_2609_13030.LebesgueMonotonicity`):
* Endpoint Lebesgue quantity and total variation (`\eqref{eq:ell-definition}`,
  `\eqref{eq:ell-variation}`, `\ref{lem:total-variation}`): `endpointLebesgue`,
  `endpointLebesgue_def`, `endpointLebesgue_eq_integral_abs_deriv`,
  `endpointLebesgue_eq_total_variation`.
* Endpoint maximality via Gasper's positive product formula (`\ref{prop:endpoint-maximality}`):
  `jacobiLebesgueConst_zero_left_eq_endpoint`.
* Reflection chain (`\eqref{eq:reflection-chain}`):
  `jacobiNormSq_zero_right_eq_zero_left`, `jacobiKernel_zero_right_eq_neg`,
  `jacobiLebesgueFn_zero_right_eq_neg`, `jacobiLebesgueConst_zero_right_eq_zero_left`.
* Legendre specialization (`\eqref{eq:legendre-radau}`, `\eqref{eq:legendre-representation}`):
  `legendreLebesgueConst`, `legendreLebesgueConst_def`, `deriv_jacobiRadau_zero_eq`,
  `legendreLebesgueConst_eq_integral_abs_deriv`, `legendreLebesgueConst_eq_total_variation`.
* General-parameter obstruction at `α ≠ 0` (`\ref{sec:general}`,
  `\eqref{eq:general-endpoint-kernel}`--`\eqref{eq:general-weighted-differentiation}`):
  `generalEndpointConst`, `generalEndpointConst_def`, `generalEndpointConst_pos`,
  `jacobiKernel_one_left_general`, `cumulEndpointKernel`, `cumulEndpointKernel_def`,
  `cumulEndpointKernel_neg_one`, `cumulEndpointKernel_one`, `hasDerivAt_cumulEndpointKernel`,
  `cumulEndpointKernel_zero_left_eq_jacobiRadau`, `jacobiObstructionOp`,
  `jacobiObstructionOp_def`, `deriv_jacobiObstructionOp_cumulEndpointKernel`,
  `jacobiObstructionOp_cumulEndpointKernel_zero_left`,
  `hasDerivAt_general_weighted_jacobiPoly`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13030

open Filter Finset MeasureTheory Polynomial Real Set
open scoped ContDiff Nat Topology

section EndpointAndTotalVariation

/-- The endpoint Jacobi Lebesgue quantity `ℓ_n^{(β)} = λ_n^{(0, β)}(1)`
(`\eqref{eq:ell-definition}`). -/
@[expose] def endpointLebesgue (β : ℝ) (n : ℕ) : ℝ :=
  jacobiLebesgueFn 0 β n 1

/-- Definitional expansion of `endpointLebesgue`. -/
theorem endpointLebesgue_def (β : ℝ) (n : ℕ) :
    endpointLebesgue β n = jacobiLebesgueFn 0 β n 1 :=
  rfl

/-- Total-variation integral representation `\eqref{eq:ell-variation}`:
`ℓ_n^{(β)} = ∫_{-1}^1 |(Q_{n+1}^{(β)})'(t)| dt` for `-1 < β`. -/
theorem endpointLebesgue_eq_integral_abs_deriv {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    endpointLebesgue β n = ∫ t in (-1 : ℝ)..1, |deriv (jacobiRadau β (n + 1)) t| := by
  rw [endpointLebesgue_def, jacobiLebesgueFn_def]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← ae_restrict_iff' measurableSet_Ioc]
  refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with t ht
  have hw_nonneg : (0 : ℝ) ≤ (1 + t) ^ β :=
    Real.rpow_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t) β
  rw [Polynomial.jacobiWeight_def, Real.rpow_zero, one_mul, mul_comm, ← abs_of_nonneg hw_nonneg,
    ← abs_mul, jacobiKernel_one_left_mul_rpow_eq_deriv hβ n ht.1]

private lemma sum_range_succ_add_adjacent (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (a k + a (k + 1)) =
      a 0 + 2 * ∑ k ∈ Finset.Icc 1 n, a k + a (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    ring

/-- **Exact total-variation formula** (`\ref{lem:total-variation}`,
`\eqref{eq:ell-total-variation}`): for `-1 / 3 ≤ β` and `n : ℕ`,
`ℓ_n^{(β)} = 1 + 2 ∑_{k=1}^n |Q_{n+1}^{(β)}(ξ_{k,n+1}^{(β)})|`. -/
theorem endpointLebesgue_eq_total_variation {β : ℝ} (hβ : -1 / 3 ≤ β) (n : ℕ) :
    endpointLebesgue β n =
      1 + 2 * ∑ k ∈ Finset.Icc 1 n, |jacobiRadau β (n + 1) (radauExtremum β (n + 1) k)| := by
  have hβ1 : -1 < β := by linarith
  let m := n + 1
  have hm : 1 ≤ m := Nat.succ_pos n
  let θ : ℕ → ℝ := fun k ↦
    if k ≤ n then pruferPhaseInv β m ((k : ℝ) * Real.pi) else Real.pi
  let x : ℕ → ℝ := fun k ↦ Real.cos (θ k)
  have hθ0 : θ 0 = 0 := by simp [θ, pruferPhaseInv_zero hβ hm]
  have hθn1 : θ (n + 1) = Real.pi := by simp [θ]
  have hθ_mem : ∀ k ≤ n + 1, θ k ∈ Set.Icc 0 Real.pi := by
    intro k _
    dsimp only [θ]
    split_ifs with hkn
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [pruferPhaseInv_zero hβ hm, Real.pi_pos.le]
      · have hs_Ioo : (k : ℝ) * Real.pi ∈ Set.Ioo 0 (pruferTerminalPhase m) := by
          refine ⟨mul_pos (Nat.cast_pos.mpr hkpos) Real.pi_pos, ?_⟩
          rw [pruferTerminalPhase_def]
          have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
          nlinarith [Real.pi_pos]
        exact (pruferPhase_pruferPhaseInv hβ hm (Set.Ioo_subset_Icc_self hs_Ioo)).1
    · exact ⟨Real.pi_pos.le, le_rfl⟩
  have hϕθ : ∀ k ≤ n, pruferPhase β m (θ k) = (k : ℝ) * Real.pi := by
    intro k hk
    dsimp only [θ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    have hs : (k : ℝ) * Real.pi ∈ Set.Icc 0 (pruferTerminalPhase m) := by
      refine ⟨mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le, ?_⟩
      rw [pruferTerminalPhase_def]
      have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
      nlinarith [Real.pi_pos]
    exact (pruferPhase_pruferPhaseInv hβ hm hs).2
  have hθ_lt : ∀ k ≤ n, θ k < θ (k + 1) := by
    intro k hk
    have hmono := strictMonoOn_pruferPhaseInv hβ hm
    have hs1 : (k : ℝ) * Real.pi ∈ Set.Icc 0 (pruferTerminalPhase m) := by
      refine ⟨mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le, ?_⟩
      rw [pruferTerminalPhase_def]
      have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
      nlinarith [Real.pi_pos]
    by_cases hkn : k + 1 ≤ n
    · dsimp only [θ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, ite_eq_left_iff.mpr fun h ↦ absurd hkn h]
      have hs2 : ((k + 1 : ℕ) : ℝ) * Real.pi ∈ Set.Icc 0 (pruferTerminalPhase m) := by
        refine ⟨mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le, ?_⟩
        rw [pruferTerminalPhase_def]
        have : ((k + 1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 + 1 ≤ m by omega)
        nlinarith [Real.pi_pos]
      exact hmono hs1 hs2
        (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self k)) Real.pi_pos)
    · have heq : k = n := by omega
      dsimp only [θ]
      rw [heq, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      nth_rw 2 [← pruferPhaseInv_terminal hβ hm]
      refine hmono (heq ▸ hs1) ⟨(pruferTerminalPhase_pos hm).le, le_rfl⟩ ?_
      rw [pruferTerminalPhase_def]
      have : (n : ℝ) + 1 = (m : ℝ) := by exact_mod_cast rfl
      nlinarith [Real.pi_pos]
  have hθ_strictMono : ∀ i j, i < j → j ≤ n + 1 → θ i < θ j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ d ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact hθ_lt i (by omega)
      · exact lt_trans (ih hlt (by omega)) (hθ_lt d (by omega))
  have hx0 : x 0 = 1 := by simp [x, hθ0]
  have hxn1 : x (n + 1) = -1 := by simp [x, hθn1]
  have hx_lt : ∀ k ≤ n, x (k + 1) < x k := fun k hk ↦
    Real.strictAntiOn_cos (hθ_mem k (by omega)) (hθ_mem (k + 1) (by omega)) (hθ_lt k hk)
  have hx_mem_Icc : ∀ k ≤ n + 1, x k ∈ Set.Icc (-1 : ℝ) 1 := fun k _ ↦
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hterm : ∀ k ≤ n,
      ∫ t in (x (k + 1))..(x k), |deriv (jacobiRadau β m) t| =
        (-1 : ℝ) ^ k * jacobiRadau β m (x k) +
          (-1 : ℝ) ^ (k + 1) * jacobiRadau β m (x (k + 1)) := by
    intro k hk
    have hle : x (k + 1) ≤ x k := (hx_lt k hk).le
    have hsign_eq : ∫ t in (x (k + 1))..(x k), |deriv (jacobiRadau β m) t| =
        ∫ t in (x (k + 1))..(x k), (-1 : ℝ) ^ k * deriv (jacobiRadau β m) t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hle, ← ae_restrict_iff' measurableSet_Ioc]
      refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with t ht
      have ht_Ioo : t ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_lt (hx_mem_Icc (k + 1) (by omega)).1 ht.1,
         lt_of_lt_of_le ht.2 (hx_mem_Icc k (by omega)).2⟩
      set ang := Real.arccos t
      have hang_Ioo : ang ∈ Set.Ioo 0 Real.pi :=
        ⟨Real.arccos_pos.mpr ht_Ioo.2, Real.arccos_lt_pi.mpr ht_Ioo.1⟩
      have hcos_ang : Real.cos ang = t := Real.cos_arccos ht_Ioo.1.le ht_Ioo.2.le
      have hang_gt : θ k < ang := by
        rw [← Real.arccos_cos (hθ_mem k (by omega)).1 (hθ_mem k (by omega)).2]
        exact Real.strictAntiOn_arccos ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩ (hx_mem_Icc k (by omega)) ht.2
      have hang_lt : ang < θ (k + 1) := by
        rw [← Real.arccos_cos (hθ_mem (k + 1) (by omega)).1 (hθ_mem (k + 1) (by omega)).2]
        exact Real.strictAntiOn_arccos (hx_mem_Icc (k + 1) (by omega))
          ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩ ht.1
      have hmono_ϕ := strictMonoOn_pruferPhase_Icc hβ hm
      have hϕ_gt : (k : ℝ) * Real.pi < pruferPhase β m ang := by
        rw [← hϕθ k hk]
        exact hmono_ϕ (hθ_mem k (by omega)) (Set.Ioo_subset_Icc_self hang_Ioo) hang_gt
      have hϕ_lt : pruferPhase β m ang < ((k + 1 : ℕ) : ℝ) * Real.pi := by
        by_cases hkn : k + 1 ≤ n
        · rw [← hϕθ (k + 1) hkn]
          exact hmono_ϕ (Set.Ioo_subset_Icc_self hang_Ioo) (hθ_mem (k + 1) (by omega)) hang_lt
        · have heq : k = n := by omega
          have hltS := hmono_ϕ (Set.Ioo_subset_Icc_self hang_Ioo) ⟨Real.pi_pos.le, le_rfl⟩
            (hθn1 ▸ heq ▸ hang_lt)
          rw [pruferPhase_pi, pruferTerminalPhase_def] at hltS
          rw [show k + 1 = m by omega]
          nlinarith [Real.pi_pos]
      set u := pruferPhase β m ang - (k : ℝ) * Real.pi
      have hu_Ioo : u ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr hϕ_gt, by push_cast at hϕ_lt; linarith⟩
      have hsin_ϕ : Real.sin (pruferPhase β m ang) = (-1 : ℝ) ^ k * Real.sin u := by
        rw [show pruferPhase β m ang = u + (k : ℝ) * Real.pi by dsimp only [u]; ring,
          Real.sin_add_nat_mul_pi]
      have hdY := (hasDerivAt_radauAngular β m
        ⟨by linarith [hang_Ioo.1, Real.pi_pos], hang_Ioo.2⟩).deriv
      rw [deriv_radauAngular_eq_neg_mul_sin hβ1 hm ⟨hang_Ioo.1.le, hang_Ioo.2⟩,
        hcos_ang, hsin_ϕ] at hdY
      have hQ_eq : deriv (jacobiRadau β m) t * Real.sin ang =
          (-1 : ℝ) ^ k * (radauFreq β m * radauRadius β m ang * Real.sin u) := by
        calc deriv (jacobiRadau β m) t * Real.sin ang
            = -(-deriv (jacobiRadau β m) t * Real.sin ang) := by ring
          _ = -(-radauFreq β m * radauRadius β m ang * ((-1 : ℝ) ^ k * Real.sin u)) := by
                rw [← hdY]
          _ = (-1 : ℝ) ^ k * (radauFreq β m * radauRadius β m ang * Real.sin u) := by ring
      have hprod_pos : 0 < (-1 : ℝ) ^ k * deriv (jacobiRadau β m) t := by
        have hpos_rhs : 0 < radauFreq β m * radauRadius β m ang * Real.sin u :=
          mul_pos (mul_pos (radauFreq_pos hβ1 hm)
            (radauRadius_pos hβ1 hm ⟨hang_Ioo.1.le, hang_Ioo.2⟩))
            (Real.sin_pos_of_pos_of_lt_pi hu_Ioo.1 hu_Ioo.2)
        have hsin_ang_pos : 0 < Real.sin ang := Real.sin_pos_of_pos_of_lt_pi hang_Ioo.1 hang_Ioo.2
        have hmul : ((-1 : ℝ) ^ k * deriv (jacobiRadau β m) t) * Real.sin ang =
            radauFreq β m * radauRadius β m ang * Real.sin u := by
          calc ((-1 : ℝ) ^ k * deriv (jacobiRadau β m) t) * Real.sin ang
              = (-1 : ℝ) ^ k * (deriv (jacobiRadau β m) t * Real.sin ang) := by ring
            _ = (-1 : ℝ) ^ k *
                  ((-1 : ℝ) ^ k * (radauFreq β m * radauRadius β m ang * Real.sin u)) := by
                  rw [hQ_eq]
            _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
                  (radauFreq β m * radauRadius β m ang * Real.sin u) := by ring
            _ = radauFreq β m * radauRadius β m ang * Real.sin u := by
                  rw [← mul_pow]; norm_num
        exact pos_of_mul_pos_left (hmul.symm ▸ hpos_rhs) hsin_ang_pos.le
      rw [← abs_of_pos hprod_pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hsign_eq, intervalIntegral.integral_const_mul]
    have hftc : ∫ t in (x (k + 1))..(x k), deriv (jacobiRadau β m) t =
        jacobiRadau β m (x k) - jacobiRadau β m (x (k + 1)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
        ((continuousOn_jacobiRadau_Icc hβ1 m).mono fun t ht ↦
          ⟨le_trans (hx_mem_Icc (k + 1) (by omega)).1 ht.1,
           le_trans ht.2 (hx_mem_Icc k (by omega)).2⟩)
        (fun t ht ↦ ?_)
        ((integrable_deriv_jacobiRadau hβ1 hm).mono_set
          (Set.uIcc_subset_uIcc
            (Set.mem_uIcc_of_le (hx_mem_Icc (k + 1) (by omega)).1
              (le_trans hle (hx_mem_Icc k (by omega)).2))
            (Set.mem_uIcc_of_le (le_trans (hx_mem_Icc (k + 1) (by omega)).1 hle)
              (hx_mem_Icc k (by omega)).2)))
      have ht1 : -1 < t := lt_of_le_of_lt (hx_mem_Icc (k + 1) (by omega)).1 ht.1
      exact (hasDerivAt_jacobiRadau β hm ht1).deriv ▸ hasDerivAt_jacobiRadau β hm ht1
    rw [hftc, pow_succ]
    ring
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * jacobiRadau β m (x k)
  have ha0 : a 0 = 1 := by simp [a, hx0, jacobiRadau_one]
  have han1 : a (n + 1) = 0 := by simp [a, hxn1, jacobiRadau_neg_one hβ1]
  have hak : ∀ k ∈ Finset.Icc 1 n, a k = |jacobiRadau β m (radauExtremum β m k)| := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hxk : x k = radauExtremum β m k := by
      simp [x, θ, hk.2, radauExtremum_def]
    dsimp only [a]
    rw [hxk, abs_jacobiRadau_radauExtremum hβ hk.1 (by omega : k ≤ m - 1)]
    have hθk_Ioo : θ k ∈ Set.Ioo 0 Real.pi :=
      ⟨hθ0 ▸ hθ_strictMono 0 k hk.1 (by omega),
       hθn1 ▸ hθ_strictMono k (n + 1) (by omega) le_rfl⟩
    have hYk : radauAngular β m (θ k) =
        radauRadius β m (θ k) * Real.cos ((k : ℝ) * Real.pi) := by
      rw [radauAngular_eq_radauRadius_mul_cos hβ1 hm ⟨hθk_Ioo.1.le, hθk_Ioo.2⟩, hϕθ k hk.2]
    rw [Real.cos_nat_mul_pi] at hYk
    have hQk : jacobiRadau β m (radauExtremum β m k) =
        radauRadius β m (pruferPhaseInv β m ((k : ℝ) * Real.pi)) * (-1 : ℝ) ^ k := by
      dsimp only [x] at hxk
      have hY_eq : radauAngular β m (θ k) = jacobiRadau β m (radauExtremum β m k) := by
        rw [radauAngular_def, hxk]
      have hθ_eq : θ k = pruferPhaseInv β m ((k : ℝ) * Real.pi) := by simp [θ, hk.2]
      rw [← hY_eq, hYk, hθ_eq]
    rw [hQk]
    calc (-1 : ℝ) ^ k * (radauRadius β m (pruferPhaseInv β m ((k : ℝ) * Real.pi)) * (-1 : ℝ) ^ k)
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
            radauRadius β m (pruferPhaseInv β m ((k : ℝ) * Real.pi)) := by ring
      _ = radauRadius β m (pruferPhaseInv β m ((k : ℝ) * Real.pi)) := by
            rw [← mul_pow]; norm_num
  rw [endpointLebesgue_eq_integral_abs_deriv hβ1 n]
  have hint_abs : IntervalIntegrable (fun t ↦ |deriv (jacobiRadau β m) t|) volume (-1) 1 :=
    (integrable_deriv_jacobiRadau hβ1 hm).abs
  have hsplit : ∫ t in (-1 : ℝ)..1, |deriv (jacobiRadau β m) t| =
      ∑ k ∈ Finset.range (n + 1), ∫ t in (x (k + 1))..(x k), |deriv (jacobiRadau β m) t| := by
    have hs : ∀ j ≤ n, ∫ t in (x (j + 1))..(x 0), |deriv (jacobiRadau β m) t| =
        ∑ k ∈ Finset.range (j + 1), ∫ t in (x (k + 1))..(x k), |deriv (jacobiRadau β m) t| := by
      intro j hj
      induction j with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ← ih (by omega), show d + 1 + 1 = d + 2 by ring]
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hint_abs.mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc_of_le (hx_mem_Icc (d + 2) (by omega)).1
              (hx_mem_Icc (d + 2) (by omega)).2)
            (Set.mem_uIcc_of_le (hx_mem_Icc (d + 1) (by omega)).1
              (hx_mem_Icc (d + 1) (by omega)).2)))
          (hint_abs.mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc_of_le (hx_mem_Icc (d + 1) (by omega)).1
              (hx_mem_Icc (d + 1) (by omega)).2)
            (Set.mem_uIcc_of_le (hx_mem_Icc 0 (by omega)).1
              (hx_mem_Icc 0 (by omega)).2)))
        linarith
    simpa [hx0, hxn1] using hs n le_rfl
  rw [hsplit, Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.mem_range_succ_iff.mp hk)]
  change ∑ k ∈ Finset.range (n + 1), (a k + a (k + 1)) = _
  rw [sum_range_succ_add_adjacent, ha0, han1, add_zero, Finset.sum_congr rfl hak]

end EndpointAndTotalVariation

section EndpointMaximalityAndGlobalMonotonicity

/-- **Endpoint maximality** (`\ref{prop:endpoint-maximality}`, `\eqref{eq:endpoint-maximality}`):
for `-1 / 2 ≤ β ≤ 0` and `n : ℕ`, `Λ_n^{(0, β)} = ℓ_n^{(β)}`. -/
theorem jacobiLebesgueConst_zero_left_eq_endpoint {β : ℝ} (hβ1 : -1 / 2 ≤ β) (hβ2 : β ≤ 0)
    (n : ℕ) :
    jacobiLebesgueConst 0 β n = endpointLebesgue β n := by
  have hβ : -1 < β := by linarith
  have hβ1' : -(1 / 2 : ℝ) ≤ β := by linarith
  rw [jacobiLebesgueConst_def]
  refine le_antisymm
    (csSup_le ⟨jacobiLebesgueFn 0 β n 1, 1, ⟨by norm_num, le_rfl⟩, rfl⟩ ?_)
    (endpointLebesgue_def β n ▸
      jacobiLebesgueFn_le_jacobiLebesgueConst (by norm_num) hβ n ⟨by norm_num, le_rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  let ν : ℝ → Measure ℝ := fun t ↦ Polynomial.jacobiProductProbMeasure β x t
  have hint_nu : ∀ {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 → ∀ {g : ℝ → ℝ},
      ContinuousOn g (Set.Icc (-1 : ℝ) 1) → Integrable g (ν t) := by
    intro t ht g hg
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hae : ∀ᵐ u ∂(ν t), u ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_iff]
      exact Polynomial.jacobiProductProbMeasure_compl_Icc_eq_zero hβ1' hβ2 hx ht
    refine Integrable.of_bound
      (((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hg.aestronglyMeasurable measurableSet_Icc)).congr
        (by filter_upwards [hae] with u hu; simp [hu])) C
      (by filter_upwards [hae] with u hu; exact hC u hu)
  have hK_trans : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      jacobiKernel 0 β n x t = ∫ u, jacobiKernel 0 β n 1 u ∂(ν t) := by
    intro t ht
    have hfun : (fun u ↦ jacobiKernel 0 β n 1 u) = fun u ↦ ∑ j ∈ Finset.range (n + 1),
        (Polynomial.jacobiNormSq 0 β j)⁻¹ * (Polynomial.jacobiPoly ℝ 0 β j).eval u := by
      ext u
      rw [jacobiKernel_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self,
        Nat.cast_one, one_mul, div_eq_inv_mul, mul_comm]
    rw [hfun, MeasureTheory.integral_finsetSum (Finset.range (n + 1)) fun j _ ↦
      (hint_nu ht (Polynomial.jacobiPoly ℝ 0 β j).continuous.continuousOn).const_mul _,
      jacobiKernel_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul,
      Polynomial.integral_jacobiPoly_jacobiProductProbMeasure hβ1' hβ2 hx ht j, div_eq_inv_mul]
  let f : ℝ → ℝ := fun u ↦ |jacobiKernel 0 β n 1 u|
  let Tf : ℝ → ℝ := fun t ↦ ∫ u, f u ∂(ν t)
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
    ((continuous_jacobiKernel 0 β n).comp (continuous_const.prodMk continuous_id)).abs.continuousOn
  have hT_poly_cont : ∀ P : ℝ[X],
      ContinuousOn (fun t ↦ ∫ u, P.eval u ∂(ν t)) (Set.Icc (-1 : ℝ) 1) := by
    intro P
    have hdeg : P.degree < ((P.natDegree + 1 : ℕ) : WithBot ℕ) := by
      by_cases hP : P = 0
      · simp [hP]
      · rw [degree_eq_natDegree hP]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
    have hP := Polynomial.poly_eq_sum_jacobiPoly (α := 0) (β := β) (by norm_num) hβ
      (P.natDegree + 1) hdeg
    let c : Fin (P.natDegree + 1) → ℝ := fun k ↦ (Polynomial.jacobiNormSq 0 β k)⁻¹ *
      ∫ z in (-1 : ℝ)..1, Polynomial.jacobiWeight 0 β z * P.eval z *
        (Polynomial.jacobiPoly ℝ 0 β k).eval z
    refine (∑ k : Fin (P.natDegree + 1),
        C (c k * (Polynomial.jacobiPoly ℝ 0 β k).eval x) * Polynomial.jacobiPoly ℝ 0 β k)
      |>.continuous.continuousOn.congr fun t ht ↦ ?_
    have hfun : (fun u ↦ P.eval u) = fun u ↦ ∑ k : Fin (P.natDegree + 1),
        (c k * (Polynomial.jacobiPoly ℝ 0 β k).eval u) := by
      ext u
      nth_rw 1 [hP]
      rw [eval_finsetSum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [c, eval_mul, eval_C]
    rw [hfun,
      MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin (P.natDegree + 1))) fun k _ ↦
        (hint_nu ht (Polynomial.jacobiPoly ℝ 0 β k).continuous.continuousOn).const_mul _]
    dsimp only
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul,
      Polynomial.integral_jacobiPoly_jacobiProductProbMeasure hβ1' hβ2 hx ht k]
    simp [eval_mul, eval_C]
    ring
  have hT_diff_le : ∀ (P : ℝ[X]) (δ : ℝ),
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u - f u| ≤ δ) →
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(∫ u, P.eval u ∂(ν t)) - Tf t| ≤ δ := by
    intro P δ hδ t ht
    have hP_int := hint_nu ht P.continuous.continuousOn
    have hf_int := hint_nu ht hf_cont
    dsimp only [Tf]
    rw [← integral_sub hP_int hf_int]
    refine abs_integral_le_integral_abs.trans ?_
    have hae : ∀ᵐ u ∂(ν t), u ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_iff]
      exact Polynomial.jacobiProductProbMeasure_compl_Icc_eq_zero hβ1' hβ2 hx ht
    exact (integral_mono_ae (hP_int.sub hf_int).abs (integrable_const δ)
      (by filter_upwards [hae] with u hu; exact hδ u hu)).trans (by simp)
  let Pseq : ℕ → ℝ[X] := fun m ↦
    (exists_polynomial_near_of_continuousOn (-1) 1 f hf_cont
      (1 / ((m : ℝ) + 1)) (by positivity)).choose
  have hPseq : ∀ m : ℕ, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |(Pseq m).eval u - f u| < 1 / ((m : ℝ) + 1) := fun m ↦
    (exists_polynomial_near_of_continuousOn (-1) 1 f hf_cont
      (1 / ((m : ℝ) + 1)) (by positivity)).choose_spec
  have hTunif : TendstoUniformlyOn (fun m t ↦ ∫ u, (Pseq m).eval u ∂(ν t)) Tf atTop
      (Set.Icc (-1 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨M, fun m hm t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (hT_diff_le (Pseq m) (1 / ((m : ℝ) + 1)) (fun u hu ↦ (hPseq m u hu).le) t ht).trans_lt
      ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hm 1)).trans_lt hM)
  have hTf_cont : ContinuousOn Tf (Set.Icc (-1 : ℝ) 1) :=
    hTunif.continuousOn (Frequently.of_forall fun m ↦ hT_poly_cont (Pseq m))
  have hTf_int : IntervalIntegrable (fun t ↦ (1 + t) ^ β * Tf t) volume (-1) 1 := by
    simpa [Polynomial.jacobiWeight_def] using
      Polynomial.intervalIntegrable_jacobiWeight_mul (α := 0) (β := β) (by norm_num) hβ hTf_cont
  have hle_int : jacobiLebesgueFn 0 β n x ≤ ∫ t in (-1 : ℝ)..1, (1 + t) ^ β * Tf t := by
    rw [jacobiLebesgueFn_def]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_abs_jacobiKernel_mul_jacobiWeight (by norm_num) hβ n x)
      hTf_int fun t ht ↦ ?_
    rw [Polynomial.jacobiWeight_def, Real.rpow_zero, one_mul, mul_comm, hK_trans t ht]
    refine mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
      (Real.rpow_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t) β)
  calc jacobiLebesgueFn 0 β n x
      ≤ ∫ t in (-1 : ℝ)..1, (1 + t) ^ β * Tf t := hle_int
    _ = ∫ u in (-1 : ℝ)..1, (1 + u) ^ β * f u :=
          Polynomial.integral_jacobiWeight_mul_integral_jacobiProductProbMeasure hβ1' hβ2 hx hf_cont
    _ = endpointLebesgue β n := by
          rw [endpointLebesgue_def, jacobiLebesgueFn_def]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [Polynomial.jacobiWeight_def, Real.rpow_zero, one_mul, mul_comm]

/-- Reflection symmetry of the squared `L²` norm (`\eqref{eq:reflection-chain}`):
`h_j^{(γ, 0)} = h_j^{(0, γ)}` for `-1 < γ`. -/
theorem jacobiNormSq_zero_right_eq_zero_left {γ : ℝ} (hγ : -1 < γ) (j : ℕ) :
    Polynomial.jacobiNormSq γ 0 j = Polynomial.jacobiNormSq 0 γ j := by
  rw [Polynomial.jacobiNormSq_eq hγ (by norm_num) j (Or.inr (by linarith)),
    Polynomial.jacobiNormSq_eq (by norm_num) hγ j (Or.inr (by linarith))]
  simp only [add_zero, zero_add]
  ring

/-- Reflection symmetry of the reproducing kernel (`\eqref{eq:reflection-chain}`):
`K_n^{(γ, 0)}(x, t) = K_n^{(0, γ)}(-x, -t)` for `-1 < γ`. -/
theorem jacobiKernel_zero_right_eq_neg {γ : ℝ} (hγ : -1 < γ) (n : ℕ) (x t : ℝ) :
    jacobiKernel γ 0 n x t = jacobiKernel 0 γ n (-x) (-t) := by
  simp only [jacobiKernel_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.jacobiPoly_eval_neg (K := ℝ) 0 γ j x,
    Polynomial.jacobiPoly_eval_neg (K := ℝ) 0 γ j t,
    jacobiNormSq_zero_right_eq_zero_left hγ j]
  have hsign : ((-1 : ℝ) ^ j * (Polynomial.jacobiPoly ℝ γ 0 j).eval x) *
      ((-1 : ℝ) ^ j * (Polynomial.jacobiPoly ℝ γ 0 j).eval t) =
      (Polynomial.jacobiPoly ℝ γ 0 j).eval x * (Polynomial.jacobiPoly ℝ γ 0 j).eval t := by
    calc ((-1 : ℝ) ^ j * (Polynomial.jacobiPoly ℝ γ 0 j).eval x) *
          ((-1 : ℝ) ^ j * (Polynomial.jacobiPoly ℝ γ 0 j).eval t)
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
            ((Polynomial.jacobiPoly ℝ γ 0 j).eval x * (Polynomial.jacobiPoly ℝ γ 0 j).eval t) := by
            ring
      _ = (Polynomial.jacobiPoly ℝ γ 0 j).eval x * (Polynomial.jacobiPoly ℝ γ 0 j).eval t := by
            rw [← mul_pow]; norm_num
  rw [hsign]

/-- Reflection symmetry of the Lebesgue function (`\eqref{eq:reflection-chain}`):
`λ_n^{(γ, 0)}(x) = λ_n^{(0, γ)}(-x)` for `-1 < γ`. -/
theorem jacobiLebesgueFn_zero_right_eq_neg {γ : ℝ} (hγ : -1 < γ) (n : ℕ) (x : ℝ) :
    jacobiLebesgueFn γ 0 n x = jacobiLebesgueFn 0 γ n (-x) := by
  rw [jacobiLebesgueFn_def, jacobiLebesgueFn_def]
  have hcongr : ∫ t in (-1 : ℝ)..1, |jacobiKernel γ 0 n x t| * Polynomial.jacobiWeight γ 0 t =
      ∫ t in (-1 : ℝ)..1, |jacobiKernel 0 γ n (-x) (-t)| * Polynomial.jacobiWeight 0 γ (-t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [jacobiKernel_zero_right_eq_neg hγ n x t, Polynomial.jacobiWeight_def,
      Polynomial.jacobiWeight_def, Real.rpow_zero, Real.rpow_zero, mul_one, one_mul,
      show (1 : ℝ) + -t = 1 - t by ring]
  rw [hcongr]
  have hcomp := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
    (fun t ↦ |jacobiKernel 0 γ n (-x) t| * Polynomial.jacobiWeight 0 γ t)
  norm_num at hcomp
  exact hcomp

/-- Reflection symmetry of the global Lebesgue constant (`\eqref{eq:reflection-chain}`):
`Λ_n^{(γ, 0)} = Λ_n^{(0, γ)}` for `-1 < γ`. -/
theorem jacobiLebesgueConst_zero_right_eq_zero_left {γ : ℝ} (hγ : -1 < γ) (n : ℕ) :
    jacobiLebesgueConst γ 0 n = jacobiLebesgueConst 0 γ n := by
  rw [jacobiLebesgueConst_def, jacobiLebesgueConst_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨-x, ⟨by linarith, by linarith⟩, (jacobiLebesgueFn_zero_right_eq_neg hγ n x).symm⟩
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨-x, ⟨by linarith, by linarith⟩, ?_⟩
    rw [jacobiLebesgueFn_zero_right_eq_neg hγ n (-x), neg_neg]

end EndpointMaximalityAndGlobalMonotonicity

section LegendreSpecialization

/-- The `n`-th Legendre Lebesgue constant `L_n = Λ_n^{(0, 0)}`. -/
@[expose] def legendreLebesgueConst (n : ℕ) : ℝ :=
  jacobiLebesgueConst 0 0 n

/-- Definitional expansion of `legendreLebesgueConst`. -/
theorem legendreLebesgueConst_def (n : ℕ) :
    legendreLebesgueConst n = jacobiLebesgueConst 0 0 n :=
  rfl

/-- Derivative specialization `\eqref{eq:legendre-radau}` at `β = 0`:
`(Q_m^{(0)})'(x) = (m / 2) P_{m-1}^{(1, 0)}(x)` for `1 ≤ m` and `-1 < x`. -/
theorem deriv_jacobiRadau_zero_eq {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : -1 < x) :
    deriv (jacobiRadau 0 m) x = ((m : ℝ) / 2) * (Polynomial.jacobiPoly ℝ 1 0 (m - 1)).eval x := by
  rw [(hasDerivAt_jacobiRadau 0 hm hx).deriv]
  norm_num

/-- Total-variation integral representation `\eqref{eq:legendre-representation}` for Legendre
Lebesgue constants: `L_n = ∫_{-1}^1 |(Q_{n+1}^{(0)})'(x)| dx`. -/
theorem legendreLebesgueConst_eq_integral_abs_deriv (n : ℕ) :
    legendreLebesgueConst n = ∫ x in (-1 : ℝ)..1, |deriv (jacobiRadau 0 (n + 1)) x| := by
  rw [legendreLebesgueConst_def,
    jacobiLebesgueConst_zero_left_eq_endpoint (by norm_num) (by norm_num) n,
    endpointLebesgue_eq_integral_abs_deriv (by norm_num) n]

/-- Exact total-variation representation `\eqref{eq:legendre-representation}` for Legendre
Lebesgue constants: `L_n = 1 + 2 ∑_{k=1}^n |Q_{n+1}^{(0)}(ξ_{k,n+1}^{(0)})|`. -/
theorem legendreLebesgueConst_eq_total_variation (n : ℕ) :
    legendreLebesgueConst n =
      1 + 2 * ∑ k ∈ Finset.Icc 1 n, |jacobiRadau 0 (n + 1) (radauExtremum 0 (n + 1) k)| := by
  rw [legendreLebesgueConst_def,
    jacobiLebesgueConst_zero_left_eq_endpoint (by norm_num) (by norm_num) n,
    endpointLebesgue_eq_total_variation (by norm_num) n]

end LegendreSpecialization

section GeneralParameterObstruction

/-- Endpoint Christoffel–Darboux normalization constant `c_n^{(α, β)}`
(`\eqref{eq:general-endpoint-kernel}`). -/
@[expose] def generalEndpointConst (α β : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) + α + β + 2) /
    (2 ^ (α + β + 1) * Real.Gamma (α + 1) * Real.Gamma ((n : ℝ) + β + 1))

/-- Definitional expansion of `generalEndpointConst`. -/
theorem generalEndpointConst_def (α β : ℝ) (n : ℕ) :
    generalEndpointConst α β n =
      Real.Gamma ((n : ℝ) + α + β + 2) /
        (2 ^ (α + β + 1) * Real.Gamma (α + 1) * Real.Gamma ((n : ℝ) + β + 1)) :=
  rfl

/-- Positivity `0 < generalEndpointConst α β n` for `-1 < α` and `-1 < β`. -/
theorem generalEndpointConst_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < generalEndpointConst α β n := by
  rw [generalEndpointConst_def]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith)))

private lemma ring_choose_add_self_mul_gamma {α : ℝ} (hα : -1 < α) (n : ℕ) :
    Ring.choose (α + (n : ℝ)) n * Real.Gamma (α + 1) =
      Real.Gamma ((n : ℝ) + α + 1) / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsm := Ring.choose_smul_choose (α + (k : ℝ) + 1) (show 1 ≤ k + 1 by omega)
    rw [nsmul_eq_mul, Ring.choose_one_right, Nat.choose_one_right, Nat.cast_one,
      Nat.add_sub_cancel] at hsm
    have h2 : α + (k : ℝ) + 1 - 1 = α + (k : ℝ) := by ring
    rw [h2] at hsm
    have hsm'' : ((k + 1 : ℕ) : ℝ) * Ring.choose (α + (k : ℝ) + 1) (k + 1) =
        (α + (k : ℝ) + 1) * Ring.choose (α + (k : ℝ)) k := by
      exact_mod_cast hsm
    have hsm' : ((k + 1 : ℕ) : ℝ) * Ring.choose (α + ((k + 1 : ℕ) : ℝ)) (k + 1) =
        (α + (k : ℝ) + 1) * Ring.choose (α + (k : ℝ)) k := by
      have h1 : α + ((k + 1 : ℕ) : ℝ) = α + (k : ℝ) + 1 := by push_cast; ring
      rw [h1]
      exact hsm''
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hΓ : Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) =
        ((k : ℝ) + α + 1) * Real.Gamma ((k : ℝ) + α + 1) := by
      have heq : ((k + 1 : ℕ) : ℝ) + α + 1 = ((k : ℝ) + α + 1) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one (by linarith)]
    apply mul_left_cancel₀ hk1
    calc ((k + 1 : ℕ) : ℝ) *
          (Ring.choose (α + ((k + 1 : ℕ) : ℝ)) (k + 1) * Real.Gamma (α + 1))
        = (((k + 1 : ℕ) : ℝ) * Ring.choose (α + ((k + 1 : ℕ) : ℝ)) (k + 1)) *
            Real.Gamma (α + 1) := by ring
      _ = (α + (k : ℝ) + 1) * (Ring.choose (α + (k : ℝ)) k * Real.Gamma (α + 1)) := by
            rw [hsm']; ring
      _ = ((k : ℝ) + α + 1) * Real.Gamma ((k : ℝ) + α + 1) / (k ! : ℝ) := by
            rw [ih]; ring
      _ = ((k + 1 : ℕ) : ℝ) * (Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) / (((k + 1)! : ℕ) : ℝ)) := by
            rw [hΓ, Nat.factorial_succ, Nat.cast_mul]
            field_simp [hk1, Nat.cast_ne_zero.mpr k.factorial_ne_zero]

/-- General endpoint Christoffel–Darboux identity (`\eqref{eq:general-endpoint-kernel}`):
`K_n^{(α, β)}(1, x) = c_n^{(α, β)} P_n^{(α + 1, β)}(x)` for `-1 < α` and `-1 < β`. -/
theorem jacobiKernel_one_left_general {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (x : ℝ) :
    jacobiKernel α β n 1 x =
      generalEndpointConst α β n * (Polynomial.jacobiPoly ℝ (α + 1) β n).eval x := by
  induction n with
  | zero =>
    rw [jacobiKernel_def, Finset.range_one, Finset.sum_singleton, Polynomial.jacobiPoly_zero,
      Polynomial.jacobiPoly_zero, Polynomial.eval_one,
      Polynomial.jacobiNormSq_zero_eq hα hβ, ProbabilityTheory.beta, generalEndpointConst_def,
      Nat.cast_zero]
    have h1 : (α + 1) + (β + 1) = (0 : ℝ) + α + β + 2 := by ring
    have h2 : (0 : ℝ) + β + 1 = β + 1 := by ring
    have h2ne : (2 : ℝ) ^ (α + β + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hΓα : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓβ : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [h1, h2]
    field_simp [h2ne, hΓα, hΓβ]
  | succ k ih =>
    rw [jacobiKernel_def, Finset.sum_range_succ, ← jacobiKernel_def, ih]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_nonneg : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg (k + 1)
    have h2ne : (2 : ℝ) ^ (α + β + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hΓα : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓβ1 : Real.Gamma ((k : ℝ) + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓβ2 : Real.Gamma (((k + 1 : ℕ) : ℝ) + β + 1) =
        ((k : ℝ) + β + 1) * Real.Gamma ((k : ℝ) + β + 1) := by
      have heq : ((k + 1 : ℕ) : ℝ) + β + 1 = ((k : ℝ) + β + 1) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one (by linarith)]
    have hΓαβ2 : Real.Gamma (((k + 1 : ℕ) : ℝ) + α + β + 1) =
        Real.Gamma ((k : ℝ) + α + β + 2) := by
      congr 1
      push_cast
      ring
    have hΓαβ3 : Real.Gamma (((k + 1 : ℕ) : ℝ) + α + β + 2) =
        ((k : ℝ) + α + β + 2) * Real.Gamma ((k : ℝ) + α + β + 2) := by
      have heq : ((k + 1 : ℕ) : ℝ) + α + β + 2 = ((k : ℝ) + α + β + 2) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one (by linarith)]
    have hΓk1_α : Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hfac : (((k + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
    have h2k : 2 * ((k + 1 : ℕ) : ℝ) + α + β + 1 ≠ 0 := by push_cast; linarith
    have hterm : (Polynomial.jacobiPoly ℝ α β (k + 1)).eval 1 *
          (Polynomial.jacobiPoly ℝ α β (k + 1)).eval x /
          Polynomial.jacobiNormSq α β (k + 1) =
        generalEndpointConst α β k / ((k : ℝ) + β + 1) *
          ((2 * (k : ℝ) + α + β + 3) * (Polynomial.jacobiPoly ℝ α β (k + 1)).eval x) := by
      rw [Polynomial.eval_one_jacobiPoly,
        Polynomial.jacobiNormSq_eq hα hβ (k + 1) (Or.inl (Nat.succ_ne_zero k))]
      have hch := ring_choose_add_self_mul_gamma hα (k + 1)
      have hch_eq : Ring.choose (α + ((k + 1 : ℕ) : ℝ)) (k + 1) =
          Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) / ((((k + 1)! : ℕ) : ℝ) * Real.Gamma (α + 1)) := by
        apply mul_right_cancel₀ hΓα
        calc Ring.choose (α + ((k + 1 : ℕ) : ℝ)) (k + 1) * Real.Gamma (α + 1)
            = Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) / (((k + 1)! : ℕ) : ℝ) := hch
          _ = Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 1) /
                ((((k + 1)! : ℕ) : ℝ) * Real.Gamma (α + 1)) * Real.Gamma (α + 1) := by
              field_simp [hΓα, hfac]
      rw [hch_eq, generalEndpointConst_def, hΓβ2, hΓαβ2]
      have hcast2 : 2 * ((k + 1 : ℕ) : ℝ) + α + β + 1 = 2 * (k : ℝ) + α + β + 3 := by
        push_cast; ring
      rw [hcast2] at h2k ⊢
      field_simp [h2ne, hΓα, hΓβ1, hΓk1_α, hfac, h2k, show (k : ℝ) + β + 1 ≠ 0 by linarith]
    have hshift := congrArg (Polynomial.eval x)
      (Polynomial.jacobiPoly_param_shift_alpha_cleared ℝ (α + 1) β k)
    simp only [eval_sub, eval_mul, eval_C] at hshift
    rw [add_sub_cancel_right] at hshift
    have hshift' : (2 * (k : ℝ) + α + β + 3) * (Polynomial.jacobiPoly ℝ α β (k + 1)).eval x =
        ((k : ℝ) + α + β + 2) * (Polynomial.jacobiPoly ℝ (α + 1) β (k + 1)).eval x -
          ((k : ℝ) + β + 1) * (Polynomial.jacobiPoly ℝ (α + 1) β k).eval x := by
      linear_combination hshift
    rw [hterm, hshift', generalEndpointConst_def, generalEndpointConst_def, hΓβ2, hΓαβ3]
    field_simp [h2ne, hΓα, hΓβ1, show (k : ℝ) + β + 1 ≠ 0 by linarith]
    ring

/-- The cumulative endpoint kernel `F_{n+1}^{(α, β)}(x)` (`\eqref{eq:F-definition}`). -/
@[expose] def cumulEndpointKernel (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  generalEndpointConst α β n *
    ∫ t in (-1 : ℝ)..x, Polynomial.jacobiWeight α β t * (Polynomial.jacobiPoly ℝ (α + 1) β n).eval t

/-- Definitional expansion of `cumulEndpointKernel`. -/
theorem cumulEndpointKernel_def (α β : ℝ) (n : ℕ) (x : ℝ) :
    cumulEndpointKernel α β n x =
      generalEndpointConst α β n *
        ∫ t in (-1 : ℝ)..x,
          Polynomial.jacobiWeight α β t * (Polynomial.jacobiPoly ℝ (α + 1) β n).eval t :=
  rfl

/-- Left-endpoint value `F_{n+1}^{(α, β)}(-1) = 0` (`\eqref{eq:F-data}`). -/
@[simp]
theorem cumulEndpointKernel_neg_one (α β : ℝ) (n : ℕ) :
    cumulEndpointKernel α β n (-1) = 0 := by
  simp [cumulEndpointKernel_def]

/-- Right-endpoint value `F_{n+1}^{(α, β)}(1) = 1` for `-1 < α` and `-1 < β` (`\eqref{eq:F-data}`).
-/
theorem cumulEndpointKernel_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    cumulEndpointKernel α β n 1 = 1 := by
  rw [cumulEndpointKernel_def, ← intervalIntegral.integral_const_mul]
  have hcongr : ∫ t in (-1 : ℝ)..1, generalEndpointConst α β n *
        (Polynomial.jacobiWeight α β t * (Polynomial.jacobiPoly ℝ (α + 1) β n).eval t) =
      ∫ t in (-1 : ℝ)..1, jacobiKernel α β n 1 t * Polynomial.jacobiWeight α β t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [jacobiKernel_one_left_general hα hβ n t]
    ring
  rw [hcongr, integral_jacobiKernel_mul_jacobiWeight_eq_one hα hβ n 1]

/-- First derivative of `cumulEndpointKernel α β n` on `(-1, 1)` (`\eqref{eq:F-data}`):
`(F_{n+1}^{(α, β)})'(x) = w_{α, β}(x) K_n^{(α, β)}(1, x)`. -/
theorem hasDerivAt_cumulEndpointKernel {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (cumulEndpointKernel α β n)
      (Polynomial.jacobiWeight α β x * jacobiKernel α β n 1 x) x := by
  let g : ℝ → ℝ := fun t ↦
    Polynomial.jacobiWeight α β t * (Polynomial.jacobiPoly ℝ (α + 1) β n).eval t
  have hg_int1 : IntervalIntegrable g volume (-1) 1 := by
    simpa [g, Polynomial.jacobiWeight_def] using
      Polynomial.intervalIntegrable_jacobiWeight_mul hα hβ
        (Polynomial.jacobiPoly ℝ (α + 1) β n).continuous.continuousOn
  have hg_intx : IntervalIntegrable g volume (-1) x :=
    hg_int1.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (by norm_num) (by norm_num))
      (Set.mem_uIcc_of_le hx.1.le hx.2.le))
  have hg_cont : ContinuousOn g (Set.Ioo (-1 : ℝ) 1) :=
    (Polynomial.continuousOn_jacobiWeight α β).mul
      (Polynomial.jacobiPoly ℝ (α + 1) β n).continuous.continuousOn
  refine ((intervalIntegral.integral_hasDerivAt_right hg_intx
    (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    ((hg_cont x hx).continuousAt (isOpen_Ioo.mem_nhds hx))).const_mul
    (generalEndpointConst α β n)).congr_deriv ?_
  dsimp only [g]
  rw [jacobiKernel_one_left_general hα hβ n x]
  ring

/-- At `α = 0`, the cumulative endpoint kernel coincides with the Jacobi–Radau function on
`[-1, 1]`: `F_{n+1}^{(0, β)}(x) = Q_{n+1}^{(β)}(x)` (`\ref{sec:general}`). -/
theorem cumulEndpointKernel_zero_left_eq_jacobiRadau {β : ℝ} (hβ : -1 < β) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    cumulEndpointKernel 0 β n x = jacobiRadau β (n + 1) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · rw [cumulEndpointKernel_neg_one, jacobiRadau_neg_one hβ]
  · have hm : 1 ≤ n + 1 := Nat.succ_pos n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hconst : generalEndpointConst 0 β n = ((n : ℝ) + β + 1) / 2 ^ (β + 1) := by
      rw [generalEndpointConst_def, zero_add, show (0 : ℝ) + 1 = 1 by norm_num,
        Real.Gamma_one, mul_one]
      have hΓ : Real.Gamma ((n : ℝ) + 0 + β + 2) =
          ((n : ℝ) + β + 1) * Real.Gamma ((n : ℝ) + β + 1) := by
        have heq : (n : ℝ) + 0 + β + 2 = ((n : ℝ) + β + 1) + 1 := by ring
        rw [heq, Real.Gamma_add_one (by linarith)]
      rw [hΓ]
      field_simp [(Real.Gamma_pos_of_pos (show 0 < (n : ℝ) + β + 1 by linarith)).ne',
        (Real.rpow_pos_of_pos two_pos (β + 1)).ne']
    have hF_val : cumulEndpointKernel 0 β n x =
        ∫ t in (-1 : ℝ)..x, deriv (jacobiRadau β (n + 1)) t := by
      rw [cumulEndpointKernel_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hx1.le, ← ae_restrict_iff' measurableSet_Ioc]
      refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with t ht
      rw [hconst, Polynomial.jacobiWeight_def, Real.rpow_zero, one_mul,
        (hasDerivAt_jacobiRadau β hm ht.1).deriv]
      simp only [Nat.add_sub_cancel, zero_add]
      push_cast
      ring
    have hftc : ∫ t in (-1 : ℝ)..x, deriv (jacobiRadau β (n + 1)) t =
        jacobiRadau β (n + 1) x - jacobiRadau β (n + 1) (-1) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx1.le
        ((continuousOn_jacobiRadau_Icc hβ (n + 1)).mono fun t ht ↦ ⟨ht.1, le_trans ht.2 hx.2⟩)
        (fun t ht ↦ (hasDerivAt_jacobiRadau β hm ht.1).deriv ▸ hasDerivAt_jacobiRadau β hm ht.1)
        ((integrable_deriv_jacobiRadau hβ hm).mono_set
          (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (by norm_num) (by norm_num))
            (Set.mem_uIcc_of_le hx1.le hx.2)))
    rw [hF_val, hftc, jacobiRadau_neg_one hβ, sub_zero]

/-- Second-order differential operator `𝒟_m` (`\eqref{eq:D-definition}`):
`𝒟_m F(x) = (1 - x^2) F''(x) + (α - β - 1 + (α + β - 1) x) F'(x) + m (m + α + β) F(x)`. -/
@[expose] def jacobiObstructionOp (α β : ℝ) (m : ℕ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - x ^ 2) * iteratedDeriv 2 F x +
    (α - β - 1 + (α + β - 1) * x) * deriv F x +
    (m : ℝ) * ((m : ℝ) + α + β) * F x

/-- Definitional expansion of `jacobiObstructionOp`. -/
theorem jacobiObstructionOp_def (α β : ℝ) (m : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    jacobiObstructionOp α β m F x =
      (1 - x ^ 2) * iteratedDeriv 2 F x +
        (α - β - 1 + (α + β - 1) * x) * deriv F x +
        (m : ℝ) * ((m : ℝ) + α + β) * F x :=
  rfl

/-- **Exact obstruction identity** (`\eqref{eq:D-obstruction}`): for `-1 < α`, `-1 < β`, `n : ℕ`,
and `x ∈ (-1, 1)`, `(𝒟_{n+1} F_{n+1}^{(α, β)})'(x) = (2 α / (1 - x)) (F_{n+1}^{(α, β)})'(x)`. -/
theorem deriv_jacobiObstructionOp_cumulEndpointKernel {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (jacobiObstructionOp α β (n + 1) (cumulEndpointKernel α β n)) x =
      (2 * α / (1 - x)) * deriv (cumulEndpointKernel α β n) x := by
  let F := cumulEndpointKernel α β n
  let c := generalEndpointConst α β n
  let P := Polynomial.jacobiPoly ℝ (α + 1) β n
  let w : ℝ → ℝ := fun t ↦ (1 - t) ^ α * (1 + t) ^ β
  let v : ℝ → ℝ := fun t ↦ c * w t * P.eval t
  let h : ℝ → ℝ := fun t ↦ -α / (1 - t) + β / (1 + t)
  let h' : ℝ → ℝ := fun t ↦ -α / (1 - t) ^ 2 - β / (1 + t) ^ 2
  let v' : ℝ → ℝ := fun t ↦ c * w t * (h t * P.eval t + P.derivative.eval t)
  let v'' : ℝ → ℝ := fun t ↦
    c * w t * ((h' t + h t ^ 2) * P.eval t + 2 * h t * P.derivative.eval t +
      P.derivative.derivative.eval t)
  have hw_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt w (w t * h t) t := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ α) (-α * (1 - t) ^ (α - 1)) t :=
      (((hasDerivAt_id t).const_sub 1).rpow_const (Or.inl h1t.ne')).congr_deriv
        (by simp [sub_eq_add_neg])
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ β) (β * (1 + t) ^ (β - 1)) t :=
      (((hasDerivAt_id t).const_add 1).rpow_const (Or.inl ht1.ne')).congr_deriv (by simp)
    refine (hd1.mul hd2).congr_deriv ?_
    have hr1 : (1 - t) ^ α = (1 - t) * (1 - t) ^ (α - 1) := by
      calc (1 - t) ^ α = (1 - t) ^ (1 + (α - 1)) := by congr 1; ring
        _ = (1 - t) * (1 - t) ^ (α - 1) := by rw [Real.rpow_add h1t, Real.rpow_one]
    have hr2 : (1 + t) ^ β = (1 + t) * (1 + t) ^ (β - 1) := by
      calc (1 + t) ^ β = (1 + t) ^ (1 + (β - 1)) := by congr 1; ring
        _ = (1 + t) * (1 + t) ^ (β - 1) := by rw [Real.rpow_add ht1, Real.rpow_one]
    dsimp only [w, h]
    rw [hr1, hr2]
    field_simp [h1t.ne', ht1.ne']
  have hh_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt h (h' t) t := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ -α / (1 - s)) (-α / (1 - t) ^ 2) t := by
      have hi : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (-(-1) / (1 - t) ^ 2) t :=
        ((hasDerivAt_id t).const_sub 1).inv h1t.ne'
      refine (hi.const_mul (-α)).congr_deriv ?_
      simp only [div_eq_mul_inv]
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ β / (1 + s)) (-β / (1 + t) ^ 2) t := by
      have hi : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-1 / (1 + t) ^ 2) t :=
        ((hasDerivAt_id t).const_add 1).inv ht1.ne'
      refine (hi.const_mul β).congr_deriv ?_
      simp only [div_eq_mul_inv]
      ring
    refine (hd1.add hd2).congr_deriv ?_
    dsimp only [h']
    ring
  have hv_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt v (v' t) t := by
    intro t ht
    have h1 := ((hw_deriv t ht).const_mul c).mul (P.hasDerivAt t)
    refine h1.congr_deriv ?_
    dsimp only [v']
    ring
  have hv'_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt v' (v'' t) t := by
    intro t ht
    have hcw : HasDerivAt (fun s ↦ c * w s) (c * (w t * h t)) t := (hw_deriv t ht).const_mul c
    have hmid : HasDerivAt (fun s ↦ h s * P.eval s + P.derivative.eval s)
        (h' t * P.eval t + h t * P.derivative.eval t + P.derivative.derivative.eval t) t :=
      ((hh_deriv t ht).mul (P.hasDerivAt t)).add (P.derivative.hasDerivAt t)
    refine (hcw.mul hmid).congr_deriv ?_
    dsimp only [v'']
    ring
  have hF_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (v t) t := by
    intro t ht
    refine (hasDerivAt_cumulEndpointKernel hα hβ n ht).congr_deriv ?_
    dsimp only [v, c, w, P]
    rw [Polynomial.jacobiWeight_def, jacobiKernel_one_left_general hα hβ n t]
    ring
  have hderivF_eq : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, deriv F t = v t := fun t ht ↦
    (hF_deriv t ht).deriv
  have hiter2F_eq : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, iteratedDeriv 2 F t = v' t := by
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv F =ᶠ[𝓝 t] v := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hderivF_eq s hs
    exact ((hv_deriv t ht).congr_of_eventuallyEq hev).deriv
  let D : ℝ → ℝ := fun t ↦
    (1 - t ^ 2) * v' t + (α - β - 1 + (α + β - 1) * t) * v t +
      ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α + β) * F t
  have hev_op : jacobiObstructionOp α β (n + 1) F =ᶠ[𝓝 x] D := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    dsimp only [D]
    rw [jacobiObstructionOp_def, hiter2F_eq t ht, hderivF_eq t ht]
  have hd_D : HasDerivAt D
      ((1 - x ^ 2) * v'' x + (α - β - 1 + (α + β - 3) * x) * v' x +
        ((n : ℝ) + 2) * ((n : ℝ) + α + β) * v x) x := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * v' t)
        ((-2 * x) * v' x + (1 - x ^ 2) * v'' x) x := by
      have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x :=
        (((hasDerivAt_id x).pow 2).const_sub 1).congr_deriv (by simp)
      exact hpoly.mul (hv'_deriv x hx)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (α - β - 1 + (α + β - 1) * t) * v t)
        ((α + β - 1) * v x + (α - β - 1 + (α + β - 1) * x) * v' x) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ α - β - 1 + (α + β - 1) * t) (α + β - 1) x :=
        (((hasDerivAt_id x).const_mul (α + β - 1)).const_add (α - β - 1)).congr_deriv (by simp)
      exact hlin.mul (hv_deriv x hx)
    have hd3 : HasDerivAt (fun t : ℝ ↦ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α + β) * F t)
        (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α + β) * v x) x :=
      (hF_deriv x hx).const_mul _
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    push_cast
    ring
  rw [(hd_D.congr_of_eventuallyEq hev_op).deriv, hderivF_eq x hx]
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hode := congrArg (Polynomial.eval x) (Polynomial.jacobiPoly_ode ℝ (α + 1) β n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at hode
  have hP'' : (1 - x ^ 2) * P.derivative.derivative.eval x =
      -(β - (α + 1) - (α + 1 + β + 2) * x) * P.derivative.eval x -
        (n : ℝ) * ((n : ℝ) + (α + 1) + β + 1) * P.eval x := by
    dsimp only [P]
    linear_combination hode
  dsimp only [v'', v', v, h', h]
  calc (1 - x ^ 2) * (c * w x * ((-α / (1 - x) ^ 2 - β / (1 + x) ^ 2 +
          (-α / (1 - x) + β / (1 + x)) ^ 2) * P.eval x +
        2 * (-α / (1 - x) + β / (1 + x)) * P.derivative.eval x +
        P.derivative.derivative.eval x)) +
      (α - β - 1 + (α + β - 3) * x) * (c * w x *
        ((-α / (1 - x) + β / (1 + x)) * P.eval x + P.derivative.eval x)) +
      ((n : ℝ) + 2) * ((n : ℝ) + α + β) * (c * w x * P.eval x)
      = c * w x * (((1 - x ^ 2) * P.derivative.derivative.eval x) +
          (2 * (1 - x ^ 2) * (-α / (1 - x) + β / (1 + x)) +
            (α - β - 1 + (α + β - 3) * x)) * P.derivative.eval x +
          ((1 - x ^ 2) * (-α / (1 - x) ^ 2 - β / (1 + x) ^ 2 +
              (-α / (1 - x) + β / (1 + x)) ^ 2) +
            (α - β - 1 + (α + β - 3) * x) * (-α / (1 - x) + β / (1 + x)) +
            ((n : ℝ) + 2) * ((n : ℝ) + α + β)) * P.eval x) := by ring
    _ = c * w x * ((2 * α / (1 - x)) * P.eval x) := by
          rw [hP'']
          congr 1
          have hc1 : -(β - (α + 1) - (α + 1 + β + 2) * x) +
              (2 * (1 - x ^ 2) * (-α / (1 - x) + β / (1 + x)) +
                (α - β - 1 + (α + β - 3) * x)) = 0 := by
            field_simp [h1x.ne', hx1.ne']
            ring
          have hc0 : -(n : ℝ) * ((n : ℝ) + (α + 1) + β + 1) +
              ((1 - x ^ 2) * (-α / (1 - x) ^ 2 - β / (1 + x) ^ 2 +
                  (-α / (1 - x) + β / (1 + x)) ^ 2) +
                (α - β - 1 + (α + β - 3) * x) * (-α / (1 - x) + β / (1 + x)) +
                ((n : ℝ) + 2) * ((n : ℝ) + α + β)) = 2 * α / (1 - x) := by
            field_simp [h1x.ne', hx1.ne']
            ring
          calc -(β - (α + 1) - (α + 1 + β + 2) * x) * P.derivative.eval x -
                (n : ℝ) * ((n : ℝ) + (α + 1) + β + 1) * P.eval x +
                (2 * (1 - x ^ 2) * (-α / (1 - x) + β / (1 + x)) +
                  (α - β - 1 + (α + β - 3) * x)) * P.derivative.eval x +
                ((1 - x ^ 2) * (-α / (1 - x) ^ 2 - β / (1 + x) ^ 2 +
                    (-α / (1 - x) + β / (1 + x)) ^ 2) +
                  (α - β - 1 + (α + β - 3) * x) * (-α / (1 - x) + β / (1 + x)) +
                  ((n : ℝ) + 2) * ((n : ℝ) + α + β)) * P.eval x
              = (-(β - (α + 1) - (α + 1 + β + 2) * x) +
                  (2 * (1 - x ^ 2) * (-α / (1 - x) + β / (1 + x)) +
                    (α - β - 1 + (α + β - 3) * x))) * P.derivative.eval x +
                (-(n : ℝ) * ((n : ℝ) + (α + 1) + β + 1) +
                  ((1 - x ^ 2) * (-α / (1 - x) ^ 2 - β / (1 + x) ^ 2 +
                      (-α / (1 - x) + β / (1 + x)) ^ 2) +
                    (α - β - 1 + (α + β - 3) * x) * (-α / (1 - x) + β / (1 + x)) +
                    ((n : ℝ) + 2) * ((n : ℝ) + α + β))) * P.eval x := by ring
            _ = 0 * P.derivative.eval x + (2 * α / (1 - x)) * P.eval x := by rw [hc1, hc0]
            _ = 2 * α / (1 - x) * P.eval x := by ring
    _ = 2 * α / (1 - x) * (c * w x * P.eval x) := by ring

/-- Closure of the homogeneous differential equation at `α = 0` (`\ref{sec:general}`):
`𝒟_{n+1} F_{n+1}^{(0, β)}(x) = 0` for `-1 < β` and `x ∈ (-1, 1)`. -/
theorem jacobiObstructionOp_cumulEndpointKernel_zero_left {β : ℝ} (hβ : -1 < β) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    jacobiObstructionOp 0 β (n + 1) (cumulEndpointKernel 0 β n) x = 0 := by
  have hev : cumulEndpointKernel 0 β n =ᶠ[𝓝 x] jacobiRadau β (n + 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact cumulEndpointKernel_zero_left_eq_jacobiRadau hβ n (Set.Ioo_subset_Icc_self ht)
  have hd1 : deriv (cumulEndpointKernel 0 β n) x = deriv (jacobiRadau β (n + 1)) x :=
    hev.deriv_eq
  have hd2 : iteratedDeriv 2 (cumulEndpointKernel 0 β n) x =
      iteratedDeriv 2 (jacobiRadau β (n + 1)) x :=
    hev.iteratedDeriv_eq 2
  rw [jacobiObstructionOp_def, hd1, hd2, hev.eq_of_nhds]
  have hode := jacobiRadau_ode hβ (by omega : 1 ≤ n + 1) hx.1
  rw [radauFreq_sq hβ (n + 1)] at hode
  linear_combination hode

/-- General weighted Jacobi differentiation identity
(`\eqref{eq:general-weighted-differentiation}`):
`d/dt ((1 + t)^{β + 1} P_n^{(α, β + 1)}(t))|_{t = x} = (n + β + 1) (1 + x)^β P_n^{(α + 1, β)}(x)`
for `-1 < x`. -/
theorem hasDerivAt_general_weighted_jacobiPoly (α β : ℝ) (n : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt
      (fun t ↦ (1 + t) ^ (β + 1) * (Polynomial.jacobiPoly ℝ α (β + 1) n).eval t)
      (((n : ℝ) + β + 1) * (1 + x) ^ β * (Polynomial.jacobiPoly ℝ (α + 1) β n).eval x) x := by
  have hx1 : 0 < 1 + x := by linarith
  have hdrpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (β + 1)) ((β + 1) * (1 + x) ^ β) x :=
    (((hasDerivAt_id x).const_add 1).rpow_const (Or.inl hx1.ne')).congr_deriv
      (by simp [add_sub_cancel_right])
  have hdpoly := (Polynomial.jacobiPoly ℝ α (β + 1) n).hasDerivAt x
  refine (hdrpow.mul hdpoly).congr_deriv ?_
  have hr : (1 + x) ^ (β + 1) = (1 + x) ^ β * (x + 1) := by
    rw [Real.rpow_add hx1, Real.rpow_one, add_comm 1 x]
  have hshift := congrArg (Polynomial.eval x)
    (Polynomial.jacobiPoly_differential_shift ℝ α (β + 1) n)
  simp only [eval_add, eval_mul, eval_X, eval_one, eval_C, add_sub_cancel_right] at hshift
  rw [hr]
  calc (β + 1) * (1 + x) ^ β * (Polynomial.jacobiPoly ℝ α (β + 1) n).eval x +
        (1 + x) ^ β * (x + 1) * (Polynomial.jacobiPoly ℝ α (β + 1) n).derivative.eval x
      = (1 + x) ^ β * ((x + 1) * (Polynomial.jacobiPoly ℝ α (β + 1) n).derivative.eval x +
          (β + 1) * (Polynomial.jacobiPoly ℝ α (β + 1) n).eval x) := by ring
    _ = (1 + x) ^ β * (((n : ℝ) + β + 1) * (Polynomial.jacobiPoly ℝ (α + 1) β n).eval x) := by
          rw [hshift]
          ring
    _ = ((n : ℝ) + β + 1) * (1 + x) ^ β * (Polynomial.jacobiPoly ℝ (α + 1) β n).eval x := by
          ring

end GeneralParameterObstruction

end Papers.arxiv_2609_13030
