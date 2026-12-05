module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Xiaoqian Gong, Alexander Keimer,
   "Analysis of the long-term behavior of the "Bando--follow-the-leader'' car-following model",
   arXiv:2603.00300, https://arxiv.org/abs/2603.00300. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00300.Model
public import Papers.arxiv_2603_00300.WellPosedness
public import Papers.arxiv_2603_00300.Equilibrium
public import Papers.arxiv_2603_00300.PhasePlane
public import Papers.arxiv_2603_00300.Convergence
public import Papers.arxiv_2603_00300.MultiVehicleConvergence

import Papers.arxiv_2603_00300.FiniteHorizon
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Joint Non-Vacuity Witness on the Intended Domain

This module verifies that the hypotheses of the long-term convergence theorems in
`arXiv:2603.00300v1` (`ex_article.tex`) are jointly non-vacuously satisfiable on a concrete
hyperbolic-tangent optimal velocity carrier (`exampleOptimalVelocity`) together with concrete
global two-vehicle (`IsTwoVehicleSol`) and $3$-vehicle (`IsBandoFtLSol`, $N = 2$) solutions.

Specifically, for $V = \text{exampleOptimalVelocity}(v_{\max} = 20,\, l = 1,\, c = 1,\,
d_s = 200)$ with $(\alpha, \beta, v^*) = (13, 500000, 10)$, initial headways
$(h_0, h_1) = (200, 199.2)$, and initial velocities $(v_0, v_1, v_2) = (10, 10, 10)$, we verify
simultaneously:

1. `SatisfiesBetaAssump` (Assumption 5) and `SatisfiesAlphaAssump` (Assumption 6) on the full
   invariant interval $[d_{\min}, h_{\max}]$ of `twoVehicle_tendsto_equilibrium_of_lyapunovE` and
   `twoVehicle_quantitative_exp_decay`;
2. `twoVehicle_tendsto_equilibrium_of_lyapunovE` (Theorem 4.5 / `thm_E_equilibrium`) and
   `twoVehicle_quantitative_exp_decay` (Theorem 4.7 / `thm: main2`) applied to a concrete global
   `IsTwoVehicleSol`;
3. `bandoFtL_tendsto_equilibrium` (Theorem 4.9 / `thm:generalization`, $N = 2$ followers) with all
   hypotheses (`hh₀_pos`, `hInit`, `hChain`, uniform upper bound `hh_le_all`, and
   `SatisfiesAlphaAssump`) satisfied on a concrete global `IsBandoFtLSol`;
4. `IsRelativeEquilibrium` (Lemma 3.11 / `def: equilibrium`) for every $N \in \mathbb{N}$.

## Source correspondence

* `ex_article.tex`, `rem:optimal_velocity`, `def: equilibrium`, `assump_1`, `assump_2`,
  `thm_E_equilibrium`, `thm: main2`, `thm:generalization`.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2603_00300

private lemma exp_one_ge_two : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ)
  linarith

private lemma exp_two_ge_six : (6 : ℝ) ≤ Real.exp 2 := by
  have h1 : (11 / 10 : ℝ) ≤ Real.exp (1 / 10) := by
    have := Real.add_one_le_exp (1 / 10 : ℝ)
    linarith
  have h20 : ((11 / 10 : ℝ)) ^ 20 ≤ (Real.exp (1 / 10)) ^ 20 :=
    pow_le_pow_left₀ (by norm_num) h1 20
  have hexp : (Real.exp (1 / 10)) ^ 20 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at h20
  linarith [show (6 : ℝ) ≤ (11 / 10 : ℝ) ^ 20 by norm_num]

private lemma exp_eight_fifths_ge_four : (4 : ℝ) ≤ Real.exp (8 / 5) := by
  have h1 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by
    have := Real.add_one_le_exp (1 / 5 : ℝ)
    linarith
  have h8 : ((6 / 5 : ℝ)) ^ 8 ≤ (Real.exp (1 / 5)) ^ 8 :=
    pow_le_pow_left₀ (by norm_num) h1 8
  have hexp : (Real.exp (1 / 5)) ^ 8 = Real.exp (8 / 5) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at h8
  linarith [show (4 : ℝ) ≤ (6 / 5 : ℝ) ^ 8 by norm_num]

private lemma exp_eight_fifths_le : Real.exp (8 / 5) ≤ 27 / 5 := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
    have := Real.add_one_le_exp (-1 / 10 : ℝ)
    linarith
  have h16 : ((9 / 10 : ℝ)) ^ 16 ≤ (Real.exp (-1 / 10)) ^ 16 :=
    pow_le_pow_left₀ (by norm_num) h1 16
  have hexp_neg : (Real.exp (-1 / 10)) ^ 16 = Real.exp (-8 / 5) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hexp_neg] at h16
  have hprod : Real.exp (8 / 5) * Real.exp (-8 / 5) = 1 := by
    rw [← Real.exp_add, show (8 : ℝ) / 5 + -8 / 5 = 0 by ring, Real.exp_zero]
  have h_lb : (5 / 27 : ℝ) ≤ Real.exp (-8 / 5) :=
    le_trans (by norm_num : (5 / 27 : ℝ) ≤ (9 / 10 : ℝ) ^ 16) h16
  nlinarith [Real.exp_pos (8 / 5 : ℝ)]

private lemma cosh_le_of_abs_le_eight_fifths {u : ℝ} (hu : |u| ≤ 8 / 5) :
    Real.cosh u ^ 2 ≤ 8 := by
  have hcosh_mono : MonotoneOn Real.cosh (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
      (fun x _ ↦ (Real.hasDerivAt_cosh x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [(Real.hasDerivAt_cosh x).deriv, Real.sinh_eq]
    have hx_nn : 0 ≤ x := interior_subset hx
    have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hmono : Real.cosh u ≤ Real.cosh (8 / 5) := by
    rw [← Real.cosh_abs u]
    exact hcosh_mono (abs_nonneg u) (by norm_num) hu
  have hcosh_hi : Real.cosh (8 / 5) ≤ 113 / 40 := by
    rw [Real.cosh_eq]
    have hpos : Real.exp (8 / 5) ≤ 27 / 5 := exp_eight_fifths_le
    have hprod : Real.exp (8 / 5) * Real.exp (-8 / 5) = 1 := by
      rw [← Real.exp_add, show (8 : ℝ) / 5 + -8 / 5 = 0 by ring, Real.exp_zero]
    have hneg : Real.exp (-8 / 5) ≤ 1 / 4 := by
      nlinarith [exp_eight_fifths_ge_four, Real.exp_pos (-8 / 5 : ℝ)]
    linarith
  have hcosh_le : Real.cosh u ≤ 113 / 40 := le_trans hmono hcosh_hi
  have hcosh_nn : 0 ≤ Real.cosh u := (Real.cosh_pos u).le
  nlinarith

private lemma quadMinHeadway_ge_of {α β vMax h₀ c : ℝ} (hα : 0 < α)
    (hquad : 0 ≤ -α * c ^ 2 + headwayQuadCoeffMin α β vMax h₀ * c + β) :
    c ≤ quadMinHeadway α β vMax h₀ := by
  rw [quadMinHeadway_def]
  set A₀ := headwayQuadCoeffMin α β vMax h₀
  rw [le_div_iff₀ (by positivity)]
  by_cases hlin : 2 * α * c - A₀ ≤ 0
  · linarith [Real.sqrt_nonneg (A₀ ^ 2 + 4 * α * β)]
  · push Not at hlin
    have hsq : (2 * α * c - A₀) ^ 2 ≤ A₀ ^ 2 + 4 * α * β := by
      have h1 : (2 * α * c - A₀) ^ 2 ≤ A₀ ^ 2 + 4 * α * β ↔
          0 ≤ 4 * α * (-α * c ^ 2 + A₀ * c + β) := by
        constructor <;> intro h <;> linarith
      rw [h1]
      exact mul_nonneg (by positivity) hquad
    have hsqrt : 2 * α * c - A₀ ≤ Real.sqrt (A₀ ^ 2 + 4 * α * β) := by
      calc 2 * α * c - A₀
          = Real.sqrt ((2 * α * c - A₀) ^ 2) := (Real.sqrt_sq hlin.le).symm
        _ ≤ Real.sqrt (A₀ ^ 2 + 4 * α * β) := Real.sqrt_le_sqrt hsq
    linarith

private lemma quadMaxHeadway_le_of_witness {α β vBarMax h₀ d : ℝ} (hα : 0 < α)
    (hlin : headwayQuadCoeffMax α β vBarMax h₀ ≤ 2 * α * d)
    (hquad : -α * d ^ 2 + headwayQuadCoeffMax α β vBarMax h₀ * d + β ≤ 0) :
    quadMaxHeadway α β vBarMax h₀ ≤ d := by
  rw [quadMaxHeadway_def]
  set B₀ := headwayQuadCoeffMax α β vBarMax h₀
  rw [div_le_iff₀ (by positivity)]
  have hsq : Real.sqrt (B₀ ^ 2 + 4 * α * β) ≤ 2 * α * d - B₀ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have h1 : B₀ ^ 2 + 4 * α * β ≤ (2 * α * d - B₀) ^ 2 ↔
        4 * α * (-α * d ^ 2 + B₀ * d + β) ≤ 0 := by
      constructor <;> intro h <;> linarith
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad
  linarith


private noncomputable abbrev witnessV : OptimalVelocityFn :=
  exampleOptimalVelocity (vMax := 20) (l := 1) (c := 1) (ds := 200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma witnessV_tanh201_lt1 : Real.tanh 201 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-201 : ℝ)]

private lemma witnessV_tanh201_gt : (99999 / 100000 : ℝ) < Real.tanh 201 := by
  have hexp201_ge : (100000 : ℝ) ≤ Real.exp 201 := by
    have h1 : (2 : ℝ) ^ 17 ≤ Real.exp 17 := by
      have hpow := pow_le_pow_left₀ (by norm_num) exp_one_ge_two 17
      have hexp : (Real.exp 1) ^ 17 = Real.exp 17 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      linarith
    have h2 : Real.exp 17 ≤ Real.exp 201 := Real.exp_le_exp.mpr (by norm_num)
    linarith [show (100000 : ℝ) ≤ (2 : ℝ) ^ 17 by norm_num]
  rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
  have hprod : Real.exp 201 * Real.exp (-201) = 1 := by rw [← Real.exp_add]; simp
  have hneg : Real.exp (-201) ≤ 1 / 100000 := by
    nlinarith [hexp201_ge, Real.exp_pos (-201 : ℝ)]
  linarith

private lemma witnessV_zero_lt_ten : witnessV 0 < 10 := by
  have hden_lo : (199999 / 100000 : ℝ) < 1 + Real.tanh 201 := by linarith [witnessV_tanh201_gt]
  have hden_hi : 1 + Real.tanh 201 < 2 := by linarith [witnessV_tanh201_lt1]
  have htanh_neg200 : Real.tanh (-200) < 0 := by
    rw [Real.tanh_neg, neg_lt_zero, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_pos (by linarith [Real.exp_lt_exp.mpr (show (-200 : ℝ) < 200 by norm_num)])
      (Real.cosh_pos _)
  dsimp [witnessV]
  rw [exampleOptimalVelocity_apply]
  have h1 : 1 * (0 : ℝ) - 200 = -200 := by ring
  have h2 : (1 : ℝ) + 200 = 201 := by norm_num
  rw [h1, h2, div_lt_iff₀ (by linarith)]
  linarith

private lemma witnessV_zero_lt_999 : witnessV 0 < 999 / 100 := by
  have hden_lo : (199999 / 100000 : ℝ) < 1 + Real.tanh 201 := by linarith [witnessV_tanh201_gt]
  have hden_hi : 1 + Real.tanh 201 < 2 := by linarith [witnessV_tanh201_lt1]
  dsimp [witnessV]
  rw [exampleOptimalVelocity_apply]
  have h1 : 1 * (0 : ℝ) - 200 = -200 := by ring
  have h2 : (1 : ℝ) + 200 = 201 := by norm_num
  rw [h1, h2, div_lt_iff₀ (by linarith)]
  have htanh_neg_lo : Real.tanh (-200) ≤ -9 / 10 := by
    rw [Real.tanh_neg]
    have hpos_ge : (9 / 10 : ℝ) ≤ Real.tanh 200 := by
      rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
      have h200 : (1000 : ℝ) ≤ Real.exp 200 := by
        have h1' : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
          have hp := pow_le_pow_left₀ (by norm_num) exp_one_ge_two 10
          have hexp : (Real.exp 1) ^ 10 = Real.exp 10 := by
            rw [← Real.exp_nat_mul]; congr 1; norm_num
          linarith
        have h2' : Real.exp 10 ≤ Real.exp 200 := Real.exp_le_exp.mpr (by norm_num)
        linarith [show (1000 : ℝ) ≤ (2 : ℝ) ^ 10 by norm_num]
      have hprod : Real.exp 200 * Real.exp (-200) = 1 := by rw [← Real.exp_add]; simp
      have hneg : Real.exp (-200) ≤ 1 / 1000 := by nlinarith [h200, Real.exp_pos (-200 : ℝ)]
      linarith
    linarith
  linarith [witnessV_tanh201_lt1]

private lemma witnessV_200_gt : (9999 / 1000 : ℝ) < witnessV 200 := by
  have hden_lo : (199999 / 100000 : ℝ) < 1 + Real.tanh 201 := by linarith [witnessV_tanh201_gt]
  have hden_hi : 1 + Real.tanh 201 < 2 := by linarith [witnessV_tanh201_lt1]
  dsimp [witnessV]
  rw [exampleOptimalVelocity_apply]
  have h1 : 1 * (200 : ℝ) - 200 = 0 := by ring
  have h2 : (1 : ℝ) + 200 = 201 := by norm_num
  rw [h1, h2, Real.tanh_zero, zero_add, lt_div_iff₀ (by linarith)]
  nlinarith [witnessV_tanh201_gt]

private lemma witnessV_200_lt10 : witnessV 200 < 10 := by
  have hden_lo : (199999 / 100000 : ℝ) < 1 + Real.tanh 201 := by linarith [witnessV_tanh201_gt]
  dsimp [witnessV]
  rw [exampleOptimalVelocity_apply]
  have h1 : 1 * (200 : ℝ) - 200 = 0 := by ring
  have h2 : (1 : ℝ) + 200 = 201 := by norm_num
  rw [h1, h2, Real.tanh_zero, zero_add, div_lt_iff₀ (by linarith)]
  linarith [witnessV_tanh201_lt1]

private lemma witnessV_20001_gt : (1001 / 100 : ℝ) < witnessV (20001 / 100) := by
  have hden_hi : 1 + Real.tanh 201 < 2 := by linarith [witnessV_tanh201_lt1]
  have hden_lo : (199999 / 100000 : ℝ) < 1 + Real.tanh 201 := by linarith [witnessV_tanh201_gt]
  dsimp [witnessV]
  rw [exampleOptimalVelocity_apply]
  have h1 : 1 * (20001 / 100 : ℝ) - 200 = 1 / 100 := by norm_num
  have h2 : (1 : ℝ) + 200 = 201 := by norm_num
  rw [h1, h2, lt_div_iff₀ (by linarith)]
  have htanh_small : (1 / 300 : ℝ) < Real.tanh (1 / 100) := by
    rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
    have h_lo : (101 / 100 : ℝ) ≤ Real.exp (1 / 100) := by
      have := Real.add_one_le_exp (1 / 100 : ℝ); linarith
    have h_hi : Real.exp (1 / 100) ≤ 27 / 8 := by
      have : Real.exp (1 / 100) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have he1 : Real.exp 1 ≤ 27 / 8 := by
        have ha : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
          have := Real.add_one_le_exp (-1 / 3 : ℝ); linarith
        have h3 : ((2 / 3 : ℝ)) ^ 3 ≤ (Real.exp (-1 / 3)) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) ha 3
        have he : (Real.exp (-1 / 3)) ^ 3 = Real.exp (-1) := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        rw [he] at h3
        have hp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (1 : ℝ), show (8 / 27 : ℝ) ≤ (2 / 3 : ℝ) ^ 3 by norm_num]
      linarith
    have hprod : Real.exp (1 / 100) * Real.exp (-1 / 100) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    have hneg : Real.exp (-1 / 100) ≤ 100 / 101 := by
      nlinarith [Real.exp_pos (-1 / 100 : ℝ)]
    linarith
  nlinarith

private lemma witnessV_20001_lt_vMax : witnessV (20001 / 100) < witnessV.vMax := by
  have hden_lo : (199999 / 100000 : ℝ) < 1 + Real.tanh 201 := by linarith [witnessV_tanh201_gt]
  dsimp [witnessV]
  rw [exampleOptimalVelocity_apply, exampleOptimalVelocity_vMax]
  have h1 : 1 * (20001 / 100 : ℝ) - 200 = 1 / 100 := by norm_num
  have h2 : (1 : ℝ) + 200 = 201 := by norm_num
  rw [h1, h2, div_lt_iff₀ (by linarith)]
  have htl : Real.tanh (1 / 100) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-1 / 100 : ℝ)]
  linarith

private lemma witnessV_box_conds :
    SatisfiesBetaAssump witnessV 500000 (992 / 5) (1003 / 5) ∧
    SatisfiesAlphaAssump witnessV 13 500000 (992 / 5) (1003 / 5) := by
  have hden_lo : (199999 / 100000 : ℝ) < 1 + Real.tanh 201 := by linarith [witnessV_tanh201_gt]
  have hden_hi : 1 + Real.tanh 201 < 2 := by linarith [witnessV_tanh201_lt1]
  have hdV_bnds : ∀ h ∈ Icc (992 / 5 : ℝ) (1003 / 5),
      (5 / 4 : ℝ) ≤ witnessV.derivFun h ∧ witnessV.derivFun h ≤ 32 / 3 := by
    intro h hh
    dsimp [witnessV]
    rw [exampleOptimalVelocity_deriv]
    have h12 : 1 * h - 200 = h - 200 := by ring
    have h201 : (1 : ℝ) + 200 = 201 := by norm_num
    rw [h12, h201]
    have hpref_lo : 10 ≤ 1 * (20 : ℝ) / (1 + Real.tanh 201) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hpref_hi : 1 * (20 : ℝ) / (1 + Real.tanh 201) ≤ 32 / 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have habs : |h - 200| ≤ 8 / 5 := abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hcosh2 := cosh_le_of_abs_le_eight_fifths habs
    have hcosh_ge1 : 1 ≤ Real.cosh (h - 200) ^ 2 := by
      have := Real.one_le_cosh (h - 200); nlinarith
    refine ⟨?_, ?_⟩
    · have hinv_lo : (1 / 8 : ℝ) ≤ 1 / Real.cosh (h - 200) ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos (Real.cosh_pos _))]; linarith
      nlinarith
    · have hinv_hi : 1 / Real.cosh (h - 200) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (Real.cosh_pos _))]; exact hcosh_ge1
      nlinarith
  refine ⟨fun h hh ↦ ?_, fun h hh ↦ ?_⟩
  · have hdV := (hdV_bnds h hh).2
    have hsq : h ^ 2 ≤ (1003 / 5 : ℝ) ^ 2 := by
      calc h ^ 2 = h * h := by ring
        _ ≤ (1003 / 5 : ℝ) * (1003 / 5) :=
            mul_le_mul hh.2 hh.2 (by linarith [hh.1]) (by norm_num)
        _ = (1003 / 5 : ℝ) ^ 2 := by ring
    calc witnessV.derivFun h * h ^ 2
        ≤ (32 / 3 : ℝ) * (1003 / 5 : ℝ) ^ 2 := mul_le_mul hdV hsq (sq_nonneg h) (by norm_num)
      _ ≤ 500000 := by norm_num
  · obtain ⟨hdV_lo, hdV_hi⟩ := hdV_bnds h hh
    have hh_sq_ge : (992 / 5 : ℝ) ^ 2 ≤ h ^ 2 := by
      calc (992 / 5 : ℝ) ^ 2 = (992 / 5 : ℝ) * (992 / 5) := by ring
        _ ≤ h * h := mul_le_mul hh.1 hh.1 (by norm_num) (by linarith [hh.1])
        _ = h ^ 2 := by ring
    have hh_sq_le : h ^ 2 ≤ (1003 / 5 : ℝ) ^ 2 := by
      calc h ^ 2 = h * h := by ring
        _ ≤ (1003 / 5 : ℝ) * (1003 / 5) :=
            mul_le_mul hh.2 hh.2 (by linarith [hh.1]) (by norm_num)
        _ = (1003 / 5 : ℝ) ^ 2 := by ring
    have hbeta_hi : (500000 : ℝ) / h ^ 2 < 13 := by
      rw [div_lt_iff₀ (sq_pos_of_pos (by linarith [hh.1]))]
      calc (500000 : ℝ) < 13 * (992 / 5 : ℝ) ^ 2 := by norm_num
        _ ≤ 13 * h ^ 2 := mul_le_mul_of_nonneg_left hh_sq_ge (by norm_num)
    have hbeta_lo : (500000 : ℝ) / (1003 / 5) ^ 2 ≤ 500000 / h ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by linarith [hh.1])) hh_sq_le
    refine ⟨max_lt (by linarith) hbeta_hi, ?_⟩
    linarith

/-- Joint non-vacuity witness on the intended domain for `exampleOptimalVelocity` with
$(v_{\max}, l, c, d_s) = (20, 1, 1, 200)$ and $(\alpha, \beta, v^*) = (13, 500000, 10)$:
both the two-vehicle convergence theorems (`twoVehicle_tendsto_equilibrium_of_lyapunovE` and
`twoVehicle_quantitative_exp_decay` on the full invariant interval $[d_{\min}, h_{\max}]$) and
the $N + 1$-vehicle convergence theorem (`bandoFtL_tendsto_equilibrium` for $N = 2$ with
$(h_0, h_1) = (200, 996/5)$ and $(v_0, v_1, v_2) = (10, 10, 10)$), together with
`IsRelativeEquilibrium` for all $N \in \mathbb{N}$, are jointly satisfied by concrete global
ODE trajectories. -/
theorem intendedDomain_joint_nonvacuity_witness :
    let V := exampleOptimalVelocity (vMax := 20) (l := 1) (c := 1) (ds := 200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let α : ℝ := 13
    let β : ℝ := 500000
    let vStar : ℝ := 10
    let xLead₀ : ℝ := 0
    let x₀ : ℝ := -201
    let v₀ : ℝ := 10
    let xInit : Fin 3 → ℝ := ![0, -201, -2006 / 5]
    let vInit : Fin 3 → ℝ := ![10, 10, 10]
    let dMinVal := min (hMin α β V.vMax (xLead₀ - x₀ - 1) (V.invVel vStar))
      (quadMinHeadway α β V.vMax (V.invVel vStar))
    let hMaxVal := max (hMax α β vStar (xLead₀ - x₀ - 1) (V.invVel vStar))
      (quadMaxHeadway α β vStar (V.invVel vStar))
    let hSeq : ℕ → ℝ := fun j ↦
      if hj : j < 2 then xInit ⟨j, Nat.lt_succ_of_lt hj⟩ - xInit ⟨j + 1, Nat.succ_lt_succ hj⟩ - 1
      else 1
    0 < α ∧ 0 < β ∧ vStar ∈ Ioo (V 0) V.vMax ∧
    SatisfiesBetaAssump V β dMinVal hMaxVal ∧
    SatisfiesAlphaAssump V α β dMinVal hMaxVal ∧
    (∃ xLead x v : ℝ → ℝ,
      IsTwoVehicleSol α β 1 V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v ∧
      Tendsto v atTop (𝓝 vStar) ∧
      Tendsto (headway 1 xLead x) atTop (𝓝 (V.invVel vStar)) ∧
      Tendsto (lyapunovE V vStar 1 xLead x) atTop (𝓝 0) ∧
      0 < α - β / dMinVal ^ 2 ∧
      (∀ t : ℝ, 0 ≤ t →
        lyapunovF V vStar 1 xLead x v t ≤
          lyapunovF V vStar 1 xLead x v 0 * Real.exp (-(α - β / dMinVal ^ 2) * t)) ∧
      (∀ t : ℝ, 0 ≤ t →
        |v t - vStar| ≤
          (|V (xLead₀ - x₀ - 1) - vStar| + |v₀ - vStar| + |V (xLead₀ - x₀ - 1) - v₀|) *
            Real.exp (-((1 / 2 : ℝ) * (α - β / dMinVal ^ 2)) * t)) ∧
      (∀ t : ℝ, 0 ≤ t →
        |headway 1 xLead x t - V.invVel vStar| ≤
          2 * (|V (xLead₀ - x₀ - 1) - vStar| + |v₀ - vStar| + |V (xLead₀ - x₀ - 1) - v₀|) /
            (α - β / dMinVal ^ 2) *
            Real.exp (-((1 / 2 : ℝ) * (α - β / dMinVal ^ 2)) * t))) ∧
    (∃ xN vN : Fin 3 → ℝ → ℝ,
      (∀ T : ℝ, 0 < T → IsBandoFtLSol α β 1 V T (fun _ ↦ vStar) xInit vInit xN vN) ∧
      (∀ (k : ℕ) (hk : k < 2),
        0 < xInit ⟨k, Nat.lt_succ_of_lt hk⟩ - xInit ⟨k + 1, Nat.succ_lt_succ hk⟩ - 1) ∧
      (∀ (k : ℕ) (hk : k < 2),
        vInit ⟨k + 1, Nat.succ_lt_succ hk⟩ ∈
          Icc (V (inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq k)) V.vMax) ∧
      (∀ k : ℕ, k < 2 →
        hSeq k ≤ Nat.rec (V.invVel vStar)
          (fun j _ ↦ inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq j) k) ∧
      (∀ (k : ℕ) (hk : k < 2) (t : ℝ), 0 ≤ t →
        xN ⟨k, Nat.lt_succ_of_lt hk⟩ t - xN ⟨k + 1, Nat.succ_lt_succ hk⟩ t - 1 ≤ 1003 / 5) ∧
      SatisfiesAlphaAssump V α β (inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq 1)
        (1003 / 5) ∧
      (∀ (k : ℕ) (hk : k < 2),
        Tendsto (vN ⟨k + 1, Nat.succ_lt_succ hk⟩) atTop (𝓝 vStar) ∧
        Tendsto (fun t ↦ xN ⟨k, Nat.lt_succ_of_lt hk⟩ t -
          xN ⟨k + 1, Nat.succ_lt_succ hk⟩ t - 1) atTop (𝓝 (V.invVel vStar)))) ∧
    ∀ N : ℕ, ∃ eqState : (Fin N → ℝ) × (Fin N → ℝ),
      IsRelativeEquilibrium α β vStar V eqState.1 eqState.2 := by
  intro V α β vStar xLead₀ x₀ v₀ xInit vInit dMinVal hMaxVal hSeq
  have hV0_lt10 : V 0 < 10 := witnessV_zero_lt_ten
  have hV0_lt999 : V 0 < 999 / 100 := witnessV_zero_lt_999
  have hvStar_ioo : vStar ∈ Ioo (V 0) V.vMax := by
    refine ⟨hV0_lt10, ?_⟩
    rw [show V.vMax = 20 from exampleOptimalVelocity_vMax _ _ _ _]
    norm_num
  have hV200_gt : (9999 / 1000 : ℝ) < V 200 := witnessV_200_gt
  have hV200_lt10 : V 200 < 10 := witnessV_200_lt10
  have hV20001_gt : (1001 / 100 : ℝ) < V (20001 / 100) := witnessV_20001_gt
  have hStar_gt200 : 200 < V.invVel vStar := by
    have hvMax20 : V.vMax = 20 := exampleOptimalVelocity_vMax _ _ _ _
    rw [← V.invVel_apply (h := 200) (by norm_num) (by rw [hvMax20]; linarith)]
    exact (V.invVel_lt_iff ⟨V.monotoneOn le_rfl (by norm_num) (by norm_num),
      by rw [hvMax20]; linarith⟩ ⟨hvStar_ioo.1.le, hvStar_ioo.2⟩).mpr hV200_lt10
  have hStar_lt : V.invVel vStar < 20001 / 100 := by
    have hmem10 : vStar ∈ Ico (V 0) V.vMax := ⟨hvStar_ioo.1.le, hvStar_ioo.2⟩
    have hlt_vMax : V (20001 / 100) < V.vMax := witnessV_20001_lt_vMax
    rw [← V.invVel_apply (h := 20001 / 100) (by norm_num) hlt_vMax]
    refine (V.invVel_lt_iff hmem10 ⟨V.monotoneOn le_rfl (by norm_num) (by norm_num),
      hlt_vMax⟩).mpr ?_
    linarith
  have hInv1001_lt : V.invVel (1001 / 100) < 20001 / 100 := by
    have hvMax20 : V.vMax = 20 := exampleOptimalVelocity_vMax _ _ _ _
    have hmem : (1001 / 100 : ℝ) ∈ Ico (V 0) V.vMax :=
      ⟨by linarith, by rw [hvMax20]; norm_num⟩
    have hlt_vMax : V (20001 / 100) < V.vMax := witnessV_20001_lt_vMax
    rw [← V.invVel_apply (h := 20001 / 100) (by norm_num) hlt_vMax]
    exact (V.invVel_lt_iff hmem ⟨V.monotoneOn le_rfl (by norm_num) (by norm_num), hlt_vMax⟩).mpr
      hV20001_gt
  have hh0_eq : xLead₀ - x₀ - 1 = 200 := by dsimp [xLead₀, x₀]; norm_num
  have hh1_eq : xInit 1 - xInit 2 - 1 = 996 / 5 := by
    simp [xInit]; norm_num
  have hqmin200_ge : (996 / 5 : ℝ) ≤ quadMinHeadway α β V.vMax 200 := by
    refine quadMinHeadway_ge_of (by norm_num) ?_
    have hv20 : V.vMax = 20 := exampleOptimalVelocity_vMax _ _ _ _
    rw [hv20, headwayQuadCoeffMin_def]
    dsimp [α, β]
    norm_num
  have hqmin1992_ge : (992 / 5 : ℝ) ≤ quadMinHeadway α β V.vMax (996 / 5) := by
    refine quadMinHeadway_ge_of (by norm_num) ?_
    have hv20 : V.vMax = 20 := exampleOptimalVelocity_vMax _ _ _ _
    rw [hv20, headwayQuadCoeffMin_def]
    dsimp [α, β]
    norm_num
  have hmin0_ge : (996 / 5 : ℝ) ≤ hMin α β V.vMax 200 (V.invVel vStar) := by
    rw [hMin_def]
    exact le_min hqmin200_ge (le_min (by norm_num) (by linarith))
  have hhSeq0 : hSeq 0 = 200 := by
    change (if (0 : ℕ) < 2 then xInit ⟨0, by norm_num⟩ - xInit ⟨1, by norm_num⟩ - 1 else 1) = 200
    simp [xInit]; norm_num
  have hhSeq1 : hSeq 1 = 996 / 5 := by
    change (if (1 : ℕ) < 2 then xInit ⟨1, by norm_num⟩ - xInit ⟨2, by norm_num⟩ - 1 else 1) =
      996 / 5
    simp [xInit]; norm_num
  have hInd0_ge : (996 / 5 : ℝ) ≤ inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq 0 := by
    change (996 / 5 : ℝ) ≤ hMin α β V.vMax (hSeq 0) (V.invVel vStar)
    rw [hhSeq0]
    exact hmin0_ge
  have hInd1_ge : (992 / 5 : ℝ) ≤ inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq 1 := by
    change (992 / 5 : ℝ) ≤
      min (quadMinHeadway α β V.vMax (hSeq 1))
        (inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq 0)
    rw [hhSeq1]
    exact le_min hqmin1992_ge (le_trans (by norm_num) hInd0_ge)
  have hdMin_ge : (992 / 5 : ℝ) ≤ dMinVal := by
    dsimp [dMinVal]
    rw [hh0_eq]
    refine le_min (by linarith) ?_
    have hmono := quadMinHeadway_monotoneOn (α := α) (β := β) (vMax := V.vMax)
      (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 200)
      (V.invVel_pos hvStar_ioo) hStar_gt200.le
    linarith
  have hMax_le : hMaxVal ≤ 1003 / 5 := by
    have hqmax_star_le : quadMaxHeadway α β vStar (V.invVel vStar) ≤ 1003 / 5 := by
      have hmono := quadMaxHeadway_monotoneOn (α := α) (β := β) (vBarMax := vStar)
        (by norm_num) (by norm_num) (V.invVel_pos hvStar_ioo)
        (by norm_num : (0 : ℝ) < 20001 / 100) hStar_lt.le
      refine le_trans hmono (quadMaxHeadway_le_of_witness (by norm_num) ?_ ?_)
      · rw [headwayQuadCoeffMax_def]; dsimp [α, β, vStar]; norm_num
      · rw [headwayQuadCoeffMax_def]; dsimp [α, β, vStar]; norm_num
    have hqmax_200_le : quadMaxHeadway α β vStar 200 ≤ 1003 / 5 := by
      have hmono := quadMaxHeadway_monotoneOn (α := α) (β := β) (vBarMax := vStar)
        (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 200)
        (V.invVel_pos hvStar_ioo) hStar_gt200.le
      exact le_trans hmono hqmax_star_le
    dsimp [hMaxVal]
    rw [hMax_def, hh0_eq]
    exact max_le (max_le hqmax_200_le (max_le (by norm_num) (by linarith))) hqmax_star_le
  have hbox_conds : SatisfiesBetaAssump V β (992 / 5) (1003 / 5) ∧
      SatisfiesAlphaAssump V α β (992 / 5) (1003 / 5) := witnessV_box_conds
  have hbeta_sub : SatisfiesBetaAssump V β dMinVal hMaxVal :=
    fun h hh ↦ hbox_conds.1 h ⟨le_trans hdMin_ge hh.1, le_trans hh.2 hMax_le⟩
  have halpha_sub : SatisfiesAlphaAssump V α β dMinVal hMaxVal :=
    fun h hh ↦ hbox_conds.2 h ⟨le_trans hdMin_ge hh.1, le_trans hh.2 hMax_le⟩
  have hvStar_bound : ∀ t : ℝ, 0 ≤ t → (fun _ : ℝ ↦ vStar) t ∈ Icc 0 V.vMax :=
    fun _ _ ↦ ⟨by norm_num,
      by rw [show V.vMax = 20 from exampleOptimalVelocity_vMax _ _ _ _]; norm_num⟩
  have hvStar_icc : vStar ∈ Icc 0 V.vMax := hvStar_bound 0 le_rfl
  have hh₀_2v_pos : 0 < xLead₀ - x₀ - 1 := by rw [hh0_eq]; norm_num
  obtain ⟨xLead, x, v, hsol⟩ := exists_global_twoVehicleSol (α := α) (β := β) (l := 1) (V := V)
    (vLead := fun _ ↦ vStar) (xLead₀ := xLead₀) (x₀ := x₀) (v₀ := v₀)
    (by norm_num) (by norm_num) continuousOn_const hvStar_bound
    (by dsimp [v₀]; norm_num) hh₀_2v_pos
  obtain ⟨hv_lim, hh_lim, hE_lim⟩ := twoVehicle_tendsto_equilibrium_of_lyapunovE
    (α := α) (β := β) (l := 1) (vStar := vStar) (xLead₀ := xLead₀) (x₀ := x₀) (v₀ := v₀)
    (V := V) (by norm_num) (by norm_num) hvStar_ioo hvStar_icc hh₀_2v_pos hsol hbeta_sub
  obtain ⟨hrate_pos, hF_dec, hv_dec, hh_dec⟩ := twoVehicle_quantitative_exp_decay
    (α := α) (β := β) (l := 1) (vStar := vStar) (xLead₀ := xLead₀) (x₀ := x₀) (v₀ := v₀)
    (V := V) (by norm_num) (by norm_num) hvStar_ioo hvStar_icc hh₀_2v_pos hsol hbeta_sub halpha_sub
  have hh₀N_pos : ∀ (k : ℕ) (hk : k < 2),
      0 < xInit ⟨k, Nat.lt_succ_of_lt hk⟩ - xInit ⟨k + 1, Nat.succ_lt_succ hk⟩ - 1 := by
    intro k hk; interval_cases k <;> simp [xInit]; norm_num
  have hv₀N_nn : ∀ i : Fin 3, 0 ≤ vInit i := fun i ↦ by fin_cases i <;> simp [vInit]
  obtain ⟨xN, vN, hsolN⟩ := exists_global_bandoFtLSol (N := 2) (α := α) (β := β) (l := 1)
    (V := V) (vLead := fun _ ↦ vStar) (x₀ := xInit) (v₀ := vInit)
    (by norm_num) (by norm_num) continuousOn_const hvStar_bound hv₀N_nn hh₀N_pos
  have hInitN : ∀ (k : ℕ) (hk : k < 2),
      vInit ⟨k + 1, Nat.succ_lt_succ hk⟩ ∈
        Icc (V (inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq k)) V.vMax := by
    intro k hk
    have hpos_k : 0 < inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq k :=
      inductiveMinHeadway_pos (by norm_num) (by norm_num) (V.invVel_pos hvStar_ioo)
        (fun j ↦ by dsimp [hSeq]; split_ifs with hj <;> [exact hh₀N_pos j hj; exact zero_lt_one]) k
    have hle_star : inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq k ≤ V.invVel vStar :=
      inductiveMinHeadway_le_hStarMin k
    have hV_le : V (inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq k) ≤ vStar := by
      calc V (inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq k)
          ≤ V (V.invVel vStar) := V.monotoneOn hpos_k.le (V.invVel_nonneg vStar) hle_star
        _ = vStar := V.apply_invVel ⟨hvStar_ioo.1.le, hvStar_ioo.2⟩
    interval_cases k <;> simp only [vInit] <;>
      refine ⟨hV_le, by rw [show V.vMax = 20 from exampleOptimalVelocity_vMax _ _ _ _]; norm_num⟩
  have hChainN : ∀ k : ℕ, k < 2 →
      hSeq k ≤ Nat.rec (V.invVel vStar)
        (fun j _ ↦ inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq j) k := by
    intro k hk
    interval_cases k
    · change hSeq 0 ≤ V.invVel vStar
      rw [hhSeq0]; exact hStar_gt200.le
    · change hSeq 1 ≤ inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq 0
      rw [hhSeq1]; exact hInd0_ge
  have hh_le_all : ∀ (k : ℕ) (hk : k < 2) (t : ℝ), 0 ≤ t →
      xN ⟨k, Nat.lt_succ_of_lt hk⟩ t - xN ⟨k + 1, Nat.succ_lt_succ hk⟩ t - 1 ≤ 1003 / 5 := by
    have h_pair0 : ∃ x0p x1p v1p : ℝ → ℝ,
        IsTwoVehicleSol α β 1 V (fun _ ↦ vStar) (xInit 0) (xInit 1) (vInit 1) x0p x1p v1p ∧
        (∀ t : ℝ, 0 ≤ t → x0p t = xN 0 t ∧ x1p t = xN 1 t ∧ v1p t = vN 1 t) := by
      obtain ⟨x0p, x1p, v1p, htw1⟩ := exists_global_twoVehicleSol (α := α) (β := β) (l := 1)
        (V := V) (vLead := fun _ ↦ vStar) (xLead₀ := xInit 0) (x₀ := xInit 1) (v₀ := vInit 1)
        (by norm_num) (by norm_num) continuousOn_const hvStar_bound
        (by simp [vInit]) (hh₀N_pos 0 (by norm_num))
      refine ⟨x0p, x1p, v1p, htw1, fun t ht ↦ ?_⟩
      let T := t + 1
      have hT : 0 < T := by linarith
      let xpA : Fin 2 → ℝ → ℝ := ![x0p, x1p]
      let vpA : Fin 2 → ℝ → ℝ := ![fun _ ↦ vStar, v1p]
      let x0p_i : Fin 2 → ℝ := ![xInit 0, xInit 1]
      let v0p_i : Fin 2 → ℝ := ![vInit 0, vInit 1]
      have hsolT := hsolN T hT
      have hpair_pos : ∀ (k : ℕ) (hk : k < 1),
          0 < x0p_i ⟨k, Nat.lt_succ_of_lt hk⟩ - x0p_i ⟨k + 1, Nat.succ_lt_succ hk⟩ - 1 := by
        intro k hk; obtain rfl := Nat.lt_one_iff.mp hk; exact hh₀N_pos 0 (by norm_num)
      have hv0p_nn : ∀ i : Fin 2, 0 ≤ v0p_i i := fun i ↦ by fin_cases i <;> simp [v0p_i, vInit]
      obtain ⟨_, _, _, _, _, _, huniq⟩ := existsUnique_finiteHorizon (N := 1)
        (α := α) (β := β) (l := 1) (T := T) (V := V) (vLead := fun _ ↦ vStar)
        (x₀ := x0p_i) (v₀ := v0p_i) (by norm_num) (by norm_num) hT continuousOn_const
        (fun s hs ↦ hvStar_bound s hs.1) hv0p_nn hpair_pos
      have hsolA : IsBandoFtLSol α β 1 V T (fun _ ↦ vStar) x0p_i v0p_i xpA vpA :=
        { leader_vel := fun _ _ ↦ rfl
          vel_nonneg := fun i s hs ↦ by
            fin_cases i
            · dsimp [vpA, vStar]; norm_num
            · exact htw1.vel_nonneg hs.1
          headway_pos := fun k hk s hs ↦ by
            obtain rfl := Nat.lt_one_iff.mp hk; exact htw1.headway_pos hs.1
          vel_integrable := fun i ↦ by
            fin_cases i
            · exact intervalIntegrable_const
            · exact ContinuousOn.intervalIntegrable_of_Icc hT.le
                fun s hs ↦ (htw1.hasDerivAt_v hs.1).continuousAt.continuousWithinAt
          pos_eq := fun i s hs ↦ by
            fin_cases i
            · change x0p s = xInit 0 + ∫ u in (0 : ℝ)..s, (fun _ ↦ vStar) u
              have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun u hu ↦ htw1.hasDerivAt_xLead
                  (uIcc_subset_Icc ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hu).1)
                intervalIntegrable_const
              rw [hsub, htw1.xLead_zero]
              ring
            · change x1p s = xInit 1 + ∫ u in (0 : ℝ)..s, v1p u
              have hc : ContinuousOn v1p (Icc 0 s) :=
                fun u hu ↦ (htw1.hasDerivAt_v hu.1).continuousAt.continuousWithinAt
              have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun u hu ↦ htw1.hasDerivAt_x
                  (uIcc_subset_Icc ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hu).1)
                (hc.intervalIntegrable_of_Icc hs.1)
              rw [hsub, htw1.x_zero]
              ring
          acc_integrable := fun k hk ↦ by
            obtain rfl := Nat.lt_one_iff.mp hk
            refine ContinuousOn.intervalIntegrable_of_Icc hT.le ?_
            have hxL_c : ContinuousOn x0p (Icc 0 T) :=
              fun u hu ↦ (htw1.hasDerivAt_xLead hu.1).continuousAt.continuousWithinAt
            have hx1_c : ContinuousOn x1p (Icc 0 T) :=
              fun u hu ↦ (htw1.hasDerivAt_x hu.1).continuousAt.continuousWithinAt
            have hv1_c : ContinuousOn v1p (Icc 0 T) :=
              fun u hu ↦ (htw1.hasDerivAt_v hu.1).continuousAt.continuousWithinAt
            have hh_c : ContinuousOn (fun u ↦ x0p u - x1p u - 1) (Icc 0 T) :=
              (hxL_c.sub hx1_c).sub continuousOn_const
            have hV_c : ContinuousOn (fun u ↦ V (x0p u - x1p u - 1)) (Icc 0 T) :=
              V.continuousOn.comp hh_c fun u hu ↦ (htw1.headway_pos hu.1).le
            have hden : ∀ u ∈ Icc (0 : ℝ) T, (x0p u - x1p u - 1) ^ 2 ≠ 0 :=
              fun u hu ↦ pow_ne_zero 2 (htw1.headway_pos hu.1).ne'
            change ContinuousOn (fun u ↦ bandoAcc α β V (x0p u - x1p u - 1) (v1p u) vStar)
              (Icc 0 T)
            simp only [bandoAcc_apply]
            exact (continuousOn_const.mul (hV_c.sub hv1_c)).add
              (continuousOn_const.mul ((continuousOn_const.sub hv1_c).div (hh_c.pow 2) hden))
          vel_eq := fun k hk s hs ↦ by
            obtain rfl := Nat.lt_one_iff.mp hk
            change v1p s = vInit 1 +
              ∫ u in (0 : ℝ)..s, bandoAcc α β V (x0p u - x1p u - 1) (v1p u) vStar
            have hxL_c : ContinuousOn x0p (Icc 0 s) :=
              fun u hu ↦ (htw1.hasDerivAt_xLead hu.1).continuousAt.continuousWithinAt
            have hx1_c : ContinuousOn x1p (Icc 0 s) :=
              fun u hu ↦ (htw1.hasDerivAt_x hu.1).continuousAt.continuousWithinAt
            have hv1_c : ContinuousOn v1p (Icc 0 s) :=
              fun u hu ↦ (htw1.hasDerivAt_v hu.1).continuousAt.continuousWithinAt
            have hh_c : ContinuousOn (fun u ↦ x0p u - x1p u - 1) (Icc 0 s) :=
              (hxL_c.sub hx1_c).sub continuousOn_const
            have hV_c : ContinuousOn (fun u ↦ V (x0p u - x1p u - 1)) (Icc 0 s) :=
              V.continuousOn.comp hh_c fun u hu ↦ (htw1.headway_pos hu.1).le
            have hden : ∀ u ∈ Icc (0 : ℝ) s, (x0p u - x1p u - 1) ^ 2 ≠ 0 :=
              fun u hu ↦ pow_ne_zero 2 (htw1.headway_pos hu.1).ne'
            have hacc_c : ContinuousOn
                (fun u ↦ bandoAcc α β V (x0p u - x1p u - 1) (v1p u) vStar) (Icc 0 s) := by
              simp only [bandoAcc_apply]
              exact (continuousOn_const.mul (hV_c.sub hv1_c)).add
                (continuousOn_const.mul ((continuousOn_const.sub hv1_c).div (hh_c.pow 2) hden))
            have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun u hu ↦ htw1.hasDerivAt_v
                (uIcc_subset_Icc ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hu).1)
              (hacc_c.intervalIntegrable_of_Icc hs.1)
            rw [hsub, htw1.v_zero]
            ring }
      let xpB : Fin 2 → ℝ → ℝ := ![xN 0, xN 1]
      let vpB : Fin 2 → ℝ → ℝ := ![vN 0, vN 1]
      have hsolB : IsBandoFtLSol α β 1 V T (fun _ ↦ vStar) x0p_i v0p_i xpB vpB :=
        { leader_vel := hsolT.leader_vel
          vel_nonneg := fun i s hs ↦ by fin_cases i <;> exact hsolT.vel_nonneg _ s hs
          headway_pos := fun k hk s hs ↦ by
            obtain rfl := Nat.lt_one_iff.mp hk; exact hsolT.headway_pos 0 (by norm_num) s hs
          vel_integrable := fun i ↦ by fin_cases i <;> exact hsolT.vel_integrable _
          pos_eq := fun i s hs ↦ by
            fin_cases i <;> [exact hsolT.pos_eq 0 s hs; exact hsolT.pos_eq 1 s hs]
          acc_integrable := fun k hk ↦ by
            obtain rfl := Nat.lt_one_iff.mp hk; exact hsolT.acc_integrable 0 (by norm_num)
          vel_eq := fun k hk s hs ↦ by
            obtain rfl := Nat.lt_one_iff.mp hk; exact hsolT.vel_eq 0 (by norm_num) s hs }
      have ht_mem : t ∈ Icc 0 T := ⟨ht, by linarith⟩
      have h0 := (huniq.2 xpA vpA hsolA 0 t ht_mem).1.trans
        (huniq.2 xpB vpB hsolB 0 t ht_mem).1.symm
      have h1 := (huniq.2 xpA vpA hsolA 1 t ht_mem).1.trans
        (huniq.2 xpB vpB hsolB 1 t ht_mem).1.symm
      have hv1 := (huniq.2 xpA vpA hsolA 1 t ht_mem).2.trans
        (huniq.2 xpB vpB hsolB 1 t ht_mem).2.symm
      exact ⟨h0, h1, hv1⟩
    obtain ⟨x0p, x1p, v1p, htw1, h_eq1⟩ := h_pair0
    have hx0_diff : xInit 0 - xInit 1 - 1 = 200 := by simp [xInit]; norm_num
    have hv1_mem : vInit 1 ∈ Icc (0 : ℝ) V.vMax := by
      rw [show vInit 1 = 10 by simp [vInit],
        show V.vMax = 20 from exampleOptimalVelocity_vMax _ _ _ _]
      norm_num
    have hh1_le : ∀ t : ℝ, 0 ≤ t → headway 1 x0p x1p t ≤ 1003 / 5 := by
      obtain ⟨dMax1, _, hdMax1_eq, _, hle1⟩ := twoVehicle_headway_le_hMax
        (α := α) (β := β) (l := 1) (vMin := vStar) (vBarMax := vStar) (V := V)
        (by norm_num) (by norm_num) hvStar_ioo.1 le_rfl hvStar_ioo.2
        (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (by linarith [hx0_diff]) htw1
      have hdMax1_le : dMax1 ≤ 1003 / 5 := by
        rw [hdMax1_eq, hx0_diff, ← hh0_eq]
        exact hMax_le
      intro t ht
      exact le_trans (hle1 t ht) hdMax1_le
    obtain ⟨hrate1, _, hv1_decay, _⟩ := twoVehicle_quantitative_exp_decay
      (by norm_num) (by norm_num) hvStar_ioo hv1_mem (by linarith [hx0_diff]) htw1
      (by rw [hx0_diff, ← hh0_eq]; exact hbeta_sub)
      (by rw [hx0_diff, ← hh0_eq]; exact halpha_sub)
    have hv1_bnd : ∀ t : ℝ, 0 ≤ t → v1p t ∈ Icc (999 / 100) (1001 / 100) := by
      intro t ht
      have hdec := hv1_decay t ht
      have hexp_le : Real.exp (-((1 / 2 : ℝ) * (α - β / dMinVal ^ 2)) * t) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ?_ ht)
        have hrate_eq : 0 < α - β / dMinVal ^ 2 := hrate_pos
        linarith
      have h0_eq : vInit 1 = 10 := by simp [vInit]
      have hgap : |V (xInit 0 - xInit 1 - 1) - vStar| ≤ 1 / 500 := by
        rw [hx0_diff, abs_of_neg (by dsimp [vStar]; linarith [hV200_lt10])]
        dsimp [vStar]
        linarith [hV200_gt]
      have hc_le : |V (xInit 0 - xInit 1 - 1) - vStar| + |vInit 1 - vStar| +
          |V (xInit 0 - xInit 1 - 1) - vInit 1| ≤ 1 / 250 := by
        rw [h0_eq, hx0_diff]
        dsimp [vStar]
        rw [abs_of_neg (by linarith [hV200_lt10]), sub_self, abs_zero]
        linarith [hV200_gt]
      have hprod_le : (|V (xInit 0 - xInit 1 - 1) - vStar| + |vInit 1 - vStar| +
          |V (xInit 0 - xInit 1 - 1) - vInit 1|) *
          Real.exp (-((1 / 2 : ℝ) * (α - β / dMinVal ^ 2)) * t) ≤ 1 / 250 := by
        have := mul_le_mul hc_le hexp_le (Real.exp_pos _).le (by norm_num)
        linarith
      have hdec' : |v1p t - vStar| ≤
          (|V (xInit 0 - xInit 1 - 1) - vStar| + |vInit 1 - vStar| +
            |V (xInit 0 - xInit 1 - 1) - vInit 1|) *
          Real.exp (-((1 / 2 : ℝ) * (α - β / dMinVal ^ 2)) * t) := by
        have h_min_eq : dMinVal = min (hMin α β V.vMax (xInit 0 - xInit 1 - 1) (V.invVel vStar))
            (quadMinHeadway α β V.vMax (V.invVel vStar)) := by
          dsimp [dMinVal]; rw [hh0_eq, hx0_diff]
        rw [← h_min_eq] at hdec
        exact hdec
      rw [abs_le] at hdec'
      dsimp [vStar] at hdec'
      refine ⟨by linarith [hdec'.1], by linarith [hdec'.2]⟩
    have h_pair1 : ∃ x1q x2q v2q : ℝ → ℝ,
        IsTwoVehicleSol α β 1 V v1p (xInit 1) (xInit 2) (vInit 2) x1q x2q v2q ∧
        (∀ t : ℝ, 0 ≤ t → x1q t = xN 1 t ∧ x2q t = xN 2 t) := by
      have hv1_cont : ContinuousOn v1p (Ici 0) :=
        fun t ht ↦ (htw1.hasDerivAt_v ht).continuousAt.continuousWithinAt
      have hv1_0_vMax : ∀ t : ℝ, 0 ≤ t → v1p t ∈ Icc (0 : ℝ) V.vMax := fun t ht ↦ by
        have hmem := hv1_bnd t ht
        refine ⟨by linarith [hmem.1], ?_⟩
        rw [show V.vMax = 20 from exampleOptimalVelocity_vMax _ _ _ _]
        linarith [hmem.2]
      obtain ⟨x1q, x2q, v2q, htw2⟩ := exists_global_twoVehicleSol (α := α) (β := β) (l := 1)
        (V := V) (vLead := v1p) (xLead₀ := xInit 1) (x₀ := xInit 2) (v₀ := vInit 2)
        (by norm_num) (by norm_num) hv1_cont hv1_0_vMax (by simp [vInit]) (hh₀N_pos 1 (by norm_num))
      refine ⟨x1q, x2q, v2q, htw2, fun t ht ↦ ?_⟩
      let T := t + 1
      have hT : 0 < T := by linarith
      have hsolT := hsolN T hT
      have hx1p_eq_N : ∀ s ∈ Icc 0 T, x1p s = xN 1 s := fun s hs ↦ (h_eq1 s hs.1).2.1
      have hv1p_eq_N : ∀ s ∈ Icc 0 T, v1p s = vN 1 s := fun s hs ↦ (h_eq1 s hs.1).2.2
      let xpA : Fin 2 → ℝ → ℝ := ![x1q, x2q]
      let vpA : Fin 2 → ℝ → ℝ := ![v1p, v2q]
      let x0q_i : Fin 2 → ℝ := ![xInit 1, xInit 2]
      let v0q_i : Fin 2 → ℝ := ![vInit 1, vInit 2]
      have hpair_pos : ∀ (k : ℕ) (hk : k < 1),
          0 < x0q_i ⟨k, Nat.lt_succ_of_lt hk⟩ - x0q_i ⟨k + 1, Nat.succ_lt_succ hk⟩ - 1 := by
        intro k hk; obtain rfl := Nat.lt_one_iff.mp hk; exact hh₀N_pos 1 (by norm_num)
      have hv0q_nn : ∀ i : Fin 2, 0 ≤ v0q_i i := fun i ↦ by fin_cases i <;> simp [v0q_i, vInit]
      obtain ⟨_, _, _, _, _, _, huniq⟩ := existsUnique_finiteHorizon (N := 1)
        (α := α) (β := β) (l := 1) (T := T) (V := V) (vLead := v1p)
        (x₀ := x0q_i) (v₀ := v0q_i) (by norm_num) (by norm_num) hT
        (hv1_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hv1_0_vMax s hs.1) hv0q_nn hpair_pos
      have hsolA : IsBandoFtLSol α β 1 V T v1p x0q_i v0q_i xpA vpA :=
        { leader_vel := fun _ _ ↦ rfl
          vel_nonneg := fun i s hs ↦ by
            fin_cases i
            · exact (hv1_0_vMax s hs.1).1
            · exact htw2.vel_nonneg hs.1
          headway_pos := fun k hk s hs ↦ by
            obtain rfl := Nat.lt_one_iff.mp hk; exact htw2.headway_pos hs.1
          vel_integrable := fun i ↦ by
            fin_cases i
            · exact (hv1_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
            · exact ContinuousOn.intervalIntegrable_of_Icc hT.le
                fun s hs ↦ (htw2.hasDerivAt_v hs.1).continuousAt.continuousWithinAt
          pos_eq := fun i s hs ↦ by
            fin_cases i
            · change x1q s = xInit 1 + ∫ u in (0 : ℝ)..s, v1p u
              have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun u hu ↦ htw2.hasDerivAt_xLead
                  (uIcc_subset_Icc ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hu).1)
                ((hv1_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1)
              rw [hsub, htw2.xLead_zero]
              ring
            · change x2q s = xInit 2 + ∫ u in (0 : ℝ)..s, v2q u
              have hc : ContinuousOn v2q (Icc 0 s) :=
                fun u hu ↦ (htw2.hasDerivAt_v hu.1).continuousAt.continuousWithinAt
              have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun u hu ↦ htw2.hasDerivAt_x
                  (uIcc_subset_Icc ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hu).1)
                (hc.intervalIntegrable_of_Icc hs.1)
              rw [hsub, htw2.x_zero]
              ring
          acc_integrable := fun k hk ↦ by
            obtain rfl := Nat.lt_one_iff.mp hk
            refine ContinuousOn.intervalIntegrable_of_Icc hT.le ?_
            have hxL_c : ContinuousOn x1q (Icc 0 T) :=
              fun u hu ↦ (htw2.hasDerivAt_xLead hu.1).continuousAt.continuousWithinAt
            have hx2_c : ContinuousOn x2q (Icc 0 T) :=
              fun u hu ↦ (htw2.hasDerivAt_x hu.1).continuousAt.continuousWithinAt
            have hv2_c : ContinuousOn v2q (Icc 0 T) :=
              fun u hu ↦ (htw2.hasDerivAt_v hu.1).continuousAt.continuousWithinAt
            have hh_c : ContinuousOn (fun u ↦ x1q u - x2q u - 1) (Icc 0 T) :=
              (hxL_c.sub hx2_c).sub continuousOn_const
            have hV_c : ContinuousOn (fun u ↦ V (x1q u - x2q u - 1)) (Icc 0 T) :=
              V.continuousOn.comp hh_c fun u hu ↦ (htw2.headway_pos hu.1).le
            have hden : ∀ u ∈ Icc (0 : ℝ) T, (x1q u - x2q u - 1) ^ 2 ≠ 0 :=
              fun u hu ↦ pow_ne_zero 2 (htw2.headway_pos hu.1).ne'
            change ContinuousOn (fun u ↦ bandoAcc α β V (x1q u - x2q u - 1) (v2q u) (v1p u))
              (Icc 0 T)
            simp only [bandoAcc_apply]
            exact (continuousOn_const.mul (hV_c.sub hv2_c)).add
              (continuousOn_const.mul
                (((hv1_cont.mono Icc_subset_Ici_self).sub hv2_c).div (hh_c.pow 2) hden))
          vel_eq := fun k hk s hs ↦ by
            obtain rfl := Nat.lt_one_iff.mp hk
            change v2q s = vInit 2 +
              ∫ u in (0 : ℝ)..s, bandoAcc α β V (x1q u - x2q u - 1) (v2q u) (v1p u)
            have hxL_c : ContinuousOn x1q (Icc 0 s) :=
              fun u hu ↦ (htw2.hasDerivAt_xLead hu.1).continuousAt.continuousWithinAt
            have hx2_c : ContinuousOn x2q (Icc 0 s) :=
              fun u hu ↦ (htw2.hasDerivAt_x hu.1).continuousAt.continuousWithinAt
            have hv2_c : ContinuousOn v2q (Icc 0 s) :=
              fun u hu ↦ (htw2.hasDerivAt_v hu.1).continuousAt.continuousWithinAt
            have hv1_c : ContinuousOn v1p (Icc 0 s) :=
              fun u hu ↦ (htw1.hasDerivAt_v hu.1).continuousAt.continuousWithinAt
            have hh_c : ContinuousOn (fun u ↦ x1q u - x2q u - 1) (Icc 0 s) :=
              (hxL_c.sub hx2_c).sub continuousOn_const
            have hV_c : ContinuousOn (fun u ↦ V (x1q u - x2q u - 1)) (Icc 0 s) :=
              V.continuousOn.comp hh_c fun u hu ↦ (htw2.headway_pos hu.1).le
            have hden : ∀ u ∈ Icc (0 : ℝ) s, (x1q u - x2q u - 1) ^ 2 ≠ 0 :=
              fun u hu ↦ pow_ne_zero 2 (htw2.headway_pos hu.1).ne'
            have hacc_c : ContinuousOn
                (fun u ↦ bandoAcc α β V (x1q u - x2q u - 1) (v2q u) (v1p u)) (Icc 0 s) := by
              simp only [bandoAcc_apply]
              exact (continuousOn_const.mul (hV_c.sub hv2_c)).add
                (continuousOn_const.mul ((hv1_c.sub hv2_c).div (hh_c.pow 2) hden))
            have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun u hu ↦ htw2.hasDerivAt_v
                (uIcc_subset_Icc ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hu).1)
              (hacc_c.intervalIntegrable_of_Icc hs.1)
            rw [hsub, htw2.v_zero]
            ring }
      let xpB : Fin 2 → ℝ → ℝ := ![xN 1, xN 2]
      let vpB : Fin 2 → ℝ → ℝ := ![vN 1, vN 2]
      have hsolB : IsBandoFtLSol α β 1 V T v1p x0q_i v0q_i xpB vpB :=
        { leader_vel := fun s hs ↦ (hv1p_eq_N s hs).symm
          vel_nonneg := fun i s hs ↦ by
            fin_cases i
            · exact hsolT.vel_nonneg 1 s hs
            · exact hsolT.vel_nonneg 2 s hs
          headway_pos := fun k hk s hs ↦ by
            obtain rfl := Nat.lt_one_iff.mp hk; exact hsolT.headway_pos 1 (by norm_num) s hs
          vel_integrable := fun i ↦ by
            fin_cases i
            · exact hsolT.vel_integrable 1
            · exact hsolT.vel_integrable 2
          pos_eq := fun i s hs ↦ by
            fin_cases i
            · exact hsolT.pos_eq 1 s hs
            · exact hsolT.pos_eq 2 s hs
          acc_integrable := fun k hk ↦ by
            obtain rfl := Nat.lt_one_iff.mp hk; exact hsolT.acc_integrable 1 (by norm_num)
          vel_eq := fun k hk s hs ↦ by
            obtain rfl := Nat.lt_one_iff.mp hk; exact hsolT.vel_eq 1 (by norm_num) s hs }
      have ht_mem : t ∈ Icc 0 T := ⟨ht, by linarith⟩
      have h1 := (huniq.2 xpA vpA hsolA 0 t ht_mem).1.trans
        (huniq.2 xpB vpB hsolB 0 t ht_mem).1.symm
      have h2 := (huniq.2 xpA vpA hsolA 1 t ht_mem).1.trans
        (huniq.2 xpB vpB hsolB 1 t ht_mem).1.symm
      exact ⟨h1, h2⟩
    obtain ⟨x1q, x2q, v2q, htw2, h_eq2⟩ := h_pair1
    have hh2_le : ∀ t : ℝ, 0 ≤ t → headway 1 x1q x2q t ≤ 1003 / 5 := by
      obtain ⟨dMax2, _, hdMax2_eq, _, hle2⟩ := twoVehicle_headway_le_hMax
        (α := α) (β := β) (l := 1) (vMin := 999 / 100) (vBarMax := 1001 / 100) (V := V)
        (by norm_num) (by norm_num) hV0_lt999 (by norm_num)
        (by rw [show V.vMax = 20 from exampleOptimalVelocity_vMax _ _ _ _]; norm_num)
        hv1_bnd (hh₀N_pos 1 (by norm_num)) htw2
      have hq_inv : quadMaxHeadway α β (1001 / 100) (V.invVel (1001 / 100)) ≤ 1003 / 5 := by
        have hmono := quadMaxHeadway_monotoneOn (α := α) (β := β) (vBarMax := 1001 / 100)
          (by norm_num) (by norm_num) (V.invVel_pos ⟨hV0_lt999.trans (by norm_num),
            by rw [show V.vMax = 20 from exampleOptimalVelocity_vMax _ _ _ _]; norm_num⟩)
          (by norm_num : (0 : ℝ) < 20001 / 100) hInv1001_lt.le
        refine le_trans hmono (quadMaxHeadway_le_of_witness (by norm_num) ?_ ?_)
        · rw [headwayQuadCoeffMax_def]; dsimp [α, β]; norm_num
        · rw [headwayQuadCoeffMax_def]; dsimp [α, β]; norm_num
      have hq_init : quadMaxHeadway α β (1001 / 100) (xInit 1 - xInit 2 - 1) ≤ 1003 / 5 := by
        have hx12 : xInit 1 - xInit 2 - 1 = 996 / 5 := by simp [xInit]; norm_num
        rw [hx12]
        have hmono := quadMaxHeadway_monotoneOn (α := α) (β := β) (vBarMax := 1001 / 100)
          (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 996 / 5)
          (by norm_num : (0 : ℝ) < 20001 / 100) (by norm_num)
        refine le_trans hmono (quadMaxHeadway_le_of_witness (by norm_num) ?_ ?_)
        · rw [headwayQuadCoeffMax_def]; dsimp [α, β]; norm_num
        · rw [headwayQuadCoeffMax_def]; dsimp [α, β]; norm_num
      have hdMax2_le : dMax2 ≤ 1003 / 5 := by
        have hx12_fin : xInit ⟨1, by norm_num⟩ - xInit ⟨1 + 1, by norm_num⟩ - 1 = 996 / 5 := by
          simp [xInit]; norm_num
        rw [hdMax2_eq, hMax_def]
        exact max_le
          (max_le hq_init (max_le (by linarith [hx12_fin]) (by linarith [hInv1001_lt])))
          hq_inv
      intro t ht
      exact le_trans (hle2 t ht) hdMax2_le
    intro k hk t ht
    interval_cases k
    · have h1 := hh1_le t ht
      obtain ⟨e0, e1, _⟩ := h_eq1 t ht
      change xN 0 t - xN 1 t - 1 ≤ 1003 / 5
      rw [← e0, ← e1]
      exact h1
    · have h2 := hh2_le t ht
      obtain ⟨e1, e2⟩ := h_eq2 t ht
      change xN 1 t - xN 2 t - 1 ≤ 1003 / 5
      rw [← e1, ← e2]
      exact h2
  have halpha_N : SatisfiesAlphaAssump V α β
      (inductiveMinHeadway α β V.vMax (V.invVel vStar) hSeq 1) (1003 / 5) :=
    fun h hh ↦ hbox_conds.2 h ⟨le_trans hInd1_ge hh.1, hh.2⟩
  have hconvN := bandoFtL_tendsto_equilibrium (N := 2) (α := α) (β := β) (l := 1) (vStar := vStar)
    (hMaxAll := 1003 / 5) (V := V) (x₀ := xInit) (v₀ := vInit) (x := xN) (v := vN)
    (by norm_num) (by norm_num) hvStar_ioo hh₀N_pos hsolN hInitN hChainN hh_le_all halpha_N
  refine ⟨by norm_num, by norm_num, hvStar_ioo, hbeta_sub, halpha_sub,
    ⟨xLead, x, v, hsol, hv_lim, hh_lim, hE_lim, hrate_pos, hF_dec, hv_dec, hh_dec⟩,
    ⟨xN, vN, hsolN, hh₀N_pos, hInitN, hChainN, hh_le_all, halpha_N, hconvN⟩, ?_⟩
  intro N
  obtain ⟨⟨eqState, heq, _⟩, _⟩ :=
    existsUnique_relativeEquilibrium (N := N) (α := α) (β := β) (vStar := vStar) (V := V)
      (by norm_num) hV0_lt10 hvStar_ioo.2
  exact ⟨eqState, heq⟩

/-- Unconditional non-degenerate non-vacuity witness for `infiniteVehicles_tendsto_equilibrium`
(Remark 4.10, `rem:generalization`) and `existsUnique_infiniteRelativeEquilibrium` (Remark 3.12)
on `exampleOptimalVelocity` with $(v_{\max}, l, c, d_s) = (20, 1, 1, 200)$ and
$(\alpha, \beta, v^*) = (13, 500000, 10)$. -/
theorem infiniteVehicles_intendedDomain_witness :
    let V := exampleOptimalVelocity (vMax := 20) (l := 1) (c := 1) (ds := 200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let α : ℝ := 13
    let β : ℝ := 500000
    let vStar : ℝ := 10
    let hMinAll := V.invVel vStar
    ∃ (x₀ v₀ : ℕ → ℝ) (x v : ℕ → ℝ → ℝ),
      0 < hMinAll ∧
      vStar ∈ Ioo (V 0) V.vMax ∧
      (∀ k : ℕ, v₀ (k + 1) ∈ Icc 0 V.vMax) ∧
      (∀ (k : ℕ) (t : ℝ), 0 ≤ t → hMinAll ≤ x k t - x (k + 1) t - 1) ∧
      (∀ (k : ℕ) (t : ℝ), 0 ≤ t → x k t - x (k + 1) t - 1 ≤ hMinAll) ∧
      (∀ (N : ℕ) (T : ℝ), 0 < T →
        IsBandoFtLSol α β 1 V T (fun _ ↦ vStar)
          (fun i : Fin (N + 1) ↦ x₀ i.1) (fun i : Fin (N + 1) ↦ v₀ i.1)
          (fun i : Fin (N + 1) ↦ x i.1) (fun i : Fin (N + 1) ↦ v i.1)) ∧
      SatisfiesAlphaAssump V α β hMinAll hMinAll ∧
      (∀ k : ℕ,
        Tendsto (v (k + 1)) atTop (𝓝 vStar) ∧
        Tendsto (fun t ↦ x k t - x (k + 1) t - 1) atTop (𝓝 (V.invVel vStar))) ∧
      IsInfiniteRelativeEquilibrium α β vStar V (fun _ ↦ hMinAll) (fun _ ↦ 0) := by
  intro V α β vStar hMinAll
  have hV_eq : V = witnessV := rfl
  have hV0_lt10 : V 0 < 10 := by rw [hV_eq]; exact witnessV_zero_lt_ten
  have hvMax20 : V.vMax = 20 := exampleOptimalVelocity_vMax _ _ _ _
  have hvStar_ioo : vStar ∈ Ioo (V 0) V.vMax := ⟨hV0_lt10, by rw [hvMax20]; norm_num⟩
  have hhMin_pos : 0 < hMinAll := V.invVel_pos hvStar_ioo
  have hV200_lt10 : V 200 < 10 := by rw [hV_eq]; exact witnessV_200_lt10
  have hStar_gt200 : 200 < hMinAll := by
    have hV200_lt_vMax : V 200 < V.vMax := by rw [hvMax20]; linarith
    rw [show hMinAll = V.invVel vStar from rfl,
      ← V.invVel_apply (h := 200) (by norm_num) hV200_lt_vMax]
    exact (V.invVel_lt_iff ⟨V.monotoneOn le_rfl (by norm_num) (by norm_num),
      hV200_lt_vMax⟩ ⟨hvStar_ioo.1.le, hvStar_ioo.2⟩).mpr hV200_lt10
  have hV20001_gt : (1001 / 100 : ℝ) < V (20001 / 100) := by rw [hV_eq]; exact witnessV_20001_gt
  have hStar_lt : hMinAll < 20001 / 100 := by
    have hlt_vMax : V (20001 / 100) < V.vMax := by rw [hV_eq]; exact witnessV_20001_lt_vMax
    rw [show hMinAll = V.invVel vStar from rfl,
      ← V.invVel_apply (h := 20001 / 100) (by norm_num) hlt_vMax]
    exact (V.invVel_lt_iff ⟨hvStar_ioo.1.le, hvStar_ioo.2⟩
      ⟨V.monotoneOn le_rfl (by norm_num) (by norm_num), hlt_vMax⟩).mpr
      (by dsimp [vStar]; linarith)
  have halpha : SatisfiesAlphaAssump V α β hMinAll hMinAll := by
    rw [hV_eq]
    exact fun h hh ↦ witnessV_box_conds.2 h ⟨by linarith [hh.1, hStar_gt200],
      by linarith [hh.2, hStar_lt]⟩
  let x₀ : ℕ → ℝ := fun k ↦ -((k : ℕ) : ℝ) * (hMinAll + 1)
  let v₀ : ℕ → ℝ := fun _ ↦ vStar
  let x : ℕ → ℝ → ℝ := fun k t ↦ -((k : ℕ) : ℝ) * (hMinAll + 1) + vStar * t
  let v : ℕ → ℝ → ℝ := fun _ _ ↦ vStar
  have hv₀_icc : ∀ k : ℕ, v₀ (k + 1) ∈ Icc 0 V.vMax := fun _ ↦
    ⟨by dsimp [v₀, vStar]; norm_num, by dsimp [v₀, vStar]; rw [hvMax20]; norm_num⟩
  have hh_eq : ∀ (k : ℕ) (t : ℝ), x k t - x (k + 1) t - 1 = hMinAll := by
    intro k t
    dsimp [x]
    push_cast
    ring
  have hsol_prefix : ∀ (N : ℕ) (T : ℝ), 0 < T →
      IsBandoFtLSol α β 1 V T (fun _ ↦ vStar)
        (fun i : Fin (N + 1) ↦ x₀ i.1) (fun i : Fin (N + 1) ↦ v₀ i.1)
        (fun i : Fin (N + 1) ↦ x i.1) (fun i : Fin (N + 1) ↦ v i.1) := by
    intro N T _
    refine
      { leader_vel := fun _ _ ↦ rfl
        vel_nonneg := fun _ _ _ ↦ by dsimp [v, vStar]; norm_num
        headway_pos := fun k _ t _ ↦ by dsimp only; rw [hh_eq k t]; exact hhMin_pos
        vel_integrable := fun _ ↦ intervalIntegrable_const
        pos_eq := fun i t _ ↦ by
          dsimp [x, x₀, v]
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
          ring
        acc_integrable := fun k _ ↦ by
          have h_eq : (fun s : ℝ ↦
              bandoAcc α β V (x k s - x (k + 1) s - 1) vStar vStar) = fun _ ↦ 0 := by
            funext s
            rw [hh_eq k s]
            exact bandoAcc_eq_zero_at_eq α β V
              (V.apply_invVel ⟨hvStar_ioo.1.le, hvStar_ioo.2⟩)
          change IntervalIntegrable (fun s : ℝ ↦
            bandoAcc α β V (x k s - x (k + 1) s - 1) vStar vStar) volume 0 T
          rw [h_eq]
          exact intervalIntegrable_const
        vel_eq := fun k _ t _ ↦ by
          have h_zero : ∫ s in (0 : ℝ)..t,
              bandoAcc α β V (x k s - x (k + 1) s - 1) (v (k + 1) s) (v k s) =
              ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
            intervalIntegral.integral_congr fun s _ ↦ by
              change bandoAcc α β V (x k s - x (k + 1) s - 1) vStar vStar = 0
              rw [hh_eq k s]
              exact bandoAcc_eq_zero_at_eq α β V
                (V.apply_invVel ⟨hvStar_ioo.1.le, hvStar_ioo.2⟩)
          change v (k + 1) t = v₀ (k + 1) +
            ∫ s in (0 : ℝ)..t, bandoAcc α β V (x k s - x (k + 1) s - 1) (v (k + 1) s) (v k s)
          rw [h_zero, intervalIntegral.integral_zero, add_zero] }
  have hconv : ∀ k : ℕ,
      Tendsto (v (k + 1)) atTop (𝓝 vStar) ∧
      Tendsto (fun t ↦ x k t - x (k + 1) t - 1) atTop (𝓝 (V.invVel vStar)) :=
    infiniteVehicles_tendsto_equilibrium (α := α) (β := β) (l := 1) (vStar := vStar)
      (hMinAll := hMinAll) (hMaxAll := hMinAll) (V := V) (x₀ := x₀) (v₀ := v₀) (x := x) (v := v)
      (by norm_num) (by norm_num) hhMin_pos hvStar_ioo hv₀_icc
      (fun k t _ ↦ (hh_eq k t).ge) (fun k t _ ↦ (hh_eq k t).le) hsol_prefix halpha
  have heq_inf : IsInfiniteRelativeEquilibrium α β vStar V (fun _ ↦ hMinAll) (fun _ ↦ 0) :=
    ((existsUnique_infiniteRelativeEquilibrium (α := α) (β := β) (vStar := vStar) (V := V)
      (by norm_num) hV0_lt10 hvStar_ioo.2).2 ⟨fun _ ↦ hMinAll, fun _ ↦ 0⟩).mpr ⟨rfl, rfl⟩
  exact ⟨x₀, v₀, x, v, hhMin_pos, hvStar_ioo, hv₀_icc,
    fun k t _ ↦ (hh_eq k t).ge, fun k t _ ↦ (hh_eq k t).le,
    hsol_prefix, halpha, hconv, heq_inf⟩

end Papers.arxiv_2603_00300
