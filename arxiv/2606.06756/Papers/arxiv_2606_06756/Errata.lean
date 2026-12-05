module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya,
   Xuemei Liu, "A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator",
   arXiv:2606.06756, https://arxiv.org/abs/2606.06756. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06756.ExactPenalty

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Statement Counterexamples and Sharp Repairs

Formalization of concrete Hilbert-space (`L2Unit`) counterexamples and sharp mathematical repairs
for four statement discrepancies in the compiled preprint of Regina S. Burachik, C. Yalçın Kaya,
and Xuemei Liu, *A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator*,
`arXiv:2606.06756` (compiled under standard Lean axioms).

## Main declarations

* `counterexample_table2_case4_printed_slope`, `table2_case4_printed_ne_diMinimizer`,
  `diLagrangian_lt_printed_of_mem_V4`: refutation of the printed slope $+c$ in row 4 of Table 2
  and verification of the slope $-c$ derived in the Appendix across all of $V^4$.
* `counterexample_thm31_case1B_not_case1A`, `counterexample_thm31_case7B_not_case7A`,
  `diMinimizer_eq_caseControl_iff`, `caseControl_eq_diMinimizer_iff_interval_one_one`,
  `caseControl_eq_diMinimizer_iff_closure_one_one`: counterexamples to $(iB) \to (iA)$ at the
  switching boundaries $c = 2/3$ and $c = 6$ for $(r_1, r_2) = (1, 1)$, together with the exact
  subgradient and closure characterizations complementing `case_equiv_of_isNonSwitching` and
  `case9_tfae`.
* `not_exists_isPosLeastExactPenaltyParam_zero_zero`,
  `counterexample_cor32_pos_least_exact_zero_zero`, `exists_isPosLeastExactPenaltyParam_iff`:
  non-existence of a strictly positive least exact penalty parameter for constant-velocity
  boundary data $(r_1, r_2) = (0, 0)$ and sharp characterization $(r_1, r_2) \ne (0, 0)$.
* `counterexample_rem35_c_star_ge_two`, `counterexample_rem35_mem_Ico_two_six`,
  `dual_solution_tfae_of_pos`, `rem35_dual_solution_iff_six_le`: refutation of the printed dual
  solution threshold $c^* \ge 2$ on $[2, 6)$ for $(r_1, r_2) = (1, 1)$ and sharp characterization
  $c^* \ge \bar{c} = 6$.

## Source correspondence

* Table 2, Case 4 (`\label{table:thm_9cases}`, `PDP_DI.tex:594` vs Appendix `PDP_DI.tex:1652`):
  `counterexample_table2_case4_printed_slope`, `table2_case4_printed_ne_diMinimizer`,
  `diLagrangian_lt_printed_of_mem_V4`.
* Theorem 3.1 (`\label{th:dualCarUnconstrIFF}`, `PDP_DI.tex:578`) and Appendix Step 2
  (`PDP_DI.tex:1910--1915`): `counterexample_thm31_case1B_not_case1A`,
  `counterexample_thm31_case7B_not_case7A`, `diMinimizer_eq_caseControl_iff`,
  `caseControl_eq_diMinimizer_iff_interval_one_one`,
  `caseControl_eq_diMinimizer_iff_closure_one_one`.
* Corollary 3.2(ii) (`\label{cor:solution_exactParameter_p1}`, `PDP_DI.tex:925--940`):
  `not_exists_isPosLeastExactPenaltyParam_zero_zero`,
  `counterexample_cor32_pos_least_exact_zero_zero`, `exists_isPosLeastExactPenaltyParam_iff`.
* Remark 3.5 (`\label{rem:Newton_PDP_P1}`, `PDP_DI.tex:1282`):
  `counterexample_rem35_c_star_ge_two`, `counterexample_rem35_mem_Ico_two_six`,
  `dual_solution_tfae_of_pos`, `rem35_dual_solution_iff_six_le`.

## Formalization Notes

* Table 2, Case 4 (`PDP_DI.tex:594`): prints $u_c^{(4)}(t) = c t + 2 c$, whereas the Appendix
  derivation (`PDP_DI.tex:1652`) proves $u_c^{(4)}(t) = -c t + 2 c$.
* Theorem 3.1 Step 2 (`PDP_DI.tex:578, 1910--1915`): $(iB) \to (iA)$ does not hold at switching
  boundaries between adjacent intervals, where `caseControl i` and `caseControl k` agree while the
  sign pair belongs to case $k$; full equivalence holds under `IsNonSwitching` and unconditionally
  for Case 9.
* Corollary 3.2(ii) (`PDP_DI.tex:925--940`): lines 925--929 require a least exact penalty
  parameter to satisfy $\bar{c} > 0$, whereas $\bar{c}(0, 0) = 0$ for constant-velocity boundary
  data $(s_f - s_0 = v_0, v_0 = v_f)$ and no strictly positive parameter satisfies the
  disjointness condition at $(0, 0)$.
* Remark 3.5 (`PDP_DI.tex:1282`): writes $c^* \ge 2$ for the dual optimal set of the example
  $(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$ (where $\bar{q} = 2$ is the optimal dual value, while the
  dual optimal parameter set is $c^* \ge \bar{c} = 6$).
-/

public section

open Set PaperLib

namespace Papers.arxiv_2606_06756

private lemma one_one_mem_I : ((1 : ℝ), (1 : ℝ)) ∈ regionSet .I := by
  rw [mem_regionSet_iff]; norm_num

private lemma r1_r2_one_one : r1 0 0 1 = 1 ∧ r2 1 0 = 1 := by
  rw [r1_def, r2_def]; norm_num

private lemma cBar_one_one : cBar 1 1 = 6 := by
  rw [cBar_eq_max_abs]; norm_num

private lemma diMinVal_one_one : diMinVal 1 1 = 2 := by
  rw [diMinVal_def]; norm_num

/-! ### 1. Discrepancy 1: Table 2, Case 4 Control Slope (`PDP_DI.tex:594` vs `1652`) -/

/-- For every $(r_1, r_2, c) \in V^4$, the unique Lagrangian minimizer on `L2Unit` is
$u_c(t) = -c t + 2 c$ and never equals the positive-slope affine control $c t + 2 c$. -/
theorem table2_case4_printed_ne_diMinimizer {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ V4) :
    diMinimizer r₁ r₂ c = affineL2 (-c) (2 * c) ∧
      diMinimizer r₁ r₂ c ≠ affineL2 c (2 * c) := by
  have hv3 : (r₁, r₂, c) ∈ VSet 3 := by rwa [VSet_three]
  have hc : 0 < c := VSet_subset_pos hv3
  have hmin : diMinimizer r₁ r₂ c = affineL2 (-c) (2 * c) := by
    rw [(diMinimizer_eq_of_mem_VSet hv3).2.1, caseControl_def, caseSlope_three,
      caseIntercept_three]
  refine ⟨hmin, fun hbad ↦ ?_⟩
  have heq : affineL2 (-c) (2 * c) = affineL2 c (2 * c) := hmin.symm.trans hbad
  rw [affineL2_eq_iff] at heq
  linarith [heq.1]

/-- For every $(r_1, r_2, c) \in V^4$, `diMinimizer r₁ r₂ c` achieves a strictly smaller penalty
Lagrangian value than the positive-slope candidate `affineL2 c (2 * c)`. -/
theorem diLagrangian_lt_printed_of_mem_V4 {r₁ r₂ c : ℝ} (hv : (r₁, r₂, c) ∈ V4) :
    diLagrangian r₁ r₂ (diMinimizer r₁ r₂ c) c <
      diLagrangian r₁ r₂ (affineL2 c (2 * c)) c := by
  have hv3 : (r₁, r₂, c) ∈ VSet 3 := by rwa [VSet_three]
  have hc : 0 < c := VSet_subset_pos hv3
  obtain ⟨_, hne⟩ := table2_case4_printed_ne_diMinimizer hv
  have hg := diLagrangian_quadratic_growth r₁ r₂ hc.le (affineL2 c (2 * c))
  have hpos : 0 < ‖affineL2 c (2 * c) - diMinimizer r₁ r₂ c‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  linarith

/-- Concrete `L2Unit` counterexample at boundary data $(s_0, s_f, v_0, v_f) = (0, 1, 0, 1)$
($(r_1, r_2) = (-1, -1)$) and $c = 1/2 > 0$: $(-1, -1, 1/2) \in V^4$ has negative constraint signs
$(-1, -1)$ and true minimizer $-(1/2)t + 1$, whereas $(1/2)t + 1$ has strictly positive $h_2$ and
strictly larger Lagrangian value. -/
theorem counterexample_table2_case4_printed_slope :
    (r1 0 1 0 = -1 ∧ r2 0 1 = -1) ∧
    ((-1 : ℝ), (-1 : ℝ), (1 / 2 : ℝ)) ∈ V4 ∧
    (signFun (diH1 (-1) (diMinimizer (-1) (-1) (1 / 2))),
      signFun (diH2 (-1) (diMinimizer (-1) (-1) (1 / 2)))) = (-1, -1) ∧
    diMinimizer (-1) (-1) (1 / 2) ≠ affineL2 (1 / 2) (2 * (1 / 2)) ∧
    diLagrangian (-1) (-1) (diMinimizer (-1) (-1) (1 / 2)) (1 / 2) <
      diLagrangian (-1) (-1) (affineL2 (1 / 2) (2 * (1 / 2))) (1 / 2) ∧
    0 < diH2 (-1) (affineL2 (1 / 2) (2 * (1 / 2))) ∧
    diMinimizer (-1) (-1) (1 / 2) = affineL2 (-1 / 2) 1 := by
  have hr : r1 0 1 0 = -1 ∧ r2 0 1 = -1 := by rw [r1_def, r2_def]; norm_num
  have hv4 : ((-1 : ℝ), (-1 : ℝ), (1 / 2 : ℝ)) ∈ V4 := by
    rw [mem_V4_iff, mem_regionSet_iff]; norm_num
  have hv3 : ((-1 : ℝ), (-1 : ℝ), (1 / 2 : ℝ)) ∈ VSet 3 := by rwa [VSet_three]
  obtain ⟨hmin_raw, hne⟩ := table2_case4_printed_ne_diMinimizer hv4
  have hmin : diMinimizer (-1) (-1) (1 / 2) = affineL2 (-1 / 2) 1 := by
    rw [hmin_raw, affineL2_eq_iff]; norm_num
  have hsign : (signFun (diH1 (-1) (diMinimizer (-1) (-1) (1 / 2))),
      signFun (diH2 (-1) (diMinimizer (-1) (-1) (1 / 2)))) = (-1, -1) := by
    rw [(diMinimizer_eq_of_mem_VSet hv3).1, caseSign_three]
  have hh2 : 0 < diH2 (-1) (affineL2 (1 / 2) (2 * (1 / 2))) := by
    rw [diH2_affineL2]; norm_num
  exact ⟨hr, hv4, hsign, hne, diLagrangian_lt_printed_of_mem_V4 hv4, hh2, hmin⟩

/-! ### 2. Discrepancy 2: Switching Boundaries in `(iB) → (iA)` (`PDP_DI.tex:578, 1910--1915`) -/

/-- Interior switching-boundary counterexample at $(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$
($(r_1, r_2) = (1, 1)$) and $c = 2/3 > 0$: $(1, 1, 2/3) \in V^7$ satisfies `caseControl 0` (`1B`),
yet `diH2 = 0` so the sign pair is `(1, 0) = caseSign 6 ≠ caseSign 0` (`1A` fails) and
`(1, 1, 2/3) ∉ VSet 0` (`1C` fails despite `diDualFun 1 1 (2/3) = caseDual 0 1 1 (2/3) = 22/27`). -/
theorem counterexample_thm31_case1B_not_case1A :
    (r1 0 0 1 = 1 ∧ r2 1 0 = 1) ∧
    ((1 : ℝ), (1 : ℝ), (2 / 3 : ℝ)) ∈ VSet 6 ∧
    diMinimizer 1 1 (2 / 3) = caseControl 0 1 1 (2 / 3) ∧
    caseControl 0 1 1 (2 / 3) = affineL2 (2 / 3) (-4 / 3) ∧
    diH2 1 (diMinimizer 1 1 (2 / 3)) = 0 ∧
    (signFun (diH1 1 (diMinimizer 1 1 (2 / 3))),
      signFun (diH2 1 (diMinimizer 1 1 (2 / 3)))) = caseSign 6 ∧
    (signFun (diH1 1 (diMinimizer 1 1 (2 / 3))),
      signFun (diH2 1 (diMinimizer 1 1 (2 / 3)))) ≠ caseSign 0 ∧
    ((1 : ℝ), (1 : ℝ), (2 / 3 : ℝ)) ∉ VSet 0 ∧
    (diDualFun 1 1 (2 / 3) = caseDual 0 1 1 (2 / 3) ∧
      caseDual 0 1 1 (2 / 3) = 22 / 27) := by
  have hv6 : ((1 : ℝ), (1 : ℝ), (2 / 3 : ℝ)) ∈ VSet 6 := by
    rw [VSet_six, mem_V7_iff_of_mem_I one_one_mem_I]; norm_num
  obtain ⟨hs6, hctrl6, hz6, hq6⟩ := diMinimizer_eq_of_mem_VSet hv6
  have hc0_eq : caseControl 0 1 1 (2 / 3) = affineL2 (2 / 3) (-4 / 3) := by
    rw [caseControl_def, caseSlope_zero, caseIntercept_zero, affineL2_eq_iff]; norm_num
  have hc6_eq : caseControl 6 1 1 (2 / 3) = affineL2 (2 / 3) (-4 / 3) := by
    rw [caseControl_def, caseSlope_six, caseIntercept_six, affineL2_eq_iff]; norm_num
  have h1B : diMinimizer 1 1 (2 / 3) = caseControl 0 1 1 (2 / 3) := by
    rw [hctrl6, hc6_eq, hc0_eq]
  have hh2 : diH2 1 (diMinimizer 1 1 (2 / 3)) = 0 := by
    rw [diH_def, caseZTraj_six, Prod.mk.injEq] at hz6; exact hz6.2
  have hnot1A : (signFun (diH1 1 (diMinimizer 1 1 (2 / 3))),
      signFun (diH2 1 (diMinimizer 1 1 (2 / 3)))) ≠ caseSign 0 := by
    rw [hs6, caseSign_six, caseSign_zero]; norm_num
  have hnotV0 : ((1 : ℝ), (1 : ℝ), (2 / 3 : ℝ)) ∉ VSet 0 :=
    Set.disjoint_left.mp (VSet_pairwise_disjoint (by decide : (6 : Fin 9) ≠ 0)) hv6
  have hq0_val : caseDual 0 1 1 (2 / 3) = 22 / 27 := by rw [caseDual_zero]; norm_num
  have hq_eq : diDualFun 1 1 (2 / 3) = caseDual 0 1 1 (2 / 3) := by
    rw [hq6, caseDual_six, hq0_val]; norm_num
  exact ⟨r1_r2_one_one, hv6, h1B, hc0_eq, hh2, hs6, hnot1A, hnotV0, hq_eq, hq0_val⟩

/-- Exact-penalty boundary counterexample at $(r_1, r_2) = (1, 1)$ and $c = 6 > 0$:
$(1, 1, 6) \in V^9$ satisfies `caseControl 6` (`7B`), yet `diH = (0, 0)` so the sign pair is
`(0, 0) = caseSign 8 ≠ caseSign 6` (`7A` fails) and `(1, 1, 6) ∉ VSet 6` (`7C` fails despite
`diDualFun 1 1 6 = caseDual 6 1 1 6 = 2`). -/
theorem counterexample_thm31_case7B_not_case7A :
    ((1 : ℝ), (1 : ℝ), (6 : ℝ)) ∈ VSet 8 ∧
    diMinimizer 1 1 6 = caseControl 6 1 1 6 ∧
    caseControl 6 1 1 6 = affineL2 6 (-4) ∧
    diH 1 1 (diMinimizer 1 1 6) = (0, 0) ∧
    (signFun (diH1 1 (diMinimizer 1 1 6)),
      signFun (diH2 1 (diMinimizer 1 1 6))) = caseSign 8 ∧
    (signFun (diH1 1 (diMinimizer 1 1 6)),
      signFun (diH2 1 (diMinimizer 1 1 6))) ≠ caseSign 6 ∧
    ((1 : ℝ), (1 : ℝ), (6 : ℝ)) ∉ VSet 6 ∧
    (diDualFun 1 1 6 = caseDual 6 1 1 6 ∧ caseDual 6 1 1 6 = 2) := by
  have hv8 : ((1 : ℝ), (1 : ℝ), (6 : ℝ)) ∈ VSet 8 := by
    rw [VSet_eight, mem_V9_iff_of_mem_I one_one_mem_I]; norm_num
  obtain ⟨hs8, hctrl8, hz8, hq8⟩ := diMinimizer_eq_of_mem_VSet hv8
  have hc6_eq : caseControl 6 1 1 6 = affineL2 6 (-4) := by
    rw [caseControl_def, caseSlope_six, caseIntercept_six, affineL2_eq_iff]; norm_num
  have hc8_eq : caseControl 8 1 1 6 = affineL2 6 (-4) := by
    rw [caseControl_def, caseSlope_eight, caseIntercept_eight, affineL2_eq_iff]; norm_num
  have h7B : diMinimizer 1 1 6 = caseControl 6 1 1 6 := by
    rw [hctrl8, hc8_eq, hc6_eq]
  have hz0 : diH 1 1 (diMinimizer 1 1 6) = (0, 0) := by
    rwa [caseZTraj_eight] at hz8
  have hnot7A : (signFun (diH1 1 (diMinimizer 1 1 6)),
      signFun (diH2 1 (diMinimizer 1 1 6))) ≠ caseSign 6 := by
    rw [hs8, caseSign_eight, caseSign_six]; norm_num
  have hnotV6 : ((1 : ℝ), (1 : ℝ), (6 : ℝ)) ∉ VSet 6 :=
    Set.disjoint_left.mp (VSet_pairwise_disjoint (by decide : (8 : Fin 9) ≠ 6)) hv8
  have hq6_val : caseDual 6 1 1 6 = 2 := by rw [caseDual_six]; norm_num
  have hq_eq : diDualFun 1 1 6 = caseDual 6 1 1 6 := by
    rw [hq8, caseDual_eight, diMinVal_one_one, hq6_val]
  exact ⟨hv8, h7B, hc6_eq, hz0, hs8, hnot7A, hnotV6, hq_eq, hq6_val⟩

/-- Exact first-order subgradient characterization of `diMinimizer r₁ r₂ c = caseControl i r₁ r₂ c`
for every `c > 0` and every `i : Fin 9`, valid across both interior points and switching
boundaries. -/
theorem diMinimizer_eq_caseControl_iff (i : Fin 9) {r₁ r₂ c : ℝ} (hc : 0 < c) :
    diMinimizer r₁ r₂ c = caseControl i r₁ r₂ c ↔
      ∃ α₁ α₂ : ℝ, IsSubgradAlpha r₁ r₂ (caseControl i r₁ r₂ c) α₁ α₂ ∧
        caseSlope i r₁ r₂ c = c * α₁ ∧ caseIntercept i r₁ r₂ c = -c * (α₁ + α₂) := by
  rw [eq_comm, eq_diMinimizer_iff_exists_isSubgradAlpha hc.le]
  refine exists_congr fun α₁ ↦ exists_congr fun α₂ ↦ and_congr_right fun _ ↦ ?_
  rw [caseControl_def, affineL2_eq_iff]

/-- Explicit closed-interval characterizations of `diMinimizer 1 1 c = caseControl i 1 1 c` for the
three active cases `i ∈ {0, 6, 8}` at `(r₁, r₂) = (1, 1)` and `c > 0`. -/
theorem caseControl_eq_diMinimizer_iff_interval_one_one {c : ℝ} (hc : 0 < c) :
    (diMinimizer 1 1 c = caseControl 0 1 1 c ↔ c ≤ 2 / 3) ∧
    (diMinimizer 1 1 c = caseControl 6 1 1 c ↔ 2 / 3 ≤ c ∧ c ≤ 6) ∧
    (diMinimizer 1 1 c = caseControl 8 1 1 c ↔ 6 ≤ c) := by
  have hmin := diMinimizer_one_one (c := c) hc
  rw [r1_r2_one_one.1, r1_r2_one_one.2] at hmin
  refine ⟨?_, ?_, ?_⟩
  · rw [hmin, caseControl_def, caseSlope_zero, caseIntercept_zero]
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ h1.le, fun _ ↦ rfl⟩
    · rw [affineL2_eq_iff]
      exact ⟨fun ⟨_, hb⟩ ↦ by linarith, fun hle ↦ ⟨rfl, by linarith [not_lt.mp h1]⟩⟩
    · rw [affineL2_eq_iff]
      exact ⟨fun ⟨ha, hb⟩ ↦ by linarith, fun hle ↦ absurd hle (by linarith [not_lt.mp h2])⟩
  · rw [hmin, caseControl_def, caseSlope_six, caseIntercept_six]
    split_ifs with h1 h2
    · rw [affineL2_eq_iff]
      exact ⟨fun ⟨_, hb⟩ ↦ by linarith, fun ⟨hlo, _⟩ ↦ absurd hlo (not_le_of_gt h1)⟩
    · rw [affineL2_eq_iff]
      exact ⟨fun _ ↦ ⟨not_lt.mp h1, h2.le⟩, fun _ ↦ ⟨rfl, by ring⟩⟩
    · rw [affineL2_eq_iff]
      exact ⟨fun ⟨ha, _⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨_, hhi⟩ ↦ ⟨by linarith [not_lt.mp h2], by linarith [not_lt.mp h2]⟩⟩
  · have hiff : diMinimizer 1 1 c = caseControl 8 1 1 c ↔
        ((1 : ℝ), (1 : ℝ), c) ∈ VSet 8 ∧ diDualFun 1 1 c = caseDual 8 1 1 c :=
      (case9_tfae hc).out 2 3
    rw [hiff, VSet_eight, mem_V9_iff_of_mem_I one_one_mem_I, caseDual_eight]
    exact ⟨fun ⟨h6, _⟩ ↦ by linarith, fun h6 ↦ ⟨by linarith,
      diDualFun_eq_diMinVal_of_cBar_le 1 1 (by rwa [cBar_one_one])⟩⟩

/-- Topological closure repair at `(r₁, r₂) = (1, 1)`: for every `c > 0` and each active case
`i ∈ {0, 6, 8}`, control equality `diMinimizer 1 1 c = caseControl i 1 1 c` holds if and only if
`c` belongs to the closure of `{c' | (1, 1, c') ∈ VSet i}` (whereas non-switching parameters
satisfy full three-way equivalence via `case_equiv_of_isNonSwitching`). -/
theorem caseControl_eq_diMinimizer_iff_closure_one_one {c : ℝ} (hc : 0 < c) :
    (diMinimizer 1 1 c = caseControl 0 1 1 c ↔
      c ∈ closure {c' : ℝ | (1, 1, c') ∈ VSet 0}) ∧
    (diMinimizer 1 1 c = caseControl 6 1 1 c ↔
      c ∈ closure {c' : ℝ | (1, 1, c') ∈ VSet 6}) ∧
    (diMinimizer 1 1 c = caseControl 8 1 1 c ↔
      c ∈ closure {c' : ℝ | (1, 1, c') ∈ VSet 8}) := by
  obtain ⟨h0, h6, h8⟩ := caseControl_eq_diMinimizer_iff_interval_one_one hc
  have hs0 : {c' : ℝ | (1, 1, c') ∈ VSet 0} = Set.Ioo (0 : ℝ) (2 / 3) := by
    ext c'; simp [VSet_zero, mem_V1_iff_of_mem_I one_one_mem_I]
  have hs6 : {c' : ℝ | (1, 1, c') ∈ VSet 6} = Set.Ico (2 / 3 : ℝ) 6 := by
    ext c'; simp only [Set.mem_ofPred_eq, VSet_six, mem_V7_iff_of_mem_I one_one_mem_I,
      Set.mem_Ico]; norm_num
  have hs8 : {c' : ℝ | (1, 1, c') ∈ VSet 8} = Set.Ici (6 : ℝ) := by
    ext c'; simp only [Set.mem_ofPred_eq, VSet_eight, mem_V9_iff_of_mem_I one_one_mem_I,
      Set.mem_Ici]; norm_num
  rw [hs0, closure_Ioo (by norm_num : (0 : ℝ) ≠ 2 / 3), hs6,
    closure_Ico (by norm_num : (2 / 3 : ℝ) ≠ 6), hs8, isClosed_Ici.closure_eq]
  exact ⟨h0.trans ⟨fun hle ↦ ⟨hc.le, hle⟩, fun hmem ↦ hmem.2⟩, h6, h8⟩

/-! ### 3. Discrepancy 3: Strictly Positive Least Exact Penalty at `(0, 0)` (`PDP_DI.tex:925--940`)
-/

/-- At `(r₁, r₂) = (0, 0)`, no real number `c` satisfies `Optimization.IsPosLeastExactPenaltyParam`
on `L2Unit`, because `0 ∈ diSolSet 0 0` already minimizes `diLagrangian 0 0 · c'` for every
`c' > 0`. -/
theorem not_exists_isPosLeastExactPenaltyParam_zero_zero :
    ¬ ∃ c : ℝ, Optimization.IsPosLeastExactPenaltyParam diPhi (diH 0 0) diPenaltySigma c := by
  rintro ⟨c, hc⟩
  have hcpos : 0 < c := hc.1.1
  have hmin : (0 : L2Unit) ∈ Optimization.penaltyMinSet diPhi (diH 0 0) diPenaltySigma (c / 2) := by
    rw [← diMinimizer_zero_zero (by linarith : (0 : ℝ) ≤ c / 2)]
    exact diMinimizer_mem_penaltyMinSet 0 0 (by linarith)
  have hsol : (0 : L2Unit) ∈ Optimization.eqConstrainedMinSet diPhi (diH 0 0) := by
    rw [← diSolSet_def, mem_diSolSet_iff_eq_optControlL2, optControlL2_def]
    simp [affineL2_zero_zero]
  exact Set.disjoint_left.mp (hc.2 (c / 2) (by linarith) (by linarith)) hmin hsol

/-- Non-stationary constant-velocity counterexample `(s₀, s_f, v₀, v_f) = (0, 1, 1, 1)`:
`(r₁, r₂) = (0, 0)` lies in Region XIII with `x₁*(t) = t` and `x₂*(t) = 1`, `cBar 0 0 = 0` is not
strictly positive, no real `c` is a strictly positive least exact penalty parameter, and the
nonnegative predicate `Optimization.IsLeastExactPenaltyParam` holds at `cBar 0 0 = 0`. -/
theorem counterexample_cor32_pos_least_exact_zero_zero :
    (r1 0 1 1 = 0 ∧ r2 1 1 = 0) ∧
    (r1 0 1 1, r2 1 1) ∈ regionSet .XIII ∧
    (∀ t : ℝ, optState1 0 1 1 1 t = t ∧ optState2 0 1 1 1 t = 1) ∧
    cBar (r1 0 1 1) (r2 1 1) = 0 ∧
    ¬ Optimization.IsPosLeastExactPenaltyParam diPhi (diH (r1 0 1 1) (r2 1 1))
        diPenaltySigma (cBar (r1 0 1 1) (r2 1 1)) ∧
    ¬ (∃ c : ℝ, Optimization.IsPosLeastExactPenaltyParam diPhi (diH 0 0) diPenaltySigma c) ∧
    Optimization.IsLeastExactPenaltyParam diPhi (diH 0 0) diPenaltySigma (cBar 0 0) := by
  have hr : r1 0 1 1 = 0 ∧ r2 1 1 = 0 := by rw [r1_def, r2_def]; norm_num
  have hreg : (r1 0 1 1, r2 1 1) ∈ regionSet .XIII := by
    rw [hr.1, hr.2, mem_regionSet_iff]; exact ⟨rfl, rfl⟩
  have htraj : ∀ t : ℝ, optState1 0 1 1 1 t = t ∧ optState2 0 1 1 1 t = 1 := by
    intro t; rw [optState1_def, optState2_def, optC1_def, optC2_def]; constructor <;> ring
  have hcbar : cBar (r1 0 1 1) (r2 1 1) = 0 := by rw [hr.1, hr.2, cBar_zero_zero]
  have hnot_pos : ¬ Optimization.IsPosLeastExactPenaltyParam diPhi (diH (r1 0 1 1) (r2 1 1))
      diPenaltySigma (cBar (r1 0 1 1) (r2 1 1)) := by
    rw [hr.1, hr.2, isPosLeastExactPenaltyParam_cBar_iff]; exact not_not.mpr rfl
  exact ⟨hr, hreg, htraj, hcbar, hnot_pos, not_exists_isPosLeastExactPenaltyParam_zero_zero,
    isLeastExactPenaltyParam_cBar 0 0⟩

/-- Sharp existence characterization across all boundary parameters `(r₁, r₂) ∈ ℝ²`: a strictly
positive least exact penalty parameter exists if and only if `(r₁, r₂) ≠ (0, 0)`. -/
theorem exists_isPosLeastExactPenaltyParam_iff (r₁ r₂ : ℝ) :
    (∃ c : ℝ, Optimization.IsPosLeastExactPenaltyParam diPhi (diH r₁ r₂) diPenaltySigma c) ↔
      (r₁, r₂) ≠ (0, 0) := by
  constructor
  · rintro ⟨c, hc⟩ hzero
    rw [Prod.ext_iff] at hzero
    rcases hzero with ⟨rfl, rfl⟩
    exact not_exists_isPosLeastExactPenaltyParam_zero_zero ⟨c, hc⟩
  · intro hne
    exact ⟨cBar r₁ r₂, (isPosLeastExactPenaltyParam_cBar_iff r₁ r₂).mpr hne⟩

/-! ### 4. Discrepancy 4: Remark 3.5 Dual Solution Threshold `c^* ≥ 2` vs `c^* ≥ 6` (`1282`) -/

/-- General dual-optimality equivalence for every `(r₁, r₂) ∈ ℝ²` and `c > 0`: attaining the
optimal value `diMinVal r₁ r₂`, maximizing `diDualFun r₁ r₂` on `[0, ∞)`, having zero derivative
`q'(c) = 0`, primal optimality `diMinimizer r₁ r₂ c ∈ diSolSet r₁ r₂`, and `cBar r₁ r₂ ≤ c` are all
equivalent. -/
theorem dual_solution_tfae_of_pos (r₁ r₂ : ℝ) {c : ℝ} (hc : 0 < c) :
    List.TFAE [
      diDualFun r₁ r₂ c = diMinVal r₁ r₂,
      IsMaxOn (diDualFun r₁ r₂) (Set.Ici 0) c,
      HasDerivAt (diDualFun r₁ r₂) 0 c,
      diMinimizer r₁ r₂ c ∈ diSolSet r₁ r₂,
      cBar r₁ r₂ ≤ c] := by
  tfae_have 5 → 2 := fun hle ↦ isMaxOn_diDualFun_of_cBar_le r₁ r₂ hle
  tfae_have 2 → 1 := fun hmax ↦ by
    have hge : diMinVal r₁ r₂ ≤ diDualFun r₁ r₂ c := by
      rw [← diDualFun_cBar r₁ r₂]; exact hmax (cBar_nonneg r₁ r₂)
    have hle : diDualFun r₁ r₂ c ≤ diMinVal r₁ r₂ := by
      rw [← diDualFun_cBar r₁ r₂]
      exact isMaxOn_diDualFun_of_cBar_le r₁ r₂ le_rfl (hc.le : c ∈ Set.Ici 0)
    exact le_antisymm hle hge
  tfae_have 1 → 4 := fun hq ↦ by
    have hlag_opt : diLagrangian r₁ r₂ (optControlL2 r₁ r₂) c = diMinVal r₁ r₂ := by
      have hz := diH_optControlL2 r₁ r₂
      rw [diH_def, Prod.mk.injEq] at hz
      rw [diLagrangian_apply, hz.1, hz.2, abs_zero, add_zero, mul_zero, add_zero,
        diPhi_optControlL2]
    have hg := diLagrangian_quadratic_growth r₁ r₂ hc.le (optControlL2 r₁ r₂)
    rw [hlag_opt, ← diDualFun_eq_diLagrangian_diMinimizer r₁ r₂ hc.le, hq, sub_self] at hg
    have hnorm0 : ‖optControlL2 r₁ r₂ - diMinimizer r₁ r₂ c‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    rw [mem_diSolSet_iff_eq_optControlL2]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  tfae_have 4 → 5 := fun hsol ↦ by
    rw [mem_diSolSet_iff_eq_optControlL2, ← caseControl_eight r₁ r₂ c] at hsol
    have hiff : diMinimizer r₁ r₂ c = caseControl 8 r₁ r₂ c ↔
        (r₁, r₂, c) ∈ VSet 8 ∧ diDualFun r₁ r₂ c = caseDual 8 r₁ r₂ c :=
      (case9_tfae hc).out 2 3
    have hv8 := (hiff.mp hsol).1
    rw [VSet_eight, mem_V9_iff_cBar] at hv8
    exact hv8.2
  tfae_have 5 → 3 := fun hle ↦ by
    have hv8 : (r₁, r₂, c) ∈ VSet 8 := by rw [VSet_eight, mem_V9_iff_cBar]; exact ⟨hc, hle⟩
    have hz0 : diH r₁ r₂ (diMinimizer r₁ r₂ c) = (0, 0) := by
      rw [(diMinimizer_eq_of_mem_VSet hv8).2.2.1, caseZTraj_eight]
    have hd := hasDerivAt_diDualFun r₁ r₂ hc
    rwa [hz0, diPenaltySigma_apply, abs_zero, add_zero] at hd
  tfae_have 3 → 5 := fun hd0 ↦ by
    have hsig : diPenaltySigma (diH r₁ r₂ (diMinimizer r₁ r₂ c)) = 0 :=
      (hasDerivAt_diDualFun r₁ r₂ hc).unique hd0
    rw [diH_def, diPenaltySigma_apply] at hsig
    have h1 : diH1 r₁ (diMinimizer r₁ r₂ c) = 0 :=
      abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (diH2 r₂ (diMinimizer r₁ r₂ c))])
        (abs_nonneg _))
    have h2 : diH2 r₂ (diMinimizer r₁ r₂ c) = 0 :=
      abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (diH1 r₁ (diMinimizer r₁ r₂ c))])
        (abs_nonneg _))
    have hs8 : (signFun (diH1 r₁ (diMinimizer r₁ r₂ c)),
        signFun (diH2 r₂ (diMinimizer r₁ r₂ c))) = caseSign 8 := by
      simp [caseSign_eight, h1, h2]
    have hv8 := (caseSign_diMinimizer_iff_mem_VSet 8 hc).mp hs8
    rw [VSet_eight, mem_V9_iff_cBar] at hv8
    exact hv8.2
  tfae_finish

/-- Sharp dual-optimality characterization for the `(s₀, s_f, v₀, v_f) = (0, 0, 1, 0)` instance
(`(r₁, r₂) = (1, 1)`): for `c > 0`, solving `q(c) = 2`, maximizing `q` on `[0, ∞)`, satisfying
`q'(c) = 0`, and `6 ≤ c` are all equivalent. -/
theorem rem35_dual_solution_iff_six_le {c : ℝ} (hc : 0 < c) :
    List.TFAE [
      diDualFun 1 1 c = 2,
      IsMaxOn (diDualFun 1 1) (Set.Ici 0) c,
      HasDerivAt (diDualFun 1 1) 0 c,
      6 ≤ c] := by
  have htfae := dual_solution_tfae_of_pos 1 1 hc
  rw [diMinVal_one_one, cBar_one_one] at htfae
  tfae_have 1 ↔ 4 := htfae.out 1 5
  tfae_have 2 ↔ 4 := htfae.out 2 5
  tfae_have 3 ↔ 4 := htfae.out 3 5
  tfae_finish

/-- Every parameter `c ∈ [2, 6)` fails to be a dual or primal solution for `(r₁, r₂) = (1, 1)`,
having `q(c) < 2`, `diMinimizer 1 1 c ∉ diSolSet 1 1`, and strictly positive derivative
`q'(c) = (6 - c) / 12 > 0`. -/
theorem counterexample_rem35_mem_Ico_two_six {c : ℝ} (hc : c ∈ Set.Ico (2 : ℝ) 6) :
    diDualFun 1 1 c < 2 ∧
    ¬ IsMaxOn (diDualFun 1 1) (Set.Ici 0) c ∧
    diMinimizer 1 1 c ∉ diSolSet 1 1 ∧
    HasDerivAt (diDualFun 1 1) ((6 - c) / 12) c ∧
    0 < (6 - c) / 12 := by
  rcases hc with ⟨hc2, hc6⟩
  have hcpos : 0 < c := by linarith
  have hv6 : ((1 : ℝ), (1 : ℝ), c) ∈ VSet 6 := by
    rw [VSet_six, mem_V7_iff_of_mem_I one_one_mem_I]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨_, _, hz6, hq6⟩ := diMinimizer_eq_of_mem_VSet hv6
  have hq_lt : diDualFun 1 1 c < 2 := by
    rw [hq6, caseDual_six]
    have hsq : 0 < (6 - c) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hmax_iff : IsMaxOn (diDualFun 1 1) (Set.Ici 0) c ↔ 6 ≤ c :=
    (rem35_dual_solution_iff_six_le hcpos).out 2 4
  have hnot_max : ¬ IsMaxOn (diDualFun 1 1) (Set.Ici 0) c :=
    fun hm ↦ not_le_of_gt hc6 (hmax_iff.mp hm)
  have hsol_iff : diMinimizer 1 1 c ∈ diSolSet 1 1 ↔ cBar 1 1 ≤ c :=
    (dual_solution_tfae_of_pos 1 1 hcpos).out 4 5
  have hnot_sol : diMinimizer 1 1 c ∉ diSolSet 1 1 := by
    intro hsol
    have h6 := hsol_iff.mp hsol
    rw [cBar_one_one] at h6
    linarith
  have hd : HasDerivAt (diDualFun 1 1) ((6 - c) / 12) c := by
    have hd0 := hasDerivAt_diDualFun 1 1 hcpos
    have hsig : diPenaltySigma (diH 1 1 (diMinimizer 1 1 c)) = (6 - c) / 12 := by
      rw [hz6, caseZTraj_six, diPenaltySigma_apply, abs_zero, add_zero,
        show -(1 / 12 : ℝ) * c + 1 - (1 / 2 : ℝ) * 1 = (6 - c) / 12 by ring,
        abs_of_pos (by linarith)]
    rwa [hsig] at hd0
  exact ⟨hq_lt, hnot_max, hnot_sol, hd, by linarith⟩

/-- Concrete counterexample at `c = 2` for `(s₀, s_f, v₀, v_f) = (0, 0, 1, 0)`
(`(r₁, r₂) = (1, 1)`): `q(2) = 4/3 < 2 = M_P`, `c = 2` does not maximize `q` on `[0, ∞)`,
`u₂(t) = 2 t - 2` has nonzero constraint residual `(1/3, 0)` (`u₂ ∉ diSolSet 1 1`), and
`q'(2) = 1/3 ≠ 0`. -/
theorem counterexample_rem35_c_star_ge_two :
    (diDualFun 1 1 2 = 4 / 3 ∧ diMinVal 1 1 = 2 ∧ diDualFun 1 1 2 < diMinVal 1 1) ∧
    ¬ IsMaxOn (diDualFun 1 1) (Set.Ici 0) 2 ∧
    (diMinimizer 1 1 2 = affineL2 2 (-2) ∧
      diH 1 1 (diMinimizer 1 1 2) = (1 / 3, 0) ∧
      diMinimizer 1 1 2 ∉ diSolSet 1 1) ∧
    (HasDerivAt (diDualFun 1 1) (1 / 3) 2 ∧ deriv (diDualFun 1 1) 2 = 1 / 3) := by
  obtain ⟨_, hnot_max, hnot_sol, hd, _⟩ :=
    counterexample_rem35_mem_Ico_two_six (c := 2) ⟨le_rfl, by norm_num⟩
  have hv6 : ((1 : ℝ), (1 : ℝ), (2 : ℝ)) ∈ VSet 6 := by
    rw [VSet_six, mem_V7_iff_of_mem_I one_one_mem_I]; norm_num
  obtain ⟨_, hctrl, hz, hq⟩ := diMinimizer_eq_of_mem_VSet hv6
  have hq_val : diDualFun 1 1 2 = 4 / 3 := by rw [hq, caseDual_six]; norm_num
  have hctrl_val : diMinimizer 1 1 2 = affineL2 2 (-2) := by
    rw [hctrl, caseControl_def, caseSlope_six, caseIntercept_six, affineL2_eq_iff]; norm_num
  have hz_val : diH 1 1 (diMinimizer 1 1 2) = (1 / 3, 0) := by
    rw [hz, caseZTraj_six]; norm_num
  have hd_val : HasDerivAt (diDualFun 1 1) (1 / 3) 2 := by
    convert hd using 1; norm_num
  exact ⟨⟨hq_val, diMinVal_one_one, by rw [hq_val, diMinVal_one_one]; norm_num⟩,
    hnot_max, ⟨hctrl_val, hz_val, hnot_sol⟩, ⟨hd_val, hd_val.deriv⟩⟩

end Papers.arxiv_2606_06756
