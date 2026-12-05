module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, Rakesh Sarkar,
   Sujoy Majumder, and Abhijit Banerjee, "Bohr type inequalities with one parameter for the
   class of self analytic maps on unit disc", arXiv:2608.09172 (v1),
   https://arxiv.org/abs/2608.09172. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.BohrInequality.Basic

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy

/-!
# One-Parameter Area-Functional, Quadratic-Coefficient, and Function-Value Bohr Inequalities

Formalization of the one-parameter subdisk-area, quadratic Maclaurin-coefficient, and centered
function-value Bohr-type inequalities on `Metric.ball (0 : ℂ) 1` from G. Haldar, R. Sarkar,
S. Majumder, and A. Banerjee, *Bohr type inequalities with one parameter for the class of self
analytic maps on unit disc*, `arXiv:2608.09172v1`.

## Main declarations

* `Complex.bohrMajorant_add_area_bohrExtremal`,
  `Complex.bohrMajorant_add_area_bohrExtremal_one_third_le_one_iff`,
  `Complex.bohrMajorant_add_area_bohrExtremal_one_fourth_le_one`: exact evaluation of
  $\sum_{k=0}^\infty |a_k| r^k + (\lambda / \pi) S_r$ on the extremal Möbius maps
  `Complex.bohrExtremal a`, sharp parameter characterization at $r = 1 / 3$, and validity for
  $a = 1 / 4$ across $\lambda \in (16 / 9, 1859 / 450)$ on $0 \le r \le 1 / 3$.
* `Complex.IsBoundedByOneOnDisc.bohrMajorant_add_mul_discSubdiskArea_div_pi_le_one`,
  `Complex.IsUnitDiscSelfMap.bohrMajorant_add_mul_discSubdiskArea_div_pi_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_discSubdiskArea_div_pi`,
  `Complex.exists_isUnitDiscSelfMap_le_norm_zero_one_lt_bohrMajorant_add_area_of_gt`: two-regime
  one-parameter subdisk-area Bohr inequality on $0 \le r \le 1 / 3$, together with sharpness of
  radius $1 / 3$ and sharpness of $\lambda \le 16 / 9$ on $|a_0| \ge 1 / 3$.
* `Complex.IsBoundedByOneOnDisc.summable_norm_taylorCoeffAtZero_sq_mul_pow_of_le_one`,
  `Complex.IsUnitDiscSelfMap.summable_norm_taylorCoeffAtZero_sq_mul_pow_of_le_one`,
  `Complex.tsum_norm_taylorCoeffAtZero_sq_mul_pow_bohrExtremal`,
  `Complex.one_lt_bohrMajorant_add_half_tsum_all_sq_bohrExtremal_three_fourths`,
  `Complex.one_lt_bohrMajorant_add_tsum_all_sq_bohrExtremal_eight_twentyfifths`: summability and
  Möbius evaluation of the unshifted ($k \ge 0$) quadratic series, with explicit automorphism
  counterexamples when $k = 0$ is included in the quadratic sum.
* `Complex.IsBoundedByOneOnDisc.bohrMajorant_add_mul_tsum_succ_sq_le_one`,
  `Complex.IsUnitDiscSelfMap.bohrMajorant_add_mul_tsum_succ_sq_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_tsum_succ_sq`,
  `Complex.exists_isUnitDiscSelfMap_le_norm_zero_one_lt_bohrMajorant_add_sq_of_gt`: sharp
  two-regime one-parameter quadratic-coefficient Bohr inequality ($k \ge 1$) on $0 \le r \le 1 / 3$,
  with sharpness of radius $1 / 3$ and of $\lambda \le 1 / 2$ on $|a_0| \ge 1 / 3$.
* `Complex.IsBoundedByOneOnDisc.norm_sub_zero_sq_add_norm_zero_add_mul_tail_le_one`,
  `Complex.IsUnitDiscSelfMap.norm_sub_zero_sq_add_norm_zero_add_mul_tail_le_one`,
  `Complex.exists_isUnitDiscSelfMap_le_norm_zero_one_lt_norm_sub_sq_add_tail_of_gt`: two-regime
  centered function-value Bohr inequality
  $|f(z) - a_0|^2 + |a_0| + \lambda \sum_{k=1}^\infty |a_k| r^k \le 1$ for $\|z\| \le 1 / 3$, with
  sharpness of $\lambda \le 1$ on $|a_0| \ge 1 / 3$.

## Source correspondence

* `BohrGHRS10.08.26.tex` (`arXiv:2608.09172v1`):
  - Remark 1.1 (`\eqref{e1.4a}`, lines 314–321):
    `Complex.bohrMajorant_add_area_bohrExtremal`,
    `Complex.bohrMajorant_add_area_bohrExtremal_one_third_le_one_iff`,
    `Complex.bohrMajorant_add_area_bohrExtremal_one_fourth_le_one`.
  - Theorem 1.1 (`\label{t1.1}`, `\eqref{e1.3}`, lines 327–330; proof lines 722–812) and
    Remark 1.2 (lines 444–446, $\lambda = 0$ specialization to
    `Complex.IsBoundedByOneOnDisc.bohrMajorant_le_one`):
    `Complex.IsBoundedByOneOnDisc.bohrMajorant_add_mul_discSubdiskArea_div_pi_le_one`,
    `Complex.IsUnitDiscSelfMap.bohrMajorant_add_mul_discSubdiskArea_div_pi_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_discSubdiskArea_div_pi`,
    `Complex.exists_isUnitDiscSelfMap_le_norm_zero_one_lt_bohrMajorant_add_area_of_gt`.
  - Theorem 1.3 (`\label{t1.3}`, `\eqref{e1.8}`, lines 541–545; proof lines 992–1007) and
    Remark 1.3 (lines 546–548, $\lambda = 0$ specialization to
    `Complex.IsUnitDiscSelfMap.bohrMajorant_le_one`):
    `Complex.one_lt_bohrMajorant_add_half_tsum_all_sq_bohrExtremal_three_fourths`,
    `Complex.one_lt_bohrMajorant_add_tsum_all_sq_bohrExtremal_eight_twentyfifths`,
    `Complex.IsBoundedByOneOnDisc.bohrMajorant_add_mul_tsum_succ_sq_le_one`,
    `Complex.IsUnitDiscSelfMap.bohrMajorant_add_mul_tsum_succ_sq_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_tsum_succ_sq`,
    `Complex.exists_isUnitDiscSelfMap_le_norm_zero_one_lt_bohrMajorant_add_sq_of_gt`.
  - Theorem 1.6 (`\label{t1.4}`, `\eqref{e1.9}`, lines 557–562; Table 2 lines 677–690; proof
    lines 1113–1123) and Remark 1.4 (lines 566–568, $\lambda = 1$ specialization to
    `Complex.IsUnitDiscSelfMap.norm_sub_zero_sq_add_bohrMajorant_le_one`):
    `Complex.IsBoundedByOneOnDisc.norm_sub_zero_sq_add_norm_zero_add_mul_tail_le_one`,
    `Complex.IsUnitDiscSelfMap.norm_sub_zero_sq_add_norm_zero_add_mul_tail_le_one`,
    `Complex.exists_isUnitDiscSelfMap_le_norm_zero_one_lt_norm_sub_sq_add_tail_of_gt`.

-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2608_09172

/-! ### Section 1: Extremal Möbius Evaluations for the Weighted Area Functional -/

section AreaExtremal

/-- Exact closed form of
`bohrMajorant (bohrExtremal a) r + lam / Real.pi * discSubdiskArea (bohrExtremal a) r`
for `a ∈ [0, 1)`, `0 ≤ r < 1`, and `lam : ℝ`. -/
theorem bohrMajorant_add_area_bohrExtremal {a : ℝ} (ha : a ∈ Ico 0 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (lam : ℝ) :
    bohrMajorant (bohrExtremal a) r + lam / Real.pi * discSubdiskArea (bohrExtremal a) r =
      a + (1 - a ^ 2) * r / (1 - a * r) +
        lam * r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2 := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  rw [bohrMajorant_bohrExtremal ha hr0 hr1,
    show lam / Real.pi * discSubdiskArea (bohrExtremal a) r =
      lam * (discSubdiskArea (bohrExtremal a) r / Real.pi) by ring,
    discSubdiskArea_bohrExtremal_div_pi ha_abs hr0 hr1]
  ring

/-- For `a ∈ [0, 1 / 3)` and `lam : ℝ`, the weighted area-Bohr functional of `bohrExtremal a` at
radius `1 / 3` is at most `1` if and only if
`lam ≤ 2 * (3 - a) * (3 + a) ^ 2 / (9 * (1 + a) ^ 2)`. -/
theorem bohrMajorant_add_area_bohrExtremal_one_third_le_one_iff {a : ℝ}
    (ha : a ∈ Ico 0 (1 / 3)) (lam : ℝ) :
    bohrMajorant (bohrExtremal a) (1 / 3) +
      lam / Real.pi * discSubdiskArea (bohrExtremal a) (1 / 3) ≤ 1 ↔
      lam ≤ 2 * (3 - a) * (3 + a) ^ 2 / (9 * (1 + a) ^ 2) := by
  have ha1 : a ∈ Ico 0 1 := ⟨ha.1, by linarith [ha.2]⟩
  rw [bohrMajorant_add_area_bohrExtremal ha1 (by norm_num) (by norm_num) lam]
  have h3a : 0 < 3 - a := by linarith [ha.2]
  have h9a2 : 0 < 9 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h1ap : 0 < 1 + a := by linarith [ha.1]
  rw [show (1 - a ^ 2) * (1 / 3 : ℝ) / (1 - a * (1 / 3)) = (1 - a ^ 2) / (3 - a) by
      rw [div_eq_div_iff (by linarith [ha.2]) h3a.ne']; ring,
    show lam * (1 / 3 : ℝ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 3) ^ 2) ^ 2 =
      9 * lam * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 by
      rw [div_eq_div_iff (by nlinarith [ha.1, ha.2]) (pow_ne_zero 2 h9a2.ne')]; ring]
  have hident : a + (1 - a ^ 2) / (3 - a) + 9 * lam * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 - 1 =
      (1 - a) ^ 2 / (9 - a ^ 2) ^ 2 *
        (9 * (1 + a) ^ 2 * lam - 2 * (3 - a) * (3 + a) ^ 2) := by
    field_simp
    ring
  have hfac_pos : 0 < (1 - a) ^ 2 / (9 - a ^ 2) ^ 2 := by positivity
  have h9ap_pos : 0 < 9 * (1 + a) ^ 2 := by positivity
  constructor
  · intro hle
    have hsub : (1 - a) ^ 2 / (9 - a ^ 2) ^ 2 *
        (9 * (1 + a) ^ 2 * lam - 2 * (3 - a) * (3 + a) ^ 2) ≤ 0 := by linarith
    have hlin : 9 * (1 + a) ^ 2 * lam - 2 * (3 - a) * (3 + a) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hsub hfac_pos
    rw [le_div_iff₀ h9ap_pos]
    linarith
  · intro hlam
    rw [le_div_iff₀ h9ap_pos] at hlam
    have hmul : (1 - a) ^ 2 / (9 - a ^ 2) ^ 2 *
        (9 * (1 + a) ^ 2 * lam - 2 * (3 - a) * (3 + a) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfac_pos.le (by linarith)
    linarith

/-- For every `lam ∈ (16 / 9, 1859 / 450)` and `0 ≤ r ≤ 1 / 3`, the Möbius automorphism
`bohrExtremal (1 / 4)` satisfies `bohrMajorant (bohrExtremal (1 / 4)) r +`
`lam / Real.pi * discSubdiskArea (bohrExtremal (1 / 4)) r ≤ 1`. -/
theorem bohrMajorant_add_area_bohrExtremal_one_fourth_le_one {lam : ℝ}
    (hlam : lam ∈ Ioo (16 / 9) (1859 / 450)) {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) :
    bohrMajorant (bohrExtremal (1 / 4)) r +
      lam / Real.pi * discSubdiskArea (bohrExtremal (1 / 4)) r ≤ 1 := by
  have hf : IsUnitDiscSelfMap (bohrExtremal (1 / 4)) :=
    isUnitDiscSelfMap_bohrExtremal (by norm_num)
  have hlam0 : 0 ≤ lam / Real.pi := div_nonneg (by linarith [hlam.1]) Real.pi_pos.le
  have hmono_m := bohrMajorant_mono hf.1 hr0 hr3 (by norm_num)
  have hmono_a := mul_le_mul_of_nonneg_left (discSubdiskArea_mono hf.1 hr3 (by norm_num)) hlam0
  have htop : bohrMajorant (bohrExtremal (1 / 4)) (1 / 3) +
      lam / Real.pi * discSubdiskArea (bohrExtremal (1 / 4)) (1 / 3) ≤ 1 :=
    (bohrMajorant_add_area_bohrExtremal_one_third_le_one_iff
      (by norm_num : (1 / 4 : ℝ) ∈ Ico 0 (1 / 3)) lam).mpr (by linarith [hlam.2])
  linarith

end AreaExtremal

/-! ### Section 2: Shared Extremal and Tail-Majorant Helpers -/

section Helpers

private lemma one_third_div_sqrt_one_sub_one_third_sq :
    (1 / 3 : ℝ) / Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) = Real.sqrt 2 / 4 := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  simp_rw [div_pow]
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

private lemma tsum_norm_taylorCoeffAtZero_succ_one_third_le_sqrt_two_div_four {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) :
    ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * (1 / 3) ^ (k + 1) ≤ Real.sqrt 2 / 4 := by
  have h := hf.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_sqrt
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have hsqrt_le : Real.sqrt (1 - ‖f 0‖ ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖f 0‖])
  calc ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * (1 / 3) ^ (k + 1)
      ≤ (1 / 3) * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) := h
    _ ≤ (1 / 3) * 1 / Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) := by gcongr
    _ = Real.sqrt 2 / 4 := by rw [mul_one, one_third_div_sqrt_one_sub_one_third_sq]

private lemma exists_isUnitDiscSelfMap_le_norm_zero_one_lt_bohrMajorant {r : ℝ}
    (hr3 : 1 / 3 < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ 1 / 3 ≤ ‖f 0‖ ∧ 1 < bohrMajorant f r := by
  have hm_lt : max (1 / 3) ((1 - r) / (2 * r)) < 1 :=
    max_lt (by norm_num) ((div_lt_one (by linarith)).mpr (by linarith))
  set a : ℝ := (max (1 / 3) ((1 - r) / (2 * r)) + 1) / 2
  have ha3 : 1 / 3 < a := by
    have hle : 1 / 3 ≤ max (1 / 3) ((1 - r) / (2 * r)) := le_max_left _ _
    dsimp [a]; linarith
  have ha_mem : a ∈ Ioo (max 0 ((1 - r) / (2 * r))) 1 := by
    refine ⟨max_lt (by linarith) ?_, by dsimp [a]; linarith⟩
    have hle : (1 - r) / (2 * r) ≤ max (1 / 3) ((1 - r) / (2 * r)) := le_max_right _ _
    dsimp [a]; linarith
  have ha0 : 0 ≤ a := by linarith
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0]; exact ha_mem.2
  refine ⟨bohrExtremal a, isUnitDiscSelfMap_bohrExtremal ha_abs, ?_,
    one_lt_bohrMajorant_bohrExtremal hr3 hr1 ha_mem⟩
  rw [bohrExtremal_apply_zero, Complex.norm_of_nonneg ha0]
  exact ha3.le

private lemma exists_bohrExtremal_le_norm_zero_of_continuousAt_one {P : (ℂ → ℂ) → Prop}
    {g : ℝ → ℝ} (hg : ContinuousAt g 1) (hpos : 0 < g 1)
    (hP : ∀ a : ℝ, 1 / 3 < a → a < 1 → |a| < 1 → 0 < g a → P (bohrExtremal a)) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ 1 / 3 ≤ ‖f 0‖ ∧ P f := by
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  obtain ⟨a, ⟨ha3, ha1⟩, ha2⟩ := hne.nonempty_of_mem <|
    Filter.inter_mem (Ioo_mem_nhdsLT (by norm_num : (1 / 3 : ℝ) < 1))
      ((hg.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hpos))
  have ha0 : 0 ≤ a := by linarith
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0]; exact ha1
  refine ⟨bohrExtremal a, isUnitDiscSelfMap_bohrExtremal ha_abs, ?_, hP a ha3 ha1 ha_abs ha2⟩
  rw [bohrExtremal_apply_zero, Complex.norm_of_nonneg ha0]
  exact ha3.le

end Helpers

/-! ### Section 3: One-Parameter Subdisk-Area Bohr Inequality -/

section AreaBohr

/-- **One-parameter subdisk-area Bohr inequality** for `IsBoundedByOneOnDisc`: if `0 ≤ r ≤ 1 / 3`
and either `0 ≤ lam ≤ 16 / 9` with `1 / 3 ≤ ‖f 0‖`, or
`0 ≤ lam ≤ 4 * (2 * Real.sqrt 2 - Real.sqrt 3) / (3 * Real.sqrt 2)` with `‖f 0‖ < 1 / 3`, then
`bohrMajorant f r + lam * (discSubdiskArea f r / Real.pi) ≤ 1`. -/
theorem IsBoundedByOneOnDisc.bohrMajorant_add_mul_discSubdiskArea_div_pi_le_one
    {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {r lam : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3)
    (hcond : (0 ≤ lam ∧ lam ≤ 16 / 9 ∧ 1 / 3 ≤ ‖f 0‖) ∨
      (0 ≤ lam ∧ lam ≤ 4 * (2 * Real.sqrt 2 - Real.sqrt 3) / (3 * Real.sqrt 2) ∧ ‖f 0‖ < 1 / 3)) :
    bohrMajorant f r + lam * (discSubdiskArea f r / Real.pi) ≤ 1 := by
  have hlam0 : 0 ≤ lam := hcond.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hmono_m := bohrMajorant_mono hf.1 hr0 hr (by norm_num)
  have hmono_a : lam * (discSubdiskArea f r / Real.pi) ≤
      lam * (discSubdiskArea f (1 / 3) / Real.pi) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (discSubdiskArea_mono hf.1 hr (by norm_num)) Real.pi_pos.le)
      hlam0
  suffices h13 : bohrMajorant f (1 / 3) + lam * (discSubdiskArea f (1 / 3) / Real.pi) ≤ 1 by
    linarith
  rw [bohrMajorant_eq_norm_zero_add_tsum hf.1 (by norm_num : |(1 / 3 : ℝ)| < 1)]
  set x : ℝ := ‖f 0‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := hf.norm_apply_zero_le_one
  have harea : discSubdiskArea f (1 / 3) / Real.pi ≤ 9 * (1 - x ^ 2) ^ 2 / 64 :=
    (hf.discSubdiskArea_div_pi_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1)).trans_eq (by rw [show ‖f 0‖ = x from rfl]; ring)
  rcases hcond with ⟨_, hlam16, hx3⟩ | ⟨_, hlam_b, hx3⟩
  · have htail := hf.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) hx3
    rw [show ‖f 0‖ = x from rfl] at htail
    have hden : 0 < 3 - x := by linarith
    rw [show (1 / 3 : ℝ) * (1 - x ^ 2) / (1 - (1 / 3) * x) = (1 - x ^ 2) / (3 - x) by
      rw [div_eq_div_iff (by linarith) hden.ne']; ring] at htail
    have hpoly_le : (3 - x) * (1 + x) ^ 2 ≤ 8 := by
      have hfac : 8 - (3 - x) * (1 + x) ^ 2 = (1 - x) * (5 - x ^ 2) := by ring
      nlinarith
    have hphi : 9 * lam * ((3 - x) * (1 + x) ^ 2) - 128 ≤ 0 := by
      have hnn : 0 ≤ (3 - x) * (1 + x) ^ 2 := by positivity
      nlinarith
    have hident : x + (1 - x ^ 2) / (3 - x) + lam * (9 * (1 - x ^ 2) ^ 2 / 64) - 1 =
        (1 - x) ^ 2 * (9 * lam * ((3 - x) * (1 + x) ^ 2) - 128) / (64 * (3 - x)) := by
      field_simp
      ring
    have hfrac : (1 - x) ^ 2 * (9 * lam * ((3 - x) * (1 + x) ^ 2) - 128) / (64 * (3 - x)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hphi)
        (by positivity)
    linarith [mul_le_mul_of_nonneg_left harea hlam0]
  · have htail := tsum_norm_taylorCoeffAtZero_succ_one_third_le_sqrt_two_div_four hf
    have hs2_le_s6 : Real.sqrt 2 / 4 ≤ 1 / Real.sqrt 6 := by
      rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow, div_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hs6_eq : 1 / Real.sqrt 6 = Real.sqrt 3 / (3 * Real.sqrt 2) := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, div_pow, mul_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hsq1 : (1 - x ^ 2) ^ 2 ≤ 1 := by
      have : 0 ≤ 1 - x ^ 2 := by nlinarith
      nlinarith [sq_nonneg x]
    have harea_q : lam * (discSubdiskArea f (1 / 3) / Real.pi) ≤ lam / 4 := by
      have h9 : 9 * (1 - x ^ 2) ^ 2 / 64 ≤ (1 : ℝ) / 4 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left (harea.trans h9) hlam0]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsum_eq : 1 / 3 + Real.sqrt 3 / (3 * Real.sqrt 2) +
        (4 * (2 * Real.sqrt 2 - Real.sqrt 3) / (3 * Real.sqrt 2)) / 4 = 1 := by
      field_simp
      ring
    linarith

/-- **One-parameter subdisk-area Bohr inequality** for `IsUnitDiscSelfMap` on `0 ≤ r ≤ 1 / 3`. -/
theorem IsUnitDiscSelfMap.bohrMajorant_add_mul_discSubdiskArea_div_pi_le_one
    {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) {r lam : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3)
    (hcond : (0 ≤ lam ∧ lam ≤ 16 / 9 ∧ 1 / 3 ≤ ‖f 0‖) ∨
      (0 ≤ lam ∧ lam ≤ 4 * (2 * Real.sqrt 2 - Real.sqrt 3) / (3 * Real.sqrt 2) ∧ ‖f 0‖ < 1 / 3)) :
    bohrMajorant f r + lam * (discSubdiskArea f r / Real.pi) ≤ 1 :=
  IsBoundedByOneOnDisc.bohrMajorant_add_mul_discSubdiskArea_div_pi_le_one
    hf.isBoundedByOneOnDisc hr0 hr hcond

/-- **Sharpness of radius `1 / 3`** in the one-parameter subdisk-area Bohr inequality: for every
`r ∈ (1 / 3, 1)` and `0 ≤ lam`, there exists a holomorphic unit-disc self-map `f` with
`1 / 3 ≤ ‖f 0‖` and `1 < bohrMajorant f r + lam * (discSubdiskArea f r / Real.pi)`. -/
theorem exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_discSubdiskArea_div_pi
    {r lam : ℝ} (hr3 : 1 / 3 < r) (hr1 : r < 1) (hlam : 0 ≤ lam) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ 1 / 3 ≤ ‖f 0‖ ∧
      1 < bohrMajorant f r + lam * (discSubdiskArea f r / Real.pi) := by
  obtain ⟨f, hf, hf0, hlt⟩ := exists_isUnitDiscSelfMap_le_norm_zero_one_lt_bohrMajorant hr3 hr1
  have hnn : 0 ≤ lam * (discSubdiskArea f r / Real.pi) :=
    mul_nonneg hlam (div_nonneg (discSubdiskArea_nonneg f r) Real.pi_pos.le)
  exact ⟨f, hf, hf0, by linarith⟩

/-- **Sharpness of `lam ≤ 16 / 9`** on `1 / 3 ≤ ‖f 0‖` in the one-parameter subdisk-area Bohr
inequality at `r = 1 / 3`. -/
theorem exists_isUnitDiscSelfMap_le_norm_zero_one_lt_bohrMajorant_add_area_of_gt {lam : ℝ}
    (hlam : 16 / 9 < lam) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ 1 / 3 ≤ ‖f 0‖ ∧
      1 < bohrMajorant f (1 / 3) + lam * (discSubdiskArea f (1 / 3) / Real.pi) := by
  let g : ℝ → ℝ := fun a ↦ 9 * lam * (1 + a) ^ 2 / (9 - a ^ 2) ^ 2 - 2 / (3 - a)
  refine exists_bohrExtremal_le_norm_zero_of_continuousAt_one (g := g)
    ((((continuous_const.mul ((continuous_const.add continuous_id).pow 2)).continuousAt).div
      (((continuous_const.sub (continuous_id.pow 2)).pow 2).continuousAt) (by norm_num)).sub
      (continuousAt_const.div (continuous_const.sub continuous_id).continuousAt (by norm_num)))
    (by dsimp [g]; linarith) fun a ha3 ha1 ha_abs hga ↦ ?_
  have ha0 : 0 ≤ a := by linarith
  rw [bohrMajorant_bohrExtremal ⟨ha0, ha1⟩ (by norm_num) (by norm_num),
    discSubdiskArea_bohrExtremal_div_pi ha_abs (by norm_num) (by norm_num)]
  have h2 : 3 - a ≠ 0 := by linarith
  have h4 : 9 - a ^ 2 ≠ 0 := by nlinarith
  rw [show (1 - a ^ 2) * (1 / 3 : ℝ) / (1 - a * (1 / 3)) = (1 - a ^ 2) / (3 - a) by
      rw [div_eq_div_iff (by linarith) h2]; ring,
    show (1 / 3 : ℝ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 3) ^ 2) ^ 2 =
      9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 by
      rw [div_eq_div_iff (by nlinarith) (pow_ne_zero 2 h4)]; ring]
  have hident : a + (1 - a ^ 2) / (3 - a) + lam * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) - 1 =
      (1 - a) ^ 2 * g a := by dsimp [g]; field_simp; ring
  linarith [mul_pos (sq_pos_of_pos (sub_pos.mpr ha1)) hga]

end AreaBohr

/-! ### Section 4: One-Parameter Quadratic-Coefficient Bohr Inequality and Lower-Index Analysis -/

section QuadraticBohr

/-- Summability of the full (`k ≥ 0`) quadratic Maclaurin series
`∑' k, ‖taylorCoeffAtZero f k‖ ^ 2 * u ^ k` for `IsBoundedByOneOnDisc f` and `u ∈ [0, 1]`. -/
theorem IsBoundedByOneOnDisc.summable_norm_taylorCoeffAtZero_sq_mul_pow_of_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Summable fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ ^ 2 * u ^ k :=
  (summable_nat_add_iff 1).mp (hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hu0 hu1)

/-- Summability of the full (`k ≥ 0`) quadratic Maclaurin series
`∑' k, ‖taylorCoeffAtZero f k‖ ^ 2 * u ^ k` for `IsUnitDiscSelfMap f` and `u ∈ [0, 1]`. -/
theorem IsUnitDiscSelfMap.summable_norm_taylorCoeffAtZero_sq_mul_pow_of_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Summable fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ ^ 2 * u ^ k :=
  IsBoundedByOneOnDisc.summable_norm_taylorCoeffAtZero_sq_mul_pow_of_le_one
    hf.isBoundedByOneOnDisc hu0 hu1

/-- Closed form of the full (`k ≥ 0`) quadratic Maclaurin series of `bohrExtremal a` for `|a| < 1`
and `u ∈ [0, 1]`:
`∑' k, ‖taylorCoeffAtZero (bohrExtremal a) k‖ ^ 2 * u ^ k =
  a ^ 2 + u * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * u)`. -/
theorem tsum_norm_taylorCoeffAtZero_sq_mul_pow_bohrExtremal {a : ℝ} (ha : |a| < 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑' k : ℕ, ‖taylorCoeffAtZero (bohrExtremal a) k‖ ^ 2 * u ^ k =
      a ^ 2 + u * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * u) := by
  have hs :=
    IsUnitDiscSelfMap.summable_norm_taylorCoeffAtZero_sq_mul_pow_of_le_one
      (isUnitDiscSelfMap_bohrExtremal ha) hu0 hu1
  rw [hs.tsum_eq_zero_add, taylorCoeffAtZero_bohrExtremal_zero, pow_zero, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs,
    tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_bohrExtremal ha hu0 hu1]

/-- **Counterexample for the unshifted (`k ≥ 0`) quadratic sum on `‖f 0‖ ∈ [1 / 3, 1)`**: the
non-constant disc automorphism `bohrExtremal (3 / 4)` satisfies `IsUnitDiscSelfMap`,
`‖bohrExtremal (3 / 4) 0‖ ∈ [1 / 3, 1)`, and strictly exceeds `1` at `r = 1 / 3` and
`lam = 1 / 2` when the `k = 0` term is included in the quadratic series. -/
theorem one_lt_bohrMajorant_add_half_tsum_all_sq_bohrExtremal_three_fourths :
    IsUnitDiscSelfMap (bohrExtremal (3 / 4)) ∧
      ‖bohrExtremal (3 / 4) 0‖ ∈ Ico (1 / 3 : ℝ) 1 ∧
      1 < bohrMajorant (bohrExtremal (3 / 4)) (1 / 3) +
        (1 / 2) * ∑' k : ℕ, ‖taylorCoeffAtZero (bohrExtremal (3 / 4)) k‖ ^ 2 * (1 / 3) ^ k := by
  refine ⟨isUnitDiscSelfMap_bohrExtremal (by norm_num), ?_, ?_⟩
  · rw [bohrExtremal_apply_zero, Complex.norm_of_nonneg (by norm_num)]
    norm_num
  · rw [bohrMajorant_bohrExtremal (by norm_num : (3 / 4 : ℝ) ∈ Ico 0 1) (by norm_num) (by norm_num),
      tsum_norm_taylorCoeffAtZero_sq_mul_pow_bohrExtremal (by norm_num : |(3 / 4 : ℝ)| < 1)
        (by norm_num) (by norm_num)]
    norm_num

/-- **Counterexample for the unshifted (`k ≥ 0`) quadratic sum on `‖f 0‖ ∈ [0, 1 / 3)`**: the
non-constant disc automorphism `bohrExtremal (8 / 25)` satisfies `IsUnitDiscSelfMap`,
`‖bohrExtremal (8 / 25) 0‖ ∈ [0, 1 / 3)`, and strictly exceeds `1` at `r = 1 / 3` and
`lam = (8 - 3 * Real.sqrt 2) / 4` when the `k = 0` term is included in the quadratic series. -/
theorem one_lt_bohrMajorant_add_tsum_all_sq_bohrExtremal_eight_twentyfifths :
    IsUnitDiscSelfMap (bohrExtremal (8 / 25)) ∧
      ‖bohrExtremal (8 / 25) 0‖ ∈ Ico (0 : ℝ) (1 / 3) ∧
      1 < bohrMajorant (bohrExtremal (8 / 25)) (1 / 3) +
        ((8 - 3 * Real.sqrt 2) / 4) *
          ∑' k : ℕ, ‖taylorCoeffAtZero (bohrExtremal (8 / 25)) k‖ ^ 2 * (1 / 3) ^ k := by
  refine ⟨isUnitDiscSelfMap_bohrExtremal (by norm_num), ?_, ?_⟩
  · rw [bohrExtremal_apply_zero, Complex.norm_of_nonneg (by norm_num)]
    norm_num
  · rw [bohrMajorant_bohrExtremal (by norm_num : (8 / 25 : ℝ) ∈ Ico 0 1)
        (by norm_num) (by norm_num),
      tsum_norm_taylorCoeffAtZero_sq_mul_pow_bohrExtremal (by norm_num : |(8 / 25 : ℝ)| < 1)
        (by norm_num) (by norm_num)]
    have hsqrt : Real.sqrt 2 < 17 / 12 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-- **One-parameter quadratic-coefficient Bohr inequality** for `IsBoundedByOneOnDisc`: if
`0 ≤ r ≤ 1 / 3` and either `0 ≤ lam ≤ 1 / 2` with `1 / 3 ≤ ‖f 0‖`, or
`0 ≤ lam ≤ (8 - 3 * Real.sqrt 2) / 4` with `‖f 0‖ < 1 / 3`, then
`bohrMajorant f r + lam * ∑' k, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (k + 1) ≤ 1`. -/
theorem IsBoundedByOneOnDisc.bohrMajorant_add_mul_tsum_succ_sq_le_one
    {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {r lam : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3)
    (hcond : (0 ≤ lam ∧ lam ≤ 1 / 2 ∧ 1 / 3 ≤ ‖f 0‖) ∨
      (0 ≤ lam ∧ lam ≤ (8 - 3 * Real.sqrt 2) / 4 ∧ ‖f 0‖ < 1 / 3)) :
    bohrMajorant f r +
      lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (k + 1)) ≤ 1 := by
  have hlam0 : 0 ≤ lam := hcond.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hmono_m := bohrMajorant_mono hf.1 hr0 hr (by norm_num)
  have hmono_q : (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (k + 1)) ≤
      ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 3) ^ (k + 1) :=
    (hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hr0 (by linarith)).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr _) (sq_nonneg _))
      (hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow (by norm_num) (by norm_num))
  suffices h13 : bohrMajorant f (1 / 3) +
      lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 3) ^ (k + 1)) ≤ 1 by
    linarith [mul_le_mul_of_nonneg_left hmono_q hlam0]
  rcases eq_or_lt_of_le hf.norm_apply_zero_le_one with hx1 | ha0
  · have hzero : (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 3) ^ (k + 1)) = 0 := by
      simp [fun k : ℕ ↦
        hf.taylorCoeffAtZero_eq_zero_of_norm_zero_eq_one hx1 (k := k + 1) (by omega)]
    rw [hzero, mul_zero, add_zero]
    exact hf.bohrMajorant_le_one (by norm_num) le_rfl
  rw [bohrMajorant_eq_norm_zero_add_tsum hf.1 (by norm_num : |(1 / 3 : ℝ)| < 1)]
  set x : ℝ := ‖f 0‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hden_q : 0 < 3 - x ^ 2 := by nlinarith [ha0.le]
  have hquad : (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 3) ^ (k + 1)) ≤
      (1 - x ^ 2) ^ 2 / (3 - x ^ 2) :=
    (hf.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_le ha0 (u := 1 / 3)
      (by norm_num) (by norm_num)).trans_eq <| by
        rw [show ‖f 0‖ = x from rfl, div_eq_div_iff (by nlinarith [ha0.le]) hden_q.ne']
        ring
  rcases hcond with ⟨_, hlam_half, hx3⟩ | ⟨_, hlam_b, hx3⟩
  · have htail := hf.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) hx3
    rw [show ‖f 0‖ = x from rfl] at htail
    have hden : 0 < 3 - x := by linarith
    rw [show (1 / 3 : ℝ) * (1 - x ^ 2) / (1 - (1 / 3) * x) = (1 - x ^ 2) / (3 - x) by
      rw [div_eq_div_iff (by linarith) hden.ne']; ring] at htail
    have hq_nn : 0 ≤ (1 - x ^ 2) ^ 2 / (3 - x ^ 2) := by positivity
    have hlam_q : lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 3) ^ (k + 1)) ≤
        (1 / 2) * ((1 - x ^ 2) ^ 2 / (3 - x ^ 2)) :=
      (mul_le_mul_of_nonneg_left hquad hlam0).trans (mul_le_mul_of_nonneg_right hlam_half hq_nn)
    have hident : x + (1 - x ^ 2) / (3 - x) + (1 / 2) * ((1 - x ^ 2) ^ 2 / (3 - x ^ 2)) - 1 =
        -((1 - x) ^ 3 * (9 + 4 * x - x ^ 2) / (2 * (3 - x) * (3 - x ^ 2))) := by
      field_simp
      ring
    have hpos_num : 0 ≤ (1 - x) ^ 3 * (9 + 4 * x - x ^ 2) / (2 * (3 - x) * (3 - x ^ 2)) :=
      div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ha0.le) 3) (by nlinarith [ha0.le]))
        (by positivity)
    linarith
  · have htail := tsum_norm_taylorCoeffAtZero_succ_one_third_le_sqrt_two_div_four hf
    have hq_third : (1 - x ^ 2) ^ 2 / (3 - x ^ 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hden_q (by norm_num)]
      have hprod : 0 ≤ x ^ 2 * (5 - 3 * x ^ 2) :=
        mul_nonneg (sq_nonneg x) (by nlinarith [ha0.le])
      linarith [show 1 * (3 - x ^ 2) - (1 - x ^ 2) ^ 2 * 3 = x ^ 2 * (5 - 3 * x ^ 2) by ring]
    have hlam_q : lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 3) ^ (k + 1)) ≤
        ((8 - 3 * Real.sqrt 2) / 4) * (1 / 3) :=
      (mul_le_mul_of_nonneg_left (hquad.trans hq_third) hlam0).trans
        (mul_le_mul_of_nonneg_right hlam_b (by norm_num))
    linarith

/-- **One-parameter quadratic-coefficient Bohr inequality** for `IsUnitDiscSelfMap` on
`0 ≤ r ≤ 1 / 3`. -/
theorem IsUnitDiscSelfMap.bohrMajorant_add_mul_tsum_succ_sq_le_one
    {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) {r lam : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3)
    (hcond : (0 ≤ lam ∧ lam ≤ 1 / 2 ∧ 1 / 3 ≤ ‖f 0‖) ∨
      (0 ≤ lam ∧ lam ≤ (8 - 3 * Real.sqrt 2) / 4 ∧ ‖f 0‖ < 1 / 3)) :
    bohrMajorant f r +
      lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (k + 1)) ≤ 1 :=
  IsBoundedByOneOnDisc.bohrMajorant_add_mul_tsum_succ_sq_le_one
    hf.isBoundedByOneOnDisc hr0 hr hcond

/-- **Sharpness of radius `1 / 3`** in the one-parameter quadratic-coefficient Bohr inequality:
for every `r ∈ (1 / 3, 1)` and `0 ≤ lam`, there exists a holomorphic unit-disc self-map `f` with
`1 / 3 ≤ ‖f 0‖` and
`1 < bohrMajorant f r + lam * ∑' k, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (k + 1)`. -/
theorem exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_tsum_succ_sq
    {r lam : ℝ} (hr3 : 1 / 3 < r) (hr1 : r < 1) (hlam : 0 ≤ lam) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ 1 / 3 ≤ ‖f 0‖ ∧
      1 < bohrMajorant f r +
        lam * ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (k + 1) := by
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨f, hf, hf0, hlt⟩ := exists_isUnitDiscSelfMap_le_norm_zero_one_lt_bohrMajorant hr3 hr1
  have hnn : 0 ≤ lam * ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (k + 1) :=
    mul_nonneg hlam (tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _))
  exact ⟨f, hf, hf0, by linarith⟩

/-- **Sharpness of `lam ≤ 1 / 2`** on `1 / 3 ≤ ‖f 0‖` in the one-parameter quadratic-coefficient
Bohr inequality at `r = 1 / 3`. -/
theorem exists_isUnitDiscSelfMap_le_norm_zero_one_lt_bohrMajorant_add_sq_of_gt {lam : ℝ}
    (hlam : 1 / 2 < lam) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ 1 / 3 ≤ ‖f 0‖ ∧
      1 < bohrMajorant f (1 / 3) +
        lam * ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 3) ^ (k + 1) := by
  let g : ℝ → ℝ := fun a ↦ lam * (1 + a) ^ 2 / (3 - a ^ 2) - 2 / (3 - a)
  refine exists_bohrExtremal_le_norm_zero_of_continuousAt_one (g := g)
    ((((continuous_const.mul ((continuous_const.add continuous_id).pow 2)).continuousAt).div
      ((continuous_const.sub (continuous_id.pow 2)).continuousAt) (by norm_num)).sub
      (continuousAt_const.div (continuous_const.sub continuous_id).continuousAt (by norm_num)))
    (by dsimp [g]; linarith) fun a ha3 ha1 ha_abs hga ↦ ?_
  have ha0 : 0 ≤ a := by linarith
  rw [bohrMajorant_bohrExtremal ⟨ha0, ha1⟩ (by norm_num) (by norm_num),
    tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_bohrExtremal ha_abs (by norm_num) (by norm_num)]
  have h2 : 3 - a ≠ 0 := by linarith
  have h4 : 3 - a ^ 2 ≠ 0 := by nlinarith
  rw [show (1 - a ^ 2) * (1 / 3 : ℝ) / (1 - a * (1 / 3)) = (1 - a ^ 2) / (3 - a) by
      rw [div_eq_div_iff (by linarith) h2]; ring,
    show (1 / 3 : ℝ) * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 3)) = (1 - a ^ 2) ^ 2 / (3 - a ^ 2) by
      rw [div_eq_div_iff (by nlinarith) h4]; ring]
  have hident : a + (1 - a ^ 2) / (3 - a) + lam * ((1 - a ^ 2) ^ 2 / (3 - a ^ 2)) - 1 =
      (1 - a) ^ 2 * g a := by dsimp [g]; field_simp; ring
  linarith [mul_pos (sq_pos_of_pos (sub_pos.mpr ha1)) hga]

end QuadraticBohr

/-! ### Section 5: One-Parameter Centered Function-Value Bohr Inequality -/

section FunctionValueBohr

/-- **One-parameter centered function-value Bohr inequality** for `IsBoundedByOneOnDisc`: if
`‖z‖ ≤ 1 / 3` and either `1 / 3 ≤ ‖f 0‖` with `lam ∈ (0, 1]`, or `‖f 0‖ < 1 / 3` with
`lam ∈ (0, 13 * Real.sqrt 2 / 12]`, then
`‖f z - f 0‖ ^ 2 + ‖f 0‖ + lam * ∑' k, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1) ≤ 1`. -/
theorem IsBoundedByOneOnDisc.norm_sub_zero_sq_add_norm_zero_add_mul_tail_le_one
    {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {z : ℂ} (hr : ‖z‖ ≤ 1 / 3) {lam : ℝ}
    (hcond : (1 / 3 ≤ ‖f 0‖ ∧ lam ∈ Ioc 0 1) ∨
      (‖f 0‖ < 1 / 3 ∧ lam ∈ Ioc 0 (13 * Real.sqrt 2 / 12))) :
    ‖f z - f 0‖ ^ 2 + ‖f 0‖ +
      lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1)) ≤ 1 := by
  have hlam0 : 0 ≤ lam := hcond.elim (fun h ↦ h.2.1.le) (fun h ↦ h.2.1.le)
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hs_r : Summable fun k : ℕ ↦ ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr
      (summable_norm_taylorCoeffAtZero_mul_pow hf.1 (by rw [abs_of_nonneg hr0]; linarith))
  have hs_3 : Summable fun k : ℕ ↦ ‖taylorCoeffAtZero f (k + 1)‖ * (1 / 3) ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr (summable_norm_taylorCoeffAtZero_mul_pow hf.1 (by norm_num))
  set T : ℝ := ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * (1 / 3) ^ (k + 1)
  have hT_nn : 0 ≤ T := tsum_nonneg fun k ↦ by positivity
  have hmono_t : (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) ≤ T :=
    hs_r.tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr _) (norm_nonneg _)) hs_3
  have hsub_le : ‖f z - f 0‖ ^ 2 ≤ T ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_apply_zero_le_tsum hf.1 hz_ball).trans hmono_t) 2
  suffices hT : T ^ 2 + ‖f 0‖ + lam * T ≤ 1 by
    linarith [mul_le_mul_of_nonneg_left hmono_t hlam0]
  set x : ℝ := ‖f 0‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := hf.norm_apply_zero_le_one
  rcases hcond with ⟨hx3, _, hlam1⟩ | ⟨hx3, _, hlam_b⟩
  · have htail := hf.tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) hx3
    change T ≤ _ at htail
    rw [show ‖f 0‖ = x from rfl] at htail
    have hden : 0 < 3 - x := by linarith
    rw [show (1 / 3 : ℝ) * (1 - x ^ 2) / (1 - (1 / 3) * x) = (1 - x ^ 2) / (3 - x) by
      rw [div_eq_div_iff (by linarith) hden.ne']; ring] at htail
    have hT2 : T ^ 2 ≤ ((1 - x ^ 2) / (3 - x)) ^ 2 := pow_le_pow_left₀ hT_nn htail 2
    have hlamT : lam * T ≤ (1 - x ^ 2) / (3 - x) :=
      (mul_le_of_le_one_left hT_nn hlam1).trans htail
    have hident : ((1 - x ^ 2) / (3 - x)) ^ 2 + x + (1 - x ^ 2) / (3 - x) - 1 =
        -((1 - x) ^ 3 * (x + 5) / (3 - x) ^ 2) := by
      field_simp
      ring
    have hnn : 0 ≤ (1 - x) ^ 3 * (x + 5) / (3 - x) ^ 2 :=
      div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx1) 3) (by linarith)) (by positivity)
    linarith
  · have htail : T ≤ Real.sqrt 2 / 4 :=
      tsum_norm_taylorCoeffAtZero_succ_one_third_le_sqrt_two_div_four hf
    have hT2 : T ^ 2 ≤ 1 / 8 := by
      calc T ^ 2 ≤ (Real.sqrt 2 / 4) ^ 2 := pow_le_pow_left₀ hT_nn htail 2
        _ = 1 / 8 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlamT : lam * T ≤ 13 / 24 := by
      calc lam * T ≤ (13 * Real.sqrt 2 / 12) * (Real.sqrt 2 / 4) :=
            mul_le_mul hlam_b htail hT_nn (by positivity)
        _ = 13 / 24 := by
            have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            calc (13 * Real.sqrt 2 / 12) * (Real.sqrt 2 / 4)
                = 13 * (Real.sqrt 2 * Real.sqrt 2) / 48 := by ring
              _ = 13 / 24 := by rw [hs2]; norm_num
    linarith

/-- **One-parameter centered function-value Bohr inequality** for `IsUnitDiscSelfMap` on
`‖z‖ ≤ 1 / 3`. -/
theorem IsUnitDiscSelfMap.norm_sub_zero_sq_add_norm_zero_add_mul_tail_le_one
    {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) {z : ℂ} (hr : ‖z‖ ≤ 1 / 3) {lam : ℝ}
    (hcond : (1 / 3 ≤ ‖f 0‖ ∧ lam ∈ Ioc 0 1) ∨
      (‖f 0‖ < 1 / 3 ∧ lam ∈ Ioc 0 (13 * Real.sqrt 2 / 12))) :
    ‖f z - f 0‖ ^ 2 + ‖f 0‖ +
      lam * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖z‖ ^ (k + 1)) ≤ 1 :=
  IsBoundedByOneOnDisc.norm_sub_zero_sq_add_norm_zero_add_mul_tail_le_one
    hf.isBoundedByOneOnDisc hr hcond

/-- **Sharpness of `lam ≤ 1`** on `1 / 3 ≤ ‖f 0‖` in the centered function-value Bohr inequality
at `z = 1 / 3`. -/
theorem exists_isUnitDiscSelfMap_le_norm_zero_one_lt_norm_sub_sq_add_tail_of_gt {lam : ℝ}
    (hlam : 1 < lam) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ 1 / 3 ≤ ‖f 0‖ ∧
      1 < ‖f (1 / 3 : ℂ) - f 0‖ ^ 2 + ‖f 0‖ +
        lam * ∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ * ‖(1 / 3 : ℂ)‖ ^ (k + 1) := by
  let g : ℝ → ℝ := fun a ↦ (1 - a) * (1 + a) ^ 2 / (3 - a) ^ 2 + lam * (1 + a) / (3 - a) - 1
  refine exists_bohrExtremal_le_norm_zero_of_continuousAt_one (g := g)
    (((((continuous_const.sub continuous_id).mul
      ((continuous_const.add continuous_id).pow 2)).continuousAt).div
      (((continuous_const.sub continuous_id).pow 2).continuousAt) (by norm_num)).add
      (((continuous_const.mul (continuous_const.add continuous_id)).continuousAt).div
        ((continuous_const.sub continuous_id).continuousAt) (by norm_num)) |>.sub
      continuousAt_const)
    (by dsimp [g]; linarith) fun a ha3 ha1 _ hga ↦ ?_
  have ha0 : 0 ≤ a := by linarith
  have hden_c : (1 : ℂ) - (a : ℂ) * (1 / 3) ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr (by linarith) : ((1 - a * (1 / 3) : ℝ) : ℂ) ≠ 0)
  have h3a_c : (3 : ℂ) - (a : ℂ) ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr (by linarith) : ((3 - a : ℝ) : ℂ) ≠ 0)
  have hsub_val : bohrExtremal a (1 / 3 : ℂ) - bohrExtremal a 0 =
      -((1 - a ^ 2 : ℝ) : ℂ) / ((3 - a : ℝ) : ℂ) := by
    rw [bohrExtremal_apply, bohrExtremal_apply_zero, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, show ((3 - a : ℝ) : ℂ) = 3 - (a : ℂ) by push_cast; rfl]
    field_simp
    ring
  have hsub_sq : ‖bohrExtremal a (1 / 3 : ℂ) - bohrExtremal a 0‖ ^ 2 =
      (1 - a ^ 2) ^ 2 / (3 - a) ^ 2 := by
    rw [hsub_val, norm_div, norm_neg, Complex.norm_of_nonneg (by nlinarith),
      Complex.norm_of_nonneg (by linarith), div_pow]
  have h2 : 3 - a ≠ 0 := by linarith
  rw [hsub_sq, bohrExtremal_apply_zero, Complex.norm_of_nonneg ha0,
    show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num,
    tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal ⟨ha0, ha1⟩ (by norm_num) (by norm_num),
    show (1 / 3 : ℝ) * (1 - a ^ 2) / (1 - (1 / 3) * a) = (1 - a ^ 2) / (3 - a) by
      rw [div_eq_div_iff (by linarith) h2]; ring]
  have hident : (1 - a ^ 2) ^ 2 / (3 - a) ^ 2 + a + lam * ((1 - a ^ 2) / (3 - a)) - 1 =
      (1 - a) * g a := by dsimp [g]; field_simp; ring
  linarith [mul_pos (sub_pos.mpr ha1) hga]

end FunctionValueBohr

end Papers.arxiv_2608_09172
