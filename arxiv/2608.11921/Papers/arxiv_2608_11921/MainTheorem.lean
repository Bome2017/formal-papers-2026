module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang and Lilu Zhao, "Products of
   Two Integers Avoiding Perfect Powers", arXiv:2608.11921 (2026-08-12 source),
   https://arxiv.org/abs/2608.11921. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11921.ExplicitConstants

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ZetaValues
import Papers.arxiv_2608_11921.KernelAsymptotics

/-!
# Main Asymptotic Theorem and Solutions to Problems 34 and 35

Formalization of Section 1 (`\label{thm1}`,
`\eqref{eq:main}`–`\eqref{eq:exactdifference}`) and Section 5
of Quan-Hui Yang and Lilu Zhao, *Products of Two Integers Avoiding Perfect Powers*
(`arXiv:2608.11921`).

## Main declarations
- **General-$d$ asymptotics & main theorem**: `tendsto_sub_powerAvoidMaxRepeat_div`,
  `tendsto_sub_powerAvoidMaxDistinct_div`, `main_theorem` (`\label{thm:main}`, `\eqref{eq:main}`,
  `\eqref{eq:Cd}`, `\eqref{eq:exactdifference}`).
- **Cubes ($d = 3$) & Problem 35**: `tendsto_sub_powerAvoidMaxRepeat_three_div`,
  `tendsto_sub_powerAvoidMaxDistinct_three_div`, `fjkpsProblem35_true`,
  `eventually_fjkps_d3_bounds`, `corollary_d3`.
- **Fourth powers, $d \ge 4$, & Problem 34**: `tendsto_sub_powerAvoidMaxRepeat_four_div`,
  `tendsto_sub_powerAvoidMaxDistinct_four_div`, `not_fjkpsProblem34_two`,
  `corollary_d4`.

## Source correspondence
- Section 1 (`lines 126–142`): `eventually_fjkps_d3_bounds`,
  `fjkpsProblem35_true`, `not_fjkpsProblem34_two`.
- Section 1 & Section 5 (`lines 175–196`, `lines 786–822`):
  `tendsto_sub_powerAvoidMaxRepeat_div`, `tendsto_sub_powerAvoidMaxDistinct_div`,
  `main_theorem` (`\label{thm:main}`, `\eqref{eq:main}`, `\eqref{eq:Cd}`,
  `\eqref{eq:exactdifference}`).
- Sections 1 & 5.1 (`lines 208–219`, `lines 827–841`): `corollary_d3`.
- Sections 1 & 5.2 (`lines 221–235`, `lines 843–858`): `corollary_d4`.

## Formalization Notes
None in this module. See `VolumeRegion.lean` (`YangZhao20260810.tex:546`).
-/

@[expose] public section

namespace Papers.arxiv_2608_11921

open Filter
open scoped ArithmeticFunction.Moebius Topology

section AsymptoticHelpers

private lemma rpow_div_rpow_eq {d : ℕ} (hd : 3 ≤ d) {n t : ℕ} :
    ((n : ℝ) / (t : ℝ) ^ d) ^ ((2 : ℝ) / d) = (n : ℝ) ^ ((2 : ℝ) / d) / (t : ℝ) ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [Real.div_rpow (Nat.cast_nonneg n) (pow_nonneg ht_nn d),
    ← Real.rpow_natCast (t : ℝ) d, ← Real.rpow_mul ht_nn]
  have hmul : (d : ℝ) * ((2 : ℝ) / d) = 2 := by field_simp [hd_ne]
  rw [hmul, Real.rpow_two]

private lemma sum_Icc_one_inv_sq_eq_range (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ^ 2) =
      ∑ t ∈ Finset.range (T + 1), (1 : ℝ) / (t : ℝ) ^ 2 := by
  have hset : Finset.range (T + 1) = insert 0 (Finset.Icc 1 T) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 T := by simp
  rw [hset, Finset.sum_insert h0]
  simp

private lemma tendsto_sum_Icc_one_inv_sq :
    Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have h := hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine h.congr fun T ↦ ?_
  exact (sum_Icc_one_inv_sq_eq_range T).symm

private lemma sum_Icc_tail_inv_sq_le (T₀ M : ℕ) :
    (∑ t ∈ Finset.Icc (T₀ + 1) M, (1 : ℝ) / (t : ℝ) ^ 2) ≤
      Real.pi ^ 2 / 6 - ∑ t ∈ Finset.Icc 1 T₀, (1 : ℝ) / (t : ℝ) ^ 2 := by
  have hle_sum : ∀ K : ℕ, ∑ t ∈ Finset.Icc 1 K, (1 : ℝ) / (t : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
    fun K ↦ by
      rw [← hasSum_zeta_two.tsum_eq]
      exact hasSum_zeta_two.summable.sum_le_tsum (Finset.Icc 1 K) fun _ _ ↦ by positivity
  by_cases hTM : T₀ ≤ M
  · have hunion : Finset.Icc 1 M = Finset.Icc 1 T₀ ∪ Finset.Icc (T₀ + 1) M := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 T₀) (Finset.Icc (T₀ + 1) M) :=
      Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        have h1 := (Finset.mem_Icc.mp ht1).2
        have h2 := (Finset.mem_Icc.mp ht2).1
        omega
    have hsum : (∑ t ∈ Finset.Icc 1 T₀, (1 : ℝ) / (t : ℝ) ^ 2) +
        ∑ t ∈ Finset.Icc (T₀ + 1) M, (1 : ℝ) / (t : ℝ) ^ 2 =
        ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (t : ℝ) ^ 2 := by
      rw [← Finset.sum_union hdisj, ← hunion]
    linarith [hle_sum M]
  · have hemp : Finset.Icc (T₀ + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    linarith [hle_sum T₀]

private lemma tendsto_rpow_inv_nat_atTop {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / d)) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (1 : ℝ) / d)).comp
    tendsto_natCast_atTop_atTop

private lemma nat_pow_le_of_mem_Icc_floor_rpow {d n t : ℕ}
    (ht : t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊) (hd : 3 ≤ d) :
    (t : ℝ) ^ d ≤ n := by
  have ht_le : (t : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / d) :=
    (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)).mp (Finset.mem_Icc.mp ht).2
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (t : ℝ) ^ d ≤ ((n : ℝ) ^ ((1 : ℝ) / d)) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le d
    _ = ((n : ℝ) ^ ((1 : ℝ) / d)) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
    _ = (n : ℝ) ^ (((1 : ℝ) / d) * d) := (Real.rpow_mul (Nat.cast_nonneg n) _ _).symm
    _ = (n : ℝ) ^ (1 : ℝ) := by rw [one_div_mul_cancel hd_ne]
    _ = n := Real.rpow_one _

private lemma tendsto_kernelCount_div_const_atTop {d : ℕ} (hd : 3 ≤ d) {t : ℕ} (ht : 1 ≤ t) :
    Tendsto
      (fun n : ℕ ↦
        (boundedPairKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ) /
          (alphaConst d * EulerProduct.squarefreeBoxDelta (d - 1) *
            (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)))
      atTop (𝓝 (1 / (t : ℝ) ^ 2)) := by
  let A : ℝ := alphaConst d * EulerProduct.squarefreeBoxDelta (d - 1)
  have hA_pos : 0 < A := mul_pos (alphaConst_pos hd) (EulerProduct.squarefreeBoxDelta_pos (d - 1))
  have htd_pos : 0 < (t : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr ht) d
  have ht2_pos : 0 < (t : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr ht) 2
  have hX_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / (t : ℝ) ^ d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const htd_pos
  have hK := (tendsto_boundedPairKernelCount_div hd).comp hX_top
  have hlog_ratio :
      Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) / (t : ℝ) ^ d) / Real.log n) ^ (d - 3))
        atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 - Real.log ((t : ℝ) ^ d) / Real.log n)
        atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    rw [sub_zero] at h0
    have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / (t : ℝ) ^ d) / Real.log n)
        atTop (𝓝 1) := by
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hn_ne : (n : ℝ) ≠ 0 := (zero_lt_one.trans hn1).ne'
      have hlogn_ne : Real.log n ≠ 0 := (Real.log_pos hn1).ne'
      rw [Real.log_div hn_ne htd_pos.ne', sub_div, div_self hlogn_ne]
    simpa using h1.pow (d - 3)
  have hprod := hK.mul ((tendsto_const_nhds (x := (1 : ℝ) / (t : ℝ) ^ 2)).mul hlog_ratio)
  have hlim_eq : 1 * (1 / (t : ℝ) ^ 2 * 1) = 1 / (t : ℝ) ^ 2 := by ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [hX_top.eventually (eventually_gt_atTop (1 : ℝ)), eventually_ge_atTop 2]
    with n hX1 hn2
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hX_pow : ((n : ℝ) / (t : ℝ) ^ d) ^ ((2 : ℝ) / d) ≠ 0 :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans hX1) _).ne'
  have hn_pow : (n : ℝ) ^ ((2 : ℝ) / d) ≠ 0 :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans hn1) _).ne'
  have hlogX_pow : (Real.log ((n : ℝ) / (t : ℝ) ^ d)) ^ (d - 3) ≠ 0 :=
    pow_ne_zero _ (Real.log_pos hX1).ne'
  have hlogn_pow : (Real.log n) ^ (d - 3) ≠ 0 := pow_ne_zero _ (Real.log_pos hn1).ne'
  dsimp only [Function.comp_apply, A] at hK ⊢
  rw [div_pow, rpow_div_rpow_eq hd]
  field_simp [hA_pos.ne', ht2_pos.ne', hn_pow, hlogX_pow, hlogn_pow]

private lemma tendsto_sum_boundedPairKernelCount_div {d : ℕ} (hd : 3 ≤ d) :
    Tendsto
      (fun n : ℕ ↦
        (∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
          (boundedPairKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ)) /
          (alphaConst d * EulerProduct.squarefreeBoxDelta (d - 1) * (Real.pi ^ 2 / 6) *
            (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let A : ℝ := alphaConst d * EulerProduct.squarefreeBoxDelta (d - 1)
  let Z : ℝ := Real.pi ^ 2 / 6
  have hA_pos : 0 < A := mul_pos (alphaConst_pos hd) (EulerProduct.squarefreeBoxDelta_pos (d - 1))
  have hZ_pos : 0 < Z := div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)
  obtain ⟨C, hC_pos, hC⟩ := exists_boundedPairKernelCount_le hd
  let B : ℝ := C * (2 : ℝ) ^ (d - 3)
  have hB_pos : 0 < B := mul_pos hC_pos (by positivity)
  let ε : ℝ := min (δ * Z / 4) (δ * Z * A / (4 * B))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hZ_tail : Tendsto (fun T : ℕ ↦ Z - ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := Z)).sub tendsto_sum_Icc_one_inv_sq
    rwa [show Z - Real.pi ^ 2 / 6 = 0 from sub_self Z] at hsub
  obtain ⟨T₀, hT₀_tail⟩ := (hZ_tail.eventually (gt_mem_nhds hε_pos)).exists
  let P_lim : ℝ := ∑ t ∈ Finset.Icc 1 T₀, (1 : ℝ) / (t : ℝ) ^ 2
  have hP_le_Z : P_lim ≤ Z := by
    rw [show Z = Real.pi ^ 2 / 6 from rfl, ← hasSum_zeta_two.tsum_eq]
    exact hasSum_zeta_two.summable.sum_le_tsum (Finset.Icc 1 T₀) fun _ _ ↦ by positivity
  have htail_ε : Z - P_lim < ε := hT₀_tail
  have hpref_lim :
      Tendsto
        (fun n : ℕ ↦
          (∑ t ∈ Finset.Icc 1 T₀, (boundedPairKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ)) /
            (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)))
        atTop (𝓝 P_lim) := by
    have hsum := tendsto_finsetSum (Finset.Icc 1 T₀) fun t ht ↦
      tendsto_kernelCount_div_const_atTop hd (Finset.mem_Icc.mp ht).1
    refine hsum.congr fun n ↦ ?_
    rw [Finset.sum_div]
  have hev_pref := (Metric.tendsto_atTop.mp hpref_lim) (δ * Z / 4) (by positivity)
  have hev_floor : ∀ᶠ n : ℕ in atTop, T₀ ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊ :=
    (tendsto_nat_floor_atTop.comp (tendsto_rpow_inv_nat_atTop hd)).eventually
      (eventually_ge_atTop T₀)
  obtain ⟨N₀, hN₀_pref⟩ := hev_pref
  obtain ⟨N₁, hN₁_fl⟩ := eventually_atTop.mp hev_floor
  refine ⟨max 3 (max N₀ N₁), fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hnN0 : N₀ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnN1 : N₁ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hT_le_fl : T₀ ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊ := hN₁_fl n hnN1
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hlogn_ge1 : 1 ≤ Real.log n := by
    have hexp : Real.exp 1 ≤ n :=
      (le_trans (by linarith [Real.exp_one_lt_d9]) (by exact_mod_cast hn3 : (3 : ℝ) ≤ n))
    simpa using Real.log_le_log (Real.exp_pos 1) hexp
  have hQ_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos _) (pow_pos (by linarith) _)
  have hunion : Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊ =
      Finset.Icc 1 T₀ ∪ Finset.Icc (T₀ + 1) ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊ := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 T₀)
      (Finset.Icc (T₀ + 1) ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊) :=
    Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
      have h1 := (Finset.mem_Icc.mp ht1).2
      have h2 := (Finset.mem_Icc.mp ht2).1
      omega
  let pref := ∑ t ∈ Finset.Icc 1 T₀,
    (boundedPairKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ)
  let tail := ∑ t ∈ Finset.Icc (T₀ + 1) ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
    (boundedPairKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ)
  have hsplit : (∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
      (boundedPairKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ)) = pref + tail := by
    dsimp only [pref, tail]
    rw [hunion, Finset.sum_union hdisj]
  have hpref_err : dist (pref / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3))) P_lim <
      δ * Z / 4 := hN₀_pref n hnN0
  have htail_bd : tail / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) ≤
      (B / A) * (Z - P_lim) := by
    have hterm : ∀ t ∈ Finset.Icc (T₀ + 1) ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
        (boundedPairKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ) ≤
          B * ((n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) * ((1 : ℝ) / (t : ℝ) ^ 2) :=
      fun t ht ↦ by
        have ht1 : 1 ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
        have ht_fl : t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊ :=
          Finset.mem_Icc.mpr ⟨ht1, (Finset.mem_Icc.mp ht).2⟩
        have htd_pos : 0 < (t : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr ht1) d
        have htd_le : (t : ℝ) ^ d ≤ n := nat_pow_le_of_mem_Icc_floor_rpow ht_fl hd
        have hX1 : 1 ≤ (n : ℝ) / (t : ℝ) ^ d := (one_le_div htd_pos).mpr htd_le
        have hXn : (n : ℝ) / (t : ℝ) ^ d ≤ n :=
          div_le_self hn_pos.le (one_le_pow₀ (Nat.one_le_cast.mpr ht1))
        have h1log : 1 + Real.log ((n : ℝ) / (t : ℝ) ^ d) ≤ 2 * Real.log n := by
          have hlog_le : Real.log ((n : ℝ) / (t : ℝ) ^ d) ≤ Real.log n :=
            Real.log_le_log (by linarith) hXn
          linarith
        have h1log_nn : 0 ≤ 1 + Real.log ((n : ℝ) / (t : ℝ) ^ d) :=
          add_nonneg zero_le_one (Real.log_nonneg hX1)
        have hpow_le : (1 + Real.log ((n : ℝ) / (t : ℝ) ^ d)) ^ (d - 3) ≤
            (2 : ℝ) ^ (d - 3) * (Real.log n) ^ (d - 3) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ h1log_nn h1log _
        calc (boundedPairKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ)
            ≤ C * ((n : ℝ) / (t : ℝ) ^ d) ^ ((2 : ℝ) / d) *
                (1 + Real.log ((n : ℝ) / (t : ℝ) ^ d)) ^ (d - 3) := hC _ hX1
          _ = C * ((n : ℝ) ^ ((2 : ℝ) / d) / (t : ℝ) ^ 2) *
                (1 + Real.log ((n : ℝ) / (t : ℝ) ^ d)) ^ (d - 3) := by
              rw [rpow_div_rpow_eq hd]
          _ ≤ C * ((n : ℝ) ^ ((2 : ℝ) / d) / (t : ℝ) ^ 2) *
                ((2 : ℝ) ^ (d - 3) * (Real.log n) ^ (d - 3)) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = B * ((n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) *
                ((1 : ℝ) / (t : ℝ) ^ 2) := by
              dsimp only [B]; ring
    have hsum_le : tail ≤ B * ((n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) *
        ∑ t ∈ Finset.Icc (T₀ + 1) ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊, (1 : ℝ) / (t : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have htail_inv := sum_Icc_tail_inv_sq_le T₀ ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊
    have hden_pos : 0 < A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3) := by
      rw [mul_assoc]; exact mul_pos hA_pos hQ_pos
    rw [div_le_iff₀ hden_pos]
    calc tail
        ≤ B * ((n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) * (Z - P_lim) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left htail_inv (by positivity))
      _ = (B / A) * (Z - P_lim) *
            (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) := by
          field_simp [hA_pos.ne']
  have htail_nn : 0 ≤ tail / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) := by
    refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) ?_
    rw [mul_assoc]; exact (mul_pos hA_pos hQ_pos).le
  have htail_lt : tail / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) < δ * Z / 4 := by
    calc tail / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3))
        ≤ (B / A) * (Z - P_lim) := htail_bd
      _ < (B / A) * ε := mul_lt_mul_of_pos_left htail_ε (by positivity)
      _ ≤ (B / A) * (δ * Z * A / (4 * B)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = δ * Z / 4 := by field_simp [hA_pos.ne', hB_pos.ne']
  have hZ_diff_lt : Z - P_lim < δ * Z / 4 := htail_ε.trans_le (min_le_left _ _)
  have hsum_err : |(pref + tail) / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) - Z| <
      δ * Z := by
    rw [add_div]
    rw [Real.dist_eq] at hpref_err
    have hid : pref / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) +
        tail / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) - Z =
        (pref / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) - P_lim) +
          tail / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) - (Z - P_lim) := by
      ring
    rw [hid]
    calc |(pref / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) - P_lim) +
            tail / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) - (Z - P_lim)|
        ≤ |(pref / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) - P_lim) +
            tail / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3))| + |Z - P_lim| :=
          abs_sub _ _
      _ ≤ |pref / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) - P_lim| +
            |tail / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3))| + |Z - P_lim| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |pref / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) - P_lim| +
            tail / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) + (Z - P_lim) := by
          rw [abs_of_nonneg htail_nn, abs_of_nonneg (sub_nonneg.mpr hP_le_Z)]
      _ < δ * Z / 4 + δ * Z / 4 + δ * Z / 4 := by linarith
      _ < δ * Z := by linarith [mul_pos hδ hZ_pos]
  rw [Real.dist_eq, hsplit]
  have hfactor : (pref + tail) / (A * Z * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) - 1 =
      ((pref + tail) / (A * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) - Z) / Z := by
    field_simp [hZ_pos.ne', hA_pos.ne', hQ_pos.ne']
  change |(pref + tail) / (A * Z * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) - 1| < δ
  rw [hfactor, abs_div, abs_of_pos hZ_pos, div_lt_iff₀ hZ_pos]
  exact hsum_err

private lemma tendsto_selfCompKernelCount_terms_div_zero {d : ℕ} (hd : 3 ≤ d) :
    Tendsto
      (fun n : ℕ ↦
        (∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
          (selfCompKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ)) /
          ((n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)))
      atTop (𝓝 0) ∧
    Tendsto
      (fun n : ℕ ↦
        (selfCompKernelCount d n : ℝ) /
          ((n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)))
      atTop (𝓝 0) := by
  rcases Nat.even_or_odd d with heven | hodd
  · have hd4 : 4 ≤ d := by
      obtain ⟨k, hk⟩ := heven
      omega
    have hlog_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hpi_inv : Tendsto (fun n : ℕ ↦ (Real.pi ^ 2 / 6) / Real.log n) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero] using
        (tendsto_const_nhds (x := Real.pi ^ 2 / 6)).mul hlog_inv
    have hE_le : ∀ {X : ℝ}, 0 ≤ X → (selfCompKernelCount d X : ℝ) ≤ X ^ ((2 : ℝ) / d) := by
      intro X hX
      rw [selfCompKernelCount_even_ite (by omega) heven hX, Nat.cast_sum]
      calc ∑ s ∈ Finset.Icc 1 ⌊X ^ ((2 : ℝ) / d)⌋₊,
              ((if Squarefree s then 1 else 0 : ℕ) : ℝ)
          ≤ ∑ _s ∈ Finset.Icc 1 ⌊X ^ ((2 : ℝ) / d)⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = (⌊X ^ ((2 : ℝ) / d)⌋₊ : ℝ) := by simp
        _ ≤ X ^ ((2 : ℝ) / d) := Nat.floor_le (Real.rpow_nonneg hX _)
    refine ⟨squeeze_zero' ?_ ?_ hpi_inv, squeeze_zero' ?_ ?_ hlog_inv⟩
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          (pow_nonneg (Real.log_pos hn1).le _))
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hlog1 : 1 ≤ Real.log n := by
        have hexp : Real.exp 1 ≤ n :=
          (le_trans (by linarith [Real.exp_one_lt_d9]) (by exact_mod_cast hn : (3 : ℝ) ≤ n))
        simpa using Real.log_le_log (Real.exp_pos 1) hexp
      have hlog_pow : Real.log n ≤ (Real.log n) ^ (d - 3) :=
        le_self_pow₀ hlog1 (by omega)
      have hn_pow : 0 < (n : ℝ) ^ ((2 : ℝ) / d) :=
        Real.rpow_pos_of_pos (zero_lt_one.trans hn1) _
      have hsum_le : (∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
          (selfCompKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ)) ≤
          (n : ℝ) ^ ((2 : ℝ) / d) * (Real.pi ^ 2 / 6) := by
        calc (∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
              (selfCompKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ))
            ≤ ∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
                (n : ℝ) ^ ((2 : ℝ) / d) * ((1 : ℝ) / (t : ℝ) ^ 2) :=
              Finset.sum_le_sum fun _ _ ↦
                (hE_le (by positivity)).trans_eq (by
                  rw [rpow_div_rpow_eq hd, mul_one_div])
          _ = (n : ℝ) ^ ((2 : ℝ) / d) *
                ∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊, (1 : ℝ) / (t : ℝ) ^ 2 := by
              rw [← Finset.mul_sum]
          _ ≤ (n : ℝ) ^ ((2 : ℝ) / d) * (Real.pi ^ 2 / 6) := by
              refine mul_le_mul_of_nonneg_left ?_ hn_pow.le
              simpa using sum_Icc_tail_inv_sq_le 0 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊
      have hden_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3) :=
        mul_pos hn_pow (pow_pos (by linarith) _)
      rw [div_le_iff₀ hden_pos]
      calc (∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
              (selfCompKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ))
          ≤ (n : ℝ) ^ ((2 : ℝ) / d) * (Real.pi ^ 2 / 6) := hsum_le
        _ = ((Real.pi ^ 2 / 6) / Real.log n) * ((n : ℝ) ^ ((2 : ℝ) / d) * Real.log n) := by
            field_simp [(by linarith : Real.log n ≠ 0)]
        _ ≤ ((Real.pi ^ 2 / 6) / Real.log n) *
              ((n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_pow hn_pow.le) (by positivity)
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      exact div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          (pow_nonneg (Real.log_pos hn1).le _))
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hlog1 : 1 ≤ Real.log n := by
        have hexp : Real.exp 1 ≤ n :=
          (le_trans (by linarith [Real.exp_one_lt_d9]) (by exact_mod_cast hn : (3 : ℝ) ≤ n))
        simpa using Real.log_le_log (Real.exp_pos 1) hexp
      have hlog_pow : Real.log n ≤ (Real.log n) ^ (d - 3) :=
        le_self_pow₀ hlog1 (by omega)
      have hn_pow : 0 < (n : ℝ) ^ ((2 : ℝ) / d) :=
        Real.rpow_pos_of_pos (zero_lt_one.trans hn1) _
      have hden_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3) :=
        mul_pos hn_pow (pow_pos (by linarith) _)
      rw [div_le_iff₀ hden_pos]
      calc (selfCompKernelCount d n : ℝ)
          ≤ (n : ℝ) ^ ((2 : ℝ) / d) := hE_le (Nat.cast_nonneg n)
        _ = (1 / Real.log n) * ((n : ℝ) ^ ((2 : ℝ) / d) * Real.log n) := by
            field_simp [(by linarith : Real.log n ≠ 0)]
        _ ≤ (1 / Real.log n) * ((n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_pow hn_pow.le) (by positivity)
  · have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_inv_nat_atTop hd)
    refine ⟨squeeze_zero' ?_ ?_ hinv, squeeze_zero' ?_ ?_ hinv⟩
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          (pow_nonneg (Real.log_pos hn1).le _))
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hlog1 : 1 ≤ Real.log n := by
        have hexp : Real.exp 1 ≤ n :=
          (le_trans (by linarith [Real.exp_one_lt_d9]) (by exact_mod_cast hn : (3 : ℝ) ≤ n))
        simpa using Real.log_le_log (Real.exp_pos 1) hexp
      have hlog_pow : 1 ≤ (Real.log n) ^ (d - 3) := one_le_pow₀ hlog1
      have hn_pow1 : 0 < (n : ℝ) ^ ((1 : ℝ) / d) :=
        Real.rpow_pos_of_pos (zero_lt_one.trans hn1) _
      have hn_split : (n : ℝ) ^ ((2 : ℝ) / d) =
          (n : ℝ) ^ ((1 : ℝ) / d) * (n : ℝ) ^ ((1 : ℝ) / d) := by
        rw [← Real.rpow_add (zero_lt_one.trans hn1)]; congr 1; ring
      have hsum_eq : (∑ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
          (selfCompKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ)) =
          (⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊ : ℝ) := by
        have h1 : ∀ t ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊,
            (selfCompKernelCount d ((n : ℝ) / (t : ℝ) ^ d) : ℝ) = 1 := fun t ht ↦ by
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have hX1 : 1 ≤ (n : ℝ) / (t : ℝ) ^ d :=
            (one_le_div (pow_pos (Nat.cast_pos.mpr ht1) d)).mpr
              (nat_pow_le_of_mem_Icc_floor_rpow ht hd)
          rw [selfCompKernelCount_odd hd hodd hX1, Nat.cast_one]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc]
        simp
      have hden_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3) :=
        mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hn1) _) (pow_pos (by linarith) _)
      rw [div_le_iff₀ hden_pos, hsum_eq]
      calc (⌊(n : ℝ) ^ ((1 : ℝ) / d)⌋₊ : ℝ)
          ≤ (n : ℝ) ^ ((1 : ℝ) / d) := Nat.floor_le hn_pow1.le
        _ = (1 / (n : ℝ) ^ ((1 : ℝ) / d)) * ((n : ℝ) ^ ((2 : ℝ) / d) * 1) := by
            rw [hn_split]; field_simp [hn_pow1.ne']
        _ ≤ (1 / (n : ℝ) ^ ((1 : ℝ) / d)) *
              ((n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_pow (Real.rpow_nonneg (Nat.cast_nonneg n) _))
              (by positivity)
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      exact div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          (pow_nonneg (Real.log_pos hn1).le _))
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hlog1 : 1 ≤ Real.log n := by
        have hexp : Real.exp 1 ≤ n :=
          (le_trans (by linarith [Real.exp_one_lt_d9]) (by exact_mod_cast hn : (3 : ℝ) ≤ n))
        simpa using Real.log_le_log (Real.exp_pos 1) hexp
      have hlog_pow : 1 ≤ (Real.log n) ^ (d - 3) := one_le_pow₀ hlog1
      have hn_pow1 : 0 < (n : ℝ) ^ ((1 : ℝ) / d) :=
        Real.rpow_pos_of_pos (zero_lt_one.trans hn1) _
      have hn_split : (n : ℝ) ^ ((2 : ℝ) / d) =
          (n : ℝ) ^ ((1 : ℝ) / d) * (n : ℝ) ^ ((1 : ℝ) / d) := by
        rw [← Real.rpow_add (zero_lt_one.trans hn1)]; congr 1; ring
      have hden_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3) :=
        mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hn1) _) (pow_pos (by linarith) _)
      rw [div_le_iff₀ hden_pos, selfCompKernelCount_odd hd hodd (by linarith), Nat.cast_one]
      have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / d) := Real.one_le_rpow hn1.le (by positivity)
      calc (1 : ℝ)
          ≤ (n : ℝ) ^ ((1 : ℝ) / d) := h1_le_pow
        _ = (1 / (n : ℝ) ^ ((1 : ℝ) / d)) * ((n : ℝ) ^ ((2 : ℝ) / d) * 1) := by
            rw [hn_split]; field_simp [hn_pow1.ne']
        _ ≤ (1 / (n : ℝ) ^ ((1 : ℝ) / d)) *
              ((n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_pow (Real.rpow_nonneg (Nat.cast_nonneg n) _))
              (by positivity)

end AsymptoticHelpers

section MainTheoremSection

/-- Main asymptotic formula for $n - f_{2,d}(n)$ (`\eqref{eq:main}`): for fixed `d ≥ 3`,
`((n : ℝ) - powerAvoidMaxRepeat 2 d n) ~ mainAsympConst d * n ^ (2 / d) * (Real.log n) ^ (d - 3)`
as `n → ∞`. -/
theorem tendsto_sub_powerAvoidMaxRepeat_div {d : ℕ} (hd : 3 ≤ d) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxRepeat 2 d n) /
        (mainAsympConst d * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)))
      atTop (𝓝 1) := by
  have hK := tendsto_sum_boundedPairKernelCount_div hd
  have hE := (tendsto_selfCompKernelCount_terms_div_zero hd).1.const_mul
    ((1 / 2 : ℝ) / mainAsympConst d)
  rw [mul_zero] at hE
  have hsum := hK.add hE
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have ha : alphaConst d ≠ 0 := (alphaConst_pos hd).ne'
  have hΔ : EulerProduct.squarefreeBoxDelta (d - 1) ≠ 0 :=
    (EulerProduct.squarefreeBoxDelta_pos (d - 1)).ne'
  have hn_pow : (n : ℝ) ^ ((2 : ℝ) / d) ≠ 0 :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans hn1) _).ne'
  have hlog_pow : (Real.log n) ^ (d - 3) ≠ 0 := pow_ne_zero _ (Real.log_pos hn1).ne'
  rw [sub_powerAvoidMaxRepeat_eq_real hd n, Finset.sum_add_distrib, mul_add, add_div,
    mainAsympConst_def]
  field_simp [Real.pi_ne_zero, ha, hΔ, hn_pow, hlog_pow]
  ring

/-- Main asymptotic formula for $n - F_{2,d}(n)$ (`\eqref{eq:main}`): for fixed `d ≥ 3`,
`((n : ℝ) - powerAvoidMaxDistinct 2 d n) ~ mainAsympConst d * n ^ (2 / d) * (Real.log n) ^ (d - 3)`
as `n → ∞`. -/
theorem tendsto_sub_powerAvoidMaxDistinct_div {d : ℕ} (hd : 3 ≤ d) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxDistinct 2 d n) /
        (mainAsympConst d * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)))
      atTop (𝓝 1) := by
  have hrep := tendsto_sub_powerAvoidMaxRepeat_div hd
  have hE := (tendsto_selfCompKernelCount_terms_div_zero hd).2.const_mul (1 / mainAsympConst d)
  rw [mul_zero] at hE
  have hsub := hrep.sub hE
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hC : mainAsympConst d ≠ 0 := (mainAsympConst_pos hd).ne'
  have hn_pow : (n : ℝ) ^ ((2 : ℝ) / d) ≠ 0 :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans hn1) _).ne'
  have hlog_pow : (Real.log n) ^ (d - 3) ≠ 0 := pow_ne_zero _ (Real.log_pos hn1).ne'
  have hdiff := congrArg (Nat.cast (R := ℝ)) (powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat hd n)
  have hle := powerAvoidMaxRepeat_le_powerAvoidMaxDistinct (k := 2) (d := d) (by omega)
    (by omega) n
  rw [Nat.cast_sub hle] at hdiff
  have hF_eq : (n : ℝ) - powerAvoidMaxDistinct 2 d n =
      ((n : ℝ) - powerAvoidMaxRepeat 2 d n) - selfCompKernelCount d n := by linarith
  rw [hF_eq]
  field_simp [hC, hn_pow, hlog_pow]

/-- Main theorem: for every fixed `d ≥ 3`, as `n → ∞`,
$n - F_{2,d}(n) \sim n - f_{2,d}(n) \sim C_d\, n^{2/d} (\log n)^{d-3}$ (`\eqref{eq:main}`),
$C_d = \frac{\pi^2}{12}\,\alpha_d\,\Delta_{d-1}$ (`\eqref{eq:Cd}`), and
$F_{2,d}(n) - f_{2,d}(n)$ equals $1$ for odd $d$ and
$\sum_{s \le n^{2/d}} \mu^2(s)$ for even $d$ (`\eqref{eq:exactdifference}`). -/
theorem main_theorem {d : ℕ} (hd : 3 ≤ d) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxDistinct 2 d n) /
        ((n : ℝ) - powerAvoidMaxRepeat 2 d n))
      atTop (𝓝 1) ∧
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxDistinct 2 d n) /
        (mainAsympConst d * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)))
      atTop (𝓝 1) ∧
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxRepeat 2 d n) /
        (mainAsympConst d * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)))
      atTop (𝓝 1) ∧
    mainAsympConst d =
      (Real.pi ^ 2 / 12) * alphaConst d * EulerProduct.squarefreeBoxDelta (d - 1) ∧
    (Odd d → ∀ n : ℕ, 1 ≤ n →
      (powerAvoidMaxDistinct 2 d n : ℝ) - powerAvoidMaxRepeat 2 d n = 1) ∧
    (Even d → ∀ n : ℕ,
      (powerAvoidMaxDistinct 2 d n : ℝ) - powerAvoidMaxRepeat 2 d n =
        ∑ s ∈ Finset.Icc 1 ⌊(n : ℝ) ^ ((2 : ℝ) / d)⌋₊, (μ s : ℝ) ^ 2) := by
  have hF := tendsto_sub_powerAvoidMaxDistinct_div hd
  have hf := tendsto_sub_powerAvoidMaxRepeat_div hd
  have hratio : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxDistinct 2 d n) /
        ((n : ℝ) - powerAvoidMaxRepeat 2 d n))
      atTop (𝓝 1) := by
    have hdiv := hF.div hf one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hden_pos : 0 < mainAsympConst d * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3) :=
      mul_pos (mul_pos (mainAsympConst_pos hd) (Real.rpow_pos_of_pos (zero_lt_one.trans hn1) _))
        (pow_pos (Real.log_pos hn1) _)
    dsimp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hden_pos.ne']
  refine ⟨hratio, hF, hf, mainAsympConst_def d, ?_, ?_⟩
  · intro hodd n hn
    have h := congrArg (Nat.cast (R := ℝ))
      (powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat_odd hd hodd hn)
    have hle := powerAvoidMaxRepeat_le_powerAvoidMaxDistinct (k := 2) (d := d) (by omega)
      (by omega) n
    rwa [Nat.cast_sub hle, Nat.cast_one] at h
  · intro heven n
    exact powerAvoidMaxDistinct_sub_powerAvoidMaxRepeat_even_real hd heven n

end MainTheoremSection

section CubesAndProblem35

/-- Cubic asymptotic formula for $n - f_{2,3}(n)$ (Corollary 1.3):
`((n : ℝ) - powerAvoidMaxRepeat 2 3 n) ~ mainAsympConst 3 * n ^ (2 / 3)` as `n → ∞`. -/
theorem tendsto_sub_powerAvoidMaxRepeat_three_div :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxRepeat 2 3 n) /
        (mainAsympConst 3 * (n : ℝ) ^ ((2 : ℝ) / 3)))
      atTop (𝓝 1) := by
  simpa using tendsto_sub_powerAvoidMaxRepeat_div (d := 3) le_rfl

/-- Cubic asymptotic formula for $n - F_{2,3}(n)$ (Corollary 1.3):
`((n : ℝ) - powerAvoidMaxDistinct 2 3 n) ~ mainAsympConst 3 * n ^ (2 / 3)` as `n → ∞`. -/
theorem tendsto_sub_powerAvoidMaxDistinct_three_div :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxDistinct 2 3 n) /
        (mainAsympConst 3 * (n : ℝ) ^ ((2 : ℝ) / 3)))
      atTop (𝓝 1) := by
  simpa using tendsto_sub_powerAvoidMaxDistinct_div (d := 3) le_rfl

/-- Affirmative solution to Problem 35 of Fleiner–Juhász–Kövér–Pach–Sándor:
there exists a constant `c` (`mainAsympConst 3`) such that
`((n : ℝ) - powerAvoidMaxRepeat 2 3 n) / n ^ (2 / 3) → c` as `n → ∞`. -/
theorem fjkpsProblem35_true : fjkpsProblem35 := by
  refine ⟨mainAsympConst 3, ?_⟩
  have h := tendsto_sub_powerAvoidMaxRepeat_three_div.const_mul (mainAsympConst 3)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC_ne : mainAsympConst 3 ≠ 0 := (mainAsympConst_pos (by omega)).ne'
  have hp_ne : (n : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  field_simp [hC_ne, hp_ne]

/-- Asymptotic two-sided bounds of Fleiner–Juhász–Kövér–Pach–Sándor for `d = 3`:
there exist constants `c₁, c₂ > 0` such that eventually as `n → ∞`,
`c₁ * n ^ (2 / 3) < n - F_{2,3}(n) ≤ n - f_{2,3}(n) < c₂ * n ^ (2 / 3)`. -/
theorem eventually_fjkps_d3_bounds :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ ((2 : ℝ) / 3) < (n : ℝ) - powerAvoidMaxDistinct 2 3 n ∧
      (n : ℝ) - powerAvoidMaxDistinct 2 3 n ≤ (n : ℝ) - powerAvoidMaxRepeat 2 3 n ∧
      (n : ℝ) - powerAvoidMaxRepeat 2 3 n < c₂ * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have hC : 0 < mainAsympConst 3 := mainAsympConst_pos (by omega)
  refine ⟨mainAsympConst 3 / 2, by linarith, 2 * mainAsympConst 3, by linarith, ?_⟩
  have hlo := tendsto_sub_powerAvoidMaxDistinct_three_div.eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hhi := tendsto_sub_powerAvoidMaxRepeat_three_div.eventually
    (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hlo, hhi, eventually_ge_atTop 1] with n hFn hfn hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_pos : 0 < mainAsympConst 3 * (n : ℝ) ^ ((2 : ℝ) / 3) :=
    mul_pos hC (Real.rpow_pos_of_pos hn_pos _)
  have h1 : mainAsympConst 3 / 2 * (n : ℝ) ^ ((2 : ℝ) / 3) <
      (n : ℝ) - powerAvoidMaxDistinct 2 3 n := by
    rw [lt_div_iff₀ hden_pos] at hFn
    linarith
  have h2 : (n : ℝ) - powerAvoidMaxDistinct 2 3 n ≤ (n : ℝ) - powerAvoidMaxRepeat 2 3 n := by
    have hle : powerAvoidMaxRepeat 2 3 n ≤ powerAvoidMaxDistinct 2 3 n :=
      powerAvoidMaxRepeat_le_powerAvoidMaxDistinct (k := 2) (d := 3) (by omega) (by omega) n
    have hleR : (powerAvoidMaxRepeat 2 3 n : ℝ) ≤ powerAvoidMaxDistinct 2 3 n := by
      exact_mod_cast hle
    linarith
  have h3 : (n : ℝ) - powerAvoidMaxRepeat 2 3 n <
      2 * mainAsympConst 3 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [div_lt_iff₀ hden_pos] at hfn
    linarith
  exact ⟨h1, h2, h3⟩

/-- Corollary 1.3: asymptotic formulas for $n - F_{2,3}(n)$ and
$n - f_{2,3}(n)$, exact Euler product for $C_3$, rigorous decimal enclosure
`0.7075209 < C_3 < 0.7075210`, and affirmative resolution of Problem 35. -/
theorem corollary_d3 :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxDistinct 2 3 n) /
        (mainAsympConst 3 * (n : ℝ) ^ ((2 : ℝ) / 3)))
      atTop (𝓝 1) ∧
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxRepeat 2 3 n) /
        (mainAsympConst 3 * (n : ℝ) ^ ((2 : ℝ) / 3)))
      atTop (𝓝 1) ∧
    mainAsympConst 3 =
      (Real.pi ^ 2 / 4) * ∏' p : Nat.Primes, (1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3) ∧
    (0.7075209 < mainAsympConst 3 ∧ mainAsympConst 3 < 0.7075210) ∧
    fjkpsProblem35 :=
  ⟨tendsto_sub_powerAvoidMaxDistinct_three_div, tendsto_sub_powerAvoidMaxRepeat_three_div,
    mainAsympConst_three, mainAsympConst_three_bounds, fjkpsProblem35_true⟩

end CubesAndProblem35

section FourthPowersAndProblem34

private lemma rpow_two_div_four_eq_sqrt (n : ℕ) :
    (n : ℝ) ^ ((2 : ℝ) / ((4 : ℕ) : ℝ)) = Real.sqrt n := by
  rw [show (2 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

/-- Fourth-power asymptotic formula for $n - f_{2,4}(n)$ (Corollary 1.4):
`((n : ℝ) - powerAvoidMaxRepeat 2 4 n) ~ mainAsympConst 4 * √n * Real.log n` as `n → ∞`. -/
theorem tendsto_sub_powerAvoidMaxRepeat_four_div :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxRepeat 2 4 n) /
        (mainAsympConst 4 * Real.sqrt n * Real.log n))
      atTop (𝓝 1) := by
  refine (tendsto_sub_powerAvoidMaxRepeat_div (d := 4) (by omega)).congr fun n ↦ ?_
  rw [rpow_two_div_four_eq_sqrt, show (4 - 3 : ℕ) = 1 from rfl, pow_one]

/-- Fourth-power asymptotic formula for $n - F_{2,4}(n)$ (Corollary 1.4):
`((n : ℝ) - powerAvoidMaxDistinct 2 4 n) ~ mainAsympConst 4 * √n * Real.log n` as `n → ∞`. -/
theorem tendsto_sub_powerAvoidMaxDistinct_four_div :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxDistinct 2 4 n) /
        (mainAsympConst 4 * Real.sqrt n * Real.log n))
      atTop (𝓝 1) := by
  refine (tendsto_sub_powerAvoidMaxDistinct_div (d := 4) (by omega)).congr fun n ↦ ?_
  rw [rpow_two_div_four_eq_sqrt, show (4 - 3 : ℕ) = 1 from rfl, pow_one]

/-- Negative solution to Problem 34 of Fleiner–Juhász–Kövér–Pach–Sándor for
`k = 2` and every `d ≥ 4`. -/
theorem not_fjkpsProblem34_two {d : ℕ} (hd : 4 ≤ d) : ¬ fjkpsProblem34 2 d := by
  rintro ⟨_, ⟨c₂, _, hup⟩⟩
  have hC_pos : 0 < mainAsympConst d := mainAsympConst_pos (by omega)
  have hasymp := tendsto_sub_powerAvoidMaxRepeat_div (d := d) (by omega)
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦ c₂ / (mainAsympConst d * (Real.log n) ^ (d - 3))) atTop (𝓝 0) := by
    have hlog_pow : Tendsto (fun n : ℕ ↦ (Real.log n) ^ (d - 3)) atTop atTop :=
      (tendsto_pow_atTop (by omega : d - 3 ≠ 0)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop (hlog_pow.const_mul_atTop hC_pos)
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) - powerAvoidMaxRepeat 2 d n) /
          (mainAsympConst d * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) ≤
        c₂ / (mainAsympConst d * (Real.log n) ^ (d - 3)) := by
    filter_upwards [hup, eventually_ge_atTop 2] with n hn_up hn2
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hn_pow_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / d) :=
      Real.rpow_pos_of_pos (zero_lt_one.trans hn1) _
    have hlog_pow_pos : 0 < (Real.log n) ^ (d - 3) := pow_pos (Real.log_pos hn1) _
    have hden_pos : 0 < mainAsympConst d * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3) :=
      mul_pos (mul_pos hC_pos hn_pow_pos) hlog_pow_pos
    have h_eq : c₂ * (n : ℝ) ^ ((2 : ℝ) / d) /
        (mainAsympConst d * (n : ℝ) ^ ((2 : ℝ) / d) * (Real.log n) ^ (d - 3)) =
        c₂ / (mainAsympConst d * (Real.log n) ^ (d - 3)) := by
      field_simp [hC_pos.ne', hn_pow_pos.ne', hlog_pow_pos.ne']
    exact (div_le_div_of_nonneg_right hn_up hden_pos.le).trans_eq h_eq
  exact absurd (le_of_tendsto_of_tendsto hasymp hrhs_lim hle_ev) (by norm_num)

/-- Corollary 1.4: fourth-power asymptotics for $n - F_{2,4}(n)$ and
$n - f_{2,4}(n)$, exact Euler product for $C_4$, rigorous decimal enclosure
`0.0944883 < C_4 < 0.0944884`, and negative resolution of Problem 34 for `k = 2` and all `d ≥ 4`. -/
theorem corollary_d4 :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxDistinct 2 4 n) /
        (mainAsympConst 4 * Real.sqrt n * Real.log n))
      atTop (𝓝 1) ∧
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - powerAvoidMaxRepeat 2 4 n) /
        (mainAsympConst 4 * Real.sqrt n * Real.log n))
      atTop (𝓝 1) ∧
    mainAsympConst 4 =
      (Real.pi ^ 2 / 12) *
        ∏' p : Nat.Primes, (1 - 6 / (p : ℝ) ^ 2 + 8 / (p : ℝ) ^ 3 - 3 / (p : ℝ) ^ 4) ∧
    (0.0944883 < mainAsympConst 4 ∧ mainAsympConst 4 < 0.0944884) ∧
    ∀ {d : ℕ}, 4 ≤ d → ¬ fjkpsProblem34 2 d :=
  ⟨tendsto_sub_powerAvoidMaxDistinct_four_div, tendsto_sub_powerAvoidMaxRepeat_four_div,
    mainAsympConst_four, mainAsympConst_four_bounds, fun hd ↦ not_fjkpsProblem34_two hd⟩

end FourthPowersAndProblem34

end Papers.arxiv_2608_11921
