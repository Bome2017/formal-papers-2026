module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chu-hee Cho, Jin Bong Lee, Chan Woo Yang,
   "Sharp $L^2$ Estimates for $(2+1)$-dimensional oscillatory integral operators with
   homogeneous binomial phases", arXiv:2608.08683, https://arxiv.org/abs/2608.08683. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08683.TripleSumRegions

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Region II Triple Sum Estimate and Proof of the Full Dyadic Triple Sum Bound

This module completes the discrete dyadic summation analysis from Section 5 of
Cho--Lee--Yang (`arXiv:2608.08683`) by estimating the Region II partial sum $S_B(\lambda)$
($B_{\ell,m,n} \le A_{\ell,m,n}, C_{\ell,m,n}$) across both parameter regimes $k \le 2 k_P$ and
$k > 2 k_P$, combining Regions I, II, and III to establish the sharp bound for $S(\lambda)$, and
deducing the corresponding bound on the shifted dyadic domain $\mathbb{Z}_{\le 1}^3$.

## Main declarations

* `Papers.arxiv_2608_08683.sumRegionB_bound`: upper bound for the Region II partial sum
  $S_B(\lambda)$.
* `Papers.arxiv_2608_08683.summable_dyadicMin`,
  `Papers.arxiv_2608_08683.tripleSum_le_sumRegions`: summability of $\min\{A, B, C\}$ on
  $\mathbb{Z}_{\le 0}^3$ and comparison $S(\lambda) \le S_A(\lambda) + S_B(\lambda) + S_C(\lambda)$.
* `Papers.arxiv_2608_08683.tripleSum_bound`: sharp dyadic triple sum bound
  $S(\lambda) \lesssim \lambda^{-\rho_*} (\log \lambda)^\gamma$ for $\lambda \ge 2$.
* `Papers.arxiv_2608_08683.summable_dyadicMin_le_one`,
  `Papers.arxiv_2608_08683.tripleSum_le_one_bound`: summability and sharp upper bound for the
  dyadic triple sum over $\mathbb{Z}_{\le 1}^3$.

## Source correspondence

* `L2-estimate.tex`:
  * Section 5.2.1, `\label{eq:SB}`, `\label{eq:SB_kle2kP}` (lines 1338--1385):
    `sumRegionB_le_two_mul`.
  * Section 5.2.2, `\label{eq:BA-sum-kgt}`, `\label{eq:b1}`, `\label{eq:b2}`,
    `\label{eq:SB_kgt2kP}`, `\label{eq:SB_final_rig}` (lines 1387--1644):
    `ba_sum_gt_two_mul`, `sumRegionB_gt_two_mul`, `sumRegionB_bound`.
  * Proposition `\label{prop:triplesum}`, `\label{eq:triplesum_bound}` (lines 800--808,
    1776--1812): `tripleSum_le_sumRegions`, `tripleSum_bound`, `tripleSum_le_one_bound`.
-/

public section

noncomputable section

open Set Finset

namespace Papers.arxiv_2608_08683

/-! ### Shared $(\ell, n)$ Subsum under $B_{\ell,m,n} \le A_{\ell,m,n}$ -/

private def baSet (k kP : ℕ) (L : ℝ) : Set ({ℓ : ℤ // ℓ ≤ 0} × {n : ℤ // n ≤ 0}) :=
  {q | -L ≤ ((k : ℝ) - kP) * q.1.1 + (kP : ℝ) * q.2.1}

private def baTerm (k kP : ℕ) (L : ℝ) (ℓ n : ℤ) : ℝ :=
  (2 : ℝ) ^ (-L / 2) * (2 : ℝ) ^ (-((k : ℝ) - kP - 1) / 2 * (ℓ : ℝ)) *
    (2 : ℝ) ^ (-((kP : ℝ) - 1) / 2 * (n : ℝ))

private lemma baTerm_pos (k kP : ℕ) (L : ℝ) (ℓ n : ℤ) : 0 < baTerm k kP L ℓ n := by
  rw [baTerm]; positivity

private lemma dyadicB_eq_m_mul_baTerm (k kP : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    dyadicB k kP lam ℓ m n =
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) * baTerm k kP (Real.logb 2 lam) ℓ n := by
  rw [dyadicB_eq_rpow k kP hlam, baTerm, ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1; ring

private lemma summable_baSet_baTerm (k kP : ℕ) (L : ℝ) :
    Summable ((baSet k kP L).indicator
      (fun q : {ℓ : ℤ // ℓ ≤ 0} × {n : ℤ // n ≤ 0} ↦ baTerm k kP L q.1.1 q.2.1)) := by
  have h1 : Summable (fun j : {j : ℤ // j ≤ 0} ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) * (j.1 : ℝ))) :=
    (tsum_two_zpow_Iic_pos (by norm_num : (0 : ℝ) < 1 / 2) 0).1
  have hdom := Summable.mul_of_nonneg h1 h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine hdom.of_nonneg_of_le
    (fun q ↦ Set.indicator_nonneg (fun r _ ↦ (baTerm_pos k kP L r.1.1 r.2.1).le) q) fun q ↦ ?_
  by_cases hq : q ∈ baSet k kP L
  · rw [Set.indicator_of_mem hq, baTerm, ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hmem : -L ≤ ((k : ℝ) - kP) * q.1.1 + (kP : ℝ) * q.2.1 := hq
    linarith
  · rw [Set.indicator_of_notMem hq]; positivity

private lemma ba_inner_n_ge_two {k kP : ℕ} (hkP2 : 2 ≤ kP) (hkPk : kP < k) (L : ℝ)
    (ℓ : {ℓ : ℤ // ℓ ≤ 0}) :
    (∑' n : {n : ℤ // n ≤ 0},
      (baSet k kP L).indicator (fun q ↦ baTerm k kP L q.1.1 q.2.1) (ℓ, n)) ≤
    (geomConst (-((kP : ℝ) - 1) / 2) * (2 : ℝ) ^ (-L / (2 * (kP : ℝ)))) *
      ({ℓ : {ℓ : ℤ // ℓ ≤ 0} | -L / ((k : ℝ) - kP) ≤ (ℓ.1 : ℝ)}).indicator
        (fun ℓ ↦ (2 : ℝ) ^ (((2 * (kP : ℝ) - k) / (2 * (kP : ℝ))) * (ℓ.1 : ℝ))) ℓ := by
  have hkP_r : (2 : ℝ) ≤ kP := by exact_mod_cast hkP2
  have hkP0 : (0 : ℝ) < kP := by linarith
  have hkP_sub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hkPk)
  set α_n : ℝ := -((kP : ℝ) - 1) / 2
  have hα_n : α_n < 0 := by dsimp [α_n]; linarith
  let Sℓ : Set {ℓ : ℤ // ℓ ≤ 0} := {ℓ | -L / ((k : ℝ) - kP) ≤ (ℓ.1 : ℝ)}
  by_cases hℓ : ℓ ∈ Sℓ
  · rw [Set.indicator_of_mem hℓ]
    let Sn : Set {n : ℤ // n ≤ 0} :=
      {n | -(L + ((k : ℝ) - kP) * ℓ.1) / (kP : ℝ) ≤ (n.1 : ℝ)}
    have hrew : (fun n : {n : ℤ // n ≤ 0} ↦
        (baSet k kP L).indicator (fun q ↦ baTerm k kP L q.1.1 q.2.1) (ℓ, n)) =
        fun n : {n : ℤ // n ≤ 0} ↦
          ((2 : ℝ) ^ (-L / 2) * (2 : ℝ) ^ (-((k : ℝ) - kP - 1) / 2 * (ℓ.1 : ℝ))) *
            Sn.indicator (fun n ↦ (2 : ℝ) ^ (α_n * (n.1 : ℝ))) n := by
      ext n
      by_cases hn : n ∈ Sn
      · have hmem : (ℓ, n) ∈ baSet k kP L := by
          have := (div_le_iff₀ hkP0).mp hn
          change -L ≤ ((k : ℝ) - kP) * ℓ.1 + (kP : ℝ) * n.1
          linarith
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hn, baTerm]
      · have hnmem : (ℓ, n) ∉ baSet k kP L := fun hmem ↦ hn <| by
          have : -L ≤ ((k : ℝ) - kP) * ℓ.1 + (kP : ℝ) * n.1 := hmem
          exact (div_le_iff₀ hkP0).mpr (by linarith)
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hn, mul_zero]
    rw [hrew, tsum_mul_left]
    have hn_geom := tsum_nonpos_indicator_le_rpow_neg Sn hα_n
      (-(L + ((k : ℝ) - kP) * ℓ.1) / (kP : ℝ)) 0 (fun n hn ↦ ⟨hn, by exact_mod_cast n.2⟩)
    calc
      _ ≤ ((2 : ℝ) ^ (-L / 2) * (2 : ℝ) ^ (-((k : ℝ) - kP - 1) / 2 * (ℓ.1 : ℝ))) *
          (geomConst α_n * (2 : ℝ) ^ (α_n * (-(L + ((k : ℝ) - kP) * ℓ.1) / (kP : ℝ)))) := by
        rw [geomConst_of_neg hα_n]; exact mul_le_mul_of_nonneg_left hn_geom (by positivity)
      _ = geomConst α_n *
          ((2 : ℝ) ^ (-L / 2) * (2 : ℝ) ^ (-((k : ℝ) - kP - 1) / 2 * (ℓ.1 : ℝ)) *
            (2 : ℝ) ^ (α_n * (-(L + ((k : ℝ) - kP) * ℓ.1) / (kP : ℝ)))) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        have hexp : -L / 2 + -((k : ℝ) - kP - 1) / 2 * (ℓ.1 : ℝ) +
            α_n * (-(L + ((k : ℝ) - kP) * ℓ.1) / (kP : ℝ)) =
            -L / (2 * (kP : ℝ)) + ((2 * (kP : ℝ) - k) / (2 * (kP : ℝ))) * (ℓ.1 : ℝ) := by
          dsimp [α_n]; field_simp; ring
        rw [hexp, Real.rpow_add (by norm_num)]; ring
  · rw [Set.indicator_of_notMem hℓ, mul_zero]
    have hzero : ∀ n : {n : ℤ // n ≤ 0},
        (baSet k kP L).indicator (fun q ↦ baTerm k kP L q.1.1 q.2.1) (ℓ, n) = 0 := fun n ↦ by
      refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
      have hlt := (lt_div_iff₀ hkP_sub).mp
        (by linarith [show ¬ -L / ((k : ℝ) - kP) ≤ ℓ.1 from hℓ] :
          (ℓ.1 : ℝ) < (-L) / ((k : ℝ) - kP))
      have hn_le : (kP : ℝ) * n.1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hkP0.le (by exact_mod_cast n.2)
      have hba : -L ≤ ((k : ℝ) - kP) * ℓ.1 + (kP : ℝ) * n.1 := hmem
      linarith
    simp only [hzero, tsum_zero, le_rfl]

/-! ### Region II Subcase $k \le 2 k_P$ -/

private lemma sumRegionB_le_two_mul {k kP kQ : ℕ} (_hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) (hle : k ≤ 2 * kP) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
      sumRegionB k kP kQ lam ≤
        if k = 2 * kP then C * lam ^ (-rho3 kP) * Real.log lam
        else C * max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
          (max (lam ^ (-rho2 k kP kQ)) (lam ^ (-rho3 kP))) := by
  have hkP2 : 2 ≤ kP := by omega
  have hkPk : kP < k := hPQ.trans hQk
  have hkP0 : (0 : ℝ) < kP := by exact_mod_cast hkP
  have hkP_sub1 : (1 : ℝ) ≤ (k : ℝ) - kP := by
    have : kP + 1 ≤ k := Nat.succ_le_of_lt hkPk
    have hcast : (kP : ℝ) + 1 ≤ k := by exact_mod_cast this
    linarith
  set α_n : ℝ := -((kP : ℝ) - 1) / 2
  set α_ℓ : ℝ := (2 * (kP : ℝ) - k) / (2 * (kP : ℝ))
  have hc0_pos : 0 < geomConst (1 / 2) := geomConst_pos _
  have hcn_pos : 0 < geomConst α_n := geomConst_pos _
  have hcℓ_pos : 0 < geomConst α_ℓ := geomConst_pos _
  refine ⟨geomConst (1 / 2) * geomConst α_n * geomConst α_ℓ, by positivity, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 < lam := by linarith
  set L : ℝ := Real.logb 2 lam
  have hL1 : 1 ≤ L := one_le_logb_two hlam
  rw [sumRegionB_def, tsum_triple_bac (summable_regionB k kP kQ hlam0)]
  let Sℓ : Set {ℓ : ℤ // ℓ ≤ 0} := {ℓ | -L / ((k : ℝ) - kP) ≤ (ℓ.1 : ℝ)}
  have hba_sum := summable_baSet_baTerm k kP L
  have hSℓ_sum := (tsum_nonpos_indicator_le_sum_Icc Sℓ (fun j ↦ (2 : ℝ) ^ (α_ℓ * (j : ℝ)))
    (fun _ ↦ by positivity) (Int.ceil (-L / ((k : ℝ) - kP))) 0
    (fun ℓ hℓ ↦ ⟨Int.ceil_le.mpr hℓ, ℓ.2⟩)).1
  have hm_fiber : ∀ m : {m : ℤ // m ≤ 0},
      (∑' ℓ : {ℓ : ℤ // ℓ ≤ 0}, ∑' n : {n : ℤ // n ≤ 0},
        (regionBSet k kP kQ lam).indicator
          (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
      ((geomConst α_n * lam ^ (-rho3 kP)) *
        ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0}, Sℓ.indicator (fun ℓ ↦ (2 : ℝ) ^ (α_ℓ * (ℓ.1 : ℝ))) ℓ) *
        (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) := fun m ↦ by
    have h_n : ∀ ℓ : {ℓ : ℤ // ℓ ≤ 0},
        (∑' n : {n : ℤ // n ≤ 0},
          (regionBSet k kP kQ lam).indicator
            (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
        ((2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) * geomConst α_n * (2 : ℝ) ^ (-L / (2 * (kP : ℝ)))) *
          Sℓ.indicator (fun ℓ ↦ (2 : ℝ) ^ (α_ℓ * (ℓ.1 : ℝ))) ℓ := fun ℓ ↦ by
      have hdom_n : ∀ n : {n : ℤ // n ≤ 0},
          (regionBSet k kP kQ lam).indicator
            (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n) ≤
          (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) *
            (baSet k kP L).indicator (fun q ↦ baTerm k kP L q.1.1 q.2.1) (ℓ, n) := fun n ↦ by
        by_cases hp : (ℓ, m, n) ∈ regionBSet k kP kQ lam
        · have hba : (ℓ, n) ∈ baSet k kP L :=
            (dyadicB_le_dyadicA_iff k kP hlam0 ℓ.1 m.1 n.1).mp
              ((mem_regionBSet_iff k kP kQ lam (ℓ, m, n)).mp hp).1
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hba,
            dyadicB_eq_m_mul_baTerm k kP hlam0]
        · rw [Set.indicator_of_notMem hp]
          exact mul_nonneg (by positivity)
            (Set.indicator_nonneg (fun r _ ↦ (baTerm_pos k kP L r.1.1 r.2.1).le) (ℓ, n))
      calc
        _ ≤ ∑' n : {n : ℤ // n ≤ 0}, (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) *
              (baSet k kP L).indicator (fun q ↦ baTerm k kP L q.1.1 q.2.1) (ℓ, n) :=
          tsum_le_of_nonneg_of_le
            (fun _ ↦ Set.indicator_nonneg
              (fun q _ ↦ (dyadicB_pos k kP hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
            hdom_n ((hba_sum.prod_factor ℓ).mul_left _)
        _ = (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) *
              ∑' n : {n : ℤ // n ≤ 0},
                (baSet k kP L).indicator (fun q ↦ baTerm k kP L q.1.1 q.2.1) (ℓ, n) :=
          tsum_mul_left
        _ ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) *
              ((geomConst α_n * (2 : ℝ) ^ (-L / (2 * (kP : ℝ)))) *
                Sℓ.indicator (fun ℓ ↦ (2 : ℝ) ^ (α_ℓ * (ℓ.1 : ℝ))) ℓ) :=
          mul_le_mul_of_nonneg_left (ba_inner_n_ge_two hkP2 hkPk L ℓ) (by positivity)
        _ = _ := by ring
    have hpref : (2 : ℝ) ^ (-L / (2 * (kP : ℝ))) = lam ^ (-rho3 kP) := by
      rw [← two_rpow_neg_mul_logb hlam0 (rho3 kP)]; congr 1; rw [rho3_def]; dsimp [L]; ring
    calc
      _ ≤ ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
            ((2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) * geomConst α_n *
              (2 : ℝ) ^ (-L / (2 * (kP : ℝ)))) *
              Sℓ.indicator (fun ℓ ↦ (2 : ℝ) ^ (α_ℓ * (ℓ.1 : ℝ))) ℓ :=
        tsum_le_of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ Set.indicator_nonneg
            (fun q _ ↦ (dyadicB_pos k kP hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
          h_n (hSℓ_sum.mul_left _)
      _ = _ := by rw [tsum_mul_left, hpref]; ring
  obtain ⟨hm_sum, hm_le⟩ := tsum_two_zpow_Iic_pos (by norm_num : (0 : ℝ) < 1 / 2) 0
  rw [Int.cast_zero, mul_zero, Real.rpow_zero, mul_one,
    ← geomConst_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hm_le
  set Iℓ : ℝ := ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0}, Sℓ.indicator (fun ℓ ↦ (2 : ℝ) ^ (α_ℓ * (ℓ.1 : ℝ))) ℓ
  have hIℓ_nn : 0 ≤ Iℓ := tsum_nonneg fun ℓ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) ℓ
  have htot : (∑' m : {m : ℤ // m ≤ 0}, ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0}, ∑' n : {n : ℤ // n ≤ 0},
      (regionBSet k kP kQ lam).indicator
        (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
      geomConst (1 / 2) * geomConst α_n * lam ^ (-rho3 kP) * Iℓ := by
    calc
      _ ≤ ∑' m : {m : ℤ // m ≤ 0},
            ((geomConst α_n * lam ^ (-rho3 kP)) * Iℓ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) :=
        tsum_le_of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ Set.indicator_nonneg
            (fun q _ ↦ (dyadicB_pos k kP hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
          hm_fiber (hm_sum.mul_left _)
      _ = ((geomConst α_n * lam ^ (-rho3 kP)) * Iℓ) *
            ∑' m : {m : ℤ // m ≤ 0}, (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) := tsum_mul_left
      _ ≤ ((geomConst α_n * lam ^ (-rho3 kP)) * Iℓ) * geomConst (1 / 2) :=
        mul_le_mul_of_nonneg_left hm_le (by positivity)
      _ = _ := by ring
  by_cases h2k : k = 2 * kP
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2k)]
    have hα0 : α_ℓ = 0 := by
      dsimp [α_ℓ]; have hk_r : (k : ℝ) = 2 * kP := by exact_mod_cast h2k
      rw [hk_r]; ring
    have hIℓ_le : Iℓ ≤ geomConst α_ℓ * Real.log lam := by
      dsimp [Iℓ]; simp_rw [hα0, zero_mul, Real.rpow_zero]
      have hlen := tsum_nonpos_indicator_one_le Sℓ (-L / ((k : ℝ) - kP)) 0
        (fun ℓ hℓ ↦ ⟨hℓ, by exact_mod_cast ℓ.2⟩)
      have hdiv : L / ((k : ℝ) - kP) ≤ L := div_le_self (by linarith) hkP_sub1
      have hsub_eq : 0 - (-L / ((k : ℝ) - kP)) + 1 = L / ((k : ℝ) - kP) + 1 := by ring
      have hmax : max 0 (0 - (-L / ((k : ℝ) - kP)) + 1) ≤ 2 * L := by
        rw [hsub_eq]; exact max_le (by linarith) (by linarith)
      rw [geomConst_zero]
      calc
        _ ≤ 2 * L := hlen.trans hmax
        _ ≤ 2 * ((1 / Real.log 2) * Real.log lam) :=
          mul_le_mul_of_nonneg_left (logb_two_le_inv_log_two_mul_log lam) (by norm_num)
        _ = 2 / Real.log 2 * Real.log lam := by ring
    calc
      _ ≤ geomConst (1 / 2) * geomConst α_n * lam ^ (-rho3 kP) * (geomConst α_ℓ * Real.log lam) :=
        htot.trans (mul_le_mul_of_nonneg_left hIℓ_le (by positivity))
      _ = _ := by ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h2k)]
    have hlt : k < 2 * kP := Nat.lt_of_le_of_ne hle h2k
    have hα_pos : 0 < α_ℓ := by
      dsimp [α_ℓ]; have : (k : ℝ) < 2 * kP := by exact_mod_cast hlt
      exact div_pos (by linarith) (by positivity)
    have hIℓ_le : Iℓ ≤ geomConst α_ℓ := by
      have hsum := tsum_nonpos_indicator_le_rpow_pos Sℓ hα_pos (-L / ((k : ℝ) - kP)) 0
        (fun ℓ hℓ ↦ ⟨hℓ, by exact_mod_cast ℓ.2⟩)
      rw [mul_zero, Real.rpow_zero, mul_one, ← geomConst_of_pos hα_pos] at hsum
      exact hsum
    calc
      _ ≤ geomConst (1 / 2) * geomConst α_n * lam ^ (-rho3 kP) * geomConst α_ℓ :=
        htot.trans (mul_le_mul_of_nonneg_left hIℓ_le (by positivity))
      _ = (geomConst (1 / 2) * geomConst α_n * geomConst α_ℓ) * lam ^ (-rho3 kP) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

/-! ### Region II Subcase $k > 2 k_P$ -/

private lemma ba_sum_gt_two_mul {k kP kQ : ℕ} (hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) (hgt : 2 * kP < k) :
    ∃ C_BA : ℝ, 0 < C_BA ∧ ∀ L : ℝ, 1 ≤ L →
      (∑' ℓ : {ℓ : ℤ // ℓ ≤ 0}, ∑' n : {n : ℤ // n ≤ 0},
        (baSet k kP L).indicator (fun q ↦ baTerm k kP L q.1.1 q.2.1) (ℓ, n)) ≤
      C_BA * (2 : ℝ) ^ (-L / (2 * ((k : ℝ) - kP))) := by
  have hkPk : kP < k := hPQ.trans hQk
  have hkP_sub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hkPk)
  by_cases hkP2 : 2 ≤ kP
  · have hkP0 : (0 : ℝ) < kP := by exact_mod_cast hkP
    set α_n : ℝ := -((kP : ℝ) - 1) / 2
    set α_ℓ : ℝ := (2 * (kP : ℝ) - k) / (2 * (kP : ℝ))
    have hα_ℓ : α_ℓ < 0 := by
      dsimp [α_ℓ]; have : (2 * kP : ℝ) < k := by exact_mod_cast hgt
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hcn_pos : 0 < geomConst α_n := geomConst_pos _
    have hcℓ_pos : 0 < geomConst α_ℓ := geomConst_pos _
    refine ⟨geomConst α_n * geomConst α_ℓ, by positivity, fun L _hL ↦ ?_⟩
    let Sℓ : Set {ℓ : ℤ // ℓ ≤ 0} := {ℓ | -L / ((k : ℝ) - kP) ≤ (ℓ.1 : ℝ)}
    have hSℓ_sum := (tsum_nonpos_indicator_le_sum_Icc Sℓ (fun j ↦ (2 : ℝ) ^ (α_ℓ * (j : ℝ)))
      (fun _ ↦ by positivity) (Int.ceil (-L / ((k : ℝ) - kP))) 0
      (fun ℓ hℓ ↦ ⟨Int.ceil_le.mpr hℓ, ℓ.2⟩)).1
    have h1 := tsum_le_of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦
        Set.indicator_nonneg (fun r _ ↦ (baTerm_pos k kP L r.1.1 r.2.1).le) _)
      (ba_inner_n_ge_two hkP2 hkPk L) (hSℓ_sum.mul_left _)
    rw [tsum_mul_left] at h1
    have hℓ_geom := tsum_nonpos_indicator_le_rpow_neg Sℓ hα_ℓ (-L / ((k : ℝ) - kP)) 0
      (fun ℓ hℓ ↦ ⟨hℓ, by exact_mod_cast ℓ.2⟩)
    rw [← geomConst_of_neg hα_ℓ] at hℓ_geom
    calc
      _ ≤ (geomConst α_n * (2 : ℝ) ^ (-L / (2 * (kP : ℝ)))) *
            (geomConst α_ℓ * (2 : ℝ) ^ (α_ℓ * (-L / ((k : ℝ) - kP)))) :=
        h1.trans (mul_le_mul_of_nonneg_left hℓ_geom (by positivity))
      _ = (geomConst α_n * geomConst α_ℓ) *
            ((2 : ℝ) ^ (-L / (2 * (kP : ℝ))) * (2 : ℝ) ^ (α_ℓ * (-L / ((k : ℝ) - kP)))) := by
        ring
      _ = _ := by
        congr 1; rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [α_ℓ]; field_simp; ring
  · have hkP1 : kP = 1 := by omega
    subst hkP1
    have hk_r : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hq1 : (2 : ℝ) ^ (-(((k : ℝ) - 2) / 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hsub : 0 < 1 - (2 : ℝ) ^ (-(((k : ℝ) - 2) / 2)) := sub_pos.mpr hq1
    refine ⟨(k : ℝ) / (1 - (2 : ℝ) ^ (-(((k : ℝ) - 2) / 2))) ^ 2, by positivity, fun L hL ↦ ?_⟩
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    let Sℓ : Set {ℓ : ℤ // ℓ ≤ 0} := {ℓ | -L / ((k : ℝ) - 1) ≤ (ℓ.1 : ℝ)}
    let g (L : ℝ) (j : ℤ) : ℝ :=
      max 0 (1 + L + ((k : ℝ) - 1) * (j : ℝ)) * (2 : ℝ) ^ (-(((k : ℝ) - 2) / 2) * (j : ℝ))
    have hg_nn : ∀ j : ℤ, 0 ≤ g L j := fun _ ↦ by dsimp [g]; positivity
    have h_inner : ∀ ℓ : {ℓ : ℤ // ℓ ≤ 0},
        (∑' n : {n : ℤ // n ≤ 0},
          (baSet k 1 L).indicator (fun q ↦ baTerm k 1 L q.1.1 q.2.1) (ℓ, n)) ≤
        (2 : ℝ) ^ (-L / 2) * Sℓ.indicator (fun ℓ ↦ g L ℓ.1) ℓ := fun ℓ ↦ by
      by_cases hℓ : ℓ ∈ Sℓ
      · rw [Set.indicator_of_mem hℓ]
        let Sn : Set {n : ℤ // n ≤ 0} := {n | -(L + ((k : ℝ) - 1) * ℓ.1) ≤ (n.1 : ℝ)}
        have hrew : (fun n : {n : ℤ // n ≤ 0} ↦
            (baSet k 1 L).indicator (fun q ↦ baTerm k 1 L q.1.1 q.2.1) (ℓ, n)) =
            fun n : {n : ℤ // n ≤ 0} ↦
              ((2 : ℝ) ^ (-L / 2) * (2 : ℝ) ^ (-(((k : ℝ) - 2) / 2) * (ℓ.1 : ℝ))) *
                Sn.indicator (fun _ ↦ (1 : ℝ)) n := by
          ext n
          by_cases hn : n ∈ Sn
          · have hmem : (ℓ, n) ∈ baSet k 1 L := by
              change -L ≤ ((k : ℝ) - (1 : ℕ)) * ℓ.1 + ((1 : ℕ) : ℝ) * n.1
              push_cast; linarith [show -(L + ((k : ℝ) - 1) * ℓ.1) ≤ n.1 from hn]
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hn, baTerm]
            push_cast
            have hex1 : -((k : ℝ) - 1 - 1) / 2 * (ℓ.1 : ℝ) = -(((k : ℝ) - 2) / 2) * ℓ.1 := by ring
            have hex2 : -((1 : ℝ) - 1) / 2 * (n.1 : ℝ) = 0 := by ring
            rw [hex1, hex2, Real.rpow_zero, mul_one]
          · have hnmem : (ℓ, n) ∉ baSet k 1 L := fun hmem ↦ hn <| by
              have : -L ≤ ((k : ℝ) - (1 : ℕ)) * ℓ.1 + ((1 : ℕ) : ℝ) * n.1 := hmem
              push_cast at this
              change -(L + ((k : ℝ) - 1) * ℓ.1) ≤ n.1
              linarith
            rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hn, mul_zero]
        rw [hrew, tsum_mul_left]
        have hlen := tsum_nonpos_indicator_one_le Sn (-(L + ((k : ℝ) - 1) * ℓ.1)) 0
          (fun n hn ↦ ⟨hn, by exact_mod_cast n.2⟩)
        have hsub_eq : 0 - -(L + ((k : ℝ) - 1) * ℓ.1) + 1 = 1 + L + ((k : ℝ) - 1) * ℓ.1 := by ring
        rw [hsub_eq] at hlen
        calc
          _ ≤ ((2 : ℝ) ^ (-L / 2) * (2 : ℝ) ^ (-(((k : ℝ) - 2) / 2) * (ℓ.1 : ℝ))) *
                max 0 (1 + L + ((k : ℝ) - 1) * (ℓ.1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = (2 : ℝ) ^ (-L / 2) * g L ℓ.1 := by dsimp [g]; ring
      · rw [Set.indicator_of_notMem hℓ, mul_zero]
        have hzero : ∀ n : {n : ℤ // n ≤ 0},
            (baSet k 1 L).indicator (fun q ↦ baTerm k 1 L q.1.1 q.2.1) (ℓ, n) = 0 := fun n ↦ by
          refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
          have hlt := (lt_div_iff₀ hk1_pos).mp
            (by linarith [show ¬ -L / ((k : ℝ) - 1) ≤ ℓ.1 from hℓ] :
              (ℓ.1 : ℝ) < (-L) / ((k : ℝ) - 1))
          have hn0 : (n.1 : ℝ) ≤ 0 := by exact_mod_cast n.2
          have hba : -L ≤ ((k : ℝ) - (1 : ℕ)) * ℓ.1 + ((1 : ℕ) : ℝ) * n.1 := hmem
          push_cast at hba; linarith
        simp only [hzero, tsum_zero, le_rfl]
    set M : ℤ := Int.floor (L / ((k : ℝ) - 1))
    have hsupp : ∀ ℓ ∈ Sℓ, -M ≤ ℓ.1 ∧ ℓ.1 ≤ 0 := fun ℓ hℓ ↦ by
      refine ⟨?_, ℓ.2⟩
      have hℓ' : -(L / ((k : ℝ) - 1)) ≤ (ℓ.1 : ℝ) := by
        have hmem : -L / ((k : ℝ) - 1) ≤ (ℓ.1 : ℝ) := hℓ
        rwa [neg_div] at hmem
      have hle : ((-ℓ.1 : ℤ) : ℝ) ≤ L / ((k : ℝ) - 1) := by push_cast; linarith
      have hfl := Int.le_floor.mpr hle
      omega
    obtain ⟨hSℓ_sum, hSℓ_le⟩ := tsum_nonpos_indicator_le_sum_Icc Sℓ (g L) hg_nn (-M) 0 hsupp
    have h1 := tsum_le_of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦
        Set.indicator_nonneg (fun r _ ↦ (baTerm_pos k 1 L r.1.1 r.2.1).le) _)
      h_inner (hSℓ_sum.mul_left _)
    rw [tsum_mul_left] at h1
    have hbij : ∑ j ∈ Finset.Icc (-M) 0, g L j =
        ∑ i ∈ Finset.Icc (0 : ℤ) M,
          (1 + L - ((k : ℝ) - 1) * (i : ℝ)) * (2 : ℝ) ^ (((k : ℝ) - 2) / 2 * (i : ℝ)) := by
      symm
      refine Finset.sum_bij (fun i _ ↦ -i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro _ _ _ _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨-j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_Icc] at hi
        have hi_le : (i : ℝ) ≤ L / ((k : ℝ) - 1) :=
          (show (i : ℝ) ≤ M by exact_mod_cast hi.2).trans (Int.floor_le _)
        have hmul_le : ((k : ℝ) - 1) * (i : ℝ) ≤ L := by
          have := (le_div_iff₀ hk1_pos).mp hi_le; linarith
        dsimp [g]; push_cast
        have hnn : 0 ≤ 1 + L + ((k : ℝ) - 1) * -(i : ℝ) := by linarith
        rw [max_eq_right hnn]
        congr 1
        · ring
        · congr 1; ring
    have hlin_sum := sum_linear_two_zpow_Icc hk hL
    calc
      _ ≤ (2 : ℝ) ^ (-L / 2) *
            (((k : ℝ) / (1 - (2 : ℝ) ^ (-(((k : ℝ) - 2) / 2))) ^ 2) *
              (2 : ℝ) ^ (((k : ℝ) - 2) / (2 * ((k : ℝ) - 1)) * L)) := by
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← hbij] at hlin_sum
        exact hSℓ_le.trans hlin_sum
      _ = ((k : ℝ) / (1 - (2 : ℝ) ^ (-(((k : ℝ) - 2) / 2))) ^ 2) *
            ((2 : ℝ) ^ (-L / 2) * (2 : ℝ) ^ (((k : ℝ) - 2) / (2 * ((k : ℝ) - 1)) * L)) := by ring
      _ = _ := by
        congr 1; rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; field_simp; ring

private lemma regionB_gt_two_mul_m_high {k kP kQ : ℕ} (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) (hgt : 2 * kP < k) {lam : ℝ} (hlam : 2 ≤ lam) :
    (∑' m : {m : ℤ // m ≤ 0},
      ({m : {m : ℤ // m ≤ 0} | -Real.logb 2 lam / ((k : ℝ) - kQ) ≤ (m.1 : ℝ)}).indicator
        (fun m ↦ ∑' n : {n : ℤ // n ≤ 0}, ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
          (regionBSet k kP kQ lam).indicator
            (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) m) ≤
    geomConst (-((k : ℝ) - kP - 1) / 2) *
      (geomConst (((k : ℝ) - 2 * kP) / (2 * ((k : ℝ) - kP))) +
        geomConst (-betaExp k kP kQ)) *
      geomConst (thetaExp k kP kQ) *
      max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
        (lam ^ (-rho2 k kP kQ)) := by
  have hlam0 : 0 < lam := by linarith
  set L : ℝ := Real.logb 2 lam
  have hkPk2 : kP + 2 ≤ k := by omega
  have hkPk_r : (kP : ℝ) + 2 ≤ k := by exact_mod_cast hkPk2
  have hkP_sub : (0 : ℝ) < (k : ℝ) - kP := by linarith
  have hkQ_sub : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hkP0 : (0 : ℝ) < kP := by exact_mod_cast hkP
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  set α_Bℓ : ℝ := -((k : ℝ) - kP - 1) / 2
  have hα_Bℓ : α_Bℓ < 0 := by dsimp [α_Bℓ]; linarith
  set α_n1 : ℝ := ((k : ℝ) - 2 * kP) / (2 * ((k : ℝ) - kP))
  have hα_n1 : 0 < α_n1 := by
    dsimp [α_n1]; have : (2 * kP : ℝ) < k := by exact_mod_cast hgt
    exact div_pos (by linarith) (by positivity)
  have hβ_pos : 0 < betaExp k kP kQ := betaExp_pos hkP hPQ hQk
  set a_m : ℝ := (1 / 2 : ℝ) - ((k : ℝ) - kP - 1) / (2 * ((k : ℝ) - kP)) * ((k : ℝ) - kQ)
  let Sm2 : Set {m : ℤ // m ≤ 0} := {m | -L / ((k : ℝ) - kQ) ≤ (m.1 : ℝ)}
  let n0 (m : ℤ) : ℝ := -(L + ((k : ℝ) - kQ) * (m : ℝ)) / (kQ : ℝ)
  have hm_bound : ∀ m : {m : ℤ // m ≤ 0},
      Sm2.indicator (fun m ↦ ∑' n : {n : ℤ // n ≤ 0}, ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
        (regionBSet k kP kQ lam).indicator
          (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) m ≤
      (geomConst α_Bℓ * (geomConst α_n1 + geomConst (-betaExp k kP kQ)) *
        lam ^ (-rho2 k kP kQ)) *
        Sm2.indicator (fun m ↦ (2 : ℝ) ^ (thetaExp k kP kQ * (m.1 : ℝ))) m := fun m ↦ by
    by_cases hm : m ∈ Sm2
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      let Sn1 : Set {n : ℤ // n ≤ 0} := {n | -L / (kP : ℝ) ≤ (n.1 : ℝ) ∧ (n.1 : ℝ) ≤ n0 m.1}
      let Sn2 : Set {n : ℤ // n ≤ 0} := {n | n0 m.1 ≤ (n.1 : ℝ)}
      let c1 : ℝ := geomConst α_Bℓ * (2 : ℝ) ^ (-L / (2 * ((k : ℝ) - kP))) *
        (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ))
      let c2 : ℝ := geomConst α_Bℓ * (2 : ℝ) ^ (-L / 2) * (2 : ℝ) ^ (a_m * (m.1 : ℝ))
      have hc1_nn : 0 ≤ c1 := by dsimp [c1]; have := geomConst_pos α_Bℓ; positivity
      have hc2_nn : 0 ≤ c2 := by dsimp [c2]; have := geomConst_pos α_Bℓ; positivity
      have h_inner_ℓ : ∀ n : {n : ℤ // n ≤ 0},
          (∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
            (regionBSet k kP kQ lam).indicator
              (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
          c1 * Sn1.indicator (fun n ↦ (2 : ℝ) ^ (α_n1 * (n.1 : ℝ))) n +
            c2 * Sn2.indicator (fun n ↦ (2 : ℝ) ^ (-betaExp k kP kQ * (n.1 : ℝ))) n := fun n ↦ by
        have ht1_nn : 0 ≤ c1 * Sn1.indicator (fun n ↦ (2 : ℝ) ^ (α_n1 * (n.1 : ℝ))) n :=
          mul_nonneg hc1_nn (Set.indicator_nonneg (fun _ _ ↦ by positivity) n)
        have ht2_nn : 0 ≤ c2 * Sn2.indicator (fun n ↦ (2 : ℝ) ^ (-betaExp k kP kQ * (n.1 : ℝ))) n :=
          mul_nonneg hc2_nn (Set.indicator_nonneg (fun _ _ ↦ by positivity) n)
        by_cases hn_low : (n.1 : ℝ) < -L / (kP : ℝ)
        · have hzero : ∀ ℓ : {ℓ : ℤ // ℓ ≤ 0},
              (regionBSet k kP kQ lam).indicator
                (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n) = 0 := fun ℓ ↦ by
            refine Set.indicator_of_notMem (fun hp ↦ ?_) _
            have hba := (dyadicB_le_dyadicA_iff k kP hlam0 ℓ.1 m.1 n.1).mp
              ((mem_regionBSet_iff k kP kQ lam (ℓ, m, n)).mp hp).1
            have hlt := (lt_div_iff₀ hkP0).mp (by linarith : (n.1 : ℝ) < (-L) / (kP : ℝ))
            have hℓ_le : ((k : ℝ) - kP) * ℓ.1 ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hkP_sub.le (by exact_mod_cast ℓ.2)
            linarith
          simp only [hzero, tsum_zero]; linarith
        · by_cases hn_mid : (n.1 : ℝ) ≤ n0 m.1
          · have hn1 : n ∈ Sn1 := ⟨le_of_not_gt hn_low, hn_mid⟩
            rw [Set.indicator_of_mem hn1]
            let Sℓ1 : Set {ℓ : ℤ // ℓ ≤ 0} := {ℓ | -(L + (kP : ℝ) * n.1) / ((k : ℝ) - kP) ≤ ℓ.1}
            have hdom1 : ∀ ℓ : {ℓ : ℤ // ℓ ≤ 0},
                (regionBSet k kP kQ lam).indicator
                  (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n) ≤
                ((2 : ℝ) ^ ((-L + m.1 - ((kP : ℝ) - 1) * n.1) / 2)) *
                  Sℓ1.indicator (fun ℓ ↦ (2 : ℝ) ^ (α_Bℓ * (ℓ.1 : ℝ))) ℓ := fun ℓ ↦ by
              by_cases hp : (ℓ, m, n) ∈ regionBSet k kP kQ lam
              · have hba := (dyadicB_le_dyadicA_iff k kP hlam0 ℓ.1 m.1 n.1).mp
                  ((mem_regionBSet_iff k kP kQ lam (ℓ, m, n)).mp hp).1
                have hℓ1 : ℓ ∈ Sℓ1 := (div_le_iff₀ hkP_sub).mpr (by dsimp [L]; linarith)
                rw [Set.indicator_of_mem hp, Set.indicator_of_mem hℓ1, dyadicB_eq_rpow k kP hlam0,
                  ← Real.rpow_add (by norm_num)]
                refine le_of_eq (by congr 1; dsimp [L, α_Bℓ]; ring)
              · rw [Set.indicator_of_notMem hp]
                exact mul_nonneg (by positivity)
                  (Set.indicator_nonneg (fun _ _ ↦ by positivity) ℓ)
            have hSℓ1_sum := (tsum_nonpos_indicator_le_sum_Icc Sℓ1
              (fun j ↦ (2 : ℝ) ^ (α_Bℓ * (j : ℝ))) (fun _ ↦ by positivity)
              (Int.ceil (-(L + (kP : ℝ) * n.1) / ((k : ℝ) - kP))) 0
              (fun ℓ hℓ ↦ ⟨Int.ceil_le.mpr hℓ, ℓ.2⟩)).1
            have h1 := tsum_le_of_nonneg_of_le
              (fun _ ↦ Set.indicator_nonneg
                (fun q _ ↦ (dyadicB_pos k kP hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
              hdom1 (hSℓ1_sum.mul_left _)
            rw [tsum_mul_left] at h1
            have hℓ_geom := tsum_nonpos_indicator_le_rpow_neg Sℓ1 hα_Bℓ
              (-(L + (kP : ℝ) * n.1) / ((k : ℝ) - kP)) 0
              (fun ℓ hℓ ↦ ⟨hℓ, by exact_mod_cast ℓ.2⟩)
            rw [← geomConst_of_neg hα_Bℓ] at hℓ_geom
            have hb1 : (∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
                (regionBSet k kP kQ lam).indicator
                  (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
                c1 * (2 : ℝ) ^ (α_n1 * (n.1 : ℝ)) := by
              calc
                _ ≤ ((2 : ℝ) ^ ((-L + m.1 - ((kP : ℝ) - 1) * n.1) / 2)) *
                      (geomConst α_Bℓ *
                        (2 : ℝ) ^ (α_Bℓ * (-(L + (kP : ℝ) * n.1) / ((k : ℝ) - kP)))) :=
                  h1.trans (mul_le_mul_of_nonneg_left hℓ_geom (by positivity))
                _ = geomConst α_Bℓ *
                      ((2 : ℝ) ^ ((-L + m.1 - ((kP : ℝ) - 1) * n.1) / 2) *
                        (2 : ℝ) ^ (α_Bℓ * (-(L + (kP : ℝ) * n.1) / ((k : ℝ) - kP)))) := by ring
                _ = c1 * (2 : ℝ) ^ (α_n1 * (n.1 : ℝ)) := by
                  dsimp [c1]
                  rw [← Real.rpow_add (by norm_num)]
                  have hexp : (-L + (m.1 : ℝ) - ((kP : ℝ) - 1) * n.1) / 2 +
                      α_Bℓ * (-(L + (kP : ℝ) * n.1) / ((k : ℝ) - kP)) =
                      -L / (2 * ((k : ℝ) - kP)) + (1 / 2 : ℝ) * m.1 + α_n1 * n.1 := by
                    dsimp [α_Bℓ, α_n1]; field_simp; ring
                  rw [hexp, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring
            linarith
          · have hn2 : n ∈ Sn2 := le_of_not_ge hn_mid
            rw [Set.indicator_of_mem hn2]
            let Sℓ2 : Set {ℓ : ℤ // ℓ ≤ 0} :=
              {ℓ | (((k : ℝ) - kQ) * m.1 + ((kQ : ℝ) - kP) * n.1) / ((k : ℝ) - kP) ≤ ℓ.1}
            have hdom2 : ∀ ℓ : {ℓ : ℤ // ℓ ≤ 0},
                (regionBSet k kP kQ lam).indicator
                  (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n) ≤
                ((2 : ℝ) ^ ((-L + m.1 - ((kP : ℝ) - 1) * n.1) / 2)) *
                  Sℓ2.indicator (fun ℓ ↦ (2 : ℝ) ^ (α_Bℓ * (ℓ.1 : ℝ))) ℓ := fun ℓ ↦ by
              by_cases hp : (ℓ, m, n) ∈ regionBSet k kP kQ lam
              · have hbc := (dyadicB_le_dyadicC_iff k kP kQ hlam0 ℓ.1 m.1 n.1).mp
                  ((mem_regionBSet_iff k kP kQ lam (ℓ, m, n)).mp hp).2
                have hℓ2 : ℓ ∈ Sℓ2 := (div_le_iff₀ hkP_sub).mpr (by linarith)
                rw [Set.indicator_of_mem hp, Set.indicator_of_mem hℓ2, dyadicB_eq_rpow k kP hlam0,
                  ← Real.rpow_add (by norm_num)]
                refine le_of_eq (by congr 1; dsimp [L, α_Bℓ]; ring)
              · rw [Set.indicator_of_notMem hp]
                exact mul_nonneg (by positivity)
                  (Set.indicator_nonneg (fun _ _ ↦ by positivity) ℓ)
            have hSℓ2_sum := (tsum_nonpos_indicator_le_sum_Icc Sℓ2
              (fun j ↦ (2 : ℝ) ^ (α_Bℓ * (j : ℝ))) (fun _ ↦ by positivity)
              (Int.ceil ((((k : ℝ) - kQ) * m.1 + ((kQ : ℝ) - kP) * n.1) / ((k : ℝ) - kP))) 0
              (fun ℓ hℓ ↦ ⟨Int.ceil_le.mpr hℓ, ℓ.2⟩)).1
            have h1 := tsum_le_of_nonneg_of_le
              (fun _ ↦ Set.indicator_nonneg
                (fun q _ ↦ (dyadicB_pos k kP hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
              hdom2 (hSℓ2_sum.mul_left _)
            rw [tsum_mul_left] at h1
            have hℓ_geom := tsum_nonpos_indicator_le_rpow_neg Sℓ2 hα_Bℓ
              ((((k : ℝ) - kQ) * m.1 + ((kQ : ℝ) - kP) * n.1) / ((k : ℝ) - kP)) 0
              (fun ℓ hℓ ↦ ⟨hℓ, by exact_mod_cast ℓ.2⟩)
            rw [← geomConst_of_neg hα_Bℓ] at hℓ_geom
            have hb2 : (∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
                (regionBSet k kP kQ lam).indicator
                  (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
                c2 * (2 : ℝ) ^ (-betaExp k kP kQ * (n.1 : ℝ)) := by
              calc
                _ ≤ ((2 : ℝ) ^ ((-L + m.1 - ((kP : ℝ) - 1) * n.1) / 2)) *
                      (geomConst α_Bℓ * (2 : ℝ) ^ (α_Bℓ *
                        ((((k : ℝ) - kQ) * m.1 + ((kQ : ℝ) - kP) * n.1) / ((k : ℝ) - kP)))) :=
                  h1.trans (mul_le_mul_of_nonneg_left hℓ_geom (by positivity))
                _ = geomConst α_Bℓ *
                      ((2 : ℝ) ^ ((-L + m.1 - ((kP : ℝ) - 1) * n.1) / 2) *
                        (2 : ℝ) ^ (α_Bℓ *
                          ((((k : ℝ) - kQ) * m.1 + ((kQ : ℝ) - kP) * n.1) / ((k : ℝ) - kP)))) := by
                  ring
                _ = c2 * (2 : ℝ) ^ (-betaExp k kP kQ * (n.1 : ℝ)) := by
                  dsimp [c2]
                  rw [← Real.rpow_add (by norm_num)]
                  have hexp : (-L + (m.1 : ℝ) - ((kP : ℝ) - 1) * n.1) / 2 +
                      α_Bℓ * ((((k : ℝ) - kQ) * m.1 + ((kQ : ℝ) - kP) * n.1) / ((k : ℝ) - kP)) =
                      -L / 2 + a_m * m.1 + (-betaExp k kP kQ * n.1) := by
                    rw [betaExp_def]; dsimp [α_Bℓ, a_m]; field_simp; ring
                  rw [hexp, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring
            linarith
      have hSn1_sum := (tsum_nonpos_indicator_le_sum_Icc Sn1
        (fun j ↦ (2 : ℝ) ^ (α_n1 * (j : ℝ))) (fun _ ↦ by positivity)
        (Int.ceil (-L / (kP : ℝ))) (Int.floor (n0 m.1))
        (fun n hn ↦ ⟨Int.ceil_le.mpr hn.1, Int.le_floor.mpr hn.2⟩)).1
      have hSn2_sum := (tsum_nonpos_indicator_le_sum_Icc Sn2
        (fun j ↦ (2 : ℝ) ^ (-betaExp k kP kQ * (j : ℝ))) (fun _ ↦ by positivity)
        (Int.ceil (n0 m.1)) 0
        (fun n hn ↦ ⟨Int.ceil_le.mpr hn, n.2⟩)).1
      have hsum_split : (∑' n : {n : ℤ // n ≤ 0}, ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
          (regionBSet k kP kQ lam).indicator
            (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
          c1 * (∑' n : {n : ℤ // n ≤ 0}, Sn1.indicator (fun n ↦ (2 : ℝ) ^ (α_n1 * (n.1 : ℝ))) n) +
          c2 * (∑' n : {n : ℤ // n ≤ 0},
            Sn2.indicator (fun n ↦ (2 : ℝ) ^ (-betaExp k kP kQ * (n.1 : ℝ))) n) := by
        calc
          _ ≤ ∑' n : {n : ℤ // n ≤ 0},
                (c1 * Sn1.indicator (fun n ↦ (2 : ℝ) ^ (α_n1 * (n.1 : ℝ))) n +
                  c2 * Sn2.indicator (fun n ↦ (2 : ℝ) ^ (-betaExp k kP kQ * (n.1 : ℝ))) n) :=
            tsum_le_of_nonneg_of_le
              (fun _ ↦ tsum_nonneg fun _ ↦ Set.indicator_nonneg
                (fun q _ ↦ (dyadicB_pos k kP hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
              h_inner_ℓ ((hSn1_sum.mul_left c1).add (hSn2_sum.mul_left c2))
          _ = _ := by
            rw [Summable.tsum_add (hSn1_sum.mul_left c1) (hSn2_sum.mul_left c2),
              tsum_mul_left, tsum_mul_left]
      have hn1_geom := tsum_nonpos_indicator_le_rpow_pos Sn1 hα_n1 (-L / (kP : ℝ)) (n0 m.1)
        (fun _ h ↦ h)
      rw [← geomConst_of_pos hα_n1] at hn1_geom
      have hn2_geom := tsum_nonpos_indicator_le_rpow_neg Sn2 (neg_lt_zero.mpr hβ_pos) (n0 m.1) 0
        (fun n hn ↦ ⟨hn, by exact_mod_cast n.2⟩)
      rw [← geomConst_of_neg (neg_lt_zero.mpr hβ_pos)] at hn2_geom
      have hterm1 : c1 * (geomConst α_n1 * (2 : ℝ) ^ (α_n1 * n0 m.1)) =
          geomConst α_Bℓ * geomConst α_n1 * lam ^ (-rho2 k kP kQ) *
            (2 : ℝ) ^ (thetaExp k kP kQ * (m.1 : ℝ)) := by
        dsimp [c1, n0]
        have hmul : (2 : ℝ) ^ (-L / (2 * ((k : ℝ) - kP))) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) *
            (2 : ℝ) ^ (α_n1 * (-(L + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ))) =
            lam ^ (-rho2 k kP kQ) * (2 : ℝ) ^ (thetaExp k kP kQ * (m.1 : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          have hexp : -L / (2 * ((k : ℝ) - kP)) + (1 / 2 : ℝ) * (m.1 : ℝ) +
              α_n1 * (-(L + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ)) =
              (-rho2 k kP kQ * L) + thetaExp k kP kQ * (m.1 : ℝ) := by
            rw [rho2_def, thetaExp_def]; dsimp [α_n1]; field_simp; ring
          rw [hexp, Real.rpow_add (by norm_num), two_rpow_neg_mul_logb hlam0 (rho2 k kP kQ)]
        calc
          geomConst α_Bℓ * (2 : ℝ) ^ (-L / (2 * ((k : ℝ) - kP))) *
              (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) *
              (geomConst α_n1 *
                (2 : ℝ) ^ (α_n1 * (-(L + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ))))
            = geomConst α_Bℓ * geomConst α_n1 *
                ((2 : ℝ) ^ (-L / (2 * ((k : ℝ) - kP))) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) *
                  (2 : ℝ) ^ (α_n1 * (-(L + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ)))) := by ring
          _ = _ := by rw [hmul]; ring
      have hterm2 : c2 * (geomConst (-betaExp k kP kQ) * (2 : ℝ) ^ (-betaExp k kP kQ * n0 m.1)) =
          geomConst α_Bℓ * geomConst (-betaExp k kP kQ) * lam ^ (-rho2 k kP kQ) *
            (2 : ℝ) ^ (thetaExp k kP kQ * (m.1 : ℝ)) := by
        dsimp [c2, n0]
        have hmul : (2 : ℝ) ^ (-L / 2) * (2 : ℝ) ^ (a_m * (m.1 : ℝ)) *
            (2 : ℝ) ^ (-betaExp k kP kQ * (-(L + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ))) =
            lam ^ (-rho2 k kP kQ) * (2 : ℝ) ^ (thetaExp k kP kQ * (m.1 : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          have hexp : -L / 2 + a_m * (m.1 : ℝ) +
              -betaExp k kP kQ * (-(L + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ)) =
              (-rho2 k kP kQ * L) + thetaExp k kP kQ * (m.1 : ℝ) := by
            have hlin : -L / 2 + a_m * (m.1 : ℝ) +
                -betaExp k kP kQ * (-(L + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ)) =
                (-(1 / 2 : ℝ) + betaExp k kP kQ / (kQ : ℝ)) * L +
                  (a_m + betaExp k kP kQ / (kQ : ℝ) * ((k : ℝ) - kQ)) * m.1 := by ring
            rw [hlin, neg_half_add_betaExp_div_eq_neg_rho2 hPQ hQk]
            dsimp [a_m]; rw [regionBC_m_exp_eq_thetaExp hPQ hQk]
          rw [hexp, Real.rpow_add (by norm_num), two_rpow_neg_mul_logb hlam0 (rho2 k kP kQ)]
        calc
          geomConst α_Bℓ * (2 : ℝ) ^ (-L / 2) * (2 : ℝ) ^ (a_m * (m.1 : ℝ)) *
              (geomConst (-betaExp k kP kQ) *
                (2 : ℝ) ^ (-betaExp k kP kQ * (-(L + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ))))
            = geomConst α_Bℓ * geomConst (-betaExp k kP kQ) *
                ((2 : ℝ) ^ (-L / 2) * (2 : ℝ) ^ (a_m * (m.1 : ℝ)) *
                  (2 : ℝ) ^ (-betaExp k kP kQ * (-(L + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ)))) := by
              ring
          _ = _ := by rw [hmul]; ring
      calc
        _ ≤ c1 * (geomConst α_n1 * (2 : ℝ) ^ (α_n1 * n0 m.1)) +
              c2 * (geomConst (-betaExp k kP kQ) * (2 : ℝ) ^ (-betaExp k kP kQ * n0 m.1)) :=
          hsum_split.trans (add_le_add
            (mul_le_mul_of_nonneg_left hn1_geom hc1_nn)
            (mul_le_mul_of_nonneg_left hn2_geom hc2_nn))
        _ = _ := by rw [hterm1, hterm2]; ring
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
  have hSm2_sum := (tsum_nonpos_indicator_le_sum_Icc Sm2
    (fun j ↦ (2 : ℝ) ^ (thetaExp k kP kQ * (j : ℝ))) (fun _ ↦ by positivity)
    (Int.ceil (-L / ((k : ℝ) - kQ))) 0 (fun m hm ↦ ⟨Int.ceil_le.mpr hm, m.2⟩)).1
  have hK1_pos : 0 < geomConst α_Bℓ := geomConst_pos _
  have hK2_pos : 0 < geomConst α_n1 := geomConst_pos _
  have hK3_pos : 0 < geomConst (-betaExp k kP kQ) := geomConst_pos _
  calc
    _ ≤ ∑' m : {m : ℤ // m ≤ 0},
          (geomConst α_Bℓ * (geomConst α_n1 + geomConst (-betaExp k kP kQ)) *
            lam ^ (-rho2 k kP kQ)) *
            Sm2.indicator (fun m ↦ (2 : ℝ) ^ (thetaExp k kP kQ * (m.1 : ℝ))) m :=
      tsum_le_of_nonneg_of_le
        (fun m ↦ Set.indicator_nonneg (fun _ _ ↦ tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦
          Set.indicator_nonneg (fun q _ ↦ (dyadicB_pos k kP hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _) m)
        hm_bound (hSm2_sum.mul_left _)
    _ = (geomConst α_Bℓ * (geomConst α_n1 + geomConst (-betaExp k kP kQ))) *
          (lam ^ (-rho2 k kP kQ) * ∑' m : {m : ℤ // m ≤ 0},
            Sm2.indicator (fun m ↦ (2 : ℝ) ^ (thetaExp k kP kQ * (m.1 : ℝ))) m) := by
      rw [tsum_mul_left]; ring
    _ ≤ (geomConst α_Bℓ * (geomConst α_n1 + geomConst (-betaExp k kP kQ))) *
          (geomConst (thetaExp k kP kQ) *
            max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
              (lam ^ (-rho2 k kP kQ))) :=
      mul_le_mul_of_nonneg_left (theta_geom_sum_bound hPQ hQk hlam) (by positivity)
    _ = _ := by ring

private lemma sumRegionB_gt_two_mul {k kP kQ : ℕ} (hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) (hgt : 2 * kP < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
      sumRegionB k kP kQ lam ≤
        C * max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
          (lam ^ (-rho2 k kP kQ)) := by
  obtain ⟨C_BA, hCBA_pos, hCBA⟩ := ba_sum_gt_two_mul hk hkP hPQ hQk hgt
  set K_high : ℝ := geomConst (-((k : ℝ) - kP - 1) / 2) *
    (geomConst (((k : ℝ) - 2 * kP) / (2 * ((k : ℝ) - kP))) + geomConst (-betaExp k kP kQ)) *
    geomConst (thetaExp k kP kQ)
  have hKh_pos : 0 < K_high := by
    dsimp [K_high]
    have := geomConst_pos (-((k : ℝ) - kP - 1) / 2)
    have := geomConst_pos (((k : ℝ) - 2 * kP) / (2 * ((k : ℝ) - kP)))
    have := geomConst_pos (-betaExp k kP kQ)
    have := geomConst_pos (thetaExp k kP kQ)
    positivity
  have hc0_pos : 0 < geomConst (1 / 2) := geomConst_pos _
  refine ⟨geomConst (1 / 2) * C_BA + K_high, by positivity, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 < lam := by linarith
  set L : ℝ := Real.logb 2 lam
  have hL1 : 1 ≤ L := one_le_logb_two hlam
  have hB_sum := summable_regionB k kP kQ hlam0
  rw [sumRegionB_def, tsum_triple_bca hB_sum]
  let F (m : {m : ℤ // m ≤ 0}) : ℝ :=
    ∑' n : {n : ℤ // n ≤ 0}, ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
      (regionBSet k kP kQ lam).indicator
        (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)
  have hF_nn : ∀ m, 0 ≤ F m := fun _ ↦ tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦
    Set.indicator_nonneg (fun q _ ↦ (dyadicB_pos k kP hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _
  obtain ⟨hj_sum, _⟩ := tsum_two_zpow_Iic_pos (by norm_num : (0 : ℝ) < 1 / 2) 0
  set C_dom : ℝ := ∑' j : {j : ℤ // j ≤ 0}, (2 : ℝ) ^ ((1 / 2 : ℝ) * (j.1 : ℝ))
  have hF_sum : Summable F := by
    refine (hj_sum.mul_left (C_dom * C_dom)).of_nonneg_of_le hF_nn fun m ↦ ?_
    have h_n : ∀ n : {n : ℤ // n ≤ 0},
        (∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
          (regionBSet k kP kQ lam).indicator
            (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
        ((2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) * C_dom) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n.1 : ℝ)) :=
      fun n ↦ by
        have hdom_ℓ : ∀ ℓ : {ℓ : ℤ // ℓ ≤ 0},
            (regionBSet k kP kQ lam).indicator
              (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n) ≤
            ((2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n.1 : ℝ))) *
              (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ)) := fun ℓ ↦ by
          have ha_eq : dyadicA ℓ.1 m.1 n.1 =
              ((2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n.1 : ℝ))) *
                (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ)) := by
            rw [dyadicA_def, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; push_cast; ring
          by_cases hp : (ℓ, m, n) ∈ regionBSet k kP kQ lam
          · rw [Set.indicator_of_mem hp, ← ha_eq]
            exact ((mem_regionBSet_iff k kP kQ lam (ℓ, m, n)).mp hp).1
          · rw [Set.indicator_of_notMem hp]; positivity
        calc
          _ ≤ ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
                ((2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n.1 : ℝ))) *
                  (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ)) :=
            tsum_le_of_nonneg_of_le
              (fun _ ↦ Set.indicator_nonneg
                (fun q _ ↦ (dyadicB_pos k kP hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
              hdom_ℓ (hj_sum.mul_left _)
          _ = _ := by rw [tsum_mul_left]; dsimp [C_dom]; ring
    calc
      F m ≤ ∑' n : {n : ℤ // n ≤ 0},
              ((2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) * C_dom) *
                (2 : ℝ) ^ ((1 / 2 : ℝ) * (n.1 : ℝ)) :=
            tsum_le_of_nonneg_of_le
              (fun _ ↦ tsum_nonneg fun _ ↦ Set.indicator_nonneg
                (fun q _ ↦ (dyadicB_pos k kP hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
              h_n (hj_sum.mul_left _)
      _ = (C_dom * C_dom) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) := by
        rw [tsum_mul_left]; dsimp [C_dom]; ring
  let Sm1 : Set {m : ℤ // m ≤ 0} := {m | (m.1 : ℝ) ≤ -L / ((k : ℝ) - kQ)}
  let Sm2 : Set {m : ℤ // m ≤ 0} := {m | -L / ((k : ℝ) - kQ) ≤ (m.1 : ℝ)}
  have hSm1_sum : Summable (Sm1.indicator F) := hF_sum.of_nonneg_of_le
    (fun m ↦ Set.indicator_nonneg (fun q _ ↦ hF_nn q) m)
    (fun m ↦ Set.indicator_le_self' (fun q _ ↦ hF_nn q) m)
  have hSm2_sum : Summable (Sm2.indicator F) := hF_sum.of_nonneg_of_le
    (fun m ↦ Set.indicator_nonneg (fun q _ ↦ hF_nn q) m)
    (fun m ↦ Set.indicator_le_self' (fun q _ ↦ hF_nn q) m)
  have hsplit : (∑' m, F m) ≤ (∑' m, Sm1.indicator F m) + (∑' m, Sm2.indicator F m) := by
    rw [← Summable.tsum_add hSm1_sum hSm2_sum]
    refine hF_sum.tsum_le_tsum (fun m ↦ ?_) (hSm1_sum.add hSm2_sum)
    have h1_nn := Set.indicator_nonneg (fun q _ ↦ hF_nn q) m (s := Sm1)
    have h2_nn := Set.indicator_nonneg (fun q _ ↦ hF_nn q) m (s := Sm2)
    by_cases hm : (m.1 : ℝ) ≤ -L / ((k : ℝ) - kQ)
    · have eq1 : Sm1.indicator F m = F m := Set.indicator_of_mem hm _
      linarith
    · have hm2 : m ∈ Sm2 := le_of_not_ge hm
      have eq2 : Sm2.indicator F m = F m := Set.indicator_of_mem hm2 _
      linarith
  have hba_sum := summable_baSet_baTerm k kP L
  have hba_ℓ : Summable (fun ℓ : {ℓ : ℤ // ℓ ≤ 0} ↦ ∑' n : {n : ℤ // n ≤ 0},
      (baSet k kP L).indicator (fun q ↦ baTerm k kP L q.1.1 q.2.1) (ℓ, n)) := by
    refine (hj_sum.mul_left C_dom).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦
        Set.indicator_nonneg (fun r _ ↦ (baTerm_pos k kP L r.1.1 r.2.1).le) _) fun ℓ ↦ ?_
    have hdom_n : ∀ n : {n : ℤ // n ≤ 0},
        (baSet k kP L).indicator (fun q ↦ baTerm k kP L q.1.1 q.2.1) (ℓ, n) ≤
          (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ)) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n.1 : ℝ)) := fun n ↦ by
      by_cases hq : (ℓ, n) ∈ baSet k kP L
      · rw [Set.indicator_of_mem hq, baTerm, ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hmem : -L ≤ ((k : ℝ) - kP) * ℓ.1 + (kP : ℝ) * n.1 := hq
        linarith
      · rw [Set.indicator_of_notMem hq]; positivity
    calc
      _ ≤ ∑' n : {n : ℤ // n ≤ 0},
            (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ)) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n.1 : ℝ)) :=
        tsum_le_of_nonneg_of_le
          (fun _ ↦ Set.indicator_nonneg (fun r _ ↦ (baTerm_pos k kP L r.1.1 r.2.1).le) _)
          hdom_n (hj_sum.mul_left _)
      _ = C_dom * (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ)) := by
        rw [tsum_mul_left]; dsimp [C_dom]; ring
  have hlow_m : ∀ m : {m : ℤ // m ≤ 0},
      Sm1.indicator F m ≤
        (C_BA * (2 : ℝ) ^ (-L / (2 * ((k : ℝ) - kP)))) *
          Sm1.indicator (fun m ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ))) m := fun m ↦ by
    by_cases hm : m ∈ Sm1
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      have hswap : F m = ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0}, ∑' n : {n : ℤ // n ≤ 0},
          (regionBSet k kP kQ lam).indicator
            (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n) := by
        let e_bac : {m : ℤ // m ≤ 0} × {ℓ : ℤ // ℓ ≤ 0} × {n : ℤ // n ≤ 0} ≃
            {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0} :=
          { toFun := fun r ↦ (r.2.1, r.1, r.2.2)
            invFun := fun p ↦ (p.2.1, p.1, p.2.2)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let e2 : {n : ℤ // n ≤ 0} × {ℓ : ℤ // ℓ ≤ 0} ≃ {ℓ : ℤ // ℓ ≤ 0} × {n : ℤ // n ≤ 0} :=
          Equiv.prodComm _ _
        let G : {ℓ : ℤ // ℓ ≤ 0} × {n : ℤ // n ≤ 0} → ℝ := fun q ↦
          (regionBSet k kP kQ lam).indicator
            (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (q.1, m, q.2)
        have hG : Summable G := (e_bac.summable_iff.mpr hB_sum).prod_factor m
        have hGe : Summable (G ∘ e2) := e2.summable_iff.mpr hG
        exact (hGe.tsum_prod' (fun n ↦ hGe.prod_factor n)).symm.trans
          ((e2.tsum_eq G).trans (hG.tsum_prod' (fun ℓ ↦ hG.prod_factor ℓ)))
      rw [hswap]
      have hdom : ∀ ℓ : {ℓ : ℤ // ℓ ≤ 0},
          (∑' n : {n : ℤ // n ≤ 0},
            (regionBSet k kP kQ lam).indicator
              (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
          (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) *
            ∑' n : {n : ℤ // n ≤ 0},
              (baSet k kP L).indicator (fun q ↦ baTerm k kP L q.1.1 q.2.1) (ℓ, n) := fun ℓ ↦ by
        rw [← tsum_mul_left]
        refine tsum_le_of_nonneg_of_le
          (fun _ ↦ Set.indicator_nonneg
            (fun q _ ↦ (dyadicB_pos k kP hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
          (fun n ↦ ?_) ((hba_sum.prod_factor ℓ).mul_left _)
        by_cases hp : (ℓ, m, n) ∈ regionBSet k kP kQ lam
        · have hba : (ℓ, n) ∈ baSet k kP L :=
            (dyadicB_le_dyadicA_iff k kP hlam0 ℓ.1 m.1 n.1).mp
              ((mem_regionBSet_iff k kP kQ lam (ℓ, m, n)).mp hp).1
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hba,
            dyadicB_eq_m_mul_baTerm k kP hlam0]
        · rw [Set.indicator_of_notMem hp]
          exact mul_nonneg (by positivity)
            (Set.indicator_nonneg (fun r _ ↦ (baTerm_pos k kP L r.1.1 r.2.1).le) (ℓ, n))
      calc
        _ ≤ ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0}, (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) *
              ∑' n : {n : ℤ // n ≤ 0},
                (baSet k kP L).indicator (fun q ↦ baTerm k kP L q.1.1 q.2.1) (ℓ, n) :=
          tsum_le_of_nonneg_of_le
            (fun _ ↦ tsum_nonneg fun _ ↦ Set.indicator_nonneg
              (fun q _ ↦ (dyadicB_pos k kP hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
            hdom (hba_ℓ.mul_left _)
        _ = (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) *
              ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0}, ∑' n : {n : ℤ // n ≤ 0},
                (baSet k kP L).indicator (fun q ↦ baTerm k kP L q.1.1 q.2.1) (ℓ, n) :=
          tsum_mul_left
        _ ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)) *
              (C_BA * (2 : ℝ) ^ (-L / (2 * ((k : ℝ) - kP)))) :=
          mul_le_mul_of_nonneg_left (hCBA L hL1) (by positivity)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
  have hSm1_rpow_sum : Summable (Sm1.indicator
      (fun m : {m : ℤ // m ≤ 0} ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ)))) :=
    hj_sum.of_nonneg_of_le
      (fun m ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) m)
      (fun m ↦ Set.indicator_le_self' (fun _ _ ↦ by positivity) m)
  have hm_tail := tsum_nonpos_indicator_le_iic_pos Sm1 (by norm_num : (0 : ℝ) < 1 / 2)
    (-L / ((k : ℝ) - kQ)) (fun _ h ↦ h)
  rw [← geomConst_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hm_tail
  set M_target : ℝ := max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
    (lam ^ (-rho2 k kP kQ))
  have hr1_le_target : lam ^ (-rho1 k kP kQ) ≤ M_target := by
    by_cases hA : IsBorderlineA k kP kQ
    · rw [(rho1_eq_rho2_iff hPQ hQk).mpr hA]; exact le_max_right _ _
    · have : lam ^ (-rho1 k kP kQ) =
          lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ) := by
        rw [borderlineAExp_of_neg hA, pow_zero, mul_one]
      rw [this]; exact le_max_left _ _
  have hlow_bound : ∑' m, Sm1.indicator F m ≤ geomConst (1 / 2) * C_BA * M_target := by
    have hkP_sub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
    have hkQ_sub : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
    have hexp : (2 : ℝ) ^ (-L / (2 * ((k : ℝ) - kP))) *
        (2 : ℝ) ^ ((1 / 2 : ℝ) * (-L / ((k : ℝ) - kQ))) = lam ^ (-rho1 k kP kQ) := by
      rw [← Real.rpow_add (by norm_num), ← two_rpow_neg_mul_logb hlam0 (rho1 k kP kQ)]
      congr 1; rw [rho1_def]; dsimp [L]; field_simp; ring
    calc
      ∑' m, Sm1.indicator F m
        ≤ ∑' m, (C_BA * (2 : ℝ) ^ (-L / (2 * ((k : ℝ) - kP)))) *
            Sm1.indicator (fun m ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ))) m :=
          hSm1_sum.tsum_le_tsum hlow_m (hSm1_rpow_sum.mul_left _)
      _ = (C_BA * (2 : ℝ) ^ (-L / (2 * ((k : ℝ) - kP)))) *
            ∑' m, Sm1.indicator (fun m ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ))) m := tsum_mul_left
      _ ≤ (C_BA * (2 : ℝ) ^ (-L / (2 * ((k : ℝ) - kP)))) *
            (geomConst (1 / 2) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (-L / ((k : ℝ) - kQ)))) :=
          mul_le_mul_of_nonneg_left hm_tail (by positivity)
      _ = geomConst (1 / 2) * C_BA *
            ((2 : ℝ) ^ (-L / (2 * ((k : ℝ) - kP))) *
              (2 : ℝ) ^ ((1 / 2 : ℝ) * (-L / ((k : ℝ) - kQ)))) := by ring
      _ = geomConst (1 / 2) * C_BA * lam ^ (-rho1 k kP kQ) := by rw [hexp]
      _ ≤ geomConst (1 / 2) * C_BA * M_target :=
          mul_le_mul_of_nonneg_left hr1_le_target (by positivity)
  have hhigh_bound : ∑' m, Sm2.indicator F m ≤ K_high * M_target :=
    regionB_gt_two_mul_m_high hkP hPQ hQk hgt hlam
  calc
    ∑' m, F m ≤ (∑' m, Sm1.indicator F m) + (∑' m, Sm2.indicator F m) := hsplit
    _ ≤ geomConst (1 / 2) * C_BA * M_target + K_high * M_target :=
      add_le_add hlow_bound hhigh_bound
    _ = (geomConst (1 / 2) * C_BA + K_high) * M_target := by ring

/-- Upper bound for the Region II partial sum $S_B(\lambda)$. -/
theorem sumRegionB_bound {k kP kQ : ℕ} (hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
      sumRegionB k kP kQ lam ≤
        if k = 2 * kP then C * lam ^ (-rho3 kP) * Real.log lam
        else C * max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
          (max (lam ^ (-rho2 k kP kQ)) (lam ^ (-rho3 kP))) := by
  by_cases hle : k ≤ 2 * kP
  · exact sumRegionB_le_two_mul hk hkP hPQ hQk hle
  · have hgt : 2 * kP < k := Nat.lt_of_not_ge hle
    have hne : k ≠ 2 * kP := by omega
    obtain ⟨C, hC_pos, hC⟩ := sumRegionB_gt_two_mul hk hkP hPQ hQk hgt
    refine ⟨C, hC_pos, fun lam hlam ↦ ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    exact (hC lam hlam).trans (mul_le_mul_of_nonneg_left
      (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))) hC_pos.le)

/-! ### Full Dyadic Triple Sum Bound on $\mathbb{Z}_{\le 0}^3$ and $\mathbb{Z}_{\le 1}^3$ -/

/-- Summability of `dyadicMin` over $\mathbb{Z}_{\le 0}^3$ for $\lambda > 0$. -/
theorem summable_dyadicMin (k kP kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0} ↦
      dyadicMin k kP kQ lam p.1.1 p.2.1.1 p.2.2.1) :=
  summable_dyadicA_triple.of_nonneg_of_le
    (fun p ↦ dyadicMin_nonneg k kP kQ hlam p.1.1 p.2.1.1 p.2.2.1)
    (fun p ↦ by rw [dyadicMin_def]; exact min_le_left _ _)

/-- Pointwise and `tsum` decomposition $S(\lambda) \le S_A(\lambda) + S_B(\lambda) + S_C(\lambda)$
for $\lambda > 0$. -/
theorem tripleSum_le_sumRegions (k kP kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    tripleSum k kP kQ lam ≤
      sumRegionA k kP kQ lam + sumRegionB k kP kQ lam + sumRegionC k kP kQ lam := by
  rw [tripleSum_def, sumRegionA_def, sumRegionB_def, sumRegionC_def]
  have hA := summable_regionA k kP kQ lam
  have hB := summable_regionB k kP kQ hlam
  have hC := summable_regionC k kP kQ hlam
  rw [← Summable.tsum_add hA hB, ← Summable.tsum_add (hA.add hB) hC]
  refine (summable_dyadicMin k kP kQ hlam).tsum_le_tsum (fun p ↦ ?_) ((hA.add hB).add hC)
  set A := dyadicA p.1.1 p.2.1.1 p.2.2.1
  set B := dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1
  set C := dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1
  have iA_nn : 0 ≤ (regionASet k kP kQ lam).indicator (fun q ↦ dyadicA q.1.1 q.2.1.1 q.2.2.1) p :=
    Set.indicator_nonneg (fun q _ ↦ (dyadicA_pos q.1.1 q.2.1.1 q.2.2.1).le) p
  have iB_nn :
      0 ≤ (regionBSet k kP kQ lam).indicator (fun q ↦ dyadicB k kP lam q.1.1 q.2.1.1 q.2.2.1) p :=
    Set.indicator_nonneg (fun q _ ↦ (dyadicB_pos k kP hlam q.1.1 q.2.1.1 q.2.2.1).le) p
  have iC_nn :
      0 ≤ (regionCSet k kP kQ lam).indicator (fun q ↦ dyadicC k kQ lam q.1.1 q.2.1.1 q.2.2.1) p :=
    Set.indicator_nonneg (fun q _ ↦ (dyadicC_pos k kQ hlam q.1.1 q.2.1.1 q.2.2.1).le) p
  rw [dyadicMin_def]
  by_cases hpA : A ≤ B ∧ A ≤ C
  · have hm : p ∈ regionASet k kP kQ lam := (mem_regionASet_iff k kP kQ lam p).mpr hpA
    have eqA : (regionASet k kP kQ lam).indicator (fun q ↦ dyadicA q.1.1 q.2.1.1 q.2.2.1) p = A :=
      Set.indicator_of_mem hm _
    have hmin : min A (min B C) ≤ A := min_le_left _ _
    linarith
  · by_cases hpB : B ≤ A ∧ B ≤ C
    · have hm : p ∈ regionBSet k kP kQ lam := (mem_regionBSet_iff k kP kQ lam p).mpr hpB
      have eqB :
          (regionBSet k kP kQ lam).indicator (fun q ↦ dyadicB k kP lam q.1.1 q.2.1.1 q.2.2.1) p =
            B := Set.indicator_of_mem hm _
      have hmin : min A (min B C) ≤ B := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · have hpC : C ≤ A ∧ C ≤ B := by
        by_cases hAB : A ≤ B
        · have : ¬ A ≤ C := fun hAC ↦ hpA ⟨hAB, hAC⟩
          exact ⟨le_of_not_ge this, (le_of_not_ge this).trans hAB⟩
        · have hBA : B ≤ A := le_of_not_ge hAB
          have : ¬ B ≤ C := fun hBC ↦ hpB ⟨hBA, hBC⟩
          exact ⟨(le_of_not_ge this).trans hBA, le_of_not_ge this⟩
      have hm : p ∈ regionCSet k kP kQ lam := (mem_regionCSet_iff k kP kQ lam p).mpr hpC
      have eqC :
          (regionCSet k kP kQ lam).indicator (fun q ↦ dyadicC k kQ lam q.1.1 q.2.1.1 q.2.2.1) p =
            C := Set.indicator_of_mem hm _
      have hmin : min A (min B C) ≤ C := (min_le_right _ _).trans (min_le_right _ _)
      linarith

/-- Sharp upper bound $S(\lambda) \le C \lambda^{-\rho_*} (\log \lambda)^\gamma$ for the full
dyadic triple sum over $\mathbb{Z}_{\le 0}^3$ when $\lambda \ge 2$. -/
theorem tripleSum_bound {k kP kQ : ℕ} (hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
      tripleSum k kP kQ lam ≤
        C * lam ^ (-rhoStar k kP kQ) * (Real.log lam) ^ (gammaExp k kP kQ) := by
  obtain ⟨CA, hCA_pos, hCA⟩ := sumRegionA_bound hk hkP hPQ hQk
  obtain ⟨CB, hCB_pos, hCB⟩ := sumRegionB_bound hk hkP hPQ hQk
  obtain ⟨CC, hCC_pos, hCC⟩ := sumRegionC_bound hk hkP hPQ hQk
  set Mlog : ℝ := max 1 (1 / Real.log 2)
  have hMlog_pos : 0 < Mlog := lt_max_of_lt_left zero_lt_one
  have h1_Mlog : 1 ≤ Mlog := le_max_left _ _
  refine ⟨(CA + CB + CC) * Mlog, by positivity, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 < lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  have hlog_nn : 0 ≤ Real.log lam := (Real.log_pos (by linarith)).le
  have hpow1 : lam ^ (-rho1 k kP kQ) ≤ lam ^ (-rhoStar k kP kQ) :=
    Real.rpow_le_rpow_of_exponent_le hlam1 (neg_le_neg (rhoStar_le_rho1 k kP kQ))
  have hpow2 : lam ^ (-rho2 k kP kQ) ≤ lam ^ (-rhoStar k kP kQ) :=
    Real.rpow_le_rpow_of_exponent_le hlam1 (neg_le_neg (rhoStar_le_rho2 k kP kQ))
  have hpow3 : lam ^ (-rho3 kP) ≤ lam ^ (-rhoStar k kP kQ) :=
    Real.rpow_le_rpow_of_exponent_le hlam1 (neg_le_neg (rhoStar_le_rho3 k kP kQ))
  have hreg := tripleSum_le_sumRegions k kP kQ hlam0
  have hbA := hCA lam hlam
  have hbB := hCB lam hlam
  have hbC := hCC lam hlam
  by_cases h2k : k = 2 * kP
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2k)] at hbA hbB
    have hrStar := rhoStar_eq_rho3_of_le_two_mul hkP hPQ hQk h2k.le
    have hgam := gammaExp_eq_one_of_eq_two_mul (kQ := kQ) h2k
    have hnA : ¬ IsBorderlineA k kP kQ := not_isBorderlineA_of_le_two_mul hPQ hQk h2k.le
    have hlog1 := one_le_const_mul_log_pow hlam (le_rfl : 1 ≤ 1)
    rw [pow_one] at hlog1
    rw [hrStar, hgam, pow_one]
    have hA2 : sumRegionA k kP kQ lam ≤ CA * Mlog * lam ^ (-rho3 kP) * Real.log lam := by
      calc
        sumRegionA k kP kQ lam ≤ CA * 1 * (lam ^ (-rho3 kP) * Real.log lam) := by linarith
        _ ≤ CA * Mlog * (lam ^ (-rho3 kP) * Real.log lam) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_Mlog hCA_pos.le)
            (mul_nonneg (by positivity) hlog_nn)
        _ = _ := by ring
    have hB2 : sumRegionB k kP kQ lam ≤ CB * Mlog * lam ^ (-rho3 kP) * Real.log lam := by
      calc
        sumRegionB k kP kQ lam ≤ CB * 1 * (lam ^ (-rho3 kP) * Real.log lam) := by linarith
        _ ≤ CB * Mlog * (lam ^ (-rho3 kP) * Real.log lam) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_Mlog hCB_pos.le)
            (mul_nonneg (by positivity) hlog_nn)
        _ = _ := by ring
    have hC2 : sumRegionC k kP kQ lam ≤ CC * Mlog * lam ^ (-rho3 kP) * Real.log lam := by
      rw [borderlineAExp_of_neg hnA, pow_zero, mul_one] at hbC
      have hmaxC : max (lam ^ (-rho1 k kP kQ)) (lam ^ (-rho2 k kP kQ)) ≤ lam ^ (-rho3 kP) := by
        rw [← hrStar]; exact max_le hpow1 hpow2
      calc
        sumRegionC k kP kQ lam ≤ CC * lam ^ (-rho3 kP) :=
          hbC.trans (mul_le_mul_of_nonneg_left hmaxC hCC_pos.le)
        _ ≤ CC * lam ^ (-rho3 kP) * (Mlog * Real.log lam) :=
          le_mul_of_one_le_right (by positivity) hlog1
        _ = _ := by ring
    calc
      tripleSum k kP kQ lam
        ≤ CA * Mlog * lam ^ (-rho3 kP) * Real.log lam +
            CB * Mlog * lam ^ (-rho3 kP) * Real.log lam +
            CC * Mlog * lam ^ (-rho3 kP) * Real.log lam := by linarith
      _ = _ := by ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h2k)] at hbA hbB
    set RHS : ℝ := max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
      (max (lam ^ (-rho2 k kP kQ)) (lam ^ (-rho3 kP)))
    have hbC' : sumRegionC k kP kQ lam ≤ CC * RHS :=
      hbC.trans (mul_le_mul_of_nonneg_left
        (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))) hCC_pos.le)
    have hsum_RHS : tripleSum k kP kQ lam ≤ (CA + CB + CC) * RHS := by linarith
    have hRHS_le : RHS ≤ Mlog * lam ^ (-rhoStar k kP kQ) * (Real.log lam) ^ (gammaExp k kP kQ) := by
      by_cases hA : IsBorderlineA k kP kQ
      · have hgt : 2 * kP < k := by
          by_contra hle; exact not_isBorderlineA_of_le_two_mul hPQ hQk (Nat.le_of_not_lt hle) hA
        have hr12 : rho1 k kP kQ = rho2 k kP kQ := (rho1_eq_rho2_iff hPQ hQk).mpr hA
        have hrStar : rhoStar k kP kQ = rho1 k kP kQ := by
          rw [rhoStar_eq_min_of_gt_two_mul hkP hPQ hQk hgt, hr12, min_self]
        have hgam := gammaExp_eq_one_of_borderlineA hkP hPQ hQk hA
        have hlog1 := one_le_const_mul_log_pow hlam (le_rfl : 1 ≤ 1)
        rw [pow_one] at hlog1
        dsimp [RHS]
        rw [borderlineAExp_of_pos hA, hgam, pow_one]
        refine max_le ?_ (max_le ?_ ?_)
        · rw [hrStar]
          calc
            lam ^ (-rho1 k kP kQ) * Real.log lam = 1 * lam ^ (-rho1 k kP kQ) * Real.log lam := by
              ring
            _ ≤ Mlog * lam ^ (-rho1 k kP kQ) * Real.log lam :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1_Mlog (by positivity)) hlog_nn
        · calc
            lam ^ (-rho2 k kP kQ) ≤ lam ^ (-rhoStar k kP kQ) := hpow2
            _ ≤ lam ^ (-rhoStar k kP kQ) * (Mlog * Real.log lam) :=
              le_mul_of_one_le_right (by positivity) hlog1
            _ = _ := by ring
        · calc
            lam ^ (-rho3 kP) ≤ lam ^ (-rhoStar k kP kQ) := hpow3
            _ ≤ lam ^ (-rhoStar k kP kQ) * (Mlog * Real.log lam) :=
              le_mul_of_one_le_right (by positivity) hlog1
            _ = _ := by ring
      · have hgam : gammaExp k kP kQ = 0 := gammaExp_eq_zero_of_ne h2k (fun h ↦ hA h.2)
        dsimp [RHS]
        rw [borderlineAExp_of_neg hA, hgam, pow_zero, mul_one, mul_one]
        refine (max_le hpow1 (max_le hpow2 hpow3)).trans ?_
        calc
          lam ^ (-rhoStar k kP kQ) = 1 * lam ^ (-rhoStar k kP kQ) := by ring
          _ ≤ Mlog * lam ^ (-rhoStar k kP kQ) :=
            mul_le_mul_of_nonneg_right h1_Mlog (by positivity)
    calc
      tripleSum k kP kQ lam ≤ (CA + CB + CC) * RHS := hsum_RHS
      _ ≤ (CA + CB + CC) * (Mlog * lam ^ (-rhoStar k kP kQ) *
            (Real.log lam) ^ (gammaExp k kP kQ)) :=
        mul_le_mul_of_nonneg_left hRHS_le (by positivity)
      _ = _ := by ring

private def shiftPlusOneEquiv :
    ({ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0}) ≃
      ({ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1}) where
  toFun p := (⟨p.1.1 + 1, by have := p.1.2; omega⟩,
    ⟨p.2.1.1 + 1, by have := p.2.1.2; omega⟩,
    ⟨p.2.2.1 + 1, by have := p.2.2.2; omega⟩)
  invFun q := (⟨q.1.1 - 1, by have := q.1.2; omega⟩,
    ⟨q.2.1.1 - 1, by have := q.2.1.2; omega⟩,
    ⟨q.2.2.1 - 1, by have := q.2.2.2; omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv q := by ext <;> dsimp <;> omega

private lemma dyadicMin_shift_add_one_le (k kP kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    dyadicMin k kP kQ lam (ℓ + 1) (m + 1) (n + 1) ≤
      (2 : ℝ) ^ (3 / 2 : ℝ) * dyadicMin k kP kQ ((2 : ℝ) ^ ((k : ℝ) - 2) * lam) ℓ m n := by
  set lam' : ℝ := (2 : ℝ) ^ ((k : ℝ) - 2) * lam
  have hlam' : 0 < lam' := by dsimp [lam']; positivity
  have h2_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hA : dyadicA (ℓ + 1) (m + 1) (n + 1) = (2 : ℝ) ^ (3 / 2 : ℝ) * dyadicA ℓ m n := by
    rw [dyadicA_def, dyadicA_def, ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hB : dyadicB k kP lam (ℓ + 1) (m + 1) (n + 1) ≤
      (2 : ℝ) ^ (3 / 2 : ℝ) * dyadicB k kP lam' ℓ m n := by
    have heq : dyadicB k kP lam (ℓ + 1) (m + 1) (n + 1) =
        (2 : ℝ) ^ (1 / 2 : ℝ) * dyadicB k kP lam' ℓ m n := by
      rw [dyadicB_def, dyadicB_def]
      have hbase : lam * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * ((ℓ + 1 : ℤ) : ℝ)) *
          (2 : ℝ) ^ (((kP : ℝ) - 1) * ((n + 1 : ℤ) : ℝ)) =
          lam' * (2 : ℝ) ^ (((k : ℝ) - kP - 1) * (ℓ : ℝ)) *
            (2 : ℝ) ^ (((kP : ℝ) - 1) * (n : ℝ)) := by
        dsimp [lam']
        rw [mul_assoc lam, ← Real.rpow_add (by norm_num),
          mul_comm ((2 : ℝ) ^ ((k : ℝ) - 2)) lam, mul_assoc lam, mul_assoc lam,
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2; push_cast; ring
      have hm_pow : (2 : ℝ) ^ (((m + 1 : ℤ) : ℝ) / 2) =
          (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      rw [hbase, hm_pow]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right h2_le (dyadicB_pos k kP hlam' ℓ m n).le
  have hC : dyadicC k kQ lam (ℓ + 1) (m + 1) (n + 1) ≤
      (2 : ℝ) ^ (3 / 2 : ℝ) * dyadicC k kQ lam' ℓ m n := by
    have heq : dyadicC k kQ lam (ℓ + 1) (m + 1) (n + 1) =
        (2 : ℝ) ^ (1 / 2 : ℝ) * dyadicC k kQ lam' ℓ m n := by
      rw [dyadicC_def, dyadicC_def]
      have hbase : lam * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * ((m + 1 : ℤ) : ℝ)) *
          (2 : ℝ) ^ (((kQ : ℝ) - 1) * ((n + 1 : ℤ) : ℝ)) =
          lam' * (2 : ℝ) ^ (((k : ℝ) - kQ - 1) * (m : ℝ)) *
            (2 : ℝ) ^ (((kQ : ℝ) - 1) * (n : ℝ)) := by
        dsimp [lam']
        rw [mul_assoc lam, ← Real.rpow_add (by norm_num),
          mul_comm ((2 : ℝ) ^ ((k : ℝ) - 2)) lam, mul_assoc lam, mul_assoc lam,
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2; push_cast; ring
      have hℓ_pow : (2 : ℝ) ^ (((ℓ + 1 : ℤ) : ℝ) / 2) =
          (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((ℓ : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      rw [hbase, hℓ_pow]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right h2_le (dyadicC_pos k kQ hlam' ℓ m n).le
  rw [dyadicMin_def, dyadicMin_def]
  refine le_of_le_of_eq ?_ (by rw [mul_min_of_nonneg _ _ (by positivity),
    mul_min_of_nonneg _ _ (by positivity)])
  exact min_le_min hA.le (min_le_min hB hC)

/-- Summability of `dyadicMin` over $\mathbb{Z}_{\le 1}^3$ for $\lambda > 0$. -/
theorem summable_dyadicMin_le_one (k kP kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun q : {ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1} ↦
      dyadicMin k kP kQ lam q.1.1 q.2.1.1 q.2.2.1) := by
  rw [← shiftPlusOneEquiv.summable_iff]
  have hlam' : 0 < (2 : ℝ) ^ ((k : ℝ) - 2) * lam := by positivity
  refine ((summable_dyadicMin k kP kQ hlam').mul_left ((2 : ℝ) ^ (3 / 2 : ℝ))).of_nonneg_of_le
    (fun p ↦ dyadicMin_nonneg k kP kQ hlam (p.1.1 + 1) (p.2.1.1 + 1) (p.2.2.1 + 1))
    (fun p ↦ dyadicMin_shift_add_one_le k kP kQ hlam p.1.1 p.2.1.1 p.2.2.1)

/-- Sharp upper bound for the dyadic triple sum over the shifted domain $\mathbb{Z}_{\le 1}^3$
for $\lambda \ge 2$. -/
theorem tripleSum_le_one_bound {k kP kQ : ℕ} (hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
      (∑' q : {ℓ : ℤ // ℓ ≤ 1} × {m : ℤ // m ≤ 1} × {n : ℤ // n ≤ 1},
        dyadicMin k kP kQ lam q.1.1 q.2.1.1 q.2.2.1) ≤
      C * lam ^ (-rhoStar k kP kQ) * (Real.log lam) ^ (gammaExp k kP kQ) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := tripleSum_bound hk hkP hPQ hQk
  have hk_r : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  refine ⟨(2 : ℝ) ^ (3 / 2 : ℝ) * ((k : ℝ) - 1) * C0, by positivity, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 < lam := by linarith
  set lam' : ℝ := (2 : ℝ) ^ ((k : ℝ) - 2) * lam
  have h2_pow : (2 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) - 2) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((k : ℝ) - 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlam_le_lam' : lam ≤ lam' := by dsimp [lam']; nlinarith
  have hlam'2 : 2 ≤ lam' := hlam.trans hlam_le_lam'
  have hlam'0 : 0 < lam' := by linarith
  rw [← shiftPlusOneEquiv.tsum_eq]
  have htsum_shift :
      (∑' p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
        dyadicMin k kP kQ lam (p.1.1 + 1) (p.2.1.1 + 1) (p.2.2.1 + 1)) ≤
      (2 : ℝ) ^ (3 / 2 : ℝ) * tripleSum k kP kQ lam' := by
    rw [tripleSum_def, ← tsum_mul_left]
    exact tsum_le_of_nonneg_of_le
      (fun p ↦ dyadicMin_nonneg k kP kQ hlam0 (p.1.1 + 1) (p.2.1.1 + 1) (p.2.2.1 + 1))
      (fun p ↦ dyadicMin_shift_add_one_le k kP kQ hlam0 p.1.1 p.2.1.1 p.2.2.1)
      ((summable_dyadicMin k kP kQ hlam'0).mul_left _)
  have hr_pos : 0 < rhoStar k kP kQ := rhoStar_pos hkP hPQ hQk
  have hrpow_le : lam' ^ (-rhoStar k kP kQ) ≤ lam ^ (-rhoStar k kP kQ) := by
    rw [Real.rpow_neg hlam'0.le, Real.rpow_neg hlam0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlam0 _)
      (Real.rpow_le_rpow hlam0.le hlam_le_lam' hr_pos.le)
  have hlog_nn : 0 ≤ Real.log lam := (Real.log_pos (by linarith)).le
  have hlog'_nn : 0 ≤ Real.log lam' := (Real.log_pos (by linarith)).le
  have hlog_pow_le : (Real.log lam') ^ (gammaExp k kP kQ) ≤
      ((k : ℝ) - 1) * (Real.log lam) ^ (gammaExp k kP kQ) := by
    have hlog_eq : Real.log lam' = ((k : ℝ) - 2) * Real.log 2 + Real.log lam := by
      dsimp [lam']
      rw [Real.log_mul (by positivity) hlam0.ne', Real.log_rpow (by norm_num)]
    have hlog2_le : Real.log 2 ≤ Real.log lam := Real.log_le_log (by norm_num) hlam
    have hlog_le : Real.log lam' ≤ ((k : ℝ) - 1) * Real.log lam := by
      rw [hlog_eq]
      have : ((k : ℝ) - 2) * Real.log 2 ≤ ((k : ℝ) - 2) * Real.log lam :=
        mul_le_mul_of_nonneg_left hlog2_le (by linarith)
      linarith
    have hgam := gammaExp_le_one k kP kQ
    interval_cases gammaExp k kP kQ
    · simp only [pow_zero, mul_one]; linarith
    · simp only [pow_one]; exact hlog_le
  calc
    _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * tripleSum k kP kQ lam' := htsum_shift
    _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) *
          (C0 * lam' ^ (-rhoStar k kP kQ) * (Real.log lam') ^ (gammaExp k kP kQ)) :=
      mul_le_mul_of_nonneg_left (hC0 lam' hlam'2) (by positivity)
    _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) *
          (C0 * lam ^ (-rhoStar k kP kQ) *
            (((k : ℝ) - 1) * (Real.log lam) ^ (gammaExp k kP kQ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hC0_pos.le) hlog_pow_le
        (pow_nonneg hlog'_nn _) (by positivity)
    _ = _ := by ring

end Papers.arxiv_2608_08683
