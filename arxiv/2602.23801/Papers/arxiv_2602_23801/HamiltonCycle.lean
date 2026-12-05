module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2602_23801.ColoringDefs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_23801.AbsorbingPath
import Papers.arxiv_2602_23801.HamiltonCycleMerge
import Papers.arxiv_2602_23801.Reservoir

/-!
# Colourful Hamilton Cycles in Dirac Graphs

This module combines the absorbing-path and reservoir constructions of Section 2.2 with the
colourful spanning path-forest theorem of Section 2.1 to prove the main Dirac colourful Hamilton
cycle theorem of `arXiv:2602.23801v1` (*Colour diversity in spanning structures under Dirac-type
conditions* by Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, and Zhifei Yan), its sublinear-error
corollary verifying the asymptotic colourful Dirac conjecture for all `c > 1 / 2`, and a concrete
intended-domain non-vacuity witness on complete graphs.

## Main declarations

- **Main colourful Hamilton cycle theorem**:
  `Papers.arxiv_2602_23801.exists_isHamiltonianCycle_colorCount_ge`.
- **Asymptotic sublinear-error verification (`1 / 2 < c ≤ 1`)**:
  `Papers.arxiv_2602_23801.exists_isHamiltonianCycle_colorCount_ge_sublinear`.
- **Intended-domain non-vacuity witness**:
  `Papers.arxiv_2602_23801.exists_colorful_hamiltonianCycle_completeGraph_witness`.

## Source correspondence

- Section 1.1 & Section 2.2:
  `exists_isHamiltonianCycle_colorCount_ge`.
- Section 1.1 (verification of `\label{conj:PY}` for minimum degree `c n` with `1 / 2 < c ≤ 1`):
  `exists_isHamiltonianCycle_colorCount_ge_sublinear`,
  `exists_colorful_hamiltonianCycle_completeGraph_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-! ### 1. Scale and Asymptotic Parameter Bounds -/

section ParameterBounds

private lemma sq_log_lt_sqrt {x : ℝ} (hx : (121 : ℝ) ^ 4 ≤ x) :
    (Real.log x) ^ 2 < Real.sqrt x := by
  let y := Real.sqrt (Real.sqrt x)
  have hx_nn : 0 ≤ x := by linarith
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
  have hsqrt_ge : (121 : ℝ) ^ 2 ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le (by linarith : ((121 : ℝ) ^ 2) ^ 2 ≤ x)
  have hy_ge : (121 : ℝ) ≤ y := Real.le_sqrt_of_sq_le hsqrt_ge
  have hy_sq : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hy4 : y ^ 4 = x := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [hy_sq]
      _ = x := Real.sq_sqrt hx_nn
  have hterm : y ^ 5 / (Nat.factorial 5 : ℝ) ≤
      ∑ i ∈ Finset.range 6, y ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ y ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by norm_num))
  have hexp := Real.sum_le_exp_of_nonneg hy_nn 6
  have hy5_le : y ^ 5 / 120 ≤ Real.exp y := by
    have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num
    rw [hfac] at hterm; linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx_lt_exp : x < Real.exp y := by
    have hy5 : y ^ 5 = x * y := by rw [← hy4]; ring
    nlinarith
  have hlog_lt : Real.log x < y :=
    (Real.log_lt_log hx_pos hx_lt_exp).trans_eq (Real.log_exp y)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  nlinarith

private lemma hamilton_param_bounds {ε d C_abs B_m D_rem : ℝ}
    (hε : 0 < ε) (hε_q : ε ≤ 1 / 4) (hd_eq : d = (2 : ℝ) ^ (-11 : ℤ) * ε)
    (hC : 1 < C_abs) (hBm_eq : B_m = 6144 * ε⁻¹ ^ 2)
    (hD_eq : D_rem = (C_abs + 1) * (B_m + 1)) :
    ∃ N_scale : ℕ, 20 ≤ N_scale ∧
      ∀ n : ℕ, N_scale ≤ n →
        let m : ℕ := ⌈B_m * Real.sqrt (n : ℝ)⌉₊
        (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) ∧
        (m : ℝ) ≤ ε * (n : ℝ) / (4 * C_abs) ∧
        (m : ℝ) ≤ (n : ℝ) / C_abs ∧
        (C_abs + 1) * (m : ℝ) ≤ D_rem * Real.sqrt (n : ℝ) ∧
        D_rem * Real.sqrt (n : ℝ) ≤ (ε / 2) * (n : ℝ) ∧
        2 * Real.sqrt (n : ℝ) + 1 ≤ ε * (⌊d * (m : ℝ)⌋₊ : ℝ) := by
  have hd : 0 < d := by rw [hd_eq]; positivity
  have hC_pos : 0 < C_abs := by linarith
  have hBm_pos : 0 < B_m := by rw [hBm_eq]; positivity
  have hD_pos : 0 < D_rem := by rw [hD_eq]; positivity
  have hBm_ge1 : 1 ≤ B_m := by
    have hinv : 4 ≤ ε⁻¹ := by rw [le_inv_comm₀ (by norm_num) hε]; linarith
    rw [hBm_eq]; nlinarith
  let R_thr : ℝ := max (4 * C_abs * (B_m + 1) / ε) (2 * D_rem / ε)
  let N_scale : ℕ := max (121 ^ 4) (⌈R_thr ^ 2⌉₊ + 1)
  refine ⟨N_scale, (by norm_num : 20 ≤ 121 ^ 4).trans (le_max_left _ _), fun n hn ↦ ?_⟩
  intro m
  have hn_121 : (121 : ℝ) ^ 4 ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_left _ _).trans hn : 121 ^ 4 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_121
  have hsqrt_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hsqrt_ge2 : 2 ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith : (2 : ℝ) ^ 2 ≤ (n : ℝ))
  have hR_le_sqrt : R_thr ≤ Real.sqrt (n : ℝ) := by
    have h1 : ⌈R_thr ^ 2⌉₊ < n := Nat.lt_of_succ_le ((le_max_right _ _).trans hn)
    have h2 : R_thr ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1.le)
    exact Real.le_sqrt_of_sq_le h2
  have hm_lo_sqrt : B_m * Real.sqrt (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_hi_sqrt : (m : ℝ) ≤ (B_m + 1) * Real.sqrt (n : ℝ) := by
    have hlt : (m : ℝ) < B_m * Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hm_log : (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) :=
    (sq_log_lt_sqrt hn_121).le.trans
      ((le_mul_of_one_le_left hsqrt_nn hBm_ge1).trans hm_lo_sqrt)
  have hm_res : (m : ℝ) ≤ ε * (n : ℝ) / (4 * C_abs) := by
    have h1 : 4 * C_abs * (B_m + 1) / ε ≤ Real.sqrt (n : ℝ) :=
      (le_max_left _ _).trans hR_le_sqrt
    have h2 : 4 * C_abs * (B_m + 1) ≤ Real.sqrt (n : ℝ) * ε := (div_le_iff₀ hε).mp h1
    have h3 := mul_le_mul_of_nonneg_left h2 hsqrt_nn
    have h4 : (B_m + 1) * Real.sqrt (n : ℝ) * (4 * C_abs) ≤ ε * (n : ℝ) := by
      calc (B_m + 1) * Real.sqrt (n : ℝ) * (4 * C_abs)
        _ = Real.sqrt (n : ℝ) * (4 * C_abs * (B_m + 1)) := by ring
        _ ≤ Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * ε) := h3
        _ = ε * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = ε * (n : ℝ) := by rw [hsqrt_sq]
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hm_hi_sqrt (by positivity)).trans h4
  have hm_abs : (m : ℝ) ≤ (n : ℝ) / C_abs := by
    refine hm_res.trans ?_
    rw [div_le_div_iff₀ (by positivity) hC_pos]
    calc ε * (n : ℝ) * C_abs
      _ = ε * ((n : ℝ) * C_abs) := by ring
      _ ≤ 4 * ((n : ℝ) * C_abs) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (n : ℝ) * (4 * C_abs) := by ring
  have hCm_le : (C_abs + 1) * (m : ℝ) ≤ D_rem * Real.sqrt (n : ℝ) := by
    rw [hD_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hm_hi_sqrt (by positivity)
  have hD_le : D_rem * Real.sqrt (n : ℝ) ≤ (ε / 2) * (n : ℝ) := by
    have h1 : 2 * D_rem / ε ≤ Real.sqrt (n : ℝ) := (le_max_right _ _).trans hR_le_sqrt
    have h2 : 2 * D_rem ≤ Real.sqrt (n : ℝ) * ε := (div_le_iff₀ hε).mp h1
    have h3 := mul_le_mul_of_nonneg_left h2 hsqrt_nn
    calc D_rem * Real.sqrt (n : ℝ)
      _ = (1 / 2) * (Real.sqrt (n : ℝ) * (2 * D_rem)) := by ring
      _ ≤ (1 / 2) * (Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * ε)) := by linarith
      _ = (ε / 2) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = (ε / 2) * (n : ℝ) := by rw [hsqrt_sq]
  have hFloor : 2 * Real.sqrt (n : ℝ) + 1 ≤ ε * (⌊d * (m : ℝ)⌋₊ : ℝ) := by
    have hdB : d * B_m = 3 * ε⁻¹ := by
      rw [hd_eq, hBm_eq]
      have hpow : (2 : ℝ) ^ (-11 : ℤ) = 1 / 2048 := by norm_num
      rw [hpow]; field_simp [hε.ne']; ring
    have hdm_ge : 3 * ε⁻¹ * Real.sqrt (n : ℝ) ≤ d * (m : ℝ) := by
      calc 3 * ε⁻¹ * Real.sqrt (n : ℝ)
        _ = d * (B_m * Real.sqrt (n : ℝ)) := by rw [← mul_assoc, hdB]
        _ ≤ d * (m : ℝ) := mul_le_mul_of_nonneg_left hm_lo_sqrt hd.le
    have hfl_gt : 3 * ε⁻¹ * Real.sqrt (n : ℝ) - 1 < (⌊d * (m : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (d * (m : ℝ))]
    have hmul := mul_lt_mul_of_pos_left hfl_gt hε
    have hsimp : ε * (3 * ε⁻¹ * Real.sqrt (n : ℝ) - 1) = 3 * Real.sqrt (n : ℝ) - ε := by
      field_simp [hε.ne']
    linarith
  exact ⟨hm_log, hm_res, hm_abs, hCm_le, hD_le, hFloor⟩

end ParameterBounds

/-! ### 2. Main Colourful Dirac Hamilton Cycle Theorem and Corollaries -/

/-- Every sufficiently large `n`-vertex graph `G` with minimum degree at least `c * n`
(`1 / 2 < c ≤ 1`) and every proper edge coloring `χ` of `G` admit a Hamiltonian cycle using at
least `c * n - K * √n` distinct colors, for a constant `K > 0` depending only on `c`. -/
theorem exists_isHamiltonianCycle_colorCount_ge {c : ℝ} (hc : 1 / 2 < c) (hc1 : c ≤ 1) :
    ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V →
        (∀ v : V, c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
        ∀ {α : Type*} (χ : G.EdgeLabeling α), G.IsProperEdgeColoring χ →
          ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧
            c * (Fintype.card V : ℝ) - K * Real.sqrt (Fintype.card V : ℝ) ≤
              (walkColorCount p χ : ℝ) := by
  let ε : ℝ := (c - 1 / 2) / 2
  have hc_eq : c = 1 / 2 + 2 * ε := by dsimp [ε]; ring
  have hε : 0 < ε := by linarith
  have hε_q : ε ≤ 1 / 4 := by linarith
  have hε_le : ε ≤ 1 / 2 := by linarith
  let d : ℝ := (2 : ℝ) ^ (-11 : ℤ) * ε
  have hd : 0 < d := by positivity
  have hd_lt : d < (2 : ℝ) ^ (-10 : ℤ) * ε :=
    mul_lt_mul_of_pos_right (by norm_num : (2 : ℝ) ^ (-11 : ℤ) < (2 : ℝ) ^ (-10 : ℤ)) hε
  have hd_le : d ≤ 1 / 2 := by
    have hpow : (2 : ℝ) ^ (-11 : ℤ) = 1 / 2048 := by norm_num
    dsimp [d]; rw [hpow]; linarith
  obtain ⟨C_abs, n_abs, hC_gt, hAbs⟩ := exists_absorbing_path hε hε_le hd hd_lt
  obtain ⟨n_res, hRes⟩ := exists_reservoir_set hd hd_le hε hε_le hC_gt
  let B_m : ℝ := 6144 * ε⁻¹ ^ 2
  let D_rem : ℝ := (C_abs + 1) * (B_m + 1)
  obtain ⟨N_scale, hN20, hScale⟩ :=
    hamilton_param_bounds hε hε_q rfl hC_gt rfl rfl
  let K : ℝ := 2 * D_rem + 4
  have hK_pos : 0 < K := by dsimp [K, D_rem, B_m]; positivity
  let n₀ : ℕ := max N_scale (max n_abs n_res)
  refine ⟨K, n₀, hK_pos, fun {V} _ _ G _ hn₀ hdeg {α} χ hχ ↦ ?_⟩
  let n := Fintype.card V
  have hn_scale : N_scale ≤ n := (le_max_left _ _).trans hn₀
  have hn_abs : n_abs ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn₀)
  have hn_res : n_res ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn₀)
  have hn20 : 20 ≤ n := hN20.trans hn_scale
  obtain ⟨hm_log, hm_res, hm_abs, hCm_le, hD_le, hFloor⟩ := hScale n hn_scale
  let m : ℕ := ⌈B_m * Real.sqrt (n : ℝ)⌉₊
  have hdeg_eps : ∀ v : V, (1 / 2 + ε) * (n : ℝ) ≤ (G.degree v : ℝ) := fun v ↦ by
    have hv := hdeg v
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨a₀, b₀, A, _, hA_path, hA_card, hA_absorb⟩ :=
    hAbs G hn_abs hdeg_eps m hm_log hm_abs
  let W : Set V := {x : V | x ∈ A.support}
  obtain ⟨R, hRW, hR_card, hR_cn⟩ := hRes G hn_res hdeg_eps m hm_log hm_res W hA_card
  let S : Set V := W ∪ R
  have hR_le_dm : (R.ncard : ℝ) ≤ d * (m : ℝ) := by
    rw [hR_card]; exact Nat.floor_le (by positivity)
  have hS_le_D : (S.ncard : ℝ) ≤ D_rem * Real.sqrt (n : ℝ) := by
    have hSubR : (S.ncard : ℝ) ≤ (W.ncard : ℝ) + (R.ncard : ℝ) := by
      exact_mod_cast Set.ncard_union_le W R
    have hd_m_le : d * (m : ℝ) ≤ (m : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg m) (by linarith)
    linarith
  obtain ⟨T, x, y, Q, _, hT_sqrt, hQ_path, hQ_compl, hQ_disj, hQ_cov, hQ_col⟩ :=
    exists_induced_pathForest G hc_eq hc1 hε hn20 hdeg χ hχ S hS_le_D hD_le
  have hCN_T1 : ∀ u w : V,
      ((T + 1 : ℕ) : ℝ) ≤ ((G.neighborSet u ∩ G.neighborSet w ∩ R).ncard : ℝ) := fun u w ↦ by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have h1 : ((T + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) + 1 := by push_cast; linarith
    have h2 : 2 * Real.sqrt (n : ℝ) + 1 ≤ ε * (R.ncard : ℝ) := by rwa [hR_card]
    exact (h1.trans h2).trans (hR_cn u w)
  obtain ⟨z, hz_inj, hzR, hz_adj⟩ :=
    exists_reservoir_connectors G R (chainLeftPt b₀ y) (chainRightPt a₀ x) hCN_T1
  let U : Set V := R \ Set.range z
  have hU_compl : U ⊆ Wᶜ := Set.sdiff_subset.trans hRW
  have hU_card : (U.ncard : ℝ) ≤ d * (m : ℝ) := by
    have hle : (U.ncard : ℝ) ≤ (R.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite R)
    exact hle.trans hR_le_dm
  obtain ⟨A_U, hAU_path, hAU_supp⟩ := hA_absorb U hU_compl hU_card
  have hAU_Q : ∀ j : Fin T, Disjoint {v | v ∈ A_U.support} {v | v ∈ (Q j).support} := fun j ↦ by
    rw [hAU_supp, Set.disjoint_left]
    rintro v (hvW | hvU) hvQ
    · exact hQ_compl j v hvQ (.inl hvW)
    · exact hQ_compl j v hvQ (.inr hvU.1)
  have hAU_z : ∀ k : Fin (T + 1), z k ∉ A_U.support := fun k hmem ↦ by
    have hmem' : z k ∈ {v : V | v ∈ A_U.support} := hmem
    rw [hAU_supp] at hmem'
    rcases hmem' with hzW | hzU
    · exact hRW (hzR k) hzW
    · exact hzU.2 ⟨k, rfl⟩
  have hQ_z : ∀ (j : Fin T) (k : Fin (T + 1)), z k ∉ (Q j).support := fun j k hmem ↦
    hQ_compl j (z k) hmem (.inr (hzR k))
  obtain ⟨H, hHP, hHS, hHE⟩ := chain_absorbed_and_paths A_U hAU_path x y Q hQ_path hQ_disj
    z hz_inj hz_adj hAU_Q hAU_z hQ_z
  have hcov : ∀ v : V, v ∈ H.support := fun v ↦ by
    change v ∈ {w : V | w ∈ H.support}
    rw [hHS]
    by_cases hvS : v ∈ S
    · rcases hvS with hvW | hvR
      · exact .inl (.inl (hAU_supp.symm ▸ .inl hvW))
      · by_cases hvZ : v ∈ Set.range z
        · exact .inr hvZ
        · exact .inl (.inl (hAU_supp.symm ▸ .inr ⟨hvR, hvZ⟩))
    · obtain ⟨j, hj⟩ := hQ_cov v hvS
      exact .inl (.inr (Set.mem_iUnion.mpr ⟨j, hj⟩))
  have hClose : G.Adj (z ⟨T, Nat.lt_succ_self T⟩) a₀ := by
    have h := (hz_adj ⟨T, Nat.lt_succ_self T⟩).2
    rwa [chainRightPt_of_not_lt _ _ (Nat.lt_irrefl T)] at h
  let p := Walk.cons hClose H
  exact ⟨z ⟨T, Nat.lt_succ_self T⟩, p,
    isHamiltonianCycle_cons_of_isPath_cover (by omega) H hHP hcov hClose,
    hQ_col p fun j e he ↦ List.mem_cons_of_mem _ (hHE j e he)⟩

/-- Sublinear-error specialization verifying the asymptotic colourful Dirac conjecture for all
`1 / 2 < c ≤ 1`: for every `ε > 0`, every sufficiently large `n`-vertex graph `G` with minimum
degree at least `c * n` and every proper edge coloring `χ` of `G` admit a Hamiltonian cycle using
at least `(c - ε) * n` distinct colors. -/
theorem exists_isHamiltonianCycle_colorCount_ge_sublinear {c ε : ℝ} (hc : 1 / 2 < c)
    (hc1 : c ≤ 1) (hε : 0 < ε) :
    ∃ n₀ : ℕ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V →
        (∀ v : V, c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
        ∀ {α : Type*} (χ : G.EdgeLabeling α), G.IsProperEdgeColoring χ →
          ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧
            (c - ε) * (Fintype.card V : ℝ) ≤ (walkColorCount p χ : ℝ) := by
  obtain ⟨K, n₁, hK, hMain⟩ := exists_isHamiltonianCycle_colorCount_ge hc hc1
  let n₀ : ℕ := max (max n₁ 1) (⌈(K / ε) ^ 2⌉₊ + 1)
  refine ⟨n₀, fun {V} _ _ G _ hn₀ hdeg {α} χ hχ ↦ ?_⟩
  let n := Fintype.card V
  have hn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn₀)
  have hsq : (K / ε) ^ 2 ≤ (n : ℝ) := by
    have hlt : ⌈(K / ε) ^ 2⌉₊ < n := Nat.lt_of_succ_le ((le_max_right _ _).trans hn₀)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
  have hK_le : K * Real.sqrt (n : ℝ) ≤ ε * (n : ℝ) := by
    have hle_sqrt : K / ε ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hsq
    have hmul : K ≤ Real.sqrt (n : ℝ) * ε := (div_le_iff₀ hε).mp hle_sqrt
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (n : ℝ))
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    nlinarith
  obtain ⟨u, p, hpHam, hpCol⟩ := hMain G hn₁ hdeg χ hχ
  refine ⟨u, p, hpHam, ?_⟩
  linarith

/-- Concrete intended-domain non-vacuity witness for `exists_isHamiltonianCycle_colorCount_ge` at
`c = 3 / 4`: there exist `K > 0` and `n₀ : ℕ` such that for every `n ≥ max n₀ 4`, the complete
graph `G = (⊤ : SimpleGraph (Fin n))` and its canonical rainbow edge labeling
`χ : G.EdgeLabeling (Sym2 (Fin n)) := fun e ↦ e.1` simultaneously satisfy the threshold, minimum
degree `(3 / 4) * n ≤ G.degree v`, and proper edge-coloring hypotheses, and admit a Hamiltonian
cycle `p` using at least `(3 / 4) * n - K * √n` distinct colors. -/
theorem exists_colorful_hamiltonianCycle_completeGraph_witness :
    let c : ℝ := 3 / 4
    1 / 2 < c ∧ c ≤ 1 ∧
      ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧
        ∀ n : ℕ, max n₀ 4 ≤ n →
          let G : SimpleGraph (Fin n) := ⊤
          let χ : G.EdgeLabeling (Sym2 (Fin n)) := fun e ↦ e.1
          n₀ ≤ Fintype.card (Fin n) ∧
            (∀ v : Fin n, c * (Fintype.card (Fin n) : ℝ) ≤ (G.degree v : ℝ)) ∧
            G.IsProperEdgeColoring χ ∧
            ∃ (u : Fin n) (p : G.Walk u u), p.IsHamiltonianCycle ∧
              c * (Fintype.card (Fin n) : ℝ) - K * Real.sqrt (Fintype.card (Fin n) : ℝ) ≤
                (walkColorCount p χ : ℝ) := by
  dsimp only
  obtain ⟨K, n₀, hK, hMain⟩ :=
    exists_isHamiltonianCycle_colorCount_ge (c := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, K, n₀, hK, fun n hn ↦ ?_⟩
  let G : SimpleGraph (Fin n) := ⊤
  let χ : G.EdgeLabeling (Sym2 (Fin n)) := fun e ↦ e.1
  have hn₀ : n₀ ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact (le_max_left n₀ 4).trans hn
  have hn4 : 4 ≤ n := (le_max_right n₀ 4).trans hn
  have hdeg : ∀ v : Fin n, (3 / 4 : ℝ) * (Fintype.card (Fin n) : ℝ) ≤ (G.degree v : ℝ) :=
    fun v ↦ by
      rw [Fintype.card_fin, complete_graph_degree, Fintype.card_fin]
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
      have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      rw [hsub]; linarith
  have hχ : G.IsProperEdgeColoring χ := fun _ _ hadj heq ↦
    G.lineGraph.ne_of_adj hadj (Subtype.ext heq)
  exact ⟨hn₀, hdeg, hχ, hMain G hn₀ hdeg χ hχ⟩

end Papers.arxiv_2602_23801
