module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ousmane Touat, César Sabater, Mohamed
   Maouche, Sonia Ben Mokhtar, "Giskard : Byzantine Robust and Private Aggregation for
   Large-Scale Decentralized Learning", arXiv:2606.19129, https://arxiv.org/abs/2606.19129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Complexity of Giskard and Baseline Topologies (Theorem 6)

This module formalizes the communication-complexity accounting from `arXiv:2606.19129`
(Section 3.4.1 Theorem 6 `\label{thm:comm-bgw}`, Table 1, and Appendix C.7):

## Main definitions

* `Papers.arxiv_2606_19129.inputSharePerPartyCost`, `reshareParentPerPartyCost`, `deltaMax`,
  `deltaLeaf`, `deltaMaxEff`, `totalNetworkCost`: Giskard per-committee, per-party, and total
  network communication costs (`main.tex:1051-1069, 1686-1711`).
* `Papers.arxiv_2606_19129.disjointPerPartyCost`, `disjointTotalNetworkCost`: exact cost
  accounting under pairwise-disjoint committees per level (`b = k^(L-1) ≤ n / m`).
* `Papers.arxiv_2606_19129.a2aPerPartyCost`, `a2cPerPartyCost`, `a2aTotalCost`,
  `a2cTotalCost`: All-to-All and All-to-Committee baseline costs (Table 1 `main.tex:1104-1118`).

## Main results

* `Papers.arxiv_2606_19129.disjoint_base_committees_force_cube_cost`: pigeonhole lower bound
  showing that `b` pairwise-disjoint base committees of size `m` inside `Fin n` force `b * m ≤ n`
  and hence base-committee `InputShare` cost `(n / b) * m² ≥ m³ = Ω(log³ n)` (establishing the
  Case 1 clarification on Theorem 6 Part (i) under level-1 disjointness).
* `Papers.arxiv_2606_19129.giskard_comm_complexity_algebraic`,
  `Papers.arxiv_2606_19129.giskard_comm_complexity_isBigO`: **Theorem 6** Parts (i)–(iii)
  under the Appendix C.7 balance `k^L ≤ n ≤ k^(L+1)` (`L = Nat.log k n`).
* `Papers.arxiv_2606_19129.giskard_comm_complexity_disjoint`: repaired disjoint-per-level
  theorem (`b = k^(L-1) = Θ(n / m)`, `b * m ≤ n`) preserving **both** Part (ii)
  `O(d N_iter log³ n)` total per-party cost and Part (iii) `O(d N_iter n log³ n)` total network
  cost, with intermediate/root committee cost `O(log² n)`.
* `Papers.arxiv_2606_19129.giskard_beats_a2c_asymptotically`,
  `Papers.arxiv_2606_19129.giskard_beats_a2a_asymptotically`: asymptotic dominance over A2C
  and A2A per-party costs (Table 1).
-/

public section

namespace Papers.arxiv_2606_19129

open Asymptotics Filter Finset

/-! ### Exact Communication Cost Functions (Section 3.4.1 & Appendix C.7) -/

/-- Per-party communication cost of `InputShare` at a level-1 base committee handling `n / k^L`
leaves (`main.tex:1061-1065`). -/
noncomputable def inputSharePerPartyCost (n k L m : ℕ) : ℝ :=
  ((n : ℝ) / (k : ℝ) ^ L) * (m : ℝ) ^ 2

/-- Per-party communication cost of `Reshare` at an intermediate/root parent committee receiving
from `k` child committees (`main.tex:1066-1067`). -/
noncomputable def reshareParentPerPartyCost (k m : ℕ) : ℝ :=
  (k : ℝ) * (m : ℝ) ^ 2

/-- Single-coordinate, single-iteration per-party cost per committee membership `Δ_max`
(`main.tex:1691`). -/
noncomputable def deltaMax (n k L m : ℕ) : ℝ :=
  max (inputSharePerPartyCost n k L m) (reshareParentPerPartyCost k m)

/-- Leaf-side communication cost `Δ_leaf = d * N_iter * m²` across `d` coordinates and `N_iter`
iterations (`main.tex:1702`). -/
noncomputable def deltaLeaf (d N_iter m : ℕ) : ℝ :=
  (d : ℝ) * (N_iter : ℝ) * (m : ℝ) ^ 2

/-- Effective total per-party communication cost `Δ_max^eff = Δ_leaf + d * L * N_iter * Δ_max`
(`main.tex:1700`). -/
noncomputable def deltaMaxEff (d N_iter n k L m : ℕ) : ℝ :=
  deltaLeaf d N_iter m + (d : ℝ) * (L : ℝ) * (N_iter : ℝ) * deltaMax n k L m

/-- Total network communication cost summing `InputShare`, bit-verification `Multiply`, and all
`∑_{h=0}^{L-1} k^{L-h}` `Reshare` instances across `d` coordinates and `N_iter` iterations
(`main.tex:1706-1711`). -/
noncomputable def totalNetworkCost (d N_iter n k L m : ℕ) : ℝ :=
  (d : ℝ) * (N_iter : ℝ) *
    ((n : ℝ) * (m : ℝ) ^ 2 + (n : ℝ) * (m : ℝ) ^ 3 +
      (∑ h ∈ Finset.range L, (k : ℝ) ^ (L - h)) * (m : ℝ) ^ 3)

/-! ### Pigeonhole Discrepancy Witness Under Level-1 Disjointness -/

/-- **Pigeonhole lower bound on disjoint base committees (Case 1 formalization note on Theorem 6
Part (i), `main.tex:1076-1080, 1693`)**: if `b > 0` base committees of size `m > 0` are pairwise
disjoint subsets of `Fin n` (each party belongs to at most one base committee), then `b * m ≤ n`,
so the average leaves per base committee `n / b` is at least `m`, forcing the base-committee
`InputShare` per-party cost `(n / b) * m²` to be at least `m³` (hence `Ω(log³ n)` when
`m = Ω(log n)`, not `O(log² n)`). -/
theorem disjoint_base_committees_force_cube_cost {n b m : ℕ} (hb : 0 < b)
    (comm : Fin b → Finset (Fin n))
    (hcard : ∀ c, (comm c).card = m)
    (hdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (comm c₁) (comm c₂)) :
    b * m ≤ n ∧ (m : ℝ) ^ 3 ≤ ((n : ℝ) / (b : ℝ)) * (m : ℝ) ^ 2 := by
  have hbm : b * m ≤ n := by
    have hunion : (Finset.univ.biUnion comm).card = b * m := by
      rw [Finset.card_biUnion]
      · simp [hcard]
      · intro c₁ _ c₂ _ hne
        exact hdisj c₁ c₂ hne
    rw [← hunion]
    simpa using Finset.card_le_univ (Finset.univ.biUnion comm)
  refine ⟨hbm, ?_⟩
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbmR : (b : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbm
  have hdiv : (m : ℝ) ≤ (n : ℝ) / (b : ℝ) := by
    rw [le_div_iff₀ hbR]
    linarith
  have hm2 : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
  calc (m : ℝ) ^ 3 = (m : ℝ) * (m : ℝ) ^ 2 := by ring
    _ ≤ ((n : ℝ) / (b : ℝ)) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hdiv hm2

/-- Asymptotic impossibility of Part (i) `O(log² n)` at level-1 base committees simultaneously
with level-1 disjointness and `m(n) ≥ c₁ · log n` (`c₁ > 0`): for any constant `C`, there exists
arbitrarily large `n` where `(n / b(n)) * m(n)² > C * (log n)²`. -/
theorem not_base_cost_isBigO_log_sq_of_disjoint {b m : ℕ → ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hb_pos : ∀ n : ℕ, 2 ≤ n → 0 < b n) (hdisj : ∀ n : ℕ, 2 ≤ n → b n * m n ≤ n)
    (hm_lower : ∀ n : ℕ, 2 ≤ n → c₁ * Real.log (n : ℝ) ≤ (m n : ℝ)) :
    ¬ ((fun n : ℕ ↦ ((n : ℝ) / (b n : ℝ)) * (m n : ℝ) ^ 2) =O[atTop]
      fun n : ℕ ↦ (Real.log n) ^ 2) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hEv⟩ := hO
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N₀, hN₀⟩ := hEv
  -- Choose `n` large enough that `log n > max 1 ((|C| + 1) / c₁^3)`.
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (max 1 ((|C| + 1) / c₁ ^ 3)))
  let n : ℕ := max (max N₀ N₁) 2
  have hn2 : 2 ≤ n := le_max_right _ _
  have hn0 : N₀ ≤ n := (le_max_left N₀ N₁).trans (le_max_left _ _)
  have hn1 : N₁ ≤ n := (le_max_right N₀ N₁).trans (le_max_left _ _)
  have hlog_gt : max 1 ((|C| + 1) / c₁ ^ 3) < Real.log n := hN₁ n hn1
  have hlog_gt1 : 1 < Real.log n := lt_of_le_of_lt (le_max_left _ _) hlog_gt
  have hlog_gtC : (|C| + 1) / c₁ ^ 3 < Real.log n := lt_of_le_of_lt (le_max_right _ _) hlog_gt
  have hlog_pos : 0 < Real.log n := by linarith
  have hbound := hN₀ n hn0
  have hbR : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (hb_pos n hn2)
  have hbmR : (b n : ℝ) * (m n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdisj n hn2
  have hdiv : (m n : ℝ) ≤ (n : ℝ) / (b n : ℝ) := by
    rw [le_div_iff₀ hbR]
    linarith
  have hcube : (m n : ℝ) ^ 3 ≤ ((n : ℝ) / (b n : ℝ)) * (m n : ℝ) ^ 2 := by
    calc (m n : ℝ) ^ 3 = (m n : ℝ) * (m n : ℝ) ^ 2 := by ring
      _ ≤ ((n : ℝ) / (b n : ℝ)) * (m n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  have hml : c₁ * Real.log n ≤ (m n : ℝ) := hm_lower n hn2
  have hml3 : c₁ ^ 3 * (Real.log n) ^ 3 ≤ (m n : ℝ) ^ 3 := by
    have : (c₁ * Real.log n) ^ 3 ≤ (m n : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hml 3
    linarith
  have hnorm_lhs : ‖((n : ℝ) / (b n : ℝ)) * (m n : ℝ) ^ 2‖ =
      ((n : ℝ) / (b n : ℝ)) * (m n : ℝ) ^ 2 :=
    Real.norm_of_nonneg (by positivity)
  have hnorm_rhs : ‖(Real.log n) ^ 2‖ = (Real.log n) ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
  rw [hnorm_lhs, hnorm_rhs] at hbound
  have hC_le : C * (Real.log n) ^ 2 ≤ |C| * (Real.log n) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
  have hstrict : (|C| + 1) * (Real.log n) ^ 2 < c₁ ^ 3 * (Real.log n) ^ 3 := by
    have hc3 : 0 < c₁ ^ 3 := by positivity
    have h1 := (div_lt_iff₀ hc3).mp hlog_gtC
    have hsq : 0 < (Real.log n) ^ 2 := by positivity
    nlinarith
  nlinarith

/-! ### Theorem 6: Algebraic Balance Bounds (Appendix C.7) -/

/-- Geometric sum bound `∑_{h=0}^{L-1} k^{L-h} ≤ 2 * k^L` for `k ≥ 2` (`main.tex:1709`). -/
theorem sum_reshare_instances_le {k L : ℕ} (hk : 2 ≤ k) :
    ∑ h ∈ Finset.range L, (k : ℝ) ^ (L - h) ≤ 2 * (k : ℝ) ^ L := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgeom : ((k : ℝ) - 1) * ∑ h ∈ Finset.range L, (k : ℝ) ^ (L - h) =
      (k : ℝ) ^ (L + 1) - (k : ℝ) := by
    induction L with
    | zero => simp
    | succ l ih =>
      have hsplit : ∑ h ∈ Finset.range (l + 1), (k : ℝ) ^ (l + 1 - h) =
          (k : ℝ) * (∑ h ∈ Finset.range l, (k : ℝ) ^ (l - h)) + (k : ℝ) := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hl : h < l := Finset.mem_range.mp hh
        have hsub : l + 1 - h = (l - h) + 1 := by omega
        rw [hsub, pow_succ']
      rw [hsplit, mul_add, ← mul_assoc, mul_comm ((k : ℝ) - 1) (k : ℝ), mul_assoc, ih]
      ring
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hpos : (0 : ℝ) ≤ ∑ h ∈ Finset.range L, (k : ℝ) ^ (L - h) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hle : ((k : ℝ) - 1) * ∑ h ∈ Finset.range L, (k : ℝ) ^ (L - h) ≤
      ((k : ℝ) - 1) * (2 * (k : ℝ) ^ L) := by
    rw [hgeom]
    have : (k : ℝ) ^ (L + 1) = (k : ℝ) * (k : ℝ) ^ L := pow_succ' _ _
    have hpow : (1 : ℝ) ≤ (k : ℝ) ^ L := one_le_pow₀ (by linarith)
    nlinarith
  exact le_of_mul_le_mul_left hle (by linarith)

/-- Natural-log upper bound on `Nat.log k n`: `(Nat.log k n : ℝ) ≤ Real.log n / Real.log k`
for `k ≥ 2`, `n ≥ 1`. -/
theorem natLog_le_log_div_log {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (Nat.log k n : ℝ) ≤ Real.log n / Real.log k := by
  have hk1 : 1 < k := by omega
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk1)
  have hpow : (k : ℝ) ^ Nat.log k n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self k (by omega : n ≠ 0)
  have hlog_le : Real.log ((k : ℝ) ^ Nat.log k n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog_le
  exact (le_div_iff₀ hlogk).mpr hlog_le

/-- **Theorem 6 (Communication Complexity of Giskard — Algebraic Balance,
`main.tex:1071-1098`, Appendix C.7 `main.tex:1683-1712`)**:
With branching factor `k ≥ 2`, balanced tree depth `L = Nat.log k n` (so `k^L ≤ n < k^(L+1)` and
`L ≤ log n / log k`), `n ≥ 3` (`log n ≥ 1`), and committee size `m ≤ C_m · log n`:
(i) `Δ_max ≤ k · C_m² · (log n)²`,
(ii) `Δ_max^eff ≤ d · N_iter · (C_m² + k · C_m² / log k) · (log n)³`,
(iii) `Total ≤ d · N_iter · (C_m² + 3 · C_m³) · n · (log n)³`. -/
theorem giskard_comm_complexity_algebraic {d N_iter n k m : ℕ} {C_m : ℝ}
    (hk : 2 ≤ k) (hn : 3 ≤ n) (hm : (m : ℝ) ≤ C_m * Real.log n) :
    let L := Nat.log k n
    deltaMax n k L m ≤ (k : ℝ) * C_m ^ 2 * (Real.log n) ^ 2 ∧
    deltaMaxEff d N_iter n k L m ≤
      (d : ℝ) * (N_iter : ℝ) * (C_m ^ 2 + (k : ℝ) * C_m ^ 2 / Real.log k) * (Real.log n) ^ 3 ∧
    totalNetworkCost d N_iter n k L m ≤
      (d : ℝ) * (N_iter : ℝ) * (C_m ^ 2 + 3 * C_m ^ 3) * (n : ℝ) * (Real.log n) ^ 3 := by
  intro L
  have hk1 : 1 < k := by omega
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk1)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr he
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hm2 : (m : ℝ) ^ 2 ≤ C_m ^ 2 * (Real.log n) ^ 2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
    linarith
  have hm3 : (m : ℝ) ^ 3 ≤ C_m ^ 3 * (Real.log n) ^ 3 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 3
    linarith
  have hbal : (n : ℝ) / (k : ℝ) ^ L ≤ (k : ℝ) := by
    have hlt : n < k ^ (L + 1) := Nat.lt_pow_succ_log_self hk1 n
    have hle : (n : ℝ) ≤ (k : ℝ) ^ (L + 1) := by exact_mod_cast hlt.le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ L), ← pow_succ']
    exact hle
  -- Part (i): `Δ_max ≤ k · C_m² · (log n)²`.
  have h1 : deltaMax n k L m ≤ (k : ℝ) * C_m ^ 2 * (Real.log n) ^ 2 := by
    unfold deltaMax inputSharePerPartyCost reshareParentPerPartyCost
    refine max_le ?_ ?_
    · calc ((n : ℝ) / (k : ℝ) ^ L) * (m : ℝ) ^ 2
          ≤ (k : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hbal (sq_nonneg _)
        _ ≤ (k : ℝ) * (C_m ^ 2 * (Real.log n) ^ 2) :=
            mul_le_mul_of_nonneg_left hm2 (Nat.cast_nonneg k)
        _ = (k : ℝ) * C_m ^ 2 * (Real.log n) ^ 2 := by ring
    · calc (k : ℝ) * (m : ℝ) ^ 2
          ≤ (k : ℝ) * (C_m ^ 2 * (Real.log n) ^ 2) :=
            mul_le_mul_of_nonneg_left hm2 (Nat.cast_nonneg k)
        _ = (k : ℝ) * C_m ^ 2 * (Real.log n) ^ 2 := by ring
  -- Part (ii): `Δ_max^eff ≤ d · N_iter · (C_m² + k · C_m² / log k) · (log n)³`.
  have h2 : deltaMaxEff d N_iter n k L m ≤
      (d : ℝ) * (N_iter : ℝ) * (C_m ^ 2 + (k : ℝ) * C_m ^ 2 / Real.log k) * (Real.log n) ^ 3 := by
    have hL : (L : ℝ) ≤ Real.log n / Real.log k := natLog_le_log_div_log hk (by omega)
    have hsq_le_cube : (Real.log n) ^ 2 ≤ (Real.log n) ^ 3 := by nlinarith
    have hleaf : deltaLeaf d N_iter m ≤ (d : ℝ) * (N_iter : ℝ) * C_m ^ 2 * (Real.log n) ^ 3 := by
      unfold deltaLeaf
      have hmul : (m : ℝ) ^ 2 ≤ C_m ^ 2 * (Real.log n) ^ 3 := by nlinarith [sq_nonneg C_m]
      have hdN : 0 ≤ (d : ℝ) * (N_iter : ℝ) := by positivity
      calc (d : ℝ) * (N_iter : ℝ) * (m : ℝ) ^ 2
          ≤ (d : ℝ) * (N_iter : ℝ) * (C_m ^ 2 * (Real.log n) ^ 3) :=
            mul_le_mul_of_nonneg_left hmul hdN
        _ = (d : ℝ) * (N_iter : ℝ) * C_m ^ 2 * (Real.log n) ^ 3 := by ring
    have htree : (d : ℝ) * (L : ℝ) * (N_iter : ℝ) * deltaMax n k L m ≤
        (d : ℝ) * (N_iter : ℝ) * ((k : ℝ) * C_m ^ 2 / Real.log k) * (Real.log n) ^ 3 := by
      have hdN : 0 ≤ (d : ℝ) * (N_iter : ℝ) := by positivity
      have hdm_nonneg : 0 ≤ deltaMax n k L m := by
        unfold deltaMax reshareParentPerPartyCost
        exact le_trans (by positivity) (le_max_right _ _)
      calc (d : ℝ) * (L : ℝ) * (N_iter : ℝ) * deltaMax n k L m
          = (d : ℝ) * (N_iter : ℝ) * ((L : ℝ) * deltaMax n k L m) := by ring
        _ ≤ (d : ℝ) * (N_iter : ℝ) *
              ((Real.log n / Real.log k) * ((k : ℝ) * C_m ^ 2 * (Real.log n) ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ hdN
            exact mul_le_mul hL h1 hdm_nonneg (by positivity)
        _ = (d : ℝ) * (N_iter : ℝ) * ((k : ℝ) * C_m ^ 2 / Real.log k) * (Real.log n) ^ 3 := by
            ring
    unfold deltaMaxEff
    linarith
  -- Part (iii): `Total ≤ d · N_iter · (C_m² + 3 · C_m³) · n · (log n)³`.
  have h3 : totalNetworkCost d N_iter n k L m ≤
      (d : ℝ) * (N_iter : ℝ) * (C_m ^ 2 + 3 * C_m ^ 3) * (n : ℝ) * (Real.log n) ^ 3 := by
    have hkL_le : (k : ℝ) ^ L ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self k (by omega : n ≠ 0)
    have hsum_le : ∑ h ∈ Finset.range L, (k : ℝ) ^ (L - h) ≤ 2 * (n : ℝ) :=
      (sum_reshare_instances_le hk).trans (by linarith)
    have hsq_le_cube : (Real.log n) ^ 2 ≤ (Real.log n) ^ 3 := by nlinarith
    have hm2_cube : (m : ℝ) ^ 2 ≤ C_m ^ 2 * (Real.log n) ^ 3 := by nlinarith [sq_nonneg C_m]
    have hdN : 0 ≤ (d : ℝ) * (N_iter : ℝ) := by positivity
    unfold totalNetworkCost
    calc (d : ℝ) * (N_iter : ℝ) *
          ((n : ℝ) * (m : ℝ) ^ 2 + (n : ℝ) * (m : ℝ) ^ 3 +
            (∑ h ∈ Finset.range L, (k : ℝ) ^ (L - h)) * (m : ℝ) ^ 3)
        ≤ (d : ℝ) * (N_iter : ℝ) *
          ((n : ℝ) * (C_m ^ 2 * (Real.log n) ^ 3) + (n : ℝ) * (C_m ^ 3 * (Real.log n) ^ 3) +
            (2 * (n : ℝ)) * (C_m ^ 3 * (Real.log n) ^ 3)) := by
          apply mul_le_mul_of_nonneg_left _ hdN
          have t1 : (n : ℝ) * (m : ℝ) ^ 2 ≤ (n : ℝ) * (C_m ^ 2 * (Real.log n) ^ 3) :=
            mul_le_mul_of_nonneg_left hm2_cube (Nat.cast_nonneg n)
          have t2 : (n : ℝ) * (m : ℝ) ^ 3 ≤ (n : ℝ) * (C_m ^ 3 * (Real.log n) ^ 3) :=
            mul_le_mul_of_nonneg_left hm3 (Nat.cast_nonneg n)
          have t3 : (∑ h ∈ Finset.range L, (k : ℝ) ^ (L - h)) * (m : ℝ) ^ 3 ≤
              (2 * (n : ℝ)) * (C_m ^ 3 * (Real.log n) ^ 3) :=
            mul_le_mul hsum_le hm3 (by positivity) (by positivity)
          linarith
      _ = (d : ℝ) * (N_iter : ℝ) * (C_m ^ 2 + 3 * C_m ^ 3) * (n : ℝ) * (Real.log n) ^ 3 := by
          ring
  exact ⟨h1, h2, h3⟩

/-- `Filter.IsBigO` asymptotic statement of **Theorem 6**: for fixed
branching factor `k ≥ 2`, `d`, `N_iter`, `L(n) = Nat.log k n`, and `m(n) ≤ C_m · log n`:
(i) `Δ_max(n) = O(log² n)`,
(ii) `Δ_max^eff(n) = O(d N_iter log³ n)`,
(iii) `Total(n) = O(d N_iter n log³ n)`. -/
theorem giskard_comm_complexity_isBigO {d N_iter k : ℕ} (hk : 2 ≤ k)
    {m : ℕ → ℕ} {C_m : ℝ} (hm : ∀ n, 3 ≤ n → (m n : ℝ) ≤ C_m * Real.log n) :
    ((fun n : ℕ ↦ deltaMax n k (Nat.log k n) (m n)) =O[atTop] fun n : ℕ ↦ (Real.log n) ^ 2) ∧
    ((fun n : ℕ ↦ deltaMaxEff d N_iter n k (Nat.log k n) (m n)) =O[atTop]
      fun n : ℕ ↦ (d : ℝ) * (N_iter : ℝ) * (Real.log n) ^ 3) ∧
    ((fun n : ℕ ↦ totalNetworkCost d N_iter n k (Nat.log k n) (m n)) =O[atTop]
      fun n : ℕ ↦ (d : ℝ) * (N_iter : ℝ) * (n : ℝ) * (Real.log n) ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(k : ℝ) * C_m ^ 2, Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩
    have hnonneg : 0 ≤ deltaMax n k (Nat.log k n) (m n) := by
      unfold deltaMax reshareParentPerPartyCost
      exact le_trans (by positivity) (le_max_right _ _)
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (sq_nonneg _)]
    exact (giskard_comm_complexity_algebraic (d := d) (N_iter := N_iter) hk hn (hm n hn)).1
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C_m ^ 2 + (k : ℝ) * C_m ^ 2 / Real.log k,
      Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hnonneg : 0 ≤ deltaMaxEff d N_iter n k (Nat.log k n) (m n) := by
      unfold deltaMaxEff deltaLeaf deltaMax reshareParentPerPartyCost
      have h1 : 0 ≤ max (inputSharePerPartyCost n k (Nat.log k n) (m n))
          ((k : ℝ) * (m n : ℝ) ^ 2) :=
        le_trans (by positivity) (le_max_right _ _)
      have h2 : 0 ≤ (d : ℝ) * (N_iter : ℝ) * (m n : ℝ) ^ 2 := by positivity
      have h3 : 0 ≤ (d : ℝ) * ((Nat.log k n : ℕ) : ℝ) * (N_iter : ℝ) *
          max (inputSharePerPartyCost n k (Nat.log k n) (m n)) ((k : ℝ) * (m n : ℝ) ^ 2) := by
        exact mul_nonneg (by positivity) h1
      linarith
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
    have h2 := (giskard_comm_complexity_algebraic (d := d) (N_iter := N_iter) hk hn (hm n hn)).2.1
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C_m ^ 2 + 3 * C_m ^ 3, Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hnonneg : 0 ≤ totalNetworkCost d N_iter n k (Nat.log k n) (m n) := by
      unfold totalNetworkCost
      have hsum : 0 ≤ ∑ h ∈ Finset.range (Nat.log k n), (k : ℝ) ^ (Nat.log k n - h) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      exact mul_nonneg (by positivity) (by positivity)
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
    have h3 := (giskard_comm_complexity_algebraic (d := d) (N_iter := N_iter) hk hn (hm n hn)).2.2
    linarith

/-! ### Repaired Disjoint-Per-Level Theorem (`b = k^(L-1) = Θ(n / m)`) -/

/-- Exact total per-party communication cost when all committees at every level are pairwise
disjoint (`b = k^(L - 1)` base committees with `b * m ≤ n`): each party pays leaf cost, at most
ONE base-committee `InputShare` cost `(n / b) * m²`, and at most `L - 1` intermediate/root
`Reshare` costs `k * m²`. -/
noncomputable def disjointPerPartyCost (d N_iter n k L m : ℕ) : ℝ :=
  deltaLeaf d N_iter m +
    (d : ℝ) * (N_iter : ℝ) *
      (((n : ℝ) / (k : ℝ) ^ (L - 1)) * (m : ℝ) ^ 2 +
        ((L - 1 : ℕ) : ℝ) * reshareParentPerPartyCost k m)

/-- **Repaired Disjoint-Per-Level Complexity Theorem (Case 1 resolution of Theorem 6)**:
Choosing `L = Nat.log k (n / m) + 1` (with `k ≥ 2`, `1 ≤ m ≤ n`), the `b = k^(L - 1)` base
committees satisfy `b * m ≤ n` (so **every party sits in at most one committee per level**!),
every intermediate/root committee costs `O(log² n)`, AND both headline complexity bounds
**Part (ii)** (`disjointPerPartyCost = O(d N_iter log³ n)`) and **Part (iii)**
(`totalNetworkCost = O(d N_iter n log³ n)`) hold unconditionally. -/
theorem giskard_comm_complexity_disjoint {d N_iter n k m : ℕ} {C_m : ℝ}
    (hk : 2 ≤ k) (hn : 3 ≤ n) (hm_pos : 1 ≤ m) (hm_le : m ≤ n)
    (hm : (m : ℝ) ≤ C_m * Real.log n) :
    let L := Nat.log k (n / m) + 1
    k ^ (L - 1) * m ≤ n ∧
    reshareParentPerPartyCost k m ≤ (k : ℝ) * C_m ^ 2 * (Real.log n) ^ 2 ∧
    disjointPerPartyCost d N_iter n k L m ≤
      (d : ℝ) * (N_iter : ℝ) *
        (C_m ^ 2 + (k : ℝ) * C_m ^ 3 + (k : ℝ) * C_m ^ 2 / Real.log k) * (Real.log n) ^ 3 ∧
    totalNetworkCost d N_iter n k L m ≤
      (d : ℝ) * (N_iter : ℝ) * (C_m ^ 2 + (1 + 2 * (k : ℝ)) * C_m ^ 3) * (n : ℝ) *
        (Real.log n) ^ 3 := by
  intro L
  have hk1 : 1 < k := by omega
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk1)
  have hnm_pos : 1 ≤ n / m := Nat.div_pos hm_le (by omega)
  have hLsub : L - 1 = Nat.log k (n / m) := Nat.add_sub_cancel _ 1
  have hpow_le : k ^ (L - 1) ≤ n / m := by
    rw [hLsub]
    exact Nat.pow_log_le_self k (by omega : n / m ≠ 0)
  have hdisj : k ^ (L - 1) * m ≤ n :=
    (Nat.mul_le_mul_right m hpow_le).trans (Nat.div_mul_le_self n m)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr he
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hm2 : (m : ℝ) ^ 2 ≤ C_m ^ 2 * (Real.log n) ^ 2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
    linarith
  have hm3 : (m : ℝ) ^ 3 ≤ C_m ^ 3 * (Real.log n) ^ 3 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 3
    linarith
  have hinter : reshareParentPerPartyCost k m ≤ (k : ℝ) * C_m ^ 2 * (Real.log n) ^ 2 := by
    unfold reshareParentPerPartyCost
    nlinarith
  -- Upper bound `n / k^(L - 1) ≤ k * m`.
  have hleaves_le : (n : ℝ) / (k : ℝ) ^ (L - 1) ≤ (k : ℝ) * (m : ℝ) := by
    have hlt : n / m < k ^ (Nat.log k (n / m) + 1) := Nat.lt_pow_succ_log_self hk1 (n / m)
    have hle_nat : n / m + 1 ≤ k ^ (L - 1) * k := by
      rw [hLsub, ← pow_succ]
      omega
    have hmul : n < (n / m + 1) * m := by
      have hdiv := Nat.div_add_mod n m
      have hmod := Nat.mod_lt n (by omega : 0 < m)
      have : (n / m + 1) * m = m * (n / m) + m := by ring
      omega
    have hn_le : n ≤ k ^ (L - 1) * k * m := (le_of_lt hmul).trans (Nat.mul_le_mul_right m hle_nat)
    have hnR : (n : ℝ) ≤ (k : ℝ) ^ (L - 1) * ((k : ℝ) * (m : ℝ)) := by
      have hcast : (n : ℝ) ≤ ((k ^ (L - 1) * k * m : ℕ) : ℝ) := by exact_mod_cast hn_le
      push_cast at hcast
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ (L - 1))]
    linarith
  have hL_le : ((L - 1 : ℕ) : ℝ) ≤ Real.log n / Real.log k := by
    rw [hLsub]
    have h1 := natLog_le_log_div_log hk hnm_pos
    have h2 : Real.log ((n / m : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self n m)
    exact h1.trans (div_le_div_of_nonneg_right h2 hlogk.le)
  have hsq_le_cube : (Real.log n) ^ 2 ≤ (Real.log n) ^ 3 := by nlinarith
  have hm2_cube : (m : ℝ) ^ 2 ≤ C_m ^ 2 * (Real.log n) ^ 3 := by nlinarith [sq_nonneg C_m]
  have hdN : 0 ≤ (d : ℝ) * (N_iter : ℝ) := by positivity
  -- Part (ii) under disjoint committees.
  have hper : disjointPerPartyCost d N_iter n k L m ≤
      (d : ℝ) * (N_iter : ℝ) *
        (C_m ^ 2 + (k : ℝ) * C_m ^ 3 + (k : ℝ) * C_m ^ 2 / Real.log k) * (Real.log n) ^ 3 := by
    unfold disjointPerPartyCost deltaLeaf
    have hbase : ((n : ℝ) / (k : ℝ) ^ (L - 1)) * (m : ℝ) ^ 2 ≤
        (k : ℝ) * C_m ^ 3 * (Real.log n) ^ 3 := by
      calc ((n : ℝ) / (k : ℝ) ^ (L - 1)) * (m : ℝ) ^ 2
          ≤ ((k : ℝ) * (m : ℝ)) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hleaves_le (sq_nonneg _)
        _ = (k : ℝ) * (m : ℝ) ^ 3 := by ring
        _ ≤ (k : ℝ) * (C_m ^ 3 * (Real.log n) ^ 3) :=
            mul_le_mul_of_nonneg_left hm3 (Nat.cast_nonneg k)
        _ = (k : ℝ) * C_m ^ 3 * (Real.log n) ^ 3 := by ring
    have hup : ((L - 1 : ℕ) : ℝ) * reshareParentPerPartyCost k m ≤
        ((k : ℝ) * C_m ^ 2 / Real.log k) * (Real.log n) ^ 3 := by
      calc ((L - 1 : ℕ) : ℝ) * reshareParentPerPartyCost k m
          ≤ (Real.log n / Real.log k) * ((k : ℝ) * C_m ^ 2 * (Real.log n) ^ 2) :=
            mul_le_mul hL_le hinter
              (by unfold reshareParentPerPartyCost; positivity) (by positivity)
        _ = ((k : ℝ) * C_m ^ 2 / Real.log k) * (Real.log n) ^ 3 := by ring
    have hinner : (m : ℝ) ^ 2 +
        (((n : ℝ) / (k : ℝ) ^ (L - 1)) * (m : ℝ) ^ 2 +
          ((L - 1 : ℕ) : ℝ) * reshareParentPerPartyCost k m) ≤
        (C_m ^ 2 + (k : ℝ) * C_m ^ 3 + (k : ℝ) * C_m ^ 2 / Real.log k) * (Real.log n) ^ 3 := by
      linarith
    calc (d : ℝ) * (N_iter : ℝ) * (m : ℝ) ^ 2 +
          (d : ℝ) * (N_iter : ℝ) *
            (((n : ℝ) / (k : ℝ) ^ (L - 1)) * (m : ℝ) ^ 2 +
              ((L - 1 : ℕ) : ℝ) * reshareParentPerPartyCost k m)
        = (d : ℝ) * (N_iter : ℝ) * ((m : ℝ) ^ 2 +
            (((n : ℝ) / (k : ℝ) ^ (L - 1)) * (m : ℝ) ^ 2 +
              ((L - 1 : ℕ) : ℝ) * reshareParentPerPartyCost k m)) := by ring
      _ ≤ (d : ℝ) * (N_iter : ℝ) *
            ((C_m ^ 2 + (k : ℝ) * C_m ^ 3 + (k : ℝ) * C_m ^ 2 / Real.log k) * (Real.log n) ^ 3) :=
          mul_le_mul_of_nonneg_left hinner hdN
      _ = _ := by ring
  -- Part (iii) under disjoint committees.
  have htot : totalNetworkCost d N_iter n k L m ≤
      (d : ℝ) * (N_iter : ℝ) * (C_m ^ 2 + (1 + 2 * (k : ℝ)) * C_m ^ 3) * (n : ℝ) *
        (Real.log n) ^ 3 := by
    have hkL_le : (k : ℝ) ^ L ≤ (k : ℝ) * (n : ℝ) := by
      have h1 : k ^ (L - 1) ≤ n := hpow_le.trans (Nat.div_le_self n m)
      have h2 : k ^ L = k ^ (L - 1) * k := by
        simp only [L, Nat.add_sub_cancel, pow_succ]
      rw [← Nat.cast_pow, h2, Nat.cast_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (Nat.cast_nonneg k)
    have hsum_le : ∑ h ∈ Finset.range L, (k : ℝ) ^ (L - h) ≤ 2 * (k : ℝ) * (n : ℝ) :=
      (sum_reshare_instances_le hk).trans (by linarith)
    unfold totalNetworkCost
    calc (d : ℝ) * (N_iter : ℝ) *
          ((n : ℝ) * (m : ℝ) ^ 2 + (n : ℝ) * (m : ℝ) ^ 3 +
            (∑ h ∈ Finset.range L, (k : ℝ) ^ (L - h)) * (m : ℝ) ^ 3)
        ≤ (d : ℝ) * (N_iter : ℝ) *
          ((n : ℝ) * (C_m ^ 2 * (Real.log n) ^ 3) + (n : ℝ) * (C_m ^ 3 * (Real.log n) ^ 3) +
            (2 * (k : ℝ) * (n : ℝ)) * (C_m ^ 3 * (Real.log n) ^ 3)) := by
          apply mul_le_mul_of_nonneg_left _ hdN
          have t1 : (n : ℝ) * (m : ℝ) ^ 2 ≤ (n : ℝ) * (C_m ^ 2 * (Real.log n) ^ 3) :=
            mul_le_mul_of_nonneg_left hm2_cube (Nat.cast_nonneg n)
          have t2 : (n : ℝ) * (m : ℝ) ^ 3 ≤ (n : ℝ) * (C_m ^ 3 * (Real.log n) ^ 3) :=
            mul_le_mul_of_nonneg_left hm3 (Nat.cast_nonneg n)
          have t3 : (∑ h ∈ Finset.range L, (k : ℝ) ^ (L - h)) * (m : ℝ) ^ 3 ≤
              (2 * (k : ℝ) * (n : ℝ)) * (C_m ^ 3 * (Real.log n) ^ 3) :=
            mul_le_mul hsum_le hm3 (by positivity) (by positivity)
          linarith
      _ = _ := by ring
  exact ⟨hdisj, hinter, hper, htot⟩

/-! ### Baseline Comparison: Giskard vs. A2C and A2A (Table 1) -/

/-- All-to-All (A2A) per-party communication cost per iteration `O(d n²)` (Table 1). -/
noncomputable def a2aPerPartyCost (d n : ℕ) : ℝ := (d : ℝ) * (n : ℝ) ^ 2

/-- All-to-Committee (A2C) per-party communication cost per iteration `O(d n log² n)` (Table 1). -/
noncomputable def a2cPerPartyCost (d n : ℕ) : ℝ := (d : ℝ) * (n : ℝ) * (Real.log n) ^ 2

/-- Asymptotic separation of Giskard from A2C (`main.tex:405, 1114-1115`):
`log³ n = o(n · log² n)` as `n → ∞`. -/
theorem giskard_beats_a2c_asymptotically :
    (fun n : ℕ ↦ (Real.log n) ^ 3) =o[atTop] fun n : ℕ ↦ (n : ℝ) * (Real.log n) ^ 2 := by
  have hlog_o : (fun n : ℕ ↦ Real.log n) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_one] using h
  have hmul := hlog_o.mul_isBigO (isBigO_refl (fun n : ℕ ↦ (Real.log n) ^ 2) atTop)
  refine hmul.congr (fun n ↦ by ring) (fun n ↦ by ring)

/-- Asymptotic separation of Giskard from A2A (Table 1 `main.tex:1113, 1115`):
`log³ n = o(n²)` as `n → ∞`. -/
theorem giskard_beats_a2a_asymptotically :
    (fun n : ℕ ↦ (Real.log n) ^ 3) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (2 / 3 : ℝ) by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hpow : (fun n : ℕ ↦ (Real.log n) ^ 3) =o[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
    have h2 := h.mul h
    have h3 := h2.mul h
    exact h3.congr (fun n ↦ by simp only [Function.comp_def]; ring)
      (fun n ↦ by simp only [Function.comp_def]; ring)
  refine hpow.congr' EventuallyEq.rfl ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hn0]
  norm_num

end Papers.arxiv_2606_19129
