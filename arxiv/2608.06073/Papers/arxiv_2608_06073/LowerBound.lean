module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06073.Unavoidability

import Papers.arxiv_2608_06073.ShallowClaw
import Papers.arxiv_2608_06073.PartitionDominance
import Papers.arxiv_2608_06073.ClawDominance
import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Tactic.Linarith

/-!
# Two-Fifths Lower Bound on Unavoidable Claws and Claw Threshold (`arXiv:2608.06073`)

The finite lower bound showing that for every $n \ge 5$, every $n$-vertex claw of degree at most
$\lfloor 2n / 5 \rfloor$ is $n$-unavoidable (, giving
$u(n) \ge \lfloor 2n / 5 \rfloor$), together with the asymptotic lower bounds
$\liminf_{n \to \infty} u(n) / n \ge 2 / 5$ and $c_{\mathrm{claw}} \ge 2 / 5$
( lower half), formalized from Jiangdong Ai and Yongxin Lan, *Improved
Bounds for Unavoidable Claws in Tournaments* (`final3__2_.tex`,
`arXiv:2608.06073`).

## Main declarations

- **Finite lower bound**:
  - `Papers.arxiv_2608_06073.isUnavoidable_clawDigraph_two_fifths`: every `n`-vertex claw
    (`5 ≤ n`) with at most `(2 * n) / 5` branches is unavoidable.
  - `Papers.arxiv_2608_06073.clawThreshold_ge_two_fifths`: for `5 ≤ n`,
    `(2 * n) / 5 ≤ clawThreshold n`.
- **Asymptotic lower bound**:
  - `Papers.arxiv_2608_06073.two_fifths_le_liminf_clawThreshold`:
    `(2 : ℝ) / 5 ≤ Filter.liminf (fun n : ℕ ↦ (clawThreshold n : ℝ) / (n : ℝ)) Filter.atTop`.
  - `Papers.arxiv_2608_06073.two_fifths_le_clawConstant`: `(2 : ℝ) / 5 ≤ clawConstant`.

## Source correspondence

- `final3__2_.tex`:
  - Section 1 (, lines 54–56) and Section 4 (, lines
    209–216): `isUnavoidable_clawDigraph_two_fifths`, `clawThreshold_ge_two_fifths`.
  - Section 1 (line 63 and , lines 65–67):
    `two_fifths_le_liminf_clawThreshold`, `two_fifths_le_clawConstant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06073

/-! ### 1. Finite Two-Fifths Lower Bound -/

section FiniteLowerBound

/-- Every `n`-vertex claw (`5 ≤ n`) of degree at most `(2 * n) / 5` is `n`-unavoidable. -/
theorem isUnavoidable_clawDigraph_two_fifths {n : ℕ} (hn : 5 ≤ n)
    {lam : Nat.Partition (n - 1)} (hdeg : lam.parts.card ≤ (2 * n) / 5) :
    IsUnavoidable (clawDigraph lam) := by
  have hk1 : 1 ≤ lam.parts.card := by
    by_contra hlt
    have hc0 : lam.parts.card = 0 := by omega
    have hparts0 : lam.parts = 0 := Multiset.card_eq_zero.mp hc0
    have hsum := lam.parts_sum
    rw [hparts0, Multiset.sum_zero] at hsum
    omega
  have hkN : lam.parts.card ≤ n - 1 := by omega
  let beta := balancedPartition (n - 1) lam.parts.card hk1 hkN
  have hlam_beta : lam.Dominates beta := dominates_balancedPartition hk1 hkN lam rfl
  rw [isUnavoidable_iff_fin]
  intro T hT
  have hcard :
      Fintype.card (Fin (Fintype.card (ClawVertex (lam.parts.sort (· ≥ ·))))) = (n - 1) + 1 := by
    rw [Fintype.card_fin, card_clawVertex_partition]
  obtain ⟨mu, hle3, hcount3, hmu_card, hcopy_mu⟩ :=
    exists_spanning_shallow_claw_two_fifths hT (by omega : 1 ≤ n - 1) hcard
  have hbeta_mu : beta.Dominates mu :=
    balancedPartition_dominates_two_fifths (by omega : 4 ≤ n - 1) hk1
      (by omega : lam.parts.card ≤ (2 * (n - 1 + 1)) / 5) hle3 hcount3 hmu_card
  have hcopy_beta : (clawDigraph beta).ContainsCopy T :=
    containsCopy_clawDigraph_of_dominates hT hbeta_mu hcopy_mu
  exact containsCopy_clawDigraph_of_dominates hT hlam_beta hcopy_beta

/-- For every `n ≥ 5`, the claw threshold satisfies `(2 * n) / 5 ≤ clawThreshold n`. -/
theorem clawThreshold_ge_two_fifths {n : ℕ} (hn : 5 ≤ n) :
    (2 * n) / 5 ≤ clawThreshold n :=
  (le_clawThreshold_iff (by omega)).mpr fun _ hdeg ↦
    isUnavoidable_clawDigraph_two_fifths hn hdeg

end FiniteLowerBound

/-! ### 2. Asymptotic Two-Fifths Lower Bound -/

section AsymptoticLowerBound

private lemma eventually_clawThreshold_div_mem_Icc :
    ∀ᶠ n : ℕ in Filter.atTop, (clawThreshold n : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  Filter.Eventually.of_forall fun n ↦
    ⟨clawThreshold_div_nonneg n, clawThreshold_div_le_one n⟩

private lemma two_fifths_sub_le_clawThreshold_div {n : ℕ} (hn : 5 ≤ n) :
    (2 : ℝ) / 5 - 4 / (5 * (n : ℝ)) ≤ (clawThreshold n : ℝ) / (n : ℝ) := by
  have hnat : 2 * n ≤ 5 * clawThreshold n + 4 := by
    have hbound := clawThreshold_ge_two_fifths hn
    omega
  have hreal : 2 * (n : ℝ) ≤ 5 * (clawThreshold n : ℝ) + 4 := by exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h5n_pos : (0 : ℝ) < 5 * (n : ℝ) := by positivity
  have hmul : (2 : ℝ) / 5 * (5 * (n : ℝ)) ≤
      ((clawThreshold n : ℝ) / (n : ℝ) + 4 / (5 * (n : ℝ))) * (5 * (n : ℝ)) := by
    have hmul_rhs :
        ((clawThreshold n : ℝ) / (n : ℝ) + 4 / (5 * (n : ℝ))) * (5 * (n : ℝ)) =
          5 * (clawThreshold n : ℝ) + 4 := by
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      calc
        ((clawThreshold n : ℝ) / (n : ℝ) + 4 / (5 * (n : ℝ))) * (5 * (n : ℝ))
            = (clawThreshold n : ℝ) / (n : ℝ) * (n : ℝ) * 5 +
                4 / (5 * (n : ℝ)) * (5 * (n : ℝ)) := by ring
        _ = 5 * (clawThreshold n : ℝ) + 4 := by
              rw [div_mul_cancel₀ _ hn0, div_mul_cancel₀ _ h5n_pos.ne', mul_comm]
    have hmul_lhs : (2 : ℝ) / 5 * (5 * (n : ℝ)) = 2 * (n : ℝ) := by ring
    linarith
  exact sub_le_iff_le_add.mpr (le_of_mul_le_mul_right hmul h5n_pos)

/-- The normalized claw threshold satisfies `2 / 5 ≤ liminf_{n → ∞} u(n) / n`. -/
theorem two_fifths_le_liminf_clawThreshold :
    (2 : ℝ) / 5 ≤ Filter.liminf (fun n : ℕ ↦ (clawThreshold n : ℝ) / (n : ℝ)) Filter.atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine sub_le_iff_le_add.mp ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine Filter.le_liminf_of_le
    (Filter.isBoundedUnder_le_of_eventually_mem_Icc
      eventually_clawThreshold_div_mem_Icc).isCoboundedUnder_ge ?_
  refine Filter.eventually_atTop.mpr ⟨max 5 N₀, fun n hn ↦ ?_⟩
  have hn5 : 5 ≤ n := (le_max_left 5 N₀).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_right 5 N₀).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN₀_lt : 1 / ε < (n : ℝ) := hN₀.trans_le (by exact_mod_cast hnN₀)
  have hinv_lt : 1 / (n : ℝ) < ε := (div_lt_iff₀ hn_pos).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hN₀_lt)
  have h45_lt : 4 / (5 * (n : ℝ)) < ε := by
    have h45_le : 4 / (5 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have h5n_pos : (0 : ℝ) < 5 * (n : ℝ) := by positivity
      rw [div_le_div_iff₀ h5n_pos hn_pos]
      linarith
    exact h45_le.trans_lt hinv_lt
  have hlow := two_fifths_sub_le_clawThreshold_div hn5
  linarith

/-- The asymptotic claw constant satisfies `2 / 5 ≤ c_claw`. -/
theorem two_fifths_le_clawConstant : (2 : ℝ) / 5 ≤ clawConstant := by
  rw [clawConstant_def]
  exact two_fifths_le_liminf_clawThreshold.trans
    (Filter.liminf_le_limsup_of_eventually_mem_Icc eventually_clawThreshold_div_mem_Icc)

end AsymptoticLowerBound

end Papers.arxiv_2608_06073
